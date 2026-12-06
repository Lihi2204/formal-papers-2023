module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe and Dan Lascu,
"On the ψ-mixing coefficients of Rényi-type maps", arXiv:2309.12649 (v1),
https://arxiv.org/abs/2309.12649. Original paper copyright (c) 2023 Gabriela Ileana Sebe
and Dan Lascu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2309_12649.ConditionalLaws

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cumulative Distribution Functions, Integral Representations, and Kernel Bounds

Cumulative distribution functions $F^t_{N, n}(x) = \rho^t_N(R_N^n < x)$ and
$G^t_{N, n}(s) = \rho^t_N(s^t_{N, n} < s)$, their uniform approximation error
$\alpha^t_{N, n} = \sup_{s \in I} |G^t_{N, n}(s) - G_N(s)|$, integral representations against the
Markov state distribution, branch endpoint recurrences, and the kernel supremum bound
$|F^t_{N, n}(x) - G_N(x)| \le \beta_N \alpha^t_{N, n}$:

1. **Distribution functions and Lévy constants** (`renyiIterateCDF`, `renyiStateCDF`,
   `renyiStateError`, `renyiKernelSup`, `renyiInitBound`, `renyiContractionRate`): definitions,
   basic bounds, and exact initial value $\alpha^t_{N, 0} = \max(G_N(t), 1 - G_N(t))$.
2. **Stieltjes integration by parts and integral representations**: Fubini–FTC integration by
   parts on $[0, 1]$ and $[0, b]$, integral equations for $F^t_{N, n}(x)$ and $G_N(x)$, and
   $|F^t_{N, n}(x) - G_N(x)| \le \beta_N \alpha^t_{N, n}$.
3. **Branch endpoint identities and transition integrals**: matching identities
   $F^t_{N, n}(u_{N, i}(1)) = G^t_{N, n+1}(u_{N, i}(1))$ and transition integrals
   $G^t_{N, n+1}(u_{N, i}(\theta)) - G^t_{N, n+1}(u_{N, i}(0)) = \int_{[0, \theta)} P_{N, i}\,
   \mathrm{d}G^t_{N, n}$ and $\int_{[0, \theta)} P_{N, i}\,\mathrm{d}G_N$.

## Main declarations

- `renyiIterateCDF`, `renyiStateCDF`, `renyiStateError`,
  `Papers.arxiv_2309_12649.renyiKernelSup`, `Papers.arxiv_2309_12649.renyiInitBound`,
  `Papers.arxiv_2309_12649.renyiContractionRate`
- `Papers.arxiv_2309_12649.integral_sub_eq_neg_integral_deriv`,
  `Papers.arxiv_2309_12649.setIntegral_Iio_sub_eq_sub_integral_deriv`
- `renyiIterateCDF_eq_integral`, `renyiCDF_eq_integral`,
  `Papers.arxiv_2309_12649.isLUB_kernel_range_eq_renyiKernelSup`,
  `Papers.arxiv_2309_12649.abs_renyiIterateCDF_sub_renyiCDF_le`
- `Papers.arxiv_2309_12649.renyiIterateCDF_branch_one_eq_renyiStateCDF`,
  `Papers.arxiv_2309_12649.renyiIterateCDF_one_zero_branch_eq`,
  `Papers.arxiv_2309_12649.renyiStateCDF_branch_sub_eq_integral`,
  `Papers.arxiv_2309_12649.renyiCDF_branch_sub_eq_integral`

## Source correspondence

In `arXiv:2309.12649v1`:
- Section 3, eqs. `(3.1)`–`(3.3)` (lines 412–430): `renyiIterateCDF`, `renyiStateCDF`,
  `renyiStateCDF_zero_of_le`, `renyiStateCDF_zero_of_lt`.
- Section 3, eqs. `(3.4)`–`(3.5)` (lines 434–442): `renyiIterateCDF_eq_integral`,
  `renyiCDF_eq_integral`.
- Section 3, eqs. `(3.6)`–`(3.10)` (lines 446–485):
  `renyiIterateCDF_branch_one_eq_renyiStateCDF`, `renyiIterateCDF_one_zero_branch_eq`,
  `renyiStateCDF_branch_sub_eq_integral`, `renyiCDF_branch_sub_eq_integral`.
- Section 3, eqs. `(3.11)`–`(3.13)` (lines 497–522): `renyiStateError`, `renyiKernelSup`,
  `renyiStateError_zero_eq`, `isLUB_kernel_range_eq_renyiKernelSup`,
  `abs_renyiIterateCDF_sub_renyiCDF_le`.
- Section 3, `Theorem 3.1` (lines 549–552): `renyiInitBound`, `renyiContractionRate`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped unitInterval ENNReal NNReal Topology Interval

namespace Papers.arxiv_2309_12649

private lemma coe_lt_one_of_ne_one {x : I} (hx : x ≠ 1) : (x : ℝ) < 1 :=
  lt_of_le_of_ne x.2.2 fun h ↦ hx (Subtype.ext h)
private lemma ne_one_of_coe_lt_one {x : I} (h : (x : ℝ) < 1) : x ≠ 1 :=
  fun hx ↦ by rw [hx] at h; exact lt_irrefl (1 : ℝ) h
private lemma zero_le_I (x : I) : (0 : I) ≤ x := Subtype.coe_le_coe.1 x.2.1
private lemma le_one_I (x : I) : x ≤ (1 : I) := Subtype.coe_le_coe.1 x.2.2
private lemma Iic_one_eq_univ : Set.Iic (1 : I) = Set.univ := by
  ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ le_one_I x⟩

private lemma renyiCDF_nonneg (N : ℕ) (s : I) : 0 ≤ renyiCDF N s := by
  rw [renyiCDF_def]; exact measureReal_nonneg

private lemma renyiCDF_le_one {N : ℕ} (hN : 2 ≤ N) (s : I) : renyiCDF N s ≤ 1 := by
  have := isProbabilityMeasure_renyiMeasure hN
  rw [renyiCDF_def]; exact measureReal_le_one

private lemma renyiCDF_mono {N : ℕ} (hN : 2 ≤ N) {s t : I} (hst : s ≤ t) :
    renyiCDF N s ≤ renyiCDF N t := by
  have := isProbabilityMeasure_renyiMeasure hN
  rw [renyiCDF_def, renyiCDF_def]; exact measureReal_mono (Set.Iic_subset_Iic.2 hst)

private lemma renyiCDF_one {N : ℕ} (hN : 2 ≤ N) : renyiCDF N 1 = 1 := by
  have := isProbabilityMeasure_renyiMeasure hN
  rw [renyiCDF_def, Iic_one_eq_univ, probReal_univ]

/-! ### 1. Distribution Functions and Lévy-Type Constants -/

/-- Cumulative distribution function $F^t_{N, n}(x) = \rho^t_N(R_N^n < x)$ for $x \in I$. -/
@[nolint defsWithUnderscore]
def renyiIterateCDF (N : ℕ) (t : I) (n : ℕ) (x : I) : ℝ :=
  (renyiCondMeasure N t).real ((renyiMap N)^[n] ⁻¹' Set.Iio x)
theorem renyiIterateCDF_def (N : ℕ) (t : I) (n : ℕ) (x : I) :
    renyiIterateCDF N t n x =
      (renyiCondMeasure N t).real ((renyiMap N)^[n] ⁻¹' Set.Iio x) := by rfl
@[simp, grind =] theorem renyiIterateCDF_zero (N : ℕ) (t x : I) :
    renyiIterateCDF N t 0 x = (renyiCondMeasure N t).real (Set.Iio x) := by
  simp [renyiIterateCDF]
@[simp, grind =] theorem renyiIterateCDF_at_zero (N : ℕ) (t : I) (n : ℕ) :
    renyiIterateCDF N t n 0 = 0 := by
  have : Set.Iio (0 : I) = ∅ := by ext u; simp
  simp [renyiIterateCDF, this]
theorem renyiIterateCDF_nonneg (N : ℕ) (t : I) (n : ℕ) (x : I) :
    0 ≤ renyiIterateCDF N t n x := measureReal_nonneg
theorem renyiIterateCDF_le_one {N : ℕ} (hN : 2 ≤ N) (t : I) (n : ℕ) (x : I) :
    renyiIterateCDF N t n x ≤ 1 := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  exact measureReal_le_one

/-- Cumulative distribution function $G^t_{N, n}(s) = \rho^t_N(s^t_{N, n} < s)$ for $s \in I$,
matching the indicator step function at $n = 0$. -/
@[nolint defsWithUnderscore]
def renyiStateCDF (N : ℕ) (t : I) (n : ℕ) (s : I) : ℝ :=
  (renyiCondMeasure N t).real (renyiState N t n ⁻¹' Set.Iio s)
theorem renyiStateCDF_def (N : ℕ) (t : I) (n : ℕ) (s : I) :
    renyiStateCDF N t n s =
      (renyiCondMeasure N t).real (renyiState N t n ⁻¹' Set.Iio s) := by rfl
@[simp, grind =] theorem renyiStateCDF_at_zero (N : ℕ) (t : I) (n : ℕ) :
    renyiStateCDF N t n 0 = 0 := by
  have : Set.Iio (0 : I) = ∅ := by ext u; simp
  simp [renyiStateCDF, this]
theorem renyiStateCDF_nonneg (N : ℕ) (t : I) (n : ℕ) (s : I) :
    0 ≤ renyiStateCDF N t n s := measureReal_nonneg
theorem renyiStateCDF_le_one {N : ℕ} (hN : 2 ≤ N) (t : I) (n : ℕ) (s : I) :
    renyiStateCDF N t n s ≤ 1 := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  exact measureReal_le_one
/-- At $n = 0$, $G^t_{N, 0}(s) = 0$ whenever $s \le t$. -/
theorem renyiStateCDF_zero_of_le (N : ℕ) {t s : I} (hst : s ≤ t) :
    renyiStateCDF N t 0 s = 0 := by
  have hpre : renyiState N t 0 ⁻¹' Set.Iio s = ∅ := by
    ext u; simp [not_lt.2 hst]
  simp [renyiStateCDF, hpre]
/-- At $n = 0$, $G^t_{N, 0}(s) = 1$ whenever $t < s$ and $2 \le N$. -/
theorem renyiStateCDF_zero_of_lt {N : ℕ} (hN : 2 ≤ N) {t s : I} (hts : t < s) :
    renyiStateCDF N t 0 s = 1 := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  have hpre : renyiState N t 0 ⁻¹' Set.Iio s = Set.univ := by
    ext u; simp [hts]
  simp [renyiStateCDF, hpre]
/-- Pushforward CDF identity: `renyiStateCDF N t n s` equals
`((renyiCondMeasure N t).map (renyiState N t n)).real (Set.Iio s)`. -/
theorem map_renyiState_real_Iio (N : ℕ) (t : I) (n : ℕ) (s : I) :
    ((renyiCondMeasure N t).map (renyiState N t n)).real (Set.Iio s) =
      renyiStateCDF N t n s := by
  rw [measureReal_def, Measure.map_apply (measurable_renyiState N t n) measurableSet_Iio,
    ← measureReal_def, renyiStateCDF]

/-- Uniform distribution error $\alpha^t_{N, n} = \sup_{s \in I} |G^t_{N, n}(s) - G_N(s)|$. -/
@[nolint defsWithUnderscore]
def renyiStateError (N : ℕ) (t : I) (n : ℕ) : ℝ :=
  sSup (Set.range fun s : I ↦ |renyiStateCDF N t n s - renyiCDF N s|)
theorem renyiStateError_def (N : ℕ) (t : I) (n : ℕ) :
    renyiStateError N t n =
      sSup (Set.range fun s : I ↦ |renyiStateCDF N t n s - renyiCDF N s|) := by rfl
private lemma bddAbove_renyiStateError_range {N : ℕ} (hN : 2 ≤ N) (t : I) (n : ℕ) :
    BddAbove (Set.range fun s : I ↦ |renyiStateCDF N t n s - renyiCDF N s|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨s, rfl⟩
  rw [abs_le]
  have h1 := renyiStateCDF_nonneg N t n s
  have h2 := renyiStateCDF_le_one hN t n s
  have h3 := renyiCDF_nonneg N s
  have h4 := renyiCDF_le_one hN s
  constructor <;> linarith
/-- Pointwise bound $|G^t_{N, n}(s) - G_N(s)| \le \alpha^t_{N, n}$ for $2 \le N$ and $s \in I$. -/
theorem abs_renyiStateCDF_sub_renyiCDF_le {N : ℕ} (hN : 2 ≤ N) (t : I) (n : ℕ) (s : I) :
    |renyiStateCDF N t n s - renyiCDF N s| ≤ renyiStateError N t n :=
  le_csSup (bddAbove_renyiStateError_range hN t n) ⟨s, rfl⟩
theorem renyiStateError_nonneg {N : ℕ} (hN : 2 ≤ N) (t : I) (n : ℕ) :
    0 ≤ renyiStateError N t n :=
  (abs_nonneg _).trans (abs_renyiStateCDF_sub_renyiCDF_le hN t n 0)
theorem renyiStateError_le_of_forall {N : ℕ} (t : I) (n : ℕ) {B : ℝ}
    (hB : ∀ s : I, |renyiStateCDF N t n s - renyiCDF N s| ≤ B) :
    renyiStateError N t n ≤ B := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨s, rfl⟩
  exact hB s

/-- Exact initial error $\alpha^t_{N, 0} = \max(G_N(t), 1 - G_N(t))$ for $2 \le N$ and $t \in I$. -/
theorem renyiStateError_zero_eq {N : ℕ} (hN : 2 ≤ N) (t : I) :
    renyiStateError N t 0 = max (renyiCDF N t) (1 - renyiCDF N t) := by
  have hGt_nn : 0 ≤ renyiCDF N t := renyiCDF_nonneg N t
  refine le_antisymm (renyiStateError_le_of_forall t 0 fun s ↦ ?_) ?_
  · by_cases hst : s ≤ t
    · rw [renyiStateCDF_zero_of_le N hst, zero_sub, abs_neg,
        abs_of_nonneg (renyiCDF_nonneg N s)]
      exact (renyiCDF_mono hN hst).trans (le_max_left _ _)
    · have hts : t < s := not_le.1 hst
      rw [renyiStateCDF_zero_of_lt hN hts, abs_of_nonneg (sub_nonneg.2 (renyiCDF_le_one hN s))]
      have hmono := renyiCDF_mono hN hts.le
      exact (by linarith : 1 - renyiCDF N s ≤ 1 - renyiCDF N t).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · have h0 := abs_renyiStateCDF_sub_renyiCDF_le hN t 0 t
      rwa [renyiStateCDF_zero_of_le N le_rfl, zero_sub, abs_neg, abs_of_nonneg hGt_nn] at h0
    · by_cases ht1 : t = 1
      · subst ht1
        rw [renyiCDF_one hN, sub_self]
        exact renyiStateError_nonneg hN 1 0
      · have ht1' : (t : ℝ) < 1 := coe_lt_one_of_ne_one ht1
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hcont : Continuous fun s : I ↦ renyiCDF N s := by
          have heq : (fun s : I ↦ renyiCDF N s) = fun s : I ↦
              (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ *
                Real.log (((s : ℝ) + (N : ℝ) - 1) / ((N : ℝ) - 1)) :=
            funext (renyiCDF_eq_log hN)
          rw [heq]
          have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
          refine continuous_const.mul (Continuous.log ?_ fun s ↦ ?_)
          · exact ((continuous_subtype_val.add continuous_const).sub continuous_const).div_const _
          · exact (div_pos (by linarith [s.2.1]) (by linarith)).ne'
        obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := t)) ε hε
        let uR : ℝ := min 1 ((t : ℝ) + δ / 2)
        have huR_mem : uR ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_min zero_le_one (by linarith [t.2.1]), min_le_left _ _⟩
        let u : I := ⟨uR, huR_mem⟩
        have htu : t < u := Subtype.coe_lt_coe.1 (lt_min ht1' (by linarith))
        have hdu : dist u t < δ := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.2 (Subtype.coe_lt_coe.2 htu))]
          have : (u : ℝ) ≤ (t : ℝ) + δ / 2 := min_le_right _ _
          linarith
        have hGu_lt : renyiCDF N u - renyiCDF N t < ε := by
          have hd := hdist hdu
          rw [Real.dist_eq] at hd
          exact (abs_lt.1 hd).2
        have hGu_le1 : renyiCDF N u ≤ 1 := renyiCDF_le_one hN u
        have habs := abs_renyiStateCDF_sub_renyiCDF_le hN t 0 u
        rw [renyiStateCDF_zero_of_lt hN htu, abs_of_nonneg (sub_nonneg.2 hGu_le1)] at habs
        linarith

/-- Kernel supremum constant $\beta_N = 2N - 1 - 2\sqrt{N(N-1)} = \sup_{x \in I}
\frac{x(1 - x)}{N - 1 + x}$. -/
@[nolint defsWithUnderscore]
def renyiKernelSup (N : ℕ) : ℝ :=
  2 * (N : ℝ) - 1 - 2 * Real.sqrt ((N : ℝ) * ((N : ℝ) - 1))
theorem renyiKernelSup_def (N : ℕ) :
    renyiKernelSup N = 2 * (N : ℝ) - 1 - 2 * Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) := by rfl

/-- Initial error bound $\delta_N = \frac{2}{N+1} - (\log \frac{N}{N-1})^{-1}
\log \frac{N^2}{N^2 - 1}$ for $\alpha^t_{N, 1}$. -/
@[nolint defsWithUnderscore]
def renyiInitBound (N : ℕ) : ℝ :=
  2 / ((N : ℝ) + 1) -
    (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ * Real.log (((N : ℝ) ^ 2) / ((N : ℝ) ^ 2 - 1))
theorem renyiInitBound_def (N : ℕ) :
    renyiInitBound N = 2 / ((N : ℝ) + 1) -
      (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ * Real.log (((N : ℝ) ^ 2) / ((N : ℝ) ^ 2 - 1)) := by
  rfl

/-- Contraction factor $c_N$: equals $9 - \frac{1}{6} - 6\sqrt{2}$ for $N = 2$ and
$2N - 1 - 2\sqrt{N(N-1)} + \frac{N-1}{N(N+1)}$ for $N \ge 3$. -/
@[nolint defsWithUnderscore]
def renyiContractionRate (N : ℕ) : ℝ :=
  if N = 2 then 9 - 1 / 6 - 6 * Real.sqrt 2
  else renyiKernelSup N + ((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) + 1))
theorem renyiContractionRate_two :
    renyiContractionRate 2 = 9 - 1 / 6 - 6 * Real.sqrt 2 := by simp [renyiContractionRate]
theorem renyiContractionRate_of_ne_two {N : ℕ} (hN : N ≠ 2) :
    renyiContractionRate N = renyiKernelSup N + ((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) + 1)) := by
  simp [renyiContractionRate, hN]

/-- Sharp uniform one-step contraction factor $\tilde{c}_N = \max(c_N, \frac{1}{N})$ valid across
all of $I = [0, 1]$, including the leftmost branch $[0, 1 / (N + 1))$. It equals $1 / N$ for
$2 \le N \le 6$ and $c_N$ for $N \ge 7$. -/
@[nolint defsWithUnderscore]
def renyiUniformContractionRate (N : ℕ) : ℝ :=
  max (renyiContractionRate N) (1 / (N : ℝ))
theorem renyiUniformContractionRate_def (N : ℕ) :
    renyiUniformContractionRate N = max (renyiContractionRate N) (1 / (N : ℝ)) := by rfl

/-! ### 2. Integration by Parts on $I$ and Integral Representations -/

private lemma integrableOn_deriv_mul_cdf (μ : Measure I) [IsProbabilityMeasure μ]
    {φ' : ℝ → ℝ} (hφ' : ContinuousOn φ' (Set.Icc (0 : ℝ) 1)) (b : I) :
    IntegrableOn (fun u : ℝ ↦ φ' u *
      (if hu : u ∈ Set.Icc (0 : ℝ) 1 then μ.real (Set.Iio ⟨u, hu⟩) else 0))
      (Set.Ioc (0 : ℝ) (b : ℝ)) volume := by
  have hsub : Set.Ioc (0 : ℝ) (b : ℝ) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun u hu ↦ ⟨hu.1.le, hu.2.trans b.2.2⟩
  let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun u : ℝ ↦ μ.real {x : I | (x : ℝ) < u})
  have hf_mono : Monotone fun u : ℝ ↦ μ.real {x : I | (x : ℝ) < u} :=
    fun _ _ hab ↦ measureReal_mono fun _ hx ↦ lt_of_lt_of_le hx hab
  have hf_meas : Measurable f := hf_mono.measurable.indicator measurableSet_Icc
  have hf_eq : ∀ u : ℝ, (if hu : u ∈ Set.Icc (0 : ℝ) 1 then μ.real (Set.Iio ⟨u, hu⟩) else 0) =
      f u := fun u ↦ by
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · dsimp only [f]
      rw [dite_eq_left_of_eq_true (eq_true hu), Set.indicator_of_mem hu]; rfl
    · dsimp only [f]
      rw [dite_eq_right_of_eq_false (eq_false hu), Set.indicator_of_notMem hu]
  simp_rw [hf_eq]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ'
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, zero_le_one⟩)
  refine IntegrableOn.of_bound
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    ((hφ'.aestronglyMeasurable measurableSet_Icc |>.mono_set hsub).mul hf_meas.aestronglyMeasurable)
    M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := hsub hu
  dsimp only [f]
  rw [Set.indicator_of_mem hu1, Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
  have hle1 : μ.real {x : I | (x : ℝ) < u} ≤ 1 := measureReal_le_one
  have hφ'u : |φ' u| ≤ M := by simpa [Real.norm_eq_abs] using hM u hu1
  exact (mul_le_mul_of_nonneg_right hφ'u measureReal_nonneg).trans
    (mul_le_of_le_one_right hM0 hle1)

private lemma setIntegral_Iio_eq_sub_integral_deriv (μ : Measure I) [IsProbabilityMeasure μ]
    {φ φ' : ℝ → ℝ} (hφ : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' y) y)
    (hφ' : ContinuousOn φ' (Set.Icc (0 : ℝ) 1)) (b : I) :
    (∫ s in Set.Iio b, φ (s : ℝ) ∂μ) =
      φ (b : ℝ) * μ.real (Set.Iio b) -
        ∫ u in Set.Ioc (0 : ℝ) (b : ℝ), φ' u *
          (if hu : u ∈ Set.Icc (0 : ℝ) 1 then μ.real (Set.Iio ⟨u, hu⟩) else 0) := by
  have hb1 : (b : ℝ) ≤ 1 := b.2.2
  let g : I × ℝ → ℝ := {p : I × ℝ | (p.1 : ℝ) < p.2}.indicator (fun p : I × ℝ ↦ φ' p.2)
  have hftc : ∀ s : I,
      (Set.Iio b).indicator (fun z : I ↦ φ (b : ℝ) - φ (z : ℝ)) s =
        ∫ u in Set.Ioc (0 : ℝ) (b : ℝ), g (s, u) := by
    intro s
    rw [Set.indicator_apply]
    split_ifs with hsb
    · have hsbR : (s : ℝ) < (b : ℝ) := hsb
      have hsub_uIcc : Set.uIcc (s : ℝ) (b : ℝ) ⊆ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le hsbR.le]; exact Set.Icc_subset_Icc s.2.1 hb1
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y hy ↦ hφ y (hsub_uIcc hy))
          ((hφ'.mono (Set.Icc_subset_Icc s.2.1 hb1)).intervalIntegrable_of_Icc hsbR.le),
        intervalIntegral.integral_of_le hsbR.le]
      have hset_eq : (Set.Ioc (0 : ℝ) (b : ℝ) ∩ Set.Ioi (s : ℝ)) =
          Set.Ioc (s : ℝ) (b : ℝ) := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
        exact ⟨fun ⟨⟨_, hub⟩, hsu⟩ ↦ ⟨hsu, hub⟩,
          fun ⟨hsu, hub⟩ ↦ ⟨⟨s.2.1.trans_lt hsu, hub⟩, hsu⟩⟩
      have hind_eq : ∀ u : ℝ, g (s, u) = (Set.Ioi (s : ℝ)).indicator φ' u := fun u ↦ by
        simp [g, Set.indicator_apply]
      simp_rw [hind_eq]
      rw [setIntegral_indicator (measurableSet_Ioi (a := (s : ℝ))), ← hset_eq]
    · have hbsR : (b : ℝ) ≤ (s : ℝ) := not_lt.1 hsb
      symm
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      simp [g, not_lt.2 (hu.2.trans hbsR)]
  have hprod_meas : MeasurableSet {p : I × ℝ | (p.1 : ℝ) < p.2} :=
    isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_snd |>.measurableSet
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ'
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, zero_le_one⟩)
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (b : ℝ))
  have hν_fin : IsFiniteMeasure ν :=
    { measure_univ_lt_top := by
        rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top }
  have hsub_ioc : Set.Ioc (0 : ℝ) (b : ℝ) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun u hu ↦ ⟨hu.1.le, hu.2.trans hb1⟩
  have hg_meas : AEStronglyMeasurable g (μ.prod ν) :=
    (((hφ'.aestronglyMeasurable measurableSet_Icc).mono_set hsub_ioc).comp_snd
      (μ := μ)).indicator hprod_meas
  have hae_prod : ∀ᵐ p : I × ℝ ∂(μ.prod ν), p.2 ∈ Set.Ioc (0 : ℝ) (b : ℝ) :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2
      (Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioc)
  have hg_int : Integrable g (μ.prod ν) := by
    refine Integrable.of_bound hg_meas M ?_
    filter_upwards [hae_prod] with p hp
    dsimp only [g]; rw [Set.indicator_apply]; split_ifs with hlt
    · simpa [Real.norm_eq_abs] using hM p.2 ⟨hp.1.le, hp.2.trans hb1⟩
    · rwa [norm_zero]
  have hφ_cont : Continuous fun z : I ↦ φ (z : ℝ) :=
    (HasDerivAt.continuousOn fun y hy ↦ hφ y hy).comp_continuous continuous_subtype_val
      fun z ↦ z.2
  have hlhs_eval : (∫ s : I, (Set.Iio b).indicator (fun z : I ↦ φ (b : ℝ) - φ (z : ℝ)) s ∂μ) =
      φ (b : ℝ) * μ.real (Set.Iio b) - ∫ s in Set.Iio b, φ (s : ℝ) ∂μ := by
    have hφ_int : Integrable (fun z : I ↦ φ (z : ℝ)) μ :=
      hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_indicator measurableSet_Iio,
      integral_sub (integrable_const _).integrableOn hφ_int.integrableOn,
      setIntegral_const, smul_eq_mul, mul_comm]
  have hg_int' : Integrable (Function.uncurry fun s u ↦ g (s, u)) (μ.prod ν) := hg_int
  have hswap := integral_integral_swap hg_int'
  have hinner : ∀ u ∈ Set.Ioc (0 : ℝ) (b : ℝ),
      (∫ s : I, g (s, u) ∂μ) =
        φ' u * (if hu : u ∈ Set.Icc (0 : ℝ) 1 then μ.real (Set.Iio ⟨u, hu⟩) else 0) := by
    intro u hu
    have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans hb1⟩
    rw [dite_eq_left_of_eq_true (eq_true hu_mem)]
    have heq : (fun s : I ↦ g (s, u)) = (Set.Iio (⟨u, hu_mem⟩ : I)).indicator (fun _ ↦ φ' u) := by
      ext s; simp [g, Set.indicator_apply, ← Subtype.coe_lt_coe]
    rw [heq, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_comm]
  have h1 : (∫ s : I, (Set.Iio b).indicator (fun z : I ↦ φ (b : ℝ) - φ (z : ℝ)) s ∂μ) =
      ∫ u in Set.Ioc (0 : ℝ) (b : ℝ),
        φ' u * (if hu : u ∈ Set.Icc (0 : ℝ) 1 then μ.real (Set.Iio ⟨u, hu⟩) else 0) := by
    have : (∫ s : I, (Set.Iio b).indicator (fun z : I ↦ φ (b : ℝ) - φ (z : ℝ)) s ∂μ) =
        ∫ s : I, ∫ u : ℝ, g (s, u) ∂ν ∂μ := integral_congr_ae (Eventually.of_forall hftc)
    rw [this, hswap]
    exact setIntegral_congr_fun measurableSet_Ioc hinner
  linarith

/-- Stieltjes integration-by-parts difference on $[0, b) \subseteq I$ for two probability measures
$\mu_1, \mu_2$ on $I$ and a $C^1$ function $\varphi$ on $[0, 1]$. -/
theorem setIntegral_Iio_sub_eq_sub_integral_deriv {μ₁ μ₂ : Measure I}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {φ φ' : ℝ → ℝ} (hφ : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' y) y)
    (hφ' : ContinuousOn φ' (Set.Icc (0 : ℝ) 1)) (b : I) :
    (∫ s in Set.Iio b, φ (s : ℝ) ∂μ₁) - (∫ s in Set.Iio b, φ (s : ℝ) ∂μ₂) =
      φ (b : ℝ) * (μ₁.real (Set.Iio b) - μ₂.real (Set.Iio b)) -
        ∫ u in (0 : ℝ)..(b : ℝ), φ' u *
          (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
            μ₁.real (Set.Iio ⟨u, hu⟩) - μ₂.real (Set.Iio ⟨u, hu⟩)
          else 0) := by
  rw [setIntegral_Iio_eq_sub_integral_deriv μ₁ hφ hφ' b,
    setIntegral_Iio_eq_sub_integral_deriv μ₂ hφ hφ' b,
    intervalIntegral.integral_of_le b.2.1]
  have hsub_int := integral_sub
    (integrableOn_deriv_mul_cdf μ₁ hφ' b) (integrableOn_deriv_mul_cdf μ₂ hφ' b)
  have hcongr : Set.EqOn
      (fun u : ℝ ↦
        φ' u * (if hu : u ∈ Set.Icc (0 : ℝ) 1 then μ₁.real (Set.Iio ⟨u, hu⟩) else 0) -
        φ' u * (if hu : u ∈ Set.Icc (0 : ℝ) 1 then μ₂.real (Set.Iio ⟨u, hu⟩) else 0))
      (fun u : ℝ ↦
        φ' u * (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
          μ₁.real (Set.Iio ⟨u, hu⟩) - μ₂.real (Set.Iio ⟨u, hu⟩)
        else 0)) (Set.Ioc (0 : ℝ) (b : ℝ)) := fun u hu ↦ by
    have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans b.2.2⟩
    simp only [dite_eq_left_of_eq_true (eq_true hu1)]; ring
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr] at hsub_int
  linarith

private lemma integral_eq_sub_integral_deriv (μ : Measure I) [IsProbabilityMeasure μ]
    {φ φ' : ℝ → ℝ} (hφ : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' y) y)
    (hφ' : ContinuousOn φ' (Set.Icc (0 : ℝ) 1)) :
    (∫ s : I, φ (s : ℝ) ∂μ) =
      φ 1 - ∫ u in Set.Ioc (0 : ℝ) 1, φ' u *
        (if hu : u ∈ Set.Icc (0 : ℝ) 1 then μ.real (Set.Iio ⟨u, hu⟩) else 0) := by
  let g : I × ℝ → ℝ := {p : I × ℝ | (p.1 : ℝ) < p.2}.indicator (fun p : I × ℝ ↦ φ' p.2)
  have hftc : ∀ s : I, φ 1 - φ (s : ℝ) =
      ∫ u in Set.Ioc (0 : ℝ) 1, g (s, u) := by
    intro s
    have hsub_uIcc : Set.uIcc (s : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le s.2.2]; exact Set.Icc_subset_Icc s.2.1 le_rfl
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y hy ↦ hφ y (hsub_uIcc hy))
        ((hφ'.mono (Set.Icc_subset_Icc s.2.1 le_rfl)).intervalIntegrable_of_Icc s.2.2),
      intervalIntegral.integral_of_le s.2.2]
    have hset_eq : (Set.Ioc (0 : ℝ) 1 ∩ Set.Ioi (s : ℝ)) = Set.Ioc (s : ℝ) 1 := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
      exact ⟨fun ⟨⟨_, hub⟩, hsu⟩ ↦ ⟨hsu, hub⟩,
        fun ⟨hsu, hub⟩ ↦ ⟨⟨s.2.1.trans_lt hsu, hub⟩, hsu⟩⟩
    have hind_eq : ∀ u : ℝ, g (s, u) = (Set.Ioi (s : ℝ)).indicator φ' u := fun u ↦ by
      simp [g, Set.indicator_apply]
    simp_rw [hind_eq]
    rw [setIntegral_indicator (measurableSet_Ioi (a := (s : ℝ))), ← hset_eq]
  have hprod_meas : MeasurableSet {p : I × ℝ | (p.1 : ℝ) < p.2} :=
    isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_snd |>.measurableSet
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ'
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, zero_le_one⟩)
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν :=
    { measure_univ_lt_top := by
        rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top }
  have hsub_ioc : Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := fun u hu ↦ ⟨hu.1.le, hu.2⟩
  have hg_meas : AEStronglyMeasurable g (μ.prod ν) :=
    (((hφ'.aestronglyMeasurable measurableSet_Icc).mono_set hsub_ioc).comp_snd
      (μ := μ)).indicator hprod_meas
  have hae_prod : ∀ᵐ p : I × ℝ ∂(μ.prod ν), p.2 ∈ Set.Ioc (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2
      (Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioc)
  have hg_int : Integrable g (μ.prod ν) := by
    refine Integrable.of_bound hg_meas M ?_
    filter_upwards [hae_prod] with p hp
    dsimp only [g]; rw [Set.indicator_apply]; split_ifs with hlt
    · simpa [Real.norm_eq_abs] using hM p.2 ⟨hp.1.le, hp.2⟩
    · rwa [norm_zero]
  have hφ_cont : Continuous fun z : I ↦ φ (z : ℝ) :=
    (HasDerivAt.continuousOn fun y hy ↦ hφ y hy).comp_continuous continuous_subtype_val
      fun z ↦ z.2
  have hlhs_eval : (∫ s : I, (φ 1 - φ (s : ℝ)) ∂μ) = φ 1 - ∫ s : I, φ (s : ℝ) ∂μ := by
    rw [integral_sub (integrable_const _)
        (hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_const, probReal_univ, one_smul]
  have hg_int' : Integrable (Function.uncurry fun s u ↦ g (s, u)) (μ.prod ν) := hg_int
  have hswap := integral_integral_swap hg_int'
  have hinner : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (∫ s : I, g (s, u) ∂μ) =
        φ' u * (if hu : u ∈ Set.Icc (0 : ℝ) 1 then μ.real (Set.Iio ⟨u, hu⟩) else 0) := by
    intro u hu
    have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    rw [dite_eq_left_of_eq_true (eq_true hu_mem)]
    have heq : (fun s : I ↦ g (s, u)) = (Set.Iio (⟨u, hu_mem⟩ : I)).indicator (fun _ ↦ φ' u) := by
      ext s; simp [g, Set.indicator_apply, ← Subtype.coe_lt_coe]
    rw [heq, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_comm]
  have h1 : (∫ s : I, (φ 1 - φ (s : ℝ)) ∂μ) =
      ∫ u in Set.Ioc (0 : ℝ) 1,
        φ' u * (if hu : u ∈ Set.Icc (0 : ℝ) 1 then μ.real (Set.Iio ⟨u, hu⟩) else 0) := by
    have : (∫ s : I, (φ 1 - φ (s : ℝ)) ∂μ) = ∫ s : I, ∫ u : ℝ, g (s, u) ∂ν ∂μ :=
      integral_congr_ae (Eventually.of_forall hftc)
    rw [this, hswap]
    exact setIntegral_congr_fun measurableSet_Ioc hinner
  linarith

/-- Full-interval Stieltjes integration-by-parts identity on $I = [0, 1]$ for two probability
measures $\mu_1, \mu_2$ on $I$ (valid even if $\mu_1(\{1\}) > 0$). -/
theorem integral_sub_eq_neg_integral_deriv {μ₁ μ₂ : Measure I}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {φ φ' : ℝ → ℝ} (hφ : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' y) y)
    (hφ' : ContinuousOn φ' (Set.Icc (0 : ℝ) 1)) :
    (∫ s : I, φ (s : ℝ) ∂μ₁) - (∫ s : I, φ (s : ℝ) ∂μ₂) =
      -∫ u in (0 : ℝ)..1, φ' u *
        (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
          μ₁.real (Set.Iio ⟨u, hu⟩) - μ₂.real (Set.Iio ⟨u, hu⟩)
        else 0) := by
  rw [integral_eq_sub_integral_deriv μ₁ hφ hφ', integral_eq_sub_integral_deriv μ₂ hφ hφ',
    intervalIntegral.integral_of_le zero_le_one]
  have hsub_int := integral_sub
    (integrableOn_deriv_mul_cdf μ₁ hφ' 1) (integrableOn_deriv_mul_cdf μ₂ hφ' 1)
  simp only [Set.Icc.coe_one] at hsub_int
  have hcongr : Set.EqOn
      (fun u : ℝ ↦
        φ' u * (if hu : u ∈ Set.Icc (0 : ℝ) 1 then μ₁.real (Set.Iio ⟨u, hu⟩) else 0) -
        φ' u * (if hu : u ∈ Set.Icc (0 : ℝ) 1 then μ₂.real (Set.Iio ⟨u, hu⟩) else 0))
      (fun u : ℝ ↦
        φ' u * (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
          μ₁.real (Set.Iio ⟨u, hu⟩) - μ₂.real (Set.Iio ⟨u, hu⟩)
        else 0)) (Set.Ioc (0 : ℝ) 1) := fun u hu ↦ by
    have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    simp only [dite_eq_left_of_eq_true (eq_true hu1)]; ring
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr] at hsub_int
  linarith

private lemma renyiCondDenom_pos {N : ℕ} (hN : 2 ≤ N) {s x : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < (N : ℝ) - (1 - x) * (1 - s) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [hs.1, hs.2, hx.1, hx.2]

/-- Integral representation `(3.4)` of $F^t_{N, n}(x)$ against the pushforward distribution of
$s^t_{N, n}$ under $\rho^t_N$. -/
theorem renyiIterateCDF_eq_integral {N : ℕ} (hN : 2 ≤ N) (t : I) (n : ℕ) (x : I) :
    renyiIterateCDF N t n x =
      ∫ s : I, (N : ℝ) * (x : ℝ) / ((N : ℝ) - (1 - (x : ℝ)) * (1 - (s : ℝ)))
        ∂((renyiCondMeasure N t).map (renyiState N t n)) := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  let f : I → ℝ := ((renyiMap N)^[n] ⁻¹' Set.Iio x).indicator 1
  have hf_meas : MeasurableSet ((renyiMap N)^[n] ⁻¹' Set.Iio x) :=
    ((measurable_renyiMap N).iterate n) measurableSet_Iio
  have hphi_cont : Continuous fun s : I ↦
      (N : ℝ) * (x : ℝ) / ((N : ℝ) - (1 - (x : ℝ)) * (1 - (s : ℝ))) :=
    continuous_const.div
      (continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_subtype_val)))
      fun s ↦ (renyiCondDenom_pos hN s.2 x.2).ne'
  have h1 : (renyiCondMeasure N t).real ((renyiMap N)^[n] ⁻¹' Set.Iio x) =
      ∫ u : I, f u ∂(renyiCondMeasure N t) := by
    rw [measureReal_def]
    dsimp only [f]
    rw [integral_indicator hf_meas]
    simp only [Pi.one_apply]
    rw [setIntegral_const, smul_eq_mul, mul_one, ← measureReal_def]
  rw [renyiIterateCDF, h1, ← integral_condExp (renyiPastSigma_le N n),
    integral_congr_ae (condExp_preimage_iterate_renyiMap_Iio hN t n x),
    ← integral_map (measurable_renyiState N t n).aemeasurable hphi_cont.aestronglyMeasurable]

/-- Stationary integral equation `(3.5)` for $G_N(x)$ under $\rho_N$. -/
theorem renyiCDF_eq_integral {N : ℕ} (hN : 2 ≤ N) (x : I) :
    renyiCDF N x =
      ∫ s : I, (N : ℝ) * (x : ℝ) / ((N : ℝ) - (1 - (x : ℝ)) * (1 - (s : ℝ)))
        ∂(renyiMeasure N) := by
  rw [renyiCDF_def, ← integral_renyiCondMeasure_real hN measurableSet_Iic]
  exact integral_congr_ae (Eventually.of_forall fun s ↦ renyiCondMeasure_real_Iic hN s x)

/-- Exact supremum characterization `(3.13)`: for $2 \le N$, $\beta_N$ is the least upper bound of
$\{x(1 - x) / (N - 1 + x) \mid x \in I\}$. -/
theorem isLUB_kernel_range_eq_renyiKernelSup {N : ℕ} (hN : 2 ≤ N) :
    IsLUB (Set.range fun x : I ↦ (x : ℝ) * (1 - (x : ℝ)) / ((N : ℝ) - 1 + (x : ℝ)))
      (renyiKernelSup N) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hprod_nn : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
  let r : ℝ := Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) - ((N : ℝ) - 1)
  have hsq : Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) ^ 2 = (N : ℝ) * ((N : ℝ) - 1) :=
    Real.sq_sqrt hprod_nn
  have hr_pos : 0 < r := by
    dsimp [r]; rw [sub_pos]
    nlinarith [Real.sqrt_nonneg ((N : ℝ) * ((N : ℝ) - 1))]
  have hr_lt_one : r < 1 := by
    dsimp [r]; rw [sub_lt_iff_lt_add]
    have : Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) < (N : ℝ) := by
      conv_rhs => rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ N)]
      exact Real.sqrt_lt_sqrt hprod_nn (by nlinarith)
    linarith
  have h_id : ∀ y : ℝ,
      renyiKernelSup N * ((N : ℝ) - 1 + y) - y * (1 - y) = (y - r) ^ 2 := fun y ↦ by
    rw [renyiKernelSup]; dsimp [r]
    nlinarith [hsq]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    have hden : 0 < (N : ℝ) - 1 + (x : ℝ) := by linarith [x.2.1]
    rw [div_le_iff₀ hden, ← sub_nonneg, h_id (x : ℝ)]
    exact sq_nonneg _
  · intro B hB
    let x₀ : I := ⟨r, ⟨hr_pos.le, hr_lt_one.le⟩⟩
    have hden₀ : 0 < (N : ℝ) - 1 + r := by linarith
    have heq₀ : (x₀ : ℝ) * (1 - (x₀ : ℝ)) / ((N : ℝ) - 1 + (x₀ : ℝ)) = renyiKernelSup N := by
      rw [div_eq_iff hden₀.ne', ← sub_eq_zero, ← neg_eq_zero, neg_sub, h_id r]; ring
    exact heq₀ ▸ hB ⟨x₀, rfl⟩

/-- Pointwise kernel error bound `(3.12)`: for $2 \le N$, $t, x \in I$, and $n \in \mathbb{N}$,
$|F^t_{N, n}(x) - G_N(x)| \le \beta_N \cdot \alpha^t_{N, n}$. -/
theorem abs_renyiIterateCDF_sub_renyiCDF_le {N : ℕ} (hN : 2 ≤ N) (t : I) (n : ℕ) (x : I) :
    |renyiIterateCDF N t n x - renyiCDF N x| ≤ renyiKernelSup N * renyiStateError N t n := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  have := isProbabilityMeasure_renyiMeasure hN
  have : IsProbabilityMeasure ((renyiCondMeasure N t).map (renyiState N t n)) := ⟨by
    rw [Measure.map_apply (measurable_renyiState N t n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let φ : ℝ → ℝ := fun s ↦ (N : ℝ) * (x : ℝ) / ((N : ℝ) - (1 - (x : ℝ)) * (1 - s))
  let φ' : ℝ → ℝ := fun s ↦
    -((N : ℝ) * (x : ℝ) * (1 - (x : ℝ)) / ((N : ℝ) - (1 - (x : ℝ)) * (1 - s)) ^ 2)
  have hφ : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' y) y := fun y hy ↦ by
    have hden : HasDerivAt (fun z : ℝ ↦ (N : ℝ) - (1 - (x : ℝ)) * (1 - z)) (1 - (x : ℝ)) y := by
      simpa using (((hasDerivAt_id y).const_sub 1).const_mul (1 - (x : ℝ))).const_sub (N : ℝ)
    refine ((hasDerivAt_const y ((N : ℝ) * (x : ℝ))).div hden
      (renyiCondDenom_pos hN hy x.2).ne').congr_deriv ?_
    dsimp [φ']; field_simp; ring
  have hφ' : ContinuousOn φ' (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_const.div ((continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_const.sub continuousOn_id))).pow 2)
      fun y hy ↦ (pow_pos (renyiCondDenom_pos hN hy x.2) 2).ne').neg
  rw [renyiIterateCDF_eq_integral hN t n x, renyiCDF_eq_integral hN x]
  change |(∫ s : I, φ (s : ℝ) ∂((renyiCondMeasure N t).map (renyiState N t n))) -
      (∫ s : I, φ (s : ℝ) ∂(renyiMeasure N))| ≤ _
  rw [integral_sub_eq_neg_integral_deriv (φ := φ) (φ' := φ') hφ hφ', abs_neg]
  let w : ℝ → ℝ := fun s ↦
    (N : ℝ) * (x : ℝ) * (1 - (x : ℝ)) / ((N : ℝ) - (1 - (x : ℝ)) * (1 - s)) ^ 2
  have hw_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w s := fun s _ ↦
    div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) x.2.1) (sub_nonneg.2 x.2.2))
      (sq_nonneg _)
  have hcongr : Set.EqOn
      (fun u : ℝ ↦ φ' u * (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
        ((renyiCondMeasure N t).map (renyiState N t n)).real (Set.Iio ⟨u, hu⟩) -
          (renyiMeasure N).real (Set.Iio ⟨u, hu⟩)
      else 0))
      (fun u : ℝ ↦ -(w u * (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
        renyiStateCDF N t n ⟨u, hu⟩ - renyiCDF N ⟨u, hu⟩ else 0)))
      (Set.uIcc (0 : ℝ) 1) := fun u hu ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hu
    simp only [dite_eq_left_of_eq_true (eq_true hu), φ', w,
      map_renyiState_real_Iio, renyiMeasure_real_Iio_eq_renyiCDF]
    ring
  conv_lhs => rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg, abs_neg]
  have hw_int : IntervalIntegrable w volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    exact continuousOn_const.div ((continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_const.sub continuousOn_id))).pow 2)
      fun y hy ↦ (pow_pos (renyiCondDenom_pos hN hy x.2) 2).ne'
  have hdom : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      ‖w u * (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
        renyiStateCDF N t n ⟨u, hu⟩ - renyiCDF N ⟨u, hu⟩ else 0)‖ ≤
        w u * renyiStateError N t n := fun u hu ↦ by
    have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    rw [dite_eq_left_of_eq_true (eq_true hu1), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hw_nn u hu1)]
    exact mul_le_mul_of_nonneg_left
      (abs_renyiStateCDF_sub_renyiCDF_le hN t n ⟨u, hu1⟩) (hw_nn u hu1)
  have hint_w : (∫ u in (0 : ℝ)..1, w u) =
      (x : ℝ) * (1 - (x : ℝ)) / ((N : ℝ) - 1 + (x : ℝ)) := by
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hF : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun z : ℝ ↦ -φ z) (w y) y := fun y hy ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hy
      exact (hφ y hy).neg.congr_deriv (by dsimp [φ', w]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hw_int]
    dsimp [φ]
    have hN_ne : (N : ℝ) ≠ 0 := by linarith
    have hxN_ne : (N : ℝ) - 1 + (x : ℝ) ≠ 0 := by linarith [x.2.1]
    have h1 : -((N : ℝ) * (x : ℝ) / ((N : ℝ) - (1 - (x : ℝ)) * (1 - 1))) = -(x : ℝ) := by
      simp [hN_ne]
    have h0 : -((N : ℝ) * (x : ℝ) / ((N : ℝ) - (1 - (x : ℝ)) * (1 - 0))) =
        -((N : ℝ) * (x : ℝ) / ((N : ℝ) - 1 + (x : ℝ))) := by
      congr 1; congr 1; ring
    rw [h1, h0, sub_neg_eq_add, neg_add_eq_sub, div_sub' hxN_ne]
    ring
  have hbound1 : |∫ u in (0 : ℝ)..1, w u * (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
      renyiStateCDF N t n ⟨u, hu⟩ - renyiCDF N ⟨u, hu⟩ else 0)| ≤
      (∫ u in (0 : ℝ)..1, w u) * renyiStateError N t n := by
    simpa [intervalIntegral.integral_mul_const] using
      intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall hdom)
        (hw_int.mul_const (renyiStateError N t n))
  refine hbound1.trans ?_
  rw [hint_w]
  exact mul_le_mul_of_nonneg_right
    ((isLUB_kernel_range_eq_renyiKernelSup hN).1 ⟨x, rfl⟩)
    (renyiStateError_nonneg hN t n)

/-! ### 3. Branch Endpoint Identities and Transition Integrals -/

/-- Branch endpoint identity `(3.6)`: for $2 \le N \le i$, $t \in I$, and $1 \le n \vee t \neq 1$,
$F^t_{N, n}(u_{N, i}(1)) = G^t_{N, n+1}(u_{N, i}(1))$. -/
theorem renyiIterateCDF_branch_one_eq_renyiStateCDF {N i n : ℕ} (hN : 2 ≤ N) (hi : N ≤ i)
    {t : I} (htn : 1 ≤ n ∨ t ≠ 1) :
    renyiIterateCDF N t n (renyiBranch N i 1) =
      renyiStateCDF N t (n + 1) (renyiBranch N i 1) := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hbr1 : (renyiBranch N i 1 : ℝ) = 1 - (N : ℝ) / ((i : ℝ) + 1) := by
    rw [coe_renyiBranch hN1 hi 1, Set.Icc.coe_one, add_comm]
  have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hae : (renyiMap N)^[n] ⁻¹' Set.Iio (renyiBranch N i 1) =ᵐ[renyiCondMeasure N t]
      renyiState N t (n + 1) ⁻¹' Set.Iio (renyiBranch N i 1) := by
    rw [eventuallyEqSet_iff]
    have hne1 : ∀ᵐ u ∂(renyiCondMeasure N t), u ≠ (1 : I) := by
      change (renyiCondMeasure N t) {u : I | ¬u ≠ (1 : I)} = 0; simp [measure_singleton]
    filter_upwards [hne1] with u hu1
    simp only [Set.mem_preimage, Set.mem_Iio, ← Subtype.coe_lt_coe, hbr1]
    have hy1 : (renyiMap N)^[n] u ≠ 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact hu1
      · exact iterate_renyiMap_ne_one N hn u
    have h1y_pos : 0 < 1 - ((renyiMap N)^[n] u : ℝ) := sub_pos.2 (coe_lt_one_of_ne_one hy1)
    have hst_lt1 : (renyiState N t n u : ℝ) < 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [renyiState_zero]
        have ht1 : t ≠ 1 := by
          rcases htn with h | ht1
          · omega
          · exact ht1
        exact coe_lt_one_of_ne_one ht1
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [renyiState_succ, renyiDigit_eq_coe_renyiNatDigit N (Or.inl hu1), renyiExtBranch_coe]
        exact coe_renyiBranch_lt_one hN1 (le_renyiNatDigit hN1 (Or.inl hu1)) _
    have hd_pos : 0 < (renyiNatDigit N (n + 1) u : ℝ) + (renyiState N t n u : ℝ) := by
      have : (2 : ℝ) ≤ (renyiNatDigit N (n + 1) u : ℝ) := by
        exact_mod_cast hN.trans (le_renyiNatDigit hN1 (Or.inl hu1))
      linarith [(renyiState N t n u).2.1]
    rw [coe_renyiState_succ_of_ne_one hN1 t n hu1]
    conv_rhs => rw [sub_lt_sub_iff_left, div_lt_div_iff₀ hi1_pos hd_pos]
    conv_lhs =>
      rw [lt_sub_comm, div_lt_iff₀ hi1_pos,
        mul_comm (1 - ((renyiMap N)^[n] u : ℝ)) ((i : ℝ) + 1)]
    have hdig_lt : (renyiNatDigit N (n + 1) u : ℝ) < (i : ℝ) + 1 ↔
        (renyiNatDigit N (n + 1) u : ℝ) + (renyiState N t n u : ℝ) < (i : ℝ) + 1 := by
      constructor
      · intro h
        have hnat : renyiNatDigit N (n + 1) u ≤ i :=
          Nat.lt_succ_iff.1 (by exact_mod_cast h)
        have hcast : (renyiNatDigit N (n + 1) u : ℝ) ≤ i := by exact_mod_cast hnat
        linarith
      · intro h; linarith [(renyiState N t n u).2.1]
    have hfl_lt : (renyiNatDigit N (n + 1) u : ℝ) < (i : ℝ) + 1 ↔
        (N : ℝ) < ((i : ℝ) + 1) * (1 - ((renyiMap N)^[n] u : ℝ)) := by
      have hcast_eq : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
      rw [← hcast_eq, Nat.cast_lt, renyiNatDigit_def, show n + 1 - 1 = n by omega,
        Nat.floor_lt (div_nonneg (Nat.cast_nonneg N) h1y_pos.le), div_lt_iff₀ h1y_pos, hcast_eq]
    rw [← hfl_lt, hdig_lt, mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < N)]
  rw [renyiIterateCDF, renyiStateCDF, measureReal_def, measureReal_def, measure_congr hae]

/-- Endpoint formula `(3.7)` at $t = 1, n = 0$: $F^1_{N, 0}(u_{N, i}(0)) = G^1_{N, 1}(u_{N, i}(1))$
for $2 \le N \le i$. -/
theorem renyiIterateCDF_one_zero_branch_eq {N i : ℕ} (hN : 2 ≤ N) (hi : N ≤ i) :
    renyiIterateCDF N 1 0 (renyiBranch N i 0) =
      renyiStateCDF N 1 1 (renyiBranch N i 1) := by
  have := isProbabilityMeasure_renyiCondMeasure hN 1
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hbr0 : (renyiBranch N i 0 : ℝ) = 1 - (N : ℝ) / (i : ℝ) := by
    simp [coe_renyiBranch hN1 hi 0]
  have hbr1 : (renyiBranch N i 1 : ℝ) = 1 - (N : ℝ) / ((i : ℝ) + 1) := by
    rw [coe_renyiBranch hN1 hi 1, Set.Icc.coe_one, add_comm]
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hN1.trans hi
  have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hae : Set.Iio (renyiBranch N i 0) =ᵐ[renyiCondMeasure N 1]
      renyiState N 1 1 ⁻¹' Set.Iio (renyiBranch N i 1) := by
    rw [eventuallyEqSet_iff]
    have hne1 : ∀ᵐ u ∂(renyiCondMeasure N 1), u ≠ (1 : I) := by
      change (renyiCondMeasure N 1) {u : I | ¬u ≠ (1 : I)} = 0; simp [measure_singleton]
    filter_upwards [hne1] with u hu1
    simp only [Set.mem_Iio, Set.mem_preimage, ← Subtype.coe_lt_coe, hbr0, hbr1]
    have h1u_pos : 0 < 1 - (u : ℝ) := sub_pos.2 (coe_lt_one_of_ne_one hu1)
    have hd_pos : 0 < (renyiNatDigit N 1 u : ℝ) + 1 := by positivity
    rw [coe_renyiState_succ_of_ne_one hN1 1 0 hu1, renyiState_zero, Set.Icc.coe_one]
    conv_rhs => rw [sub_lt_sub_iff_left, div_lt_div_iff₀ hi1_pos hd_pos]
    conv_lhs =>
      rw [lt_sub_comm, div_lt_iff₀ hi_pos, mul_comm (1 - (u : ℝ)) (i : ℝ)]
    have hfl_lt : (renyiNatDigit N 1 u : ℝ) < i ↔ (N : ℝ) < (i : ℝ) * (1 - (u : ℝ)) := by
      rw [Nat.cast_lt, renyiNatDigit_one_eq,
        Nat.floor_lt (div_nonneg (Nat.cast_nonneg N) h1u_pos.le), div_lt_iff₀ h1u_pos]
    rw [← hfl_lt, mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < N)]
    constructor <;> (intro h; linarith)
  rw [renyiIterateCDF_zero, renyiStateCDF, measureReal_def, measureReal_def, measure_congr hae]

/-- Markov transition integral `(3.8)`–`(3.9)`: for $2 \le N \le i$, $\theta \in [0, 1)$, and
$1 \le n \vee t \neq 1$,
$$G^t_{N, n+1}(u_{N, i}(\theta)) - G^t_{N, n+1}(u_{N, i}(0)) =
\int_{[0, \theta)} P_{N, i}(s)\,\mathrm{d}(( \rho^t_N ) \circ (s^t_{N, n})^{-1})(s).$$ -/
theorem renyiStateCDF_branch_sub_eq_integral {N i n : ℕ} (hN : 2 ≤ N) (hi : N ≤ i)
    {t : I} (htn : 1 ≤ n ∨ t ≠ 1) {θ : I} (hθ : θ ≠ 1) :
    renyiStateCDF N t (n + 1) (renyiBranch N i θ) -
        renyiStateCDF N t (n + 1) (renyiBranch N i 0) =
      ∫ s in Set.Iio θ, renyiTransProb N i (s : ℝ)
        ∂((renyiCondMeasure N t).map (renyiState N t n)) := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  let B : Set I := Set.Ico (renyiBranch N i 0) (renyiBranch N i θ)
  have hsub_pre : renyiState N t (n + 1) ⁻¹' Set.Iio (renyiBranch N i 0) ⊆
      renyiState N t (n + 1) ⁻¹' Set.Iio (renyiBranch N i θ) :=
    Set.preimage_mono (Set.Iio_subset_Iio ((strictMono_renyiBranch hN1 hi).monotone (zero_le_I θ)))
  have hdiff_set : renyiState N t (n + 1) ⁻¹' Set.Iio (renyiBranch N i θ) \
      renyiState N t (n + 1) ⁻¹' Set.Iio (renyiBranch N i 0) =
      renyiState N t (n + 1) ⁻¹' B := by
    ext u; simp [B, and_comm]
  have hmeas_pre : MeasurableSet (renyiState N t (n + 1) ⁻¹' Set.Iio (renyiBranch N i 0)) :=
    measurable_renyiState N t (n + 1) measurableSet_Iio
  rw [renyiStateCDF, renyiStateCDF, ← measureReal_sdiff hsub_pre hmeas_pre, hdiff_set,
    renyiCondMeasure_real_preimage_renyiState_succ hN t n measurableSet_Ico]
  let k₀ : ℕ := i - N
  have hk₀ : N + k₀ = i := Nat.add_sub_of_le hi
  have hs_ne1 : ∀ᵐ s ∂((renyiCondMeasure N t).map (renyiState N t n)), s ≠ (1 : I) := by
    have hset1 : {s : I | ¬s ≠ (1 : I)} = {(1 : I)} := by ext s; simp
    rw [ae_iff, hset1, Measure.map_apply (measurable_renyiState N t n)
      (measurableSet_singleton (1 : I))]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have ht1 : t ≠ 1 := by
        rcases htn with h | ht1
        · omega
        · exact ht1
      have hpre : renyiState N t 0 ⁻¹' {(1 : I)} = ∅ := by
        ext u; simp [ht1]
      rw [hpre, measure_empty]
    · have hsub1 : renyiState N t n ⁻¹' {(1 : I)} ⊆ {(1 : I)} := by
        intro u hu
        by_contra hu1
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hu
        have hlt1 := coe_renyiBranch_lt_one hN1
          (le_renyiNatDigit (n := m + 1) hN1 (Or.inl hu1)) (renyiState N t m u)
        rw [← renyiExtBranch_coe, ← renyiDigit_eq_coe_renyiNatDigit N (Or.inl hu1),
          ← renyiState_succ N t m u, hu, Set.Icc.coe_one] at hlt1
        exact lt_irrefl (1 : ℝ) hlt1
      exact measure_mono_null hsub1 (by simp [measure_singleton])
  have htsum_ae : ∀ s : I, s ≠ (1 : I) →
      (∑' k : ℕ, B.indicator (fun _ ↦ renyiTransProb N (N + k) (s : ℝ))
        (renyiBranch N (N + k) s)) =
        (Set.Iio θ).indicator (fun z : I ↦ renyiTransProb N i (z : ℝ)) s := fun s hs1 ↦ by
    have hsingle : ∀ k : ℕ, k ≠ k₀ →
        B.indicator (fun _ ↦ renyiTransProb N (N + k) (s : ℝ)) (renyiBranch N (N + k) s) = 0 := by
      intro k hk
      rw [Set.indicator_of_notMem]
      rintro ⟨hlow, hhigh⟩
      have hne_i : N + k ≠ i := fun h ↦ hk (by omega)
      rcases lt_or_gt_of_ne hne_i with hlt | hgt
      · have hle : N + k + 1 ≤ i := hlt
        have hub : renyiBranch N (N + k) s < renyiBranch N i 0 := by
          have hs_lt : s < (1 : I) :=
            Subtype.coe_lt_coe.1 (coe_lt_one_of_ne_one hs1 : (s : ℝ) < ((1 : I) : ℝ))
          have h1 := strictMono_renyiBranch hN1 (Nat.le_add_right N k) hs_lt
          have h2 : (renyiBranch N (N + k) 1 : ℝ) ≤ (renyiBranch N i 0 : ℝ) := by
            rw [coe_renyiBranch hN1 (Nat.le_add_right N k), coe_renyiBranch hN1 hi,
              Set.Icc.coe_one, Set.Icc.coe_zero, zero_add, add_comm]
            have hleR : ((N + k : ℕ) : ℝ) + 1 ≤ i := by exact_mod_cast hle
            have hpos1 : (0 : ℝ) < ((N + k : ℕ) : ℝ) + 1 := by positivity
            have hpos2 : (0 : ℝ) < i := by exact_mod_cast hN1.trans hi
            rw [sub_le_sub_iff_left, div_le_div_iff₀ hpos2 hpos1]
            exact mul_le_mul_of_nonneg_left hleR (Nat.cast_nonneg N)
          exact lt_of_lt_of_le h1 (Subtype.coe_le_coe.1 h2)
        exact not_lt.2 hlow hub
      · have hle : i + 1 ≤ N + k := hgt
        have hlb : renyiBranch N i θ < renyiBranch N (N + k) s := by
          have h1 : (renyiBranch N i θ : ℝ) < (renyiBranch N i 1 : ℝ) :=
            Subtype.coe_lt_coe.1 (strictMono_renyiBranch hN1 hi
              (Subtype.coe_lt_coe.1 (coe_lt_one_of_ne_one hθ)))
          have h2 : (renyiBranch N i 1 : ℝ) ≤ (renyiBranch N (N + k) 0 : ℝ) := by
            rw [coe_renyiBranch hN1 hi, coe_renyiBranch hN1 (Nat.le_add_right N k),
              Set.Icc.coe_one, Set.Icc.coe_zero, zero_add, add_comm]
            have hleR : (i : ℝ) + 1 ≤ (N + k : ℕ) := by exact_mod_cast hle
            have hpos1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
            have hpos2 : (0 : ℝ) < (N + k : ℕ) := by positivity
            rw [sub_le_sub_iff_left, div_le_div_iff₀ hpos2 hpos1]
            exact mul_le_mul_of_nonneg_left hleR (Nat.cast_nonneg N)
          have h3 : (renyiBranch N (N + k) 0 : ℝ) ≤ (renyiBranch N (N + k) s : ℝ) :=
            Subtype.coe_le_coe.1
              ((strictMono_renyiBranch hN1 (Nat.le_add_right N k)).monotone (zero_le_I s))
          exact Subtype.coe_lt_coe.1 (lt_of_lt_of_le h1 (h2.trans h3))
        exact not_lt.2 hhigh.le hlb
    rw [tsum_eq_single k₀ hsingle, hk₀]
    dsimp [B]
    have hmem_iff : renyiBranch N i s ∈ Set.Ico (renyiBranch N i 0) (renyiBranch N i θ) ↔
        s ∈ Set.Iio θ := by
      simp only [Set.mem_Ico, Set.mem_Iio,
        (strictMono_renyiBranch hN1 hi).le_iff_le, (strictMono_renyiBranch hN1 hi).lt_iff_lt,
        zero_le_I s, true_and]
    simp [Set.indicator_apply, hmem_iff]
  rw [integral_congr_ae (hs_ne1.mono htsum_ae), integral_indicator measurableSet_Iio]

/-- Invariant transition identity `(3.10)`: for $2 \le N \le i$ and $\theta \in I$,
$$\int_{[0, \theta)} P_{N, i}(s)\,\mathrm{d}\rho_N(s) =
G_N(u_{N, i}(\theta)) - G_N(u_{N, i}(0)).$$ -/
theorem renyiCDF_branch_sub_eq_integral {N i : ℕ} (hN : 2 ≤ N) (hi : N ≤ i) (θ : I) :
    (∫ s in Set.Iio θ, renyiTransProb N i (s : ℝ) ∂(renyiMeasure N)) =
      renyiCDF N (renyiBranch N i θ) - renyiCDF N (renyiBranch N i 0) := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNi : (N : ℝ) ≤ i := by exact_mod_cast hi
  let c : ℝ := (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹
  let f : ℝ → ℝ := fun s ↦ renyiDensity N s * renyiTransProb N i s
  let F : ℝ → ℝ := fun s ↦ c * Real.log ((s + (i : ℝ) - 1) / (s + (i : ℝ)))
  have hIio_eq : Set.Iio θ = Set.Ico 0 θ := by
    ext s; exact ⟨fun h ↦ ⟨zero_le_I s, h⟩, fun h ↦ h.2⟩
  have hpre : ((↑) : I → ℝ) ⁻¹' Set.Ico (0 : ℝ) (θ : ℝ) = Set.Ico 0 θ := by
    ext s; exact Iff.rfl
  have hsub : Set.Ico (0 : ℝ) (θ : ℝ) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun s hs ↦ ⟨hs.1, hs.2.le.trans θ.2.2⟩
  have hf_eq : f = fun s : ℝ ↦
      ((Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ / (s + (N : ℝ) - 1)) *
        ((s + (N : ℝ) - 1) / ((s + (i : ℝ)) * (s + (i : ℝ) - 1))) := by
    ext s; dsimp [f]; rw [renyiDensity_def, renyiTransProb_def]
  have hf_meas : Measurable f := by
    rw [hf_eq]
    exact (measurable_const.div ((measurable_id.add measurable_const).sub measurable_const)).mul
      (((measurable_id.add measurable_const).sub measurable_const).div
        ((measurable_id.add measurable_const).mul
          ((measurable_id.add measurable_const).sub measurable_const)))
  have hprod_eq : ∀ s : ℝ, 0 ≤ s → f s = c * (1 / (s + (i : ℝ) - 1) - 1 / (s + (i : ℝ))) := by
    intro s hs
    rw [hf_eq]; dsimp [c]
    have h1 : s + (N : ℝ) - 1 ≠ 0 := by linarith
    have h2 : s + (i : ℝ) ≠ 0 := by linarith
    have h3 : s + (i : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    rw [hf_eq]
    have hc1 : ContinuousOn (fun s : ℝ ↦ s + (N : ℝ) - 1) (Set.Icc (0 : ℝ) 1) :=
      (continuousOn_id.add continuousOn_const).sub continuousOn_const
    have hc2 : ContinuousOn (fun s : ℝ ↦ s + (i : ℝ)) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_id.add continuousOn_const
    have hc3 : ContinuousOn (fun s : ℝ ↦ s + (i : ℝ) - 1) (Set.Icc (0 : ℝ) 1) :=
      (continuousOn_id.add continuousOn_const).sub continuousOn_const
    exact (continuousOn_const.div hc1 fun s hs ↦ by linarith [hs.1]).mul
      (hc1.div (hc2.mul hc3) fun s hs ↦ mul_ne_zero (by linarith [hs.1]) (by linarith [hs.1]))
  have hF : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (f s) s := fun s hs ↦ by
    have hpos1 : 0 < s + (i : ℝ) - 1 := by linarith [hs.1]
    have hpos2 : 0 < s + (i : ℝ) := by linarith [hs.1]
    have hd1 : HasDerivAt (fun z : ℝ ↦ z + (i : ℝ) - 1) 1 s := by
      simpa using ((hasDerivAt_id s).add_const (i : ℝ)).sub_const 1
    have hd2 : HasDerivAt (fun z : ℝ ↦ z + (i : ℝ)) 1 s := by
      simpa using (hasDerivAt_id s).add_const (i : ℝ)
    refine ((hd1.div hd2 hpos2.ne').log (div_pos hpos1 hpos2).ne' |>.const_mul c).congr_deriv ?_
    rw [hprod_eq s hs.1]
    simp only [Pi.div_apply]
    field_simp
  have hdens_nn : ∀ x : I, 0 ≤ renyiDensity N (x : ℝ) := fun x ↦ by
    rw [renyiDensity_def]
    exact div_nonneg (inv_nonneg.2 (Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))))
      (by linarith [x.2.1])
  let gNN : I → ℝ≥0 := fun x ↦ ⟨renyiDensity N (x : ℝ), hdens_nn x⟩
  have hgNN_meas : Measurable gNN := by
    refine Measurable.subtype_mk ?_
    simp_rw [renyiDensity_def]
    exact measurable_const.div
      ((measurable_subtype_coe.add measurable_const).sub measurable_const)
  have hrm_eq : renyiMeasure N = (volume : Measure I).withDensity (fun x : I ↦ (gNN x : ℝ≥0∞)) := by
    rw [renyiMeasure_def]
    congr 1; ext x
    exact ENNReal.ofReal_eq_coe_nnreal (hdens_nn x)
  have hsmul_f : ∀ x : I, gNN x • renyiTransProb N i (x : ℝ) = f (x : ℝ) := fun _ ↦ rfl
  have hint_m : (∫ s in Set.Iio θ, renyiTransProb N i (s : ℝ) ∂(renyiMeasure N)) =
      ∫ s in Set.Ico (0 : ℝ) (θ : ℝ), f s := by
    rw [hIio_eq, hrm_eq, setIntegral_withDensity_eq_setIntegral_smul hgNN_meas _ measurableSet_Ico]
    simp_rw [hsmul_f]
    rw [← hpre, ← setIntegral_map measurableSet_Ico hf_meas.aestronglyMeasurable
        measurable_subtype_coe.aemeasurable, unitInterval.measurePreserving_coe.map_eq,
      Measure.restrict_restrict measurableSet_Ico, Set.inter_eq_self_of_subset_left hsub]
  have hsub_uIcc : Set.uIcc (0 : ℝ) (θ : ℝ) ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le θ.2.1]; exact Set.Icc_subset_Icc le_rfl θ.2.2
  rw [hint_m, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le θ.2.1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hF s (hsub_uIcc hs))
      ((hf_cont.mono (Set.Icc_subset_Icc le_rfl θ.2.2)).intervalIntegrable_of_Icc θ.2.1),
    renyiCDF_eq_log hN, renyiCDF_eq_log hN]
  dsimp [F, c]
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hi_pos : (0 : ℝ) < i := by linarith
  have hi1_pos : (0 : ℝ) < (i : ℝ) - 1 := by linarith
  have hθi_pos : (0 : ℝ) < (θ : ℝ) + (i : ℝ) := by linarith [θ.2.1]
  have hθi1_pos : (0 : ℝ) < (θ : ℝ) + (i : ℝ) - 1 := by linarith [θ.2.1]
  have hbr_θ : ((renyiBranch N i θ : ℝ) + (N : ℝ) - 1) / ((N : ℝ) - 1) =
      (N : ℝ) / ((N : ℝ) - 1) * (((θ : ℝ) + (i : ℝ) - 1) / ((θ : ℝ) + (i : ℝ))) := by
    rw [coe_renyiBranch hN1 hi θ]; field_simp; ring
  have hbr_0 : ((renyiBranch N i 0 : ℝ) + (N : ℝ) - 1) / ((N : ℝ) - 1) =
      (N : ℝ) / ((N : ℝ) - 1) * (((i : ℝ) - 1) / (i : ℝ)) := by
    rw [coe_renyiBranch hN1 hi 0, Set.Icc.coe_zero, zero_add]
    have h1 : 1 - (N : ℝ) / (i : ℝ) + (N : ℝ) - 1 = (N : ℝ) * ((i : ℝ) - 1) / (i : ℝ) := by
      field_simp; ring
    rw [h1]; ring
  have hlog1 :
      Real.log ((N : ℝ) / ((N : ℝ) - 1) * (((θ : ℝ) + (i : ℝ) - 1) / ((θ : ℝ) + (i : ℝ)))) =
      Real.log ((N : ℝ) / ((N : ℝ) - 1)) +
        (Real.log ((θ : ℝ) + (i : ℝ) - 1) - Real.log ((θ : ℝ) + (i : ℝ))) := by
    rw [Real.log_mul (div_pos hN_pos hN1_pos).ne' (div_pos hθi1_pos hθi_pos).ne',
      Real.log_div hθi1_pos.ne' hθi_pos.ne']
  have hlog0 : Real.log ((N : ℝ) / ((N : ℝ) - 1) * (((i : ℝ) - 1) / (i : ℝ))) =
      Real.log ((N : ℝ) / ((N : ℝ) - 1)) + (Real.log ((i : ℝ) - 1) - Real.log (i : ℝ)) := by
    rw [Real.log_mul (div_pos hN_pos hN1_pos).ne' (div_pos hi1_pos hi_pos).ne',
      Real.log_div hi1_pos.ne' hi_pos.ne']
  rw [zero_add, Real.log_div hθi1_pos.ne' hθi_pos.ne', Real.log_div hi1_pos.ne' hi_pos.ne',
    hbr_θ, hbr_0, hlog1, hlog0]
  ring

end Papers.arxiv_2309_12649
end
