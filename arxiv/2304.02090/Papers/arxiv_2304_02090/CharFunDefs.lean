module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Kuznetsova, "Uniform stability of
   recovering the Sturm-Liouville operators with frozen argument", arXiv:2304.02090,
   https://arxiv.org/abs/2304.02090v1, DOI: https://doi.org/10.1007/s00025-023-01945-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2304_02090.Defs
public import Papers.arxiv_2304_02090.OperatorDefs

import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Sturm–Liouville Operators with Frozen Argument: Characteristic Function and Spectrum Predicates

Entire characteristic function $\Delta(\lambda)$ and spectral sequence predicates in Lean with
standard Lean axioms for Maria Kuznetsova, *Uniform stability of recovering the Sturm-Liouville
operators with frozen argument* (`arXiv:2304.02090v1`, `main.tex`).

## Main declarations

* **Characteristic function**: `Papers.arxiv_2304_02090.cosSqrt`,
  `Papers.arxiv_2304_02090.sincSqrt`, `Papers.arxiv_2304_02090.unperturbedCharFun`,
  `Papers.arxiv_2304_02090.charFun`, `Papers.arxiv_2304_02090.charFun_zero_potential`,
  `Papers.arxiv_2304_02090.charFun_sq_of_ne_zero`,
  `Papers.arxiv_2304_02090.differentiable_charFun`.
* **Spectrum predicates**: `Papers.arxiv_2304_02090.IsSpectralRootSeq`,
  `Papers.arxiv_2304_02090.IsSpectrumSeq`,
  `Papers.arxiv_2304_02090.IsSpectralRootSeq.memℓp_weighted`,
  `Papers.arxiv_2304_02090.IsSpectralRootSeq.ell2SeqNorm_le_weightedSpecNorm`,
  `Papers.arxiv_2304_02090.IsSpectralRootSeq.ell2SeqNorm_diff_le_weightedSpecNorm`,
  `Papers.arxiv_2304_02090.IsSpectrumSeq.memℓp_weighted_zero_zero`,
  `Papers.arxiv_2304_02090.IsSpectrumSeq.ell2SeqNorm_le_weightedSpecNorm_zero_zero`,
  `Papers.arxiv_2304_02090.IsSpectrumSeq.ell2SeqNorm_diff_le_weightedSpecNorm_zero_zero`.

## Source correspondence

* `main.tex` (`arXiv:2304.02090v1`):
  - Section 1, `\eqref{main asymp}` (`lines 78–87`): `IsSpectralRootSeq`, `IsSpectrumSeq`.
  - Section 2, Preliminaries (`lines 135–142`): `cosSqrt`, `sincSqrt`, `unperturbedCharFun`,
    `charFun`, `charFun_sq_of_ne_zero`, `differentiable_charFun`.
  - Section 3 (`lines 227–228, 252, 270–278`):
    `IsSpectralRootSeq.ell2SeqNorm_le_weightedSpecNorm`,
    `IsSpectralRootSeq.ell2SeqNorm_diff_le_weightedSpecNorm`,
    `IsSpectrumSeq.ell2SeqNorm_le_weightedSpecNorm_zero_zero`,
    `IsSpectrumSeq.ell2SeqNorm_diff_le_weightedSpecNorm_zero_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02090

open Filter MeasureTheory PaperLib Set
open scoped ContDiff ENNReal Interval Topology lp

/-! ### 1. Entire characteristic function $\Delta(\lambda)$ -/

/-- Even-power entire cosine kernel $\sum_{m=0}^\infty (-1)^m (c^2 \mu)^m / (2m)!$, satisfying
`cosSqrt c (ρ ^ 2) = Complex.cos (c * ρ)`. -/
noncomputable def cosSqrt (c : ℝ) (μ : ℂ) : ℂ :=
  ∑' m : ℕ, (-1 : ℂ) ^ m * ((c : ℂ) ^ 2 * μ) ^ m / (Nat.factorial (2 * m) : ℂ)

theorem cosSqrt_def (c : ℝ) (μ : ℂ) :
    cosSqrt c μ =
      ∑' m : ℕ, (-1 : ℂ) ^ m * ((c : ℂ) ^ 2 * μ) ^ m / (Nat.factorial (2 * m) : ℂ) := by rfl

/-- Even-power entire sinc kernel $c \sum_{m=0}^\infty (-1)^m (c^2 \mu)^m / (2m + 1)!$, satisfying
`sincSqrt c (ρ ^ 2) = c * Complex.sinc (c * ρ)`. -/
noncomputable def sincSqrt (c : ℝ) (μ : ℂ) : ℂ :=
  (c : ℂ) * ∑' m : ℕ, (-1 : ℂ) ^ m * ((c : ℂ) ^ 2 * μ) ^ m / (Nat.factorial (2 * m + 1) : ℂ)

theorem sincSqrt_def (c : ℝ) (μ : ℂ) :
    sincSqrt c μ = (c : ℂ) *
      ∑' m : ℕ, (-1 : ℂ) ^ m * ((c : ℂ) ^ 2 * μ) ^ m / (Nat.factorial (2 * m + 1) : ℂ) := by rfl

@[simp, grind =] theorem cosSqrt_sq (c : ℝ) (ρ : ℂ) :
    cosSqrt c (ρ ^ 2) = Complex.cos ((c : ℂ) * ρ) := by
  rw [cosSqrt_def, Complex.cos_eq_tsum]; refine tsum_congr fun m ↦ ?_
  rw [show (c : ℂ) ^ 2 * ρ ^ 2 = ((c : ℂ) * ρ) ^ 2 by ring, ← pow_mul]

@[simp, grind =] theorem sincSqrt_sq (c : ℝ) (ρ : ℂ) :
    sincSqrt c (ρ ^ 2) = (c : ℂ) * Complex.sinc ((c : ℂ) * ρ) := by
  rw [sincSqrt_def, ← (Complex.hasSum_sinc ((c : ℂ) * ρ)).tsum_eq]
  congr 1; refine tsum_congr fun m ↦ ?_
  rw [show (c : ℂ) ^ 2 * ρ ^ 2 = ((c : ℂ) * ρ) ^ 2 by ring, ← pow_mul]

/-- Away from $\rho = 0$, `sincSqrt c (ρ ^ 2) = Complex.sin (c * ρ) / ρ`. -/
theorem sincSqrt_sq_of_ne_zero {ρ : ℂ} (hρ : ρ ≠ 0) (c : ℝ) :
    sincSqrt c (ρ ^ 2) = Complex.sin ((c : ℂ) * ρ) / ρ := by
  rw [sincSqrt_sq]
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Complex.sinc_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) hρ)]
    field_simp [Complex.ofReal_ne_zero.mpr hc, hρ]

private lemma cosSqrt_eq_unit (c : ℝ) (μ : ℂ) : cosSqrt c μ = cosSqrt 1 ((c : ℂ) ^ 2 * μ) := by
  simp [cosSqrt_def]

private lemma sincSqrt_eq_unit (c : ℝ) (μ : ℂ) :
    sincSqrt c μ = (c : ℂ) * sincSqrt 1 ((c : ℂ) ^ 2 * μ) := by simp [sincSqrt_def]

private lemma contDiff_of_factorial_bound {coeff : ℕ → ℂ} {f : ℂ → ℂ}
    (hbound : ∀ m : ℕ, ‖coeff m‖ ≤ (Nat.factorial m : ℝ)⁻¹)
    (hf : ∀ y : ℂ, f y = ∑' m : ℕ, coeff m * y ^ m) : ContDiff ℂ ⊤ f := by
  let p := FormalMultilinearSeries.ofScalars ℂ coeff
  have hrad : p.radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
    refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact (mul_le_mul_of_nonneg_right (hbound m) (by positivity)).trans_eq (by ring)
  have hfps : HasFPowerSeriesOnBall f p 0 ⊤ := by
    refine ⟨hrad ▸ le_rfl, WithTop.top_pos, fun {y} _ ↦ ?_⟩
    rw [zero_add, hf y]
    have hsum : Summable (fun m : ℕ ↦ coeff m * y ^ m) := by
      refine Summable.of_norm ((Real.summable_pow_div_factorial ‖y‖).of_nonneg_of_le
        (fun _ ↦ by positivity) fun m ↦ ?_)
      rw [norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right (hbound m) (by positivity)).trans_eq (by ring)
    exact hsum.hasSum.congr_fun fun m ↦ by dsimp [p]; simp [mul_comm]
  exact contDiff_iff_contDiffAt.mpr fun z ↦ (hfps.analyticAt_of_mem (by simp)).contDiffAt

private lemma contDiff_cosSqrt_one : ContDiff ℂ ⊤ (cosSqrt 1) := by
  refine contDiff_of_factorial_bound
    (coeff := fun m ↦ (-1 : ℂ) ^ m / (Nat.factorial (2 * m) : ℂ)) (fun m ↦ ?_) (fun y ↦ ?_)
  · simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast, one_div]
    have hle : (Nat.factorial m : ℝ) ≤ (Nat.factorial (2 * m) : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : m ≤ 2 * m)
    have hpos : (0 : ℝ) < Nat.factorial m := by positivity
    gcongr
  · rw [cosSqrt_def]; simp [div_mul_eq_mul_div]

private lemma contDiff_sincSqrt_one : ContDiff ℂ ⊤ (sincSqrt 1) := by
  refine contDiff_of_factorial_bound
    (coeff := fun m ↦ (-1 : ℂ) ^ m / (Nat.factorial (2 * m + 1) : ℂ)) (fun m ↦ ?_) (fun y ↦ ?_)
  · simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast, one_div]
    have hle : (Nat.factorial m : ℝ) ≤ (Nat.factorial (2 * m + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : m ≤ 2 * m + 1)
    have hpos : (0 : ℝ) < Nat.factorial m := by positivity
    gcongr
  · rw [sincSqrt_def]; simp [div_mul_eq_mul_div]

/-- For every `c : ℝ`, `cosSqrt c` is entire on `ℂ`. -/
@[fun_prop] theorem differentiable_cosSqrt (c : ℝ) : Differentiable ℂ (cosSqrt c) := by
  rw [funext (cosSqrt_eq_unit c)]
  exact (contDiff_cosSqrt_one.differentiable (by simp)).comp (by fun_prop)

/-- For every `c : ℝ`, `sincSqrt c` is entire on `ℂ`. -/
@[fun_prop] theorem differentiable_sincSqrt (c : ℝ) : Differentiable ℂ (sincSqrt c) := by
  rw [funext (sincSqrt_eq_unit c)]
  exact ((contDiff_sincSqrt_one.differentiable (by simp)).comp (by fun_prop)).const_mul _

/-- Joint continuity of `(c, μ) ↦ cosSqrt c μ` on `ℝ × ℂ`. -/
@[fun_prop] theorem continuous_uncurry_cosSqrt :
    Continuous (fun p : ℝ × ℂ ↦ cosSqrt p.1 p.2) := by
  rw [show (fun p : ℝ × ℂ ↦ cosSqrt p.1 p.2) =
      fun p : ℝ × ℂ ↦ cosSqrt 1 ((p.1 : ℂ) ^ 2 * p.2) from
    funext fun p ↦ cosSqrt_eq_unit p.1 p.2]
  exact contDiff_cosSqrt_one.continuous.comp (by fun_prop)

/-- Joint continuity of `(c, μ) ↦ sincSqrt c μ` on `ℝ × ℂ`. -/
@[fun_prop] theorem continuous_uncurry_sincSqrt :
    Continuous (fun p : ℝ × ℂ ↦ sincSqrt p.1 p.2) := by
  rw [show (fun p : ℝ × ℂ ↦ sincSqrt p.1 p.2) =
      fun p : ℝ × ℂ ↦ (p.1 : ℂ) * sincSqrt 1 ((p.1 : ℂ) ^ 2 * p.2) from
    funext fun p ↦ sincSqrt_eq_unit p.1 p.2]
  exact (Complex.continuous_ofReal.comp continuous_fst).mul
    (contDiff_sincSqrt_one.continuous.comp (by fun_prop))

/-- Unperturbed entire characteristic function $\Delta_0(\mu)$ ($q = 0$) for boundary orders
$\alpha, \beta \in \{0, 1\}$. -/
noncomputable def unperturbedCharFun (α β : Fin 2) (μ : ℂ) : ℂ :=
  match α, β with
  | 0, 0 => sincSqrt Real.pi μ
  | 0, 1 => cosSqrt Real.pi μ
  | 1, 0 => -cosSqrt Real.pi μ
  | 1, 1 => μ * sincSqrt Real.pi μ

theorem unperturbedCharFun_def (α β : Fin 2) (μ : ℂ) :
    unperturbedCharFun α β μ =
      match α, β with
      | 0, 0 => sincSqrt Real.pi μ
      | 0, 1 => cosSqrt Real.pi μ
      | 1, 0 => -cosSqrt Real.pi μ
      | 1, 1 => μ * sincSqrt Real.pi μ := by rfl

@[simp, grind =] theorem unperturbedCharFun_zero_zero (μ : ℂ) :
    unperturbedCharFun 0 0 μ = sincSqrt Real.pi μ := by rfl

@[simp, grind =] theorem unperturbedCharFun_zero_one (μ : ℂ) :
    unperturbedCharFun 0 1 μ = cosSqrt Real.pi μ := by rfl

@[simp, grind =] theorem unperturbedCharFun_one_zero (μ : ℂ) :
    unperturbedCharFun 1 0 μ = -cosSqrt Real.pi μ := by rfl

@[simp, grind =] theorem unperturbedCharFun_one_one (μ : ℂ) :
    unperturbedCharFun 1 1 μ = μ * sincSqrt Real.pi μ := by rfl

/-- Entire characteristic function $\Delta(\mu)$ of $\mathcal{B}_{a,\alpha,\beta}(q)$. -/
noncomputable def charFun (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ : ℂ) : ℂ :=
  match α, β with
  | 0, 0 => sincSqrt Real.pi μ +
      sincSqrt (Real.pi - a) μ * (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * sincSqrt t μ) +
      sincSqrt a μ * (∫ t in a..Real.pi, (q : ℝ → ℂ) t * sincSqrt (Real.pi - t) μ)
  | 0, 1 => cosSqrt Real.pi μ +
      cosSqrt (Real.pi - a) μ * (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * sincSqrt t μ) +
      sincSqrt a μ * (∫ t in a..Real.pi, (q : ℝ → ℂ) t * cosSqrt (Real.pi - t) μ)
  | 1, 0 => -cosSqrt Real.pi μ -
      (sincSqrt (Real.pi - a) μ * (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * cosSqrt t μ) +
        cosSqrt a μ * (∫ t in a..Real.pi, (q : ℝ → ℂ) t * sincSqrt (Real.pi - t) μ))
  | 1, 1 => μ * sincSqrt Real.pi μ -
      (cosSqrt (Real.pi - a) μ * (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * cosSqrt t μ) +
        cosSqrt a μ * (∫ t in a..Real.pi, (q : ℝ → ℂ) t * cosSqrt (Real.pi - t) μ))

theorem charFun_def (q : PotentialL2) (a : ℝ) (α β : Fin 2) (μ : ℂ) :
    charFun q a α β μ =
      match α, β with
      | 0, 0 => sincSqrt Real.pi μ +
          sincSqrt (Real.pi - a) μ * (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * sincSqrt t μ) +
          sincSqrt a μ * (∫ t in a..Real.pi, (q : ℝ → ℂ) t * sincSqrt (Real.pi - t) μ)
      | 0, 1 => cosSqrt Real.pi μ +
          cosSqrt (Real.pi - a) μ * (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * sincSqrt t μ) +
          sincSqrt a μ * (∫ t in a..Real.pi, (q : ℝ → ℂ) t * cosSqrt (Real.pi - t) μ)
      | 1, 0 => -cosSqrt Real.pi μ -
          (sincSqrt (Real.pi - a) μ * (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * cosSqrt t μ) +
            cosSqrt a μ * (∫ t in a..Real.pi, (q : ℝ → ℂ) t * sincSqrt (Real.pi - t) μ))
      | 1, 1 => μ * sincSqrt Real.pi μ -
          (cosSqrt (Real.pi - a) μ * (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * cosSqrt t μ) +
            cosSqrt a μ * (∫ t in a..Real.pi, (q : ℝ → ℂ) t * cosSqrt (Real.pi - t) μ)) := by rfl

@[simp, grind =] theorem charFun_zero_zero (q : PotentialL2) (a : ℝ) (μ : ℂ) :
    charFun q a 0 0 μ = sincSqrt Real.pi μ +
      sincSqrt (Real.pi - a) μ * (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * sincSqrt t μ) +
      sincSqrt a μ * (∫ t in a..Real.pi, (q : ℝ → ℂ) t * sincSqrt (Real.pi - t) μ) := by rfl

@[simp, grind =] theorem charFun_zero_one (q : PotentialL2) (a : ℝ) (μ : ℂ) :
    charFun q a 0 1 μ = cosSqrt Real.pi μ +
      cosSqrt (Real.pi - a) μ * (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * sincSqrt t μ) +
      sincSqrt a μ * (∫ t in a..Real.pi, (q : ℝ → ℂ) t * cosSqrt (Real.pi - t) μ) := by rfl

@[simp, grind =] theorem charFun_one_zero (q : PotentialL2) (a : ℝ) (μ : ℂ) :
    charFun q a 1 0 μ = -cosSqrt Real.pi μ -
      (sincSqrt (Real.pi - a) μ * (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * cosSqrt t μ) +
        cosSqrt a μ * (∫ t in a..Real.pi, (q : ℝ → ℂ) t * sincSqrt (Real.pi - t) μ)) := by rfl

@[simp, grind =] theorem charFun_one_one (q : PotentialL2) (a : ℝ) (μ : ℂ) :
    charFun q a 1 1 μ = μ * sincSqrt Real.pi μ -
      (cosSqrt (Real.pi - a) μ * (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * cosSqrt t μ) +
        cosSqrt a μ * (∫ t in a..Real.pi, (q : ℝ → ℂ) t * cosSqrt (Real.pi - t) μ)) := by rfl

/-- For the zero potential $q = 0$ and $a \in [0, \pi]$, `charFun 0 a α β` reduces to
`unperturbedCharFun α β`. -/
theorem charFun_zero_potential {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi) (α β : Fin 2)
    (μ : ℂ) : charFun 0 a α β μ = unperturbedCharFun α β μ := by
  have h0 := left_mem_Icc.mpr Real.pi_pos.le; have hpi := right_mem_Icc.mpr Real.pi_pos.le
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
  · rw [charFun_zero_zero, integral_potentialL2_zero_mul h0 ha,
      integral_potentialL2_zero_mul ha hpi]; simp
  · rw [charFun_zero_one, integral_potentialL2_zero_mul h0 ha,
      integral_potentialL2_zero_mul ha hpi]; simp
  · rw [charFun_one_zero, integral_potentialL2_zero_mul h0 ha,
      integral_potentialL2_zero_mul ha hpi]; simp
  · rw [charFun_one_one, integral_potentialL2_zero_mul h0 ha,
      integral_potentialL2_zero_mul ha hpi]; simp

/-- Explicit trigonometric representation of $\Delta(\rho^2)$ for $\rho \ne 0$, matching the
characteristic function formula across all four boundary orders $\alpha, \beta \in \{0, 1\}$. -/
theorem charFun_sq_of_ne_zero (q : PotentialL2) (a : ℝ) (α β : Fin 2) {ρ : ℂ} (hρ : ρ ≠ 0) :
    charFun q a α β (ρ ^ 2) =
      (-1 : ℂ) ^ ((α : ℕ) * (1 - (β : ℕ))) * trigMode (modeDiff α β) ((Real.pi : ℂ) * ρ) /
          ρ ^ ((1 : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ)) +
        (-1 : ℂ) ^ (α : ℕ) *
          (trigMode β (((Real.pi - a : ℝ) : ℂ) * ρ) /
              ρ ^ ((2 : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ)) *
              (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * trigMode α ((t : ℂ) * ρ)) +
            trigMode α ((a : ℂ) * ρ) /
              ρ ^ ((2 : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ)) *
              (∫ t in a..Real.pi,
                (q : ℝ → ℂ) t * trigMode β (((Real.pi - t : ℝ) : ℂ) * ρ))) := by
  have hsinc_int : ∀ (u v : ℝ) (g : ℝ → ℝ),
      (∫ t in u..v, (q : ℝ → ℂ) t * sincSqrt (g t) (ρ ^ 2)) =
        (∫ t in u..v, (q : ℝ → ℂ) t * Complex.sin ((g t : ℂ) * ρ)) / ρ := fun u v g ↦ by
    simp_rw [sincSqrt_sq_of_ne_zero hρ, ← mul_div_assoc]; exact intervalIntegral.integral_div ρ _
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
  · rw [charFun_zero_zero, hsinc_int, hsinc_int]
    simp only [sincSqrt_sq_of_ne_zero hρ, Fin.val_zero, zero_mul, pow_zero, one_mul,
      modeDiff_zero_zero, trigMode_zero, Nat.cast_zero, sub_zero, zpow_one,
      show ((2 : ℤ) - 0) = (2 : ℤ) by norm_num, zpow_two, div_eq_mul_inv]
    ring
  · rw [charFun_zero_one, hsinc_int]
    simp only [cosSqrt_sq, sincSqrt_sq_of_ne_zero hρ, Fin.val_zero, Fin.val_one, zero_mul,
      pow_zero, one_mul, modeDiff_zero_one, trigMode_one, trigMode_zero, Nat.cast_zero,
      Nat.cast_one, sub_zero, sub_self, zpow_zero, show ((2 : ℤ) - 1) = (1 : ℤ) by norm_num,
      zpow_one, div_eq_mul_inv, inv_one]
    ring
  · rw [charFun_one_zero, hsinc_int]
    simp only [cosSqrt_sq, sincSqrt_sq_of_ne_zero hρ, Fin.val_one, Fin.val_zero, Nat.sub_zero,
      mul_one, pow_one, modeDiff_one_zero, trigMode_one, trigMode_zero, Nat.cast_one,
      Nat.cast_zero, sub_zero, sub_self, zpow_zero, show ((2 : ℤ) - 1) = (1 : ℤ) by norm_num,
      zpow_one, div_eq_mul_inv, inv_one]
    ring
  · rw [charFun_one_one]
    simp only [cosSqrt_sq, sincSqrt_sq_of_ne_zero hρ, Fin.val_one, Nat.sub_self, mul_zero,
      pow_zero, one_mul, pow_one, modeDiff_one_one, trigMode_zero, trigMode_one, Nat.cast_one,
      sub_self, zero_sub, zpow_neg_one, show ((2 : ℤ) - 1 - 1) = (0 : ℤ) by norm_num,
      zpow_zero, div_eq_mul_inv, inv_inv, inv_one]
    rw [show ρ ^ 2 * (Complex.sin ((Real.pi : ℂ) * ρ) * ρ⁻¹) =
      Complex.sin ((Real.pi : ℂ) * ρ) * (ρ * (ρ * ρ⁻¹)) by ring, mul_inv_cancel₀ hρ]
    ring

/-- The unperturbed characteristic function `unperturbedCharFun α β` is entire on `ℂ`. -/
@[fun_prop] theorem differentiable_unperturbedCharFun (α β : Fin 2) :
    Differentiable ℂ (unperturbedCharFun α β) := by
  fin_cases α <;> fin_cases β <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact differentiable_sincSqrt Real.pi
  · exact differentiable_cosSqrt Real.pi
  · exact (differentiable_cosSqrt Real.pi).neg
  · exact differentiable_id.mul (differentiable_sincSqrt Real.pi)

private lemma differentiable_parametric_kernel_integral (q : PotentialL2) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) Real.pi) (hv : v ∈ Icc (0 : ℝ) Real.pi)
    {K : ℝ → ℂ → ℂ} {dK : ℝ → ℂ → ℂ} (g : ℝ → ℝ)
    (hK_cont : Continuous (fun p : ℝ × ℂ ↦ K (g p.1) p.2))
    (hdK_cont : Continuous (fun p : ℝ × ℂ ↦ dK (g p.1) p.2))
    (hK_deriv : ∀ t : ℝ, ∀ μ : ℂ, HasDerivAt (K (g t)) (dK (g t) μ) μ) :
    Differentiable ℂ (fun μ : ℂ ↦ ∫ t in u..v, (q : ℝ → ℂ) t * K (g t) μ) := by
  intro μ₀
  let F : ℂ → ℝ → ℂ := fun μ t ↦ (q : ℝ → ℂ) t * K (g t) μ
  let F' : ℂ → ℝ → ℂ := fun μ t ↦ (q : ℝ → ℂ) t * dK (g t) μ
  obtain ⟨M, hM⟩ := (isCompact_uIcc.prod (isCompact_closedBall μ₀ 1)).exists_bound_of_continuousOn
    hdK_cont.continuousOn
  have hq_int := intervalIntegrable_potentialL2 q hu hv
  have hF_meas : ∀ᶠ μ in 𝓝 μ₀, AEStronglyMeasurable (F μ) (volume.restrict (Ι u v)) :=
    Eventually.of_forall fun μ ↦
      (intervalIntegrable_iff.mp
        (hq_int.mul_continuousOn (hK_cont.comp (Continuous.prodMk_left μ)).continuousOn)
        ).aestronglyMeasurable
  have hF_int := hq_int.mul_continuousOn (hK_cont.comp (Continuous.prodMk_left μ₀)).continuousOn
  have hF'_meas : AEStronglyMeasurable (F' μ₀) (volume.restrict (Ι u v)) :=
    (intervalIntegrable_iff.mp
      (hq_int.mul_continuousOn (hdK_cont.comp (Continuous.prodMk_left μ₀)).continuousOn)
      ).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι u v → ∀ μ ∈ Metric.closedBall μ₀ 1,
      ‖F' μ t‖ ≤ M * ‖(q : ℝ → ℂ) t‖ :=
    ae_of_all _ fun t ht μ hμ ↦ by
      calc ‖F' μ t‖ = ‖(q : ℝ → ℂ) t‖ * ‖dK (g t) μ‖ := norm_mul _ _
        _ ≤ ‖(q : ℝ → ℂ) t‖ * M :=
            mul_le_mul_of_nonneg_left (hM (t, μ) ⟨Ioc_subset_Icc_self ht, hμ⟩) (norm_nonneg _)
        _ = M * ‖(q : ℝ → ℂ) t‖ := mul_comm _ _
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι u v → ∀ μ ∈ Metric.closedBall μ₀ 1,
      HasDerivAt (fun z ↦ F z t) (F' μ t) μ :=
    ae_of_all _ fun t _ μ _ ↦ (hK_deriv t μ).const_mul ((q : ℝ → ℂ) t)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds μ₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound
    (hq_int.norm.const_mul M) h_diff).2.differentiableAt

private lemma differentiable_integral_cosSqrt (q : PotentialL2) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) Real.pi) (hv : v ∈ Icc (0 : ℝ) Real.pi) (g : ℝ → ℝ) (hg : Continuous g) :
    Differentiable ℂ (fun μ : ℂ ↦ ∫ t in u..v, (q : ℝ → ℂ) t * cosSqrt (g t) μ) := by
  have hd1_cont := contDiff_cosSqrt_one.continuous_deriv (by simp)
  have hgC : Continuous (fun p : ℝ × ℂ ↦ (g p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (hg.comp continuous_fst)
  refine differentiable_parametric_kernel_integral q hu hv g
    (dK := fun c μ ↦ deriv (cosSqrt 1) ((c : ℂ) ^ 2 * μ) * (c : ℂ) ^ 2)
    (continuous_uncurry_cosSqrt.comp (hg.prodMap continuous_id))
    ((hd1_cont.comp ((hgC.pow 2).mul continuous_snd)).mul (hgC.pow 2)) fun t μ ↦ ?_
  rw [funext (cosSqrt_eq_unit (g t))]
  exact (contDiff_cosSqrt_one.differentiable (by simp)).differentiableAt.hasDerivAt.comp μ
    (by simpa using (hasDerivAt_id μ).const_mul ((g t : ℂ) ^ 2))

private lemma differentiable_integral_sincSqrt (q : PotentialL2) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) Real.pi) (hv : v ∈ Icc (0 : ℝ) Real.pi)
    (g : ℝ → ℝ) (hg : Continuous g) :
    Differentiable ℂ (fun μ : ℂ ↦ ∫ t in u..v, (q : ℝ → ℂ) t * sincSqrt (g t) μ) := by
  have hd1_cont := contDiff_sincSqrt_one.continuous_deriv (by simp)
  have hgC : Continuous (fun p : ℝ × ℂ ↦ (g p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (hg.comp continuous_fst)
  refine differentiable_parametric_kernel_integral q hu hv g
    (dK := fun c μ ↦ (c : ℂ) * (deriv (sincSqrt 1) ((c : ℂ) ^ 2 * μ) * (c : ℂ) ^ 2))
    (continuous_uncurry_sincSqrt.comp (hg.prodMap continuous_id))
    (hgC.mul ((hd1_cont.comp ((hgC.pow 2).mul continuous_snd)).mul (hgC.pow 2))) fun t μ ↦ ?_
  rw [funext (sincSqrt_eq_unit (g t))]
  exact ((contDiff_sincSqrt_one.differentiable (by simp)).differentiableAt.hasDerivAt.comp μ
    (by simpa using (hasDerivAt_id μ).const_mul ((g t : ℂ) ^ 2))).const_mul (g t : ℂ)

/-- For every potential `q : PotentialL2` and frozen point `a ∈ [0, π]`, the characteristic
function `charFun q a α β` is an entire function of `μ : ℂ`. -/
theorem differentiable_charFun (q : PotentialL2) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) (α β : Fin 2) : Differentiable ℂ (charFun q a α β) := by
  have h0 := left_mem_Icc.mpr Real.pi_pos.le; have hpi := right_mem_Icc.mpr Real.pi_pos.le
  have hsinc_0a := differentiable_integral_sincSqrt q h0 ha id continuous_id
  have hcos_0a := differentiable_integral_cosSqrt q h0 ha id continuous_id
  have hsinc_api := differentiable_integral_sincSqrt q ha hpi
    (fun t ↦ Real.pi - t) (continuous_const.sub continuous_id)
  have hcos_api := differentiable_integral_cosSqrt q ha hpi
    (fun t ↦ Real.pi - t) (continuous_const.sub continuous_id)
  fin_cases α <;> fin_cases β <;> dsimp [charFun]
  · exact ((differentiable_sincSqrt Real.pi).add
      ((differentiable_sincSqrt (Real.pi - a)).mul hsinc_0a)).add
      ((differentiable_sincSqrt a).mul hsinc_api)
  · exact ((differentiable_cosSqrt Real.pi).add
      ((differentiable_cosSqrt (Real.pi - a)).mul hsinc_0a)).add
      ((differentiable_sincSqrt a).mul hcos_api)
  · exact (differentiable_cosSqrt Real.pi).neg.sub
      (((differentiable_sincSqrt (Real.pi - a)).mul hcos_0a).add
        ((differentiable_cosSqrt a).mul hsinc_api))
  · exact (differentiable_id.mul (differentiable_sincSqrt Real.pi)).sub
      (((differentiable_cosSqrt (Real.pi - a)).mul hcos_0a).add
        ((differentiable_cosSqrt a).mul hcos_api))

/-! ### 2. Canonical spectrum predicates `IsSpectralRootSeq` and `IsSpectrumSeq` -/

/-- Predicate expressing that $\{\rho_n\}_{n \in \mathbb{N}_+}$ is a sequence of square roots of
the spectrum of $\mathcal{B}_{a,\alpha,\beta}(q)$ (counted with algebraic multiplicity) satisfying
$\rho_n = z_n + \frac{\nu_n}{n}\,\varphi_\alpha(a z_n)$ with $\{\nu_n\} \in \ell_2$. -/
def IsSpectralRootSeq (q : PotentialL2) (a : ℝ) (α β : Fin 2) (ρ : ℕ+ → ℂ) : Prop :=
  (∀ μ : ℂ, {n : ℕ+ | (ρ n) ^ 2 = μ}.Finite ∧
      {n : ℕ+ | (ρ n) ^ 2 = μ}.ncard = algebraicMultiplicity q a α β μ) ∧
    ∃ ν : ℕ+ → ℂ, Memℓp ν 2 ∧
      ∀ n : ℕ+, ρ n = (asympNode α β n : ℂ) +
        (ν n / ((n : ℕ) : ℂ)) * trigMode α ((a * asympNode α β n : ℝ) : ℂ)

theorem isSpectralRootSeq_def (q : PotentialL2) (a : ℝ) (α β : Fin 2) (ρ : ℕ+ → ℂ) :
    IsSpectralRootSeq q a α β ρ =
      ((∀ μ : ℂ, {n : ℕ+ | (ρ n) ^ 2 = μ}.Finite ∧
          {n : ℕ+ | (ρ n) ^ 2 = μ}.ncard = algebraicMultiplicity q a α β μ) ∧
        ∃ ν : ℕ+ → ℂ, Memℓp ν 2 ∧
          ∀ n : ℕ+, ρ n = (asympNode α β n : ℂ) +
            (ν n / ((n : ℕ) : ℂ)) * trigMode α ((a * asympNode α β n : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem isSpectralRootSeq_iff {q : PotentialL2} {a : ℝ} {α β : Fin 2}
    {ρ : ℕ+ → ℂ} :
    IsSpectralRootSeq q a α β ρ ↔
      (∀ μ : ℂ, {n : ℕ+ | (ρ n) ^ 2 = μ}.Finite ∧
          {n : ℕ+ | (ρ n) ^ 2 = μ}.ncard = algebraicMultiplicity q a α β μ) ∧
        ∃ ν : ℕ+ → ℂ, Memℓp ν 2 ∧
          ∀ n : ℕ+, ρ n = (asympNode α β n : ℂ) +
            (ν n / ((n : ℕ) : ℂ)) * trigMode α ((a * asympNode α β n : ℝ) : ℂ) := by rfl

/-- Predicate expressing that $\{\Lambda_n\}_{n \in \mathbb{N}_+}$ is the spectrum of
$\mathcal{B}_{a,\alpha,\beta}(q)$ (counted with algebraic multiplicity) admitting a spectral square
root sequence `IsSpectralRootSeq q a α β ρ` with $\Lambda_n = \rho_n^2$. -/
def IsSpectrumSeq (q : PotentialL2) (a : ℝ) (α β : Fin 2) (Λ : ℕ+ → ℂ) : Prop :=
  ∃ ρ : ℕ+ → ℂ, IsSpectralRootSeq q a α β ρ ∧ ∀ n : ℕ+, Λ n = (ρ n) ^ 2

theorem isSpectrumSeq_def (q : PotentialL2) (a : ℝ) (α β : Fin 2) (Λ : ℕ+ → ℂ) :
    IsSpectrumSeq q a α β Λ =
      (∃ ρ : ℕ+ → ℂ, IsSpectralRootSeq q a α β ρ ∧ ∀ n : ℕ+, Λ n = (ρ n) ^ 2) := by rfl

@[simp, grind =] theorem isSpectrumSeq_iff {q : PotentialL2} {a : ℝ} {α β : Fin 2} {Λ : ℕ+ → ℂ} :
    IsSpectrumSeq q a α β Λ ↔
      ∃ ρ : ℕ+ → ℂ, IsSpectralRootSeq q a α β ρ ∧ ∀ n : ℕ+, Λ n = (ρ n) ^ 2 := by rfl

namespace IsSpectralRootSeq

/-- On $\Omega$, every spectral root sequence satisfies $\rho_n = z_n$. -/
theorem apply_eq_asympNode_of_mem_zeroTriggerSet {q : PotentialL2} {a : ℝ} {α β : Fin 2}
    {ρ : ℕ+ → ℂ} (hρ : IsSpectralRootSeq q a α β ρ) {n : ℕ+} (hn : n ∈ zeroTriggerSet a α β) :
    ρ n = (asympNode α β n : ℂ) := by
  obtain ⟨_, _, _, hEq⟩ := hρ; rw [hEq n, mem_zeroTriggerSet_iff.mp hn, mul_zero, add_zero]

/-- Finiteness of the weighted norm:
$\{n(\rho_n - z_n)/\varphi_\alpha(a z_n)\}_{n \in \overline{\Omega}} \in \ell_2$. -/
theorem memℓp_weighted {q : PotentialL2} {a : ℝ} {α β : Fin 2} {ρ : ℕ+ → ℂ}
    (hρ : IsSpectralRootSeq q a α β ρ) :
    Memℓp (weightedSpecSeq a α β (fun n : activeSpecSet a α β ↦
      ((n.1 : ℕ) : ℂ) * (ρ n.1 - (asympNode α β n.1 : ℂ)))) 2 := by
  obtain ⟨_, ν, hν, hEq⟩ := hρ
  have hsub : weightedSpecSeq a α β (fun n : activeSpecSet a α β ↦
      ((n.1 : ℕ) : ℂ) * (ρ n.1 - (asympNode α β n.1 : ℂ))) =
      fun n : activeSpecSet a α β ↦ ν n.1 := by
    ext n
    have hn0 : ((n.1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.1.ne_zero
    have hφ0 := trigMode_ne_zero_of_mem_activeSpecSet n
    rw [weightedSpecSeq_apply, hEq n.1, add_sub_cancel_left, ← mul_assoc,
      mul_div_cancel_right₀ _ hφ0, mul_div_cancel₀ _ hn0]
  rw [hsub]; exact memℓp_subtype hν (activeSpecSet a α β)

/-- The sequence $\{n(\rho_n - z_n)\}_{n \in \mathbb{N}_+}$ belongs to $\ell_2$. -/
theorem memℓp_nat_mul_sub {q : PotentialL2} {a : ℝ} {α β : Fin 2} {ρ : ℕ+ → ℂ}
    (hρ : IsSpectralRootSeq q a α β ρ) :
    Memℓp (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ n - (asympNode α β n : ℂ))) 2 :=
  memℓp_of_zero_on_zeroTriggerSet
    (fun n hn ↦ by rw [hρ.apply_eq_asympNode_of_mem_zeroTriggerSet hn, sub_self, mul_zero])
    hρ.memℓp_weighted

/-- The full $\ell_2$ norm of $\{n(\rho_n - z_n)\}_{n \in \mathbb{N}_+}$ equals its active
$\ell_2$ norm on $\overline{\Omega}$. -/
theorem ell2SeqNorm_eq_active {q : PotentialL2} {a : ℝ} {α β : Fin 2} {ρ : ℕ+ → ℂ}
    (hρ : IsSpectralRootSeq q a α β ρ) :
    ell2SeqNorm (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ n - (asympNode α β n : ℂ))) =
      ell2SeqNorm (fun n : activeSpecSet a α β ↦
        ((n.1 : ℕ) : ℂ) * (ρ n.1 - (asympNode α β n.1 : ℂ))) := by
  have h := ell2SeqNorm_eq_subtype_compl_of_zero_on hρ.memℓp_nat_mul_sub
    (S := zeroTriggerSet a α β)
    fun n hn ↦ by rw [hρ.apply_eq_asympNode_of_mem_zeroTriggerSet hn, sub_self, mul_zero]
  rwa [← activeSpecSet_def a α β] at h

/-- Bound $\|\{n(\rho_n - z_n)\}_{n \in \mathbb{N}_+}\|_{\ell_2} \le
\|\{n(\rho_n - z_n)\}_{n \in \overline{\Omega}}\|_{\mathbf{a}}$. -/
theorem ell2SeqNorm_le_weightedSpecNorm {q : PotentialL2} {a : ℝ} {α β : Fin 2} {ρ : ℕ+ → ℂ}
    (hρ : IsSpectralRootSeq q a α β ρ) :
    ell2SeqNorm (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ n - (asympNode α β n : ℂ))) ≤
      weightedSpecNorm a α β (fun n : activeSpecSet a α β ↦
        ((n.1 : ℕ) : ℂ) * (ρ n.1 - (asympNode α β n.1 : ℂ))) :=
  ell2SeqNorm_le_weightedSpecNorm_of_zero_on
    (fun n hn ↦ by rw [hρ.apply_eq_asympNode_of_mem_zeroTriggerSet hn, sub_self, mul_zero])
    hρ.memℓp_weighted

/-- For two spectral root sequences $\rho_1, \rho_2$ with the same $(a, \alpha, \beta)$, the
weighted difference $\{n(\rho_{1,n} - \rho_{2,n})/\varphi_\alpha(a z_n)\}_{n \in \overline{\Omega}}$
belongs to $\ell_2$. -/
theorem memℓp_weighted_diff {q₁ q₂ : PotentialL2} {a : ℝ} {α β : Fin 2} {ρ₁ ρ₂ : ℕ+ → ℂ}
    (hρ₁ : IsSpectralRootSeq q₁ a α β ρ₁) (hρ₂ : IsSpectralRootSeq q₂ a α β ρ₂) :
    Memℓp (weightedSpecSeq a α β (fun n : activeSpecSet a α β ↦
      ((n.1 : ℕ) : ℂ) * (ρ₁ n.1 - ρ₂ n.1))) 2 := by
  have hdiff : weightedSpecSeq a α β (fun n : activeSpecSet a α β ↦
      ((n.1 : ℕ) : ℂ) * (ρ₁ n.1 - ρ₂ n.1)) =
      weightedSpecSeq a α β (fun n : activeSpecSet a α β ↦
        ((n.1 : ℕ) : ℂ) * (ρ₁ n.1 - (asympNode α β n.1 : ℂ))) -
      weightedSpecSeq a α β (fun n : activeSpecSet a α β ↦
        ((n.1 : ℕ) : ℂ) * (ρ₂ n.1 - (asympNode α β n.1 : ℂ))) := by
    ext n; simp only [Pi.sub_apply, weightedSpecSeq_apply, ← sub_div]; congr 1; ring
  rw [hdiff]; exact hρ₁.memℓp_weighted.sub hρ₂.memℓp_weighted

/-- Bound $\|\{n(\rho_{1,n} - \rho_{2,n})\}_{n \in \mathbb{N}_+}\|_{\ell_2} \le
\|\{n(\rho_{1,n} - \rho_{2,n})\}_{n \in \overline{\Omega}}\|_{\mathbf{a}}$. -/
theorem ell2SeqNorm_diff_le_weightedSpecNorm {q₁ q₂ : PotentialL2} {a : ℝ} {α β : Fin 2}
    {ρ₁ ρ₂ : ℕ+ → ℂ} (hρ₁ : IsSpectralRootSeq q₁ a α β ρ₁) (hρ₂ : IsSpectralRootSeq q₂ a α β ρ₂) :
    ell2SeqNorm (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ₁ n - ρ₂ n)) ≤
      weightedSpecNorm a α β (fun n : activeSpecSet a α β ↦
        ((n.1 : ℕ) : ℂ) * (ρ₁ n.1 - ρ₂ n.1)) :=
  ell2SeqNorm_le_weightedSpecNorm_of_zero_on
    (fun n hn ↦ by
      rw [hρ₁.apply_eq_asympNode_of_mem_zeroTriggerSet hn,
        hρ₂.apply_eq_asympNode_of_mem_zeroTriggerSet hn, sub_self, mul_zero])
    (hρ₁.memℓp_weighted_diff hρ₂)

end IsSpectralRootSeq

namespace IsSpectrumSeq

/-- On $\Omega$, every spectrum sequence satisfies $\Lambda_n = z_n^2$. -/
theorem apply_eq_sq_of_mem_zeroTriggerSet {q : PotentialL2} {a : ℝ} {α β : Fin 2} {Λ : ℕ+ → ℂ}
    (hΛ : IsSpectrumSeq q a α β Λ) {n : ℕ+} (hn : n ∈ zeroTriggerSet a α β) :
    Λ n = (asympNode α β n : ℂ) ^ 2 := by
  obtain ⟨ρ, hρ, hEq⟩ := hΛ; rw [hEq n, hρ.apply_eq_asympNode_of_mem_zeroTriggerSet hn]

/-- For Dirichlet boundary conditions ($\alpha = \beta = 0$), the weighted eigenvalue residual
$\{(\Lambda_n - n^2)/\sin(a n)\}_{n \in \overline{\Omega}}$ belongs to $\ell_2$. -/
theorem memℓp_weighted_zero_zero {q : PotentialL2} {a : ℝ} {Λ : ℕ+ → ℂ}
    (hΛ : IsSpectrumSeq q a 0 0 Λ) :
    Memℓp (weightedSpecSeq a 0 0 (fun n : activeSpecSet a 0 0 ↦
      Λ n.1 - ((n.1 : ℕ) : ℂ) ^ 2)) 2 := by
  obtain ⟨ρ, ⟨_, ν, hν, hρeq⟩, hΛeq⟩ := hΛ
  let w : ℕ+ → ℂ := fun n ↦
    2 * ν n + (ν n ^ 2 / ((n : ℕ) : ℂ) ^ 2) * trigMode 0 ((a * asympNode 0 0 n : ℝ) : ℂ)
  have hw_mem : Memℓp w 2 := by
    refine (hν.const_mul 2).add (memℓp_of_forall_norm_le
      (hν.const_mul (ell2SeqNorm ν : ℂ)) fun n ↦ ?_)
    have hn1 : (1 : ℝ) ≤ ((n : ℕ) : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
      nlinarith
    have hdiv_le : ‖ν n ^ 2 / ((n : ℕ) : ℂ) ^ 2‖ ≤ ‖ν n‖ ^ 2 := by
      rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]; exact div_le_self (by positivity) hn1
    calc ‖(ν n ^ 2 / ((n : ℕ) : ℂ) ^ 2) * trigMode 0 ((a * asympNode 0 0 n : ℝ) : ℂ)‖
        = ‖ν n ^ 2 / ((n : ℕ) : ℂ) ^ 2‖ *
            ‖trigMode 0 ((a * asympNode 0 0 n : ℝ) : ℂ)‖ := norm_mul _ _
      _ ≤ ‖ν n‖ ^ 2 * 1 := mul_le_mul hdiv_le
          (norm_trigMode_ofReal_le_one 0 _) (norm_nonneg _) (by positivity)
      _ = ‖ν n‖ * ‖ν n‖ := by ring
      _ ≤ ell2SeqNorm ν * ‖ν n‖ :=
          mul_le_mul_of_nonneg_right (norm_apply_le_ell2SeqNorm hν n) (norm_nonneg _)
      _ = ‖(ell2SeqNorm ν : ℂ) * ν n‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ell2SeqNorm_nonneg ν)]
  have heq : weightedSpecSeq a 0 0 (fun n : activeSpecSet a 0 0 ↦
      Λ n.1 - ((n.1 : ℕ) : ℂ) ^ 2) = fun n : activeSpecSet a 0 0 ↦ w n.1 := by
    ext n
    have hn0 : ((n.1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.1.ne_zero
    have hφ0 := trigMode_ne_zero_of_mem_activeSpecSet n
    simp only [asympNode_zero_zero] at hφ0
    rw [weightedSpecSeq_apply, hΛeq n.1, hρeq n.1]
    simp only [asympNode_zero_zero, Complex.ofReal_natCast, w]
    set s : ℂ := trigMode 0 ((a * ((n.1 : ℕ) : ℝ) : ℝ) : ℂ)
    field_simp [hn0, show s ≠ 0 from hφ0]; ring
  rw [heq]; exact memℓp_subtype hw_mem (activeSpecSet a 0 0)

/-- For Dirichlet boundary conditions ($\alpha = \beta = 0$),
$\{\Lambda_n - n^2\}_{n \in \mathbb{N}_+} \in \ell_2$. -/
theorem memℓp_sub_sq_zero_zero {q : PotentialL2} {a : ℝ} {Λ : ℕ+ → ℂ}
    (hΛ : IsSpectrumSeq q a 0 0 Λ) :
    Memℓp (fun n : ℕ+ ↦ Λ n - ((n : ℕ) : ℂ) ^ 2) 2 :=
  memℓp_of_zero_on_zeroTriggerSet
    (fun n hn ↦ by
      have hEq := hΛ.apply_eq_sq_of_mem_zeroTriggerSet hn; simp at hEq; simp [hEq])
    hΛ.memℓp_weighted_zero_zero

/-- For Dirichlet boundary conditions ($\alpha = \beta = 0$),
$\|\{\Lambda_n - n^2\}_{n \in \mathbb{N}_+}\|_{\ell_2} \le
\|\{\Lambda_n - n^2\}_{n \in \overline{\Omega}}\|_{\mathbf{a}}$. -/
theorem ell2SeqNorm_le_weightedSpecNorm_zero_zero {q : PotentialL2} {a : ℝ} {Λ : ℕ+ → ℂ}
    (hΛ : IsSpectrumSeq q a 0 0 Λ) :
    ell2SeqNorm (fun n : ℕ+ ↦ Λ n - ((n : ℕ) : ℂ) ^ 2) ≤
      weightedSpecNorm a 0 0 (fun n : activeSpecSet a 0 0 ↦ Λ n.1 - ((n.1 : ℕ) : ℂ) ^ 2) :=
  ell2SeqNorm_le_weightedSpecNorm_of_zero_on
    (fun n hn ↦ by
      have hEq := hΛ.apply_eq_sq_of_mem_zeroTriggerSet hn; simp at hEq; simp [hEq])
    hΛ.memℓp_weighted_zero_zero

/-- For two Dirichlet ($\alpha = \beta = 0$) spectrum sequences $\Lambda_1, \Lambda_2$,
$\|\{\Lambda_{1,n} - \Lambda_{2,n}\}_{n \in \mathbb{N}_+}\|_{\ell_2} \le
\|\{\Lambda_{1,n} - \Lambda_{2,n}\}_{n \in \overline{\Omega}}\|_{\mathbf{a}}$. -/
theorem ell2SeqNorm_diff_le_weightedSpecNorm_zero_zero {q₁ q₂ : PotentialL2} {a : ℝ}
    {Λ₁ Λ₂ : ℕ+ → ℂ} (hΛ₁ : IsSpectrumSeq q₁ a 0 0 Λ₁) (hΛ₂ : IsSpectrumSeq q₂ a 0 0 Λ₂) :
    ell2SeqNorm (fun n : ℕ+ ↦ Λ₁ n - Λ₂ n) ≤
      weightedSpecNorm a 0 0 (fun n : activeSpecSet a 0 0 ↦ Λ₁ n.1 - Λ₂ n.1) := by
  have hmem_w : Memℓp (weightedSpecSeq a 0 0 (fun n : activeSpecSet a 0 0 ↦
      Λ₁ n.1 - Λ₂ n.1)) 2 := by
    have heq : weightedSpecSeq a 0 0 (fun n : activeSpecSet a 0 0 ↦ Λ₁ n.1 - Λ₂ n.1) =
        weightedSpecSeq a 0 0 (fun n : activeSpecSet a 0 0 ↦ Λ₁ n.1 - ((n.1 : ℕ) : ℂ) ^ 2) -
          weightedSpecSeq a 0 0 (fun n : activeSpecSet a 0 0 ↦ Λ₂ n.1 - ((n.1 : ℕ) : ℂ) ^ 2) := by
      ext n; simp only [Pi.sub_apply, weightedSpecSeq_apply, ← sub_div]; congr 1; ring
    rw [heq]; exact hΛ₁.memℓp_weighted_zero_zero.sub hΛ₂.memℓp_weighted_zero_zero
  exact ell2SeqNorm_le_weightedSpecNorm_of_zero_on
    (fun n hn ↦ by
      rw [hΛ₁.apply_eq_sq_of_mem_zeroTriggerSet hn, hΛ₂.apply_eq_sq_of_mem_zeroTriggerSet hn,
        sub_self]) hmem_w

end IsSpectrumSeq

end Papers.arxiv_2304_02090
end
