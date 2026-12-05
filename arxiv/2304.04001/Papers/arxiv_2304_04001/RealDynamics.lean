module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
E. T. Aliev, U. A. Rozikov, "Dynamical systems of Möbius transformation: real, p-adic and
complex variables", arXiv:2304.04001, https://arxiv.org/abs/2304.04001. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2304_04001.Algebra

import PaperLib.Topology.Instances.AddCircle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Real Dynamics of the Three-Parameter Möbius Transformation

Specialization of the discrete-time Möbius dynamical system `x ↦ (x + a) / (b * x + c)`
(`b ≠ 0`, `c ≠ a * b`) to the real line `ℝ`, covering the discriminant classification of fixed
points, the repaired tangent orbit periodicity and density criterion, and the convergence/density
trichotomy on the non-periodic parameter locus `𝕂`.

## Main declarations

* `Papers.arxiv_2304_04001.mobiusRealDisc`, `Papers.arxiv_2304_04001.mobiusRealFixedPt₁`,
  `Papers.arxiv_2304_04001.mobiusRealFixedPt₂`, `Papers.arxiv_2304_04001.mobiusRealAlpha`,
  `Papers.arxiv_2304_04001.mobiusRealBeta`: discriminant, real fixed points, and characteristic
  roots.
* `Papers.arxiv_2304_04001.mobiusRealSetKq`, `Papers.arxiv_2304_04001.mobiusRealSetK`:
  periodic parameter sets `𝕂_q` and non-periodic complement `𝕂 ⊆ ℝ³`.
* `Papers.arxiv_2304_04001.mobiusFixedPts_eq_pair_real`,
  `Papers.arxiv_2304_04001.mobiusFixedPts_eq_singleton_real`,
  `Papers.arxiv_2304_04001.mobiusRealFixedPt₁_eq_of_disc_eq_zero`,
  `Papers.arxiv_2304_04001.mobiusFixedPts_eq_empty_real`,
  `Papers.arxiv_2304_04001.iterate_mobiusFun_complex_of_real_disc_neg`: real fixed-point
  trichotomy and complex conjugate closed-form iteration when `mobiusRealDisc a b c < 0`.
* `Papers.arxiv_2304_04001.tan_natCast_mul_periodic_of_eq_div_mul_pi`,
  `Papers.arxiv_2304_04001.minimalPeriod_tan_natCast_mul_of_coprime_odd`,
  `Papers.arxiv_2304_04001.minimalPeriod_tan_succ_natCast_mul_of_coprime`,
  `Papers.arxiv_2304_04001.denseRange_tan_succ_natCast_mul_iff`: repaired periodicity, minimal
  period, and density lemmas for `n ↦ Real.tan (n * θ)` (modulo `π`).
* `Papers.arxiv_2304_04001.mobiusRealPeriodicPts_eq_fixedPts_of_notMem_setKq`,
  `Papers.arxiv_2304_04001.mobiusRealPeriodicPts_sdiff_fixedPts_eq_empty_of_notMem_setKq`,
  `Papers.arxiv_2304_04001.mobiusRealPeriodicPts_eq_compl_badSet_of_mem_setKq`: real
  specializations of the periodic-point dichotomy on `𝕂_q` and `ℝ³ \ 𝕂_q`.
* `Papers.arxiv_2304_04001.mobiusRealAlpha_div_beta_abs_ne_one`,
  `Papers.arxiv_2304_04001.tendsto_iterate_mobiusFun_real_of_disc_pos`,
  `Papers.arxiv_2304_04001.tendsto_iterate_mobiusFun_real_of_disc_eq_zero`,
  `Papers.arxiv_2304_04001.denseRange_iterate_mobiusFun_real_of_disc_neg`,
  `Papers.arxiv_2304_04001.theorem2_real_trichotomy`: real dynamical trichotomy on `𝕂`.
* `Papers.arxiv_2304_04001.mem_mobiusRealSetK_witness_disc_pos`,
  `Papers.arxiv_2304_04001.mem_mobiusRealSetK_witness_disc_zero`,
  `Papers.arxiv_2304_04001.mem_mobiusRealSetK_witness_disc_neg`,
  `Papers.arxiv_2304_04001.theorem2_real_witness_disc_pos`,
  `Papers.arxiv_2304_04001.theorem2_real_witness_disc_zero`,
  `Papers.arxiv_2304_04001.theorem2_real_witness_disc_neg`: non-vacuity and joint orbit
  witnesses in `𝕂` across positive-, zero-, and negative-discriminant regimes.

## Source correspondence

* `AR-p-adic_2.tex`, Section 3 (`\label{ikkitanuqta}`, Remark 1, Theorem 2 on `𝕂`, and repaired
  Lemma 2 `\label{bt}`).

## Formalization notes

* `\label{bt}` (Lemma 2) states periodicity for `θ ∈ ℚ` and density for `θ ∉ ℚ`, overlooking the
  `π`-period of `Real.tan`. The repaired versions require `θ / π ∈ ℚ` for periodicity and
  `Irrational (θ / Real.pi)` for density (`Papers/arxiv_2304_04001/Errata.lean`).
-/

public section

namespace Papers.arxiv_2304_04001

open Filter Set
open scoped Topology

section RealParameters

/-- The real discriminant `(c - 1) ^ 2 + 4 * a * b` of the fixed-point quadratic for
`mobiusFun a b c`. -/
def mobiusRealDisc (a b c : ℝ) : ℝ :=
  (c - 1) ^ 2 + 4 * a * b

/-- Definitional unfolding of `Papers.arxiv_2304_04001.mobiusRealDisc`. -/
theorem mobiusRealDisc_def (a b c : ℝ) :
    mobiusRealDisc a b c = (c - 1) ^ 2 + 4 * a * b := by
  rfl

/-- First real fixed point `(1 - c + √((c - 1) ^ 2 + 4 * a * b)) / (2 * b)` when the
discriminant is nonnegative and `b ≠ 0`. -/
noncomputable def mobiusRealFixedPt₁ (a b c : ℝ) : ℝ :=
  (1 - c + Real.sqrt (mobiusRealDisc a b c)) / (2 * b)

/-- Definitional unfolding of `Papers.arxiv_2304_04001.mobiusRealFixedPt₁`. -/
theorem mobiusRealFixedPt₁_def (a b c : ℝ) :
    mobiusRealFixedPt₁ a b c = (1 - c + Real.sqrt (mobiusRealDisc a b c)) / (2 * b) := by
  rfl

/-- Second real fixed point `(1 - c - √((c - 1) ^ 2 + 4 * a * b)) / (2 * b)` when the
discriminant is nonnegative and `b ≠ 0`. -/
noncomputable def mobiusRealFixedPt₂ (a b c : ℝ) : ℝ :=
  (1 - c - Real.sqrt (mobiusRealDisc a b c)) / (2 * b)

/-- Definitional unfolding of `Papers.arxiv_2304_04001.mobiusRealFixedPt₂`. -/
theorem mobiusRealFixedPt₂_def (a b c : ℝ) :
    mobiusRealFixedPt₂ a b c = (1 - c - Real.sqrt (mobiusRealDisc a b c)) / (2 * b) := by
  rfl

/-- Larger real characteristic root `(1 + c + √((c - 1) ^ 2 + 4 * a * b)) / 2` when the
discriminant is nonnegative. -/
noncomputable def mobiusRealAlpha (a b c : ℝ) : ℝ :=
  (1 + c + Real.sqrt (mobiusRealDisc a b c)) / 2

/-- Definitional unfolding of `Papers.arxiv_2304_04001.mobiusRealAlpha`. -/
theorem mobiusRealAlpha_def (a b c : ℝ) :
    mobiusRealAlpha a b c = (1 + c + Real.sqrt ((c - 1) ^ 2 + 4 * a * b)) / 2 := by
  rfl

/-- Smaller real characteristic root `(1 + c - √((c - 1) ^ 2 + 4 * a * b)) / 2` when the
discriminant is nonnegative. -/
noncomputable def mobiusRealBeta (a b c : ℝ) : ℝ :=
  (1 + c - Real.sqrt (mobiusRealDisc a b c)) / 2

/-- Definitional unfolding of `Papers.arxiv_2304_04001.mobiusRealBeta`. -/
theorem mobiusRealBeta_def (a b c : ℝ) :
    mobiusRealBeta a b c = (1 + c - Real.sqrt ((c - 1) ^ 2 + 4 * a * b)) / 2 := by
  rfl

/-- Parameter locus `𝕂_q ⊆ ℝ³` where `mobiusK a b c q = 0`. -/
def mobiusRealSetKq (q : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {p : ℝ × ℝ × ℝ | mobiusK p.1 p.2.1 p.2.2 q = 0}

/-- Definitional unfolding of `Papers.arxiv_2304_04001.mobiusRealSetKq`. -/
theorem mobiusRealSetKq_def (q : ℕ) :
    mobiusRealSetKq q = {p : ℝ × ℝ × ℝ | mobiusK p.1 p.2.1 p.2.2 q = 0} := by
  rfl

@[simp, grind =]
theorem mem_mobiusRealSetKq_iff {q : ℕ} {p : ℝ × ℝ × ℝ} :
    p ∈ mobiusRealSetKq q ↔ mobiusK p.1 p.2.1 p.2.2 q = 0 := by
  exact Iff.rfl

/-- Non-periodic real parameter locus `𝕂 = ℝ³ \ ⋃ q ≥ 2, 𝕂_q`. -/
def mobiusRealSetK : Set (ℝ × ℝ × ℝ) :=
  {p : ℝ × ℝ × ℝ | ∀ q ≥ 2, mobiusK p.1 p.2.1 p.2.2 q ≠ 0}

/-- Definitional unfolding of `Papers.arxiv_2304_04001.mobiusRealSetK`. -/
theorem mobiusRealSetK_def :
    mobiusRealSetK = {p : ℝ × ℝ × ℝ | ∀ q ≥ 2, mobiusK p.1 p.2.1 p.2.2 q ≠ 0} := by
  rfl

@[simp, grind =]
theorem mem_mobiusRealSetK_iff {p : ℝ × ℝ × ℝ} :
    p ∈ mobiusRealSetK ↔ ∀ q ≥ 2, mobiusK p.1 p.2.1 p.2.2 q ≠ 0 := by
  exact Iff.rfl

/-- Characterization of `mobiusRealSetK` as the complement of `⋃ q ≥ 2, mobiusRealSetKq q`. -/
theorem mobiusRealSetK_eq_compl_iUnion :
    mobiusRealSetK = (⋃ (q : ℕ) (_ : 2 ≤ q), mobiusRealSetKq q)ᶜ := by
  ext p
  simp [mobiusRealSetK_def, mobiusRealSetKq_def]

/-- When `0 < mobiusRealDisc a b c`, `mobiusFixedPts a b c` consists of the two distinct real
points `mobiusRealFixedPt₁ a b c` and `mobiusRealFixedPt₂ a b c`. -/
theorem mobiusFixedPts_eq_pair_real {a b c : ℝ} (hb : b ≠ 0) (hc : c ≠ a * b)
    (hd : 0 < mobiusRealDisc a b c) :
    mobiusFixedPts a b c = {mobiusRealFixedPt₁ a b c, mobiusRealFixedPt₂ a b c} := by
  have hsq : (Real.sqrt (mobiusRealDisc a b c)) ^ 2 = (c - 1) ^ 2 + 4 * a * b :=
    Real.sq_sqrt hd.le
  exact mobiusFixedPts_eq_pair_of_sq two_ne_zero hb hc hsq

/-- Distinctness of the two real fixed points when `0 < mobiusRealDisc a b c` and `b ≠ 0`. -/
theorem mobiusRealFixedPt₁_ne_fixedPt₂ {a b c : ℝ} (hb : b ≠ 0)
    (hd : 0 < mobiusRealDisc a b c) :
    mobiusRealFixedPt₁ a b c ≠ mobiusRealFixedPt₂ a b c := by
  intro heq
  rw [mobiusRealFixedPt₁_def, mobiusRealFixedPt₂_def] at heq
  have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  have hnum := (div_left_inj₀ h2b).mp heq
  have hsq : Real.sqrt (mobiusRealDisc a b c) = 0 := by linarith
  exact (Real.sqrt_pos.mpr hd).ne' hsq

/-- When `mobiusRealDisc a b c = 0`, `mobiusFixedPts a b c` is the singleton
`{(1 - c) / (2 * b)}`. -/
theorem mobiusFixedPts_eq_singleton_real {a b c : ℝ} (hb : b ≠ 0) (hc : c ≠ a * b)
    (hd : mobiusRealDisc a b c = 0) :
    mobiusFixedPts a b c = {(1 - c) / (2 * b)} :=
  mobiusFixedPts_eq_singleton_of_disc_eq_zero two_ne_zero hb hc hd

/-- When `mobiusRealDisc a b c = 0`, `mobiusRealFixedPt₁ a b c` equals `(1 - c) / (2 * b)`. -/
theorem mobiusRealFixedPt₁_eq_of_disc_eq_zero {a b c : ℝ} (hd : mobiusRealDisc a b c = 0) :
    mobiusRealFixedPt₁ a b c = (1 - c) / (2 * b) := by
  rw [mobiusRealFixedPt₁_def, hd, Real.sqrt_zero, add_zero]

/-- When `mobiusRealDisc a b c < 0`, `mobiusFixedPts a b c` is empty in `ℝ`. -/
theorem mobiusFixedPts_eq_empty_real {a b c : ℝ} (hd : mobiusRealDisc a b c < 0) :
    mobiusFixedPts a b c = ∅ := by
  refine mobiusFixedPts_eq_empty_of_not_isSquare ?_
  rintro ⟨r, hr⟩
  have hnonneg : 0 ≤ (c - 1) ^ 2 + 4 * a * b := by
    rw [hr, ← sq]
    exact sq_nonneg r
  exact hd.not_ge hnonneg

/-- Remark 1 (`AR-p-adic_2.tex`, lines 386–388): when `mobiusRealDisc a b c < 0`, the
distinct-eigenvalue closed-form iteration formula holds over `ℂ` with complex conjugate
characteristic roots `α, β = (1 + c ± i √(-mobiusRealDisc a b c)) / 2`. -/
theorem iterate_mobiusFun_complex_of_real_disc_neg {a b c x : ℝ} {n : ℕ} (hb : b ≠ 0)
    (hd : mobiusRealDisc a b c < 0) (hn : 1 ≤ n)
    (hx : ∀ k < n, (mobiusFun (a : ℂ) (b : ℂ) (c : ℂ))^[k] (x : ℂ) ≠ -(c : ℂ) / (b : ℂ)) :
    let α : ℂ := (1 + (c : ℂ) + Complex.I * Real.sqrt (-mobiusRealDisc a b c)) / 2
    let β : ℂ := (1 + (c : ℂ) - Complex.I * Real.sqrt (-mobiusRealDisc a b c)) / 2
    α ≠ β ∧ α + β = 1 + (c : ℂ) ∧ α * β = (c : ℂ) - (a : ℂ) * (b : ℂ) ∧
      (mobiusFun (a : ℂ) (b : ℂ) (c : ℂ))^[n] (x : ℂ) =
        1 / (b : ℂ) + (((a : ℂ) * (b : ℂ) - (c : ℂ)) / (b : ℂ)) *
          ((((b : ℂ) * (x : ℂ) - 1 + α) * α ^ (n - 1) -
              ((b : ℂ) * (x : ℂ) - 1 + β) * β ^ (n - 1)) /
            (((b : ℂ) * (x : ℂ) - 1 + α) * α ^ n -
              ((b : ℂ) * (x : ℂ) - 1 + β) * β ^ n)) := by
  intro α β
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hΔ_pos : 0 < -mobiusRealDisc a b c := neg_pos.mpr hd
  have hsqrt_pos : 0 < Real.sqrt (-mobiusRealDisc a b c) := Real.sqrt_pos.mpr hΔ_pos
  have hsqrt_sq : Real.sqrt (-mobiusRealDisc a b c) ^ 2 = -mobiusRealDisc a b c :=
    Real.sq_sqrt hΔ_pos.le
  have hαβ : α ≠ β := by
    intro heq
    have hdiff : α - β = 0 := sub_eq_zero.mpr heq
    have hval : α - β = Complex.I * (Real.sqrt (-mobiusRealDisc a b c) : ℂ) := by
      dsimp [α, β]
      ring
    rw [hval, mul_eq_zero, Complex.ofReal_eq_zero] at hdiff
    rcases hdiff with hI | h0
    · exact Complex.I_ne_zero hI
    · exact hsqrt_pos.ne' h0
  have hsum : α + β = 1 + (c : ℂ) := by
    dsimp [α, β]
    ring
  have hprod : α * β = (c : ℂ) - (a : ℂ) * (b : ℂ) := by
    have hsqC : (Real.sqrt (-mobiusRealDisc a b c) : ℂ) ^ 2 =
        -(((c - 1 : ℝ) ^ 2 + 4 * a * b : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, hsqrt_sq, mobiusRealDisc_def, Complex.ofReal_neg]
    calc
      α * β = ((1 + (c : ℂ)) ^ 2 -
          Complex.I ^ 2 * (Real.sqrt (-mobiusRealDisc a b c) : ℂ) ^ 2) / 4 := by
        dsimp [α, β]
        ring
      _ = ((1 + (c : ℂ)) ^ 2 - (-1) * (-(((c - 1 : ℝ) ^ 2 + 4 * a * b : ℝ) : ℂ))) / 4 := by
        rw [Complex.I_sq, hsqC]
      _ = (c : ℂ) - (a : ℂ) * (b : ℂ) := by
        push_cast
        ring
  exact ⟨hαβ, hsum, hprod, iterate_mobiusFun_eq_eigen_distinct hbC hn hx hαβ hsum hprod⟩

end RealParameters

section TangentOrbits

/-- Repaired periodicity lemma for `n ↦ Real.tan (n * θ)`: if `θ = (s / q) * π` with `s : ℤ` and
`0 < q`, then `t_{n + q} = t_n` for every `n : ℕ`. -/
theorem tan_natCast_mul_periodic_of_eq_div_mul_pi {θ : ℝ} {s : ℤ} {q : ℕ} (hq : 0 < q)
    (hθ : θ = (s : ℝ) / (q : ℝ) * Real.pi) (n : ℕ) :
    Real.tan (((n + q : ℕ) : ℝ) * θ) = Real.tan ((n : ℝ) * θ) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have harg : ((n + q : ℕ) : ℝ) * θ = (n : ℝ) * θ + (s : ℤ) * Real.pi := by
    rw [Nat.cast_add, add_mul, hθ]
    congr 1
    field_simp [hq0]
  rw [harg, Real.tan_add_int_mul_pi]

/-- When `θ = (s / q) * π` with `Nat.Coprime s.natAbs q`, `0 < q`, and `Real.cos (d * θ) ≠ 0`
(so `Real.tan (d * θ)` is a genuine value rather than a pole), any positive period `d` of
`n ↦ Real.tan (n * θ)` satisfies `q ≤ d`. -/
theorem tan_natCast_mul_minimal_period_of_coprime {θ : ℝ} {s : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : Nat.Coprime s.natAbs q) (hθ : θ = (s : ℝ) / (q : ℝ) * Real.pi)
    {d : ℕ} (hd : 0 < d) (hcos : Real.cos ((d : ℝ) * θ) ≠ 0)
    (hper : ∀ n : ℕ, Real.tan (((n + d : ℕ) : ℝ) * θ) = Real.tan ((n : ℝ) * θ)) :
    q ≤ d := by
  have h0 : Real.tan ((d : ℝ) * θ) = 0 := by
    simpa only [Nat.zero_add, Nat.cast_zero, zero_mul, Real.tan_zero] using hper 0
  rw [Real.tan_eq_sin_div_cos] at h0
  have hsin : Real.sin ((d : ℝ) * θ) = 0 := (div_eq_zero_iff.mp h0).resolve_right hcos
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have heqR : (d : ℝ) * (s : ℝ) = (k : ℝ) * (q : ℝ) := by
    have hk' := congrArg (· / Real.pi) hk
    rw [hθ] at hk'
    field_simp [hq0, Real.pi_ne_zero] at hk' ⊢
    linarith
  have heqZ : (d : ℤ) * s = k * (q : ℤ) := by exact_mod_cast heqR
  have hdiv : q ∣ d := by
    have habs : q * k.natAbs = d * s.natAbs := by
      have := congrArg Int.natAbs heqZ
      simpa only [Int.natAbs_mul, Int.natAbs_natCast, mul_comm q] using this.symm
    exact (hcop.symm.dvd_of_dvd_mul_right ⟨k.natAbs, habs.symm⟩)
  exact Nat.le_of_dvd hd hdiv

/-- When `θ = (s / q) * π` with `0 < q`, `¬ 2 ∣ q`, and `Nat.Coprime s.natAbs q`, the cosine
`Real.cos (n * θ)` never vanishes for `n : ℕ` and the tangent trajectory `n ↦ Real.tan (n * θ)`
has minimal shift period `q`. -/
theorem minimalPeriod_tan_natCast_mul_of_coprime_odd {θ : ℝ} {s : ℤ} {q : ℕ} (hq : 0 < q)
    (hq_odd : ¬ 2 ∣ q) (hcop : Nat.Coprime s.natAbs q)
    (hθ : θ = (s : ℝ) / (q : ℝ) * Real.pi) :
    (∀ n : ℕ, Real.cos ((n : ℝ) * θ) ≠ 0) ∧
      Function.minimalPeriod (fun (u : ℕ → ℝ) n ↦ u (n + 1))
        (fun n : ℕ ↦ Real.tan ((n : ℝ) * θ)) = q := by
  have hcos_all : ∀ n : ℕ, Real.cos ((n : ℝ) * θ) ≠ 0 := by
    intro n hcos
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have heqR : (2 : ℝ) * (n : ℝ) * (s : ℝ) = (2 * (k : ℝ) + 1) * (q : ℝ) := by
      have hk' := congrArg (· / Real.pi) hk
      rw [hθ] at hk'
      field_simp [hq0, Real.pi_ne_zero] at hk' ⊢
      linarith
    have heqZ : 2 * (n : ℤ) * s = (2 * k + 1) * (q : ℤ) := by exact_mod_cast heqR
    have hdvd2 : (2 : ℤ) ∣ (2 * k + 1) * (q : ℤ) :=
      ⟨(n : ℤ) * s, by linear_combination -heqZ⟩
    have hq_mod : (q : ℤ) % 2 = 1 := by omega
    have hmul_mod : ((2 * k + 1) * (q : ℤ)) % 2 = 1 := by
      rw [Int.mul_emod, hq_mod]
      omega
    omega
  refine ⟨hcos_all, ?_⟩
  let shift : (ℕ → ℝ) → (ℕ → ℝ) := fun u n ↦ u (n + 1)
  let seq : ℕ → ℝ := fun n ↦ Real.tan ((n : ℝ) * θ)
  have hshift_iter (d : ℕ) (u : ℕ → ℝ) (n : ℕ) : shift^[d] u n = u (n + d) := by
    induction d generalizing u with
    | zero => simp [shift]
    | succ d ih =>
      rw [Function.iterate_succ_apply, ih]
      simp [shift, Nat.add_assoc]
  have hper_q : Function.IsPeriodicPt shift q seq := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt]
    ext n
    rw [hshift_iter]
    exact tan_natCast_mul_periodic_of_eq_div_mul_pi hq hθ n
  set d : ℕ := Function.minimalPeriod shift seq
  have hd_pos : 0 < d := hper_q.minimalPeriod_pos hq
  have hd_le : d ≤ q := hper_q.minimalPeriod_le hq
  have hd_per : ∀ n : ℕ, Real.tan (((n + d : ℕ) : ℝ) * θ) = Real.tan ((n : ℝ) * θ) := by
    intro n
    have hfix : shift^[d] seq = seq := Function.isPeriodicPt_minimalPeriod shift seq
    have hn := congrFun hfix n
    rwa [hshift_iter] at hn
  have hq_le : q ≤ d :=
    tan_natCast_mul_minimal_period_of_coprime hq hcop hθ hd_pos (hcos_all d) hd_per
  exact le_antisymm hd_le hq_le

/-- Minimal shift period `q` for `n ↦ Real.tan (((n + 1 : ℕ) : ℝ) * θ)` whenever
`θ = (s / q) * π` with `0 < q`, `q ≠ 2`, and `Nat.Coprime s.natAbs q`. -/
theorem minimalPeriod_tan_succ_natCast_mul_of_coprime {θ : ℝ} {s : ℤ} {q : ℕ} (hq : 0 < q)
    (hq2 : q ≠ 2) (hcop : Nat.Coprime s.natAbs q)
    (hθ : θ = (s : ℝ) / (q : ℝ) * Real.pi) :
    Function.minimalPeriod (fun (u : ℕ → ℝ) n ↦ u (n + 1))
      (fun n : ℕ ↦ Real.tan (((n + 1 : ℕ) : ℝ) * θ)) = q := by
  let shift : (ℕ → ℝ) → (ℕ → ℝ) := fun u n ↦ u (n + 1)
  let seq₁ : ℕ → ℝ := fun n ↦ Real.tan (((n + 1 : ℕ) : ℝ) * θ)
  have hshift_iter (d : ℕ) (u : ℕ → ℝ) (n : ℕ) : shift^[d] u n = u (n + d) := by
    induction d generalizing u with
    | zero => simp [shift]
    | succ d ih =>
      rw [Function.iterate_succ_apply, ih]
      simp [shift, Nat.add_assoc]
  have hper_q : Function.IsPeriodicPt shift q seq₁ := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt]
    ext n
    rw [hshift_iter]
    simpa only [seq₁, Nat.add_right_comm n 1 q] using
      tan_natCast_mul_periodic_of_eq_div_mul_pi hq hθ (n + 1)
  set d : ℕ := Function.minimalPeriod shift seq₁
  have hd_pos : 0 < d := hper_q.minimalPeriod_pos hq
  have hd_le : d ≤ q := hper_q.minimalPeriod_le hq
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq) with rfl | hq_gt
  · omega
  · have hq3 : 3 ≤ q := by omega
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hcos1 : Real.cos θ ≠ 0 := by
      intro hcos
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
      have heqR : (2 : ℝ) * (s : ℝ) = (2 * (k : ℝ) + 1) * (q : ℝ) := by
        have hk' := congrArg (· / Real.pi) hk
        rw [hθ] at hk'
        field_simp [hq0, Real.pi_ne_zero] at hk' ⊢
        linarith
      have heqZ : (2 : ℤ) * s = (2 * k + 1) * (q : ℤ) := by exact_mod_cast heqR
      have hdiv2 : q ∣ 2 * s.natAbs := by
        refine ⟨(2 * k + 1).natAbs, ?_⟩
        have habs := congrArg Int.natAbs heqZ
        simpa only [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl,
          Int.natAbs_natCast, mul_comm q] using habs
      have hq2_dvd : q ∣ 2 := hcop.symm.dvd_of_dvd_mul_right hdiv2
      have hq_le2 : q ≤ 2 := Nat.le_of_dvd (by decide) hq2_dvd
      omega
    have hsin1 : Real.sin θ ≠ 0 := by
      intro hsin
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
      have heqR : (s : ℝ) = (k : ℝ) * (q : ℝ) := by
        have hk' := congrArg (· / Real.pi) hk
        rw [hθ] at hk'
        field_simp [hq0, Real.pi_ne_zero] at hk' ⊢
        linarith
      have heqZ : s = k * (q : ℤ) := by exact_mod_cast heqR
      have hdiv_s : q ∣ s.natAbs := by
        refine ⟨k.natAbs, ?_⟩
        have habs := congrArg Int.natAbs heqZ
        simpa only [Int.natAbs_mul, Int.natAbs_natCast, mul_comm q] using habs
      have hq_dvd_gcd : q ∣ Nat.gcd s.natAbs q := Nat.dvd_gcd hdiv_s dvd_rfl
      rw [hcop.gcd_eq_one] at hq_dvd_gcd
      have hq_le1 : q ≤ 1 := Nat.le_of_dvd one_pos hq_dvd_gcd
      omega
    have htan1 : Real.tan θ ≠ 0 := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_ne_zero hsin1 hcos1
    have hseq_eq : Real.tan (((d + 1 : ℕ) : ℝ) * θ) = Real.tan θ := by
      have hfix : shift^[d] seq₁ = seq₁ := Function.isPeriodicPt_minimalPeriod shift seq₁
      have h0 := congrFun hfix 0
      rw [hshift_iter] at h0
      simpa only [seq₁, zero_add, Nat.cast_one, one_mul] using h0
    have hcos_d1 : Real.cos (((d + 1 : ℕ) : ℝ) * θ) ≠ 0 := by
      intro hcos
      rw [Real.tan_eq_sin_div_cos, hcos, div_zero] at hseq_eq
      exact htan1 hseq_eq.symm
    have hsin_d : Real.sin ((d : ℝ) * θ) = 0 := by
      have harg : (d : ℝ) * θ = ((d + 1 : ℕ) : ℝ) * θ - θ := by
        push_cast
        ring
      have hcross : Real.sin (((d + 1 : ℕ) : ℝ) * θ) * Real.cos θ =
          Real.sin θ * Real.cos (((d + 1 : ℕ) : ℝ) * θ) := by
        rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos] at hseq_eq
        exact (div_eq_div_iff hcos_d1 hcos1).mp hseq_eq
      rw [harg, Real.sin_sub]
      linarith
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_d
    have heqR : (d : ℝ) * (s : ℝ) = (k : ℝ) * (q : ℝ) := by
      have hk' := congrArg (· / Real.pi) hk
      rw [hθ] at hk'
      field_simp [hq0, Real.pi_ne_zero] at hk' ⊢
      linarith
    have heqZ : (d : ℤ) * s = k * (q : ℤ) := by exact_mod_cast heqR
    have hdiv : q ∣ d := by
      have habs : q * k.natAbs = d * s.natAbs := by
        have := congrArg Int.natAbs heqZ
        simpa only [Int.natAbs_mul, Int.natAbs_natCast, mul_comm q] using this.symm
      exact hcop.symm.dvd_of_dvd_mul_right ⟨k.natAbs, habs.symm⟩
    exact le_antisymm hd_le (Nat.le_of_dvd hd_pos hdiv)

private lemma cos_natCast_mul_ne_zero_of_irrational {θ : ℝ} (hθ : Irrational (θ / Real.pi))
    {n : ℕ} (hn : 1 ≤ n) : Real.cos ((n : ℝ) * θ) ≠ 0 := by
  intro hcos
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
  have hn0 : (2 * n : ℤ) ≠ 0 := by omega
  refine hθ ⟨(2 * k + 1 : ℤ) / (2 * n : ℤ), ?_⟩
  push_cast
  rw [div_eq_div_iff (by exact_mod_cast hn0) Real.pi_ne_zero]
  linarith

/-- Forward-orbit density criterion for `n ↦ Real.tan ((n + 1) * θ)`: the trajectory
`{Real.tan (n * θ) | n ≥ 1}` is dense in `ℝ` if and only if `θ / π` is irrational. -/
theorem denseRange_tan_succ_natCast_mul_iff {θ : ℝ} :
    DenseRange (fun n : ℕ ↦ Real.tan (((n + 1 : ℕ) : ℝ) * θ)) ↔ Irrational (θ / Real.pi) := by
  constructor
  · intro hd hirr
    rcases hirr with ⟨r, hr⟩
    have hq_pos : 0 < r.den := r.pos
    have hθ : θ = (r.num : ℝ) / (r.den : ℝ) * Real.pi := by
      have hrat : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
      rw [← hrat, hr, div_mul_cancel₀ _ Real.pi_ne_zero]
    have hper_mul (m k : ℕ) :
        Real.tan (((m + k * r.den : ℕ) : ℝ) * θ) = Real.tan ((m : ℝ) * θ) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [add_mul, one_mul, ← add_assoc, tan_natCast_mul_periodic_of_eq_div_mul_pi hq_pos hθ, ih]
    let S : Finset ℝ := (Finset.range r.den).image
      (fun m : ℕ ↦ Real.tan (((m + 1 : ℕ) : ℝ) * θ))
    have hsub : range (fun n : ℕ ↦ Real.tan (((n + 1 : ℕ) : ℝ) * θ)) ⊆ (S : Set ℝ) := by
      rintro _ ⟨n, rfl⟩
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨n % r.den, Finset.mem_range.mpr (Nat.mod_lt n hq_pos), ?_⟩
      have hsplit : n + 1 = (n % r.den + 1) + (n / r.den) * r.den := by
        have hdiv := Nat.div_add_mod n r.den
        linarith
      dsimp only
      rw [hsplit, hper_mul (n % r.den + 1) (n / r.den)]
    have hclosed : IsClosed (S : Set ℝ) := S.finite_toSet.isClosed
    have huniv : (Set.univ : Set ℝ) ⊆ (S : Set ℝ) := by
      rw [← hd.closure_eq]
      exact closure_minimal hsub hclosed
    exact Set.infinite_univ ((S.finite_toSet).subset huniv)
  · intro hθ
    let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
    have hdense_z : DenseRange (fun k : ℤ ↦ k • (θ : AddCircle Real.pi)) :=
      AddCircle.denseRange_zsmul_coe_iff.mpr hθ
    have hord : addOrderOf (θ : AddCircle Real.pi) = 0 :=
      AddCircle.denseRange_zsmul_iff.mp hdense_z
    have hdense_nat : Dense (range fun n : ℕ ↦
        (θ : AddCircle Real.pi) + n • (θ : AddCircle Real.pi)) :=
      AddCircle.denseRange_add_nsmul_iff_addOrderOf_eq_zero.mpr hord (θ : AddCircle Real.pi)
    rw [Metric.denseRange_iff]
    intro y ε hε
    set x₀ : ℝ := Real.arctan y
    have hcos0 : Real.cos x₀ ≠ 0 := (Real.cos_arctan_pos y).ne'
    have hcont : ContinuousAt Real.tan x₀ := Real.continuousAt_tan.mpr hcos0
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
    let mk : ℝ → AddCircle Real.pi := QuotientAddGroup.mk
    let U : Set (AddCircle Real.pi) := mk '' Metric.ball x₀ δ
    have hU_open : IsOpen U :=
      QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ Metric.isOpen_ball
    have hx₀U : mk x₀ ∈ U := ⟨x₀, Metric.mem_ball_self hδ_pos, rfl⟩
    obtain ⟨_, ⟨t, ht_ball, hmk_eq⟩, ⟨n, hn_eq⟩⟩ :=
      hdense_nat.inter_open_nonempty U hU_open ⟨mk x₀, hx₀U⟩
    have harg : (((n + 1 : ℕ) : ℝ) * θ : AddCircle Real.pi) =
        (θ : AddCircle Real.pi) + n • (θ : AddCircle Real.pi) := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, AddCircle.coe_add,
        ← AddCircle.coe_nsmul, nsmul_eq_mul, add_comm]
    have hcoe_eq : (((n + 1 : ℕ) : ℝ) * θ : AddCircle Real.pi) = mk t := by
      rw [harg]
      exact hn_eq.trans hmk_eq.symm
    have hdiff : (((n + 1 : ℕ) : ℝ) * θ) - t ∈ AddSubgroup.zmultiples Real.pi := by
      have hq : mk ((((n + 1 : ℕ) : ℝ) * θ) - t) = 0 := by
        change ((((n + 1 : ℕ) : ℝ) * θ : AddCircle Real.pi)) - mk t = 0
        rw [hcoe_eq, sub_self]
      exact (QuotientAddGroup.eq_zero_iff _).mp hq
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hdiff
    have harg_k : ((n + 1 : ℕ) : ℝ) * θ = t + k * Real.pi := by
      rw [zsmul_eq_mul] at hk
      linarith
    refine ⟨n, ?_⟩
    rw [dist_comm, harg_k, Real.tan_add_int_mul_pi, ← Real.tan_arctan y]
    exact hδ ht_ball

end TangentOrbits

section RealDynamics

/-- Real specialization of Theorem 1 (`\label{th}`, non-degenerate case): if `(a, b, c) ∉ 𝕂_q`,
then every `q`-periodic point of `mobiusFun a b c` avoiding `mobiusBadSet a b c` is a fixed
point. -/
theorem mobiusRealPeriodicPts_eq_fixedPts_of_notMem_setKq {a b c : ℝ} {q : ℕ} (hb : b ≠ 0)
    (hc : c ≠ a * b) (hK : (a, b, c) ∉ mobiusRealSetKq q) :
    mobiusPeriodicPts a b c q = mobiusFixedPts a b c := by
  rw [mem_mobiusRealSetKq_iff] at hK
  exact mobiusPeriodicPts_eq_fixedPts_of_mobiusK_ne_zero hb hc hK

/-- Real specialization of Theorem 1 (`\label{th}`, set-difference form): if `(a, b, c) ∉ 𝕂_q`,
then `mobiusPeriodicPts a b c q \ mobiusFixedPts a b c = ∅`. -/
theorem mobiusRealPeriodicPts_sdiff_fixedPts_eq_empty_of_notMem_setKq {a b c : ℝ} {q : ℕ}
    (hb : b ≠ 0) (hc : c ≠ a * b) (hK : (a, b, c) ∉ mobiusRealSetKq q) :
    mobiusPeriodicPts a b c q \ mobiusFixedPts a b c = ∅ := by
  rw [mem_mobiusRealSetKq_iff] at hK
  exact mobiusPeriodicPts_sdiff_fixedPts_eq_empty_of_mobiusK_ne_zero hb hc hK

/-- Real specialization of Theorem 1 (`\label{th}`, degenerate case): if `(a, b, c) ∈ 𝕂_q`,
then every point outside `mobiusBadSet a b c` is `q`-periodic. -/
theorem mobiusRealPeriodicPts_eq_compl_badSet_of_mem_setKq {a b c : ℝ} {q : ℕ} (hb : b ≠ 0)
    (hK : (a, b, c) ∈ mobiusRealSetKq q) :
    mobiusPeriodicPts a b c q = (mobiusBadSet a b c)ᶜ := by
  rw [mem_mobiusRealSetKq_iff] at hK
  exact mobiusPeriodicPts_eq_compl_badSet_of_mobiusK_eq_zero hb hK

/-- For `(a, b, c) ∈ 𝕂` with positive discriminant `0 < (c - 1) ^ 2 + 4 * a * b`, the ratio
`|mobiusRealAlpha a b c / mobiusRealBeta a b c|` is never equal to `1`. -/
theorem mobiusRealAlpha_div_beta_abs_ne_one {a b c : ℝ} (hc : c ≠ a * b)
    (hK : (a, b, c) ∈ mobiusRealSetK) (hd : 0 < mobiusRealDisc a b c) :
    mobiusRealBeta a b c ≠ 0 ∧
      |mobiusRealAlpha a b c / mobiusRealBeta a b c| ≠ 1 := by
  have hprod : mobiusRealAlpha a b c * mobiusRealBeta a b c = c - a * b := by
    rw [mobiusRealAlpha_def, mobiusRealBeta_def, ← mobiusRealDisc_def]
    have hsq : Real.sqrt (mobiusRealDisc a b c) ^ 2 = (c - 1) ^ 2 + 4 * a * b :=
      Real.sq_sqrt hd.le
    calc
      ((1 + c + Real.sqrt (mobiusRealDisc a b c)) / 2) *
          ((1 + c - Real.sqrt (mobiusRealDisc a b c)) / 2)
        = ((1 + c) ^ 2 - Real.sqrt (mobiusRealDisc a b c) ^ 2) / 4 := by ring
      _ = ((1 + c) ^ 2 - ((c - 1) ^ 2 + 4 * a * b)) / 4 := by rw [hsq]
      _ = c - a * b := by ring
  have hβ0 : mobiusRealBeta a b c ≠ 0 := by
    intro h0
    apply hc
    rw [h0, mul_zero] at hprod
    linarith
  refine ⟨hβ0, fun habs ↦ ?_⟩
  rw [abs_div, div_eq_one_iff_eq (abs_ne_zero.mpr hβ0)] at habs
  rcases abs_eq_abs.mp habs with heq | hneg
  · rw [mobiusRealAlpha_def, mobiusRealBeta_def, ← mobiusRealDisc_def] at heq
    have hsqrt0 : Real.sqrt (mobiusRealDisc a b c) = 0 := by linarith
    exact (Real.sqrt_pos.mpr hd).ne' hsqrt0
  · rw [mobiusRealAlpha_def, mobiusRealBeta_def, ← mobiusRealDisc_def] at hneg
    have hc1 : c + 1 = 0 := by linarith
    have hK2 : mobiusK a b c 2 ≠ 0 := hK 2 le_rfl
    rw [mobiusK_two, add_comm] at hK2
    exact hK2 hc1

/-- Real dynamical dichotomy when `0 < mobiusRealDisc a b c` and `(a, b, c) ∈ 𝕂`: any orbit
outside `Fix(f) ∪ 𝒫` converges to `mobiusRealFixedPt₂ a b c` when `|α / β| < 1` and to
`mobiusRealFixedPt₁ a b c` when `1 < |α / β|`. -/
theorem tendsto_iterate_mobiusFun_real_of_disc_pos {a b c x : ℝ} (hb : b ≠ 0) (hc : c ≠ a * b)
    (hK : (a, b, c) ∈ mobiusRealSetK) (hd : 0 < mobiusRealDisc a b c)
    (hx : x ∉ mobiusFixedPts a b c ∪ mobiusBadSet a b c) :
    (|mobiusRealAlpha a b c / mobiusRealBeta a b c| < 1 →
        Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 (mobiusRealFixedPt₂ a b c))) ∧
      (1 < |mobiusRealAlpha a b c / mobiusRealBeta a b c| →
        Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 (mobiusRealFixedPt₁ a b c))) := by
  have hx_not_fix : x ∉ mobiusFixedPts a b c := fun h ↦ hx (Or.inl h)
  have hx_not_bad : x ∉ mobiusBadSet a b c := fun h ↦ hx (Or.inr h)
  have hpair := mobiusFixedPts_eq_pair_real hb hc hd
  have hx₁_mem : mobiusRealFixedPt₁ a b c ∈ mobiusFixedPts a b c := by
    rw [hpair]; exact Or.inl rfl
  have hx₂_mem : mobiusRealFixedPt₂ a b c ∈ mobiusFixedPts a b c := by
    rw [hpair]; exact Or.inr rfl
  have hx₁₂_ne : mobiusRealFixedPt₁ a b c ≠ mobiusRealFixedPt₂ a b c :=
    mobiusRealFixedPt₁_ne_fixedPt₂ hb hd
  have hxx₁ : x ≠ mobiusRealFixedPt₁ a b c := fun h ↦ hx_not_fix (h ▸ hx₁_mem)
  have hxx₂ : x ≠ mobiusRealFixedPt₂ a b c := fun h ↦ hx_not_fix (h ▸ hx₂_mem)
  have hbx₁ : b * mobiusRealFixedPt₁ a b c + c = mobiusRealAlpha a b c := by
    rw [mobiusRealFixedPt₁_def, mobiusRealDisc_def, mobiusRealAlpha_def]
    field_simp [hb]
    ring
  have hbx₂ : b * mobiusRealFixedPt₂ a b c + c = mobiusRealBeta a b c := by
    rw [mobiusRealFixedPt₂_def, mobiusRealDisc_def, mobiusRealBeta_def]
    field_simp [hb]
    ring
  have hα0 : mobiusRealAlpha a b c ≠ 0 := by
    rw [← hbx₁]
    exact mul_fixed_add_ne_zero hc hx₁_mem
  have hβ0 : mobiusRealBeta a b c ≠ 0 := (mobiusRealAlpha_div_beta_abs_ne_one hc hK hd).1
  set r : ℝ := (x - mobiusRealFixedPt₁ a b c) / (x - mobiusRealFixedPt₂ a b c)
  have hr0 : r ≠ 0 := div_ne_zero (sub_ne_zero.mpr hxx₁) (sub_ne_zero.mpr hxx₂)
  have hiter (n : ℕ) :
      (mobiusFun a b c)^[n] x =
        (mobiusRealFixedPt₁ a b c - ((mobiusRealBeta a b c / mobiusRealAlpha a b c) ^ n * r) *
          mobiusRealFixedPt₂ a b c) /
          (1 - (mobiusRealBeta a b c / mobiusRealAlpha a b c) ^ n * r) := by
    have h := (iterate_mobiusFun_eq_of_two_fixedPts hc hx₁_mem hx₂_mem hx₁₂_ne hx_not_bad hxx₂ n).2
    simpa only [hbx₁, hbx₂, r] using h
  have heq_fn : (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) = fun n : ℕ ↦
      (mobiusRealFixedPt₁ a b c - ((mobiusRealBeta a b c / mobiusRealAlpha a b c) ^ n * r) *
        mobiusRealFixedPt₂ a b c) /
        (1 - (mobiusRealBeta a b c / mobiusRealAlpha a b c) ^ n * r) := funext hiter
  rw [heq_fn]
  constructor
  · intro hlt
    have hratio_gt : 1 < |mobiusRealBeta a b c / mobiusRealAlpha a b c| := by
      have hα_pos : 0 < |mobiusRealAlpha a b c| := abs_pos.mpr hα0
      have hβ_pos : 0 < |mobiusRealBeta a b c| := abs_pos.mpr hβ0
      rw [abs_div] at hlt ⊢
      exact (one_lt_div hα_pos).mpr ((div_lt_one hβ_pos).mp hlt)
    have ht_norm : Tendsto
        (fun n : ℕ ↦ ‖(mobiusRealBeta a b c / mobiusRealAlpha a b c) ^ n * r‖) atTop atTop := by
      have hpow : Tendsto (fun n : ℕ ↦ |mobiusRealBeta a b c / mobiusRealAlpha a b c| ^ n)
          atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hratio_gt
      simpa only [Real.norm_eq_abs, abs_mul, abs_pow] using
        hpow.atTop_mul_const (abs_pos.mpr hr0)
    have hinv_t : Tendsto
        (fun n : ℕ ↦ ((mobiusRealBeta a b c / mobiusRealAlpha a b c) ^ n * r)⁻¹) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hinv_norm :
          Tendsto (fun n : ℕ ↦ ‖(mobiusRealBeta a b c / mobiusRealAlpha a b c) ^ n * r‖⁻¹)
            atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ht_norm
      simpa only [norm_inv] using hinv_norm
    have hrewrite : ∀ᶠ n : ℕ in atTop,
        (mobiusRealFixedPt₁ a b c - ((mobiusRealBeta a b c / mobiusRealAlpha a b c) ^ n * r) *
          mobiusRealFixedPt₂ a b c) /
            (1 - (mobiusRealBeta a b c / mobiusRealAlpha a b c) ^ n * r) =
          (mobiusRealFixedPt₁ a b c *
            ((mobiusRealBeta a b c / mobiusRealAlpha a b c) ^ n * r)⁻¹ -
              mobiusRealFixedPt₂ a b c) /
            (((mobiusRealBeta a b c / mobiusRealAlpha a b c) ^ n * r)⁻¹ - 1) := by
      refine (Eventually.mono (tendsto_atTop.mp ht_norm 1) fun n hn ↦ ?_)
      have htn0 : (mobiusRealBeta a b c / mobiusRealAlpha a b c) ^ n * r ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hn
        linarith
      field_simp [htn0]
    refine Tendsto.congr' (hrewrite.mono fun _ h ↦ h.symm) ?_
    have hnum : Tendsto (fun n : ℕ ↦
        mobiusRealFixedPt₁ a b c *
          ((mobiusRealBeta a b c / mobiusRealAlpha a b c) ^ n * r)⁻¹ -
            mobiusRealFixedPt₂ a b c) atTop (𝓝 (-mobiusRealFixedPt₂ a b c)) := by
      simpa only [mul_zero, zero_sub] using (tendsto_const_nhds.mul hinv_t).sub tendsto_const_nhds
    have hden : Tendsto (fun n : ℕ ↦
        ((mobiusRealBeta a b c / mobiusRealAlpha a b c) ^ n * r)⁻¹ - 1) atTop (𝓝 (-1 : ℝ)) := by
      simpa only [zero_sub] using hinv_t.sub tendsto_const_nhds
    have hdiv : Tendsto (fun n : ℕ ↦
        (mobiusRealFixedPt₁ a b c *
          ((mobiusRealBeta a b c / mobiusRealAlpha a b c) ^ n * r)⁻¹ -
            mobiusRealFixedPt₂ a b c) /
          (((mobiusRealBeta a b c / mobiusRealAlpha a b c) ^ n * r)⁻¹ - 1))
        atTop (𝓝 ((-mobiusRealFixedPt₂ a b c) / (-1 : ℝ))) :=
      hnum.div hden (by norm_num)
    simpa only [div_neg, div_one, neg_neg] using hdiv
  · intro hgt
    have hratio_lt : |mobiusRealBeta a b c / mobiusRealAlpha a b c| < 1 := by
      have hα_pos : 0 < |mobiusRealAlpha a b c| := abs_pos.mpr hα0
      have hβ_pos : 0 < |mobiusRealBeta a b c| := abs_pos.mpr hβ0
      rw [abs_div] at hgt ⊢
      exact (div_lt_one hα_pos).mpr ((one_lt_div hβ_pos).mp hgt)
    have ht0 : Tendsto (fun n : ℕ ↦ (mobiusRealBeta a b c / mobiusRealAlpha a b c) ^ n * r)
        atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hratio_lt).mul tendsto_const_nhds
    have hnum : Tendsto (fun n : ℕ ↦
        mobiusRealFixedPt₁ a b c - ((mobiusRealBeta a b c / mobiusRealAlpha a b c) ^ n * r) *
          mobiusRealFixedPt₂ a b c) atTop (𝓝 (mobiusRealFixedPt₁ a b c)) := by
      simpa only [zero_mul, sub_zero] using
        tendsto_const_nhds.sub (ht0.mul tendsto_const_nhds)
    have hden : Tendsto (fun n : ℕ ↦
        1 - (mobiusRealBeta a b c / mobiusRealAlpha a b c) ^ n * r) atTop (𝓝 (1 : ℝ)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub ht0
    have hdiv : Tendsto (fun n : ℕ ↦
        (mobiusRealFixedPt₁ a b c - ((mobiusRealBeta a b c / mobiusRealAlpha a b c) ^ n * r) *
          mobiusRealFixedPt₂ a b c) /
          (1 - (mobiusRealBeta a b c / mobiusRealAlpha a b c) ^ n * r))
        atTop (𝓝 (mobiusRealFixedPt₁ a b c / 1)) :=
      hnum.div hden one_ne_zero
    rwa [div_one] at hdiv

/-- Parabolic real dynamical regime: when `mobiusRealDisc a b c = 0`, every orbit outside
`Fix(f) ∪ 𝒫` converges to the unique fixed point `(1 - c) / (2 * b)`. -/
theorem tendsto_iterate_mobiusFun_real_of_disc_eq_zero {a b c x : ℝ} (hb : b ≠ 0) (hc : c ≠ a * b)
    (hd : mobiusRealDisc a b c = 0) (hx : x ∉ mobiusFixedPts a b c ∪ mobiusBadSet a b c) :
    Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 ((1 - c) / (2 * b))) := by
  have hx_not_fix : x ∉ mobiusFixedPts a b c := fun h ↦ hx (Or.inl h)
  have hx_not_bad : x ∉ mobiusBadSet a b c := fun h ↦ hx (Or.inr h)
  set x₀ : ℝ := (1 - c) / (2 * b)
  set w : ℝ := (c + 1) / (2 * b)
  have hxx₀ : x ≠ x₀ := by
    intro heq
    apply hx_not_fix
    rw [mobiusFixedPts_eq_singleton_real hb hc hd]
    exact heq
  have hdx : x - x₀ ≠ 0 := sub_ne_zero.mpr hxx₀
  have hiter : (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) =
      fun n : ℕ ↦ x₀ + w * (x - x₀) / (w + (n : ℝ) * (x - x₀)) := by
    ext n
    have hpar := (iterate_mobiusFun_sub_parabolic two_ne_zero hb hc hd hx_not_bad n).2
    linarith
  rw [hiter]
  have hden_norm : Tendsto (fun n : ℕ ↦ ‖w + (n : ℝ) * (x - x₀)‖) atTop atTop := by
    have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * |x - x₀|) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.mpr hdx)
    refine tendsto_atTop_mono (fun n : ℕ ↦ ?_) (hmul.atTop_add (tendsto_const_nhds (x := -|w|)))
    rw [Real.norm_eq_abs]
    have htri := abs_sub_abs_le_abs_sub ((n : ℝ) * (x - x₀)) (-w)
    rw [abs_neg, sub_neg_eq_add, add_comm] at htri
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at htri
    linarith
  have hfrac : Tendsto (fun n : ℕ ↦ w * (x - x₀) / (w + (n : ℝ) * (x - x₀))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hinv : Tendsto (fun n : ℕ ↦ ‖w + (n : ℝ) * (x - x₀)‖⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hden_norm
    have hmul : Tendsto (fun n : ℕ ↦ ‖w * (x - x₀)‖ / ‖w + (n : ℝ) * (x - x₀)‖) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := ‖w * (x - x₀)‖)).mul hinv
    simpa only [norm_div] using hmul
  simpa only [add_zero] using tendsto_const_nhds.add hfrac

/-- Elliptic real dynamical regime on `𝕂`: when `mobiusRealDisc a b c < 0` and
`(a, b, c) ∈ 𝕂`, every forward trajectory `{f^n(x) | n ≥ 1}` avoiding the pole set `𝒫` is dense
in `ℝ`. -/
theorem denseRange_iterate_mobiusFun_real_of_disc_neg {a b c x : ℝ} (hb : b ≠ 0)
    (hK : (a, b, c) ∈ mobiusRealSetK) (hd : mobiusRealDisc a b c < 0)
    (hx : x ∉ mobiusFixedPts a b c ∪ mobiusBadSet a b c) :
    DenseRange (fun n : ℕ ↦ (mobiusFun a b c)^[n + 1] x) := by
  have hx_not_bad : x ∉ mobiusBadSet a b c := fun h ↦ hx (Or.inr h)
  set Δ : ℝ := -mobiusRealDisc a b c
  have hΔ_pos : 0 < Δ := neg_pos.mpr hd
  have hdet_id : 4 * (c - a * b) = (c + 1) ^ 2 + Δ := by
    dsimp [Δ]
    rw [mobiusRealDisc_def]
    ring
  have hc_ab_pos : 0 < c - a * b := by nlinarith [sq_nonneg (c + 1)]
  set r : ℝ := Real.sqrt (c - a * b)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hc_ab_pos
  have hr_sq : r ^ 2 = c - a * b := Real.sq_sqrt hc_ab_pos.le
  set u : ℝ := (1 + c) / (2 * r)
  have hu_sq : u ^ 2 < 1 := by
    dsimp [u]
    rw [div_pow, div_lt_one (by positivity), mul_pow, hr_sq]
    linarith
  have hu_lt : u < 1 := by nlinarith [sq_nonneg (1 - u)]
  have hu_gt : -1 < u := by nlinarith [sq_nonneg (1 + u)]
  set θ : ℝ := Real.arccos u
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr hu_lt
  have hθ_lt_pi : θ < Real.pi := Real.arccos_lt_pi.mpr hu_gt
  have hcos_θ : Real.cos θ = u := Real.cos_arccos hu_gt.le hu_lt.le
  have hsin_θ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have h2rcos : 2 * r * Real.cos θ = 1 + c := by
    rw [hcos_θ]
    dsimp [u]
    field_simp [hr_pos.ne']
  set αC : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  set βC : ℂ := (r : ℂ) * Complex.exp ((-θ : ℂ) * Complex.I)
  have hsumC : αC + βC = 1 + (c : ℂ) := by
    dsimp [αC, βC]
    rw [← mul_add, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    have hcosC : (r : ℂ) * (2 * Complex.cos (θ : ℂ)) = ((2 * r * Real.cos θ : ℝ) : ℂ) := by
      push_cast; ring
    calc
      (r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I +
          (Complex.cos (θ : ℂ) + -Complex.sin (θ : ℂ) * Complex.I))
        = (r : ℂ) * (2 * Complex.cos (θ : ℂ)) := by ring
      _ = ((2 * r * Real.cos θ : ℝ) : ℂ) := hcosC
      _ = ((1 + c : ℝ) : ℂ) := by rw [h2rcos]
      _ = 1 + (c : ℂ) := by push_cast; rfl
  have hprodC : αC * βC = (c : ℂ) - (a : ℂ) * (b : ℂ) := by
    dsimp [αC, βC]
    calc
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
          ((r : ℂ) * Complex.exp ((-θ : ℂ) * Complex.I))
        = (r : ℂ) ^ 2 * Complex.exp ((θ : ℂ) * Complex.I + (-θ : ℂ) * Complex.I) := by
            rw [Complex.exp_add]; ring
      _ = ((r ^ 2 : ℝ) : ℂ) * Complex.exp 0 := by
            rw [show (θ : ℂ) * Complex.I + (-θ : ℂ) * Complex.I = 0 by ring, Complex.ofReal_pow]
      _ = ((c - a * b : ℝ) : ℂ) := by rw [hr_sq, Complex.exp_zero, mul_one]
      _ = (c : ℂ) - (a : ℂ) * (b : ℂ) := by push_cast; rfl
  have hK_sin (q : ℕ) (hq : 1 ≤ q) :
      mobiusK a b c q = r ^ (q - 1) * Real.sin ((q : ℝ) * θ) / Real.sin θ := by
    have hdiffC : (αC - βC) * ((mobiusK a b c q : ℝ) : ℂ) = αC ^ q - βC ^ q := by
      have hmap : ((mobiusK a b c q : ℝ) : ℂ) = mobiusK (a : ℂ) (b : ℂ) (c : ℂ) q :=
        map_mobiusK Complex.ofRealHom a b c q
      rw [hmap]
      exact mul_mobiusK_eq_pow_sub_pow hsumC hprodC q
    have hαβ_eq : αC - βC = 2 * Complex.I * (r : ℂ) * (Real.sin θ : ℂ) := by
      dsimp [αC, βC]
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_sin]
      ring
    have hpow_eq : αC ^ q - βC ^ q =
        2 * Complex.I * (r : ℂ) ^ q * (Real.sin ((q : ℝ) * θ) : ℂ) := by
      dsimp [αC, βC]
      rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have h1 : (q : ℂ) * ((θ : ℂ) * Complex.I) = (((q : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : (q : ℂ) * ((-θ : ℂ) * Complex.I) = (-(((q : ℝ) * θ : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_sin]
      push_cast
      ring
    have hC_eq :
        ((mobiusK a b c q * Real.sin θ : ℝ) : ℂ) =
          ((r ^ (q - 1) * Real.sin ((q : ℝ) * θ) : ℝ) : ℂ) := by
      have h2Ir : (2 * Complex.I * (r : ℂ) : ℂ) ≠ 0 := by
        simp [hr_pos.ne', Complex.I_ne_zero]
      apply mul_left_cancel₀ h2Ir
      have hlhs : 2 * Complex.I * (r : ℂ) * ((mobiusK a b c q * Real.sin θ : ℝ) : ℂ) =
          (αC - βC) * ((mobiusK a b c q : ℝ) : ℂ) := by
        rw [hαβ_eq, Complex.ofReal_mul]
        ring
      have hrhs : 2 * Complex.I * (r : ℂ) * ((r ^ (q - 1) * Real.sin ((q : ℝ) * θ) : ℝ) : ℂ) =
          αC ^ q - βC ^ q := by
        rw [hpow_eq]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq)
        simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, pow_succ, Complex.ofReal_mul,
          Complex.ofReal_pow]
        ring
      rw [hlhs, hrhs, hdiffC]
    have hR_eq : mobiusK a b c q * Real.sin θ = r ^ (q - 1) * Real.sin ((q : ℝ) * θ) :=
      Complex.ofReal_inj.mp hC_eq
    exact (eq_div_iff hsin_θ_pos.ne').mpr hR_eq
  have hθ_irr : Irrational (θ / Real.pi) := by
    rw [irrational_iff_ne_rational]
    intro s q hq hdiv
    have hq0 : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
    have hq_abs_pos : 0 < q.natAbs := Int.natAbs_pos.mpr hq
    have hsin0 : Real.sin ((q.natAbs : ℝ) * θ) = 0 := by
      have harg_q : (q : ℝ) * θ = (s : ℤ) * Real.pi := by
        have h := congrArg (· * (q : ℝ) * Real.pi) hdiv
        field_simp [hq0, Real.pi_ne_zero] at h ⊢
        linarith
      rcases Int.natAbs_eq q with hqeq | hqeq
      · have hqR : (q.natAbs : ℝ) = (q : ℝ) := by
          have hZ : (q.natAbs : ℤ) = q := by omega
          simpa using congrArg (fun k : ℤ ↦ (k : ℝ)) hZ
        rw [hqR, harg_q, Real.sin_int_mul_pi]
      · have hqR : (q.natAbs : ℝ) = -(q : ℝ) := by
          have hZ : (q.natAbs : ℤ) = -q := by omega
          simpa using congrArg (fun k : ℤ ↦ (k : ℝ)) hZ
        rw [hqR, neg_mul, harg_q, Real.sin_neg, Real.sin_int_mul_pi, neg_zero]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq_abs_pos) with h1 | hq2
    · rw [← h1, Nat.cast_one, one_mul] at hsin0
      exact hsin_θ_pos.ne' hsin0
    · have hKq0 : mobiusK a b c q.natAbs = 0 := by
        rw [hK_sin q.natAbs (by omega), hsin0, mul_zero, zero_div]
      exact hK q.natAbs hq2 hKq0
  have htan_dense : DenseRange (fun n : ℕ ↦ Real.tan (((n + 1 : ℕ) : ℝ) * θ)) :=
    denseRange_tan_succ_natCast_mul_iff.mpr hθ_irr
  set A : ℝ := x * r * Real.cos θ + (a - c * x)
  set B : ℝ := x * r * Real.sin θ
  set C : ℝ := b * x - 1 + r * Real.cos θ
  set D₀ : ℝ := r * Real.sin θ
  have hquad_ne : b * x ^ 2 + (c - 1) * x - a ≠ 0 := by
    intro h0
    have h4b : 4 * b * (b * x ^ 2 + (c - 1) * x - a) = 0 := by rw [h0, mul_zero]
    have hsq : (2 * b * x + (c - 1)) ^ 2 = mobiusRealDisc a b c := by
      rw [mobiusRealDisc_def]
      linarith
    have hnonneg : 0 ≤ mobiusRealDisc a b c := hsq ▸ sq_nonneg _
    exact hd.not_ge hnonneg
  have hdet_mob_ne : A * D₀ - B * C ≠ 0 := by
    have hdet_eq : A * D₀ - B * C = -(r * Real.sin θ * (b * x ^ 2 + (c - 1) * x - a)) := by
      dsimp [A, B, C, D₀]
      ring
    rw [hdet_eq, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero hr_pos.ne' hsin_θ_pos.ne') hquad_ne
  let g : ℝ → ℝ := fun t ↦ (A * t + B) / (C * t + D₀)
  have hiter_eq (n : ℕ) :
      (mobiusFun a b c)^[n + 1] x = g (Real.tan (((n + 1 : ℕ) : ℝ) * θ)) := by
    have hlt : ∀ k < n + 1, (mobiusFun a b c)^[k] x ≠ -c / b :=
      fun k _ ↦ iterate_ne_pole_of_notMem_mobiusBadSet hx_not_bad k
    have hmat := iterate_mobiusFun_eq_mat_div hb hlt
    rcases mobiusMat_pow_entries a b c (n + 1) with ⟨h00, h01, h10, hK_succ, _⟩
    have h11 : (mobiusMat a b c ^ (n + 1)) 1 1 =
        mobiusK a b c (n + 2) - mobiusK a b c (n + 1) := by linarith
    have hden_K : (mobiusMat a b c ^ (n + 1)) 1 0 * x + (mobiusMat a b c ^ (n + 1)) 1 1 =
        (b * x - 1) * mobiusK a b c (n + 1) + mobiusK a b c (n + 2) := by
      rw [h10, h11]; ring
    have hnum_K : (mobiusMat a b c ^ (n + 1)) 0 0 * x + (mobiusMat a b c ^ (n + 1)) 0 1 =
        x * mobiusK a b c (n + 2) + (a - c * x) * mobiusK a b c (n + 1) := by
      rw [h00, h11, h01]; ring
    have hKm1 : mobiusK a b c (n + 1) =
        r ^ n * Real.sin (((n + 1 : ℕ) : ℝ) * θ) / Real.sin θ := by
      simpa only [Nat.add_sub_cancel] using hK_sin (n + 1) (Nat.succ_pos n)
    have hKm2 : mobiusK a b c (n + 2) =
        r ^ (n + 1) * Real.sin (((n + 2 : ℕ) : ℝ) * θ) / Real.sin θ := by
      simpa only [show n + 2 - 1 = n + 1 from rfl] using hK_sin (n + 2) (by omega)
    have hsin_succ : Real.sin (((n + 2 : ℕ) : ℝ) * θ) =
        Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ +
          Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
      have harg : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by
        push_cast; ring
      rw [harg, Real.sin_add]
    have hcos_ne : Real.cos (((n + 1 : ℕ) : ℝ) * θ) ≠ 0 :=
      cos_natCast_mul_ne_zero_of_irrational hθ_irr (Nat.succ_pos n)
    have hfac_ne : r ^ n * Real.cos (((n + 1 : ℕ) : ℝ) * θ) / Real.sin θ ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero n hr_pos.ne') hcos_ne) hsin_θ_pos.ne'
    have htan_eq : Real.sin (((n + 1 : ℕ) : ℝ) * θ) =
        Real.tan (((n + 1 : ℕ) : ℝ) * θ) * Real.cos (((n + 1 : ℕ) : ℝ) * θ) := by
      rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_ne]
    have hden_fac : (mobiusMat a b c ^ (n + 1)) 1 0 * x + (mobiusMat a b c ^ (n + 1)) 1 1 =
        (r ^ n * Real.cos (((n + 1 : ℕ) : ℝ) * θ) / Real.sin θ) *
          (C * Real.tan (((n + 1 : ℕ) : ℝ) * θ) + D₀) := by
      rw [hden_K, hKm1, hKm2, hsin_succ, htan_eq, pow_succ]
      dsimp [C, D₀]
      ring
    have hnum_fac : (mobiusMat a b c ^ (n + 1)) 0 0 * x + (mobiusMat a b c ^ (n + 1)) 0 1 =
        (r ^ n * Real.cos (((n + 1 : ℕ) : ℝ) * θ) / Real.sin θ) *
          (A * Real.tan (((n + 1 : ℕ) : ℝ) * θ) + B) := by
      rw [hnum_K, hKm1, hKm2, hsin_succ, htan_eq, pow_succ]
      dsimp [A, B]
      ring
    rw [hmat, hnum_fac, hden_fac, mul_div_mul_left _ _ hfac_ne]
  rw [Metric.denseRange_iff]
  intro y ε hε
  obtain ⟨y', hy'_ball, hy'_ne⟩ : ∃ y' ∈ Metric.ball y ε, C * y' ≠ A := by
    by_cases hC0 : C = 0
    · refine ⟨y, Metric.mem_ball_self hε, ?_⟩
      intro h0
      rw [hC0, zero_mul] at h0
      apply hdet_mob_ne
      rw [← h0, zero_mul, hC0, mul_zero, sub_self]
    · have hy_ne_A_div_C : ∃ y' ∈ Metric.ball y ε, y' ≠ A / C := by
        by_cases hy_eq : y = A / C
        · refine ⟨y + ε / 2, ?_, ?_⟩
          · rw [Metric.mem_ball, Real.dist_eq]
            simp only [add_sub_cancel_left]
            rw [abs_of_pos (half_pos hε)]
            linarith
          · linarith
        · exact ⟨y, Metric.mem_ball_self hε, hy_eq⟩
      rcases hy_ne_A_div_C with ⟨y', hy'_ball, hy'_div⟩
      refine ⟨y', hy'_ball, fun h0 ↦ hy'_div ((eq_div_iff hC0).mpr (by linarith))⟩
  set t₀ : ℝ := (D₀ * y' - B) / (A - C * y')
  have hAC_ne : A - C * y' ≠ 0 := sub_ne_zero.mpr hy'_ne.symm
  have hden_t₀ : C * t₀ + D₀ ≠ 0 := by
    have hcalc : C * t₀ + D₀ = (A * D₀ - B * C) / (A - C * y') := by
      dsimp [t₀]
      field_simp [hAC_ne]
      ring
    rw [hcalc]
    exact div_ne_zero hdet_mob_ne hAC_ne
  have hg_t₀ : g t₀ = y' := by
    dsimp [g]
    rw [div_eq_iff hden_t₀]
    refine mul_right_cancel₀ hAC_ne ?_
    have ht₀_mul : t₀ * (A - C * y') = D₀ * y' - B := div_mul_cancel₀ _ hAC_ne
    calc
      (A * t₀ + B) * (A - C * y') = A * (t₀ * (A - C * y')) + B * (A - C * y') := by ring
      _ = A * (D₀ * y' - B) + B * (A - C * y') := by rw [ht₀_mul]
      _ = y' * (C * (D₀ * y' - B) + D₀ * (A - C * y')) := by ring
      _ = y' * (C * (t₀ * (A - C * y')) + D₀ * (A - C * y')) := by rw [ht₀_mul]
      _ = y' * (C * t₀ + D₀) * (A - C * y') := by ring
  have hg_cont : ContinuousAt g t₀ :=
    ((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
      ((continuousAt_const.mul continuousAt_id).add continuousAt_const) hden_t₀
  obtain ⟨ε', hε'_pos, hball'⟩ := Metric.mem_nhds_iff.mp
    (hg_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hg_t₀ ▸ hy'_ball)))
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp htan_dense t₀ ε' hε'_pos
  refine ⟨n, ?_⟩
  rw [hiter_eq n, dist_comm]
  exact hball' (by rwa [Metric.mem_ball, dist_comm])

/-- Theorem 2 (`AR-p-adic_2.tex`, lines 457–468): real dynamical trichotomy on `𝕂`. For
`(a, b, c) ∈ mobiusRealSetK` with `b ≠ 0`, `c ≠ a * b`, and
`x ∉ mobiusFixedPts a b c ∪ mobiusBadSet a b c`:
1. if `0 < mobiusRealDisc a b c`, `(mobiusFun a b c)^[n] x` converges to
   `mobiusRealFixedPt₂ a b c` when `|α / β| < 1` and to `mobiusRealFixedPt₁ a b c` when
   `1 < |α / β|`;
2. if `mobiusRealDisc a b c = 0`, `(mobiusFun a b c)^[n] x` converges to
   `mobiusRealFixedPt₁ a b c` (`= (1 - c) / (2 * b)`);
3. if `mobiusRealDisc a b c < 0`, the forward trajectory `{(mobiusFun a b c)^[n + 1] x}` is
   dense in `ℝ`. -/
theorem theorem2_real_trichotomy {a b c x : ℝ} (hb : b ≠ 0) (hc : c ≠ a * b)
    (hK : (a, b, c) ∈ mobiusRealSetK)
    (hx : x ∉ mobiusFixedPts a b c ∪ mobiusBadSet a b c) :
    (0 < mobiusRealDisc a b c →
        (|mobiusRealAlpha a b c / mobiusRealBeta a b c| < 1 →
            Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop
              (𝓝 (mobiusRealFixedPt₂ a b c))) ∧
          (1 < |mobiusRealAlpha a b c / mobiusRealBeta a b c| →
            Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop
              (𝓝 (mobiusRealFixedPt₁ a b c)))) ∧
      (mobiusRealDisc a b c = 0 →
        Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop
          (𝓝 (mobiusRealFixedPt₁ a b c))) ∧
      (mobiusRealDisc a b c < 0 →
        DenseRange (fun n : ℕ ↦ (mobiusFun a b c)^[n + 1] x)) := by
  refine ⟨fun hd ↦ tendsto_iterate_mobiusFun_real_of_disc_pos hb hc hK hd hx,
    fun hd ↦ ?_,
    fun hd ↦ denseRange_iterate_mobiusFun_real_of_disc_neg hb hK hd hx⟩
  rw [mobiusRealFixedPt₁_eq_of_disc_eq_zero hd]
  exact tendsto_iterate_mobiusFun_real_of_disc_eq_zero hb hc hd hx

/-- Non-vacuity witness in the positive-discriminant real regime: `(0, 1, 2) ∈ 𝕂` with `1 ≠ 0`,
`2 ≠ 0 * 1`, and `mobiusRealDisc 0 1 2 = 1 > 0`. -/
theorem mem_mobiusRealSetK_witness_disc_pos :
    ((0 : ℝ), (1 : ℝ), (2 : ℝ)) ∈ mobiusRealSetK ∧
      (1 : ℝ) ≠ 0 ∧ (2 : ℝ) ≠ 0 * 1 ∧ 0 < mobiusRealDisc 0 1 2 := by
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · intro q hq heq
    have hmap : ((mobiusK (0 : ℤ) 1 2 q : ℤ) : ℝ) = mobiusK (0 : ℝ) 1 2 q := by
      simpa using map_mobiusK (Int.castRingHom ℝ) (0 : ℤ) 1 2 q
    rw [← hmap, Int.cast_eq_zero] at heq
    have hdiff := mul_mobiusK_eq_pow_sub_pow (a := (0 : ℤ)) (b := (1 : ℤ)) (c := (2 : ℤ))
      (α := (2 : ℤ)) (β := (1 : ℤ)) (by norm_num) (by norm_num) q
    rw [heq, mul_zero, one_pow] at hdiff
    have hpow : (1 : ℤ) < (2 : ℤ) ^ q := one_lt_pow₀ (by norm_num) (by omega)
    omega
  · rw [mobiusRealDisc_def]
    norm_num

/-- Non-vacuity witness in the zero-discriminant real regime: `(0, 1, 1) ∈ 𝕂` with `1 ≠ 0`,
`1 ≠ 0 * 1`, and `mobiusRealDisc 0 1 1 = 0`. -/
theorem mem_mobiusRealSetK_witness_disc_zero :
    ((0 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ mobiusRealSetK ∧
      (1 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 * 1 ∧ mobiusRealDisc 0 1 1 = 0 := by
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · intro q hq heq
    have hmap : ((mobiusK (0 : ℤ) 1 1 q : ℤ) : ℝ) = mobiusK (0 : ℝ) 1 1 q := by
      simpa using map_mobiusK (Int.castRingHom ℝ) (0 : ℤ) 1 1 q
    rw [← hmap, Int.cast_eq_zero] at heq
    have hK := mobiusK_eq_natCast_mul_pow (a := (0 : ℤ)) (b := (1 : ℤ)) (c := (1 : ℤ))
      (α := (1 : ℤ)) (by norm_num) (by norm_num) q
    rw [one_pow, mul_one] at hK
    omega
  · rw [mobiusRealDisc_def]
    norm_num

/-- Non-vacuity witness in the negative-discriminant real regime: `(-1, 2, 1) ∈ 𝕂` and
`mobiusRealDisc (-1) 2 1 = -8 < 0`. -/
theorem mem_mobiusRealSetK_witness_disc_neg :
    ((-1 : ℝ), (2 : ℝ), (1 : ℝ)) ∈ mobiusRealSetK ∧ mobiusRealDisc (-1) 2 1 < 0 := by
  have hmod (q : ℕ) : 1 ≤ q → (mobiusK (-1 : ℤ) 2 1 q) % 3 ≠ 0 := by
    induction q using Nat.twoStepInduction with
    | zero => intro h; omega
    | one =>
      intro _
      rw [mobiusK_one]
      norm_num
    | more q _ ih1 =>
      intro _
      rcases q with _ | q
      · rw [mobiusK_two]
        norm_num
      · rw [mobiusK_add_two]
        have h1 : (1 + 1 : ℤ) = 2 := by norm_num
        have h2 : (1 - (-1 : ℤ) * 2 : ℤ) = 3 := by norm_num
        rw [h1, h2]
        have ih1' : mobiusK (-1 : ℤ) 2 1 (q + 2) % 3 ≠ 0 := ih1 (by omega)
        have hmul : (2 * mobiusK (-1 : ℤ) 2 1 (q + 2) -
            3 * mobiusK (-1 : ℤ) 2 1 (q + 1)) % 3 =
            (2 * (mobiusK (-1 : ℤ) 2 1 (q + 2) % 3)) % 3 := by
          rw [Int.sub_emod, Int.mul_emod, Int.mul_emod 3, Int.emod_self, zero_mul, Int.zero_emod,
            sub_zero, Int.emod_emod]
          norm_num
        rw [hmul]
        have hlo : 0 ≤ mobiusK (-1 : ℤ) 2 1 (q + 2) % 3 := Int.emod_nonneg _ (by decide)
        have hhi : mobiusK (-1 : ℤ) 2 1 (q + 2) % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
        omega
  refine ⟨?_, ?_⟩
  · intro q hq heq
    have hmap : ((mobiusK (-1 : ℤ) 2 1 q : ℤ) : ℝ) = mobiusK (-1 : ℝ) 2 1 q := by
      simpa using map_mobiusK (Int.castRingHom ℝ) (-1 : ℤ) 2 1 q
    rw [← hmap, Int.cast_eq_zero] at heq
    exact hmod q (by omega) (by rw [heq]; norm_num)
  · rw [mobiusRealDisc_def]
    norm_num

/-- Joint non-vacuity witness for `theorem2_real_trichotomy` in the positive-discriminant regime:
for `(a, b, c) = (0, 1, 2)` and `x = 1`, all hypotheses hold and the orbit converges to `0`. -/
theorem theorem2_real_witness_disc_pos :
    ((0 : ℝ), 1, 2) ∈ mobiusRealSetK ∧ (1 : ℝ) ≠ 0 ∧ (2 : ℝ) ≠ 0 * 1 ∧
      0 < mobiusRealDisc 0 1 2 ∧ (1 : ℝ) ∉ mobiusFixedPts 0 1 2 ∪ mobiusBadSet 0 1 2 ∧
      Tendsto (fun n : ℕ ↦ (mobiusFun (0 : ℝ) 1 2)^[n] 1) atTop (𝓝 0) := by
  rcases mem_mobiusRealSetK_witness_disc_pos with ⟨hK, hb, hc, hd⟩
  have hx_not_fix : (1 : ℝ) ∉ mobiusFixedPts 0 1 2 := by
    rw [mem_mobiusFixedPts_iff, Function.IsFixedPt, mobiusFun_apply]
    norm_num
  have hpos : ∀ n : ℕ, 0 < (mobiusFun (0 : ℝ) 1 2)^[n] 1 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Function.iterate_succ_apply', mobiusFun_apply]
      exact div_pos (by linarith) (by linarith)
  have hx_not_bad : (1 : ℝ) ∉ mobiusBadSet 0 1 2 := by
    rw [mem_mobiusBadSet_iff]
    rintro ⟨n, hn⟩
    have hn_pos := hpos n
    linarith
  have hx : (1 : ℝ) ∉ mobiusFixedPts 0 1 2 ∪ mobiusBadSet 0 1 2 :=
    fun h ↦ h.elim hx_not_fix hx_not_bad
  refine ⟨hK, hb, hc, hd, hx, ?_⟩
  have hα : mobiusRealAlpha 0 1 2 = 2 := by
    rw [mobiusRealAlpha_def]
    norm_num
  have hβ : mobiusRealBeta 0 1 2 = 1 := by
    rw [mobiusRealBeta_def]
    norm_num
  have hx₁ : mobiusRealFixedPt₁ 0 1 2 = 0 := by
    rw [mobiusRealFixedPt₁_def, mobiusRealDisc_def]
    norm_num
  have hgt : 1 < |mobiusRealAlpha 0 1 2 / mobiusRealBeta 0 1 2| := by
    rw [hα, hβ]
    norm_num
  have ht := ((theorem2_real_trichotomy hb hc hK hx).1 hd).2 hgt
  rwa [hx₁] at ht

/-- Joint non-vacuity witness for `theorem2_real_trichotomy` in the zero-discriminant regime:
for `(a, b, c) = (0, 1, 1)` and `x = 1`, all hypotheses hold and the orbit converges to `0`. -/
theorem theorem2_real_witness_disc_zero :
    ((0 : ℝ), 1, 1) ∈ mobiusRealSetK ∧ (1 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 * 1 ∧
      mobiusRealDisc 0 1 1 = 0 ∧ (1 : ℝ) ∉ mobiusFixedPts 0 1 1 ∪ mobiusBadSet 0 1 1 ∧
      Tendsto (fun n : ℕ ↦ (mobiusFun (0 : ℝ) 1 1)^[n] 1) atTop (𝓝 0) := by
  rcases mem_mobiusRealSetK_witness_disc_zero with ⟨hK, hb, hc, hd⟩
  have hx_not_fix : (1 : ℝ) ∉ mobiusFixedPts 0 1 1 := by
    rw [mem_mobiusFixedPts_iff, Function.IsFixedPt, mobiusFun_apply]
    norm_num
  have hpos : ∀ n : ℕ, 0 < (mobiusFun (0 : ℝ) 1 1)^[n] 1 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Function.iterate_succ_apply', mobiusFun_apply]
      exact div_pos (by linarith) (by linarith)
  have hx_not_bad : (1 : ℝ) ∉ mobiusBadSet 0 1 1 := by
    rw [mem_mobiusBadSet_iff]
    rintro ⟨n, hn⟩
    have hn_pos := hpos n
    linarith
  have hx : (1 : ℝ) ∉ mobiusFixedPts 0 1 1 ∪ mobiusBadSet 0 1 1 :=
    fun h ↦ h.elim hx_not_fix hx_not_bad
  refine ⟨hK, hb, hc, hd, hx, ?_⟩
  have hx₁ : mobiusRealFixedPt₁ 0 1 1 = 0 := by
    rw [mobiusRealFixedPt₁_def, hd]
    norm_num
  have ht := (theorem2_real_trichotomy hb hc hK hx).2.1 hd
  rwa [hx₁] at ht

/-- Joint non-vacuity witness for `theorem2_real_trichotomy` in the negative-discriminant regime:
for `(a, b, c) = (-1, 2, 1)` and `x = 0`, all hypotheses hold and the forward orbit is dense in
`ℝ`. -/
theorem theorem2_real_witness_disc_neg :
    ((-1 : ℝ), 2, 1) ∈ mobiusRealSetK ∧ (2 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ (-1) * 2 ∧
      mobiusRealDisc (-1) 2 1 < 0 ∧
      (0 : ℝ) ∉ mobiusFixedPts (-1) 2 1 ∪ mobiusBadSet (-1) 2 1 ∧
      DenseRange (fun n : ℕ ↦ (mobiusFun (-1 : ℝ) 2 1)^[n + 1] 0) := by
  classical
  rcases mem_mobiusRealSetK_witness_disc_neg with ⟨hK, hd⟩
  have hb : (2 : ℝ) ≠ 0 := by norm_num
  have hc : (1 : ℝ) ≠ (-1 : ℝ) * 2 := by norm_num
  have hx_not_fix : (0 : ℝ) ∉ mobiusFixedPts (-1) 2 1 := by
    rw [mobiusFixedPts_eq_empty_real hd]
    exact Set.notMem_empty 0
  have hmod : ∀ q : ℕ, 1 ≤ q → (mobiusK (-1 : ℤ) 2 1 q) % 3 ≠ 0 := by
    intro q
    induction q using Nat.twoStepInduction with
    | zero => intro h; omega
    | one =>
      intro _
      rw [mobiusK_one]
      norm_num
    | more q _ ih1 =>
      intro _
      rcases q with _ | q
      · rw [mobiusK_two]
        norm_num
      · rw [mobiusK_add_two]
        have h1 : (1 + 1 : ℤ) = 2 := by norm_num
        have h2 : (1 - (-1 : ℤ) * 2 : ℤ) = 3 := by norm_num
        rw [h1, h2]
        have ih1' : mobiusK (-1 : ℤ) 2 1 (q + 2) % 3 ≠ 0 := ih1 (by omega)
        have hmul : (2 * mobiusK (-1 : ℤ) 2 1 (q + 2) -
            3 * mobiusK (-1 : ℤ) 2 1 (q + 1)) % 3 =
            (2 * (mobiusK (-1 : ℤ) 2 1 (q + 2) % 3)) % 3 := by
          rw [Int.sub_emod, Int.mul_emod, Int.mul_emod 3, Int.emod_self, zero_mul, Int.zero_emod,
            sub_zero, Int.emod_emod]
          norm_num
        rw [hmul]
        have hlo : 0 ≤ mobiusK (-1 : ℤ) 2 1 (q + 2) % 3 := Int.emod_nonneg _ (by decide)
        have hhi : mobiusK (-1 : ℤ) 2 1 (q + 2) % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
        omega
  have hx_not_bad : (0 : ℝ) ∉ mobiusBadSet (-1) 2 1 := by
    intro hbad
    rw [mem_mobiusBadSet_iff] at hbad
    set n : ℕ := Nat.find hbad
    have hn : (mobiusFun (-1 : ℝ) 2 1)^[n] 0 = -(1 : ℝ) / 2 := Nat.find_spec hbad
    have hlt : ∀ k < n, (mobiusFun (-1 : ℝ) 2 1)^[k] 0 ≠ -(1 : ℝ) / 2 :=
      fun k hk ↦ Nat.find_min hbad hk
    have hmat := iterate_mobiusFun_eq_mat_div hb hlt
    have hden := mobiusMat_pow_den_ne_zero hb hlt
    simp only [mul_zero, zero_add] at hmat hden
    rcases mobiusMat_pow_entries (-1 : ℝ) 2 1 n with ⟨_, h01, _, hK_succ, _⟩
    have hdiv : ((-1 : ℝ) * mobiusK (-1 : ℝ) 2 1 n) / (mobiusMat (-1 : ℝ) 2 1 ^ n) 1 1 =
        -(1 : ℝ) / 2 := by
      rwa [← h01, ← hmat]
    have h11 : (mobiusMat (-1 : ℝ) 2 1 ^ n) 1 1 = 2 * mobiusK (-1 : ℝ) 2 1 n := by
      have hcross := (div_eq_div_iff hden two_ne_zero).mp hdiv
      linarith
    have hKR : mobiusK (-1 : ℝ) 2 1 (n + 1) = 3 * mobiusK (-1 : ℝ) 2 1 n := by
      rw [hK_succ, h11]
      ring
    have hmap1 : ((mobiusK (-1 : ℤ) 2 1 (n + 1) : ℤ) : ℝ) = mobiusK (-1 : ℝ) 2 1 (n + 1) := by
      simpa using map_mobiusK (Int.castRingHom ℝ) (-1 : ℤ) 2 1 (n + 1)
    have hmap0 : ((mobiusK (-1 : ℤ) 2 1 n : ℤ) : ℝ) = mobiusK (-1 : ℝ) 2 1 n := by
      simpa using map_mobiusK (Int.castRingHom ℝ) (-1 : ℤ) 2 1 n
    have hKZ : mobiusK (-1 : ℤ) 2 1 (n + 1) = 3 * mobiusK (-1 : ℤ) 2 1 n := by
      exact_mod_cast (show ((mobiusK (-1 : ℤ) 2 1 (n + 1) : ℤ) : ℝ) =
        ((3 * mobiusK (-1 : ℤ) 2 1 n : ℤ) : ℝ) by
        push_cast
        rw [hmap1, hmap0, hKR])
    have hmod_n1 := hmod (n + 1) (Nat.succ_pos n)
    rw [hKZ, Int.mul_emod_right] at hmod_n1
    exact hmod_n1 rfl
  have hx : (0 : ℝ) ∉ mobiusFixedPts (-1) 2 1 ∪ mobiusBadSet (-1) 2 1 :=
    fun h ↦ h.elim hx_not_fix hx_not_bad
  exact ⟨hK, hb, hc, hd, hx, (theorem2_real_trichotomy hb hc hK hx).2.2 hd⟩

end RealDynamics

end Papers.arxiv_2304_04001
