module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. D. Khoroshikh, V. G. Kurbatov, "An
   approximation of matrix exponential by a truncated Laguerre series", arXiv:2312.07291,
   https://arxiv.org/abs/2312.07291. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07291.LaguerreBasis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Derivatives with Respect to `τ`, Case `α = 0`, and Optimal Parameter Choice

Formalizes Section 5, Section 6 Corollary 4, and
Section 7 of `LO.tex` (`arXiv:2312.07291`),
building on `Papers.arxiv_2312_07291.LaguerreBasis` (which supplies the Hilbert basis
`genLaguerreHilbertBasis` and the Parseval tail identity `scalarApproxErrorSq_eq_tsum`).

## Main declarations

- `Papers.arxiv_2312_07291.brinkerCoeff`: Brinker coefficient $d_n = \sqrt{n(n+\alpha)}/(2\tau)$
  ($d_0 = 0$).
- `Papers.arxiv_2312_07291.hasDerivAt_genLaguerreFun_tau`: Proposition `\ref{p:Brinker:l}`.
- `Papers.arxiv_2312_07291.hasDerivAt_scalarLaguerreCoeff_tau`: Corollary `\ref{c:Brinker:s}`.
- `Papers.arxiv_2312_07291.hasDerivAt_scalarApproxErrorSq_tau`,
  `Papers.arxiv_2312_07291.hasDerivAt_scalarApproxErrorSq_tau_symm`: Corollary
  `\ref{c:Brinker:xi}`.
- `Papers.arxiv_2312_07291.scalarApproxErrorSq_zero_alpha`,
  `Papers.arxiv_2312_07291.scalarApproxErrorSq_zero_alpha_geom`: Corollary `\ref{c:zeta}`.
- `Papers.arxiv_2312_07291.spectralErrorSum`, `Papers.arxiv_2312_07291.spectralErrorMax`,
  `Papers.arxiv_2312_07291.hasDerivAt_spectralErrorSum_zero_alpha_tau`: Section
  `\ref{s:opt choice}` objective functions $\varphi, \psi$ and $\partial_\tau \varphi(N, \tau, 0)$.

## Source correspondence

Corresponds to Section 5 (`\label{s:partial tau}`, lines 513–591), Section 6 Corollary 4
(`\label{c:zeta}`, lines 621–633), and Section 7 (`\label{s:opt choice}`, lines 635–691) of
`LO.tex` (`arXiv:2312.07291`).

## Formalization Notes

- In `LO.tex` lines 568, 575, 650, and 659, a closing parenthesis is omitted in
  $\zeta(N, \tau, \alpha, \lambda)$; formalized with complete arguments.
-/

public section

open MeasureTheory Set Filter Topology Complex
open scoped Nat

namespace Papers.arxiv_2312_07291

/-! ### Section 5: derivatives with respect to `τ` -/

/-- The Brinker coefficient `d_n = √(n(n + α)) / (2τ)` for `n ≥ 1` and `d_0 = 0`. -/
noncomputable def brinkerCoeff (n : ℕ) (τ α : ℝ) : ℝ :=
  if n = 0 then 0 else Real.sqrt ((n : ℝ) * ((n : ℝ) + α)) / (2 * τ)

@[simp]
lemma brinkerCoeff_zero (τ α : ℝ) : brinkerCoeff 0 τ α = 0 := by
  simp [brinkerCoeff]

lemma brinkerCoeff_succ (n : ℕ) (τ α : ℝ) :
    brinkerCoeff (n + 1) τ α =
      Real.sqrt (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + α)) / (2 * τ) := by
  simp [brinkerCoeff]

lemma brinkerCoeff_zero_alpha (n : ℕ) (τ : ℝ) :
    brinkerCoeff n τ 0 = (n : ℝ) / (2 * τ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [brinkerCoeff, hn, ↓reduceIte, add_zero, ← sq]
    rw [Real.sqrt_sq (Nat.cast_nonneg n)]

private noncomputable def laguerreFunNorm (n : ℕ) (α : ℝ) : ℝ :=
  Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1))

private lemma laguerreFunNorm_succ {α : ℝ} (hα : -1 < α) (n : ℕ) :
    laguerreFunNorm (n + 1) α =
      laguerreFunNorm n α * Real.sqrt (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + α)) := by
  have hg_pos : 0 < Real.Gamma ((n : ℝ) + α + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h1 : ((n + 1 : ℕ) : ℝ) + α + 1 = ((n : ℝ) + α + 1) + 1 := by push_cast; ring
  have hne : (n : ℝ) + α + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hne' : (n : ℝ) + 1 + α ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  simp only [laguerreFunNorm]
  rw [Nat.factorial_succ, Nat.cast_mul, h1, Real.Gamma_add_one hne,
    ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) hg_pos.le)]
  congr 1
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  rw [hcast]
  field_simp [hg_pos.ne', hne, hne']
  ring

/-- Proposition `\ref{p:Brinker:l}`: derivative of `l_{n,τ}^α(t)` with respect to `τ`:
`∂_τ l_{n,τ}^α(t) = d_{n+1} l_{n+1,τ}^α(t) - d_n l_{n-1,τ}^α(t)`. -/
theorem hasDerivAt_genLaguerreFun_tau {τ α t : ℝ} (hτ : 0 < τ) (hα : -1 < α) (ht : 0 < t)
    (n : ℕ) :
    HasDerivAt (fun s ↦ genLaguerreFun n s α t)
      (brinkerCoeff (n + 1) τ α * genLaguerreFun (n + 1) τ α t -
        if n = 0 then 0 else brinkerCoeff n τ α * genLaguerreFun (n - 1) τ α t) τ := by
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ ((α + 1) / 2))
      (((α + 1) / 2) * τ ^ ((α + 1) / 2 - 1)) τ :=
    Real.hasDerivAt_rpow_const (Or.inl hτ_ne)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * t / 2))
      (Real.exp (-τ * t / 2) * (-t / 2)) τ := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -s * t / 2) (-t / 2) τ := by
      simpa using ((hasDerivAt_id τ).neg.mul_const t).div_const 2
    exact (Real.hasDerivAt_exp (-τ * t / 2)).comp τ hlin
  have hτ_pow_sub : τ ^ ((α + 1) / 2 - 1) = τ ^ ((α + 1) / 2) / τ := by
    have heq : (α + 1) / 2 = ((α + 1) / 2 - 1) + 1 := by ring
    conv_rhs => rw [heq, Real.rpow_add hτ, Real.rpow_one]
    field_simp [hτ_ne]
  cases n with
  | zero =>
    have h1 := ((hrpow.const_mul (laguerreFunNorm 0 α)).mul_const (t ^ (α / 2))).mul hexp
    have hd : HasDerivAt (fun s : ℝ ↦ genLaguerreFun 0 s α t)
        (laguerreFunNorm 0 α * (((α + 1) / 2) * τ ^ ((α + 1) / 2 - 1)) * t ^ (α / 2) *
          Real.exp (-τ * t / 2) +
         laguerreFunNorm 0 α * τ ^ ((α + 1) / 2) * t ^ (α / 2) *
          (Real.exp (-τ * t / 2) * (-t / 2))) τ := by
      convert h1 using 1
      ext s
      simp [genLaguerreFun_def, laguerreFunNorm]
    convert hd using 1
    simp only [↓reduceIte, sub_zero, brinkerCoeff_succ, zero_add, Nat.cast_one, one_mul,
      genLaguerreFun_def, genLaguerrePoly_one, hτ_pow_sub]
    have hnorm1 : Real.sqrt ((1 ! : ℝ) / Real.Gamma ((1 : ℝ) + α + 1)) =
        laguerreFunNorm 0 α * Real.sqrt (1 / (1 + α)) := by
      simpa [laguerreFunNorm] using laguerreFunNorm_succ hα 0
    have hα1 : 0 < 1 + α := by linarith
    have hsq : Real.sqrt (1 + α) * Real.sqrt (1 / (1 + α)) = 1 := by
      rw [← Real.sqrt_mul hα1.le, mul_one_div_cancel hα1.ne', Real.sqrt_one]
    rw [hnorm1]
    calc
      Real.sqrt (1 + α) / (2 * τ) * (laguerreFunNorm 0 α * Real.sqrt (1 / (1 + α)) *
          τ ^ ((α + 1) / 2) * t ^ (α / 2) * Real.exp (-τ * t / 2) * (1 + α - τ * t))
        = (Real.sqrt (1 + α) * Real.sqrt (1 / (1 + α))) * laguerreFunNorm 0 α *
            τ ^ ((α + 1) / 2) * t ^ (α / 2) * Real.exp (-τ * t / 2) * (1 + α - τ * t) /
            (2 * τ) := by ring
      _ = _ := by rw [hsq]; field_simp [hτ_ne]; ring
  | succ m =>
    have hpoly : HasDerivAt (fun s : ℝ ↦ genLaguerrePoly (m + 1) α (s * t))
        (-genLaguerrePoly m (α + 1) (τ * t) * t) τ := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s * t) t τ := by
        simpa using (hasDerivAt_id τ).mul_const t
      exact (hasDerivAt_genLaguerrePoly_succ m α (τ * t)).comp τ hlin
    have h1 :=
      (((hrpow.const_mul (laguerreFunNorm (m + 1) α)).mul_const (t ^ (α / 2))).mul hexp).mul
        hpoly
    have hd : HasDerivAt (fun s ↦ genLaguerreFun (m + 1) s α t)
        ((laguerreFunNorm (m + 1) α * (((α + 1) / 2) * τ ^ ((α + 1) / 2 - 1)) * t ^ (α / 2) *
            Real.exp (-τ * t / 2) +
          laguerreFunNorm (m + 1) α * τ ^ ((α + 1) / 2) * t ^ (α / 2) *
            (Real.exp (-τ * t / 2) * (-t / 2))) * genLaguerrePoly (m + 1) α (τ * t) +
         laguerreFunNorm (m + 1) α * τ ^ ((α + 1) / 2) * t ^ (α / 2) * Real.exp (-τ * t / 2) *
            (-genLaguerrePoly m (α + 1) (τ * t) * t)) τ := by
      convert h1 using 1
      ext s
      simp [genLaguerreFun_def, laguerreFunNorm]
    convert hd using 1
    rw [ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero m)), Nat.add_sub_cancel,
      brinkerCoeff_succ, brinkerCoeff_succ]
    simp only [genLaguerreFun_def, hτ_pow_sub]
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hma1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + α := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hma2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) + α := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hsq2 : Real.sqrt (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) + α)) *
        Real.sqrt (((m + 2 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ) + α)) = ((m + 2 : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (mul_nonneg hm2.le hma2.le)]
      have heq : ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) + α) *
          (((m + 2 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ) + α)) = ((m + 2 : ℕ) : ℝ) ^ 2 := by
        field_simp [hma2.ne']
      rw [heq, Real.sqrt_sq hm2.le]
    have hsq1 : Real.sqrt (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + α)) *
        (Real.sqrt (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + α)))⁻¹ =
        ((m + 1 : ℕ) : ℝ) + α := by
      rw [Real.sqrt_div hm1.le, inv_div, ← Real.sqrt_div hma1.le,
        ← Real.sqrt_mul (mul_nonneg hm1.le hma1.le)]
      have heq : ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + α) *
          ((((m + 1 : ℕ) : ℝ) + α) / ((m + 1 : ℕ) : ℝ)) = (((m + 1 : ℕ) : ℝ) + α) ^ 2 := by
        field_simp [hm1.ne']
      rw [heq, Real.sqrt_sq hma1.le]
    have hnorm2 : Real.sqrt (((m + 1 + 1 : ℕ) ! : ℝ) / Real.Gamma (((m + 1 + 1 : ℕ) : ℝ) + α + 1)) =
        laguerreFunNorm (m + 1) α *
          Real.sqrt (((m + 2 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ) + α)) :=
      laguerreFunNorm_succ hα (m + 1)
    have hnorm0 : Real.sqrt ((m ! : ℝ) / Real.Gamma ((m : ℝ) + α + 1)) = laguerreFunNorm (m + 1) α *
        (Real.sqrt (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + α)))⁻¹ := by
      change laguerreFunNorm m α = _
      rw [laguerreFunNorm_succ hα m,
        mul_inv_cancel_right₀ (Real.sqrt_ne_zero'.mpr (div_pos hm1 hma1))]
    rw [hnorm2, hnorm0]
    have hstep1 : Real.sqrt (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) + α)) / (2 * τ) *
        (laguerreFunNorm (m + 1) α *
          Real.sqrt (((m + 2 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ) + α)) *
          τ ^ ((α + 1) / 2) * t ^ (α / 2) * Real.exp (-τ * t / 2) *
          genLaguerrePoly (m + 2) α (τ * t)) =
        laguerreFunNorm (m + 1) α * τ ^ ((α + 1) / 2) * t ^ (α / 2) * Real.exp (-τ * t / 2) *
          (((m + 2 : ℕ) : ℝ) * genLaguerrePoly (m + 2) α (τ * t)) / (2 * τ) := by
      calc _ = (Real.sqrt (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) + α)) *
              Real.sqrt (((m + 2 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ) + α))) *
            laguerreFunNorm (m + 1) α * τ ^ ((α + 1) / 2) * t ^ (α / 2) * Real.exp (-τ * t / 2) *
            genLaguerrePoly (m + 2) α (τ * t) / (2 * τ) := by ring
        _ = _ := by rw [hsq2]; ring
    have hstep2 : Real.sqrt (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + α)) / (2 * τ) *
        (laguerreFunNorm (m + 1) α *
          (Real.sqrt (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + α)))⁻¹ *
          τ ^ ((α + 1) / 2) * t ^ (α / 2) * Real.exp (-τ * t / 2) *
          genLaguerrePoly m α (τ * t)) =
        laguerreFunNorm (m + 1) α * τ ^ ((α + 1) / 2) * t ^ (α / 2) * Real.exp (-τ * t / 2) *
          ((((m + 1 : ℕ) : ℝ) + α) * genLaguerrePoly m α (τ * t)) / (2 * τ) := by
      calc _ = (Real.sqrt (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + α)) *
              (Real.sqrt (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + α)))⁻¹) *
            laguerreFunNorm (m + 1) α * τ ^ ((α + 1) / 2) * t ^ (α / 2) * Real.exp (-τ * t / 2) *
            genLaguerrePoly m α (τ * t) / (2 * τ) := by ring
        _ = _ := by rw [hsq1]; ring
    rw [hstep1, hstep2]
    have hmul_rel := mul_genLaguerrePoly_add_one m α (τ * t)
    have hthree := genLaguerrePoly_three_term m α (τ * t)
    push_cast at hmul_rel hthree ⊢
    field_simp [hτ_ne]
    have hpoly_id : ((m : ℝ) + 2) * genLaguerrePoly (m + 2) α (τ * t) -
        ((m : ℝ) + 1 + α) * genLaguerrePoly m α (τ * t) =
        (α + 1 - τ * t) * genLaguerrePoly (m + 1) α (τ * t) -
          2 * (τ * t * genLaguerrePoly m (α + 1) (τ * t)) := by
      linear_combination hthree + 2 * hmul_rel
    rw [hpoly_id]
    ring

private lemma integrable_finset_sum_real {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun t ↦ ∑ i ∈ s, f i t) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_exp_mul_abs_genLaguerreFun {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α)
    {c : ℝ} (hc : 0 < c) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t) * |genLaguerreFun n τ α t|) (Set.Ioi (0 : ℝ)) := by
  let pre : ℝ := |Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1))| * |τ ^ ((α + 1) / 2)|
  have hdom : IntegrableOn (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
      (pre * (|(-1 : ℝ) ^ k| * |Ring.choose ((n : ℝ) + α) (n - k)| * |τ ^ k / (k ! : ℝ)|)) *
        (t ^ ((α / 2 + (k : ℝ) + 1) - 1) * Real.exp (-((c + τ / 2) * t)))) (Set.Ioi (0 : ℝ)) := by
    refine integrable_finset_sum_real (Finset.range (n + 1)) fun k _ ↦ ?_
    have ha : 0 < α / 2 + (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha (by linarith)).const_mul _
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-c * t) * |genLaguerreFun n τ α t|)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      (memLp_genLaguerreFun hτ hα n).aestronglyMeasurable.norm
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
  simp only [genLaguerreFun_def, genLaguerrePoly_def, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.rpow_pos_of_pos ht0 _), pre]
  calc _ ≤ Real.exp (-c * t) * (|Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1))| *
          |τ ^ ((α + 1) / 2)| * t ^ (α / 2) * Real.exp (-τ * t / 2) *
          ∑ k ∈ Finset.range (n + 1),
            |(-1 : ℝ) ^ k * Ring.choose ((n : ℝ) + α) (n - k) * ((τ * t) ^ k / (k ! : ℝ))|) := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hrpow : t ^ ((α / 2 + (k : ℝ) + 1) - 1) = t ^ (α / 2) * t ^ k := by
            have heq : (α / 2 + (k : ℝ) + 1) - 1 = α / 2 + (k : ℝ) := by ring
            rw [heq, Real.rpow_add ht0, Real.rpow_natCast]
          have hexp : Real.exp (-c * t) * Real.exp (-τ * t / 2) =
              Real.exp (-((c + τ / 2) * t)) := by rw [← Real.exp_add]; congr 1; ring
          have habs_k : |(-1 : ℝ) ^ k * Ring.choose ((n : ℝ) + α) (n - k) *
              ((τ * t) ^ k / (k ! : ℝ))| =
              (|(-1 : ℝ) ^ k| * |Ring.choose ((n : ℝ) + α) (n - k)| * |τ ^ k / (k ! : ℝ)|) *
                t ^ k := by
            have hrew : (-1 : ℝ) ^ k * Ring.choose ((n : ℝ) + α) (n - k) *
                ((τ * t) ^ k / (k ! : ℝ)) =
                ((-1 : ℝ) ^ k * Ring.choose ((n : ℝ) + α) (n - k) * (τ ^ k / (k ! : ℝ))) *
                  t ^ k := by rw [mul_pow]; ring
            rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht0.le k)]
          rw [hrpow, ← hexp, habs_k]; ring

private lemma integrableOn_scalarLaguerre_integrand {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α)
    (n : ℕ) {lam : ℂ} (hlam : lam.re < 0) :
    IntegrableOn (fun t : ℝ ↦ expKernel lam t * ((genLaguerreFun n τ α t : ℝ) : ℂ))
      (Set.Ioi (0 : ℝ)) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ expKernel lam t * ((genLaguerreFun n τ α t : ℝ) : ℂ))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hfun : expKernel lam = fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)) :=
      funext (expKernel_def lam)
    refine Continuous.aestronglyMeasurable ?_ |>.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (memLp_genLaguerreFun hτ hα n).aestronglyMeasurable)
    rw [hfun]
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  refine (integrableOn_exp_mul_abs_genLaguerreFun hτ hα (c := -lam.re) (by linarith) n).mono'
    hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [norm_mul, expKernel_def, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_neg, mul_comm lam.re t]
  exact le_rfl

private noncomputable def laguerreTauBoundTerm (τ α : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  laguerreFunNorm m α * ((2 * τ) ^ ((α + 1) / 2) + (τ / 2) ^ ((α + 1) / 2)) *
    t ^ (α / 2) * Real.exp (-(τ / 2) * t / 2) *
    ∑ k ∈ Finset.range (m + 1), |Ring.choose ((m : ℝ) + α) (m - k)| * ((2 * τ * t) ^ k / (k ! : ℝ))

private lemma integrableOn_laguerreTauBoundTerm {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α)
    {lam : ℂ} (hlam : lam.re < 0) (m : ℕ) (A : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (lam.re * t) * (A * laguerreTauBoundTerm τ α m t))
      (Set.Ioi (0 : ℝ)) := by
  have hsum : IntegrableOn (fun t : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
      (A * laguerreFunNorm m α * ((2 * τ) ^ ((α + 1) / 2) + (τ / 2) ^ ((α + 1) / 2)) *
        |Ring.choose ((m : ℝ) + α) (m - k)| * ((2 * τ) ^ k / (k ! : ℝ))) *
        (t ^ ((α / 2 + (k : ℝ) + 1) - 1) * Real.exp (-((-lam.re + τ / 4) * t))))
      (Set.Ioi (0 : ℝ)) := by
    refine integrable_finset_sum_real (Finset.range (m + 1)) fun k _ ↦ ?_
    have ha : 0 < α / 2 + (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha (by linarith)).const_mul _
  refine hsum.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  simp only [laguerreTauBoundTerm]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrpow : t ^ ((α / 2 + (k : ℝ) + 1) - 1) = t ^ (α / 2) * t ^ k := by
    have heq : (α / 2 + (k : ℝ) + 1) - 1 = α / 2 + (k : ℝ) := by ring
    rw [heq, Real.rpow_add ht0, Real.rpow_natCast]
  have hexp : Real.exp (lam.re * t) * Real.exp (-(τ / 2) * t / 2) =
      Real.exp (-((-lam.re + τ / 4) * t)) := by rw [← Real.exp_add]; congr 1; ring
  rw [hrpow, ← hexp, mul_pow]
  ring

private lemma abs_genLaguerreFun_le_of_mem_Icc {τ s α t : ℝ} (hτ : 0 < τ)
    (hs : s ∈ Set.Icc (τ / 2) (2 * τ)) (ht : 0 < t) (n : ℕ) :
    |genLaguerreFun n s α t| ≤ laguerreTauBoundTerm τ α n t := by
  have hs0 : 0 < s := lt_of_lt_of_le (by linarith) hs.1
  have hrpow_le : s ^ ((α + 1) / 2) ≤ (2 * τ) ^ ((α + 1) / 2) + (τ / 2) ^ ((α + 1) / 2) := by
    by_cases hpow : 0 ≤ (α + 1) / 2
    · exact (Real.rpow_le_rpow hs0.le hs.2 hpow).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _))
    · exact (Real.rpow_le_rpow_of_nonpos (by linarith) hs.1 (not_le.mp hpow).le).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg (by linarith) _))
  have hexp_le : Real.exp (-s * t / 2) ≤ Real.exp (-(τ / 2) * t / 2) :=
    Real.exp_le_exp.mpr (by nlinarith [hs.1])
  have hpoly_le : |genLaguerrePoly n α (s * t)| ≤
      ∑ k ∈ Finset.range (n + 1),
        |Ring.choose ((n : ℝ) + α) (n - k)| * ((2 * τ * t) ^ k / (k ! : ℝ)) := by
    rw [genLaguerrePoly_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hfac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_div, abs_pow, abs_of_pos (mul_pos hs0 ht), abs_of_pos hfac_pos]
    gcongr; exact hs.2
  rw [genLaguerreFun_def, ← laguerreFunNorm, laguerreTauBoundTerm]
  have hnorm_nn : 0 ≤ laguerreFunNorm n α := Real.sqrt_nonneg _
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hnorm_nn,
    abs_of_pos (Real.rpow_pos_of_pos hs0 _), abs_of_pos (Real.rpow_pos_of_pos ht _),
    abs_of_pos (Real.exp_pos _)]
  have hleft : laguerreFunNorm n α * s ^ ((α + 1) / 2) * t ^ (α / 2) ≤
      laguerreFunNorm n α * ((2 * τ) ^ ((α + 1) / 2) + (τ / 2) ^ ((α + 1) / 2)) *
        t ^ (α / 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hnorm_nn)
      (Real.rpow_nonneg ht.le _)
  have hright := mul_le_mul hexp_le hpoly_le (abs_nonneg _) (Real.exp_pos _).le
  simpa only [mul_assoc] using
    mul_le_mul hleft hright (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (by positivity)

/-- Corollary `\ref{c:Brinker:s}`: derivative of the scalar Laguerre coefficient
`s_{n,τ,α,λ}` with respect to `τ`:
`∂_τ s_{n,τ,α,λ} = d_{n+1} s_{n+1,τ,α,λ} - d_n s_{n-1,τ,α,λ}`. -/
theorem hasDerivAt_scalarLaguerreCoeff_tau {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α)
    {lam : ℂ} (hlam : lam.re < 0) (n : ℕ) :
    HasDerivAt (fun s ↦ scalarLaguerreCoeff n s α lam)
      ((brinkerCoeff (n + 1) τ α : ℂ) * scalarLaguerreCoeff (n + 1) τ α lam -
        if n = 0 then 0 else (brinkerCoeff n τ α : ℂ) * scalarLaguerreCoeff (n - 1) τ α lam)
      τ := by
  let F : ℝ → ℝ → ℂ := fun s t ↦ expKernel lam t * ((genLaguerreFun n s α t : ℝ) : ℂ)
  let F' : ℝ → ℝ → ℂ := fun s t ↦ expKernel lam t *
    (((brinkerCoeff (n + 1) s α * genLaguerreFun (n + 1) s α t -
      if n = 0 then 0 else brinkerCoeff n s α * genLaguerreFun (n - 1) s α t : ℝ) : ℂ))
  let bound : ℝ → ℝ := fun t ↦ Real.exp (lam.re * t) *
    (Real.sqrt (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + α)) / τ *
        laguerreTauBoundTerm τ α (n + 1) t +
      if n = 0 then 0 else Real.sqrt ((n : ℝ) * ((n : ℝ) + α)) / τ *
        laguerreTauBoundTerm τ α (n - 1) t)
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  have hIoo_mem : Set.Ioo (τ / 2) (2 * τ) ∈ 𝓝 τ :=
    IsOpen.mem_nhds isOpen_Ioo ⟨by linarith, by linarith⟩
  have hF_meas : ∀ᶠ s in 𝓝 τ, AEStronglyMeasurable (F s) μ := by
    filter_upwards [hIoo_mem] with s hs
    have hs0 : 0 < s := by linarith [hs.1]
    exact (integrableOn_scalarLaguerre_integrand hs0 hα n hlam).aestronglyMeasurable
  have hF_int : Integrable (F τ) μ := integrableOn_scalarLaguerre_integrand hτ hα n hlam
  have hF'_meas : AEStronglyMeasurable (F' τ) μ := by
    have h1 := ((integrableOn_scalarLaguerre_integrand hτ hα (n + 1) hlam).const_mul
      (brinkerCoeff (n + 1) τ α : ℂ)).aestronglyMeasurable
    by_cases hn : n = 0
    · refine h1.congr (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [F', hn, ↓reduceIte, sub_zero, Complex.ofReal_mul]; ring
    · have h2 := ((integrableOn_scalarLaguerre_integrand hτ hα (n - 1) hlam).const_mul
        (brinkerCoeff n τ α : ℂ)).aestronglyMeasurable
      refine (h1.sub h2).congr (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [F', hn, ↓reduceIte, Pi.sub_apply, Complex.ofReal_sub, Complex.ofReal_mul]; ring
  have h_bound : ∀ᵐ t ∂μ, ∀ s ∈ Set.Ioo (τ / 2) (2 * τ), ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht0 : 0 < t := ht
    have hs0 : 0 < s := by linarith [hs.1]
    have hsIcc : s ∈ Set.Icc (τ / 2) (2 * τ) := ⟨hs.1.le, hs.2.le⟩
    have hnorm_exp : ‖expKernel lam t‖ = Real.exp (lam.re * t) := by
      rw [expKernel_def, Complex.norm_exp]; simp [mul_comm]
    have hd1 : |brinkerCoeff (n + 1) s α| ≤
        Real.sqrt (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + α)) / τ := by
      rw [brinkerCoeff_succ, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_pos (by linarith)]
      gcongr; linarith [hs.1]
    have hterm1 : |brinkerCoeff (n + 1) s α * genLaguerreFun (n + 1) s α t| ≤
        Real.sqrt (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + α)) / τ *
          laguerreTauBoundTerm τ α (n + 1) t := by
      rw [abs_mul]
      exact mul_le_mul hd1 (abs_genLaguerreFun_le_of_mem_Icc hτ hsIcc ht0 (n + 1))
        (abs_nonneg _) (by positivity)
    simp only [F', norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_exp, bound]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    by_cases hn : n = 0
    · subst hn; simp only [↓reduceIte, sub_zero, add_zero]; exact hterm1
    · simp only [hn, ↓reduceIte]
      have hd0 : |brinkerCoeff n s α| ≤ Real.sqrt ((n : ℝ) * ((n : ℝ) + α)) / τ := by
        rw [brinkerCoeff, ite_eq_right (fun h ↦ absurd h hn), abs_div,
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by linarith)]
        gcongr; linarith [hs.1]
      have hterm2 : |brinkerCoeff n s α * genLaguerreFun (n - 1) s α t| ≤
          Real.sqrt ((n : ℝ) * ((n : ℝ) + α)) / τ * laguerreTauBoundTerm τ α (n - 1) t := by
        rw [abs_mul]
        exact mul_le_mul hd0 (abs_genLaguerreFun_le_of_mem_Icc hτ hsIcc ht0 (n - 1))
          (abs_nonneg _) (by positivity)
      exact (abs_sub _ _).trans (add_le_add hterm1 hterm2)
  have hbound_int : Integrable bound μ := by
    simp only [bound, mul_add]
    refine (integrableOn_laguerreTauBoundTerm hτ hα hlam (n + 1) _).add ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      exact integrableOn_laguerreTauBoundTerm hτ hα hlam (n - 1) _
  have h_diff : ∀ᵐ t ∂μ, ∀ s ∈ Set.Ioo (τ / 2) (2 * τ), HasDerivAt (F · t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    exact ((hasDerivAt_genLaguerreFun_tau (by linarith [hs.1]) hα ht n).ofReal_comp).const_mul
      (expKernel lam t)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hIoo_mem hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff).2
  have heq_fn : (fun s : ℝ ↦ scalarLaguerreCoeff n s α lam) = fun s : ℝ ↦ ∫ t : ℝ, F s t ∂μ := by
    ext s; exact scalarLaguerreCoeff_def n s α lam
  rw [heq_fn]
  refine hres.congr_deriv ?_
  have hint1 : Integrable (fun t : ℝ ↦
      expKernel lam t * ((brinkerCoeff (n + 1) τ α : ℂ) * (genLaguerreFun (n + 1) τ α t : ℂ)))
      μ :=
    ((integrableOn_scalarLaguerre_integrand hτ hα (n + 1) hlam).const_mul
      (brinkerCoeff (n + 1) τ α : ℂ)).congr (Filter.Eventually.of_forall fun t ↦ by ring)
  by_cases hn : n = 0
  · subst hn
    have hF'_eq : (fun t : ℝ ↦ F' τ t) = fun t : ℝ ↦
        expKernel lam t * ((brinkerCoeff 1 τ α : ℂ) * (genLaguerreFun 1 τ α t : ℂ)) := by
      ext t; simp [F']
    rw [hF'_eq]
    simp only [zero_add, ↓reduceIte, sub_zero, scalarLaguerreCoeff_def, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by ring)
  · have hF'_eq : (fun t : ℝ ↦ F' τ t) = fun t : ℝ ↦
        expKernel lam t * ((brinkerCoeff (n + 1) τ α : ℂ) * (genLaguerreFun (n + 1) τ α t : ℂ)) -
        expKernel lam t * ((brinkerCoeff n τ α : ℂ) * (genLaguerreFun (n - 1) τ α t : ℂ)) := by
      ext t; simp [F', hn, mul_sub]
    have hint2 : Integrable (fun t : ℝ ↦
        expKernel lam t * ((brinkerCoeff n τ α : ℂ) * (genLaguerreFun (n - 1) τ α t : ℂ)))
        μ :=
      ((integrableOn_scalarLaguerre_integrand hτ hα (n - 1) hlam).const_mul
        (brinkerCoeff n τ α : ℂ)).congr (Filter.Eventually.of_forall fun t ↦ by ring)
    rw [hF'_eq, integral_sub hint1 hint2]
    simp only [hn, ↓reduceIte]
    simp_rw [scalarLaguerreCoeff_def, ← integral_const_mul]
    congr 1 <;> exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by ring)

/-- Corollary `\ref{c:Brinker:xi}` (symmetric form): derivative of `ζ(N, τ, α, λ)` w.r.t. `τ`:
`∂_τ ζ = -d_{N+1} * Re(s_{N+1,τ,α,λ} * s_{N,τ,α,star λ} + s_{N+1,τ,α,star λ} * s_{N,τ,α,λ})`. -/
theorem hasDerivAt_scalarApproxErrorSq_tau_symm {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α)
    (N : ℕ) {lam : ℂ} (hlam : lam.re < 0) :
    HasDerivAt (fun s ↦ scalarApproxErrorSq N s α lam)
      (-brinkerCoeff (N + 1) τ α *
        (scalarLaguerreCoeff (N + 1) τ α lam * scalarLaguerreCoeff N τ α (star lam) +
         scalarLaguerreCoeff (N + 1) τ α (star lam) * scalarLaguerreCoeff N τ α lam).re) τ := by
  have hlam_star : (star lam).re < 0 := by simpa using hlam
  let a : ℕ → ℂ := fun m ↦ (brinkerCoeff (m + 1) τ α : ℂ) *
    (scalarLaguerreCoeff (m + 1) τ α lam * scalarLaguerreCoeff m τ α (star lam) +
     scalarLaguerreCoeff (m + 1) τ α (star lam) * scalarLaguerreCoeff m τ α lam)
  have hterm : ∀ n ∈ Finset.range (N + 1),
      HasDerivAt (fun s ↦ ‖scalarLaguerreCoeff n s α lam‖ ^ 2)
        ((a n - if n = 0 then 0 else a (n - 1)).re) τ := by
    intro n _
    have hd1 := hasDerivAt_scalarLaguerreCoeff_tau hτ hα hlam n
    have hd2 := hasDerivAt_scalarLaguerreCoeff_tau hτ hα hlam_star n
    have hprod := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hd1.mul hd2)
    have heq : (fun s ↦ (scalarLaguerreCoeff n s α lam *
        scalarLaguerreCoeff n s α (star lam)).re) =ᶠ[𝓝 τ]
        (fun s ↦ ‖scalarLaguerreCoeff n s α lam‖ ^ 2) := by
      filter_upwards with s
      rw [← star_scalarLaguerreCoeff n s α lam, Complex.star_def, Complex.mul_conj']
      norm_cast
    refine (hprod.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    simp only [Complex.reCLM_apply]
    cases n with
    | zero =>
      simp only [↓reduceIte, sub_zero, a]
      congr 1; ring
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, a]
      congr 1; ring
  have hdiff := (hasDerivAt_const τ (1 / (-2 * lam.re))).sub (HasDerivAt.sum hterm)
  have heq_err : (fun s ↦ scalarApproxErrorSq N s α lam) =ᶠ[𝓝 τ]
      (fun x ↦ 1 / (-2 * lam.re) -
        ∑ n ∈ Finset.range (N + 1), ‖scalarLaguerreCoeff n x α lam‖ ^ 2) := by
    filter_upwards [(isOpen_Ioi.mem_nhds hτ)] with s (hs : 0 < s)
    exact scalarApproxErrorSq_eq_sub_sum hs hα N hlam
  have heq_sub : ((fun x : ℝ ↦ 1 / (-2 * lam.re)) -
      ∑ n ∈ Finset.range (N + 1), fun s ↦ ‖scalarLaguerreCoeff n s α lam‖ ^ 2) =
      (fun x : ℝ ↦ 1 / (-2 * lam.re) -
        ∑ n ∈ Finset.range (N + 1), ‖scalarLaguerreCoeff n x α lam‖ ^ 2) := by
    ext x; simp [Finset.sum_apply]
  have hderiv_fin :
      (0 - ∑ n ∈ Finset.range (N + 1), (a n - if n = 0 then 0 else a (n - 1)).re) =
        -brinkerCoeff (N + 1) τ α *
          (scalarLaguerreCoeff (N + 1) τ α lam * scalarLaguerreCoeff N τ α (star lam) +
           scalarLaguerreCoeff (N + 1) τ α (star lam) * scalarLaguerreCoeff N τ α lam).re := by
    let b : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (a (n - 1)).re
    have htele : ∑ n ∈ Finset.range (N + 1), (a n - if n = 0 then 0 else a (n - 1)).re =
        ∑ n ∈ Finset.range (N + 1), (b (n + 1) - b n) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      cases n <;> simp [b]
    rw [htele, Finset.sum_range_sub b (N + 1)]
    have hb0 : b 0 = 0 := by simp [b]
    have hbN : b (N + 1) = (a N).re := by simp [b]
    rw [hb0, hbN, sub_zero, zero_sub]
    simp [a]
  rw [heq_sub] at hdiff
  exact (hdiff.congr_of_eventuallyEq heq_err).congr_deriv hderiv_fin

/-- Corollary `\ref{c:Brinker:xi}`: derivative of `ζ(N, τ, α, λ)` with respect to `τ`:
`∂_τ ζ(N, τ, α, λ) = -2 * d_{N+1} * Re(s_{N+1,τ,α,λ} * s_{N,τ,α,star λ})`. -/
theorem hasDerivAt_scalarApproxErrorSq_tau {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α)
    (N : ℕ) {lam : ℂ} (hlam : lam.re < 0) :
    HasDerivAt (fun s ↦ scalarApproxErrorSq N s α lam)
      (-2 * brinkerCoeff (N + 1) τ α *
        (scalarLaguerreCoeff (N + 1) τ α lam * scalarLaguerreCoeff N τ α (star lam)).re) τ := by
  refine (hasDerivAt_scalarApproxErrorSq_tau_symm hτ hα N hlam).congr_deriv ?_
  have hconj : scalarLaguerreCoeff (N + 1) τ α (star lam) * scalarLaguerreCoeff N τ α lam =
      star (scalarLaguerreCoeff (N + 1) τ α lam * scalarLaguerreCoeff N τ α (star lam)) := by
    rw [star_mul, mul_comm, star_scalarLaguerreCoeff, star_scalarLaguerreCoeff, star_star]
  rw [hconj, Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

/-! ### Section 6 Corollary 4: explicit error formula for `α = 0` -/

private lemma norm_ratio_sq_lt_one {τ : ℝ} (hτ : 0 < τ) {lam : ℂ} (hlam : lam.re < 0) :
    ‖(2 * lam + (τ : ℂ)) / (2 * lam - (τ : ℂ))‖ ^ 2 < 1 := by
  have h2lam_ne : 2 * lam - (τ : ℂ) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hdiff : ‖2 * lam - (τ : ℂ)‖ ^ 2 - ‖2 * lam + (τ : ℂ)‖ ^ 2 = -8 * lam.re * τ := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [sub_re, add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, ofReal_re,
      sub_im, add_im, mul_im, add_zero, ofReal_im]
    ring
  have hpos_den : 0 < ‖2 * lam - (τ : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h2lam_ne)
  have hlt : ‖2 * lam + (τ : ℂ)‖ ^ 2 < ‖2 * lam - (τ : ℂ)‖ ^ 2 := by
    have hpos_diff : 0 < -8 * lam.re * τ := by nlinarith
    linarith
  rw [norm_div, div_pow, div_lt_one hpos_den]
  exact hlt

/-- Corollary `\ref{c:zeta}` (geometric-series form): for `0 < τ` and `Re(λ) < 0`,
`ζ(N, τ, 0, λ) = (4τ / ‖2λ - τ‖^2) * (‖(2λ + τ)/(2λ - τ)‖^{2N+2} / (1 - ‖(2λ + τ)/(2λ - τ)‖^2))`. -/
theorem scalarApproxErrorSq_zero_alpha_geom {τ : ℝ} (hτ : 0 < τ) (N : ℕ) {lam : ℂ}
    (hlam : lam.re < 0) :
    scalarApproxErrorSq N τ 0 lam =
      (4 * τ / ‖2 * lam - (τ : ℂ)‖ ^ 2) *
        (‖(2 * lam + (τ : ℂ)) / (2 * lam - (τ : ℂ))‖ ^ (2 * N + 2) /
          (1 - ‖(2 * lam + (τ : ℂ)) / (2 * lam - (τ : ℂ))‖ ^ 2)) := by
  let q : ℂ := (2 * lam + (τ : ℂ)) / (2 * lam - (τ : ℂ))
  have hq_lt : ‖q‖ ^ 2 < 1 := norm_ratio_sq_lt_one hτ hlam
  have h2lam_ne : 2 * lam - (τ : ℂ) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hterm : ∀ n : ℕ, ‖scalarLaguerreCoeff (n + (N + 1)) τ 0 lam‖ ^ 2 =
      ((4 * τ / ‖2 * lam - (τ : ℂ)‖ ^ 2) * ‖q‖ ^ (2 * N + 2)) * (‖q‖ ^ 2) ^ n := by
    intro n
    rw [scalarLaguerreCoeff_zero_alpha hτ (n + (N + 1)) hlam]
    have hrew : -(2 * ((Real.sqrt τ : ℝ) : ℂ) * (2 * lam + (τ : ℂ)) ^ (n + (N + 1)) /
        (2 * lam - (τ : ℂ)) ^ (n + (N + 1) + 1)) =
        -(2 * ((Real.sqrt τ : ℝ) : ℂ) / (2 * lam - (τ : ℂ))) * q ^ (n + (N + 1)) := by
      simp only [q, div_pow, pow_succ]; field_simp [h2lam_ne]
    rw [hrew, norm_mul, norm_neg, norm_div, norm_mul, norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg τ), norm_pow, mul_pow, div_pow, mul_pow,
      Real.sq_sqrt hτ.le, ← pow_mul, ← pow_mul]
    have hexp : (n + (N + 1)) * 2 = 2 * N + 2 + 2 * n := by ring
    rw [hexp, pow_add, pow_mul]; ring
  rw [scalarApproxErrorSq_eq_tsum hτ (by norm_num : (-1 : ℝ) < 0) N hlam]
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg _) hq_lt, ← div_eq_mul_inv]; ring

/-- Corollary `\ref{c:zeta}`: for `0 < τ` and `Re(λ) < 0`,
`ζ(N, τ, 0, λ) = (4τ / (‖2λ - τ‖^2 - ‖2λ + τ‖^2)) * ‖(2λ + τ)/(2λ - τ)‖^{2N+2}`. -/
theorem scalarApproxErrorSq_zero_alpha {τ : ℝ} (hτ : 0 < τ) (N : ℕ) {lam : ℂ}
    (hlam : lam.re < 0) :
    scalarApproxErrorSq N τ 0 lam =
      (4 * τ / (‖2 * lam - (τ : ℂ)‖ ^ 2 - ‖2 * lam + (τ : ℂ)‖ ^ 2)) *
        ‖(2 * lam + (τ : ℂ)) / (2 * lam - (τ : ℂ))‖ ^ (2 * N + 2) := by
  rw [scalarApproxErrorSq_zero_alpha_geom hτ N hlam]
  have h2lam_ne : ‖2 * lam - (τ : ℂ)‖ ≠ 0 := by
    intro h; rw [norm_eq_zero] at h
    have hre := congrArg Complex.re h; simp at hre; linarith
  have hden_ne : ‖2 * lam - (τ : ℂ)‖ ^ 2 ≠ 0 := pow_ne_zero 2 h2lam_ne
  have hdiff_ne : ‖2 * lam - (τ : ℂ)‖ ^ 2 - ‖2 * lam + (τ : ℂ)‖ ^ 2 ≠ 0 := by
    have hlt := norm_ratio_sq_lt_one hτ hlam
    rw [norm_div, div_pow, div_lt_one (lt_of_le_of_ne (sq_nonneg _) hden_ne.symm)] at hlt
    linarith
  have hsub : 1 - ‖(2 * lam + (τ : ℂ)) / (2 * lam - (τ : ℂ))‖ ^ 2 =
      (‖2 * lam - (τ : ℂ)‖ ^ 2 - ‖2 * lam + (τ : ℂ)‖ ^ 2) / ‖2 * lam - (τ : ℂ)‖ ^ 2 := by
    rw [norm_div, div_pow, one_sub_div hden_ne]
  rw [hsub]; field_simp [h2lam_ne, hdiff_ne]

/-! ### Section 7: objective functions and `τ`-derivative -/

/-- The sum-of-squares spectral objective function
`φ(N, τ, α) = ∑_{k} ζ(N, τ, α, λ_k)`. -/
noncomputable def spectralErrorSum {ι : Type*} [Fintype ι] (N : ℕ) (τ α : ℝ)
    (lam : ι → ℂ) : ℝ :=
  ∑ k : ι, scalarApproxErrorSq N τ α (lam k)

/-- Definitional unfolding of `spectralErrorSum`. -/
lemma spectralErrorSum_def {ι : Type*} [Fintype ι] (N : ℕ) (τ α : ℝ) (lam : ι → ℂ) :
    spectralErrorSum N τ α lam = ∑ k : ι, scalarApproxErrorSq N τ α (lam k) := by
  unfold spectralErrorSum; rfl

/-- The minimax spectral objective function
`ψ(N, τ, α) = max_{k} ζ(N, τ, α, λ_k)`. -/
noncomputable def spectralErrorMax {ι : Type*} [Fintype ι] [Nonempty ι] (N : ℕ) (τ α : ℝ)
    (lam : ι → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : ι ↦ scalarApproxErrorSq N τ α (lam k)

/-- Definitional unfolding of `spectralErrorMax`. -/
lemma spectralErrorMax_def {ι : Type*} [Fintype ι] [Nonempty ι] (N : ℕ) (τ α : ℝ)
    (lam : ι → ℂ) :
    spectralErrorMax N τ α lam =
      Finset.univ.sup' Finset.univ_nonempty fun k : ι ↦ scalarApproxErrorSq N τ α (lam k) := by
  unfold spectralErrorMax; rfl

/-- Derivative of `τ ↦ φ(N, τ, α)` for general `α > -1`. -/
theorem hasDerivAt_spectralErrorSum_tau {ι : Type*} [Fintype ι] (N : ℕ) {τ α : ℝ}
    (hτ : 0 < τ) (hα : -1 < α) {lam : ι → ℂ} (hlam : ∀ k : ι, (lam k).re < 0) :
    HasDerivAt (fun s ↦ spectralErrorSum N s α lam)
      (-2 * brinkerCoeff (N + 1) τ α * ∑ k : ι,
        (scalarLaguerreCoeff (N + 1) τ α (lam k) *
          scalarLaguerreCoeff N τ α (star (lam k))).re) τ := by
  have hterm : ∀ k ∈ Finset.univ,
      HasDerivAt (fun s ↦ scalarApproxErrorSq N s α (lam k))
        (-2 * brinkerCoeff (N + 1) τ α *
          (scalarLaguerreCoeff (N + 1) τ α (lam k) *
            scalarLaguerreCoeff N τ α (star (lam k))).re) τ :=
    fun k _ ↦ hasDerivAt_scalarApproxErrorSq_tau hτ hα N (hlam k)
  have hsum := HasDerivAt.sum hterm
  have hfn : (∑ i : ι, fun s ↦ scalarApproxErrorSq N s α (lam i)) =
      (fun s ↦ spectralErrorSum N s α lam) := by
    ext s; simp [spectralErrorSum_def]
  rw [hfn, ← Finset.mul_sum] at hsum
  exact hsum

/-- Explicit formula (`LO.tex` lines 666–670) for `∂_τ φ(N, τ, 0)` using Corollary
`\ref{c:Brinker:xi}` and `s_{n,τ,0,λ}`. -/
theorem hasDerivAt_spectralErrorSum_zero_alpha_tau {ι : Type*} [Fintype ι] (N : ℕ) {τ : ℝ}
    (hτ : 0 < τ) {lam : ι → ℂ} (hlam : ∀ k : ι, (lam k).re < 0) :
    HasDerivAt (fun s ↦ spectralErrorSum N s 0 lam)
      (-2 * brinkerCoeff (N + 1) τ 0 * ∑ k : ι,
        ((2 * ((Real.sqrt τ : ℝ) : ℂ) * (2 * lam k + (τ : ℂ)) ^ (N + 1) /
            (2 * lam k - (τ : ℂ)) ^ (N + 2)) *
         (2 * ((Real.sqrt τ : ℝ) : ℂ) * (2 * star (lam k) + (τ : ℂ)) ^ N /
            (2 * star (lam k) - (τ : ℂ)) ^ (N + 1))).re) τ := by
  refine (hasDerivAt_spectralErrorSum_tau N hτ (by norm_num : (-1 : ℝ) < 0) hlam).congr_deriv ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hstar : (star (lam k)).re < 0 := by simpa using hlam k
  rw [scalarLaguerreCoeff_zero_alpha hτ (N + 1) (hlam k),
    scalarLaguerreCoeff_zero_alpha hτ N hstar]
  congr 1; ring

end Papers.arxiv_2312_07291
