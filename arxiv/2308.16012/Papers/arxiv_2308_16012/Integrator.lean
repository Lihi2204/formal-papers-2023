module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Munthe-Kaas, "Geometric integration on
   symmetric spaces", arXiv:2308.16012 (v1), https://arxiv.org/abs/2308.16012. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.NumberTheory.Bernoulli
public import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2308_16012.SymmetricSpace

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Canonical Symmetric Space Integrators (CSSI) and $\mathrm{dExp} / \mathrm{dExp}^{-1}$ Expansions

This module formalizes Sections 2.1 and 2.2 of Hans Munthe-Kaas, *Geometric integration on
symmetric spaces* (`arXiv:2308.16012v1`):

1. **Operator series $\mathrm{dExp}_V$ and $\mathrm{dExp}_V^{-1}$ (Propositions 2.1–2.2)**:
   - $\mathrm{dExp}_V = \left.\frac{\sinh(\sqrt{x})}{\sqrt{x}}\right|_{x = \mathrm{ad}^2_V}
     = \sum_{n=0}^\infty \frac{x^n}{(2n+1)!}$ (`dExpOp`), satisfying
     $B \cdot \mathrm{dExpOp}(B^2) = \sinh(B) = \frac{1}{2}(\exp(B) - \exp(-B))$.
   - $\mathrm{dExp}_V^{-1} = \frac{\sqrt{x}}{\sinh(\sqrt{x})}
     = 1 - \sum_{n=1}^\infty (2^{2n} - 2) \frac{B_{2n}}{(2n)!} x^n$ (`dExpInvSeriesCoeff`,
     `dExpInvTrunc3`), with explicit leading coefficients $1 - \frac{x}{6} + \frac{7x^2}{360}
     - \frac{31x^3}{15120}$ and the exact formal Cauchy product inverse identity against
     $\mathrm{dExp}_V$ via Bernoulli generating functions (`dExp_cauchy_dExpInv`).
2. **Differential of $\mathrm{Exp}$ and the `dexpinv` equations (Propositions 2.1, 2.2, 2.4)**:
   - Proposition 2.1 (`IsDExpFormula`): $\left.\frac{d}{dt}\right|_{t=0} \mathrm{Exp}(V + tW) =
     \Gamma_V \mathrm{dExp}_V W$.
   - Proposition 2.2 (`dexpinv_ode_on_lts`): for $y(t) = \mathrm{Exp}(\theta(t))$ solving
     $y'(t) = F(y(t))$ with $F(\mathrm{Exp}(\theta)) = \Gamma_\theta f(\mathrm{Exp}(\theta))$,
     $\theta'(t) = \mathrm{dExp}_\theta^{-1} f(\mathrm{Exp}(\theta(t)))$ with $\theta(0) = 0$.
   - Proposition 2.4 (`quadRep_pullback_ode`): for $y(t) = Q_s(\mathrm{Exp}(\theta(t)))$ with
     $Q_s o = y_0$,
     $\theta'(t) = \mathrm{dExp}_\theta^{-1} \Gamma_\theta^{-1} TQ_s^{-1} F(y(t))$.
3. **Canonical integration algorithms (Algorithms 1, 2, and 3 — CSSI)**:
   - Algorithm 1 (`alg:stepfromo`): stage equations and step from $y_0 = o$ (`IsAlg1StageSolution`,
     `alg1Step`, `alg1ExplicitStages`).
   - Algorithm 2 (`alg:symstep`): pullback step from $y_0 \ne o$ via
     $\tau_{y_0} \in \mathrm{Aut}(\mathcal{M})$ (`alg2Step`, reducing to Algorithm 1 when
     $\tau_{y_0} = \mathrm{id}$).
   - Algorithm 3 (`alg:symmetric_integration`): multi-step CSSI (`IsCSSIStep`).
-/

@[expose] public section

namespace Papers.arxiv_2308_16012

/-! ### 1. Operator Series $\mathrm{dExp}$ and $\mathrm{dExp}^{-1}$ with Bernoulli Numbers -/

section DExpSeries

/-- Series coefficient $\frac{1}{(2n+1)!}$ of $\mathrm{dExp}_V = \sum_{n=0}^\infty
\frac{(\mathrm{ad}^2_V)^n}{(2n+1)!}$ (Eq. `eq:1`, Proposition 2.1). -/
noncomputable def dExpSeriesCoeff (n : ℕ) : ℝ :=
  1 / ((2 * n + 1).factorial : ℝ)

theorem dExpSeriesCoeff_def (n : ℕ) :
    dExpSeriesCoeff n = 1 / ((2 * n + 1).factorial : ℝ) := rfl

@[simp] theorem dExpSeriesCoeff_zero : dExpSeriesCoeff 0 = 1 := by
  simp [dExpSeriesCoeff]

@[simp] theorem dExpSeriesCoeff_one : dExpSeriesCoeff 1 = 1 / 6 := by
  norm_num [dExpSeriesCoeff, Nat.factorial]

@[simp] theorem dExpSeriesCoeff_two : dExpSeriesCoeff 2 = 1 / 120 := by
  norm_num [dExpSeriesCoeff, Nat.factorial]

theorem dExpSeriesCoeff_pos (n : ℕ) : 0 < dExpSeriesCoeff n := by
  rw [dExpSeriesCoeff_def]
  positivity

/-- Series coefficient of $\mathrm{dExp}_V^{-1} = \frac{\sqrt{x}}{\sinh(\sqrt{x})}
= 1 - \sum_{n=1}^\infty (2^{2n} - 2) \frac{B_{2n}}{(2n)!} x^n$ (Proposition 2.2). -/
noncomputable def dExpInvSeriesCoeff (n : ℕ) : ℝ :=
  if n = 0 then 1
  else -((2 : ℝ) ^ (2 * n) - 2) * (bernoulli (2 * n) : ℝ) / ((2 * n).factorial : ℝ)

theorem dExpInvSeriesCoeff_def (n : ℕ) :
    dExpInvSeriesCoeff n =
      if n = 0 then 1
      else -((2 : ℝ) ^ (2 * n) - 2) * (bernoulli (2 * n) : ℝ) / ((2 * n).factorial : ℝ) := rfl

@[simp] theorem dExpInvSeriesCoeff_zero : dExpInvSeriesCoeff 0 = 1 := rfl

/-- Exact fourth Bernoulli number $B_4 = -1/30$. -/
theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  have h5 := sum_bernoulli 5
  simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add] at h5
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  rw [bernoulli_zero, bernoulli_one, bernoulli_two, hb3] at h5
  norm_num [Nat.choose] at h5
  linarith

/-- Exact sixth Bernoulli number $B_6 = 1/42$. -/
theorem bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h7 := sum_bernoulli 7
  simp only [show (7 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add] at h7
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  rw [bernoulli_zero, bernoulli_one, bernoulli_two, hb3, bernoulli_four_eq, hb5] at h7
  norm_num [Nat.choose] at h7
  linarith

/-- Exact linear coefficient of $\mathrm{dExp}_V^{-1}$: $-1/6$ (Proposition 2.2). -/
@[simp] theorem dExpInvSeriesCoeff_one : dExpInvSeriesCoeff 1 = -1 / 6 := by
  rw [dExpInvSeriesCoeff_def]
  simp only [one_ne_zero, ↓reduceIte, mul_one, bernoulli_two]
  norm_num [Nat.factorial]

/-- Exact quadratic coefficient of $\mathrm{dExp}_V^{-1}$: $7/360$ (Proposition 2.2). -/
@[simp] theorem dExpInvSeriesCoeff_two : dExpInvSeriesCoeff 2 = 7 / 360 := by
  rw [dExpInvSeriesCoeff_def]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, show 2 * 2 = 4 by decide, bernoulli_four_eq]
  norm_num [Nat.factorial]

/-- Exact cubic coefficient of $\mathrm{dExp}_V^{-1}$: $-31/15120$ (Proposition 2.2). -/
@[simp] theorem dExpInvSeriesCoeff_three : dExpInvSeriesCoeff 3 = -31 / 15120 := by
  rw [dExpInvSeriesCoeff_def]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, show 2 * 3 = 6 by decide, bernoulli_six_eq]
  norm_num [Nat.factorial]

/-- Rational generating-function identity for $\frac{X}{\sinh X} = 2 F(X) - F(2X) + X$,
where $F(X) = \sum_{m=0}^\infty \frac{B_m}{m!} X^m$ is `bernoulliPowerSeries ℚ`:
multiplying $2 F(X) - F(2X)$ by $\frac{1}{2}(e^{2X} - 1)$ yields $X e^X$. -/
theorem bernoulli_sinh_generating_identity :
    (PowerSeries.C 2 * bernoulliPowerSeries ℚ -
      PowerSeries.rescale 2 (bernoulliPowerSeries ℚ)) *
        (PowerSeries.exp ℚ ^ 2 - 1) =
      PowerSeries.C 2 * (PowerSeries.X * PowerSeries.exp ℚ) := by
  set F : PowerSeries ℚ := bernoulliPowerSeries ℚ
  set E : PowerSeries ℚ := PowerSeries.exp ℚ
  have hF : F * (E - 1) = PowerSeries.X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hexp2 : PowerSeries.rescale (2 : ℚ) E = E ^ 2 := by
    simpa [E] using (PowerSeries.exp_pow_eq_rescale_exp (A := ℚ) 2).symm
  have hG : PowerSeries.rescale 2 F * (E ^ 2 - 1) = PowerSeries.C 2 * PowerSeries.X := by
    have hres := congrArg (PowerSeries.rescale (2 : ℚ)) hF
    rw [map_mul, map_sub, map_one, hexp2, PowerSeries.rescale_X] at hres
    exact hres
  have h2F : (PowerSeries.C 2 * F) * (E ^ 2 - 1) =
      PowerSeries.C 2 * (PowerSeries.X * (E + 1)) := by
    have hsq : E ^ 2 - 1 = (E - 1) * (E + 1) := by ring
    calc (PowerSeries.C 2 * F) * (E ^ 2 - 1)
        = PowerSeries.C 2 * (F * (E - 1) * (E + 1)) := by rw [hsq]; ring
      _ = PowerSeries.C 2 * (PowerSeries.X * (E + 1)) := by rw [hF]
  calc (PowerSeries.C 2 * F - PowerSeries.rescale 2 F) * (E ^ 2 - 1)
      = (PowerSeries.C 2 * F) * (E ^ 2 - 1) - PowerSeries.rescale 2 F * (E ^ 2 - 1) :=
        sub_mul _ _ _
    _ = PowerSeries.C 2 * (PowerSeries.X * (E + 1)) - PowerSeries.C 2 * PowerSeries.X := by
        rw [h2F, hG]
    _ = PowerSeries.C 2 * (PowerSeries.X * E) := by ring

/-- Exact Cauchy product inverse relation between $\mathrm{dExp}_V = \sum_{k=0}^\infty
\frac{x^k}{(2k+1)!}$ and $\mathrm{dExp}_V^{-1} = \sum_{j=0}^\infty d_j^{\mathrm{inv}} x^j$:
$\sum_{k=0}^m \frac{1}{(2k+1)!} d_{m-k}^{\mathrm{inv}} = \delta_{m, 0}$ for all $m$. -/
theorem dExp_cauchy_dExpInv (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), dExpSeriesCoeff k * dExpInvSeriesCoeff (m - k)) =
      if m = 0 then 1 else 0 := by
  let H : PowerSeries ℚ :=
    PowerSeries.C 2 * bernoulliPowerSeries ℚ -
      PowerSeries.rescale 2 (bernoulliPowerSeries ℚ)
  have hH_coeff : ∀ r : ℕ, PowerSeries.coeff r H =
      (2 - (2 : ℚ) ^ r) * (bernoulli r / (r.factorial : ℚ)) := fun r ↦ by
    simp only [H, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
      bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  have hH_even : ∀ j : ℕ, ((PowerSeries.coeff (2 * j) H : ℚ) : ℝ) = dExpInvSeriesCoeff j := by
    intro j
    rw [hH_coeff]
    rcases eq_or_ne j 0 with rfl | hj
    · norm_num [dExpInvSeriesCoeff_zero]
    · rw [dExpInvSeriesCoeff_def, ite_eq_right hj]
      push_cast
      ring
  have hH_odd : ∀ j : ℕ, PowerSeries.coeff (2 * j + 1) H = 0 := by
    intro j
    rw [hH_coeff]
    rcases eq_or_ne j 0 with rfl | hj
    · norm_num
    · have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
      have hgt : 1 < 2 * j + 1 := by omega
      rw [bernoulli_eq_zero_of_odd hodd hgt]
      simp
  let S : PowerSeries ℚ := PowerSeries.mk fun n ↦
    if Odd n then 1 / (n.factorial : ℚ) else 0
  have hE2 : PowerSeries.exp ℚ ^ 2 - 1 = PowerSeries.C 2 * (PowerSeries.exp ℚ * S) := by
    let Eneg : PowerSeries ℚ := PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)
    have hdiff : PowerSeries.exp ℚ - Eneg = PowerSeries.C 2 * S := by
      ext n
      simp only [Eneg, S, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
        Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      split_ifs with hodd
      · rw [hodd.neg_one_pow]
        ring
      · rw [(Nat.not_odd_iff_even.mp hodd).neg_one_pow]
        ring
    have hprod : PowerSeries.exp ℚ * Eneg = 1 := by
      ext n
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Eneg, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_self,
        RingHom.id_apply]
      have hn_fac : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      have hbin_sum : (∑ x ∈ Finset.range n.succ,
          (1 / (x.factorial : ℚ)) * ((-1 : ℚ) ^ (n - x) * (1 / ((n - x).factorial : ℚ)))) *
          (n.factorial : ℚ) =
          ∑ k ∈ Finset.range (n + 1), (1 : ℚ) ^ k * (-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr (M := ℚ) rfl fun k hk ↦ ?_
        have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hch : (n.factorial : ℚ) =
            (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) := by
          exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hle).symm
        have h1 : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        have h2 : ((n - k).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - k)
        rw [hch]
        field_simp
        ring
      have hpow0 : ∑ k ∈ Finset.range (n + 1), (1 : ℚ) ^ k * (-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) =
          if n = 0 then 1 else 0 := by
        rw [← add_pow (1 : ℚ) (-1 : ℚ) n]
        by_cases hn : n = 0
        · subst hn; simp
        · simp [hn]
      have hmul_eq : (∑ x ∈ Finset.range n.succ,
          (1 / (x.factorial : ℚ)) * ((-1 : ℚ) ^ (n - x) * (1 / ((n - x).factorial : ℚ)))) *
          (n.factorial : ℚ) = (if n = 0 then (1 : ℚ) else 0) * (n.factorial : ℚ) := by
        rw [hbin_sum, hpow0]
        split_ifs with hn
        · subst hn; simp
        · simp
      exact mul_right_cancel₀ hn_fac hmul_eq
    calc PowerSeries.exp ℚ ^ 2 - 1
        = PowerSeries.exp ℚ ^ 2 - PowerSeries.exp ℚ * Eneg := by rw [hprod]
      _ = PowerSeries.exp ℚ * (PowerSeries.exp ℚ - Eneg) := by ring
      _ = PowerSeries.exp ℚ * (PowerSeries.C 2 * S) := by rw [hdiff]
      _ = PowerSeries.C 2 * (PowerSeries.exp ℚ * S) := by ring
  have hgen := bernoulli_sinh_generating_identity
  change H * (PowerSeries.exp ℚ ^ 2 - 1) =
    PowerSeries.C 2 * (PowerSeries.X * PowerSeries.exp ℚ) at hgen
  rw [hE2] at hgen
  have hmul : PowerSeries.exp ℚ * (PowerSeries.C 2 * (H * S)) =
      PowerSeries.exp ℚ * (PowerSeries.C 2 * PowerSeries.X) := by
    calc PowerSeries.exp ℚ * (PowerSeries.C 2 * (H * S))
        = H * (PowerSeries.C 2 * (PowerSeries.exp ℚ * S)) := by ring
      _ = PowerSeries.C 2 * (PowerSeries.X * PowerSeries.exp ℚ) := hgen
      _ = PowerSeries.exp ℚ * (PowerSeries.C 2 * PowerSeries.X) := by ring
  have hexp_unit : IsUnit (PowerSeries.exp ℚ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have h2HS : PowerSeries.C 2 * (H * S) = PowerSeries.C 2 * PowerSeries.X :=
    hexp_unit.mul_left_cancel hmul
  have hHS : H * S = PowerSeries.X := by
    ext n
    have hn := congrArg (PowerSeries.coeff n) h2HS
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hn
    linarith
  have hcoeff := congrArg (PowerSeries.coeff (2 * m + 1)) hHS
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_X] at hcoeff
  have hX : (if 2 * m + 1 = 1 then (1 : ℚ) else 0) = if m = 0 then 1 else 0 := by
    split_ifs with h1 h2 h3
    · rfl
    · omega
    · omega
    · rfl
  rw [hX, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ PowerSeries.coeff a H * PowerSeries.coeff b S)] at hcoeff
  have hsum_q : (∑ k ∈ Finset.range (m + 1),
      (1 / ((2 * k + 1).factorial : ℚ)) * PowerSeries.coeff (2 * (m - k)) H) =
      if m = 0 then 1 else 0 := by
    rw [← hcoeff]
    have hsplit : Finset.range (2 * m + 2) =
        (Finset.range (m + 1)).image (fun k ↦ 2 * k) ∪
          (Finset.range (m + 1)).image (fun k ↦ 2 * k + 1) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hr
        rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact Or.inl ⟨k, by omega, by omega⟩
        · exact Or.inr ⟨k, by omega, rfl⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
    rw [hsplit, Finset.sum_union]
    · rw [Finset.sum_image (fun a _ b _ hab ↦ by omega),
        Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      have hzero : (∑ k ∈ Finset.range (m + 1),
          PowerSeries.coeff (2 * k + 1) H * PowerSeries.coeff (2 * m + 1 - (2 * k + 1)) S) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [hH_odd k, zero_mul]
      rw [hzero, add_zero, ← Finset.sum_range_reflect
        (fun k ↦ (1 / ((2 * k + 1).factorial : ℚ)) * PowerSeries.coeff (2 * (m - k)) H) (m + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub1 : m + 1 - 1 - k = m - k := by omega
      have hsub2 : m - (m - k) = k := by omega
      have hsub3 : 2 * m + 1 - 2 * k = 2 * (m - k) + 1 := by omega
      have hodd : Odd (2 * (m - k) + 1) := ⟨m - k, rfl⟩
      rw [hsub1, hsub2, hsub3, mul_comm]
      simp [S, hodd]
    · rw [Finset.disjoint_left]
      intro r hr1 hr2
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hr1
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hr2
      omega
  have hcast := congrArg (algebraMap ℚ ℝ) hsum_q
  simp only [map_sum, map_mul, map_div₀, map_one, map_natCast] at hcast
  have hite : (algebraMap ℚ ℝ) (if m = 0 then (1 : ℚ) else 0) = if m = 0 then (1 : ℝ) else 0 := by
    split_ifs <;> simp
  rw [hite] at hcast
  rw [← hcast]
  refine Finset.sum_congr (M := ℝ) rfl fun k _ ↦ ?_
  rw [dExpSeriesCoeff_def, ← hH_even (m - k)]
  rfl

section BanachOperatorSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma opNorm_pow_le (A : E →L[ℝ] E) (n : ℕ) : ‖A ^ n‖ ≤ ‖A‖ ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ', pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le A (A ^ k)).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg A))

private lemma summable_expTerm (B : E →L[ℝ] E) :
    Summable (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • B ^ n) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ‖B‖ ^ n / (n.factorial : ℝ))
    (Real.summable_pow_div_factorial ‖B‖) fun n ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (opNorm_pow_le B n) (by positivity)

/-- Summability of the $\mathrm{dExp}$ operator power series $\sum_{n=0}^\infty
\frac{1}{(2n+1)!} A^n$ for every bounded linear operator $A \in \mathcal{B}(E)$. -/
theorem summable_dExpSeries (A : E →L[ℝ] E) :
    Summable (fun n : ℕ ↦ dExpSeriesCoeff n • A ^ n) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ‖A‖ ^ n / (n.factorial : ℝ))
    (Real.summable_pow_div_factorial ‖A‖) fun n ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (dExpSeriesCoeff_pos n), dExpSeriesCoeff_def,
    one_div_mul_eq_div]
  have hfact : (n.factorial : ℝ) ≤ ((2 * n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  calc ‖A ^ n‖ / ((2 * n + 1).factorial : ℝ)
      ≤ ‖A‖ ^ n / ((2 * n + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_right (opNorm_pow_le A n) (by positivity)
    _ ≤ ‖A‖ ^ n / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg A) n) (by positivity) hfact

/-- The operator $\mathrm{dExp}(A) = \sum_{n=0}^\infty \frac{1}{(2n+1)!} A^n$ on a Banach space
`E`, evaluated at $A = \mathrm{ad}^2_V$ in Proposition 2.1. -/
noncomputable def dExpOp (A : E →L[ℝ] E) : E →L[ℝ] E :=
  ∑' n : ℕ, dExpSeriesCoeff n • A ^ n

omit [CompleteSpace E] in
theorem dExpOp_def (A : E →L[ℝ] E) :
    dExpOp A = ∑' n : ℕ, dExpSeriesCoeff n • A ^ n := rfl

omit [CompleteSpace E] in
@[simp] theorem dExpOp_zero : dExpOp (0 : E →L[ℝ] E) = 1 := by
  rw [dExpOp_def, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow hn, smul_zero]

/-- Closed-form hyperbolic sine identity for $\mathrm{dExp}(B^2)$ (Proposition 2.1):
$B \cdot \mathrm{dExp}(B^2) = \sinh(B) = \frac{1}{2}(\exp(B) - \exp(-B))$. -/
theorem mul_dExpOp_sq (B : E →L[ℝ] E) :
    B * dExpOp (B ^ 2) = (2 : ℝ)⁻¹ • (NormedSpace.exp B - NormedSpace.exp (-B)) := by
  let f : ℕ → E →L[ℝ] E := fun n ↦
    ((n.factorial : ℝ)⁻¹) • B ^ n - ((n.factorial : ℝ)⁻¹) • (-B) ^ n
  have hexp1 : NormedSpace.exp B = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • B ^ n :=
    congrFun (NormedSpace.exp_eq_tsum ℝ) B
  have hexp2 : NormedSpace.exp (-B) = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • (-B) ^ n :=
    congrFun (NormedSpace.exp_eq_tsum ℝ) (-B)
  have hsum1 := summable_expTerm B
  have hsum2 := summable_expTerm (-B)
  have hdiff : NormedSpace.exp B - NormedSpace.exp (-B) = ∑' n : ℕ, f n := by
    rw [hexp1, hexp2, hsum1.tsum_sub hsum2]
  have heven : ∀ k : ℕ, f (2 * k) = 0 := fun k ↦ by
    simp only [f, Even.neg_pow ⟨k, two_mul k⟩ B, sub_self]
  have hterm : ∀ k : ℕ, (2 : ℝ) • (B * (dExpSeriesCoeff k • (B ^ 2) ^ k)) = f (2 * k + 1) :=
    fun k ↦ by
      have hpow : B * (B ^ 2) ^ k = B ^ (2 * k + 1) := by
        rw [← pow_mul, ← pow_succ']
      have hneg : (-B) ^ (2 * k + 1) = - B ^ (2 * k + 1) := Odd.neg_pow ⟨k, rfl⟩ B
      simp only [f, hneg, smul_neg, sub_neg_eq_add, ← two_smul ℝ, Algebra.mul_smul_comm, hpow,
        dExpSeriesCoeff_def, one_div]
  have hsub_has : HasSum f (NormedSpace.exp B - NormedSpace.exp (-B)) := by
    rw [hdiff]
    exact (hsum1.sub hsum2).hasSum
  have hodd_has : HasSum (fun k : ℕ ↦ f (2 * k + 1))
      (NormedSpace.exp B - NormedSpace.exp (-B)) := by
    refine (Function.Injective.hasSum_iff (fun a b hab ↦ by omega) fun n hn ↦ ?_).mpr hsub_has
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : 2 * k = k + k := by omega
      rw [← hk]
      exact heven k
    · exact (hn ⟨k, rfl⟩).elim
  have hmul : (2 : ℝ) • (B * dExpOp (B ^ 2)) =
      ∑' k : ℕ, (2 : ℝ) • (B * (dExpSeriesCoeff k • (B ^ 2) ^ k)) := by
    have hsumB : Summable (fun k : ℕ ↦ B * (dExpSeriesCoeff k • (B ^ 2) ^ k)) :=
      (summable_dExpSeries (B ^ 2)).map (ContinuousLinearMap.mul ℝ (E →L[ℝ] E) B)
        (ContinuousLinearMap.mul ℝ (E →L[ℝ] E) B).continuous
    change (2 : ℝ) • ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E) B) (dExpOp (B ^ 2))) = _
    rw [dExpOp_def,
      (ContinuousLinearMap.mul ℝ (E →L[ℝ] E) B).map_tsum (summable_dExpSeries (B ^ 2))]
    exact (hsumB.tsum_const_smul (2 : ℝ)).symm
  have htsum_eq : (2 : ℝ) • (B * dExpOp (B ^ 2)) =
      NormedSpace.exp B - NormedSpace.exp (-B) := by
    rw [hmul]
    simp_rw [hterm]
    exact hodd_has.tsum_eq
  calc B * dExpOp (B ^ 2)
      = (2 : ℝ)⁻¹ • ((2 : ℝ) • (B * dExpOp (B ^ 2))) := by
        rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    _ = (2 : ℝ)⁻¹ • (NormedSpace.exp B - NormedSpace.exp (-B)) := by rw [htsum_eq]

/-- Third-order truncation of $\mathrm{dExp}_V^{-1}$:
$1 - \frac{1}{6} x + \frac{7}{360} x^2 - \frac{31}{15120} x^3$ (Eq. `dexpinv`, Proposition 2.2). -/
noncomputable def dExpInvTrunc3 (A : E →L[ℝ] E) : E →L[ℝ] E :=
  ∑ n ∈ Finset.range 4, dExpInvSeriesCoeff n • A ^ n

omit [CompleteSpace E] in
theorem dExpInvTrunc3_eq (A : E →L[ℝ] E) :
    dExpInvTrunc3 A =
      1 - (1 / 6 : ℝ) • A + (7 / 360 : ℝ) • A ^ 2 - (31 / 15120 : ℝ) • A ^ 3 := by
  simp only [dExpInvTrunc3, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    dExpInvSeriesCoeff_zero, dExpInvSeriesCoeff_one, dExpInvSeriesCoeff_two,
    dExpInvSeriesCoeff_three, pow_zero, one_smul, pow_one]
  module

private lemma six_pow_le_odd_factorial_nat : ∀ k : ℕ, 1 ≤ k → 6 ^ k ≤ (2 * k + 1).factorial
  | 0, hk => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := six_pow_le_odd_factorial_nat (k + 1) (by omega)
    have hexp : 2 * (k + 2) + 1 = (2 * (k + 1) + 1) + 2 := by omega
    rw [hexp, Nat.factorial_succ, Nat.factorial_succ, pow_succ']
    have hge : 6 ≤ (2 * (k + 1) + 1 + 2) * (2 * (k + 1) + 1 + 1) := by nlinarith
    calc 6 * 6 ^ (k + 1)
        ≤ ((2 * (k + 1) + 1 + 2) * (2 * (k + 1) + 1 + 1)) * (2 * (k + 1) + 1).factorial :=
          Nat.mul_le_mul hge ih
      _ = (2 * (k + 1) + 1 + 1 + 1) * ((2 * (k + 1) + 1 + 1) * (2 * (k + 1) + 1).factorial) := by
          ring

private lemma sum_half_pow_succ_eq (m : ℕ) :
    (∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (j + 1)) = 1 - (2 : ℝ)⁻¹ ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Geometric coefficient bound $|d_m^{\mathrm{inv}}| \le 3^{-m}$ for the Bernoulli series of
$\mathrm{dExp}_V^{-1}$ (Proposition 2.2). -/
theorem abs_dExpInvSeriesCoeff_le (m : ℕ) : |dExpInvSeriesCoeff m| ≤ (3 : ℝ)⁻¹ ^ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hcauchy := dExp_cauchy_dExpInv m
      rw [ite_eq_right_iff.mpr fun h0 ↦ (hm h0).elim] at hcauchy
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      rw [Finset.sum_range_succ', Nat.sub_zero, dExpSeriesCoeff_zero, one_mul] at hcauchy
      have hneg : dExpInvSeriesCoeff (r + 1) =
          -∑ j ∈ Finset.range (r + 1),
            dExpSeriesCoeff (j + 1) * dExpInvSeriesCoeff (r + 1 - (j + 1)) := by
        linarith
      rw [hneg, abs_neg]
      calc |∑ j ∈ Finset.range (r + 1),
              dExpSeriesCoeff (j + 1) * dExpInvSeriesCoeff (r + 1 - (j + 1))|
          ≤ ∑ j ∈ Finset.range (r + 1),
              |dExpSeriesCoeff (j + 1) * dExpInvSeriesCoeff (r + 1 - (j + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (r + 1), (3 : ℝ)⁻¹ ^ (r + 1) * (2 : ℝ)⁻¹ ^ (j + 1) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_lt : j < r + 1 := Finset.mem_range.mp hj
            rw [abs_mul, abs_of_pos (dExpSeriesCoeff_pos (j + 1))]
            have hfac_nat : (6 ^ (j + 1) : ℝ) ≤ ((2 * (j + 1) + 1).factorial : ℝ) := by
              exact_mod_cast six_pow_le_odd_factorial_nat (j + 1) (by omega)
            have hd_le : dExpSeriesCoeff (j + 1) ≤ (6 : ℝ)⁻¹ ^ (j + 1) := by
              rw [dExpSeriesCoeff_def, inv_pow, one_div]
              exact inv_anti₀ (by positivity) hfac_nat
            have hih_le : |dExpInvSeriesCoeff (r + 1 - (j + 1))| ≤
                (3 : ℝ)⁻¹ ^ (r + 1 - (j + 1)) :=
              ih (r + 1 - (j + 1)) (by omega)
            calc dExpSeriesCoeff (j + 1) * |dExpInvSeriesCoeff (r + 1 - (j + 1))|
                ≤ (6 : ℝ)⁻¹ ^ (j + 1) * (3 : ℝ)⁻¹ ^ (r + 1 - (j + 1)) :=
                  mul_le_mul hd_le hih_le (abs_nonneg _) (by positivity)
              _ = (3 : ℝ)⁻¹ ^ (r + 1) * (2 : ℝ)⁻¹ ^ (j + 1) := by
                  have hsub : (j + 1) + (r + 1 - (j + 1)) = r + 1 := by omega
                  have h6 : (6 : ℝ)⁻¹ = (3 : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by norm_num
                  rw [h6, mul_pow, mul_right_comm, ← pow_add, hsub]
        _ = (3 : ℝ)⁻¹ ^ (r + 1) * (1 - (2 : ℝ)⁻¹ ^ (r + 1)) := by
            rw [← Finset.mul_sum, sum_half_pow_succ_eq]
        _ ≤ (3 : ℝ)⁻¹ ^ (r + 1) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (r + 1) := by positivity
            linarith
        _ = (3 : ℝ)⁻¹ ^ (r + 1) := mul_one _

omit [CompleteSpace E] in
/-- Norm-summability of the $\mathrm{dExp}$ operator series for every $A \in \mathcal{B}(E)$. -/
theorem summable_norm_dExpSeries (A : E →L[ℝ] E) :
    Summable (fun n : ℕ ↦ ‖dExpSeriesCoeff n • A ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial ‖A‖)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (dExpSeriesCoeff_pos n), dExpSeriesCoeff_def,
    one_div_mul_eq_div]
  have hfact : (n.factorial : ℝ) ≤ ((2 * n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  exact (div_le_div_of_nonneg_right (opNorm_pow_le A n) (by positivity)).trans
    (div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg A) n) (by positivity) hfact)

omit [CompleteSpace E] in
/-- Norm-summability of the $\mathrm{dExp}^{-1}$ operator series on $\|A\| < 3$
(Proposition 2.2). -/
theorem summable_norm_dExpInvSeries {A : E →L[ℝ] E} (hA : ‖A‖ < 3) :
    Summable (fun n : ℕ ↦ ‖dExpInvSeriesCoeff n • A ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (r := ‖A‖ / 3) (by positivity) (by linarith))
  rw [norm_smul, Real.norm_eq_abs]
  calc |dExpInvSeriesCoeff n| * ‖A ^ n‖
      ≤ (3 : ℝ)⁻¹ ^ n * ‖A‖ ^ n :=
        mul_le_mul (abs_dExpInvSeriesCoeff_le n) (opNorm_pow_le A n)
          (norm_nonneg _) (by positivity)
    _ = (‖A‖ / 3) ^ n := by
        rw [div_eq_mul_inv, mul_comm, mul_pow]

/-- Convergent $\mathrm{dExp}^{-1}$ operator series $\sum_{n=0}^\infty d_n^{\mathrm{inv}} A^n$
on a Banach space `E` (Proposition 2.2). -/
noncomputable def dExpInvOp (A : E →L[ℝ] E) : E →L[ℝ] E :=
  ∑' n : ℕ, dExpInvSeriesCoeff n • A ^ n

omit [CompleteSpace E] in
theorem dExpInvOp_def (A : E →L[ℝ] E) :
    dExpInvOp A = ∑' n : ℕ, dExpInvSeriesCoeff n • A ^ n := rfl

omit [CompleteSpace E] in
@[simp] theorem dExpInvOp_zero : dExpInvOp (0 : E →L[ℝ] E) = 1 := by
  rw [dExpInvOp_def, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow hn, smul_zero]

/-- Operator inversion identity $\mathrm{dExp}(A) \cdot \mathrm{dExp}^{-1}(A) = I$ for $\|A\| < 3$
(Propositions 2.1 and 2.2). -/
theorem dExpOp_mul_dExpInvOp {A : E →L[ℝ] E} (hA : ‖A‖ < 3) :
    dExpOp A * dExpInvOp A = 1 := by
  rw [dExpOp_def, dExpInvOp_def,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      (summable_norm_dExpSeries A) (summable_norm_dExpInvSeries hA)]
  have hterm : ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1),
        (dExpSeriesCoeff k • A ^ k) * (dExpInvSeriesCoeff (m - k) • A ^ (m - k))) =
      if m = 0 then 1 else 0 := by
    intro m
    have hcongr :
        (∑ k ∈ Finset.range (m + 1),
          (dExpSeriesCoeff k • A ^ k) * (dExpInvSeriesCoeff (m - k) • A ^ (m - k))) =
        ∑ k ∈ Finset.range (m + 1),
          (dExpSeriesCoeff k * dExpInvSeriesCoeff (m - k)) • A ^ m := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← pow_add,
        Nat.add_sub_of_le hk_le]
    rw [hcongr, ← Finset.sum_smul, dExp_cauchy_dExpInv]
    split_ifs with hm
    · subst hm; simp
    · simp
  simp_rw [hterm]
  rw [tsum_eq_single 0]
  · simp
  · intro m hm; simp [hm]

/-- Operator inversion identity $\mathrm{dExp}^{-1}(A) \cdot \mathrm{dExp}(A) = I$ for $\|A\| < 3$
(Propositions 2.1 and 2.2). -/
theorem dExpInvOp_mul_dExpOp {A : E →L[ℝ] E} (hA : ‖A‖ < 3) :
    dExpInvOp A * dExpOp A = 1 := by
  rw [dExpInvOp_def, dExpOp_def,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      (summable_norm_dExpInvSeries hA) (summable_norm_dExpSeries A)]
  have hterm : ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1),
        (dExpInvSeriesCoeff k • A ^ k) * (dExpSeriesCoeff (m - k) • A ^ (m - k))) =
      if m = 0 then 1 else 0 := by
    intro m
    have hcongr :
        (∑ k ∈ Finset.range (m + 1),
          (dExpInvSeriesCoeff k • A ^ k) * (dExpSeriesCoeff (m - k) • A ^ (m - k))) =
        ∑ k ∈ Finset.range (m + 1),
          (dExpInvSeriesCoeff k * dExpSeriesCoeff (m - k)) • A ^ m := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← pow_add,
        Nat.add_sub_of_le hk_le]
    rw [hcongr, ← Finset.sum_smul,
      ← Finset.sum_range_reflect
        (fun k ↦ dExpInvSeriesCoeff k * dExpSeriesCoeff (m - k)) (m + 1)]
    have hrefl :
        (∑ k ∈ Finset.range (m + 1),
          dExpInvSeriesCoeff (m + 1 - 1 - k) * dExpSeriesCoeff (m - (m + 1 - 1 - k))) =
        ∑ k ∈ Finset.range (m + 1), dExpSeriesCoeff k * dExpInvSeriesCoeff (m - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : m + 1 - 1 - k = m - k := by omega
      have h2 : m - (m - k) = k := by omega
      rw [h1, h2, mul_comm]
    rw [hrefl, dExp_cauchy_dExpInv]
    split_ifs with hm
    · subst hm; simp
    · simp
  simp_rw [hterm]
  rw [tsum_eq_single 0]
  · simp
  · intro m hm; simp [hm]

private lemma cauchy_exp_half_oneSubExpNegDivSelf_coeff (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1),
      ((j.factorial : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ j) *
        (((m - j + 1).factorial : ℝ)⁻¹ * (-1 : ℝ) ^ (m - j))) =
    (((m + 1).factorial : ℝ))⁻¹ * ((2 : ℝ)⁻¹ ^ (m + 1) - (-(2 : ℝ)⁻¹) ^ (m + 1)) := by
  have hm_fac : ((m + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m + 1)
  refine mul_right_cancel₀ hm_fac ?_
  rw [Finset.sum_mul]
  have hsum_eq :
      (∑ j ∈ Finset.range (m + 1),
        ((j.factorial : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ j) *
          (((m - j + 1).factorial : ℝ)⁻¹ * (-1 : ℝ) ^ (m - j)) *
          ((m + 1).factorial : ℝ)) =
      ∑ j ∈ Finset.range (m + 1),
        -(((m + 1).choose j : ℝ) * (2 : ℝ)⁻¹ ^ j * (-1 : ℝ) ^ (m + 1 - j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : m + 1 - j = m - j + 1 := by omega
    have hch : ((m + 1).factorial : ℝ) =
        ((m + 1).choose j : ℝ) * (j.factorial : ℝ) * ((m - j + 1).factorial : ℝ) := by
      rw [← hsub]
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ m + 1)).symm
    have h1 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have h2 : ((m - j + 1).factorial : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (m - j + 1)
    have hpow_neg : (-1 : ℝ) ^ (m + 1 - j) = -((-1 : ℝ) ^ (m - j)) := by
      rw [hsub, pow_succ]
      ring
    rw [hpow_neg, hch]
    field_simp
  rw [hsum_eq, Finset.sum_neg_distrib]
  have hbinom := add_pow ((2 : ℝ)⁻¹) (-1 : ℝ) (m + 1)
  rw [Finset.sum_range_succ] at hbinom
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one] at hbinom
  have hsum_bin :
      (∑ x ∈ Finset.range (m + 1),
        ((m + 1).choose x : ℝ) * (2 : ℝ)⁻¹ ^ x * (-1 : ℝ) ^ (m + 1 - x)) =
      ((2 : ℝ)⁻¹ + -1) ^ (m + 1) - (2 : ℝ)⁻¹ ^ (m + 1) := by
    have hcongr :
        (∑ x ∈ Finset.range (m + 1),
          (2 : ℝ)⁻¹ ^ x * (-1 : ℝ) ^ (m + 1 - x) * ((m + 1).choose x : ℝ)) =
        ∑ x ∈ Finset.range (m + 1),
          ((m + 1).choose x : ℝ) * (2 : ℝ)⁻¹ ^ x * (-1 : ℝ) ^ (m + 1 - x) :=
      Finset.sum_congr rfl fun x _ ↦ by ring
    linarith
  rw [hsum_bin, show ((2 : ℝ)⁻¹ + -1) = -(2 : ℝ)⁻¹ by norm_num]
  field_simp
  ring

/-- Exact Banach operator identity $\exp(\frac{1}{2} B) \cdot \frac{1 - \exp(-B)}{B} =
\mathrm{dExp}((\frac{1}{2} B)^2)$ (used in the Section 3.1 proof of Proposition 2.1 without any
kernel restriction on $B$). -/
theorem exp_half_mul_oneSubExpNegDivSelf_eq_dExpOp (B : E →L[ℝ] E) :
    NormedSpace.exp ((2 : ℝ)⁻¹ • B) * oneSubExpNegDivSelf ℝ B =
      dExpOp (((2 : ℝ)⁻¹ • B) ^ 2) := by
  let f : ℕ → E →L[ℝ] E := fun j ↦ ((j.factorial : ℝ)⁻¹) • ((2 : ℝ)⁻¹ • B) ^ j
  let g : ℕ → E →L[ℝ] E := fun k ↦ (((k + 1).factorial : ℝ)⁻¹) • (-B) ^ k
  have hf_norm : Summable (fun j : ℕ ↦ ‖f j‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (Real.summable_pow_div_factorial ‖(2 : ℝ)⁻¹ • B‖)
    dsimp only [f]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (opNorm_pow_le _ j) (by positivity)
  have hg_norm : Summable (fun k : ℕ ↦ ‖g k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (Real.summable_pow_div_factorial ‖-B‖)
    dsimp only [g]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div]
    have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    exact (div_le_div_of_nonneg_right (opNorm_pow_le (-B) k) (by positivity)).trans
      (div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg (-B)) k) (by positivity) hfac)
  have hexp : NormedSpace.exp ((2 : ℝ)⁻¹ • B) = ∑' j : ℕ, f j :=
    congrFun (NormedSpace.exp_eq_tsum ℝ) ((2 : ℝ)⁻¹ • B)
  have hone : oneSubExpNegDivSelf ℝ B = ∑' k : ℕ, g k :=
    oneSubExpNegDivSelf_eq_tsum B
  let c : ℕ → E →L[ℝ] E := fun m ↦ ∑ j ∈ Finset.range (m + 1), f j * g (m - j)
  have hprod : NormedSpace.exp ((2 : ℝ)⁻¹ • B) * oneSubExpNegDivSelf ℝ B = ∑' m : ℕ, c m := by
    rw [hexp, hone]
    exact tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm
  have hc_eq : ∀ m : ℕ,
      c m = ((((m + 1).factorial : ℝ))⁻¹ *
        ((2 : ℝ)⁻¹ ^ (m + 1) - (-(2 : ℝ)⁻¹) ^ (m + 1))) • B ^ m := by
    intro m
    dsimp only [c]
    have hcongr :
        (∑ j ∈ Finset.range (m + 1), f j * g (m - j)) =
        ∑ j ∈ Finset.range (m + 1),
          (((j.factorial : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ j) *
            (((m - j + 1).factorial : ℝ)⁻¹ * (-1 : ℝ) ^ (m - j))) • B ^ m := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp only [f, g]
      have hnegB : (-B) ^ (m - j) = ((-1 : ℝ) ^ (m - j)) • B ^ (m - j) := by
        rw [← neg_one_smul ℝ B, smul_pow]
      rw [smul_pow, hnegB, smul_smul, smul_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        smul_smul, ← pow_add, Nat.add_sub_of_le hj_le]
    rw [hcongr, ← Finset.sum_smul, cauchy_exp_half_oneSubExpNegDivSelf_coeff]
  have hc_odd : ∀ k : ℕ, c (2 * k + 1) = 0 := by
    intro k
    rw [hc_eq]
    have heven : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
    rw [heven.neg_pow, sub_self, mul_zero, zero_smul]
  have hc_even : ∀ k : ℕ, c (2 * k) = dExpSeriesCoeff k • (((2 : ℝ)⁻¹ • B) ^ 2) ^ k := by
    intro k
    rw [hc_eq]
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [hodd.neg_pow, sub_neg_eq_add, ← two_mul]
    have hhalf : 2 * (2 : ℝ)⁻¹ ^ (2 * k + 1) = (2 : ℝ)⁻¹ ^ (2 * k) := by
      rw [pow_succ']
      ring
    have hpowB : (((2 : ℝ)⁻¹ • B) ^ 2) ^ k = ((2 : ℝ)⁻¹ ^ (2 * k)) • B ^ (2 * k) := by
      rw [← pow_mul, smul_pow]
    rw [hhalf, hpowB, smul_smul, dExpSeriesCoeff_def, one_div]
  have heven_has : HasSum (c ∘ fun k : ℕ ↦ 2 * k) (dExpOp (((2 : ℝ)⁻¹ • B) ^ 2)) := by
    change HasSum (fun k : ℕ ↦ c (2 * k)) (dExpOp (((2 : ℝ)⁻¹ • B) ^ 2))
    simp_rw [hc_even]
    rw [dExpOp_def]
    exact (summable_dExpSeries (((2 : ℝ)⁻¹ • B) ^ 2)).hasSum
  have hc_has : HasSum c (dExpOp (((2 : ℝ)⁻¹ • B) ^ 2)) := by
    refine (Function.Injective.hasSum_iff (fun a b hab ↦ by omega) fun m hm ↦ ?_).mp heven_has
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact (hm ⟨k, by dsimp; omega⟩).elim
    · exact hc_odd k
  rw [hprod, hc_has.tsum_eq]

end BanachOperatorSeries

end DExpSeries

/-! ### 2. Propositions 2.1, 2.2, and 2.4 (`prop:dExp`, `dexpinv` ODE, and $Q_s$ Pullback ODE) -/

section ODEPullbacks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Proposition 2.1 (`prop:dExp`): Trivialization of the differential of $\mathrm{Exp}$ by
parallel transport $\Gamma_V$:
$\left.\frac{d}{dt}\right|_{t=0} \mathrm{Exp}(V + t W) = \Gamma_V (\mathrm{dExp}_V W)$. -/
def IsDExpFormula (Exp : E → E) (Γ : E → E ≃L[ℝ] E) (dExp : E → E →L[ℝ] E) : Prop :=
  ∀ V W : E, HasDerivAt (fun t : ℝ ↦ Exp (V + t • W)) (Γ V (dExp V W)) 0

/-- Derivative of $\mathrm{Exp}(\theta(t))$ along a curve $\theta : \mathbb{R} \to \mathfrak{m}$
via Proposition 2.1 (`prop:dExp`) and the chain rule. -/
private lemma hasDerivAt_exp_comp {Exp : E → E} {Γ : E → E ≃L[ℝ] E} {dExp : E → E →L[ℝ] E}
    (hdExp : ∀ V : E, HasFDerivAt Exp ((Γ V).toContinuousLinearMap.comp (dExp V)) V)
    {θ : ℝ → E} {θ' : E} {t : ℝ} (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun s : ℝ ↦ Exp (θ s)) (Γ (θ t) (dExp (θ t) θ')) t := by
  simpa [Function.comp_def] using (hdExp (θ t)).comp_hasDerivAt t hθ

/-- Proposition 2.2 (`dexpinv` differential equation): If $y(t) = \mathrm{Exp}(\theta(t))$ solves
$y'(t) = F(y(t))$ with $F(\mathrm{Exp}(\theta)) = \Gamma_\theta f(\mathrm{Exp}(\theta))$, and
$\mathrm{dExp}_{\theta(t)}$ is invertible with inverse $\mathrm{dExp}_{\theta(t)}^{-1}$, then
$\theta'(t) = \mathrm{dExp}_{\theta(t)}^{-1} f(\mathrm{Exp}(\theta(t)))$. -/
theorem dexpinv_ode_on_lts {Exp : E → E} {Γ : E → E ≃L[ℝ] E}
    {dExp dExpInv : E → E →L[ℝ] E}
    (hdExp : ∀ V : E, HasFDerivAt Exp ((Γ V).toContinuousLinearMap.comp (dExp V)) V)
    (hinv : ∀ V : E, ∀ W : E, dExpInv V (dExp V W) = W)
    {F f : E → E} (hF : ∀ V : E, F (Exp V) = Γ V (f (Exp V)))
    {θ : ℝ → E} {θ' : E} {t : ℝ}
    (hθ : HasDerivAt θ θ' t)
    (hy : HasDerivAt (fun s : ℝ ↦ Exp (θ s)) (F (Exp (θ t))) t) :
    θ' = dExpInv (θ t) (f (Exp (θ t))) := by
  have hy1 := hasDerivAt_exp_comp hdExp hθ
  have heq : Γ (θ t) (dExp (θ t) θ') = F (Exp (θ t)) := hy1.unique hy
  rw [hF (θ t)] at heq
  have hd : dExp (θ t) θ' = f (Exp (θ t)) := (Γ (θ t)).injective heq
  rw [← hinv (θ t) θ', hd]

/-- Proposition 2.4 (Pullback differential equation via $Q_s$): Given $y'(t) = F(y(t))$,
$y(0) = y_0$, $s \in \mathcal{M}$ with $Q_s o = y_0$, and $y(t) = Q_s(\mathrm{Exp}(\theta(t)))$,
$\theta(t)$ satisfies
$\theta'(t) = \mathrm{dExp}_\theta^{-1} \Gamma_\theta^{-1} TQ_s^{-1} F(y(t))$. -/
theorem quadRep_pullback_ode {Exp : E → E} {Γ : E → E ≃L[ℝ] E}
    {dExp dExpInv : E → E →L[ℝ] E}
    (hdExp : ∀ V : E, HasFDerivAt Exp ((Γ V).toContinuousLinearMap.comp (dExp V)) V)
    (hinv : ∀ V : E, ∀ W : E, dExpInv V (dExp V W) = W)
    {Qs : E → E} {TQs : E → E ≃L[ℝ] E}
    (hQs : ∀ u : E, HasFDerivAt Qs (TQs u).toContinuousLinearMap u)
    {F : E → E} {θ : ℝ → E} {θ' : E} {t : ℝ}
    (hθ : HasDerivAt θ θ' t)
    (hy : HasDerivAt (fun s : ℝ ↦ Qs (Exp (θ s))) (F (Qs (Exp (θ t)))) t) :
    θ' = dExpInv (θ t) ((Γ (θ t)).symm ((TQs (Exp (θ t))).symm (F (Qs (Exp (θ t)))))) := by
  have hcomp : HasDerivAt (fun s : ℝ ↦ Qs (Exp (θ s)))
      (TQs (Exp (θ t)) (Γ (θ t) (dExp (θ t) θ'))) t := by
    simpa [Function.comp_def] using
      (hQs (Exp (θ t))).comp_hasDerivAt t (hasDerivAt_exp_comp hdExp hθ)
  have heq : TQs (Exp (θ t)) (Γ (θ t) (dExp (θ t) θ')) = F (Qs (Exp (θ t))) :=
    hcomp.unique hy
  have h1 : Γ (θ t) (dExp (θ t) θ') = (TQs (Exp (θ t))).symm (F (Qs (Exp (θ t)))) :=
    ((TQs (Exp (θ t))).symm_apply_eq.mpr heq.symm).symm
  have h2 : dExp (θ t) θ' = (Γ (θ t)).symm ((TQs (Exp (θ t))).symm (F (Qs (Exp (θ t))))) :=
    ((Γ (θ t)).symm_apply_eq.mpr h1.symm).symm
  rw [← hinv (θ t) θ', h2]

end ODEPullbacks

/-! ### 3. Algorithms 1, 2, and 3 (Canonical Symmetric Space Integrator — CSSI) -/

section CSSIAlgorithms

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Algorithm 1 (`alg:stepfromo`) stage equations on a pointed symmetric space
$(\mathcal{M}, \cdot, o)$ with $y_0 = o$: $\theta_i = \sum_{j=1}^r a_{ij} K_j$ and
$K_i = h \, \mathrm{dExp}_{\theta_i}^{-1} \Gamma_{\theta_i}^{-1} F(\mathrm{Exp}(\theta_i))$. -/
def IsAlg1StageSolution (T : ButcherTableau s) (Exp : E → E) (Γ : E → E ≃L[ℝ] E)
    (dExpInv : E → E →L[ℝ] E) (F : E → E) (h : ℝ) (K : Fin s → E) : Prop :=
  ∀ i : Fin s,
    let θ_i := ∑ j : Fin s, T.matrix i j • K j
    K i = h • dExpInv θ_i ((Γ θ_i).symm (F (Exp θ_i)))

/-- Algorithm 1 (`alg:stepfromo`) output update:
$y_1 = \mathrm{Exp}\!\left(\sum_{j=1}^r b_j K_j\right)$. -/
def alg1Step (T : ButcherTableau s) (Exp : E → E) (K : Fin s → E) : E :=
  Exp (∑ j : Fin s, T.weights j • K j)

/-- Explicit stage evaluation for Algorithm 1 (`alg:stepfromo`, Remark after Alg. 1) when
`T : ButcherTableau s` is explicit (`T.IsExplicit`): computes $K_i$ recursively for
$i = 0, \dots, s-1$ using $\theta_i = \sum_{j < i} a_{ij} K_j$. -/
def alg1ExplicitStages (T : ButcherTableau s) (Exp : E → E) (Γ : E → E ≃L[ℝ] E)
    (dExpInv : E → E →L[ℝ] E) (F : E → E) (h : ℝ) : Fin s → E
  | ⟨i, hi⟩ =>
    let K_prev : Fin i → E := fun ⟨j, hj⟩ ↦
      alg1ExplicitStages T Exp Γ dExpInv F h ⟨j, Nat.lt_trans hj hi⟩
    let θ_i : E := ∑ j : Fin i, T.matrix ⟨i, hi⟩ ⟨j.1, Nat.lt_trans j.2 hi⟩ • K_prev j
    h • dExpInv θ_i ((Γ θ_i).symm (F (Exp θ_i)))

/-- When `T` is explicit, `alg1ExplicitStages` solves the full Algorithm 1 stage system
`IsAlg1StageSolution`. -/
theorem alg1ExplicitStages_isStageSolution {T : ButcherTableau s} (hT : T.IsExplicit)
    (Exp : E → E) (Γ : E → E ≃L[ℝ] E) (dExpInv : E → E →L[ℝ] E) (F : E → E) (h : ℝ) :
    IsAlg1StageSolution T Exp Γ dExpInv F h (alg1ExplicitStages T Exp Γ dExpInv F h) := by
  intro ⟨i, hi⟩
  let K := alg1ExplicitStages T Exp Γ dExpInv F h
  have hsum : (∑ j : Fin s, T.matrix ⟨i, hi⟩ j • K j) =
      ∑ j : Fin i, T.matrix ⟨i, hi⟩ ⟨j.1, Nat.lt_trans j.2 hi⟩ •
        K ⟨j.1, Nat.lt_trans j.2 hi⟩ := by
    symm
    refine Finset.sum_of_injOn
      (fun (j : Fin i) ↦ (⟨j.1, Nat.lt_trans j.2 hi⟩ : Fin s))
      (fun _ _ _ _ hab ↦ Fin.ext (Fin.mk.inj hab))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j _ hj ↦ ?_)
      (fun _ _ ↦ rfl)
    have hji : ¬ j.1 < i := fun hlt ↦
      hj ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    have hle : (⟨i, hi⟩ : Fin s) ≤ j := Fin.le_def.mpr (Nat.not_lt.mp hji)
    rw [hT ⟨i, hi⟩ j hle, zero_smul]
  change K ⟨i, hi⟩ = h • dExpInv (∑ j : Fin s, T.matrix ⟨i, hi⟩ j • K j)
    ((Γ (∑ j : Fin s, T.matrix ⟨i, hi⟩ j • K j)).symm
      (F (Exp (∑ j : Fin s, T.matrix ⟨i, hi⟩ j • K j))))
  rw [hsum]
  dsimp only [K]
  rw [alg1ExplicitStages]

/-- Algorithm 2 (`alg:symstep`) step from $y_0 \ne o$ via an automorphism $\tau_{y_0} \in
\mathrm{Aut}(\mathcal{M})$ with $\tau_{y_0}(o) = y_0$: applies Algorithm 1 to the pulled-back
vector field $\tilde{F}(\tilde{y}) = T\tau_{y_0}^{-1} F(\tau_{y_0}(\tilde{y}))$ and maps back
via $y_1 = \tau_{y_0}(\tilde{y}_1)$. -/
def alg2Step (T : ButcherTableau s) (Exp : E → E) (τ : E → E) (K : Fin s → E) : E :=
  τ (alg1Step T Exp K)

/-- Algorithm 2 stage relation on the pulled-back vector field
$\tilde{F}(\tilde{y}) = T\tau^{-1} F(\tau(\tilde{y}))$. -/
def IsAlg2StageSolution (T : ButcherTableau s) (Exp : E → E) (Γ : E → E ≃L[ℝ] E)
    (dExpInv : E → E →L[ℝ] E) (τ : E → E) (Tτ : E → E ≃L[ℝ] E) (F : E → E)
    (h : ℝ) (K : Fin s → E) : Prop :=
  IsAlg1StageSolution T Exp Γ dExpInv (fun y ↦ (Tτ y).symm (F (τ y))) h K

/-- When $y_0 = o$ and $\tau = \mathrm{id}$, Algorithm 2 (`alg:symstep`) reduces identically to
Algorithm 1 (`alg:stepfromo`). -/
theorem alg2Step_id_eq_alg1Step (T : ButcherTableau s) (Exp : E → E) (K : Fin s → E) :
    alg2Step T Exp id K = alg1Step T Exp K := rfl

/-- Algorithm 3 (`alg:symmetric_integration` — CSSI): Single step from $y_\ell$ to $y_{\ell+1}$
using $s_\ell \in \mathcal{M}$ solving $Q_{s_\ell} o = y_\ell$, stages
$\theta_i = \sum_j a_{ij} K_j$, $K_i = h \, \mathrm{dExp}_{\theta_i}^{-1} \Gamma_{\theta_i}^{-1}
TQ_{s_\ell}^{-1} F(Q_{s_\ell}(\mathrm{Exp}(\theta_i)))$, and
$y_{\ell+1} = Q_{s_\ell}(\mathrm{Exp}(\sum_j b_j K_j))$. -/
def IsCSSIStep (T : ButcherTableau s) (Exp : E → E) (Γ : E → E ≃L[ℝ] E)
    (dExpInv : E → E →L[ℝ] E) (Q : E → E → E) (TQ : E → E → E ≃L[ℝ] E)
    (F : E → E) (h : ℝ) (y_curr y_next : E) : Prop :=
  ∃ (s_l : E) (K : Fin s → E),
    Q s_l 0 = y_curr ∧
    IsAlg2StageSolution T Exp Γ dExpInv (Q s_l) (TQ s_l) F h K ∧
    y_next = alg2Step T Exp (Q s_l) K

end CSSIAlgorithms

end Papers.arxiv_2308_16012
