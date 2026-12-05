module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Necdet Batir, Junesang Choi, "Four types of
   variant Euler harmonic sums", arXiv:2301.06317, https://arxiv.org/abs/2301.06317. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexGammaBinomial
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2301_06317.BetaBinomialSeries
public import TauCeti.Analysis.Analytic.IteratedDeriv
public import TauCeti.Analysis.SpecialFunctions.Gamma.Order
public import TauCeti.Geometry.Manifold.Connected

/-!
# Shifted Beta-Binomial Series, Digamma-Binomial Identity, and Central Binomial Sums

Formalizes Corollary `Cor2.1` (`\eqref{e:15}`), identity `\eqref{Thm2-1-pf3-cf}`,
Theorem `Thm25` (`\eqref{Thm25-eq}`), and Corollary `Cor2.6` (`\eqref{Cor26-eq}`) of Batir and
Choi, *Four types of variant Euler harmonic sums* (`arXiv:2301.06317v1`).

## Main declarations

* `Papers.arxiv_2301_06317.hasSum_betaShift_binom_series`,
  `Papers.arxiv_2301_06317.tsum_betaShift_binom_series`: Corollary `\ref{Cor2.1}`
  (`\eqref{e:15}`) for $m \ge 1$, $x \in \mathbb{C} \setminus \mathbb{Z}_{\le -1}$, and
  $-m < \mathrm{Re}(x)$.
* `Papers.arxiv_2301_06317.summable_betaShift_binom_series`: absolute convergence of the
  `Cor2.1` series on the sharp domain $-m < \mathrm{Re}(x)$.
* `Papers.arxiv_2301_06317.hasSum_iteratedDeriv_betaKernel_binom_series`: term-by-term
  $x$-differentiation of `Theorem2.5` for $m \ge 0$, $p \notin -\mathbb{N}$, and
  $-(m + 1) < \mathrm{Re}(x)$.
* `Papers.arxiv_2301_06317.hasSum_binom_digamma_nat`,
  `Papers.arxiv_2301_06317.hasSum_betaMixedDeriv_nat_one_zero`: `\eqref{Thm2-1-pf3-cf}` and
  Theorem `\ref{Thm25}` (`\eqref{Thm25-eq}`).
* `Papers.arxiv_2301_06317.hasSum_central_binom_harmonic_series`,
  `Papers.arxiv_2301_06317.tsum_central_binom_harmonic_series`: Corollary `\ref{Cor2.6}`
  (`\eqref{Cor26-eq}`) for $m \in \mathbb{N}$ and $p \in \mathbb{C} \setminus
  (\mathbb{Z}_{\le 0} \cup \{(1 - 2k)/2 : k \ge 1\})$.

## Source correspondence

* `main.tex` (`arXiv:2301.06317v1`):
  - Section 2, `\ref{Cor2.1}` (`\eqref{e:15}`): `hasSum_betaShift_binom_series`,
    `tsum_betaShift_binom_series`.
  - Section 2, `\ref{Thm25}` (`\eqref{Thm25-eq}`):
    `hasSum_betaMixedDeriv_nat_one_zero`.
  - Section 3, `\eqref{Thm2-1-pf3-cf}`: `hasSum_binom_digamma_nat`.
  - Section 3, `\ref{Cor2.6}` (`\eqref{Cor26-eq}`):
    `hasSum_central_binom_harmonic_series`, `tsum_central_binom_harmonic_series`.

## Formalization notes

* `\ref{Cor2.1}` (`\eqref{e:15}`): requires $-m < x$ (diverges for $x \le -m$).
* `\ref{Cor2.6}` (`\eqref{Cor26-eq}`): requires excluding $p = \frac{1 - 2k}{2}$ ($k \ge 1$),
  since the right-hand side has removable singularities at these half-integers.
  See `Papers/arxiv_2301_06317/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2301_06317

noncomputable section

open Complex Filter Set Topology
open scoped Nat BigOperators ContDiff

/-! ### Helper identities for `Complex.gammaChoose`, `betaShift`, and `betaKernel` -/

/-- Shifted series term conversion: for `x ∉ ℤ_{≤ -1}` and `x ≠ 0`,
`Complex.gammaChoose x (k + 1) = x / (k + 1) * Complex.gammaChoose (x - 1) k`. -/
private theorem gammaChoose_succ_right_eq_div_mul {x : ℂ} (hx_ne : ∀ k : ℕ, x + 1 ≠ -(k : ℂ))
    (hx0 : x ≠ 0) (k : ℕ) :
    Complex.gammaChoose x ((k : ℂ) + 1) =
      x / ((k : ℂ) + 1) * Complex.gammaChoose (x - 1) (k : ℂ) := by
  have hx1_ne : ∀ m : ℕ, (x - 1) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    rcases m with _ | m
    · apply hx0; linear_combination hm
    · apply hx_ne m; push_cast at hm ⊢; linear_combination hm
  have hL := gammaChoose_natCast_right x (k + 1) hx_ne
  have hR := gammaChoose_natCast_right (x - 1) k hx1_ne
  have hcast : ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℂ)) := by push_cast; ring
  rw [hcast, hL, hR, descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_prod_range,
    Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ']
  have hprod : (∏ i ∈ Finset.range k, (x - ((i + 1 : ℕ) : ℂ))) =
      ∏ i ∈ Finset.range k, ((x - 1) - (i : ℂ)) :=
    Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
  rw [hprod]
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  simp only [sub_zero]
  field_simp [hk1, hfac]

/-- Exact identity `betaShift x z = x * betaKernel (x - 1) z` for all `z : ℂ` when `x ≠ 0`. -/
theorem betaShift_eq_mul_betaKernel_sub_one {x : ℂ} (hx0 : x ≠ 0) (z : ℂ) :
    betaShift x z = x * betaKernel (x - 1) z := by
  rw [betaShift_def, betaKernel_def, show (x - 1) + z + 1 = z + x by ring,
    show (x - 1) + 1 = x by ring, Complex.Gamma_add_one x hx0]
  ring

/-- **Corollary `\ref{Cor2.1}` (`\eqref{e:15}`)** (series form):
For $m \ge 1$, $x \in \mathbb{C} \setminus \mathbb{Z}_{\le -1}$ with $\mathrm{Re}(x) > -m$,
$$\sum_{k=1}^{\infty} \frac{(-1)^{k-1}}{k^m} \binom{x}{k} =
\frac{(-1)^m}{m!} \left.\frac{\partial^m}{\partial z^m}
\frac{\Gamma(x+1)\Gamma(z)}{\Gamma(z+x)}\right|_{z=1}.$$ -/
theorem hasSum_betaShift_binom_series {x : ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hx_re : -(m : ℝ) < x.re) (hx_ne : ∀ k : ℕ, x + 1 ≠ -(k : ℂ)) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m *
        Complex.gammaChoose x ((k : ℂ) + 1))
      ((-1 : ℂ) ^ m / (m.factorial : ℂ) * iteratedDeriv m (fun z : ℂ ↦ betaShift x z) 1) := by
  by_cases hx0 : x = 0
  · subst hx0
    have h_lhs : ∀ k : ℕ,
        (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m * Complex.gammaChoose 0 ((k : ℂ) + 1) = 0 := by
      intro k
      have hk : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
      have hzero := gammaChoose_natCast_eq_zero_of_lt (n := 0) (k := k + 1) (Nat.succ_pos k)
      rw [Nat.cast_zero] at hzero
      rw [hk, hzero, mul_zero]
    have h_rhs_nhds : (fun z : ℂ ↦ betaShift 0 z) =ᶠ[𝓝 (1 : ℂ)] fun _ ↦ (1 : ℂ) := by
      filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
      rw [betaShift_def, zero_add, add_zero, Complex.Gamma_one, one_mul,
        div_self (Complex.Gamma_ne_zero fun k hk ↦ by
          have hd : ‖z - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          have hre_ge : 1 / 2 < z.re := by
            have := Complex.abs_re_le_norm (z - 1)
            have h1 : -(1 / 2 : ℝ) < (z - 1).re := neg_lt_of_abs_lt (this.trans_lt hd)
            have h2 : (z - 1).re = z.re - 1 := by simp
            linarith
          rw [hk, Complex.neg_re, Complex.natCast_re] at hre_ge
          linarith [Nat.cast_nonneg (α := ℝ) k])]
    have h_der : iteratedDeriv m (fun z : ℂ ↦ betaShift 0 z) 1 = 0 := by
      rw [h_rhs_nhds.iteratedDeriv_eq m, iteratedDeriv_const]
      simp [Nat.pos_iff_ne_zero.mp hm]
    rw [h_der, mul_zero]
    exact hasSum_zero.congr_fun fun k ↦ h_lhs k
  · have hx1_re : -((m : ℝ) + 1) < (x - 1).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have hx1_ne : ∀ k : ℕ, (x - 1) + 1 ≠ -(k : ℂ) := fun k h ↦ by
      rcases k with _ | k
      · apply hx0; linear_combination h
      · apply hx_ne k; push_cast at h ⊢; linear_combination h
    have hp1 : ∀ k : ℕ, (1 : ℂ) + (k : ℂ) ≠ 0 := fun k h ↦ by
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hthm25 := hasSum_betaKernel_binom_series (x := x - 1) (p := 1) (m := m) hx1_re hx1_ne hp1
    have h_scaled := hthm25.mul_left x
    have h_term : ∀ k : ℕ,
        x * ((-1 : ℂ) ^ k / (1 + (k : ℂ)) ^ (m + 1) * Complex.gammaChoose (x - 1) (k : ℂ)) =
          (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m * Complex.gammaChoose x ((k : ℂ) + 1) := by
      intro k
      rw [gammaChoose_succ_right_eq_div_mul hx_ne hx0 k]
      have hk1 : ((k : ℂ) + 1) ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [add_comm (1 : ℂ) (k : ℂ), pow_succ]
      field_simp [hk1]
    have h_rhs : x * ((-1 : ℂ) ^ m / (m.factorial : ℂ) *
          iteratedDeriv m (fun s : ℂ ↦ betaKernel (x - 1) s) 1) =
        (-1 : ℂ) ^ m / (m.factorial : ℂ) * iteratedDeriv m (fun z : ℂ ↦ betaShift x z) 1 := by
      have heq : (fun z : ℂ ↦ betaShift x z) = fun z : ℂ ↦ x * betaKernel (x - 1) z :=
        funext (betaShift_eq_mul_betaKernel_sub_one hx0)
      rw [heq, iteratedDeriv_const_mul_field]
      ring
    rw [h_rhs] at h_scaled
    exact h_scaled.congr_fun fun k ↦ (h_term k).symm

/-- **Corollary `\ref{Cor2.1}` (`\eqref{e:15}`)** (`tsum` form). -/
theorem tsum_betaShift_binom_series {x : ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hx_re : -(m : ℝ) < x.re) (hx_ne : ∀ k : ℕ, x + 1 ≠ -(k : ℂ)) :
    (∑' k : ℕ, (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m *
        Complex.gammaChoose x ((k : ℂ) + 1)) =
      (-1 : ℂ) ^ m / (m.factorial : ℂ) * iteratedDeriv m (fun z : ℂ ↦ betaShift x z) 1 :=
  (hasSum_betaShift_binom_series hm hx_re hx_ne).tsum_eq

/-- Summability of the `Cor2.1` series on `-(m : ℝ) < x.re`, `x ∉ ℤ_{≤ -1}`. -/
theorem summable_betaShift_binom_series {x : ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hx_re : -(m : ℝ) < x.re) (hx_ne : ∀ k : ℕ, x + 1 ≠ -(k : ℂ)) :
    Summable (fun k : ℕ ↦ (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m *
      Complex.gammaChoose x ((k : ℂ) + 1)) :=
  (hasSum_betaShift_binom_series hm hx_re hx_ne).summable

/-! ### Term-by-term `x`-differentiation of `Theorem 2.5` and `Cor 2.1` -/

private theorem isClosed_negNat : IsClosed ({-(m : ℂ) | m : ℕ}) := by
  rw [isClosed_iff_nhds]
  intro z hz
  by_contra hnz
  obtain ⟨N, hN⟩ := exists_nat_gt (‖z‖ + 1)
  have hfin : ({-(m : ℂ) | m : ℕ} ∩ Metric.ball z 1).Finite := by
    refine Set.Finite.subset ((Finset.range N).finite_toSet.image fun m : ℕ ↦ -(m : ℂ)) ?_
    rintro w ⟨⟨m, rfl⟩, hw⟩
    rw [Set.mem_image]
    refine ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
    have h1 : ‖-(m : ℂ)‖ - ‖z‖ ≤ dist (-(m : ℂ)) z := by
      rw [dist_eq_norm]; exact norm_sub_norm_le _ _
    have h2 : dist (-(m : ℂ)) z < 1 := by simpa [Metric.mem_ball] using hw
    have h3 : (m : ℝ) < N := by rw [norm_neg, Complex.norm_natCast] at h1; linarith
    exact_mod_cast h3
  have hmem : z ∈ closure ({-(m : ℂ) | m : ℕ} ∩ Metric.ball z 1) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨w, hwU, hwm⟩ := hz (U ∩ Metric.ball z 1)
      (Filter.inter_mem hU (Metric.ball_mem_nhds z one_pos))
    exact ⟨w, hwU.1, hwm, hwU.2⟩
  rw [hfin.isClosed.closure_eq] at hmem
  exact hnz hmem.1

private theorem isOpen_nonpole_add_one : IsOpen {t : ℂ | ∀ m : ℕ, t + 1 ≠ -(m : ℂ)} := by
  have heq' : {t : ℂ | ∀ m : ℕ, t + 1 ≠ -(m : ℂ)} =
      (fun t : ℂ ↦ t + 1) ⁻¹' ({-(m : ℂ) | m : ℕ})ᶜ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, not_exists]
    constructor <;> intro h m hm <;> exact h m hm.symm
  rw [heq']
  exact isClosed_negNat.isOpen_compl.preimage (continuous_id.add continuous_const)

/-- Derivative of `x ↦ (descPochhammer ℂ k).eval x / k!` at `x ∉ ℤ_{≤ -1}` in digamma form:
`((descPochhammer ℂ k).eval x / k!) * (digamma (x + 1) - digamma (x - k + 1))` when
`x - k + 1 ∉ -ℕ`, or more generally for `x ∉ ℤ_{≤ -1}` using
`Complex.Gamma (x + 1) * invGamma (x - k + 1)`:
`deriv (fun t ↦ (descPochhammer ℂ k).eval t / k!) x =`
`  (Complex.Gamma (x + 1) * Complex.digamma (x + 1) * invGamma (x - k + 1) +`
`   Complex.Gamma (x + 1) * deriv invGamma (x - k + 1)) / k!`!
Notice how this handles BOTH `x - k + 1 ∉ -ℕ`
(giving `Complex.gammaChoose x k * (ψ(x+1) - ψ(x-k+1))`)
AND `x - k + 1 = -(j : ℂ)` (when `x = n ∈ ℕ` and `k ≥ n + 1`, giving
`n! * (-1)^j * j! / k!`) in ONE unified `HasDerivAt` lemma! -/
theorem hasDerivAt_descPochhammer_div_factorial_eq_gamma_invGamma
    {x : ℂ} (hx_ne : ∀ m : ℕ, x + 1 ≠ -(m : ℂ)) (k : ℕ) :
    HasDerivAt (fun t : ℂ ↦ (descPochhammer ℂ k).eval t / (k.factorial : ℂ))
      ((Complex.Gamma (x + 1) * Complex.digamma (x + 1) * invGamma (x - (k : ℂ) + 1) +
        Complex.Gamma (x + 1) * deriv invGamma (x - (k : ℂ) + 1)) / (k.factorial : ℂ)) x := by
  have hx_add_ne : ∀ m : ℕ, (x + 1) + (m : ℂ) ≠ 0 := fun m hm ↦
    hx_ne m (by linear_combination hm)
  have hG_diff : DifferentiableAt ℂ Complex.Gamma (x + 1) := Complex.differentiableAt_Gamma _ hx_ne
  have hG_ne : Complex.Gamma (x + 1) ≠ 0 := Complex.Gamma_ne_zero hx_ne
  have hG_deriv : deriv Complex.Gamma (x + 1) =
      Complex.Gamma (x + 1) * Complex.digamma (x + 1) := by
    rw [Complex.digamma_def, logDeriv_apply]
    field_simp [hG_ne]
  have h1 : HasDerivAt (fun t : ℂ ↦ Complex.Gamma (t + 1))
      (Complex.Gamma (x + 1) * Complex.digamma (x + 1)) x := by
    have hc := (hG_diff.hasDerivAt).comp x ((hasDerivAt_id' x).add_const (1 : ℂ))
    dsimp [Function.comp_def] at hc
    rw [mul_one, hG_deriv] at hc
    exact hc
  have h2 : HasDerivAt (fun t : ℂ ↦ invGamma (t - (k : ℂ) + 1))
      (deriv invGamma (x - (k : ℂ) + 1)) x := by
    have hi := (analyticAt_invGamma (x - (k : ℂ) + 1)).differentiableAt.hasDerivAt
    have hlin : HasDerivAt (fun t : ℂ ↦ t - (k : ℂ) + 1) 1 x :=
      ((hasDerivAt_id' x).sub_const (k : ℂ)).add_const (1 : ℂ)
    have hc := hi.comp x hlin
    dsimp [Function.comp_def] at hc
    rwa [mul_one] at hc
  have hprod := (h1.mul h2).div_const (k.factorial : ℂ)
  have heq : (fun t : ℂ ↦ Complex.Gamma (t + 1) * invGamma (t - (k : ℂ) + 1) / (k.factorial : ℂ))
      =ᶠ[𝓝 x] fun t : ℂ ↦ (descPochhammer ℂ k).eval t / (k.factorial : ℂ) := by
    filter_upwards [isOpen_nonpole_add_one.mem_nhds hx_ne] with t ht
    rw [← gammaChoose_natCast_right t k ht, Complex.gammaChoose_def, invGamma_def,
      show Complex.Gamma ((k : ℂ) + 1) = (k.factorial : ℂ) by
        simpa using Complex.Gamma_nat_eq_factorial k]
    ring
  exact hprod.congr_of_eventuallyEq heq.symm

/-- `HasDerivAt` for `x ↦ Complex.gammaChoose x k` at any non-pole `x ∉ ℤ_{≤ -1}` in terms of
`Gamma (x + 1)`, `digamma (x + 1)`, `invGamma (x - k + 1)`, and `deriv invGamma (x - k + 1)`. -/
theorem hasDerivAt_gammaChoose {x : ℂ} (hx_ne : ∀ m : ℕ, x + 1 ≠ -(m : ℂ)) (k : ℕ) :
    HasDerivAt (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ))
      ((Complex.Gamma (x + 1) * Complex.digamma (x + 1) * invGamma (x - (k : ℂ) + 1) +
        Complex.Gamma (x + 1) * deriv invGamma (x - (k : ℂ) + 1)) / (k.factorial : ℂ)) x := by
  have h := hasDerivAt_descPochhammer_div_factorial_eq_gamma_invGamma hx_ne k
  have hev : (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) =ᶠ[𝓝 x]
      fun t : ℂ ↦ (descPochhammer ℂ k).eval t / (k.factorial : ℂ) := by
    filter_upwards [isOpen_nonpole_add_one.mem_nhds hx_ne] with t ht
    exact gammaChoose_natCast_right t k ht
  exact h.congr_of_eventuallyEq hev

/-- Evaluation of `deriv (fun t ↦ Complex.gammaChoose t k) x` when `x - k + 1 ∉ -ℕ`:
equals `Complex.gammaChoose x k * (digamma (x + 1) - digamma (x - k + 1))`. -/
theorem deriv_gammaChoose_of_nonpole {x : ℂ} (hx_ne : ∀ m : ℕ, x + 1 ≠ -(m : ℂ))
    {k : ℕ} (hxk_ne : ∀ m : ℕ, x - (k : ℂ) + 1 ≠ -(m : ℂ)) :
    deriv (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) x =
      Complex.gammaChoose x (k : ℂ) *
        (Complex.digamma (x + 1) - Complex.digamma (x - (k : ℂ) + 1)) := by
  rw [(hasDerivAt_gammaChoose hx_ne k).deriv]
  have hG_diff : DifferentiableAt ℂ Complex.Gamma (x - (k : ℂ) + 1) :=
    Complex.differentiableAt_Gamma _ hxk_ne
  have hG_ne : Complex.Gamma (x - (k : ℂ) + 1) ≠ 0 := Complex.Gamma_ne_zero hxk_ne
  have hinv : deriv invGamma (x - (k : ℂ) + 1) =
      -(Complex.digamma (x - (k : ℂ) + 1)) / Complex.Gamma (x - (k : ℂ) + 1) := by
    have hd := (hG_diff.hasDerivAt.inv hG_ne)
    change HasDerivAt (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) _ (x - (k : ℂ) + 1) at hd
    have heq_inv : invGamma = fun w : ℂ ↦ (Complex.Gamma w)⁻¹ := funext invGamma_def
    rw [heq_inv, hd.deriv, Complex.digamma_def, logDeriv_apply]
    field_simp [hG_ne]
  rw [hinv, invGamma_def, Complex.gammaChoose_def,
    show Complex.Gamma ((k : ℂ) + 1) = (k.factorial : ℂ) by
      simpa using Complex.Gamma_nat_eq_factorial k]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hG_ne, hfac]
  ring

/-- Evaluation of `deriv (fun t ↦ Complex.gammaChoose t (n + 1 + j)) (n : ℂ)` at `x = n : ℕ`
in the tail `k = n + 1 + j`:
equals `(-1)^j / ((j + 1) * (n + j + 1).choose (j + 1))`. -/
theorem deriv_gammaChoose_nat_tail (n j : ℕ) :
    deriv (fun t : ℂ ↦ Complex.gammaChoose t (((n + 1 + j : ℕ) : ℂ))) (n : ℂ) =
      (-1 : ℂ) ^ j / ((((j + 1 : ℕ) : ℂ) * ((n + (j + 1)).choose (j + 1) : ℂ))) := by
  have hx_ne : ∀ m : ℕ, (n : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  rw [(hasDerivAt_gammaChoose hx_ne (n + 1 + j)).deriv]
  have hsub : (n : ℂ) - ((n + 1 + j : ℕ) : ℂ) + 1 = -(j : ℂ) := by push_cast; ring
  rw [hsub]
  have hinv0 : invGamma (-(j : ℂ)) = 0 := by
    rw [invGamma_def, Complex.Gamma_neg_nat_eq_zero j, inv_zero]
  have hinv_d : deriv invGamma (-(j : ℂ)) = (-1 : ℂ) ^ j * (j.factorial : ℂ) := by
    have heq_inv : invGamma = fun w : ℂ ↦ (Complex.Gamma w)⁻¹ := funext invGamma_def
    rw [heq_inv, (Complex.hasDerivAt_inv_Gamma_neg_nat j).deriv]
  have hGn : Complex.Gamma ((n : ℂ) + 1) = (n.factorial : ℂ) := Complex.Gamma_nat_eq_factorial n
  rw [hinv0, hinv_d, hGn, mul_zero, zero_add]
  have hch : (j + 1) * (n + (j + 1)).choose (j + 1) * n.factorial * j.factorial =
      (n + 1 + j).factorial * 1 := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : j + 1 ≤ n + (j + 1))
    rw [show n + (j + 1) - (j + 1) = n by omega] at h1
    have h2 : (j + 1) * ((n + (j + 1)).choose (j + 1) * (j + 1).factorial * n.factorial) =
        (j + 1) * (n + (j + 1)).factorial := by rw [h1]
    rw [Nat.factorial_succ j] at h2
    have h3 : (n + (j + 1)).factorial = (n + 1 + j).factorial := by
      rw [show n + (j + 1) = n + 1 + j by omega]
    nlinarith
  have hne1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hne2 : ((n + (j + 1)).choose (j + 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hne3 : ((n + 1 + j).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch_c : (((j + 1 : ℕ) : ℂ) * ((n + (j + 1)).choose (j + 1) : ℂ)) *
      ((n.factorial : ℂ) * (j.factorial : ℂ)) = ((n + 1 + j).factorial : ℂ) := by
    exact_mod_cast (by simpa [mul_assoc] using hch)
  rw [div_eq_div_iff hne3 (mul_ne_zero hne1 hne2)]
  calc (n.factorial : ℂ) * ((-1 : ℂ) ^ j * (j.factorial : ℂ)) *
        (((j + 1 : ℕ) : ℂ) * ((n + (j + 1)).choose (j + 1) : ℂ))
      = (-1 : ℂ) ^ j * ((((j + 1 : ℕ) : ℂ) * ((n + (j + 1)).choose (j + 1) : ℂ)) *
          ((n.factorial : ℂ) * (j.factorial : ℂ))) := by ring
    _ = (-1 : ℂ) ^ j * ((n + 1 + j).factorial : ℂ) := by rw [hch_c]

/-! ### Higher-order $x$-differentiation of `Theorem 2.5` series (`\ref{Thm25}`, `\ref{Cor2.6}`) -/

/-- Helper theorem establishing a uniform summable bound on `Metric.ball x₀ r` for the
`Theorem 2.5` series with respect to `x`. -/
private theorem uniform_bound_descPochhammer_series_on_ball {p x₀ : ℂ} {m : ℕ}
    (hx₀_re : -(m + 1 : ℝ) < x₀.re) (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ u : ℕ → ℝ, Summable u ∧ ∀ x ∈ Metric.ball x₀ r, ∀ k : ℕ,
      ‖(-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) *
        ((descPochhammer ℂ k).eval x / (k.factorial : ℂ))‖ ≤ u k := by
  let a : ℝ := (x₀.re - (m + 1 : ℝ)) / 2
  have ha_gt : -(m + 1 : ℝ) < a := by dsimp [a]; linarith
  let r : ℝ := (x₀.re + (m + 1 : ℝ)) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have ha_ball : ∀ x ∈ Metric.closedBall x₀ r, a ≤ x.re := by
    intro x hx
    have h1 : ‖x - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have h2 : |x.re - x₀.re| ≤ ‖x - x₀‖ := Complex.abs_re_le_norm (x - x₀)
    have h3 : x₀.re - r ≤ x.re := by linarith [(abs_le.mp (h2.trans h1)).1]
    dsimp [a, r] at h3 ⊢
    linarith
  obtain ⟨C, _, hC_bd⟩ := norm_descPochhammer_div_factorial_le_on_closedBall x₀ hr.le ha_ball
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * ‖p‖ + 2)
  let K1 : ℕ := max K 1
  have hK1 : 2 * ‖p‖ + 2 < (K1 : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast le_max_left K 1)
  have hpk_pos : ∀ k : ℕ, 0 < ‖p + (k : ℂ)‖ := fun k ↦ norm_pos_iff.mpr (hp k)
  let u : ℕ → ℝ := fun k ↦
    if k < K1 then C * ((k : ℝ) + 1) ^ (-(a + 1)) / ‖p + (k : ℂ)‖ ^ (m + 1)
    else C * (2 ^ (m + 1) : ℝ) * ((k : ℝ) + 1) ^ (-(a + (m : ℝ) + 2))
  have hu_sum : Summable u := by
    have htail_sum : Summable (fun k : ℕ ↦
        C * (2 ^ (m + 1) : ℝ) * ((k : ℝ) + 1) ^ (-(a + (m : ℝ) + 2))) := by
      refine Summable.mul_left _ ?_
      have hs := (Real.summable_one_div_nat_add_rpow 1 (a + (m : ℝ) + 2)).mpr (by linarith)
      refine hs.congr fun k ↦ ?_
      rw [one_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
        Real.rpow_neg (by positivity)]
    refine htail_sum.congr_atTop ?_
    filter_upwards [Filter.eventually_ge_atTop K1] with k hk
    dsimp [u]
    simp only [not_lt.mpr hk, ↓reduceIte]
  refine ⟨r, hr, u, hu_sum, fun x hx k ↦ ?_⟩
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow]
  have hbin := hC_bd x (Metric.ball_subset_closedBall hx) k
  by_cases hk : k < K1
  · dsimp only [u]
    simp only [hk, ↓reduceIte]
    have hp_pos : 0 < ‖p + (k : ℂ)‖ ^ (m + 1) := pow_pos (hpk_pos k) (m + 1)
    calc (1 : ℝ) / ‖p + (k : ℂ)‖ ^ (m + 1) * ‖(descPochhammer ℂ k).eval x / (k.factorial : ℂ)‖
        = ‖(descPochhammer ℂ k).eval x / (k.factorial : ℂ)‖ / ‖p + (k : ℂ)‖ ^ (m + 1) := by ring
      _ ≤ C * ((k : ℝ) + 1) ^ (-(a + 1)) / ‖p + (k : ℂ)‖ ^ (m + 1) := by gcongr
  · push Not at hk
    dsimp only [u]
    simp only [not_lt.mpr hk, ↓reduceIte]
    have hk_ge : (K1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpk_ge : ((k : ℝ) + 1) / 2 ≤ ‖p + (k : ℂ)‖ := by
      have h1 : (k : ℝ) - ‖p‖ ≤ ‖p + (k : ℂ)‖ := by
        have := norm_sub_norm_le (k : ℂ) (-p)
        simpa [Complex.norm_natCast, sub_neg_eq_add, add_comm] using this
      linarith
    have hpk_half : (0 : ℝ) < ((k : ℝ) + 1) / 2 := by positivity
    have hpow_ge : (((k : ℝ) + 1) / 2) ^ (m + 1) ≤ ‖p + (k : ℂ)‖ ^ (m + 1) := by gcongr
    have hinv : (‖p + (k : ℂ)‖ ^ (m + 1))⁻¹ ≤ ((((k : ℝ) + 1) / 2) ^ (m + 1))⁻¹ :=
      inv_anti₀ (pow_pos hpk_half (m + 1)) hpow_ge
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc (1 : ℝ) / ‖p + (k : ℂ)‖ ^ (m + 1) * ‖(descPochhammer ℂ k).eval x / (k.factorial : ℂ)‖
        = ‖(descPochhammer ℂ k).eval x / (k.factorial : ℂ)‖ *
            (‖p + (k : ℂ)‖ ^ (m + 1))⁻¹ := by ring
      _ ≤ (C * ((k : ℝ) + 1) ^ (-(a + 1))) * ((((k : ℝ) + 1) / 2) ^ (m + 1))⁻¹ := by gcongr
      _ = C * (2 ^ (m + 1) : ℝ) * (((k : ℝ) + 1) ^ (-(a + 1)) *
            (((k : ℝ) + 1) ^ (m + 1))⁻¹) := by
          rw [div_pow, inv_div]; ring
      _ = C * (2 ^ (m + 1) : ℝ) * ((k : ℝ) + 1) ^ (-(a + (m : ℝ) + 2)) := by
          congr 1
          rw [← Real.rpow_natCast ((k : ℝ) + 1) (m + 1), ← Real.rpow_neg hk1_pos.le,
            ← Real.rpow_add hk1_pos]
          congr 1
          push_cast; ring

/-- Master $r$-fold term-by-term $x$-differentiation of Theorem `\ref{Theorem2.5}`:
for all `r m : ℕ`, `-(m + 1 : ℝ) < x.re`, `x ∉ ℤ_{≤ -1}`, `p ∉ -ℕ`:
`∑' k, (-1)^k / (p + k)^{m+1} * iteratedDeriv r (fun t ↦ Complex.gammaChoose t k) x =`
`  (-1)^m / m! * betaMixedDerivShift r m x p`. -/
theorem hasSum_iteratedDeriv_betaKernel_binom_series {x p : ℂ} (r m : ℕ)
    (hx_re : -(m + 1 : ℝ) < x.re) (hx_ne : ∀ k : ℕ, x + 1 ≠ -(k : ℂ))
    (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) *
        iteratedDeriv r (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) x)
      ((-1 : ℂ) ^ m / (m.factorial : ℂ) * betaMixedDerivShift r m x p) := by
  obtain ⟨r0, hr0, u, hu, hbd⟩ := uniform_bound_descPochhammer_series_on_ball hx_re hp
  have hp_ne : ∀ k : ℕ, p ≠ -(k : ℂ) := fun k h ↦ hp k (by linear_combination h)
  have hopen_nonpole := isOpen_nonpole_add_one
  have hopen_re : IsOpen {t : ℂ | -(m + 1 : ℝ) < t.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨r1, hr1, hr1_sub⟩ := Metric.isOpen_iff.mp (hopen_nonpole.inter hopen_re) x ⟨hx_ne, hx_re⟩
  let ρ : ℝ := min r0 r1
  have hρ : 0 < ρ := lt_min hr0 hr1
  let F : ℕ → ℂ → ℂ := fun k t ↦
    (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) * ((descPochhammer ℂ k).eval t / (k.factorial : ℂ))
  have hF_diff : ∀ k : ℕ, DifferentiableOn ℂ (F k) (Metric.ball x ρ) := by
    intro k
    have hff : Differentiable ℂ (fun t : ℂ ↦ (descPochhammer ℂ k).eval t) := by
      have heq : (fun t : ℂ ↦ (descPochhammer ℂ k).eval t) =
          fun t : ℂ ↦ ∏ j ∈ Finset.range k, (t - (j : ℂ)) :=
        funext fun t ↦ descPochhammer_eval_eq_prod_range k t
      rw [heq]
      intro z
      exact (Finset.analyticAt_fun_prod _ fun j _ ↦ analyticAt_id.sub analyticAt_const)
        |>.differentiableAt
    exact ((differentiable_const _).mul (hff.div_const _)).differentiableOn
  have hF_le : ∀ k : ℕ, ∀ t ∈ Metric.ball x ρ, ‖F k t‖ ≤ u k := fun k t ht ↦
    hbd t (Metric.ball_subset_ball (min_le_left _ _) ht) k
  have hsum_d := hasSum_iteratedDeriv_of_summable_norm_on_ball (F := F) hρ hu hF_diff hF_le r
  have h_nhds : (fun t : ℂ ↦ ∑' k : ℕ, F k t) =ᶠ[𝓝 x]
      fun t : ℂ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) *
        iteratedDeriv m (fun w : ℂ ↦ betaKernel t w) p := by
    filter_upwards [Metric.ball_mem_nhds x hρ] with t ht
    have hmem := hr1_sub (Metric.ball_subset_ball (min_le_right _ _) ht)
    calc (∑' k : ℕ, F k t)
        = ∑' k : ℕ, (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) * Complex.gammaChoose t (k : ℂ) :=
          tsum_congr fun k ↦ by dsimp [F]; rw [gammaChoose_natCast_right t k hmem.1]
      _ = (-1 : ℂ) ^ m / (m.factorial : ℂ) * iteratedDeriv m (fun w : ℂ ↦ betaKernel t w) p :=
          tsum_betaKernel_binom_series hmem.2 hmem.1 hp
  rw [h_nhds.iteratedDeriv_eq r, iteratedDeriv_const_mul_field, ← betaMixedDerivShift_def] at hsum_d
  refine hsum_d.congr_fun fun k ↦ ?_
  have hev_k : F k =ᶠ[𝓝 x]
      fun t : ℂ ↦ (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) * Complex.gammaChoose t (k : ℂ) := by
    filter_upwards [hopen_nonpole.mem_nhds hx_ne] with t ht
    dsimp [F]
    rw [gammaChoose_natCast_right t k ht]
  rw [hev_k.iteratedDeriv_eq r, iteratedDeriv_const_mul_field]

/-! ### Identity `\eqref{Thm2-1-pf3-cf}` and Theorem `\ref{Thm25}` (`\eqref{Thm25-eq}`) -/

/-- The regular extension of `z ↦ Complex.digamma z / Complex.Gamma z` everywhere on `ℂ`
is `-deriv invGamma z`: at non-nonpositive-integers `z` it equals `digamma z / Gamma z`,
and at `-(k : ℂ)` it equals `lim_{w → -k} ψ(w) / Γ(w) = (-1)^{k-1} k!`. -/
theorem neg_deriv_invGamma_eq_digamma_div_gamma {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    -deriv invGamma z = Complex.digamma z / Complex.Gamma z := by
  have hG_diff : DifferentiableAt ℂ Complex.Gamma z := Complex.differentiableAt_Gamma z hz
  have hG_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hz
  have hd := hG_diff.hasDerivAt.inv hG_ne
  change HasDerivAt (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) _ z at hd
  have heq_inv : invGamma = fun w : ℂ ↦ (Complex.Gamma w)⁻¹ := funext invGamma_def
  rw [heq_inv, hd.deriv, Complex.digamma_def, logDeriv_apply]
  field_simp [hG_ne]

/-- At `z = -(k : ℂ)`, `-deriv invGamma (-(k : ℂ)) = (-1)^{k+1} k!` (matching `LemB-eq1`). -/
theorem neg_deriv_invGamma_neg_nat (k : ℕ) :
    -deriv invGamma (-(k : ℂ)) = -((-1 : ℂ) ^ k * (k.factorial : ℂ)) := by
  have heq_inv : invGamma = fun w : ℂ ↦ (Complex.Gamma w)⁻¹ := funext invGamma_def
  rw [heq_inv, (Complex.hasDerivAt_inv_Gamma_neg_nat k).deriv]

/-- Relation between `deriv (fun t ↦ Complex.gammaChoose t k) n` and
`(harmonic n - harmonic (n - k))` for `k ≤ n`. -/
theorem deriv_gammaChoose_nat_head {n k : ℕ} (hk : k ≤ n) :
    deriv (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) (n : ℂ) =
      (n.choose k : ℂ) * ((harmonic n : ℂ) - (harmonic (n - k) : ℂ)) := by
  have hx_ne : ∀ m : ℕ, (n : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  have hxk_ne : ∀ m : ℕ, (n : ℂ) - (k : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have heq : (n : ℂ) - (k : ℂ) + 1 = ((n - k : ℕ) : ℂ) + 1 := by
      rw [Nat.cast_sub hk]
    rw [heq] at hm
    have := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) (n - k), Nat.cast_nonneg (α := ℝ) m]
  rw [deriv_gammaChoose_of_nonpole hx_ne hxk_ne, Complex.gammaChoose_natCast,
    show (n : ℂ) - (k : ℂ) + 1 = ((n - k : ℕ) : ℂ) + 1 by rw [Nat.cast_sub hk],
    Complex.digamma_nat_add_one n, Complex.digamma_nat_add_one (n - k)]
  ring

/-- Helper bound on `(k + 2)^{-(a + 1)} ≤ C_a * (k + 1)^{-(a + 1)}`:
for `k : ℕ`, `(k + 1 : ℝ) ≤ (k + 2 : ℝ) ≤ 2 * (k + 1 : ℝ)`. -/
private theorem uniform_bound_betaShift_series_on_ball {x₀ : ℂ} {m : ℕ}
    (hx₀_re : -(m : ℝ) < x₀.re) :
    ∃ r : ℝ, 0 < r ∧ ∃ u : ℕ → ℝ, Summable u ∧ ∀ x ∈ Metric.ball x₀ r, ∀ k : ℕ,
      ‖(-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m *
        ((descPochhammer ℂ (k + 1)).eval x / ((k + 1).factorial : ℂ))‖ ≤ u k := by
  let a : ℝ := (x₀.re - (m : ℝ)) / 2
  have ha_gt : -(m : ℝ) < a := by dsimp [a]; linarith
  let r : ℝ := (x₀.re + (m : ℝ)) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have ha_ball : ∀ x ∈ Metric.closedBall x₀ r, a ≤ x.re := by
    intro x hx
    have h1 : ‖x - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have h2 : |x.re - x₀.re| ≤ ‖x - x₀‖ := Complex.abs_re_le_norm (x - x₀)
    have h3 : x₀.re - r ≤ x.re := by linarith [(abs_le.mp (h2.trans h1)).1]
    dsimp [a, r] at h3 ⊢
    linarith
  obtain ⟨C, _, hC_bd⟩ := norm_descPochhammer_div_factorial_le_on_closedBall x₀ hr.le ha_ball
  let K : ℝ := C * (2 : ℝ) ^ |a + 1|
  let u : ℕ → ℝ := fun k ↦ K * ((k : ℝ) + 1) ^ (-(a + (m : ℝ) + 1))
  have hu_sum : Summable u := by
    refine Summable.mul_left K ?_
    have hs := (Real.summable_one_div_nat_add_rpow 1 (a + (m : ℝ) + 1)).mpr (by linarith)
    refine hs.congr fun k ↦ ?_
    rw [one_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
      Real.rpow_neg (by positivity)]
  refine ⟨r, hr, u, hu_sum, fun x hx k ↦ ?_⟩
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div]
  have hnorm_k1 : ‖((k : ℂ) + 1) ^ m‖ = ((k : ℝ) + 1) ^ m := by
    have hk1 : (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [norm_pow, hk1, Complex.norm_of_nonneg (by positivity)]
  rw [hnorm_k1]
  have hbin := hC_bd x (Metric.ball_subset_closedBall hx) (k + 1)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
  have hpow_cmp : (((k + 1 : ℕ) : ℝ) + 1) ^ (-(a + 1)) ≤
      (2 : ℝ) ^ |a + 1| * ((k : ℝ) + 1) ^ (-(a + 1)) := by
    rcases le_or_gt 0 (a + 1) with ha_pos | ha_neg
    · have hle : ((k : ℝ) + 1) ≤ (((k + 1 : ℕ) : ℝ) + 1) := by push_cast; linarith
      have h1 : (((k + 1 : ℕ) : ℝ) + 1) ^ (-(a + 1)) ≤ ((k : ℝ) + 1) ^ (-(a + 1)) :=
        Real.rpow_le_rpow_of_nonpos hk1_pos hle (by linarith)
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ |a + 1| := Real.one_le_rpow (by norm_num) (abs_nonneg _)
      have hk_rpow_nonneg : 0 ≤ ((k : ℝ) + 1) ^ (-(a + 1)) := by positivity
      calc (((k + 1 : ℕ) : ℝ) + 1) ^ (-(a + 1))
          ≤ 1 * ((k : ℝ) + 1) ^ (-(a + 1)) := by simpa using h1
        _ ≤ (2 : ℝ) ^ |a + 1| * ((k : ℝ) + 1) ^ (-(a + 1)) := by gcongr
    · have hneg_pos : 0 < -(a + 1) := by linarith
      have hle : (((k + 1 : ℕ) : ℝ) + 1) ≤ 2 * ((k : ℝ) + 1) := by push_cast; linarith
      have h1 : (((k + 1 : ℕ) : ℝ) + 1) ^ (-(a + 1)) ≤ (2 * ((k : ℝ) + 1)) ^ (-(a + 1)) :=
        Real.rpow_le_rpow hk2_pos.le hle hneg_pos.le
      rw [Real.mul_rpow (by norm_num) hk1_pos.le] at h1
      rw [abs_of_neg ha_neg]
      exact h1
  have hterm_le : ‖(descPochhammer ℂ (k + 1)).eval x / ((k + 1).factorial : ℂ)‖ ≤
      K * ((k : ℝ) + 1) ^ (-(a + 1)) :=
    hbin.trans (by
      calc C * (((k + 1 : ℕ) : ℝ) + 1) ^ (-(a + 1))
          ≤ C * ((2 : ℝ) ^ |a + 1| * ((k : ℝ) + 1) ^ (-(a + 1))) := by gcongr
        _ = K * ((k : ℝ) + 1) ^ (-(a + 1)) := by dsimp [K]; ring)
  calc (((k : ℝ) + 1) ^ m)⁻¹ *
        ‖(descPochhammer ℂ (k + 1)).eval x / ((k + 1).factorial : ℂ)‖
      ≤ (((k : ℝ) + 1) ^ m)⁻¹ * (K * ((k : ℝ) + 1) ^ (-(a + 1))) := by gcongr
    _ = K * (((k : ℝ) + 1) ^ (-(a + 1)) * (((k : ℝ) + 1) ^ m)⁻¹) := by ring
    _ = K * ((k : ℝ) + 1) ^ (-(a + (m : ℝ) + 1)) := by
        congr 1
        rw [← Real.rpow_natCast ((k : ℝ) + 1) m, ← Real.rpow_neg hk1_pos.le,
          ← Real.rpow_add hk1_pos]
        congr 1
        ring

/-- Master `r`-fold term-by-term `x`-differentiation of Corollary `\ref{Cor2.1}` (`\eqref{e:15}`):
for `m ≥ 1`, `r : ℕ`, `-(m : ℝ) < x.re`, and `x ∉ ℤ_{≤ -1}`,
`∑' k, (-1)^k / (k + 1)^m * iteratedDeriv r (fun t ↦ Complex.gammaChoose t (k + 1)) x =`
`  (-1)^m / m! * betaMixedDeriv r m x 1`. -/
theorem hasSum_iteratedDeriv_betaShift_binom_series {x : ℂ} (r m : ℕ) (hm : 1 ≤ m)
    (hx_re : -(m : ℝ) < x.re) (hx_ne : ∀ k : ℕ, x + 1 ≠ -(k : ℂ)) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m *
        iteratedDeriv r (fun t : ℂ ↦ Complex.gammaChoose t ((k : ℂ) + 1)) x)
      ((-1 : ℂ) ^ m / (m.factorial : ℂ) * betaMixedDeriv r m x 1) := by
  obtain ⟨r0, hr0, u, hu, hbd⟩ := uniform_bound_betaShift_series_on_ball hx_re
  have hopen_nonpole := isOpen_nonpole_add_one
  have hopen_re : IsOpen {t : ℂ | -(m : ℝ) < t.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨r1, hr1, hr1_sub⟩ := Metric.isOpen_iff.mp (hopen_nonpole.inter hopen_re) x ⟨hx_ne, hx_re⟩
  let ρ : ℝ := min r0 r1
  have hρ : 0 < ρ := lt_min hr0 hr1
  let F : ℕ → ℂ → ℂ := fun k t ↦
    (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m *
      ((descPochhammer ℂ (k + 1)).eval t / ((k + 1).factorial : ℂ))
  have hF_diff : ∀ k : ℕ, DifferentiableOn ℂ (F k) (Metric.ball x ρ) := by
    intro k
    have hff : Differentiable ℂ (fun t : ℂ ↦ (descPochhammer ℂ (k + 1)).eval t) := by
      have heq : (fun t : ℂ ↦ (descPochhammer ℂ (k + 1)).eval t) =
          fun t : ℂ ↦ ∏ j ∈ Finset.range (k + 1), (t - (j : ℂ)) :=
        funext fun t ↦ descPochhammer_eval_eq_prod_range (k + 1) t
      rw [heq]
      intro z
      exact (Finset.analyticAt_fun_prod _ fun j _ ↦ analyticAt_id.sub analyticAt_const)
        |>.differentiableAt
    exact ((differentiable_const _).mul (hff.div_const _)).differentiableOn
  have hF_le : ∀ k : ℕ, ∀ t ∈ Metric.ball x ρ, ‖F k t‖ ≤ u k := fun k t ht ↦
    hbd t (Metric.ball_subset_ball (min_le_left _ _) ht) k
  have hsum_d := hasSum_iteratedDeriv_of_summable_norm_on_ball (F := F) hρ hu hF_diff hF_le r
  have h_nhds : (fun t : ℂ ↦ ∑' k : ℕ, F k t) =ᶠ[𝓝 x]
      fun t : ℂ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) *
        iteratedDeriv m (fun w : ℂ ↦ betaShift t w) 1 := by
    filter_upwards [Metric.ball_mem_nhds x hρ] with t ht
    have hmem := hr1_sub (Metric.ball_subset_ball (min_le_right _ _) ht)
    calc (∑' k : ℕ, F k t)
        = ∑' k : ℕ, (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m *
            Complex.gammaChoose t ((k : ℂ) + 1) := by
          refine tsum_congr fun k ↦ ?_
          dsimp [F]
          have hk1 : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
          rw [hk1, gammaChoose_natCast_right t (k + 1) hmem.1]
      _ = (-1 : ℂ) ^ m / (m.factorial : ℂ) * iteratedDeriv m (fun w : ℂ ↦ betaShift t w) 1 :=
          tsum_betaShift_binom_series hm hmem.2 hmem.1
  rw [h_nhds.iteratedDeriv_eq r, iteratedDeriv_const_mul_field, ← betaMixedDeriv_def] at hsum_d
  refine hsum_d.congr_fun fun k ↦ ?_
  have hev_k : F k =ᶠ[𝓝 x]
      fun t : ℂ ↦ (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m * Complex.gammaChoose t ((k : ℂ) + 1) := by
    filter_upwards [hopen_nonpole.mem_nhds hx_ne] with t ht
    dsimp [F]
    have hk1 : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hk1, gammaChoose_natCast_right t (k + 1) ht]
  rw [hev_k.iteratedDeriv_eq r, iteratedDeriv_const_mul_field]

/-- Special case `r = 1` of `hasSum_iteratedDeriv_betaShift_binom_series` at `x = n : ℕ`:
gives `dp(x)-b` and `\eqref{Thm25-eq}`! -/
theorem hasSum_deriv_betaShift_binom_nat (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ n / ((((n + k + 1 : ℕ) : ℂ) ^ (m + 1) *
        ((n + k).choose k : ℂ))))
      ((-1 : ℂ) ^ m / (m.factorial : ℂ) * betaMixedDeriv 1 m (n : ℂ) 1 -
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) / (k : ℂ) ^ m * (n.choose k : ℂ) *
          ((harmonic n : ℂ) - (harmonic (n - k) : ℂ))) := by
  have hx_re : -(m : ℝ) < ((n : ℂ)).re := by
    rw [Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) n, show (1 : ℝ) ≤ m by exact_mod_cast hm]
  have hx_ne : ∀ k : ℕ, (n : ℂ) + 1 ≠ -(k : ℂ) := fun k h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
  have h1 := hasSum_iteratedDeriv_betaShift_binom_series (x := (n : ℂ)) 1 m hm hx_re hx_ne
  simp only [iteratedDeriv_one] at h1
  have hsplit := (hasSum_nat_add_iff' n).mpr h1
  have hhead : (∑ k ∈ Finset.range n, (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m *
        deriv (fun t : ℂ ↦ Complex.gammaChoose t ((k : ℂ) + 1)) (n : ℂ)) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) / (k : ℂ) ^ m * (n.choose k : ℂ) *
        ((harmonic n : ℂ) - (harmonic (n - k) : ℂ)) := by
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega), by
        rw [Finset.mem_Icc] at hk; omega⟩)
      (fun k hk ↦ ?_)
    rw [Finset.mem_range] at hk
    have hk_cast : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hk_cast, deriv_gammaChoose_nat_head (show k + 1 ≤ n by omega)]
    simp only [Nat.add_sub_cancel]
    ring
  rw [hhead] at hsplit
  refine hsplit.congr_fun fun k ↦ ?_
  have hidx : ((k + n : ℕ) : ℂ) + 1 = ((n + 1 + k : ℕ) : ℂ) := by push_cast; ring
  have hidx_cast : (-1 : ℂ) ^ (k + n) / (((k + n : ℕ) : ℂ) + 1) ^ m *
      deriv (fun t : ℂ ↦ Complex.gammaChoose t ((k + n : ℕ) + 1)) (n : ℂ) =
      (-1 : ℂ) ^ n / ((((n + k + 1 : ℕ) : ℂ) ^ (m + 1) * ((n + k).choose k : ℂ))) := by
    rw [hidx, deriv_gammaChoose_nat_tail n k]
    have hch : (k + 1) * (n + (k + 1)).choose (k + 1) = (n + k + 1) * (n + k).choose k := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ n + (k + 1))
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n + k)
      rw [show n + (k + 1) - (k + 1) = n by omega] at h1
      rw [show n + k - k = n by omega] at h2
      have hfac_n : 0 < n.factorial := Nat.factorial_pos n
      have hfac_k : 0 < k.factorial := Nat.factorial_pos k
      have h3 : ((k + 1) * (n + (k + 1)).choose (k + 1)) * (k.factorial * n.factorial) =
          ((n + k + 1) * (n + k).choose k) * (k.factorial * n.factorial) := by
        calc ((k + 1) * (n + (k + 1)).choose (k + 1)) * (k.factorial * n.factorial)
            = (n + (k + 1)).choose (k + 1) * ((k + 1) * k.factorial) * n.factorial := by ring
          _ = (n + (k + 1)).choose (k + 1) * (k + 1).factorial * n.factorial := by
              rw [Nat.factorial_succ k]
          _ = (n + (k + 1)).factorial := h1
          _ = (n + k + 1) * (n + k).factorial := by
              rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ (n + k)]
          _ = (n + k + 1) * ((n + k).choose k * k.factorial * n.factorial) := by rw [← h2]
          _ = ((n + k + 1) * (n + k).choose k) * (k.factorial * n.factorial) := by ring
      exact Nat.eq_of_mul_eq_mul_right (by positivity) h3
    have hch_c : (((k + 1 : ℕ) : ℂ) * ((n + (k + 1)).choose (k + 1) : ℂ)) =
        ((n + k + 1 : ℕ) : ℂ) * ((n + k).choose k : ℂ) := by
      exact_mod_cast hch
    rw [hch_c]
    have hsign : (-1 : ℂ) ^ (k + n) * (-1 : ℂ) ^ k = (-1 : ℂ) ^ n := by
      rw [← pow_add, show k + n + k = n + 2 * k by omega, pow_add, pow_mul]
      norm_num
    have hpow_eq : ((n + 1 + k : ℕ) : ℂ) ^ m * ((n + k + 1 : ℕ) : ℂ) =
        ((n + k + 1 : ℕ) : ℂ) ^ (m + 1) := by
      rw [show n + 1 + k = n + k + 1 by omega, pow_succ]
    calc (-1 : ℂ) ^ (k + n) / ((n + 1 + k : ℕ) : ℂ) ^ m *
          ((-1 : ℂ) ^ k / (((n + k + 1 : ℕ) : ℂ) * ((n + k).choose k : ℂ)))
        = ((-1 : ℂ) ^ (k + n) * (-1 : ℂ) ^ k) /
            ((((n + 1 + k : ℕ) : ℂ) ^ m * ((n + k + 1 : ℕ) : ℂ)) * ((n + k).choose k : ℂ)) := by
          ring
      _ = (-1 : ℂ) ^ n / ((((n + k + 1 : ℕ) : ℂ) ^ (m + 1) * ((n + k).choose k : ℂ))) := by
          rw [hsign, hpow_eq]
  simpa [Nat.cast_add] using hidx_cast.symm

/-- **Theorem `\ref{Thm25}` (`\eqref{Thm25-eq}`)** (`m ≥ 1`, `n ≥ 1`):
$$\sum_{k=0}^{\infty} \frac{(-1)^{n-1}}{(n+k+1)^{m+1}\binom{n+k}{k}} =
\sum_{k=1}^{n}\frac{(-1)^{k-1}}{k^m}\binom{n}{k}(H_n - H_{n-k}) -
\frac{(-1)^m}{m!} \frac{\partial}{\partial x}
\left\{\frac{\partial^m}{\partial z^m}
\frac{\Gamma(x+1)\Gamma(z)}{\Gamma(z+x)}\right\}\bigg|_{x=n,\,z=1}.$$
(Also holds at `n = 0`.) -/
theorem hasSum_betaMixedDeriv_nat_one_zero (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ ((n : ℤ) - 1) / ((((n + k + 1 : ℕ) : ℂ) ^ (m + 1) *
        ((n + k).choose k : ℂ))))
      ((∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) / (k : ℂ) ^ m * (n.choose k : ℂ) *
          ((harmonic n : ℂ) - (harmonic (n - k) : ℂ))) -
        (-1 : ℂ) ^ m / (m.factorial : ℂ) * betaMixedDeriv 1 m (n : ℂ) 1) := by
  have h := (hasSum_deriv_betaShift_binom_nat n hm).neg
  have h' : HasSum (fun k : ℕ ↦ -((-1 : ℂ) ^ n / ((((n + k + 1 : ℕ) : ℂ) ^ (m + 1) *
      ((n + k).choose k : ℂ)))))
    ((∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) / (k : ℂ) ^ m * (n.choose k : ℂ) *
        ((harmonic n : ℂ) - (harmonic (n - k) : ℂ))) -
      (-1 : ℂ) ^ m / (m.factorial : ℂ) * betaMixedDeriv 1 m (n : ℂ) 1) := by
    convert h using 1
    ring
  refine h'.congr_fun fun k ↦ ?_
  have hsign : (-1 : ℂ) ^ ((n : ℤ) - 1) = -(-1 : ℂ) ^ n := by
    rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, zpow_one]
    ring
  rw [hsign]
  ring

/-- **Identity `\eqref{Thm2-1-pf3-cf}`**: for `n : ℕ` and `m ≥ 1`, the regular digamma-binomial
sum splits into the finite harmonic sum `∑_{k=1}^n (-1)^{k-1}/k^m * binom(n, k) * ψ(n - k + 1)`
plus the infinite tail `(-1)^{n+1} ∑_{k=0}^∞ 1 / ((k + n + 1)^{m+1} * binom(n + k, k))`.
Here the summand for `k ≥ 1` is written via the regular expression
`(-1)^{k-1}/k^m * (n! / k!) * (-deriv invGamma (n - k + 1))`, which equals
`(-1)^{k-1}/k^m * binom(n, k) * ψ(n - k + 1)` for `1 ≤ k ≤ n` and matches the paper's
interpretation `(n! / k!) * lim_{z → n - k + 1} (ψ(z) / Γ(z))` for `k ≥ n + 1`. -/
theorem hasSum_binom_digamma_nat (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m *
        ((n.factorial : ℂ) / ((k + 1).factorial : ℂ) *
          (-deriv invGamma ((n : ℂ) - (k : ℂ)))))
      ((∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) / (k : ℂ) ^ m * (n.choose k : ℂ) *
          ((harmonic (n - k) : ℂ) - (Real.eulerMascheroniConstant : ℂ))) +
        (-1 : ℂ) ^ (n + 1) * ∑' k : ℕ, (1 : ℂ) /
          ((((k + n + 1 : ℕ) : ℂ) ^ (m + 1) * ((n + k).choose k : ℂ)))) := by
  have h1 := hasSum_deriv_betaShift_binom_nat n hm
  have htail_sum : Summable (fun k : ℕ ↦ (1 : ℂ) /
      ((((k + n + 1 : ℕ) : ℂ) ^ (m + 1) * ((n + k).choose k : ℂ)))) := by
    have hmul := h1.summable.mul_left ((-1 : ℂ) ^ n)
    refine hmul.congr fun k ↦ ?_
    have hs : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n /
          (((n + k + 1 : ℕ) : ℂ) ^ (m + 1) * ((n + k).choose k : ℂ)))
        = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) /
            (((n + k + 1 : ℕ) : ℂ) ^ (m + 1) * ((n + k).choose k : ℂ)) := by ring
      _ = (1 : ℂ) / (((k + n + 1 : ℕ) : ℂ) ^ (m + 1) * ((n + k).choose k : ℂ)) := by
          rw [hs, show k + n + 1 = n + k + 1 by omega]
  have htail_eq : HasSum (fun k : ℕ ↦ (1 : ℂ) /
        ((((k + n + 1 : ℕ) : ℂ) ^ (m + 1) * ((n + k).choose k : ℂ))))
      (∑' k : ℕ, (1 : ℂ) / ((((k + n + 1 : ℕ) : ℂ) ^ (m + 1) * ((n + k).choose k : ℂ)))) :=
    htail_sum.hasSum
  have h_head_term : ∀ k ∈ Finset.range n,
      (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m *
        ((n.factorial : ℂ) / ((k + 1).factorial : ℂ) *
          (-deriv invGamma ((n : ℂ) - (k : ℂ)))) =
      (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m * (n.choose (k + 1) : ℂ) *
        ((harmonic (n - (k + 1)) : ℂ) - (Real.eulerMascheroniConstant : ℂ)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hnon : ∀ r : ℕ, (n : ℂ) - (k : ℂ) ≠ -(r : ℂ) := fun r hr ↦ by
      have heq : (n : ℂ) - (k : ℂ) = ((n - (k + 1) : ℕ) : ℂ) + 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast; ring
      rw [heq] at hr
      have := congrArg Complex.re hr
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) (n - (k + 1)), Nat.cast_nonneg (α := ℝ) r]
    rw [neg_deriv_invGamma_eq_digamma_div_gamma hnon]
    have heq : (n : ℂ) - (k : ℂ) = ((n - (k + 1) : ℕ) : ℂ) + 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast; ring
    rw [heq, Complex.digamma_nat_add_one (n - (k + 1)),
      Complex.Gamma_nat_eq_factorial (n - (k + 1))]
    have hfac_ch : (n.factorial : ℂ) / (((k + 1).factorial : ℂ) *
        ((n - (k + 1)).factorial : ℂ)) = (n.choose (k + 1) : ℂ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ n)
      have h1 : (n.choose (k + 1) : ℂ) * ((k + 1).factorial : ℂ) *
          ((n - (k + 1)).factorial : ℂ) = (n.factorial : ℂ) := by exact_mod_cast hnat
      have hne1 : ((k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : ((n - (k + 1)).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [div_eq_iff (mul_ne_zero hne1 hne2)]
      linear_combination h1.symm
    calc (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m *
          ((n.factorial : ℂ) / ((k + 1).factorial : ℂ) *
            (((harmonic (n - (k + 1)) : ℂ) - (Real.eulerMascheroniConstant : ℂ)) /
              ((n - (k + 1)).factorial : ℂ)))
        = (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m *
            ((n.factorial : ℂ) / (((k + 1).factorial : ℂ) * ((n - (k + 1)).factorial : ℂ))) *
            ((harmonic (n - (k + 1)) : ℂ) - (Real.eulerMascheroniConstant : ℂ)) := by ring
      _ = (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m * (n.choose (k + 1) : ℂ) *
            ((harmonic (n - (k + 1)) : ℂ) - (Real.eulerMascheroniConstant : ℂ)) := by
          rw [hfac_ch]
  have hhead_sum :
      (∑ k ∈ Finset.range n, (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m *
        ((n.factorial : ℂ) / ((k + 1).factorial : ℂ) *
          (-deriv invGamma ((n : ℂ) - (k : ℂ))))) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) / (k : ℂ) ^ m * (n.choose k : ℂ) *
        ((harmonic (n - k) : ℂ) - (Real.eulerMascheroniConstant : ℂ)) := by
    calc (∑ k ∈ Finset.range n, (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m *
            ((n.factorial : ℂ) / ((k + 1).factorial : ℂ) *
              (-deriv invGamma ((n : ℂ) - (k : ℂ)))))
        = ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m * (n.choose (k + 1) : ℂ) *
            ((harmonic (n - (k + 1)) : ℂ) - (Real.eulerMascheroniConstant : ℂ)) :=
          Finset.sum_congr rfl fun k hk ↦ h_head_term k hk
      _ = ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) / (k : ℂ) ^ m * (n.choose k : ℂ) *
            ((harmonic (n - k) : ℂ) - (Real.eulerMascheroniConstant : ℂ)) := by
          refine Finset.sum_bij (fun k _ ↦ k + 1)
            (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
            (fun _ _ _ _ h ↦ by omega)
            (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega), by
              rw [Finset.mem_Icc] at hk; omega⟩)
            (fun k _ ↦ by simp [Nat.cast_add])
  rw [← hasSum_nat_add_iff' n]
  rw [hhead_sum]
  have htail_match : HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ (k + n) / (((k + n : ℕ) : ℂ) + 1) ^ m *
        ((n.factorial : ℂ) / ((k + n + 1).factorial : ℂ) *
          (-deriv invGamma ((n : ℂ) - ((k + n : ℕ) : ℂ)))))
      ((-1 : ℂ) ^ (n + 1) * ∑' k : ℕ, (1 : ℂ) /
        ((((k + n + 1 : ℕ) : ℂ) ^ (m + 1) * ((n + k).choose k : ℂ)))) := by
    refine (htail_eq.mul_left ((-1 : ℂ) ^ (n + 1))).congr_fun fun k ↦ ?_
    rw [show (n : ℂ) - ((k + n : ℕ) : ℂ) = -(k : ℂ) by push_cast; ring, neg_deriv_invGamma_neg_nat]
    have hch : (n.factorial : ℂ) * (k.factorial : ℂ) / ((k + n + 1).factorial : ℂ) =
        1 / (((k + n + 1 : ℕ) : ℂ) * ((n + k).choose k : ℂ)) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n + k)
      rw [show n + k - k = n by omega] at h1
      have h2 : ((n + k).choose k : ℂ) * (k.factorial : ℂ) * (n.factorial : ℂ) =
          ((n + k).factorial : ℂ) := by exact_mod_cast h1
      have hfac1 : ((k + n + 1).factorial : ℂ) =
          ((k + n + 1 : ℕ) : ℂ) * ((n + k).factorial : ℂ) := by
        rw [show k + n + 1 = (n + k) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      have hne1 : ((k + n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : ((k + n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hne3 : ((n + k).choose k : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left k n)).ne'
      rw [div_eq_div_iff hne1 (mul_ne_zero hne2 hne3), hfac1, ← h2]
      ring
    have hsign : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ (k + n) * (-1 : ℂ) ^ k) := by
      rw [pow_succ (-1 : ℂ) n, ← pow_add, show k + n + k = n + 2 * k by omega, pow_add, pow_mul]
      norm_num
    have hpow_eq : (((k + n : ℕ) : ℂ) + 1) = ((k + n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hpow_eq, hsign]
    calc (-1 : ℂ) ^ (k + n) / ((k + n + 1 : ℕ) : ℂ) ^ m *
          ((n.factorial : ℂ) / ((k + n + 1).factorial : ℂ) *
            -((-1 : ℂ) ^ k * (k.factorial : ℂ)))
        = (-1 : ℂ) ^ (k + n) / ((k + n + 1 : ℕ) : ℂ) ^ m *
            ((-((-1 : ℂ) ^ k)) *
              ((n.factorial : ℂ) * (k.factorial : ℂ) / ((k + n + 1).factorial : ℂ))) := by ring
      _ = (-1 : ℂ) ^ (k + n) / ((k + n + 1 : ℕ) : ℂ) ^ m *
            ((-((-1 : ℂ) ^ k)) *
              (1 / (((k + n + 1 : ℕ) : ℂ) * ((n + k).choose k : ℂ)))) := by rw [hch]
      _ = -((-1 : ℂ) ^ (k + n) * (-1 : ℂ) ^ k) * (1 /
            (((k + n + 1 : ℕ) : ℂ) ^ (m + 1) * ((n + k).choose k : ℂ))) := by
          rw [pow_succ]; ring
  simpa using htail_match

/-! ### Corollary `\ref{Cor2.6}` (`\eqref{Cor26-eq}`) -/

/-- Exact evaluation of `Complex.gammaChoose (-1 / 2) k = (-1)^k * (2 * k).choose k / 4^k`
(equation `\eqref{Cor36-eq-e}` / central binomial half-integer identity). -/
theorem gammaChoose_neg_one_half (k : ℕ) :
    Complex.gammaChoose (-1 / 2 : ℂ) (k : ℂ) =
      (-1 : ℂ) ^ k * ((2 * k).choose k : ℂ) / (4 : ℂ) ^ k := by
  have hk_ne : ∀ m : ℕ, ((k : ℂ) - 1 / 2) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have := congrArg Complex.re hm
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
  have h1 : Ring.choose ((k : ℂ) - 1 / 2) k = ((2 * k).choose k : ℂ) / (4 : ℂ) ^ k := by
    have hgc := Complex.gammaChoose_nat_sub_half (le_refl k)
    rw [gammaChoose_natCast_right ((k : ℂ) - 1 / 2) k hk_ne,
      descPochhammer_eval_div_factorial_eq_ringChoose] at hgc
    have h4 : (2 : ℂ) ^ (2 * k) = (4 : ℂ) ^ k := by rw [pow_mul]; norm_num
    simp only [Nat.choose_self, Nat.sub_self, Nat.cast_one, div_one, h4] at hgc
    rw [hgc]; ring
  have hx_ne : ∀ m : ℕ, (-1 / 2 : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have := congrArg Complex.re hm
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [gammaChoose_natCast_right (-1 / 2 : ℂ) k hx_ne,
    descPochhammer_eval_div_factorial_eq_ringChoose]
  have hring : Ring.choose (-1 / 2 : ℂ) k = (-1 : ℂ) ^ k * Ring.choose ((k : ℂ) - 1 / 2) k := by
    have := Ring.choose_neg_eq (1 / 2 : ℂ) k
    rw [show -(1 / 2 : ℂ) = (-1 / 2 : ℂ) by norm_num,
      show (1 / 2 : ℂ) + (k : ℂ) - 1 = (k : ℂ) - 1 / 2 by ring] at this
    exact this
  rw [hring, h1]
  ring

/-- Identity `\eqref{Cor36-eq-e}`: `Γ(1 / 2 - k) = √π * (-1)^k * 4^k * k! / (2 * k)!`
for all `k : ℕ`. -/
theorem gamma_one_half_sub_nat (k : ℕ) :
    Complex.Gamma (1 / 2 - (k : ℂ)) =
      (Real.sqrt Real.pi : ℂ) * (-1 : ℂ) ^ k * (4 : ℂ) ^ k * (k.factorial : ℂ) /
        (((2 * k).factorial : ℕ) : ℂ) := by
  have hgb := arxiv_2301_06317.gammaChoose_neg_one_half k
  rw [Complex.gammaChoose_def] at hgb
  have hadd : (-1 / 2 : ℂ) + 1 = 1 / 2 := by ring
  have hsub : (-1 / 2 : ℂ) - (k : ℂ) + 1 = 1 / 2 - (k : ℂ) := by ring
  have hGk : Complex.Gamma ((k : ℂ) + 1) = (k.factorial : ℂ) := Complex.Gamma_nat_eq_factorial k
  have hG12 : Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h2fac_ne : ((2 * k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
  have h4_ne : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hGsub_ne : Complex.Gamma (1 / 2 - (k : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm ↦ by
      have := congrArg Complex.re hm
      simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, Complex.natCast_re,
        Complex.neg_re] at this
      have : (1 : ℝ) / 2 = (k : ℝ) - (m : ℝ) := by linarith
      have : (1 : ℝ) = 2 * ((k : ℝ) - (m : ℝ)) := by linarith
      have hint : (1 : ℤ) = 2 * ((k : ℤ) - (m : ℤ)) := by exact_mod_cast this
      omega
  rw [hadd, hsub, hGk, hG12] at hgb
  have hchoose_eq : ((2 * k).choose k : ℂ) * ((k.factorial : ℂ) * (k.factorial : ℂ)) =
      ((2 * k).factorial : ℂ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
    rw [show 2 * k - k = k by omega] at hnat
    exact_mod_cast (by simpa [mul_assoc] using hnat)
  have hgb' : (Real.sqrt Real.pi : ℂ) / ((k.factorial : ℂ) * Complex.Gamma (1 / 2 - (k : ℂ))) =
      (-1 : ℂ) ^ k * ((2 * k).choose k : ℂ) / (4 : ℂ) ^ k := hgb
  rw [div_eq_div_iff (mul_ne_zero hfac_ne hGsub_ne) h4_ne] at hgb'
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [eq_div_iff h2fac_ne]
  calc Complex.Gamma (1 / 2 - (k : ℂ)) * ((2 * k).factorial : ℂ)
      = Complex.Gamma (1 / 2 - (k : ℂ)) *
          (((2 * k).choose k : ℂ) * ((k.factorial : ℂ) * (k.factorial : ℂ))) := by
        rw [hchoose_eq]
    _ = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (k.factorial : ℂ) *
          (((k.factorial : ℂ) * Complex.Gamma (1 / 2 - (k : ℂ))) *
            ((2 * k).choose k : ℂ)) := by rw [hsign]; ring
    _ = (-1 : ℂ) ^ k * (k.factorial : ℂ) *
          (((-1 : ℂ) ^ k * ((2 * k).choose k : ℂ)) *
            ((k.factorial : ℂ) * Complex.Gamma (1 / 2 - (k : ℂ)))) := by ring
    _ = (-1 : ℂ) ^ k * (k.factorial : ℂ) * ((Real.sqrt Real.pi : ℂ) * (4 : ℂ) ^ k) := by
        rw [← hgb']
    _ = (Real.sqrt Real.pi : ℂ) * (-1 : ℂ) ^ k * (4 : ℂ) ^ k * (k.factorial : ℂ) := by ring

/-- Identity `\eqref{Cor36-eq-e}` (second equation, L953): `ψ(1 / 2 - k) = ψ(1 / 2 + k)`
for all `k : ℕ`. -/
theorem digamma_one_half_sub_nat (k : ℕ) :
    Complex.digamma (1 / 2 - (k : ℂ)) = Complex.digamma (1 / 2 + (k : ℂ)) := by
  have hne : ∀ m : ℤ, (1 / 2 + (k : ℂ)) ≠ (m : ℂ) := fun m hm ↦ by
    have := congrArg Complex.re hm
    norm_num at this
    have : (1 : ℝ) = 2 * ((m : ℝ) - (k : ℝ)) := by linarith
    have hint : (1 : ℤ) = 2 * ((m : ℤ) - (k : ℤ)) := by exact_mod_cast this
    omega
  have hrefl := Complex.digamma_one_sub hne
  have h1 : 1 - (1 / 2 + (k : ℂ)) = 1 / 2 - (k : ℂ) := by ring
  have hsin : Complex.cot ((Real.pi : ℂ) * (1 / 2 + (k : ℂ))) = 0 := by
    rw [Complex.cot_eq_cos_div_sin, mul_add, mul_div_assoc', ← Complex.ofReal_natCast,
      Complex.cos_add, Complex.sin_add]
    have hcos_half : Complex.cos ((Real.pi : ℂ) / 2) = 0 := by simp
    have hsin_k : Complex.sin ((Real.pi : ℂ) * ((k : ℝ) : ℂ)) = 0 := by
      rw [mul_comm, ← Complex.ofReal_mul, ← Complex.ofReal_sin, Real.sin_nat_mul_pi]
      simp
    have hcos_k : Complex.cos ((Real.pi : ℂ) * ((k : ℝ) : ℂ)) = (-1 : ℂ) ^ k := by
      rw [mul_comm, ← Complex.ofReal_mul, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
      push_cast; rfl
    rw [mul_one, hcos_half, hsin_k, hcos_k]
    ring_nf
  rw [h1, hsin, mul_zero, add_zero] at hrefl
  exact hrefl

/-- Identity `\eqref{Cor36-eq-d}` (L949):
`ψ(1 / 2) - ψ(1 / 2 - k) = H_k - 2 * H_{2k}` for all `k : ℕ`. -/
theorem digamma_one_half_sub_digamma_one_half_sub_nat (k : ℕ) :
    Complex.digamma (1 / 2 : ℂ) - Complex.digamma (1 / 2 - (k : ℂ)) =
      (harmonic k : ℂ) - 2 * (harmonic (2 * k) : ℂ) := by
  rw [digamma_one_half_sub_nat k, add_comm (1 / 2 : ℂ) (k : ℂ)]
  have hdup := Complex.digamma_two_mul (s := (k : ℂ) + 1 / 2) fun m hm ↦ by
    have heq : 2 * ((k : ℂ) + 1 / 2) = (((2 * k + 1 : ℕ) : ℂ)) := by push_cast; ring
    rw [heq] at hm
    have := congrArg Complex.re hm
    rw [Complex.natCast_re, Complex.neg_re, Complex.natCast_re] at this
    push_cast at this
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
  have heq : 2 * ((k : ℂ) + 1 / 2) = ((2 * k : ℕ) : ℂ) + 1 := by push_cast; ring
  have heq2 : ((k : ℂ) + 1 / 2) + 1 / 2 = (k : ℂ) + 1 := by ring
  rw [heq, heq2, Complex.digamma_nat_add_one (2 * k), Complex.digamma_nat_add_one k] at hdup
  rw [Complex.digamma_one_half]
  linear_combination 2 * hdup

/-- Evaluation of `deriv (fun t ↦ Complex.gammaChoose t k) (-1 / 2)` for all `k : ℕ`:
`(-1)^k * (2k).choose k / 4^k * (harmonic k - 2 * harmonic (2 * k))`. -/
theorem deriv_gammaChoose_neg_one_half (k : ℕ) :
    deriv (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) (-1 / 2 : ℂ) =
      (-1 : ℂ) ^ k * ((2 * k).choose k : ℂ) / (4 : ℂ) ^ k *
        ((harmonic k : ℂ) - 2 * (harmonic (2 * k) : ℂ)) := by
  have hx_ne : ∀ m : ℕ, (-1 / 2 : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have := congrArg Complex.re hm
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hxk_ne : ∀ m : ℕ, (-1 / 2 : ℂ) - (k : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have := congrArg Complex.re hm
    norm_num at this
    have : (1 : ℝ) / 2 = (k : ℝ) - (m : ℝ) := by linarith
    have : (1 : ℝ) = 2 * ((k : ℝ) - (m : ℝ)) := by linarith
    have hint : (1 : ℤ) = 2 * ((k : ℤ) - (m : ℤ)) := by exact_mod_cast this
    omega
  rw [deriv_gammaChoose_of_nonpole hx_ne hxk_ne, arxiv_2301_06317.gammaChoose_neg_one_half k,
    show (-1 / 2 : ℂ) + 1 = 1 / 2 by ring,
    show (-1 / 2 : ℂ) - (k : ℂ) + 1 = 1 / 2 - (k : ℂ) by ring,
    digamma_one_half_sub_digamma_one_half_sub_nat k]

/-- Exact derivative of `x ↦ betaKernel x s` at `x = -1 / 2` for `s ≠ (1 - 2k)/2` (`k ≥ 1`):
`deriv (fun t ↦ betaKernel t s) (-1 / 2) =`
`  √π * Γ(s) / Γ(s + 1/2) * (ψ(1/2) - ψ(s + 1/2))`. -/
private theorem deriv_fst_betaKernel_neg_one_half {s : ℂ}
    (hs_half : ∀ k : ℕ, 1 ≤ k → s ≠ (1 - 2 * (k : ℂ)) / 2) :
    deriv (fun t : ℂ ↦ betaKernel t s) (-1 / 2 : ℂ) =
      (Real.sqrt Real.pi : ℂ) * Complex.Gamma s / Complex.Gamma (s + 1 / 2) *
        (Complex.digamma (1 / 2 : ℂ) - Complex.digamma (s + 1 / 2)) := by
  have hx_ne : ∀ m : ℕ, (-1 / 2 : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have := congrArg Complex.re hm
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs12_ne : ∀ m : ℕ, s + 1 / 2 ≠ -(m : ℂ) := fun m hm ↦ by
    rcases m with _ | m
    · have h0 := hs_half 1 (le_refl 1)
      apply h0; push_cast at hm ⊢; linear_combination hm
    · have hk := hs_half (m + 2) (by omega)
      apply hk; push_cast at hm ⊢; linear_combination hm
  have h1 : HasDerivAt (fun t : ℂ ↦ Complex.Gamma (t + 1))
      (Complex.Gamma (1 / 2 : ℂ) * Complex.digamma (1 / 2 : ℂ)) (-1 / 2 : ℂ) := by
    have hGd := (Complex.differentiableAt_Gamma _ hx_ne).hasDerivAt
    have hGne := Complex.Gamma_ne_zero hx_ne
    have hG12_ne : Complex.Gamma (1 / 2 : ℂ) ≠ 0 := by
      simpa [show (-1 / 2 : ℂ) + 1 = 1 / 2 by ring] using hGne
    have hdg : deriv Complex.Gamma ((-1 / 2 : ℂ) + 1) =
        Complex.Gamma (1 / 2 : ℂ) * Complex.digamma (1 / 2 : ℂ) := by
      rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by ring, Complex.digamma_def, logDeriv_apply,
        mul_div_cancel₀ _ hG12_ne]
    have hc := hGd.comp (-1 / 2 : ℂ) ((hasDerivAt_id' _).add_const (1 : ℂ))
    dsimp [Function.comp_def] at hc
    rwa [mul_one, hdg] at hc
  have h2 : HasDerivAt (fun t : ℂ ↦ Complex.Gamma (t + s + 1))
      (Complex.Gamma (s + 1 / 2) * Complex.digamma (s + 1 / 2)) (-1 / 2 : ℂ) := by
    have heq_arg : (-1 / 2 : ℂ) + s + 1 = s + 1 / 2 := by ring
    have hne' : ∀ m : ℕ, (-1 / 2 : ℂ) + s + 1 ≠ -(m : ℂ) := fun m hm ↦
      hs12_ne m (by linear_combination -heq_arg + hm)
    have hGd := (Complex.differentiableAt_Gamma _ hne').hasDerivAt
    have hGne := Complex.Gamma_ne_zero hs12_ne
    have hdg : deriv Complex.Gamma ((-1 / 2 : ℂ) + s + 1) =
        Complex.Gamma (s + 1 / 2) * Complex.digamma (s + 1 / 2) := by
      rw [heq_arg, Complex.digamma_def, logDeriv_apply, mul_div_cancel₀ _ hGne]
    have hlin : HasDerivAt (fun t : ℂ ↦ t + s + 1) 1 (-1 / 2 : ℂ) :=
      ((hasDerivAt_id' _).add_const s).add_const (1 : ℂ)
    have hc := hGd.comp (-1 / 2 : ℂ) hlin
    dsimp [Function.comp_def] at hc
    rwa [mul_one, hdg] at hc
  have hG_s12_ne : Complex.Gamma (s + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero hs12_ne
  have hG_s12_ne' : Complex.Gamma ((-1 / 2 : ℂ) + s + 1) ≠ 0 := by
    rwa [show (-1 / 2 : ℂ) + s + 1 = s + 1 / 2 by ring]
  have hdiv := (h1.mul_const (Complex.Gamma s)).fun_div h2 hG_s12_ne'
  have heq_f : (fun t : ℂ ↦ betaKernel t s) =
      fun t : ℂ ↦ Complex.Gamma (t + 1) * Complex.Gamma s / Complex.Gamma (t + s + 1) :=
    funext fun t ↦ betaKernel_def t s
  rw [heq_f, hdiv.deriv]
  have hG12 : Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by ring,
    show (-1 / 2 : ℂ) + s + 1 = s + 1 / 2 by ring, hG12]
  field_simp [hG_s12_ne]

/-- **Corollary `\ref{Cor2.6}` (`\eqref{Cor26-eq}`)** (series form):
For $m \in \mathbb{N}$ and $p \in \mathbb{C} \setminus (\mathbb{Z}_{\le 0} \cup
\{\frac{1 - 2k}{2} : k \ge 1\})$,
$$\sum_{k=0}^{\infty} \frac{(H_k - 2H_{2k})\binom{2k}{k}}{4^k(p+k)^{m+1}} =
\frac{\sqrt{\pi}\,(-1)^m}{m!} \frac{d^m}{ds^m}
\left[\frac{\Gamma(s)}{\Gamma(s+\tfrac{1}{2})}
\left\{\psi\left(\tfrac{1}{2}\right)-\psi\left(s+\tfrac{1}{2}\right)\right\}\right]
\Bigg|_{s=p}.$$
(Note: the $k = 0$ term is identically $0$ since $H_0 - 2H_0 = 0$.) -/
theorem hasSum_central_binom_harmonic_series {p : ℂ} (m : ℕ)
    (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0)
    (hp_half : ∀ k : ℕ, 1 ≤ k → p ≠ (1 - 2 * (k : ℂ)) / 2) :
    HasSum (fun k : ℕ ↦ ((harmonic k : ℂ) - 2 * (harmonic (2 * k) : ℂ)) *
        ((2 * k).choose k : ℂ) / ((4 : ℂ) ^ k * (p + (k : ℂ)) ^ (m + 1)))
      ((Real.sqrt Real.pi : ℂ) * (-1 : ℂ) ^ m / (m.factorial : ℂ) *
        iteratedDeriv m (fun s : ℂ ↦ Complex.Gamma s / Complex.Gamma (s + 1 / 2) *
          (Complex.digamma (1 / 2 : ℂ) - Complex.digamma (s + 1 / 2))) p) := by
  have hx_re : -(m + 1 : ℝ) < (-1 / 2 : ℂ).re := by norm_num; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hx_ne : ∀ k : ℕ, (-1 / 2 : ℂ) + 1 ≠ -(k : ℂ) := fun k h ↦ by
    have := congrArg Complex.re h
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 := hasSum_iteratedDeriv_betaKernel_binom_series (x := (-1 / 2 : ℂ)) 1 m hx_re hx_ne hp
  simp only [iteratedDeriv_one] at h1
  have hp_ne : ∀ k : ℕ, p ≠ -(k : ℂ) := fun k h ↦ hp k (by linear_combination h)
  have hcomm : betaMixedDerivShift 1 m (-1 / 2 : ℂ) p =
      iteratedDeriv m (fun s : ℂ ↦ deriv (fun t : ℂ ↦ betaKernel t s) (-1 / 2 : ℂ)) p := by
    rw [betaMixedDerivShift_def, betaKernel_iteratedDeriv_comm hx_ne hp_ne 1 m]
    congr 1
    ext s
    rw [iteratedDeriv_one]
  have hopen_s : IsOpen {s : ℂ | (∀ k : ℕ, s ≠ -(k : ℂ)) ∧
      (∀ k : ℕ, 1 ≤ k → s ≠ (1 - 2 * (k : ℂ)) / 2)} := by
    have hS1 : IsOpen {s : ℂ | ∀ k : ℕ, s ≠ -(k : ℂ)} := by
      have heq : {s : ℂ | ∀ k : ℕ, s ≠ -(k : ℂ)} = ({-(k : ℂ) | k : ℕ})ᶜ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists]
        constructor <;> intro h k hk <;> exact h k hk.symm
      rw [heq]; exact isClosed_negNat.isOpen_compl
    have hS2 : IsOpen {s : ℂ | ∀ k : ℕ, 1 ≤ k → s ≠ (1 - 2 * (k : ℂ)) / 2} := by
      have heq : {s : ℂ | ∀ k : ℕ, 1 ≤ k → s ≠ (1 - 2 * (k : ℂ)) / 2} =
          (fun s : ℂ ↦ s + 1 / 2) ⁻¹' ({-(k : ℂ) | k : ℕ})ᶜ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, not_exists]
        constructor
        · intro h k hk
          rcases k with _ | k
          · exact h 1 (le_refl 1) (by push_cast at hk ⊢; linear_combination -hk)
          · exact h (k + 2) (by omega) (by push_cast at hk ⊢; linear_combination -hk)
        · intro h k hk heqs
          rcases k with _ | _ | k
          · omega
          · exact h 0 (by push_cast at heqs ⊢; linear_combination -heqs)
          · exact h (k + 1) (by push_cast at heqs ⊢; linear_combination -heqs)
      rw [heq]
      exact isClosed_negNat.isOpen_compl.preimage (continuous_id.add continuous_const)
    exact hS1.inter hS2
  have hev_s : (fun s : ℂ ↦ deriv (fun t : ℂ ↦ betaKernel t s) (-1 / 2 : ℂ)) =ᶠ[𝓝 p]
      fun s : ℂ ↦ (Real.sqrt Real.pi : ℂ) * (Complex.Gamma s / Complex.Gamma (s + 1 / 2) *
        (Complex.digamma (1 / 2 : ℂ) - Complex.digamma (s + 1 / 2))) := by
    filter_upwards [hopen_s.mem_nhds ⟨hp_ne, hp_half⟩] with s ⟨_, hs2⟩
    rw [deriv_fst_betaKernel_neg_one_half hs2]
    ring
  rw [hcomm, hev_s.iteratedDeriv_eq m, iteratedDeriv_const_mul_field] at h1
  have h_rhs : (-1 : ℂ) ^ m / (m.factorial : ℂ) *
      ((Real.sqrt Real.pi : ℂ) *
        iteratedDeriv m (fun s : ℂ ↦ Complex.Gamma s / Complex.Gamma (s + 1 / 2) *
          (Complex.digamma (1 / 2 : ℂ) - Complex.digamma (s + 1 / 2))) p) =
    (Real.sqrt Real.pi : ℂ) * (-1 : ℂ) ^ m / (m.factorial : ℂ) *
      iteratedDeriv m (fun s : ℂ ↦ Complex.Gamma s / Complex.Gamma (s + 1 / 2) *
        (Complex.digamma (1 / 2 : ℂ) - Complex.digamma (s + 1 / 2))) p := by ring
  rw [h_rhs] at h1
  refine h1.congr_fun fun k ↦ ?_
  rw [deriv_gammaChoose_neg_one_half k]
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have h4 : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hpk : (p + (k : ℂ)) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (hp k)
  field_simp [h4, hpk]
  linear_combination (((harmonic k : ℂ) - 2 * (harmonic (2 * k) : ℂ)) *
    ((2 * k).choose k : ℂ)) * hsign.symm

/-- **Corollary `\ref{Cor2.6}` (`\eqref{Cor26-eq}`)** (`tsum` form). -/
theorem tsum_central_binom_harmonic_series {p : ℂ} (m : ℕ)
    (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0)
    (hp_half : ∀ k : ℕ, 1 ≤ k → p ≠ (1 - 2 * (k : ℂ)) / 2) :
    (∑' k : ℕ, ((harmonic k : ℂ) - 2 * (harmonic (2 * k) : ℂ)) *
        ((2 * k).choose k : ℂ) / ((4 : ℂ) ^ k * (p + (k : ℂ)) ^ (m + 1))) =
      (Real.sqrt Real.pi : ℂ) * (-1 : ℂ) ^ m / (m.factorial : ℂ) *
        iteratedDeriv m (fun s : ℂ ↦ Complex.Gamma s / Complex.Gamma (s + 1 / 2) *
          (Complex.digamma (1 / 2 : ℂ) - Complex.digamma (s + 1 / 2))) p :=
  (hasSum_central_binom_harmonic_series m hp hp_half).tsum_eq

end

end Papers.arxiv_2301_06317

