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
public import PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2301_06317.Preliminaries
public import TauCeti.Analysis.Analytic.IteratedDeriv
public import TauCeti.Analysis.SpecialFunctions.Gamma.Order
public import TauCeti.Geometry.Manifold.Connected
public import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Beta-Binomial Generating Series, Analyticity, and Mixed Partial Derivatives

Formalizes the analyticity and mixed-partial-derivative symmetry of `betaKernel` and `betaShift`,
uniform polynomial-decay bounds for complex binomial coefficients, higher-order term-by-term
holomorphic differentiation, and Theorem `Theorem2.5` (`\eqref{e:25}`) of Batir and Choi,
*Four types of variant Euler harmonic sums* (`arXiv:2301.06317v1`).

## Main declarations

* `Papers.arxiv_2301_06317.betaKernel_analyticAt_uncurry`,
  `Papers.arxiv_2301_06317.betaShift_analyticAt_uncurry`,
  `Papers.arxiv_2301_06317.betaKernel_iteratedDeriv_comm`,
  `Papers.arxiv_2301_06317.betaShift_iteratedDeriv_comm`: joint analyticity and symmetry of
  mixed iterated derivatives for `betaKernel` and `betaShift`.
* `Papers.arxiv_2301_06317.gammaChoose_natCast_right`,
  `Papers.arxiv_2301_06317.norm_descPochhammer_div_factorial_le_on_closedBall`,
  `Papers.arxiv_2301_06317.norm_gammaChoose_le_on_closedBall`: `descPochhammer` bridge and
  uniform decay bounds on closed balls for falling factorials and `Complex.gammaChoose`.
* `Papers.arxiv_2301_06317.hasSum_iteratedDeriv_of_summable_norm_on_ball`: higher-order
  term-by-term complex differentiation of uniformly dominated series on open balls.
* `Papers.arxiv_2301_06317.betaKernel_eq_betaIntegral`,
  `Papers.arxiv_2301_06317.summable_betaKernel_binom_series`,
  `Papers.arxiv_2301_06317.analyticOnNhd_betaKernel_binom_series_snd`,
  `Papers.arxiv_2301_06317.hasSum_betaKernel_binom_series`,
  `Papers.arxiv_2301_06317.tsum_betaKernel_binom_series`: integral bridge `\eqref{beta}`
  and Theorem `\ref{Theorem2.5}` (`\eqref{e:25}`) for all $m \ge 0$,
  $p \in \mathbb{C} \setminus \mathbb{Z}_{\le 0}$, and
  $x \in \mathbb{C} \setminus \mathbb{Z}_{\le -1}$ with $\mathrm{Re}(x) > -(m + 1)$.

## Source correspondence

* `main.tex` (`arXiv:2301.06317v1`):
  - Section 1, `\eqref{beta}`: `betaKernel_eq_betaIntegral`.
  - Section 3, `\ref{Theorem2.5}` (`\eqref{e:25}`):
    `hasSum_betaKernel_binom_series`, `tsum_betaKernel_binom_series`.

## Formalization notes

* `\ref{Theorem2.5}` (`\eqref{e:25}`): requires $-(m + 1) < \mathrm{Re}(x)$ (diverges for
  $\mathrm{Re}(x) \le -(m + 1)$); also holds at $m = 0$ for $-1 < \mathrm{Re}(x)$.
  See `Papers/arxiv_2301_06317/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2301_06317

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Nat ContDiff BigOperators

/-! ### Joint analyticity and mixed partial derivative symmetry -/

/-- The shifted Beta kernel `betaKernel` as an uncurried function is complex analytic at `(x, s)`
whenever `x + 1 ∉ ℤ_{≤ 0}` and `s ∉ ℤ_{≤ 0}`. -/
theorem betaKernel_analyticAt_uncurry {x s : ℂ} (hx : ∀ k : ℕ, x + 1 ≠ -(k : ℂ))
    (hs : ∀ k : ℕ, s ≠ -(k : ℂ)) :
    AnalyticAt ℂ (Function.uncurry betaKernel) (x, s) := by
  have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ Complex.Gamma (q.1 + 1)) (x, s) :=
    AnalyticAt.comp (Complex.analyticAt_Gamma hx) (analyticAt_fst.add analyticAt_const)
  have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ Complex.Gamma q.2) (x, s) :=
    AnalyticAt.comp (Complex.analyticAt_Gamma hs) analyticAt_snd
  have h3 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ invGamma (q.1 + q.2 + 1)) (x, s) :=
    AnalyticAt.comp (analyticAt_invGamma _)
      ((analyticAt_fst.add analyticAt_snd).add analyticAt_const)
  have heq : Function.uncurry betaKernel =
      fun q : ℂ × ℂ ↦ Complex.Gamma (q.1 + 1) * Complex.Gamma q.2 * invGamma (q.1 + q.2 + 1) := by
    ext ⟨a, b⟩
    simp only [Function.uncurry_apply_pair, betaKernel_def, invGamma_def, div_eq_mul_inv]
  rw [heq]
  exact (h1.mul h2).mul h3

/-- The unshifted Beta ratio `betaShift` as an uncurried function is complex analytic at `(x, z)`
whenever `x + 1 ∉ ℤ_{≤ 0}` and `z ∉ ℤ_{≤ 0}`. -/
theorem betaShift_analyticAt_uncurry {x z : ℂ} (hx : ∀ k : ℕ, x + 1 ≠ -(k : ℂ))
    (hz : ∀ k : ℕ, z ≠ -(k : ℂ)) :
    AnalyticAt ℂ (Function.uncurry betaShift) (x, z) := by
  have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ Complex.Gamma (q.1 + 1)) (x, z) :=
    AnalyticAt.comp (Complex.analyticAt_Gamma hx) (analyticAt_fst.add analyticAt_const)
  have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ Complex.Gamma q.2) (x, z) :=
    AnalyticAt.comp (Complex.analyticAt_Gamma hz) analyticAt_snd
  have h3 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ invGamma (q.2 + q.1)) (x, z) :=
    AnalyticAt.comp (analyticAt_invGamma _) (analyticAt_snd.add analyticAt_fst)
  have heq : Function.uncurry betaShift =
      fun q : ℂ × ℂ ↦ Complex.Gamma (q.1 + 1) * Complex.Gamma q.2 * invGamma (q.2 + q.1) := by
    ext ⟨a, b⟩
    simp only [Function.uncurry_apply_pair, betaShift_def, invGamma_def, div_eq_mul_inv]
  rw [heq]
  exact (h1.mul h2).mul h3

/-- Auxiliary lemma: if `f : ℂ × ℂ → ℂ` is jointly analytic at `p`, then
`deriv (fun t ↦ deriv (fun w ↦ f (t, w)) p.2) p.1 =
deriv (fun w ↦ deriv (fun t ↦ f (t, w)) p.1) p.2`. -/
private theorem analyticAt_deriv_swap {f : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hf : AnalyticAt ℂ f p) :
    deriv (fun t : ℂ ↦ deriv (fun w : ℂ ↦ f (t, w)) p.2) p.1 =
      deriv (fun w : ℂ ↦ deriv (fun t : ℂ ↦ f (t, w)) p.1) p.2 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℂ f) p hf
  have h1 : (fun t : ℂ ↦ deriv (fun w : ℂ ↦ f (t, w)) p.2) =ᶠ[𝓝 p.1]
      fun t : ℂ ↦ fderiv ℂ f (t, p.2) (0, 1) := by
    have hp : (fun t : ℂ ↦ (t, p.2)) ⁻¹' Metric.ball p r ∈ 𝓝 p.1 :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds p hr)
    filter_upwards [hp] with t ht
    have hft : AnalyticAt ℂ f (t, p.2) := hball ht
    have hp2 : HasDerivAt (fun w : ℂ ↦ (t, w)) ((0 : ℂ), (1 : ℂ)) p.2 :=
      HasDerivAtFilter.prodMk (hasDerivAt_const p.2 t) (hasDerivAt_id' p.2)
    have hd : HasDerivAt (fun w : ℂ ↦ f (t, w)) (fderiv ℂ f (t, p.2) (0, 1)) p.2 :=
      hft.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2 hp2
    exact hd.deriv
  have h2 : (fun w : ℂ ↦ deriv (fun t : ℂ ↦ f (t, w)) p.1) =ᶠ[𝓝 p.2]
      fun w : ℂ ↦ fderiv ℂ f (p.1, w) (1, 0) := by
    have hp : (fun w : ℂ ↦ (p.1, w)) ⁻¹' Metric.ball p r ∈ 𝓝 p.2 :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds p hr)
    filter_upwards [hp] with w hw
    have hfw : AnalyticAt ℂ f (p.1, w) := hball hw
    have hp1 : HasDerivAt (fun t : ℂ ↦ (t, w)) ((1 : ℂ), (0 : ℂ)) p.1 :=
      HasDerivAtFilter.prodMk (hasDerivAt_id' p.1) (hasDerivAt_const p.1 w)
    have hd : HasDerivAt (fun t : ℂ ↦ f (t, w)) (fderiv ℂ f (p.1, w) (1, 0)) p.1 :=
      hfw.differentiableAt.hasFDerivAt.comp_hasDerivAt p.1 hp1
    exact hd.deriv
  rw [h1.deriv_eq, h2.deriv_eq]
  have hdf : AnalyticAt ℂ (fderiv ℂ f) p := hf.fderiv
  have hd_left : HasDerivAt (fun t : ℂ ↦ fderiv ℂ f (t, p.2) (0, 1))
      (fderiv ℂ (fderiv ℂ f) p (1, 0) (0, 1)) p.1 := by
    have hp1 : HasDerivAt (fun t : ℂ ↦ (t, p.2)) ((1 : ℂ), (0 : ℂ)) p.1 :=
      HasDerivAtFilter.prodMk (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2)
    have hcomp := hdf.differentiableAt.hasFDerivAt.comp_hasDerivAt p.1 hp1
    have happ := (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).hasFDerivAt.comp_hasDerivAt p.1
      hcomp
    exact happ
  have hd_right : HasDerivAt (fun w : ℂ ↦ fderiv ℂ f (p.1, w) (1, 0))
      (fderiv ℂ (fderiv ℂ f) p (0, 1) (1, 0)) p.2 := by
    have hp2 : HasDerivAt (fun w : ℂ ↦ (p.1, w)) ((0 : ℂ), (1 : ℂ)) p.2 :=
      HasDerivAtFilter.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2)
    have hcomp := hdf.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2 hp2
    have happ := (ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).hasFDerivAt.comp_hasDerivAt p.2
      hcomp
    exact happ
  rw [hd_left.deriv, hd_right.deriv]
  exact hf.contDiffAt.of_le le_top |>.isSymmSndFDerivAt_of_omega.eq (1, 0) (0, 1)

private theorem analyticAt_deriv_fst {f : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hf : AnalyticAt ℂ f p) :
    AnalyticAt ℂ (fun q : ℂ × ℂ ↦ deriv (fun t : ℂ ↦ f (t, q.2)) q.1) p := by
  let g : ℂ × ℂ → ℂ := fun q ↦ f (q.2, q.1)
  have hg : AnalyticAt ℂ g (p.2, p.1) :=
    AnalyticAt.comp_of_eq hf (analyticAt_snd.prod analyticAt_fst) rfl
  have hdg : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ iteratedDeriv 1 (fun t : ℂ ↦ g (q.1, t)) q.2)
      (p.2, p.1) := hg.iteratedDeriv_snd 1
  have hcomp : AnalyticAt ℂ
      (fun q : ℂ × ℂ ↦ iteratedDeriv 1 (fun t : ℂ ↦ g (q.2, t)) q.1) p :=
    AnalyticAt.comp_of_eq hdg (analyticAt_snd.prod analyticAt_fst) rfl
  simpa [g, iteratedDeriv_one] using hcomp

private theorem analyticAt_deriv_snd {f : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hf : AnalyticAt ℂ f p) :
    AnalyticAt ℂ (fun q : ℂ × ℂ ↦ deriv (fun w : ℂ ↦ f (q.1, w)) q.2) p := by
  simpa only [iteratedDeriv_one] using hf.iteratedDeriv_snd 1

/-- Commutativity of a single first-coordinate derivative with `m`-fold second-coordinate
derivatives for any jointly analytic function `f : ℂ × ℂ → ℂ`. -/
private theorem analyticAt_deriv_iteratedDeriv_snd_swap {f : ℂ × ℂ → ℂ} {t s : ℂ}
    (hf : AnalyticAt ℂ f (t, s)) (m : ℕ) :
    deriv (fun u : ℂ ↦ iteratedDeriv m (fun w : ℂ ↦ f (u, w)) s) t =
      iteratedDeriv m (fun w : ℂ ↦ deriv (fun u : ℂ ↦ f (u, w)) t) s := by
  induction m generalizing f t s with
  | zero =>
    simp only [iteratedDeriv_zero]
  | succ m ih =>
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℂ f) (t, s) hf
    let df2 : ℂ × ℂ → ℂ := fun q ↦ deriv (fun w : ℂ ↦ f (q.1, w)) q.2
    have hdf2 : AnalyticAt ℂ df2 (t, s) := analyticAt_deriv_snd hf
    have h1 : deriv (fun u : ℂ ↦ iteratedDeriv (m + 1) (fun w : ℂ ↦ f (u, w)) s) t =
        deriv (fun u : ℂ ↦ iteratedDeriv m (fun w : ℂ ↦ df2 (u, w)) s) t := by
      have hev_u : (fun u : ℂ ↦ iteratedDeriv (m + 1) (fun w : ℂ ↦ f (u, w)) s) =ᶠ[𝓝 t]
          fun u : ℂ ↦ iteratedDeriv m (fun w : ℂ ↦ df2 (u, w)) s :=
        Eventually.of_forall fun u ↦ by
          dsimp only
          rw [congrFun (iteratedDeriv_succ' (n := m) (f := fun w ↦ f (u, w))) s]
      exact hev_u.deriv_eq
    have h2 : iteratedDeriv (m + 1) (fun w : ℂ ↦ deriv (fun u : ℂ ↦ f (u, w)) t) s =
        iteratedDeriv m (fun w : ℂ ↦ deriv (fun u : ℂ ↦ df2 (u, w)) t) s := by
      rw [congrFun (iteratedDeriv_succ' (n := m) (f := fun w ↦ deriv (fun u : ℂ ↦ f (u, w)) t)) s]
      have hev_w : deriv (fun w : ℂ ↦ deriv (fun u : ℂ ↦ f (u, w)) t) =ᶠ[𝓝 s]
          fun w : ℂ ↦ deriv (fun u : ℂ ↦ df2 (u, w)) t := by
        have hw_nhds : {w : ℂ | (t, w) ∈ Metric.ball (t, s) ρ} ∈ 𝓝 s :=
          (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
            (Metric.ball_mem_nhds _ hρ)
        filter_upwards [hw_nhds] with w hw
        exact (analyticAt_deriv_swap (hball hw)).symm
      exact Filter.EventuallyEq.iteratedDeriv_eq m hev_w
    rw [h1, h2]
    exact ih hdf2

/-- Symmetry of mixed iterated derivatives for any jointly analytic function `f : ℂ × ℂ → ℂ`
at `p = (x, s)`. -/
theorem analyticAt_iteratedDeriv_comm {f : ℂ × ℂ → ℂ} {x s : ℂ} (hf : AnalyticAt ℂ f (x, s))
    (r m : ℕ) :
    iteratedDeriv r (fun t : ℂ ↦ iteratedDeriv m (fun w : ℂ ↦ f (t, w)) s) x =
      iteratedDeriv m (fun w : ℂ ↦ iteratedDeriv r (fun t : ℂ ↦ f (t, w)) x) s := by
  induction r generalizing f x s m with
  | zero =>
    simp only [iteratedDeriv_zero]
  | succ r ih =>
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℂ f) (x, s) hf
    let df1 : ℂ × ℂ → ℂ := fun q ↦ deriv (fun t : ℂ ↦ f (t, q.2)) q.1
    have hdf1 : AnalyticAt ℂ df1 (x, s) := analyticAt_deriv_fst hf
    have h1 : iteratedDeriv (r + 1) (fun t : ℂ ↦ iteratedDeriv m (fun w : ℂ ↦ f (t, w)) s) x =
        iteratedDeriv r (fun t : ℂ ↦ iteratedDeriv m (fun w : ℂ ↦ df1 (t, w)) s) x := by
      rw [iteratedDeriv_succ']
      have hev_t : (fun t : ℂ ↦ deriv (fun u : ℂ ↦ iteratedDeriv m (fun w : ℂ ↦ f (u, w)) s) t)
          =ᶠ[𝓝 x] fun t : ℂ ↦ iteratedDeriv m (fun w : ℂ ↦ df1 (t, w)) s := by
        have ht_nhds : {t : ℂ | (t, s) ∈ Metric.ball (x, s) ρ} ∈ 𝓝 x :=
          (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
            (Metric.ball_mem_nhds _ hρ)
        filter_upwards [ht_nhds] with t ht
        exact analyticAt_deriv_iteratedDeriv_snd_swap (hball ht) m
      exact Filter.EventuallyEq.iteratedDeriv_eq r hev_t
    have h2 : iteratedDeriv m (fun w : ℂ ↦ iteratedDeriv (r + 1) (fun t : ℂ ↦ f (t, w)) x) s =
        iteratedDeriv m (fun w : ℂ ↦ iteratedDeriv r (fun t : ℂ ↦ df1 (t, w)) x) s := by
      have hev : (fun w : ℂ ↦ iteratedDeriv (r + 1) (fun t : ℂ ↦ f (t, w)) x) =ᶠ[𝓝 s]
          fun w : ℂ ↦ iteratedDeriv r (fun t : ℂ ↦ df1 (t, w)) x :=
        Eventually.of_forall fun w ↦ by
          dsimp only
          rw [congrFun (iteratedDeriv_succ' (n := r) (f := fun t ↦ f (t, w))) x]
      exact Filter.EventuallyEq.iteratedDeriv_eq m hev
    rw [h1, h2]
    exact ih hdf1 m

/-- Mixed iterated derivatives of `betaKernel` commute at non-pole points `(x, s)`. -/
theorem betaKernel_iteratedDeriv_comm {x s : ℂ} (hx : ∀ k : ℕ, x + 1 ≠ -(k : ℂ))
    (hs : ∀ k : ℕ, s ≠ -(k : ℂ)) (r m : ℕ) :
    iteratedDeriv r (fun t : ℂ ↦ iteratedDeriv m (fun w : ℂ ↦ betaKernel t w) s) x =
      iteratedDeriv m (fun w : ℂ ↦ iteratedDeriv r (fun t : ℂ ↦ betaKernel t w) x) s :=
  analyticAt_iteratedDeriv_comm (betaKernel_analyticAt_uncurry hx hs) r m

/-- Mixed iterated derivatives of `betaShift` commute at non-pole points `(x, z)`. -/
theorem betaShift_iteratedDeriv_comm {x z : ℂ} (hx : ∀ k : ℕ, x + 1 ≠ -(k : ℂ))
    (hz : ∀ k : ℕ, z ≠ -(k : ℂ)) (r m : ℕ) :
    iteratedDeriv r (fun t : ℂ ↦ iteratedDeriv m (fun w : ℂ ↦ betaShift t w) z) x =
      iteratedDeriv m (fun w : ℂ ↦ iteratedDeriv r (fun t : ℂ ↦ betaShift t w) x) z :=
  analyticAt_iteratedDeriv_comm (betaShift_analyticAt_uncurry hx hz) r m

/-! ### Elementary growth bounds for `Complex.gammaChoose` -/

/-- For `x ∉ ℤ_{≤ -1}` and `k : ℕ`, `Complex.gammaChoose x (k : ℂ)` equals
`(descPochhammer ℂ k).eval x / k!`. -/
theorem gammaChoose_natCast_right (x : ℂ) (k : ℕ) (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ)) :
    Complex.gammaChoose x (k : ℂ) = (descPochhammer ℂ k).eval x / (k.factorial : ℂ) := by
  rcases k with _ | k
  · simp [Complex.gammaChoose_zero_right (Complex.Gamma_ne_zero hx), descPochhammer_zero]
  by_cases hpole : ∃ m : ℕ, x - ((k + 1 : ℕ) : ℂ) + 1 = -(m : ℂ)
  · obtain ⟨m, hm⟩ := hpole
    have hmk : m < k + 1 := by
      by_contra hle
      apply hx (m - (k + 1))
      rw [Nat.cast_sub (not_lt.mp hle)]
      linear_combination hm
    have hnk : k - m < k + 1 := by omega
    have hx_eq : x = ((k - m : ℕ) : ℂ) := by
      have hc : ((k - m : ℕ) : ℂ) + (m : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) := by
        exact_mod_cast (show k - m + m + 1 = k + 1 by omega)
      linear_combination hm - hc
    rw [Complex.gammaChoose_def, hm, Complex.Gamma_neg_nat_eq_zero, mul_zero, div_zero, hx_eq,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.mpr hnk,
      Nat.cast_zero, zero_div]
  · have hnp : ∀ m : ℕ, x - ((k + 1 : ℕ) : ℂ) + 1 ≠ -(m : ℂ) := not_exists.mp hpole
    have hgamma : ∀ j : ℕ, j ≤ k + 1 →
        Complex.Gamma (x + 1) =
          (descPochhammer ℂ j).eval x * Complex.Gamma (x - (j : ℂ) + 1) := by
      intro j hj
      induction j with
      | zero => simp [descPochhammer_zero]
      | succ j ih =>
        have hne0 : x - (j : ℂ) ≠ 0 := by
          intro h0
          apply hnp (k - j)
          rw [Nat.cast_sub (Nat.le_of_lt_succ hj)]
          push_cast
          linear_combination h0
        rw [ih (Nat.le_of_succ_le hj), Complex.Gamma_add_one (x - (j : ℂ)) hne0,
          descPochhammer_succ_eval]
        push_cast
        ring_nf
    rw [Complex.gammaChoose_def, hgamma (k + 1) le_rfl, Complex.Gamma_nat_eq_factorial,
      mul_div_mul_right _ _ (Complex.Gamma_ne_zero hnp)]

/-- The falling-factorial ratio `(descPochhammer ℂ k).eval x / k!` equals `Ring.choose x k`
on `ℂ`. -/
theorem descPochhammer_eval_div_factorial_eq_ringChoose (x : ℂ) (k : ℕ) :
    (descPochhammer ℂ k).eval x / (k.factorial : ℂ) = Ring.choose x k := by
  rw [Ring.choose_eq_prod_fin_div_factorial, descPochhammer_eval_eq_prod_range]
  congr 1
  exact (Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ x - (i : ℂ)) k).symm

/-- Product-of-factors formula for `(descPochhammer ℂ k).eval x / k!`:
`(descPochhammer ℂ k).eval x / k! = (-1)^k * ∏ j ∈ Finset.range k, (1 - (x + 1) / (j + 1))`. -/
theorem descPochhammer_eval_div_factorial_eq_prod (x : ℂ) (k : ℕ) :
    (descPochhammer ℂ k).eval x / (k.factorial : ℂ) =
      (-1 : ℂ) ^ k * ∏ j ∈ Finset.range k, (1 - (x + 1) / ((j : ℂ) + 1)) := by
  rw [descPochhammer_eval_eq_prod_range]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ,
      pow_succ]
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hterm : (x - (k : ℂ)) / ((k + 1 : ℕ) : ℂ) =
        (-1 : ℂ) * (1 - (x + 1) / ((k : ℂ) + 1)) := by
      push_cast
      field_simp [hk1]
      ring
    calc (∏ i ∈ Finset.range k, (x - (i : ℂ))) * (x - (k : ℂ)) /
          (((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ))
        = (∏ i ∈ Finset.range k, (x - (i : ℂ))) / (k.factorial : ℂ) *
            ((x - (k : ℂ)) / ((k + 1 : ℕ) : ℂ)) := by ring
      _ = ((-1 : ℂ) ^ k * ∏ j ∈ Finset.range k, (1 - (x + 1) / ((j : ℂ) + 1))) *
            ((-1 : ℂ) * (1 - (x + 1) / ((k : ℂ) + 1))) := by rw [ih, hterm]
      _ = (-1 : ℂ) ^ k * (-1 : ℂ) *
            ((∏ j ∈ Finset.range k, (1 - (x + 1) / ((j : ℂ) + 1))) *
              (1 - (x + 1) / ((k : ℂ) + 1))) := by ring

/-- Pointwise bound on `‖1 - w / n‖`: for `0 < n`,
`‖1 - w / n‖ ≤ exp (-w.re / n + ‖w‖^2 / n^2)`. -/
private theorem norm_one_sub_div_le_exp {w : ℂ} {n : ℝ} (hn : 0 < n) :
    ‖1 - w / (n : ℂ)‖ ≤ Real.exp (-w.re / n + ‖w‖ ^ 2 / n ^ 2) := by
  have hn_ne : n ≠ 0 := hn.ne'
  have hz_eq : 1 - w / (n : ℂ) =
      (((1 - w.re / n : ℝ) : ℂ) + ((-w.im / n : ℝ) : ℂ) * I) := by
    apply Complex.ext <;> simp [div_eq_mul_inv]
  have hsq : ‖1 - w / (n : ℂ)‖ ^ 2 = (1 - w.re / n) ^ 2 + (-w.im / n) ^ 2 := by
    rw [hz_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hnorm_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hid : (1 - w.re / n) ^ 2 + (-w.im / n) ^ 2 =
      1 - 2 * w.re / n + ‖w‖ ^ 2 / n ^ 2 := by
    rw [← hnorm_sq]
    field_simp [hn_ne]
    ring
  have hle : 1 - 2 * w.re / n + ‖w‖ ^ 2 / n ^ 2 ≤
      Real.exp (-2 * w.re / n + 2 * ‖w‖ ^ 2 / n ^ 2) := by
    have h1 : (-2 * w.re / n + 2 * ‖w‖ ^ 2 / n ^ 2) + 1 ≤
        Real.exp (-2 * w.re / n + 2 * ‖w‖ ^ 2 / n ^ 2) :=
      Real.add_one_le_exp _
    have hpos : 0 ≤ ‖w‖ ^ 2 / n ^ 2 := by positivity
    linarith [show ‖w‖ ^ 2 / n ^ 2 ≤ 2 * (‖w‖ ^ 2 / n ^ 2) by linarith,
      show 2 * ‖w‖ ^ 2 / n ^ 2 = 2 * (‖w‖ ^ 2 / n ^ 2) by ring,
      show -2 * w.re / n = -(2 * w.re / n) by ring]
  have hsq_le : ‖1 - w / (n : ℂ)‖ ^ 2 ≤
      (Real.exp (-w.re / n + ‖w‖ ^ 2 / n ^ 2)) ^ 2 := by
    rw [hsq, hid, ← Real.exp_nat_mul]
    have hmul_eq : ((2 : ℕ) : ℝ) * (-w.re / n + ‖w‖ ^ 2 / n ^ 2) =
        -2 * w.re / n + 2 * ‖w‖ ^ 2 / n ^ 2 := by
      norm_num; ring
    rw [hmul_eq]
    exact hle
  exact le_of_sq_le_sq hsq_le (Real.exp_pos _).le

/-- Uniform polynomial-decay bound on `‖(descPochhammer ℂ k).eval x / k!‖` for `x` in any ball
`Metric.closedBall x₀ R`: if `a ≤ x.re` on the ball, then there exists `C > 0` (uniform in `x`)
such that `‖(descPochhammer ℂ k).eval x / k!‖ ≤ C * (k + 1 : ℝ) ^ (-(a + 1))` for all `k : ℕ`. -/
theorem norm_descPochhammer_div_factorial_le_on_closedBall (x₀ : ℂ) {R a : ℝ} (hR : 0 ≤ R)
    (ha : ∀ x ∈ Metric.closedBall x₀ R, a ≤ x.re) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Metric.closedBall x₀ R, ∀ k : ℕ,
      ‖(descPochhammer ℂ k).eval x / (k.factorial : ℂ)‖ ≤ C * ((k : ℝ) + 1) ^ (-(a + 1)) := by
  let M : ℝ := ‖x₀‖ + R + 1
  have hM : 0 ≤ M := by positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * M)
  let J1 : ℕ := max J 1
  have hJ1 : 1 ≤ J1 := le_max_right J 1
  have hJM : 2 * M < (J1 : ℝ) := lt_of_lt_of_le hJ (by exact_mod_cast le_max_left J 1)
  let S2 : ℝ := ∑' j : ℕ, M ^ 2 / ((j : ℝ) + 1) ^ 2
  have hS2_sum : Summable (fun j : ℕ ↦ M ^ 2 / ((j : ℝ) + 1) ^ 2) := by
    refine Summable.mul_left _ ?_
    have hs := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num : (1 : ℝ) < 2)
    refine hs.congr fun j ↦ ?_
    rw [one_div, abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
    norm_cast
  let K0 : ℝ := ∏ j ∈ Finset.range J1, (1 + M / ((j : ℝ) + 1))
  have hK0 : 1 ≤ K0 := Finset.one_le_prod₀ fun j _ ↦ by
    have : 0 ≤ M / ((j : ℝ) + 1) := by positivity
    linarith
  have ha1 : ∀ x ∈ Metric.closedBall x₀ R, ‖x + 1‖ ≤ M := by
    intro x hx
    calc ‖x + 1‖ = ‖(x - x₀) + (x₀ + 1)‖ := by ring_nf
      _ ≤ ‖x - x₀‖ + ‖x₀ + 1‖ := norm_add_le _ _
      _ ≤ R + (‖x₀‖ + 1) := by
          gcongr
          · simpa [Metric.mem_closedBall, dist_eq_norm] using hx
          · simpa using norm_add_le x₀ 1
      _ = M := by ring
  let C : ℝ := K0 * Real.exp (max (|a + 1| * (1 + Real.log (J1 : ℝ))) 0 + S2) *
    ((J1 : ℝ) + 1) ^ |a + 1|
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun x hx k ↦ ?_⟩
  rw [descPochhammer_eval_div_factorial_eq_prod, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul]
  have hnorm_prod : ‖∏ j ∈ Finset.range k, (1 - (x + 1) / ((j : ℂ) + 1))‖ =
      ∏ j ∈ Finset.range k, ‖1 - (x + 1) / ((j : ℂ) + 1)‖ := Complex.norm_prod _ _
  rw [hnorm_prod]
  have hxw : ‖x + 1‖ ≤ M := ha1 x hx
  have hre : a + 1 ≤ (x + 1).re := by simpa using add_le_add_right (ha x hx) 1
  rcases le_or_gt k J1 with hk | hk
  · have hprod_le : ∏ j ∈ Finset.range k, ‖1 - (x + 1) / ((j : ℂ) + 1)‖ ≤ K0 := by
      have hsub : Finset.range k ⊆ Finset.range J1 := Finset.range_mono hk
      have hterm : ∀ j ∈ Finset.range k, ‖1 - (x + 1) / ((j : ℂ) + 1)‖ ≤
          1 + M / ((j : ℝ) + 1) := fun j _ ↦ by
        calc ‖1 - (x + 1) / ((j : ℂ) + 1)‖
            ≤ ‖(1 : ℂ)‖ + ‖(x + 1) / ((j : ℂ) + 1)‖ := norm_sub_le _ _
          _ ≤ 1 + M / ((j : ℝ) + 1) := by
              rw [norm_one, norm_div]
              have hn : ‖((j : ℂ) + 1)‖ = (j : ℝ) + 1 := by
                have := Complex.norm_of_nonneg (show (0 : ℝ) ≤ (j : ℝ) + 1 by positivity)
                simpa using this
              rw [hn]
              gcongr
      calc ∏ j ∈ Finset.range k, ‖1 - (x + 1) / ((j : ℂ) + 1)‖
          ≤ ∏ j ∈ Finset.range k, (1 + M / ((j : ℝ) + 1)) :=
            Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) hterm
        _ ≤ ∏ j ∈ Finset.range J1, (1 + M / ((j : ℝ) + 1)) :=
            Finset.prod_le_prod_of_subset_of_one_le₀ hsub
              (fun j _ ↦ by positivity)
              (fun j _ _ ↦ by
                have : 0 ≤ M / ((j : ℝ) + 1) := by positivity
                linarith)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk1_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpow_le : ((k : ℝ) + 1) ^ (a + 1) ≤ ((J1 : ℝ) + 1) ^ |a + 1| := by
      rcases le_or_gt 0 (a + 1) with ha_pos | ha_neg
      · rw [abs_of_nonneg ha_pos]
        exact Real.rpow_le_rpow hk1_pos.le (by exact_mod_cast Nat.succ_le_succ hk) ha_pos
      · have h1 : ((k : ℝ) + 1) ^ (a + 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hk1_ge ha_neg.le
        have h2 : (1 : ℝ) ≤ ((J1 : ℝ) + 1) ^ |a + 1| :=
          Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) J1]) (abs_nonneg _)
        exact h1.trans h2
    have hexp1 : 1 ≤ Real.exp (max (|a + 1| * (1 + Real.log (J1 : ℝ))) 0 + S2) := by
      rw [Real.one_le_exp_iff]
      have : 0 ≤ S2 := tsum_nonneg fun j ↦ by positivity
      linarith [le_max_right (|a + 1| * (1 + Real.log (J1 : ℝ))) 0]
    have hprod_le2 : K0 ≤ C * ((k : ℝ) + 1) ^ (-(a + 1)) := by
      rw [Real.rpow_neg hk1_pos.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hk1_pos _)]
      dsimp only [C]
      have hK0_nonneg : 0 ≤ K0 := by linarith
      calc K0 * ((k : ℝ) + 1) ^ (a + 1)
          = (K0 * 1) * ((k : ℝ) + 1) ^ (a + 1) := by ring
        _ ≤ (K0 * Real.exp (max (|a + 1| * (1 + Real.log (J1 : ℝ))) 0 + S2)) *
              ((J1 : ℝ) + 1) ^ |a + 1| := by gcongr
    exact hprod_le.trans hprod_le2
  · rw [← Finset.prod_range_mul_prod_Ico _ hk.le]
    have hhead : ∏ j ∈ Finset.range J1, ‖1 - (x + 1) / ((j : ℂ) + 1)‖ ≤ K0 := by
      refine Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ ?_
      calc ‖1 - (x + 1) / ((j : ℂ) + 1)‖
          ≤ ‖(1 : ℂ)‖ + ‖(x + 1) / ((j : ℂ) + 1)‖ := norm_sub_le _ _
        _ ≤ 1 + M / ((j : ℝ) + 1) := by
            rw [norm_one, norm_div]
            have hn : ‖((j : ℂ) + 1)‖ = (j : ℝ) + 1 := by
              have := Complex.norm_of_nonneg (show (0 : ℝ) ≤ (j : ℝ) + 1 by positivity)
              simpa using this
            rw [hn]
            gcongr
    have htail : ∏ j ∈ Finset.Ico J1 k, ‖1 - (x + 1) / ((j : ℂ) + 1)‖ ≤
        Real.exp (-(x + 1).re * ∑ j ∈ Finset.Ico J1 k, ((j : ℝ) + 1)⁻¹ +
          ∑ j ∈ Finset.Ico J1 k, M ^ 2 / ((j : ℝ) + 1) ^ 2) := by
      have hterm : ∀ j ∈ Finset.Ico J1 k, ‖1 - (x + 1) / ((j : ℂ) + 1)‖ ≤
          Real.exp (-(x + 1).re / ((j : ℝ) + 1) + M ^ 2 / ((j : ℝ) + 1) ^ 2) := by
        intro j _
        have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hstep := norm_one_sub_div_le_exp (w := x + 1) hj1_pos
        have hstep' : ‖1 - (x + 1) / ((j : ℂ) + 1)‖ ≤
            Real.exp (-(x + 1).re / ((j : ℝ) + 1) + ‖x + 1‖ ^ 2 / ((j : ℝ) + 1) ^ 2) := by
          simpa [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using hstep
        refine hstep'.trans (Real.exp_le_exp.mpr ?_)
        have hsq_le : ‖x + 1‖ ^ 2 ≤ M ^ 2 := by gcongr
        gcongr
      calc ∏ j ∈ Finset.Ico J1 k, ‖1 - (x + 1) / ((j : ℂ) + 1)‖
          ≤ ∏ j ∈ Finset.Ico J1 k,
              Real.exp (-(x + 1).re / ((j : ℝ) + 1) + M ^ 2 / ((j : ℝ) + 1) ^ 2) :=
            Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) hterm
        _ = Real.exp (∑ j ∈ Finset.Ico J1 k,
              (-(x + 1).re / ((j : ℝ) + 1) + M ^ 2 / ((j : ℝ) + 1) ^ 2)) :=
            (Real.exp_sum _ _).symm
        _ = Real.exp (-(x + 1).re * ∑ j ∈ Finset.Ico J1 k, ((j : ℝ) + 1)⁻¹ +
              ∑ j ∈ Finset.Ico J1 k, M ^ 2 / ((j : ℝ) + 1) ^ 2) := by
            congr 1
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            simp only [div_eq_mul_inv]
    have hsum_inv : ∑ j ∈ Finset.Ico J1 k, ((j : ℝ) + 1)⁻¹ =
        (harmonic k : ℝ) - (harmonic J1 : ℝ) := by
      have h1 : ∀ n : ℕ, ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹ = (harmonic n : ℝ) := by
        intro n
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        refine Finset.sum_bij (fun j _ ↦ j + 1)
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega), by
            rw [Finset.mem_Icc] at hi; omega⟩)
          (fun j _ ↦ by simp [Nat.cast_add])
      have h2 := Finset.sum_range_add_sum_Ico (fun j ↦ ((j : ℝ) + 1)⁻¹) hk.le
      rw [h1 J1, h1 k] at h2
      linarith
    have hsum_sq : ∑ j ∈ Finset.Ico J1 k, M ^ 2 / ((j : ℝ) + 1) ^ 2 ≤ S2 := by
      refine Summable.sum_le_tsum (Finset.Ico J1 k) (fun j _ ↦ by positivity) hS2_sum
    have hH_bnd : Real.log ((k : ℝ) + 1) - (1 + Real.log (J1 : ℝ)) ≤
        (harmonic k : ℝ) - (harmonic J1 : ℝ) := by
      have hk_log := log_add_one_le_harmonic k
      have hJ_log := harmonic_le_one_add_log J1
      push_cast at hk_log
      linarith
    have hre_term : -(x + 1).re * ((harmonic k : ℝ) - (harmonic J1 : ℝ)) ≤
        -(a + 1) * Real.log ((k : ℝ) + 1) + |a + 1| * (1 + Real.log (J1 : ℝ)) := by
      have hdiff_nonneg : 0 ≤ (harmonic k : ℝ) - (harmonic J1 : ℝ) := by
        rw [← hsum_inv]
        exact Finset.sum_nonneg fun j _ ↦ by positivity
      have h1 : -(x + 1).re * ((harmonic k : ℝ) - (harmonic J1 : ℝ)) ≤
          -(a + 1) * ((harmonic k : ℝ) - (harmonic J1 : ℝ)) := by
        nlinarith [hre, hdiff_nonneg]
      have h2 : -(a + 1) * ((harmonic k : ℝ) - (harmonic J1 : ℝ)) ≤
          -(a + 1) * Real.log ((k : ℝ) + 1) + |a + 1| * (1 + Real.log (J1 : ℝ)) := by
        rcases le_or_gt 0 (a + 1) with ha_pos | ha_neg
        · rw [abs_of_nonneg ha_pos]
          nlinarith [hH_bnd, ha_pos]
        · have hH_up : (harmonic k : ℝ) - (harmonic J1 : ℝ) ≤ 1 + Real.log (k : ℝ) -
              Real.log ((J1 : ℝ) + 1) := by
            have hk_up := harmonic_le_one_add_log k
            have hJ_lo := log_add_one_le_harmonic J1
            push_cast at hJ_lo
            linarith
          have hlog_k : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) + 1) :=
            Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by linarith)
          have hlog_J : Real.log (J1 : ℝ) ≤ Real.log ((J1 : ℝ) + 1) :=
            Real.log_le_log (by exact_mod_cast hJ1) (by linarith)
          rw [abs_of_neg ha_neg]
          have hH_up' : Real.log ((k : ℝ) + 1) - (1 + Real.log (J1 : ℝ)) ≤
              (harmonic k : ℝ) - (harmonic J1 : ℝ) →
              (harmonic k : ℝ) - (harmonic J1 : ℝ) ≤
              Real.log ((k : ℝ) + 1) + (1 + Real.log (J1 : ℝ)) := fun _ ↦ by
            have h1_nonneg : 0 ≤ Real.log (J1 : ℝ) := Real.log_nonneg (by exact_mod_cast hJ1)
            have h2_nonneg : 0 ≤ Real.log ((J1 : ℝ) + 1) :=
              Real.log_nonneg (by linarith [show (1 : ℝ) ≤ J1 by exact_mod_cast hJ1])
            linarith
          have hstep2 := hH_up' hH_bnd
          nlinarith [ha_neg]
      exact h1.trans h2
    have hpow_exp : Real.exp (-(a + 1) * Real.log ((k : ℝ) + 1)) =
        ((k : ℝ) + 1) ^ (-(a + 1)) := by
      rw [Real.rpow_def_of_pos (by positivity)]
      congr 1; ring
    have hexp_all : Real.exp (-(x + 1).re * ∑ j ∈ Finset.Ico J1 k, ((j : ℝ) + 1)⁻¹ +
          ∑ j ∈ Finset.Ico J1 k, M ^ 2 / ((j : ℝ) + 1) ^ 2) ≤
        Real.exp (max (|a + 1| * (1 + Real.log (J1 : ℝ))) 0 + S2) *
          ((k : ℝ) + 1) ^ (-(a + 1)) := by
      calc Real.exp (-(x + 1).re * ∑ j ∈ Finset.Ico J1 k, ((j : ℝ) + 1)⁻¹ +
              ∑ j ∈ Finset.Ico J1 k, M ^ 2 / ((j : ℝ) + 1) ^ 2)
          ≤ Real.exp (-(a + 1) * Real.log ((k : ℝ) + 1) +
              (max (|a + 1| * (1 + Real.log (J1 : ℝ))) 0 + S2)) := by
            refine Real.exp_le_exp.mpr ?_
            rw [hsum_inv]
            linarith [hre_term, hsum_sq, le_max_left (|a + 1| * (1 + Real.log (J1 : ℝ))) 0]
        _ = Real.exp (max (|a + 1| * (1 + Real.log (J1 : ℝ))) 0 + S2) *
              Real.exp (-(a + 1) * Real.log ((k : ℝ) + 1)) := by
            rw [add_comm, Real.exp_add]
        _ = Real.exp (max (|a + 1| * (1 + Real.log (J1 : ℝ))) 0 + S2) *
              ((k : ℝ) + 1) ^ (-(a + 1)) := by rw [hpow_exp]
    have hJ_ge_one : (1 : ℝ) ≤ ((J1 : ℝ) + 1) ^ |a + 1| :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) J1]) (abs_nonneg _)
    calc (∏ j ∈ Finset.range J1, ‖1 - (x + 1) / ((j : ℂ) + 1)‖) *
          (∏ j ∈ Finset.Ico J1 k, ‖1 - (x + 1) / ((j : ℂ) + 1)‖)
        ≤ K0 * (Real.exp (max (|a + 1| * (1 + Real.log (J1 : ℝ))) 0 + S2) *
            ((k : ℝ) + 1) ^ (-(a + 1))) := by
          gcongr
          exact htail.trans hexp_all
      _ ≤ K0 * Real.exp (max (|a + 1| * (1 + Real.log (J1 : ℝ))) 0 + S2) *
            ((J1 : ℝ) + 1) ^ |a + 1| * ((k : ℝ) + 1) ^ (-(a + 1)) := by
          have hpos : 0 ≤ K0 * Real.exp (max (|a + 1| * (1 + Real.log (J1 : ℝ))) 0 + S2) *
              ((k : ℝ) + 1) ^ (-(a + 1)) := by positivity
          have hle1 : K0 * (Real.exp (max (|a + 1| * (1 + Real.log (J1 : ℝ))) 0 + S2) *
              ((k : ℝ) + 1) ^ (-(a + 1))) =
              K0 * Real.exp (max (|a + 1| * (1 + Real.log (J1 : ℝ))) 0 + S2) *
                ((k : ℝ) + 1) ^ (-(a + 1)) := by ring
          rw [hle1]
          nlinarith

/-- Uniform polynomial-decay bound on `‖Complex.gammaChoose x k‖` on any closed ball where
`a ≤ x.re`, for `x ∉ ℤ_{≤ -1}`. -/
theorem norm_gammaChoose_le_on_closedBall (x₀ : ℂ) {R a : ℝ} (hR : 0 ≤ R)
    (ha : ∀ x ∈ Metric.closedBall x₀ R, a ≤ x.re) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Metric.closedBall x₀ R, (∀ m : ℕ, x + 1 ≠ -(m : ℂ)) → ∀ k : ℕ,
      ‖Complex.gammaChoose x (k : ℂ)‖ ≤ C * ((k : ℝ) + 1) ^ (-(a + 1)) := by
  obtain ⟨C, hC, h⟩ := norm_descPochhammer_div_factorial_le_on_closedBall x₀ hR ha
  refine ⟨C, hC, fun x hx hx_ne k ↦ ?_⟩
  rw [gammaChoose_natCast_right x k hx_ne]
  exact h x hx k

/-! ### Higher-order term-by-term differentiation of series of holomorphic functions -/

/-- Differentiating a locally uniformly norm-dominated holomorphic series `m` times inside an
open ball `Metric.ball z₀ r` (`r > 0`): if each `F k` is differentiable on `Metric.ball z₀ r` and
uniformly bounded by a summable sequence `u k`, then
`HasSum (fun k ↦ iteratedDeriv m (F k) z₀) (iteratedDeriv m (fun w ↦ ∑' k, F k w) z₀)`. -/
theorem hasSum_iteratedDeriv_of_summable_norm_on_ball {F : ℕ → ℂ → ℂ} {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) {u : ℕ → ℝ} (hu : Summable u)
    (hF : ∀ k : ℕ, DifferentiableOn ℂ (F k) (Metric.ball z₀ r))
    (hF_le : ∀ k : ℕ, ∀ w ∈ Metric.ball z₀ r, ‖F k w‖ ≤ u k) (m : ℕ) :
    HasSum (fun k : ℕ ↦ iteratedDeriv m (F k) z₀)
      (iteratedDeriv m (fun w : ℂ ↦ ∑' k : ℕ, F k w) z₀) := by
  induction m generalizing F r u z₀ with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact (Summable.of_norm_bounded hu fun k ↦ hF_le k z₀ (Metric.mem_ball_self hr)).hasSum
  | succ m ih =>
    let r1 : ℝ := r / 2
    have hr1 : 0 < r1 := half_pos hr
    let δ : ℝ := r / 4
    have hδ : 0 < δ := by positivity
    have hsub : ∀ w ∈ Metric.ball z₀ r1, Metric.closedBall w δ ⊆ Metric.ball z₀ r := by
      intro w hw z hz
      rw [Metric.mem_ball] at hw ⊢
      rw [Metric.mem_closedBall] at hz
      calc dist z z₀ ≤ dist z w + dist w z₀ := dist_triangle z w z₀
        _ ≤ δ + r1 := add_le_add hz hw.le
        _ < r := by dsimp only [δ, r1]; linarith
    let c : ℝ := δ⁻¹
    have hc : 0 < c := inv_pos.mpr hδ
    have hderiv_le : ∀ k : ℕ, ∀ w ∈ Metric.ball z₀ r1, ‖deriv (F k) w‖ ≤ c * u k := by
      intro k w hw
      have hsub_cb : Metric.closedBall w δ ⊆ Metric.ball z₀ r := hsub w hw
      have hdiff_on : DifferentiableOn ℂ (F k) (Metric.closedBall w δ) :=
        (hF k).mono hsub_cb
      have hdiff : DiffContOnCl ℂ (F k) (Metric.ball w δ) :=
        ⟨(hF k).mono (Metric.ball_subset_closedBall.trans hsub_cb),
          hdiff_on.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
      have hbd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdiff fun z hz ↦
        hF_le k z (hsub_cb (Metric.sphere_subset_closedBall hz))
      calc ‖deriv (F k) w‖ ≤ u k / δ := hbd
        _ = c * u k := by dsimp [c]; ring
    have hdiff_deriv : ∀ k : ℕ, DifferentiableOn ℂ (deriv (F k)) (Metric.ball z₀ r1) := by
      intro k
      have hana : AnalyticOnNhd ℂ (F k) (Metric.ball z₀ r) :=
        (hF k).analyticOnNhd Metric.isOpen_ball
      exact (hana.deriv.mono (Metric.ball_subset_ball (by dsimp [r1]; linarith))).differentiableOn
    have hu_c : Summable (fun k : ℕ ↦ c * u k) := hu.mul_left c
    have hsum1 : ∀ w ∈ Metric.ball z₀ r1,
        HasSum (fun k : ℕ ↦ deriv (F k) w) (deriv (fun z : ℂ ↦ ∑' k : ℕ, F k z) w) := by
      intro w hw
      exact Complex.hasSum_deriv_of_summable_norm hu
        (fun k ↦ (hF k).mono (Metric.ball_subset_ball (by dsimp [r1]; linarith)))
        Metric.isOpen_ball
        (fun k z hz ↦ hF_le k z (Metric.ball_subset_ball (by dsimp [r1]; linarith) hz)) hw
    have hih := ih hr1 hu_c hdiff_deriv hderiv_le
    have h_tsum_eq : (fun w : ℂ ↦ ∑' k : ℕ, deriv (F k) w) =ᶠ[𝓝 z₀]
        deriv (fun z : ℂ ↦ ∑' k : ℕ, F k z) := by
      filter_upwards [Metric.ball_mem_nhds z₀ hr1] with w hw
      exact (hsum1 w hw).tsum_eq
    have hih_rw : HasSum (fun k : ℕ ↦ iteratedDeriv m (deriv (F k)) z₀)
        (iteratedDeriv m (deriv (fun z : ℂ ↦ ∑' k : ℕ, F k z)) z₀) := by
      rwa [← h_tsum_eq.iteratedDeriv_eq m]
    have hih_lhs : (fun k : ℕ ↦ iteratedDeriv m (deriv (F k)) z₀) =
        fun k : ℕ ↦ iteratedDeriv (m + 1) (F k) z₀ :=
      funext fun k ↦ (congrFun (iteratedDeriv_succ' (n := m) (f := F k)) z₀).symm
    have hih_rhs : iteratedDeriv m (deriv (fun z : ℂ ↦ ∑' k : ℕ, F k z)) z₀ =
        iteratedDeriv (m + 1) (fun w : ℂ ↦ ∑' k : ℕ, F k w) z₀ :=
      (congrFun (iteratedDeriv_succ' (n := m) (f := fun z ↦ ∑' k : ℕ, F k z)) z₀).symm
    rwa [hih_lhs, hih_rhs] at hih_rw

/-! ### Theorem `\ref{Theorem2.5}` (`\eqref{e:25}`) -/

/-- Complex Laplace integral for `(p + k)^{-1}`:
`1 / (p + k) = ∫ u in Ioi 0, exp (-(p + k) * u)` for `0 < p.re`. -/
private theorem integral_exp_neg_add_Ioi {p : ℂ} (hp : 0 < p.re) (k : ℕ) :
    ∫ u in Ioi (0 : ℝ), Complex.exp (-(p + (k : ℂ)) * (u : ℂ)) =
      (1 : ℂ) / (p + (k : ℂ)) := by
  have hp_re : 0 < (p + (k : ℂ)).re := by
    rw [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  simpa using SelbergClass.integral_pow_mul_exp_neg_mul_complex_Ioi 0 hp_re

/-- Bridge from `betaKernel x s` (`\eqref{beta}`) to Mathlib's `Complex.betaIntegral (x + 1) s`
on the integral convergence domain `0 < (x + 1).re` and `0 < s.re`. -/
theorem betaKernel_eq_betaIntegral {x s : ℂ} (hx : 0 < (x + 1).re) (hs : 0 < s.re) :
    betaKernel x s = Complex.betaIntegral (x + 1) s := by
  rw [betaKernel_def, show x + s + 1 = x + 1 + s by ring,
    ← Complex.betaIntegral_eq_Gamma_mul_div (x + 1) s hx hs]

/-- Beta integral kernel identity for `0 < x.re` and `0 < s.re`:
`betaKernel x s = ∫ y in (0 : ℝ)..1, (y : ℂ) ^ x * (1 - (y : ℂ)) ^ (s - 1)`. -/
private theorem betaKernel_eq_intervalIntegral {x s : ℂ} (hx : 0 < x.re) (hs : 0 < s.re) :
    betaKernel x s = ∫ y : ℝ in (0 : ℝ)..1, (y : ℂ) ^ x * (1 - (y : ℂ)) ^ (s - 1) := by
  have hx1 : 0 < (x + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
  rw [betaKernel_eq_betaIntegral hx1 hs, Complex.betaIntegral]
  congr 1
  ext y
  ring_nf

/-- Change of variables `y = 1 - e^{-u}` evaluating
`∫ u in Ioi 0, exp (-p * u) * (1 - exp (-u))^x = betaKernel x p` for `0 < x.re` and `0 < p.re`. -/
private theorem laplace_one_sub_exp_cpow_eq_betaKernel
    {x : ℂ} (hx : 0 < x.re) {p : ℂ} (hp : 0 < p.re) :
    (∫ u in Ioi (0 : ℝ), Complex.exp (-p * (u : ℂ)) * (1 - Complex.exp (-(u : ℂ))) ^ x) =
      betaKernel x p := by
  have himage : Ioo (0 : ℝ) 1 = (fun u : ℝ ↦ 1 - Real.exp (-u)) '' Ioi 0 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨hy0, hy1⟩
      refine ⟨-Real.log (1 - y), ?_, ?_⟩
      · rw [neg_pos]
        exact Real.log_neg (by linarith) (by linarith)
      · rw [neg_neg, Real.exp_log (by linarith)]
        ring
    · rintro ⟨u, hu, rfl⟩
      exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)),
        sub_lt_self 1 (Real.exp_pos _)⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-u)) (Ioi 0) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-u)) u := by
      simpa using ((hasDerivAt_id u).neg.exp).const_sub 1
    exact h1.hasDerivWithinAt
  have hmono : StrictMonoOn (fun t : ℝ ↦ 1 - Real.exp (-t)) (Ioi 0) := by
    intro a _ b _ hab
    linarith [Real.exp_lt_exp.mpr (neg_lt_neg hab)]
  rw [betaKernel_eq_intervalIntegral hx hp,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    himage,
    MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
      measurableSet_Ioi hderiv hmono.monotoneOn]
  symm
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  have h_one_sub : (1 : ℂ) - ((1 - Real.exp (-u) : ℝ) : ℂ) = ((Real.exp (-u) : ℝ) : ℂ) := by
    push_cast; ring
  have h_pow1 : ((1 : ℂ) - ((1 - Real.exp (-u) : ℝ) : ℂ)) ^ (p - 1) =
      Complex.exp (-(p - 1) * (u : ℂ)) := by
    rw [h_one_sub, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]
    have hlog : Complex.log ((Real.exp (-u) : ℝ) : ℂ) = -(u : ℂ) := by
      rw [← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
      push_cast; rfl
    rw [hlog]
    congr 1; ring
  have h_pow2 : (((1 - Real.exp (-u) : ℝ) : ℂ) ^ x) =
      (1 - Complex.exp (-(u : ℂ))) ^ x := by
    congr 1
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]
    push_cast; rfl
  have h_exp_prod : ((Real.exp (-u) : ℝ) : ℂ) * Complex.exp (-(p - 1) * (u : ℂ)) =
      Complex.exp (-p * (u : ℂ)) := by
    have h_exp : ((Real.exp (-u) : ℝ) : ℂ) = Complex.exp (-(u : ℂ)) := by
      rw [Complex.ofReal_exp]; push_cast; rfl
    rw [h_exp, ← Complex.exp_add]
    congr 1; ring
  rw [Complex.real_smul, h_pow1, h_pow2]
  calc ((Real.exp (-u) : ℝ) : ℂ) *
        ((1 - Complex.exp (-(u : ℂ))) ^ x * Complex.exp (-(p - 1) * (u : ℂ)))
      = (((Real.exp (-u) : ℝ) : ℂ) * Complex.exp (-(p - 1) * (u : ℂ))) *
          (1 - Complex.exp (-(u : ℂ))) ^ x := by ring
    _ = Complex.exp (-p * (u : ℂ)) * (1 - Complex.exp (-(u : ℂ))) ^ x := by rw [h_exp_prod]

/-- Base `m = 0` identity of Theorem `\ref{Theorem2.5}` on the right half-planes
`0 < x.re` and `0 < p.re`. -/
private theorem hasSum_betaKernel_binom_series_zero_of_pos
    {x p : ℂ} (hx : 0 < x.re) (hp : 0 < p.re) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k / (p + (k : ℂ)) * Complex.gammaChoose x (k : ℂ))
      (betaKernel x p) := by
  have hx_ne : ∀ k : ℕ, x + 1 ≠ -(k : ℂ) := fun k h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨C, hC, hC_bd⟩ := norm_gammaChoose_le_on_closedBall x (le_refl 0)
    (fun y hy ↦ by rw [Metric.mem_closedBall, dist_le_zero] at hy; rw [hy])
  have h_dom : HasSum (fun k : ℕ ↦ ∫ u in Ioi (0 : ℝ),
        (-1 : ℂ) ^ k * Complex.gammaChoose x (k : ℂ) * Complex.exp (-(p + (k : ℂ)) * (u : ℂ)))
      (∫ u in Ioi (0 : ℝ), Complex.exp (-p * (u : ℂ)) * (1 - Complex.exp (-(u : ℂ))) ^ x) := by
    let F : ℕ → ℝ → ℂ := fun k u ↦
      (-1 : ℂ) ^ k * Complex.gammaChoose x (k : ℂ) * Complex.exp (-(p + (k : ℂ)) * (u : ℂ))
    let b : ℕ → ℝ → ℝ := fun k u ↦
      C * ((k : ℝ) + 1) ^ (-(x.re + 1)) * Real.exp (-p.re * u)
    have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) (volume.restrict (Ioi 0)) := fun k ↦
      (Continuous.aestronglyMeasurable (by fun_prop)).restrict
    have h_bound : ∀ k : ℕ, ∀ᵐ u ∂(volume.restrict (Ioi 0)), ‖F k u‖ ≤ b k u := by
      intro k
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
      have hu_nonneg : 0 ≤ u := hu.le
      dsimp only [F, b]
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_exp]
      have hre : (-(p + (k : ℂ)) * (u : ℂ)).re = -(p.re + (k : ℝ)) * u := by
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [hre]
      have hexp_le : Real.exp (-(p.re + (k : ℝ)) * u) ≤ Real.exp (-p.re * u) :=
        Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k, hu_nonneg])
      have hk_bd := hC_bd x (Metric.mem_closedBall_self le_rfl) hx_ne k
      exact mul_le_mul hk_bd hexp_le (Real.exp_pos _).le (by positivity)
    have hb_sum_coeff : Summable (fun k : ℕ ↦ C * ((k : ℝ) + 1) ^ (-(x.re + 1))) := by
      refine Summable.mul_left C ?_
      have hsum := (Real.summable_one_div_nat_add_rpow 1 (x.re + 1)).mpr (by linarith)
      refine hsum.congr fun k ↦ ?_
      rw [one_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
        Real.rpow_neg (by positivity)]
    have hb_sum : ∀ᵐ u ∂(volume.restrict (Ioi 0)), Summable fun k : ℕ ↦ b k u :=
      Eventually.of_forall fun u ↦ hb_sum_coeff.mul_right (Real.exp (-p.re * u))
    have hb_int : Integrable (fun u : ℝ ↦ ∑' k : ℕ, b k u) (volume.restrict (Ioi 0)) := by
      have heq : (fun u : ℝ ↦ ∑' k : ℕ, b k u) =
          fun u : ℝ ↦ (∑' k : ℕ, C * ((k : ℝ) + 1) ^ (-(x.re + 1))) * Real.exp (-p.re * u) :=
        funext fun u ↦ tsum_mul_right
      rw [heq]
      exact (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
    have h_lim : ∀ᵐ u ∂(volume.restrict (Ioi 0)),
        HasSum (fun k : ℕ ↦ F k u)
          (Complex.exp (-p * (u : ℂ)) * (1 - Complex.exp (-(u : ℂ))) ^ x) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
      have h_lt_one : ‖-Complex.exp (-(u : ℂ))‖ < 1 := by
        rw [norm_neg, Complex.norm_exp]
        simp only [Complex.neg_re, Complex.ofReal_re, Real.exp_lt_one_iff]
        linarith [show 0 < u from hu]
      have h_eb : -Complex.exp (-(u : ℂ)) ∈ Metric.eball (0 : ℂ) 1 := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
        exact h_lt_one
      have hpow := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := x)).hasSum h_eb
      have hpow' : HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k * Complex.gammaChoose x (k : ℂ) *
          Complex.exp (-(k : ℂ) * (u : ℂ))) ((1 - Complex.exp (-(u : ℂ))) ^ x) := by
        have hpow_rw : HasSum (fun n : ℕ ↦ binomialSeries ℂ x n fun _ : Fin n ↦
            -Complex.exp (-(u : ℂ))) ((1 - Complex.exp (-(u : ℂ))) ^ x) := by
          convert hpow using 2
          ring
        refine hpow_rw.congr_fun fun k ↦ ?_
        rw [binomialSeries_apply, List.prod_ofFn]
        simp only [Finset.prod_const, smul_eq_mul, gammaChoose_natCast_right x k hx_ne,
          descPochhammer_eval_div_factorial_eq_ringChoose, Finset.card_univ, Fintype.card_fin]
        have hneg : (-Complex.exp (-(u : ℂ))) ^ k = (-1 : ℂ) ^ k * Complex.exp (-(u : ℂ)) ^ k := by
          rw [neg_eq_neg_one_mul, mul_pow]
        rw [hneg, ← Complex.exp_nat_mul]
        have hexp_eq : (k : ℂ) * -(u : ℂ) = -(k : ℂ) * (u : ℂ) := by ring
        rw [hexp_eq]
        ring
      have hmul := hpow'.mul_left (Complex.exp (-p * (u : ℂ)))
      refine hmul.congr_fun fun k ↦ ?_
      dsimp only [F]
      have hexp : Complex.exp (-p * (u : ℂ)) * Complex.exp (-(k : ℂ) * (u : ℂ)) =
          Complex.exp (-(p + (k : ℂ)) * (u : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1; ring
      calc (-1 : ℂ) ^ k * Complex.gammaChoose x (k : ℂ) * Complex.exp (-(p + (k : ℂ)) * (u : ℂ))
          = (-1 : ℂ) ^ k * Complex.gammaChoose x (k : ℂ) *
              (Complex.exp (-p * (u : ℂ)) * Complex.exp (-(k : ℂ) * (u : ℂ))) := by rw [hexp]
        _ = Complex.exp (-p * (u : ℂ)) *
              ((-1 : ℂ) ^ k * Complex.gammaChoose x (k : ℂ) *
                Complex.exp (-(k : ℂ) * (u : ℂ))) := by ring
    exact MeasureTheory.hasSum_integral_of_dominated_convergence
      b hF_meas h_bound hb_sum hb_int h_lim
  rw [laplace_one_sub_exp_cpow_eq_betaKernel hx hp] at h_dom
  refine h_dom.congr_fun fun k ↦ ?_
  rw [integral_const_mul, integral_exp_neg_add_Ioi hp k]
  ring

/-- Open right half-plane `{z : ℂ | a < z.re}` is preconnected. -/
private theorem isPreconnected_re_gt (a : ℝ) : IsPreconnected {z : ℂ | a < z.re} :=
  (convex_halfSpace_re_gt a).isPreconnected

/-- The set of nonpositive integers `-ℕ` is discrete in `ℂ`. -/
private theorem isDiscrete_neg_nat : IsDiscrete ({-(k : ℂ) | k : ℕ}) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro z ⟨k, rfl⟩
  refine ⟨Metric.ball (-(k : ℂ)) (1 / 2), Metric.isOpen_ball, ?_⟩
  ext w
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hw_ball, ⟨m, rfl⟩⟩
    have hdist : ‖-(m : ℂ) - -(k : ℂ)‖ < 1 / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
    have hnorm : ‖-(m : ℂ) - -(k : ℂ)‖ = |(k : ℝ) - (m : ℝ)| := by
      have : -(m : ℂ) - -(k : ℂ) = (((k : ℝ) - (m : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm] at hdist
    have hkm : m = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have h1 : (1 : ℝ) ≤ (k : ℝ) - (m : ℝ) := by
          have : (1 : ℕ) ≤ k - m := Nat.sub_pos_of_lt h
          rw [← Nat.cast_sub h.le]
          exact_mod_cast this
        rw [abs_of_pos (by linarith)] at hdist; linarith
      · have h1 : (1 : ℝ) ≤ (m : ℝ) - (k : ℝ) := by
          have : (1 : ℕ) ≤ m - k := Nat.sub_pos_of_lt h
          rw [← Nat.cast_sub h.le]
          exact_mod_cast this
        rw [abs_of_neg (by linarith)] at hdist; linarith
    simp [hkm]
  · rintro rfl
    exact ⟨Metric.mem_ball_self (by norm_num), ⟨k, rfl⟩⟩

private theorem isClosed_neg_nat : IsClosed ({-(k : ℂ) | k : ℕ}) := by
  refine isClosed_iff_nhds.mpr fun z hz ↦ ?_
  by_contra hnz
  obtain ⟨N, hN⟩ := exists_nat_gt (‖z‖ + 1)
  have hfin : ({-(k : ℂ) | k : ℕ} ∩ Metric.ball z 1).Finite := by
    refine (Set.Finite.subset ((Finset.range N).finite_toSet.image (fun k : ℕ ↦ -(k : ℂ))) ?_)
    rintro w ⟨⟨k, rfl⟩, hw⟩
    rw [Set.mem_image]
    refine ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
    have h1 : ‖-(k : ℂ)‖ - ‖z‖ ≤ dist (-(k : ℂ)) z := by
      rw [dist_eq_norm]; exact norm_sub_norm_le _ _
    have h2 : dist (-(k : ℂ)) z < 1 := by simpa [Metric.mem_ball] using hw
    have h3 : (k : ℝ) < N := by
      rw [norm_neg, Complex.norm_natCast] at h1
      linarith
    exact_mod_cast h3
  have hcl : z ∈ closure ({-(k : ℂ) | k : ℕ} ∩ Metric.ball z 1) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨w, hwU, hwm⟩ := hz (U ∩ Metric.ball z 1)
      (Filter.inter_mem hU (Metric.ball_mem_nhds z one_pos))
    exact ⟨w, hwU.1, hwm, hwU.2⟩
  rw [hfin.isClosed.closure_eq] at hcl
  exact hnz hcl.1

/-- The domain `{p : ℂ | ∀ k : ℕ, p + k ≠ 0}` is open and preconnected. -/
private theorem isOpen_nonNegNat : IsOpen {p : ℂ | ∀ k : ℕ, p + (k : ℂ) ≠ 0} := by
  have heq : {p : ℂ | ∀ k : ℕ, p + (k : ℂ) ≠ 0} = ({-(k : ℂ) | k : ℕ})ᶜ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists]
    constructor
    · intro hp k hk
      exact hp k (by linear_combination -hk)
    · intro hp k hk
      exact hp k (by linear_combination -hk)
  rw [heq]
  exact isClosed_neg_nat.isOpen_compl

private theorem isPreconnected_nonNegNat :
    IsPreconnected {p : ℂ | ∀ k : ℕ, p + (k : ℂ) ≠ 0} := by
  have heq : {p : ℂ | ∀ k : ℕ, p + (k : ℂ) ≠ 0} = Set.univ \ ({-(k : ℂ) | k : ℕ}) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, true_and, not_exists]
    constructor
    · intro hp k hk
      exact hp k (by linear_combination -hk)
    · intro hp k hk
      exact hp k (by linear_combination -hk)
  rw [heq]
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  exact TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank hrank isOpen_univ
    isPreconnected_univ isClosed_neg_nat isDiscrete_neg_nat

/-- The domain `{x : ℂ | a < x.re ∧ ∀ k : ℕ, x + 1 + k ≠ 0}` is open and preconnected. -/
private theorem isOpen_re_gt_sdiff_negSucc (a : ℝ) :
    IsOpen {x : ℂ | a < x.re ∧ ∀ k : ℕ, x + 1 + (k : ℂ) ≠ 0} := by
  have h1 : IsOpen {x : ℂ | a < x.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {x : ℂ | ∀ k : ℕ, x + 1 + (k : ℂ) ≠ 0} := by
    have heq : {x : ℂ | ∀ k : ℕ, x + 1 + (k : ℂ) ≠ 0} =
        (fun x : ℂ ↦ x + 1) ⁻¹' {p : ℂ | ∀ k : ℕ, p + (k : ℂ) ≠ 0} := rfl
    rw [heq]
    exact isOpen_nonNegNat.preimage (continuous_id.add continuous_const)
  exact h1.inter h2

private theorem isPreconnected_re_gt_sdiff_negSucc (a : ℝ) :
    IsPreconnected {x : ℂ | a < x.re ∧ ∀ k : ℕ, x + 1 + (k : ℂ) ≠ 0} := by
  have heq : {x : ℂ | a < x.re ∧ ∀ k : ℕ, x + 1 + (k : ℂ) ≠ 0} =
      {x : ℂ | a < x.re} \ ({-(k : ℂ) - 1 | k : ℕ}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_exists]
    constructor
    · rintro ⟨hre, hne⟩
      refine ⟨hre, fun k hk ↦ hne k (by linear_combination -hk)⟩
    · rintro ⟨hre, hne⟩
      refine ⟨hre, fun k hk ↦ hne k (by linear_combination -hk)⟩
  rw [heq]
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hclosed : IsClosed ({-(k : ℂ) - 1 | k : ℕ}) := by
    have himg : ({-(k : ℂ) - 1 | k : ℕ}) =
        (fun w : ℂ ↦ w + 1) ⁻¹' ({-(k : ℂ) | k : ℕ}) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
      · rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
    rw [himg]
    exact isClosed_neg_nat.preimage (continuous_id.add continuous_const)
  have hdisc : IsDiscrete ({-(k : ℂ) - 1 | k : ℕ}) := by
    have himg : ({-(k : ℂ) - 1 | k : ℕ}) =
        (Homeomorph.addRight (1 : ℂ)) ⁻¹' ({-(k : ℂ) | k : ℕ}) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Homeomorph.coe_addRight]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
      · rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
    rw [himg]
    exact isDiscrete_neg_nat.preimage (Homeomorph.addRight (1 : ℂ)).continuous.continuousOn
      (Homeomorph.addRight (1 : ℂ)).injective
  exact TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank hrank
    (isOpen_lt continuous_const Complex.continuous_re) (isPreconnected_re_gt a) hclosed hdisc

/-- Helper: on any closed ball inside `{p : ℂ | ∀ k : ℕ, p + k ≠ 0}` and fixed `x` with
`-(m + 1 : ℝ) < x.re`, `∀ k`, `‖(-1)^k / (p + k)^{m+1} * Complex.gammaChoose x k‖` is bounded
by a summable sequence independent of `p`. -/
private theorem summable_norm_bound_in_p {x p₀ : ℂ} {m : ℕ}
    (hx_re : -(m + 1 : ℝ) < x.re) (hx_ne : ∀ k : ℕ, x + 1 ≠ -(k : ℂ))
    (hp₀ : ∀ k : ℕ, p₀ + (k : ℂ) ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (∀ p ∈ Metric.ball p₀ r, ∀ k : ℕ, p + (k : ℂ) ≠ 0) ∧
      ∃ u : ℕ → ℝ, Summable u ∧ ∀ p ∈ Metric.ball p₀ r, ∀ k : ℕ,
        ‖(-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) * Complex.gammaChoose x (k : ℂ)‖ ≤ u k := by
  have hdist : ∃ r > (0 : ℝ), ∀ p ∈ Metric.ball p₀ r, ∀ k : ℕ, p + (k : ℂ) ≠ 0 := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isOpen_nonNegNat p₀ hp₀
    exact ⟨r, hr, hsub⟩
  obtain ⟨r, hr, hsub⟩ := hdist
  let r1 : ℝ := r / 2
  have hr1 : 0 < r1 := half_pos hr
  have hsub1 : ∀ p ∈ Metric.ball p₀ r1, ∀ k : ℕ, p + (k : ℂ) ≠ 0 :=
    fun p hp ↦ hsub p (Metric.ball_subset_ball (by dsimp [r1]; linarith) hp)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (‖p₀‖ + r1) + 2)
  let K1 : ℕ := max K 1
  have hK1 : 2 * (‖p₀‖ + r1) + 2 < K1 :=
    lt_of_lt_of_le hK (by exact_mod_cast le_max_left K 1)
  have h_low_tail : ∀ p ∈ Metric.ball p₀ r1, ∀ k : ℕ, K1 ≤ k →
      ((k : ℝ) + 1) / 2 ≤ ‖p + (k : ℂ)‖ := by
    intro p hp k hk
    have hp_bd : ‖p‖ < ‖p₀‖ + r1 := by
      have h1 : ‖p - p₀‖ < r1 := by simpa [Metric.mem_ball, dist_eq_norm] using hp
      calc ‖p‖ = ‖p₀ + (p - p₀)‖ := by ring_nf
        _ ≤ ‖p₀‖ + ‖p - p₀‖ := norm_add_le _ _
        _ < ‖p₀‖ + r1 := by linarith
    have hk_real : (K1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpk : ‖p + (k : ℂ)‖ ≥ (k : ℝ) - ‖p‖ := by
      have := norm_sub_norm_le (k : ℂ) (-p)
      simpa [Complex.norm_natCast, sub_neg_eq_add, add_comm] using this
    linarith
  have h_low_head : ∀ j : Fin K1, ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ Metric.closedBall p₀ r1, δ ≤ ‖p + (j : ℂ)‖ := by
    intro j
    have hcont : ContinuousOn (fun p : ℂ ↦ ‖p + (j : ℂ)‖) (Metric.closedBall p₀ r1) :=
      (continuous_id.add continuous_const).norm.continuousOn
    have hne_cb : (Metric.closedBall p₀ r1).Nonempty := ⟨p₀, Metric.mem_closedBall_self hr1.le⟩
    obtain ⟨w, hw, hmin⟩ := (isCompact_closedBall p₀ r1).exists_isMinOn hne_cb hcont
    have hw_ne : w + (j : ℂ) ≠ 0 := by
      have hw' : w ∈ Metric.ball p₀ r := Metric.closedBall_subset_ball (by dsimp [r1]; linarith) hw
      exact hsub w hw' j
    have hw_pos : 0 < ‖w + (j : ℂ)‖ := norm_pos_iff.mpr hw_ne
    exact ⟨‖w + (j : ℂ)‖, hw_pos, fun p hp ↦ hmin hp⟩
  choose δ hδ_pos hδ_le using h_low_head
  obtain ⟨C, hC, hC_bd⟩ := norm_gammaChoose_le_on_closedBall x (le_refl 0)
    (fun y hy ↦ by rw [Metric.mem_closedBall, dist_le_zero] at hy; rw [hy])
  let u : ℕ → ℝ := fun k ↦
    if hk : k < K1 then C * ((k : ℝ) + 1) ^ (-(x.re + 1)) / (δ ⟨k, hk⟩) ^ (m + 1)
    else C * (2 ^ (m + 1) : ℝ) * ((k : ℝ) + 1) ^ (-(x.re + (m : ℝ) + 2))
  have hu_sum : Summable u := by
    have htail_sum : Summable (fun k : ℕ ↦
        C * (2 ^ (m + 1) : ℝ) * ((k : ℝ) + 1) ^ (-(x.re + (m : ℝ) + 2))) := by
      refine Summable.mul_left _ ?_
      have hs := (Real.summable_one_div_nat_add_rpow 1 (x.re + (m : ℝ) + 2)).mpr (by linarith)
      refine hs.congr fun k ↦ ?_
      rw [one_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
        Real.rpow_neg (by positivity)]
    refine htail_sum.congr_atTop ?_
    filter_upwards [Filter.eventually_ge_atTop K1] with k hk
    dsimp [u]
    simp only [not_lt.mpr hk, ↓reduceDIte]
  refine ⟨r1, hr1, hsub1, u, hu_sum, fun p hp k ↦ ?_⟩
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow]
  have hbin : ‖Complex.gammaChoose x (k : ℂ)‖ ≤ C * ((k : ℝ) + 1) ^ (-(x.re + 1)) :=
    hC_bd x (Metric.mem_closedBall_self le_rfl) hx_ne k
  by_cases hk : k < K1
  · dsimp only [u]
    simp only [hk, ↓reduceDIte]
    have hpk_pos : 0 < δ ⟨k, hk⟩ := hδ_pos ⟨k, hk⟩
    have hpk_ge : δ ⟨k, hk⟩ ≤ ‖p + (k : ℂ)‖ := hδ_le ⟨k, hk⟩ p (Metric.ball_subset_closedBall hp)
    have hpow_ge : (δ ⟨k, hk⟩) ^ (m + 1) ≤ ‖p + (k : ℂ)‖ ^ (m + 1) := by gcongr
    have h1 : (‖p + (k : ℂ)‖ ^ (m + 1))⁻¹ ≤ ((δ ⟨k, hk⟩) ^ (m + 1))⁻¹ :=
      inv_anti₀ (pow_pos hpk_pos (m + 1)) hpow_ge
    calc (1 : ℝ) / ‖p + (k : ℂ)‖ ^ (m + 1) * ‖Complex.gammaChoose x (k : ℂ)‖
        = ‖Complex.gammaChoose x (k : ℂ)‖ * (‖p + (k : ℂ)‖ ^ (m + 1))⁻¹ := by ring
      _ ≤ (C * ((k : ℝ) + 1) ^ (-(x.re + 1))) * ((δ ⟨k, hk⟩) ^ (m + 1))⁻¹ := by
          gcongr
      _ = C * ((k : ℝ) + 1) ^ (-(x.re + 1)) / (δ ⟨k, hk⟩) ^ (m + 1) := by ring
  · push Not at hk
    dsimp only [u]
    simp only [not_lt.mpr hk, ↓reduceDIte]
    have hpk_ge : ((k : ℝ) + 1) / 2 ≤ ‖p + (k : ℂ)‖ := h_low_tail p hp k hk
    have hpk_pos : (0 : ℝ) < ((k : ℝ) + 1) / 2 := by positivity
    have hpow_ge : (((k : ℝ) + 1) / 2) ^ (m + 1) ≤ ‖p + (k : ℂ)‖ ^ (m + 1) := by gcongr
    have h1 : (‖p + (k : ℂ)‖ ^ (m + 1))⁻¹ ≤ ((((k : ℝ) + 1) / 2) ^ (m + 1))⁻¹ :=
      inv_anti₀ (pow_pos hpk_pos (m + 1)) hpow_ge
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc (1 : ℝ) / ‖p + (k : ℂ)‖ ^ (m + 1) * ‖Complex.gammaChoose x (k : ℂ)‖
        = ‖Complex.gammaChoose x (k : ℂ)‖ * (‖p + (k : ℂ)‖ ^ (m + 1))⁻¹ := by ring
      _ ≤ (C * ((k : ℝ) + 1) ^ (-(x.re + 1))) * ((((k : ℝ) + 1) / 2) ^ (m + 1))⁻¹ := by
          gcongr
      _ = C * (2 ^ (m + 1) : ℝ) * (((k : ℝ) + 1) ^ (-(x.re + 1)) *
            (((k : ℝ) + 1) ^ (m + 1))⁻¹) := by
          rw [div_pow, inv_div]; ring
      _ = C * (2 ^ (m + 1) : ℝ) * ((k : ℝ) + 1) ^ (-(x.re + (m : ℝ) + 2)) := by
          congr 1
          rw [← Real.rpow_natCast ((k : ℝ) + 1) (m + 1), ← Real.rpow_neg hk1_pos.le,
            ← Real.rpow_add hk1_pos]
          congr 1
          push_cast; ring

/-- Helper: for fixed `p ∉ -ℕ` and `x₀` with `-(m + 1 : ℝ) < x₀.re`, on a small ball around `x₀`
the terms `(-1)^k / (p + k)^{m+1} * (descPochhammer ℂ k).eval x / k!` are uniformly dominated by
a summable sequence. -/
private theorem summable_norm_bound_in_x {p x₀ : ℂ} {m : ℕ}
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
  obtain ⟨C, hC, hC_bd⟩ := norm_descPochhammer_div_factorial_le_on_closedBall x₀ hr.le ha_ball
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
    calc (1 : ℝ) / ‖p + (k : ℂ)‖ ^ (m + 1) *
          ‖(descPochhammer ℂ k).eval x / (k.factorial : ℂ)‖
        = ‖(descPochhammer ℂ k).eval x / (k.factorial : ℂ)‖ /
            ‖p + (k : ℂ)‖ ^ (m + 1) := by ring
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
    calc (1 : ℝ) / ‖p + (k : ℂ)‖ ^ (m + 1) *
          ‖(descPochhammer ℂ k).eval x / (k.factorial : ℂ)‖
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

/-- Summability of the `Theorem 2.5` series for `m : ℕ`, `-(m + 1 : ℝ) < x.re`, `p ∉ -ℕ`. -/
theorem summable_betaKernel_binom_series {x p : ℂ} {m : ℕ}
    (hx_re : -(m + 1 : ℝ) < x.re) (hx_ne : ∀ k : ℕ, x + 1 ≠ -(k : ℂ))
    (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) :
    Summable (fun k : ℕ ↦
      (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) * Complex.gammaChoose x (k : ℂ)) := by
  obtain ⟨r, hr, _, u, hu, hbd⟩ := summable_norm_bound_in_p hx_re hx_ne hp
  exact Summable.of_norm_bounded hu fun k ↦ hbd p (Metric.mem_ball_self hr) k

/-- Analyticity of `s ↦ ∑' k, (-1)^k / (s + k)^{m+1} * Complex.gammaChoose x k` on `ℂ \ -ℕ`
for `-(m + 1 : ℝ) < x.re`, `x ∉ ℤ_{≤ -1}`. -/
theorem analyticOnNhd_betaKernel_binom_series_snd {x : ℂ} {m : ℕ}
    (hx_re : -(m + 1 : ℝ) < x.re) (hx_ne : ∀ k : ℕ, x + 1 ≠ -(k : ℂ)) :
    AnalyticOnNhd ℂ
      (fun s : ℂ ↦
        ∑' k : ℕ, (-1 : ℂ) ^ k / (s + (k : ℂ)) ^ (m + 1) * Complex.gammaChoose x (k : ℂ))
      {p : ℂ | ∀ k : ℕ, p + (k : ℂ) ≠ 0} := by
  intro p₀ hp₀
  obtain ⟨r, hr, hsub, u, hu, hbd⟩ := summable_norm_bound_in_p hx_re hx_ne hp₀
  have hdiff_terms : ∀ k : ℕ, DifferentiableOn ℂ
      (fun s : ℂ ↦ (-1 : ℂ) ^ k / (s + (k : ℂ)) ^ (m + 1) * Complex.gammaChoose x (k : ℂ))
      (Metric.ball p₀ r) := by
    intro k s hs
    have hne : s + (k : ℂ) ≠ 0 := hsub s hs k
    have hpow_ne : (s + (k : ℂ)) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hne
    have hd : DifferentiableWithinAt ℂ (fun s : ℂ ↦ (s + (k : ℂ)) ^ (m + 1))
        (Metric.ball p₀ r) s :=
      ((differentiableWithinAt_id.add_const (k : ℂ)).pow (m + 1))
    exact ((differentiableWithinAt_const ((-1 : ℂ) ^ k)).div hd hpow_ne).mul_const _
  have hdiff := Complex.differentiableOn_tsum_of_summable_norm hu hdiff_terms Metric.isOpen_ball
    fun k s hs ↦ hbd s hs k
  exact (hdiff.analyticOnNhd Metric.isOpen_ball) p₀ (Metric.mem_ball_self hr)

/-- Analyticity of `x ↦ ∑' k, (-1)^k / (p + k)^{m+1} * (descPochhammer ℂ k).eval x / k!` on
`{x : ℂ | -(m + 1 : ℝ) < x.re}` for `p ∉ -ℕ`. -/
private theorem analyticOnNhd_descPochhammer_binom_series_fst {p : ℂ} {m : ℕ}
    (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) :
    AnalyticOnNhd ℂ
      (fun x : ℂ ↦ ∑' k : ℕ, (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) *
        ((descPochhammer ℂ k).eval x / (k.factorial : ℂ)))
      {x : ℂ | -(m + 1 : ℝ) < x.re} := by
  intro x₀ hx₀
  obtain ⟨r, hr, u, hu, hbd⟩ := summable_norm_bound_in_x hx₀ hp
  have hdiff_terms : ∀ k : ℕ, DifferentiableOn ℂ
      (fun x : ℂ ↦
        (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) *
          ((descPochhammer ℂ k).eval x / (k.factorial : ℂ)))
      (Metric.ball x₀ r) := by
    intro k
    have hff : Differentiable ℂ (fun x : ℂ ↦ (descPochhammer ℂ k).eval x) := by
      have heq : (fun x : ℂ ↦ (descPochhammer ℂ k).eval x) =
          fun x : ℂ ↦ ∏ j ∈ Finset.range k, (x - (j : ℂ)) :=
        funext fun x ↦ descPochhammer_eval_eq_prod_range k x
      rw [heq]
      intro z
      exact (Finset.analyticAt_fun_prod _ fun j _ ↦ analyticAt_id.sub analyticAt_const)
        |>.differentiableAt
    exact ((differentiable_const _).mul (hff.div_const _)).differentiableOn
  have hdiff := Complex.differentiableOn_tsum_of_summable_norm hu hdiff_terms Metric.isOpen_ball
    fun k x hx ↦ hbd x hx k
  exact (hdiff.analyticOnNhd Metric.isOpen_ball) x₀ (Metric.mem_ball_self hr)

/-- Analyticity of `(-1)^m / m! * iteratedDeriv m (betaKernel x) p` in `p` on `ℂ \ -ℕ`
for `x ∉ ℤ_{≤ -1}`. -/
private theorem analyticOnNhd_betaKernel_iteratedDeriv_snd {x : ℂ}
    (hx_ne : ∀ k : ℕ, x + 1 ≠ -(k : ℂ)) (m : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) *
        iteratedDeriv m (fun s : ℂ ↦ betaKernel x s) p)
      {p : ℂ | ∀ k : ℕ, p + (k : ℂ) ≠ 0} := by
  intro p hp
  have hp_ne : ∀ k : ℕ, p ≠ -(k : ℂ) := fun k h ↦ hp k (by linear_combination h)
  have h_ana : AnalyticAt ℂ (fun s : ℂ ↦ betaKernel x s) p :=
    (betaKernel_analyticAt_uncurry hx_ne hp_ne).curry_right
  have hm : AnalyticAt ℂ (iteratedDeriv m (fun s : ℂ ↦ betaKernel x s)) p := by
    rw [iteratedDeriv_eq_iterate]
    exact h_ana.iterated_deriv m
  exact analyticAt_const.mul hm

/-- Analyticity of `(-1)^m / m! * iteratedDeriv m (fun s ↦ betaKernel x s) p` in `x` on
`ℂ \ ℤ_{≤ -1}` for `p ∉ -ℕ`. -/
private theorem analyticOnNhd_betaKernel_iteratedDeriv_fst {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0)
    (m : ℕ) :
    AnalyticOnNhd ℂ (fun x : ℂ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) *
        iteratedDeriv m (fun s : ℂ ↦ betaKernel x s) p)
      {x : ℂ | ∀ k : ℕ, x + 1 + (k : ℂ) ≠ 0} := by
  intro x hx
  have hx_ne : ∀ k : ℕ, x + 1 ≠ -(k : ℂ) := fun k h ↦ hx k (by linear_combination h)
  have hp_ne : ∀ k : ℕ, p ≠ -(k : ℂ) := fun k h ↦ hp k (by linear_combination h)
  have h_ana : AnalyticAt ℂ (Function.uncurry betaKernel) (x, p) :=
    betaKernel_analyticAt_uncurry hx_ne hp_ne
  have hm := h_ana.curry_left_iteratedDeriv_snd m
  exact analyticAt_const.mul hm

/-- **Theorem `\ref{Theorem2.5}` (`\eqref{e:25}`)** (series form):
For all $m \in \mathbb{N}$ (including $m = 0$), $p \in \mathbb{C} \setminus \mathbb{Z}_{\le 0}$,
and $x \in \mathbb{C} \setminus \mathbb{Z}_{\le -1}$ with $\mathrm{Re}(x) > -(m + 1)$,
$$\sum_{k=0}^{\infty} \frac{(-1)^k}{(p+k)^{m+1}} \binom{x}{k} =
\frac{(-1)^m}{m!} \frac{\partial^m}{\partial s^m}\left.\frac{\Gamma(x+1)\Gamma(s)}{\Gamma(x+s+1)}
\right|_{s=p}.$$ -/
theorem hasSum_betaKernel_binom_series {x p : ℂ} {m : ℕ}
    (hx_re : -(m + 1 : ℝ) < x.re) (hx_ne : ∀ k : ℕ, x + 1 ≠ -(k : ℂ))
    (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) * Complex.gammaChoose x (k : ℂ))
      ((-1 : ℂ) ^ m / (m.factorial : ℂ) * iteratedDeriv m (fun s : ℂ ↦ betaKernel x s) p) := by
  suffices htsum :
      (∑' k : ℕ, (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) * Complex.gammaChoose x (k : ℂ)) =
        (-1 : ℂ) ^ m / (m.factorial : ℂ) * iteratedDeriv m (fun s : ℂ ↦ betaKernel x s) p by
    rw [← htsum]
    exact (summable_betaKernel_binom_series hx_re hx_ne hp).hasSum
  have h_pos_x : ∀ y : ℂ, 0 < y.re → ∀ q : ℂ, 0 < q.re →
      (∑' k : ℕ, (-1 : ℂ) ^ k / (q + (k : ℂ)) ^ (m + 1) * Complex.gammaChoose y (k : ℂ)) =
        (-1 : ℂ) ^ m / (m.factorial : ℂ) * iteratedDeriv m (fun s : ℂ ↦ betaKernel y s) q := by
    intro y hy q hq
    have hy_ne : ∀ k : ℕ, y + 1 ≠ -(k : ℂ) := fun k h ↦ by
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have h0_eq : ∀ s ∈ Metric.ball q (q.re / 2),
        (∑' k : ℕ, (-1 : ℂ) ^ k / (s + (k : ℂ)) * Complex.gammaChoose y (k : ℂ)) =
          betaKernel y s := by
      intro s hs
      have hs_re : 0 < s.re := by
        have h1 : ‖s - q‖ < q.re / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have h2 : |s.re - q.re| ≤ ‖s - q‖ := Complex.abs_re_le_norm (s - q)
        linarith [(abs_le.mp (h2.trans h1.le)).1]
      exact (hasSum_betaKernel_binom_series_zero_of_pos hy hs_re).tsum_eq
    have hq_ne : ∀ k : ℕ, q + (k : ℂ) ≠ 0 := fun k h ↦ by
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨r0, hr0, hsub0, u0, hu0, hbd0⟩ :=
      summable_norm_bound_in_p (m := 0) (by linarith) hy_ne hq_ne
    let r : ℝ := min r0 (q.re / 2)
    have hr : 0 < r := lt_min hr0 (half_pos hq)
    let F : ℕ → ℂ → ℂ := fun k s ↦ (-1 : ℂ) ^ k / (s + (k : ℂ)) * Complex.gammaChoose y (k : ℂ)
    have hF_diff : ∀ k : ℕ, DifferentiableOn ℂ (F k) (Metric.ball q r) := by
      intro k s hs
      have hs' := Metric.ball_subset_ball (min_le_left _ _) hs
      have hd : DifferentiableWithinAt ℂ (fun s : ℂ ↦ s + (k : ℂ)) (Metric.ball q r) s :=
        differentiableWithinAt_id.add_const (k : ℂ)
      exact (((differentiableWithinAt_const ((-1 : ℂ) ^ k)).div hd (hsub0 s hs' k)).mul_const _)
    have hsum_d := hasSum_iteratedDeriv_of_summable_norm_on_ball (F := F) hr hu0 hF_diff
      (fun k s hs ↦ by simpa [F] using hbd0 s (Metric.ball_subset_ball (min_le_left _ _) hs) k) m
    have h_tsum_nhds : (fun s : ℂ ↦ ∑' k : ℕ, F k s) =ᶠ[𝓝 q] betaKernel y := by
      filter_upwards [Metric.ball_mem_nhds q (half_pos hq)] with s hs
      simpa [F] using h0_eq s hs
    rw [h_tsum_nhds.iteratedDeriv_eq m] at hsum_d
    have h_term_deriv : ∀ k : ℕ, iteratedDeriv m (F k) q =
        (-1 : ℂ) ^ m * (m.factorial : ℂ) *
          ((-1 : ℂ) ^ k / (q + (k : ℂ)) ^ (m + 1) * Complex.gammaChoose y (k : ℂ)) := by
      intro k
      have hconst : F k = fun s : ℂ ↦
          ((-1 : ℂ) ^ k * Complex.gammaChoose y (k : ℂ)) * (1 / (s + (k : ℂ))) := by
        ext s; dsimp [F]; ring
      rw [hconst, iteratedDeriv_const_mul_field]
      have h_eq : (fun s : ℂ ↦ 1 / (s + (k : ℂ))) =
          fun s : ℂ ↦ (fun u : ℂ ↦ 1 / u) (s + (k : ℂ)) := rfl
      rw [h_eq, congrFun (iteratedDeriv_comp_add_const (n := m) (f := fun u : ℂ ↦ 1 / u)
        (s := (k : ℂ))) q]
      have h_one_div := iteratedDerivWithin_one_div (𝕜 := ℂ) m isOpen_ne (hq_ne k)
      rw [iteratedDerivWithin_of_isOpen isOpen_ne (hq_ne k)] at h_one_div
      rw [h_one_div]
      dsimp only
      have hzpow : (q + (k : ℂ)) ^ (-1 - (m : ℤ)) = ((q + (k : ℂ)) ^ (m + 1))⁻¹ := by
        rw [show (-1 - (m : ℤ) : ℤ) = -((m + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast]
      rw [hzpow]; ring
    have hm_ne : (-1 : ℂ) ^ m * (m.factorial : ℂ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero m (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    have h_sum_scaled : HasSum (fun k : ℕ ↦
          ((-1 : ℂ) ^ m * (m.factorial : ℂ)) *
            ((-1 : ℂ) ^ k / (q + (k : ℂ)) ^ (m + 1) * Complex.gammaChoose y (k : ℂ)))
        (iteratedDeriv m (betaKernel y) q) :=
      hsum_d.congr_fun fun k ↦ (h_term_deriv k).symm
    have h_sum_div := (h_sum_scaled.mul_left (((-1 : ℂ) ^ m * (m.factorial : ℂ))⁻¹)).congr_fun
      fun k ↦ by rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
    rw [h_sum_div.tsum_eq]
    have hsign_inv : ((-1 : ℂ) ^ m)⁻¹ = (-1 : ℂ) ^ m :=
      inv_eq_of_mul_eq_one_left (by rw [← pow_add, ← two_mul, pow_mul]; norm_num)
    rw [mul_inv, hsign_inv]; ring
  have h_fixed_pos : ∀ y : ℂ, 0 < y.re →
      (∑' k : ℕ, (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) * Complex.gammaChoose y (k : ℂ)) =
        (-1 : ℂ) ^ m / (m.factorial : ℂ) * iteratedDeriv m (fun s : ℂ ↦ betaKernel y s) p := by
    intro y hy
    have hy_ne : ∀ k : ℕ, y + 1 ≠ -(k : ℂ) := fun k h ↦ by
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have h_ana1 := analyticOnNhd_betaKernel_binom_series_snd (m := m) (by linarith) hy_ne
    have h_ana2 := analyticOnNhd_betaKernel_iteratedDeriv_snd hy_ne m
    have h_eqOn := h_ana1.eqOn_of_preconnected_of_eventuallyEq h_ana2 isPreconnected_nonNegNat
      (z₀ := (1 : ℂ)) (fun k h ↦ by
        have := congrArg Complex.re h
        simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) k])
      (by
        filter_upwards [isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds
          (by simp : (0 : ℝ) < (1 : ℂ).re)] with q hq
        exact h_pos_x y hy q hq)
    exact h_eqOn hp
  let U : Set ℂ := {x : ℂ | -(m + 1 : ℝ) < x.re ∧ ∀ k : ℕ, x + 1 + (k : ℂ) ≠ 0}
  have h_ana_x1 : AnalyticOnNhd ℂ
      (fun x : ℂ ↦ ∑' k : ℕ, (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) *
        ((descPochhammer ℂ k).eval x / (k.factorial : ℂ))) U :=
    (analyticOnNhd_descPochhammer_binom_series_fst hp).mono fun x hx ↦ hx.1
  have h_ana_x2 : AnalyticOnNhd ℂ
      (fun x : ℂ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) *
        iteratedDeriv m (fun s : ℂ ↦ betaKernel x s) p) U :=
    (analyticOnNhd_betaKernel_iteratedDeriv_fst hp m).mono fun x hx ↦ hx.2
  have h1_mem : (1 : ℂ) ∈ U := ⟨by simp; linarith, fun k h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) k]⟩
  have h_ev : (fun x : ℂ ↦ ∑' k : ℕ, (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) *
        ((descPochhammer ℂ k).eval x / (k.factorial : ℂ))) =ᶠ[𝓝 (1 : ℂ)]
      fun x : ℂ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) *
        iteratedDeriv m (fun s : ℂ ↦ betaKernel x s) p := by
    filter_upwards [isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds
      (by simp : (0 : ℝ) < (1 : ℂ).re)] with y hy
    have hy_ne : ∀ k : ℕ, y + 1 ≠ -(k : ℂ) := fun k h ↦ by
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) k]
    calc (∑' k : ℕ, (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) *
            ((descPochhammer ℂ k).eval y / (k.factorial : ℂ)))
        = ∑' k : ℕ, (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) * Complex.gammaChoose y (k : ℂ) :=
          tsum_congr fun k ↦ by rw [gammaChoose_natCast_right y k hy_ne]
      _ = (-1 : ℂ) ^ m / (m.factorial : ℂ) *
            iteratedDeriv m (fun s : ℂ ↦ betaKernel y s) p := h_fixed_pos y hy
  have h_eqOn_x := h_ana_x1.eqOn_of_preconnected_of_eventuallyEq h_ana_x2
    (isPreconnected_re_gt_sdiff_negSucc (-(m + 1 : ℝ))) h1_mem h_ev
  have hx_mem : x ∈ U := ⟨hx_re, fun k h ↦ hx_ne k (by linear_combination h)⟩
  have h_final := h_eqOn_x hx_mem
  refine Eq.trans (tsum_congr fun k ↦ ?_) h_final
  rw [gammaChoose_natCast_right x k hx_ne]

/-- **Theorem `\ref{Theorem2.5}` (`\eqref{e:25}`)** (`tsum` form). -/
theorem tsum_betaKernel_binom_series {x p : ℂ} {m : ℕ}
    (hx_re : -(m + 1 : ℝ) < x.re) (hx_ne : ∀ k : ℕ, x + 1 ≠ -(k : ℂ))
    (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) :
    (∑' k : ℕ, (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) * Complex.gammaChoose x (k : ℂ)) =
      (-1 : ℂ) ^ m / (m.factorial : ℂ) * iteratedDeriv m (fun s : ℂ ↦ betaKernel x s) p :=
  (hasSum_betaKernel_binom_series hx_re hx_ne hp).tsum_eq

end

end Papers.arxiv_2301_06317
