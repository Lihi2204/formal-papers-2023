module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jinbing Chen and Dmitry E. Pelinovsky, "Rogue waves arising on the standing periodic waves in the
   Ablowitz-Ladik equation", arXiv:2303.17052 (v1), https://arxiv.org/abs/2303.17052v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Ablowitz--Ladik Equation, Non-Standard Lax Pair, and Standing-Wave Invariants

Formalizes Sections 1 and 2.1 of Jinbing Chen and Dmitry E. Pelinovsky,
*"Rogue waves arising on the standing periodic waves in the Ablowitz-Ladik equation"*
(`arXiv:2303.17052v1`, `ALwaves.tex`):

* The focusing Ablowitz--Ladik (AL) differential-difference equation (`IsAblowitzLadikSolution`)
  and its formal continuum limit to the focusing nonlinear Schrödinger (NLS) equation
  (`continuumLimit_nls`).
* The normalized non-standard Lax pair (`laxSpaceMatrix`, `laxTimeMatrix`, `IsLaxPairSolution`)
  together with its zero-curvature compatibility equivalence
  (`isAblowitzLadikSolution_iff_laxCompatibility`) and the unnormalized Lax pair
  (`unnormLaxSpaceMatrix`, `unnormLaxTimeMatrix`, `IsUnnormLaxPairSolution`,
  `isAblowitzLadikSolution_iff_unnormLaxCompatibility`).
* The standing-wave reduction (`standingWave`, `IsStandingWaveProfile`,
  `isAblowitzLadikSolution_standingWave_iff`) and the two discrete conserved quantities $F_0$
  and $F_1$ (`conservedF0`, `conservedF1`, `conservedF0_eq`, `conservedF1_eq`).

## Main declarations

* `Papers.arxiv_2303_17052.mat2`: $2 \times 2$ complex matrix constructor with `@[simp]` entries.
* `Papers.arxiv_2303_17052.IsAblowitzLadikSolution`: classical solution predicate for AL.
* `Papers.arxiv_2303_17052.continuumLimit_nls`: $\mathcal{O}(\varepsilon^3)$ continuum limit.
* `Papers.arxiv_2303_17052.laxSpaceMatrix`, `Papers.arxiv_2303_17052.laxTimeMatrix`,
  `Papers.arxiv_2303_17052.IsLaxPairSolution`: non-standard normalized Lax pair.
* `Papers.arxiv_2303_17052.isAblowitzLadikSolution_iff_laxCompatibility`: zero-curvature form.
* `Papers.arxiv_2303_17052.isAblowitzLadikSolution_iff_unnormLaxCompatibility`: unnormalized
  Lax compatibility.
* `Papers.arxiv_2303_17052.standingWave`, `Papers.arxiv_2303_17052.IsStandingWaveProfile`:
  standing waves.
* `Papers.arxiv_2303_17052.conservedF0`, `Papers.arxiv_2303_17052.conservedF1`,
  `Papers.arxiv_2303_17052.conservedF0_eq`, `Papers.arxiv_2303_17052.conservedF1_eq`:
  discrete invariants.

## Source correspondence

* `ALwaves.tex` Section 1 (`\label{sec:1}`, `\eqref{al}`--`\eqref{nls}`).
* `ALwaves.tex` Section 2 (`\label{sec:2}`, `\eqref{lax-intro}`, Remark `\ref{rem-lax}`,
  `\eqref{2.1}`--`\eqref{2.2-2}`, Lemma `\ref{lem-conserved}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_17052

open Complex Filter Topology

/-! ### Helper for $2 \times 2$ complex matrices -/

/-- Construct a $2 \times 2$ complex matrix from its four entries without `!![...]` literals. -/
def mat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

@[simp]
theorem mat2_apply_zero_zero (a b c d : ℂ) : mat2 a b c d 0 0 = a := rfl

@[simp]
theorem mat2_apply_zero_one (a b c d : ℂ) : mat2 a b c d 0 1 = b := rfl

@[simp]
theorem mat2_apply_one_zero (a b c d : ℂ) : mat2 a b c d 1 0 = c := rfl

@[simp]
theorem mat2_apply_one_one (a b c d : ℂ) : mat2 a b c d 1 1 = d := rfl

theorem mat2_mulVec (a b c d : ℂ) (v : Fin 2 → ℂ) :
    Matrix.mulVec (mat2 a b c d) v = fun i ↦ (match i with
      | 0 => a * v 0 + b * v 1
      | 1 => c * v 0 + d * v 1) := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem mat2_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
           (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem mat2_sub (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mat2 a₁ b₁ c₁ d₁ - mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-! ### Ablowitz--Ladik equation and continuum limit -/

/-- Classical solution predicate for the normalized focusing Ablowitz--Ladik equation
$i \dot{u}_n + (1 + |u_n|^2)(u_{n+1} + u_{n-1}) = 0$ on $\mathbb{R} \times \mathbb{Z}$. -/
def IsAblowitzLadikSolution (u : ℝ → ℤ → ℂ) : Prop :=
  ∀ (n : ℤ) (t : ℝ),
    HasDerivAt (fun s ↦ u s n)
      (I * (1 + (normSq (u t n) : ℂ)) * (u t (n + 1) + u t (n - 1))) t

theorem isAblowitzLadikSolution_iff_add_eq_zero (u : ℝ → ℤ → ℂ) :
    IsAblowitzLadikSolution u ↔
      ∀ (n : ℤ) (t : ℝ),
        DifferentiableAt ℝ (fun s ↦ u s n) t ∧
          I * deriv (fun s ↦ u s n) t +
            (1 + (normSq (u t n) : ℂ)) * (u t (n + 1) + u t (n - 1)) = 0 := by
  constructor
  · intro hu n t
    have hd := hu n t
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    linear_combination (1 + (normSq (u t n) : ℂ)) * (u t (n + 1) + u t (n - 1)) * I_sq
  · intro hu n t
    obtain ⟨hd, heq⟩ := hu n t
    refine hd.hasDerivAt.congr_deriv ?_
    linear_combination -I * heq + deriv (fun s ↦ u s n) t * I_sq

/-- Continuum-limit wave-packet ansatz centered at $(X, T)$:
$w_\varepsilon(m, s) = \varepsilon \mathfrak{u}(X + \varepsilon m, T + \varepsilon^2 s) e^{2is}$. -/
noncomputable def continuumPacket (uCont : ℝ → ℝ → ℂ) (X T ε s : ℝ) (m : ℤ) : ℂ :=
  (ε : ℂ) * uCont (X + ε * m) (T + ε ^ 2 * s) * exp (2 * I * s)

theorem continuumPacket_def (uCont : ℝ → ℝ → ℂ) (X T ε s : ℝ) (m : ℤ) :
    continuumPacket uCont X T ε s m =
      (ε : ℂ) * uCont (X + ε * m) (T + ε ^ 2 * s) * exp (2 * I * s) :=
  rfl

private theorem lhopital_zero_nhdsNE_complex {a : ℝ} {l : ℂ}
    {f f' : ℝ → ℂ} {g g' : ℝ → ℝ}
    (hff' : ∀ᶠ x in 𝓝[≠] a, HasDerivAt f (f' x) x)
    (hgg' : ∀ᶠ x in 𝓝[≠] a, HasDerivAt g (g' x) x)
    (hg' : ∀ᶠ x in 𝓝[≠] a, g' x ≠ 0)
    (hfa : Tendsto f (𝓝[≠] a) (𝓝 0))
    (hga : Tendsto g (𝓝[≠] a) (𝓝 0))
    (hdiv : Tendsto (fun x ↦ f' x / (g' x : ℂ)) (𝓝[≠] a) (𝓝 l)) :
    Tendsto (fun x ↦ f x / (g x : ℂ)) (𝓝[≠] a) (𝓝 l) := by
  have hre_f' : ∀ᶠ x in 𝓝[≠] a, HasDerivAt (fun t ↦ (f t).re) (f' x).re x :=
    hff'.mono fun x hx ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hx
  have him_f' : ∀ᶠ x in 𝓝[≠] a, HasDerivAt (fun t ↦ (f t).im) (f' x).im x :=
    hff'.mono fun x hx ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hx
  have hre_fa : Tendsto (fun t ↦ (f t).re) (𝓝[≠] a) (𝓝 0) := by
    rw [← Complex.zero_re]
    exact Complex.continuous_re.continuousAt.tendsto.comp hfa
  have him_fa : Tendsto (fun t ↦ (f t).im) (𝓝[≠] a) (𝓝 0) := by
    rw [← Complex.zero_im]
    exact Complex.continuous_im.continuousAt.tendsto.comp hfa
  have hre_div : Tendsto (fun x ↦ (f' x).re / g' x) (𝓝[≠] a) (𝓝 l.re) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp hdiv
    refine h.congr ?_
    intro x
    simp [Complex.div_ofReal]
  have him_div : Tendsto (fun x ↦ (f' x).im / g' x) (𝓝[≠] a) (𝓝 l.im) := by
    have h := Complex.continuous_im.continuousAt.tendsto.comp hdiv
    refine h.congr ?_
    intro x
    simp [Complex.div_ofReal]
  have hre_lim := HasDerivAt.lhopital_zero_nhdsNE hre_f' hgg' hg' hre_fa hga hre_div
  have him_lim := HasDerivAt.lhopital_zero_nhdsNE him_f' hgg' hg' him_fa hga him_div
  have hcomb : Tendsto (fun x ↦ (((f x).re / g x : ℝ) : ℂ) + (((f x).im / g x : ℝ) : ℂ) * I)
      (𝓝[≠] a) (𝓝 ((l.re : ℂ) + (l.im : ℂ) * I)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hre_lim).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp him_lim).mul_const I)
  rw [Complex.re_add_im] at hcomb
  refine hcomb.congr ?_
  intro x
  apply Complex.ext <;> simp [Complex.div_ofReal]

/-- Formal $\mathcal{O}(\varepsilon^3)$ continuum limit of the Ablowitz--Ladik equation: for any
$C^2$ wave packet $\mathfrak{u}(X, T)$, the $\varepsilon^{-3}$-rescaled Ablowitz--Ladik residual
of `continuumPacket uCont X T ε` converges as $\varepsilon \to 0$ ($\varepsilon \neq 0$) to the
focusing NLS residual
$i \partial_T \mathfrak{u}(X, T) + \partial_X^2 \mathfrak{u}(X, T) +
2|\mathfrak{u}(X, T)|^2 \mathfrak{u}(X, T)$. -/
theorem continuumLimit_nls {uCont : ℝ → ℝ → ℂ}
    (hu : ContDiff ℝ 2 (Function.uncurry uCont)) (X T : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        (ε : ℂ)⁻¹ ^ 3 *
          (I * deriv (fun s ↦ continuumPacket uCont X T ε s 0) 0 +
            (1 + (normSq (continuumPacket uCont X T ε 0 0) : ℂ)) *
              (continuumPacket uCont X T ε 0 1 + continuumPacket uCont X T ε 0 (-1))))
      (𝓝[≠] 0)
      (𝓝 (I * deriv (fun τ ↦ uCont X τ) T +
        deriv (deriv (fun ξ ↦ uCont ξ T)) X +
        2 * (normSq (uCont X T) : ℂ) * uCont X T)) := by
  have huX : ContDiff ℝ 2 (fun ξ ↦ uCont ξ T) :=
    hu.comp (contDiff_id.prodMk contDiff_const)
  have huT : Differentiable ℝ (fun τ ↦ uCont X τ) :=
    (hu.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)
  have hderiv_s : ∀ ε : ℝ,
      deriv (fun s ↦ continuumPacket uCont X T ε s 0) 0 =
        (ε : ℂ) ^ 3 * deriv (fun τ ↦ uCont X τ) T + 2 * I * (ε : ℂ) * uCont X T := by
    intro ε
    have hτ : HasDerivAt (fun s : ℝ ↦ T + ε ^ 2 * s) (ε ^ 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (ε ^ 2)).const_add T
    have hu0 : HasDerivAt (fun τ ↦ uCont (X + ε * ((0 : ℤ) : ℝ)) τ)
        (deriv (fun τ ↦ uCont X τ) T) (T + ε ^ 2 * 0) := by
      simp only [Int.cast_zero, mul_zero, add_zero]
      exact huT.differentiableAt.hasDerivAt
    have hu_comp : HasDerivAt (fun s : ℝ ↦ uCont (X + ε * ((0 : ℤ) : ℝ)) (T + ε ^ 2 * s))
        ((ε ^ 2 : ℝ) • deriv (fun τ ↦ uCont X τ) T) 0 :=
      HasDerivAt.scomp (0 : ℝ) hu0 hτ
    have hexp : HasDerivAt (fun s : ℝ ↦ exp (2 * I * (s : ℂ))) (2 * I) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * I * (s : ℂ)) (2 * I) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (2 * I)
      simpa using hlin.cexp
    have hmul : HasDerivAt (fun s ↦ continuumPacket uCont X T ε s 0)
        ((ε : ℂ) * ((ε ^ 2 : ℝ) • deriv (fun τ ↦ uCont X τ) T) * exp (2 * I * ((0 : ℝ) : ℂ)) +
          (ε : ℂ) * uCont (X + ε * ((0 : ℤ) : ℝ)) (T + ε ^ 2 * 0) * (2 * I)) 0 :=
      (hu_comp.const_mul (ε : ℂ)).mul hexp
    rw [hmul.deriv]
    simp only [Int.cast_zero, mul_zero, add_zero, ofReal_zero, exp_zero, mul_one,
      Complex.real_smul, ofReal_pow]
    ring
  have hsecond : Tendsto
      (fun ε : ℝ ↦
        ((ε : ℂ)⁻¹ ^ 2) * (uCont (X + ε) T - 2 * uCont X T + uCont (X - ε) T))
      (𝓝[≠] 0) (𝓝 (deriv (deriv (fun ξ ↦ uCont ξ T)) X)) := by
    let g : ℝ → ℂ := fun ξ ↦ uCont ξ T
    have hg1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.1 huX).2.2
    have hg_diff : Differentiable ℝ g := huX.differentiable (by decide)
    have hg'_diff : Differentiable ℝ (deriv g) := hg1.differentiable (by decide)
    have hslope_pos : Tendsto (fun ε : ℝ ↦ (ε : ℂ)⁻¹ * (deriv g (X + ε) - deriv g X))
        (𝓝[≠] 0) (𝓝 (deriv (deriv g) X)) := by
      have hs := (hg'_diff.differentiableAt (x := X)).hasDerivAt.tendsto_slope_zero
      refine hs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      rw [Complex.real_smul, ofReal_inv]
    have hslope_neg : Tendsto (fun ε : ℝ ↦ (-ε : ℂ)⁻¹ * (deriv g (X - ε) - deriv g X))
        (𝓝[≠] 0) (𝓝 (deriv (deriv g) X)) := by
      have hs := (hg'_diff.differentiableAt (x := X)).hasDerivAt.tendsto_slope_zero
      have hneg_cont : Continuous (fun ε : ℝ ↦ -ε) := continuous_neg
      have hneg0 : Tendsto (fun ε : ℝ ↦ -ε) (𝓝 0) (𝓝 0) := by
        simpa using hneg_cont.tendsto 0
      have hneg : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[≠] 0) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hneg0.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun _ hx ↦ neg_ne_zero.2 hx⟩
      refine (hs.comp hneg).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp only [Function.comp_def, Complex.real_smul, ofReal_inv, ofReal_neg, ← sub_eq_add_neg]
    have hnum_deriv : ∀ ε : ℝ,
        HasDerivAt (fun x : ℝ ↦ g (X + x) - 2 * g X + g (X - x))
          (deriv g (X + ε) - deriv g (X - ε)) ε := by
      intro ε
      have h1 : HasDerivAt (fun x : ℝ ↦ g (X + x)) (deriv g (X + ε)) ε :=
        (HasDerivAt.scomp ε (hg_diff.differentiableAt (x := X + ε)).hasDerivAt
          ((hasDerivAt_id ε).const_add X)).congr_deriv (one_smul ℝ _)
      have h2 : HasDerivAt (fun x : ℝ ↦ g (X - x)) (-deriv g (X - ε)) ε :=
        (HasDerivAt.scomp ε (hg_diff.differentiableAt (x := X - ε)).hasDerivAt
          ((hasDerivAt_id ε).const_sub X)).congr_deriv (neg_one_smul ℝ _)
      exact ((h1.sub_const (2 * g X)).add h2).congr_deriv (by ring)
    have hden_deriv : ∀ ε : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ε) ε := by
      intro ε
      simpa using hasDerivAt_pow 2 ε
    have hratio : Tendsto
        (fun ε : ℝ ↦ (deriv g (X + ε) - deriv g (X - ε)) / ((2 * ε : ℝ) : ℂ))
        (𝓝[≠] 0) (𝓝 (deriv (deriv g) X)) := by
      have havg := (hslope_pos.add hslope_neg).const_mul (1 / 2 : ℂ)
      have hlim : (1 / 2 : ℂ) * (deriv (deriv g) X + deriv (deriv g) X) =
          deriv (deriv g) X := by ring
      rw [hlim] at havg
      refine havg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
      have hεc : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε
      push_cast
      field_simp [hεc]
      ring
    have hfa : Tendsto (fun x : ℝ ↦ g (X + x) - 2 * g X + g (X - x)) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : g (X + 0) - 2 * g X + g (X - 0) = 0 := by simp only [g, add_zero, sub_zero]; ring
      rw [← h0]
      exact ((hnum_deriv 0).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hga : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have hpow : Continuous (fun x : ℝ ↦ x ^ 2) := continuous_pow 2
      have hga0 : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using hpow.tendsto 0
      exact hga0.mono_left nhdsWithin_le_nhds
    have hlhop := lhopital_zero_nhdsNE_complex
      (Eventually.of_forall hnum_deriv) (Eventually.of_forall hden_deriv)
      (by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
        exact mul_ne_zero two_ne_zero hε)
      hfa hga hratio
    refine hlhop.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp only [g, ofReal_pow]
    ring
  have hnonlin : Tendsto
      (fun ε : ℝ ↦
        (normSq (uCont X T) : ℂ) * (uCont (X + ε) T + uCont (X - ε) T))
      (𝓝[≠] 0) (𝓝 (2 * (normSq (uCont X T) : ℂ) * uCont X T)) := by
    have hc : Continuous (fun ξ ↦ uCont ξ T) := huX.continuous
    have hadd : Continuous (fun ε : ℝ ↦ X + ε) := continuous_const.add continuous_id
    have hsub : Continuous (fun ε : ℝ ↦ X - ε) := continuous_const.sub continuous_id
    have hp : Tendsto (fun ε : ℝ ↦ uCont (X + ε) T) (𝓝[≠] 0) (𝓝 (uCont X T)) :=
      (hc.tendsto X).comp (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hadd.tendsto 0))
    have hn : Tendsto (fun ε : ℝ ↦ uCont (X - ε) T) (𝓝[≠] 0) (𝓝 (uCont X T)) :=
      (hc.tendsto X).comp (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hsub.tendsto 0))
    have hsum : Tendsto (fun ε : ℝ ↦ (normSq (uCont X T) : ℂ) *
        (uCont (X + ε) T + uCont (X - ε) T))
        (𝓝[≠] 0) (𝓝 ((normSq (uCont X T) : ℂ) * (uCont X T + uCont X T))) :=
      (tendsto_const_nhds (x := (normSq (uCont X T) : ℂ))).mul (hp.add hn)
    have hring : (normSq (uCont X T) : ℂ) * (uCont X T + uCont X T) =
        2 * (normSq (uCont X T) : ℂ) * uCont X T := by ring
    rwa [hring] at hsum
  have hcomb : Tendsto
      (fun ε : ℝ ↦
        I * deriv (fun τ ↦ uCont X τ) T +
        ((ε : ℂ)⁻¹ ^ 2) * (uCont (X + ε) T - 2 * uCont X T + uCont (X - ε) T) +
        (normSq (uCont X T) : ℂ) * (uCont (X + ε) T + uCont (X - ε) T))
      (𝓝[≠] 0)
      (𝓝 (I * deriv (fun τ ↦ uCont X τ) T +
        deriv (deriv (fun ξ ↦ uCont ξ T)) X +
        2 * (normSq (uCont X T) : ℂ) * uCont X T)) :=
    (tendsto_const_nhds.add hsecond).add hnonlin
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  rw [hderiv_s ε]
  simp only [continuumPacket, Int.cast_zero, mul_zero, add_zero, ofReal_zero, exp_zero, mul_one,
    Int.cast_one, Int.cast_neg, mul_neg]
  have hnorm : normSq ((ε : ℂ) * uCont X T) = ε ^ 2 * normSq (uCont X T) := by
    rw [normSq_mul, normSq_ofReal, sq]
  rw [hnorm]
  push_cast
  have hεc : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε
  simp only [inv_pow]
  field_simp [hεc]
  ring_nf
  simp only [I_sq]
  ring

/-! ### Non-standard and unnormalized Lax pairs -/

/-- Spatial Lax matrix
$U(u, \lambda) = (1 + |u|^2)^{-1/2}
\begin{pmatrix} \lambda & u \\ -\bar{u} & \lambda^{-1} \end{pmatrix}$
for the non-standard Lax pair of the Ablowitz--Ladik equation. -/
noncomputable def laxSpaceMatrix (u lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let s : ℂ := ((Real.sqrt (1 + normSq u) : ℝ) : ℂ)⁻¹
  mat2 (s * lam) (s * u) (-s * starRingEnd ℂ u) (s * lam⁻¹)

theorem laxSpaceMatrix_def (u lam : ℂ) :
    laxSpaceMatrix u lam =
      let s : ℂ := ((Real.sqrt (1 + normSq u) : ℝ) : ℂ)⁻¹
      mat2 (s * lam) (s * u) (-s * starRingEnd ℂ u) (s * lam⁻¹) :=
  rfl

theorem laxSpaceMatrix_mulVec (u lam : ℂ) (v : Fin 2 → ℂ) :
    Matrix.mulVec (laxSpaceMatrix u lam) v = fun i ↦
      let s : ℂ := ((Real.sqrt (1 + normSq u) : ℝ) : ℂ)⁻¹
      match i with
      | 0 => s * lam * v 0 + s * u * v 1
      | 1 => (-s * starRingEnd ℂ u) * v 0 + s * lam⁻¹ * v 1 :=
  mat2_mulVec _ _ _ _ v

/-- Temporal Lax matrix $V(u_n, u_{n-1}, \lambda)$ for the non-standard Lax pair. -/
noncomputable def laxTimeMatrix (u um1 lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let w : ℂ := (1 / 2 : ℂ) * (lam ^ 2 + lam⁻¹ ^ 2 + u * starRingEnd ℂ um1 +
    starRingEnd ℂ u * um1)
  mat2 (I * w) (I * (lam * u - lam⁻¹ * um1))
       (I * (-lam * starRingEnd ℂ um1 + lam⁻¹ * starRingEnd ℂ u)) (-I * w)

theorem laxTimeMatrix_def (u um1 lam : ℂ) :
    laxTimeMatrix u um1 lam =
      let w : ℂ := (1 / 2 : ℂ) * (lam ^ 2 + lam⁻¹ ^ 2 + u * starRingEnd ℂ um1 +
        starRingEnd ℂ u * um1)
      mat2 (I * w) (I * (lam * u - lam⁻¹ * um1))
           (I * (-lam * starRingEnd ℂ um1 + lam⁻¹ * starRingEnd ℂ u)) (-I * w) :=
  rfl

theorem laxTimeMatrix_mulVec (u um1 lam : ℂ) (v : Fin 2 → ℂ) :
    Matrix.mulVec (laxTimeMatrix u um1 lam) v = fun i ↦
      let w : ℂ := (1 / 2 : ℂ) * (lam ^ 2 + lam⁻¹ ^ 2 + u * starRingEnd ℂ um1 +
        starRingEnd ℂ u * um1)
      match i with
      | 0 => I * w * v 0 + I * (lam * u - lam⁻¹ * um1) * v 1
      | 1 => I * (-lam * starRingEnd ℂ um1 + lam⁻¹ * starRingEnd ℂ u) * v 0 + (-I * w) * v 1 :=
  mat2_mulVec _ _ _ _ v

/-- Classical solution predicate for the non-standard Lax pair
$\varphi_{n+1} = U(u_n, \lambda) \varphi_n$, $\dot{\varphi}_n = V(u_n, \lambda) \varphi_n$. -/
def IsLaxPairSolution (u : ℝ → ℤ → ℂ) (lam : ℂ) (φ : ℝ → ℤ → Fin 2 → ℂ) : Prop :=
  (∀ (n : ℤ) (t : ℝ), φ t (n + 1) = Matrix.mulVec (laxSpaceMatrix (u t n) lam) (φ t n)) ∧
  (∀ (n : ℤ) (t : ℝ) (i : Fin 2),
    HasDerivAt (fun s ↦ φ s n i)
      (Matrix.mulVec (laxTimeMatrix (u t n) (u t (n - 1)) lam) (φ t n) i) t)

/-- Unnormalized spatial Lax matrix for the Ablowitz--Ladik equation. -/
noncomputable def unnormLaxSpaceMatrix (u lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 lam u (-starRingEnd ℂ u) lam⁻¹

theorem unnormLaxSpaceMatrix_def (u lam : ℂ) :
    unnormLaxSpaceMatrix u lam = mat2 lam u (-starRingEnd ℂ u) lam⁻¹ :=
  rfl

/-- Unnormalized temporal Lax matrix for the Ablowitz--Ladik equation. -/
noncomputable def unnormLaxTimeMatrix (u um1 lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let w : ℂ := (1 / 2 : ℂ) * (lam ^ 2 + lam⁻¹ ^ 2) + u * starRingEnd ℂ um1
  let w' : ℂ := -(1 / 2 : ℂ) * (lam ^ 2 + lam⁻¹ ^ 2) - starRingEnd ℂ u * um1
  mat2 (I * w) (I * (lam * u - lam⁻¹ * um1))
       (I * (-lam * starRingEnd ℂ um1 + lam⁻¹ * starRingEnd ℂ u)) (I * w')

theorem unnormLaxTimeMatrix_def (u um1 lam : ℂ) :
    unnormLaxTimeMatrix u um1 lam =
      let w : ℂ := (1 / 2 : ℂ) * (lam ^ 2 + lam⁻¹ ^ 2) + u * starRingEnd ℂ um1
      let w' : ℂ := -(1 / 2 : ℂ) * (lam ^ 2 + lam⁻¹ ^ 2) - starRingEnd ℂ u * um1
      mat2 (I * w) (I * (lam * u - lam⁻¹ * um1))
           (I * (-lam * starRingEnd ℂ um1 + lam⁻¹ * starRingEnd ℂ u)) (I * w') :=
  rfl

/-- Classical solution predicate for the unnormalized Lax pair. -/
def IsUnnormLaxPairSolution (u : ℝ → ℤ → ℂ) (lam : ℂ) (φ : ℝ → ℤ → Fin 2 → ℂ) : Prop :=
  (∀ (n : ℤ) (t : ℝ),
    φ t (n + 1) = Matrix.mulVec (unnormLaxSpaceMatrix (u t n) lam) (φ t n)) ∧
  (∀ (n : ℤ) (t : ℝ) (i : Fin 2),
    HasDerivAt (fun s ↦ φ s n i)
      (Matrix.mulVec (unnormLaxTimeMatrix (u t n) (u t (n - 1)) lam) (φ t n) i) t)

private theorem hasDerivAt_inv_sqrt_one_add_normSq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ((Real.sqrt (1 + normSq (f s)) : ℝ) : ℂ)⁻¹)
      ((-(1 / 2 : ℂ) * (f' * starRingEnd ℂ (f t) + f t * starRingEnd ℂ f')) *
        ((Real.sqrt (1 + normSq (f t)) : ℝ) : ℂ)⁻¹ ^ 3) t := by
  have hre : HasDerivAt (fun s ↦ (f s).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun s ↦ (f s).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hnorm_real : HasDerivAt (fun s ↦ 1 + normSq (f s))
      (2 * (f t).re * f'.re + 2 * (f t).im * f'.im) t := by
    have hns : (fun s ↦ 1 + normSq (f s)) = fun s ↦ 1 + ((f s).re ^ 2 + (f s).im ^ 2) :=
      funext fun s ↦ by rw [normSq_apply, sq, sq]
    rw [hns]
    exact (((hre.pow 2).add (him.pow 2)).const_add 1).congr_deriv (by ring)
  have hpos : 0 < 1 + normSq (f t) := by positivity [normSq_nonneg (f t)]
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (1 + normSq (f s)))
      ((2 * (f t).re * f'.re + 2 * (f t).im * f'.im) /
        (2 * Real.sqrt (1 + normSq (f t)))) t :=
    hnorm_real.sqrt hpos.ne'
  have hinv_real : HasDerivAt (fun s ↦ (Real.sqrt (1 + normSq (f s)))⁻¹)
      (-((2 * (f t).re * f'.re + 2 * (f t).im * f'.im) /
        (2 * Real.sqrt (1 + normSq (f t)))) /
        (Real.sqrt (1 + normSq (f t))) ^ 2) t :=
    hsqrt.inv (Real.sqrt_ne_zero'.2 hpos)
  simpa only [ofReal_inv] using hinv_real.ofReal_comp.congr_deriv (by
    have hre_eq : ((2 * (f t).re * f'.re + 2 * (f t).im * f'.im : ℝ) : ℂ) =
        f' * starRingEnd ℂ (f t) + f t * starRingEnd ℂ f' := by
      apply Complex.ext <;> simp <;> ring
    rw [ofReal_div, ofReal_neg, ofReal_div, ofReal_mul, ofReal_ofNat, ofReal_pow, hre_eq]
    ring)

/-- Zero-curvature compatibility $\dot{U}_n + U_n V_n = V_{n+1} U_n$ holds for the non-standard
Lax pair if and only if $u$ solves the Ablowitz--Ladik equation (for $\lambda \neq 0$). -/
theorem isAblowitzLadikSolution_iff_laxCompatibility {u : ℝ → ℤ → ℂ}
    {lam : ℂ} (hlam : lam ≠ 0) :
    IsAblowitzLadikSolution u ↔
      ∀ (n : ℤ) (t : ℝ) (i j : Fin 2),
        HasDerivAt (fun s ↦ laxSpaceMatrix (u s n) lam i j)
          ((laxTimeMatrix (u t (n + 1)) (u t n) lam * laxSpaceMatrix (u t n) lam -
            laxSpaceMatrix (u t n) lam * laxTimeMatrix (u t n) (u t (n - 1)) lam) i j) t := by
  have hnorm_pos : ∀ z : ℂ, 0 < 1 + normSq z := fun z ↦ by positivity [normSq_nonneg z]
  have hsqrt_ne : ∀ z : ℂ, ((Real.sqrt (1 + normSq z) : ℝ) : ℂ) ≠ 0 := fun z ↦
    ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (hnorm_pos z))
  have hsqrt_sq : ∀ z : ℂ, ((Real.sqrt (1 + normSq z) : ℝ) : ℂ) ^ 2 = (1 + normSq z : ℂ) := by
    intro z
    rw [← ofReal_pow, Real.sq_sqrt (hnorm_pos z).le]
    push_cast
    rfl
  constructor
  · intro hu n t i j
    set un := u t n
    set unp1 := u t (n + 1)
    set unm1 := u t (n - 1)
    have hdu : HasDerivAt (fun s ↦ u s n)
        (I * (1 + (normSq un : ℂ)) * (unp1 + unm1)) t := hu n t
    have hs := hasDerivAt_inv_sqrt_one_add_normSq hdu
    set s0 : ℂ := ((Real.sqrt (1 + normSq un) : ℝ) : ℂ)⁻¹
    have hns : (normSq un : ℂ) = un * starRingEnd ℂ un := by rw [mul_conj]
    have h1p : (1 + (normSq un : ℂ)) = s0⁻¹ ^ 2 := by rw [inv_inv, hsqrt_sq]
    have hs_simp : (-(1 / 2 : ℂ) *
        ((I * (1 + (normSq un : ℂ)) * (unp1 + unm1)) * starRingEnd ℂ un +
          un * starRingEnd ℂ (I * (1 + (normSq un : ℂ)) * (unp1 + unm1)))) * s0 ^ 3 =
        -(1 / 2 : ℂ) * I * ((unp1 + unm1) * starRingEnd ℂ un -
          un * (starRingEnd ℂ unp1 + starRingEnd ℂ unm1)) * s0 := by
      simp only [map_mul, conj_I, conj_ofReal, map_add, map_one]
      rw [h1p]
      have hs0 : s0 ≠ 0 := inv_ne_zero (hsqrt_ne un)
      field_simp [hs0]
      ring
    rw [hs_simp] at hs
    fin_cases i <;> fin_cases j <;> dsimp [mat2]
    · refine (hs.mul_const lam).congr_deriv ?_
      simp only [laxTimeMatrix, laxSpaceMatrix, mat2_mul]
      dsimp [mat2]
      field_simp [hlam]
      ring
    · refine (hs.mul hdu).congr_deriv ?_
      simp only [laxTimeMatrix, laxSpaceMatrix, mat2_mul]
      dsimp [mat2]
      rw [hns]
      field_simp [hlam]
      ring
    · refine (hs.neg.mul hdu.star).congr_deriv ?_
      simp only [laxTimeMatrix, laxSpaceMatrix, mat2_mul]
      dsimp [mat2]
      change -(-(1 / 2 : ℂ) * I * ((unp1 + unm1) * starRingEnd ℂ un -
          un * (starRingEnd ℂ unp1 + starRingEnd ℂ unm1)) * s0) * starRingEnd ℂ un +
          -s0 * starRingEnd ℂ (I * (1 + (normSq un : ℂ)) * (unp1 + unm1)) = _
      simp only [map_mul, conj_I, conj_ofReal, map_add, map_one]
      rw [hns]
      field_simp [hlam]
      ring
    · refine (hs.mul_const lam⁻¹).congr_deriv ?_
      simp only [laxTimeMatrix, laxSpaceMatrix, mat2_mul]
      dsimp [mat2]
      field_simp [hlam]
      ring
  · intro hcompat n t
    set un := u t n
    set unp1 := u t (n + 1)
    set unm1 := u t (n - 1)
    have hu_diff : DifferentiableAt ℝ (fun s ↦ u s n) t := by
      have hd00 := (hcompat n t 0 0).differentiableAt
      have hd01 := (hcompat n t 0 1).differentiableAt
      have h00_ne : laxSpaceMatrix (u t n) lam 0 0 ≠ 0 := by
        simp only [laxSpaceMatrix_def, mat2_apply_zero_zero]
        exact mul_ne_zero (inv_ne_zero (hsqrt_ne un)) hlam
      have hdiv_eq : (fun s ↦ u s n) =
          fun s ↦ lam * (laxSpaceMatrix (u s n) lam 0 1 / laxSpaceMatrix (u s n) lam 0 0) := by
        ext s
        simp only [laxSpaceMatrix_def, mat2_apply_zero_zero, mat2_apply_zero_one]
        have hs_ne : ((Real.sqrt (1 + normSq (u s n)) : ℝ) : ℂ) ≠ 0 := hsqrt_ne (u s n)
        field_simp [hs_ne, hlam]
      rw [hdiv_eq]
      exact (hd01.div hd00 h00_ne).const_mul lam
    have hdu := hu_diff.hasDerivAt
    set u' := deriv (fun s ↦ u s n) t
    have hdu' : HasDerivAt (fun s ↦ u s n) u' t := hdu
    have hs := hasDerivAt_inv_sqrt_one_add_normSq hdu'
    set s0 : ℂ := ((Real.sqrt (1 + normSq un) : ℝ) : ℂ)⁻¹
    have hs0 : s0 ≠ 0 := inv_ne_zero (hsqrt_ne un)
    have hns : (normSq un : ℂ) = un * starRingEnd ℂ un := by rw [mul_conj]
    have h00 := (hcompat n t 0 0).unique (hs.mul_const lam)
    have h01 := (hcompat n t 0 1).unique (hs.mul hdu')
    simp only [laxTimeMatrix, laxSpaceMatrix, mat2_mul, mat2_sub,
      mat2_apply_zero_zero, mat2_apply_zero_one] at h00 h01
    have hs_eq : ((Real.sqrt (1 + normSq (u t n)) : ℝ) : ℂ)⁻¹ = s0 := rfl
    rw [hs_eq] at h00 h01
    have hs_deriv : (-(1 / 2 : ℂ) * (u' * starRingEnd ℂ un + un * starRingEnd ℂ u')) * s0 ^ 3 =
        -(1 / 2 : ℂ) * I * ((unp1 + unm1) * starRingEnd ℂ un -
          un * (starRingEnd ℂ unp1 + starRingEnd ℂ unm1)) * s0 := by
      apply mul_right_cancel₀ hlam
      rw [← h00]
      dsimp only [un, unp1, unm1]
      field_simp [hlam]
      ring
    have hu'_eq : u' = I * (1 + (normSq un : ℂ)) * (unp1 + unm1) := by
      have hstep : I * (1 / 2 * (lam ^ 2 + lam⁻¹ ^ 2 + unp1 * starRingEnd ℂ un +
          starRingEnd ℂ unp1 * un)) * (s0 * un) +
          I * (lam * unp1 - lam⁻¹ * un) * (s0 * lam⁻¹) -
          (s0 * lam * (I * (lam * un - lam⁻¹ * unm1)) +
            s0 * un * (-I * (1 / 2 * (lam ^ 2 + lam⁻¹ ^ 2 + un * starRingEnd ℂ unm1 +
              starRingEnd ℂ un * unm1)))) =
          (-(1 / 2 : ℂ) * I * ((unp1 + unm1) * starRingEnd ℂ un -
            un * (starRingEnd ℂ unp1 + starRingEnd ℂ unm1)) * s0) * un + s0 * u' := by
        dsimp only [un, unp1, unm1] at h01 hs_deriv ⊢
        linear_combination h01 + u t n * hs_deriv
      have hmul_s0 : (-(1 / 2 : ℂ) * I * ((unp1 + unm1) * starRingEnd ℂ un -
          un * (starRingEnd ℂ unp1 + starRingEnd ℂ unm1)) * s0) * un + s0 * u' =
          s0 * (I * (1 + (normSq un : ℂ)) * (unp1 + unm1)) +
          (-(1 / 2 : ℂ) * I * ((unp1 + unm1) * starRingEnd ℂ un -
          un * (starRingEnd ℂ unp1 + starRingEnd ℂ unm1)) * s0) * un := by
        rw [← hstep]
        dsimp only [un, unp1, unm1]
        rw [← mul_conj]
        field_simp [hlam]
        ring
      have hsu : s0 * u' = s0 * (I * (1 + (normSq un : ℂ)) * (unp1 + unm1)) := by
        linear_combination hmul_s0
      exact mul_left_cancel₀ hs0 hsu
    rw [hu'_eq] at hdu'
    exact hdu'

/-- Zero-curvature compatibility for the unnormalized Ablowitz--Ladik Lax pair. -/
theorem isAblowitzLadikSolution_iff_unnormLaxCompatibility {u : ℝ → ℤ → ℂ}
    {lam : ℂ} (hlam : lam ≠ 0) :
    IsAblowitzLadikSolution u ↔
      ∀ (n : ℤ) (t : ℝ) (i j : Fin 2),
        HasDerivAt (fun s ↦ unnormLaxSpaceMatrix (u s n) lam i j)
          ((unnormLaxTimeMatrix (u t (n + 1)) (u t n) lam * unnormLaxSpaceMatrix (u t n) lam -
            unnormLaxSpaceMatrix (u t n) lam *
              unnormLaxTimeMatrix (u t n) (u t (n - 1)) lam) i j) t := by
  constructor
  · intro hu n t i j
    set un := u t n
    have hns : (normSq un : ℂ) = un * starRingEnd ℂ un := by rw [mul_conj]
    have hdu := hu n t
    fin_cases i <;> fin_cases j <;> dsimp [mat2]
    · refine (hasDerivAt_const t lam).congr_deriv ?_
      simp only [unnormLaxTimeMatrix, unnormLaxSpaceMatrix, mat2_mul]
      dsimp [mat2]
      field_simp [hlam]
      ring
    · refine hdu.congr_deriv ?_
      simp only [unnormLaxTimeMatrix, unnormLaxSpaceMatrix, mat2_mul]
      dsimp [mat2]
      change I * (1 + (normSq un : ℂ)) * (u t (n + 1) + u t (n - 1)) = _
      rw [hns]
      field_simp [hlam]
      ring
    · refine hdu.star.neg.congr_deriv ?_
      simp only [unnormLaxTimeMatrix, unnormLaxSpaceMatrix, mat2_mul]
      dsimp [mat2]
      change -starRingEnd ℂ (I * (1 + (normSq un : ℂ)) * (u t (n + 1) + u t (n - 1))) = _
      simp only [map_mul, conj_I, conj_ofReal, map_add, map_one]
      rw [hns]
      field_simp [hlam]
      ring
    · refine (hasDerivAt_const t lam⁻¹).congr_deriv ?_
      simp only [unnormLaxTimeMatrix, unnormLaxSpaceMatrix, mat2_mul]
      dsimp [mat2]
      field_simp [hlam]
      ring
  · intro hcompat n t
    have hdu : HasDerivAt (fun s ↦ u s n)
        ((unnormLaxTimeMatrix (u t (n + 1)) (u t n) lam * unnormLaxSpaceMatrix (u t n) lam -
          unnormLaxSpaceMatrix (u t n) lam *
            unnormLaxTimeMatrix (u t n) (u t (n - 1)) lam) 0 1) t := by
      simpa only [unnormLaxSpaceMatrix_def, mat2_apply_zero_one] using hcompat n t 0 1
    simp only [unnormLaxTimeMatrix, unnormLaxSpaceMatrix, mat2_mul, mat2_sub,
      mat2_apply_zero_one] at hdu
    refine hdu.congr_deriv ?_
    have hns : (normSq (u t n) : ℂ) = u t n * starRingEnd ℂ (u t n) := by rw [mul_conj]
    rw [hns]
    field_simp [hlam]
    ring

/-! ### Standing waves and conserved quantities -/

/-- Standing-wave ansatz $u_n(t) = U_n e^{2i \omega t}$. -/
noncomputable def standingWave (U : ℤ → ℂ) (ω : ℝ) (t : ℝ) (n : ℤ) : ℂ :=
  U n * exp (2 * I * (ω : ℂ) * (t : ℂ))

theorem standingWave_def (U : ℤ → ℂ) (ω : ℝ) (t : ℝ) (n : ℤ) :
    standingWave U ω t n = U n * exp (2 * I * (ω : ℂ) * (t : ℂ)) :=
  rfl

/-- Second-order standing-wave difference equation
$(1 + |U_n|^2)(U_{n+1} + U_{n-1}) = 2 \omega U_n$. -/
def IsStandingWaveProfile (U : ℤ → ℂ) (ω : ℝ) : Prop :=
  ∀ n : ℤ, (1 + (normSq (U n) : ℂ)) * (U (n + 1) + U (n - 1)) = 2 * (ω : ℂ) * U n

/-- Standing-wave reduction: $u_n(t) = U_n e^{2i\omega t}$ solves the Ablowitz--Ladik equation
if and only if $\{U_n\}_{n \in \mathbb{Z}}$ satisfies
$(1 + |U_n|^2)(U_{n+1} + U_{n-1}) = 2 \omega U_n$. -/
theorem isAblowitzLadikSolution_standingWave_iff (U : ℤ → ℂ) (ω : ℝ) :
    IsAblowitzLadikSolution (standingWave U ω) ↔ IsStandingWaveProfile U ω := by
  have hnorm : ∀ (n : ℤ) (t : ℝ), normSq (standingWave U ω t n) = normSq (U n) := by
    intro n t
    have hexp : normSq (exp (((2 * ω * t : ℝ) : ℂ) * I)) = 1 := by
      rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
    rw [standingWave_def, normSq_mul, show (2 : ℂ) * I * (ω : ℂ) * (t : ℂ) =
      ((2 * ω * t : ℝ) : ℂ) * I by push_cast; ring, hexp, mul_one]
  constructor
  · intro hAL n
    have hd : HasDerivAt (fun s : ℝ ↦ U n * exp (2 * I * (ω : ℂ) * (s : ℂ)))
        (I * (1 + (normSq (standingWave U ω 0 n) : ℂ)) *
          (standingWave U ω 0 (n + 1) + standingWave U ω 0 (n - 1))) 0 := by
      simpa only [standingWave_def] using hAL n 0
    have hexp : HasDerivAt (fun s : ℝ ↦ U n * exp (2 * I * (ω : ℂ) * (s : ℂ)))
        (U n * (2 * I * (ω : ℂ))) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * I * (ω : ℂ) * (s : ℂ)) (2 * I * (ω : ℂ)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (2 * I * (ω : ℂ))
      simpa using hlin.cexp.const_mul (U n)
    have heq := hd.unique hexp
    simp only [standingWave_def, ofReal_zero, mul_zero, exp_zero, mul_one] at heq
    have hmul : -I * (I * (1 + (normSq (U n) : ℂ)) * (U (n + 1) + U (n - 1))) =
        -I * (U n * (2 * I * (ω : ℂ))) := congrArg (-I * ·) heq
    linear_combination hmul +
      ((1 + (normSq (U n) : ℂ)) * (U (n + 1) + U (n - 1)) - 2 * (ω : ℂ) * U n) * I_sq
  · intro hprof n t
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * I * (ω : ℂ) * (s : ℂ)) (2 * I * (ω : ℂ)) t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul (2 * I * (ω : ℂ))
    have hexp := hlin.cexp.const_mul (U n)
    refine hexp.congr_deriv ?_
    simp only [standingWave_def]
    have hnorm' : normSq (U n * exp (2 * I * (ω : ℂ) * (t : ℂ))) = normSq (U n) := hnorm n t
    rw [hnorm']
    have hn := hprof n
    calc U n * (exp (2 * I * (ω : ℂ) * (t : ℂ)) * (2 * I * (ω : ℂ)))
        = I * (2 * (ω : ℂ) * U n) * exp (2 * I * (ω : ℂ) * (t : ℂ)) := by ring
      _ = I * ((1 + (normSq (U n) : ℂ)) * (U (n + 1) + U (n - 1))) *
            exp (2 * I * (ω : ℂ) * (t : ℂ)) := by rw [hn]
      _ = I * (1 + (normSq (U n) : ℂ)) *
            (U (n + 1) * exp (2 * I * (ω : ℂ) * (t : ℂ)) +
             U (n - 1) * exp (2 * I * (ω : ℂ) * (t : ℂ))) := by ring

/-- First discrete conserved quantity
$F_0 = i (U_n \bar{U}_{n-1} - \bar{U}_n U_{n-1}) \in \mathbb{R}$. -/
def conservedF0 (U : ℤ → ℂ) (n : ℤ) : ℝ :=
  (I * (U n * starRingEnd ℂ (U (n - 1)) - starRingEnd ℂ (U n) * U (n - 1))).re

theorem conservedF0_def (U : ℤ → ℂ) (n : ℤ) :
    conservedF0 U n =
      (I * (U n * starRingEnd ℂ (U (n - 1)) - starRingEnd ℂ (U n) * U (n - 1))).re :=
  rfl

@[simp]
theorem coe_conservedF0 (U : ℤ → ℂ) (n : ℤ) :
    (conservedF0 U n : ℂ) =
      I * (U n * starRingEnd ℂ (U (n - 1)) - starRingEnd ℂ (U n) * U (n - 1)) := by
  apply Complex.ext
  · rfl
  · simp [conservedF0_def]

/-- Second discrete conserved quantity
$F_1 = \omega (U_n \bar{U}_{n-1} + \bar{U}_n U_{n-1}) - |U_n|^2 - |U_{n-1}|^2
  - |U_n|^2 |U_{n-1}|^2 \in \mathbb{R}$. -/
def conservedF1 (U : ℤ → ℂ) (ω : ℝ) (n : ℤ) : ℝ :=
  ω * (U n * starRingEnd ℂ (U (n - 1)) + starRingEnd ℂ (U n) * U (n - 1)).re -
    normSq (U n) - normSq (U (n - 1)) - normSq (U n) * normSq (U (n - 1))

theorem conservedF1_def (U : ℤ → ℂ) (ω : ℝ) (n : ℤ) :
    conservedF1 U ω n =
      ω * (U n * starRingEnd ℂ (U (n - 1)) + starRingEnd ℂ (U n) * U (n - 1)).re -
        normSq (U n) - normSq (U (n - 1)) - normSq (U n) * normSq (U (n - 1)) :=
  rfl

@[simp]
theorem coe_conservedF1 (U : ℤ → ℂ) (ω : ℝ) (n : ℤ) :
    (conservedF1 U ω n : ℂ) =
      (ω : ℂ) * (U n * starRingEnd ℂ (U (n - 1)) + starRingEnd ℂ (U n) * U (n - 1)) -
        (normSq (U n) : ℂ) - (normSq (U (n - 1)) : ℂ) -
        (normSq (U n) : ℂ) * (normSq (U (n - 1)) : ℂ) := by
  apply Complex.ext
  · simp only [conservedF1_def, ofReal_re, sub_re, mul_re, ofReal_im, zero_mul, sub_zero]
  · simp only [conservedF1_def, ofReal_im, sub_im, mul_im, ofReal_re, zero_mul, add_zero,
      add_im, conj_re, conj_im]
    ring

/-- Step conservation of the discrete invariant $F_0$ along $n \in \mathbb{Z}$. -/
theorem conservedF0_add_one {U : ℤ → ℂ} {ω : ℝ} (hU : IsStandingWaveProfile U ω) (n : ℤ) :
    conservedF0 U (n + 1) = conservedF0 U n := by
  rw [← ofReal_inj, coe_conservedF0, coe_conservedF0]
  simp only [add_sub_cancel_right]
  have h1 : (1 + (normSq (U n) : ℂ)) * (U (n + 1) + U (n - 1)) = 2 * (ω : ℂ) * U n := hU n
  have h2 : (1 + (normSq (U n) : ℂ)) * (starRingEnd ℂ (U (n + 1)) + starRingEnd ℂ (U (n - 1))) =
      2 * (ω : ℂ) * starRingEnd ℂ (U n) := by
    have hconj := congrArg (starRingEnd ℂ) h1
    simpa [map_mul, map_add, map_one, conj_ofReal, conj_ofNat] using hconj
  have hpos : (1 + (normSq (U n) : ℂ)) ≠ 0 := by
    have hr : (0 : ℝ) < 1 + normSq (U n) := by positivity [normSq_nonneg (U n)]
    exact_mod_cast hr.ne'
  have hdiff : (1 + (normSq (U n) : ℂ)) *
      ((U (n + 1) * starRingEnd ℂ (U n) - starRingEnd ℂ (U (n + 1)) * U n) -
       (U n * starRingEnd ℂ (U (n - 1)) - starRingEnd ℂ (U n) * U (n - 1))) = 0 := by
    linear_combination starRingEnd ℂ (U n) * h1 - U n * h2
  have hzero := (mul_eq_zero.1 hdiff).resolve_left hpos
  linear_combination I * hzero

/-- Global conservation of the discrete invariant $F_0$ along $n \in \mathbb{Z}$. -/
theorem conservedF0_eq {U : ℤ → ℂ} {ω : ℝ} (hU : IsStandingWaveProfile U ω) (m n : ℤ) :
    conservedF0 U m = conservedF0 U n := by
  have h0 : ∀ k : ℤ, conservedF0 U k = conservedF0 U 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [conservedF0_add_one hU, ih]
    | pred k ih =>
      have hp := conservedF0_add_one hU (-k - 1)
      rw [show (-k - 1 + 1 : ℤ) = -k by ring] at hp
      rw [← hp, ih]
  rw [h0 m, h0 n]

/-- Step conservation of the discrete invariant $F_1$ along $n \in \mathbb{Z}$. -/
theorem conservedF1_add_one {U : ℤ → ℂ} {ω : ℝ} (hU : IsStandingWaveProfile U ω) (n : ℤ) :
    conservedF1 U ω (n + 1) = conservedF1 U ω n := by
  rw [← ofReal_inj, coe_conservedF1, coe_conservedF1]
  simp only [add_sub_cancel_right]
  have h1 : (1 + (normSq (U n) : ℂ)) * (U (n + 1) + U (n - 1)) = 2 * (ω : ℂ) * U n := hU n
  have h2 : (1 + (normSq (U n) : ℂ)) * (starRingEnd ℂ (U (n + 1)) + starRingEnd ℂ (U (n - 1))) =
      2 * (ω : ℂ) * starRingEnd ℂ (U n) := by
    have hconj := congrArg (starRingEnd ℂ) h1
    simpa [map_mul, map_add, map_one, conj_ofReal, conj_ofNat] using hconj
  have hns : ∀ z : ℂ, (normSq z : ℂ) = z * starRingEnd ℂ z := fun z ↦ by rw [mul_conj]
  simp_rw [hns] at h1 h2 ⊢
  linear_combination
    -(1 / 2 : ℂ) * (starRingEnd ℂ (U (n + 1)) - starRingEnd ℂ (U (n - 1))) * h1 -
    (1 / 2 : ℂ) * (U (n + 1) - U (n - 1)) * h2

/-- Global conservation of the discrete invariant $F_1$ along $n \in \mathbb{Z}$. -/
theorem conservedF1_eq {U : ℤ → ℂ} {ω : ℝ} (hU : IsStandingWaveProfile U ω) (m n : ℤ) :
    conservedF1 U ω m = conservedF1 U ω n := by
  have h0 : ∀ k : ℤ, conservedF1 U ω k = conservedF1 U ω 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [conservedF1_add_one hU, ih]
    | pred k ih =>
      have hp := conservedF1_add_one hU (-k - 1)
      rw [show (-k - 1 + 1 : ℤ) = -k by ring] at hp
      rw [← hp, ih]
  rw [h0 m, h0 n]

end Papers.arxiv_2303_17052

end
