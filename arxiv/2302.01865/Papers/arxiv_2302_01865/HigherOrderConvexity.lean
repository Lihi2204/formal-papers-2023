module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fox, Chaitanya Karamchedu, "On a
   Weighted Series of the Hurwitz Zeta Function", arXiv:2302.01865,
   https://arxiv.org/abs/2302.01865. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01865.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial

import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
import PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Higher-Order Convexity, Divided Differences, and Additive Bohr–Mollerup Theory

Formalizes the divided-difference formulas and higher-order convexity equivalences (`Definition 1`),
the additive Bohr–Mollerup theorem (`Theorem 1`), and the Newton
interpolation and finite-difference building blocks for the Marichal–Zenaïdi approximants from
Section 1 of Fox and Karamchedu (`arXiv:2302.01865`).

## Main declarations

- `dividedDiff_zero`, `dividedDiff_one`, `dividedDiff_two`, `dividedDiff_neg`: low-order and
  negation formulas for divided differences.
- `isPConvexOn_neg_one_iff`, `isPConvexOn_zero_iff`, `isPConvexOn_one_iff` (and concave
  counterparts): equivalence of $p$-convexity for $p \in \{-1, 0, 1\}$ with nonnegativity,
  monotonicity, and ordinary convexity.
- `eventuallyPConvex_iff_exists_open_convex_nhd`, `eventuallyPConcave_iff_exists_open_convex_nhd`:
  characterization of eventual $p$-convexity and $p$-concavity via open convex neighborhoods of
  infinity in $(0, \infty)$.
- `bohrMollerup_additive`, `exists_bohrMollerup_additive_solution`: additive Bohr–Mollerup
  uniqueness theorem and its $\ln \Gamma$ witness.
- `Ring.choose`, `marichalZenaidiApprox`, `newtonPoly`, `newtonPoly_remainder_sandwich`: Newton
  interpolation and forward-difference lemmas for the Marichal–Zenaïdi theorem.

## Source correspondence

- `Definition 1` (`Hurwitz.tex`, lines 103–105): `isPConvexOn_neg_one_iff`, `isPConvexOn_zero_iff`,
  `isPConvexOn_one_iff`, and `eventuallyPConvex_iff_exists_open_convex_nhd`.
- `Theorem 1`: `bohrMollerup_additive` and
  `exists_bohrMollerup_additive_solution`.
- Eq.: `marichalZenaidiApprox`.

## Formalization notes

None.
-/

public section

open Real Set Filter Finset
open scoped Topology

namespace Papers.arxiv_2302_01865

section DividedDifferenceAndPConvexity

/-- Zeroth-order divided difference at a single node equals the function value. -/
theorem dividedDiff_zero (x : Fin 1 → ℝ) (f : ℝ → ℝ) : dividedDiff x f = f (x 0) := by
  simp [Lagrange.dividedDiff_apply]

/-- First-order divided difference at two distinct nodes equals the secant slope. -/
theorem dividedDiff_one {x : Fin 2 → ℝ} (hx : x 0 ≠ x 1) (f : ℝ → ℝ) :
    dividedDiff x f = (f (x 1) - f (x 0)) / (x 1 - x 0) := by
  have hne : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [dividedDiff_def, Lagrange.dividedDiff_apply, Fin.sum_univ_two]
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton]
  field_simp; ring

/-- Second-order divided difference at three strictly increasing nodes equals the divided
difference of consecutive slopes. -/
theorem dividedDiff_two {x : Fin 3 → ℝ} (hx : StrictMono x) (f : ℝ → ℝ) :
    dividedDiff x f =
      ((f (x 2) - f (x 1)) / (x 2 - x 1) - (f (x 1) - f (x 0)) / (x 1 - x 0)) /
        (x 2 - x 0) := by
  have h01 : x 0 ≠ x 1 := (hx (by decide : (0 : Fin 3) < 1)).ne
  have h12 : x 1 ≠ x 2 := (hx (by decide : (1 : Fin 3) < 2)).ne
  have h02 : x 2 - x 0 ≠ 0 := sub_ne_zero.mpr (hx (by decide : (0 : Fin 3) < 2)).ne'
  have hrec := Lagrange.sub_mul_dividedDiff_tail_init (m := 1) hx.injective f
  change (x 2 - x 0) * dividedDiff x f = dividedDiff (Fin.tail x) f - dividedDiff (Fin.init x) f
    at hrec
  rw [dividedDiff_one (x := Fin.tail x) h12 f, dividedDiff_one (x := Fin.init x) h01 f] at hrec
  rw [eq_div_iff h02, mul_comm]
  exact hrec

/-- Negation pulls out of divided differences. -/
theorem dividedDiff_neg {n : ℕ} (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) :
    dividedDiff x (-f) = -dividedDiff x f := by
  simp [Lagrange.dividedDiff_apply, Finset.sum_neg_distrib]

/-- $-f$ is $p$-convex on $I$ if and only if $f$ is $p$-concave on $I$. -/
theorem isPConvexOn_neg_iff (p : ℤ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsPConvexOn p I (-f) ↔ IsPConcaveOn p I f := by
  simp [isPConvexOn_def, isPConcaveOn_def]

/-- $-f$ is $p$-concave on $I$ if and only if $f$ is $p$-convex on $I$. -/
theorem isPConcaveOn_neg_iff (p : ℤ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsPConcaveOn p I (-f) ↔ IsPConvexOn p I f := by
  rw [← isPConvexOn_neg_iff, neg_neg]

/-- $-f$ is eventually $p$-convex if and only if $f$ is eventually $p$-concave. -/
theorem eventuallyPConvex_neg_iff (p : ℤ) (f : ℝ → ℝ) :
    EventuallyPConvex p (-f) ↔ EventuallyPConcave p f := by
  simp [eventuallyPConvex_def, eventuallyPConcave_def, isPConvexOn_neg_iff]

/-- $-f$ is eventually $p$-concave if and only if $f$ is eventually $p$-convex. -/
theorem eventuallyPConcave_neg_iff (p : ℤ) (f : ℝ → ℝ) :
    EventuallyPConcave p (-f) ↔ EventuallyPConvex p f := by
  rw [← eventuallyPConvex_neg_iff, neg_neg]

/-- $(-1)$-convexity on $I$ is equivalent to nonnegativity on $I$. -/
theorem isPConvexOn_neg_one_iff (I : Set ℝ) (f : ℝ → ℝ) :
    IsPConvexOn (-1) I f ↔ ∀ x ∈ I, 0 ≤ f x := by
  rw [isPConvexOn_def]
  refine ⟨fun ⟨_, h⟩ y hy ↦ ?_, fun h ↦ ⟨le_rfl, fun x _ hxI ↦ ?_⟩⟩
  · simpa [dividedDiff_zero] using h (fun _ ↦ y) (fun i j hij ↦ absurd hij (by omega)) (fun _ ↦ hy)
  · rw [dividedDiff_zero]; exact h (x 0) (hxI 0)

/-- $(-1)$-concavity on $I$ is equivalent to nonpositivity on $I$. -/
theorem isPConcaveOn_neg_one_iff (I : Set ℝ) (f : ℝ → ℝ) :
    IsPConcaveOn (-1) I f ↔ ∀ x ∈ I, f x ≤ 0 := by
  rw [← isPConvexOn_neg_iff, isPConvexOn_neg_one_iff]; simp

/-- $0$-convexity on $I$ is equivalent to monotonicity on $I$. -/
theorem isPConvexOn_zero_iff (I : Set ℝ) (f : ℝ → ℝ) :
    IsPConvexOn 0 I f ↔ MonotoneOn f I := by
  rw [isPConvexOn_def]
  constructor
  · rintro ⟨_, h⟩ a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · let x : Fin 2 → ℝ := ![a, b]
      have hx : StrictMono x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x]
      have hd := h x hx (fun i ↦ by fin_cases i <;> simp [x, ha, hb])
      rw [dividedDiff_one hlt.ne] at hd
      dsimp [x] at hd
      exact sub_nonneg.mp ((div_nonneg_iff.mp hd).resolve_right
        (not_and.mpr fun _ hle ↦ not_lt_of_ge hle (sub_pos.mpr hlt))).1
  · intro hmon
    refine ⟨by norm_num, fun x hx hxI ↦ ?_⟩
    have h01 : x 0 < x 1 := hx (by decide : (0 : Fin 2) < 1)
    rw [dividedDiff_one h01.ne]
    exact div_nonneg (sub_nonneg.mpr (hmon (hxI 0) (hxI 1) h01.le)) (sub_nonneg.mpr h01.le)

/-- $0$-concavity on $I$ is equivalent to antitonicity on $I$. -/
theorem isPConcaveOn_zero_iff (I : Set ℝ) (f : ℝ → ℝ) :
    IsPConcaveOn 0 I f ↔ AntitoneOn f I := by
  rw [← isPConvexOn_neg_iff, isPConvexOn_zero_iff]
  exact ⟨fun h a ha b hb hab ↦ by simpa using h ha hb hab,
    fun h a ha b hb hab ↦ by simpa using h ha hb hab⟩

/-- $1$-convexity on a convex set $I$ is equivalent to ordinary convexity on $I$. -/
theorem isPConvexOn_one_iff {I : Set ℝ} (hI : Convex ℝ I) (f : ℝ → ℝ) :
    IsPConvexOn 1 I f ↔ ConvexOn ℝ I f := by
  rw [isPConvexOn_def, convexOn_iff_slope_mono_adjacent]
  constructor
  · rintro ⟨_, h⟩
    refine ⟨hI, fun a b c ha hc hab hbc ↦ ?_⟩
    have hb : b ∈ I := hI.ordConnected.out ha hc ⟨hab.le, hbc.le⟩
    have hac : a < c := hab.trans hbc
    let x : Fin 3 → ℝ := ![a, b, c]
    have hx : StrictMono x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x]
    have hd := h x hx (fun i ↦ by fin_cases i <;> simp [x, ha, hb, hc])
    rw [dividedDiff_two hx] at hd
    dsimp [x] at hd
    exact sub_nonneg.mp ((div_nonneg_iff.mp hd).resolve_right
      (not_and.mpr fun _ hle ↦ not_lt_of_ge hle (sub_pos.mpr hac))).1
  · rintro ⟨_, hconv⟩
    refine ⟨by norm_num, fun x hx hxI ↦ ?_⟩
    have h01 : x 0 < x 1 := hx (by decide : (0 : Fin 3) < 1)
    have h12 : x 1 < x 2 := hx (by decide : (1 : Fin 3) < 2)
    rw [dividedDiff_two hx]
    exact div_nonneg (sub_nonneg.mpr (hconv (hxI 0) (hxI 2) h01 h12))
      (sub_nonneg.mpr (h01.trans h12).le)

/-- $1$-concavity on a convex set $I$ is equivalent to ordinary concavity on $I$. -/
theorem isPConcaveOn_one_iff {I : Set ℝ} (hI : Convex ℝ I) (f : ℝ → ℝ) :
    IsPConcaveOn 1 I f ↔ ConcaveOn ℝ I f := by
  rw [← isPConvexOn_neg_iff, isPConvexOn_one_iff hI, neg_convexOn_iff]

/-- Eventual $p$-convexity is equivalent to $p$-convexity on some open convex neighborhood of
infinity contained in $(0, \infty)$. -/
theorem eventuallyPConvex_iff_exists_open_convex_nhd (p : ℤ) (f : ℝ → ℝ) :
    EventuallyPConvex p f ↔
      ∃ I : Set ℝ, I ⊆ Ioi 0 ∧ IsOpen I ∧ Convex ℝ I ∧ (∃ M : ℝ, Ioi M ⊆ I) ∧
        IsPConvexOn p I f := by
  rw [eventuallyPConvex_def]
  constructor
  · rintro ⟨M, hM, hp⟩
    exact ⟨Ioi M, Ioi_subset_Ioi hM, isOpen_Ioi, convex_Ioi M, ⟨M, Subset.rfl⟩, hp⟩
  · rintro ⟨I, _, _, _, ⟨M, hMI⟩, hp⟩
    refine ⟨max M 0, le_max_right M 0, ?_⟩
    rw [isPConvexOn_def] at hp ⊢
    exact ⟨hp.1, fun x hx hxM ↦ hp.2 x hx fun i ↦ hMI (lt_of_le_of_lt (le_max_left M 0) (hxM i))⟩

/-- Eventual $p$-concavity is equivalent to $p$-concavity on some open convex neighborhood of
infinity contained in $(0, \infty)$. -/
theorem eventuallyPConcave_iff_exists_open_convex_nhd (p : ℤ) (f : ℝ → ℝ) :
    EventuallyPConcave p f ↔
      ∃ I : Set ℝ, I ⊆ Ioi 0 ∧ IsOpen I ∧ Convex ℝ I ∧ (∃ M : ℝ, Ioi M ⊆ I) ∧
        IsPConcaveOn p I f := by
  rw [← eventuallyPConvex_neg_iff, eventuallyPConvex_iff_exists_open_convex_nhd]
  simp_rw [isPConvexOn_neg_iff]

/-- Eventual $p$-convexity is equivalent to $p$-convexity on some convex neighborhood of
infinity contained in $(0, \infty)$. -/
theorem eventuallyPConvex_iff_exists_convex_nhd (p : ℤ) (f : ℝ → ℝ) :
    EventuallyPConvex p f ↔
      ∃ I : Set ℝ, I ⊆ Ioi 0 ∧ Convex ℝ I ∧ (∃ M : ℝ, Ioi M ⊆ I) ∧ IsPConvexOn p I f := by
  rw [eventuallyPConvex_iff_exists_open_convex_nhd]
  refine ⟨fun ⟨I, hI0, _, hIc, hM, hp⟩ ↦ ⟨I, hI0, hIc, hM, hp⟩, ?_⟩
  rintro ⟨I, _, _, ⟨M, hMI⟩, hp⟩
  refine ⟨Ioi (max M 0), Ioi_subset_Ioi (le_max_right M 0),
    isOpen_Ioi, convex_Ioi _, ⟨max M 0, Subset.rfl⟩, ?_⟩
  rw [isPConvexOn_def] at hp ⊢
  exact ⟨hp.1, fun x hx hxM ↦ hp.2 x hx fun i ↦ hMI (lt_of_le_of_lt (le_max_left M 0) (hxM i))⟩

/-- Eventual $p$-concavity is equivalent to $p$-concavity on some convex neighborhood of
infinity contained in $(0, \infty)$. -/
theorem eventuallyPConcave_iff_exists_convex_nhd (p : ℤ) (f : ℝ → ℝ) :
    EventuallyPConcave p f ↔
      ∃ I : Set ℝ, I ⊆ Ioi 0 ∧ Convex ℝ I ∧ (∃ M : ℝ, Ioi M ⊆ I) ∧ IsPConcaveOn p I f := by
  rw [← eventuallyPConvex_neg_iff, eventuallyPConvex_iff_exists_convex_nhd]
  simp_rw [isPConvexOn_neg_iff]

end DividedDifferenceAndPConvexity

section BohrMollerupAdditive

/-- Additive Bohr–Mollerup theorem: every convex solution $f : (0, \infty) \to \mathbb{R}$
to $\Delta f(x) = \ln x$ has the form $f(x) = c + \ln \Gamma(x)$ for some $c \in \mathbb{R}$. -/
theorem bohrMollerup_additive {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Ioi 0) f)
    (hdiff : ∀ x > 0, forwardDiff f x = Real.log x) :
    ∃ c : ℝ, ∀ x > 0, f x = c + Real.log (Real.Gamma x) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (f x - f 1)
  have hg_rec : ∀ {x : ℝ}, 0 < x → g (x + 1) = x * g x := by
    intro x hx
    have hstep : f (x + 1) - f x = Real.log x := hdiff x hx
    have heq : f (x + 1) - f 1 = Real.log x + (f x - f 1) := by linarith
    simp only [g, heq, Real.exp_add, Real.exp_log hx]
  have hg_log : ConvexOn ℝ (Ioi 0) (Real.log ∘ g) := by
    have hfn : (Real.log ∘ g) = fun x ↦ f x + (-f 1) := by ext x; simp [g, sub_eq_add_neg]
    rw [hfn]
    exact hconv.add (convexOn_const (-f 1) (convex_Ioi (0 : ℝ)))
  have hGamma : EqOn g Real.Gamma (Ioi 0) :=
    Real.eq_Gamma_of_log_convex hg_log hg_rec (fun _ ↦ Real.exp_pos _) (by simp [g])
  refine ⟨f 1, fun x hx ↦ ?_⟩
  have hlog := congr_arg Real.log (hGamma hx)
  rw [Real.log_exp] at hlog
  linarith

/-- Non-vacuity witness for `bohrMollerup_additive`: $x \mapsto \ln \Gamma(x)$ is convex on
$(0, \infty)$ and satisfies $\Delta(\ln \Gamma)(x) = \ln x$. -/
theorem exists_bohrMollerup_additive_solution :
    ∃ f : ℝ → ℝ, ConvexOn ℝ (Ioi 0) f ∧ ∀ x > 0, forwardDiff f x = Real.log x := by
  refine ⟨Real.log ∘ Real.Gamma, Real.convexOn_log_Gamma, fun x hx ↦ ?_⟩
  simp only [Function.comp_apply, forwardDiff_def]
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']
  ring

end BohrMollerupAdditive

section NewtonInterpolationAndBuildingBlocks

/-- Sign of the real binomial coefficient $\binom{x}{m+1}$ for $x \in (0, 1)$. -/
theorem sign_ringChoose_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (m : ℕ) :
    0 < (-1 : ℝ) ^ m * Ring.choose x (m + 1) := by
  have hprod : (∏ i ∈ Finset.range (m + 1), (x - (i : ℝ))) =
      x * (-1 : ℝ) ^ m * (∏ r ∈ Finset.range m, ((r + 1 : ℕ) - x)) := by
    rw [Finset.prod_range_succ', mul_comm]
    simp only [Nat.cast_zero, sub_zero]
    have hneg : (∏ r ∈ Finset.range m, (x - ((r + 1 : ℕ) : ℝ))) =
        (-1 : ℝ) ^ m * (∏ r ∈ Finset.range m, (((r + 1 : ℕ) : ℝ) - x)) := by
      have : (∏ r ∈ Finset.range m, (x - ((r + 1 : ℕ) : ℝ))) =
          ∏ r ∈ Finset.range m, (-1 : ℝ) * (((r + 1 : ℕ) : ℝ) - x) :=
        Finset.prod_congr rfl fun r _ ↦ by ring
      rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hneg]; ring
  have hpos_prod : 0 < ∏ r ∈ Finset.range m, (((r + 1 : ℕ) : ℝ) - x) := by
    refine Finset.prod_pos fun r _ ↦ ?_
    have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
    linarith
  have hfac : (0 : ℝ) < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hpos : 0 < x * (∏ r ∈ Finset.range m, (((r + 1 : ℕ) : ℝ) - x)) / ((m + 1).factorial : ℝ) :=
    by positivity
  rw [Ring.choose_eq_prod_fin_div_factorial,
    Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ x - (i : ℝ)), hprod,
    show (-1 : ℝ) ^ m * ((x * (-1 : ℝ) ^ m *
      ∏ r ∈ Finset.range m, (((r + 1 : ℕ) : ℝ) - x)) / ((m + 1).factorial : ℝ)) =
      ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * ((x * ∏ r ∈ Finset.range m, (((r + 1 : ℕ) : ℝ) - x)) /
        ((m + 1).factorial : ℝ)) by ring, hsq, one_mul]
  exact hpos

/-- The $n$-th Marichal–Zenaïdi approximant:
$-g(x) + \sum_{k=1}^{n-1} (g(k) - g(k + x)) + \sum_{j=1}^p \binom{x}{j} \Delta^{j-1} g(n)$. -/
noncomputable def marichalZenaidiApprox (p : ℕ) (g : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  -g x + (∑ k ∈ Finset.Ico 1 n, (g (k : ℝ) - g ((k : ℝ) + x))) +
    ∑ j ∈ Finset.Icc 1 p, Ring.choose x j * iterForwardDiff (j - 1) g (n : ℝ)

theorem marichalZenaidiApprox_def (p : ℕ) (g : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    marichalZenaidiApprox p g n x =
      -g x + (∑ k ∈ Finset.Ico 1 n, (g (k : ℝ) - g ((k : ℝ) + x))) +
        ∑ j ∈ Finset.Icc 1 p, Ring.choose x j * iterForwardDiff (j - 1) g (n : ℝ) := by rfl

/-- Divided differences of order $p + 1$ annihilate polynomials of degree at most $p$ expressed
in the Newton basis $\binom{t - n}{j}$. -/
theorem dividedDiff_add_sum_ringChoose_eq_zero {p : ℕ} (a n : ℝ) (c : ℕ → ℝ)
    {y : Fin (p + 2) → ℝ} (hy : Function.Injective y) :
    dividedDiff y (fun t ↦ a + ∑ j ∈ Finset.range (p + 1), Ring.choose (t - n) j * c j) = 0 := by
  let q : ℕ → Polynomial ℝ := fun j ↦
    Polynomial.C ((j.factorial : ℝ)⁻¹) *
      ∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (n + (i : ℝ)))
  have hq_deg : ∀ j, (q j).natDegree ≤ j := by
    intro j
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    have hsum : (∑ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (n + (i : ℝ))).natDegree) ≤
        ∑ _ ∈ Finset.range j, (1 : ℕ) :=
      Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_X_sub_C_le (n + (i : ℝ))
    exact hsum.trans_eq (by simp)
  have hq_eval : ∀ j t, (q j).eval t = Ring.choose (t - n) j := by
    intro j t
    rw [Ring.choose_eq_prod_fin_div_factorial,
      Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ t - n - (i : ℝ))]
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, div_eq_mul_inv, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  let P : Polynomial ℝ := Polynomial.C a + ∑ j ∈ Finset.range (p + 1), Polynomial.C (c j) * q j
  have hP_deg : P.natDegree ≤ p := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le p, fun j hj ↦ ?_⟩
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((hq_deg j).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hP_eval : ∀ t, P.eval t = a + ∑ j ∈ Finset.range (p + 1), Ring.choose (t - n) j * c j := by
    intro t
    rw [← Polynomial.coe_evalRingHom, map_add, map_sum, Polynomial.coe_evalRingHom,
      Polynomial.eval_C]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, hq_eval, mul_comm]
  have hP_deg' : P.degree < ↑(#(Finset.univ : Finset (Fin (p + 2)))) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (Nat.le_succ_of_le hP_deg)))
  have hLP : P = Lagrange.interpolate Finset.univ y (fun i ↦ P.eval (y i)) :=
    Lagrange.eq_interpolate hy.injOn hP_deg'
  have hfn : (fun t ↦ a + ∑ j ∈ Finset.range (p + 1), Ring.choose (t - n) j * c j) =
      fun t ↦ P.eval t := funext fun t ↦ (hP_eval t).symm
  rw [hfn, dividedDiff_def, Lagrange.dividedDiff_eq_coeff_interpolate hy]
  change (Lagrange.interpolate Finset.univ y (fun i ↦ P.eval (y i))).coeff (p + 1) = 0
  rw [← hLP]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hP_deg)

/-- Divided differences of a $p$-convex function on $(M, \infty)$ are nonnegative at any
injective family of $p + 2$ nodes in $(M, \infty)$. -/
theorem dividedDiff_nonneg_of_isPConvexOn {p : ℕ} {M : ℝ} {h : ℝ → ℝ}
    (hh : IsPConvexOn p (Ioi M) h) {y : Fin (p + 2) → ℝ} (hy : Function.Injective y)
    (hyM : ∀ i, y i ∈ Ioi M) : 0 ≤ dividedDiff y h := by
  let s : Finset ℝ := Finset.univ.image y
  have hs : s.card = p + 2 := by rw [Finset.card_image_of_injective _ hy, Finset.card_fin]
  let emb := s.orderEmbOfFin hs
  let f0 : Fin (p + 2) → ↥s := fun i ↦ ⟨y i, Finset.mem_image_of_mem y (Finset.mem_univ i)⟩
  have hf0_inj : Function.Injective f0 := fun i j h ↦ hy (Subtype.ext_iff.mp h)
  have hf0_surj : Function.Surjective f0 := by
    rintro ⟨z, hz⟩
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩
  let e : Fin (p + 2) ≃ Fin (p + 2) :=
    (Equiv.ofBijective f0 ⟨hf0_inj, hf0_surj⟩).trans (s.orderIsoOfFin hs).toEquiv.symm
  have hemb_e : emb ∘ e = y := by
    ext i
    simp only [Function.comp_apply, emb, e, Finset.orderEmbOfFin_apply, Equiv.trans_apply]
    exact congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply (f0 i))
  have hemb_I : ∀ j, emb j ∈ Ioi M := by
    intro j
    rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem s hs j) with ⟨i, _, hi⟩
    rw [← hi]; exact hyM i
  rw [← hemb_e, dividedDiff_def, Lagrange.dividedDiff_comp_equiv]
  rw [isPConvexOn_def] at hh
  exact hh.2 (fun j ↦ emb (Fin.cast (by omega) j))
    (fun i j hij ↦ emb.strictMono hij) (fun j ↦ hemb_I _)

/-- Injectivity of prepending `t` to the integer-shifted nodes `a + k` when `t` avoids them. -/
private lemma inj_cons_nat_add {p : ℕ} {a t : ℝ} (ht : ∀ k : Fin (p + 1), t ≠ a + (k : ℝ)) :
    Function.Injective (Fin.cons t (fun k : Fin (p + 1) ↦ a + (k : ℝ))) := by
  intro i j hij
  revert hij
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
  · rfl
  · simp only [Fin.cons_zero, Fin.cons_succ] at hij
    exact absurd hij (ht j')
  · simp only [Fin.cons_zero, Fin.cons_succ] at hij
    exact absurd hij.symm (ht i')
  · simp only [Fin.cons_succ, add_right_inj, Nat.cast_inj] at hij
    exact congr_arg Fin.succ (Fin.ext hij)

/-- Degree-$p$ forward-difference Newton interpolating polynomial anchored at $n$. -/
noncomputable def newtonPoly (p : ℕ) (h : ℝ → ℝ) (n t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (p + 1), Ring.choose (t - n) j * iterForwardDiff j h n

theorem newtonPoly_def (p : ℕ) (h : ℝ → ℝ) (n t : ℝ) :
    newtonPoly p h n t =
      ∑ j ∈ Finset.range (p + 1), Ring.choose (t - n) j * iterForwardDiff j h n := by rfl

@[simp] theorem newtonPoly_zero (h : ℝ → ℝ) (n t : ℝ) : newtonPoly 0 h n t = h n := by
  simp [newtonPoly, iterForwardDiff_zero]

@[simp] theorem newtonPoly_neg (p : ℕ) (h : ℝ → ℝ) (n t : ℝ) :
    newtonPoly p (-h) n t = -newtonPoly p h n t := by
  have hiter : ∀ j : ℕ, iterForwardDiff j (-h) n = -iterForwardDiff j h n := by
    intro j
    induction j generalizing n with
    | zero => rfl
    | succ j ih => simp only [iterForwardDiff_succ, forwardDiff_def, ih]; ring
  simp [newtonPoly, hiter, mul_neg, Finset.sum_neg_distrib]

/-- Exact interpolation of `h` at `n + k` for `0 ≤ k ≤ p` by `newtonPoly p h n`. -/
theorem newtonPoly_at_nat_add (p : ℕ) (h : ℝ → ℝ) (n : ℝ) {k : ℕ} (hk : k ≤ p) :
    newtonPoly p h n (n + (k : ℝ)) = h (n + (k : ℝ)) := by
  have hsub : n + (k : ℝ) - n = (k : ℝ) := by ring
  have hsum : (∑ j ∈ Finset.range (p + 1), (k.choose j : ℝ) * iterForwardDiff j h n) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * iterForwardDiff j h n := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk)) fun j _ hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    simp [Nat.choose_eq_zero_of_lt hj]
  simp only [newtonPoly, hsub, Ring.choose_natCast, hsum]
  have hshift := shift_eq_sum_fwdDiff_iter (1 : ℝ) h k n
  simpa [nsmul_eq_mul] using hshift.symm

/-- Divided-difference remainder formula for `newtonPoly p h n`. -/
theorem newtonPoly_remainder (p : ℕ) (h : ℝ → ℝ) (n t : ℝ)
    (ht : ∀ k : Fin (p + 1), t ≠ n + (k : ℝ)) :
    h t - newtonPoly p h n t =
      (∏ k ∈ Finset.range (p + 1), (t - (n + (k : ℝ)))) *
        dividedDiff (Fin.cons t (fun k : Fin (p + 1) ↦ n + (k : ℝ))) h := by
  let y : Fin (p + 2) → ℝ := Fin.cons t (fun k : Fin (p + 1) ↦ n + (k : ℝ))
  have hy : Function.Injective y := inj_cons_nat_add ht
  let r : ℝ → ℝ := fun u ↦ h u - newtonPoly p h n u
  have hdr : dividedDiff y h = dividedDiff y r := by
    simp only [Lagrange.dividedDiff_apply, r, sub_mul, Finset.sum_sub_distrib]
    have h0 := dividedDiff_add_sum_ringChoose_eq_zero 0 n (fun j ↦ iterForwardDiff j h n) hy
    simp only [zero_add, Lagrange.dividedDiff_apply] at h0
    simp_rw [← newtonPoly_def] at h0
    linarith
  have hd_val : dividedDiff y r =
      r t * (∏ k ∈ Finset.range (p + 1), (t - (n + (k : ℝ))))⁻¹ := by
    rw [dividedDiff_def, Lagrange.dividedDiff_apply, Fin.sum_univ_succ]
    have hrest : (∑ k : Fin (p + 1),
        r (y k.succ) * ∏ j ∈ Finset.univ.erase k.succ, (y k.succ - y j)⁻¹) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hrk : r (y k.succ) = 0 := by
        simp only [r, y, Fin.cons_succ, sub_eq_zero]
        exact (newtonPoly_at_nat_add p h n (Nat.le_of_lt_succ k.isLt)).symm
      rw [hrk, zero_mul]
    rw [hrest, add_zero]
    simp only [y, Fin.cons_zero]
    congr 1
    have hmap : Finset.univ.erase (0 : Fin (p + 2)) =
        Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
      ext j; refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp
    have h1 : (∏ j ∈ Finset.univ.erase (0 : Fin (p + 2)), (t - y j)) =
        ∏ k ∈ Finset.range (p + 1), (t - (n + (k : ℝ))) := by
      rw [hmap, Finset.prod_map]
      dsimp [y]
      exact Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ t - (n + (k : ℝ))) (p + 1)
    rw [← h1, Finset.prod_inv_distrib]
  have hprod_ne : (∏ k ∈ Finset.range (p + 1), (t - (n + (k : ℝ)))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact fun k hk ↦ sub_ne_zero.mpr (ht ⟨k, Finset.mem_range.mp hk⟩)
  rw [hdr, hd_val, mul_left_comm, mul_inv_cancel₀ hprod_ne, mul_one]

/-- Difference between consecutive base-point Newton interpolating polynomials at `n + x`. -/
theorem newtonPoly_sub_shift (p : ℕ) (h : ℝ → ℝ) (n x : ℝ) :
    newtonPoly p h n (n + x) - newtonPoly p h (n - 1) (n + x) =
      Ring.choose x p * iterForwardDiff (p + 1) h (n - 1) := by
  have hstep : ∀ r : ℕ, iterForwardDiff r h n - iterForwardDiff r h (n - 1) =
      iterForwardDiff (r + 1) h (n - 1) := fun r ↦ by
    rw [iterForwardDiff_succ, forwardDiff_def, sub_add_cancel]
  have hstep0 : h n - h (n - 1) = iterForwardDiff 1 h (n - 1) := hstep 0
  simp only [newtonPoly_def, add_sub_cancel_left, show n + x - (n - 1) = x + 1 by ring]
  rw [Finset.sum_range_succ' (fun j ↦ Ring.choose x j * iterForwardDiff j h n) p,
    Finset.sum_range_succ' (fun j ↦ Ring.choose (x + 1) j * iterForwardDiff j h (n - 1)) p]
  simp only [Ring.choose_zero_right, iterForwardDiff_zero, one_mul, Ring.choose_succ_succ, add_mul,
    Finset.sum_add_distrib]
  have htele : (∑ r ∈ Finset.range p, Ring.choose x (r + 1) * iterForwardDiff (r + 1) h n) -
      (∑ r ∈ Finset.range p, Ring.choose x (r + 1) * iterForwardDiff (r + 1) h (n - 1)) =
      ∑ r ∈ Finset.range p, Ring.choose x (r + 1) * iterForwardDiff (r + 2) h (n - 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← mul_sub, hstep (r + 1)]
  have hcomb : (h n - h (n - 1)) +
      (∑ r ∈ Finset.range p, Ring.choose x (r + 1) * iterForwardDiff (r + 2) h (n - 1)) =
      ∑ r ∈ Finset.range (p + 1), Ring.choose x r * iterForwardDiff (r + 1) h (n - 1) := by
    rw [hstep0, Finset.sum_range_succ'
      (fun r ↦ Ring.choose x r * iterForwardDiff (r + 1) h (n - 1)) p, Ring.choose_zero_right,
      one_mul, add_comm]
  rw [Finset.sum_range_succ] at hcomb
  linarith

/-- Two-sided sandwich bound for the signed Newton interpolation remainder when `h` is
`(m + 1)`-convex on `(M, ∞)` and `x ∈ (0, 1)`. -/
theorem newtonPoly_remainder_sandwich {m : ℕ} {M : ℝ} {h : ℝ → ℝ}
    (hh : IsPConvexOn (m + 1) (Ioi M) h) {n : ℝ} (hnM : M + 1 < n)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 ≤ (-1 : ℝ) ^ (m + 1) * (h (n + x) - newtonPoly (m + 1) h n (n + x)) ∧
    (-1 : ℝ) ^ (m + 1) * (h (n + x) - newtonPoly (m + 1) h n (n + x)) ≤
      ((-1 : ℝ) ^ m * Ring.choose x (m + 1)) * iterForwardDiff (m + 2) h (n - 1) := by
  have hnot1 : ∀ k : Fin (m + 2), n + x ≠ n + (k : ℝ) := fun k heq ↦ by
    have hxk : x = (k : ℝ) := add_left_cancel heq
    rcases k with ⟨_ | k', _⟩ <;> simp at hxk <;> linarith
  have hnot2 : ∀ k : Fin (m + 2), n + x ≠ (n - 1) + (k : ℝ) := fun k heq ↦ by
    have hxk : x + 1 = (k : ℝ) := by linarith
    rcases k with ⟨_ | _ | k', _⟩ <;> simp at hxk <;> linarith
  have hdd1 : 0 ≤ dividedDiff (Fin.cons (n + x) (fun k : Fin (m + 2) ↦ n + (k : ℝ))) h :=
    dividedDiff_nonneg_of_isPConvexOn hh (inj_cons_nat_add hnot1)
      (Fin.cases (by rw [Fin.cons_zero, Set.mem_Ioi]; linarith)
        fun k ↦ by rw [Fin.cons_succ, Set.mem_Ioi]; have := Nat.cast_nonneg (α := ℝ) k; linarith)
  have hdd2 : 0 ≤ dividedDiff (Fin.cons (n + x)
      (fun k : Fin (m + 2) ↦ (n - 1) + (k : ℝ))) h :=
    dividedDiff_nonneg_of_isPConvexOn hh (inj_cons_nat_add hnot2)
      (Fin.cases (by rw [Fin.cons_zero, Set.mem_Ioi]; linarith)
        fun k ↦ by rw [Fin.cons_succ, Set.mem_Ioi]; have := Nat.cast_nonneg (α := ℝ) k; linarith)
  have hp1 : 0 < (-1 : ℝ) ^ (m + 1) *
      (∏ k ∈ Finset.range (m + 2), ((n + x) - (n + (k : ℝ)))) := by
    have heq : (∏ k ∈ Finset.range (m + 2), ((n + x) - (n + (k : ℝ)))) =
        ((m + 2).factorial : ℝ) * Ring.choose x (m + 2) := by
      rw [Ring.choose_eq_prod_fin_div_factorial,
        Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ x - (k : ℝ)),
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
      exact Finset.prod_congr rfl fun k _ ↦ by ring
    rw [heq, mul_left_comm]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (sign_ringChoose_Ioo hx0 hx1 (m + 1))
  have hp2 : (-1 : ℝ) ^ (m + 1) *
      (∏ k ∈ Finset.range (m + 2), ((n + x) - ((n - 1) + (k : ℝ)))) ≤ 0 := by
    have heq : (∏ k ∈ Finset.range (m + 2), ((n + x) - ((n - 1) + (k : ℝ)))) =
        (x + 1) * ((m + 1).factorial : ℝ) * Ring.choose x (m + 1) := by
      have hsub : ∀ k : ℕ, (n + x) - ((n - 1) + (k : ℝ)) = x + 1 - (k : ℝ) := fun k ↦ by ring
      simp_rw [hsub]
      rw [Finset.prod_range_succ', mul_comm]
      simp only [Nat.cast_zero, sub_zero]
      have hinner : (∏ i ∈ Finset.range (m + 1), (x + 1 - ((i + 1 : ℕ) : ℝ))) =
          ((m + 1).factorial : ℝ) * Ring.choose x (m + 1) := by
        rw [Ring.choose_eq_prod_fin_div_factorial,
          Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ x - (i : ℝ)),
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
        exact Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
      rw [hinner]; ring
    rw [heq, pow_succ]
    have hpos := sign_ringChoose_Ioo hx0 hx1 m
    have hfac : (0 : ℝ) < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [show (-1 : ℝ) ^ m * -1 * ((x + 1) * ((m + 1).factorial : ℝ) * Ring.choose x (m + 1)) =
      -((x + 1) * ((m + 1).factorial : ℝ) * ((-1 : ℝ) ^ m * Ring.choose x (m + 1))) by ring]
    exact neg_nonpos.mpr (by positivity)
  have hlow : 0 ≤ (-1 : ℝ) ^ (m + 1) * (h (n + x) - newtonPoly (m + 1) h n (n + x)) := by
    rw [newtonPoly_remainder (m + 1) h n (n + x) hnot1, ← mul_assoc]
    exact mul_nonneg hp1.le hdd1
  have hhigh : (-1 : ℝ) ^ (m + 1) *
      (h (n + x) - newtonPoly (m + 1) h (n - 1) (n + x)) ≤ 0 := by
    rw [newtonPoly_remainder (m + 1) h (n - 1) (n + x) hnot2, ← mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg hp2 hdd2
  refine ⟨hlow, ?_⟩
  have hshift := newtonPoly_sub_shift (m + 1) h n x
  have hsub_eq : (-1 : ℝ) ^ (m + 1) * (h (n + x) - newtonPoly (m + 1) h n (n + x)) -
      (-1 : ℝ) ^ (m + 1) * (h (n + x) - newtonPoly (m + 1) h (n - 1) (n + x)) =
      (-1 : ℝ) ^ (m + 1) *
        (-(newtonPoly (m + 1) h n (n + x) - newtonPoly (m + 1) h (n - 1) (n + x))) := by ring
  calc (-1 : ℝ) ^ (m + 1) * (h (n + x) - newtonPoly (m + 1) h n (n + x))
      ≤ (-1 : ℝ) ^ (m + 1) * (h (n + x) - newtonPoly (m + 1) h n (n + x)) -
          (-1 : ℝ) ^ (m + 1) * (h (n + x) - newtonPoly (m + 1) h (n - 1) (n + x)) := by linarith
    _ = ((-1 : ℝ) ^ m * Ring.choose x (m + 1)) * iterForwardDiff (m + 2) h (n - 1) := by
        rw [hsub_eq, hshift, pow_succ]; ring

/-- Nonnegativity of `iterForwardDiff (p + 1) g a` for `p`-convex `g` on `(M, ∞)` when `M < a`. -/
theorem iterForwardDiff_succ_nonneg_of_isPConvexOn {p : ℕ} {M : ℝ} {g : ℝ → ℝ}
    (hg : IsPConvexOn p (Ioi M) g) {a : ℝ} (ha : M < a) :
    0 ≤ iterForwardDiff (p + 1) g a := by
  have hshift := shift_eq_sum_fwdDiff_iter (1 : ℝ) g (p + 1) a
  rw [Finset.sum_range_succ, Nat.choose_self, one_smul] at hshift
  simp only [nsmul_eq_mul, mul_one] at hshift
  have hnp : (∑ i ∈ Finset.range (p + 1), ((p + 1).choose i : ℝ) * iterForwardDiff i g a) =
      newtonPoly p g a (a + ((p + 1 : ℕ) : ℝ)) := by
    rw [newtonPoly_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_sub_cancel_left, Ring.choose_natCast]
  have hnot : ∀ k : Fin (p + 1), a + ((p + 1 : ℕ) : ℝ) ≠ a + (k : ℝ) := fun k heq ↦ by
    have hk : (k : ℝ) < ((p + 1 : ℕ) : ℝ) := by exact_mod_cast k.isLt
    linarith
  have hrem := newtonPoly_remainder p g a (a + ((p + 1 : ℕ) : ℝ)) hnot
  have hdiff_eq : iterForwardDiff (p + 1) g a =
      (∏ k ∈ Finset.range (p + 1), (a + ((p + 1 : ℕ) : ℝ) - (a + (k : ℝ)))) *
        dividedDiff (Fin.cons (a + ((p + 1 : ℕ) : ℝ))
          (fun k : Fin (p + 1) ↦ a + (k : ℝ))) g := by linarith
  rw [hdiff_eq]
  refine mul_nonneg (Finset.prod_nonneg fun k hk ↦ ?_)
    (dividedDiff_nonneg_of_isPConvexOn hg (inj_cons_nat_add hnot) fun i ↦ ?_)
  · have hk' : (k : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
    linarith
  · refine Fin.cases ?_ (fun k ↦ ?_) i
    · rw [Fin.cons_zero, Set.mem_Ioi]
      have : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
      linarith
    · rw [Fin.cons_succ, Set.mem_Ioi]
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      linarith

/-- Nonpositivity of `iterForwardDiff p g n` for `p`-convex `g` on `(M, ∞)` tending to `0` at
infinity. -/
theorem iterForwardDiff_nonpos_of_isPConvexOn {p : ℕ} {M : ℝ} {g : ℝ → ℝ}
    (hg : IsPConvexOn p (Ioi M) g)
    (hlim : Tendsto (fun n : ℕ ↦ iterForwardDiff p g (n : ℝ)) atTop (𝓝 0))
    {n : ℕ} (hn : M < (n : ℝ)) : iterForwardDiff p g (n : ℝ) ≤ 0 := by
  have hmono : ∀ m : ℕ, iterForwardDiff p g (n : ℝ) ≤ iterForwardDiff p g ((m + n : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      refine ih.trans ?_
      have hstep : iterForwardDiff (p + 1) g ((m + n : ℕ) : ℝ) =
          iterForwardDiff p g ((m + 1 + n : ℕ) : ℝ) - iterForwardDiff p g ((m + n : ℕ) : ℝ) := by
        rw [iterForwardDiff_succ, forwardDiff_def]; push_cast; ring_nf
      have hpos : 0 ≤ iterForwardDiff (p + 1) g ((m + n : ℕ) : ℝ) := by
        refine iterForwardDiff_succ_nonneg_of_isPConvexOn hg ?_
        have : (n : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left n m
        linarith
      linarith
  exact ge_of_tendsto' (hlim.comp (tendsto_add_atTop_nat n)) hmono

end NewtonInterpolationAndBuildingBlocks

end Papers.arxiv_2302_01865
