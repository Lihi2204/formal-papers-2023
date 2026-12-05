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

public import PaperLib.Algebra.Polynomial.DividedDifference
public import PaperLib.NumberTheory.LSeries.LerchZeta
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Convex.Function

/-!
# Definitions and Basic Identities for Weighted Hurwitz Zeta Series

Defines forward differences, divided differences, $p$-convexity/$p$-concavity and eventual
monotonicity on $(0, \infty)$, Hurwitz and Lerch zeta functions, and the weighted Hurwitz zeta
series $\mathcal{Z}_\pm(s, a, x)$ (`arXiv:2302.01865`).

## Main declarations

- `forwardDiff`, `iterForwardDiff`: unit-step forward difference and its $p$-fold iterate via
  `fwdDiff`.
- `dividedDiff`, `IsPConvexOn`, `IsPConcaveOn`, `EventuallyPConvex`, `EventuallyPConcave`,
  `EventuallyMonotone`: divided differences via `Lagrange.dividedDiff` and higher-order convexity.
- `hurwitzZetaReal`, `hurwitzZetaR`, `lerchZetaPaper`: Hurwitz and Lerch zeta specializations.
- `weightedHurwitzPlus`, `weightedHurwitzMinus`, `weightedHurwitzAbs`: weighted series
  $\mathcal{Z}_\pm(s, a, x)$ and double-series majorant.
- `hurwitzZetaReal_nat_add`: shift identity $\zeta(s, k + x) = \sum_{n \ge k} (n + x)^{-s}$.
-/

public section

open Complex Real Set Filter
open scoped Topology

namespace Papers.arxiv_2302_01865

section DifferencesAndHigherOrderConvexity

/-- Unit-step forward difference operator $\Delta f(x) = f(x + 1) - f(x)$. -/
abbrev forwardDiff (f : ℝ → ℝ) (x : ℝ) : ℝ := fwdDiff (1 : ℝ) f x

theorem forwardDiff_def (f : ℝ → ℝ) (x : ℝ) : forwardDiff f x = f (x + 1) - f x := by rfl

theorem forwardDiff_add (f g : ℝ → ℝ) (x : ℝ) :
    forwardDiff (fun y ↦ f y + g y) x = forwardDiff f x + forwardDiff g x := by
  simp only [forwardDiff_def]; ring

theorem forwardDiff_sub (f g : ℝ → ℝ) (x : ℝ) :
    forwardDiff (fun y ↦ f y - g y) x = forwardDiff f x - forwardDiff g x := by
  simp only [forwardDiff_def]; ring

theorem forwardDiff_neg (f : ℝ → ℝ) (x : ℝ) :
    forwardDiff (fun y ↦ -f y) x = -forwardDiff f x := by
  simp only [forwardDiff_def]; ring

theorem forwardDiff_const_mul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    forwardDiff (fun y ↦ c * f y) x = c * forwardDiff f x := by
  simp only [forwardDiff_def]; ring

theorem forwardDiff_const (c x : ℝ) : forwardDiff (fun _ ↦ c) x = 0 := by
  simp [forwardDiff_def]

/-- Iterated forward difference operator $\Delta^p f$. -/
abbrev iterForwardDiff (p : ℕ) (f : ℝ → ℝ) : ℝ → ℝ := (fwdDiff (1 : ℝ))^[p] f

theorem iterForwardDiff_zero (f : ℝ → ℝ) : iterForwardDiff 0 f = f := by rfl

theorem iterForwardDiff_succ (p : ℕ) (f : ℝ → ℝ) :
    iterForwardDiff (p + 1) f = forwardDiff (iterForwardDiff p f) := by
  exact Function.iterate_succ_apply' (fwdDiff (1 : ℝ)) p f

/-- Divided difference $f[x_0, \dots, x_n]$ of $f : \mathbb{R} \to \mathbb{R}$ at $n + 1$
nodes via `Lagrange.dividedDiff`. -/
noncomputable abbrev dividedDiff {n : ℕ} (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) : ℝ :=
  Lagrange.dividedDiff x f

theorem dividedDiff_def {n : ℕ} (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) :
    dividedDiff x f = Lagrange.dividedDiff x f := by rfl

/-- $p$-convexity of $f : \mathbb{R} \to \mathbb{R}$ on $I \subseteq \mathbb{R}$
($p \in \mathbb{N} \cup \{-1\}$). -/
def IsPConvexOn (p : ℤ) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  -1 ≤ p ∧
    ∀ x : Fin ((p + 1).toNat + 1) → ℝ, StrictMono x → (∀ i, x i ∈ I) → 0 ≤ dividedDiff x f

theorem isPConvexOn_def (p : ℤ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsPConvexOn p I f = (-1 ≤ p ∧ ∀ x : Fin ((p + 1).toNat + 1) → ℝ,
      StrictMono x → (∀ i, x i ∈ I) → 0 ≤ dividedDiff x f) := by rfl

/-- $p$-concavity of $f : \mathbb{R} \to \mathbb{R}$ on $I \subseteq \mathbb{R}$
($p \in \mathbb{N} \cup \{-1\}$). -/
def IsPConcaveOn (p : ℤ) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  -1 ≤ p ∧
    ∀ x : Fin ((p + 1).toNat + 1) → ℝ, StrictMono x → (∀ i, x i ∈ I) → dividedDiff x f ≤ 0

theorem isPConcaveOn_def (p : ℤ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsPConcaveOn p I f = (-1 ≤ p ∧ ∀ x : Fin ((p + 1).toNat + 1) → ℝ,
      StrictMono x → (∀ i, x i ∈ I) → dividedDiff x f ≤ 0) := by rfl

/-- Eventual $p$-convexity of $f$ on $(0, \infty)$. -/
def EventuallyPConvex (p : ℤ) (f : ℝ → ℝ) : Prop := ∃ M : ℝ, 0 ≤ M ∧ IsPConvexOn p (Ioi M) f

theorem eventuallyPConvex_def (p : ℤ) (f : ℝ → ℝ) :
    EventuallyPConvex p f = ∃ M : ℝ, 0 ≤ M ∧ IsPConvexOn p (Ioi M) f := by rfl

/-- Eventual $p$-concavity of $f$ on $(0, \infty)$. -/
def EventuallyPConcave (p : ℤ) (f : ℝ → ℝ) : Prop := ∃ M : ℝ, 0 ≤ M ∧ IsPConcaveOn p (Ioi M) f

theorem eventuallyPConcave_def (p : ℤ) (f : ℝ → ℝ) :
    EventuallyPConcave p f = ∃ M : ℝ, 0 ≤ M ∧ IsPConcaveOn p (Ioi M) f := by rfl

/-- $f$ is eventually monotone on $(0, \infty)$ if it is eventually $0$-convex (increasing)
or eventually $0$-concave (decreasing). -/
def EventuallyMonotone (f : ℝ → ℝ) : Prop :=
  EventuallyPConvex 0 f ∨ EventuallyPConcave 0 f

theorem eventuallyMonotone_def (f : ℝ → ℝ) :
    EventuallyMonotone f = (EventuallyPConvex 0 f ∨ EventuallyPConcave 0 f) := by rfl

end DifferencesAndHigherOrderConvexity

section ZetaCarriers

/-- Hurwitz zeta function $\zeta(s, x)$ for $s \in \mathbb{C}$ and $x > 0$, defined via
`lerchZeta 0 x s`. -/
noncomputable def hurwitzZetaReal (s : ℂ) (x : ℝ) : ℂ := lerchZeta 0 x s

theorem hurwitzZetaReal_def (s : ℂ) (x : ℝ) : hurwitzZetaReal s x = lerchZeta 0 x s := by rfl

@[simp, grind =] theorem hurwitzZetaReal_of_nonpos (s : ℂ) {x : ℝ} (hx : x ≤ 0) :
    hurwitzZetaReal s x = 0 := by exact lerchZeta_of_nonpos 0 hx s

@[simp, grind =] theorem hurwitzZetaReal_one (s : ℂ) : hurwitzZetaReal s 1 = riemannZeta s := by
  exact lerchZeta_zero_one_eq_riemannZeta s

/-- Unit shift identity $\zeta(s, x + 1) = \zeta(s, x) - x^{-s}$ for $x > 0$. -/
theorem hurwitzZetaReal_add_one (s : ℂ) {x : ℝ} (hx : 0 < x) :
    hurwitzZetaReal s (x + 1) = hurwitzZetaReal s x - (x : ℂ) ^ (-s) := by
  exact lerchZeta_beta_add_one_of_int ⟨0, by simp⟩ hx s

/-- Dirichlet series $\sum_{n=0}^{\infty} (n + x)^{-s} = \zeta(s, x)$ for $x > 0$,
$\mathrm{Re}(s) > 1$. -/
theorem hasSum_hurwitzZetaReal {s : ℂ} (hs : 1 < s.re) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + x : ℝ) : ℂ) ^ s) (hurwitzZetaReal s x) := by
  refine (hasSum_lerchZeta_of_one_lt_re 0 hx hs).congr_fun fun n ↦ ?_
  simp

theorem hurwitzZetaReal_eq_tsum {s : ℂ} (hs : 1 < s.re) {x : ℝ} (hx : 0 < x) :
    hurwitzZetaReal s x = ∑' n : ℕ, 1 / (((n : ℝ) + x : ℝ) : ℂ) ^ s :=
  (hasSum_hurwitzZetaReal hs hx).tsum_eq.symm

/-- Real-valued Hurwitz zeta function $\zeta(s, x) \in \mathbb{R}$ for $s, x > 0$. -/
noncomputable def hurwitzZetaR (s x : ℝ) : ℝ := (hurwitzZetaReal (s : ℂ) x).re

theorem hurwitzZetaR_def (s x : ℝ) : hurwitzZetaR s x = (hurwitzZetaReal (s : ℂ) x).re := by rfl

/-- Real Dirichlet series $\zeta(s, x) = \sum_{n=0}^{\infty} (n + x)^{-s}$ for $s > 1, x > 0$. -/
theorem hasSum_hurwitzZetaR {s : ℝ} (hs : 1 < s) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + x) ^ s) (hurwitzZetaR s x) := by
  have hC := hasSum_hurwitzZetaReal (s := (s : ℂ)) (by simpa using hs) hx
  refine (Complex.reCLM.hasSum hC).congr_fun fun n ↦ ?_
  have hpos : 0 < (n : ℝ) + x := by positivity
  simp only [Complex.reCLM_apply, one_div]
  rw [← Complex.ofReal_cpow hpos.le, ← Complex.ofReal_inv, Complex.ofReal_re]

theorem hurwitzZetaR_eq_tsum {s : ℝ} (hs : 1 < s) {x : ℝ} (hx : 0 < x) :
    hurwitzZetaR s x = ∑' n : ℕ, 1 / ((n : ℝ) + x) ^ s :=
  (hasSum_hurwitzZetaR hs hx).tsum_eq.symm

theorem hurwitzZetaR_pos {s : ℝ} (hs : 1 < s) {x : ℝ} (hx : 0 < x) :
    0 < hurwitzZetaR s x := by
  have hsum := hasSum_hurwitzZetaR hs hx
  rw [← hsum.tsum_eq]
  exact hsum.summable.tsum_pos (fun n ↦ by positivity) 0 (by positivity)

/-- Two-parameter Lerch zeta function $L(\lambda, s, x) = \sum_{n=0}^{\infty} e^{2\pi i \lambda n}
(n + x)^{-s}$. -/
noncomputable def lerchZetaPaper (lam : ℝ) (s : ℂ) (x : ℝ) : ℂ := lerchZeta lam x s

theorem lerchZetaPaper_def (lam : ℝ) (s : ℂ) (x : ℝ) :
    lerchZetaPaper lam s x = lerchZeta lam x s := by rfl

/-- Dirichlet series representation of `lerchZetaPaper` for $x > 0$ and $\mathrm{Re}(s) > 1$. -/
theorem hasSum_lerchZetaPaper {lam : ℝ} {s : ℂ} (hs : 1 < s.re) {x : ℝ} (hx : 0 < x) :
    HasSum
      (fun n : ℕ ↦
        Complex.exp (2 * (π : ℂ) * I * (lam : ℂ) * (n : ℂ)) / (((n : ℝ) + x : ℝ) : ℂ) ^ s)
      (lerchZetaPaper lam s x) := by
  refine (hasSum_lerchZeta_of_one_lt_re lam hx hs).congr_fun fun n ↦ ?_
  congr 2; ring

/-- Lemma 1 (`lem:shiftzeta`): $\zeta(s, k + x) = \sum_{n \ge k} (n + x)^{-s}$ for $k + x > 0$ and
$\mathrm{Re}(s) > 1$. -/
theorem hurwitzZetaReal_nat_add (x : ℝ) (k : ℕ) (hkx : 0 < (k : ℝ) + x)
    {s : ℂ} (hs : 1 < s.re) :
    hurwitzZetaReal s ((k : ℝ) + x) =
      ∑' m : ℕ, 1 / ((((m + k : ℕ) : ℝ) + x : ℝ) : ℂ) ^ s := by
  rw [hurwitzZetaReal_eq_tsum hs hkx]
  refine tsum_congr fun m ↦ ?_
  push_cast; congr 2; ring

end ZetaCarriers

section WeightedSeriesDefs

/-- Non-alternating weighted Hurwitz zeta series
$\mathcal{Z}_+(s, a, x) = \sum_{k \ge 1} (k + x)^a \zeta(s, k + x)$. -/
noncomputable def weightedHurwitzPlus (s : ℂ) (a : ℕ) (x : ℝ) : ℂ :=
  ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ a *
    hurwitzZetaReal s (((k + 1 : ℕ) : ℝ) + x)

theorem weightedHurwitzPlus_def (s : ℂ) (a : ℕ) (x : ℝ) :
    weightedHurwitzPlus s a x = ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ a *
      hurwitzZetaReal s (((k + 1 : ℕ) : ℝ) + x) := by rfl

/-- Alternating weighted Hurwitz zeta series
$\mathcal{Z}_-(s, a, x) = \sum_{k \ge 1} (-1)^k (k + x)^a \zeta(s, k + x)$. -/
noncomputable def weightedHurwitzMinus (s : ℂ) (a : ℕ) (x : ℝ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ a *
    hurwitzZetaReal s (((k + 1 : ℕ) : ℝ) + x)

theorem weightedHurwitzMinus_def (s : ℂ) (a : ℕ) (x : ℝ) :
    weightedHurwitzMinus s a x = ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) *
      (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ a *
      hurwitzZetaReal s (((k + 1 : ℕ) : ℝ) + x) := by rfl

/-- Double-series absolute majorant
$\mathrm{abs}(\mathcal{Z}_\pm(s, a, x)) = \sum_{k \ge 1} \sum_{n \ge 0} \left|\frac{(k + x)^a}
{(n + k + x)^s}\right|$. -/
noncomputable def weightedHurwitzAbs (s : ℂ) (a : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, ∑' n : ℕ,
    ‖(((k + 1 : ℕ) : ℝ) + x : ℂ) ^ a /
      (((n : ℝ) + ((k + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ s‖

theorem weightedHurwitzAbs_def (s : ℂ) (a : ℕ) (x : ℝ) :
    weightedHurwitzAbs s a x = ∑' k : ℕ, ∑' n : ℕ,
      ‖(((k + 1 : ℕ) : ℝ) + x : ℂ) ^ a /
        (((n : ℝ) + ((k + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ s‖ := by rfl

end WeightedSeriesDefs

end Papers.arxiv_2302_01865
