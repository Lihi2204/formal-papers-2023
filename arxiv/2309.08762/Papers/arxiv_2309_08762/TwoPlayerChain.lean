module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Explicit Expressions for Moments of the Duration of a 3-Player Gambler's Ruin",
   arXiv:2309.08762 (arXiv:2309.08762v1), https://arxiv.org/abs/2309.08762. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2309_08762.FiniteSlice

import TauCeti.Probability.Kernel.Composition.Power

/-!
# Two-Player Fair Gambler's Ruin Markov Chain, PGF, and Binomial Moments

This module constructs the canonical discrete-time Markov kernel `twoPlayerKernel` on `ℕ × ℕ` with
absorbing boundary `twoBoundary = {p | p.1 = 0 ∨ p.2 = 0}` for the fair two-player gambler's ruin
game in `arXiv:2309.08762v1`.

Using the finite-slice framework of `FiniteSlice`, we establish almost-sure termination, uniform
exponential and `Lp` moment regularity on each fixed-capital slice `a + b = M`, the probability
generating function recurrence (Eq. 1), Taylor expansion around `y = 1` (Eq. 2), binomial-moment
recurrence (Eq. 3), maximum-principle uniqueness, discrete Poisson comparison bounds, Stirling
conversion to raw moments, and the repaired central-moment binomial conversion.

## Main declarations

* `Papers.arxiv_2309_08762.twoBoundary`, `Papers.arxiv_2309_08762.twoPlayerKernel`,
  `Papers.arxiv_2309_08762.twoPlayerDuration`, `Papers.arxiv_2309_08762.twoPlayerPgf`,
  `Papers.arxiv_2309_08762.twoPlayerBinomMoment`, `Papers.arxiv_2309_08762.twoPlayerRawMoment`,
  `Papers.arxiv_2309_08762.twoPlayerCentralMoment`: two-player chain, duration, PGF, and moments.
* `Papers.arxiv_2309_08762.twoPlayer_ae_ruinTime_ne_top`,
  `Papers.arxiv_2309_08762.twoPlayer_slice_regularity`,
  `Papers.arxiv_2309_08762.twoPlayer_memLp`: almost-sure termination and moment regularity.
* `Papers.arxiv_2309_08762.twoPlayerPgf_step_on_slice`,
  `Papers.arxiv_2309_08762.twoPlayerPgf_hasSum_at_one`,
  `Papers.arxiv_2309_08762.twoPlayerBinomMoment_step`,
  `Papers.arxiv_2309_08762.twoPlayerBinomMoment_unique`,
  `Papers.arxiv_2309_08762.twoPlayer_poisson_comparison`: functional equations and maximum
  principles.
* `Papers.arxiv_2309_08762.twoPlayerRawMoment_eq_stirling`,
  `Papers.arxiv_2309_08762.twoPlayerCentralMoment_eq_sum_rawMoment`: Stirling and central-moment
  conversions.

## Source correspondence

* `main.tex` lines 57–61, 252–309 (two-player chain, PGF Eq. (1),
  Taylor expansion Eq. (2), Stirling formula, repaired central-moment conversion, binomial-moment
  recurrence Eq. (3), and maximum principle).

## Formalization Notes

The printed formula on line 285 of `main.tex` writes `E[D(A, B)]^j` in place of `E[D(A, B)^j]`.
`twoPlayerCentralMoment_eq_sum_rawMoment` states the repaired identity; the counterexample to the
printed version is proved in `TwoPlayerMoments`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2309_08762

section TwoPlayerChain

/-- Absorbing ruin boundary for the two-player game: either player has `0` dollars. -/
def twoBoundary : Set (ℕ × ℕ) := {p | p.1 = 0 ∨ p.2 = 0}

/-- Definitional unfolding of `twoBoundary`. -/
theorem twoBoundary_def : twoBoundary = {p : ℕ × ℕ | p.1 = 0 ∨ p.2 = 0} := (rfl)

/-- Membership equivalence for `twoBoundary`. -/
@[simp, grind =]
theorem mem_twoBoundary_iff {p : ℕ × ℕ} : p ∈ twoBoundary ↔ p.1 = 0 ∨ p.2 = 0 := by
  rw [twoBoundary_def, Set.mem_ofPred_eq]

/-- Measurability of `twoBoundary`. -/
theorem measurableSet_twoBoundary : MeasurableSet twoBoundary := MeasurableSet.of_discrete

/-- Canonical Markov transition kernel on `ℕ × ℕ` for the two-player fair gambler's ruin. -/
def twoPlayerKernel : Kernel (ℕ × ℕ) (ℕ × ℕ) :=
  Kernel.ofFunOfCountable fun p ↦
    if p.1 = 0 ∨ p.2 = 0 then Measure.dirac p
    else (2⁻¹ : ℝ≥0∞) • Measure.dirac (p.1 + 1, p.2 - 1) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (p.1 - 1, p.2 + 1)

/-- Pointwise evaluation formula for `twoPlayerKernel`. -/
theorem twoPlayerKernel_apply (p : ℕ × ℕ) :
    twoPlayerKernel p =
      if p.1 = 0 ∨ p.2 = 0 then Measure.dirac p
      else (2⁻¹ : ℝ≥0∞) • Measure.dirac (p.1 + 1, p.2 - 1) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (p.1 - 1, p.2 + 1) := (rfl)

/-- `twoPlayerKernel` is a Markov transition kernel. -/
instance instIsMarkovKernelTwoPlayerKernel : IsMarkovKernel twoPlayerKernel := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  rw [twoPlayerKernel_apply]; split_ifs
  · simp
  · have hhalves : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
      simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)
    simp [hhalves]

/-- On the boundary `a = 0 ∨ b = 0`, `twoPlayerKernel` stays put at `(a, b)`. -/
@[simp]
theorem twoPlayerKernel_apply_of_boundary {a b : ℕ} (h : a = 0 ∨ b = 0) :
    twoPlayerKernel (a, b) = Measure.dirac (a, b) := by
  simp [twoPlayerKernel_apply, h]

/-- In the interior `0 < a` and `0 < b`, `twoPlayerKernel` moves symmetrically to `(a + 1, b - 1)`
and `(a - 1, b + 1)` with probability `1 / 2` each. -/
theorem twoPlayerKernel_apply_of_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    twoPlayerKernel (a, b) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (a + 1, b - 1) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (a - 1, b + 1) := by
  simp [twoPlayerKernel_apply, ha.ne', hb.ne']

/-- Every real-valued function `f : ℕ × ℕ → ℝ` integrates against `twoPlayerKernel (a, b)` at
interior states to `(1 / 2) * (f (a + 1, b - 1) + f (a - 1, b + 1))`. -/
theorem integral_twoPlayerKernel_of_pos (f : ℕ × ℕ → ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y, f y ∂twoPlayerKernel (a, b) =
      (1 / 2 : ℝ) * (f (a + 1, b - 1) + f (a - 1, b + 1)) := by
  rw [twoPlayerKernel_apply_of_pos ha hb]
  have hne : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h1 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac (a + 1, b - 1)) :=
    (integrable_dirac (by simp)).smul_measure hne
  have h2 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac (a - 1, b + 1)) :=
    (integrable_dirac (by simp)).smul_measure hne
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv]; ring

private def twoSliceFun (M : ℕ) (i : Fin (M + 1)) : Measure (Fin (M + 1)) :=
  if h : i.1 = 0 ∨ M - i.1 = 0 then Measure.dirac i
  else (2⁻¹ : ℝ≥0∞) • Measure.dirac ⟨i.1 + 1, by omega⟩ +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac ⟨i.1 - 1, by omega⟩

private def twoSliceKernel (M : ℕ) : Kernel (Fin (M + 1)) (Fin (M + 1)) :=
  Kernel.ofFunOfCountable (twoSliceFun M)

private instance instIsMarkovKernelTwoSliceKernel (M : ℕ) :
    IsMarkovKernel (twoSliceKernel M) := by
  refine ⟨fun i ↦ ⟨?_⟩⟩
  change twoSliceFun M i Set.univ = 1
  dsimp only [twoSliceFun]; split_ifs
  · simp
  · have hhalves : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
      simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)
    simp [hhalves]

private lemma twoSliceKernel_map_val (M : ℕ) (i : Fin (M + 1)) :
    (twoSliceKernel M i).map (fun j : Fin (M + 1) ↦ (j.1, M - j.1)) =
      twoPlayerKernel (i.1, M - i.1) := by
  change (twoSliceFun M i).map (fun j : Fin (M + 1) ↦ (j.1, M - j.1)) =
    twoPlayerKernel (i.1, M - i.1)
  rw [twoPlayerKernel_apply]; dsimp only [twoSliceFun]
  have hm : Measurable (fun j : Fin (M + 1) ↦ (j.1, M - j.1)) := measurable_of_countable _
  split_ifs
  · rw [Measure.map_dirac' hm i]
  · rw [Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
      Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm, Measure.map_dirac' hm]
    rw [show M - (i.1 + 1) = (M - i.1) - 1 by omega, show M - (i.1 - 1) = (M - i.1) + 1 by omega]

private lemma twoSlice_reach_boundary (M : ℕ) (i : Fin (M + 1)) :
    ∃ n : ℕ, 0 < (twoSliceKernel M ^ n) i
      ((fun j : Fin (M + 1) ↦ (j.1, M - j.1)) ⁻¹' twoBoundary) := by
  have hdec : ∀ (a : ℕ) (z : Fin (M + 1)), z.1 = a →
      ∃ n : ℕ, 0 < (twoSliceKernel M ^ n) z
        ((fun j : Fin (M + 1) ↦ (j.1, M - j.1)) ⁻¹' twoBoundary) := by
    intro a
    induction a with
    | zero =>
      intro z hz; refine ⟨0, ?_⟩
      rw [pow_zero, Kernel.one_def, Kernel.id_apply,
        Measure.dirac_apply' _ MeasurableSet.of_discrete]
      simp [mem_twoBoundary_iff, hz]
    | succ a ih =>
      intro z hz
      by_cases hb : M - z.1 = 0
      · refine ⟨0, ?_⟩
        rw [pow_zero, Kernel.one_def, Kernel.id_apply,
          Measure.dirac_apply' _ MeasurableSet.of_discrete]
        simp [mem_twoBoundary_iff, hb]
      · set z' : Fin (M + 1) := ⟨z.1 - 1, by omega⟩
        obtain ⟨n, hn⟩ := ih z' (by dsimp [z']; omega)
        refine ⟨1 + n, Kernel.pow_add_apply_pos (y := z') ?_ hn⟩
        rw [pow_one]; change (twoSliceFun M z) {z'} > 0
        have hcond : ¬(z.1 = 0 ∨ M - z.1 = 0) := by omega
        simp only [twoSliceFun, hcond, ↓reduceDIte, add_apply, smul_apply, smul_eq_mul]
        exact lt_of_lt_of_le (by simp [z']) le_add_self
  exact hdec i.1 i rfl

/-- The two-player ruin duration random variable `D(ω) : ℕ`. -/
def twoPlayerDuration (ω : ℕ → ℕ × ℕ) : ℕ := ruinDuration twoBoundary ω

/-- Definitional unfolding of `twoPlayerDuration`. -/
theorem twoPlayerDuration_def (ω : ℕ → ℕ × ℕ) :
    twoPlayerDuration ω = ruinDuration twoBoundary ω := (rfl)

/-- Probability generating function `F(A, B)(y) = E[y ^ D(A, B)]` of the two-player gambler's ruin
duration. -/
def twoPlayerPgf (A B : ℕ) (y : ℝ) : ℝ :=
  pgf twoPlayerDuration (markovChainLaw (Measure.dirac (A, B)) twoPlayerKernel) y

/-- Definitional unfolding of `twoPlayerPgf`. -/
theorem twoPlayerPgf_def (A B : ℕ) (y : ℝ) :
    twoPlayerPgf A B y =
      pgf twoPlayerDuration (markovChainLaw (Measure.dirac (A, B)) twoPlayerKernel) y := (rfl)

/-- Binomial moment `f_i(A, B) = E[choose D(A, B) i]` for the two-player gambler's ruin. -/
def twoPlayerBinomMoment (A B i : ℕ) : ℝ := binomMoment twoPlayerKernel twoBoundary (A, B) i

/-- Definitional unfolding of `twoPlayerBinomMoment`. -/
theorem twoPlayerBinomMoment_def (A B i : ℕ) :
    twoPlayerBinomMoment A B i = binomMoment twoPlayerKernel twoBoundary (A, B) i := (rfl)

/-- Raw `i`-th moment `E[D(A, B)^i]` for the two-player gambler's ruin. -/
def twoPlayerRawMoment (A B i : ℕ) : ℝ :=
  moment (fun ω ↦ (twoPlayerDuration ω : ℝ)) i
    (markovChainLaw (Measure.dirac (A, B)) twoPlayerKernel)

/-- Definitional unfolding of `twoPlayerRawMoment`. -/
theorem twoPlayerRawMoment_def (A B i : ℕ) :
    twoPlayerRawMoment A B i =
      moment (fun ω ↦ (twoPlayerDuration ω : ℝ)) i
        (markovChainLaw (Measure.dirac (A, B)) twoPlayerKernel) := (rfl)

/-- Central `i`-th moment `m_i(D(A, B)) = E[(D - E[D])^i]` for the two-player gambler's ruin. -/
def twoPlayerCentralMoment (A B i : ℕ) : ℝ :=
  centralMoment (fun ω ↦ (twoPlayerDuration ω : ℝ)) i
    (markovChainLaw (Measure.dirac (A, B)) twoPlayerKernel)

/-- Definitional unfolding of `twoPlayerCentralMoment`. -/
theorem twoPlayerCentralMoment_def (A B i : ℕ) :
    twoPlayerCentralMoment A B i =
      centralMoment (fun ω ↦ (twoPlayerDuration ω : ℝ)) i
        (markovChainLaw (Measure.dirac (A, B)) twoPlayerKernel) := (rfl)

/-- Almost-sure finiteness of the two-player gambler's ruin stopping time from every starting
capital `(A, B)`. -/
theorem twoPlayer_ae_ruinTime_ne_top (A B : ℕ) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac (A, B)) twoPlayerKernel, ruinTime twoBoundary ω ≠ ⊤ := by
  have h := (finite_slice_moments_api (twoSliceKernel (A + B)) twoPlayerKernel
    (twoSliceKernel_map_val (A + B)) measurableSet_twoBoundary
    (twoSlice_reach_boundary (A + B))).1 ⟨A, Nat.lt_succ_of_le (Nat.le_add_right A B)⟩
  simpa only [Nat.add_sub_cancel_left] using h

/-- Uniform exponential-moment and `Lp`-moment regularity on each fixed-total-capital slice
`a + b = M` for the two-player chain. -/
theorem twoPlayer_slice_regularity (M : ℕ) :
    (∃ t : ℝ, 0 < t ∧ ∀ a b : ℕ, a + b = M →
      Integrable (fun ω ↦ Real.exp (t * (twoPlayerDuration ω : ℝ)))
        (markovChainLaw (Measure.dirac (a, b)) twoPlayerKernel)) ∧
      (∀ a b p : ℕ, a + b = M →
        MemLp (fun ω ↦ (twoPlayerDuration ω : ℝ)) p
          (markovChainLaw (Measure.dirac (a, b)) twoPlayerKernel)) ∧
      (∀ a b i : ℕ, a + b = M →
        iteratedDeriv i (twoPlayerPgf a b) 1 =
          (i.factorial : ℝ) * twoPlayerBinomMoment a b i) := by
  have hapi := finite_slice_moments_api (twoSliceKernel M) twoPlayerKernel
    (twoSliceKernel_map_val M) measurableSet_twoBoundary (twoSlice_reach_boundary M)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t, ht, hexp⟩ := hapi.2.1
    refine ⟨t, ht, fun a b hab ↦ ?_⟩
    simpa only [twoPlayerDuration_def, ← hab, Nat.add_sub_cancel_left] using hexp ⟨a, by omega⟩
  · intro a b p hab
    simpa only [twoPlayerDuration_def, ← hab, Nat.add_sub_cancel_left] using
      hapi.2.2.1 ⟨a, by omega⟩ p
  · intro a b i hab
    have hfun : twoPlayerPgf a b =
        pgf (ruinDuration twoBoundary) (markovChainLaw (Measure.dirac (a, b)) twoPlayerKernel) := by
      ext y; rfl
    rw [hfun, twoPlayerBinomMoment_def]
    have hd := hapi.2.2.2.1 ⟨a, by omega⟩ i
    simpa only [Fin.val_mk, ← hab, Nat.add_sub_cancel_left] using hd

/-- All polynomial powers `D^p` are integrable for the two-player ruin duration at every `(A, B)`.
-/
theorem twoPlayer_memLp (A B p : ℕ) :
    MemLp (fun ω ↦ (twoPlayerDuration ω : ℝ)) p
      (markovChainLaw (Measure.dirac (A, B)) twoPlayerKernel) :=
  (twoPlayer_slice_regularity (A + B)).2.1 A B p rfl

/-- Boundary value of the two-player PGF when player 1 or player 2 starts broke: `F(A, B)(y) = 1`.
-/
@[simp, grind =]
theorem twoPlayerPgf_of_boundary {A B : ℕ} (h : A = 0 ∨ B = 0) (y : ℝ) :
    twoPlayerPgf A B y = 1 := by
  have hdur : twoPlayerDuration = ruinDuration twoBoundary := funext twoPlayerDuration_def
  rw [twoPlayerPgf_def, hdur]
  exact pgf_ruinDuration_eq_one_of_mem twoPlayerKernel measurableSet_twoBoundary h y

/-- **Two-player PGF functional equation**: on each slice `a + b = M`, there exists `t > 0`
such that for all `|y| < exp t` and all `0 < a, 0 < b` with `a + b = M`,
`F(a, b)(y) = (y / 2) * (F(a + 1, b - 1)(y) + F(a - 1, b + 1)(y))`. -/
theorem twoPlayerPgf_step_on_slice (M : ℕ) :
    ∃ t : ℝ, 0 < t ∧ ∀ a b : ℕ, a + b = M → 0 < a → 0 < b → ∀ y : ℝ, |y| < Real.exp t →
      twoPlayerPgf a b y =
        (y / 2) * (twoPlayerPgf (a + 1) (b - 1) y + twoPlayerPgf (a - 1) (b + 1) y) := by
  obtain ⟨t, ht_pos, hstep⟩ := finite_slice_pgf_step (twoSliceKernel M) twoPlayerKernel
    (twoSliceKernel_map_val M) measurableSet_twoBoundary (twoSlice_reach_boundary M)
  refine ⟨t, ht_pos, fun a b hab ha hb y hy ↦ ?_⟩
  have hnb : ((⟨a, by omega⟩ : Fin (M + 1)).1, M - (⟨a, by omega⟩ : Fin (M + 1)).1) ∉
      twoBoundary := by
    dsimp only; rw [mem_twoBoundary_iff, not_or]; exact ⟨ha.ne', by omega⟩
  have hx := hstep ⟨a, by omega⟩ hnb y hy
  simp only [Nat.add_sub_cancel_left, ← hab] at hx
  have hint := integral_twoPlayerKernel_of_pos (fun z ↦
    pgf (ruinDuration twoBoundary) (markovChainLaw (Measure.dirac z) twoPlayerKernel) y) ha hb
  rw [twoPlayerPgf_def, twoPlayerPgf_def, twoPlayerPgf_def]
  have hdur : twoPlayerDuration = ruinDuration twoBoundary := funext twoPlayerDuration_def
  rw [hdur, hx, hint]; ring

/-- **Taylor expansion around `y = 1`**: `F(A, B)` has a convergent power series around `1` with
coefficients equal to the binomial moments `twoPlayerBinomMoment A B i`. -/
theorem twoPlayerPgf_hasSum_at_one (A B : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ, |y - 1| < r →
      HasSum (fun i : ℕ ↦ twoPlayerBinomMoment A B i * (y - 1) ^ i) (twoPlayerPgf A B y) := by
  have h := finite_slice_pgf_hasSum_at_one (twoSliceKernel (A + B)) twoPlayerKernel
    (twoSliceKernel_map_val (A + B)) measurableSet_twoBoundary (twoSlice_reach_boundary (A + B))
    ⟨A, Nat.lt_succ_of_le (Nat.le_add_right A B)⟩
  have hdur : twoPlayerDuration = ruinDuration twoBoundary := funext twoPlayerDuration_def
  simpa only [Nat.add_sub_cancel_left, twoPlayerPgf_def, hdur, twoPlayerBinomMoment_def] using h

/-- Zeroth two-player binomial moment is `1`. -/
@[simp, grind =]
theorem twoPlayerBinomMoment_zero (A B : ℕ) : twoPlayerBinomMoment A B 0 = 1 :=
  binomMoment_zero twoPlayerKernel twoBoundary (A, B)

/-- Positive two-player binomial moments vanish when either player has `0` dollars. -/
theorem twoPlayerBinomMoment_of_boundary {A B i : ℕ} (h : A = 0 ∨ B = 0) (hi : 0 < i) :
    twoPlayerBinomMoment A B i = 0 :=
  binomMoment_eq_zero_of_mem twoPlayerKernel measurableSet_twoBoundary
    (mem_twoBoundary_iff.mpr h) hi

/-- **Two-player binomial-moment recurrence**: for `0 < A`, `0 < B`, and `0 < i`,
`f_i(A, B) = (1/2)(f_i(A+1, B-1) + f_i(A-1, B+1)) + (1/2)(f_{i-1}(A+1, B-1) + f_{i-1}(A-1, B+1))`.
-/
theorem twoPlayerBinomMoment_step {A B i : ℕ} (ha : 0 < A) (hb : 0 < B) (hi : 0 < i) :
    twoPlayerBinomMoment A B i =
      (1 / 2 : ℝ) * (twoPlayerBinomMoment (A + 1) (B - 1) i +
          twoPlayerBinomMoment (A - 1) (B + 1) i) +
        (1 / 2 : ℝ) * (twoPlayerBinomMoment (A + 1) (B - 1) (i - 1) +
          twoPlayerBinomMoment (A - 1) (B + 1) (i - 1)) := by
  have h := finite_slice_binomMoment_step (twoSliceKernel (A + B)) twoPlayerKernel
    (twoSliceKernel_map_val (A + B)) measurableSet_twoBoundary
    (twoSlice_reach_boundary (A + B)) (x := ⟨A, Nat.lt_succ_of_le (Nat.le_add_right A B)⟩)
    (by simp [mem_twoBoundary_iff, ha.ne', hb.ne']) hi
  simp only [Nat.add_sub_cancel_left] at h
  rw [twoPlayerBinomMoment_def, h,
    integral_twoPlayerKernel_of_pos _ ha hb, integral_twoPlayerKernel_of_pos _ ha hb]
  simp only [twoPlayerBinomMoment_def]

/-- **Maximum-principle uniqueness for two-player binomial moments**: any function `g : ℕ → ℕ → ℝ`
vanishing on `a = 0 ∨ b = 0` and satisfying the same discrete Poisson difference equation on
`0 < a, 0 < b` equals `twoPlayerBinomMoment a b i`. -/
theorem twoPlayerBinomMoment_unique {i : ℕ} (hi : 0 < i) {g : ℕ → ℕ → ℝ}
    (hbdry : ∀ a b : ℕ, a = 0 ∨ b = 0 → g a b = 0)
    (hstep : ∀ a b : ℕ, 0 < a → 0 < b →
      g a b - (1 / 2 : ℝ) * (g (a + 1) (b - 1) + g (a - 1) (b + 1)) =
        (1 / 2 : ℝ) * (twoPlayerBinomMoment (a + 1) (b - 1) (i - 1) +
          twoPlayerBinomMoment (a - 1) (b + 1) (i - 1)))
    (A B : ℕ) : g A B = twoPlayerBinomMoment A B i := by
  let M : ℕ := A + B
  have h := eq_of_finite_slice_poisson_eq (twoSliceKernel M) twoPlayerKernel
    (twoSliceKernel_map_val M) (twoSlice_reach_boundary M)
    (g₁ := fun p ↦ g p.1 p.2) (g₂ := fun p ↦ twoPlayerBinomMoment p.1 p.2 i)
    (fun p hp ↦ by rw [hbdry p.1 p.2 hp, twoPlayerBinomMoment_of_boundary hp hi])
    (fun w hw ↦ by
      simp only [mem_twoBoundary_iff, not_or] at hw
      have ha : 0 < w.1 := Nat.pos_of_ne_zero hw.1
      have hb : 0 < M - w.1 := Nat.pos_of_ne_zero hw.2
      rw [integral_twoPlayerKernel_of_pos _ ha hb, integral_twoPlayerKernel_of_pos _ ha hb]
      dsimp only; rw [hstep w.1 (M - w.1) ha hb]
      linarith [twoPlayerBinomMoment_step ha hb hi])
    ⟨A, Nat.lt_succ_of_le (Nat.le_add_right A B)⟩
  simpa only [M, Nat.add_sub_cancel_left] using h

/-- **Two-player discrete Poisson comparison bound**: if `e : ℕ → ℕ → ℝ` vanishes on the boundary
and has discrete Laplacian bounded by `C` on the fixed-sum slice `a + b = M`, then
`|e A B| ≤ C * twoPlayerBinomMoment A B 1` for every `(A, B)` with `A + B = M`. -/
theorem twoPlayer_poisson_comparison {M : ℕ} {e : ℕ → ℕ → ℝ} {C : ℝ}
    (hbdry : ∀ a b : ℕ, a = 0 ∨ b = 0 → e a b = 0)
    (hstep : ∀ a b : ℕ, a + b = M → 0 < a → 0 < b →
      |e a b - (1 / 2 : ℝ) * (e (a + 1) (b - 1) + e (a - 1) (b + 1))| ≤ C)
    {A B : ℕ} (hAB : A + B = M) :
    |e A B| ≤ C * twoPlayerBinomMoment A B 1 := by
  have h := abs_le_of_finite_slice_poisson_le (twoSliceKernel M) twoPlayerKernel
    (twoSliceKernel_map_val M) measurableSet_twoBoundary (twoSlice_reach_boundary M)
    (e := fun p ↦ e p.1 p.2) (C := C)
    (fun p hp ↦ hbdry p.1 p.2 hp)
    (fun w hw ↦ by
      simp only [mem_twoBoundary_iff, not_or] at hw
      have ha : 0 < w.1 := Nat.pos_of_ne_zero hw.1
      have hb : 0 < M - w.1 := Nat.pos_of_ne_zero hw.2
      rw [integral_twoPlayerKernel_of_pos (fun p ↦ e p.1 p.2) ha hb]
      exact hstep w.1 (M - w.1) (by omega) ha hb)
    ⟨A, by omega⟩
  simpa only [← hAB, Nat.add_sub_cancel_left, twoPlayerBinomMoment_def] using h

/-- **Stirling formula for two-player raw moments**:
`E[D(A, B)^i] = ∑_{j=0}^i j! S(i, j) f_j(A, B)`. -/
theorem twoPlayerRawMoment_eq_stirling (A B i : ℕ) :
    twoPlayerRawMoment A B i =
      ∑ j ∈ Finset.range (i + 1),
        (Nat.stirlingSecond i j : ℝ) * (j.factorial : ℝ) * twoPlayerBinomMoment A B j := by
  have hdur : twoPlayerDuration = ruinDuration twoBoundary := funext twoPlayerDuration_def
  rw [twoPlayerRawMoment_def]; simp only [hdur, twoPlayerBinomMoment_def]
  exact rawMoment_eq_sum_stirling_binomMoment twoPlayerKernel twoBoundary (A, B)
    (fun n ↦ by
      simpa only [hdur] using (integrable_pow_of_memLp_max (twoPlayer_memLp A B (max n 1))).2
        n le_rfl) i

/-- **Binomial conversion for two-player central moments** (repaired form):
`m_i(D(A, B)) = ∑_{j=0}^i (-E[D])^{i-j} C(i, j) E[D^j]`. -/
theorem twoPlayerCentralMoment_eq_sum_rawMoment (A B i : ℕ) :
    twoPlayerCentralMoment A B i =
      ∑ j ∈ Finset.range (i + 1),
        (i.choose j : ℝ) * (-twoPlayerRawMoment A B 1) ^ (i - j) * twoPlayerRawMoment A B j := by
  rw [twoPlayerCentralMoment_def]
  exact centralMoment_eq_sum_moment_of_memLp (twoPlayer_memLp A B (max i 1))

end TwoPlayerChain

end Papers.arxiv_2309_08762

end
