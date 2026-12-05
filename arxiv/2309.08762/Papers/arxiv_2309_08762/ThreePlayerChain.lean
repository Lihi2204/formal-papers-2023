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
# Three-Player Fair Gambler's Ruin Markov Chain, PGF, and Binomial Moments

This module constructs the canonical discrete-time Markov kernel `threePlayerKernel` on
`ℕ × ℕ × ℕ` with absorbing boundary `threeBoundary = {p | p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0}` for
the fair three-player gambler's ruin (equivalently Arthur Engel's three-tower peg transfer game)
stopped as soon as any player goes broke, as studied in `arXiv:2309.08762v1`.

## Main declarations

* `Papers.arxiv_2309_08762.threeBoundary`, `Papers.arxiv_2309_08762.threePlayerKernel`,
  `Papers.arxiv_2309_08762.threePlayerDuration`, `Papers.arxiv_2309_08762.threePlayerPgf`,
  `Papers.arxiv_2309_08762.threePlayerBinomMoment`,
  `Papers.arxiv_2309_08762.threePlayerRawMoment`,
  `Papers.arxiv_2309_08762.threePlayerCentralMoment`: three-player chain, duration, PGF, and
  moments.
* `Papers.arxiv_2309_08762.threePlayer_ae_ruinTime_ne_top`,
  `Papers.arxiv_2309_08762.threePlayer_slice_regularity`,
  `Papers.arxiv_2309_08762.threePlayer_memLp`: almost-sure termination and moment regularity.
* `Papers.arxiv_2309_08762.threePlayerPgf_step_on_slice`,
  `Papers.arxiv_2309_08762.threePlayerPgf_hasSum_at_one`,
  `Papers.arxiv_2309_08762.threePlayerBinomMoment_step`,
  `Papers.arxiv_2309_08762.threePlayerBinomMoment_unique`,
  `Papers.arxiv_2309_08762.threePlayer_poisson_comparison`: functional equations, maximum
  principle, and discrete Poisson comparison bounds.
* `Papers.arxiv_2309_08762.threePlayerRawMoment_eq_stirling`,
  `Papers.arxiv_2309_08762.threePlayerCentralMoment_eq_sum_rawMoment`: Stirling and
  central-moment conversions.

## Source correspondence

* `main.tex` lines 127–158, 310–337 (three-player chain, Poisson
  recurrence, maximum principle, and binomial-moment recurrence).

## Formalization Notes

None in the chain setup or recurrences; the printed third-moment prefactor discrepancy on line 178
of `main.tex` is addressed in `ThreePlayerMoments`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2309_08762

section ThreePlayerChain

/-- Absorbing ruin boundary for the three-player game (until one player goes broke). -/
def threeBoundary : Set (ℕ × ℕ × ℕ) := {p | p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0}

/-- Definitional unfolding of `threeBoundary`. -/
theorem threeBoundary_def :
    threeBoundary = {p : ℕ × ℕ × ℕ | p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0} := (rfl)

/-- Membership equivalence for `threeBoundary`. -/
@[simp, grind =]
theorem mem_threeBoundary_iff {p : ℕ × ℕ × ℕ} :
    p ∈ threeBoundary ↔ p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0 := by
  rw [threeBoundary_def, Set.mem_ofPred_eq]

/-- Measurability of `threeBoundary`. -/
theorem measurableSet_threeBoundary : MeasurableSet threeBoundary := MeasurableSet.of_discrete

/-- Canonical Markov transition kernel on `ℕ × ℕ × ℕ` for the fair three-player gambler's ruin
stopped when any player goes broke. -/
def threePlayerKernel : Kernel (ℕ × ℕ × ℕ) (ℕ × ℕ × ℕ) :=
  Kernel.ofFunOfCountable fun p ↦
    if p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0 then Measure.dirac p
    else (6⁻¹ : ℝ≥0∞) •
      (Measure.dirac (p.1 + 1, p.2.1 - 1, p.2.2) + Measure.dirac (p.1 - 1, p.2.1 + 1, p.2.2) +
       Measure.dirac (p.1 + 1, p.2.1, p.2.2 - 1) + Measure.dirac (p.1 - 1, p.2.1, p.2.2 + 1) +
       Measure.dirac (p.1, p.2.1 + 1, p.2.2 - 1) + Measure.dirac (p.1, p.2.1 - 1, p.2.2 + 1))

/-- Pointwise evaluation formula for `threePlayerKernel`. -/
theorem threePlayerKernel_apply (p : ℕ × ℕ × ℕ) :
    threePlayerKernel p =
      if p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0 then Measure.dirac p
      else (6⁻¹ : ℝ≥0∞) •
        (Measure.dirac (p.1 + 1, p.2.1 - 1, p.2.2) + Measure.dirac (p.1 - 1, p.2.1 + 1, p.2.2) +
         Measure.dirac (p.1 + 1, p.2.1, p.2.2 - 1) + Measure.dirac (p.1 - 1, p.2.1, p.2.2 + 1) +
         Measure.dirac (p.1, p.2.1 + 1, p.2.2 - 1) + Measure.dirac (p.1, p.2.1 - 1, p.2.2 + 1)) :=
  (rfl)

private lemma dirac_add6_univ {α : Type*} [MeasurableSpace α] (x₁ x₂ x₃ x₄ x₅ x₆ : α) :
    ((6⁻¹ : ℝ≥0∞) • (Measure.dirac x₁ + Measure.dirac x₂ + Measure.dirac x₃ +
      Measure.dirac x₄ + Measure.dirac x₅ + Measure.dirac x₆)) Set.univ = 1 := by
  simp only [smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
  rw [show (1 + 1 + 1 + 1 + 1 + 1 : ℝ≥0∞) = 6 by norm_num,
    ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top]

/-- `threePlayerKernel` is a Markov transition kernel. -/
instance instIsMarkovKernelThreePlayerKernel : IsMarkovKernel threePlayerKernel := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  rw [threePlayerKernel_apply]; split_ifs
  · simp
  · exact dirac_add6_univ _ _ _ _ _ _

/-- On the boundary `a = 0 ∨ b = 0 ∨ c = 0`, `threePlayerKernel` stays put at `(a, b, c)`. -/
@[simp]
theorem threePlayerKernel_apply_of_boundary {a b c : ℕ} (h : a = 0 ∨ b = 0 ∨ c = 0) :
    threePlayerKernel (a, b, c) = Measure.dirac (a, b, c) := by
  simp [threePlayerKernel_apply, h]

/-- In the interior `0 < a`, `0 < b`, `0 < c`, `threePlayerKernel` steps uniformly across the six
single-dollar transfers. -/
theorem threePlayerKernel_apply_of_pos {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    threePlayerKernel (a, b, c) =
      (6⁻¹ : ℝ≥0∞) •
        (Measure.dirac (a + 1, b - 1, c) + Measure.dirac (a - 1, b + 1, c) +
         Measure.dirac (a + 1, b, c - 1) + Measure.dirac (a - 1, b, c + 1) +
         Measure.dirac (a, b + 1, c - 1) + Measure.dirac (a, b - 1, c + 1)) := by
  simp [threePlayerKernel_apply, ha.ne', hb.ne', hc.ne']

private lemma integral_add6_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : α → ℝ) (x₁ x₂ x₃ x₄ x₅ x₆ : α) :
    ∫ y, f y ∂(Measure.dirac x₁ + Measure.dirac x₂ + Measure.dirac x₃ +
        Measure.dirac x₄ + Measure.dirac x₅ + Measure.dirac x₆) =
      f x₁ + f x₂ + f x₃ + f x₄ + f x₅ + f x₆ := by
  have hint : ∀ x : α, Integrable f (Measure.dirac x) := fun x ↦ integrable_dirac (by simp)
  have h12 := (hint x₁).add_measure (hint x₂)
  have h13 := h12.add_measure (hint x₃)
  have h14 := h13.add_measure (hint x₄)
  have h15 := h14.add_measure (hint x₅)
  rw [integral_add_measure h15 (hint x₆), integral_add_measure h14 (hint x₅),
    integral_add_measure h13 (hint x₄), integral_add_measure h12 (hint x₃),
    integral_add_measure (hint x₁) (hint x₂)]
  simp only [integral_dirac]

/-- Every real-valued function `f : ℕ × ℕ × ℕ → ℝ` integrates against `threePlayerKernel (a, b, c)`
at interior states to `(1 / 6)` times the sum over the six single-dollar neighbors. -/
theorem integral_threePlayerKernel_of_pos (f : ℕ × ℕ × ℕ → ℝ) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ y, f y ∂threePlayerKernel (a, b, c) =
      (1 / 6 : ℝ) * (f (a + 1, b - 1, c) + f (a - 1, b + 1, c) +
        f (a + 1, b, c - 1) + f (a - 1, b, c + 1) +
        f (a, b + 1, c - 1) + f (a, b - 1, c + 1)) := by
  rw [threePlayerKernel_apply_of_pos ha hb hc, integral_smul_measure, integral_add6_dirac,
    smul_eq_mul]
  norm_num [ENNReal.toReal_inv]

private abbrev ThreeSlice (M : ℕ) : Type :=
  {p : Fin (M + 1) × Fin (M + 1) // p.1.val + p.2.val ≤ M}

private def threeVal (M : ℕ) (p : ThreeSlice M) : ℕ × ℕ × ℕ :=
  (p.1.1.val, p.1.2.val, M - (p.1.1.val + p.1.2.val))

private def mkThreeSlice (M a b : ℕ) (h : a + b ≤ M) : ThreeSlice M :=
  ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), h⟩

private def threeSliceFun (M : ℕ) (p : ThreeSlice M) : Measure (ThreeSlice M) :=
  let a := p.1.1.val; let b := p.1.2.val
  if h : a = 0 ∨ b = 0 ∨ M - (a + b) = 0 then Measure.dirac p
  else (6⁻¹ : ℝ≥0∞) •
    (Measure.dirac (mkThreeSlice M (a + 1) (b - 1) (by omega)) +
     Measure.dirac (mkThreeSlice M (a - 1) (b + 1) (by omega)) +
     Measure.dirac (mkThreeSlice M (a + 1) b (by omega)) +
     Measure.dirac (mkThreeSlice M (a - 1) b (by omega)) +
     Measure.dirac (mkThreeSlice M a (b + 1) (by omega)) +
     Measure.dirac (mkThreeSlice M a (b - 1) (by omega)))

private def threeSliceKernel (M : ℕ) : Kernel (ThreeSlice M) (ThreeSlice M) :=
  Kernel.ofFunOfCountable (threeSliceFun M)

private instance instIsMarkovKernelThreeSliceKernel (M : ℕ) :
    IsMarkovKernel (threeSliceKernel M) := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  change threeSliceFun M p Set.univ = 1
  dsimp only [threeSliceFun]; split_ifs
  · simp
  · exact dirac_add6_univ _ _ _ _ _ _

private lemma threeSliceKernel_map_val (M : ℕ) (p : ThreeSlice M) :
    (threeSliceKernel M p).map (threeVal M) = threePlayerKernel (threeVal M p) := by
  change (threeSliceFun M p).map (threeVal M) = threePlayerKernel (threeVal M p)
  rw [threePlayerKernel_apply]
  have hm : Measurable (threeVal M) := measurable_of_countable _
  by_cases h : p.1.1.val = 0 ∨ p.1.2.val = 0 ∨ M - (p.1.1.val + p.1.2.val) = 0
  · simp only [threeSliceFun, threeVal, h, ↓reduceDIte, ↓reduceIte]
    exact Measure.map_dirac' hm p
  · have ha : 0 < p.1.1.val := Nat.pos_of_ne_zero (by omega)
    have hb : 0 < p.1.2.val := Nat.pos_of_ne_zero (by omega)
    have hc : 0 < M - (p.1.1.val + p.1.2.val) := Nat.pos_of_ne_zero (by omega)
    have hp_le : p.1.1.val + p.1.2.val ≤ M := p.2
    simp only [threeSliceFun, threeVal, h, ↓reduceDIte, ↓reduceIte]
    rw [Measure.map_smul _ hm.aemeasurable]
    simp only [Measure.map_add _ _ hm, Measure.map_dirac' hm, threeVal, mkThreeSlice]
    rw [show M - (p.1.1.val + 1 + (p.1.2.val - 1)) = M - (p.1.1.val + p.1.2.val) by omega,
      show M - (p.1.1.val - 1 + (p.1.2.val + 1)) = M - (p.1.1.val + p.1.2.val) by omega,
      show M - (p.1.1.val + 1 + p.1.2.val) = M - (p.1.1.val + p.1.2.val) - 1 by omega,
      show M - (p.1.1.val - 1 + p.1.2.val) = M - (p.1.1.val + p.1.2.val) + 1 by omega,
      show M - (p.1.1.val + (p.1.2.val + 1)) = M - (p.1.1.val + p.1.2.val) - 1 by omega,
      show M - (p.1.1.val + (p.1.2.val - 1)) = M - (p.1.1.val + p.1.2.val) + 1 by omega]

private lemma threeSlice_reach_boundary (M : ℕ) (p : ThreeSlice M) :
    ∃ n : ℕ, 0 < (threeSliceKernel M ^ n) p (threeVal M ⁻¹' threeBoundary) := by
  have hdec : ∀ (a : ℕ) (z : ThreeSlice M), z.1.1.val = a →
      ∃ n : ℕ, 0 < (threeSliceKernel M ^ n) z (threeVal M ⁻¹' threeBoundary) := by
    intro a
    induction a with
    | zero =>
      intro z hz; refine ⟨0, ?_⟩
      rw [pow_zero, Kernel.one_def, Kernel.id_apply,
        Measure.dirac_apply' _ MeasurableSet.of_discrete]
      simp [threeVal, mem_threeBoundary_iff, hz]
    | succ a ih =>
      intro z hz
      by_cases hbc : z.1.2.val = 0 ∨ M - (z.1.1.val + z.1.2.val) = 0
      · refine ⟨0, ?_⟩
        rw [pow_zero, Kernel.one_def, Kernel.id_apply,
          Measure.dirac_apply' _ MeasurableSet.of_discrete]
        have hmem : z ∈ threeVal M ⁻¹' threeBoundary := by
          rw [Set.mem_preimage, threeVal, mem_threeBoundary_iff]; exact Or.inr hbc
        rw [Set.indicator_of_mem hmem]; simp
      · have hz_le : z.1.1.val + z.1.2.val ≤ M := z.2
        set z' : ThreeSlice M := mkThreeSlice M (z.1.1.val - 1) (z.1.2.val + 1) (by omega)
        obtain ⟨n, hn⟩ := ih z' (by dsimp [z', mkThreeSlice]; omega)
        refine ⟨1 + n, Kernel.pow_add_apply_pos (y := z') ?_ hn⟩
        rw [pow_one]; change (threeSliceFun M z) {z'} > 0
        have hcond : ¬(z.1.1.val = 0 ∨ z.1.2.val = 0 ∨ M - (z.1.1.val + z.1.2.val) = 0) := by
          omega
        simp only [threeSliceFun, hcond, ↓reduceDIte, smul_apply, smul_eq_mul]
        refine ENNReal.mul_pos (by norm_num) ?_
        simp only [add_apply]
        have hpos : (0 : ℝ≥0∞) < Measure.dirac (mkThreeSlice M (z.1.1.val - 1)
            (z.1.2.val + 1) (by omega)) {z'} := by simp [z']
        refine (lt_of_lt_of_le hpos ?_).ne'
        exact le_trans le_add_self (le_trans le_self_add (le_trans le_self_add
          (le_trans le_self_add le_self_add)))
  exact hdec p.1.1.val p rfl

/-- The three-player ruin duration random variable `D(ω) : ℕ`. -/
def threePlayerDuration (ω : ℕ → ℕ × ℕ × ℕ) : ℕ := ruinDuration threeBoundary ω

/-- Definitional unfolding of `threePlayerDuration`. -/
theorem threePlayerDuration_def (ω : ℕ → ℕ × ℕ × ℕ) :
    threePlayerDuration ω = ruinDuration threeBoundary ω := (rfl)

/-- Probability generating function `F(A, B, C)(y) = E[y ^ D(A, B, C)]` for three players. -/
def threePlayerPgf (A B C : ℕ) (y : ℝ) : ℝ :=
  pgf threePlayerDuration (markovChainLaw (Measure.dirac (A, B, C)) threePlayerKernel) y

/-- Definitional unfolding of `threePlayerPgf`. -/
theorem threePlayerPgf_def (A B C : ℕ) (y : ℝ) :
    threePlayerPgf A B C y =
      pgf threePlayerDuration (markovChainLaw (Measure.dirac (A, B, C)) threePlayerKernel) y :=
  (rfl)

/-- Binomial moment `f_i(A, B, C) = E[choose D(A, B, C) i]` for three players. -/
def threePlayerBinomMoment (A B C i : ℕ) : ℝ :=
  binomMoment threePlayerKernel threeBoundary (A, B, C) i

/-- Definitional unfolding of `threePlayerBinomMoment`. -/
theorem threePlayerBinomMoment_def (A B C i : ℕ) :
    threePlayerBinomMoment A B C i = binomMoment threePlayerKernel threeBoundary (A, B, C) i :=
  (rfl)

/-- Raw `i`-th moment `E[D(A, B, C)^i]` for three players. -/
def threePlayerRawMoment (A B C i : ℕ) : ℝ :=
  moment (fun ω ↦ (threePlayerDuration ω : ℝ)) i
    (markovChainLaw (Measure.dirac (A, B, C)) threePlayerKernel)

/-- Definitional unfolding of `threePlayerRawMoment`. -/
theorem threePlayerRawMoment_def (A B C i : ℕ) :
    threePlayerRawMoment A B C i =
      moment (fun ω ↦ (threePlayerDuration ω : ℝ)) i
        (markovChainLaw (Measure.dirac (A, B, C)) threePlayerKernel) := (rfl)

/-- Central `i`-th moment `m_i(D(A, B, C))` for three players. -/
def threePlayerCentralMoment (A B C i : ℕ) : ℝ :=
  centralMoment (fun ω ↦ (threePlayerDuration ω : ℝ)) i
    (markovChainLaw (Measure.dirac (A, B, C)) threePlayerKernel)

/-- Definitional unfolding of `threePlayerCentralMoment`. -/
theorem threePlayerCentralMoment_def (A B C i : ℕ) :
    threePlayerCentralMoment A B C i =
      centralMoment (fun ω ↦ (threePlayerDuration ω : ℝ)) i
        (markovChainLaw (Measure.dirac (A, B, C)) threePlayerKernel) := (rfl)

/-- Almost-sure finiteness of the three-player gambler's ruin stopping time from every starting
state `(A, B, C)`. -/
theorem threePlayer_ae_ruinTime_ne_top (A B C : ℕ) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac (A, B, C)) threePlayerKernel,
      ruinTime threeBoundary ω ≠ ⊤ := by
  have h := (finite_slice_moments_api (threeSliceKernel (A + B + C)) threePlayerKernel
    (threeSliceKernel_map_val (A + B + C)) measurableSet_threeBoundary
    (threeSlice_reach_boundary (A + B + C))).1
    (mkThreeSlice (A + B + C) A B (Nat.le_add_right _ _))
  simpa only [threeVal, mkThreeSlice, Nat.add_sub_cancel_left] using h

/-- Uniform exponential-moment and `Lp`-moment regularity on each fixed-total-capital slice
`a + b + c = M` for the three-player chain. -/
theorem threePlayer_slice_regularity (M : ℕ) :
    (∃ t : ℝ, 0 < t ∧ ∀ a b c : ℕ, a + b + c = M →
      Integrable (fun ω ↦ Real.exp (t * (threePlayerDuration ω : ℝ)))
        (markovChainLaw (Measure.dirac (a, b, c)) threePlayerKernel)) ∧
      (∀ a b c p : ℕ, a + b + c = M →
        MemLp (fun ω ↦ (threePlayerDuration ω : ℝ)) p
          (markovChainLaw (Measure.dirac (a, b, c)) threePlayerKernel)) ∧
      (∀ a b c i : ℕ, a + b + c = M →
        iteratedDeriv i (threePlayerPgf a b c) 1 =
          (i.factorial : ℝ) * threePlayerBinomMoment a b c i) := by
  have hapi := finite_slice_moments_api (threeSliceKernel M) threePlayerKernel
    (threeSliceKernel_map_val M) measurableSet_threeBoundary (threeSlice_reach_boundary M)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t, ht, hexp⟩ := hapi.2.1
    refine ⟨t, ht, fun a b c habc ↦ ?_⟩
    simpa only [threePlayerDuration_def, threeVal, mkThreeSlice, ← habc,
      Nat.add_sub_cancel_left] using hexp (mkThreeSlice M a b (by omega))
  · intro a b c p habc
    simpa only [threePlayerDuration_def, threeVal, mkThreeSlice, ← habc,
      Nat.add_sub_cancel_left] using hapi.2.2.1 (mkThreeSlice M a b (by omega)) p
  · intro a b c i habc
    have hfun : threePlayerPgf a b c = pgf (ruinDuration threeBoundary)
        (markovChainLaw (Measure.dirac (a, b, c)) threePlayerKernel) := by ext y; rfl
    rw [hfun, threePlayerBinomMoment_def]
    have hd := hapi.2.2.2.1 (mkThreeSlice M a b (by omega)) i
    simpa only [threeVal, mkThreeSlice, Fin.val_mk, ← habc, Nat.add_sub_cancel_left] using hd

/-- All polynomial powers `D^p` are integrable for the three-player ruin duration at every
`(A, B, C)`. -/
theorem threePlayer_memLp (A B C p : ℕ) :
    MemLp (fun ω ↦ (threePlayerDuration ω : ℝ)) p
      (markovChainLaw (Measure.dirac (A, B, C)) threePlayerKernel) :=
  (threePlayer_slice_regularity (A + B + C)).2.1 A B C p rfl

/-- Boundary value of the three-player PGF when any player starts with `0` dollars:
`F(A, B, C)(y) = 1`. -/
@[simp, grind =]
theorem threePlayerPgf_of_boundary {A B C : ℕ} (h : A = 0 ∨ B = 0 ∨ C = 0) (y : ℝ) :
    threePlayerPgf A B C y = 1 := by
  have hdur : threePlayerDuration = ruinDuration threeBoundary := funext threePlayerDuration_def
  rw [threePlayerPgf_def, hdur]
  exact pgf_ruinDuration_eq_one_of_mem threePlayerKernel measurableSet_threeBoundary h y

/-- **Three-player PGF functional equation**: on each slice `a + b + c = M`, for small `|y| < exp t`
and `0 < a, 0 < b, 0 < c`, `F(a, b, c)(y) = (y / 6) * ∑_{6 nbrs} F(nbr)(y)`. -/
theorem threePlayerPgf_step_on_slice (M : ℕ) :
    ∃ t : ℝ, 0 < t ∧ ∀ a b c : ℕ, a + b + c = M → 0 < a → 0 < b → 0 < c →
      ∀ y : ℝ, |y| < Real.exp t →
      threePlayerPgf a b c y =
        (y / 6) * (threePlayerPgf (a + 1) (b - 1) c y + threePlayerPgf (a - 1) (b + 1) c y +
          threePlayerPgf (a + 1) b (c - 1) y + threePlayerPgf (a - 1) b (c + 1) y +
          threePlayerPgf a (b + 1) (c - 1) y + threePlayerPgf a (b - 1) (c + 1) y) := by
  obtain ⟨t, ht_pos, hstep⟩ := finite_slice_pgf_step (threeSliceKernel M) threePlayerKernel
    (threeSliceKernel_map_val M) measurableSet_threeBoundary (threeSlice_reach_boundary M)
  refine ⟨t, ht_pos, fun a b c habc ha hb hc y hy ↦ ?_⟩
  have hnb : threeVal M (mkThreeSlice M a b (by omega)) ∉ threeBoundary := by
    dsimp only [threeVal, mkThreeSlice]
    rw [mem_threeBoundary_iff, show M - (a + b) = c by omega]
    simp [ha.ne', hb.ne', hc.ne']
  have hx := hstep (mkThreeSlice M a b (by omega)) hnb y hy
  simp only [threeVal, mkThreeSlice, ← habc, Nat.add_sub_cancel_left] at hx
  have hint := integral_threePlayerKernel_of_pos (fun z ↦
    pgf (ruinDuration threeBoundary) (markovChainLaw (Measure.dirac z) threePlayerKernel) y)
    ha hb hc
  rw [threePlayerPgf_def, threePlayerPgf_def, threePlayerPgf_def, threePlayerPgf_def,
    threePlayerPgf_def, threePlayerPgf_def, threePlayerPgf_def]
  have hdur : threePlayerDuration = ruinDuration threeBoundary := funext threePlayerDuration_def
  rw [hdur, hx, hint]; ring

/-- **Taylor expansion around `y = 1`** for the three-player PGF: `F(A, B, C)` has a convergent
power series around `1` with coefficients equal to `threePlayerBinomMoment A B C i`. -/
theorem threePlayerPgf_hasSum_at_one (A B C : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ, |y - 1| < r →
      HasSum (fun i : ℕ ↦ threePlayerBinomMoment A B C i * (y - 1) ^ i)
        (threePlayerPgf A B C y) := by
  have h := finite_slice_pgf_hasSum_at_one (threeSliceKernel (A + B + C)) threePlayerKernel
    (threeSliceKernel_map_val (A + B + C)) measurableSet_threeBoundary
    (threeSlice_reach_boundary (A + B + C))
    (mkThreeSlice (A + B + C) A B (Nat.le_add_right _ _))
  have hdur : threePlayerDuration = ruinDuration threeBoundary := funext threePlayerDuration_def
  simpa only [threeVal, mkThreeSlice, Nat.add_sub_cancel_left, threePlayerPgf_def, hdur,
    threePlayerBinomMoment_def] using h

/-- Zeroth three-player binomial moment is `1`. -/
@[simp, grind =]
theorem threePlayerBinomMoment_zero (A B C : ℕ) : threePlayerBinomMoment A B C 0 = 1 :=
  binomMoment_zero threePlayerKernel threeBoundary (A, B, C)

/-- Positive three-player binomial moments vanish when any player has `0` dollars. -/
theorem threePlayerBinomMoment_of_boundary {A B C i : ℕ} (h : A = 0 ∨ B = 0 ∨ C = 0)
    (hi : 0 < i) : threePlayerBinomMoment A B C i = 0 :=
  binomMoment_eq_zero_of_mem threePlayerKernel measurableSet_threeBoundary
    (mem_threeBoundary_iff.mpr h) hi

/-- **Three-player binomial-moment recurrence**: for `0 < A, 0 < B, 0 < C`, and `0 < i`,
`f_i(A, B, C) - (1/6) ∑_6 f_i = (1/6) ∑_6 f_{i-1}`. -/
theorem threePlayerBinomMoment_step {A B C i : ℕ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hi : 0 < i) :
    threePlayerBinomMoment A B C i -
        (1 / 6 : ℝ) * (threePlayerBinomMoment (A + 1) (B - 1) C i +
          threePlayerBinomMoment (A - 1) (B + 1) C i +
          threePlayerBinomMoment (A + 1) B (C - 1) i +
          threePlayerBinomMoment (A - 1) B (C + 1) i +
          threePlayerBinomMoment A (B + 1) (C - 1) i +
          threePlayerBinomMoment A (B - 1) (C + 1) i) =
      (1 / 6 : ℝ) * (threePlayerBinomMoment (A + 1) (B - 1) C (i - 1) +
        threePlayerBinomMoment (A - 1) (B + 1) C (i - 1) +
        threePlayerBinomMoment (A + 1) B (C - 1) (i - 1) +
        threePlayerBinomMoment (A - 1) B (C + 1) (i - 1) +
        threePlayerBinomMoment A (B + 1) (C - 1) (i - 1) +
        threePlayerBinomMoment A (B - 1) (C + 1) (i - 1)) := by
  have h := finite_slice_binomMoment_step (threeSliceKernel (A + B + C)) threePlayerKernel
    (threeSliceKernel_map_val (A + B + C)) measurableSet_threeBoundary
    (threeSlice_reach_boundary (A + B + C))
    (x := mkThreeSlice (A + B + C) A B (Nat.le_add_right _ _))
    (by simp [threeVal, mkThreeSlice, mem_threeBoundary_iff, ha.ne', hb.ne', hc.ne']) hi
  simp only [threeVal, mkThreeSlice, Nat.add_sub_cancel_left] at h
  rw [threePlayerBinomMoment_def, h,
    integral_threePlayerKernel_of_pos _ ha hb hc, integral_threePlayerKernel_of_pos _ ha hb hc]
  simp only [threePlayerBinomMoment_def]; ring

/-- **Maximum-principle uniqueness for three-player binomial moments**: any function
`g : ℕ → ℕ → ℕ → ℝ` vanishing on `a = 0 ∨ b = 0 ∨ c = 0` and satisfying the same discrete
six-neighbor Poisson difference equation on `0 < a, 0 < b, 0 < c` equals
`threePlayerBinomMoment a b c i`. -/
theorem threePlayerBinomMoment_unique {i : ℕ} (hi : 0 < i) {g : ℕ → ℕ → ℕ → ℝ}
    (hbdry : ∀ a b c : ℕ, a = 0 ∨ b = 0 ∨ c = 0 → g a b c = 0)
    (hstep : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      g a b c - (1 / 6 : ℝ) * (g (a + 1) (b - 1) c + g (a - 1) (b + 1) c +
          g (a + 1) b (c - 1) + g (a - 1) b (c + 1) +
          g a (b + 1) (c - 1) + g a (b - 1) (c + 1)) =
        (1 / 6 : ℝ) * (threePlayerBinomMoment (a + 1) (b - 1) c (i - 1) +
          threePlayerBinomMoment (a - 1) (b + 1) c (i - 1) +
          threePlayerBinomMoment (a + 1) b (c - 1) (i - 1) +
          threePlayerBinomMoment (a - 1) b (c + 1) (i - 1) +
          threePlayerBinomMoment a (b + 1) (c - 1) (i - 1) +
          threePlayerBinomMoment a (b - 1) (c + 1) (i - 1)))
    (A B C : ℕ) : g A B C = threePlayerBinomMoment A B C i := by
  let M : ℕ := A + B + C
  have h := eq_of_finite_slice_poisson_eq (threeSliceKernel M) threePlayerKernel
    (threeSliceKernel_map_val M) (threeSlice_reach_boundary M)
    (g₁ := fun p ↦ g p.1 p.2.1 p.2.2) (g₂ := fun p ↦ threePlayerBinomMoment p.1 p.2.1 p.2.2 i)
    (fun p hp ↦ by rw [hbdry p.1 p.2.1 p.2.2 hp, threePlayerBinomMoment_of_boundary hp hi])
    (fun w hw ↦ by
      simp only [mem_threeBoundary_iff, not_or] at hw
      have ha : 0 < (threeVal M w).1 := Nat.pos_of_ne_zero hw.1
      have hb : 0 < (threeVal M w).2.1 := Nat.pos_of_ne_zero hw.2.1
      have hc : 0 < (threeVal M w).2.2 := Nat.pos_of_ne_zero hw.2.2
      rw [integral_threePlayerKernel_of_pos _ ha hb hc,
        integral_threePlayerKernel_of_pos _ ha hb hc]
      dsimp only; rw [hstep (threeVal M w).1 (threeVal M w).2.1 (threeVal M w).2.2 ha hb hc]
      linarith [threePlayerBinomMoment_step ha hb hc hi])
    (mkThreeSlice M A B (Nat.le_add_right _ _))
  simpa only [M, threeVal, mkThreeSlice, Nat.add_sub_cancel_left] using h

/-- **Three-player discrete Poisson comparison bound**: if `e : ℕ → ℕ → ℕ → ℝ` vanishes on the
boundary and has discrete six-neighbor Poisson defect bounded by `K` on the fixed-sum slice
`a + b + c = M`, then `|e A B C| ≤ K * threePlayerBinomMoment A B C 1` for every `(A, B, C)` with
`A + B + C = M`. -/
theorem threePlayer_poisson_comparison {M : ℕ} {e : ℕ → ℕ → ℕ → ℝ} {K : ℝ}
    (hbdry : ∀ a b c : ℕ, a = 0 ∨ b = 0 ∨ c = 0 → e a b c = 0)
    (hstep : ∀ a b c : ℕ, a + b + c = M → 0 < a → 0 < b → 0 < c →
      |e a b c - (1 / 6 : ℝ) * (e (a + 1) (b - 1) c + e (a - 1) (b + 1) c +
          e (a + 1) b (c - 1) + e (a - 1) b (c + 1) +
          e a (b + 1) (c - 1) + e a (b - 1) (c + 1))| ≤ K)
    {A B C : ℕ} (hABC : A + B + C = M) :
    |e A B C| ≤ K * threePlayerBinomMoment A B C 1 := by
  have h := abs_le_of_finite_slice_poisson_le (threeSliceKernel M) threePlayerKernel
    (threeSliceKernel_map_val M) measurableSet_threeBoundary (threeSlice_reach_boundary M)
    (e := fun p ↦ e p.1 p.2.1 p.2.2) (C := K)
    (fun p hp ↦ hbdry p.1 p.2.1 p.2.2 hp)
    (fun w hw ↦ by
      simp only [mem_threeBoundary_iff, not_or] at hw
      have ha : 0 < (threeVal M w).1 := Nat.pos_of_ne_zero hw.1
      have hb : 0 < (threeVal M w).2.1 := Nat.pos_of_ne_zero hw.2.1
      have hc : 0 < (threeVal M w).2.2 := Nat.pos_of_ne_zero hw.2.2
      rw [integral_threePlayerKernel_of_pos (fun p ↦ e p.1 p.2.1 p.2.2) ha hb hc]
      have hsum : (threeVal M w).1 + (threeVal M w).2.1 + (threeVal M w).2.2 = M := by
        dsimp only [threeVal]; have := w.2; omega
      exact hstep (threeVal M w).1 (threeVal M w).2.1 (threeVal M w).2.2 hsum ha hb hc)
    (mkThreeSlice M A B (by omega))
  simpa only [threeVal, mkThreeSlice, ← hABC, Nat.add_sub_cancel_left,
    threePlayerBinomMoment_def] using h

/-- **Stirling formula for three-player raw moments**:
`E[D(A, B, C)^i] = ∑_{j=0}^i j! S(i, j) f_j(A, B, C)`. -/
theorem threePlayerRawMoment_eq_stirling (A B C i : ℕ) :
    threePlayerRawMoment A B C i =
      ∑ j ∈ Finset.range (i + 1),
        (Nat.stirlingSecond i j : ℝ) * (j.factorial : ℝ) * threePlayerBinomMoment A B C j := by
  have hdur : threePlayerDuration = ruinDuration threeBoundary := funext threePlayerDuration_def
  rw [threePlayerRawMoment_def]; simp only [hdur, threePlayerBinomMoment_def]
  exact rawMoment_eq_sum_stirling_binomMoment threePlayerKernel threeBoundary (A, B, C)
    (fun n ↦ by
      simpa only [hdur] using (integrable_pow_of_memLp_max (threePlayer_memLp A B C (max n 1))).2
        n le_rfl) i

/-- **Binomial conversion for three-player central moments**:
`m_i(D(A, B, C)) = ∑_{j=0}^i (-E[D])^{i-j} C(i, j) E[D^j]`. -/
theorem threePlayerCentralMoment_eq_sum_rawMoment (A B C i : ℕ) :
    threePlayerCentralMoment A B C i =
      ∑ j ∈ Finset.range (i + 1),
        (i.choose j : ℝ) * (-threePlayerRawMoment A B C 1) ^ (i - j) *
          threePlayerRawMoment A B C j := by
  rw [threePlayerCentralMoment_def]
  exact centralMoment_eq_sum_moment_of_memLp (threePlayer_memLp A B C (max i 1))

end ThreePlayerChain

end Papers.arxiv_2309_08762

end
