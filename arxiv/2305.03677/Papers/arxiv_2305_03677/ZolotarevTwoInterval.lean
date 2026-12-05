module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll, Yuji Nakatsukasa, Lloyd
   N. Trefethen, "AAA Rational Approximation on a Continuum", arXiv:2305.03677,
   https://arxiv.org/abs/2305.03677, DOI: https://doi.org/10.1137/23m1570508. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03677.Transplantation

/-!
# Zolotarev Two-Interval `[a, b] ∪ [c, d]` Adaptive Continuum AAA

This module formalizes the Zolotarev two-interval adaptive continuum AAA algorithm from Section 5
(lines 890–895) of Driscoll, Nakatsukasa, and Trefethen (`arXiv:2305.03677`):

1. **Four-node initialization and two-interval geometry**: `twoIntervalInitLeft`,
   `twoIntervalInitRight`, `twoIntervalNodes`, strict subdivision and sample-grid injectivity on
   separated intervals `[a, b]` and `[c, d]` (`b < c`), flattening equivalences
   `zolotarevNodeEquiv` / `zolotarevSampleEquiv`, and pole-free initial weights
   `twoIntervalInitWeights` (`barycentricDenPoly_twoIntervalInitWeights`).
2. **Two-interval bad-pole filter & gap-pole separation**: `HasBadPoleOnTwoIntervals` permitting
   poles in the gap `(b, c)`, real-analyticity and continuity on `[a, b] ∪ [c, d]`, nonzero sample
   denominators, and the explicit gap-pole separation witness
   `zolotarev_gap_pole_separation_witness` on `[-2, -1] ∪ [1, 2]`.
3. **Adaptive greedy loop (`ZolotarevReachable`)**: Loewner minimal singular-vector weights
   `zolotarevWeights`, combined greedy error maximizer `zolotarevGreedyIndex`, 14-point initial
   mean/std early-exit branch `ZolotarevEarlyExit` (`zolotarevEarlyExit_const_approximant`),
   `ZolotarevShouldStop`, `ZolotarevReachable.invariant`, `ZolotarevReachable.step_or_stop`, and
   the concrete `[-2, -1] ∪ [1, 2]` non-vacuity witness `zolotarevReachable_init_witness`.

## Source correspondence

`p.tex`:
* Section 5 (lines 890–895): `twoIntervalNodes`, `HasBadPoleOnTwoIntervals`,
  `zolotarev_gap_pole_separation_witness`, `ZolotarevReachable`, `ZolotarevReachable.invariant`,
  `ZolotarevReachable.step_or_stop`, `zolotarevReachable_init_witness`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Polynomial Set
open scoped ComplexConjugate Matrix Topology

namespace Papers.arxiv_2305_03677

open PaperLib.NumericalAnalysis

/-! ### 1. Initialization, Flattening, and Bad-Pole Filtering on `[a, b] ∪ [c, d]` -/

section ZolotarevTwoInterval

/-- Initial 2-node strict subdivision `![a, b]` on the left Zolotarev interval `[a, b]`. -/
def twoIntervalInitLeft (a b : ℝ) : Fin 2 → ℝ := ![a, b]

/-- Definitional expansion of `Papers.arxiv_2305_03677.twoIntervalInitLeft`. -/
theorem twoIntervalInitLeft_def (a b : ℝ) : twoIntervalInitLeft a b = ![a, b] := by rfl

/-- Initial 2-node strict subdivision `![c, d]` on the right Zolotarev interval `[c, d]`. -/
def twoIntervalInitRight (c d : ℝ) : Fin 2 → ℝ := ![c, d]

/-- Definitional expansion of `Papers.arxiv_2305_03677.twoIntervalInitRight`. -/
theorem twoIntervalInitRight_def (c d : ℝ) : twoIntervalInitRight c d = ![c, d] := by rfl

/-- When `a < b`, `twoIntervalInitLeft a b` strictly subdivides `[a, b]`. -/
theorem isStrictIntervalSubdivision_twoIntervalInitLeft {a b : ℝ} (hab : a < b) :
    Order.IsStrictIntervalSubdivision (twoIntervalInitLeft a b) a b := by
  have heq : twoIntervalInitLeft a b = fun i : Fin 2 ↦ if i = 0 then a else b := by
    ext i; fin_cases i <;> rfl
  rw [heq, Order.isStrictIntervalSubdivision_two_iff]
  exact hab

/-- When `c < d`, `twoIntervalInitRight c d` strictly subdivides `[c, d]`. -/
theorem isStrictIntervalSubdivision_twoIntervalInitRight {c d : ℝ} (hcd : c < d) :
    Order.IsStrictIntervalSubdivision (twoIntervalInitRight c d) c d := by
  have heq : twoIntervalInitRight c d = fun i : Fin 2 ↦ if i = 0 then c else d := by
    ext i; fin_cases i <;> rfl
  rw [heq, Order.isStrictIntervalSubdivision_two_iff]
  exact hcd

/-- Combined support-node map `Sum.elim s₁ s₂` on `Fin (N₁ + 1) ⊕ Fin (N₂ + 1)`. -/
def twoIntervalNodes {N₁ N₂ : ℕ} (s₁ : Fin (N₁ + 1) → ℝ) (s₂ : Fin (N₂ + 1) → ℝ) :
    Fin (N₁ + 1) ⊕ Fin (N₂ + 1) → ℝ :=
  Sum.elim s₁ s₂

/-- Definitional expansion of `Papers.arxiv_2305_03677.twoIntervalNodes`. -/
theorem twoIntervalNodes_def {N₁ N₂ : ℕ} (s₁ : Fin (N₁ + 1) → ℝ) (s₂ : Fin (N₂ + 1) → ℝ) :
    twoIntervalNodes s₁ s₂ = Sum.elim s₁ s₂ := by rfl

/-- Left-interval support node evaluation for `twoIntervalNodes`. -/
@[simp, grind =]
theorem twoIntervalNodes_inl {N₁ N₂ : ℕ} (s₁ : Fin (N₁ + 1) → ℝ) (s₂ : Fin (N₂ + 1) → ℝ)
    (i : Fin (N₁ + 1)) : twoIntervalNodes s₁ s₂ (Sum.inl i) = s₁ i := by rfl

/-- Right-interval support node evaluation for `twoIntervalNodes`. -/
@[simp, grind =]
theorem twoIntervalNodes_inr {N₁ N₂ : ℕ} (s₁ : Fin (N₁ + 1) → ℝ) (s₂ : Fin (N₂ + 1) → ℝ)
    (j : Fin (N₂ + 1)) : twoIntervalNodes s₁ s₂ (Sum.inr j) = s₂ j := by rfl

/-- On separated intervals `[a, b]` and `[c, d]` with `b < c`, `twoIntervalNodes s₁ s₂` is
injective. -/
theorem twoIntervalNodes_injective {N₁ N₂ : ℕ} {a b c d : ℝ} (hbc : b < c)
    {s₁ : Fin (N₁ + 1) → ℝ} {s₂ : Fin (N₂ + 1) → ℝ}
    (hs₁ : Order.IsStrictIntervalSubdivision s₁ a b)
    (hs₂ : Order.IsStrictIntervalSubdivision s₂ c d) :
    Function.Injective (twoIntervalNodes s₁ s₂) := by
  rintro (i₁ | j₁) (i₂ | j₂) hij
  · exact congrArg Sum.inl (hs₁.strictMono.injective hij)
  · exfalso
    have hi : s₁ i₁ ≤ b := (hs₁.isIntervalSubdivision.mem_Icc i₁).2
    have hj : c ≤ s₂ j₂ := (hs₂.isIntervalSubdivision.mem_Icc j₂).1
    rw [twoIntervalNodes_inl, twoIntervalNodes_inr] at hij
    linarith
  · exfalso
    have hj : c ≤ s₂ j₁ := (hs₂.isIntervalSubdivision.mem_Icc j₁).1
    have hi : s₁ i₂ ≤ b := (hs₁.isIntervalSubdivision.mem_Icc i₂).2
    rw [twoIntervalNodes_inr, twoIntervalNodes_inl] at hij
    linarith
  · exact congrArg Sum.inr (hs₂.strictMono.injective hij)

/-- Every support node of `twoIntervalNodes s₁ s₂` lies in `[a, b] ∪ [c, d]`. -/
theorem twoIntervalNodes_mem {N₁ N₂ : ℕ} {a b c d : ℝ}
    {s₁ : Fin (N₁ + 1) → ℝ} {s₂ : Fin (N₂ + 1) → ℝ}
    (hs₁ : Order.IsStrictIntervalSubdivision s₁ a b)
    (hs₂ : Order.IsStrictIntervalSubdivision s₂ c d)
    (j : Fin (N₁ + 1) ⊕ Fin (N₂ + 1)) :
    twoIntervalNodes s₁ s₂ j ∈ Set.Icc a b ∪ Set.Icc c d := by
  cases j with
  | inl i => exact Or.inl (hs₁.isIntervalSubdivision.mem_Icc i)
  | inr k => exact Or.inr (hs₂.isIntervalSubdivision.mem_Icc k)

/-- On separated intervals (`b < c`), `twoIntervalSample s₁ s₂` is injective. -/
theorem twoIntervalSample_injective {N₁ N₂ k : ℕ} {a b c d : ℝ} (hbc : b < c)
    {s₁ : Fin (N₁ + 1) → ℝ} {s₂ : Fin (N₂ + 1) → ℝ}
    (hs₁ : Order.IsStrictIntervalSubdivision s₁ a b)
    (hs₂ : Order.IsStrictIntervalSubdivision s₂ c d) :
    Function.Injective (twoIntervalSample (k := k) s₁ s₂) := by
  rintro (p₁ | p₁) (p₂ | p₂) hEq
  · exact congrArg Sum.inl (intervalSampleGrid_injective hs₁ k hEq)
  · exfalso
    have h1 := (intervalSampleGrid_mem_Ioo hs₁ k p₁).2
    have h2 := (intervalSampleGrid_mem_Ioo hs₂ k p₂).1
    rw [twoIntervalSample_inl, twoIntervalSample_inr] at hEq
    linarith
  · exfalso
    have h1 := (intervalSampleGrid_mem_Ioo hs₂ k p₁).1
    have h2 := (intervalSampleGrid_mem_Ioo hs₁ k p₂).2
    rw [twoIntervalSample_inr, twoIntervalSample_inl] at hEq
    linarith
  · exact congrArg Sum.inr (intervalSampleGrid_injective hs₂ k hEq)

/-- Canonical flattening equivalence `Fin (N₁ + 1) ⊕ Fin (N₂ + 1) ≃ Fin (N₁ + N₂ + 2)`. -/
def zolotarevNodeEquiv (N₁ N₂ : ℕ) : Fin (N₁ + 1) ⊕ Fin (N₂ + 1) ≃ Fin (N₁ + N₂ + 2) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Definitional expansion of `Papers.arxiv_2305_03677.zolotarevNodeEquiv`. -/
theorem zolotarevNodeEquiv_def (N₁ N₂ : ℕ) :
    zolotarevNodeEquiv N₁ N₂ = finSumFinEquiv.trans (finCongr (by omega)) := by rfl

/-- Canonical flattening equivalence `(Fin N₁ × Fin p) ⊕ (Fin N₂ × Fin p) ≃ Fin (N₁*p + N₂*p)`.
-/
def zolotarevSampleEquiv (N₁ N₂ p : ℕ) :
    (Fin N₁ × Fin p) ⊕ (Fin N₂ × Fin p) ≃ Fin (N₁ * p + N₂ * p) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

/-- Definitional expansion of `Papers.arxiv_2305_03677.zolotarevSampleEquiv`. -/
theorem zolotarevSampleEquiv_def (N₁ N₂ p : ℕ) :
    zolotarevSampleEquiv N₁ N₂ p =
      (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv := by rfl

/-- Canonical polynomial barycentric weights on the four initial Zolotarev nodes `a, b, c, d`,
yielding the constant denominator polynomial `1`. -/
noncomputable def twoIntervalInitWeights (a b c d : ℝ) : Fin 2 ⊕ Fin 2 → ℝ :=
  fun j ↦ barycentricPolyWeights Finset.univ
    (twoIntervalNodes (twoIntervalInitLeft a b) (twoIntervalInitRight c d)) j

/-- Definitional expansion of `Papers.arxiv_2305_03677.twoIntervalInitWeights`. -/
theorem twoIntervalInitWeights_def (a b c d : ℝ) :
    twoIntervalInitWeights a b c d = fun j ↦ barycentricPolyWeights Finset.univ
      (twoIntervalNodes (twoIntervalInitLeft a b) (twoIntervalInitRight c d)) j := by rfl

/-- When `a < b < c < d`, all four weights of `twoIntervalInitWeights a b c d` are nonzero. -/
theorem twoIntervalInitWeights_ne_zero {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (j : Fin 2 ⊕ Fin 2) : twoIntervalInitWeights a b c d j ≠ 0 := by
  have hinj := twoIntervalNodes_injective hbc
    (isStrictIntervalSubdivision_twoIntervalInitLeft hab)
    (isStrictIntervalSubdivision_twoIntervalInitRight hcd)
  exact barycentricPolyWeights_ne_zero hinj.injOn (Finset.mem_univ j)

/-- When `a < b < c < d`, `activeSupport (twoIntervalInitWeights a b c d) = Finset.univ`. -/
theorem activeSupport_twoIntervalInitWeights {a b c d : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) : activeSupport (twoIntervalInitWeights a b c d) = Finset.univ := by
  ext j
  simp [twoIntervalInitWeights_ne_zero hab hbc hcd j]

/-- When `a < b < c < d`, `barycentricDenPoly` for the 4-node Zolotarev initialization is `1`. -/
theorem barycentricDenPoly_twoIntervalInitWeights {a b c d : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) :
    barycentricDenPoly (activeSupport (twoIntervalInitWeights a b c d))
      (twoIntervalNodes (twoIntervalInitLeft a b) (twoIntervalInitRight c d))
      (twoIntervalInitWeights a b c d) = 1 := by
  have hinj := twoIntervalNodes_injective hbc
    (isStrictIntervalSubdivision_twoIntervalInitLeft hab)
    (isStrictIntervalSubdivision_twoIntervalInitRight hcd)
  rw [activeSupport_twoIntervalInitWeights hab hbc hcd, twoIntervalInitWeights_def]
  exact barycentricDenPoly_polyWeights_eq_one Finset.univ_nonempty hinj.injOn

/-- Active-weight bad-pole predicate on the two Zolotarev intervals `[a, b] ∪ [c, d]`: poles in
the gap `(b, c)` are permitted. -/
def HasBadPoleOnTwoIntervals (a b c d : ℝ) {N₁ N₂ : ℕ} (s₁ : Fin (N₁ + 1) → ℝ)
    (s₂ : Fin (N₂ + 1) → ℝ) (w : Fin (N₁ + 1) ⊕ Fin (N₂ + 1) → ℝ) : Prop :=
  ∃ x ∈ Set.Icc a b ∪ Set.Icc c d,
    (barycentricDenPoly (activeSupport w) (twoIntervalNodes s₁ s₂) w).eval x = 0

/-- Definitional expansion of `Papers.arxiv_2305_03677.HasBadPoleOnTwoIntervals`. -/
theorem hasBadPoleOnTwoIntervals_def (a b c d : ℝ) {N₁ N₂ : ℕ} (s₁ : Fin (N₁ + 1) → ℝ)
    (s₂ : Fin (N₂ + 1) → ℝ) (w : Fin (N₁ + 1) ⊕ Fin (N₂ + 1) → ℝ) :
    HasBadPoleOnTwoIntervals a b c d s₁ s₂ w =
      (∃ x ∈ Set.Icc a b ∪ Set.Icc c d,
        (barycentricDenPoly (activeSupport w) (twoIntervalNodes s₁ s₂) w).eval x = 0) := by
  rfl

/-- Characterization of `Papers.arxiv_2305_03677.HasBadPoleOnTwoIntervals`. -/
@[simp, grind =]
theorem hasBadPoleOnTwoIntervals_iff {a b c d : ℝ} {N₁ N₂ : ℕ} {s₁ : Fin (N₁ + 1) → ℝ}
    {s₂ : Fin (N₂ + 1) → ℝ} {w : Fin (N₁ + 1) ⊕ Fin (N₂ + 1) → ℝ} :
    HasBadPoleOnTwoIntervals a b c d s₁ s₂ w ↔
      ∃ x ∈ Set.Icc a b ∪ Set.Icc c d,
        (barycentricDenPoly (activeSupport w) (twoIntervalNodes s₁ s₂) w).eval x = 0 := by
  rfl

/-- On a nonempty two-interval domain (`a ≤ b ∨ c ≤ d`), zero weights always trigger
`HasBadPoleOnTwoIntervals`. -/
theorem hasBadPoleOnTwoIntervals_zero_weights {a b c d : ℝ} (hdom : a ≤ b ∨ c ≤ d)
    {N₁ N₂ : ℕ} (s₁ : Fin (N₁ + 1) → ℝ) (s₂ : Fin (N₂ + 1) → ℝ) :
    HasBadPoleOnTwoIntervals a b c d s₁ s₂ 0 := by
  rcases hdom with hab | hcd
  · refine ⟨a, Or.inl ⟨le_rfl, hab⟩, ?_⟩; simp
  · refine ⟨c, Or.inr ⟨le_rfl, hcd⟩, ?_⟩; simp

/-- Absence of bad poles on a nonempty two-interval domain forces nonzero weights and nonempty
active support. -/
theorem w_ne_zero_of_not_hasBadPoleOnTwoIntervals {a b c d : ℝ} (hdom : a ≤ b ∨ c ≤ d)
    {N₁ N₂ : ℕ} {s₁ : Fin (N₁ + 1) → ℝ} {s₂ : Fin (N₂ + 1) → ℝ}
    {w : Fin (N₁ + 1) ⊕ Fin (N₂ + 1) → ℝ}
    (hgood : ¬ HasBadPoleOnTwoIntervals a b c d s₁ s₂ w) :
    w ≠ 0 ∧ (activeSupport w).Nonempty :=
  have hw : w ≠ 0 := fun h0 ↦ hgood (h0 ▸ hasBadPoleOnTwoIntervals_zero_weights hdom s₁ s₂)
  ⟨hw, activeSupport_nonempty_of_ne_zero hw⟩

/-- When `a < b < c < d`, the 4-node Zolotarev initialization has no bad poles. -/
theorem not_hasBadPoleOnTwoIntervals_init {a b c d : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) :
    ¬ HasBadPoleOnTwoIntervals a b c d
      (twoIntervalInitLeft a b) (twoIntervalInitRight c d) (twoIntervalInitWeights a b c d) := by
  rintro ⟨x, -, hx⟩
  rw [barycentricDenPoly_twoIntervalInitWeights hab hbc hcd, Polynomial.eval_one] at hx
  exact one_ne_zero hx

/-- Pole-freeness on `[a, b] ∪ [c, d]` implies `barycentricPolyQuot` is real-analytic on both
intervals. -/
theorem analyticAt_eval_of_not_hasBadPoleOnTwoIntervals {a b c d : ℝ} {N₁ N₂ : ℕ}
    {s₁ : Fin (N₁ + 1) → ℝ} {s₂ : Fin (N₂ + 1) → ℝ} {w : Fin (N₁ + 1) ⊕ Fin (N₂ + 1) → ℝ}
    (f : ℝ → ℝ) (hgood : ¬ HasBadPoleOnTwoIntervals a b c d s₁ s₂ w)
    {x : ℝ} (hx : x ∈ Set.Icc a b ∪ Set.Icc c d) :
    AnalyticAt ℝ (barycentricPolyQuot (activeSupport w) (twoIntervalNodes s₁ s₂) w
      (f ∘ twoIntervalNodes s₁ s₂)) x :=
  analyticAt_barycentricPolyQuot _ fun h0 ↦ hgood ⟨x, hx, h0⟩

/-- Injectivity on `activeSupport w` and pole-freeness imply `barycentricReval` is real-analytic
on `[a, b] ∪ [c, d]`. -/
theorem analyticAt_reval_of_not_hasBadPoleOnTwoIntervals {a b c d : ℝ} {N₁ N₂ : ℕ}
    {s₁ : Fin (N₁ + 1) → ℝ} {s₂ : Fin (N₂ + 1) → ℝ} {w : Fin (N₁ + 1) ⊕ Fin (N₂ + 1) → ℝ}
    (f : ℝ → ℝ) (hinj : Set.InjOn (twoIntervalNodes s₁ s₂) (activeSupport w))
    (hgood : ¬ HasBadPoleOnTwoIntervals a b c d s₁ s₂ w)
    {x : ℝ} (hx : x ∈ Set.Icc a b ∪ Set.Icc c d) :
    AnalyticAt ℝ (barycentricReval (activeSupport w) (twoIntervalNodes s₁ s₂) w
      (f ∘ twoIntervalNodes s₁ s₂)) x := by
  rw [show barycentricReval (activeSupport w) (twoIntervalNodes s₁ s₂) w
      (f ∘ twoIntervalNodes s₁ s₂) =
    barycentricPolyQuot (activeSupport w) (twoIntervalNodes s₁ s₂) w
      (f ∘ twoIntervalNodes s₁ s₂) from
    funext (barycentricReval_activeSupport_eq_barycentricPolyQuot hinj _)]
  exact analyticAt_eval_of_not_hasBadPoleOnTwoIntervals f hgood hx

/-- Injectivity on `activeSupport w` and pole-freeness imply `barycentricReval` is continuous on
`[a, b] ∪ [c, d]`. -/
theorem continuousOn_reval_of_not_hasBadPoleOnTwoIntervals {a b c d : ℝ} {N₁ N₂ : ℕ}
    {s₁ : Fin (N₁ + 1) → ℝ} {s₂ : Fin (N₂ + 1) → ℝ} {w : Fin (N₁ + 1) ⊕ Fin (N₂ + 1) → ℝ}
    (f : ℝ → ℝ) (hinj : Set.InjOn (twoIntervalNodes s₁ s₂) (activeSupport w))
    (hgood : ¬ HasBadPoleOnTwoIntervals a b c d s₁ s₂ w) :
    ContinuousOn (barycentricReval (activeSupport w) (twoIntervalNodes s₁ s₂) w
      (f ∘ twoIntervalNodes s₁ s₂)) (Set.Icc a b ∪ Set.Icc c d) := fun _ hx ↦
  (analyticAt_reval_of_not_hasBadPoleOnTwoIntervals f hinj hgood hx).continuousAt.continuousWithinAt

/-- Under `b < c` and pole-freeness on `[a, b] ∪ [c, d]`, both the active denominator polynomial
and `Finset.univ` partial-fraction denominator are nonzero on `twoIntervalSample`. -/
theorem denom_ne_zero_on_twoIntervalSample_of_not_hasBadPoleOnTwoIntervals {a b c d : ℝ}
    (hbc : b < c) {N₁ N₂ : ℕ} {s₁ : Fin (N₁ + 1) → ℝ} {s₂ : Fin (N₂ + 1) → ℝ}
    (hs₁ : Order.IsStrictIntervalSubdivision s₁ a b)
    (hs₂ : Order.IsStrictIntervalSubdivision s₂ c d)
    {w : Fin (N₁ + 1) ⊕ Fin (N₂ + 1) → ℝ}
    (hgood : ¬ HasBadPoleOnTwoIntervals a b c d s₁ s₂ w)
    (p : ℕ) (idx : (Fin N₁ × Fin p) ⊕ (Fin N₂ × Fin p)) :
    (barycentricDenPoly (activeSupport w) (twoIntervalNodes s₁ s₂) w).eval
        (twoIntervalSample s₁ s₂ idx) ≠ 0 ∧
      barycentricDen Finset.univ (twoIntervalNodes s₁ s₂) w (twoIntervalSample s₁ s₂ idx) ≠ 0 := by
  have hmem := twoIntervalSample_mem_and_disjoint hbc hs₁ hs₂ idx
  have hdom : twoIntervalSample s₁ s₂ idx ∈ Set.Icc a b ∪ Set.Icc c d :=
    hmem.1.imp (fun hx ↦ Set.Ioo_subset_Icc_self hx) (fun hx ↦ Set.Ioo_subset_Icc_self hx)
  have hpoly : (barycentricDenPoly (activeSupport w) (twoIntervalNodes s₁ s₂) w).eval
      (twoIntervalSample s₁ s₂ idx) ≠ 0 := fun h0 ↦ hgood ⟨_, hdom, h0⟩
  have hnot : twoIntervalSample s₁ s₂ idx ∉ twoIntervalNodes s₁ s₂ '' ↑(activeSupport w) := by
    rintro ⟨j, -, hj⟩
    cases j with
    | inl i => exact hmem.2.1 (Or.inl ⟨i, hj⟩)
    | inr k => exact hmem.2.1 (Or.inr ⟨k, hj⟩)
  have hden : barycentricDen (activeSupport w) (twoIntervalNodes s₁ s₂) w
      (twoIntervalSample s₁ s₂ idx) ≠ 0 :=
    (mt (barycentricDenPoly_eval_eq_zero_iff w hnot).mpr) hpoly
  rw [barycentricDen_activeSupport] at hden
  exact ⟨hpoly, hden⟩

/-- **Gap-pole separation witness** on `[-2, -1] ∪ [1, 2]`: with nodes `[-2, -1]` and `[1, 2]` and
weights `Sum.elim ![-1, 1] ![1, -1]`, the denominator polynomial is `-6 * X`, which vanishes at the
gap midpoint `0 ∈ (-1, 1)` while satisfying `¬ HasBadPoleOnTwoIntervals (-2) (-1) 1 2 s₁ s₂ w`. -/
theorem zolotarev_gap_pole_separation_witness :
    let s₁ : Fin 2 → ℝ := ![-2, -1]
    let s₂ : Fin 2 → ℝ := ![1, 2]
    let w : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![-1, 1] ![1, -1]
    activeSupport w = Finset.univ ∧
      barycentricDenPoly Finset.univ (twoIntervalNodes s₁ s₂) w = -6 * Polynomial.X ∧
      (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧
      (barycentricDenPoly (activeSupport w) (twoIntervalNodes s₁ s₂) w).eval 0 = 0 ∧
      ¬ HasBadPoleOnTwoIntervals (-2) (-1) 1 2 s₁ s₂ w := by
  intro s₁ s₂ w
  have hsupp : activeSupport w = Finset.univ := by
    ext j; rcases j with i | i <;> fin_cases i <;> simp [w]
  have he0 : (Finset.univ : Finset (Fin 2 ⊕ Fin 2)).erase (Sum.inl 0) =
      {Sum.inl 1, Sum.inr 0, Sum.inr 1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2 ⊕ Fin 2)).erase (Sum.inl 1) =
      {Sum.inl 0, Sum.inr 0, Sum.inr 1} := by decide
  have he2 : (Finset.univ : Finset (Fin 2 ⊕ Fin 2)).erase (Sum.inr 0) =
      {Sum.inl 0, Sum.inl 1, Sum.inr 1} := by decide
  have he3 : (Finset.univ : Finset (Fin 2 ⊕ Fin 2)).erase (Sum.inr 1) =
      {Sum.inl 0, Sum.inl 1, Sum.inr 0} := by decide
  have hden : barycentricDenPoly Finset.univ (twoIntervalNodes s₁ s₂) w = -6 * Polynomial.X := by
    rw [barycentricDenPoly_def, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two,
      he0, he1, he2, he3]
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, Fin.reduceEq, or_self, not_false_eq_true, Finset.prod_insert,
      Finset.prod_singleton, twoIntervalNodes_inl, twoIntervalNodes_inr, w, Sum.elim_inl,
      Sum.elim_inr, s₁, s₂, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_one,
      map_ofNat]
    ring
  have h0 : (barycentricDenPoly (activeSupport w) (twoIntervalNodes s₁ s₂) w).eval 0 = 0 := by
    rw [hsupp, hden]; simp
  have hgood : ¬ HasBadPoleOnTwoIntervals (-2) (-1) 1 2 s₁ s₂ w := by
    rintro ⟨x, hx, hev⟩
    rw [hsupp, hden, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_ofNat,
      Polynomial.eval_X] at hev
    have hx0 : x = 0 := by linarith
    rcases hx with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> linarith
  exact ⟨hsupp, hden, ⟨by norm_num, by norm_num⟩, h0, hgood⟩

/-! ### 2. Loewner Weights, Greedy Error, Early Exit, and `ZolotarevReachable` -/

/-- Flattened adaptive two-interval sample grid for Loewner singular-vector extraction. -/
noncomputable def zolotarevSampleFlat {N₁ N₂ : ℕ} (s₁ : Fin (N₁ + 1) → ℝ)
    (s₂ : Fin (N₂ + 1) → ℝ) :
    Fin (N₁ * aaaxSamplePerInterval (N₁ + N₂ + 2) +
      N₂ * aaaxSamplePerInterval (N₁ + N₂ + 2)) → ℝ :=
  twoIntervalSample s₁ s₂ ∘
    (zolotarevSampleEquiv N₁ N₂ (aaaxSamplePerInterval (N₁ + N₂ + 2))).symm

/-- Definitional expansion of `Papers.arxiv_2305_03677.zolotarevSampleFlat`. -/
theorem zolotarevSampleFlat_def {N₁ N₂ : ℕ} (s₁ : Fin (N₁ + 1) → ℝ) (s₂ : Fin (N₂ + 1) → ℝ) :
    zolotarevSampleFlat s₁ s₂ =
      twoIntervalSample s₁ s₂ ∘
        (zolotarevSampleEquiv N₁ N₂ (aaaxSamplePerInterval (N₁ + N₂ + 2))).symm := by rfl

/-- Flattened two-interval support nodes `Fin (N₁ + N₂ + 2) → ℝ`. -/
noncomputable def zolotarevNodesFlat {N₁ N₂ : ℕ} (s₁ : Fin (N₁ + 1) → ℝ)
    (s₂ : Fin (N₂ + 1) → ℝ) : Fin (N₁ + N₂ + 2) → ℝ :=
  twoIntervalNodes s₁ s₂ ∘ (zolotarevNodeEquiv N₁ N₂).symm

/-- Definitional expansion of `Papers.arxiv_2305_03677.zolotarevNodesFlat`. -/
theorem zolotarevNodesFlat_def {N₁ N₂ : ℕ} (s₁ : Fin (N₁ + 1) → ℝ) (s₂ : Fin (N₂ + 1) → ℝ) :
    zolotarevNodesFlat s₁ s₂ = twoIntervalNodes s₁ s₂ ∘ (zolotarevNodeEquiv N₁ N₂).symm := by rfl

/-- Unit-norm Loewner minimal singular-vector weights on `Fin (N₁ + 1) ⊕ Fin (N₂ + 1)`. -/
noncomputable def zolotarevWeights {N₁ N₂ : ℕ} (f : ℝ → ℝ) (s₁ : Fin (N₁ + 1) → ℝ)
    (s₂ : Fin (N₂ + 1) → ℝ) : Fin (N₁ + 1) ⊕ Fin (N₂ + 1) → ℝ :=
  fun j ↦ (barycentricLoewnerMinimizer (zolotarevSampleFlat s₁ s₂)
    (f ∘ zolotarevSampleFlat s₁ s₂) (zolotarevNodesFlat s₁ s₂)
    (f ∘ zolotarevNodesFlat s₁ s₂)).ofLp (zolotarevNodeEquiv N₁ N₂ j)

/-- Definitional expansion of `Papers.arxiv_2305_03677.zolotarevWeights`. -/
theorem zolotarevWeights_def {N₁ N₂ : ℕ} (f : ℝ → ℝ) (s₁ : Fin (N₁ + 1) → ℝ)
    (s₂ : Fin (N₂ + 1) → ℝ) :
    zolotarevWeights f s₁ s₂ = fun j ↦
      (barycentricLoewnerMinimizer (zolotarevSampleFlat s₁ s₂)
        (f ∘ zolotarevSampleFlat s₁ s₂) (zolotarevNodesFlat s₁ s₂)
        (f ∘ zolotarevNodesFlat s₁ s₂)).ofLp (zolotarevNodeEquiv N₁ N₂ j) := by rfl

/-- `zolotarevWeights f s₁ s₂` has unit Euclidean `2`-norm. -/
@[simp, grind =]
theorem norm_toLp_zolotarevWeights {N₁ N₂ : ℕ} (f : ℝ → ℝ) (s₁ : Fin (N₁ + 1) → ℝ)
    (s₂ : Fin (N₂ + 1) → ℝ) : ‖WithLp.toLp 2 (zolotarevWeights f s₁ s₂)‖ = 1 := by
  have hv := norm_barycentricLoewnerMinimizer (zolotarevSampleFlat s₁ s₂)
    (f ∘ zolotarevSampleFlat s₁ s₂) (zolotarevNodesFlat s₁ s₂) (f ∘ zolotarevNodesFlat s₁ s₂)
  rw [EuclideanSpace.norm_eq] at hv ⊢
  rw [← hv]
  congr 1
  exact Fintype.sum_equiv (zolotarevNodeEquiv N₁ N₂) _ _ fun j ↦ by simp [zolotarevWeights_def]

/-- Greedy index maximizing `|f(x) - r(x)|` across both intervals `[a, b]` and `[c, d]`. -/
noncomputable def zolotarevGreedyIndex {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (f : ℝ → ℝ)
    (s₁ : Fin (N₁ + 1) → ℝ) (s₂ : Fin (N₂ + 1) → ℝ)
    (w : Fin (N₁ + 1) ⊕ Fin (N₂ + 1) → ℝ) (p : ℕ) (hp : 0 < p) :
    (Fin N₁ × Fin p) ⊕ (Fin N₂ × Fin p) :=
  @Classical.choose _ _
    (@exists_eq_gridMaxError ((Fin N₁ × Fin p) ⊕ (Fin N₂ × Fin p)) _
      ⟨Sum.inl (⟨0, hN₁⟩, ⟨0, hp⟩)⟩ f
      (barycentricReval (activeSupport w) (twoIntervalNodes s₁ s₂) w (f ∘ twoIntervalNodes s₁ s₂))
      (twoIntervalSample s₁ s₂))

/-- Definitional expansion of `Papers.arxiv_2305_03677.zolotarevGreedyIndex`. -/
theorem zolotarevGreedyIndex_def {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (f : ℝ → ℝ)
    (s₁ : Fin (N₁ + 1) → ℝ) (s₂ : Fin (N₂ + 1) → ℝ)
    (w : Fin (N₁ + 1) ⊕ Fin (N₂ + 1) → ℝ) (p : ℕ) (hp : 0 < p) :
    zolotarevGreedyIndex hN₁ f s₁ s₂ w p hp = @Classical.choose _ _
      (@exists_eq_gridMaxError ((Fin N₁ × Fin p) ⊕ (Fin N₂ × Fin p)) _
        ⟨Sum.inl (⟨0, hN₁⟩, ⟨0, hp⟩)⟩ f
        (barycentricReval (activeSupport w) (twoIntervalNodes s₁ s₂) w
          (f ∘ twoIntervalNodes s₁ s₂))
        (twoIntervalSample s₁ s₂)) := by rfl

/-- `zolotarevGreedyIndex` attains the maximum sample error across both intervals. -/
theorem zolotarevGreedyIndex_maximizes {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (f : ℝ → ℝ)
    (s₁ : Fin (N₁ + 1) → ℝ) (s₂ : Fin (N₂ + 1) → ℝ)
    (w : Fin (N₁ + 1) ⊕ Fin (N₂ + 1) → ℝ) (p : ℕ) (hp : 0 < p)
    (idx' : (Fin N₁ × Fin p) ⊕ (Fin N₂ × Fin p)) :
    |f (twoIntervalSample s₁ s₂ idx') -
        barycentricReval (activeSupport w) (twoIntervalNodes s₁ s₂) w
          (f ∘ twoIntervalNodes s₁ s₂) (twoIntervalSample s₁ s₂ idx')| ≤
      |f (twoIntervalSample s₁ s₂ (zolotarevGreedyIndex hN₁ f s₁ s₂ w p hp)) -
        barycentricReval (activeSupport w) (twoIntervalNodes s₁ s₂) w
          (f ∘ twoIntervalNodes s₁ s₂)
          (twoIntervalSample s₁ s₂ (zolotarevGreedyIndex hN₁ f s₁ s₂ w p hp))| := by
  have hspec := @Classical.choose_spec _ _
    (@exists_eq_gridMaxError ((Fin N₁ × Fin p) ⊕ (Fin N₂ × Fin p)) _
      ⟨Sum.inl (⟨0, hN₁⟩, ⟨0, hp⟩)⟩ f
      (barycentricReval (activeSupport w) (twoIntervalNodes s₁ s₂) w
        (f ∘ twoIntervalNodes s₁ s₂))
      (twoIntervalSample s₁ s₂))
  rw [← zolotarevGreedyIndex_def hN₁ f s₁ s₂ w p hp] at hspec
  rw [hspec]
  exact @abs_sub_le_gridMaxError ((Fin N₁ × Fin p) ⊕ (Fin N₂ × Fin p)) _
    ⟨Sum.inl (⟨0, hN₁⟩, ⟨0, hp⟩)⟩ _ _ _ idx'

/-- `∞`-norm sample error at step `(N₁, N₂)` across `[a, b] ∪ [c, d]`. -/
noncomputable def zolotarevStepError {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (f : ℝ → ℝ)
    (s₁ : Fin (N₁ + 1) → ℝ) (s₂ : Fin (N₂ + 1) → ℝ) : ℝ :=
  @gridMaxError _ _ ⟨Sum.inl (⟨0, hN₁⟩, ⟨0, aaaxSamplePerInterval_pos (N₁ + N₂ + 2)⟩)⟩ f
    (barycentricReval (activeSupport (zolotarevWeights f s₁ s₂)) (twoIntervalNodes s₁ s₂)
      (zolotarevWeights f s₁ s₂) (f ∘ twoIntervalNodes s₁ s₂))
    (twoIntervalSample s₁ s₂)

/-- Definitional expansion of `Papers.arxiv_2305_03677.zolotarevStepError`. -/
theorem zolotarevStepError_def {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (f : ℝ → ℝ)
    (s₁ : Fin (N₁ + 1) → ℝ) (s₂ : Fin (N₂ + 1) → ℝ) :
    zolotarevStepError hN₁ f s₁ s₂ =
      @gridMaxError _ _ ⟨Sum.inl (⟨0, hN₁⟩, ⟨0, aaaxSamplePerInterval_pos (N₁ + N₂ + 2)⟩)⟩ f
        (barycentricReval (activeSupport (zolotarevWeights f s₁ s₂)) (twoIntervalNodes s₁ s₂)
          (zolotarevWeights f s₁ s₂) (f ∘ twoIntervalNodes s₁ s₂))
        (twoIntervalSample s₁ s₂) := by rfl

/-- `zolotarevStepError` is always nonnegative. -/
theorem zolotarevStepError_nonneg {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (f : ℝ → ℝ)
    (s₁ : Fin (N₁ + 1) → ℝ) (s₂ : Fin (N₂ + 1) → ℝ) :
    0 ≤ zolotarevStepError hN₁ f s₁ s₂ :=
  @gridMaxError_nonneg _ _ ⟨Sum.inl (⟨0, hN₁⟩, ⟨0, aaaxSamplePerInterval_pos (N₁ + N₂ + 2)⟩)⟩
    _ _ _

/-- Combined support and sample values `[f(S); f(X)]` on `[a, b] ∪ [c, d]`. -/
noncomputable def zolotarevGridVals {N₁ N₂ : ℕ} (f : ℝ → ℝ)
    (s₁ : Fin (N₁ + 1) → ℝ) (s₂ : Fin (N₂ + 1) → ℝ) :
    (Fin (N₁ + 1) ⊕ Fin (N₂ + 1)) ⊕
      ((Fin N₁ × Fin (aaaxSamplePerInterval (N₁ + N₂ + 2))) ⊕
        (Fin N₂ × Fin (aaaxSamplePerInterval (N₁ + N₂ + 2)))) → ℝ :=
  Sum.elim (f ∘ twoIntervalNodes s₁ s₂) (f ∘ twoIntervalSample s₁ s₂)

/-- Definitional expansion of `Papers.arxiv_2305_03677.zolotarevGridVals`. -/
theorem zolotarevGridVals_def {N₁ N₂ : ℕ} (f : ℝ → ℝ) (s₁ : Fin (N₁ + 1) → ℝ)
    (s₂ : Fin (N₂ + 1) → ℝ) :
    zolotarevGridVals f s₁ s₂ =
      Sum.elim (f ∘ twoIntervalNodes s₁ s₂) (f ∘ twoIntervalSample s₁ s₂) := by rfl

/-- Running maximum magnitude `fmax` over all Zolotarev support and sample points. -/
noncomputable def zolotarevFmax {N₁ N₂ : ℕ} (f : ℝ → ℝ)
    (s₁ : Fin (N₁ + 1) → ℝ) (s₂ : Fin (N₂ + 1) → ℝ) : ℝ :=
  (Finset.univ.image fun r ↦ |zolotarevGridVals f s₁ s₂ r|).max' (Finset.univ_nonempty.image _)

/-- Definitional expansion of `Papers.arxiv_2305_03677.zolotarevFmax`. -/
theorem zolotarevFmax_def {N₁ N₂ : ℕ} (f : ℝ → ℝ) (s₁ : Fin (N₁ + 1) → ℝ)
    (s₂ : Fin (N₂ + 1) → ℝ) :
    zolotarevFmax f s₁ s₂ =
      (Finset.univ.image fun r ↦ |zolotarevGridVals f s₁ s₂ r|).max'
        (Finset.univ_nonempty.image _) := by rfl

/-- `zolotarevFmax` is always nonnegative. -/
theorem zolotarevFmax_nonneg {N₁ N₂ : ℕ} (f : ℝ → ℝ) (s₁ : Fin (N₁ + 1) → ℝ)
    (s₂ : Fin (N₂ + 1) → ℝ) : 0 ≤ zolotarevFmax f s₁ s₂ := by
  rw [zolotarevFmax_def]
  let r₀ : (Fin (N₁ + 1) ⊕ Fin (N₂ + 1)) ⊕
      ((Fin N₁ × Fin (aaaxSamplePerInterval (N₁ + N₂ + 2))) ⊕
        (Fin N₂ × Fin (aaaxSamplePerInterval (N₁ + N₂ + 2)))) := Sum.inl (Sum.inl 0)
  exact (abs_nonneg (zolotarevGridVals f s₁ s₂ r₀)).trans
    (Finset.le_max' (Finset.univ.image fun r ↦ |zolotarevGridVals f s₁ s₂ r|) _
      (Finset.mem_image.mpr ⟨r₀, Finset.mem_univ r₀, rfl⟩))

/-- Initial 14-point Zolotarev grid combining `[a, b, c, d]` with 5 interior sample points on each
interval `[a, b]` and `[c, d]`. -/
noncomputable def zolotarevInitGrid (a b c d : ℝ) :
    (Fin 2 ⊕ Fin 2) ⊕ ((Fin 1 × Fin 5) ⊕ (Fin 1 × Fin 5)) → ℝ :=
  Sum.elim (twoIntervalNodes (twoIntervalInitLeft a b) (twoIntervalInitRight c d))
    (twoIntervalSample (twoIntervalInitLeft a b) (twoIntervalInitRight c d))

/-- Definitional expansion of `Papers.arxiv_2305_03677.zolotarevInitGrid`. -/
theorem zolotarevInitGrid_def (a b c d : ℝ) :
    zolotarevInitGrid a b c d =
      Sum.elim (twoIntervalNodes (twoIntervalInitLeft a b) (twoIntervalInitRight c d))
        (twoIntervalSample (twoIntervalInitLeft a b) (twoIntervalInitRight c d)) := by rfl

/-- Support-node evaluation of `zolotarevInitGrid`. -/
@[simp, grind =]
theorem zolotarevInitGrid_inl (a b c d : ℝ) (j : Fin 2 ⊕ Fin 2) :
    zolotarevInitGrid a b c d (Sum.inl j) =
      twoIntervalNodes (twoIntervalInitLeft a b) (twoIntervalInitRight c d) j := by rfl

/-- Sample-node evaluation of `zolotarevInitGrid`. -/
@[simp, grind =]
theorem zolotarevInitGrid_inr (a b c d : ℝ) (idx : (Fin 1 × Fin 5) ⊕ (Fin 1 × Fin 5)) :
    zolotarevInitGrid a b c d (Sum.inr idx) =
      twoIntervalSample (twoIntervalInitLeft a b) (twoIntervalInitRight c d) idx := by rfl

/-- Every point of `zolotarevInitGrid a b c d` lies in `[a, b] ∪ [c, d]` when `a < b < c < d`. -/
theorem zolotarevInitGrid_mem {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (r : (Fin 2 ⊕ Fin 2) ⊕ ((Fin 1 × Fin 5) ⊕ (Fin 1 × Fin 5))) :
    zolotarevInitGrid a b c d r ∈ Set.Icc a b ∪ Set.Icc c d := by
  have hs₁ := isStrictIntervalSubdivision_twoIntervalInitLeft hab
  have hs₂ := isStrictIntervalSubdivision_twoIntervalInitRight hcd
  cases r with
  | inl j => exact twoIntervalNodes_mem hs₁ hs₂ j
  | inr idx =>
    cases idx with
    | inl p => exact Or.inl (Set.Ioo_subset_Icc_self (intervalSampleGrid_mem_Ioo hs₁ 5 p))
    | inr p => exact Or.inr (Set.Ioo_subset_Icc_self (intervalSampleGrid_mem_Ioo hs₂ 5 p))

/-- `zolotarevInitGrid a b c d` is injective (14 distinct nodes) when `a < b < c < d`. -/
theorem zolotarevInitGrid_injective {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Function.Injective (zolotarevInitGrid a b c d) := by
  have hs₁ := isStrictIntervalSubdivision_twoIntervalInitLeft hab
  have hs₂ := isStrictIntervalSubdivision_twoIntervalInitRight hcd
  rintro (j₁ | idx₁) (j₂ | idx₂) hEq
  · exact congrArg Sum.inl (twoIntervalNodes_injective hbc hs₁ hs₂ hEq)
  · exfalso
    have hdisj := (twoIntervalSample_mem_and_disjoint hbc hs₁ hs₂ idx₂).2.1
    rw [zolotarevInitGrid_inl, zolotarevInitGrid_inr] at hEq
    cases j₁ with
    | inl i => rw [twoIntervalNodes_inl] at hEq; exact hdisj (Or.inl ⟨i, hEq⟩)
    | inr k => rw [twoIntervalNodes_inr] at hEq; exact hdisj (Or.inr ⟨k, hEq⟩)
  · exfalso
    have hdisj := (twoIntervalSample_mem_and_disjoint hbc hs₁ hs₂ idx₁).2.1
    rw [zolotarevInitGrid_inl, zolotarevInitGrid_inr] at hEq
    cases j₂ with
    | inl i => rw [twoIntervalNodes_inl] at hEq; exact hdisj (Or.inl ⟨i, hEq.symm⟩)
    | inr k => rw [twoIntervalNodes_inr] at hEq; exact hdisj (Or.inr ⟨k, hEq.symm⟩)
  · exact congrArg Sum.inr (twoIntervalSample_injective hbc hs₁ hs₂ hEq)

/-- Mean of `f` over the 14-point initial Zolotarev grid. -/
noncomputable def zolotarevInitMean (a b c d : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ r : (Fin 2 ⊕ Fin 2) ⊕ ((Fin 1 × Fin 5) ⊕ (Fin 1 × Fin 5)),
    f (zolotarevInitGrid a b c d r)) / 14

/-- Definitional expansion of `Papers.arxiv_2305_03677.zolotarevInitMean`. -/
theorem zolotarevInitMean_def (a b c d : ℝ) (f : ℝ → ℝ) :
    zolotarevInitMean a b c d f =
      (∑ r : (Fin 2 ⊕ Fin 2) ⊕ ((Fin 1 × Fin 5) ⊕ (Fin 1 × Fin 5)),
        f (zolotarevInitGrid a b c d r)) / 14 := by rfl

/-- Sample standard deviation of `f` over the 14-point initial Zolotarev grid. -/
noncomputable def zolotarevInitStd (a b c d : ℝ) (f : ℝ → ℝ) : ℝ :=
  Real.sqrt ((∑ r : (Fin 2 ⊕ Fin 2) ⊕ ((Fin 1 × Fin 5) ⊕ (Fin 1 × Fin 5)),
    (f (zolotarevInitGrid a b c d r) - zolotarevInitMean a b c d f) ^ 2) / 13)

/-- Definitional expansion of `Papers.arxiv_2305_03677.zolotarevInitStd`. -/
theorem zolotarevInitStd_def (a b c d : ℝ) (f : ℝ → ℝ) :
    zolotarevInitStd a b c d f =
      Real.sqrt ((∑ r : (Fin 2 ⊕ Fin 2) ⊕ ((Fin 1 × Fin 5) ⊕ (Fin 1 × Fin 5)),
        (f (zolotarevInitGrid a b c d r) - zolotarevInitMean a b c d f) ^ 2) / 13) := by rfl

/-- `zolotarevInitStd` is always nonnegative. -/
theorem zolotarevInitStd_nonneg (a b c d : ℝ) (f : ℝ → ℝ) : 0 ≤ zolotarevInitStd a b c d f :=
  Real.sqrt_nonneg _

/-- `zolotarevInitStd a b c d f = 0` iff `f` takes the constant value `zolotarevInitMean` on
`zolotarevInitGrid a b c d`. -/
theorem zolotarevInitStd_eq_zero_iff (a b c d : ℝ) (f : ℝ → ℝ) :
    zolotarevInitStd a b c d f = 0 ↔
      ∀ r, f (zolotarevInitGrid a b c d r) = zolotarevInitMean a b c d f := by
  have hnn : 0 ≤ (∑ r : (Fin 2 ⊕ Fin 2) ⊕ ((Fin 1 × Fin 5) ⊕ (Fin 1 × Fin 5)),
      (f (zolotarevInitGrid a b c d r) - zolotarevInitMean a b c d f) ^ 2) / 13 :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)
  rw [zolotarevInitStd_def, Real.sqrt_eq_zero hnn, div_eq_zero_iff, or_iff_left (by norm_num),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

/-- Pre-loop constant early exit for Zolotarev two-interval AAA: `deg < 3` (since 4 initial nodes
require degree `≥ 3`) or negligible initial variation. -/
def ZolotarevEarlyExit (a b c d : ℝ) (deg : ℕ) (tol : ℝ) (f : ℝ → ℝ) : Prop :=
  deg < 3 ∨ zolotarevInitStd a b c d f = 0 ∨
    zolotarevInitStd a b c d f ≤ tol * |zolotarevInitMean a b c d f|

/-- Definitional expansion of `Papers.arxiv_2305_03677.ZolotarevEarlyExit`. -/
theorem zolotarevEarlyExit_def (a b c d : ℝ) (deg : ℕ) (tol : ℝ) (f : ℝ → ℝ) :
    ZolotarevEarlyExit a b c d deg tol f =
      (deg < 3 ∨ zolotarevInitStd a b c d f = 0 ∨
        zolotarevInitStd a b c d f ≤ tol * |zolotarevInitMean a b c d f|) := by rfl

/-- Characterization of `Papers.arxiv_2305_03677.ZolotarevEarlyExit`. -/
@[simp, grind =]
theorem zolotarevEarlyExit_iff {a b c d : ℝ} {deg : ℕ} {tol : ℝ} {f : ℝ → ℝ} :
    ZolotarevEarlyExit a b c d deg tol f ↔
      deg < 3 ∨ zolotarevInitStd a b c d f = 0 ∨
        zolotarevInitStd a b c d f ≤ tol * |zolotarevInitMean a b c d f| := by rfl

/-- Constant degree-`0` approximant on `ZolotarevEarlyExit` using `s₁ = ![a]`, `s₂ = ![c]`,
and `w = Sum.elim ![1] ![0]` (`activeSupport w = {Sum.inl 0}`). -/
theorem zolotarevEarlyExit_const_approximant {a b c d : ℝ} {deg : ℕ} {tol : ℝ} {f : ℝ → ℝ}
    (h : ZolotarevEarlyExit a b c d deg tol f) :
    let s₁ : Fin 1 → ℝ := ![a]
    let s₂ : Fin 1 → ℝ := ![c]
    let w : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![1] ![0]
    let r : ℝ → ℝ := barycentricPolyQuot (activeSupport w) (twoIntervalNodes s₁ s₂) w
      (fun _ ↦ zolotarevInitMean a b c d f)
    let rReval : ℝ → ℝ := barycentricReval (activeSupport w) (twoIntervalNodes s₁ s₂) w
      (fun _ ↦ zolotarevInitMean a b c d f)
    ¬ HasBadPoleOnTwoIntervals a b c d s₁ s₂ w ∧
      (barycentricNumPoly (activeSupport w) (twoIntervalNodes s₁ s₂) w
        (fun _ ↦ zolotarevInitMean a b c d f)).natDegree = 0 ∧
      (barycentricDenPoly (activeSupport w) (twoIntervalNodes s₁ s₂) w).natDegree = 0 ∧
      (∀ x : ℝ, r x = zolotarevInitMean a b c d f) ∧
      (∀ x : ℝ, rReval x = zolotarevInitMean a b c d f) ∧
      (∀ x ∈ Set.Icc a b ∪ Set.Icc c d, AnalyticAt ℝ r x) ∧
      (deg < 3 ∨ (∀ i, r (zolotarevInitGrid a b c d i) = f (zolotarevInitGrid a b c d i)) ∨
        (zolotarevInitStd a b c d f ≤ tol * |zolotarevInitMean a b c d f| ∧
          ∀ i, |f (zolotarevInitGrid a b c d i) - r (zolotarevInitGrid a b c d i)| ≤
            Real.sqrt 13 * zolotarevInitStd a b c d f)) := by
  intro s₁ s₂ w r rReval
  have hsup : activeSupport w = {Sum.inl 0} := by
    ext j; rcases j with i | i <;> fin_cases i <;> simp [w]
  have hden : ∀ x : ℝ,
      (barycentricDenPoly (activeSupport w) (twoIntervalNodes s₁ s₂) w).eval x = 1 := fun x ↦ by
    rw [hsup, barycentricDenPoly_singleton]; simp [w]
  have hbad : ¬ HasBadPoleOnTwoIntervals a b c d s₁ s₂ w := by
    rintro ⟨x, -, hx⟩; exact one_ne_zero (hden x ▸ hx)
  have hdegN : (barycentricNumPoly (activeSupport w) (twoIntervalNodes s₁ s₂) w
      (fun _ ↦ zolotarevInitMean a b c d f)).natDegree = 0 := by
    rw [hsup]
    exact Nat.eq_zero_of_le_zero ((barycentricNumPoly_natDegree_le _ _ _ _).trans (by simp))
  have hdegD : (barycentricDenPoly (activeSupport w) (twoIntervalNodes s₁ s₂) w).natDegree = 0 := by
    rw [hsup]
    exact Nat.eq_zero_of_le_zero ((barycentricDenPoly_natDegree_le _ _ _).trans (by simp))
  have hr : ∀ x : ℝ, r x = zolotarevInitMean a b c d f := fun x ↦
    barycentricPolyQuot_const _ (by rw [hden x]; exact one_ne_zero)
  have hinj : Set.InjOn (twoIntervalNodes s₁ s₂) (activeSupport w) := by
    intro j₁ hj₁ j₂ hj₂ _
    rw [hsup, Finset.mem_coe, Finset.mem_singleton] at hj₁ hj₂
    exact hj₁.trans hj₂.symm
  have hrReval : ∀ x : ℝ, rReval x = zolotarevInitMean a b c d f := fun x ↦ by
    change barycentricReval (activeSupport w) (twoIntervalNodes s₁ s₂) w
      (fun _ ↦ zolotarevInitMean a b c d f) x = zolotarevInitMean a b c d f
    rw [barycentricReval_activeSupport_eq_barycentricPolyQuot hinj]
    exact hr x
  have han : ∀ x ∈ Set.Icc a b ∪ Set.Icc c d, AnalyticAt ℝ r x := fun x _ ↦
    analyticAt_barycentricPolyQuot _ (by rw [hden x]; exact one_ne_zero)
  refine ⟨hbad, hdegN, hdegD, hr, hrReval, han, ?_⟩
  rcases h with hdeg | h0 | hrel
  · exact Or.inl hdeg
  · exact Or.inr (Or.inl fun i ↦ by rw [hr, (zolotarevInitStd_eq_zero_iff a b c d f).mp h0 i])
  · refine Or.inr (Or.inr ⟨hrel, fun i ↦ ?_⟩)
    rw [hr, zolotarevInitStd_def, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 13),
      mul_div_cancel₀ _ (by norm_num : (13 : ℝ) ≠ 0), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum
      (f := fun j ↦ (f (zolotarevInitGrid a b c d j) - zolotarevInitMean a b c d f) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- Stopping criterion for Zolotarev two-interval AAA, reusing `AaaxShouldStop` with
`m = N₁ + N₂ + 2`. -/
def ZolotarevShouldStop (deg : ℕ) (tol : ℝ) (m m0 : ℕ) (bad : Prop) (err err0 fmax : ℝ) :
    Prop :=
  AaaxShouldStop deg tol m m0 bad err err0 fmax

/-- Definitional expansion of `Papers.arxiv_2305_03677.ZolotarevShouldStop`. -/
theorem zolotarevShouldStop_def (deg : ℕ) (tol : ℝ) (m m0 : ℕ) (bad : Prop)
    (err err0 fmax : ℝ) :
    ZolotarevShouldStop deg tol m m0 bad err err0 fmax =
      AaaxShouldStop deg tol m m0 bad err err0 fmax := by rfl

/-- Characterization of `Papers.arxiv_2305_03677.ZolotarevShouldStop`. -/
@[simp, grind =]
theorem zolotarevShouldStop_iff {deg : ℕ} {tol : ℝ} {m m0 : ℕ} {bad : Prop}
    {err err0 fmax : ℝ} :
    ZolotarevShouldStop deg tol m m0 bad err err0 fmax ↔
      (¬ bad ∧ 0 < fmax ∧ err ≤ tol * fmax) ∨ m = deg + 1 ∨
        (m - m0 ≥ 10 ∧ 0 < fmax ∧ 100 * err0 < fmax) := by
  rw [zolotarevShouldStop_def, aaaxShouldStop_iff]

/-- Reachability for Zolotarev two-interval `[a, b] ∪ [c, d]` continuum AAA states
`(N₁, N₂, s₁, s₂, N0₁, N0₂, s0₁, s0₂, w0, err0)`. -/
inductive ZolotarevReachable (a b c d : ℝ) (f : ℝ → ℝ) (deg : ℕ) (tol : ℝ) :
    ∀ (N₁ N₂ : ℕ), (Fin (N₁ + 1) → ℝ) → (Fin (N₂ + 1) → ℝ) →
      ∀ (N0₁ N0₂ : ℕ), (Fin (N0₁ + 1) → ℝ) → (Fin (N0₂ + 1) → ℝ) →
      (Fin (N0₁ + 1) ⊕ Fin (N0₂ + 1) → ℝ) → ℝ → Prop
  | init (hloop : ¬ ZolotarevEarlyExit a b c d deg tol f) :
      ZolotarevReachable a b c d f deg tol 1 1
        (twoIntervalInitLeft a b) (twoIntervalInitRight c d)
        1 1 (twoIntervalInitLeft a b) (twoIntervalInitRight c d)
        (twoIntervalInitWeights a b c d) (zolotarevInitStd a b c d f)
  | step_save_left {N₁ N₂ : ℕ} {s₁ : Fin (N₁ + 1) → ℝ} {s₂ : Fin (N₂ + 1) → ℝ}
      {N0₁ N0₂ : ℕ} {s0₁ : Fin (N0₁ + 1) → ℝ} {s0₂ : Fin (N0₂ + 1) → ℝ}
      {w0 : Fin (N0₁ + 1) ⊕ Fin (N0₂ + 1) → ℝ} {err0 : ℝ}
      (hreach : ZolotarevReachable a b c d f deg tol N₁ N₂ s₁ s₂ N0₁ N0₂ s0₁ s0₂ w0 err0)
      (hN₁ : 0 < N₁)
      (hgood : ¬ HasBadPoleOnTwoIntervals a b c d s₁ s₂ (zolotarevWeights f s₁ s₂))
      (herr : zolotarevStepError hN₁ f s₁ s₂ < err0)
      (hcont : ¬ ZolotarevShouldStop deg tol (N₁ + N₂ + 2) (N₁ + N₂ + 2) False
        (zolotarevStepError hN₁ f s₁ s₂) (zolotarevStepError hN₁ f s₁ s₂)
        (zolotarevFmax f s₁ s₂))
      {ik₁ : Fin N₁ × Fin (aaaxSamplePerInterval (N₁ + N₂ + 2))}
      (hleft : zolotarevGreedyIndex hN₁ f s₁ s₂ (zolotarevWeights f s₁ s₂)
        (aaaxSamplePerInterval (N₁ + N₂ + 2)) (aaaxSamplePerInterval_pos (N₁ + N₂ + 2)) =
        Sum.inl ik₁) :
      ZolotarevReachable a b c d f deg tol (N₁ + 1) N₂
        (insertSupport s₁ ik₁.1
          (intervalSampleGrid s₁ (aaaxSamplePerInterval (N₁ + N₂ + 2)) ik₁))
        s₂ N₁ N₂ s₁ s₂ (zolotarevWeights f s₁ s₂) (zolotarevStepError hN₁ f s₁ s₂)
  | step_save_right {N₁ N₂ : ℕ} {s₁ : Fin (N₁ + 1) → ℝ} {s₂ : Fin (N₂ + 1) → ℝ}
      {N0₁ N0₂ : ℕ} {s0₁ : Fin (N0₁ + 1) → ℝ} {s0₂ : Fin (N0₂ + 1) → ℝ}
      {w0 : Fin (N0₁ + 1) ⊕ Fin (N0₂ + 1) → ℝ} {err0 : ℝ}
      (hreach : ZolotarevReachable a b c d f deg tol N₁ N₂ s₁ s₂ N0₁ N0₂ s0₁ s0₂ w0 err0)
      (hN₁ : 0 < N₁)
      (hgood : ¬ HasBadPoleOnTwoIntervals a b c d s₁ s₂ (zolotarevWeights f s₁ s₂))
      (herr : zolotarevStepError hN₁ f s₁ s₂ < err0)
      (hcont : ¬ ZolotarevShouldStop deg tol (N₁ + N₂ + 2) (N₁ + N₂ + 2) False
        (zolotarevStepError hN₁ f s₁ s₂) (zolotarevStepError hN₁ f s₁ s₂)
        (zolotarevFmax f s₁ s₂))
      {ik₂ : Fin N₂ × Fin (aaaxSamplePerInterval (N₁ + N₂ + 2))}
      (hright : zolotarevGreedyIndex hN₁ f s₁ s₂ (zolotarevWeights f s₁ s₂)
        (aaaxSamplePerInterval (N₁ + N₂ + 2)) (aaaxSamplePerInterval_pos (N₁ + N₂ + 2)) =
        Sum.inr ik₂) :
      ZolotarevReachable a b c d f deg tol N₁ (N₂ + 1)
        s₁ (insertSupport s₂ ik₂.1
          (intervalSampleGrid s₂ (aaaxSamplePerInterval (N₁ + N₂ + 2)) ik₂))
        N₁ N₂ s₁ s₂ (zolotarevWeights f s₁ s₂) (zolotarevStepError hN₁ f s₁ s₂)
  | step_keep_left {N₁ N₂ : ℕ} {s₁ : Fin (N₁ + 1) → ℝ} {s₂ : Fin (N₂ + 1) → ℝ}
      {N0₁ N0₂ : ℕ} {s0₁ : Fin (N0₁ + 1) → ℝ} {s0₂ : Fin (N0₂ + 1) → ℝ}
      {w0 : Fin (N0₁ + 1) ⊕ Fin (N0₂ + 1) → ℝ} {err0 : ℝ}
      (hreach : ZolotarevReachable a b c d f deg tol N₁ N₂ s₁ s₂ N0₁ N0₂ s0₁ s0₂ w0 err0)
      (hN₁ : 0 < N₁)
      (hskip : HasBadPoleOnTwoIntervals a b c d s₁ s₂ (zolotarevWeights f s₁ s₂) ∨
        err0 ≤ zolotarevStepError hN₁ f s₁ s₂)
      (hcont : ¬ ZolotarevShouldStop deg tol (N₁ + N₂ + 2) (N0₁ + N0₂ + 2)
        (HasBadPoleOnTwoIntervals a b c d s₁ s₂ (zolotarevWeights f s₁ s₂))
        (zolotarevStepError hN₁ f s₁ s₂) err0 (zolotarevFmax f s₁ s₂))
      {ik₁ : Fin N₁ × Fin (aaaxSamplePerInterval (N₁ + N₂ + 2))}
      (hleft : zolotarevGreedyIndex hN₁ f s₁ s₂ (zolotarevWeights f s₁ s₂)
        (aaaxSamplePerInterval (N₁ + N₂ + 2)) (aaaxSamplePerInterval_pos (N₁ + N₂ + 2)) =
        Sum.inl ik₁) :
      ZolotarevReachable a b c d f deg tol (N₁ + 1) N₂
        (insertSupport s₁ ik₁.1
          (intervalSampleGrid s₁ (aaaxSamplePerInterval (N₁ + N₂ + 2)) ik₁))
        s₂ N0₁ N0₂ s0₁ s0₂ w0 err0
  | step_keep_right {N₁ N₂ : ℕ} {s₁ : Fin (N₁ + 1) → ℝ} {s₂ : Fin (N₂ + 1) → ℝ}
      {N0₁ N0₂ : ℕ} {s0₁ : Fin (N0₁ + 1) → ℝ} {s0₂ : Fin (N0₂ + 1) → ℝ}
      {w0 : Fin (N0₁ + 1) ⊕ Fin (N0₂ + 1) → ℝ} {err0 : ℝ}
      (hreach : ZolotarevReachable a b c d f deg tol N₁ N₂ s₁ s₂ N0₁ N0₂ s0₁ s0₂ w0 err0)
      (hN₁ : 0 < N₁)
      (hskip : HasBadPoleOnTwoIntervals a b c d s₁ s₂ (zolotarevWeights f s₁ s₂) ∨
        err0 ≤ zolotarevStepError hN₁ f s₁ s₂)
      (hcont : ¬ ZolotarevShouldStop deg tol (N₁ + N₂ + 2) (N0₁ + N0₂ + 2)
        (HasBadPoleOnTwoIntervals a b c d s₁ s₂ (zolotarevWeights f s₁ s₂))
        (zolotarevStepError hN₁ f s₁ s₂) err0 (zolotarevFmax f s₁ s₂))
      {ik₂ : Fin N₂ × Fin (aaaxSamplePerInterval (N₁ + N₂ + 2))}
      (hright : zolotarevGreedyIndex hN₁ f s₁ s₂ (zolotarevWeights f s₁ s₂)
        (aaaxSamplePerInterval (N₁ + N₂ + 2)) (aaaxSamplePerInterval_pos (N₁ + N₂ + 2)) =
        Sum.inr ik₂) :
      ZolotarevReachable a b c d f deg tol N₁ (N₂ + 1)
        s₁ (insertSupport s₂ ik₂.1
          (intervalSampleGrid s₂ (aaaxSamplePerInterval (N₁ + N₂ + 2)) ik₂))
        N0₁ N0₂ s0₁ s0₂ w0 err0
  | finish_save {N₁ N₂ : ℕ} {s₁ : Fin (N₁ + 1) → ℝ} {s₂ : Fin (N₂ + 1) → ℝ}
      {N0₁ N0₂ : ℕ} {s0₁ : Fin (N0₁ + 1) → ℝ} {s0₂ : Fin (N0₂ + 1) → ℝ}
      {w0 : Fin (N0₁ + 1) ⊕ Fin (N0₂ + 1) → ℝ} {err0 : ℝ}
      (hreach : ZolotarevReachable a b c d f deg tol N₁ N₂ s₁ s₂ N0₁ N0₂ s0₁ s0₂ w0 err0)
      (hN₁ : 0 < N₁)
      (hgood : ¬ HasBadPoleOnTwoIntervals a b c d s₁ s₂ (zolotarevWeights f s₁ s₂))
      (herr : zolotarevStepError hN₁ f s₁ s₂ < err0) :
      ZolotarevReachable a b c d f deg tol N₁ N₂ s₁ s₂ N₁ N₂ s₁ s₂
        (zolotarevWeights f s₁ s₂) (zolotarevStepError hN₁ f s₁ s₂)

/-- Every `ZolotarevReachable` state has `0 < N₁`, `0 < N₂`, `0 < N0₁`, `0 < N0₂`. -/
theorem ZolotarevReachable.pos {a b c d : ℝ} {f : ℝ → ℝ} {deg : ℕ} {tol : ℝ}
    {N₁ N₂ : ℕ} {s₁ : Fin (N₁ + 1) → ℝ} {s₂ : Fin (N₂ + 1) → ℝ}
    {N0₁ N0₂ : ℕ} {s0₁ : Fin (N0₁ + 1) → ℝ} {s0₂ : Fin (N0₂ + 1) → ℝ}
    {w0 : Fin (N0₁ + 1) ⊕ Fin (N0₂ + 1) → ℝ} {err0 : ℝ}
    (h : ZolotarevReachable a b c d f deg tol N₁ N₂ s₁ s₂ N0₁ N0₂ s0₁ s0₂ w0 err0) :
    0 < N₁ ∧ 0 < N₂ ∧ 0 < N0₁ ∧ 0 < N0₂ := by
  induction h with
  | init => exact ⟨Nat.one_pos, Nat.one_pos, Nat.one_pos, Nat.one_pos⟩
  | step_save_left _ hN₁ _ _ _ _ ih =>
    exact ⟨Nat.succ_pos _, ih.2.1, hN₁, ih.2.1⟩
  | step_save_right _ hN₁ _ _ _ _ ih =>
    exact ⟨hN₁, Nat.succ_pos _, hN₁, ih.2.1⟩
  | step_keep_left _ hN₁ _ _ _ ih =>
    exact ⟨Nat.succ_pos _, ih.2.1, ih.2.2.1, ih.2.2.2⟩
  | step_keep_right _ _ _ _ _ ih =>
    exact ⟨ih.1, Nat.succ_pos _, ih.2.2.1, ih.2.2.2⟩
  | finish_save _ hN₁ _ _ ih =>
    exact ⟨hN₁, ih.2.1, hN₁, ih.2.1⟩

/-- **Zolotarev Two-Interval AAA Invariant Theorem**: every reachable state preserves strict
interval subdivisions on `[a, b]` and `[c, d]`, gap-disjoint interior sample nodes, degree budget
`N₁ + N₂ + 1 ≤ deg`, pole-freeness of `(s0₁, s0₂, w0)` on `[a, b] ∪ [c, d]`, real-analyticity and
continuity on `[a, b] ∪ [c, d]`, active-node interpolation, and nonzero sample denominators. -/
theorem ZolotarevReachable.invariant {a b c d : ℝ} {f : ℝ → ℝ} {deg : ℕ} {tol : ℝ}
    {N₁ N₂ : ℕ} {s₁ : Fin (N₁ + 1) → ℝ} {s₂ : Fin (N₂ + 1) → ℝ}
    {N0₁ N0₂ : ℕ} {s0₁ : Fin (N0₁ + 1) → ℝ} {s0₂ : Fin (N0₂ + 1) → ℝ}
    {w0 : Fin (N0₁ + 1) ⊕ Fin (N0₂ + 1) → ℝ} {err0 : ℝ}
    (h : ZolotarevReachable a b c d f deg tol N₁ N₂ s₁ s₂ N0₁ N0₂ s0₁ s0₂ w0 err0)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ¬ ZolotarevEarlyExit a b c d deg tol f ∧
      0 < N₁ ∧ 0 < N₂ ∧ N₁ + N₂ + 1 ≤ deg ∧
      Order.IsStrictIntervalSubdivision s₁ a b ∧
      Order.IsStrictIntervalSubdivision s₂ c d ∧
      (∀ (idx : (Fin N₁ × Fin (aaaxSamplePerInterval (N₁ + N₂ + 2))) ⊕
          (Fin N₂ × Fin (aaaxSamplePerInterval (N₁ + N₂ + 2))))
         (j : Fin (N₁ + 1) ⊕ Fin (N₂ + 1)),
        twoIntervalSample s₁ s₂ idx ∈ Set.Ioo a b ∪ Set.Ioo c d ∧
          twoIntervalSample s₁ s₂ idx ≠ twoIntervalNodes s₁ s₂ j ∧
          twoIntervalSample s₁ s₂ idx ∉ Set.Icc b c) ∧
      0 < N0₁ ∧ 0 < N0₂ ∧ N0₁ ≤ N₁ ∧ N0₂ ≤ N₂ ∧
      Order.IsStrictIntervalSubdivision s0₁ a b ∧
      Order.IsStrictIntervalSubdivision s0₂ c d ∧
      0 ≤ err0 ∧ err0 ≤ zolotarevInitStd a b c d f ∧
      ¬ HasBadPoleOnTwoIntervals a b c d s0₁ s0₂ w0 ∧
      w0 ≠ 0 ∧ (activeSupport w0).Nonempty ∧
      (∀ x ∈ Set.Icc a b ∪ Set.Icc c d,
        AnalyticAt ℝ (barycentricReval (activeSupport w0) (twoIntervalNodes s0₁ s0₂) w0
          (f ∘ twoIntervalNodes s0₁ s0₂)) x) ∧
      ContinuousOn (barycentricReval (activeSupport w0) (twoIntervalNodes s0₁ s0₂) w0
        (f ∘ twoIntervalNodes s0₁ s0₂)) (Set.Icc a b ∪ Set.Icc c d) ∧
      (∀ j : Fin (N0₁ + 1) ⊕ Fin (N0₂ + 1), w0 j ≠ 0 →
        barycentricReval (activeSupport w0) (twoIntervalNodes s0₁ s0₂) w0
          (f ∘ twoIntervalNodes s0₁ s0₂) (twoIntervalNodes s0₁ s0₂ j) =
          f (twoIntervalNodes s0₁ s0₂ j)) ∧
      (∀ (p : ℕ) (idx : (Fin N0₁ × Fin p) ⊕ (Fin N0₂ × Fin p)),
        barycentricDen Finset.univ (twoIntervalNodes s0₁ s0₂) w0
          (twoIntervalSample s0₁ s0₂ idx) ≠ 0) := by
  have hcore : ¬ ZolotarevEarlyExit a b c d deg tol f ∧
      0 < N₁ ∧ 0 < N₂ ∧ N₁ + N₂ + 1 ≤ deg ∧
      Order.IsStrictIntervalSubdivision s₁ a b ∧
      Order.IsStrictIntervalSubdivision s₂ c d ∧
      0 < N0₁ ∧ 0 < N0₂ ∧ N0₁ ≤ N₁ ∧ N0₂ ≤ N₂ ∧
      Order.IsStrictIntervalSubdivision s0₁ a b ∧
      Order.IsStrictIntervalSubdivision s0₂ c d ∧
      0 ≤ err0 ∧ err0 ≤ zolotarevInitStd a b c d f ∧
      ¬ HasBadPoleOnTwoIntervals a b c d s0₁ s0₂ w0 := by
    induction h with
    | init hloop =>
      have hdeg : 3 ≤ deg := not_lt.mp fun hlt ↦ hloop (Or.inl hlt)
      exact ⟨hloop, Nat.one_pos, Nat.one_pos, hdeg,
        isStrictIntervalSubdivision_twoIntervalInitLeft hab,
        isStrictIntervalSubdivision_twoIntervalInitRight hcd,
        Nat.one_pos, Nat.one_pos, le_rfl, le_rfl,
        isStrictIntervalSubdivision_twoIntervalInitLeft hab,
        isStrictIntervalSubdivision_twoIntervalInitRight hcd,
        zolotarevInitStd_nonneg a b c d f, le_rfl,
        not_hasBadPoleOnTwoIntervals_init hab hbc hcd⟩
    | @step_save_left M₁ M₂ sc₁ sc₂ _ _ _ _ _ _ _ hN₁ hgood herr hcont ik₁ _ ih =>
      rcases ih with ⟨hloop, _, hM₂, hdeg, hs₁, hs₂, _, _, _, _, _, _, _, herr0, _⟩
      have hne : M₁ + M₂ + 2 ≠ deg + 1 := fun heq ↦ hcont (Or.inr (Or.inl heq))
      let p := aaaxSamplePerInterval (M₁ + M₂ + 2)
      exact ⟨hloop, Nat.succ_pos M₁, hM₂, by omega,
        isStrictIntervalSubdivision_insertSupport hs₁ ik₁.1
          (intervalSampleGrid_mem_Ioo_cell hs₁ p ik₁.1 ik₁.2),
        hs₂, hN₁, hM₂, Nat.le_succ M₁, le_rfl, hs₁, hs₂,
        zolotarevStepError_nonneg hN₁ f sc₁ sc₂, herr.le.trans herr0, hgood⟩
    | @step_save_right M₁ M₂ sc₁ sc₂ _ _ _ _ _ _ _ hN₁ hgood herr hcont ik₂ _ ih =>
      rcases ih with ⟨hloop, _, hM₂, hdeg, hs₁, hs₂, _, _, _, _, _, _, _, herr0, _⟩
      have hne : M₁ + M₂ + 2 ≠ deg + 1 := fun heq ↦ hcont (Or.inr (Or.inl heq))
      let p := aaaxSamplePerInterval (M₁ + M₂ + 2)
      exact ⟨hloop, hN₁, Nat.succ_pos M₂, by omega, hs₁,
        isStrictIntervalSubdivision_insertSupport hs₂ ik₂.1
          (intervalSampleGrid_mem_Ioo_cell hs₂ p ik₂.1 ik₂.2),
        hN₁, hM₂, le_rfl, Nat.le_succ M₂, hs₁, hs₂,
        zolotarevStepError_nonneg hN₁ f sc₁ sc₂, herr.le.trans herr0, hgood⟩
    | @step_keep_left M₁ M₂ sc₁ sc₂ _ _ _ _ _ _ _ hN₁ _ hcont ik₁ _ ih =>
      rcases ih with ⟨hloop, _, hM₂, hdeg, hs₁, hs₂, hN0₁, hN0₂, hle₁, hle₂, hs0₁, hs0₂,
        herr0_nn, herr0, hgood0⟩
      have hne : M₁ + M₂ + 2 ≠ deg + 1 := fun heq ↦ hcont (Or.inr (Or.inl heq))
      let p := aaaxSamplePerInterval (M₁ + M₂ + 2)
      exact ⟨hloop, Nat.succ_pos M₁, hM₂, by omega,
        isStrictIntervalSubdivision_insertSupport hs₁ ik₁.1
          (intervalSampleGrid_mem_Ioo_cell hs₁ p ik₁.1 ik₁.2),
        hs₂, hN0₁, hN0₂, Nat.le_succ_of_le hle₁, hle₂, hs0₁, hs0₂, herr0_nn, herr0, hgood0⟩
    | @step_keep_right M₁ M₂ sc₁ sc₂ _ _ _ _ _ _ _ hN₁ _ hcont ik₂ _ ih =>
      rcases ih with ⟨hloop, _, hM₂, hdeg, hs₁, hs₂, hN0₁, hN0₂, hle₁, hle₂, hs0₁, hs0₂,
        herr0_nn, herr0, hgood0⟩
      have hne : M₁ + M₂ + 2 ≠ deg + 1 := fun heq ↦ hcont (Or.inr (Or.inl heq))
      let p := aaaxSamplePerInterval (M₁ + M₂ + 2)
      exact ⟨hloop, hN₁, Nat.succ_pos M₂, by omega, hs₁,
        isStrictIntervalSubdivision_insertSupport hs₂ ik₂.1
          (intervalSampleGrid_mem_Ioo_cell hs₂ p ik₂.1 ik₂.2),
        hN0₁, hN0₂, hle₁, Nat.le_succ_of_le hle₂, hs0₁, hs0₂, herr0_nn, herr0, hgood0⟩
    | finish_save _ hN₁ hgood herr ih =>
      rcases ih with ⟨hloop, _, hM₂, hdeg, hs₁, hs₂, _, _, _, _, _, _, _, herr0, _⟩
      exact ⟨hloop, hN₁, hM₂, hdeg, hs₁, hs₂, hN₁, hM₂, le_rfl, le_rfl, hs₁, hs₂,
        zolotarevStepError_nonneg hN₁ f _ _, herr.le.trans herr0, hgood⟩
  rcases hcore with ⟨hloop, hN₁, hN₂, hdeg, hs₁, hs₂, hN0₁, hN0₂, hle₁, hle₂, hs0₁, hs0₂,
    herr0_nn, herr0, hgood0⟩
  have hinj0 : Function.Injective (twoIntervalNodes s0₁ s0₂) :=
    twoIntervalNodes_injective hbc hs0₁ hs0₂
  obtain ⟨hw_ne, hsupp⟩ := w_ne_zero_of_not_hasBadPoleOnTwoIntervals (Or.inl hab.le) hgood0
  refine ⟨hloop, hN₁, hN₂, hdeg, hs₁, hs₂, fun idx j ↦ ?_, hN0₁, hN0₂, hle₁, hle₂, hs0₁, hs0₂,
    herr0_nn, herr0, hgood0, hw_ne, hsupp,
    fun _ hx ↦ analyticAt_reval_of_not_hasBadPoleOnTwoIntervals f hinj0.injOn hgood0 hx,
    continuousOn_reval_of_not_hasBadPoleOnTwoIntervals f hinj0.injOn hgood0,
    fun j hwj ↦ barycentricReval_activeSupport_node hinj0.injOn _ hwj,
    fun p idx ↦ (denom_ne_zero_on_twoIntervalSample_of_not_hasBadPoleOnTwoIntervals
      hbc hs0₁ hs0₂ hgood0 p idx).2⟩
  have hmem := twoIntervalSample_mem_and_disjoint hbc hs₁ hs₂ idx
  refine ⟨hmem.1, fun heq ↦ hmem.2.1 ?_, hmem.2.2⟩
  cases j with
  | inl i => exact Or.inl ⟨i, heq.symm⟩
  | inr k => exact Or.inr ⟨k, heq.symm⟩

/-- Progress-or-termination dichotomy for `ZolotarevReachable`: either an updated saved iterate
satisfies `ZolotarevShouldStop`, or a greedy point is inserted in `[a, b]` or `[c, d]`. -/
theorem ZolotarevReachable.step_or_stop {a b c d : ℝ} {f : ℝ → ℝ} {deg : ℕ} {tol : ℝ}
    {N₁ N₂ : ℕ} {s₁ : Fin (N₁ + 1) → ℝ} {s₂ : Fin (N₂ + 1) → ℝ}
    {N0₁ N0₂ : ℕ} {s0₁ : Fin (N0₁ + 1) → ℝ} {s0₂ : Fin (N0₂ + 1) → ℝ}
    {w0 : Fin (N0₁ + 1) ⊕ Fin (N0₂ + 1) → ℝ} {err0 : ℝ}
    (h : ZolotarevReachable a b c d f deg tol N₁ N₂ s₁ s₂ N0₁ N0₂ s0₁ s0₂ w0 err0) :
    (∃ (N0₁' N0₂' : ℕ) (s0₁' : Fin (N0₁' + 1) → ℝ) (s0₂' : Fin (N0₂' + 1) → ℝ)
        (w0' : Fin (N0₁' + 1) ⊕ Fin (N0₂' + 1) → ℝ) (err0' : ℝ),
        ZolotarevReachable a b c d f deg tol N₁ N₂ s₁ s₂ N0₁' N0₂' s0₁' s0₂' w0' err0' ∧
        ZolotarevShouldStop deg tol (N₁ + N₂ + 2) (N0₁' + N0₂' + 2)
          (HasBadPoleOnTwoIntervals a b c d s₁ s₂ (zolotarevWeights f s₁ s₂))
          (zolotarevStepError h.pos.1 f s₁ s₂) err0' (zolotarevFmax f s₁ s₂)) ∨
      (∃ (s₁' : Fin (N₁ + 2) → ℝ) (N0₁' N0₂' : ℕ) (s0₁' : Fin (N0₁' + 1) → ℝ)
          (s0₂' : Fin (N0₂' + 1) → ℝ) (w0' : Fin (N0₁' + 1) ⊕ Fin (N0₂' + 1) → ℝ) (err0' : ℝ),
        ZolotarevReachable a b c d f deg tol (N₁ + 1) N₂ s₁' s₂ N0₁' N0₂' s0₁' s0₂' w0' err0') ∨
      (∃ (s₂' : Fin (N₂ + 2) → ℝ) (N0₁' N0₂' : ℕ) (s0₁' : Fin (N0₁' + 1) → ℝ)
          (s0₂' : Fin (N0₂' + 1) → ℝ) (w0' : Fin (N0₁' + 1) ⊕ Fin (N0₂' + 1) → ℝ) (err0' : ℝ),
        ZolotarevReachable a b c d f deg tol N₁ (N₂ + 1) s₁ s₂' N0₁' N0₂' s0₁' s0₂' w0' err0') := by
  have hN₁ : 0 < N₁ := h.pos.1
  let err := zolotarevStepError hN₁ f s₁ s₂
  let bad := HasBadPoleOnTwoIntervals a b c d s₁ s₂ (zolotarevWeights f s₁ s₂)
  let p := aaaxSamplePerInterval (N₁ + N₂ + 2)
  let hp := aaaxSamplePerInterval_pos (N₁ + N₂ + 2)
  by_cases hcond : ¬ bad ∧ err < err0
  · let hfin := ZolotarevReachable.finish_save h hN₁ hcond.1 hcond.2
    by_cases hstop :
        ZolotarevShouldStop deg tol (N₁ + N₂ + 2) (N₁ + N₂ + 2) bad err err (zolotarevFmax f s₁ s₂)
    · exact Or.inl ⟨N₁, N₂, s₁, s₂, zolotarevWeights f s₁ s₂, err, hfin, hstop⟩
    · have hfalse : ¬ ZolotarevShouldStop deg tol (N₁ + N₂ + 2) (N₁ + N₂ + 2) False err err
          (zolotarevFmax f s₁ s₂) := by
        rw [eq_false hcond.1] at hstop; exact hstop
      rcases hidx : zolotarevGreedyIndex hN₁ f s₁ s₂ (zolotarevWeights f s₁ s₂) p hp with
          ik₁ | ik₂
      · exact Or.inr (Or.inl ⟨_, _, _, _, _, _, _,
          ZolotarevReachable.step_save_left h hN₁ hcond.1 hcond.2 hfalse hidx⟩)
      · exact Or.inr (Or.inr ⟨_, _, _, _, _, _, _,
          ZolotarevReachable.step_save_right h hN₁ hcond.1 hcond.2 hfalse hidx⟩)
  · have hskip : bad ∨ err0 ≤ err := by rwa [not_and_or, not_not, not_lt] at hcond
    by_cases hstop :
        ZolotarevShouldStop deg tol (N₁ + N₂ + 2) (N0₁ + N0₂ + 2) bad err err0
          (zolotarevFmax f s₁ s₂)
    · exact Or.inl ⟨N0₁, N0₂, s0₁, s0₂, w0, err0, h, hstop⟩
    · rcases hidx : zolotarevGreedyIndex hN₁ f s₁ s₂ (zolotarevWeights f s₁ s₂) p hp with
          ik₁ | ik₂
      · exact Or.inr (Or.inl ⟨_, _, _, _, _, _, _,
          ZolotarevReachable.step_keep_left h hN₁ hskip hstop hidx⟩)
      · exact Or.inr (Or.inr ⟨_, _, _, _, _, _, _,
          ZolotarevReachable.step_keep_right h hN₁ hskip hstop hidx⟩)

/-- Concrete non-vacuity witness for `ZolotarevReachable.init` on `[-2, -1] ∪ [1, 2]` with
`f = id`, `3 ≤ deg`, and arbitrary `tol : ℝ`, exploiting `-x` symmetry via `Fin.rev`. -/
theorem zolotarevReachable_init_witness (deg : ℕ) (hdeg : 3 ≤ deg) (tol : ℝ) :
    zolotarevInitMean (-2) (-1) 1 2 id = 0 ∧
      Real.sqrt (14 / 13) ≤ zolotarevInitStd (-2) (-1) 1 2 id ∧
      0 < zolotarevInitStd (-2) (-1) 1 2 id ∧
      ¬ ZolotarevEarlyExit (-2) (-1) 1 2 deg tol id ∧
      ZolotarevReachable (-2) (-1) 1 2 id deg tol 1 1
        (twoIntervalInitLeft (-2) (-1)) (twoIntervalInitRight 1 2)
        1 1 (twoIntervalInitLeft (-2) (-1)) (twoIntervalInitRight 1 2)
        (twoIntervalInitWeights (-2) (-1) 1 2) (zolotarevInitStd (-2) (-1) 1 2 id) := by
  have hrev (k : Fin 5) :
      intervalSampleGrid (twoIntervalInitRight 1 2) 5 (0, Fin.rev k) =
        -intervalSampleGrid (twoIntervalInitLeft (-2) (-1)) 5 (0, k) := by
    simp only [intervalSampleGrid_apply, twoIntervalInitLeft_def, twoIntervalInitRight_def,
      Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.val_rev]
    have hk : k.1 + 1 ≤ 5 := k.2
    rw [Nat.cast_sub hk]
    push_cast
    ring
  have hm : zolotarevInitMean (-2) (-1) 1 2 id = 0 := by
    rw [zolotarevInitMean_def, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [zolotarevInitGrid_inl, zolotarevInitGrid_inr, twoIntervalNodes_inl,
      twoIntervalNodes_inr, twoIntervalSample_inl, twoIntervalSample_inr, id_eq]
    have hnodes : twoIntervalInitLeft (-2) (-1) 0 + twoIntervalInitLeft (-2) (-1) 1 +
        (twoIntervalInitRight 1 2 0 + twoIntervalInitRight 1 2 1) = 0 := by
      simp [twoIntervalInitLeft_def, twoIntervalInitRight_def]
    have hsamp : ∑ k : Fin 5, intervalSampleGrid (twoIntervalInitLeft (-2) (-1)) 5 (0, k) +
        ∑ k : Fin 5, intervalSampleGrid (twoIntervalInitRight 1 2) 5 (0, k) = 0 := by
      rw [← Equiv.sum_comp Fin.revPerm
        (fun k : Fin 5 ↦ intervalSampleGrid (twoIntervalInitRight 1 2) 5 (0, k))]
      simp only [Fin.revPerm_apply, hrev, Finset.sum_neg_distrib, add_neg_cancel]
    rw [hnodes, hsamp]
    norm_num
  have h14 : Real.sqrt (14 / 13) ≤ zolotarevInitStd (-2) (-1) 1 2 id := by
    rw [zolotarevInitStd_def, hm]
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by norm_num))
    have hpt : ∀ r, (1 : ℝ) ≤ (id (zolotarevInitGrid (-2) (-1) 1 2 r) - 0) ^ 2 := fun r ↦ by
      rw [id_eq, sub_zero, ← sq_abs]
      have hmem := zolotarevInitGrid_mem (by norm_num : (-2 : ℝ) < -1) (by norm_num : (1 : ℝ) < 2) r
      have habs : (1 : ℝ) ≤ |zolotarevInitGrid (-2) (-1) 1 2 r| := by
        rcases hmem with ⟨_, hr⟩ | ⟨hl, _⟩
        · have h1 : (1 : ℝ) ≤ -zolotarevInitGrid (-2) (-1) 1 2 r := by linarith
          exact h1.trans (neg_le_abs _)
        · exact hl.trans (le_abs_self _)
      exact one_le_pow₀ habs
    calc (14 : ℝ) = ∑ _r : (Fin 2 ⊕ Fin 2) ⊕ ((Fin 1 × Fin 5) ⊕ (Fin 1 × Fin 5)), (1 : ℝ) := by
          simp
      _ ≤ ∑ r : (Fin 2 ⊕ Fin 2) ⊕ ((Fin 1 × Fin 5) ⊕ (Fin 1 × Fin 5)),
          (id (zolotarevInitGrid (-2) (-1) 1 2 r) - 0) ^ 2 :=
        Finset.sum_le_sum fun r _ ↦ hpt r
  have hpos : 0 < zolotarevInitStd (-2) (-1) 1 2 id := lt_of_lt_of_le (by positivity) h14
  have hloop : ¬ ZolotarevEarlyExit (-2) (-1) 1 2 deg tol id := by
    rw [zolotarevEarlyExit_iff, hm, abs_zero, mul_zero]
    push Not
    exact ⟨by omega, hpos.ne', hpos⟩
  exact ⟨hm, h14, hpos, hloop, ZolotarevReachable.init hloop⟩

end ZolotarevTwoInterval

end Papers.arxiv_2305_03677
