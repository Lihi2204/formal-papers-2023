module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin-Martin Aigner, Andreas Bärmann,
   Kristin Braun, Frauke Liers, Sebastian Pokutta, Oskar Schneider, Kartikey Sharma, Sebastian
   Tschuppik, "Data-driven Distributionally Robust Optimization over Time", arXiv:2304.05377v1,
   https://arxiv.org/abs/2304.05377. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05377.Basic
public import PaperLib.Probability.Concentration.EmpiricalL1
public import PaperLib.Probability.GaussianTail.SzarekWerner
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.Probability.McDiarmid.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Data-Driven Ambiguity Sets and Finite-Sample Containment Guarantees

This module formalizes the three data-driven ambiguity set constructions of Section 2.2 of
Aigner et al. (*Data-driven Distributionally Robust Optimization over Time*, `arXiv:2304.05377v1`):

1. **Multinomial confidence-interval (box) sets** (`\eqref{Eq:Fitzpatrick}`):
   `stdNormQuantile`, `ciRadius`, `ciLower`, `ciUpper`, `boxAmbiguitySet`, `ciAmbiguitySet`,
   identifying `boxAmbiguitySet` with `BoxProjection.boxSimplexSet`, with convexity, closedness,
   compactness, nonemptiness, and exact Gaussian tail quantile bounds.
2. **Empirical distribution stream and $\ell_2$-norm ambiguity sets**:
   `empiricalDist`, `l2AmbiguitySet`, `l2Radius`, `l2AmbiguitySetSeq`, together with the
   Weissman finite-sample $\ell_2$ containment guarantee deduced from
   `ProbabilityTheory.weissman_l1_confidence`.
3. **Kernel-based ambiguity sets**:
   `kernelNormSq`, `kernelNorm`, `kernelAmbiguitySet`, `kernelRadius`, `kernelAmbiguitySetSeq`,
   together with Cauchy–Schwarz and triangle inequalities for positive semidefinite kernel matrices
   and the finite-sample containment bound of Kirschner et al. (2020) proved from McDiarmid's
   bounded-differences inequality
   (`TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences_fin`) and the second-moment
   bound $\mathbb{E}[\|\hat{p}_t - p^*\|_M^2] \le C / t$.

## Main declarations

- `Papers.«arxiv-2304.05377».stdNormQuantile`, `Papers.«arxiv-2304.05377».stdNormQuantile_sq_le`
- `Papers.«arxiv-2304.05377».ciRadius`, `Papers.«arxiv-2304.05377».boxAmbiguitySet`,
  `Papers.«arxiv-2304.05377».ciAmbiguitySet`, `Papers.«arxiv-2304.05377».ciAmbiguitySetSeq`
- `Papers.«arxiv-2304.05377».empiricalDist`
- `Papers.«arxiv-2304.05377».l2AmbiguitySet`, `Papers.«arxiv-2304.05377».l2Radius`,
  `Papers.«arxiv-2304.05377».l2AmbiguitySetSeq`,
  `Papers.«arxiv-2304.05377».l2AmbiguitySetSeq_containment`
- `Papers.«arxiv-2304.05377».kernelNormSq`, `Papers.«arxiv-2304.05377».kernelNorm`,
  `Papers.«arxiv-2304.05377».kernelAmbiguitySet`, `Papers.«arxiv-2304.05377».kernelRadius`,
  `Papers.«arxiv-2304.05377».kernelAmbiguitySetSeq`,
  `Papers.«arxiv-2304.05377».kernelAmbiguitySetSeq_containment`

## Formalization notes

The Gaussian quantile bound `stdNormQuantile_sq_le` here uses the sharp quantity
`4 * log (π * t / √(6 * δ))`; the paper's `4 * log (π * t)` discrepancy is analyzed in
`PathLengths.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2304_05377

/-! ### 1. Standard Gaussian Quantile and Confidence-Interval Ambiguity Sets -/

section ConfidenceIntervals

/-- Upper quantile `z_u` of the standard normal distribution `N(0, 1)`. -/
def stdNormQuantile (u : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile u

/-- Definitional equation for `stdNormQuantile`. -/
theorem stdNormQuantile_def (u : ℝ) :
    stdNormQuantile u = (gaussianReal 0 1).quantile u := by rfl

/-- For `u ∈ (1/2, 1)`, `0 < stdNormQuantile u`. -/
theorem stdNormQuantile_pos {u : ℝ} (hu1 : 1 / 2 < u) (hu2 : u < 1) :
    0 < stdNormQuantile u := by
  rw [stdNormQuantile_def]
  have hmem : 1 - u ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨sub_pos.mpr hu2, by linarith⟩
  have h01 : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hmem.1, by linarith [hmem.2]⟩
  have hsym := quantile_gaussianReal_zero_one_one_sub h01
  rw [sub_sub_cancel] at hsym
  have hlt := quantile_gaussianReal_zero_one_lt_zero hmem
  linarith

/-- Sharp upper bound on the squared upper `(1 - α / 2)`-quantile of `N(0, 1)`:
`stdNormQuantile (1 - α / 2) ^ 2 ≤ 2 * log (1 / α)` for `0 < α < 1`. -/
theorem stdNormQuantile_sq_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    stdNormQuantile (1 - α / 2) ^ 2 ≤ 2 * Real.log (1 / α) := by
  have hmem : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hz_pos : 0 < stdNormQuantile (1 - α / 2) :=
    stdNormQuantile_pos (by linarith) (by linarith)
  have hQ : gaussianQ (stdNormQuantile (1 - α / 2)) = α / 2 := by
    rw [stdNormQuantile_def, gaussianQ_quantile_gaussianReal hmem]
    ring
  have hchernoff := gaussianQ_le_half_mul_exp_neg_sq_div_two hz_pos.le
  rw [hQ] at hchernoff
  have hexp : α ≤ Real.exp (-(stdNormQuantile (1 - α / 2) ^ 2 / 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hchernoff (by norm_num : (0 : ℝ) ≤ 2)
    have hneg : 2 * (1 / 2 * Real.exp (-stdNormQuantile (1 - α / 2) ^ 2 / 2)) =
        Real.exp (-(stdNormQuantile (1 - α / 2) ^ 2 / 2)) := by
      ring_nf
    linarith [hneg]
  have hlog := Real.log_le_log hα0 hexp
  rw [Real.log_exp] at hlog
  rw [one_div, Real.log_inv]
  linarith

/-- Fitzpatrick–Scott confidence interval half-width `z_{δ_t / 2} / (2 √t)`
(`\eqref{Eq:Fitzpatrick}`). -/
def ciRadius (δ : ℝ) (t : ℕ) : ℝ :=
  if t = 0 then 1 else stdNormQuantile (1 - deltaSeq δ t / 2) / (2 * Real.sqrt t)

/-- Definitional equation for `ciRadius`. -/
theorem ciRadius_def (δ : ℝ) (t : ℕ) :
    ciRadius δ t =
      if t = 0 then 1 else stdNormQuantile (1 - deltaSeq δ t / 2) / (2 * Real.sqrt t) := by rfl

/-- For `0 < δ < 1` and all `t`, `0 < ciRadius δ t`. -/
theorem ciRadius_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (t : ℕ) :
    0 < ciRadius δ t := by
  rw [ciRadius_def]
  split_ifs with ht
  · exact zero_lt_one
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht
    have hd0 : 0 < deltaSeq δ t := deltaSeq_pos hδ0 ht1
    have hd1 : deltaSeq δ t < 1 := deltaSeq_lt_one hδ1 ht1
    have hz : 0 < stdNormQuantile (1 - deltaSeq δ t / 2) :=
      stdNormQuantile_pos (by linarith) (by linarith)
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by exact_mod_cast ht1)
    positivity

/-- Lower endpoint `l_{kt} = \hat{p}_{kt} - ciRadius δ t` of `\eqref{Eq:Fitzpatrick}`. -/
def ciLower {S : Type*} (pHat : S → ℝ) (δ : ℝ) (t : ℕ) (s : S) : ℝ :=
  pHat s - ciRadius δ t

@[simp, grind =]
theorem ciLower_apply {S : Type*} (pHat : S → ℝ) (δ : ℝ) (t : ℕ) (s : S) :
    ciLower pHat δ t s = pHat s - ciRadius δ t := by rfl

/-- Upper endpoint `u_{kt} = \hat{p}_{kt} + ciRadius δ t` of `\eqref{Eq:Fitzpatrick}`. -/
def ciUpper {S : Type*} (pHat : S → ℝ) (δ : ℝ) (t : ℕ) (s : S) : ℝ :=
  pHat s + ciRadius δ t

@[simp, grind =]
theorem ciUpper_apply {S : Type*} (pHat : S → ℝ) (δ : ℝ) (t : ℕ) (s : S) :
    ciUpper pHat δ t s = pHat s + ciRadius δ t := by rfl

/-- Box-constrained ambiguity set `{p ∈ probSimplex S | ∀ s, l s ≤ p s ∧ p s ≤ u s}`. -/
@[expose]
def boxAmbiguitySet {S : Type*} [Fintype S] (l u : S → ℝ) : Set (S → ℝ) :=
  {p ∈ probSimplex S | ∀ s, l s ≤ p s ∧ p s ≤ u s}

/-- Definitional equation for `boxAmbiguitySet`. -/
theorem boxAmbiguitySet_def {S : Type*} [Fintype S] (l u : S → ℝ) :
    boxAmbiguitySet l u = {p ∈ probSimplex S | ∀ s, l s ≤ p s ∧ p s ≤ u s} := by rfl

@[simp, grind =]
theorem mem_boxAmbiguitySet_iff {S : Type*} [Fintype S] {l u p : S → ℝ} :
    p ∈ boxAmbiguitySet l u ↔ p ∈ probSimplex S ∧ ∀ s, l s ≤ p s ∧ p s ≤ u s := by rfl

/-- Subset inclusion `boxAmbiguitySet l u ⊆ probSimplex S`. -/
theorem boxAmbiguitySet_subset_probSimplex {S : Type*} [Fintype S] (l u : S → ℝ) :
    boxAmbiguitySet l u ⊆ probSimplex S := fun _ hp ↦ hp.1

/-- Identification with `BoxProjection.boxSimplexSet`: `WithLp.toLp 2 p` belongs to
`BoxProjection.boxSimplexSet (max 0 (l s)) (min 1 (u s)) 1` iff `p ∈ boxAmbiguitySet l u`. -/
theorem mem_boxAmbiguitySet_iff_mem_boxSimplexSet {S : Type*} [Fintype S]
    {l u p : S → ℝ} :
    p ∈ boxAmbiguitySet l u ↔
      WithLp.toLp 2 p ∈
        BoxProjection.boxSimplexSet (fun s ↦ max 0 (l s)) (fun s ↦ min 1 (u s)) 1 := by
  simp only [mem_boxAmbiguitySet_iff, mem_probSimplex_iff, BoxProjection.mem_boxSimplexSet_iff,
    BoxProjection.isBoxSimplexFeasible_iff]
  constructor
  · rintro ⟨⟨hp0, hsum⟩, hlu⟩
    refine ⟨fun s ↦ ⟨max_le (hp0 s) (hlu s).1, le_min ?_ (hlu s).2⟩, hsum⟩
    exact probSimplex_le_one ⟨hp0, hsum⟩ s
  · rintro ⟨hlu, hsum⟩
    refine ⟨⟨fun s ↦ (le_max_left 0 (l s)).trans (hlu s).1, hsum⟩,
      fun s ↦ ⟨(le_max_right 0 (l s)).trans (hlu s).1, (hlu s).2.trans (min_le_right 1 (u s))⟩⟩

/-- `boxAmbiguitySet l u` is convex. -/
theorem convex_boxAmbiguitySet {S : Type*} [Fintype S] (l u : S → ℝ) :
    Convex ℝ (boxAmbiguitySet l u) := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_probSimplex S hp.1 hq.1 ha hb hab, fun s ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hl : a * l s + b * l s = l s := by rw [← add_mul, hab, one_mul]
  have hu : a * u s + b * u s = u s := by rw [← add_mul, hab, one_mul]
  exact ⟨by nlinarith [(hp.2 s).1, (hq.2 s).1], by nlinarith [(hp.2 s).2, (hq.2 s).2]⟩

/-- `boxAmbiguitySet l u` is closed. -/
theorem isClosed_boxAmbiguitySet {S : Type*} [Fintype S] (l u : S → ℝ) :
    IsClosed (boxAmbiguitySet l u) := by
  have heq : boxAmbiguitySet l u =
      probSimplex S ∩
        ⋂ s : S, {p : S → ℝ | l s ≤ p s} ∩ {p : S → ℝ | p s ≤ u s} := by
    ext p
    simp
  rw [heq]
  exact (isClosed_probSimplex S).inter
    (isClosed_iInter fun s ↦ (isClosed_le continuous_const (continuous_apply s)).inter
      (isClosed_le (continuous_apply s) continuous_const))

/-- `boxAmbiguitySet l u` is compact. -/
theorem isCompact_boxAmbiguitySet {S : Type*} [Fintype S] (l u : S → ℝ) :
    IsCompact (boxAmbiguitySet l u) :=
  IsCompact.of_isClosed_subset (isCompact_probSimplex S) (isClosed_boxAmbiguitySet l u)
    (boxAmbiguitySet_subset_probSimplex l u)

/-- Confidence-interval ambiguity set `\mathcal{P}_t` from `\eqref{Eq:Fitzpatrick}` (equal to the
full probability simplex at `t = 0`). -/
def ciAmbiguitySet {S : Type*} [Fintype S] (pHat : S → ℝ) (δ : ℝ) (t : ℕ) : Set (S → ℝ) :=
  if t = 0 then probSimplex S else boxAmbiguitySet (ciLower pHat δ t) (ciUpper pHat δ t)

/-- Definitional equation for `ciAmbiguitySet`. -/
theorem ciAmbiguitySet_def {S : Type*} [Fintype S] (pHat : S → ℝ) (δ : ℝ) (t : ℕ) :
    ciAmbiguitySet pHat δ t =
      if t = 0 then probSimplex S
      else boxAmbiguitySet (ciLower pHat δ t) (ciUpper pHat δ t) := by rfl

@[simp]
theorem ciAmbiguitySet_zero {S : Type*} [Fintype S] (pHat : S → ℝ) (δ : ℝ) :
    ciAmbiguitySet pHat δ 0 = probSimplex S := by rfl

/-- `ciAmbiguitySet pHat δ t ⊆ probSimplex S`. -/
theorem ciAmbiguitySet_subset_probSimplex {S : Type*} [Fintype S]
    (pHat : S → ℝ) (δ : ℝ) (t : ℕ) :
    ciAmbiguitySet pHat δ t ⊆ probSimplex S := by
  rw [ciAmbiguitySet_def]
  split_ifs
  · exact Subset.rfl
  · exact boxAmbiguitySet_subset_probSimplex _ _

/-- `ciAmbiguitySet pHat δ t` is convex. -/
theorem convex_ciAmbiguitySet {S : Type*} [Fintype S] (pHat : S → ℝ) (δ : ℝ) (t : ℕ) :
    Convex ℝ (ciAmbiguitySet pHat δ t) := by
  rw [ciAmbiguitySet_def]
  split_ifs
  · exact convex_probSimplex S
  · exact convex_boxAmbiguitySet _ _

/-- `ciAmbiguitySet pHat δ t` is closed. -/
theorem isClosed_ciAmbiguitySet {S : Type*} [Fintype S] (pHat : S → ℝ) (δ : ℝ) (t : ℕ) :
    IsClosed (ciAmbiguitySet pHat δ t) := by
  rw [ciAmbiguitySet_def]
  split_ifs
  · exact isClosed_probSimplex S
  · exact isClosed_boxAmbiguitySet _ _

/-- `ciAmbiguitySet pHat δ t` is compact. -/
theorem isCompact_ciAmbiguitySet {S : Type*} [Fintype S] (pHat : S → ℝ) (δ : ℝ) (t : ℕ) :
    IsCompact (ciAmbiguitySet pHat δ t) := by
  rw [ciAmbiguitySet_def]
  split_ifs
  · exact isCompact_probSimplex S
  · exact isCompact_boxAmbiguitySet _ _

/-- For `0 < δ < 1` and `pHat ∈ probSimplex S`, `pHat ∈ ciAmbiguitySet pHat δ t`. -/
theorem center_mem_ciAmbiguitySet {S : Type*} [Fintype S] {pHat : S → ℝ}
    (hpHat : pHat ∈ probSimplex S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (t : ℕ) :
    pHat ∈ ciAmbiguitySet pHat δ t := by
  rw [ciAmbiguitySet_def]
  split_ifs with ht
  · exact hpHat
  · refine ⟨hpHat, fun s ↦ ?_⟩
    have hr : 0 ≤ ciRadius δ t := (ciRadius_pos hδ0 hδ1 t).le
    exact ⟨by simp [ciLower, hr], by simp [ciUpper, hr]⟩

end ConfidenceIntervals

/-! ### 2. Empirical Distribution Stream and $\ell_2$-Norm Ambiguity Sets -/

section EmpiricalAndL2

/-- Empirical distribution `\hat{p}_t` computed from the first `t` observations of a data stream
`X : ℕ → Ω → S`. -/
def empiricalDist {Ω S : Type*} [DecidableEq S] (X : ℕ → Ω → S) (t : ℕ) (ω : Ω) (s : S) : ℝ :=
  ProbabilityTheory.empiricalFreq (fun k : Fin t ↦ X k) ω s

/-- Definitional equation for `empiricalDist`. -/
theorem empiricalDist_def {Ω S : Type*} [DecidableEq S] (X : ℕ → Ω → S) (t : ℕ) (ω : Ω) (s : S) :
    empiricalDist X t ω s = ProbabilityTheory.empiricalFreq (fun k : Fin t ↦ X k) ω s := by rfl

/-- For `1 ≤ t`, `empiricalDist X t ω ∈ probSimplex S`. -/
theorem empiricalDist_mem_probSimplex {Ω S : Type*} [Fintype S] [DecidableEq S]
    (X : ℕ → Ω → S) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    empiricalDist X t ω ∈ probSimplex S :=
  ⟨fun s ↦ empiricalFreq_nonneg _ ω s, sum_empiricalFreq ht _ ω⟩

/-- Measurability of `ω ↦ empiricalDist X t ω s`. -/
@[fun_prop]
theorem measurable_empiricalDist {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S] [DecidableEq S] {X : ℕ → Ω → S} (hX : ∀ k, Measurable (X k))
    (t : ℕ) (s : S) :
    Measurable (fun ω ↦ empiricalDist X t ω s) :=
  measurable_empiricalFreq (fun k ↦ hX k) s

/-- Time-indexed sequence of Fitzpatrick–Scott confidence-interval ambiguity sets centered at the
empirical distribution `empiricalDist X t ω` (initialized at `probSimplex S` at `t = 0`). -/
@[expose]
def ciAmbiguitySetSeq {Ω S : Type*} [Fintype S] [DecidableEq S]
    (X : ℕ → Ω → S) (δ : ℝ) (t : ℕ) (ω : Ω) : Set (S → ℝ) :=
  ciAmbiguitySet (empiricalDist X t ω) δ t

/-- Definitional equation for `ciAmbiguitySetSeq`. -/
theorem ciAmbiguitySetSeq_def {Ω S : Type*} [Fintype S] [DecidableEq S]
    (X : ℕ → Ω → S) (δ : ℝ) (t : ℕ) (ω : Ω) :
    ciAmbiguitySetSeq X δ t ω = ciAmbiguitySet (empiricalDist X t ω) δ t := by rfl

@[simp]
theorem ciAmbiguitySetSeq_zero {Ω S : Type*} [Fintype S] [DecidableEq S]
    (X : ℕ → Ω → S) (δ : ℝ) (ω : Ω) :
    ciAmbiguitySetSeq X δ 0 ω = probSimplex S :=
  ciAmbiguitySet_zero _ δ

theorem ciAmbiguitySetSeq_subset_probSimplex {Ω S : Type*} [Fintype S] [DecidableEq S]
    (X : ℕ → Ω → S) (δ : ℝ) (t : ℕ) (ω : Ω) :
    ciAmbiguitySetSeq X δ t ω ⊆ probSimplex S :=
  ciAmbiguitySet_subset_probSimplex _ δ t

theorem isCompact_ciAmbiguitySetSeq {Ω S : Type*} [Fintype S] [DecidableEq S]
    (X : ℕ → Ω → S) (δ : ℝ) (t : ℕ) (ω : Ω) :
    IsCompact (ciAmbiguitySetSeq X δ t ω) :=
  isCompact_ciAmbiguitySet _ δ t

theorem convex_ciAmbiguitySetSeq {Ω S : Type*} [Fintype S] [DecidableEq S]
    (X : ℕ → Ω → S) (δ : ℝ) (t : ℕ) (ω : Ω) :
    Convex ℝ (ciAmbiguitySetSeq X δ t ω) :=
  convex_ciAmbiguitySet _ δ t

theorem ciAmbiguitySetSeq_nonempty {Ω S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (X : ℕ → Ω → S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (t : ℕ) (ω : Ω) :
    (ciAmbiguitySetSeq X δ t ω).Nonempty := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [ciAmbiguitySetSeq_zero]
    exact probSimplex_nonempty
  · exact ⟨empiricalDist X t ω,
      center_mem_ciAmbiguitySet (empiricalDist_mem_probSimplex X ht ω) hδ0 hδ1 t⟩

/-- $\ell_2$-norm ambiguity set `{p ∈ probSimplex S | l2Norm (p - pHat) ≤ ε}`. -/
@[expose]
def l2AmbiguitySet {S : Type*} [Fintype S] (pHat : S → ℝ) (ε : ℝ) : Set (S → ℝ) :=
  {p ∈ probSimplex S | l2Norm (p - pHat) ≤ ε}

/-- Definitional equation for `l2AmbiguitySet`. -/
theorem l2AmbiguitySet_def {S : Type*} [Fintype S] (pHat : S → ℝ) (ε : ℝ) :
    l2AmbiguitySet pHat ε = {p ∈ probSimplex S | l2Norm (p - pHat) ≤ ε} := by rfl

@[simp, grind =]
theorem mem_l2AmbiguitySet_iff {S : Type*} [Fintype S] {pHat p : S → ℝ} {ε : ℝ} :
    p ∈ l2AmbiguitySet pHat ε ↔ p ∈ probSimplex S ∧ l2Norm (p - pHat) ≤ ε := by rfl

/-- `l2AmbiguitySet pHat ε ⊆ probSimplex S`. -/
theorem l2AmbiguitySet_subset_probSimplex {S : Type*} [Fintype S] (pHat : S → ℝ) (ε : ℝ) :
    l2AmbiguitySet pHat ε ⊆ probSimplex S := fun _ hp ↦ hp.1

/-- `l2AmbiguitySet pHat ε` is convex. -/
theorem convex_l2AmbiguitySet {S : Type*} [Fintype S] (pHat : S → ℝ) (ε : ℝ) :
    Convex ℝ (l2AmbiguitySet pHat ε) := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_probSimplex S hp.1 hq.1 ha hb hab, ?_⟩
  have hvec : WithLp.toLp 2 ((a • p + b • q) - pHat) =
      a • WithLp.toLp 2 (p - pHat) + b • WithLp.toLp 2 (q - pHat) := by
    ext s
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply]
    have h1 : a * pHat s + b * pHat s = pHat s := by rw [← add_mul, hab, one_mul]
    linarith
  rw [l2Norm_eq_norm_toLp, hvec]
  calc ‖a • WithLp.toLp 2 (p - pHat) + b • WithLp.toLp 2 (q - pHat)‖
      ≤ ‖a • WithLp.toLp 2 (p - pHat)‖ + ‖b • WithLp.toLp 2 (q - pHat)‖ := norm_add_le _ _
    _ = a * l2Norm (p - pHat) + b * l2Norm (q - pHat) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
          ← l2Norm_eq_norm_toLp, ← l2Norm_eq_norm_toLp]
    _ ≤ a * ε + b * ε := add_le_add (mul_le_mul_of_nonneg_left hp.2 ha)
        (mul_le_mul_of_nonneg_left hq.2 hb)
    _ = ε := by rw [← add_mul, hab, one_mul]

/-- `l2AmbiguitySet pHat ε` is closed. -/
theorem isClosed_l2AmbiguitySet {S : Type*} [Fintype S] (pHat : S → ℝ) (ε : ℝ) :
    IsClosed (l2AmbiguitySet pHat ε) :=
  (isClosed_probSimplex S).inter
    (isClosed_le (continuous_l2Norm.comp (continuous_id.sub continuous_const)) continuous_const)

/-- `l2AmbiguitySet pHat ε` is compact. -/
theorem isCompact_l2AmbiguitySet {S : Type*} [Fintype S] (pHat : S → ℝ) (ε : ℝ) :
    IsCompact (l2AmbiguitySet pHat ε) :=
  IsCompact.of_isClosed_subset (isCompact_probSimplex S) (isClosed_l2AmbiguitySet pHat ε)
    (l2AmbiguitySet_subset_probSimplex pHat ε)

/-- For `pHat ∈ probSimplex S` and `0 ≤ ε`, `pHat ∈ l2AmbiguitySet pHat ε`. -/
theorem center_mem_l2AmbiguitySet {S : Type*} [Fintype S] {pHat : S → ℝ}
    (hpHat : pHat ∈ probSimplex S) {ε : ℝ} (hε : 0 ≤ ε) :
    pHat ∈ l2AmbiguitySet pHat ε :=
  ⟨hpHat, by simpa using hε⟩

/-- Weissman $\ell_2$-norm radius `\epsilon_t = \sqrt{2 |S| \log(2/\alpha) / t}` (Section 2.2). -/
def l2Radius (S : Type*) [Fintype S] (t : ℕ) (α : ℝ) : ℝ :=
  Real.sqrt (2 * (Fintype.card S : ℝ) * Real.log (2 / α) / (t : ℝ))

/-- Definitional equation for `l2Radius`. -/
theorem l2Radius_def (S : Type*) [Fintype S] (t : ℕ) (α : ℝ) :
    l2Radius S t α = Real.sqrt (2 * (Fintype.card S : ℝ) * Real.log (2 / α) / (t : ℝ)) := by rfl

theorem l2Radius_nonneg (S : Type*) [Fintype S] (t : ℕ) (α : ℝ) : 0 ≤ l2Radius S t α :=
  Real.sqrt_nonneg _

/-- Time-indexed sequence of $\ell_2$-norm ambiguity sets initialized at `probSimplex S` at
`t = 0`. -/
def l2AmbiguitySetSeq {Ω S : Type*} [Fintype S] [DecidableEq S]
    (X : ℕ → Ω → S) (δ : ℝ) (t : ℕ) (ω : Ω) : Set (S → ℝ) :=
  if t = 0 then probSimplex S
  else l2AmbiguitySet (empiricalDist X t ω) (l2Radius S t (deltaSeq δ t))

/-- Definitional equation for `l2AmbiguitySetSeq`. -/
theorem l2AmbiguitySetSeq_def {Ω S : Type*} [Fintype S] [DecidableEq S]
    (X : ℕ → Ω → S) (δ : ℝ) (t : ℕ) (ω : Ω) :
    l2AmbiguitySetSeq X δ t ω =
      if t = 0 then probSimplex S
      else l2AmbiguitySet (empiricalDist X t ω) (l2Radius S t (deltaSeq δ t)) := by rfl

@[simp]
theorem l2AmbiguitySetSeq_zero {Ω S : Type*} [Fintype S] [DecidableEq S]
    (X : ℕ → Ω → S) (δ : ℝ) (ω : Ω) :
    l2AmbiguitySetSeq X δ 0 ω = probSimplex S := by rfl

theorem l2AmbiguitySetSeq_subset_probSimplex {Ω S : Type*} [Fintype S] [DecidableEq S]
    (X : ℕ → Ω → S) (δ : ℝ) (t : ℕ) (ω : Ω) :
    l2AmbiguitySetSeq X δ t ω ⊆ probSimplex S := by
  rw [l2AmbiguitySetSeq_def]
  split_ifs
  · exact Subset.rfl
  · exact l2AmbiguitySet_subset_probSimplex _ _

theorem isCompact_l2AmbiguitySetSeq {Ω S : Type*} [Fintype S] [DecidableEq S]
    (X : ℕ → Ω → S) (δ : ℝ) (t : ℕ) (ω : Ω) :
    IsCompact (l2AmbiguitySetSeq X δ t ω) := by
  rw [l2AmbiguitySetSeq_def]
  split_ifs
  · exact isCompact_probSimplex S
  · exact isCompact_l2AmbiguitySet _ _

theorem convex_l2AmbiguitySetSeq {Ω S : Type*} [Fintype S] [DecidableEq S]
    (X : ℕ → Ω → S) (δ : ℝ) (t : ℕ) (ω : Ω) :
    Convex ℝ (l2AmbiguitySetSeq X δ t ω) := by
  rw [l2AmbiguitySetSeq_def]
  split_ifs
  · exact convex_probSimplex S
  · exact convex_l2AmbiguitySet _ _

theorem l2AmbiguitySetSeq_nonempty {Ω S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (X : ℕ → Ω → S) (δ : ℝ) (t : ℕ) (ω : Ω) :
    (l2AmbiguitySetSeq X δ t ω).Nonempty := by
  rw [l2AmbiguitySetSeq_def]
  split_ifs with ht
  · exact probSimplex_nonempty
  · exact ⟨empiricalDist X t ω, center_mem_l2AmbiguitySet
      (empiricalDist_mem_probSimplex X (Nat.one_le_iff_ne_zero.mpr ht) ω)
      (l2Radius_nonneg S t (deltaSeq δ t))⟩

/-- Measurability of `{ω | pStar ∈ l2AmbiguitySetSeq X δ t ω}`. -/
theorem measurableSet_mem_l2AmbiguitySetSeq {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {X : ℕ → Ω → S} (hX : ∀ k, Measurable (X k)) (pStar : S → ℝ) (δ : ℝ) (t : ℕ) :
    MeasurableSet {ω | pStar ∈ l2AmbiguitySetSeq X δ t ω} := by
  by_cases ht : t = 0
  · subst ht
    by_cases hp : pStar ∈ probSimplex S <;> simp [hp]
  · have hsub_eq : {ω | pStar ∈ l2AmbiguitySetSeq X δ t ω} =
        {ω | pStar ∈ probSimplex S ∧
          l2Norm (pStar - empiricalDist X t ω) ≤ l2Radius S t (deltaSeq δ t)} := by
      ext ω
      simp [l2AmbiguitySetSeq_def, ht]
    rw [hsub_eq]
    have hmeas_norm : Measurable fun ω ↦ l2Norm (pStar - empiricalDist X t ω) := by
      have hsub : Measurable fun ω s ↦ pStar s - empiricalDist X t ω s :=
        measurable_pi_iff.mpr fun s ↦ measurable_const.sub (measurable_empiricalDist hX t s)
      exact continuous_l2Norm.measurable.comp hsub
    exact (MeasurableSet.const (pStar ∈ probSimplex S)).inter
      (measurableSet_le hmeas_norm measurable_const)

/-- **Weissman finite-sample $\ell_2$ containment guarantee (Section 2.2)**:
for an i.i.d. sequence `X : ℕ → Ω → S` with marginal distribution `pStar ∈ probSimplex S`,
`1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ l2AmbiguitySetSeq X δ t ω}` for every `t ≥ 1` and
`0 < δ < 1`. -/
theorem l2AmbiguitySetSeq_containment {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → S}
    (hX : ∀ k, Measurable (X k)) (h_indep : iIndepFun X μ) {pStar : S → ℝ}
    (hpStar : pStar ∈ probSimplex S) (hlaw : ∀ k s, μ.real {ω | X k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {t : ℕ} (ht : 1 ≤ t) :
    1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ l2AmbiguitySetSeq X δ t ω} := by
  have ht0 : t ≠ 0 := by omega
  have hS_ne : Nonempty S := nonempty_of_mem_probSimplex hpStar
  have hS_ge1 : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hd0 : 0 < deltaSeq δ t := deltaSeq_pos hδ0 ht
  have hd1 : deltaSeq δ t ≤ 1 := (deltaSeq_lt_one hδ1 ht).le
  have h_indep_fin : iIndepFun (fun k : Fin t ↦ X k) μ := h_indep.precomp Fin.val_injective
  have hw := weissman_l1_confidence ht (fun k ↦ (hX k).aemeasurable) h_indep_fin
    (fun k s ↦ hlaw k s) hd0 hd1
  have hlog_nn : 0 ≤ Real.log (1 / deltaSeq δ t) := Real.log_nonneg (one_le_one_div hd0 hd1)
  have hrad_le :
      Real.sqrt (2 * ((Fintype.card S : ℝ) * Real.log 2 + Real.log (1 / deltaSeq δ t)) /
          (t : ℝ)) ≤
        l2Radius S t (deltaSeq δ t) := by
    rw [l2Radius_def]
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg t))
    have hlog2 : Real.log (2 / deltaSeq δ t) = Real.log 2 + Real.log (1 / deltaSeq δ t) := by
      rw [show (2 : ℝ) / deltaSeq δ t = 2 * (1 / deltaSeq δ t) by ring,
        Real.log_mul (by norm_num) (one_div_pos.mpr hd0).ne']
    rw [hlog2, mul_add]
    have hmul : Real.log (1 / deltaSeq δ t) ≤ (Fintype.card S : ℝ) * Real.log (1 / deltaSeq δ t) :=
      le_mul_of_one_le_left hlog_nn hS_ge1
    linarith
  refine hw.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω
  change pStar ∈ l2AmbiguitySetSeq X δ t ω
  rw [l2AmbiguitySetSeq_def]
  split_ifs with hzero
  · exact absurd hzero ht0
  rw [mem_l2AmbiguitySet_iff]
  refine ⟨hpStar, ?_⟩
  have hl2 : l2Norm (pStar - empiricalDist X t ω) ≤
      empiricalL1Dist (fun k : Fin t ↦ X k) pStar ω := by
    rw [l2Norm_sub_comm]
    refine (l2Norm_le_l1Norm _).trans_eq ?_
    simp [l1Norm_def, empiricalL1Dist_def, empiricalDist_def]
  exact hl2.trans (hω.trans hrad_le)

end EmpiricalAndL2

/-! ### 3. Kernel-Based Ambiguity Sets and McDiarmid Finite-Sample Containment -/

section KernelAmbiguity

/-- Quadratic form `qᵀ M q` on `S → ℝ`. -/
def kernelNormSq {S : Type*} [Fintype S] (M : Matrix S S ℝ) (q : S → ℝ) : ℝ :=
  q ⬝ᵥ (M *ᵥ q)

/-- Definitional equation for `kernelNormSq`. -/
theorem kernelNormSq_def {S : Type*} [Fintype S] (M : Matrix S S ℝ) (q : S → ℝ) :
    kernelNormSq M q = q ⬝ᵥ (M *ᵥ q) := by rfl

/-- Kernel norm `‖q‖_M = √(qᵀ M q)`. -/
def kernelNorm {S : Type*} [Fintype S] (M : Matrix S S ℝ) (q : S → ℝ) : ℝ :=
  Real.sqrt (kernelNormSq M q)

/-- Definitional equation for `kernelNorm`. -/
theorem kernelNorm_def {S : Type*} [Fintype S] (M : Matrix S S ℝ) (q : S → ℝ) :
    kernelNorm M q = Real.sqrt (kernelNormSq M q) := by rfl

theorem kernelNorm_nonneg {S : Type*} [Fintype S] (M : Matrix S S ℝ) (q : S → ℝ) :
    0 ≤ kernelNorm M q := Real.sqrt_nonneg _

@[simp]
theorem kernelNorm_zero {S : Type*} [Fintype S] (M : Matrix S S ℝ) :
    kernelNorm M (0 : S → ℝ) = 0 := by
  simp [kernelNorm_def, kernelNormSq_def]

@[simp]
theorem kernelNorm_neg {S : Type*} [Fintype S] (M : Matrix S S ℝ) (q : S → ℝ) :
    kernelNorm M (-q) = kernelNorm M q := by
  simp [kernelNorm_def, kernelNormSq_def, mulVec_neg, dotProduct_neg, neg_dotProduct]

theorem kernelNorm_sub_comm {S : Type*} [Fintype S] (M : Matrix S S ℝ) (p q : S → ℝ) :
    kernelNorm M (p - q) = kernelNorm M (q - p) := by
  rw [← neg_sub q p, kernelNorm_neg]

theorem kernelNorm_smul {S : Type*} [Fintype S] (M : Matrix S S ℝ)
    (a : ℝ) (q : S → ℝ) :
    kernelNorm M (a • q) = |a| * kernelNorm M q := by
  rw [kernelNorm_def, kernelNormSq_def, mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg a),
    Real.sqrt_sq_eq_abs, kernelNorm_def, kernelNormSq_def]

theorem kernelNorm_sq {S : Type*} [Fintype S] {M : Matrix S S ℝ} (hM : M.PosSemidef) (q : S → ℝ) :
    kernelNorm M q ^ 2 = kernelNormSq M q :=
  Real.sq_sqrt (by simpa [kernelNormSq_def] using hM.dotProduct_mulVec_nonneg q)

/-- Cauchy–Schwarz inequality for positive semidefinite matrices:
`(x ⬝ᵥ M *ᵥ y)^2 ≤ (x ⬝ᵥ M *ᵥ x) * (y ⬝ᵥ M *ᵥ y)`. -/
theorem posSemidef_dotProduct_mulVec_sq_le {S : Type*} [Fintype S] {M : Matrix S S ℝ}
    (hM : M.PosSemidef) (x y : S → ℝ) :
    (x ⬝ᵥ (M *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) := by
  let a : ℝ := x ⬝ᵥ (M *ᵥ x)
  let b : ℝ := x ⬝ᵥ (M *ᵥ y)
  let c : ℝ := y ⬝ᵥ (M *ᵥ y)
  have ha : 0 ≤ a := by simpa [a] using hM.dotProduct_mulVec_nonneg x
  have hc : 0 ≤ c := by simpa [c] using hM.dotProduct_mulVec_nonneg y
  have hsym : y ⬝ᵥ (M *ᵥ x) = b := by
    have h1 := hM.isHermitian.star_dotProduct_mulVec_comm y x
    simpa [b] using h1
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := fun t ↦ by
    have hnn := hM.dotProduct_mulVec_nonneg (t • x + y)
    simp only [star_trivial, add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul,
      mulVec_add, mulVec_smul, smul_eq_mul, hsym] at hnn
    dsimp only [a, b, c]
    linarith
  rcases ha.eq_or_lt with ha0 | hapos
  · have hb0 : b = 0 := by
      by_contra hne
      have hq := hquad (-(c + 1) / (2 * b))
      rw [← ha0] at hq
      have hcancel : 2 * b * (-(c + 1) / (2 * b)) = -(c + 1) := by field_simp [hne]
      linarith
    change b ^ 2 ≤ a * c
    rw [hb0, ← ha0]
    norm_num
  · have hq := hquad (-b / a)
    have hmul : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (a * c - b ^ 2) / a := by
      field_simp [hapos.ne']
      ring
    rw [hmul] at hq
    have hnum : 0 ≤ a * c - b ^ 2 := by
      rw [le_div_iff₀ hapos, zero_mul] at hq
      exact hq
    change b ^ 2 ≤ a * c
    linarith

/-- Triangle inequality for `kernelNorm M` when `M.PosSemidef`. -/
theorem kernelNorm_add_le {S : Type*} [Fintype S] {M : Matrix S S ℝ} (hM : M.PosSemidef)
    (p q : S → ℝ) :
    kernelNorm M (p + q) ≤ kernelNorm M p + kernelNorm M q := by
  have hp : 0 ≤ kernelNormSq M p := by simpa [kernelNormSq_def] using hM.dotProduct_mulVec_nonneg p
  have hq : 0 ≤ kernelNormSq M q := by simpa [kernelNormSq_def] using hM.dotProduct_mulVec_nonneg q
  have hcs : p ⬝ᵥ (M *ᵥ q) ≤ kernelNorm M p * kernelNorm M q := by
    rw [kernelNorm_def, kernelNorm_def, ← Real.sqrt_mul hp]
    exact Real.le_sqrt_of_sq_le (posSemidef_dotProduct_mulVec_sq_le hM p q)
  have hsym : q ⬝ᵥ (M *ᵥ p) = p ⬝ᵥ (M *ᵥ q) := by
    simpa using (hM.isHermitian.star_dotProduct_mulVec_comm q p)
  rw [kernelNorm_def]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (kernelNorm_nonneg M p) (kernelNorm_nonneg M q), ?_⟩
  have hexp : kernelNormSq M (p + q) =
      kernelNormSq M p + 2 * (p ⬝ᵥ (M *ᵥ q)) + kernelNormSq M q := by
    simp only [kernelNormSq_def, add_dotProduct, dotProduct_add, mulVec_add, hsym]
    ring
  rw [hexp, add_sq, kernelNorm_sq hM, kernelNorm_sq hM]
  linarith

/-- Reverse triangle inequality for `kernelNorm M` when `M.PosSemidef`. -/
theorem abs_kernelNorm_sub_le {S : Type*} [Fintype S] {M : Matrix S S ℝ} (hM : M.PosSemidef)
    (p q : S → ℝ) :
    |kernelNorm M p - kernelNorm M q| ≤ kernelNorm M (p - q) := by
  have h1 : kernelNorm M p ≤ kernelNorm M (p - q) + kernelNorm M q := by
    simpa [sub_add_cancel] using kernelNorm_add_le hM (p - q) q
  have h2 : kernelNorm M q ≤ kernelNorm M (q - p) + kernelNorm M p := by
    simpa [sub_add_cancel] using kernelNorm_add_le hM (q - p) p
  rw [kernelNorm_sub_comm] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Continuity of `kernelNorm M` on `S → ℝ`. -/
@[fun_prop]
theorem continuous_kernelNorm {S : Type*} [Fintype S] (M : Matrix S S ℝ) :
    Continuous (kernelNorm M) := by
  unfold kernelNorm kernelNormSq dotProduct mulVec
  fun_prop

/-- Entry bound `|M i j| ≤ C` from `M.PosSemidef` and diagonal bound `∀ s, M s s ≤ C`. -/
theorem abs_entry_le_of_posSemidef {S : Type*} [Finite S] {M : Matrix S S ℝ}
    (hM : M.PosSemidef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C) (i j : S) :
    |M i j| ≤ C := by
  classical
  have := Fintype.ofFinite S
  have h1 : (Pi.single i (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single j (1 : ℝ))) ^ 2 ≤
      (Pi.single i (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single i (1 : ℝ))) *
        (Pi.single j (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single j (1 : ℝ))) :=
    posSemidef_dotProduct_mulVec_sq_le hM _ _
  have hsing : ∀ a b : S,
      Pi.single a (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single b (1 : ℝ)) = M a b := fun a b ↦ by
    simp [dotProduct, mulVec, Pi.single_apply]
  rw [hsing i j, hsing i i, hsing j j] at h1
  have h0i : 0 ≤ M i i := hM.diag_nonneg
  have h0j : 0 ≤ M j j := hM.diag_nonneg
  have hC : 0 ≤ C := h0i.trans (hdiag i)
  have hmul_le : M i i * M j j ≤ C * C := mul_le_mul (hdiag i) (hdiag j) h0j hC
  have hsq : (M i j) ^ 2 ≤ C ^ 2 := by linarith [h1, hmul_le, sq C]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hC)

/-- Kernel-based ambiguity set `{p ∈ probSimplex S | kernelNorm M (p - pHat) ≤ ε}`. -/
@[expose]
def kernelAmbiguitySet {S : Type*} [Fintype S] (M : Matrix S S ℝ) (pHat : S → ℝ) (ε : ℝ) :
    Set (S → ℝ) :=
  {p ∈ probSimplex S | kernelNorm M (p - pHat) ≤ ε}

/-- Definitional equation for `kernelAmbiguitySet`. -/
theorem kernelAmbiguitySet_def {S : Type*} [Fintype S] (M : Matrix S S ℝ) (pHat : S → ℝ)
    (ε : ℝ) :
    kernelAmbiguitySet M pHat ε = {p ∈ probSimplex S | kernelNorm M (p - pHat) ≤ ε} := by rfl

@[simp, grind =]
theorem mem_kernelAmbiguitySet_iff {S : Type*} [Fintype S] {M : Matrix S S ℝ} {pHat p : S → ℝ}
    {ε : ℝ} :
    p ∈ kernelAmbiguitySet M pHat ε ↔ p ∈ probSimplex S ∧ kernelNorm M (p - pHat) ≤ ε := by rfl

theorem kernelAmbiguitySet_subset_probSimplex {S : Type*} [Fintype S] (M : Matrix S S ℝ)
    (pHat : S → ℝ) (ε : ℝ) :
    kernelAmbiguitySet M pHat ε ⊆ probSimplex S := fun _ hp ↦ hp.1

/-- `kernelAmbiguitySet M pHat ε` is convex whenever `M.PosSemidef`. -/
theorem convex_kernelAmbiguitySet {S : Type*} [Fintype S] {M : Matrix S S ℝ}
    (hM : M.PosSemidef) (pHat : S → ℝ) (ε : ℝ) :
    Convex ℝ (kernelAmbiguitySet M pHat ε) := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_probSimplex S hp.1 hq.1 ha hb hab, ?_⟩
  have hvec : (a • p + b • q) - pHat = a • (p - pHat) + b • (q - pHat) := by
    ext s
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : a * pHat s + b * pHat s = pHat s := by rw [← add_mul, hab, one_mul]
    linarith
  rw [hvec]
  calc kernelNorm M (a • (p - pHat) + b • (q - pHat))
      ≤ kernelNorm M (a • (p - pHat)) + kernelNorm M (b • (q - pHat)) :=
        kernelNorm_add_le hM _ _
    _ = |a| * kernelNorm M (p - pHat) + |b| * kernelNorm M (q - pHat) := by
        rw [kernelNorm_smul M, kernelNorm_smul M]
    _ = a * kernelNorm M (p - pHat) + b * kernelNorm M (q - pHat) := by
        rw [abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * ε + b * ε := add_le_add (mul_le_mul_of_nonneg_left hp.2 ha)
        (mul_le_mul_of_nonneg_left hq.2 hb)
    _ = ε := by rw [← add_mul, hab, one_mul]

/-- `kernelAmbiguitySet M pHat ε` is closed. -/
theorem isClosed_kernelAmbiguitySet {S : Type*} [Fintype S] (M : Matrix S S ℝ)
    (pHat : S → ℝ) (ε : ℝ) :
    IsClosed (kernelAmbiguitySet M pHat ε) :=
  (isClosed_probSimplex S).inter
    (isClosed_le ((continuous_kernelNorm M).comp (continuous_id.sub continuous_const))
      continuous_const)

/-- `kernelAmbiguitySet M pHat ε` is compact. -/
theorem isCompact_kernelAmbiguitySet {S : Type*} [Fintype S] (M : Matrix S S ℝ)
    (pHat : S → ℝ) (ε : ℝ) :
    IsCompact (kernelAmbiguitySet M pHat ε) :=
  IsCompact.of_isClosed_subset (isCompact_probSimplex S) (isClosed_kernelAmbiguitySet M pHat ε)
    (kernelAmbiguitySet_subset_probSimplex M pHat ε)

/-- For `pHat ∈ probSimplex S` and `0 ≤ ε`, `pHat ∈ kernelAmbiguitySet M pHat ε`. -/
theorem center_mem_kernelAmbiguitySet {S : Type*} [Fintype S] (M : Matrix S S ℝ)
    {pHat : S → ℝ} (hpHat : pHat ∈ probSimplex S) {ε : ℝ} (hε : 0 ≤ ε) :
    pHat ∈ kernelAmbiguitySet M pHat ε :=
  ⟨hpHat, by simpa using hε⟩

/-- Kernel ambiguity radius `\epsilon_t = (\sqrt{C} / \sqrt{t}) (2 + \sqrt{2 \log(1/\alpha)})`
from Section 2.2. -/
def kernelRadius (C : ℝ) (t : ℕ) (α : ℝ) : ℝ :=
  (Real.sqrt C / Real.sqrt t) * (2 + Real.sqrt (2 * Real.log (1 / α)))

/-- Definitional equation for `kernelRadius`. -/
theorem kernelRadius_def (C : ℝ) (t : ℕ) (α : ℝ) :
    kernelRadius C t α =
      (Real.sqrt C / Real.sqrt t) * (2 + Real.sqrt (2 * Real.log (1 / α))) := by rfl

theorem kernelRadius_nonneg (C : ℝ) (t : ℕ) (α : ℝ) : 0 ≤ kernelRadius C t α := by
  rw [kernelRadius_def]
  positivity

/-- Time-indexed sequence of kernel-based ambiguity sets initialized at `probSimplex S` at `t = 0`.
-/
def kernelAmbiguitySetSeq {Ω S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (C : ℝ) (X : ℕ → Ω → S) (δ : ℝ) (t : ℕ) (ω : Ω) : Set (S → ℝ) :=
  if t = 0 then probSimplex S
  else kernelAmbiguitySet M (empiricalDist X t ω) (kernelRadius C t (deltaSeq δ t))

/-- Definitional equation for `kernelAmbiguitySetSeq`. -/
theorem kernelAmbiguitySetSeq_def {Ω S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (C : ℝ) (X : ℕ → Ω → S) (δ : ℝ) (t : ℕ) (ω : Ω) :
    kernelAmbiguitySetSeq M C X δ t ω =
      if t = 0 then probSimplex S
      else kernelAmbiguitySet M (empiricalDist X t ω) (kernelRadius C t (deltaSeq δ t)) := by rfl

@[simp]
theorem kernelAmbiguitySetSeq_zero {Ω S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (C : ℝ) (X : ℕ → Ω → S) (δ : ℝ) (ω : Ω) :
    kernelAmbiguitySetSeq M C X δ 0 ω = probSimplex S := by rfl

theorem kernelAmbiguitySetSeq_subset_probSimplex {Ω S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (C : ℝ) (X : ℕ → Ω → S) (δ : ℝ) (t : ℕ) (ω : Ω) :
    kernelAmbiguitySetSeq M C X δ t ω ⊆ probSimplex S := by
  rw [kernelAmbiguitySetSeq_def]
  split_ifs
  · exact Subset.rfl
  · exact kernelAmbiguitySet_subset_probSimplex _ _ _

theorem isCompact_kernelAmbiguitySetSeq {Ω S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (C : ℝ) (X : ℕ → Ω → S) (δ : ℝ) (t : ℕ) (ω : Ω) :
    IsCompact (kernelAmbiguitySetSeq M C X δ t ω) := by
  rw [kernelAmbiguitySetSeq_def]
  split_ifs
  · exact isCompact_probSimplex S
  · exact isCompact_kernelAmbiguitySet _ _ _

theorem convex_kernelAmbiguitySetSeq {Ω S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : M.PosSemidef) (C : ℝ) (X : ℕ → Ω → S) (δ : ℝ) (t : ℕ) (ω : Ω) :
    Convex ℝ (kernelAmbiguitySetSeq M C X δ t ω) := by
  rw [kernelAmbiguitySetSeq_def]
  split_ifs
  · exact convex_probSimplex S
  · exact convex_kernelAmbiguitySet hM _ _

theorem kernelAmbiguitySetSeq_nonempty {Ω S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (M : Matrix S S ℝ) (C : ℝ) (X : ℕ → Ω → S) (δ : ℝ) (t : ℕ) (ω : Ω) :
    (kernelAmbiguitySetSeq M C X δ t ω).Nonempty := by
  rw [kernelAmbiguitySetSeq_def]
  split_ifs with ht
  · exact probSimplex_nonempty
  · exact ⟨empiricalDist X t ω, center_mem_kernelAmbiguitySet M
      (empiricalDist_mem_probSimplex X (Nat.one_le_iff_ne_zero.mpr ht) ω)
      (kernelRadius_nonneg C t (deltaSeq δ t))⟩

/-- Measurability of `{ω | pStar ∈ kernelAmbiguitySetSeq M C X δ t ω}`. -/
theorem measurableSet_mem_kernelAmbiguitySetSeq {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (M : Matrix S S ℝ) (C : ℝ) {X : ℕ → Ω → S} (hX : ∀ k, Measurable (X k))
    (pStar : S → ℝ) (δ : ℝ) (t : ℕ) :
    MeasurableSet {ω | pStar ∈ kernelAmbiguitySetSeq M C X δ t ω} := by
  by_cases ht : t = 0
  · subst ht
    by_cases hp : pStar ∈ probSimplex S <;> simp [hp]
  · have hsub_eq : {ω | pStar ∈ kernelAmbiguitySetSeq M C X δ t ω} =
        {ω | pStar ∈ probSimplex S ∧
          kernelNorm M (pStar - empiricalDist X t ω) ≤ kernelRadius C t (deltaSeq δ t)} := by
      ext ω
      simp [kernelAmbiguitySetSeq_def, ht]
    rw [hsub_eq]
    have hmeas_norm : Measurable fun ω ↦ kernelNorm M (pStar - empiricalDist X t ω) := by
      have hsub : Measurable fun ω s ↦ pStar s - empiricalDist X t ω s :=
        measurable_pi_iff.mpr fun s ↦ measurable_const.sub (measurable_empiricalDist hX t s)
      exact (continuous_kernelNorm M).measurable.comp hsub
    exact (MeasurableSet.const (pStar ∈ probSimplex S)).inter
      (measurableSet_le hmeas_norm measurable_const)

private lemma empiricalSampleNorm_bounded_diff {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : M.PosSemidef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    (pStar : S → ℝ) {t : ℕ} (ht : 0 < t) (x : Fin t → S) (i : Fin t) (b : S) :
    let F : (Fin t → S) → ℝ := fun y ↦
      kernelNorm M ((fun s ↦ (t : ℝ)⁻¹ * ∑ k : Fin t, if y k = s then (1 : ℝ) else 0) - pStar)
    |F (Function.update x i b) - F x| ≤ 2 * Real.sqrt C / (t : ℝ) := by
  intro F
  let ph : (Fin t → S) → S → ℝ :=
    fun y s ↦ (t : ℝ)⁻¹ * ∑ k : Fin t, if y k = s then (1 : ℝ) else 0
  have hC : 0 ≤ C := hM.diag_nonneg.trans (hdiag b)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hdiff : ph (Function.update x i b) - ph x =
      (t : ℝ)⁻¹ • (Pi.single b (1 : ℝ) - Pi.single (x i) (1 : ℝ)) := by
    ext s
    simp only [ph, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [Pi.single_apply, eq_comm]
    · intro k _ hk
      simp [Function.update_of_ne hk]
    · simp
  have htri := abs_kernelNorm_sub_le hM (ph (Function.update x i b) - pStar) (ph x - pStar)
  have hsub : (ph (Function.update x i b) - pStar) - (ph x - pStar) =
      ph (Function.update x i b) - ph x := by abel
  rw [hsub, hdiff, kernelNorm_smul M, abs_of_pos (inv_pos.mpr ht_pos)] at htri
  have hquad : kernelNorm M (Pi.single b (1 : ℝ) - Pi.single (x i) (1 : ℝ)) ≤ 2 * Real.sqrt C := by
    rw [kernelNorm_def]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsing : ∀ a c : S,
        Pi.single a (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single c (1 : ℝ)) = M a c := fun a c ↦ by
      simp [dotProduct, mulVec, Pi.single_apply]
    have hcalc : kernelNormSq M (Pi.single b (1 : ℝ) - Pi.single (x i) (1 : ℝ)) =
        M b b - M b (x i) - M (x i) b + M (x i) (x i) := by
      have hsub_mulVec : M *ᵥ (Pi.single b (1 : ℝ) - Pi.single (x i) (1 : ℝ)) =
          M *ᵥ Pi.single b (1 : ℝ) - M *ᵥ Pi.single (x i) (1 : ℝ) := mulVec_sub _ _ _
      rw [kernelNormSq_def, sub_dotProduct, hsub_mulVec, dotProduct_sub, dotProduct_sub,
        hsing b b, hsing (x i) b, hsing b (x i), hsing (x i) (x i)]
      ring
    have hb1 : |M b (x i)| ≤ C := abs_entry_le_of_posSemidef hM hdiag b (x i)
    have hb2 : |M (x i) b| ≤ C := abs_entry_le_of_posSemidef hM hdiag (x i) b
    rw [hcalc]
    have hsq : (2 * Real.sqrt C) ^ 2 = 4 * C := by
      rw [mul_pow, Real.sq_sqrt hC]
      ring
    linarith [hdiag b, hdiag (x i), neg_abs_le (M b (x i)), neg_abs_le (M (x i) b)]
  calc |F (Function.update x i b) - F x|
      ≤ (t : ℝ)⁻¹ * kernelNorm M (Pi.single b (1 : ℝ) - Pi.single (x i) (1 : ℝ)) := htri
    _ ≤ (t : ℝ)⁻¹ * (2 * Real.sqrt C) :=
        mul_le_mul_of_nonneg_left hquad (inv_nonneg.mpr ht_pos.le)
    _ = 2 * Real.sqrt C / (t : ℝ) := by ring

private lemma integral_kernelNormSq_empirical_le {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {M : Matrix S S ℝ} (hM : M.PosSemidef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    {ν : Measure S} [IsProbabilityMeasure ν] {pStar : S → ℝ}
    (hpStar : ∀ s, ν.real {s} = pStar s) {t : ℕ} (ht : 0 < t) :
    let π := Measure.pi (fun _ : Fin t ↦ ν)
    let ph : (Fin t → S) → S → ℝ :=
      fun y s ↦ (t : ℝ)⁻¹ * ∑ k : Fin t, if y k = s then (1 : ℝ) else 0
    ∫ y, kernelNormSq M (ph y - pStar) ∂π ≤ C / (t : ℝ) := by
  intro π ph
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
  have hp_nonneg : ∀ s, 0 ≤ pStar s := fun s ↦ hpStar s ▸ measureReal_nonneg
  have hp_sum : ∑ s : S, pStar s = 1 := by
    have heq : ∑ s : S, ν.real {s} = ν.real (⋃ b ∈ (Finset.univ : Finset S), ({b} : Set S)) :=
      (measureReal_biUnion_finset (fun s _ t _ hst ↦ Set.disjoint_singleton.mpr hst)
        (fun s _ ↦ measurableSet_singleton s)).symm
    have hunion : (⋃ b ∈ (Finset.univ : Finset S), ({b} : Set S)) = Set.univ := by
      ext x; simp
    simp_rw [← hpStar]
    rw [heq, hunion, probReal_univ]
  have h_eval_meas : ∀ k : Fin t, Measurable (fun y : Fin t → S ↦ y k) :=
    fun k ↦ measurable_pi_apply k
  have h_ind_meas : ∀ (k : Fin t) (s : S),
      Measurable (fun y : Fin t → S ↦ (if y k = s then (1 : ℝ) else 0) - pStar s) :=
    fun k s ↦ (Measurable.ite ((h_eval_meas k) (measurableSet_singleton s))
      measurable_const measurable_const).sub measurable_const
  have h_ind_int : ∀ (k : Fin t) (s : S),
      Integrable (fun y : Fin t → S ↦ (if y k = s then (1 : ℝ) else 0) - pStar s) π :=
    fun k s ↦ (integrable_const (1 + |pStar s|)).mono'
      (h_ind_meas k s).aestronglyMeasurable (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        split_ifs <;> norm_num)
  have h_coord_law : ∀ (k : Fin t) (s : S),
      π.real {y : Fin t → S | y k = s} = pStar s := fun k s ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin t ↦ ν) k
    have hpre : ({y : Fin t → S | y k = s} : Set (Fin t → S)) = (fun y ↦ y k) ⁻¹' {s} := by rfl
    rw [hpre, measureReal_def, hmp.measure_preimage (measurableSet_singleton s).nullMeasurableSet,
      ← measureReal_def, hpStar s]
  have h_mean_zero : ∀ (k : Fin t) (s : S),
      ∫ y : Fin t → S, ((if y k = s then (1 : ℝ) else 0) - pStar s) ∂π = 0 := by
    intro k s
    have h1 : Integrable (fun y : Fin t → S ↦ if y k = s then (1 : ℝ) else 0) π :=
      Integrable.of_mem_Icc 0 1
        ((Measurable.ite ((h_eval_meas k) (measurableSet_singleton s))
          measurable_const measurable_const).aemeasurable)
        (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
    rw [integral_sub h1 (integrable_const _)]
    have hind : (fun y : Fin t → S ↦ if y k = s then (1 : ℝ) else 0) =
        ((fun y : Fin t → S ↦ y k) ⁻¹' {s}).indicator 1 := by
      ext y; by_cases hy : y k = s <;> simp [hy]
    rw [hind, integral_indicator_one ((h_eval_meas k) (measurableSet_singleton s)),
      show ((fun y : Fin t → S ↦ y k) ⁻¹' {s}) = {y : Fin t → S | y k = s} from rfl,
      h_coord_law k s, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have h_indep : iIndepFun (fun k (y : Fin t → S) ↦ y k) π :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have h_cov : ∀ (k l : Fin t) (s s' : S),
      ∫ y : Fin t → S,
        ((if y k = s then (1 : ℝ) else 0) - pStar s) *
          ((if y l = s' then (1 : ℝ) else 0) - pStar s') ∂π =
        if k = l then (if s = s' then pStar s else 0) - pStar s * pStar s' else 0 := by
    intro k l s s'
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte]
      have hsub_mul : (fun y : Fin t → S ↦
          ((if y k = s then (1 : ℝ) else 0) - pStar s) *
            ((if y k = s' then (1 : ℝ) else 0) - pStar s')) =
          fun y ↦
            (if y k = s ∧ y k = s' then (1 : ℝ) else 0) -
              pStar s' * (if y k = s then (1 : ℝ) else 0) -
              pStar s * (if y k = s' then (1 : ℝ) else 0) +
              pStar s * pStar s' := by
        ext y
        have hind_mul :
            (if y k = s then (1 : ℝ) else 0) * (if y k = s' then (1 : ℝ) else 0) =
              if y k = s ∧ y k = s' then (1 : ℝ) else 0 := by
          by_cases h1 : y k = s <;> by_cases h2 : y k = s' <;> simp [h1, h2]
        linarith [hind_mul]
      have h_int_pair :
          Integrable (fun y : Fin t → S ↦ if y k = s ∧ y k = s' then (1 : ℝ) else 0) π :=
        Integrable.of_mem_Icc 0 1
          ((Measurable.ite (((h_eval_meas k) (measurableSet_singleton s)).inter
            ((h_eval_meas k) (measurableSet_singleton s')))
            measurable_const measurable_const).aemeasurable)
          (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
      have h_int_s : Integrable (fun y : Fin t → S ↦ if y k = s then (1 : ℝ) else 0) π :=
        Integrable.of_mem_Icc 0 1
          ((Measurable.ite ((h_eval_meas k) (measurableSet_singleton s))
            measurable_const measurable_const).aemeasurable)
          (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
      have h_int_s' : Integrable (fun y : Fin t → S ↦ if y k = s' then (1 : ℝ) else 0) π :=
        Integrable.of_mem_Icc 0 1
          ((Measurable.ite ((h_eval_meas k) (measurableSet_singleton s'))
            measurable_const measurable_const).aemeasurable)
          (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
      have h_int_sub1 : Integrable (fun y : Fin t → S ↦
          (if y k = s ∧ y k = s' then (1 : ℝ) else 0) -
            pStar s' * (if y k = s then (1 : ℝ) else 0)) π :=
        h_int_pair.sub (h_int_s.const_mul (pStar s'))
      have h_int_lhs : Integrable (fun y : Fin t → S ↦
          ((if y k = s ∧ y k = s' then (1 : ℝ) else 0) -
            pStar s' * (if y k = s then (1 : ℝ) else 0)) -
            pStar s * (if y k = s' then (1 : ℝ) else 0)) π :=
        h_int_sub1.sub (h_int_s'.const_mul (pStar s))
      have h_eq1 : (∫ y : Fin t → S,
          (((if y k = s ∧ y k = s' then (1 : ℝ) else 0) -
            pStar s' * (if y k = s then (1 : ℝ) else 0)) -
            pStar s * (if y k = s' then (1 : ℝ) else 0)) +
            pStar s * pStar s' ∂π) =
          (∫ y : Fin t → S,
            ((if y k = s ∧ y k = s' then (1 : ℝ) else 0) -
              pStar s' * (if y k = s then (1 : ℝ) else 0)) -
              pStar s * (if y k = s' then (1 : ℝ) else 0) ∂π) +
            ∫ _ : Fin t → S, pStar s * pStar s' ∂π :=
        integral_add h_int_lhs (integrable_const (pStar s * pStar s'))
      have h_eq2 : (∫ y : Fin t → S,
            ((if y k = s ∧ y k = s' then (1 : ℝ) else 0) -
              pStar s' * (if y k = s then (1 : ℝ) else 0)) -
              pStar s * (if y k = s' then (1 : ℝ) else 0) ∂π) =
          (∫ y : Fin t → S,
              (if y k = s ∧ y k = s' then (1 : ℝ) else 0) -
                pStar s' * (if y k = s then (1 : ℝ) else 0) ∂π) -
            ∫ y : Fin t → S, pStar s * (if y k = s' then (1 : ℝ) else 0) ∂π :=
        integral_sub h_int_sub1 (h_int_s'.const_mul (pStar s))
      have h_eq3 : (∫ y : Fin t → S,
              (if y k = s ∧ y k = s' then (1 : ℝ) else 0) -
                pStar s' * (if y k = s then (1 : ℝ) else 0) ∂π) =
          (∫ y : Fin t → S, if y k = s ∧ y k = s' then (1 : ℝ) else 0 ∂π) -
            ∫ y : Fin t → S, pStar s' * (if y k = s then (1 : ℝ) else 0) ∂π :=
        integral_sub h_int_pair (h_int_s.const_mul (pStar s'))
      have hs_int : (∫ y : Fin t → S, if y k = s then (1 : ℝ) else 0 ∂π) = pStar s := by
        have hind : (fun y : Fin t → S ↦ if y k = s then (1 : ℝ) else 0) =
            ((fun y : Fin t → S ↦ y k) ⁻¹' {s}).indicator 1 := by
          ext y; by_cases hy : y k = s <;> simp [hy]
        rw [hind, integral_indicator_one ((h_eval_meas k) (measurableSet_singleton s)),
          show ((fun y : Fin t → S ↦ y k) ⁻¹' {s}) = {y : Fin t → S | y k = s} from rfl,
          h_coord_law k s]
      have hs'_int : (∫ y : Fin t → S, if y k = s' then (1 : ℝ) else 0 ∂π) = pStar s' := by
        have hind : (fun y : Fin t → S ↦ if y k = s' then (1 : ℝ) else 0) =
            ((fun y : Fin t → S ↦ y k) ⁻¹' {s'}).indicator 1 := by
          ext y; by_cases hy : y k = s' <;> simp [hy]
        rw [hind, integral_indicator_one ((h_eval_meas k) (measurableSet_singleton s')),
          show ((fun y : Fin t → S ↦ y k) ⁻¹' {s'}) = {y : Fin t → S | y k = s'} from rfl,
          h_coord_law k s']
      have hpair_int : (∫ y : Fin t → S, if y k = s ∧ y k = s' then (1 : ℝ) else 0 ∂π) =
          if s = s' then pStar s else 0 := by
        by_cases hss' : s = s'
        · subst hss'
          simpa using hs_int
        · have hzero : (fun y : Fin t → S ↦ if y k = s ∧ y k = s' then (1 : ℝ) else 0) = 0 := by
            ext y
            simp only [Pi.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
            intro h1 h2
            exact hss' (h1.symm.trans h2)
          simp [hss', hzero]
      rw [hsub_mul, h_eq1, h_eq2, h_eq3, integral_const_mul, integral_const_mul,
        hpair_int, hs_int, hs'_int, integral_const, probReal_univ, smul_eq_mul, one_mul]
      ring
    · simp only [hkl, ↓reduceIte]
      have hm_fin : ∀ g : S → ℝ, Measurable g := fun g U _ ↦ (Set.toFinite (g ⁻¹' U)).measurableSet
      have h_pair : IndepFun
          (fun y : Fin t → S ↦ (if y k = s then (1 : ℝ) else 0) - pStar s)
          (fun y : Fin t → S ↦ (if y l = s' then (1 : ℝ) else 0) - pStar s') π :=
        (h_indep.indepFun hkl).comp
          (hm_fin fun x : S ↦ (if x = s then (1 : ℝ) else 0) - pStar s)
          (hm_fin fun x : S ↦ (if x = s' then (1 : ℝ) else 0) - pStar s')
      have h_prod := h_pair.integral_mul_eq_mul_integral
        (h_ind_int k s).aestronglyMeasurable (h_ind_int l s').aestronglyMeasurable
      change (∫ y : Fin t → S,
        ((fun y : Fin t → S ↦ (if y k = s then (1 : ℝ) else 0) - pStar s) *
          (fun y : Fin t → S ↦ (if y l = s' then (1 : ℝ) else 0) - pStar s')) y ∂π) = 0
      rw [h_prod, h_mean_zero k s, zero_mul]
  have h_ph_sub : ∀ (y : Fin t → S) (s : S),
      ph y s - pStar s =
        (t : ℝ)⁻¹ * ∑ k : Fin t, ((if y k = s then (1 : ℝ) else 0) - pStar s) := by
    intro y s
    simp only [ph, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
    rw [← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul]
  have h_pair_int : ∀ (k l : Fin t) (s s' : S),
      Integrable (fun y : Fin t → S ↦
        ((if y k = s then (1 : ℝ) else 0) - pStar s) *
          ((if y l = s' then (1 : ℝ) else 0) - pStar s')) π :=
    fun k l s s' ↦ (integrable_const ((1 + |pStar s|) * (1 + |pStar s'|))).mono'
      ((h_ind_meas k s).mul (h_ind_meas l s')).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
        · exact (abs_sub _ _).trans (add_le_add (by split_ifs <;> norm_num) le_rfl)
        · exact (abs_sub _ _).trans (add_le_add (by split_ifs <;> norm_num) le_rfl))
  have h_ss'_int : ∀ s s' : S,
      Integrable (fun y : Fin t → S ↦ M s s' * (ph y s - pStar s) * (ph y s' - pStar s')) π := by
    intro s s'
    have hmeas : Measurable (fun y : Fin t → S ↦
        M s s' * (ph y s - pStar s) * (ph y s' - pStar s')) := by
      have hm1 : Measurable (fun y : Fin t → S ↦ ph y s - pStar s) := by
        simp_rw [h_ph_sub]
        exact measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ h_ind_meas k s)
      have hm2 : Measurable (fun y : Fin t → S ↦ ph y s' - pStar s') := by
        simp_rw [h_ph_sub]
        exact measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ h_ind_meas k s')
      exact (measurable_const.mul hm1).mul hm2
    refine (integrable_const (|M s s'| * 1 * 1)).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hb1 : |ph y s - pStar s| ≤ 1 := by
      have h0 : 0 ≤ ph y s := by
        dsimp only [ph]
        exact mul_nonneg (inv_nonneg.mpr ht_pos.le)
          (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
      have h1 : ph y s ≤ 1 := by
        dsimp only [ph]
        rw [inv_mul_le_iff₀ ht_pos, mul_one]
        exact (Finset.sum_le_sum fun k _ ↦
          (by split_ifs <;> norm_num : (if y k = s then (1 : ℝ) else 0) ≤ 1)).trans_eq (by simp)
      have hp1 : pStar s ≤ 1 := by
        rw [← hp_sum]
        exact Finset.single_le_sum (fun u _ ↦ hp_nonneg u) (Finset.mem_univ s)
      exact abs_le.mpr ⟨by linarith [hp_nonneg s], by linarith [hp_nonneg s]⟩
    have hb2 : |ph y s' - pStar s'| ≤ 1 := by
      have h0 : 0 ≤ ph y s' := by
        dsimp only [ph]
        exact mul_nonneg (inv_nonneg.mpr ht_pos.le)
          (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
      have h1 : ph y s' ≤ 1 := by
        dsimp only [ph]
        rw [inv_mul_le_iff₀ ht_pos, mul_one]
        exact (Finset.sum_le_sum fun k _ ↦
          (by split_ifs <;> norm_num : (if y k = s' then (1 : ℝ) else 0) ≤ 1)).trans_eq (by simp)
      have hp1 : pStar s' ≤ 1 := by
        rw [← hp_sum]
        exact Finset.single_le_sum (fun u _ ↦ hp_nonneg u) (Finset.mem_univ s')
      exact abs_le.mpr ⟨by linarith [hp_nonneg s'], by linarith [hp_nonneg s']⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb1 (abs_nonneg _)) hb2 (abs_nonneg _)
      (by positivity)
  have h_quad_eq : ∀ y : Fin t → S, kernelNormSq M (ph y - pStar) =
      ∑ s : S, ∑ s' : S, M s s' * (ph y s - pStar s) * (ph y s' - pStar s') := fun y ↦ by
    simp only [kernelNormSq_def, dotProduct, mulVec, Pi.sub_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
  simp_rw [h_quad_eq]
  rw [integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun s' _ ↦ h_ss'_int s s']
  simp_rw [integral_finsetSum _ fun s' _ ↦ h_ss'_int _ s']
  have h_inner_eq : ∀ s s' : S,
      (∫ y : Fin t → S, M s s' * (ph y s - pStar s) * (ph y s' - pStar s') ∂π) =
        M s s' * ((t : ℝ)⁻¹ * ((if s = s' then pStar s else 0) - pStar s * pStar s')) := by
    intro s s'
    have hfun : (fun y : Fin t → S ↦ M s s' * (ph y s - pStar s) * (ph y s' - pStar s')) =
        fun y ↦ M s s' * ((t : ℝ)⁻¹ ^ 2) *
          ∑ k : Fin t, ∑ l : Fin t,
            ((if y k = s then (1 : ℝ) else 0) - pStar s) *
              ((if y l = s' then (1 : ℝ) else 0) - pStar s') := by
      ext y
      rw [h_ph_sub y s, h_ph_sub y s']
      calc M s s' * ((t : ℝ)⁻¹ * ∑ k : Fin t, ((if y k = s then (1 : ℝ) else 0) - pStar s)) *
            ((t : ℝ)⁻¹ * ∑ l : Fin t, ((if y l = s' then (1 : ℝ) else 0) - pStar s'))
          = M s s' * ((t : ℝ)⁻¹ ^ 2) *
              ((∑ k : Fin t, ((if y k = s then (1 : ℝ) else 0) - pStar s)) *
                (∑ l : Fin t, ((if y l = s' then (1 : ℝ) else 0) - pStar s'))) := by ring
        _ = M s s' * ((t : ℝ)⁻¹ ^ 2) *
              ∑ k : Fin t, ∑ l : Fin t,
                ((if y k = s then (1 : ℝ) else 0) - pStar s) *
                  ((if y l = s' then (1 : ℝ) else 0) - pStar s') := by
            rw [Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
    rw [hfun, integral_const_mul,
      integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ h_pair_int k l s s']
    simp_rw [integral_finsetSum _ fun l _ ↦ h_pair_int _ l s s']
    have hsum_cov :
        (∑ k : Fin t, ∑ l : Fin t,
          ∫ y : Fin t → S,
            ((if y k = s then (1 : ℝ) else 0) - pStar s) *
              ((if y l = s' then (1 : ℝ) else 0) - pStar s') ∂π) =
          (t : ℝ) * ((if s = s' then pStar s else 0) - pStar s * pStar s') := by
      have h1 : ∀ k : Fin t,
          (∑ l : Fin t,
            ∫ y : Fin t → S,
              ((if y k = s then (1 : ℝ) else 0) - pStar s) *
                ((if y l = s' then (1 : ℝ) else 0) - pStar s') ∂π) =
            (if s = s' then pStar s else 0) - pStar s * pStar s' := fun k ↦ by
        simp_rw [h_cov k _ s s']
        simp
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_cov]
    field_simp [ht_ne]
  simp_rw [h_inner_eq]
  have hfinal :
      (∑ s : S, ∑ s' : S,
        M s s' * ((t : ℝ)⁻¹ * ((if s = s' then pStar s else 0) - pStar s * pStar s'))) =
        (t : ℝ)⁻¹ * (∑ s : S, M s s * pStar s - pStar ⬝ᵥ (M *ᵥ pStar)) := by
    have hsplit : ∀ s : S,
        (∑ s' : S, M s s' * ((t : ℝ)⁻¹ * ((if s = s' then pStar s else 0) - pStar s * pStar s'))) =
          M s s * (t : ℝ)⁻¹ * pStar s -
            ∑ s' : S, M s s' * (t : ℝ)⁻¹ * (pStar s * pStar s') := by
      intro s
      have hsub_term : ∀ s' : S,
          M s s' * ((t : ℝ)⁻¹ * ((if s = s' then pStar s else 0) - pStar s * pStar s')) =
            M s s' * (t : ℝ)⁻¹ * (if s = s' then pStar s else 0) -
              M s s' * (t : ℝ)⁻¹ * (pStar s * pStar s') := fun s' ↦ by ring
      simp_rw [hsub_term, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single s (fun s' _ hne ↦ by simp [hne.symm]) (by simp)]
      simp
    simp_rw [hsplit, Finset.sum_sub_distrib]
    simp only [dotProduct, mulVec, mul_sub, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun s _ ↦ by ring
    · exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
  rw [hfinal]
  have hpsd_p : 0 ≤ pStar ⬝ᵥ (M *ᵥ pStar) := by simpa using hM.dotProduct_mulVec_nonneg pStar
  have hdiag_sum : ∑ s : S, M s s * pStar s ≤ C := by
    calc ∑ s : S, M s s * pStar s
        ≤ ∑ s : S, C * pStar s :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (hdiag s) (hp_nonneg s)
      _ = C := by rw [← Finset.mul_sum, hp_sum, mul_one]
  calc (t : ℝ)⁻¹ * (∑ s : S, M s s * pStar s - pStar ⬝ᵥ (M *ᵥ pStar))
      ≤ (t : ℝ)⁻¹ * (C - 0) :=
        mul_le_mul_of_nonneg_left (sub_le_sub hdiag_sum hpsd_p) (inv_nonneg.mpr ht_pos.le)
    _ = C / (t : ℝ) := by ring

/-- **Kirschner et al. (2020) finite-sample kernel containment guarantee (Section 2.2)**:
for a positive semidefinite kernel matrix `M` with `∀ s, M s s ≤ C` and an i.i.d. sequence
`X : ℕ → Ω → S` with marginal distribution `pStar ∈ probSimplex S`,
`1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ kernelAmbiguitySetSeq M C X δ t ω}` for every `t ≥ 1`
and `0 < δ < 1`. -/
theorem kernelAmbiguitySetSeq_containment {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Matrix S S ℝ} (hM : M.PosSemidef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    {X : ℕ → Ω → S} (hX : ∀ k, Measurable (X k)) (h_indep : iIndepFun X μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | X k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {t : ℕ} (ht : 1 ≤ t) :
    1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ kernelAmbiguitySetSeq M C X δ t ω} := by
  have ht0 : t ≠ 0 := by omega
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
  have hS_ne : Nonempty S := nonempty_of_mem_probSimplex hpStar
  let s₀ : S := Classical.arbitrary S
  have hC : 0 ≤ C := hM.diag_nonneg.trans (hdiag s₀)
  have hd0 : 0 < deltaSeq δ t := deltaSeq_pos hδ0 ht
  have hd1 : deltaSeq δ t ≤ 1 := (deltaSeq_lt_one hδ1 ht).le
  rcases hC.eq_or_lt with rfl | hC_pos
  · have hM0 : M = 0 := by
      ext i j
      exact abs_nonpos_iff.mp (abs_entry_le_of_posSemidef hM hdiag i j)
    have hall : {ω | pStar ∈ kernelAmbiguitySetSeq M 0 X δ t ω} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [kernelAmbiguitySetSeq_def]
      split_ifs with hzero
      · exact absurd hzero ht0
      rw [mem_kernelAmbiguitySet_iff]
      refine ⟨hpStar, ?_⟩
      simp [hM0, kernelNorm_def, kernelNormSq_def, kernelRadius_nonneg]
    rw [hall, probReal_univ]
    linarith
  · classical
    have h_indep_fin : iIndepFun (fun k : Fin t ↦ X k) μ := h_indep.precomp Fin.val_injective
    let k₀ : Fin t := ⟨0, ht⟩
    let ν : Measure S := μ.map (X k₀)
    have hν_prob : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.map_apply (hX k₀) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hν_law : ∀ s : S, ν.real {s} = pStar s := fun s ↦ by
      dsimp only [ν]
      rw [measureReal_def, Measure.map_apply (hX k₀) (measurableSet_singleton s),
        ← measureReal_def]
      exact hlaw k₀ s
    have hmap_k : ∀ k : Fin t, μ.map (X k) = ν := fun k ↦ by
      refine Measure.ext fun U _ ↦ ?_
      have hU_fin : U = ⋃ s ∈ (Finset.univ.filter (fun s ↦ s ∈ U)), ({s} : Set S) := by
        ext s; simp
      have hdisj : Set.Pairwise (↑(Finset.univ.filter (fun s ↦ s ∈ U)) : Set S)
          (fun a b ↦ Disjoint ({a} : Set S) {b}) := fun a _ b _ hab ↦
        Set.disjoint_singleton.mpr hab
      have hU1 : (μ.map (X k)) U =
          ∑ s ∈ Finset.univ.filter (fun s ↦ s ∈ U), (μ.map (X k)) {s} := by
        conv_lhs => rw [hU_fin]
        exact measure_biUnion_finset hdisj fun s _ ↦ measurableSet_singleton s
      have hU2 : ν U = ∑ s ∈ Finset.univ.filter (fun s ↦ s ∈ U), ν {s} := by
        conv_lhs => rw [hU_fin]
        exact measure_biUnion_finset hdisj fun s _ ↦ measurableSet_singleton s
      rw [hU1, hU2]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Measure.map_apply (hX k) (measurableSet_singleton s),
        Measure.map_apply (hX k₀) (measurableSet_singleton s)]
      have heq : μ.real {ω | X k ω = s} = μ.real {ω | X k₀ ω = s} := by
        rw [hlaw k s, hlaw k₀ s]
      have hm1 : μ ((X k) ⁻¹' {s}) ≠ ⊤ := measure_ne_top μ _
      have hm2 : μ ((X k₀) ⁻¹' {s}) ≠ ⊤ := measure_ne_top μ _
      rw [← ENNReal.ofReal_toReal hm1, ← ENNReal.ofReal_toReal hm2,
        ← measureReal_def, ← measureReal_def]
      congr 1
    let π : Measure (Fin t → S) := Measure.pi (fun _ : Fin t ↦ ν)
    let φ : Ω → Fin t → S := fun ω k ↦ X k ω
    have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun k ↦ hX k
    have h_map_eq : μ.map φ = π := by
      rw [iIndepFun.map_fun_eq_pi_map (f := fun k : Fin t ↦ X k)
        (fun k ↦ (hX k).aemeasurable) h_indep_fin]
      congr 1
      funext k
      exact hmap_k k
    let ph : (Fin t → S) → S → ℝ :=
      fun y s ↦ (t : ℝ)⁻¹ * ∑ k : Fin t, if y k = s then (1 : ℝ) else 0
    let F : (Fin t → S) → ℝ := fun y ↦ kernelNorm M (ph y - pStar)
    have hph_meas : Measurable ph := measurable_pi_iff.mpr fun s ↦
      measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
        Measurable.ite ((measurable_pi_apply k (measurableSet_singleton s) :
          MeasurableSet ((fun y : Fin t → S ↦ y k) ⁻¹' {s})))
          measurable_const measurable_const)
    have hF_meas : Measurable F := (continuous_kernelNorm M).measurable.comp
      (measurable_pi_iff.mpr fun s ↦ ((measurable_pi_apply s).comp hph_meas).sub measurable_const)
    have hF_subG := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences_fin
      (fun _ : Fin t ↦ ν) F hF_meas (2 * Real.sqrt C / (t : ℝ))
      (fun x i b ↦ empiricalSampleNorm_bounded_diff hM hdiag pStar ht x i b)
    have hEF_sq : ∫ y, F y ^ 2 ∂π ≤ C / (t : ℝ) := by
      have heq : (fun y ↦ F y ^ 2) = fun y ↦ kernelNormSq M (ph y - pStar) := by
        ext y; exact kernelNorm_sq hM _
      rw [heq]
      exact integral_kernelNormSq_empirical_le hM hdiag hν_law ht
    have hF_memL2 : MemLp F 2 π := by
      have hbd : ∀ y : Fin t → S, ‖F y‖ ≤ 2 * Real.sqrt C + kernelNorm M pStar := fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (kernelNorm_nonneg M _)]
        have htri := kernelNorm_add_le hM (ph y) (-pStar)
        have hph_bd : kernelNorm M (ph y) ≤ Real.sqrt C := by
          rw [kernelNorm_def]
          refine Real.sqrt_le_sqrt ?_
          have h_ph_nn : ∀ s, 0 ≤ ph y s := fun s ↦ mul_nonneg (inv_nonneg.mpr ht_pos.le)
            (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
          have h_ph_sum : ∑ s : S, ph y s = 1 := by
            simp only [ph, ← Finset.mul_sum]
            rw [Finset.sum_comm]
            simp [ht_ne]
          calc ph y ⬝ᵥ (M *ᵥ ph y)
              = ∑ s : S, ∑ s' : S, ph y s * (M s s' * ph y s') := by
                simp only [dotProduct, mulVec, Finset.mul_sum]
            _ ≤ ∑ s : S, ∑ s' : S, ph y s * (C * ph y s') := by
                refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun s' _ ↦
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                    ((le_abs_self _).trans (abs_entry_le_of_posSemidef hM hdiag s s'))
                    (h_ph_nn s')) (h_ph_nn s)
            _ = C * (∑ s : S, ph y s) * (∑ s' : S, ph y s') := by
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
                ring
            _ = C := by rw [h_ph_sum]; ring
        have hsub : ph y - pStar = ph y + (-pStar) := sub_eq_add_neg _ _
        rw [hsub]
        calc kernelNorm M (ph y + -pStar)
            ≤ kernelNorm M (ph y) + kernelNorm M (-pStar) := htri
          _ = kernelNorm M (ph y) + kernelNorm M pStar := by rw [kernelNorm_neg]
          _ ≤ Real.sqrt C + kernelNorm M pStar := add_le_add hph_bd le_rfl
          _ ≤ 2 * Real.sqrt C + kernelNorm M pStar := by linarith [Real.sqrt_nonneg C]
      exact MemLp.of_bound hF_meas.aestronglyMeasurable _ (ae_of_all _ hbd)
    have hEF_le : ∫ y, F y ∂π ≤ Real.sqrt C / Real.sqrt t := by
      have hj : (∫ y, F y ∂π) ^ 2 ≤ ∫ y, F y ^ 2 ∂π := by
        have hvar := variance_nonneg F π
        rw [variance_eq_sub hF_memL2] at hvar
        simpa [Pi.pow_apply, sub_nonneg] using hvar
      have hr : Real.sqrt (∫ y, F y ^ 2 ∂π) ≤ Real.sqrt (C / (t : ℝ)) :=
        Real.sqrt_le_sqrt hEF_sq
      have hsqrt_le : ∫ y, F y ∂π ≤ Real.sqrt (∫ y, F y ^ 2 ∂π) :=
        Real.le_sqrt_of_sq_le hj
      exact (hsqrt_le.trans hr).trans_eq (Real.sqrt_div hC (t : ℝ))
    let ε : ℝ := (Real.sqrt C / Real.sqrt t) * Real.sqrt (2 * Real.log (1 / deltaSeq δ t))
    have hlog_nn : 0 ≤ Real.log (1 / deltaSeq δ t) := Real.log_nonneg (one_le_one_div hd0 hd1)
    have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
    have htail := hF_subG.measure_ge_le hε_nn
    have hc_proxy :
        (((t : ℝ≥0) * ((2 * Real.sqrt C / (t : ℝ)).toNNReal / 2) ^ 2 : ℝ≥0) : ℝ) = C / (t : ℝ) := by
      have hnn : 0 ≤ 2 * Real.sqrt C / (t : ℝ) := by positivity
      simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div,
        NNReal.coe_ofNat, Real.coe_toNNReal _ hnn]
      rw [show 2 * Real.sqrt C / (t : ℝ) / 2 = Real.sqrt C / (t : ℝ) by ring, div_pow,
        Real.sq_sqrt hC]
      field_simp [ht_ne]
    have hexp_eq :
        Real.exp (-ε ^ 2 / (2 * (((t : ℝ≥0) * ((2 * Real.sqrt C / (t : ℝ)).toNNReal / 2) ^ 2 :
            ℝ≥0) : ℝ))) = deltaSeq δ t := by
      rw [hc_proxy]
      have hε_sq : ε ^ 2 = (C / (t : ℝ)) * (2 * Real.log (1 / deltaSeq δ t)) := by
        dsimp only [ε]
        rw [mul_pow, div_pow, Real.sq_sqrt hC, Real.sq_sqrt ht_pos.le,
          Real.sq_sqrt (by positivity)]
      rw [hε_sq]
      have hCt : C / (t : ℝ) ≠ 0 := (div_pos hC_pos ht_pos).ne'
      have harg : -(C / (t : ℝ) * (2 * Real.log (1 / deltaSeq δ t))) / (2 * (C / (t : ℝ))) =
          Real.log (deltaSeq δ t) := by
        rw [one_div, Real.log_inv]
        field_simp [hCt]
      rw [harg, Real.exp_log hd0]
    rw [hexp_eq] at htail
    have h_bad_sub : {ω : Ω | pStar ∉ kernelAmbiguitySetSeq M C X δ t ω} ⊆
        φ ⁻¹' {y : Fin t → S | ε ≤ F y - ∫ z, F z ∂π} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hω ⊢
      change pStar ∉ kernelAmbiguitySetSeq M C X δ t ω at hω
      rw [kernelAmbiguitySetSeq_def] at hω
      split_ifs at hω with hzero
      · exact absurd hzero ht0
      have hnot : ¬ (pStar ∈ probSimplex S ∧
          kernelNorm M (pStar - empiricalDist X t ω) ≤ kernelRadius C t (deltaSeq δ t)) :=
        fun h ↦ hω h
      have hFω : F (φ ω) = kernelNorm M (pStar - empiricalDist X t ω) := by
        dsimp only [F, ph, φ]
        rw [kernelNorm_sub_comm]
        rfl
      have hnot_le : ¬ kernelNorm M (pStar - empiricalDist X t ω) ≤
          kernelRadius C t (deltaSeq δ t) := fun hle ↦ hnot ⟨hpStar, hle⟩
      have hgt := lt_of_not_ge hnot_le
      have hsum_le : (∫ z, F z ∂π) + ε ≤ kernelRadius C t (deltaSeq δ t) := by
        rw [kernelRadius_def]
        dsimp only [ε]
        nlinarith [div_nonneg (Real.sqrt_nonneg C) (Real.sqrt_nonneg t)]
      linarith
    have hmeas_bad :
        μ.real {ω : Ω | pStar ∉ kernelAmbiguitySetSeq M C X δ t ω} ≤
          π.real {y : Fin t → S | ε ≤ F y - ∫ z, F z ∂π} := by
      have h1 := measureReal_mono h_bad_sub (μ := μ)
      have hset_meas : MeasurableSet {y : Fin t → S | ε ≤ F y - ∫ z, F z ∂π} :=
        measurableSet_le measurable_const (hF_meas.sub measurable_const)
      have h2 : μ.real (φ ⁻¹' {y : Fin t → S | ε ≤ F y - ∫ z, F z ∂π}) =
          (μ.map φ).real {y : Fin t → S | ε ≤ F y - ∫ z, F z ∂π} := by
        change (μ (φ ⁻¹' {y : Fin t → S | ε ≤ F y - ∫ z, F z ∂π})).toReal =
          ((μ.map φ) {y : Fin t → S | ε ≤ F y - ∫ z, F z ∂π}).toReal
        rw [Measure.map_apply hφ_meas hset_meas]
      rw [h_map_eq] at h2
      exact h1.trans_eq h2
    have hcompl :
        {ω : Ω | pStar ∉ kernelAmbiguitySetSeq M C X δ t ω} =
          ({ω : Ω | pStar ∈ kernelAmbiguitySetSeq M C X δ t ω})ᶜ := by rfl
    have hbad_le :
        μ.real ({ω : Ω | pStar ∈ kernelAmbiguitySetSeq M C X δ t ω})ᶜ ≤ deltaSeq δ t := by
      rw [← hcompl]
      exact hmeas_bad.trans htail
    have huniv : (1 : ℝ) ≤ μ.real {ω | pStar ∈ kernelAmbiguitySetSeq M C X δ t ω} +
        μ.real ({ω | pStar ∈ kernelAmbiguitySetSeq M C X δ t ω})ᶜ := by
      rw [← probReal_univ (μ := μ),
        ← Set.union_compl_self {ω | pStar ∈ kernelAmbiguitySetSeq M C X δ t ω}]
      exact measureReal_union_le _ _
    linarith

end KernelAmbiguity

end Papers.arxiv_2304_05377

end
