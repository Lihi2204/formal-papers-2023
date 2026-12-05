module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Arndt, Josh Ascher, Kirk Pruhs, "An
   $O(\log n)$-Competitive Posted-Price Algorithm for Online Matching on the Line",
   arXiv:2310.12394, https://arxiv.org/abs/2310.12394. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Point Distributions, Neighbor Lookup, and Logarithmic Potential (`arXiv:2310.12394`)

Supporting probability, order, and potential-function machinery for the unconditional proof of
Lemma `lemma:EV_ideal` (`main.tex:587-589`) in `Papers.arxiv_2310_12394.Harmonic`.

## Main definitions

* `twoPointPMF`: two-outcome distribution placing probability `1 - p` on `a` and `p` on `b`.
* `leftNeighbor`, `rightNeighbor`: nearest available servers strictly to the left/right of `r`.
* `potF`: the concave logarithmic potential $f_M(x) = x \log(M/x)$.
* `sortedPot`, `insertSorted`: sorted-array potential and sorted insertion.

## Main results

* `sum_twoPointPMF_mul`, `mem_support_twoPointPMF`: expectation and support of `twoPointPMF`.
* `neighbors_adjacent_orderEmb`: left/right neighbors around `r ∉ A` are adjacent in `A`.
* `potF_mono`, `potF_subadd`, `potF_concave_step`, `potF_harmonic_drift`: analytical properties.
* `sortedPot_replace_le`, `sortedPot_erase_left_le`, `sortedPot_erase_right_of_le`,
  `sortedPot_erase_right_le`, `sortedPot_erase_left_of_ge`: Sub-step 1 and Sub-step 2 bounds.
-/

public section

namespace Papers.arxiv_2310_12394

open scoped ENNReal NNReal

/-! ### Two-point PMF helper -/

section TwoPointPMF

/-- Clamped probability weight in `[0, 1]` as an `ℝ≥0∞`. -/
private noncomputable def clampENN (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (min 1 p)

private theorem clampENN_le_one (p : ℝ) : clampENN p ≤ 1 := by
  unfold clampENN
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (min_le_left 1 p)

/-- Bernoulli distribution on `Bool` placing mass `clampENN p` on `true`. -/
private noncomputable def coinPMF (p : ℝ) : PMF Bool :=
  ⟨fun b ↦ if b then clampENN p else 1 - clampENN p, by
    simpa [Fintype.sum_bool, add_tsub_cancel_of_le (clampENN_le_one p)] using
      hasSum_fintype (fun b : Bool ↦ if b then clampENN p else 1 - clampENN p)⟩

/-- Two-point distribution placing weight `1 - clamp(p)` on `a` and `clamp(p)` on `b`. -/
public noncomputable def twoPointPMF {α : Type*} (a b : α) (p : ℝ) : PMF α :=
  (coinPMF p).map (fun c ↦ if c then b else a)

/-- Expectation of `f` under `twoPointPMF a b p` for `p ∈ [0, 1]`. -/
public theorem sum_twoPointPMF_mul {α : Type*} [Fintype α] (a b : α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : α → ℝ) :
    ∑ x : α, (twoPointPMF a b p x).toReal * f x = (1 - p) * f a + p * f b := by
  unfold twoPointPMF
  rw [Cslib.Probability.PMF.sum_map_mul, Fintype.sum_bool]
  have hcl : clampENN p = ENNReal.ofReal p := by
    simp [clampENN, min_eq_right hp1]
  have htrue : (coinPMF p true).toReal = p := by
    change (if true then clampENN p else 1 - clampENN p).toReal = p
    simp [hcl, ENNReal.toReal_ofReal hp0]
  have hfalse : (coinPMF p false).toReal = 1 - p := by
    change (if false then clampENN p else 1 - clampENN p).toReal = 1 - p
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ENNReal.toReal_sub_of_le (clampENN_le_one p) ENNReal.one_ne_top]
    simp [hcl, ENNReal.toReal_ofReal hp0]
  simp only [↓reduceIte, Bool.false_eq_true, htrue, hfalse]
  ring

/-- `twoPointPMF a b 0 = PMF.pure a`. -/
public theorem twoPointPMF_zero {α : Type*} (a b : α) :
    twoPointPMF a b 0 = PMF.pure a := by
  ext x
  unfold twoPointPMF
  rw [PMF.map_apply, PMF.pure_apply, tsum_bool]
  have hcl : clampENN 0 = 0 := by simp [clampENN]
  have ht : coinPMF 0 true = 0 := by
    change (if true then clampENN 0 else 1 - clampENN 0) = 0; simp [hcl]
  have hf : coinPMF 0 false = 1 := by
    change (if false then clampENN 0 else 1 - clampENN 0) = 1; simp [hcl]
  simp [ht, hf]

/-- `twoPointPMF a b 1 = PMF.pure b`. -/
public theorem twoPointPMF_one {α : Type*} (a b : α) :
    twoPointPMF a b 1 = PMF.pure b := by
  ext x
  unfold twoPointPMF
  rw [PMF.map_apply, PMF.pure_apply, tsum_bool]
  have hcl : clampENN 1 = 1 := by simp [clampENN]
  have ht : coinPMF 1 true = 1 := by
    change (if true then clampENN 1 else 1 - clampENN 1) = 1; simp [hcl]
  have hf : coinPMF 1 false = 0 := by
    change (if false then clampENN 1 else 1 - clampENN 1) = 0; simp [hcl]
  simp [ht, hf]

/-- Support of `twoPointPMF a b p` is contained in `{a, b}`. -/
public theorem mem_support_twoPointPMF {α : Type*} {a b x : α} {p : ℝ}
    (hx : x ∈ (twoPointPMF a b p).support) : x = a ∨ x = b := by
  unfold twoPointPMF at hx
  rw [PMF.mem_support_map_iff] at hx
  rcases hx with ⟨c, _, rfl⟩
  cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- When `a ≠ b` and `p ∈ [0, 1]`, the real probability mass of `twoPointPMF a b p` at `b`
is `p`. -/
public theorem twoPointPMF_apply_right {α : Type*} {a b : α} (hab : a ≠ b) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoPointPMF a b p b).toReal = p := by
  unfold twoPointPMF
  rw [PMF.map_apply, tsum_bool]
  have hcl : clampENN p = ENNReal.ofReal p := by simp [clampENN, min_eq_right hp1]
  have ht : coinPMF p true = ENNReal.ofReal p := by
    change (if true then clampENN p else 1 - clampENN p) = _; simp [hcl]
  simp [hab.symm, ht, ENNReal.toReal_ofReal hp0]

/-- When `a ≠ b` and `p ∈ [0, 1]`, the real probability mass of `twoPointPMF a b p` at `a` is
`1 - p`. -/
public theorem twoPointPMF_apply_left {α : Type*} {a b : α} (hab : a ≠ b) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoPointPMF a b p a).toReal = 1 - p := by
  unfold twoPointPMF
  rw [PMF.map_apply, tsum_bool]
  have hcl : clampENN p = ENNReal.ofReal p := by simp [clampENN, min_eq_right hp1]
  have hf : coinPMF p false = 1 - clampENN p := rfl
  simp only [↓reduceIte, Bool.false_eq_true, hab, add_zero, hf]
  rw [ENNReal.toReal_sub_of_le (clampENN_le_one p) ENNReal.one_ne_top]
  simp [hcl, ENNReal.toReal_ofReal hp0]

/-- Mass of `twoPointPMF a b p` at any point distinct from `a` and `b` is `0`. -/
public theorem twoPointPMF_apply_of_ne {α : Type*} {a b x : α} (hxa : x ≠ a) (hxb : x ≠ b)
    (p : ℝ) : twoPointPMF a b p x = 0 := by
  by_contra hne
  rcases mem_support_twoPointPMF ((PMF.mem_support_iff _ _).mpr hne) with rfl | rfl
  · exact hxa rfl
  · exact hxb rfl

/-- `twoPointPMF` on two identical points is `PMF.pure`. -/
public theorem twoPointPMF_self {α : Type*} (a : α) (p : ℝ) :
    twoPointPMF a a p = PMF.pure a := by
  ext x
  unfold twoPointPMF
  rw [PMF.map_apply, PMF.pure_apply, tsum_bool]
  by_cases hx : x = a
  · subst hx
    simp only [↓reduceIte, Bool.false_eq_true]
    have hsum := PMF.tsum_coe (coinPMF p)
    rwa [tsum_bool] at hsum
  · simp [hx]

/-- Mapping a function `f` over `twoPointPMF a b p` yields `twoPointPMF (f a) (f b) p`. -/
public theorem twoPointPMF_map {α β : Type*} (f : α → β) (a b : α) (p : ℝ) :
    PMF.map f (twoPointPMF a b p) = twoPointPMF (f a) (f b) p := by
  unfold twoPointPMF
  rw [PMF.map_comp]
  congr 1
  ext u
  cases u <;> rfl

end TwoPointPMF

/-! ### Left and right available neighbors -/

section Neighbors

variable {n : ℕ}

/-- Nearest server in `A` strictly to the left of `r`, if one exists. -/
public def leftNeighbor (A : Finset (Fin n)) (r : Fin n) : Option (Fin n) :=
  if h : (A.filter (· < r)).Nonempty then some ((A.filter (· < r)).max' h) else none

/-- Nearest server in `A` strictly to the right of `r`, if one exists. -/
public def rightNeighbor (A : Finset (Fin n)) (r : Fin n) : Option (Fin n) :=
  if h : (A.filter (r < ·)).Nonempty then some ((A.filter (r < ·)).min' h) else none

/-- Characterization of `leftNeighbor A r = some L`. -/
public theorem leftNeighbor_eq_some_iff {A : Finset (Fin n)} {r L : Fin n} :
    leftNeighbor A r = some L ↔ L ∈ A ∧ L < r ∧ ∀ a ∈ A, a < r → a ≤ L := by
  unfold leftNeighbor
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      have hmem := Finset.mem_filter.mp (Finset.max'_mem _ h)
      refine ⟨hmem.1, hmem.2, fun a ha har ↦ ?_⟩
      exact Finset.le_max' _ a (Finset.mem_filter.mpr ⟨ha, har⟩)
    · rintro ⟨hLA, hLr, hmax⟩
      apply le_antisymm
      · exact Finset.max'_le _ _ _ (fun a ha ↦
          hmax a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)
      · exact Finset.le_max' _ L (Finset.mem_filter.mpr ⟨hLA, hLr⟩)
  · simp only [false_iff]
    rintro ⟨hLA, hLr, _⟩
    exact h ⟨L, Finset.mem_filter.mpr ⟨hLA, hLr⟩⟩

/-- Characterization of `rightNeighbor A r = some R`. -/
public theorem rightNeighbor_eq_some_iff {A : Finset (Fin n)} {r R : Fin n} :
    rightNeighbor A r = some R ↔ R ∈ A ∧ r < R ∧ ∀ a ∈ A, r < a → R ≤ a := by
  unfold rightNeighbor
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      have hmem := Finset.mem_filter.mp (Finset.min'_mem _ h)
      refine ⟨hmem.1, hmem.2, fun a ha hra ↦ ?_⟩
      exact Finset.min'_le _ a (Finset.mem_filter.mpr ⟨ha, hra⟩)
    · rintro ⟨hRA, hrR, hmin⟩
      apply le_antisymm
      · exact Finset.min'_le _ R (Finset.mem_filter.mpr ⟨hRA, hrR⟩)
      · exact Finset.le_min' _ _ _ (fun a ha ↦
          hmin a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)
  · simp only [false_iff]
    rintro ⟨hRA, hrR, _⟩
    exact h ⟨R, Finset.mem_filter.mpr ⟨hRA, hrR⟩⟩

/-- Characterization of `leftNeighbor A r = none`. -/
public theorem leftNeighbor_eq_none_iff {A : Finset (Fin n)} {r : Fin n} :
    leftNeighbor A r = none ↔ ∀ a ∈ A, r ≤ a := by
  unfold leftNeighbor
  split_ifs with h
  · simp only [false_iff]
    rcases h with ⟨a, ha⟩
    intro hall
    exact not_lt.mpr (hall a (Finset.mem_filter.mp ha).1) (Finset.mem_filter.mp ha).2
  · simp only [true_iff]
    intro a ha
    by_contra hlt
    exact h ⟨a, Finset.mem_filter.mpr ⟨ha, lt_of_not_ge hlt⟩⟩

/-- Characterization of `rightNeighbor A r = none`. -/
public theorem rightNeighbor_eq_none_iff {A : Finset (Fin n)} {r : Fin n} :
    rightNeighbor A r = none ↔ ∀ a ∈ A, a ≤ r := by
  unfold rightNeighbor
  split_ifs with h
  · simp only [false_iff]
    rcases h with ⟨a, ha⟩
    intro hall
    exact not_lt.mpr (hall a (Finset.mem_filter.mp ha).1) (Finset.mem_filter.mp ha).2
  · simp only [true_iff]
    intro a ha
    by_contra hlt
    exact h ⟨a, Finset.mem_filter.mpr ⟨ha, lt_of_not_ge hlt⟩⟩

/-- If `r ∉ A` and `L, R` are the left and right neighbors of `r` in `A`, then `L` and `R` are
adjacent in the sorted enumeration `A.orderEmbOfFin hA`. -/
public theorem neighbors_adjacent_orderEmb {m : ℕ} {A : Finset (Fin n)} (hA : A.card = m + 1)
    {r L R : Fin n} (hr : r ∉ A)
    (hL : leftNeighbor A r = some L) (hR : rightNeighbor A r = some R) :
    ∃ i : ℕ, ∃ hi : i + 1 < m + 1,
      A.orderEmbOfFin hA ⟨i, Nat.lt_of_succ_lt hi⟩ = L ∧
      A.orderEmbOfFin hA ⟨i + 1, hi⟩ = R := by
  rcases leftNeighbor_eq_some_iff.mp hL with ⟨hLA, hLr, hLmax⟩
  rcases rightNeighbor_eq_some_iff.mp hR with ⟨hRA, hrR, hRmin⟩
  have hLm : L ∈ Set.range (A.orderEmbOfFin hA) := by rwa [Finset.range_orderEmbOfFin]
  have hRm : R ∈ Set.range (A.orderEmbOfFin hA) := by rwa [Finset.range_orderEmbOfFin]
  rcases hLm with ⟨iL, hiL⟩
  rcases hRm with ⟨iR, hiR⟩
  have hlt : iL < iR := by
    by_contra hge
    have hRL : R ≤ L := by
      rw [← hiL, ← hiR]
      exact (A.orderEmbOfFin hA).monotone (le_of_not_gt hge)
    exact absurd (lt_trans hLr hrR) (not_lt.mpr hRL)
  have hsucc : iL.1 + 1 = iR.1 := by
    by_contra hne
    have hmid_lt : iL.1 + 1 < m + 1 := by omega
    let mid : Fin (m + 1) := ⟨iL.1 + 1, hmid_lt⟩
    let a := A.orderEmbOfFin hA mid
    have haA : a ∈ A := Finset.orderEmbOfFin_mem A hA mid
    have hLa : L < a := by
      rw [← hiL]
      exact (A.orderEmbOfFin hA).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self iL.1))
    have haR : a < R := by
      rw [← hiR]
      exact (A.orderEmbOfFin hA).strictMono (Fin.mk_lt_mk.mpr (by omega))
    rcases lt_trichotomy a r with har | rfl | hra
    · exact not_lt.mpr (hLmax a haA har) hLa
    · exact hr haA
    · exact not_lt.mpr (hRmin a haA hra) haR
  refine ⟨iL.1, by omega, ?_, ?_⟩
  · simpa using hiL
  · have : (⟨iL.1 + 1, by omega⟩ : Fin (m + 1)) = iR := Fin.ext hsucc
    simpa [this] using hiR

/-- If `r ∉ A`, `leftNeighbor A r = none`, and `A.card = m + 1`, then `rightNeighbor A r` is the
first element of `A`. -/
public theorem rightNeighbor_eq_first_of_left_none {m : ℕ} {A : Finset (Fin n)}
    (hA : A.card = m + 1) {r : Fin n} (hr : r ∉ A) (hL : leftNeighbor A r = none) :
    rightNeighbor A r = some (A.orderEmbOfFin hA ⟨0, Nat.zero_lt_succ m⟩) := by
  have hall : ∀ a ∈ A, r ≤ a := leftNeighbor_eq_none_iff.mp hL
  rw [rightNeighbor_eq_some_iff]
  refine ⟨Finset.orderEmbOfFin_mem A hA _, ?_, ?_⟩
  · have hmem := Finset.orderEmbOfFin_mem A hA ⟨0, Nat.zero_lt_succ m⟩
    exact lt_of_le_of_ne (hall _ hmem) (fun heq ↦ hr (heq ▸ hmem))
  · intro a ha _
    have hmem : a ∈ Set.range (A.orderEmbOfFin hA) := by rwa [Finset.range_orderEmbOfFin]
    rcases hmem with ⟨k, rfl⟩
    exact (A.orderEmbOfFin hA).monotone (Fin.zero_le k)

/-- If `r ∉ A`, `rightNeighbor A r = none`, and `A.card = m + 1`, then `leftNeighbor A r` is the
last element of `A`. -/
public theorem leftNeighbor_eq_last_of_right_none {m : ℕ} {A : Finset (Fin n)}
    (hA : A.card = m + 1) {r : Fin n} (hr : r ∉ A) (hR : rightNeighbor A r = none) :
    leftNeighbor A r = some (A.orderEmbOfFin hA (Fin.last m)) := by
  have hall : ∀ a ∈ A, a ≤ r := rightNeighbor_eq_none_iff.mp hR
  rw [leftNeighbor_eq_some_iff]
  refine ⟨Finset.orderEmbOfFin_mem A hA _, ?_, ?_⟩
  · have hmem := Finset.orderEmbOfFin_mem A hA (Fin.last m)
    exact lt_of_le_of_ne (hall _ hmem) (fun heq ↦ hr (heq ▸ hmem))
  · intro a ha _
    have hmem : a ∈ Set.range (A.orderEmbOfFin hA) := by rwa [Finset.range_orderEmbOfFin]
    rcases hmem with ⟨k, rfl⟩
    exact (A.orderEmbOfFin hA).monotone (Fin.le_last k)

end Neighbors

/-! ### Concave Logarithmic Potential Function `potF` -/

section LogPotential

/-- Logarithmic potential function `f_M(x) = x * log (M / x)` (with `f_M(0) = 0`), written via
Mathlib's `Real.negMulLog` so concavity on `[0, ∞)` is immediate. -/
public noncomputable def potF (M x : ℝ) : ℝ :=
  x * Real.log M + Real.negMulLog x

/-- `potF M 0 = 0`. -/
@[simp] public theorem potF_zero (M : ℝ) : potF M 0 = 0 := by
  simp [potF, Real.negMulLog]

/-- Explicit formula `potF M x = x * log (M / x)` for `0 < x` and `0 < M`. -/
public theorem potF_eq_mul_log_div {M x : ℝ} (hM : 0 < M) (hx : 0 < x) :
    potF M x = x * Real.log (M / x) := by
  unfold potF Real.negMulLog
  rw [Real.log_div (ne_of_gt hM) (ne_of_gt hx)]
  ring

/-- Lower bound `x ≤ potF M x` when `0 ≤ x ≤ D` and `M = exp 1 * D`. -/
public theorem le_potF {D x : ℝ} (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    x ≤ potF (Real.exp 1 * D) x := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp
  · have hM : 0 < Real.exp 1 * D := mul_pos (Real.exp_pos 1) hD
    rw [potF_eq_mul_log_div hM hxpos]
    have hge : Real.exp 1 ≤ Real.exp 1 * D / x := by
      rw [le_div_iff₀ hxpos]
      nlinarith [Real.exp_pos 1]
    have hlog : 1 ≤ Real.log (Real.exp 1 * D / x) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 * D / x) := Real.log_le_log (Real.exp_pos 1) hge
    nlinarith

/-- Nonnegativity of `potF (exp 1 * D) x` on `[0, D]`. -/
public theorem potF_nonneg {D x : ℝ} (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    0 ≤ potF (Real.exp 1 * D) x :=
  le_trans hx0 (le_potF hD hx0 hxD)

/-- Monotonicity of `potF (exp 1 * D)` on `[0, D]`. -/
public theorem potF_mono {D x y : ℝ} (hD : 0 < D) (hx0 : 0 ≤ x) (hxy : x ≤ y) (hyD : y ≤ D) :
    potF (Real.exp 1 * D) x ≤ potF (Real.exp 1 * D) y := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · rw [potF_zero]
    exact potF_nonneg hD (le_trans le_rfl hxy) hyD
  · have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
    have hM : 0 < Real.exp 1 * D := mul_pos (Real.exp_pos 1) hD
    rw [potF_eq_mul_log_div hM hxpos, potF_eq_mul_log_div hM hypos]
    have hge : Real.exp 1 ≤ Real.exp 1 * D / y := by
      rw [le_div_iff₀ hypos]
      nlinarith [Real.exp_pos 1]
    have hlogM : 1 ≤ Real.log (Real.exp 1 * D / y) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 * D / y) := Real.log_le_log (Real.exp_pos 1) hge
    have hlog_yx : Real.log (y / x) ≤ y / x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hypos hxpos)
    have hx_log : x * Real.log (y / x) ≤ y - x := by
      have := mul_le_mul_of_nonneg_left hlog_yx (le_of_lt hxpos)
      have hmul : x * (y / x - 1) = y - x := by field_simp
      linarith
    have hident : Real.log (Real.exp 1 * D / x) =
        Real.log (Real.exp 1 * D / y) + Real.log (y / x) := by
      rw [← Real.log_mul (ne_of_gt (div_pos hM hypos)) (ne_of_gt (div_pos hypos hxpos))]
      congr 1
      field_simp
    rw [hident]
    nlinarith

/-- Subadditivity of `potF M` on `[0, ∞)` for `0 < M`. -/
public theorem potF_subadd {M x y : ℝ} (hM : 0 < M) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    potF M (x + y) ≤ potF M x + potF M y := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp
  · rcases eq_or_lt_of_le hy with rfl | hypos
    · simp
    · have hxy : 0 < x + y := add_pos hxpos hypos
      rw [potF_eq_mul_log_div hM hxy, potF_eq_mul_log_div hM hxpos, potF_eq_mul_log_div hM hypos]
      have h1 : Real.log (M / (x + y)) ≤ Real.log (M / x) :=
        Real.log_le_log (div_pos hM hxy)
          (div_le_div_of_nonneg_left (le_of_lt hM) hxpos (by linarith))
      have h2 : Real.log (M / (x + y)) ≤ Real.log (M / y) :=
        Real.log_le_log (div_pos hM hxy)
          (div_le_div_of_nonneg_left (le_of_lt hM) hypos (by linarith))
      nlinarith

/-- Diminishing increments (concavity) of `potF M`: for `0 ≤ u ≤ v` and `0 ≤ h`,
`potF M (v + h) - potF M v ≤ potF M (u + h) - potF M u`. -/
public theorem potF_concave_step (M : ℝ) {u v h : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hh : 0 ≤ h) :
    potF M (v + h) - potF M v ≤ potF M (u + h) - potF M u := by
  unfold potF
  suffices hmul :
      (u + h) * Real.log (u + h) + v * Real.log v ≤
        u * Real.log u + (v + h) * Real.log (v + h) by
    unfold Real.negMulLog
    linarith
  rcases eq_or_lt_of_le hh with rfl | hhpos
  · simp
  · have hden : 0 < (v - u) + h := by linarith
    let t : ℝ := h / ((v - u) + h)
    have ht0 : 0 ≤ t := div_nonneg (le_of_lt hhpos) (le_of_lt hden)
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hsum1 : (1 - t) + t = 1 := by ring
    have hsum2 : t + (1 - t) = 1 := by ring
    have hc1 := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr hu)
      (Set.mem_Ici.mpr (by linarith : 0 ≤ v + h)) h1t ht0 hsum1
    have hc2 := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr hu)
      (Set.mem_Ici.mpr (by linarith : 0 ≤ v + h)) ht0 h1t hsum2
    have heq1 : (1 - t) • u + t • (v + h) = u + h := by
      simp only [smul_eq_mul, t]
      field_simp [ne_of_gt hden]
      ring
    have heq2 : t • u + (1 - t) • (v + h) = v := by
      simp only [smul_eq_mul, t]
      field_simp [ne_of_gt hden]
      ring
    rw [heq1] at hc1
    rw [heq2] at hc2
    simp only [smul_eq_mul] at hc1 hc2
    linarith

/-- Linear upper bound `potF M z ≤ log (M / δ) * z` when `z = 0` or `δ ≤ z`. -/
public theorem potF_le_mul_log {M δ z : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    (hz : z = 0 ∨ δ ≤ z) : potF M z ≤ Real.log (M / δ) * z := by
  rcases hz with rfl | hδz
  · simp
  · have hzpos : 0 < z := lt_of_lt_of_le hδ hδz
    rw [potF_eq_mul_log_div hM hzpos]
    have hlog : Real.log (M / z) ≤ Real.log (M / δ) :=
      Real.log_le_log (div_pos hM hzpos) (div_le_div_of_nonneg_left (le_of_lt hM) hδ hδz)
    nlinarith

/-- Core Harmonic drift inequality: for `ℓ, d > 0`,
`(ℓ / (ℓ + d)) * potF M (ℓ + d) - potF M ℓ ≤ -(ℓ * d / (ℓ + d))`. -/
public theorem potF_harmonic_drift {M ℓ d : ℝ} (hM : 0 < M) (hℓ : 0 < ℓ) (hd : 0 < d) :
    (ℓ / (ℓ + d)) * potF M (ℓ + d) - potF M ℓ ≤ -(ℓ * d / (ℓ + d)) := by
  have hℓd : 0 < ℓ + d := add_pos hℓ hd
  rw [potF_eq_mul_log_div hM hℓd, potF_eq_mul_log_div hM hℓ]
  have h1 : (ℓ / (ℓ + d)) * ((ℓ + d) * Real.log (M / (ℓ + d))) - ℓ * Real.log (M / ℓ) =
      ℓ * Real.log (ℓ / (ℓ + d)) := by
    have hmul : (ℓ / (ℓ + d)) * ((ℓ + d) * Real.log (M / (ℓ + d))) =
        ℓ * Real.log (M / (ℓ + d)) := by field_simp
    rw [hmul, ← mul_sub, ← Real.log_div (ne_of_gt (div_pos hM hℓd)) (ne_of_gt (div_pos hM hℓ))]
    congr 2
    field_simp
  rw [h1]
  have hlog : Real.log (ℓ / (ℓ + d)) ≤ ℓ / (ℓ + d) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hℓ hℓd)
  have hsub : ℓ / (ℓ + d) - 1 = -(d / (ℓ + d)) := by field_simp; ring
  rw [hsub] at hlog
  have := mul_le_mul_of_nonneg_left hlog (le_of_lt hℓ)
  have hmul2 : ℓ * -(d / (ℓ + d)) = -(ℓ * d / (ℓ + d)) := by ring
  linarith

end LogPotential

/-! ### Sorted-Array Potential Steps (Sub-step 1 & Sub-step 2) -/

section SortedPotential

/-- Potential of two equal-length sorted arrays `a, o : Fin k → ℝ`. -/
@[expose] public noncomputable def sortedPot (M : ℝ) {k : ℕ} (a o : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, potF M |a j - o j|

/-- Expansion of `sortedPot` as the coordinate-wise sum of `potF`. -/
public theorem sortedPot_eq_sum (M : ℝ) {k : ℕ} (a o : Fin k → ℝ) :
    sortedPot M a o = ∑ j : Fin k, potF M |a j - o j| := rfl

/-- Insert a real value `x` into a monotone array `f : Fin m → ℝ` in sorted order. -/
public noncomputable def insertSorted {m : ℕ} (f : Fin m → ℝ) (x : ℝ) : Fin (m + 1) → ℝ :=
  let v := (Finset.univ.filter (fun j : Fin m ↦ f j < x)).card
  fun k ↦
    if hlt : k.1 < v then
      f ⟨k.1, by
        have hv : v ≤ m := (Finset.card_le_univ _).trans (by simp)
        omega⟩
    else if heq : k.1 = v then
      x
    else
      f ⟨k.1 - 1, by omega⟩

/-- Position of `x` in `insertSorted f x`, monotonicity, and deletion recovery. -/
public theorem insertSorted_spec {m : ℕ} {f : Fin m → ℝ} (hf : Monotone f) (x : ℝ) :
    ∃ v : Fin (m + 1),
      Monotone (insertSorted f x) ∧
      insertSorted f x v = x ∧
      (∀ k : Fin m, insertSorted f x (v.succAbove k) = f k) := by
  let s : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ f j < x)
  have hv_le : s.card ≤ m := by
    calc s.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ s
      _ = m := Fintype.card_fin m
  let v : Fin (m + 1) := ⟨s.card, Nat.lt_succ_of_le hv_le⟩
  have hlt_iff : ∀ j : Fin m, j.1 < s.card ↔ f j < x := by
    intro j
    constructor
    · intro hj
      by_contra hge
      push Not at hge
      have hsub : s ⊆ Finset.Iio j := by
        intro a ha
        rw [Finset.mem_Iio]
        by_contra hja
        push Not at hja
        have : x ≤ f a := le_trans hge (hf hja)
        linarith [(Finset.mem_filter.mp ha).2]
      have hle := Finset.card_le_card hsub
      rw [Fin.card_Iio] at hle
      omega
    · intro hfx
      have hsub : Finset.Iic j ⊆ s := by
        intro a ha
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ a, lt_of_le_of_lt (hf (Finset.mem_Iic.mp ha)) hfx⟩
      have hle := Finset.card_le_card hsub
      rw [Fin.card_Iic] at hle
      omega
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i j hij
    unfold insertSorted
    change (if hlt : i.1 < s.card then f ⟨i.1, _⟩
      else if heq : i.1 = s.card then x else f ⟨i.1 - 1, _⟩) ≤
      (if hlt : j.1 < s.card then f ⟨j.1, _⟩
      else if heq : j.1 = s.card then x else f ⟨j.1 - 1, _⟩)
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact hf (Fin.mk_le_mk.mpr hij)
    · exact le_of_lt ((hlt_iff ⟨i.1, by omega⟩).mp h1)
    · exact hf (Fin.mk_le_mk.mpr (by omega))
    · omega
    · exact le_rfl
    · have : ¬ ((j.1 - 1) < s.card) := by omega
      exact le_of_not_gt ((hlt_iff ⟨j.1 - 1, by omega⟩).not.mp this)
    · omega
    · omega
    · exact hf (Fin.mk_le_mk.mpr (by omega))
  · unfold insertSorted
    change (if hlt : v.1 < s.card then f ⟨v.1, _⟩
      else if heq : v.1 = s.card then x else f ⟨v.1 - 1, _⟩) = x
    simp [v]
  · intro k
    unfold insertSorted Fin.succAbove
    by_cases hkv : k.castSucc < v
    · have h1 : k.1 < s.card := hkv
      simp only [hkv, ↓reduceIte]
      change (if hlt : k.1 < s.card then f ⟨k.1, _⟩
        else if heq : k.1 = s.card then x else f ⟨k.1 - 1, _⟩) = f k
      simp [h1]
    · have h1 : ¬ (k.1 + 1 < s.card) := by
        have : s.card ≤ k.1 := not_lt.mp hkv
        omega
      have h2 : k.1 + 1 ≠ s.card := by
        have : s.card ≤ k.1 := not_lt.mp hkv
        omega
      simp only [hkv, ↓reduceIte]
      change (if hlt : k.1 + 1 < s.card then f ⟨k.1 + 1, _⟩
        else if heq : k.1 + 1 = s.card then x else f ⟨k.1 + 1 - 1, _⟩) = f k
      simp [h1, h2]

/-- Sub-step 1 of the Harmonic potential proof: replacing `o u` by `r` in sorted order increases
`sortedPot (exp 1 * D) a` by at most `log ((exp 1 * D) / δ) * |r - o u|`. -/
public theorem sortedPot_replace_le {m : ℕ} {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    {a o o' : Fin (m + 1) → ℝ} (ho : Monotone o) (ho' : Monotone o')
    (ha_rng : ∀ k, 0 ≤ a k ∧ a k ≤ D) (ho_rng : ∀ k, 0 ≤ o k ∧ o k ≤ D)
    (ho'_rng : ∀ k, 0 ≤ o' k ∧ o' k ≤ D)
    {u v : Fin (m + 1)} (hdel : ∀ k : Fin m, o' (v.succAbove k) = o (u.succAbove k))
    (hsep : ∀ x y, (x ∈ Set.range o ∨ x = o' v) → (y ∈ Set.range o ∨ y = o' v) →
      x = y ∨ δ ≤ |x - y|) :
    sortedPot (Real.exp 1 * D) a o' - sortedPot (Real.exp 1 * D) a o ≤
      Real.log (Real.exp 1 * D / δ) * |o' v - o u| := by
  have hM : 0 < Real.exp 1 * D := mul_pos (Real.exp_pos 1) hD
  have hstep_f : ∀ k : Fin (m + 1),
      potF (Real.exp 1 * D) |a k - o' k| - potF (Real.exp 1 * D) |a k - o k| ≤
        Real.log (Real.exp 1 * D / δ) * |o' k - o k| := by
    intro k
    have hdiff_le : |a k - o' k| ≤ |a k - o k| + |o' k - o k| := by
      have := abs_sub_le (a k) (o k) (o' k)
      rwa [abs_sub_comm (o k) (o' k)] at this
    have hpot_clean : potF (Real.exp 1 * D) |a k - o' k| - potF (Real.exp 1 * D) |a k - o k| ≤
        potF (Real.exp 1 * D) |o' k - o k| := by
      rcases le_total |a k - o' k| |a k - o k| with hle | hle
      · have hmono := potF_mono hD (abs_nonneg (a k - o' k)) hle (by
          rw [abs_le]
          exact ⟨by linarith [(ha_rng k).1, (ho_rng k).2],
            by linarith [(ha_rng k).2, (ho_rng k).1]⟩)
        have hnn := potF_nonneg hD (abs_nonneg (o' k - o k)) (by
          rw [abs_le]
          exact ⟨by linarith [(ho'_rng k).1, (ho_rng k).2],
            by linarith [(ho'_rng k).2, (ho_rng k).1]⟩)
        linarith
      · let d := |a k - o' k| - |a k - o k|
        have hd0 : 0 ≤ d := sub_nonneg.mpr hle
        have hd_le : d ≤ |o' k - o k| := by linarith
        have hd_bd : |o' k - o k| ≤ D := by
          rw [abs_le]
          exact ⟨by linarith [(ho'_rng k).1, (ho_rng k).2],
            by linarith [(ho'_rng k).2, (ho_rng k).1]⟩
        have hsub := potF_subadd hM (abs_nonneg (a k - o k)) hd0
        have heq : |a k - o k| + d = |a k - o' k| := by ring
        rw [heq] at hsub
        have hmono := potF_mono hD hd0 hd_le hd_bd
        linarith
    have ho'k_mem : o' k ∈ Set.range o ∨ o' k = o' v := by
      by_cases hkv : k = v
      · exact Or.inr (congrArg o' hkv)
      · rcases Fin.exists_succAbove_eq hkv with ⟨j, rfl⟩
        exact Or.inl ⟨u.succAbove j, (hdel j).symm⟩
    have hsep_k : |o' k - o k| = 0 ∨ δ ≤ |o' k - o k| := by
      rcases hsep (o' k) (o k) ho'k_mem (Or.inl ⟨k, rfl⟩) with heq | hge
      · exact Or.inl (by simp [heq])
      · exact Or.inr hge
    exact le_trans hpot_clean (potF_le_mul_log hM hδ hsep_k)
  have hsum_raw : ∑ k : Fin (m + 1), (o' k - o k) = o' v - o u := by
    rw [Finset.sum_sub_distrib, Fin.sum_univ_succAbove o' v, Fin.sum_univ_succAbove o u]
    have hsame : ∑ k : Fin m, o' (v.succAbove k) = ∑ k : Fin m, o (u.succAbove k) :=
      Finset.sum_congr rfl fun k _ ↦ hdel k
    linarith
  have hord_le : ∀ {p₁ p₂ : Fin (m + 1) → ℝ}, Monotone p₁ → Monotone p₂ →
      ∀ {i₁ i₂ : Fin (m + 1)}, i₁ < i₂ →
      (∀ k : Fin m, p₂ (i₂.succAbove k) = p₁ (i₁.succAbove k)) →
      ∀ k : Fin (m + 1), p₁ k ≤ p₂ k := by
    intro p₁ p₂ hp₁ hp₂ i₁ i₂ hlt hEq k
    by_cases hk2 : k = i₂
    · rw [hk2]
      have hlt_val : i₁.1 < i₂.1 := hlt
      let j : Fin m := ⟨i₂.1 - 1, by omega⟩
      have hjv : i₂.succAbove j = j.castSucc := by
        unfold Fin.succAbove
        have : j.castSucc < i₂ := Fin.mk_lt_mk.mpr (by change i₂.1 - 1 < i₂.1; omega)
        simp [this]
      have hju : i₁.succAbove j = j.succ := by
        unfold Fin.succAbove
        have : ¬ (j.castSucc < i₁) := by
          rw [not_lt]
          exact Fin.mk_le_mk.mpr (by change i₁.1 ≤ i₂.1 - 1; omega)
        simp [this]
      have hjsucc : j.succ = i₂ := Fin.ext (by change (i₂.1 - 1) + 1 = i₂.1; omega)
      have h1 : p₁ i₂ = p₂ j.castSucc := by
        rw [← hjsucc, ← hju, ← hEq j, hjv]
      rw [h1]
      exact hp₂ (le_of_lt (Fin.mk_lt_mk.mpr (by change i₂.1 - 1 < i₂.1; omega)))
    · rcases Fin.exists_succAbove_eq hk2 with ⟨j, rfl⟩
      rw [hEq j]
      have hle : i₂.succAbove j ≤ i₁.succAbove j := by
        unfold Fin.succAbove
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact Fin.castSucc_le_succ j
        · exfalso; exact h1 (lt_trans h2 hlt)
        · exact le_rfl
      exact hp₁ hle
  have hsum_abs : ∑ k : Fin (m + 1), |o' k - o k| = |o' v - o u| := by
    rcases lt_trichotomy u v with huv | rfl | hvu
    · have hge := hord_le ho ho' huv hdel
      have h1 : ∑ k : Fin (m + 1), |o' k - o k| = ∑ k : Fin (m + 1), (o' k - o k) :=
        Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (sub_nonneg.mpr (hge k))
      rw [h1, hsum_raw, abs_of_nonneg]
      rw [← hsum_raw]
      exact Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (hge k)
    · rw [Fin.sum_univ_succAbove (fun k ↦ |o' k - o k|) u]
      have hzero : ∑ k : Fin m, |o' (u.succAbove k) - o (u.succAbove k)| = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [hdel k, sub_self, abs_zero]
      linarith
    · have hle := hord_le ho' ho hvu (fun k ↦ (hdel k).symm)
      have h1 : ∑ k : Fin (m + 1), |o' k - o k| = ∑ k : Fin (m + 1), -(o' k - o k) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [abs_of_nonpos (sub_nonpos.mpr (hle k))]
      rw [h1, Finset.sum_neg_distrib, hsum_raw, abs_of_nonpos]
      rw [← hsum_raw]
      exact Finset.sum_nonpos fun k _ ↦ sub_nonpos.mpr (hle k)
  unfold sortedPot
  rw [← Finset.sum_sub_distrib, ← hsum_abs, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ hstep_f k

/-- Helper: telescoping concavity bound for `p ≤ i` and `a i ≤ o' p` when deleting `a i` and
`o' p` from sorted arrays `a, o'`. -/
public theorem sortedPot_erase_left_le {m : ℕ} (M : ℝ)
    {a o' : Fin (m + 1) → ℝ} (ha : Monotone a) (ho' : Monotone o')
    {i p : Fin (m + 1)} (hpi : p ≤ i) (haop : a i ≤ o' p) :
    sortedPot M (a ∘ i.succAbove) (o' ∘ p.succAbove) -
      sortedPot M a o' ≤ -potF M (o' p - a i) := by
  unfold sortedPot
  rw [Fin.sum_univ_succAbove (fun k ↦ potF M |a k - o' k|) i]
  have hdiff :
      (∑ k : Fin m, potF M |a (i.succAbove k) - o' (p.succAbove k)|) -
        (potF M |a i - o' i| + ∑ k : Fin m, potF M |a (i.succAbove k) - o' (i.succAbove k)|) =
      (∑ k : Fin m, (potF M |a (i.succAbove k) - o' (p.succAbove k)| -
        potF M |a (i.succAbove k) - o' (i.succAbove k)|)) - potF M |a i - o' i| := by
    rw [Finset.sum_sub_distrib]; ring
  change (∑ k : Fin m, potF M |a (i.succAbove k) - o' (p.succAbove k)|) - _ ≤ _
  rw [hdiff]
  have htel_step : ∀ k : Fin m,
      potF M |a (i.succAbove k) - o' (p.succAbove k)| -
        potF M |a (i.succAbove k) - o' (i.succAbove k)| ≤
      potF M (o' (p.succAbove k) - a i) - potF M (o' (i.succAbove k) - a i) := by
    intro k
    by_cases h1 : k.castSucc < p
    · have h2 : k.castSucc < i := lt_of_lt_of_le h1 hpi
      have hp_eq : p.succAbove k = k.castSucc := Fin.succAbove_of_castSucc_lt p k h1
      have hi_eq : i.succAbove k = k.castSucc := Fin.succAbove_of_castSucc_lt i k h2
      rw [hp_eq, hi_eq, sub_self, sub_self]
    · by_cases h2 : k.castSucc < i
      · have hp_eq : p.succAbove k = k.succ := Fin.succAbove_of_le_castSucc p k (not_lt.mp h1)
        have hi_eq : i.succAbove k = k.castSucc := Fin.succAbove_of_castSucc_lt i k h2
        rw [hp_eq, hi_eq]
        have hpk : p ≤ k.castSucc := not_lt.mp h1
        have hki : k.castSucc ≤ i := le_of_lt h2
        have ha_le : a k.castSucc ≤ a i := ha hki
        have ho_le1 : a i ≤ o' k.castSucc := le_trans haop (ho' hpk)
        have ho_le2 : o' k.castSucc ≤ o' k.succ := ho' (Fin.castSucc_le_succ k)
        have habs1 : |a k.castSucc - o' k.succ| =
            (o' k.castSucc - a k.castSucc) + (o' k.succ - o' k.castSucc) := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; ring
        have habs2 : |a k.castSucc - o' k.castSucc| = o' k.castSucc - a k.castSucc := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        rw [habs1, habs2]
        have hconc := potF_concave_step M
          (u := o' k.castSucc - a i) (v := o' k.castSucc - a k.castSucc)
          (h := o' k.succ - o' k.castSucc)
          (by linarith) (by linarith) (by linarith)
        have hsum_u : o' k.castSucc - a i + (o' k.succ - o' k.castSucc) = o' k.succ - a i := by
          ring
        rwa [hsum_u] at hconc
      · have hp_eq : p.succAbove k = k.succ := Fin.succAbove_of_le_castSucc p k (not_lt.mp h1)
        have hi_eq : i.succAbove k = k.succ := Fin.succAbove_of_le_castSucc i k (not_lt.mp h2)
        rw [hp_eq, hi_eq, sub_self, sub_self]
  have hsum_le :
      ∑ k : Fin m, (potF M |a (i.succAbove k) - o' (p.succAbove k)| -
        potF M |a (i.succAbove k) - o' (i.succAbove k)|) ≤
      ∑ k : Fin m, (potF M (o' (p.succAbove k) - a i) - potF M (o' (i.succAbove k) - a i)) :=
    Finset.sum_le_sum fun k _ ↦ htel_step k
  have htel :
      ∑ k : Fin m, (potF M (o' (p.succAbove k) - a i) - potF M (o' (i.succAbove k) - a i)) =
      potF M (o' i - a i) - potF M (o' p - a i) := by
    have h1 := Fin.sum_univ_succAbove (fun x ↦ potF M (o' x - a i)) p
    have h2 := Fin.sum_univ_succAbove (fun x ↦ potF M (o' x - a i)) i
    rw [Finset.sum_sub_distrib]
    linarith
  have hai_abs : |a i - o' i| = o' i - a i := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_trans haop (ho' hpi)))]
  rw [hai_abs]
  linarith

/-- Companion lemma for `p ≤ i` when deleting `a (i + 1)` and `o' p`
(where `a i ≤ o' p`). -/
public theorem sortedPot_erase_right_of_le {m : ℕ} {D : ℝ} (hD : 0 < D)
    {a o' : Fin (m + 1) → ℝ} (ha : Monotone a) (ho' : Monotone o')
    (ha_rng : ∀ k, 0 ≤ a k ∧ a k ≤ D) (ho'_rng : ∀ k, 0 ≤ o' k ∧ o' k ≤ D)
    {i_nat : ℕ} (hi : i_nat + 1 < m + 1) {p : Fin (m + 1)}
    (hpi : p ≤ ⟨i_nat, Nat.lt_of_succ_lt hi⟩)
    (haop : a ⟨i_nat, Nat.lt_of_succ_lt hi⟩ ≤ o' p) :
    sortedPot (Real.exp 1 * D) (a ∘ (⟨i_nat + 1, hi⟩ : Fin (m + 1)).succAbove) (o' ∘ p.succAbove) -
      sortedPot (Real.exp 1 * D) a o' ≤
      potF (Real.exp 1 * D) (a ⟨i_nat + 1, hi⟩ - a ⟨i_nat, Nat.lt_of_succ_lt hi⟩) -
        potF (Real.exp 1 * D) (o' p - a ⟨i_nat, Nat.lt_of_succ_lt hi⟩) := by
  let M := Real.exp 1 * D
  have hM : 0 < M := mul_pos (Real.exp_pos 1) hD
  let iL : Fin (m + 1) := ⟨i_nat, Nat.lt_of_succ_lt hi⟩
  let iR : Fin (m + 1) := ⟨i_nat + 1, hi⟩
  let k0 : Fin m := ⟨i_nat, Nat.lt_of_succ_lt_succ hi⟩
  have hdiff_one :
      sortedPot M (a ∘ iR.succAbove) (o' ∘ p.succAbove) -
        sortedPot M (a ∘ iL.succAbove) (o' ∘ p.succAbove) =
      potF M |a iL - o' iR| - potF M |a iR - o' iR| := by
    unfold sortedPot
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
    have hk0_R : iR.succAbove k0 = iL := by
      rw [Fin.succAbove_of_castSucc_lt iR k0 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i_nat))]
      rfl
    have hk0_L : iL.succAbove k0 = iR := by
      rw [Fin.succAbove_of_le_castSucc iL k0 le_rfl]
      rfl
    have hk0_p : p.succAbove k0 = iR := by
      rw [Fin.succAbove_of_le_castSucc p k0 (show p ≤ k0.castSucc from hpi)]
      rfl
    have hrest : ∑ k ∈ Finset.univ.erase k0,
        (potF M |a (iR.succAbove k) - o' (p.succAbove k)| -
          potF M |a (iL.succAbove k) - o' (p.succAbove k)|) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkne : k ≠ k0 := (Finset.mem_erase.mp hk).1
      have hne_val : k.1 ≠ i_nat := fun heq ↦ hkne (Fin.ext heq)
      have heq_above : iR.succAbove k = iL.succAbove k := by
        unfold Fin.succAbove
        split_ifs with h1 h2 h2
        · rfl
        · exfalso
          have h1' : k.1 < i_nat + 1 := h1
          have h2' : i_nat ≤ k.1 := not_lt.mp h2
          omega
        · exfalso
          have h1' : i_nat + 1 ≤ k.1 := not_lt.mp h1
          have h2' : k.1 < i_nat := h2
          omega
        · rfl
      rw [heq_above, sub_self]
    simp only [Function.comp_apply, hk0_R, hk0_L, hk0_p, hrest, add_zero]
  have hbase := sortedPot_erase_left_le M ha ho' hpi haop
  have hgap : potF M |a iL - o' iR| - potF M |a iR - o' iR| ≤ potF M (a iR - a iL) := by
    have haLR : a iL ≤ a iR := ha (Fin.mk_le_mk.mpr (Nat.le_succ i_nat))
    have haLo : a iL ≤ o' iR :=
      le_trans haop (ho' (le_trans hpi (Fin.mk_le_mk.mpr (Nat.le_succ i_nat))))
    rw [abs_sub_comm (a iL) (o' iR), abs_of_nonneg (sub_nonneg.mpr haLo)]
    rcases le_total (o' iR) (a iR) with hle | hge
    · have hmono := potF_mono hD (sub_nonneg.mpr haLo) (by linarith : o' iR - a iL ≤ a iR - a iL)
        (by linarith [(ha_rng iL).1, (ha_rng iR).2])
      have hnn := potF_nonneg hD (abs_nonneg (a iR - o' iR)) (by
        rw [abs_le]
        exact ⟨by linarith [(ha_rng iR).1, (ho'_rng iR).2],
          by linarith [(ha_rng iR).2, (ho'_rng iR).1]⟩)
      linarith
    · rw [abs_sub_comm (a iR) (o' iR), abs_of_nonneg (sub_nonneg.mpr hge)]
      have hsub := potF_subadd hM (sub_nonneg.mpr hge) (sub_nonneg.mpr haLR)
      have heq : (o' iR - a iR) + (a iR - a iL) = o' iR - a iL := by ring
      rw [heq] at hsub
      linarith
  linarith

/-- Reversal symmetry helper: `sortedPot` is invariant under reversing indices and reflecting
coordinates `x ↦ D - x`. -/
private theorem sortedPot_rev {k : ℕ} (M D : ℝ) (a o : Fin k → ℝ) :
    sortedPot M (fun j ↦ D - a j.rev) (fun j ↦ D - o j.rev) = sortedPot M a o := by
  unfold sortedPot
  rw [← Equiv.sum_comp Fin.revPerm (fun j ↦ potF M |a j - o j|)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : |(D - a j.rev) - (D - o j.rev)| = |a j.rev - o j.rev| := by
    have : (D - a j.rev) - (D - o j.rev) = -(a j.rev - o j.rev) := by ring
    rw [this, abs_neg]
  simpa [Fin.revPerm_apply] using congrArg (potF M) heq

/-- Reversal commutes with `succAbove`. -/
private theorem rev_succAbove_rev {m : ℕ} (g : Fin (m + 1)) (k : Fin m) :
    (g.rev.succAbove k).rev = g.succAbove k.rev := by
  unfold Fin.succAbove
  ext
  split_ifs with h1 h2 h2
  · have h1' : k.1 < m - g.1 := by
      have : k.castSucc.1 < g.rev.1 := h1
      simpa [Fin.val_rev] using this
    have h2' : m - (k.1 + 1) < g.1 := by
      have : k.rev.castSucc.1 < g.1 := h2
      simpa [Fin.val_rev] using this
    omega
  · have h1' : k.1 < m - g.1 := by
      have : k.castSucc.1 < g.rev.1 := h1
      simpa [Fin.val_rev] using this
    simp [Fin.val_rev]; omega
  · have h2' : m - (k.1 + 1) < g.1 := by
      have : k.rev.castSucc.1 < g.1 := h2
      simpa [Fin.val_rev] using this
    simp [Fin.val_rev]
  · have h1' : m - g.1 ≤ k.1 := by
      have : g.rev.1 ≤ k.castSucc.1 := not_lt.mp h1
      simpa [Fin.val_rev] using this
    have h2' : g.1 ≤ m - (k.1 + 1) := by
      have : g.1 ≤ k.rev.castSucc.1 := not_lt.mp h2
      simpa [Fin.val_rev] using this
    omega

/-- Symmetric version of `sortedPot_erase_left_le` for `i ≤ p` and `o' p ≤ a i`. -/
public theorem sortedPot_erase_right_le {m : ℕ} (M D : ℝ)
    {a o' : Fin (m + 1) → ℝ} (ha : Monotone a) (ho' : Monotone o')
    {i p : Fin (m + 1)} (hip : i ≤ p) (hopa : o' p ≤ a i) :
    sortedPot M (a ∘ i.succAbove) (o' ∘ p.succAbove) -
      sortedPot M a o' ≤ -potF M (a i - o' p) := by
  let aR : Fin (m + 1) → ℝ := fun j ↦ D - a j.rev
  let oR : Fin (m + 1) → ℝ := fun j ↦ D - o' j.rev
  have haR : Monotone aR := fun x y hxy ↦ sub_le_sub_left (ha (Fin.rev_le_rev.mpr hxy)) D
  have hoR : Monotone oR := fun x y hxy ↦ sub_le_sub_left (ho' (Fin.rev_le_rev.mpr hxy)) D
  have hpiR : p.rev ≤ i.rev := Fin.rev_le_rev.mpr hip
  have haopR : aR i.rev ≤ oR p.rev := by simp [aR, oR]; linarith
  have hres := sortedPot_erase_left_le M haR hoR hpiR haopR
  have heq1 : sortedPot M aR oR = sortedPot M a o' := sortedPot_rev M D a o'
  have heq2 : sortedPot M (aR ∘ i.rev.succAbove) (oR ∘ p.rev.succAbove) =
      sortedPot M (a ∘ i.succAbove) (o' ∘ p.succAbove) := by
    have hfunA : aR ∘ i.rev.succAbove = fun k ↦ D - (a ∘ i.succAbove) k.rev := by
      ext k; simp [aR, rev_succAbove_rev]
    have hfunO : oR ∘ p.rev.succAbove = fun k ↦ D - (o' ∘ p.succAbove) k.rev := by
      ext k; simp [oR, rev_succAbove_rev]
    rw [hfunA, hfunO]
    exact sortedPot_rev M D (a ∘ i.succAbove) (o' ∘ p.succAbove)
  have hdiff : oR p.rev - aR i.rev = a i - o' p := by simp [aR, oR]
  rw [heq1, heq2, hdiff] at hres
  exact hres

/-- Symmetric version of `sortedPot_erase_right_of_le` for `i + 1 ≤ p` and `o' p ≤ a (i + 1)`. -/
public theorem sortedPot_erase_left_of_ge {m : ℕ} {D : ℝ} (hD : 0 < D)
    {a o' : Fin (m + 1) → ℝ} (ha : Monotone a) (ho' : Monotone o')
    (ha_rng : ∀ k, 0 ≤ a k ∧ a k ≤ D) (ho'_rng : ∀ k, 0 ≤ o' k ∧ o' k ≤ D)
    {i_nat : ℕ} (hi : i_nat + 1 < m + 1) {p : Fin (m + 1)}
    (hip : ⟨i_nat + 1, hi⟩ ≤ p)
    (hopa : o' p ≤ a ⟨i_nat + 1, hi⟩) :
    sortedPot (Real.exp 1 * D) (a ∘ (⟨i_nat, Nat.lt_of_succ_lt hi⟩ : Fin (m + 1)).succAbove)
        (o' ∘ p.succAbove) -
      sortedPot (Real.exp 1 * D) a o' ≤
      potF (Real.exp 1 * D) (a ⟨i_nat + 1, hi⟩ - a ⟨i_nat, Nat.lt_of_succ_lt hi⟩) -
        potF (Real.exp 1 * D) (a ⟨i_nat + 1, hi⟩ - o' p) := by
  let aR : Fin (m + 1) → ℝ := fun j ↦ D - a j.rev
  let oR : Fin (m + 1) → ℝ := fun j ↦ D - o' j.rev
  have haR : Monotone aR := fun x y hxy ↦ sub_le_sub_left (ha (Fin.rev_le_rev.mpr hxy)) D
  have hoR : Monotone oR := fun x y hxy ↦ sub_le_sub_left (ho' (Fin.rev_le_rev.mpr hxy)) D
  have haR_rng : ∀ k, 0 ≤ aR k ∧ aR k ≤ D := fun k ↦
    ⟨by linarith [(ha_rng k.rev).2], by linarith [(ha_rng k.rev).1]⟩
  have hoR_rng : ∀ k, 0 ≤ oR k ∧ oR k ≤ D := fun k ↦
    ⟨by linarith [(ho'_rng k.rev).2], by linarith [(ho'_rng k.rev).1]⟩
  let j_nat : ℕ := m - (i_nat + 1)
  have hj : j_nat + 1 < m + 1 := by omega
  have hrevR : (⟨i_nat + 1, hi⟩ : Fin (m + 1)).rev = ⟨j_nat, Nat.lt_of_succ_lt hj⟩ := by
    ext; simp [j_nat, Fin.val_rev]
  have hrevL : (⟨i_nat, Nat.lt_of_succ_lt hi⟩ : Fin (m + 1)).rev = ⟨j_nat + 1, hj⟩ := by
    ext; simp [j_nat, Fin.val_rev]; omega
  have hpiR : p.rev ≤ ⟨j_nat, Nat.lt_of_succ_lt hj⟩ := by
    rw [← hrevR]
    exact Fin.rev_le_rev.mpr hip
  have haopR : aR ⟨j_nat, Nat.lt_of_succ_lt hj⟩ ≤ oR p.rev := by
    rw [← hrevR]; simp [aR, oR]; linarith
  have hres := sortedPot_erase_right_of_le hD haR hoR haR_rng hoR_rng hj hpiR haopR
  have heq1 : sortedPot (Real.exp 1 * D) aR oR = sortedPot (Real.exp 1 * D) a o' :=
    sortedPot_rev _ D a o'
  have heq2 : sortedPot (Real.exp 1 * D) (aR ∘ (⟨j_nat + 1, hj⟩ : Fin (m + 1)).succAbove)
      (oR ∘ p.rev.succAbove) =
      sortedPot (Real.exp 1 * D)
        (a ∘ (⟨i_nat, Nat.lt_of_succ_lt hi⟩ : Fin (m + 1)).succAbove) (o' ∘ p.succAbove) := by
    rw [← hrevL]
    have hfunA : aR ∘ (⟨i_nat, Nat.lt_of_succ_lt hi⟩ : Fin (m + 1)).rev.succAbove =
        fun k ↦ D - (a ∘ (⟨i_nat, Nat.lt_of_succ_lt hi⟩ : Fin (m + 1)).succAbove) k.rev := by
      ext k; simp [aR, rev_succAbove_rev]
    have hfunO : oR ∘ p.rev.succAbove = fun k ↦ D - (o' ∘ p.succAbove) k.rev := by
      ext k; simp [oR, rev_succAbove_rev]
    rw [hfunA, hfunO]
    exact sortedPot_rev _ D _ _
  have hdiff1 : aR ⟨j_nat + 1, hj⟩ - aR ⟨j_nat, Nat.lt_of_succ_lt hj⟩ =
      a ⟨i_nat + 1, hi⟩ - a ⟨i_nat, Nat.lt_of_succ_lt hi⟩ := by
    rw [← hrevL, ← hrevR]; simp [aR]
  have hdiff2 : oR p.rev - aR ⟨j_nat, Nat.lt_of_succ_lt hj⟩ =
      a ⟨i_nat + 1, hi⟩ - o' p := by
    rw [← hrevR]; simp [aR, oR]
  rw [heq1, heq2, hdiff1, hdiff2] at hres
  exact hres

end SortedPotential

end Papers.arxiv_2310_12394
