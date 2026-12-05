module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Lin, "Skipping Scheme for Gate-hiding
   Garbled Circuits", arXiv:2312.02514v1, https://arxiv.org/abs/2312.02514v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Order.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Efficiency and Cost Analysis for Skipping Schemes

Formalizes Section 3.3 (`main.tex:537-585`) and Appendix A.2 (`main.tex:978-1024`) of
`arXiv:2312.02514`:

## Main results

* `serialSkip_firstTriggered_prob`, `serialSkip_anyTriggered_prob`,
  `serialSkip_noneTriggered_prob`: Proposition `prop:trigger_prob` (`main.tex:553-556`) under
  independent Bernoulli(`θ`) trials (`Cslib.Probability.PMF.iid`).
* `expected_cssSerialCost_eq_intraSubcircuitCost`, `intraSubcircuitCost_closed_form`,
  `intraSubcircuitCost_half`, `pssIntraSubcircuitCost_le_css`: Proposition `prop:intra_costs`
  (`main.tex:985-993`) and Table 1 (`main.tex:581`).
* `SubcircuitDAG`, `SubcircuitDAG.eac`, `SubcircuitDAG.eac_recurrence`: Lemma (Decay of
  accumulative costs, `main.tex:999-1003`).
* `SubcircuitDAG.eac_le_weighted_sum`: Theorem `thm:upper_bound_inter_costs`
  (`main.tex:1010-1017`) bounding `EAC(C_final)` by the depth-decayed sum of intra-subcircuit
  costs.
* `chainDAG_eac_eq`, `chainRelativeCost_strictAnti`, `chainRelativeCost_tendsto_zero`:
  quantitative formalization of the Corollary (`main.tex:1021-1023`) that deeper circuits benefit
  strictly more from skipping schemes.
-/

public section

namespace Papers.arxiv_2312_02514

open Cslib.Probability.PMF Filter
open scoped NNReal ENNReal

/-! ## Proposition `prop:trigger_prob` (`main.tex:553-556`) -/

/-- Bernoulli distribution on `Bool` returning `true` with probability `θ ∈ [0, 1]`. -/
@[expose] noncomputable def bernoulliPMF (θ : ℝ≥0) (hθ : θ ≤ 1) : PMF Bool :=
  ⟨fun b => if b then (θ : ℝ≥0∞) else ((1 - θ : ℝ≥0) : ℝ≥0∞), by
    have hsum : ∑ b : Bool, (if b then (θ : ℝ≥0∞) else ((1 - θ : ℝ≥0) : ℝ≥0∞)) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.coe_add, add_tsub_cancel_of_le hθ,
        ENNReal.coe_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

/-- Distribution of `nc` independent serial skip-gate trigger trials, each triggering with
probability `θ ∈ [0, 1]`. -/
@[expose] noncomputable def serialSkipLaw (θ : ℝ≥0) (hθ : θ ≤ 1) (nc : ℕ) :
    PMF (Fin nc → Bool) :=
  iid (bernoulliPMF θ hθ) nc

/-- Event that gate `k` is the first skip gate triggered during serial execution. -/
@[expose] def firstTriggered {nc : ℕ} (ω : Fin nc → Bool) (k : Fin nc) : Prop :=
  (∀ j : Fin nc, j < k → ω j = false) ∧ ω k = true

/-- Event that at least one skip gate triggers during serial execution. -/
@[expose] def anyTriggered {nc : ℕ} (ω : Fin nc → Bool) : Prop :=
  ∃ j : Fin nc, ω j = true

/-- Event that no skip gate triggers during serial execution. -/
@[expose] def noneTriggered {nc : ℕ} (ω : Fin nc → Bool) : Prop :=
  ∀ j : Fin nc, ω j = false

/-- Real probability of a single Bernoulli(`θ`) trial taking value `b`. -/
private theorem bernoulliPMF_toReal (θ : ℝ≥0) (hθ : θ ≤ 1) (b : Bool) :
    (bernoulliPMF θ hθ b).toReal = if b then (θ : ℝ) else 1 - (θ : ℝ) := by
  cases b
  · change (((1 - θ : ℝ≥0) : ℝ≥0∞)).toReal = 1 - (θ : ℝ)
    rw [ENNReal.coe_toReal, NNReal.coe_sub hθ, NNReal.coe_one]
  · change ((θ : ℝ≥0∞)).toReal = (θ : ℝ)
    rw [ENNReal.coe_toReal]

/-- Real mass of a single outcome `ω` under `serialSkipLaw`. -/
private theorem serialSkipLaw_apply_toReal (θ : ℝ≥0) (hθ : θ ≤ 1) {nc : ℕ}
    (ω : Fin nc → Bool) :
    (serialSkipLaw θ hθ nc ω).toReal =
      ∏ i : Fin nc, if ω i then (θ : ℝ) else 1 - (θ : ℝ) := by
  rw [serialSkipLaw, iid_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => bernoulliPMF_toReal θ hθ (ω i)

/-- **All-miss probability (`prop:trigger_prob`, `main.tex:555`)**: the probability that none of
the `nc` skip gates triggers is `(1 - θ) ^ nc`. -/
theorem serialSkip_noneTriggered_prob (θ : ℝ≥0) (hθ : θ ≤ 1) (nc : ℕ) :
    ((serialSkipLaw θ hθ nc).toOuterMeasure {ω | noneTriggered ω}).toReal =
      (1 - (θ : ℝ)) ^ nc := by
  classical
  rw [toOuterMeasure_apply_toReal]
  have hsingle : ∀ ω : Fin nc → Bool, ω ∈ {ω | noneTriggered ω} ↔ ω = fun _ => false := by
    intro ω
    simp only [Set.mem_ofPred_eq, noneTriggered, funext_iff]
  rw [Finset.sum_eq_single (fun _ : Fin nc => false)]
  · simp [hsingle, serialSkipLaw_apply_toReal]
  · intro ω _ hne
    have hnot : ω ∉ {ω | noneTriggered ω} := fun h => hne ((hsingle ω).mp h)
    simp [hnot]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Whole-scheme triggering probability (`prop:trigger_prob`, `main.tex:555`)**: the probability
that at least one of the `nc` skip gates triggers is `1 - (1 - θ) ^ nc`. -/
theorem serialSkip_anyTriggered_prob (θ : ℝ≥0) (hθ : θ ≤ 1) (nc : ℕ) :
    ((serialSkipLaw θ hθ nc).toOuterMeasure {ω | anyTriggered ω}).toReal =
      1 - (1 - (θ : ℝ)) ^ nc := by
  classical
  have hcompl : {ω : Fin nc → Bool | anyTriggered ω} = {ω | noneTriggered ω}ᶜ := by
    ext ω
    simp [anyTriggered, noneTriggered]
  rw [hcompl, toOuterMeasure_apply_toReal, ← serialSkip_noneTriggered_prob θ hθ nc,
    toOuterMeasure_apply_toReal]
  have hsum : (∑ ω : Fin nc → Bool, (serialSkipLaw θ hθ nc ω).toReal) = 1 :=
    sum_toReal (serialSkipLaw θ hθ nc)
  have hpart :
      (∑ ω : Fin nc → Bool, if ω ∈ ({ω | noneTriggered ω}ᶜ : Set (Fin nc → Bool))
        then (serialSkipLaw θ hθ nc ω).toReal else 0) +
      (∑ ω : Fin nc → Bool, if ω ∈ ({ω | noneTriggered ω} : Set (Fin nc → Bool))
        then (serialSkipLaw θ hθ nc ω).toReal else 0) =
      ∑ ω : Fin nc → Bool, (serialSkipLaw θ hθ nc ω).toReal := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : ω ∈ ({ω | noneTriggered ω} : Set (Fin nc → Bool))
    · simp [h]
    · simp [h]
  have h1 :
      (∑ ω : Fin nc → Bool, if ω ∈ ({ω | noneTriggered ω}ᶜ : Set (Fin nc → Bool))
        then (serialSkipLaw θ hθ nc ω).toReal else 0) =
      1 - ∑ ω : Fin nc → Bool, if ω ∈ ({ω | noneTriggered ω} : Set (Fin nc → Bool))
        then (serialSkipLaw θ hθ nc ω).toReal else 0 :=
    eq_sub_of_add_eq (hpart.trans hsum)
  convert h1 using 2
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- **First-hit probability (`prop:trigger_prob`, `main.tex:555`)**: the probability that the
`(k + 1)`-st skip gate (0-indexed `k : Fin nc`) is the first triggered gate is `θ (1 - θ)^k`. -/
theorem serialSkip_firstTriggered_prob (θ : ℝ≥0) (hθ : θ ≤ 1) :
    ∀ {nc : ℕ} (k : Fin nc),
      ((serialSkipLaw θ hθ nc).toOuterMeasure {ω | firstTriggered ω k}).toReal =
        (θ : ℝ) * (1 - (θ : ℝ)) ^ k.val
  | 0, k => k.elim0
  | nc + 1, k => by
    classical
    rw [toOuterMeasure_apply_toReal]
    have hsplit :
        ∀ f : (Fin (nc + 1) → Bool) → ℝ,
          ∑ ω : Fin (nc + 1) → Bool, f ω =
            ∑ b : Bool, ∑ tail : Fin nc → Bool, f (Fin.cons b tail) := by
      intro f
      have heq := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (nc + 1) => Bool)).symm
        f (fun p : Bool × (Fin nc → Bool) => f (Fin.cons p.1 p.2))
        (fun ω => by simp)
      rw [heq, Fintype.sum_prod_type]
    rw [hsplit]
    have hmass : ∀ (b : Bool) (tail : Fin nc → Bool),
        (serialSkipLaw θ hθ (nc + 1) (Fin.cons b tail)).toReal =
          (if b then (θ : ℝ) else 1 - (θ : ℝ)) * (serialSkipLaw θ hθ nc tail).toReal := by
      intro b tail
      rw [serialSkipLaw_apply_toReal, serialSkipLaw_apply_toReal, Fin.prod_univ_succ]
      simp
    refine Fin.cases ?_ ?_ k
    · -- k = 0: requires b = true, tail arbitrary.
      rw [Fintype.sum_bool]
      have hfalse : ∀ tail : Fin nc → Bool,
          ¬ firstTriggered (Fin.cons false tail) (0 : Fin (nc + 1)) := by
        intro tail h
        have h0 : false = true := h.2
        exact Bool.false_ne_true h0
      have htrue : ∀ tail : Fin nc → Bool,
          firstTriggered (Fin.cons true tail) (0 : Fin (nc + 1)) := by
        intro tail
        refine ⟨fun j hj => ?_, rfl⟩
        exact absurd hj (Fin.not_lt_zero j)
      simp only [Set.mem_ofPred_eq]
      have s0 : (∑ tail : Fin nc → Bool,
          if firstTriggered (Fin.cons false tail) (0 : Fin (nc + 1)) then
            (serialSkipLaw θ hθ (nc + 1) (Fin.cons false tail)).toReal else 0) = 0 := by
        refine Finset.sum_eq_zero fun tail _ => ?_
        rw [ite_eq_right (hfalse tail)]
      have s1 : (∑ tail : Fin nc → Bool,
          if firstTriggered (Fin.cons true tail) (0 : Fin (nc + 1)) then
            (serialSkipLaw θ hθ (nc + 1) (Fin.cons true tail)).toReal else 0) = (θ : ℝ) := by
        calc
          _ = ∑ tail : Fin nc → Bool, (θ : ℝ) * (serialSkipLaw θ hθ nc tail).toReal := by
                refine Finset.sum_congr rfl fun tail _ => ?_
                rw [ite_eq_left (htrue tail), hmass true tail]
                simp
          _ = (θ : ℝ) * ∑ tail : Fin nc → Bool, (serialSkipLaw θ hθ nc tail).toReal := by
                rw [← Finset.mul_sum]
          _ = (θ : ℝ) := by rw [sum_toReal, mul_one]
      rw [s1, s0]
      simp
    · -- k = k'.succ: requires b = false and firstTriggered tail k'.
      intro k'
      rw [Fintype.sum_bool]
      have htrue : ∀ tail : Fin nc → Bool,
          ¬ firstTriggered (Fin.cons true tail) k'.succ := by
        intro tail h
        have h0 := h.1 0 (Fin.succ_pos k')
        simp at h0
      have hfalse_iff : ∀ tail : Fin nc → Bool,
          firstTriggered (Fin.cons false tail) k'.succ ↔ firstTriggered tail k' := by
        intro tail
        constructor
        · rintro ⟨hlt, hk⟩
          exact ⟨fun j hj => hlt j.succ (Fin.succ_lt_succ_iff.mpr hj), hk⟩
        · rintro ⟨hlt, hk⟩
          refine ⟨fun j => ?_, hk⟩
          refine Fin.cases (fun _ => rfl) (fun j' hj => ?_) j
          exact hlt j' (Fin.succ_lt_succ_iff.mp hj)
      simp only [Set.mem_ofPred_eq]
      have s1 : (∑ tail : Fin nc → Bool,
          if firstTriggered (Fin.cons true tail) k'.succ then
            (serialSkipLaw θ hθ (nc + 1) (Fin.cons true tail)).toReal else 0) = 0 := by
        refine Finset.sum_eq_zero fun tail _ => ?_
        rw [ite_eq_right (htrue tail)]
      have s0 : (∑ tail : Fin nc → Bool,
          if firstTriggered (Fin.cons false tail) k'.succ then
            (serialSkipLaw θ hθ (nc + 1) (Fin.cons false tail)).toReal else 0) =
          (1 - (θ : ℝ)) *
            ((serialSkipLaw θ hθ nc).toOuterMeasure {ω | firstTriggered ω k'}).toReal := by
        rw [toOuterMeasure_apply_toReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun tail _ => ?_
        simp only [Set.mem_ofPred_eq, hfalse_iff tail, hmass false tail, Bool.false_eq_true,
          ↓reduceIte, mul_ite, mul_zero]
      rw [s1, s0, zero_add, serialSkip_firstTriggered_prob θ hθ k']
      simp only [Fin.val_succ, pow_succ]
      ring

/-- Algebraic sum of the geometric first-hit probabilities (`prop:trigger_prob`). -/
theorem sum_firstTriggered_prob (θ : ℝ) (nc : ℕ) :
    ∑ k ∈ Finset.range nc, θ * (1 - θ) ^ k = 1 - (1 - θ) ^ nc := by
  induction nc with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-! ## Proposition `prop:intra_costs` (`main.tex:985-993`) and Table 1 (`main.tex:581`) -/

/-- Realized evaluation time cost of an `N`-gate subcircuit with `nc` CSS skip gates on trigger
outcome `ω`: `5 k t_h + t_d` when the `k`-th (1-indexed) gate is the first hit, or `N t_d` when
all `nc` skip gates miss (`prop:intra_costs`, `main.tex:988`). -/
noncomputable def cssSerialCost {nc : ℕ} (N : ℕ) (th td : ℝ) (ω : Fin nc → Bool) : ℝ := by
  classical
  exact if h : ∃ k : Fin nc, firstTriggered ω k then
    (((Classical.choose h).val + 1 : ℕ) : ℝ) * (5 * th) + td
  else
    (N : ℝ) * td

/-- Formula for the average intra-subcircuit cost `ACC_{N, n_c}(θ)` (`prop:intra_costs`,
`main.tex:988`). -/
@[expose] def intraSubcircuitCost (N nc : ℕ) (θ th td : ℝ) : ℝ :=
  (∑ k ∈ Finset.range nc, θ * (1 - θ) ^ k * (((k + 1 : ℕ) : ℝ) * (5 * th) + td)) +
    (1 - θ) ^ nc * ((N : ℝ) * td)

/-- Formula for the PSS average intra-subcircuit cost (1 hash per skip gate instead of 5,
Table 1, `main.tex:577, 581`). -/
@[expose] def pssIntraSubcircuitCost (N nc : ℕ) (θ th td : ℝ) : ℝ :=
  (∑ k ∈ Finset.range nc, θ * (1 - θ) ^ k * (((k + 1 : ℕ) : ℝ) * th + td)) +
    (1 - θ) ^ nc * ((N : ℝ) * td)

/-- First triggered gate index is unique whenever it exists. -/
private theorem firstTriggered_unique {nc : ℕ} {ω : Fin nc → Bool} {k₁ k₂ : Fin nc}
    (h₁ : firstTriggered ω k₁) (h₂ : firstTriggered ω k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · have := h₂.1 k₁ hlt
    rw [h₁.2] at this
    exact absurd this (by decide)
  · exact heq
  · have := h₁.1 k₂ hgt
    rw [h₂.2] at this
    exact absurd this (by decide)

/-- Every outcome `ω` with `anyTriggered ω` has a first triggered gate. -/
private theorem exists_firstTriggered_of_any {nc : ℕ} {ω : Fin nc → Bool}
    (h : anyTriggered ω) : ∃ k : Fin nc, firstTriggered ω k := by
  classical
  let S : Finset (Fin nc) := Finset.univ.filter fun i => ω i = true
  have hne : S.Nonempty := by
    rcases h with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  refine ⟨S.min' hne, fun j hj => ?_, (Finset.mem_filter.mp (S.min'_mem hne)).2⟩
  by_contra hnot
  have htrue : ω j = true := by
    cases hω : ω j <;> simp [hω] at hnot ⊢
  have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, htrue⟩
  exact absurd (S.min'_le j hmem) (not_le_of_gt hj)

/-- Expected cost under `serialSkipLaw θ hθ nc` equals `intraSubcircuitCost N nc θ th td`
(`prop:intra_costs`, `main.tex:988`). -/
theorem expected_cssSerialCost_eq_intraSubcircuitCost (N nc : ℕ) (θ : ℝ≥0) (hθ : θ ≤ 1)
    (th td : ℝ) :
    (∑ ω : Fin nc → Bool, (serialSkipLaw θ hθ nc ω).toReal * cssSerialCost N th td ω) =
      intraSubcircuitCost N nc (θ : ℝ) th td := by
  classical
  have hpart : ∀ ω : Fin nc → Bool,
      (serialSkipLaw θ hθ nc ω).toReal * cssSerialCost N th td ω =
        (∑ k : Fin nc, if firstTriggered ω k then
          (serialSkipLaw θ hθ nc ω).toReal * (((k.val + 1 : ℕ) : ℝ) * (5 * th) + td) else 0) +
        (if noneTriggered ω then (serialSkipLaw θ hθ nc ω).toReal * ((N : ℝ) * td) else 0) := by
    intro ω
    by_cases hany : anyTriggered ω
    · obtain ⟨k₀, hk₀⟩ := exists_firstTriggered_of_any hany
      have hnone : ¬ noneTriggered ω := by
        intro hn
        have := hn k₀
        rw [hk₀.2] at this
        exact absurd this (by decide)
      have hcost : cssSerialCost N th td ω = (((k₀.val + 1 : ℕ) : ℝ) * (5 * th) + td) := by
        have hex : ∃ k : Fin nc, firstTriggered ω k := ⟨k₀, hk₀⟩
        simp only [cssSerialCost, hex, ↓reduceDIte]
        have hch : Classical.choose hex = k₀ :=
          firstTriggered_unique (Classical.choose_spec hex) hk₀
        rw [hch]
      rw [hcost, ite_eq_right hnone, add_zero, Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hne
        have hnot : ¬ firstTriggered ω k := fun hk => hne (firstTriggered_unique hk hk₀)
        simp [hnot]
      · intro h
        exact absurd (Finset.mem_univ k₀) h
    · have hnone : noneTriggered ω := by
        intro j
        by_contra hnot
        have htrue : ω j = true := by
          cases hω : ω j <;> simp [hω] at hnot ⊢
        exact hany ⟨j, htrue⟩
      have hno : ¬ ∃ k : Fin nc, firstTriggered ω k := fun ⟨k, hk⟩ => hany ⟨k, hk.2⟩
      have hcost : cssSerialCost N th td ω = (N : ℝ) * td := by
        simp [cssSerialCost, hno]
      have hsum0 : (∑ k : Fin nc, if firstTriggered ω k then
          (serialSkipLaw θ hθ nc ω).toReal * (((k.val + 1 : ℕ) : ℝ) * (5 * th) + td)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hnot : ¬ firstTriggered ω k := fun hk => hno ⟨k, hk⟩
        simp [hnot]
      rw [hcost, hsum0, zero_add, ite_eq_left hnone]
  simp_rw [hpart]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hterm1 :
      (∑ k : Fin nc, ∑ ω : Fin nc → Bool, if firstTriggered ω k then
        (serialSkipLaw θ hθ nc ω).toReal * (((k.val + 1 : ℕ) : ℝ) * (5 * th) + td) else 0) =
      ∑ k ∈ Finset.range nc, (θ : ℝ) * (1 - (θ : ℝ)) ^ k *
        (((k + 1 : ℕ) : ℝ) * (5 * th) + td) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hprob := serialSkip_firstTriggered_prob θ hθ k
    rw [toOuterMeasure_apply_toReal] at hprob
    calc
      _ = (∑ ω : Fin nc → Bool, if firstTriggered ω k then
            (serialSkipLaw θ hθ nc ω).toReal else 0) *
            (((k.val + 1 : ℕ) : ℝ) * (5 * th) + td) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ω _ => ?_
            split_ifs <;> simp
      _ = (θ : ℝ) * (1 - (θ : ℝ)) ^ k.val * (((k.val + 1 : ℕ) : ℝ) * (5 * th) + td) := by
            simpa only [Set.mem_ofPred_eq] using
              congrArg (· * (((k.val + 1 : ℕ) : ℝ) * (5 * th) + td)) hprob
  have hterm2 :
      (∑ ω : Fin nc → Bool, if noneTriggered ω then
        (serialSkipLaw θ hθ nc ω).toReal * ((N : ℝ) * td) else 0) =
      (1 - (θ : ℝ)) ^ nc * ((N : ℝ) * td) := by
    have hprob := serialSkip_noneTriggered_prob θ hθ nc
    rw [toOuterMeasure_apply_toReal] at hprob
    calc
      _ = (∑ ω : Fin nc → Bool, if noneTriggered ω then
            (serialSkipLaw θ hθ nc ω).toReal else 0) * ((N : ℝ) * td) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ω _ => ?_
            split_ifs <;> simp
      _ = (1 - (θ : ℝ)) ^ nc * ((N : ℝ) * td) := by
            simpa only [Set.mem_ofPred_eq] using congrArg (· * ((N : ℝ) * td)) hprob
  rw [hterm1, hterm2, intraSubcircuitCost]

/-- **Proposition `prop:intra_costs` (`main.tex:985-993`)**: closed-form identity for the average
intra-subcircuit cost `ACC_{N, n_c}(θ)` for any nonzero trigger probability `θ ≠ 0`. -/
theorem intraSubcircuitCost_closed_form (N nc : ℕ) {θ : ℝ} (hθ : θ ≠ 0) (th td : ℝ) :
    intraSubcircuitCost N nc θ th td =
      td + 5 * th / θ + (1 - θ) ^ nc * ((N : ℝ) * td) -
        (1 - θ) ^ nc * (td + 5 * th * ((nc : ℝ) + 1 / θ)) := by
  induction nc with
  | zero =>
    simp only [intraSubcircuitCost, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      one_mul, Nat.cast_zero, zero_add]
    field_simp
    ring
  | succ n ih =>
    unfold intraSubcircuitCost at ih ⊢
    rw [Finset.sum_range_succ]
    have hsum :
        ∑ k ∈ Finset.range n, θ * (1 - θ) ^ k * (((k + 1 : ℕ) : ℝ) * (5 * th) + td) =
          td + 5 * th / θ - (1 - θ) ^ n * (td + 5 * th * ((n : ℝ) + 1 / θ)) := by
      linarith
    rw [hsum, pow_succ]
    push_cast
    field_simp
    ring

/-- **Table 1 specialization (`main.tex:581`)**: at `θ = 1 / 2`, the average CSS subcircuit cost
simplifies to `N t_d · 2^{-n_c} + t_d + 10 t_h - 2^{-n_c} (t_d + 5 t_h (n_c + 2))`. -/
theorem intraSubcircuitCost_half (N nc : ℕ) (th td : ℝ) :
    intraSubcircuitCost N nc (1 / 2 : ℝ) th td =
      (N : ℝ) * td * (2 : ℝ)⁻¹ ^ nc + td + 10 * th -
        (2 : ℝ)⁻¹ ^ nc * (td + 5 * th * ((nc : ℝ) + 2)) := by
  rw [intraSubcircuitCost_closed_form N nc (by norm_num) th td]
  have hhalf : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
  rw [hhalf]
  ring

/-- PSS average intra-subcircuit cost is at most CSS average intra-subcircuit cost
(Table 1, `main.tex:581`). -/
theorem pssIntraSubcircuitCost_le_css (N nc : ℕ) {θ th : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hth : 0 ≤ th) (td : ℝ) :
    pssIntraSubcircuitCost N nc θ th td ≤ intraSubcircuitCost N nc θ th td := by
  unfold pssIntraSubcircuitCost intraSubcircuitCost
  have hsub : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hsum :
      ∑ k ∈ Finset.range nc, θ * (1 - θ) ^ k * (((k + 1 : ℕ) : ℝ) * th + td) ≤
      ∑ k ∈ Finset.range nc, θ * (1 - θ) ^ k * (((k + 1 : ℕ) : ℝ) * (5 * th) + td) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hcoeff : 0 ≤ θ * (1 - θ) ^ k := mul_nonneg hθ0 (pow_nonneg hsub k)
    refine mul_le_mul_of_nonneg_left ?_ hcoeff
    have hk : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
    nlinarith
  linarith

/-! ## Inter-Subcircuit Costs (`main.tex:995-1023`) -/

/-- A topologically ordered finite DAG of subcircuits with non-negative intra-subcircuit costs
`acc` and per-edge skip decay factor `decay ∈ [0, 1]` representing `1 - Θ(θ)`
(`main.tex:995-1017`). -/
@[ext] structure SubcircuitDAG (n : ℕ) where
  /-- Predecessor subcircuits `P(C_v)` whose outputs feed into `C_v`. -/
  pred : Fin n → Finset (Fin n)
  /-- Acyclicity in topological order: every predecessor has strictly smaller index. -/
  acyclic : ∀ v u, u ∈ pred v → u < v
  /-- Intra-subcircuit cost `ACC(C_v)`. -/
  acc : Fin n → ℝ
  /-- Intra-subcircuit costs are non-negative. -/
  acc_nonneg : ∀ v, 0 ≤ acc v
  /-- Expected cost retention factor `1 - Θ(θ) ∈ [0, 1]`. -/
  decay : ℝ
  /-- Retention factor is non-negative. -/
  decay_nonneg : 0 ≤ decay
  /-- Retention factor is at most 1. -/
  decay_le_one : decay ≤ 1

/-- Expected accumulative time cost `EAC(C_v)` computed recursively along the DAG
(Lemma: Decay of accumulative costs, `main.tex:999-1003`). -/
noncomputable def SubcircuitDAG.eac {n : ℕ} (D : SubcircuitDAG n) (v : Fin n) : ℝ :=
  D.acc v +
    if h : (D.pred v).Nonempty then
      (D.pred v).attach.sup' (Finset.Nonempty.attach h)
        (fun u => D.decay * D.eac u.1)
    else
      0
termination_by v.val
decreasing_by
  exact D.acyclic v u.1 u.2

/-- **Lemma (Decay of accumulative costs, `main.tex:999-1003`)**: when `P(C_v)` is nonempty,
`EAC(C_v) = max_{u ∈ P(C_v)} (decay · EAC(u)) + ACC(C_v)`. -/
theorem SubcircuitDAG.eac_recurrence {n : ℕ} (D : SubcircuitDAG n) {v : Fin n}
    (hne : (D.pred v).Nonempty) :
    D.eac v = (D.pred v).sup' hne (fun u => D.decay * D.eac u) + D.acc v := by
  rw [SubcircuitDAG.eac, dite_eq_left hne, add_comm]
  congr 1
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun u _ => ?_
    exact Finset.le_sup' (f := fun w => D.decay * D.eac w) u.2
  · refine Finset.sup'_le _ _ fun u hu => ?_
    exact Finset.le_sup' (f := fun w : {x // x ∈ D.pred v} => D.decay * D.eac w.1)
      (Finset.mem_attach _ ⟨u, hu⟩)

/-- For a source subcircuit with no predecessors, `EAC(C_v) = ACC(C_v)`. -/
theorem SubcircuitDAG.eac_of_pred_empty {n : ℕ} (D : SubcircuitDAG n) {v : Fin n}
    (hemp : D.pred v = ∅) :
    D.eac v = D.acc v := by
  rw [SubcircuitDAG.eac, dite_eq_right (by simp [hemp]), add_zero]

/-- `EAC(C_v)` is always non-negative. -/
theorem SubcircuitDAG.eac_nonneg {n : ℕ} (D : SubcircuitDAG n) (v : Fin n) : 0 ≤ D.eac v := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases hne : (D.pred v).Nonempty
    · rw [D.eac_recurrence hne]
      obtain ⟨u, hu⟩ := hne
      have hlt : u.val < k := hv ▸ D.acyclic v u hu
      have hu_nonneg : 0 ≤ D.decay * D.eac u :=
        mul_nonneg D.decay_nonneg (ih u.val hlt u rfl)
      have hsup : D.decay * D.eac u ≤ (D.pred v).sup' ⟨u, hu⟩ (fun w => D.decay * D.eac w) :=
        Finset.le_sup' (f := fun w => D.decay * D.eac w) hu
      linarith [D.acc_nonneg v]
    · rw [D.eac_of_pred_empty (Finset.not_nonempty_iff_eq_empty.mp hne)]
      exact D.acc_nonneg v

/-- Exact shortest reverse-path distance to `final` (`none` if `u` cannot reach `final`), defined
by reverse topological recursion on `n - 1 - u.val`. -/
noncomputable def SubcircuitDAG.revDistOpt {n : ℕ} (D : SubcircuitDAG n) (final u : Fin n) :
    Option ℕ :=
  if u = final then
    some 0
  else
    let succs := Finset.univ.filter fun w : Fin n => u ∈ D.pred w
    let dists := succs.attach.toList.filterMap fun w =>
      (D.revDistOpt final w.1).map (· + 1)
    dists.min?
termination_by n - 1 - u.val
decreasing_by
  have hw : u ∈ D.pred w.1 := (Finset.mem_filter.mp w.2).2
  have hlt : u.val < w.1.val := D.acyclic w.1 u hw
  omega

/-- Shortest reverse depth `D(C_u)` counting from `final` backwards (`D(C_final) = 0`,
`thm:upper_bound_inter_costs`, `main.tex:1012`). Unreachable nodes default to `0`. -/
noncomputable def SubcircuitDAG.revDepth {n : ℕ} (D : SubcircuitDAG n) (final u : Fin n) : ℕ :=
  (D.revDistOpt final u).getD 0

/-- Reverse depth of the final subcircuit is `0` (`main.tex:1012`). -/
theorem SubcircuitDAG.revDepth_self {n : ℕ} (D : SubcircuitDAG n) (final : Fin n) :
    D.revDepth final final = 0 := by
  simp [SubcircuitDAG.revDepth, SubcircuitDAG.revDistOpt]

private theorem min?_le_of_mem {l : List ℕ} {a : ℕ} (ha : a ∈ l) :
    ∃ m, l.min? = some m ∧ m ≤ a := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    cases hxs : xs.min? with
    | none =>
      have hnil : xs = [] := List.min?_eq_none_iff.mp hxs
      rw [hnil, List.mem_singleton] at ha
      subst ha
      exact ⟨a, by rw [hnil]; rfl, le_rfl⟩
    | some m =>
      have hmin : (x :: xs).min? = some (min x m) := by
        simp [List.min?_cons, hxs]
      refine ⟨min x m, hmin, ?_⟩
      rcases List.mem_cons.mp ha with hax | hmem
      · subst hax
        exact min_le_left a m
      · obtain ⟨m', hm', hle⟩ := ih hmem
        rw [hxs] at hm'
        have hmEq : m = m' := Option.some.inj hm'
        exact (min_le_right x m).trans (hmEq ▸ hle)

/-- Triangle inequality for `revDistOpt`: if `u ∈ P(w)` and `w` reaches `final` in distance `d`,
then `u` reaches `final` in distance `≤ d + 1`. -/
theorem SubcircuitDAG.revDistOpt_step {n : ℕ} (D : SubcircuitDAG n) (final : Fin n)
    {u w : Fin n} (huw : u ∈ D.pred w) {d : ℕ} (hw : D.revDistOpt final w = some d) :
    ∃ d', D.revDistOpt final u = some d' ∧ d' ≤ d + 1 := by
  by_cases huf : u = final
  · subst huf
    refine ⟨0, ?_, Nat.zero_le _⟩
    rw [SubcircuitDAG.revDistOpt, ite_eq_left rfl]
  · rw [SubcircuitDAG.revDistOpt, ite_eq_right huf]
    have hw_mem : w ∈ Finset.univ.filter (fun w' : Fin n => u ∈ D.pred w') :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw⟩
    have hmem : d + 1 ∈
        ((Finset.univ.filter (fun w' : Fin n => u ∈ D.pred w')).attach.toList).filterMap
          (fun w' => (D.revDistOpt final w'.1).map (· + 1)) := by
      rw [List.mem_filterMap]
      refine ⟨⟨w, hw_mem⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), ?_⟩
      simp [hw]
    exact min?_le_of_mem hmem

/-- A valid directed path in `D`: a nonempty list of vertices where each consecutive pair
`(u, w)` satisfies `u ∈ D.pred w`. -/
def SubcircuitDAG.IsPath {n : ℕ} (D : SubcircuitDAG n) : List (Fin n) → Prop
  | [] => False
  | [_] => True
  | u :: w :: rest => u ∈ D.pred w ∧ D.IsPath (w :: rest)

/-- Any valid path in an acyclic DAG is strictly increasing in vertex index, hence
duplicate-free. -/
private theorem SubcircuitDAG.isPath_lt_head {n : ℕ} (D : SubcircuitDAG n) :
    ∀ {u : Fin n} {rest : List (Fin n)}, D.IsPath (u :: rest) → ∀ x ∈ rest, u < x
  | _, [], _, _, hx => by simp at hx
  | u, w :: rest, ⟨huw, hrest⟩, x, hx => by
    rcases List.mem_cons.mp hx with hxw | hx'
    · subst hxw
      exact D.acyclic x u huw
    · exact lt_trans (D.acyclic w u huw) (D.isPath_lt_head hrest x hx')

private theorem SubcircuitDAG.isPath_nodup {n : ℕ} (D : SubcircuitDAG n) :
    ∀ {p : List (Fin n)}, D.IsPath p → p.Nodup
  | [], h => False.elim h
  | [_], _ => List.nodup_singleton _
  | u :: w :: rest, h => by
    rw [List.nodup_cons]
    refine ⟨fun hu => ?_, D.isPath_nodup h.2⟩
    exact lt_irrefl u (D.isPath_lt_head h u hu)

/-- Weighted path cost `∑_{j=0}^{r} decay^{r - j} · ACC(p_j)` along a directed path `p`. -/
def SubcircuitDAG.pathCost {n : ℕ} (D : SubcircuitDAG n) : List (Fin n) → ℝ
  | [] => 0
  | [v] => D.acc v
  | u :: w :: rest => D.decay ^ (rest.length + 1) * D.acc u + D.pathCost (w :: rest)

/-- `pathCost` under appending a successor vertex `v` at the end of a nonempty path `p`. -/
private theorem SubcircuitDAG.pathCost_append_singleton {n : ℕ} (D : SubcircuitDAG n)
    (v : Fin n) : ∀ (p : List (Fin n)), p ≠ [] →
      D.pathCost (p ++ [v]) = D.decay * D.pathCost p + D.acc v
  | [], h => absurd rfl h
  | [u], _ => by
    simp [SubcircuitDAG.pathCost, pow_one]
  | u :: w :: rest, _ => by
    have ih := D.pathCost_append_singleton v (w :: rest) (List.cons_ne_nil _ _)
    simp only [List.cons_append, SubcircuitDAG.pathCost, List.length_append,
      List.length_singleton] at ih ⊢
    rw [ih, pow_succ']
    ring

/-- Appending a successor `v` with `p.getLast ∈ D.pred v` preserves `IsPath`. -/
private theorem SubcircuitDAG.isPath_append_singleton {n : ℕ} (D : SubcircuitDAG n)
    (v : Fin n) : ∀ (p : List (Fin n)) (hp : p ≠ []),
      D.IsPath p → p.getLast hp ∈ D.pred v → D.IsPath (p ++ [v])
  | [], hp, _, _ => absurd rfl hp
  | [_], _, _, hu => ⟨hu, trivial⟩
  | _ :: w :: rest, _, ⟨huw, hrest⟩, hlast =>
    ⟨huw, D.isPath_append_singleton v (w :: rest) (List.cons_ne_nil _ _) hrest hlast⟩

/-- Every `D.eac v` is realized as the weighted cost `D.pathCost p` of some valid directed path
`p` ending at `v`. -/
theorem SubcircuitDAG.exists_path_eac_eq {n : ℕ} (D : SubcircuitDAG n) (v : Fin n) :
    ∃ (p : List (Fin n)) (hp : p ≠ []),
      D.IsPath p ∧ p.getLast hp = v ∧ D.eac v = D.pathCost p := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases hne : (D.pred v).Nonempty
    · rw [D.eac_recurrence hne]
      obtain ⟨u, hu, hmax⟩ :=
        Finset.exists_mem_eq_sup' hne (fun w => D.decay * D.eac w)
      have hlt : u.val < k := hv ▸ D.acyclic v u hu
      obtain ⟨p, hp, hpath, hlast, heac⟩ := ih u.val hlt u rfl
      refine ⟨p ++ [v], List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil v []),
        D.isPath_append_singleton v p hp hpath (hlast.symm ▸ hu),
        List.getLast_append_singleton p, ?_⟩
      rw [D.pathCost_append_singleton v p hp, ← heac, hmax]
    · refine ⟨[v], List.cons_ne_nil _ _, trivial, rfl, ?_⟩
      rw [D.eac_of_pred_empty (Finset.not_nonempty_iff_eq_empty.mp hne)]
      rfl

/-- Every vertex on a path ending at `final` has `revDistOpt final` at most its distance to the
end of the path, hence its term in `pathCost` is at most `decay^(revDepth final u) · acc u`. -/
private theorem SubcircuitDAG.pathCost_le_list_sum {n : ℕ} (D : SubcircuitDAG n) (final : Fin n) :
    ∀ (p : List (Fin n)) (hp : p ≠ []), D.IsPath p → p.getLast hp = final →
      (∃ d, D.revDistOpt final (p.head hp) = some d ∧ d ≤ p.length - 1) ∧
      D.pathCost p ≤ (p.map fun u => D.decay ^ (D.revDepth final u) * D.acc u).sum
  | [], hp, _, _ => absurd rfl hp
  | [v], _, _, hlast => by
    simp only [List.getLast_singleton] at hlast
    subst hlast
    refine ⟨⟨0, by simp [SubcircuitDAG.revDistOpt], le_rfl⟩, ?_⟩
    simp [SubcircuitDAG.pathCost, D.revDepth_self]
  | u :: w :: rest, _, ⟨huw, hrest⟩, hlast => by
    have hlast' : (w :: rest).getLast (List.cons_ne_nil _ _) = final := hlast
    obtain ⟨⟨dw, hdw, hdw_le⟩, hcost_le⟩ :=
      D.pathCost_le_list_sum final (w :: rest) (List.cons_ne_nil _ _) hrest hlast'
    obtain ⟨du, hdu, hdu_le⟩ := D.revDistOpt_step final huw hdw
    have hdu_bound : du ≤ rest.length + 1 := by
      simp only [List.length_cons] at hdw_le
      omega
    refine ⟨⟨du, hdu, by simp only [List.length_cons]; omega⟩, ?_⟩
    have hrev_eq : D.revDepth final u = du := by
      simp [SubcircuitDAG.revDepth, hdu]
    have hpow : D.decay ^ (rest.length + 1) ≤ D.decay ^ (D.revDepth final u) := by
      rw [hrev_eq]
      exact pow_le_pow_of_le_one D.decay_nonneg D.decay_le_one hdu_bound
    have hhead : D.decay ^ (rest.length + 1) * D.acc u ≤
        D.decay ^ (D.revDepth final u) * D.acc u :=
      mul_le_mul_of_nonneg_right hpow (D.acc_nonneg u)
    change D.decay ^ (rest.length + 1) * D.acc u + D.pathCost (w :: rest) ≤
      D.decay ^ (D.revDepth final u) * D.acc u +
        ((w :: rest).map fun x => D.decay ^ (D.revDepth final x) * D.acc x).sum
    exact add_le_add hhead hcost_le

/-- **Theorem `thm:upper_bound_inter_costs` (`main.tex:1010-1017`)**: the expected accumulative
time cost `EAC(C_final)` of any subcircuit DAG is bounded above by the depth-decayed sum
`∑_i decay^{D(C_i)} · ACC(C_i)`. -/
theorem SubcircuitDAG.eac_le_weighted_sum {n : ℕ} (D : SubcircuitDAG n) (final : Fin n) :
    D.eac final ≤ ∑ i : Fin n, D.decay ^ (D.revDepth final i) * D.acc i := by
  classical
  obtain ⟨p, hp, hpath, hlast, heac⟩ := D.exists_path_eac_eq final
  have hle := (D.pathCost_le_list_sum final p hp hpath hlast).2
  have hnodup : p.Nodup := D.isPath_nodup hpath
  let f : Fin n → ℝ := fun u => D.decay ^ (D.revDepth final u) * D.acc u
  have hlist : (p.map f).sum = ∑ u ∈ p.toFinset, f u :=
    (List.sum_toFinset f hnodup).symm
  have hsub : ∑ u ∈ p.toFinset, f u ≤ ∑ u : Fin n, f u :=
    Finset.sum_le_univ_sum_of_nonneg fun u =>
      mul_nonneg (pow_nonneg D.decay_nonneg _) (D.acc_nonneg u)
  rw [heac]
  exact hle.trans (hlist ▸ hsub)

/-! ## Corollary: Deeper Circuits Benefit More (`main.tex:1021-1023`) -/

/-- A linear chain DAG `0 → 1 → … → d` of `d + 1` subcircuits with uniform intra-subcircuit
cost `a ≥ 0` and decay factor `ρ ∈ [0, 1]`. -/
def chainDAG (d : ℕ) (a ρ : ℝ) (ha : 0 ≤ a) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    SubcircuitDAG (d + 1) where
  pred v :=
    if h : 0 < v.val then ({(⟨v.val - 1, by omega⟩ : Fin (d + 1))} : Finset (Fin (d + 1)))
    else ∅
  acyclic v u hu := by
    split_ifs at hu with h
    · have huval : u.val = v.val - 1 := congrArg Fin.val (Finset.mem_singleton.mp hu)
      exact Fin.lt_def.mpr (by omega)
    · simp at hu
  acc _ := a
  acc_nonneg _ := ha
  decay := ρ
  decay_nonneg := hρ0
  decay_le_one := hρ1

/-- Exact `EAC` at node `k` in a uniform linear chain DAG is the geometric sum
`a · ∑_{j=0}^k ρ^j`. -/
theorem chainDAG_eac_eq (d : ℕ) {a ρ : ℝ} (ha : 0 ≤ a) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (k : Fin (d + 1)) :
    (chainDAG d a ρ ha hρ0 hρ1).eac k = a * ∑ j ∈ Finset.range (k.val + 1), ρ ^ j := by
  induction hk : k.val generalizing k with
  | zero =>
    have hemp : (chainDAG d a ρ ha hρ0 hρ1).pred k = ∅ := by
      dsimp only [chainDAG]
      rw [dite_eq_right (by omega)]
    rw [(chainDAG d a ρ ha hρ0 hρ1).eac_of_pred_empty hemp]
    simp [chainDAG]
  | succ m ih =>
    have hpos : 0 < k.val := by omega
    let prev : Fin (d + 1) := ⟨m, by omega⟩
    have hpred : (chainDAG d a ρ ha hρ0 hρ1).pred k = {prev} := by
      dsimp only [chainDAG]
      rw [dite_eq_left hpos]
      congr 1
      apply Fin.ext
      simp only [prev]
      omega
    have hne : ((chainDAG d a ρ ha hρ0 hρ1).pred k).Nonempty := by
      rw [hpred]
      exact Finset.singleton_nonempty prev
    rw [(chainDAG d a ρ ha hρ0 hρ1).eac_recurrence hne]
    simp only [hpred, Finset.sup'_singleton]
    have hprev := ih prev rfl
    rw [hprev]
    change ρ * (a * ∑ j ∈ Finset.range (m + 1), ρ ^ j) + a =
      a * ∑ j ∈ Finset.range (m + 1 + 1), ρ ^ j
    rw [Finset.sum_range_succ' (fun j => ρ ^ j) (m + 1), pow_zero, mul_add, mul_one,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hsum_eq :
        ∑ x ∈ Finset.range (m + 1), ρ * (a * ρ ^ x) =
        ∑ x ∈ Finset.range (m + 1), a * ρ ^ (x + 1) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_succ']
      ring
    rw [hsum_eq]

/-- Relative accumulative cost ratio `EAC(C_final) / ∑_i ACC(C_i)` for a uniform chain of `d + 1`
subcircuits equals `(∑_{j=0}^d ρ^j) / (d + 1)`. -/
@[expose] noncomputable def chainRelativeCost (ρ : ℝ) (d : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (d + 1), ρ ^ j) / ((d + 1 : ℕ) : ℝ)

/-- For positive uniform cost `a > 0`, the ratio of `EAC(C_final)` to total unskipped cost
`∑_i ACC(C_i)` in `chainDAG` equals `chainRelativeCost ρ d`. -/
theorem chainDAG_relativeCost_eq (d : ℕ) {a ρ : ℝ} (ha : 0 < a) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (chainDAG d a ρ ha.le hρ0 hρ1).eac (Fin.last d) /
      (∑ i : Fin (d + 1), (chainDAG d a ρ ha.le hρ0 hρ1).acc i) =
    chainRelativeCost ρ d := by
  rw [chainDAG_eac_eq d ha.le hρ0 hρ1 (Fin.last d)]
  simp only [Fin.val_last, chainDAG, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, chainRelativeCost]
  have ha0 : a ≠ 0 := ne_of_gt ha
  field_simp [ha0]

/-- **Corollary (`main.tex:1021-1023`)**: for any nontrivial skip decay `0 ≤ ρ < 1`, the relative
cost ratio `EAC(C_final) / ∑_i ACC(C_i)` of a uniform chain circuit is **strictly decreasing** in
depth `d`, showing quantitatively that deeper circuits benefit strictly more from skipping
schemes. -/
theorem chainRelativeCost_strictAnti {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    StrictAnti (chainRelativeCost ρ) := by
  refine strictAnti_nat_of_succ_lt fun d => ?_
  unfold chainRelativeCost
  have hd1 : (0 : ℝ) < (d + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  have hd2 : (0 : ℝ) < (d + 2 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos (d + 1))
  rw [div_lt_div_iff₀ hd2 hd1, Finset.sum_range_succ]
  have hsum_lt :
      ∑ _j ∈ Finset.range (d + 1), ρ ^ (d + 1) < ∑ j ∈ Finset.range (d + 1), ρ ^ j := by
    refine Finset.sum_lt_sum (fun j hj => ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos d), ?_⟩
    · have hjlt : j ≤ d + 1 := Nat.le_of_lt (Finset.mem_range.mp hj)
      exact pow_le_pow_of_le_one hρ0 hρ1.le hjlt
    · rw [pow_zero]
      exact pow_lt_one₀ hρ0 hρ1 (Nat.succ_ne_zero d)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
  have hcast : ((d + 2 : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  nlinarith

/-- As depth `d → ∞`, the relative cost ratio `EAC(C_final) / ∑_i ACC(C_i)` vanishes for any
nontrivial skip decay `0 ≤ ρ < 1` (`main.tex:1021-1023`). -/
theorem chainRelativeCost_tendsto_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (chainRelativeCost ρ) atTop (nhds 0) := by
  have hpos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hle : ∀ d : ℕ, 0 ≤ chainRelativeCost ρ d ∧
      chainRelativeCost ρ d ≤ (1 - ρ)⁻¹ / ((d + 1 : ℕ) : ℝ) := by
    intro d
    unfold chainRelativeCost
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun j _ => pow_nonneg hρ0 j) (Nat.cast_nonneg _)
    · gcongr
      have hgeom : ∑ j ∈ Finset.range (d + 1), ρ ^ j = (1 - ρ ^ (d + 1)) / (1 - ρ) := by
        rw [geom_sum_eq (ne_of_lt hρ1) (d + 1)]
        have hne1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hρ1)
        have hne2 : 1 - ρ ≠ 0 := ne_of_gt hpos
        field_simp [hne1, hne2]
        ring
      rw [hgeom, div_eq_mul_inv]
      have hpow : 0 ≤ ρ ^ (d + 1) := pow_nonneg hρ0 (d + 1)
      nlinarith [inv_pos.mpr hpos]
  refine squeeze_zero (fun d => (hle d).1) (fun d => (hle d).2) ?_
  have ht : Tendsto (fun d : ℕ => ((d : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa only [div_eq_mul_inv, Nat.cast_add, Nat.cast_one, mul_zero] using
    ht.const_mul (1 - ρ)⁻¹

end Papers.arxiv_2312_02514
