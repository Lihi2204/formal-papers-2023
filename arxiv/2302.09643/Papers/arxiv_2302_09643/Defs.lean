module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rick Durrett, "Triple birthday matches in
   the Senate: Lies, damned lies and chatGPT", arXiv:2302.09643 (v1),
   https://arxiv.org/abs/2302.09643. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Probability.UniformOn

/-!
# Definitions for Exact Double and Triple Birthday Distributions

This module defines the sample-space events, exact multiplicity counts, and closed-form
combinatorial probability expressions studied in Rick Durrett,
*Triple birthday matches in the Senate: Lies, damned lies and chatGPT* (`arXiv:2302.09643v1`),
stated on the canonical `Mathlib` uniform sample spaces `uniformOn (Set.univ : Set (ι → κ))`
and `Fin n → Fin d`.

## Main declarations

- `Papers.«arxiv-2302.09643».pairMatchEvent`, `Papers.«arxiv-2302.09643».tripleMatchEvent`:
  pair and triple coincidence events `f i = f j` and `f i = f j ∧ f j = f k`.
- `Papers.«arxiv-2302.09643».exactDayMatchEvent`,
  `Papers.«arxiv-2302.09643».exactSubsetMatchEvent`,
  `Papers.«arxiv-2302.09643».exactMatchCount`: exact `r`-fold birthday events on a given day `b`
  or on a prescribed subset `S` of people, and the total count of days with multiplicity `r`.
- `Papers.«arxiv-2302.09643».tripleIncExcTerm`,
  `Papers.«arxiv-2302.09643».bonferroniUpper`,
  `Papers.«arxiv-2302.09643».bonferroniLower`: inclusion-exclusion terms `q_k(n, d)` and
  alternating Bonferroni bounds `u_m(n, d)`, `v_m(n, d)` for triple birthdays.
- `Papers.«arxiv-2302.09643».hockingSchwetmanProb`: Hocking–Schwetman probability `p_k(n, d)` of
  having `k` double birthdays and no triple or higher matches.
- `Papers.«arxiv-2302.09643».mckinneyProfileProb`: McKinney's occupancy-profile probability
  `P_n(n_1, ..., n_{r-1})`.
- `Papers.«arxiv-2302.09643».exactTripleProb`: exact probability `τ_k(n, d)` that there are
  `k` triple birthdays among `n` people with `d` equally likely birthdays.

## Source correspondence

- `SenateBD.tex` (`arXiv:2302.09643v1`):
  - Section 1 (lines 114–153): `pairMatchEvent`, `tripleMatchEvent`, `exactDayMatchEvent`.
  - Section 2.1 (lines 174–233): `exactSubsetMatchEvent` (for `S.card = 3`),
    `exactMatchCount` (for `r = 3`), `tripleIncExcTerm`, `bonferroniUpper`, `bonferroniLower`.
  - Section 2.2 (lines 238–295): `exactSubsetMatchEvent` (for `S.card = 2`),
    `exactMatchCount` (for `r = 2`), `hockingSchwetmanProb`.
  - Section 2.3 (lines 307–357): `mckinneyProfileProb`, `exactTripleProb`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2302_09643

/-! ### Coincidence and Exact Multiplicity Events -/

section Events

/-- The event that individuals `i` and `j` share the same birthday in `f : ι → κ`. -/
def pairMatchEvent {ι κ : Type*} (i j : ι) : Set (ι → κ) :=
  {f | f i = f j}

theorem pairMatchEvent_def {ι κ : Type*} (i j : ι) :
    pairMatchEvent i j = ({f | f i = f j} : Set (ι → κ)) := by
  rfl

@[simp, grind =]
theorem mem_pairMatchEvent_iff {ι κ : Type*} {i j : ι} {f : ι → κ} :
    f ∈ pairMatchEvent i j ↔ f i = f j := by
  exact Iff.rfl

@[simp]
theorem pairMatchEvent_self {ι κ : Type*} (i : ι) :
    pairMatchEvent (κ := κ) i i = Set.univ := by
  ext f; simp

theorem pairMatchEvent_comm {ι κ : Type*} (i j : ι) :
    pairMatchEvent (κ := κ) i j = pairMatchEvent j i := by
  ext f; simp [eq_comm]

/-- The event that individuals `i`, `j`, and `k` all share the same birthday in `f : ι → κ`. -/
def tripleMatchEvent {ι κ : Type*} (i j k : ι) : Set (ι → κ) :=
  {f | f i = f j ∧ f j = f k}

theorem tripleMatchEvent_def {ι κ : Type*} (i j k : ι) :
    tripleMatchEvent i j k = ({f | f i = f j ∧ f j = f k} : Set (ι → κ)) := by
  rfl

@[grind =]
theorem mem_tripleMatchEvent_iff {ι κ : Type*} {i j k : ι} {f : ι → κ} :
    f ∈ tripleMatchEvent i j k ↔ f i = f j ∧ f j = f k := by
  exact Iff.rfl

theorem tripleMatchEvent_eq_inter {ι κ : Type*} (i j k : ι) :
    tripleMatchEvent (κ := κ) i j k = pairMatchEvent i j ∩ pairMatchEvent j k := by
  rfl

/-- The event `B^r_b` that day `b : κ` is the birthday of **exactly** `r` individuals in `ι`. -/
def exactDayMatchEvent {ι κ : Type*} (r : ℕ) (b : κ) : Set (ι → κ) :=
  {f | {i : ι | f i = b}.ncard = r}

theorem exactDayMatchEvent_def {ι κ : Type*} (r : ℕ) (b : κ) :
    exactDayMatchEvent r b = ({f | {i : ι | f i = b}.ncard = r} : Set (ι → κ)) := by
  rfl

@[simp, grind =]
theorem mem_exactDayMatchEvent_iff {ι κ : Type*} {r : ℕ} {b : κ} {f : ι → κ} :
    f ∈ exactDayMatchEvent r b ↔ {i : ι | f i = b}.ncard = r := by
  exact Iff.rfl

/-- Finite-filter characterization of `exactDayMatchEvent` when `ι` is finite and `κ` has
decidable equality. -/
theorem mem_exactDayMatchEvent_iff_filter_card {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {r : ℕ} {b : κ} {f : ι → κ} :
    f ∈ exactDayMatchEvent r b ↔ (Finset.univ.filter fun i : ι ↦ f i = b).card = r := by
  rw [mem_exactDayMatchEvent_iff]
  have hset : {i : ι | f i = b} = ((Finset.univ.filter fun i : ι ↦ f i = b) : Set ι) := by
    ext i; simp
  rw [hset, Set.ncard_coe_finset]

/-- The event that the individuals in `S : Finset ι` share a common birthday that is not shared by
any individual outside `S`. -/
def exactSubsetMatchEvent {ι κ : Type*} (S : Finset ι) : Set (ι → κ) :=
  {f | ∃ b : κ, ∀ i : ι, f i = b ↔ i ∈ S}

theorem exactSubsetMatchEvent_def {ι κ : Type*} (S : Finset ι) :
    exactSubsetMatchEvent S = ({f | ∃ b : κ, ∀ i : ι, f i = b ↔ i ∈ S} : Set (ι → κ)) := by
  rfl

@[simp, grind =]
theorem mem_exactSubsetMatchEvent_iff {ι κ : Type*} {S : Finset ι} {f : ι → κ} :
    f ∈ exactSubsetMatchEvent S ↔ ∃ b : κ, ∀ i : ι, f i = b ↔ i ∈ S := by
  exact Iff.rfl

/-- Alternative two-part formulation of `exactSubsetMatchEvent` for nonempty subsets `S`:
all members of `S` share a birthday, and no member outside `S` shares that birthday. -/
theorem mem_exactSubsetMatchEvent_iff_nonempty {ι κ : Type*} {S : Finset ι} (hS : S.Nonempty)
    {f : ι → κ} :
    f ∈ exactSubsetMatchEvent S ↔
      (∃ b : κ, ∀ i ∈ S, f i = b) ∧ (∀ i ∉ S, ∀ j ∈ S, f i ≠ f j) := by
  rw [mem_exactSubsetMatchEvent_iff]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨⟨b, fun i hi ↦ (hb i).mpr hi⟩, fun i hi j hj hEq ↦ ?_⟩
    have hjb : f j = b := (hb j).mpr hj
    exact hi ((hb i).mp (hEq.trans hjb))
  · rintro ⟨⟨b, hb⟩, hout⟩
    refine ⟨b, fun i ↦ ⟨fun hfi ↦ ?_, hb i⟩⟩
    by_contra hi
    obtain ⟨j, hj⟩ := hS
    exact hout i hi j hj (hfi.trans (hb j hj).symm)

/-- If `f ∈ exactSubsetMatchEvent S` and `S` is nonempty, the shared birthday `b` is unique and
the fiber `{i | f i = b}` has cardinality `S.card`. -/
theorem exactDayMatchEvent_of_exactSubsetMatchEvent {ι κ : Type*} {S : Finset ι} (hS : S.Nonempty)
    {f : ι → κ} (hf : f ∈ exactSubsetMatchEvent S) :
    ∃! b : κ, (∀ i ∈ S, f i = b) ∧ f ∈ exactDayMatchEvent S.card b := by
  obtain ⟨b, hb⟩ := mem_exactSubsetMatchEvent_iff.mp hf
  refine ⟨b, ⟨fun i hi ↦ (hb i).mpr hi, ?_⟩, fun b' ⟨hb', _⟩ ↦ ?_⟩
  · rw [mem_exactDayMatchEvent_iff]
    have hset : {i : ι | f i = b} = (S : Set ι) := by
      ext i; exact hb i
    rw [hset, Set.ncard_coe_finset]
  · obtain ⟨i, hi⟩ := hS
    exact (hb' i hi).symm.trans ((hb i).mpr hi)

/-- Two distinct subsets cannot both be exact birthday fibers of the same map `f`. -/
theorem disjoint_of_mem_exactSubsetMatchEvent {ι κ : Type*} {S₁ S₂ : Finset ι}
    (hne : S₁ ≠ S₂) {f : ι → κ}
    (hf₁ : f ∈ exactSubsetMatchEvent S₁) (hf₂ : f ∈ exactSubsetMatchEvent S₂) :
    Disjoint S₁ S₂ := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  obtain ⟨b₁, hb₁⟩ := mem_exactSubsetMatchEvent_iff.mp hf₁
  obtain ⟨b₂, hb₂⟩ := mem_exactSubsetMatchEvent_iff.mp hf₂
  have hbEq : b₁ = b₂ := ((hb₁ i).mpr hi₁).symm.trans ((hb₂ i).mpr hi₂)
  apply hne
  ext j
  rw [← hb₁ j, ← hb₂ j, hbEq]

/-- The number of birthdays in `κ` shared by **exactly** `r` individuals under `f : ι → κ`.
For `r = 3` this is the triple-birthday count `T(f)`, and for `r = 2` this is the double-birthday
count `D(f)`. -/
def exactMatchCount {ι κ : Type*} (r : ℕ) (f : ι → κ) : ℕ :=
  {b : κ | {i : ι | f i = b}.ncard = r}.ncard

theorem exactMatchCount_def {ι κ : Type*} (r : ℕ) (f : ι → κ) :
    exactMatchCount r f = {b : κ | {i : ι | f i = b}.ncard = r}.ncard := by
  rfl

/-- Finite-filter formula for `exactMatchCount`. -/
theorem exactMatchCount_eq_filter_card {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (r : ℕ) (f : ι → κ) :
    exactMatchCount r f =
      (Finset.univ.filter fun b : κ ↦ (Finset.univ.filter fun i : ι ↦ f i = b).card = r).card := by
  rw [exactMatchCount_def]
  have hset :
      {b : κ | {i : ι | f i = b}.ncard = r} =
        ((Finset.univ.filter fun b : κ ↦
          (Finset.univ.filter fun i : ι ↦ f i = b).card = r) : Set κ) := by
    ext b
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    have hfib : {i : ι | f i = b} = ((Finset.univ.filter fun i : ι ↦ f i = b) : Set ι) := by
      ext i; simp
    rw [hfib, Set.ncard_coe_finset]
  rw [hset, Set.ncard_coe_finset]

/-- Sum-of-indicators identity `(exactMatchCount r f : ℝ) = ∑ b : κ, 1_{B^r_b}(f)`. -/
theorem exactMatchCount_cast_eq_sum_dayIndicator {ι κ : Type*} [Fintype κ] (r : ℕ) (f : ι → κ) :
    (exactMatchCount r f : ℝ) =
      ∑ b : κ, Set.indicator (exactDayMatchEvent r b) (fun _ ↦ (1 : ℝ)) f := by
  classical
  rw [exactMatchCount_def]
  have hset : {b : κ | {i : ι | f i = b}.ncard = r} =
      ((Finset.univ.filter fun b : κ ↦ f ∈ exactDayMatchEvent r b) : Set κ) := by
    ext b
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_exactDayMatchEvent_iff]
  rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : f ∈ exactDayMatchEvent r b <;> simp [hb]

/-- Subset-indicator decomposition for `r ≥ 1`: every day with multiplicity `r` corresponds
bijectively to its `r`-element fiber subset `S ⊆ ι`, so `exactMatchCount r f` equals the sum of
indicators of `exactSubsetMatchEvent S` over all `S` with `S.card = r`. -/
theorem exactMatchCount_cast_eq_sum_subsetIndicator {ι κ : Type*} [Fintype ι] [Finite κ]
    {r : ℕ} (hr : 1 ≤ r) (f : ι → κ) :
    (exactMatchCount r f : ℝ) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card = r),
        Set.indicator (exactSubsetMatchEvent S) (fun _ ↦ (1 : ℝ)) f := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  rw [exactMatchCount_eq_filter_card]
  have hsum :
      (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card = r),
        Set.indicator (exactSubsetMatchEvent S) (fun _ ↦ (1 : ℝ)) f) =
        (((Finset.univ.filter (fun S : Finset ι ↦ S.card = r)).filter
          (fun S : Finset ι ↦ f ∈ exactSubsetMatchEvent S)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hS : f ∈ exactSubsetMatchEvent S <;> simp [hS]
  rw [hsum]
  congr 1
  symm
  refine Finset.card_bij
    (fun S hS ↦ f (Classical.choose (Finset.card_pos.mp
      (by rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2]; omega))))
    ?_ ?_ ?_
  · intro S hS
    obtain ⟨hS₁, hfS⟩ := Finset.mem_filter.mp hS
    obtain ⟨_, hcard⟩ := Finset.mem_filter.mp hS₁
    obtain ⟨b, hb⟩ := mem_exactSubsetMatchEvent_iff.mp hfS
    have hSpos : 0 < S.card := by omega
    have hmem : Classical.choose (Finset.card_pos.mp hSpos) ∈ S :=
      Classical.choose_spec (Finset.card_pos.mp hSpos)
    have hfb : f (Classical.choose (Finset.card_pos.mp hSpos)) = b := (hb _).mpr hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfb]
    have hfib : (Finset.univ.filter fun i : ι ↦ f i = b) = S := by
      ext i; simp [hb i]
    rw [hfib, hcard]
  · intro S₁ hS₁ S₂ hS₂ hEq
    obtain ⟨hS₁', hf₁⟩ := Finset.mem_filter.mp hS₁
    obtain ⟨hS₂', hf₂⟩ := Finset.mem_filter.mp hS₂
    obtain ⟨_, hcard₁⟩ := Finset.mem_filter.mp hS₁'
    obtain ⟨_, hcard₂⟩ := Finset.mem_filter.mp hS₂'
    obtain ⟨b₁, hb₁⟩ := mem_exactSubsetMatchEvent_iff.mp hf₁
    obtain ⟨b₂, hb₂⟩ := mem_exactSubsetMatchEvent_iff.mp hf₂
    have hS₁pos : 0 < S₁.card := by omega
    have hS₂pos : 0 < S₂.card := by omega
    have hfb₁ : f (Classical.choose (Finset.card_pos.mp hS₁pos)) = b₁ :=
      (hb₁ _).mpr (Classical.choose_spec (Finset.card_pos.mp hS₁pos))
    have hfb₂ : f (Classical.choose (Finset.card_pos.mp hS₂pos)) = b₂ :=
      (hb₂ _).mpr (Classical.choose_spec (Finset.card_pos.mp hS₂pos))
    have hbEq : b₁ = b₂ := hfb₁.symm.trans (hEq.trans hfb₂)
    ext i
    rw [← hb₁ i, ← hb₂ i, hbEq]
  · intro b hb
    obtain ⟨_, hcard⟩ := Finset.mem_filter.mp hb
    let S : Finset ι := Finset.univ.filter fun i : ι ↦ f i = b
    have hSmem : S ∈ (Finset.univ.filter (fun S' : Finset ι ↦ S'.card = r)).filter
        (fun S' ↦ f ∈ exactSubsetMatchEvent S') := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_exactSubsetMatchEvent_iff]
      refine ⟨hcard, b, fun i ↦ ?_⟩
      simp [S]
    refine ⟨S, hSmem, ?_⟩
    have hSpos : 0 < S.card := by
      change 0 < (Finset.univ.filter fun i : ι ↦ f i = b).card
      omega
    have hmem : Classical.choose (Finset.card_pos.mp hSpos) ∈ S :=
      Classical.choose_spec (Finset.card_pos.mp hSpos)
    exact (Finset.mem_filter.mp hmem).2

end Events

/-! ### Closed-Form Combinatorial Probabilities -/

section Formulas

/-- The `k`-th inclusion-exclusion term `q_k(n, d)` for the probability of at least one exact
triple birthday among `n` individuals with `d` equally likely birthdays:
`q_k(n, d) = (1 / k!) * (∏_{j=0}^{k-1} C(n - 3j, 3)) * P_{d, k} * (d - k)^{n - 3k} / d^n`. -/
def tripleIncExcTerm (n d k : ℕ) : ℝ :=
  (1 / (k.factorial : ℝ)) *
    (∏ j ∈ Finset.range k, ((n - 3 * j).choose 3 : ℝ)) *
    (((d.descFactorial k : ℝ) * ((d - k : ℕ) : ℝ) ^ (n - 3 * k)) / (d : ℝ) ^ n)

theorem tripleIncExcTerm_def (n d k : ℕ) :
    tripleIncExcTerm n d k =
      (1 / (k.factorial : ℝ)) *
        (∏ j ∈ Finset.range k, ((n - 3 * j).choose 3 : ℝ)) *
        (((d.descFactorial k : ℝ) * ((d - k : ℕ) : ℝ) ^ (n - 3 * k)) / (d : ℝ) ^ n) := by
  rfl

@[simp]
theorem tripleIncExcTerm_zero (n : ℕ) {d : ℕ} (hd : 0 < d) :
    tripleIncExcTerm n d 0 = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  simp [tripleIncExcTerm_def, div_self (pow_ne_zero n hd0)]

/-- The `m`-th Bonferroni upper bound `u_m(n, d) = ∑_{k=1}^{2m-1} (-1)^{k-1} q_k(n, d)` for the
probability of at least one exact triple birthday. -/
def bonferroniUpper (n d m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (2 * m - 1), (-1 : ℝ) ^ (k - 1) * tripleIncExcTerm n d k

theorem bonferroniUpper_def (n d m : ℕ) :
    bonferroniUpper n d m =
      ∑ k ∈ Finset.Icc 1 (2 * m - 1), (-1 : ℝ) ^ (k - 1) * tripleIncExcTerm n d k := by
  rfl

/-- The `m`-th Bonferroni lower bound `v_m(n, d) = ∑_{k=1}^{2m} (-1)^{k-1} q_k(n, d)` for the
probability of at least one exact triple birthday. -/
def bonferroniLower (n d m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ (k - 1) * tripleIncExcTerm n d k

theorem bonferroniLower_def (n d m : ℕ) :
    bonferroniLower n d m =
      ∑ k ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ (k - 1) * tripleIncExcTerm n d k := by
  rfl

/-- Hocking and Schwetman's (1986) formula `p_k(n, d)` for the probability of `k` double birthdays
and no triple or higher birthday matches among `n` individuals with `d` days:
`p_k(n, d) = (1 / k!) * (∏_{j=0}^{k-1} C(n - 2j, 2)) * P_{d, n - k} / d^n`. -/
def hockingSchwetmanProb (n d k : ℕ) : ℝ :=
  (1 / (k.factorial : ℝ)) *
    (∏ j ∈ Finset.range k, ((n - 2 * j).choose 2 : ℝ)) *
    ((d.descFactorial (n - k) : ℝ) / (d : ℝ) ^ n)

theorem hockingSchwetmanProb_def (n d k : ℕ) :
    hockingSchwetmanProb n d k =
      (1 / (k.factorial : ℝ)) *
        (∏ j ∈ Finset.range k, ((n - 2 * j).choose 2 : ℝ)) *
        ((d.descFactorial (n - k) : ℝ) / (d : ℝ) ^ n) := by
  rfl

@[simp]
theorem hockingSchwetmanProb_zero (n d : ℕ) :
    hockingSchwetmanProb n d 0 = (d.descFactorial n : ℝ) / (d : ℝ) ^ n := by
  simp [hockingSchwetmanProb_def]

/-- McKinney's (1966) occupancy-profile formula `P_n(n_1, ..., n_{r-1})` for the probability that
in `n` i.i.d. uniform samples from `M` categories, for each `1 ≤ i < r` there are `c i` categories
appearing `i` times and no category appears `r` or more times:
`(n! / ∏_{i=1}^{r-1} c_i! (i!)^{c_i}) * P_{M, ∑_{i=1}^{r-1} c_i} / M^n`. -/
def mckinneyProfileProb (n M r : ℕ) (c : ℕ → ℕ) : ℝ :=
  ((n.factorial : ℝ) /
    (∏ i ∈ Finset.Ico 1 r, ((c i).factorial : ℝ) * ((i.factorial : ℝ) ^ (c i)))) *
    ((M.descFactorial (∑ i ∈ Finset.Ico 1 r, c i) : ℝ) / (M : ℝ) ^ n)

theorem mckinneyProfileProb_def (n M r : ℕ) (c : ℕ → ℕ) :
    mckinneyProfileProb n M r c =
      ((n.factorial : ℝ) /
        (∏ i ∈ Finset.Ico 1 r, ((c i).factorial : ℝ) * ((i.factorial : ℝ) ^ (c i)))) *
        ((M.descFactorial (∑ i ∈ Finset.Ico 1 r, c i) : ℝ) / (M : ℝ) ^ n) := by
  rfl

/-- Exact probability `τ_k(n, d)` that there are `k` triple birthdays (days shared by **exactly**
three individuals) in a uniform sample of `n` individuals with `d` equally likely birthdays. -/
def exactTripleProb (n d k : ℕ) : ℝ :=
  (uniformOn (Set.univ : Set (Fin n → Fin d))).real {f | exactMatchCount 3 f = k}

theorem exactTripleProb_def (n d k : ℕ) :
    exactTripleProb n d k =
      (uniformOn (Set.univ : Set (Fin n → Fin d))).real {f | exactMatchCount 3 f = k} := by
  rfl

end Formulas

end Papers.arxiv_2302_09643
