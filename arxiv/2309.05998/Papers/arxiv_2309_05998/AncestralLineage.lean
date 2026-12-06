module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Lukas Igelbrink, Jasper Ischebeck,
   "Ancestral reproductive bias in continuous time branching trees under various sampling
   schemes", arXiv:2309.05998, https://arxiv.org/abs/2309.05998, DOI:
   https://doi.org/10.1007/s00285-024-02105-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.BellmanHarrisRenewal

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Ancestral Lineage Kinematics and Spine Expectation Identities

This module develops the deterministic ancestral-lineage kinematics, canonical renewal-process
slices, and many-to-one spine expectation identities for Bellman–Harris branching processes on
`ProbabilityTheory.bhTreeMeasure`, supporting Sections 2, 4, 5, and 6 of Jan Lukas Igelbrink and
Jasper Ischebeck, *Ancestral reproductive bias in continuous-time branching trees under various
sampling schemes* (`arXiv:2309.05998`, `II.tex`).

## Main declarations

- `Papers.arxiv_2309_05998.bhLineageTimesLen`, `Papers.arxiv_2309_05998.bhLineageOffspringLen`:
  length-`j` ancestral reproduction-time and offspring-size tuples along an Ulam–Harris word `u`,
  with recursive `cons` laws, monotonicity, strict monotonicity under positive lifetimes, horizon
  bounds and offspring positivity on `ProbabilityTheory.bhAliveAtSet`, and measurability.
- `Papers.arxiv_2309_05998.bhRenewalVec`, `Papers.arxiv_2309_05998.bhRenewalSlice`:
  first `j` arrival times and the `j`-arrival time-horizon slice on the canonical i.i.d. renewal
  product space `(ℕ → ℝ≥0, Measure.infinitePi fun _ ↦ μ)`, with `cons` decomposition,
  monotonicity, slice membership characterizations, measurability, and the `j = 0` survival mass.
- `Papers.arxiv_2309_05998.lintegral_tsum_bhAliveAtSet_lineage`:
  unweighted many-to-one (spine) expectation identity for alive lineages of length `j` under
  `ProbabilityTheory.bhTreeMeasure`, requiring no moment or nonexplosion hypothesis.
- `Papers.arxiv_2309_05998.lintegral_tsum_bhAliveAtSet_lineage_pow_sub_one`:
  `s ^ (bhPopSize ω T - 1)`-weighted many-to-one spine identity for `s ∈ [0, 1]` under almost-sure
  nonexplosion `∀ᵐ ω ∂bhTreeMeasure ν μ, bhBornCount ω T < ⊤`, expressing the spine weight via
  `ProbabilityTheory.bhPGF`.
- `Papers.arxiv_2309_05998.exists_bhLineage_witness`:
  concrete non-vacuity witness for `binaryOffspringMeasure (1 / 4) 0 (3 / 4)` and `Measure.dirac 1`
  at `j = 1`, `T = 1`, `s = 1 / 2` with strictly positive spine weight.

## Source correspondence

- `II.tex`:
  - Section 2, Section 4,
    Section 5, and Section 6:
    `Papers.arxiv_2309_05998.bhLineageTimesLen`,
    `Papers.arxiv_2309_05998.bhLineageOffspringLen`,
    `Papers.arxiv_2309_05998.bhRenewalVec`, `Papers.arxiv_2309_05998.bhRenewalSlice`,
    `Papers.arxiv_2309_05998.lintegral_tsum_bhAliveAtSet_lineage`,
    `Papers.arxiv_2309_05998.lintegral_tsum_bhAliveAtSet_lineage_pow_sub_one`,
    `Papers.arxiv_2309_05998.exists_bhLineage_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2309_05998

open ProbabilityTheory

open TauCeti.Probability

/-! ### 1. Ancestral lineage kinematics -/

section LineageKinematics

/-- Reproduction times `(T_1, ..., T_j)` along the first `j` ancestors of an Ulam–Harris word `u`
in configuration `ω`, given by the death times `bhDeathTime ω (u.take i.1)` for `i : Fin j`. -/
def bhLineageTimesLen (j : ℕ) (ω : List ℕ → ℕ × ℝ≥0) (u : List ℕ) (i : Fin j) : ℝ≥0 :=
  bhDeathTime ω (u.take i.1)

/-- Definitional unfolding of `Papers.arxiv_2309_05998.bhLineageTimesLen`. -/
theorem bhLineageTimesLen_def (j : ℕ) (ω : List ℕ → ℕ × ℝ≥0) (u : List ℕ) :
    bhLineageTimesLen j ω u = fun i : Fin j ↦ bhDeathTime ω (u.take i.1) := by rfl

@[simp, grind =]
theorem bhLineageTimesLen_cons_zero (j : ℕ) (ω : List ℕ → ℕ × ℝ≥0) (c : ℕ) (u : List ℕ) :
    bhLineageTimesLen (j + 1) ω (c :: u) 0 = (ω []).2 := by
  simp [bhLineageTimesLen_def]

@[simp, grind =]
theorem bhLineageTimesLen_cons_succ (j : ℕ) (ω : List ℕ → ℕ × ℝ≥0) (c : ℕ) (u : List ℕ)
    (i : Fin j) :
    bhLineageTimesLen (j + 1) ω (c :: u) i.succ =
      (ω []).2 + bhLineageTimesLen j (bhShift [c] ω) u i := by
  simp [bhLineageTimesLen_def]

/-- For `i.1 < u.length`, the `i`-th ancestral reproduction time along `u` equals the birth time
of `u.take (i.1 + 1)`. -/
theorem bhLineageTimesLen_eq_bhBirthTime_take_succ {j : ℕ} (ω : List ℕ → ℕ × ℝ≥0) {u : List ℕ}
    {i : Fin j} (hi : i.1 < u.length) :
    bhLineageTimesLen j ω u i = bhBirthTime ω (u.take (i.1 + 1)) := by
  rw [bhLineageTimesLen_def]
  dsimp only
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, bhBirthTime_snoc,
    bhDeathTime_def]

private lemma bhDeathTime_take_le_bhBirthTime_take {ω : List ℕ → ℕ × ℝ≥0} {u : List ℕ}
    {a b : ℕ} (hab : a < b) (hb : b ≤ u.length) :
    bhDeathTime ω (u.take a) ≤ bhBirthTime ω (u.take b) := by
  have htake : u.take a = (u.take b).take a := by
    rw [List.take_take, min_eq_left hab.le]
  have hlen_b : (u.take b).length = b := List.length_take_of_le hb
  have hdrop_pos : 0 < ((u.take b).drop a).length := by
    rw [List.length_drop, hlen_b]
    omega
  obtain ⟨c, r, hcr⟩ := List.exists_cons_of_length_pos hdrop_pos
  have hdecomp : u.take b = u.take a ++ c :: r := by
    calc u.take b = (u.take b).take a ++ (u.take b).drop a := (List.take_append_drop a _).symm
      _ = u.take a ++ c :: r := by rw [← htake, hcr]
  rw [hdecomp, bhBirthTime_append, bhBirthTime_cons, bhShift_apply, List.append_nil,
    ← add_assoc, ← bhDeathTime_def]
  exact le_self_add

/-- Ancestral reproduction times along `u` of length `≥ j` are monotone nondecreasing. -/
theorem monotone_bhLineageTimesLen {j : ℕ} (ω : List ℕ → ℕ × ℝ≥0) {u : List ℕ}
    (hj : j ≤ u.length) : Monotone (bhLineageTimesLen j ω u) := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hb : b.1 ≤ u.length := b.2.le.trans hj
    rw [bhLineageTimesLen_def]
    exact (bhDeathTime_take_le_bhBirthTime_take hlt hb).trans (bhBirthTime_le_bhDeathTime ω _)

/-- Under strictly positive lifetimes everywhere, ancestral reproduction times along `u` of
length `≥ j` are strictly increasing. -/
theorem strictMono_bhLineageTimesLen {j : ℕ} {ω : List ℕ → ℕ × ℝ≥0} {u : List ℕ}
    (hpos : ∀ w, 0 < (ω w).2) (hj : j ≤ u.length) : StrictMono (bhLineageTimesLen j ω u) := by
  intro a b hab
  have hb : b.1 ≤ u.length := b.2.le.trans hj
  rw [bhLineageTimesLen_def]
  dsimp only
  calc bhDeathTime ω (u.take a.1)
      ≤ bhBirthTime ω (u.take b.1) := bhDeathTime_take_le_bhBirthTime_take hab hb
    _ < bhBirthTime ω (u.take b.1) + (ω (u.take b.1)).2 :=
        lt_add_of_pos_right _ (hpos (u.take b.1))
    _ = bhDeathTime ω (u.take b.1) := (bhDeathTime_def ω _).symm

/-- Every ancestral reproduction time of a node `u ∈ bhAliveAtSet ω T` of length `j` is at most
`T`. -/
theorem bhLineageTimesLen_le_of_mem_bhAliveAtSet {j : ℕ} {ω : List ℕ → ℕ × ℝ≥0} {u : List ℕ}
    {T : ℝ≥0} (hu : u ∈ bhAliveAtSet ω T) (hlen : u.length = j) (i : Fin j) :
    bhLineageTimesLen j ω u i ≤ T := by
  have hi : i.1 < u.length := hlen ▸ i.2
  rw [bhLineageTimesLen_eq_bhBirthTime_take_succ ω hi]
  have htake : u = u.take (i.1 + 1) ++ u.drop (i.1 + 1) := (List.take_append_drop _ u).symm
  have hle : bhBirthTime ω (u.take (i.1 + 1)) ≤ bhBirthTime ω u := by
    conv_rhs => rw [htake, bhBirthTime_append]
    exact le_self_add
  exact hle.trans (mem_bhAliveAtSet_iff.mp hu).2.1

/-- Measurability of `Papers.arxiv_2309_05998.bhLineageTimesLen j · u`. -/
@[fun_prop]
theorem measurable_bhLineageTimesLen (j : ℕ) (u : List ℕ) :
    Measurable (fun ω ↦ bhLineageTimesLen j ω u) := by
  rw [show (fun ω ↦ bhLineageTimesLen j ω u) = fun ω i ↦ bhDeathTime ω (u.take i.1) from
    funext fun ω ↦ bhLineageTimesLen_def j ω u]
  exact measurable_pi_iff.mpr fun i ↦ measurable_bhDeathTime (u.take i.1)

/-- Offspring counts `(L_1, ..., L_j)` along the first `j` ancestors of an Ulam–Harris word `u`
in configuration `ω`, given by `(ω (u.take i.1)).1` for `i : Fin j`. -/
def bhLineageOffspringLen (j : ℕ) (ω : List ℕ → ℕ × ℝ≥0) (u : List ℕ) (i : Fin j) : ℕ :=
  (ω (u.take i.1)).1

/-- Definitional unfolding of `Papers.arxiv_2309_05998.bhLineageOffspringLen`. -/
theorem bhLineageOffspringLen_def (j : ℕ) (ω : List ℕ → ℕ × ℝ≥0) (u : List ℕ) :
    bhLineageOffspringLen j ω u = fun i : Fin j ↦ (ω (u.take i.1)).1 := by rfl

@[simp, grind =]
theorem bhLineageOffspringLen_cons_zero (j : ℕ) (ω : List ℕ → ℕ × ℝ≥0) (c : ℕ) (u : List ℕ) :
    bhLineageOffspringLen (j + 1) ω (c :: u) 0 = (ω []).1 := by
  simp [bhLineageOffspringLen_def]

@[simp, grind =]
theorem bhLineageOffspringLen_cons_succ (j : ℕ) (ω : List ℕ → ℕ × ℝ≥0) (c : ℕ) (u : List ℕ)
    (i : Fin j) :
    bhLineageOffspringLen (j + 1) ω (c :: u) i.succ =
      bhLineageOffspringLen j (bhShift [c] ω) u i := by
  simp [bhLineageOffspringLen_def]

/-- Every ancestral offspring count of a node `u ∈ bhAliveAtSet ω T` of length `j` is strictly
positive. -/
theorem bhLineageOffspringLen_pos_of_mem_bhAliveAtSet {j : ℕ} {ω : List ℕ → ℕ × ℝ≥0}
    {u : List ℕ} {T : ℝ≥0} (hu : u ∈ bhAliveAtSet ω T) (hlen : u.length = j) (i : Fin j) :
    0 < bhLineageOffspringLen j ω u i := by
  have hi : i.1 < u.length := hlen ▸ i.2
  have htake_pref : u.take (i.1 + 1) <+: u := List.take_prefix (i.1 + 1) u
  have halive_take : ulamHarrisAlive (bhOffspring ω) (u.take (i.1 + 1)) = true :=
    ulamHarrisAlive_of_prefix htake_pref (mem_bhAliveAtSet_iff.mp hu).1
  have hsnoc : u.take (i.1 + 1) = u.take i.1 ++ [u[i.1]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  rw [hsnoc, ← mem_ulamHarrisAliveSet_iff, mem_ulamHarrisAliveSet_snoc_iff, bhOffspring_apply]
    at halive_take
  rw [bhLineageOffspringLen_def]
  exact Nat.pos_of_ne_zero (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) halive_take.2))

/-- Measurability of `Papers.arxiv_2309_05998.bhLineageOffspringLen j · u`. -/
@[fun_prop]
theorem measurable_bhLineageOffspringLen (j : ℕ) (u : List ℕ) :
    Measurable (fun ω ↦ bhLineageOffspringLen j ω u) := by
  rw [show (fun ω ↦ bhLineageOffspringLen j ω u) = fun ω i ↦ (ω (u.take i.1)).1 from
    funext fun ω ↦ bhLineageOffspringLen_def j ω u]
  exact measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply (u.take i.1))

end LineageKinematics

/-! ### 2. Canonical renewal arrival tuples and slices -/

section RenewalSlice

/-- The first `j` positive-index renewal arrival times `(τ_1, ..., τ_j)` extracted from an
interarrival sequence `ξ : ℕ → ℝ≥0`. -/
def bhRenewalVec (j : ℕ) (ξ : ℕ → ℝ≥0) (i : Fin j) : ℝ≥0 :=
  TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) (i.1 + 1) ξ

/-- Definitional unfolding of `Papers.arxiv_2309_05998.bhRenewalVec`. -/
theorem bhRenewalVec_def (j : ℕ) (ξ : ℕ → ℝ≥0) :
    bhRenewalVec j ξ =
      fun i : Fin j ↦ TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) (i.1 + 1) ξ := by rfl

@[simp, grind =]
theorem bhRenewalVec_cons_zero (j : ℕ) (ξ : ℕ → ℝ≥0) :
    bhRenewalVec (j + 1) ξ 0 = ξ 0 := by
  simp [bhRenewalVec_def, TauCeti.Probability.arrival_succ]

@[simp, grind =]
theorem bhRenewalVec_cons_succ (j : ℕ) (ξ : ℕ → ℝ≥0) (i : Fin j) :
    bhRenewalVec (j + 1) ξ i.succ = ξ 0 + bhRenewalVec j (fun r ↦ ξ (r + 1)) i := by
  rw [bhRenewalVec_def, bhRenewalVec_def]
  dsimp only [Fin.val_succ]
  rw [show i.1 + 1 + 1 = 1 + (i.1 + 1) by omega,
    TauCeti.Probability.arrival_add (fun n (w : ℕ → ℝ≥0) ↦ w n) 1 (i.1 + 1) ξ,
    TauCeti.Probability.arrival_succ, TauCeti.Probability.arrival_zero, zero_add]
  congr 1
  simp only [TauCeti.Probability.arrival_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [add_comm 1 r]

/-- Renewal arrival tuples `bhRenewalVec j ξ` are monotone nondecreasing in the index `Fin j`. -/
theorem monotone_bhRenewalVec (j : ℕ) (ξ : ℕ → ℝ≥0) : Monotone (bhRenewalVec j ξ) := by
  intro a b hab
  rw [bhRenewalVec_def]
  exact TauCeti.Probability.monotone_arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) ξ
    (Nat.add_le_add_right hab 1)

/-- Under strictly positive interarrival times `∀ n, 0 < ξ n`, `bhRenewalVec j ξ` is strictly
increasing. -/
theorem strictMono_bhRenewalVec (j : ℕ) {ξ : ℕ → ℝ≥0} (hpos : ∀ n, 0 < ξ n) :
    StrictMono (bhRenewalVec j ξ) := by
  intro a b hab
  rw [bhRenewalVec_def]
  exact TauCeti.Probability.strictMono_arrival_succ (fun n (w : ℕ → ℝ≥0) ↦ w n)
    (fun n ↦ hpos (n + 1)) hab

/-- Measurability of `Papers.arxiv_2309_05998.bhRenewalVec j` on `ℕ → ℝ≥0`. -/
@[fun_prop]
theorem measurable_bhRenewalVec (j : ℕ) : Measurable (bhRenewalVec j) := by
  rw [show bhRenewalVec j = fun ξ (i : Fin j) ↦
      TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) (i.1 + 1) ξ from
    funext fun ξ ↦ bhRenewalVec_def j ξ]
  exact measurable_pi_iff.mpr fun i ↦
    TauCeti.Probability.measurable_arrival (fun n ↦ measurable_pi_apply n) (i.1 + 1)

/-- The canonical renewal slice `{ξ | τ_j(ξ) ≤ T < τ_{j+1}(ξ)}` of interarrival sequences
having exactly `j` arrivals by time `T`. -/
def bhRenewalSlice (T : ℝ≥0) (j : ℕ) : Set (ℕ → ℝ≥0) :=
  {ξ | TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) j ξ ≤ T ∧
    T < TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) (j + 1) ξ}

/-- Definitional unfolding of `Papers.arxiv_2309_05998.bhRenewalSlice`. -/
theorem bhRenewalSlice_def (T : ℝ≥0) (j : ℕ) :
    bhRenewalSlice T j =
      {ξ | TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) j ξ ≤ T ∧
        T < TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) (j + 1) ξ} := by rfl

/-- Membership characterization for `Papers.arxiv_2309_05998.bhRenewalSlice`. -/
theorem mem_bhRenewalSlice_iff {T : ℝ≥0} {j : ℕ} {ξ : ℕ → ℝ≥0} :
    ξ ∈ bhRenewalSlice T j ↔
      TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) j ξ ≤ T ∧
        T < TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) (j + 1) ξ :=
  Iff.rfl

/-- Every coordinate of `bhRenewalVec j ξ` for `ξ ∈ bhRenewalSlice T j` is at most `T`. -/
theorem bhRenewalVec_le_of_mem_bhRenewalSlice {T : ℝ≥0} {j : ℕ} {ξ : ℕ → ℝ≥0}
    (hξ : ξ ∈ bhRenewalSlice T j) (i : Fin j) : bhRenewalVec j ξ i ≤ T := by
  rw [bhRenewalVec_def]
  exact (TauCeti.Probability.monotone_arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) ξ i.2).trans
    (mem_bhRenewalSlice_iff.mp hξ).1

/-- Measurability of `Papers.arxiv_2309_05998.bhRenewalSlice T j`. -/
theorem measurableSet_bhRenewalSlice (T : ℝ≥0) (j : ℕ) : MeasurableSet (bhRenewalSlice T j) := by
  rw [bhRenewalSlice_def]
  exact (measurableSet_le
      (TauCeti.Probability.measurable_arrival (fun n ↦ measurable_pi_apply n) j)
      measurable_const).inter
    (measurableSet_lt measurable_const
      (TauCeti.Probability.measurable_arrival (fun n ↦ measurable_pi_apply n) (j + 1)))

/-- Membership in the `j = 0` renewal slice holds if and only if the first waiting time `ξ 0`
exceeds `T`. -/
@[simp, grind =]
theorem mem_bhRenewalSlice_zero_iff {T : ℝ≥0} {ξ : ℕ → ℝ≥0} :
    ξ ∈ bhRenewalSlice T 0 ↔ T < ξ 0 := by
  simp [bhRenewalSlice_def, TauCeti.Probability.arrival_succ]

private lemma arrival_succ_head_tail (k : ℕ) (ξ : ℕ → ℝ≥0) :
    TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) (k + 1) ξ =
      ξ 0 + TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) k (fun r ↦ ξ (r + 1)) := by
  rw [show k + 1 = 1 + k by omega,
    TauCeti.Probability.arrival_add (fun n (w : ℕ → ℝ≥0) ↦ w n) 1 k ξ,
    TauCeti.Probability.arrival_succ, TauCeti.Probability.arrival_zero, zero_add]
  congr 1
  simp only [TauCeti.Probability.arrival_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [add_comm 1 r]

/-- Membership in the `(j + 1)`-st renewal slice at horizon `T` holds if and only if `ξ 0 ≤ T`
and the shifted sequence `fun r ↦ ξ (r + 1)` belongs to the `j`-th slice at horizon `T - ξ 0`. -/
@[simp, grind =]
theorem mem_bhRenewalSlice_succ_iff {T : ℝ≥0} {j : ℕ} {ξ : ℕ → ℝ≥0} :
    ξ ∈ bhRenewalSlice T (j + 1) ↔
      ξ 0 ≤ T ∧ (fun r ↦ ξ (r + 1)) ∈ bhRenewalSlice (T - ξ 0) j := by
  rw [mem_bhRenewalSlice_iff, mem_bhRenewalSlice_iff, arrival_succ_head_tail j ξ,
    arrival_succ_head_tail (j + 1) ξ]
  constructor
  · rintro ⟨hle, hlt⟩
    have h0 : ξ 0 ≤ T := le_trans le_self_add hle
    exact ⟨h0, le_tsub_of_add_le_left hle, (tsub_lt_iff_left h0).mpr hlt⟩
  · rintro ⟨h0, hle, hlt⟩
    exact ⟨add_le_of_le_tsub_left_of_le h0 hle, (tsub_lt_iff_left h0).mp hlt⟩

/-- Product-measure mass of the `j = 0` renewal slice at horizon `T`. -/
theorem infinitePi_bhRenewalSlice_zero (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (T : ℝ≥0) :
    (Measure.infinitePi fun _ : ℕ ↦ μ) (bhRenewalSlice T 0) = μ (Ioi T) := by
  have hpre : bhRenewalSlice T 0 = (fun ξ : ℕ → ℝ≥0 ↦ ξ 0) ⁻¹' Ioi T := by
    ext ξ; simp
  rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi,
    Measure.infinitePi_map_eval]

end RenewalSlice

/-! ### 3. Many-to-one spine expectation identities -/

section SpineIdentities

private lemma tsum_list_eq_nil_add_sum (f : List ℕ → ℝ≥0∞) :
    (∑' u : List ℕ, f u) = f [] + ∑' i : ℕ, ∑' v : List ℕ, f (i :: v) := by
  let e : ℕ × List ℕ ≃ ↑((↑({[]} : Finset (List ℕ)) : Set (List ℕ))ᶜ) :=
    { toFun := fun p ↦ ⟨p.1 :: p.2, by simp⟩
      invFun := fun ⟨u, hu⟩ ↦ match u, hu with | i :: v, _ => (i, v)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨u, hu⟩ ↦ by cases u with | nil => simp at hu | cons _ _ => rfl }
  have hsplit := sum_add_tsum_compl (s := ({[]} : Finset (List ℕ))) f
  rw [Finset.sum_singleton, ← e.tsum_eq, tsum_prod'] at hsplit
  exact hsplit.symm

private def lineageCons {α : Type*} (j : ℕ) [Add α] (t : α) (x : Fin j → α) :
    Fin (j + 1) → α :=
  Fin.cons t (fun i ↦ t + x i)

private lemma measurable_lineageCons (j : ℕ) :
    Measurable (fun p : ℝ≥0 × (Fin j → ℝ≥0) ↦ lineageCons j p.1 p.2) := by
  rw [measurable_pi_iff]
  intro k
  refine Fin.cases ?_ ?_ k
  · simp only [lineageCons, Fin.cons_zero]
    exact measurable_fst
  · intro i
    simp only [lineageCons, Fin.cons_succ]
    exact measurable_fst.add ((measurable_pi_apply i).comp measurable_snd)

private lemma bhLineageTimesLen_cons_eq (j : ℕ) (ω : List ℕ → ℕ × ℝ≥0) (c : ℕ) (v : List ℕ) :
    bhLineageTimesLen (j + 1) ω (c :: v) =
      lineageCons j (ω []).2 (bhLineageTimesLen j (bhShift [c] ω) v) := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [lineageCons]
  · intro i
    simp [lineageCons]

private lemma bhRenewalVec_cons_eq (j : ℕ) (ξ : ℕ → ℝ≥0) :
    bhRenewalVec (j + 1) ξ =
      lineageCons j (ξ 0) (bhRenewalVec j (fun r ↦ ξ (r + 1))) := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [lineageCons]
  · intro i
    simp [lineageCons]

private lemma bhLineageOffspringLen_cons_eq_iff (j : ℕ) (ω : List ℕ → ℕ × ℝ≥0) (c : ℕ)
    (v : List ℕ) (ℓ : Fin (j + 1) → ℕ) :
    bhLineageOffspringLen (j + 1) ω (c :: v) = ℓ ↔
      (ω []).1 = ℓ 0 ∧ bhLineageOffspringLen j (bhShift [c] ω) v = fun i ↦ ℓ i.succ := by
  rw [funext_iff, Fin.forall_fin_succ, funext_iff]
  simp

private lemma infinitePi_map_headTail (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun ξ : ℕ → ℝ≥0 ↦ (ξ 0, fun r ↦ ξ (r + 1))) =
      μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  let Pμ : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hdisj : Disjoint ({0} : Set ℕ) (Set.range fun r : ℕ ↦ r + 1) := by
    simp
  have hdom := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ μ) hdisj
  have hφ : Measurable (fun y : ↥({0} : Set ℕ) → ℝ≥0 ↦ y ⟨0, Set.mem_singleton 0⟩) :=
    measurable_pi_apply _
  have hψ : Measurable (fun y : ↥(Set.range fun r : ℕ ↦ r + 1) → ℝ≥0 ↦
      fun r ↦ y ⟨r + 1, r, rfl⟩) :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_apply _
  have hind : IndepFun (fun ξ : ℕ → ℝ≥0 ↦ ξ 0) (fun ξ r ↦ ξ (r + 1)) Pμ :=
    hdom.comp hφ hψ
  have hm1 : Measurable (fun ξ : ℕ → ℝ≥0 ↦ ξ 0) := measurable_pi_apply 0
  have hm2 : Measurable (fun ξ : ℕ → ℝ≥0 ↦ fun r ↦ ξ (r + 1)) :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (r + 1)
  rw [hind.map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable,
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0,
    Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective]

private lemma measurable_bhRootTuple :
    Measurable (fun ω : List ℕ → ℕ × ℝ≥0 ↦ (ω [], fun i : ℕ ↦ bhShift [i] ω)) :=
  (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_bhShift [i])

private lemma measurableSet_lineageCond (j : ℕ) (T : ℝ≥0) {A : Set (Fin j → ℝ≥0)}
    (hA : MeasurableSet A) (ℓ : Fin j → ℕ) (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ × ℝ≥0 |
      u.length = j ∧ u ∈ bhAliveAtSet ω T ∧
        bhLineageTimesLen j ω u ∈ A ∧ bhLineageOffspringLen j ω u = ℓ} := by
  classical
  have h1 : MeasurableSet {ω : List ℕ → ℕ × ℝ≥0 | u.length = j} :=
    if h : u.length = j then by simp [h] else by simp [h]
  have h2 : MeasurableSet {ω : List ℕ → ℕ × ℝ≥0 | u ∈ bhAliveAtSet ω T} := by
    have heq : {ω : List ℕ → ℕ × ℝ≥0 | u ∈ bhAliveAtSet ω T} =
        {ω | ulamHarrisAlive (bhOffspring ω) u = true} ∩
          ({ω | bhBirthTime ω u ≤ T} ∩ {ω | T < bhDeathTime ω u}) := by
      ext ω; simp [mem_bhAliveAtSet_iff]
    rw [heq]
    exact (((measurable_ulamHarrisAlive u).comp measurable_bhOffspring)
        (measurableSet_singleton true)).inter
      ((measurableSet_le (measurable_bhBirthTime u) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_bhDeathTime u)))
  have h3 : MeasurableSet {ω : List ℕ → ℕ × ℝ≥0 | bhLineageTimesLen j ω u ∈ A} :=
    (measurable_bhLineageTimesLen j u) hA
  have h4 : MeasurableSet {ω : List ℕ → ℕ × ℝ≥0 | bhLineageOffspringLen j ω u = ℓ} :=
    (measurable_bhLineageOffspringLen j u) (measurableSet_singleton ℓ)
  exact h1.inter (h2.inter (h3.inter h4))

private lemma measurable_lineageSum (j : ℕ) (T : ℝ≥0) {A : Set (Fin j → ℝ≥0)}
    (hA : MeasurableSet A) (ℓ : Fin j → ℕ) (f : (List ℕ → ℕ × ℝ≥0) → ℝ≥0∞)
    (hf : Measurable f) :
    Measurable fun ω : List ℕ → ℕ × ℝ≥0 ↦ ∑' u : List ℕ,
      @ite ℝ≥0∞ (u.length = j ∧ u ∈ bhAliveAtSet ω T ∧
          bhLineageTimesLen j ω u ∈ A ∧ bhLineageOffspringLen j ω u = ℓ)
        (Classical.propDecidable _) (f ω) 0 := by
  refine Measurable.tsum fun u ↦ Measurable.ite ?_ hf measurable_const
  exact measurableSet_lineageCond j T hA ℓ u

private lemma measurable_lineageSum_param (j : ℕ) (T : ℝ≥0) {A : Set (Fin (j + 1) → ℝ≥0)}
    (hA : MeasurableSet A) (ℓ' : Fin j → ℕ) (v : List ℕ)
    (w : ℝ≥0 × (List ℕ → ℕ × ℝ≥0) → ℝ≥0∞) (hw : Measurable w) :
    Measurable fun p : ℝ≥0 × (List ℕ → ℕ × ℝ≥0) ↦
      @ite ℝ≥0∞ (v.length = j ∧ v ∈ bhAliveAtSet p.2 (T - p.1) ∧
          lineageCons j p.1 (bhLineageTimesLen j p.2 v) ∈ A ∧
          bhLineageOffspringLen j p.2 v = ℓ')
        (Classical.propDecidable _) (w p) 0 := by
  refine Measurable.ite ?_ hw measurable_const
  have h1 : MeasurableSet {p : ℝ≥0 × (List ℕ → ℕ × ℝ≥0) | v.length = j} :=
    if h : v.length = j then by simp [h] else by simp [h]
  have h2 : MeasurableSet {p : ℝ≥0 × (List ℕ → ℕ × ℝ≥0) | v ∈ bhAliveAtSet p.2 (T - p.1)} := by
    have heq : {p : ℝ≥0 × (List ℕ → ℕ × ℝ≥0) | v ∈ bhAliveAtSet p.2 (T - p.1)} =
        {p | ulamHarrisAlive (bhOffspring p.2) v = true} ∩
          ({p | bhBirthTime p.2 v ≤ T - p.1} ∩ {p | T - p.1 < bhDeathTime p.2 v}) := by
      ext p; simp [mem_bhAliveAtSet_iff]
    rw [heq]
    have hm_sub : Measurable fun p : ℝ≥0 × (List ℕ → ℕ × ℝ≥0) ↦ T - p.1 :=
      measurable_const.sub measurable_fst
    exact (((measurable_ulamHarrisAlive v).comp (measurable_bhOffspring.comp measurable_snd))
        (measurableSet_singleton true)).inter
      ((measurableSet_le ((measurable_bhBirthTime v).comp measurable_snd) hm_sub).inter
        (measurableSet_lt hm_sub ((measurable_bhDeathTime v).comp measurable_snd)))
  have h3 : MeasurableSet {p : ℝ≥0 × (List ℕ → ℕ × ℝ≥0) |
      lineageCons j p.1 (bhLineageTimesLen j p.2 v) ∈ A} := by
    have hm : Measurable fun p : ℝ≥0 × (List ℕ → ℕ × ℝ≥0) ↦
        lineageCons j p.1 (bhLineageTimesLen j p.2 v) :=
      (measurable_lineageCons j).comp
        (measurable_fst.prodMk ((measurable_bhLineageTimesLen j v).comp measurable_snd))
    exact hm hA
  have h4 : MeasurableSet {p : ℝ≥0 × (List ℕ → ℕ × ℝ≥0) |
      bhLineageOffspringLen j p.2 v = ℓ'} :=
    ((measurable_bhLineageOffspringLen j v).comp measurable_snd) (measurableSet_singleton ℓ')
  exact h1.inter (h2.inter (h3.inter h4))

private lemma measurableSet_renewalStepBase (j : ℕ) (T : ℝ≥0) {A : Set (Fin (j + 1) → ℝ≥0)}
    (hA : MeasurableSet A) :
    MeasurableSet {q : ℝ≥0 × (ℕ → ℝ≥0) |
      q.2 ∈ bhRenewalSlice (T - q.1) j ∧ lineageCons j q.1 (bhRenewalVec j q.2) ∈ A} := by
  have h1 : MeasurableSet {q : ℝ≥0 × (ℕ → ℝ≥0) | q.2 ∈ bhRenewalSlice (T - q.1) j} := by
    have heq : {q : ℝ≥0 × (ℕ → ℝ≥0) | q.2 ∈ bhRenewalSlice (T - q.1) j} =
        {q | TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) j q.2 ≤ T - q.1} ∩
          {q | T - q.1 <
            TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) (j + 1) q.2} := by
      ext q; simp [mem_bhRenewalSlice_iff]
    rw [heq]
    have hm_sub : Measurable fun q : ℝ≥0 × (ℕ → ℝ≥0) ↦ T - q.1 :=
      measurable_const.sub measurable_fst
    exact (measurableSet_le ((TauCeti.Probability.measurable_arrival
        (fun n ↦ measurable_pi_apply n) j).comp measurable_snd) hm_sub).inter
      (measurableSet_lt hm_sub ((TauCeti.Probability.measurable_arrival
        (fun n ↦ measurable_pi_apply n) (j + 1)).comp measurable_snd))
  have h2 : MeasurableSet {q : ℝ≥0 × (ℕ → ℝ≥0) |
      lineageCons j q.1 (bhRenewalVec j q.2) ∈ A} :=
    ((measurable_lineageCons j).comp
      (measurable_fst.prodMk ((measurable_bhRenewalVec j).comp measurable_snd))) hA
  exact h1.inter h2

private lemma measurableSet_renewalStep (j : ℕ) (T : ℝ≥0) {A : Set (Fin (j + 1) → ℝ≥0)}
    (hA : MeasurableSet A) :
    MeasurableSet {q : ℝ≥0 × (ℕ → ℝ≥0) |
      q.1 ≤ T ∧ q.2 ∈ bhRenewalSlice (T - q.1) j ∧
        lineageCons j q.1 (bhRenewalVec j q.2) ∈ A} :=
  (measurableSet_le measurable_fst measurable_const).inter (measurableSet_renewalStepBase j T hA)

private lemma headTail_preimage_renewalStep (j : ℕ) (T : ℝ≥0) (A : Set (Fin (j + 1) → ℝ≥0)) :
    (fun ξ : ℕ → ℝ≥0 ↦ (ξ 0, fun r ↦ ξ (r + 1))) ⁻¹'
        {q : ℝ≥0 × (ℕ → ℝ≥0) |
          q.1 ≤ T ∧ q.2 ∈ bhRenewalSlice (T - q.1) j ∧
            lineageCons j q.1 (bhRenewalVec j q.2) ∈ A} =
      bhRenewalSlice T (j + 1) ∩ bhRenewalVec (j + 1) ⁻¹' A := by
  ext ξ
  simp [mem_bhRenewalSlice_succ_iff, bhRenewalVec_cons_eq, and_assoc]

private lemma lintegral_singleton_mul_setIntegral_le {ν : Measure ℕ} {μ : Measure ℝ≥0}
    (ℓ₀ : ℕ) (C : ℝ≥0∞) (T : ℝ≥0) {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ k : ℕ, ∫⁻ t : ℝ≥0, (if k = ℓ₀ ∧ t ≤ T then C * g t else 0) ∂μ ∂ν) =
      (ν {ℓ₀} * C) * ∫⁻ t in Iic T, g t ∂μ := by
  classical
  have hinner : ∀ k : ℕ, (∫⁻ t : ℝ≥0, (if k = ℓ₀ ∧ t ≤ T then C * g t else 0) ∂μ) =
      ({ℓ₀} : Set ℕ).indicator (fun _ ↦ C * ∫⁻ t in Iic T, g t ∂μ) k := fun k ↦ by
    by_cases hk : k = ℓ₀
    · subst hk
      have heq : (fun t : ℝ≥0 ↦ if k = k ∧ t ≤ T then C * g t else 0) =
          (Iic T).indicator (fun t ↦ C * g t) := by
        ext t; simp [Set.indicator_apply]
      rw [heq, Set.indicator_of_mem (Set.mem_singleton k), lintegral_indicator measurableSet_Iic,
        lintegral_const_mul _ hg]
    · simp [hk]
  simp_rw [hinner]
  rw [lintegral_indicator (measurableSet_singleton ℓ₀), setLIntegral_const]
  ring

private lemma lintegral_root_lt_eq (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (T : ℝ≥0) (A : Set (Fin 0 → ℝ≥0)) :
    (∫⁻ ω : List ℕ → ℕ × ℝ≥0,
        @ite ℝ≥0∞ (T < (ω []).2 ∧ (Fin.elim0 : Fin 0 → ℝ≥0) ∈ A) (Classical.propDecidable _) 1 0
        ∂bhTreeMeasure ν μ) =
      (Measure.infinitePi fun _ : ℕ ↦ μ) (bhRenewalSlice T 0 ∩ bhRenewalVec 0 ⁻¹' A) := by
  classical
  have hsub_r : ∀ ξ, bhRenewalVec 0 ξ = Fin.elim0 := fun _ ↦ funext fun i ↦ i.elim0
  by_cases hx : (Fin.elim0 : Fin 0 → ℝ≥0) ∈ A
  · have hpre_A : bhRenewalVec 0 ⁻¹' A = Set.univ := by ext ξ; simp [hsub_r ξ, hx]
    rw [hpre_A, Set.inter_univ, infinitePi_bhRenewalSlice_zero]
    have h_eq : (fun ω : List ℕ → ℕ × ℝ≥0 ↦
          @ite ℝ≥0∞ (T < (ω []).2 ∧ (Fin.elim0 : Fin 0 → ℝ≥0) ∈ A)
            (Classical.propDecidable _) 1 0) =
        fun ω ↦ (fun p : ℕ × ℝ≥0 ↦ if T < p.2 then (1 : ℝ≥0∞) else 0) (ω []) := by
      ext ω; simp [hx]
    have hm_ind : Measurable (fun p : ℕ × ℝ≥0 ↦ if T < p.2 then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const
        measurable_const
    rw [h_eq, ← lintegral_map hm_ind (measurable_pi_apply []), bhTreeMeasure_map_eval ν μ [],
      lintegral_prod _ hm_ind.aemeasurable]
    have hinner : ∀ k : ℕ, (∫⁻ τ : ℝ≥0, (if T < τ then (1 : ℝ≥0∞) else 0) ∂μ) = μ (Ioi T) :=
      fun _ ↦ by
        rw [show (fun τ : ℝ≥0 ↦ if T < τ then (1 : ℝ≥0∞) else 0) =
            (Ioi T).indicator (fun _ ↦ (1 : ℝ≥0∞)) from by ext τ; simp [Set.indicator_apply],
          lintegral_indicator measurableSet_Ioi, setLIntegral_const, one_mul]
    rw [lintegral_congr fun k ↦ hinner k, lintegral_const, measure_univ, mul_one]
  · have hpre_A : bhRenewalVec 0 ⁻¹' A = ∅ := by ext ξ; simp [hsub_r ξ, hx]
    have hzero : ∀ ω : List ℕ → ℕ × ℝ≥0,
        @ite ℝ≥0∞ (T < (ω []).2 ∧ (Fin.elim0 : Fin 0 → ℝ≥0) ∈ A)
          (Classical.propDecidable _) 1 0 = 0 := fun _ ↦
      ite_eq_right fun h ↦ absurd h.2 hx
    rw [lintegral_congr fun ω ↦ hzero ω, lintegral_zero, hpre_A, Set.inter_empty, measure_empty]

private lemma tsum_lineage_eq_root (ω : List ℕ → ℕ × ℝ≥0) (T : ℝ≥0) (j : ℕ)
    (A : Set (Fin (j + 1) → ℝ≥0)) (ℓ : Fin (j + 1) → ℕ) :
    (∑' u : List ℕ,
      @ite ℝ≥0∞ (u.length = j + 1 ∧ u ∈ bhAliveAtSet ω T ∧
          bhLineageTimesLen (j + 1) ω u ∈ A ∧ bhLineageOffspringLen (j + 1) ω u = ℓ)
        (Classical.propDecidable _) (1 : ℝ≥0∞) 0) =
      if (ω []).1 = ℓ 0 ∧ (ω []).2 ≤ T then
        ∑ c ∈ Finset.range (ℓ 0), ∑' v : List ℕ,
          @ite ℝ≥0∞ (v.length = j ∧ v ∈ bhAliveAtSet (bhShift [c] ω) (T - (ω []).2) ∧
              lineageCons j (ω []).2 (bhLineageTimesLen j (bhShift [c] ω) v) ∈ A ∧
              bhLineageOffspringLen j (bhShift [c] ω) v = fun i ↦ ℓ i.succ)
            (Classical.propDecidable _) (1 : ℝ≥0∞) 0
      else 0 := by
  classical
  rw [tsum_list_eq_nil_add_sum]
  have hnil : (@ite ℝ≥0∞ (([] : List ℕ).length = j + 1 ∧ ([] : List ℕ) ∈ bhAliveAtSet ω T ∧
        bhLineageTimesLen (j + 1) ω [] ∈ A ∧ bhLineageOffspringLen (j + 1) ω [] = ℓ)
      (Classical.propDecidable _) (1 : ℝ≥0∞) 0) = 0 :=
    ite_eq_right fun h ↦ by simp at h
  rw [hnil, zero_add]
  by_cases hroot : (ω []).1 = ℓ 0 ∧ (ω []).2 ≤ T
  · simp only [hroot, and_self, ↓reduceIte]
    rw [tsum_eq_sum (s := Finset.range (ℓ 0))]
    · refine Finset.sum_congr rfl fun c hc ↦ tsum_congr fun v ↦ ?_
      have hc_lt : c < ℓ 0 := Finset.mem_range.mp hc
      simp [hc_lt, hroot.2, bhLineageTimesLen_cons_eq, bhLineageOffspringLen_cons_eq_iff,
        hroot.1]
    · intro c hc
      refine tsum_eq_zero_iff.mpr fun v ↦ ?_
      have hnot : ¬ c < (ω []).1 := by simpa [hroot.1] using hc
      simp [hnot]
  · simp only [hroot, ↓reduceIte]
    refine tsum_eq_zero_iff.mpr fun c ↦ tsum_eq_zero_iff.mpr fun v ↦ ?_
    by_cases h1 : (ω []).1 = ℓ 0
    · have h2 : ¬ (ω []).2 ≤ T := fun ht ↦ hroot ⟨h1, ht⟩
      simp [h2]
    · simp [bhLineageOffspringLen_cons_eq_iff, h1]

private lemma lintegral_renewalStep_Iic (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (T : ℝ≥0)
    (j : ℕ) {A : Set (Fin (j + 1) → ℝ≥0)} (hA : MeasurableSet A) :
    (∫⁻ t in Iic T, (Measure.infinitePi fun _ : ℕ ↦ μ) (Prod.mk t ⁻¹'
        {q : ℝ≥0 × (ℕ → ℝ≥0) |
          q.2 ∈ bhRenewalSlice (T - q.1) j ∧ lineageCons j q.1 (bhRenewalVec j q.2) ∈ A}) ∂μ) =
      (Measure.infinitePi fun _ : ℕ ↦ μ)
        (bhRenewalSlice T (j + 1) ∩ bhRenewalVec (j + 1) ⁻¹' A) := by
  let Pμ := Measure.infinitePi fun _ : ℕ ↦ μ
  let E₀ := {q : ℝ≥0 × (ℕ → ℝ≥0) |
    q.2 ∈ bhRenewalSlice (T - q.1) j ∧ lineageCons j q.1 (bhRenewalVec j q.2) ∈ A}
  let E := {q : ℝ≥0 × (ℕ → ℝ≥0) |
    q.1 ≤ T ∧ q.2 ∈ bhRenewalSlice (T - q.1) j ∧ lineageCons j q.1 (bhRenewalVec j q.2) ∈ A}
  have hE_meas : MeasurableSet E := measurableSet_renewalStep j T hA
  have heq_sec : ∀ t : ℝ≥0, (Iic T).indicator (fun t ↦ Pμ (Prod.mk t ⁻¹' E₀)) t =
      Pμ (Prod.mk t ⁻¹' E) := fun t ↦ by
    by_cases ht : t ≤ T
    · have hset : Prod.mk t ⁻¹' E = Prod.mk t ⁻¹' E₀ := by ext η; simp [E, E₀, ht]
      rw [Set.indicator_of_mem (Set.mem_Iic.mpr ht), hset]
    · have hset : Prod.mk t ⁻¹' E = ∅ := by
        ext η
        dsimp only [E]
        exact ⟨fun h ↦ ht h.1, False.elim⟩
      rw [Set.indicator_of_notMem (fun h ↦ ht (Set.mem_Iic.mp h)), hset, measure_empty]
  rw [← lintegral_indicator measurableSet_Iic, lintegral_congr heq_sec]
  have hm_ht : Measurable (fun ξ : ℕ → ℝ≥0 ↦ (ξ 0, fun r ↦ ξ (r + 1))) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (r + 1))
  rw [← Measure.prod_apply hE_meas, ← infinitePi_map_headTail μ,
    Measure.map_apply hm_ht hE_meas, headTail_preimage_renewalStep j T A]

/-- **Unweighted many-to-one (spine) expectation identity** on `ProbabilityTheory.bhTreeMeasure`:
the expected number of nodes alive at time `T` at generation `j` whose ancestral reproduction
times lie in `A` and whose ancestral offspring sizes match `ℓ` equals
`(∏ i, ℓ i * ν {ℓ i})` times the renewal product-measure mass of
`bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A`. Requires no moment or nonexplosion assumptions. -/
theorem lintegral_tsum_bhAliveAtSet_lineage (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (T : ℝ≥0) (j : ℕ)
    {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A) (ℓ : Fin j → ℕ) :
    ∫⁻ ω, ∑' u : List ℕ,
      (@ite ℝ≥0∞ (u.length = j ∧ u ∈ bhAliveAtSet ω T ∧
          bhLineageTimesLen j ω u ∈ A ∧ bhLineageOffspringLen j ω u = ℓ)
        (Classical.propDecidable _) (1 : ℝ≥0∞) 0) ∂bhTreeMeasure ν μ =
      (∏ i : Fin j, (ℓ i : ℝ≥0∞) * ν {ℓ i}) *
        (Measure.infinitePi fun _ : ℕ ↦ μ)
          (bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A) := by
  classical
  induction j generalizing T with
  | zero =>
    let x₀ : Fin 0 → ℝ≥0 := Fin.elim0
    have hsub_t : ∀ ω u, bhLineageTimesLen 0 ω u = x₀ := fun _ _ ↦ funext fun i ↦ i.elim0
    have hsub_o : ∀ ω u, bhLineageOffspringLen 0 ω u = ℓ := fun _ _ ↦ funext fun i ↦ i.elim0
    have htsum : ∀ ω : List ℕ → ℕ × ℝ≥0,
        (∑' u : List ℕ,
          @ite ℝ≥0∞ (u.length = 0 ∧ u ∈ bhAliveAtSet ω T ∧
              bhLineageTimesLen 0 ω u ∈ A ∧ bhLineageOffspringLen 0 ω u = ℓ)
            (Classical.propDecidable _) (1 : ℝ≥0∞) 0) =
          @ite ℝ≥0∞ (T < (ω []).2 ∧ x₀ ∈ A) (Classical.propDecidable _) 1 0 := fun ω ↦ by
      rw [tsum_eq_single ([] : List ℕ)]
      · simp [hsub_t ω [], hsub_o ω []]
      · intro u hu; simp [hu]
    simp_rw [htsum, Fin.prod_univ_zero, one_mul]
    exact lintegral_root_lt_eq ν μ T A
  | succ j ih =>
    let P := bhTreeMeasure ν μ
    let Q := Measure.infinitePi fun _ : ℕ ↦ P
    let Pμ := Measure.infinitePi fun _ : ℕ ↦ μ
    let ℓ₀ : ℕ := ℓ 0
    let ℓ' : Fin j → ℕ := fun i ↦ ℓ i.succ
    let A_slice : ℝ≥0 → Set (Fin j → ℝ≥0) := fun t ↦ {x | lineageCons j t x ∈ A}
    have hA_slice_meas : ∀ t : ℝ≥0, MeasurableSet (A_slice t) := fun t ↦
      ((measurable_lineageCons j).comp (measurable_const.prodMk measurable_id)) hA
    let F : (ℕ × ℝ≥0) × (ℕ → List ℕ → ℕ × ℝ≥0) → ℝ≥0∞ := fun z ↦
      if z.1.1 = ℓ₀ ∧ z.1.2 ≤ T then
        ∑ c ∈ Finset.range ℓ₀, ∑' v : List ℕ,
          @ite ℝ≥0∞ (v.length = j ∧ v ∈ bhAliveAtSet (z.2 c) (T - z.1.2) ∧
              lineageCons j z.1.2 (bhLineageTimesLen j (z.2 c) v) ∈ A ∧
              bhLineageOffspringLen j (z.2 c) v = ℓ')
            (Classical.propDecidable _) (1 : ℝ≥0∞) 0
      else 0
    have hF_meas : Measurable F := by
      refine Measurable.ite ?_ ?_ measurable_const
      · exact ((measurable_fst.comp measurable_fst) (measurableSet_singleton ℓ₀)).inter
          (measurableSet_le (measurable_snd.comp measurable_fst) measurable_const)
      · refine Finset.measurable_sum _ fun c _ ↦ Measurable.tsum fun v ↦ ?_
        have hm_p := measurable_lineageSum_param j T hA ℓ' v (fun _ ↦ (1 : ℝ≥0∞)) measurable_const
        have hm_proj : Measurable fun z : (ℕ × ℝ≥0) × (ℕ → List ℕ → ℕ × ℝ≥0) ↦
            (z.1.2, z.2 c) :=
          (measurable_snd.comp measurable_fst).prodMk ((measurable_pi_apply c).comp measurable_snd)
        exact hm_p.comp hm_proj
    let E₀ := {q : ℝ≥0 × (ℕ → ℝ≥0) |
      q.2 ∈ bhRenewalSlice (T - q.1) j ∧ lineageCons j q.1 (bhRenewalVec j q.2) ∈ A}
    have hE₀_meas : MeasurableSet E₀ := measurableSet_renewalStepBase j T hA
    have hsec_eq : (fun t : ℝ≥0 ↦ Pμ (Prod.mk t ⁻¹' E₀)) =
        fun t : ℝ≥0 ↦ ∫⁻ η, E₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, η) ∂Pμ := by
      funext t
      rw [← lintegral_indicator_one (hE₀_meas.preimage measurable_prodMk_left)]
      refine lintegral_congr fun η ↦ ?_
      by_cases hη : (t, η) ∈ E₀ <;> simp [hη]
    have hsec_meas : Measurable fun t : ℝ≥0 ↦ Pμ (Prod.mk t ⁻¹' E₀) := by
      rw [hsec_eq]
      exact (measurable_const.indicator hE₀_meas).lintegral_prod_right'
    let Cprod : ℝ≥0∞ := ∏ i : Fin j, (ℓ' i : ℝ≥0∞) * ν {ℓ' i}
    have hinner : ∀ p : ℕ × ℝ≥0,
        ∫⁻ g, F (p, g) ∂Q =
          if p.1 = ℓ₀ ∧ p.2 ≤ T then ((ℓ₀ : ℝ≥0∞) * Cprod) * Pμ (Prod.mk p.2 ⁻¹' E₀)
          else 0 := by
      intro p
      dsimp only [F]
      by_cases hp : p.1 = ℓ₀ ∧ p.2 ≤ T
      · simp only [hp, and_self, ↓reduceIte]
        have hm_term : ∀ c : ℕ, Measurable (fun g : ℕ → List ℕ → ℕ × ℝ≥0 ↦ ∑' v : List ℕ,
            @ite ℝ≥0∞ (v.length = j ∧ v ∈ bhAliveAtSet (g c) (T - p.2) ∧
                lineageCons j p.2 (bhLineageTimesLen j (g c) v) ∈ A ∧
                bhLineageOffspringLen j (g c) v = ℓ')
              (Classical.propDecidable _) (1 : ℝ≥0∞) 0) := fun c ↦
          (measurable_lineageSum j (T - p.2) (hA_slice_meas p.2) ℓ' (fun _ ↦ (1 : ℝ≥0∞))
            measurable_const).comp (measurable_pi_apply c)
        rw [lintegral_finsetSum _ fun c _ ↦ hm_term c]
        have hterm : ∀ c ∈ Finset.range ℓ₀,
            (∫⁻ g, ∑' v : List ℕ,
              @ite ℝ≥0∞ (v.length = j ∧ v ∈ bhAliveAtSet (g c) (T - p.2) ∧
                  lineageCons j p.2 (bhLineageTimesLen j (g c) v) ∈ A ∧
                  bhLineageOffspringLen j (g c) v = ℓ')
                (Classical.propDecidable _) (1 : ℝ≥0∞) 0 ∂Q) =
              Cprod * Pμ (Prod.mk p.2 ⁻¹' E₀) := by
          intro c _
          have hm_single := measurable_lineageSum j (T - p.2) (hA_slice_meas p.2) ℓ'
            (fun _ ↦ (1 : ℝ≥0∞)) measurable_const
          change (∫⁻ g, (fun ω' : List ℕ → ℕ × ℝ≥0 ↦ ∑' v : List ℕ,
              @ite ℝ≥0∞ (v.length = j ∧ v ∈ bhAliveAtSet ω' (T - p.2) ∧
                  bhLineageTimesLen j ω' v ∈ A_slice p.2 ∧
                  bhLineageOffspringLen j ω' v = ℓ')
                (Classical.propDecidable _) (1 : ℝ≥0∞) 0) (g c) ∂Q) =
            Cprod * Pμ (Prod.mk p.2 ⁻¹' E₀)
          rw [← lintegral_map hm_single (measurable_pi_apply c),
            (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) c).map_eq]
          have hslice : bhRenewalSlice (T - p.2) j ∩ bhRenewalVec j ⁻¹' A_slice p.2 =
              Prod.mk p.2 ⁻¹' E₀ := by
            ext η; simp [E₀, A_slice]
          rw [ih (T - p.2) (hA_slice_meas p.2) ℓ', hslice]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_assoc]
      · simp [hp]
    have hpm : Measurable (fun p : ℕ × ℝ≥0 ↦
        if p.1 = ℓ₀ ∧ p.2 ≤ T then ((ℓ₀ : ℝ≥0∞) * Cprod) * Pμ (Prod.mk p.2 ⁻¹' E₀) else 0) :=
      Measurable.ite
        ((measurable_fst (measurableSet_singleton ℓ₀)).inter
          (measurableSet_le measurable_snd measurable_const))
        (measurable_const.mul (hsec_meas.comp measurable_snd)) measurable_const
    calc ∫⁻ ω, ∑' u : List ℕ,
          @ite ℝ≥0∞ (u.length = j + 1 ∧ u ∈ bhAliveAtSet ω T ∧
              bhLineageTimesLen (j + 1) ω u ∈ A ∧ bhLineageOffspringLen (j + 1) ω u = ℓ)
            (Classical.propDecidable _) (1 : ℝ≥0∞) 0 ∂P
        = ∫⁻ ω, F (ω [], fun c ↦ bhShift [c] ω) ∂P :=
          lintegral_congr fun ω ↦ tsum_lineage_eq_root ω T j A ℓ
      _ = ∫⁻ z, F z ∂((ν.prod μ).prod Q) := by
          rw [← lintegral_map hF_meas measurable_bhRootTuple, bhTreeMeasure_map_root_shift]
      _ = ∫⁻ p : ℕ × ℝ≥0, ∫⁻ g, F (p, g) ∂Q ∂(ν.prod μ) :=
          lintegral_prod F hF_meas.aemeasurable
      _ = ∫⁻ p : ℕ × ℝ≥0,
            (if p.1 = ℓ₀ ∧ p.2 ≤ T then ((ℓ₀ : ℝ≥0∞) * Cprod) * Pμ (Prod.mk p.2 ⁻¹' E₀) else 0)
            ∂(ν.prod μ) := lintegral_congr hinner
      _ = ∫⁻ k : ℕ, ∫⁻ t : ℝ≥0,
            (if k = ℓ₀ ∧ t ≤ T then ((ℓ₀ : ℝ≥0∞) * Cprod) * Pμ (Prod.mk t ⁻¹' E₀) else 0)
            ∂μ ∂ν := lintegral_prod _ hpm.aemeasurable
      _ = (ν {ℓ₀} * ((ℓ₀ : ℝ≥0∞) * Cprod)) * ∫⁻ t in Iic T, Pμ (Prod.mk t ⁻¹' E₀) ∂μ :=
          lintegral_singleton_mul_setIntegral_le ℓ₀ ((ℓ₀ : ℝ≥0∞) * Cprod) T hsec_meas
      _ = (∏ i : Fin (j + 1), (ℓ i : ℝ≥0∞) * ν {ℓ i}) *
            Pμ (bhRenewalSlice T (j + 1) ∩ bhRenewalVec (j + 1) ⁻¹' A) := by
          rw [lintegral_renewalStep_Iic μ T j hA, Fin.prod_univ_succ]
          congr 1
          dsimp only [Cprod, ℓ₀, ℓ']
          ring

private lemma ofReal_prod_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ENNReal.ofReal (∏ i ∈ s, f i) = ∏ i ∈ s, ENNReal.ofReal (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_cons_self a s)
    rw [Finset.prod_cons, Finset.prod_cons, ENNReal.ofReal_mul ha0,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private lemma one_le_bhPopSize_of_mem_bhAliveAtSet {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0}
    (hfin : bhPopCount ω t < ⊤) {v : List ℕ} (hv : v ∈ bhAliveAtSet ω t) :
    1 ≤ bhPopSize ω t := by
  rw [← Nat.cast_le (α := ℝ≥0∞), Nat.cast_one, natCast_bhPopSize_of_lt_top hfin, bhPopCount_def]
  exact le_trans (by simp [hv]) (le_tsum _ v)

private lemma ofReal_pow_bhPopSize_sub_one_of_cons_mem {ω : List ℕ → ℕ × ℝ≥0} {T : ℝ≥0}
    (hfin : bhPopCount ω T < ⊤) {c₀ : ℕ} {v : List ℕ} (hmem : c₀ :: v ∈ bhAliveAtSet ω T)
    {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal (s ^ (bhPopSize ω T - 1)) =
      ENNReal.ofReal (s ^ (bhPopSize (bhShift [c₀] ω) (T - (ω []).2) - 1)) *
        ∏ r ∈ (Finset.range (ω []).1).erase c₀,
          ENNReal.ofReal (s ^ bhPopSize (bhShift [r] ω) (T - (ω []).2)) := by
  obtain ⟨hc₀, ht, hv⟩ := cons_mem_bhAliveAtSet_iff.mp hmem
  have hsub_fin : bhPopCount (bhShift [c₀] ω) (T - (ω []).2) < ⊤ := by
    refine lt_of_le_of_lt ?_ hfin
    rw [bhPopCount_of_rootLifetime_le ht]
    exact Finset.single_le_sum (f := fun r ↦ bhPopCount (bhShift [r] ω) (T - (ω []).2))
      (fun _ _ ↦ zero_le) (Finset.mem_range.mpr hc₀)
  have hpos := one_le_bhPopSize_of_mem_bhAliveAtSet hsub_fin hv
  have hsum := bhPopSize_of_rootLifetime_le_of_lt_top ht hfin
  have herase := Finset.add_sum_erase (Finset.range (ω []).1)
    (fun r ↦ bhPopSize (bhShift [r] ω) (T - (ω []).2)) (Finset.mem_range.mpr hc₀)
  have hsub_eq : bhPopSize ω T - 1 =
      (bhPopSize (bhShift [c₀] ω) (T - (ω []).2) - 1) +
        ∑ r ∈ (Finset.range (ω []).1).erase c₀, bhPopSize (bhShift [r] ω) (T - (ω []).2) := by
    omega
  rw [hsub_eq, pow_add, ENNReal.ofReal_mul (pow_nonneg hs _), ← Finset.prod_pow_eq_pow_sum,
    ofReal_prod_of_nonneg _ fun _ _ ↦ pow_nonneg hs _]

private lemma lintegral_ofReal_pow_bhPopSize (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (t : ℝ≥0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫⁻ ω, ENNReal.ofReal (s ^ bhPopSize ω t) ∂bhTreeMeasure ν μ =
      ENNReal.ofReal (bhPGF ν μ t s) := by
  have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  have hint := integrable_pow_of_abs_le_one (μ := bhTreeMeasure ν μ)
    (measurable_bhPopSize t).aemeasurable habs
  have hnn : 0 ≤ᵐ[bhTreeMeasure ν μ] fun ω ↦ s ^ bhPopSize ω t :=
    ae_of_all _ fun _ ↦ pow_nonneg hs.1 _
  rw [bhPGF_def, pgf_def, ofReal_integral_eq_lintegral_ofReal hint hnn]

private lemma lintegral_prod_erase_bhPopSize (P : Measure (List ℕ → ℕ × ℝ≥0))
    [IsProbabilityMeasure P] (ℓ₀ : ℕ) {c : ℕ} (hc : c ∈ Finset.range ℓ₀)
    {H K : (List ℕ → ℕ × ℝ≥0) → ℝ≥0∞} (hH : Measurable H) (hK : Measurable K) :
    (∫⁻ g : ℕ → List ℕ → ℕ × ℝ≥0,
        H (g c) * ∏ r ∈ (Finset.range ℓ₀).erase c, K (g r)
        ∂Measure.infinitePi fun _ : ℕ ↦ P) =
      (∫⁻ ω, H ω ∂P) * (∫⁻ ω, K ω ∂P) ^ (ℓ₀ - 1) := by
  classical
  let Q := Measure.infinitePi fun _ : ℕ ↦ P
  let X : ℕ → (ℕ → List ℕ → ℕ × ℝ≥0) → ℝ≥0∞ := fun r g ↦ (if r = c then H else K) (g r)
  have hX_meas : ∀ r : ℕ, Measurable (X r) := fun r ↦ by
    dsimp only [X]
    split_ifs
    · exact hH.comp (measurable_pi_apply r)
    · exact hK.comp (measurable_pi_apply r)
  have hX_ind : iIndepFun X Q := by
    have hcoord : iIndepFun (fun r (g : ℕ → List ℕ → ℕ × ℝ≥0) ↦ g r) Q :=
      iIndepFun_infinitePi (X := fun _ ω ↦ ω) fun _ ↦ measurable_id
    exact hcoord.comp (fun r ↦ if r = c then H else K) fun r ↦ by split_ifs <;> assumption
  have hprod_eq : (fun g : ℕ → List ℕ → ℕ × ℝ≥0 ↦
        H (g c) * ∏ r ∈ (Finset.range ℓ₀).erase c, K (g r)) =
      fun g ↦ ∏ r ∈ Finset.range ℓ₀, X r g := by
    funext g
    rw [← Finset.mul_prod_erase (Finset.range ℓ₀) (fun r ↦ X r g) hc]
    congr 1
    · simp [X]
    · refine Finset.prod_congr rfl fun r hr ↦ ?_
      simp [X, (Finset.mem_erase.mp hr).1]
  have heval : ∀ r : ℕ, (∫⁻ g, X r g ∂Q) = if r = c then ∫⁻ ω, H ω ∂P else ∫⁻ ω, K ω ∂P := by
    intro r
    dsimp only [X]
    split_ifs
    · rw [← lintegral_map hH (measurable_pi_apply r),
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) r).map_eq]
    · rw [← lintegral_map hK (measurable_pi_apply r),
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) r).map_eq]
  rw [hprod_eq, lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range ℓ₀) X hX_ind hX_meas,
    ← Finset.mul_prod_erase (Finset.range ℓ₀) (fun r ↦ ∫⁻ g, X r g ∂Q) hc, heval c,
    ite_eq_left rfl]
  congr 1
  have hprod_K : (∏ r ∈ (Finset.range ℓ₀).erase c, ∫⁻ g, X r g ∂Q) =
      ∏ _ ∈ (Finset.range ℓ₀).erase c, ∫⁻ ω, K ω ∂P :=
    Finset.prod_congr rfl fun r hr ↦ by
      rw [heval r, ite_eq_right (Finset.mem_erase.mp hr).1]
  rw [hprod_K, Finset.prod_const, Finset.card_erase_of_mem hc, Finset.card_range]

private lemma measurable_prod_bhPGF_step (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (T : ℝ≥0) (j : ℕ) (ℓ' : Fin j → ℕ)
    (s : ℝ) :
    Measurable fun q : ℝ≥0 × (ℕ → ℝ≥0) ↦
      ∏ i : Fin j,
        ENNReal.ofReal ((bhPGF ν μ (T - (q.1 + bhRenewalVec j q.2 i)) s) ^ (ℓ' i - 1)) := by
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  have h1 : Measurable fun q : ℝ≥0 × (ℕ → ℝ≥0) ↦ T - (q.1 + bhRenewalVec j q.2 i) :=
    measurable_const.sub (measurable_fst.add
      ((measurable_pi_apply i).comp ((measurable_bhRenewalVec j).comp measurable_snd)))
  exact (((measurable_bhPGF ν μ s).comp h1).pow_const (ℓ' i - 1)).ennreal_ofReal

private lemma tsum_lineage_pow_sub_one_eq_root {ω : List ℕ → ℕ × ℝ≥0} {T : ℝ≥0}
    (hpop : bhPopCount ω T < ⊤) (j : ℕ) (A : Set (Fin (j + 1) → ℝ≥0)) (ℓ : Fin (j + 1) → ℕ)
    {s : ℝ} (hs : 0 ≤ s) :
    (∑' u : List ℕ,
      @ite ℝ≥0∞ (u.length = j + 1 ∧ u ∈ bhAliveAtSet ω T ∧
          bhLineageTimesLen (j + 1) ω u ∈ A ∧ bhLineageOffspringLen (j + 1) ω u = ℓ)
        (Classical.propDecidable _) (ENNReal.ofReal (s ^ (bhPopSize ω T - 1))) 0) =
      if (ω []).1 = ℓ 0 ∧ (ω []).2 ≤ T then
        ∑ c ∈ Finset.range (ℓ 0),
          (∑' v : List ℕ,
            @ite ℝ≥0∞ (v.length = j ∧ v ∈ bhAliveAtSet (bhShift [c] ω) (T - (ω []).2) ∧
                lineageCons j (ω []).2 (bhLineageTimesLen j (bhShift [c] ω) v) ∈ A ∧
                bhLineageOffspringLen j (bhShift [c] ω) v = fun i ↦ ℓ i.succ)
              (Classical.propDecidable _)
              (ENNReal.ofReal (s ^ (bhPopSize (bhShift [c] ω) (T - (ω []).2) - 1))) 0) *
            ∏ r ∈ (Finset.range (ℓ 0)).erase c,
              ENNReal.ofReal (s ^ bhPopSize (bhShift [r] ω) (T - (ω []).2))
      else 0 := by
  classical
  rw [tsum_list_eq_nil_add_sum]
  have hnil : (@ite ℝ≥0∞ (([] : List ℕ).length = j + 1 ∧ ([] : List ℕ) ∈ bhAliveAtSet ω T ∧
        bhLineageTimesLen (j + 1) ω [] ∈ A ∧ bhLineageOffspringLen (j + 1) ω [] = ℓ)
      (Classical.propDecidable _) (ENNReal.ofReal (s ^ (bhPopSize ω T - 1))) 0) = 0 :=
    ite_eq_right fun h ↦ by simp at h
  rw [hnil, zero_add]
  by_cases hroot : (ω []).1 = ℓ 0 ∧ (ω []).2 ≤ T
  · rw [ite_eq_left hroot, tsum_eq_sum (s := Finset.range (ℓ 0))]
    · refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun v ↦ ?_
      have hc_lt : c < (ω []).1 := hroot.1 ▸ Finset.mem_range.mp hc
      by_cases hcond : v.length = j ∧ v ∈ bhAliveAtSet (bhShift [c] ω) (T - (ω []).2) ∧
          lineageCons j (ω []).2 (bhLineageTimesLen j (bhShift [c] ω) v) ∈ A ∧
          bhLineageOffspringLen j (bhShift [c] ω) v = fun i ↦ ℓ i.succ
      · have hmem : c :: v ∈ bhAliveAtSet ω T :=
          cons_mem_bhAliveAtSet_iff.mpr ⟨hc_lt, hroot.2, hcond.2.1⟩
        have hleft : (c :: v).length = j + 1 ∧ c :: v ∈ bhAliveAtSet ω T ∧
            bhLineageTimesLen (j + 1) ω (c :: v) ∈ A ∧
            bhLineageOffspringLen (j + 1) ω (c :: v) = ℓ := by
          refine ⟨by simp [hcond.1], hmem, ?_, ?_⟩
          · rw [bhLineageTimesLen_cons_eq]; exact hcond.2.2.1
          · rw [bhLineageOffspringLen_cons_eq_iff]; exact ⟨hroot.1, hcond.2.2.2⟩
        rw [ite_eq_left hleft, ite_eq_left hcond]
        have hpow := ofReal_pow_bhPopSize_sub_one_of_cons_mem hpop hmem hs
        rw [hroot.1] at hpow
        exact hpow
      · have hnot : ¬ ((c :: v).length = j + 1 ∧ c :: v ∈ bhAliveAtSet ω T ∧
            bhLineageTimesLen (j + 1) ω (c :: v) ∈ A ∧
            bhLineageOffspringLen (j + 1) ω (c :: v) = ℓ) := by
          rintro ⟨hl, ha, ht, ho⟩
          rw [bhLineageTimesLen_cons_eq] at ht
          rw [bhLineageOffspringLen_cons_eq_iff] at ho
          exact hcond ⟨by simpa using hl, (cons_mem_bhAliveAtSet_iff.mp ha).2.2, ht, ho.2⟩
        rw [ite_eq_right hnot, ite_eq_right hcond, zero_mul]
    · intro c hc
      refine tsum_eq_zero_iff.mpr fun v ↦ ite_eq_right fun h ↦ ?_
      have hnot : ¬ c < (ω []).1 := by
        rw [hroot.1]
        exact Finset.mem_range.not.mp hc
      exact hnot (cons_mem_bhAliveAtSet_iff.mp h.2.1).1
  · rw [ite_eq_right hroot]
    refine tsum_eq_zero_iff.mpr fun c ↦ tsum_eq_zero_iff.mpr fun v ↦ ite_eq_right fun h ↦ ?_
    have h1 : (ω []).1 = ℓ 0 := ((bhLineageOffspringLen_cons_eq_iff j ω c v ℓ).mp h.2.2.2).1
    have h2 : (ω []).2 ≤ T := (cons_mem_bhAliveAtSet_iff.mp h.2.1).2.1
    exact hroot ⟨h1, h2⟩

private def lineagePowStepTerm (T : ℝ≥0) (j : ℕ) (A : Set (Fin (j + 1) → ℝ≥0))
    (ℓ' : Fin j → ℕ) (s : ℝ) (p : ℝ≥0 × (List ℕ → ℕ × ℝ≥0)) : ℝ≥0∞ :=
  ∑' v : List ℕ,
    @ite ℝ≥0∞ (v.length = j ∧ v ∈ bhAliveAtSet p.2 (T - p.1) ∧
        lineageCons j p.1 (bhLineageTimesLen j p.2 v) ∈ A ∧
        bhLineageOffspringLen j p.2 v = ℓ')
      (Classical.propDecidable _) (ENNReal.ofReal (s ^ (bhPopSize p.2 (T - p.1) - 1))) 0

private lemma measurable_lineagePowStepTerm (T : ℝ≥0) (j : ℕ) {A : Set (Fin (j + 1) → ℝ≥0)}
    (hA : MeasurableSet A) (ℓ' : Fin j → ℕ) (s : ℝ) :
    Measurable (lineagePowStepTerm T j A ℓ' s) := by
  have hw1 : Measurable fun p : ℝ≥0 × (List ℕ → ℕ × ℝ≥0) ↦
      ENNReal.ofReal (s ^ (bhPopSize p.2 (T - p.1) - 1)) :=
    (measurable_of_countable fun n : ℕ ↦ ENNReal.ofReal (s ^ (n - 1))).comp
      (measurable_uncurry_bhPopSize.comp
        (measurable_snd.prodMk (measurable_const.sub measurable_fst)))
  exact Measurable.tsum fun v ↦ measurable_lineageSum_param j T hA ℓ' v _ hw1

private def lineagePowStepF (T : ℝ≥0) (j : ℕ) (A : Set (Fin (j + 1) → ℝ≥0))
    (ℓ : Fin (j + 1) → ℕ) (s : ℝ) (z : (ℕ × ℝ≥0) × (ℕ → List ℕ → ℕ × ℝ≥0)) : ℝ≥0∞ :=
  if z.1.1 = ℓ 0 ∧ z.1.2 ≤ T then
    ∑ c ∈ Finset.range (ℓ 0),
      lineagePowStepTerm T j A (fun i ↦ ℓ i.succ) s (z.1.2, z.2 c) *
        ∏ r ∈ (Finset.range (ℓ 0)).erase c,
          ENNReal.ofReal (s ^ bhPopSize (z.2 r) (T - z.1.2))
  else 0

private lemma measurable_lineagePowStepF (T : ℝ≥0) (j : ℕ) {A : Set (Fin (j + 1) → ℝ≥0)}
    (hA : MeasurableSet A) (ℓ : Fin (j + 1) → ℕ) (s : ℝ) :
    Measurable (lineagePowStepF T j A ℓ s) := by
  refine Measurable.ite ?_ ?_ measurable_const
  · exact ((measurable_fst.comp measurable_fst) (measurableSet_singleton (ℓ 0))).inter
      (measurableSet_le (measurable_snd.comp measurable_fst) measurable_const)
  · refine Finset.measurable_sum _ fun c _ ↦ ?_
    have hm_proj_c : Measurable fun z : (ℕ × ℝ≥0) × (ℕ → List ℕ → ℕ × ℝ≥0) ↦
        (z.1.2, z.2 c) :=
      (measurable_snd.comp measurable_fst).prodMk ((measurable_pi_apply c).comp measurable_snd)
    have hm_pop : ∀ r : ℕ, Measurable fun z : (ℕ × ℝ≥0) × (ℕ → List ℕ → ℕ × ℝ≥0) ↦
        ENNReal.ofReal (s ^ bhPopSize (z.2 r) (T - z.1.2)) := fun r ↦ by
      have hm1 : Measurable fun z : (ℕ × ℝ≥0) × (ℕ → List ℕ → ℕ × ℝ≥0) ↦ z.2 r :=
        (measurable_pi_apply r).comp measurable_snd
      have hm2 : Measurable fun z : (ℕ × ℝ≥0) × (ℕ → List ℕ → ℕ × ℝ≥0) ↦ T - z.1.2 :=
        measurable_const.sub (measurable_snd.comp measurable_fst)
      exact (measurable_of_countable fun n : ℕ ↦ ENNReal.ofReal (s ^ n)).comp
        (measurable_uncurry_bhPopSize.comp (hm1.prodMk hm2))
    exact ((measurable_lineagePowStepTerm T j hA (fun i ↦ ℓ i.succ) s).comp hm_proj_c).mul
      (Finset.measurable_prod _ fun r _ ↦ hm_pop r)

private def lineagePowG (ν : Measure ℕ) (μ : Measure ℝ≥0) (T : ℝ≥0) (j : ℕ)
    (A : Set (Fin (j + 1) → ℝ≥0)) (ℓ : Fin (j + 1) → ℕ) (s : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  let E₀ := {q : ℝ≥0 × (ℕ → ℝ≥0) |
    q.2 ∈ bhRenewalSlice (T - q.1) j ∧ lineageCons j q.1 (bhRenewalVec j q.2) ∈ A}
  ENNReal.ofReal ((bhPGF ν μ (T - t) s) ^ (ℓ 0 - 1)) *
    ∫⁻ η in Prod.mk t ⁻¹' E₀,
      (∏ i : Fin j,
        ENNReal.ofReal ((bhPGF ν μ (T - (t + bhRenewalVec j η i)) s) ^ (ℓ i.succ - 1)))
      ∂(Measure.infinitePi fun _ : ℕ ↦ μ)

private lemma measurable_lineagePowG (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (T : ℝ≥0) (j : ℕ) {A : Set (Fin (j + 1) → ℝ≥0)}
    (hA : MeasurableSet A) (ℓ : Fin (j + 1) → ℕ) (s : ℝ) :
    Measurable (lineagePowG ν μ T j A ℓ s) := by
  let E₀ := {q : ℝ≥0 × (ℕ → ℝ≥0) |
    q.2 ∈ bhRenewalSlice (T - q.1) j ∧ lineageCons j q.1 (bhRenewalVec j q.2) ∈ A}
  have hE₀_meas : MeasurableSet E₀ := measurableSet_renewalStepBase j T hA
  have hm_pgf0 : Measurable fun t : ℝ≥0 ↦ ENNReal.ofReal ((bhPGF ν μ (T - t) s) ^ (ℓ 0 - 1)) :=
    (((measurable_bhPGF ν μ s).comp (measurable_const.sub measurable_id)).pow_const
      (ℓ 0 - 1)).ennreal_ofReal
  have hm_kern : Measurable fun t : ℝ≥0 ↦
      ∫⁻ η, E₀.indicator (fun q ↦ ∏ i : Fin j,
        ENNReal.ofReal ((bhPGF ν μ (T - (q.1 + bhRenewalVec j q.2 i)) s) ^ (ℓ i.succ - 1)))
        (t, η) ∂(Measure.infinitePi fun _ : ℕ ↦ μ) :=
    ((measurable_prod_bhPGF_step ν μ T j (fun i ↦ ℓ i.succ) s).indicator
      hE₀_meas).lintegral_prod_right'
  have heq_kern : ∀ t : ℝ≥0, (∫⁻ η in Prod.mk t ⁻¹' E₀,
        (∏ i : Fin j,
          ENNReal.ofReal ((bhPGF ν μ (T - (t + bhRenewalVec j η i)) s) ^ (ℓ i.succ - 1)))
        ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) =
      ∫⁻ η, E₀.indicator (fun q ↦ ∏ i : Fin j,
        ENNReal.ofReal ((bhPGF ν μ (T - (q.1 + bhRenewalVec j q.2 i)) s) ^ (ℓ i.succ - 1)))
        (t, η) ∂(Measure.infinitePi fun _ : ℕ ↦ μ) := by
    intro t
    rw [← lintegral_indicator (hE₀_meas.preimage measurable_prodMk_left)]
    refine lintegral_congr fun η ↦ ?_
    by_cases hη : (t, η) ∈ E₀ <;> simp [hη]
  change Measurable fun t ↦
    ENNReal.ofReal ((bhPGF ν μ (T - t) s) ^ (ℓ 0 - 1)) *
      ∫⁻ η in Prod.mk t ⁻¹' E₀, (∏ i : Fin j,
        ENNReal.ofReal ((bhPGF ν μ (T - (t + bhRenewalVec j η i)) s) ^ (ℓ i.succ - 1)))
        ∂(Measure.infinitePi fun _ : ℕ ↦ μ)
  simp_rw [heq_kern]
  exact hm_pgf0.mul hm_kern

private lemma lintegral_lineagePowG_Iic (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (T : ℝ≥0) (j : ℕ)
    {A : Set (Fin (j + 1) → ℝ≥0)} (hA : MeasurableSet A) (ℓ : Fin (j + 1) → ℕ) (s : ℝ) :
    (∫⁻ t in Iic T, lineagePowG ν μ T j A ℓ s t ∂μ) =
      ∫⁻ ξ in bhRenewalSlice T (j + 1) ∩ bhRenewalVec (j + 1) ⁻¹' A,
        (∏ i : Fin (j + 1),
          ENNReal.ofReal ((bhPGF ν μ (T - bhRenewalVec (j + 1) ξ i) s) ^ (ℓ i - 1)))
        ∂(Measure.infinitePi fun _ : ℕ ↦ μ) := by
  let Pμ := Measure.infinitePi fun _ : ℕ ↦ μ
  let E₀ := {q : ℝ≥0 × (ℕ → ℝ≥0) |
    q.2 ∈ bhRenewalSlice (T - q.1) j ∧ lineageCons j q.1 (bhRenewalVec j q.2) ∈ A}
  have hE₀_meas : MeasurableSet E₀ := measurableSet_renewalStepBase j T hA
  let E := {q : ℝ≥0 × (ℕ → ℝ≥0) |
    q.1 ≤ T ∧ q.2 ∈ bhRenewalSlice (T - q.1) j ∧ lineageCons j q.1 (bhRenewalVec j q.2) ∈ A}
  have hE_meas : MeasurableSet E := measurableSet_renewalStep j T hA
  let W : ℝ≥0 × (ℕ → ℝ≥0) → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal ((bhPGF ν μ (T - q.1) s) ^ (ℓ 0 - 1)) *
      ∏ i : Fin j,
        ENNReal.ofReal ((bhPGF ν μ (T - (q.1 + bhRenewalVec j q.2 i)) s) ^ (ℓ i.succ - 1))
  have hW_meas : Measurable W :=
    ((((measurable_bhPGF ν μ s).comp (measurable_const.sub measurable_fst)).pow_const
      (ℓ 0 - 1)).ennreal_ofReal).mul (measurable_prod_bhPGF_step ν μ T j (fun i ↦ ℓ i.succ) s)
  have heq_G : ∀ t : ℝ≥0, (Iic T).indicator (lineagePowG ν μ T j A ℓ s) t =
      ∫⁻ η, E.indicator W (t, η) ∂Pμ := fun t ↦ by
    by_cases ht : t ≤ T
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr ht)]
      have hset_eq : (fun η ↦ E.indicator W (t, η)) =
          (Prod.mk t ⁻¹' E₀).indicator (fun η ↦
            ENNReal.ofReal ((bhPGF ν μ (T - t) s) ^ (ℓ 0 - 1)) *
              ∏ i : Fin j,
                ENNReal.ofReal
                  ((bhPGF ν μ (T - (t + bhRenewalVec j η i)) s) ^ (ℓ i.succ - 1))) := by
        ext η
        by_cases hη : (t, η) ∈ E₀
        · have hmemE : (t, η) ∈ E := ⟨ht, hη⟩
          simp [W, hη, hmemE, Set.indicator_of_mem]
        · have hnotE : (t, η) ∉ E := fun h ↦ hη h.2
          simp [hη, hnotE, Set.indicator_of_notMem]
      rw [hset_eq, lintegral_indicator (hE₀_meas.preimage measurable_prodMk_left)]
      dsimp only [lineagePowG]
      exact (lintegral_const_mul _ ((measurable_prod_bhPGF_step ν μ T j
        (fun i ↦ ℓ i.succ) s).comp measurable_prodMk_left)).symm
    · rw [Set.indicator_of_notMem (fun h ↦ ht (Set.mem_Iic.mp h))]
      have hzero : ∀ η, E.indicator W (t, η) = 0 := fun η ↦
        Set.indicator_of_notMem (fun (h : (t, η) ∈ E) ↦ ht h.1) _
      simp_rw [hzero, lintegral_zero]
  rw [← lintegral_indicator measurableSet_Iic]
  simp_rw [heq_G]
  let ht_map : (ℕ → ℝ≥0) → ℝ≥0 × (ℕ → ℝ≥0) := fun ξ ↦ (ξ 0, fun r ↦ ξ (r + 1))
  have hm_ht : Measurable ht_map :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (r + 1))
  rw [← lintegral_prod _ (hW_meas.indicator hE_meas).aemeasurable, ← infinitePi_map_headTail μ,
    lintegral_map (hW_meas.indicator hE_meas) hm_ht, ← headTail_preimage_renewalStep j T A]
  have hpre_ind : (fun ξ : ℕ → ℝ≥0 ↦ E.indicator W (ht_map ξ)) =
      (ht_map ⁻¹' E).indicator (fun ξ ↦ ∏ i : Fin (j + 1),
        ENNReal.ofReal ((bhPGF ν μ (T - bhRenewalVec (j + 1) ξ i) s) ^ (ℓ i - 1))) := by
    ext ξ
    by_cases hξ : ht_map ξ ∈ E
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem (show ξ ∈ ht_map ⁻¹' E from hξ)]
      dsimp only [W]
      rw [Fin.prod_univ_succ]
      congr 1
      · simp [ht_map]
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [ht_map]
    · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem (show ξ ∉ ht_map ⁻¹' E from hξ)]
  rw [hpre_ind, lintegral_indicator (hE_meas.preimage hm_ht)]

private lemma lintegral_lineagePowStepF_inner (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (T : ℝ≥0) (j : ℕ)
    {A : Set (Fin (j + 1) → ℝ≥0)} (hA : MeasurableSet A) (ℓ : Fin (j + 1) → ℕ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ih_step : ∀ (t : ℝ≥0) {A' : Set (Fin j → ℝ≥0)}, MeasurableSet A' →
      ∫⁻ ω, ∑' v : List ℕ,
        (@ite ℝ≥0∞ (v.length = j ∧ v ∈ bhAliveAtSet ω (T - t) ∧
            bhLineageTimesLen j ω v ∈ A' ∧ bhLineageOffspringLen j ω v = fun i ↦ ℓ i.succ)
          (Classical.propDecidable _) (ENNReal.ofReal (s ^ (bhPopSize ω (T - t) - 1))) 0)
          ∂bhTreeMeasure ν μ =
        (∏ i : Fin j, (ℓ i.succ : ℝ≥0∞) * ν {ℓ i.succ}) *
          ∫⁻ ξ in bhRenewalSlice (T - t) j ∩ bhRenewalVec j ⁻¹' A',
            (∏ i : Fin j,
              ENNReal.ofReal ((bhPGF ν μ (T - t - bhRenewalVec j ξ i) s) ^ (ℓ i.succ - 1)))
            ∂(Measure.infinitePi fun _ : ℕ ↦ μ))
    (p : ℕ × ℝ≥0) :
    (∫⁻ g, lineagePowStepF T j A ℓ s (p, g)
        ∂(Measure.infinitePi fun _ : ℕ ↦ bhTreeMeasure ν μ)) =
      if p.1 = ℓ 0 ∧ p.2 ≤ T then
        ((ℓ 0 : ℝ≥0∞) * ∏ i : Fin j, (ℓ i.succ : ℝ≥0∞) * ν {ℓ i.succ}) *
          lineagePowG ν μ T j A ℓ s p.2
      else 0 := by
  classical
  let P := bhTreeMeasure ν μ
  let Q := Measure.infinitePi fun _ : ℕ ↦ P
  let ℓ' : Fin j → ℕ := fun i ↦ ℓ i.succ
  let A_slice : Set (Fin j → ℝ≥0) := {x | lineageCons j p.2 x ∈ A}
  have hA_slice_meas : MeasurableSet A_slice :=
    ((measurable_lineageCons j).comp (measurable_const.prodMk measurable_id)) hA
  let E₀ := {q : ℝ≥0 × (ℕ → ℝ≥0) |
    q.2 ∈ bhRenewalSlice (T - q.1) j ∧ lineageCons j q.1 (bhRenewalVec j q.2) ∈ A}
  let Cprod : ℝ≥0∞ := ∏ i : Fin j, (ℓ' i : ℝ≥0∞) * ν {ℓ' i}
  dsimp only [lineagePowStepF]
  by_cases hp : p.1 = ℓ 0 ∧ p.2 ≤ T
  · rw [ite_eq_left hp, lintegral_congr fun _ ↦ ite_eq_left hp]
    let H : (List ℕ → ℕ × ℝ≥0) → ℝ≥0∞ := fun ω' ↦ ∑' v : List ℕ,
      @ite ℝ≥0∞ (v.length = j ∧ v ∈ bhAliveAtSet ω' (T - p.2) ∧
          bhLineageTimesLen j ω' v ∈ A_slice ∧ bhLineageOffspringLen j ω' v = ℓ')
        (Classical.propDecidable _) (ENNReal.ofReal (s ^ (bhPopSize ω' (T - p.2) - 1))) 0
    let K : (List ℕ → ℕ × ℝ≥0) → ℝ≥0∞ := fun ω' ↦ ENNReal.ofReal (s ^ bhPopSize ω' (T - p.2))
    have hH_meas : Measurable H :=
      measurable_lineageSum j (T - p.2) hA_slice_meas ℓ' _
        ((measurable_of_countable fun n : ℕ ↦ ENNReal.ofReal (s ^ (n - 1))).comp
          (measurable_bhPopSize (T - p.2)))
    have hK_meas : Measurable K :=
      (measurable_of_countable fun n : ℕ ↦ ENNReal.ofReal (s ^ n)).comp
        (measurable_bhPopSize (T - p.2))
    have hm_summand : ∀ c : ℕ, Measurable fun g : ℕ → List ℕ → ℕ × ℝ≥0 ↦
        H (g c) * ∏ r ∈ (Finset.range (ℓ 0)).erase c, K (g r) := fun c ↦
      (hH_meas.comp (measurable_pi_apply c)).mul
        (Finset.measurable_prod _ fun r _ ↦ hK_meas.comp (measurable_pi_apply r))
    have hrew : (fun g : ℕ → List ℕ → ℕ × ℝ≥0 ↦ ∑ c ∈ Finset.range (ℓ 0),
          lineagePowStepTerm T j A ℓ' s (p.2, g c) *
            ∏ r ∈ (Finset.range (ℓ 0)).erase c,
              ENNReal.ofReal (s ^ bhPopSize (g r) (T - p.2))) =
        fun g ↦ ∑ c ∈ Finset.range (ℓ 0),
          H (g c) * ∏ r ∈ (Finset.range (ℓ 0)).erase c, K (g r) := rfl
    rw [hrew, lintegral_finsetSum _ fun c _ ↦ hm_summand c]
    have hterm : ∀ c ∈ Finset.range (ℓ 0),
        (∫⁻ g, H (g c) * ∏ r ∈ (Finset.range (ℓ 0)).erase c, K (g r) ∂Q) =
          Cprod * lineagePowG ν μ T j A ℓ s p.2 := by
      intro c hc
      rw [lintegral_prod_erase_bhPopSize P (ℓ 0) hc hH_meas hK_meas,
        ih_step p.2 hA_slice_meas, lintegral_ofReal_pow_bhPopSize ν μ (T - p.2) hs,
        ← ENNReal.ofReal_pow (bhPGF_mem_Icc ν μ (T - p.2) hs).1]
      have hslice : bhRenewalSlice (T - p.2) j ∩ bhRenewalVec j ⁻¹' A_slice =
          Prod.mk p.2 ⁻¹' E₀ := by
        ext η; simp [E₀, A_slice]
      rw [hslice]
      have hsub_eq : (fun η : ℕ → ℝ≥0 ↦ ∏ i : Fin j,
            ENNReal.ofReal ((bhPGF ν μ (T - p.2 - bhRenewalVec j η i) s) ^ (ℓ' i - 1))) =
          fun η ↦ ∏ i : Fin j,
            ENNReal.ofReal ((bhPGF ν μ (T - (p.2 + bhRenewalVec j η i)) s) ^ (ℓ' i - 1)) := by
        funext η; refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [tsub_tsub]
      rw [hsub_eq]
      dsimp only [lineagePowG, Cprod, E₀, ℓ']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  · rw [lintegral_congr fun _ ↦ ite_eq_right hp, lintegral_zero, ite_eq_right hp]

/-- **Weighted many-to-one (spine) expectation identity** on `ProbabilityTheory.bhTreeMeasure`:
under almost-sure nonexplosion `∀ᵐ ω ∂bhTreeMeasure ν μ, bhBornCount ω T < ⊤` at horizon `T`,
for `s ∈ [0, 1]` the `s ^ (bhPopSize ω T - 1)`-weighted sum over alive lineages of length `j`
with ancestral reproduction times in `A` and offspring counts `ℓ` equals
`(∏ i, ℓ i * ν {ℓ i})` times the integral of
`∏ i, (bhPGF ν μ (T - bhRenewalVec j ξ i) s) ^ (ℓ i - 1)` over the renewal slice
`bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A`. -/
theorem lintegral_tsum_bhAliveAtSet_lineage_pow_sub_one (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (T : ℝ≥0)
    (hfin : ∀ᵐ ω ∂bhTreeMeasure ν μ, bhBornCount ω T < ⊤) (j : ℕ)
    {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A) (ℓ : Fin j → ℕ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫⁻ ω, ∑' u : List ℕ,
      (@ite ℝ≥0∞ (u.length = j ∧ u ∈ bhAliveAtSet ω T ∧
          bhLineageTimesLen j ω u ∈ A ∧ bhLineageOffspringLen j ω u = ℓ)
        (Classical.propDecidable _) (ENNReal.ofReal (s ^ (bhPopSize ω T - 1))) 0)
        ∂bhTreeMeasure ν μ =
      (∏ i : Fin j, (ℓ i : ℝ≥0∞) * ν {ℓ i}) *
        ∫⁻ ξ in bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A,
          (∏ i : Fin j,
            ENNReal.ofReal ((bhPGF ν μ (T - bhRenewalVec j ξ i) s) ^ (ℓ i - 1)))
          ∂(Measure.infinitePi fun _ : ℕ ↦ μ) := by
  classical
  induction j generalizing T with
  | zero =>
    let x₀ : Fin 0 → ℝ≥0 := Fin.elim0
    have hsub_t : ∀ ω u, bhLineageTimesLen 0 ω u = x₀ := fun _ _ ↦ funext fun i ↦ i.elim0
    have hsub_o : ∀ ω u, bhLineageOffspringLen 0 ω u = ℓ := fun _ _ ↦ funext fun i ↦ i.elim0
    have htsum : ∀ ω : List ℕ → ℕ × ℝ≥0,
        (∑' u : List ℕ,
          @ite ℝ≥0∞ (u.length = 0 ∧ u ∈ bhAliveAtSet ω T ∧
              bhLineageTimesLen 0 ω u ∈ A ∧ bhLineageOffspringLen 0 ω u = ℓ)
            (Classical.propDecidable _) (ENNReal.ofReal (s ^ (bhPopSize ω T - 1))) 0) =
          @ite ℝ≥0∞ (T < (ω []).2 ∧ x₀ ∈ A) (Classical.propDecidable _) 1 0 := fun ω ↦ by
      rw [tsum_eq_single ([] : List ℕ)]
      · by_cases hlt : T < (ω []).2
        · simp [hlt, bhPopSize_of_lt_rootLifetime hlt, hsub_t ω [], hsub_o ω []]
        · simp [hlt]
      · intro u hu; simp [hu]
    simp_rw [htsum, Fin.prod_univ_zero, one_mul, setLIntegral_const, one_mul]
    exact lintegral_root_lt_eq ν μ T A
  | succ j ih =>
    let P := bhTreeMeasure ν μ
    let Q := Measure.infinitePi fun _ : ℕ ↦ P
    let Pμ := Measure.infinitePi fun _ : ℕ ↦ μ
    let ℓ₀ : ℕ := ℓ 0
    let ℓ' : Fin j → ℕ := fun i ↦ ℓ i.succ
    have hfin_sub : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, bhBornCount ω (T - t) < ⊤ := fun t ↦ by
      filter_upwards [hfin] with ω hω
      exact (bhBornCount_mono ω (tsub_le_self : T - t ≤ T)).trans_lt hω
    have hF_meas : Measurable (lineagePowStepF T j A ℓ s) :=
      measurable_lineagePowStepF T j hA ℓ s
    have hcomp_ae : (fun ω : List ℕ → ℕ × ℝ≥0 ↦ ∑' u : List ℕ,
          @ite ℝ≥0∞ (u.length = j + 1 ∧ u ∈ bhAliveAtSet ω T ∧
              bhLineageTimesLen (j + 1) ω u ∈ A ∧ bhLineageOffspringLen (j + 1) ω u = ℓ)
            (Classical.propDecidable _) (ENNReal.ofReal (s ^ (bhPopSize ω T - 1))) 0) =ᵐ[P]
        fun ω ↦ lineagePowStepF T j A ℓ s (ω [], fun c ↦ bhShift [c] ω) := by
      filter_upwards [hfin] with ω hω
      exact tsum_lineage_pow_sub_one_eq_root ((bhPopCount_le_bhBornCount ω T).trans_lt hω) j A ℓ
        hs.1
    let Cprod : ℝ≥0∞ := ∏ i : Fin j, (ℓ' i : ℝ≥0∞) * ν {ℓ' i}
    have hinner : ∀ p : ℕ × ℝ≥0,
        ∫⁻ g, lineagePowStepF T j A ℓ s (p, g) ∂Q =
          if p.1 = ℓ₀ ∧ p.2 ≤ T then ((ℓ₀ : ℝ≥0∞) * Cprod) * lineagePowG ν μ T j A ℓ s p.2
          else 0 :=
      lintegral_lineagePowStepF_inner ν μ T j hA ℓ hs
        (fun t {A'} hA' ↦ ih (T - t) (hfin_sub t) hA' ℓ')
    have hG_meas := measurable_lineagePowG ν μ T j hA ℓ s
    have hpm : Measurable (fun p : ℕ × ℝ≥0 ↦
        if p.1 = ℓ₀ ∧ p.2 ≤ T then ((ℓ₀ : ℝ≥0∞) * Cprod) * lineagePowG ν μ T j A ℓ s p.2
        else 0) :=
      Measurable.ite
        ((measurable_fst (measurableSet_singleton ℓ₀)).inter
          (measurableSet_le measurable_snd measurable_const))
        (measurable_const.mul (hG_meas.comp measurable_snd)) measurable_const
    calc ∫⁻ ω, ∑' u : List ℕ,
          @ite ℝ≥0∞ (u.length = j + 1 ∧ u ∈ bhAliveAtSet ω T ∧
              bhLineageTimesLen (j + 1) ω u ∈ A ∧ bhLineageOffspringLen (j + 1) ω u = ℓ)
            (Classical.propDecidable _) (ENNReal.ofReal (s ^ (bhPopSize ω T - 1))) 0 ∂P
        = ∫⁻ ω, lineagePowStepF T j A ℓ s (ω [], fun c ↦ bhShift [c] ω) ∂P :=
          lintegral_congr_ae hcomp_ae
      _ = ∫⁻ z, lineagePowStepF T j A ℓ s z ∂((ν.prod μ).prod Q) := by
          rw [← lintegral_map hF_meas measurable_bhRootTuple, bhTreeMeasure_map_root_shift]
      _ = ∫⁻ p : ℕ × ℝ≥0, ∫⁻ g, lineagePowStepF T j A ℓ s (p, g) ∂Q ∂(ν.prod μ) :=
          lintegral_prod _ hF_meas.aemeasurable
      _ = ∫⁻ p : ℕ × ℝ≥0,
            (if p.1 = ℓ₀ ∧ p.2 ≤ T then ((ℓ₀ : ℝ≥0∞) * Cprod) * lineagePowG ν μ T j A ℓ s p.2
              else 0) ∂(ν.prod μ) :=
          lintegral_congr hinner
      _ = ∫⁻ k : ℕ, ∫⁻ t : ℝ≥0,
            (if k = ℓ₀ ∧ t ≤ T then ((ℓ₀ : ℝ≥0∞) * Cprod) * lineagePowG ν μ T j A ℓ s t else 0)
            ∂μ ∂ν :=
          lintegral_prod _ hpm.aemeasurable
      _ = (ν {ℓ₀} * ((ℓ₀ : ℝ≥0∞) * Cprod)) * ∫⁻ t in Iic T, lineagePowG ν μ T j A ℓ s t ∂μ :=
          lintegral_singleton_mul_setIntegral_le ℓ₀ ((ℓ₀ : ℝ≥0∞) * Cprod) T hG_meas
      _ = (∏ i : Fin (j + 1), (ℓ i : ℝ≥0∞) * ν {ℓ i}) *
            ∫⁻ ξ in bhRenewalSlice T (j + 1) ∩ bhRenewalVec (j + 1) ⁻¹' A,
              (∏ i : Fin (j + 1),
                ENNReal.ofReal ((bhPGF ν μ (T - bhRenewalVec (j + 1) ξ i) s) ^ (ℓ i - 1)))
              ∂Pμ := by
          rw [lintegral_lineagePowG_Iic ν μ T j hA ℓ s, Fin.prod_univ_succ]
          congr 1
          dsimp only [Cprod, ℓ₀, ℓ']
          ring

/-- Concrete non-vacuity witness for the spine expectation identities:
with `ν = binaryOffspringMeasure (1 / 4) 0 (3 / 4)` and `μ = Measure.dirac 1`, nonexplosion holds
at `T = 1`, the unweighted spine expectation at `j = 1`, `ℓ = ![2]` equals `ENNReal.ofReal (3 / 2)`,
and the `s ^ (bhPopSize ω 1 - 1)`-weighted spine expectation at `s = 1 / 2` equals
`ENNReal.ofReal (3 / 4) > 0`. -/
theorem exists_bhLineage_witness :
    ∃ (ν : Measure ℕ) (μ : Measure ℝ≥0),
      IsProbabilityMeasure ν ∧ IsProbabilityMeasure μ ∧
      (∀ᵐ ω ∂bhTreeMeasure ν μ, bhBornCount ω 1 < ⊤) ∧
      (∫⁻ ω, ∑' u : List ℕ,
        @ite ℝ≥0∞ (u.length = 1 ∧ u ∈ bhAliveAtSet ω 1 ∧
            bhLineageTimesLen 1 ω u ∈ (Set.univ : Set (Fin 1 → ℝ≥0)) ∧
            bhLineageOffspringLen 1 ω u = fun _ ↦ 2)
          (Classical.propDecidable _) (1 : ℝ≥0∞) 0 ∂bhTreeMeasure ν μ) = ENNReal.ofReal (3 / 2) ∧
      0 < (∫⁻ ω, ∑' u : List ℕ,
        @ite ℝ≥0∞ (u.length = 1 ∧ u ∈ bhAliveAtSet ω 1 ∧
            bhLineageTimesLen 1 ω u ∈ (Set.univ : Set (Fin 1 → ℝ≥0)) ∧
            bhLineageOffspringLen 1 ω u = fun _ ↦ 2)
          (Classical.propDecidable _) (ENNReal.ofReal ((1 / 2 : ℝ) ^ (bhPopSize ω 1 - 1))) 0
        ∂bhTreeMeasure ν μ) ∧
      (∫⁻ ω, ∑' u : List ℕ,
        @ite ℝ≥0∞ (u.length = 1 ∧ u ∈ bhAliveAtSet ω 1 ∧
            bhLineageTimesLen 1 ω u ∈ (Set.univ : Set (Fin 1 → ℝ≥0)) ∧
            bhLineageOffspringLen 1 ω u = fun _ ↦ 2)
          (Classical.propDecidable _) (ENNReal.ofReal ((1 / 2 : ℝ) ^ (bhPopSize ω 1 - 1))) 0
        ∂bhTreeMeasure ν μ) = ENNReal.ofReal (3 / 4) := by
  let ν : Measure ℕ := binaryOffspringMeasure (1 / 4) 0 (3 / 4)
  let μ : Measure ℝ≥0 := Measure.dirac 1
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hν_mean : HasFiniteOffspringMean ν :=
    hasFiniteOffspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hμ0 : μ {0} = 0 := by
    simp [μ, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ≥0))]
  have h0 : offspringMean ν * μ.real {0} < 1 := by
    simp [Measure.real, hμ0]
  have hfin : ∀ᵐ ω ∂bhTreeMeasure ν μ, bhBornCount ω 1 < ⊤ := by
    filter_upwards [ae_forall_bhBornCount_lt_top ν μ h0] with ω hω
    exact hω 1
  let Pμ := Measure.infinitePi fun _ : ℕ ↦ μ
  have hae_one : ∀ᵐ ξ ∂Pμ, ξ = fun _ : ℕ ↦ (1 : ℝ≥0) := by
    have hcoord : ∀ n : ℕ, ∀ᵐ ξ ∂Pμ, ξ n = 1 := fun n ↦ by
      rw [ae_iff]
      have hpre : {ξ : ℕ → ℝ≥0 | ¬ ξ n = 1} = (fun ξ : ℕ → ℝ≥0 ↦ ξ n) ⁻¹' ({1}ᶜ) := by
        ext ξ; simp
      rw [hpre, ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton 1).compl,
        Measure.infinitePi_map_eval]
      simp [μ, Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ≥0)).compl]
    filter_upwards [ae_all_iff.mpr hcoord] with ξ hξ
    exact funext hξ
  have hξ_mem : (fun _ : ℕ ↦ (1 : ℝ≥0)) ∈
      bhRenewalSlice 1 1 ∩ bhRenewalVec 1 ⁻¹' (Set.univ : Set (Fin 1 → ℝ≥0)) := by
    refine ⟨?_, Set.mem_univ _⟩
    rw [mem_bhRenewalSlice_iff]
    simp [TauCeti.Probability.arrival_def]
  have hslice_prob : Pμ (bhRenewalSlice 1 1 ∩ bhRenewalVec 1 ⁻¹' Set.univ) = 1 := by
    have hae_set : (bhRenewalSlice 1 1 ∩ bhRenewalVec 1 ⁻¹' (Set.univ : Set (Fin 1 → ℝ≥0))) =ᵐ[Pμ]
        Set.univ := by
      rw [ae_eq_set]
      refine ⟨by simp, ?_⟩
      refine measure_mono_null (fun ξ hξ ↦ ?_) (ae_iff.mp hae_one)
      intro heq
      exact hξ.2 (heq ▸ hξ_mem)
    rw [measure_congr hae_set, measure_univ]
  have hν2 : ν {2} = ENNReal.ofReal (3 / 4) := by
    rw [binaryOffspringMeasure_apply]
    simp
  have hpref : (∏ i : Fin 1, (((fun _ : Fin 1 ↦ 2) i : ℕ) : ℝ≥0∞) * ν {2}) =
      ENNReal.ofReal (3 / 2) := by
    rw [Fin.prod_univ_one, hν2, show ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hunw : (∫⁻ ω, ∑' u : List ℕ,
        @ite ℝ≥0∞ (u.length = 1 ∧ u ∈ bhAliveAtSet ω 1 ∧
            bhLineageTimesLen 1 ω u ∈ (Set.univ : Set (Fin 1 → ℝ≥0)) ∧
            bhLineageOffspringLen 1 ω u = fun _ ↦ 2)
          (Classical.propDecidable _) (1 : ℝ≥0∞) 0 ∂bhTreeMeasure ν μ) =
      ENNReal.ofReal (3 / 2) := by
    rw [lintegral_tsum_bhAliveAtSet_lineage ν μ 1 1 MeasurableSet.univ (fun _ ↦ 2), hpref,
      hslice_prob, mul_one]
  have hpgf0 : bhPGF ν μ 0 (1 / 2) = 1 / 2 :=
    bhPGF_zero_of_null_zero ν μ hμ0 (by norm_num)
  have hwt : (∫⁻ ω, ∑' u : List ℕ,
        @ite ℝ≥0∞ (u.length = 1 ∧ u ∈ bhAliveAtSet ω 1 ∧
            bhLineageTimesLen 1 ω u ∈ (Set.univ : Set (Fin 1 → ℝ≥0)) ∧
            bhLineageOffspringLen 1 ω u = fun _ ↦ 2)
          (Classical.propDecidable _) (ENNReal.ofReal ((1 / 2 : ℝ) ^ (bhPopSize ω 1 - 1))) 0
        ∂bhTreeMeasure ν μ) = ENNReal.ofReal (3 / 4) := by
    rw [lintegral_tsum_bhAliveAtSet_lineage_pow_sub_one ν μ 1 hfin 1 MeasurableSet.univ
        (fun _ ↦ 2) (s := 1 / 2) (by norm_num), hpref]
    have hset_int : (∫⁻ ξ in bhRenewalSlice 1 1 ∩ bhRenewalVec 1 ⁻¹' Set.univ,
          (∏ i : Fin 1,
            ENNReal.ofReal ((bhPGF ν μ (1 - bhRenewalVec 1 ξ i) (1 / 2)) ^ (2 - 1))) ∂Pμ) =
        ENNReal.ofReal (1 / 2) := by
      have hae_int : (fun ξ : ℕ → ℝ≥0 ↦ ∏ i : Fin 1,
            ENNReal.ofReal ((bhPGF ν μ (1 - bhRenewalVec 1 ξ i) (1 / 2)) ^ (2 - 1))) =ᵐ[Pμ]
          fun _ ↦ ENNReal.ofReal (1 / 2) := by
        filter_upwards [hae_one] with ξ hξ
        subst hξ
        rw [Fin.prod_univ_one]
        have hrv : bhRenewalVec 1 (fun _ : ℕ ↦ (1 : ℝ≥0)) 0 = 1 := by simp
        simp only [hrv, tsub_self, Nat.reduceSub, pow_one, hpgf0]
      rw [Set.preimage_univ, Set.inter_univ,
        ← lintegral_indicator (measurableSet_bhRenewalSlice 1 1)]
      have hae_ind : (bhRenewalSlice 1 1).indicator
            (fun ξ ↦ ∏ i : Fin 1,
              ENNReal.ofReal ((bhPGF ν μ (1 - bhRenewalVec 1 ξ i) (1 / 2)) ^ (2 - 1))) =ᵐ[Pμ]
          fun _ ↦ ENNReal.ofReal (1 / 2) := by
        filter_upwards [hae_one, hae_int] with ξ hξ hval
        have hmem : ξ ∈ bhRenewalSlice 1 1 := hξ.symm ▸ hξ_mem.1
        rw [Set.indicator_of_mem hmem, hval]
      rw [lintegral_congr_ae hae_ind, lintegral_const, measure_univ, mul_one]
    rw [hset_int, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  refine ⟨ν, μ, hν_prob, inferInstance, hfin, hunw, ?_, hwt⟩
  rw [hwt]
  exact ENNReal.ofReal_pos.mpr (by norm_num)

end SpineIdentities

end Papers.arxiv_2309_05998
