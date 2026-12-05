module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Becker, Davide Cenzato, Sung-Hwan
   Kim, Bojana Kodric, Riccardo Maso, Nicola Prezza, "Random Wheeler Automata",
   arXiv:2307.07267, https://arxiv.org/abs/2307.07267. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07267.Sampler
import Mathlib.Data.List.Sort

/-!
# Constant-Space Sequential Shuffler and Edge-Stream Encoding

This module formalizes the constant-space sequential shuffler primitive used in Section 3.2 and
Appendix A (`init_sequential_shuffler`, `main.tex:525-531, 700-750`) of *Random Wheeler Automata*
(`arXiv:2307.07267`), together with the column-major labeled edge-stream representation of a WDFA:

* `SeqShufflerState` (3 integer words: `offset`, `remN`, `remK`), `initSeqShuffler`, `seqGapPMF`,
  `seqPop`, `seqSampleFrom`, and `seqSampleList`.
* Exact uniformity of the sequential shuffler (`seqSampleFrom_apply_of_valid`,
  `seqSampleFrom_apply_of_not_valid`) and equivalence with `shuffleVec`
  (`seqSampleList_map_listToBitVec`).
* Streamed labeled-edge encoding `toEdgeList` and injectivity (`toEdgeList_injective`).
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2307_07267

open Cslib.Probability.PMF

/-! ## PMF Congruence Utilities -/

/-- Two `PMF.bind` expressions whose continuations agree on the support of `p` are equal. -/
theorem pmf_bind_congr_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a, p a ≠ 0 → f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  congr 1
  funext a
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ha]

/-- Two `PMF.map` expressions whose functions agree on the support of `p` are equal. -/
theorem pmf_map_congr_support {α β : Type*} (p : PMF α) (f g : α → β)
    (h : ∀ a, p a ≠ 0 → f a = g a) : p.map f = p.map g := by
  rw [PMF.map, PMF.map]
  exact pmf_bind_congr_support p _ _ fun a ha ↦ congrArg PMF.pure (h a ha)

/-! ## Concrete Constant-Space Sequential Shuffler (`init_sequential_shuffler`, `main.tex:525`) -/

/-- State of a constant-space sequential shuffler extracting `remK` uniform integers without
replacement in strictly ascending order from `{offset, ..., offset + remN - 1}` (3 words). -/
@[ext]
structure SeqShufflerState where
  /-- Smallest remaining unvisited integer. -/
  offset : ℕ
  /-- Number of remaining candidate integers. -/
  remN : ℕ
  /-- Number of remaining integers to extract. -/
  remK : ℕ

/-- Initialize a sequential shuffler for `k` elements from `{0, ..., N - 1}` (`main.tex:526`). -/
@[expose]
def initSeqShuffler (N k : ℕ) : SeqShufflerState :=
  ⟨0, N, k⟩

/-- Projection `offset = 0` of `initSeqShuffler`. -/
theorem initSeqShuffler_offset (N k : ℕ) : (initSeqShuffler N k).offset = 0 := rfl

/-- Projection `remN = N` of `initSeqShuffler`. -/
theorem initSeqShuffler_remN (N k : ℕ) : (initSeqShuffler N k).remN = N := rfl

/-- Projection `remK = k` of `initSeqShuffler`. -/
theorem initSeqShuffler_remK (N k : ℕ) : (initSeqShuffler N k).remK = k := rfl

/-- Test whether all elements have been extracted from a sequential shuffler (`S.empty()`). -/
@[expose]
def SeqShufflerState.isEmpty (s : SeqShufflerState) : Bool :=
  decide (s.remK = 0)

/-- Hockey-stick binomial identity `∑_{g=0}^{N - k} \binom{N - 1 - g}{k - 1} = \binom{N}{k}` for
`1 ≤ k ≤ N`. -/
theorem sum_range_sub_choose {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∑ g ∈ Finset.range (N - k + 1), (N - 1 - g).choose (k - 1) = N.choose k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkN
  induction d with
  | zero =>
    simp only [add_zero, Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.sub_zero, Nat.choose_self]
  | succ d ih =>
    have hsub : k + (d + 1) - k = d + 1 := by omega
    rw [hsub, Finset.sum_range_succ']
    have h0 : (k + (d + 1) - 1 - 0).choose (k - 1) = (k + d).choose (k - 1) := rfl
    rw [h0]
    have htail :
        (∑ g ∈ Finset.range (d + 1), (k + (d + 1) - 1 - (g + 1)).choose (k - 1)) =
          (k + d).choose k := by
      have hcongr :
          (∑ g ∈ Finset.range (d + 1), (k + (d + 1) - 1 - (g + 1)).choose (k - 1)) =
            ∑ g ∈ Finset.range (k + d - k + 1), (k + d - 1 - g).choose (k - 1) := by
        have hlen : k + d - k = d := by omega
        rw [hlen]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        congr 1; omega
      rw [hcongr]
      exact ih (by omega)
    rw [htail]
    have hrec : (k + (d + 1)).choose k = (k + d).choose (k - 1) + (k + d).choose k := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [show k + (d + 1) = (k + d) + 1 by omega, hk_eq]
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← hk_eq]
    rw [hrec, add_comm]

/-- Exact gap distribution for the minimum of `remK` uniform draws without replacement from
`remN` elements (`1 ≤ remK ≤ remN`). -/
@[expose]
noncomputable def seqGapPMF (remN remK : ℕ) (hk1 : 1 ≤ remK) (hkN : remK ≤ remN) : PMF ℕ :=
  ⟨fun g ↦
      if g ≤ remN - remK then
        (((remN - 1 - g).choose (remK - 1) : ℕ) : ℝ≥0∞) / ((remN.choose remK : ℕ) : ℝ≥0∞)
      else 0, by
    rw [CompleteLattice.summable.hasSum_iff]
    rw [tsum_eq_sum (s := Finset.range (remN - remK + 1))]
    · have hsum :
          (∑ g ∈ Finset.range (remN - remK + 1),
            if g ≤ remN - remK then
              (((remN - 1 - g).choose (remK - 1) : ℕ) : ℝ≥0∞) / ((remN.choose remK : ℕ) : ℝ≥0∞)
            else 0) =
          (∑ g ∈ Finset.range (remN - remK + 1),
            (((remN - 1 - g).choose (remK - 1) : ℕ) : ℝ≥0∞)) /
              ((remN.choose remK : ℕ) : ℝ≥0∞) := by
        rw [ENNReal.sum_div]
        refine Finset.sum_congr rfl fun g hg ↦ ?_
        have hle : g ≤ remN - remK := by
          rw [Finset.mem_range] at hg
          omega
        simp [hle]
      rw [hsum, ← Nat.cast_sum, sum_range_sub_choose hk1 hkN]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne')
        (ENNReal.natCast_ne_top _)
    · intro g hg
      rw [Finset.mem_range] at hg
      have hnot : ¬ g ≤ remN - remK := by omega
      simp [hnot]⟩

/-- Single `S.pop()` step of the constant-space sequential shuffler (`main.tex:526`). -/
@[expose]
noncomputable def seqPop (s : SeqShufflerState) : PMF (Option (ℕ × SeqShufflerState)) :=
  if h : 1 ≤ s.remK ∧ s.remK ≤ s.remN then
    (seqGapPMF s.remN s.remK h.1 h.2).map fun g ↦
      some (s.offset + g, ⟨s.offset + g + 1, s.remN - 1 - g, s.remK - 1⟩)
  else
    PMF.pure none

/-- Support characterization for `seqPop`: when `1 ≤ s.remK ≤ s.remN`, every outcome in the
support is `some (t, s')` with `s'.remK = s.remK - 1` and `s'.remK ≤ s'.remN`. -/
theorem seqPop_support_some {s : SeqShufflerState} (h1 : 1 ≤ s.remK) (h2 : s.remK ≤ s.remN)
    {res : Option (ℕ × SeqShufflerState)} (hres : seqPop s res ≠ 0) :
    ∃ t s', res = some (t, s') ∧ s'.remK = s.remK - 1 ∧ s'.remK ≤ s'.remN := by
  rw [seqPop, dite_eq_left ⟨h1, h2⟩, PMF.map_apply] at hres
  have hex : ∃ g : ℕ, res = some (s.offset + g, ⟨s.offset + g + 1, s.remN - 1 - g, s.remK - 1⟩) ∧
      seqGapPMF s.remN s.remK h1 h2 g ≠ 0 := by
    by_contra hnot
    apply hres
    refine tsum_eq_zero_iff.mpr fun g ↦ ?_
    split_ifs with heq
    · by_contra hne
      exact hnot ⟨g, heq, hne⟩
    · rfl
  rcases hex with ⟨g, rfl, hgap⟩
  have hgle : g ≤ s.remN - s.remK := by
    by_contra hgt
    have h0 : seqGapPMF s.remN s.remK h1 h2 g = 0 := by
      change (if g ≤ s.remN - s.remK then _ else 0) = 0
      simp [hgt]
    exact hgap h0
  exact ⟨s.offset + g, ⟨s.offset + g + 1, s.remN - 1 - g, s.remK - 1⟩, rfl, rfl,
    by dsimp only; omega⟩

/-- Popping from an exhausted sequential shuffler (`s.remK = 0`) returns `PMF.pure none`. -/
theorem seqPop_eq_pure_none_of_zero {s : SeqShufflerState} (h0 : s.remK = 0) :
    seqPop s = PMF.pure none := by
  rw [seqPop, dite_eq_right (by omega)]

/-- Full ascending sequence generated by repeatedly calling `seqPop` `k` times from state
`⟨offset, remN, k⟩`. -/
@[expose]
noncomputable def seqSampleFrom : ℕ → ℕ → ℕ → PMF (List ℕ)
  | _, _, 0 => PMF.pure []
  | offset, remN, k + 1 =>
      (seqPop ⟨offset, remN, k + 1⟩).bind fun
        | none => PMF.pure []
        | some (t, s') => (seqSampleFrom s'.offset s'.remN k).map (t :: ·)

/-- Base case: sampling `0` elements returns `PMF.pure []`. -/
theorem seqSampleFrom_zero (offset remN : ℕ) :
    seqSampleFrom offset remN 0 = PMF.pure [] := rfl

/-- Recursive step: sampling `k + 1` elements pops one element and prepends it to the remaining `k`
samples. -/
theorem seqSampleFrom_succ (offset remN k : ℕ) :
    seqSampleFrom offset remN (k + 1) =
      (seqPop ⟨offset, remN, k + 1⟩).bind fun
        | none => PMF.pure []
        | some (t, s') => (seqSampleFrom s'.offset s'.remN k).map (t :: ·) := rfl

/-- Full ascending sequence generated by `initSeqShuffler N k`. -/
@[expose]
noncomputable def seqSampleList (N k : ℕ) : PMF (List ℕ) :=
  seqSampleFrom 0 N k

/-- `seqSampleList N 0` returns `PMF.pure []`. -/
theorem seqSampleList_zero (N : ℕ) : seqSampleList N 0 = PMF.pure [] := rfl

/-- Recursive step for `seqSampleList N (k + 1)` starting from `initSeqShuffler N (k + 1)`. -/
theorem seqSampleList_succ (N k : ℕ) :
    seqSampleList N (k + 1) =
      (seqPop (initSeqShuffler N (k + 1))).bind fun
        | none => PMF.pure []
        | some (t, s') => (seqSampleFrom s'.offset s'.remN k).map (t :: ·) := rfl

/-- `seqSampleList N k` coincides with `seqSampleFrom` starting at `initSeqShuffler N k`. -/
theorem seqSampleList_eq_from_init (N k : ℕ) :
    seqSampleList N k =
      seqSampleFrom (initSeqShuffler N k).offset (initSeqShuffler N k).remN k := rfl

/-- Predicate characterizing strictly ascending `k`-element lists inside
`{offset, ..., offset + remN - 1}`. -/
@[expose]
def IsValidSortedSample (offset remN k : ℕ) (l : List ℕ) : Prop :=
  l.length = k ∧ l.Pairwise (· < ·) ∧ ∀ x ∈ l, offset ≤ x ∧ x < offset + remN

private theorem sorted_head_bound :
    ∀ (tail : List ℕ) (a bound : ℕ),
      (a :: tail).Pairwise (· < ·) → (∀ x ∈ a :: tail, x < bound) →
        a + tail.length < bound
  | [], a, bound, _, hlt => by
      simpa using hlt a (by simp)
  | b :: rest, a, bound, hpair, hlt => by
      rw [List.pairwise_cons] at hpair
      have hab : a < b := hpair.1 b (by simp)
      have hih := sorted_head_bound rest b bound hpair.2 fun x hx ↦ hlt x (by simp [hx])
      simp only [List.length_cons]
      omega

/-- Exact uniformity of `seqSampleFrom`: every strictly ascending `k`-list inside
`{offset, ..., offset + remN - 1}` receives mass `\binom{remN}{k}^{-1}`. -/
theorem seqSampleFrom_apply_of_valid (k : ℕ) :
    ∀ (offset remN : ℕ), k ≤ remN → ∀ (l : List ℕ),
      IsValidSortedSample offset remN k l →
        seqSampleFrom offset remN k l = ((remN.choose k : ℕ) : ℝ≥0∞)⁻¹ := by
  induction k with
  | zero =>
    intro offset remN _ l hvalid
    cases l with
    | nil => simp [seqSampleFrom]
    | cons a tail =>
      have := hvalid.1
      simp at this
  | succ k ih =>
    intro offset remN hkN l hvalid
    cases l with
    | nil =>
      have := hvalid.1
      simp at this
    | cons a tail =>
      rw [seqSampleFrom, seqPop]
      have hcond : 1 ≤ k + 1 ∧ k + 1 ≤ remN := ⟨Nat.succ_pos k, hkN⟩
      rw [dite_eq_left hcond, PMF.bind_map, PMF.bind_apply]
      dsimp only [Function.comp_def]
      rcases hvalid with ⟨hlen, hpair, hbnd⟩
      have htaillen : tail.length = k := by simpa using hlen
      have ha_bounds := hbnd a (by simp)
      have hhead_bnd := sorted_head_bound tail a (offset + remN) hpair fun x hx ↦ (hbnd x hx).2
      set g₀ : ℕ := a - offset
      have hg₀_le : g₀ ≤ remN - (k + 1) := by omega
      have hg₀_add : offset + g₀ = a := by omega
      rw [tsum_eq_single g₀]
      · have hmap :
            ((seqSampleFrom (offset + g₀ + 1) (remN - 1 - g₀) k).map ((offset + g₀) :: ·))
              (a :: tail) =
            seqSampleFrom (a + 1) (remN - 1 - g₀) k tail := by
          rw [hg₀_add, PMF.map_apply, tsum_eq_single tail]
          · simp
          · intro t ht
            simp [ht.symm]
        rw [hmap]
        have hk_le' : k ≤ remN - 1 - g₀ := by omega
        have htail_valid : IsValidSortedSample (a + 1) (remN - 1 - g₀) k tail := by
          rw [List.pairwise_cons] at hpair
          refine ⟨htaillen, hpair.2, fun x hx ↦ ?_⟩
          have hax : a < x := hpair.1 x hx
          have hxb := (hbnd x (by simp [hx])).2
          omega
        rw [ih (a + 1) (remN - 1 - g₀) hk_le' tail htail_valid]
        change (if g₀ ≤ remN - (k + 1) then
            (((remN - 1 - g₀).choose ((k + 1) - 1) : ℕ) : ℝ≥0∞) /
              ((remN.choose (k + 1) : ℕ) : ℝ≥0∞)
          else 0) * (((remN - 1 - g₀).choose k : ℕ) : ℝ≥0∞)⁻¹ =
            ((remN.choose (k + 1) : ℕ) : ℝ≥0∞)⁻¹
        simp only [hg₀_le, ↓reduceIte, Nat.add_sub_cancel]
        have hpos_c : (((remN - 1 - g₀).choose k : ℕ) : ℝ≥0∞) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le').ne'
        have htop_c : (((remN - 1 - g₀).choose k : ℕ) : ℝ≥0∞) ≠ ⊤ :=
          ENNReal.natCast_ne_top _
        rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel hpos_c htop_c, one_mul]
      · intro g hg
        have hne : offset + g ≠ a := by omega
        have hmap0 :
            ((seqSampleFrom (offset + g + 1) (remN - 1 - g) k).map ((offset + g) :: ·))
              (a :: tail) = 0 := by
          rw [PMF.map_apply]
          refine tsum_eq_zero_iff.mpr fun t ↦ ?_
          simp [hne.symm]
        rw [hmap0, mul_zero]

/-- Support soundness of `seqSampleFrom`: every list failing `IsValidSortedSample` receives mass
`0`. -/
theorem seqSampleFrom_apply_of_not_valid (k : ℕ) :
    ∀ (offset remN : ℕ), k ≤ remN → ∀ (l : List ℕ),
      ¬ IsValidSortedSample offset remN k l →
        seqSampleFrom offset remN k l = 0 := by
  induction k with
  | zero =>
    intro offset remN _ l hnot
    cases l with
    | nil =>
      exfalso
      exact hnot ⟨rfl, List.Pairwise.nil, fun _ h ↦ by simp at h⟩
    | cons a tail =>
      simp [seqSampleFrom, PMF.pure_apply]
  | succ k ih =>
    intro offset remN hkN l hnot
    rw [seqSampleFrom, seqPop]
    have hcond : 1 ≤ k + 1 ∧ k + 1 ≤ remN := ⟨Nat.succ_pos k, hkN⟩
    rw [dite_eq_left hcond, PMF.bind_map, PMF.bind_apply]
    dsimp only [Function.comp_def]
    cases l with
    | nil =>
      refine tsum_eq_zero_iff.mpr fun g ↦ ?_
      have hmap0 :
          ((seqSampleFrom (offset + g + 1) (remN - 1 - g) k).map ((offset + g) :: ·)) [] = 0 := by
        rw [PMF.map_apply]
        exact tsum_eq_zero_iff.mpr fun _ ↦ by simp
      rw [hmap0, mul_zero]
    | cons a tail =>
      refine tsum_eq_zero_iff.mpr fun g ↦ ?_
      by_cases hga : offset + g = a ∧ g ≤ remN - (k + 1)
      · rcases hga with ⟨heqa, hgle⟩
        have hk_le' : k ≤ remN - 1 - g := by omega
        have hmap :
            ((seqSampleFrom (offset + g + 1) (remN - 1 - g) k).map ((offset + g) :: ·))
              (a :: tail) =
            seqSampleFrom (a + 1) (remN - 1 - g) k tail := by
          rw [heqa, PMF.map_apply, tsum_eq_single tail]
          · simp
          · intro t ht
            simp [ht.symm]
        have hnt : ¬ IsValidSortedSample (a + 1) (remN - 1 - g) k tail := by
          intro htv
          apply hnot
          rcases htv with ⟨htl, htp, htb⟩
          refine ⟨by simp [htl], ?_, ?_⟩
          · rw [List.pairwise_cons]
            exact ⟨fun x hx ↦ by have := (htb x hx).1; omega, htp⟩
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · omega
            · have := htb x hx
              omega
        rw [hmap, ih (a + 1) (remN - 1 - g) hk_le' tail hnt, mul_zero]
      · by_cases hgle : g ≤ remN - (k + 1)
        · have hne : offset + g ≠ a := fun h ↦ hga ⟨h, hgle⟩
          have hmap0 :
              ((seqSampleFrom (offset + g + 1) (remN - 1 - g) k).map ((offset + g) :: ·))
                (a :: tail) = 0 := by
            rw [PMF.map_apply]
            exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [hne.symm]
          rw [hmap0, mul_zero]
        · have hgap0 : seqGapPMF remN (k + 1) hcond.1 hcond.2 g = 0 := by
            change (if g ≤ remN - (k + 1) then _ else 0) = 0
            simp [hgle]
          rw [hgap0, zero_mul]

/-- Convert a list of positions into its length-`N` indicator bit-vector. -/
@[expose]
def listToBitVec (N : ℕ) (l : List ℕ) : Fin N → Bool :=
  fun i ↦ decide (i.val ∈ l)

/-- Characterization of `true` positions in `listToBitVec N l`. -/
theorem listToBitVec_eq_true_iff (N : ℕ) (l : List ℕ) (i : Fin N) :
    listToBitVec N l i = true ↔ i.val ∈ l := by
  simp [listToBitVec]

/-- Convert a length-`N` bit-vector into the strictly ascending list of its `1`-bit positions. -/
@[expose]
def bitVecToSortedList {N : ℕ} (x : Fin N → Bool) : List ℕ :=
  ((List.finRange N).filter fun i ↦ x i = true).map Fin.val

/-- Two strictly ascending lists with identical membership sets are equal. -/
theorem list_eq_of_pairwise_lt_of_mem_iff :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by
      have := (h b).mpr (by simp)
      simp at this
  | a :: _, [], _, _, h => by
      have := (h a).mp (by simp)
      simp at this
  | a :: t₁, b :: t₂, hp₁, hp₂, h => by
      rw [List.pairwise_cons] at hp₁ hp₂
      have hab : a = b := by
        have ha : a ∈ b :: t₂ := (h a).mp (by simp)
        have hb : b ∈ a :: t₁ := (h b).mpr (by simp)
        simp only [List.mem_cons] at ha hb
        rcases ha with rfl | ha
        · rfl
        · rcases hb with rfl | hb
          · rfl
          · have h1 := hp₂.1 a ha
            have h2 := hp₁.1 b hb
            omega
      subst hab
      congr 1
      refine list_eq_of_pairwise_lt_of_mem_iff hp₁.2 hp₂.2 fun x ↦ ?_
      have hx := h x
      simp only [List.mem_cons] at hx
      constructor
      · intro h1
        have hne : x ≠ a := ne_of_gt (hp₁.1 x h1)
        rcases hx.mp (Or.inr h1) with rfl | h2
        · exact False.elim (hne rfl)
        · exact h2
      · intro h2
        have hne : x ≠ a := ne_of_gt (hp₂.1 x h2)
        rcases hx.mpr (Or.inr h2) with rfl | h1
        · exact False.elim (hne rfl)
        · exact h1

/-- Membership characterization for `bitVecToSortedList`. -/
theorem mem_bitVecToSortedList_iff {N : ℕ} (x : Fin N → Bool) (r : ℕ) :
    r ∈ bitVecToSortedList x ↔ ∃ h : r < N, x ⟨r, h⟩ = true := by
  simp only [bitVecToSortedList, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, hi⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨r, h⟩, hx, rfl⟩

/-- `bitVecToSortedList x` is a valid strictly ascending sample of length `bitNorm x` inside
`{0, ..., N - 1}`. -/
theorem isValidSortedSample_bitVecToSortedList {N : ℕ} (x : Fin N → Bool) :
    IsValidSortedSample 0 N (bitNorm x) (bitVecToSortedList x) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold bitVecToSortedList
    rw [List.length_map]
    have hnodup : ((List.finRange N).filter fun i ↦ x i = true).Nodup :=
      (List.nodup_finRange N).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    exact (bitNorm_eq_card_of_iff (fun i ↦ by simp)).symm
  · unfold bitVecToSortedList
    have hp : (List.finRange N).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j _ _ hij
      simp [Fin.lt_def, hij]
    exact (hp.filter _).map Fin.val (fun _ _ h ↦ Fin.lt_def.mp h)
  · intro r hr
    rcases (mem_bitVecToSortedList_iff x r).mp hr with ⟨h, _⟩
    exact ⟨Nat.zero_le r, by omega⟩

/-- Left inverse: converting a bit-vector to its sorted list and back recovers the bit-vector. -/
theorem listToBitVec_bitVecToSortedList {N : ℕ} (x : Fin N → Bool) :
    listToBitVec N (bitVecToSortedList x) = x := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [listToBitVec, decide_eq_true_eq, mem_bitVecToSortedList_iff]
  constructor
  · rintro ⟨_, hx⟩; exact hx
  · intro hx; exact ⟨i.isLt, hx⟩

/-- Right inverse: converting a valid sorted list to its bit-vector and back recovers the list. -/
theorem bitVecToSortedList_listToBitVec {N k : ℕ} {l : List ℕ}
    (hl : IsValidSortedSample 0 N k l) :
    bitVecToSortedList (listToBitVec N l) = l := by
  have hv := isValidSortedSample_bitVecToSortedList (listToBitVec N l)
  refine list_eq_of_pairwise_lt_of_mem_iff hv.2.1 hl.2.1 fun r ↦ ?_
  rw [mem_bitVecToSortedList_iff]
  simp only [listToBitVec, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hr⟩; exact hr
  · intro hr; exact ⟨by have := (hl.2.2 r hr).2; omega, hr⟩

/-- Pushing `seqSampleList N k` through `listToBitVec N` reproduces `shuffleVec N k`. -/
theorem seqSampleList_map_listToBitVec {N k : ℕ} (hk : k ≤ N) :
    (seqSampleList N k).map (listToBitVec N) = shuffleVec N k := by
  rw [shuffleVec_eq_uniform hk]
  ext x
  rw [PMF.map_apply, uniformOfFinset_apply, card_bitVecWithNormFinset]
  by_cases hx : x ∈ bitVecWithNormFinset N k
  · simp only [hx, ↓reduceIte]
    have hnorm : bitNorm x = k := (Finset.mem_filter.mp hx).2
    set l₀ := bitVecToSortedList x
    have hl₀_valid : IsValidSortedSample 0 N k l₀ := by
      rw [← hnorm]; exact isValidSortedSample_bitVecToSortedList x
    rw [tsum_eq_single l₀]
    · rw [listToBitVec_bitVecToSortedList, ite_eq_left rfl, seqSampleList,
        seqSampleFrom_apply_of_valid k 0 N hk l₀ hl₀_valid]
    · intro l hl
      by_cases hlv : IsValidSortedSample 0 N k l
      · split_ifs with hxeq
        · exfalso
          apply hl
          have := bitVecToSortedList_listToBitVec hlv
          rw [← hxeq] at this
          exact this.symm
        · rfl
      · rw [seqSampleList, seqSampleFrom_apply_of_not_valid k 0 N hk l hlv]
        simp
  · simp only [hx, ↓reduceIte]
    have hnorm : bitNorm x ≠ k := fun h ↦ hx (mem_bitVecWithNormFinset_iff.mpr h)
    refine tsum_eq_zero_iff.mpr fun l ↦ ?_
    by_cases hlv : IsValidSortedSample 0 N k l
    · split_ifs with hxeq
      · exfalso
        apply hnorm
        have hlen : (bitVecToSortedList x).length = bitNorm x :=
          (isValidSortedSample_bitVecToSortedList x).1
        have heq : bitVecToSortedList x = l := by
          rw [hxeq]
          exact bitVecToSortedList_listToBitVec hlv
        rw [← hlen, heq, hlv.1]
      · rfl
    · rw [seqSampleList, seqSampleFrom_apply_of_not_valid k 0 N hk l hlv]
      simp

/-! ## Edge-Stream Representation of a WDFA -/

/-- A streamed labeled transition `((u, j), v)` emitted by Algorithm 5 (`main.tex:744`). -/
abbrev Edge (n σ : ℕ) := (Fin n × Fin σ) × Fin n

/-- Column-major edge stream of a `WDFA` (matching the output order of Algorithm 5). -/
@[expose]
def toEdgeList {n m σ : ℕ} (D : WDFA n m σ) : List (Edge n σ) :=
  (List.finRange σ).flatMap fun j ↦
    (List.finRange n).filterMap fun u ↦
      (D.δ u j).map fun v ↦ ((u, j), v)

/-- Mapping a function `f` over `toEdgeList D` fuses with the column-major traversal. -/
theorem map_toEdgeList {n m σ : ℕ} {β : Type*} (D : WDFA n m σ) (f : Edge n σ → β) :
    (toEdgeList D).map f =
      (List.finRange σ).flatMap fun j ↦
        (List.finRange n).filterMap fun u ↦
          (D.δ u j).map fun v ↦ f ((u, j), v) := by
  simp only [toEdgeList, List.map_flatMap]
  refine List.flatMap_congr fun j _ ↦ ?_
  rw [List.map_filterMap]
  refine List.filterMap_congr fun u _ ↦ ?_
  cases D.δ u j <;> rfl

/-- Membership characterization for the column-major edge stream `toEdgeList D`. -/
theorem mem_toEdgeList_iff {n m σ : ℕ} (D : WDFA n m σ) (u v : Fin n) (j : Fin σ) :
    ((u, j), v) ∈ toEdgeList D ↔ D.δ u j = some v := by
  simp only [toEdgeList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨j', u', v', hδ, ⟨rfl, rfl⟩, rfl⟩
    exact hδ
  · intro hδ
    exact ⟨j, u, v, hδ, ⟨rfl, rfl⟩, rfl⟩

/-- The streamed edge list uniquely determines the WDFA. -/
theorem toEdgeList_injective (n m σ : ℕ) :
    Function.Injective (toEdgeList (n := n) (m := m) (σ := σ)) := by
  intro D₁ D₂ heq
  apply WDFA.ext
  funext u j
  cases h : D₁.δ u j with
  | none =>
    cases h2 : D₂.δ u j with
    | none => rfl
    | some v =>
      have hmem : ((u, j), v) ∈ toEdgeList D₁ := by
        rw [heq]; exact (mem_toEdgeList_iff D₂ u v j).mpr h2
      have h1 := (mem_toEdgeList_iff D₁ u v j).mp hmem
      rw [h] at h1
      simp at h1
  | some v =>
    have hmem : ((u, j), v) ∈ toEdgeList D₂ := by
      rw [← heq]; exact (mem_toEdgeList_iff D₁ u v j).mpr h
    exact ((mem_toEdgeList_iff D₂ u v j).mp hmem).symm

end Papers.arxiv_2307_07267
