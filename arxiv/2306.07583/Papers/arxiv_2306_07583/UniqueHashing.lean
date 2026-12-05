module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Fleischhacker, Kasper Green Larsen,
   Maciej Obremski, Mark Simkin, "Invertible Bloom Lookup Tables with Less Memory and
   Randomness", arXiv:2306.07583, https://arxiv.org/abs/2306.07583, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2024.54. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.KWiseIndependent
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2306_07583.PathGraphCount

/-!
# Hashing Uniquely with Limited Independence (Section 3, Theorem 2)

This module proves Theorem 2 (`thm:limitind`, `main.tex:164-170, 231-298`) of Fleischhacker,
Larsen, Obremski, and Simkin, *"Invertible Bloom Lookup Tables with Less Memory and Randomness"*
(`arXiv:2306.07583`).

## Main definitions

* `Papers.arxiv_2306_07583.collidingCount`: the number of indices `i : Fin n` such that there
  exists `j ≠ i` with `h (x i) = h (x j)`.

## Main results

* `Papers.arxiv_2306_07583.dens_colliding_gt_half_le_of_pairwise`: Markov bound `≤ 2 / C` for
  any `2`-wise independent family when `|Y| ≥ C * m` and `n ≤ m`.
* `Papers.arxiv_2306_07583.uniqueHashing_tail_bound`: general tail bound
  `dens {s | m < 2 * collidingCount x (H s)} ≤ 4 * (4 * e / C) ^ min k (m / C)` for any
  `2k`-wise independent family `H`, any `n ≤ m` (`0 < m`), and `C ≥ 4 * e` with `C * m ≤ |Y|`.
* `Papers.arxiv_2306_07583.uniqueHashing_of_kWiseIndependent` (**Theorem 2**, `thm:limitind`):
  with probability at least `1 - 4 * (4 * e / C) ^ min k (n / C)`, at most `n / 2` of the `n`
  distinct keys collide with another key.
-/

public section

namespace Papers.arxiv_2306_07583

open Finset SimpleGraph Cslib.Probability
open scoped BigOperators

/-- The number of indices `i : Fin n` colliding with some distinct index `j ≠ i` under `h ∘ x`. -/
def collidingCount {n : ℕ} {U Y : Type*} [DecidableEq Y] (x : Fin n → U) (h : U → Y) : ℕ :=
  (Finset.univ.filter fun i : Fin n => ∃ j : Fin n, j ≠ i ∧ h (x i) = h (x j)).card

/-- Formula for `collidingCount`. -/
theorem collidingCount_eq {n : ℕ} {U Y : Type*} [DecidableEq Y] (x : Fin n → U) (h : U → Y) :
    collidingCount x h =
      (Finset.univ.filter fun i : Fin n => ∃ j : Fin n, j ≠ i ∧ h (x i) = h (x j)).card := by
  rw [collidingCount]

/-- Indicator `Y_{i, j}` for a canonical pair `i < j`: equals `1` if `h (x i) = h (x j)` and no
intermediate index `a` (`i < a < j`) hashes to the same value, else `0` (`main.tex:240`). -/
private def consecInd {n : ℕ} {U Y : Type*} [DecidableEq Y] (x : Fin n → U) (h : U → Y)
    (p : StrictPair n) : ℝ :=
  if h (x p.1.1) = h (x p.1.2) ∧
      ∀ a : Fin n, p.1.1 < a → a < p.1.2 → h (x a) ≠ h (x p.1.1) then 1 else 0

/-- Indicator `X_{i, j}` for a canonical pair `i < j`: equals `1` if `h (x i) = h (x j)` and `0`
otherwise (`main.tex:257`). -/
private def collInd {n : ℕ} {U Y : Type*} [DecidableEq Y] (x : Fin n → U) (h : U → Y)
    (p : StrictPair n) : ℝ :=
  if h (x p.1.1) = h (x p.1.2) then 1 else 0

private lemma consecInd_nonneg {n : ℕ} {U Y : Type*} [DecidableEq Y] (x : Fin n → U) (h : U → Y)
    (p : StrictPair n) : 0 ≤ consecInd x h p := by
  unfold consecInd; split_ifs <;> norm_num

private lemma consecInd_le_collInd {n : ℕ} {U Y : Type*} [DecidableEq Y] (x : Fin n → U)
    (h : U → Y) (p : StrictPair n) : consecInd x h p ≤ collInd x h p := by
  unfold consecInd collInd
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.1 h2
  · exact zero_le_one
  · exact le_rfl

/-- Every colliding bucket of size `ℓ ≥ 2` contributes `ℓ - 1 ≥ ℓ / 2` consecutive pairs, so
`collidingCount x h ≤ 2 * ∑ p : StrictPair n, consecInd x h p` (`main.tex:240-242`). -/
private lemma collidingCount_le_two_mul_sum_consecInd {n : ℕ} {U Y : Type*} [DecidableEq Y]
    (x : Fin n → U) (h : U → Y) :
    (collidingCount x h : ℝ) ≤ 2 * ∑ p : StrictPair n, consecInd x h p := by
  classical
  let C : Finset (Fin n) := Finset.univ.filter fun i => ∃ j : Fin n, j ≠ i ∧ h (x i) = h (x j)
  let nonMax : Finset (Fin n) := C.filter fun i => ∃ j : Fin n, i < j ∧ h (x j) = h (x i)
  let isMax : Finset (Fin n) := C.filter fun i => ∀ j : Fin n, i < j → h (x j) ≠ h (x i)
  -- Step 1: `isMax.card ≤ nonMax.card`, because every maximum element of a colliding bucket has
  -- a strictly smaller colliding element in the same bucket (and distinct maxima have distinct
  -- hash values, hence disjoint buckets).
  have hisMax_le : isMax.card ≤ nonMax.card := by
    have hbucket_ne (i : Fin n) (hi : i ∈ isMax) :
        (Finset.univ.filter fun j : Fin n => j < i ∧ h (x j) = h (x i)).Nonempty := by
      simp only [isMax, C, mem_filter, mem_univ, true_and] at hi
      obtain ⟨⟨j, hji, hjeq⟩, hmax⟩ := hi
      have hlt : j < i := by
        rcases lt_or_gt_of_ne hji with h | h
        · exact h
        · exact absurd hjeq.symm (hmax j h)
      exact ⟨j, by simp [hlt, hjeq.symm]⟩
    -- Map each `i ∈ isMax` to the minimum index in its bucket (which is `< i` and in `nonMax`).
    let bucketMin (i : Fin n) (hi : i ∈ isMax) : Fin n :=
      (Finset.univ.filter fun j : Fin n => j < i ∧ h (x j) = h (x i)).min' (hbucket_ne i hi)
    refine Finset.card_le_card_of_injOn (fun i => if hi : i ∈ isMax then bucketMin i hi else i)
      ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe] at hi ⊢
      simp only [dite_eq_left hi]
      have hmin_mem := Finset.min'_mem
        (Finset.univ.filter fun j : Fin n => j < i ∧ h (x j) = h (x i)) (hbucket_ne i hi)
      simp only [mem_filter, mem_univ, true_and] at hmin_mem
      simp only [nonMax, C, mem_filter, mem_univ, true_and]
      exact ⟨⟨i, hmin_mem.1.ne', hmin_mem.2⟩, i, hmin_mem.1, hmin_mem.2.symm⟩
    · intro i₁ hi₁ i₂ hi₂ hEq
      simp only [Finset.mem_coe] at hi₁ hi₂
      simp only [dite_eq_left hi₁, dite_eq_left hi₂] at hEq
      have hm1 := Finset.min'_mem
        (Finset.univ.filter fun j : Fin n => j < i₁ ∧ h (x j) = h (x i₁)) (hbucket_ne i₁ hi₁)
      have hm2 := Finset.min'_mem
        (Finset.univ.filter fun j : Fin n => j < i₂ ∧ h (x j) = h (x i₂)) (hbucket_ne i₂ hi₂)
      simp only [mem_filter, mem_univ, true_and] at hm1 hm2
      have hheq : h (x i₁) = h (x i₂) := by
        dsimp only [bucketMin] at hEq
        rw [← hm1.2, hEq, hm2.2]
      simp only [isMax, mem_filter] at hi₁ hi₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hi₁.2 i₂ hlt hheq.symm
      · exact hi₂.2 i₁ hlt hheq
  -- Step 2: `C.card = nonMax.card + isMax.card ≤ 2 * nonMax.card`.
  have hC_le : C.card ≤ 2 * nonMax.card := by
    have hsplit : C = nonMax ∪ isMax := by
      ext i
      simp only [nonMax, isMax, mem_union, mem_filter]
      by_cases hex : ∃ j : Fin n, i < j ∧ h (x j) = h (x i)
      · exact ⟨fun hC => Or.inl ⟨hC, hex⟩, fun h => h.elim And.left And.left⟩
      · push Not at hex
        exact ⟨fun hC => Or.inr ⟨hC, hex⟩, fun h => h.elim And.left And.left⟩
    have hcard_le := (congrArg Finset.card hsplit).le.trans (Finset.card_union_le nonMax isMax)
    omega
  -- Step 3: Inject `nonMax` into `{p : StrictPair n | consecInd x h p = 1}` via `i ↦ (i, next i)`.
  have hnonMax_le :
      nonMax.card ≤ (Finset.univ.filter fun p : StrictPair n => consecInd x h p = 1).card := by
    let nextOf (i : Fin n) (hi : i ∈ nonMax) : StrictPair n :=
      let s := Finset.univ.filter fun j : Fin n => i < j ∧ h (x j) = h (x i)
      have hs : s.Nonempty := by
        obtain ⟨j, hij, hjh⟩ := (Finset.mem_filter.mp hi).2
        exact ⟨j, by simp [s, hij, hjh]⟩
      let j := s.min' hs
      have hj : j ∈ s := Finset.min'_mem s hs
      ⟨(i, j), (Finset.mem_filter.mp hj).2.1⟩
    by_cases hne : nonMax.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      refine Finset.card_le_card_of_injOn
        (fun i => if hi : i ∈ nonMax then nextOf i hi else nextOf i₀ hi₀) ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe] at hi ⊢
        simp only [dite_eq_left hi, mem_filter, mem_univ, true_and]
        unfold consecInd
        have hcond : h (x (nextOf i hi).1.1) = h (x (nextOf i hi).1.2) ∧
            ∀ a : Fin n, (nextOf i hi).1.1 < a → a < (nextOf i hi).1.2 →
              h (x a) ≠ h (x (nextOf i hi).1.1) := by
          dsimp only [nextOf]
          set s := Finset.univ.filter fun j : Fin n => i < j ∧ h (x j) = h (x i)
          have hjmem := Finset.min'_mem s (by
            obtain ⟨j, hij, hjh⟩ := (Finset.mem_filter.mp hi).2
            exact ⟨j, by simp [s, hij, hjh]⟩)
          simp only [s, mem_filter, mem_univ, true_and] at hjmem
          refine ⟨hjmem.2.symm, fun a hia haj heq => ?_⟩
          have hamem : a ∈ s := by simp [s, hia, heq]
          have hle := Finset.min'_le s a hamem
          exact not_le_of_gt haj hle
        exact ite_eq_left hcond
      · intro i₁ hi₁ i₂ hi₂ hEq
        simp only [Finset.mem_coe] at hi₁ hi₂
        simp only [dite_eq_left hi₁, dite_eq_left hi₂] at hEq
        exact congrArg (fun p : StrictPair n => p.1.1) hEq
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  -- Step 4: Rewrite `∑ p, consecInd x h p` as the cardinality of the `= 1` filter.
  have hsum_eq : (∑ p : StrictPair n, consecInd x h p) =
      ((Finset.univ.filter fun p : StrictPair n => consecInd x h p = 1).card : ℝ) := by
    have hite : ∀ p : StrictPair n,
        consecInd x h p = if consecInd x h p = 1 then (1 : ℝ) else 0 := by
      intro p
      by_cases hc : h (x p.1.1) = h (x p.1.2) ∧
          ∀ a : Fin n, p.1.1 < a → a < p.1.2 → h (x a) ≠ h (x p.1.1)
      · simp [consecInd, hc]
      · simp [consecInd, hc]
    rw [Finset.sum_congr rfl (fun p _ => hite p), Finset.sum_boole]
  rw [hsum_eq]
  change (C.card : ℝ) ≤ _
  exact_mod_cast hC_le.trans (Nat.mul_le_mul_left 2 hnonMax_le)

/-- **Monomial pruning (`main.tex:251-256`)**: if `∏ t, consecInd x h (L t) ≠ 0`, then the induced
undirected graph `strictPairGraph L` is a path forest (acyclic with maximum degree `≤ 2`). -/
private lemma isPathForest_of_prod_consecInd_ne_zero {n r : ℕ} {U Y : Type*} [DecidableEq Y]
    (x : Fin n → U) (h : U → Y) (L : Fin r → StrictPair n)
    (hne : ∏ t : Fin r, consecInd x h (L t) ≠ 0) :
    IsPathForest (strictPairGraph L) := by
  classical
  have hall : ∀ t : Fin r, h (x (L t).1.1) = h (x (L t).1.2) ∧
      ∀ a : Fin n, (L t).1.1 < a → a < (L t).1.2 → h (x a) ≠ h (x (L t).1.1) := by
    intro t
    have ht : consecInd x h (L t) ≠ 0 := fun h0 =>
      hne (Finset.prod_eq_zero (Finset.mem_univ t) h0)
    unfold consecInd at ht
    by_contra hnot
    simp only [hnot, ↓reduceIte] at ht
    exact ht rfl
  -- Key property of any edge `u < v` in `strictPairGraph L`: `h (x u) = h (x v)` and no
  -- intermediate vertex shares this hash value.
  have hedge_prop : ∀ u v : Fin n, (strictPairGraph L).Adj u v → u < v →
      h (x u) = h (x v) ∧ ∀ a : Fin n, u < a → a < v → h (x a) ≠ h (x u) := by
    intro u v hadj huv
    obtain ⟨t, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := (strictPairGraph_adj L u v).mp hadj
    · exact hall t
    · exact absurd huv (lt_asymm (L t).2)
  -- At most one neighbor strictly below `v`.
  have huniq_lt : ∀ v w₁ w₂ : Fin n,
      (strictPairGraph L).Adj v w₁ → (strictPairGraph L).Adj v w₂ → w₁ < v → w₂ < v → w₁ = w₂ := by
    intro v w₁ w₂ h1 h2 hw1 hw2
    have hp1 := hedge_prop w₁ v h1.symm hw1
    have hp2 := hedge_prop w₂ v h2.symm hw2
    by_contra hne_w
    rcases lt_or_gt_of_ne hne_w with hlt | hlt
    · exact hp1.2 w₂ hlt hw2 (hp2.1.trans hp1.1.symm)
    · exact hp2.2 w₁ hlt hw1 (hp1.1.trans hp2.1.symm)
  -- At most one neighbor strictly above `v`.
  have huniq_gt : ∀ v w₁ w₂ : Fin n,
      (strictPairGraph L).Adj v w₁ → (strictPairGraph L).Adj v w₂ → v < w₁ → v < w₂ → w₁ = w₂ := by
    intro v w₁ w₂ h1 h2 hw1 hw2
    have hp1 := hedge_prop v w₁ h1 hw1
    have hp2 := hedge_prop v w₂ h2 hw2
    by_contra hne_w
    rcases lt_or_gt_of_ne hne_w with hlt | hlt
    · exact hp2.2 w₁ hw1 hlt hp1.1.symm
    · exact hp1.2 w₂ hw2 hlt hp2.1.symm
  rw [isPathForest_iff]
  refine ⟨?_, ?_⟩
  · -- Acyclicity: the maximum vertex on any cycle has two distinct neighbors strictly below it!
    intro v c hc
    let suppFin : Finset (Fin n) := c.support.toFinset
    have hsupp_ne : suppFin.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    let M : Fin n := suppFin.max' hsupp_ne
    have hM_mem : M ∈ c.support := List.mem_toFinset.mp (Finset.max'_mem suppFin hsupp_ne)
    let c' := c.rotate M hM_mem
    have hc' : c'.IsCycle := (Walk.isCycle_rotate hM_mem).mpr hc
    have hnil' : ¬ c'.Nil := hc'.not_nil
    have hsnd_adj : (strictPairGraph L).Adj M c'.snd := c'.adj_snd hnil'
    have hpen_adj : (strictPairGraph L).Adj M c'.penultimate := (c'.adj_penultimate hnil').symm
    have hsnd_ne_pen : c'.snd ≠ c'.penultimate := hc'.snd_ne_penultimate
    have hsupp_eq : ∀ w : Fin n, w ∈ c'.support → w ∈ c.support := fun w hw =>
      (Walk.mem_support_rotate_iff c M hM_mem).mp hw
    have hsnd_mem : c'.snd ∈ c.support := by
      apply hsupp_eq
      cases hce : c' with
      | nil => rw [hce] at hnil'; exact absurd Walk.Nil.nil hnil'
      | cons _ _ => simp [Walk.snd]
    have hpen_mem : c'.penultimate ∈ c.support := by
      apply hsupp_eq
      have hrev : ¬ c'.reverse.Nil := by simpa using hnil'
      cases hcr : c'.reverse with
      | nil => rw [hcr] at hrev; exact absurd Walk.Nil.nil hrev
      | cons _ _ =>
        have : c'.reverse.snd ∈ c'.reverse.support := by rw [hcr]; simp [Walk.snd]
        simp
    have hsnd_lt : c'.snd < M :=
      lt_of_le_of_ne (Finset.le_max' suppFin _ (List.mem_toFinset.mpr hsnd_mem)) hsnd_adj.ne'
    have hpen_lt : c'.penultimate < M :=
      lt_of_le_of_ne (Finset.le_max' suppFin _ (List.mem_toFinset.mpr hpen_mem)) hpen_adj.ne'
    exact hsnd_ne_pen (huniq_lt M c'.snd c'.penultimate hsnd_adj hpen_adj hsnd_lt hpen_lt)
  · -- Degree ≤ 2: partition neighbors of `v` into `{w < v}` (size ≤ 1) and `{w > v}` (size ≤ 1).
    intro v
    rw [vertDeg_eq_degree, SimpleGraph.degree]
    let S := (strictPairGraph L).neighborFinset v
    let S_lt := S.filter (· < v)
    let S_gt := S.filter (v < ·)
    have hcov : S ⊆ S_lt ∪ S_gt := by
      intro w hw
      have hadj : (strictPairGraph L).Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      rcases lt_or_gt_of_ne hadj.ne' with hlt | hgt
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hgt⟩)
    have hlt1 : S_lt.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      simp only [S_lt, S, mem_filter, SimpleGraph.mem_neighborFinset] at ha hb
      exact huniq_lt v a b ha.1 hb.1 ha.2 hb.2
    have hgt1 : S_gt.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      simp only [S_gt, S, mem_filter, SimpleGraph.mem_neighborFinset] at ha hb
      exact huniq_gt v a b ha.1 hb.1 ha.2 hb.2
    exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (by omega))

/-- **Limited-independence monomial evaluation (`main.tex:263-266`)**: for a `2k`-wise independent
hash family `H`, injective `x : Fin n → U`, `r ≤ k`, and `L ∈ strictPathListSet n r q c`,
`𝔼 s, ∏ t, collInd x (H s) (L t) = ((Fintype.card Y : ℝ) ^ (q - c))⁻¹`. -/
private lemma expect_prod_collInd_eq {ι U Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] {n k r q c : ℕ} {H : ι → U → Y} (hh : IsKWiseIndependentHash (2 * k) H)
    {x : Fin n → U} (hx : Function.Injective x) (hrk : r ≤ k)
    {L : Fin r → StrictPair n} (hL : L ∈ strictPathListSet n r q c) :
    (𝔼 s : ι, ∏ t : Fin r, collInd x (H s) (L t)) = ((Fintype.card Y : ℝ) ^ (q - c))⁻¹ := by
  classical
  set G := strictPairGraph L
  have hmem : IsPathForest G ∧ (nonIsolated G).card = q ∧ (nonSingletonComps G).card = c :=
    (mem_strictPathListSet_iff L).mp hL
  let T : Finset U := (nonIsolated G).image x
  have hT_card : T.card = q := by
    rw [Finset.card_image_of_injective _ hx, hmem.2.1]
  have hT_le : T.card ≤ 2 * k := by
    have hq_le : (nonIsolated G).card ≤ 2 * r := card_nonIsolated_strictPairGraph_le L
    omega
  -- Equivalence `e : nonIsolated G ≃ T` induced by `x`.
  have hmem_T (u : nonIsolated G) : x u.1 ∈ T := Finset.mem_image_of_mem x u.2
  let F : (T → Y) → ℝ := fun y =>
    if ∀ u v : nonIsolated G, G.Adj u.1 v.1 →
        y ⟨x u.1, hmem_T u⟩ = y ⟨x v.1, hmem_T v⟩ then 1 else 0
  have hprod_eq (s : ι) :
      ∏ t : Fin r, collInd x (H s) (L t) = F (T.restrict (H s)) := by
    have hprod_ite :
        (∏ t : Fin r, collInd x (H s) (L t)) =
          if ∀ t : Fin r, H s (x (L t).1.1) = H s (x (L t).1.2) then (1 : ℝ) else 0 := by
      by_cases hall : ∀ t : Fin r, H s (x (L t).1.1) = H s (x (L t).1.2)
      · rw [ite_eq_left hall]
        exact Finset.prod_eq_one fun t _ => by simp [collInd, hall t]
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨t, ht⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [collInd, ht])
    rw [hprod_ite]
    dsimp only [F]
    congr 1
    apply propext
    constructor
    · intro hall u v huv
      obtain ⟨t, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ := (strictPairGraph_adj L u.1 v.1).mp huv
      · dsimp only [Finset.restrict]
        rw [← h1, ← h2]
        exact hall t
      · dsimp only [Finset.restrict]
        rw [← h1, ← h2]
        exact (hall t).symm
    · intro hadj t
      have h12 : G.Adj (L t).1.1 (L t).1.2 :=
        (strictPairGraph_adj L _ _).mpr ⟨t, Or.inl ⟨rfl, rfl⟩⟩
      have hu : (L t).1.1 ∈ nonIsolated G := (mem_nonIsolated_iff G _).mpr ⟨_, h12⟩
      have hv : (L t).1.2 ∈ nonIsolated G := (mem_nonIsolated_iff G _).mpr ⟨_, h12.symm⟩
      exact hadj ⟨(L t).1.1, hu⟩ ⟨(L t).1.2, hv⟩ h12
  simp_rw [hprod_eq]
  rw [hh.expect_restrict hT_le F]
  -- Transfer expectation over `T → Y` to `nonIsolated G → Y`.
  let e : nonIsolated G ≃ T :=
    { toFun := fun u => ⟨x u.1, hmem_T u⟩
      invFun := fun u =>
        ⟨(Finset.mem_image.mp u.2).choose, (Finset.mem_image.mp u.2).choose_spec.1⟩
      left_inv := fun u => Subtype.ext (hx (Finset.mem_image.mp (hmem_T u)).choose_spec.2)
      right_inv := fun u => Subtype.ext (Finset.mem_image.mp u.2).choose_spec.2 }
  have hexp_eq :
      (𝔼 y : T → Y, F y) =
      (𝔼 f : nonIsolated G → Y,
        if ∀ u v : nonIsolated G, G.Adj u.1 v.1 → f u = f v then (1 : ℝ) else 0) := by
    refine (Fintype.expect_equiv (e.arrowCongr (Equiv.refl Y))
      (fun f : nonIsolated G → Y =>
        if ∀ u v : nonIsolated G, G.Adj u.1 v.1 → f u = f v then (1 : ℝ) else 0) F
      (fun f => ?_)).symm
    dsimp only [F]
    congr 1
    apply propext
    refine forall₂_congr fun u v => imp_congr_right fun _ => ?_
    simp only [Equiv.arrowCongr_apply]
    change f u = f v ↔ f (e.symm (e u)) = f (e.symm (e v))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [hexp_eq, Fintype.expect_boole, Finset.nnratCast_dens, Fintype.card_fun, Fintype.card_coe,
    card_edgeConst_eq G, hmem.2.1, hmem.2.2, Nat.cast_pow, Nat.cast_pow]
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc_le_q : c ≤ q := by
    have := two_mul_nonSingletonComps_le_nonIsolated G
    omega
  rw [div_eq_iff (pow_pos hYpos q).ne']
  have hsplit : q = (q - c) + c := (Nat.sub_add_cancel hc_le_q).symm
  conv_rhs => rw [hsplit, pow_add]
  field_simp [hYpos.ne']
  congr 1
  omega

/-- **Algebraic summation core for Theorem 2**: for `r ≥ 1`, `C ≥ 4 * e`, `0 < m`, `x = m / C`,
assuming either `r ≤ x` or (`2 ≤ r` and `r - 1 ≤ x ∧ x ≤ r`), the summed path-forest moment
ratio is at most `4 * (4 * e / C) ^ min r x`. -/
private lemma sum_pathForest_ratio_le {r : ℕ} (hr : 1 ≤ r) {m C : ℝ} (hm : 0 < m)
    (hC : 4 * Real.exp 1 ≤ C)
    (hx_cond : (r : ℝ) ≤ m / C ∨ (2 ≤ r ∧ (r : ℝ) - 1 ≤ m / C ∧ m / C ≤ (r : ℝ))) :
    let x := min (r : ℝ) (m / C)
    (∑ q ∈ Finset.Icc 2 (2 * r), ∑ c ∈ Finset.Icc 1 (q / 2),
      if q - c ≤ r then
        ((m ^ q * ((q - c - 1).choose (c - 1) : ℝ) / ((c.factorial : ℝ) * 2 ^ c) *
          ((q - c : ℕ) : ℝ) ^ r) * ((C * m) ^ (q - c))⁻¹) / (m / 4) ^ r
      else 0) ≤ 4 * (4 * Real.exp 1 / C) ^ x := by
  intro x
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hC_pos : (0 : ℝ) < C := by linarith
  have hx_pos : 0 < x := by
    rcases hx_cond with hle | ⟨hr2, hlo, _⟩
    · simp only [x, min_eq_left hle]; exact_mod_cast hr
    · have hr2' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      have h1 : (1 : ℝ) ≤ m / C := by linarith
      exact lt_min (by positivity) (by linarith)
  have hx_le_r : x ≤ (r : ℝ) := min_le_left _ _
  have hrx_le_one : (r : ℝ) - x ≤ 1 := by
    rcases hx_cond with hle | ⟨_, hlo, _⟩
    · simp only [x, min_eq_left hle, sub_self]; norm_num
    · have : x = m / C := min_eq_right (by linarith)
      linarith
  have h4C_exp : (4 / C) ^ ((r : ℝ) - x) * Real.exp (-x) ≤ Real.exp (-(r : ℝ)) := by
    have h4C_le : 4 / C ≤ Real.exp (-1) := by
      rw [Real.exp_neg, div_le_iff₀ hC_pos]
      have : (Real.exp 1)⁻¹ * C ≥ 4 := by
        rw [ge_iff_le, inv_mul_eq_div, le_div_iff₀ he_pos]
        linarith
      linarith
    calc (4 / C) ^ ((r : ℝ) - x) * Real.exp (-x)
        ≤ (Real.exp (-1)) ^ ((r : ℝ) - x) * Real.exp (-x) := by
          gcongr
      _ = Real.exp (-((r : ℝ) - x)) * Real.exp (-x) := by
          rw [← Real.exp_mul]; ring_nf
      _ = Real.exp (-(r : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  -- Reindex `(q, c)` by `e_cnt = q - c ∈ Icc 1 r` and `c ∈ Icc 1 e_cnt` (`q = e_cnt + c`).
  have hreindex :
      (∑ q ∈ Finset.Icc 2 (2 * r), ∑ c ∈ Finset.Icc 1 (q / 2),
        if q - c ≤ r then
          ((m ^ q * ((q - c - 1).choose (c - 1) : ℝ) / ((c.factorial : ℝ) * 2 ^ c) *
            ((q - c : ℕ) : ℝ) ^ r) * ((C * m) ^ (q - c))⁻¹) / (m / 4) ^ r
        else 0) =
      ∑ e ∈ Finset.Icc 1 r, ∑ c ∈ Finset.Icc 1 e,
        ((m ^ (e + c) * ((e - 1).choose (c - 1) : ℝ) / ((c.factorial : ℝ) * 2 ^ c) *
          (e : ℝ) ^ r) * ((C * m) ^ e)⁻¹) / (m / 4) ^ r := by
    -- Biject pairs `(q, c)` with `2 ≤ q ≤ 2r`, `1 ≤ c ≤ q/2`, `q - c ≤ r` to `(e, c)` with
    -- `1 ≤ c ≤ e ≤ r` via `(q, c) ↦ (q - c, c)`.
    have hlhs_sig :
        (∑ q ∈ Finset.Icc 2 (2 * r), ∑ c ∈ Finset.Icc 1 (q / 2),
          if q - c ≤ r then
            ((m ^ q * ((q - c - 1).choose (c - 1) : ℝ) / ((c.factorial : ℝ) * 2 ^ c) *
              ((q - c : ℕ) : ℝ) ^ r) * ((C * m) ^ (q - c))⁻¹) / (m / 4) ^ r
          else 0) =
        ∑ p ∈ (Finset.Icc 2 (2 * r)).sigma (fun q => Finset.Icc 1 (q / 2)),
          if p.1 - p.2 ≤ r then
            ((m ^ p.1 * ((p.1 - p.2 - 1).choose (p.2 - 1) : ℝ) /
              ((p.2.factorial : ℝ) * 2 ^ p.2) *
              ((p.1 - p.2 : ℕ) : ℝ) ^ r) * ((C * m) ^ (p.1 - p.2))⁻¹) / (m / 4) ^ r
          else 0 :=
      (Finset.sum_sigma (Finset.Icc 2 (2 * r)) (fun q => Finset.Icc 1 (q / 2))
        (fun p : (Σ _ : ℕ, ℕ) =>
          if p.1 - p.2 ≤ r then
            ((m ^ p.1 * ((p.1 - p.2 - 1).choose (p.2 - 1) : ℝ) /
              ((p.2.factorial : ℝ) * 2 ^ p.2) *
              ((p.1 - p.2 : ℕ) : ℝ) ^ r) * ((C * m) ^ (p.1 - p.2))⁻¹) / (m / 4) ^ r
          else 0)).symm
    have hrhs_sig :
        (∑ e ∈ Finset.Icc 1 r, ∑ c ∈ Finset.Icc 1 e,
          ((m ^ (e + c) * ((e - 1).choose (c - 1) : ℝ) / ((c.factorial : ℝ) * 2 ^ c) *
            (e : ℝ) ^ r) * ((C * m) ^ e)⁻¹) / (m / 4) ^ r) =
        ∑ p ∈ (Finset.Icc 1 r).sigma (fun e => Finset.Icc 1 e),
          ((m ^ (p.1 + p.2) * ((p.1 - 1).choose (p.2 - 1) : ℝ) /
            ((p.2.factorial : ℝ) * 2 ^ p.2) *
            (p.1 : ℝ) ^ r) * ((C * m) ^ p.1)⁻¹) / (m / 4) ^ r :=
      (Finset.sum_sigma (Finset.Icc 1 r) (fun e => Finset.Icc 1 e)
        (fun p : (Σ _ : ℕ, ℕ) =>
          ((m ^ (p.1 + p.2) * ((p.1 - 1).choose (p.2 - 1) : ℝ) /
            ((p.2.factorial : ℝ) * 2 ^ p.2) *
            (p.1 : ℝ) ^ r) * ((C * m) ^ p.1)⁻¹) / (m / 4) ^ r)).symm
    rw [hlhs_sig, hrhs_sig]
    have hfilt :
        (∑ p ∈ (Finset.Icc 2 (2 * r)).sigma (fun q => Finset.Icc 1 (q / 2)),
          if p.1 - p.2 ≤ r then
            ((m ^ p.1 * ((p.1 - p.2 - 1).choose (p.2 - 1) : ℝ) /
              ((p.2.factorial : ℝ) * 2 ^ p.2) *
              ((p.1 - p.2 : ℕ) : ℝ) ^ r) * ((C * m) ^ (p.1 - p.2))⁻¹) / (m / 4) ^ r
          else 0) =
        ∑ p ∈ ((Finset.Icc 2 (2 * r)).sigma (fun q => Finset.Icc 1 (q / 2))).filter
            (fun p => p.1 - p.2 ≤ r),
          ((m ^ p.1 * ((p.1 - p.2 - 1).choose (p.2 - 1) : ℝ) /
            ((p.2.factorial : ℝ) * 2 ^ p.2) *
            ((p.1 - p.2 : ℕ) : ℝ) ^ r) * ((C * m) ^ (p.1 - p.2))⁻¹) / (m / 4) ^ r := by
      rw [Finset.sum_filter]
    rw [hfilt]
    refine Finset.sum_nbij' (fun p => ⟨p.1 - p.2, p.2⟩) (fun p => ⟨p.1 + p.2, p.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro ⟨q, c⟩ hp
      simp only [mem_filter, mem_sigma, mem_Icc] at hp
      simp only [mem_sigma, mem_Icc]
      omega
    · intro ⟨e, c⟩ hp
      simp only [mem_sigma, mem_Icc] at hp
      simp only [mem_filter, mem_sigma, mem_Icc]
      omega
    · intro ⟨q, c⟩ hp
      simp only [mem_filter, mem_sigma, mem_Icc] at hp
      exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
    · intro ⟨e, c⟩ _
      exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
    · intro ⟨q, c⟩ hp
      simp only [mem_filter, mem_sigma, mem_Icc] at hp
      have hqc : q - c + c = q := by omega
      simp only [hqc]
  rw [hreindex]
  -- Bound the factor `(e / (m / C)) ^ (r - c)` uniformly by `K_factor`:
  -- `1` in the integer branch (`r ≤ m / C`), and `Real.exp 1` in the fractional branch.
  set K_fac : ℝ := if (r : ℝ) ≤ m / C then 1 else Real.exp 1
  have hK_bound : ∀ e ∈ Finset.Icc 1 r, ∀ c ∈ Finset.Icc 1 e,
      ((e : ℝ) / (m / C)) ^ (r - c) ≤ K_fac := by
    intro e he c hc
    simp only [mem_Icc] at he hc
    by_cases hle : (r : ℝ) ≤ m / C
    · simp only [K_fac, hle, ↓reduceIte]
      refine pow_le_one₀ (by positivity) ?_
      rw [div_le_one (by positivity)]
      exact (by exact_mod_cast he.2 : (e : ℝ) ≤ (r : ℝ)).trans hle
    · simp only [K_fac, hle, ↓reduceIte]
      rcases hx_cond with hle' | ⟨hr2, hlo, _⟩
      · exact absurd hle' hle
      · have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
          have hr2' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
          linarith
        have hbase_le : (e : ℝ) / (m / C) ≤ 1 + 1 / ((r : ℝ) - 1) := by
          have h1 : (e : ℝ) / (m / C) ≤ (r : ℝ) / ((r : ℝ) - 1) :=
            div_le_div₀ (by positivity) (by exact_mod_cast he.2) hr1_pos hlo
          have h2 : (r : ℝ) / ((r : ℝ) - 1) = 1 + 1 / ((r : ℝ) - 1) := by
            field_simp [hr1_pos.ne']; ring
          linarith
        have hbase_ge1 : (1 : ℝ) ≤ 1 + 1 / ((r : ℝ) - 1) := by
          linarith [div_nonneg zero_le_one hr1_pos.le]
        have hstep : ((e : ℝ) / (m / C)) ^ (r - c) ≤
            (1 + 1 / ((r : ℝ) - 1)) ^ (r - 1) := by
          calc ((e : ℝ) / (m / C)) ^ (r - c)
              ≤ (1 + 1 / ((r : ℝ) - 1)) ^ (r - c) :=
                pow_le_pow_left₀ (by positivity) hbase_le (r - c)
            _ ≤ (1 + 1 / ((r : ℝ) - 1)) ^ (r - 1) :=
                pow_le_pow_right₀ hbase_ge1 (by omega)
        have hexp1 : (1 + 1 / ((r : ℝ) - 1)) ^ (r - 1) ≤ Real.exp 1 := by
          have h1 := Real.add_one_le_exp (1 / ((r : ℝ) - 1))
          have hpow := pow_le_pow_left₀ (by positivity) (by linarith : 1 + 1 / ((r : ℝ) - 1) ≤
            Real.exp (1 / ((r : ℝ) - 1))) (r - 1)
          rw [← Real.exp_nat_mul] at hpow
          have hmul : ((r - 1 : ℕ) : ℝ) * (1 / ((r : ℝ) - 1)) = 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
            field_simp [hr1_pos.ne']
          rwa [hmul] at hpow
        exact hstep.trans hexp1
  -- Bound each term `(e, c)` using `e ^ c / c! ≤ e ^ e / e! ≤ exp e`.
  have hterm_le : ∀ e ∈ Finset.Icc 1 r, ∀ c ∈ Finset.Icc 1 e,
      ((m ^ (e + c) * ((e - 1).choose (c - 1) : ℝ) / ((c.factorial : ℝ) * 2 ^ c) *
        (e : ℝ) ^ r) * ((C * m) ^ e)⁻¹) / (m / 4) ^ r ≤
      (4 * Real.exp 1 / C) ^ x * K_fac * Real.exp (-(r : ℝ)) * Real.exp (e : ℝ) *
        (((e - 1).choose (c - 1) : ℝ) * (1 / 2 : ℝ) ^ c * (1 / C) ^ (e - c)) := by
    intro e he c hc
    simp only [mem_Icc] at he hc
    have hmc_pos : (0 : ℝ) < m / C := div_pos hm hC_pos
    -- Elementary factorial monotonicity: `e ^ c / c! ≤ e ^ e / e! ≤ exp e`.
    have hfac_mono : (e : ℝ) ^ c / (c.factorial : ℝ) ≤ Real.exp (e : ℝ) := by
      have hmono_base : ∀ (B : ℝ) (k m : ℕ), (m : ℝ) ≤ B → k ≤ m →
          B ^ k / (k.factorial : ℝ) ≤ B ^ m / (m.factorial : ℝ) := by
        intro B k m hB hkm
        induction m with
        | zero =>
          have hk0 : k = 0 := by omega
          subst hk0; exact le_rfl
        | succ m ih =>
          rcases eq_or_lt_of_le hkm with rfl | hlt
          · exact le_rfl
          · have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
            have hprev := ih (by linarith) (by omega)
            refine hprev.trans ?_
            rw [pow_succ, Nat.factorial_succ, Nat.cast_mul,
              div_le_div_iff₀ (by positivity) (by positivity)]
            have hBnn : 0 ≤ B := by
              have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
              linarith
            have hnn : 0 ≤ B ^ m * (m.factorial : ℝ) := by positivity
            nlinarith
      exact (hmono_base (e : ℝ) c e le_rfl hc.2).trans
        (Real.pow_div_factorial_le_exp (x := (e : ℝ)) (by positivity) e)
    -- Rewrite the LHS explicitly.
    have hlhs_eq :
        ((m ^ (e + c) * ((e - 1).choose (c - 1) : ℝ) / ((c.factorial : ℝ) * 2 ^ c) *
          (e : ℝ) ^ r) * ((C * m) ^ e)⁻¹) / (m / 4) ^ r =
        (4 / C) ^ r * ((e : ℝ) / (m / C)) ^ (r - c) * ((e : ℝ) ^ c / (c.factorial : ℝ)) *
          (((e - 1).choose (c - 1) : ℝ) * (1 / 2 : ℝ) ^ c * (1 / C) ^ (e - c)) := by
      have hrc : r = (r - c) + c := (Nat.sub_add_cancel (hc.2.trans he.2)).symm
      have hec : e = (e - c) + c := (Nat.sub_add_cancel hc.2).symm
      rw [mul_pow C m e, div_pow m 4 r, div_pow (e : ℝ) (m / C) (r - c), div_pow m C (r - c),
        div_pow 4 C r, one_div_pow, one_div_pow]
      have hm_pow : m ^ (e + c) = m ^ e * m ^ c := pow_add m e c
      have hm_r : m ^ r = m ^ (r - c) * m ^ c := by conv_lhs => rw [hrc, pow_add]
      have he_r : (e : ℝ) ^ r = (e : ℝ) ^ (r - c) * (e : ℝ) ^ c := by
        conv_lhs => rw [hrc, pow_add]
      have hC_e : C ^ e = C ^ (e - c) * C ^ c := by conv_lhs => rw [hec, pow_add]
      have hC_r : C ^ r = C ^ (r - c) * C ^ c := by conv_lhs => rw [hrc, pow_add]
      rw [hm_pow, hm_r, he_r, hC_e, hC_r]
      field_simp [hm.ne', hC_pos.ne']
    rw [hlhs_eq]
    -- Split `(4 / C) ^ r = (4 * e / C) ^ x * ((4 / C) ^ (r - x) * e ^ (-x))`.
    have h4C_split :
        (4 / C) ^ r = (4 * Real.exp 1 / C) ^ x * ((4 / C) ^ ((r : ℝ) - x) * Real.exp (-x)) := by
      have h1 : (4 * Real.exp 1 / C) ^ x = (4 / C) ^ x * Real.exp x := by
        rw [show 4 * Real.exp 1 / C = (4 / C) * Real.exp 1 by ring,
          Real.mul_rpow (by positivity) he_pos.le, ← Real.exp_mul, one_mul]
      rw [h1, ← Real.rpow_natCast (4 / C) r]
      calc (4 / C) ^ (r : ℝ)
          = (4 / C) ^ (x + ((r : ℝ) - x)) := by congr 1; ring
        _ = (4 / C) ^ x * (4 / C) ^ ((r : ℝ) - x) := Real.rpow_add (by positivity) _ _
        _ = (4 / C) ^ x * Real.exp x * ((4 / C) ^ ((r : ℝ) - x) * Real.exp (-x)) := by
            have : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
            calc (4 / C) ^ x * (4 / C) ^ ((r : ℝ) - x)
                = (4 / C) ^ x * (4 / C) ^ ((r : ℝ) - x) * (Real.exp x * Real.exp (-x)) := by
                  rw [this, mul_one]
              _ = _ := by ring
    rw [h4C_split]
    have hbound1 := h4C_exp
    have hbound2 := hK_bound e (mem_Icc.mpr he) c (mem_Icc.mpr hc)
    have hbound3 := hfac_mono
    have hnn_rem : 0 ≤ ((e - 1).choose (c - 1) : ℝ) * (1 / 2 : ℝ) ^ c * (1 / C) ^ (e - c) := by
      positivity
    have hnn_pow : 0 ≤ (4 * Real.exp 1 / C) ^ x := by positivity
    calc (4 * Real.exp 1 / C) ^ x * ((4 / C) ^ ((r : ℝ) - x) * Real.exp (-x)) *
            ((e : ℝ) / (m / C)) ^ (r - c) * ((e : ℝ) ^ c / (c.factorial : ℝ)) *
            (((e - 1).choose (c - 1) : ℝ) * (1 / 2 : ℝ) ^ c * (1 / C) ^ (e - c))
        ≤ (4 * Real.exp 1 / C) ^ x * Real.exp (-(r : ℝ)) * K_fac * Real.exp (e : ℝ) *
            (((e - 1).choose (c - 1) : ℝ) * (1 / 2 : ℝ) ^ c * (1 / C) ^ (e - c)) := by
          gcongr
      _ = (4 * Real.exp 1 / C) ^ x * K_fac * Real.exp (-(r : ℝ)) * Real.exp (e : ℝ) *
            (((e - 1).choose (c - 1) : ℝ) * (1 / 2 : ℝ) ^ c * (1 / C) ^ (e - c)) := by ring
  -- Apply `hterm_le`, evaluate the inner binomial sum over `c`, then the geometric sum over `e`.
  have hsum_step :
      (∑ e ∈ Finset.Icc 1 r, ∑ c ∈ Finset.Icc 1 e,
        ((m ^ (e + c) * ((e - 1).choose (c - 1) : ℝ) / ((c.factorial : ℝ) * 2 ^ c) *
          (e : ℝ) ^ r) * ((C * m) ^ e)⁻¹) / (m / 4) ^ r) ≤
      (4 * Real.exp 1 / C) ^ x * K_fac * Real.exp (-(r : ℝ)) *
        ∑ e ∈ Finset.Icc 1 r, (Real.exp 1 / 2) * (Real.exp 1 / 2 + 1 / 4) ^ (e - 1) := by
    calc ∑ e ∈ Finset.Icc 1 r, ∑ c ∈ Finset.Icc 1 e,
            ((m ^ (e + c) * ((e - 1).choose (c - 1) : ℝ) / ((c.factorial : ℝ) * 2 ^ c) *
              (e : ℝ) ^ r) * ((C * m) ^ e)⁻¹) / (m / 4) ^ r
        ≤ ∑ e ∈ Finset.Icc 1 r, ∑ c ∈ Finset.Icc 1 e,
            (4 * Real.exp 1 / C) ^ x * K_fac * Real.exp (-(r : ℝ)) * Real.exp (e : ℝ) *
              (((e - 1).choose (c - 1) : ℝ) * (1 / 2 : ℝ) ^ c * (1 / C) ^ (e - c)) :=
          Finset.sum_le_sum fun e he => Finset.sum_le_sum fun c hc => hterm_le e he c hc
      _ = (4 * Real.exp 1 / C) ^ x * K_fac * Real.exp (-(r : ℝ)) *
            ∑ e ∈ Finset.Icc 1 r, Real.exp (e : ℝ) *
              ∑ c ∈ Finset.Icc 1 e,
                ((e - 1).choose (c - 1) : ℝ) * (1 / 2 : ℝ) ^ c * (1 / C) ^ (e - c) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
      _ ≤ (4 * Real.exp 1 / C) ^ x * K_fac * Real.exp (-(r : ℝ)) *
            ∑ e ∈ Finset.Icc 1 r, (Real.exp 1 / 2) * (Real.exp 1 / 2 + 1 / 4) ^ (e - 1) := by
          have hnn_pref : 0 ≤ (4 * Real.exp 1 / C) ^ x * K_fac * Real.exp (-(r : ℝ)) := by
            have : 0 ≤ K_fac := by dsimp only [K_fac]; split_ifs <;> positivity
            positivity
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he => ?_) hnn_pref
          simp only [mem_Icc] at he
          -- Evaluate the binomial sum over `c ∈ Icc 1 e` by shifting `j = c - 1 ∈ range e`.
          have hbinom :
              ∑ c ∈ Finset.Icc 1 e,
                ((e - 1).choose (c - 1) : ℝ) * (1 / 2 : ℝ) ^ c * (1 / C) ^ (e - c) =
              (1 / 2 : ℝ) * (1 / 2 + 1 / C) ^ (e - 1) := by
            have hshift :
                ∑ c ∈ Finset.Icc 1 e,
                  ((e - 1).choose (c - 1) : ℝ) * (1 / 2 : ℝ) ^ c * (1 / C) ^ (e - c) =
                (1 / 2 : ℝ) * ∑ j ∈ Finset.range ((e - 1) + 1),
                  (1 / 2 : ℝ) ^ j * (1 / C) ^ ((e - 1) - j) * ((e - 1).choose j : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_nbij' (fun c => c - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
              · intro c hc; simp only [mem_Icc] at hc; simp only [mem_range]; omega
              · intro j hj; simp only [mem_range] at hj; simp only [mem_Icc]; omega
              · intro c hc; simp only [mem_Icc] at hc; omega
              · intro j _; omega
              · intro c hc
                simp only [mem_Icc] at hc
                have hc1 : c = (c - 1) + 1 := by omega
                have hec : e - c = (e - 1) - (c - 1) := by omega
                rw [hec, show (1 / 2 : ℝ) ^ c = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (c - 1) by
                  conv_lhs => rw [hc1, pow_succ']; ]
                ring
            rw [hshift, ← add_pow (1 / 2 : ℝ) (1 / C) (e - 1)]
          rw [hbinom]
          have h1C : Real.exp 1 * (1 / C) ≤ 1 / 4 := by
            rw [mul_one_div, div_le_div_iff₀ hC_pos (by norm_num : (0 : ℝ) < 4)]
            linarith
          have hexp_e : Real.exp (e : ℝ) = Real.exp 1 * (Real.exp 1) ^ (e - 1) := by
            have he1 : (e : ℝ) = 1 + ((e - 1 : ℕ) : ℝ) := by
              rw [Nat.cast_sub he.1, Nat.cast_one]; ring
            rw [he1, Real.exp_add, ← Real.exp_nat_mul, mul_one]
          rw [hexp_e]
          calc Real.exp 1 * Real.exp 1 ^ (e - 1) * ((1 / 2 : ℝ) * (1 / 2 + 1 / C) ^ (e - 1))
              = (Real.exp 1 / 2) * (Real.exp 1 * (1 / 2 + 1 / C)) ^ (e - 1) := by
                rw [mul_pow]; ring
            _ ≤ (Real.exp 1 / 2) * (Real.exp 1 / 2 + 1 / 4) ^ (e - 1) := by
                gcongr
                linarith
  refine hsum_step.trans ?_
  -- Evaluate the geometric sum `∑_{e=1}^r b^(e-1) = (b^r - 1) / (b - 1) ≤ b^r / (b - 1)`.
  set b : ℝ := Real.exp 1 / 2 + 1 / 4
  have he2 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hb_gt1 : 1 < b := by dsimp only [b]; linarith
  have hb_lt : b < 7 / 4 := by dsimp only [b]; linarith
  have hgeom : ∑ e ∈ Finset.Icc 1 r, (Real.exp 1 / 2) * b ^ (e - 1) ≤
      (Real.exp 1 / (2 * (b - 1))) * b ^ r := by
    rw [← Finset.mul_sum]
    have hshift : ∑ e ∈ Finset.Icc 1 r, b ^ (e - 1) = ∑ j ∈ Finset.range r, b ^ j := by
      refine Finset.sum_nbij' (fun e => e - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
      · intro e he; simp only [mem_Icc] at he; simp only [mem_range]; omega
      · intro j hj; simp only [mem_range] at hj; simp only [mem_Icc]; omega
      · intro e he; simp only [mem_Icc] at he; omega
      · intro j _; omega
      · intro e _; simp
    rw [hshift, geom_sum_eq hb_gt1.ne']
    have hsub_le : (b ^ r - 1) / (b - 1) ≤ b ^ r / (b - 1) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    calc (Real.exp 1 / 2) * ((b ^ r - 1) / (b - 1))
        ≤ (Real.exp 1 / 2) * (b ^ r / (b - 1)) := by gcongr
      _ = (Real.exp 1 / (2 * (b - 1))) * b ^ r := by
          have hbne : b - 1 ≠ 0 := by linarith
          field_simp [hbne]
  have hbe_lt : b / Real.exp 1 ≤ 2 / 3 := by
    rw [div_le_iff₀ he_pos]
    dsimp only [b]; linarith
  have hpref_bound : K_fac * Real.exp (-(r : ℝ)) * ((Real.exp 1 / (2 * (b - 1))) * b ^ r) ≤ 4 := by
    have hbr : Real.exp (-(r : ℝ)) * b ^ r = (b / Real.exp 1) ^ r := by
      rw [Real.exp_neg, div_pow, ← Real.exp_nat_mul, mul_one, div_eq_mul_inv, mul_comm]
    have h1 : Real.exp 1 / (2 * (b - 1)) ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]
      dsimp only [b]; linarith
    by_cases hle : (r : ℝ) ≤ m / C
    · simp only [K_fac, hle, ↓reduceIte, one_mul]
      have hpow1 : (2 / 3 : ℝ) ^ r ≤ (2 / 3 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
      calc Real.exp (-(r : ℝ)) * ((Real.exp 1 / (2 * (b - 1))) * b ^ r)
          = (Real.exp 1 / (2 * (b - 1))) * (b / Real.exp 1) ^ r := by rw [← hbr]; ring
        _ ≤ 3 * (2 / 3 : ℝ) ^ r := by gcongr
        _ ≤ 3 * (2 / 3 : ℝ) ^ 1 := mul_le_mul_of_nonneg_left hpow1 (by norm_num)
        _ ≤ 4 := by norm_num
    · simp only [K_fac, hle, ↓reduceIte]
      rcases hx_cond with hle' | ⟨hr2, _, _⟩
      · exact absurd hle' hle
      · have hpow2 : (2 / 3 : ℝ) ^ r ≤ (2 / 3 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hr2
        calc Real.exp 1 * Real.exp (-(r : ℝ)) * ((Real.exp 1 / (2 * (b - 1))) * b ^ r)
            = Real.exp 1 * (Real.exp 1 / (2 * (b - 1))) * (b / Real.exp 1) ^ r := by
              rw [← hbr]; ring
          _ ≤ 3 * 3 * (2 / 3 : ℝ) ^ r := by gcongr
          _ ≤ 3 * 3 * (2 / 3 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hpow2 (by norm_num)
          _ = 4 := by norm_num
  calc (4 * Real.exp 1 / C) ^ x * K_fac * Real.exp (-(r : ℝ)) *
          ∑ e ∈ Finset.Icc 1 r, (Real.exp 1 / 2) * b ^ (e - 1)
      ≤ (4 * Real.exp 1 / C) ^ x * K_fac * Real.exp (-(r : ℝ)) *
          ((Real.exp 1 / (2 * (b - 1))) * b ^ r) := by
        have hKnn : 0 ≤ K_fac := by dsimp only [K_fac]; split_ifs <;> positivity
        gcongr
    _ = (4 * Real.exp 1 / C) ^ x *
          (K_fac * Real.exp (-(r : ℝ)) * ((Real.exp 1 / (2 * (b - 1))) * b ^ r)) := by ring
    _ ≤ (4 * Real.exp 1 / C) ^ x * 4 := by gcongr
    _ = 4 * (4 * Real.exp 1 / C) ^ x := by ring

/-- **Pairwise-independence Markov bound (`main.tex:459`)**: for any `2`-wise independent hash
family `H` with `|Y| ≥ C * m` (`0 < m`, `0 < C`) and `n ≤ m`, the probability that more than
`m / 2` keys collide is at most `2 / C`. -/
theorem dens_colliding_gt_half_le_of_pairwise {ι U Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] {n : ℕ} {m C : ℝ} (hm : 0 < m) (hnm : (n : ℝ) ≤ m) (hC : 0 < C)
    (hY : C * m ≤ (Fintype.card Y : ℝ)) {x : Fin n → U} (hx : Function.Injective x)
    {H : ι → U → Y} (hh : IsKWiseIndependentHash 2 H) :
    (Finset.dens {s : ι | m < 2 * (collidingCount x (H s) : ℝ)} : ℝ) ≤ 2 / C := by
  classical
  have hι : Nonempty ι := hh.nonempty
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := lt_of_lt_of_le (mul_pos hC hm) hY
  have : Nonempty Y := Fintype.card_pos_iff.mp (by exact_mod_cast hYpos)
  -- For every seed `s`, `collidingCount x (H s) ≤ 2 * ∑ p : StrictPair n, collInd x (H s) p`.
  have hle_sum (s : ι) :
      (collidingCount x (H s) : ℝ) ≤ 2 * ∑ p : StrictPair n, collInd x (H s) p :=
    (collidingCount_le_two_mul_sum_consecInd x (H s)).trans
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun p _ => consecInd_le_collInd x (H s) p) zero_le_two)
  -- Expectation of `∑ p : StrictPair n, collInd x (H s) p` is `C(n, 2) / |Y| ≤ m / (2 * C)`.
  have hexp_pair (p : StrictPair n) :
      (𝔼 s : ι, collInd x (H s) p) = ((Fintype.card Y : ℝ))⁻¹ := by
    have hne : x p.1.1 ≠ x p.1.2 := fun h => p.2.ne (hx h)
    let T : Finset U := {x p.1.1, x p.1.2}
    have hT_le : T.card ≤ 2 := (Finset.card_pair hne).le
    have ha : x p.1.1 ∈ T := by simp [T]
    have hb : x p.1.2 ∈ T := by simp [T]
    let F : (T → Y) → ℝ := fun y => if y ⟨x p.1.1, ha⟩ = y ⟨x p.1.2, hb⟩ then 1 else 0
    have hcoll_eq (s : ι) : collInd x (H s) p = F (T.restrict (H s)) := by
      by_cases hc : H s (x p.1.1) = H s (x p.1.2) <;>
        simp [collInd, F, Finset.restrict, hc]
    simp_rw [hcoll_eq]
    rw [hh.expect_restrict hT_le F]
    let e : (T → Y) ≃ Y × Y :=
      { toFun := fun y => (y ⟨x p.1.1, ha⟩, y ⟨x p.1.2, hb⟩)
        invFun := fun yz u => if u.1 = x p.1.1 then yz.1 else yz.2
        left_inv := fun y => by
          funext ⟨u, hu⟩
          simp only [T, mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl
          · simp
          · simp [hne.symm]
        right_inv := fun ⟨y₁, y₂⟩ => by simp [hne.symm] }
    have hexp_prod :
        (𝔼 y : T → Y, F y) = 𝔼 yz : Y × Y, if yz.1 = yz.2 then (1 : ℝ) else 0 :=
      Fintype.expect_equiv e F (fun yz => if yz.1 = yz.2 then (1 : ℝ) else 0) (fun _ => rfl)
    rw [hexp_prod, Fintype.expect_prod_type]
    have hinner (y₁ : Y) :
        (𝔼 y₂ : Y, if y₁ = y₂ then (1 : ℝ) else 0) = ((Fintype.card Y : ℝ))⁻¹ := by
      rw [Fintype.expect_eq_sum_div_card]
      have hsum : (∑ y₂ : Y, if y₁ = y₂ then (1 : ℝ) else 0) = 1 := by simp
      rw [hsum, one_div]
    simp [hinner]
  have hcard_strict : (Finset.univ : Finset (StrictPair n)).card * 2 ≤ n * n := by
    have h1 : (Finset.univ : Finset (StrictPair n)).card = n.choose 2 := by
      have : (Finset.univ : Finset (StrictPair n)).card =
          (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card := by
        refine Finset.card_bij (fun p _ => ({p.1.1, p.1.2} : Finset (Fin n))) ?_ ?_ ?_
        · intro p _
          simp only [mem_powersetCard, Finset.subset_univ, true_and, Finset.card_pair p.2.ne]
        · intro p₁ _ p₂ _ hEq
          have h1 : p₁.1.1 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin n)) := by
            rw [← hEq]; simp
          have h2 : p₁.1.2 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin n)) := by
            rw [← hEq]; simp
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with h11 | h12 <;> rcases h2 with h21 | h22
          · exfalso; exact p₁.2.ne (h11.trans h21.symm)
          · exact Subtype.ext (Prod.ext h11 h22)
          · exfalso; have := p₁.2; rw [h12, h21] at this; exact lt_asymm this p₂.2
          · exfalso; exact p₁.2.ne (h12.trans h22.symm)
        · intro s hs
          simp only [mem_powersetCard, Finset.subset_univ, true_and] at hs
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
          rcases lt_or_gt_of_ne hab with hlt | hlt
          · exact ⟨⟨(a, b), hlt⟩, Finset.mem_univ _, rfl⟩
          · exact ⟨⟨(b, a), hlt⟩, Finset.mem_univ _, Finset.pair_comm b a⟩
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [h1, Nat.choose_two_right]
    have : n * (n - 1) / 2 * 2 ≤ n * (n - 1) := Nat.div_mul_le_self _ 2
    have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    omega
  have hexp_le : (𝔼 s : ι, ∑ p : StrictPair n, collInd x (H s) p) ≤ m / (2 * C) := by
    rw [Finset.expect_sum_comm]
    simp_rw [hexp_pair, Finset.sum_const, nsmul_eq_mul]
    have hcard_r : ((Finset.univ : Finset (StrictPair n)).card : ℝ) ≤ m ^ 2 / 2 := by
      have h1 : ((Finset.univ : Finset (StrictPair n)).card : ℝ) * 2 ≤ (n : ℝ) * (n : ℝ) := by
        exact_mod_cast hcard_strict
      have h2 : (n : ℝ) * (n : ℝ) ≤ m ^ 2 := by nlinarith
      linarith
    calc ((Finset.univ : Finset (StrictPair n)).card : ℝ) * ((Fintype.card Y : ℝ))⁻¹
        ≤ (m ^ 2 / 2) * (C * m)⁻¹ := by
          gcongr
      _ = m / (2 * C) := by field_simp [hm.ne', hC.ne']
  -- Markov's inequality at threshold `m / 4`.
  have hsub :
      (Finset.univ.filter fun s : ι => m < 2 * (collidingCount x (H s) : ℝ)) ⊆
      (Finset.univ.filter fun s : ι => m / 4 ≤ ∑ p : StrictPair n, collInd x (H s) p) := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    linarith [hle_sum s]
  have hmarkov := Fintype.mul_dens_filter_le_expect
    (f := fun s : ι => ∑ p : StrictPair n, collInd x (H s) p)
    (fun s => Finset.sum_nonneg fun p _ => by unfold collInd; split_ifs <;> norm_num) (m / 4)
  have hdens_le : (Finset.dens {s : ι | m < 2 * (collidingCount x (H s) : ℝ)} : ℝ) ≤
      (Finset.dens {s : ι | m / 4 ≤ ∑ p : StrictPair n, collInd x (H s) p} : ℝ) :=
    NNRat.cast_le.mpr (Finset.dens_le_dens hsub)
  have hm4 : 0 < m / 4 := by positivity
  rw [le_div_iff₀ hC]
  have h1 := (mul_le_mul_of_nonneg_left hdens_le hm4.le).trans (hmarkov.trans hexp_le)
  have h2 : (m / 4) * (Finset.dens {s : ι | m < 2 * (collidingCount x (H s) : ℝ)} : ℝ) * C ≤
      (m / (2 * C)) * C := mul_le_mul_of_nonneg_right h1 hC.le
  have hcancel : (m / (2 * C)) * C = m / 2 := by field_simp [hC.ne']
  rw [hcancel] at h2
  nlinarith

/-- **General tail bound for Theorem 2 (`thm:limitind`)**: for any `n, k : ℕ`, any `m ≥ n`
(`0 < m`), `C ≥ 4 * e`, `C * m ≤ |Y|`, injective `x : Fin n → U`, and `2k`-wise independent
`H : ι → U → Y`, the fraction of seeds with more than `m / 2` colliding keys is at most
`4 * (4 * e / C) ^ min k (m / C)`. -/
theorem uniqueHashing_tail_bound {ι U Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]
    {n k : ℕ} {m C : ℝ} (hm : 0 < m) (hnm : (n : ℝ) ≤ m) (hC : 4 * Real.exp 1 ≤ C)
    (hY : C * m ≤ (Fintype.card Y : ℝ)) {x : Fin n → U} (hx : Function.Injective x)
    {H : ι → U → Y} (hh : IsKWiseIndependentHash (2 * k) H) :
    (Finset.dens {s : ι | m < 2 * (collidingCount x (H s) : ℝ)} : ℝ) ≤
      4 * (4 * Real.exp 1 / C) ^ (min (k : ℝ) (m / C)) := by
  classical
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hC_pos : (0 : ℝ) < C := by linarith
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := lt_of_lt_of_le (mul_pos hC_pos hm) hY
  have : Nonempty Y := Fintype.card_pos_iff.mp (by exact_mod_cast hYpos)
  have h4eC_le1 : 4 * Real.exp 1 / C ≤ 1 := (div_le_one hC_pos).mpr hC
  -- Case 1: `k = 0`. Then `min 0 (m / C) = 0`, so RHS = `4 ≥ 1 ≥ dens`.
  by_cases hk0 : k = 0
  · subst hk0
    have hmin : min ((0 : ℕ) : ℝ) (m / C) = 0 := by
      rw [Nat.cast_zero]
      exact min_eq_left (by positivity)
    rw [hmin, Real.rpow_zero, mul_one]
    have hle1 : (Finset.dens {s : ι | m < 2 * (collidingCount x (H s) : ℝ)} : ℝ) ≤ 1 :=
      NNRat.cast_le_one.mpr Finset.dens_le_one
    linarith
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  -- Case 2: `m / C ≤ 1`. Use pairwise Markov (`dens ≤ 2 / C ≤ 4 * (4 * e / C) ^ (m / C)`).
  by_cases hmc1 : m / C ≤ 1
  · have hmin : min (k : ℝ) (m / C) = m / C :=
      min_eq_right (hmc1.trans (by exact_mod_cast hk1))
    rw [hmin]
    have h2 : IsKWiseIndependentHash 2 H := hh.mono (by omega)
    have hpw := dens_colliding_gt_half_le_of_pairwise hm hnm hC_pos hY hx h2
    have hrpow_ge : 4 * Real.exp 1 / C ≤ (4 * Real.exp 1 / C) ^ (m / C) := by
      conv_lhs => rw [← Real.rpow_one (4 * Real.exp 1 / C)]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) h4eC_le1 hmc1
    have h2C_le : 2 / C ≤ 4 * (4 * Real.exp 1 / C) := by
      have he2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
      rw [div_le_iff₀ hC_pos]
      have : 4 * (4 * Real.exp 1 / C) * C = 16 * Real.exp 1 := by
        field_simp [hC_pos.ne']; ring
      linarith
    exact hpw.trans (h2C_le.trans (mul_le_mul_of_nonneg_left hrpow_ge (by norm_num)))
  push Not at hmc1
  -- Case 3: `1 ≤ k` and `1 < m / C`. Choose integer moment order `r`:
  -- `r = k` if `k ≤ m / C`, else `r = Nat.ceil (m / C)` (so `2 ≤ r ≤ k` and `r - 1 ≤ m / C ≤ r`).
  let r : ℕ := if (k : ℝ) ≤ m / C then k else Nat.ceil (m / C)
  have hr1 : 1 ≤ r := by
    dsimp only [r]
    split_ifs with hle
    · exact hk1
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hrk : r ≤ k := by
    dsimp only [r]
    split_ifs with hle
    · exact le_rfl
    · push Not at hle
      exact Nat.ceil_le.mpr hle.le
  have hx_cond : (r : ℝ) ≤ m / C ∨ (2 ≤ r ∧ (r : ℝ) - 1 ≤ m / C ∧ m / C ≤ (r : ℝ)) := by
    dsimp only [r]
    split_ifs with hle
    · exact Or.inl hle
    · right
      have hceil_ge2 : 2 ≤ Nat.ceil (m / C) := by
        have hgt : 1 < Nat.ceil (m / C) := Nat.lt_ceil.mpr (by simpa using hmc1)
        omega
      have hle_ceil : m / C ≤ (Nat.ceil (m / C) : ℝ) := Nat.le_ceil _
      have hceil_lt : (Nat.ceil (m / C) : ℝ) - 1 < m / C := by
        have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ m / C)
        linarith
      exact ⟨hceil_ge2, hceil_lt.le, hle_ceil⟩
  have hmin_eq : min (k : ℝ) (m / C) = min (r : ℝ) (m / C) := by
    dsimp only [r]
    split_ifs with hle
    · rfl
    · push Not at hle
      rw [min_eq_right hle.le, min_eq_right (Nat.le_ceil _)]
  rw [hmin_eq]
  -- Apply `r`-th moment Markov to `∑ p : StrictPair n, consecInd x (H s) p` at threshold `m / 4`.
  have hsub :
      (Finset.univ.filter fun s : ι => m < 2 * (collidingCount x (H s) : ℝ)) ⊆
      (Finset.univ.filter fun s : ι =>
        (m / 4) ^ r ≤ (∑ p : StrictPair n, consecInd x (H s) p) ^ r) := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    have hsum_ge : m / 4 ≤ ∑ p : StrictPair n, consecInd x (H s) p := by
      linarith [collidingCount_le_two_mul_sum_consecInd x (H s)]
    exact pow_le_pow_left₀ (by positivity) hsum_ge r
  have hdens_le : (Finset.dens {s : ι | m < 2 * (collidingCount x (H s) : ℝ)} : ℝ) ≤
      (Finset.dens {s : ι | (m / 4) ^ r ≤ (∑ p : StrictPair n, consecInd x (H s) p) ^ r} : ℝ) :=
    NNRat.cast_le.mpr (Finset.dens_le_dens hsub)
  have hmarkov := Fintype.mul_dens_filter_le_expect
    (f := fun s : ι => (∑ p : StrictPair n, consecInd x (H s) p) ^ r)
    (fun s => pow_nonneg (Finset.sum_nonneg fun p _ => consecInd_nonneg x (H s) p) r)
    ((m / 4) ^ r)
  have hm4r_pos : 0 < (m / 4) ^ r := pow_pos (by positivity) r
  have hmarkov_div :
      (Finset.dens {s : ι | m < 2 * (collidingCount x (H s) : ℝ)} : ℝ) ≤
      (𝔼 s : ι, (∑ p : StrictPair n, consecInd x (H s) p) ^ r) / (m / 4) ^ r := by
    rw [le_div_iff₀ hm4r_pos, mul_comm]
    exact (mul_le_mul_of_nonneg_left hdens_le hm4r_pos.le).trans hmarkov
  refine hmarkov_div.trans ?_
  -- Expand `(∑ p, consecInd x (H s) p) ^ r` over `L : Fin r → StrictPair n`.
  have hexpand :
      (𝔼 s : ι, (∑ p : StrictPair n, consecInd x (H s) p) ^ r) =
      ∑ L : Fin r → StrictPair n, 𝔼 s : ι, ∏ t : Fin r, consecInd x (H s) (L t) := by
    have hpow (s : ι) :
        (∑ p : StrictPair n, consecInd x (H s) p) ^ r =
        ∑ L : Fin r → StrictPair n, ∏ t : Fin r, consecInd x (H s) (L t) := by
      simpa using Finset.sum_pow' (s := (Finset.univ : Finset (StrictPair n)))
        (f := consecInd x (H s)) r
    simp_rw [hpow]
    rw [Finset.expect_sum_comm]
  rw [hexpand]
  -- Prune to path forests, replace `consecInd ≤ collInd`, partition by `(q, c)`, and evaluate.
  have hprune :
      (∑ L : Fin r → StrictPair n, 𝔼 s : ι, ∏ t : Fin r, consecInd x (H s) (L t)) ≤
      ∑ q ∈ Finset.Icc 2 (2 * r), ∑ c ∈ Finset.Icc 1 (q / 2),
        if q - c ≤ r then
          ((strictPathListSet n r q c).card : ℝ) * ((C * m) ^ (q - c))⁻¹
        else 0 := by
    let allPF : Finset (Fin r → StrictPair n) :=
      Finset.univ.filter fun L => IsPathForest (strictPairGraph L)
    have hzero_outside :
        ∑ L : Fin r → StrictPair n, 𝔼 s : ι, ∏ t : Fin r, consecInd x (H s) (L t) =
        ∑ L ∈ allPF, 𝔼 s : ι, ∏ t : Fin r, consecInd x (H s) (L t) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun L _ hnot => ?_
      simp only [allPF, mem_filter, mem_univ, true_and] at hnot
      have h0 : ∀ s : ι, ∏ t : Fin r, consecInd x (H s) (L t) = 0 := fun s =>
        by_contra fun hne => hnot (isPathForest_of_prod_consecInd_ne_zero x (H s) L hne)
      simp [h0]
    rw [hzero_outside]
    -- Partition `allPF` by `(q, c)` over `q ∈ Icc 2 (2 * r)`, `c ∈ Icc 1 (q / 2)` with `q - c ≤ r`.
    let idxSet := ((Finset.Icc 2 (2 * r)).sigma fun q => Finset.Icc 1 (q / 2)).filter
      fun p => p.1 - p.2 ≤ r
    have hpart : allPF = idxSet.biUnion fun p => strictPathListSet n r p.1 p.2 := by
      ext L
      simp only [allPF, idxSet, mem_biUnion, mem_filter, mem_sigma, mem_Icc,
        mem_univ, true_and, mem_strictPathListSet_iff]
      constructor
      · intro hpf
        refine ⟨⟨(nonIsolated (strictPairGraph L)).card,
          (nonSingletonComps (strictPairGraph L)).card⟩, ?_, hpf, rfl, rfl⟩
        have hq_lo := card_nonIsolated_pos_of_pos hr1 L
        have hq_hi := card_nonIsolated_strictPairGraph_le L
        have hc_lo := card_nonSingletonComps_pos_of_pos hr1 L
        have h2c := two_mul_nonSingletonComps_le_nonIsolated (strictPairGraph L)
        have heuler := card_edgeFinset_add_nonSingletonComps (strictPairGraph L)
          ((isPathForest_iff _).mp hpf).1
        have hedge := card_edgeFinset_strictPairGraph_le L
        refine ⟨⟨⟨hq_lo, hq_hi⟩, ⟨hc_lo, by dsimp only; omega⟩⟩, by dsimp only; omega⟩
      · rintro ⟨_, _, hpf, _, _⟩
        exact hpf
    have hdisj : (idxSet : Set (Σ _ : ℕ, ℕ)).PairwiseDisjoint
        fun p => strictPathListSet n r p.1 p.2 := by
      intro p₁ _ p₂ _ hne
      refine Finset.disjoint_left.mpr fun L h1 h2 => ?_
      rw [mem_strictPathListSet_iff] at h1 h2
      exact hne (Sigma.ext (h1.2.1.symm.trans h2.2.1) (heq_of_eq (h1.2.2.symm.trans h2.2.2)))
    rw [hpart, Finset.sum_biUnion hdisj]
    have hsum_idx :
        (∑ q ∈ Finset.Icc 2 (2 * r), ∑ c ∈ Finset.Icc 1 (q / 2),
          if q - c ≤ r then
            ((strictPathListSet n r q c).card : ℝ) * ((C * m) ^ (q - c))⁻¹
          else 0) =
        ∑ p ∈ idxSet, ((strictPathListSet n r p.1 p.2).card : ℝ) * ((C * m) ^ (p.1 - p.2))⁻¹ := by
      have hsig :
          (∑ q ∈ Finset.Icc 2 (2 * r), ∑ c ∈ Finset.Icc 1 (q / 2),
            if q - c ≤ r then
              ((strictPathListSet n r q c).card : ℝ) * ((C * m) ^ (q - c))⁻¹
            else 0) =
          ∑ p ∈ (Finset.Icc 2 (2 * r)).sigma (fun q => Finset.Icc 1 (q / 2)),
            if p.1 - p.2 ≤ r then
              ((strictPathListSet n r p.1 p.2).card : ℝ) * ((C * m) ^ (p.1 - p.2))⁻¹
            else 0 :=
        (Finset.sum_sigma (Finset.Icc 2 (2 * r)) (fun q => Finset.Icc 1 (q / 2))
          (fun p : (Σ _ : ℕ, ℕ) =>
            if p.1 - p.2 ≤ r then
              ((strictPathListSet n r p.1 p.2).card : ℝ) * ((C * m) ^ (p.1 - p.2))⁻¹
            else 0)).symm
      rw [hsig, Finset.sum_filter]
    rw [hsum_idx]
    refine Finset.sum_le_sum fun ⟨q, c⟩ _ => ?_
    calc ∑ L ∈ strictPathListSet n r q c, 𝔼 s : ι, ∏ t : Fin r, consecInd x (H s) (L t)
        ≤ ∑ L ∈ strictPathListSet n r q c, 𝔼 s : ι, ∏ t : Fin r, collInd x (H s) (L t) := by
          refine Finset.sum_le_sum fun L _ => Finset.expect_le_expect fun s _ => ?_
          gcongr with t _
          · intro t _
            exact consecInd_nonneg x (H s) (L t)
          · exact consecInd_le_collInd x (H s) (L t)
      _ = ∑ _L ∈ strictPathListSet n r q c, ((Fintype.card Y : ℝ) ^ (q - c))⁻¹ :=
          Finset.sum_congr rfl fun L hL => expect_prod_collInd_eq hh hx hrk hL
      _ = ((strictPathListSet n r q c).card : ℝ) * ((Fintype.card Y : ℝ) ^ (q - c))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((strictPathListSet n r q c).card : ℝ) * ((C * m) ^ (q - c))⁻¹ := by
          refine mul_le_mul_of_nonneg_left
            (inv_anti₀ (pow_pos (mul_pos hC_pos hm) _)
              (pow_le_pow_left₀ (mul_pos hC_pos hm).le hY _))
            (Nat.cast_nonneg _)
  -- Combine `hprune`, `card_strictPathListSet_le`, `n ≤ m`, and `sum_pathForest_ratio_le`.
  have hstep2 :
      (∑ q ∈ Finset.Icc 2 (2 * r), ∑ c ∈ Finset.Icc 1 (q / 2),
        if q - c ≤ r then
          ((strictPathListSet n r q c).card : ℝ) * ((C * m) ^ (q - c))⁻¹
        else 0) / (m / 4) ^ r ≤
      ∑ q ∈ Finset.Icc 2 (2 * r), ∑ c ∈ Finset.Icc 1 (q / 2),
        if q - c ≤ r then
          ((m ^ q * ((q - c - 1).choose (c - 1) : ℝ) / ((c.factorial : ℝ) * 2 ^ c) *
            ((q - c : ℕ) : ℝ) ^ r) * ((C * m) ^ (q - c))⁻¹) / (m / 4) ^ r
        else 0 := by
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun q hq => ?_
    refine Finset.sum_le_sum fun c hc => ?_
    simp only [mem_Icc] at hq hc
    split_ifs with hqr
    · refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hm4r_pos.le)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hcnt := card_strictPathListSet_le (n := n) (r := r) hc.1 (by omega : 2 * c ≤ q)
      rw [div_eq_mul_inv] at hcnt
      have hnm_pow : (n : ℝ) ^ q ≤ m ^ q := pow_le_pow_left₀ (Nat.cast_nonneg n) hnm q
      exact hcnt.trans (by gcongr)
    · simp
  exact (div_le_div_of_nonneg_right hprune hm4r_pos.le).trans
    (hstep2.trans (sum_pathForest_ratio_le hr1 hm hC hx_cond))

/-- **Theorem 2 (`thm:limitind`, `main.tex:164-170, 231-298`)**:
Let `x : Fin n → U` be `n` distinct keys from a universe `U` and let `H : ι → U → Y` be a
`2k`-wise independent family of hash functions into a codomain `Y` of size at least `C * n`.
If `C ≥ 4 * e`, then with probability at least `1 - 4 * (4 * e / C) ^ min k (n / C)`, at most
`n / 2` indices `i` collide with some other index `j ≠ i`. -/
theorem uniqueHashing_of_kWiseIndependent {ι U Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]
    {n k : ℕ} {C : ℝ} (hC : 4 * Real.exp 1 ≤ C) (hY : C * (n : ℝ) ≤ (Fintype.card Y : ℝ))
    {x : Fin n → U} (hx : Function.Injective x) {H : ι → U → Y}
    (hh : IsKWiseIndependentHash (2 * k) H) :
    1 - 4 * (4 * Real.exp 1 / C) ^ (min (k : ℝ) ((n : ℝ) / C)) ≤
      (Finset.dens {s : ι | 2 * collidingCount x (H s) ≤ n} : ℝ) := by
  classical
  have : Nonempty ι := hh.nonempty
  by_cases hn0 : n = 0
  · subst hn0
    have hall : ({s : ι | 2 * collidingCount x (H s) ≤ 0} : Finset ι) = Finset.univ := by
      ext s; simp [collidingCount]
    rw [hall, Finset.dens_univ]
    have hmin : min (k : ℝ) (((0 : ℕ) : ℝ) / C) = 0 := by
      simp only [Nat.cast_zero, zero_div]
      exact min_eq_right (Nat.cast_nonneg k)
    rw [hmin, Real.rpow_zero]
    norm_num
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have htail := uniqueHashing_tail_bound hn_pos le_rfl hC hY hx hh
  have hcompl :
      (Finset.dens {s : ι | 2 * collidingCount x (H s) ≤ n} : ℝ) +
      (Finset.dens {s : ι | (n : ℝ) < 2 * (collidingCount x (H s) : ℝ)} : ℝ) = 1 := by
    have hdisj : Disjoint
        (Finset.univ.filter fun s : ι => 2 * collidingCount x (H s) ≤ n)
        (Finset.univ.filter fun s : ι => (n : ℝ) < 2 * (collidingCount x (H s) : ℝ)) := by
      refine Finset.disjoint_left.mpr fun s h1 h2 => ?_
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      have h1' : 2 * (collidingCount x (H s) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have hunion :
        (Finset.univ.filter fun s : ι => 2 * collidingCount x (H s) ≤ n) ∪
        (Finset.univ.filter fun s : ι => (n : ℝ) < 2 * (collidingCount x (H s) : ℝ)) =
        Finset.univ := by
      ext s
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases hle : 2 * collidingCount x (H s) ≤ n
      · exact Or.inl hle
      · right; exact_mod_cast (not_le.mp hle)
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ] at hcard
    simp only [Finset.nnratCast_dens]
    have hι_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [← add_div, ← Nat.cast_add, ← hcard, div_self hι_pos.ne']
  linarith

end Papers.arxiv_2306_07583
