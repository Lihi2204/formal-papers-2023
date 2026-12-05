module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Anari, Moses Charikar, Prasanna
   Ramakrishnan, "Distortion in metric matching with ordinal preferences", arXiv:2305.12119,
   https://arxiv.org/abs/2305.12119, DOI: https://doi.org/10.1145/3580507.3597740. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2305_12119.Defs
public import Papers.arxiv_2305_12119.KargerCuts

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Cut Pruning and Fundamental-Cut Decomposition

Formalizes the iterative small-cut pruning (`x' ↦ x''`), fundamental-cut counting via Karger's
bound, and global-cut thinness lifting used in the proof of Theorem `thm:high-prob`
(`main.tex:597-610`) of `arXiv:2305.12119`.

## Main definitions

- `bipWeight`: symmetric bipartite adjacency weight on `Fin n ⊕ Fin n` induced by a matrix `y`.
- `pairCutWeight` & `pairCutCount`: weight of a fractional matching `y` or partial matching `M`
  crossing between two subsets `S, T : Finset (Fin n ⊕ Fin n)`.
- `supportGraph`, `compOf`, `supportComps`: connected components of the positive support of `y`.
- `pruneSmallCuts`: iterative removal of all cuts `(S, C \ S)` of weight `< τ` inside connected
  components (`main.tex:599`).

## Main results

- `pruneSmallCuts_spec`: `x'' = pruneSmallCuts τ y` satisfies `0 ≤ x'' ≤ y`, removes at most
  `(2 * n) * τ` total mass, and has every nontrivial fundamental cut weight at least `τ`.
- `card_fundamental_cuts_le`: the number of nontrivial fundamental cuts of `x''` of weight
  `≤ ℓ * τ` is at most `(2 * n) ^ (2 * ℓ)` (`main.tex:603`).
- `partialMatchingCutCount_le_of_fundamental`: if `M ⊆ supp(x'')` satisfies
  `pairCutCount M S (C \ S) ≤ β * pairCutWeight x S (C \ S)` on every nontrivial fundamental cut
  of `x''`, then `partialMatchingCutCount M U ≤ β * cutWeight x U` for every global cut `U`
  (`main.tex:604-609`).

## References

- N. Anari, M. Charikar, P. Ramakrishnan, *Distortion in metric matching with ordinal preferences*,
  EC 2023 / `arXiv:2305.12119`, Section 7 (`thm:high-prob`).
-/

public section

namespace Papers.arxiv_2305_12119

open Finset

/-! ### Bipartite symmetric weights, pair cuts, and support components -/

/-- Symmetric bipartite edge weight on `Fin n ⊕ Fin n` associated with a matrix
`y : Matrix (Fin n) (Fin n) ℝ`. -/
def bipWeight {n : ℕ} (y : Matrix (Fin n) (Fin n) ℝ) :
    Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ
  | .inl a, .inr b => y a b
  | .inr b, .inl a => y a b
  | _, _ => 0

theorem bipWeight_symm {n : ℕ} (y : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n ⊕ Fin n) :
    bipWeight y u v = bipWeight y v u := by
  cases u <;> cases v <;> rfl

theorem bipWeight_diag {n : ℕ} (y : Matrix (Fin n) (Fin n) ℝ) (u : Fin n ⊕ Fin n) :
    bipWeight y u u = 0 := by
  cases u <;> rfl

theorem bipWeight_nonneg {n : ℕ} {y : Matrix (Fin n) (Fin n) ℝ} (hy : ∀ a b, 0 ≤ y a b)
    (u v : Fin n ⊕ Fin n) :
    0 ≤ bipWeight y u v := by
  cases u <;> cases v <;> first | exact le_rfl | exact hy _ _

/-- Undirected weight of a fractional matching `y` crossing between two subsets `S` and `T` of
`Fin n ⊕ Fin n`. -/
def pairCutWeight {n : ℕ} (y : Matrix (Fin n) (Fin n) ℝ)
    (S T : Finset (Fin n ⊕ Fin n)) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n,
    if (.inl a ∈ S ∧ .inr b ∈ T) ∨ (.inl a ∈ T ∧ .inr b ∈ S) then y a b else 0

theorem pairCutWeight_eq {n : ℕ} (y : Matrix (Fin n) (Fin n) ℝ)
    (S T : Finset (Fin n ⊕ Fin n)) :
    pairCutWeight y S T =
      ∑ a : Fin n, ∑ b : Fin n,
        if (.inl a ∈ S ∧ .inr b ∈ T) ∨ (.inl a ∈ T ∧ .inr b ∈ S) then y a b else 0 := by
  rfl

theorem pairCutWeight_nonneg {n : ℕ} {y : Matrix (Fin n) (Fin n) ℝ} (hy : ∀ a b, 0 ≤ y a b)
    (S T : Finset (Fin n ⊕ Fin n)) :
    0 ≤ pairCutWeight y S T :=
  Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by
    split_ifs <;> [exact hy a b; exact le_rfl]

theorem pairCutWeight_mono {n : ℕ} {y₁ y₂ : Matrix (Fin n) (Fin n) ℝ} (h : ∀ a b, y₁ a b ≤ y₂ a b)
    (S T : Finset (Fin n ⊕ Fin n)) :
    pairCutWeight y₁ S T ≤ pairCutWeight y₂ S T :=
  Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
    split_ifs <;> [exact h a b; exact le_rfl]

theorem pairCutWeight_le_sum {n : ℕ} {y : Matrix (Fin n) (Fin n) ℝ} (hy : ∀ a b, 0 ≤ y a b)
    (S T : Finset (Fin n ⊕ Fin n)) :
    pairCutWeight y S T ≤ ∑ a : Fin n, ∑ b : Fin n, y a b :=
  Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
    split_ifs <;> [exact le_rfl; exact hy a b]

/-- Number of edges of a partial matching `M` crossing between two subsets `S` and `T` of
`Fin n ⊕ Fin n`. -/
def pairCutCount {n : ℕ} (M : Finset (Fin n × Fin n))
    (S T : Finset (Fin n ⊕ Fin n)) : ℝ :=
  ∑ e ∈ M, if (.inl e.1 ∈ S ∧ .inr e.2 ∈ T) ∨ (.inl e.1 ∈ T ∧ .inr e.2 ∈ S) then (1 : ℝ) else 0

theorem pairCutCount_eq {n : ℕ} (M : Finset (Fin n × Fin n))
    (S T : Finset (Fin n ⊕ Fin n)) :
    pairCutCount M S T =
      ∑ e ∈ M, if (.inl e.1 ∈ S ∧ .inr e.2 ∈ T) ∨ (.inl e.1 ∈ T ∧ .inr e.2 ∈ S)
        then (1 : ℝ) else 0 := by
  rfl

theorem pairCutCount_nonneg {n : ℕ} (M : Finset (Fin n × Fin n))
    (S T : Finset (Fin n ⊕ Fin n)) :
    0 ≤ pairCutCount M S T :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

theorem pairCutCount_le_card {n : ℕ} (M : Finset (Fin n × Fin n))
    (S T : Finset (Fin n ⊕ Fin n)) :
    pairCutCount M S T ≤ (M.card : ℝ) := by
  calc
    pairCutCount M S T ≤ ∑ _e ∈ M, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    _ = (M.card : ℝ) := by simp

theorem pairCutWeight_eq_sum_bipWeight {n : ℕ} (y : Matrix (Fin n) (Fin n) ℝ)
    {S T : Finset (Fin n ⊕ Fin n)} (hdisj : Disjoint S T) :
    pairCutWeight y S T = ∑ u ∈ S, ∑ v ∈ T, bipWeight y u v := by
  have hsplit : ∀ u : Fin n ⊕ Fin n,
      (∑ v ∈ T, bipWeight y u v) =
        (∑ a : Fin n, if Sum.inl a ∈ T then bipWeight y u (.inl a) else 0) +
        (∑ b : Fin n, if Sum.inr b ∈ T then bipWeight y u (.inr b) else 0) := by
    intro u
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have hT : ∑ v ∈ T, bipWeight y u v =
        ∑ v : Fin n ⊕ Fin n, if v ∈ T then bipWeight y u v else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext v; simp
    rw [hT, Fintype.sum_sum_type]
    congr 1 <;> rw [Finset.sum_filter]
  have houter : ∑ u ∈ S, ∑ v ∈ T, bipWeight y u v =
      (∑ a : Fin n, ∑ b : Fin n, if Sum.inl a ∈ S ∧ Sum.inr b ∈ T then y a b else 0) +
      (∑ b : Fin n, ∑ a : Fin n, if Sum.inr b ∈ S ∧ Sum.inl a ∈ T then y a b else 0) := by
    have hS : ∑ u ∈ S, ∑ v ∈ T, bipWeight y u v =
        ∑ u : Fin n ⊕ Fin n, if u ∈ S then ∑ v ∈ T, bipWeight y u v else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext u; simp
    rw [hS, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : Sum.inl a ∈ S
      · simp only [ha, ↓reduceIte, true_and]
        rw [hsplit (.inl a)]
        simp [bipWeight]
      · simp [ha]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : Sum.inr b ∈ S
      · simp only [hb, ↓reduceIte, true_and]
        rw [hsplit (.inr b)]
        simp [bipWeight]
      · simp [hb]
  rw [houter]
  have hcomm : (∑ b : Fin n, ∑ a : Fin n, if Sum.inr b ∈ S ∧ Sum.inl a ∈ T then y a b else 0) =
      ∑ a : Fin n, ∑ b : Fin n, if Sum.inl a ∈ T ∧ Sum.inr b ∈ S then y a b else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      simp [and_comm]
  rw [hcomm, ← Finset.sum_add_distrib]
  unfold pairCutWeight
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h1 : Sum.inl a ∈ S ∧ Sum.inr b ∈ T
  · have h2 : ¬ (Sum.inl a ∈ T ∧ Sum.inr b ∈ S) := fun h ↦
      Finset.disjoint_left.1 hdisj h1.1 h.1
    simp [h1, h2]
  · by_cases h2 : Sum.inl a ∈ T ∧ Sum.inr b ∈ S
    · simp [h1, h2]
    · simp [h1, h2]

theorem pairCutWeight_compl_eq_cutWeight {n : ℕ} (y : Matrix (Fin n) (Fin n) ℝ)
    (U : Finset (Fin n ⊕ Fin n)) :
    pairCutWeight y U Uᶜ = cutWeight y U := by
  rw [cutWeight_eq, fracCost_eq]
  unfold pairCutWeight
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [cutMetric_abDist]
  by_cases ha : Sum.inl a ∈ U <;> by_cases hb : Sum.inr b ∈ U
  · have h0 : cutDist U (.inl a) (.inr b) = 0 := (cutDist_eq_zero_iff U _ _).2 (by simp [ha, hb])
    simp [ha, hb, h0]
  · have h1 : cutDist U (.inl a) (.inr b) = 1 := (cutDist_eq_one_iff U _ _).2 (by simp [ha, hb])
    simp [ha, hb, h1]
  · have h1 : cutDist U (.inl a) (.inr b) = 1 := (cutDist_eq_one_iff U _ _).2 (by simp [ha, hb])
    simp [ha, hb, h1]
  · have h0 : cutDist U (.inl a) (.inr b) = 0 := (cutDist_eq_zero_iff U _ _).2 (by simp [ha, hb])
    simp [ha, hb, h0]

theorem pairCutCount_compl_eq {n : ℕ} (M : Finset (Fin n × Fin n))
    (U : Finset (Fin n ⊕ Fin n)) :
    pairCutCount M U Uᶜ = partialMatchingCutCount M U := by
  rw [partialMatchingCutCount_eq, partialMatchingCost_eq]
  unfold pairCutCount
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [cutMetric_abDist]
  by_cases ha : Sum.inl e.1 ∈ U <;> by_cases hb : Sum.inr e.2 ∈ U
  · have h0 : cutDist U (.inl e.1) (.inr e.2) = 0 :=
      (cutDist_eq_zero_iff U _ _).2 (by simp [ha, hb])
    simp [ha, hb, h0]
  · have h1 : cutDist U (.inl e.1) (.inr e.2) = 1 :=
      (cutDist_eq_one_iff U _ _).2 (by simp [ha, hb])
    simp [ha, hb, h1]
  · have h1 : cutDist U (.inl e.1) (.inr e.2) = 1 :=
      (cutDist_eq_one_iff U _ _).2 (by simp [ha, hb])
    simp [ha, hb, h1]
  · have h0 : cutDist U (.inl e.1) (.inr e.2) = 0 :=
      (cutDist_eq_zero_iff U _ _).2 (by simp [ha, hb])
    simp [ha, hb, h0]

/-- Positive-support bipartite simple graph of a fractional matching `y`. -/
def supportGraph {n : ℕ} (y : Matrix (Fin n) (Fin n) ℝ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v := 0 < bipWeight y u v
  symm := ⟨fun _ _ h ↦ by rwa [bipWeight_symm]⟩
  loopless := ⟨fun _ ↦ by simp [bipWeight_diag]⟩

/-- Connected component of vertex `u` in `supportGraph y`. -/
noncomputable def compOf {n : ℕ} (y : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n ⊕ Fin n) : Finset (Fin n ⊕ Fin n) := by
  classical
  exact Finset.univ.filter fun v ↦ (supportGraph y).Reachable u v

/-- Finset of all connected components of `supportGraph y`. -/
noncomputable def supportComps {n : ℕ} (y : Matrix (Fin n) (Fin n) ℝ) :
    Finset (Finset (Fin n ⊕ Fin n)) := by
  classical
  exact (Finset.univ : Finset (Fin n ⊕ Fin n)).image (compOf y)

theorem mem_compOf_iff {n : ℕ} (y : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n ⊕ Fin n) :
    v ∈ compOf y u ↔ (supportGraph y).Reachable u v := by
  classical
  simp [compOf]

theorem self_mem_compOf {n : ℕ} (y : Matrix (Fin n) (Fin n) ℝ) (u : Fin n ⊕ Fin n) :
    u ∈ compOf y u :=
  (mem_compOf_iff y u u).2 SimpleGraph.Reachable.rfl

theorem compOf_eq_of_mem {n : ℕ} (y : Matrix (Fin n) (Fin n) ℝ) {u v : Fin n ⊕ Fin n}
    (h : v ∈ compOf y u) : compOf y v = compOf y u := by
  have hr : (supportGraph y).Reachable u v := (mem_compOf_iff y u v).1 h
  ext w
  rw [mem_compOf_iff, mem_compOf_iff]
  exact ⟨fun hvw ↦ hr.trans hvw, fun huw ↦ hr.symm.trans huw⟩

theorem supportComps_pairwiseDisjoint {n : ℕ} (y : Matrix (Fin n) (Fin n) ℝ) :
    (supportComps y : Set (Finset (Fin n ⊕ Fin n))).PairwiseDisjoint id := by
  classical
  intro C₁ hC₁ C₂ hC₂ hne
  rcases Finset.mem_image.1 hC₁ with ⟨u₁, _, rfl⟩
  rcases Finset.mem_image.1 hC₂ with ⟨u₂, _, rfl⟩
  rw [Function.onFun, id_eq, Finset.disjoint_left]
  intro w hw1 hw2
  have h1 := compOf_eq_of_mem y hw1
  have h2 := compOf_eq_of_mem y hw2
  exact hne (h1.symm.trans h2)

theorem supportComps_biUnion_eq_univ {n : ℕ} (y : Matrix (Fin n) (Fin n) ℝ) :
    (supportComps y).biUnion id = Finset.univ := by
  classical
  ext u
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨compOf y u, Finset.mem_image.2 ⟨u, Finset.mem_univ _, rfl⟩, self_mem_compOf y u⟩

theorem sum_card_supportComps {n : ℕ} (y : Matrix (Fin n) (Fin n) ℝ) :
    ∑ C ∈ supportComps y, C.card = 2 * n := by
  classical
  have h1 := Finset.card_biUnion (s := supportComps y) (t := id)
    (fun C₁ hC₁ C₂ hC₂ hne ↦ supportComps_pairwiseDisjoint y hC₁ hC₂ hne)
  rw [supportComps_biUnion_eq_univ y, Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h1
  simp only [id_eq] at h1
  omega

theorem card_supportComps_le {n : ℕ} (y : Matrix (Fin n) (Fin n) ℝ) :
    (supportComps y).card ≤ 2 * n := by
  classical
  calc
    (supportComps y).card = ∑ _C ∈ supportComps y, 1 := by simp
    _ ≤ ∑ C ∈ supportComps y, C.card := by
          refine Finset.sum_le_sum fun C hC ↦ ?_
          rcases Finset.mem_image.1 hC with ⟨u, _, rfl⟩
          exact Finset.one_le_card.2 ⟨u, self_mem_compOf y u⟩
    _ = 2 * n := sum_card_supportComps y

/-! ### Iterative small-cut pruning (`x' ↦ x''`, `main.tex:599`) -/

private def cutZeroMatrix {n : ℕ} (y : Matrix (Fin n) (Fin n) ℝ)
    (S T : Finset (Fin n ⊕ Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b ↦ if (.inl a ∈ S ∧ .inr b ∈ T) ∨ (.inl a ∈ T ∧ .inr b ∈ S) then 0 else y a b

private theorem cutZeroMatrix_le {n : ℕ} {y : Matrix (Fin n) (Fin n) ℝ} (hy : ∀ a b, 0 ≤ y a b)
    (S T : Finset (Fin n ⊕ Fin n)) (a b : Fin n) :
    0 ≤ cutZeroMatrix y S T a b ∧ cutZeroMatrix y S T a b ≤ y a b := by
  unfold cutZeroMatrix
  split_ifs
  · exact ⟨le_rfl, hy a b⟩
  · exact ⟨hy a b, le_rfl⟩

private theorem sum_cutZeroMatrix_sub {n : ℕ} (y : Matrix (Fin n) (Fin n) ℝ)
    (S T : Finset (Fin n ⊕ Fin n)) :
    (∑ a : Fin n, ∑ b : Fin n, y a b) - (∑ a : Fin n, ∑ b : Fin n, cutZeroMatrix y S T a b) =
      pairCutWeight y S T := by
  rw [← Finset.sum_sub_distrib]
  unfold pairCutWeight cutZeroMatrix
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> ring

private theorem card_supportComps_cutZero_gt {n : ℕ} {y : Matrix (Fin n) (Fin n) ℝ}
    (hy : ∀ a b, 0 ≤ y a b) {C S : Finset (Fin n ⊕ Fin n)}
    (hC : C ∈ supportComps y) (hSsub : S ⊆ C) (hSne : S.Nonempty) (hSneC : S ≠ C) :
    (supportComps y).card < (supportComps (cutZeroMatrix y S (C \ S))).card := by
  classical
  let y' := cutZeroMatrix y S (C \ S)
  have hle_graph : supportGraph y' ≤ supportGraph y := by
    intro u v h
    change 0 < bipWeight y' u v at h
    change 0 < bipWeight y u v
    cases u with
    | inl a =>
      cases v with
      | inl _ => simp [bipWeight] at h
      | inr b => exact lt_of_lt_of_le h (cutZeroMatrix_le hy S (C \ S) a b).2
    | inr b =>
      cases v with
      | inl a => exact lt_of_lt_of_le h (cutZeroMatrix_le hy S (C \ S) a b).2
      | inr _ => simp [bipWeight] at h
  -- No edge of `supportGraph y'` crosses `(S, C \ S)`.
  have hno_cross : ∀ u ∈ S, ∀ v ∈ C \ S, ¬ (supportGraph y').Adj u v := by
    intro u hu v hv hadj
    change 0 < bipWeight y' u v at hadj
    cases u with
    | inl a =>
      cases v with
      | inl _ => simp [bipWeight] at hadj
      | inr b => simp [bipWeight, y', cutZeroMatrix, hu, hv] at hadj
    | inr b =>
      cases v with
      | inl a => simp [bipWeight, y', cutZeroMatrix, hu, hv] at hadj
      | inr _ => simp [bipWeight] at hadj
  -- Any walk in `supportGraph y'` starting in `S` stays inside `S`!
  have hstay_S : ∀ {u v : Fin n ⊕ Fin n}, (supportGraph y').Reachable u v → u ∈ S → v ∈ S := by
    intro u v hreach huS
    rcases hreach with ⟨w⟩
    induction w with
    | nil => exact huS
    | @cons x z w' hadj _ ih =>
      have hzC : z ∈ C := by
        have hxC : x ∈ C := hSsub huS
        rcases Finset.mem_image.1 hC with ⟨u₀, _, rfl⟩
        have hrx : (supportGraph y).Reachable u₀ x := (mem_compOf_iff y u₀ x).1 hxC
        exact (mem_compOf_iff y u₀ z).2 (hrx.trans (hle_graph hadj).reachable)
      have hzS : z ∈ S := by
        by_contra hnot
        exact hno_cross x huS z (Finset.mem_sdiff.2 ⟨hzC, hnot⟩) hadj
      exact ih hzS
  -- Every `C' ∈ supportComps y'` is a subset of a unique `compOf y u` (`u ∈ C'`), inducing a
  -- surjection `f : supportComps y' → supportComps y` that is NOT injective (since `S` and `C \ S`
  -- both map to `C` yet lie in distinct components of `y'`).
  have hsub_comp : ∀ u : Fin n ⊕ Fin n, compOf y' u ⊆ compOf y u := by
    intro u v hv
    rw [mem_compOf_iff] at hv ⊢
    exact hv.mono hle_graph
  let parent : Finset (Fin n ⊕ Fin n) → Finset (Fin n ⊕ Fin n) := fun D ↦
    if hD : D.Nonempty then compOf y hD.choose else ∅
  have hparent_eq : ∀ u : Fin n ⊕ Fin n, parent (compOf y' u) = compOf y u := by
    intro u
    have hne : (compOf y' u).Nonempty := ⟨u, self_mem_compOf y' u⟩
    dsimp only [parent]
    simp only [hne, ↓reduceDIte]
    have hmem : hne.choose ∈ compOf y u :=
      hsub_comp u hne.choose_spec
    exact compOf_eq_of_mem y hmem
  have himg : (supportComps y').image parent = supportComps y := by
    ext D
    simp only [Finset.mem_image, supportComps]
    constructor
    · rintro ⟨E, ⟨u, _, rfl⟩, rfl⟩
      exact ⟨u, Finset.mem_univ _, (hparent_eq u).symm⟩
    · rintro ⟨u, _, rfl⟩
      exact ⟨compOf y' u, ⟨u, Finset.mem_univ _, rfl⟩, hparent_eq u⟩
  -- Pick `u₁ ∈ S` and `u₂ ∈ C \ S`; their `y'`-components are distinct yet share parent `C`.
  rcases hSne with ⟨u₁, hu₁⟩
  have hCS_ne : (C \ S).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub; exact hSneC (Finset.Subset.antisymm hSsub hsub)
  rcases hCS_ne with ⟨u₂, hu₂⟩
  have hD1_mem : compOf y' u₁ ∈ supportComps y' :=
    Finset.mem_image.2 ⟨u₁, Finset.mem_univ _, rfl⟩
  have hD2_mem : compOf y' u₂ ∈ supportComps y' :=
    Finset.mem_image.2 ⟨u₂, Finset.mem_univ _, rfl⟩
  have hD_ne : compOf y' u₁ ≠ compOf y' u₂ := by
    intro hEq
    have hu2_in : u₂ ∈ compOf y' u₁ := hEq ▸ self_mem_compOf y' u₂
    have hu2_S : u₂ ∈ S := hstay_S ((mem_compOf_iff y' u₁ u₂).1 hu2_in) hu₁
    exact (Finset.mem_sdiff.1 hu₂).2 hu2_S
  have hsame_par : parent (compOf y' u₁) = parent (compOf y' u₂) := by
    rw [hparent_eq u₁, hparent_eq u₂]
    rcases Finset.mem_image.1 hC with ⟨u₀, _, rfl⟩
    rw [compOf_eq_of_mem y (hSsub hu₁), compOf_eq_of_mem y (Finset.mem_sdiff.1 hu₂).1]
  -- Erase `compOf y' u₂` without changing the image `supportComps y`!
  have himg_erase : ((supportComps y').erase (compOf y' u₂)).image parent = supportComps y := by
    rw [← himg]
    ext D
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨E, ⟨_, hE⟩, rfl⟩; exact ⟨E, hE, rfl⟩
    · rintro ⟨E, hE, rfl⟩
      by_cases hEq : E = compOf y' u₂
      · subst hEq
        exact ⟨compOf y' u₁, ⟨hD_ne, hD1_mem⟩, hsame_par⟩
      · exact ⟨E, ⟨hEq, hE⟩, rfl⟩
  have hle := Finset.card_image_le (s := (supportComps y').erase (compOf y' u₂)) (f := parent)
  rw [himg_erase, Finset.card_erase_of_mem hD2_mem] at hle
  have hpos : 0 < (supportComps y').card := Finset.card_pos.2 ⟨compOf y' u₂, hD2_mem⟩
  change (supportComps y).card < (supportComps y').card
  omega

/-- Existence of a small-cut inside some connected component of `y` with weight `< τ`. -/
private def HasSmallCompCut {n : ℕ} (τ : ℝ) (y : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ C ∈ supportComps y, ∃ S ⊆ C, S.Nonempty ∧ S ≠ C ∧ pairCutWeight y S (C \ S) < τ

private noncomputable def pruneSmallCutsAux {n : ℕ} (τ : ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ
  | 0, y => y
  | fuel + 1, y => by
    classical
    exact if h : HasSmallCompCut τ y then
      let C := h.choose
      let S := h.choose_spec.2.choose
      pruneSmallCutsAux τ fuel (cutZeroMatrix y S (C \ S))
    else y

/-- Iteratively remove every cut `(S, C \ S)` of weight `< τ` inside connected components of `y`
(`main.tex:599`). Terminates in at most `2 * n` steps since each cut strictly increases the
number of connected components of `supportGraph y`. -/
noncomputable def pruneSmallCuts {n : ℕ} (τ : ℝ) (y : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  pruneSmallCutsAux τ (2 * n) y

private theorem pruneSmallCutsAux_spec {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ (fuel : ℕ) (y : Matrix (Fin n) (Fin n) ℝ),
      (∀ a b, 0 ≤ y a b) →
      2 * n - (supportComps y).card ≤ fuel →
      let y' := pruneSmallCutsAux τ fuel y
      (∀ a b, 0 ≤ y' a b ∧ y' a b ≤ y a b) ∧
      (∑ a : Fin n, ∑ b : Fin n, y a b) - (∑ a : Fin n, ∑ b : Fin n, y' a b) ≤
        (((supportComps y').card - (supportComps y).card : ℕ) : ℝ) * τ ∧
      ¬ HasSmallCompCut τ y' := by
  intro fuel
  induction fuel with
  | zero =>
    intro y hy hfuel
    dsimp only [pruneSmallCutsAux]
    refine ⟨fun a b ↦ ⟨hy a b, le_rfl⟩, by simp, fun hsmall ↦ ?_⟩
    rcases hsmall with ⟨C, hC, S, hSsub, hSne, hSneC, _⟩
    have hgt := card_supportComps_cutZero_gt hy hC hSsub hSne hSneC
    have hle := card_supportComps_le (cutZeroMatrix y S (C \ S))
    omega
  | succ fuel ih =>
    intro y hy hfuel
    classical
    dsimp only [pruneSmallCutsAux]
    split_ifs with h
    · let C := h.choose
      have hC : C ∈ supportComps y := h.choose_spec.1
      let S := h.choose_spec.2.choose
      have hSsub : S ⊆ C := h.choose_spec.2.choose_spec.1
      have hSne : S.Nonempty := h.choose_spec.2.choose_spec.2.1
      have hSneC : S ≠ C := h.choose_spec.2.choose_spec.2.2.1
      have hcut_lt : pairCutWeight y S (C \ S) < τ := h.choose_spec.2.choose_spec.2.2.2
      let y₁ := cutZeroMatrix y S (C \ S)
      have hy₁_nn : ∀ a b, 0 ≤ y₁ a b := fun a b ↦ (cutZeroMatrix_le hy S (C \ S) a b).1
      have hgt : (supportComps y).card < (supportComps y₁).card :=
        card_supportComps_cutZero_gt hy hC hSsub hSne hSneC
      have hle_2n := card_supportComps_le y₁
      have hfuel₁ : 2 * n - (supportComps y₁).card ≤ fuel := by omega
      obtain ⟨hbd, hmass, hno⟩ := ih y₁ hy₁_nn hfuel₁
      let y' := pruneSmallCutsAux τ fuel y₁
      have hcard_mono : (supportComps y₁).card ≤ (supportComps y').card := by
        have hsub_g : supportGraph y' ≤ supportGraph y₁ := by
          intro u v hadj
          change 0 < bipWeight y' u v at hadj
          change 0 < bipWeight y₁ u v
          cases u with
          | inl a =>
            cases v with
            | inl _ => simp [bipWeight] at hadj
            | inr b => exact lt_of_lt_of_le hadj (hbd a b).2
          | inr b =>
            cases v with
            | inl a => exact lt_of_lt_of_le hadj (hbd a b).2
            | inr _ => simp [bipWeight] at hadj
        let parent : Finset (Fin n ⊕ Fin n) → Finset (Fin n ⊕ Fin n) := fun D ↦
          if hD : D.Nonempty then compOf y₁ hD.choose else ∅
        have hpar : ∀ u, parent (compOf y' u) = compOf y₁ u := by
          intro u
          have hne : (compOf y' u).Nonempty := ⟨u, self_mem_compOf y' u⟩
          dsimp only [parent]; simp only [hne, ↓reduceDIte]
          have hmem : hne.choose ∈ compOf y₁ u :=
            (mem_compOf_iff y₁ u _).2
              (((mem_compOf_iff y' u _).1 hne.choose_spec).mono hsub_g)
          exact compOf_eq_of_mem y₁ hmem
        have himg : (supportComps y').image parent = supportComps y₁ := by
          ext D
          simp only [Finset.mem_image, supportComps]
          constructor
          · rintro ⟨E, ⟨u, _, rfl⟩, rfl⟩; exact ⟨u, Finset.mem_univ _, (hpar u).symm⟩
          · rintro ⟨u, _, rfl⟩; exact ⟨compOf y' u, ⟨u, Finset.mem_univ _, rfl⟩, hpar u⟩
        rw [← himg]
        exact Finset.card_image_le
      refine ⟨fun a b ↦ ⟨(hbd a b).1, le_trans (hbd a b).2 (cutZeroMatrix_le hy S (C \ S) a b).2⟩,
        ?_, hno⟩
      have hstep_mass := sum_cutZeroMatrix_sub y S (C \ S)
      have hdiff_nat : ((supportComps y').card - (supportComps y₁).card : ℕ) + 1 ≤
          ((supportComps y').card - (supportComps y).card : ℕ) := by omega
      have hdiff_real : (((supportComps y').card - (supportComps y₁).card : ℕ) : ℝ) + 1 ≤
          (((supportComps y').card - (supportComps y).card : ℕ) : ℝ) := by exact_mod_cast hdiff_nat
      have h1 : (∑ a : Fin n, ∑ b : Fin n, y a b) - (∑ a : Fin n, ∑ b : Fin n, y' a b) =
          pairCutWeight y S (C \ S) +
            ((∑ a : Fin n, ∑ b : Fin n, y₁ a b) - (∑ a : Fin n, ∑ b : Fin n, y' a b)) := by
        dsimp only [y₁] at hstep_mass ⊢
        linarith
      rw [h1]
      nlinarith
    · refine ⟨fun a b ↦ ⟨hy a b, le_rfl⟩, by simp, h⟩

/-- Main specification of `pruneSmallCuts τ y` (`main.tex:599`):
1. `0 ≤ x'' a b ≤ y a b` for all `a, b` (hence `IsFractionalMatching y → IsFractionalMatching x''`);
2. Total mass removed is at most `2 * n * τ`;
3. Every nontrivial fundamental cut `(S, C \ S)` of every connected component `C ∈ supportComps x''`
   has weight at least `τ`. -/
theorem pruneSmallCuts_spec {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {y : Matrix (Fin n) (Fin n) ℝ}
    (hy : ∀ a b, 0 ≤ y a b) :
    let x'' := pruneSmallCuts τ y
    (∀ a b, 0 ≤ x'' a b ∧ x'' a b ≤ y a b) ∧
    (∑ a : Fin n, ∑ b : Fin n, y a b) - (∑ a : Fin n, ∑ b : Fin n, x'' a b) ≤
      (2 * n : ℝ) * τ ∧
    ∀ C ∈ supportComps x'', ∀ S ⊆ C, S.Nonempty → S ≠ C →
      τ ≤ pairCutWeight x'' S (C \ S) := by
  intro x''
  have hfuel : 2 * n - (supportComps y).card ≤ 2 * n := Nat.sub_le _ _
  obtain ⟨hbd, hmass, hno⟩ := pruneSmallCutsAux_spec hτ (2 * n) y hy hfuel
  refine ⟨hbd, ?_, ?_⟩
  · have hcard : ((supportComps x'').card - (supportComps y).card : ℕ) ≤ 2 * n :=
      le_trans (Nat.sub_le _ _) (card_supportComps_le x'')
    have hcardR : (((supportComps x'').card - (supportComps y).card : ℕ) : ℝ) ≤ (2 * n : ℝ) := by
      exact_mod_cast hcard
    exact le_trans hmass (mul_le_mul_of_nonneg_right hcardR hτ)
  · intro C hC S hSsub hSne hSneC
    by_contra hlt
    push Not at hlt
    exact hno ⟨C, hC, S, hSsub, hSne, hSneC, hlt⟩

/-! ### Karger fundamental-cut count bound (`main.tex:603`) and global-cut lifting (`604-609`) -/

/-- The finite set of all nontrivial fundamental cuts `(S, C \ S)` (represented as pairs `(C, S)`)
of `x''` whose weight is at most `B`. -/
noncomputable def fundamentalCutsLe {n : ℕ} (x'' : Matrix (Fin n) (Fin n) ℝ) (B : ℝ) :
    Finset (Finset (Fin n ⊕ Fin n) × Finset (Fin n ⊕ Fin n)) := by
  classical
  exact (supportComps x'').biUnion fun C ↦
    (C.powerset.filter fun S ↦ S.Nonempty ∧ S ≠ C ∧ pairCutWeight x'' S (C \ S) ≤ B).image
      fun S ↦ (C, S)

theorem mem_fundamentalCutsLe_iff {n : ℕ} (x'' : Matrix (Fin n) (Fin n) ℝ) (B : ℝ)
    (C S : Finset (Fin n ⊕ Fin n)) :
    (C, S) ∈ fundamentalCutsLe x'' B ↔
      C ∈ supportComps x'' ∧ S ⊆ C ∧ S.Nonempty ∧ S ≠ C ∧ pairCutWeight x'' S (C \ S) ≤ B := by
  classical
  unfold fundamentalCutsLe
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset,
    Prod.mk.injEq]
  constructor
  · rintro ⟨C', hC', S', ⟨hsub, hne, hneC, hle⟩, rfl, rfl⟩
    exact ⟨hC', hsub, hne, hneC, hle⟩
  · rintro ⟨hC, hsub, hne, hneC, hle⟩
    exact ⟨C, hC, S, ⟨hsub, hne, hneC, hle⟩, rfl, rfl⟩

/-- Karger bound on fundamental cuts (`main.tex:603`): if every nontrivial fundamental cut of `x''`
has weight at least `τ > 0`, then for every integer `ℓ ≥ 1`, the number of nontrivial fundamental
cuts of `x''` of weight `≤ ℓ * τ` is at most `(2 * n) ^ (2 * ℓ)`. -/
theorem card_fundamentalCutsLe {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) {τ : ℝ} (hτ : 0 < τ)
    {x'' : Matrix (Fin n) (Fin n) ℝ} (hx : ∀ a b, 0 ≤ x'' a b)
    (hmin : ∀ C ∈ supportComps x'', ∀ S ⊆ C, S.Nonempty → S ≠ C →
      τ ≤ pairCutWeight x'' S (C \ S)) :
    (fundamentalCutsLe x'' ((ℓ : ℝ) * τ)).card ≤ (2 * n) ^ (2 * ℓ) := by
  classical
  unfold fundamentalCutsLe
  calc
    ((supportComps x'').biUnion fun C ↦
        (C.powerset.filter fun S ↦
          S.Nonempty ∧ S ≠ C ∧ pairCutWeight x'' S (C \ S) ≤ (ℓ : ℝ) * τ).image
          fun S ↦ (C, S)).card
        ≤ ∑ C ∈ supportComps x'',
            ((C.powerset.filter fun S ↦
              S.Nonempty ∧ S ≠ C ∧ pairCutWeight x'' S (C \ S) ≤ (ℓ : ℝ) * τ).image
              fun S ↦ (C, S)).card := Finset.card_biUnion_le
    _ ≤ ∑ C ∈ supportComps x'', C.card ^ (2 * ℓ) := by
          refine Finset.sum_le_sum fun C hC ↦ ?_
          refine le_trans Finset.card_image_le ?_
          by_cases hC2 : 2 ≤ C.card
          · have hrew : (C.powerset.filter fun S ↦
                S.Nonempty ∧ S ≠ C ∧ pairCutWeight x'' S (C \ S) ≤ (ℓ : ℝ) * τ) =
              (C.powerset.filter fun S ↦
                S.Nonempty ∧ S ≠ C ∧ ∑ u ∈ S, ∑ v ∈ C \ S, bipWeight x'' u v ≤ (ℓ : ℝ) * τ) := by
              ext S
              simp only [Finset.mem_filter]
              rw [pairCutWeight_eq_sum_bipWeight x'' disjoint_sdiff_self_right]
            rw [hrew]
            refine card_near_min_cuts_on_finset_le hC2 hℓ hτ (bipWeight_symm x'')
              (bipWeight_nonneg hx) (bipWeight_diag x'') ?_
            intro S hSp hSne hSneC
            rw [← pairCutWeight_eq_sum_bipWeight x'' disjoint_sdiff_self_right]
            exact hmin C hC S (Finset.mem_powerset.1 hSp) hSne hSneC
          · -- `C.card ≤ 1` has NO nonempty proper subsets!
            have hemp : (C.powerset.filter fun S ↦
                S.Nonempty ∧ S ≠ C ∧ pairCutWeight x'' S (C \ S) ≤ (ℓ : ℝ) * τ) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro S hS
              rcases Finset.mem_filter.1 hS with ⟨hSp, hSne, hSneC, _⟩
              have hsub : S ⊆ C := Finset.mem_powerset.1 hSp
              have hS1 : 1 ≤ S.card := Finset.one_le_card.2 hSne
              have hleC : S.card ≤ C.card := Finset.card_le_card hsub
              have hEq : S = C := Finset.eq_of_subset_of_card_le hsub (by omega)
              exact hSneC hEq
            rw [hemp, Finset.card_empty]
            exact Nat.zero_le _
    _ ≤ (∑ C ∈ supportComps x'', C.card) ^ (2 * ℓ) :=
          sum_pow_le_pow_sum (supportComps x'') Finset.card (by omega)
    _ = (2 * n) ^ (2 * ℓ) := by rw [sum_card_supportComps x'']

/-- Global-cut thinness lifting (`main.tex:604-609`): if every edge of a partial matching `M` lies
in the positive support of `x''`, and `M` is `β`-thin with respect to `x` on every nontrivial
fundamental cut `(S, C \ S)` of `x''`, then `M` is `β`-thin with respect to `x` on EVERY global
cut `U : Finset (Fin n ⊕ Fin n)`. -/
theorem partialMatchingCutCount_le_of_fundamental {n : ℕ}
    {x'' x : Matrix (Fin n) (Fin n) ℝ} (hx : ∀ a b, 0 ≤ x a b)
    {β : ℝ} (hβ : 0 ≤ β) {M : Finset (Fin n × Fin n)}
    (hsupp : ∀ e ∈ M, 0 < x'' e.1 e.2)
    (hfund : ∀ C ∈ supportComps x'', ∀ S ⊆ C, S.Nonempty → S ≠ C →
      pairCutCount M S (C \ S) ≤ β * pairCutWeight x S (C \ S))
    (U : Finset (Fin n ⊕ Fin n)) :
    partialMatchingCutCount M U ≤ β * cutWeight x U := by
  classical
  rw [← pairCutCount_compl_eq M U, ← pairCutWeight_compl_eq_cutWeight x U]
  -- Step 1: Decompose `pairCutCount M U Uᶜ` over the connected components `supportComps x''`.
  have hM_decomp : pairCutCount M U Uᶜ =
      ∑ C ∈ supportComps x'', pairCutCount M (U ∩ C) (C \ (U ∩ C)) := by
    unfold pairCutCount
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hadj : (supportGraph x'').Adj (.inl e.1) (.inr e.2) := hsupp e he
    have hcomp_eq : compOf x'' (.inr e.2) = compOf x'' (.inl e.1) :=
      compOf_eq_of_mem x'' ((mem_compOf_iff x'' (.inl e.1) (.inr e.2)).2 hadj.reachable)
    let C₀ := compOf x'' (.inl e.1)
    have hC₀_mem : C₀ ∈ supportComps x'' :=
      Finset.mem_image.2 ⟨.inl e.1, Finset.mem_univ _, rfl⟩
    have ha_C₀ : Sum.inl e.1 ∈ C₀ := self_mem_compOf x'' (.inl e.1)
    have hb_C₀ : Sum.inr e.2 ∈ C₀ := by
      change Sum.inr e.2 ∈ compOf x'' (.inl e.1)
      rw [← hcomp_eq]
      exact self_mem_compOf x'' (.inr e.2)
    rw [Finset.sum_eq_single C₀]
    · simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl, ha_C₀, hb_C₀, and_true,
        true_and]
    · intro C hC hne
      have hdisj := supportComps_pairwiseDisjoint x'' hC hC₀_mem hne
      have ha_not : Sum.inl e.1 ∉ C := Finset.disjoint_right.1 hdisj ha_C₀
      have hb_not : Sum.inr e.2 ∉ C := Finset.disjoint_right.1 hdisj hb_C₀
      simp [ha_not, hb_not]
    · intro h; exact absurd hC₀_mem h
  -- Step 2: Bound each component term by `β * pairCutWeight x (U ∩ C) (C \ (U ∩ C))`.
  have hcomp_le : ∀ C ∈ supportComps x'',
      pairCutCount M (U ∩ C) (C \ (U ∩ C)) ≤ β * pairCutWeight x (U ∩ C) (C \ (U ∩ C)) := by
    intro C hC
    by_cases h1 : (U ∩ C).Nonempty
    · by_cases h2 : U ∩ C ≠ C
      · exact hfund C hC (U ∩ C) Finset.inter_subset_right h1 h2
      · push Not at h2
        rw [h2, Finset.sdiff_self]
        simp [pairCutCount, pairCutWeight]
    · rw [Finset.not_nonempty_iff_eq_empty] at h1
      rw [h1]
      simp [pairCutCount, pairCutWeight]
  -- Step 3: Superadditivity of `pairCutWeight x` over disjoint components:
  -- `∑ C ∈ supportComps x'', pairCutWeight x (U ∩ C) (C \ (U ∩ C)) ≤ pairCutWeight x U Uᶜ`.
  have hx_sum : ∑ C ∈ supportComps x'', pairCutWeight x (U ∩ C) (C \ (U ∩ C)) ≤
      pairCutWeight x U Uᶜ := by
    unfold pairCutWeight
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    let C₀ := compOf x'' (.inl a)
    have hC₀_mem : C₀ ∈ supportComps x'' := Finset.mem_image.2 ⟨.inl a, Finset.mem_univ _, rfl⟩
    rw [Finset.sum_eq_single C₀]
    · split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        apply h2
        rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · refine Or.inl ⟨(Finset.mem_inter.1 ha).1, Finset.mem_compl.2 fun hU ↦ ?_⟩
          exact (Finset.mem_sdiff.1 hb).2 (Finset.mem_inter.2 ⟨hU, (Finset.mem_sdiff.1 hb).1⟩)
        · refine Or.inr ⟨Finset.mem_compl.2 fun hU ↦ ?_, (Finset.mem_inter.1 hb).1⟩
          exact (Finset.mem_sdiff.1 ha).2 (Finset.mem_inter.2 ⟨hU, (Finset.mem_sdiff.1 ha).1⟩)
      · exact hx a b
      · exact le_rfl
    · intro C hC hne
      have hdisj := supportComps_pairwiseDisjoint x'' hC hC₀_mem hne
      have ha_not : Sum.inl a ∉ C := Finset.disjoint_right.1 hdisj (self_mem_compOf x'' (.inl a))
      simp [ha_not]
    · intro h; exact absurd hC₀_mem h
  calc
    pairCutCount M U Uᶜ
        = ∑ C ∈ supportComps x'', pairCutCount M (U ∩ C) (C \ (U ∩ C)) := hM_decomp
    _ ≤ ∑ C ∈ supportComps x'', β * pairCutWeight x (U ∩ C) (C \ (U ∩ C)) :=
          Finset.sum_le_sum hcomp_le
    _ = β * ∑ C ∈ supportComps x'', pairCutWeight x (U ∩ C) (C \ (U ∩ C)) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ β * pairCutWeight x U Uᶜ := mul_le_mul_of_nonneg_left hx_sum hβ

end Papers.arxiv_2305_12119

end
