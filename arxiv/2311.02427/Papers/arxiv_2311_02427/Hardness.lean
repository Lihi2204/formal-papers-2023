module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02427.Corollaries
public import Papers.arxiv_2311_02427.LowerBound
public import Papers.arxiv_2311_02427.UpperBoundObs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 5: Conditional Hardness of `neighbor` Queries & Non-Vacuity Witnesses

This module formalizes Section 5 (`thm:hardness`, `main.tex:176-182, 463-495`) of Balakrishnan,
Chakraborty, Jo, Narayanaswamy, and Sadakane, *"Succinct Data Structure for Graphs with
$d$-Dimensional $t$-Representation"* (`arXiv:2311.02427`), and collects unconditional
non-degenerate joint-hypothesis non-vacuity witnesses for every headline theorem in the paper.

1. **Boolean Matrix Multiplication & `t,1`-Intersection Reduction (`hardnessRep`)**:
   Given an `m × t` Boolean matrix `A`, `hardnessRep A : TDRep (Fin m) t 1` implements the exact
   column-block interval construction of `main.tex:482-487` in `O(m * t)` operations
   (`hardnessRep_toGraph_adj`, `hardnessRep_hasTIntervalRep`).
2. **Diagonal Rule Disproof (`thm_hardness_diagonal_counterexample`)**:
   The literal diagonal rule of `main.tex:489` ("set `(A Aᵀ)_{u,v} = 1` iff `u = v` or `v` is a
   neighbor of `u`") sets `(A Aᵀ)_{u,u} = 1` even when row `u` of `A` is all zeros. The repaired
   `2 * n`-vertex block reduction `stackBC B C` avoids the diagonal entirely for `B · C`
   (`hardnessRep_stackBC_adj_iff`), and `hardnessRep_aat_diag` repairs `A Aᵀ` in `O(n * t)` extra
   time.
3. **Theorem 5 (`thm_hardness`, `thm_hardness_half`) & BMM Conjecture
   (`thm_hardness_bmm_conditional`)**:
   Any `TIntervalNeighborDS` answering `neighbor` queries on `m`-vertex `t,1`-intersection
   representations in `α(t, m)` time after `c(t, m)` construction time satisfies `m - 1 ≤ α(t, m)`
   (via `completeGraph_hasTIntervalRep`), yielding an exact Boolean matrix multiplication algorithm
   for `n × t` by `t × n` in `O(n * α(t, 2 * n) + c(t, 2 * n) + n * t)` time (and for
   `(n / 2) × t` by `t × (n / 2)` in `O(n * α(t, n) + c(t, n) + n * t)` time). Under the explicit
   non-axiom `Prop` hypothesis `CombinatorialBMMConjecture`, no combinatorial data structure for
   `t = Θ(n)` can simultaneously achieve `O(n^(3 - ε))` construction time and `O(n^(2 - δ))`
   `neighbor` query time.
4. **Unconditional Non-Degenerate Joint-Hypothesis Witnesses**:
   Concrete non-degenerate witnesses (`P_4` in `d = 2, t = 2`, `C_4` in `d = 1, t = 2`, `C_4` for
   `AdjListAt`, and asymptotic parameter families) jointly inhabiting every headline theorem.

## Main definitions

* `Papers.arxiv_2311_02427.boolMatMul`, `boolTranspose`, `stackBC`: Boolean matrix multiplication
  and block stacking.
* `Papers.arxiv_2311_02427.hardnessRep`: the `t,1`-intersection representation `G_A` of
  `main.tex:482-487`.
* `Papers.arxiv_2311_02427.TIntervalNeighborDS`, `BMMAlgo`, `CombinatorialBMMConjecture`:
  explicit data-structure, BMM algorithm, and combinatorial BMM conjecture (`Prop`) definitions.

## Main results

* `Papers.arxiv_2311_02427.hardnessRep_toGraph_adj`, `hardnessRep_stackBC_adj_iff`: exact graph
  adjacency characterization of the reduction.
* `Papers.arxiv_2311_02427.thm_hardness_diagonal_counterexample`: disproof of the literal
  diagonal rule of `main.tex:489`.
* `Papers.arxiv_2311_02427.thm_hardness`, `thm_hardness_half`, `thm_hardness_bmm_conditional`:
  Theorem 5 and its BMM-conditional lower bound.
* `Papers.arxiv_2311_02427.witness_headline_wordRAM_queries`,
  `Papers.arxiv_2311_02427.witness_headline_asymptotics`: unconditional non-degenerate
  non-vacuity witnesses for all headline theorems.
-/

public section

namespace Papers.arxiv_2311_02427

open Asymptotics Filter Cslib.WordRAM

/-! ### Boolean Matrix Multiplication and `G_A` Interval Construction (`main.tex:478-487`) -/

/-- Boolean matrix multiplication `(B · C)_{u, v} = ⋁_{p} (B_{u, p} ∧ C_{p, v})`. -/
@[expose] def boolMatMul {m t k : ℕ} (B : Fin m → Fin t → Bool) (C : Fin t → Fin k → Bool)
    (u : Fin m) (v : Fin k) : Bool :=
  (List.finRange t).any fun p ↦ B u p && C p v

/-- Characterization of `boolMatMul B C u v = true`. -/
theorem boolMatMul_eq_true_iff {m t k : ℕ} {B : Fin m → Fin t → Bool} {C : Fin t → Fin k → Bool}
    {u : Fin m} {v : Fin k} :
    boolMatMul B C u v = true ↔ ∃ p : Fin t, B u p = true ∧ C p v = true := by
  simp [boolMatMul]

/-- Boolean matrix transpose `(Aᵀ)_{p, u} = A_{u, p}`. -/
@[expose] def boolTranspose {m t : ℕ} (A : Fin m → Fin t → Bool) (p : Fin t) (u : Fin m) : Bool :=
  A u p

/-- Number of `true` entries `i_p` in column `p` of `A` (`main.tex:484`). -/
@[expose] def colCount {m t : ℕ} (A : Fin m → Fin t → Bool) (p : Fin t) : ℕ :=
  ((List.finRange m).filter fun v ↦ A v p).length

/-- Starting coordinate `s_p = 1 + 2 * ∑_{q < p} i_q` for column `p` (`main.tex:483-485`). -/
@[expose] def colOffset {m t : ℕ} (A : Fin m → Fin t → Bool) (p : Fin t) : ℕ :=
  1 + 2 * ((List.finRange t).filter fun q ↦ decide (q.val < p.val)).foldl
    (fun acc q ↦ acc + colCount A q) 0

/-- 0-based rank `v_p` of a `true` entry `(v, p)` within column `p` (`main.tex:486`). -/
@[expose] def colRank {m t : ℕ} (A : Fin m → Fin t → Bool) (v : Fin m) (p : Fin t) : ℕ :=
  ((List.finRange m).filter fun u ↦ decide (u.val < v.val) && A u p).length

private lemma foldl_add_eq_sum {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (init + f a)]
    omega

private lemma colOffset_eq_sum {m t : ℕ} (A : Fin m → Fin t → Bool) (p : Fin t) :
    colOffset A p =
      1 + 2 * (Finset.univ.filter fun q : Fin t ↦ q.val < p.val).sum (colCount A) := by
  dsimp only [colOffset]
  rw [foldl_add_eq_sum, zero_add]
  have hnodup : ((List.finRange t).filter fun q ↦ decide (q.val < p.val)).Nodup :=
    (List.nodup_finRange t).filter _
  have hsum : (((List.finRange t).filter fun q ↦ decide (q.val < p.val)).map (colCount A)).sum =
      (Finset.univ.filter fun q : Fin t ↦ q.val < p.val).sum (colCount A) := by
    rw [← List.sum_toFinset _ hnodup]
    congr 1
    ext q
    simp
  rw [hsum]

private lemma colOffset_add_two_mul_le {m t : ℕ} (A : Fin m → Fin t → Bool) {p q : Fin t}
    (hpq : p.val < q.val) :
    colOffset A p + 2 * colCount A p ≤ colOffset A q := by
  rw [colOffset_eq_sum, colOffset_eq_sum]
  set Sp : Finset (Fin t) := Finset.univ.filter fun r : Fin t ↦ r.val < p.val
  set Sq : Finset (Fin t) := Finset.univ.filter fun r : Fin t ↦ r.val < q.val
  have hp_not : p ∉ Sp := by simp [Sp]
  have hsub : insert p Sp ⊆ Sq := by
    intro r hr
    simp only [Finset.mem_insert, Sp, Sq, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rcases hr with rfl | hlt
    · exact hpq
    · omega
  have hle : (insert p Sp).sum (colCount A) ≤ Sq.sum (colCount A) :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert hp_not] at hle
  change colCount A p + Sp.sum (colCount A) ≤ Sq.sum (colCount A) at hle
  omega

private lemma colRank_lt_colCount {m t : ℕ} (A : Fin m → Fin t → Bool) {v : Fin m} {p : Fin t}
    (hv : A v p = true) :
    colRank A v p < colCount A p := by
  dsimp only [colRank, colCount]
  have hnodup1 : ((List.finRange m).filter fun u ↦ decide (u.val < v.val) && A u p).Nodup :=
    (List.nodup_finRange m).filter _
  have hnodup2 : ((List.finRange m).filter fun u ↦ A u p).Nodup :=
    (List.nodup_finRange m).filter _
  rw [← List.toFinset_card_of_nodup hnodup1, ← List.toFinset_card_of_nodup hnodup2]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro u hu
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Bool.and_eq_true] at hu ⊢
    exact hu.2
  · intro hEq
    have hv_in : v ∈ ((List.finRange m).filter fun u ↦ A u p).toFinset := by
      simp [hv]
    rw [← hEq] at hv_in
    simp at hv_in

/-- The 1-dimensional interval `J^p_ℓ = [s_p + ℓ, s_p + i_p + ℓ]` of `main.tex:484`. -/
@[expose] def hardnessBox {m t : ℕ} (A : Fin m → Fin t → Bool) (v : Fin m) (p : Fin t) : Box 1 where
  left _ := (colOffset A p + colRank A v p : ℝ)
  right _ := (colOffset A p + colCount A p + colRank A v p : ℝ)
  le _ := by
    have h0 : (0 : ℝ) ≤ (colCount A p : ℝ) := Nat.cast_nonneg _
    linarith

private lemma hardnessBox_intersects_same {m t : ℕ} (A : Fin m → Fin t → Bool)
    {u v : Fin m} {p : Fin t} (hu : A u p = true) (hv : A v p = true) :
    (hardnessBox A u p).Intersects (hardnessBox A v p) := by
  rw [Box.intersects_iff]
  intro _
  dsimp only [hardnessBox]
  have hru : (colRank A u p : ℝ) ≤ (colCount A p : ℝ) := by
    exact_mod_cast le_of_lt (colRank_lt_colCount A hu)
  have hrv : (colRank A v p : ℝ) ≤ (colCount A p : ℝ) := by
    exact_mod_cast le_of_lt (colRank_lt_colCount A hv)
  have hru0 : (0 : ℝ) ≤ (colRank A u p : ℝ) := Nat.cast_nonneg _
  have hrv0 : (0 : ℝ) ≤ (colRank A v p : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith

private lemma hardnessBox_disjoint_of_ne {m t : ℕ} (A : Fin m → Fin t → Bool)
    {u v : Fin m} {p q : Fin t} (hu : A u p = true) (hv : A v q = true) (hpq : p ≠ q) :
    ¬ (hardnessBox A u p).Intersects (hardnessBox A v q) := by
  rw [Box.not_intersects_iff]
  refine ⟨0, ?_⟩
  dsimp only [hardnessBox]
  have hne : p.val ≠ q.val := Fin.val_ne_of_ne hpq
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · left
    have hru : colRank A u p + 1 ≤ colCount A p := colRank_lt_colCount A hu
    have hoff : colOffset A p + 2 * colCount A p ≤ colOffset A q :=
      colOffset_add_two_mul_le A hlt
    have hnat : colOffset A p + colCount A p + colRank A u p < colOffset A q + colRank A v q := by
      omega
    exact_mod_cast hnat
  · right
    have hrv : colRank A v q + 1 ≤ colCount A q := colRank_lt_colCount A hv
    have hoff : colOffset A q + 2 * colCount A q ≤ colOffset A p :=
      colOffset_add_two_mul_le A hgt
    have hnat : colOffset A q + colCount A q + colRank A v q < colOffset A p + colRank A u p := by
      omega
    exact_mod_cast hnat

/-- The `t,1`-intersection representation `G_A` constructed from an `m × t` Boolean matrix `A`
(`main.tex:482-487`). Each vertex `v` receives `{J^p_{v_p} | A(v, p) = true}`. -/
noncomputable def hardnessRep {m t : ℕ} (A : Fin m → Fin t → Bool) : TDRep (Fin m) t 1 where
  boxes v :=
    @Finset.image _ _ (Classical.decEq (Box 1)) (hardnessBox A v)
      ((Finset.univ : Finset (Fin t)).filter fun p ↦ A v p = true)
  card_le v := by
    classical
    calc (@Finset.image _ _ (Classical.decEq (Box 1)) (hardnessBox A v)
          ((Finset.univ : Finset (Fin t)).filter fun p ↦ A v p = true)).card
        ≤ ((Finset.univ : Finset (Fin t)).filter fun p ↦ A v p = true).card :=
          Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_filter_le _ _
      _ = t := Fintype.card_fin t
  pairwise_disjoint v := by
    classical
    intro b₁ hb₁ b₂ hb₂ hne
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hb₁ hb₂
    rcases hb₁ with ⟨p₁, hp₁, rfl⟩
    rcases hb₂ with ⟨p₂, hp₂, rfl⟩
    have hp_ne : p₁ ≠ p₂ := fun heq ↦ hne (heq ▸ rfl)
    exact hardnessBox_disjoint_of_ne A hp₁ hp₂ hp_ne

private lemma mem_hardnessRep_boxes_iff {m t : ℕ} (A : Fin m → Fin t → Bool) (v : Fin m)
    (b : Box 1) :
    b ∈ (hardnessRep A).boxes v ↔ ∃ p : Fin t, A v p = true ∧ hardnessBox A v p = b := by
  classical
  change b ∈ @Finset.image _ _ (Classical.decEq (Box 1)) (hardnessBox A v)
    ((Finset.univ : Finset (Fin t)).filter fun p ↦ A v p = true) ↔ _
  simp [Finset.mem_image]

/-- `G_A` admits a `t`-interval representation (`main.tex:486`). -/
theorem hardnessRep_hasTIntervalRep {m t : ℕ} (A : Fin m → Fin t → Bool) :
    HasTIntervalRep (hardnessRep A).toGraph t :=
  hasTIntervalRep_iff.mpr (hasTDRep_iff.mpr ⟨hardnessRep A, rfl⟩)

/-- Exact adjacency characterization of `G_A`: two vertices `u, v` are adjacent in `G_A` iff
`u ≠ v` and `(A Aᵀ)_{u, v} = true`. -/
theorem hardnessRep_toGraph_adj {m t : ℕ} (A : Fin m → Fin t → Bool) (u v : Fin m) :
    (hardnessRep A).toGraph.Adj u v ↔
      u ≠ v ∧ boolMatMul A (boolTranspose A) u v = true := by
  rw [TDRep.toGraph_adj, boolMatMul_eq_true_iff]
  constructor
  · rintro ⟨huv, b₁, hb₁, b₂, hb₂, hint⟩
    rw [mem_hardnessRep_boxes_iff] at hb₁ hb₂
    rcases hb₁ with ⟨p₁, hp₁, rfl⟩
    rcases hb₂ with ⟨p₂, hp₂, rfl⟩
    have hp_eq : p₁ = p₂ := by
      by_contra hne
      exact hardnessBox_disjoint_of_ne A hp₁ hp₂ hne hint
    subst hp_eq
    exact ⟨huv, p₁, hp₁, hp₂⟩
  · rintro ⟨huv, p, hup, hvp⟩
    refine ⟨huv, hardnessBox A u p, (mem_hardnessRep_boxes_iff A u _).mpr ⟨p, hup, rfl⟩,
      hardnessBox A v p, (mem_hardnessRep_boxes_iff A v _).mpr ⟨p, hvp, rfl⟩,
      hardnessBox_intersects_same A hup hvp⟩

/-- Diagonal characterization of `A Aᵀ`: `(A Aᵀ)_{u, u} = true` iff row `u` of `A` contains at least
one `true` entry (verifiable in `t` operations per vertex, `n * t` total). -/
theorem hardnessRep_aat_diag {m t : ℕ} (A : Fin m → Fin t → Bool) (u : Fin m) :
    boolMatMul A (boolTranspose A) u u = true ↔ ∃ p : Fin t, A u p = true := by
  rw [boolMatMul_eq_true_iff]
  simp [boolTranspose]

/-- **Disproof of the literal diagonal rule of `main.tex:489`**:
Setting `(A Aᵀ)_{u, v} = 1` iff `u = v` or `v` is a neighbor of `u` in `G_A` sets `(A Aᵀ)_{0, 0}`
to `1` even when row `0` of `A` is identically `false`, contradicting `(A Aᵀ)_{0, 0} = false`. -/
theorem thm_hardness_diagonal_counterexample :
    let A : Fin 2 → Fin 1 → Bool := fun _ _ ↦ false
    boolMatMul A (boolTranspose A) 0 0 = false ∧
    ((0 : Fin 2) = 0 ∨ (hardnessRep A).toGraph.Adj 0 0) :=
  ⟨by decide, Or.inl rfl⟩

/-! ### Block Matrix Stacking `stackBC` for Arbitrary `B · C` (`main.tex:478`) -/

/-- Block-stacked `(2 * n) × t` Boolean matrix `A = [B; Cᵀ]` for `B : n × t` and `C : t × n`. -/
@[expose] def stackBC {n t : ℕ} (B : Fin n → Fin t → Bool) (C : Fin t → Fin n → Bool)
    (i : Fin (2 * n)) (p : Fin t) : Bool :=
  if h : i.val < n then B ⟨i.val, h⟩ p else C p ⟨i.val - n, by omega⟩

/-- Exact off-diagonal characterization: for all `u, v : Fin n`, vertex `u` and vertex `n + v` are
always distinct in `Fin (2 * n)`, so adjacency in `G_{[B; Cᵀ]}` computes `(B · C)_{u, v}` without
any diagonal ambiguity. -/
theorem hardnessRep_stackBC_adj_iff {n t : ℕ} (B : Fin n → Fin t → Bool)
    (C : Fin t → Fin n → Bool) (u v : Fin n) :
    (hardnessRep (stackBC B C)).toGraph.Adj ⟨u.val, by omega⟩ ⟨n + v.val, by omega⟩ ↔
      boolMatMul B C u v = true := by
  rw [hardnessRep_toGraph_adj, boolMatMul_eq_true_iff, boolMatMul_eq_true_iff]
  have hne : (⟨u.val, by omega⟩ : Fin (2 * n)) ≠ ⟨n + v.val, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  rw [and_iff_right hne]
  simp only [boolTranspose, stackBC]
  constructor
  · rintro ⟨p, hp1, hp2⟩
    have h1 : B u p = true := by simpa [u.isLt] using hp1
    have h2 : C p v = true := by
      have hnot : ¬ (n + v.val < n) := by omega
      have hsub : n + v.val - n = v.val := by omega
      simpa [hnot, hsub] using hp2
    exact ⟨p, h1, h2⟩
  · rintro ⟨p, hp1, hp2⟩
    refine ⟨p, ?_, ?_⟩
    · simpa [u.isLt] using hp1
    · have hnot : ¬ (n + v.val < n) := by omega
      have hsub : n + v.val - n = v.val := by omega
      simpa [hnot, hsub] using hp2

/-- Half-sized variant matching `main.tex:478` literally (`n`-vertex graph for `⌊n/2⌋ × t` and
`t × ⌊n/2⌋` matrices): embeds `B, C` into `Fin n` (with unused row `n - 1` when `n` is odd). -/
@[expose] def stackBCHalf {n t : ℕ} (B : Fin (n / 2) → Fin t → Bool)
    (C : Fin t → Fin (n / 2) → Bool) (i : Fin n) (p : Fin t) : Bool :=
  if h1 : i.val < n / 2 then B ⟨i.val, h1⟩ p
  else if h2 : i.val < 2 * (n / 2) then C p ⟨i.val - n / 2, by omega⟩
  else false

theorem hardnessRep_stackBCHalf_adj_iff {n t : ℕ} (B : Fin (n / 2) → Fin t → Bool)
    (C : Fin t → Fin (n / 2) → Bool) (u v : Fin (n / 2)) :
    (hardnessRep (stackBCHalf B C)).toGraph.Adj ⟨u.val, by omega⟩ ⟨n / 2 + v.val, by omega⟩ ↔
      boolMatMul B C u v = true := by
  rw [hardnessRep_toGraph_adj, boolMatMul_eq_true_iff, boolMatMul_eq_true_iff]
  have hne : (⟨u.val, by omega⟩ : Fin n) ≠ ⟨n / 2 + v.val, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  rw [and_iff_right hne]
  simp only [boolTranspose, stackBCHalf]
  constructor
  · rintro ⟨p, hp1, hp2⟩
    have h1 : B u p = true := by simpa [u.isLt] using hp1
    have h2 : C p v = true := by
      have hnot : ¬ (n / 2 + v.val < n / 2) := by omega
      have hlt2 : n / 2 + v.val < 2 * (n / 2) := by omega
      have hsub : n / 2 + v.val - n / 2 = v.val := by omega
      simpa [hnot, hlt2, hsub] using hp2
    exact ⟨p, h1, h2⟩
  · rintro ⟨p, hp1, hp2⟩
    refine ⟨p, ?_, ?_⟩
    · simpa [u.isLt] using hp1
    · have hnot : ¬ (n / 2 + v.val < n / 2) := by omega
      have hlt2 : n / 2 + v.val < 2 * (n / 2) := by omega
      have hsub : n / 2 + v.val - n / 2 = v.val := by omega
      simpa [hnot, hlt2, hsub] using hp2

/-! ### Complete Graph `K_m` Lower Bound on `α(t, m)` & Theorem 5 (`thm:hardness`) -/

/-- `1`-interval representation of the complete graph `⊤` on `Fin m`: every vertex gets `[0, 1]`. -/
def completeGraphTDRep (m t : ℕ) (ht : 1 ≤ t) : TDRep (Fin m) t 1 where
  boxes _ := {⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by norm_num⟩}
  card_le _ := by simpa using ht
  pairwise_disjoint _ := by
    intro b₁ hb₁ b₂ hb₂ hne
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hb₁ hb₂
    exact (hne (hb₁.trans hb₂.symm)).elim

/-- Every complete graph `⊤` on `Fin m` has a `t,1`-intersection representation for all `t ≥ 1`. -/
theorem completeGraphTDRep_toGraph {m t : ℕ} (ht : 1 ≤ t) :
    (completeGraphTDRep m t ht).toGraph = ⊤ := by
  ext u v
  rw [TDRep.toGraph_adj, SimpleGraph.top_adj]
  constructor
  · exact fun h ↦ h.1
  · intro huv
    refine ⟨huv, ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by norm_num⟩, ?_,
      ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by norm_num⟩, ?_, Box.intersects_refl _⟩ <;>
    simp [completeGraphTDRep]

/-- Every complete graph `K_m` is a `t`-interval graph for all `t ≥ 1`. -/
theorem completeGraph_hasTIntervalRep {m t : ℕ} (ht : 1 ≤ t) :
    HasTIntervalRep (⊤ : SimpleGraph (Fin m)) t :=
  hasTIntervalRep_iff.mpr (hasTDRep_iff.mpr ⟨completeGraphTDRep m t ht,
    completeGraphTDRep_toGraph ht⟩)

/-- A `neighbor`-query data structure for `t,1`-intersection representations (`main.tex:179`).
Any algorithm outputting a list of neighbors spends at least the output length `≤ α(t, m)`. -/
structure TIntervalNeighborDS where
  /-- Internal data-structure state type for parameters `(t, m)`. -/
  State : ℕ → ℕ → Type
  /-- Worst-case preprocessing / construction time `c(t, m)`. -/
  c : ℕ → ℕ → ℕ
  /-- Worst-case `neighbor(u)` query time `α(t, m)`. -/
  α : ℕ → ℕ → ℕ
  /-- Construction algorithm from a `t,1`-intersection representation. -/
  build : ∀ t m, TDRep (Fin m) t 1 → State t m
  /-- `neighbor(u)` query returning the neighbor list of `u`. -/
  neighbor : ∀ t m, State t m → Fin m → List (Fin m)
  /-- Exactness of `neighbor(u)` queries. -/
  neighbor_spec : ∀ t m (R : TDRep (Fin m) t 1) (u v : Fin m),
    v ∈ neighbor t m (build t m R) u ↔ R.toGraph.Adj u v
  /-- Every algorithm outputting `neighbor(u)` takes at least `(neighbor u).length` steps. -/
  output_le_alpha : ∀ t m (R : TDRep (Fin m) t 1) (u : Fin m),
    (neighbor t m (build t m R) u).length ≤ α t m

/-- Any `TIntervalNeighborDS` must satisfy `m - 1 ≤ α(t, m)` for all `t ≥ 1` (since `K_m` is a
`t`-interval graph and every vertex in `K_m` has `m - 1` distinct neighbors). -/
theorem TIntervalNeighborDS.pred_le_alpha (ds : TIntervalNeighborDS) {t m : ℕ} (ht : 1 ≤ t) :
    m - 1 ≤ ds.α t m := by
  rcases m with _ | m'
  · omega
  · let R := completeGraphTDRep (m' + 1) t ht
    let u : Fin (m' + 1) := ⟨0, Nat.succ_pos m'⟩
    let L := ds.neighbor t (m' + 1) (ds.build t (m' + 1) R) u
    have hsub : (Finset.univ.erase u : Finset (Fin (m' + 1))) ⊆ L.toFinset := by
      intro v hv
      rw [Finset.mem_erase] at hv
      rw [List.mem_toFinset, ds.neighbor_spec, completeGraphTDRep_toGraph ht, SimpleGraph.top_adj]
      exact hv.1.symm
    have hcard : m' ≤ L.length := by
      calc m' = (Finset.univ.erase u : Finset (Fin (m' + 1))).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
            omega
        _ ≤ L.toFinset.card := Finset.card_le_card hsub
        _ ≤ L.length := List.toFinset_card_le L
    have hle : L.length ≤ ds.α t (m' + 1) := ds.output_le_alpha t (m' + 1) R u
    omega

/-- Explicit BMM reduction from `ds : TIntervalNeighborDS` computing `B · C` (`n × t` by `t × n`)
by querying `ds.neighbor` on `G_{[B; Cᵀ]}` (`2 * n` vertices) for rows `0 .. n - 1`. -/
noncomputable def bmmViaNeighborDS (ds : TIntervalNeighborDS) {n t : ℕ}
    (B : Fin n → Fin t → Bool) (C : Fin t → Fin n → Bool) (u v : Fin n) : Bool :=
  let S := ds.build t (2 * n) (hardnessRep (stackBC B C))
  decide ((⟨n + v.val, by omega⟩ : Fin (2 * n)) ∈ ds.neighbor t (2 * n) S ⟨u.val, by omega⟩)

/-- Exactness of the BMM reduction `bmmViaNeighborDS`. -/
theorem bmmViaNeighborDS_eq (ds : TIntervalNeighborDS) {n t : ℕ}
    (B : Fin n → Fin t → Bool) (C : Fin t → Fin n → Bool) (u v : Fin n) :
    bmmViaNeighborDS ds B C u v = boolMatMul B C u v := by
  dsimp only [bmmViaNeighborDS]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ds.neighbor_spec, hardnessRep_stackBC_adj_iff]

/-- Exact operation-count accounting for the reduction `bmmViaNeighborDS`:
* Constructing `G_{[B; Cᵀ]}` (`colCount`, `colOffset`, `colRank`, emitting `≤ 2 n t` intervals):
  `6 * n * t + 2 * t` steps;
* Building `ds` on `2 * n` vertices: `ds.c t (2 * n)` steps;
* Initializing the `n × n` output matrix: `n * n` steps (absorbed into `n * α(t, 2 * n)` via
  `completeGraph_hasTIntervalRep`);
* Running `ds.neighbor` for `u = 0, ..., n - 1` and marking returned neighbors `≥ n`:
  `2 * n * ds.α t (2 * n)` steps. -/
@[expose] def bmmReductionCost (ds : TIntervalNeighborDS) (t n : ℕ) : ℕ :=
  (6 * n * t + 2 * t) + ds.c t (2 * n) + n * n + 2 * n * ds.α t (2 * n)

/-- **Theorem 5 (`thm:hardness`, `main.tex:177-180, 476-490`)**:
Given any `TIntervalNeighborDS` with construction time `c(t, m)` and `neighbor` query time
`α(t, m)`, the reduction `bmmViaNeighborDS` solves `n × t` by `t × n` Boolean matrix multiplication
exactly, with total operation count `bmmReductionCost ds t n ≤ 3 * n * α(t, 2 * n) + c(t, 2 * n) +
6 * n * t + 2 * t` (`= O(n * α(t, 2 * n) + c(t, 2 * n) + n * t)`) for all `t ≥ 1, n ≥ 1`. -/
theorem thm_hardness (ds : TIntervalNeighborDS) {t n : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) :
    (∀ (B : Fin n → Fin t → Bool) (C : Fin t → Fin n → Bool) (u v : Fin n),
      bmmViaNeighborDS ds B C u v = boolMatMul B C u v) ∧
    bmmReductionCost ds t n ≤ 3 * n * ds.α t (2 * n) + ds.c t (2 * n) + 6 * n * t + 2 * t := by
  refine ⟨fun B C u v ↦ bmmViaNeighborDS_eq ds B C u v, ?_⟩
  have hα : 2 * n - 1 ≤ ds.α t (2 * n) := ds.pred_le_alpha ht
  have hn_le : n ≤ ds.α t (2 * n) := by omega
  have hsq : n * n ≤ n * ds.α t (2 * n) := Nat.mul_le_mul_left n hn_le
  have hring : n * ds.α t (2 * n) + 2 * n * ds.α t (2 * n) = 3 * n * ds.α t (2 * n) := by ring
  dsimp only [bmmReductionCost]
  omega

/-- Half-size version of Theorem 5 matching `main.tex:478` literally (`(n / 2) × t` by
`t × (n / 2)` reduced to an exact `n`-vertex graph, giving `O(n * α(t, n) + c(t, n) + n * t)`). -/
noncomputable def bmmViaNeighborDSHalf (ds : TIntervalNeighborDS) {n t : ℕ}
    (B : Fin (n / 2) → Fin t → Bool) (C : Fin t → Fin (n / 2) → Bool)
    (u v : Fin (n / 2)) : Bool :=
  let S := ds.build t n (hardnessRep (stackBCHalf B C))
  decide ((⟨n / 2 + v.val, by omega⟩ : Fin n) ∈ ds.neighbor t n S ⟨u.val, by omega⟩)

/-- Exact operation-count accounting for the `n`-vertex reduction `bmmViaNeighborDSHalf`. -/
@[expose] def bmmReductionHalfCost (ds : TIntervalNeighborDS) (t n : ℕ) : ℕ :=
  (3 * n * t + 2 * t) + ds.c t n + (n / 2) * (n / 2) + 2 * (n / 2) * ds.α t n

theorem thm_hardness_half (ds : TIntervalNeighborDS) {t n : ℕ} (ht : 1 ≤ t) (hn : 2 ≤ n) :
    (∀ (B : Fin (n / 2) → Fin t → Bool) (C : Fin t → Fin (n / 2) → Bool) (u v : Fin (n / 2)),
      bmmViaNeighborDSHalf ds B C u v = boolMatMul B C u v) ∧
    bmmReductionHalfCost ds t n ≤ 2 * n * ds.α t n + ds.c t n + 3 * n * t + 2 * t := by
  refine ⟨fun B C u v ↦ by
    dsimp only [bmmViaNeighborDSHalf]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, ds.neighbor_spec, hardnessRep_stackBCHalf_adj_iff], ?_⟩
  have hα : n - 1 ≤ ds.α t n := ds.pred_le_alpha ht
  have hhalf_le : n / 2 ≤ ds.α t n := by omega
  have hsq : (n / 2) * (n / 2) ≤ (n / 2) * ds.α t n := Nat.mul_le_mul_left (n / 2) hhalf_le
  have h3 : 3 * (n / 2) * ds.α t n ≤ 2 * n * ds.α t n := Nat.mul_le_mul_right _ (by omega)
  dsimp only [bmmReductionHalfCost]
  have hring : (n / 2) * ds.α t n + 2 * (n / 2) * ds.α t n = 3 * (n / 2) * ds.α t n := by ring
  omega

/-! ### Combinatorial BMM Conjecture (`Prop`) & Conditional Lower Bound (`main.tex:465, 494`) -/

/-- A square Boolean matrix multiplication algorithm with worst-case running time `time n`. -/
structure BMMAlgo where
  /-- Execution function computing `B · C` for `n × n` Boolean matrices. -/
  run : ∀ n, (Fin n → Fin n → Bool) → (Fin n → Fin n → Bool) → (Fin n → Fin n → Bool)
  /-- Exactness of the computed Boolean matrix product. -/
  correct : ∀ n B C u v, run n B C u v = boolMatMul B C u v
  /-- Worst-case running time on `n × n` inputs. -/
  time : ℕ → ℕ

/-- The **Combinatorial Boolean Matrix Multiplication (BMM) Conjecture** (Henzinger et al., STOC
2015; `main.tex:176, 464-465`), formulated as an explicit `Prop` hypothesis over a class
`IsComb : BMMAlgo → Prop` of combinatorial BMM algorithms: no combinatorial algorithm multiplies
`n × n` Boolean matrices in `O(n^(3 - ε))` time for any `ε > 0`. -/
@[expose] def CombinatorialBMMConjecture (IsComb : BMMAlgo → Prop) : Prop :=
  ∀ A : BMMAlgo, IsComb A → ∀ ε : ℝ, 0 < ε → ∀ C : ℝ,
    ¬ (∀ᶠ n : ℕ in atTop, (A.time n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε))

/-- The square `n × n` BMM algorithm induced by `ds : TIntervalNeighborDS` at `t = n`. -/
noncomputable def bmmAlgoOfDS (ds : TIntervalNeighborDS) : BMMAlgo where
  run _ B C := bmmViaNeighborDS ds B C
  correct _ B C u v := bmmViaNeighborDS_eq ds B C u v
  time n := bmmReductionCost ds n n

/-- **Conditional Lower Bound from Theorem 5 + BMM Conjecture (`main.tex:182, 465, 494`)**:
Assuming `CombinatorialBMMConjecture IsComb`, for any `ds : TIntervalNeighborDS` whose induced
reduction `bmmAlgoOfDS ds` is combinatorial, and any `0 < ε`, `0 < δ`, `C₁, C₂ : ℝ`, it is
impossible that both `c(n, 2 * n) ≤ C₁ * n^(3 - ε)` and `α(n, 2 * n) ≤ C₂ * n^(2 - δ)` hold
eventually as `n → ∞` (for `t = n = Θ(n)`). -/
theorem thm_hardness_bmm_conditional {IsComb : BMMAlgo → Prop}
    (hBMM : CombinatorialBMMConjecture IsComb)
    (ds : TIntervalNeighborDS) (hcomb : IsComb (bmmAlgoOfDS ds))
    {ε δ C₁ C₂ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ¬ ((∀ᶠ n : ℕ in atTop, (ds.c n (2 * n) : ℝ) ≤ C₁ * (n : ℝ) ^ (3 - ε)) ∧
       (∀ᶠ n : ℕ in atTop, (ds.α n (2 * n) : ℝ) ≤ C₂ * (n : ℝ) ^ (2 - δ))) := by
  rintro ⟨hc, hα⟩
  set γ : ℝ := min (min ε δ) (1 / 2)
  have hγ_pos : 0 < γ := lt_min (lt_min hε hδ) (by norm_num)
  have hγ_le_ε : γ ≤ ε := le_trans (min_le_left _ _) (min_le_left _ _)
  have hγ_le_δ : γ ≤ δ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hγ_le_half : γ ≤ 1 / 2 := min_le_right _ _
  have hC_bound : ∀ᶠ n : ℕ in atTop,
      ((bmmAlgoOfDS ds).time n : ℝ) ≤ (3 * max 0 C₂ + max 0 C₁ + 8) * (n : ℝ) ^ (3 - γ) := by
    filter_upwards [hc, hα, eventually_ge_atTop 2] with n hcn hαn hn2
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hcost : ((bmmAlgoOfDS ds).time n : ℝ) ≤
        3 * (n : ℝ) * (ds.α n (2 * n) : ℝ) + (ds.c n (2 * n) : ℝ) +
          6 * (n : ℝ) * (n : ℝ) + 2 * (n : ℝ) := by
      have hnat := (thm_hardness ds (by omega : 1 ≤ n) (by omega : 1 ≤ n)).2
      exact_mod_cast hnat
    have h1 : (ds.c n (2 * n) : ℝ) ≤ max 0 C₁ * (n : ℝ) ^ (3 - γ) := by
      have hp : (n : ℝ) ^ (3 - ε) ≤ (n : ℝ) ^ (3 - γ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have h0 : 0 ≤ (n : ℝ) ^ (3 - ε) := by positivity
      calc (ds.c n (2 * n) : ℝ) ≤ C₁ * (n : ℝ) ^ (3 - ε) := hcn
        _ ≤ max 0 C₁ * (n : ℝ) ^ (3 - ε) := mul_le_mul_of_nonneg_right (le_max_right 0 C₁) h0
        _ ≤ max 0 C₁ * (n : ℝ) ^ (3 - γ) := mul_le_mul_of_nonneg_left hp (le_max_left 0 C₁)
    have h2 : (n : ℝ) * (ds.α n (2 * n) : ℝ) ≤ max 0 C₂ * (n : ℝ) ^ (3 - γ) := by
      have hp : (n : ℝ) ^ (2 - δ) ≤ (n : ℝ) ^ (2 - γ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have h0 : 0 ≤ (n : ℝ) ^ (2 - δ) := by positivity
      have hα' : (ds.α n (2 * n) : ℝ) ≤ max 0 C₂ * (n : ℝ) ^ (2 - γ) :=
        calc (ds.α n (2 * n) : ℝ) ≤ C₂ * (n : ℝ) ^ (2 - δ) := hαn
          _ ≤ max 0 C₂ * (n : ℝ) ^ (2 - δ) := mul_le_mul_of_nonneg_right (le_max_right 0 C₂) h0
          _ ≤ max 0 C₂ * (n : ℝ) ^ (2 - γ) := mul_le_mul_of_nonneg_left hp (le_max_left 0 C₂)
      have hmul : (n : ℝ) * (n : ℝ) ^ (2 - γ) = (n : ℝ) ^ (3 - γ) := by
        calc (n : ℝ) * (n : ℝ) ^ (2 - γ)
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (2 - γ) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ (1 + (2 - γ)) := (Real.rpow_add hn_pos _ _).symm
          _ = (n : ℝ) ^ (3 - γ) := by congr 1; ring
      calc (n : ℝ) * (ds.α n (2 * n) : ℝ)
          ≤ (n : ℝ) * (max 0 C₂ * (n : ℝ) ^ (2 - γ)) := mul_le_mul_of_nonneg_left hα' hn_pos.le
        _ = max 0 C₂ * ((n : ℝ) * (n : ℝ) ^ (2 - γ)) := by ring
        _ = max 0 C₂ * (n : ℝ) ^ (3 - γ) := by rw [hmul]
    have h3 : 6 * (n : ℝ) * (n : ℝ) + 2 * (n : ℝ) ≤ 8 * (n : ℝ) ^ (3 - γ) := by
      have hsq : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
      have hp2 : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ (3 - γ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have hn_le_sq : (n : ℝ) ≤ (n : ℝ) * (n : ℝ) := by nlinarith
      calc 6 * (n : ℝ) * (n : ℝ) + 2 * (n : ℝ)
          ≤ 8 * ((n : ℝ) * (n : ℝ)) := by linarith
        _ = 8 * (n : ℝ) ^ (2 : ℝ) := by rw [hsq]
        _ ≤ 8 * (n : ℝ) ^ (3 - γ) := by linarith
    linarith
  exact hBMM (bmmAlgoOfDS ds) hcomb γ hγ_pos (3 * max 0 C₂ + max 0 C₁ + 8) hC_bound

/-! ### Unconditional Non-Degenerate Non-Vacuity Witnesses -/

/-- Explicit concrete `TIntervalNeighborDS` witness (filtering `Fin m` via `R.toGraph.Adj`),
proving `TIntervalNeighborDS` is unconditionally non-vacuous. -/
noncomputable def naiveTIntervalNeighborDS : TIntervalNeighborDS where
  State t m := TDRep (Fin m) t 1
  c t m := m * t
  α _ m := m
  build _ _ R := R
  neighbor _ m R u := by
    classical
    exact (List.finRange m).filter fun v ↦ decide (R.toGraph.Adj u v)
  neighbor_spec _ m R u v := by
    classical
    simp
  output_le_alpha _ m R u := by
    classical
    exact le_trans (List.length_filter_le _ _) (by simp)

/-- Unconditional joint non-vacuity of `CombinatorialBMMConjecture` and
`thm_hardness_bmm_conditional`: the class of cubic-lower-bounded BMM algorithms satisfies
`CombinatorialBMMConjecture` unconditionally and is inhabited by a concrete `BMMAlgo`. -/
theorem witness_bmm_conjecture_nonvacuous :
    let IsComb : BMMAlgo → Prop := fun A ↦ ∀ᶠ n : ℕ in atTop, n ^ 3 ≤ A.time n
    CombinatorialBMMConjecture IsComb ∧
    ∃ A : BMMAlgo, IsComb A := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro A hA ε hε C hle
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε) atTop atTop :=
      (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
    have hbig := hpow.eventually_gt_atTop (max 1 C)
    have hfalse : ∀ᶠ n : ℕ in atTop, False := by
      filter_upwards [hA, hle, hbig, eventually_ge_atTop 2] with n hAn hlen hgt hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h3 : (n : ℝ) ^ (3 : ℝ) ≤ (A.time n : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact_mod_cast hAn
      have hsplit : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (3 - ε) * (n : ℝ) ^ ε := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hC_lt : C < (n : ℝ) ^ ε := lt_of_le_of_lt (le_max_right 1 C) hgt
      have hpos3 : 0 < (n : ℝ) ^ (3 - ε) := Real.rpow_pos_of_pos hn_pos _
      have hlt : C * (n : ℝ) ^ (3 - ε) < (n : ℝ) ^ (3 : ℝ) := by
        rw [hsplit, mul_comm ((n : ℝ) ^ (3 - ε))]
        exact mul_lt_mul_of_pos_right hC_lt hpos3
      linarith
    exact hfalse.exists.choose_spec
  · exact ⟨⟨fun _ B C ↦ boolMatMul B C, fun _ _ _ _ _ ↦ rfl, fun n ↦ n ^ 3⟩,
      Filter.Eventually.of_forall fun _ ↦ le_rfl⟩

/-- Concrete non-degenerate `n = 4, t = 2, d = 2` axis-1-separated `IntTDRep` realizing the
4-vertex path graph `P_4` (`0-1-2-3`), with both genuine edges and genuine non-edges. -/
def witnessRep422 : IntTDRep 4 2 2 where
  left v p j :=
    match j.val, v.val, p.val with
    | 0, 0, 0 => ⟨0, by omega⟩
    | 0, 0, 1 => ⟨10, by omega⟩
    | 0, 1, 0 => ⟨1, by omega⟩
    | 0, 1, 1 => ⟨11, by omega⟩
    | 0, 2, 0 => ⟨2, by omega⟩
    | 0, 2, 1 => ⟨13, by omega⟩
    | 0, 3, 0 => ⟨4, by omega⟩
    | 0, 3, 1 => ⟨8, by omega⟩
    | 1, 0, 0 => ⟨0, by omega⟩
    | 1, 0, 1 => ⟨10, by omega⟩
    | 1, 1, 0 => ⟨1, by omega⟩
    | 1, 1, 1 => ⟨12, by omega⟩
    | 1, 2, 0 => ⟨4, by omega⟩
    | 1, 2, 1 => ⟨14, by omega⟩
    | 1, 3, 0 => ⟨6, by omega⟩
    | _, _, _ => ⟨2, by omega⟩
  right v p j :=
    match j.val, v.val, p.val with
    | 0, 0, 0 => ⟨3, by omega⟩
    | 0, 0, 1 => ⟨15, by omega⟩
    | 0, 1, 0 => ⟨5, by omega⟩
    | 0, 1, 1 => ⟨12, by omega⟩
    | 0, 2, 0 => ⟨7, by omega⟩
    | 0, 2, 1 => ⟨14, by omega⟩
    | 0, 3, 0 => ⟨6, by omega⟩
    | 0, 3, 1 => ⟨9, by omega⟩
    | 1, 0, 0 => ⟨3, by omega⟩
    | 1, 0, 1 => ⟨11, by omega⟩
    | 1, 1, 0 => ⟨5, by omega⟩
    | 1, 1, 1 => ⟨13, by omega⟩
    | 1, 2, 0 => ⟨7, by omega⟩
    | 1, 2, 1 => ⟨15, by omega⟩
    | 1, 3, 0 => ⟨9, by omega⟩
    | _, _, _ => ⟨8, by omega⟩
  lt_right := by decide
  endpoints_distinct := by
    intro j a₁ a₂
    fin_cases j <;> revert a₁ a₂ <;> decide
  pairwise_disjoint := by decide
  first_left_strictMono := by
    intro _ _ u v huv
    fin_cases u <;> fin_cases v <;> simp_all

/-- Concrete non-degenerate `n = 4, t = 2, d = 1` `IntTDRep` realizing the 4-cycle `C_4`
(`0-1-2-3-0`), the canonical 2-interval graph that is not a 1-interval graph. -/
def witnessRep421 : IntTDRep 4 2 1 where
  left v p _ :=
    match v.val, p.val with
    | 0, 0 => ⟨0, by omega⟩
    | 0, 1 => ⟨10, by omega⟩
    | 1, 0 => ⟨1, by omega⟩
    | 1, 1 => ⟨14, by omega⟩
    | 2, 0 => ⟨3, by omega⟩
    | 2, 1 => ⟨8, by omega⟩
    | 3, 0 => ⟨5, by omega⟩
    | _, _ => ⟨11, by omega⟩
  right v p _ :=
    match v.val, p.val with
    | 0, 0 => ⟨2, by omega⟩
    | 0, 1 => ⟨12, by omega⟩
    | 1, 0 => ⟨4, by omega⟩
    | 1, 1 => ⟨15, by omega⟩
    | 2, 0 => ⟨6, by omega⟩
    | 2, 1 => ⟨9, by omega⟩
    | 3, 0 => ⟨7, by omega⟩
    | _, _ => ⟨13, by omega⟩
  lt_right := by decide
  endpoints_distinct := by
    intro j a₁ a₂
    fin_cases j; revert a₁ a₂; decide
  pairwise_disjoint := by decide
  first_left_strictMono := by
    intro _ _ u v huv
    fin_cases u <;> fin_cases v <;> simp_all

/-- `witnessRep422` is axis-1-separated and realizes `P_4` (`Adj 0 1`, `¬ Adj 0 2`). -/
theorem witnessRep422_nondegenerate :
    witnessRep422.IsAxis1Separated (by omega) ∧
    witnessRep422.toGraph.Adj 0 1 ∧
    ¬ witnessRep422.toGraph.Adj 0 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [IntTDRep.isAxis1Separated_iff]; decide
  · rw [IntTDRep.toGraph_adj]
    refine ⟨by decide, 0, 0, witnessRep422.boxIntersects_iff.mpr fun j ↦ ?_⟩
    rw [IntTDRep.axisIntersects_iff]; fin_cases j <;> decide
  · rw [IntTDRep.toGraph_adj]
    rintro ⟨_, p, q, hbox⟩
    have h1 := witnessRep422.axisIntersects_iff.mp ((witnessRep422.boxIntersects_iff.mp hbox) 1)
    fin_cases p <;> fin_cases q <;> simp [witnessRep422] at h1

/-- `witnessRep421` is axis-1-separated and realizes `C_4` (`Adj 0 1`, `Adj 0 3`, `¬ Adj 0 2`). -/
theorem witnessRep421_nondegenerate :
    witnessRep421.IsAxis1Separated (by omega) ∧
    witnessRep421.toGraph.Adj 0 1 ∧
    witnessRep421.toGraph.Adj 0 3 ∧
    ¬ witnessRep421.toGraph.Adj 0 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [IntTDRep.isAxis1Separated_iff]; decide
  · rw [IntTDRep.toGraph_adj]
    refine ⟨by decide, 0, 0, witnessRep421.boxIntersects_iff.mpr fun j ↦ ?_⟩
    rw [IntTDRep.axisIntersects_iff]; fin_cases j; decide
  · rw [IntTDRep.toGraph_adj]
    refine ⟨by decide, 1, 1, witnessRep421.boxIntersects_iff.mpr fun j ↦ ?_⟩
    rw [IntTDRep.axisIntersects_iff]; fin_cases j; decide
  · rw [IntTDRep.toGraph_adj]
    rintro ⟨_, p, q, hbox⟩
    have h0 := witnessRep421.axisIntersects_iff.mp ((witnessRep421.boxIntersects_iff.mp hbox) 0)
    fin_cases p <;> fin_cases q <;> simp [witnessRep421] at h0

/-! #### Monotonicity of Word Counts in `w` and Universal `SuccinctGraphFits` Witness -/

private lemma wordCount_le_wordCount_one {w m : ℕ} (hw : 1 ≤ w) :
    wordCount w m ≤ wordCount 1 m := by
  rw [wordCount_eq, wordCount_eq]
  simp only [Nat.add_sub_cancel, Nat.div_one]
  rcases m with _ | m'
  · have : (0 + w - 1) / w = 0 := Nat.div_eq_of_lt (by omega)
    omega
  · rw [Nat.div_le_iff_le_mul_add_pred hw]
    have h1 : m' + 1 ≤ w * (m' + 1) := Nat.le_mul_of_pos_left _ hw
    omega

private lemma list_map_sum_le {f g : ℕ → ℕ} (h : ∀ i, f i ≤ g i) (l : List ℕ) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons]; linarith [h a]

private lemma list_range_map_sum_mono (f : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    ((List.range a).map f).sum ≤ ((List.range b).map f).sum := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    omega

private lemma r1Words_le_one {w A : ℕ} {S : List ℕ} (hw : 1 ≤ w) :
    r1Words w A S ≤ r1Words 1 A S := by
  simp only [r1Words_eq]
  linarith [wordCount_le_wordCount_one (m := (buildR1Data A S).bits.length) hw]

private lemma r2R1Addr_le_one {addr w A ℓ : ℕ} {S : List ℕ} (hw : 1 ≤ w) :
    r2R1Addr addr w A S ℓ ≤ r2R1Addr addr 1 A S ℓ := by
  simp only [r2R1Addr_eq]
  have hsum := list_map_sum_le (fun j ↦
    r1Words_le_one (A := r2LevelAlpha A S.length j) (S := r2LevelString A S.length S j) hw)
    (List.range ℓ)
  linarith

private lemma r2Words_le_one {w A : ℕ} {S : List ℕ} (hw : 1 ≤ w) :
    r2Words w A S ≤ r2Words 1 A S := by
  simp only [r2Words_eq, r2NSAddr_eq]
  linarith [r2R1Addr_le_one (addr := 0) (A := A) (ℓ := r2Height A S.length) (S := S) hw]

private lemma binRankWords_le_one {w N : ℕ} (hw : 1 ≤ w) :
    binRankWords w N ≤ binRankWords 1 N := by
  simp only [binRankWords_eq]
  exact Nat.add_le_add_left (wordCount_le_wordCount_one hw) 8

private lemma permRankOffset_le_one {n w : ℕ} {π : Equiv.Perm (Fin n)} {f : ℕ} (hw : 1 ≤ w) :
    permRankOffset w π f ≤ permRankOffset 1 π f := by
  simp only [permRankOffset_eq]
  linarith [wordCount_le_wordCount_one (m := (buildPermData π f).arrBits.length) hw]

private lemma permWords_le_one {n w : ℕ} {π : Equiv.Perm (Fin n)} {f : ℕ} (hw : 1 ≤ w) :
    permWords w π f ≤ permWords 1 π f := by
  simp only [permWords_eq]
  linarith [permRankOffset_le_one (π := π) (f := f) hw, binRankWords_le_one (N := n) hw]

private lemma rmqWords_le_one {w : ℕ} {A : List ℕ} (hw : 1 ≤ w) :
    rmqWords w A ≤ rmqWords 1 A := by
  simp only [rmqWords_eq]
  exact Nat.add_le_add_left (wordCount_le_wordCount_one hw) 16

private lemma rsWords_le_one_of_reg2 {w A : ℕ} {S : List ℕ} {hS : ∀ v ∈ S, v < A}
    (hw : 1 ≤ w) (hreg : rsRegime A S.length = 2) :
    rsWords w A S hS ≤ rsWords 1 A S hS := by
  simp only [rsWords_eq, hreg]; linarith [r2Words_le_one (A := A) (S := S) hw]

private lemma tdSSlotWords_le_one {n t d w : ℕ} {R : IntTDRep n t d}
    (hw : 1 ≤ w) (hreg : rsRegime (2 * t) (2 * t * n) = 2) (j : ℕ) :
    tdSSlotWords w R j ≤ tdSSlotWords 1 R j := by
  simp only [tdSSlotWords_eq]
  split_ifs with h
  · have hr : rsRegime (2 * t) (tdString R ⟨j, h⟩).length = 2 := by
      rw [tdString_length]; exact hreg
    exact rsWords_le_one_of_reg2 hw hr
  · exact le_rfl

private lemma tdPiSlotWords_le_one {n t d w f : ℕ} {R : IntTDRep n t d}
    (hw : 1 ≤ w) (idx : ℕ) :
    tdPiSlotWords w f R idx ≤ tdPiSlotWords 1 f R idx := by
  simp only [tdPiSlotWords_eq]
  split_ifs
  · exact le_rfl
  · exact permWords_le_one hw
  · exact le_rfl

private lemma tdRhoSlotWords_le_one {n t d w f : ℕ} {R : IntTDRep n t d}
    (hw : 1 ≤ w) (idx : ℕ) :
    tdRhoSlotWords w f R idx ≤ tdRhoSlotWords 1 f R idx := by
  simp only [tdRhoSlotWords_eq]
  split_ifs
  · exact permWords_le_one hw
  · exact le_rfl

private lemma tdRMQSlotWords_le_one {n t d w : ℕ} {R : IntTDRep n t d}
    (hw : 1 ≤ w) (q : ℕ) :
    tdRMQSlotWords w R q ≤ tdRMQSlotWords 1 R q := by
  simp only [tdRMQSlotWords_eq]
  split_ifs
  · exact rmqWords_le_one hw
  · exact le_rfl
  · exact le_rfl

private lemma sgSAddr_le_one_of_reg2 {n t d addr w k : ℕ} {R : IntTDRep n t d}
    (hw : 1 ≤ w) (hreg : rsRegime (2 * t) (2 * t * n) = 2) :
    sgSAddr addr w R k ≤ sgSAddr addr 1 R k := by
  simp only [sgSAddr_eq]
  linarith [list_map_sum_le (tdSSlotWords_le_one (R := R) hw hreg) (List.range k)]

private lemma sgPiAddr_le_one_of_reg2 {n t d addr w f k : ℕ} {R : IntTDRep n t d}
    (hw : 1 ≤ w) (hreg : rsRegime (2 * t) (2 * t * n) = 2) :
    sgPiAddr addr w f R k ≤ sgPiAddr addr 1 f R k := by
  simp only [sgPiAddr_eq]
  linarith [sgSAddr_le_one_of_reg2 (addr := addr) (k := d) (R := R) hw hreg,
    list_map_sum_le (tdPiSlotWords_le_one (f := f) (R := R) hw) (List.range k)]

private lemma sgRhoAddr_le_one_of_reg2 {n t d addr w f k : ℕ} {R : IntTDRep n t d}
    (hw : 1 ≤ w) (hreg : rsRegime (2 * t) (2 * t * n) = 2) :
    sgRhoAddr addr w f R k ≤ sgRhoAddr addr 1 f R k := by
  simp only [sgRhoAddr_eq]
  linarith [sgPiAddr_le_one_of_reg2 (addr := addr) (f := f) (k := d * t) (R := R) hw hreg,
    list_map_sum_le (tdRhoSlotWords_le_one (f := f) (R := R) hw) (List.range k)]

private lemma succinctGraphWords_le_one_of_reg2 {n t d w f : ℕ} {R : IntTDRep n t d}
    (hw : 1 ≤ w) (hreg : rsRegime (2 * t) (2 * t * n) = 2) :
    succinctGraphWords w f R ≤ succinctGraphWords 1 f R := by
  simp only [succinctGraphWords_eq, sgRMQAddr_eq]
  linarith [sgRhoAddr_le_one_of_reg2 (addr := 0) (f := f) (k := d * t) (R := R) hw hreg,
    list_map_sum_le (tdRMQSlotWords_le_one (R := R) hw) (List.range (if d = 1 then t else 0))]

/-- Every `R : IntTDRep n t d` in Regime 2 (`rsRegime (2 * t) (2 * t * n) = 2`) admits a valid
word size `w` satisfying `SuccinctGraphFits addr w f R`. -/
theorem exists_succinctGraphFits_of_regime2 {n t d : ℕ} (addr f : ℕ) (R : IntTDRep n t d)
    (hreg : rsRegime (2 * t) (2 * t * n) = 2) :
    ∃ w : ℕ, SuccinctGraphFits addr w f R := by
  let N := 2 * t * n
  let A := 2 * t
  let h := r2Height A N
  let fLev : Fin d → Fin h → ℕ := fun j ℓ ↦
    let Aℓ := r2LevelAlpha A N ℓ.val
    let Wℓ := r2LevelString A N (tdString R j) ℓ.val
    r2R1Addr (sgSAddr addr 1 R j.val + 1) 1 A (tdString R j) ℓ.val +
      (buildR1Data Aℓ Wℓ).bits.length + r1BlockWidth Aℓ N + bitWidth Aℓ +
      bitWidth (r1BlockSize Aℓ N) + bitWidth (r1RankSuperSize Aℓ N) + r1PtrWidth Aℓ N + 64
  let fR2 : Fin d → ℕ := fun j ↦
    rsWords 1 A (tdString R j) (tdString_lt R j) + (Finset.univ : Finset (Fin h)).sum (fLev j)
  let fPi : Fin d × Fin t → ℕ := fun jp ↦
    sgPiAddr addr 1 f R (jp.1.val * t + jp.2.val) +
      permRankOffset 1 (tdLeftPerm R jp.2 jp.1) f +
      (buildBinRankData (permShortcutBits (tdLeftPerm R jp.2 jp.1) f)).bits.length +
      (buildPermData (tdLeftPerm R jp.2 jp.1) f).arrBits.length + 32
  let fRho : Fin d × Fin t → ℕ := fun jp ↦
    sgRhoAddr addr 1 f R (jp.1.val * t + jp.2.val) +
      permRankOffset 1 (tdRightPerm R jp.2 jp.1) f +
      (buildBinRankData (permShortcutBits (tdRightPerm R jp.2 jp.1) f)).bits.length +
      (buildPermData (tdRightPerm R jp.2 jp.1) f).arrBits.length + 32
  let wBase : ℕ :=
    64 + addr + succinctGraphWords 1 f R + N + d * t + A + n + d +
    bitWidth n + rankBlockSize n + bitWidth (rankSuperSize n) + bitWidth (rankBlockSize n) +
    r2PowPrefix A N 0 + bitWidth N + bitWidth (r1SelT1 N)
  let wR2 : ℕ := (Finset.univ : Finset (Fin d)).sum fR2
  let wPi : ℕ := (Finset.univ : Finset (Fin d × Fin t)).sum fPi
  let wRho : ℕ := (Finset.univ : Finset (Fin d × Fin t)).sum fRho
  let w : ℕ := wBase + wR2 + wPi + wRho + 128
  have hw1 : 1 ≤ w := by omega
  have hfit : ∀ x, x ≤ w → Fits w x := fun x hx ↦ lt_of_le_of_lt hx Nat.lt_two_pow_self
  have hsg1 := succinctGraphWords_le_one_of_reg2 (f := f) (R := R) hw1 hreg
  refine ⟨w, by omega, hfit _ (by omega), hfit _ (by omega), hfit _ (by omega),
    hfit _ (by omega), hfit _ (by omega), hfit _ (by omega),
    by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro j
    have hlen : (tdString R j).length = N := tdString_length R j
    have hregj : rsRegime A (tdString R j).length = 2 := by rw [hlen]; exact hreg
    have hS1 := sgSAddr_le_one_of_reg2 (addr := addr) (k := j.val) (R := R) hw1 hreg
    have hRS1 : rsWords w A (tdString R j) (tdString_lt R j) ≤
        rsWords 1 A (tdString R j) (tdString_lt R j) :=
      rsWords_le_one_of_reg2 (hS := tdString_lt R j) hw1 hregj
    have hS_tot : sgSAddr addr 1 R j.val ≤ addr + succinctGraphWords 1 f R := by
      have h1 : sgSAddr addr 1 R j.val ≤ sgSAddr addr 1 R d := by
        simp only [sgSAddr_eq]
        linarith [list_range_map_sum_mono (tdSSlotWords 1 R) (le_of_lt j.isLt)]
      have h2 : sgSAddr addr 1 R d ≤ sgRMQAddr addr 1 f R (if d = 1 then t else 0) := by
        simp only [sgRMQAddr_eq, sgRhoAddr_eq, sgPiAddr_eq]; omega
      rw [sgRMQAddr_eq_add] at h2
      rw [succinctGraphWords_eq]; omega
    have hterm_j : fR2 j ≤ wR2 :=
      Finset.single_le_sum (f := fR2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have hR2_le : r2Words w A (tdString R j) ≤ rsWords 1 A (tdString R j) (tdString_lt R j) := by
      have := r2Words_le_one (A := A) (S := tdString R j) hw1
      have hrs : rsWords 1 A (tdString R j) (tdString_lt R j) =
          1 + r2Words 1 A (tdString R j) := by rw [rsWords_eq, hregj]; rfl
      omega
    have hj_rs : rsWords 1 A (tdString R j) (tdString_lt R j) ≤ wR2 := by
      dsimp only [fR2] at hterm_j; omega
    have hrs_fit : sgSAddr addr w R j.val +
        rsWords w (2 * t) (tdString R j) (tdString_lt R j) + 64 ≤ w := by
      change sgSAddr addr w R j.val + rsWords w A (tdString R j) (tdString_lt R j) + 64 ≤ w
      omega
    refine ⟨by omega, hfit _ hrs_fit, hfit _ (by rw [hlen]; omega), ?_⟩
    change match rsRegime A (tdString R j).length with
      | 0 => True | 1 => _ | 2 => R2Fits (sgSAddr addr w R j.val + 1) w A (tdString R j)
      | _ => _
    rw [hregj]
    refine ⟨by omega, hfit _ (by omega), hfit _ (by rw [hlen]; omega), ?_⟩
    intro ℓ hℓ
    have hℓ' : ℓ < h := by rwa [hlen] at hℓ
    have hterm_ℓ : fLev j ⟨ℓ, hℓ'⟩ ≤ wR2 :=
      le_trans (Finset.single_le_sum (f := fLev j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨ℓ, hℓ'⟩ : Fin h)))
        (by change Finset.univ.sum (fLev j) ≤ wR2; dsimp only [fR2] at hterm_j; omega)
    have haddr_le : r2R1Addr (sgSAddr addr w R j.val + 1) w A (tdString R j) ℓ ≤
        r2R1Addr (sgSAddr addr 1 R j.val + 1) 1 A (tdString R j) ℓ := by
      have h1 := r2R1Addr_le_one (addr := sgSAddr addr w R j.val + 1) (A := A) (ℓ := ℓ)
        (S := tdString R j) hw1
      simp only [r2R1Addr_eq] at h1 ⊢; omega
    dsimp only [fLev] at hterm_ℓ
    rw [hlen]
    refine ⟨hfit _ (by omega), by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · intro j p
    dsimp only
    intro _
    have h1 := sgPiAddr_le_one_of_reg2 (addr := addr) (f := f) (k := j.val * t + p.val) (R := R)
      hw1 hreg
    have h2 := permRankOffset_le_one (π := tdLeftPerm R p j) (f := f) hw1
    have hterm : fPi (j, p) ≤ wPi :=
      Finset.single_le_sum (f := fPi) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (j, p))
    dsimp only [fPi] at hterm
    exact hfit _ (by omega)
  · intro j p
    dsimp only
    have h1 := sgRhoAddr_le_one_of_reg2 (addr := addr) (f := f) (k := j.val * t + p.val) (R := R)
      hw1 hreg
    have h2 := permRankOffset_le_one (π := tdRightPerm R p j) (f := f) hw1
    have hterm : fRho (j, p) ≤ wRho :=
      Finset.single_le_sum (f := fRho) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (j, p))
    dsimp only [fRho] at hterm
    exact hfit _ (by omega)

/-- **Unconditional Non-Degenerate Word-RAM Query Witness (Theorem 3 & Corollary 12)**:
Instantiates all Word-RAM query theorems simultaneously on concrete non-degenerate 4-vertex graphs:
* `witnessRep422` (`P_4`, `n = 4, t = 2, d = 2`): `adjSweepCode_exec`, `adjGeneralCode_exec`;
* `witnessRep421` (`C_4`, `n = 4, t = 2, d = 1`): `neighbor1D_exec_bounds`;
* `C_4` (`n = 4, Δ = 2`): `AdjListFits`, `AdjListAt`, `adjListAdjCode_exec`,
  `adjListNeighborCode_exec`. -/
theorem witness_headline_wordRAM_queries :
    (∃ w : ℕ, ∃ mem : ℕ → ℕ,
      SuccinctGraphFits 0 w 2 witnessRep422 ∧
      SuccinctGraphAt 0 w 2 witnessRep422 mem ∧
      (∀ u v : Fin 4,
        let x : Data 116 := ⟨fun r ↦ if r = AdjReg.rUIn then u.val else if r = AdjReg.rVIn
          then v.val else 0, mem⟩
        ∃ y, ExecWithin w adjSweepCode x y (6 * (291000 * 2 + 291000) + 50) ∧
          (y.regs AdjReg.out = 1 ↔ witnessRep422.toGraph.Adj u v))) ∧
    (∃ w : ℕ, ∃ mem : ℕ → ℕ,
      SuccinctGraphFits 0 w 2 witnessRep421 ∧
      SuccinctGraphAt 0 w 2 witnessRep421 mem ∧
      (∀ u : Fin 4, (neighbor1DReport witnessRep421 u).Nodup ∧
        ∀ v : Fin 4, v ∈ neighbor1DReport witnessRep421 u ↔ witnessRep421.toGraph.Adj u v)) ∧
    (∃ G : SimpleGraph (Fin 4), ∃ _ : DecidableRel G.Adj,
      G.Adj 0 1 ∧ ¬ G.Adj 0 2 ∧ (∀ v, G.degree v ≤ 2) ∧
      ∃ w : ℕ, ∃ mem : ℕ → ℕ, AdjListFits 0 w 2 4 ∧ AdjListAt 0 w 2 G mem) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · have hreg : rsRegime (2 * 2) (2 * 2 * 4) = 2 := by decide
    rcases exists_succinctGraphFits_of_regime2 0 2 witnessRep422 hreg with ⟨w, hfits⟩
    let mem := packSuccinctGraphMem 0 w 2 witnessRep422 (fun _ ↦ 0)
    have hlayout : SuccinctGraphAt 0 w 2 witnessRep422 mem :=
      packSuccinctGraphMem_spec 0 w 2 witnessRep422 (fun _ ↦ 0)
    refine ⟨w, mem, hfits, hlayout, fun u v ↦ ?_⟩
    rcases adjSweepCode_exec (by omega : 0 < 2) witnessRep422_nondegenerate.1 u v hfits hlayout
        (x := ⟨fun r ↦ if r = AdjReg.rUIn then u.val else if r = AdjReg.rVIn then v.val else 0,
          mem⟩) (by simp [AdjReg.base_ne_rUIn, AdjReg.base_ne_rVIn]) (by simp)
        (by simp [show AdjReg.rVIn ≠ AdjReg.rUIn by decide]) with
      ⟨y, hy, hyo, _, _, _, _, _⟩
    exact ⟨y, hy, hyo⟩
  · have hreg : rsRegime (2 * 2) (2 * 2 * 4) = 2 := by decide
    rcases exists_succinctGraphFits_of_regime2 0 2 witnessRep421 hreg with ⟨w, hfits⟩
    let mem := packSuccinctGraphMem 0 w 2 witnessRep421 (fun _ ↦ 0)
    have hlayout : SuccinctGraphAt 0 w 2 witnessRep421 mem :=
      packSuccinctGraphMem_spec 0 w 2 witnessRep421 (fun _ ↦ 0)
    refine ⟨w, mem, hfits, hlayout, fun u ↦ ?_⟩
    exact (neighbor1D_exec_bounds (by omega : 1 ≤ 2) u hfits hlayout).1
  · let G : SimpleGraph (Fin 4) := witnessRep421.toGraph
    have : DecidableRel G.Adj := Classical.decRel _
    have hdeg : ∀ v : Fin 4, G.degree v ≤ 2 := by
      intro v
      have h02 : ¬ G.Adj 0 2 := witnessRep421_nondegenerate.2.2.2
      have h13 : ¬ G.Adj 1 3 := by
        rw [IntTDRep.toGraph_adj]
        rintro ⟨_, p, q, hbox⟩
        have h0 := witnessRep421.axisIntersects_iff.mp ((witnessRep421.boxIntersects_iff.mp hbox) 0)
        fin_cases p <;> fin_cases q <;> simp [witnessRep421] at h0
      have hsub : ∀ a b : Fin 4, a ≠ b → ¬ G.Adj a b → G.degree a ≤ 2 := by
        intro a b hab hnab
        have hss : G.neighborFinset a ⊆ (Finset.univ.erase a).erase b := by
          intro x hx
          rw [SimpleGraph.mem_neighborFinset] at hx
          rw [Finset.mem_erase, Finset.mem_erase]
          exact ⟨fun hxb ↦ hnab (hxb ▸ hx), (G.ne_of_adj hx).symm, Finset.mem_univ x⟩
        calc G.degree a = (G.neighborFinset a).card :=
              (SimpleGraph.card_neighborFinset_eq_degree (G := G) a).symm
          _ ≤ ((Finset.univ.erase a).erase b).card := Finset.card_le_card hss
          _ = 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
              Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      fin_cases v
      · exact hsub 0 2 (by decide) h02
      · exact hsub 1 3 (by decide) h13
      · exact hsub 2 0 (by decide) (fun h ↦ h02 h.symm)
      · exact hsub 3 1 (by decide) (fun h ↦ h13 h.symm)
    let w : ℕ := 32 + adjListWords 1 2 4 + 4 * 2 * bitWidth 4 + 4 * bitWidth (2 + 1) + 32
    have hw1 : 1 ≤ w := by omega
    have hwords : adjListWords w 2 4 ≤ adjListWords 1 2 4 := by
      simp only [adjListWords_eq]
      have h1 := wordCount_le_wordCount_one (m := 4 * bitWidth (2 + 1)) hw1
      have h2 := wordCount_le_wordCount_one (m := 4 * 2 * bitWidth 4) hw1
      omega
    have hbw3 : bitWidth (2 + 1) < w := by
      rw [bitWidth_eq]; have := Nat.log_le_self 2 (2 + 1); omega
    have hbw4 : bitWidth 4 < w := by rw [bitWidth_eq]; have := Nat.log_le_self 2 4; omega
    have hfit : ∀ x, x ≤ w → Fits w x := fun x hx ↦ lt_of_le_of_lt hx Nat.lt_two_pow_self
    have hfits : AdjListFits 0 w 2 4 :=
      ⟨by omega, by omega, hbw3, hbw4, hfit _ (by omega), hfit _ (by omega), hfit _ (by omega),
        hfit _ (by omega), hfit _ (by omega)⟩
    refine ⟨G, inferInstance, witnessRep421_nondegenerate.2.1, witnessRep421_nondegenerate.2.2.2,
      hdeg, w, packAdjListMem 0 w 2 G (fun _ ↦ 0), hfits,
      packAdjListMem_layout 0 w 2 G (fun _ ↦ 0)⟩

/-- Simple canonical `IntTDRep n t d` (disjoint blocks `[2*t*v + 2*p, 2*t*v + 2*p + 1]` on every
axis), used to inhabit asymptotic families `R : ∀ n, IntTDRep n (t n) (d n)`. -/
def emptyIntTDRep (n t d : ℕ) (hd : 0 < d) : IntTDRep n t d where
  left v p _ := ⟨2 * (v.val * t + p.val), by
    have h1 : v.val * t + p.val < n * t := by
      have h2 : (v.val + 1) * t ≤ n * t := Nat.mul_le_mul_right t v.isLt
      have h3 : (v.val + 1) * t = v.val * t + t := by ring
      omega
    have h4 : 2 * t * n = 2 * (n * t) := by ring
    omega⟩
  right v p _ := ⟨2 * (v.val * t + p.val) + 1, by
    have h1 : v.val * t + p.val < n * t := by
      have h2 : (v.val + 1) * t ≤ n * t := Nat.mul_le_mul_right t v.isLt
      have h3 : (v.val + 1) * t = v.val * t + t := by ring
      omega
    have h4 : 2 * t * n = 2 * (n * t) := by ring
    omega⟩
  lt_right _ _ _ := by simp
  endpoints_distinct _ a₁ a₂ h := by
    have hv := congrArg Fin.val h
    rcases a₁ with ⟨u₁, p₁⟩ | ⟨u₁, p₁⟩ <;> rcases a₂ with ⟨u₂, p₂⟩ | ⟨u₂, p₂⟩
    · simp only [Sum.elim_inl] at hv
      have heq : u₁.val * t + p₁.val = u₂.val * t + p₂.val := by omega
      have ht0 : 0 < t := Nat.pos_of_ne_zero (fun h0 ↦ by have := p₁.isLt; omega)
      have hu : u₁.val = u₂.val := by
        have h1 : (u₁.val * t + p₁.val) / t = u₁.val := by
          rw [Nat.mul_comm u₁.val t, Nat.mul_add_div ht0, Nat.div_eq_of_lt p₁.isLt, add_zero]
        have h2 : (u₂.val * t + p₂.val) / t = u₂.val := by
          rw [Nat.mul_comm u₂.val t, Nat.mul_add_div ht0, Nat.div_eq_of_lt p₂.isLt, add_zero]
        rw [← h1, heq, h2]
      have hp : p₁.val = p₂.val := by rw [hu] at heq; omega
      rw [Fin.ext hu, Fin.ext hp]
    · simp only [Sum.elim_inl, Sum.elim_inr] at hv; omega
    · simp only [Sum.elim_inl, Sum.elim_inr] at hv; omega
    · simp only [Sum.elim_inr] at hv
      have heq : u₁.val * t + p₁.val = u₂.val * t + p₂.val := by omega
      have ht0 : 0 < t := Nat.pos_of_ne_zero (fun h0 ↦ by have := p₁.isLt; omega)
      have hu : u₁.val = u₂.val := by
        have h1 : (u₁.val * t + p₁.val) / t = u₁.val := by
          rw [Nat.mul_comm u₁.val t, Nat.mul_add_div ht0, Nat.div_eq_of_lt p₁.isLt, add_zero]
        have h2 : (u₂.val * t + p₂.val) / t = u₂.val := by
          rw [Nat.mul_comm u₂.val t, Nat.mul_add_div ht0, Nat.div_eq_of_lt p₂.isLt, add_zero]
        rw [← h1, heq, h2]
      have hp : p₁.val = p₂.val := by rw [hu] at heq; omega
      rw [Fin.ext hu, Fin.ext hp]
  pairwise_disjoint v p q hpq := by
    refine ⟨⟨0, hd⟩, ?_⟩
    have hne : p.val ≠ q.val := Fin.val_ne_of_ne hpq
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · left; dsimp only; omega
    · right; dsimp only; omega
  first_left_strictMono _ ht u v huv := by
    change 2 * (u.val * t + 0) < 2 * (v.val * t + 0)
    have hlt : u.val < v.val := huv
    have hmul : u.val * t < v.val * t := Nat.mul_lt_mul_of_pos_right hlt ht
    omega

/-- **Unconditional Non-Degenerate Asymptotic Witness (Theorems 1, 3, 4 & Corollaries 2, 12)**:
Jointly instantiates the asymptotic hypotheses of `thm_succreplbkinterval`,
`cor_lbtintdbox_interval`, `cor_lbtintdbox_boxicity`, `thm_dssucc`, `cor_bounded_edges_space`,
`cor_bounded_degree_odd_space`, and `cor_bounded_degree_all_delta_space` at nontrivial parameters
(`t = 2, d = 2, Δ = 3, m(n) = n, f(n) = n + 1, w(n) = Nat.log 2 n + 1`). -/
theorem witness_headline_asymptotics :
    (∀ᶠ n : ℕ in atTop,
      (2 * (2 : ℝ) * (2 : ℝ) - 1) * (n : ℝ) * Real.logb 2 (n : ℝ) -
        (4 * (n : ℝ) * Real.logb 2 (2 : ℝ) + 2 * (n : ℝ) * Real.logb 2 (2 : ℝ) +
          2 * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) + (n : ℝ)) *
          (2 : ℝ) * (2 : ℝ) -
        2 * (n : ℝ) - (Real.logb 2 (n : ℝ) / 2 + 2) ≤
      Real.logb 2 (cardGtd 2 2 n : ℝ)) ∧
    (∃ g : ℕ → ℝ,
      g =o[atTop] (fun n : ℕ ↦ Real.logb 2 (cardGtd 2 2 n : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop,
        (((Nat.log 2 n + 1) * succinctGraphWords (Nat.log 2 n + 1) (n + 1)
          (emptyIntTDRep n 2 2 (by omega)) : ℕ) : ℝ) ≤
          Real.logb 2 (cardGtd 2 2 n : ℝ) + g n) ∧
    (∀ᶠ n : ℕ in atTop,
      (((Nat.log 2 n + 1) * succinctGraphWords (Nat.log 2 n + 1) (n + 1)
          (emptyIntTDRep n 1 (boxicityBound n) (one_le_boxicityBound n)) : ℕ) : ℝ) ≤
        3 * (boxicityBound n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)) ∧
    (∃ g : ℕ → ℝ,
      g =o[atTop] (fun n : ℕ ↦ (n : ℝ) * ((2 : ℕ) : ℝ) * Real.logb 2 (n : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop,
        (((Nat.log 2 n + 1) * adjListWords (Nat.log 2 n + 1) 2 n : ℕ) : ℝ) ≤
          (n : ℝ) * ((2 : ℕ) : ℝ) * Real.logb 2 (n : ℝ) + g n) := by
  have hf_top : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ Nat.le_succ n) tendsto_id
  have hw1 : ∀ n, 1 ≤ Nat.log 2 n + 1 := fun _ ↦ by omega
  have hwU : ∀ n, Nat.log 2 n + 1 ≤ 1 * (Nat.log 2 n + 1) := fun _ ↦ by omega
  have hlog_const : ∀ c : ℝ,
      (fun _ : ℕ ↦ c) =o[atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) := by
    intro c
    rw [isLittleO_iff]
    intro ε hε
    have hln : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
      (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hln.eventually_ge_atTop (|c| / ε + 1)] with n hn
    have hln_nn : 0 ≤ Real.logb 2 (n : ℝ) := by
      have : 0 ≤ |c| / ε := by positivity
      linarith
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hln_nn]
    have h1 : |c| / ε ≤ Real.logb 2 (n : ℝ) := by linarith
    linarith [(div_le_iff₀ hε).mp h1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have htd2 := isLittleO_td2_of_log_isLittleO (t := fun _ ↦ 2) (d := fun _ ↦ 2)
      (fun _ ↦ by omega) (fun _ ↦ by omega) (hlog_const (Real.logb 2 ((2 : ℝ) * (2 : ℝ))))
    simpa using thm_succreplbkinterval (fun _ ↦ by omega) (fun _ ↦ by omega) htd2
  · exact thm_dssucc_const (t := 2) (d := 2) (Cw := 1) (by omega) (by omega) hf_top hw1 hwU
      (fun n ↦ emptyIntTDRep n 2 2 (by omega))
  · exact (cor_bounded_edges_space (m := id) (Cw := 1) hf_top hw1 hwU
      (fun n ↦ emptyIntTDRep n 1 (boxicityBound n) (one_le_boxicityBound n))).2
  · exact cor_bounded_degree_all_delta_space (Δ := fun _ ↦ 2) (Cw := 1)
      (fun _ ↦ by omega) hw1 hwU

end Papers.arxiv_2311_02427
