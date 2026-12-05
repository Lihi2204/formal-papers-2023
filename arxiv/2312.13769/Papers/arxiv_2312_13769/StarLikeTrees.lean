module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Turau, "Counting Problems in Trees,
   with Applications to Fixed Points of Cellular Automata", arXiv:2312.13769,
   https://arxiv.org/abs/2312.13769. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2312_13769.Constituents
public import Papers.arxiv_2312_13769.TreeDP

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Star-Like Trees, Binomial-Sum Helpers, and Lemma `lem:star`

Formalization of:
* `spiderBinomSum` and its Pascal/Fibonacci domination inequalities (`spiderBinomSum_le_fib`,
  `spiderBinomSum_pred_add_pred_pred_le`).
* Unified arm-decomposition formula `card_eFix_of_forall_ne_degree_le_two` for trees with at most
  one vertex of degree $> 2$.
* Lemma `lem:star` (`main.tex:695-702`, repaired with leaf distances) and
  `lem_star_literal_counterexample` (counterexample on `treeNDH 6 4 1` for the literal all-node
  distance multiset).
-/

public section

namespace Papers.arxiv_2312_13769

open SimpleGraph

/-! ### Part 1: Binomial-Sum Helper `spiderBinomSum` and Fibonacci Bounds -/

/-- Partial binomial sum $\sum_{i = 0}^{k} \binom{b}{i}$, counting $\mathcal{F}$-legal subsets
of a spider with $b$ length-2 arms and center capacity $k = \lfloor \Delta / 2 \rfloor$. -/
@[expose] def spiderBinomSum (b k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), b.choose i

/-- Base value `spiderBinomSum 0 k = 1`. -/
theorem spiderBinomSum_zero_left (k : ℕ) : spiderBinomSum 0 k = 1 := by
  unfold spiderBinomSum
  rw [Finset.sum_range_succ']
  simp

/-- Base value `spiderBinomSum b 0 = 1`. -/
theorem spiderBinomSum_zero_right (b : ℕ) : spiderBinomSum b 0 = 1 := by
  simp [spiderBinomSum]

/-- Pascal-type recurrence: `spiderBinomSum (b + 1) (k + 1) = spiderBinomSum b (k + 1) +
spiderBinomSum b k`. -/
theorem spiderBinomSum_succ_succ (b k : ℕ) :
    spiderBinomSum (b + 1) (k + 1) = spiderBinomSum b (k + 1) + spiderBinomSum b k := by
  unfold spiderBinomSum
  rw [Finset.sum_range_succ' (f := fun i ↦ (b + 1).choose i),
    Finset.sum_range_succ' (f := fun i ↦ b.choose i)]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Nat.succ_eq_add_one,
    Finset.sum_add_distrib]
  omega

/-- When `b ≤ k`, `spiderBinomSum b k = 2 ^ b`. -/
theorem spiderBinomSum_eq_two_pow_of_le {b k : ℕ} (hbk : b ≤ k) :
    spiderBinomSum b k = 2 ^ b := by
  unfold spiderBinomSum
  rw [← Nat.sum_range_choose b]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
  rw [Finset.mem_range] at hi
  exact Nat.choose_eq_zero_of_lt (by omega)

/-- Explicit summation form of `spiderBinomSum`. -/
theorem spiderBinomSum_eq_sum (b k : ℕ) :
    spiderBinomSum b k = ∑ i ∈ Finset.range (k + 1), b.choose i := rfl

/-- Monotonicity of `spiderBinomSum` in its first argument. -/
theorem spiderBinomSum_mono_left {b₁ b₂ k : ℕ} (h : b₁ ≤ b₂) :
    spiderBinomSum b₁ k ≤ spiderBinomSum b₂ k := by
  unfold spiderBinomSum
  exact Finset.sum_le_sum fun i _ ↦ Nat.choose_le_choose i h

/-- Monotonicity of `spiderBinomSum` in its second argument. -/
theorem spiderBinomSum_mono_right {b k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    spiderBinomSum b k₁ ≤ spiderBinomSum b k₂ := by
  unfold spiderBinomSum
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

/-- Key Fibonacci domination for all `b, k : ℕ`:
$\sum_{i = 0}^{k} \binom{b}{i} \le \mathbb{F}_{k + b + 1}$. -/
theorem spiderBinomSum_le_fib (b k : ℕ) :
    spiderBinomSum b k ≤ Nat.fib (k + b + 1) := by
  induction b generalizing k with
  | zero =>
    rw [spiderBinomSum_zero_left]
    exact Nat.fib_pos.mpr (by omega)
  | succ b ih =>
    cases k with
    | zero =>
      rw [spiderBinomSum_zero_right]
      exact Nat.fib_pos.mpr (by omega)
    | succ k =>
      rw [spiderBinomSum_succ_succ]
      have h1 := ih (k + 1)
      have h2 := ih k
      have hfib : Nat.fib (k + 1 + (b + 1) + 1) =
          Nat.fib (k + 1 + b + 1) + Nat.fib (k + b + 1) := by
        have : k + 1 + (b + 1) + 1 = (k + b + 1) + 2 := by omega
        rw [this, Nat.fib_add_two]
        have : k + 1 + b + 1 = (k + b + 1) + 1 := by omega
        rw [this, add_comm]
      omega

/-- Combinatorial inequality needed for the unified induction of Lemmas `lem:special1` and
`lem:fix_sharp`: whenever `2 ≤ b ≤ 2 * k`,
`spiderBinomSum (b - 1) k + spiderBinomSum (b - 2) k ≤ spiderBinomSum b k`. -/
theorem spiderBinomSum_pred_add_pred_pred_le {b k : ℕ} (hb2 : 2 ≤ b) (hbk : b ≤ 2 * k) :
    spiderBinomSum (b - 1) k + spiderBinomSum (b - 2) k ≤ spiderBinomSum b k := by
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 2 := ⟨b - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hm1 : m + 2 - 1 = m + 1 := by omega
  have hm2 : m + 2 - 2 = m := by omega
  rw [hm1, hm2]
  have h1 : spiderBinomSum (m + 2) (j + 1) =
      spiderBinomSum (m + 1) (j + 1) + spiderBinomSum (m + 1) j :=
    spiderBinomSum_succ_succ (m + 1) j
  rw [h1]
  suffices h : spiderBinomSum m (j + 1) ≤ spiderBinomSum (m + 1) j by omega
  cases j with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    simp [spiderBinomSum, Finset.sum_range_succ]
  | succ j =>
    have h2 : spiderBinomSum (m + 1) (j + 1) =
        spiderBinomSum m (j + 1) + spiderBinomSum m j :=
      spiderBinomSum_succ_succ m j
    have h3 : spiderBinomSum m (j + 2) = spiderBinomSum m (j + 1) + m.choose (j + 2) := by
      unfold spiderBinomSum
      exact Finset.sum_range_succ _ _
    rw [h2, h3]
    suffices hch : m.choose (j + 2) ≤ spiderBinomSum m j by omega
    by_cases hlt : m < j + 2
    · rw [Nat.choose_eq_zero_of_lt hlt]; exact Nat.zero_le _
    · have hle : j + 2 ≤ m := by omega
      rw [← Nat.choose_symm hle]
      have hmem : m - (j + 2) ∈ Finset.range (j + 1) := by
        rw [Finset.mem_range]; omega
      exact Finset.single_le_sum (f := fun i ↦ m.choose i) (fun _ _ ↦ Nat.zero_le _) hmem

/-! ### Part 2: Walk Support Indexing and Pure-Finset Powerset Recurrence -/

/-- `p.getVert i` agrees with `p.support[i]` for every `i < p.support.length`. -/
theorem walk_getVert_eq_support_getElem {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {i : ℕ} (hi : i < p.support.length) :
    p.getVert i = p.support[i]'hi := by
  induction p generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ _ => simp at hi
  | cons _ _ ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih (by simpa using hi)

/-- Pure-Finset recurrence for weighted subset sums of bounded cardinality upon inserting a new
element `u ∉ N'`. -/
private lemma sum_powerset_insert_step {V : Type*} [DecidableEq V]
    (f0 f1 : V → ℕ) {u : V} {N' : Finset V} (huN : u ∉ N') (b : ℕ) :
    ∑ S ∈ (insert u N').powerset.filter (fun S ↦ S.card ≤ b),
        (∏ x ∈ S, f1 x) * (∏ x ∈ insert u N' \ S, f0 x) =
      (∑ S ∈ N'.powerset.filter (fun S ↦ S.card ≤ b),
        (∏ x ∈ S, f1 x) * (∏ x ∈ N' \ S, f0 x)) * f0 u +
      (if b = 0 then 0 else
        ∑ S ∈ N'.powerset.filter (fun S ↦ S.card ≤ b - 1),
          (∏ x ∈ S, f1 x) * (∏ x ∈ N' \ S, f0 x)) * f1 u := by
  let P := (insert u N').powerset.filter (fun S ↦ S.card ≤ b)
  let P0 := P.filter (fun S ↦ u ∉ S)
  let P1 := P.filter (fun S ↦ u ∈ S)
  have hsplit : ∑ S ∈ P, (∏ x ∈ S, f1 x) * (∏ x ∈ insert u N' \ S, f0 x) =
      (∑ S ∈ P0, (∏ x ∈ S, f1 x) * (∏ x ∈ insert u N' \ S, f0 x)) +
      (∑ S ∈ P1, (∏ x ∈ S, f1 x) * (∏ x ∈ insert u N' \ S, f0 x)) := by
    rw [← Finset.sum_filter_add_sum_filter_not P (fun S ↦ u ∉ S)]
    congr 2; ext S; simp [P1]
  have hP0 : ∑ S ∈ P0, (∏ x ∈ S, f1 x) * (∏ x ∈ insert u N' \ S, f0 x) =
      (∑ S ∈ N'.powerset.filter (fun S ↦ S.card ≤ b),
        (∏ x ∈ S, f1 x) * (∏ x ∈ N' \ S, f0 x)) * f0 u := by
    rw [Finset.sum_mul]
    have hP0_eq : P0 = N'.powerset.filter (fun S ↦ S.card ≤ b) := by
      ext S
      simp only [P0, P, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hSsub, hScard⟩, huS⟩
        refine ⟨fun x hx ↦ ?_, hScard⟩
        rcases Finset.mem_insert.mp (hSsub hx) with rfl | hxN
        · exact False.elim (huS hx)
        · exact hxN
      · rintro ⟨hSsub, hScard⟩
        exact ⟨⟨hSsub.trans (Finset.subset_insert u N'), hScard⟩, fun hm ↦ huN (hSsub hm)⟩
    rw [hP0_eq]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hSsub : S ⊆ N' := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hsdiff : insert u N' \ S = insert u (N' \ S) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxN, hxS⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxN, hxS⟩
      · rintro (rfl | ⟨hxN, hxS⟩)
        · exact ⟨Or.inl rfl, fun hm ↦ huN (hSsub hm)⟩
        · exact ⟨Or.inr hxN, hxS⟩
    rw [hsdiff, Finset.prod_insert (by simp [huN])]
    ring
  have hP1 : ∑ S ∈ P1, (∏ x ∈ S, f1 x) * (∏ x ∈ insert u N' \ S, f0 x) =
      (if b = 0 then 0 else
        ∑ S ∈ N'.powerset.filter (fun S ↦ S.card ≤ b - 1),
          (∏ x ∈ S, f1 x) * (∏ x ∈ N' \ S, f0 x)) * f1 u := by
    cases b with
    | zero =>
      simp only [↓reduceIte, zero_mul]
      have hP1_empty : P1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        simp only [P1, P, Finset.mem_filter] at hS
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨u, hS.2⟩
        omega
      rw [hP1_empty, Finset.sum_empty]
    | succ b' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun S _ ↦ S.erase u) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [P1, P, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
        refine ⟨fun x hx ↦ ?_, ?_⟩
        · rcases Finset.mem_erase.mp hx with ⟨hxu, hxS⟩
          exact (Finset.mem_insert.mp (hS.1.1 hxS)).resolve_left hxu
        · rw [Finset.card_erase_of_mem hS.2]; omega
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [P1, Finset.mem_filter] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT
        have huT : u ∉ T := fun hm ↦ huN (hT.1 hm)
        refine ⟨insert u T, ?_, Finset.erase_insert huT⟩
        simp only [P1, P, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨⟨Finset.insert_subset_insert u hT.1, ?_⟩, Finset.mem_insert_self u T⟩
        rw [Finset.card_insert_of_notMem huT]; omega
      · intro S hS
        simp only [P1, P, Finset.mem_filter, Finset.mem_powerset] at hS
        have hsdiff : insert u N' \ S = N' \ S.erase u := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | hxN, hxS⟩
            · exact False.elim (hxS hS.2)
            · exact ⟨hxN, fun h ↦ hxS h.2⟩
          · rintro ⟨hxN, h⟩
            refine ⟨Or.inr hxN, fun hxS ↦ h ⟨?_, hxS⟩⟩
            rintro rfl; exact huN hxN
        rw [hsdiff, ← Finset.mul_prod_erase S f1 hS.2]
        ring
  change ∑ S ∈ P, _ = _
  rw [hsplit, hP0, hP1]

/-! ### Part 3: Star-Like Trees, Lemma `lem:star`, and Counterexample -/

/-- Exact `wCountUnclamped` on a path graph `pathGraph k` (`k ≥ 1`) with leaf `k - 1` capped at `0`
and all other vertices capped at `1`, evaluated at root `0` for `cap 0` and `cap 0 - 1`. -/
private lemma wCountUnclamped_pathArm {k : ℕ} (hk : 1 ≤ k) :
    let cap : Fin k → ℕ := fun i ↦ if i.val + 1 = k then 0 else 1
    wCountUnclamped (pathGraph k) ⟨0, hk⟩ cap (cap ⟨0, hk⟩) = Nat.fib k ∧
    wCountUnclamped (pathGraph k) ⟨0, hk⟩ cap ((cap ⟨0, hk⟩ : ℤ) - 1) = Nat.fib (k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      dsimp only
      refine ⟨?_, ?_⟩
      · simpa using wCountUnclamped_subsingleton (pathGraph 1) ⟨0, by omega⟩
          (fun i ↦ if i.val + 1 = 1 then 0 else 1) (by omega : (0 : ℤ) ≤ (0 : ℕ))
      · simpa using wCountUnclamped_neg_one (pathGraph 1) ⟨0, by omega⟩
          (fun i ↦ if i.val + 1 = 1 then 0 else 1)
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      obtain ⟨ih1, ih0⟩ := ih hm1
      dsimp only at ih1 ih0 ⊢
      let H := pathGraph (m + 2)
      let cap : Fin (m + 2) → ℕ := fun i ↦ if i.val + 1 = m + 2 then 0 else 1
      let capSub : Fin (m + 1) → ℕ := fun i ↦ if i.val + 1 = m + 1 then 0 else 1
      let B : Finset (Fin (m + 2)) := Finset.univ.erase ⟨0, by omega⟩
      have h0B : (⟨0, by omega⟩ : Fin (m + 2)) ∉ B := Finset.notMem_erase _ _
      have h1B : (⟨1, by omega⟩ : Fin (m + 2)) ∈ B :=
        Finset.mem_erase.mpr
          ⟨by intro h; have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩
      have h01 : H.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        rw [SimpleGraph.pathGraph_adj]; left; rfl
      have hbr : ∀ b ∈ B, H.Adj ⟨0, by omega⟩ b → b = ⟨1, by omega⟩ := by
        intro b _ hadj
        simp only [H, SimpleGraph.pathGraph_adj] at hadj
        apply Fin.ext; dsimp only; rcases hadj with h | h <;> omega
      have hins : insert (⟨0, by omega⟩ : Fin (m + 2)) B = Finset.univ :=
        Finset.insert_erase (Finset.mem_univ _)
      let eUniv : H ≃g H.induce (↑(insert (⟨0, by omega⟩ : Fin (m + 2)) B) : Set (Fin (m + 2))) :=
        { toFun := fun x ↦ ⟨x, by rw [hins]; exact Finset.mem_univ x⟩
          invFun := Subtype.val
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ Subtype.ext rfl
          map_rel_iff' := Iff.rfl }
      let eB : H.induce (↑B : Set (Fin (m + 2))) ≃g pathGraph (m + 1) :=
        { toFun := fun x ↦ ⟨x.val.val - 1, by
            have hne : x.val ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp x.prop).1
            have hxpos : 0 < x.val.val := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
            omega⟩
          invFun := fun y ↦ ⟨⟨y.val + 1, by omega⟩,
            Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp at this,
              Finset.mem_univ _⟩⟩
          left_inv := fun x ↦ by
            have hne : x.val ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp x.prop).1
            have hxpos : 0 < x.val.val := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
            exact Subtype.ext (Fin.ext (by dsimp only; omega))
          right_inv := fun y ↦ Fin.ext (by dsimp only; omega)
          map_rel_iff' := fun {a b} ↦ by
            have ha : 0 < a.val.val := Nat.pos_of_ne_zero fun h ↦
              (Finset.mem_erase.mp a.prop).1 (Fin.ext h)
            have hb : 0 < b.val.val := Nat.pos_of_ne_zero fun h ↦
              (Finset.mem_erase.mp b.prop).1 (Fin.ext h)
            change (pathGraph (m + 1)).Adj ⟨a.val.val - 1, _⟩ ⟨b.val.val - 1, _⟩ ↔
              H.Adj a.val b.val
            simp only [H, SimpleGraph.pathGraph_adj]
            omega }
      have hcapB : ∀ x : (↑B : Set (Fin (m + 2))), capSub (eB x) = cap x.val := fun x ↦ by
        have hx : 0 < x.val.val := Nat.pos_of_ne_zero fun h ↦
          (Finset.mem_erase.mp x.prop).1 (Fin.ext h)
        change (if x.val.val - 1 + 1 = m + 1 then 0 else 1) =
          if x.val.val + 1 = m + 2 then 0 else 1
        split_ifs <;> omega
      have hcap0 : cap ⟨0, by omega⟩ = 1 := by simp [cap]
      have heB0 : eB ⟨⟨1, by omega⟩, h1B⟩ = ⟨0, hm1⟩ := Fin.ext rfl
      have hcap1_eq : cap ⟨1, by omega⟩ = capSub ⟨0, hm1⟩ := by
        rw [← heB0, hcapB ⟨⟨1, by omega⟩, h1B⟩]
      have hwB1 : wCountUnclamped (H.induce (↑B : Set (Fin (m + 2)))) ⟨⟨1, by omega⟩, h1B⟩
          (fun x ↦ cap x.val) (cap ⟨1, by omega⟩) = Nat.fib (m + 1) := by
        rw [wCountUnclamped_iso eB _ capSub hcapB, heB0, hcap1_eq]
        exact ih1
      have hwB0 : wCountUnclamped (H.induce (↑B : Set (Fin (m + 2)))) ⟨⟨1, by omega⟩, h1B⟩
          (fun x ↦ cap x.val) ((cap ⟨1, by omega⟩ : ℤ) - 1) = Nat.fib m := by
        rw [wCountUnclamped_iso eB _ capSub hcapB, heB0, hcap1_eq]
        exact ih0
      have hstep : ∀ b : ℕ, wCountUnclamped H ⟨0, by omega⟩ cap b =
          Nat.fib (m + 1) + (if b = 0 then 0 else 1) * Nat.fib m := fun b ↦ by
        rw [wCountUnclamped_iso eUniv cap (fun x ↦ cap x.val) (fun _ ↦ rfl)]
        have hrec := lem_countFix_first_unclamped (H := H) cap h0B h1B h01 hbr b
        change wCountUnclamped (H.induce (↑(insert ⟨0, by omega⟩ B) : Set (Fin (m + 2))))
          ⟨⟨0, by omega⟩, Finset.mem_insert_self _ _⟩ (fun x ↦ cap x.val) b = _
        rw [hrec, hwB1, hwB0]
      change wCountUnclamped H ⟨0, by omega⟩ cap (cap ⟨0, by omega⟩) = Nat.fib (m + 2) ∧
        wCountUnclamped H ⟨0, by omega⟩ cap ((cap ⟨0, by omega⟩ : ℤ) - 1) = Nat.fib (m + 1)
      rw [hcap0]
      refine ⟨?_, ?_⟩
      · have h1 := hstep 1
        simp only [one_ne_zero, ↓reduceIte, one_mul] at h1
        rw [h1, show m + 2 = m + 1 + 1 from rfl, Nat.fib_add_two, add_comm]
      · have h0 := hstep 0
        simp only [Nat.cast_zero, ↓reduceIte, zero_mul, add_zero] at h0
        simpa using h0

/-- The finite vertex set of the arm of `G` at neighbor `u` after deleting edge `s(v, u)`. -/
noncomputable def armFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (v u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun x ↦ (G.deleteEdges {s(v, u)}).Reachable u x

/-- Membership characterization of `armFinset`. -/
theorem mem_armFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v u x : V} :
    x ∈ armFinset G v u ↔ (G.deleteEdges {s(v, u)}).Reachable u x := by
  classical
  simp [armFinset]

/-- Cardinality of `armFinset` equals `Set.ncard`. -/
theorem card_armFinset_eq_ncard {V : Type*} [Fintype V] (G : SimpleGraph V) (v u : V) :
    (armFinset G v u).card = {x : V | (G.deleteEdges {s(v, u)}).Reachable u x}.ncard := by
  classical
  have hcoe : (↑(armFinset G v u) : Set V) = {x : V | (G.deleteEdges {s(v, u)}).Reachable u x} := by
    ext x; simp [mem_armFinset_iff]
  rw [← hcoe, Set.ncard_coe_finset]

/-- Unified arm-decomposition formula for any tree `G` with a distinguished vertex `v` such that
every other vertex has degree at most `2`:
$|E_{fix}(G)| = \sum_{S \subseteq N(v), 2|S| \le \deg(v)}
  \prod_{u \in S} \mathbb{F}_{|\mathrm{arm}(u)| - 1}
  \prod_{u \in N(v) \setminus S} \mathbb{F}_{|\mathrm{arm}(u)|}$. -/
theorem card_eFix_of_forall_ne_degree_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (v : V)
    (hstar : ∀ u : V, u ≠ v → G.degree u ≤ 2) :
    (eFix G).card =
      ∑ S ∈ (G.neighborFinset v).powerset.filter (fun S ↦ 2 * S.card ≤ G.degree v),
        (∏ u ∈ S, Nat.fib ((armFinset G v u).card - 1)) *
        (∏ u ∈ G.neighborFinset v \ S, Nat.fib (armFinset G v u).card) := by
  classical
  let cap : V → ℕ := fun x ↦ G.degree x / 2
  have hv_not_C : ∀ u ∈ G.neighborFinset v, v ∉ armFinset G v u := by
    intro u hu hm
    have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
    have hr := mem_armFinset_iff.mp hm
    have hbr : G.IsBridge s(v, u) :=
      SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hvu
    exact SimpleGraph.isBridge_iff.mp hbr hr.symm
  have hu_mem_C : ∀ u : V, u ∈ armFinset G v u := fun u ↦ mem_armFinset_iff.mpr Reachable.rfl
  have hC_disj : ∀ u₁ ∈ G.neighborFinset v, ∀ u₂ ∈ G.neighborFinset v,
      u₁ ≠ u₂ → Disjoint (armFinset G v u₁) (armFinset G v u₂) := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hvu₁ := (SimpleGraph.mem_neighborFinset G v u₁).mp hu₁
    have hvu₂ := (SimpleGraph.mem_neighborFinset G v u₂).mp hu₂
    obtain ⟨p₁, hp₁⟩ := (mem_armFinset_iff.mp hx₁).exists_isPath
    obtain ⟨p₂, hp₂⟩ := (mem_armFinset_iff.mp hx₂).exists_isPath
    let q₁ : G.Walk u₁ x := p₁.map ⟨id, fun h ↦ SimpleGraph.deleteEdges_le _ h⟩
    let q₂ : G.Walk u₂ x := p₂.map ⟨id, fun h ↦ SimpleGraph.deleteEdges_le _ h⟩
    have hv_not₁ : v ∉ q₁.support := fun hv_in ↦
      hv_not_C u₁ hu₁ (mem_armFinset_iff.mpr (p₁.takeUntil v (by simpa [q₁] using hv_in)).reachable)
    have hv_not₂ : v ∉ q₂.support := fun hv_in ↦
      hv_not_C u₂ hu₂ (mem_armFinset_iff.mpr (p₂.takeUntil v (by simpa [q₂] using hv_in)).reachable)
    have hsub := hT.isAcyclic.subsingleton_path v x
    have heq : (Walk.cons hvu₁ q₁ : G.Walk v x) = Walk.cons hvu₂ q₂ :=
      congrArg Subtype.val (Subsingleton.elim
        (⟨_, (hp₁.map Function.injective_id).cons hv_not₁⟩ : G.Path v x)
        (⟨_, (hp₂.map Function.injective_id).cons hv_not₂⟩ : G.Path v x))
    have hs := congrArg Walk.snd heq
    simp only [Walk.snd_cons] at hs
    exact hne hs
  have hC_no_cross : ∀ u₁ ∈ G.neighborFinset v, ∀ u₂ ∈ G.neighborFinset v,
      u₁ ≠ u₂ → ∀ x ∈ armFinset G v u₁, ∀ y ∈ armFinset G v u₂, ¬G.Adj x y := by
    intro u₁ hu₁ u₂ hu₂ hne x hx y hy hxy
    have hdel : (G.deleteEdges {s(v, u₁)}).Adj x y := by
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hxy, fun heq ↦ ?_⟩
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hv_not_C u₁ hu₁ hx
      · exact hv_not_C u₂ hu₂ hy
    have hy_in₁ : y ∈ armFinset G v u₁ :=
      mem_armFinset_iff.mpr ((mem_armFinset_iff.mp hx).trans hdel.reachable)
    exact Finset.disjoint_left.mp (hC_disj u₁ hu₁ u₂ hu₂ hne) hy_in₁ hy
  have hC_adj_v : ∀ u ∈ G.neighborFinset v, ∀ y ∈ armFinset G v u, G.Adj v y → y = u := by
    intro u hu y hy hvy
    by_contra hne
    have hdel : (G.deleteEdges {s(v, u)}).Adj v y := by
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hvy, fun heq ↦ ?_⟩
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨_, hyu⟩ | ⟨hvu, _⟩
      · exact hne hyu
      · exact ((SimpleGraph.mem_neighborFinset G v u).mp hu).ne hvu
    exact hv_not_C u hu
      (mem_armFinset_iff.mpr ((mem_armFinset_iff.mp hy).trans hdel.reachable.symm))
  have hC_cover : insert v ((G.neighborFinset v).biUnion (armFinset G v)) = Finset.univ := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, iff_true]
    by_cases hxv : x = v
    · exact Or.inl hxv
    · right
      obtain ⟨p, hp⟩ := hT.connected.exists_isPath v x
      cases p with
      | nil => exact False.elim (hxv rfl)
      | @cons _ u _ hvu q =>
        refine ⟨u, (SimpleGraph.mem_neighborFinset G v u).mpr hvu, mem_armFinset_iff.mpr ?_⟩
        have hv_not : v ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
        refine ⟨q.transfer (G.deleteEdges {s(v, u)}) fun e he ↦ ?_⟩
        have heG := q.edges_subset_edgeSet he
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj]
          refine ⟨heG, fun heq ↦ ?_⟩
          have hv_in_e : v ∈ s(a, b) := by
            rw [Set.mem_singleton_iff.mp heq]; exact Sym2.mem_mk_left v u
          rcases Sym2.mem_iff.mp hv_in_e with rfl | rfl
          · exact hv_not (q.fst_mem_support_of_mem_edges he)
          · exact hv_not (q.snd_mem_support_of_mem_edges he)
  have harm_vals : ∀ u ∈ G.neighborFinset v,
      wCountUnclamped (G.induce (↑(armFinset G v u) : Set V)) ⟨u, hu_mem_C u⟩
        (fun x ↦ cap x.val) (cap u) = Nat.fib (armFinset G v u).card ∧
      wCountUnclamped (G.induce (↑(armFinset G v u) : Set V)) ⟨u, hu_mem_C u⟩
        (fun x ↦ cap x.val) ((cap u : ℤ) - 1) = Nat.fib ((armFinset G v u).card - 1) := by
    intro u hu
    have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
    have htree_arm : (G.induce (↑(armFinset G v u) : Set V)).IsTree := by
      have : Nonempty (↑(armFinset G v u) : Set V) := ⟨⟨u, hu_mem_C u⟩⟩
      refine ⟨⟨fun a b ↦ ?_⟩, hT.isAcyclic.induce _⟩
      have hreach_u : ∀ x : (↑(armFinset G v u) : Set V),
          (G.induce (↑(armFinset G v u) : Set V)).Reachable ⟨u, hu_mem_C u⟩ x := fun x ↦ by
        obtain ⟨p⟩ := mem_armFinset_iff.mp x.prop
        have hmem : ∀ z ∈ p.support, z ∈ (↑(armFinset G v u) : Set V) := fun z hz ↦
          Finset.mem_coe.mpr (mem_armFinset_iff.mpr (p.takeUntil z hz).reachable)
        let f : (G.deleteEdges {s(v, u)}).induce (↑(armFinset G v u) : Set V) →g
            G.induce (↑(armFinset G v u) : Set V) :=
          ⟨id, fun {a b} h ↦ SimpleGraph.deleteEdges_le {s(v, u)} h⟩
        exact ⟨(p.induce _ hmem).map f⟩
      exact (hreach_u a).symm.trans (hreach_u b)
    have hdeg_arm : ∀ x : (↑(armFinset G v u) : Set V),
        (G.induce (↑(armFinset G v u) : Set V)).degree x =
          if x.val = u then G.degree u - 1 else G.degree x.val := fun x ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hmap := SimpleGraph.map_neighborFinset_induce (G := G)
        (s := (↑(armFinset G v u) : Set V)) x
      have hcard : ((G.induce (↑(armFinset G v u) : Set V)).neighborFinset x).card =
          (G.neighborFinset x.val ∩ armFinset G v u).card := by
        have hc := congrArg Finset.card hmap
        rw [Finset.card_map] at hc
        convert hc; simp
      rw [hcard]
      have hxv : x.val ≠ v := fun h ↦ by
        have hxC : x.val ∈ armFinset G v u := Finset.mem_coe.mp x.prop
        rw [h] at hxC
        exact hv_not_C u hu hxC
      have hnbr_sub : ∀ y ∈ G.neighborFinset x.val, y ∈ armFinset G v u ∨ y = v := by
        intro y hy
        by_cases hyv : y = v
        · exact Or.inr hyv
        · left
          have hxy := (SimpleGraph.mem_neighborFinset G x.val y).mp hy
          have hdel : (G.deleteEdges {s(v, u)}).Adj x.val y := by
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨hxy, fun heq ↦ ?_⟩
            rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hxv h1
            · exact hyv h2
          exact mem_armFinset_iff.mpr ((mem_armFinset_iff.mp x.prop).trans hdel.reachable)
      split_ifs with hxu
      · have heq : G.neighborFinset x.val ∩ armFinset G v u =
            (G.neighborFinset x.val).erase v := by
          ext y; simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨hy, hyC⟩; exact ⟨fun h ↦ hv_not_C u hu (h ▸ hyC), hy⟩
          · rintro ⟨hyv, hy⟩; exact ⟨hy, (hnbr_sub y hy).resolve_right hyv⟩
        rw [heq, hxu,
          Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u v).mpr hvu.symm),
          SimpleGraph.card_neighborFinset_eq_degree]
      · have hv_not_nbr : v ∉ G.neighborFinset x.val := fun hv_in ↦
          hxu (hC_adj_v u hu x.val x.prop
            ((SimpleGraph.mem_neighborFinset G x.val v).mp hv_in).symm)
        have heq : G.neighborFinset x.val ∩ armFinset G v u = G.neighborFinset x.val := by
          ext y; simp only [Finset.mem_inter, and_iff_left_iff_imp]
          intro hy; exact (hnbr_sub y hy).resolve_right (fun hyv ↦ hv_not_nbr (hyv ▸ hy))
        rw [heq, SimpleGraph.card_neighborFinset_eq_degree]
    have hdeg_le2 : ∀ x : (↑(armFinset G v u) : Set V),
        (G.induce (↑(armFinset G v u) : Set V)).degree x ≤ 2 := fun x ↦ by
      have hxv : x.val ≠ v := fun h ↦ by
        have hxC : x.val ∈ armFinset G v u := Finset.mem_coe.mp x.prop
        rw [h] at hxC
        exact hv_not_C u hu hxC
      have h2 := hstar x.val hxv
      rw [hdeg_arm x]
      split_ifs with hxu
      · rw [hxu] at h2; omega
      · omega
    obtain ⟨e₀⟩ := htree_arm.nonempty_iso_pathGraph_of_degree_le_two hdeg_le2
    have hcardC : Fintype.card (↑(armFinset G v u) : Set V) = (armFinset G v u).card :=
      Fintype.card_coe (armFinset G v u)
    let e₁ : G.induce (↑(armFinset G v u) : Set V) ≃g pathGraph (armFinset G v u).card :=
      e₀.trans { toEquiv := finCongr hcardC
                 map_rel_iff' := fun {a b} ↦ by simp [SimpleGraph.pathGraph_adj] }
    have hku_pos : 1 ≤ (armFinset G v u).card := Finset.card_pos.mpr ⟨u, hu_mem_C u⟩
    have hdeg_u_arm : (G.induce (↑(armFinset G v u) : Set V)).degree ⟨u, hu_mem_C u⟩ ≤ 1 := by
      rw [hdeg_arm ⟨u, hu_mem_C u⟩]
      have h2 := hstar u hvu.ne.symm
      simp only [↓reduceIte]; omega
    have he₁_end : (e₁ ⟨u, hu_mem_C u⟩).val = 0 ∨
        (e₁ ⟨u, hu_mem_C u⟩).val + 1 = (armFinset G v u).card := by
      have hdp := (e₁.degree_eq ⟨u, hu_mem_C u⟩).symm ▸ hdeg_u_arm
      rw [degree_pathGraph] at hdp
      by_contra hneither
      push Not at hneither
      have h1 : 0 < (e₁ ⟨u, hu_mem_C u⟩).val := Nat.pos_of_ne_zero hneither.1
      have h2 : (e₁ ⟨u, hu_mem_C u⟩).val + 1 < (armFinset G v u).card := by
        have := (e₁ ⟨u, hu_mem_C u⟩).isLt; omega
      simp only [h1, h2, ↓reduceIte] at hdp
      omega
    have hex_iso : ∃ e : G.induce (↑(armFinset G v u) : Set V) ≃g pathGraph (armFinset G v u).card,
        e ⟨u, hu_mem_C u⟩ = ⟨0, hku_pos⟩ := by
      rcases he₁_end with h0 | hlast
      · exact ⟨e₁, Fin.ext h0⟩
      · refine ⟨e₁.trans (TauCeti.pathGraphRevIso (armFinset G v u).card), ?_⟩
        apply Fin.ext
        change (TauCeti.pathGraphRevIso (armFinset G v u).card (e₁ ⟨u, hu_mem_C u⟩)).val = 0
        rw [TauCeti.pathGraphRevIso_apply, Fin.val_rev]
        omega
    obtain ⟨e, he0⟩ := hex_iso
    let capP : Fin (armFinset G v u).card → ℕ :=
      fun i ↦ if i.val + 1 = (armFinset G v u).card then 0 else 1
    have hcap_match : ∀ x : (↑(armFinset G v u) : Set V), capP (e x) = cap x.val := fun x ↦ by
      have hdx_arm : (pathGraph (armFinset G v u).card).degree (e x) =
          if x.val = u then G.degree u - 1 else G.degree x.val := by
        rw [e.degree_eq x, hdeg_arm x]
      rw [degree_pathGraph] at hdx_arm
      have hxv : x.val ≠ v := fun h ↦ by
        have hxC : x.val ∈ armFinset G v u := Finset.mem_coe.mp x.prop
        rw [h] at hxC
        exact hv_not_C u hu hxC
      have h2 : G.degree x.val ≤ 2 := hstar x.val hxv
      have hlt := (e x).isLt
      dsimp only [capP, cap]
      by_cases hxu : x.val = u
      · have hex0 : (e x).val = 0 := by
          have hx_eq : x = ⟨u, hu_mem_C u⟩ := Subtype.ext hxu
          rw [hx_eq, he0]
        have hpos : 1 ≤ G.degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr hvu.symm⟩
        rw [hxu] at h2 ⊢
        simp only [hxu, ↓reduceIte, hex0, lt_self_iff_false, zero_add] at hdx_arm ⊢
        split_ifs at hdx_arm ⊢ <;> omega
      · have hne0 : 0 < (e x).val := Nat.pos_of_ne_zero fun h0 ↦
          hxu (congrArg Subtype.val (e.injective (Fin.ext h0 |>.trans he0.symm)))
        simp only [hxu, ↓reduceIte, hne0] at hdx_arm
        split_ifs at hdx_arm ⊢ <;> omega
    have hcap_u_eq : cap u = capP ⟨0, hku_pos⟩ := by
      simpa [he0] using (hcap_match ⟨u, hu_mem_C u⟩).symm
    have hpa := wCountUnclamped_pathArm hku_pos
    refine ⟨?_, ?_⟩
    · rw [wCountUnclamped_iso e _ capP hcap_match, he0, hcap_u_eq]; exact hpa.1
    · rw [wCountUnclamped_iso e _ capP hcap_match, he0, hcap_u_eq]; exact hpa.2
  have hsub_ind : ∀ N' : Finset V, N' ⊆ G.neighborFinset v → ∀ b : ℕ,
      wCountUnclamped (G.induce (↑(insert v (N'.biUnion (armFinset G v))) : Set V))
        ⟨v, Finset.mem_insert_self v _⟩ (fun x ↦ cap x.val) b =
      ∑ S ∈ N'.powerset.filter (fun S ↦ S.card ≤ b),
        (∏ u ∈ S, Nat.fib ((armFinset G v u).card - 1)) *
        (∏ u ∈ N' \ S, Nat.fib (armFinset G v u).card) := by
    intro N'
    induction N' using Finset.induction_on with
    | empty =>
      intro _ b
      have hsing : insert v ((∅ : Finset V).biUnion (armFinset G v)) = {v} := by simp
      rw [wCountUnclamped_induce_congr cap hsing (Finset.mem_insert_self v _)
        (Finset.mem_singleton_self v) b]
      have : Subsingleton (↑({v} : Finset V) : Set V) := ⟨fun x y ↦ Subtype.ext (by
        have hx := Finset.mem_singleton.mp x.prop
        have hy := Finset.mem_singleton.mp y.prop
        exact hx.trans hy.symm)⟩
      rw [wCountUnclamped_subsingleton _ _ _ (Nat.cast_nonneg b)]
      have hfilt : (∅ : Finset V).powerset.filter (fun S ↦ S.card ≤ b) = {∅} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty,
          Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl
        exact Nat.zero_le b
      rw [hfilt]; simp
    | @insert u N' huN ih =>
      intro hsub b
      have hu_nbr : u ∈ G.neighborFinset v := hsub (Finset.mem_insert_self u N')
      have hN'_sub : N' ⊆ G.neighborFinset v := (Finset.subset_insert u N').trans hsub
      let A : Finset V := insert v (N'.biUnion (armFinset G v))
      have hdisj : Disjoint A (armFinset G v u) := by
        rw [Finset.disjoint_left]
        intro x hxA hxC
        rcases Finset.mem_insert.mp hxA with rfl | hxU
        · exact hv_not_C u hu_nbr hxC
        · rcases Finset.mem_biUnion.mp hxU with ⟨u', hu', hxu'⟩
          have hne : u' ≠ u := fun h ↦ huN (h ▸ hu')
          exact Finset.disjoint_left.mp (hC_disj u' (hN'_sub hu') u hu_nbr hne) hxu' hxC
      have hvA : v ∈ A := Finset.mem_insert_self v _
      have huC : u ∈ armFinset G v u := hu_mem_C u
      have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu_nbr
      have hbr : ∀ a ∈ A, ∀ y ∈ armFinset G v u, G.Adj a y → a = v ∧ y = u := by
        intro a ha y hy hay
        rcases Finset.mem_insert.mp ha with rfl | haU
        · exact ⟨rfl, hC_adj_v u hu_nbr y hy hay⟩
        · rcases Finset.mem_biUnion.mp haU with ⟨u', hu', hau'⟩
          have hne : u' ≠ u := fun h ↦ huN (h ▸ hu')
          exact False.elim (hC_no_cross u' (hN'_sub hu') u hu_nbr hne a hau' y hy hay)
      have hunion : A ∪ armFinset G v u =
          insert v ((insert u N').biUnion (armFinset G v)) := by
        ext x
        simp only [A, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion]
        constructor
        · rintro ((rfl | ⟨a, haN, hxa⟩) | hxu)
          · exact Or.inl rfl
          · exact Or.inr ⟨a, Or.inr haN, hxa⟩
          · exact Or.inr ⟨u, Or.inl rfl, hxu⟩
        · rintro (rfl | ⟨a, rfl | haN, hxa⟩)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hxa
          · exact Or.inl (Or.inr ⟨a, haN, hxa⟩)
      rw [← wCountUnclamped_induce_congr cap hunion (Finset.mem_union_left _ hvA)
        (Finset.mem_insert_self v _) b]
      rw [wCountUnclamped_join_edge cap hdisj hvA huC hvu hbr]
      obtain ⟨h1, h0⟩ := harm_vals u hu_nbr
      rw [h1, h0, ih hN'_sub b]
      rw [sum_powerset_insert_step (fun x ↦ Nat.fib (armFinset G v x).card)
        (fun x ↦ Nat.fib ((armFinset G v x).card - 1)) huN b]
      congr 2
      cases b with
      | zero => simp [wCountUnclamped_neg_one]
      | succ b' =>
        have hb_eq : ((b' + 1 : ℕ) : ℤ) - 1 = (b' : ℕ) := by omega
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [hb_eq]
        exact ih hN'_sub b'
  rw [card_eFix_eq_wCountUnclamped G v]
  let eFull : G ≃g
      G.induce (↑(insert v ((G.neighborFinset v).biUnion (armFinset G v))) : Set V) :=
    { toFun := fun x ↦ ⟨x, by rw [hC_cover]; exact Finset.mem_univ x⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  rw [wCountUnclamped_iso eFull cap (fun x ↦ cap x.val) (fun _ ↦ rfl)]
  change wCountUnclamped
    (G.induce (↑(insert v ((G.neighborFinset v).biUnion (armFinset G v))) : Set V))
    ⟨v, Finset.mem_insert_self v _⟩ (fun x ↦ cap x.val) (G.degree v / 2 : ℕ) = _
  rw [hsub_ind (G.neighborFinset v) (Finset.Subset.refl _) (G.degree v / 2)]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset]
  refine and_congr_right fun _ ↦ ?_
  omega

/-- **Lemma `lem:star`** (`main.tex:695-702`, repaired with the multiset of leaf distances to `v`):
Let $T$ be a finite tree with a single node $v$ of degree $> 2$. Then
$|E_{fix}(T)| = \sum_{S \subseteq L(T),\, 2|S| \le \deg(v)}
  \prod_{w \in S} \mathbb{F}_{\mathrm{dist}(w, v) - 1}
  \prod_{w \in L(T) \setminus S} \mathbb{F}_{\mathrm{dist}(w, v)}$,
where $L(T)$ is the set of leaves of $T$. -/
theorem lem_star {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    {v : V} (hv : 2 < G.degree v) (huniq : ∀ u : V, 2 < G.degree u → u = v) :
    (eFix G).card =
      ∑ S ∈ (leaves G).powerset.filter (fun S ↦ 2 * S.card ≤ G.degree v),
        (∏ w ∈ S, Nat.fib (G.dist w v - 1)) *
        (∏ w ∈ leaves G \ S, Nat.fib (G.dist w v)) := by
  classical
  have hstar : ∀ u : V, u ≠ v → G.degree u ≤ 2 := fun u huv ↦ by
    by_contra hgt; exact huv (huniq u (by omega))
  rw [card_eFix_of_forall_ne_degree_le_two hT v hstar]
  have hfirst : ∀ w ∈ leaves G, ∃! u ∈ G.neighborFinset v, w ∈ armFinset G v u := by
    intro w hw
    have hwv : w ≠ v := by intro h; subst h; have := mem_leaves_iff.mp hw; omega
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath v w
    cases p with
    | nil => exact False.elim (hwv rfl)
    | @cons _ u _ hvu q =>
      have hu_nbr : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr hvu
      have hv_not : v ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
      have hwC : w ∈ armFinset G v u := mem_armFinset_iff.mpr (by
        refine ⟨q.transfer (G.deleteEdges {s(v, u)}) fun e he ↦ ?_⟩
        have heG := q.edges_subset_edgeSet he
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj]
          refine ⟨heG, fun heq ↦ ?_⟩
          have hv_in : v ∈ s(a, b) := by
            rw [Set.mem_singleton_iff.mp heq]; exact Sym2.mem_mk_left v u
          rcases Sym2.mem_iff.mp hv_in with rfl | rfl
          · exact hv_not (q.fst_mem_support_of_mem_edges he)
          · exact hv_not (q.snd_mem_support_of_mem_edges he))
      refine ⟨u, ⟨hu_nbr, hwC⟩, fun u' ⟨hu'_nbr, hwC'⟩ ↦ ?_⟩
      by_contra hne
      have hvu' := (SimpleGraph.mem_neighborFinset G v u').mp hu'_nbr
      obtain ⟨p', hp'⟩ := (mem_armFinset_iff.mp hwC').exists_isPath
      let q' : G.Walk u' w := p'.map ⟨id, fun h ↦ SimpleGraph.deleteEdges_le _ h⟩
      have hv_not' : v ∉ q'.support := fun hv_in ↦ by
        have hv_p' : v ∈ p'.support := by simpa [q'] using hv_in
        have hbr : G.IsBridge s(v, u') :=
          SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hvu'
        exact SimpleGraph.isBridge_iff.mp hbr (p'.takeUntil v hv_p').reachable.symm
      have hsub := hT.isAcyclic.subsingleton_path v w
      have heq : (Walk.cons hvu' q' : G.Walk v w) = Walk.cons hvu q :=
        congrArg Subtype.val (Subsingleton.elim
          (⟨_, (hp'.map Function.injective_id).cons hv_not'⟩ : G.Path v w)
          (⟨_, hp⟩ : G.Path v w))
      have hs := congrArg Walk.snd heq
      simp only [Walk.snd_cons] at hs
      exact hne hs
  have harm_leaf : ∀ u ∈ G.neighborFinset v,
      ∃ w ∈ leaves G, w ∈ armFinset G v u ∧ G.dist w v = (armFinset G v u).card := by
    intro u hu
    have hvu := (SimpleGraph.mem_neighborFinset G v u).mp hu
    have hv_not : v ∉ armFinset G v u := fun hm ↦
      SimpleGraph.isBridge_iff.mp
        (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hvu)
        (mem_armFinset_iff.mp hm).symm
    have hneC : (armFinset G v u).Nonempty := ⟨u, mem_armFinset_iff.mpr Reachable.rfl⟩
    obtain ⟨w, hwC, hw_max⟩ := Finset.exists_max_image (armFinset G v u) (fun x ↦ G.dist v x) hneC
    obtain ⟨p, hp, hplen⟩ := (hT.connected v w).exists_path_of_dist
    have hw_ne_v : w ≠ v := fun h ↦ hv_not (h ▸ hwC)
    have hw_leaf : w ∈ leaves G := by
      rw [mem_leaves_iff]
      obtain ⟨pw, ⟨hwpw, _⟩, hpw_uniq⟩ := exists_unique_parent_of_ne_root hT v w hw_ne_v
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnf : G.neighborFinset w = {pw} := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hwy
          rcases hT.dist_eq_dist_add_one_of_adj v hwy with h1 | h2
          · exact hpw_uniq y ⟨hwy, h1.symm⟩
          · exfalso
            have hy_ne_v : y ≠ v := by intro h; subst h; simp at h2
            have hyC : y ∈ armFinset G v u := mem_armFinset_iff.mpr (by
              have hdel : (G.deleteEdges {s(v, u)}).Adj w y := by
                rw [SimpleGraph.deleteEdges_adj]
                refine ⟨hwy, fun heq ↦ ?_⟩
                rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hw_ne_v h1
                · exact hy_ne_v h2
              exact (mem_armFinset_iff.mp hwC).trans hdel.reachable)
            have := hw_max y hyC
            omega
        · rintro rfl; exact hwpw
      rw [hnf, Finset.card_singleton]
    have hsup_sub : ∀ x ∈ armFinset G v u, x ∈ p.support := by
      intro x hxC
      by_contra hx_not
      obtain ⟨q, hq⟩ := hT.connected.exists_isPath v x
      have hp_u : p.snd = u := by
        obtain ⟨pw', hpw'⟩ := (mem_armFinset_iff.mp hwC).exists_isPath
        let qw : G.Walk u w := pw'.map ⟨id, fun h ↦ SimpleGraph.deleteEdges_le _ h⟩
        have hv_qw : v ∉ qw.support := fun hm ↦
          hv_not (mem_armFinset_iff.mpr (pw'.takeUntil v (by simpa [qw] using hm)).reachable)
        have hsub := hT.isAcyclic.subsingleton_path v w
        have heq : p = Walk.cons hvu qw := congrArg Subtype.val
          (Subsingleton.elim ⟨p, hp⟩
            ⟨Walk.cons hvu qw, (hpw'.map Function.injective_id).cons hv_qw⟩)
        rw [heq, Walk.snd_cons]
      have hq_u : q.snd = u := by
        obtain ⟨px', hpx'⟩ := (mem_armFinset_iff.mp hxC).exists_isPath
        let qx : G.Walk u x := px'.map ⟨id, fun h ↦ SimpleGraph.deleteEdges_le _ h⟩
        have hv_qx : v ∉ qx.support := fun hm ↦
          hv_not (mem_armFinset_iff.mpr (px'.takeUntil v (by simpa [qx] using hm)).reachable)
        have hsub := hT.isAcyclic.subsingleton_path v x
        have heq : q = Walk.cons hvu qx := congrArg Subtype.val
          (Subsingleton.elim ⟨q, hq⟩
            ⟨Walk.cons hvu qx, (hpx'.map Function.injective_id).cons hv_qx⟩)
        rw [heq, Walk.snd_cons]
      have hex_branch : ∃ i < q.length,
          q.getVert i ∈ p.support ∧ q.getVert (i + 1) ∉ p.support := by
        have h0 : q.getVert 0 ∈ p.support := by simp [Walk.start_mem_support]
        have hlast : q.getVert q.length ∉ p.support := by simpa using hx_not
        suffices ∀ m ≤ q.length, q.getVert m ∉ p.support →
            ∃ i < m, q.getVert i ∈ p.support ∧ q.getVert (i + 1) ∉ p.support by
          obtain ⟨i, hi, h1, h2⟩ := this q.length le_rfl hlast
          exact ⟨i, hi, h1, h2⟩
        intro m
        induction m with
        | zero => intro _ h; exact False.elim (h h0)
        | succ m ihm =>
          intro hm hnot
          by_cases hm_in : q.getVert m ∈ p.support
          · exact ⟨m, by omega, hm_in, hnot⟩
          · obtain ⟨i, hi, h1, h2⟩ := ihm (by omega) hm_in
            exact ⟨i, by omega, h1, h2⟩
      obtain ⟨i, hi, hzi_in, hzi1_not⟩ := hex_branch
      let z := q.getVert i
      let y := q.getVert (i + 1)
      have hzy : G.Adj z y := q.adj_getVert_succ hi
      have hi_pos : 0 < i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        have hy_eq : q.getVert (i + 1) = u := by
          rw [hi0, zero_add]
          cases q with
          | nil => simp at hi
          | cons _ _ => exact hq_u
        have hu_in_p : u ∈ p.support := by
          rw [← hp_u]
          cases p with
          | nil => exact False.elim (hw_ne_v rfl)
          | cons _ _ => simp [Walk.support_cons]
        exact hzi1_not (hy_eq ▸ hu_in_p)
      have hzv : z ≠ v := fun h ↦ by
        have hnd := hq.support_nodup
        have hlen_s : q.support.length = q.length + 1 := Walk.length_support q
        have h0lt : 0 < q.support.length := by omega
        have hilt : i < q.support.length := by omega
        have hget0 : q.support[0]'h0lt = v := by
          rw [← walk_getVert_eq_support_getElem q h0lt, Walk.getVert_zero]
        have hgeti : q.support[i]'hilt = z := (walk_getVert_eq_support_getElem q hilt).symm
        have hEq : (⟨0, h0lt⟩ : Fin q.support.length) = ⟨i, hilt⟩ :=
          (List.nodup_iff_injective_getElem.mp hnd) (by
            change q.support[0]'h0lt = q.support[i]'hilt
            rw [hget0, hgeti, h])
        have : 0 = i := congrArg Fin.val hEq
        omega
      have hzw : z ≠ w := by
        intro hzw_eq
        have hnotnil : ¬p.Nil := fun hn ↦ hw_ne_v (Walk.Nil.eq hn).symm
        have hpen_adj : G.Adj w p.penultimate := (p.adj_penultimate hnotnil).symm
        have hpen_mem : p.penultimate ∈ p.support := Walk.getVert_mem_support p _
        have hcard1 : (G.neighborFinset w).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, mem_leaves_iff.mp hw_leaf]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
        have h1 : y = a := by
          have hm : y ∈ G.neighborFinset w :=
            (SimpleGraph.mem_neighborFinset G w y).mpr (hzw_eq ▸ hzy)
          rwa [ha, Finset.mem_singleton] at hm
        have h2 : p.penultimate = a := by
          have hm : p.penultimate ∈ G.neighborFinset w :=
            (SimpleGraph.mem_neighborFinset G w _).mpr hpen_adj
          rwa [ha, Finset.mem_singleton] at hm
        have hy_in_p : y ∈ p.support := by rw [h1, ← h2]; exact hpen_mem
        exact hzi1_not hy_in_p
      have htake_nn : ¬(p.takeUntil z hzi_in).Nil := fun hn ↦ hzv (Walk.Nil.eq hn).symm
      have hdrop_nn : ¬(p.dropUntil z hzi_in).Nil := fun hn ↦ hzw (Walk.Nil.eq hn)
      let a₁ := (p.takeUntil z hzi_in).penultimate
      let a₂ := (p.dropUntil z hzi_in).snd
      have ha₁_adj : G.Adj z a₁ := ((p.takeUntil z hzi_in).adj_penultimate htake_nn).symm
      have ha₂_adj : G.Adj z a₂ := (p.dropUntil z hzi_in).adj_snd hdrop_nn
      have ha₁_in_p : a₁ ∈ p.support :=
        Walk.support_takeUntil_subset_support p hzi_in (Walk.getVert_mem_support _ _)
      have ha₂_in_tail : a₂ ∈ (p.dropUntil z hzi_in).support.tail := by
        dsimp only [a₂]
        have hsnd : ∀ {a b : V} (d : G.Walk a b), ¬d.Nil → d.snd ∈ d.support.tail := by
          intro a b d hd
          cases d with
          | nil => exact False.elim (hd .nil)
          | cons _ _ => simp [Walk.support_cons]
        exact hsnd _ hdrop_nn
      have ha₂_in_p : a₂ ∈ p.support :=
        Walk.support_dropUntil_subset_support p hzi_in (List.mem_of_mem_tail ha₂_in_tail)
      have ha₁_ne_a₂ : a₁ ≠ a₂ := by
        intro heq
        have hnd := hp.support_nodup
        rw [← p.take_spec hzi_in, Walk.support_append] at hnd
        have h1 : a₁ ∈ (p.takeUntil z hzi_in).support := Walk.getVert_mem_support _ _
        exact (List.nodup_append.mp hnd).2.2 a₁ h1 a₂ ha₂_in_tail heq
      have hy_ne₁ : y ≠ a₁ := fun h ↦ hzi1_not (show y ∈ p.support by rw [h]; exact ha₁_in_p)
      have hy_ne₂ : y ≠ a₂ := fun h ↦ hzi1_not (show y ∈ p.support by rw [h]; exact ha₂_in_p)
      have h3 : 3 ≤ G.degree z := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : ({y, a₁, a₂} : Finset V) ⊆ G.neighborFinset z := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rw [SimpleGraph.mem_neighborFinset]
          rcases ht with rfl | rfl | rfl
          · exact hzy
          · exact ha₁_adj
          · exact ha₂_adj
        have hc3 : ({y, a₁, a₂} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hy_ne₁, hy_ne₂]),
            Finset.card_pair ha₁_ne_a₂]
        exact hc3 ▸ Finset.card_le_card hsub
      have h2 := hstar z hzv
      omega
    have hsup_eq : p.support.toFinset = insert v (armFinset G v u) := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_insert]
      constructor
      · intro hx
        by_cases hxv : x = v
        · exact Or.inl hxv
        · right
          obtain ⟨pw', hpw'⟩ := (mem_armFinset_iff.mp hwC).exists_isPath
          let qw : G.Walk u w := pw'.map ⟨id, fun h ↦ SimpleGraph.deleteEdges_le _ h⟩
          have hv_qw : v ∉ qw.support := fun hm ↦
            hv_not (mem_armFinset_iff.mpr (pw'.takeUntil v (by simpa [qw] using hm)).reachable)
          have hsub := hT.isAcyclic.subsingleton_path v w
          have heq : p = Walk.cons hvu qw := congrArg Subtype.val
            (Subsingleton.elim ⟨p, hp⟩
              ⟨Walk.cons hvu qw, (hpw'.map Function.injective_id).cons hv_qw⟩)
          rw [heq, Walk.support_cons, List.mem_cons] at hx
          have hx_pw : x ∈ pw'.support := by
            have := hx.resolve_left hxv
            simpa [qw] using this
          exact mem_armFinset_iff.mpr (pw'.takeUntil x hx_pw).reachable
      · rintro (rfl | hxC)
        · exact Walk.start_mem_support p
        · exact hsup_sub x hxC
    have hcard_eq : G.dist w v = (armFinset G v u).card := by
      rw [SimpleGraph.dist_comm, ← hplen]
      have h1 : p.support.toFinset.card = p.length + 1 := by
        rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
      rw [hsup_eq, Finset.card_insert_of_notMem hv_not] at h1
      omega
    exact ⟨w, hw_leaf, hwC, hcard_eq⟩
  have hbij_arm : ∃ f : V → V,
      (∀ u ∈ G.neighborFinset v,
        f u ∈ leaves G ∧ f u ∈ armFinset G v u ∧ G.dist (f u) v = (armFinset G v u).card) ∧
      Set.InjOn f (G.neighborFinset v) ∧
      (∀ w ∈ leaves G, ∃ u ∈ G.neighborFinset v, f u = w) := by
    let f : V → V := fun u ↦ if h : u ∈ G.neighborFinset v then (harm_leaf u h).choose else v
    have hf_spec : ∀ u (h : u ∈ G.neighborFinset v),
        f u ∈ leaves G ∧ f u ∈ armFinset G v u ∧ G.dist (f u) v = (armFinset G v u).card :=
      fun u h ↦ by simp only [f, h, ↓reduceDIte]; exact (harm_leaf u h).choose_spec
    have hf_inj : Set.InjOn f (G.neighborFinset v) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 := hf_spec u₁ hu₁
      have h2 := hf_spec u₂ hu₂
      obtain ⟨_, _, huniq_u⟩ := hfirst (f u₁) h1.1
      have e1 := huniq_u u₁ ⟨hu₁, h1.2.1⟩
      have e2 := huniq_u u₂ ⟨hu₂, heq ▸ h2.2.1⟩
      exact e1.trans e2.symm
    have hf_surj : ∀ w ∈ leaves G, ∃ u ∈ G.neighborFinset v, f u = w := by
      intro w hw
      obtain ⟨u, ⟨hu_nbr, hwC⟩, _⟩ := hfirst w hw
      refine ⟨u, hu_nbr, ?_⟩
      by_contra hne
      have hcard_l : (leaves G).card = (G.neighborFinset v).card := by
        have hn2 : 2 ≤ Fintype.card V := by
          have := G.degree_lt_card_verts v; omega
        rw [card_leaves_eq_two_add_sum_deg hT hn2, SimpleGraph.card_neighborFinset_eq_degree]
        have hs3 : Finset.univ.filter (fun x : V ↦ 3 ≤ G.degree x) = {v} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hx ↦ huniq x (by omega), fun hx ↦ hx ▸ (by omega)⟩
        rw [hs3, Finset.sum_singleton]
        omega
      have himg_sub : (G.neighborFinset v).image f ⊆ leaves G := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u', hu', rfl⟩
        exact (hf_spec u' hu').1
      have himg_eq : (G.neighborFinset v).image f = leaves G :=
        Finset.eq_of_subset_of_card_le himg_sub (by
          rw [Finset.card_image_of_injOn hf_inj, hcard_l])
      have hw_img : w ∈ (G.neighborFinset v).image f := himg_eq ▸ hw
      rcases Finset.mem_image.mp hw_img with ⟨u', hu', hfu'⟩
      have hu'_eq : u' = u := by
        obtain ⟨_, _, huniq_w⟩ := hfirst w hw
        exact (huniq_w u' ⟨hu', hfu' ▸ (hf_spec u' hu').2.1⟩).trans
          (huniq_w u ⟨hu_nbr, hwC⟩).symm
      exact hne (hu'_eq ▸ hfu')
    exact ⟨f, hf_spec, hf_inj, hf_surj⟩
  obtain ⟨f, hf_spec, hf_inj, hf_surj⟩ := hbij_arm
  have himg_leaves : (G.neighborFinset v).image f = leaves G := by
    ext w
    simp only [Finset.mem_image]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ (hf_spec u hu).1, hf_surj w⟩
  refine Finset.sum_bij (fun S _ ↦ S.image f) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    refine ⟨?_, ?_⟩
    · rw [← himg_leaves]; exact Finset.image_subset_image hS.1
    · rw [Finset.card_image_of_injOn (hf_inj.mono hS.1)]; exact hS.2
  · intro S₁ hS₁ S₂ hS₂ heq
    have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
    have h2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
    ext u
    constructor
    · intro hu
      have hm : f u ∈ S₂.image f := heq ▸ Finset.mem_image_of_mem f hu
      rcases Finset.mem_image.mp hm with ⟨u', hu', hfu⟩
      rwa [hf_inj (h2 hu') (h1 hu) hfu] at hu'
    · intro hu
      have hm : f u ∈ S₁.image f := heq.symm ▸ Finset.mem_image_of_mem f hu
      rcases Finset.mem_image.mp hm with ⟨u', hu', hfu⟩
      rwa [hf_inj (h1 hu') (h2 hu) hfu] at hu'
  · intro T hT_mem
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT_mem
    let S := (G.neighborFinset v).filter (fun u ↦ f u ∈ T)
    have hS_img : S.image f = T := by
      ext w
      simp only [Finset.mem_image, S, Finset.mem_filter]
      constructor
      · rintro ⟨u, ⟨_, huT⟩, rfl⟩; exact huT
      · intro hwT
        obtain ⟨u, hu, rfl⟩ := hf_surj w (hT_mem.1 hwT)
        exact ⟨u, ⟨hu, hwT⟩, rfl⟩
    refine ⟨S, ?_, hS_img⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    rw [← Finset.card_image_of_injOn (hf_inj.mono (Finset.filter_subset _ _)), hS_img]
    exact hT_mem.2
  · intro S hS
    have hSsub : S ⊆ G.neighborFinset v := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hp1 : ∏ u ∈ S, Nat.fib ((armFinset G v u).card - 1) =
        ∏ w ∈ S.image f, Nat.fib (G.dist w v - 1) := by
      rw [Finset.prod_image (fun a ha b hb h ↦ hf_inj (hSsub ha) (hSsub hb) h)]
      exact Finset.prod_congr rfl fun u hu ↦ by rw [(hf_spec u (hSsub hu)).2.2]
    have hsdiff : leaves G \ S.image f = (G.neighborFinset v \ S).image f := by
      rw [← himg_leaves]
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
        exact ⟨u, ⟨hu, fun huS ↦ hnot ⟨u, huS, rfl⟩⟩, rfl⟩
      · rintro ⟨u, ⟨hu, huS⟩, rfl⟩
        refine ⟨⟨u, hu, rfl⟩, ?_⟩
        rintro ⟨u', hu', hfu⟩
        exact huS (hf_inj (hSsub hu') hu hfu ▸ hu')
    have hp2 : ∏ u ∈ G.neighborFinset v \ S, Nat.fib (armFinset G v u).card =
        ∏ w ∈ leaves G \ S.image f, Nat.fib (G.dist w v) := by
      rw [hsdiff, Finset.prod_image (fun a ha b hb h ↦
        hf_inj (Finset.sdiff_subset ha) (Finset.sdiff_subset hb) h)]
      exact Finset.prod_congr rfl fun u hu ↦ by rw [(hf_spec u (Finset.sdiff_subset hu)).2.2]
    rw [hp1, hp2]

/-- Counterexample for the literal statement of **Lemma `lem:star`** (`main.tex:695-702`) with the
all-node distance multiset $\mathcal{D} = [\mathrm{dist}(w, v) \mid w \in V, w \neq v]$: on the
6-vertex tree `treeNDH 6 4 1` (unique vertex `v = 1` of degree `3 > 2`, arms of lengths `1, 1, 3`),
$|E_{fix}(T)| = 3$, whereas the literal all-node distance formula evaluates to `5 ≠ 3`. -/
theorem lem_star_literal_counterexample :
    let G := treeNDH 6 4 1
    let v : Fin 6 := 1
    G.IsTree ∧
    2 < G.degree v ∧
    (∀ u : Fin 6, 2 < G.degree u → u = v) ∧
    (eFix G).card = 3 ∧
    (∑ S ∈ (Finset.univ.erase v).powerset.filter (fun S ↦ 2 * S.card ≤ G.degree v),
      (∏ w ∈ S, Nat.fib (G.dist w v - 1)) *
      (∏ w ∈ (Finset.univ.erase v) \ S, Nat.fib (G.dist w v))) = 5 ∧
    (eFix G).card ≠
      ∑ S ∈ (Finset.univ.erase v).powerset.filter (fun S ↦ 2 * S.card ≤ G.degree v),
        (∏ w ∈ S, Nat.fib (G.dist w v - 1)) *
        (∏ w ∈ (Finset.univ.erase v) \ S, Nat.fib (G.dist w v)) := by
  classical
  dsimp only
  let G := treeNDH 6 4 1
  let v : Fin 6 := 1
  have hadj01 : G.Adj 0 1 := by decide
  have hadj12 : G.Adj 1 2 := by decide
  have hadj23 : G.Adj 2 3 := by decide
  have hadj34 : G.Adj 3 4 := by decide
  have hadj15 : G.Adj 1 5 := by decide
  have hdeg : ∀ u : Fin 6, G.degree u =
      match u.val with | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 2 | 4 => 1 | _ => 1 := by
    intro u; fin_cases u <;> decide
  have hT : G.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨?_, ?_⟩
    · have hreach : ∀ u : Fin 6, G.Reachable 1 u := by
        intro u; fin_cases u
        · exact hadj01.symm.reachable
        · exact Reachable.rfl
        · exact hadj12.reachable
        · exact hadj12.reachable.trans hadj23.reachable
        · exact (hadj12.reachable.trans hadj23.reachable).trans hadj34.reachable
        · exact hadj15.reachable
      exact ⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hcardE : Fintype.card G.edgeSet = G.edgeFinset.card := by
        convert Fintype.card_coe G.edgeFinset using 1
        refine Fintype.card_congr
          ⟨fun e ↦ ⟨e.val, SimpleGraph.mem_edgeFinset.mpr e.prop⟩,
           fun e ↦ ⟨e.val, SimpleGraph.mem_edgeFinset.mp e.prop⟩,
           fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [hcardE]
      decide
  have hv3 : G.degree v = 3 := hdeg 1
  have huniq : ∀ u : Fin 6, 2 < G.degree u → u = v := by
    intro u hu; fin_cases u <;> simp [hdeg, v] at hu ⊢
  have hdist0 : G.dist 0 1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj01
  have hdist2 : G.dist 2 1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj12.symm
  have hdist5 : G.dist 5 1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj15.symm
  have hdist3 : G.dist 3 1 = 2 := by
    have hle : G.dist 3 1 ≤ 2 :=
      SimpleGraph.dist_le (Walk.cons hadj23.symm (Walk.cons hadj12.symm Walk.nil))
    have hne0 : G.dist 3 1 ≠ 0 := by
      intro h0
      rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with h | h
      · exact (by decide : (3 : Fin 6) ≠ 1) h
      · exact h (hT.connected 3 1)
    have hne1 : G.dist 3 1 ≠ 1 := by
      intro h1
      have : G.Adj 3 1 := SimpleGraph.dist_eq_one_iff_adj.mp h1
      exact (by decide : ¬G.Adj 3 1) this
    omega
  have hdist4 : G.dist 4 1 = 3 := by
    have hle : G.dist 4 1 ≤ 3 :=
      SimpleGraph.dist_le (Walk.cons hadj34.symm
        (Walk.cons hadj23.symm (Walk.cons hadj12.symm Walk.nil)))
    have hge : 3 ≤ G.dist 4 1 := by
      obtain ⟨p, _, hlen⟩ := (hT.connected 4 1).exists_path_of_dist
      cases p with
      | @cons _ w _ h4w q =>
        have hw3 : w = 3 := by
          have hm : w ∈ G.neighborFinset 4 := (SimpleGraph.mem_neighborFinset G 4 w).mpr h4w
          have hnf4 : G.neighborFinset 4 = {3} := by decide
          rw [hnf4, Finset.mem_singleton] at hm
          exact hm
        subst hw3
        have hq_ge : G.dist 3 1 ≤ q.length := SimpleGraph.dist_le q
        rw [Walk.length_cons] at hlen
        omega
    omega
  have hdist_all : ∀ w : Fin 6, G.dist w v =
      match w.val with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | _ => 1 := by
    intro w; fin_cases w
    · exact hdist0
    · exact SimpleGraph.dist_self
    · exact hdist2
    · exact hdist3
    · exact hdist4
    · exact hdist5
  let dFun : Fin 6 → ℕ :=
    fun w ↦ match w.val with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | _ => 1
  have hleaves : leaves G = {0, 4, 5} := by
    ext u; rw [mem_leaves_iff]; fin_cases u <;> simp [hdeg]
  have hefix3 : (eFix G).card = 3 := by
    rw [lem_star hT (by omega) huniq, hleaves, hv3]
    have hfilt : ({0, 4, 5} : Finset (Fin 6)).powerset.filter (fun S ↦ 2 * S.card ≤ 3) =
        {∅, {0}, {4}, {5}} := by decide
    rw [hfilt]
    have heq_f : ∀ S : Finset (Fin 6),
        (∏ w ∈ S, Nat.fib (G.dist w v - 1)) *
        (∏ w ∈ ({0, 4, 5} : Finset (Fin 6)) \ S, Nat.fib (G.dist w v)) =
        (∏ w ∈ S, Nat.fib (dFun w - 1)) *
        (∏ w ∈ ({0, 4, 5} : Finset (Fin 6)) \ S, Nat.fib (dFun w)) := fun S ↦ by
      congr 1
      · exact Finset.prod_congr rfl fun w _ ↦ by rw [hdist_all w]
      · exact Finset.prod_congr rfl fun w _ ↦ by rw [hdist_all w]
    simp_rw [heq_f]
    decide
  have hlit5 : (∑ S ∈ (Finset.univ.erase v).powerset.filter (fun S ↦ 2 * S.card ≤ G.degree v),
      (∏ w ∈ S, Nat.fib (G.dist w v - 1)) *
      (∏ w ∈ (Finset.univ.erase v) \ S, Nat.fib (G.dist w v))) = 5 := by
    rw [hv3]
    have hfilt : (Finset.univ.erase v).powerset.filter (fun S ↦ 2 * S.card ≤ 3) =
        {∅, {0}, {2}, {3}, {4}, {5}} := by decide
    have her : (Finset.univ.erase v : Finset (Fin 6)) = {0, 2, 3, 4, 5} := by decide
    rw [hfilt, her]
    have heq_f : ∀ S : Finset (Fin 6),
        (∏ w ∈ S, Nat.fib (G.dist w v - 1)) *
        (∏ w ∈ ({0, 2, 3, 4, 5} : Finset (Fin 6)) \ S, Nat.fib (G.dist w v)) =
        (∏ w ∈ S, Nat.fib (dFun w - 1)) *
        (∏ w ∈ ({0, 2, 3, 4, 5} : Finset (Fin 6)) \ S, Nat.fib (dFun w)) := fun S ↦ by
      congr 1
      · exact Finset.prod_congr rfl fun w _ ↦ by rw [hdist_all w]
      · exact Finset.prod_congr rfl fun w _ ↦ by rw [hdist_all w]
    simp_rw [heq_f]
    decide
  dsimp only [G, v] at hv3 hefix3 hlit5
  exact ⟨hT, by omega, huniq, hefix3, hlit5, by omega⟩

end Papers.arxiv_2312_13769
