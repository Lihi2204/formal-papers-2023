module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Henning, Sandi Klavžar, Elżbieta
   Kleszcz, Monika Pilśniak, "The Sierpi\'{n}ski Domination Number", arXiv:2309.15409,
   https://arxiv.org/abs/2309.15409. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_15409.Defs
public import Papers.arxiv_2309_15409.CycleModTwoLower

/-!
# Section 3.2: Sierpiński Domination Numbers of $C_n$ with $C_{3k+2}$ (`arXiv:2309.15409`)

This module formalizes Theorem 3.9 (`t:thm-3k2Udom`, `main.tex:516-525`), Claim 4 (`claim-3k2dom-2`,
`main.tex:623-678`), and Theorem 3.10 (`t:thm-3k2dom`, `main.tex:529-681`) in Section 3.2 of
Michael A. Henning, Sandi Klavžar, Elżbieta Kleszcz, and Monika Pilśniak,
*The Sierpiński Domination Number* (`arXiv:2309.15409v1`):

* `upperSierpinskiDominationNumber_cycleGraph_three_mul_add_two` (Theorem 3.9):
  $\Gamma_{\mathrm{S}}(C_n, C_{3k+2}) = (k+1)n$ for $n \ge 3$ and $k \ge 1$.
* `claim_4_sierpinskiDominationNumber_cycleGraph_three_mul_add_two_le` (Claim 4):
  $\gamma_{\mathrm{S}}(C_n, C_{3k+2}) \le kn + \lfloor n / 2 \rfloor +
  \lceil n / 4 \rceil - \lfloor n / 4 \rfloor$.
* `sierpinskiDominationNumber_cycleGraph_three_mul_add_two_mem` and
  `sierpinskiDominationNumber_cycleGraph_three_mul_add_two_of_mod_four_eq_zero` (Theorem 3.10).
-/

public section

namespace Papers.arxiv_2309_15409

open SimpleGraph

/-! ## Section 3.2: The cycle $C_n$ and cycles $C_{3k+2}$ (`main.tex:511-681`) -/

/-- Theorem 3.9 (`t:thm-3k2Udom`, `main.tex:516-525`): For $n \ge 3$ and $k \ge 1$,
$\Gamma_{\mathrm{S}}(C_n, C_{3k+2}) = (k + 1) n$. -/
theorem upperSierpinskiDominationNumber_cycleGraph_three_mul_add_two
    {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    upperSierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k + 2)) = (k + 1) * n := by
  have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
  have : NeZero (3 * k + 2) := ⟨Nat.ne_zero_of_lt (Nat.lt_add_of_pos_left (by positivity))⟩
  apply le_antisymm
  · rw [upperSierpinskiDominationNumber_le_iff]
    intro f
    have hle := dominationNumber_sierpinskiProduct_le_card_mul
      (cycleGraph n) (cycleGraph (3 * k + 2)) f
    rw [Fintype.card_fin, dominationNumber_cycleGraph] at hle
    have hdiv : (3 * k + 2 + 2) / 3 = k + 1 := by omega
    rw [hdiv] at hle
    exact hle.trans_eq (Nat.mul_comm n (k + 1))
  · let f : Fin n → Fin (3 * k + 2) := fun _ ↦ 0
    refine le_trans ?_
      (le_upperSierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k + 2)) f)
    obtain ⟨D, hD, hcard⟩ :=
      (sierpinskiProduct (cycleGraph n) (cycleGraph (3 * k + 2))
        f).exists_isDominatingSet_card_eq_dominationNumber
    rw [← hcard, ← sum_card_layerSlice D]
    have hslice : ∀ i : Fin n, k + 1 ≤ (layerSlice D i).card := by
      intro i
      have hsub := isSubsetDominatingSet_layerSlice_cycleGraph hD i
      have hle := card_le_three_mul_card_of_isSubsetDominatingSet_of_le_cycleGraph le_rfl hsub
      have hpair : ({f (i - 1), f (i + 1)} : Finset (Fin (3 * k + 2))) = {0} := by
        ext x
        simp [f]
      rw [hpair, Finset.card_compl, Fintype.card_fin, Finset.card_singleton] at hle
      omega
    calc
      (k + 1) * n = ∑ _i : Fin n, (k + 1) := by
        simp [Nat.mul_comm]
      _ ≤ ∑ i : Fin n, (layerSlice D i).card :=
        Finset.sum_le_sum fun i _ ↦ hslice i

/-! ### Claim 4 (`claim-3k2dom-2`, `main.tex:623-678`) and Theorem 3.10 (`t:thm-3k2dom`) -/

private lemma val_add_one_eq_mod {m : ℕ} [NeZero m] (hm : 3 ≤ m) (u : Fin m) :
    (u + 1).val = (u.val + 1) % m := by
  have h1 : (1 : Fin m).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]

private lemma val_sub_one_of_pos {m : ℕ} [NeZero m] {u : Fin m} (hu : 1 ≤ u.val) :
    (u - 1).val = u.val - 1 := by
  have hne : u ≠ 0 := fun h ↦ by
    have h0 : u.val = 0 := by rw [h, Fin.val_zero]
    omega
  exact Fin.val_sub_one_of_ne_zero hne

private lemma cycleGraph_adj_of_val_step {m : ℕ} (hm : 3 ≤ m) {u v : Fin m}
    (h : u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = m - 1 ∧ v.val = 0) ∨ (v.val = m - 1 ∧ u.val = 0)) :
    (cycleGraph m).Adj u v := by
  have : NeZero m := ⟨by omega⟩
  rcases h with h1 | h2 | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have huv : v = u + 1 := by
      ext
      rw [val_add_one_eq_mod hm u, h1, Nat.mod_eq_of_lt v.isLt]
    rw [huv]
    exact TauCeti.cycleGraph_adj_add_one hm u
  · have hvu : u = v + 1 := by
      ext
      rw [val_add_one_eq_mod hm v, h2, Nat.mod_eq_of_lt u.isLt]
    rw [hvu]
    exact (TauCeti.cycleGraph_adj_add_one hm v).symm
  · have huv : v = u + 1 := by
      ext
      have hm1 : u.val + 1 = m := by omega
      rw [val_add_one_eq_mod hm u, hm1, Nat.mod_self, h4]
    rw [huv]
    exact TauCeti.cycleGraph_adj_add_one hm u
  · have hvu : u = v + 1 := by
      ext
      have hm1 : v.val + 1 = m := by omega
      rw [val_add_one_eq_mod hm v, hm1, Nat.mod_self, h4]
    rw [hvu]
    exact (TauCeti.cycleGraph_adj_add_one hm v).symm

/-- The $k$-element subset of $V(C_{3k+2})$ dominating $V(C_{3k+2}) \setminus \{1, 2\}$ in Claim 4
(`main.tex:644-645`). -/
private def claim4SmallFinset (k : ℕ) : Finset (Fin (3 * k + 2)) :=
  (Finset.range k).image fun j ↦ ⟨min (3 * j + 4) (3 * k + 1), by omega⟩

private lemma card_claim4SmallFinset_le (k : ℕ) :
    (claim4SmallFinset k).card ≤ k := by
  dsimp [claim4SmallFinset]
  exact Finset.card_image_le.trans (by simp)

private lemma mem_or_adj_claim4SmallFinset {k : ℕ} (hk : 1 ≤ k) (w : Fin (3 * k + 2))
    (hw1 : w.val ≠ 1) (hw2 : w.val ≠ 2) :
    w ∈ claim4SmallFinset k ∨
      ∃ w' ∈ claim4SmallFinset k, (cycleGraph (3 * k + 2)).Adj w' w := by
  by_cases hw0 : w.val = 0
  · right
    let v : Fin (3 * k + 2) := ⟨min (3 * (k - 1) + 4) (3 * k + 1), by omega⟩
    have hv : v ∈ claim4SmallFinset k := by
      dsimp [claim4SmallFinset]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    refine ⟨v, hv, cycleGraph_adj_of_val_step (by omega) ?_⟩
    dsimp [v]
    omega
  · let j := (w.val - 3) / 3
    have hj : j ∈ Finset.range k := by
      rw [Finset.mem_range]
      have := w.isLt
      omega
    let v : Fin (3 * k + 2) := ⟨min (3 * j + 4) (3 * k + 1), by omega⟩
    have hv : v ∈ claim4SmallFinset k := by
      dsimp [claim4SmallFinset]
      exact Finset.mem_image_of_mem _ hj
    by_cases heq : w = v
    · exact Or.inl (heq ▸ hv)
    · right
      have hval_ne : w.val ≠ v.val := fun h ↦ heq (Fin.ext h)
      refine ⟨v, hv, cycleGraph_adj_of_val_step (by omega) ?_⟩
      have := w.isLt
      dsimp [v, j] at hval_ne ⊢
      omega

/-- The $(k+1)$-element dominating set of $C_{3k+2}$ containing both $0$ and $2$ in Claim 4
(`main.tex:646-650`). -/
private def claim4LargeFinset (k : ℕ) (hk : 1 ≤ k) : Finset (Fin (3 * k + 2)) :=
  insert ⟨0, by omega⟩ (insert ⟨2, by omega⟩
    ((Finset.range (k - 1)).image fun j ↦ ⟨min (3 * j + 5) (3 * k + 1), by omega⟩))

private lemma card_claim4LargeFinset_le (k : ℕ) (hk : 1 ≤ k) :
    (claim4LargeFinset k hk).card ≤ k + 1 := by
  dsimp [claim4LargeFinset]
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  have h3 : (((Finset.range (k - 1)).image
      fun j ↦ (⟨min (3 * j + 5) (3 * k + 1), by omega⟩ : Fin (3 * k + 2)))).card ≤ k - 1 :=
    Finset.card_image_le.trans (by simp)
  omega

private lemma zero_mem_claim4LargeFinset (k : ℕ) (hk : 1 ≤ k) :
    (⟨0, by omega⟩ : Fin (3 * k + 2)) ∈ claim4LargeFinset k hk := by
  simp [claim4LargeFinset]

private lemma two_mem_claim4LargeFinset (k : ℕ) (hk : 1 ≤ k) :
    (⟨2, by omega⟩ : Fin (3 * k + 2)) ∈ claim4LargeFinset k hk := by
  simp [claim4LargeFinset]

private lemma mem_or_adj_claim4LargeFinset {k : ℕ} (hk : 1 ≤ k) (w : Fin (3 * k + 2)) :
    w ∈ claim4LargeFinset k hk ∨
      ∃ w' ∈ claim4LargeFinset k hk, (cycleGraph (3 * k + 2)).Adj w' w := by
  by_cases hw0 : w.val = 0
  · left
    have hw : w = ⟨0, by omega⟩ := Fin.ext hw0
    exact hw ▸ zero_mem_claim4LargeFinset k hk
  · by_cases hw1 : w.val = 1
    · right
      refine ⟨⟨0, by omega⟩, zero_mem_claim4LargeFinset k hk,
        cycleGraph_adj_of_val_step (by omega) ?_⟩
      dsimp
      omega
    · by_cases hw2 : w.val = 2
      · left
        have hw : w = ⟨2, by omega⟩ := Fin.ext hw2
        exact hw ▸ two_mem_claim4LargeFinset k hk
      · by_cases hw3 : w.val = 3
        · right
          refine ⟨⟨2, by omega⟩, two_mem_claim4LargeFinset k hk,
            cycleGraph_adj_of_val_step (by omega) ?_⟩
          dsimp
          omega
        · by_cases hwlast : w.val = 3 * k + 1
          · right
            refine ⟨⟨0, by omega⟩, zero_mem_claim4LargeFinset k hk,
              cycleGraph_adj_of_val_step (by omega) ?_⟩
            dsimp
            omega
          · let j := (w.val - 4) / 3
            have hj : j ∈ Finset.range (k - 1) := by
              rw [Finset.mem_range]
              have := w.isLt
              omega
            let v : Fin (3 * k + 2) := ⟨min (3 * j + 5) (3 * k + 1), by omega⟩
            have hv : v ∈ claim4LargeFinset k hk := by
              dsimp [claim4LargeFinset]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem _ hj))
            by_cases heq : w = v
            · exact Or.inl (heq ▸ hv)
            · right
              have hval_ne : w.val ≠ v.val := fun h ↦ heq (Fin.ext h)
              refine ⟨v, hv, cycleGraph_adj_of_val_step (by omega) ?_⟩
              have := w.isLt
              dsimp [v, j] at hval_ne ⊢
              omega

/-- 0-indexed version of the connecting map $f : V(C_n) \to V(C_{3k+2})$ in Claim 4
(`main.tex:630-637`). -/
private def claim4Map (n k : ℕ) (hk : 1 ≤ k) (i : Fin n) : Fin (3 * k + 2) :=
  if i.val % 4 = 1 then ⟨0, by omega⟩
  else if i.val % 4 = 2 then ⟨1, by omega⟩
  else ⟨2, by omega⟩

private lemma claim4Map_mem_claim4LargeFinset {n k : ℕ} (hk : 1 ≤ k) {i : Fin n}
    (hi : i.val % 2 = 1) :
    claim4Map n k hk i ∈ claim4LargeFinset k hk := by
  dsimp [claim4Map]
  have hnot2 : i.val % 4 ≠ 2 := by omega
  split_ifs with h1
  · exact zero_mem_claim4LargeFinset k hk
  · exact two_mem_claim4LargeFinset k hk

/-- Predicate selecting the layers $H_i$ assigned the $k$-element set $D_i$ in Claim 4
(`main.tex:642-677`). -/
private def isClaim4SmallLayer (n : ℕ) (i : ℕ) : Prop :=
  i % 2 = 1 ∧ (i + 1 < n ∨ n % 4 = 0)

private instance instDecidableIsClaim4SmallLayer (n i : ℕ) :
    Decidable (isClaim4SmallLayer n i) :=
  inferInstanceAs (Decidable (i % 2 = 1 ∧ (i + 1 < n ∨ n % 4 = 0)))

private def claim4Layers (n k : ℕ) (hk : 1 ≤ k) (i : Fin n) : Finset (Fin (3 * k + 2)) :=
  if isClaim4SmallLayer n i.val then claim4SmallFinset k else claim4LargeFinset k hk

private lemma isDominatingSet_layerBiUnion_claim4Layers {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    (sierpinskiProduct (cycleGraph n) (cycleGraph (3 * k + 2)) (claim4Map n k hk)).IsDominatingSet
      (layerBiUnion (claim4Layers n k hk) : Set (Fin n × Fin (3 * k + 2))) := by
  have : NeZero n := ⟨by omega⟩
  rw [isDominatingSet_layerBiUnion_iff]
  intro i w
  dsimp [claim4Layers]
  split_ifs with hi
  · rcases hi with ⟨hodd, hlt⟩
    by_cases hw1 : w.val = 1
    · right
      have hw : w = ⟨1, by omega⟩ := Fin.ext hw1
      rw [hw]
      by_cases hmod : i.val % 4 = 1
      · have hlt' : i.val + 1 < n := by
          have := i.isLt
          omega
        refine ⟨i + 1, TauCeti.cycleGraph_adj_add_one hn i, ?_, ?_⟩
        · have hval : (i + 1).val = i.val + 1 := by
            rw [val_add_one_eq_mod hn i, Nat.mod_eq_of_lt hlt']
          dsimp [claim4Map]
          rw [hval]
          split_ifs <;> omega
        · have hval : (i + 1).val = i.val + 1 := by
            rw [val_add_one_eq_mod hn i, Nat.mod_eq_of_lt hlt']
          have hnot : ¬ isClaim4SmallLayer n (i + 1).val := by
            dsimp [isClaim4SmallLayer]
            rw [hval]
            omega
          split_ifs
          exact claim4Map_mem_claim4LargeFinset hk hodd
      · have hmod3 : i.val % 4 = 3 := by omega
        have hpos : 1 ≤ i.val := by omega
        have hval : (i - 1).val = i.val - 1 := val_sub_one_of_pos hpos
        have hadj : (cycleGraph n).Adj i (i - 1) := by
          have := (TauCeti.cycleGraph_adj_add_one hn (i - 1)).symm
          rwa [sub_add_cancel] at this
        refine ⟨i - 1, hadj, ?_, ?_⟩
        · dsimp [claim4Map]
          rw [hval]
          split_ifs <;> omega
        · have hnot : ¬ isClaim4SmallLayer n (i - 1).val := by
            dsimp [isClaim4SmallLayer]
            rw [hval]
            omega
          split_ifs
          exact claim4Map_mem_claim4LargeFinset hk hodd
    · by_cases hw2 : w.val = 2
      · right
        have hw : w = ⟨2, by omega⟩ := Fin.ext hw2
        rw [hw]
        by_cases hmod : i.val % 4 = 1
        · have hpos : 1 ≤ i.val := by omega
          have hval : (i - 1).val = i.val - 1 := val_sub_one_of_pos hpos
          have hadj : (cycleGraph n).Adj i (i - 1) := by
            have := (TauCeti.cycleGraph_adj_add_one hn (i - 1)).symm
            rwa [sub_add_cancel] at this
          refine ⟨i - 1, hadj, ?_, ?_⟩
          · dsimp [claim4Map]
            rw [hval]
            split_ifs <;> omega
          · have hnot : ¬ isClaim4SmallLayer n (i - 1).val := by
              dsimp [isClaim4SmallLayer]
              rw [hval]
              omega
            split_ifs
            exact claim4Map_mem_claim4LargeFinset hk hodd
        · have hmod3 : i.val % 4 = 3 := by omega
          have hval_mod : (i + 1).val % 4 = 0 := by
            rw [val_add_one_eq_mod hn i]
            by_cases hlt' : i.val + 1 < n
            · rw [Nat.mod_eq_of_lt hlt']
              omega
            · have hi_eq : i.val + 1 = n := by
                have := i.isLt
                omega
              rw [hi_eq, Nat.mod_self]
          refine ⟨i + 1, TauCeti.cycleGraph_adj_add_one hn i, ?_, ?_⟩
          · dsimp [claim4Map]
            split_ifs <;> omega
          · have hnot : ¬ isClaim4SmallLayer n (i + 1).val := by
              dsimp [isClaim4SmallLayer]
              omega
            split_ifs
            exact claim4Map_mem_claim4LargeFinset hk hodd
      · exact Or.inl (mem_or_adj_claim4SmallFinset hk w hw1 hw2)
  · exact Or.inl (mem_or_adj_claim4LargeFinset hk w)

private lemma sum_range_odd_ite (k m : ℕ) :
    (∑ i ∈ Finset.range m, if i % 2 = 1 then k else k + 1) = k * m + (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hmul : k * (m + 1) = k * m + k := by ring
    split_ifs <;> omega

private lemma sum_isClaim4SmallLayer_ite (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ i : Fin n, if isClaim4SmallLayer n i.val then k else k + 1) =
      k * n + n / 2 + ((n + 3) / 4 - n / 4) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if isClaim4SmallLayer (m + 1) i then k else k + 1),
    Finset.sum_range_succ]
  have hinit : (∑ i ∈ Finset.range m,
      if isClaim4SmallLayer (m + 1) i then k else k + 1) =
      ∑ i ∈ Finset.range m, if i % 2 = 1 then k else k + 1 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hiff : isClaim4SmallLayer (m + 1) i ↔ i % 2 = 1 := by
      dsimp [isClaim4SmallLayer]
      omega
    simp [hiff]
  rw [hinit, sum_range_odd_ite]
  have hmul : k * (m + 1) = k * m + k := by ring
  split_ifs with h
  · dsimp [isClaim4SmallLayer] at h
    omega
  · dsimp [isClaim4SmallLayer] at h
    omega

/-- Claim 4 (`claim-3k2dom-2`, `main.tex:623-678`): For $n \ge 3$ and $k \ge 1$,
$\gamma_{\mathrm{S}}(C_n, C_{3k+2}) \le k n + \lfloor n / 2 \rfloor +
\lceil n / 4 \rceil - \lfloor n / 4 \rfloor$. -/
theorem claim_4_sierpinskiDominationNumber_cycleGraph_three_mul_add_two_le
    {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    sierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k + 2)) ≤
      k * n + n / 2 + ((n + 3) / 4 - n / 4) := by
  refine (sierpinskiDominationNumber_le (cycleGraph n) (cycleGraph (3 * k + 2))
    (claim4Map n k hk)).trans ?_
  refine ((sierpinskiProduct (cycleGraph n) (cycleGraph (3 * k + 2))
    (claim4Map n k hk)).dominationNumber_le_of_isDominatingSet
    (isDominatingSet_layerBiUnion_claim4Layers hn hk)).trans ?_
  rw [card_layerBiUnion, ← sum_isClaim4SmallLayer_ite k (by omega)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  dsimp [claim4Layers]
  split_ifs
  · exact card_claim4SmallFinset_le k
  · exact card_claim4LargeFinset_le k hk

/-- Theorem 3.10, first part (`t:thm-3k2dom`, `main.tex:529-534`): For $n \ge 3$ and $k \ge 1$,
$\gamma_{\mathrm{S}}(C_n, C_{3k+2}) \in
\{k n + \lfloor n / 2 \rfloor, k n + \lfloor n / 2 \rfloor + 1\}$. -/
theorem sierpinskiDominationNumber_cycleGraph_three_mul_add_two_mem
    {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    sierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k + 2)) = k * n + n / 2 ∨
      sierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k + 2)) =
        k * n + n / 2 + 1 := by
  have h1 := claim_3_le_sierpinskiDominationNumber_cycleGraph_three_mul_add_two hn hk
  have h2 := claim_4_sierpinskiDominationNumber_cycleGraph_three_mul_add_two_le hn hk
  omega

/-- Theorem 3.10, second part (`t:thm-3k2dom`, `main.tex:535`): For $n \ge 3$ and $k \ge 1$, if
$n \equiv 0 \pmod 4$, then $\gamma_{\mathrm{S}}(C_n, C_{3k+2}) = k n + \lfloor n / 2 \rfloor$. -/
theorem sierpinskiDominationNumber_cycleGraph_three_mul_add_two_of_mod_four_eq_zero
    {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hmod : n % 4 = 0) :
    sierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k + 2)) = k * n + n / 2 := by
  have h1 := claim_3_le_sierpinskiDominationNumber_cycleGraph_three_mul_add_two hn hk
  have h2 := claim_4_sierpinskiDominationNumber_cycleGraph_three_mul_add_two_le hn hk
  omega

end Papers.arxiv_2309_15409
