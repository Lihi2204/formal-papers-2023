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

/-!
# Section 3.2 (Lower Bound Subclaim): Layer-Slice Constraints (`arXiv:2309.15409`)

This module formalizes the layer-slice structural bounds for Subclaim 3.1 (`claim-3k2dom-1.1`,
`main.tex:561-577`) in Section 3.2 of Michael A. Henning, Sandi Klavžar, Elżbieta Kleszcz, and
Monika Pilśniak, *The Sierpiński Domination Number* (`arXiv:2309.15409v1`):

* `le_card_layerSlice_cycleGraph_three_mul_add_two`: $|D_i| \ge k$ for every layer $i$.
* `card_layerSlice_succ_of_card_layerSlice_eq_k`: if $|D_i| = k$, then $x_i \ne y_i$,
  $|D_{i+1}| \ge k + 1$, and $|D_{i-1}| \ge k + 1$.
* `dist_cycleGraph_three_mul_add_two_mod_three_eq_one_iff`: cyclic distance mod 3 in $C_{3k+2}$.
* `subclaim_3_1_mod_three_eq_one_of_card_layerSlice_eq_k`: repaired converse of Subclaim 3.1(a):
  if $|D_i| = k$, then $d_{C_{3k+2}}(x_i, y_i) \equiv 1 \pmod 3$.
* `subclaim_3_1_add_one_le_card_layerSlice_of_mod_three_ne_one`: Subclaim 3.1(b) lower bound:
  if $d_{C_{3k+2}}(x_i, y_i) \not\equiv 1 \pmod 3$, then $|D_i| \ge k + 1$.
* `two_mul_k_add_one_le_add_card_layerSlice`: $|D_i| + |D_{i+1}| \ge 2k + 1$ for every $i$.
-/

public section

namespace Papers.arxiv_2309_15409

open SimpleGraph

/-! ### Subclaim 3.1 Structural Bounds (`claim-3k2dom-1.1`, `main.tex:561-577`) -/

/-- Every layer slice $D_i$ of a dominating set $D$ of $C_n \otimes_f C_{3k+2}$ has cardinality at
least $k$ (`main.tex:561-574`). -/
lemma le_card_layerSlice_cycleGraph_three_mul_add_two {n k : ℕ} [NeZero n]
    {f : Fin n → Fin (3 * k + 2)} {D : Finset (Fin n × Fin (3 * k + 2))}
    (hD : (sierpinskiProduct (cycleGraph n) (cycleGraph (3 * k + 2)) f).IsDominatingSet
      (D : Set (Fin n × Fin (3 * k + 2)))) (i : Fin n) :
    k ≤ (layerSlice D i).card := by
  have h := sub_two_le_three_mul_card_layerSlice_cycleGraph hD i
  omega

lemma add_one_le_card_layerSlice_of_mem_finsetClosedNeighborFinset_add_one
    {n k : ℕ} [NeZero n] {f : Fin n → Fin (3 * k + 2)}
    {D : Finset (Fin n × Fin (3 * k + 2))}
    (hD : (sierpinskiProduct (cycleGraph n) (cycleGraph (3 * k + 2)) f).IsDominatingSet
      (D : Set (Fin n × Fin (3 * k + 2)))) {i : Fin n}
    (hmem : f (i + 1) ∈
      (cycleGraph (3 * k + 2)).finsetClosedNeighborFinset (layerSlice D i)) :
    k + 1 ≤ (layerSlice D i).card := by
  have hsub := isSubsetDominatingSet_layerSlice_cycleGraph hD i
  have hcompl : (({f (i - 1)} : Finset (Fin (3 * k + 2)))ᶜ : Finset (Fin (3 * k + 2))) ⊆
      (cycleGraph (3 * k + 2)).finsetClosedNeighborFinset (layerSlice D i) := by
    intro w hw
    have hw1 : w ≠ f (i - 1) := by simpa using hw
    by_cases hw2 : w = f (i + 1)
    · exact hw2 ▸ hmem
    · have hw' : w ∈ (({f (i - 1), f (i + 1)} : Finset (Fin (3 * k + 2)))ᶜ :
          Finset (Fin (3 * k + 2))) := by
        simp [hw1, hw2]
      have hdom := hsub hw'
      simpa using hdom
  have hcard1 : 3 * k + 1 ≤
      (({f (i - 1)} : Finset (Fin (3 * k + 2)))ᶜ : Finset (Fin (3 * k + 2))).card := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
    omega
  have hcard2 := (Finset.card_le_card hcompl).trans
    (card_finsetClosedNeighborFinset_of_le_cycleGraph le_rfl (layerSlice D i))
  omega

lemma add_one_le_card_layerSlice_of_mem_finsetClosedNeighborFinset_sub_one
    {n k : ℕ} [NeZero n] {f : Fin n → Fin (3 * k + 2)}
    {D : Finset (Fin n × Fin (3 * k + 2))}
    (hD : (sierpinskiProduct (cycleGraph n) (cycleGraph (3 * k + 2)) f).IsDominatingSet
      (D : Set (Fin n × Fin (3 * k + 2)))) {i : Fin n}
    (hmem : f (i - 1) ∈
      (cycleGraph (3 * k + 2)).finsetClosedNeighborFinset (layerSlice D i)) :
    k + 1 ≤ (layerSlice D i).card := by
  have hsub := isSubsetDominatingSet_layerSlice_cycleGraph hD i
  have hcompl : (({f (i + 1)} : Finset (Fin (3 * k + 2)))ᶜ : Finset (Fin (3 * k + 2))) ⊆
      (cycleGraph (3 * k + 2)).finsetClosedNeighborFinset (layerSlice D i) := by
    intro w hw
    have hw2 : w ≠ f (i + 1) := by simpa using hw
    by_cases hw1 : w = f (i - 1)
    · exact hw1 ▸ hmem
    · have hw' : w ∈ (({f (i - 1), f (i + 1)} : Finset (Fin (3 * k + 2)))ᶜ :
          Finset (Fin (3 * k + 2))) := by
        simp [hw1, hw2]
      have hdom := hsub hw'
      simpa using hdom
  have hcard1 : 3 * k + 1 ≤
      (({f (i + 1)} : Finset (Fin (3 * k + 2)))ᶜ : Finset (Fin (3 * k + 2))).card := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
    omega
  have hcard2 := (Finset.card_le_card hcompl).trans
    (card_finsetClosedNeighborFinset_of_le_cycleGraph le_rfl (layerSlice D i))
  omega

private lemma add_one_le_card_layerSlice_of_eq
    {n k : ℕ} [NeZero n] {f : Fin n → Fin (3 * k + 2)}
    {D : Finset (Fin n × Fin (3 * k + 2))}
    (hD : (sierpinskiProduct (cycleGraph n) (cycleGraph (3 * k + 2)) f).IsDominatingSet
      (D : Set (Fin n × Fin (3 * k + 2)))) {i : Fin n}
    (heq : f (i - 1) = f (i + 1)) :
    k + 1 ≤ (layerSlice D i).card := by
  have hsub := isSubsetDominatingSet_layerSlice_cycleGraph hD i
  have hle := card_le_three_mul_card_of_isSubsetDominatingSet_of_le_cycleGraph le_rfl hsub
  have hpair : ({f (i - 1), f (i + 1)} : Finset (Fin (3 * k + 2))) = {f (i + 1)} := by
    simp [heq]
  rw [hpair, Finset.card_compl, Fintype.card_fin, Finset.card_singleton] at hle
  omega

/-- Subclaim 3.1 consequence (`claim-3k2dom-1.1`, `main.tex:561-577`): If $|D_i| = k$ for a
dominating set $D$ of $C_n \otimes_f C_{3k+2}$, then $f(i - 1) \ne f(i + 1)$, both connecting
vertices in layer $i$ are dominated from outside layer $i$, and consequently
$|D_{i+1}| \ge k + 1$ and $|D_{i-1}| \ge k + 1$. -/
lemma card_layerSlice_succ_of_card_layerSlice_eq_k {n k : ℕ} [NeZero n]
    {f : Fin n → Fin (3 * k + 2)} {D : Finset (Fin n × Fin (3 * k + 2))}
    (hD : (sierpinskiProduct (cycleGraph n) (cycleGraph (3 * k + 2)) f).IsDominatingSet
      (D : Set (Fin n × Fin (3 * k + 2)))) {i : Fin n}
    (hi : (layerSlice D i).card = k) :
    f (i - 1) ≠ f (i + 1) ∧
      k + 1 ≤ (layerSlice D (i + 1)).card ∧
      k + 1 ≤ (layerSlice D (i - 1)).card := by
  have hne : f (i - 1) ≠ f (i + 1) := by
    intro heq
    have h := add_one_le_card_layerSlice_of_eq hD heq
    omega
  have hnot_add : f (i + 1) ∉
      (cycleGraph (3 * k + 2)).finsetClosedNeighborFinset (layerSlice D i) := by
    intro hmem
    have h := add_one_le_card_layerSlice_of_mem_finsetClosedNeighborFinset_add_one hD hmem
    omega
  have hnot_sub : f (i - 1) ∉
      (cycleGraph (3 * k + 2)).finsetClosedNeighborFinset (layerSlice D i) := by
    intro hmem
    have h := add_one_le_card_layerSlice_of_mem_finsetClosedNeighborFinset_sub_one hD hmem
    omega
  have hsucc : k + 1 ≤ (layerSlice D (i + 1)).card := by
    rcases mem_or_adj_or_type2_of_isDominatingSet_sierpinskiProduct hD i (f (i + 1)) with
      h1 | ⟨j, hadj, hfj, hfi⟩
    · exfalso
      apply hnot_add
      rw [mem_finsetClosedNeighborFinset]
      exact h1
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | h
      · apply add_one_le_card_layerSlice_of_mem_finsetClosedNeighborFinset_sub_one hD
        rw [add_sub_cancel_right, mem_finsetClosedNeighborFinset]
        exact Or.inl hfi
      · have hj : j = i - 1 := by rw [h, add_sub_cancel_right]
        subst hj
        exact (hne hfj.symm).elim
  have hpred : k + 1 ≤ (layerSlice D (i - 1)).card := by
    rcases mem_or_adj_or_type2_of_isDominatingSet_sierpinskiProduct hD i (f (i - 1)) with
      h1 | ⟨j, hadj, hfj, hfi⟩
    · exfalso
      apply hnot_sub
      rw [mem_finsetClosedNeighborFinset]
      exact h1
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | h
      · exact (hne hfj).elim
      · have hj : j = i - 1 := by rw [h, add_sub_cancel_right]
        subst hj
        apply add_one_le_card_layerSlice_of_mem_finsetClosedNeighborFinset_add_one hD
        rw [sub_add_cancel, mem_finsetClosedNeighborFinset]
        exact Or.inl hfi
  exact ⟨hne, hsucc, hpred⟩

/-- In $C_{3k+2}$, $d(u, v) \equiv 1 \pmod 3$ iff $(u - v).\mathrm{val} \equiv 1 \pmod 3$
and $(v - u).\mathrm{val} \equiv 1 \pmod 3$. -/
lemma dist_cycleGraph_three_mul_add_two_mod_three_eq_one_iff (k : ℕ)
    (u v : Fin (3 * k + 2)) :
    (cycleGraph (3 * k + 2)).dist u v % 3 = 1 ↔
      (u - v).val % 3 = 1 ∧ (v - u).val % 3 = 1 := by
  rw [SimpleGraph.dist_cycleGraph, SimpleGraph.cycleDist_def]
  by_cases huv : u = v
  · subst huv
    simp
  · have : NeZero (3 * k + 2) := ⟨by omega⟩
    have hsum : (u - v) + (v - u) = 0 := by abel
    have h1 : 1 ≤ (u - v).val := by
      by_contra h0
      have hz : u - v = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      exact huv (sub_eq_zero.mp hz)
    have h2 : 1 ≤ (v - u).val := by
      by_contra h0
      have hz : v - u = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      exact huv (sub_eq_zero.mp hz).symm
    have hsum_val : (u - v).val + (v - u).val = 3 * k + 2 := by
      have h0 : ((u - v) + (v - u)).val = 0 := by rw [hsum, Fin.val_zero]
      rw [Fin.val_add] at h0
      have ha := (u - v).isLt
      have hb := (v - u).isLt
      have hlt : (u - v).val + (v - u).val < 2 * (3 * k + 2) := by omega
      obtain ⟨q, hq⟩ := Nat.dvd_iff_mod_eq_zero.mpr h0
      have hq_lt : q < 2 := by
        by_contra hge
        have h2 : 2 ≤ q := by omega
        have hmul : 2 * (3 * k + 2) ≤ (3 * k + 2) * q := by
          rw [Nat.mul_comm (3 * k + 2) q]
          exact Nat.mul_le_mul_right (3 * k + 2) h2
        omega
      by_cases hq0 : q = 0
      · rw [hq0, mul_zero] at hq
        omega
      · have hq1 : q = 1 := by omega
        rw [hq1, mul_one] at hq
        exact hq
    omega

/-- Repaired converse of Subclaim 3.1(a) (`claim-3k2dom-1.1`, `main.tex:561-574`): If $|D_i| = k$
for a dominating set $D$ of $C_n \otimes_f C_{3k+2}$, then the cyclic distance between
$x_i = f(i + 1)$ and $y_i = f(i - 1)$ in $C_{3k+2}$ satisfies $d(x_i, y_i) \equiv 1 \pmod 3$.
(See `subclaim_3_1_a_counterexample` for why the literal forward implication fails.) -/
theorem subclaim_3_1_mod_three_eq_one_of_card_layerSlice_eq_k {n k : ℕ} [NeZero n]
    (hk : 1 ≤ k) {f : Fin n → Fin (3 * k + 2)} {D : Finset (Fin n × Fin (3 * k + 2))}
    (hD : (sierpinskiProduct (cycleGraph n) (cycleGraph (3 * k + 2)) f).IsDominatingSet
      (D : Set (Fin n × Fin (3 * k + 2)))) {i : Fin n}
    (hi : (layerSlice D i).card = k) :
    (cycleGraph (3 * k + 2)).dist (f (i + 1)) (f (i - 1)) % 3 = 1 := by
  have : NeZero (3 * k + 2) := ⟨by omega⟩
  rw [dist_cycleGraph_three_mul_add_two_mod_three_eq_one_iff]
  let x := f (i - 1)
  let y := f (i + 1)
  have hne : x ≠ y := (card_layerSlice_succ_of_card_layerSlice_eq_k hD hi).1
  have hx_not : x ∉ (cycleGraph (3 * k + 2)).finsetClosedNeighborFinset (layerSlice D i) := by
    intro hmem
    have h := add_one_le_card_layerSlice_of_mem_finsetClosedNeighborFinset_sub_one hD hmem
    omega
  have hy_not : y ∉ (cycleGraph (3 * k + 2)).finsetClosedNeighborFinset (layerSlice D i) := by
    intro hmem
    have h := add_one_le_card_layerSlice_of_mem_finsetClosedNeighborFinset_add_one hD hmem
    omega
  let d := (y - x).val
  have hd_lt : d < 3 * k + 2 := (y - x).isLt
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hzero : y - x = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    exact hne (sub_eq_zero.mp hzero).symm
  let D₁ := (layerSlice D i).filter fun u ↦ (u - x).val < d
  let D₂ := (layerSlice D i).filter fun u ↦ ¬ (u - x).val < d
  have hD_sum : D₁.card + D₂.card = k :=
    (Finset.card_filter_add_card_filter_not _).trans hi
  have hu_ne : ∀ u ∈ layerSlice D i, (u - x).val ≠ 0 ∧ (u - x).val ≠ d := by
    intro u hu
    refine ⟨fun h0 ↦ ?_, fun hd ↦ ?_⟩
    · have hux : u - x = 0 := Fin.ext h0
      have : u = x := sub_eq_zero.mp hux
      exact hx_not (by rw [mem_finsetClosedNeighborFinset]; exact Or.inl (this ▸ hu))
    · have huy : u - x = y - x := Fin.ext hd
      have : u = y := sub_left_inj.mp huy
      exact hy_not (by rw [mem_finsetClosedNeighborFinset]; exact Or.inl (this ▸ hu))
  have hsub := isSubsetDominatingSet_layerSlice_cycleGraph hD i
  let Q₁ : Finset (Fin (3 * k + 2)) :=
    (Finset.univ : Finset (Fin (d - 1))).image fun j ↦ x + ⟨j.val + 1, by omega⟩
  let Q₂ : Finset (Fin (3 * k + 2)) :=
    (Finset.univ : Finset (Fin (3 * k + 1 - d))).image fun j ↦ x + ⟨d + 1 + j.val, by omega⟩
  have hQ₁_card : Q₁.card = d - 1 := by
    dsimp [Q₁]
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro a b hab
    have h1 : (⟨a.val + 1, by omega⟩ : Fin (3 * k + 2)) = ⟨b.val + 1, by omega⟩ :=
      add_left_cancel hab
    have h2 : a.val + 1 = b.val + 1 := congrArg Fin.val h1
    exact Fin.ext (by omega)
  have hQ₂_card : Q₂.card = 3 * k + 1 - d := by
    dsimp [Q₂]
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro a b hab
    have h1 : (⟨d + 1 + a.val, by omega⟩ : Fin (3 * k + 2)) = ⟨d + 1 + b.val, by omega⟩ :=
      add_left_cancel hab
    have h2 : d + 1 + a.val = d + 1 + b.val := congrArg Fin.val h1
    exact Fin.ext (by omega)
  have hval_step : ∀ u w : Fin (3 * k + 2), (cycleGraph (3 * k + 2)).Adj u w →
      (u - x).val ≠ 0 → (u - x).val ≠ d →
      1 ≤ (w - x).val → (w - x).val < d → (u - x).val < d := by
    intro u w hadj hu0 hud hw1 hwd
    have hm : 3 ≤ 3 * k + 2 := by omega
    have h1 : (1 : Fin (3 * k + 2)).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | h
    · have hwx : u + 1 - x = (u - x) + 1 := by abel
      have hult : (u - x).val < 3 * k + 2 := (u - x).isLt
      by_cases htop : (u - x).val + 1 = 3 * k + 2
      · have hval : ((u - x) + 1).val = 0 := by
          rw [Fin.val_add, h1, htop, Nat.mod_self]
        rw [hwx, hval] at hw1
        omega
      · have hval : ((u - x) + 1).val = (u - x).val + 1 := by
          rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]
        rw [hwx, hval] at hwd
        omega
    · have hux : u - x = (w - x) + 1 := by rw [h]; abel
      have hval : ((w - x) + 1).val = (w - x).val + 1 := by
        rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]
      rw [hux, hval] at hud ⊢
      omega
  have hval_step2 : ∀ u w : Fin (3 * k + 2), (cycleGraph (3 * k + 2)).Adj u w →
      (u - x).val ≠ 0 → (u - x).val ≠ d →
      d < (w - x).val → ¬ (u - x).val < d := by
    intro u w hadj hu0 hud hwd hlt
    have hm : 3 ≤ 3 * k + 2 := by omega
    have h1 : (1 : Fin (3 * k + 2)).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | h
    · have hwx : u + 1 - x = (u - x) + 1 := by abel
      have hval : ((u - x) + 1).val = (u - x).val + 1 := by
        rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]
      rw [hwx, hval] at hwd
      omega
    · have hux : u - x = (w - x) + 1 := by rw [h]; abel
      have hwlt : (w - x).val < 3 * k + 2 := (w - x).isLt
      by_cases htop : (w - x).val + 1 = 3 * k + 2
      · have hval : ((w - x) + 1).val = 0 := by
          rw [Fin.val_add, h1, htop, Nat.mod_self]
        rw [hux, hval] at hu0
        exact hu0 rfl
      · have hval : ((w - x) + 1).val = (w - x).val + 1 := by
          rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]
        rw [hux, hval] at hlt
        omega
  have hdom₁ : (cycleGraph (3 * k + 2)).IsSubsetDominatingSet (Q₁ : Set _) (D₁ : Set _) := by
    rw [isSubsetDominatingSet_iff]
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
    have hw_sub : (x + ⟨j.val + 1, by omega⟩ - x).val = j.val + 1 := by
      rw [add_sub_cancel_left]
    have hwx : x + ⟨j.val + 1, by omega⟩ ≠ x := by
      intro hEq
      rw [hEq, sub_self, Fin.val_zero] at hw_sub
      omega
    have hwy : x + ⟨j.val + 1, by omega⟩ ≠ y := by
      intro hEq
      have hd_eq : (y - x).val = d := rfl
      rw [hEq, hd_eq] at hw_sub
      have := j.isLt
      omega
    have hcompl : x + ⟨j.val + 1, by omega⟩ ∈
        (({x, y} : Finset (Fin (3 * k + 2)))ᶜ : Finset (Fin (3 * k + 2))) := by
      simp [hwx, hwy]
    rcases (isSubsetDominatingSet_iff _ _ _).mp hsub _ hcompl with hmem | ⟨u, hu, hadj⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨hmem, by rw [hw_sub]; have := j.isLt; omega⟩)
    · refine Or.inr ⟨u, Finset.mem_filter.mpr ⟨hu, ?_⟩, hadj⟩
      exact hval_step u _ hadj (hu_ne u hu).1 (hu_ne u hu).2
        (by rw [hw_sub]; omega) (by rw [hw_sub]; have := j.isLt; omega)
  have hdom₂ : (cycleGraph (3 * k + 2)).IsSubsetDominatingSet (Q₂ : Set _) (D₂ : Set _) := by
    rw [isSubsetDominatingSet_iff]
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
    have hw_sub : (x + ⟨d + 1 + j.val, by omega⟩ - x).val = d + 1 + j.val := by
      rw [add_sub_cancel_left]
    have hwx : x + ⟨d + 1 + j.val, by omega⟩ ≠ x := by
      intro hEq
      rw [hEq, sub_self, Fin.val_zero] at hw_sub
      omega
    have hwy : x + ⟨d + 1 + j.val, by omega⟩ ≠ y := by
      intro hEq
      have hd_eq : (y - x).val = d := rfl
      rw [hEq, hd_eq] at hw_sub
      omega
    have hcompl : x + ⟨d + 1 + j.val, by omega⟩ ∈
        (({x, y} : Finset (Fin (3 * k + 2)))ᶜ : Finset (Fin (3 * k + 2))) := by
      simp [hwx, hwy]
    rcases (isSubsetDominatingSet_iff _ _ _).mp hsub _ hcompl with hmem | ⟨u, hu, hadj⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨hmem, by rw [hw_sub]; omega⟩)
    · refine Or.inr ⟨u, Finset.mem_filter.mpr ⟨hu, ?_⟩, hadj⟩
      exact hval_step2 u _ hadj (hu_ne u hu).1 (hu_ne u hu).2 (by rw [hw_sub]; omega)
  have hle₁ := card_le_three_mul_card_of_isSubsetDominatingSet_of_le_cycleGraph le_rfl hdom₁
  have hle₂ := card_le_three_mul_card_of_isSubsetDominatingSet_of_le_cycleGraph le_rfl hdom₂
  rw [hQ₁_card] at hle₁
  rw [hQ₂_card] at hle₂
  have hxy_val : (x - y).val = 3 * k + 2 - d := by
    have hsum1 : (y - x) + (x - y) = 0 := by abel
    have hsum2 : (y - x) + ⟨3 * k + 2 - d, by omega⟩ = 0 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_zero]
      have hd_eq : (y - x).val = d := rfl
      rw [hd_eq, Nat.add_sub_of_le (by omega), Nat.mod_self]
    have hEq : x - y = ⟨3 * k + 2 - d, by omega⟩ :=
      add_left_cancel (hsum1.trans hsum2.symm)
    exact congrArg Fin.val hEq
  change d % 3 = 1 ∧ (x - y).val % 3 = 1
  rw [hxy_val]
  omega

/-- Subclaim 3.1(b) lower bound (`claim-3k2dom-1.1`, `main.tex:566`): For any dominating set $D$
of $C_n \otimes_f C_{3k+2}$, if $d(x_i, y_i) \not\equiv 1 \pmod 3$, then $|D_i| \ge k + 1$. -/
theorem subclaim_3_1_add_one_le_card_layerSlice_of_mod_three_ne_one {n k : ℕ} [NeZero n]
    (hk : 1 ≤ k) {f : Fin n → Fin (3 * k + 2)} {D : Finset (Fin n × Fin (3 * k + 2))}
    (hD : (sierpinskiProduct (cycleGraph n) (cycleGraph (3 * k + 2)) f).IsDominatingSet
      (D : Set (Fin n × Fin (3 * k + 2)))) {i : Fin n}
    (hmod : (cycleGraph (3 * k + 2)).dist (f (i + 1)) (f (i - 1)) % 3 ≠ 1) :
    k + 1 ≤ (layerSlice D i).card := by
  have hge := le_card_layerSlice_cycleGraph_three_mul_add_two hD i
  by_contra hlt
  have heq : (layerSlice D i).card = k := by omega
  exact hmod (subclaim_3_1_mod_three_eq_one_of_card_layerSlice_eq_k hk hD heq)

/-- Any two consecutive layer slices of a dominating set $D$ of $C_n \otimes_f C_{3k+2}$ have
combined cardinality at least $2k + 1$ (`main.tex:576`). -/
lemma two_mul_k_add_one_le_add_card_layerSlice {n k : ℕ} [NeZero n]
    {f : Fin n → Fin (3 * k + 2)} {D : Finset (Fin n × Fin (3 * k + 2))}
    (hD : (sierpinskiProduct (cycleGraph n) (cycleGraph (3 * k + 2)) f).IsDominatingSet
      (D : Set (Fin n × Fin (3 * k + 2)))) (i : Fin n) :
    2 * k + 1 ≤ (layerSlice D i).card + (layerSlice D (i + 1)).card := by
  have hi := le_card_layerSlice_cycleGraph_three_mul_add_two hD i
  have hi1 := le_card_layerSlice_cycleGraph_three_mul_add_two hD (i + 1)
  by_cases heq : (layerSlice D i).card = k
  · have hsucc := (card_layerSlice_succ_of_card_layerSlice_eq_k hD heq).2.1
    omega
  · omega

end Papers.arxiv_2309_15409
