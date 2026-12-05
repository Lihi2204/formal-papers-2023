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

public import Papers.arxiv_2309_15409.CycleModTwoSubclaim

/-!
# Section 3.2 (Lower Bound): Subclaim 3.1(b), Counterexample, and Claim 3 (`arXiv:2309.15409`)

This module formalizes Subclaim 3.1(b) (`claim-3k2dom-1.1`, `main.tex:566`), the counterexample to
literal Subclaim 3.1(a) (`main.tex:565`), the $k + 2$ layer-slice witness (`main.tex:570, 576`),
and Claim 3 (`claim-3k2dom-1`, `main.tex:546-577`) in Section 3.2 of Michael A. Henning,
Sandi Klavžar, Elżbieta Kleszcz, and Monika Pilśniak, *The Sierpiński Domination Number*
(`arXiv:2309.15409v1`):

* `exists_gammaSet_mem_cycleGraph_three_mul_add_two_of_dist_mod_three_ne_one` and
  `subclaim_3_1_b_card_layerSlice_eq_add_one`: exact literal Subclaim 3.1(b) for $\gamma$-sets.
* `subclaim31CounterexampleF` and `subclaim_3_1_a_counterexample`: refutes literal
  Subclaim 3.1(a) even on $\gamma$-sets using $C_4 \otimes_f C_5$.
* `sliceAddTwoExampleF` and `layerSlice_eq_add_two_gammaSet_example`: witnesses a $\gamma$-set
  of $C_5 \otimes_f C_5$ having $|D_0| = |D_2| = k = 1$ and $|D_1| = k + 2 = 3$ when
  $d_{C_5}(x_1, y_1) \equiv 1 \pmod 3$ (`main.tex:570, 576`).
* `claim_3_le_sierpinskiDominationNumber_cycleGraph_three_mul_add_two`:
  $\gamma_{\mathrm{S}}(C_n, C_{3k+2}) \ge kn + \lfloor n / 2 \rfloor$.
-/

public section

namespace Papers.arxiv_2309_15409

open SimpleGraph

/-! ### Subclaim 3.1(b) for $\gamma$-sets (`claim-3k2dom-1.1`, `main.tex:566`) -/

private lemma val_add_one_eq_mod' {m : ℕ} [NeZero m] (hm : 3 ≤ m) (u : Fin m) :
    (u + 1).val = (u.val + 1) % m := by
  have h1 : (1 : Fin m).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]

private lemma cycleGraph_adj_add_mk_succ' {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (x : Fin m) {t : ℕ} (ht : t + 1 < m) :
    (cycleGraph m).Adj (x + ⟨t, by omega⟩) (x + ⟨t + 1, ht⟩) := by
  have h : x + ⟨t + 1, ht⟩ = (x + ⟨t, by omega⟩) + 1 := by
    rw [add_assoc]
    congr 1
    ext
    rw [val_add_one_eq_mod' hm, Nat.mod_eq_of_lt ht]
  rw [h]
  exact TauCeti.cycleGraph_adj_add_one hm (x + ⟨t, by omega⟩)

private lemma cycleGraph_adj_add_mk_last' {m : ℕ} [NeZero m] (hm : 3 ≤ m) (x : Fin m) :
    (cycleGraph m).Adj (x + ⟨m - 1, by omega⟩) x := by
  have h : (x + ⟨m - 1, by omega⟩) + 1 = x := by
    have h0 : (⟨m - 1, by omega⟩ : Fin m) + 1 = 0 := by
      ext
      rw [val_add_one_eq_mod' hm, Fin.val_zero]
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1, Nat.mod_self]
    rw [add_assoc, h0, add_zero]
  simpa [h] using TauCeti.cycleGraph_adj_add_one hm (x + ⟨m - 1, by omega⟩)

private def step3Finset2 (k : ℕ) (x : Fin (3 * k + 2)) (a r : ℕ) :
    Finset (Fin (3 * k + 2)) :=
  ((Finset.range r).filter fun j ↦ 3 * j + a < 3 * k + 2).attach.image fun ⟨j, hj⟩ ↦
    x + ⟨3 * j + a, (Finset.mem_filter.mp hj).2⟩

private lemma card_step3Finset2_le (k : ℕ) (x : Fin (3 * k + 2)) (a r : ℕ) :
    (step3Finset2 k x a r).card ≤ r := by
  unfold step3Finset2
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_attach]
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma mem_step3Finset2_of_lt {k : ℕ} (x : Fin (3 * k + 2)) {a r j : ℕ}
    (hj : j < r) (hlt : 3 * j + a < 3 * k + 2) :
    x + ⟨3 * j + a, hlt⟩ ∈ step3Finset2 k x a r := by
  unfold step3Finset2
  have hmem : j ∈ (Finset.range r).filter fun j ↦ 3 * j + a < 3 * k + 2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hlt⟩
  exact Finset.mem_image.mpr ⟨⟨j, hmem⟩, Finset.mem_attach _ _, rfl⟩

private lemma exists_mem_or_adj_step3Finset2 {k a r t : ℕ} (hk : 1 ≤ k)
    (hr : ∀ j < r, 3 * j + a < 3 * k + 2) (x : Fin (3 * k + 2))
    (ht : t < 3 * k + 2) (hlo : a ≤ t + 1) (hhi : t + 2 ≤ 3 * r + a) :
    x + ⟨t, ht⟩ ∈ step3Finset2 k x a r ∨
      ∃ u ∈ step3Finset2 k x a r, (cycleGraph (3 * k + 2)).Adj u (x + ⟨t, ht⟩) := by
  have : NeZero (3 * k + 2) := ⟨by omega⟩
  have hm : 3 ≤ 3 * k + 2 := by omega
  let j := (t + 1 - a) / 3
  have hj : j < r := by omega
  have hja : 3 * j + a < 3 * k + 2 := hr j hj
  have hmem : x + ⟨3 * j + a, hja⟩ ∈ step3Finset2 k x a r :=
    mem_step3Finset2_of_lt x hj hja
  have hcases : t + 1 = 3 * j + a ∨ t = 3 * j + a ∨ t = 3 * j + a + 1 := by omega
  rcases hcases with h1 | h2 | h3
  · right
    refine ⟨x + ⟨3 * j + a, hja⟩, hmem, ?_⟩
    have hEq : (⟨3 * j + a, hja⟩ : Fin (3 * k + 2)) = ⟨t + 1, by omega⟩ := Fin.ext h1.symm
    rw [hEq]
    exact (cycleGraph_adj_add_mk_succ' hm x (by omega)).symm
  · left
    have hEq : (⟨t, ht⟩ : Fin (3 * k + 2)) = ⟨3 * j + a, hja⟩ := Fin.ext h2
    simpa [hEq] using hmem
  · right
    refine ⟨x + ⟨3 * j + a, hja⟩, hmem, ?_⟩
    have hEq : (⟨t, ht⟩ : Fin (3 * k + 2)) = ⟨(3 * j + a) + 1, by omega⟩ := Fin.ext h3
    rw [hEq]
    exact cycleGraph_adj_add_mk_succ' hm x (by omega)

/-- For $k \ge 1$ and $x, y \in V(C_{3k+2})$ with $d(x, y) \not\equiv 1 \pmod 3$, there exists a
$\gamma$-set of $C_{3k+2}$ of size $k + 1$ containing both $x$ and $y$ (`main.tex:566`). -/
lemma exists_gammaSet_mem_cycleGraph_three_mul_add_two_of_dist_mod_three_ne_one {k : ℕ}
    (hk : 1 ≤ k) {x y : Fin (3 * k + 2)}
    (hmod : (cycleGraph (3 * k + 2)).dist x y % 3 ≠ 1) :
    ∃ D : Finset (Fin (3 * k + 2)),
      (cycleGraph (3 * k + 2)).IsDominatingSet (D : Set (Fin (3 * k + 2))) ∧
        D.card = k + 1 ∧ x ∈ D ∧ y ∈ D := by
  have : NeZero (3 * k + 2) := ⟨by omega⟩
  have hm : 3 ≤ 3 * k + 2 := by omega
  have hdom_eq : (cycleGraph (3 * k + 2)).dominationNumber = k + 1 := by
    rw [dominationNumber_cycleGraph]
    omega
  by_cases hxy : x = y
  · subst hxy
    let D : Finset (Fin (3 * k + 2)) := insert x (step3Finset2 k x 2 k)
    have hdom : (cycleGraph (3 * k + 2)).IsDominatingSet (D : Set (Fin (3 * k + 2))) := by
      intro w hwD
      let t := (w - x).val
      have ht : t < 3 * k + 2 := (w - x).isLt
      have hw : w = x + ⟨t, ht⟩ := (add_sub_cancel x w).symm
      rw [hw] at hwD ⊢
      have ht0 : t ≠ 0 := by
        intro h0
        have hz : (⟨t, ht⟩ : Fin (3 * k + 2)) = 0 := Fin.ext h0
        exact hwD (by simp [D, hz])
      have hcases : t = 1 ∨ (2 ≤ t ∧ t ≤ 3 * k) ∨ t = 3 * k + 1 := by omega
      rcases hcases with h1 | ⟨hlo, hhi⟩ | hlast
      · refine ⟨x, by simp [D], ?_⟩
        have hEq : (⟨t, ht⟩ : Fin (3 * k + 2)) = ⟨0 + 1, by omega⟩ := Fin.ext (by omega)
        rw [hEq]
        simpa using (cycleGraph_adj_add_mk_succ' hm x (t := 0) (by omega)).symm
      · rcases exists_mem_or_adj_step3Finset2 (a := 2) (r := k) hk (by omega) x ht
            (by omega) (by omega) with hmem | ⟨u, hu, hadj⟩
        · exact (hwD (Finset.mem_insert_of_mem hmem)).elim
        · exact ⟨u, Finset.mem_insert_of_mem hu, hadj.symm⟩
      · refine ⟨x, by simp [D], ?_⟩
        have hEq : (⟨t, ht⟩ : Fin (3 * k + 2)) = ⟨(3 * k + 2) - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hEq]
        exact cycleGraph_adj_add_mk_last' hm x
    have hle : D.card ≤ k + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (card_step3Finset2_le k x 2 k) 1)
    have hge : k + 1 ≤ D.card := by
      rw [← hdom_eq]
      exact (cycleGraph (3 * k + 2)).dominationNumber_le_of_isDominatingSet hdom
    exact ⟨D, hdom, le_antisymm hle hge, by simp [D], by simp [D]⟩
  · have hmod' : (x - y).val % 3 ≠ 1 ∨ (y - x).val % 3 ≠ 1 := by
      rwa [ne_eq, dist_cycleGraph_three_mul_add_two_mod_three_eq_one_iff, not_and_or] at hmod
    let d := (y - x).val
    have hd_lt : d < 3 * k + 2 := (y - x).isLt
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hz : y - x = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      exact hxy (sub_eq_zero.mp hz).symm
    have hy : y = x + ⟨d, hd_lt⟩ := (add_sub_cancel x y).symm
    have hxy_val : (x - y).val = 3 * k + 2 - d := by
      have h1 : (y - x) + (x - y) = 0 := by abel
      have h2 : (y - x) + ⟨3 * k + 2 - d, by omega⟩ = 0 := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_zero]
        have hd_eq : (y - x).val = d := rfl
        rw [hd_eq, Nat.add_sub_of_le (by omega), Nat.mod_self]
      exact congrArg Fin.val (add_left_cancel (h1.trans h2.symm))
    have hmod_d : d % 3 ≠ 1 ∧ (3 * k + 2 - d) % 3 ≠ 1 := by
      change ((x - y).val % 3 ≠ 1 ∨ d % 3 ≠ 1) at hmod'
      rw [hxy_val] at hmod'
      omega
    let arc : Fin (3 * k + 2) → ℕ → Finset (Fin (3 * k + 2)) := fun z L ↦
      step3Finset2 k z 3 ((L - 1) / 3)
    let D : Finset (Fin (3 * k + 2)) := insert x (insert y (arc x d ∪ arc y (3 * k + 2 - d)))
    have hle : D.card ≤ k + 1 := by
      have ha : D.card ≤ (insert y (arc x d ∪ arc y (3 * k + 2 - d))).card + 1 :=
        Finset.card_insert_le _ _
      have hb := Finset.card_insert_le y (arc x d ∪ arc y (3 * k + 2 - d))
      have h2 := Finset.card_union_le (arc x d) (arc y (3 * k + 2 - d))
      have h3 : (arc x d).card ≤ (d - 1) / 3 := card_step3Finset2_le k x 3 ((d - 1) / 3)
      have h4 : (arc y (3 * k + 2 - d)).card ≤ (3 * k + 2 - d - 1) / 3 :=
        card_step3Finset2_le k y 3 ((3 * k + 2 - d - 1) / 3)
      omega
    have hdom : (cycleGraph (3 * k + 2)).IsDominatingSet (D : Set (Fin (3 * k + 2))) := by
      intro w hwD
      let t := (w - x).val
      have ht : t < 3 * k + 2 := (w - x).isLt
      have hw : w = x + ⟨t, ht⟩ := (add_sub_cancel x w).symm
      rw [hw] at hwD ⊢
      have ht0 : t ≠ 0 := by
        intro h0
        have hz : (⟨t, ht⟩ : Fin (3 * k + 2)) = 0 := Fin.ext h0
        exact hwD (by simp [D, hz])
      have htd : t ≠ d := by
        intro hd
        have hEq : (⟨t, ht⟩ : Fin (3 * k + 2)) = ⟨d, hd_lt⟩ := Fin.ext hd
        exact hwD (by simp [D, hy, hEq])
      have hcases : t = 1 ∨ (2 ≤ t ∧ t + 2 ≤ d) ∨ t + 1 = d ∨ t = d + 1 ∨
          (d + 2 ≤ t ∧ t + 1 < 3 * k + 2) ∨ t = 3 * k + 1 := by omega
      rcases hcases with h1 | ⟨hlo, hhi⟩ | hdm1 | hdp1 | ⟨hlo2, hhi2⟩ | hlast
      · refine ⟨x, by simp [D], ?_⟩
        have hEq : (⟨t, ht⟩ : Fin (3 * k + 2)) = ⟨0 + 1, by omega⟩ := Fin.ext (by omega)
        rw [hEq]
        simpa using (cycleGraph_adj_add_mk_succ' hm x (t := 0) (by omega)).symm
      · have hr1 : ∀ j < (d - 1) / 3, 3 * j + 3 < 3 * k + 2 := fun j hj ↦ by omega
        have hhi1 : t + 2 ≤ 3 * ((d - 1) / 3) + 3 := by omega
        rcases exists_mem_or_adj_step3Finset2 (a := 3) (r := (d - 1) / 3) hk hr1 x ht
            (by omega) hhi1 with hmem | ⟨u, hu, hadj⟩
        · exact (hwD (by simp [D, arc, hmem])).elim
        · exact ⟨u, by simp [D, arc, hu], hadj.symm⟩
      · refine ⟨y, by simp [D], ?_⟩
        have hEq : (⟨d, hd_lt⟩ : Fin (3 * k + 2)) = ⟨t + 1, by omega⟩ := Fin.ext hdm1.symm
        rw [hy, hEq]
        exact cycleGraph_adj_add_mk_succ' hm x (by omega)
      · refine ⟨y, by simp [D], ?_⟩
        have h01 : 0 + 1 < 3 * k + 2 := by omega
        have hEq : x + ⟨t, ht⟩ = y + ⟨0 + 1, h01⟩ := by
          rw [hy, add_assoc]
          congr 1
          ext
          rw [Fin.val_add]
          dsimp
          rw [Nat.mod_eq_of_lt (show 1 < 3 * k + 2 by omega), Nat.mod_eq_of_lt (by omega)]
          exact hdp1
        rw [hEq]
        simpa using (cycleGraph_adj_add_mk_succ' hm y (t := 0) h01).symm
      · have hs_lt : t - d < 3 * k + 2 := by omega
        have hw_y : x + ⟨t, ht⟩ = y + ⟨t - d, hs_lt⟩ := by
          rw [hy, add_assoc]
          congr 1
          ext
          rw [Fin.val_add]
          dsimp
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hw_y] at hwD ⊢
        have hr2 : ∀ j < (3 * k + 2 - d - 1) / 3, 3 * j + 3 < 3 * k + 2 := fun j hj ↦ by omega
        have hhi2' : t - d + 2 ≤ 3 * ((3 * k + 2 - d - 1) / 3) + 3 := by omega
        rcases exists_mem_or_adj_step3Finset2 (a := 3) (r := (3 * k + 2 - d - 1) / 3) hk hr2
            y hs_lt (by omega) hhi2' with hmem | ⟨u, hu, hadj⟩
        · exact (hwD (by simp [D, arc, hmem])).elim
        · exact ⟨u, by simp [D, arc, hu], hadj.symm⟩
      · refine ⟨x, by simp [D], ?_⟩
        have hEq : (⟨t, ht⟩ : Fin (3 * k + 2)) = ⟨(3 * k + 2) - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hEq]
        exact cycleGraph_adj_add_mk_last' hm x
    have hge : k + 1 ≤ D.card := by
      rw [← hdom_eq]
      exact (cycleGraph (3 * k + 2)).dominationNumber_le_of_isDominatingSet hdom
    exact ⟨D, hdom, le_antisymm hle hge, by simp [D], by simp [D]⟩

/-- Literal Subclaim 3.1(b) (`claim-3k2dom-1.1`, `main.tex:566`): For any $\gamma$-set $D$ of
$C_n \otimes_f C_{3k+2}$ and any $i \in \mathrm{Fin}\ n$, if
$d_{C_{3k+2}}(x_i, y_i) \not\equiv 1 \pmod 3$, then $|D_i| = k + 1$. -/
theorem subclaim_3_1_b_card_layerSlice_eq_add_one {n k : ℕ} [NeZero n] (hk : 1 ≤ k)
    {f : Fin n → Fin (3 * k + 2)} {D : Finset (Fin n × Fin (3 * k + 2))}
    (hD : (sierpinskiProduct (cycleGraph n) (cycleGraph (3 * k + 2)) f).IsDominatingSet
      (D : Set (Fin n × Fin (3 * k + 2))))
    (hcard : D.card =
      (sierpinskiProduct (cycleGraph n) (cycleGraph (3 * k + 2)) f).dominationNumber)
    {i : Fin n}
    (hmod : (cycleGraph (3 * k + 2)).dist (f (i + 1)) (f (i - 1)) % 3 ≠ 1) :
    (layerSlice D i).card = k + 1 := by
  have hge := subclaim_3_1_add_one_le_card_layerSlice_of_mod_three_ne_one hk hD hmod
  obtain ⟨S, hS, hS_card, hSx, hSy⟩ :=
    exists_gammaSet_mem_cycleGraph_three_mul_add_two_of_dist_mod_three_ne_one hk hmod
  let D' : Fin n → Finset (Fin (3 * k + 2)) := fun j ↦ if j = i then S else layerSlice D j
  have hD'_dom : (sierpinskiProduct (cycleGraph n) (cycleGraph (3 * k + 2)) f).IsDominatingSet
      (layerBiUnion D' : Set (Fin n × Fin (3 * k + 2))) := by
    rw [isDominatingSet_layerBiUnion_iff]
    intro j w
    by_cases hji : j = i
    · subst hji
      by_cases hw : w ∈ S
      · exact Or.inl (Or.inl (by simp [D', hw]))
      · obtain ⟨u, hu, hadj⟩ := hS w hw
        exact Or.inl (Or.inr ⟨u, by simp only [D', ↓reduceIte]; exact Finset.mem_coe.mp hu,
          hadj.symm⟩)
    · rcases mem_or_adj_or_type2_of_isDominatingSet_sierpinskiProduct hD j w with
        (hmem | ⟨u, hu, hadj⟩) | ⟨j', hadj, rfl, hmem⟩
      · exact Or.inl (Or.inl (by simp [D', hji, hmem]))
      · exact Or.inl (Or.inr ⟨u, by simp [D', hji, hu], hadj⟩)
      · refine Or.inr ⟨j', hadj, rfl, ?_⟩
        by_cases hj'i : j' = i
        · subst hj'i
          simp only [D', ↓reduceIte]
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj.symm with rfl | hEq
          · exact hSx
          · have hj_eq : j = j' - 1 := by rw [hEq, add_sub_cancel_right]
            simpa [hj_eq] using hSy
        · simp [D', hj'i, hmem]
  have hle_prod := (sierpinskiProduct (cycleGraph n) (cycleGraph (3 * k + 2))
    f).dominationNumber_le_of_isDominatingSet hD'_dom
  rw [← hcard, card_layerBiUnion, ← sum_card_layerSlice D] at hle_prod
  have hsplit_D : ∑ j : Fin n, (layerSlice D j).card =
      (layerSlice D i).card + ∑ j ∈ Finset.univ.erase i, (layerSlice D j).card := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hsplit_D' : ∑ j : Fin n, (D' j).card =
      S.card + ∑ j ∈ Finset.univ.erase i, (layerSlice D j).card := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [D', ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp [hne]
  rw [hsplit_D, hsplit_D', hS_card] at hle_prod
  omega

/-! ### Counterexample, $k + 2$ Slice Witness, and Claim 3 (`main.tex:546-577`) -/

/-- Witness function $f : \mathrm{Fin}\ 4 \to \mathrm{Fin}\ 5$ with $f(0) = f(1) = 0$ and
$f(2) = f(3) = 1$ for `subclaim_3_1_a_counterexample`. -/
def subclaim31CounterexampleF (i : Fin 4) : Fin 5 :=
  if i.val < 2 then 0 else 1

/-- Counterexample showing that the literal forward implication of Subclaim 3.1(a)
(`claim-3k2dom-1.1`, `main.tex:565`) fails: for $G = C_4$, $H = C_5$ ($n = 4$, $k = 1$), and
$f = (0, 0, 1, 1)$, every layer $i \in \mathrm{Fin}\ 4$ has connecting vertices $x_i = f(i + 1)$
and $y_i = f(i - 1)$ at distance $d_{C_5}(x_i, y_i) = 1 \equiv 1 \pmod 3$, yet every dominating set
$D$ of $C_4 \otimes_f C_5$ (and in particular every $\gamma$-set) has some layer $i$ with
$|D_i| \ge 2 \ne 1$. The repaired converse (`subclaim_3_1_mod_three_eq_one_of_card_layerSlice_eq_k`
and `card_layerSlice_succ_of_card_layerSlice_eq_k`) suffices for Claim 3. -/
theorem subclaim_3_1_a_counterexample :
    (∀ i : Fin 4,
      (cycleGraph 5).dist (subclaim31CounterexampleF (i + 1))
        (subclaim31CounterexampleF (i - 1)) = 1) ∧
    (∀ D : Finset (Fin 4 × Fin 5),
      (sierpinskiProduct (cycleGraph 4) (cycleGraph 5)
        subclaim31CounterexampleF).IsDominatingSet (D : Set (Fin 4 × Fin 5)) →
      ∃ i : Fin 4, 2 ≤ (layerSlice D i).card) ∧
    (∃ D : Finset (Fin 4 × Fin 5),
      (sierpinskiProduct (cycleGraph 4) (cycleGraph 5)
        subclaim31CounterexampleF).IsDominatingSet (D : Set (Fin 4 × Fin 5)) ∧
      D.card = (sierpinskiProduct (cycleGraph 4) (cycleGraph 5)
        subclaim31CounterexampleF).dominationNumber ∧
      ∃ i : Fin 4,
        (cycleGraph 5).dist (subclaim31CounterexampleF (i + 1))
          (subclaim31CounterexampleF (i - 1)) % 3 = 1 ∧
        (layerSlice D i).card ≠ 1) := by
  have hdist : ∀ i : Fin 4,
      (cycleGraph 5).dist (subclaim31CounterexampleF (i + 1))
        (subclaim31CounterexampleF (i - 1)) = 1 := by
    intro i
    rw [SimpleGraph.dist_eq_one_iff_adj, cycleGraph_adj']
    fin_cases i <;> decide
  have hdom : ∀ D : Finset (Fin 4 × Fin 5),
      (sierpinskiProduct (cycleGraph 4) (cycleGraph 5)
        subclaim31CounterexampleF).IsDominatingSet (D : Set (Fin 4 × Fin 5)) →
      ∃ i : Fin 4, 2 ≤ (layerSlice D i).card := by
    intro D hD
    have h01 := two_mul_k_add_one_le_add_card_layerSlice (n := 4) (k := 1) hD 0
    by_contra h
    push Not at h
    have h0 := h 0
    have h1 := h (0 + 1)
    omega
  refine ⟨hdist, hdom, ?_⟩
  obtain ⟨D, hD, hcard⟩ := (sierpinskiProduct (cycleGraph 4) (cycleGraph 5)
    subclaim31CounterexampleF).exists_isDominatingSet_card_eq_dominationNumber
  obtain ⟨i, hi⟩ := hdom D hD
  exact ⟨D, hD, hcard, i, by rw [hdist i], by omega⟩

/-- Connecting map $f = (2, 1, 3, 2, 0)$ on $C_5 \otimes_f C_5$ witnessing a $\gamma$-set slice
of size $k + 2 = 3$ adjacent to slices of size $k = 1$ (`main.tex:570, 576`). -/
def sliceAddTwoExampleF (i : Fin 5) : Fin 5 :=
  ![2, 1, 3, 2, 0] i

/-- Witness showing that at `main.tex:570, 576`, a $\gamma$-set $D$ of $C_n \otimes_f C_{3k+2}$
can have a layer slice of size $k + 2$ even adjacent to slices of size $k$ and when
$d(x_i, y_i) \equiv 1 \pmod 3$: for $C_5 \otimes_f C_5$ ($n = 5, k = 1$) with
$f = (2, 1, 3, 2, 0)$, $\gamma(C_5 \otimes_f C_5) = 9$ and there is a $\gamma$-set $D$ with
$d_{C_5}(x_1, y_1) = 1 \equiv 1 \pmod 3$, $|D_0| = 1 = k$, $|D_1| = 3 = k + 2$, and
$|D_2| = 1 = k$. -/
theorem layerSlice_eq_add_two_gammaSet_example :
    ∃ D : Finset (Fin 5 × Fin 5),
      (sierpinskiProduct (cycleGraph 5) (cycleGraph 5) sliceAddTwoExampleF).IsDominatingSet
        (D : Set (Fin 5 × Fin 5)) ∧
      D.card =
        (sierpinskiProduct (cycleGraph 5) (cycleGraph 5) sliceAddTwoExampleF).dominationNumber ∧
      (cycleGraph 5).dist (sliceAddTwoExampleF (1 + 1))
        (sliceAddTwoExampleF (1 - 1)) % 3 = 1 ∧
      (layerSlice D 0).card = 1 ∧
      (layerSlice D 1).card = 1 + 2 ∧
      (layerSlice D 2).card = 1 := by
  let S : Fin 5 → Finset (Fin 5) := ![{3}, {0, 2, 3}, {4}, {1, 3}, {2, 4}]
  let D : Finset (Fin 5 × Fin 5) := layerBiUnion S
  have hD_dom : (sierpinskiProduct (cycleGraph 5) (cycleGraph 5)
      sliceAddTwoExampleF).IsDominatingSet (D : Set (Fin 5 × Fin 5)) := by
    rw [isDominatingSet_layerBiUnion_iff]
    decide
  have hD_card : D.card = 9 := by
    rw [card_layerBiUnion]
    decide
  have hdom_ge : ∀ D' : Finset (Fin 5 × Fin 5),
      (sierpinskiProduct (cycleGraph 5) (cycleGraph 5)
        sliceAddTwoExampleF).IsDominatingSet (D' : Set (Fin 5 × Fin 5)) →
      9 ≤ D'.card := by
    intro D' hD'
    have h0 := le_card_layerSlice_cycleGraph_three_mul_add_two (n := 5) (k := 1) hD' 0
    have h1 := le_card_layerSlice_cycleGraph_three_mul_add_two (n := 5) (k := 1) hD' 1
    have h2 := le_card_layerSlice_cycleGraph_three_mul_add_two (n := 5) (k := 1) hD' 2
    have h3 : 2 ≤ (layerSlice D' 3).card :=
      subclaim_3_1_add_one_le_card_layerSlice_of_mod_three_ne_one (n := 5) (k := 1) (by omega)
        hD' (by rw [SimpleGraph.dist_cycleGraph, SimpleGraph.cycleDist_def]; decide)
    have h4 : 2 ≤ (layerSlice D' 4).card :=
      subclaim_3_1_add_one_le_card_layerSlice_of_mod_three_ne_one (n := 5) (k := 1) (by omega)
        hD' (by rw [SimpleGraph.dist_cycleGraph, SimpleGraph.cycleDist_def]; decide)
    have h012 : 5 ≤ (layerSlice D' 0).card + (layerSlice D' 1).card + (layerSlice D' 2).card := by
      by_contra hlt
      have hnot_eq1 : (layerSlice D' 1).card ≠ 1 := by
        intro heq
        have hsucc := card_layerSlice_succ_of_card_layerSlice_eq_k (n := 5) (k := 1) hD' heq
        have h10 : 2 ≤ (layerSlice D' 0).card := by simpa using hsucc.2.2
        have h12 : 2 ≤ (layerSlice D' 2).card := by simpa using hsucc.2.1
        omega
      have h0_eq : (layerSlice D' 0).card = 1 := by omega
      have h2_eq : (layerSlice D' 2).card = 1 := by omega
      have hx0_not : sliceAddTwoExampleF (0 + 1) ∉
          (cycleGraph 5).finsetClosedNeighborFinset (layerSlice D' 0) := by
        intro hmem
        have := add_one_le_card_layerSlice_of_mem_finsetClosedNeighborFinset_add_one
          (n := 5) (k := 1) hD' hmem
        omega
      have hy0_not : sliceAddTwoExampleF (0 - 1) ∉
          (cycleGraph 5).finsetClosedNeighborFinset (layerSlice D' 0) := by
        intro hmem
        have := add_one_le_card_layerSlice_of_mem_finsetClosedNeighborFinset_sub_one
          (n := 5) (k := 1) hD' hmem
        omega
      have h2_in : (2 : Fin 5) ∈ layerSlice D' 1 := by
        rcases mem_or_adj_or_type2_of_isDominatingSet_sierpinskiProduct hD' 0
            (sliceAddTwoExampleF (0 + 1)) with hmem | ⟨j, hadj, hfj, hmem⟩
        · exact (hx0_not ((mem_finsetClosedNeighborFinset _ _ _).mpr hmem)).elim
        · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | hj
          · simpa [sliceAddTwoExampleF] using hmem
          · have hsub : j = (0 : Fin 5) - 1 := by rw [hj, add_sub_cancel_right]
            rw [hsub] at hfj
            have hneq : sliceAddTwoExampleF (0 + 1) ≠ sliceAddTwoExampleF (0 - 1) := by decide
            exact (hneq hfj).elim
      have hx2_not : sliceAddTwoExampleF (2 + 1) ∉
          (cycleGraph 5).finsetClosedNeighborFinset (layerSlice D' 2) := by
        intro hmem
        have := add_one_le_card_layerSlice_of_mem_finsetClosedNeighborFinset_add_one
          (n := 5) (k := 1) hD' hmem
        omega
      have hy2_not : sliceAddTwoExampleF (2 - 1) ∉
          (cycleGraph 5).finsetClosedNeighborFinset (layerSlice D' 2) := by
        intro hmem
        have := add_one_le_card_layerSlice_of_mem_finsetClosedNeighborFinset_sub_one
          (n := 5) (k := 1) hD' hmem
        omega
      have h3_in : (3 : Fin 5) ∈ layerSlice D' 1 := by
        rcases mem_or_adj_or_type2_of_isDominatingSet_sierpinskiProduct hD' 2
            (sliceAddTwoExampleF (2 - 1)) with hmem | ⟨j, hadj, hfj, hmem⟩
        · exact (hy2_not ((mem_finsetClosedNeighborFinset _ _ _).mpr hmem)).elim
        · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | hj
          · have hneq : sliceAddTwoExampleF (2 - 1) ≠ sliceAddTwoExampleF (2 + 1) := by decide
            exact (hneq hfj).elim
          · have hsub : j = (2 : Fin 5) - 1 := by rw [hj, add_sub_cancel_right]
            rw [hsub] at hmem
            simpa [sliceAddTwoExampleF] using hmem
      have hzero_dom : (0 : Fin 5) ∈ layerSlice D' 1 ∨
          ∃ u ∈ layerSlice D' 1, (cycleGraph 5).Adj u 0 := by
        rcases mem_or_adj_or_type2_of_isDominatingSet_sierpinskiProduct hD' 1 (0 : Fin 5) with
            hmem | ⟨j, hadj, hfj, _⟩
        · exact hmem
        · exfalso
          rw [cycleGraph_adj'] at hadj
          fin_cases j <;> revert hadj hfj <;> decide
      have hzero_not23 : ¬ ((0 : Fin 5) ∈ ({2, 3} : Finset (Fin 5)) ∨
          ∃ u ∈ ({2, 3} : Finset (Fin 5)), (cycleGraph 5).Adj u 0) := by
        decide
      have hsub23 : ({2, 3} : Finset (Fin 5)) ⊂ layerSlice D' 1 := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> assumption
        · intro hEq
          exact hzero_not23 (hEq ▸ hzero_dom)
      have hcard1 : 3 ≤ (layerSlice D' 1).card := by
        have := Finset.card_lt_card hsub23
        have hc : ({2, 3} : Finset (Fin 5)).card = 2 := by decide
        omega
      omega
    rw [← sum_card_layerSlice D', Fin.sum_univ_five]
    omega
  have hdom_eq : (sierpinskiProduct (cycleGraph 5) (cycleGraph 5)
      sliceAddTwoExampleF).dominationNumber = 9 := by
    apply le_antisymm
    · rw [← hD_card]
      exact (sierpinskiProduct (cycleGraph 5) (cycleGraph 5)
        sliceAddTwoExampleF).dominationNumber_le_of_isDominatingSet hD_dom
    · obtain ⟨D', hD', hcard'⟩ := (sierpinskiProduct (cycleGraph 5) (cycleGraph 5)
        sliceAddTwoExampleF).exists_isDominatingSet_card_eq_dominationNumber
      rw [← hcard']
      exact hdom_ge D' hD'
  exact ⟨D, hD_dom, hD_card.trans hdom_eq.symm,
    by rw [SimpleGraph.dist_cycleGraph, SimpleGraph.cycleDist_def]; decide,
    by simp [D, S], by simp [D, S], by simp [D, S]⟩

/-- Claim 3 (`claim-3k2dom-1`, `main.tex:546-577`): For $n \ge 3$ and $k \ge 1$,
$\gamma_{\mathrm{S}}(C_n, C_{3k+2}) \ge k n + \lfloor n / 2 \rfloor$. -/
theorem claim_3_le_sierpinskiDominationNumber_cycleGraph_three_mul_add_two
    {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    k * n + n / 2 ≤ sierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k + 2)) := by
  have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
  have : NeZero (3 * k + 2) := ⟨Nat.ne_zero_of_lt (Nat.lt_add_of_pos_left (by positivity))⟩
  rw [le_sierpinskiDominationNumber_iff]
  intro f
  obtain ⟨D, hD, hcard⟩ :=
    (sierpinskiProduct (cycleGraph n) (cycleGraph (3 * k + 2))
      f).exists_isDominatingSet_card_eq_dominationNumber
  rw [← hcard]
  have hsum : ∑ _i : Fin n, (2 * k + 1) ≤
      ∑ i : Fin n, ((layerSlice D i).card + (layerSlice D (i + 1)).card) :=
    Finset.sum_le_sum fun i _ ↦ two_mul_k_add_one_le_add_card_layerSlice hD i
  have hshift : (∑ i : Fin n, (layerSlice D (i + 1)).card) =
      ∑ i : Fin n, (layerSlice D i).card :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin n)) fun i ↦ (layerSlice D i).card
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_add_distrib, hshift, sum_card_layerSlice] at hsum
  have hmul : n * (2 * k + 1) = 2 * (k * n) + n := by ring
  omega

end Papers.arxiv_2309_15409
