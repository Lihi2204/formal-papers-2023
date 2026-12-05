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
# Section 3.1: The Cycle $C_n$ and Class $\mathcal{H}_k$ (`arXiv:2309.15409`)

This module formalizes Section 3.1 (`main.tex:214-327`) of Michael A. Henning, Sandi Klavžar,
Elżbieta Kleszcz, and Monika Pilśniak, *The Sierpiński Domination Number* (`arXiv:2309.15409v1`):

* Proposition 3.5 (`p:prop1`, `main.tex:230-239`):
  `cycleGraph_three_mul_add_one_inClassHk`, establishing $C_{3k+1} \in \mathcal{H}_k$ for all
  $k \ge 1$ (see `CirculantClass.lean` for the circulant graphs
  $C_{k(2p+1)+1}\langle [p] \rangle \in \mathcal{H}_k$ from `main.tex:242`).
* Claim 1 (`claim:1`, `main.tex:255-283`), Claim 2 (`claim:2`, `main.tex:285-310`),
  Theorem 3.6 (`t:thm1`, `main.tex:244-314`), and Corollary 3.7 (`t:thm-3k1Udom`,
  `main.tex:319-325`):
  $\Gamma_{\mathrm{S}}(C_n, H) = kn + \lceil n / 3 \rceil$ for every $H \in \mathcal{H}_k$, and in
  particular $\Gamma_{\mathrm{S}}(C_n, C_{3k+1}) = kn + \lceil n / 3 \rceil$.
-/

public section

namespace Papers.arxiv_2309_15409

open SimpleGraph

variable {W : Type*}

/-! ## Helper Lemmas for Vertex Deletion and Step-3 Cycle Subsets -/

lemma dominationNumber_deleteVertex_le_of_dom
    (H : SimpleGraph W) (v : W) [Fintype {w : W // w ≠ v}] {D : Finset W}
    (hv : v ∉ D) (hD : ∀ w : W, w ≠ v → w ∈ D ∨ ∃ u ∈ D, H.Adj u w) :
    (H.deleteVertex v).dominationNumber ≤ D.card := by
  classical
  let D' : Finset {w : W // w ≠ v} := Finset.univ.filter fun w ↦ w.1 ∈ D
  have hdom : (H.deleteVertex v).IsDominatingSet (D' : Set {w : W // w ≠ v}) := by
    intro w hw
    have hwD : w.1 ∉ D := by simpa [D'] using hw
    rcases hD w.1 w.2 with hmem | ⟨u, huD, hadj⟩
    · exact (hwD hmem).elim
    · have huv : u ≠ v := fun h ↦ hv (h ▸ huD)
      exact ⟨⟨u, huv⟩, by simp [D', huD], hadj.symm⟩
  have hsub : D'.image Subtype.val ⊆ D := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    simpa [D'] using hw
  have hcard : D'.card ≤ D.card := by
    rw [← Finset.card_image_of_injective D' Subtype.val_injective]
    exact Finset.card_le_card hsub
  exact ((H.deleteVertex v).dominationNumber_le_of_isDominatingSet hdom).trans hcard

lemma exists_finset_card_eq_dominationNumber_deleteVertex [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (v : W) [Fintype {w : W // w ≠ v}] :
    ∃ D : Finset W, D.card = (H.deleteVertex v).dominationNumber ∧ v ∉ D ∧
      H.IsSubsetDominatingSet (({v}ᶜ : Finset W) : Set W) (D : Set W) ∧
      ∀ w : W, w ≠ v → w ∈ D ∨ ∃ u ∈ D, H.Adj u w := by
  obtain ⟨D', hD', hcard'⟩ := (H.deleteVertex v).exists_isDominatingSet_card_eq_dominationNumber
  refine ⟨D'.image Subtype.val, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective D' Subtype.val_injective, hcard']
  · intro hv
    rcases Finset.mem_image.mp hv with ⟨w, _, hw⟩
    exact w.2 hw
  · rw [isSubsetDominatingSet_iff]
    intro w hw
    have hwv : w ≠ v := by simpa using hw
    by_cases hwD : (⟨w, hwv⟩ : {u : W // u ≠ v}) ∈ D'
    · exact Or.inl (Finset.mem_image_of_mem Subtype.val hwD)
    · obtain ⟨u, huD, hadj⟩ := hD' ⟨w, hwv⟩ hwD
      exact Or.inr ⟨u.1, Finset.mem_image_of_mem Subtype.val huD, hadj.symm⟩
  · intro w hwv
    by_cases hwD : (⟨w, hwv⟩ : {u : W // u ≠ v}) ∈ D'
    · exact Or.inl (Finset.mem_image_of_mem Subtype.val hwD)
    · obtain ⟨u, huD, hadj⟩ := hD' ⟨w, hwv⟩ hwD
      exact Or.inr ⟨u.1, Finset.mem_image_of_mem Subtype.val huD, hadj.symm⟩

lemma fin_mk_add_one {m t : ℕ} [NeZero m] (hm : 3 ≤ m) (ht : t + 1 < m) :
    (⟨t, by omega⟩ : Fin m) + 1 = ⟨t + 1, ht⟩ := by
  ext
  rw [Fin.val_add, Fin.val_one']
  have h1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1, Nat.mod_eq_of_lt ht]

lemma fin_mk_last_add_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    (⟨m - 1, by omega⟩ : Fin m) + 1 = 0 := by
  ext
  rw [Fin.val_add, Fin.val_one', Fin.val_zero]
  have h1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : m - 1 + 1 = m := by omega
  rw [h1, h2, Nat.mod_self]

private lemma cycleGraph_adj_add_mk_succ {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (x : Fin m) {t : ℕ} (ht : t + 1 < m) :
    (cycleGraph m).Adj (x + ⟨t, by omega⟩) (x + ⟨t + 1, ht⟩) := by
  have h : x + ⟨t + 1, ht⟩ = (x + ⟨t, by omega⟩) + 1 := by
    rw [add_assoc, fin_mk_add_one hm ht]
  rw [h]
  exact TauCeti.cycleGraph_adj_add_one hm (x + ⟨t, by omega⟩)

private lemma cycleGraph_adj_add_mk_last {m : ℕ} [NeZero m] (hm : 3 ≤ m) (x : Fin m) :
    (cycleGraph m).Adj (x + ⟨m - 1, by omega⟩) x := by
  have h : (x + ⟨m - 1, by omega⟩) + 1 = x := by
    rw [add_assoc, fin_mk_last_add_one hm, add_zero]
  simpa [h] using TauCeti.cycleGraph_adj_add_one hm (x + ⟨m - 1, by omega⟩)

lemma cycleGraph_adj_sub_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (x : Fin m) :
    (cycleGraph m).Adj x (x - 1) := by
  have h := (TauCeti.cycleGraph_adj_add_one hm (x - 1)).symm
  rwa [sub_add_cancel] at h

lemma exists_eq_add_mk {m : ℕ} [NeZero m] (x w : Fin m) :
    ∃ t : ℕ, ∃ ht : t < m, w = x + ⟨t, ht⟩ :=
  ⟨(w - x).val, (w - x).isLt, (add_sub_cancel x w).symm⟩

lemma exists_eq_add_mk_of_ne {m : ℕ} [NeZero m] (x w : Fin m) (h : w ≠ x) :
    ∃ t : ℕ, ∃ ht : t < m, 1 ≤ t ∧ w = x + ⟨t, ht⟩ := by
  refine ⟨(w - x).val, (w - x).isLt, ?_, (add_sub_cancel x w).symm⟩
  by_contra h0
  have hzero : w - x = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
  exact h (sub_eq_zero.mp hzero)

/-- A step-3 subset $\{x + (3j + a) \mid j < r\} \subseteq \mathrm{Fin}\ (3k + 1)$. -/
@[expose]
def step3Finset (k : ℕ) (x : Fin (3 * k + 1)) (a r : ℕ) : Finset (Fin (3 * k + 1)) :=
  ((Finset.range r).filter fun j ↦ 3 * j + a < 3 * k + 1).attach.image fun ⟨j, hj⟩ ↦
    x + ⟨3 * j + a, (Finset.mem_filter.mp hj).2⟩

lemma card_step3Finset_le (k : ℕ) (x : Fin (3 * k + 1)) (a r : ℕ) :
    (step3Finset k x a r).card ≤ r := by
  unfold step3Finset
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_attach]
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma mem_step3Finset_of_lt {k : ℕ} (x : Fin (3 * k + 1)) {a r j : ℕ}
    (hj : j < r) (hlt : 3 * j + a < 3 * k + 1) :
    x + ⟨3 * j + a, hlt⟩ ∈ step3Finset k x a r := by
  unfold step3Finset
  have hmem : j ∈ (Finset.range r).filter fun j ↦ 3 * j + a < 3 * k + 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hlt⟩
  exact Finset.mem_image.mpr ⟨⟨j, hmem⟩, Finset.mem_attach _ _, rfl⟩

private lemma notMem_step3Finset_self {k : ℕ} (x : Fin (3 * k + 1))
    {a r : ℕ} (ha : 1 ≤ a) :
    x ∉ step3Finset k x a r := by
  have : NeZero (3 * k + 1) := ⟨by omega⟩
  unfold step3Finset
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨⟨j, hj⟩, _, hEq⟩
  have hzero : (⟨3 * j + a, (Finset.mem_filter.mp hj).2⟩ : Fin (3 * k + 1)) = 0 :=
    add_left_cancel (hEq.trans (add_zero x).symm)
  have hval : 3 * j + a = 0 := congrArg Fin.val hzero
  omega

private lemma exists_mem_or_adj_step3Finset {k a r t : ℕ} (hk : 1 ≤ k)
    (hr : ∀ j < r, 3 * j + a < 3 * k + 1) (x : Fin (3 * k + 1))
    (ht : t < 3 * k + 1) (hlo : a ≤ t + 1) (hhi : t + 2 ≤ 3 * r + a) :
    x + ⟨t, ht⟩ ∈ step3Finset k x a r ∨
      ∃ u ∈ step3Finset k x a r, (cycleGraph (3 * k + 1)).Adj u (x + ⟨t, ht⟩) := by
  have : NeZero (3 * k + 1) := ⟨by omega⟩
  have hm : 3 ≤ 3 * k + 1 := by omega
  let j := (t + 1 - a) / 3
  have hj : j < r := by omega
  have hja : 3 * j + a < 3 * k + 1 := hr j hj
  have hmem : x + ⟨3 * j + a, hja⟩ ∈ step3Finset k x a r :=
    mem_step3Finset_of_lt x hj hja
  have hcases : t + 1 = 3 * j + a ∨ t = 3 * j + a ∨ t = 3 * j + a + 1 := by omega
  rcases hcases with h1 | h2 | h3
  · right
    refine ⟨x + ⟨3 * j + a, hja⟩, hmem, ?_⟩
    have hEq : (⟨3 * j + a, hja⟩ : Fin (3 * k + 1)) = ⟨t + 1, by omega⟩ := by
      ext
      exact h1.symm
    rw [hEq]
    exact (cycleGraph_adj_add_mk_succ hm x (by omega)).symm
  · left
    have hEq : (⟨t, ht⟩ : Fin (3 * k + 1)) = ⟨3 * j + a, hja⟩ := by
      ext
      exact h2
    simpa [hEq] using hmem
  · right
    refine ⟨x + ⟨3 * j + a, hja⟩, hmem, ?_⟩
    have hEq : (⟨t, ht⟩ : Fin (3 * k + 1)) = ⟨(3 * j + a) + 1, by omega⟩ := by
      ext
      exact h3
    rw [hEq]
    exact cycleGraph_adj_add_mk_succ hm x (by omega)

lemma mem_or_adj_step3Finset_two_of_ne {k : ℕ} (hk : 1 ≤ k)
    (x w : Fin (3 * k + 1)) (hw : w ≠ x) :
    w ∈ step3Finset k x 2 k ∨
      ∃ u ∈ step3Finset k x 2 k, (cycleGraph (3 * k + 1)).Adj u w := by
  have : NeZero (3 * k + 1) := ⟨by omega⟩
  obtain ⟨t, ht, ht1, rfl⟩ := exists_eq_add_mk_of_ne x w hw
  exact exists_mem_or_adj_step3Finset hk (by omega) x ht (by omega) (by omega)

/-! ## Proposition 3.5 (`p:prop1`, `main.tex:230-239`) -/

private lemma dominationNumber_deleteVertex_cycleGraph_three_mul_add_one {k : ℕ} (hk : 1 ≤ k)
    (v : Fin (3 * k + 1)) [Fintype {w : Fin (3 * k + 1) // w ≠ v}] :
    ((cycleGraph (3 * k + 1)).deleteVertex v).dominationNumber = k := by
  have : NeZero (3 * k + 1) := ⟨by omega⟩
  apply le_antisymm
  · have hv : v ∉ step3Finset k v 2 k := notMem_step3Finset_self v (by omega)
    have hdom : ∀ w : Fin (3 * k + 1), w ≠ v →
        w ∈ step3Finset k v 2 k ∨
          ∃ u ∈ step3Finset k v 2 k, (cycleGraph (3 * k + 1)).Adj u w :=
      fun w hw ↦ mem_or_adj_step3Finset_two_of_ne hk v w hw
    exact (dominationNumber_deleteVertex_le_of_dom (cycleGraph (3 * k + 1)) v hv hdom).trans
      (card_step3Finset_le k v 2 k)
  · obtain ⟨D, hcard, _, hsub, _⟩ :=
      exists_finset_card_eq_dominationNumber_deleteVertex (cycleGraph (3 * k + 1)) v
    have hle := card_le_three_mul_card_of_isSubsetDominatingSet_of_le_cycleGraph le_rfl hsub
    have hcompl : (({v}ᶜ : Finset (Fin (3 * k + 1)))).card = 3 * k := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
      omega
    omega

/-- The step-3 dominating subset along a cycle arc of length $L$ starting from $x$. -/
private def arcDomFinset (k : ℕ) (x : Fin (3 * k + 1)) (L : ℕ) : Finset (Fin (3 * k + 1)) :=
  step3Finset k x (if L % 3 = 1 then 2 else 3) ((L - 1) / 3)

private lemma card_arcDomFinset_le (k : ℕ) (x : Fin (3 * k + 1)) (L : ℕ) :
    (arcDomFinset k x L).card ≤ (L - 1) / 3 :=
  card_step3Finset_le k x _ _

private lemma exists_mem_or_adj_arcDomFinset {k L u : ℕ} (hk : 1 ≤ k)
    (hL : L ≤ 3 * k + 1) (x : Fin (3 * k + 1)) (hu : u < 3 * k + 1)
    (hlo : 2 ≤ u) (hhi : u + 2 ≤ L) :
    x + ⟨u, hu⟩ ∈ arcDomFinset k x L ∨
      ∃ v ∈ arcDomFinset k x L, (cycleGraph (3 * k + 1)).Adj v (x + ⟨u, hu⟩) := by
  unfold arcDomFinset
  refine exists_mem_or_adj_step3Finset hk ?_ x hu ?_ ?_
  · intro j hj
    split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega

private lemma exists_gammaSet_mem_cycleGraph_three_mul_add_one {k : ℕ} (hk : 1 ≤ k)
    (x y : Fin (3 * k + 1)) :
    ∃ D : Finset (Fin (3 * k + 1)),
      (cycleGraph (3 * k + 1)).IsDominatingSet (D : Set (Fin (3 * k + 1))) ∧
        D.card = k + 1 ∧ x ∈ D ∧ y ∈ D := by
  have : NeZero (3 * k + 1) := ⟨by omega⟩
  have hm : 3 ≤ 3 * k + 1 := by omega
  have hdom_eq : (cycleGraph (3 * k + 1)).dominationNumber = k + 1 := by
    rw [dominationNumber_cycleGraph]
    omega
  by_cases hxy : x = y
  · subst hxy
    let D : Finset (Fin (3 * k + 1)) := insert x (step3Finset k x 2 k)
    have hdom : (cycleGraph (3 * k + 1)).IsDominatingSet (D : Set (Fin (3 * k + 1))) := by
      intro w hwD
      have hwx : w ≠ x := fun h ↦ hwD (by simp [D, h])
      rcases mem_or_adj_step3Finset_two_of_ne hk x w hwx with hmem | ⟨u, hu, hadj⟩
      · exact (hwD (Finset.mem_insert_of_mem hmem)).elim
      · exact ⟨u, Finset.mem_insert_of_mem hu, hadj.symm⟩
    have hle : D.card ≤ k + 1 := by
      refine (Finset.card_insert_le _ _).trans ?_
      have := card_step3Finset_le k x 2 k
      omega
    have hge : k + 1 ≤ D.card := by
      rw [← hdom_eq]
      exact (cycleGraph (3 * k + 1)).dominationNumber_le_of_isDominatingSet hdom
    exact ⟨D, hdom, le_antisymm hle hge, by simp [D], by simp [D]⟩
  · obtain ⟨d, hd_lt, hd_pos, hy⟩ := exists_eq_add_mk_of_ne x y (Ne.symm hxy)
    let D : Finset (Fin (3 * k + 1)) :=
      insert x (insert y (arcDomFinset k x d ∪ arcDomFinset k y (3 * k + 1 - d)))
    have hle : D.card ≤ k + 1 := by
      have ha : D.card ≤
          (insert y (arcDomFinset k x d ∪ arcDomFinset k y (3 * k + 1 - d))).card + 1 :=
        Finset.card_insert_le _ _
      have hb := Finset.card_insert_le y
        (arcDomFinset k x d ∪ arcDomFinset k y (3 * k + 1 - d))
      have h2 := Finset.card_union_le (arcDomFinset k x d) (arcDomFinset k y (3 * k + 1 - d))
      have h3 := card_arcDomFinset_le k x d
      have h4 := card_arcDomFinset_le k y (3 * k + 1 - d)
      omega
    have hdom : (cycleGraph (3 * k + 1)).IsDominatingSet (D : Set (Fin (3 * k + 1))) := by
      intro w hwD
      obtain ⟨t, ht, rfl⟩ := exists_eq_add_mk x w
      have ht0 : t ≠ 0 := by
        intro h0
        have hzero : (⟨t, ht⟩ : Fin (3 * k + 1)) = 0 := Fin.ext h0
        exact hwD (by simp [D, hzero])
      have htd : t ≠ d := by
        intro hd
        have hEq : (⟨t, ht⟩ : Fin (3 * k + 1)) = ⟨d, hd_lt⟩ := Fin.ext hd
        exact hwD (by simp [D, hy, hEq])
      have hcases : t = 1 ∨ (2 ≤ t ∧ t + 2 ≤ d) ∨ t + 1 = d ∨ t = d + 1 ∨
          (d + 2 ≤ t ∧ t + 1 < 3 * k + 1) ∨ t = 3 * k := by omega
      rcases hcases with h1 | ⟨hlo, hhi⟩ | hdm1 | hdp1 | ⟨hlo2, hhi2⟩ | hlast
      · refine ⟨x, by simp [D], ?_⟩
        have hEq : (⟨t, ht⟩ : Fin (3 * k + 1)) = ⟨0 + 1, by omega⟩ := Fin.ext (by omega)
        rw [hEq]
        simpa using (cycleGraph_adj_add_mk_succ hm x (t := 0) (by omega)).symm
      · rcases exists_mem_or_adj_arcDomFinset hk (by omega) x ht hlo hhi with hmem | ⟨u, hu, hadj⟩
        · exact (hwD (by simp [D, hmem])).elim
        · exact ⟨u, by simp [D, hu], hadj.symm⟩
      · refine ⟨y, by simp [D], ?_⟩
        have hEq : (⟨d, hd_lt⟩ : Fin (3 * k + 1)) = ⟨t + 1, by omega⟩ := Fin.ext hdm1.symm
        rw [hy, hEq]
        exact cycleGraph_adj_add_mk_succ hm x (by omega)
      · refine ⟨y, by simp [D], ?_⟩
        have hEq : x + ⟨t, ht⟩ = y + ⟨0 + 1, by omega⟩ := by
          rw [hy, add_assoc]
          congr 1
          ext
          simp only [Fin.val_add]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hEq]
        simpa using (cycleGraph_adj_add_mk_succ hm y (t := 0) (by omega)).symm
      · have hs_lt : t - d < 3 * k + 1 := by omega
        have hw_y : x + ⟨t, ht⟩ = y + ⟨t - d, hs_lt⟩ := by
          rw [hy, add_assoc]
          congr 1
          ext
          simp only [Fin.val_add]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hw_y] at hwD ⊢
        rcases exists_mem_or_adj_arcDomFinset hk (L := 3 * k + 1 - d) (by omega) y hs_lt
            (by omega) (by omega) with hmem | ⟨u, hu, hadj⟩
        · exact (hwD (by simp [D, hmem])).elim
        · exact ⟨u, by simp [D, hu], hadj.symm⟩
      · refine ⟨x, by simp [D], ?_⟩
        have hEq : (⟨t, ht⟩ : Fin (3 * k + 1)) = ⟨(3 * k + 1) - 1, by omega⟩ := by
          ext
          dsimp
          omega
        rw [hEq]
        exact cycleGraph_adj_add_mk_last hm x
    have hge : k + 1 ≤ D.card := by
      rw [← hdom_eq]
      exact (cycleGraph (3 * k + 1)).dominationNumber_le_of_isDominatingSet hdom
    exact ⟨D, hdom, le_antisymm hle hge, by simp [D], by simp [D]⟩

/-- Proposition 3.5 (`p:prop1`, `main.tex:230-239`): For $k \ge 1$, the cycle $C_{3k+1}$ belongs to
the class $\mathcal{H}_k$. -/
theorem cycleGraph_three_mul_add_one_inClassHk {k : ℕ} (hk : 1 ≤ k) :
    InClassHk k (cycleGraph (3 * k + 1)) where
  dominationNumber_eq := by
    rw [dominationNumber_cycleGraph]
    omega
  dominationNumber_deleteVertex_eq v _ :=
    dominationNumber_deleteVertex_cycleGraph_three_mul_add_one hk v
  exists_gammaSet_mem := exists_gammaSet_mem_cycleGraph_three_mul_add_one hk

/-! ## Claim 1, Claim 2, Theorem 3.6, and Corollary 3.7 (`main.tex:244-325`) -/

/-- Claim 1 (`claim:1`, `main.tex:255-283`): For $n \ge 3$, $k \ge 1$ (and indeed all
$n, k : \mathbb{N}$), and $H \in \mathcal{H}_k$,
$\Gamma_{\mathrm{S}}(C_n, H) \ge kn + \lceil n / 3 \rceil$. -/
theorem claim_1_le_upperSierpinskiDominationNumber {n k : ℕ} [Fintype W] {H : SimpleGraph W}
    (hH : InClassHk k H) :
    k * n + (n + 2) / 3 ≤ upperSierpinskiDominationNumber (cycleGraph n) H := by
  classical
  have := hH.nonempty
  obtain ⟨h₀⟩ := hH.nonempty
  let f : Fin n → W := fun _ ↦ h₀
  refine le_trans ?_ (le_upperSierpinskiDominationNumber (cycleGraph n) H f)
  obtain ⟨D, hD, hcard⟩ :=
    (sierpinskiProduct (cycleGraph n) H f).exists_isDominatingSet_card_eq_dominationNumber
  rw [← hcard, ← sum_card_layerSlice D]
  have hlayer_ne : ∀ i : Fin n, ∀ w : W, w ≠ h₀ →
      w ∈ layerSlice D i ∨ ∃ u ∈ layerSlice D i, H.Adj u w := by
    intro i w hw
    rcases mem_or_adj_or_type2_of_isDominatingSet_sierpinskiProduct hD i w with
      h1 | ⟨j, _, rfl, _⟩
    · exact h1
    · exact (hw rfl).elim
  have hlayer_ge_k : ∀ i : Fin n, k ≤ (layerSlice D i).card := by
    intro i
    by_cases hh₀ : h₀ ∈ layerSlice D i
    · have hdomH : H.IsDominatingSet (layerSlice D i : Set W) := by
        intro w hw
        have hne : w ≠ h₀ := fun h ↦ hw (h ▸ hh₀)
        rcases hlayer_ne i w hne with hmem | ⟨u, hu, hadj⟩
        · exact (hw hmem).elim
        · exact ⟨u, hu, hadj.symm⟩
      have hge := H.dominationNumber_le_of_isDominatingSet hdomH
      rw [hH.dominationNumber_eq] at hge
      omega
    · have hge := dominationNumber_deleteVertex_le_of_dom H h₀ hh₀ (hlayer_ne i)
      rw [hH.dominationNumber_deleteVertex_eq h₀] at hge
      exact hge
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ k + 1 ≤ (layerSlice D i).card
  have hS_dom : (cycleGraph n).IsDominatingSet (S : Set (Fin n)) := by
    intro i hiS
    have hnot_domH : ¬ H.IsDominatingSet (layerSlice D i : Set W) := by
      intro hdomH
      have hge := H.dominationNumber_le_of_isDominatingSet hdomH
      rw [hH.dominationNumber_eq] at hge
      exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge⟩)
    have hnot_h₀ : ¬ (h₀ ∈ layerSlice D i ∨ ∃ u ∈ layerSlice D i, H.Adj u h₀) := by
      intro hh₀
      apply hnot_domH
      intro w hw
      by_cases hwh₀ : w = h₀
      · subst hwh₀
        rcases hh₀ with hmem | ⟨u, hu, hadj⟩
        · exact (hw hmem).elim
        · exact ⟨u, hu, hadj.symm⟩
      · rcases hlayer_ne i w hwh₀ with hmem | ⟨u, hu, hadj⟩
        · exact (hw hmem).elim
        · exact ⟨u, hu, hadj.symm⟩
    rcases mem_or_adj_or_type2_of_isDominatingSet_sierpinskiProduct hD i h₀ with
      h1 | ⟨j, hadj, _, hfi⟩
    · exact (hnot_h₀ h1).elim
    · have hj_domH : H.IsDominatingSet (layerSlice D j : Set W) := by
        intro w hw
        have hne : w ≠ h₀ := fun h ↦ hw (h ▸ hfi)
        rcases hlayer_ne j w hne with hmem | ⟨u, hu, hadj'⟩
        · exact (hw hmem).elim
        · exact ⟨u, hu, hadj'.symm⟩
      have hj_ge := H.dominationNumber_le_of_isDominatingSet hj_domH
      rw [hH.dominationNumber_eq] at hj_ge
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ge⟩, hadj⟩
  have hS_card : (n + 2) / 3 ≤ S.card := by
    rw [← dominationNumber_cycleGraph n]
    exact (cycleGraph n).dominationNumber_le_of_isDominatingSet hS_dom
  have hsum_le : ∑ i : Fin n, (k + if i ∈ S then 1 else 0) ≤
      ∑ i : Fin n, (layerSlice D i).card := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      exact (Finset.mem_filter.mp hi).2
    · simp only [hi, ↓reduceIte, add_zero]
      exact hlayer_ge_k i
  have hsum_eq : ∑ i : Fin n, (k + if i ∈ S then 1 else 0) = k * n + S.card := by
    rw [Finset.sum_add_distrib]
    simp [Nat.mul_comm]
  omega

private lemma sum_range_mod_three_eq_one (m : ℕ) :
    (∑ i ∈ Finset.range m, if i % 3 = 1 then 1 else 0) = (m + 1) / 3 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

private lemma sum_fin_claim2_indicator {n : ℕ} (hn : 3 ≤ n) :
    (∑ i : Fin n, if i.val % 3 = 1 ∨ (i.val % 3 = 0 ∧ i.val = n - 1) then 1 else 0) =
      (n + 2) / 3 := by
  have : NeZero n := ⟨by omega⟩
  have hsplit : ∀ i : Fin n,
      (if i.val % 3 = 1 ∨ (i.val % 3 = 0 ∧ i.val = n - 1) then 1 else 0) =
        (if i.val % 3 = 1 then 1 else 0) +
          (if i = ⟨n - 1, by omega⟩ then (if (n - 1) % 3 = 0 then 1 else 0) else 0) := by
    intro i
    by_cases hlast : i = ⟨n - 1, by omega⟩
    · subst hlast
      dsimp
      split_ifs <;> omega
    · have hval : i.val ≠ n - 1 := fun h ↦ hlast (Fin.ext h)
      simp [hlast, hval]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i ↦ if i % 3 = 1 then 1 else 0),
    sum_range_mod_three_eq_one]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs <;> omega

lemma val_add_one_of_lt {n : ℕ} [NeZero n] (hn : 3 ≤ n) {m : Fin n}
    (hlt : m.val + 1 < n) : (m + 1).val = m.val + 1 := by
  have h := fin_mk_add_one hn hlt
  simpa using congrArg Fin.val h

/-- Claim 2 (`claim:2`, `main.tex:285-310`): For $n \ge 3$, $k \ge 1$ (and indeed all
$k : \mathbb{N}$), and $H \in \mathcal{H}_k$,
$\Gamma_{\mathrm{S}}(C_n, H) \le kn + \lceil n / 3 \rceil$. -/
theorem claim_2_upperSierpinskiDominationNumber_le {n k : ℕ} [Fintype W] {H : SimpleGraph W}
    (hn : 3 ≤ n) (hH : InClassHk k H) :
    upperSierpinskiDominationNumber (cycleGraph n) H ≤ k * n + (n + 2) / 3 := by
  classical
  have := hH.nonempty
  have : NeZero n := ⟨by omega⟩
  rw [upperSierpinskiDominationNumber_le_iff]
  intro f
  have hD₁ : ∀ i : Fin n, ∃ D : Finset W, D.card = k ∧
      ∀ w : W, w ≠ f (i + 1) → w ∈ D ∨ ∃ u ∈ D, H.Adj u w := by
    intro i
    obtain ⟨D, hcard, _, _, hdom⟩ :=
      exists_finset_card_eq_dominationNumber_deleteVertex H (f (i + 1))
    rw [hH.dominationNumber_deleteVertex_eq (f (i + 1))] at hcard
    exact ⟨D, hcard, hdom⟩
  have hD₂ : ∀ i : Fin n, ∃ D : Finset W,
      H.IsDominatingSet (D : Set W) ∧ D.card = k + 1 ∧ f (i + 1) ∈ D ∧ f (i - 1) ∈ D :=
    fun i ↦ hH.exists_gammaSet_mem (f (i + 1)) (f (i - 1))
  have hD₃ : ∀ i : Fin n, ∃ D : Finset W, D.card = k ∧
      ∀ w : W, w ≠ f (i - 1) → w ∈ D ∨ ∃ u ∈ D, H.Adj u w := by
    intro i
    obtain ⟨D, hcard, _, _, hdom⟩ :=
      exists_finset_card_eq_dominationNumber_deleteVertex H (f (i - 1))
    rw [hH.dominationNumber_deleteVertex_eq (f (i - 1))] at hcard
    exact ⟨D, hcard, hdom⟩
  choose D₁ hD₁_card hD₁_dom using hD₁
  choose D₂ hD₂_dom hD₂_card hD₂_x hD₂_y using hD₂
  choose D₃ hD₃_card hD₃_dom using hD₃
  let D : Fin n → Finset W := fun i ↦
    if i.val % 3 = 1 ∨ (i.val % 3 = 0 ∧ i.val = n - 1) then D₂ i
    else if i.val % 3 = 0 then D₁ i
    else D₃ i
  have hdom : (sierpinskiProduct (cycleGraph n) H f).IsDominatingSet
      (layerBiUnion D : Set (Fin n × W)) := by
    rw [isDominatingSet_layerBiUnion_iff]
    intro i w
    by_cases hP : i.val % 3 = 1 ∨ (i.val % 3 = 0 ∧ i.val = n - 1)
    · have hDi : D i = D₂ i := by simp [D, hP]
      rw [hDi]
      by_cases hw : w ∈ D₂ i
      · exact Or.inl (Or.inl hw)
      · obtain ⟨u, hu, hadj⟩ := hD₂_dom i w hw
        exact Or.inl (Or.inr ⟨u, hu, hadj.symm⟩)
    · by_cases h0 : i.val % 3 = 0
      · have hne_last : i.val ≠ n - 1 := fun h ↦ hP (Or.inr ⟨h0, h⟩)
        have hDi : D i = D₁ i := by simp [D, h0, hne_last]
        rw [hDi]
        by_cases hw : w = f (i + 1)
        · right
          refine ⟨i + 1, TauCeti.cycleGraph_adj_add_one hn i, hw, ?_⟩
          have hlt : i.val + 1 < n := by
            have := i.isLt
            omega
          have hval : (i + 1).val = i.val + 1 := val_add_one_of_lt hn hlt
          have hmod1 : (i + 1).val % 3 = 1 := by omega
          have hDip1 : D (i + 1) = D₂ (i + 1) := by simp [D, hmod1]
          rw [hDip1]
          simpa using hD₂_y (i + 1)
        · exact Or.inl (hD₁_dom i w hw)
      · have hmod1_ne : i.val % 3 ≠ 1 := fun h ↦ hP (Or.inl h)
        have hDi : D i = D₃ i := by simp [D, hmod1_ne, h0]
        rw [hDi]
        have hmod2 : i.val % 3 = 2 := by omega
        by_cases hw : w = f (i - 1)
        · right
          have hadj : (cycleGraph n).Adj i (i - 1) := by
            simpa using (TauCeti.cycleGraph_adj_add_one hn (i - 1)).symm
          refine ⟨i - 1, hadj, hw, ?_⟩
          have hlt : (i.val - 1) + 1 < n := by
            have := i.isLt
            omega
          have him1 : i - 1 = ⟨i.val - 1, by omega⟩ := by
            apply add_right_cancel (b := 1)
            rw [sub_add_cancel, fin_mk_add_one hn hlt]
            ext
            dsimp
            omega
          have hval : (i - 1).val = i.val - 1 := by rw [him1]
          have hmod1 : (i - 1).val % 3 = 1 := by omega
          have hDim1 : D (i - 1) = D₂ (i - 1) := by simp [D, hmod1]
          rw [hDim1]
          simpa using hD₂_x (i - 1)
        · exact Or.inl (hD₃_dom i w hw)
  have hcard : (layerBiUnion D).card = k * n + (n + 2) / 3 := by
    rw [card_layerBiUnion]
    have hcard_i : ∀ i : Fin n,
        (D i).card = k + if i.val % 3 = 1 ∨ (i.val % 3 = 0 ∧ i.val = n - 1) then 1 else 0 := by
      intro i
      dsimp [D]
      split_ifs with h1 h2
      · rw [hD₂_card]
      · rw [hD₁_card, add_zero]
      · rw [hD₃_card, add_zero]
    simp_rw [hcard_i]
    rw [Finset.sum_add_distrib, sum_fin_claim2_indicator hn]
    simp [Nat.mul_comm]
  rw [← hcard]
  exact (sierpinskiProduct (cycleGraph n) H f).dominationNumber_le_of_isDominatingSet hdom

/-- Theorem 3.6 (`t:thm1`, `main.tex:244-314`): For $n \ge 3$ and $k \ge 1$ (and indeed all
$k : \mathbb{N}$), if $H \in \mathcal{H}_k$, then
$\Gamma_{\mathrm{S}}(C_n, H) = kn + \lceil n / 3 \rceil$. -/
theorem upperSierpinskiDominationNumber_cycleGraph_of_inClassHk {n k : ℕ} [Fintype W]
    {H : SimpleGraph W} (hn : 3 ≤ n) (hH : InClassHk k H) :
    upperSierpinskiDominationNumber (cycleGraph n) H = k * n + (n + 2) / 3 :=
  le_antisymm (claim_2_upperSierpinskiDominationNumber_le hn hH)
    (claim_1_le_upperSierpinskiDominationNumber hH)

/-- Corollary 3.7 (`t:thm-3k1Udom`, `main.tex:319-325`): For $n \ge 3$ and $k \ge 1$,
$\Gamma_{\mathrm{S}}(C_n, C_{3k+1}) = kn + \lceil n / 3 \rceil$. -/
theorem upperSierpinskiDominationNumber_cycleGraph_three_mul_add_one {n k : ℕ}
    (hn : 3 ≤ n) (hk : 1 ≤ k) :
    upperSierpinskiDominationNumber (cycleGraph n) (cycleGraph (3 * k + 1)) =
      k * n + (n + 2) / 3 :=
  upperSierpinskiDominationNumber_cycleGraph_of_inClassHk hn
    (cycleGraph_three_mul_add_one_inClassHk hk)

end Papers.arxiv_2309_15409
