module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwon Choi, Jooyeon Park, "The minimal
   spectral radius with given independence number", arXiv:2304.06290,
   https://arxiv.org/abs/2304.06290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06290.BicyclicStructure
public import Papers.arxiv_2304_06290.Independence

/-!
# Odd-Order Minimizers and Small-Order Completeness Cases

This module formalizes the odd-order minimizer characterization and the small-order completeness
cases (`n = 3, 4, 5, 6`) of Jinwon Choi and Jooyeon Park, *The minimal spectral radius with given
independence number* (`arXiv:2304.06290`), under standard Lean axioms:

1. **Odd-order minimizers**: for odd `n ≥ 3`, a finite simple graph `G` is a spectral-radius
   minimizer in $\mathbb{G}_{n, \lceil n/2 \rceil - 1}$ if and only if `G ≃g cycleGraph n`
   (`isMinimizerInG_of_odd`).
2. **Small-order completeness (`n ≤ 6`)**:
   - The complete graphs $K_3$ and $K_4$ are the unique graphs (and hence unique minimizers) in
     $\mathbb{G}_{3, 1}$ and $\mathbb{G}_{4, 1}$, respectively (`isInG_three_one_iff`,
     `isMinimizerInG_three_one_iff`, `isInG_four_one_iff`, `isMinimizerInG_four_one_iff`).
   - The unique minimizer in $\mathbb{G}_{5, 2}$ is $C_5$ (`isMinimizerInG_five_two_iff`).
   - The unique minimizer in $\mathbb{G}_{6, 2}$ is $B(3, 1, 3)$ (`isInG_dumbbellBicyclic_3_1_3`,
     `isMinimizerInG_six_two_iff`).

## Main declarations

* `isInG_cycleGraph_of_odd`, `isMinimizerInG_of_odd`.
* `isInG_three_one_iff`, `isMinimizerInG_three_one_iff`.
* `isInG_four_one_iff`, `isMinimizerInG_four_one_iff`.
* `isMinimizerInG_five_two_iff`.
* `isInG_dumbbellBicyclic_3_1_3`, `isMinimizerInG_six_two_iff`.

## Source correspondence

Corresponds to `arXiv:2304.06290` (`main.tex`):

* Theorem 4.2 (`\label{nodd}`, lines 455–459): `isInG_cycleGraph_of_odd`, `isMinimizerInG_of_odd`.
* Remark 1.2 (lines 78–80): `isInG_three_one_iff`, `isMinimizerInG_three_one_iff`,
  `isInG_four_one_iff`, `isMinimizerInG_four_one_iff`, `isMinimizerInG_five_two_iff`,
  `isInG_dumbbellBicyclic_3_1_3`, `isMinimizerInG_six_two_iff`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2304_06290

open SimpleGraph

/-! ### 1. Odd-Order Minimizers -/

section OddOrder

private lemma not_isTree_of_isInG_ceil_sub_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (hn : 3 ≤ n) (hG : IsInG G n (⌈(n : ℚ) / 2⌉₊ - 1)) :
    ¬ G.IsTree := by
  intro hT
  have hle := ceil_half_le_indepNum_of_isTree hT
  rw [hG.2.1, hG.2.2, ceil_half_nat_eq] at hle
  omega

/-- For odd `n ≥ 3`, the cycle graph `cycleGraph n` belongs to
$\mathbb{G}_{n, \lceil n/2 \rceil - 1}$. -/
theorem isInG_cycleGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    IsInG (cycleGraph n) n (⌈(n : ℚ) / 2⌉₊ - 1) := by
  refine isInG_iff.mpr ⟨?_, Fintype.card_fin n, indepNum_cycleGraph_of_odd hn hodd⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact connected_cycleGraph_add_one

/-- For odd `n ≥ 3`, a finite simple graph `G` is a spectral-radius minimizer in
$\mathbb{G}_{n, \lceil n/2 \rceil - 1}$ if and only if `G` is isomorphic to `cycleGraph n`. -/
theorem isMinimizerInG_of_odd {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    IsMinimizerInG G n (⌈(n : ℚ) / 2⌉₊ - 1) ↔ Nonempty (G ≃g cycleGraph n) := by
  have hCin : IsInG (cycleGraph n) n (⌈(n : ℚ) / 2⌉₊ - 1) :=
    isInG_cycleGraph_of_odd hn hodd
  have hCnotTree : ¬ (cycleGraph n).IsTree :=
    not_isTree_of_isInG_ceil_sub_one hn hCin
  have hCspec : (cycleGraph n).adjSpectralRadius = 2 := by
    have hiff := (two_le_adjSpectralRadius_of_not_isTree hCin.1 hCnotTree).2
    refine hiff.mpr ?_
    rw [Fintype.card_fin]
    exact ⟨Iso.refl⟩
  constructor
  · intro hmin
    have hG := hmin.isInG
    have hnotTree := not_isTree_of_isInG_ceil_sub_one hn hG
    obtain ⟨hge, hiff⟩ := two_le_adjSpectralRadius_of_not_isTree hG.1 hnotTree
    have hle : G.adjSpectralRadius ≤ 2 :=
      (hmin.adjSpectralRadius_le hCin).trans_eq hCspec
    have heq : G.adjSpectralRadius = 2 := le_antisymm hle hge
    obtain ⟨e⟩ := hiff.mp heq
    rw [hG.2.1] at e
    exact ⟨e⟩
  · rintro ⟨e⟩
    rw [iso_isMinimizerInG_iff e]
    refine isMinimizerInG_of_forall hCin fun H _ hH ↦ ?_
    rw [hCspec]
    exact (two_le_adjSpectralRadius_of_not_isTree hH.1
      (not_isTree_of_isInG_ceil_sub_one hn hH)).1

end OddOrder

/-! ### 2. Small-Order Completeness Cases -/

section SmallOrders

private lemma indepNum_top_fin {n : ℕ} (hn : 1 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).indepNum = 1 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (⊤ : SimpleGraph (Fin n)).exists_isNIndepSet_indepNum
    rw [← hs.2]
    refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
    by_contra hne
    exact hs.1 hu hv hne hne
  · let v₀ : Fin n := ⟨0, by omega⟩
    have hind : (⊤ : SimpleGraph (Fin n)).IsIndepSet ({v₀} : Finset (Fin n)) := by
      intro u hu v hv hne _
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
      exact hne (hu.trans hv.symm)
    simpa using hind.card_le_indepNum

private lemma isInG_top_one {n : ℕ} (hn : 1 ≤ n) :
    IsInG (⊤ : SimpleGraph (Fin n)) n 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact isInG_iff.mpr ⟨connected_top, Fintype.card_fin n, indepNum_top_fin hn⟩

private lemma isInG_one_iff_iso_top {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (hn : 1 ≤ n) :
    IsInG G n 1 ↔ Nonempty (G ≃g (⊤ : SimpleGraph (Fin n))) := by
  constructor
  · intro hG
    have htop : ∀ u v : V, u ≠ v → G.Adj u v := by
      intro u v huv
      by_contra hnadj
      classical
      let s : Finset V := {u, v}
      have hind : G.IsIndepSet (s : Set V) := by
        intro x hx y hy hxy hadj
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, s] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact hxy rfl
        · exact hnadj hadj
        · exact hnadj hadj.symm
        · exact hxy rfl
      have hcard : s.card = 2 := Finset.card_pair huv
      have hle : 2 ≤ G.indepNum := hcard ▸ hind.card_le_indepNum
      have hind1 := hG.2.2
      omega
    let e : V ≃ Fin n := Fintype.equivFinOfCardEq hG.2.1
    refine ⟨⟨e, ?_⟩⟩
    intro u v
    simp only [top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    exact ⟨htop u v, fun h ↦ G.ne_of_adj h⟩
  · rintro ⟨e⟩
    exact (iso_isInG_iff e).mpr (isInG_top_one hn)

private lemma isMinimizerInG_one_iff_iso_top {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hn : 1 ≤ n) :
    IsMinimizerInG G n 1 ↔ Nonempty (G ≃g (⊤ : SimpleGraph (Fin n))) := by
  constructor
  · intro hmin
    exact (isInG_one_iff_iso_top hn).mp hmin.isInG
  · rintro ⟨e⟩
    rw [iso_isMinimizerInG_iff e]
    refine isMinimizerInG_of_forall (isInG_top_one hn) fun H _ hH ↦ ?_
    obtain ⟨eH⟩ := (isInG_one_iff_iso_top hn).mp hH
    rw [eH.adjSpectralRadius_eq]

/-- A finite simple graph belongs to $\mathbb{G}_{3, 1}$ if and only if it is isomorphic to the
complete graph $K_3$. -/
theorem isInG_three_one_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    IsInG G 3 1 ↔ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 3))) :=
  isInG_one_iff_iso_top (by omega)

/-- A finite simple graph is a spectral-radius minimizer in $\mathbb{G}_{3, 1}$ if and only if it
is isomorphic to the complete graph $K_3$. -/
theorem isMinimizerInG_three_one_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    IsMinimizerInG G 3 1 ↔ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 3))) :=
  isMinimizerInG_one_iff_iso_top (by omega)

/-- A finite simple graph belongs to $\mathbb{G}_{4, 1}$ if and only if it is isomorphic to the
complete graph $K_4$. -/
theorem isInG_four_one_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    IsInG G 4 1 ↔ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) :=
  isInG_one_iff_iso_top (by omega)

/-- A finite simple graph is a spectral-radius minimizer in $\mathbb{G}_{4, 1}$ if and only if it
is isomorphic to the complete graph $K_4$. -/
theorem isMinimizerInG_four_one_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    IsMinimizerInG G 4 1 ↔ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) :=
  isMinimizerInG_one_iff_iso_top (by omega)

/-- A finite simple graph is a spectral-radius minimizer in $\mathbb{G}_{5, 2}$ if and only if it
is isomorphic to the 5-cycle `cycleGraph 5`. -/
theorem isMinimizerInG_five_two_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    IsMinimizerInG G 5 2 ↔ Nonempty (G ≃g cycleGraph 5) := by
  have hceil : ⌈(5 : ℚ) / 2⌉₊ - 1 = 2 := by
    change ⌈((5 : ℕ) : ℚ) / 2⌉₊ - 1 = 2
    rw [ceil_half_nat_eq]
  rw [← hceil]
  exact isMinimizerInG_of_odd (by omega) ⟨2, rfl⟩

/-- The dumbbell bicyclic graph `dumbbellBicyclic 3 1 3` belongs to $\mathbb{G}_{6, 2}$. -/
theorem isInG_dumbbellBicyclic_3_1_3 : IsInG (dumbbellBicyclic 3 1 3) 6 2 := by
  refine isInG_iff.mpr ⟨connected_dumbbellBicyclic (by omega) (by omega) (by omega), ?_, ?_⟩
  · simpa using card_verts_fin2_chain3 (m := 3) (p := 1) (q := 3) (by omega) (by omega) (by omega)
  · rw [indepNum_dumbbellBicyclic (by omega) (by omega) (by omega)]
    have hodd : (Odd 3 ∧ Odd 1) ∨ (Odd 3 ∧ Odd 3) ∨ (Odd 1 ∧ Odd 3) :=
      Or.inl ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hodd hn]
    change ⌈((6 : ℕ) : ℚ) / 2⌉₊ - 1 = 2
    rw [ceil_half_nat_eq]

private lemma adjSpectralRadius_dumbbellBicyclic_3_1_3_lt :
    (dumbbellBicyclic 3 1 3).adjSpectralRadius < 5 / 2 := by
  let G := dumbbellBicyclic 3 1 3
  let y : (Fin 2 ⊕ Σ e : Fin 3, Fin (![3, 1, 3] e - 1)) → ℝ :=
    Sum.elim (fun _ ↦ 7) (fun _ ↦ 5)
  have hy_nn : ∀ v, 0 ≤ y v := by
    rintro (u | ⟨e, i⟩) <;> simp [y]
  have hy_ne : y ≠ 0 := by
    intro h0
    have h := congrFun h0 (Sum.inl 0)
    simp [y] at h
  have huniv :
      (Finset.univ : Finset (Fin 2 ⊕ Σ e : Fin 3, Fin (![3, 1, 3] e - 1))) =
        {Sum.inl 0, Sum.inl 1,
         Sum.inr ⟨0, ⟨0, by decide⟩⟩, Sum.inr ⟨0, ⟨1, by decide⟩⟩,
         Sum.inr ⟨2, ⟨0, by decide⟩⟩, Sum.inr ⟨2, ⟨1, by decide⟩⟩} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases x with u | ⟨e, i⟩
    · fin_cases u <;> simp
    · fin_cases e
      · fin_cases i <;> simp
      · exact Fin.elim0 i
      · fin_cases i <;> simp
  have hmul : ∀ v, (G.adjMatrix ℝ *ᵥ y) v < (5 / 2 : ℝ) * y v := by
    intro v
    rw [adjMatrix_mulVec_apply]
    have hsum_eq :
        ∑ u ∈ G.neighborFinset v, y u =
          ∑ u : Fin 2 ⊕ Σ e : Fin 3, Fin (![3, 1, 3] e - 1),
            if G.Adj v u then y u else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u
      simp [mem_neighborFinset]
    rw [hsum_eq, huniv]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, Fin.mk.injEq, reduceCtorEq,
      or_self, not_false_eq_true, and_false, false_and, Fin.reduceEq, heq_eq_eq]
    rcases v with u | ⟨e, i⟩
    · fin_cases u <;>
        simp [G, y, Fin.exists_fin_succ] <;> norm_num
    · fin_cases e
      · fin_cases i <;> simp [G, y] <;> norm_num
      · exact Fin.elim0 i
      · fin_cases i <;> simp [G, y] <;> norm_num
  exact (perronFrobenius_subeig_lt
    (connected_dumbbellBicyclic (by omega) (by omega) (by omega))
    hy_nn hy_ne (fun v ↦ (hmul v).le) ⟨Sum.inl 0, hmul (Sum.inl 0)⟩).2

private lemma eight_div_three_le_adjSpectralRadius_of_card_six_of_eight_le_edges
    {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 6) (hedges : 8 ≤ H.edgeFinset.card) :
    (8 / 3 : ℝ) ≤ H.adjSpectralRadius := by
  let c : W → ℝ := fun _ ↦ 1
  have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hc : c ≠ 0 := by
    intro h0
    obtain ⟨w₀⟩ := hne
    have := congrFun h0 w₀
    simp [c] at this
  have hcc : c ⬝ᵥ c = 6 := by
    simp [dotProduct, c, hcard]
  have hcAc : c ⬝ᵥ (H.adjMatrix ℝ *ᵥ c) = 2 * (H.edgeFinset.card : ℝ) := by
    simp only [dotProduct, c, one_mul, adjMatrix_mulVec_apply, Finset.sum_const, nsmul_eq_mul,
      mul_one, card_neighborFinset_eq_degree]
    have hsum : (∑ v : W, (H.degree v : ℝ)) = ((∑ v : W, H.degree v : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hsum, H.sum_degrees_eq_twice_card_edges]
    push_cast; rfl
  refine le_adjSpectralRadius_of_dotProduct_mulVec hc ?_
  rw [hcc, hcAc]
  have hedges' : (8 : ℝ) ≤ (H.edgeFinset.card : ℝ) := by exact_mod_cast hedges
  linarith

private lemma exists_edge_crossing_of_walk {W : Type*} {H : SimpleGraph W}
    (B : Finset W) {u v : W} (p : H.Walk u v) (hu : u ∈ B) (hv : v ∉ B) :
    ∃ x ∈ B, ∃ y ∉ B, H.Adj x y := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hadj p' ih =>
    by_cases hb : b ∈ B
    · exact ih hb hv
    · exact ⟨a, hu, b, hb, hadj⟩

private lemma iso_dumbbellBicyclic_3_1_3_of_card_six_edges_seven
    {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hConn : H.Connected) (hcard : Fintype.card W = 6)
    (hind : H.indepNum = 2) (hedges : H.edgeFinset.card = 7) :
    Nonempty (H ≃g dumbbellBicyclic 3 1 3) := by
  classical
  let K : SimpleGraph W := Hᶜ
  have hK_tri : ∀ a b c : W, K.Adj a b → K.Adj b c → K.Adj a c → False := by
    intro a b c hab hbc hac
    have hne_ab : a ≠ b := K.ne_of_adj hab
    have hne_bc : b ≠ c := K.ne_of_adj hbc
    have hne_ac : a ≠ c := K.ne_of_adj hac
    let s : Finset W := {a, b, c}
    have hs_card : s.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne_bc]
      simp [hne_ab, hne_ac]
    have hs_ind : H.IsIndepSet (s : Set W) := by
      intro x hx y hy hxy hadj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, s] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact hxy rfl
      · exact hab.2 hadj
      · exact hac.2 hadj
      · exact hab.2 hadj.symm
      · exact hxy rfl
      · exact hbc.2 hadj
      · exact hac.2 hadj.symm
      · exact hbc.2 hadj.symm
      · exact hxy rfl
    have h3 : 3 ≤ H.indepNum := hs_card ▸ hs_ind.card_le_indepNum
    omega
  have hdeg_add : ∀ v : W, H.degree v + K.degree v = 5 := by
    intro v
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    have hdisj : Disjoint (H.neighborFinset v) (K.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro w hwH hwK
      rw [mem_neighborFinset] at hwH hwK
      exact hwK.2 hwH
    have hunion : H.neighborFinset v ∪ K.neighborFinset v = Finset.univ.erase v := by
      ext w
      simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
        and_true, K, compl_adj]
      constructor
      · rintro (h | ⟨hne, _⟩)
        · exact (H.ne_of_adj h).symm
        · exact hne.symm
      · intro hne
        by_cases hadj : H.Adj v w
        · exact Or.inl hadj
        · exact Or.inr ⟨hne.symm, hadj⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, hcard]
  have hsum_K : ∑ v : W, K.degree v = 16 := by
    have hsum_both : ∑ v : W, (H.degree v + K.degree v) = 30 := by
      simp only [hdeg_add, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
    rw [Finset.sum_add_distrib, H.sum_degrees_eq_twice_card_edges, hedges] at hsum_both
    omega
  have hneW : (Finset.univ : Finset W).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ (fun v ↦ K.degree v) hneW
  let Δ := K.degree u
  have hΔ_le : ∀ v : W, K.degree v ≤ Δ := fun v ↦ hu_max v (Finset.mem_univ v)
  have hΔ_ge3 : 3 ≤ Δ := by
    have hle : ∑ v : W, K.degree v ≤ ∑ _v : W, Δ :=
      Finset.sum_le_sum fun v _ ↦ hΔ_le v
    simp only [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at hle
    omega
  have hΔ_le5 : Δ ≤ 5 := by
    have := hdeg_add u
    omega
  let A : Finset W := K.neighborFinset u
  let B : Finset W := Finset.univ \ A
  have hA_card : A.card = Δ := card_neighborFinset_eq_degree K u
  have hB_card : B.card = 6 - Δ := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, hA_card]
  have hu_mem_B : u ∈ B := by
    simp [B, A, mem_neighborFinset]
  have hA_ind : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ¬ K.Adj a₁ a₂ := by
    intro a₁ ha₁ a₂ ha₂ hadj
    rw [mem_neighborFinset] at ha₁ ha₂
    exact hK_tri u a₁ a₂ ha₁ hadj ha₂
  have hA_nbr_sub : ∀ a ∈ A, K.neighborFinset a ⊆ B := by
    intro a ha w hw
    simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hwA
    exact hA_ind a ha w hwA ((K.mem_neighborFinset a w).mp hw)
  have hA_deg_le : ∀ a ∈ A, K.degree a ≤ 6 - Δ := by
    intro a ha
    rw [← card_neighborFinset_eq_degree, ← hB_card]
    exact Finset.card_le_card (hA_nbr_sub a ha)
  have hsum_split : (∑ a ∈ A, K.degree a) + (∑ b ∈ B, K.degree b) = 16 := by
    have hdisj : Disjoint A B := Finset.disjoint_sdiff
    have hunion : A ∪ B = Finset.univ := by
      ext v
      simp [B]
    rw [← Finset.sum_union hdisj, hunion, hsum_K]
  have hΔ_eq3 : Δ = 3 := by
    by_cases h5 : Δ = 5
    · have hsumA : ∑ a ∈ A, K.degree a ≤ 5 := by
        calc ∑ a ∈ A, K.degree a ≤ ∑ _a ∈ A, (6 - Δ) := Finset.sum_le_sum hA_deg_le
        _ = A.card * (6 - Δ) := by simp
        _ = 5 := by rw [hA_card, h5]
      have hsumB : ∑ b ∈ B, K.degree b ≤ 5 := by
        calc ∑ b ∈ B, K.degree b ≤ ∑ _b ∈ B, Δ := Finset.sum_le_sum fun b _ ↦ hΔ_le b
        _ = B.card * Δ := by simp
        _ = 5 := by rw [hB_card, h5]
      omega
    · by_cases h4 : Δ = 4
      · exfalso
        have hsumA_le : ∑ a ∈ A, K.degree a ≤ 8 := by
          calc ∑ a ∈ A, K.degree a ≤ ∑ _a ∈ A, (6 - Δ) := Finset.sum_le_sum hA_deg_le
          _ = A.card * (6 - Δ) := by simp
          _ = 8 := by rw [hA_card, h4]
        have hsumB_le : ∑ b ∈ B, K.degree b ≤ 8 := by
          calc ∑ b ∈ B, K.degree b ≤ ∑ _b ∈ B, Δ := Finset.sum_le_sum fun b _ ↦ hΔ_le b
          _ = B.card * Δ := by simp
          _ = 8 := by rw [hB_card, h4]
        have hsumA_eq : ∑ a ∈ A, K.degree a = ∑ _a ∈ A, 2 := by
          simp only [Finset.sum_const, hA_card, h4, smul_eq_mul]
          omega
        have hA_deg2 : ∀ a ∈ A, K.degree a = 2 := by
          intro a ha
          have hle2 : ∀ x ∈ A, K.degree x ≤ 2 := fun x hx ↦ by
            have := hA_deg_le x hx; omega
          by_contra hne2
          have hlt : K.degree a < 2 := lt_of_le_of_ne (hle2 a ha) hne2
          have hsum_lt : ∑ x ∈ A, K.degree x < ∑ _x ∈ A, 2 :=
            Finset.sum_lt_sum hle2 ⟨a, ha, hlt⟩
          omega
        have hno_cross : ∀ x ∈ B, ∀ y ∉ B, ¬ H.Adj x y := by
          intro x hx y hy
          have hyA : y ∈ A := by
            simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hy
            exact hy
          have hsub := hA_nbr_sub y hyA
          have hcard_eq : B.card ≤ (K.neighborFinset y).card := by
            rw [card_neighborFinset_eq_degree, hA_deg2 y hyA, hB_card, h4]
          have hnbr_eq : K.neighborFinset y = B := Finset.eq_of_subset_of_card_le hsub hcard_eq
          have hKyx : K.Adj y x := (K.mem_neighborFinset y x).mp (hnbr_eq.symm ▸ hx)
          exact fun hHxy ↦ hKyx.2 hHxy.symm
        obtain ⟨a₀, ha₀⟩ : A.Nonempty := Finset.card_pos.mp (by rw [hA_card]; omega)
        have ha₀_notB : a₀ ∉ B := by simp [B, ha₀]
        obtain ⟨p⟩ := hConn u a₀
        obtain ⟨x, hxB, y, hyB, hHxy⟩ := exists_edge_crossing_of_walk B p hu_mem_B ha₀_notB
        exact hno_cross x hxB y hyB hHxy
      · omega
  have hA3 : A.card = 3 := by rw [hA_card, hΔ_eq3]
  have hB3 : B.card = 3 := by rw [hB_card, hΔ_eq3]
  have hdouble :
      ∑ a ∈ A, K.degree a = ∑ b ∈ B, (K.neighborFinset b ∩ A).card := by
    have h1 : ∀ a ∈ A, K.degree a = ∑ b ∈ B, if K.Adj a b then 1 else 0 := by
      intro a ha
      rw [← card_neighborFinset_eq_degree, ← Finset.card_filter]
      congr 1
      ext b
      simp only [Finset.mem_filter, mem_neighborFinset]
      exact ⟨fun h ↦ ⟨hA_nbr_sub a ha ((K.mem_neighborFinset a b).mpr h), h⟩, fun h ↦ h.2⟩
    have h2 : ∀ b ∈ B, (K.neighborFinset b ∩ A).card = ∑ a ∈ A, if K.Adj a b then 1 else 0 := by
      intro b _
      rw [← Finset.card_filter]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset]
      exact ⟨fun ⟨hadj, ha⟩ ↦ ⟨ha, hadj.symm⟩, fun ⟨ha, hadj⟩ ↦ ⟨hadj.symm, ha⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  have hB_deg_split : ∀ b ∈ B,
      K.degree b = (K.neighborFinset b ∩ A).card + (K.neighborFinset b ∩ B).card := by
    intro b _
    rw [← card_neighborFinset_eq_degree]
    have hdisj : Disjoint (K.neighborFinset b ∩ A) (K.neighborFinset b ∩ B) :=
      Finset.disjoint_sdiff.mono Finset.inter_subset_right Finset.inter_subset_right
    have hunion : (K.neighborFinset b ∩ A) ∪ (K.neighborFinset b ∩ B) = K.neighborFinset b := by
      ext w
      simp [B]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let SA := ∑ a ∈ A, K.degree a
  let dB := ∑ b ∈ B, (K.neighborFinset b ∩ B).card
  have hsumB_eq : ∑ b ∈ B, K.degree b = SA + dB := by
    rw [Finset.sum_congr rfl hB_deg_split, Finset.sum_add_distrib, ← hdouble]
  have hsumB_le9 : ∑ b ∈ B, K.degree b ≤ 9 := by
    calc ∑ b ∈ B, K.degree b ≤ ∑ _b ∈ B, 3 :=
          Finset.sum_le_sum fun b _ ↦ hΔ_eq3 ▸ hΔ_le b
    _ = 9 := by simp [hB3]
  have hB_ind : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ¬ K.Adj b₁ b₂ := by
    intro b₁ hb₁ b₂ hb₂ hadj
    have hne : b₁ ≠ b₂ := K.ne_of_adj hadj
    have hpos1 : 1 ≤ (K.neighborFinset b₁ ∩ B).card :=
      Finset.card_pos.mpr ⟨b₂, Finset.mem_inter.mpr ⟨(K.mem_neighborFinset b₁ b₂).mpr hadj, hb₂⟩⟩
    have hpos2 : 1 ≤ (K.neighborFinset b₂ ∩ B).card :=
      Finset.card_pos.mpr
        ⟨b₁, Finset.mem_inter.mpr ⟨(K.mem_neighborFinset b₂ b₁).mpr hadj.symm, hb₁⟩⟩
    have hdB_ge2 : 2 ≤ dB := by
      have hpair : ({b₁, b₂} : Finset W) ⊆ B := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset (f := fun b ↦ (K.neighborFinset b ∩ B).card) hpair
      rw [Finset.sum_pair hne] at hle
      omega
    have hdB_eq2 : dB = 2 := by omega
    have hsumB_eq9 : ∑ b ∈ B, K.degree b = 9 := by omega
    have hB_deg3 : ∀ b ∈ B, K.degree b = 3 := by
      intro b hb
      have hle3 : ∀ x ∈ B, K.degree x ≤ 3 := fun x _ ↦ hΔ_eq3 ▸ hΔ_le x
      by_contra hne3
      have hlt : K.degree b < 3 := lt_of_le_of_ne (hle3 b hb) hne3
      have hsum_lt : ∑ x ∈ B, K.degree x < ∑ _x ∈ B, 3 :=
        Finset.sum_lt_sum hle3 ⟨b, hb, hlt⟩
      simp [hB3] at hsum_lt
      omega
    have hpair_le :
        (K.neighborFinset b₁ ∩ B).card + (K.neighborFinset b₂ ∩ B).card ≤ dB := by
      have hpair : ({b₁, b₂} : Finset W) ⊆ B := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset (f := fun b ↦ (K.neighborFinset b ∩ B).card) hpair
      rw [Finset.sum_pair hne] at hle
      exact hle
    have hcB1 : (K.neighborFinset b₁ ∩ B).card = 1 := by omega
    have hcB2 : (K.neighborFinset b₂ ∩ B).card = 1 := by omega
    have hcA1 : (K.neighborFinset b₁ ∩ A).card = 2 := by
      have := hB_deg_split b₁ hb₁
      have := hB_deg3 b₁ hb₁
      omega
    have hcA2 : (K.neighborFinset b₂ ∩ A).card = 2 := by
      have := hB_deg_split b₂ hb₂
      have := hB_deg3 b₂ hb₂
      omega
    have hunion_sub : (K.neighborFinset b₁ ∩ A) ∪ (K.neighborFinset b₂ ∩ A) ⊆ A :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hunion_le : ((K.neighborFinset b₁ ∩ A) ∪ (K.neighborFinset b₂ ∩ A)).card ≤ 3 :=
      hA3 ▸ Finset.card_le_card hunion_sub
    have hinter_pos :
        0 < ((K.neighborFinset b₁ ∩ A) ∩ (K.neighborFinset b₂ ∩ A)).card := by
      have h := Finset.card_union_add_card_inter
        (K.neighborFinset b₁ ∩ A) (K.neighborFinset b₂ ∩ A)
      omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hinter_pos
    simp only [Finset.mem_inter, mem_neighborFinset] at ha
    exact hK_tri b₁ b₂ a hadj ha.2.1 ha.1.1
  have hdB_zero : dB = 0 := by
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    simp only [Finset.mem_inter, mem_neighborFinset] at hw
    exact hB_ind b hb w hw.2 hw.1
  have hSA_eq8 : SA = 8 := by omega
  let P_H := (A ×ˢ B).filter fun p : W × W ↦ H.Adj p.1 p.2
  let P_K := (A ×ˢ B).filter fun p : W × W ↦ K.Adj p.1 p.2
  have hPK_card : P_K.card = 8 := by
    rw [← hSA_eq8]
    have hsum_A : SA = ∑ a ∈ A, (B.filter fun b ↦ K.Adj a b).card := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [← card_neighborFinset_eq_degree]
      congr 1
      ext b
      simp only [Finset.mem_filter, mem_neighborFinset]
      exact ⟨fun h ↦ ⟨hA_nbr_sub a ha ((K.mem_neighborFinset a b).mpr h), h⟩, fun h ↦ h.2⟩
    rw [hsum_A]
    have hbi : P_K.card = ∑ a ∈ A, (B.filter fun b ↦ K.Adj a b).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.card_filter]
    exact hbi
  have hPH_card : P_H.card = 1 := by
    have hdisj : Disjoint P_H P_K := by
      rw [Finset.disjoint_left]
      intro p hpH hpK
      simp only [P_H, P_K, Finset.mem_filter, K, compl_adj] at hpH hpK
      exact hpK.2.2 hpH.2
    have hunion : P_H ∪ P_K = A ×ˢ B := by
      ext ⟨a, b⟩
      simp only [P_H, P_K, Finset.mem_union, Finset.mem_filter, Finset.mem_product, K, compl_adj]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · rintro ⟨ha, hb⟩
        have hne : a ≠ b := by
          intro h; subst h
          simp [B, ha] at hb
        by_cases hadj : H.Adj a b
        · exact Or.inl ⟨⟨ha, hb⟩, hadj⟩
        · exact Or.inr ⟨⟨ha, hb⟩, hne, hadj⟩
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_product, hA3, hB3, hPK_card] at htot
    omega
  obtain ⟨⟨a₀, b₀⟩, hPH_eq⟩ := Finset.card_eq_one.mp hPH_card
  have hab₀_mem : (a₀, b₀) ∈ P_H := by rw [hPH_eq]; exact Finset.mem_singleton_self _
  simp only [P_H, Finset.mem_filter, Finset.mem_product] at hab₀_mem
  obtain ⟨⟨ha₀, hb₀⟩, hH_a₀b₀⟩ := hab₀_mem
  have hcross_iff : ∀ a ∈ A, ∀ b ∈ B, H.Adj a b ↔ a = a₀ ∧ b = b₀ := by
    intro a ha b hb
    constructor
    · intro hadj
      have hmem : (a, b) ∈ P_H :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hadj⟩
      rw [hPH_eq, Finset.mem_singleton, Prod.mk.injEq] at hmem
      exact hmem
    · rintro ⟨rfl, rfl⟩
      exact hH_a₀b₀
  have hA_erase : (A.erase a₀).card = 2 := by
    rw [Finset.card_erase_of_mem ha₀, hA3]
  have hB_erase : (B.erase b₀).card = 2 := by
    rw [Finset.card_erase_of_mem hb₀, hB3]
  obtain ⟨a₁, a₂, ha₁₂, hA_eq⟩ := Finset.card_eq_two.mp hA_erase
  obtain ⟨b₁, b₂, hb₁₂, hB_eq⟩ := Finset.card_eq_two.mp hB_erase
  have ha₁_mem : a₁ ∈ A ∧ a₁ ≠ a₀ := by
    have h : a₁ ∈ A.erase a₀ := by rw [hA_eq]; simp
    exact ⟨Finset.mem_of_mem_erase h, Finset.ne_of_mem_erase h⟩
  have ha₂_mem : a₂ ∈ A ∧ a₂ ≠ a₀ := by
    have h : a₂ ∈ A.erase a₀ := by rw [hA_eq]; simp
    exact ⟨Finset.mem_of_mem_erase h, Finset.ne_of_mem_erase h⟩
  have hb₁_mem : b₁ ∈ B ∧ b₁ ≠ b₀ := by
    have h : b₁ ∈ B.erase b₀ := by rw [hB_eq]; simp
    exact ⟨Finset.mem_of_mem_erase h, Finset.ne_of_mem_erase h⟩
  have hb₂_mem : b₂ ∈ B ∧ b₂ ≠ b₀ := by
    have h : b₂ ∈ B.erase b₀ := by rw [hB_eq]; simp
    exact ⟨Finset.mem_of_mem_erase h, Finset.ne_of_mem_erase h⟩
  have hAB_ne : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := by
    intro a ha b hb h; subst h; simp [B, ha] at hb
  have hA_clique : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → H.Adj x y := by
    intro x hx y hy hxy
    by_contra hnadj
    exact hA_ind x hx y hy ⟨hxy, hnadj⟩
  have hB_clique : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → H.Adj x y := by
    intro x hx y hy hxy
    by_contra hnadj
    exact hB_ind x hx y hy ⟨hxy, hnadj⟩
  let f : (Fin 2 ⊕ Σ e : Fin 3, Fin (![3, 1, 3] e - 1)) → W := fun x ↦
    match x with
    | Sum.inl u => if u = 0 then a₀ else b₀
    | Sum.inr ⟨e, i⟩ =>
      if e = 0 then (if i.1 = 0 then a₁ else a₂) else (if i.1 = 0 then b₁ else b₂)
  let g : W → (Fin 2 ⊕ Σ e : Fin 3, Fin (![3, 1, 3] e - 1)) := fun w ↦
    if w = a₀ then Sum.inl 0
    else if w = b₀ then Sum.inl 1
    else if w = a₁ then Sum.inr ⟨0, ⟨0, by decide⟩⟩
    else if w = a₂ then Sum.inr ⟨0, ⟨1, by decide⟩⟩
    else if w = b₁ then Sum.inr ⟨2, ⟨0, by decide⟩⟩
    else Sum.inr ⟨2, ⟨1, by decide⟩⟩
  have hf_inj : Function.Injective f := by
    refine Function.LeftInverse.injective (g := g) fun x ↦ ?_
    have hne_b₀a₀ : b₀ ≠ a₀ := (hAB_ne a₀ ha₀ b₀ hb₀).symm
    have hne_a₁b₀ : a₁ ≠ b₀ := hAB_ne a₁ ha₁_mem.1 b₀ hb₀
    have hne_a₂b₀ : a₂ ≠ b₀ := hAB_ne a₂ ha₂_mem.1 b₀ hb₀
    have hne_b₁a₀ : b₁ ≠ a₀ := (hAB_ne a₀ ha₀ b₁ hb₁_mem.1).symm
    have hne_b₁a₁ : b₁ ≠ a₁ := (hAB_ne a₁ ha₁_mem.1 b₁ hb₁_mem.1).symm
    have hne_b₁a₂ : b₁ ≠ a₂ := (hAB_ne a₂ ha₂_mem.1 b₁ hb₁_mem.1).symm
    have hne_b₂a₀ : b₂ ≠ a₀ := (hAB_ne a₀ ha₀ b₂ hb₂_mem.1).symm
    have hne_b₂a₁ : b₂ ≠ a₁ := (hAB_ne a₁ ha₁_mem.1 b₂ hb₂_mem.1).symm
    have hne_b₂a₂ : b₂ ≠ a₂ := (hAB_ne a₂ ha₂_mem.1 b₂ hb₂_mem.1).symm
    rcases x with u | ⟨e, i⟩
    · fin_cases u
      · simp [f, g]
      · simp [f, g, hne_b₀a₀]
    · fin_cases e
      · fin_cases i
        · simp [f, g, ha₁_mem.2, hne_a₁b₀]
        · simp [f, g, ha₂_mem.2, hne_a₂b₀, ha₁₂.symm]
      · exact Fin.elim0 i
      · fin_cases i
        · simp [f, g, hne_b₁a₀, hb₁_mem.2, hne_b₁a₁, hne_b₁a₂]
        · simp [f, g, hne_b₂a₀, hb₂_mem.2, hne_b₂a₁, hne_b₂a₂, hb₁₂.symm]
  have hf_bij : Function.Bijective f := by
    refine Fintype.bijective_iff_injective_and_card f |>.mpr ⟨hf_inj, ?_⟩
    rw [hcard]
    simpa using card_verts_fin2_chain3 (m := 3) (p := 1) (q := 3) (by omega) (by omega) (by omega)
  let eqv := Equiv.ofBijective f hf_bij
  have hH_a₀a₁ : H.Adj a₀ a₁ := hA_clique a₀ ha₀ a₁ ha₁_mem.1 ha₁_mem.2.symm
  have hH_a₀a₂ : H.Adj a₀ a₂ := hA_clique a₀ ha₀ a₂ ha₂_mem.1 ha₂_mem.2.symm
  have hH_a₁a₂ : H.Adj a₁ a₂ := hA_clique a₁ ha₁_mem.1 a₂ ha₂_mem.1 ha₁₂
  have hH_b₀b₁ : H.Adj b₀ b₁ := hB_clique b₀ hb₀ b₁ hb₁_mem.1 hb₁_mem.2.symm
  have hH_b₀b₂ : H.Adj b₀ b₂ := hB_clique b₀ hb₀ b₂ hb₂_mem.1 hb₂_mem.2.symm
  have hH_b₁b₂ : H.Adj b₁ b₂ := hB_clique b₁ hb₁_mem.1 b₂ hb₂_mem.1 hb₁₂
  have hH_na₀b₁ : ¬ H.Adj a₀ b₁ := by
    rw [hcross_iff a₀ ha₀ b₁ hb₁_mem.1]; exact fun h ↦ hb₁_mem.2 h.2
  have hH_na₀b₂ : ¬ H.Adj a₀ b₂ := by
    rw [hcross_iff a₀ ha₀ b₂ hb₂_mem.1]; exact fun h ↦ hb₂_mem.2 h.2
  have hH_na₁b₀ : ¬ H.Adj a₁ b₀ := by
    rw [hcross_iff a₁ ha₁_mem.1 b₀ hb₀]; exact fun h ↦ ha₁_mem.2 h.1
  have hH_na₁b₁ : ¬ H.Adj a₁ b₁ := by
    rw [hcross_iff a₁ ha₁_mem.1 b₁ hb₁_mem.1]; exact fun h ↦ ha₁_mem.2 h.1
  have hH_na₁b₂ : ¬ H.Adj a₁ b₂ := by
    rw [hcross_iff a₁ ha₁_mem.1 b₂ hb₂_mem.1]; exact fun h ↦ ha₁_mem.2 h.1
  have hH_na₂b₀ : ¬ H.Adj a₂ b₀ := by
    rw [hcross_iff a₂ ha₂_mem.1 b₀ hb₀]; exact fun h ↦ ha₂_mem.2 h.1
  have hH_na₂b₁ : ¬ H.Adj a₂ b₁ := by
    rw [hcross_iff a₂ ha₂_mem.1 b₁ hb₁_mem.1]; exact fun h ↦ ha₂_mem.2 h.1
  have hH_na₂b₂ : ¬ H.Adj a₂ b₂ := by
    rw [hcross_iff a₂ ha₂_mem.1 b₂ hb₂_mem.1]; exact fun h ↦ ha₂_mem.2 h.1
  have hiso : dumbbellBicyclic 3 1 3 ≃g H :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro x y
        change H.Adj (f x) (f y) ↔ (dumbbellBicyclic 3 1 3).Adj x y
        rcases x with u | ⟨e, i⟩ <;> rcases y with v | ⟨e', j⟩
        · fin_cases u <;> fin_cases v <;>
            simp [f, hH_a₀b₀, hH_a₀b₀.symm, Fin.exists_fin_succ]
        · fin_cases u <;> fin_cases e'
          · fin_cases j <;> simp [f, hH_a₀a₁, hH_a₀a₂]
          · exact Fin.elim0 j
          · fin_cases j <;> simp [f, hH_na₀b₁, hH_na₀b₂]
          · fin_cases j <;> rw [H.adj_comm] <;> simp [f, hH_na₁b₀, hH_na₂b₀]
          · exact Fin.elim0 j
          · fin_cases j <;> simp [f, hH_b₀b₁, hH_b₀b₂]
        · fin_cases e <;> fin_cases v
          · fin_cases i <;> simp [f, hH_a₀a₁.symm, hH_a₀a₂.symm]
          · fin_cases i <;> simp [f, hH_na₁b₀, hH_na₂b₀]
          · exact Fin.elim0 i
          · exact Fin.elim0 i
          · fin_cases i <;> rw [H.adj_comm] <;> simp [f, hH_na₀b₁, hH_na₀b₂]
          · fin_cases i <;> simp [f, hH_b₀b₁.symm, hH_b₀b₂.symm]
        · fin_cases e <;> fin_cases e'
          · fin_cases i <;> fin_cases j <;> simp [f, hH_a₁a₂, hH_a₁a₂.symm]
          · exact Fin.elim0 j
          · fin_cases i <;> fin_cases j <;>
              simp [f, hH_na₁b₁, hH_na₁b₂, hH_na₂b₁, hH_na₂b₂]
          · exact Fin.elim0 i
          · exact Fin.elim0 i
          · exact Fin.elim0 i
          · fin_cases i <;> fin_cases j <;> rw [H.adj_comm] <;>
              simp [f, hH_na₁b₁, hH_na₁b₂, hH_na₂b₁, hH_na₂b₂]
          · exact Fin.elim0 j
          · fin_cases i <;> fin_cases j <;> simp [f, hH_b₁b₂, hH_b₁b₂.symm] }
  exact ⟨hiso.symm⟩

private lemma seven_le_card_edgeFinset_of_isInG_six_two
    {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH : IsInG H 6 2) :
    7 ≤ H.edgeFinset.card := by
  have hConn := hH.1
  have hcard := hH.2.1
  have hind := hH.2.2
  have hge5 : 5 ≤ H.edgeFinset.card := by
    classical
    obtain ⟨T, hTle, hT⟩ := hConn.exists_isTree_le
    have hTcard := hT.card_edgeFinset
    have hsub : T.edgeFinset ⊆ H.edgeFinset := by
      intro e he
      exact mem_edgeFinset.mpr (edgeSet_mono hTle (mem_edgeFinset.mp he))
    have hle := Finset.card_le_card hsub
    omega
  have hne5 : H.edgeFinset.card ≠ 5 := by
    intro h5
    have hcard_e : Nat.card H.edgeSet + 1 = Nat.card W := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card]
      change H.edgeFinset.card + 1 = Fintype.card W
      omega
    have hT : H.IsTree := isTree_iff_connected_and_card.mpr ⟨hConn, hcard_e⟩
    have hle := ceil_half_le_indepNum_of_isTree hT
    rw [hcard, hind, ceil_half_nat_eq] at hle
    omega
  have hne6 : H.edgeFinset.card ≠ 6 := by
    intro h6
    have hU : H.IsUnicyclic := isUnicyclic_iff.mpr ⟨hConn, by omega⟩
    have hle := half_le_indepNum_of_isUnicyclic hU
    rw [hcard, hind] at hle
    omega
  omega

/-- A finite simple graph is a spectral-radius minimizer in $\mathbb{G}_{6, 2}$ if and only if it
is isomorphic to the dumbbell bicyclic graph `dumbbellBicyclic 3 1 3`. -/
theorem isMinimizerInG_six_two_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    IsMinimizerInG G 6 2 ↔ Nonempty (G ≃g dumbbellBicyclic 3 1 3) := by
  have hBin := isInG_dumbbellBicyclic_3_1_3
  have hBlt := adjSpectralRadius_dumbbellBicyclic_3_1_3_lt
  constructor
  · intro hmin
    have hG := hmin.isInG
    have h7 := seven_le_card_edgeFinset_of_isInG_six_two hG
    have hnot8 : ¬ (8 ≤ G.edgeFinset.card) := by
      intro h8
      have hge := eight_div_three_le_adjSpectralRadius_of_card_six_of_eight_le_edges hG.2.1 h8
      have hle := hmin.adjSpectralRadius_le hBin
      linarith
    have heq7 : G.edgeFinset.card = 7 := by omega
    exact iso_dumbbellBicyclic_3_1_3_of_card_six_edges_seven hG.1 hG.2.1 hG.2.2 heq7
  · rintro ⟨e⟩
    rw [iso_isMinimizerInG_iff e]
    refine isMinimizerInG_of_forall hBin fun H _ hH ↦ ?_
    have h7 := seven_le_card_edgeFinset_of_isInG_six_two hH
    by_cases h8 : 8 ≤ H.edgeFinset.card
    · have hge := eight_div_three_le_adjSpectralRadius_of_card_six_of_eight_le_edges hH.2.1 h8
      linarith
    · have heq7 : H.edgeFinset.card = 7 := by omega
      obtain ⟨eH⟩ := iso_dumbbellBicyclic_3_1_3_of_card_six_edges_seven hH.1 hH.2.1 hH.2.2 heq7
      rw [eH.adjSpectralRadius_eq]

end SmallOrders

end Papers.arxiv_2304_06290
