module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Farrokhi Derakhshandeh Ghouchan,
   Ali Akbar Yazdan Pour, "Gr\"obner basis and Krull dimension of Lov\'asz-Saks-Sherijver ideal
   associated to a tree", arXiv:2305.18587, https://arxiv.org/abs/2305.18587. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Papers.arxiv_2305_18587.HilbertSeries
public import Papers.arxiv_2305_18587.PeelingExamples
public import Papers.arxiv_2305_18587.PendantDecomp

import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Krull Dimension Bounds, Connected-Component Formula, and Peeling Decomposition

Formalization of the Krull dimension results in Section 3 of `arXiv:2305.18587v1`, all proved
under standard Lean axioms:

## Main declarations

- `sup_card_treeInitialComplex_bounds`, `ringKrullDim_lssTwoIdeal_bounds`:
  Corollary 3.3 (`main.tex:586–600`), proving `n + 1 ≤ dim (S / L_T^K(2)) ≤ p(T) + n - 1` for
  every tree `T` on `n ≥ 2` vertices with `p(T)` pendant vertices.
- `componentMaxSet`, `componentMax_mem_treeInitialComplex`,
  `sup_card_treeInitialComplex_eq_sup_dFunc`: Equation (3) (`main.tex:686–688`), identifying the
  maximum face cardinality of `treeInitialComplex T hℓ` with
  `max_{U ⊆ V} (|U| + c(T[U])) = Finset.univ.sup (dFunc T)`.
- `ringKrullDim_lssTwoIdeal_eq_sup_dFunc`, `ringKrullDim_lssTwoIdeal_eq_card_pendantDecomp`,
  `ringKrullDim_lssIdeal_two_eq_card_pendantDecomp`: Proposition 3.4 (`main.tex:778–781`),
  proving `dim (S / L_T^K(2)) = |P(T)| + |P*(T)|` for every finite tree `T` and field `K`.
- `remark_3_witness`: Remark 3 (`main.tex:875–878`), exhibiting the explicit maximum-cardinality
  face `(A, A') ∈ Δ(T, ℓ)` formed by the maximum-labeled endpoints of `pendantDecompPaths T` and
  `pendantDecompVerts T`.
- `ringKrullDim_lssTwoIdeal_pathGraph`, `ringKrullDim_lssTwoIdeal_starGraph`,
  `ringKrullDim_lssTwoIdeal_fig1Tree`: Section 3 final examples (1)–(3) (`main.tex:880–886`).
-/

public section

namespace Papers.arxiv_2305_18587

/-! ### 1. Corollary 3.3: Pendant Bounds on the Krull Dimension -/

section PendantBounds

private lemma isIndepSet_coe_iff {V : Type*} (G : SimpleGraph V) (A : Finset V) :
    G.IsIndepSet (A : Set V) ↔ ∀ a ∈ A, ∀ b ∈ A, ¬G.Adj a b :=
  ⟨fun h _ ha _ hb hadj ↦ h ha hb (G.ne_of_adj hadj) hadj,
   fun h a ha b hb _ hadj ↦ h a ha b hb hadj⟩

private lemma two_le_degree_of_not_isPendant {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hconn : T.Connected) (hn : 2 ≤ Fintype.card V) {v : V}
    (hnp : ¬T.IsPendant v) : 2 ≤ T.degree v := by
  have hex : ∃ w : V, w ≠ v := by
    by_contra h; push Not at h
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦ (h a).trans (h b).symm
    omega
  obtain ⟨w, hwv⟩ := hex; obtain ⟨p⟩ := hconn v w
  have hpos : 0 < T.degree v := by
    cases p with
    | nil => exact absurd rfl hwv
    | @cons _ u _ hvu _ =>
      rw [← T.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (T.mem_neighborFinset v u).mpr hvu⟩
  rw [SimpleGraph.isPendant_iff] at hnp; omega

private lemma exists_gt_neighbor_of_two_le_degree {n : ℕ} {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n)))
    {v : Fin n} (hv0 : 0 < v.val) (hdeg : 2 ≤ T.degree v) :
    ∃ c : Fin n, T.Adj v c ∧ v < c := by
  obtain ⟨p, _, huniq⟩ :=
    (isAscendingLabeling_iff_unique_lt_neighbor hℓ.isTree (Equiv.refl (Fin n))).mp hℓ v hv0
  rw [← T.card_neighborFinset_eq_degree] at hdeg
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (T.neighborFinset v).card)
  have h1 : T.Adj v u₁ := (T.mem_neighborFinset v u₁).mp hu₁
  have h2 : T.Adj v u₂ := (T.mem_neighborFinset v u₂).mp hu₂
  by_cases hp1 : u₁ = p
  · exact ⟨u₂, h2, lt_of_le_of_ne (le_of_not_gt fun h ↦ hne (hp1.trans (huniq u₂ ⟨h2, h⟩).symm))
      (T.ne_of_adj h2)⟩
  · exact ⟨u₁, h1, lt_of_le_of_ne (le_of_not_gt fun h ↦ hp1 (huniq u₁ ⟨h1, h⟩)) (T.ne_of_adj h1)⟩

private lemma not_isPendant_neighbor_of_isPendant_three_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hconn : T.Connected) (hn : 3 ≤ Fintype.card V)
    {r s : V} (hr : T.IsPendant r) (hrs : T.Adj r s) : ¬T.IsPendant s := by
  classical
  intro hs
  have hr_u : ∀ w, T.Adj r w → w = s := fun w hw ↦
    let ⟨_, _, h⟩ := hr.existsUnique_adj; (h w hw).trans (h s hrs).symm
  have hs_u : ∀ w, T.Adj s w → w = r := fun w hw ↦
    let ⟨_, _, h⟩ := hs.existsUnique_adj; (h w hw).trans (h r hrs.symm).symm
  have hstay : ∀ {a b : V} (q : T.Walk a b), (a = r ∨ a = s) → b = r ∨ b = s := fun q ↦ by
    induction q with
    | nil => exact id
    | @cons _ y _ hxy _ ih =>
      rintro (rfl | rfl)
      · exact ih (Or.inr (hr_u y hxy))
      · exact ih (Or.inl (hs_u y hxy))
  have huniv : (Finset.univ : Finset V) ⊆ {r, s} := fun v _ ↦ by
    obtain ⟨p⟩ := hconn r v
    rcases hstay p (Or.inl rfl) with rfl | rfl <;> simp
  have hle : (Finset.univ : Finset V).card ≤ 2 :=
    (Finset.card_le_card huniv).trans Finset.card_le_two
  rw [Finset.card_univ] at hle; omega

private lemma unique_lt_neighbor_eq {n : ℕ} {T : SimpleGraph (Fin n)}
    (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n))) {w a₁ a₂ : Fin n}
    (h1 : T.Adj a₁ w) (hlt1 : a₁ < w) (h2 : T.Adj a₂ w) (hlt2 : a₂ < w) : a₁ = a₂ := by
  obtain ⟨_, _, huniq⟩ :=
    (isAscendingLabeling_iff_unique_lt_neighbor hℓ.isTree (Equiv.refl (Fin n))).mp hℓ w
      (lt_of_le_of_lt (Nat.zero_le _) hlt1)
  exact (huniq a₁ ⟨h1.symm, hlt1⟩).trans (huniq a₂ ⟨h2.symm, hlt2⟩).symm

/-- Combinatorial form of Corollary 3.3 (`main.tex:586–600`): for a tree `T` on `Fin n` (`2 ≤ n`)
whose root `0` is a pendant and whose labeling is BFS-compatible with distance from `0`, the
maximum face size of `treeInitialComplex T hℓ` lies in `[n + 1, p(T) + n - 1]`. -/
theorem sup_card_treeInitialComplex_bounds
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T.IsTree) (hroot : T.IsPendant (0 : Fin n))
    (hbfs : ∀ u v : Fin n, T.Adj u v → T.dist 0 u < T.dist 0 v → u < v) :
    let hℓ := (isAscendingLabeling_of_dist_lt hT 0 (Equiv.refl (Fin n))
      fun u v hadj hlt ↦ by simpa using hbfs u v hadj hlt).1
    let p := (Finset.univ.filter fun v : Fin n ↦ T.IsPendant v).card
    n + 1 ≤ (treeInitialComplex T hℓ).facesFinset.sup Finset.card ∧
      (treeInitialComplex T hℓ).facesFinset.sup Finset.card ≤ p + n - 1 := by
  intro hℓ p
  constructor
  · let vMax : Fin n := ⟨n - 1, by omega⟩
    let A : Finset (Fin n) := {vMax}
    have hmem : pairToSumFinset A Finset.univ ∈ treeInitialComplex T hℓ := by
      rw [mem_treeInitialComplex_iff]
      simp only [pairToSumFinset_def, Finset.toLeft_disjSum, Finset.toRight_disjSum]
      refine ⟨(isIndepSet_coe_iff T A).mpr fun a ha b hb hadj ↦ ?_, fun E hE _ ↦ ?_⟩
      · exact T.ne_of_adj hadj
          ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)
      · have hmax : ∀ x : Fin n, ¬(vMax < x) := fun x hlt ↦ by
          have hval : vMax.val < x.val := hlt; have := x.isLt; dsimp [vMax] at hval; omega
        rw [mem_pathsStarOfSet_iff, mem_pathsStarF_iff] at hE
        rcases hE with hEdge | hPath
        · obtain ⟨u, _, _, _, ⟨a, ha0, hau, _, _⟩, _⟩ := mem_edgesF_iff.mp hEdge
          have haA : a ∈ A := by_contra fun h ↦ by simp [h] at ha0
          exact hmax u (Finset.mem_singleton.mp haA ▸ hau)
        · obtain ⟨u, v, P, hP, _⟩ := mem_pathsF_iff.mp hPath
          rw [isPathsPrimeF_iff] at hP
          have hu_end : u ∈ endX P := by
            by_cases hodd : Odd P.length
            · rw [endX_of_odd hodd]; exact Finset.mem_insert_self u _
            · rw [endX_of_even (Nat.not_odd_iff_even.mp hodd)]; exact Finset.mem_singleton_self u
          have hu0 := hP.2.2.2.2.2.1 u hu_end
          have huA : u ∈ A := by_contra fun h ↦ by simp [h] at hu0
          exact hmax v (Finset.mem_singleton.mp huA ▸ hP.2.1)
    have hle := Finset.le_sup (f := Finset.card) (LowerSet.mem_facesFinset.mpr hmem)
    rw [card_pairToSumFinset] at hle
    have hcard : A.card + (Finset.univ : Finset (Fin n)).card = n + 1 := by simp [A, add_comm]
    omega
  · refine Finset.sup_le fun S hS ↦ ?_
    obtain ⟨hIndep, hNotSub⟩ := mem_treeInitialComplex_iff.mp (LowerSet.mem_facesFinset.mp hS)
    set A := S.toLeft; set A' := S.toRight
    have hScard : S.card = A.card + A'.card := by
      rw [← Finset.card_disjSum, Finset.toLeft_disjSum_toRight]
    rw [hScard]
    by_cases hn2 : n = 2
    · subst hn2
      have h01 : T.Adj (0 : Fin 2) 1 := by
        obtain ⟨u, hadj, _⟩ := hroot.existsUnique_adj
        fin_cases u
        · exact absurd rfl (T.ne_of_adj hadj)
        · exact hadj
      have hA_le : A.card ≤ 1 := by
        by_contra hgt
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
        have hadj : T.Adj a b := by
          fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact h01 | exact h01.symm
        exact (isIndepSet_coe_iff T A).mp hIndep a ha b hb hadj
      have hA'_le : A'.card ≤ 2 := A'.card_le_univ.trans_eq (by simp)
      have hp1 : T.IsPendant (1 : Fin 2) := by
        rw [SimpleGraph.isPendant_iff, ← T.card_neighborFinset_eq_degree]
        have hnf : T.neighborFinset (1 : Fin 2) = {0} := by
          ext x; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          fin_cases x <;> simp [h01.symm]
        rw [hnf, Finset.card_singleton]
      have hp_eq : p = 2 := by
        have hfilt : (Finset.univ.filter fun v : Fin 2 ↦ T.IsPendant v) = Finset.univ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          fin_cases v
          · exact hroot
          · exact hp1
        dsimp only [p]; rw [hfilt]; simp
      omega
    · have hcardV : 3 ≤ Fintype.card (Fin n) := by simp; omega
      let P₁ : Finset (Fin n) := (Finset.univ.filter fun v : Fin n ↦ T.IsPendant v).erase 0
      let P₂ : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦
        u ≠ 0 ∧ u ∉ P₁ ∧ (∃ c : Fin n, T.Adj u c ∧ u < c) ∧
          ∀ c : Fin n, T.Adj u c → u < c → c ∈ P₁
      have hP₁_card : P₁.card = p - 1 :=
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hroot⟩)
      have hex_st : ∀ a ∈ A \ (P₁ ∪ P₂),
          ∃ s t : Fin n, T.Adj a s ∧ a < s ∧ T.Adj s t ∧ s < t := by
        intro a ha
        have haP := (Finset.mem_sdiff.mp ha).2
        have haP₁ : a ∉ P₁ := fun h ↦ haP (Finset.mem_union_left P₂ h)
        have haP₂ : a ∉ P₂ := fun h ↦ haP (Finset.mem_union_right P₁ h)
        by_cases ha0 : a = 0
        · subst ha0
          obtain ⟨s, hs_adj, _⟩ := hroot.existsUnique_adj
          have h0s : (0 : Fin n) < s := Fin.pos_iff_ne_zero.mpr (T.ne_of_adj hs_adj).symm
          have hs_np := not_isPendant_neighbor_of_isPendant_three_le hT.connected hcardV
            hroot hs_adj
          obtain ⟨t, hst, hs_lt_t⟩ := exists_gt_neighbor_of_two_le_degree hℓ
            (show 0 < s.val from h0s)
            (two_le_degree_of_not_isPendant hT.connected (by omega) hs_np)
          exact ⟨s, t, hs_adj, h0s, hst, hs_lt_t⟩
        · have ha_np : ¬T.IsPendant a := fun hp ↦
            haP₁ (Finset.mem_erase.mpr ⟨ha0, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hp⟩⟩)
          have hex_c := exists_gt_neighbor_of_two_le_degree hℓ (Fin.pos_iff_ne_zero.mpr ha0)
            (two_le_degree_of_not_isPendant hT.connected (by omega) ha_np)
          have hnot : ¬∀ c : Fin n, T.Adj a c → a < c → c ∈ P₁ := fun hall ↦
            haP₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha0, haP₁, hex_c, hall⟩)
          push Not at hnot
          obtain ⟨s, has, ha_lt_s, hs_not_P₁⟩ := hnot
          have hs0 : s ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) ha_lt_s)
          have hs_np : ¬T.IsPendant s := fun hp ↦
            hs_not_P₁ (Finset.mem_erase.mpr ⟨hs0, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hp⟩⟩)
          obtain ⟨t, hst, hs_lt_t⟩ := exists_gt_neighbor_of_two_le_degree hℓ
            (Fin.pos_iff_ne_zero.mpr hs0)
            (two_le_degree_of_not_isPendant hT.connected (by omega) hs_np)
          exact ⟨s, t, has, ha_lt_s, hst, hs_lt_t⟩
      have hex_miss : ∀ a : Fin n, a ∈ A \ (P₁ ∪ P₂) →
          ∃ w ∈ Finset.univ \ A',
            (T.Adj a w ∧ a < w) ∨ (∃ s : Fin n, T.Adj a s ∧ a < s ∧ T.Adj s w ∧ s < w) := by
        intro a ha
        obtain ⟨s, t, has, ha_lt_s, hst, hs_lt_t⟩ := hex_st a ha
        have hst_edge : ({s, t} : Finset (Fin n)) ∈ pathsStarOfSet T A := by
          rw [mem_pathsStarOfSet_iff, mem_pathsStarF_iff]
          refine Or.inl (mem_edgesF_iff.mpr ⟨s, t, hst, hs_lt_t,
            ⟨a, by simp [(Finset.mem_sdiff.mp ha).1], ha_lt_s, ha_lt_s.trans hs_lt_t,
              Or.inl has.symm⟩, rfl⟩)
        have hnsub := hNotSub {s, t} hst_edge
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hnsub
        by_cases hsA' : s ∈ A'
        · exact ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, fun ht ↦ hnsub ⟨hsA', ht⟩⟩,
            Or.inr ⟨s, has, ha_lt_s, hst, hs_lt_t⟩⟩
        · exact ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsA'⟩, Or.inl ⟨has, ha_lt_s⟩⟩
      have hcard_sdiff : (A \ (P₁ ∪ P₂)).card ≤ (Finset.univ \ A').card := by
        refine Finset.card_le_card_of_injOn
          (fun a ↦ if ha : a ∈ A \ (P₁ ∪ P₂) then (hex_miss a ha).choose else 0)
          (fun a ha ↦ by
            simp only [Finset.mem_coe] at ha ⊢; split_ifs; exact (hex_miss a ha).choose_spec.1)
          (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_)
        simp only [Finset.mem_coe] at ha₁ ha₂; dsimp only at heq; split_ifs at heq
        have hm₁ := (hex_miss a₁ ha₁).choose_spec.2; have hm₂ := (hex_miss a₂ ha₂).choose_spec.2
        rw [heq] at hm₁
        have ha₁A := (Finset.mem_sdiff.mp ha₁).1; have ha₂A := (Finset.mem_sdiff.mp ha₂).1
        rcases hm₁ with ⟨h1, hlt1⟩ | ⟨s₁, has₁, hlts₁, hsw₁, hltw₁⟩
        · rcases hm₂ with ⟨h2, hlt2⟩ | ⟨s₂, has₂, _, hsw₂, hltw₂⟩
          · exact unique_lt_neighbor_eq hℓ h1 hlt1 h2 hlt2
          · exact absurd (unique_lt_neighbor_eq hℓ h1 hlt1 hsw₂ hltw₂ ▸ has₂)
              ((isIndepSet_coe_iff T A).mp hIndep a₂ ha₂A a₁ ha₁A)
        · rcases hm₂ with ⟨h2, hlt2⟩ | ⟨s₂, has₂, hlts₂, hsw₂, hltw₂⟩
          · exact absurd (unique_lt_neighbor_eq hℓ hsw₁ hltw₁ h2 hlt2 ▸ has₁)
              ((isIndepSet_coe_iff T A).mp hIndep a₁ ha₁A a₂ ha₂A)
          · have hs_eq := unique_lt_neighbor_eq hℓ hsw₁ hltw₁ hsw₂ hltw₂
            exact unique_lt_neighbor_eq hℓ (hs_eq ▸ has₁) (hs_eq ▸ hlts₁) has₂ hlts₂
      have hex_p1 : ∀ u : Fin n, u ∈ A ∩ (P₁ ∪ P₂) →
          ∃ v ∈ P₁, v = u ∨ (T.Adj u v ∧ u < v) := fun u hu ↦ by
        rcases Finset.mem_union.mp (Finset.mem_inter.mp hu).2 with hu₁ | hu₂
        · exact ⟨u, hu₁, Or.inl rfl⟩
        · obtain ⟨_, _, _, ⟨c, huc, hlt⟩, hall⟩ := Finset.mem_filter.mp hu₂
          exact ⟨c, hall c huc hlt, Or.inr ⟨huc, hlt⟩⟩
      have hcard_inter : (A ∩ (P₁ ∪ P₂)).card ≤ P₁.card := by
        refine Finset.card_le_card_of_injOn
          (fun u ↦ if hu : u ∈ A ∩ (P₁ ∪ P₂) then (hex_p1 u hu).choose else 0)
          (fun u hu ↦ by
            simp only [Finset.mem_coe] at hu ⊢; split_ifs; exact (hex_p1 u hu).choose_spec.1)
          (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
        simp only [Finset.mem_coe] at hu₁ hu₂; dsimp only at heq; split_ifs at heq
        have hm₁ := (hex_p1 u₁ hu₁).choose_spec.2; have hm₂ := (hex_p1 u₂ hu₂).choose_spec.2
        rw [heq] at hm₁
        have hu₁A := (Finset.mem_inter.mp hu₁).1; have hu₂A := (Finset.mem_inter.mp hu₂).1
        rcases hm₁ with h1 | ⟨h1, hlt1⟩
        · rcases hm₂ with h2 | ⟨h2, _⟩
          · exact h1.symm.trans h2
          · exact absurd (h1 ▸ h2) ((isIndepSet_coe_iff T A).mp hIndep u₂ hu₂A u₁ hu₁A)
        · rcases hm₂ with h2 | ⟨h2, hlt2⟩
          · exact absurd (h2 ▸ h1) ((isIndepSet_coe_iff T A).mp hIndep u₁ hu₁A u₂ hu₂A)
          · exact unique_lt_neighbor_eq hℓ h1 hlt1 h2 hlt2
      have hA_split : A.card = (A \ (P₁ ∪ P₂)).card + (A ∩ (P₁ ∪ P₂)).card := by
        rw [add_comm]; exact (Finset.card_inter_add_card_sdiff A (P₁ ∪ P₂)).symm
      have hcompl_card : (Finset.univ \ A').card + A'.card = n := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A'),
          Finset.card_univ, Fintype.card_fin]
      have hp_pos : 1 ≤ p :=
        Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hroot⟩⟩
      omega

private lemma iso_dist_eq {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (u v : V₁) : G₂.dist (e u) (e v) = G₁.dist u v := by
  refine le_antisymm ?_ ?_
  · by_cases hr : G₁.Reachable u v
    · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      have hle := SimpleGraph.dist_le (p.map e.toHom)
      simp only [SimpleGraph.Walk.length_map, hp] at hle
      exact hle
    · have hr₂ : ¬G₂.Reachable (e u) (e v) := fun h ↦ hr (by simpa using h.map e.symm.toHom)
      rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr hr₂)]; exact Nat.zero_le _
  · by_cases hr : G₂.Reachable (e u) (e v)
    · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      have hle : G₁.dist (e.symm (e u)) (e.symm (e v)) ≤ (p.map e.symm.toHom).length :=
        SimpleGraph.dist_le (p.map e.symm.toHom)
      rw [SimpleGraph.Walk.length_map, hp, e.symm_apply_apply, e.symm_apply_apply] at hle
      exact hle
    · have hr₁ : ¬G₁.Reachable u v := fun h ↦ hr (h.map e.toHom)
      rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr hr₁)]; exact Nat.zero_le _

/-- **Corollary 3.3 (`main.tex:586–600`)**: for any finite tree `T` on `n ≥ 2` vertices and any
field `K`, `n + 1 ≤ ringKrullDim (K[V ⊕ V] / L_T^K(2)) ≤ p(T) + n - 1`, where `p(T)` is the
number of pendant vertices of `T`. -/
theorem ringKrullDim_lssTwoIdeal_bounds
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (K : Type*) [Field K] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    ((Fintype.card V + 1 : ℕ) : WithBot ℕ∞) ≤
        ringKrullDim (MvPolynomial (V ⊕ V) K ⧸ lssTwoIdeal T K) ∧
      ringKrullDim (MvPolynomial (V ⊕ V) K ⧸ lssTwoIdeal T K) ≤
        (((Finset.univ.filter fun v : V ↦ T.IsPendant v).card + Fintype.card V - 1 : ℕ) :
          WithBot ℕ∞) := by
  classical
  set n := Fintype.card V
  have hne : NeZero n := ⟨by omega⟩
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_isAscendingLabeling hT
  have hpend : ∃ r : V, T.IsPendant r := by
    let eqN : Fin n ≃ Fin ((n - 1) + 1) := finCongr (by omega)
    let ℓ₁ : V ≃ Fin ((n - 1) + 1) := ℓ₀.trans eqN
    have hℓ₁ : IsAscendingLabeling T ℓ₁ :=
      (isAscendingLabeling_iff_unique_lt_neighbor hT ℓ₁).mpr fun v hv ↦ by
        have hv0 : 0 < (ℓ₀ v).val := by simpa [ℓ₁, eqN] using hv
        obtain ⟨u, ⟨hadj, hlt⟩, huniq⟩ :=
          (isAscendingLabeling_iff_unique_lt_neighbor hT ℓ₀).mp hℓ₀ v hv0
        have hlt₁ : ℓ₁ u < ℓ₁ v := by
          change (eqN (ℓ₀ u)).val < (eqN (ℓ₀ v)).val
          simpa [eqN] using (show (ℓ₀ u).val < (ℓ₀ v).val from hlt)
        refine ⟨u, ⟨hadj, hlt₁⟩, fun w ⟨hw, hwlt⟩ ↦ huniq w ⟨hw, ?_⟩⟩
        change (ℓ₀ w).val < (ℓ₀ v).val
        have hwlt' : (eqN (ℓ₀ w)).val < (eqN (ℓ₀ v)).val := hwlt
        simpa [eqN] using hwlt'
    exact ⟨ℓ₁.symm (Fin.last (n - 1)),
      SimpleGraph.isPendant_iff.mpr ((isAscendingLabeling_iff_pendant_last ℓ₁ (by omega)).mp hℓ₁).1⟩
  obtain ⟨r, hr⟩ := hpend
  let e₀ := Fintype.equivFin V
  let _ : LinearOrder V := LinearOrder.lift' (fun v ↦ toLex (T.dist r v, (e₀ v).val))
    fun _ _ h ↦ e₀.injective (Fin.ext (congrArg (fun x ↦ (ofLex x).2) h))
  let ℓ := (Fintype.orderIsoFinOfCardEq V rfl).symm
  have hdist_lt : ∀ u v : V, T.Adj u v → T.dist r u < T.dist r v → ℓ.toEquiv u < ℓ.toEquiv v :=
    fun _ _ _ hd ↦ ℓ.strictMono (Prod.Lex.lt_iff.mpr (Or.inl hd))
  have hℓr0 : ℓ.toEquiv r = 0 := Fin.ext (isAscendingLabeling_of_dist_lt hT r ℓ.toEquiv hdist_lt).2
  let T' : SimpleGraph (Fin n) := T.map ℓ.toEquiv.toEmbedding
  let e : T ≃g T' := SimpleGraph.Iso.map ℓ.toEquiv T
  have hT' : T'.IsTree :=
    (isAscendingLabeling_map (isAscendingLabeling_of_dist_lt hT r ℓ.toEquiv hdist_lt).1).isTree
  have hroot' : T'.IsPendant (0 : Fin n) := by
    have her : e r = 0 := hℓr0; rw [← her]; exact (e.isPendant_iff r).mpr hr
  have hbfs' : ∀ u v : Fin n, T'.Adj u v → T'.dist 0 u < T'.dist 0 v → u < v := by
    intro u v huv hlt
    have hadj : T.Adj (e.symm u) (e.symm v) := e.symm.map_rel_iff.mpr huv
    have hd : T.dist r (e.symm u) < T.dist r (e.symm v) := by
      have h1 := iso_dist_eq e r (e.symm u); have h2 := iso_dist_eq e r (e.symm v)
      have her : e r = 0 := hℓr0
      rw [her, e.apply_symm_apply] at h1 h2; omega
    have hlt' := hdist_lt (e.symm u) (e.symm v) hadj hd
    have heu : ℓ.toEquiv (e.symm u) = u := e.apply_symm_apply u
    have hev : ℓ.toEquiv (e.symm v) = v := e.apply_symm_apply v
    rwa [heu, hev] at hlt'
  let hℓ' := (isAscendingLabeling_of_dist_lt hT' 0 (Equiv.refl (Fin n))
    fun u v hadj hlt ↦ by simpa using hbfs' u v hadj hlt).1
  obtain ⟨hlo, hhi⟩ := sup_card_treeInitialComplex_bounds hn hT' hroot' hbfs'
  have hp_eq : (Finset.univ.filter fun v : Fin n ↦ T'.IsPendant v).card =
      (Finset.univ.filter fun v : V ↦ T.IsPendant v).card :=
    Finset.card_bij (fun v _ ↦ e.symm v)
      (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (e.isPendant_iff (e.symm v)).mp (by simpa using (Finset.mem_filter.mp hv).2)⟩)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun v hv ↦ ⟨e v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (e.isPendant_iff v).mpr (Finset.mem_filter.mp hv).2⟩, e.symm_apply_apply v⟩)
  rw [hp_eq] at hhi
  rw [ringKrullDim_lssTwoIdeal_congr K e, ringKrullDim_lssTwoIdeal_eq_sup_card K hℓ']
  exact ⟨Nat.cast_le.mpr hlo, Nat.cast_le.mpr hhi⟩

end PendantBounds

/-! ### 2. Equation (3): Connected-Component Maximum Face Characterization -/

section ComponentMaxFormula

/-- The finset of vertices in `U` that attain the maximum label in their connected component of
`T.induce (U : Set (Fin n))`. -/
noncomputable def componentMaxSet {n : ℕ} (T : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    Finset (Fin n) :=
  (Set.toFinite {a : Fin n | ∃ ha : a ∈ U, ∀ (b : Fin n) (hb : b ∈ U),
    (T.induce (U : Set (Fin n))).Reachable ⟨a, ha⟩ ⟨b, hb⟩ → b ≤ a}).toFinset

/-- Definitional equation for `componentMaxSet`. -/
theorem componentMaxSet_def {n : ℕ} (T : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    componentMaxSet T U =
      (Set.toFinite {a : Fin n | ∃ ha : a ∈ U, ∀ (b : Fin n) (hb : b ∈ U),
        (T.induce (U : Set (Fin n))).Reachable ⟨a, ha⟩ ⟨b, hb⟩ → b ≤ a}).toFinset := by
  rfl

/-- Membership characterization for `componentMaxSet`. -/
@[simp, grind =]
theorem mem_componentMaxSet_iff {n : ℕ} {T : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    {a : Fin n} :
    a ∈ componentMaxSet T U ↔ ∃ ha : a ∈ U, ∀ (b : Fin n) (hb : b ∈ U),
      (T.induce (U : Set (Fin n))).Reachable ⟨a, ha⟩ ⟨b, hb⟩ → b ≤ a := by
  rw [componentMaxSet_def, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- For any ascendingly labeled tree `T` on `Fin n` and vertex subset `U ⊆ Fin n`, taking
`A := componentMaxSet T U` (the maximum-labeled vertex of each connected component of `T[U]`)
yields a face `pairToSumFinset A U ∈ treeInitialComplex T hℓ` of cardinality `dFunc T U`. -/
theorem componentMax_mem_treeInitialComplex {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n))) (U : Finset (Fin n)) :
    let A := componentMaxSet T U
    pairToSumFinset A U ∈ treeInitialComplex T hℓ ∧ A.card + U.card = dFunc T U := by
  classical
  intro A
  let G := T.induce (U : Set (Fin n))
  have hAU : A ⊆ U := fun a ha ↦ (mem_componentMaxSet_iff.mp ha).1
  have hmem : pairToSumFinset A U ∈ treeInitialComplex T hℓ := by
    rw [mem_treeInitialComplex_iff]
    simp only [pairToSumFinset_def, Finset.toLeft_disjSum, Finset.toRight_disjSum]
    refine ⟨(isIndepSet_coe_iff T A).mpr fun a ha b hb hadj ↦ ?_, fun E hE hsub ↦ ?_⟩
    · obtain ⟨haU, ha_max⟩ := mem_componentMaxSet_iff.mp ha
      obtain ⟨hbU, hb_max⟩ := mem_componentMaxSet_iff.mp hb
      have hr : G.Reachable ⟨a, haU⟩ ⟨b, hbU⟩ :=
        SimpleGraph.Adj.reachable (show G.Adj ⟨a, haU⟩ ⟨b, hbU⟩ from hadj)
      exact T.ne_of_adj hadj (le_antisymm (hb_max a haU hr.symm) (ha_max b hbU hr))
    · rw [mem_pathsStarOfSet_iff, mem_pathsStarF_iff] at hE
      rcases hE with hEdge | hPath
      · obtain ⟨u, v, _, _, ⟨a, ha0, hau, hav, hadj⟩, rfl⟩ := mem_edgesF_iff.mp hEdge
        have haA : a ∈ A := by_contra fun h ↦ by simp [h] at ha0
        obtain ⟨haU, ha_max⟩ := mem_componentMaxSet_iff.mp haA
        have huU : u ∈ U := hsub (Finset.mem_insert_self u _)
        have hvU : v ∈ U := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        rcases hadj with hua | hva
        · exact not_le_of_gt hau
            (ha_max u huU (SimpleGraph.Adj.reachable (show G.Adj ⟨a, haU⟩ ⟨u, huU⟩ from hua.symm)))
        · exact not_le_of_gt hav
            (ha_max v hvU (SimpleGraph.Adj.reachable (show G.Adj ⟨a, haU⟩ ⟨v, hvU⟩ from hva.symm)))
      · obtain ⟨u, v, P, hP, rfl⟩ := mem_pathsF_iff.mp hPath
        rw [isPathsPrimeF_iff] at hP
        have hu_end : u ∈ endX P := by
          by_cases hodd : Odd P.length
          · rw [endX_of_odd hodd]; exact Finset.mem_insert_self u _
          · rw [endX_of_even (Nat.not_odd_iff_even.mp hodd)]; exact Finset.mem_singleton_self u
        have hendA : endX P ⊆ A := fun w hw ↦
          by_contra fun h ↦ by have := hP.2.2.2.2.2.1 w hw; simp [h] at this
        obtain ⟨huU, hu_max⟩ := mem_componentMaxSet_iff.mp (hendA hu_end)
        have hsuppU : ∀ w ∈ P.support, w ∈ (U : Set (Fin n)) := fun w hw ↦ by
          by_cases hwe : w ∈ endX P
          · exact hAU (hendA hwe)
          · exact hsub (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hw, hwe⟩)
        have hvU : v ∈ U := hsuppU v P.end_mem_support
        exact not_le_of_gt hP.2.1 (hu_max v hvU ⟨P.induce (U : Set (Fin n)) hsuppU⟩)
  have hcardA : A.card = Nat.card G.ConnectedComponent := by
    let f : {a : Fin n // a ∈ A} → G.ConnectedComponent :=
      fun a ↦ G.connectedComponentMk ⟨a.1, hAU a.2⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun a₁ a₂ heq ↦ Subtype.ext ?_, fun K ↦ ?_⟩
      · have hr : G.Reachable ⟨a₁.1, hAU a₁.2⟩ ⟨a₂.1, hAU a₂.2⟩ :=
          SimpleGraph.ConnectedComponent.eq.mp heq
        exact le_antisymm
          ((mem_componentMaxSet_iff.mp a₂.2).2 a₁.1 (hAU a₁.2) hr.symm)
          ((mem_componentMaxSet_iff.mp a₁.2).2 a₂.1 (hAU a₂.2) hr)
      · obtain ⟨x₀, hx₀⟩ := K.nonempty_supp
        let S : Finset (Fin n) :=
          U.filter fun b ↦ ∃ hb : b ∈ U, G.connectedComponentMk ⟨b, hb⟩ = K
        have hSne : S.Nonempty := ⟨x₀.1, Finset.mem_filter.mpr ⟨x₀.2, x₀.2, hx₀⟩⟩
        let m := S.max' hSne
        obtain ⟨hmU, _, hmK⟩ := Finset.mem_filter.mp (Finset.max'_mem S hSne)
        have hmA : m ∈ A := mem_componentMaxSet_iff.mpr ⟨hmU, fun b hb hr ↦
          Finset.le_max' S b (Finset.mem_filter.mpr
            ⟨hb, hb, (SimpleGraph.ConnectedComponent.eq.mpr hr.symm).trans hmK⟩)⟩
        exact ⟨⟨m, hmA⟩, hmK⟩
    calc A.card = Fintype.card {a : Fin n // a ∈ A} := (Fintype.card_coe A).symm
      _ = Nat.card {a : Fin n // a ∈ A} := (Nat.card_eq_fintype_card).symm
      _ = Nat.card G.ConnectedComponent := Nat.card_congr (Equiv.ofBijective f hbij)
  exact ⟨hmem, by rw [dFunc_def, hcardA, add_comm]⟩

private lemma exists_suffix_path_no_interior_mem {V : Type*} {G : SimpleGraph V} {A : Finset V} :
    ∀ (k : ℕ) {u v : V} (P₀ : G.Walk u v), P₀.length = k → P₀.IsPath → u ∈ A → u ≠ v →
      ∃ (z : V) (P : G.Walk z v),
        z ∈ A ∧ z ≠ v ∧ P.IsPath ∧
        (∀ w ∈ P.support, w ∈ P₀.support) ∧
        (∀ w ∈ P.support, w ≠ z → w ≠ v → w ∉ A) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u v P₀ hk hP₀ hu huv
    by_cases hclean : ∀ w ∈ P₀.support, w ≠ u → w ≠ v → w ∉ A
    · exact ⟨u, P₀, hu, huv, hP₀, fun _ hw ↦ hw, hclean⟩
    · push Not at hclean; obtain ⟨w, hw, hwu, hwv, hwA⟩ := hclean
      let Q := P₀.dropUntil w hw
      have htake_pos : 0 < (P₀.takeUntil w hw).length := by
        cases hq : P₀.takeUntil w hw with
        | nil => exact absurd rfl hwu
        | cons _ _ => simp
      have hlen_eq : (P₀.takeUntil w hw).length + Q.length = P₀.length := by
        rw [← SimpleGraph.Walk.length_append, P₀.take_spec hw]
      obtain ⟨z, P, hzA, hzv, hP, hPsub, hPint⟩ :=
        ih Q.length (by omega) Q rfl (hP₀.dropUntil hw) hwA hwv
      exact ⟨z, P, hzA, hzv, hP,
        fun x hx ↦ SimpleGraph.Walk.support_dropUntil_subset_support P₀ hw (hPsub x hx), hPint⟩

/-- **Equation (3) (`main.tex:686–688`)**: for any ascendingly labeled tree `T` on `Fin n`,
the maximum face cardinality of `treeInitialComplex T hℓ` equals `Finset.univ.sup (dFunc T)`. -/
theorem sup_card_treeInitialComplex_eq_sup_dFunc
    {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n))) :
    (treeInitialComplex T hℓ).facesFinset.sup Finset.card = Finset.univ.sup (dFunc T) := by
  classical
  refine le_antisymm ?_ (Finset.sup_le fun U _ ↦ by
    obtain ⟨hmem, hcard⟩ := componentMax_mem_treeInitialComplex hℓ U
    rw [← hcard, ← card_pairToSumFinset]
    exact Finset.le_sup (LowerSet.mem_facesFinset.mpr hmem))
  refine Finset.sup_le fun S hS ↦ ?_
  obtain ⟨hIndep, hNotSub⟩ := mem_treeInitialComplex_iff.mp (LowerSet.mem_facesFinset.mp hS)
  set A := S.toLeft; set A' := S.toRight
  let U : Finset (Fin n) := A ∪ A'
  let G := T.induce (U : Set (Fin n))
  have hScard : S.card = U.card + (A ∩ A').card := by
    have h1 : S.card = A.card + A'.card := by
      rw [← Finset.card_disjSum, Finset.toLeft_disjSum_toRight]
    rw [h1, ← Finset.card_union_add_card_inter A A']
  let φ : {a : Fin n // a ∈ A ∩ A'} → G.ConnectedComponent :=
    fun a ↦ G.connectedComponentMk ⟨a.1, Finset.mem_union_left A' (Finset.mem_inter.mp a.2).1⟩
  have hinj : Function.Injective φ := by
    intro x y hxy; by_contra hne
    have hne' : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    have hreach : G.Reachable
        ⟨x.1, Finset.mem_union_left A' (Finset.mem_inter.mp x.2).1⟩
        ⟨y.1, Finset.mem_union_left A' (Finset.mem_inter.mp y.2).1⟩ :=
      SimpleGraph.ConnectedComponent.eq.mp hxy
    have hcontra : ∀ (a₁ a₂ : Fin n) (ha₁ : a₁ ∈ A ∩ A') (ha₂ : a₂ ∈ A ∩ A'), a₁ < a₂ →
        G.Reachable ⟨a₁, Finset.mem_union_left A' (Finset.mem_inter.mp ha₁).1⟩
          ⟨a₂, Finset.mem_union_left A' (Finset.mem_inter.mp ha₂).1⟩ → False := by
      intro a₁ a₂ ha₁ ha₂ hlt hr
      obtain ⟨q⟩ := hr; let q' := q.toPath
      let emb : G ↪g T := SimpleGraph.Embedding.induce (U : Set (Fin n))
      let P₀ : T.Walk a₁ a₂ := q'.1.map emb.toHom
      have hP₀ : P₀.IsPath := q'.2.map emb.injective
      have hP₀U : ∀ w ∈ P₀.support, w ∈ U := fun w hw ↦ by
        have hsupp : P₀.support = q'.1.support.map emb.toHom := SimpleGraph.Walk.support_map _ _
        rw [hsupp] at hw; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw; exact u.2
      obtain ⟨z, P, hzA, hza₂, hP, hPsub, hPint⟩ :=
        exists_suffix_path_no_interior_mem P₀.length P₀ rfl hP₀
          (Finset.mem_inter.mp ha₁).1 (ne_of_lt hlt)
      have hza₂_lt : z < a₂ := by
        have hle := hℓ.le_max_endpoints hP₀ (hPsub z P.start_mem_support)
        simp only [Equiv.refl_apply, max_eq_right (le_of_lt hlt)] at hle
        exact lt_of_le_of_ne hle hza₂
      have hendA : endX P ⊆ A := fun w hw ↦ by
        by_cases hodd : Odd P.length
        · rw [endX_of_odd hodd, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact hzA
          · exact (Finset.mem_inter.mp ha₂).1
        · rw [endX_of_even (Nat.not_odd_iff_even.mp hodd), Finset.mem_singleton] at hw
          exact hw ▸ hzA
      have hsubA' : P.support.toFinset \ endX P ⊆ A' := fun w hw ↦ by
        obtain ⟨hwP, hwEnd⟩ := Finset.mem_sdiff.mp hw
        have hwP' : w ∈ P.support := List.mem_toFinset.mp hwP
        have hwz : w ≠ z := by
          rintro rfl; apply hwEnd
          by_cases hodd : Odd P.length
          · rw [endX_of_odd hodd]; exact Finset.mem_insert_self w _
          · rw [endX_of_even (Nat.not_odd_iff_even.mp hodd)]; exact Finset.mem_singleton_self w
        by_cases hwa₂ : w = a₂
        · exact hwa₂ ▸ (Finset.mem_inter.mp ha₂).2
        · exact (Finset.mem_union.mp (hP₀U w (hPsub w hwP'))).resolve_left (hPint w hwP' hwz hwa₂)
      obtain ⟨E, hE, hEP⟩ :=
        exists_pathsStarOfSet_subset_of_isIndepSet hℓ hIndep hP hza₂_lt hendA
      exact hNotSub E hE (hEP.trans hsubA')
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hcontra x.1 y.1 x.2 y.2 hlt hreach
    · exact hcontra y.1 x.1 y.2 x.2 hgt hreach.symm
  have hcard_le : (A ∩ A').card ≤ Nat.card G.ConnectedComponent := by
    calc (A ∩ A').card = Fintype.card {a : Fin n // a ∈ A ∩ A'} := (Fintype.card_coe _).symm
      _ = Nat.card {a : Fin n // a ∈ A ∩ A'} := (Nat.card_eq_fintype_card).symm
      _ ≤ Nat.card G.ConnectedComponent := Nat.card_le_card_of_injective φ hinj
  exact (by rw [hScard, dFunc_def]; exact Nat.add_le_add_left hcard_le U.card : S.card ≤ dFunc T U)
    |>.trans (Finset.le_sup (Finset.mem_univ U))

end ComponentMaxFormula

/-! ### 3. Proposition 3.4 and Remark 3 -/

section Proposition34AndRemark3

private lemma dFunc_congr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (U : Finset V₁) : dFunc G₂ (U.map e.toEquiv.toEmbedding) = dFunc G₁ U := by
  rw [dFunc_def, dFunc_def, Finset.card_map]; congr 1
  let H₁ := G₁.induce (U : Set V₁)
  let H₂ := G₂.induce ((U.map e.toEquiv.toEmbedding : Finset V₂) : Set V₂)
  let eU : H₁ ≃g H₂ :=
    { toFun := fun x ↦ ⟨e x.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        obtain ⟨u, hu, heq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
        have : e.symm y.1 = u := heq ▸ e.symm_apply_apply u
        exact this ▸ hu⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := fun {a b} ↦ e.map_rel_iff }
  let cEquiv : H₁.ConnectedComponent ≃ H₂.ConnectedComponent :=
    { toFun := SimpleGraph.ConnectedComponent.map eU.toHom
      invFun := SimpleGraph.ConnectedComponent.map eU.symm.toHom
      left_inv := fun C ↦ C.ind fun x ↦ by
        change H₁.connectedComponentMk (eU.symm (eU x)) = H₁.connectedComponentMk x
        rw [eU.symm_apply_apply]
      right_inv := fun C ↦ C.ind fun y ↦ by
        change H₂.connectedComponentMk (eU (eU.symm y)) = H₂.connectedComponentMk y
        rw [eU.apply_symm_apply] }
  exact (Nat.card_congr cEquiv).symm

private lemma sup_dFunc_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    Finset.univ.sup (dFunc G₁) = Finset.univ.sup (dFunc G₂) :=
  le_antisymm
    (Finset.sup_le fun U _ ↦ by
      rw [← dFunc_congr e U]
      exact Finset.le_sup (Finset.mem_univ (U.map e.toEquiv.toEmbedding)))
    (Finset.sup_le fun U _ ↦ by
      rw [← dFunc_congr e.symm U]
      exact Finset.le_sup (Finset.mem_univ (U.map e.symm.toEquiv.toEmbedding)))

/-- Krull dimension of `K[V ⊕ V] / lssTwoIdeal T K` equals `Finset.univ.sup (dFunc T)` for any
finite tree `T` and any field `K` (`main.tex:686–689`). -/
theorem ringKrullDim_lssTwoIdeal_eq_sup_dFunc
    {V : Type*} [Fintype V] {T : SimpleGraph V}
    (K : Type*) [Field K] (hT : T.IsTree) :
    ringKrullDim (MvPolynomial (V ⊕ V) K ⧸ lssTwoIdeal T K) =
      ((Finset.univ.sup (dFunc T) : ℕ) : WithBot ℕ∞) := by
  classical
  obtain ⟨ℓ, hℓ⟩ := exists_isAscendingLabeling hT
  let T' := T.map ℓ.toEmbedding
  let e : T ≃g T' := SimpleGraph.Iso.map ℓ T
  have hℓ' : IsAscendingLabeling T' (Equiv.refl (Fin (Fintype.card V))) :=
    isAscendingLabeling_map hℓ
  rw [ringKrullDim_lssTwoIdeal_congr K e, ringKrullDim_lssTwoIdeal_eq_sup_card K hℓ',
    sup_card_treeInitialComplex_eq_sup_dFunc hℓ', sup_dFunc_congr e]

/-- **Proposition 3.4 (`main.tex:778–781`)**: for any finite tree `T` and any field `K`,
`ringKrullDim (K[V ⊕ V] / L_T^K(2)) = |pendantDecompVerts T| + |pendantDecompPaths T|`. -/
theorem ringKrullDim_lssTwoIdeal_eq_card_pendantDecomp
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (K : Type*) [Field K] (hT : T.IsTree) :
    ringKrullDim (MvPolynomial (V ⊕ V) K ⧸ lssTwoIdeal T K) =
      (((pendantDecompVerts T).card + (pendantDecompPaths T).card : ℕ) : WithBot ℕ∞) := by
  rw [ringKrullDim_lssTwoIdeal_eq_sup_dFunc K hT, sup_dFunc_eq_card_pendantDecomp hT.isAcyclic]

/-- **Proposition 3.4** stated for the canonical `d = 2` LSS ideal `lssIdeal T K 2` in
`MvPolynomial (V × Fin 2) K`. -/
theorem ringKrullDim_lssIdeal_two_eq_card_pendantDecomp
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (K : Type*) [Field K] (hT : T.IsTree) :
    ringKrullDim (MvPolynomial (V × Fin 2) K ⧸ lssIdeal T K 2) =
      (((pendantDecompVerts T).card + (pendantDecompPaths T).card : ℕ) : WithBot ℕ∞) := by
  have hmap : lssTwoIdeal T K =
      Ideal.map ((lssTwoRingEquiv V K).toRingEquiv :
        MvPolynomial (V × Fin 2) K →+* MvPolynomial (V ⊕ V) K) (lssIdeal T K 2) :=
    (map_lssIdeal_two_eq_lssTwoIdeal T K).symm
  rw [ringKrullDim_eq_of_ringEquiv
      (Ideal.quotientEquiv (lssIdeal T K 2) (lssTwoIdeal T K) (lssTwoRingEquiv V K).toRingEquiv
        hmap),
    ringKrullDim_lssTwoIdeal_eq_card_pendantDecomp K hT]

private lemma walk_induce_pendantDecompVerts_mem_path {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {C : Finset V} (hC : C ∈ pendantDecompPaths T)
    {a b : (pendantDecompVerts T : Set V)}
    (w : (T.induce (pendantDecompVerts T : Set V)).Walk a b) (ha : a.1 ∈ C) : b.1 ∈ C := by
  induction w with
  | nil => exact ha
  | @cons _ v _ huv _ ih =>
    apply ih
    have hvP : v.1 ∈ (pendantDecompPaths T).biUnion id := by
      simpa [pendantDecompVerts_eq_biUnion_pendantDecompPaths] using v.2
    obtain ⟨C', hC', hvC'⟩ := Finset.mem_biUnion.mp hvP
    exact if heq : C = C' then heq ▸ hvC' else
      absurd huv (not_adj_of_mem_pendantDecompPaths_ne hC hC' heq ha hvC')

/-- **Remark 3 (`main.tex:875–878`)**: for an ascendingly labeled tree `T` on `Fin n`, taking
`A' := pendantDecompVerts T` and `A` to be the set of maximum-labeled vertices of the paths in
`pendantDecompPaths T` gives a face `pairToSumFinset A A' ∈ treeInitialComplex T hℓ` whose
elements in `A` have induced degree `≤ 1` (pendant or isolated) in their respective paths and
whose cardinality equals `|pendantDecompVerts T| + |pendantDecompPaths T|`. -/
theorem remark_3_witness {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n))) :
    let A' := pendantDecompVerts T
    let A : Finset (Fin n) := (pendantDecompPaths T).attach.image fun C ↦
      C.1.max' (mem_pendantDecompPaths_nonempty C.2)
    pairToSumFinset A A' ∈ treeInitialComplex T hℓ ∧
      (∀ (C : Finset (Fin n)) (hC : C ∈ pendantDecompPaths T),
        (T.induce (C : Set (Fin n))).degree
          ⟨C.max' (mem_pendantDecompPaths_nonempty hC), Finset.max'_mem C _⟩ ≤ 1) ∧
      A.card + A'.card = (pendantDecompVerts T).card + (pendantDecompPaths T).card := by
  classical
  intro A' A
  have hA_eq : A = componentMaxSet T A' := by
    ext a; rw [mem_componentMaxSet_iff]
    simp only [A, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨C, hC, rfl⟩
      have haC := Finset.max'_mem C (mem_pendantDecompPaths_nonempty hC)
      refine ⟨by dsimp only [A']; rw [pendantDecompVerts_eq_biUnion_pendantDecompPaths]
                 exact Finset.mem_biUnion.mpr ⟨C, hC, haC⟩,
        fun b _ ⟨w⟩ ↦ Finset.le_max' C b (walk_induce_pendantDecompVerts_mem_path hC w haC)⟩
    · rintro ⟨haA', hmax⟩
      have haU : a ∈ (pendantDecompPaths T).biUnion id := by
        simpa [A', pendantDecompVerts_eq_biUnion_pendantDecompPaths] using haA'
      obtain ⟨C, hC, haC⟩ := Finset.mem_biUnion.mp haU
      refine ⟨C, hC, le_antisymm ?_ (Finset.le_max' C a haC)⟩
      let m := C.max' (mem_pendantDecompPaths_nonempty hC)
      have hmC : m ∈ C := Finset.max'_mem C _
      have hsub : (C : Set (Fin n)) ⊆ (A' : Set (Fin n)) := fun x hx ↦ by
        dsimp only [A']; rw [Finset.mem_coe, pendantDecompVerts_eq_biUnion_pendantDecompPaths]
        exact Finset.mem_biUnion.mpr ⟨C, hC, hx⟩
      obtain ⟨w⟩ := mem_pendantDecompPaths_connected hC ⟨a, haC⟩ ⟨m, hmC⟩
      let f : T.induce (C : Set (Fin n)) →g T.induce (A' : Set (Fin n)) :=
        { toFun := fun x ↦ ⟨x.1, hsub x.2⟩, map_rel' := id }
      exact hmax m (hsub hmC) ⟨w.map f⟩
  obtain ⟨hmem, hcard⟩ := componentMax_mem_treeInitialComplex hℓ A'
  rw [← hA_eq] at hmem hcard
  refine ⟨hmem, fun C hC ↦ ?_, by rw [hcard, dFunc_pendantDecompVerts T]⟩
  set m := C.max' (mem_pendantDecompPaths_nonempty hC); have hmC : m ∈ C := Finset.max'_mem C _
  change (T.induce (C : Set (Fin n))).degree ⟨m, hmC⟩ ≤ 1
  by_contra hgt; rw [← SimpleGraph.card_neighborFinset_eq_degree] at hgt
  have h1lt : 1 < ((T.induce (C : Set (Fin n))).neighborFinset ⟨m, hmC⟩).card := by omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp h1lt
  have h1 : T.Adj m u₁.1 :=
    SimpleGraph.induce_adj.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hu₁)
  have h2 : T.Adj m u₂.1 :=
    SimpleGraph.induce_adj.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hu₂)
  exact hℓ.not_lt_and_lt_of_adj h1.symm h2 (fun h ↦ hne (Subtype.ext h))
    ⟨lt_of_le_of_ne (Finset.le_max' C u₁.1 u₁.2) (T.ne_of_adj h1).symm,
     lt_of_le_of_ne (Finset.le_max' C u₂.1 u₂.2) (T.ne_of_adj h2).symm⟩

end Proposition34AndRemark3

/-! ### 4. Section 3 Final Examples (1)–(3) -/

section FinalExamples

/-- Section 3 Final Example (1) (`main.tex:882`): for every `n ≥ 1` and every field `K`,
`ringKrullDim (K[Fin n ⊕ Fin n] / L_{P_n}^K(2)) = n + 1`. -/
theorem ringKrullDim_lssTwoIdeal_pathGraph (n : ℕ) (hn : 1 ≤ n) (K : Type*) [Field K] :
    ringKrullDim (MvPolynomial (Fin n ⊕ Fin n) K ⧸ lssTwoIdeal (SimpleGraph.pathGraph n) K) =
      ((n + 1 : ℕ) : WithBot ℕ∞) := by
  rw [ringKrullDim_lssTwoIdeal_eq_sup_dFunc K (SimpleGraph.isTree_pathGraph.mpr (by omega)),
    sup_dFunc_pathGraph n hn]

/-- Section 3 Final Example (2) (`main.tex:883`): for every `n ≥ 3` and every field `K`,
`ringKrullDim (K[Fin n ⊕ Fin n] / L_{S_n}^K(2)) = 2 * n - 2`. -/
theorem ringKrullDim_lssTwoIdeal_starGraph (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (K : Type*) [Field K] :
    ringKrullDim
        (MvPolynomial (Fin n ⊕ Fin n) K ⧸ lssTwoIdeal (SimpleGraph.starGraph (0 : Fin n)) K) =
      ((2 * n - 2 : ℕ) : WithBot ℕ∞) := by
  rw [ringKrullDim_lssTwoIdeal_eq_sup_dFunc K (SimpleGraph.isTree_starGraph 0),
    sup_dFunc_starGraph n hn]

/-- Section 3 Final Example (3) (`main.tex:884`): for all chain lengths `m₁, m₂ : ℕ` and every
field `K`, `ringKrullDim (K[V ⊕ V] / L_{T}^K(2)) = 40 + m₁ + m₂` for the Figure 1 tree `T`
on `30 + m₁ + m₂` vertices. -/
theorem ringKrullDim_lssTwoIdeal_fig1Tree (m₁ m₂ : ℕ) (K : Type*) [Field K] :
    ringKrullDim
        (MvPolynomial (Fig1Vert m₁ m₂ ⊕ Fig1Vert m₁ m₂) K ⧸ lssTwoIdeal (fig1Tree m₁ m₂) K) =
      ((40 + m₁ + m₂ : ℕ) : WithBot ℕ∞) := by
  rw [ringKrullDim_lssTwoIdeal_eq_sup_dFunc K (fig1Tree_isTree m₁ m₂), sup_dFunc_fig1Tree m₁ m₂]
  have hcard : Fintype.card (Fig1Vert m₁ m₂) + 10 = 40 + m₁ + m₂ := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  rw [hcard]

end FinalExamples

end Papers.arxiv_2305_18587
