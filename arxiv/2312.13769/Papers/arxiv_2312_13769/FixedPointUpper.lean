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

public import Papers.arxiv_2312_13769.StarLikeTrees

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Fixed-Point Upper Bounds (`lem:firstBoundF`, `cor:star`, `lem:genStar`, `lem:count_fix`)

Formalization of the upper-bound machinery of Section 4.2 (`main.tex:660-830`):
* `lem_firstBoundF` (`lem:firstBoundF`): $|E_{fix}(T)| \le 2^{n - \Delta - 1}$.
* `isTree_genStarGraph`, `cor_star` (`cor:star`), and `lem_genStar` (`lem:genStar`).
* `lem_rem` (`lem:rem`), `lem_3path` (`lem:3path`), and `lem_count_fix` (`lem:count_fix`):
  $|E_{fix}(T)| \le \mathbb{F}_{n - \lceil \Delta / 2
ceil}$.
-/

public section

namespace Papers.arxiv_2312_13769

open SimpleGraph

/-! ### Part 2: Lemma `lem:firstBoundF` -/

/-- **Lemma `lem:firstBoundF`** (`main.tex:663-665`): For any finite tree $T$ with $n$ nodes and
maximum degree $\Delta$, $|E_{fix}(T)| \le 2^{n - \Delta - 1}$. -/
theorem lem_firstBoundF {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) :
    (eFix G).card ≤ 2 ^ (Fintype.card V - G.maxDegree - 1) := by
  classical
  by_cases hn3 : Fintype.card V < 3
  · have hno_inner : ∀ v : V, G.degree v ≤ 1 := fun v ↦ by
      have hlt := G.degree_lt_card_verts v
      omega
    have hsub : eFix G = {∅} := by
      ext F
      simp only [mem_eFix_iff, isFLegal_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hdeg⟩
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have h1 := one_le_edgeDeg_of_mem he (Sym2.mem_mk_left a b)
          have := hdeg a
          have := hno_inner a
          omega
      · rintro rfl; exact ⟨Finset.empty_subset _, fun v ↦ by simp⟩
    rw [hsub, Finset.card_singleton]
    exact Nat.one_le_two_pow
  · have hn2 : 2 ≤ Fintype.card V := by omega
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hmin1 := hT.minDegree_eq_one_of_nontrivial
    have hdeg_pos : ∀ v : V, 1 ≤ G.degree v := fun v ↦ by
      have := G.minDegree_le_degree v; omega
    have hnot_adj_leaves : ∀ u v : V, G.degree u = 1 → G.degree v = 1 → ¬G.Adj u v := by
      intro u v hu hv huv
      have hnf_u : G.neighborFinset u = {v} := by
        have hcard : (G.neighborFinset u).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hu]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
        have hv_mem : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr huv
        rw [hw, Finset.mem_singleton] at hv_mem
        rw [hw, hv_mem]
      have hnf_v : G.neighborFinset v = {u} := by
        have hcard : (G.neighborFinset v).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hv]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
        have hu_mem : u ∈ G.neighborFinset v :=
          (SimpleGraph.mem_neighborFinset G v u).mpr huv.symm
        rw [hw, Finset.mem_singleton] at hu_mem
        rw [hw, hu_mem]
      have hwalk_in : ∀ {a b : V} (q : G.Walk a b), a = u ∨ a = v → b ∈ ({u, v} : Finset V) := by
        intro a b q
        induction q with
        | nil => rintro (rfl | rfl) <;> simp
        | @cons x y z hxy _ ih =>
          intro hx
          apply ih
          rcases hx with hxu | hxv
          · right
            rw [hxu] at hxy
            have hy : y ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u y).mpr hxy
            rw [hnf_u, Finset.mem_singleton] at hy; exact hy
          · left
            rw [hxv] at hxy
            have hy : y ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v y).mpr hxy
            rw [hnf_v, Finset.mem_singleton] at hy; exact hy
      have hsub_univ : (Finset.univ : Finset V) ⊆ {u, v} := fun x _ ↦ by
        obtain ⟨p⟩ := hT.connected u x
        exact hwalk_in p (Or.inl rfl)
      have hcard_le : Fintype.card V ≤ 2 := by
        calc Fintype.card V = (Finset.univ : Finset V).card := rfl
          _ ≤ ({u, v} : Finset V).card := Finset.card_le_card hsub_univ
          _ ≤ 2 := Finset.card_le_two
      omega
    have hleaf_edges : (G.edgeFinset \ highDegEdges G 2).card = (leaves G).card := by
      symm
      have hex_nbr : ∀ v : V, v ∈ leaves G → ∃ w : V, G.Adj v w := by
        intro v hv
        have h1 : (G.neighborFinset v).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, mem_leaves_iff.mp hv]
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
        exact ⟨w, (SimpleGraph.mem_neighborFinset G v w).mp hw⟩
      refine Finset.card_bij (fun v hv ↦ s(v, (hex_nbr v hv).choose)) ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, mem_highDegEdges_iff]
        refine ⟨(hex_nbr v hv).choose_spec, fun h ↦ ?_⟩
        have h2 := h.2 v (Sym2.mem_mk_left _ _)
        have h1 := mem_leaves_iff.mp hv
        omega
      · intro v₁ hv₁ v₂ hv₂ heq
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h2⟩
        · exact h
        · exfalso
          have hadj : G.Adj v₁ v₂ := h2 ▸ (hex_nbr v₁ hv₁).choose_spec
          exact hnot_adj_leaves v₁ v₂ (mem_leaves_iff.mp hv₁) (mem_leaves_iff.mp hv₂) hadj
      · intro e he
        rw [Finset.mem_sdiff, mem_highDegEdges_iff] at he
        have he_adj := SimpleGraph.mem_edgeFinset.mp he.1
        have hnot_all : ¬∀ v ∈ e, 2 ≤ G.degree v := fun h ↦ he.2 ⟨he.1, h⟩
        push Not at hnot_all
        obtain ⟨v, hv_mem, hv_lt⟩ := hnot_all
        have hv_leaf : v ∈ leaves G := mem_leaves_iff.mpr (by have := hdeg_pos v; omega)
        refine ⟨v, hv_leaf, ?_⟩
        have hspec := Sym2.other_spec hv_mem
        have hadj_other : G.Adj v (Sym2.Mem.other hv_mem) := by rwa [← hspec] at he_adj
        have hadj_ch : G.Adj v (hex_nbr v hv_leaf).choose := (hex_nbr v hv_leaf).choose_spec
        have hcard1 : (G.neighborFinset v).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, mem_leaves_iff.mp hv_leaf]
        obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp hcard1
        have h1 : (hex_nbr v hv_leaf).choose = w₀ := by
          have hm : (hex_nbr v hv_leaf).choose ∈ G.neighborFinset v :=
            (SimpleGraph.mem_neighborFinset G v _).mpr hadj_ch
          rwa [hw₀, Finset.mem_singleton] at hm
        have h2 : Sym2.Mem.other hv_mem = w₀ := by
          have hm : Sym2.Mem.other hv_mem ∈ G.neighborFinset v :=
            (SimpleGraph.mem_neighborFinset G v _).mpr hadj_other
          rwa [hw₀, Finset.mem_singleton] at hm
        rw [h1, ← h2, hspec]
    have hsub_hd : highDegEdges G 2 ⊆ G.edgeFinset := fun e he ↦ (mem_highDegEdges_iff.mp he).1
    have hcard_e2 : (highDegEdges G 2).card + (leaves G).card = Fintype.card V - 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hsub_hd
      rw [hleaf_edges] at h1
      have hce := hT.card_edgeFinset
      omega
    have hleaves_ge : G.maxDegree ≤ (leaves G).card := by
      have hl := card_leaves_eq_two_add_sum_deg hT hn2
      by_cases hD3 : 3 ≤ G.maxDegree
      · obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
        have hv₀_mem : v₀ ∈ Finset.univ.filter (fun v : V ↦ 3 ≤ G.degree v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hterm := Finset.single_le_sum (f := fun v : V ↦ G.degree v - 2)
          (fun _ _ ↦ Nat.zero_le _) hv₀_mem
        rw [← hv₀] at hterm
        omega
      · omega
    have he2_le : (highDegEdges G 2).card ≤ Fintype.card V - G.maxDegree - 1 := by omega
    exact (card_eFix_le_two_pow_highDegEdges G).trans (Nat.pow_le_pow_right (by omega) he2_le)


theorem isTree_genStarGraph {l : ℕ} (hl : 1 ≤ l) (d : ℕ) : (genStarGraph l d).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hlt_ld : ∀ (a : ℕ), a < d → ∀ (j : ℕ), j < l → 1 + a * l + j < l * d + 1 := by
    intro a ha j hj
    have h1 : (a + 1) * l ≤ d * l := Nat.mul_le_mul_right l ha
    rw [Nat.succ_mul] at h1
    rw [Nat.mul_comm l d]
    omega
  have hstep : ∀ (a : ℕ) (ha : a < d) (j : ℕ) (hj : j < l),
      (genStarGraph l d).Reachable ⟨0, by omega⟩ ⟨1 + a * l + j, hlt_ld a ha j hj⟩ := by
    intro a ha j
    induction j with
    | zero =>
      intro _
      refine Adj.reachable (Or.inl ⟨rfl, hl, a, ha, by dsimp only; omega⟩)
    | succ j ih =>
      intro hj
      have hr := ih (by omega)
      have hadj : (genStarGraph l d).Adj ⟨1 + a * l + j, hlt_ld a ha j (by omega)⟩
          ⟨1 + a * l + (j + 1), hlt_ld a ha (j + 1) hj⟩ :=
        Or.inr (Or.inr ⟨hl, a, ha, j, by omega, Or.inl ⟨rfl, by dsimp only; omega⟩⟩)
      exact hr.trans hadj.reachable
  refine ⟨⟨fun u w ↦ ?_⟩, ?_⟩
  · have h0 : ∀ x : Fin (l * d + 1), (genStarGraph l d).Reachable ⟨0, by omega⟩ x := fun x ↦ by
      by_cases hx0 : x.val = 0
      · have : x = ⟨0, by omega⟩ := Fin.ext hx0; rw [this]
      · let a := (x.val - 1) / l
        let j := (x.val - 1) % l
        have ha : a < d := Nat.div_lt_of_lt_mul (by have := x.isLt; omega)
        have hj : j < l := Nat.mod_lt _ (by omega)
        have hval : 1 + a * l + j = x.val := by
          have hdiv := Nat.div_add_mod (x.val - 1) l
          rw [Nat.mul_comm] at hdiv
          dsimp only [a, j]
          omega
        have hx_eq : x = ⟨1 + a * l + j, hlt_ld a ha j hj⟩ := Fin.ext hval.symm
        rw [hx_eq]
        exact hstep a ha j hj
    exact (h0 u).symm.trans (h0 w)
  · -- Count edges via bijection with Fin (l * d) (each non-zero vertex x pairs with its parent!)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hcardE : Fintype.card (genStarGraph l d).edgeSet = (genStarGraph l d).edgeFinset.card := by
      convert Fintype.card_coe (genStarGraph l d).edgeFinset using 1
      refine Fintype.card_congr
        ⟨fun e ↦ ⟨e.val, SimpleGraph.mem_edgeFinset.mpr e.prop⟩,
         fun e ↦ ⟨e.val, SimpleGraph.mem_edgeFinset.mp e.prop⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hcardE]
    have hcard : (genStarGraph l d).edgeFinset.card = l * d := by
      let parent : Fin (l * d) → Sym2 (Fin (l * d + 1)) := fun i ↦
        if i.val % l = 0 then
          s(⟨0, by omega⟩, ⟨i.val + 1, by omega⟩)
        else
          s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
      suffices h : Fintype.card (Fin (l * d)) = (genStarGraph l d).edgeFinset.card by
        simpa using h.symm
      refine Finset.card_bij (fun i _ ↦ parent i) ?_ ?_ ?_
      · intro i _
        rw [SimpleGraph.mem_edgeFinset]
        dsimp only [parent]
        split_ifs with hmod
        · exact Or.inl ⟨rfl, hl, i.val / l, Nat.div_lt_of_lt_mul (by have := i.isLt; nlinarith), by
            have := Nat.div_add_mod i.val l; nlinarith⟩
        · exact Or.inr (Or.inr ⟨hl, i.val / l, Nat.div_lt_of_lt_mul (by have := i.isLt; nlinarith),
            i.val % l - 1, by have := Nat.mod_lt i.val hl; omega, Or.inl ⟨by
              dsimp only; have hdiv := Nat.div_add_mod i.val l
              rw [Nat.mul_comm] at hdiv; omega, by
              dsimp only; have hdiv := Nat.div_add_mod i.val l
              rw [Nat.mul_comm] at hdiv; omega⟩⟩)
      · intro i₁ _ i₂ _ heq
        dsimp only [parent] at heq
        split_ifs at heq with h1 h2 <;>
        · rcases Sym2.eq_iff.mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
          · have v1 := congrArg Fin.val e1; have v2 := congrArg Fin.val e2
            dsimp only at v1 v2
            apply Fin.ext; omega
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v =>
          rcases he with ⟨hu0, _, a, ha, hv1⟩ | ⟨hv0, _, a, ha, hu1⟩ |
            ⟨_, a, ha, j, hj, ⟨hu1, hv1⟩ | ⟨hv1, hu1⟩⟩
          · dsimp only at hu0 hv1
            refine ⟨⟨a * l, by nlinarith⟩, Finset.mem_univ _, ?_⟩
            dsimp only [parent]
            simp only [Nat.mul_mod_left, ↓reduceIte]
            congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
          · dsimp only at hv0 hu1
            refine ⟨⟨a * l, by nlinarith⟩, Finset.mem_univ _, ?_⟩
            dsimp only [parent]
            simp only [Nat.mul_mod_left, ↓reduceIte]
            rw [Sym2.eq_swap]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
          · dsimp only at hu1 hv1
            have hlt_j : a * l + j + 1 < l * d := by
              have h1 := hlt_ld a ha (j + 1) (by omega); omega
            refine ⟨⟨a * l + j + 1, hlt_j⟩, Finset.mem_univ _, ?_⟩
            dsimp only [parent]
            have hmod : (a * l + j + 1) % l ≠ 0 := by
              rw [add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
            simp only [hmod, ↓reduceIte]
            congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
          · dsimp only at hv1 hu1
            have hlt_j : a * l + j + 1 < l * d := by
              have h1 := hlt_ld a ha (j + 1) (by omega); omega
            refine ⟨⟨a * l + j + 1, hlt_j⟩, Finset.mem_univ _, ?_⟩
            dsimp only [parent]
            have hmod : (a * l + j + 1) % l ≠ 0 := by
              rw [add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
            simp only [hmod, ↓reduceIte]
            rw [Sym2.eq_swap]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
    omega

/-- **Corollary `cor:star`** (`main.tex:728-732`): For the $l$-generalized star graph
`genStarGraph l d` ($l \ge 1$) with center degree $d$,
$|E_{fix}(T)| = \sum_{i = 0}^{\lfloor d / 2 \rfloor} \binom{d}{i}
  \mathbb{F}_{l - 1}^i \mathbb{F}_l^{d - i}$. -/
theorem cor_star {l : ℕ} (hl : 1 ≤ l) (d : ℕ) :
    (eFix (genStarGraph l d)).card =
      ∑ i ∈ Finset.range (d / 2 + 1), d.choose i * Nat.fib (l - 1) ^ i * Nat.fib l ^ (d - i) := by
  classical
  let G := genStarGraph l d
  have hT : G.IsTree := isTree_genStarGraph hl d
  let v0 : Fin (l * d + 1) := ⟨0, by omega⟩
  have hnbr0 : G.neighborFinset v0 =
      (Finset.range d).image (fun a ↦ ⟨if h : a < d then 1 + a * l else 0, by
        split_ifs with h <;> nlinarith⟩) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hadj
      rcases hadj with ⟨_, _, a, ha, hw⟩ | ⟨hw0, _, _, _, h0⟩ | ⟨_, _, _, _, _, ⟨h0, _⟩ | ⟨_, h0⟩⟩
      · refine ⟨a, ha, Fin.ext ?_⟩; simp only [ha, ↓reduceDIte]; omega
      · dsimp only [v0] at h0; omega
      · dsimp only [v0] at h0; omega
      · dsimp only [v0] at h0; omega
    · rintro ⟨a, ha, rfl⟩
      exact Or.inl ⟨rfl, hl, a, ha, by simp [ha]⟩
  have hdeg0 : G.degree v0 = d := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr0, Finset.card_image_of_injOn]
    · exact Finset.card_range d
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at ha₁ ha₂
      have hv := congrArg Fin.val heq
      simp only [ha₁, ha₂, ↓reduceDIte] at hv
      have : a₁ * l = a₂ * l := by omega
      exact Nat.eq_of_mul_eq_mul_right hl this
  have hdeg_le2 : ∀ u : Fin (l * d + 1), u ≠ v0 → G.degree u ≤ 2 := by
    intro u hu
    have hu_pos : 0 < u.val := Nat.pos_of_ne_zero fun h ↦ hu (Fin.ext h)
    let a := (u.val - 1) / l
    let j := (u.val - 1) % l
    have ha : a < d := Nat.div_lt_of_lt_mul (by have := u.isLt; omega)
    have hj : j < l := Nat.mod_lt _ hl
    have hu_eq : u.val = 1 + a * l + j := by
      have hdiv := Nat.div_add_mod (u.val - 1) l
      rw [Nat.mul_comm] at hdiv
      dsimp only [a, j]
      omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let p₁ : Fin (l * d + 1) := if j = 0 then v0 else ⟨u.val - 1, by omega⟩
    let p₂ : Fin (l * d + 1) := if h : u.val + 1 < l * d + 1 then ⟨u.val + 1, h⟩ else v0
    have hsub : G.neighborFinset u ⊆ {p₁, p₂} := by
      intro w hw
      have hadj := (SimpleGraph.mem_neighborFinset G u w).mp hw
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hadj with ⟨h0, _, _, _, _⟩ | ⟨hw0, _, a', _, hu1⟩ |
        ⟨_, a', ha', j', hj', ⟨hu1, hw1⟩ | ⟨hw1, hu1⟩⟩
      · omega
      · left
        have hj0 : j = 0 := by
          have : (u.val - 1) % l = 0 := by
            rw [show u.val - 1 = a' * l by omega]
            exact Nat.mul_mod_left _ _
          exact this
        apply Fin.ext; simp [p₁, hj0, v0, hw0]
      · right
        have hlt : u.val + 1 < l * d + 1 := by omega
        apply Fin.ext; simp only [p₂, hlt, ↓reduceDIte]; omega
      · left
        have hjne : j ≠ 0 := by
          have hdiv : (u.val - 1) % l = j' + 1 := by
            rw [show u.val - 1 = a' * l + (j' + 1) by omega, Nat.mul_add_mod_self_right,
              Nat.mod_eq_of_lt (by omega)]
          omega
        apply Fin.ext; simp only [p₁, hjne, ↓reduceIte]; omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [card_eFix_of_forall_ne_degree_le_two hT v0 hdeg_le2]
  have harm_len : ∀ u ∈ G.neighborFinset v0, (armFinset G v0 u).card = l := by
    intro u hu
    rw [hnbr0, Finset.mem_image] at hu
    obtain ⟨a, ha, rfl⟩ := hu
    rw [Finset.mem_range] at ha
    let armF : Finset (Fin (l * d + 1)) :=
      Finset.univ.filter fun x ↦ 1 + a * l ≤ x.val ∧ x.val < 1 + (a + 1) * l
    have harm_eq : armFinset G v0
        ⟨if h : a < d then 1 + a * l else 0, by split_ifs; nlinarith⟩ = armF := by
      let ua : Fin (l * d + 1) := ⟨1 + a * l, by nlinarith⟩
      have hua_eq : (⟨if h : a < d then 1 + a * l else 0, by split_ifs; nlinarith⟩ :
          Fin (l * d + 1)) = ua := Fin.ext (by simp [ha, ua])
      rw [hua_eq]
      ext x
      simp only [mem_armFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and, armF]
      constructor
      · intro hr
        obtain ⟨p⟩ := hr
        suffices ∀ {y z : Fin (l * d + 1)}, (G.deleteEdges {s(v0, ua)}).Walk y z →
            (1 + a * l ≤ y.val ∧ y.val < 1 + (a + 1) * l) →
            (1 + a * l ≤ z.val ∧ z.val < 1 + (a + 1) * l) by
          exact this p ⟨le_rfl, by dsimp only [ua]; rw [Nat.succ_mul]; omega⟩
        intro y z q
        induction q with
        | nil => exact id
        | @cons r₁ r₂ r₃ hr₁₂ _ ih =>
          intro hr₁
          apply ih
          rw [SimpleGraph.deleteEdges_adj] at hr₁₂
          rcases hr₁₂.1 with ⟨h0, _, _, _, _⟩ | ⟨h0, _, a', _, hr1⟩ |
            ⟨_, a', _, j', hj', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · omega
          · exfalso
            have ha'_eq : a' = a := by nlinarith
            subst ha'_eq
            apply hr₁₂.2
            have hr1_eq : r₁ = ua := Fin.ext (by dsimp [ua]; omega)
            have hr2_eq : r₂ = v0 := Fin.ext h0
            rw [hr1_eq, hr2_eq, Sym2.eq_swap]; rfl
          · have ha_s : (a + 1) * l = a * l + l := Nat.succ_mul a l
            have ha'_s : (a' + 1) * l = a' * l + l := Nat.succ_mul a' l
            have hj'_lt : j' + 1 < l := by omega
            have ha'_eq : a' = a := by nlinarith
            subst ha'_eq
            exact ⟨by omega, by omega⟩
          · have ha_s : (a + 1) * l = a * l + l := Nat.succ_mul a l
            have ha'_s : (a' + 1) * l = a' * l + l := Nat.succ_mul a' l
            have hj'_lt : j' + 1 < l := by omega
            have ha'_eq : a' = a := by nlinarith
            subst ha'_eq
            exact ⟨by omega, by omega⟩
      · rintro ⟨hlo, hhi⟩
        let j := x.val - (1 + a * l)
        have ha_s : (a + 1) * l = a * l + l := Nat.succ_mul a l
        have hj : j < l := by dsimp only [j]; omega
        have hlt_ld : ∀ (k : ℕ), k < l → 1 + a * l + k < l * d + 1 := by
          intro k hk
          have h1 : (a + 1) * l ≤ d * l := Nat.mul_le_mul_right l ha
          rw [Nat.mul_comm l d]; omega
        have hstep_del : ∀ (k : ℕ) (hk : k < l), (G.deleteEdges {s(v0, ua)}).Reachable ua
            ⟨1 + a * l + k, hlt_ld k hk⟩ := by
          intro k
          induction k with
          | zero => intro _; exact Reachable.rfl
          | succ k ihk =>
            intro hk
            have hr := ihk (by omega)
            have hadj : (G.deleteEdges {s(v0, ua)}).Adj ⟨1 + a * l + k, hlt_ld k (by omega)⟩
                ⟨1 + a * l + (k + 1), hlt_ld (k + 1) hk⟩ := by
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨Or.inr (Or.inr
                ⟨hl, a, ha, k, by omega, Or.inl ⟨rfl, by dsimp only; omega⟩⟩), fun heq ↦ ?_⟩
              rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨e1, _⟩ | ⟨_, e2⟩
              · have := congrArg Fin.val e1; dsimp [v0] at this; omega
              · have := congrArg Fin.val e2; dsimp [v0] at this; omega
            exact hr.trans hadj.reachable
        have hx_eq : x = ⟨1 + a * l + j, hlt_ld j hj⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hx_eq]
        exact hstep_del j hj
    rw [harm_eq]
    have hcard_arm : armF.card = l := by
      suffices h : (Finset.range l).card = armF.card by simpa using h.symm
      refine Finset.card_bij (fun j hj ↦ ⟨1 + a * l + j, by
        rw [Finset.mem_range] at hj
        have h1 : (a + 1) * l ≤ d * l := Nat.mul_le_mul_right l ha
        rw [Nat.succ_mul] at h1; rw [Nat.mul_comm l d]; omega⟩) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        simp only [armF, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> nlinarith
      · intro j₁ _ j₂ _ heq
        have := congrArg Fin.val heq; dsimp only at this; omega
      · intro x hx
        simp only [armF, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨x.val - (1 + a * l), Finset.mem_range.mpr (by rw [Nat.succ_mul] at hx; omega),
          Fin.ext (by dsimp; omega)⟩
    exact hcard_arm
  -- Group sum over subsets S by cardinality i = S.card
  rw [hdeg0]
  have hsum_congr : ∑ S ∈ (G.neighborFinset v0).powerset.filter (fun S ↦ 2 * S.card ≤ d),
        (∏ u ∈ S, Nat.fib ((armFinset G v0 u).card - 1)) *
        (∏ u ∈ G.neighborFinset v0 \ S, Nat.fib (armFinset G v0 u).card) =
      ∑ S ∈ (G.neighborFinset v0).powerset.filter (fun S ↦ S.card ≤ d / 2),
        Nat.fib (l - 1) ^ S.card * Nat.fib l ^ (d - S.card) := by
    have hfilt : (G.neighborFinset v0).powerset.filter (fun S ↦ 2 * S.card ≤ d) =
        (G.neighborFinset v0).powerset.filter (fun S ↦ S.card ≤ d / 2) := by
      ext S; simp only [Finset.mem_filter]; refine and_congr_right fun _ ↦ ?_; omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hSsub : S ⊆ G.neighborFinset v0 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hp1 : ∏ u ∈ S, Nat.fib ((armFinset G v0 u).card - 1) = Nat.fib (l - 1) ^ S.card := by
      rw [Finset.prod_congr rfl (fun u hu ↦ by rw [harm_len u (hSsub hu)]), Finset.prod_const]
    have hp2 : ∏ u ∈ G.neighborFinset v0 \ S, Nat.fib (armFinset G v0 u).card =
        Nat.fib l ^ (d - S.card) := by
      rw [Finset.prod_congr rfl (fun u hu ↦ by rw [harm_len u (Finset.sdiff_subset hu)]),
        Finset.prod_const, Finset.card_sdiff_of_subset hSsub,
        SimpleGraph.card_neighborFinset_eq_degree, hdeg0]
    rw [hp1, hp2]
  rw [hsum_congr]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (G.neighborFinset v0).powerset.filter (fun S ↦ S.card ≤ d / 2))
    (t := Finset.range (d / 2 + 1)) (g := Finset.card)
    (fun S hS ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hS).2; omega))
    (f := fun S ↦ Nat.fib (l - 1) ^ S.card * Nat.fib l ^ (d - S.card))
  rw [← hfib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hpc : ((G.neighborFinset v0).powerset.filter (fun S ↦ S.card ≤ d / 2)).filter
      (fun S ↦ S.card = i) = (G.neighborFinset v0).powersetCard i := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, _⟩, rfl⟩; exact ⟨hsub, rfl⟩
    · rintro ⟨hsub, rfl⟩; exact ⟨⟨hsub, by omega⟩, rfl⟩
  rw [hpc, Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]),
    Finset.sum_const, Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree, hdeg0,
    smul_eq_mul, mul_assoc]

/-- **Lemma `lem:genStar`** (`main.tex:737-740`): For the $2$-generalized star graph
`genStarGraph 2 d` (with $n = 2d + 1$ vertices and center degree $d$),
$|E_{fix}(T)| \le \mathbb{F}_{n - \lceil d / 2 \rceil}$. -/
theorem lem_genStar (d : ℕ) :
    (eFix (genStarGraph 2 d)).card ≤ Nat.fib (2 * d + 1 - (d + 1) / 2) := by
  rw [cor_star (by omega) d]
  have hsimp : ∑ i ∈ Finset.range (d / 2 + 1),
      d.choose i * Nat.fib (2 - 1) ^ i * Nat.fib 2 ^ (d - i) = spiderBinomSum d (d / 2) := by
    rw [spiderBinomSum_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Nat.fib]
  rw [hsimp]
  have hle := spiderBinomSum_le_fib d (d / 2)
  have hidx : d / 2 + d + 1 = 2 * d + 1 - (d + 1) / 2 := by omega
  rwa [hidx] at hle

/-! ### Part 4: Lemmas `lem:rem`, `lem:3path`, and `lem:count_fix` -/

/-- **Lemma `lem:rem`** (`main.tex:763-768`): Let `v` be a leaf of `G` with neighbor `w`.
If `w` has strictly more leaf neighbors than inner neighbors, then deleting `v` preserves
$|E_{fix}|$: $|E_{fix}(G)| = |E_{fix}(G \setminus \{v\})|$. -/
theorem lem_rem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v w : V} (hvw : G.Adj v w) (hv : G.degree v = 1)
    (hgt : ((G.neighborFinset w).filter (IsInner G)).card <
           ((G.neighborFinset w).filter (IsLeaf G)).card) :
    (eFix G).card = (eFix (G.induce ({v}ᶜ : Set V))).card := by
  classical
  let emb : ({v}ᶜ : Set V) ↪ V := Function.Embedding.subtype _
  symm
  refine Finset.card_bij (fun F _ ↦ F.map emb.sym2Map) ?_ ?_ ?_
  · intro F hF
    rw [mem_eFix_iff, isFLegal_iff] at hF ⊢
    refine ⟨?_, fun u ↦ ?_⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      have hy' := SimpleGraph.mem_edgeFinset.mp (hF.1 hy)
      rw [SimpleGraph.mem_edgeFinset]
      induction y using Sym2.ind with
      | _ a b => exact hy'
    · by_cases huv : u = v
      · subst huv
        have hzero : edgeDeg (F.map emb.sym2Map) u = 0 := by
          rw [edgeDeg_eq_zero_iff]
          intro x hx hum
          rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
          induction y using Sym2.ind with
          | _ a b =>
            change u ∈ s(a.val, b.val) at hum
            rcases Sym2.mem_iff.mp hum with h | h
            · exact a.prop h.symm
            · exact b.prop h.symm
        rw [hzero]; omega
      · let u' : ({v}ᶜ : Set V) := ⟨u, huv⟩
        have hdeg : edgeDeg (F.map emb.sym2Map) u = edgeDeg F u' := by
          simpa [emb, u'] using edgeDeg_map emb F u'
        rw [hdeg]
        have hle := hF.2 u'
        rw [degree_induce_compl_singleton G v u'] at hle
        dsimp only [u'] at hle ⊢
        split_ifs at hle <;> omega
  · intro _ _ _ _ h; exact Finset.map_injective _ h
  · intro F hF
    have hsub2 := subset_highDegEdges_two_of_mem_eFix hF
    rw [mem_eFix_iff, isFLegal_iff] at hF
    let F' : Finset (Sym2 ({v}ᶜ : Set V)) :=
      (G.induce ({v}ᶜ : Set V)).edgeFinset.filter (fun y ↦ emb.sym2Map y ∈ F)
    have hmap : F'.map emb.sym2Map = F := by
      ext z
      simp only [Finset.mem_map, F', Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
      · intro hz
        have hz2 := mem_highDegEdges_iff.mp (hsub2 hz)
        have hz_adj := SimpleGraph.mem_edgeFinset.mp hz2.1
        induction z using Sym2.ind with
        | _ a b =>
          have ha : a ≠ v := fun h ↦ by
            have := hz2.2 a (Sym2.mem_mk_left a b); rw [h, hv] at this; omega
          have hb : b ≠ v := fun h ↦ by
            have := hz2.2 b (Sym2.mem_mk_right a b); rw [h, hv] at this; omega
          refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨?_, hz⟩, rfl⟩
          rw [SimpleGraph.mem_edgeFinset]; exact hz_adj
    refine ⟨F', ?_, hmap⟩
    rw [mem_eFix_iff, isFLegal_iff]
    refine ⟨Finset.filter_subset _ _, fun u ↦ ?_⟩
    have hdeg : edgeDeg F' u = edgeDeg F u.val := by
      rw [← hmap]; simpa [emb] using (edgeDeg_map emb F' u).symm
    rw [hdeg, degree_induce_compl_singleton G v u]
    split_ifs with hadj
    · -- Since deg v = 1 and G.Adj v w, u.val must equal w!
      have huw : u.val = w := by
        have hcard1 : (G.neighborFinset v).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hv]
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
        have h1 : u.val = z := by
          have hm : u.val ∈ G.neighborFinset v :=
            (SimpleGraph.mem_neighborFinset G v _).mpr hadj.symm
          rwa [hz, Finset.mem_singleton] at hm
        have h2 : w = z := by
          have hm : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v _).mpr hvw
          rwa [hz, Finset.mem_singleton] at hm
        exact h1.trans h2.symm
      rw [huw]
      -- edgeDeg F w ≤ n_i because every incident edge in F goes to an inner node
      have hdeg_le_ni : edgeDeg F w ≤ ((G.neighborFinset w).filter (IsInner G)).card := by
        rw [edgeDeg_eq_card_filter]
        refine Finset.card_le_card_of_injOn
          (fun e ↦ if h : w ∈ e then Sym2.Mem.other h else w) ?_ ?_
        · intro e he
          rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
          simp only [he.2, ↓reduceDIte]
          have hspec := Sym2.other_spec he.2
          have he2 := mem_highDegEdges_iff.mp (hsub2 he.1)
          have hadj_o : G.Adj w (Sym2.Mem.other he.2) := by
            have := SimpleGraph.mem_edgeFinset.mp he2.1; rwa [← hspec] at this
          refine ⟨(SimpleGraph.mem_neighborFinset G w _).mpr hadj_o, ?_⟩
          rw [isInner_iff]
          have hmem_o : Sym2.Mem.other he.2 ∈ e := by
            have h := Sym2.mem_mk_right w (Sym2.Mem.other he.2)
            rwa [hspec] at h
          exact he2.2 _ hmem_o
        · intro e₁ he₁ e₂ he₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
          simp only [he₁.2, he₂.2, ↓reduceDIte] at heq
          rw [← Sym2.other_spec he₁.2, ← Sym2.other_spec he₂.2, heq]
      -- n_i + n_l = G.degree w
      have hpart : ((G.neighborFinset w).filter (IsInner G)).card +
          ((G.neighborFinset w).filter (IsLeaf G)).card = G.degree w := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hdisj : Disjoint ((G.neighborFinset w).filter (IsInner G))
            ((G.neighborFinset w).filter (IsLeaf G)) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          simp only [Finset.mem_filter, isInner_iff, isLeaf_iff] at h1 h2; omega
        have hunion : (G.neighborFinset w).filter (IsInner G) ∪
            (G.neighborFinset w).filter (IsLeaf G) = G.neighborFinset w := by
          ext z; simp only [Finset.mem_union, Finset.mem_filter, isInner_iff, isLeaf_iff]
          constructor
          · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
          · intro hz
            have h1 : 1 ≤ G.degree z := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G z w).mpr
                ((SimpleGraph.mem_neighborFinset G w z).mp hz).symm⟩
            rcases Nat.eq_or_lt_of_le h1 with h | h
            · exact Or.inr ⟨hz, h.symm⟩
            · exact Or.inl ⟨hz, h⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      omega
    · exact hF.2 u.val

/-- **Lemma `lem:3path`** (`main.tex:778-782`): Let `v, w, u` be a path in `G` with
$\deg(v) = 1$ and $\deg(w) = 2$. Then
$|E_{fix}(G)| \le |E_{fix}(G \setminus \{v\})| + |E_{fix}(G \setminus \{v, w\})|$. -/
theorem lem_3path {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v w u : V} (hvw : G.Adj v w) (hwu : G.Adj w u) (hvu : v ≠ u)
    (hv : G.degree v = 1) (hw : G.degree w = 2) :
    (eFix G).card ≤ (eFix (G.induce ({v}ᶜ : Set V))).card +
      (eFix (G.induce (({v, w} : Set V)ᶜ))).card := by
  classical
  let e : Sym2 V := s(u, w)
  let S0 := (eFix G).filter (fun F ↦ e ∉ F)
  let S1 := (eFix G).filter (fun F ↦ e ∈ F)
  have hsplit : (eFix G).card = S0.card + S1.card := by
    have := Finset.card_filter_add_card_filter_not (s := eFix G) (p := fun F ↦ e ∈ F)
    dsimp only [S0, S1]; omega
  -- Unique neighbors of w are v and u
  have hnbr_w : G.neighborFinset w = {v, u} := by
    have hsub : ({v, u} : Finset V) ⊆ G.neighborFinset w := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact hvw.symm
      · exact hwu
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hw, Finset.card_pair hvu])).symm
  -- S0 injects into eFix (G.induce {v}ᶜ)
  let embV : ({v}ᶜ : Set V) ↪ V := Function.Embedding.subtype _
  have hS0 : S0.card ≤ (eFix (G.induce ({v}ᶜ : Set V))).card := by
    refine Finset.card_le_card_of_injOn
      (fun F ↦ (G.induce ({v}ᶜ : Set V)).edgeFinset.filter (fun y ↦ embV.sym2Map y ∈ F)) ?_ ?_
    · intro F hF
      rw [Finset.mem_coe, Finset.mem_filter] at hF
      have hsub2 := subset_highDegEdges_two_of_mem_eFix hF.1
      rw [mem_eFix_iff, isFLegal_iff] at hF
      rw [Finset.mem_coe, mem_eFix_iff, isFLegal_iff]
      refine ⟨Finset.filter_subset _ _, fun x ↦ ?_⟩
      let F' := (G.induce ({v}ᶜ : Set V)).edgeFinset.filter (fun y ↦ embV.sym2Map y ∈ F)
      have hsubF : F'.map embV.sym2Map ⊆ F := fun z hz ↦ by
        rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩; exact (Finset.mem_filter.mp hy).2
      have hdeg_le : edgeDeg F' x ≤ edgeDeg F x.val := by
        have h1 : edgeDeg F' x = edgeDeg (F'.map embV.sym2Map) x.val := by
          simpa [embV] using (edgeDeg_map embV F' x).symm
        rw [h1]; exact edgeDeg_mono hsubF x.val
      rw [degree_induce_compl_singleton G v x]
      split_ifs with hadj
      · -- x.val is adjacent to v, hence x.val = w
        have hxw : x.val = w := by
          have hcard1 : (G.neighborFinset v).card = 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hv]
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
          have h1 : x.val = z := by
            have hm : x.val ∈ G.neighborFinset v :=
              (SimpleGraph.mem_neighborFinset G v _).mpr hadj.symm
            rwa [hz, Finset.mem_singleton] at hm
          have h2 : w = z := by
            have hm : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v _).mpr hvw
            rwa [hz, Finset.mem_singleton] at hm
          exact h1.trans h2.symm
        -- edgeDeg F w = 0 since neither (w, v) (deg v = 1) nor (u, w) (e ∉ F) is in F
        have hzero : edgeDeg F w = 0 := by
          rw [edgeDeg_eq_zero_iff]
          intro z hz hwm
          have hspec := Sym2.other_spec hwm
          have hz2 := mem_highDegEdges_iff.mp (hsub2 hz)
          have hadj_o : G.Adj w (Sym2.Mem.other hwm) := by
            have := SimpleGraph.mem_edgeFinset.mp hz2.1; rwa [← hspec] at this
          have ho_mem : Sym2.Mem.other hwm ∈ G.neighborFinset w :=
            (SimpleGraph.mem_neighborFinset G w _).mpr hadj_o
          rw [hnbr_w, Finset.mem_insert, Finset.mem_singleton] at ho_mem
          rcases ho_mem with hv_eq | hu_eq
          · have hmem_o : Sym2.Mem.other hwm ∈ z := by
              have h := Sym2.mem_mk_right w (Sym2.Mem.other hwm)
              rwa [hspec] at h
            have h2 := hz2.2 _ hmem_o
            rw [hv_eq, hv] at h2; omega
          · have hz_eq : z = e := by rw [← hspec, hu_eq, Sym2.eq_swap]
            exact hF.2 (hz_eq ▸ hz)
        change 2 * edgeDeg F' x ≤ G.degree x.val - 1
        rw [hxw] at hdeg_le ⊢
        omega
      · exact (Nat.mul_le_mul_left 2 hdeg_le).trans (hF.1.2 x.val)
    · intro F₁ hF₁ F₂ hF₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hF₁ hF₂
      have hrec : ∀ F ∈ eFix G,
          ((G.induce ({v}ᶜ : Set V)).edgeFinset.filter (fun y ↦ embV.sym2Map y ∈ F)).map
            embV.sym2Map = F := fun F hF ↦ by
        have hsub2 := subset_highDegEdges_two_of_mem_eFix hF
        ext z; simp only [Finset.mem_map, Finset.mem_filter]
        constructor
        · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
        · intro hz
          have hz2 := mem_highDegEdges_iff.mp (hsub2 hz)
          have hz_adj := SimpleGraph.mem_edgeFinset.mp hz2.1
          induction z using Sym2.ind with
          | _ a b =>
            have ha : a ≠ v := fun h ↦ by
              have := hz2.2 a (Sym2.mem_mk_left a b); rw [h, hv] at this; omega
            have hb : b ≠ v := fun h ↦ by
              have := hz2.2 b (Sym2.mem_mk_right a b); rw [h, hv] at this; omega
            refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨SimpleGraph.mem_edgeFinset.mpr hz_adj, hz⟩, rfl⟩
      dsimp only at heq
      rw [← hrec F₁ hF₁.1, ← hrec F₂ hF₂.1, heq]
  -- S1 injects into eFix (G.induce {v, w}ᶜ) via erasing e = s(u, w)
  let embVW : (↑(({v, w} : Set V)ᶜ) : Type _) ↪ V := Function.Embedding.subtype _
  have hS1 : S1.card ≤ (eFix (G.induce (({v, w} : Set V)ᶜ))).card := by
    refine Finset.card_le_card_of_injOn
      (fun F ↦ (G.induce (({v, w} : Set V)ᶜ)).edgeFinset.filter
        (fun y ↦ embVW.sym2Map y ∈ F.erase e)) ?_ ?_
    · intro F hF
      rw [Finset.mem_coe, Finset.mem_filter] at hF
      rw [mem_eFix_iff, isFLegal_iff] at hF
      rw [Finset.mem_coe, mem_eFix_iff, isFLegal_iff]
      refine ⟨Finset.filter_subset _ _, fun x ↦ ?_⟩
      let F' := (G.induce (({v, w} : Set V)ᶜ)).edgeFinset.filter
        (fun y ↦ embVW.sym2Map y ∈ F.erase e)
      have hsubF : F'.map embVW.sym2Map ⊆ F.erase e := fun z hz ↦ by
        rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩; exact (Finset.mem_filter.mp hy).2
      have hdeg_le : edgeDeg F' x ≤ edgeDeg (F.erase e) x.val := by
        have h1 : edgeDeg F' x = edgeDeg (F'.map embVW.sym2Map) x.val := by
          simpa [embVW] using (edgeDeg_map embVW F' x).symm
        rw [h1]; exact edgeDeg_mono hsubF x.val
      -- Compute degree of x in G.induce ({v, w}ᶜ)
      have hxv : x.val ≠ v := fun h ↦ x.prop (Or.inl h)
      have hxw : x.val ≠ w := fun h ↦ x.prop (Or.inr h)
      have hnot_adj_v : ¬G.Adj x.val v := by
        intro h
        have hcard1 : (G.neighborFinset v).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hv]
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
        have h1 : x.val = z := by
          have hm : x.val ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v _).mpr h.symm
          rwa [hz, Finset.mem_singleton] at hm
        have h2 : w = z := by
          have hm : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v _).mpr hvw
          rwa [hz, Finset.mem_singleton] at hm
        exact hxw (h1.trans h2.symm)
      have hdeg_ind : (G.induce (({v, w} : Set V)ᶜ)).degree x =
          if x.val = u then G.degree u - 1 else G.degree x.val := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        have hmap := SimpleGraph.map_neighborFinset_induce (G := G) (s := ({v, w} : Set V)ᶜ) x
        have hcard : ((G.induce (({v, w} : Set V)ᶜ)).neighborFinset x).card =
            (G.neighborFinset x.val ∩ ({v, w} : Set V)ᶜ.toFinset).card := by
          have hc := congrArg Finset.card hmap
          rw [Finset.card_map] at hc
          convert hc
        rw [hcard]
        split_ifs with hxu
        · have heq : G.neighborFinset x.val ∩ ({v, w} : Set V)ᶜ.toFinset =
              (G.neighborFinset x.val).erase w := by
            ext z; simp only [Finset.mem_inter, Set.mem_toFinset, Set.mem_compl_iff,
              Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Finset.mem_erase]
            constructor
            · rintro ⟨hz, _, hzw⟩; exact ⟨hzw, hz⟩
            · rintro ⟨hzw, hz⟩
              refine ⟨hz, fun hzv ↦ ?_, hzw⟩
              have hadj_z := (SimpleGraph.mem_neighborFinset G x.val z).mp hz
              rw [hzv] at hadj_z
              exact hnot_adj_v hadj_z
          rw [heq, hxu,
            Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u w).mpr hwu.symm)]
        · have hnot_adj_w : ¬G.Adj x.val w := by
            intro h
            have hm : x.val ∈ G.neighborFinset w :=
              (SimpleGraph.mem_neighborFinset G w _).mpr h.symm
            rw [hnbr_w, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2
            · exact hxv h1
            · exact hxu h2
          have heq : G.neighborFinset x.val ∩ ({v, w} : Set V)ᶜ.toFinset =
              G.neighborFinset x.val := by
            ext z; simp only [Finset.mem_inter, Set.mem_toFinset, Set.mem_compl_iff,
              Set.mem_insert_iff, Set.mem_singleton_iff, not_or, and_iff_left_iff_imp]
            intro hz
            have hxz := (SimpleGraph.mem_neighborFinset G x.val z).mp hz
            refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · rw [h] at hxz; exact hnot_adj_v hxz
            · rw [h] at hxz; exact hnot_adj_w hxz
          rw [heq, SimpleGraph.card_neighborFinset_eq_degree]
      rw [hdeg_ind]
      change 2 * edgeDeg F' x ≤ _
      split_ifs with hxu
      · have her := edgeDeg_erase_add_one hF.2 (Sym2.mem_mk_left u w)
        have hbd := hF.1.2 u
        rw [hxu] at hdeg_le
        omega
      · have hle' := edgeDeg_mono (Finset.erase_subset e F) x.val
        have hbd := hF.1.2 x.val
        omega
    · intro F₁ hF₁ F₂ hF₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hF₁ hF₂
      have hrec : ∀ F ∈ eFix G, e ∈ F →
          ((G.induce (({v, w} : Set V)ᶜ)).edgeFinset.filter
            (fun y ↦ embVW.sym2Map y ∈ F.erase e)).map embVW.sym2Map = F.erase e :=
        fun F hF heF ↦ by
        have hsub2 := subset_highDegEdges_two_of_mem_eFix hF
        have hdeg_w_le : edgeDeg F w ≤ 1 := by
          have := (isFLegal_iff.mp (mem_eFix_iff.mp hF)).2 w; omega
        ext z; simp only [Finset.mem_map, Finset.mem_filter]
        constructor
        · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
        · intro hz
          rcases Finset.mem_erase.mp hz with ⟨hze, hzF⟩
          have hz2 := mem_highDegEdges_iff.mp (hsub2 hzF)
          have hz_adj := SimpleGraph.mem_edgeFinset.mp hz2.1
          have hw_not_z : w ∉ z := fun hwz ↦ by
            have h2 : 2 ≤ edgeDeg F w := by
              have hpair : ({e, z} : Finset (Sym2 V)) ⊆ F.filter (w ∈ ·) := by
                intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rw [Finset.mem_filter]
                rcases ht with rfl | rfl
                · exact ⟨heF, Sym2.mem_mk_right u w⟩
                · exact ⟨hzF, hwz⟩
              rw [edgeDeg_eq_card_filter]
              exact (Finset.card_pair hze.symm).symm ▸ Finset.card_le_card hpair
            omega
          induction z using Sym2.ind with
          | _ a b =>
            have ha : a ∈ ({v, w} : Set V)ᶜ := by
              rintro (rfl | rfl)
              · have := hz2.2 a (Sym2.mem_mk_left a b); rw [hv] at this; omega
              · exact hw_not_z (Sym2.mem_mk_left a b)
            have hb : b ∈ ({v, w} : Set V)ᶜ := by
              rintro (rfl | rfl)
              · have := hz2.2 b (Sym2.mem_mk_right a b); rw [hv] at this; omega
              · exact hw_not_z (Sym2.mem_mk_right a b)
            refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨SimpleGraph.mem_edgeFinset.mpr hz_adj, hz⟩, rfl⟩
      have her_eq : F₁.erase e = F₂.erase e := by
        dsimp only at heq
        rw [← hrec F₁ hF₁.1 hF₁.2, ← hrec F₂ hF₂.1 hF₂.2, heq]
      rw [← Finset.insert_erase hF₁.2, ← Finset.insert_erase hF₂.2, her_eq]
  omega

/-- Helper: deleting a vertex `v` non-adjacent to a maximum-degree vertex `root` preserves
`maxDegree`. -/
theorem maxDegree_induce_compl_singleton_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v root : V}
    (hroot : G.degree root = G.maxDegree) (hne : root ≠ v) (hnadj : ¬G.Adj root v) :
    (G.induce ({v}ᶜ : Set V)).maxDegree = G.maxDegree := by
  classical
  have : Nonempty (↑({v}ᶜ : Set V)) := ⟨⟨root, hne⟩⟩
  have hle : (G.induce ({v}ᶜ : Set V)).maxDegree ≤ G.maxDegree := by
    obtain ⟨x, hx⟩ := (G.induce ({v}ᶜ : Set V)).exists_maximal_degree_vertex
    rw [hx, degree_induce_compl_singleton G v x]
    have := G.degree_le_maxDegree x.val
    split_ifs <;> omega
  have hge : G.maxDegree ≤ (G.induce ({v}ᶜ : Set V)).maxDegree := by
    have hdeg_r : (G.induce ({v}ᶜ : Set V)).degree ⟨root, hne⟩ = G.maxDegree := by
      rw [degree_induce_compl_singleton G v ⟨root, hne⟩]
      simp [hnadj, hroot]
    rw [← hdeg_r]
    exact (G.induce ({v}ᶜ : Set V)).degree_le_maxDegree ⟨root, hne⟩
  omega

/-- Helper: deleting `{v, w}` both non-adjacent to a maximum-degree vertex `root` preserves
`maxDegree`. -/
theorem maxDegree_induce_compl_pair_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w root : V}
    (hroot : G.degree root = G.maxDegree) (hnev : root ≠ v) (hnew : root ≠ w)
    (hnadjv : ¬G.Adj root v) (hnadjw : ¬G.Adj root w) :
    (G.induce (({v, w} : Set V)ᶜ)).maxDegree = G.maxDegree := by
  classical
  let r' : (↑(({v, w} : Set V)ᶜ) : Type _) := ⟨root, by rintro (rfl | rfl) <;> contradiction⟩
  have : Nonempty (↑(({v, w} : Set V)ᶜ)) := ⟨r'⟩
  have hle : (G.induce (({v, w} : Set V)ᶜ)).maxDegree ≤ G.maxDegree := by
    obtain ⟨x, hx⟩ := (G.induce (({v, w} : Set V)ᶜ)).exists_maximal_degree_vertex
    rw [hx]
    have hsub : (G.induce (({v, w} : Set V)ᶜ)).degree x ≤ G.degree x.val := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      have hmap := SimpleGraph.map_neighborFinset_induce (G := G) (s := ({v, w} : Set V)ᶜ) x
      have hc := congrArg Finset.card hmap
      rw [Finset.card_map] at hc
      have hle_inter : (G.neighborFinset x.val ∩ ({v, w} : Set V)ᶜ.toFinset).card ≤
          (G.neighborFinset x.val).card := Finset.card_le_card Finset.inter_subset_left
      omega
    exact hsub.trans (G.degree_le_maxDegree x.val)
  have hge : G.maxDegree ≤ (G.induce (({v, w} : Set V)ᶜ)).maxDegree := by
    have hdeg_r : (G.induce (({v, w} : Set V)ᶜ)).degree r' = G.maxDegree := by
      rw [← hroot, ← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      have hmap := SimpleGraph.map_neighborFinset_induce (G := G) (s := ({v, w} : Set V)ᶜ) r'
      have hc := congrArg Finset.card hmap
      rw [Finset.card_map] at hc
      have heq : G.neighborFinset root ∩ ({v, w} : Set V)ᶜ.toFinset = G.neighborFinset root := by
        ext z; simp only [Finset.mem_inter, Set.mem_toFinset, Set.mem_compl_iff,
          Set.mem_insert_iff, Set.mem_singleton_iff, not_or, and_iff_left_iff_imp]
        intro hz
        have hrz := (SimpleGraph.mem_neighborFinset G root z).mp hz
        exact ⟨fun h ↦ hnadjv (h ▸ hrz), fun h ↦ hnadjw (h ▸ hrz)⟩
      change ((G.induce (({v, w} : Set V)ᶜ)).neighborFinset r').card = (G.neighborFinset root).card
      rw [← heq]
      convert hc
    rw [← hdeg_r]
    exact (G.induce (({v, w} : Set V)ᶜ)).degree_le_maxDegree r'
  omega

/-- **Spider evaluation helper**: if every vertex of a tree `G` has distance at most `2` from `root`
and every vertex `x ≠ root` has degree at most `2`, then
$|E_{fix}(G)| = \mathrm{spiderBinomSum}(n - \deg(\mathrm{root}) - 1, \lfloor \deg(\mathrm{root}) /
2 \rfloor)$. -/
theorem card_eFix_eq_spiderBinomSum_of_dist_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (root : V)
    (hdist : ∀ x : V, G.dist root x ≤ 2)
    (hstar : ∀ x : V, x ≠ root → G.degree x ≤ 2) :
    (eFix G).card = spiderBinomSum (Fintype.card V - G.degree root - 1) (G.degree root / 2) := by
  classical
  rw [card_eFix_of_forall_ne_degree_le_two hT root hstar]
  let C : V → Finset V := armFinset G root
  have harm_card : ∀ u ∈ G.neighborFinset root, (C u).card = G.degree u := by
    intro u hu
    have hru := (SimpleGraph.mem_neighborFinset G root u).mp hu
    have hdeg_pos : 1 ≤ G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨root, (SimpleGraph.mem_neighborFinset G u root).mpr hru.symm⟩
    have hdeg_le2 : G.degree u ≤ 2 := hstar u hru.ne.symm
    have hCu_eq : C u = insert u ((G.neighborFinset u).erase root) := by
      ext x
      simp only [C, mem_armFinset_iff, Finset.mem_insert,
        Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · intro hr
        by_cases hxu : x = u
        · exact Or.inl hxu
        · right
          obtain ⟨p, hp⟩ := hr.exists_isPath
          let q : G.Walk u x := p.map ⟨id, fun h ↦ SimpleGraph.deleteEdges_le _ h⟩
          have hq : q.IsPath := hp.map Function.injective_id
          have hr_not : root ∉ q.support := fun hm ↦
            SimpleGraph.isBridge_iff.mp
              (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hru)
              (p.takeUntil root (by simpa [q] using hm)).reachable.symm
          have hrx : G.dist root x = q.length + 1 := by
            have hpath : (Walk.cons hru q : G.Walk root x).IsPath := hq.cons hr_not
            obtain ⟨q', hq', hq'len⟩ := (hT.connected root x).exists_path_of_dist
            have hsub := hT.isAcyclic.subsingleton_path root x
            have heq : q' = Walk.cons hru q := congrArg Subtype.val
              (Subsingleton.elim ⟨q', hq'⟩ ⟨Walk.cons hru q, hpath⟩)
            rw [← hq'len, heq, Walk.length_cons]
          have hlen1 : q.length = 1 := by
            have hle2 := hdist x
            have hpos : 0 < q.length := by
              cases q with | nil => exact False.elim (hxu rfl) | cons _ _ => simp
            omega
          exact (fun (w : G.Walk u x) (hwlen : w.length = 1) (hwr : root ∉ w.support) ↦ by
            match w, hwlen, hwr with
            | .nil, hwlen, _ => exact False.elim (by rw [Walk.length_nil] at hwlen; omega)
            | .cons huy .nil, _, hwr =>
              refine ⟨fun h ↦ hwr ?_, huy⟩
              rw [← h]; exact Walk.end_mem_support _
            | .cons _ (.cons _ _), hwlen, _ =>
              exact False.elim (by rw [Walk.length_cons, Walk.length_cons] at hwlen; omega))
            q hlen1 hr_not
      · rintro (rfl | ⟨hxr, hux⟩)
        · exact Reachable.rfl
        · refine Adj.reachable ?_
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨hux, fun heq ↦ ?_⟩
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hru.ne.symm h1
          · exact hxr h2
    rw [hCu_eq, Finset.card_insert_of_notMem (by simp),
      Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u root).mpr hru.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
    omega
  let N := G.neighborFinset root
  let B := N.filter (fun u ↦ G.degree u = 2)
  have hcardB : B.card = Fintype.card V - G.degree root - 1 := by
    have hcover : (N.biUnion C).card = Fintype.card V - 1 := by
      have hdisj_r : root ∉ N.biUnion C := by
        intro hm; rcases Finset.mem_biUnion.mp hm with ⟨u, hu, hr⟩
        have hru := (SimpleGraph.mem_neighborFinset G root u).mp hu
        exact SimpleGraph.isBridge_iff.mp
          (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hru)
          (mem_armFinset_iff.mp hr).symm
      have huniv : insert root (N.biUnion C) = Finset.univ := by
        ext x; simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, iff_true]
        by_cases hxr : x = root
        · exact Or.inl hxr
        · right
          obtain ⟨p, hp⟩ := hT.connected.exists_isPath root x
          cases p with
          | nil => exact False.elim (hxr rfl)
          | @cons _ u _ hru q =>
            refine ⟨u, (SimpleGraph.mem_neighborFinset G root u).mpr hru,
              mem_armFinset_iff.mpr ?_⟩
            have hr_not : root ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
            refine ⟨q.transfer (G.deleteEdges {s(root, u)}) fun e he ↦ ?_⟩
            have heG := q.edges_subset_edgeSet he
            induction e using Sym2.ind with
            | _ a b =>
              rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj]
              refine ⟨heG, fun heq ↦ ?_⟩
              have hr_in : root ∈ s(a, b) := by
                rw [Set.mem_singleton_iff.mp heq]; exact Sym2.mem_mk_left root u
              rcases Sym2.mem_iff.mp hr_in with rfl | rfl
              · exact hr_not (q.fst_mem_support_of_mem_edges he)
              · exact hr_not (q.snd_mem_support_of_mem_edges he)
      have hc := congrArg Finset.card huniv
      rw [Finset.card_insert_of_notMem hdisj_r, Finset.card_univ] at hc
      omega
    have hpw : Set.PairwiseDisjoint (↑N : Set V) C := by
      intro u₁ hu₁ u₂ hu₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      have hru₁ := (SimpleGraph.mem_neighborFinset G root u₁).mp hu₁
      have hru₂ := (SimpleGraph.mem_neighborFinset G root u₂).mp hu₂
      obtain ⟨p₁, hp₁⟩ := (mem_armFinset_iff.mp hx₁).exists_isPath
      obtain ⟨p₂, hp₂⟩ := (mem_armFinset_iff.mp hx₂).exists_isPath
      let q₁ : G.Walk u₁ x := p₁.map ⟨id, fun h ↦ SimpleGraph.deleteEdges_le _ h⟩
      let q₂ : G.Walk u₂ x := p₂.map ⟨id, fun h ↦ SimpleGraph.deleteEdges_le _ h⟩
      have hr₁ : root ∉ q₁.support := fun hm ↦ SimpleGraph.isBridge_iff.mp
        (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hru₁)
        (p₁.takeUntil root (by simpa [q₁] using hm)).reachable.symm
      have hr₂ : root ∉ q₂.support := fun hm ↦ SimpleGraph.isBridge_iff.mp
        (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hru₂)
        (p₂.takeUntil root (by simpa [q₂] using hm)).reachable.symm
      have hsub := hT.isAcyclic.subsingleton_path root x
      have heq : (Walk.cons hru₁ q₁ : G.Walk root x) = Walk.cons hru₂ q₂ :=
        congrArg Subtype.val (Subsingleton.elim
          (⟨_, (hp₁.map Function.injective_id).cons hr₁⟩ : G.Path root x)
          (⟨_, (hp₂.map Function.injective_id).cons hr₂⟩ : G.Path root x))
      have hs := congrArg Walk.snd heq; simp only [Walk.snd_cons] at hs; exact hne hs
    rw [Finset.card_biUnion hpw] at hcover
    have hsum : ∑ u ∈ N, (C u).card = N.card + B.card := by
      rw [Finset.sum_congr rfl fun u hu ↦ harm_card u hu]
      have hsplit := Finset.sum_filter_add_sum_filter_not N
        (fun u ↦ G.degree u = 2) (fun u ↦ G.degree u)
      have h1 : ∑ u ∈ B, G.degree u = 2 * B.card := by
        rw [Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2, Finset.sum_const,
          smul_eq_mul, mul_comm]
      have h2 : ∑ u ∈ N.filter (fun u ↦ ¬G.degree u = 2), G.degree u =
          (N.filter (fun u ↦ ¬G.degree u = 2)).card := by
        rw [Finset.sum_congr rfl fun u hu ↦ ?_, Finset.sum_const, smul_eq_mul, mul_one]
        rcases Finset.mem_filter.mp hu with ⟨huN, hne2⟩
        have hru := (SimpleGraph.mem_neighborFinset G root u).mp huN
        have hle := hstar u hru.ne.symm
        have hpos : 1 ≤ G.degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨root, (SimpleGraph.mem_neighborFinset G u root).mpr hru.symm⟩
        omega
      have hcards := Finset.card_filter_add_card_filter_not (s := N) (p := fun u ↦ G.degree u = 2)
      change ∑ u ∈ N, G.degree u = N.card + B.card
      dsimp only [B] at h1 ⊢
      omega
    have hNcard : N.card = G.degree root := SimpleGraph.card_neighborFinset_eq_degree G root
    omega
  -- Only subsets S ⊆ B contribute (each contributing 1)
  have hsum_eq' : ∑ S ∈ N.powerset.filter (fun S ↦ 2 * S.card ≤ G.degree root),
        (∏ u ∈ S, Nat.fib ((C u).card - 1)) * (∏ u ∈ N \ S, Nat.fib (C u).card) =
      ∑ S ∈ B.powerset.filter (fun S ↦ S.card ≤ G.degree root / 2), 1 := by
    have h1 : ∑ S ∈ B.powerset.filter (fun S ↦ S.card ≤ G.degree root / 2),
          (∏ u ∈ S, Nat.fib ((C u).card - 1)) * (∏ u ∈ N \ S, Nat.fib (C u).card) =
        ∑ S ∈ N.powerset.filter (fun S ↦ 2 * S.card ≤ G.degree root),
          (∏ u ∈ S, Nat.fib ((C u).card - 1)) * (∏ u ∈ N \ S, Nat.fib (C u).card) := by
      refine Finset.sum_subset ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
        exact ⟨hS.1.trans (Finset.filter_subset _ _), by omega⟩
      · intro S hS hnot
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS hnot
        have hnotB : ¬S ⊆ B := fun hsub ↦ hnot ⟨hsub, by omega⟩
        rw [Finset.not_subset] at hnotB
        obtain ⟨u, huS, hu_notB⟩ := hnotB
        have huN : u ∈ N := hS.1 huS
        have hru := (SimpleGraph.mem_neighborFinset G root u).mp huN
        have hdeg1 : G.degree u = 1 := by
          have hle := hstar u hru.ne.symm
          have hne2 : G.degree u ≠ 2 := fun h2 ↦ hu_notB (Finset.mem_filter.mpr ⟨huN, h2⟩)
          have hpos : 1 ≤ G.degree u := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨root, (SimpleGraph.mem_neighborFinset G u root).mpr hru.symm⟩
          omega
        have hzero : Nat.fib ((C u).card - 1) = 0 := by rw [harm_card u huN, hdeg1]; rfl
        rw [Finset.prod_eq_zero huS hzero, zero_mul]
    rw [← h1]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hSB : S ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hp1 : ∏ u ∈ S, Nat.fib ((C u).card - 1) = 1 := Finset.prod_eq_one fun u hu ↦ by
      have huB := Finset.mem_filter.mp (hSB hu)
      rw [harm_card u huB.1, huB.2]; rfl
    have hp2 : ∏ u ∈ N \ S, Nat.fib (C u).card = 1 := Finset.prod_eq_one fun u hu ↦ by
      have huN := Finset.sdiff_subset hu
      have hru := (SimpleGraph.mem_neighborFinset G root u).mp huN
      have hle := hstar u hru.ne.symm
      have hpos : 1 ≤ G.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨root, (SimpleGraph.mem_neighborFinset G u root).mpr hru.symm⟩
      rw [harm_card u huN]
      have : G.degree u = 1 ∨ G.degree u = 2 := by omega
      rcases this with h | h <;> rw [h] <;> rfl
    rw [hp1, hp2, one_mul]
  rw [hsum_eq']
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := B.powerset.filter (fun S ↦ S.card ≤ G.degree root / 2))
    (t := Finset.range (G.degree root / 2 + 1)) (g := Finset.card)
    (fun S hS ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hS).2; omega))
    (f := fun _ ↦ (1 : ℕ))
  rw [← hfib, spiderBinomSum_eq_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hpc : (B.powerset.filter (fun S ↦ S.card ≤ G.degree root / 2)).filter
      (fun S ↦ S.card = i) = B.powersetCard i := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, _⟩, rfl⟩; exact ⟨hsub, rfl⟩
    · rintro ⟨hsub, rfl⟩; exact ⟨⟨hsub, by omega⟩, rfl⟩
  rw [hpc, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powersetCard, hcardB]

/-- Strengthened version of `exists_deepest_leaf_and_parent` also exporting that `v` achieves
maximum distance from `root` among all vertices of `G`. -/
theorem exists_max_dist_leaf_and_parent {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    (root : V) (hnt : ∃ x : V, 2 ≤ G.dist root x) :
    ∃ v w : V, G.Adj v w ∧ G.degree v = 1 ∧ w ≠ root ∧
      G.dist root w + 1 = G.dist root v ∧
      (∀ x : V, G.dist root x ≤ G.dist root v) ∧
      (∀ z : V, G.Adj w z → G.dist root z = G.dist root w + 1 → G.degree z = 1) := by
  classical
  have hne : (Finset.univ : Finset V).Nonempty := ⟨root, Finset.mem_univ _⟩
  obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ (fun x ↦ G.dist root x) hne
  obtain ⟨x₀, hx₀⟩ := hnt
  have hdv_ge2 : 2 ≤ G.dist root v := hx₀.trans (hv_max x₀ (Finset.mem_univ _))
  have hvr : v ≠ root := by intro h; subst h; simp at hdv_ge2
  obtain ⟨w, ⟨hvw, hdw⟩, _⟩ := exists_unique_parent_of_ne_root hT root v hvr
  have hwr : w ≠ root := by intro h; subst h; simp at hdw; omega
  have hleaf_of_max : ∀ z : V, G.dist root z = G.dist root v → G.degree z = 1 := by
    intro z hz
    have hzr : z ≠ root := by intro h; subst h; simp at hz; omega
    obtain ⟨pz, ⟨hzp, _⟩, hpz_uniq⟩ := exists_unique_parent_of_ne_root hT root z hzr
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset z = {pz} := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · intro hzy
        rcases hT.dist_eq_dist_add_one_of_adj root hzy with h1 | h2
        · exact hpz_uniq y ⟨hzy, h1.symm⟩
        · have hle := hv_max y (Finset.mem_univ _); omega
      · rintro rfl; exact hzp
    rw [hnf, Finset.card_singleton]
  exact ⟨v, w, hvw, hleaf_of_max v rfl, hwr, hdw, fun x ↦ hv_max x (Finset.mem_univ _),
    fun z _ hdz ↦ hleaf_of_max z (by omega)⟩

/-- Helper: in a tree `G` with a leaf `v` adjacent to a degree-2 vertex `w`, deleting `{v, w}`
still yields a tree `G.induce ({v, w}ᶜ)`. -/
theorem isTree_induce_compl_pair {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    {v w : V} (hvw : G.Adj v w) (hv : G.degree v = 1) (hw : G.degree w = 2) :
    (G.induce (({v, w} : Set V)ᶜ)).IsTree := by
  classical
  have hTv : (G.induce ({v}ᶜ : Set V)).IsTree := isTree_induce_compl_singleton hT hv
  let w' : ({v}ᶜ : Set V) := ⟨w, hvw.ne.symm⟩
  have hdw' : (G.induce ({v}ᶜ : Set V)).degree w' = 1 := by
    rw [degree_induce_compl_singleton G v w']
    simp [w', hvw.symm, hw]
  have hTw' : ((G.induce ({v}ᶜ : Set V)).induce ({w'}ᶜ : Set ({v}ᶜ : Set V))).IsTree :=
    isTree_induce_compl_singleton hTv hdw'
  let e : (G.induce ({v}ᶜ : Set V)).induce ({w'}ᶜ : Set ({v}ᶜ : Set V)) ≃g
      G.induce (({v, w} : Set V)ᶜ) :=
    { toFun := fun x ↦ ⟨x.val.val, by
        rintro (h1 | h2)
        · exact x.val.prop h1
        · exact x.prop (Subtype.ext h2)⟩
      invFun := fun y ↦ ⟨⟨y.val, fun h ↦ y.prop (Or.inl h)⟩, fun h ↦
        y.prop (Or.inr (congrArg Subtype.val h))⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨e.connected_iff.mp hTw'.connected, e.isAcyclic_iff.mp hTw'.isAcyclic⟩

/-- Helper: in a tree `G`, if vertex `w ≠ root` has `deg w ≥ 3` and every child of `w` (away
from `root`) is a leaf, then `n_i(w) < n_l(w)`. -/
theorem card_inner_lt_card_leaf_of_children_leaves {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) {root w : V}
    (hwr : w ≠ root) (hdw : 3 ≤ G.degree w)
    (hchild : ∀ z : V, G.Adj w z → G.dist root z = G.dist root w + 1 → G.degree z = 1) :
    ((G.neighborFinset w).filter (IsInner G)).card <
      ((G.neighborFinset w).filter (IsLeaf G)).card := by
  classical
  obtain ⟨p, ⟨hwp, hdp⟩, hp_uniq⟩ := exists_unique_parent_of_ne_root hT root w hwr
  have hsub_i : (G.neighborFinset w).filter (IsInner G) ⊆ {p} := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hz_nbr, hz_in⟩
    rw [Finset.mem_singleton]
    have hwz := (SimpleGraph.mem_neighborFinset G w z).mp hz_nbr
    rcases hT.dist_eq_dist_add_one_of_adj root hwz with h1 | h2
    · exact hp_uniq z ⟨hwz, h1.symm⟩
    · have h1 := hchild z hwz h2
      have h2' := isInner_iff.mp hz_in
      omega
  have hni_le : ((G.neighborFinset w).filter (IsInner G)).card ≤ 1 :=
    (Finset.card_le_card hsub_i).trans (by simp)
  have hpart : ((G.neighborFinset w).filter (IsInner G)).card +
      ((G.neighborFinset w).filter (IsLeaf G)).card = G.degree w := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hdisj : Disjoint ((G.neighborFinset w).filter (IsInner G))
        ((G.neighborFinset w).filter (IsLeaf G)) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [Finset.mem_filter, isInner_iff, isLeaf_iff] at h1 h2; omega
    have hunion : (G.neighborFinset w).filter (IsInner G) ∪
        (G.neighborFinset w).filter (IsLeaf G) = G.neighborFinset w := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter, isInner_iff, isLeaf_iff]
      constructor
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
      · intro hz
        have h1 : 1 ≤ G.degree z := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G z w).mpr
            ((SimpleGraph.mem_neighborFinset G w z).mp hz).symm⟩
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · exact Or.inr ⟨hz, h.symm⟩
        · exact Or.inl ⟨hz, h⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

/-- **Lemma `lem:count_fix`** (`main.tex:790-793`): For any finite tree $T$ with $n$ nodes and
maximum degree $\Delta$, $|E_{fix}(T)| \le \mathbb{F}_{n - \lceil \Delta / 2 \rceil}$. -/
theorem lem_count_fix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) :
    (eFix G).card ≤ Nat.fib (Fintype.card V - (G.maxDegree + 1) / 2) := by
  classical
  suffices ∀ n : ℕ, ∀ {W : Type _} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj], H.IsTree → Fintype.card W = n →
      (eFix H).card ≤ Nat.fib (n - (H.maxDegree + 1) / 2) from
    this (Fintype.card V) G hT rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ H _ hH hcard
    have : Nonempty W := hH.connected.nonempty
    by_cases hD2 : H.maxDegree ≤ 2
    · obtain ⟨e⟩ := hH.nonempty_iso_pathGraph_of_degree_le_two
        (fun x ↦ (H.degree_le_maxDegree x).trans hD2)
      rw [Iso.card_eFix_eq e, hcard]
      by_cases hn2 : n < 2
      · have hn1 : n = 1 := by
          have : 0 < Fintype.card W := Fintype.card_pos_iff.mpr hH.connected.nonempty
          omega
        subst hn1
        have hD0 : H.maxDegree = 0 := by
          obtain ⟨v, hv⟩ := H.exists_maximal_degree_vertex
          have := H.degree_lt_card_verts v; omega
        rw [hD0]
        have hsub : eFix (pathGraph 1) = {∅} := by
          ext F; simp only [mem_eFix_iff, isFLegal_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨hsub, _⟩
            rw [Finset.eq_empty_iff_forall_notMem]
            intro e he
            have := SimpleGraph.mem_edgeFinset.mp (hsub he)
            induction e using Sym2.ind with
            | _ a b => exact (pathGraph 1).loopless.irrefl a (Subsingleton.elim b a ▸ this)
          · rintro rfl; exact ⟨Finset.empty_subset _, fun v ↦ by simp⟩
        rw [hsub, Finset.card_singleton]; decide
      · rw [cor_path (by omega)]
        exact Nat.fib_mono (by omega)
    · obtain ⟨root, hroot'⟩ := H.exists_maximal_degree_vertex
      have hroot : H.degree root = H.maxDegree := hroot'.symm
      have hD3 : 3 ≤ H.maxDegree := by omega
      have hcard_ge : H.maxDegree + 1 ≤ n := by
        have := H.degree_lt_card_verts root; omega
      by_cases hdeep : ∃ x : W, 3 ≤ H.dist root x
      · obtain ⟨x₀, hx₀⟩ := hdeep
        obtain ⟨v, w, hvw, hv1, hwr, hdw, hv_max, hchild⟩ :=
          exists_max_dist_leaf_and_parent hH root ⟨x₀, by omega⟩
        have hdv3 : 3 ≤ H.dist root v := hx₀.trans (hv_max x₀)
        have hdw2 : 2 ≤ H.dist root w := by omega
        have hrv_ne : root ≠ v := fun h ↦ by subst h; simp at hdv3
        have hrw_ne : root ≠ w := hwr.symm
        have hrv_nadj : ¬H.Adj root v := fun h ↦ by
          have := SimpleGraph.dist_eq_one_iff_adj.mpr h; omega
        have hrw_nadj : ¬H.Adj root w := fun h ↦ by
          have := SimpleGraph.dist_eq_one_iff_adj.mpr h; omega
        have hcard_Tv : Fintype.card ({v}ᶜ : Set W) = n - 1 := by
          have h1 : Fintype.card ({v}ᶜ : Set W) = (Finset.univ.erase v).card := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr
              ⟨fun x ↦ ⟨x.val, Finset.mem_erase.mpr ⟨x.prop, Finset.mem_univ _⟩⟩,
               fun x ↦ ⟨x.val, (Finset.mem_erase.mp x.prop).1⟩,
               fun _ ↦ rfl, fun _ ↦ rfl⟩
          rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
        have hD_Tv : (H.induce ({v}ᶜ : Set W)).maxDegree = H.maxDegree :=
          maxDegree_induce_compl_singleton_eq hroot hrv_ne hrv_nadj
        have hTv_tree : (H.induce ({v}ᶜ : Set W)).IsTree := isTree_induce_compl_singleton hH hv1
        by_cases hdw3 : 3 ≤ H.degree w
        · have hgt := card_inner_lt_card_leaf_of_children_leaves hH hwr hdw3 hchild
          rw [lem_rem hvw hv1 hgt]
          have hih := ih (n - 1) (by omega) (H.induce ({v}ᶜ : Set W)) hTv_tree hcard_Tv
          rw [hD_Tv] at hih
          exact hih.trans (Nat.fib_mono (by omega))
        · have hdw_eq2 : H.degree w = 2 := by
            obtain ⟨p, ⟨hwp, hdp⟩, _⟩ := exists_unique_parent_of_ne_root hH root w hwr
            have hvp : v ≠ p := fun h ↦ by rw [h] at hdw; omega
            have h2 : 2 ≤ H.degree w := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              have hsub : ({v, p} : Finset W) ⊆ H.neighborFinset w := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rw [SimpleGraph.mem_neighborFinset]
                rcases hz with rfl | rfl
                · exact hvw.symm
                · exact hwp
              exact (Finset.card_pair hvp).symm ▸ Finset.card_le_card hsub
            omega
          obtain ⟨u, ⟨hwu, hdu⟩, _⟩ := exists_unique_parent_of_ne_root hH root w hwr
          have hvu : v ≠ u := fun h ↦ by rw [h] at hdw; omega
          have h3p := lem_3path hvw hwu hvu hv1 hdw_eq2
          have hTw_tree : (H.induce (({v, w} : Set W)ᶜ)).IsTree :=
            isTree_induce_compl_pair hH hvw hv1 hdw_eq2
          have hcard_Tw : Fintype.card (↑(({v, w} : Set W)ᶜ)) = n - 2 := by
            have h1 : Fintype.card (↑(({v, w} : Set W)ᶜ)) = (Finset.univ \ {v, w}).card := by
              rw [← Fintype.card_coe]
              exact Fintype.card_congr
                ⟨fun x ↦ ⟨x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ by
                    rcases Finset.mem_insert.mp hm with h | h
                    · exact x.prop (Or.inl h)
                    · exact x.prop (Or.inr (Finset.mem_singleton.mp h))⟩⟩,
                 fun x ↦ ⟨x.val, fun hm ↦ (Finset.mem_sdiff.mp x.prop).2 (by
                    rcases hm with h | h
                    · exact Finset.mem_insert.mpr (Or.inl h)
                    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))⟩,
                 fun _ ↦ rfl, fun _ ↦ rfl⟩
            rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Finset.card_pair hvw.ne, hcard]
          have hD_Tw : (H.induce (({v, w} : Set W)ᶜ)).maxDegree = H.maxDegree :=
            maxDegree_induce_compl_pair_eq hroot hrv_ne hrw_ne hrv_nadj hrw_nadj
          have hih1 := ih (n - 1) (by omega) (H.induce ({v}ᶜ : Set W)) hTv_tree hcard_Tv
          have hih2 := ih (n - 2) (by omega) (H.induce (({v, w} : Set W)ᶜ)) hTw_tree hcard_Tw
          rw [hD_Tv] at hih1
          rw [hD_Tw] at hih2
          -- Show n ≥ H.maxDegree + 3 (root, its Δ neighbors, plus w and v)
          have hn_ge3 : H.maxDegree + 3 ≤ n := by
            let S : Finset W := insert root (insert w (insert v (H.neighborFinset root)))
            have hcardS : S.card = H.maxDegree + 3 := by
              have hv_not : v ∉ H.neighborFinset root := fun hm ↦
                hrv_nadj ((SimpleGraph.mem_neighborFinset H root v).mp hm)
              have hw_not : w ∉ insert v (H.neighborFinset root) := by
                simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or]
                exact ⟨hvw.ne.symm, hrw_nadj⟩
              have hr_not : root ∉ insert w (insert v (H.neighborFinset root)) := by
                simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or]
                exact ⟨hrw_ne, hrv_ne, H.loopless.irrefl root⟩
              rw [Finset.card_insert_of_notMem hr_not, Finset.card_insert_of_notMem hw_not,
                Finset.card_insert_of_notMem hv_not,
                SimpleGraph.card_neighborFinset_eq_degree, hroot]
            have hle : S.card ≤ Fintype.card W := Finset.card_le_univ S
            omega
          have hfib_sum : Nat.fib (n - 1 - (H.maxDegree + 1) / 2) +
              Nat.fib (n - 2 - (H.maxDegree + 1) / 2) =
              Nat.fib (n - (H.maxDegree + 1) / 2) := by
            let m := n - 2 - (H.maxDegree + 1) / 2
            have hm1 : n - 1 - (H.maxDegree + 1) / 2 = m + 1 := by omega
            have hm2 : n - (H.maxDegree + 1) / 2 = m + 2 := by omega
            rw [hm1, hm2, Nat.fib_add_two, add_comm]
          omega
      · push Not at hdeep
        have hdist2 : ∀ x : W, H.dist root x ≤ 2 := fun x ↦ by have := hdeep x; omega
        by_cases hex3 : ∃ z : W, z ≠ root ∧ 3 ≤ H.degree z
        · obtain ⟨z, hzr, hdz3⟩ := hex3
          have hdz_eq1 : H.dist root z = 1 := by
            have hpos : 1 ≤ H.dist root z := by
              by_contra h0
              have := SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp
                (by omega : H.dist root z = 0)
              rcases this with h | h
              · exact hzr h.symm
              · exact h (hH.connected root z)
            have hne2 : H.dist root z ≠ 2 := by
              intro hd2
              obtain ⟨p, ⟨hzp, _⟩, hp_uniq⟩ := exists_unique_parent_of_ne_root hH root z hzr
              have hnf : H.neighborFinset z = {p} := by
                ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
                constructor
                · intro hzy
                  rcases hH.dist_eq_dist_add_one_of_adj root hzy with h1 | h2
                  · exact hp_uniq y ⟨hzy, h1.symm⟩
                  · have := hdist2 y; omega
                · rintro rfl; exact hzp
              have : H.degree z = 1 := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
              omega
            have := hdist2 z; omega
          have hchild_z : ∀ y : W, H.Adj z y → H.dist root y = H.dist root z + 1 →
              H.degree y = 1 := by
            intro y hzy hdy
            have hyr : y ≠ root := fun h ↦ by subst h; simp at hdy
            obtain ⟨py, ⟨hyp, _⟩, hpy_uniq⟩ := exists_unique_parent_of_ne_root hH root y hyr
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            have hnf : H.neighborFinset y = {py} := by
              ext t; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
              constructor
              · intro hyt
                rcases hH.dist_eq_dist_add_one_of_adj root hyt with h1 | h2
                · exact hpy_uniq t ⟨hyt, h1.symm⟩
                · have := hdist2 t; omega
              · rintro rfl; exact hyp
            rw [hnf, Finset.card_singleton]
          have hgt := card_inner_lt_card_leaf_of_children_leaves hH hzr hdz3 hchild_z
          have hrz : H.Adj root z := SimpleGraph.dist_eq_one_iff_adj.mp hdz_eq1
          obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp (by omega :
            0 < ((H.neighborFinset z).filter (IsLeaf H)).card)
          rcases Finset.mem_filter.mp hv_mem with ⟨hv_nbr, hv_leaf⟩
          have hzv : H.Adj z v := (SimpleGraph.mem_neighborFinset H z v).mp hv_nbr
          have hv1 : H.degree v = 1 := isLeaf_iff.mp hv_leaf
          have hvr : v ≠ root := fun h ↦ by subst h; omega
          have hdv2 : H.dist root v = 2 := by
            rcases hH.dist_eq_dist_add_one_of_adj root hzv with h1 | h2
            · exfalso
              have h0 : H.dist root v = 0 := by omega
              rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with h | h
              · exact hvr h.symm
              · exact h (hH.connected root v)
            · omega
          have hrv_nadj : ¬H.Adj root v := fun h ↦ by
            have := SimpleGraph.dist_eq_one_iff_adj.mpr h; omega
          rw [lem_rem hzv.symm hv1 hgt]
          have hcard_Tv : Fintype.card ({v}ᶜ : Set W) = n - 1 := by
            have h1 : Fintype.card ({v}ᶜ : Set W) = (Finset.univ.erase v).card := by
              rw [← Fintype.card_coe]
              exact Fintype.card_congr
                ⟨fun x ↦ ⟨x.val, Finset.mem_erase.mpr ⟨x.prop, Finset.mem_univ _⟩⟩,
                 fun x ↦ ⟨x.val, (Finset.mem_erase.mp x.prop).1⟩,
                 fun _ ↦ rfl, fun _ ↦ rfl⟩
            rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
          have hD_Tv : (H.induce ({v}ᶜ : Set W)).maxDegree = H.maxDegree :=
            maxDegree_induce_compl_singleton_eq hroot hvr.symm hrv_nadj
          have hih := ih (n - 1) (by omega) (H.induce ({v}ᶜ : Set W))
            (isTree_induce_compl_singleton hH hv1) hcard_Tv
          rw [hD_Tv] at hih
          exact hih.trans (Nat.fib_mono (by omega))
        · push Not at hex3
          have hstar : ∀ z : W, z ≠ root → H.degree z ≤ 2 := fun z hzr ↦ by
            have := hex3 z hzr; omega
          rw [card_eFix_eq_spiderBinomSum_of_dist_le_two hH root hdist2 hstar, hcard, hroot]
          have hle := spiderBinomSum_le_fib (n - H.maxDegree - 1) (H.maxDegree / 2)
          have hidx : H.maxDegree / 2 + (n - H.maxDegree - 1) + 1 = n - (H.maxDegree + 1) / 2 := by
            omega
          rwa [hidx] at hle


end Papers.arxiv_2312_13769
