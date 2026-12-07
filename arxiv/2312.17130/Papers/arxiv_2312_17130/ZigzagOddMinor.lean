module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Steiner, "Hadwiger’s conjecture and
   topological bounds", arXiv:2312.17130 (v2), https://arxiv.org/abs/2312.17130, DOI:
   https://doi.org/10.1016/j.ejc.2024.104033. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.OddHadwiger
public import PaperLib.Combinatorics.GraphMinor.OddMinor
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2312_17130.BipartiteDecomp
public import Papers.arxiv_2312_17130.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Odd Clique Minors from the Zig-Zag Number

This module formalizes the main zig-zag odd-minor theorem and the affirmative solution to the
Simonyi–Zsbán problem from Sections 1 and 2 of Raphael Steiner, *"Hadwiger's conjecture and
topological bounds"* (`arXiv:2312.17130v2`):

1. **Odd clique minors from the zig-zag number (`hasOddCliqueMinor_of_le_zigZagNumber`)**: for
   every positive integer `1 ≤ t`, every finite simple graph `G` with `(t : ℕ∞) ≤ zigZagNumber G`
   contains $K_{\lfloor t / 2 \rfloor + 1}$ as an odd minor, proved by combining the connected
   bipartite decomposition (`exists_bipartite_connected_partition`) and the monochromatic
   inter-part edge principle (`exists_mono_adj_between_bipartite_parts`) across the two matching
   cases (`|M| < m` and `|M| = m` for `m = t / 2`).
2. **Affirmative resolution of the Simonyi–Zsbán problem (`simonyi_zsban_problem_one`)**: there
   exists an absolute constant `c > 0` (specifically `c = 1 / 2`) such that every finite simple
   graph `G` with `(t : ℕ∞) ≤ zigZagNumber G` contains an odd clique minor $K_k$ on `c * t ≤ k`
   vertices.
3. **Concrete $K_4$ witnesses (`zigZagNumber_completeGraph_fin4`,
   `zigZagNumber_completeGraph_fin4_le`, `exists_isZigzag_four_completeGraph_fin4`,
   `hasOddCliqueMinor_three_completeGraph_fin4`)**: $\mathrm{zig}(K_4) = 4$ and $K_4$ contains
   $K_3$ as an odd minor (matching $\lfloor 4 / 2 \rfloor + 1 = 3$).

Gerards and Seymour's Odd Hadwiger Conjecture and its implication to Hadwiger's
conjecture are formalized canonically by `SimpleGraph.OddHadwigerConjecture`,
`SimpleGraph.oddHadwigerConjecture_iff_ge_one`, and
`SimpleGraph.OddHadwigerConjecture.hadwigerConjecture` in
`PaperLib.Combinatorics.GraphMinor.OddHadwiger`, while the odd $K_k$-expansion characterization
is formalized canonically by `SimpleGraph.IsOddCliqueExpansion` and
`SimpleGraph.hasOddCliqueMinor_iff_exists_isOddCliqueExpansion` in
`PaperLib.Combinatorics.GraphMinor.OddMinor`.

## Main declarations

* `hasOddCliqueMinor_of_le_zigZagNumber`.
* `simonyi_zsban_problem_one`.
* `zigZagNumber_completeGraph_fin4`, `zigZagNumber_completeGraph_fin4_le`,
  `exists_isZigzag_four_completeGraph_fin4`, `hasOddCliqueMinor_three_completeGraph_fin4`.

## Source correspondence

Corresponds to `main.tex`:

* `\label{con:odd}` — canonically formalized by `SimpleGraph.OddHadwigerConjecture`,
  `SimpleGraph.oddHadwigerConjecture_iff_ge_one`, and
  `SimpleGraph.OddHadwigerConjecture.hadwigerConjecture` in
  `PaperLib.Combinatorics.GraphMinor.OddHadwiger`.
* Problem 1 (`main.tex:143-145`) — `simonyi_zsban_problem_one`.
* `\label{thm:main}` (`main.tex:149-151`, `198-219`) — `hasOddCliqueMinor_of_le_zigZagNumber`.
* Odd $K_k$-expansion observation (`main.tex:188-194`) — canonically formalized by
  `SimpleGraph.IsOddCliqueExpansion` and
  `SimpleGraph.hasOddCliqueMinor_iff_exists_isOddCliqueExpansion` in
  `PaperLib.Combinatorics.GraphMinor.OddMinor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_17130

open SimpleGraph Finset

/-! ### 1. Matching Extension and Cut-Subgraph Connectivity Helpers -/

section MatchingAndCutHelpers

private lemma extend_partial_perm {m : ℕ} (S : Finset (Fin m)) (f : Fin m → Fin m)
    (hf : Set.InjOn f S) :
    ∃ σ : Fin m ≃ Fin m, ∀ a ∈ S, σ a = f a := by
  classical
  have hcard : Fintype.card ↑(Finset.univ \ S) = Fintype.card ↑(Finset.univ \ S.image f) := by
    simp only [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, Finset.card_image_of_injOn hf]
  let e : ↑(Finset.univ \ S) ≃ ↑(Finset.univ \ S.image f) := Fintype.equivOfCardEq hcard
  let g : Fin m → Fin m := fun a ↦
    if ha : a ∈ S then f a
    else (e ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).1
  have hginj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha hb hb
    · exact hf ha hb hab
    · exfalso
      have hmem : (e ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩).1 ∈
          Finset.univ \ S.image f := (e _).2
      rw [← hab] at hmem
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem f ha)
    · exfalso
      have hmem : (e ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).1 ∈
          Finset.univ \ S.image f := (e _).2
      rw [hab] at hmem
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem f hb)
    · exact congrArg Subtype.val (e.injective (Subtype.ext hab))
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, rfl⟩),
    fun a ha ↦ by simp [g, ha]⟩

private lemma order_subset_prefix {m : ℕ} (S : Finset (Fin m)) :
    ∃ (r : ℕ) (π : Fin m ≃ Fin m), r ≤ m ∧ ∀ j : Fin m, π j ∈ S ↔ j.val < r := by
  classical
  let r : ℕ := S.card
  have hr : r ≤ m := by simpa [r] using S.card_le_univ
  let e₁ : ↑S ≃ Fin r := Fintype.equivFinOfCardEq (by simp [r])
  let e₂ : ↑(Finset.univ \ S) ≃ Fin (m - r) := Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, r])
  let fwd : Fin m → Fin m := fun a ↦
    if ha : a ∈ S then ⟨(e₁ ⟨a, ha⟩).val, lt_of_lt_of_le (e₁ ⟨a, ha⟩).isLt hr⟩
    else ⟨r + (e₂ ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).val, by omega⟩
  have hfwd_mem : ∀ a (ha : a ∈ S), (fwd a).val = (e₁ ⟨a, ha⟩).val := fun a ha ↦ by simp [fwd, ha]
  have hfwd_notMem : ∀ a (ha : a ∉ S),
      (fwd a).val = r + (e₂ ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).val :=
    fun a ha ↦ by simp [fwd, ha]
  have hfwd_inj : Function.Injective fwd := by
    intro a₁ a₂ hab
    have hv : (fwd a₁).val = (fwd a₂).val := congrArg Fin.val hab
    by_cases h₁ : a₁ ∈ S <;> by_cases h₂ : a₂ ∈ S
    · rw [hfwd_mem a₁ h₁, hfwd_mem a₂ h₂] at hv
      exact congrArg Subtype.val (e₁.injective (Fin.ext hv))
    · rw [hfwd_mem a₁ h₁, hfwd_notMem a₂ h₂] at hv
      have hlt := (e₁ ⟨a₁, h₁⟩).isLt
      omega
    · rw [hfwd_notMem a₁ h₁, hfwd_mem a₂ h₂] at hv
      have hlt := (e₁ ⟨a₂, h₂⟩).isLt
      omega
    · have hv' := (hfwd_notMem a₁ h₁).symm.trans (hv.trans (hfwd_notMem a₂ h₂))
      exact congrArg Subtype.val (e₂.injective (Fin.ext (Nat.add_left_cancel hv')))
  let e : Fin m ≃ Fin m :=
    Equiv.ofBijective fwd ((Fintype.bijective_iff_injective_and_card fwd).mpr ⟨hfwd_inj, rfl⟩)
  refine ⟨r, e.symm, hr, fun j ↦ ?_⟩
  have hj_val : j.val = (fwd (e.symm j)).val := congrArg Fin.val (e.apply_symm_apply j).symm
  by_cases hjS : e.symm j ∈ S
  · rw [hfwd_mem _ hjS] at hj_val
    exact ⟨fun _ ↦ hj_val ▸ (e₁ ⟨e.symm j, hjS⟩).isLt, fun _ ↦ hjS⟩
  · rw [hfwd_notMem _ hjS] at hj_val
    simp only [hjS, false_iff, not_lt]
    omega

private lemma cutSubgraph_induce_connected_of_proper {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hconn : (G.induce S).Connected) {c : V → Bool}
    (hprop : ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → G.Adj u v → c u ≠ c v) :
    ((G.cutSubgraph c).induce S).Connected := by
  rw [connected_iff]
  obtain ⟨x₀⟩ := hconn.nonempty
  refine ⟨fun a b ↦ ?_, ⟨x₀⟩⟩
  obtain ⟨p⟩ := hconn.preconnected a b
  let f : G.induce S →g (G.cutSubgraph c).induce S :=
    { toFun := id
      map_rel' := fun {u v} hadj ↦ ⟨hadj, hprop u.2 v.2 hadj⟩ }
  exact ⟨p.map f⟩

private lemma cutSubgraph_induce_union_connected {V : Type*} {G : SimpleGraph V}
    {S₁ S₂ : Set V} {c : V → Bool}
    (hconn₁ : ((G.cutSubgraph c).induce S₁).Connected)
    (hconn₂ : ((G.cutSubgraph c).induce S₂).Connected)
    {u₀ v₀ : V} (hu₀ : u₀ ∈ S₁) (hv₀ : v₀ ∈ S₂)
    (hadj : G.Adj u₀ v₀) (hc : c u₀ ≠ c v₀) :
    ((G.cutSubgraph c).induce (S₁ ∪ S₂)).Connected := by
  rw [connected_iff]
  let root : (S₁ ∪ S₂ : Set V) := ⟨u₀, Or.inl hu₀⟩
  let step : (S₁ ∪ S₂ : Set V) := ⟨v₀, Or.inr hv₀⟩
  have hroot_step : ((G.cutSubgraph c).induce (S₁ ∪ S₂)).Adj root step := ⟨hadj, hc⟩
  let ι₁ : (G.cutSubgraph c).induce S₁ →g (G.cutSubgraph c).induce (S₁ ∪ S₂) :=
    { toFun := fun z ↦ ⟨z.1, Or.inl z.2⟩, map_rel' := fun h ↦ h }
  let ι₂ : (G.cutSubgraph c).induce S₂ →g (G.cutSubgraph c).induce (S₁ ∪ S₂) :=
    { toFun := fun z ↦ ⟨z.1, Or.inr z.2⟩, map_rel' := fun h ↦ h }
  have hreach : ∀ z : (S₁ ∪ S₂ : Set V),
      ((G.cutSubgraph c).induce (S₁ ∪ S₂)).Reachable root z := by
    rintro ⟨z, hz | hz⟩
    · obtain ⟨p⟩ := hconn₁.preconnected ⟨u₀, hu₀⟩ ⟨z, hz⟩
      exact (p.map ι₁).reachable
    · obtain ⟨p⟩ := hconn₂.preconnected ⟨v₀, hv₀⟩ ⟨z, hz⟩
      exact hroot_step.reachable.trans (p.map ι₂).reachable
  exact ⟨fun a b ↦ (hreach a).symm.trans (hreach b), ⟨root⟩⟩

end MatchingAndCutHelpers

/-! ### 2. Case Analysis and Main Zig-Zag Odd-Minor Theorem -/

section MainZigZagTheorem

private lemma hasOddCliqueMinor_case1 {V : Type*} {G : SimpleGraph V} {n m r : ℕ}
    {X A B : Fin n → Set V}
    (hdisjX : Pairwise (fun i j ↦ Disjoint (X i) (X j)))
    (hpart : ∀ i : Fin n, (X i).Nonempty ∧ (G.induce (X i)).Connected ∧
      Disjoint (A i) (B i) ∧ A i ∪ B i = X i ∧
      (∀ u ∈ A i, ∀ v ∈ A i, ¬ G.Adj u v) ∧
      (∀ u ∈ B i, ∀ v ∈ B i, ¬ G.Adj u v))
    (hadj_step : ∀ i j : Fin n, i < j → ∀ v ∈ X j,
      (∀ u ∈ X i, ¬ G.Adj v u) ∨
      ((∃ u₁ ∈ A i, G.Adj v u₁) ∧ (∃ u₂ ∈ B i, G.Adj v u₂)))
    (η : V → Fin n) (hη_mem : ∀ v : V, v ∈ X (η v))
    (c_part : Fin n → V → Bool)
    (hc_part_prop : ∀ i : Fin n, ∀ ⦃u v : V⦄, u ∈ X i → v ∈ X i → G.Adj u v →
      c_part i u ≠ c_part i v)
    (hrm : r < m) (x y : Fin m → V)
    (hxy_adj : ∀ j₁ j₂ : Fin m, G.Adj (x j₁) (y j₂))
    (hη_same : ∀ j : Fin m, j.val < r → η (x j) = η (y j))
    (hηx_inj : Function.Injective (fun j : Fin m ↦ η (x j)))
    (hηy_inj : Function.Injective (fun j : Fin m ↦ η (y j)))
    (hη_cross : ∀ j₁ j₂ : Fin m, η (x j₁) = η (y j₂) → j₁ = j₂ ∧ j₁.val < r) :
    G.HasOddCliqueMinor (m + 1) := by
  classical
  let j_last : Fin m := ⟨m - 1, by omega⟩
  let idxSet : Fin (m + 1) → Set (Fin n) := fun j ↦
    if hj : j.val < r then {η (x ⟨j.val, by omega⟩)}
    else if hj2 : j.val < m - 1 then {η (x ⟨j.val, by omega⟩), η (y ⟨j.val, by omega⟩)}
    else if j.val = m - 1 then {η (x j_last)}
    else {η (y j_last)}
  let B_mod : Fin (m + 1) → Set V := fun j ↦
    if hj : j.val < r then X (η (x ⟨j.val, by omega⟩))
    else if hj2 : j.val < m - 1 then X (η (x ⟨j.val, by omega⟩)) ∪ X (η (y ⟨j.val, by omega⟩))
    else if j.val = m - 1 then X (η (x j_last))
    else X (η (y j_last))
  have hB_sub_idx : ∀ {j : Fin (m + 1)} {v : V}, v ∈ B_mod j → ∃ i ∈ idxSet j, v ∈ X i := by
    intro j v hv
    dsimp only [B_mod, idxSet] at hv ⊢
    split_ifs at hv ⊢
    · exact ⟨_, rfl, hv⟩
    · rcases hv with hv | hv
      · exact ⟨_, Or.inl rfl, hv⟩
      · exact ⟨_, Or.inr rfl, hv⟩
    · exact ⟨_, rfl, hv⟩
    · exact ⟨_, rfl, hv⟩
  have hidx_class : ∀ {j : Fin (m + 1)} {i : Fin n}, i ∈ idxSet j →
      (∃ a : Fin m, a.val = j.val ∧ i = η (x a)) ∨
      (∃ b : Fin m, r ≤ b.val ∧
        ((b.val < m - 1 ∧ j.val = b.val) ∨ (b.val = m - 1 ∧ j.val = m)) ∧ i = η (y b)) := by
    intro j i hi
    dsimp only [idxSet] at hi
    split_ifs at hi with hj1 hj2 hj3
    · exact Or.inl ⟨⟨j.val, by omega⟩, rfl, hi⟩
    · rcases hi with hi | hi
      · exact Or.inl ⟨⟨j.val, by omega⟩, rfl, hi⟩
      · exact Or.inr ⟨⟨j.val, by omega⟩, by dsimp; omega,
          Or.inl ⟨by dsimp; omega, rfl⟩, hi⟩
    · exact Or.inl ⟨j_last, by dsimp [j_last]; omega, hi⟩
    · exact Or.inr ⟨j_last, by dsimp [j_last]; omega, Or.inr ⟨rfl, by omega⟩, hi⟩
  have hidx_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (idxSet j₁) (idxSet j₂)) := by
    intro j₁ j₂ hj_ne
    rw [Set.disjoint_left]
    intro i hi₁ hi₂
    rcases hidx_class hi₁ with ⟨a₁, ha₁, rfl⟩ | ⟨b₁, hrb₁, hb₁, rfl⟩ <;>
      rcases hidx_class hi₂ with ⟨a₂, ha₂, heq⟩ | ⟨b₂, hrb₂, hb₂, heq⟩
    · have ha_eq : a₁ = a₂ := hηx_inj heq
      exact hj_ne (Fin.ext (ha₁.symm.trans ((congrArg Fin.val ha_eq).trans ha₂)))
    · have hcr := hη_cross a₁ b₂ heq
      have : b₂.val < r := hcr.1 ▸ hcr.2
      omega
    · have hcr := hη_cross a₂ b₁ heq.symm
      have : b₁.val < r := hcr.1 ▸ hcr.2
      omega
    · have hb_eq : b₁ = b₂ := hηy_inj heq
      subst hb_eq
      rcases hb₁ with ⟨_, hj₁⟩ | ⟨_, hj₁⟩ <;> rcases hb₂ with ⟨_, hj₂⟩ | ⟨_, hj₂⟩ <;>
        exact hj_ne (Fin.ext (by omega))
  have hB_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (B_mod j₁) (B_mod j₂)) := by
    intro j₁ j₂ hj_ne
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨i₁, hi₁, hvi₁⟩ := hB_sub_idx hv₁
    obtain ⟨i₂, hi₂, hvi₂⟩ := hB_sub_idx hv₂
    have hi_ne : i₁ ≠ i₂ := fun heq ↦ Set.disjoint_left.mp (hidx_disj hj_ne) hi₁ (heq ▸ hi₂)
    exact Set.disjoint_left.mp (hdisjX hi_ne) hvi₁ hvi₂
  let flipPart : Fin n → Bool := fun i ↦
    if h : ∃ b : Fin m, r ≤ b.val ∧ b.val < m - 1 ∧ η (y b) = i then
      let b := h.choose
      decide (c_part (η (x b)) (x b) = c_part (η (y b)) (y b))
    else false
  let c_tree : V → Bool := fun v ↦ bne (c_part (η v) v) (flipPart (η v))
  have hη_eq : ∀ {v : V} {i : Fin n}, v ∈ X i → η v = i := fun hv ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hdisjX hne) (hη_mem _) hv
  have hc_tree_prop : ∀ i : Fin n, ∀ ⦃u v : V⦄, u ∈ X i → v ∈ X i → G.Adj u v →
      c_tree u ≠ c_tree v := by
    intro i u v hu hv hadj
    have hηu := hη_eq hu
    have hηv := hη_eq hv
    have hne := hc_part_prop i hu hv hadj
    dsimp only [c_tree]
    rw [hηu, hηv]
    cases h1 : c_part i u <;> cases h2 : c_part i v <;> cases flipPart i <;> simp_all
  have hc_tree_xy : ∀ b : Fin m, r ≤ b.val → b.val < m - 1 → c_tree (x b) ≠ c_tree (y b) := by
    intro b hrb hbm
    have hno_x : ¬ ∃ b' : Fin m, r ≤ b'.val ∧ b'.val < m - 1 ∧ η (y b') = η (x b) := by
      rintro ⟨b', hrb', _, heq⟩
      have hcr := hη_cross b b' heq.symm
      have : b'.val < r := hcr.1 ▸ hcr.2
      omega
    have hflip_x : flipPart (η (x b)) = false := by simp [flipPart, hno_x]
    have hex_y : ∃ b' : Fin m, r ≤ b'.val ∧ b'.val < m - 1 ∧ η (y b') = η (y b) :=
      ⟨b, hrb, hbm, rfl⟩
    have hb_eq : hex_y.choose = b := hηy_inj hex_y.choose_spec.2.2
    have hflip_y : flipPart (η (y b)) =
        decide (c_part (η (x b)) (x b) = c_part (η (y b)) (y b)) := by
      simp only [flipPart, hex_y, ↓reduceDIte, hb_eq]
    dsimp only [c_tree]
    rw [hflip_x, hflip_y]
    cases c_part (η (x b)) (x b) <;> cases c_part (η (y b)) (y b) <;> decide
  have hx_sub : ∀ (j : Fin (m + 1)) (hj : j.val < m), X (η (x ⟨j.val, hj⟩)) ⊆ B_mod j := by
    intro j hj
    dsimp only [B_mod]
    split_ifs with h1 h2 h3
    · exact Set.Subset.rfl
    · exact Set.subset_union_left
    · have heq : (⟨j.val, hj⟩ : Fin m) = j_last := Fin.ext (by dsimp [j_last]; omega)
      rw [heq]
    · omega
  have hy_sub : ∀ (j : Fin (m + 1)) (hj : j.val < m - 1),
      X (η (y ⟨j.val, by omega⟩)) ⊆ B_mod j := by
    intro j hj
    dsimp only [B_mod]
    split_ifs with h1
    · rw [← hη_same ⟨j.val, by omega⟩ h1]
    · exact Set.subset_union_right
  have hy_last_sub : ∀ (j : Fin (m + 1)), j.val = m → X (η (y j_last)) ⊆ B_mod j := by
    intro j hj
    have h1 : ¬ j.val < r := by omega
    have h2 : ¬ j.val < m - 1 := by omega
    have h3 : j.val ≠ m - 1 := by omega
    simp [B_mod, h1, h2, h3]
  have hmono_of_parts : ∀ {j₁ j₂ : Fin (m + 1)}, j₁ ≠ j₂ → ∀ {i₁ i₂ : Fin n},
      X i₁ ⊆ B_mod j₁ → X i₂ ⊆ B_mod j₂ → ∀ {u₀ v₀ : V},
      u₀ ∈ X i₁ → v₀ ∈ X i₂ → G.Adj u₀ v₀ →
      ∃ u ∈ B_mod j₁, ∃ v ∈ B_mod j₂, G.Adj u v ∧ c_tree u = c_tree v := by
    intro j₁ j₂ hj_ne i₁ i₂ hsub₁ hsub₂ u₀ v₀ hu₀ hv₀ hadj₀
    have hi_ne : i₁ ≠ i₂ := fun heq ↦ by
      subst heq
      exact Set.disjoint_left.mp (hB_disj hj_ne) (hsub₁ hu₀) (hsub₂ hu₀)
    obtain ⟨u, hu, v, hv, hadj, hc⟩ := exists_mono_adj_between_bipartite_parts hpart hadj_step
      (hc_tree_prop i₁) (hc_tree_prop i₂) hi_ne hu₀ hv₀ hadj₀
    exact ⟨u, hsub₁ hu, v, hsub₂ hv, hadj, hc⟩
  refine ⟨B_mod, c_tree, fun j ↦ ?_, fun j ↦ ?_, hB_disj, fun j₁ j₂ hj_ne ↦ ?_⟩
  · dsimp only [B_mod]
    split_ifs
    · exact (hpart _).1
    · exact (hpart _).1.mono Set.subset_union_left
    · exact (hpart _).1
    · exact (hpart _).1
  · by_cases hj1 : j.val < r
    · have hB_eq : B_mod j = X (η (x ⟨j.val, by omega⟩)) := by simp [B_mod, hj1]
      rw [hB_eq]
      exact cutSubgraph_induce_connected_of_proper (hpart _).2.1 (hc_tree_prop _)
    · by_cases hj2 : j.val < m - 1
      · have hB_eq : B_mod j =
            X (η (x ⟨j.val, by omega⟩)) ∪ X (η (y ⟨j.val, by omega⟩)) := by
          simp [B_mod, hj1, hj2]
        rw [hB_eq]
        let b : Fin m := ⟨j.val, by omega⟩
        exact cutSubgraph_induce_union_connected
          (cutSubgraph_induce_connected_of_proper (hpart _).2.1 (hc_tree_prop _))
          (cutSubgraph_induce_connected_of_proper (hpart _).2.1 (hc_tree_prop _))
          (hη_mem (x b)) (hη_mem (y b)) (hxy_adj b b)
          (hc_tree_xy b (by dsimp [b]; omega) hj2)
      · by_cases hj3 : j.val = m - 1
        · have hB_eq : B_mod j = X (η (x j_last)) := by
            simp only [B_mod, hj1, hj2, ↓reduceDIte]; simp only [hj3, ↓reduceIte]
          rw [hB_eq]
          exact cutSubgraph_induce_connected_of_proper (hpart _).2.1 (hc_tree_prop _)
        · have hB_eq : B_mod j = X (η (y j_last)) := by
            simp only [B_mod, hj1, hj2, ↓reduceDIte]; simp only [hj3, ↓reduceIte]
          rw [hB_eq]
          exact cutSubgraph_induce_connected_of_proper (hpart _).2.1 (hc_tree_prop _)
  · suffices hordered : ∀ a b : Fin (m + 1), a < b →
        ∃ u ∈ B_mod a, ∃ v ∈ B_mod b, G.Adj u v ∧ c_tree u = c_tree v by
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exact hordered j₁ j₂ hlt
      · exact False.elim (hj_ne rfl)
      · obtain ⟨u, hu, v, hv, hadj, hc⟩ := hordered j₂ j₁ hgt
        exact ⟨v, hv, u, hu, hadj.symm, hc.symm⟩
    intro a b hab
    have hlt_val : a.val < b.val := hab
    by_cases hb1 : b.val < m - 1
    · exact hmono_of_parts hab.ne (hx_sub a (by omega)) (hy_sub b hb1)
        (hη_mem _) (hη_mem _) (hxy_adj _ _)
    · by_cases hb2 : b.val = m - 1
      · have hsub_b : X (η (x j_last)) ⊆ B_mod b := by
          have hb_lt : b.val < m := by omega
          have heq : (⟨b.val, hb_lt⟩ : Fin m) = j_last := Fin.ext (by dsimp [j_last]; omega)
          exact heq ▸ hx_sub b hb_lt
        exact hmono_of_parts hab.ne (hy_sub a (by omega)) hsub_b
          (hη_mem _) (hη_mem _) (hxy_adj j_last _).symm
      · exact hmono_of_parts hab.ne (hx_sub a (by omega)) (hy_last_sub b (by omega))
          (hη_mem _) (hη_mem _) (hxy_adj _ j_last)

private lemma hasOddCliqueMinor_case2 {V : Type*} {G : SimpleGraph V} {n m : ℕ}
    {X A B : Fin n → Set V}
    (hdisjX : Pairwise (fun i j ↦ Disjoint (X i) (X j)))
    (hpart : ∀ i : Fin n, (X i).Nonempty ∧ (G.induce (X i)).Connected ∧
      Disjoint (A i) (B i) ∧ A i ∪ B i = X i ∧
      (∀ u ∈ A i, ∀ v ∈ A i, ¬ G.Adj u v) ∧
      (∀ u ∈ B i, ∀ v ∈ B i, ¬ G.Adj u v))
    (hadj_step : ∀ i j : Fin n, i < j → ∀ v ∈ X j,
      (∀ u ∈ X i, ¬ G.Adj v u) ∨
      ((∃ u₁ ∈ A i, G.Adj v u₁) ∧ (∃ u₂ ∈ B i, G.Adj v u₂)))
    (η : V → Fin n) (hη_mem : ∀ v : V, v ∈ X (η v))
    (c_part : Fin n → V → Bool)
    (hc_part_prop : ∀ i : Fin n, ∀ ⦃u v : V⦄, u ∈ X i → v ∈ X i → G.Adj u v →
      c_part i u ≠ c_part i v)
    (hm : 1 ≤ m) (x y : Fin m → V)
    (hxy_adj : ∀ j₁ j₂ : Fin m, G.Adj (x j₁) (y j₂))
    (hη_same : ∀ j : Fin m, η (x j) = η (y j))
    (hη_inj : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → η (x j₁) ≠ η (x j₂)) :
    G.HasOddCliqueMinor (m + 1) := by
  classical
  obtain ⟨j_max, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
    (fun j ↦ (η (x j)).val) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let j_last : Fin m := ⟨m - 1, by omega⟩
  let τ : Fin m ≃ Fin m := Equiv.swap j_last j_max
  let x' : Fin m → V := fun j ↦ x (τ j)
  let y' : Fin m → V := fun j ↦ y (τ j)
  have hlt_last : ∀ j : Fin m, j.val < m - 1 → η (x' j) < η (x' j_last) := by
    intro j hj
    have hj_ne : τ j ≠ τ j_last := τ.injective.ne (fun h ↦ by
      have : j.val = j_last.val := congrArg Fin.val h; dsimp only [j_last] at this; omega)
    have hle : (η (x' j)).val ≤ (η (x' j_last)).val := by
      dsimp only [x']; rw [Equiv.swap_apply_left j_last j_max]
      exact hmax (τ j) (Finset.mem_univ _)
    exact lt_of_le_of_ne hle (hη_inj _ _ hj_ne)
  let i_last : Fin n := η (x' j_last)
  have hy_last_mem : y' j_last ∈ X i_last := by
    have hη_ylast : η (y' j_last) = i_last := (hη_same (τ j_last)).symm
    exact hη_ylast ▸ hη_mem _
  let B_mod : Fin (m + 1) → Set V := fun j ↦
    if hj : j.val < m - 1 then X (η (x' ⟨j.val, by omega⟩))
    else if j.val = m - 1 then {x' j_last}
    else {y' j_last}
  have hB_lt : ∀ j : Fin (m + 1), (hj : j.val < m - 1) →
      B_mod j = X (η (x' ⟨j.val, by omega⟩)) := fun j hj ↦ by simp [B_mod, hj]
  have hB_mid : ∀ j : Fin (m + 1), j.val = m - 1 → B_mod j = {x' j_last} :=
    fun j hj ↦ by simp [B_mod, hj]
  have hB_top : ∀ j : Fin (m + 1), j.val = m → B_mod j = {y' j_last} := fun j hj ↦ by
    simp [B_mod, show ¬ j.val < m - 1 by omega, show j.val ≠ m - 1 by omega]
  let c_mod : V → Bool := fun v ↦
    if v = y' j_last then !(c_part i_last (y' j_last)) else c_part (η v) v
  have hc_prop_part : ∀ {i : Fin n}, i ≠ i_last → ∀ ⦃u v : V⦄, u ∈ X i → v ∈ X i → G.Adj u v →
      c_mod u ≠ c_mod v := by
    intro i hi u v hu hv hadj
    have hηu : η u = i := by
      by_contra hne; exact Set.disjoint_left.mp (hdisjX hne) (hη_mem u) hu
    have hηv : η v = i := by
      by_contra hne; exact Set.disjoint_left.mp (hdisjX hne) (hη_mem v) hv
    have huy : u ≠ y' j_last := fun h ↦ Set.disjoint_left.mp (hdisjX hi) (h ▸ hu) hy_last_mem
    have hvy : v ≠ y' j_last := fun h ↦ Set.disjoint_left.mp (hdisjX hi) (h ▸ hv) hy_last_mem
    simp only [c_mod, huy, hvy, ↓reduceIte, hηu, hηv]
    exact hc_part_prop i hu hv hadj
  refine ⟨B_mod, c_mod, IsOddMinorModel.of_proper_on_branch
    (fun j ↦ ?_) (fun j ↦ ?_) (fun j₁ j₂ hj_ne ↦ ?_)
    (fun j u v hu hv hadj ↦ ?_) (fun j₁ j₂ hj_ne ↦ ?_)⟩
  · by_cases h1 : j.val < m - 1
    · rw [hB_lt j h1]; exact (hpart _).1
    · by_cases h2 : j.val = m - 1
      · rw [hB_mid j h2]; exact Set.singleton_nonempty _
      · rw [hB_top j (by omega)]; exact Set.singleton_nonempty _
  · by_cases h1 : j.val < m - 1
    · rw [hB_lt j h1]; exact (hpart _).2.1
    · by_cases h2 : j.val = m - 1
      · rw [hB_mid j h2, connected_iff]
        exact ⟨Preconnected.of_subsingleton, ⟨⟨x' j_last, Set.mem_singleton _⟩⟩⟩
      · rw [hB_top j (by omega), connected_iff]
        exact ⟨Preconnected.of_subsingleton, ⟨⟨y' j_last, Set.mem_singleton _⟩⟩⟩
  · suffices hord : ∀ a b : Fin (m + 1), a < b → Disjoint (B_mod a) (B_mod b) by
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exact hord j₁ j₂ hlt
      · exact False.elim (hj_ne rfl)
      · exact (hord j₂ j₁ hgt).symm
    intro a b hab
    have hlt_val : a.val < b.val := hab
    by_cases hb1 : b.val < m - 1
    · rw [hB_lt a (by omega), hB_lt b hb1]
      exact hdisjX (hη_inj _ _ (τ.injective.ne fun h ↦ absurd (Fin.mk.inj h) (by omega)))
    · by_cases hb2 : b.val = m - 1
      · have ha1 : a.val < m - 1 := by omega
        rw [hB_lt a ha1, hB_mid b hb2, Set.disjoint_singleton_right]
        exact fun hx ↦ Set.disjoint_left.mp (hdisjX (hlt_last _ ha1).ne) hx (hη_mem _)
      · rw [hB_top b (by omega)]
        by_cases ha1 : a.val < m - 1
        · rw [hB_lt a ha1, Set.disjoint_singleton_right]
          exact fun hy ↦ Set.disjoint_left.mp (hdisjX (hlt_last _ ha1).ne) hy hy_last_mem
        · rw [hB_mid a (by omega), Set.disjoint_singleton]
          exact (hxy_adj (τ j_last) (τ j_last)).ne
  · by_cases h1 : j.val < m - 1
    · rw [hB_lt j h1] at hu hv
      exact hc_prop_part (hlt_last ⟨j.val, by omega⟩ h1).ne hu hv hadj
    · by_cases h2 : j.val = m - 1
      · rw [hB_mid j h2, Set.mem_singleton_iff] at hu hv; subst hu hv
        exact False.elim (G.loopless.irrefl _ hadj)
      · rw [hB_top j (by omega), Set.mem_singleton_iff] at hu hv; subst hu hv
        exact False.elim (G.loopless.irrefl _ hadj)
  · suffices hordered : ∀ a b : Fin (m + 1), a < b →
        ∃ u ∈ B_mod a, ∃ v ∈ B_mod b, G.Adj u v ∧ c_mod u = c_mod v by
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exact hordered j₁ j₂ hlt
      · exact False.elim (hj_ne rfl)
      · obtain ⟨u, hu, v, hv, hadj, hc⟩ := hordered j₂ j₁ hgt
        exact ⟨v, hv, u, hu, hadj.symm, hc.symm⟩
    intro a b hab
    have hlt_val : a.val < b.val := hab
    by_cases hb1 : b.val < m - 1
    · have ha1 : a.val < m - 1 := by omega
      let a' : Fin m := ⟨a.val, by omega⟩
      let b' : Fin m := ⟨b.val, by omega⟩
      rw [hB_lt a ha1, hB_lt b hb1]
      have hne_i : η (x' a') ≠ η (x' b') :=
        hη_inj _ _ (τ.injective.ne (fun h ↦ by
          have : a'.val = b'.val := congrArg Fin.val h
          dsimp only [a', b'] at this; omega))
      have hyb_mem : y' b' ∈ X (η (x' b')) := (hη_same (τ b')).symm ▸ hη_mem _
      exact exists_mono_adj_between_bipartite_parts hpart hadj_step
        (hc_prop_part (hlt_last a' ha1).ne) (hc_prop_part (hlt_last b' hb1).ne)
        hne_i (hη_mem _) hyb_mem (hxy_adj (τ a') (τ b'))
    · by_cases hb2 : b.val = m - 1
      · have ha1 : a.val < m - 1 := by omega
        let a' : Fin m := ⟨a.val, by omega⟩
        rw [hB_lt a ha1, hB_mid b hb2]
        have hlt_i : η (x' a') < i_last := hlt_last a' ha1
        have hya_mem : y' a' ∈ X (η (x' a')) := (hη_same (τ a')).symm ▸ hη_mem _
        rcases hadj_step (η (x' a')) i_last hlt_i (x' j_last) (hη_mem _) with
          hno | ⟨⟨u₁, hu₁, hadj₁⟩, ⟨u₂, hu₂, hadj₂⟩⟩
        · exact False.elim (hno (y' a') hya_mem (hxy_adj (τ j_last) (τ a')))
        · obtain ⟨_, hconn, hdisjAB, hunionAB, hindA, hindB⟩ := hpart (η (x' a'))
          obtain ⟨u, hu, hxu, hcu⟩ := mono_from_both_sides hconn hdisjAB hunionAB
            hindA hindB (hc_prop_part hlt_i.ne) hu₁ hu₂ hadj₁ hadj₂
          exact ⟨u, hu, x' j_last, Set.mem_singleton _, hxu.symm, hcu.symm⟩
      · rw [hB_top b (by omega)]
        by_cases ha1 : a.val < m - 1
        · let a' : Fin m := ⟨a.val, by omega⟩
          rw [hB_lt a ha1]
          have hlt_i : η (x' a') < i_last := hlt_last a' ha1
          rcases hadj_step (η (x' a')) i_last hlt_i (y' j_last) hy_last_mem with
            hno | ⟨⟨u₁, hu₁, hadj₁⟩, ⟨u₂, hu₂, hadj₂⟩⟩
          · exact False.elim (hno (x' a') (hη_mem _) (hxy_adj (τ a') (τ j_last)).symm)
          · obtain ⟨_, hconn, hdisjAB, hunionAB, hindA, hindB⟩ := hpart (η (x' a'))
            obtain ⟨u, hu, hyu, hcu⟩ := mono_from_both_sides hconn hdisjAB hunionAB
              hindA hindB (hc_prop_part hlt_i.ne) hu₁ hu₂ hadj₁ hadj₂
            exact ⟨u, hu, y' j_last, Set.mem_singleton _, hyu.symm, hcu.symm⟩
        · rw [hB_mid a (by omega)]
          have hadj_last : G.Adj (x' j_last) (y' j_last) := hxy_adj (τ j_last) (τ j_last)
          have hne_last : x' j_last ≠ y' j_last := hadj_last.ne
          have hbase := hc_part_prop i_last (hη_mem (x' j_last)) hy_last_mem hadj_last
          have hη_xlast : η (x' j_last) = i_last := rfl
          refine ⟨x' j_last, Set.mem_singleton _, y' j_last, Set.mem_singleton _, hadj_last, ?_⟩
          simp only [c_mod, hne_last, ↓reduceIte, hη_xlast]
          cases h1 : c_part i_last (x' j_last) <;> cases h2 : c_part i_last (y' j_last) <;>
            simp_all

/-- **Odd clique minors from the zig-zag number**: for every positive integer `1 ≤ t`, every
finite simple graph `G` satisfying `(t : ℕ∞) ≤ zigZagNumber G` contains
$K_{\lfloor t / 2 \rfloor + 1}$ as an odd minor. -/
theorem hasOddCliqueMinor_of_le_zigZagNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    {t : ℕ} (ht1 : 1 ≤ t) (ht : (t : ℕ∞) ≤ zigZagNumber G) :
    G.HasOddCliqueMinor (t / 2 + 1) := by
  by_cases ht2 : t = 1
  · subst ht2
    refine G.hasOddCliqueMinor_one_iff.mpr ?_
    by_contra hemp
    have hEmpty : IsEmpty V := not_nonempty_iff.mp hemp
    rw [zigZagNumber_of_isEmpty G] at ht
    simp at ht
  · classical
    let m : ℕ := t / 2
    have hm : 1 ≤ m := by omega
    have h2m : ((2 * m : ℕ) : ℕ∞) ≤ zigZagNumber G :=
      (Nat.cast_le.mpr (by omega : 2 * m ≤ t)).trans ht
    obtain ⟨n, X, A, B, hdisjX, hunionX, hpart, hadj_step⟩ :=
      exists_bipartite_connected_partition G
    let η : V → Fin n := fun v ↦ (Set.mem_iUnion.mp (hunionX.symm ▸ Set.mem_univ v)).choose
    have hη_mem : ∀ v : V, v ∈ X (η v) :=
      fun v ↦ (Set.mem_iUnion.mp (hunionX.symm ▸ Set.mem_univ v)).choose_spec
    let c_part : Fin n → V → Bool := fun i v ↦ decide (v ∈ B i)
    have hc_part_prop : ∀ i : Fin n, ∀ ⦃u v : V⦄, u ∈ X i → v ∈ X i → G.Adj u v →
        c_part i u ≠ c_part i v := by
      intro i u v hu hv hadj heq
      obtain ⟨_, _, _, hunion_i, hindA_i, hindB_i⟩ := hpart i
      dsimp only [c_part] at heq
      by_cases huB : u ∈ B i
      · have hvB : v ∈ B i := of_decide_eq_true ((decide_eq_true huB).symm.trans heq).symm
        exact hindB_i u huB v hvB hadj
      · have hvB : v ∉ B i := of_decide_eq_false ((decide_eq_false huB).symm.trans heq).symm
        have huA : u ∈ A i := (hunion_i.symm ▸ hu).resolve_right huB
        have hvA : v ∈ A i := (hunion_i.symm ▸ hv).resolve_right hvB
        exact hindA_i u huA v hvA hadj
    let c_nat : V → ℕ := fun v ↦ 2 * (η v).val + if v ∈ A (η v) then 0 else 1
    have hc_bounds : ∀ v : V, 2 * (η v).val ≤ c_nat v ∧ c_nat v ≤ 2 * (η v).val + 1 := by
      intro v; dsimp only [c_nat]; split_ifs <;> omega
    have hc_valid : ∀ {u v : V}, G.Adj u v → c_nat u ≠ c_nat v := by
      intro u v hadj heq
      by_cases hη : η u = η v
      · have huX : u ∈ X (η u) := hη_mem u
        have hvX : v ∈ X (η u) := hη.symm ▸ hη_mem v
        obtain ⟨_, _, _, hunion_i, hindA_i, hindB_i⟩ := hpart (η u)
        dsimp only [c_nat] at heq
        rw [← hη] at heq
        by_cases huA : u ∈ A (η u) <;> by_cases hvA : v ∈ A (η u)
        · exact hindA_i u huA v hvA hadj
        · simp only [huA, hvA, ↓reduceIte] at heq; omega
        · simp only [huA, hvA, ↓reduceIte] at heq; omega
        · exact hindB_i u ((hunion_i.symm ▸ huX).resolve_left huA)
            v ((hunion_i.symm ▸ hvX).resolve_left hvA) hadj
      · have hval_ne : (η u).val ≠ (η v).val := Fin.val_ne_of_ne hη
        have bu := hc_bounds u; have bv := hc_bounds v
        omega
    let colG : G.Coloring ℕ := Coloring.mk c_nat (fun h ↦ hc_valid h)
    obtain ⟨z, hz_mono, hz_adj⟩ := exists_zigzag_of_coloring_of_le_zigZagNumber colG h2m
    have hcz : ∀ p : Fin (2 * m), colG (z p) = c_nat (z p) := fun _ ↦ rfl
    have hstep2_inj : ∀ (idx : Fin m → Fin (2 * m)),
        (∀ u v : Fin m, u < v → (idx u).val + 2 ≤ (idx v).val) →
        Function.Injective (fun a : Fin m ↦ η (z (idx a))) := by
      intro idx hgap a₁ a₂ heq
      suffices hnot_lt : ∀ u v : Fin m, u < v → η (z (idx u)) ≠ η (z (idx v)) by
        rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
        · exact False.elim (hnot_lt a₁ a₂ hlt heq)
        · rfl
        · exact False.elim (hnot_lt a₂ a₁ hgt heq.symm)
      intro u v huv heq'
      have hgap_uv := hgap u v huv
      let mid : Fin (2 * m) := ⟨(idx u).val + 1, by have := (idx v).isLt; omega⟩
      have h1 : colG (z (idx u)) < colG (z mid) :=
        hz_mono (Fin.lt_def.mpr (by dsimp only [mid]; omega))
      have h2 : colG (z mid) < colG (z (idx v)) :=
        hz_mono (Fin.lt_def.mpr (by dsimp only [mid]; omega))
      rw [hcz, hcz] at h1 h2
      have bu := hc_bounds (z (idx u)); have bv := hc_bounds (z (idx v))
      have hval := congrArg Fin.val heq'
      omega
    let X_raw : Fin m → V := fun a ↦ z ⟨2 * a.val, by omega⟩
    let Y_raw : Fin m → V := fun b ↦ z ⟨2 * b.val + 1, by omega⟩
    have hηX_inj : Function.Injective (fun a : Fin m ↦ η (X_raw a)) :=
      hstep2_inj (fun a ↦ ⟨2 * a.val, by omega⟩)
        (fun u v huv ↦ by dsimp only; have : u.val < v.val := huv; omega)
    have hηY_inj : Function.Injective (fun b : Fin m ↦ η (Y_raw b)) :=
      hstep2_inj (fun b ↦ ⟨2 * b.val + 1, by omega⟩)
        (fun u v huv ↦ by dsimp only; have : u.val < v.val := huv; omega)
    let S : Finset (Fin m) := Finset.univ.filter fun a ↦ ∃ b : Fin m, η (X_raw a) = η (Y_raw b)
    let f : Fin m → Fin m := fun a ↦
      if h : ∃ b : Fin m, η (X_raw a) = η (Y_raw b) then h.choose else a
    have hf_spec : ∀ {a : Fin m}, a ∈ S → η (X_raw a) = η (Y_raw (f a)) := by
      intro a ha
      have hex : ∃ b : Fin m, η (X_raw a) = η (Y_raw b) := (Finset.mem_filter.mp ha).2
      simp only [f, hex, ↓reduceDIte]
      exact hex.choose_spec
    have hf_inj : Set.InjOn f S := fun a₁ ha₁ a₂ ha₂ hfeq ↦
      hηX_inj ((hf_spec ha₁).trans ((congrArg (fun b ↦ η (Y_raw b)) hfeq).trans
        (hf_spec ha₂).symm))
    obtain ⟨σ, hσ⟩ := extend_partial_perm S f hf_inj
    obtain ⟨r, π, _, hπ⟩ := order_subset_prefix S
    let x : Fin m → V := fun j ↦ X_raw (π j)
    let y : Fin m → V := fun j ↦ Y_raw (σ (π j))
    have hxy_adj : ∀ j₁ j₂ : Fin m, G.Adj (x j₁) (y j₂) := fun j₁ j₂ ↦
      hz_adj ⟨2 * (π j₁).val, by omega⟩ ⟨2 * (σ (π j₂)).val + 1, by omega⟩
        (by dsimp; omega) (by dsimp; omega)
    have hη_same : ∀ j : Fin m, j.val < r → η (x j) = η (y j) := by
      intro j hj
      have hjS : π j ∈ S := (hπ j).mpr hj
      dsimp only [x, y]; rw [hσ (π j) hjS]; exact hf_spec hjS
    have hη_cross : ∀ j₁ j₂ : Fin m, η (x j₁) = η (y j₂) → j₁ = j₂ ∧ j₁.val < r := by
      intro j₁ j₂ heq
      have hj₁S : π j₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨σ (π j₂), heq⟩⟩
      have hsame₁ : η (x j₁) = η (y j₁) := hη_same j₁ ((hπ j₁).mp hj₁S)
      exact ⟨π.injective (σ.injective (hηY_inj (hsame₁.symm.trans heq))), (hπ j₁).mp hj₁S⟩
    by_cases hrm : r < m
    · exact hasOddCliqueMinor_case1 hdisjX hpart hadj_step η hη_mem c_part hc_part_prop hrm
        x y hxy_adj hη_same (hηX_inj.comp π.injective)
        (hηY_inj.comp (σ.injective.comp π.injective)) hη_cross
    · exact hasOddCliqueMinor_case2 hdisjX hpart hadj_step η hη_mem c_part hc_part_prop hm
        x y hxy_adj (fun j ↦ hη_same j (by have := j.isLt; have := (hπ j); omega))
        (fun j₁ j₂ hne ↦ (hηX_inj.comp π.injective).ne hne)

end MainZigZagTheorem

/-! ### 3. Simonyi–Zsbán Problem and Concrete $K_4$ Witnesses -/

section SimonyiZsbanAndWitnesses

/-- **Affirmative resolution of the Simonyi–Zsbán problem**: there exists an absolute constant
`c > 0` (`c = 1 / 2`) such that for every `t : ℕ` and every finite simple graph `G` with
`(t : ℕ∞) ≤ zigZagNumber G`, `G` contains an odd complete minor $K_k$ on `c * (t : ℝ) ≤ (k : ℝ)`
vertices. -/
theorem simonyi_zsban_problem_one.{u} :
    ∃ c : ℝ, 0 < c ∧ ∀ (t : ℕ) (V : Type u) [Finite V] (G : SimpleGraph V),
      (t : ℕ∞) ≤ zigZagNumber G → ∃ k : ℕ, c * (t : ℝ) ≤ (k : ℝ) ∧ G.HasOddCliqueMinor k := by
  refine ⟨1 / 2, by linarith, fun t V _ G ht ↦ ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · exact ⟨0, by simp, G.hasOddCliqueMinor_zero⟩
  · refine ⟨t / 2 + 1, ?_, hasOddCliqueMinor_of_le_zigZagNumber ht1 ht⟩
    have hnat : t ≤ 2 * (t / 2 + 1) := by omega
    have hreal : (t : ℝ) ≤ (2 : ℝ) * ((t / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith

/-- Upper bound $\mathrm{zig}(K_4) \le 4$ certified by the identity $4$-coloring of $K_4$. -/
theorem zigZagNumber_completeGraph_fin4_le : zigZagNumber (completeGraph (Fin 4)) ≤ 4 :=
  zigZagNumber_le_of_coloring (k := 4) (Coloring.mk id fun h ↦ h)

/-- Every proper $\mathbb{N}$-coloring of $K_4$ admits a zig-zag of length `4`. -/
theorem exists_isZigzag_four_completeGraph_fin4 (c : (completeGraph (Fin 4)).Coloring ℕ) :
    ∃ z : Fin 4 → Fin 4, IsZigzag (completeGraph (Fin 4)) c 4 z := by
  have hc_inj : Function.Injective c := by
    intro a b hab
    by_contra hne
    exact c.valid hne hab
  let img : Finset ℕ := Finset.univ.image c
  have hcard : img.card = 4 := by
    rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
  let emb : Fin 4 ↪o ℕ := img.orderEmbOfFin hcard
  have hmem : ∀ i : Fin 4, emb i ∈ img := fun i ↦ Finset.orderEmbOfFin_mem img hcard i
  let z : Fin 4 → Fin 4 := fun i ↦ Classical.choose (Finset.mem_image.mp (hmem i))
  have hcz : ∀ i : Fin 4, c (z i) = emb i :=
    fun i ↦ (Classical.choose_spec (Finset.mem_image.mp (hmem i))).2
  refine ⟨z, fun i j hij ↦ ?_, fun i j hi hj hzi ↦ ?_⟩
  · dsimp only [Function.comp]
    rw [hcz i, hcz j]
    exact emb.strictMono hij
  · have hij_eq : i = j := emb.injective ((hcz i).symm.trans ((congrArg c hzi).trans (hcz j)))
    subst hij_eq
    omega

/-- Exact zig-zag number of $K_4$: $\mathrm{zig}(K_4) = 4$. -/
theorem zigZagNumber_completeGraph_fin4 : zigZagNumber (completeGraph (Fin 4)) = 4 :=
  le_antisymm zigZagNumber_completeGraph_fin4_le
    (le_zigZagNumber exists_isZigzag_four_completeGraph_fin4)

/-- Concrete non-vacuity witness on $K_4$: $\mathrm{zig}(K_4) = 4$ yields an odd $K_3$-minor via
`hasOddCliqueMinor_of_le_zigZagNumber`. -/
theorem hasOddCliqueMinor_three_completeGraph_fin4 :
    (completeGraph (Fin 4)).HasOddCliqueMinor 3 :=
  hasOddCliqueMinor_of_le_zigZagNumber (t := 4) (by omega) zigZagNumber_completeGraph_fin4.ge

end SimonyiZsbanAndWitnesses

end Papers.arxiv_2312_17130
