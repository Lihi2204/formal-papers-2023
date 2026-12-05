module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hahn, Michalis Xefteris, "The
   Covering Canadian Traveller Problem Revisited", arXiv:2304.14319,
   https://arxiv.org/abs/2304.14319. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14319.Hurkens
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# The Augmented Hurkens Graph Family `G_p^+` and Exact Optimal Cost

This module constructs the augmented Hurkens `k`-CCTP instance family `G_p^+` from Section 4
(Theorem 2) of Niklas Hahn and Michalis Xefteris, *The Covering Canadian Traveller Problem
Revisited* (`arXiv:2304.14319`), and proves its exact structural and optimal-tour properties:

* `hurkensIdx`, `hpStart`, `hpU`, `hpVert`, `hpEmbed`: indexing `Fin (2^(p+1))` so that `V(G_p)`
  occupies indices `0, ..., 2^(p+1) - 2` in the exact Nearest Neighbor order `hurkensNNSeq p hp`
  and the extra vertex `u` occupies `2^(p+1) - 1`.
* `hurkensPlusMetric`, `hurkensPlusUnblocked`, `hurkensPlusBlocked`, `hurkensPlusInstance`: the
  complete metric CCTP instance `G_p^+`.
* `hurkensPlusInstance_blocked_ncard`: exact blocked-edge count `k_p = 2 * (2^p - 1)^2`.
* `hurkensPlusInstance_opt`: exact offline optimal tour cost `OPT(G_p^+) = 2 + 3 * (2^p - 1)`,
  proved via an explicit zig-zag + lower-edge walk (upper bound) and cut-parity edge counting
  across `{u, l_p}` and the `2^p - 1` triangles (lower bound).
-/

public section

namespace Papers.arxiv_2304_14319

open SimpleGraph

/-! ### Indexing `G_p^+` on `Fin (2 ^ (p + 1))` -/

/-- Bijection `Fin (2 ^ (p + 1) - 1) ≃ HurkensVert p` placing vertices in the exact Nearest
Neighbor order `hurkensNNSeq p hp`. -/
noncomputable def hurkensIdx (p : ℕ) (hp : 1 ≤ p) : Fin (2 ^ (p + 1) - 1) ≃ HurkensVert p := by
  refine Equiv.ofBijective
    (fun i ↦ (hurkensNNSeq p hp)[i.1]'(by rw [hurkensNNSeq_length]; exact i.2)) ⟨?_, ?_⟩
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff (hurkensNNSeq_nodup p hp)).mp hij)
  · intro v
    obtain ⟨i, hi, hv⟩ := List.getElem_of_mem (hurkensNNSeq_mem p hp v)
    exact ⟨⟨i, by rw [← hurkensNNSeq_length p hp]; exact hi⟩, hv⟩

theorem hurkensIdx_apply (p : ℕ) (hp : 1 ≤ p) (i : Fin (2 ^ (p + 1) - 1)) :
    hurkensIdx p hp i =
      (hurkensNNSeq p hp)[i.1]'(by rw [hurkensNNSeq_length]; exact i.2) := by
  unfold hurkensIdx; rfl

theorem hurkensIdx_zero (p : ℕ) (hp : 1 ≤ p) :
    hurkensIdx p hp ⟨0, (by
      have : 2 ≤ 2 ^ (p + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := p); omega
      omega)⟩ = hurkensLeft p := by
  have hhead := hurkensNNSeq_head? p hp
  have hne : hurkensNNSeq p hp ≠ [] := by
    intro h; rw [h] at hhead; simp at hhead
  rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem_zero hne] at hhead
  exact hhead

/-- The starting vertex `l_p` in `G_p^+` (`Fin (2 ^ (p + 1))`), at index `0`. -/
@[expose] def hpStart (p : ℕ) : Fin (2 ^ (p + 1)) :=
  ⟨0, Nat.two_pow_pos (p + 1)⟩

/-- The extra vertex `u` in `G_p^+` (`Fin (2 ^ (p + 1))`), at index `2 ^ (p + 1) - 1`. -/
@[expose] def hpU (p : ℕ) : Fin (2 ^ (p + 1)) :=
  ⟨2 ^ (p + 1) - 1, Nat.sub_lt (Nat.two_pow_pos (p + 1)) Nat.one_pos⟩

theorem hpU_ne_hpStart (p : ℕ) : hpU p ≠ hpStart p := by
  intro h
  have hval := congrArg Fin.val h
  dsimp [hpU, hpStart] at hval
  have : 2 ≤ 2 ^ (p + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := p); omega
  omega

/-- Decode a vertex of `G_p^+` as `some v` (`v ∈ V(G_p)`) or `none` (the extra vertex `u`). -/
noncomputable def hpVert (p : ℕ) (hp : 1 ≤ p) (x : Fin (2 ^ (p + 1))) : Option (HurkensVert p) :=
  if h : x.1 < 2 ^ (p + 1) - 1 then some (hurkensIdx p hp ⟨x.1, h⟩) else none

/-- Embed `v : HurkensVert p` into `G_p^+` at its NN-order position. -/
noncomputable def hpEmbed (p : ℕ) (hp : 1 ≤ p) (v : HurkensVert p) : Fin (2 ^ (p + 1)) :=
  ⟨((hurkensIdx p hp).symm v).1, by
    have := ((hurkensIdx p hp).symm v).2
    omega⟩

theorem hpEmbed_val (p : ℕ) (hp : 1 ≤ p) (v : HurkensVert p) :
    (hpEmbed p hp v).1 = ((hurkensIdx p hp).symm v).1 := by
  unfold hpEmbed; rfl

theorem hpEmbed_injective (p : ℕ) (hp : 1 ≤ p) : Function.Injective (hpEmbed p hp) := by
  intro a b h
  have hv : (hpEmbed p hp a).1 = (hpEmbed p hp b).1 := congrArg Fin.val h
  exact (hurkensIdx p hp).symm.injective (Fin.ext hv)

theorem hpEmbed_ne_hpU (p : ℕ) (hp : 1 ≤ p) (v : HurkensVert p) : hpEmbed p hp v ≠ hpU p := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [hpEmbed, hpU] at hv
  have := ((hurkensIdx p hp).symm v).2
  omega

theorem hpVert_hpU (p : ℕ) (hp : 1 ≤ p) : hpVert p hp (hpU p) = none := by
  unfold hpVert
  exact dite_eq_right (by dsimp [hpU]; omega)

theorem hpVert_hpEmbed (p : ℕ) (hp : 1 ≤ p) (v : HurkensVert p) :
    hpVert p hp (hpEmbed p hp v) = some v := by
  unfold hpVert hpEmbed
  have hlt : ((hurkensIdx p hp).symm v).1 < 2 ^ (p + 1) - 1 := ((hurkensIdx p hp).symm v).2
  rw [dite_eq_left hlt]
  simp

theorem hpEmbed_left (p : ℕ) (hp : 1 ≤ p) : hpEmbed p hp (hurkensLeft p) = hpStart p := by
  have h0 : 0 < 2 ^ (p + 1) - 1 := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := p); omega
  have hsym : (hurkensIdx p hp).symm (hurkensLeft p) = ⟨0, h0⟩ :=
    (hurkensIdx p hp).symm_apply_eq.mpr (hurkensIdx_zero p hp).symm
  exact Fin.ext (by simp [hpEmbed, hpStart, hsym])

theorem hpVert_eq_none_iff (p : ℕ) (hp : 1 ≤ p) (x : Fin (2 ^ (p + 1))) :
    hpVert p hp x = none ↔ x = hpU p := by
  unfold hpVert
  by_cases h : x.1 < 2 ^ (p + 1) - 1
  · rw [dite_eq_left h]
    exact ⟨fun hc ↦ absurd hc (Option.some_ne_none _),
      fun hx ↦ by subst hx; dsimp [hpU] at h; omega⟩
  · rw [dite_eq_right h]
    exact ⟨fun _ ↦ Fin.ext (by have := x.2; dsimp [hpU]; omega), fun _ ↦ rfl⟩

theorem hpVert_eq_some_iff (p : ℕ) (hp : 1 ≤ p) (x : Fin (2 ^ (p + 1))) (v : HurkensVert p) :
    hpVert p hp x = some v ↔ x = hpEmbed p hp v := by
  constructor
  · intro h
    unfold hpVert at h
    by_cases hlt : x.1 < 2 ^ (p + 1) - 1
    · rw [dite_eq_left hlt, Option.some.injEq] at h
      have hsym : (hurkensIdx p hp).symm v = ⟨x.1, hlt⟩ :=
        (hurkensIdx p hp).symm_apply_eq.mpr h.symm
      exact Fin.ext (by simp [hpEmbed, hsym])
    · rw [dite_eq_right hlt] at h; exact absurd h.symm (Option.some_ne_none _)
  · rintro rfl; exact hpVert_hpEmbed p hp v

theorem hpVert_cases (p : ℕ) (hp : 1 ≤ p) (x : Fin (2 ^ (p + 1))) :
    x = hpU p ∨ ∃ v : HurkensVert p, x = hpEmbed p hp v := by
  cases h : hpVert p hp x with
  | none => exact Or.inl ((hpVert_eq_none_iff p hp x).mp h)
  | some v => exact Or.inr ⟨v, (hpVert_eq_some_iff p hp x v).mp h⟩

/-! ### Complete metric, unblocked graph, blocked edges, and `hurkensPlusInstance` -/

/-- Auxiliary real edge cost for `G_p^+`. -/
private noncomputable def hpCostAux (p : ℕ) (hp : 1 ≤ p) (x y : Fin (2 ^ (p + 1))) : ℝ := by
  classical
  exact if x = y then 0
    else match hpVert p hp x, hpVert p hp y with
      | none, _ => 1
      | _, none => 1
      | some a, some b => if (hurkensGraph p).Adj a b then 1 else 2

private theorem hpCostAux_nonneg (p : ℕ) (hp : 1 ≤ p) (x y : Fin (2 ^ (p + 1))) :
    0 ≤ hpCostAux p hp x y := by
  classical
  unfold hpCostAux
  split_ifs
  · exact le_rfl
  · cases hpVert p hp x <;> cases hpVert p hp y <;> dsimp only
    · exact zero_le_one
    · exact zero_le_one
    · exact zero_le_one
    · split_ifs <;> norm_num

private theorem hpCostAux_ge_one (p : ℕ) (hp : 1 ≤ p) {x y : Fin (2 ^ (p + 1))} (hne : x ≠ y) :
    1 ≤ hpCostAux p hp x y := by
  classical
  unfold hpCostAux
  rw [ite_eq_right hne]
  cases hpVert p hp x <;> cases hpVert p hp y <;> dsimp only
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · split_ifs <;> norm_num

private theorem hpCostAux_le_two (p : ℕ) (hp : 1 ≤ p) (x y : Fin (2 ^ (p + 1))) :
    hpCostAux p hp x y ≤ 2 := by
  classical
  unfold hpCostAux
  split_ifs
  · norm_num
  · cases hpVert p hp x <;> cases hpVert p hp y <;> dsimp only
    · norm_num
    · norm_num
    · norm_num
    · split_ifs <;> norm_num

/-- Complete metric on `G_p^+`: edges of `G_p` and all edges incident to `u` have cost `1`; all
other distinct pairs have cost `2`. -/
noncomputable def hurkensPlusMetric (p : ℕ) (hp : 1 ≤ p) :
    CompleteMetricGraph (Fin (2 ^ (p + 1))) where
  cost := hpCostAux p hp
  cost_nonneg := hpCostAux_nonneg p hp
  cost_self x := by classical simp [hpCostAux]
  cost_symm x y := by
    classical
    unfold hpCostAux
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      rw [ite_eq_right hxy, ite_eq_right hyx]
      cases hpVert p hp x <;> cases hpVert p hp y <;> try rfl
      · rename_i a b
        dsimp only
        by_cases hadj : (hurkensGraph p).Adj a b
        · rw [ite_eq_left hadj, ite_eq_left hadj.symm]
        · have hnot : ¬ (hurkensGraph p).Adj b a := fun h ↦ hadj h.symm
          rw [ite_eq_right hadj, ite_eq_right hnot]
  cost_triangle x y z := by
    by_cases hxz : x = z
    · subst hxz
      have h0 : hpCostAux p hp x x = 0 := by classical simp [hpCostAux]
      linarith [hpCostAux_nonneg p hp x y, hpCostAux_nonneg p hp y x]
    · by_cases hxy : x = y
      · subst hxy
        have h0 : hpCostAux p hp x x = 0 := by classical simp [hpCostAux]
        linarith
      · by_cases hyz : y = z
        · subst hyz
          have h0 : hpCostAux p hp y y = 0 := by classical simp [hpCostAux]
          linarith
        · linarith [hpCostAux_ge_one p hp hxy, hpCostAux_ge_one p hp hyz, hpCostAux_le_two p hp x z]

theorem hurkensPlusMetric_ge_one (p : ℕ) (hp : 1 ≤ p) {x y : Fin (2 ^ (p + 1))} (hne : x ≠ y) :
    1 ≤ (hurkensPlusMetric p hp).cost x y :=
  hpCostAux_ge_one p hp hne

theorem hurkensPlusMetric_hpU (p : ℕ) (hp : 1 ≤ p) {x : Fin (2 ^ (p + 1))} (hne : hpU p ≠ x) :
    (hurkensPlusMetric p hp).cost (hpU p) x = 1 := by
  classical
  change hpCostAux p hp (hpU p) x = 1
  unfold hpCostAux
  rw [ite_eq_right hne, hpVert_hpU]

theorem hurkensPlusMetric_hpEmbed_adj (p : ℕ) (hp : 1 ≤ p) {a b : HurkensVert p}
    (hab : (hurkensGraph p).Adj a b) :
    (hurkensPlusMetric p hp).cost (hpEmbed p hp a) (hpEmbed p hp b) = 1 := by
  classical
  have hne : hpEmbed p hp a ≠ hpEmbed p hp b := fun h ↦
    (hurkensGraph p).loopless.irrefl a (hpEmbed_injective p hp h ▸ hab)
  change hpCostAux p hp (hpEmbed p hp a) (hpEmbed p hp b) = 1
  unfold hpCostAux
  rw [ite_eq_right hne, hpVert_hpEmbed, hpVert_hpEmbed]
  dsimp only
  rw [ite_eq_left hab]

/-- The unblocked subgraph of `G_p^+`: edges of `G_p` plus `{u, l_p}`. -/
noncomputable def hurkensPlusUnblocked (p : ℕ) (hp : 1 ≤ p) : SimpleGraph (Fin (2 ^ (p + 1))) where
  Adj x y :=
    (x = hpU p ∧ y = hpStart p) ∨ (x = hpStart p ∧ y = hpU p) ∨
    ∃ a b : HurkensVert p, x = hpEmbed p hp a ∧ y = hpEmbed p hp b ∧ (hurkensGraph p).Adj a b
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, hab⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨b, a, rfl, rfl, hab.symm⟩)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨a, b, h1, h2, hab⟩
    · exact hpU_ne_hpStart p (h1.symm.trans h2)
    · exact hpU_ne_hpStart p (h2.symm.trans h1)
    · exact (hurkensGraph p).loopless.irrefl a (hpEmbed_injective p hp (h1.symm.trans h2) ▸ hab)⟩

theorem hpUnblocked_adj_start_u (p : ℕ) (hp : 1 ≤ p) :
    (hurkensPlusUnblocked p hp).Adj (hpStart p) (hpU p) :=
  Or.inr (Or.inl ⟨rfl, rfl⟩)

theorem hpUnblocked_adj_u_start (p : ℕ) (hp : 1 ≤ p) :
    (hurkensPlusUnblocked p hp).Adj (hpU p) (hpStart p) :=
  Or.inl ⟨rfl, rfl⟩

theorem hurkensPlusUnblocked_adj_iff (p : ℕ) (hp : 1 ≤ p) (x y : Fin (2 ^ (p + 1))) :
    (hurkensPlusUnblocked p hp).Adj x y ↔
      (x = hpU p ∧ y = hpStart p) ∨ (x = hpStart p ∧ y = hpU p) ∨
      ∃ a b : HurkensVert p, x = hpEmbed p hp a ∧ y = hpEmbed p hp b ∧
        (hurkensGraph p).Adj a b :=
  Iff.rfl

theorem hurkensPlusMetric_of_unblocked (p : ℕ) (hp : 1 ≤ p)
    {x y : Fin (2 ^ (p + 1))} (h : (hurkensPlusUnblocked p hp).Adj x y) :
    (hurkensPlusMetric p hp).cost x y = 1 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, hab⟩
  · exact hurkensPlusMetric_hpU p hp (hpU_ne_hpStart p)
  · rw [(hurkensPlusMetric p hp).cost_symm]
    exact hurkensPlusMetric_hpU p hp (hpU_ne_hpStart p)
  · exact hurkensPlusMetric_hpEmbed_adj p hp hab

theorem hpUnblocked_adj_embed (p : ℕ) (hp : 1 ≤ p) {a b : HurkensVert p}
    (hab : (hurkensGraph p).Adj a b) :
    (hurkensPlusUnblocked p hp).Adj (hpEmbed p hp a) (hpEmbed p hp b) :=
  Or.inr (Or.inr ⟨a, b, rfl, rfl, hab⟩)

/-- The blocked edges of `G_p^+`: every edge of the complete graph not in `hurkensPlusUnblocked`. -/
noncomputable def hurkensPlusBlocked (p : ℕ) (hp : 1 ≤ p) : SimpleGraph (Fin (2 ^ (p + 1))) where
  Adj x y := x ≠ y ∧ ¬ (hurkensPlusUnblocked p hp).Adj x y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h2 ↦ h.2 h2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem hurkensPlusBlocked_compl (p : ℕ) (hp : 1 ≤ p) :
    (hurkensPlusBlocked p hp)ᶜ = hurkensPlusUnblocked p hp := by
  ext x y
  change (x ≠ y ∧ ¬ (x ≠ y ∧ ¬ (hurkensPlusUnblocked p hp).Adj x y)) ↔
    (hurkensPlusUnblocked p hp).Adj x y
  constructor
  · rintro ⟨hne, hnot⟩
    by_contra h
    exact hnot ⟨hne, h⟩
  · intro h
    exact ⟨(hurkensPlusUnblocked p hp).ne_of_adj h, fun h2 ↦ h2.2 h⟩

private theorem hurkensPlusUnblocked_connected (p : ℕ) (hp : 1 ≤ p) :
    (hurkensPlusUnblocked p hp).Connected := by
  have hwalk : ∀ a b : HurkensVert p,
      (hurkensPlusUnblocked p hp).Reachable (hpEmbed p hp a) (hpEmbed p hp b) := by
    intro a b
    obtain ⟨W⟩ := hurkensGraph_connected p a b
    induction W with
    | nil => exact Reachable.refl _
    | @cons x y z hxy q ih =>
      exact (hpUnblocked_adj_embed p hp hxy).reachable.trans ih
  have hreach_start : ∀ x : Fin (2 ^ (p + 1)),
      (hurkensPlusUnblocked p hp).Reachable (hpStart p) x := by
    intro x
    rcases hpVert_cases p hp x with rfl | ⟨v, rfl⟩
    · exact (hpUnblocked_adj_start_u p hp).reachable
    · rw [← hpEmbed_left p hp]
      exact hwalk (hurkensLeft p) v
  refine ⟨fun x y ↦ (hreach_start x).symm.trans (hreach_start y)⟩

/-- The tightness CCTP instance `G_p^+` on `2^(p+1)` vertices starting at `l_p`. -/
noncomputable def hurkensPlusInstance (p : ℕ) (hp : 1 ≤ p) : CCTPInstance (Fin (2 ^ (p + 1))) where
  metric := hurkensPlusMetric p hp
  blocked := hurkensPlusBlocked p hp
  start := hpStart p
  unblocked_connected := by
    rw [hurkensPlusBlocked_compl]
    exact hurkensPlusUnblocked_connected p hp

theorem hurkensPlusInstance_unblockedGraph (p : ℕ) (hp : 1 ≤ p) :
    (hurkensPlusInstance p hp).unblockedGraph = hurkensPlusUnblocked p hp :=
  hurkensPlusBlocked_compl p hp

theorem hurkensPlusInstance_edgeWeight_of_unblocked (p : ℕ) (hp : 1 ≤ p)
    {x y : Fin (2 ^ (p + 1))} (h : (hurkensPlusUnblocked p hp).Adj x y) :
    (hurkensPlusInstance p hp).edgeWeight s(x, y) = 1 := by
  change (hurkensPlusMetric p hp).cost x y = 1
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, hab⟩
  · exact hurkensPlusMetric_hpU p hp (hpU_ne_hpStart p)
  · rw [(hurkensPlusMetric p hp).cost_symm]
    exact hurkensPlusMetric_hpU p hp (hpU_ne_hpStart p)
  · exact hurkensPlusMetric_hpEmbed_adj p hp hab

/-! ### Exact blocked-edge count `k_p = 2 * (2^p - 1)^2` -/

/-- The single unblocked edge `{u, l_p}` of `G_p^+`. -/
private noncomputable def hpEdgeU (p : ℕ) : Sym2 (Fin (2 ^ (p + 1))) :=
  s(hpU p, hpStart p)

/-- The `i`-th lower base edge `{b_i, b_{i+1}}` of `G_p^+`. -/
private noncomputable def hpEdgeB (p : ℕ) (hp : 1 ≤ p) (i : Fin (2 ^ p - 1)) :
    Sym2 (Fin (2 ^ (p + 1))) :=
  s(hpEmbed p hp (.lower ⟨i.1, by omega⟩), hpEmbed p hp (.lower ⟨i.1 + 1, by omega⟩))

/-- The `i`-th left apex edge `{b_i, a_i}` of `G_p^+`. -/
private noncomputable def hpEdgeL (p : ℕ) (hp : 1 ≤ p) (i : Fin (2 ^ p - 1)) :
    Sym2 (Fin (2 ^ (p + 1))) :=
  s(hpEmbed p hp (.lower ⟨i.1, by omega⟩), hpEmbed p hp (.upper i))

/-- The `i`-th right apex edge `{a_i, b_{i+1}}` of `G_p^+`. -/
private noncomputable def hpEdgeR (p : ℕ) (hp : 1 ≤ p) (i : Fin (2 ^ p - 1)) :
    Sym2 (Fin (2 ^ (p + 1))) :=
  s(hpEmbed p hp (.upper i), hpEmbed p hp (.lower ⟨i.1 + 1, by omega⟩))

private theorem hpEdgeB_inj (p : ℕ) (hp : 1 ≤ p) : Function.Injective (hpEdgeB p hp) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have := hpEmbed_injective p hp h1
    simp only [HurkensVert.lower.injEq, Fin.ext_iff] at this
    exact Fin.ext this
  · have h1' := hpEmbed_injective p hp h1
    have h2' := hpEmbed_injective p hp h2
    simp only [HurkensVert.lower.injEq, Fin.ext_iff] at h1' h2'
    omega

private theorem hpEdgeL_inj (p : ℕ) (hp : 1 ≤ p) : Function.Injective (hpEdgeL p hp) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact HurkensVert.upper.inj (hpEmbed_injective p hp h2)
  · exact absurd (hpEmbed_injective p hp h1) (by simp)

private theorem hpEdgeR_inj (p : ℕ) (hp : 1 ≤ p) : Function.Injective (hpEdgeR p hp) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact HurkensVert.upper.inj (hpEmbed_injective p hp h1)
  · exact absurd (hpEmbed_injective p hp h1) (by simp)

private theorem hpEdge_disjoint_sets (p : ℕ) (hp : 1 ≤ p) :
    let S_B := Finset.univ.image (hpEdgeB p hp)
    let S_L := Finset.univ.image (hpEdgeL p hp)
    let S_R := Finset.univ.image (hpEdgeR p hp)
    Disjoint S_B S_L ∧ Disjoint S_B S_R ∧ Disjoint S_L S_R ∧ hpEdgeU p ∉ S_B ∪ S_L ∪ S_R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, -, h⟩ := Finset.mem_image.mp h2
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
      exact absurd (hpEmbed_injective p hp h2) (by simp)
  · rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, -, h⟩ := Finset.mem_image.mp h2
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      exact absurd (hpEmbed_injective p hp h1) (by simp)
  · rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, -, h⟩ := Finset.mem_image.mp h2
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact absurd (hpEmbed_injective p hp h1) (by simp)
    · have h1' := hpEmbed_injective p hp h1
      have h2' := hpEmbed_injective p hp h2
      simp only [HurkensVert.upper.injEq, HurkensVert.lower.injEq, Fin.ext_iff] at h1' h2'
      omega
  · intro h
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h
    rcases h with (⟨i, hi⟩ | ⟨i, hi⟩) | ⟨i, hi⟩ <;>
      (rcases Sym2.eq_iff.mp hi with ⟨h1, _⟩ | ⟨_, h2⟩
       · exact hpEmbed_ne_hpU p hp _ h1
       · exact hpEmbed_ne_hpU p hp _ h2)

/-- Exact number of unblocked edges in `G_p^+`: `1 + 3 * (2^p - 1)`. -/
theorem hurkensPlusUnblocked_card_edges (p : ℕ) (hp : 1 ≤ p) :
    (hurkensPlusUnblocked p hp).edgeSet.ncard = 1 + 3 * (2 ^ p - 1) := by
  classical
  set S_B := Finset.univ.image (hpEdgeB p hp)
  set S_L := Finset.univ.image (hpEdgeL p hp)
  set S_R := Finset.univ.image (hpEdgeR p hp)
  obtain ⟨hdisj_BL, hdisj_BR, hdisj_LR, heU_not⟩ := hpEdge_disjoint_sets p hp
  have hset : (hurkensPlusUnblocked p hp).edgeFinset = insert (hpEdgeU p) (S_B ∪ S_L ∪ S_R) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset]
      change (hurkensPlusUnblocked p hp).Adj x y ↔ s(x, y) ∈ insert (hpEdgeU p) (S_B ∪ S_L ∪ S_R)
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        S_B, S_L, S_R, hpEdgeU, hpEdgeB, hpEdgeL, hpEdgeR]
      constructor
      · intro h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, hab⟩
        · exact Or.inl rfl
        · exact Or.inl Sym2.eq_swap
        · right
          cases a with
          | lower i =>
            cases b with
            | lower j =>
              rcases hab with h1 | h2
              · left; left
                have hi' : i.1 < 2 ^ p - 1 := by omega
                refine ⟨⟨i.1, hi'⟩, ?_⟩
                have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h1.symm
                have hi_eq : (⟨i.1, by omega⟩ : Fin (2 ^ p)) = i := Fin.ext rfl
                rw [hj, hi_eq]
              · left; left
                have hj' : j.1 < 2 ^ p - 1 := by omega
                refine ⟨⟨j.1, hj'⟩, ?_⟩
                have hi : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h2.symm
                have hj_eq : (⟨j.1, by omega⟩ : Fin (2 ^ p)) = j := Fin.ext rfl
                rw [hi, hj_eq, Sym2.eq_swap]
            | upper j =>
              rcases hab with h1 | h2
              · left; right
                refine ⟨j, ?_⟩
                have hi : i = ⟨j.1, by omega⟩ := Fin.ext h1
                rw [hi]
              · right
                refine ⟨j, ?_⟩
                have hi : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h2
                rw [hi, Sym2.eq_swap]
          | upper i =>
            cases b with
            | lower j =>
              rcases hab with h1 | h2
              · left; right
                refine ⟨i, ?_⟩
                have hj : j = ⟨i.1, by omega⟩ := Fin.ext h1
                rw [hj, Sym2.eq_swap]
              · right
                refine ⟨i, ?_⟩
                have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h2
                rw [hj]
            | upper _ => exact False.elim hab
      · intro h
        rcases h with hU | ((⟨i, hB⟩ | ⟨i, hL⟩) | ⟨i, hR⟩)
        · rcases Sym2.eq_iff.mp hU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · rcases Sym2.eq_iff.mp hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr ⟨_, _, rfl, rfl, Or.inl rfl⟩)
          · exact Or.inr (Or.inr ⟨_, _, rfl, rfl, Or.inr rfl⟩)
        · rcases Sym2.eq_iff.mp hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr ⟨_, _, rfl, rfl, Or.inl rfl⟩)
          · exact Or.inr (Or.inr ⟨_, _, rfl, rfl, Or.inl rfl⟩)
        · rcases Sym2.eq_iff.mp hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr ⟨_, _, rfl, rfl, Or.inr rfl⟩)
          · exact Or.inr (Or.inr ⟨_, _, rfl, rfl, Or.inr rfl⟩)
  have hncard : (hurkensPlusUnblocked p hp).edgeSet.ncard =
      (hurkensPlusUnblocked p hp).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hncard, hset, Finset.card_insert_of_notMem heU_not,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_BR, hdisj_LR⟩),
    Finset.card_union_of_disjoint hdisj_BL,
    Finset.card_image_of_injective _ (hpEdgeB_inj p hp),
    Finset.card_image_of_injective _ (hpEdgeL_inj p hp),
    Finset.card_image_of_injective _ (hpEdgeR_inj p hp), Finset.card_univ, Fintype.card_fin]
  omega

/-- Exact count of blocked edges in `G_p^+`: `k_p = 2 * (2^p - 1)^2`. -/
theorem hurkensPlusInstance_blocked_ncard (p : ℕ) (hp : 1 ≤ p) :
    (hurkensPlusInstance p hp).blocked.edgeSet.ncard = 2 * (2 ^ p - 1) ^ 2 := by
  classical
  have hdisj : Disjoint (hurkensPlusBlocked p hp).edgeFinset
      (hurkensPlusUnblocked p hp).edgeFinset := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [SimpleGraph.mem_edgeFinset] at h1 h2
    induction e using Sym2.ind with
    | _ x y => exact h1.2 h2
  have hunion : (hurkensPlusBlocked p hp).edgeFinset ∪ (hurkensPlusUnblocked p hp).edgeFinset =
      (⊤ : SimpleGraph (Fin (2 ^ (p + 1)))).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
      change (x ≠ y ∧ ¬ (hurkensPlusUnblocked p hp).Adj x y) ∨
        (hurkensPlusUnblocked p hp).Adj x y ↔ x ≠ y
      constructor
      · rintro (⟨hne, _⟩ | hadj)
        · exact hne
        · exact (hurkensPlusUnblocked p hp).ne_of_adj hadj
      · intro hne
        by_cases h : (hurkensPlusUnblocked p hp).Adj x y
        · exact Or.inr h
        · exact Or.inl ⟨hne, h⟩
  have htop : (⊤ : SimpleGraph (Fin (2 ^ (p + 1)))).edgeFinset.card =
      (2 ^ (p + 1)).choose 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hsum : (hurkensPlusBlocked p hp).edgeFinset.card +
      (hurkensPlusUnblocked p hp).edgeFinset.card = (2 ^ (p + 1)).choose 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, htop]
  have hchoose : (2 ^ (p + 1)).choose 2 = 2 ^ p * (2 ^ (p + 1) - 1) := by
    rw [Nat.choose_two_right, pow_succ]
    have hmul : 2 ^ p * 2 * (2 ^ p * 2 - 1) = 2 * (2 ^ p * (2 ^ p * 2 - 1)) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
  have hunb : (hurkensPlusUnblocked p hp).edgeFinset.card = 1 + 3 * (2 ^ p - 1) := by
    have := hurkensPlusUnblocked_card_edges p hp
    rwa [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at this
  have hblk_eq : (hurkensPlusInstance p hp).blocked.edgeSet.ncard =
      (hurkensPlusBlocked p hp).edgeFinset.card := by
    change (hurkensPlusBlocked p hp).edgeSet.ncard = _
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hblk_eq]
  have hpos : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hpow : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ]; ring
  zify [hpos, show 1 ≤ 2 ^ (p + 1) by omega] at hsum hchoose hunb ⊢
  nlinarith

/-! ### Exact optimal tour cost `OPT(G_p^+) = 2 + 3 * (2^p - 1)` -/

/-- Number of edges in a walk `W` crossing a 2-coloring `P : V → Bool`. -/
private def cutCrossings {V : Type*} {G : SimpleGraph V} (P : V → Bool) :
    ∀ {a b : V}, G.Walk a b → ℕ
  | _, _, Walk.nil => 0
  | a, _, Walk.cons (v := c) _ q => (if P a ≠ P c then 1 else 0) + cutCrossings P q

private theorem cutCrossings_mod_two {V : Type*} {G : SimpleGraph V} (P : V → Bool) :
    ∀ {a b : V} (W : G.Walk a b), cutCrossings P W % 2 = if P a = P b then 0 else 1
  | _, _, Walk.nil => by simp [cutCrossings]
  | a, b, Walk.cons (v := c) _ q => by
    have ih := cutCrossings_mod_two P q
    simp only [cutCrossings]
    cases ha : P a <;> cases hc : P c <;> cases hb : P b <;> simp_all <;> omega

private theorem cutCrossings_pos_of_mem_support {V : Type*} {G : SimpleGraph V} (P : V → Bool) :
    ∀ {a b : V} (W : G.Walk a b) {x : V}, x ∈ W.support → P x ≠ P a → 1 ≤ cutCrossings P W
  | a, _, Walk.nil, x, hx, hne => by
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact absurd (hx ▸ rfl) hne
  | a, _, Walk.cons (v := c) _ q, x, hx, hne => by
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact absurd rfl hne
    · simp only [cutCrossings]
      by_cases hac : P a = P c
      · have ih := cutCrossings_pos_of_mem_support P q hx' (hac ▸ hne)
        omega
      · rw [ite_eq_left hac]; omega

private theorem two_le_cutCrossings {V : Type*} {G : SimpleGraph V} (P : V → Bool)
    {s : V} (W : G.Walk s s) {x : V} (hx : x ∈ W.support) (hne : P x ≠ P s) :
    2 ≤ cutCrossings P W := by
  have hmod := cutCrossings_mod_two P W
  simp only [ite_true] at hmod
  have hpos := cutCrossings_pos_of_mem_support P W hx hne
  omega

private theorem cutCrossings_le_sum_count {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : V → Bool) (E : Finset (Sym2 V))
    (hE : ∀ a b : V, G.Adj a b → P a ≠ P b → s(a, b) ∈ E) :
    ∀ {a b : V} (W : G.Walk a b), cutCrossings P W ≤ ∑ e ∈ E, W.edges.count e
  | _, _, Walk.nil => by simp [cutCrossings]
  | a, _, Walk.cons (v := c) hab q => by
    have ih := cutCrossings_le_sum_count P E hE q
    simp only [cutCrossings, Walk.edges_cons, List.count_cons]
    by_cases hne : P a ≠ P c
    · rw [ite_eq_left hne]
      have hmem : s(a, c) ∈ E := hE a c hab hne
      have hsplit : ∑ e ∈ E, (q.edges.count e + if s(a, c) == e then 1 else 0) =
          (∑ e ∈ E, q.edges.count e) + ∑ e ∈ E, (if s(a, c) == e then 1 else 0) :=
        Finset.sum_add_distrib
      rw [hsplit]
      have h1 : 1 ≤ ∑ e ∈ E, (if s(a, c) == e then 1 else 0) := by
        have hle := Finset.single_le_sum (f := fun e ↦ if s(a, c) == e then 1 else 0)
          (fun _ _ ↦ Nat.zero_le _) hmem
        simpa using hle
      omega
    · rw [ite_eq_right hne, zero_add]
      exact ih.trans (Finset.sum_le_sum fun e _ ↦ Nat.le_add_right _ _)

private theorem sum_count_le_length {α : Type*} [DecidableEq α] (L : List α) (S : Finset α) :
    ∑ e ∈ S, L.count e ≤ L.length := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib]
    have h1 : (∑ e ∈ S, if a == e then 1 else 0) ≤ 1 := by
      by_cases ha : a ∈ S
      · rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [beq_iff_eq, Ne.symm hba]
        · intro h; exact absurd ha h
      · rw [Finset.sum_eq_zero]
        · omega
        · intro b hb
          have hne : a ≠ b := fun h ↦ ha (h ▸ hb)
          simp [beq_iff_eq, hne]
    omega

private theorem hpUnblocked_adj_low_upp (p : ℕ) (hp : 1 ≤ p) (k : ℕ) (hk : k + 1 < 2 ^ p) :
    (hurkensPlusUnblocked p hp).Adj
      (hpEmbed p hp (.lower ⟨k, by omega⟩)) (hpEmbed p hp (.upper ⟨k, by omega⟩)) :=
  hpUnblocked_adj_embed p hp (Or.inl rfl)

private theorem hpUnblocked_adj_upp_low (p : ℕ) (hp : 1 ≤ p) (k : ℕ) (hk : k + 1 < 2 ^ p) :
    (hurkensPlusUnblocked p hp).Adj
      (hpEmbed p hp (.upper ⟨k, by omega⟩)) (hpEmbed p hp (.lower ⟨k + 1, hk⟩)) :=
  hpUnblocked_adj_embed p hp (Or.inr rfl)

private theorem hpEmbed_lower_zero (p : ℕ) (hp : 1 ≤ p) :
    hpEmbed p hp (.lower ⟨0, Nat.two_pow_pos p⟩) = hpEmbed p hp (hurkensLeft p) := rfl

private theorem hpEmbed_lower_last (p : ℕ) (hp : 1 ≤ p) :
    hpEmbed p hp (.lower ⟨2 ^ p - 1, Nat.sub_lt (Nat.two_pow_pos p) Nat.one_pos⟩) =
      hpEmbed p hp (hurkensRight p) := rfl

/-- Build the zig-zag walk from `lower 0` to `lower k` in `hurkensPlusUnblocked p hp`. -/
private noncomputable def hpZigZagWalk (p : ℕ) (hp : 1 ≤ p) :
    ∀ (k : ℕ) (hk : k < 2 ^ p),
      (hurkensPlusUnblocked p hp).Walk (hpEmbed p hp (.lower ⟨0, Nat.two_pow_pos p⟩))
        (hpEmbed p hp (.lower ⟨k, hk⟩))
  | 0, _ => Walk.nil
  | k + 1, hk =>
    (hpZigZagWalk p hp k (by omega)).append
      (Walk.cons (hpUnblocked_adj_low_upp p hp k hk) (hpUnblocked_adj_upp_low p hp k hk).toWalk)

private theorem hpZigZagWalk_spec (p : ℕ) (hp : 1 ≤ p) :
    ∀ (k : ℕ) (hk : k < 2 ^ p),
      walkLength (hurkensPlusInstance p hp).edgeWeight (hpZigZagWalk p hp k hk) = (2 * k : ℝ) ∧
      (∀ i : Fin (2 ^ p), i.1 ≤ k →
        hpEmbed p hp (.lower i) ∈ (hpZigZagWalk p hp k hk).support) ∧
      (∀ i : Fin (2 ^ p - 1), i.1 < k →
        hpEmbed p hp (.upper i) ∈ (hpZigZagWalk p hp k hk).support)
  | 0, _ => by
    refine ⟨by simp [hpZigZagWalk], fun i hi ↦ ?_, fun i hi ↦ by omega⟩
    have : i = ⟨0, Nat.two_pow_pos p⟩ := Fin.ext (by dsimp; omega)
    subst this; simp [hpZigZagWalk]
  | k + 1, hk => by
    obtain ⟨hlen, hlow, hupp⟩ := hpZigZagWalk_spec p hp k (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [hpZigZagWalk, walkLength_append, hlen, walkLength_cons,
        SimpleGraph.Adj.toWalk, walkLength_cons, walkLength_nil,
        hurkensPlusInstance_edgeWeight_of_unblocked p hp (hpUnblocked_adj_low_upp p hp k hk),
        hurkensPlusInstance_edgeWeight_of_unblocked p hp (hpUnblocked_adj_upp_low p hp k hk)]
      push_cast; ring
    · intro i hi
      rw [hpZigZagWalk, Walk.mem_support_append_iff]
      by_cases hle : i.1 ≤ k
      · exact Or.inl (hlow i hle)
      · right
        have heq : i = ⟨k + 1, hk⟩ := Fin.ext (by dsimp; omega)
        rw [heq]
        simp [SimpleGraph.Adj.toWalk]
    · intro i hi
      rw [hpZigZagWalk, Walk.mem_support_append_iff]
      by_cases hlt : i.1 < k
      · exact Or.inl (hupp i hlt)
      · right
        have heq : i = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]
        simp [SimpleGraph.Adj.toWalk]

private theorem optTourCost_congr {V : Type*} {G₁ G₂ : SimpleGraph V} {w : Sym2 V → ℝ}
    {s₁ s₂ : V} (hG : G₁ = G₂) (hs : s₁ = s₂) :
    optTourCost G₁ w s₁ = optTourCost G₂ w s₂ := by
  subst hG; subst hs; rfl

theorem hurkensPlusInstance_start (p : ℕ) (hp : 1 ≤ p) :
    (hurkensPlusInstance p hp).start = hpStart p := by
  unfold hurkensPlusInstance; rfl

theorem hurkensPlusInstance_metric (p : ℕ) (hp : 1 ≤ p) :
    (hurkensPlusInstance p hp).metric = hurkensPlusMetric p hp := by
  unfold hurkensPlusInstance; rfl

/-- Exact offline optimal tour cost on `G_p^+`: `OPT(G_p^+) = 2 + 3 * (2^p - 1)`. -/
theorem hurkensPlusInstance_opt (p : ℕ) (hp : 1 ≤ p) :
    (hurkensPlusInstance p hp).opt = 2 + 3 * ((2 : ℝ) ^ p - 1) := by
  classical
  set I := hurkensPlusInstance p hp
  have hpos : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  change optTourCost I.unblockedGraph I.edgeWeight I.start = _
  rw [optTourCost_congr (hurkensPlusInstance_unblockedGraph p hp) (hurkensPlusInstance_start p hp)]
  apply le_antisymm
  · -- Upper bound: walk `l_p → u → l_p`, zig-zag to `r_p`, return along lower edges to `l_p`.
    let wU : (hurkensPlusUnblocked p hp).Walk (hpStart p) (hpStart p) :=
      (hpUnblocked_adj_start_u p hp).toWalk.append (hpUnblocked_adj_start_u p hp).toWalk.reverse
    let embHom : hurkensGraph p →g hurkensPlusUnblocked p hp :=
      ⟨hpEmbed p hp, fun hab ↦ hpUnblocked_adj_embed p hp hab⟩
    let wZZ : (hurkensPlusUnblocked p hp).Walk (hpStart p) (hpEmbed p hp (hurkensRight p)) :=
      (hpZigZagWalk p hp (2 ^ p - 1) (Nat.sub_lt (Nat.two_pow_pos p) Nat.one_pos)).copy
        ((hpEmbed_lower_zero p hp).trans (hpEmbed_left p hp)) (hpEmbed_lower_last p hp)
    let wRet : (hurkensPlusUnblocked p hp).Walk (hpEmbed p hp (hurkensRight p)) (hpStart p) :=
      ((hurkensShortestWalk p (hurkensRight p) (hurkensLeft p)).map embHom).copy
        rfl (hpEmbed_left p hp)
    let W0 : (hurkensPlusUnblocked p hp).Walk (hpStart p) (hpStart p) :=
      wU.append (wZZ.append wRet)
    have hcov : IsCoveringWalk (hurkensPlusUnblocked p hp) (hpStart p) W0 := by
      intro x
      rcases hpVert_cases p hp x with rfl | ⟨v, rfl⟩
      · rw [Walk.mem_support_append_iff]; left
        rw [Walk.mem_support_append_iff]; left
        simp [SimpleGraph.Adj.toWalk]
      · rw [Walk.mem_support_append_iff]; right
        rw [Walk.mem_support_append_iff]; left
        dsimp only [wZZ]
        rw [Walk.support_copy]
        have hspec := hpZigZagWalk_spec p hp (2 ^ p - 1)
          (Nat.sub_lt (Nat.two_pow_pos p) Nat.one_pos)
        cases v with
        | lower i => exact hspec.2.1 i (by omega)
        | upper i => exact hspec.2.2 i (by omega)
    have hlen_map_emb : ∀ {a b : HurkensVert p} (q : (hurkensGraph p).Walk a b),
        walkLength I.edgeWeight (q.map embHom) = walkLength (fun _ ↦ (1 : ℝ)) q := by
      intro a b q
      induction q with
      | nil => rfl
      | @cons u v w huv r ih =>
        rw [Walk.map_cons, walkLength_cons, walkLength_cons]
        change I.edgeWeight s(hpEmbed p hp u, hpEmbed p hp v) + _ = _
        rw [hurkensPlusInstance_edgeWeight_of_unblocked p hp (hpUnblocked_adj_embed p hp huv), ih]
    have hWlen : walkLength I.edgeWeight W0 = 2 + 3 * ((2 : ℝ) ^ p - 1) := by
      dsimp only [W0, wU, wZZ, wRet]
      rw [walkLength_append, walkLength_append, walkLength_append, walkLength_reverse,
        walkLength_copy, walkLength_copy, hlen_map_emb, walkLength_hurkensShortestWalk,
        (hpZigZagWalk_spec p hp (2 ^ p - 1) (Nat.sub_lt (Nat.two_pow_pos p) Nat.one_pos)).1]
      have hw1 : walkLength I.edgeWeight (hpUnblocked_adj_start_u p hp).toWalk = 1 := by
        simp only [SimpleGraph.Adj.toWalk, walkLength_cons, walkLength_nil, add_zero]
        exact hurkensPlusInstance_edgeWeight_of_unblocked p hp (hpUnblocked_adj_start_u p hp)
      have hd : hurkensDist p (hurkensRight p) (hurkensLeft p) = 2 ^ p - 1 :=
        hurkensDist_right_left p
      rw [hw1, hd, Nat.cast_sub hpos]
      push_cast
      ring
    exact (optTourCost_le (fun _ _ _ ↦ I.metric.cost_nonneg _ _) hcov).trans_eq hWlen
  · -- Lower bound: cut-parity edge counting across `{u, l_p}` and each of the `2^p - 1` triangles.
    refine le_optTourCost (hurkensPlusUnblocked_connected p hp) fun W0 hW0_cov ↦ ?_
    have hW0_len : walkLength I.edgeWeight W0 = (W0.edges.length : ℝ) := by
      have h2 : ∀ {a b : Fin (2 ^ (p + 1))} (q : (hurkensPlusUnblocked p hp).Walk a b),
          walkLength I.edgeWeight q = (q.edges.length : ℝ) := by
        intro a b q
        induction q with
        | nil => simp
        | @cons u v w huv r ih =>
          rw [walkLength_cons, Walk.edges_cons, List.length_cons,
            hurkensPlusInstance_edgeWeight_of_unblocked p hp huv, ih]
          push_cast; ring
      exact h2 W0
    -- Cut 0: isolate `hpU p` → `2 ≤ count (hpEdgeU p)`.
    have hcU : 2 ≤ W0.edges.count (hpEdgeU p) := by
      let P0 : Fin (2 ^ (p + 1)) → Bool := fun x ↦ decide (x = hpU p)
      have h2 := two_le_cutCrossings P0 W0 (hW0_cov (hpU p))
        (by simp [P0, (hpU_ne_hpStart p).symm])
      have hle := cutCrossings_le_sum_count P0 {hpEdgeU p} (fun a b hab hne ↦ by
        rw [Finset.mem_singleton]
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨va, vb, rfl, rfl, _⟩
        · rfl
        · exact Sym2.eq_swap
        · simp [P0, hpEmbed_ne_hpU p hp va, hpEmbed_ne_hpU p hp vb] at hne) W0
      simpa using h2.trans hle
    -- For each triangle `i`, prove `3 ≤ count (hpEdgeL i) + count (hpEdgeR i) + count (hpEdgeB i)`.
    have htri : ∀ i : Fin (2 ^ p - 1),
        3 ≤ W0.edges.count (hpEdgeL p hp i) + W0.edges.count (hpEdgeR p hp i) +
          W0.edges.count (hpEdgeB p hp i) := by
      intro i
      -- Cut 1: isolate apex `upper i` → `2 ≤ count (hpEdgeL i) + count (hpEdgeR i)`.
      have hc1 : 2 ≤ W0.edges.count (hpEdgeL p hp i) + W0.edges.count (hpEdgeR p hp i) := by
        let P1 : Fin (2 ^ (p + 1)) → Bool := fun x ↦ decide (x = hpEmbed p hp (.upper i))
        have hne1 : P1 (hpEmbed p hp (.upper i)) ≠ P1 (hpStart p) := by
          rw [← hpEmbed_left p hp]
          have : hpEmbed p hp (hurkensLeft p) ≠ hpEmbed p hp (.upper i) := fun h ↦
            hurkensLeft_ne_upper p i (hpEmbed_injective p hp h)
          simp [P1, this]
        have h2 := two_le_cutCrossings P1 W0 (hW0_cov (hpEmbed p hp (.upper i))) hne1
        have hneLR : hpEdgeL p hp i ≠ hpEdgeR p hp i := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (hpEmbed_injective p hp h1) (by simp)
          · have h1' := hpEmbed_injective p hp h1
            simp only [HurkensVert.lower.injEq, Fin.ext_iff] at h1'; omega
        have hle := cutCrossings_le_sum_count P1 {hpEdgeL p hp i, hpEdgeR p hp i}
          (fun a b hab hne ↦ by
            rw [Finset.mem_insert, Finset.mem_singleton]
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨va, vb, rfl, rfl, h⟩
            · rw [← hpEmbed_left p hp] at hne
              have h1 : hpU p ≠ hpEmbed p hp (.upper i) := (hpEmbed_ne_hpU p hp _).symm
              have h2 : hpEmbed p hp (hurkensLeft p) ≠ hpEmbed p hp (.upper i) := fun h ↦
                hurkensLeft_ne_upper p i (hpEmbed_injective p hp h)
              simp [P1, h1, h2] at hne
            · rw [← hpEmbed_left p hp] at hne
              have h1 : hpU p ≠ hpEmbed p hp (.upper i) := (hpEmbed_ne_hpU p hp _).symm
              have h2 : hpEmbed p hp (hurkensLeft p) ≠ hpEmbed p hp (.upper i) := fun h ↦
                hurkensLeft_ne_upper p i (hpEmbed_injective p hp h)
              simp [P1, h1, h2] at hne
            · have hcases : va = .upper i ∨ vb = .upper i := by
                by_contra hc; push Not at hc
                have ha' : hpEmbed p hp va ≠ hpEmbed p hp (.upper i) :=
                  fun h0 ↦ hc.1 (hpEmbed_injective p hp h0)
                have hb' : hpEmbed p hp vb ≠ hpEmbed p hp (.upper i) :=
                  fun h0 ↦ hc.2 (hpEmbed_injective p hp h0)
                simp [P1, ha', hb'] at hne
              rcases hcases with rfl | rfl
              · cases vb with
                | lower j =>
                  rcases h with h1 | h2
                  · left
                    have hj : j = ⟨i.1, by omega⟩ := Fin.ext h1
                    rw [hj, Sym2.eq_swap]; rfl
                  · right
                    have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h2
                    rw [hj]; rfl
                | upper _ => exact False.elim h
              · cases va with
                | lower j =>
                  rcases h with h1 | h2
                  · left
                    have hj : j = ⟨i.1, by omega⟩ := Fin.ext h1
                    rw [hj]; rfl
                  · right
                    have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h2
                    rw [hj, Sym2.eq_swap]; rfl
                | upper _ => exact False.elim h) W0
        rw [Finset.sum_pair hneLR] at hle
        exact h2.trans hle
      -- Cut 2: `lower j` (`j > i`) or `upper j` (`j ≥ i`) gives `2 ≤ c(eL i) + c(eB i)`.
      have hc2 : 2 ≤ W0.edges.count (hpEdgeL p hp i) + W0.edges.count (hpEdgeB p hp i) := by
        let P2 : Fin (2 ^ (p + 1)) → Bool := fun x ↦
          match hpVert p hp x with
          | none => false
          | some (.lower j) => decide (i.1 < j.1)
          | some (.upper j) => decide (i.1 ≤ j.1)
        have hP2_s : P2 (hpStart p) = false := by
          rw [← hpEmbed_left p hp]; simp [P2, hpVert_hpEmbed, hurkensLeft_eq_lower]
        have hP2_a : P2 (hpEmbed p hp (.upper i)) = true := by
          simp [P2, hpVert_hpEmbed]
        have h2 := two_le_cutCrossings P2 W0 (hW0_cov (hpEmbed p hp (.upper i)))
          (by rw [hP2_s, hP2_a]; decide)
        have hneLB : hpEdgeL p hp i ≠ hpEdgeB p hp i := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
            exact absurd (hpEmbed_injective p hp h2) (by simp)
        have hle := cutCrossings_le_sum_count P2 {hpEdgeL p hp i, hpEdgeB p hp i}
          (fun a b hab hne ↦ by
            rw [Finset.mem_insert, Finset.mem_singleton]
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨va, vb, rfl, rfl, h⟩
            · rw [hP2_s] at hne; simp [P2, hpVert_hpU] at hne
            · rw [hP2_s] at hne; simp [P2, hpVert_hpU] at hne
            · cases va with
              | lower ja =>
                cases vb with
                | lower jb =>
                  simp only [P2, hpVert_hpEmbed, ne_eq, decide_eq_decide] at hne
                  rcases h with h1 | h2
                  · right
                    have hja : ja = ⟨i.1, by omega⟩ := Fin.ext (by dsimp; omega)
                    have hjb : jb = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [hja, hjb]; rfl
                  · right
                    have hjb : jb = ⟨i.1, by omega⟩ := Fin.ext (by dsimp; omega)
                    have hja : ja = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [hja, hjb, Sym2.eq_swap]; rfl
                | upper jb =>
                  simp only [P2, hpVert_hpEmbed, ne_eq, decide_eq_decide] at hne
                  rcases h with h1 | h2
                  · left
                    have hjb : jb = i := Fin.ext (by omega)
                    subst hjb
                    have hja : ja = ⟨jb.1, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [hja]; rfl
                  · omega
              | upper ja =>
                cases vb with
                | lower jb =>
                  simp only [P2, hpVert_hpEmbed, ne_eq, decide_eq_decide] at hne
                  rcases h with h1 | h2
                  · left
                    have hja : ja = i := Fin.ext (by omega)
                    subst hja
                    have hjb : jb = ⟨ja.1, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [hjb, Sym2.eq_swap]; rfl
                  · omega
                | upper _ => exact False.elim h) W0
        rw [Finset.sum_pair hneLB] at hle
        exact h2.trans hle
      -- Cut 3: `lower j` (`j > i`) or `upper j` (`j > i`) gives `2 ≤ c(eR i) + c(eB i)`.
      have hc3 : 2 ≤ W0.edges.count (hpEdgeR p hp i) + W0.edges.count (hpEdgeB p hp i) := by
        let P3 : Fin (2 ^ (p + 1)) → Bool := fun x ↦
          match hpVert p hp x with
          | none => false
          | some (.lower j) => decide (i.1 < j.1)
          | some (.upper j) => decide (i.1 < j.1)
        have hP3_s : P3 (hpStart p) = false := by
          rw [← hpEmbed_left p hp]; simp [P3, hpVert_hpEmbed, hurkensLeft_eq_lower]
        have hP3_b : P3 (hpEmbed p hp (.lower ⟨i.1 + 1, by omega⟩)) = true := by
          simp [P3, hpVert_hpEmbed]
        have h2 := two_le_cutCrossings P3 W0
          (hW0_cov (hpEmbed p hp (.lower ⟨i.1 + 1, by omega⟩))) (by rw [hP3_s, hP3_b]; decide)
        have hneRB : hpEdgeR p hp i ≠ hpEdgeB p hp i := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            exact absurd (hpEmbed_injective p hp h1) (by simp)
        have hle := cutCrossings_le_sum_count P3 {hpEdgeR p hp i, hpEdgeB p hp i}
          (fun a b hab hne ↦ by
            rw [Finset.mem_insert, Finset.mem_singleton]
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨va, vb, rfl, rfl, h⟩
            · rw [hP3_s] at hne; simp [P3, hpVert_hpU] at hne
            · rw [hP3_s] at hne; simp [P3, hpVert_hpU] at hne
            · cases va with
              | lower ja =>
                cases vb with
                | lower jb =>
                  simp only [P3, hpVert_hpEmbed, ne_eq, decide_eq_decide] at hne
                  rcases h with h1 | h2
                  · right
                    have hja : ja = ⟨i.1, by omega⟩ := Fin.ext (by dsimp; omega)
                    have hjb : jb = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [hja, hjb]; rfl
                  · right
                    have hjb : jb = ⟨i.1, by omega⟩ := Fin.ext (by dsimp; omega)
                    have hja : ja = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [hja, hjb, Sym2.eq_swap]; rfl
                | upper jb =>
                  simp only [P3, hpVert_hpEmbed, ne_eq, decide_eq_decide] at hne
                  rcases h with h1 | h2
                  · omega
                  · left
                    have hjb : jb = i := Fin.ext (by omega)
                    subst hjb
                    have hja : ja = ⟨jb.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [hja, Sym2.eq_swap]; rfl
              | upper ja =>
                cases vb with
                | lower jb =>
                  simp only [P3, hpVert_hpEmbed, ne_eq, decide_eq_decide] at hne
                  rcases h with h1 | h2
                  · omega
                  · left
                    have hja : ja = i := Fin.ext (by omega)
                    subst hja
                    have hjb : jb = ⟨ja.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [hjb]; rfl
                | upper _ => exact False.elim h) W0
        rw [Finset.sum_pair hneRB] at hle
        exact h2.trans hle
      omega
    set S_B := Finset.univ.image (hpEdgeB p hp)
    set S_L := Finset.univ.image (hpEdgeL p hp)
    set S_R := Finset.univ.image (hpEdgeR p hp)
    obtain ⟨hdisj_BL, hdisj_BR, hdisj_LR, heU_not⟩ := hpEdge_disjoint_sets p hp
    have hnat : 2 + 3 * (2 ^ p - 1) ≤ W0.edges.length := by
      have htot := sum_count_le_length W0.edges (insert (hpEdgeU p) (S_B ∪ S_L ∪ S_R))
      rw [Finset.sum_insert heU_not,
        Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_BR, hdisj_LR⟩),
        Finset.sum_union hdisj_BL,
        Finset.sum_image (fun a _ b _ h ↦ hpEdgeB_inj p hp h),
        Finset.sum_image (fun a _ b _ h ↦ hpEdgeL_inj p hp h),
        Finset.sum_image (fun a _ b _ h ↦ hpEdgeR_inj p hp h)] at htot
      have htri_sum : 3 * (2 ^ p - 1) ≤
          ∑ i : Fin (2 ^ p - 1),
            (W0.edges.count (hpEdgeL p hp i) + W0.edges.count (hpEdgeR p hp i) +
              W0.edges.count (hpEdgeB p hp i)) := by
        calc 3 * (2 ^ p - 1)
            = ∑ _ : Fin (2 ^ p - 1), 3 := by simp [mul_comm]
          _ ≤ ∑ i : Fin (2 ^ p - 1),
                (W0.edges.count (hpEdgeL p hp i) + W0.edges.count (hpEdgeR p hp i) +
                  W0.edges.count (hpEdgeB p hp i)) :=
              Finset.sum_le_sum fun i _ ↦ htri i
      simp only [Finset.sum_add_distrib] at htri_sum
      omega
    rw [hW0_len]
    have hcast : ((2 + 3 * (2 ^ p - 1) : ℕ) : ℝ) ≤ (W0.edges.length : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hpos] at hcast
    push_cast at hcast ⊢
    linarith

end Papers.arxiv_2304_14319
