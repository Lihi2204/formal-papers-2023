module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seog-Jin Kim, Xiaopan Lian, "Tight Upper
   Bound on the Clique Size in the Square of 2-Degenerate Graphs", arXiv:2311.02914,
   https://arxiv.org/abs/2311.02914, DOI: https://doi.org/10.1002/jgt.23201. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2311_02914.Multigraph
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Completeness of the Underlying Simple Graph on Six Vertices

This file proves that for a square-clique auxiliary multigraph `H` on `6` vertices satisfying
`5 * D < 2 * H.edgeCount + 2 * c` with linear threshold `118 * c ≤ D`, the underlying simple graph
`H.underlying` is complete (`H.underlying = ⊤`). As an immediate `c = 0` corollary, every
auxiliary multigraph satisfies `2 * H.edgeCount ≤ 5 * D`.

## Main declarations

* `EdgeMultigraph.IsSquareAuxMultigraph.three_le_underlying_degree`: every vertex of a 6-vertex
  auxiliary multigraph has underlying simple-graph degree at least `3` under `26 * c ≤ D`.
* `EdgeMultigraph.IsSquareAuxMultigraph.compl_underlying_triangleFree`: the complement of the
  underlying simple graph of a 6-vertex auxiliary multigraph is triangle-free under `118 * c ≤ D`.
* `EdgeMultigraph.IsSquareAuxMultigraph.underlying_eq_top`: the underlying simple graph of a
  6-vertex auxiliary multigraph is complete under `118 * c ≤ D`.
* `EdgeMultigraph.IsSquareAuxMultigraph.two_mul_edgeCount_le_five_mul`: unconditional upper bound
  `2 * H.edgeCount ≤ 5 * D` for every auxiliary multigraph.

## Source correspondence

* Claim `\label{lem:degreeV=6}` (`Clique-bound-2-generate-graph-Nov6.tex`, lines 657–712):
  `IsSquareAuxMultigraph.three_le_underlying_degree`.
* Claim `\label{lem:H0trianglegfree}` and Figure `\label{H0trianglefree}`
  (`Clique-bound-2-generate-graph-Nov6.tex`, lines 732–986):
  `IsSquareAuxMultigraph.compl_underlying_triangleFree`.
* Claim `\label{lem:H0complete}` and Figure `\label{fig:H0complete}`
  (`Clique-bound-2-generate-graph-Nov6.tex`, lines 993–1424):
  `IsSquareAuxMultigraph.underlying_eq_top`.
* Unconditional `c = 0` specialization for Theorem `\label{thm:cynice}`:
  `IsSquareAuxMultigraph.two_mul_edgeCount_le_five_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_02914

open SimpleGraph

namespace EdgeMultigraph

/-! ### Transfer along equivalences and `Fin 6` helpers -/

section Helpers

private def comap {S T : Type*} (H : EdgeMultigraph T) (e : S ≃ T) : EdgeMultigraph S where
  mult u v := H.mult (e u) (e v)
  symm u v := H.symm (e u) (e v)
  loopless v := H.loopless (e v)

private lemma comap_deg {S T : Type*} [Fintype S] [Fintype T] (H : EdgeMultigraph T)
    (e : S ≃ T) (u : S) : (comap H e).deg u = H.deg (e u) := by
  rw [EdgeMultigraph.deg_def, EdgeMultigraph.deg_def]
  exact Equiv.sum_comp e (H.mult (e u))

private lemma comap_edgeCount {S T : Type*} [Fintype S] [Fintype T] (H : EdgeMultigraph T)
    (e : S ≃ T) : (comap H e).edgeCount = H.edgeCount := by
  rw [EdgeMultigraph.edgeCount_def, EdgeMultigraph.edgeCount_def]
  congr 1
  calc ∑ u : S, (comap H e).deg u = ∑ u : S, H.deg (e u) :=
        Finset.sum_congr rfl fun u _ ↦ comap_deg H e u
    _ = ∑ v : T, H.deg v := Equiv.sum_comp e H.deg

private lemma comap_isSquareAux {S T : Type*} [Fintype S] [Fintype T] {H : EdgeMultigraph T}
    {D : ℕ} (hH : H.IsSquareAuxMultigraph D) (e : S ≃ T) :
    (comap H e).IsSquareAuxMultigraph D where
  deg_pos u := by rw [comap_deg]; exact hH.deg_pos (e u)
  deg_le u := by rw [comap_deg]; exact hH.deg_le (e u)
  edge_inc u v huv := by
    rw [comap_edgeCount, comap_deg, comap_deg]
    exact hH.edge_inc (e u) (e v) huv
  deg_ge_sub_two_mul u := by
    rw [comap_edgeCount, comap_deg]
    exact hH.deg_ge_sub_two_mul (e u)

private lemma comap_underlying_degree {S T : Type*} [Fintype S] [Fintype T]
    (H : EdgeMultigraph T) (e : S ≃ T) [DecidableRel (comap H e).underlying.Adj]
    [DecidableRel H.underlying.Adj] (u : S) :
    (comap H e).underlying.degree u = H.underlying.degree (e u) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ e x) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro x hx
    rw [mem_neighborFinset, EdgeMultigraph.underlying_adj] at hx ⊢
    exact hx
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [mem_neighborFinset, EdgeMultigraph.underlying_adj] at hy ⊢
    simpa [comap] using hy

private lemma comap_compl_adj {S T : Type*} (H : EdgeMultigraph T) (e : S ≃ T) (u v : S) :
    (comap H e).underlyingᶜ.Adj u v ↔ H.underlyingᶜ.Adj (e u) (e v) := by
  simp [compl_adj, EdgeMultigraph.underlying_adj, comap, e.injective.eq_iff]

private lemma compl_adj_iff_mult_eq_zero {T : Type*} (H : EdgeMultigraph T) {u v : T}
    (huv : u ≠ v) : H.underlyingᶜ.Adj u v ↔ H.mult u v = 0 := by
  simp [compl_adj, EdgeMultigraph.underlying_adj, huv]

private noncomputable def equivOfSix {T : Type*} [Fintype T] (hcard : Fintype.card T = 6)
    (x0 x1 x2 x3 x4 x5 : T) (hnd : [x0, x1, x2, x3, x4, x5].Nodup) : Fin 6 ≃ T :=
  Equiv.ofBijective (fun i : Fin 6 ↦ [x0, x1, x2, x3, x4, x5][i.val])
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij), by simp [hcard]⟩)

private lemma forall_fin6_lt {P : Fin 6 → Fin 6 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h04 : P 0 4) (h05 : P 0 5)
    (h12 : P 1 2) (h13 : P 1 3) (h14 : P 1 4) (h15 : P 1 5)
    (h23 : P 2 3) (h24 : P 2 4) (h25 : P 2 5)
    (h34 : P 3 4) (h35 : P 3 5) (h45 : P 4 5) :
    ∀ u v : Fin 6, u < v → P u v := by
  intro u v huv
  fin_cases u <;> fin_cases v
  all_goals first | exact absurd huv (by decide) | assumption

private lemma deg_fin6 (H : EdgeMultigraph (Fin 6)) (u : Fin 6) :
    H.deg u = H.mult u 0 + H.mult u 1 + H.mult u 2 + H.mult u 3 + H.mult u 4 + H.mult u 5 := by
  rw [EdgeMultigraph.deg_def, Fin.sum_univ_six]

private lemma two_mul_edgeCount_fin6 (H : EdgeMultigraph (Fin 6)) :
    2 * H.edgeCount = H.deg 0 + H.deg 1 + H.deg 2 + H.deg 3 + H.deg 4 + H.deg 5 := by
  rw [← H.sum_deg_eq_two_mul_edgeCount, Fin.sum_univ_six]

private lemma edgeCount_fin6 (H : EdgeMultigraph (Fin 6)) :
    H.edgeCount =
      H.mult 0 1 + H.mult 0 2 + H.mult 0 3 + H.mult 0 4 + H.mult 0 5 +
      H.mult 1 2 + H.mult 1 3 + H.mult 1 4 + H.mult 1 5 +
      H.mult 2 3 + H.mult 2 4 + H.mult 2 5 +
      H.mult 3 4 + H.mult 3 5 + H.mult 4 5 := by
  have h2 := two_mul_edgeCount_fin6 H
  have hd0 := deg_fin6 H 0; have hd1 := deg_fin6 H 1; have hd2 := deg_fin6 H 2
  have hd3 := deg_fin6 H 3; have hd4 := deg_fin6 H 4; have hd5 := deg_fin6 H 5
  have h00 := H.loopless 0; have h11 := H.loopless 1; have h22 := H.loopless 2
  have h33 := H.loopless 3; have h44 := H.loopless 4; have h55 := H.loopless 5
  have s10 := H.symm 1 0; have s20 := H.symm 2 0; have s30 := H.symm 3 0
  have s40 := H.symm 4 0; have s50 := H.symm 5 0; have s21 := H.symm 2 1
  have s31 := H.symm 3 1; have s41 := H.symm 4 1; have s51 := H.symm 5 1
  have s32 := H.symm 3 2; have s42 := H.symm 4 2; have s52 := H.symm 5 2
  have s43 := H.symm 4 3; have s53 := H.symm 5 3; have s54 := H.symm 5 4
  omega

private lemma disjoint_four_sum_le {H : EdgeMultigraph (Fin 6)} {D : ℕ}
    (hH : H.IsSquareAuxMultigraph D) (u v a b c d : Fin 6) (huv : 0 < H.mult u v)
    (h : (Finset.univ.erase u).erase v = {a, b, c, d} ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    H.mult a b + H.mult a c + H.mult a d + H.mult b c + H.mult b d + H.mult c d + 2 ≤ D := by
  rcases h with ⟨hset, hab, hac, had, hbc, hbd, hcd⟩
  have hne : u ≠ v := by rintro rfl; rw [H.loopless] at huv; omega
  have hle := H.sum_mult_disjoint_le hne (hH.edge_inc u v huv)
  rw [hset] at hle
  have hexp : ∑ x ∈ ({a, b, c, d} : Finset (Fin 6)), ∑ y ∈ ({a, b, c, d} : Finset (Fin 6)),
      H.mult x y =
      2 * (H.mult a b + H.mult a c + H.mult a d + H.mult b c + H.mult b d + H.mult c d) := by
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      hab, hac, had, hbc, hbd, hcd, or_self, not_false_eq_true, H.loopless]
    have sba := H.symm b a; have sca := H.symm c a; have sda := H.symm d a
    have scb := H.symm c b; have sdb := H.symm d b; have sdc := H.symm d c
    omega
  omega

private lemma deg_ge_four_thirds {T : Type*} [Fintype T] {H : EdgeMultigraph T}
    [DecidableRel H.underlying.Adj] {D : ℕ} (hH : H.IsSquareAuxMultigraph D)
    (hm : 2 * D < H.edgeCount + 2) {v : T} (hle : H.underlying.degree v ≤ 4) :
    4 * (H.edgeCount + 2) ≤ 3 * H.deg v + 8 * D := by
  have h2 := hH.two_le_underlying_degree hm v
  have hmul := hH.deg_mul_pred_ge v
  have hcases : H.underlying.degree v = 2 ∨ H.underlying.degree v = 3 ∨
      H.underlying.degree v = 4 := by omega
  rcases hcases with hk | hk | hk <;> rw [hk] at hmul <;> omega

private lemma compl_degree_le_two {H : EdgeMultigraph (Fin 6)}
    [DecidableRel H.underlying.Adj] [DecidableRel H.underlyingᶜ.Adj]
    (h3 : ∀ v : Fin 6, 3 ≤ H.underlying.degree v) (v : Fin 6) :
    H.underlyingᶜ.degree v ≤ 2 := by
  have hdisj : Disjoint (H.underlying.neighborFinset v) (H.underlyingᶜ.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_neighborFinset] at hx1 hx2
    exact hx2.2 hx1
  have hunion : H.underlying.neighborFinset v ∪ H.underlyingᶜ.neighborFinset v =
      Finset.univ.erase v := by
    ext x
    simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true,
      compl_adj, EdgeMultigraph.underlying_adj]
    by_cases hxv : x = v
    · subst hxv; simp
    · refine ⟨fun _ ↦ hxv, fun _ ↦ ?_⟩
      by_cases h : 0 < H.mult v x
      · exact Or.inl h
      · exact Or.inr ⟨Ne.symm hxv, h⟩
  have hcard : H.underlying.degree v + H.underlyingᶜ.degree v = 5 := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      ← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    decide
  have hv := h3 v
  omega

private lemma not_triangle_of_cliqueFree {G : SimpleGraph (Fin 6)} (htri : G.CliqueFree 3)
    {a b c : Fin 6} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) : False := by
  refine htri {a, b, c} ⟨?_, ?_⟩
  · intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl huv | exact hab | exact hab.symm
      | exact hbc | exact hbc.symm | exact hac | exact hac.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
    simp [hab.ne, hac.ne]

private lemma adj_eq_of_deg_le_two {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin 6, G.degree v ≤ 2) {v a b x : Fin 6} (hab : a ≠ b)
    (ha : G.Adj v a) (hb : G.Adj v b) (hx : G.Adj v x) : x = a ∨ x = b := by
  by_contra h
  push Not at h
  have hsub : ({a, b, x} : Finset (Fin 6)) ⊆ G.neighborFinset v := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [mem_neighborFinset]
    rcases hy with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, x} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h.2.symm]
    simp [hab, h.1.symm]
  have hle := Finset.card_le_card hsub
  rw [hcard, card_neighborFinset_eq_degree] at hle
  have hv := hdeg v
  omega

private lemma adj_eq_of_no_p3 {G : SimpleGraph (Fin 6)}
    (hno : ∀ a b c : Fin 6, a ≠ c → G.Adj a b → ¬ G.Adj b c)
    {v a x : Fin 6} (ha : G.Adj v a) (hx : G.Adj v x) : x = a := by
  by_contra h
  exact hno a v x (Ne.symm h) ha.symm hx

private lemma exists_card_mul_ge_sum {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℕ) : ∃ x ∈ s, ∑ y ∈ s, f y ≤ s.card * f x := by
  by_contra h
  push Not at h
  have hsum : ∑ x ∈ s, s.card * f x + s.card ≤ ∑ _x ∈ s, ∑ y ∈ s, f y := by
    have h1 : ∑ x ∈ s, (s.card * f x + 1) ≤ ∑ _x ∈ s, ∑ y ∈ s, f y :=
      Finset.sum_le_sum fun x hx ↦ h x hx
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
    exact h1
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hsum
  have hpos : 0 < s.card := Finset.card_pos.mpr hs
  omega

/-! ### Test-multigraph tables and double-counting helper -/

private def mkSymm (f : ℕ → ℕ → ℕ) (u v : Fin 6) : ℕ :=
  if u.val < v.val then f u.val v.val else if v.val < u.val then f v.val u.val else 0

private lemma mkSymm_symm (f : ℕ → ℕ → ℕ) (u v : Fin 6) :
    mkSymm f u v = mkSymm f v u := by
  unfold mkSymm
  split_ifs <;> first | rfl | omega

private lemma mkSymm_self (f : ℕ → ℕ → ℕ) (v : Fin 6) : mkSymm f v v = 0 := by
  simp [mkSymm]

private def deg6 (w : Fin 6 → Fin 6 → ℕ) (u : Fin 6) : ℕ :=
  w u 0 + w u 1 + w u 2 + w u 3 + w u 4 + w u 5

private def edgeCount6 (w : Fin 6 → Fin 6 → ℕ) : ℕ :=
  (deg6 w 0 + deg6 w 1 + deg6 w 2 + deg6 w 3 + deg6 w 4 + deg6 w 5) / 2

private lemma test_weight_contradiction {H : EdgeMultigraph (Fin 6)} {D c : ℕ}
    (hH : H.IsSquareAuxMultigraph D) (hm : 5 * D < 2 * H.edgeCount + 2 * c)
    (hDc : 118 * c ≤ D) (f : ℕ → ℕ → ℕ) (γ η : ℕ)
    (hmatch : ∀ u v : Fin 6, u < v → (H.mult u v = 0 ↔ f u.val v.val = 0))
    (hcard₁ : edgeCount6 (mkSymm f) = γ)
    (hη : ∀ u v : Fin 6, 0 < mkSymm f u v →
      deg6 (mkSymm f) u + deg6 (mkSymm f) v - mkSymm f u v ≤ η)
    (hratio : η < γ ∧ 2 * γ < 5 * (γ - η) ∧ 2 * (γ - η) ≤ 118 * (5 * (γ - η) - 2 * γ)) :
    False := by
  let H₁ : EdgeMultigraph (Fin 6) := ⟨mkSymm f, mkSymm_symm f, mkSymm_self f⟩
  have hdeg₁ : ∀ u : Fin 6, H₁.deg u = deg6 (mkSymm f) u := fun u ↦ deg_fin6 H₁ u
  have hedge₁ : H₁.edgeCount = γ := by
    rw [EdgeMultigraph.edgeCount_def, Fin.sum_univ_six]
    simp only [hdeg₁]
    exact hcard₁
  have hsupp : ∀ u v : Fin 6, 0 < H.mult u v ↔ 0 < H₁.mult u v := fun u v ↦ by
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · have h1 := hmatch u v hlt
      change 0 < H.mult u v ↔ 0 < mkSymm f u v
      have hm1 : mkSymm f u v = f u.val v.val := by
        simp [mkSymm, show u.val < v.val from hlt]
      rw [hm1]; omega
    · simp
    · have h1 := hmatch v u hgt
      change 0 < H.mult u v ↔ 0 < mkSymm f u v
      rw [H.symm u v, mkSymm_symm]
      have hm1 : mkSymm f v u = f v.val u.val := by
        simp [mkSymm, show v.val < u.val from hgt]
      rw [hm1]; omega
  have hbound := H.testMultigraph_bound H₁ (fun u v h ↦ (hsupp u v).mpr h) hH.edge_inc
    (fun u v h ↦ by
      rw [hdeg₁ u, hdeg₁ v]
      exact hη u v ((hsupp u v).mp h))
  rw [hedge₁] at hbound
  rcases hratio with ⟨h1, h2, h3⟩
  set k : ℕ := γ - η
  have hk_add : k + η = γ := Nat.sub_add_cancel (le_of_lt h1)
  have hmul : k * H.edgeCount + 2 * γ ≤ γ * D := by
    have : γ * (H.edgeCount + 2) = k * H.edgeCount + η * H.edgeCount + 2 * γ := by
      rw [Nat.mul_add, ← hk_add, Nat.add_mul]; omega
    omega
  have h1m : 5 * k * D < 2 * k * H.edgeCount + 2 * k * c := by
    have hlt := Nat.mul_lt_mul_of_pos_left hm (show 0 < k by omega)
    calc 5 * k * D = k * (5 * D) := by rw [Nat.mul_comm 5 k, Nat.mul_assoc]
      _ < k * (2 * H.edgeCount + 2 * c) := hlt
      _ = 2 * k * H.edgeCount + 2 * k * c := by
        rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm k 2]
  have h2m : 2 * k * H.edgeCount + 4 * γ ≤ 2 * γ * D := by
    calc 2 * k * H.edgeCount + 4 * γ = 2 * (k * H.edgeCount + 2 * γ) := by
          rw [Nat.mul_add, Nat.mul_assoc]; omega
      _ ≤ 2 * (γ * D) := Nat.mul_le_mul_left 2 hmul
      _ = 2 * γ * D := (Nat.mul_assoc 2 γ D).symm
  have hgap : (5 * k - 2 * γ) * D + 2 * γ * D = 5 * k * D := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt h2)]
  have hkc : 2 * k * c ≤ (5 * k - 2 * γ) * D := by
    have hmulc := Nat.mul_le_mul_right c h3
    have hmulD := Nat.mul_le_mul_left (5 * k - 2 * γ) hDc
    calc 2 * k * c ≤ 118 * (5 * k - 2 * γ) * c := hmulc
      _ = (5 * k - 2 * γ) * (118 * c) := by
        rw [Nat.mul_comm 118 (5 * k - 2 * γ), Nat.mul_assoc]
      _ ≤ (5 * k - 2 * γ) * D := hmulD
  omega

private lemma test_compl_contradiction {H : EdgeMultigraph (Fin 6)} {D c : ℕ}
    (hH : H.IsSquareAuxMultigraph D) (hm : 5 * D < 2 * H.edgeCount + 2 * c)
    (hDc : 118 * c ≤ D) (f : ℕ → ℕ → ℕ) (γ η : ℕ)
    (hmatch : ∀ u v : Fin 6, u < v → (H.underlyingᶜ.Adj u v ↔ f u.val v.val = 0))
    (hcard₁ : edgeCount6 (mkSymm f) = γ)
    (hη : ∀ u v : Fin 6, 0 < mkSymm f u v →
      deg6 (mkSymm f) u + deg6 (mkSymm f) v - mkSymm f u v ≤ η)
    (hratio : η < γ ∧ 2 * γ < 5 * (γ - η) ∧ 2 * (γ - η) ≤ 118 * (5 * (γ - η) - 2 * γ)) :
    False :=
  test_weight_contradiction hH hm hDc f γ η
    (fun u v huv ↦ (compl_adj_iff_mult_eq_zero H (ne_of_lt huv)).symm.trans (hmatch u v huv))
    hcard₁ hη hratio

-- Figure 2(1)–(2): test multigraphs for Claim `lem:H0trianglegfree` Cases 1 and 2.
private def fTri1 : ℕ → ℕ → ℕ
  | 0, 2 | 0, 5 | 2, 5 | 1, 3 | 1, 4 | 3, 4 => 0
  | _, _ => 1

private def fTri2 : ℕ → ℕ → ℕ
  | 0, 2 | 0, 5 | 2, 5 | 1, 3 | 1, 4 => 0
  | 0, 1 | 1, 2 => 2
  | _, _ => 1

-- Figure 3(1)–(8): test multigraphs for Claim `lem:H0complete` Cases (1)–(8).
private def fComp1 : ℕ → ℕ → ℕ
  | 0, 1 | 2, 3 | 3, 4 | 4, 5 => 0
  | 0, 3 | 0, 4 | 1, 3 | 1, 4 | 2, 4 | 3, 5 => 2
  | _, _ => 1

private def fComp2 : ℕ → ℕ → ℕ
  | 2, 3 | 3, 4 | 4, 5 => 0
  | 0, 3 | 0, 4 | 1, 3 | 1, 4 => 2
  | 2, 4 | 3, 5 => 4
  | _, _ => 1

private def fComp3 : ℕ → ℕ → ℕ
  | 0, 1 | 0, 5 | 2, 3 | 3, 4 => 0
  | 0, 3 => 2
  | _, _ => 1

private def fComp4 : ℕ → ℕ → ℕ
  | 0, 1 | 0, 5 | 2, 3 => 0
  | 0, 2 | 0, 3 => 3
  | 0, 4 | 1, 2 | 1, 3 | 1, 5 | 2, 5 | 3, 5 => 2
  | _, _ => 1

private def fComp5 : ℕ → ℕ → ℕ
  | 0, 1 | 0, 5 => 0
  | 0, 2 | 0, 3 | 0, 4 => 3
  | 1, 5 => 4
  | _, _ => 1

private def fComp6 : ℕ → ℕ → ℕ
  | 0, 5 | 1, 2 | 3, 4 => 0
  | _, _ => 2

private def fComp7 : ℕ → ℕ → ℕ
  | 0, 5 | 3, 4 => 0
  | 0, 3 | 0, 4 | 3, 5 | 4, 5 => 2
  | _, _ => 1

private def fComp8 : ℕ → ℕ → ℕ
  | 3, 4 => 0
  | 0, 3 | 0, 4 | 1, 3 | 1, 4 | 2, 3 | 2, 4 | 3, 5 | 4, 5 => 2
  | _, _ => 1

end Helpers

/-! ### Claim `lem:degreeV=6`: Minimum degree at least 3 in `H₀*` -/

section MinDegreeThree

private lemma deg_two_path_contradiction {H : EdgeMultigraph (Fin 6)} {D c : ℕ}
    (hH : H.IsSquareAuxMultigraph D) (hm : 5 * D < 2 * H.edgeCount + 2 * c)
    (hDc : 26 * c ≤ D)
    (h01 : 0 < H.mult 0 1) (h02 : H.mult 0 2 = 0) (h03 : H.mult 0 3 = 0) (h04 : H.mult 0 4 = 0)
    (hdeg0 : 2 * (H.edgeCount + 2) ≤ H.deg 0 + 4 * D)
    (h23 : 0 < H.mult 2 3) (h34 : 0 < H.mult 3 4) : False := by
  have hd0 : H.deg 0 = H.mult 0 1 + H.mult 0 5 := by
    have := deg_fin6 H 0; have := H.loopless 0; omega
  have hdisj23 := disjoint_four_sum_le hH 2 3 0 1 4 5 h23 (by decide)
  have hdisj34 := disjoint_four_sum_le hH 3 4 0 1 2 5 h34 (by decide)
  have h24 : 0 < H.mult 2 4 := by
    by_contra h0
    have h24z : H.mult 2 4 = 0 := by omega
    have htot := edgeCount_fin6 H
    have hd3 := deg_fin6 H 3
    have h30 := H.symm 3 0; have h31 := H.symm 3 1; have h32 := H.symm 3 2
    have h33 := H.loopless 3; have hle0 := hH.deg_le 0; have hle3 := hH.deg_le 3
    omega
  have hdisj24 := disjoint_four_sum_le hH 2 4 0 1 3 5 h24 (by decide)
  have hinc01 := hH.edge_inc 0 1 h01
  have hd1 := deg_fin6 H 1
  have h10 := H.symm 1 0; have h11 := H.loopless 1
  omega

private lemma deg_two_edge_contradiction {H : EdgeMultigraph (Fin 6)} {D c : ℕ}
    (hH : H.IsSquareAuxMultigraph D) (hm : 5 * D < 2 * H.edgeCount + 2 * c)
    (hDc : 26 * c ≤ D)
    (h01 : 0 < H.mult 0 1) (h02 : H.mult 0 2 = 0) (h03 : H.mult 0 3 = 0) (h04 : H.mult 0 4 = 0)
    (hdeg0 : 2 * (H.edgeCount + 2) ≤ H.deg 0 + 4 * D) (h23 : 0 < H.mult 2 3) : False := by
  classical
  have hm2 : 2 * D < H.edgeCount + 2 := by omega
  have hd0 : H.deg 0 = H.mult 0 1 + H.mult 0 5 := by
    have := deg_fin6 H 0; have := H.loopless 0; omega
  have hdisj23 := disjoint_four_sum_le hH 2 3 0 1 4 5 h23 (by decide)
  have hdeg4_le : H.underlying.degree 4 ≤ 4 := by
    rw [← card_neighborFinset_eq_degree]
    have hsub : H.underlying.neighborFinset 4 ⊆ (Finset.univ.erase 4).erase 0 := by
      intro x hx
      rw [mem_neighborFinset, EdgeMultigraph.underlying_adj] at hx
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨?_, ?_, Finset.mem_univ x⟩
      · rintro rfl; rw [H.symm 4 0, h04] at hx; omega
      · rintro rfl; rw [H.loopless] at hx; omega
    exact le_trans (Finset.card_le_card hsub) (by decide)
  have hdeg4_ge := deg_ge_four_thirds hH hm2 hdeg4_le
  have hd4 := deg_fin6 H 4
  have h40 := H.symm 4 0; have h41 := H.symm 4 1; have h42 := H.symm 4 2
  have h43 := H.symm 4 3; have h44 := H.loopless 4
  have hconn : 0 < H.mult 3 4 ∨ 0 < H.mult 2 4 := by omega
  rcases hconn with h34 | h24
  · exact deg_two_path_contradiction hH hm hDc h01 h02 h03 h04 hdeg0 h23 h34
  · let e : Fin 6 ≃ Fin 6 := Equiv.swap 2 3
    have ⟨e0, e1, e2, e3, e4⟩ :
        e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 3 ∧ e 3 = 2 ∧ e 4 = 4 := by decide
    exact deg_two_path_contradiction (comap_isSquareAux hH e) (by rwa [comap_edgeCount]) hDc
      (by change 0 < H.mult (e 0) (e 1); rw [e0, e1]; exact h01)
      (by change H.mult (e 0) (e 2) = 0; rw [e0, e2]; exact h03)
      (by change H.mult (e 0) (e 3) = 0; rw [e0, e3]; exact h02)
      (by change H.mult (e 0) (e 4) = 0; rw [e0, e4]; exact h04)
      (by rw [comap_edgeCount, comap_deg, e0]; exact hdeg0)
      (by change 0 < H.mult (e 2) (e 3); rw [e2, e3, H.symm 3 2]; exact h23)
      (by change 0 < H.mult (e 3) (e 4); rw [e3, e4]; exact h24)

private lemma not_underlying_deg_eq_two_fin6 {H : EdgeMultigraph (Fin 6)}
    [DecidableRel H.underlying.Adj] {D c : ℕ} (hH : H.IsSquareAuxMultigraph D)
    (hm : 5 * D < 2 * H.edgeCount + 2 * c) (hDc : 26 * c ≤ D)
    (h01 : 0 < H.mult 0 1) (h02 : H.mult 0 2 = 0) (h03 : H.mult 0 3 = 0) (h04 : H.mult 0 4 = 0)
    (h0deg : H.underlying.degree 0 = 2) : False := by
  have hm2 : 2 * D < H.edgeCount + 2 := by omega
  have hdeg0 : 2 * (H.edgeCount + 2) ≤ H.deg 0 + 4 * D := by
    have hmul := hH.deg_mul_pred_ge 0
    rw [h0deg] at hmul; omega
  by_cases h23 : 0 < H.mult 2 3
  · exact deg_two_edge_contradiction hH hm hDc h01 h02 h03 h04 hdeg0 h23
  by_cases h24 : 0 < H.mult 2 4
  · let e : Fin 6 ≃ Fin 6 := Equiv.swap 3 4
    have ⟨e0, e1, e2, e3, e4⟩ :
        e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 2 ∧ e 3 = 4 ∧ e 4 = 3 := by decide
    exact deg_two_edge_contradiction (comap_isSquareAux hH e) (by rwa [comap_edgeCount]) hDc
      (by change 0 < H.mult (e 0) (e 1); rw [e0, e1]; exact h01)
      (by change H.mult (e 0) (e 2) = 0; rw [e0, e2]; exact h02)
      (by change H.mult (e 0) (e 3) = 0; rw [e0, e3]; exact h04)
      (by change H.mult (e 0) (e 4) = 0; rw [e0, e4]; exact h03)
      (by rw [comap_edgeCount, comap_deg, e0]; exact hdeg0)
      (by change 0 < H.mult (e 2) (e 3); rw [e2, e3]; exact h24)
  by_cases h34 : 0 < H.mult 3 4
  · let e : Fin 6 ≃ Fin 6 := Equiv.swap 2 4
    have ⟨e0, e1, e2, e3, e4⟩ :
        e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 4 ∧ e 3 = 3 ∧ e 4 = 2 := by decide
    exact deg_two_edge_contradiction (comap_isSquareAux hH e) (by rwa [comap_edgeCount]) hDc
      (by change 0 < H.mult (e 0) (e 1); rw [e0, e1]; exact h01)
      (by change H.mult (e 0) (e 2) = 0; rw [e0, e2]; exact h04)
      (by change H.mult (e 0) (e 3) = 0; rw [e0, e3]; exact h03)
      (by change H.mult (e 0) (e 4) = 0; rw [e0, e4]; exact h02)
      (by rw [comap_edgeCount, comap_deg, e0]; exact hdeg0)
      (by change 0 < H.mult (e 2) (e 3); rw [e2, e3, H.symm 4 3]; exact h34)
  -- `{2, 3, 4}` is an independent set in `H.underlying`.
  have hdeg_ind : ∀ i : Fin 6, i = 2 ∨ i = 3 ∨ i = 4 →
      2 * (H.edgeCount + 2) ≤ H.deg i + 4 * D := fun i hi ↦ by
    have hsub : H.underlying.neighborFinset i ⊆ ({1, 5} : Finset (Fin 6)) := by
      intro x hx
      rw [mem_neighborFinset, EdgeMultigraph.underlying_adj] at hx
      rcases hi with rfl | rfl | rfl <;> fin_cases x <;>
        simp_all [H.symm 2 0, H.symm 3 0, H.symm 4 0, H.symm 3 2, H.symm 4 2, H.symm 4 3]
    have hle2 : H.underlying.degree i ≤ 2 := by
      rw [← card_neighborFinset_eq_degree]
      exact le_trans (Finset.card_le_card hsub) (by decide)
    have hge2 := hH.two_le_underlying_degree hm2 i
    have hmul := hH.deg_mul_pred_ge i
    have heq2 : H.underlying.degree i = 2 := by omega
    rw [heq2] at hmul; omega
  have hd2 := hdeg_ind 2 (Or.inl rfl)
  have hd3 := hdeg_ind 3 (Or.inr (Or.inl rfl))
  have hd4 := hdeg_ind 4 (Or.inr (Or.inr rfl))
  have hsum := two_mul_edgeCount_fin6 H
  have h15_zero : H.mult 1 5 = 0 := by
    by_contra hne
    have hinc := hH.edge_inc 1 5 (by omega)
    omega
  have hdeg15_le : ∀ j : Fin 6, j = 1 ∨ j = 5 → H.underlying.degree j ≤ 4 := fun j hj ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hsub : H.underlying.neighborFinset j ⊆ (Finset.univ.erase 1).erase 5 := by
      intro x hx
      rw [mem_neighborFinset, EdgeMultigraph.underlying_adj] at hx
      rw [Finset.mem_erase, Finset.mem_erase]
      rcases hj with rfl | rfl
      · refine ⟨?_, ?_, Finset.mem_univ x⟩
        · rintro rfl; omega
        · rintro rfl; rw [H.loopless] at hx; omega
      · refine ⟨?_, ?_, Finset.mem_univ x⟩
        · rintro rfl; rw [H.loopless] at hx; omega
        · rintro rfl; rw [H.symm 5 1] at hx; omega
    exact le_trans (Finset.card_le_card hsub) (by decide)
  have h1_ge := deg_ge_four_thirds hH hm2 (hdeg15_le 1 (Or.inl rfl))
  have h5_ge := deg_ge_four_thirds hH hm2 (hdeg15_le 5 (Or.inr rfl))
  omega

/-- Every vertex in the underlying simple graph of a `6`-vertex auxiliary multigraph has degree at
least `3` whenever `5 * D < 2 * H.edgeCount + 2 * c` and `26 * c ≤ D`. -/
theorem IsSquareAuxMultigraph.three_le_underlying_degree {T : Type*} [Fintype T]
    {H : EdgeMultigraph T} [DecidableRel H.underlying.Adj] {D c : ℕ}
    (hH : H.IsSquareAuxMultigraph D) (hcard : Fintype.card T = 6)
    (hm : 5 * D < 2 * H.edgeCount + 2 * c) (hDc : 26 * c ≤ D) (v : T) :
    3 ≤ H.underlying.degree v := by
  classical
  have hm2 : 2 * D < H.edgeCount + 2 := by omega
  have hge2 := hH.two_le_underlying_degree hm2 v
  by_contra hlt
  have hdeg2 : (H.underlying.neighborFinset v).card = 2 := by
    rw [card_neighborFinset_eq_degree]; omega
  obtain ⟨x1, x5, hx15, hN⟩ := Finset.card_eq_two.mp hdeg2
  have hx1_adj : H.underlying.Adj v x1 := (mem_neighborFinset _ _ _).mp (by simp [hN])
  have hx5_adj : H.underlying.Adj v x5 := (mem_neighborFinset _ _ _).mp (by simp [hN])
  let R : Finset T := Finset.univ \ ({v, x1, x5} : Finset T)
  have hRcard : R.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard]
    have h3 : ({v, x1, x5} : Finset T).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hx15]
      simp [hx1_adj.ne, hx5_adj.ne]
    omega
  obtain ⟨x2, x3, x4, h23, h24, h34, hR⟩ := Finset.card_eq_three.mp hRcard
  have hmemR : ∀ y : T, y ∈ R → y ≠ v ∧ y ≠ x1 ∧ y ≠ x5 ∧ H.mult v y = 0 := fun y hy ↦ by
    have hnot : y ∉ ({v, x1, x5} : Finset T) := (Finset.mem_sdiff.mp hy).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hnotN : y ∉ H.underlying.neighborFinset v := by
      rw [hN]; simp [hnot.2.1, hnot.2.2]
    rw [mem_neighborFinset, EdgeMultigraph.underlying_adj] at hnotN
    exact ⟨hnot.1, hnot.2.1, hnot.2.2, by omega⟩
  have h2R := hmemR x2 (by simp [hR])
  have h3R := hmemR x3 (by simp [hR])
  have h4R := hmemR x4 (by simp [hR])
  have hnd : [v, x1, x2, x3, x4, x5].Nodup := by
    simp [hx1_adj.ne, hx5_adj.ne, hx15, h23, h24, h34, h2R.1.symm, h3R.1.symm, h4R.1.symm,
      h2R.2.1.symm, h3R.2.1.symm, h4R.2.1.symm, h2R.2.2.1, h3R.2.2.1, h4R.2.2.1]
  let e : Fin 6 ≃ T := equivOfSix hcard v x1 x2 x3 x4 x5 hnd
  have he0 : e 0 = v := rfl; have he1 : e 1 = x1 := rfl; have he2 : e 2 = x2 := rfl
  have he3 : e 3 = x3 := rfl; have he4 : e 4 = x4 := rfl
  have hdeg0' : (comap H e).underlying.degree 0 = 2 := by
    rw [comap_underlying_degree H e 0, he0]; omega
  exact not_underlying_deg_eq_two_fin6 (comap_isSquareAux hH e) (by rwa [comap_edgeCount]) hDc
    (by simpa [comap, he0, he1] using hx1_adj)
    (by simpa [comap, he0, he2] using h2R.2.2.2)
    (by simpa [comap, he0, he3] using h3R.2.2.2)
    (by simpa [comap, he0, he4] using h4R.2.2.2) hdeg0'

end MinDegreeThree

/-! ### Claim `lem:H0trianglegfree`: Complement of `H₀*` is triangle-free -/

section TriangleFree

private lemma compl_triangle_case3_fin6 {H : EdgeMultigraph (Fin 6)} {D c : ℕ}
    (hH : H.IsSquareAuxMultigraph D) (hm : 5 * D < 2 * H.edgeCount + 2 * c)
    (hDc : 118 * c ≤ D)
    (h02 : H.mult 0 2 = 0) (h05 : H.mult 0 5 = 0) (h25 : H.mult 2 5 = 0)
    (hcross : ∀ s t : Fin 6, s ∈ ({0, 2, 5} : Finset (Fin 6)) →
      t ∈ ({1, 3, 4} : Finset (Fin 6)) → 0 < H.mult s t) : False := by
  let A : Finset (Fin 6) := {0, 2, 5}
  let B : Finset (Fin 6) := {1, 3, 4}
  have hdegA : ∀ s ∈ A, H.deg s = H.mult s 1 + H.mult s 3 + H.mult s 4 := fun s hs ↦ by
    have hd := deg_fin6 H s
    have h00 := H.loopless 0; have h22 := H.loopless 2; have h55 := H.loopless 5
    have s20 := H.symm 2 0; have s50 := H.symm 5 0; have s52 := H.symm 5 2
    have hs' : s = 0 ∨ s = 2 ∨ s = 5 := by simpa [A] using hs
    rcases hs' with rfl | rfl | rfl <;> omega
  have hthirdA : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∃ k ∈ A, k ≠ i ∧ k ≠ j := by
    intro i hi j hj hij
    rcases (by simpa [A] using hi : i = 0 ∨ i = 2 ∨ i = 5) with rfl | rfl | rfl <;>
    rcases (by simpa [A] using hj : j = 0 ∨ j = 2 ∨ j = 5) with rfl | rfl | rfl
    · exact absurd rfl hij
    · exact ⟨5, by decide, by decide, by decide⟩
    · exact ⟨2, by decide, by decide, by decide⟩
    · exact ⟨5, by decide, by decide, by decide⟩
    · exact absurd rfl hij
    · exact ⟨0, by decide, by decide, by decide⟩
    · exact ⟨2, by decide, by decide, by decide⟩
    · exact ⟨0, by decide, by decide, by decide⟩
    · exact absurd rfl hij
  have hthirdB : ∀ p ∈ B, ∀ q ∈ B, p ≠ q →
      ∃ r ∈ B, r ≠ p ∧ r ≠ q ∧ ∀ g : Fin 6 → ℕ, g p + g q + g r = g 1 + g 3 + g 4 := by
    intro p hp q hq hpq
    rcases (by simpa [B] using hp : p = 1 ∨ p = 3 ∨ p = 4) with rfl | rfl | rfl <;>
    rcases (by simpa [B] using hq : q = 1 ∨ q = 3 ∨ q = 4) with rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact ⟨4, by decide, by decide, by decide, fun g ↦ by omega⟩
    · exact ⟨3, by decide, by decide, by decide, fun g ↦ by omega⟩
    · exact ⟨4, by decide, by decide, by decide, fun g ↦ by omega⟩
    · exact absurd rfl hpq
    · exact ⟨1, by decide, by decide, by decide, fun g ↦ by omega⟩
    · exact ⟨3, by decide, by decide, by decide, fun g ↦ by omega⟩
    · exact ⟨1, by decide, by decide, by decide, fun g ↦ by omega⟩
    · exact absurd rfl hpq
  have hlow2 : ∀ s ∈ A, ∀ p ∈ B, ∀ q ∈ B, p ≠ q →
      H.edgeCount + 2 ≤ H.mult s p + H.mult s q + 2 * D := by
    intro s hs p hp q hq hpq
    obtain ⟨r, hr, _, _, hsum3⟩ := hthirdB p hp q hq hpq
    have hinc := hH.edgeCount_add_mult_le_deg_add_two_mul (hcross s r hs hr)
    have hds := hdegA s hs
    have h3 := hsum3 (H.mult s)
    omega
  have hdisjAB : Disjoint A B := by decide
  have hunionAB : A ∪ B = Finset.univ := by decide
  have hBsum : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ p ∈ B, ∀ q ∈ B, p ≠ q →
      H.mult i p + H.mult i q + H.mult j p + H.mult j q + H.mult p q + 2 ≤ D := by
    intro i hi j hj hij p hp q hq hpq
    obtain ⟨k, hk, hki, hkj⟩ := hthirdA i hi j hj hij
    obtain ⟨r, hr, hrp, hrq, _⟩ := hthirdB p hp q hq hpq
    have hAeq : ({i, j, k} : Finset (Fin 6)) = A := by
      have hcard : ({i, j, k} : Finset (Fin 6)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hkj.symm]
        simp [hij, hki.symm]
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [hcard]; decide)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hBeq : ({p, q, r} : Finset (Fin 6)) = B := by
      have hcard : ({p, q, r} : Finset (Fin 6)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hrq.symm]
        simp [hpq, hrp.symm]
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [hcard]; decide)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hneAB : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy hxy ↦
      Finset.disjoint_left.mp hdisjAB hx (hxy ▸ hy)
    have hset : (Finset.univ.erase k).erase r = {i, j, p, q} := by
      ext x
      have hxU : x ∈ A ∨ x ∈ B := by
        rw [← Finset.mem_union, hunionAB]; exact Finset.mem_univ x
      rw [← hAeq, ← hBeq] at hxU
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_singleton] at hxU ⊢
      constructor
      · rintro ⟨hxr, hxk⟩
        rcases hxU with (rfl | rfl | rfl) | (rfl | rfl | rfl)
        · left; rfl
        · right; left; rfl
        · exact absurd rfl hxk
        · right; right; left; rfl
        · right; right; right; rfl
        · exact absurd rfl hxr
      · rintro (h | h | h | h)
        · rw [h]; exact ⟨hneAB i hi r hr, hki.symm⟩
        · rw [h]; exact ⟨hneAB j hj r hr, hkj.symm⟩
        · rw [h]; exact ⟨hrp.symm, (hneAB k hk p hp).symm⟩
        · rw [h]; exact ⟨hrq.symm, (hneAB k hk q hq).symm⟩
    have hdisj := disjoint_four_sum_le hH k r i j p q (hcross k r hk hr)
      ⟨hset, hij, hneAB i hi p hp, hneAB i hi q hq, hneAB j hj p hp, hneAB j hj q hq, hpq⟩
    have hij0 : H.mult i j = 0 := by
      have s20 := H.symm 2 0; have s50 := H.symm 5 0; have s52 := H.symm 5 2
      rcases (by simpa [A] using hi : i = 0 ∨ i = 2 ∨ i = 5) with rfl | rfl | rfl <;>
      rcases (by simpa [A] using hj : j = 0 ∨ j = 2 ∨ j = 5) with rfl | rfl | rfl <;> simp_all
    omega
  have hup2 : ∀ s ∈ A, ∀ p ∈ B, ∀ q ∈ B, p ≠ q →
      H.mult s p + H.mult s q + H.edgeCount + 4 ≤ 3 * D := by
    intro s hs p hp q hq hpq
    have hex_all : ∀ s' ∈ A, ∃ j ∈ A, s' ≠ j := by decide
    obtain ⟨j, hj, hsj⟩ := hex_all s hs
    have hb := hBsum s hs j hj hsj p hp q hq hpq
    have hl := hlow2 j hj p hp q hq hpq
    omega
  have hupB : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → H.mult p q + 2 * H.edgeCount + 6 ≤ 5 * D := by
    intro p hp q hq hpq
    have hb := hBsum 0 (by decide) 2 (by decide) (by decide) p hp q hq hpq
    have hl0 := hlow2 0 (by decide) p hp q hq hpq
    have hl2 := hlow2 2 (by decide) p hp q hq hpq
    omega
  have hlow1 : ∀ s ∈ A, ∀ t ∈ B, 3 * H.edgeCount + 8 ≤ 2 * H.mult s t + 7 * D := by
    intro s hs t ht
    have hpair_all : ∀ t' ∈ B, ∃ p ∈ B, ∃ q ∈ B, p ≠ t' ∧ q ≠ t' ∧ p ≠ q := by decide
    obtain ⟨p, hp, q, hq, hpt, hqt, hpq⟩ := hpair_all t ht
    have hl1 := hlow2 s hs t ht p hp hpt.symm
    have hl2 := hlow2 s hs t ht q hq hqt.symm
    have hu := hup2 s hs p hp q hq hpq
    omega
  let P : Finset (Fin 6 × Fin 6) := A ×ˢ B
  have hPsum : ∑ x ∈ P, H.mult x.1 x.2 =
      H.mult 0 1 + H.mult 0 3 + H.mult 0 4 +
      H.mult 2 1 + H.mult 2 3 + H.mult 2 4 +
      H.mult 5 1 + H.mult 5 3 + H.mult 5 4 := by
    simp only [P, A, B, Finset.sum_product]
    have hsumA : ∀ g : Fin 6 → ℕ,
        ∑ x ∈ ({0, 2, 5} : Finset (Fin 6)), g x = g 0 + g 2 + g 5 := fun g ↦ by
      simp [Finset.sum_insert, add_assoc]
    have hsumB : ∀ g : Fin 6 → ℕ,
        ∑ x ∈ ({1, 3, 4} : Finset (Fin 6)), g x = g 1 + g 3 + g 4 := fun g ↦ by
      simp [Finset.sum_insert, add_assoc]
    rw [hsumA]; simp only [hsumB]; omega
  have htot := edgeCount_fin6 H
  have h13 := hupB 1 (by decide) 3 (by decide) (by decide)
  have h14 := hupB 1 (by decide) 4 (by decide) (by decide)
  have h34 := hupB 3 (by decide) 4 (by decide) (by decide)
  have s21 := H.symm 2 1; have s51 := H.symm 5 1; have s53 := H.symm 5 3; have s54 := H.symm 5 4
  have hsum_ge : 7 * H.edgeCount + 18 ≤ (∑ x ∈ P, H.mult x.1 x.2) + 15 * D := by omega
  obtain ⟨⟨s, t⟩, hst, hmax⟩ :=
    exists_card_mul_ge_sum P ⟨(0, 1), by decide⟩ (fun x ↦ H.mult x.1 x.2)
  have hPcard : P.card = 9 := by decide
  rw [hPcard] at hmax
  dsimp only at hmax
  have hsA : s ∈ A := (Finset.mem_product.mp hst).1
  have htB : t ∈ B := (Finset.mem_product.mp hst).2
  have hexr_all : ∀ t' ∈ B, ∃ r ∈ B, r ≠ t' := by decide
  obtain ⟨r, hrB, hrt⟩ := hexr_all t htB
  have hr_low := hlow1 s hsA r hrB
  have htr_up := hup2 s hsA t htB r hrB hrt.symm
  omega

private lemma tri_case2_fin6 {H : EdgeMultigraph (Fin 6)} {D c : ℕ}
    (hH : H.IsSquareAuxMultigraph D) (hm : 5 * D < 2 * H.edgeCount + 2 * c)
    (hDc : 118 * c ≤ D)
    (h02 : H.mult 0 2 = 0) (h05 : H.mult 0 5 = 0) (h25 : H.mult 2 5 = 0)
    (hcross : ∀ s t : Fin 6, s ∈ ({0, 2, 5} : Finset (Fin 6)) →
      t ∈ ({1, 3, 4} : Finset (Fin 6)) → 0 < H.mult s t)
    (h13 : H.mult 1 3 = 0) (h14 : H.mult 1 4 = 0) (h34 : 0 < H.mult 3 4) : False := by
  have c01 := hcross 0 1 (by decide) (by decide)
  have c03 := hcross 0 3 (by decide) (by decide)
  have c04 := hcross 0 4 (by decide) (by decide)
  have c12 : 0 < H.mult 1 2 := by rw [H.symm]; exact hcross 2 1 (by decide) (by decide)
  have c23 := hcross 2 3 (by decide) (by decide)
  have c24 := hcross 2 4 (by decide) (by decide)
  have c15 : 0 < H.mult 1 5 := by rw [H.symm]; exact hcross 5 1 (by decide) (by decide)
  have c35 : 0 < H.mult 3 5 := by rw [H.symm]; exact hcross 5 3 (by decide) (by decide)
  have c45 : 0 < H.mult 4 5 := by rw [H.symm]; exact hcross 5 4 (by decide) (by decide)
  refine test_weight_contradiction hH hm hDc fTri2 12 7 ?_ (by decide) (by decide) (by decide)
  refine forall_fin6_lt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [fTri2]; omega

private lemma not_compl_triangle_fin6 {H : EdgeMultigraph (Fin 6)}
    [DecidableRel H.underlying.Adj] {D c : ℕ} (hH : H.IsSquareAuxMultigraph D)
    (hm : 5 * D < 2 * H.edgeCount + 2 * c) (hDc : 118 * c ≤ D)
    (h3 : ∀ v : Fin 6, 3 ≤ H.underlying.degree v)
    (h02 : H.mult 0 2 = 0) (h05 : H.mult 0 5 = 0) (h25 : H.mult 2 5 = 0) : False := by
  have hcross : ∀ s t : Fin 6, s ∈ ({0, 2, 5} : Finset (Fin 6)) →
      t ∈ ({1, 3, 4} : Finset (Fin 6)) → 0 < H.mult s t := by
    intro s t hs ht
    by_contra h0
    have hsub : H.underlying.neighborFinset s ⊆ ({1, 3, 4} : Finset (Fin 6)).erase t := by
      intro x hx
      rw [mem_neighborFinset, EdgeMultigraph.underlying_adj] at hx
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro rfl; omega
      · have hs' : s = 0 ∨ s = 2 ∨ s = 5 := by simpa using hs
        rcases hs' with rfl | rfl | rfl <;> fin_cases x <;>
          simp_all [H.symm 2 0, H.symm 5 0, H.symm 5 2]
    have hle := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem ht] at hle
    have hcardB : ({1, 3, 4} : Finset (Fin 6)).card = 3 := by decide
    have hs3 := h3 s
    omega
  by_cases h13 : H.mult 1 3 = 0 <;> by_cases h14 : H.mult 1 4 = 0 <;> by_cases h34 : H.mult 3 4 = 0
  · -- Case 1: two disjoint triangles in `H.underlyingᶜ`.
    have c01 := hcross 0 1 (by decide) (by decide)
    have c03 := hcross 0 3 (by decide) (by decide)
    have c04 := hcross 0 4 (by decide) (by decide)
    have c12 : 0 < H.mult 1 2 := by rw [H.symm]; exact hcross 2 1 (by decide) (by decide)
    have c23 := hcross 2 3 (by decide) (by decide)
    have c24 := hcross 2 4 (by decide) (by decide)
    have c15 : 0 < H.mult 1 5 := by rw [H.symm]; exact hcross 5 1 (by decide) (by decide)
    have c35 : 0 < H.mult 3 5 := by rw [H.symm]; exact hcross 5 3 (by decide) (by decide)
    have c45 : 0 < H.mult 4 5 := by rw [H.symm]; exact hcross 5 4 (by decide) (by decide)
    refine test_weight_contradiction hH hm hDc fTri1 9 5 ?_ (by decide) (by decide) (by decide)
    refine forall_fin6_lt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [fTri1]; omega
  · exact tri_case2_fin6 hH hm hDc h02 h05 h25 hcross h13 h14 (by omega)
  · let e : Fin 6 ≃ Fin 6 := Equiv.swap 1 3
    have ⟨e0, e1, e2, e3, e4, e5⟩ :
        e 0 = 0 ∧ e 1 = 3 ∧ e 2 = 2 ∧ e 3 = 1 ∧ e 4 = 4 ∧ e 5 = 5 := by decide
    refine tri_case2_fin6 (comap_isSquareAux hH e) (by rwa [comap_edgeCount]) hDc
      (by change H.mult (e 0) (e 2) = 0; rw [e0, e2]; exact h02)
      (by change H.mult (e 0) (e 5) = 0; rw [e0, e5]; exact h05)
      (by change H.mult (e 2) (e 5) = 0; rw [e2, e5]; exact h25) (fun s t hs ht ↦ ?_)
      (by change H.mult (e 1) (e 3) = 0; rw [e1, e3, H.symm 3 1]; exact h13)
      (by change H.mult (e 1) (e 4) = 0; rw [e1, e4]; exact h34)
      (by change 0 < H.mult (e 3) (e 4); rw [e3, e4]; omega)
    have hse : e s = s := by
      rcases (by simpa using hs : s = 0 ∨ s = 2 ∨ s = 5) with rfl | rfl | rfl <;> assumption
    have hte : e t ∈ ({1, 3, 4} : Finset (Fin 6)) := by
      rcases (by simpa using ht : t = 1 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl <;> simp [e1, e3, e4]
    change 0 < H.mult (e s) (e t); rw [hse]; exact hcross s (e t) hs hte
  · exact compl_triangle_case3_fin6 hH hm hDc h02 h05 h25 hcross
  · let e : Fin 6 ≃ Fin 6 := Equiv.swap 1 4
    have ⟨e0, e1, e2, e3, e4, e5⟩ :
        e 0 = 0 ∧ e 1 = 4 ∧ e 2 = 2 ∧ e 3 = 3 ∧ e 4 = 1 ∧ e 5 = 5 := by decide
    refine tri_case2_fin6 (comap_isSquareAux hH e) (by rwa [comap_edgeCount]) hDc
      (by change H.mult (e 0) (e 2) = 0; rw [e0, e2]; exact h02)
      (by change H.mult (e 0) (e 5) = 0; rw [e0, e5]; exact h05)
      (by change H.mult (e 2) (e 5) = 0; rw [e2, e5]; exact h25) (fun s t hs ht ↦ ?_)
      (by change H.mult (e 1) (e 3) = 0; rw [e1, e3, H.symm 4 3]; exact h34)
      (by change H.mult (e 1) (e 4) = 0; rw [e1, e4, H.symm 4 1]; exact h14)
      (by change 0 < H.mult (e 3) (e 4); rw [e3, e4, H.symm 3 1]; omega)
    have hse : e s = s := by
      rcases (by simpa using hs : s = 0 ∨ s = 2 ∨ s = 5) with rfl | rfl | rfl <;> assumption
    have hte : e t ∈ ({1, 3, 4} : Finset (Fin 6)) := by
      rcases (by simpa using ht : t = 1 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl <;> simp [e1, e3, e4]
    change 0 < H.mult (e s) (e t); rw [hse]; exact hcross s (e t) hs hte
  · exact compl_triangle_case3_fin6 hH hm hDc h02 h05 h25 hcross
  · exact compl_triangle_case3_fin6 hH hm hDc h02 h05 h25 hcross
  · exact compl_triangle_case3_fin6 hH hm hDc h02 h05 h25 hcross

/-- The complement of the underlying simple graph of a `6`-vertex auxiliary multigraph is
triangle-free whenever `5 * D < 2 * H.edgeCount + 2 * c` and `118 * c ≤ D`. -/
theorem IsSquareAuxMultigraph.compl_underlying_triangleFree {T : Type*} [Fintype T]
    {H : EdgeMultigraph T} {D c : ℕ} (hH : H.IsSquareAuxMultigraph D)
    (hcard : Fintype.card T = 6) (hm : 5 * D < 2 * H.edgeCount + 2 * c) (hDc : 118 * c ≤ D) :
    H.underlyingᶜ.CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨x0, x2, x5, h02, h05, h25, hteq⟩ := Finset.card_eq_three.mp ht.card_eq
  let R : Finset T := Finset.univ \ t
  have hRcard : R.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ, hcard, ht.card_eq]
  obtain ⟨x1, x3, x4, h13, h14, h34, hReq⟩ := Finset.card_eq_three.mp hRcard
  have hdisj : ∀ y ∈ R, y ≠ x0 ∧ y ≠ x2 ∧ y ≠ x5 := fun y hy ↦ by
    have hnot : y ∉ t := (Finset.mem_sdiff.mp hy).2
    rw [hteq] at hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact ⟨hnot.1, hnot.2.1, hnot.2.2⟩
  have d1 := hdisj x1 (by simp [hReq]); have d3 := hdisj x3 (by simp [hReq])
  have d4 := hdisj x4 (by simp [hReq])
  have hnd : [x0, x1, x2, x3, x4, x5].Nodup := by
    simp [h02, h05, h25, h13, h14, h34, d1.1.symm, d3.1.symm, d4.1.symm,
      d1.2.1, d3.2.1.symm, d4.2.1.symm, d1.2.2, d3.2.2, d4.2.2]
  let e : Fin 6 ≃ T := equivOfSix hcard x0 x1 x2 x3 x4 x5 hnd
  have he0 : e 0 = x0 := rfl; have he2 : e 2 = x2 := rfl; have he5 : e 5 = x5 := rfl
  have hadj02 : H.mult x0 x2 = 0 :=
    (compl_adj_iff_mult_eq_zero H h02).mp (ht.1 (by simp [hteq]) (by simp [hteq]) h02)
  have hadj05 : H.mult x0 x5 = 0 :=
    (compl_adj_iff_mult_eq_zero H h05).mp (ht.1 (by simp [hteq]) (by simp [hteq]) h05)
  have hadj25 : H.mult x2 x5 = 0 :=
    (compl_adj_iff_mult_eq_zero H h25).mp (ht.1 (by simp [hteq]) (by simp [hteq]) h25)
  have hH' := comap_isSquareAux hH e
  have hm' : 5 * D < 2 * (comap H e).edgeCount + 2 * c := by rwa [comap_edgeCount]
  have h3 := hH'.three_le_underlying_degree (by simp) hm' (by omega)
  exact not_compl_triangle_fin6 hH' hm' hDc h3
    (by simpa [comap, he0, he2] using hadj02)
    (by simpa [comap, he0, he5] using hadj05)
    (by simpa [comap, he2, he5] using hadj25)

end TriangleFree

/-! ### Claim `lem:H0complete`: Completeness of `H₀*` and the `c = 0` bound -/

section CompleteGraph

private lemma no_p5_fin6 {H : EdgeMultigraph (Fin 6)} [DecidableRel H.underlyingᶜ.Adj]
    {D c : ℕ} (hH : H.IsSquareAuxMultigraph D) (hm : 5 * D < 2 * H.edgeCount + 2 * c)
    (hDc : 118 * c ≤ D) (hdeg : ∀ v : Fin 6, H.underlyingᶜ.degree v ≤ 2)
    (htri : H.underlyingᶜ.CliqueFree 3)
    {a b x d y : Fin 6} (hnd : [a, b, x, d, y].Nodup)
    (hab : H.underlyingᶜ.Adj a b) (hbx : H.underlyingᶜ.Adj b x)
    (hxd : H.underlyingᶜ.Adj x d) (hdy : H.underlyingᶜ.Adj d y) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨h_ab, h_ax, h_ad, h_ay⟩, ⟨h_bx, h_bd, h_by⟩, ⟨h_xd, h_xy⟩, h_dy, _⟩
  have hS : ({a, b, x, d, y} : Finset (Fin 6)).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair h_dy]
    · simp [h_xd, h_xy]
    · simp [h_bx, h_bd, h_by]
    · simp [h_ab, h_ax, h_ad, h_ay]
  have hRcard : (Finset.univ \ ({a, b, x, d, y} : Finset (Fin 6))).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hS]; decide
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hRcard
  have hz_mem : z ∈ Finset.univ \ ({a, b, x, d, y} : Finset (Fin 6)) := by
    rw [hz]; exact Finset.mem_singleton_self z
  have hz_not : z ∉ ({a, b, x, d, y} : Finset (Fin 6)) := (Finset.mem_sdiff.mp hz_mem).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
  rcases hz_not with ⟨h_za, h_zb, h_zx, h_zd, h_zy⟩
  have hnd6 : [a, b, x, d, y, z].Nodup := by
    simp [h_ab, h_ax, h_ad, h_ay, h_bx, h_bd, h_by, h_xd, h_xy, h_dy,
      Ne.symm h_za, Ne.symm h_zb, Ne.symm h_zx, Ne.symm h_zd, Ne.symm h_zy]
  have hx_not : ∀ w : Fin 6, w ≠ x → w ≠ b → w ≠ d → 0 < H.mult x w := fun w hwx hwb hwd ↦ by
    by_contra h0
    have hadj : H.underlyingᶜ.Adj x w := (compl_adj_iff_mult_eq_zero H (Ne.symm hwx)).mpr (by omega)
    rcases adj_eq_of_deg_le_two hdeg h_bd hbx.symm hxd hadj with rfl | rfl
    · exact hwb rfl
    · exact hwd rfl
  have hxa : 0 < H.mult a x := by rw [H.symm]; exact hx_not a h_ax h_ab h_ad
  have hxy : 0 < H.mult y x := by
    rw [H.symm]; exact hx_not y (Ne.symm h_xy) (Ne.symm h_by) (Ne.symm h_dy)
  have hxz : 0 < H.mult x z := hx_not z h_zx h_zb h_zd
  have hbd : 0 < H.mult b d := by
    by_contra h0
    exact not_triangle_of_cliqueFree htri hbx hxd
      ((compl_adj_iff_mult_eq_zero H h_bd).mpr (by omega))
  have hc1 := hH.sum_four_cross_mult_ge h_ax h_ab h_ad (Ne.symm h_bx) h_xd h_bd hxa hbd
  have hc2 := hH.sum_four_cross_mult_ge (Ne.symm h_xy) (Ne.symm h_by) (Ne.symm h_dy)
    (Ne.symm h_bx) h_xd h_bd hxy hbd
  have m_ab : H.mult a b = 0 := (compl_adj_iff_mult_eq_zero H h_ab).mp hab
  have m_xb : H.mult x b = 0 := (compl_adj_iff_mult_eq_zero H (Ne.symm h_bx)).mp hbx.symm
  have m_xd : H.mult x d = 0 := (compl_adj_iff_mult_eq_zero H h_xd).mp hxd
  have m_yd : H.mult y d = 0 := (compl_adj_iff_mult_eq_zero H (Ne.symm h_dy)).mp hdy.symm
  have mad : 0 < H.mult a d := by omega
  have myb : 0 < H.mult y b := by omega
  have hda := hH.edgeCount_add_mult_le_deg_add_two_mul mad
  have hdd := hH.edgeCount_add_mult_le_deg_add_two_mul (by rwa [H.symm] : 0 < H.mult d a)
  have hdy' := hH.edgeCount_add_mult_le_deg_add_two_mul myb
  have hdb := hH.edgeCount_add_mult_le_deg_add_two_mul (by rwa [H.symm] : 0 < H.mult b y)
  have hincxz := hH.edge_inc x z hxz
  let e : Fin 6 ≃ Fin 6 := equivOfSix (by simp) a b x d y z hnd6
  have hsum : 2 * H.edgeCount = H.deg a + H.deg b + H.deg x + H.deg d + H.deg y + H.deg z := by
    have h2 := two_mul_edgeCount_fin6 (comap H e)
    rw [comap_edgeCount] at h2
    simp only [comap_deg] at h2
    exact h2
  have s_da := H.symm d a; have s_by := H.symm b y
  omega

private lemma no_c4_fin6 {H : EdgeMultigraph (Fin 6)} {D c : ℕ}
    (hH : H.IsSquareAuxMultigraph D) (hm : 5 * D < 2 * H.edgeCount + 2 * c)
    (hDc : 118 * c ≤ D) (htri : H.underlyingᶜ.CliqueFree 3)
    {a b x d : Fin 6} (hax : a ≠ x) (hbd : b ≠ d)
    (hab : H.underlyingᶜ.Adj a b) (hbx : H.underlyingᶜ.Adj b x)
    (hxd : H.underlyingᶜ.Adj x d) (hda : H.underlyingᶜ.Adj d a) : False := by
  have hdiag : ∀ u v w : Fin 6, u ≠ w → H.underlyingᶜ.Adj u v → H.underlyingᶜ.Adj v w →
      0 < H.mult u w := fun u v w huw huv hvw ↦ by
    by_contra h0
    exact not_triangle_of_cliqueFree htri huv hvw
      ((compl_adj_iff_mult_eq_zero H huw).mpr (by omega))
  have hcross := hH.sum_four_cross_mult_ge hax hab.ne hda.ne.symm hbx.ne.symm hxd.ne hbd
    (hdiag a b x hax hab hbx) (hdiag b x d hbd hbx hxd)
  have m_ab : H.mult a b = 0 := (compl_adj_iff_mult_eq_zero H hab.ne).mp hab
  have m_ad : H.mult a d = 0 := (compl_adj_iff_mult_eq_zero H hda.ne.symm).mp hda.symm
  have m_xb : H.mult x b = 0 := (compl_adj_iff_mult_eq_zero H hbx.ne.symm).mp hbx.symm
  have m_xd : H.mult x d = 0 := (compl_adj_iff_mult_eq_zero H hxd.ne).mp hxd
  omega

private lemma case_p4_fin6 {H : EdgeMultigraph (Fin 6)} [DecidableRel H.underlyingᶜ.Adj]
    {D c : ℕ} (hH : H.IsSquareAuxMultigraph D) (hm : 5 * D < 2 * H.edgeCount + 2 * c)
    (hDc : 118 * c ≤ D) (hdeg : ∀ v : Fin 6, H.underlyingᶜ.degree v ≤ 2)
    (htri : H.underlyingᶜ.CliqueFree 3)
    (h23 : H.underlyingᶜ.Adj 2 3) (h34 : H.underlyingᶜ.Adj 3 4)
    (h45 : H.underlyingᶜ.Adj 4 5) : False := by
  have hn3 : ∀ x : Fin 6, H.underlyingᶜ.Adj 3 x → x = 2 ∨ x = 4 :=
    fun x hx ↦ adj_eq_of_deg_le_two hdeg (by decide) h23.symm h34 hx
  have hn4 : ∀ x : Fin 6, H.underlyingᶜ.Adj 4 x → x = 3 ∨ x = 5 :=
    fun x hx ↦ adj_eq_of_deg_le_two hdeg (by decide) h34.symm h45 hx
  have h25 : ¬ H.underlyingᶜ.Adj 2 5 := fun h ↦
    no_c4_fin6 hH hm hDc htri (by decide) (by decide) h23 h34 h45 h.symm
  have h02 : ¬ H.underlyingᶜ.Adj 0 2 := fun h ↦
    no_p5_fin6 hH hm hDc hdeg htri (by decide) h h23 h34 h45
  have h12 : ¬ H.underlyingᶜ.Adj 1 2 := fun h ↦
    no_p5_fin6 hH hm hDc hdeg htri (by decide) h h23 h34 h45
  have h05 : ¬ H.underlyingᶜ.Adj 0 5 := fun h ↦
    no_p5_fin6 hH hm hDc hdeg htri (by decide) h23 h34 h45 h.symm
  have h15 : ¬ H.underlyingᶜ.Adj 1 5 := fun h ↦
    no_p5_fin6 hH hm hDc hdeg htri (by decide) h23 h34 h45 h.symm
  have h03 : ¬ H.underlyingᶜ.Adj 0 3 := fun h ↦ by rcases hn3 0 h.symm with h' | h' <;> cases h'
  have h04 : ¬ H.underlyingᶜ.Adj 0 4 := fun h ↦ by rcases hn4 0 h.symm with h' | h' <;> cases h'
  have h13 : ¬ H.underlyingᶜ.Adj 1 3 := fun h ↦ by rcases hn3 1 h.symm with h' | h' <;> cases h'
  have h14 : ¬ H.underlyingᶜ.Adj 1 4 := fun h ↦ by rcases hn4 1 h.symm with h' | h' <;> cases h'
  have h24 : ¬ H.underlyingᶜ.Adj 2 4 := fun h ↦ by rcases hn4 2 h.symm with h' | h' <;> cases h'
  have h35 : ¬ H.underlyingᶜ.Adj 3 5 := fun h ↦ by rcases hn3 5 h with h' | h' <;> cases h'
  by_cases h01 : H.underlyingᶜ.Adj 0 1
  · refine test_compl_contradiction hH hm hDc fComp1 17 10 ?_ (by decide) (by decide) (by decide)
    refine forall_fin6_lt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [fComp1, h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25,
      h34, h35, h45]
  · refine test_compl_contradiction hH hm hDc fComp2 22 13 ?_ (by decide) (by decide) (by decide)
    refine forall_fin6_lt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [fComp2, h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25,
      h34, h35, h45]

private lemma case_p3_norm_fin6 {H : EdgeMultigraph (Fin 6)} {D c : ℕ}
    (hH : H.IsSquareAuxMultigraph D) (hm : 5 * D < 2 * H.edgeCount + 2 * c)
    (hDc : 118 * c ≤ D)
    (h01 : H.underlyingᶜ.Adj 0 1) (h05 : H.underlyingᶜ.Adj 0 5)
    (hn0 : ∀ x : Fin 6, H.underlyingᶜ.Adj 0 x → x = 1 ∨ x = 5)
    (h15 : ¬ H.underlyingᶜ.Adj 1 5)
    (h1x : ∀ x ∈ ({2, 3, 4} : Finset (Fin 6)), ¬ H.underlyingᶜ.Adj 1 x)
    (h5x : ∀ x ∈ ({2, 3, 4} : Finset (Fin 6)), ¬ H.underlyingᶜ.Adj 5 x)
    (hpat : (H.underlyingᶜ.Adj 2 3 ∧ H.underlyingᶜ.Adj 3 4 ∧ ¬ H.underlyingᶜ.Adj 2 4) ∨
      (H.underlyingᶜ.Adj 2 3 ∧ ¬ H.underlyingᶜ.Adj 3 4 ∧ ¬ H.underlyingᶜ.Adj 2 4) ∨
      (¬ H.underlyingᶜ.Adj 2 3 ∧ ¬ H.underlyingᶜ.Adj 3 4 ∧ ¬ H.underlyingᶜ.Adj 2 4)) : False := by
  have h02 : ¬ H.underlyingᶜ.Adj 0 2 := fun h ↦ by rcases hn0 2 h with h' | h' <;> cases h'
  have h03 : ¬ H.underlyingᶜ.Adj 0 3 := fun h ↦ by rcases hn0 3 h with h' | h' <;> cases h'
  have h04 : ¬ H.underlyingᶜ.Adj 0 4 := fun h ↦ by rcases hn0 4 h with h' | h' <;> cases h'
  have h12 := h1x 2 (by decide); have h13 := h1x 3 (by decide); have h14 := h1x 4 (by decide)
  have h25 : ¬ H.underlyingᶜ.Adj 2 5 := fun h ↦ h5x 2 (by decide) h.symm
  have h35 : ¬ H.underlyingᶜ.Adj 3 5 := fun h ↦ h5x 3 (by decide) h.symm
  have h45 : ¬ H.underlyingᶜ.Adj 4 5 := fun h ↦ h5x 4 (by decide) h.symm
  rcases hpat with ⟨h23, h34, h24⟩ | ⟨h23, h34, h24⟩ | ⟨h23, h34, h24⟩
  · refine test_compl_contradiction hH hm hDc fComp3 12 7 ?_ (by decide) (by decide) (by decide)
    refine forall_fin6_lt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [fComp3, h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25,
      h34, h35, h45]
  · refine test_compl_contradiction hH hm hDc fComp4 22 13 ?_ (by decide) (by decide) (by decide)
    refine forall_fin6_lt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [fComp4, h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25,
      h34, h35, h45]
  · refine test_compl_contradiction hH hm hDc fComp5 22 13 ?_ (by decide) (by decide) (by decide)
    refine forall_fin6_lt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [fComp5, h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25,
      h34, h35, h45]

private lemma case_p3_fin6 {H : EdgeMultigraph (Fin 6)} [DecidableRel H.underlyingᶜ.Adj]
    {D c : ℕ} (hH : H.IsSquareAuxMultigraph D) (hm : 5 * D < 2 * H.edgeCount + 2 * c)
    (hDc : 118 * c ≤ D) (hdeg : ∀ v : Fin 6, H.underlyingᶜ.degree v ≤ 2)
    (htri : H.underlyingᶜ.CliqueFree 3)
    (hno4 : ∀ a b x d : Fin 6, [a, b, x, d].Nodup →
      H.underlyingᶜ.Adj a b → H.underlyingᶜ.Adj b x → ¬ H.underlyingᶜ.Adj x d)
    (h01 : H.underlyingᶜ.Adj 0 1) (h05 : H.underlyingᶜ.Adj 0 5) : False := by
  have hn0 : ∀ x : Fin 6, H.underlyingᶜ.Adj 0 x → x = 1 ∨ x = 5 :=
    fun x hx ↦ adj_eq_of_deg_le_two hdeg (by decide) h01 h05 hx
  have h15 : ¬ H.underlyingᶜ.Adj 1 5 := fun h ↦ not_triangle_of_cliqueFree htri h01 h h05
  have h1x : ∀ x ∈ ({2, 3, 4} : Finset (Fin 6)), ¬ H.underlyingᶜ.Adj 1 x := fun x hx hadj ↦ by
    rcases (by simpa using hx : x = 2 ∨ x = 3 ∨ x = 4) with rfl | rfl | rfl <;>
      exact hno4 5 0 1 _ (by decide) h05.symm h01 hadj
  have h5x : ∀ x ∈ ({2, 3, 4} : Finset (Fin 6)), ¬ H.underlyingᶜ.Adj 5 x := fun x hx hadj ↦ by
    rcases (by simpa using hx : x = 2 ∨ x = 3 ∨ x = 4) with rfl | rfl | rfl <;>
      exact hno4 1 0 5 _ (by decide) h01.symm h05 hadj
  have hperm : ∀ e : Fin 6 ≃ Fin 6, e 0 = 0 → e 1 = 1 → e 5 = 5 →
      (∀ x : Fin 6, x ∈ ({2, 3, 4} : Finset (Fin 6)) → e x ∈ ({2, 3, 4} : Finset (Fin 6))) →
      (((comap H e).underlyingᶜ.Adj 2 3 ∧ (comap H e).underlyingᶜ.Adj 3 4 ∧
          ¬ (comap H e).underlyingᶜ.Adj 2 4) ∨
       ((comap H e).underlyingᶜ.Adj 2 3 ∧ ¬ (comap H e).underlyingᶜ.Adj 3 4 ∧
          ¬ (comap H e).underlyingᶜ.Adj 2 4) ∨
       (¬ (comap H e).underlyingᶜ.Adj 2 3 ∧ ¬ (comap H e).underlyingᶜ.Adj 3 4 ∧
          ¬ (comap H e).underlyingᶜ.Adj 2 4)) → False := by
    intro e he0 he1 he5 hB hpat
    refine case_p3_norm_fin6 (comap_isSquareAux hH e) (by rwa [comap_edgeCount]) hDc
      (by rwa [comap_compl_adj, he0, he1]) (by rwa [comap_compl_adj, he0, he5]) (fun x hx ↦ ?_)
      (by rwa [comap_compl_adj, he1, he5])
      (fun x hx ↦ by rw [comap_compl_adj, he1]; exact h1x (e x) (hB x hx))
      (fun x hx ↦ by rw [comap_compl_adj, he5]; exact h5x (e x) (hB x hx)) hpat
    rw [comap_compl_adj, he0] at hx
    rcases hn0 (e x) hx with h1 | h5
    · left; exact e.injective (h1.trans he1.symm)
    · right; exact e.injective (h5.trans he5.symm)
  by_cases h23 : H.underlyingᶜ.Adj 2 3 <;> by_cases h34 : H.underlyingᶜ.Adj 3 4 <;>
    by_cases h24 : H.underlyingᶜ.Adj 2 4
  · exact not_triangle_of_cliqueFree htri h23 h34 h24
  · exact hperm (Equiv.refl _) rfl rfl rfl (fun _ h ↦ h) (Or.inl ⟨h23, h34, h24⟩)
  · have ⟨e2, e3, e4⟩ : Equiv.swap (2 : Fin 6) 3 2 = 3 ∧ Equiv.swap (2 : Fin 6) 3 3 = 2 ∧
        Equiv.swap (2 : Fin 6) 3 4 = 4 := by decide
    refine hperm (Equiv.swap 2 3) (by decide) (by decide) (by decide) (by decide) (Or.inl ?_)
    simp only [comap_compl_adj, e2, e3, e4]
    exact ⟨h23.symm, h24, h34⟩
  · exact hperm (Equiv.refl _) rfl rfl rfl (fun _ h ↦ h) (Or.inr (Or.inl ⟨h23, h34, h24⟩))
  · have ⟨e2, e3, e4⟩ : Equiv.swap (3 : Fin 6) 4 2 = 2 ∧ Equiv.swap (3 : Fin 6) 4 3 = 4 ∧
        Equiv.swap (3 : Fin 6) 4 4 = 3 := by decide
    refine hperm (Equiv.swap 3 4) (by decide) (by decide) (by decide) (by decide) (Or.inl ?_)
    simp only [comap_compl_adj, e2, e3, e4]
    exact ⟨h24, h34.symm, h23⟩
  · have ⟨e2, e3, e4⟩ : Equiv.swap (2 : Fin 6) 4 2 = 4 ∧ Equiv.swap (2 : Fin 6) 4 3 = 3 ∧
        Equiv.swap (2 : Fin 6) 4 4 = 2 := by decide
    refine hperm (Equiv.swap 2 4) (by decide) (by decide) (by decide) (by decide)
      (Or.inr (Or.inl ?_))
    simp only [comap_compl_adj, e2, e3, e4]
    exact ⟨h34.symm, fun h ↦ h23 h.symm, fun h ↦ h24 h.symm⟩
  · have ⟨e2, e3, e4⟩ : Equiv.swap (3 : Fin 6) 4 2 = 2 ∧ Equiv.swap (3 : Fin 6) 4 3 = 4 ∧
        Equiv.swap (3 : Fin 6) 4 4 = 3 := by decide
    refine hperm (Equiv.swap 3 4) (by decide) (by decide) (by decide) (by decide)
      (Or.inr (Or.inl ?_))
    simp only [comap_compl_adj, e2, e3, e4]
    exact ⟨h24, fun h ↦ h34 h.symm, h23⟩
  · exact hperm (Equiv.refl _) rfl rfl rfl (fun _ h ↦ h) (Or.inr (Or.inr ⟨h23, h34, h24⟩))

private lemma case_matching_fin6 {H : EdgeMultigraph (Fin 6)} {D c : ℕ}
    (hH : H.IsSquareAuxMultigraph D) (hm : 5 * D < 2 * H.edgeCount + 2 * c)
    (hDc : 118 * c ≤ D)
    (hno3 : ∀ a b x : Fin 6, a ≠ x → H.underlyingᶜ.Adj a b → ¬ H.underlyingᶜ.Adj b x)
    (u v : Fin 6) (huv : H.underlyingᶜ.Adj u v) : False := by
  let R1 : Finset (Fin 6) := Finset.univ \ ({u, v} : Finset (Fin 6))
  have hR1card : R1.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair huv.ne]; decide
  have hnot1 : ∀ z ∈ R1, z ≠ u ∧ z ≠ v := fun z hz ↦ by
    have h := (Finset.mem_sdiff.mp hz).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
  by_cases hex2 : ∃ x ∈ R1, ∃ y ∈ R1, H.underlyingᶜ.Adj x y
  · obtain ⟨x, hxR, y, hyR, hxy⟩ := hex2
    let R2 : Finset (Fin 6) := R1 \ ({x, y} : Finset (Fin 6))
    have hsub2 : ({x, y} : Finset (Fin 6)) ⊆ R1 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hR2card : R2.card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub2, hR1card, Finset.card_pair hxy.ne]
    obtain ⟨p, q, hpq, hR2eq⟩ := Finset.card_eq_two.mp hR2card
    have hnot2 : ∀ z ∈ R2, z ≠ x ∧ z ≠ y ∧ z ≠ u ∧ z ≠ v := fun z hz ↦ by
      have h1 := Finset.mem_sdiff.mp hz; have h2 := h1.2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
      exact ⟨h2.1, h2.2, (hnot1 z h1.1).1, (hnot1 z h1.1).2⟩
    have dx := hnot1 x hxR; have dy := hnot1 y hyR
    have dp := hnot2 p (by simp [hR2eq]); have dq := hnot2 q (by simp [hR2eq])
    have hnd6 : [x, p, q, u, v, y].Nodup := by
      simp [hxy.ne, huv.ne, hpq, dx, dy.1.symm, dy.2.symm,
        dp.1.symm, dp.2.1, dp.2.2, dq.1.symm, dq.2.1, dq.2.2]
    let e : Fin 6 ≃ Fin 6 := equivOfSix (by simp) x p q u v y hnd6
    have hH' := comap_isSquareAux hH e
    have hm' : 5 * D < 2 * (comap H e).edgeCount + 2 * c := by rwa [comap_edgeCount]
    have hno3' : ∀ a b r : Fin 6, a ≠ r → (comap H e).underlyingᶜ.Adj a b →
        ¬ (comap H e).underlyingᶜ.Adj b r := fun a b r har h1 h2 ↦
      hno3 (e a) (e b) (e r) (e.injective.ne har)
        ((comap_compl_adj H e a b).mp h1) ((comap_compl_adj H e b r).mp h2)
    have h05 : (comap H e).underlyingᶜ.Adj 0 5 := (comap_compl_adj H e 0 5).mpr hxy
    have h34 : (comap H e).underlyingᶜ.Adj 3 4 := (comap_compl_adj H e 3 4).mpr huv
    have h01 : ¬ (comap H e).underlyingᶜ.Adj 0 1 := fun h ↦ by
      have := adj_eq_of_no_p3 hno3' h05 h; cases this
    have h02 : ¬ (comap H e).underlyingᶜ.Adj 0 2 := fun h ↦ by
      have := adj_eq_of_no_p3 hno3' h05 h; cases this
    have h03 : ¬ (comap H e).underlyingᶜ.Adj 0 3 := fun h ↦ by
      have := adj_eq_of_no_p3 hno3' h05 h; cases this
    have h04 : ¬ (comap H e).underlyingᶜ.Adj 0 4 := fun h ↦ by
      have := adj_eq_of_no_p3 hno3' h05 h; cases this
    have h13 : ¬ (comap H e).underlyingᶜ.Adj 1 3 := fun h ↦ by
      have := adj_eq_of_no_p3 hno3' h34 h.symm; cases this
    have h14 : ¬ (comap H e).underlyingᶜ.Adj 1 4 := fun h ↦ by
      have := adj_eq_of_no_p3 hno3' h34.symm h.symm; cases this
    have h15 : ¬ (comap H e).underlyingᶜ.Adj 1 5 := fun h ↦ by
      have := adj_eq_of_no_p3 hno3' h05.symm h.symm; cases this
    have h23 : ¬ (comap H e).underlyingᶜ.Adj 2 3 := fun h ↦ by
      have := adj_eq_of_no_p3 hno3' h34 h.symm; cases this
    have h24 : ¬ (comap H e).underlyingᶜ.Adj 2 4 := fun h ↦ by
      have := adj_eq_of_no_p3 hno3' h34.symm h.symm; cases this
    have h25 : ¬ (comap H e).underlyingᶜ.Adj 2 5 := fun h ↦ by
      have := adj_eq_of_no_p3 hno3' h05.symm h.symm; cases this
    have h35 : ¬ (comap H e).underlyingᶜ.Adj 3 5 := fun h ↦ by
      have := adj_eq_of_no_p3 hno3' h34 h; cases this
    have h45 : ¬ (comap H e).underlyingᶜ.Adj 4 5 := fun h ↦ by
      have := adj_eq_of_no_p3 hno3' h34.symm h; cases this
    by_cases h12 : (comap H e).underlyingᶜ.Adj 1 2
    · refine test_compl_contradiction hH' hm' hDc fComp6 24 14 ?_
        (by decide) (by decide) (by decide)
      refine forall_fin6_lt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals simp [fComp6, h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25,
        h34, h35, h45]
    · refine test_compl_contradiction hH' hm' hDc fComp7 17 10 ?_
        (by decide) (by decide) (by decide)
      refine forall_fin6_lt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals simp [fComp7, h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25,
        h34, h35, h45]
  · push Not at hex2
    obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (show 0 < R1.card by omega)
    have hR1' : (R1.erase w0).card = 3 := by rw [Finset.card_erase_of_mem hw0, hR1card]
    obtain ⟨w1, w2, w5, h12', h15', h25', hReq⟩ := Finset.card_eq_three.mp hR1'
    have hmemE : ∀ z : Fin 6, z ∈ R1.erase w0 → z ≠ w0 ∧ z ∈ R1 := fun z hz ↦
      Finset.mem_erase.mp hz
    have e1 := hmemE w1 (by simp [hReq]); have e2 := hmemE w2 (by simp [hReq])
    have e5 := hmemE w5 (by simp [hReq])
    have m0 := hnot1 w0 hw0; have m1 := hnot1 w1 e1.2; have m2 := hnot1 w2 e2.2
    have m5 := hnot1 w5 e5.2
    have hnd6 : [w0, w1, w2, u, v, w5].Nodup := by
      simp [huv.ne, h12', h15', h25', e1.1.symm, e2.1.symm, e5.1.symm,
        m0, m1, m2, m5.1.symm, m5.2.symm]
    let e : Fin 6 ≃ Fin 6 := equivOfSix (by simp) w0 w1 w2 u v w5 hnd6
    have hH' := comap_isSquareAux hH e
    have hm' : 5 * D < 2 * (comap H e).edgeCount + 2 * c := by rwa [comap_edgeCount]
    have hno3' : ∀ a b r : Fin 6, a ≠ r → (comap H e).underlyingᶜ.Adj a b →
        ¬ (comap H e).underlyingᶜ.Adj b r := fun a b r har h1 h2 ↦
      hno3 (e a) (e b) (e r) (e.injective.ne har)
        ((comap_compl_adj H e a b).mp h1) ((comap_compl_adj H e b r).mp h2)
    have h34 : (comap H e).underlyingᶜ.Adj 3 4 := (comap_compl_adj H e 3 4).mpr huv
    have h01 : ¬ (comap H e).underlyingᶜ.Adj 0 1 := by
      rw [comap_compl_adj]; exact hex2 w0 hw0 w1 e1.2
    have h02 : ¬ (comap H e).underlyingᶜ.Adj 0 2 := by
      rw [comap_compl_adj]; exact hex2 w0 hw0 w2 e2.2
    have h05 : ¬ (comap H e).underlyingᶜ.Adj 0 5 := by
      rw [comap_compl_adj]; exact hex2 w0 hw0 w5 e5.2
    have h12 : ¬ (comap H e).underlyingᶜ.Adj 1 2 := by
      rw [comap_compl_adj]; exact hex2 w1 e1.2 w2 e2.2
    have h15 : ¬ (comap H e).underlyingᶜ.Adj 1 5 := by
      rw [comap_compl_adj]; exact hex2 w1 e1.2 w5 e5.2
    have h25 : ¬ (comap H e).underlyingᶜ.Adj 2 5 := by
      rw [comap_compl_adj]; exact hex2 w2 e2.2 w5 e5.2
    have h03 : ¬ (comap H e).underlyingᶜ.Adj 0 3 := fun h ↦ by
      have := adj_eq_of_no_p3 hno3' h34 h.symm; cases this
    have h04 : ¬ (comap H e).underlyingᶜ.Adj 0 4 := fun h ↦ by
      have := adj_eq_of_no_p3 hno3' h34.symm h.symm; cases this
    have h13 : ¬ (comap H e).underlyingᶜ.Adj 1 3 := fun h ↦ by
      have := adj_eq_of_no_p3 hno3' h34 h.symm; cases this
    have h14 : ¬ (comap H e).underlyingᶜ.Adj 1 4 := fun h ↦ by
      have := adj_eq_of_no_p3 hno3' h34.symm h.symm; cases this
    have h23 : ¬ (comap H e).underlyingᶜ.Adj 2 3 := fun h ↦ by
      have := adj_eq_of_no_p3 hno3' h34 h.symm; cases this
    have h24 : ¬ (comap H e).underlyingᶜ.Adj 2 4 := fun h ↦ by
      have := adj_eq_of_no_p3 hno3' h34.symm h.symm; cases this
    have h35 : ¬ (comap H e).underlyingᶜ.Adj 3 5 := fun h ↦ by
      have := adj_eq_of_no_p3 hno3' h34 h; cases this
    have h45 : ¬ (comap H e).underlyingᶜ.Adj 4 5 := fun h ↦ by
      have := adj_eq_of_no_p3 hno3' h34.symm h; cases this
    refine test_compl_contradiction hH' hm' hDc fComp8 22 13 ?_ (by decide) (by decide) (by decide)
    refine forall_fin6_lt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [fComp8, h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25,
      h34, h35, h45]

private lemma underlying_eq_top_fin6 {H : EdgeMultigraph (Fin 6)} {D c : ℕ}
    (hH : H.IsSquareAuxMultigraph D) (hm : 5 * D < 2 * H.edgeCount + 2 * c)
    (hDc : 118 * c ≤ D) : H.underlying = ⊤ := by
  classical
  by_contra hntop
  have hex_edge : ∃ u v : Fin 6, H.underlyingᶜ.Adj u v := by
    by_contra hnone
    push Not at hnone
    apply hntop
    ext u v
    simp only [top_adj]
    refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
    by_contra hna
    exact hnone u v ⟨hne, hna⟩
  -- Case A: `H.underlyingᶜ` contains a path `P_4` (length 3).
  by_cases hp4 : ∃ a b x d : Fin 6, [a, b, x, d].Nodup ∧
      H.underlyingᶜ.Adj a b ∧ H.underlyingᶜ.Adj b x ∧ H.underlyingᶜ.Adj x d
  · obtain ⟨a, b, x, d, hnd4, hab, hbx, hxd⟩ := hp4
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd4
    have hS4 : ({a, b, x, d} : Finset (Fin 6)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hnd4.2.2.1]
      · simp [hnd4.2.1]
      · simp [hnd4.1]
    have hRcard : (Finset.univ \ ({a, b, x, d} : Finset (Fin 6))).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hS4]; decide
    obtain ⟨w0, w1, hw01, hReq⟩ := Finset.card_eq_two.mp hRcard
    have hdisj : ∀ y ∈ Finset.univ \ ({a, b, x, d} : Finset (Fin 6)),
        y ≠ a ∧ y ≠ b ∧ y ≠ x ∧ y ≠ d := fun y hy ↦ by
      have hnot := (Finset.mem_sdiff.mp hy).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact ⟨hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2⟩
    have d0 := hdisj w0 (by simp [hReq]); have d1 := hdisj w1 (by simp [hReq])
    have hnd6 : [w0, w1, a, b, x, d].Nodup := by simp [hw01, d0, d1, hnd4]
    let e : Fin 6 ≃ Fin 6 := equivOfSix (by simp) w0 w1 a b x d hnd6
    have hH' := comap_isSquareAux hH e
    have hm' : 5 * D < 2 * (comap H e).edgeCount + 2 * c := by rwa [comap_edgeCount]
    have hdeg' := compl_degree_le_two (hH'.three_le_underlying_degree (by simp) hm' (by omega))
    have htri' := hH'.compl_underlying_triangleFree (by simp) hm' hDc
    exact case_p4_fin6 hH' hm' hDc hdeg' htri'
      ((comap_compl_adj H e 2 3).mpr hab) ((comap_compl_adj H e 3 4).mpr hbx)
      ((comap_compl_adj H e 4 5).mpr hxd)
  push Not at hp4
  -- Case B: no `P_4`, and `H.underlyingᶜ` contains a path `P_3` (length 2).
  by_cases hp3 : ∃ a b x : Fin 6, a ≠ x ∧ H.underlyingᶜ.Adj a b ∧ H.underlyingᶜ.Adj b x
  · obtain ⟨a, b, x, hax, hab, hbx⟩ := hp3
    have hS3 : ({b, a, x} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hax]
      simp [hab.ne.symm, hbx.ne]
    have hRcard : (Finset.univ \ ({b, a, x} : Finset (Fin 6))).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hS3]; decide
    obtain ⟨w2, w3, w4, h23, h24, h34, hReq⟩ := Finset.card_eq_three.mp hRcard
    have hdisj : ∀ y ∈ Finset.univ \ ({b, a, x} : Finset (Fin 6)),
        y ≠ b ∧ y ≠ a ∧ y ≠ x := fun y hy ↦ by
      have hnot := (Finset.mem_sdiff.mp hy).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact ⟨hnot.1, hnot.2.1, hnot.2.2⟩
    have d2 := hdisj w2 (by simp [hReq]); have d3 := hdisj w3 (by simp [hReq])
    have d4 := hdisj w4 (by simp [hReq])
    have hnd6 : [b, a, w2, w3, w4, x].Nodup := by
      simp [hab.ne.symm, hbx.ne, hax, h23, h24, h34, d2.1.symm, d3.1.symm, d4.1.symm,
        d2.2.1.symm, d3.2.1.symm, d4.2.1.symm, d2.2.2, d3.2.2, d4.2.2]
    let e : Fin 6 ≃ Fin 6 := equivOfSix (by simp) b a w2 w3 w4 x hnd6
    have hH' := comap_isSquareAux hH e
    have hm' : 5 * D < 2 * (comap H e).edgeCount + 2 * c := by rwa [comap_edgeCount]
    have hdeg' := compl_degree_le_two (hH'.three_le_underlying_degree (by simp) hm' (by omega))
    have htri' := hH'.compl_underlying_triangleFree (by simp) hm' hDc
    have hno4' : ∀ p q r s : Fin 6, [p, q, r, s].Nodup →
        (comap H e).underlyingᶜ.Adj p q → (comap H e).underlyingᶜ.Adj q r →
        ¬ (comap H e).underlyingᶜ.Adj r s := fun p q r s hnd h1 h2 h3 ↦
      hp4 (e p) (e q) (e r) (e s) (hnd.map e.injective)
        ((comap_compl_adj H e p q).mp h1) ((comap_compl_adj H e q r).mp h2)
        ((comap_compl_adj H e r s).mp h3)
    exact case_p3_fin6 hH' hm' hDc hdeg' htri' hno4'
      ((comap_compl_adj H e 0 1).mpr hab.symm) ((comap_compl_adj H e 0 5).mpr hbx)
  push Not at hp3
  -- Case C: no `P_3`, so `H.underlyingᶜ` is a nonempty matching of size 1, 2, or 3.
  obtain ⟨u, v, huv⟩ := hex_edge
  exact case_matching_fin6 hH hm hDc hp3 u v huv

/-- The underlying simple graph of a `6`-vertex auxiliary multigraph is complete whenever
`5 * D < 2 * H.edgeCount + 2 * c` and `118 * c ≤ D`. -/
theorem IsSquareAuxMultigraph.underlying_eq_top {T : Type*} [Fintype T] {H : EdgeMultigraph T}
    {D c : ℕ} (hH : H.IsSquareAuxMultigraph D) (hcard : Fintype.card T = 6)
    (hm : 5 * D < 2 * H.edgeCount + 2 * c) (hDc : 118 * c ≤ D) :
    H.underlying = ⊤ := by
  let e : Fin 6 ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  have htop : (comap H e).underlying = ⊤ :=
    underlying_eq_top_fin6 (comap_isSquareAux hH e) (by rwa [comap_edgeCount]) hDc
  ext u v
  simp only [top_adj]
  refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
  have heq : (comap H e).underlying.Adj (e.symm u) (e.symm v) := by
    rw [htop, top_adj]
    exact e.symm.injective.ne huv
  simpa [EdgeMultigraph.underlying_adj, comap] using heq

/-- Every finite square-clique auxiliary multigraph satisfies `2 * H.edgeCount ≤ 5 * D`. -/
theorem IsSquareAuxMultigraph.two_mul_edgeCount_le_five_mul {T : Type*} [Fintype T]
    {H : EdgeMultigraph T} {D : ℕ} (hH : H.IsSquareAuxMultigraph D) :
    2 * H.edgeCount ≤ 5 * D := by
  by_contra hlt
  push Not at hlt
  have h5 := hH.five_le_card (c := 0) (by omega) (by omega)
  have h6 := hH.card_le_six (c := 0) (by omega) (by omega) (by omega)
  have h56 : Fintype.card T = 5 ∨ Fintype.card T = 6 := by omega
  rcases h56 with hcard5 | hcard6
  · have hsum : 2 * H.edgeCount ≤ Fintype.card T * D := by
      calc 2 * H.edgeCount = ∑ v : T, H.deg v := H.sum_deg_eq_two_mul_edgeCount.symm
        _ ≤ ∑ _v : T, D := Finset.sum_le_sum fun v _ ↦ hH.deg_le v
        _ = Fintype.card T * D := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hcard5] at hsum
    omega
  · have htop := hH.underlying_eq_top (c := 0) hcard6 (by omega) (by omega)
    exact hH.not_underlying_eq_top_of_card_six_of_gt hcard6 htop hlt

end CompleteGraph

end EdgeMultigraph

end Papers.arxiv_2311_02914
