module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elkaïoum M. Moutuou, Obaï B. K. Ali, Habib
   Benali, "Topology and spectral interconnectivities of higher-order multilayer networks",
   arXiv:2305.05860 (v1), https://arxiv.org/abs/2305.05860v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05860.CrossHomology

import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Tactic.FinCases

/-!
# Kites, Cones, and the `(0, 0)`-Cross-Homology Theorem

Top and bottom kites, kite cross-chains, cones, closed and open cones, fiber reachability criteria,
cone cycles, Theorem A.1 generating and fiber-component sum formulas
for `H^{(1)}_{0,0}(X)` and `H^{(2)}_{0,0}(X)`, and the `K_{1,3}` counterexample to single-kite
boundary ordering.

## Main declarations

- `Papers.arxiv_2305_05860.IsTopKite`, `Papers.arxiv_2305_05860.IsBotKite`,
  `Papers.arxiv_2305_05860.kiteCellTop`, `Papers.arxiv_2305_05860.kiteCellBot`,
  `Papers.arxiv_2305_05860.kiteChainTop`, `Papers.arxiv_2305_05860.kiteChainBot`.
- `Papers.arxiv_2305_05860.IsTopCone`, `Papers.arxiv_2305_05860.IsBotCone`,
  `Papers.arxiv_2305_05860.IsClosedTopCone`, `Papers.arxiv_2305_05860.IsOpenTopCone`,
  `Papers.arxiv_2305_05860.IsClosedBotCone`, `Papers.arxiv_2305_05860.IsOpenBotCone`,
  `Papers.arxiv_2305_05860.topConeCycle`, `Papers.arxiv_2305_05860.botConeCycle`.
- `Papers.arxiv_2305_05860.topCrossHomology_zero_zero_eq_span_cones`,
  `Papers.arxiv_2305_05860.botCrossHomology_zero_zero_eq_span_cones`,
  `Papers.arxiv_2305_05860.exists_topCone_basis`,
  `Papers.arxiv_2305_05860.exists_botCone_basis`,
  `Papers.arxiv_2305_05860.bettiTop_zero_zero_eq_sum_fiber`,
  `Papers.arxiv_2305_05860.bettiBot_zero_zero_eq_sum_fiber`,
  `Papers.arxiv_2305_05860.range_topIncBoundary_zero_zero_eq_span_kite`,
  `Papers.arxiv_2305_05860.range_botIncBoundary_zero_zero_eq_span_kite`.
- `Papers.arxiv_2305_05860.k13StarGraph`, `Papers.arxiv_2305_05860.k13StarBicomplex`,
  `Papers.arxiv_2305_05860.k13StarBadBoundary`,
  `Papers.arxiv_2305_05860.not_isTopKite_k13StarBicomplex_perm`.
- `Papers.arxiv_2305_05860.multiConeCeGraph`, `Papers.arxiv_2305_05860.multiConeCeBicomplex`,
  `Papers.arxiv_2305_05860.multiConeCeCycle`,
  `Papers.arxiv_2305_05860.isTopCone_multiConeCe_consecutive`,
  `Papers.arxiv_2305_05860.multiConeCeCycle_mem_ker_and_range`.

## Source correspondence

- `SI_cones_kites.tex`: `IsTopKite`, `IsBotKite`, `kiteChainTop`, `kiteChainBot`, `IsTopCone`,
  `IsBotCone`, `IsClosedTopCone`, `IsOpenTopCone`, `\label{thm:cross-Betti}` cone-span, basis,
  and fiber-component Betti sum theorems.

## Formalization Notes

- In `SI_cones_kites.tex:39-43`, consecutive cones `(v^1_{i_1}, v^1_{i_2}, v^2_j), ...` with
  coefficients summing to `0` need not define a non-exact cycle (`multiConeCeBicomplex`,
  `isTopCone_multiConeCe_consecutive`, `multiConeCeCycle_mem_ker_and_range`).
- In `SI_cones_kites.tex:63-84`, a `(0, 0)`-boundary on `M_r` fiber vertices need not arise from
  a single kite permutation (`k13StarBicomplex`, `k13StarBadBoundary_mem_range`,
  `k13StarBadBoundary_support_all`, `not_isTopKite_k13StarBicomplex_perm`); the span claim at
  line 84 holds (`range_topIncBoundary_zero_zero_eq_span_kite`).
-/

public section
noncomputable section
open Finset
namespace Papers.arxiv_2305_05860

/-! ### 1. Kites, cones, open and closed cones, and fiber criteria -/

section KitesAndCones
variable {V₁ V₂ : Type*}

/-- A top kite from `V₁` to `v₂ : V₂`: a nonempty list `l` of top vertices linked to `v₂` in
which consecutive pairs form distinct `(1, 0)`-cross-triangles with `v₂`. -/
@[expose] def IsTopKite (X : CrossBicomplex V₁ V₂) (v₂ : V₂) (l : List V₁) : Prop :=
  let _ := Classical.decEq V₁
  l ≠ [] ∧ (∀ v ∈ l, ({v}, {v₂}) ∈ X) ∧
    ∀ i (hi : i + 1 < l.length), l[i] ≠ l[i + 1] ∧ ({l[i], l[i + 1]}, {v₂}) ∈ X
/-- Characterization of `IsTopKite` under `[DecidableEq V₁]`. -/
@[simp, grind =]
theorem isTopKite_iff [DecidableEq V₁] {X : CrossBicomplex V₁ V₂} {v₂ : V₂} {l : List V₁} :
    IsTopKite X v₂ l ↔ l ≠ [] ∧ (∀ v ∈ l, ({v}, {v₂}) ∈ X) ∧
      ∀ i (hi : i + 1 < l.length), l[i] ≠ l[i + 1] ∧ ({l[i], l[i + 1]}, {v₂}) ∈ X := by
  dsimp only [IsTopKite]; convert Iff.rfl
/-- A bottom kite from `V₂` to `v₁ : V₁`: a top kite from `V₂` to `v₁` in `X.swap`. -/
@[expose] def IsBotKite (X : CrossBicomplex V₁ V₂) (v₁ : V₁) (l : List V₂) : Prop :=
  IsTopKite X.swap v₁ l
/-- Definitional characterization of `IsBotKite`. -/
theorem isBotKite_def (X : CrossBicomplex V₁ V₂) (v₁ : V₁) (l : List V₂) :
    IsBotKite X v₁ l ↔ IsTopKite X.swap v₁ l := Iff.rfl
/-- Explicit characterization of `IsBotKite` under `[DecidableEq V₂]`. -/
@[simp, grind =] theorem isBotKite_iff [DecidableEq V₂] {X : CrossBicomplex V₁ V₂} {v₁ : V₁}
    {l : List V₂} : IsBotKite X v₁ l ↔ l ≠ [] ∧ (∀ v ∈ l, ({v₁}, {v}) ∈ X) ∧
      ∀ i (hi : i + 1 < l.length), l[i] ≠ l[i + 1] ∧ ({v₁}, {l[i], l[i + 1]}) ∈ X := by
  simp [isBotKite_def, isTopKite_iff]

/-- Dropping a prefix strictly before the end of a top kite yields a top kite. -/
theorem IsTopKite.drop {X : CrossBicomplex V₁ V₂} {v₂ : V₂} {l : List V₁}
    (hl : IsTopKite X v₂ l) {r : ℕ} (hr : r < l.length) : IsTopKite X v₂ (l.drop r) := by
  classical
  rw [isTopKite_iff] at hl ⊢
  refine ⟨List.ne_nil_of_length_pos (by simp; omega),
    fun v hv ↦ hl.2.1 v (List.mem_of_mem_drop hv), fun i hi ↦ ?_⟩
  rw [List.length_drop] at hi
  simpa [List.getElem_drop, Nat.add_assoc] using hl.2.2 (r + i) (by omega)
/-- Taking a positive-length prefix of a top kite yields a top kite. -/
theorem IsTopKite.take {X : CrossBicomplex V₁ V₂} {v₂ : V₂} {l : List V₁}
    (hl : IsTopKite X v₂ l) {m : ℕ} (hm : 0 < m) : IsTopKite X v₂ (l.take m) := by
  classical
  rw [isTopKite_iff] at hl ⊢
  refine ⟨List.ne_nil_of_length_pos (by
      rw [List.length_take, lt_min_iff]; exact ⟨hm, List.length_pos_of_ne_nil hl.1⟩),
    fun v hv ↦ hl.2.1 v (List.mem_of_mem_take hv), fun i hi ↦ ?_⟩
  rw [List.length_take] at hi; simpa [List.getElem_take] using hl.2.2 i (by omega)
/-- Contiguous slice of a top kite with endpoints `l[r]` and `l[r + q]`. -/
theorem IsTopKite.slice {X : CrossBicomplex V₁ V₂} {v₂ : V₂} {l : List V₁}
    (hl : IsTopKite X v₂ l) {r q : ℕ} (hrq : r + q < l.length) :
    IsTopKite X v₂ ((l.drop r).take (q + 1)) ∧ ((l.drop r).take (q + 1)).head? = some l[r] ∧
      ((l.drop r).take (q + 1)).getLast? = some l[r + q] := by
  have hsub := (hl.drop (by omega : r < l.length)).take (Nat.succ_pos q)
  have hlen : ((l.drop r).take (q + 1)).length = q + 1 := by
    rw [List.length_take, List.length_drop]; omega
  refine ⟨hsub, ?_, ?_⟩
  · rw [List.head?_eq_some_head hsub.1, List.head_eq_getElem]; simp [List.getElem_take,
      List.getElem_drop]
  · rw [List.getLast?_eq_some_getLast hsub.1, List.getLast_eq_getElem]; simp [hlen,
      List.getElem_take, List.getElem_drop]
/-- Reversing a top kite yields a top kite with swapped endpoints. -/
theorem IsTopKite.reverse {X : CrossBicomplex V₁ V₂} {v₂ : V₂} {l : List V₁}
    (hl : IsTopKite X v₂ l) : IsTopKite X v₂ l.reverse := by
  classical
  rw [isTopKite_iff] at hl ⊢
  refine ⟨List.reverse_ne_nil_iff.mpr hl.1, fun v hv ↦ hl.2.1 v (List.mem_reverse.mp hv),
    fun i hi ↦ ?_⟩
  rw [List.length_reverse] at hi
  obtain ⟨hne, hmem⟩ := hl.2.2 (l.length - 1 - (i + 1)) (by omega)
  have heq : l[l.length - 1 - (i + 1) + 1] = l[l.length - 1 - i] := by congr 1; omega
  simp only [List.getElem_reverse]
  exact ⟨fun h ↦ hne (heq ▸ h.symm), by rw [Finset.pair_comm, ← heq]; exact hmem⟩
/-- Contiguous slice of a bottom kite. -/
theorem IsBotKite.slice {X : CrossBicomplex V₁ V₂} {v₁ : V₁} {l : List V₂}
    (hl : IsBotKite X v₁ l) {r q : ℕ} (hrq : r + q < l.length) :
    IsBotKite X v₁ ((l.drop r).take (q + 1)) ∧ ((l.drop r).take (q + 1)).head? = some l[r] ∧
      ((l.drop r).take (q + 1)).getLast? = some l[r + q] := IsTopKite.slice hl hrq
/-- Reversing a bottom kite yields a bottom kite. -/
theorem IsBotKite.reverse {X : CrossBicomplex V₁ V₂} {v₁ : V₁} {l : List V₂}
    (hl : IsBotKite X v₁ l) : IsBotKite X v₁ l.reverse := IsTopKite.reverse hl
/-- Boundary triple `(head, getLast, v₂)` of a top kite `l` to `v₂`. -/
@[expose] def kiteBoundaryTop {X : CrossBicomplex V₁ V₂} {v₂ : V₂} {l : List V₁}
    (hl : IsTopKite X v₂ l) : V₁ × V₁ × V₂ := (l.head hl.1, l.getLast hl.1, v₂)
/-- Definitional equation for `kiteBoundaryTop`. -/
theorem kiteBoundaryTop_def {X : CrossBicomplex V₁ V₂} {v₂ : V₂} {l : List V₁}
    (hl : IsTopKite X v₂ l) : kiteBoundaryTop hl = (l.head hl.1, l.getLast hl.1, v₂) := rfl
/-- Boundary triple `(head, getLast, v₁)` of a bottom kite `l` to `v₁`. -/
@[expose] def kiteBoundaryBot {X : CrossBicomplex V₁ V₂} {v₁ : V₁} {l : List V₂}
    (hl : IsBotKite X v₁ l) : V₂ × V₂ × V₁ := (l.head hl.1, l.getLast hl.1, v₁)
/-- Definitional equation for `kiteBoundaryBot`. -/
theorem kiteBoundaryBot_def {X : CrossBicomplex V₁ V₂} {v₁ : V₁} {l : List V₂}
    (hl : IsBotKite X v₁ l) : kiteBoundaryBot hl = (l.head hl.1, l.getLast hl.1, v₁) := rfl
/-- The `r`-th `(1, 0)`-cross-triangle cell of a top kite `l` to `v₂`. -/
@[expose] def kiteCellTop {X : CrossBicomplex V₁ V₂} {v₂ : V₂} {l : List V₁}
    (hl : IsTopKite X v₂ l) (r : Fin (l.length - 1)) : X.Cell 1 0 :=
  let _ := Classical.decEq V₁
  have hstep := (isTopKite_iff.mp hl).2.2 r.1 (by omega)
  ⟨({l[r.1], l[r.1 + 1]}, {v₂}), hstep.2, by rw [Finset.card_pair hstep.1]; norm_num, by simp⟩
/-- Underlying finset pair of `kiteCellTop hl r`. -/
@[simp] theorem kiteCellTop_val [DecidableEq V₁] {X : CrossBicomplex V₁ V₂} {v₂ : V₂}
    {l : List V₁} (hl : IsTopKite X v₂ l) (r : Fin (l.length - 1)) :
    (kiteCellTop hl r).1 = ({l[r.1], l[r.1 + 1]}, {v₂}) :=
  Prod.ext (Finset.ext fun _ ↦ by simp [kiteCellTop]) rfl
/-- The `r`-th `(0, 1)`-cross-triangle cell of a bottom kite `l` to `v₁`. -/
@[expose] def kiteCellBot {X : CrossBicomplex V₁ V₂} {v₁ : V₁} {l : List V₂}
    (hl : IsBotKite X v₁ l) (r : Fin (l.length - 1)) : X.Cell 0 1 :=
  (CrossBicomplex.Cell.swapEquiv X 0 1).symm (kiteCellTop hl r)
/-- Underlying finset pair of `kiteCellBot hl r`. -/
@[simp] theorem kiteCellBot_val [DecidableEq V₂] {X : CrossBicomplex V₁ V₂} {v₁ : V₁}
    {l : List V₂} (hl : IsBotKite X v₁ l) (r : Fin (l.length - 1)) :
    (kiteCellBot hl r).1 = ({v₁}, {l[r.1], l[r.1 + 1]}) :=
  Prod.ext rfl (Finset.ext fun _ ↦ by simp [kiteCellBot, kiteCellTop])
/-- A `(1, 0)`-cross-chain supported on the triangles composing a top kite `l` to `v₂`. -/
@[expose] def kiteChainTop {X : CrossBicomplex V₁ V₂} {v₂ : V₂} {l : List V₁}
    (hl : IsTopKite X v₂ l) (R : Type*) [Ring R] (γ : Fin (l.length - 1) → R) :
    CrossChain X R 1 0 := ∑ r : Fin (l.length - 1), γ r • Finsupp.single (kiteCellTop hl r) 1
/-- Definitional equation for `kiteChainTop`. -/
theorem kiteChainTop_def {X : CrossBicomplex V₁ V₂} {v₂ : V₂} {l : List V₁}
    (hl : IsTopKite X v₂ l) (R : Type*) [Ring R] (γ : Fin (l.length - 1) → R) :
    kiteChainTop hl R γ = ∑ r : Fin (l.length - 1), γ r • Finsupp.single (kiteCellTop hl r) 1 := rfl
/-- A `(0, 1)`-cross-chain supported on the triangles composing a bottom kite `l` to `v₁`. -/
@[expose] def kiteChainBot {X : CrossBicomplex V₁ V₂} {v₁ : V₁} {l : List V₂}
    (hl : IsBotKite X v₁ l) (R : Type*) [Ring R] (γ : Fin (l.length - 1) → R) :
    CrossChain X R 0 1 := ∑ r : Fin (l.length - 1), γ r • Finsupp.single (kiteCellBot hl r) 1
/-- Layer swap sends `kiteChainBot hl R γ` to `kiteChainTop hl R γ`. -/
@[simp] theorem swapChainEquiv_kiteChainBot {X : CrossBicomplex V₁ V₂} {v₁ : V₁} {l : List V₂}
    (hl : IsBotKite X v₁ l) (R : Type*) [Ring R] (γ : Fin (l.length - 1) → R) :
    swapChainEquiv X R 0 1 (kiteChainBot hl R γ) = kiteChainTop hl R γ := by
  simp only [kiteChainBot, kiteChainTop, map_sum, map_smul, swapChainEquiv_single]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 2

/-- A top cone with base `(u, w)` in `V₁` and vertex `v₂ ∈ V₂`. -/
@[expose] def IsTopCone (X : CrossBicomplex V₁ V₂) (u w : V₁) (v₂ : V₂) : Prop :=
  ({u}, {v₂}) ∈ X ∧ ({w}, {v₂}) ∈ X ∧
    ¬ ∃ l : List V₁, IsTopKite X v₂ l ∧ l.head? = some u ∧ l.getLast? = some w
/-- Definitional characterization of `IsTopCone`. -/
theorem isTopCone_def (X : CrossBicomplex V₁ V₂) (u w : V₁) (v₂ : V₂) :
    IsTopCone X u w v₂ ↔ ({u}, {v₂}) ∈ X ∧ ({w}, {v₂}) ∈ X ∧
      ¬ ∃ l : List V₁, IsTopKite X v₂ l ∧ l.head? = some u ∧ l.getLast? = some w := Iff.rfl
/-- A bottom cone with base `(u, w)` in `V₂` and vertex `v₁ ∈ V₁`. -/
@[expose] def IsBotCone (X : CrossBicomplex V₁ V₂) (u w : V₂) (v₁ : V₁) : Prop :=
  IsTopCone X.swap u w v₁
/-- Definitional characterization of `IsBotCone`. -/
theorem isBotCone_def (X : CrossBicomplex V₁ V₂) (u w : V₂) (v₁ : V₁) :
    IsBotCone X u w v₁ ↔ IsTopCone X.swap u w v₁ := Iff.rfl
/-- Explicit characterization of `IsBotCone`. -/
@[simp, grind =] theorem isBotCone_iff {X : CrossBicomplex V₁ V₂} {u w : V₂} {v₁ : V₁} :
    IsBotCone X u w v₁ ↔ ({v₁}, {u}) ∈ X ∧ ({v₁}, {w}) ∈ X ∧
      ¬ ∃ l : List V₂, IsBotKite X v₁ l ∧ l.head? = some u ∧ l.getLast? = some w := Iff.rfl
/-- The two base vertices of a top cone are distinct. -/
theorem IsTopCone.ne {X : CrossBicomplex V₁ V₂} {u w : V₁} {v₂ : V₂}
    (h : IsTopCone X u w v₂) : u ≠ w := by
  rintro rfl; refine h.2.2 ⟨[u], ?_, rfl, rfl⟩
  classical
  rw [isTopKite_iff]
  exact ⟨by simp, fun v hv ↦ (List.mem_singleton.mp hv) ▸ h.1, fun i hi ↦ by simp at hi⟩
/-- The two base vertices of a bottom cone are distinct. -/
theorem IsBotCone.ne {X : CrossBicomplex V₁ V₂} {u w : V₂} {v₁ : V₁}
    (h : IsBotCone X u w v₁) : u ≠ w := IsTopCone.ne h
/-- Swapping the base vertices of a top cone gives a top cone. -/
theorem IsTopCone.symm {X : CrossBicomplex V₁ V₂} {u w : V₁} {v₂ : V₂}
    (h : IsTopCone X u w v₂) : IsTopCone X w u v₂ :=
  ⟨h.2.1, h.1, fun ⟨l, hl, hh, hg⟩ ↦
    h.2.2 ⟨l.reverse, hl.reverse, by simpa using hg, by simpa using hh⟩⟩
/-- Swapping the base vertices of a bottom cone gives a bottom cone. -/
theorem IsBotCone.symm {X : CrossBicomplex V₁ V₂} {u w : V₂} {v₁ : V₁}
    (h : IsBotCone X u w v₁) : IsBotCone X w u v₁ := IsTopCone.symm h
/-- A top cone `(u, w, v₂)` cannot span a `(1, 0)`-cross-triangle `{u, w; v₂}`. -/
theorem IsTopCone.not_mem_top_triangle [DecidableEq V₁] {X : CrossBicomplex V₁ V₂}
    {u w : V₁} {v₂ : V₂} (h : IsTopCone X u w v₂) : ({u, w}, {v₂}) ∉ X := by
  intro hmem
  refine h.2.2 ⟨[u, w], isTopKite_iff.mpr ⟨by simp, fun v hv ↦ ?_, fun i hi ↦ ?_⟩, rfl, rfl⟩
  · rcases List.mem_cons.mp hv with rfl | hv; · exact h.1
    · rw [List.mem_singleton.mp hv]; exact h.2.1
  · have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact ⟨h.ne, hmem⟩
/-- A bottom cone `(u, w, v₁)` cannot span a `(0, 1)`-cross-triangle `{v₁; u, w}`. -/
theorem IsBotCone.not_mem_bot_triangle [DecidableEq V₂] {X : CrossBicomplex V₁ V₂}
    {u w : V₂} {v₁ : V₁} (h : IsBotCone X u w v₁) : ({v₁}, {u, w}) ∉ X :=
  IsTopCone.not_mem_top_triangle h
/-- A closed top cone: a top cone whose base vertices are connected in `X.topGraph`. -/
@[expose] def IsClosedTopCone (X : CrossBicomplex V₁ V₂) (u w : V₁) (v₂ : V₂) : Prop :=
  IsTopCone X u w v₂ ∧ X.topGraph.Reachable u w
/-- An open top cone: a top cone whose base vertices lie in different components of `X.topGraph`. -/
@[expose] def IsOpenTopCone (X : CrossBicomplex V₁ V₂) (u w : V₁) (v₂ : V₂) : Prop :=
  IsTopCone X u w v₂ ∧ ¬ X.topGraph.Reachable u w
/-- Every top cone is either closed or open. -/
theorem isClosedTopCone_or_isOpenTopCone {X : CrossBicomplex V₁ V₂} {u w : V₁} {v₂ : V₂}
    (h : IsTopCone X u w v₂) : IsClosedTopCone X u w v₂ ∨ IsOpenTopCone X u w v₂ :=
  (em (X.topGraph.Reachable u w)).imp (fun hr ↦ ⟨h, hr⟩) (fun hr ↦ ⟨h, hr⟩)

private theorem walk_to_list {ι : Type*} {G : SimpleGraph ι} {x y : ι} (p : G.Walk x y) :
    ∃ l : List ι, l.head? = some x ∧ l.getLast? = some y ∧
      ∀ i (hi : i + 1 < l.length), G.Adj l[i] l[i + 1] := by
  induction p with
  | @nil u => exact ⟨[u], rfl, rfl, fun i hi ↦ by simp at hi⟩
  | @cons x z y hadj q' ih =>
    obtain ⟨l, hh, hg, had⟩ := ih; refine ⟨x :: l, rfl, ?_, fun i hi ↦ ?_⟩
    · cases l with | nil => simp at hh | cons a t => simp [hg]
    · cases i with
      | zero => cases l with | nil => simp at hh | cons a t =>
          simp only [List.head?_cons, Option.some.injEq] at hh; simpa [hh] using hadj
      | succ j => exact had j (by simp only [List.length_cons] at hi; omega)

private theorem list_to_reachable {ι : Type*} {G : SimpleGraph ι} :
    ∀ (l : List ι) (x y : ι), l.head? = some x → l.getLast? = some y →
      (∀ i (hi : i + 1 < l.length), G.Adj l[i] l[i + 1]) → G.Reachable x y
  | [], _, _, hh, _, _ => by simp at hh
  | [a], x, y, hh, hg, _ => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hg
    rw [← hh, ← hg]
  | a :: b :: t, x, y, hh, hg, had => by
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    exact (had 0 (by simp)).reachable.trans (list_to_reachable (b :: t) b y rfl
      (by simpa using hg) fun i hi ↦ had (i + 1) (by simp only [List.length_cons] at hi ⊢; omega))

/-- A top cone is closed iff `u` and `w` are joined by a walk in `X.topGraph` not all of whose
edges form cross-triangles with `v₂`. -/
theorem isClosedTopCone_iff_exists_walk [DecidableEq V₁] {X : CrossBicomplex V₁ V₂}
    {u w : V₁} {v₂ : V₂} :
    IsClosedTopCone X u w v₂ ↔
      IsTopCone X u w v₂ ∧
        ∃ l : List V₁, l.head? = some u ∧ l.getLast? = some w ∧
          (∀ i (hi : i + 1 < l.length), X.topGraph.Adj l[i] l[i + 1]) ∧
          ∃ i, ∃ (hi : i + 1 < l.length), ({l[i], l[i + 1]}, {v₂}) ∉ X := by
  constructor
  · rintro ⟨hc, ⟨p⟩⟩; obtain ⟨l, hh, hg, had⟩ := walk_to_list p; refine ⟨hc, l, hh, hg, had, ?_⟩
    by_contra hno; push Not at hno
    have hlne : l ≠ [] := fun h ↦ by simp [h] at hh
    have hlen : 2 ≤ l.length := by
      cases l with | nil => contradiction | cons a t => cases t with
        | nil => simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hg
                 exact absurd (hh.symm.trans hg) hc.ne
        | cons b t' => simp
    have hmem : ∀ v ∈ l, ({v}, {v₂}) ∈ X := fun v hv ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      by_cases hj1 : j + 1 < l.length
      · exact X.subset_mem (hno j hj1) (Finset.singleton_subset_iff.mpr (by simp))
          (Finset.Subset.refl _) (Or.inl (Finset.singleton_nonempty _))
      · have hjmem := hno (j - 1) (by omega)
        have heq : l[j - 1 + 1] = l[j] := by congr 1; omega
        rw [heq] at hjmem
        exact X.subset_mem hjmem (Finset.singleton_subset_iff.mpr (by simp))
          (Finset.Subset.refl _) (Or.inl (Finset.singleton_nonempty _))
    exact hc.2.2 ⟨l, isTopKite_iff.mpr ⟨hlne, hmem, fun i hi ↦ ⟨(had i hi).ne, hno i hi⟩⟩, hh, hg⟩
  · rintro ⟨hc, l, hh, hg, had, -⟩; exact ⟨hc, list_to_reachable l u w hh hg had⟩

/-- A closed bottom cone. -/
@[expose] def IsClosedBotCone (X : CrossBicomplex V₁ V₂) (u w : V₂) (v₁ : V₁) : Prop :=
  IsBotCone X u w v₁ ∧ X.botGraph.Reachable u w
/-- An open bottom cone. -/
@[expose] def IsOpenBotCone (X : CrossBicomplex V₁ V₂) (u w : V₂) (v₁ : V₁) : Prop :=
  IsBotCone X u w v₁ ∧ ¬ X.botGraph.Reachable u w
/-- A bottom cone is closed iff `u` and `w` are joined by a walk in `X.botGraph` not all of
whose edges form cross-triangles with `v₁`. -/
theorem isClosedBotCone_iff_exists_walk [DecidableEq V₂] {X : CrossBicomplex V₁ V₂}
    {u w : V₂} {v₁ : V₁} :
    IsClosedBotCone X u w v₁ ↔
      IsBotCone X u w v₁ ∧
        ∃ l : List V₂, l.head? = some u ∧ l.getLast? = some w ∧
          (∀ i (hi : i + 1 < l.length), X.botGraph.Adj l[i] l[i + 1]) ∧
          ∃ i, ∃ (hi : i + 1 < l.length), ({v₁}, {l[i], l[i + 1]}) ∉ X :=
  isClosedTopCone_iff_exists_walk

/-- Two top neighbors `u, w ∈ X.topNeighborSet v₂` are endpoints of a top kite to `v₂` iff they
are reachable in `(X.topFiberComplex v₂).oneSkeleton`. -/
theorem exists_isTopKite_iff_reachable {X : CrossBicomplex V₁ V₂} {u w : V₁} {v₂ : V₂}
    (hu : ({u}, {v₂}) ∈ X) (hw : ({w}, {v₂}) ∈ X) :
    (∃ l : List V₁, IsTopKite X v₂ l ∧ l.head? = some u ∧ l.getLast? = some w) ↔
      (X.topFiberComplex v₂).oneSkeleton.Reachable
        ⟨u, X.mem_topNeighborSet_iff.mpr hu⟩ ⟨w, X.mem_topNeighborSet_iff.mpr hw⟩ := by
  classical
  have hadj_iff : ∀ (x y : X.topNeighborSet v₂),
      (X.topFiberComplex v₂).oneSkeleton.Adj x y ↔ x.1 ≠ y.1 ∧ ({x.1, y.1}, {v₂}) ∈ X := by
    intro x y
    rw [AbstractSimplicialComplex.oneSkeleton_adj, CrossBicomplex.mem_topFiberComplex_iff]
    exact ⟨fun ⟨hne, _, hm⟩ ↦ ⟨fun h ↦ hne (Subtype.ext h), by simpa [Finset.map_insert] using hm⟩,
      fun ⟨hne, hm⟩ ↦ ⟨fun h ↦ hne (congrArg Subtype.val h), Finset.insert_nonempty _ _,
        by simpa [Finset.map_insert] using hm⟩⟩
  constructor
  · rintro ⟨l, hl, hh, hg⟩
    have hind : ∀ (l : List V₁) (x : V₁) (hx : ({x}, {v₂}) ∈ X),
        IsTopKite X v₂ l → l.head? = some x → l.getLast? = some w →
        (X.topFiberComplex v₂).oneSkeleton.Reachable
          ⟨x, X.mem_topNeighborSet_iff.mpr hx⟩ ⟨w, X.mem_topNeighborSet_iff.mpr hw⟩ := by
      intro l; induction l with
      | nil => intro _ _ _ hh; simp at hh
      | cons a t ih =>
        intro x hx hl hh hg; simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        cases t with
        | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hg; subst hg; rfl
        | cons b t' =>
          have hb : ({b}, {v₂}) ∈ X := (isTopKite_iff.mp hl).2.1 b (by simp)
          have hadj := (hadj_iff ⟨a, X.mem_topNeighborSet_iff.mpr hx⟩
            ⟨b, X.mem_topNeighborSet_iff.mpr hb⟩).mpr ((isTopKite_iff.mp hl).2.2 0 (by simp))
          exact hadj.reachable.trans (ih b hb (hl.drop (r := 1) (by simp)) rfl (by simpa using hg))
    exact hind l u hu hl hh hg
  · rintro ⟨p⟩
    have hind : ∀ {x y : X.topNeighborSet v₂} (q : (X.topFiberComplex v₂).oneSkeleton.Walk x y),
        ∃ l : List V₁, IsTopKite X v₂ l ∧ l.head? = some x.1 ∧ l.getLast? = some y.1 := by
      intro x y q; induction q with
      | @nil u => exact ⟨[u.1], isTopKite_iff.mpr ⟨by simp, fun v hv ↦
          (List.mem_singleton.mp hv) ▸ u.2, fun i hi ↦ by simp at hi⟩, rfl, rfl⟩
      | @cons x z y hadj q' ih =>
        obtain ⟨l, hl, hh, hg⟩ := ih; obtain ⟨hne, hmem⟩ := (hadj_iff x z).mp hadj
        rw [isTopKite_iff] at hl
        refine ⟨x.1 :: l, isTopKite_iff.mpr ⟨by simp, fun v hv ↦ ?_, fun i hi ↦ ?_⟩, rfl, ?_⟩
        · rcases List.mem_cons.mp hv with rfl | hvl <;> [exact x.2; exact hl.2.1 v hvl]
        · cases i with
          | zero => cases l with | nil => simp at hh | cons a t =>
              simp only [List.head?_cons, Option.some.injEq] at hh; simpa [hh] using ⟨hne, hmem⟩
          | succ j => exact hl.2.2 j (by simp only [List.length_cons] at hi; omega)
        · cases l with | nil => simp at hh | cons a t => simpa using hg
    exact hind p

/-- `(u, w, v₂)` is a top cone iff `u` and `w` lie in different components of `topFiberComplex`. -/
theorem isTopCone_iff_not_reachable {X : CrossBicomplex V₁ V₂} {u w : V₁} {v₂ : V₂}
    (hu : ({u}, {v₂}) ∈ X) (hw : ({w}, {v₂}) ∈ X) :
    IsTopCone X u w v₂ ↔ ¬ (X.topFiberComplex v₂).oneSkeleton.Reachable
      ⟨u, X.mem_topNeighborSet_iff.mpr hu⟩ ⟨w, X.mem_topNeighborSet_iff.mpr hw⟩ := by
  rw [isTopCone_def, ← exists_isTopKite_iff_reachable hu hw]; simp [hu, hw]
/-- Two bottom neighbors `u, w ∈ X.botNeighborSet v₁` are endpoints of a bottom kite to `v₁` iff
they are reachable in `(X.botFiberComplex v₁).oneSkeleton`. -/
theorem exists_isBotKite_iff_reachable {X : CrossBicomplex V₁ V₂} {u w : V₂} {v₁ : V₁}
    (hu : ({v₁}, {u}) ∈ X) (hw : ({v₁}, {w}) ∈ X) :
    (∃ l : List V₂, IsBotKite X v₁ l ∧ l.head? = some u ∧ l.getLast? = some w) ↔
      (X.botFiberComplex v₁).oneSkeleton.Reachable
        ⟨u, X.mem_botNeighborSet_iff.mpr hu⟩ ⟨w, X.mem_botNeighborSet_iff.mpr hw⟩ :=
  exists_isTopKite_iff_reachable (X := X.swap) hu hw
/-- `(u, w, v₁)` is a bottom cone iff `u` and `w` lie in different components of
`botFiberComplex`. -/
theorem isBotCone_iff_not_reachable {X : CrossBicomplex V₁ V₂} {u w : V₂} {v₁ : V₁}
    (hu : ({v₁}, {u}) ∈ X) (hw : ({v₁}, {w}) ∈ X) :
    IsBotCone X u w v₁ ↔ ¬ (X.botFiberComplex v₁).oneSkeleton.Reachable
      ⟨u, X.mem_botNeighborSet_iff.mpr hu⟩ ⟨w, X.mem_botNeighborSet_iff.mpr hw⟩ :=
  isTopCone_iff_not_reachable (X := X.swap) hu hw
end KitesAndCones

/-! ### 2. Cone cycles, cone basis theorem, and fiber-component `(0, 0)`-Betti formulas -/

section TheoremAOne
variable {V₁ V₂ : Type*}

/-- `(0, 0)`-cross-chain `[w; v₂] - [u; v₂]` associated to two cross-edges `u ~ v₂`, `w ~ v₂`. -/
@[expose] def topConeCycle (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R] {u w : V₁} {v₂ : V₂}
    (hu : ({u}, {v₂}) ∈ X) (hw : ({w}, {v₂}) ∈ X) : CrossChain X R 0 0 :=
  Finsupp.single ((X.cellZeroZeroEquiv).symm ⟨(w, v₂), hw⟩) 1 -
    Finsupp.single ((X.cellZeroZeroEquiv).symm ⟨(u, v₂), hu⟩) 1
/-- Definitional equation for `topConeCycle`. -/
theorem topConeCycle_def (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R] {u w : V₁} {v₂ : V₂}
    (hu : ({u}, {v₂}) ∈ X) (hw : ({w}, {v₂}) ∈ X) : topConeCycle X R hu hw =
      Finsupp.single ((X.cellZeroZeroEquiv).symm ⟨(w, v₂), hw⟩) 1 -
        Finsupp.single ((X.cellZeroZeroEquiv).symm ⟨(u, v₂), hu⟩) 1 := rfl
/-- Every `topConeCycle` is a top `(0, 0)`-cross-cycle. -/
theorem topConeCycle_mem_ker [LinearOrder V₁] (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    {u w : V₁} {v₂ : V₂} (hu : ({u}, {v₂}) ∈ X) (hw : ({w}, {v₂}) ∈ X) :
    topConeCycle X R hu hw ∈ LinearMap.ker (topBoundary X R 0 0) := by
  rw [LinearMap.mem_ker, topConeCycle_def, map_sub,
    topBoundary_zero_zero_single X R _ (X.cellZeroZeroEquiv_symm_apply ⟨(w, v₂), hw⟩),
    topBoundary_zero_zero_single X R _ (X.cellZeroZeroEquiv_symm_apply ⟨(u, v₂), hu⟩), sub_self]
/-- `(0, 0)`-cross-chain `[v₁; w] - [v₁; u]` associated to two cross-edges `v₁ ~ u`, `v₁ ~ w`. -/
@[expose] def botConeCycle (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R] {u w : V₂} {v₁ : V₁}
    (hu : ({v₁}, {u}) ∈ X) (hw : ({v₁}, {w}) ∈ X) : CrossChain X R 0 0 :=
  Finsupp.single ((X.cellZeroZeroEquiv).symm ⟨(v₁, w), hw⟩) 1 -
    Finsupp.single ((X.cellZeroZeroEquiv).symm ⟨(v₁, u), hu⟩) 1
/-- Definitional equation for `botConeCycle`. -/
theorem botConeCycle_def (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R] {u w : V₂} {v₁ : V₁}
    (hu : ({v₁}, {u}) ∈ X) (hw : ({v₁}, {w}) ∈ X) : botConeCycle X R hu hw =
      Finsupp.single ((X.cellZeroZeroEquiv).symm ⟨(v₁, w), hw⟩) 1 -
        Finsupp.single ((X.cellZeroZeroEquiv).symm ⟨(v₁, u), hu⟩) 1 := rfl
/-- Layer swap sends `botConeCycle` to `topConeCycle` on `X.swap`. -/
@[simp] theorem swapChainEquiv_botConeCycle (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    {u w : V₂} {v₁ : V₁} (hu : ({v₁}, {u}) ∈ X) (hw : ({v₁}, {w}) ∈ X) :
    swapChainEquiv X R 0 0 (botConeCycle X R hu hw) =
      topConeCycle X.swap R (X.mem_swap_iff.mpr hu) (X.mem_swap_iff.mpr hw) := by
  simp only [botConeCycle_def, topConeCycle_def, map_sub, swapChainEquiv_single]; congr 2
/-- Every `botConeCycle` is a bottom `(0, 0)`-cross-cycle. -/
theorem botConeCycle_mem_ker [LinearOrder V₂] (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    {u w : V₂} {v₁ : V₁} (hu : ({v₁}, {u}) ∈ X) (hw : ({v₁}, {w}) ∈ X) :
    botConeCycle X R hu hw ∈ LinearMap.ker (botBoundary X R 0 0) := by
  rw [LinearMap.mem_ker]; apply (swapChainEquiv X R 0 ((0 : ℤ) - 1)).injective
  rw [swapChainEquiv_botBoundary, swapChainEquiv_botConeCycle, map_zero]
  exact LinearMap.mem_ker.mp
    (topConeCycle_mem_ker X.swap R (X.mem_swap_iff.mpr hu) (X.mem_swap_iff.mpr hw))

private theorem image_topVertex_two [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (a : X.Cell ((0 + 1 : ℕ) : ℤ) 0) :
    a.1.1 = {CrossBicomplex.Cell.topVertex a 0, CrossBicomplex.Cell.topVertex a 1} := by
  rw [← a.image_topVertex]; ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi.symm; exact Or.inr hi.symm],
    fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩

private theorem topEdgeCell_decomp [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (a : X.Cell (0 + 1 : ℤ) 0) :
    ∃ (u v : V₁) (v₂ : V₂), u < v ∧ ({u, v}, {v₂}) ∈ X ∧ a.1 = ({u, v}, {v₂}) := by
  let a' : X.Cell ((0 + 1 : ℕ) : ℤ) 0 := CrossBicomplex.Cell.cast rfl rfl a
  let u := CrossBicomplex.Cell.topVertex a' 0; let v := CrossBicomplex.Cell.topVertex a' 1
  have huv : u < v := CrossBicomplex.Cell.strictMono_topVertex a' (by decide : (0 : Fin 2) < 1)
  obtain ⟨v₂, hv₂⟩ := Finset.card_eq_one.mp (by have := a'.card_snd; omega : a'.1.2.card = 1)
  have ha1 : a'.1.1 = {u, v} := image_topVertex_two X a'
  exact ⟨u, v, v₂, huv, by rw [← ha1, ← hv₂]; exact a'.2.1, Prod.ext ha1 hv₂⟩

private theorem castChain_castCell_single (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    {k₀ k₁ k₂ l₀ l₁ l₂ : ℤ} (hk1 : k₀ = k₁) (hl1 : l₀ = l₁) (hk2 : k₁ = k₂) (hl2 : l₁ = l₂)
    (a : X.Cell k₀ l₀) (b : X.Cell k₂ l₂) (hab : a.1 = b.1) :
    castChain X R hk2 hl2 (Finsupp.single (CrossBicomplex.Cell.cast hk1 hl1 a) (1 : R)) =
      Finsupp.single b (1 : R) := by
  subst hk1; subst hl1; subst hk2; subst hl2
  simpa using congrArg (fun c ↦ Finsupp.single c (1 : R)) (CrossBicomplex.Cell.ext hab)

private theorem topIncBoundary_zero_zero_single_lt [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] {u v : V₁} {v₂ : V₂} (huv : u < v) (hmem : ({u, v}, {v₂}) ∈ X) :
    let hu : ({u}, {v₂}) ∈ X := X.subset_mem hmem (Finset.singleton_subset_iff.mpr (by simp))
      (Finset.Subset.refl _) (Or.inl (Finset.singleton_nonempty u))
    let hv : ({v}, {v₂}) ∈ X := X.subset_mem hmem (Finset.singleton_subset_iff.mpr (by simp))
      (Finset.Subset.refl _) (Or.inl (Finset.singleton_nonempty v))
    let c : X.Cell (0 + 1 : ℤ) 0 :=
      ⟨({u, v}, {v₂}), hmem, by rw [Finset.card_pair huv.ne]; norm_num, by simp⟩
    topIncBoundary X R 0 0 (Finsupp.single c 1) = topConeCycle X R hu hv := by
  intro hu hv c
  let c' : X.Cell ((0 + 1 : ℕ) : ℤ) 0 := CrossBicomplex.Cell.cast rfl rfl c
  have hord : ⇑(CrossBicomplex.Cell.topVertex c') = ![u, v] := by
    symm; apply Finset.orderEmbOfFin_unique (by have := c'.card_fst; omega)
    · intro i; fin_cases i <;> simp [c', c]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hf0 : (CrossBicomplex.Cell.topFace c' 0).1 = ({v}, {v₂}) := by
    rw [CrossBicomplex.Cell.topFace_val, congrFun hord 0]; dsimp only [c', c]
    exact Prod.ext (Finset.erase_insert (by simp [huv.ne])) rfl
  have hf1 : (CrossBicomplex.Cell.topFace c' 1).1 = ({u}, {v₂}) := by
    rw [CrossBicomplex.Cell.topFace_val, congrFun hord 1]; dsimp only [c', c]
    have hset : ({u, v} : Finset V₁).erase v = {u} := by
      rw [Finset.pair_comm]; exact Finset.erase_insert (by simp [huv.ne'])
    exact Prod.ext hset rfl
  change (castChain X R (add_sub_cancel_right 0 1) rfl)
    (topBoundary X R (0 + 1 : ℤ) 0 (Finsupp.single c 1)) = _
  rw [topBoundary_single, one_smul]
  change (castChain X R (add_sub_cancel_right 0 1) rfl) (topBoundaryCell X R c') = _
  rw [topBoundaryCell_succ X R c', Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul,
    Fin.val_one, pow_one, neg_smul, one_smul, map_add, map_neg, topConeCycle_def]
  conv_rhs => rw [sub_eq_add_neg]
  congr 1
  · exact castChain_castCell_single X R _ _ _ _ _ _ hf0
  · congr 1; exact castChain_castCell_single X R _ _ _ _ _ _ hf1

private theorem topConeCycle_mem_range_of_walk [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] {v₂ : V₂} {x y : X.topNeighborSet v₂}
    (p : (X.topFiberComplex v₂).oneSkeleton.Walk x y) :
    topConeCycle X R (X.mem_topNeighborSet_iff.mp x.2) (X.mem_topNeighborSet_iff.mp y.2) ∈
      LinearMap.range (topIncBoundary X R 0 0) := by
  induction p with
  | nil => simp [topConeCycle_def]
  | @cons x z y hadj q ih =>
    rw [AbstractSimplicialComplex.oneSkeleton_adj, CrossBicomplex.mem_topFiberComplex_iff] at hadj
    have hne : x.1 ≠ z.1 := fun h ↦ hadj.1 (Subtype.ext h)
    have hmem : ({x.1, z.1}, {v₂}) ∈ X := by simpa [Finset.map_insert] using hadj.2.2
    have hstep : topConeCycle X R (X.mem_topNeighborSet_iff.mp x.2)
        (X.mem_topNeighborSet_iff.mp z.2) ∈ LinearMap.range (topIncBoundary X R 0 0) := by
      rcases lt_trichotomy x.1 z.1 with hlt | heq | hgt
      · exact ⟨_, topIncBoundary_zero_zero_single_lt X R hlt hmem⟩
      · exact absurd heq hne
      · have hmem' : ({z.1, x.1}, {v₂}) ∈ X := by rwa [Finset.pair_comm]
        refine ⟨-Finsupp.single ⟨({z.1, x.1}, {v₂}), hmem',
          by rw [Finset.card_pair hgt.ne]; norm_num, by simp⟩ 1, ?_⟩
        rw [map_neg, topIncBoundary_zero_zero_single_lt X R hgt hmem', topConeCycle_def,
          topConeCycle_def, neg_sub]
    convert Submodule.add_mem _ ih hstep using 1; simp only [topConeCycle_def]; abel

private def topComp (X : CrossBicomplex V₁ V₂) (a : X.Cell 0 0) :
    Σ v₂ : V₂, (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent :=
  let p := X.cellZeroZeroEquiv a
  ⟨p.1.2, (X.topFiberComplex p.1.2).oneSkeleton.connectedComponentMk ⟨p.1.1, p.2⟩⟩
private theorem topComp_symm (X : CrossBicomplex V₁ V₂) {u : V₁} {v₂ : V₂}
    (hu : ({u}, {v₂}) ∈ X) :
    topComp X ((X.cellZeroZeroEquiv).symm ⟨(u, v₂), hu⟩) =
      ⟨v₂, (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk
        ⟨u, X.mem_topNeighborSet_iff.mpr hu⟩⟩ :=
  have h : ∀ p q : {p : V₁ × V₂ // ({p.1}, {p.2}) ∈ X}, p = q →
      (⟨p.1.2, (X.topFiberComplex p.1.2).oneSkeleton.connectedComponentMk
        ⟨p.1.1, X.mem_topNeighborSet_iff.mpr p.2⟩⟩ :
        Σ v, (X.topFiberComplex v).oneSkeleton.ConnectedComponent) =
      ⟨q.1.2, (X.topFiberComplex q.1.2).oneSkeleton.connectedComponentMk
        ⟨q.1.1, X.mem_topNeighborSet_iff.mpr q.2⟩⟩ := by rintro p _ rfl; rfl
  h _ _ ((X.cellZeroZeroEquiv).apply_symm_apply _)
private def topComponentMap (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R] :
    CrossChain X R 0 0 →ₗ[R]
      ((Σ v₂ : V₂, (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent) →₀ R) :=
  Finsupp.linearCombination R fun a ↦ Finsupp.single (topComp X a) (1 : R)
private theorem topComponentMap_topConeCycle (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    {u w : V₁} {v₂ : V₂} (hu : ({u}, {v₂}) ∈ X) (hw : ({w}, {v₂}) ∈ X) :
    topComponentMap X R (topConeCycle X R hu hw) =
      Finsupp.single ⟨v₂, (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk
        ⟨w, X.mem_topNeighborSet_iff.mpr hw⟩⟩ (1 : R) -
      Finsupp.single ⟨v₂, (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk
        ⟨u, X.mem_topNeighborSet_iff.mpr hu⟩⟩ (1 : R) := by
  rw [topConeCycle_def, map_sub]
  simp only [topComponentMap, Finsupp.linearCombination_single, one_smul, topComp_symm]

private theorem ker_topComponentMap [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] :
    LinearMap.ker (topComponentMap X R) = LinearMap.range (topIncBoundary X R 0 0) := by
  refine ker_linearCombination_single_eq_of_sub_mem R (topComp X) _ ?_ ?_
  · rw [LinearMap.range_le_ker_iff]; refine Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
    obtain ⟨u, v, v₂, huv, hmem, ha_eq⟩ := topEdgeCell_decomp X a
    have hu : ({u}, {v₂}) ∈ X := X.subset_mem hmem (Finset.singleton_subset_iff.mpr (by simp))
      (Finset.Subset.refl _) (Or.inl (Finset.singleton_nonempty u))
    have hv : ({v}, {v₂}) ∈ X := X.subset_mem hmem (Finset.singleton_subset_iff.mpr (by simp))
      (Finset.Subset.refl _) (Or.inl (Finset.singleton_nonempty v))
    have ha' : a = ⟨({u, v}, {v₂}), hmem, by rw [Finset.card_pair huv.ne]; norm_num, by simp⟩ :=
      CrossBicomplex.Cell.ext ha_eq
    rw [ha', topIncBoundary_zero_zero_single_lt X R huv hmem]
    change topComponentMap X R (topConeCycle X R hu hv) = 0; rw [topComponentMap_topConeCycle]
    have hadj : (X.topFiberComplex v₂).oneSkeleton.Adj
        ⟨u, X.mem_topNeighborSet_iff.mpr hu⟩ ⟨v, X.mem_topNeighborSet_iff.mpr hv⟩ := by
      rw [AbstractSimplicialComplex.oneSkeleton_adj, CrossBicomplex.mem_topFiberComplex_iff]
      exact ⟨fun h ↦ huv.ne (Subtype.mk.inj h), Finset.insert_nonempty _ _,
        by simpa [Finset.map_insert, Finset.map_singleton] using hmem⟩
    rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj, sub_self]
  · intro a₁ a₂ heq
    obtain ⟨⟨⟨u₁, v₁⟩, h₁⟩, rfl⟩ := (X.cellZeroZeroEquiv).symm.surjective a₁
    obtain ⟨⟨⟨u₂, v₂⟩, h₂⟩, rfl⟩ := (X.cellZeroZeroEquiv).symm.surjective a₂
    rw [topComp_symm, topComp_symm] at heq
    obtain ⟨hv, hC⟩ := Sigma.ext_iff.mp heq; dsimp only at hv; subst hv
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (eq_of_heq hC).symm
    exact topConeCycle_mem_range_of_walk X R w

/-- `topConeCycle X R hu hw` is not a top boundary iff `(u, w, v₂)` is a top cone. -/
theorem topConeCycle_not_mem_range_iff_isTopCone [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] [Nontrivial R] {u w : V₁} {v₂ : V₂}
    (hu : ({u}, {v₂}) ∈ X) (hw : ({w}, {v₂}) ∈ X) :
    topConeCycle X R hu hw ∉ LinearMap.range (topIncBoundary X R 0 0) ↔ IsTopCone X u w v₂ := by
  classical
  rw [← ker_topComponentMap, LinearMap.mem_ker, isTopCone_iff_not_reachable hu hw,
    topComponentMap_topConeCycle, sub_eq_zero, not_iff_not]
  constructor
  · intro h
    have h1 := congrArg (fun f ↦ f ⟨v₂,
      (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk ⟨w, hw⟩⟩) h
    rw [Finsupp.single_eq_same, Finsupp.single_apply] at h1
    split_ifs at h1 with heq
    · rw [Sigma.ext_iff] at heq; dsimp only at heq
      exact SimpleGraph.ConnectedComponent.exact (eq_of_heq heq.2)
    · exact absurd h1 one_ne_zero
  · intro h; rw [SimpleGraph.ConnectedComponent.sound h]
/-- The homology class of `topConeCycle X R hu hw` is nonzero iff `(u, w, v₂)` is a top cone. -/
theorem topHomologyMk_topConeCycle_ne_zero_iff [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] [Nontrivial R] {u w : V₁} {v₂ : V₂}
    (hu : ({u}, {v₂}) ∈ X) (hw : ({w}, {v₂}) ∈ X) :
    topHomologyMk X R (topConeCycle X R hu hw) (topConeCycle_mem_ker X R hu hw) ≠ 0 ↔
      IsTopCone X u w v₂ := by
  rw [ne_eq, topHomologyMk_eq_zero_iff]; exact topConeCycle_not_mem_range_iff_isTopCone X R hu hw
/-- `botConeCycle X R hu hw` is not a bottom boundary iff `(u, w, v₁)` is a bottom cone. -/
theorem botConeCycle_not_mem_range_iff_isBotCone [LinearOrder V₂] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] [Nontrivial R] {u w : V₂} {v₁ : V₁}
    (hu : ({v₁}, {u}) ∈ X) (hw : ({v₁}, {w}) ∈ X) :
    botConeCycle X R hu hw ∉ LinearMap.range (botIncBoundary X R 0 0) ↔ IsBotCone X u w v₁ := by
  rw [isBotCone_def, ← topConeCycle_not_mem_range_iff_isTopCone X.swap R
    (X.mem_swap_iff.mpr hu) (X.mem_swap_iff.mpr hw), not_iff_not]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨swapChainEquiv X R 0 (0 + 1) x,
      by rw [← swapChainEquiv_botIncBoundary, hx, swapChainEquiv_botConeCycle]⟩
  · rintro ⟨y, hy⟩
    refine ⟨(swapChainEquiv X R 0 (0 + 1)).symm y, (swapChainEquiv X R 0 0).injective ?_⟩
    rw [swapChainEquiv_botIncBoundary, LinearEquiv.apply_symm_apply, hy,
      swapChainEquiv_botConeCycle]
/-- The homology class of `botConeCycle X R hu hw` is nonzero iff `(u, w, v₁)` is a bottom cone. -/
theorem botHomologyMk_botConeCycle_ne_zero_iff [LinearOrder V₂] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] [Nontrivial R] {u w : V₂} {v₁ : V₁}
    (hu : ({v₁}, {u}) ∈ X) (hw : ({v₁}, {w}) ∈ X) :
    botHomologyMk X R (botConeCycle X R hu hw) (botConeCycle_mem_ker X R hu hw) ≠ 0 ↔
      IsBotCone X u w v₁ := by
  rw [ne_eq, botHomologyMk_eq_zero_iff]; exact botConeCycle_not_mem_range_iff_isBotCone X R hu hw

private def topConeIndex (X : CrossBicomplex V₁ V₂) : Type _ :=
  Σ v₂ : V₂, {C : (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent //
    ∃ h : (X.topNeighborSet v₂).Nonempty,
      C ≠ (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk ⟨h.choose, h.choose_spec⟩}
private def topConeIncl (X : CrossBicomplex V₁ V₂) (i : topConeIndex X) :
    Σ v₂ : V₂, (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent := ⟨i.1, i.2.1⟩
private theorem topConeIncl_injective (X : CrossBicomplex V₁ V₂) :
    Function.Injective (topConeIncl X) := by
  rintro ⟨v₁, C₁, h₁⟩ ⟨v₂, C₂, h₂⟩ heq
  obtain ⟨rfl, hC⟩ := Sigma.ext_iff.mp heq; cases eq_of_heq hC; rfl
private def topConeBase (X : CrossBicomplex V₁ V₂) (i : topConeIndex X) : V₁ :=
  i.2.2.choose.choose
private theorem topConeBase_mem (X : CrossBicomplex V₁ V₂) (i : topConeIndex X) :
    ({topConeBase X i}, {i.1}) ∈ X := X.mem_topNeighborSet_iff.mp i.2.2.choose.choose_spec
private def topConeRep (X : CrossBicomplex V₁ V₂) (i : topConeIndex X) : V₁ :=
  (i.2.1.exists_rep.choose).1
private theorem topConeRep_mem (X : CrossBicomplex V₁ V₂) (i : topConeIndex X) :
    ({topConeRep X i}, {i.1}) ∈ X := X.mem_topNeighborSet_iff.mp (i.2.1.exists_rep.choose).2
private def topConeCycleOfIdx (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    (i : topConeIndex X) : CrossChain X R 0 0 :=
  topConeCycle X R (topConeBase_mem X i) (topConeRep_mem X i)
private theorem topConeIndex_isCone (X : CrossBicomplex V₁ V₂) (i : topConeIndex X) :
    IsTopCone X (topConeBase X i) (topConeRep X i) i.1 := by
  rw [isTopCone_iff_not_reachable (topConeBase_mem X i) (topConeRep_mem X i)]
  intro hr; apply i.2.2.choose_spec
  exact (i.2.1.exists_rep.choose_spec).symm.trans (SimpleGraph.ConnectedComponent.sound hr).symm

private def fiberAug (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R] :
    ((Σ v₂ : V₂, (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent) →₀ R) →ₗ[R] (V₂ →₀ R) :=
  Finsupp.linearCombination R fun q ↦ Finsupp.single q.1 (1 : R)

private theorem eq_zero_of_fiberAug_eq_zero (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R]
    (φ : (Σ v₂ : V₂, (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent) →₀ R)
    (haug : fiberAug X R φ = 0) (hdrop : ∀ i : topConeIndex X, φ (topConeIncl X i) = 0) :
    φ = 0 := by
  classical
  ext ⟨v₂, C⟩; simp only [Finsupp.coe_zero, Pi.zero_apply]
  obtain ⟨x⟩ := C.exists_rep; have h : (X.topNeighborSet v₂).Nonempty := ⟨x.1, x.2⟩
  let C₀ := (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk ⟨h.choose, h.choose_spec⟩
  by_cases hne : C ≠ C₀
  · exact hdrop ⟨v₂, C, h, hne⟩
  · push Not at hne; subst hne
    have hsum : (fiberAug X R φ) v₂ = ∑ q ∈ φ.support, if q.1 = v₂ then φ q else 0 := by
      conv_lhs => rw [← φ.sum_single]
      simp only [Finsupp.sum, map_sum, fiberAug, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [show Finsupp.single q (φ q) = φ q • Finsupp.single q 1 by simp, map_smul,
        Finsupp.linearCombination_single, Finsupp.smul_apply, one_smul, Finsupp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, eq_comm]
    have h0 := congrArg (fun u ↦ u v₂) haug
    rw [hsum, Finsupp.coe_zero, Pi.zero_apply] at h0; rw [← h0, Finset.sum_eq_single ⟨v₂, C₀⟩]
    · simp
    · intro q _ hqne; split_ifs with hqv
      · obtain ⟨qv₂, qC⟩ := q; dsimp only at hqv; cases hqv
        exact hdrop ⟨v₂, qC, h, fun heq ↦ hqne (by subst heq; rfl)⟩
      · rfl
    · intro hnot; simp [Finsupp.notMem_support_iff.mp hnot]

private theorem topHomologyMk_sum_smul [LinearOrder V₁] (X : CrossBicomplex V₁ V₂) (R : Type*)
    [Ring R] {k l : ℤ} {ι : Type*} (s : Finset ι) (c : ι → R) (f : ι → CrossChain X R k l)
    (hf : ∀ i, f i ∈ LinearMap.ker (topBoundary X R k l)) :
    ∑ i ∈ s, c i • topHomologyMk X R (f i) (hf i) =
      topHomologyMk X R (∑ i ∈ s, c i • f i)
        (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hf i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, ← topHomologyMk_smul, ← topHomologyMk_add]
    congr 1; exact (Finset.sum_insert hi).symm

private def topCrossHomologyZeroZeroEquiv [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] : TopCrossHomology X R 0 0 ≃ₗ[R] (topConeIndex X →₀ R) := by
  classical
  have haug_top : ∀ z : CrossChain X R 0 0, topBoundary X R 0 0 z =
      (Finsupp.domLCongr (R := R) (M := R) X.cellNegOneZeroEquiv).symm
        (fiberAug X R (topComponentMap X R z)) := fun z ↦ by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single a r =>
      let p := X.cellZeroZeroEquiv a
      have ha : a.1 = ({p.1.1}, {p.1.2}) := (X.cellZeroZeroEquiv_apply_eq_iff (a := a)).mp rfl
      rw [show Finsupp.single a r = r • Finsupp.single a 1 by simp, map_smul, map_smul, map_smul,
        map_smul, topBoundary_zero_zero_single X R a ha]
      simp only [topComponentMap, topComp, fiberAug, one_smul, Finsupp.linearCombination_single,
        Finsupp.domLCongr_symm, Finsupp.domLCongr_single]; rfl
  let dropBase : ((Σ v₂ : V₂, (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent) →₀ R) →ₗ[R]
      (topConeIndex X →₀ R) := Finsupp.lcomapDomain (topConeIncl X) (topConeIncl_injective X)
  have hdrop_rep : ∀ (i : topConeIndex X),
      dropBase (topComponentMap X R (topConeCycleOfIdx X R i)) = Finsupp.single i 1 := fun i ↦ by
    ext j; dsimp only [topConeCycleOfIdx]
    rw [topComponentMap_topConeCycle, map_sub, Finsupp.sub_apply]
    simp only [dropBase, Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply,
      Finsupp.single_apply]
    have hrep : (X.topFiberComplex i.1).oneSkeleton.connectedComponentMk
        ⟨topConeRep X i, X.mem_topNeighborSet_iff.mpr (topConeRep_mem X i)⟩ = i.2.1 :=
      i.2.1.exists_rep.choose_spec
    have hne' : (⟨i.1, (X.topFiberComplex i.1).oneSkeleton.connectedComponentMk
        ⟨topConeBase X i, X.mem_topNeighborSet_iff.mpr (topConeBase_mem X i)⟩⟩ :
        Σ v, (X.topFiberComplex v).oneSkeleton.ConnectedComponent) ≠ topConeIncl X j := by
      intro heq; obtain ⟨hv, hC⟩ := Sigma.ext_iff.mp heq
      rcases i with ⟨v₁, C₁, h₁, hne₁⟩; rcases j with ⟨v₂, C₂, h₂, hne₂⟩
      dsimp only at hv; subst hv; exact hne₂ (eq_of_heq hC).symm
    rw [hrep]
    have hsub : (if (⟨i.1, (X.topFiberComplex i.1).oneSkeleton.connectedComponentMk
        ⟨topConeBase X i, X.mem_topNeighborSet_iff.mpr (topConeBase_mem X i)⟩⟩ :
        Σ v, (X.topFiberComplex v).oneSkeleton.ConnectedComponent) = topConeIncl X j
        then (1 : R) else 0) = 0 := by
      split_ifs with h
      · exact absurd h hne'
      · rfl
    change (if (⟨i.1, i.2.1⟩ : Σ v, (X.topFiberComplex v).oneSkeleton.ConnectedComponent) =
        topConeIncl X j then (1 : R) else 0) - _ = _
    rw [hsub, sub_zero]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (topConeIncl_injective X h1) h2
    · exact absurd (congrArg (topConeIncl X) h2) h1
    · rfl
  let fromIdx : (topConeIndex X →₀ R) →ₗ[R] TopCrossHomology X R 0 0 :=
    Finsupp.linearCombination R fun i ↦
      topHomologyMk X R (topConeCycleOfIdx X R i) (topConeCycle_mem_ker X R _ _)
  let toHomRaw : LinearMap.ker (topBoundary X R 0 0) →ₗ[R] (topConeIndex X →₀ R) :=
    dropBase.comp ((topComponentMap X R).comp (LinearMap.ker (topBoundary X R 0 0)).subtype)
  have hle_ker : (LinearMap.range (topIncBoundary X R 0 0)).comap
      (LinearMap.ker (topBoundary X R 0 0)).subtype ≤ LinearMap.ker toHomRaw := by
    rintro ⟨z, hz⟩ hmem
    rw [Submodule.mem_comap, Submodule.coe_subtype, ← ker_topComponentMap,
      LinearMap.mem_ker] at hmem
    rw [LinearMap.mem_ker]; simp [toHomRaw, hmem]
  let toHom : TopCrossHomology X R 0 0 →ₗ[R] (topConeIndex X →₀ R) :=
    Submodule.liftQ _ toHomRaw hle_ker
  exact
    { toFun := toHom, invFun := fromIdx, map_add' := toHom.map_add, map_smul' := toHom.map_smul
      left_inv := fun c ↦ by
        rcases topHomologyMk_surjective X R c with ⟨z, hz, rfl⟩
        let f0 := toHom (topHomologyMk X R z hz)
        let z₀ : CrossChain X R 0 0 := ∑ i ∈ f0.support, f0 i • topConeCycleOfIdx X R i
        have hz₀ : z₀ ∈ LinearMap.ker (topBoundary X R 0 0) :=
          Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (topConeCycle_mem_ker X R _ _)
        have hfrom : fromIdx f0 = topHomologyMk X R z₀ hz₀ := by
          dsimp only [fromIdx, z₀]; rw [Finsupp.linearCombination_apply, Finsupp.sum]
          exact topHomologyMk_sum_smul X R f0.support f0 _ _
        rw [hfrom, topHomologyMk_eq_iff, ← ker_topComponentMap, LinearMap.mem_ker, map_sub]
        refine eq_zero_of_fiberAug_eq_zero X R _ ?_ ?_
        · rw [map_sub, sub_eq_zero]
          have hz1 := LinearMap.mem_ker.mp hz; have hz2 := LinearMap.mem_ker.mp hz₀
          rw [haug_top z, ← map_zero (Finsupp.domLCongr (R := R) (M := R)
            X.cellNegOneZeroEquiv).symm] at hz1
          rw [haug_top z₀, ← map_zero (Finsupp.domLCongr (R := R) (M := R)
            X.cellNegOneZeroEquiv).symm] at hz2
          exact ((Finsupp.domLCongr (R := R) (M := R) X.cellNegOneZeroEquiv).symm.injective
            hz2).trans ((Finsupp.domLCongr (R := R) (M := R)
              X.cellNegOneZeroEquiv).symm.injective hz1).symm
        · intro i
          have hdrop_diff : dropBase (topComponentMap X R z₀) = f0 := by
            dsimp only [z₀]; rw [map_sum, map_sum]; conv_rhs => rw [← f0.sum_single]
            dsimp only [Finsupp.sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, map_smul, hdrop_rep j, Finsupp.smul_single, smul_eq_mul, mul_one]
          have h1 : (dropBase (topComponentMap X R z₀)) i =
              (dropBase (topComponentMap X R z)) i := congrArg (fun f ↦ f i) hdrop_diff
          simpa only [Finsupp.coe_sub, Pi.sub_apply, sub_eq_zero, dropBase,
            Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply] using h1
      right_inv := fun y ↦ by
        ext i; induction y using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => simp [map_add, ha, hb]
        | single j r =>
          rw [show Finsupp.single j r = r • Finsupp.single j 1 by simp, map_smul, map_smul,
            Finsupp.smul_apply, Finsupp.smul_apply]; congr 1
          have h1 : fromIdx (Finsupp.single j 1) =
              topHomologyMk X R (topConeCycleOfIdx X R j) (topConeCycle_mem_ker X R _ _) := by
            dsimp only [fromIdx]; rw [Finsupp.linearCombination_single, one_smul]
          have h2 : toHom (topHomologyMk X R (topConeCycleOfIdx X R j)
              (topConeCycle_mem_ker X R _ _)) =
              dropBase (topComponentMap X R (topConeCycleOfIdx X R j)) := rfl
          rw [h1, h2, hdrop_rep j] }

private theorem topCrossHomologyZeroZeroEquiv_symm_single [LinearOrder V₁]
    (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R] (i : topConeIndex X) :
    (topCrossHomologyZeroZeroEquiv X R).symm (Finsupp.single i 1) =
      topHomologyMk X R (topConeCycleOfIdx X R i) (topConeCycle_mem_ker X R _ _) := by
  simp [topCrossHomologyZeroZeroEquiv]

/-- Theorem A.1: `TopCrossHomology X R 0 0` is generated by the
homology classes of top cones. -/
theorem topCrossHomology_zero_zero_eq_span_cones [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] :
    Submodule.span R
        {c : TopCrossHomology X R 0 0 |
          ∃ (u w : V₁) (v₂ : V₂) (hu : ({u}, {v₂}) ∈ X) (hw : ({w}, {v₂}) ∈ X),
            IsTopCone X u w v₂ ∧
              c = topHomologyMk X R (topConeCycle X R hu hw) (topConeCycle_mem_ker X R hu hw)} =
      ⊤ := by
  classical
  rw [eq_top_iff]; intro c _; let e := topCrossHomologyZeroZeroEquiv X R
  rw [← e.symm_apply_apply c, ← (e c).sum_single, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [show Finsupp.single i ((e c) i) = (e c) i • Finsupp.single i 1 by simp, map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨topConeBase X i, topConeRep X i, i.1,
    topConeBase_mem X i, topConeRep_mem X i, topConeIndex_isCone X i,
    topCrossHomologyZeroZeroEquiv_symm_single X R i⟩)

/-- Theorem A.1: `BotCrossHomology X R 0 0` is generated by the
homology classes of bottom cones. -/
theorem botCrossHomology_zero_zero_eq_span_cones [LinearOrder V₂] (X : CrossBicomplex V₁ V₂)
    (R : Type*) [Ring R] :
    Submodule.span R
        {c : BotCrossHomology X R 0 0 |
          ∃ (u w : V₂) (v₁ : V₁) (hu : ({v₁}, {u}) ∈ X) (hw : ({v₁}, {w}) ∈ X),
            IsBotCone X u w v₁ ∧
              c = botHomologyMk X R (botConeCycle X R hu hw) (botConeCycle_mem_ker X R hu hw)} =
      ⊤ := by
  rw [eq_top_iff]; intro c _; let e := swapCrossHomologyEquiv X R 0 0
  have hemem :=
    (topCrossHomology_zero_zero_eq_span_cones X.swap R).ge (Submodule.mem_top (x := e c))
  refine ((Submodule.map_span_le e.symm.toLinearMap _ _).mpr ?_)
    ⟨e c, hemem, e.symm_apply_apply c⟩
  rintro d ⟨u, w, v₁, hu, hw, hcone, rfl⟩
  refine Submodule.subset_span ⟨u, w, v₁, X.mem_swap_iff.mp hu, X.mem_swap_iff.mp hw, hcone, ?_⟩
  apply e.injective
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    swapCrossHomologyEquiv_botHomologyMk]
  congr 1; exact (swapChainEquiv_botConeCycle X R _ _).symm

/-- `TopCrossHomology X 𝔽 0 0` admits a basis consisting exclusively of top cone classes. -/
theorem exists_topCone_basis [LinearOrder V₁] [Finite V₁] [Finite V₂]
    (X : CrossBicomplex V₁ V₂) (𝔽 : Type*) [DivisionRing 𝔽] :
    ∃ b : Module.Basis (Fin (bettiTop X 𝔽 0 0)) 𝔽 (TopCrossHomology X 𝔽 0 0),
      ∀ i : Fin (bettiTop X 𝔽 0 0),
        ∃ (u w : V₁) (v₂ : V₂) (hu : ({u}, {v₂}) ∈ X) (hw : ({w}, {v₂}) ∈ X),
          IsTopCone X u w v₂ ∧
            b i = topHomologyMk X 𝔽 (topConeCycle X 𝔽 hu hw) (topConeCycle_mem_ker X 𝔽 hu hw) := by
  classical
  have hfin : Finite (topConeIndex X) := inferInstanceAs (Finite (Σ v₂ : V₂,
    {C : (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent //
      ∃ h : (X.topNeighborSet v₂).Nonempty,
        C ≠ (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk ⟨h.choose, h.choose_spec⟩}))
  let _ := Fintype.ofFinite (topConeIndex X); let e := topCrossHomologyZeroZeroEquiv X 𝔽
  have hcard : Fintype.card (topConeIndex X) = bettiTop X 𝔽 0 0 := by
    rw [bettiTop_def, e.finrank_eq, Module.finrank_finsupp_self]
  let eqv := (Fintype.equivFin (topConeIndex X)).trans (finCongr hcard)
  let b := (Finsupp.basisSingleOne.map e.symm).reindex eqv
  refine ⟨b, fun i ↦ ?_⟩; let idx := eqv.symm i
  refine ⟨topConeBase X idx, topConeRep X idx, idx.1, topConeBase_mem X idx,
    topConeRep_mem X idx, topConeIndex_isCone X idx, ?_⟩
  simp only [b, Module.Basis.reindex_apply, Module.Basis.map_apply, Finsupp.coe_basisSingleOne]
  exact topCrossHomologyZeroZeroEquiv_symm_single X 𝔽 idx

/-- `BotCrossHomology X 𝔽 0 0` admits a basis consisting exclusively of bottom cone classes. -/
theorem exists_botCone_basis [LinearOrder V₂] [Finite V₁] [Finite V₂]
    (X : CrossBicomplex V₁ V₂) (𝔽 : Type*) [DivisionRing 𝔽] :
    ∃ b : Module.Basis (Fin (bettiBot X 𝔽 0 0)) 𝔽 (BotCrossHomology X 𝔽 0 0),
      ∀ i : Fin (bettiBot X 𝔽 0 0),
        ∃ (u w : V₂) (v₁ : V₁) (hu : ({v₁}, {u}) ∈ X) (hw : ({v₁}, {w}) ∈ X),
          IsBotCone X u w v₁ ∧
            b i = botHomologyMk X 𝔽 (botConeCycle X 𝔽 hu hw) (botConeCycle_mem_ker X 𝔽 hu hw) := by
  obtain ⟨b', hb'⟩ := exists_topCone_basis X.swap 𝔽
  have hbetti : bettiTop X.swap 𝔽 0 0 = bettiBot X 𝔽 0 0 :=
    (bettiBot_eq_bettiTop_swap X 𝔽 0 0).symm
  let e := swapCrossHomologyEquiv X 𝔽 0 0; let b := (b'.map e.symm).reindex (finCongr hbetti)
  refine ⟨b, fun i ↦ ?_⟩
  obtain ⟨u, w, v₁, hu, hw, hcone, hbi⟩ := hb' ((finCongr hbetti).symm i)
  refine ⟨u, w, v₁, X.mem_swap_iff.mp hu, X.mem_swap_iff.mp hw, hcone, ?_⟩
  have hmap : b i = e.symm (b' ((finCongr hbetti).symm i)) := by
    simp [b, Module.Basis.reindex_apply, Module.Basis.map_apply]
  rw [hmap, hbi]; apply e.injective; rw [e.apply_symm_apply, swapCrossHomologyEquiv_botHomologyMk]
  congr 1; exact (swapChainEquiv_botConeCycle X 𝔽 _ _).symm

private theorem natCard_topConeIndex [Finite V₁] [Fintype V₂] (X : CrossBicomplex V₁ V₂) :
    Nat.card (topConeIndex X) =
      ∑ v₂ : V₂, (Nat.card (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent - 1) := by
  classical
  let F (v₂ : V₂) := {C : (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent //
    ∃ h : (X.topNeighborSet v₂).Nonempty,
      C ≠ (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk ⟨h.choose, h.choose_spec⟩}
  let _ (v₂ : V₂) : Fintype (F v₂) := Fintype.ofFinite (F v₂)
  let eqv : topConeIndex X ≃ Σ v₂ : V₂, F v₂ := Equiv.refl _
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun v₂ _ ↦ ?_; rw [← Nat.card_eq_fintype_card]
  let C_type := (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent
  let _ := Fintype.ofFinite C_type
  by_cases h : (X.topNeighborSet v₂).Nonempty
  · let C₀ : C_type :=
      (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk ⟨h.choose, h.choose_spec⟩
    let eqv2 : F v₂ ≃ {C : C_type // ¬ (C = C₀)} :=
      Equiv.subtypeEquivRight (fun _ ↦ ⟨fun ⟨_, hne⟩ ↦ hne, fun hne ↦ ⟨h, hne⟩⟩)
    rw [Nat.card_congr eqv2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  · have hEmpty1 : IsEmpty C_type :=
      SimpleGraph.isEmpty_connectedComponent_iff.mpr ⟨fun x ↦ h ⟨x.1, x.2⟩⟩
    have hEmpty2 : IsEmpty (F v₂) := ⟨fun x ↦ hEmpty1.false x.1⟩
    rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]

/-- Exact fiber-component sum formula for `\beta^{(1)}_{0,0}(X)` over a `[Fintype V₂]`. -/
theorem bettiTop_zero_zero_eq_sum_fiber [LinearOrder V₁] [Finite V₁] [Fintype V₂]
    (X : CrossBicomplex V₁ V₂) (𝔽 : Type*) [DivisionRing 𝔽] :
    bettiTop X 𝔽 0 0 =
      ∑ v₂ : V₂, (Nat.card (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent - 1) := by
  have hfin : Finite (topConeIndex X) := inferInstanceAs (Finite (Σ v₂ : V₂,
    {C : (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent //
      ∃ h : (X.topNeighborSet v₂).Nonempty,
        C ≠ (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk ⟨h.choose, h.choose_spec⟩}))
  let _ := Fintype.ofFinite (topConeIndex X)
  rw [bettiTop_def, (topCrossHomologyZeroZeroEquiv X 𝔽).finrank_eq, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card, natCard_topConeIndex]
/-- `finsum` version of `bettiTop_zero_zero_eq_sum_fiber` requiring only `[Finite V₂]`. -/
theorem bettiTop_zero_zero_eq_finsum_fiber [LinearOrder V₁] [Finite V₁] [Finite V₂]
    (X : CrossBicomplex V₁ V₂) (𝔽 : Type*) [DivisionRing 𝔽] :
    bettiTop X 𝔽 0 0 =
      ∑ᶠ v₂ : V₂, (Nat.card (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent - 1) := by
  let _ := Fintype.ofFinite V₂
  rw [bettiTop_zero_zero_eq_sum_fiber X 𝔽, finsum_eq_sum_of_fintype]
/-- Exact fiber-component sum formula for `\beta^{(2)}_{0,0}(X)` over a `[Fintype V₁]`. -/
theorem bettiBot_zero_zero_eq_sum_fiber [LinearOrder V₂] [Fintype V₁] [Finite V₂]
    (X : CrossBicomplex V₁ V₂) (𝔽 : Type*) [DivisionRing 𝔽] :
    bettiBot X 𝔽 0 0 =
      ∑ v₁ : V₁, (Nat.card (X.botFiberComplex v₁).oneSkeleton.ConnectedComponent - 1) := by
  rw [bettiBot_eq_bettiTop_swap, bettiTop_zero_zero_eq_sum_fiber]; rfl
/-- `finsum` version of `bettiBot_zero_zero_eq_sum_fiber` requiring only `[Finite V₁]`. -/
theorem bettiBot_zero_zero_eq_finsum_fiber [LinearOrder V₂] [Finite V₁] [Finite V₂]
    (X : CrossBicomplex V₁ V₂) (𝔽 : Type*) [DivisionRing 𝔽] :
    bettiBot X 𝔽 0 0 =
      ∑ᶠ v₁ : V₁, (Nat.card (X.botFiberComplex v₁).oneSkeleton.ConnectedComponent - 1) := by
  let _ := Fintype.ofFinite V₁
  rw [bettiBot_zero_zero_eq_sum_fiber X 𝔽, finsum_eq_sum_of_fintype]

/-- The image of `∂^{(1)}_{1,0}` equals the span of boundaries of kite cross-chains. -/
theorem range_topIncBoundary_zero_zero_eq_span_kite [LinearOrder V₁]
    (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R] :
    LinearMap.range (topIncBoundary X R 0 0) =
      Submodule.span R
        {z : CrossChain X R 0 0 |
          ∃ (v₂ : V₂) (l : List V₁) (hl : IsTopKite X v₂ l) (γ : Fin (l.length - 1) → R),
            z = topIncBoundary X R 0 0 (kiteChainTop hl R γ)} := by
  apply le_antisymm
  · rintro z ⟨x, rfl⟩
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | single a r =>
      rw [show Finsupp.single a r = r • Finsupp.single a 1 by simp, map_smul]
      refine Submodule.smul_mem _ r (Submodule.subset_span ?_)
      obtain ⟨u, v, v₂, huv, hmem, ha_pair⟩ := topEdgeCell_decomp X a
      have hu : ({u}, {v₂}) ∈ X := X.subset_mem hmem (Finset.singleton_subset_iff.mpr (by simp))
        (Finset.Subset.refl _) (Or.inl (Finset.singleton_nonempty u))
      have hv : ({v}, {v₂}) ∈ X := X.subset_mem hmem (Finset.singleton_subset_iff.mpr (by simp))
        (Finset.Subset.refl _) (Or.inl (Finset.singleton_nonempty v))
      have hkite : IsTopKite X v₂ [u, v] := by
        rw [isTopKite_iff]; refine ⟨by simp, fun w hw ↦ ?_, fun i hi ↦ ?_⟩
        · rcases List.mem_cons.mp hw with rfl | hw; · exact hu
          · rw [List.mem_singleton.mp hw]; exact hv
        · have hi0 : i = 0 := by simp at hi; omega
          subst hi0; exact ⟨huv.ne, hmem⟩
      refine ⟨v₂, [u, v], hkite, (fun _ ↦ 1), ?_⟩; congr 1; rw [kiteChainTop_def]
      change Finsupp.single a 1 =
        ∑ r : Fin ([u, v].length - 1), (1 : R) • Finsupp.single (kiteCellTop hkite r) 1
      dsimp only [List.length_cons, List.length_nil]; rw [Fin.sum_univ_one, one_smul]
      congr 1; exact CrossBicomplex.Cell.ext (by rw [kiteCellTop_val]; exact ha_pair)
  · rw [Submodule.span_le]; rintro z ⟨v₂, l, hl, γ, rfl⟩; exact ⟨kiteChainTop hl R γ, rfl⟩

/-- The image of `∂^{(2)}_{0,1}` equals the span of boundaries of bottom kite cross-chains. -/
theorem range_botIncBoundary_zero_zero_eq_span_kite [LinearOrder V₂]
    (X : CrossBicomplex V₁ V₂) (R : Type*) [Ring R] :
    LinearMap.range (botIncBoundary X R 0 0) =
      Submodule.span R
        {z : CrossChain X R 0 0 |
          ∃ (v₁ : V₁) (l : List V₂) (hl : IsBotKite X v₁ l) (γ : Fin (l.length - 1) → R),
            z = botIncBoundary X R 0 0 (kiteChainBot hl R γ)} := by
  let S := Submodule.span R
    {z : CrossChain X R 0 0 |
      ∃ (v₁ : V₁) (l : List V₂) (hl : IsBotKite X v₁ l) (γ : Fin (l.length - 1) → R),
        z = botIncBoundary X R 0 0 (kiteChainBot hl R γ)}
  apply le_antisymm
  · rintro z ⟨x, rfl⟩
    have hmem : topIncBoundary X.swap R 0 0 (swapChainEquiv X R 0 (0 + 1) x) ∈
        LinearMap.range (topIncBoundary X.swap R 0 0) := ⟨_, rfl⟩
    rw [range_topIncBoundary_zero_zero_eq_span_kite X.swap R] at hmem
    have hx : (swapChainEquiv X R 0 0).symm
        (topIncBoundary X.swap R 0 0 (swapChainEquiv X R 0 (0 + 1) x)) ∈ S := by
      refine ((Submodule.map_span_le (swapChainEquiv X R 0 0).symm.toLinearMap _ _).mpr ?_)
        ⟨_, hmem, rfl⟩
      rintro w ⟨v₁, l, hl, γ, rfl⟩; let hl' : IsBotKite X v₁ l := hl
      refine Submodule.subset_span ⟨v₁, l, hl', γ, ?_⟩
      apply (swapChainEquiv X R 0 0).injective
      rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      change topIncBoundary X.swap R 0 0 (kiteChainTop hl R γ) =
        swapChainEquiv X R 0 0 (botIncBoundary X R 0 0 (kiteChainBot hl' R γ))
      rw [swapChainEquiv_botIncBoundary]; congr 1
      simp only [kiteChainBot, kiteChainTop, map_sum, map_smul, swapChainEquiv_single]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 2
    rwa [← swapChainEquiv_botIncBoundary, LinearEquiv.symm_apply_apply] at hx
  · rw [Submodule.span_le]; rintro z ⟨v₁, l, hl, γ, rfl⟩; exact ⟨kiteChainBot hl R γ, rfl⟩
end TheoremAOne

/-! ### 3. Star-graph `K_{1,3}` counterexample to the single-permutation kite claim -/

section K13Counterexample

/-- The star graph `K_{1,3}` on `Fin 4` centered at `0`. -/
@[expose] def k13StarGraph : SimpleGraph (Fin 4) where
  Adj a b := (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- Crossimplicial bicomplex on `(Fin 4, Fin 1)` whose top layer is `K_{1,3}` and every top node
connects to `0 : Fin 1`. -/
@[expose] def k13StarBicomplex : CrossBicomplex (Fin 4) (Fin 1) :=
  crossCliqueBicomplex { top := k13StarGraph, bot := ⊥, inter := fun _ _ ↦ True }

private def k13StarTriangleCell (i : Fin 4) (hi : i ≠ 0) : k13StarBicomplex.Cell (0 + 1 : ℤ) 0 :=
  ⟨({0, i}, {0}), by
    refine ⟨Or.inl (Finset.insert_nonempty _ _), ?_, ?_, fun _ _ _ _ ↦ trivial⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact Or.inl ⟨rfl, hi⟩
      · exact Or.inr ⟨rfl, hi⟩
      · exact absurd rfl hab
    · simp, by rw [Finset.card_pair hi.symm]; norm_num, by simp⟩

/-- Membership of each cross-edge `({v}, {0})` in `k13StarBicomplex`. -/
theorem k13Star_edge_mem (v : Fin 4) : ({v}, {(0 : Fin 1)}) ∈ k13StarBicomplex := by
  refine ⟨Or.inl (Finset.singleton_nonempty v), ?_, ?_, fun _ _ _ _ ↦ trivial⟩ <;> simp

/-- Explicit `(0, 0)`-boundary `∂^{(1)}_{1,0}([0, 1; 0] + [0, 2; 0] + [0, 3; 0])`. -/
def k13StarBadBoundary : CrossChain k13StarBicomplex ℝ 0 0 :=
  topIncBoundary k13StarBicomplex ℝ 0 0
    (Finsupp.single (k13StarTriangleCell 1 (by decide)) 1 +
      Finsupp.single (k13StarTriangleCell 2 (by decide)) 1 +
      Finsupp.single (k13StarTriangleCell 3 (by decide)) 1)

/-- Explicit expansion of `k13StarBadBoundary` as `[1; 0] + [2; 0] + [3; 0] - 3 • [0; 0]`. -/
theorem k13StarBadBoundary_eq :
    k13StarBadBoundary =
      Finsupp.single ((k13StarBicomplex.cellZeroZeroEquiv).symm ⟨(1, 0), k13Star_edge_mem 1⟩) 1 +
        Finsupp.single ((k13StarBicomplex.cellZeroZeroEquiv).symm ⟨(2, 0), k13Star_edge_mem 2⟩)
          1 +
        Finsupp.single ((k13StarBicomplex.cellZeroZeroEquiv).symm ⟨(3, 0), k13Star_edge_mem 3⟩)
          1 -
        (3 : ℝ) • Finsupp.single
          ((k13StarBicomplex.cellZeroZeroEquiv).symm ⟨(0, 0), k13Star_edge_mem 0⟩) 1 := by
  have hterm : ∀ (i : Fin 4) (hi : i ≠ 0) (hlt : (0 : Fin 4) < i),
      topIncBoundary k13StarBicomplex ℝ 0 0 (Finsupp.single (k13StarTriangleCell i hi) 1) =
        Finsupp.single ((k13StarBicomplex.cellZeroZeroEquiv).symm ⟨(i, 0), k13Star_edge_mem i⟩)
          1 -
          Finsupp.single ((k13StarBicomplex.cellZeroZeroEquiv).symm ⟨(0, 0), k13Star_edge_mem 0⟩)
            1 := fun i hi hlt ↦ by
    have hc : k13StarTriangleCell i hi =
        ⟨({0, i}, {0}), (k13StarTriangleCell i hi).2.1,
          by rw [Finset.card_pair hlt.ne]; norm_num, by simp⟩ := CrossBicomplex.Cell.ext rfl
    rw [hc, topIncBoundary_zero_zero_single_lt k13StarBicomplex ℝ hlt
      (k13StarTriangleCell i hi).2.1, topConeCycle_def]
  rw [k13StarBadBoundary, map_add, map_add, hterm 1 (by decide) (by decide),
    hterm 2 (by decide) (by decide), hterm 3 (by decide) (by decide)]
  ext c; simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring

/-- `k13StarBadBoundary` lies in `LinearMap.range (topIncBoundary k13StarBicomplex ℝ 0 0)`. -/
theorem k13StarBadBoundary_mem_range :
    k13StarBadBoundary ∈ LinearMap.range (topIncBoundary k13StarBicomplex ℝ 0 0) := ⟨_, rfl⟩

/-- `k13StarBadBoundary` is nonzero at every vertex `v : Fin 4`. -/
theorem k13StarBadBoundary_support_all (v : Fin 4) :
    (k13StarBicomplex.cellZeroZeroEquiv).symm ⟨(v, 0), k13Star_edge_mem v⟩ ∈
      k13StarBadBoundary.support := by
  rw [k13StarBadBoundary_eq, Finsupp.mem_support_iff]
  have hinj : Function.Injective (fun a : Fin 4 ↦
      (k13StarBicomplex.cellZeroZeroEquiv).symm ⟨(a, 0), k13Star_edge_mem a⟩) := fun a b h ↦ by
    simpa using congrArg (fun c ↦ (k13StarBicomplex.cellZeroZeroEquiv c).1.1) h
  fin_cases v <;> simp [Finsupp.sub_apply, Finsupp.add_apply, hinj.eq_iff]

/-- No permutation `τ : Equiv.Perm (Fin 4)` orders all four vertices of `k13StarBicomplex` into
a top kite to `0`. -/
theorem not_isTopKite_k13StarBicomplex_perm (τ : Equiv.Perm (Fin 4)) :
    ¬ IsTopKite k13StarBicomplex 0 [τ 0, τ 1, τ 2, τ 3] := by
  intro hkite; rw [isTopKite_iff] at hkite
  have hstep : ∀ i : Fin 3, τ i.castSucc = 0 ∨ τ i.succ = 0 := fun i ↦ by
    have hlt : i.1 + 1 < [τ 0, τ 1, τ 2, τ 3].length := by simp; omega
    have hadj : k13StarGraph.Adj [τ 0, τ 1, τ 2, τ 3][i.1] [τ 0, τ 1, τ 2, τ 3][i.1 + 1] :=
      (hkite.2.2 i.1 hlt).2.2.1 (by simp) (by simp) (hkite.2.2 i.1 hlt).1
    have hzero : [τ 0, τ 1, τ 2, τ 3][i.1] = 0 ∨ [τ 0, τ 1, τ 2, τ 3][i.1 + 1] = 0 := by
      rcases hadj with ⟨h1, _⟩ | ⟨h2, _⟩ <;> [exact Or.inl h1; exact Or.inr h2]
    fin_cases i <;> simpa using hzero
  have h0 := hstep 0; have h1 := hstep 1; have h2 := hstep 2
  have hne : ∀ j k : Fin 4, τ.symm 0 = k → j ≠ k → τ j ≠ 0 := fun j k hk hjk h ↦
    hjk (τ.injective (h.trans (by rw [← hk, τ.apply_symm_apply])))
  generalize hk : τ.symm 0 = k
  fin_cases k
  · have := hne 1 0 hk (by decide); have := hne 2 0 hk (by decide)
    rcases h1 with h | h <;> contradiction
  · have := hne 2 1 hk (by decide); have := hne 3 1 hk (by decide)
    rcases h2 with h | h <;> contradiction
  · have := hne 0 2 hk (by decide); have := hne 1 2 hk (by decide)
    rcases h0 with h | h <;> contradiction
  · have := hne 0 3 hk (by decide); have := hne 1 3 hk (by decide)
    rcases h0 with h | h <;> contradiction

end K13Counterexample

/-! ### 4. Counterexample to multi-cone non-exactness (`SI_cones_kites.tex:39-43`) -/

section MultiConeCounterexample

/-- Two-edge matching graph on `Fin 4` with edges `0 ~ 2` and `1 ~ 3`. -/
@[expose] def multiConeCeGraph : SimpleGraph (Fin 4) where
  Adj a b := (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    tauto⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    cases h⟩

/-- Crossimplicial bicomplex on `(Fin 4, Fin 1)` generated by maximal cross-triangles
`{0, 2; 0}` and `{1, 3; 0}`. -/
@[expose] def multiConeCeBicomplex : CrossBicomplex (Fin 4) (Fin 1) :=
  crossCliqueBicomplex { top := multiConeCeGraph, bot := ⊥, inter := fun _ _ ↦ True }

private def multiConeCeTri02 : multiConeCeBicomplex.Cell (0 + 1 : ℤ) 0 :=
  ⟨({0, 2}, {0}), by
    refine ⟨Or.inl (Finset.insert_nonempty _ _), ?_, ?_, fun _ _ _ _ ↦ trivial⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact absurd rfl hab
    · simp, by decide, by simp⟩

private def multiConeCeTri13 : multiConeCeBicomplex.Cell (0 + 1 : ℤ) 0 :=
  ⟨({1, 3}, {0}), by
    refine ⟨Or.inl (Finset.insert_nonempty _ _), ?_, ?_, fun _ _ _ _ ↦ trivial⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact absurd rfl hab
    · simp, by decide, by simp⟩

/-- Every `(0, 0)`-cross-edge `({v}, {0})` belongs to `multiConeCeBicomplex`. -/
theorem multiConeCe_edge_mem (v : Fin 4) : ({v}, {(0 : Fin 1)}) ∈ multiConeCeBicomplex := by
  refine ⟨Or.inl (Finset.singleton_nonempty v), ?_, ?_, fun _ _ _ _ ↦ trivial⟩ <;> simp

private def multiConeCeParity (x : multiConeCeBicomplex.topNeighborSet 0) : Fin 2 :=
  if x.1 = 0 ∨ x.1 = 2 then 0 else 1

private theorem multiConeCeParity_walk {x y : multiConeCeBicomplex.topNeighborSet 0}
    (p : (multiConeCeBicomplex.topFiberComplex 0).oneSkeleton.Walk x y) :
    multiConeCeParity x = multiConeCeParity y := by
  induction p with
  | nil => rfl
  | @cons a b _ hadj _ ih =>
    rw [AbstractSimplicialComplex.oneSkeleton_adj, CrossBicomplex.mem_topFiberComplex_iff]
      at hadj
    obtain ⟨hne, _, hmem⟩ := hadj
    have hne' : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
    have hmem' : ({a.1, b.1}, ({0} : Finset (Fin 1))) ∈ multiConeCeBicomplex := by
      simpa [Finset.map_insert] using hmem
    have hadj_g : multiConeCeGraph.Adj a.1 b.1 :=
      hmem'.2.1 (by simp) (by simp) hne'
    have hab : multiConeCeParity a = multiConeCeParity b := by
      rcases hadj_g with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        simp [multiConeCeParity, ha, hb]
    exact hab.trans ih

private theorem isTopCone_multiConeCe_of_parity {u w : Fin 4}
    (hneq : (if u = 0 ∨ u = 2 then (0 : Fin 2) else 1) ≠
      (if w = 0 ∨ w = 2 then 0 else 1)) :
    IsTopCone multiConeCeBicomplex u w 0 := by
  rw [isTopCone_iff_not_reachable (multiConeCe_edge_mem u) (multiConeCe_edge_mem w)]
  rintro ⟨p⟩
  exact hneq (multiConeCeParity_walk p)

/-- Consecutive pairs `(0, 1, 0)`, `(1, 2, 0)`, `(2, 3, 0)`, and `(3, 0, 0)` are all genuine top
cones in `multiConeCeBicomplex` (`SI_cones_kites.tex:39`). -/
theorem isTopCone_multiConeCe_consecutive :
    IsTopCone multiConeCeBicomplex 0 1 0 ∧
      IsTopCone multiConeCeBicomplex 1 2 0 ∧
      IsTopCone multiConeCeBicomplex 2 3 0 ∧
      IsTopCone multiConeCeBicomplex 3 0 0 :=
  ⟨isTopCone_multiConeCe_of_parity (by decide), isTopCone_multiConeCe_of_parity (by decide),
    isTopCone_multiConeCe_of_parity (by decide), isTopCone_multiConeCe_of_parity (by decide)⟩

/-- Coefficients `α = (1, 1, -1, -1)` for the multi-cone counterexample (`SI_cones_kites.tex:39`).
-/
def multiConeCeCoeff : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- The coefficients `multiConeCeCoeff` are all nonzero and sum to `0`. -/
theorem multiConeCeCoeff_sum_eq_zero :
    (∑ r : Fin 4, multiConeCeCoeff r) = 0 ∧ ∀ r : Fin 4, multiConeCeCoeff r ≠ 0 := by
  refine ⟨by simp [Fin.sum_univ_four, multiConeCeCoeff], fun r ↦ ?_⟩
  fin_cases r <;> simp [multiConeCeCoeff]

/-- Explicit multi-cone cycle `b = [0; 0] + [1; 0] - [2; 0] - [3; 0]` in
`multiConeCeBicomplex`. -/
def multiConeCeCycle : CrossChain multiConeCeBicomplex ℝ 0 0 :=
  ∑ r : Fin 4, multiConeCeCoeff r •
    Finsupp.single ((multiConeCeBicomplex.cellZeroZeroEquiv).symm ⟨(r, 0), multiConeCe_edge_mem r⟩)
      1

/-- `multiConeCeCycle` is nonzero. -/
theorem multiConeCeCycle_ne_zero : multiConeCeCycle ≠ 0 := by
  intro h0
  have h0' := congrArg (fun f ↦
    f ((multiConeCeBicomplex.cellZeroZeroEquiv).symm ⟨(0, 0), multiConeCe_edge_mem 0⟩)) h0
  have hinj : Function.Injective (fun a : Fin 4 ↦
      (multiConeCeBicomplex.cellZeroZeroEquiv).symm ⟨(a, 0), multiConeCe_edge_mem a⟩) :=
    fun a b h ↦ by
      simpa using congrArg (fun c ↦ (multiConeCeBicomplex.cellZeroZeroEquiv c).1.1) h
  simp only [multiConeCeCycle, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply,
    hinj.eq_iff, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finsupp.zero_apply, multiConeCeCoeff, Matrix.cons_val_zero] at h0'
  norm_num at h0'

/-- `multiConeCeCycle` lies in `ker ∂^{(1)}_{0,0}`, yet lies in `im ∂^{(1)}_{1,0}`
(`= -∂^{(1)}_{1,0}([0, 2; 0] + [1, 3; 0])`), refuting the multi-cone non-exactness claim at
`SI_cones_kites.tex:39-43`. -/
theorem multiConeCeCycle_mem_ker_and_range :
    multiConeCeCycle ∈ LinearMap.ker (topBoundary multiConeCeBicomplex ℝ 0 0) ∧
      multiConeCeCycle ∈ LinearMap.range (topIncBoundary multiConeCeBicomplex ℝ 0 0) := by
  have h02 : topIncBoundary multiConeCeBicomplex ℝ 0 0 (Finsupp.single multiConeCeTri02 1) =
      Finsupp.single
        ((multiConeCeBicomplex.cellZeroZeroEquiv).symm ⟨(2, 0), multiConeCe_edge_mem 2⟩) 1 -
        Finsupp.single
          ((multiConeCeBicomplex.cellZeroZeroEquiv).symm ⟨(0, 0), multiConeCe_edge_mem 0⟩) 1 := by
    have hc : multiConeCeTri02 =
        ⟨({0, 2}, {0}), multiConeCeTri02.2.1, by decide, by simp⟩ := CrossBicomplex.Cell.ext rfl
    rw [hc, topIncBoundary_zero_zero_single_lt multiConeCeBicomplex ℝ (by decide : (0 : Fin 4) < 2)
      multiConeCeTri02.2.1, topConeCycle_def]
  have h13 : topIncBoundary multiConeCeBicomplex ℝ 0 0 (Finsupp.single multiConeCeTri13 1) =
      Finsupp.single
        ((multiConeCeBicomplex.cellZeroZeroEquiv).symm ⟨(3, 0), multiConeCe_edge_mem 3⟩) 1 -
        Finsupp.single
          ((multiConeCeBicomplex.cellZeroZeroEquiv).symm ⟨(1, 0), multiConeCe_edge_mem 1⟩) 1 := by
    have hc : multiConeCeTri13 =
        ⟨({1, 3}, {0}), multiConeCeTri13.2.1, by decide, by simp⟩ := CrossBicomplex.Cell.ext rfl
    rw [hc, topIncBoundary_zero_zero_single_lt multiConeCeBicomplex ℝ (by decide : (1 : Fin 4) < 3)
      multiConeCeTri13.2.1, topConeCycle_def]
  have hbd : topIncBoundary multiConeCeBicomplex ℝ 0 0
      (-(Finsupp.single multiConeCeTri02 1 + Finsupp.single multiConeCeTri13 1)) =
      multiConeCeCycle := by
    rw [map_neg, map_add, h02, h13, multiConeCeCycle, Fin.sum_univ_four]
    ext c
    simp only [multiConeCeCoeff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, one_smul, neg_smul, Finsupp.neg_apply, Finsupp.add_apply, Finsupp.sub_apply]
    ring
  have hrange : multiConeCeCycle ∈ LinearMap.range (topIncBoundary multiConeCeBicomplex ℝ 0 0) :=
    ⟨_, hbd⟩
  have hker : multiConeCeCycle ∈ LinearMap.ker (topBoundary multiConeCeBicomplex ℝ 0 0) := by
    rw [← hbd, LinearMap.mem_ker, ← LinearMap.comp_apply, topBoundary_comp_topIncBoundary,
      LinearMap.zero_apply]
  exact ⟨hker, hrange⟩

end MultiConeCounterexample
end Papers.arxiv_2305_05860
end
end
