module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keira Behal, Tien Chih, "Fundamental Groups
   of Hamming Graphs", arXiv:2308.02938 (v1), https://arxiv.org/abs/2308.02938. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HomotopyCovering
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2308_02938.BinaryHamming
public import Papers.arxiv_2308_02938.GroundWalks

import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Fundamental Groups and Universal Homotopy Covers of Hamming Graphs $H(d, q)$

This module formalizes Section 4 (Part 2) of Behal–Chih (`arXiv:2308.02938v3`): abelianness of
$\Pi(H(d, q), \mathbf{0})$, the explicit $\mathbb{Z}$-sheeted strip homotopy cover
$C_i \to H(d, 3)$ and induced coordinate winding homomorphisms, the exact orders of ground walks
(infinite for $q = 3$, order $2$ for $q \ne 3$), the classification of fundamental groups
$\Pi(H(d, 3), \mathbf{0}) \cong \mathbb{Z}^d$ and
$\Pi(H(d, q), \mathbf{0}) \cong (\mathbb{Z}/2\mathbb{Z})^d$ for $q \ge 4$ together with
counterexamples to the unguarded $q \ne 3$ statement at $q \in \{1, 2\}$, and the consequences for
universal homotopy covers and infinite families of non-isomorphic covers of $H(d, 3)$.

## Main declarations

- `Papers.arxiv_2308_02938.timesFundamentalGroup_uniformHammingGraph_comm`: abelianness of
  $\Pi(H(d, q), \mathbf{0})$ for all $d$ and $q \ge 1$.
- `Papers.arxiv_2308_02938.k3Step`, `Papers.arxiv_2308_02938.stripCoverGraph`,
  `Papers.arxiv_2308_02938.stripCoverProj`,
  `Papers.arxiv_2308_02938.stripCoverProj_isHomotopyCoveringMap`,
  `Papers.arxiv_2308_02938.stripCoverGraph_connected`,
  `Papers.arxiv_2308_02938.coordWindingHom`,
  `Papers.arxiv_2308_02938.allCoordWindingHom`,
  `Papers.arxiv_2308_02938.stripCoverProj_range_mem_of_ne`,
  `Papers.arxiv_2308_02938.stripCoverProj_range_notMem_self`,
  `Papers.arxiv_2308_02938.infinite_stripCoverProj_quotient`: strip homotopy covers of
  $H(d, 3)$, coordinate winding homomorphisms, and infinite-index covering subgroups.
- `Papers.arxiv_2308_02938.orderOf_groundWalk_eq_zero_of_three`,
  `Papers.arxiv_2308_02938.not_isOfFinOrder_groundWalk_of_three`,
  `Papers.arxiv_2308_02938.orderOf_groundWalkClass_three`,
  `Papers.arxiv_2308_02938.orderOf_groundWalk_eq_two_of_ne_three`,
  `Papers.arxiv_2308_02938.orderOf_groundWalkClass_ge_four`: exact orders of ground walks.
- `Papers.arxiv_2308_02938.timesFundamentalGroupHammingThreeMulEquiv`,
  `Papers.arxiv_2308_02938.timesFundamentalGroupHammingGeFourMulEquiv`,
  `Papers.arxiv_2308_02938.subsingleton_timesFundamentalGroup_hammingOne`,
  `Papers.arxiv_2308_02938.not_mulEquiv_hammingOne_zmodTwo`,
  `Papers.arxiv_2308_02938.not_mulEquiv_hammingTwo_zmodTwo`: classification of
  $\Pi(H(d, q), \mathbf{0})$ and counterexamples at $q = 1, 2$.
- `Papers.arxiv_2308_02938.infinite_timesFundamentalGroup_hammingThree`,
  `Papers.arxiv_2308_02938.infinite_universalHomotopyCover_fiber_hammingThree`,
  `Papers.arxiv_2308_02938.infinite_universalHomotopyCover_hammingThree`,
  `Papers.arxiv_2308_02938.hammingThreeCoverSubgroup`,
  `Papers.arxiv_2308_02938.card_hammingThreeCover_vert`,
  `Papers.arxiv_2308_02938.not_iso_hammingThreeCover_of_ne`,
  `Papers.arxiv_2308_02938.card_universalHomotopyCover_fiber_hammingGeFour`,
  `Papers.arxiv_2308_02938.finite_universalHomotopyCover_hammingGeFour`,
  `Papers.arxiv_2308_02938.card_universalHomotopyCover_hammingGeFour`: universal homotopy cover
  sizes, fibers, and infinitely many pairwise non-isomorphic covers of $H(d, 3)$.

## Source correspondence

Formalized from `Template.tex` (`arXiv:2308.02938v3`, Section 4,
lines 1261–1394):
- Lemma (`\label{L:Order}`, lines 1261–1374): `stripCoverGraph`, `stripCoverProj`,
  `stripCoverProj_isHomotopyCoveringMap`, `stripCoverGraph_connected`, `coordWindingHom`,
  `stripCoverProj_range_mem_of_ne`, `stripCoverProj_range_notMem_self`,
  `infinite_stripCoverProj_quotient`, `orderOf_groundWalk_eq_zero_of_three`,
  `not_isOfFinOrder_groundWalk_of_three`, `orderOf_groundWalkClass_three`,
  `orderOf_groundWalk_eq_two_of_ne_three`, `orderOf_groundWalkClass_ge_four`.
- Theorem (`\label{T:FundamentalGroups}`, lines 1378–1388):
  `timesFundamentalGroup_uniformHammingGraph_comm`,
  `timesFundamentalGroupHammingThreeMulEquiv`, `timesFundamentalGroupHammingGeFourMulEquiv`,
  `subsingleton_timesFundamentalGroup_hammingOne`, `not_mulEquiv_hammingOne_zmodTwo`,
  `not_mulEquiv_hammingTwo_zmodTwo`.
- Remark (`\label{C:UC}`, lines 1390–1394):
  `infinite_timesFundamentalGroup_hammingThree`,
  `infinite_universalHomotopyCover_fiber_hammingThree`,
  `infinite_universalHomotopyCover_hammingThree`, `hammingThreeCoverSubgroup`,
  `card_hammingThreeCover_vert`, `not_iso_hammingThreeCover_of_ne`,
  `card_universalHomotopyCover_fiber_hammingGeFour`,
  `finite_universalHomotopyCover_hammingGeFour`,
  `card_universalHomotopyCover_hammingGeFour`.

## Formalization Notes

In `Template.tex:1378-1380`, the second branch states
$\Pi(H(d, q)) \cong \mathbb{Z}_2^d$ for all $q \ne 3$, whereas for $q \in \{1, 2\}$ and $d \ge 1$
the fundamental group is trivial (`subsingleton_timesFundamentalGroup_hammingOne`,
`subsingleton_timesFundamentalGroup_binaryHamming`), witnessing `not_mulEquiv_hammingOne_zmodTwo`
and `not_mulEquiv_hammingTwo_zmodTwo`. The repaired classification for $q \ge 4$ is formalized in
`timesFundamentalGroupHammingGeFourMulEquiv`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_02938

open SimpleGraph

private def liftTimes {V : Type*} {G : SimpleGraph V} {v₀ : V} {α : Sort*}
    (f : G.Walk v₀ v₀ → α) (hf : ∀ w₁ w₂, w₁.XHomotopic w₂ → f w₁ = f w₂)
    (a : timesFundamentalGroup G v₀) : α :=
  Quotient.liftOn a f fun w₁ w₂ h ↦ hf w₁ w₂ (Walk.xHomotopic_iff_relHomotopic_fourCycleCell.mpr h)

private theorem liftTimes_mk {V : Type*} {G : SimpleGraph V} {v₀ : V} {α : Sort*}
    (f : G.Walk v₀ v₀ → α) (hf : ∀ w₁ w₂, w₁.XHomotopic w₂ → f w₁ = f w₂)
    (w : G.Walk v₀ v₀) : liftTimes f hf (RelHomotopyClass.mk w) = f w := by
  rw [liftTimes, RelHomotopyClass.mk_def]
  rfl

private theorem exists_mk_times {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (a : timesFundamentalGroup G v₀) :
    ∃ w : G.Walk v₀ v₀, RelHomotopyClass.mk (C := fourCycleCell) w = a :=
  Quotient.inductionOn a fun w ↦ ⟨w, RelHomotopyClass.mk_def w⟩

private theorem three_le_of_isGroundWalk {d q : ℕ} [NeZero q] {i : Fin d}
    {w : (uniformHammingGraph d q).Walk (origin d) (origin d)}
    (hw : IsGroundWalk i w) : 3 ≤ q := by
  obtain ⟨a, b, ha, hab, hb, -⟩ := (isGroundWalk_iff i w).mp hw
  have ha0 : a.val ≠ 0 := fun h ↦ ha (Fin.ext h)
  have hb0 : b.val ≠ 0 := fun h ↦ hb (Fin.ext h)
  have hab' : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
  omega

/-! ### 1. Abelianness of $\Pi(H(d, q), \mathbf{0})$ -/

section Abelianness

private theorem groundWalk_classes_commute {d q : ℕ} [NeZero q] {i j : Fin d}
    {u v : (uniformHammingGraph d q).Walk (origin d) (origin d)}
    (hu : IsGroundWalk i u) (hv : IsGroundWalk j v) :
    Commute (RelHomotopyClass.mk (C := fourCycleCell) u :
        timesFundamentalGroup (uniformHammingGraph d q) (origin d))
      (RelHomotopyClass.mk (C := fourCycleCell) v) := by
  by_cases hij : i = j
  · subst hij
    have hq3 : 3 ≤ q := three_le_of_isGroundWalk hu
    by_cases hq : q = 3
    · subst hq
      rcases groundWalkClass_eq_or_inv_of_eq_three hu with h1 | h1 <;>
        rcases groundWalkClass_eq_or_inv_of_eq_three hv with h2 | h2
      · rw [h1, h2]
      · rw [h1, h2]; exact Commute.inv_right rfl
      · rw [h1, h2]; exact Commute.inv_left rfl
      · rw [h1, h2]
    · have huv : u.XHomotopic v := isGroundWalk_xHomotopic_of_four_le (by omega) hu hv
      rw [timesFundamentalGroup_mk_eq_mk_iff.mpr huv]
  · rw [Commute, SemiconjBy, relFundamentalGroup_mul_mk, relFundamentalGroup_mul_mk,
      timesFundamentalGroup_mk_eq_mk_iff]
    exact groundWalk_commute hij hu hv

/-- The $\times$-homotopy fundamental group $\Pi(H(d, q), \mathbf{0})$ is abelian for all `d` and
`q` with `[NeZero q]`. -/
theorem timesFundamentalGroup_uniformHammingGraph_comm (d q : ℕ) [NeZero q]
    (a b : timesFundamentalGroup (uniformHammingGraph d q) (origin d)) : a * b = b * a := by
  let S : Set (timesFundamentalGroup (uniformHammingGraph d q) (origin d)) :=
    {g | ∃ (i : Fin d) (u : (uniformHammingGraph d q).Walk (origin d) (origin d)),
      IsGroundWalk i u ∧ g = RelHomotopyClass.mk u}
  have ha : a ∈ Subgroup.closure S := by
    obtain ⟨w, rfl⟩ := exists_mk_times a
    exact mem_closure_groundWalks w
  have hb : b ∈ Subgroup.closure S := by
    obtain ⟨w, rfl⟩ := exists_mk_times b
    exact mem_closure_groundWalks w
  have hgen : ∀ x ∈ S, ∀ y ∈ S, Commute x y := by
    rintro x ⟨i, u, hu, rfl⟩ y ⟨j, v, hv, rfl⟩
    exact groundWalk_classes_commute hu hv
  have hleft : ∀ x ∈ S, Commute x b := fun x hx ↦ by
    refine Subgroup.closure_induction (p := fun y _ ↦ Commute x y)
      (fun y hy ↦ hgen x hx y hy) (Commute.one_right x)
      (fun _ _ _ _ h1 h2 ↦ h1.mul_right h2) (fun _ _ h1 ↦ h1.inv_right) hb
  exact Subgroup.closure_induction (p := fun x _ ↦ Commute x b)
    hleft (Commute.one_left b)
    (fun _ _ _ _ h1 h2 ↦ h1.mul_left h2) (fun _ _ h1 ↦ h1.inv_left) ha

end Abelianness

/-! ### 2. Strip Homotopy Covers of $H(d, 3)$ and Coordinate Winding -/

section StripCover

/-- Signed sheet-increment cocycle on `Fin 3`: `2 → 0` increments by `+1`, `0 → 2` decrements by
`-1`, and all other transitions stay on the same sheet. -/
def k3Step (a b : Fin 3) : ℤ :=
  if a = 2 ∧ b = 0 then 1 else if a = 0 ∧ b = 2 then -1 else 0

/-- `k3Step` vanishes on equal elements. -/
@[simp] theorem k3Step_self (a : Fin 3) : k3Step a a = 0 := by
  fin_cases a <;> decide

/-- `k3Step` is antisymmetric. -/
theorem k3Step_symm (a b : Fin 3) : k3Step b a = -k3Step a b := by
  fin_cases a <;> fin_cases b <;> decide

/-- The $\mathbb{Z}$-sheeted strip cover graph $C_i$ over `uniformHammingGraph d 3`, whose edges
lift edges of $H(d, 3)$ by shifting the $\mathbb{Z}$-sheet according to `k3Step` in coordinate `i`.
-/
def stripCoverGraph (d : ℕ) (i : Fin d) : SimpleGraph ((Fin d → Fin 3) × ℤ) where
  Adj p q := (uniformHammingGraph d 3).Adj p.1 q.1 ∧ q.2 = p.2 + k3Step (p.1 i) (q.1 i)
  symm := ⟨fun _ _ ⟨hadj, hstep⟩ ↦ ⟨hadj.symm, by rw [hstep, k3Step_symm]; omega⟩⟩
  loopless := ⟨fun p ⟨hadj, _⟩ ↦ (uniformHammingGraph d 3).loopless.irrefl p.1 hadj⟩

/-- Adjacency characterization in `stripCoverGraph d i`. -/
@[simp] theorem stripCoverGraph_adj_iff (d : ℕ) (i : Fin d)
    (p q : (Fin d → Fin 3) × ℤ) :
    (stripCoverGraph d i).Adj p q ↔
      (uniformHammingGraph d 3).Adj p.1 q.1 ∧ q.2 = p.2 + k3Step (p.1 i) (q.1 i) := by rfl

/-- The canonical covering projection `stripCoverGraph d i →g uniformHammingGraph d 3`. -/
@[expose] def stripCoverProj (d : ℕ) (i : Fin d) :
    stripCoverGraph d i →g uniformHammingGraph d 3 where
  toFun := Prod.fst
  map_rel' h := ((stripCoverGraph_adj_iff d i _ _).mp h).1

/-- Evaluation of `stripCoverProj`. -/
@[simp] theorem stripCoverProj_apply (d : ℕ) (i : Fin d) (p : (Fin d → Fin 3) × ℤ) :
    stripCoverProj d i p = p.1 := by rfl

private theorem fin3_eq_of_ne_ne :
    ∀ a b c d : Fin 3, a ≠ d → b ≠ a → b ≠ d → c ≠ a → c ≠ d → b = c := by
  decide

private theorem k3Step_twoStep_eq {d : ℕ} (i : Fin d) {u v₁ v₂ w : Fin d → Fin 3}
    (h₁ : (uniformHammingGraph d 3).Adj u v₁) (h₂ : (uniformHammingGraph d 3).Adj v₁ w)
    (h₃ : (uniformHammingGraph d 3).Adj u v₂) (h₄ : (uniformHammingGraph d 3).Adj v₂ w) :
    k3Step (u i) (v₁ i) + k3Step (v₁ i) (w i) =
      k3Step (u i) (v₂ i) + k3Step (v₂ i) (w i) := by
  by_cases huw : u = w
  · subst huw
    rw [k3Step_symm (v₁ i), k3Step_symm (v₂ i)]
    omega
  · by_cases h12 : diffCoord h₁ = diffCoord h₂
    · obtain ⟨hd3, hd4⟩ := allowedSpider_sameCoord h₁ h₂ h₃ h₄ h12 huw
      by_cases hi : diffCoord h₁ = i
      · have h1i : u i ≠ v₁ i := hi ▸ diffCoord_ne h₁
        have h2i : v₁ i ≠ w i := (h12.symm.trans hi) ▸ diffCoord_ne h₂
        have h3i : u i ≠ v₂ i := (hd3.trans hi) ▸ diffCoord_ne h₃
        have h4i : v₂ i ≠ w i := (hd4.trans hi) ▸ diffCoord_ne h₄
        have huwi : u i ≠ w i := fun heq ↦ huw (funext fun k ↦ by
          by_cases hk : k = i
          · exact hk ▸ heq
          · exact (eq_of_ne_diffCoord h₁ (hi.symm ▸ hk)).trans
              (eq_of_ne_diffCoord h₂ ((h12.symm.trans hi).symm ▸ hk)))
        have hv12 : v₁ i = v₂ i :=
          fin3_eq_of_ne_ne (u i) (v₁ i) (v₂ i) (w i) huwi h1i.symm h2i h3i.symm h4i
        rw [hv12]
      · have h1e : u i = v₁ i := eq_of_ne_diffCoord h₁ (Ne.symm hi)
        have h2e : v₁ i = w i := eq_of_ne_diffCoord h₂ (h12.symm ▸ Ne.symm hi)
        have h4e : v₂ i = w i := eq_of_ne_diffCoord h₄ (hd4.symm ▸ Ne.symm hi)
        simp [h1e, h2e, h4e]
    · by_cases hv12 : v₂ = v₁
      · subst hv12; rfl
      · obtain ⟨_, hd3, hd4⟩ := allowedSpider_diffCoord h₁ h₂ h₃ h₄ h12 hv12
        by_cases hi1 : i = diffCoord h₁
        · have hi2 : i ≠ diffCoord h₂ := hi1 ▸ h12
          have hv1w : v₁ i = w i := eq_of_ne_diffCoord h₂ hi2
          have huv2 : u i = v₂ i := eq_of_ne_diffCoord h₃ (hd3.symm ▸ hi2)
          rw [hv1w, ← huv2, k3Step_self, k3Step_self]
          omega
        · by_cases hi2 : i = diffCoord h₂
          · have huv1 : u i = v₁ i := eq_of_ne_diffCoord h₁ hi1
            have hv2w : v₂ i = w i := eq_of_ne_diffCoord h₄ (hd4.symm ▸ hi1)
            rw [← huv1, hv2w, k3Step_self, k3Step_self]
            omega
          · have h1e : u i = v₁ i := eq_of_ne_diffCoord h₁ hi1
            have h2e : v₁ i = w i := eq_of_ne_diffCoord h₂ hi2
            have h4e : v₂ i = w i := eq_of_ne_diffCoord h₄ (hd4.symm ▸ hi1)
            simp [h1e, h2e, h4e]

/-- The projection `stripCoverProj d i : stripCoverGraph d i →g uniformHammingGraph d 3` is a
homotopy covering map. -/
theorem stripCoverProj_isHomotopyCoveringMap (d : ℕ) (i : Fin d) :
    (stripCoverProj d i).IsHomotopyCoveringMap := by
  rw [Hom.isHomotopyCoveringMap_iff_isCoveringMap_and_endpoint, Hom.isCoveringMap_iff]
  refine ⟨⟨fun x ↦ ⟨(x, 0), rfl⟩, fun p u hpu ↦ ?_⟩, fun x y₁ y₂ z₁ z₂ h₁ h₂ h₃ h₄ hfz ↦ ?_⟩
  · refine ⟨(u, p.2 + k3Step (p.1 i) (u i)), ⟨⟨hpu, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨y, n⟩ ⟨⟨_, hn⟩, hy⟩
    change y = u at hy
    subst hy
    exact Prod.ext rfl hn
  · change z₁.1 = z₂.1 at hfz
    refine Prod.ext hfz ?_
    have hz1 : z₁.2 = x.2 + k3Step (x.1 i) (y₁.1 i) + k3Step (y₁.1 i) (z₁.1 i) := by
      rw [h₂.2, h₁.2]
    have hz2 : z₂.2 = x.2 + k3Step (x.1 i) (y₂.1 i) + k3Step (y₂.1 i) (z₁.1 i) := by
      rw [h₄.2, h₃.2, hfz]
    have hsum := k3Step_twoStep_eq i h₁.1 h₂.1 h₃.1 (hfz ▸ h₄.1)
    omega

private def walkK3Weight {d : ℕ} (i : Fin d) :
    ∀ {u v : Fin d → Fin 3}, (uniformHammingGraph d 3).Walk u v → ℤ
  | _, _, .nil => 0
  | u, _, .cons (v := y) _ p => k3Step (u i) (y i) + walkK3Weight i p

private theorem walkK3Weight_append {d : ℕ} (i : Fin d) {u v w : Fin d → Fin 3}
    (p : (uniformHammingGraph d 3).Walk u v) (r : (uniformHammingGraph d 3).Walk v w) :
    walkK3Weight i (p.append r) = walkK3Weight i p + walkK3Weight i r := by
  induction p with
  | nil => simp [walkK3Weight]
  | cons _ p ih => simp [walkK3Weight, ih, add_assoc]

private def listK3Weight {d : ℕ} (i : Fin d) : List (Fin d → Fin 3) → ℤ
  | x :: y :: rest => k3Step (x i) (y i) + listK3Weight i (y :: rest)
  | _ => 0

private theorem walkK3Weight_eq_listK3Weight {d : ℕ} (i : Fin d)
    {u v : Fin d → Fin 3} (w : (uniformHammingGraph d 3).Walk u v) :
    walkK3Weight i w = listK3Weight i w.support := by
  induction w with
  | nil => rfl
  | @cons u y v h p ih =>
    rw [walkK3Weight, Walk.support_cons, ← p.cons_tail_support, listK3Weight, ih,
      p.cons_tail_support]

private def stripLiftWalk {d : ℕ} (i : Fin d) :
    ∀ {u v : Fin d → Fin 3} (m : ℤ) (w : (uniformHammingGraph d 3).Walk u v),
      (stripCoverGraph d i).Walk (u, m) (v, m + walkK3Weight i w)
  | _, _, _, .nil => Walk.nil.copy rfl (Prod.ext rfl (by simp [walkK3Weight]))
  | u, _, m, .cons (v := y) h p =>
    have hstep : (stripCoverGraph d i).Adj (u, m) (y, m + k3Step (u i) (y i)) :=
      (stripCoverGraph_adj_iff d i _ _).mpr ⟨h, rfl⟩
    (Walk.cons hstep (stripLiftWalk i (m + k3Step (u i) (y i)) p)).copy rfl
      (Prod.ext rfl (by simp [walkK3Weight, add_assoc]))

private theorem stripLiftWalk_support_map {d : ℕ} (i : Fin d) :
    ∀ {u v : Fin d → Fin 3} (m : ℤ) (w : (uniformHammingGraph d 3).Walk u v),
      (stripLiftWalk i m w).support.map (stripCoverProj d i) = w.support
  | _, _, _, .nil => by simp [stripLiftWalk, Walk.support_copy]
  | _, _, m, .cons _ p => by
    dsimp only [stripLiftWalk]
    rw [Walk.support_copy, Walk.support_cons, Walk.support_cons, List.map_cons,
      stripCoverProj_apply, stripLiftWalk_support_map i _ p]

private theorem liftWalkEndpoint_stripCoverProj_eq (d : ℕ) (i : Fin d)
    {u v : Fin d → Fin 3} (m : ℤ) (w : (uniformHammingGraph d 3).Walk u v) :
    (stripCoverProj_isHomotopyCoveringMap d i).isCoveringMap.liftWalkEndpoint (u, m) w =
      (v, m + walkK3Weight i w) :=
  (stripCoverProj_isHomotopyCoveringMap d i).isCoveringMap.liftWalkEndpoint_eq_of_support_map
    (u, m) (stripLiftWalk_support_map i m w)

private theorem groundWalk_three_support {d : ℕ} (j : Fin d) :
    (groundWalk (by decide : 3 ≤ 3) j).support =
      [origin d, Function.update (origin d) j (1 : Fin 3),
        Function.update (origin d) j (2 : Fin 3), origin d] := by
  rw [groundWalk_eq_map_coordSliceHom, Walk.support_copy, Walk.support_map, topThreeLoop_support]
  simp

private theorem walkK3Weight_groundWalk_self {d : ℕ} (i : Fin d) :
    walkK3Weight i (groundWalk (by decide : 3 ≤ 3) i) = 1 := by
  rw [walkK3Weight_eq_listK3Weight, groundWalk_three_support]
  simp only [listK3Weight, origin_apply, Function.update_self]
  decide

private theorem walkK3Weight_groundWalk_of_ne {d : ℕ} {i j : Fin d} (hij : j ≠ i) :
    walkK3Weight i (groundWalk (by decide : 3 ≤ 3) j) = 0 := by
  rw [walkK3Weight_eq_listK3Weight, groundWalk_three_support]
  simp [listK3Weight, hij.symm]

/-- The strip cover graph `stripCoverGraph d i` is connected. -/
theorem stripCoverGraph_connected (d : ℕ) (i : Fin d) : (stripCoverGraph d i).Connected := by
  have hstep : ∀ n : ℤ, (stripCoverGraph d i).Reachable (origin d, n) (origin d, n + 1) := by
    intro n
    have hw := stripLiftWalk i n (groundWalk (by decide : 3 ≤ 3) i)
    rw [walkK3Weight_groundWalk_self i] at hw
    exact ⟨hw⟩
  have hzero : ∀ n : ℤ, (stripCoverGraph d i).Reachable (origin d, 0) (origin d, n) := by
    intro n
    induction n using Int.induction_on with
    | zero => exact .refl _
    | succ k ih => exact ih.trans (hstep k)
    | pred k ih =>
      have hback : (stripCoverGraph d i).Reachable (origin d, -(k : ℤ))
          (origin d, -(k : ℤ) - 1) := by
        simpa [sub_add_cancel] using (hstep (-(k : ℤ) - 1)).symm
      exact ih.trans hback
  have hreach : ∀ p : (Fin d → Fin 3) × ℤ,
      (stripCoverGraph d i).Reachable (origin d, 0) p := by
    rintro ⟨x, m⟩
    obtain ⟨w⟩ := connected_uniformHammingGraph d (by decide : 0 < 3) x (origin d)
    have hxm : (stripCoverGraph d i).Reachable (x, m) (origin d, m + walkK3Weight i w) :=
      ⟨stripLiftWalk i m w⟩
    exact (hzero (m + walkK3Weight i w)).trans hxm.symm
  exact @Connected.mk _ _ (fun p q ↦ (hreach p).symm.trans (hreach q)) ⟨(origin d, 0)⟩

/-- The `i`-th coordinate winding homomorphism
$\Pi(H(d, 3), \mathbf{0}) \to \mathrm{Multiplicative}(\mathbb{Z})$, defined directly as the
terminal sheet coordinate of the unique walk lift along `stripCoverProj d i` starting at
`(origin d, 0)`. -/
noncomputable def coordWindingHom (d : ℕ) (i : Fin d) :
    timesFundamentalGroup (uniformHammingGraph d 3) (origin d) →* Multiplicative ℤ where
  toFun := liftTimes
    (fun w ↦ Multiplicative.ofAdd
      ((stripCoverProj_isHomotopyCoveringMap d i).isCoveringMap.liftWalkEndpoint
        (origin d, 0) w).2)
    fun _ _ h ↦ congrArg (fun p ↦ Multiplicative.ofAdd p.2)
      ((stripCoverProj_isHomotopyCoveringMap d i).liftWalkEndpoint_eq_of_xHomotopic
        (origin d, 0) h)
  map_one' := by
    rw [relFundamentalGroup_one, liftTimes_mk, liftWalkEndpoint_stripCoverProj_eq]
    rfl
  map_mul' a b := by
    obtain ⟨w₁, rfl⟩ := exists_mk_times a
    obtain ⟨w₂, rfl⟩ := exists_mk_times b
    rw [relFundamentalGroup_mul_mk, liftTimes_mk, liftTimes_mk, liftTimes_mk,
      liftWalkEndpoint_stripCoverProj_eq, liftWalkEndpoint_stripCoverProj_eq,
      liftWalkEndpoint_stripCoverProj_eq, walkK3Weight_append]
    simp [ofAdd_add]

/-- Evaluation of `coordWindingHom` on a walk class. -/
@[simp] theorem coordWindingHom_mk (d : ℕ) (i : Fin d)
    (w : (uniformHammingGraph d 3).Walk (origin d) (origin d)) :
    coordWindingHom d i (RelHomotopyClass.mk w) =
      Multiplicative.ofAdd
        ((stripCoverProj_isHomotopyCoveringMap d i).isCoveringMap.liftWalkEndpoint
          (origin d, 0) w).2 := by
  dsimp only [coordWindingHom, MonoidHom.coe_mk, OneHom.coe_mk]
  exact liftTimes_mk _ _ w

/-- `coordWindingHom d i` maps the `i`-th canonical ground walk class to `Multiplicative.ofAdd 1`.
-/
theorem coordWindingHom_groundWalkClass_self (d : ℕ) (i : Fin d) :
    coordWindingHom d i (groundWalkClass (by decide : 3 ≤ 3) i) =
      Multiplicative.ofAdd (1 : ℤ) := by
  rw [groundWalkClass_def, coordWindingHom_mk, liftWalkEndpoint_stripCoverProj_eq,
    walkK3Weight_groundWalk_self]
  simp

/-- `coordWindingHom d i` annihilates the `j`-th canonical ground walk class whenever `j ≠ i`. -/
theorem coordWindingHom_groundWalkClass_of_ne (d : ℕ) {i j : Fin d} (hij : j ≠ i) :
    coordWindingHom d i (groundWalkClass (by decide : 3 ≤ 3) j) = 1 := by
  rw [groundWalkClass_def, coordWindingHom_mk, liftWalkEndpoint_stripCoverProj_eq,
    walkK3Weight_groundWalk_of_ne hij]
  simp

/-- The product of all coordinate winding homomorphisms
$\Pi(H(d, 3), \mathbf{0}) \to (\mathrm{Fin}\ d \to \mathrm{Multiplicative}(\mathbb{Z}))$. -/
noncomputable def allCoordWindingHom (d : ℕ) :
    timesFundamentalGroup (uniformHammingGraph d 3) (origin d) →*
      (Fin d → Multiplicative ℤ) where
  toFun a i := coordWindingHom d i a
  map_one' := funext fun i ↦ (coordWindingHom d i).map_one
  map_mul' a b := funext fun i ↦ (coordWindingHom d i).map_mul a b

/-- Evaluation of `allCoordWindingHom` at coordinate `i`. -/
@[simp] theorem allCoordWindingHom_apply (d : ℕ)
    (a : timesFundamentalGroup (uniformHammingGraph d 3) (origin d)) (i : Fin d) :
    allCoordWindingHom d a i = coordWindingHom d i a := by rfl

/-- Every ground walk in a coordinate `j ≠ i` lifts to a closed walk in `stripCoverGraph d i`, so
its class lies in the image of `(stripCoverProj d i).mapTimesFundamentalGroup (origin d, 0)`. -/
theorem stripCoverProj_range_mem_of_ne (d : ℕ) {i j : Fin d} (hij : j ≠ i) :
    groundWalkClass (by decide : 3 ≤ 3) j ∈
      ((stripCoverProj d i).mapTimesFundamentalGroup (origin d, 0)).range := by
  rw [groundWalkClass_def]
  refine ((stripCoverProj_isHomotopyCoveringMap d i).liftWalkEndpoint_eq_self_iff_mem_range
    (origin d, 0) (groundWalk (by decide : 3 ≤ 3) j)).mp ?_
  exact (liftWalkEndpoint_stripCoverProj_eq d i 0 (groundWalk (by decide : 3 ≤ 3) j)).trans
    (by simp [walkK3Weight_groundWalk_of_ne hij])

/-- The ground walk in coordinate `i` does not lift to a closed walk in `stripCoverGraph d i`, so
its class does not lie in the image of `(stripCoverProj d i).mapTimesFundamentalGroup`. -/
theorem stripCoverProj_range_notMem_self (d : ℕ) (i : Fin d) :
    groundWalkClass (by decide : 3 ≤ 3) i ∉
      ((stripCoverProj d i).mapTimesFundamentalGroup (origin d, 0)).range := by
  intro hmem
  rw [groundWalkClass_def] at hmem
  have h := ((stripCoverProj_isHomotopyCoveringMap d i).liftWalkEndpoint_eq_self_iff_mem_range
    (origin d, 0) (groundWalk (by decide : 3 ≤ 3) i)).mpr hmem
  have h1 := (liftWalkEndpoint_stripCoverProj_eq d i 0
    (groundWalk (by decide : 3 ≤ 3) i)).symm.trans h
  rw [walkK3Weight_groundWalk_self] at h1
  have h2 : (0 : ℤ) + 1 = 0 := congrArg Prod.snd h1
  omega

/-- Because `stripCoverGraph d i` has infinite fibers over `origin d`, the image subgroup of
`stripCoverProj d i` has infinite index in $\Pi(H(d, 3), \mathbf{0})$. -/
theorem infinite_stripCoverProj_quotient (d : ℕ) (i : Fin d) :
    Infinite (timesFundamentalGroup (uniformHammingGraph d 3) (origin d) ⧸
      ((stripCoverProj d i).mapTimesFundamentalGroup (origin d, 0)).range) := by
  have hfib : Infinite {p : (Fin d → Fin 3) × ℤ // stripCoverProj d i p = origin d} :=
    Infinite.of_injective (fun m : ℤ ↦ ⟨(origin d, m), rfl⟩) fun m₁ m₂ h ↦
      congrArg (fun x ↦ x.1.2) h
  exact ((stripCoverProj_isHomotopyCoveringMap d i).fiberEquivQuotient
    (stripCoverGraph_connected d i) (origin d, 0) (origin d)).infinite_iff.mp hfib

end StripCover

/-! ### 3. Exact Orders of Ground Walks -/

section GroundWalkOrders

/-- When `q = 3`, the canonical ground-walk class `groundWalkClass _ i` has infinite order
(`orderOf = 0`). -/
theorem orderOf_groundWalkClass_three (d : ℕ) (i : Fin d) :
    orderOf (groundWalkClass (by decide : 3 ≤ 3) i) = 0 := by
  rw [orderOf_eq_zero_iff']
  intro n hn hpow
  have hmap := congrArg (coordWindingHom d i) hpow
  rw [map_pow, coordWindingHom_groundWalkClass_self, (coordWindingHom d i).map_one,
    ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ← ofAdd_zero] at hmap
  have hz : (n : ℤ) = 0 := Multiplicative.ofAdd.injective hmap
  omega

/-- Every ground walk in `H(d, 3)` has infinite order (`orderOf = 0`) in
$\Pi(H(d, 3), \mathbf{0})$. -/
theorem orderOf_groundWalk_eq_zero_of_three (d : ℕ) (i : Fin d)
    (w : (uniformHammingGraph d 3).Walk (origin d) (origin d)) (hw : IsGroundWalk i w) :
    orderOf (RelHomotopyClass.mk (C := fourCycleCell) w :
      timesFundamentalGroup (uniformHammingGraph d 3) (origin d)) = 0 := by
  rcases groundWalkClass_eq_or_inv_of_eq_three hw with h | h
  · rw [h]; exact orderOf_groundWalkClass_three d i
  · rw [h, orderOf_inv]; exact orderOf_groundWalkClass_three d i

/-- Every ground walk in `H(d, 3)` does not have finite order in $\Pi(H(d, 3), \mathbf{0})$. -/
theorem not_isOfFinOrder_groundWalk_of_three (d : ℕ) (i : Fin d)
    (w : (uniformHammingGraph d 3).Walk (origin d) (origin d)) (hw : IsGroundWalk i w) :
    ¬ IsOfFinOrder (RelHomotopyClass.mk (C := fourCycleCell) w :
      timesFundamentalGroup (uniformHammingGraph d 3) (origin d)) :=
  orderOf_eq_zero_iff.mp (orderOf_groundWalk_eq_zero_of_three d i w hw)

/-- When `4 ≤ q`, the canonical ground-walk class `groundWalkClass _ i` has exact order `2`. -/
theorem orderOf_groundWalkClass_ge_four (d q : ℕ) (hq : 4 ≤ q) (i : Fin d) :
    orderOf (groundWalkClass (d := d) (by omega : 3 ≤ q) i) = 2 := by
  refine orderOf_eq_prime ?_ (groundWalkClass_ne_one (by omega : 3 ≤ q) i)
  rw [sq, groundWalkClass_mul_self_of_four_le hq i]

/-- Whenever `q ≠ 3`, every ground walk in `H(d, q)` has exact order `2` in
$\Pi(H(d, q), \mathbf{0})$ (the existence of a ground walk already forces `3 ≤ q`, hence
`4 ≤ q`). -/
theorem orderOf_groundWalk_eq_two_of_ne_three (d q : ℕ) [NeZero q] (hq : q ≠ 3) (i : Fin d)
    (w : (uniformHammingGraph d q).Walk (origin d) (origin d)) (hw : IsGroundWalk i w) :
    orderOf (RelHomotopyClass.mk (C := fourCycleCell) w :
      timesFundamentalGroup (uniformHammingGraph d q) (origin d)) = 2 := by
  have hq3 : 3 ≤ q := three_le_of_isGroundWalk hw
  have hq4 : 4 ≤ q := by omega
  have heq : (RelHomotopyClass.mk (C := fourCycleCell) w :
      timesFundamentalGroup (uniformHammingGraph d q) (origin d)) =
      groundWalkClass (by omega : 3 ≤ q) i :=
    relHomotopyClass_eq_groundWalkClass_of_four_le hq4 hw
  rw [heq]
  exact orderOf_groundWalkClass_ge_four d q hq4 i

end GroundWalkOrders

/-! ### 4. Classification of $\Pi(H(d, q), \mathbf{0})$ and Counterexamples at $q \in \{1, 2\}$ -/

section FundamentalGroupClassification

private theorem list_prod_map_mul {G : Type*} [Group G] (hcomm : ∀ x y : G, x * y = y * x)
    {α : Type*} (L : List α) (f₁ f₂ : α → G) :
    (L.map fun x ↦ f₁ x * f₂ x).prod = (L.map f₁).prod * (L.map f₂).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    rw [mul_assoc, ← mul_assoc (f₂ a), hcomm (f₂ a) (t.map f₁).prod, mul_assoc, mul_assoc]

private theorem list_prod_map_ite {G : Type*} [Monoid G] {α : Type*} [DecidableEq α]
    (L : List α) (hnd : L.Nodup) (i : α) (hi : i ∈ L) (a : G) :
    (L.map fun j ↦ if j = i then a else 1).prod = a := by
  induction L with
  | nil => simp at hi
  | cons x t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.prod_cons]
    by_cases hxi : x = i
    · subst hxi
      simp only [↓reduceIte]
      have ht : (t.map fun j ↦ if j = x then a else 1).prod = 1 := by
        refine List.prod_eq_one fun y hy ↦ ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        have hjx : j ≠ x := fun h ↦ hnd.1 (h ▸ hj)
        simp [hjx]
      rw [ht, mul_one]
    · simp only [hxi, ↓reduceIte, one_mul]
      exact ih hnd.2 ((List.mem_cons.mp hi).resolve_left (Ne.symm hxi))

private theorem monoidHom_eq_id_of_closure_eq_top {G : Type*} [Group G]
    (φ : G →* G) {S : Set G} (hS : Subgroup.closure S = ⊤) (hgen : ∀ g ∈ S, φ g = g)
    (a : G) : φ a = a := by
  have ha : a ∈ Subgroup.closure S := by rw [hS]; trivial
  refine Subgroup.closure_induction (p := fun x _ ↦ φ x = x)
    hgen φ.map_one
    (fun x y _ _ hx hy ↦ by rw [map_mul, hx, hy])
    (fun x _ hx ↦ by rw [map_inv, hx]) ha

private noncomputable def hammingThreeInvHom (d : ℕ) :
    (Fin d → Multiplicative ℤ) →*
      timesFundamentalGroup (uniformHammingGraph d 3) (origin d) where
  toFun f :=
    ((List.finRange d).map fun i ↦
      groundWalkClass (by decide : 3 ≤ 3) i ^ Multiplicative.toAdd (f i)).prod
  map_one' := List.prod_eq_one fun y hy ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    simp
  map_mul' f₁ f₂ := by
    have hstep : (fun i : Fin d ↦
        groundWalkClass (by decide : 3 ≤ 3) i ^ Multiplicative.toAdd ((f₁ * f₂) i)) =
        (fun i : Fin d ↦
          groundWalkClass (by decide : 3 ≤ 3) i ^ Multiplicative.toAdd (f₁ i) *
            groundWalkClass (by decide : 3 ≤ 3) i ^ Multiplicative.toAdd (f₂ i)) := by
      funext i
      simp only [Pi.mul_apply, toAdd_mul, zpow_add]
    rw [hstep]
    exact list_prod_map_mul (timesFundamentalGroup_uniformHammingGraph_comm d 3)
      (List.finRange d) _ _

/-- Explicit group isomorphism $\Pi(H(d, 3), \mathbf{0}) \cong \mathbb{Z}^d$ given by
`allCoordWindingHom d`. -/
noncomputable def timesFundamentalGroupHammingThreeMulEquiv (d : ℕ) :
    timesFundamentalGroup (uniformHammingGraph d 3) (origin d) ≃*
      (Fin d → Multiplicative ℤ) where
  toFun := allCoordWindingHom d
  invFun := hammingThreeInvHom d
  left_inv := by
    refine monoidHom_eq_id_of_closure_eq_top
      ((hammingThreeInvHom d).comp (allCoordWindingHom d))
      (closure_range_groundWalkClass_eq_top (d := d) (by decide : 3 ≤ 3)) ?_
    rintro _ ⟨i, rfl⟩
    change ((List.finRange d).map fun j ↦
      groundWalkClass (by decide : 3 ≤ 3) j ^
        Multiplicative.toAdd (coordWindingHom d j (groundWalkClass (by decide : 3 ≤ 3) i))).prod =
      groundWalkClass (by decide : 3 ≤ 3) i
    have hfun : (fun j : Fin d ↦
        groundWalkClass (by decide : 3 ≤ 3) j ^
          Multiplicative.toAdd (coordWindingHom d j (groundWalkClass (by decide : 3 ≤ 3) i))) =
        (fun j : Fin d ↦ if j = i then groundWalkClass (by decide : 3 ≤ 3) i else 1) := by
      funext j
      by_cases hji : j = i
      · subst hji
        rw [coordWindingHom_groundWalkClass_self]
        simp
      · rw [coordWindingHom_groundWalkClass_of_ne d (Ne.symm hji)]
        simp [hji]
    rw [hfun]
    exact list_prod_map_ite (List.finRange d) (List.nodup_finRange d) i (List.mem_finRange i) _
  right_inv f := by
    funext j
    change coordWindingHom d j (hammingThreeInvHom d f) = f j
    dsimp only [hammingThreeInvHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [map_list_prod, List.map_map]
    have hfun : (coordWindingHom d j ∘ fun i : Fin d ↦
        groundWalkClass (by decide : 3 ≤ 3) i ^ Multiplicative.toAdd (f i)) =
        (fun i : Fin d ↦ if i = j then f j else 1) := by
      funext i
      dsimp only [Function.comp_apply]
      rw [map_zpow]
      by_cases hij : i = j
      · subst hij
        rw [coordWindingHom_groundWalkClass_self, ← ofAdd_zsmul, zsmul_eq_mul, mul_one,
          Int.cast_id, ofAdd_toAdd]
        simp
      · rw [coordWindingHom_groundWalkClass_of_ne d hij, one_zpow]
        simp [hij]
    rw [hfun]
    exact list_prod_map_ite (List.finRange d) (List.nodup_finRange d) j (List.mem_finRange j) (f j)
  map_mul' := (allCoordWindingHom d).map_mul

/-- `timesFundamentalGroupHammingThreeMulEquiv d` acts as `allCoordWindingHom d`. -/
@[simp] theorem timesFundamentalGroupHammingThreeMulEquiv_apply (d : ℕ)
    (a : timesFundamentalGroup (uniformHammingGraph d 3) (origin d)) :
    timesFundamentalGroupHammingThreeMulEquiv d a = allCoordWindingHom d a := by rfl

/-- Evaluation of `timesFundamentalGroupHammingThreeMulEquiv d` on the `i`-th canonical ground
walk class. -/
theorem timesFundamentalGroupHammingThreeMulEquiv_groundWalkClass (d : ℕ) (i j : Fin d) :
    timesFundamentalGroupHammingThreeMulEquiv d (groundWalkClass (by decide : 3 ≤ 3) i) j =
      if j = i then Multiplicative.ofAdd (1 : ℤ) else 1 := by
  change coordWindingHom d j (groundWalkClass (by decide : 3 ≤ 3) i) = _
  by_cases hji : j = i
  · subst hji; simp [coordWindingHom_groundWalkClass_self]
  · simp [hji, coordWindingHom_groundWalkClass_of_ne d (Ne.symm hji)]

private theorem pow_zmodTwo_add {G : Type*} [Group G] {g : G} (hg : g * g = 1) (x y : ZMod 2) :
    g ^ (x + y).val = g ^ x.val * g ^ y.val := by
  fin_cases x <;> fin_cases y
  · change g ^ (0 : ZMod 2).val = g ^ (0 : ZMod 2).val * g ^ (0 : ZMod 2).val
    simp
  · change g ^ (1 : ZMod 2).val = g ^ (0 : ZMod 2).val * g ^ (1 : ZMod 2).val
    simp
  · change g ^ (1 : ZMod 2).val = g ^ (1 : ZMod 2).val * g ^ (0 : ZMod 2).val
    simp
  · change g ^ (0 : ZMod 2).val = g ^ (1 : ZMod 2).val * g ^ (1 : ZMod 2).val
    simp [ZMod.val_one, hg]

private noncomputable def hammingGeFourInvHom (d q : ℕ) [NeZero q] (hq : 4 ≤ q) :
    (Fin d → Multiplicative (ZMod 2)) →*
      timesFundamentalGroup (uniformHammingGraph d q) (origin d) where
  toFun f :=
    ((List.finRange d).map fun i ↦
      groundWalkClass (by omega : 3 ≤ q) i ^ (Multiplicative.toAdd (f i)).val).prod
  map_one' := List.prod_eq_one fun y hy ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    simp
  map_mul' f₁ f₂ := by
    have hstep : (fun i : Fin d ↦
        groundWalkClass (by omega : 3 ≤ q) i ^ (Multiplicative.toAdd ((f₁ * f₂) i)).val) =
        (fun i : Fin d ↦
          groundWalkClass (by omega : 3 ≤ q) i ^ (Multiplicative.toAdd (f₁ i)).val *
            groundWalkClass (by omega : 3 ≤ q) i ^ (Multiplicative.toAdd (f₂ i)).val) := by
      funext i
      simp only [Pi.mul_apply, toAdd_mul]
      exact pow_zmodTwo_add (groundWalkClass_mul_self_of_four_le hq i) _ _
    rw [hstep]
    exact list_prod_map_mul (timesFundamentalGroup_uniformHammingGraph_comm d q)
      (List.finRange d) _ _

/-- For `4 ≤ q`, explicit group isomorphism
$\Pi(H(d, q), \mathbf{0}) \cong (\mathbb{Z}/2\mathbb{Z})^d$ given by `allCoordParityHom`. -/
noncomputable def timesFundamentalGroupHammingGeFourMulEquiv (d q : ℕ) [NeZero q] (hq : 4 ≤ q) :
    timesFundamentalGroup (uniformHammingGraph d q) (origin d) ≃*
      (Fin d → Multiplicative (ZMod 2)) where
  toFun := allCoordParityHom
  invFun := hammingGeFourInvHom d q hq
  left_inv := by
    refine monoidHom_eq_id_of_closure_eq_top
      ((hammingGeFourInvHom d q hq).comp allCoordParityHom)
      (closure_range_groundWalkClass_eq_top (d := d) (by omega : 3 ≤ q)) ?_
    rintro _ ⟨i, rfl⟩
    simp only [MonoidHom.comp_apply, hammingGeFourInvHom, MonoidHom.coe_mk, OneHom.coe_mk,
      allCoordParityHom_apply]
    have hfun : (fun j : Fin d ↦
        groundWalkClass (by omega : 3 ≤ q) j ^
          (Multiplicative.toAdd
            (coordParityHom j (groundWalkClass (by omega : 3 ≤ q) i))).val) =
        (fun j : Fin d ↦ if j = i then groundWalkClass (by omega : 3 ≤ q) i else 1) := by
      funext j
      by_cases hji : j = i
      · subst hji
        rw [coordParityHom_groundWalkClass_self (by omega : 3 ≤ q) j]
        simp [ZMod.val_one]
      · rw [coordParityHom_groundWalkClass_of_ne (by omega : 3 ≤ q) hji]
        simp [hji]
    rw [hfun]
    exact list_prod_map_ite (List.finRange d) (List.nodup_finRange d) i (List.mem_finRange i) _
  right_inv f := by
    funext j
    rw [allCoordParityHom_apply]
    dsimp only [hammingGeFourInvHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [map_list_prod, List.map_map]
    have hfun : (coordParityHom j ∘ fun i : Fin d ↦
        groundWalkClass (by omega : 3 ≤ q) i ^ (Multiplicative.toAdd (f i)).val) =
        (fun i : Fin d ↦ if i = j then f j else 1) := by
      funext i
      dsimp only [Function.comp_apply]
      rw [map_pow]
      by_cases hij : i = j
      · subst hij
        rw [coordParityHom_groundWalkClass_self (by omega : 3 ≤ q) i]
        simp only [↓reduceIte]
        generalize ha : Multiplicative.toAdd (f i) = a
        have hfi : f i = Multiplicative.ofAdd a := by rw [← ha, ofAdd_toAdd]
        rw [hfi]
        fin_cases a <;> decide
      · rw [coordParityHom_groundWalkClass_of_ne (by omega : 3 ≤ q) (Ne.symm hij), one_pow]
        simp [hij]
    rw [hfun]
    exact list_prod_map_ite (List.finRange d) (List.nodup_finRange d) j (List.mem_finRange j) (f j)
  map_mul' := allCoordParityHom.map_mul

/-- `timesFundamentalGroupHammingGeFourMulEquiv d q hq` acts as `allCoordParityHom`. -/
@[simp] theorem timesFundamentalGroupHammingGeFourMulEquiv_apply (d q : ℕ) [NeZero q] (hq : 4 ≤ q)
    (a : timesFundamentalGroup (uniformHammingGraph d q) (origin d)) :
    timesFundamentalGroupHammingGeFourMulEquiv d q hq a = allCoordParityHom a := by rfl

/-- Evaluation of `timesFundamentalGroupHammingGeFourMulEquiv d q hq` on the `i`-th canonical
ground walk class. -/
theorem timesFundamentalGroupHammingGeFourMulEquiv_groundWalkClass (d q : ℕ) [NeZero q]
    (hq : 4 ≤ q) (i j : Fin d) :
    timesFundamentalGroupHammingGeFourMulEquiv d q hq
        (groundWalkClass (by omega : 3 ≤ q) i) j =
      if j = i then Multiplicative.ofAdd (1 : ZMod 2) else 1 := by
  rw [timesFundamentalGroupHammingGeFourMulEquiv_apply, allCoordParityHom_apply]
  by_cases hji : j = i
  · subst hji; simp [coordParityHom_groundWalkClass_self (by omega : 3 ≤ q) j]
  · simp [hji, coordParityHom_groundWalkClass_of_ne (by omega : 3 ≤ q) hji]

/-- For `q = 1`, `uniformHammingGraph d 1` has no edges, so $\Pi(H(d, 1), \mathbf{0})$ is a
subsingleton. -/
theorem subsingleton_timesFundamentalGroup_hammingOne (d : ℕ) :
    Subsingleton (timesFundamentalGroup (uniformHammingGraph d 1) (origin d)) := by
  have hnil : ∀ w : (uniformHammingGraph d 1).Walk (origin d) (origin d), w = .nil := by
    intro w
    cases w with
    | nil => rfl
    | cons h _ => exact (diffCoord_ne h (Subsingleton.elim _ _)).elim
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨w₁, rfl⟩ := exists_mk_times a
  obtain ⟨w₂, rfl⟩ := exists_mk_times b
  rw [hnil w₁, hnil w₂]

private theorem isEmpty_mulEquiv_zmodTwo_of_subsingleton {G : Type*} [Group G]
    (hsub : Subsingleton G) {d : ℕ} (hd : 1 ≤ d) :
    IsEmpty (G ≃* (Fin d → Multiplicative (ZMod 2))) := by
  refine ⟨fun e ↦ ?_⟩
  let x₀ : Fin d → Multiplicative (ZMod 2) := fun _ ↦ 1
  let x₁ : Fin d → Multiplicative (ZMod 2) := fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)
  have hne : x₀ ≠ x₁ := fun h ↦ by
    have h0 := congrFun h ⟨0, hd⟩
    exact (by decide : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd (1 : ZMod 2)) h0
  have heq : x₀ = x₁ := by
    calc x₀ = e (e.symm x₀) := (e.apply_symm_apply x₀).symm
      _ = e (e.symm x₁) := congrArg e (Subsingleton.elim _ _)
      _ = x₁ := e.apply_symm_apply x₁
  exact hne heq

/-- Counterexample at `q = 1` showing that `q ≠ 3` alone does not yield
$(\mathbb{Z}/2\mathbb{Z})^d$: for every `1 ≤ d`, $\Pi(H(d, 1), \mathbf{0})$ is trivial and not
isomorphic to $(\mathbb{Z}/2\mathbb{Z})^d$. -/
theorem not_mulEquiv_hammingOne_zmodTwo {d : ℕ} (hd : 1 ≤ d) :
    IsEmpty (timesFundamentalGroup (uniformHammingGraph d 1) (origin d) ≃*
      (Fin d → Multiplicative (ZMod 2))) :=
  isEmpty_mulEquiv_zmodTwo_of_subsingleton (subsingleton_timesFundamentalGroup_hammingOne d) hd

/-- Counterexample at `q = 2` showing that `q ≠ 3` alone does not yield
$(\mathbb{Z}/2\mathbb{Z})^d$: for every `1 ≤ d`, $\Pi(H(d, 2), \mathbf{0})$ is trivial and not
isomorphic to $(\mathbb{Z}/2\mathbb{Z})^d$. -/
theorem not_mulEquiv_hammingTwo_zmodTwo {d : ℕ} (hd : 1 ≤ d) :
    IsEmpty (timesFundamentalGroup (uniformHammingGraph d 2) (origin d) ≃*
      (Fin d → Multiplicative (ZMod 2))) :=
  isEmpty_mulEquiv_zmodTwo_of_subsingleton (subsingleton_timesFundamentalGroup_binaryHamming d) hd

end FundamentalGroupClassification

/-! ### 5. Universal Homotopy Covers and Infinite Families of Covers -/

section UniversalCoverConsequences

/-- For `1 ≤ d`, the fundamental group $\Pi(H(d, 3), \mathbf{0})$ is infinite. -/
theorem infinite_timesFundamentalGroup_hammingThree {d : ℕ} (hd : 1 ≤ d) :
    Infinite (timesFundamentalGroup (uniformHammingGraph d 3) (origin d)) := by
  have hinf : Infinite (Fin d → Multiplicative ℤ) :=
    Infinite.of_injective (fun n : ℤ ↦ fun _ : Fin d ↦ Multiplicative.ofAdd n) fun m n h ↦
      Multiplicative.ofAdd.injective (congrFun h ⟨0, hd⟩)
  exact (timesFundamentalGroupHammingThreeMulEquiv d).toEquiv.infinite_iff.mpr hinf

/-- For `1 ≤ d`, every vertex `v` of $H(d, 3)$ has an infinite fiber in the universal homotopy
cover. -/
theorem infinite_universalHomotopyCover_fiber_hammingThree {d : ℕ} (hd : 1 ≤ d)
    (v : Fin d → Fin 3) :
    Infinite {u : UniversalHomotopyCoverVert (uniformHammingGraph d 3) (origin d) //
      universalHomotopyCoverProj (uniformHammingGraph d 3) (origin d) u = v} := by
  have := infinite_timesFundamentalGroup_hammingThree hd
  exact (universalHomotopyCoverFiberEquiv (origin d)
    (connected_uniformHammingGraph d (by decide : 0 < 3)) v).infinite_iff.mpr this

/-- For `1 ≤ d`, the universal homotopy cover of $H(d, 3)$ has infinitely many vertices. -/
theorem infinite_universalHomotopyCover_hammingThree {d : ℕ} (hd : 1 ≤ d) :
    Infinite (UniversalHomotopyCoverVert (uniformHammingGraph d 3) (origin d)) := by
  have hpi := infinite_timesFundamentalGroup_hammingThree hd
  have hprod : Infinite ((Fin d → Fin 3) ×
      timesFundamentalGroup (uniformHammingGraph d 3) (origin d)) :=
    Infinite.of_injective (fun g ↦ (origin d, g)) fun _ _ h ↦ congrArg Prod.snd h
  exact (universalHomotopyCoverVertEquiv (origin d)
    (connected_uniformHammingGraph d (by decide : 0 < 3))).infinite_iff.mpr hprod

/-- The index-`k` subgroup of $\Pi(H(d, 3), \mathbf{0})$ (for `1 ≤ d`) consisting of walk classes
whose `0`-th coordinate winding number is divisible by `k`. -/
noncomputable def hammingThreeCoverSubgroup {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    Subgroup (timesFundamentalGroup (uniformHammingGraph d 3) (origin d)) where
  carrier := {a | (k : ℤ) ∣
    Multiplicative.toAdd (timesFundamentalGroupHammingThreeMulEquiv d a ⟨0, hd⟩)}
  one_mem' := by
    rw [Set.mem_ofPred_eq, map_one]
    simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul, Pi.mul_apply, toAdd_mul] at ha hb ⊢
    exact dvd_add ha hb
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, map_inv, Pi.inv_apply, toAdd_inv] at ha ⊢
    exact dvd_neg.mpr ha

/-- Membership characterization for `hammingThreeCoverSubgroup hd k`. -/
@[simp] theorem mem_hammingThreeCoverSubgroup_iff {d : ℕ} (hd : 1 ≤ d) (k : ℕ)
    (a : timesFundamentalGroup (uniformHammingGraph d 3) (origin d)) :
    a ∈ hammingThreeCoverSubgroup hd k ↔
      (k : ℤ) ∣ Multiplicative.toAdd (timesFundamentalGroupHammingThreeMulEquiv d a ⟨0, hd⟩) := by
  rfl

private noncomputable def hammingThreeModHom {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    timesFundamentalGroup (uniformHammingGraph d 3) (origin d) →* Multiplicative (ZMod k) where
  toFun a := Multiplicative.ofAdd
    ((Multiplicative.toAdd (coordWindingHom d ⟨0, hd⟩ a) : ℤ) : ZMod k)
  map_one' := by
    rw [(coordWindingHom d ⟨0, hd⟩).map_one]
    simp
  map_mul' a b := by simp [ofAdd_add]

private theorem hammingThreeModHom_ker {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (hammingThreeModHom hd k).ker = hammingThreeCoverSubgroup hd k := by
  ext a
  simp only [MonoidHom.mem_ker, mem_hammingThreeCoverSubgroup_iff,
    timesFundamentalGroupHammingThreeMulEquiv_apply, allCoordWindingHom_apply,
    hammingThreeModHom, MonoidHom.coe_mk, OneHom.coe_mk]
  change Multiplicative.ofAdd
      ((Multiplicative.toAdd (coordWindingHom d ⟨0, hd⟩ a) : ℤ) : ZMod k) =
      Multiplicative.ofAdd (0 : ZMod k) ↔ _
  rw [Multiplicative.ofAdd.injective.eq_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem hammingThreeModHom_surjective {d : ℕ} (hd : 1 ≤ d) {k : ℕ} (hk : 1 ≤ k) :
    Function.Surjective (hammingThreeModHom hd k) := by
  have : NeZero k := ⟨by omega⟩
  intro y
  let n : ℕ := (Multiplicative.toAdd y).val
  refine ⟨groundWalkClass (by decide : 3 ≤ 3) ⟨0, hd⟩ ^ n, ?_⟩
  dsimp only [hammingThreeModHom, MonoidHom.coe_mk, OneHom.coe_mk, n]
  rw [map_pow, coordWindingHom_groundWalkClass_self, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
    toAdd_ofAdd, Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]

private noncomputable def homotopyCoverQuotientVertEquiv {V : Type*} {G : SimpleGraph V}
    (v₀ : V) (hG : G.Connected) (S : Subgroup (timesFundamentalGroup G v₀)) :
    HomotopyCoverQuotientVert G v₀ S ≃ V × (timesFundamentalGroup G v₀ ⧸ S) :=
  (Equiv.sigmaFiberEquiv (homotopyCoverQuotientProj G v₀ S)).symm.trans
    ((Equiv.sigmaCongrRight fun v ↦ homotopyCoverQuotientFiberEquiv hG S v).trans
      (Equiv.sigmaEquivProd V (timesFundamentalGroup G v₀ ⧸ S)))

/-- For `1 ≤ d` and `1 ≤ k`, the connected quotient homotopy cover corresponding to
`hammingThreeCoverSubgroup hd k` has exact vertex cardinality `3 ^ d * k`. -/
theorem card_hammingThreeCover_vert {d : ℕ} (hd : 1 ≤ d) {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (HomotopyCoverQuotientVert (uniformHammingGraph d 3) (origin d)
      (hammingThreeCoverSubgroup hd k)) = 3 ^ d * k := by
  have : NeZero k := ⟨by omega⟩
  have : (hammingThreeCoverSubgroup hd k).Normal :=
    hammingThreeModHom_ker hd k ▸ (hammingThreeModHom hd k).normal_ker
  let eQuot : (timesFundamentalGroup (uniformHammingGraph d 3) (origin d) ⧸
        hammingThreeCoverSubgroup hd k) ≃ ZMod k :=
    ((QuotientGroup.quotientMulEquivOfEq (hammingThreeModHom_ker hd k).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (hammingThreeModHom hd k)
        (hammingThreeModHom_surjective hd hk))).toEquiv.trans Multiplicative.toAdd
  let eVert := (homotopyCoverQuotientVertEquiv (origin d)
      (connected_uniformHammingGraph d (by decide : 0 < 3)) (hammingThreeCoverSubgroup hd k)).trans
    (Equiv.prodCongr (Equiv.refl _) eQuot)
  rw [Nat.card_congr eVert, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card k]

/-- For `1 ≤ d`, the connected homotopy covers of $H(d, 3)$ corresponding to
`hammingThreeCoverSubgroup hd k` (`1 ≤ k`) are pairwise non-isomorphic. -/
theorem not_iso_hammingThreeCover_of_ne {d : ℕ} (hd : 1 ≤ d) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hne : k₁ ≠ k₂) :
    IsEmpty
      (homotopyCoverQuotient (uniformHammingGraph d 3) (origin d)
          (hammingThreeCoverSubgroup hd k₁) ≃g
        homotopyCoverQuotient (uniformHammingGraph d 3) (origin d)
          (hammingThreeCoverSubgroup hd k₂)) := by
  refine ⟨fun e ↦ hne ?_⟩
  have hcard : 3 ^ d * k₁ = 3 ^ d * k₂ := by
    rw [← card_hammingThreeCover_vert hd hk₁, ← card_hammingThreeCover_vert hd hk₂]
    exact Nat.card_congr e.toEquiv
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hcard

/-- For `4 ≤ q`, every vertex `v` of $H(d, q)$ lifts to exactly `2 ^ d` vertices in the
universal homotopy cover. -/
theorem card_universalHomotopyCover_fiber_hammingGeFour (d q : ℕ) [NeZero q] (hq : 4 ≤ q)
    (v : Fin d → Fin q) :
    Nat.card {u : UniversalHomotopyCoverVert (uniformHammingGraph d q) (origin d) //
      universalHomotopyCoverProj (uniformHammingGraph d q) (origin d) u = v} = 2 ^ d := by
  let e := (universalHomotopyCoverFiberEquiv (origin d)
      (connected_uniformHammingGraph d (by omega : 0 < q)) v).trans
    ((timesFundamentalGroupHammingGeFourMulEquiv d q hq).toEquiv.trans
      (Equiv.piCongrRight fun _ ↦ Multiplicative.toAdd))
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]

/-- For `4 ≤ q`, the universal homotopy cover of $H(d, q)$ is finite. -/
theorem finite_universalHomotopyCover_hammingGeFour (d q : ℕ) [NeZero q] (hq : 4 ≤ q) :
    Finite (UniversalHomotopyCoverVert (uniformHammingGraph d q) (origin d)) := by
  let e := (universalHomotopyCoverVertEquiv (origin d)
      (connected_uniformHammingGraph d (by omega : 0 < q))).trans
    (Equiv.prodCongr (Equiv.refl _)
      ((timesFundamentalGroupHammingGeFourMulEquiv d q hq).toEquiv.trans
        (Equiv.piCongrRight fun _ ↦ Multiplicative.toAdd)))
  exact Finite.of_equiv _ e.symm

/-- For `4 ≤ q`, the universal homotopy cover of $H(d, q)$ has exact vertex cardinality
`q ^ d * 2 ^ d`. -/
theorem card_universalHomotopyCover_hammingGeFour (d q : ℕ) [NeZero q] (hq : 4 ≤ q) :
    Nat.card (UniversalHomotopyCoverVert (uniformHammingGraph d q) (origin d)) =
      q ^ d * 2 ^ d := by
  let e := (universalHomotopyCoverVertEquiv (origin d)
      (connected_uniformHammingGraph d (by omega : 0 < q))).trans
    (Equiv.prodCongr (Equiv.refl _)
      ((timesFundamentalGroupHammingGeFourMulEquiv d q hq).toEquiv.trans
        (Equiv.piCongrRight fun _ ↦ Multiplicative.toAdd)))
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card 2]

end UniversalCoverConsequences

end Papers.arxiv_2308_02938
