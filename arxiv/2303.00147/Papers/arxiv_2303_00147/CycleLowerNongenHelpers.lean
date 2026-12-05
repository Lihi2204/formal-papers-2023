module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.ConvexGeometry
public import Papers.arxiv_2303_00147.PathRadial
public import Papers.arxiv_2303_00147.PathLower
public import Papers.arxiv_2303_00147.BridgeGeometry
public import Papers.arxiv_2303_00147.CycleLowerVisible

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric and Combinatorial Building Blocks for `lem:nongen` (Section 4.2)

Provides the reusable building blocks for David Eppstein's non-general-position Hamiltonian path
lower bound (`lem:nongen`):

* `two_pow_le_choose_add`: elementary binomial lower bound `2^b ≤ Nat.choose (a + b) b`.
* `mem_segment_of_orient2D_zero_of_cutFunc_between`: bridge segment membership from `cutFunc`.
* `bridge_step_glue_left`: strict bridge-height drop and line-path gluing onto any bridge start.
* `exists_exp_hamPaths_to_hullVertex_of_oneSide`: exponential path factory from extreme bridge
  endpoints to any hull vertex `q` of a `2x`-point one-sided configuration (`x ≥ 4`).
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 3. Combinatorial and Geometric Building Blocks for `lem:nongen` -/

/-- Simple binomial lower bound: `2 ^ b ≤ Nat.choose (a + b) b` whenever `b ≤ a`. -/
theorem two_pow_le_choose_add {a b : ℕ} (hba : b ≤ a) : 2 ^ b ≤ Nat.choose (a + b) b := by
  have h2b : 2 ^ b ≤ Nat.choose (2 * b) b := by
    induction b with
    | zero => simp
    | succ k ih =>
        have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h1, Nat.choose_succ_succ, pow_succ']
        have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
          have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
          rw [show 2 * k + 1 - k = k + 1 by omega] at this
          exact this
        rw [hsym]
        have hmono : Nat.choose (2 * k) k ≤ Nat.choose (2 * k + 1) k :=
          Nat.choose_le_choose k (by omega)
        omega
  exact h2b.trans (Nat.choose_le_choose b (by omega))

/-- Any point `v` on the line `a_far → b_far` whose `cutFunc` lies between `cutFunc a_far` and
`cutFunc b_far` belongs to `segment ℝ a_far b_far`. -/
theorem mem_segment_of_orient2D_zero_of_cutFunc_between
    {p b a_far b_far v : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hcut_lt : cutFunc p b p s a_far < cutFunc p b p s b_far)
    (hor0 : orient2D a_far b_far v = 0)
    (hle1 : cutFunc p b p s a_far ≤ cutFunc p b p s v)
    (hle2 : cutFunc p b p s v ≤ cutFunc p b p s b_far) :
    v ∈ segment ℝ a_far b_far := by
  have hab : a_far ≠ b_far := fun h ↦ by rw [h] at hcut_lt; exact lt_irrefl _ hcut_lt
  have hden : 0 < cutFunc p b p s b_far - cutFunc p b p s a_far := by linarith
  let t : ℝ := (cutFunc p b p s v - cutFunc p b p s a_far) /
    (cutFunc p b p s b_far - cutFunc p b p s a_far)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
  let w := (1 - t) • a_far + t • b_far
  have hw_or : orient2D a_far b_far w = 0 := by
    rw [orient2D_combo a_far b_far a_far b_far (by ring), orient2D_self_outer,
      orient2D_self_right]; ring
  have hw_cut : cutFunc p b p s w = cutFunc p b p s v := by
    rw [cutFunc_combo p b p s a_far b_far (by ring)]
    dsimp only [t]; field_simp [hden.ne']; ring
  have hproj_cut : ∀ z : EuclideanSpace ℝ (Fin 2), orient2D a_far b_far z = 0 →
      (cutFunc p b p s b_far - cutFunc p b p s a_far) *
        (lineProj a_far b_far z - lineProj a_far b_far a_far) =
      ((b_far 0 - a_far 0) ^ 2 + (b_far 1 - a_far 1) ^ 2) *
        (cutFunc p b p s z - cutFunc p b p s a_far) := by
    intro z hz0
    have hcz : cutFunc p b p s z - cutFunc p b p s a_far =
        ((b 0 - p 0) - s * (-(b 1 - p 1))) * (z 0 - a_far 0) +
        ((b 1 - p 1) - s * (b 0 - p 0)) * (z 1 - a_far 1) := by
      simp only [cutFunc_eq, lineProj_eq, orient2D_eq]; ring
    have hcab : cutFunc p b p s b_far - cutFunc p b p s a_far =
        ((b 0 - p 0) - s * (-(b 1 - p 1))) * (b_far 0 - a_far 0) +
        ((b 1 - p 1) - s * (b 0 - p 0)) * (b_far 1 - a_far 1) := by
      simp only [cutFunc_eq, lineProj_eq, orient2D_eq]; ring
    rw [hcz, hcab, lineProj_eq, lineProj_eq]; rw [orient2D_eq] at hz0
    linear_combination
      (((b 0 - p 0) + s * (b 1 - p 1)) * (b_far 1 - a_far 1) -
        ((b 1 - p 1) - s * (b 0 - p 0)) * (b_far 0 - a_far 0)) * hz0
  have h1 := hproj_cut w hw_or
  have h2 := hproj_cut v hor0
  rw [hw_cut] at h1
  have hpeq : lineProj a_far b_far w = lineProj a_far b_far v := by nlinarith
  exact eq_of_orient2D_zero_of_lineProj_eq hab hw_or hor0 hpeq

/-- **Bridge-Edge Gluing Step** (used in `lem:nongen` Step 0 and Case 2):
Removing the collinear bridge subset `E_A = {u ∈ A' | orient2D a_far b_far u = 0}` strictly lowers
the bridge height, puts `E_A` strictly in the half-plane `0 < orient2D a'_far b'_far`,
and yields a fixed line-path `ord_A` on `E_A` (`a_far → ... → a_near`) that bridges onto EVERY
Hamiltonian path `l_Y` of `insert p ((A' \ E_A) ∪ B')` starting on the new bridge line. -/
theorem bridge_step_glue_left {p b : EuclideanSpace ℝ (Fin 2)} (hpb : p ≠ b) (s : ℝ)
    {A' B' : Finset (EuclideanSpace ℝ (Fin 2))}
    (hAy : ∀ u ∈ A', 0 < orient2D p b u) (hBy : ∀ v ∈ B', 0 < orient2D p b v)
    (hAc : ∀ u ∈ A', cutFunc p b p s u < 0) (hBc : ∀ v ∈ B', 0 < cutFunc p b p s v)
    {a_far a_near b_far : EuclideanSpace ℝ (Fin 2)}
    (hafA : a_far ∈ A') (hanA : a_near ∈ A') (hbfB : b_far ∈ B')
    (han0 : orient2D a_far b_far a_near = 0)
    (hsupp : ∀ w ∈ insert p (A' ∪ B'), orient2D a_far b_far w ≤ 0)
    (hEA_range : ∀ u ∈ A', orient2D a_far b_far u = 0 →
      cutFunc p b p s a_far ≤ cutFunc p b p s u ∧ cutFunc p b p s u ≤ cutFunc p b p s a_near)
    (hmax : ∀ u ∈ A', ∀ v ∈ B', bridgeHeight p b s u v ≤ bridgeHeight p b s a_far b_far)
    {a'_far b'_far : EuclideanSpace ℝ (Fin 2)}
    (haf' : a'_far ∈ A' \ A'.filter (fun u ↦ orient2D a_far b_far u = 0))
    (hbf' : b'_far ∈ B')
    (hsupp' : ∀ w ∈ insert p ((A' \ A'.filter (fun u ↦ orient2D a_far b_far u = 0)) ∪ B'),
      orient2D a'_far b'_far w ≤ 0) :
    let E_A := A'.filter (fun u ↦ orient2D a_far b_far u = 0)
    let A'' := A' \ E_A
    (∀ w ∈ E_A, 0 < orient2D a'_far b'_far w) ∧
    ∃ ord_A : List (EuclideanSpace ℝ (Fin 2)),
      ord_A.Nodup ∧ (∀ x, x ∈ ord_A ↔ x ∈ E_A) ∧
      ord_A.head? = some a_far ∧ ord_A.getLast? = some a_near ∧
      ∀ l_Y : List (EuclideanSpace ℝ (Fin 2)),
        IsHamiltonianPathSeq (insert p (A'' ∪ B')) l_Y →
        (∃ v' ∈ A'' ∪ B', l_Y.head? = some v' ∧ orient2D a'_far b'_far v' = 0) →
        IsHamiltonianPathSeq (insert p (A' ∪ B')) (ord_A ++ l_Y) := by
  classical
  intro E_A A''
  have hD : 0 < (b 0 - p 0) ^ 2 + (b 1 - p 1) ^ 2 := by
    by_contra h0; push Not at h0
    exact hpb (eq_of_coord_eq (by nlinarith [sq_nonneg (b 0 - p 0), sq_nonneg (b 1 - p 1)])
      (by nlinarith [sq_nonneg (b 0 - p 0), sq_nonneg (b 1 - p 1)])).symm
  have haf'_A : a'_far ∈ A' := (Finset.mem_sdiff.mp haf').1
  have haf'_not0 : orient2D a_far b_far a'_far ≠ 0 := fun h0 ↦
    (Finset.mem_sdiff.mp haf').2 (Finset.mem_filter.mpr ⟨haf'_A, h0⟩)
  have haf'_lt : orient2D a_far b_far a'_far < 0 :=
    lt_of_le_of_ne (hsupp a'_far (Finset.mem_insert_of_mem (Finset.mem_union_left _ haf'_A)))
      haf'_not0
  -- Strict bridge-height drop: `bridgeHeight a'_far b'_far < bridgeHeight a_far b_far`!
  have hdrop : bridgeHeight p b s a'_far b'_far < bridgeHeight p b s a_far b_far := by
    have hle := hmax a'_far haf'_A b'_far hbf'
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hcr := bridgeCross_props (hAc a'_far haf'_A) (hBc b'_far hbf')
    have hid := orient2D_bridgeCross_eq (hAc a'_far haf'_A) (hBc b'_far hbf')
      (hAc a_far hafA) (hBc b_far hbfB)
    rw [heq, sub_self, mul_zero] at hid
    have hcr0 : orient2D a_far b_far (bridgeCross p b s a'_far b'_far) = 0 :=
      (mul_eq_zero.mp hid).resolve_left hD.ne'
    obtain ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩ := hcr.1
    rw [← hcomb, orient2D_combo a_far b_far a'_far b'_far hsum] at hcr0
    have hbf'_le : orient2D a_far b_far b'_far ≤ 0 :=
      hsupp b'_far (Finset.mem_insert_of_mem (Finset.mem_union_right _ hbf'))
    nlinarith
  -- Every `w ∈ E_A` has `bridgeHeight w b_far = bridgeHeight a_far b_far`, hence `0 < orient2D
  -- a'_far b'_far w`!
  have hEA_pos : ∀ w ∈ E_A, 0 < orient2D a'_far b'_far w := by
    intro w hw
    obtain ⟨hwA, hw0⟩ := Finset.mem_filter.mp hw
    have hhw : bridgeHeight p b s w b_far = bridgeHeight p b s a_far b_far := by
      have hid := bridgeHeight_sub_left (hAc a_far hafA) (hBc b_far hbfB) (hAc w hwA)
      rw [hw0, mul_zero] at hid
      have hden : (cutFunc p b p s b_far - cutFunc p b p s w) *
          (cutFunc p b p s b_far - cutFunc p b p s a_far) ≠ 0 :=
        mul_ne_zero (by linarith [hBc b_far hbfB, hAc w hwA])
          (by linarith [hBc b_far hbfB, hAc a_far hafA])
      linarith [(mul_eq_zero.mp hid).resolve_left hden]
    have hcr := bridgeCross_props (hAc w hwA) (hBc b_far hbfB)
    have hid := orient2D_bridgeCross_eq (hAc w hwA) (hBc b_far hbfB)
      (hAc a'_far haf'_A) (hBc b'_far hbf')
    rw [hhw] at hid
    have hden' : 0 < cutFunc p b p s b'_far - cutFunc p b p s a'_far := by
      linarith [hAc a'_far haf'_A, hBc b'_far hbf']
    have hcr_pos : 0 < orient2D a'_far b'_far (bridgeCross p b s w b_far) := by nlinarith
    obtain ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩ := hcr.1
    rw [← hcomb, orient2D_combo a'_far b'_far w b_far hsum] at hcr_pos
    have hbf_le : orient2D a'_far b'_far b_far ≤ 0 :=
      hsupp' b_far (Finset.mem_insert_of_mem (Finset.mem_union_right _ hbfB))
    nlinarith
  -- Sort `E_A` along `a_far → b_far`!
  have haf_bf : a_far ≠ b_far := fun h ↦ by linarith [hAc a_far hafA, h ▸ hBc b_far hbfB]
  obtain ⟨ord_A, hord_nd, hord_mem, hord_sort⟩ := exists_strictly_sorted_line_order haf_bf
    (fun x hx ↦ (Finset.mem_filter.mp hx).2)
  have hord_toFinset : ord_A.toFinset = E_A := by ext x; rw [List.mem_toFinset, hord_mem]
  have hord_len : ord_A.length = E_A.card := by
    rw [← List.toFinset_card_of_nodup hord_nd, hord_toFinset]
  have hEA_ne : E_A.Nonempty :=
    ⟨a_far, Finset.mem_filter.mpr ⟨hafA, orient2D_self_outer a_far b_far⟩⟩
  have hord_ne : ord_A ≠ [] := fun h ↦ by
    have := congrArg List.length h; rw [hord_len] at this
    exact (Finset.card_pos.mpr hEA_ne).ne' this
  -- Along `a_far → b_far`, `lineProj` is positively proportional to `cutFunc`.
  have hproj_cut : ∀ w : EuclideanSpace ℝ (Fin 2), orient2D a_far b_far w = 0 →
      (cutFunc p b p s b_far - cutFunc p b p s a_far) *
        (lineProj a_far b_far w - lineProj a_far b_far a_far) =
      ((b_far 0 - a_far 0) ^ 2 + (b_far 1 - a_far 1) ^ 2) *
        (cutFunc p b p s w - cutFunc p b p s a_far) := by
    intro w hw0
    have hcw : cutFunc p b p s w - cutFunc p b p s a_far =
        ((b 0 - p 0) - s * (-(b 1 - p 1))) * (w 0 - a_far 0) +
        ((b 1 - p 1) - s * (b 0 - p 0)) * (w 1 - a_far 1) := by
      simp only [cutFunc_eq, lineProj_eq, orient2D_eq]; ring
    have hcab : cutFunc p b p s b_far - cutFunc p b p s a_far =
        ((b 0 - p 0) - s * (-(b 1 - p 1))) * (b_far 0 - a_far 0) +
        ((b 1 - p 1) - s * (b 0 - p 0)) * (b_far 1 - a_far 1) := by
      simp only [cutFunc_eq, lineProj_eq, orient2D_eq]; ring
    rw [hcw, hcab, lineProj_eq, lineProj_eq]; rw [orient2D_eq] at hw0
    linear_combination
      (((b 0 - p 0) + s * (b 1 - p 1)) * (b_far 1 - a_far 1) -
        ((b 1 - p 1) - s * (b 0 - p 0)) * (b_far 0 - a_far 0)) * hw0
  have hDab : 0 < (b_far 0 - a_far 0) ^ 2 + (b_far 1 - a_far 1) ^ 2 := by
    by_contra h0; push Not at h0
    exact haf_bf (eq_of_coord_eq
      (by nlinarith [sq_nonneg (b_far 0 - a_far 0), sq_nonneg (b_far 1 - a_far 1)])
      (by nlinarith [sq_nonneg (b_far 0 - a_far 0), sq_nonneg (b_far 1 - a_far 1)])).symm
  have hcab_pos : 0 < cutFunc p b p s b_far - cutFunc p b p s a_far := by
    linarith [hAc a_far hafA, hBc b_far hbfB]
  have hord_head : ord_A.head? = some a_far := by
    rw [List.head?_eq_some_head hord_ne, Option.some.injEq, List.head_eq_getElem]
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem
      ((hord_mem a_far).mpr (Finset.mem_filter.mpr ⟨hafA, orient2D_self_outer a_far b_far⟩))
    by_cases hi0 : i = 0
    · subst hi0; exact hi_eq
    · exfalso
      have hlt := hord_sort 0 i (by omega) hi (by omega)
      rw [hi_eq] at hlt
      have hm0 := Finset.mem_filter.mp ((hord_mem _).mp (List.getElem_mem (n := 0) (by omega)))
      have hpc := hproj_cut (ord_A[0]'(by omega)) hm0.2
      have hmin := (hEA_range _ hm0.1 hm0.2).1
      nlinarith
  have hord_last : ord_A.getLast? = some a_near := by
    rw [List.getLast?_eq_some_getLast hord_ne, Option.some.injEq, List.getLast_eq_getElem]
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem
      ((hord_mem a_near).mpr (Finset.mem_filter.mpr ⟨hanA, han0⟩))
    by_cases hil : i = ord_A.length - 1
    · subst hil; exact hi_eq
    · exfalso
      have hlt := hord_sort i (ord_A.length - 1) hi (by omega) (by omega)
      rw [hi_eq] at hlt
      have hml := Finset.mem_filter.mp
        ((hord_mem _).mp (List.getElem_mem (n := ord_A.length - 1) (by omega)))
      have hpc1 := hproj_cut a_near han0
      have hpc2 := hproj_cut (ord_A[ord_A.length - 1]'(by omega)) hml.2
      have hmax_a := (hEA_range _ hml.1 hml.2).2
      nlinarith
  refine ⟨hEA_pos, ord_A, hord_nd, hord_mem, hord_head, hord_last, ?_⟩
  intro l_Y hl_Y ⟨v', hv'AB, hl_Y_head, hv'0⟩
  have hord_nc : IsNoncrossingPathSeq E_A ord_A := by
    rw [← hord_toFinset]
    exact isNoncrossingPathSeq_of_line_order haf_bf
      (fun x hx ↦ (Finset.mem_filter.mp ((hord_mem x).mp hx)).2) hord_sort
  let Y := insert p (A'' ∪ B')
  have hch_EA_pos : ∀ z ∈ convexHull ℝ (E_A : Set (EuclideanSpace ℝ (Fin 2))),
      0 < orient2D a'_far b'_far z :=
    convexHull_min (t := {z | 0 < orient2D a'_far b'_far z})
      (fun x hx ↦ hEA_pos x (Finset.mem_coe.mp hx))
      (fun x hx y hy t₁ t₂ ht₁ ht₂ hsum ↦ by
        change 0 < orient2D a'_far b'_far (t₁ • x + t₂ • y)
        rw [orient2D_combo a'_far b'_far x y hsum]
        have hx' : 0 < orient2D a'_far b'_far x := hx
        have hy' : 0 < orient2D a'_far b'_far y := hy
        rcases eq_or_lt_of_le ht₁ with rfl | ht1p <;> nlinarith)
  have hch_Y_le : ∀ z ∈ convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin 2))),
      orient2D a'_far b'_far z ≤ 0 :=
    convexHull_min (fun x hx ↦ hsupp' x (Finset.mem_coe.mp hx))
      (convex_orient2D_nonpos a'_far b'_far)
  have hdisj_ch : Disjoint (convexHull ℝ (E_A : Set (EuclideanSpace ℝ (Fin 2))))
      (convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin 2)))) :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ by linarith [hch_EA_pos z hz1, hch_Y_le z hz2]
  have hseg1 : segment ℝ a_near v' ∩ convexHull ℝ (E_A : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {a_near} := by
    intro z ⟨⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩, hz1⟩
    rw [← hcomb] at hz1 ⊢
    have hv'_R : v' ∈ insert p (A' ∪ B') := by
      rcases Finset.mem_union.mp hv'AB with h | h
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
    have hch_EA_or0 : orient2D a_far b_far (t₁ • a_near + t₂ • v') = 0 := by
      have h1 : orient2D a_far b_far (t₁ • a_near + t₂ • v') ≤ 0 :=
        convexHull_min (fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.le)
          (convex_orient2D_nonpos a_far b_far) hz1
      have h2 : 0 ≤ orient2D a_far b_far (t₁ • a_near + t₂ • v') :=
        convexHull_min (fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.ge)
          (convex_orient2D_nonneg a_far b_far) hz1
      exact le_antisymm h1 h2
    have hch_EA_cut : cutFunc p b p s (t₁ • a_near + t₂ • v') ≤ cutFunc p b p s a_near :=
      convexHull_min (t := {z | cutFunc p b p s z ≤ cutFunc p b p s a_near})
        (fun x hx ↦ by
          obtain ⟨hxA, hx0⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
          exact (hEA_range x hxA hx0).2)
        (fun x hx y hy a₁ a₂ ha₁ ha₂ hs ↦ by
          change cutFunc p b p s (a₁ • x + a₂ • y) ≤ cutFunc p b p s a_near
          rw [cutFunc_combo p b p s x y hs]
          have hx' : cutFunc p b p s x ≤ cutFunc p b p s a_near := hx
          have hy' : cutFunc p b p s y ≤ cutFunc p b p s a_near := hy
          calc a₁ * cutFunc p b p s x + a₂ * cutFunc p b p s y
              ≤ a₁ * cutFunc p b p s a_near + a₂ * cutFunc p b p s a_near :=
                add_le_add (mul_le_mul_of_nonneg_left hx' ha₁) (mul_le_mul_of_nonneg_left hy' ha₂)
            _ = (a₁ + a₂) * cutFunc p b p s a_near := by ring
            _ = cutFunc p b p s a_near := by rw [hs, one_mul]) hz1
    have ht2_zero : t₂ = 0 := by
      by_contra ht2_ne
      have ht2_pos : 0 < t₂ := lt_of_le_of_ne ht₂ (Ne.symm ht2_ne)
      rcases lt_or_eq_of_le (hsupp v' hv'_R) with hv'_lt | hv'_0
      · rw [orient2D_combo a_far b_far a_near v' hsum, han0] at hch_EA_or0; nlinarith
      · have hv'_B : v' ∈ B' := by
          rcases Finset.mem_union.mp hv'AB with h | h
          · exact False.elim ((Finset.mem_sdiff.mp h).2
              (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h).1, hv'_0⟩))
          · exact h
        have hlt_c : cutFunc p b p s a_near < cutFunc p b p s v' := by
          linarith [hAc a_near hanA, hBc v' hv'_B]
        rw [cutFunc_combo p b p s a_near v' hsum] at hch_EA_cut
        have : t₁ * cutFunc p b p s a_near + t₂ * cutFunc p b p s a_near =
            cutFunc p b p s a_near := by linear_combination cutFunc p b p s a_near * hsum
        nlinarith
    have ht1_one : t₁ = 1 := by linarith
    simp [ht1_one, ht2_zero]
  have hseg2 : segment ℝ a_near v' ∩ convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {v'} := by
    intro z ⟨⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩, hz2⟩
    rw [← hcomb] at hz2 ⊢
    have hle := hch_Y_le _ hz2
    rw [orient2D_combo a'_far b'_far a_near v' hsum, hv'0] at hle
    have han_pos : 0 < orient2D a'_far b'_far a_near :=
      hEA_pos a_near (Finset.mem_filter.mpr ⟨hanA, han0⟩)
    have ht1_zero : t₁ = 0 := by nlinarith
    have ht2_one : t₂ = 1 := by linarith
    simp [ht1_zero, ht2_one]
  have hnc := isNoncrossingPathSeq_append_bridge hord_nc (isHamiltonianPathSeq_iff.mp hl_Y).2.1
    hord_last hl_Y_head hdisj_ch hseg1 hseg2
  have hunion : E_A ∪ Y = insert p (A' ∪ B') := by
    ext x; simp only [E_A, Y, A'', Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff,
      Finset.mem_filter]
    constructor
    · rintro (⟨hxA, _⟩ | rfl | ⟨hxA, _⟩ | hxB)
      · exact Or.inr (Or.inl hxA)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hxA)
      · exact Or.inr (Or.inr hxB)
    · rintro (rfl | hxA | hxB)
      · exact Or.inr (Or.inl rfl)
      · by_cases h0 : orient2D a_far b_far x = 0
        · exact Or.inl ⟨hxA, h0⟩
        · exact Or.inr (Or.inr (Or.inl ⟨hxA, fun h ↦ h0 h.2⟩))
      · exact Or.inr (Or.inr (Or.inr hxB))
  have hdisj_set : Disjoint E_A Y := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    Set.disjoint_left.mp hdisj_ch (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx1))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx2))
  rw [hunion] at hnc
  refine isHamiltonianPathSeq_iff.mpr ⟨by simp [hord_ne], hnc, ?_⟩
  rw [List.length_append, hord_len, (isHamiltonianPathSeq_iff.mp hl_Y).2.2,
    ← Finset.card_union_of_disjoint hdisj_set, hunion]

/-- Helper for `lem:nongen` Case 3b: given `ord` (`4 ≤ ord.length`) on line `a → b`, `U` strictly
above `a → b` with `U.card = ord.length`, `q ∈ U ∩ hullVertices (ord.toFinset ∪ U)`, and
`(U.filter (0 ≤ orient2D ord[0] q ·)).card ≤ (ord.length + 1) / 2`, there exist at least
`Real.exp ((Real.log 2 / 6) * ord.length)` Hamiltonian paths starting at `ord[ord.length - 1]`
and ending at `q`. -/
private lemma exists_exp_hamPaths_from_right_to_q
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    {ord : List (EuclideanSpace ℝ (Fin 2))} (hord4 : 4 ≤ ord.length)
    (hord_line : ∀ x ∈ ord, orient2D a b x = 0)
    (hord_sort : ∀ (i j : ℕ) (hi : i < ord.length) (hj : j < ord.length),
      i < j → lineProj a b ord[i] < lineProj a b ord[j])
    {U : Finset (EuclideanSpace ℝ (Fin 2))} (hU : ∀ u ∈ U, 0 < orient2D a b u)
    (hU_card : U.card = ord.length)
    {q : EuclideanSpace ℝ (Fin 2)} (hqU : q ∈ U)
    (hq_hv : q ∈ hullVertices (ord.toFinset ∪ U))
    (hwedge : (U.filter (fun u ↦ (0 : ℝ) ≤ orient2D (ord[0]'(by omega)) q u)).card ≤
      (ord.length + 1) / 2) :
    ∃ L : Finset (List (EuclideanSpace ℝ (Fin 2))),
      Real.exp ((Real.log 2 / 6) * (ord.length : ℝ)) ≤ (L.card : ℝ) ∧
      ∀ l ∈ L, IsHamiltonianPathSeq (ord.toFinset ∪ U) l ∧
        l.head? = some (ord[ord.length - 1]'(by omega)) ∧ l.getLast? = some q := by
  classical
  let x := ord.length
  let n₀ := (x + 1) / 2
  let m_free := x - n₀
  have hm_ge : x / 2 ≤ m_free := by omega
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- Helper converting a `σ_rest` into a reversed path from `ord[x - 1]` to `q`.
  have hrealize : ∀ σ_rest : List Bool, IsZeroOneZeroAvoiding σ_rest →
      σ_rest.head? = some true → σ_rest.getLast? = some true →
      σ_rest.count true = x - 1 → σ_rest.count false = m_free →
      ∃ l : List (EuclideanSpace ℝ (Fin 2)),
        IsHamiltonianPathSeq (ord.toFinset ∪ U) l ∧
        l.head? = some (ord[x - 1]'(by omega)) ∧ l.getLast? = some q ∧
        (l.reverse).map (fun z ↦ decide (z ∈ ord)) =
          List.replicate n₀ false ++ (true :: σ_rest) := by
    intro σ_rest hav hhead hlast ht hf
    obtain ⟨l₀, hl₀_ham, hl₀_head, hl₀_map, hl₀_filt⟩ :=
      exists_hamPath_of_zeroOneZeroAvoiding_start_q hab (by omega) hord_line hord_sort hU hqU
        hq_hv hwedge (by omega) hav hhead ht (by omega)
    have hne₀ : l₀ ≠ [] := (isHamiltonianPathSeq_iff.mp hl₀_ham).1
    have hl₀_last : l₀.getLast? = some (ord[x - 1]'(by omega)) := by
      have hlast_t : (l₀.map (fun z ↦ decide (z ∈ ord))).getLast? = some true := by
        rw [hl₀_map]
        have hσ_ne : σ_rest ≠ [] := by intro h; simp [h] at hhead
        rw [List.getLast?_append_of_ne_nil _ (by simp)]
        cases hσ_eq : σ_rest with
        | nil => exact False.elim (hσ_ne hσ_eq)
        | cons a t => simpa [hσ_eq] using hlast
      have h2 := List.getLast?_eq_some_getLast (mt List.map_eq_nil_iff.mp hne₀ :
        l₀.map (fun z ↦ decide (z ∈ ord)) ≠ [])
      rw [hlast_t, Option.some.injEq, List.getLast_map] at h2
      have hlast_in : l₀.getLast hne₀ ∈ ord := of_decide_eq_true h2.symm
      have hfl : (l₀.filter (fun z ↦ decide (z ∈ ord))).getLast? = some (l₀.getLast hne₀) := by
        have hsp := List.dropLast_append_getLast hne₀
        conv_lhs => rw [← hsp, List.filter_append]
        simp [decide_eq_true hlast_in]
      rw [hl₀_filt, List.getLast?_eq_some_getLast (by intro h; simp [h] at hord4),
        List.getLast_eq_getElem, Option.some.injEq] at hfl
      rw [List.getLast?_eq_some_getLast hne₀, Option.some.injEq, hfl]
    refine ⟨l₀.reverse, isHamiltonianPathSeq_iff.mpr
      ⟨by simp [hne₀], (isHamiltonianPathSeq_iff.mp hl₀_ham).2.1.reverse,
        by simp [(isHamiltonianPathSeq_iff.mp hl₀_ham).2.2]⟩,
      by rw [List.head?_reverse, hl₀_last], by rw [List.getLast?_reverse, hl₀_head],
      by rw [List.reverse_reverse, hl₀_map]⟩
  by_cases hx4 : x = 4
  · -- Explicit 2 strings for `x = 4` (`n₀ = 2, m_free = 2, x - 1 = 3`):
    let σ₁ : List Bool := [true, true] ++ List.replicate m_free false ++ [true]
    let σ₂ : List Bool := [true] ++ List.replicate m_free false ++ [true, true]
    have hav1 : IsZeroOneZeroAvoiding σ₁ := by
      have h1 : IsZeroOneZeroAvoiding (List.replicate m_free false) := by
        rw [isZeroOneZeroAvoiding_iff]; intro i hi ⟨_, hm, _⟩
        rw [List.getElem_replicate] at hm; simp at hm
      have h2 := isZeroOneZeroAvoiding_cons_true (isZeroOneZeroAvoiding_cons_true
        (isZeroOneZeroAvoiding_append_true h1))
      simpa [σ₁] using h2
    have hav2 : IsZeroOneZeroAvoiding σ₂ := by
      have h1 : IsZeroOneZeroAvoiding (List.replicate m_free false) := by
        rw [isZeroOneZeroAvoiding_iff]; intro i hi ⟨_, hm, _⟩
        rw [List.getElem_replicate] at hm; simp at hm
      have h2 := isZeroOneZeroAvoiding_cons_true
        (isZeroOneZeroAvoiding_append_true (isZeroOneZeroAvoiding_append_true h1))
      simpa [σ₂, List.append_assoc] using h2
    have hft : (false == true) = false := rfl
    obtain ⟨l₁, h1_ham, h1_hd, h1_lt, h1_mp⟩ := hrealize σ₁ hav1 (by rfl)
      (by dsimp only [σ₁]; rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl)
      (by simp [σ₁, List.count_append, List.count_replicate, hft, hx4])
      (by simp [σ₁, List.count_append])
    obtain ⟨l₂, h2_ham, h2_hd, h2_lt, h2_mp⟩ := hrealize σ₂ hav2 (by rfl)
      (by dsimp only [σ₂]; rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl)
      (by simp [σ₂, List.count_append, List.count_replicate, hft, hx4])
      (by simp [σ₂, List.count_append])
    have hl12_ne : l₁ ≠ l₂ := fun heq ↦ by
      have hmp : σ₁ = σ₂ := by
        have h := congrArg (fun l : List _ ↦ l.reverse.map (fun z ↦ decide (z ∈ ord))) heq
        rw [h1_mp, h2_mp] at h
        exact (List.cons.inj (List.append_cancel_left h)).2
      have hidx := congrArg (fun l : List Bool ↦ l[1]?) hmp
      have hm_eq : m_free = 2 := by omega
      simp [σ₁, σ₂, hm_eq] at hidx
    refine ⟨{l₁, l₂}, ?_, ?_⟩
    · rw [Finset.card_pair hl12_ne]
      have hexp : Real.exp ((Real.log 2 / 6) * (x : ℝ)) ≤ Real.exp (Real.log 2) :=
        Real.exp_le_exp.mpr (by rw [hx4]; norm_num; linarith)
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
      exact_mod_cast hexp
    · intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact ⟨h1_ham, h1_hd, h1_lt⟩
      · exact ⟨h2_ham, h2_hd, h2_lt⟩
  · -- General `x ≥ 5`: use `weakComps ((x - 3) / 2) m_free`!
    have hx5 : 5 ≤ x := by omega
    let g := (x - 3) / 2
    obtain ⟨gs, hgs_len, hgs2, hgs_sum⟩ := exists_pair_groups (show 2 ≤ x - 3 by omega)
    have hex_cs : ∀ cs ∈ weakComps g m_free,
        ∃ l : List (EuclideanSpace ℝ (Fin 2)),
          IsHamiltonianPathSeq (ord.toFinset ∪ U) l ∧
          l.head? = some (ord[x - 1]'(by omega)) ∧ l.getLast? = some q ∧
          (l.reverse).map (fun z ↦ decide (z ∈ ord)) =
            List.replicate n₀ false ++ (true :: true :: (interleaveZeroBlocks gs cs ++ [true]))
              := by
      intro cs hcs
      obtain ⟨hcs_len, hcs_sum⟩ := mem_weakComps_spec hcs
      have hlen' : cs.length = gs.length + 1 := by omega
      obtain ⟨ht, hf⟩ := interleaveZeroBlocks_counts gs cs hlen'
      let σ_rest := true :: (interleaveZeroBlocks gs cs ++ [true])
      have hav : IsZeroOneZeroAvoiding σ_rest := isZeroOneZeroAvoiding_cons_true
        (isZeroOneZeroAvoiding_append_true
          (isZeroOneZeroAvoiding_interleaveZeroBlocks gs cs hgs2 hlen'))
      have hlast_t : σ_rest.getLast? = some true := by
        have : σ_rest = (true :: interleaveZeroBlocks gs cs) ++ [true] := rfl
        rw [this, List.getLast?_append_of_ne_nil _ (by simp)]; rfl
      exact hrealize σ_rest hav rfl hlast_t
        (by simp [σ_rest, List.count_append, ht]; omega)
        (by simp [σ_rest, List.count_append, hf, hcs_sum])
    let f : List ℕ → List (EuclideanSpace ℝ (Fin 2)) := fun cs ↦
      if h : cs ∈ weakComps g m_free then (hex_cs cs h).choose else []
    refine ⟨(weakComps g m_free).image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn]
      · rw [card_weakComps]
        have hch : 2 ^ g ≤ Nat.choose (m_free + g) g := two_pow_le_choose_add (by omega)
        have hpow_le : Real.exp ((Real.log 2 / 6) * (x : ℝ)) ≤ ((2 ^ g : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
          refine Real.exp_le_exp.mpr ?_
          have h6g : (x : ℝ) ≤ 6 * (g : ℝ) := by
            have : x ≤ 6 * g := by omega
            exact_mod_cast this
          nlinarith
        exact hpow_le.trans (by exact_mod_cast hch)
      · intro cs₁ h1 cs₂ h2 heq
        have h1' : cs₁ ∈ weakComps g m_free := Finset.mem_coe.mp h1
        have h2' : cs₂ ∈ weakComps g m_free := Finset.mem_coe.mp h2
        simp only [f, h1', h2', ↓reduceDIte] at heq
        have hmp := congrArg (fun l : List _ ↦ l.reverse.map (fun z ↦ decide (z ∈ ord))) heq
        rw [(hex_cs cs₁ h1').choose_spec.2.2.2, (hex_cs cs₂ h2').choose_spec.2.2.2] at hmp
        have hmid := List.append_cancel_right (List.cons.inj (List.cons.inj
          (List.append_cancel_left hmp)).2).2
        exact interleaveZeroBlocks_injective gs (fun s hs ↦ by have := hgs2 s hs; omega)
          (by rw [(mem_weakComps_spec h1').1, hgs_len])
          (by rw [(mem_weakComps_spec h2').1, hgs_len]) hmid
    · intro l hl
      obtain ⟨cs, hcs, rfl⟩ := Finset.mem_image.mp hl
      simp only [f, hcs, ↓reduceDIte]
      exact ⟨(hex_cs cs hcs).choose_spec.1, (hex_cs cs hcs).choose_spec.2.1,
        (hex_cs cs hcs).choose_spec.2.2.1⟩

/-- **Case-3 Local Path Factory**: Given `ord` (`4 ≤ ord.length`) on line `a → b` sorted by
`lineProj a b`, `U` strictly above `a → b` with `U.card = ord.length`, and ANY hull vertex
`q ∈ hullVertices (ord.toFinset ∪ U)`, there exist at least
`Real.exp ((Real.log 2 / 6) * ord.length)` non-crossing Hamiltonian paths of `ord.toFinset ∪ U`
starting at one of the two extreme endpoints `{ord[0], ord[ord.length - 1]}` and ending at `q`. -/
theorem exists_exp_hamPaths_to_hullVertex_of_oneSide
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    {ord : List (EuclideanSpace ℝ (Fin 2))} (hord4 : 4 ≤ ord.length)
    (hord_line : ∀ x ∈ ord, orient2D a b x = 0)
    (hord_sort : ∀ (i j : ℕ) (hi : i < ord.length) (hj : j < ord.length),
      i < j → lineProj a b ord[i] < lineProj a b ord[j])
    {U : Finset (EuclideanSpace ℝ (Fin 2))} (hU : ∀ u ∈ U, 0 < orient2D a b u)
    (hU_card : U.card = ord.length)
    {q : EuclideanSpace ℝ (Fin 2)} (hq_hv : q ∈ hullVertices (ord.toFinset ∪ U)) :
    ∃ L : Finset (List (EuclideanSpace ℝ (Fin 2))),
      Real.exp ((Real.log 2 / 6) * (ord.length : ℝ)) ≤ (L.card : ℝ) ∧
      ∀ l ∈ L, IsHamiltonianPathSeq (ord.toFinset ∪ U) l ∧
        l.getLast? = some q ∧
        (l.head? = some (ord[0]'(by omega)) ∨
          l.head? = some (ord[ord.length - 1]'(by omega))) := by
  classical
  let x := ord.length
  let w₀ := ord[0]'(by omega)
  let w₁ := ord[x - 1]'(by omega)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rcases Finset.mem_union.mp (mem_hullVertices_iff.mp hq_hv).1 with hqO | hqU
  · -- Subcase A: `q ∈ ord`, so `q = w₀` or `q = w₁`!
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hqO)
    have hq_end : q = w₀ ∨ q = w₁ := by
      by_cases hi0 : i = 0
      · left; rw [← hi_eq]; simp [w₀, hi0]
      · by_cases hil : i = x - 1
        · right; rw [← hi_eq]; simp [w₁, hil]
        · exfalso
          have hlt1 : lineProj a b w₀ < lineProj a b q :=
            hi_eq ▸ hord_sort 0 i (by omega) hi (by omega)
          have hlt2 : lineProj a b q < lineProj a b w₁ :=
            hi_eq ▸ hord_sort i (x - 1) hi (by omega) (by omega)
          have hden : 0 < lineProj a b w₁ - lineProj a b w₀ := by linarith
          let t : ℝ := (lineProj a b q - lineProj a b w₀) / (lineProj a b w₁ - lineProj a b w₀)
          have ht0 : 0 < t := div_pos (by linarith) hden
          have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
          have hq_comb : (1 - t) • w₀ + t • w₁ = q := by
            apply eq_of_orient2D_zero_of_lineProj_eq hab
            · rw [orient2D_combo a b w₀ w₁ (by ring), hord_line _ (List.getElem_mem _),
                hord_line _ (List.getElem_mem _)]; ring
            · exact hord_line q (List.mem_toFinset.mp hqO)
            · rw [lineProj_combo a b w₀ w₁ (by ring)]; dsimp only [t]; field_simp [hden.ne']; ring
          have hq_open : q ∈ openSegment ℝ w₀ w₁ := ⟨1 - t, t, by linarith, ht0, by ring, hq_comb⟩
          have hw0_eq := (mem_hullVertices_iff.mp hq_hv).2.2
            (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_left _
              (List.mem_toFinset.mpr (List.getElem_mem _)))))
            (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_left _
              (List.mem_toFinset.mpr (List.getElem_mem _))))) hq_open
          dsimp only [w₀] at hlt1
          rw [hw0_eq] at hlt1; exact lt_irrefl _ hlt1
    obtain ⟨L₀, hL₀_card, hL₀_spec⟩ :=
      choose_le_card_hamPaths_endpoints_of_oneSide hab hord4 hord_line hord_sort hU
    have hexp_le : Real.exp ((Real.log 2 / 6) * (x : ℝ)) ≤ (L₀.card : ℝ) := by
      let g := (x - 2) / 2
      have hch : 2 ^ g ≤ Nat.choose (U.card + g) U.card := by
        rw [Nat.choose_symm_add]; exact two_pow_le_choose_add (by omega)
      have hpow : Real.exp ((Real.log 2 / 6) * (x : ℝ)) ≤ ((2 ^ g : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have h6g_nat : x ≤ 6 * g := by dsimp only [g]; omega
        have h6g : (x : ℝ) ≤ 6 * (g : ℝ) := by exact_mod_cast h6g_nat
        nlinarith
      exact hpow.trans (by exact_mod_cast hch.trans hL₀_card)
    rcases hq_end with rfl | rfl
    · refine ⟨L₀.image List.reverse, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ List.reverse_injective]; exact hexp_le
      · intro l hl
        obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.mp hl
        obtain ⟨hham, hhd, hlt, _⟩ := hL₀_spec l₀ hl₀
        refine ⟨isHamiltonianPathSeq_iff.mpr
          ⟨by simp [(isHamiltonianPathSeq_iff.mp hham).1],
            (isHamiltonianPathSeq_iff.mp hham).2.1.reverse,
            by simp [(isHamiltonianPathSeq_iff.mp hham).2.2]⟩,
          by rw [List.getLast?_reverse, hhd], Or.inr (by rw [List.head?_reverse, hlt])⟩
    · refine ⟨L₀, hexp_le, fun l hl ↦ ?_⟩
      obtain ⟨hham, hhd, hlt, _⟩ := hL₀_spec l hl
      exact ⟨hham, hlt, Or.inl hhd⟩
  · -- Subcase B: `q ∈ U`. Prove `W₀ ∩ W₁ = {q}` so `min W₀.card W₁.card ≤ (x + 1) / 2`!
    let W₀ := U.filter (fun u ↦ (0 : ℝ) ≤ orient2D w₀ q u)
    let W₁ := U.filter (fun u ↦ orient2D w₁ q u ≤ (0 : ℝ))
    have hW_inter : W₀ ∩ W₁ ⊆ {q} := by
      intro u hu
      rw [Finset.mem_singleton]
      by_contra huq
      obtain ⟨hu0, hu1⟩ := Finset.mem_inter.mp hu
      obtain ⟨huU, hor0⟩ := Finset.mem_filter.mp hu0
      have hor1 := (Finset.mem_filter.mp hu1).2
      have hD_pos : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
        by_contra h0; push Not at h0
        exact hab (eq_of_coord_eq (by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)])
          (by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)])).symm
      have hw01_pos : ∀ z : EuclideanSpace ℝ (Fin 2), 0 < orient2D a b z →
        0 < orient2D w₀ w₁ z := by
        intro z hz
        have hlt := hord_sort 0 (x - 1) (by omega) (by omega) (by omega)
        have hid : ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) * orient2D w₀ w₁ z =
            (lineProj a b w₁ - lineProj a b w₀) * orient2D a b z := by
          have hdet := orient2D_mul_norm_sq_eq_cutFunc_det a b 0 w₀ w₁ z
          have hw0_0 := hord_line w₀ (List.getElem_mem (l := ord) (n := 0) (by omega))
          have hw1_0 := hord_line w₁ (List.getElem_mem (l := ord) (n := x - 1) (by omega))
          rw [hdet, cutFunc_eq, cutFunc_eq, hw0_0, hw1_0]
          ring
        have hpos : 0 < (lineProj a b w₁ - lineProj a b w₀) * orient2D a b z :=
          mul_pos (by linarith) hz
        nlinarith
      have hα₁ : 0 < orient2D w₀ w₁ q := hw01_pos q (hU q hqU)
      have htot : 0 < orient2D w₀ w₁ u := hw01_pos u (hU u huU)
      let α₁ := orient2D w₀ w₁ q
      let α₂ := -orient2D w₁ q u
      let α₃ := orient2D w₀ q u
      have hsum_α : α₁ + α₂ + α₃ = orient2D w₀ w₁ u := by
        dsimp only [α₁, α₂, α₃]; rw [orient2D_eq, orient2D_eq, orient2D_eq, orient2D_eq]; ring
      have hbary : (α₁ / orient2D w₀ w₁ u) • u + (α₂ / orient2D w₀ w₁ u) • w₀ +
          (α₃ / orient2D w₀ w₁ u) • w₁ = q := by
        refine eq_of_coord_eq ?_ ?_
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [htot.ne']
          dsimp only [α₁, α₂, α₃]; rw [orient2D_eq, orient2D_eq, orient2D_eq, orient2D_eq]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [htot.ne']
          dsimp only [α₁, α₂, α₃]; rw [orient2D_eq, orient2D_eq, orient2D_eq, orient2D_eq]; ring
      have hq_not_ch := notMem_convexHull_erase_of_mem_hullVertices hq_hv
      have hu_er : u ∈ (ord.toFinset ∪ U).erase q :=
        Finset.mem_erase.mpr ⟨huq, Finset.mem_union_right _ huU⟩
      have hw0_er : w₀ ∈ (ord.toFinset ∪ U).erase q := Finset.mem_erase.mpr
        ⟨fun h ↦ by linarith [hU q hqU, h ▸ hord_line w₀ (List.getElem_mem _)],
          Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem _))⟩
      have hw1_er : w₁ ∈ (ord.toFinset ∪ U).erase q := Finset.mem_erase.mpr
        ⟨fun h ↦ by linarith [hU q hqU, h ▸ hord_line w₁ (List.getElem_mem _)],
          Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem _))⟩
      have hq_in_ch : q ∈ convexHull ℝ (((ord.toFinset ∪ U).erase q : Finset _) :
          Set (EuclideanSpace ℝ (Fin 2))) := by
        have hstep1 : (α₁ / orient2D w₀ w₁ u + α₂ / orient2D w₀ w₁ u) > 0 := by
          have : 0 < α₁ / orient2D w₀ w₁ u := div_pos hα₁ htot
          have : 0 ≤ α₂ / orient2D w₀ w₁ u := div_nonneg (by dsimp only [α₂]; linarith) htot.le
          linarith
        have hα12_pos : 0 < α₁ + α₂ := by dsimp only [α₁, α₂]; linarith
        let c := α₁ / orient2D w₀ w₁ u + α₂ / orient2D w₀ w₁ u
        have hmid_mem : ((α₁ / orient2D w₀ w₁ u) / c) • u + ((α₂ / orient2D w₀ w₁ u) / c) • w₀ ∈
            convexHull ℝ (((ord.toFinset ∪ U).erase q : Finset _) : Set _) :=
          convex_convexHull ℝ _
            (subset_convexHull ℝ _ (Finset.mem_coe.mpr hu_er))
            (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw0_er))
            (div_nonneg (div_nonneg hα₁.le htot.le) hstep1.le)
            (div_nonneg (div_nonneg (by dsimp only [α₂]; linarith) htot.le) hstep1.le)
            (by dsimp only [c]; field_simp [htot.ne', hα12_pos.ne'])
        have hfull := convex_convexHull ℝ _ hmid_mem
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw1_er))
          hstep1.le (div_nonneg hor0 htot.le)
          (by
            have h3 : α₁ + α₂ + orient2D w₀ q u = orient2D w₀ w₁ u := hsum_α
            field_simp [htot.ne']; exact h3)
        have hcomb_eq : c • (((α₁ / orient2D w₀ w₁ u) / c) • u +
            ((α₂ / orient2D w₀ w₁ u) / c) • w₀) +
            (orient2D w₀ q u / orient2D w₀ w₁ u) • w₁ = q := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hstep1.ne',
            mul_div_cancel₀ _ hstep1.ne']
          exact hbary
        have hfull' : c • (((α₁ / orient2D w₀ w₁ u) / c) • u +
            ((α₂ / orient2D w₀ w₁ u) / c) • w₀) + (orient2D w₀ q u / orient2D w₀ w₁ u) • w₁ ∈
            convexHull ℝ (((ord.toFinset ∪ U).erase q : Finset _) : Set _) := hfull
        rwa [hcomb_eq] at hfull'
      exact hq_not_ch hq_in_ch
    have hW_sum : W₀.card + W₁.card ≤ x + 1 := by
      have h1 := Finset.card_union_add_card_inter W₀ W₁
      have h2 : (W₀ ∪ W₁).card ≤ U.card :=
        Finset.card_le_card
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have h3 : (W₀ ∩ W₁).card ≤ 1 := (Finset.card_le_card hW_inter).trans (by simp)
      omega
    by_cases hW0_le : W₀.card ≤ (x + 1) / 2
    · obtain ⟨L, hL_card, hL_spec⟩ := exists_exp_hamPaths_from_right_to_q hab hord4 hord_line
        hord_sort hU hU_card hqU hq_hv hW0_le
      exact ⟨L, hL_card, fun l hl ↦ ⟨(hL_spec l hl).1, (hL_spec l hl).2.2,
        Or.inr (hL_spec l hl).2.1⟩⟩
    · have hW1_le : W₁.card ≤ (x + 1) / 2 := by omega
      -- Reflect via `reflX`: `(reflX b, reflX a, ord.reverse.map reflX, U.image reflX, reflX q)`!
      let a' := reflX b
      let b' := reflX a
      let ord' := ord.reverse.map reflX
      let U' := U.image reflX
      have hab' : a' ≠ b' := fun h ↦ hab (reflX_injective h).symm
      have hord'_len : ord'.length = x := by simp [ord', x]
      have hord'_line : ∀ z ∈ ord', orient2D a' b' z = 0 := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        rw [orient2D_reflX, orient2D_swap_ab, neg_neg]
        exact hord_line y (List.mem_reverse.mp hy)
      have hord'_sort : ∀ (i j : ℕ) (hi : i < ord'.length) (hj : j < ord'.length),
          i < j → lineProj a' b' ord'[i] < lineProj a' b' ord'[j] := by
        intro i j hi hj hij
        simp only [ord', List.getElem_map, List.getElem_reverse]
        rw [lineProj_reflX, lineProj_reflX]
        have hflip : ∀ z, lineProj b a z = -lineProj a b z +
            ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) := by
          intro z; rw [lineProj_eq, lineProj_eq]; ring
        rw [hflip, hflip]
        have hlt := hord_sort (ord.length - 1 - j) (ord.length - 1 -
          i) (by simp [ord'] at hj; omega)
          (by simp [ord'] at hi; omega) (by simp [ord'] at hi hj; omega)
        linarith
      have hU' : ∀ u ∈ U', 0 < orient2D a' b' u := by
        intro u hu; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
        rw [orient2D_reflX, orient2D_swap_ab, neg_neg]; exact hU y hy
      have hU'_card : U'.card = ord'.length := by
        rw [Finset.card_image_of_injective _ reflX_injective, hord'_len, hU_card]
      have hset_eq : ord'.toFinset ∪ U' = (ord.toFinset ∪ U).image reflX := by
        ext z; simp only [ord', U', Finset.mem_union, List.mem_toFinset, List.mem_map,
          List.mem_reverse, Finset.mem_image]
        constructor
        · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
          · exact ⟨y, Or.inl hy, rfl⟩
          · exact ⟨y, Or.inr hy, rfl⟩
        · rintro ⟨y, hy | hy, rfl⟩
          · exact Or.inl ⟨y, hy, rfl⟩
          · exact Or.inr ⟨y, hy, rfl⟩
      have hq'_hv : reflX q ∈ hullVertices (ord'.toFinset ∪ U') := by
        rw [hset_eq]; exact mem_hullVertices_image_reflX_iff.mpr hq_hv
      have hord'0 : ord'[0]'(by omega) = reflX w₁ := by
        simp only [ord', List.getElem_map, List.getElem_reverse, Nat.sub_zero, w₁, x]
      have hord'last : ord'[ord'.length - 1]'(by omega) = reflX w₀ := by
        simp only [ord', List.getElem_map, List.getElem_reverse, List.length_map,
          List.length_reverse, w₀]
        congr 2; omega
      have hwedge' : (U'.filter (fun u ↦ (0 : ℝ) ≤
        orient2D (ord'[0]'(by omega)) (reflX q) u)).card ≤
          (ord'.length + 1) / 2 := by
        have hsub : U'.filter (fun u ↦ (0 : ℝ) ≤ orient2D (ord'[0]'(by omega)) (reflX q) u) =
            W₁.image reflX := by
          ext z; simp only [Finset.mem_filter, Finset.mem_image, U', W₁, hord'0]
          constructor
          · rintro ⟨⟨y, hy, rfl⟩, hor⟩
            rw [orient2D_reflX] at hor
            exact ⟨y, ⟨hy, by linarith⟩, rfl⟩
          · rintro ⟨y, ⟨hy, hor⟩, rfl⟩
            exact ⟨⟨y, hy, rfl⟩, by rw [orient2D_reflX]; linarith⟩
        rw [hsub, Finset.card_image_of_injective _ reflX_injective, hord'_len]; exact hW1_le
      obtain ⟨L', hL'_card, hL'_spec⟩ := exists_exp_hamPaths_from_right_to_q hab' (by omega)
        hord'_line hord'_sort hU' hU'_card (Finset.mem_image_of_mem reflX hqU) hq'_hv hwedge'
      refine ⟨L'.image (List.map reflX), ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (List.map_injective_iff.mpr reflX_injective)]
        rwa [hord'_len] at hL'_card
      · intro l hl
        obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hl
        obtain ⟨hham', hhd', hlt'⟩ := hL'_spec l' hl'
        have hinv_set : (ord'.toFinset ∪ U').image reflX = ord.toFinset ∪ U := by
          rw [hset_eq]; ext z; simp only [Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [reflX_involutive]
          · intro hz; exact ⟨reflX z, ⟨z, hz, rfl⟩, reflX_involutive z⟩
        refine ⟨hinv_set ▸ isHamiltonianPathSeq_map_reflX hham', ?_, Or.inl ?_⟩
        · rw [List.getLast?_map, hlt']; simp only [Option.map_some]; rw [reflX_involutive]
        · rw [List.head?_map, hhd', hord'last]; simp only [Option.map_some]; rw [reflX_involutive]

end Papers.arxiv_2303_00147
