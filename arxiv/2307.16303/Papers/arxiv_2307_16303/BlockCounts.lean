module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V A Kandappan, Vaishnavi Gujjula, Sivaram
   Ambikasaran, "HODLR3D: Hierarchical matrices for $N$-body problems in three dimensions",
   arXiv:2307.16303 (v1), https://arxiv.org/abs/2307.16303. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16303.PairCounts

import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cumulative Low-Rank Block Counts, Coverage Law, Comparisons, and Table Errata

Derives exact closed-form cumulative interaction-list block counts across levels $1 \dots L$ for
HODLR(EVF), HODLR(EV), HODLR3D, and $\mathcal{H}$-matrix ($\eta = \sqrt{3}$), proves the leaf-pair
conservation law from the HODLR3D partition, compares HODLR3D and $\mathcal{H}$-matrix block counts,
and exhibits compiling counterexamples to the eleven closed-form formula discrepancies in Tables 3–6
and the $L = 1$ comparison remark.

## Main declarations

- `totalILCount`, `totalILAllCount`, `totalILCount_evf_*`, `totalILCount_ev_*`,
  `totalILCount_hodlr3d_*`, `totalILCount_hmat_*`: exact cumulative interaction-list counts
  (`\label{tab:lrfar}`, `\label{tab:lrvert}`, `\label{tab:lr3def}`).
- `leafCoverage_hodlr3d`: exact conservation law summing weighted compressed blocks and leaf dense
  blocks to $64^L$.
- `card_densePairsHMat_sub_hodlr3d_int`, `card_densePairsHODLR3D_lt_card_densePairsHMat`,
  `totalILAllCount_hodlr3d_one_gt_hmat`, `totalILAllCount_hodlr3d_lt_hmat`: HODLR3D vs
  $\mathcal{H}$-matrix comparisons.
- `table3_ev_counterexample`, `table3_hodlr3d_counterexample`, `table3_hmat_counterexample`,
  `table4_ev_counterexample`, `table4_hodlr3d_counterexample`, `table4_hmat_counterexample`,
  `table5_ev_counterexample`, `table5_hodlr3d_counterexample`, `table6_evf_edge_counterexample`,
  `table6_evf_face_counterexample`, `table6_ev_edge_counterexample`: counterexamples to the
  discrepancies in Tables 3–6.

## Source correspondence

- `mainArticle.tex`: Section `\label{sec:HODLR3D}` (lines 734–801),
  Tables `\label{tab:dense3d}`, `\label{tab:lrfar}`, `\label{tab:lrvert}`, `\label{tab:lr3def}`.

## Formalization notes

Eleven of the thirteen closed-form formulas in Tables 3–6 disagree with exact ordered octree
block counts at $L = 1$ or $L = 2$ (including an undefined symbol `x` in Table 4's
$\mathcal{H}$-matrix formula, which fails across $L = 1$ and $L = 2$ for every $x \in \mathbb{Q}$).
At $L = 1$, HODLR3D has $8$ compressed blocks while $\mathcal{H}$-matrix has $0$, so the strict
comparison on low-rank block counts holds for $L \ge 2$. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2307_16303

section BlockCounts

private lemma sum_geom_eight (L : ℕ) :
    7 * (∑ l ∈ Finset.range L, (8 : ℤ) ^ l) = (8 : ℤ) ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma sum_geom_four (L : ℕ) :
    3 * (∑ l ∈ Finset.range L, (4 : ℤ) ^ l) = (4 : ℤ) ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma sum_geom_two (L : ℕ) :
    ∑ l ∈ Finset.range L, (2 : ℤ) ^ l = (2 : ℤ) ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih]; ring

private lemma pow_two_pos' (l : ℕ) : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)

private lemma coordAbsDiff_parentCoord_eq_axisDiff1 {l : ℕ} (i j : OctreeCoord (l + 1))
    (d : Fin 3) :
    coordAbsDiff (parentCoord i) (parentCoord j) d =
      axisDiff1 (2 ^ l)
        (⟨(i d).val / 2,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (i d).isLt (pow_succ' 2 l))⟩,
         ⟨(j d).val / 2,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (j d).isLt (pow_succ' 2 l))⟩) := by
  rw [coordAbsDiff_def, axisDiff1_def]; rfl

/-- Cumulative count of level-`1..L` interaction-list pairs of `kind : InteractionKind` under
`ilist`. -/
def totalILCount (ilist : ∀ {k : ℕ}, OctreeCoord (k + 1) → Finset (OctreeCoord (k + 1)))
    (kind : InteractionKind) (L : ℕ) : ℕ :=
  ∑ l ∈ Finset.range L,
    (Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
      p.2 ∈ ilist p.1 ∧ classify p.1 p.2 = kind)).card

/-- Cumulative count of level-`1..L` interaction-list pairs across all kinds under `ilist`. -/
def totalILAllCount (ilist : ∀ {k : ℕ}, OctreeCoord (k + 1) → Finset (OctreeCoord (k + 1)))
    (L : ℕ) : ℕ :=
  ∑ l ∈ Finset.range L,
    (Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
      p.2 ∈ ilist p.1)).card

/-! ### 1. Exact HODLR(EVF) cumulative counts -/

private lemma totalILCount_wellSep_zero_of_subset_siblings
    (ilist : ∀ {k : ℕ}, OctreeCoord (k + 1) → Finset (OctreeCoord (k + 1)))
    (hsub : ∀ {k : ℕ} (i j : OctreeCoord (k + 1)), j ∈ ilist i → parentCoord j = parentCoord i)
    (L : ℕ) :
    totalILCount ilist .wellSeparated L = 0 := by
  refine Finset.sum_eq_zero fun l _ ↦ Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
  rintro ⟨i, j⟩ _ ⟨hij, hw⟩
  dsimp only at hij hw
  have hp := hsub i j hij
  rw [classify_eq_wellSeparated_iff, isWellSeparated_iff] at hw
  rcases hw with ⟨d, hd⟩
  have hpd := congrArg (fun f : OctreeCoord l ↦ (f d).val) hp
  simp only [parentCoord_apply] at hpd
  omega

/-- Exact cumulative well-separated block count for HODLR(EVF): `0`. -/
theorem totalILCount_evf_wellSep (L : ℕ) :
    totalILCount interactionList_evf .wellSeparated L = 0 :=
  totalILCount_wellSep_zero_of_subset_siblings interactionList_evf
    (fun _ _ hij ↦ (mem_siblings.mp hij).1) L

private lemma classify_eq_localKind_of_diff {l : ℕ} {i j : OctreeCoord l}
    (b : Fin 3 → Fin 2 × Fin 2)
    (hdiff : ∀ d, coordAbsDiff i j d = if (b d).1 = (b d).2 then 0 else 1) :
    classify i j =
      (let s := (if (b 0).1 = (b 0).2 then 0 else 1) +
                (if (b 1).1 = (b 1).2 then 0 else 1) +
                (if (b 2).1 = (b 2).2 then 0 else 1)
       if s = 0 then .self else if s = 1 then .face else if s = 2 then .edge else .vertex) := by
  have heq_iff : ∀ d, i d = j d ↔ (b d).1 = (b d).2 := fun d ↦ by
    rw [← coordAbsDiff_eq_zero_iff, hdiff d]
    split_ifs <;> simp [*]
  by_cases h0 : (b 0).1 = (b 0).2 <;>
    by_cases h1 : (b 1).1 = (b 1).2 <;>
    by_cases h2 : (b 2).1 = (b 2).2 <;>
    dsimp only
  · simp only [h0, h1, h2, ↓reduceIte]
    exact (classify_eq_self_iff i j).mpr (funext fun d ↦ by
      fin_cases d <;> exact (heq_iff _).mpr (by assumption))
  · simp only [h0, h1, h2, ↓reduceIte]
    exact (classify_eq_face_iff_existsUnique i j).mpr
      ⟨2, ⟨by simpa [h2] using hdiff 2, fun d hd ↦ by
        fin_cases d
        · exact (heq_iff 0).mpr h0
        · exact (heq_iff 1).mpr h1
        · exact absurd rfl hd⟩,
        fun d ⟨hd1, _⟩ ↦ by
          fin_cases d
          · have h0d := hdiff 0; simp [h0] at h0d; change coordAbsDiff i j 0 = 1 at hd1; omega
          · have h1d := hdiff 1; simp [h1] at h1d; change coordAbsDiff i j 1 = 1 at hd1; omega
          · rfl⟩
  · simp only [h0, h1, h2, ↓reduceIte]
    exact (classify_eq_face_iff_existsUnique i j).mpr
      ⟨1, ⟨by simpa [h1] using hdiff 1, fun d hd ↦ by
        fin_cases d
        · exact (heq_iff 0).mpr h0
        · exact absurd rfl hd
        · exact (heq_iff 2).mpr h2⟩,
        fun d ⟨hd1, _⟩ ↦ by
          fin_cases d
          · have h0d := hdiff 0; simp [h0] at h0d; change coordAbsDiff i j 0 = 1 at hd1; omega
          · rfl
          · have h2d := hdiff 2; simp [h2] at h2d; change coordAbsDiff i j 2 = 1 at hd1; omega⟩
  · simp only [h0, h1, h2, ↓reduceIte]
    exact (classify_eq_edge_iff_existsUnique i j).mpr
      ⟨0, ⟨(heq_iff 0).mpr h0, fun d hd ↦ by
        fin_cases d
        · exact absurd rfl hd
        · simpa [h1] using hdiff 1
        · simpa [h2] using hdiff 2⟩,
        fun d ⟨hdeq, _⟩ ↦ by
          fin_cases d
          · rfl
          · exact absurd ((heq_iff 1).mp hdeq) h1
          · exact absurd ((heq_iff 2).mp hdeq) h2⟩
  · simp only [h0, h1, h2, ↓reduceIte]
    exact (classify_eq_face_iff_existsUnique i j).mpr
      ⟨0, ⟨by simpa [h0] using hdiff 0, fun d hd ↦ by
        fin_cases d
        · exact absurd rfl hd
        · exact (heq_iff 1).mpr h1
        · exact (heq_iff 2).mpr h2⟩,
        fun d ⟨hd1, _⟩ ↦ by
          fin_cases d
          · rfl
          · have h1d := hdiff 1; simp [h1] at h1d; change coordAbsDiff i j 1 = 1 at hd1; omega
          · have h2d := hdiff 2; simp [h2] at h2d; change coordAbsDiff i j 2 = 1 at hd1; omega⟩
  · simp only [h0, h1, h2, ↓reduceIte]
    exact (classify_eq_edge_iff_existsUnique i j).mpr
      ⟨1, ⟨(heq_iff 1).mpr h1, fun d hd ↦ by
        fin_cases d
        · simpa [h0] using hdiff 0
        · exact absurd rfl hd
        · simpa [h2] using hdiff 2⟩,
        fun d ⟨hdeq, _⟩ ↦ by
          fin_cases d
          · exact absurd ((heq_iff 0).mp hdeq) h0
          · rfl
          · exact absurd ((heq_iff 2).mp hdeq) h2⟩
  · simp only [h0, h1, h2, ↓reduceIte]
    exact (classify_eq_edge_iff_existsUnique i j).mpr
      ⟨2, ⟨(heq_iff 2).mpr h2, fun d hd ↦ by
        fin_cases d
        · simpa [h0] using hdiff 0
        · simpa [h1] using hdiff 1
        · exact absurd rfl hd⟩,
        fun d ⟨hdeq, _⟩ ↦ by
          fin_cases d
          · exact absurd ((heq_iff 0).mp hdeq) h0
          · exact absurd ((heq_iff 1).mp hdeq) h1
          · rfl⟩
  · simp only [h0, h1, h2, ↓reduceIte]
    exact (classify_eq_vertex_iff_forall i j).mpr fun d ↦ by
      fin_cases d
      · simpa [h0] using hdiff 0
      · simpa [h1] using hdiff 1
      · simpa [h2] using hdiff 2

private lemma card_level_same_parent_kind (l : ℕ) (kind : InteractionKind)
    (hk : kind = .face ∨ kind = .edge ∨ kind = .vertex) :
    (Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
      p.2 ∈ interactionList_evf p.1 ∧ classify p.1 p.2 = kind)).card =
      if kind = .vertex then 8 * 8 ^ l else 24 * 8 ^ l := by
  let S := Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
    p.2 ∈ interactionList_evf p.1 ∧ classify p.1 p.2 = kind)
  let localKind (b : Fin 3 → Fin 2 × Fin 2) : InteractionKind :=
    let s := (if (b 0).1 = (b 0).2 then 0 else 1) +
             (if (b 1).1 = (b 1).2 then 0 else 1) +
             (if (b 2).1 = (b 2).2 then 0 else 1)
    if s = 0 then .self else if s = 1 then .face else if s = 2 then .edge else .vertex
  let e : (Σ _ : OctreeCoord l,
      {b : Fin 3 → Fin 2 × Fin 2 // localKind b = kind}) ≃ S :=
    { toFun := fun ⟨q, b, hb⟩ ↦
        ⟨(childCoord q (fun d ↦ (b d).1), childCoord q (fun d ↦ (b d).2)), by
          dsimp only [S]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_interactionList_evf_iff,
            parentCoord_childCoord, ne_eq, classify_eq_self_iff]
          have hdiff : ∀ d, coordAbsDiff (childCoord q (fun d ↦ (b d).1))
              (childCoord q (fun d ↦ (b d).2)) d = if (b d).1 = (b d).2 then 0 else 1 := fun d ↦ by
            rw [coordAbsDiff_def]
            simp only [childCoord_apply]
            by_cases he : (b d).1 = (b d).2
            · simp [he]
            · simp only [he, ↓reduceIte]
              have h1b : (b d).1.val < 2 := (b d).1.isLt
              have h2b : (b d).2.val < 2 := (b d).2.isLt
              have hne : (b d).1.val ≠ (b d).2.val := fun hv ↦ he (Fin.ext hv)
              omega
          have hcl : classify (childCoord q (fun d ↦ (b d).1))
              (childCoord q (fun d ↦ (b d).2)) = localKind b :=
            classify_eq_localKind_of_diff b hdiff
          refine ⟨?_, hb ▸ hcl⟩
          intro heq
          rw [← classify_eq_self_iff, hcl, hb] at heq
          rcases hk with rfl | rfl | rfl <;> cases heq⟩
      invFun := fun ⟨⟨i, j⟩, hij⟩ ↦
        ⟨parentCoord i,
          fun d ↦ (⟨(i d).val % 2, Nat.mod_lt _ (by decide)⟩,
                   ⟨(j d).val % 2, Nat.mod_lt _ (by decide)⟩), by
          dsimp only [S] at hij
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_interactionList_evf_iff,
            classify_eq_self_iff] at hij
          have hp : parentCoord j = parentCoord i := hij.1.1.symm
          have hdiff : ∀ d, coordAbsDiff i j d =
              if (⟨(i d).val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
                 (⟨(j d).val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) then 0 else 1 := fun d ↦ by
            have hpd := congrArg (fun f : OctreeCoord l ↦ (f d).val) hp
            simp only [parentCoord_apply] at hpd
            rw [coordAbsDiff_def]
            simp only [Fin.ext_iff]
            have hi := Nat.div_add_mod (i d).val 2
            have hj := Nat.div_add_mod (j d).val 2
            have hmi : (i d).val % 2 < 2 := Nat.mod_lt _ (by decide)
            have hmj : (j d).val % 2 < 2 := Nat.mod_lt _ (by decide)
            split_ifs <;> omega
          have hcl : classify i j = localKind
              (fun d ↦ (⟨(i d).val % 2, Nat.mod_lt _ (by decide)⟩,
                        ⟨(j d).val % 2, Nat.mod_lt _ (by decide)⟩)) :=
            classify_eq_localKind_of_diff
              (fun d ↦ (⟨(i d).val % 2, Nat.mod_lt _ (by decide)⟩,
                        ⟨(j d).val % 2, Nat.mod_lt _ (by decide)⟩)) hdiff
          rw [← hcl, hij.2]⟩
      left_inv := fun ⟨q, b, hb⟩ ↦ by
        ext d
        · simp [parentCoord_childCoord]
        · have h1 := ((b d).1).isLt; simp [childCoord_apply]; omega
        · have h2 := ((b d).2).isLt; simp [childCoord_apply]; omega
      right_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
        dsimp only [S] at hij
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_interactionList_evf_iff,
          classify_eq_self_iff] at hij
        have hp : parentCoord j = parentCoord i := hij.1.1.symm
        ext d
        · simp only [childCoord_apply, parentCoord_apply]; exact Nat.div_add_mod (i d).val 2
        · have hpd := congrArg (fun f : OctreeCoord l ↦ (f d).val) hp
          simp only [childCoord_apply, parentCoord_apply] at hpd ⊢
          rw [← hpd]; exact Nat.div_add_mod (j d).val 2 }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_coe, Fintype.card_sigma, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    card_octreeCoord] at hcard
  rw [← hcard]
  have hfib : Fintype.card {b : Fin 3 → Fin 2 × Fin 2 // localKind b = kind} =
      if kind = .vertex then 8 else 24 := by
    rcases hk with rfl | rfl | rfl <;> decide
  rw [hfib]
  split_ifs <;> ring

/-- Exact cumulative vertex-sharing block count for HODLR(EVF):
$7 \cdot \mathrm{count} = 8 \cdot (8^L - 1)$. -/
theorem totalILCount_evf_vertex_int (L : ℕ) :
    7 * (totalILCount interactionList_evf .vertex L : ℤ) = 8 * ((8 : ℤ) ^ L - 1) := by
  have hstep : ∀ l, ((Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
        p.2 ∈ interactionList_evf p.1 ∧ classify p.1 p.2 = .vertex)).card : ℤ) =
      8 * (8 : ℤ) ^ l := fun l ↦ by
    exact_mod_cast card_level_same_parent_kind l .vertex (Or.inr (Or.inr rfl))
  rw [totalILCount]
  push_cast
  have hsum : ∑ x ∈ Finset.range L,
      ((Finset.univ.filter (fun p : OctreeCoord (x + 1) × OctreeCoord (x + 1) ↦
        p.2 ∈ interactionList_evf p.1 ∧ classify p.1 p.2 = .vertex)).card : ℤ) =
      ∑ x ∈ Finset.range L, 8 * (8 : ℤ) ^ x :=
    Finset.sum_congr rfl fun l _ ↦ hstep l
  rw [hsum, ← Finset.mul_sum, mul_left_comm, sum_geom_eight]

/-- Exact cumulative edge-sharing block count for HODLR(EVF):
$7 \cdot \mathrm{count} = 24 \cdot (8^L - 1)$ (refuting Table 6's $\frac{16}{7}(8^L - 1)$). -/
theorem totalILCount_evf_edge_int (L : ℕ) :
    7 * (totalILCount interactionList_evf .edge L : ℤ) = 24 * ((8 : ℤ) ^ L - 1) := by
  have hstep : ∀ l, ((Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
        p.2 ∈ interactionList_evf p.1 ∧ classify p.1 p.2 = .edge)).card : ℤ) =
      24 * (8 : ℤ) ^ l := fun l ↦ by
    exact_mod_cast card_level_same_parent_kind l .edge (Or.inr (Or.inl rfl))
  rw [totalILCount]
  push_cast
  have hsum : ∑ x ∈ Finset.range L,
      ((Finset.univ.filter (fun p : OctreeCoord (x + 1) × OctreeCoord (x + 1) ↦
        p.2 ∈ interactionList_evf p.1 ∧ classify p.1 p.2 = .edge)).card : ℤ) =
      ∑ x ∈ Finset.range L, 24 * (8 : ℤ) ^ x :=
    Finset.sum_congr rfl fun l _ ↦ hstep l
  rw [hsum, ← Finset.mul_sum, mul_left_comm, sum_geom_eight]

/-- Exact cumulative face-sharing block count for HODLR(EVF):
$7 \cdot \mathrm{count} = 24 \cdot (8^L - 1)$ (refuting Table 6's $\frac{32}{7}(8^L - 1)$). -/
theorem totalILCount_evf_face_int (L : ℕ) :
    7 * (totalILCount interactionList_evf .face L : ℤ) = 24 * ((8 : ℤ) ^ L - 1) := by
  have hstep : ∀ l, ((Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
        p.2 ∈ interactionList_evf p.1 ∧ classify p.1 p.2 = .face)).card : ℤ) =
      24 * (8 : ℤ) ^ l := fun l ↦ by
    exact_mod_cast card_level_same_parent_kind l .face (Or.inl rfl)
  rw [totalILCount]
  push_cast
  have hsum : ∑ x ∈ Finset.range L,
      ((Finset.univ.filter (fun p : OctreeCoord (x + 1) × OctreeCoord (x + 1) ↦
        p.2 ∈ interactionList_evf p.1 ∧ classify p.1 p.2 = .face)).card : ℤ) =
      ∑ x ∈ Finset.range L, 24 * (8 : ℤ) ^ x :=
    Finset.sum_congr rfl fun l _ ↦ hstep l
  rw [hsum, ← Finset.mul_sum, mul_left_comm, sum_geom_eight]

/-! ### 2. Exact HODLR(EV) cumulative counts -/

private lemma card_level_ev_wellSep_int (l : ℕ) :
    ((Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
        p.2 ∈ interactionList_ev p.1 ∧ classify p.1 p.2 = .wellSeparated)).card : ℤ) =
      288 * (8 : ℤ) ^ l - 288 * (4 : ℤ) ^ l := by
  let P0 := Finset.univ.filter (fun p : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦
    axisDiff1 (2 ^ l)
      (⟨p.1.val / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.1.isLt (pow_succ' 2 l))⟩,
       ⟨p.2.val / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2.isLt (pow_succ' 2 l))⟩) = 0)
  let P1W := Finset.univ.filter (fun p : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦
    axisDiff1 (2 ^ l)
      (⟨p.1.val / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.1.isLt (pow_succ' 2 l))⟩,
       ⟨p.2.val / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2.isLt (pow_succ' 2 l))⟩) = 1 ∧
    2 ≤ axisDiff1 (2 ^ (l + 1)) p)
  have hP0 : P0.card = 4 * 2 ^ l := card_1d_parent_zero_child_le_one l
  have hP1W : P1W.card = 6 * (2 ^ l - 1) := card_1d_parent_one_child_ge_two l
  have hdisjS : Disjoint P1W P0 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    dsimp only [P0, P1W] at h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hcard :
      (Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
        p.2 ∈ interactionList_ev p.1 ∧ classify p.1 p.2 = .wellSeparated)).card =
      (Finset.univ.filter (fun q : (Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1))) ×
          (Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1))) × (Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1))) ↦
        (q.1 ∈ P1W ∧ q.2.1 ∈ P0 ∧ q.2.2 ∈ P0) ∨
        (q.1 ∈ P0 ∧ q.2.1 ∈ P1W ∧ q.2.2 ∈ P0) ∨
        (q.1 ∈ P0 ∧ q.2.1 ∈ P0 ∧ q.2.2 ∈ P1W))).card := by
    refine card_equiv_filter (octreePairAxisEquiv (l + 1)) _ _ fun ⟨i, j⟩ ↦ ?_
    dsimp only
    rw [mem_interactionList_ev_iff]
    have hpd := coordAbsDiff_parentCoord_eq_axisDiff1 i j
    have hne_pw : classify i j = .wellSeparated →
        (classify (parentCoord i) (parentCoord j) = .self → False) := by
      intro hw hs
      rw [classify_eq_self_iff] at hs
      rw [classify_eq_wellSeparated_iff, isWellSeparated_iff] at hw
      rcases hw with ⟨d, hd⟩
      have hpd0 := congrArg (fun f : OctreeCoord l ↦ (f d).val) hs
      simp only [parentCoord_apply] at hpd0
      omega
    constructor
    · rintro ⟨hsf, hw⟩
      have hface : classify (parentCoord i) (parentCoord j) = .face := by
        rcases hsf with hs | hf
        · exact absurd hs (hne_pw hw)
        · exact hf
      obtain ⟨d₀, ⟨hd₀, hother⟩, _⟩ := (classify_eq_face_iff_existsUnique _ _).mp hface
      rw [classify_eq_wellSeparated_iff, isWellSeparated_iff] at hw
      rcases hw with ⟨d₁, hd₁⟩
      have hd_eq : d₁ = d₀ := by
        by_contra hne
        have := congrArg Fin.val (hother d₁ hne)
        simp only [parentCoord_apply] at this
        omega
      subst hd_eq
      have hpd1 : (i d₁, j d₁) ∈ P1W := by
        dsimp only [P1W]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · simpa [← hpd d₁] using hd₀
        · rw [axisDiff1_def]; exact hd₁
      have hp0 : ∀ d ≠ d₁, (i d, j d) ∈ P0 := fun d hd ↦ by
        dsimp only [P0]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hpd d, coordAbsDiff_eq_zero_iff]
        exact hother d hd
      fin_cases d₁
      · left; exact ⟨hpd1, hp0 1 (by decide), hp0 2 (by decide)⟩
      · right; left; exact ⟨hp0 0 (by decide), hpd1, hp0 2 (by decide)⟩
      · right; right; exact ⟨hp0 0 (by decide), hp0 1 (by decide), hpd1⟩
    · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
      · dsimp only [P0, P1W] at h0 h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          octreePairAxisEquiv_apply] at h0 h1 h2
        rw [← hpd 0] at h0; rw [← hpd 1] at h1; rw [← hpd 2] at h2
        have hw : classify i j = .wellSeparated :=
          (classify_eq_wellSeparated_iff _ _).mpr ⟨0, h0.2⟩
        refine ⟨⟨Or.inr ((classify_eq_face_iff_existsUnique _ _).mpr
            ⟨0, ⟨h0.1, fun d hd ↦ ?_⟩, ?_⟩),
          Or.inr (Or.inr hw)⟩, hw⟩
        · fin_cases d
          · exact absurd rfl hd
          · exact (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 1).mp h1
          · exact (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 2).mp h2
        · rintro d ⟨hd1, _⟩
          have h1' := (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 1).mp h1
          have h2' := (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 2).mp h2
          fin_cases d <;> simp_all
      · dsimp only [P0, P1W] at h0 h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          octreePairAxisEquiv_apply] at h0 h1 h2
        rw [← hpd 0] at h0; rw [← hpd 1] at h1; rw [← hpd 2] at h2
        have hw : classify i j = .wellSeparated :=
          (classify_eq_wellSeparated_iff _ _).mpr ⟨1, h1.2⟩
        refine ⟨⟨Or.inr ((classify_eq_face_iff_existsUnique _ _).mpr
            ⟨1, ⟨h1.1, fun d hd ↦ ?_⟩, ?_⟩),
          Or.inr (Or.inr hw)⟩, hw⟩
        · fin_cases d
          · exact (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 0).mp h0
          · exact absurd rfl hd
          · exact (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 2).mp h2
        · rintro d ⟨hd1, _⟩
          have h0' := (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 0).mp h0
          have h2' := (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 2).mp h2
          fin_cases d <;> simp_all
      · dsimp only [P0, P1W] at h0 h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          octreePairAxisEquiv_apply] at h0 h1 h2
        rw [← hpd 0] at h0; rw [← hpd 1] at h1; rw [← hpd 2] at h2
        have hw : classify i j = .wellSeparated :=
          (classify_eq_wellSeparated_iff _ _).mpr ⟨2, h2.2⟩
        refine ⟨⟨Or.inr ((classify_eq_face_iff_existsUnique _ _).mpr
            ⟨2, ⟨h2.1, fun d hd ↦ ?_⟩, ?_⟩),
          Or.inr (Or.inr hw)⟩, hw⟩
        · fin_cases d
          · exact (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 0).mp h0
          · exact (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 1).mp h1
          · exact absurd rfl hd
        · rintro d ⟨hd1, _⟩
          have h0' := (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 0).mp h0
          have h1' := (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 1).mp h1
          fin_cases d <;> simp_all
  rw [hcard, card_axisPerm3_union P1W P0 hdisjS, hP0, hP1W]
  have hp : 1 ≤ 2 ^ l := pow_two_pos' l
  have hz : ((2 ^ l - 1 : ℕ) : ℤ) = (2 : ℤ) ^ l - 1 := by
    rw [Nat.cast_sub hp]; push_cast; rfl
  push_cast
  rw [hz]
  have h4 : (4 : ℤ) ^ l = (2 : ℤ) ^ l * (2 : ℤ) ^ l := by
    rw [show (4 : ℤ) = 2 * 2 by norm_num, mul_pow]
  have h8 : (8 : ℤ) ^ l = (2 : ℤ) ^ l * (2 : ℤ) ^ l * (2 : ℤ) ^ l := by
    rw [show (8 : ℤ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]
  rw [h4, h8]
  ring

private lemma card_level_ev_vertex_int (l : ℕ) :
    ((Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
        p.2 ∈ interactionList_ev p.1 ∧ classify p.1 p.2 = .vertex)).card : ℤ) =
      32 * (8 : ℤ) ^ l - 24 * (4 : ℤ) ^ l := by
  let P0C1 := Finset.univ.filter (fun p : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦
    axisDiff1 (2 ^ l)
      (⟨p.1.val / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.1.isLt (pow_succ' 2 l))⟩,
       ⟨p.2.val / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2.isLt (pow_succ' 2 l))⟩) = 0 ∧
    axisDiff1 (2 ^ (l + 1)) p = 1)
  let P1C1 := Finset.univ.filter (fun p : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦
    axisDiff1 (2 ^ l)
      (⟨p.1.val / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.1.isLt (pow_succ' 2 l))⟩,
       ⟨p.2.val / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2.isLt (pow_succ' 2 l))⟩) = 1 ∧
    axisDiff1 (2 ^ (l + 1)) p = 1)
  have h01 : P0C1.card = 2 * 2 ^ l := card_1d_parent_zero_child_one l
  have h11 : P1C1.card = 2 * (2 ^ l - 1) := card_1d_parent_one_child_one l
  have hdisjS : Disjoint P1C1 P0C1 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    dsimp only [P0C1, P1C1] at h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hcard :
      (Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
        p.2 ∈ interactionList_ev p.1 ∧ classify p.1 p.2 = .vertex)).card =
      (Finset.univ.filter (fun q : (Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1))) ×
          (Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1))) × (Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1))) ↦
        (q.1 ∈ P0C1 ∧ q.2.1 ∈ P0C1 ∧ q.2.2 ∈ P0C1) ∨
        (q.1 ∈ P1C1 ∧ q.2.1 ∈ P0C1 ∧ q.2.2 ∈ P0C1) ∨
        (q.1 ∈ P0C1 ∧ q.2.1 ∈ P1C1 ∧ q.2.2 ∈ P0C1) ∨
        (q.1 ∈ P0C1 ∧ q.2.1 ∈ P0C1 ∧ q.2.2 ∈ P1C1))).card := by
    refine card_equiv_filter (octreePairAxisEquiv (l + 1)) _ _ fun ⟨i, j⟩ ↦ ?_
    dsimp only
    rw [mem_interactionList_ev_iff]
    have hpd := coordAbsDiff_parentCoord_eq_axisDiff1 i j
    have hcd : ∀ d : Fin 3, coordAbsDiff i j d = axisDiff1 (2 ^ (l + 1)) (i d, j d) :=
      fun d ↦ by rw [coordAbsDiff_def, axisDiff1_def]
    constructor
    · rintro ⟨hs | hf, hv⟩
      · rw [classify_eq_vertex_iff_forall] at hv
        left
        have hpeq := (classify_eq_self_iff _ _).mp hs
        have h0 : ∀ d, (i d, j d) ∈ P0C1 := fun d ↦ by
          dsimp only [P0C1]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rw [← hpd d, coordAbsDiff_eq_zero_iff]; exact congrFun hpeq d,
            by rw [← hcd d]; exact hv d⟩
        exact ⟨h0 0, h0 1, h0 2⟩
      · rw [classify_eq_vertex_iff_forall] at hv
        right
        obtain ⟨d₀, ⟨hd₀, hother⟩, _⟩ := (classify_eq_face_iff_existsUnique _ _).mp hf
        have hp1 : (i d₀, j d₀) ∈ P1C1 := by
          dsimp only [P1C1]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rw [← hpd d₀]; exact hd₀, by rw [← hcd d₀]; exact hv d₀⟩
        have hp0 : ∀ d ≠ d₀, (i d, j d) ∈ P0C1 := fun d hd ↦ by
          dsimp only [P0C1]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rw [← hpd d, coordAbsDiff_eq_zero_iff]; exact hother d hd,
            by rw [← hcd d]; exact hv d⟩
        fin_cases d₀
        · left; exact ⟨hp1, hp0 1 (by decide), hp0 2 (by decide)⟩
        · right; left; exact ⟨hp0 0 (by decide), hp1, hp0 2 (by decide)⟩
        · right; right; exact ⟨hp0 0 (by decide), hp0 1 (by decide), hp1⟩
    · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
      · dsimp only [P0C1] at h0 h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          octreePairAxisEquiv_apply] at h0 h1 h2
        rw [← hpd 0, ← hcd 0] at h0; rw [← hpd 1, ← hcd 1] at h1; rw [← hpd 2, ← hcd 2] at h2
        have hv : classify i j = .vertex := (classify_eq_vertex_iff_forall i j).mpr fun d ↦ by
          fin_cases d <;> [exact h0.2; exact h1.2; exact h2.2]
        refine ⟨⟨Or.inl ((classify_eq_self_iff _ _).mpr (funext fun d ↦ ?_)),
          Or.inr (Or.inl hv)⟩, hv⟩
        fin_cases d <;> exact (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) _).mp
          (by first | exact h0.1 | exact h1.1 | exact h2.1)
      · dsimp only [P0C1, P1C1] at h0 h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          octreePairAxisEquiv_apply] at h0 h1 h2
        rw [← hpd 0, ← hcd 0] at h0; rw [← hpd 1, ← hcd 1] at h1; rw [← hpd 2, ← hcd 2] at h2
        have hv : classify i j = .vertex := (classify_eq_vertex_iff_forall i j).mpr fun d ↦ by
          fin_cases d <;> [exact h0.2; exact h1.2; exact h2.2]
        refine ⟨⟨Or.inr ((classify_eq_face_iff_existsUnique _ _).mpr
            ⟨0, ⟨h0.1, fun d hd ↦ ?_⟩, ?_⟩), Or.inr (Or.inl hv)⟩, hv⟩
        · fin_cases d
          · exact absurd rfl hd
          · exact (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 1).mp h1.1
          · exact (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 2).mp h2.1
        · rintro d ⟨hd1, _⟩
          have h1' := (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 1).mp h1.1
          have h2' := (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 2).mp h2.1
          fin_cases d <;> simp_all
      · dsimp only [P0C1, P1C1] at h0 h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          octreePairAxisEquiv_apply] at h0 h1 h2
        rw [← hpd 0, ← hcd 0] at h0; rw [← hpd 1, ← hcd 1] at h1; rw [← hpd 2, ← hcd 2] at h2
        have hv : classify i j = .vertex := (classify_eq_vertex_iff_forall i j).mpr fun d ↦ by
          fin_cases d <;> [exact h0.2; exact h1.2; exact h2.2]
        refine ⟨⟨Or.inr ((classify_eq_face_iff_existsUnique _ _).mpr
            ⟨1, ⟨h1.1, fun d hd ↦ ?_⟩, ?_⟩), Or.inr (Or.inl hv)⟩, hv⟩
        · fin_cases d
          · exact (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 0).mp h0.1
          · exact absurd rfl hd
          · exact (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 2).mp h2.1
        · rintro d ⟨hd1, _⟩
          have h0' := (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 0).mp h0.1
          have h2' := (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 2).mp h2.1
          fin_cases d <;> simp_all
      · dsimp only [P0C1, P1C1] at h0 h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          octreePairAxisEquiv_apply] at h0 h1 h2
        rw [← hpd 0, ← hcd 0] at h0; rw [← hpd 1, ← hcd 1] at h1; rw [← hpd 2, ← hcd 2] at h2
        have hv : classify i j = .vertex := (classify_eq_vertex_iff_forall i j).mpr fun d ↦ by
          fin_cases d <;> [exact h0.2; exact h1.2; exact h2.2]
        refine ⟨⟨Or.inr ((classify_eq_face_iff_existsUnique _ _).mpr
            ⟨2, ⟨h2.1, fun d hd ↦ ?_⟩, ?_⟩), Or.inr (Or.inl hv)⟩, hv⟩
        · fin_cases d
          · exact (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 0).mp h0.1
          · exact (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 1).mp h1.1
          · exact absurd rfl hd
        · rintro d ⟨hd1, _⟩
          have h0' := (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 0).mp h0.1
          have h1' := (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) 1).mp h1.1
          fin_cases d <;> simp_all
  let AS := Finset.univ.filter (fun q : (Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1))) ×
      (Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1))) × (Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1))) ↦
    q.1 ∈ P0C1 ∧ q.2.1 ∈ P0C1 ∧ q.2.2 ∈ P0C1)
  let A3 := Finset.univ.filter (fun q : (Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1))) ×
      (Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1))) × (Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1))) ↦
    (q.1 ∈ P1C1 ∧ q.2.1 ∈ P0C1 ∧ q.2.2 ∈ P0C1) ∨
    (q.1 ∈ P0C1 ∧ q.2.1 ∈ P1C1 ∧ q.2.2 ∈ P0C1) ∨
    (q.1 ∈ P0C1 ∧ q.2.1 ∈ P0C1 ∧ q.2.2 ∈ P1C1))
  have hdisj_AS_A3 : Disjoint AS A3 := by
    rw [Finset.disjoint_left]; intro q h1 h2
    simp only [AS, A3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h2 with h2 | h2 | h2
    · exact Finset.disjoint_left.mp hdisjS h2.1 h1.1
    · exact Finset.disjoint_left.mp hdisjS h2.2.1 h1.2.1
    · exact Finset.disjoint_left.mp hdisjS h2.2.2 h1.2.2
  have hun : Finset.univ.filter (fun q : (Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1))) ×
        (Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1))) × (Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1))) ↦
      (q.1 ∈ P0C1 ∧ q.2.1 ∈ P0C1 ∧ q.2.2 ∈ P0C1) ∨
      (q.1 ∈ P1C1 ∧ q.2.1 ∈ P0C1 ∧ q.2.2 ∈ P0C1) ∨
      (q.1 ∈ P0C1 ∧ q.2.1 ∈ P1C1 ∧ q.2.2 ∈ P0C1) ∨
      (q.1 ∈ P0C1 ∧ q.2.1 ∈ P0C1 ∧ q.2.2 ∈ P1C1)) = AS ∪ A3 := by
    ext q
    simp only [AS, A3, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  rw [hcard, hun, Finset.card_union_of_disjoint hdisj_AS_A3]
  dsimp only [AS, A3]
  rw [card_prod_three, card_axisPerm3_union P1C1 P0C1 hdisjS, h01, h11]
  have hp : 1 ≤ 2 ^ l := pow_two_pos' l
  have hz : ((2 ^ l - 1 : ℕ) : ℤ) = (2 : ℤ) ^ l - 1 := by
    rw [Nat.cast_sub hp]; push_cast; rfl
  push_cast
  rw [hz]
  have h4 : (4 : ℤ) ^ l = (2 : ℤ) ^ l * (2 : ℤ) ^ l := by
    rw [show (4 : ℤ) = 2 * 2 by norm_num, mul_pow]
  have h8 : (8 : ℤ) ^ l = (2 : ℤ) ^ l * (2 : ℤ) ^ l * (2 : ℤ) ^ l := by
    rw [show (8 : ℤ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]
  rw [h4, h8]
  ring

private lemma card_level_ev_all_int (l : ℕ) :
    ((Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
        p.2 ∈ interactionList_ev p.1)).card : ℤ) =
      392 * (8 : ℤ) ^ l - 360 * (4 : ℤ) ^ l := by
  let keep : ∀ {k : ℕ}, OctreeCoord k → OctreeCoord k → Prop :=
    fun a b ↦ classify a b = .self ∨ classify a b = .face
  have h := card_parent_child_fiber keep interactionList_ev
    (fun a b hk ↦ classify_parent_ev hk)
    (fun a b ↦ by
      rw [mem_interactionList_ev_iff]
      cases h1 : classify (parentCoord a) (parentCoord b) <;>
        cases h2 : classify a b <;>
        simp only [keep, h1, h2] <;> decide) (l := l)
  have hk_eq : ∀ k,
      (Finset.univ.filter (fun q : OctreeCoord k × OctreeCoord k ↦ keep q.1 q.2)).card =
      (densePairsEV k).card := fun k ↦ by
    congr 1; ext ⟨a, b⟩
    simp only [keep, Finset.mem_filter, Finset.mem_univ, true_and, mem_densePairsEV, mem_finsetF,
      classify_eq_self_iff]
  rw [hk_eq l, hk_eq (l + 1)] at h
  rw [h, card_densePairsEV_int l, card_densePairsEV_int (l + 1), pow_succ, pow_succ]
  ring

/-- Exact cumulative well-separated block count for HODLR(EV):
$7 \cdot \mathrm{count} = 288 \cdot 8^L - 672 \cdot 4^L + 384$. -/
theorem totalILCount_ev_wellSep_int (L : ℕ) :
    7 * (totalILCount interactionList_ev .wellSeparated L : ℤ) =
      288 * (8 : ℤ) ^ L - 672 * (4 : ℤ) ^ L + 384 := by
  rw [totalILCount]
  push_cast
  rw [Finset.mul_sum]
  have hsum : ∑ x ∈ Finset.range L,
      7 * ((Finset.univ.filter (fun p : OctreeCoord (x + 1) × OctreeCoord (x + 1) ↦
        p.2 ∈ interactionList_ev p.1 ∧ classify p.1 p.2 = .wellSeparated)).card : ℤ) =
      ∑ x ∈ Finset.range L, (2016 * (8 : ℤ) ^ x - 2016 * (4 : ℤ) ^ x) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [card_level_ev_wellSep_int l]
    ring
  rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h8 := sum_geom_eight L
  have h4 := sum_geom_four L
  linear_combination 288 * h8 - 672 * h4

/-- Exact cumulative vertex-sharing block count for HODLR(EV):
$7 \cdot \mathrm{count} = 32 \cdot 8^L - 56 \cdot 4^L + 24$. -/
theorem totalILCount_ev_vertex_int (L : ℕ) :
    7 * (totalILCount interactionList_ev .vertex L : ℤ) =
      32 * (8 : ℤ) ^ L - 56 * (4 : ℤ) ^ L + 24 := by
  rw [totalILCount]
  push_cast
  rw [Finset.mul_sum]
  have hsum : ∑ x ∈ Finset.range L,
      7 * ((Finset.univ.filter (fun p : OctreeCoord (x + 1) × OctreeCoord (x + 1) ↦
        p.2 ∈ interactionList_ev p.1 ∧ classify p.1 p.2 = .vertex)).card : ℤ) =
      ∑ x ∈ Finset.range L, (224 * (8 : ℤ) ^ x - 168 * (4 : ℤ) ^ x) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [card_level_ev_vertex_int l]
    ring
  rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h8 := sum_geom_eight L
  have h4 := sum_geom_four L
  linear_combination 32 * h8 - 56 * h4

/-- Exact cumulative edge-sharing block count for HODLR(EV):
$7 \cdot \mathrm{count} = 72 \cdot 8^L - 112 \cdot 4^L + 40$. -/
theorem totalILCount_ev_edge_int (L : ℕ) :
    7 * (totalILCount interactionList_ev .edge L : ℤ) =
      72 * (8 : ℤ) ^ L - 112 * (4 : ℤ) ^ L + 40 := by
  have hsplit : ∀ l,
      (Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
        p.2 ∈ interactionList_ev p.1)).card =
      (Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
        p.2 ∈ interactionList_ev p.1 ∧ classify p.1 p.2 = .edge)).card +
      (Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
        p.2 ∈ interactionList_ev p.1 ∧ classify p.1 p.2 = .vertex)).card +
      (Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
        p.2 ∈ interactionList_ev p.1 ∧ classify p.1 p.2 = .wellSeparated)).card := fun l ↦ by
    let S := Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
      p.2 ∈ interactionList_ev p.1)
    let SE := S.filter (fun p ↦ classify p.1 p.2 = .edge)
    let SV := S.filter (fun p ↦ classify p.1 p.2 = .vertex)
    let SW := S.filter (fun p ↦ classify p.1 p.2 = .wellSeparated)
    have hun : S = SE ∪ (SV ∪ SW) := by
      ext ⟨i, j⟩
      simp only [S, SE, SV, SW, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        have hm := (mem_interactionList_ev_iff.mp h).2
        rcases hm with he | hv | hw
        · left; exact ⟨h, he⟩
        · right; left; exact ⟨h, hv⟩
        · right; right; exact ⟨h, hw⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint SE (SV ∪ SW) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [SE, SV, SW, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h2 with h2 | h2 <;> [rw [h1.2] at h2; rw [h1.2] at h2] <;> cases h2.2
    have hd2 : Disjoint SV SW := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [SV, SW, Finset.mem_filter] at h1 h2
      rw [h1.2] at h2; cases h2.2
    have hcard := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2] at hcard
    simpa only [S, SE, SV, SW, Finset.filter_filter, add_assoc] using hcard
  have hsum_all : totalILAllCount interactionList_ev L =
      totalILCount interactionList_ev .edge L +
      totalILCount interactionList_ev .vertex L +
      totalILCount interactionList_ev .wellSeparated L := by
    simp only [totalILAllCount, totalILCount, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ hsplit l
  have hall_int : (totalILAllCount interactionList_ev L : ℤ) =
      ∑ x ∈ Finset.range L, (392 * (8 : ℤ) ^ x - 360 * (4 : ℤ) ^ x) := by
    rw [totalILAllCount]
    push_cast
    exact Finset.sum_congr rfl fun l _ ↦ card_level_ev_all_int l
  have h7all : 7 * (totalILAllCount interactionList_ev L : ℤ) =
      392 * (8 : ℤ) ^ L - 840 * (4 : ℤ) ^ L + 448 := by
    rw [hall_int, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h8 := sum_geom_eight L
    have h4 := sum_geom_four L
    linear_combination 392 * h8 - 840 * h4
  have hsum_z : (totalILAllCount interactionList_ev L : ℤ) =
      (totalILCount interactionList_ev .edge L : ℤ) +
      (totalILCount interactionList_ev .vertex L : ℤ) +
      (totalILCount interactionList_ev .wellSeparated L : ℤ) := by
    exact_mod_cast hsum_all
  have hv := totalILCount_ev_vertex_int L
  have hw := totalILCount_ev_wellSep_int L
  linarith

/-- Exact cumulative face-sharing block count for HODLR(EV): `0`. -/
theorem totalILCount_ev_face (L : ℕ) :
    totalILCount interactionList_ev .face L = 0 := by
  refine Finset.sum_eq_zero fun l _ ↦ Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
  rintro ⟨i, j⟩ _ ⟨hij, hf⟩
  rcases (mem_interactionList_ev_iff.mp hij).2 with he | hv | hw <;> rw [hf] at * <;> cases ‹_›

/-! ### 3. Exact HODLR3D cumulative counts -/

private lemma card_level_hodlr3d_vertex_int (l : ℕ) :
    ((Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
        p.2 ∈ interactionList p.1 ∧ classify p.1 p.2 = .vertex)).card : ℤ) =
      ((pairSetVertex (l + 1)).card : ℤ) - ((pairSetVertex l).card : ℤ) := by
  let Vnext := pairSetVertex (l + 1)
  let Vprev := pairSetVertex l
  let Vself := Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
    p.2 ∈ interactionList p.1 ∧ classify p.1 p.2 = .vertex)
  let VparentV := Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
    classify (parentCoord p.1) (parentCoord p.2) = .vertex ∧ classify p.1 p.2 = .vertex)
  have hun : Vself ∪ VparentV = Vnext := by
    ext ⟨i, j⟩
    dsimp only [Vself, VparentV, Vnext]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_pairSetVertex,
      mem_interactionList_iff]
    constructor
    · rintro (⟨_, hv⟩ | ⟨_, hv⟩) <;> exact hv
    · intro hv
      have hnp : classify (parentCoord i) (parentCoord j) ≠ .wellSeparated := by
        rw [ne_eq, classify_eq_wellSeparated_iff, isWellSeparated_iff]
        push Not
        intro d
        have hvd := (classify_eq_vertex_iff_forall i j).mp hv d
        rw [coordAbsDiff_def] at hvd
        simp only [parentCoord_apply]
        omega
      cases hp : classify (parentCoord i) (parentCoord j)
      · exact Or.inl ⟨⟨Or.inl rfl, Or.inl hv⟩, hv⟩
      · exact Or.inl ⟨⟨Or.inr (Or.inr rfl), Or.inl hv⟩, hv⟩
      · exact Or.inl ⟨⟨Or.inr (Or.inl rfl), Or.inl hv⟩, hv⟩
      · exact Or.inr ⟨rfl, hv⟩
      · exact absurd hp hnp
  have hdisj : Disjoint Vself VparentV := by
    rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
    simp only [Vself, VparentV, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_interactionList_iff] at h1 h2
    rcases h1.1.1 with hp | hp | hp <;> rw [h2.1] at hp <;> cases hp
  have hPV : VparentV.card = Vprev.card := by
    let P1C1 := Finset.univ.filter (fun p : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦
      axisDiff1 (2 ^ l)
        (⟨p.1.val / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.1.isLt (pow_succ' 2 l))⟩,
         ⟨p.2.val / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2.isLt (pow_succ' 2 l))⟩) = 1 ∧
      axisDiff1 (2 ^ (l + 1)) p = 1)
    have hcard : VparentV.card =
        (Finset.univ.filter (fun q : (Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1))) ×
            (Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1))) × (Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1))) ↦
          q.1 ∈ P1C1 ∧ q.2.1 ∈ P1C1 ∧ q.2.2 ∈ P1C1)).card := by
      refine card_equiv_filter (octreePairAxisEquiv (l + 1)) _ _ fun ⟨i, j⟩ ↦ ?_
      dsimp only [VparentV, P1C1]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, classify_eq_vertex_iff_forall,
        octreePairAxisEquiv_apply]
      have hpd := coordAbsDiff_parentCoord_eq_axisDiff1 i j
      have hcd : ∀ d : Fin 3, coordAbsDiff i j d = axisDiff1 (2 ^ (l + 1)) (i d, j d) :=
        fun d ↦ by rw [coordAbsDiff_def, axisDiff1_def]
      constructor
      · rintro ⟨hp, hc⟩
        exact ⟨⟨by rw [← hpd 0]; exact hp 0, by rw [← hcd 0]; exact hc 0⟩,
               ⟨by rw [← hpd 1]; exact hp 1, by rw [← hcd 1]; exact hc 1⟩,
               ⟨by rw [← hpd 2]; exact hp 2, by rw [← hcd 2]; exact hc 2⟩⟩
      · rintro ⟨h0, h1, h2⟩
        refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
        · fin_cases d
          · change coordAbsDiff (parentCoord i) (parentCoord j) 0 = 1
            rw [hpd 0]; exact h0.1
          · change coordAbsDiff (parentCoord i) (parentCoord j) 1 = 1
            rw [hpd 1]; exact h1.1
          · change coordAbsDiff (parentCoord i) (parentCoord j) 2 = 1
            rw [hpd 2]; exact h2.1
        · fin_cases d
          · change coordAbsDiff i j 0 = 1; rw [hcd 0]; exact h0.2
          · change coordAbsDiff i j 1 = 1; rw [hcd 1]; exact h1.2
          · change coordAbsDiff i j 2 = 1; rw [hcd 2]; exact h2.2
    rw [hcard, card_prod_three, card_1d_parent_one_child_one]
    have h4 : (2 * (2 ^ l - 1)) * (2 * (2 ^ l - 1)) * (2 * (2 ^ l - 1)) =
        (8 * (2 ^ l - 1) ^ 3 : ℕ) := by ring
    have hp : 1 ≤ 2 ^ l := pow_two_pos' l
    have hz : ((2 ^ l - 1 : ℕ) : ℤ) = (2 : ℤ) ^ l - 1 := by
      rw [Nat.cast_sub hp]; push_cast; rfl
    have hprev := card_pairSetVertex_int l
    have h4p : (4 : ℤ) ^ l = (2 : ℤ) ^ l * (2 : ℤ) ^ l := by
      rw [show (4 : ℤ) = 2 * 2 by norm_num, mul_pow]
    have h8p : (8 : ℤ) ^ l = (2 : ℤ) ^ l * (2 : ℤ) ^ l * (2 : ℤ) ^ l := by
      rw [show (8 : ℤ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]
    rw [h4]
    zify
    rw [hz]
    dsimp only [Vprev]
    rw [hprev, h4p, h8p]
    ring
  have hsum : Vself.card + VparentV.card = Vnext.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  rw [hPV] at hsum
  have hsum_z : (Vself.card : ℤ) + (Vprev.card : ℤ) = (Vnext.card : ℤ) := by exact_mod_cast hsum
  dsimp only [Vself, Vprev, Vnext] at hsum_z
  omega

/-- Exact cumulative vertex-sharing block count for HODLR3D:
$8 \cdot 8^L - 24 \cdot 4^L + 24 \cdot 2^L - 8 = 8 (2^L - 1)^3$. -/
theorem totalILCount_hodlr3d_vertex_int (L : ℕ) :
    (totalILCount interactionList .vertex L : ℤ) =
      8 * (8 : ℤ) ^ L - 24 * (4 : ℤ) ^ L + 24 * (2 : ℤ) ^ L - 8 := by
  have htele : (totalILCount interactionList .vertex L : ℤ) =
      ∑ l ∈ Finset.range L,
        (((pairSetVertex (l + 1)).card : ℤ) - ((pairSetVertex l).card : ℤ)) := by
    rw [totalILCount]
    push_cast
    exact Finset.sum_congr rfl fun l _ ↦ card_level_hodlr3d_vertex_int l
  rw [htele, Finset.sum_range_sub (fun k ↦ ((pairSetVertex k).card : ℤ)) L,
    card_pairSetVertex_int L, card_pairSetVertex_int 0]
  norm_num

private lemma card_level_hodlr3d_all_int (l : ℕ) :
    ((Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
        p.2 ∈ interactionList p.1)).card : ℤ) =
      1064 * (8 : ℤ) ^ l - 1800 * (4 : ℤ) ^ l + 744 * (2 : ℤ) ^ l := by
  let keep : ∀ {k : ℕ}, OctreeCoord k → OctreeCoord k → Prop :=
    fun a b ↦ classify a b = .self ∨ classify a b = .face ∨ classify a b = .edge
  have h := card_parent_child_fiber keep interactionList
    (fun a b hk ↦ classify_parent_h3d hk)
    (fun a b ↦ by
      rw [mem_interactionList_iff]
      cases h1 : classify (parentCoord a) (parentCoord b) <;>
        cases h2 : classify a b <;>
        simp only [keep, h1, h2] <;> decide) (l := l)
  have hk_eq : ∀ k,
      (Finset.univ.filter (fun q : OctreeCoord k × OctreeCoord k ↦ keep q.1 q.2)).card =
      (densePairsHODLR3D k).card := fun k ↦ by
    congr 1; ext ⟨a, b⟩
    simp only [keep, Finset.mem_filter, Finset.mem_univ, true_and, mem_densePairsHODLR3D,
      mem_finsetE, mem_finsetF, classify_eq_self_iff]
    tauto
  rw [hk_eq l, hk_eq (l + 1)] at h
  rw [h, card_densePairsHODLR3D_int l, card_densePairsHODLR3D_int (l + 1),
    pow_succ, pow_succ, pow_succ]
  ring

/-- Exact cumulative interaction-list block count (all kinds) for HODLR3D:
$152 \cdot 8^L - 600 \cdot 4^L + 744 \cdot 2^L - 296$. -/
theorem totalILAllCount_hodlr3d_int (L : ℕ) :
    (totalILAllCount interactionList L : ℤ) =
      152 * (8 : ℤ) ^ L - 600 * (4 : ℤ) ^ L + 744 * (2 : ℤ) ^ L - 296 := by
  have hall_int : (totalILAllCount interactionList L : ℤ) =
      ∑ x ∈ Finset.range L, (1064 * (8 : ℤ) ^ x - 1800 * (4 : ℤ) ^ x + 744 * (2 : ℤ) ^ x) := by
    rw [totalILAllCount]
    push_cast
    exact Finset.sum_congr rfl fun l _ ↦ card_level_hodlr3d_all_int l
  rw [hall_int, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h8 := sum_geom_eight L
  have h4 := sum_geom_four L
  have h2 := sum_geom_two L
  linear_combination 152 * h8 - 600 * h4 + 744 * h2

/-- Exact cumulative well-separated block count for HODLR3D:
$144 \cdot 8^L - 576 \cdot 4^L + 720 \cdot 2^L - 288$. -/
theorem totalILCount_hodlr3d_wellSep_int (L : ℕ) :
    (totalILCount interactionList .wellSeparated L : ℤ) =
      144 * (8 : ℤ) ^ L - 576 * (4 : ℤ) ^ L + 720 * (2 : ℤ) ^ L - 288 := by
  have hsplit : ∀ l,
      (Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
        p.2 ∈ interactionList p.1)).card =
      (Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
        p.2 ∈ interactionList p.1 ∧ classify p.1 p.2 = .vertex)).card +
      (Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
        p.2 ∈ interactionList p.1 ∧ classify p.1 p.2 = .wellSeparated)).card := fun l ↦ by
    let S := Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
      p.2 ∈ interactionList p.1)
    let SV := S.filter (fun p ↦ classify p.1 p.2 = .vertex)
    let SW := S.filter (fun p ↦ classify p.1 p.2 = .wellSeparated)
    have hun : S = SV ∪ SW := by
      ext ⟨i, j⟩
      simp only [S, SV, SW, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        rcases (mem_interactionList_iff.mp h).2 with hv | hw
        · exact Or.inl ⟨h, hv⟩
        · exact Or.inr ⟨h, hw⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint SV SW := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [SV, SW, Finset.mem_filter] at h1 h2
      rw [h1.2] at h2; cases h2.2
    have hcard := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    simpa only [S, SV, SW, Finset.filter_filter] using hcard
  have hsum_all : totalILAllCount interactionList L =
      totalILCount interactionList .vertex L +
      totalILCount interactionList .wellSeparated L := by
    simp only [totalILAllCount, totalILCount, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ hsplit l
  have hall_closed := totalILAllCount_hodlr3d_int L
  have hsum_z : (totalILAllCount interactionList L : ℤ) =
      (totalILCount interactionList .vertex L : ℤ) +
      (totalILCount interactionList .wellSeparated L : ℤ) := by
    exact_mod_cast hsum_all
  have hv := totalILCount_hodlr3d_vertex_int L
  linarith

/-- Exact cumulative face- and edge-sharing block counts for HODLR3D: `0`. -/
theorem totalILCount_hodlr3d_face_edge (L : ℕ) :
    totalILCount interactionList .face L = 0 ∧
      totalILCount interactionList .edge L = 0 := by
  constructor <;>
  · refine Finset.sum_eq_zero fun l _ ↦ Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
    rintro ⟨i, j⟩ _ ⟨hij, hc⟩
    rcases (mem_interactionList_iff.mp hij).2 with hv | hw <;> rw [hc] at * <;> cases ‹_›

/-! ### 4. Exact $\mathcal{H}$-matrix ($\eta = \sqrt{3}$) cumulative counts -/

private lemma card_level_hmat_wellSep_int (l : ℕ) :
    ((Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
        p.2 ∈ interactionList_hmat p.1 ∧ classify p.1 p.2 = .wellSeparated)).card : ℤ) =
      1512 * (8 : ℤ) ^ l - 3240 * (4 : ℤ) ^ l + 2232 * (2 : ℤ) ^ l - 504 := by
  let keep : ∀ {k : ℕ}, OctreeCoord k → OctreeCoord k → Prop :=
    fun a b ↦ classify a b ≠ .wellSeparated
  have hflt : Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
      p.2 ∈ interactionList_hmat p.1 ∧ classify p.1 p.2 = .wellSeparated) =
      Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
        p.2 ∈ interactionList_hmat p.1) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_interactionList_hmat_iff]
    tauto
  rw [hflt]
  have h := card_parent_child_fiber keep interactionList_hmat
    (fun a b hk ↦ classify_parent_near hk)
    (fun a b ↦ by
      rw [mem_interactionList_hmat_iff]
      change _ ↔ classify (parentCoord a) (parentCoord b) ≠ .wellSeparated ∧
        ¬ classify a b ≠ .wellSeparated
      simp only [not_not, and_comm]) (l := l)
  have hk_eq : ∀ k,
      (Finset.univ.filter (fun q : OctreeCoord k × OctreeCoord k ↦ keep q.1 q.2)).card =
      (densePairsHMat k).card := fun k ↦ rfl
  rw [hk_eq l, hk_eq (l + 1)] at h
  rw [h, card_densePairsHMat_int l, card_densePairsHMat_int (l + 1),
    pow_succ, pow_succ, pow_succ]
  ring

/-- Exact cumulative well-separated block count for $\mathcal{H}$-matrix ($\eta = \sqrt{3}$):
$216 \cdot 8^L - 1080 \cdot 4^L + 2232 \cdot 2^L - 504 L - 1368$. -/
theorem totalILCount_hmat_wellSep_int (L : ℕ) :
    (totalILCount interactionList_hmat .wellSeparated L : ℤ) =
      216 * (8 : ℤ) ^ L - 1080 * (4 : ℤ) ^ L + 2232 * (2 : ℤ) ^ L - 504 * (L : ℤ) - 1368 := by
  rw [totalILCount]
  push_cast
  have hsum : ∑ x ∈ Finset.range L,
      ((Finset.univ.filter (fun p : OctreeCoord (x + 1) × OctreeCoord (x + 1) ↦
        p.2 ∈ interactionList_hmat p.1 ∧ classify p.1 p.2 = .wellSeparated)).card : ℤ) =
      ∑ x ∈ Finset.range L, (1512 * (8 : ℤ) ^ x - 3240 * (4 : ℤ) ^ x + 2232 * (2 : ℤ) ^ x - 504) :=
    Finset.sum_congr rfl fun l _ ↦ card_level_hmat_wellSep_int l
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range]
  have h8 := sum_geom_eight L
  have h4 := sum_geom_four L
  have h2 := sum_geom_two L
  simp only [nsmul_eq_mul]
  linear_combination 216 * h8 - 1080 * h4 + 2232 * h2

/-- Exact cumulative face-, edge-, and vertex-sharing block counts for $\mathcal{H}$-matrix: `0`. -/
theorem totalILCount_hmat_non_wellSep (L : ℕ) :
    totalILCount interactionList_hmat .face L = 0 ∧
      totalILCount interactionList_hmat .edge L = 0 ∧
      totalILCount interactionList_hmat .vertex L = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · refine Finset.sum_eq_zero fun l _ ↦ Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
    rintro ⟨i, j⟩ _ ⟨hij, hc⟩
    have hw := (mem_interactionList_hmat_iff.mp hij).2
    rw [hc] at hw; cases hw

/-- Exact cumulative interaction-list block count (all kinds) for $\mathcal{H}$-matrix
($\eta = \sqrt{3}$): $216 \cdot 8^L - 1080 \cdot 4^L + 2232 \cdot 2^L - 504 L - 1368$. -/
theorem totalILAllCount_hmat_int (L : ℕ) :
    (totalILAllCount interactionList_hmat L : ℤ) =
      216 * (8 : ℤ) ^ L - 1080 * (4 : ℤ) ^ L + 2232 * (2 : ℤ) ^ L - 504 * (L : ℤ) - 1368 := by
  have heq : totalILAllCount interactionList_hmat L =
      totalILCount interactionList_hmat .wellSeparated L := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1; ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨h, (mem_interactionList_hmat_iff.mp h).2⟩, fun h ↦ h.1⟩
  rw [heq, totalILCount_hmat_wellSep_int]

/-! ### 5. Leaf-pair coverage conservation law from `hodlr3d_block_partition` -/

private lemma keep_anc_mono {L a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) {i j : OctreeCoord L}
    (h : classify (ancCoord b hb i) (ancCoord b hb j) = .self ∨
      classify (ancCoord b hb i) (ancCoord b hb j) = .face ∨
      classify (ancCoord b hb i) (ancCoord b hb j) = .edge) :
    classify (ancCoord a (hab.trans hb) i) (ancCoord a (hab.trans hb) j) = .self ∨
      classify (ancCoord a (hab.trans hb) i) (ancCoord a (hab.trans hb) j) = .face ∨
      classify (ancCoord a (hab.trans hb) i) (ancCoord a (hab.trans hb) j) = .edge := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    exact h
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact h
    · have h' := classify_parent_h3d h
      rw [parentCoord_ancCoord hb i, parentCoord_ancCoord hb j] at h'
      exact ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hb) h'

private lemma card_ancCoord_pair_fiber {L k : ℕ} (hk : k ≤ L)
    (S : Finset (OctreeCoord k × OctreeCoord k)) :
    (Finset.univ.filter (fun q : OctreeCoord L × OctreeCoord L ↦
      (ancCoord k hk q.1, ancCoord k hk q.2) ∈ S)).card =
      64 ^ (L - k) * S.card := by
  let m := L - k
  have hm_pos : 0 < 2 ^ m := pow_pos zero_lt_two m
  have hpow : 2 ^ L = 2 ^ m * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  let e1 : OctreeCoord L ≃ OctreeCoord k × OctreeCoord m :=
    { toFun := fun q ↦
        (ancCoord k hk q, fun d ↦ ⟨(q d).val % 2 ^ m, Nat.mod_lt _ hm_pos⟩)
      invFun := fun ⟨a, r⟩ d ↦
        ⟨2 ^ m * (a d).val + (r d).val, by
          have ha : (a d).val + 1 ≤ 2 ^ k := (a d).isLt
          have hr : (r d).val < 2 ^ m := (r d).isLt
          have hmul : 2 ^ m * (a d).val + (r d).val < 2 ^ m * (a d).val + 2 ^ m :=
            Nat.add_lt_add_left hr _
          have hmul2 : 2 ^ m * (a d).val + 2 ^ m = 2 ^ m * ((a d).val + 1) := by ring
          have hmul3 : 2 ^ m * ((a d).val + 1) ≤ 2 ^ m * 2 ^ k := Nat.mul_le_mul_left _ ha
          omega⟩
      left_inv := fun q ↦ by
        ext d
        simp only [ancCoord_apply]
        dsimp only [m]
        exact Nat.div_add_mod (q d).val (2 ^ (L - k))
      right_inv := fun ⟨a, r⟩ ↦ by
        ext d
        · simp only [ancCoord_apply]
          have hr : (r d).val < 2 ^ m := (r d).isLt
          dsimp only [m] at hr hm_pos ⊢
          rw [Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hr, add_zero]
        · have hr : (r d).val < 2 ^ m := (r d).isLt
          dsimp only [m] at hr ⊢
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr] }
  let e : {q : OctreeCoord L × OctreeCoord L // (ancCoord k hk q.1, ancCoord k hk q.2) ∈ S} ≃
      S × (OctreeCoord m × OctreeCoord m) :=
    { toFun := fun ⟨⟨q1, q2⟩, hq⟩ ↦
        ⟨⟨(ancCoord k hk q1, ancCoord k hk q2), hq⟩, (e1 q1).2, (e1 q2).2⟩
      invFun := fun ⟨⟨⟨a, b⟩, hab⟩, r1, r2⟩ ↦
        ⟨(e1.symm (a, r1), e1.symm (b, r2)), by
          have h1 : ancCoord k hk (e1.symm (a, r1)) = a := by
            have := congrArg Prod.fst (e1.apply_symm_apply (a, r1)); simpa [e1] using this
          have h2 : ancCoord k hk (e1.symm (b, r2)) = b := by
            have := congrArg Prod.fst (e1.apply_symm_apply (b, r2)); simpa [e1] using this
          rwa [h1, h2]⟩
      left_inv := fun ⟨⟨q1, q2⟩, hq⟩ ↦ by
        ext d
        · exact congrArg (fun x : OctreeCoord L ↦ (x d).val) (e1.symm_apply_apply q1)
        · exact congrArg (fun x : OctreeCoord L ↦ (x d).val) (e1.symm_apply_apply q2)
      right_inv := fun ⟨⟨⟨a, b⟩, hab⟩, r1, r2⟩ ↦ by
        have ha1 := congrArg Prod.fst (e1.apply_symm_apply (a, r1))
        have hr1 := congrArg Prod.snd (e1.apply_symm_apply (a, r1))
        have hb1 := congrArg Prod.fst (e1.apply_symm_apply (b, r2))
        have hr2 := congrArg Prod.snd (e1.apply_symm_apply (b, r2))
        ext d
        · exact congrArg (fun x : OctreeCoord k ↦ (x d).val) ha1
        · exact congrArg (fun x : OctreeCoord k ↦ (x d).val) hb1
        · exact congrArg (fun x : OctreeCoord m ↦ (x d).val) hr1
        · exact congrArg (fun x : OctreeCoord m ↦ (x d).val) hr2 }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_coe, Fintype.card_prod, card_octreeCoord] at hcard
  dsimp only [m] at hcard
  rw [Fintype.card_subtype] at hcard
  rw [hcard]
  have h64 : 64 ^ (L - k) = 8 ^ (L - k) * 8 ^ (L - k) := by
    rw [show (64 : ℕ) = 8 * 8 by norm_num, mul_pow]
  rw [h64]
  ring

/-- Exact leaf-pair conservation law for HODLR3D: weighting each level-`k` (`1 ≤ k ≤ L`)
interaction-list block by `64 ^ (L - k)` and adding the leaf dense blocks yields `64 ^ L`. -/
theorem leafCoverage_hodlr3d (L : ℕ) :
    (densePairsHODLR3D L).card +
      ∑ l : Fin L,
        64 ^ (L - (l.val + 1)) *
          (Finset.univ.filter (fun p : OctreeCoord (l.val + 1) × OctreeCoord (l.val + 1) ↦
            p.2 ∈ interactionList p.1)).card = 64 ^ L := by
  let D := densePairsHODLR3D L
  let B (l : Fin L) :=
    Finset.univ.filter (fun p : OctreeCoord (l.val + 1) × OctreeCoord (l.val + 1) ↦
      p.2 ∈ interactionList p.1)
  let F (l : Fin L) : Finset (OctreeCoord L × OctreeCoord L) :=
    Finset.univ.filter (fun q ↦
      ancCoord (l.val + 1) l.isLt q.2 ∈ interactionList (ancCoord (l.val + 1) l.isLt q.1))
  have hpart : D ∪ Finset.univ.biUnion F = Finset.univ := by
    ext ⟨i, j⟩
    dsimp only [D, F]
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
      iff_true, mem_densePairsHODLR3D]
    rcases hodlr3d_block_partition i j with ⟨hd, _⟩ | ⟨⟨l, hl, _⟩, _⟩
    · exact Or.inl hd
    · exact Or.inr ⟨l, hl⟩
  have hkeepD : ∀ {i j : OctreeCoord L}, (i, j) ∈ D →
      classify (ancCoord L le_rfl i) (ancCoord L le_rfl j) = .self ∨
      classify (ancCoord L le_rfl i) (ancCoord L le_rfl j) = .face ∨
      classify (ancCoord L le_rfl i) (ancCoord L le_rfl j) = .edge := by
    intro i j hD
    dsimp only [D] at hD
    simp only [mem_densePairsHODLR3D, mem_finsetE, mem_finsetF, ← classify_eq_self_iff] at hD
    simp only [ancCoord_self]
    tauto
  have hdisjDF : ∀ l : Fin L, Disjoint D (F l) := fun l ↦ by
    rw [Finset.disjoint_left]; rintro ⟨i, j⟩ hD hFl
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, mem_interactionList_iff] at hFl
    have hanc := keep_anc_mono l.isLt le_rfl (hkeepD hD)
    rcases hFl.2 with hvw | hvw <;> rcases hanc with hc | hc | hc <;> rw [hc] at hvw <;> cases hvw
  have hdisjD : Disjoint D (Finset.univ.biUnion F) := by
    rw [Finset.disjoint_left]; intro q hD hU
    rcases Finset.mem_biUnion.mp hU with ⟨l, _, hl⟩
    exact Finset.disjoint_left.mp (hdisjDF l) hD hl
  have hpairF : Set.PairwiseDisjoint (Finset.univ : Finset (Fin L)) F := by
    intro l₁ _ l₂ _ hne
    change Disjoint (F l₁) (F l₂)
    rw [Finset.disjoint_left]; rintro ⟨i, j⟩ h1 h2
    have hlt_or : l₁.val < l₂.val ∨ l₂.val < l₁.val :=
      lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h))
    have hcontra : ∀ (a b : Fin L), a.val < b.val → (i, j) ∈ F a → (i, j) ∈ F b → False := by
      intro a b hab ha hb
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, mem_interactionList_iff] at ha hb
      have hpa := hb.1
      rw [parentCoord_ancCoord b.isLt i, parentCoord_ancCoord b.isLt j] at hpa
      have hpa' : classify (ancCoord b.val (Nat.le_of_lt b.isLt) i)
          (ancCoord b.val (Nat.le_of_lt b.isLt) j) = .self ∨
          classify (ancCoord b.val (Nat.le_of_lt b.isLt) i)
            (ancCoord b.val (Nat.le_of_lt b.isLt) j) = .face ∨
          classify (ancCoord b.val (Nat.le_of_lt b.isLt) i)
            (ancCoord b.val (Nat.le_of_lt b.isLt) j) = .edge := by
        rcases hpa with h | h | h <;> simp [h]
      have hanc := keep_anc_mono (show a.val + 1 ≤ b.val by omega) (Nat.le_of_lt b.isLt) hpa'
      rcases ha.2 with hvw | hvw <;> rcases hanc with hc | hc | hc <;> rw [hc] at hvw <;> cases hvw
    rcases hlt_or with hlt | hgt
    · exact hcontra l₁ l₂ hlt h1 h2
    · exact hcontra l₂ l₁ hgt h2 h1
  have hcardF : ∀ l : Fin L, (F l).card = 64 ^ (L - (l.val + 1)) * (B l).card := fun l ↦ by
    have heq : F l = Finset.univ.filter (fun q : OctreeCoord L × OctreeCoord L ↦
        (ancCoord (l.val + 1) l.isLt q.1, ancCoord (l.val + 1) l.isLt q.2) ∈ B l) := by
      ext ⟨i, j⟩; simp [F, B]
    rw [heq, card_ancCoord_pair_fiber l.isLt (B l)]
  have huniv : (Finset.univ : Finset (OctreeCoord L × OctreeCoord L)).card = 64 ^ L := by
    rw [Finset.card_univ, Fintype.card_prod, card_octreeCoord,
      show (64 : ℕ) = 8 * 8 by norm_num, mul_pow]
  have hsum := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisjD, Finset.card_biUnion (fun a ha b hb ↦ hpairF ha hb),
    huniv] at hsum
  rw [← hsum]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ (hcardF l).symm

/-! ### 6. Comparisons between HODLR3D and $\mathcal{H}$-matrix ($\eta = \sqrt{3}$) -/

/-- Exact excess of leaf dense blocks in $\mathcal{H}$-matrix ($\eta = \sqrt{3}$) over HODLR3D:
$8 \cdot (2^L - 1)^3$. -/
theorem card_densePairsHMat_sub_hodlr3d_int (L : ℕ) :
    ((densePairsHMat L).card : ℤ) - ((densePairsHODLR3D L).card : ℤ) =
      8 * ((2 : ℤ) ^ L - 1) ^ 3 := by
  rw [card_densePairsHMat_int, card_densePairsHODLR3D_int]
  have h4 : (4 : ℤ) ^ L = (2 : ℤ) ^ L * (2 : ℤ) ^ L := by
    rw [show (4 : ℤ) = 2 * 2 by norm_num, mul_pow]
  have h8 : (8 : ℤ) ^ L = (2 : ℤ) ^ L * (2 : ℤ) ^ L * (2 : ℤ) ^ L := by
    rw [show (8 : ℤ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]
  rw [h4, h8]
  ring

/-- For every depth `L ≥ 1`, HODLR3D has strictly fewer leaf dense blocks than $\mathcal{H}$-matrix
($\eta = \sqrt{3}$). -/
theorem card_densePairsHODLR3D_lt_card_densePairsHMat {L : ℕ} (hL : 1 ≤ L) :
    (densePairsHODLR3D L).card < (densePairsHMat L).card := by
  have h2 : (2 : ℤ) ≤ (2 : ℤ) ^ L := by
    have : 2 ≤ 2 ^ L := Nat.le_self_pow (by omega) 2
    exact_mod_cast this
  have hgap := card_densePairsHMat_sub_hodlr3d_int L
  have hpos : (0 : ℤ) < 8 * ((2 : ℤ) ^ L - 1) ^ 3 :=
    mul_pos (by norm_num) (pow_pos (by omega) 3)
  omega

/-- At depth `L = 1`, HODLR3D compresses $8$ vertex-sharing blocks while $\mathcal{H}$-matrix
($\eta = \sqrt{3}$) compresses $0$ blocks, refuting the claim at line 734 for $L = 1$. -/
theorem totalILAllCount_hodlr3d_one_gt_hmat :
    totalILAllCount interactionList_hmat 1 < totalILAllCount interactionList 1 := by
  have h1 : (totalILAllCount interactionList 1 : ℤ) = 8 := by
    rw [totalILAllCount_hodlr3d_int]; norm_num
  have h2 : (totalILAllCount interactionList_hmat 1 : ℤ) = 0 := by
    rw [totalILAllCount_hmat_int]; norm_num
  omega

/-- For all depths `L ≥ 2`, $\mathcal{H}$-matrix ($\eta = \sqrt{3}$) compresses strictly more
interaction-list blocks than HODLR3D. -/
theorem totalILAllCount_hodlr3d_lt_hmat {L : ℕ} (hL : 2 ≤ L) :
    totalILAllCount interactionList L < totalILAllCount interactionList_hmat L := by
  have hdiff : (totalILAllCount interactionList_hmat L : ℤ) -
      (totalILAllCount interactionList L : ℤ) =
      64 * (8 : ℤ) ^ L - 480 * (4 : ℤ) ^ L + 1488 * (2 : ℤ) ^ L - 504 * (L : ℤ) - 1072 := by
    rw [totalILAllCount_hmat_int, totalILAllCount_hodlr3d_int]
    ring
  have hpos : (0 : ℤ) <
      64 * (8 : ℤ) ^ L - 480 * (4 : ℤ) ^ L + 1488 * (2 : ℤ) ^ L - 504 * (L : ℤ) - 1072 := by
    rcases Nat.eq_or_lt_of_le hL with rfl | hge3
    · norm_num
    · have h3 : 3 ≤ L := hge3
      have h2ge8 : (8 : ℤ) ≤ (2 : ℤ) ^ L := by
        have : 2 ^ 3 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) h3
        exact_mod_cast this
      have h8_dom : 480 * (4 : ℤ) ^ L ≤ 64 * (8 : ℤ) ^ L := by
        have h48 : (8 : ℤ) ^ L = (4 : ℤ) ^ L * (2 : ℤ) ^ L := by
          rw [show (8 : ℤ) = 4 * 2 by norm_num, mul_pow]
        have h4pos : (0 : ℤ) ≤ (4 : ℤ) ^ L := by positivity
        rw [h48]
        nlinarith
      have hlin : (504 * (L : ℤ) + 1072 : ℤ) < 1488 * (2 : ℤ) ^ L := by
        have hind : ∀ k : ℕ, 504 * ((k + 3 : ℕ) : ℤ) + 1072 < 1488 * (2 : ℤ) ^ (k + 3) := by
          intro k
          induction k with
          | zero => norm_num
          | succ k ih =>
            push_cast at ih ⊢
            rw [pow_succ]
            linarith
        obtain ⟨k, rfl⟩ : ∃ k, L = k + 3 := ⟨L - 3, by omega⟩
        exact hind k
      linarith
  omega

/-! ### 7. Counterexamples to the closed-form formula discrepancies in Tables 3–6 -/

/-- Table 3 (`\label{tab:dense3d}`), row 2: HODLR(EV) printed `$9 \cdot 8^L - 2 \cdot 4^{L+1}$`
disagrees with `(densePairsEV 1).card = 32` at `L = 1` (gives `40`). -/
theorem table3_ev_counterexample :
    ((densePairsEV 1).card : ℤ) ≠ 9 * (8 : ℤ) ^ 1 - 2 * (4 : ℤ) ^ (1 + 1) := by
  rw [card_densePairsEV_int 1]; norm_num

/-- Table 3 (`\label{tab:dense3d}`), row 3: HODLR3D printed
`$\frac{1}{3}(67 \cdot 8^L - 120 \cdot 4^L + 56 \cdot 2^L)$` disagrees with
`(densePairsHODLR3D 2).card = 784` at `L = 2` (gives `864`). -/
theorem table3_hodlr3d_counterexample :
    ((densePairsHODLR3D 2).card : ℚ) ≠
      ((67 : ℚ) * (8 : ℚ) ^ 2 - 120 * (4 : ℚ) ^ 2 + 56 * (2 : ℚ) ^ 2) / 3 := by
  have h : ((densePairsHODLR3D 2).card : ℤ) = 784 :=
    (card_densePairsHODLR3D_int 2).trans (by norm_num)
  have hq : ((densePairsHODLR3D 2).card : ℚ) = 784 := by exact_mod_cast h
  rw [hq]; norm_num

/-- Table 3 (`\label{tab:dense3d}`), row 4: $\mathcal{H}$-matrix printed
`$\frac{1}{7}(223 \cdot 8^L - 126 \cdot 4^{L+1} + 49 \cdot 2^{L+3} - 104)$` disagrees with
`(densePairsHMat 2).card = 1000` at `L = 2` (gives `1096`). -/
theorem table3_hmat_counterexample :
    ((densePairsHMat 2).card : ℚ) ≠
      ((223 : ℚ) * (8 : ℚ) ^ 2 - 126 * (4 : ℚ) ^ (2 + 1) +
        49 * (2 : ℚ) ^ (2 + 3) - 104) / 7 := by
  have h : ((densePairsHMat 2).card : ℤ) = 1000 :=
    (card_densePairsHMat_int 2).trans (by norm_num)
  have hq : ((densePairsHMat 2).card : ℚ) = 1000 := by exact_mod_cast h
  rw [hq]; norm_num

/-- Table 4 (`\label{tab:lrfar}`), row 2: HODLR(EV) printed
`$\frac{1}{21}(18 \cdot 8^{L+2} - 42 \cdot 4^{L+3} + 1536)$` disagrees with the exact
well-separated block count `1152` at `L = 2` (gives `1536`). -/
theorem table4_ev_counterexample :
    (totalILCount interactionList_ev .wellSeparated 2 : ℚ) ≠
      ((18 : ℚ) * (8 : ℚ) ^ (2 + 2) - 42 * (4 : ℚ) ^ (2 + 3) + 1536) / 21 := by
  have h : 7 * (totalILCount interactionList_ev .wellSeparated 2 : ℤ) = 7 * 1152 :=
    (totalILCount_ev_wellSep_int 2).trans (by norm_num)
  have hq : (totalILCount interactionList_ev .wellSeparated 2 : ℚ) = 1152 := by
    have hz : (totalILCount interactionList_ev .wellSeparated 2 : ℤ) = 1152 := by omega
    exact_mod_cast hz
  rw [hq]; norm_num

/-- Table 4 (`\label{tab:lrfar}`), row 3: HODLR3D printed
`$\frac{1}{21}(444 \cdot 8^{L+1} - 63 \cdot 4^{L+4} + 735 \cdot 2^{L+5} - 10944)$` disagrees
with the exact well-separated block count `2592` at `L = 2` (gives `2496`). -/
theorem table4_hodlr3d_counterexample :
    (totalILCount interactionList .wellSeparated 2 : ℚ) ≠
      ((444 : ℚ) * (8 : ℚ) ^ (2 + 1) - 63 * (4 : ℚ) ^ (2 + 4) +
        735 * (2 : ℚ) ^ (2 + 5) - 10944) / 21 := by
  have h : (totalILCount interactionList .wellSeparated 2 : ℤ) = 2592 :=
    (totalILCount_hodlr3d_wellSep_int 2).trans (by norm_num)
  have hq : (totalILCount interactionList .wellSeparated 2 : ℚ) = 2592 := by exact_mod_cast h
  rw [hq]; norm_num

/-- Table 4 (`\label{tab:lrfar}`), row 4: $\mathcal{H}$-matrix printed
`$\frac{1}{7}(223 \cdot 8^{L+1} - 630 \cdot 4^{L+2} x + 1519 \cdot 2^{L+4} - 6552 L - 16008)$`;
for every `x : ℚ`, this expression fails to match the exact counts at `L = 1` (`0`) and `L = 2`
(`3096`) simultaneously. -/
theorem table4_hmat_counterexample (x : ℚ) :
    (totalILCount interactionList_hmat .wellSeparated 1 : ℚ) ≠
        ((223 : ℚ) * (8 : ℚ) ^ (1 + 1) - 630 * (4 : ℚ) ^ (1 + 2) * x +
          1519 * (2 : ℚ) ^ (1 + 4) - 6552 * 1 - 16008) / 7 ∨
      (totalILCount interactionList_hmat .wellSeparated 2 : ℚ) ≠
        ((223 : ℚ) * (8 : ℚ) ^ (2 + 1) - 630 * (4 : ℚ) ^ (2 + 2) * x +
          1519 * (2 : ℚ) ^ (2 + 4) - 6552 * 2 - 16008) / 7 := by
  have h1 : (totalILCount interactionList_hmat .wellSeparated 1 : ℤ) = 0 :=
    (totalILCount_hmat_wellSep_int 1).trans (by norm_num)
  have h2 : (totalILCount interactionList_hmat .wellSeparated 2 : ℤ) = 3096 :=
    (totalILCount_hmat_wellSep_int 2).trans (by norm_num)
  have hq1 : (totalILCount interactionList_hmat .wellSeparated 1 : ℚ) = 0 := by exact_mod_cast h1
  have hq2 : (totalILCount interactionList_hmat .wellSeparated 2 : ℚ) = 3096 := by
    exact_mod_cast h2
  rw [hq1, hq2]
  by_contra hnot
  push Not at hnot
  linarith [hnot.1, hnot.2]

/-- Table 5 (`\label{tab:lrvert}`), row 2: HODLR(EV) printed
`$\frac{1}{21}(15 \cdot 8^{L+1} - 14 \cdot 4^{L+2} + 104)$` disagrees with the exact
vertex-sharing count `168` at `L = 2` (gives `200`). -/
theorem table5_ev_counterexample :
    (totalILCount interactionList_ev .vertex 2 : ℚ) ≠
      ((15 : ℚ) * (8 : ℚ) ^ (2 + 1) - 14 * (4 : ℚ) ^ (2 + 2) + 104) / 21 := by
  have h : 7 * (totalILCount interactionList_ev .vertex 2 : ℤ) = 7 * 168 :=
    (totalILCount_ev_vertex_int 2).trans (by norm_num)
  have hq : (totalILCount interactionList_ev .vertex 2 : ℚ) = 168 := by
    have hz : (totalILCount interactionList_ev .vertex 2 : ℤ) = 168 := by omega
    exact_mod_cast hz
  rw [hq]; norm_num

/-- Table 5 (`\label{tab:lrvert}`), row 3: HODLR3D printed
`$\frac{1}{21}(25 \cdot 8^{L+1} - 42 \cdot 4^{L+2} + 49 \cdot 2^{L+4} - 312)$` disagrees with the
exact vertex-sharing count `216` at `L = 2` (gives `232`). -/
theorem table5_hodlr3d_counterexample :
    (totalILCount interactionList .vertex 2 : ℚ) ≠
      ((25 : ℚ) * (8 : ℚ) ^ (2 + 1) - 42 * (4 : ℚ) ^ (2 + 2) +
        49 * (2 : ℚ) ^ (2 + 4) - 312) / 21 := by
  have h : (totalILCount interactionList .vertex 2 : ℤ) = 216 :=
    (totalILCount_hodlr3d_vertex_int 2).trans (by norm_num)
  have hq : (totalILCount interactionList .vertex 2 : ℚ) = 216 := by exact_mod_cast h
  rw [hq]; norm_num

/-- Table 6 (`\label{tab:lr3def}`), row 1 (edge-sharing): HODLR(EVF) printed
`$\frac{16}{7}(8^L - 1)$` disagrees with the exact edge-sharing count `24` at `L = 1` (gives
`16`). -/
theorem table6_evf_edge_counterexample :
    (totalILCount interactionList_evf .edge 1 : ℚ) ≠
      (16 : ℚ) / 7 * ((8 : ℚ) ^ 1 - 1) := by
  have h : 7 * (totalILCount interactionList_evf .edge 1 : ℤ) = 7 * 24 :=
    (totalILCount_evf_edge_int 1).trans (by norm_num)
  have hq : (totalILCount interactionList_evf .edge 1 : ℚ) = 24 := by
    have hz : (totalILCount interactionList_evf .edge 1 : ℤ) = 24 := by omega
    exact_mod_cast hz
  rw [hq]; norm_num

/-- Table 6 (`\label{tab:lr3def}`), row 1 (face-sharing): HODLR(EVF) printed
`$\frac{32}{7}(8^L - 1)$` disagrees with the exact face-sharing count `24` at `L = 1` (gives
`32`). -/
theorem table6_evf_face_counterexample :
    (totalILCount interactionList_evf .face 1 : ℚ) ≠
      (32 : ℚ) / 7 * ((8 : ℚ) ^ 1 - 1) := by
  have h : 7 * (totalILCount interactionList_evf .face 1 : ℤ) = 7 * 24 :=
    (totalILCount_evf_face_int 1).trans (by norm_num)
  have hq : (totalILCount interactionList_evf .face 1 : ℚ) = 24 := by
    have hz : (totalILCount interactionList_evf .face 1 : ℤ) = 24 := by omega
    exact_mod_cast hz
  rw [hq]; norm_num

/-- Table 6 (`\label{tab:lr3def}`), row 2 (edge-sharing): HODLR(EV) printed
`$\frac{1}{21}(30 \cdot 8^{L+1} - 7 \cdot 4^{L+3} + 208)$` disagrees with the exact edge-sharing
count `24` at `L = 1` (gives `16`). -/
theorem table6_ev_edge_counterexample :
    (totalILCount interactionList_ev .edge 1 : ℚ) ≠
      ((30 : ℚ) * (8 : ℚ) ^ (1 + 1) - 7 * (4 : ℚ) ^ (1 + 3) + 208) / 21 := by
  have h : 7 * (totalILCount interactionList_ev .edge 1 : ℤ) = 7 * 24 :=
    (totalILCount_ev_edge_int 1).trans (by norm_num)
  have hq : (totalILCount interactionList_ev .edge 1 : ℚ) = 24 := by
    have hz : (totalILCount interactionList_ev .edge 1 : ℤ) = 24 := by omega
    exact_mod_cast hz
  rw [hq]; norm_num

end BlockCounts

end Papers.arxiv_2307_16303
