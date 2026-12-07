module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Aicardi, "Fuss-Catalan
   Triangles", arXiv:2310.07317 (v2), https://arxiv.org/abs/2310.07317v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.BoxedConvolution
public import PaperLib.Order.Partition.Noncrossing
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Logic.Relation

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.NoncrossingPartition.Catalan

/-!
# Standard Arc Diagrams, Double Planar Partitions, and Boxes (`arXiv:2310.07317v2`, Section 3.1)

Formalization of standard arc diagrams, planar partitions $\mathcal{P}_n$, double planar
partitions $\mathcal{P}\mathcal{P}_n$ and enumeration by $A^3_n$, diagrams of arcs and ties,
exposed points, boxes, and the Figure 1 witness from Section 3.1 of Francesca Aicardi,
*"Fuss-Catalan Triangles"* (`arXiv:2310.07317v2`).

## Main declarations

- `standardArcs`, `card_standardArcs_add_card_parts`, `card_parts_eq_sub_card_standardArcs`,
  `card_standardArcs_le_sub_one`: standard arc diagrams, $m + b = n$, and $0 \le m \le n - 1$.
- `NoncrossingArcs`, `noncrossingArcs_standardArcs_iff`, `card_noncrossingPartition_fin_eq_catalan`:
  noncrossing arcs and $|\mathcal{P}_n| = C_n$.
- `DoublePlanarPartition`, `doublePlanarPartitionEquivOrderHom`, `card_doublePlanarPartition`:
  double planar partitions $\mathcal{P}\mathcal{P}_n$ and $|\mathcal{P}\mathcal{P}_n| = A^3_n$.
- `diagramArcs`, `diagramTies`, `IsExposed`, `blockInterval`, `BoxRel`, `diagBoxes`, `boxCount`,
  `diagBoxes_eq_image_outerBlocks`, `boxCount_eq_card_outerBlocks`, `boxCount_zero`,
  `one_le_boxCount`, `boxCount_le`: arcs, ties, exposed points, boxes, and $1 \le k \le n$.
- `fig1Diagram`, `boxCount_fig1Diagram`: Figure 1 witness with `3` boxes.

## Source correspondence

- `fusscatalantrianglesK.tex` (Section 3.1, Figure `F1`):
  `standardArcs`, `card_standardArcs_add_card_parts`, `NoncrossingArcs`,
  `noncrossingArcs_standardArcs_iff`, `card_noncrossingPartition_fin_eq_catalan`,
  `DoublePlanarPartition`, `doublePlanarPartitionEquivOrderHom`, `card_doublePlanarPartition`,
  `diagramArcs`, `diagramTies`, `IsExposed`, `diagBoxes`, `boxCount`,
  `diagBoxes_eq_image_outerBlocks`, `boxCount_eq_card_outerBlocks`, `one_le_boxCount`,
  `boxCount_le`, `fig1Diagram`, `boxCount_fig1Diagram`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_07317

open Finset PaperLib
open scoped PaperLib.OrderHom

/-! ### Standard Arc Diagrams and Noncrossing Partitions -/

section StandardArcs

/-- The standard arc diagram of a partition `P` of `Fin n`: all pairs `(i, j)` with `i < j` in
the same block of `P` such that no intermediate `k` (`i < k < j`) lies in that block. -/
def standardArcs {n : ℕ} (P : Finpartition (univ : Finset (Fin n))) : Finset (Fin n × Fin n) :=
  (univ : Finset (Fin n × Fin n)).filter fun e ↦
    e.1 < e.2 ∧ P.SameBlock e.1 e.2 ∧ ∀ k : Fin n, e.1 < k → k < e.2 → ¬ P.SameBlock e.1 k

/-- Definitional unfolding of `standardArcs`. -/
theorem standardArcs_def {n : ℕ} (P : Finpartition (univ : Finset (Fin n))) :
    standardArcs P = (univ : Finset (Fin n × Fin n)).filter fun e ↦
      e.1 < e.2 ∧ P.SameBlock e.1 e.2 ∧
        ∀ k : Fin n, e.1 < k → k < e.2 → ¬ P.SameBlock e.1 k := by rfl

@[simp, grind =]
theorem mem_standardArcs_iff {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (e : Fin n × Fin n) : e ∈ standardArcs P ↔ e.1 < e.2 ∧ P.SameBlock e.1 e.2 ∧
      ∀ k : Fin n, e.1 < k → k < e.2 → ¬ P.SameBlock e.1 k := by simp [standardArcs_def]

/-- Endpoints of an arc in `standardArcs P` satisfy `e.1 < e.2`. -/
theorem fst_lt_snd_of_mem_standardArcs {n : ℕ} {P : Finpartition (univ : Finset (Fin n))}
    {e : Fin n × Fin n} (he : e ∈ standardArcs P) : e.1 < e.2 :=
  ((mem_standardArcs_iff P e).mp he).1

/-- Endpoints of an arc in `standardArcs P` lie in the same block of `P`. -/
theorem sameBlock_of_mem_standardArcs {n : ℕ} {P : Finpartition (univ : Finset (Fin n))}
    {e : Fin n × Fin n} (he : e ∈ standardArcs P) : P.SameBlock e.1 e.2 :=
  ((mem_standardArcs_iff P e).mp he).2.1

/-- The discrete partition `⊥` has no standard arcs. -/
@[simp]
theorem standardArcs_bot (n : ℕ) :
    standardArcs (⊥ : Finpartition (univ : Finset (Fin n))) = ∅ := by
  ext e; simp only [mem_standardArcs_iff, notMem_empty, iff_false, not_and]
  intro hlt hsame _; exact Finpartition.not_sameBlock_bot_of_ne hlt.ne hsame

private lemma exists_arc_straddling {n : ℕ} {P : Finpartition (univ : Finset (Fin n))}
    {B : Finset (Fin n)} (hB : B ∈ P.parts) {a x c : Fin n}
    (ha : a ∈ B) (hc : c ∈ B) (hxB : x ∉ B) (hax : a < x) (hxc : x < c) :
    ∃ i j : Fin n,
      (i, j) ∈ standardArcs P ∧ i ∈ B ∧ j ∈ B ∧ a ≤ i ∧ i < x ∧ x < j ∧ j ≤ c := by
  let S := B.filter (· < x); have hS : S.Nonempty := ⟨a, mem_filter.mpr ⟨ha, hax⟩⟩
  let i := S.max' hS; have hiS := mem_filter.mp (S.max'_mem hS)
  let T := B.filter (i < ·); have hT : T.Nonempty := ⟨c, mem_filter.mpr ⟨hc, hiS.2.trans hxc⟩⟩
  let j := T.min' hT; have hjT := mem_filter.mp (T.min'_mem hT)
  have hxj : x < j := lt_of_le_of_ne (not_lt.mp fun hjx ↦
    absurd (S.le_max' j (mem_filter.mpr ⟨hjT.1, hjx⟩)) (not_le_of_gt hjT.2)) fun h ↦ hxB (h ▸ hjT.1)
  refine ⟨i, j, (mem_standardArcs_iff P (i, j)).mpr ⟨hjT.2, (P.sameBlock_iff i j).mpr
    ⟨B, hB, hiS.1, hjT.1⟩, fun k hik hkj hsame ↦ ?_⟩, hiS.1, hjT.1,
    S.le_max' a (mem_filter.mpr ⟨ha, hax⟩), hiS.2, hxj,
    T.min'_le c (mem_filter.mpr ⟨hc, hiS.2.trans hxc⟩)⟩
  obtain ⟨D, hD, hiD, hkD⟩ := (P.sameBlock_iff i k).mp hsame
  obtain rfl : D = B := P.eq_of_mem_parts hD hB hiD hiS.1
  exact absurd (T.min'_le k (mem_filter.mpr ⟨hkD, hik⟩)) (not_le_of_gt hkj)

private lemma exists_mem_standardArcs_iff {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (i : Fin n) :
    (∃ j : Fin n, (i, j) ∈ standardArcs P) ↔ ∃ j : Fin n, i < j ∧ P.SameBlock i j := by
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨j, fst_lt_snd_of_mem_standardArcs hj, sameBlock_of_mem_standardArcs hj⟩,
    fun ⟨j₀, hij₀, hsame₀⟩ ↦ ?_⟩
  let S := univ.filter fun k ↦ i < k ∧ P.SameBlock i k
  have hS : S.Nonempty := ⟨j₀, mem_filter.mpr ⟨mem_univ j₀, hij₀, hsame₀⟩⟩
  have hjS := mem_filter.mp (S.min'_mem hS)
  exact ⟨S.min' hS, (mem_standardArcs_iff P (i, S.min' hS)).mpr ⟨hjS.2.1, hjS.2.2,
    fun k hik hkj hs ↦ absurd (S.min'_le k (mem_filter.mpr ⟨mem_univ k, hik, hs⟩))
      (not_le_of_gt hkj)⟩⟩

private lemma image_fst_standardArcs {n : ℕ} (P : Finpartition (univ : Finset (Fin n))) :
    (standardArcs P).image Prod.fst =
      (univ : Finset (Fin n)).filter fun i ↦ ∃ j : Fin n, i < j ∧ P.SameBlock i j := by
  ext i; simp only [mem_image, Prod.exists, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨a, b, hab, h⟩ ↦ h ▸ (exists_mem_standardArcs_iff P a).mp ⟨b, hab⟩,
    fun h ↦ let ⟨j, hij⟩ := (exists_mem_standardArcs_iff P i).mpr h; ⟨i, j, hij, rfl⟩⟩

private lemma card_standardArcs_eq_card_image_fst {n : ℕ}
    (P : Finpartition (univ : Finset (Fin n))) :
    (standardArcs P).card = ((standardArcs P).image Prod.fst).card := by
  refine (card_image_of_injOn (f := Prod.fst) fun e₁ he₁ e₂ he₂ hfst ↦ ?_).symm
  have hfst' : e₁.1 = e₂.1 := hfst
  have h1 := (mem_standardArcs_iff P e₁).mp he₁; have h2 := (mem_standardArcs_iff P e₂).mp he₂
  rcases lt_trichotomy e₁.2 e₂.2 with hlt | heq | hgt
  · exact absurd (hfst' ▸ h1.2.1) (h2.2.2 e₁.2 (hfst' ▸ h1.1) hlt)
  · exact Prod.ext hfst' heq
  · exact absurd (hfst'.symm ▸ h2.2.1) (h1.2.2 e₂.2 (hfst'.symm ▸ h2.1) hgt)

/-- A set partition of `Fin n` with `m` standard arcs and `b` blocks satisfies `m + b = n`. -/
theorem card_standardArcs_add_card_parts {n : ℕ} (P : Finpartition (univ : Finset (Fin n))) :
    (standardArcs P).card + P.parts.card = n := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n))) (p := fun i ↦ ∃ j : Fin n, i < j ∧ P.SameBlock i j)
  rw [card_univ, Fintype.card_fin] at hsum
  rw [card_standardArcs_eq_card_image_fst, image_fst_standardArcs]; conv_rhs => rw [← hsum]
  congr 1; rw [← Finpartition.card_filter_forall_mem_part_le P]
  congr 1; ext i; simp only [mem_filter, mem_univ, true_and, not_exists, not_and]
  exact ⟨fun h j hij hs ↦ absurd (h j ((P.sameBlock_iff_mem_part j i).mp hs.symm)) hij.not_ge,
    fun h y hy ↦ by_contra fun hyi ↦
      h y (lt_of_not_ge hyi) ((P.sameBlock_iff_mem_part y i).mpr hy).symm⟩

/-- A set partition of `Fin n` with `m` standard arcs has `n - m` blocks. -/
theorem card_parts_eq_sub_card_standardArcs {n : ℕ}
    (P : Finpartition (univ : Finset (Fin n))) : P.parts.card = n - (standardArcs P).card := by
  have h := card_standardArcs_add_card_parts P; omega

/-- Every set partition of `Fin n` (`n > 0`) has at most `n - 1` standard arcs. -/
theorem card_standardArcs_le_sub_one {n : ℕ} (hn : 0 < n)
    (P : Finpartition (univ : Finset (Fin n))) : (standardArcs P).card ≤ n - 1 := by
  have hpos : 0 < P.parts.card :=
    (P.parts_nonempty (card_pos.mp (by simpa using hn)).ne_empty).card_pos
  have hsum := card_standardArcs_add_card_parts P; omega

/-- A set `E` of arcs on `Fin n` is noncrossing if no two arcs `(i₁, j₁)` and `(i₂, j₂)` in `E`
satisfy `i₁ < i₂ < j₁ < j₂`. -/
def NoncrossingArcs {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
  ∀ e₁ ∈ E, ∀ e₂ ∈ E, ¬ (e₁.1 < e₂.1 ∧ e₂.1 < e₁.2 ∧ e₁.2 < e₂.2)

/-- Definitional unfolding of `NoncrossingArcs`. -/
theorem noncrossingArcs_def {n : ℕ} (E : Finset (Fin n × Fin n)) :
    NoncrossingArcs E = (∀ e₁ ∈ E, ∀ e₂ ∈ E, ¬ (e₁.1 < e₂.1 ∧ e₂.1 < e₁.2 ∧ e₁.2 < e₂.2)) := by
  rfl

@[simp, grind =]
theorem noncrossingArcs_iff {n : ℕ} (E : Finset (Fin n × Fin n)) :
    NoncrossingArcs E ↔ ∀ e₁ ∈ E, ∀ e₂ ∈ E, ¬ (e₁.1 < e₂.1 ∧ e₂.1 < e₁.2 ∧ e₁.2 < e₂.2) :=
  Iff.rfl

/-- Decidable predicate instance for `NoncrossingArcs`. -/
instance instDecidablePredNoncrossingArcs (n : ℕ) : DecidablePred (NoncrossingArcs (n := n)) :=
  fun E ↦ decidable_of_iff _ (noncrossingArcs_iff E).symm

/-- The empty arc diagram is noncrossing. -/
theorem noncrossingArcs_empty (n : ℕ) : NoncrossingArcs (∅ : Finset (Fin n × Fin n)) :=
  fun _ he ↦ absurd he (notMem_empty _)

/-- A partition `P` of `Fin n` is noncrossing (planar) if and only if its standard arc diagram
satisfies `NoncrossingArcs`. -/
theorem noncrossingArcs_standardArcs_iff {n : ℕ} (P : Finpartition (univ : Finset (Fin n))) :
    NoncrossingArcs (standardArcs P) ↔ P.IsNoncrossing := by
  refine ⟨fun hnc ↦ ?_, fun hP e₁ he₁ e₂ he₂ ⟨h12, h21, h12'⟩ ↦ ?_⟩
  · rw [Finpartition.isNoncrossing_iff_sameBlock]
    intro a _ b _ c _ d _ hab hbc hcd hac hbd; by_contra hnot
    have hBB := P.part_mem.mpr (mem_univ a); have hCC := P.part_mem.mpr (mem_univ b)
    have hBC : P.part a ≠ P.part b := fun heq ↦
      hnot ((P.sameBlock_iff_mem_part a b).mpr (heq ▸ P.mem_part (mem_univ a)))
    have hbB : b ∉ P.part a := fun hb ↦ hnot ((P.sameBlock_iff_mem_part b a).mpr hb).symm
    obtain ⟨i₁, j₁, he₁, -, hj₁B, -, hi₁b, hbj₁, hj₁c⟩ := exists_arc_straddling hBB
      (P.mem_part (mem_univ a)) ((P.sameBlock_iff_mem_part c a).mp hac.symm) hbB hab hbc
    have hj₁C : j₁ ∉ P.part b := fun hj ↦ hBC (P.eq_of_mem_parts hBB hCC hj₁B hj)
    obtain ⟨i₂, j₂, he₂, -, -, hbi₂, hi₂j₁, hj₁j₂, -⟩ := exists_arc_straddling hCC
      (P.mem_part (mem_univ b)) ((P.sameBlock_iff_mem_part d b).mp hbd.symm)
      hj₁C hbj₁ (hj₁c.trans_lt hcd)
    exact hnc (i₁, j₁) he₁ (i₂, j₂) he₂ ⟨hi₁b.trans_le hbi₂, hi₂j₁, hj₁j₂⟩
  · have h1 := (mem_standardArcs_iff P e₁).mp he₁; have h2 := (mem_standardArcs_iff P e₂).mp he₂
    exact h1.2.2 e₂.1 h12 h21 ((Finpartition.isNoncrossing_iff_sameBlock.mp hP)
      e₁.1 (mem_univ _) e₂.1 (mem_univ _) e₁.2 (mem_univ _) e₂.2 (mem_univ _)
      h12 h21 h12' h1.2.1 h2.2.1)

/-- The number of planar (noncrossing) partitions of `Fin n` equals the `n`-th Catalan number
$C_n$. -/
theorem card_noncrossingPartition_fin_eq_catalan (n : ℕ) :
    Fintype.card (TauCeti.NoncrossingPartition (univ : Finset (Fin n))) = catalan n :=
  TauCeti.NoncrossingPartition.card_fin_eq_catalan n

end StandardArcs

/-! ### Double Planar Partitions and Enumeration by `Nat.raneyCatalan 3 n` -/

section DoublePlanarPartitions

/-- A double planar partition of `Fin n`: a pair `(P₁, P₂)` of noncrossing partitions with `P₁`
refining `P₂` (`P₁ ≤ P₂`). -/
abbrev DoublePlanarPartition (n : ℕ) : Type :=
  { P : TauCeti.NoncrossingPartition (univ : Finset (Fin n)) ×
      TauCeti.NoncrossingPartition (univ : Finset (Fin n)) // P.1 ≤ P.2 }

/-- Equivalence between double planar partitions of `Fin n` and monotone maps from `Fin 2` to
`TauCeti.NoncrossingPartition (univ : Finset (Fin n))`. -/
def doublePlanarPartitionEquivOrderHom (n : ℕ) :
    DoublePlanarPartition n ≃
      (Fin 2 →o TauCeti.NoncrossingPartition (univ : Finset (Fin n))) where
  toFun D :=
    { toFun := fun i ↦ if i = 0 then D.1.1 else D.1.2
      monotone' := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        exacts [le_rfl, D.2, absurd hij (by decide), le_rfl] }
  invFun c := ⟨(c 0, c 1), c.monotone (by decide : (0 : Fin 2) ≤ 1)⟩
  left_inv D := Subtype.ext (Prod.ext rfl rfl)
  right_inv c := DFunLike.ext _ _ fun i ↦ by fin_cases i <;> rfl

@[simp]
theorem doublePlanarPartitionEquivOrderHom_apply_zero (n : ℕ) (D : DoublePlanarPartition n) :
    doublePlanarPartitionEquivOrderHom n D 0 = D.1.1 := by rfl

@[simp]
theorem doublePlanarPartitionEquivOrderHom_apply_one (n : ℕ) (D : DoublePlanarPartition n) :
    doublePlanarPartitionEquivOrderHom n D 1 = D.1.2 := by rfl

@[simp]
theorem doublePlanarPartitionEquivOrderHom_symm_apply_fst (n : ℕ)
    (c : Fin 2 →o TauCeti.NoncrossingPartition (univ : Finset (Fin n))) :
    ((doublePlanarPartitionEquivOrderHom n).symm c).1.1 = c 0 := by rfl

@[simp]
theorem doublePlanarPartitionEquivOrderHom_symm_apply_snd (n : ℕ)
    (c : Fin 2 →o TauCeti.NoncrossingPartition (univ : Finset (Fin n))) :
    ((doublePlanarPartitionEquivOrderHom n).symm c).1.2 = c 1 := by rfl

/-- Bridge between `Nat.fussCatalan 2 n` and `Nat.raneyCatalan 3 n = A^3_n`. -/
theorem fussCatalan_two_eq_raneyCatalan_three (n : ℕ) :
    Nat.fussCatalan 2 n = Nat.raneyCatalan 3 n := by
  have hbin : (2 * n + 1) * (3 * n + 1).choose n = (3 * n + 1) * (3 * n).choose n := by
    have h := Nat.choose_mul_succ_eq (3 * n) n
    rw [show 3 * n + 1 - n = 2 * n + 1 by omega] at h; rw [mul_comm (2 * n + 1), ← h, mul_comm]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (2 * n + 1) * (3 * n + 1) by positivity)
  calc (2 * n + 1) * (3 * n + 1) * Nat.fussCatalan 2 n
      = (3 * n + 1) * ((2 * n + 1) * Nat.fussCatalan 2 n) := by ring
    _ = (3 * n + 1) * (3 * n).choose n := by
      rw [Nat.mul_fussCatalan_eq_choose 2 n, show (2 + 1) * n = 3 * n by ring]
    _ = (2 * n + 1) * ((3 * n + 1) * Nat.raneyCatalan 3 n) := by
      rw [← hbin, Nat.mul_raneyCatalan_eq_choose 3 n]
    _ = (2 * n + 1) * (3 * n + 1) * Nat.raneyCatalan 3 n := by ring

/-- The cardinality of $\mathcal{P}\mathcal{P}_n$ (`DoublePlanarPartition n`) equals
$A^3_n = \frac{1}{3n + 1} \binom{3n + 1}{n}$ (`Nat.raneyCatalan 3 n`). -/
theorem card_doublePlanarPartition (n : ℕ) :
    Fintype.card (DoublePlanarPartition n) = Nat.raneyCatalan 3 n := by
  rw [Fintype.card_congr (doublePlanarPartitionEquivOrderHom n),
    PaperLib.NoncrossingPartition.card_orderHom_fin_eq_fussCatalan 2 (univ : Finset (Fin n)),
    card_univ, Fintype.card_fin, fussCatalan_two_eq_raneyCatalan_three]

end DoublePlanarPartitions

/-! ### Diagrams of Arcs and Ties, Exposed Points, and Boxes -/

section DiagramBoxes

/-- The solid arcs of a double planar partition `D = (P₁, P₂)`, representing `P₁`. -/
def diagramArcs {n : ℕ} (D : DoublePlanarPartition n) : Finset (Fin n × Fin n) :=
  standardArcs D.1.1.1

/-- Definitional unfolding of `diagramArcs`. -/
theorem diagramArcs_def {n : ℕ} (D : DoublePlanarPartition n) :
    diagramArcs D = standardArcs D.1.1.1 := by rfl

@[simp, grind =]
theorem mem_diagramArcs_iff {n : ℕ} (D : DoublePlanarPartition n) (e : Fin n × Fin n) :
    e ∈ diagramArcs D ↔ e ∈ standardArcs D.1.1.1 := by rw [diagramArcs_def]

/-- The dotted ties of a double planar partition `D = (P₁, P₂)`: standard arcs of `P₂` connecting
distinct blocks of `P₁`. -/
def diagramTies {n : ℕ} (D : DoublePlanarPartition n) : Finset (Fin n × Fin n) :=
  (standardArcs D.1.2.1).filter fun e ↦ ¬ D.1.1.1.SameBlock e.1 e.2

/-- Definitional unfolding of `diagramTies`. -/
theorem diagramTies_def {n : ℕ} (D : DoublePlanarPartition n) :
    diagramTies D = (standardArcs D.1.2.1).filter fun e ↦ ¬ D.1.1.1.SameBlock e.1 e.2 := by rfl

@[simp, grind =]
theorem mem_diagramTies_iff {n : ℕ} (D : DoublePlanarPartition n) (e : Fin n × Fin n) :
    e ∈ diagramTies D ↔ e ∈ standardArcs D.1.2.1 ∧ ¬ D.1.1.1.SameBlock e.1 e.2 := by
  rw [diagramTies_def, mem_filter]

/-- Solid arcs and dotted ties of a double planar partition are disjoint. -/
theorem disjoint_diagramArcs_diagramTies {n : ℕ} (D : DoublePlanarPartition n) :
    Disjoint (diagramArcs D) (diagramTies D) := by
  rw [Finset.disjoint_left]; intro e ha ht
  exact ((mem_diagramTies_iff D e).mp ht).2
    (sameBlock_of_mem_standardArcs ((mem_diagramArcs_iff D e).mp ha))

/-- Every standard arc of `P₂` belongs to `diagramArcs D ∪ diagramTies D`. -/
theorem standardArcs_snd_subset_diagramArcs_union_diagramTies {n : ℕ}
    (D : DoublePlanarPartition n) : standardArcs D.1.2.1 ⊆ diagramArcs D ∪ diagramTies D := by
  intro e he
  by_cases hsame : D.1.1.1.SameBlock e.1 e.2
  · have he' := (mem_standardArcs_iff D.1.2.1 e).mp he
    exact mem_union_left _ ((mem_diagramArcs_iff D e).mpr ((mem_standardArcs_iff D.1.1.1 e).mpr
      ⟨he'.1, hsame, fun k h1 h2 h1k ↦ he'.2.2 k h1 h2 (h1k.mono D.2)⟩))
  · exact mem_union_right _ ((mem_diagramTies_iff D e).mpr ⟨he, hsame⟩)

/-- Every arc or tie in `diagramArcs D ∪ diagramTies D` connects two elements in the same block
of `P₂`. -/
theorem sameBlock_snd_of_mem_diagramArcs_union_diagramTies {n : ℕ}
    {D : DoublePlanarPartition n} {e : Fin n × Fin n}
    (he : e ∈ diagramArcs D ∪ diagramTies D) : D.1.2.1.SameBlock e.1 e.2 := by
  rcases mem_union.mp he with ha | ht
  · exact (sameBlock_of_mem_standardArcs ((mem_diagramArcs_iff D e).mp ha)).mono D.2
  · exact sameBlock_of_mem_standardArcs ((mem_diagramTies_iff D e).mp ht).1

/-- A point `x : Fin n` is *exposed* to the unbounded region $U$ if no solid arc or dotted tie
passes strictly above `x`. -/
def IsExposed {n : ℕ} (D : DoublePlanarPartition n) (x : Fin n) : Prop :=
  ∀ e ∈ diagramArcs D ∪ diagramTies D, ¬ (e.1 < x ∧ x < e.2)

/-- Definitional unfolding of `IsExposed`. -/
theorem isExposed_def {n : ℕ} (D : DoublePlanarPartition n) (x : Fin n) :
    IsExposed D x = (∀ e ∈ diagramArcs D ∪ diagramTies D, ¬ (e.1 < x ∧ x < e.2)) := by rfl

@[simp, grind =]
theorem isExposed_iff {n : ℕ} (D : DoublePlanarPartition n) (x : Fin n) :
    IsExposed D x ↔ ∀ e ∈ diagramArcs D ∪ diagramTies D, ¬ (e.1 < x ∧ x < e.2) := by
  rw [isExposed_def]

/-- Decidable predicate instance for `IsExposed`. -/
instance instDecidablePredIsExposed {n : ℕ} (D : DoublePlanarPartition n) :
    DecidablePred (IsExposed D) := fun x ↦ decidable_of_iff _ (isExposed_iff D x).symm

/-- Every exposed point belongs to an outer block of `P₂`. -/
theorem IsExposed.isOuterBlock_part {n : ℕ} {D : DoublePlanarPartition n} {x : Fin n}
    (hx : IsExposed D x) : D.1.2.1.IsOuterBlock (D.1.2.1.part x) := by
  refine (D.1.2.1.isOuterBlock_iff _).mpr ⟨D.1.2.1.part_mem.mpr (mem_univ x), fun hin ↦ ?_⟩
  rcases (D.1.2.2.isInnerBlock_iff_forall _).mp hin with ⟨-, A, hA, hAne, i, hiA, k, hkA, hf⟩
  obtain ⟨hi_lt, hx_lt⟩ := hf x (D.1.2.1.mem_part (mem_univ x))
  have hxA : x ∉ A := fun hxA ↦ hAne (D.1.2.1.eq_of_mem_parts hA
    (D.1.2.1.part_mem.mpr (mem_univ x)) hxA (D.1.2.1.mem_part (mem_univ x)))
  obtain ⟨i', j', he, -, -, -, hi'x, hxj', -⟩ := exists_arc_straddling hA hiA hkA hxA hi_lt hx_lt
  exact hx (i', j') (standardArcs_snd_subset_diagramArcs_union_diagramTies D he) ⟨hi'x, hxj'⟩

private lemma isExposed_of_mem_outerBlocks_extreme {n : ℕ} {D : DoublePlanarPartition n}
    {B : Finset (Fin n)} (hB : B ∈ D.1.2.1.outerBlocks) {y : Fin n} (hyB : y ∈ B)
    (hext : (∀ b ∈ B, y ≤ b) ∨ (∀ b ∈ B, b ≤ y)) : IsExposed D y := by
  intro e he ⟨he1, he2⟩
  have hBout := (D.1.2.1.mem_outerBlocks_iff B).mp hB
  obtain ⟨A, hA, h1A, h2A⟩ :=
    (D.1.2.1.sameBlock_iff e.1 e.2).mp (sameBlock_snd_of_mem_diagramArcs_union_diagramTies he)
  have hAB : A ≠ B := by
    rintro rfl
    rcases hext with hmin | hmax
    · exact absurd (hmin e.1 h1A) (not_le_of_gt he1)
    · exact absurd (hmax e.2 h2A) (not_le_of_gt he2)
  refine hBout.not_isInnerBlock ((D.1.2.1.isInnerBlock_iff B).mpr
    ⟨hBout.mem_parts, y, hyB, e.1, mem_univ _, e.2, mem_univ _, he1, he2,
      (D.1.2.1.sameBlock_iff e.1 e.2).mpr ⟨A, hA, h1A, h2A⟩, fun hsame ↦ ?_⟩)
  obtain ⟨C, hC, h2C, hyC⟩ := (D.1.2.1.sameBlock_iff e.2 y).mp hsame
  exact hAB ((D.1.2.1.eq_of_mem_parts hA hC h2A h2C).trans
    (D.1.2.1.eq_of_mem_parts hC hBout.mem_parts hyC hyB))

/-- The minimum element of any outer block of `P₂` is exposed to the unbounded region $U$. -/
theorem isExposed_min'_of_mem_outerBlocks {n : ℕ} {D : DoublePlanarPartition n}
    {B : Finset (Fin n)} (hB : B ∈ D.1.2.1.outerBlocks) (hBne : B.Nonempty) :
    IsExposed D (B.min' hBne) :=
  isExposed_of_mem_outerBlocks_extreme hB (B.min'_mem hBne) (Or.inl B.min'_le)

/-- The maximum element of any outer block of `P₂` is exposed to the unbounded region $U$. -/
theorem isExposed_max'_of_mem_outerBlocks {n : ℕ} {D : DoublePlanarPartition n}
    {B : Finset (Fin n)} (hB : B ∈ D.1.2.1.outerBlocks) (hBne : B.Nonempty) :
    IsExposed D (B.max' hBne) :=
  isExposed_of_mem_outerBlocks_extreme hB (B.max'_mem hBne) (Or.inr B.le_max')

/-- The interval hull of a block `B : Finset (Fin n)`: all points `x` lying between some `a, b ∈ B`.
For nonempty `B`, this equals `Icc (B.min' hB) (B.max' hB)`. -/
def blockInterval {n : ℕ} (B : Finset (Fin n)) : Finset (Fin n) :=
  (univ : Finset (Fin n)).filter fun x ↦ ∃ a ∈ B, ∃ b ∈ B, a ≤ x ∧ x ≤ b

/-- Definitional unfolding of `blockInterval`. -/
theorem blockInterval_def {n : ℕ} (B : Finset (Fin n)) :
    blockInterval B = (univ : Finset (Fin n)).filter fun x ↦ ∃ a ∈ B, ∃ b ∈ B, a ≤ x ∧ x ≤ b := by
  rfl

@[simp, grind =]
theorem mem_blockInterval_iff {n : ℕ} (B : Finset (Fin n)) (x : Fin n) :
    x ∈ blockInterval B ↔ ∃ a ∈ B, ∃ b ∈ B, a ≤ x ∧ x ≤ b := by
  rw [blockInterval_def, mem_filter]; simp

/-- Every block is contained in its interval hull. -/
theorem subset_blockInterval {n : ℕ} (B : Finset (Fin n)) : B ⊆ blockInterval B :=
  fun x hx ↦ (mem_blockInterval_iff B x).mpr ⟨x, hx, x, hx, le_rfl, le_rfl⟩

/-- For nonempty `B`, `blockInterval B` equals `Icc (B.min' hB) (B.max' hB)`. -/
theorem blockInterval_eq_Icc {n : ℕ} {B : Finset (Fin n)} (hB : B.Nonempty) :
    blockInterval B = Icc (B.min' hB) (B.max' hB) := by
  ext x; simp only [mem_blockInterval_iff, mem_Icc]
  exact ⟨fun ⟨a, ha, b, hb, hax, hxb⟩ ↦ ⟨(B.min'_le a ha).trans hax, hxb.trans (B.le_max' b hb)⟩,
    fun ⟨hmin, hmax⟩ ↦ ⟨B.min' hB, B.min'_mem hB, B.max' hB, B.max'_mem hB, hmin, hmax⟩⟩

private lemma disjoint_blockInterval_of_mem_outerBlocks {n : ℕ}
    {π : Finpartition (univ : Finset (Fin n))} (hπ : π.IsNoncrossing)
    {B₁ B₂ : Finset (Fin n)} (h₁ : B₁ ∈ π.outerBlocks) (h₂ : B₂ ∈ π.outerBlocks)
    (hne : B₁ ≠ B₂) : Disjoint (blockInterval B₁) (blockInterval B₂) := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  have ho₁ := (π.mem_outerBlocks_iff B₁).mp h₁; have ho₂ := (π.mem_outerBlocks_iff B₂).mp h₂
  have hne₁ := π.nonempty_of_mem_parts ho₁.mem_parts
  have hne₂ := π.nonempty_of_mem_parts ho₂.mem_parts
  rw [blockInterval_eq_Icc hne₁, mem_Icc] at hx₁; rw [blockInterval_eq_Icc hne₂, mem_Icc] at hx₂
  have aux : ∀ {A C : Finset (Fin n)} (hAo : π.IsOuterBlock A) (hCo : π.IsOuterBlock C)
      (hAne : A.Nonempty) (hCne : C.Nonempty) (hAC : A ≠ C),
      A.min' hAne < C.min' hCne → C.min' hCne ≤ x → x ≤ A.max' hAne → False := by
    intro A C hAo hCo hAne hCne hAC hmAC hCx hxA
    have hMx_ne : C.max' hCne ≠ A.max' hAne := fun h ↦ Finset.disjoint_left.mp
      (π.disjoint hAo.mem_parts hCo.mem_parts hAC) (h ▸ A.max'_mem hAne) (C.max'_mem hCne)
    rcases lt_or_gt_of_ne hMx_ne with hCM | hMC
    · exact hCo.not_isInnerBlock ((hπ.isInnerBlock_iff_forall C).mpr
        ⟨hCo.mem_parts, A, hAo.mem_parts, hAC, A.min' hAne, A.min'_mem hAne, A.max' hAne,
          A.max'_mem hAne, fun j hjC ↦
            ⟨hmAC.trans_le (C.min'_le j hjC), (C.le_max' j hjC).trans_lt hCM⟩⟩)
    · have hCmAM : C.min' hCne < A.max' hAne := lt_of_le_of_ne (hCx.trans hxA) fun h ↦
        Finset.disjoint_left.mp (π.disjoint hAo.mem_parts hCo.mem_parts hAC)
          (h ▸ A.max'_mem hAne) (C.min'_mem hCne)
      exact hAC (Finpartition.isNoncrossing_iff.mp hπ A hAo.mem_parts C hCo.mem_parts
        (A.min' hAne) (A.min'_mem hAne) (C.min' hCne) (C.min'_mem hCne)
        (A.max' hAne) (A.max'_mem hAne) (C.max' hCne) (C.max'_mem hCne) hmAC hCmAM hMC)
  have hm_ne : B₁.min' hne₁ ≠ B₂.min' hne₂ := fun h ↦ Finset.disjoint_left.mp
    (π.disjoint ho₁.mem_parts ho₂.mem_parts hne) (B₁.min'_mem hne₁) (h ▸ B₂.min'_mem hne₂)
  rcases lt_or_gt_of_ne hm_ne with hlt | hgt
  · exact aux ho₁ ho₂ hne₁ hne₂ hne hlt hx₂.1 hx₁.2
  · exact aux ho₂ ho₁ hne₂ hne₁ hne.symm hgt hx₁.1 hx₂.2

private lemma exists_mem_outerBlocks_mem_blockInterval {n : ℕ}
    {π : Finpartition (univ : Finset (Fin n))} (hπ : π.IsNoncrossing) (x : Fin n) :
    ∃ B ∈ π.outerBlocks, x ∈ blockInterval B := by
  let S := π.parts.filter fun B ↦ x ∈ blockInterval B
  have hS : S.Nonempty := ⟨π.part x, mem_filter.mpr
    ⟨π.part_mem.mpr (mem_univ x), subset_blockInterval _ (π.mem_part (mem_univ x))⟩⟩
  obtain ⟨B, hBS, hBmax⟩ := S.exists_max_image (fun B ↦ (blockInterval B).card) hS
  refine ⟨B, (π.mem_outerBlocks_iff B).mpr ((π.isOuterBlock_iff B).mpr
    ⟨(mem_filter.mp hBS).1, fun hin ↦ ?_⟩), (mem_filter.mp hBS).2⟩
  rcases (hπ.isInnerBlock_iff_forall B).mp hin with ⟨-, A, hA, _, i, hiA, k, hkA, hf⟩
  have hsub : blockInterval B ⊆ blockInterval A := fun y hy ↦ by
    rcases (mem_blockInterval_iff B y).mp hy with ⟨a, ha, b, hb, hay, hyb⟩
    exact (mem_blockInterval_iff A y).mpr
      ⟨i, hiA, k, hkA, (hf a ha).1.le.trans hay, hyb.trans (hf b hb).2.le⟩
  have hi_not : i ∉ blockInterval B := fun hiB ↦ by
    rcases (mem_blockInterval_iff B i).mp hiB with ⟨a, ha, _, _, hai, _⟩
    exact absurd hai (not_le_of_gt (hf a ha).1)
  have hlt : (blockInterval B).card < (blockInterval A).card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hi_not (heq ▸ subset_blockInterval A hiA)⟩)
  exact absurd (hBmax A (mem_filter.mpr ⟨hA, hsub (mem_filter.mp hBS).2⟩)) (not_le_of_gt hlt)

private def boxStep {n : ℕ} (D : DoublePlanarPartition n) (x y : Fin n) : Prop :=
  ∃ e ∈ diagramArcs D ∪ diagramTies D, e.1 ≤ x ∧ x ≤ e.2 ∧ e.1 ≤ y ∧ y ≤ e.2

/-- Equivalence relation connecting two points `x, y : Fin n` when they belong to the same
diagram component of points, arcs, ties, and enclosed intervals. -/
def BoxRel {n : ℕ} (D : DoublePlanarPartition n) (x y : Fin n) : Prop :=
  Relation.EqvGen (boxStep D) x y

/-- Definitional unfolding of `BoxRel`. -/
theorem boxRel_def {n : ℕ} (D : DoublePlanarPartition n) (x y : Fin n) :
    BoxRel D x y = Relation.EqvGen (fun u v ↦ ∃ e ∈ diagramArcs D ∪ diagramTies D,
      e.1 ≤ u ∧ u ≤ e.2 ∧ e.1 ≤ v ∧ v ≤ e.2) x y := by rfl

private lemma boxRel_min'_mem {n : ℕ} (D : DoublePlanarPartition n) {B : Finset (Fin n)}
    (hB : B ∈ D.1.2.1.parts) (hBne : B.Nonempty) : ∀ b ∈ B, BoxRel D (B.min' hBne) b := by
  intro b hb; induction hb_val : b.1 using Nat.strong_induction_on generalizing b with
  | ind m ih =>
    rcases eq_or_lt_of_le (B.min'_le b hb) with heq | hlt
    · rw [← heq]; exact Relation.EqvGen.refl _
    · let S := B.filter (· < b)
      have hS : S.Nonempty := ⟨B.min' hBne, mem_filter.mpr ⟨B.min'_mem hBne, hlt⟩⟩
      let a := S.max' hS; have haS := mem_filter.mp (S.max'_mem hS)
      have harc : (a, b) ∈ standardArcs D.1.2.1 := by
        refine (mem_standardArcs_iff D.1.2.1 (a, b)).mpr
          ⟨haS.2, (D.1.2.1.sameBlock_iff a b).mpr ⟨B, hB, haS.1, hb⟩, fun k hak hkb hk ↦ ?_⟩
        obtain ⟨C, hC, haC, hkC⟩ := (D.1.2.1.sameBlock_iff a k).mp hk
        obtain rfl : C = B := D.1.2.1.eq_of_mem_parts hC hB haC haS.1
        exact absurd (S.le_max' k (mem_filter.mpr ⟨hkC, hkb⟩)) (not_le_of_gt hak)
      exact Relation.EqvGen.trans _ a _ (ih a.1 (hb_val ▸ haS.2) a haS.1 rfl)
        (Relation.EqvGen.rel a b ⟨(a, b),
          standardArcs_snd_subset_diagramArcs_union_diagramTies D harc,
          le_rfl, haS.2.le, haS.2.le, le_rfl⟩)

private lemma boxRel_of_mem_blockInterval {n : ℕ} (D : DoublePlanarPartition n)
    {B : Finset (Fin n)} (hB : B ∈ D.1.2.1.parts) {x y : Fin n}
    (hx : x ∈ blockInterval B) (hy : y ∈ blockInterval B) : BoxRel D x y := by
  have hBne := D.1.2.1.nonempty_of_mem_parts hB
  have aux : ∀ z ∈ blockInterval B, BoxRel D (B.min' hBne) z := fun z hz ↦ by
    by_cases hzB : z ∈ B
    · exact boxRel_min'_mem D hB hBne z hzB
    · rcases (mem_blockInterval_iff B z).mp hz with ⟨a', ha', b', hb', ha'z, hzb'⟩
      obtain ⟨a, b, harc, haB, -, -, haz, hzb, -⟩ := exists_arc_straddling hB ha' hb' hzB
        (lt_of_le_of_ne ha'z fun h ↦ hzB (h ▸ ha')) (lt_of_le_of_ne hzb' fun h ↦ hzB (h.symm ▸ hb'))
      exact Relation.EqvGen.trans _ a _ (boxRel_min'_mem D hB hBne a haB)
        (Relation.EqvGen.rel a z ⟨(a, b),
          standardArcs_snd_subset_diagramArcs_union_diagramTies D harc,
          le_rfl, (haz.trans hzb).le, haz.le, hzb.le⟩)
  exact Relation.EqvGen.trans _ (B.min' hBne) _ (Relation.EqvGen.symm _ _ (aux x hx)) (aux y hy)

/-- Two points `x, y : Fin n` lie in the same box (`BoxRel D x y`) if and only if they belong to
the interval hull of the same outer block of `P₂`. -/
theorem boxRel_iff_exists_mem_outerBlocks {n : ℕ} (D : DoublePlanarPartition n) (x y : Fin n) :
    BoxRel D x y ↔
      ∃ B ∈ D.1.2.1.outerBlocks, x ∈ blockInterval B ∧ y ∈ blockInterval B := by
  refine ⟨fun h ↦ ?_, fun ⟨B, hB, hx, hy⟩ ↦
    boxRel_of_mem_blockInterval D ((D.1.2.1.mem_outerBlocks_iff B).mp hB).mem_parts hx hy⟩
  induction h with
  | rel u v huv =>
    rcases huv with ⟨e, he, he1u, hue2, he1v, hve2⟩
    obtain ⟨A, hA, h1A, h2A⟩ :=
      (D.1.2.1.sameBlock_iff e.1 e.2).mp (sameBlock_snd_of_mem_diagramArcs_union_diagramTies he)
    obtain ⟨B, hB, he1B⟩ := exists_mem_outerBlocks_mem_blockInterval D.1.2.2 e.1
    have hBout := (D.1.2.1.mem_outerBlocks_iff B).mp hB
    have hBne := D.1.2.1.nonempty_of_mem_parts hBout.mem_parts
    have he1Icc : B.min' hBne ≤ e.1 ∧ e.1 ≤ B.max' hBne := by
      rwa [blockInterval_eq_Icc hBne, mem_Icc] at he1B
    have he2M : e.2 ≤ B.max' hBne := by
      by_cases hAB : A = B
      · exact hAB ▸ B.le_max' e.2 (hAB ▸ h2A)
      · have hm_lt : B.min' hBne < e.1 := lt_of_le_of_ne he1Icc.1 fun h ↦ Finset.disjoint_left.mp
          (D.1.2.1.disjoint hBout.mem_parts hA (Ne.symm hAB)) (B.min'_mem hBne) (h ▸ h1A)
        have h1_lt_M : e.1 < B.max' hBne := lt_of_le_of_ne he1Icc.2 fun h ↦ Finset.disjoint_left.mp
          (D.1.2.1.disjoint hBout.mem_parts hA (Ne.symm hAB)) (h ▸ B.max'_mem hBne) h1A
        by_contra! hM2
        exact hAB (Finpartition.isNoncrossing_iff.mp D.1.2.2 B hBout.mem_parts A hA (B.min' hBne)
          (B.min'_mem hBne) e.1 h1A (B.max' hBne) (B.max'_mem hBne) e.2 h2A hm_lt h1_lt_M hM2).symm
    refine ⟨B, hB, ?_, ?_⟩ <;> rw [blockInterval_eq_Icc hBne, mem_Icc]
    · exact ⟨he1Icc.1.trans he1u, hue2.trans he2M⟩
    · exact ⟨he1Icc.1.trans he1v, hve2.trans he2M⟩
  | refl u =>
    obtain ⟨B, hB, hu⟩ := exists_mem_outerBlocks_mem_blockInterval D.1.2.2 u; exact ⟨B, hB, hu, hu⟩
  | symm u v _ ih => rcases ih with ⟨B, hB, hu, hv⟩; exact ⟨B, hB, hv, hu⟩
  | trans u v w _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨B₁, hB₁, hu, hv₁⟩; rcases ih₂ with ⟨B₂, hB₂, hv₂, hw⟩
    by_cases h12 : B₁ = B₂
    · exact ⟨B₁, hB₁, hu, h12 ▸ hw⟩
    · exact absurd hv₂ (Finset.disjoint_left.mp
        (disjoint_blockInterval_of_mem_outerBlocks D.1.2.2 hB₁ hB₂ h12) hv₁)

/-- The boxes of a double planar partition `D`: equivalence classes (connected components of
points, arcs, ties, and bounded regions) under `BoxRel D`. -/
noncomputable def diagBoxes {n : ℕ} (D : DoublePlanarPartition n) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).image fun x ↦
    @Finset.filter _ (BoxRel D x) (Classical.decPred _) (univ : Finset (Fin n))

/-- Definitional unfolding of `diagBoxes`. -/
theorem diagBoxes_def {n : ℕ} (D : DoublePlanarPartition n) :
    diagBoxes D = (univ : Finset (Fin n)).image fun x ↦
      @Finset.filter _ (BoxRel D x) (Classical.decPred _) (univ : Finset (Fin n)) := by rfl

private lemma filter_boxRel_eq_blockInterval {n : ℕ} (D : DoublePlanarPartition n)
    {B : Finset (Fin n)} (hB : B ∈ D.1.2.1.outerBlocks) {x : Fin n} (hx : x ∈ blockInterval B) :
    @Finset.filter _ (BoxRel D x) (Classical.decPred _) (univ : Finset (Fin n)) =
      blockInterval B := by
  ext y; rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  simp only [mem_univ, true_and, boxRel_iff_exists_mem_outerBlocks]
  refine ⟨fun ⟨B', hB', hxB', hyB'⟩ ↦ ?_, fun hyB ↦ ⟨B, hB, hx, hyB⟩⟩
  by_cases hBB' : B = B'
  · exact hBB' ▸ hyB'
  · exact absurd hxB' (Finset.disjoint_left.mp
      (disjoint_blockInterval_of_mem_outerBlocks D.1.2.2 hB hB' hBB') hx)

/-- The boxes of `D` are precisely the interval hulls `[B.min', B.max']` of the outer blocks of
`P₂`. -/
theorem diagBoxes_eq_image_outerBlocks {n : ℕ} (D : DoublePlanarPartition n) :
    diagBoxes D = D.1.2.1.outerBlocks.image blockInterval := by
  ext K; simp only [diagBoxes_def, mem_image, mem_univ, true_and]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨B, hB, hK⟩ ↦ ?_⟩
  · obtain ⟨B, hB, hxB⟩ := exists_mem_outerBlocks_mem_blockInterval D.1.2.2 x
    exact ⟨B, hB, hx ▸ (filter_boxRel_eq_blockInterval D hB hxB).symm⟩
  · obtain ⟨x, hxB⟩ :=
      D.1.2.1.nonempty_of_mem_parts ((D.1.2.1.mem_outerBlocks_iff B).mp hB).mem_parts
    exact ⟨x, hK ▸ filter_boxRel_eq_blockInterval D hB (subset_blockInterval B hxB)⟩

/-- Membership characterization of `diagBoxes D`. -/
theorem mem_diagBoxes_iff {n : ℕ} (D : DoublePlanarPartition n) (K : Finset (Fin n)) :
    K ∈ diagBoxes D ↔ ∃ B ∈ D.1.2.1.outerBlocks, blockInterval B = K := by
  rw [diagBoxes_eq_image_outerBlocks, mem_image]

/-- The number of boxes in the diagram of `D`. -/
noncomputable def boxCount {n : ℕ} (D : DoublePlanarPartition n) : ℕ := (diagBoxes D).card

/-- Definitional unfolding of `boxCount`. -/
theorem boxCount_def {n : ℕ} (D : DoublePlanarPartition n) :
    boxCount D = (diagBoxes D).card := by rfl

/-- The number of boxes in `D` equals the number of outer blocks of `P₂`. -/
theorem boxCount_eq_card_outerBlocks {n : ℕ} (D : DoublePlanarPartition n) :
    boxCount D = D.1.2.1.outerBlocks.card := by
  rw [boxCount_def, diagBoxes_eq_image_outerBlocks, card_image_of_injOn]
  intro B₁ h₁ B₂ h₂ heq; by_contra hne
  obtain ⟨x, hx₁⟩ :=
    D.1.2.1.nonempty_of_mem_parts ((D.1.2.1.mem_outerBlocks_iff B₁).mp h₁).mem_parts
  exact Finset.disjoint_left.mp (disjoint_blockInterval_of_mem_outerBlocks D.1.2.2 h₁ h₂ hne)
    (subset_blockInterval B₁ hx₁) (heq ▸ subset_blockInterval B₁ hx₁)

/-- The empty diagram on `Fin 0` has `0` boxes. -/
@[simp]
theorem boxCount_zero (D : DoublePlanarPartition 0) : boxCount D = 0 := by
  rw [boxCount_eq_card_outerBlocks]
  have hle := card_le_card D.1.2.1.outerBlocks_subset_parts
  have hparts : D.1.2.1.parts.card = 0 := by simp
  omega

/-- Every diagram of a double planar partition of `Fin n` with `n > 0` has at least `1` box. -/
theorem one_le_boxCount {n : ℕ} (hn : 0 < n) (D : DoublePlanarPartition n) : 1 ≤ boxCount D := by
  rw [boxCount_eq_card_outerBlocks]
  have hV : (univ : Finset (Fin n)).Nonempty := card_pos.mp (by simpa using hn)
  exact card_pos.mpr ⟨D.1.2.1.outerBlockPrime hV,
    (D.1.2.1.mem_outerBlocks_iff _).mpr (D.1.2.2.isOuterBlock_outerBlockPrime hV)⟩

/-- Every diagram of a double planar partition of `Fin n` has at most `n` boxes. -/
theorem boxCount_le {n : ℕ} (D : DoublePlanarPartition n) : boxCount D ≤ n := by
  rw [boxCount_eq_card_outerBlocks]
  exact (card_le_card D.1.2.1.outerBlocks_subset_parts).trans
    (by simpa using D.1.2.1.card_parts_le_card)

/-- For `n > 0`, a double planar partition of `Fin n` has `1 ≤ boxCount D ≤ n`. -/
theorem one_le_boxCount_and_le {n : ℕ} (hn : 0 < n) (D : DoublePlanarPartition n) :
    1 ≤ boxCount D ∧ boxCount D ≤ n := ⟨one_le_boxCount hn D, boxCount_le D⟩

end DiagramBoxes

/-! ### Explicit Witness for Figure 1 -/

section Figure1

private def fig1Part₁ : Finpartition (univ : Finset (Fin 10)) where
  parts := {{0, 3, 4}, {1}, {2}, {5}, {6, 8}, {7}, {9}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro a ha b hb hab
    simp only [Finset.mem_coe, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hab | exact by decide
  sup_parts := by decide
  bot_notMem := by decide

private def fig1Part₂ : Finpartition (univ : Finset (Fin 10)) where
  parts := {{0, 3, 4}, {1, 2}, {5}, {6, 8, 9}, {7}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro a ha b hb hab
    simp only [Finset.mem_coe, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hab | exact by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Concrete finer noncrossing partition `{0,3,4}|{1}|{2}|{5}|{6,8}|{7}|{9}` on `Fin 10`. -/
def fig1P₁ : TauCeti.NoncrossingPartition (univ : Finset (Fin 10)) := ⟨fig1Part₁, by decide⟩

/-- Concrete coarser noncrossing partition `{0,3,4}|{1,2}|{5}|{6,8,9}|{7}` on `Fin 10`. -/
def fig1P₂ : TauCeti.NoncrossingPartition (univ : Finset (Fin 10)) := ⟨fig1Part₂, by decide⟩

/-- Concrete `DoublePlanarPartition 10` example built from `fig1P₁` and `fig1P₂`. -/
def fig1Diagram : DoublePlanarPartition 10 :=
  ⟨(fig1P₁, fig1P₂), fun B hB ↦ by
    change B ∈ ({{0, 3, 4}, {1}, {2}, {5}, {6, 8}, {7}, {9}} : Finset (Finset (Fin 10))) at hB
    simp only [mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨{0, 3, 4}, by decide, by decide⟩
    · exact ⟨{1, 2}, by decide, by decide⟩
    · exact ⟨{1, 2}, by decide, by decide⟩
    · exact ⟨{5}, by decide, by decide⟩
    · exact ⟨{6, 8, 9}, by decide, by decide⟩
    · exact ⟨{7}, by decide, by decide⟩
    · exact ⟨{6, 8, 9}, by decide, by decide⟩⟩

/-- First component `P₁` of `fig1Diagram`. -/
theorem fig1Diagram_fst : fig1Diagram.1.1 = fig1P₁ := by rfl

/-- Second component `P₂` of `fig1Diagram`. -/
theorem fig1Diagram_snd : fig1Diagram.1.2 = fig1P₂ := by rfl

/-- Parts of the finer partition `P₁` in `fig1Diagram`. -/
theorem fig1Diagram_fst_parts :
    fig1Diagram.1.1.1.parts = {{0, 3, 4}, {1}, {2}, {5}, {6, 8}, {7}, {9}} := by rfl

/-- Parts of the coarser partition `P₂` in `fig1Diagram`. -/
theorem fig1Diagram_snd_parts :
    fig1Diagram.1.2.1.parts = {{0, 3, 4}, {1, 2}, {5}, {6, 8, 9}, {7}} := by rfl

/-- The outer blocks of `P₂` in `fig1Diagram` are `{0, 3, 4}`, `{5}`, and `{6, 8, 9}`. -/
theorem fig1Diagram_outerBlocks :
    fig1Diagram.1.2.1.outerBlocks = {{0, 3, 4}, {5}, {6, 8, 9}} := by
  ext B
  change B ∈ fig1Part₂.outerBlocks ↔ B ∈ ({{0, 3, 4}, {5}, {6, 8, 9}} : Finset (Finset (Fin 10)))
  by_cases hB : B ∈ fig1Part₂.parts
  · rw [Finpartition.mem_outerBlocks_iff, Finpartition.isOuterBlock_iff,
      (by decide : fig1Part₂.IsNoncrossing).isInnerBlock_iff_forall]
    change B ∈ ({{0, 3, 4}, {1, 2}, {5}, {6, 8, 9}, {7}} : Finset (Finset (Fin 10))) at hB
    simp only [mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · refine ⟨fun h ↦ absurd (fig1Part₂.outerBlocks_subset_parts h) hB, fun h ↦ absurd ?_ hB⟩
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> decide

/-- The diagram `fig1Diagram` has exactly `3` boxes. -/
theorem boxCount_fig1Diagram : boxCount fig1Diagram = 3 := by
  rw [boxCount_eq_card_outerBlocks, fig1Diagram_outerBlocks]; decide

end Figure1

end Papers.arxiv_2310_07317
