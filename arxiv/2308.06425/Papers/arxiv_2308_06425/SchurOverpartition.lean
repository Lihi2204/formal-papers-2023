module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Robson da Silva, James A.
   Sellers, "Elementary Proofs of Arithmetic Properties for Schur-Type Overpartitions Modulo
   Small Powers of 2", arXiv:2308.06425v1, https://arxiv.org/abs/2308.06425. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.Basic
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Data.List.Chain
import TauCeti.RingTheory.PowerSeries.CoeffProd

/-!
# Schur-Type Overpartitions and Their Generating Function

Combinatorial definition of Broudy–Lovejoy's Schur-type overpartitions $S(n)$ on the canonical
carrier `Nat.Partition.overpartitions`, together with an elementary telescoping-product proof of
their generating function identity
$$\sum_{n=0}^{\infty} S(n)\, q^n
  = \frac{1}{(q; q^6)_\infty (q^5; q^6)_\infty (q^6; q^6)_\infty}
  = \frac{f_2 f_3}{f_1 f_6^2}.$$

## Main declarations

* `Papers.arxiv_2308_06425.SchurResidue`, `Papers.arxiv_2308_06425.schurDiffMatrix`,
  `Papers.arxiv_2308_06425.schurResidueOf`, `Papers.arxiv_2308_06425.overpartitionParts`,
  `Papers.arxiv_2308_06425.IsSchurPartList`,
  `Papers.arxiv_2308_06425.IsSchurTypeOverpartition`,
  `Papers.arxiv_2308_06425.schurOverpartitions`, `Papers.arxiv_2308_06425.schurCount`,
  `Papers.arxiv_2308_06425.schurSeries`: combinatorial definition and generating series of
  Schur-type overpartitions.
* `Papers.arxiv_2308_06425.sum_map_fst_overpartitionParts`,
  `Papers.arxiv_2308_06425.pos_of_mem_overpartitionParts`,
  `Papers.arxiv_2308_06425.pairwise_ge_overpartitionParts`,
  `Papers.arxiv_2308_06425.overpartitionParts_injective`: structural API for tagged
  overpartition part lists.
* `Papers.arxiv_2308_06425.schurCount_zero`, `Papers.arxiv_2308_06425.schurCount_one`,
  `Papers.arxiv_2308_06425.schurCount_five`, `Papers.arxiv_2308_06425.schurCount_six`,
  `Papers.arxiv_2308_06425.schurCount_seven`: small-value sanity checks.
* `Papers.arxiv_2308_06425.schurSeries_mul_tprod_eq_one`,
  `Papers.arxiv_2308_06425.schurSeries_eq_tprod_inv`: infinite $q$-Pochhammer product
  representation of $\sum_{n \ge 0} S(n) q^n$.
* `Papers.arxiv_2308_06425.schurSeries_mul_eta_denom`,
  `Papers.arxiv_2308_06425.schurSeries_eq_eta_quotient`: eta-quotient form
  $\sum_{n \ge 0} S(n) q^n = f_2 f_3 / (f_1 f_6^2)$.

## Source correspondence

Section 1 (`arXiv:2308.06425v1`, `main.tex` lines 98–121: definition of $S(n)$, difference matrix
$\overline{A}_{3,1}$, and infinite product formula) and Section 2 (`main.tex` lines 139–148,
`\label{gf}`: eta-quotient generating function).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_06425

open PowerSeries (X coeff constantCoeff expand pentagonalSeries)
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Combinatorial Definition of Schur-Type Overpartitions -/

/-- The four residue classes modulo $3$ occurring in Schur-type overpartitions:
overlined residues $\overline{1}, \overline{2}, \overline{3}$ and the non-overlined residue $3$. -/
inductive SchurResidue : Type
  /-- Overlined part congruent to $1 \pmod 3$. -/
  | barOne
  /-- Overlined part congruent to $2 \pmod 3$. -/
  | barTwo
  /-- Overlined part divisible by $3$. -/
  | barThree
  /-- Non-overlined part divisible by $3$. -/
  | plainThree
  deriving DecidableEq, Repr

/-- The $4 \times 4$ difference matrix $\overline{A}_{3,1}$ governing adjacent parts of a
Schur-type overpartition. -/
def schurDiffMatrix : SchurResidue → SchurResidue → ℕ
  | .barOne, .barOne => 3 | .barOne, .barTwo => 2 | .barOne, .barThree => 4
  | .barOne, .plainThree => 1
  | .barTwo, .barOne => 4 | .barTwo, .barTwo => 3 | .barTwo, .barThree => 5
  | .barTwo, .plainThree => 2
  | .barThree, .barOne => 5 | .barThree, .barTwo => 4 | .barThree, .barThree => 6
  | .barThree, .plainThree => 3
  | .plainThree, .barOne => 2 | .plainThree, .barTwo => 1 | .plainThree, .barThree => 3
  | .plainThree, .plainThree => 0

lemma schurDiffMatrix_def (u v : SchurResidue) :
    schurDiffMatrix u v =
      match u, v with
      | .barOne, .barOne => 3 | .barOne, .barTwo => 2 | .barOne, .barThree => 4
      | .barOne, .plainThree => 1
      | .barTwo, .barOne => 4 | .barTwo, .barTwo => 3 | .barTwo, .barThree => 5
      | .barTwo, .plainThree => 2
      | .barThree, .barOne => 5 | .barThree, .barTwo => 4 | .barThree, .barThree => 6
      | .barThree, .plainThree => 3
      | .plainThree, .barOne => 2 | .plainThree, .barTwo => 1 | .plainThree, .barThree => 3
      | .plainThree, .plainThree => 0 := by rfl

/-- The residue class in $\{\overline{1}, \overline{2}, \overline{3}, 3\}$ assigned to a tagged
part `(val, overlined)`. Returns `none` when `overlined = false` and `val` is not divisible by $3$,
encoding that only parts divisible by $3$ may occur non-overlined. -/
def schurResidueOf (val : ℕ) (overlined : Bool) : Option SchurResidue :=
  if overlined then
    match val % 3 with
    | 1 => some .barOne
    | 2 => some .barTwo
    | _ => some .barThree
  else
    if val % 3 = 0 then some .plainThree else none

lemma schurResidueOf_def (val : ℕ) (overlined : Bool) :
    schurResidueOf val overlined =
      if overlined then
        match val % 3 with
        | 1 => some .barOne | 2 => some .barTwo | _ => some .barThree
      else if val % 3 = 0 then some .plainThree else none := by rfl

/-- The weakly decreasing tagged part list of an overpartition `(p, S)`. Each distinct part size
`a` occurring in `p.parts` (in strictly decreasing order) emits `(a, true)` followed by
`p.parts.count a - 1` copies of `(a, false)` if `a ∈ S`, and `p.parts.count a` copies of
`(a, false)` otherwise. -/
def overpartitionParts {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) : List (ℕ × Bool) :=
  (p.parts.toFinset.sort (· ≥ ·)).flatMap fun a ↦
    if a ∈ S then (a, true) :: List.replicate (p.parts.count a - 1) (a, false)
    else List.replicate (p.parts.count a) (a, false)

lemma overpartitionParts_def {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    overpartitionParts p S =
      (p.parts.toFinset.sort (· ≥ ·)).flatMap fun a ↦
        if a ∈ S then (a, true) :: List.replicate (p.parts.count a - 1) (a, false)
        else List.replicate (p.parts.count a) (a, false) := by rfl

private lemma sum_map_sort (s : Finset ℕ) (f : ℕ → ℕ) :
    ((s.sort (· ≥ ·)).map f).sum = ∑ b ∈ s, f b := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl

private lemma coe_map_fst_overpartitionParts {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    ((overpartitionParts p S).map Prod.fst : Multiset ℕ) = p.parts := by
  ext a
  rw [overpartitionParts_def, List.map_flatMap]
  have hmap :
      (p.parts.toFinset.sort (· ≥ ·)).flatMap (fun b ↦
          (if b ∈ S then (b, true) :: List.replicate (p.parts.count b - 1) (b, false)
            else List.replicate (p.parts.count b) (b, false)).map Prod.fst) =
        (p.parts.toFinset.sort (· ≥ ·)).flatMap
          (fun b ↦ List.replicate (p.parts.count b) b) := by
    refine List.flatMap_congr fun b hb ↦ ?_
    have hc : 1 ≤ p.parts.count b :=
      Nat.succ_le_of_lt (Multiset.count_pos.mpr
        (Multiset.mem_toFinset.mp ((Finset.mem_sort _).mp hb)))
    split_ifs
    · simp only [List.map_cons, List.map_replicate]
      conv_rhs =>
        rw [show p.parts.count b = (p.parts.count b - 1) + 1 by omega, List.replicate_succ]
    · simp
  rw [hmap, Multiset.coe_count, List.count_flatMap, sum_map_sort]
  have hsum : (∑ b ∈ p.parts.toFinset, (List.count a ∘ fun b ↦
      List.replicate (p.parts.count b) b) b) =
      ∑ b ∈ p.parts.toFinset, if b = a then p.parts.count b else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [Function.comp_def]
    by_cases hba : b = a
    · subst hba; simp
    · simp [hba, List.count_replicate]
  rw [hsum, Finset.sum_ite_eq']
  by_cases ha : a ∈ p.parts.toFinset
  · simp [ha]
  · simp [ha, Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha)]

/-- The part sizes of `overpartitionParts p S` sum to `n`. -/
theorem sum_map_fst_overpartitionParts {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    ((overpartitionParts p S).map Prod.fst).sum = n := by
  rw [← Multiset.sum_coe, coe_map_fst_overpartitionParts, p.parts_sum]

/-- Every entry in `overpartitionParts p S` has positive part size. -/
theorem pos_of_mem_overpartitionParts {n : ℕ} {p : Nat.Partition n} {S : Finset ℕ}
    {x : ℕ × Bool} (hx : x ∈ overpartitionParts p S) : 0 < x.1 := by
  have hx' : x.1 ∈ p.parts := by
    rw [← coe_map_fst_overpartitionParts p S]
    exact Multiset.mem_coe.mpr (List.mem_map_of_mem hx)
  exact p.parts_pos hx'

private def leTag (x y : ℕ × Bool) : Prop :=
  y.1 < x.1 ∨ (y.1 = x.1 ∧ (x.2 = true ∨ y.2 = false))

private lemma leTag_antisymm {x y : ℕ × Bool} (h1 : leTag x y) (h2 : leTag y x) : x = y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [leTag] at h1 h2
  have hac : a = c := by omega
  subst hac
  have hbd : b = d := by cases b <;> cases d <;> simp_all
  simp [hbd]

private lemma pairwise_leTag_overpartitionParts {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    (overpartitionParts p S).Pairwise leTag := by
  rw [overpartitionParts_def, List.pairwise_flatMap]
  refine ⟨fun a _ ↦ ?_, ?_⟩
  · split_ifs
    · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ?_⟩
      · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hy; exact Or.inr ⟨rfl, Or.inl rfl⟩
      · exact List.pairwise_replicate.mpr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))
    · exact List.pairwise_replicate.mpr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))
  · have hgt : (p.parts.toFinset.sort (· ≥ ·)).Pairwise (· > ·) :=
      ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun ⟨h1, h2⟩ ↦
        lt_of_le_of_ne h1 (Ne.symm h2)
    refine hgt.imp fun {a b} hab x hx y hy ↦ ?_
    have fst_eq : ∀ {c : ℕ} {z : ℕ × Bool},
        z ∈ (if c ∈ S then (c, true) :: List.replicate (p.parts.count c - 1) (c, false)
          else List.replicate (p.parts.count c) (c, false)) → z.1 = c := by
      intro c z hz
      split_ifs at hz
      · rcases List.mem_cons.mp hz with rfl | hz
        · rfl
        · exact congrArg Prod.fst (List.mem_replicate.mp hz).2
      · exact congrArg Prod.fst (List.mem_replicate.mp hz).2
    have hxa := fst_eq hx; have hyb := fst_eq hy
    exact Or.inl (by omega)

/-- The tagged part list `overpartitionParts p S` is weakly decreasing in part size. -/
theorem pairwise_ge_overpartitionParts {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    (overpartitionParts p S).Pairwise (fun x y ↦ y.1 ≤ x.1) :=
  (pairwise_leTag_overpartitionParts p S).imp fun h ↦ by rcases h with h | ⟨h, _⟩ <;> omega

private lemma mem_overpartitionParts_true_iff {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ)
    (a : ℕ) : (a, true) ∈ overpartitionParts p S ↔ a ∈ p.parts.toFinset ∧ a ∈ S := by
  rw [overpartitionParts_def, List.mem_flatMap]
  constructor
  · rintro ⟨b, hb, hmem⟩
    have hb' : b ∈ p.parts.toFinset := (Finset.mem_sort _).mp hb
    split_ifs at hmem with hbs
    · rcases List.mem_cons.mp hmem with h | h
      · obtain ⟨rfl, _⟩ := Prod.mk.inj h; exact ⟨hb', hbs⟩
      · exact absurd (List.mem_replicate.mp h).2 (by simp)
    · exact absurd (List.mem_replicate.mp hmem).2 (by simp)
  · rintro ⟨ha, has⟩; exact ⟨a, (Finset.mem_sort _).mpr ha, by simp [has]⟩

/-- On valid overpartitions (`Nat.Partition.IsOverpartition`), the tagged part list determines
`(p, S)` uniquely. -/
theorem overpartitionParts_injective {n : ℕ} {p₁ p₂ : Nat.Partition n} {S₁ S₂ : Finset ℕ}
    (h₁ : Nat.Partition.IsOverpartition p₁ S₁) (h₂ : Nat.Partition.IsOverpartition p₂ S₂)
    (heq : overpartitionParts p₁ S₁ = overpartitionParts p₂ S₂) : (p₁, S₁) = (p₂, S₂) := by
  have hp : p₁ = p₂ := Nat.Partition.ext <| by
    rw [← coe_map_fst_overpartitionParts p₁ S₁, ← coe_map_fst_overpartitionParts p₂ S₂, heq]
  subst hp
  refine Prod.ext rfl (Finset.ext fun a ↦ ?_)
  have hiff : (a, true) ∈ overpartitionParts p₁ S₁ ↔ (a, true) ∈ overpartitionParts p₁ S₂ := by
    rw [heq]
  rw [mem_overpartitionParts_true_iff, mem_overpartitionParts_true_iff] at hiff
  exact ⟨fun ha ↦ (hiff.mp ⟨h₁ ha, ha⟩).2, fun ha ↦ (hiff.mpr ⟨h₂ ha, ha⟩).2⟩

/-- Predicate characterizing tagged part lists of Schur-type overpartitions:
1. every part is positive and has a valid residue in $\{\overline{1}, \overline{2}, \overline{3},
   3\}$ (only multiples of $3$ may occur non-overlined);
2. if nonempty, the smallest part is $\overline{1}, \overline{2}, \overline{3},$ or $6 \pmod 6$;
3. adjacent parts satisfy $\lambda_i - \lambda_{i+1} \ge \overline{A}_{3,1}(u, v)$ and
   $\lambda_i - \lambda_{i+1} \equiv \overline{A}_{3,1}(u, v) \pmod 6$. -/
def IsSchurPartList (L : List (ℕ × Bool)) : Prop :=
  (∀ x ∈ L, 0 < x.1 ∧ (schurResidueOf x.1 x.2).isSome) ∧
  (∀ h : L ≠ [],
    let x := L.getLast h
    (x.2 = true ∧ (x.1 % 6 = 1 ∨ x.1 % 6 = 2 ∨ x.1 % 6 = 3)) ∨
    (x.2 = false ∧ x.1 % 6 = 0)) ∧
  L.IsChain (fun x y ↦
    ∃ u v, schurResidueOf x.1 x.2 = some u ∧ schurResidueOf y.1 y.2 = some v ∧
      y.1 + schurDiffMatrix u v ≤ x.1 ∧ (x.1 - y.1) % 6 = schurDiffMatrix u v % 6)

lemma isSchurPartList_iff (L : List (ℕ × Bool)) :
    IsSchurPartList L ↔
      (∀ x ∈ L, 0 < x.1 ∧ (schurResidueOf x.1 x.2).isSome) ∧
      (∀ h : L ≠ [],
        let x := L.getLast h
        (x.2 = true ∧ (x.1 % 6 = 1 ∨ x.1 % 6 = 2 ∨ x.1 % 6 = 3)) ∨
        (x.2 = false ∧ x.1 % 6 = 0)) ∧
      L.IsChain (fun x y ↦
        ∃ u v, schurResidueOf x.1 x.2 = some u ∧ schurResidueOf y.1 y.2 = some v ∧
          y.1 + schurDiffMatrix u v ≤ x.1 ∧ (x.1 - y.1) % 6 = schurDiffMatrix u v % 6) := by rfl

/-- Decidability of `IsSchurPartList`. -/
instance instDecidableIsSchurPartList (L : List (ℕ × Bool)) : Decidable (IsSchurPartList L) :=
  let stepRel : (ℕ × Bool) → (ℕ × Bool) → Prop := fun x y ↦
    ∃ u v, schurResidueOf x.1 x.2 = some u ∧ schurResidueOf y.1 y.2 = some v ∧
      y.1 + schurDiffMatrix u v ≤ x.1 ∧ (x.1 - y.1) % 6 = schurDiffMatrix u v % 6
  let decStep (x y : ℕ × Bool) : Decidable (stepRel x y) :=
    match hx : schurResidueOf x.1 x.2, hy : schurResidueOf y.1 y.2 with
    | some u, some v =>
      decidable_of_iff
        (y.1 + schurDiffMatrix u v ≤ x.1 ∧ (x.1 - y.1) % 6 = schurDiffMatrix u v % 6)
        ⟨fun h ↦ ⟨u, v, hx, hy, h.1, h.2⟩,
         fun ⟨u', v', hu', hv', h1, h2⟩ ↦ by
           have hu := Option.some.inj (hu'.symm.trans hx)
           have hv := Option.some.inj (hv'.symm.trans hy)
           subst hu; subst hv; exact ⟨h1, h2⟩⟩
    | none, _ => isFalse fun ⟨_, _, hu, _⟩ ↦ by rw [hx] at hu; cases hu
    | _, none => isFalse fun ⟨_, _, _, hv, _⟩ ↦ by rw [hy] at hv; cases hv
  let rec decChain : ∀ l : List (ℕ × Bool), Decidable (l.IsChain stepRel)
    | [] => isTrue List.IsChain.nil
    | [_] => isTrue (List.IsChain.singleton _)
    | a :: b :: l =>
      match decStep a b, decChain (b :: l) with
      | isTrue h1, isTrue h2 => isTrue (List.isChain_cons_cons.mpr ⟨h1, h2⟩)
      | isFalse h1, _ => isFalse fun h ↦ h1 (List.isChain_cons_cons.mp h).1
      | _, isFalse h2 => isFalse fun h ↦ h2 (List.isChain_cons_cons.mp h).2
  have : Decidable (L.IsChain stepRel) := decChain L
  decidable_of_iff _ (isSchurPartList_iff L).symm

/-- Predicate specifying that `(p, S)` is a Schur-type overpartition of `n`. -/
def IsSchurTypeOverpartition {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) : Prop :=
  Nat.Partition.IsOverpartition p S ∧ IsSchurPartList (overpartitionParts p S)

@[simp] lemma isSchurTypeOverpartition_iff {n : ℕ} {p : Nat.Partition n} {S : Finset ℕ} :
    IsSchurTypeOverpartition p S ↔
      Nat.Partition.IsOverpartition p S ∧ IsSchurPartList (overpartitionParts p S) := by rfl

/-- Decidability of `IsSchurTypeOverpartition`. -/
instance instDecidableIsSchurTypeOverpartition {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    Decidable (IsSchurTypeOverpartition p S) :=
  decidable_of_iff
    (Nat.Partition.IsOverpartition p S ∧ IsSchurPartList (overpartitionParts p S))
    isSchurTypeOverpartition_iff.symm

/-- The finite set of all Schur-type overpartitions of `n`, carved out from the canonical
overpartition carrier `Nat.Partition.overpartitions n`. -/
def schurOverpartitions (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (Nat.Partition.overpartitions n).filter (fun x ↦ IsSchurTypeOverpartition x.1 x.2)

lemma schurOverpartitions_def (n : ℕ) :
    schurOverpartitions n =
      (Nat.Partition.overpartitions n).filter (fun x ↦ IsSchurTypeOverpartition x.1 x.2) := by rfl

/-- Membership characterization for `schurOverpartitions n`. -/
@[simp] theorem mem_schurOverpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ schurOverpartitions n ↔ IsSchurTypeOverpartition x.1 x.2 := by
  rw [schurOverpartitions_def, Finset.mem_filter, Nat.Partition.mem_overpartitions,
    isSchurTypeOverpartition_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- The Schur-type overpartition counting function $S(n)$. -/
def schurCount (n : ℕ) : ℕ := (schurOverpartitions n).card

lemma schurCount_def (n : ℕ) : schurCount n = (schurOverpartitions n).card := by rfl

/-- The unique Schur-type overpartition of $0$ is the empty overpartition: $S(0) = 1$. -/
theorem schurCount_zero : schurCount 0 = 1 := by
  rw [schurCount_def]
  have heq : schurOverpartitions 0 = {(default, ∅)} := by
    ext ⟨p, S⟩
    rw [mem_schurOverpartitions, Finset.mem_singleton, isSchurTypeOverpartition_iff,
      Nat.Partition.isOverpartition_iff]
    have hp : p = default := Subsingleton.elim p default
    subst hp
    constructor
    · rintro ⟨hS, _⟩
      have hS' : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
      simp [hS']
    · intro h
      obtain ⟨_, rfl⟩ := Prod.mk.inj h
      refine ⟨by simp, ?_⟩
      have hemp : overpartitionParts (default : Nat.Partition 0) ∅ = [] := by
        simp [overpartitionParts_def]
      rw [hemp, isSchurPartList_iff]
      exact ⟨by simp, by simp, List.IsChain.nil⟩
  rw [heq, Finset.card_singleton]

/-- Ordinary generating series $\sum_{n=0}^{\infty} S(n)\, X^n \in R\llbracket X \rrbracket$. -/
noncomputable def schurSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (schurCount n : R)

lemma schurSeries_def (R : Type*) [Semiring R] :
    schurSeries R = PowerSeries.mk fun n ↦ (schurCount n : R) := by rfl

@[simp] lemma coeff_schurSeries (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (schurSeries R) = (schurCount n : R) := PowerSeries.coeff_mk n _

@[simp] lemma constantCoeff_schurSeries (R : Type*) [Semiring R] :
    constantCoeff (schurSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_schurSeries, schurCount_zero, Nat.cast_one]

@[simp] lemma map_schurSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (schurSeries R) = schurSeries S :=
  PowerSeries.ext fun _ ↦ by simp

/-! ### 2. Bijection Between Schur-Type Overpartitions and Valid Part Lists -/

private def schurOrd (x y : ℕ × Bool) : Prop :=
  y.1 < x.1 ∨ (y.1 = x.1 ∧ x.2 = false ∧ y.2 = false)

private lemma pairwise_schurOrd_of_isSchurPartList {L : List (ℕ × Bool)}
    (hL : IsSchurPartList L) : L.Pairwise schurOrd := by
  have : Trans schurOrd schurOrd schurOrd := ⟨fun hxy hyz ↦ by
    rcases hxy with h1 | ⟨h1, h2, _⟩ <;> rcases hyz with h4 | ⟨h4, _, h6⟩
    · exact Or.inl (lt_trans h4 h1)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨h4.trans h1, h2, h6⟩⟩
  refine List.isChain_iff_pairwise.mp (((isSchurPartList_iff L).mp hL).2.2.imp fun {x y} h ↦ ?_)
  obtain ⟨u, v, hu, hv, hle, _⟩ := h
  by_cases hgt : y.1 < x.1
  · exact Or.inl hgt
  · have hzero : schurDiffMatrix u v = 0 := by omega
    have huv : u = .plainThree ∧ v = .plainThree := by
      cases u <;> cases v <;> simp [schurDiffMatrix_def] at hzero ⊢
    rcases huv with ⟨rfl, rfl⟩
    have eq_false : ∀ {a : ℕ} {b : Bool}, schurResidueOf a b = some .plainThree → b = false := by
      intro a b hb
      cases b with
      | false => rfl
      | true =>
        rw [schurResidueOf_def] at hb; simp only [↓reduceIte] at hb
        split at hb <;> simp at hb
    exact Or.inr ⟨by omega, eq_false hu, eq_false hv⟩

private lemma count_true_le_one_of_pairwise {L : List (ℕ × Bool)}
    (hP : L.Pairwise schurOrd) (a : ℕ) : L.count (a, true) ≤ 1 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at hP; rw [List.count_cons]
    by_cases hxa : x = (a, true)
    · subst hxa
      have hnot : (a, true) ∉ xs := fun hm ↦ by
        rcases hP.1 _ hm with h | ⟨_, h, _⟩
        · exact lt_irrefl a h
        · simp at h
      simp [List.count_eq_zero.mpr hnot]
    · simp [beq_false_of_ne hxa, ih hP.2]

private lemma count_map_fst_eq_add (L : List (ℕ × Bool)) (a : ℕ) :
    (L.map Prod.fst).count a = L.count (a, true) + L.count (a, false) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨b, c⟩
    cases c <;> by_cases hba : b = a <;> simp [hba, ih] <;> omega

private lemma count_overpartitionParts_true {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) (a : ℕ) :
    (overpartitionParts p S).count (a, true) =
      if a ∈ p.parts.toFinset ∧ a ∈ S then 1 else 0 := by
  rw [overpartitionParts_def, List.count_flatMap, sum_map_sort]
  have hsum : (∑ b ∈ p.parts.toFinset, (List.count (a, true) ∘ fun b ↦
      if b ∈ S then (b, true) :: List.replicate (p.parts.count b - 1) (b, false)
      else List.replicate (p.parts.count b) (b, false)) b) =
      ∑ b ∈ p.parts.toFinset, if b = a then (if b ∈ S then 1 else 0) else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [Function.comp_def]
    by_cases hbs : b ∈ S <;> by_cases hba : b = a
    · subst hba; simp [hbs, List.count_replicate]
    · simp [hbs, hba, List.count_replicate]
    · subst hba; simp [hbs, List.count_replicate]
    · simp [hbs, hba, List.count_replicate]
  rw [hsum, Finset.sum_ite_eq']
  by_cases ha : a ∈ p.parts.toFinset <;> by_cases has : a ∈ S <;> simp [ha, has]

private def ofSchurPartListEq {n : ℕ} (L : List (ℕ × Bool)) (hL : IsSchurPartList L)
    (hsum : (L.map Prod.fst).sum = n) : Nat.Partition n × Finset ℕ :=
  ({ parts := (L.map Prod.fst : Multiset ℕ)
     parts_pos := fun {a} ha ↦ by
       obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ha)
       exact (((isSchurPartList_iff L).mp hL).1 x hx).1
     parts_sum := (Multiset.sum_coe (L.map Prod.fst)).trans hsum },
   ((L.filter (·.2)).map Prod.fst).toFinset)

private lemma isOverpartition_ofSchurPartListEq {n : ℕ} (L : List (ℕ × Bool))
    (hL : IsSchurPartList L) (hsum : (L.map Prod.fst).sum = n) :
    Nat.Partition.IsOverpartition (ofSchurPartListEq L hL hsum).1
      (ofSchurPartListEq L hL hsum).2 := by
  rw [Nat.Partition.isOverpartition_iff]; intro a ha
  simp only [ofSchurPartListEq, List.mem_toFinset, List.mem_map, List.mem_filter] at ha
  obtain ⟨x, ⟨hx, _⟩, rfl⟩ := ha
  simp only [ofSchurPartListEq, Multiset.mem_toFinset, Multiset.mem_coe]
  exact List.mem_map_of_mem hx

private lemma overpartitionParts_ofSchurPartListEq {n : ℕ} (L : List (ℕ × Bool))
    (hL : IsSchurPartList L) (hsum : (L.map Prod.fst).sum = n) :
    overpartitionParts (ofSchurPartListEq L hL hsum).1 (ofSchurPartListEq L hL hsum).2 = L := by
  set p := (ofSchurPartListEq L hL hsum).1
  set S := (ofSchurPartListEq L hL hsum).2
  have hord := pairwise_schurOrd_of_isSchurPartList hL
  have hleL : L.Pairwise leTag := hord.imp fun h ↦
    h.elim Or.inl fun ⟨h1, _, h3⟩ ↦ Or.inr ⟨h1, Or.inr h3⟩
  have hperm : List.Perm (overpartitionParts p S) L := by
    rw [List.perm_iff_count]; rintro ⟨a, b⟩
    have htrue : (overpartitionParts p S).count (a, true) = L.count (a, true) := by
      rw [count_overpartitionParts_true]
      have hmem : a ∈ p.parts.toFinset ∧ a ∈ S ↔ (a, true) ∈ L := by
        simp only [p, S, ofSchurPartListEq, Multiset.mem_toFinset, Multiset.mem_coe,
          List.mem_toFinset, List.mem_map, List.mem_filter]
        exact ⟨fun ⟨_, ⟨⟨c, d⟩, ⟨hcd, hd⟩, hca⟩⟩ ↦ by
            dsimp at hd hca; subst hca; subst hd; exact hcd,
          fun h ↦ ⟨⟨(a, true), h, rfl⟩, ⟨(a, true), ⟨h, rfl⟩, rfl⟩⟩⟩
      have hle1 := count_true_le_one_of_pairwise hord a
      by_cases h : (a, true) ∈ L
      · have hpos : 0 < L.count (a, true) := List.count_pos_iff.mpr h
        split_ifs with h1
        · omega
        · exact absurd (hmem.mpr h) h1
      · split_ifs with h1
        · exact absurd (hmem.mp h1) h
        · exact (List.count_eq_zero.mpr h).symm
    cases b
    · have h1 := count_map_fst_eq_add (overpartitionParts p S) a
      have h2 := count_map_fst_eq_add L a
      have hcoeq : ((overpartitionParts p S).map Prod.fst).count a = (L.map Prod.fst).count a := by
        rw [← Multiset.coe_count, coe_map_fst_overpartitionParts]
        exact Multiset.coe_count a (L.map Prod.fst)
      omega
    · exact htrue
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ leTag_antisymm h1 h2)
    (pairwise_leTag_overpartitionParts p S) hleL

/-! ### 3. Rank-1 Decomposition and Parametrization of Length-$s$ Lists -/

private instance instFintypeSchurResidue : Fintype SchurResidue where
  elems := {.barOne, .barTwo, .barThree, .plainThree}
  complete x := by cases x <;> simp

private def rowShift : SchurResidue → ℕ
  | .barOne => 1 | .barTwo => 2 | .barThree => 3 | .plainThree => 0

private def colShift : SchurResidue → ℕ
  | .barOne => 2 | .barTwo => 1 | .barThree => 3 | .plainThree => 0

private def isOverlined : SchurResidue → Bool
  | .plainThree => false | _ => true

private def tailBonus : SchurResidue → ℕ
  | .plainThree => 6 | _ => 0

private def posWeight (k : ℕ) (v : SchurResidue) : ℕ :=
  (k + 1) * rowShift v + k * colShift v

private lemma schurDiffMatrix_eq_rowShift_add_colShift (u v : SchurResidue) :
    schurDiffMatrix u v = rowShift u + colShift v := by cases u <;> cases v <;> rfl

private lemma three_dvd_rowShift_add_colShift (v : SchurResidue) :
    3 ∣ rowShift v + colShift v := by cases v <;> decide

private lemma schurResidueOf_of_mod_three {a : ℕ} {v : SchurResidue}
    (h : a % 3 = rowShift v % 3) : schurResidueOf a (isOverlined v) = some v := by
  cases v <;> simp [schurResidueOf_def, isOverlined, rowShift] at h ⊢ <;> simp [h]

private lemma isOverlined_of_schurResidueOf {a : ℕ} {b : Bool} {v : SchurResidue}
    (h : schurResidueOf a b = some v) : isOverlined v = b := by
  cases b
  · rw [schurResidueOf_def] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h; cases h; rfl
  · rw [schurResidueOf_def] at h
    simp only [↓reduceIte] at h
    split at h <;> (cases h; rfl)

private def buildVal {m : ℕ} (u : Fin (m + 1) → SchurResidue) (d : Fin (m + 1) → ℕ)
    (i : Fin (m + 1)) : ℕ :=
  rowShift (u i) + tailBonus (u (Fin.last m)) + 6 * d (Fin.last m) +
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i.1 ≤ j.1),
      (colShift (u j.succ) + rowShift (u j.succ) + 6 * d j.castSucc)

private lemma buildVal_last {m : ℕ} (u : Fin (m + 1) → SchurResidue) (d : Fin (m + 1) → ℕ) :
    buildVal u d (Fin.last m) =
      rowShift (u (Fin.last m)) + tailBonus (u (Fin.last m)) + 6 * d (Fin.last m) := by
  unfold buildVal
  have hemp : Finset.univ.filter (fun j : Fin m ↦ (Fin.last m).1 ≤ j.1) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := j.2; simp only [Fin.val_last]; omega
  rw [hemp, Finset.sum_empty, add_zero]

private lemma buildVal_castSucc {m : ℕ} (u : Fin (m + 1) → SchurResidue) (d : Fin (m + 1) → ℕ)
    (i : Fin m) :
    buildVal u d i.castSucc =
      buildVal u d i.succ + rowShift (u i.castSucc) + colShift (u i.succ) + 6 * d i.castSucc := by
  unfold buildVal
  have hfilt : Finset.univ.filter (fun j : Fin m ↦ i.castSucc.1 ≤ j.1) =
      insert i (Finset.univ.filter (fun j : Fin m ↦ i.succ.1 ≤ j.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
    omega
  have hnot : i ∉ Finset.univ.filter (fun j : Fin m ↦ i.succ.1 ≤ j.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
  rw [hfilt, Finset.sum_insert hnot]; ring

private lemma buildVal_pos {m : ℕ} (u : Fin (m + 1) → SchurResidue) (d : Fin (m + 1) → ℕ)
    (i : Fin (m + 1)) : 0 < buildVal u d i := by
  have hbase : 0 < rowShift (u (Fin.last m)) + tailBonus (u (Fin.last m)) := by
    cases u (Fin.last m) <;> decide
  by_cases hlast : i = Fin.last m
  · rw [hlast, buildVal_last]; omega
  · have hilt : i.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h ↦ hlast (Fin.ext h))
    let jlast : Fin m := ⟨m - 1, by omega⟩
    have hjle : colShift (u jlast.succ) + rowShift (u jlast.succ) + 6 * d jlast.castSucc ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i.1 ≤ j.1),
          (colShift (u j.succ) + rowShift (u j.succ) + 6 * d j.castSucc) :=
      Finset.single_le_sum
        (f := fun j : Fin m ↦ colShift (u j.succ) + rowShift (u j.succ) + 6 * d j.castSucc)
        (fun _ _ ↦ Nat.zero_le _)
        (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, jlast]; omega)
    have hjsucc : jlast.succ = Fin.last m := Fin.ext (by simp [jlast]; omega)
    rw [hjsucc] at hjle; unfold buildVal; omega

private lemma buildVal_mod_three {m : ℕ} (u : Fin (m + 1) → SchurResidue) (d : Fin (m + 1) → ℕ)
    (i : Fin (m + 1)) : buildVal u d i % 3 = rowShift (u i) % 3 := by
  unfold buildVal
  have htail : 3 ∣ tailBonus (u (Fin.last m)) := by cases u (Fin.last m) <;> decide
  have hsum : 3 ∣ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i.1 ≤ j.1),
      (colShift (u j.succ) + rowShift (u j.succ) + 6 * d j.castSucc) :=
    Finset.dvd_sum fun j _ ↦ by have := three_dvd_rowShift_add_colShift (u j.succ); omega
  omega

private lemma sum_buildVal {m : ℕ} (u : Fin (m + 1) → SchurResidue) (d : Fin (m + 1) → ℕ) :
    ∑ i : Fin (m + 1), buildVal u d i =
      (m + 1) * tailBonus (u (Fin.last m)) + (∑ k : Fin (m + 1), posWeight k.1 (u k)) +
        ∑ k : Fin (m + 1), 6 * (k.1 + 1) * d k := by
  have hdouble :
      (∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i.1 ≤ j.1),
          (colShift (u j.succ) + rowShift (u j.succ) + 6 * d j.castSucc)) =
        (∑ j : Fin m, (j.1 + 1) * colShift (u j.succ)) +
          (∑ j : Fin m, (j.1 + 1) * rowShift (u j.succ)) +
          ∑ j : Fin m, (j.1 + 1) * (6 * d j.castSucc) := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    have h1 : (∑ j : Fin m, ∑ i : Fin (m + 1),
        if i.1 ≤ j.1 then colShift (u j.succ) + rowShift (u j.succ) + 6 * d j.castSucc else 0) =
        ∑ j : Fin m, (j.1 + 1) *
          (colShift (u j.succ) + rowShift (u j.succ) + 6 * d j.castSucc) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; congr 1
      have hcard : (Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ j.1)).card =
          (Finset.range (j.1 + 1)).card :=
        Finset.card_bij (fun i _ ↦ i.1)
          (fun _ hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and];
               have := Finset.mem_range.mp hk; omega, rfl⟩)
      rw [hcard, Finset.card_range]
    rw [h1]; simp only [mul_add, Finset.sum_add_distrib]
  have houter : (∑ i : Fin (m + 1), buildVal u d i) =
      (∑ i : Fin (m + 1), rowShift (u i)) + (m + 1) * tailBonus (u (Fin.last m)) +
        (m + 1) * (6 * d (Fin.last m)) +
        ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i.1 ≤ j.1),
          (colShift (u j.succ) + rowShift (u j.succ) + 6 * d j.castSucc) := by
    unfold buildVal; rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hrow : (∑ k : Fin (m + 1), posWeight k.1 (u k)) = (∑ i : Fin (m + 1), rowShift (u i)) +
      (∑ j : Fin m, (j.1 + 1) * rowShift (u j.succ)) +
      ∑ j : Fin m, (j.1 + 1) * colShift (u j.succ) := by
    simp only [posWeight, Finset.sum_add_distrib]
    rw [Fin.sum_univ_succ (f := fun k : Fin (m + 1) ↦ (k.1 + 1) * rowShift (u k)),
      Fin.sum_univ_succ (f := fun k : Fin (m + 1) ↦ k.1 * colShift (u k)),
      Fin.sum_univ_succ (f := fun i : Fin (m + 1) ↦ rowShift (u i))]
    simp only [Fin.val_zero, zero_add, one_mul, zero_mul, Fin.val_succ]
    have hsplit : ∑ j : Fin m, (j.1 + 1 + 1) * rowShift (u j.succ) =
        (∑ j : Fin m, rowShift (u j.succ)) + ∑ j : Fin m, (j.1 + 1) * rowShift (u j.succ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit]; ring
  have hd : (∑ k : Fin (m + 1), 6 * (k.1 + 1) * d k) =
      (∑ j : Fin m, (j.1 + 1) * (6 * d j.castSucc)) + (m + 1) * (6 * d (Fin.last m)) := by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) (by ring)
  rw [houter, hdouble, hrow, hd]; ring

private def buildList {m : ℕ} (u : Fin (m + 1) → SchurResidue) (d : Fin (m + 1) → ℕ) :
    List (ℕ × Bool) :=
  List.ofFn fun i : Fin (m + 1) ↦ (buildVal u d i, isOverlined (u i))

private lemma isSchurPartList_buildList {m : ℕ} (u : Fin (m + 1) → SchurResidue)
    (d : Fin (m + 1) → ℕ) : IsSchurPartList (buildList u d) := by
  rw [isSchurPartList_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [buildList, List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx
    exact ⟨buildVal_pos u d i, by rw [schurResidueOf_of_mod_three (buildVal_mod_three u d i)]; rfl⟩
  · intro hne
    have hlast : (buildList u d).getLast hne =
        (buildVal u d (Fin.last m), isOverlined (u (Fin.last m))) := by
      rw [List.getLast_eq_getElem]
      simp only [buildList, List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn, Fin.last]
    rw [hlast, buildVal_last]
    cases u (Fin.last m) <;> simp [isOverlined, rowShift, tailBonus]
  · rw [List.isChain_iff_getElem]; intro i hi
    rw [buildList, List.length_ofFn] at hi
    let j : Fin m := ⟨i, by omega⟩
    have h1 : (buildList u d)[i] = (buildVal u d j.castSucc, isOverlined (u j.castSucc)) := by
      simp only [buildList, List.getElem_ofFn, j, Fin.castSucc_mk]
    have h2 : (buildList u d)[i + 1] = (buildVal u d j.succ, isOverlined (u j.succ)) := by
      simp only [buildList, List.getElem_ofFn, j, Fin.succ_mk]
    rw [h1, h2]
    refine ⟨u j.castSucc, u j.succ,
      schurResidueOf_of_mod_three (buildVal_mod_three u d j.castSucc),
      schurResidueOf_of_mod_three (buildVal_mod_three u d j.succ), ?_, ?_⟩
    · rw [buildVal_castSucc, schurDiffMatrix_eq_rowShift_add_colShift]; omega
    · rw [buildVal_castSucc, schurDiffMatrix_eq_rowShift_add_colShift]; omega

private lemma buildList_injective {m : ℕ} {u₁ u₂ : Fin (m + 1) → SchurResidue}
    {d₁ d₂ : Fin (m + 1) → ℕ} (h : buildList u₁ d₁ = buildList u₂ d₂) :
    u₁ = u₂ ∧ d₁ = d₂ := by
  have helem : ∀ i : Fin (m + 1),
      (buildVal u₁ d₁ i, isOverlined (u₁ i)) = (buildVal u₂ d₂ i, isOverlined (u₂ i)) := by
    intro i
    have hi := congrArg (fun l : List (ℕ × Bool) ↦ l[i.1]?) h
    simp only [buildList, List.getElem?_ofFn, i.2, ↓reduceDIte, Option.some.injEq] at hi
    exact hi
  have hu : u₁ = u₂ := by
    funext i
    have h1 := schurResidueOf_of_mod_three (buildVal_mod_three u₁ d₁ i)
    have h2 := schurResidueOf_of_mod_three (buildVal_mod_three u₂ d₂ i)
    obtain ⟨hfst, hsnd⟩ := Prod.mk.inj (helem i)
    rw [hfst, hsnd] at h1
    exact Option.some.inj (h1.symm.trans h2)
  subst hu
  refine ⟨rfl, funext fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
  · have hlast := (Prod.mk.inj (helem (Fin.last m))).1
    rw [buildVal_last, buildVal_last] at hlast; omega
  · have hc := (Prod.mk.inj (helem j.castSucc)).1
    have hs := (Prod.mk.inj (helem j.succ)).1
    rw [buildVal_castSucc, buildVal_castSucc] at hc; omega

private lemma last_part_decomp {a : ℕ} {b : Bool} {v : SchurResidue} (hpos : 0 < a)
    (hres : schurResidueOf a b = some v)
    (hsmall : (b = true ∧ (a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3)) ∨ (b = false ∧ a % 6 = 0)) :
    rowShift v + tailBonus v + 6 * ((a - rowShift v - tailBonus v) / 6) = a := by
  rcases hsmall with ⟨rfl, h1 | h2 | h3⟩ | ⟨rfl, h0⟩
  · rw [schurResidueOf_def] at hres
    simp only [↓reduceIte, show a % 3 = 1 by omega] at hres
    cases Option.some.inj hres; simp only [rowShift, tailBonus]; omega
  · rw [schurResidueOf_def] at hres
    simp only [↓reduceIte, show a % 3 = 2 by omega] at hres
    cases Option.some.inj hres; simp only [rowShift, tailBonus]; omega
  · rw [schurResidueOf_def] at hres
    simp only [↓reduceIte, show a % 3 = 0 by omega] at hres
    cases Option.some.inj hres; simp only [rowShift, tailBonus]; omega
  · rw [schurResidueOf_def] at hres
    simp only [Bool.false_eq_true, ↓reduceIte, show a % 3 = 0 by omega] at hres
    cases Option.some.inj hres; simp only [rowShift, tailBonus]; omega

private lemma exists_params_of_isSchurPartList {m : ℕ} (L : List (ℕ × Bool))
    (hlen : L.length = m + 1) (hL : IsSchurPartList L) :
    ∃ (u : Fin (m + 1) → SchurResidue) (d : Fin (m + 1) → ℕ), buildList u d = L := by
  have hL' := (isSchurPartList_iff L).mp hL
  let u : Fin (m + 1) → SchurResidue := fun i ↦
    (schurResidueOf L[i.1].1 L[i.1].2).get (hL'.1 _ (List.getElem_mem _)).2
  have hu : ∀ i : Fin (m + 1), schurResidueOf L[i.1].1 L[i.1].2 = some (u i) :=
    fun i ↦ (Option.some_get _).symm
  let d : Fin (m + 1) → ℕ := fun i ↦
    if h : i.1 < m then
      (L[i.1].1 - L[i.1 + 1].1 - schurDiffMatrix (u i) (u ⟨i.1 + 1, by omega⟩)) / 6
    else (L[m].1 - rowShift (u (Fin.last m)) - tailBonus (u (Fin.last m))) / 6
  have hval : ∀ k : ℕ, ∀ (i : Fin (m + 1)), m - i.1 = k → buildVal u d i = L[i.1].1 := by
    intro k; induction k with
    | zero =>
      intro i hi
      have him : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
      subst him; rw [buildVal_last]
      have hne : L ≠ [] := by intro h; simp [h] at hlen
      have hsmall := hL'.2.1 hne
      have hgetLast : L.getLast hne = L[m] := by rw [List.getLast_eq_getElem]; congr 1; omega
      rw [hgetLast] at hsmall
      have hdlast : d (Fin.last m) =
          (L[m].1 - rowShift (u (Fin.last m)) - tailBonus (u (Fin.last m))) / 6 := by simp [d]
      rw [hdlast]; simp only [Fin.val_last]
      exact last_part_decomp (hL'.1 _ (List.getElem_mem _)).1 (hu (Fin.last m)) hsmall
    | succ k ih =>
      intro i hi
      have him : i.1 < m := by omega
      let j : Fin m := ⟨i.1, him⟩
      have hij : i = j.castSucc := Fin.ext rfl
      rw [hij, buildVal_castSucc, ih j.succ (by simp [j]; omega)]
      obtain ⟨u1, v1, hu1, hv1, hle, hmod⟩ := (List.isChain_iff_getElem.mp hL'.2.2) j.1 (by omega)
      have hu1' := Option.some.inj (hu1.symm.trans (hu j.castSucc))
      have hv1' := Option.some.inj (hv1.symm.trans (hu j.succ))
      subst hu1'; subst hv1'
      have hdj : d j.castSucc =
          (L[j.1].1 - L[j.1 + 1].1 - schurDiffMatrix (u j.castSucc) (u j.succ)) / 6 := by
        simp [d, j, him]
      rw [hdj, add_assoc _ (rowShift _) (colShift _), ← schurDiffMatrix_eq_rowShift_add_colShift]
      simp only [Fin.val_castSucc, Fin.val_succ, j] at hle hmod ⊢; omega
  refine ⟨u, d, List.ext_getElem (by simp [buildList, hlen]) fun i hi1 hi2 ↦ ?_⟩
  let idx : Fin (m + 1) := ⟨i, by rw [hlen] at hi2; exact hi2⟩
  simp only [buildList, List.getElem_ofFn]
  exact Prod.ext (hval (m - idx.1) idx rfl) (isOverlined_of_schurResidueOf (hu idx))

/-! ### 4. Generating Function via Finite Telescoping -/

private noncomputable def geomPow {R : Type*} [CommRing R] (m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if m ∣ n then 1 else 0

private lemma coeff_geomPow {R : Type*} [CommRing R] (m n : ℕ) :
    coeff n (geomPow (R := R) m) = if m ∣ n then 1 else 0 := PowerSeries.coeff_mk n _

private lemma geomPow_mul_one_sub {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    geomPow (R := R) m * (1 - X ^ m) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', coeff_geomPow, PowerSeries.coeff_one]
  by_cases hn0 : n = 0
  · subst hn0; simp [show ¬ m ≤ 0 by omega]
  · simp only [hn0, ↓reduceIte]
    by_cases hmn : m ≤ n
    · have hdvd : m ∣ n - m ↔ m ∣ n :=
        ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, by rw [mul_add, mul_one]; omega⟩,
         fun ⟨k, hk⟩ ↦ match k with
           | 0 => by omega
           | k' + 1 => ⟨k', by rw [mul_add, mul_one] at hk; omega⟩⟩
      simp [hmn, coeff_geomPow, hdvd]
    · have hndvd : ¬ m ∣ n := fun ⟨k, hk⟩ ↦ by cases k with | zero => omega | succ _ => nlinarith
      simp [hmn, hndvd]

private lemma X_pow_dvd_geomPow_sub_one {R : Type*} [CommRing R] {d m : ℕ} (hdm : d < m) :
    (X : R⟦X⟧) ^ (d + 1) ∣ geomPow (R := R) m - 1 := by
  rw [PowerSeries.X_pow_dvd_iff]; intro k hk
  rw [map_sub, coeff_geomPow, PowerSeries.coeff_one]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hndvd : ¬ m ∣ k := fun ⟨q, hq⟩ ↦ by cases q with | zero => omega | succ _ => nlinarith
    simp [hk0, hndvd]

private def countWeighted (f : ℕ → ℕ) (s N n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin s → Fin (N + 1))).filter
    (fun d ↦ ∑ k : Fin s, f k.1 * (d k).1 = n)).card

private lemma coeff_prod_geomPow {R : Type*} [CommRing R] (f : ℕ → ℕ) (s N : ℕ)
    (hf : ∀ k < s, 0 < f k) :
    ∀ n ≤ N, coeff n (∏ k ∈ Finset.range s, geomPow (R := R) (f k)) =
      (countWeighted f s N n : R) := by
  induction s with
  | zero =>
    intro n _
    simp only [Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_one, countWeighted,
      Finset.univ_eq_empty, Finset.sum_empty]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn, Ne.symm hn]
  | succ s ih =>
    intro n hn
    rw [Finset.prod_range_succ, PowerSeries.coeff_mul]
    have hfs : 0 < f s := hf s (Nat.lt_succ_self s)
    have hrewrite :
        (∑ p ∈ Finset.antidiagonal n,
            coeff p.1 (∏ k ∈ Finset.range s, geomPow (R := R) (f k)) *
              coeff p.2 (geomPow (R := R) (f s))) =
          ∑ p ∈ (Finset.antidiagonal n).filter (fun p ↦ f s ∣ p.2),
            (countWeighted f s N p.1 : R) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp1 : p.1 ≤ n := by have := Finset.mem_antidiagonal.mp hp; omega
      rw [ih (fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)) p.1 (le_trans hp1 hn), coeff_geomPow]
      split_ifs <;> simp
    have hsum :
        (∑ p ∈ (Finset.antidiagonal n).filter (fun p ↦ f s ∣ p.2),
            (countWeighted f s N p.1 : R)) =
          ((∑ q ∈ (Finset.univ : Finset (Fin (N + 1))).filter (fun q ↦ f s * q.1 ≤ n),
            countWeighted f s N (n - f s * q.1) : ℕ) : R) := by
      rw [Nat.cast_sum]
      refine Finset.sum_bij
        (fun p hp ↦ ⟨p.2 / f s, by
          have hp2 : p.2 ≤ n := by
            have := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1; omega
          have := Nat.div_le_self p.2 (f s); omega⟩)
        (fun p hp ↦ by
          obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hp; have := Finset.mem_antidiagonal.mp hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Nat.mul_div_cancel' hd]; omega)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ by
          obtain ⟨h1, hd1⟩ := Finset.mem_filter.mp hp₁
          obtain ⟨h2, hd2⟩ := Finset.mem_filter.mp hp₂
          have := Finset.mem_antidiagonal.mp h1; have := Finset.mem_antidiagonal.mp h2
          have hq : p₁.2 / f s = p₂.2 / f s := congrArg Fin.val heq
          have hp2 : p₁.2 = p₂.2 := by
            rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hq]
          exact Prod.ext (by omega) hp2)
        (fun q hq ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          exact ⟨(n - f s * q.1, f s * q.1),
            Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), dvd_mul_right _ _⟩,
            Fin.ext (Nat.mul_div_cancel_left q.1 hfs)⟩)
        (fun p hp ↦ by
          obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hp; have := Finset.mem_antidiagonal.mp hm
          congr 2; dsimp only; rw [Nat.mul_div_cancel' hd]; omega)
    rw [hrewrite, hsum]; congr 1
    unfold countWeighted; rw [← Finset.card_sigma]
    refine Finset.card_bij (fun x _ ↦ Fin.snoc x.2 x.1)
      (fun x hx ↦ by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]; omega)
      (fun x₁ _ x₂ _ heq ↦ Sigma.ext
        (by simpa [Fin.snoc_last] using congrFun heq (Fin.last s))
        (heq_of_eq (funext fun k ↦ by simpa [Fin.snoc_castSucc] using congrFun heq k.castSucc)))
      (fun d hd ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        rw [Fin.sum_univ_castSucc] at hd; simp only [Fin.val_castSucc, Fin.val_last] at hd
        exact ⟨⟨d (Fin.last s), fun k ↦ d k.castSucc⟩,
          by simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
             exact ⟨by omega, by omega⟩,
          funext fun k ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) k⟩)

private def schurLengthCount (s n : ℕ) : ℕ :=
  ((schurOverpartitions n).filter (fun x ↦ (overpartitionParts x.1 x.2).length = s)).card

private lemma length_le_sum_of_pos (l : List ℕ) (hpos : ∀ a ∈ l, 1 ≤ a) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    have ha := hpos a (by simp); have ht := ih fun b hb ↦ hpos b (by simp [hb]); omega

private lemma schurCount_eq_sum_range_length (n : ℕ) :
    schurCount n = ∑ s ∈ Finset.range (n + 1), schurLengthCount s n := by
  rw [schurCount_def]
  have hpart : schurOverpartitions n =
      (Finset.range (n + 1)).biUnion
        (fun s ↦ (schurOverpartitions n).filter
          (fun x ↦ (overpartitionParts x.1 x.2).length = s)) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    refine ⟨fun hx ↦ ⟨(overpartitionParts x.1 x.2).length, ?_, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
    have hsum := sum_map_fst_overpartitionParts x.1 x.2
    have hlen := length_le_sum_of_pos ((overpartitionParts x.1 x.2).map Prod.fst) fun a ha ↦ by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha; exact pos_of_mem_overpartitionParts hy
    rw [List.length_map, hsum] at hlen; omega
  conv_lhs => rw [hpart]
  rw [Finset.card_biUnion]
  · rfl
  · intro s₁ _ s₂ _ hne
    exact Finset.disjoint_left.mpr fun x h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private lemma schurLengthCount_zero (n : ℕ) :
    schurLengthCount 0 n = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    have hfilt : (schurOverpartitions 0).filter
        (fun x ↦ (overpartitionParts x.1 x.2).length = 0) = schurOverpartitions 0 := by
      refine Finset.filter_true_of_mem fun x _ ↦ ?_
      have hsum := sum_map_fst_overpartitionParts x.1 x.2
      cases hL : overpartitionParts x.1 x.2 with
      | nil => rfl
      | cons a l =>
        have := pos_of_mem_overpartitionParts (by rw [hL]; simp : a ∈ overpartitionParts x.1 x.2)
        rw [hL] at hsum; simp at hsum; omega
    rw [schurLengthCount, hfilt, ← schurCount_def, schurCount_zero]; simp
  · simp only [hn, ↓reduceIte, schurLengthCount, Finset.card_eq_zero]
    rw [Finset.filter_eq_empty_iff]; intro x _ hlen
    have hsum := sum_map_fst_overpartitionParts x.1 x.2
    rw [List.eq_nil_of_length_eq_zero hlen] at hsum; simp at hsum; exact hn hsum.symm

private noncomputable def telescopingProd (R : Type*) [CommRing R] (s : ℕ) : R⟦X⟧ :=
  (∏ k ∈ Finset.range s, (1 + (X : R⟦X⟧) ^ (3 * k + 1)) * (1 + (X : R⟦X⟧) ^ (3 * k + 2))) *
    (∏ k ∈ Finset.range s, geomPow (R := R) (6 * (k + 1)))

private noncomputable def lengthSeries (R : Type*) [CommRing R] (m : ℕ) : R⟦X⟧ :=
  (∑ u : Fin (m + 1) → SchurResidue,
      (X : R⟦X⟧) ^ ((m + 1) * tailBonus (u (Fin.last m)) +
        ∑ k : Fin (m + 1), posWeight k.1 (u k))) *
    (∏ k ∈ Finset.range (m + 1), geomPow (R := R) (6 * (k + 1)))

private lemma sum_schurResidue_eq {R : Type*} [CommRing R] (f : SchurResidue → R⟦X⟧) :
    (∑ v : SchurResidue, f v) = f .barOne + f .barTwo + f .barThree + f .plainThree := by
  change (∑ v ∈ ({.barOne, .barTwo, .barThree, .plainThree} : Finset SchurResidue), f v) = _
  simp [add_assoc]

private lemma sum_posWeight_factor (R : Type*) [CommRing R] (k : ℕ) :
    (∑ v : SchurResidue, (X : R⟦X⟧) ^ posWeight k v) =
      (1 + (X : R⟦X⟧) ^ (3 * k + 1)) * (1 + (X : R⟦X⟧) ^ (3 * k + 2)) := by
  rw [sum_schurResidue_eq]; simp only [posWeight, rowShift, colShift]
  rw [show (k + 1) * 1 + k * 2 = 3 * k + 1 by omega,
    show (k + 1) * 2 + k * 1 = 3 * k + 2 by omega,
    show (k + 1) * 3 + k * 3 = (3 * k + 1) + (3 * k + 2) by omega,
    show (k + 1) * 0 + k * 0 = 0 by omega, pow_add, pow_zero]
  ring

private lemma sum_lastWeight_factor (R : Type*) [CommRing R] (m : ℕ) :
    (∑ v : SchurResidue, (X : R⟦X⟧) ^ ((m + 1) * tailBonus v + posWeight m v)) =
      (1 + (X : R⟦X⟧) ^ (3 * m + 1)) * (1 + (X : R⟦X⟧) ^ (3 * m + 2)) -
        (1 - (X : R⟦X⟧) ^ (6 * (m + 1))) := by
  rw [sum_schurResidue_eq]; simp only [posWeight, rowShift, colShift, tailBonus]
  rw [show (m + 1) * 0 + ((m + 1) * 1 + m * 2) = 3 * m + 1 by omega,
    show (m + 1) * 0 + ((m + 1) * 2 + m * 1) = 3 * m + 2 by omega,
    show (m + 1) * 0 + ((m + 1) * 3 + m * 3) = (3 * m + 1) + (3 * m + 2) by omega,
    show (m + 1) * 6 + ((m + 1) * 0 + m * 0) = 6 * (m + 1) by omega, pow_add]
  ring

private lemma lengthSeries_eq_sub (R : Type*) [CommRing R] (m : ℕ) :
    lengthSeries R m = telescopingProd R (m + 1) - telescopingProd R m := by
  unfold lengthSeries
  let snocEquiv : (Fin m → SchurResidue) × SchurResidue ≃ (Fin (m + 1) → SchurResidue) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun u ↦ (fun k ↦ u k.castSucc, u (Fin.last m))
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp)
      right_inv := fun _ ↦ funext fun k ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) k }
  have hu :
      (∑ u : Fin (m + 1) → SchurResidue,
          (X : R⟦X⟧) ^ ((m + 1) * tailBonus (u (Fin.last m)) +
            ∑ k : Fin (m + 1), posWeight k.1 (u k))) =
        (∏ k ∈ Finset.range m,
            (1 + (X : R⟦X⟧) ^ (3 * k + 1)) * (1 + (X : R⟦X⟧) ^ (3 * k + 2))) *
          ((1 + (X : R⟦X⟧) ^ (3 * m + 1)) * (1 + (X : R⟦X⟧) ^ (3 * m + 2)) -
            (1 - (X : R⟦X⟧) ^ (6 * (m + 1)))) := by
    rw [← Equiv.sum_comp snocEquiv]
    have hterm : ∀ p : (Fin m → SchurResidue) × SchurResidue,
        (X : R⟦X⟧) ^ ((m + 1) * tailBonus (snocEquiv p (Fin.last m)) +
            ∑ k : Fin (m + 1), posWeight k.1 (snocEquiv p k)) =
          ((X : R⟦X⟧) ^ (∑ k : Fin m, posWeight k.1 (p.1 k))) *
            (X : R⟦X⟧) ^ ((m + 1) * tailBonus p.2 + posWeight m p.2) := by
      intro ⟨u₀, v⟩
      rw [Fin.sum_univ_castSucc]
      simp only [snocEquiv, Equiv.coe_fn_mk, Fin.snoc_last, Fin.val_castSucc, Fin.snoc_castSucc,
        Fin.val_last]
      rw [← pow_add]; congr 1; omega
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]; dsimp only
    rw [← Finset.sum_mul_sum, sum_lastWeight_factor]; congr 1
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    rw [← Fintype.prod_sum (fun (i : Fin m) (v : SchurResidue) ↦ (X : R⟦X⟧) ^ posWeight i.1 v)]
    simp_rw [sum_posWeight_factor]
    exact Fin.prod_univ_eq_prod_range
      (fun k ↦ (1 + (X : R⟦X⟧) ^ (3 * k + 1)) * (1 + (X : R⟦X⟧) ^ (3 * k + 2))) m
  rw [hu, Finset.prod_range_succ (fun k ↦ geomPow (R := R) (6 * (k + 1))) m]
  set P := ∏ k ∈ Finset.range m,
    (1 + (X : R⟦X⟧) ^ (3 * k + 1)) * (1 + (X : R⟦X⟧) ^ (3 * k + 2))
  set Q := ∏ k ∈ Finset.range m, geomPow (R := R) (6 * (k + 1))
  set A := (1 + (X : R⟦X⟧) ^ (3 * m + 1)) * (1 + (X : R⟦X⟧) ^ (3 * m + 2))
  set B := (1 : R⟦X⟧) - X ^ (6 * (m + 1))
  set G := geomPow (R := R) (6 * (m + 1))
  have hBG : G * B = 1 := geomPow_mul_one_sub (by omega)
  rw [show P * (A - B) * (Q * G) = (P * A) * (Q * G) - P * Q * (G * B) by ring, hBG, mul_one]
  unfold telescopingProd; rw [Finset.prod_range_succ, Finset.prod_range_succ]

private lemma coeff_lengthSeries (R : Type*) [CommRing R] (m n : ℕ) :
    coeff n (lengthSeries R m) = (schurLengthCount (m + 1) n : R) := by
  let W : (Fin (m + 1) → SchurResidue) → ℕ := fun u ↦
    (m + 1) * tailBonus (u (Fin.last m)) + ∑ k : Fin (m + 1), posWeight k.1 (u k)
  unfold lengthSeries
  change coeff n ((∑ u : Fin (m + 1) → SchurResidue, (X : R⟦X⟧) ^ W u) * _) = _
  rw [Finset.sum_mul, map_sum]
  have hcoeff : ∀ u : Fin (m + 1) → SchurResidue,
      coeff n ((X : R⟦X⟧) ^ W u * ∏ k ∈ Finset.range (m + 1), geomPow (R := R) (6 * (k + 1))) =
        ((if W u ≤ n then countWeighted (fun k ↦ 6 * (k + 1)) (m + 1) n (n - W u) else 0 : ℕ) :
          R) := by
    intro u; rw [mul_comm, PowerSeries.coeff_mul_X_pow']
    by_cases hle : W u ≤ n
    · simp only [hle, ↓reduceIte]
      exact coeff_prod_geomPow _ _ n (fun k _ ↦ by omega) _ (by omega)
    · simp only [hle, ↓reduceIte, Nat.cast_zero]
  simp_rw [hcoeff]; rw [← Nat.cast_sum]; congr 1
  have hsumCard :
      (∑ u : Fin (m + 1) → SchurResidue,
          if W u ≤ n then countWeighted (fun k ↦ 6 * (k + 1)) (m + 1) n (n - W u) else 0) =
        ((Finset.univ : Finset ((Fin (m + 1) → SchurResidue) × (Fin (m + 1) → Fin (n + 1)))).filter
          (fun p ↦ W p.1 + ∑ k : Fin (m + 1), 6 * (k.1 + 1) * (p.2 k).1 = n)).card := by
    unfold countWeighted; rw [← Finset.sum_filter, ← Finset.card_sigma]
    refine Finset.card_bij (fun x _ ↦ (x.1, x.2))
      (fun x hx ↦ by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ heq ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; rfl)
      (fun ⟨u, d⟩ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact ⟨⟨u, d⟩, by
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by omega, by omega⟩, rfl⟩)
  rw [hsumCard, schurLengthCount]
  refine Finset.card_bij
    (fun p hp ↦
      have hsum : ((buildList p.1 (fun k ↦ (p.2 k).1)).map Prod.fst).sum = n := by
        simp only [buildList, List.map_ofFn, Function.comp_def, List.sum_ofFn, sum_buildVal]
        exact (Finset.mem_filter.mp hp).2
      ofSchurPartListEq (buildList p.1 (fun k ↦ (p.2 k).1))
        (isSchurPartList_buildList _ _) hsum)
    (fun _ _ ↦ by
      simp only [Finset.mem_filter, mem_schurOverpartitions, isSchurTypeOverpartition_iff]
      refine ⟨⟨isOverpartition_ofSchurPartListEq _ _ _, ?_⟩, ?_⟩
      · rw [overpartitionParts_ofSchurPartListEq]; exact isSchurPartList_buildList _ _
      · rw [overpartitionParts_ofSchurPartListEq, buildList, List.length_ofFn])
    (fun _ _ _ _ heq ↦ by
      have hL := congrArg (fun x : Nat.Partition n × Finset ℕ ↦ overpartitionParts x.1 x.2) heq
      dsimp only at hL
      rw [overpartitionParts_ofSchurPartListEq, overpartitionParts_ofSchurPartListEq] at hL
      obtain ⟨hu, hd⟩ := buildList_injective hL
      exact Prod.ext hu (funext fun k ↦ Fin.ext (congrFun hd k)))
    (fun x hx ↦ by
      simp only [Finset.mem_filter, mem_schurOverpartitions, isSchurTypeOverpartition_iff] at hx
      obtain ⟨⟨hov, hL⟩, hlen⟩ := hx
      obtain ⟨u, dNat, hbuild⟩ := exists_params_of_isSchurPartList _ hlen hL
      have hsum : W u + ∑ k : Fin (m + 1), 6 * (k.1 + 1) * dNat k = n := by
        have hs := sum_map_fst_overpartitionParts x.1 x.2
        rw [← hbuild, buildList, List.map_ofFn, List.sum_ofFn] at hs
        simpa only [Function.comp_def, sum_buildVal, W] using hs
      let d : Fin (m + 1) → Fin (n + 1) := fun k ↦ ⟨dNat k, by
        have hle := Finset.single_le_sum (f := fun j : Fin (m + 1) ↦ 6 * (j.1 + 1) * dNat j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
        have hmul := Nat.le_mul_of_pos_left (dNat k) (show 0 < 6 * (k.1 + 1) by omega)
        omega⟩
      refine ⟨(u, d), by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hsum, ?_⟩
      have h_eq : ∀ y : Nat.Partition n × Finset ℕ, Nat.Partition.IsOverpartition y.1 y.2 →
          overpartitionParts y.1 y.2 = overpartitionParts x.1 x.2 → y = x :=
        fun ⟨_, _⟩ hy h ↦ overpartitionParts_injective hy hov h
      exact h_eq _ (isOverpartition_ofSchurPartListEq _ _ _)
        ((overpartitionParts_ofSchurPartListEq _ _ _).trans hbuild))

private lemma coeff_schurSeries_eq_coeff_telescopingProd (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (schurSeries R) = coeff n (telescopingProd R n) := by
  rw [coeff_schurSeries, schurCount_eq_sum_range_length, Nat.cast_sum, Finset.sum_range_succ',
    schurLengthCount_zero]
  have h0 : ((if n = 0 then 1 else 0 : ℕ) : R) = coeff n (telescopingProd R 0) := by
    simp only [telescopingProd, Finset.range_zero, Finset.prod_empty, mul_one,
      PowerSeries.coeff_one]
    split_ifs <;> simp
  have hsum : (∑ m ∈ Finset.range n, (schurLengthCount (m + 1) n : R)) =
      coeff n (telescopingProd R n) - coeff n (telescopingProd R 0) := by
    simp_rw [← coeff_lengthSeries R, lengthSeries_eq_sub, map_sub]
    exact Finset.sum_range_sub (fun k ↦ coeff n (telescopingProd R k)) n
  rw [h0, hsum]; ring

private lemma X_pow_dvd_telescopingProd_sub (R : Type*) [CommRing R] {m n : ℕ} (hmn : m ≤ n) :
    (X : R⟦X⟧) ^ (m + 1) ∣ telescopingProd R n - telescopingProd R m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    have hstep : (X : R⟦X⟧) ^ (m + 1) ∣ telescopingProd R (k + 1) - telescopingProd R k := by
      have hfactor : telescopingProd R (k + 1) - telescopingProd R k =
          telescopingProd R k *
            ((1 + (X : R⟦X⟧) ^ (3 * k + 1)) * (1 + (X : R⟦X⟧) ^ (3 * k + 2)) *
              geomPow (R := R) (6 * (k + 1)) - 1) := by
        unfold telescopingProd; rw [Finset.prod_range_succ, Finset.prod_range_succ]; ring
      rw [hfactor]; refine dvd_mul_of_dvd_right ?_ _
      set a : R⟦X⟧ := 1 + X ^ (3 * k + 1)
      set b : R⟦X⟧ := 1 + X ^ (3 * k + 2)
      set c : R⟦X⟧ := geomPow (R := R) (6 * (k + 1))
      have ha : (X : R⟦X⟧) ^ (m + 1) ∣ a - 1 := by
        rw [show a - 1 = X ^ (3 * k + 1) by simp [a]]; exact pow_dvd_pow X (by omega)
      have hb : (X : R⟦X⟧) ^ (m + 1) ∣ b - 1 := by
        rw [show b - 1 = X ^ (3 * k + 2) by simp [b]]; exact pow_dvd_pow X (by omega)
      have hc : (X : R⟦X⟧) ^ (m + 1) ∣ c - 1 := X_pow_dvd_geomPow_sub_one (by omega)
      rw [show a * b * c - 1 = (a - 1) * (b * c) + (b - 1) * c + (c - 1) by ring]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)) hc
    rw [show telescopingProd R (k + 1) - telescopingProd R m =
        (telescopingProd R (k + 1) - telescopingProd R k) +
          (telescopingProd R k - telescopingProd R m) by ring]
    exact dvd_add hstep ih

private lemma X_pow_dvd_schurSeries_sub_telescopingProd (R : Type*) [CommRing R] (n : ℕ) :
    (X : R⟦X⟧) ^ (n + 1) ∣ schurSeries R - telescopingProd R n := by
  rw [PowerSeries.X_pow_dvd_iff]; intro m hm
  rw [map_sub, coeff_schurSeries_eq_coeff_telescopingProd R m, sub_eq_zero]
  have h0 := PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_telescopingProd_sub R (Nat.le_of_lt_succ hm))
    m (Nat.lt_succ_self m)
  rw [map_sub, sub_eq_zero] at h0; exact h0.symm

/-! ### 5. Infinite Product and Eta-Quotient Generating Functions -/

private lemma dvd_one_add_X_pow_lin {R : Type*} [CommRing R] {c : ℕ} (hc : c ≠ 0) (b : ℕ) :
    ∀ d, ∃ B, ∀ i, B ≤ i → (X : R⟦X⟧) ^ (d + 1) ∣ (1 + (X : R⟦X⟧) ^ (c * i + b)) - 1 :=
  fun d ↦ ⟨d + 1, fun i hi ↦ by
    have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hc)
    rw [add_sub_cancel_left]; exact pow_dvd_pow X (by omega)⟩

private lemma dvd_one_sub_X_pow_lin {R : Type*} [CommRing R] {c : ℕ} (hc : c ≠ 0) (b : ℕ) :
    ∀ d, ∃ B, ∀ i, B ≤ i → (X : R⟦X⟧) ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ (c * i + b)) - 1 :=
  fun d ↦ ⟨d + 1, fun i hi ↦ by
    have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hc)
    rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow X (by omega))⟩

private lemma coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {n : ℕ}
    (h : (X : R⟦X⟧) ^ (n + 1) ∣ f - g) : coeff n f = coeff n g := by
  have h0 := PowerSeries.X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h0

private lemma tprod_one_sub_congr {R : Type*} [CommRing R] [TopologicalSpace R]
    {f g : ℕ → ℕ} (h : ∀ k, f k = g k) :
    (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ f k)) = ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ g k) := by
  congr 1; funext k; rw [h k]

private lemma X_pow_dvd_tprod_sub_prod_range {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {g : ℕ → R⟦X⟧} (hg : ∀ d, ∃ B, ∀ i, B ≤ i → (X : R⟦X⟧) ^ (d + 1) ∣ g i - 1)
    (d N : ℕ) (hN : ∀ i, N ≤ i → (X : R⟦X⟧) ^ (d + 1) ∣ g i - 1) :
    (X : R⟦X⟧) ^ (d + 1) ∣ (∏' i : ℕ, g i) - ∏ i ∈ Finset.range N, g i := by
  choose B hB using hg
  have hp := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun n ↦ Finset.range (B n)) fun n i hi ↦
      hB n i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  rw [PowerSeries.X_pow_dvd_iff]; intro k hk
  rw [map_sub, hp.tprod_eq, PowerSeries.coeff_mk, sub_eq_zero]
  refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (le_max_left (B k) N)) fun i hi ↦
      hB k i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))).symm.trans
    (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (le_max_right (B k) N)) fun i hi ↦
        (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ (Nat.le_of_lt_succ hk))).trans
          (hN i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))))

private lemma schurSeries_mul_tprod_six_eq {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    schurSeries R * (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * (k + 1)))) =
      (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (3 * k + 1))) *
        (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (3 * k + 2))) := by
  ext n
  set S := schurSeries R
  set Pn := telescopingProd R n
  set A := ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * (k + 1)))
  set B := ∏ k ∈ Finset.range n, (1 - (X : R⟦X⟧) ^ (6 * (k + 1)))
  set A1 := ∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (3 * k + 1))
  set A2 := ∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (3 * k + 2))
  set B1 := ∏ k ∈ Finset.range n, (1 + (X : R⟦X⟧) ^ (3 * k + 1))
  set B2 := ∏ k ∈ Finset.range n, (1 + (X : R⟦X⟧) ^ (3 * k + 2))
  have h1 : (X : R⟦X⟧) ^ (n + 1) ∣ A - B :=
    X_pow_dvd_tprod_sub_prod_range
      (by simpa only [mul_add, mul_one] using dvd_one_sub_X_pow_lin (R := R) (NeZero.ne 6) 6)
      n n fun i hi ↦ by rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow X (by omega))
  have h2 : (X : R⟦X⟧) ^ (n + 1) ∣ A1 - B1 :=
    X_pow_dvd_tprod_sub_prod_range (dvd_one_add_X_pow_lin (NeZero.ne 3) 1) n n fun i hi ↦ by
      rw [add_sub_cancel_left]; exact pow_dvd_pow X (by omega)
  have h3 : (X : R⟦X⟧) ^ (n + 1) ∣ A2 - B2 :=
    X_pow_dvd_tprod_sub_prod_range (dvd_one_add_X_pow_lin (NeZero.ne 3) 2) n n fun i hi ↦ by
      rw [add_sub_cancel_left]; exact pow_dvd_pow X (by omega)
  have h4 : (X : R⟦X⟧) ^ (n + 1) ∣ S - Pn := X_pow_dvd_schurSeries_sub_telescopingProd R n
  have hcancel : Pn * B = B1 * B2 := by
    have hQB : (∏ k ∈ Finset.range n, geomPow (R := R) (6 * (k + 1))) * B = 1 := by
      simp only [B, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun k _ ↦ geomPow_mul_one_sub (by omega)
    simp only [Pn, B1, B2, telescopingProd]
    rw [mul_assoc, hQB, mul_one, Finset.prod_mul_distrib]
  have hL : (X : R⟦X⟧) ^ (n + 1) ∣ S * A - Pn * B := by
    rw [show S * A - Pn * B = (S - Pn) * A + Pn * (A - B) by ring]
    exact dvd_add (dvd_mul_of_dvd_left h4 _) (dvd_mul_of_dvd_right h1 _)
  have hR : (X : R⟦X⟧) ^ (n + 1) ∣ A1 * A2 - B1 * B2 := by
    rw [show A1 * A2 - B1 * B2 = (A1 - B1) * A2 + B1 * (A2 - B2) by ring]
    exact dvd_add (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_right h3 _)
  rw [coeff_eq_of_X_pow_dvd_sub hL, coeff_eq_of_X_pow_dvd_sub hR, hcancel]

private lemma isUnit_tprod_one_sub_six_add {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {r : ℕ} (hr : 0 < r) :
    IsUnit (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * k + r))) := by
  have heq : (fun k : ℕ ↦ 1 - (X : R⟦X⟧) ^ (6 * k + r)) =
      (fun k : ℕ ↦ 1 - (X : R⟦X⟧) ^ r * ((X : R⟦X⟧) ^ 6) ^ k) := by
    funext k; rw [← pow_mul, ← pow_add, add_comm]
  rw [heq]
  exact PowerSeries.isUnit_tprod_one_sub_mul_pow (by simp [Nat.ne_of_gt hr]) (by simp)

private lemma tprod_one_add_mul_one_sub {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {c b : ℕ} (hc : c ≠ 0) :
    (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (c * k + b))) * (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (c * k + b))) =
      ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (2 * c * k + 2 * b)) := by
  rw [PowerSeries.tprod_mul_tprod (dvd_one_add_X_pow_lin hc b) (dvd_one_sub_X_pow_lin hc b)]
  congr 1; funext k
  rw [show 2 * c * k + 2 * b = (c * k + b) + (c * k + b) by ring, pow_add]; ring

private lemma tprod_split_two_sub {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {c b : ℕ} (hc : c ≠ 0) :
    (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (c * k + b))) =
      (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (2 * c * k + b))) *
        (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (2 * c * k + (c + b)))) := by
  have h := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 2)
    (dvd_one_sub_X_pow_lin hc b)
  rw [Finset.prod_range_succ, Finset.prod_range_one] at h
  exact h.trans (congrArg₂ (· * ·) (tprod_one_sub_congr fun k ↦ by ring)
    (tprod_one_sub_congr fun k ↦ by ring))

private lemma eq_mul_ringInverse {R : Type*} [CommRing R] {a b c : R⟦X⟧}
    (hb : IsUnit b) (h : a * b = c) : a = c * Ring.inverse b := by
  calc a = a * (b * Ring.inverse b) := by rw [Ring.mul_inverse_cancel b hb, mul_one]
    _ = (a * b) * Ring.inverse b := (mul_assoc _ _ _).symm
    _ = c * Ring.inverse b := by rw [h]

/-- Infinite product identity
$$\Big(\sum_{n=0}^{\infty} S(n)\, X^n\Big) (X; X^6)_\infty (X^5; X^6)_\infty (X^6; X^6)_\infty = 1$$
in `R⟦X⟧`. -/
theorem schurSeries_mul_tprod_eq_one {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    schurSeries R * (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * k + 1))) *
        (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * k + 5))) *
        (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * (k + 1)))) = 1 := by
  set S := schurSeries R
  set A1 := ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * k + 1))
  set A2 := ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * k + 2))
  set A4 := ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * k + 4))
  set A5 := ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * k + 5))
  set A6 := ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * (k + 1)))
  set P1 := ∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (3 * k + 1))
  set P2 := ∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (3 * k + 2))
  set M1 := ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (3 * k + 1))
  set M2 := ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (3 * k + 2))
  have hmain : S * A6 = P1 * P2 := schurSeries_mul_tprod_six_eq
  have hsq1 : P1 * M1 = A2 := tprod_one_add_mul_one_sub (NeZero.ne 3)
  have hsq2 : P2 * M2 = A4 := tprod_one_add_mul_one_sub (NeZero.ne 3)
  have hsp1 : M1 = A1 * A4 := tprod_split_two_sub (NeZero.ne 3)
  have hsp2 : M2 = A2 * A5 := tprod_split_two_sub (NeZero.ne 3)
  have hu : IsUnit (A2 * A4) :=
    (isUnit_tprod_one_sub_six_add (by omega)).mul (isUnit_tprod_one_sub_six_add (by omega))
  refine hu.mul_right_cancel ?_; rw [one_mul]
  calc S * A1 * A5 * A6 * (A2 * A4) = (S * A6) * (A1 * A4) * (A2 * A5) := by ring
    _ = (P1 * M1) * (P2 * M2) := by rw [hmain, ← hsp1, ← hsp2]; ring
    _ = A2 * A4 := by rw [hsq1, hsq2]

/-- Infinite $q$-Pochhammer product generating function
$$\sum_{n=0}^{\infty} S(n)\, X^n = \frac{1}{(X; X^6)_\infty (X^5; X^6)_\infty (X^6; X^6)_\infty}$$
in `R⟦X⟧`. -/
theorem schurSeries_eq_tprod_inv {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    schurSeries R =
      Ring.inverse
        ((∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * k + 1))) *
          (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * k + 5))) *
          (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * (k + 1))))) := by
  have hmul : schurSeries R *
      ((∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * k + 1))) *
        (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * k + 5))) *
        (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * (k + 1))))) = 1 := by
    simpa only [mul_assoc] using schurSeries_mul_tprod_eq_one (R := R)
  simpa only [one_mul] using eq_mul_ringInverse (.of_mul_eq_one_right _ hmul) hmul

private lemma schurSeries_mul_eta_denom_top {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    schurSeries R * pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) := by
  set S := schurSeries R
  set A1 := ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * k + 1))
  set A2 := ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * k + 2))
  set A3 := ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * k + 3))
  set A4 := ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * k + 4))
  set A5 := ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * k + 5))
  set A6 := ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * (k + 1)))
  have hf1 : pentagonalSeries R = A1 * A2 * A3 * A4 * A5 * A6 := by
    have h := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 6)
      (g := fun i : ℕ ↦ 1 - (X : R⟦X⟧) ^ (i + 1))
      (by simpa only [one_mul] using dvd_one_sub_X_pow_lin (R := R) one_ne_zero 1)
    rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow] at h
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h
    have hc (r : ℕ) : (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * k + r + 1))) =
        ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * k + (r + 1))) := tprod_one_sub_congr fun k ↦ by omega
    rw [hc 0, hc 1, hc 2, hc 3, hc 4,
      tprod_one_sub_congr (f := fun k ↦ 6 * k + 5 + 1) (g := fun k ↦ 6 * (k + 1))
        (fun k ↦ by omega)] at h
    exact h
  have hf2 : expand 2 (NeZero.ne 2) (pentagonalSeries R) = A2 * A4 * A6 := by
    have h := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 3)
      (g := fun i : ℕ ↦ 1 - (X : R⟦X⟧) ^ (2 * (i + 1)))
      (by simpa only [mul_add, mul_one] using dvd_one_sub_X_pow_lin (R := R) (NeZero.ne 2) 2)
    rw [PowerSeries.expand_pentagonalSeries_eq_tprod, h]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (tprod_one_sub_congr fun k ↦ by omega)
      (tprod_one_sub_congr fun k ↦ by omega)) (tprod_one_sub_congr fun k ↦ by omega)
  have hf3 : expand 3 (NeZero.ne 3) (pentagonalSeries R) = A3 * A6 := by
    rw [PowerSeries.expand_pentagonalSeries_eq_tprod,
      tprod_one_sub_congr (f := fun k ↦ 3 * (k + 1)) (g := fun k ↦ 3 * k + 3) (fun k ↦ by omega),
      tprod_split_two_sub (NeZero.ne 3)]
    exact congrArg₂ (· * ·) rfl (tprod_one_sub_congr fun k ↦ by omega)
  have hf6 : expand 6 (NeZero.ne 6) (pentagonalSeries R) = A6 :=
    PowerSeries.expand_pentagonalSeries_eq_tprod (NeZero.ne 6)
  have hmain : S * A1 * A5 * A6 = 1 := schurSeries_mul_tprod_eq_one (R := R)
  rw [hf2, hf3, hf6, hf1]
  calc S * (A1 * A2 * A3 * A4 * A5 * A6) * A6 ^ 2
      = (S * A1 * A5 * A6) * (A2 * A4 * A6) * (A3 * A6) := by ring
    _ = (A2 * A4 * A6) * (A3 * A6) := by rw [hmain, one_mul]

private lemma map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (pentagonalSeries R) = pentagonalSeries S := by
  ext n; rw [PowerSeries.coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal,
      PowerSeries.coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero R hn,
      PowerSeries.coeff_pentagonalSeries_eq_zero S hn, map_zero]

private lemma map_expand_eq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ}
    (hm : m ≠ 0) (p : R⟦X⟧) :
    PowerSeries.map f (expand m hm p) = expand m hm (PowerSeries.map f p) := by
  ext n; rw [PowerSeries.coeff_map]
  by_cases hd : m ∣ n
  · obtain ⟨k, rfl⟩ := hd
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_map]
  · rw [PowerSeries.coeff_expand_of_not_dvd m hm p hd,
      PowerSeries.coeff_expand_of_not_dvd m hm _ hd, map_zero]

/-- Cleared-denominator eta-quotient identity
$$\Big(\sum_{n=0}^{\infty} S(n)\, X^n\Big) f_1 f_6^2 = f_2 f_3$$
over any commutative ring `R`. -/
theorem schurSeries_mul_eta_denom {R : Type*} [CommRing R] :
    schurSeries R * pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) := by
  have hZ := congrArg (PowerSeries.map (Int.castRingHom R)) (schurSeries_mul_eta_denom_top (R := ℤ))
  simpa only [map_mul, map_pow, map_schurSeries, map_pentagonalSeries, map_expand_eq] using hZ

/-- Eta-quotient generating function identity
$$\sum_{n=0}^{\infty} S(n)\, X^n = \frac{f_2 f_3}{f_1 f_6^2}$$
over any commutative ring `R`. -/
theorem schurSeries_eq_eta_quotient {R : Type*} [CommRing R] :
    schurSeries R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        Ring.inverse (pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2) :=
  eq_mul_ringInverse
    ((PowerSeries.isUnit_pentagonalSeries R).mul
      ((PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 6)).pow 2))
    (by rw [← mul_assoc]; exact schurSeries_mul_eta_denom)

/-! ### 6. Small-Value Non-Vacuity Checks -/

private lemma schurCount_small_rec {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7) :
    (schurCount n : ℤ) =
      (schurCount (n - 1) : ℤ) + if 5 ≤ n then (schurCount (n - 5) : ℤ) else 0 := by
  have htr (r N : ℕ) (hN : ∀ i, N ≤ i → 8 ≤ 6 * i + r) :
      (X : ℤ⟦X⟧) ^ 8 ∣ (∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * k + r))) -
        ∏ k ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (6 * k + r)) :=
    X_pow_dvd_tprod_sub_prod_range (dvd_one_sub_X_pow_lin (NeZero.ne 6) r) 7 N fun i hi ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow X (hN i hi))
  set P1 : ℤ⟦X⟧ := ∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * k + 1))
  set P5 : ℤ⟦X⟧ := ∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * k + 5))
  set P6 : ℤ⟦X⟧ := ∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * (k + 1)))
  set Q1 : ℤ⟦X⟧ := (1 - X) * (1 - X ^ 7)
  set Q5 : ℤ⟦X⟧ := 1 - X ^ 5
  set Q6 : ℤ⟦X⟧ := 1 - X ^ 6
  set T : ℤ⟦X⟧ := 1 - X - X ^ 5
  have h1 : (X : ℤ⟦X⟧) ^ 8 ∣ P1 - Q1 := by
    simpa only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_zero, zero_add,
      pow_one, mul_one, P1, Q1] using htr 1 2 fun i hi ↦ by omega
  have h5 : (X : ℤ⟦X⟧) ^ 8 ∣ P5 - Q5 := by
    simpa only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_zero, zero_add,
      P5, Q5] using htr 5 1 fun i hi ↦ by omega
  have h6 : (X : ℤ⟦X⟧) ^ 8 ∣ P6 - Q6 := by
    rw [show P6 = ∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * k + 6)) from
      tprod_one_sub_congr fun k ↦ by omega]
    simpa only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_zero, zero_add,
      Q6] using htr 6 1 fun i hi ↦ by omega
  have hpoly : (X : ℤ⟦X⟧) ^ 8 ∣ Q1 * Q5 * Q6 - T :=
    ⟨1 + X ^ 3 - X ^ 6 - X ^ 10 + X ^ 11, by simp only [Q1, Q5, Q6, T]; ring⟩
  have hprod : (X : ℤ⟦X⟧) ^ 8 ∣ P1 * P5 * P6 - T := by
    rw [show P1 * P5 * P6 - T = (P1 - Q1) * (P5 * P6) + Q1 * ((P5 - Q5) * P6) +
        Q1 * Q5 * (P6 - Q6) + (Q1 * Q5 * Q6 - T) by ring]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left h1 _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h5 _) _)) (dvd_mul_of_dvd_right h6 _)) hpoly
  have hS : (X : ℤ⟦X⟧) ^ 8 ∣ (1 : ℤ⟦X⟧) - schurSeries ℤ * T := by
    have hmain : schurSeries ℤ * (P1 * P5 * P6) = 1 := by
      simpa only [mul_assoc] using schurSeries_mul_tprod_eq_one (R := ℤ)
    rw [← hmain, ← mul_sub]; exact dvd_mul_of_dvd_right hprod _
  have h0 := PowerSeries.X_pow_dvd_iff.mp hS n (by omega)
  simp only [map_sub, PowerSeries.coeff_one, show n ≠ 0 by omega, ite_false, zero_sub,
    neg_eq_zero] at h0
  have hexp : coeff n (schurSeries ℤ * T) =
      (schurCount n : ℤ) - (schurCount (n - 1) : ℤ) -
        if 5 ≤ n then (schurCount (n - 5) : ℤ) else 0 := by
    simp only [T, mul_sub, mul_one, map_sub, coeff_schurSeries, PowerSeries.coeff_mul_X_pow']
    rw [show (X : ℤ⟦X⟧) = X ^ 1 by simp, PowerSeries.coeff_mul_X_pow',
      show (if 1 ≤ n then coeff (n - 1) (schurSeries ℤ) else 0) = (schurCount (n - 1) : ℤ) by
        simp only [hn1, ↓reduceIte, coeff_schurSeries]]
  rw [hexp] at h0; omega

/-- $S(1) = 1$, witnessed by the Schur-type overpartition $(\overline{1})$. -/
theorem schurCount_one : schurCount 1 = 1 := by
  have h := schurCount_small_rec (n := 1) (by omega) (by omega)
  simp only [Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte, schurCount_zero] at h; omega

/-- $S(5) = 2$, witnessed by $(\overline{4}, \overline{1})$ and $(3, \overline{2})$. -/
theorem schurCount_five : schurCount 5 = 2 := by
  have h1 := schurCount_one
  have h2 := schurCount_small_rec (n := 2) (by omega) (by omega)
  have h3 := schurCount_small_rec (n := 3) (by omega) (by omega)
  have h4 := schurCount_small_rec (n := 4) (by omega) (by omega)
  have h5 := schurCount_small_rec (n := 5) (by omega) (by omega)
  simp only [Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte, le_refl, schurCount_zero, h1]
    at h2 h3 h4 h5
  omega

/-- $S(6) = 3$, witnessed by $(6)$, $(\overline{4}, \overline{2})$, and
$(\overline{5}, \overline{1})$. -/
theorem schurCount_six : schurCount 6 = 3 := by
  have h1 := schurCount_one; have h5 := schurCount_five
  have h6 := schurCount_small_rec (n := 6) (by omega) (by omega)
  simp only [Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte, h1, h5] at h6; omega

/-- $S(7) = 4$, witnessed by $(\overline{7})$, $(\overline{5}, \overline{2})$,
$(\overline{6}, \overline{1})$, and $(3, 3, \overline{1})$. -/
theorem schurCount_seven : schurCount 7 = 4 := by
  have h1 := schurCount_one; have h6 := schurCount_six
  have h2 := schurCount_small_rec (n := 2) (by omega) (by omega)
  have h7 := schurCount_small_rec (n := 7) (by omega) (by omega)
  simp only [Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte, h1, h6] at h2 h7; omega

end Papers.arxiv_2308_06425
