module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natasha Rozhkovskaya, "Lattice aggregations of boxes and symmetric functions", arXiv:2312.03168
(v1), https://arxiv.org/abs/2312.03168. Original paper copyright (c) 2023 Natasha Rozhkovskaya,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.PNat.Interval
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.GroupAction.DomAct.Basic
public import Papers.arxiv_2312_03168.BoxAggregation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases

/-!
# Lattice Aggregations of Partitions

This file formalizes lattice aggregations of boxes up to $90$-degree principal-axis rotations,
modeled as non-increasing positive integer partitions of fixed length $l$.

## Main declarations

* `Papers.arxiv_2312_03168.LengthPartition`: positive integer partitions $\lambda = (\lambda_1 \ge
  \dots \ge
  \lambda_l > 0)$ of fixed length $l$, linked to Mathlib's `Nat.Partition` via
  `Papers.arxiv_2312_03168.lengthPartitionEquivSigmaNatPartition`.
* `Papers.arxiv_2312_03168.boxToLengthPartition`, `Papers.arxiv_2312_03168.partitionOrbit`:
  sorting a box into
  non-increasing order and its $S_l$-rotation orbit $[\lambda]$, together with transposition
  generation `Papers.arxiv_2312_03168.boxToLengthPartition_eq_iff_reflTransGen_swap` and
  orbit-quotient
  bijection `Papers.arxiv_2312_03168.quotientPermEquivLengthPartition`.
* `Papers.arxiv_2312_03168.PartitionAggregatesTo`, `Papers.arxiv_2312_03168.overlapFinset`,
  `Papers.arxiv_2312_03168.overlapAttachment`, `Papers.arxiv_2312_03168.overlapAbsorption`,
  `Papers.arxiv_2312_03168.PartitionAggregatesToComb`,
  `Papers.arxiv_2312_03168.partitionAggregatesTo_iff_comb`:
  rotated-box and combinatorial overlap definitions of $[\lambda] + [\mu] \to [\nu]$ and their
  equivalence.
* `Papers.arxiv_2312_03168.partitionTotalAttachments`,
  `Papers.arxiv_2312_03168.partitionAttachmentCount`,
  `Papers.arxiv_2312_03168.partitionProb`, `Papers.arxiv_2312_03168.partitionSupport`,
  `Papers.arxiv_2312_03168.partitionProb_eq_sum_perm`: transitional probability distribution
  $P^\nu_{\lambda,\mu}$, representative independence, and orbit-stabilizer permutation sum formula.
* `Papers.arxiv_2312_03168.hasSum_partitionProb`, `Papers.arxiv_2312_03168.tsum_partitionProb`,
  `Papers.arxiv_2312_03168.partitionProb_comm`,
  `Papers.arxiv_2312_03168.partitionProb_eq_zero_of_head_not_mem`:
  normalization, symmetry, and largest-part range bound for $P^\nu_{\lambda,\mu}$.
* `Papers.arxiv_2312_03168.partitionProb_table_four`,
  `Papers.arxiv_2312_03168.partitionProb_table_five`,
  `Papers.arxiv_2312_03168.partitionProb_table_six`,
  `Papers.arxiv_2312_03168.partitionProb_table_seven`:
  exact probability distributions for $[3, 1] + [2, 1]$, $[4, 2] + [3, 1]$, $[4, 2] + [4, 1]$, and
  $[3, 1, 1] + [3, 1, 1]$.

## Source correspondence

* Section 6.1 (Definitions 6.1–6.4, Example 6.1):
  `LengthPartition`, `boxToLengthPartition`, `partitionOrbit`, `partitionOrbit_three_one_one`,
  `partitionOrbit_const`, `PartitionAggregatesTo`, `overlapFinset`, `PartitionAggregatesToComb`,
  `partitionAggregatesTo_iff_comb`.
* Section 6.2 (Example 6.2, Tables 4–7): `partitionProb`, `partitionProb_eq_sum_perm`,
  `partitionProb_table_four`, `partitionProb_table_five`, `partitionProb_table_six`,
  `partitionProb_table_seven`.
* Section 6.3 (Proposition 6.1): `hasSum_partitionProb`, `tsum_partitionProb`, `partitionProb_comm`,
  `partitionProb_eq_zero_of_head_not_mem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_03168

/-! ### Fixed-length partitions, `Nat.Partition` bridge, and rotation orbits -/

/-- A positive integer partition $\lambda = (\lambda_1 \ge \dots \ge \lambda_l > 0)$ of fixed
length $l$. -/
@[ext]
structure LengthPartition (l : ℕ) where
  /-- Side lengths arranged in non-increasing order. -/
  parts : Fin l → ℕ+
  /-- Non-increasing order condition $\lambda_i \ge \lambda_j$ for $i \le j$. -/
  antitone : Antitone parts
  deriving DecidableEq

/-- The sum $|\lambda| = \lambda_1 + \dots + \lambda_l$ of the parts of a partition of length
$l$. -/
def LengthPartition.weight {l : ℕ} (lam : LengthPartition l) : ℕ :=
  ∑ i, (lam.parts i : ℕ)

theorem LengthPartition.weight_def {l : ℕ} (lam : LengthPartition l) :
    lam.weight = ∑ i, (lam.parts i : ℕ) := by rfl

/-- The unit partition $(1, \dots, 1)$ of length $l$. -/
def unitLengthPartition (l : ℕ) : LengthPartition l where
  parts := unitBox l
  antitone _ _ _ := by simp

@[simp, grind =]
theorem unitLengthPartition_parts (l : ℕ) : (unitLengthPartition l).parts = unitBox l := by rfl

@[simp, grind =]
theorem unitLengthPartition_parts_apply {l : ℕ} (i : Fin l) :
    (unitLengthPartition l).parts i = 1 := by simp

instance {l : ℕ} : Inhabited (LengthPartition l) := ⟨unitLengthPartition l⟩

instance {l : ℕ} : Countable (LengthPartition l) :=
  Function.Injective.countable (f := LengthPartition.parts) fun _ _ ↦ LengthPartition.ext

private theorem sigma_partition_ext {m n : ℕ} {p₁ : m.Partition} {p₂ : n.Partition}
    (h : p₁.parts = p₂.parts) : (⟨m, p₁⟩ : Σ k : ℕ, k.Partition) = ⟨n, p₂⟩ := by
  have hmn : m = n := by rw [← p₁.parts_sum, ← p₂.parts_sum, h]
  subst hmn
  exact congr_arg (Sigma.mk m) (Nat.Partition.ext h)

/-- Equivalence between `LengthPartition l` and Mathlib's `Nat.Partition` restricted to partitions
with exactly $l$ parts. -/
def lengthPartitionEquivSigmaNatPartition (l : ℕ) :
    LengthPartition l ≃ {p : Σ n : ℕ, n.Partition // p.2.parts.card = l} where
  toFun lam :=
    ⟨⟨lam.weight,
      { parts := ↑(List.ofFn fun i : Fin l ↦ (lam.parts i : ℕ))
        parts_pos := fun hk ↦ by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hk); exact (lam.parts i).pos
        parts_sum := by rw [Multiset.sum_coe, List.sum_ofFn, LengthPartition.weight_def] }⟩,
      by simp⟩
  invFun p :=
    let L := (p.1.2.parts.sort (· ≤ ·)).reverse
    have hL : L.length = l := by simp [L, p.2]
    { parts := fun i ↦ ⟨L[i.1]'(i.2.trans_eq hL.symm), by
        have hmem : L[i.1]'(i.2.trans_eq hL.symm) ∈ L := List.getElem_mem _
        rw [List.mem_reverse, Multiset.mem_sort] at hmem
        exact p.1.2.parts_pos hmem⟩
      antitone := fun i j hij ↦ by
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · have hpw : L.Pairwise (fun a b ↦ b ≤ a) :=
            List.pairwise_reverse.mpr (Multiset.pairwise_sort p.1.2.parts (· ≤ ·))
          exact show L[j.1]'(j.2.trans_eq hL.symm) ≤ L[i.1]'(i.2.trans_eq hL.symm) from
            List.pairwise_iff_getElem.mp hpw i.1 j.1 (i.2.trans_eq hL.symm)
              (j.2.trans_eq hL.symm) hlt }
  left_inv lam := by
    ext i; rw [← PNat.coe_inj]
    let L₁ : List ℕ := List.ofFn fun j : Fin l ↦ (lam.parts j : ℕ)
    let L₂ : List ℕ := ((↑L₁ : Multiset ℕ).sort (· ≤ ·)).reverse
    have hperm : L₂.Perm L₁ := by rw [← Multiset.coe_eq_coe, Multiset.coe_reverse, Multiset.sort_eq]
    have hpw₂ : L₂.Pairwise (fun a b : ℕ ↦ b ≤ a) :=
      List.pairwise_reverse.mpr (Multiset.pairwise_sort _ (· ≤ ·))
    have hpw₁ : L₁.Pairwise (fun a b : ℕ ↦ b ≤ a) :=
      List.pairwise_ofFn.mpr fun a b hab ↦ lam.antitone hab.le
    have hanti : Std.Antisymm (fun a b : ℕ ↦ b ≤ a) := ⟨fun _ _ h1 h2 ↦ le_antisymm h2 h1⟩
    have heq : L₂ = L₁ := hperm.eq_of_pairwise' hpw₂ hpw₁
    have hlen : L₂.length = l := by simp [L₂, L₁]
    change L₂[i.1]'(i.2.trans_eq hlen.symm) = (lam.parts i : ℕ); simp [heq, L₁]
  right_inv := by
    rintro ⟨⟨n, part⟩, hp⟩; apply Subtype.ext; apply sigma_partition_ext
    set L : List ℕ := (part.parts.sort (· ≤ ·)).reverse
    have hL : L.length = l := by simp [L, hp]
    have hofFn : (List.ofFn fun i : Fin l ↦ L[i.1]'(i.2.trans_eq hL.symm)) = L :=
      List.ext_getElem (by simp [hL]) fun _ _ _ ↦ by simp
    change (↑(List.ofFn fun i : Fin l ↦ L[i.1]'(i.2.trans_eq hL.symm)) : Multiset ℕ) = part.parts
    rw [hofFn, Multiset.coe_reverse, Multiset.sort_eq]

@[simp, grind =]
theorem lengthPartitionEquivSigmaNatPartition_weight {l : ℕ} (lam : LengthPartition l) :
    (lengthPartitionEquivSigmaNatPartition l lam).1.1 = lam.weight := by rfl

/-- Constructor for a length-$2$ partition $[a, b]$ with $b \le a$. -/
def mkPart2 (a b : ℕ+) (h : b ≤ a) : LengthPartition 2 where
  parts := box2 a b
  antitone i j hij := by
    fin_cases i <;> fin_cases j <;>
      first | exact le_rfl | simpa using h | exact absurd hij (by decide)

@[simp, grind =]
theorem mkPart2_parts (a b : ℕ+) (h : b ≤ a) : (mkPart2 a b h).parts = box2 a b := by rfl

@[simp, grind =]
theorem mkPart2_parts_zero (a b : ℕ+) (h : b ≤ a) : (mkPart2 a b h).parts 0 = a := by simp

@[simp, grind =]
theorem mkPart2_parts_one (a b : ℕ+) (h : b ≤ a) : (mkPart2 a b h).parts 1 = b := by simp

@[simp, grind =]
theorem mkPart2_eq_iff {a₁ b₁ a₂ b₂ : ℕ+} {h₁ : b₁ ≤ a₁} {h₂ : b₂ ≤ a₂} :
    mkPart2 a₁ b₁ h₁ = mkPart2 a₂ b₂ h₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by simp [LengthPartition.ext_iff]

/-- Constructor for a length-$3$ partition $[a, b, c]$ with $b \le a$ and $c \le b$. -/
def mkPart3 (a b c : ℕ+) (hab : b ≤ a) (hbc : c ≤ b) : LengthPartition 3 where
  parts := box3 a b c
  antitone i j hij := by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · simpa using hab
    · simpa using hbc.trans hab
    · exact absurd hij (by decide)
    · exact le_rfl
    · simpa using hbc
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl

@[simp, grind =]
theorem mkPart3_parts (a b c : ℕ+) (hab : b ≤ a) (hbc : c ≤ b) :
    (mkPart3 a b c hab hbc).parts = box3 a b c := by rfl

@[simp, grind =]
theorem mkPart3_parts_zero (a b c : ℕ+) (hab : b ≤ a) (hbc : c ≤ b) :
    (mkPart3 a b c hab hbc).parts 0 = a := by simp

@[simp, grind =]
theorem mkPart3_parts_one (a b c : ℕ+) (hab : b ≤ a) (hbc : c ≤ b) :
    (mkPart3 a b c hab hbc).parts 1 = b := by simp

@[simp, grind =]
theorem mkPart3_parts_two (a b c : ℕ+) (hab : b ≤ a) (hbc : c ≤ b) :
    (mkPart3 a b c hab hbc).parts 2 = c := by simp

@[simp, grind =]
theorem mkPart3_eq_iff {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ+} {hab₁ : b₁ ≤ a₁} {hbc₁ : c₁ ≤ b₁}
    {hab₂ : b₂ ≤ a₂} {hbc₂ : c₂ ≤ b₂} :
    mkPart3 a₁ b₁ c₁ hab₁ hbc₁ = mkPart3 a₂ b₂ c₂ hab₂ hbc₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by simp [LengthPartition.ext_iff]

/-- Associates to any $l$-dimensional box $x$ the partition obtained by sorting its side lengths
into non-increasing order. -/
def boxToLengthPartition {l : ℕ} (x : Fin l → ℕ+) : LengthPartition l where
  parts := x ∘ Tuple.sortDesc x
  antitone := Tuple.antitone_sortDesc x

theorem boxToLengthPartition_def {l : ℕ} (x : Fin l → ℕ+) :
    boxToLengthPartition x = ⟨x ∘ Tuple.sortDesc x, Tuple.antitone_sortDesc x⟩ := by rfl

/-- The parts of `boxToLengthPartition x` are a coordinate permutation of $x$. -/
theorem exists_perm_boxToLengthPartition {l : ℕ} (x : Fin l → ℕ+) :
    ∃ σ : Equiv.Perm (Fin l), (boxToLengthPartition x).parts = x ∘ σ :=
  ⟨Tuple.sortDesc x, rfl⟩

@[simp, grind =]
theorem boxToLengthPartition_parts {l : ℕ} (lam : LengthPartition l) :
    boxToLengthPartition lam.parts = lam :=
  LengthPartition.ext <| Tuple.unique_antitone (Tuple.antitone_sortDesc lam.parts)
    (show Antitone (lam.parts ∘ (1 : Equiv.Perm (Fin l))) from lam.antitone)

@[simp, grind =]
theorem boxToLengthPartition_comp_equiv {l : ℕ} (x : Fin l → ℕ+) (σ : Equiv.Perm (Fin l)) :
    boxToLengthPartition (x ∘ σ) = boxToLengthPartition x :=
  LengthPartition.ext (Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc (f := x) (σ := σ))

/-- A box $x$ sorts to partition $\lambda$ if and only if $x$ is a coordinate permutation of
$\lambda$. -/
theorem boxToLengthPartition_eq_iff {l : ℕ} (x : Fin l → ℕ+) (lam : LengthPartition l) :
    boxToLengthPartition x = lam ↔ ∃ σ : Equiv.Perm (Fin l), x = lam.parts ∘ σ := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, h⟩ ↦ ?_⟩
  · have hp : x ∘ Tuple.sortDesc x = lam.parts := congr_arg LengthPartition.parts h
    exact ⟨(Tuple.sortDesc x).symm, funext fun i ↦ by
      simpa [Function.comp_apply] using congr_fun hp ((Tuple.sortDesc x).symm i)⟩
  · rw [h, boxToLengthPartition_comp_equiv, boxToLengthPartition_parts]

/-- Sorting a two-dimensional box $(a, b)$ yields $(\max(a, b), \min(a, b))$. -/
theorem boxToLengthPartition_box2 (a b : ℕ+) :
    (boxToLengthPartition (box2 a b)).parts = box2 (max a b) (min a b) := by
  rcases le_total b a with h | h
  · have hmk : box2 a b = (mkPart2 a b h).parts := rfl
    rw [hmk, boxToLengthPartition_parts, mkPart2_parts, max_eq_left h, min_eq_right h]
  · have hswap : box2 a b = (mkPart2 b a h).parts ∘ Equiv.swap 0 1 := by
      ext i; fin_cases i <;> simp
    rw [hswap, boxToLengthPartition_comp_equiv, boxToLengthPartition_parts, mkPart2_parts,
      max_eq_right h, min_eq_left h]

/-- Equivalence class $[\lambda]$ of all $l$-dimensional boxes obtained by permuting the
coordinates of $\lambda$ (equivalently, all $90$-degree principal-axis rotations of $\lambda$). -/
def partitionOrbit {l : ℕ} (lam : LengthPartition l) : Finset (Fin l → ℕ+) :=
  Finset.univ.image (fun σ : Equiv.Perm (Fin l) ↦ lam.parts ∘ σ)

theorem partitionOrbit_def {l : ℕ} (lam : LengthPartition l) :
    partitionOrbit lam = Finset.univ.image (fun σ : Equiv.Perm (Fin l) ↦ lam.parts ∘ σ) := by rfl

@[simp, grind =]
theorem mem_partitionOrbit_iff {l : ℕ} {lam : LengthPartition l} {x : Fin l → ℕ+} :
    x ∈ partitionOrbit lam ↔ boxToLengthPartition x = lam := by
  rw [partitionOrbit, Finset.mem_image, boxToLengthPartition_eq_iff]
  simp only [Finset.mem_univ, true_and, eq_comm]

/-- Every partition's own tuple of parts belongs to its rotation orbit $[\lambda]$. -/
theorem parts_mem_partitionOrbit {l : ℕ} (lam : LengthPartition l) :
    lam.parts ∈ partitionOrbit lam := by
  simpa [partitionOrbit] using
    Finset.mem_image_of_mem (fun σ : Equiv.Perm (Fin l) ↦ lam.parts ∘ σ)
      (Finset.mem_univ (Equiv.refl _))

/-- Every partition orbit $[\lambda]$ is nonempty. -/
theorem partitionOrbit_nonempty {l : ℕ} (lam : LengthPartition l) :
    (partitionOrbit lam).Nonempty :=
  ⟨lam.parts, parts_mem_partitionOrbit lam⟩

/-- Because the symmetric group $S_l$ is generated by transpositions
(`Equiv.Perm.closure_isSwap`), two boxes represent the same partition if and only if one is
obtained from the other by a finite sequence of $90$-degree principal-axis rotations (coordinate
swaps `Equiv.swap i j`). -/
theorem boxToLengthPartition_eq_iff_reflTransGen_swap {l : ℕ} (x y : Fin l → ℕ+) :
    boxToLengthPartition x = boxToLengthPartition y ↔
      Relation.ReflTransGen (fun u v : Fin l → ℕ+ ↦ ∃ i j : Fin l, v = u ∘ Equiv.swap i j) x y := by
  have _hgen : Subgroup.closure {σ : Equiv.Perm (Fin l) | σ.IsSwap} = ⊤ :=
    Equiv.Perm.closure_isSwap
  constructor
  · intro h
    obtain ⟨σ, rfl⟩ := (boxToLengthPartition_eq_iff y (boxToLengthPartition x)).mp h.symm
    obtain ⟨τ, hτ⟩ := exists_perm_boxToLengthPartition x
    have hy : (boxToLengthPartition x).parts ∘ σ = x ∘ ⇑(τ * σ) := by rw [hτ]; rfl
    rw [hy]
    have hmem : τ * σ ∈ Submonoid.closure {π : Equiv.Perm (Fin l) | π.IsSwap} := by
      rw [Equiv.Perm.mclosure_isSwap]; trivial
    suffices ∀ π ∈ Submonoid.closure {π : Equiv.Perm (Fin l) | π.IsSwap},
        ∀ u : Fin l → ℕ+,
          Relation.ReflTransGen (fun u v ↦ ∃ i j : Fin l, v = u ∘ Equiv.swap i j) u (u ∘ π) from
      this (τ * σ) hmem x
    intro π hπ
    refine Submonoid.closure_induction ?_ ?_ ?_ hπ
    · rintro ρ ⟨i, j, _, rfl⟩ u; exact Relation.ReflTransGen.single ⟨i, j, rfl⟩
    · intro _; exact Relation.ReflTransGen.refl
    · intro ρ₁ ρ₂ _ _ ih₁ ih₂ u; exact (ih₁ u).trans (ih₂ (u ∘ ρ₁))
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ ih => obtain ⟨i, j, rfl⟩ := hstep; rw [← ih, boxToLengthPartition_comp_equiv]

/-- Explicit bijection between $S_l$-orbits of $l$-dimensional boxes (via Mathlib's domain action
`(Equiv.Perm (Fin l))ᵈᵐᵃ`) and partitions of length $l$. -/
def quotientPermEquivLengthPartition (l : ℕ) :
    Quotient (MulAction.orbitRel (Equiv.Perm (Fin l))ᵈᵐᵃ (Fin l → ℕ+)) ≃ LengthPartition l where
  toFun := Quotient.lift boxToLengthPartition fun _ y ⟨g, h⟩ ↦
    h ▸ boxToLengthPartition_comp_equiv y (DomMulAct.mk.symm g)
  invFun lam := Quotient.mk _ lam.parts
  left_inv q := Quotient.inductionOn q fun x ↦ by
    obtain ⟨σ, hσ⟩ := exists_perm_boxToLengthPartition x
    exact Quotient.sound ⟨DomMulAct.mk σ, hσ.symm⟩
  right_inv := boxToLengthPartition_parts

@[simp, grind =]
theorem quotientPermEquivLengthPartition_mk {l : ℕ} (x : Fin l → ℕ+) :
    quotientPermEquivLengthPartition l (Quotient.mk _ x) = boxToLengthPartition x := by rfl

@[simp, grind =]
theorem quotientPermEquivLengthPartition_symm_apply {l : ℕ} (lam : LengthPartition l) :
    (quotientPermEquivLengthPartition l).symm lam = Quotient.mk _ lam.parts := by rfl

/-- Rotation orbit of $\lambda = (3 \ge 1 \ge 1)$:
$[\lambda] = \{(3, 1, 1), (1, 3, 1), (1, 1, 3)\}$. -/
theorem partitionOrbit_three_one_one :
    partitionOrbit (mkPart3 3 1 1 (by decide) (by decide)) =
      {box3 3 1 1, box3 1 3 1, box3 1 1 3} := by
  rw [partitionOrbit, mkPart3_parts]
  have h : Finset.univ.image (fun σ : Equiv.Perm (Fin 3) ↦ (![3, 1, 1] : Fin 3 → ℕ+) ∘ σ) =
      {![3, 1, 1], ![1, 3, 1], ![1, 1, 3]} := by decide
  simpa only [box3_def] using h

/-- Rotation orbit of a cube partition $(a \ge \dots \ge a)$: $[\lambda] = \{(a, \dots, a)\}$. -/
theorem partitionOrbit_const {l : ℕ} (a : ℕ+) :
    partitionOrbit (⟨fun _ ↦ a, fun _ _ _ ↦ le_rfl⟩ : LengthPartition l) = {fun _ ↦ a} := by
  ext x
  simp only [partitionOrbit, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨1, h.symm⟩⟩

@[simp, grind =]
theorem partitionOrbit_unitLengthPartition (l : ℕ) :
    partitionOrbit (unitLengthPartition l) = {unitBox l} := by
  have heq : unitLengthPartition l = ⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩ := by ext i; simp
  rw [heq, partitionOrbit_const, unitBox_def]

/-! ### Two equivalent definitions of partition aggregation -/

/-- Rotated-box definition of partition aggregation ($[\lambda] + [\mu] \to [\nu]$): there exist
representatives $x \in [\lambda]$, $y \in [\mu]$, and $z \in [\nu]$ such that $x + y \to z$. -/
def PartitionAggregatesTo {l : ℕ} (lam mu nu : LengthPartition l) : Prop :=
  ∃ x ∈ partitionOrbit lam, ∃ y ∈ partitionOrbit mu, ∃ z ∈ partitionOrbit nu,
    BoxAggregatesTo x y z

theorem partitionAggregatesTo_def {l : ℕ} (lam mu nu : LengthPartition l) :
    PartitionAggregatesTo lam mu nu =
      (∃ x ∈ partitionOrbit lam, ∃ y ∈ partitionOrbit mu, ∃ z ∈ partitionOrbit nu,
        BoxAggregatesTo x y z) := by rfl

/-- Fixing the canonical representative $\lambda$ in the first slot gives an equivalent condition
for $[\lambda] + [\mu] \to [\nu]$. -/
theorem partitionAggregatesTo_iff_parts {l : ℕ} (lam mu nu : LengthPartition l) :
    PartitionAggregatesTo lam mu nu ↔
      ∃ y ∈ partitionOrbit mu, ∃ z ∈ partitionOrbit nu, BoxAggregatesTo lam.parts y z := by
  constructor
  · rintro ⟨x, hx, y, hy, z, hz, hagg⟩
    obtain ⟨σ, rfl⟩ := (boxToLengthPartition_eq_iff x lam).mp (mem_partitionOrbit_iff.mp hx)
    refine ⟨y ∘ σ.symm, ?_, z ∘ σ.symm, ?_, ?_⟩
    · rw [mem_partitionOrbit_iff, boxToLengthPartition_comp_equiv]
      exact mem_partitionOrbit_iff.mp hy
    · rw [mem_partitionOrbit_iff, boxToLengthPartition_comp_equiv]
      exact mem_partitionOrbit_iff.mp hz
    · refine (boxAggregatesTo_comp_equiv lam.parts (y ∘ σ.symm) (z ∘ σ.symm) σ).mp ?_
      convert hagg using 2 <;> (ext i; simp)
  · exact fun ⟨y, hy, z, hz, hagg⟩ ↦
      ⟨lam.parts, parts_mem_partitionOrbit lam, y, hy, z, hz, hagg⟩

/-- The finite set of overlaps $\{a + b - s \mid 0 \le s \le \min(a, b)\} = [\max(a, b), a + b]$
of two positive integer strip lengths $a, b \in \mathbb{Z}_{>0}$. -/
def overlapFinset (a b : ℕ+) : Finset ℕ+ := Finset.Icc (max a b) (a + b)

theorem overlapFinset_def (a b : ℕ+) : overlapFinset a b = Finset.Icc (max a b) (a + b) := by rfl

@[simp, grind =]
theorem mem_overlapFinset_iff (a b c : ℕ+) :
    c ∈ overlapFinset a b ↔ max a b ≤ c ∧ c ≤ a + b := Finset.mem_Icc

/-- Characterization of `overlapFinset a b` as $\{a + b - s \mid 0 \le s \le \min(a, b)\}$. -/
theorem mem_overlapFinset_iff_exists_sub (a b c : ℕ+) :
    c ∈ overlapFinset a b ↔ ∃ s ≤ min (a : ℕ) (b : ℕ), (c : ℕ) = (a : ℕ) + (b : ℕ) - s := by
  rw [mem_overlapFinset_iff, ← PNat.coe_le_coe, ← PNat.coe_le_coe, PNat.add_coe]
  have hmax : ((max a b : ℕ+) : ℕ) = max (a : ℕ) (b : ℕ) := by
    rcases le_total a b with h | h <;> simp [h]
  rw [hmax]
  exact ⟨fun _ ↦ ⟨(a : ℕ) + (b : ℕ) - (c : ℕ), by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩

/-- Maximal-length overlap $c = a + b$ (an attachment of $a$ to $b$). -/
def overlapAttachment (a b : ℕ+) : ℕ+ := a + b

theorem overlapAttachment_def (a b : ℕ+) : overlapAttachment a b = a + b := by rfl

/-- Minimal-length overlap $c = \max(a, b)$ (an absorption of the smaller strip by the larger). -/
def overlapAbsorption (a b : ℕ+) : ℕ+ := max a b

theorem overlapAbsorption_def (a b : ℕ+) : overlapAbsorption a b = max a b := by rfl

/-- The attachment length $a + b$ belongs to `overlapFinset a b`. -/
theorem overlapAttachment_mem_overlapFinset (a b : ℕ+) :
    overlapAttachment a b ∈ overlapFinset a b := by
  rw [mem_overlapFinset_iff, overlapAttachment]
  refine ⟨max_le ?_ ?_, le_rfl⟩ <;> (rw [← PNat.coe_le_coe, PNat.add_coe]; omega)

/-- The absorption length $\max(a, b)$ belongs to `overlapFinset a b`. -/
theorem overlapAbsorption_mem_overlapFinset (a b : ℕ+) :
    overlapAbsorption a b ∈ overlapFinset a b := by
  rw [mem_overlapFinset_iff, overlapAbsorption]
  refine ⟨le_rfl, max_le ?_ ?_⟩ <;> (rw [← PNat.coe_le_coe, PNat.add_coe]; omega)

/-- Every overlap $c \in \mathrm{overlapFinset}(a, b)$ lies between `overlapAbsorption a b` and
`overlapAttachment a b`. -/
theorem overlapFinset_bounds {a b c : ℕ+} (hc : c ∈ overlapFinset a b) :
    overlapAbsorption a b ≤ c ∧ c ≤ overlapAttachment a b :=
  (mem_overlapFinset_iff a b c).mp hc

/-- Combinatorial overlap definition of partition aggregation: choose $\sigma \in S_l$, choose an
overlap $\tilde\nu_j$ of $\lambda_j$ and $\mu_{\sigma(j)}$ for each $j$ with at least one
attachment, and sort $\tilde\nu$ into non-increasing order $\nu$. -/
def PartitionAggregatesToComb {l : ℕ} (lam mu nu : LengthPartition l) : Prop :=
  ∃ (σ : Equiv.Perm (Fin l)) (tildeNu : Fin l → ℕ+),
    (∀ j, tildeNu j ∈ overlapFinset (lam.parts j) (mu.parts (σ j))) ∧
      (∃ j, tildeNu j = overlapAttachment (lam.parts j) (mu.parts (σ j))) ∧
      boxToLengthPartition tildeNu = nu

theorem partitionAggregatesToComb_def {l : ℕ} (lam mu nu : LengthPartition l) :
    PartitionAggregatesToComb lam mu nu =
      (∃ (σ : Equiv.Perm (Fin l)) (tildeNu : Fin l → ℕ+),
        (∀ j, tildeNu j ∈ overlapFinset (lam.parts j) (mu.parts (σ j))) ∧
          (∃ j, tildeNu j = overlapAttachment (lam.parts j) (mu.parts (σ j))) ∧
          boxToLengthPartition tildeNu = nu) := by rfl

/-- Equivalence of the rotated-box definition (`PartitionAggregatesTo`) and the combinatorial
overlap definition (`PartitionAggregatesToComb`) of partition aggregation. -/
theorem partitionAggregatesTo_iff_comb {l : ℕ} (lam mu nu : LengthPartition l) :
    PartitionAggregatesTo lam mu nu ↔ PartitionAggregatesToComb lam mu nu := by
  rw [partitionAggregatesTo_iff_parts, PartitionAggregatesToComb]
  constructor
  · rintro ⟨y, hy, z, hz, hagg⟩
    obtain ⟨σ, rfl⟩ := (boxToLengthPartition_eq_iff y mu).mp (mem_partitionOrbit_iff.mp hy)
    rw [boxAggregatesTo_iff] at hagg
    exact ⟨σ, z, fun j ↦ (mem_overlapFinset_iff _ _ _).mpr (hagg.1 j), hagg.2,
      mem_partitionOrbit_iff.mp hz⟩
  · rintro ⟨σ, tildeNu, hov, hatt, hsort⟩
    refine ⟨mu.parts ∘ σ, by simp, tildeNu, mem_partitionOrbit_iff.mpr hsort, ?_⟩
    exact (boxAggregatesTo_iff _ _ _).mpr ⟨fun j ↦ (mem_overlapFinset_iff _ _ _).mp (hov j), hatt⟩

/-! ### Transitional probabilities, representative independence, and orbit-stabilizer -/

/-- Total number of attachments between a fixed representative of $[\lambda]$ and all rotated boxes
$y \in [\mu]$. -/
def partitionTotalAttachments {l : ℕ} (lam mu : LengthPartition l) : ℕ :=
  ∑ y ∈ partitionOrbit mu, totalAttachments lam.parts y

theorem partitionTotalAttachments_def {l : ℕ} (lam mu : LengthPartition l) :
    partitionTotalAttachments lam mu =
      ∑ y ∈ partitionOrbit mu, totalAttachments lam.parts y := by rfl

private theorem comp_mem_partitionOrbit {l : ℕ} {lam : LengthPartition l} {x : Fin l → ℕ+}
    (hx : x ∈ partitionOrbit lam) (σ : Equiv.Perm (Fin l)) : x ∘ σ ∈ partitionOrbit lam := by
  rw [mem_partitionOrbit_iff, boxToLengthPartition_comp_equiv]; exact mem_partitionOrbit_iff.mp hx

/-- Representative independence of the denominator: replacing `lam.parts` by any box
$x \in [\lambda]$ yields the same total attachment count. -/
theorem sum_totalAttachments_eq_partitionTotalAttachments {l : ℕ} {lam : LengthPartition l}
    {x : Fin l → ℕ+} (hx : x ∈ partitionOrbit lam) (mu : LengthPartition l) :
    ∑ y ∈ partitionOrbit mu, totalAttachments x y = partitionTotalAttachments lam mu := by
  obtain ⟨τ, rfl⟩ := (boxToLengthPartition_eq_iff x lam).mp (mem_partitionOrbit_iff.mp hx)
  rw [partitionTotalAttachments]
  refine Finset.sum_bij (fun y _ ↦ y ∘ τ.symm)
    (fun _ hy ↦ comp_mem_partitionOrbit hy _)
    (fun _ _ _ _ h ↦ funext fun i ↦ by simpa [Function.comp_apply] using congr_fun h (τ i))
    (fun y hy ↦ ⟨y ∘ τ, comp_mem_partitionOrbit hy _, by funext i; simp⟩) fun y _ ↦ ?_
  have hy : y = (y ∘ τ.symm) ∘ τ := by funext i; simp
  conv_lhs => rw [hy]
  exact totalAttachments_comp_equiv lam.parts (y ∘ τ.symm) τ

/-- In positive dimension $l \ge 1$, `partitionTotalAttachments lam mu > 0`. -/
theorem partitionTotalAttachments_pos {l : ℕ} [NeZero l] (lam mu : LengthPartition l) :
    0 < partitionTotalAttachments lam mu :=
  Finset.sum_pos (fun y _ ↦ totalAttachments_pos lam.parts y) (partitionOrbit_nonempty mu)

/-- Number of attachments between `lam.parts` and all $y \in [\mu]$ producing a box
$z \in [\nu]$. -/
def partitionAttachmentCount {l : ℕ} (lam mu nu : LengthPartition l) : ℕ :=
  ∑ y ∈ partitionOrbit mu, ∑ z ∈ partitionOrbit nu, attachmentCount lam.parts y z

theorem partitionAttachmentCount_def {l : ℕ} (lam mu nu : LengthPartition l) :
    partitionAttachmentCount lam mu nu =
      ∑ y ∈ partitionOrbit mu, ∑ z ∈ partitionOrbit nu, attachmentCount lam.parts y z := by rfl

/-- Representative independence of the numerator: replacing `lam.parts` by any box $x \in [\lambda]$
yields the same multiplicity count for $[\nu]$. -/
theorem sum_attachmentCount_eq_partitionAttachmentCount {l : ℕ} {lam : LengthPartition l}
    {x : Fin l → ℕ+} (hx : x ∈ partitionOrbit lam) (mu nu : LengthPartition l) :
    (∑ y ∈ partitionOrbit mu, ∑ z ∈ partitionOrbit nu, attachmentCount x y z) =
      partitionAttachmentCount lam mu nu := by
  obtain ⟨τ, rfl⟩ := (boxToLengthPartition_eq_iff x lam).mp (mem_partitionOrbit_iff.mp hx)
  rw [partitionAttachmentCount]
  refine Finset.sum_bij (fun y _ ↦ y ∘ τ.symm)
    (fun _ hy ↦ comp_mem_partitionOrbit hy _)
    (fun _ _ _ _ h ↦ funext fun i ↦ by simpa [Function.comp_apply] using congr_fun h (τ i))
    (fun y hy ↦ ⟨y ∘ τ, comp_mem_partitionOrbit hy _, by funext i; simp⟩) fun y _ ↦ ?_
  refine Finset.sum_bij (fun z _ ↦ z ∘ τ.symm)
    (fun _ hz ↦ comp_mem_partitionOrbit hz _)
    (fun _ _ _ _ h ↦ funext fun i ↦ by simpa [Function.comp_apply] using congr_fun h (τ i))
    (fun z hz ↦ ⟨z ∘ τ, comp_mem_partitionOrbit hz _, by funext i; simp⟩) fun z _ ↦ ?_
  have hy : y = (y ∘ τ.symm) ∘ τ := by funext i; simp
  have hz : z = (z ∘ τ.symm) ∘ τ := by funext i; simp
  conv_lhs => rw [hy, hz]
  exact attachmentCount_comp_equiv lam.parts (y ∘ τ.symm) (z ∘ τ.symm) τ

/-- Transitional probability $P^\nu_{\lambda,\mu} = P([\lambda] + [\mu] \to [\nu])$ of partition
aggregation. -/
noncomputable def partitionProb {l : ℕ} (lam mu nu : LengthPartition l) : ℝ :=
  (partitionAttachmentCount lam mu nu : ℝ) / (partitionTotalAttachments lam mu : ℝ)

theorem partitionProb_def {l : ℕ} (lam mu nu : LengthPartition l) :
    partitionProb lam mu nu =
      (partitionAttachmentCount lam mu nu : ℝ) / (partitionTotalAttachments lam mu : ℝ) := by rfl

/-- Every partition transition probability is nonnegative. -/
theorem partitionProb_nonneg {l : ℕ} (lam mu nu : LengthPartition l) :
    0 ≤ partitionProb lam mu nu := by rw [partitionProb]; positivity

private theorem sum_orbit_attachmentCount_le {l : ℕ} (x y : Fin l → ℕ+) (nu : LengthPartition l) :
    ∑ z ∈ partitionOrbit nu, attachmentCount x y z ≤ totalAttachments x y := by
  calc
    ∑ z ∈ partitionOrbit nu, attachmentCount x y z
        = ∑ z ∈ (partitionOrbit nu).filter (· ∈ boxSupport x y), attachmentCount x y z := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz ↦ ?_
          rw [Finset.mem_filter, not_and] at hz
          have hnot : ¬ BoxAggregatesTo x y z := by rw [← mem_boxSupport_iff]; exact hz ‹_›
          rwa [boxAggregatesTo_iff_attachmentCount_pos, not_lt, Nat.le_zero] at hnot
    _ ≤ ∑ z ∈ boxSupport x y, attachmentCount x y z :=
          Finset.sum_le_sum_of_subset fun z hz ↦ (Finset.mem_filter.mp hz).2
    _ = totalAttachments x y := sum_attachmentCount_boxSupport x y

/-- Every partition transition probability is at most $1$. -/
theorem partitionProb_le_one {l : ℕ} (lam mu nu : LengthPartition l) :
    partitionProb lam mu nu ≤ 1 := by
  rw [partitionProb]
  have hle : partitionAttachmentCount lam mu nu ≤ partitionTotalAttachments lam mu :=
    Finset.sum_le_sum fun y _ ↦ sum_orbit_attachmentCount_le lam.parts y nu
  rcases eq_or_lt_of_le (Nat.zero_le (partitionTotalAttachments lam mu)) with h0 | hpos
  · rw [← h0]; simp
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]; exact_mod_cast hle

/-- $[\lambda] + [\mu] \to [\nu]$ holds if and only if `partitionAttachmentCount lam mu nu > 0`. -/
theorem partitionAggregatesTo_iff_partitionAttachmentCount_pos {l : ℕ}
    (lam mu nu : LengthPartition l) :
    PartitionAggregatesTo lam mu nu ↔ 0 < partitionAttachmentCount lam mu nu := by
  rw [partitionAggregatesTo_iff_parts, partitionAttachmentCount, Finset.sum_pos_iff]
  simp_rw [Finset.sum_pos_iff, ← boxAggregatesTo_iff_attachmentCount_pos]

/-- In positive dimension $l \ge 1$, $P^\nu_{\lambda,\mu} \ne 0$ if and only if
$[\lambda] + [\mu] \to [\nu]$. -/
theorem partitionProb_ne_zero_iff {l : ℕ} [NeZero l] (lam mu nu : LengthPartition l) :
    partitionProb lam mu nu ≠ 0 ↔ PartitionAggregatesTo lam mu nu := by
  rw [partitionProb, partitionAggregatesTo_iff_partitionAttachmentCount_pos, div_ne_zero_iff]
  have htot : (partitionTotalAttachments lam mu : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (partitionTotalAttachments_pos lam mu).ne'
  exact ⟨fun ⟨h, _⟩ ↦ Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp h),
    fun h ↦ ⟨Nat.cast_ne_zero.mpr h.ne', htot⟩⟩

private theorem sum_perm_comp_eq_stab_mul_sum_orbit {l : ℕ} (mu : LengthPartition l)
    (F : (Fin l → ℕ+) → ℝ) :
    (∑ σ : Equiv.Perm (Fin l), F (mu.parts ∘ σ)) =
      ((Finset.univ.filter (fun τ : Equiv.Perm (Fin l) ↦ mu.parts ∘ τ = mu.parts)).card : ℝ) *
        ∑ y ∈ partitionOrbit mu, F y := by
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin l))),
      mu.parts ∘ σ ∈ partitionOrbit mu := fun σ _ ↦
    Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  obtain ⟨σ₀, _, rfl⟩ := Finset.mem_image.mp hy
  have hcard :
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin l) ↦ mu.parts ∘ σ = mu.parts ∘ σ₀)).card =
        (Finset.univ.filter (fun τ : Equiv.Perm (Fin l) ↦ mu.parts ∘ τ = mu.parts)).card := by
    refine Finset.card_bij (fun σ _ ↦ σ * σ₀⁻¹) ?_ (fun _ _ _ _ h ↦ mul_right_cancel h) ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      exact ⟨Finset.mem_univ _, funext fun i ↦ by
        simpa [Function.comp_apply] using congr_fun hσ.2 (σ₀⁻¹ i)⟩
    · intro τ hτ
      rw [Finset.mem_filter] at hτ
      refine ⟨τ * σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩, by simp⟩
      simpa [Function.comp_apply] using congr_fun hτ.2 (σ₀ i)
  calc
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin l) ↦ mu.parts ∘ σ = mu.parts ∘ σ₀),
        F (mu.parts ∘ σ))
        = ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin l) ↦ mu.parts ∘ σ = mu.parts ∘ σ₀),
            F (mu.parts ∘ σ₀) :=
          Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
    _ = ((Finset.univ.filter (fun τ : Equiv.Perm (Fin l) ↦ mu.parts ∘ τ = mu.parts)).card : ℝ) *
          F (mu.parts ∘ σ₀) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

/-- Equivalence of the orbit-representative probability formula and the all-permutations formula
from the combinatorial overlap procedure (cancelling the stabilizer size of $\mu$). -/
theorem partitionProb_eq_sum_perm {l : ℕ} (lam mu nu : LengthPartition l) :
    partitionProb lam mu nu =
      (∑ σ : Equiv.Perm (Fin l),
        ∑ z ∈ partitionOrbit nu, (attachmentCount lam.parts (mu.parts ∘ σ) z : ℝ)) /
      (∑ σ : Equiv.Perm (Fin l), (totalAttachments lam.parts (mu.parts ∘ σ) : ℝ)) := by
  have hstab_pos :
      0 < (Finset.univ.filter (fun τ : Equiv.Perm (Fin l) ↦ mu.parts ∘ τ = mu.parts)).card :=
    Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hstab_ne :
      ((Finset.univ.filter (fun τ : Equiv.Perm (Fin l) ↦ mu.parts ∘ τ = mu.parts)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hstab_pos.ne'
  rw [sum_perm_comp_eq_stab_mul_sum_orbit mu
      (fun y ↦ ∑ z ∈ partitionOrbit nu, (attachmentCount lam.parts y z : ℝ)),
    sum_perm_comp_eq_stab_mul_sum_orbit mu (fun y ↦ (totalAttachments lam.parts y : ℝ)),
    mul_div_mul_left _ _ hstab_ne, partitionProb, partitionAttachmentCount,
    partitionTotalAttachments]
  push_cast
  rfl

/-- Finite support of the partition aggregation distribution $[\lambda] + [\mu]$. -/
def partitionSupport {l : ℕ} (lam mu : LengthPartition l) : Finset (LengthPartition l) :=
  (partitionOrbit mu).biUnion (fun y ↦ (boxSupport lam.parts y).image boxToLengthPartition)

theorem partitionSupport_def {l : ℕ} (lam mu : LengthPartition l) :
    partitionSupport lam mu =
      (partitionOrbit mu).biUnion
        (fun y ↦ (boxSupport lam.parts y).image boxToLengthPartition) := by rfl

@[simp, grind =]
theorem mem_partitionSupport_iff {l : ℕ} {lam mu nu : LengthPartition l} :
    nu ∈ partitionSupport lam mu ↔ PartitionAggregatesTo lam mu nu := by
  rw [partitionSupport, Finset.mem_biUnion, partitionAggregatesTo_iff_parts]
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  simp only [Finset.mem_image, mem_boxSupport_iff, mem_partitionOrbit_iff]
  exact ⟨fun ⟨z, hz, hnu⟩ ↦ ⟨z, hnu, hz⟩, fun ⟨z, hnu, hz⟩ ↦ ⟨z, hz, hnu⟩⟩

/-- Outside `partitionSupport lam mu`, the transition probability `partitionProb lam mu nu`
vanishes. -/
theorem partitionProb_eq_zero_of_notMem_partitionSupport {l : ℕ} {lam mu nu : LengthPartition l}
    (h : nu ∉ partitionSupport lam mu) : partitionProb lam mu nu = 0 := by
  rw [mem_partitionSupport_iff, partitionAggregatesTo_iff_partitionAttachmentCount_pos,
    not_lt, Nat.le_zero] at h
  rw [partitionProb, h, Nat.cast_zero, zero_div]

/-- Summing `partitionAttachmentCount lam mu nu` over `partitionSupport lam mu` recovers
`partitionTotalAttachments lam mu`. -/
theorem sum_partitionSupport_partitionAttachmentCount {l : ℕ} (lam mu : LengthPartition l) :
    ∑ nu ∈ partitionSupport lam mu, partitionAttachmentCount lam mu nu =
      partitionTotalAttachments lam mu := by
  simp_rw [partitionAttachmentCount]
  rw [Finset.sum_comm, partitionTotalAttachments]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hmaps : ∀ z ∈ boxSupport lam.parts y, boxToLengthPartition z ∈ partitionSupport lam mu :=
    fun z hz ↦ Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  rw [← sum_attachmentCount_boxSupport lam.parts y, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun nu _ ↦ (Finset.sum_subset ?_ ?_).symm
  · exact fun z hz ↦ mem_partitionOrbit_iff.mpr (Finset.mem_filter.mp hz).2
  · intro z hz hnot
    rw [Finset.mem_filter, not_and] at hnot
    have hns : z ∉ boxSupport lam.parts y := fun h ↦ hnot h (mem_partitionOrbit_iff.mp hz)
    rwa [mem_boxSupport_iff, boxAggregatesTo_iff_attachmentCount_pos, not_lt, Nat.le_zero] at hns

/-! ### Specializations for unit-box aggregation and two-dimensional partitions -/

/-- Aggregation of a partition $\lambda$ with the unit partition $1^l$ reduces directly to summing
box transition probabilities over $z \in \mathrm{boxSupport}(\lambda, 1^l)$ sorting to $\nu$. -/
theorem partitionProb_unit_right {l : ℕ} (lam nu : LengthPartition l) :
    partitionProb lam (unitLengthPartition l) nu =
      ∑ z ∈ (boxSupport lam.parts (unitBox l)).filter (fun z ↦ boxToLengthPartition z = nu),
        boxProb lam.parts (unitBox l) z := by
  rw [partitionProb, partitionAttachmentCount, partitionTotalAttachments,
    partitionOrbit_unitLengthPartition, Finset.sum_singleton, Finset.sum_singleton]
  have hsum :
      (∑ z ∈ partitionOrbit nu, attachmentCount lam.parts (unitBox l) z) =
        ∑ z ∈ (boxSupport lam.parts (unitBox l)).filter (fun z ↦ boxToLengthPartition z = nu),
          attachmentCount lam.parts (unitBox l) z := by
    refine (Finset.sum_subset ?_ ?_).symm
    · exact fun z hz ↦ mem_partitionOrbit_iff.mpr (Finset.mem_filter.mp hz).2
    · intro z hz hnot
      rw [Finset.mem_filter, not_and] at hnot
      have hns : z ∉ boxSupport lam.parts (unitBox l) := fun h ↦
        hnot h (mem_partitionOrbit_iff.mp hz)
      rwa [mem_boxSupport_iff, boxAggregatesTo_iff_attachmentCount_pos, not_lt, Nat.le_zero] at hns
  rw [hsum, Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun z _ ↦ (boxProb_eq_div _ _ _).symm

/-- For any length-$2$ partition $\lambda = [\lambda_0, \lambda_1]$, its rotation orbit consists of
$(\lambda_0, \lambda_1)$ and $(\lambda_1, \lambda_0)$. -/
theorem partitionOrbit_two (lam : LengthPartition 2) :
    partitionOrbit lam = {box2 (lam.parts 0) (lam.parts 1), box2 (lam.parts 1) (lam.parts 0)} := by
  have hperm : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
  ext z
  simp only [partitionOrbit, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨σ, h⟩ ↦ ?_, ?_⟩
  · rcases hperm σ with rfl | rfl <;> [left; right] <;> (rw [← h]; ext i; fin_cases i <;> simp)
  · rintro (rfl | rfl)
    · exact ⟨1, by ext i; fin_cases i <;> simp⟩
    · exact ⟨Equiv.swap 0 1, by ext i; fin_cases i <;> simp⟩

/-- For $\lambda_1 < \lambda_0$, the two rotated rectangles $(\lambda_0, \lambda_1)$ and
$(\lambda_1, \lambda_0)$ are distinct. -/
theorem box2_parts_ne_of_lt {lam : LengthPartition 2} (h : lam.parts 1 < lam.parts 0) :
    box2 (lam.parts 0) (lam.parts 1) ≠ box2 (lam.parts 1) (lam.parts 0) := by
  rw [ne_eq, box2_eq_iff]; exact fun ⟨heq, _⟩ ↦ h.ne' heq

/-- For a length-$2$ partition with distinct parts $\lambda_1 < \lambda_0$, the rotation orbit
has cardinality $2$. -/
theorem card_partitionOrbit_two_of_lt {lam : LengthPartition 2} (h : lam.parts 1 < lam.parts 0) :
    (partitionOrbit lam).card = 2 := by
  rw [partitionOrbit_two, Finset.card_pair (box2_parts_ne_of_lt h)]

/-- For length-$2$ partitions $\lambda, \mu$ with $\mu_1 < \mu_0$,
`partitionTotalAttachments lam mu = 4 * (λ₀ + λ₁ + μ₀ + μ₁)`. -/
theorem partitionTotalAttachments_two_of_lt (lam : LengthPartition 2) {mu : LengthPartition 2}
    (h : mu.parts 1 < mu.parts 0) :
    partitionTotalAttachments lam mu =
      4 * ((lam.parts 0 : ℕ) + (lam.parts 1 : ℕ) + (mu.parts 0 : ℕ) + (mu.parts 1 : ℕ)) := by
  rw [partitionTotalAttachments, partitionOrbit_two mu, Finset.sum_pair (box2_parts_ne_of_lt h),
    totalAttachments_two, totalAttachments_two]
  simp only [box2_zero, box2_one]; ring

/-- For a length-$2$ partition $\lambda$ with $\lambda_1 < \lambda_0$,
`partitionTotalAttachments lam lam = 8 * (λ₀ + λ₁)`. -/
theorem partitionTotalAttachments_two_self_of_lt {lam : LengthPartition 2}
    (h : lam.parts 1 < lam.parts 0) :
    partitionTotalAttachments lam lam = 8 * ((lam.parts 0 : ℕ) + (lam.parts 1 : ℕ)) := by
  rw [partitionTotalAttachments_two_of_lt lam h]; ring

/-- For length-$2$ partitions $\lambda, \mu, \nu$ with $\mu_1 < \mu_0$, the partition transition
probability averages the box transition probabilities against $(\mu_0, \mu_1)$ and
$(\mu_1, \mu_0)$ summed over $z \in [\nu]$. -/
theorem partitionProb_two_of_lt (lam : LengthPartition 2) {mu : LengthPartition 2}
    (h : mu.parts 1 < mu.parts 0) (nu : LengthPartition 2) :
    partitionProb lam mu nu =
      (∑ z ∈ partitionOrbit nu,
        (boxProb lam.parts mu.parts z +
          boxProb lam.parts (box2 (mu.parts 1) (mu.parts 0)) z)) / 2 := by
  have hmu_eta : box2 (mu.parts 0) (mu.parts 1) = mu.parts := by ext i; fin_cases i <;> simp
  have hT1 : totalAttachments lam.parts mu.parts =
      2 * ((lam.parts 0 : ℕ) + (lam.parts 1 : ℕ) + (mu.parts 0 : ℕ) + (mu.parts 1 : ℕ)) :=
    totalAttachments_two _ _
  have hT2 : totalAttachments lam.parts (box2 (mu.parts 1) (mu.parts 0)) =
      2 * ((lam.parts 0 : ℕ) + (lam.parts 1 : ℕ) + (mu.parts 0 : ℕ) + (mu.parts 1 : ℕ)) := by
    rw [totalAttachments_two]; simp only [box2_zero, box2_one]; ring
  rw [partitionProb, partitionAttachmentCount, partitionOrbit_two mu,
    Finset.sum_pair (box2_parts_ne_of_lt h), hmu_eta, partitionTotalAttachments_two_of_lt lam h]
  simp_rw [boxProb_eq_div, hT1, hT2, ← add_div]
  rw [← Finset.sum_div, div_div, ← Finset.sum_add_distrib]
  push_cast; congr 1; ring

/-- Self-aggregation transition probability for a length-$2$ partition $\lambda$ with
$\lambda_1 < \lambda_0$. -/
theorem partitionProb_two_self_of_lt {lam : LengthPartition 2} (h : lam.parts 1 < lam.parts 0)
    (nu : LengthPartition 2) :
    partitionProb lam lam nu =
      (∑ z ∈ partitionOrbit nu,
        (boxProb lam.parts lam.parts z +
          boxProb lam.parts (box2 (lam.parts 1) (lam.parts 0)) z)) / 2 :=
  partitionProb_two_of_lt lam h nu

/-! ### Basic properties of partition transitional probabilities -/

/-- The family `partitionProb lam mu` has finite support and is unconditionally summable. -/
theorem summable_partitionProb {l : ℕ} (lam mu : LengthPartition l) :
    Summable (partitionProb lam mu) :=
  summable_of_ne_finset_zero fun _ h ↦ partitionProb_eq_zero_of_notMem_partitionSupport h

/-- In positive dimension $l \ge 1$, the partition transition probabilities sum to $1$ over
`partitionSupport lam mu`. -/
theorem sum_partitionSupport_partitionProb {l : ℕ} [NeZero l] (lam mu : LengthPartition l) :
    ∑ nu ∈ partitionSupport lam mu, partitionProb lam mu nu = 1 := by
  simp_rw [partitionProb]
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_partitionSupport_partitionAttachmentCount]
  exact div_self (Nat.cast_ne_zero.mpr (partitionTotalAttachments_pos lam mu).ne')

/-- In positive dimension $l \ge 1$, `HasSum (partitionProb lam mu) 1`. -/
theorem hasSum_partitionProb {l : ℕ} [NeZero l] (lam mu : LengthPartition l) :
    HasSum (partitionProb lam mu) 1 := by
  rw [← sum_partitionSupport_partitionProb lam mu]
  exact hasSum_sum_of_ne_finset_zero fun _ h ↦ partitionProb_eq_zero_of_notMem_partitionSupport h

/-- In positive dimension $l \ge 1$, $\sum_\nu P^\nu_{\lambda,\mu} = 1$. -/
theorem tsum_partitionProb {l : ℕ} [NeZero l] (lam mu : LengthPartition l) :
    (∑' nu, partitionProb lam mu nu) = 1 :=
  (hasSum_partitionProb lam mu).tsum_eq

/-- Symmetry of partition aggregation probabilities: $P^\nu_{\lambda,\mu} = P^\nu_{\mu,\lambda}$. -/
theorem partitionProb_comm {l : ℕ} (lam mu nu : LengthPartition l) :
    partitionProb lam mu nu = partitionProb mu lam nu := by
  rw [partitionProb_eq_sum_perm, partitionProb_eq_sum_perm]
  let invEquiv : Equiv.Perm (Fin l) ≃ Equiv.Perm (Fin l) :=
    ⟨Equiv.symm, Equiv.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
  congr 1
  · refine Fintype.sum_equiv invEquiv _ _ fun σ ↦ ?_
    refine Finset.sum_bij (fun z _ ↦ z ∘ σ.symm)
      (fun _ hz ↦ comp_mem_partitionOrbit hz _)
      (fun _ _ _ _ h ↦ funext fun i ↦ by simpa [Function.comp_apply] using congr_fun h (σ i))
      (fun z hz ↦ ⟨z ∘ σ, comp_mem_partitionOrbit hz _, by funext i; simp⟩) fun z _ ↦ ?_
    have hlam : lam.parts = (lam.parts ∘ σ.symm) ∘ σ := by funext i; simp
    have hz' : z = (z ∘ σ.symm) ∘ σ := by funext i; simp
    have h1 : attachmentCount lam.parts (mu.parts ∘ σ) z =
        attachmentCount (lam.parts ∘ σ.symm) mu.parts (z ∘ σ.symm) := by
      conv_lhs => rw [hlam, hz']
      exact attachmentCount_comp_equiv (lam.parts ∘ σ.symm) mu.parts (z ∘ σ.symm) σ
    dsimp only [invEquiv, Equiv.coe_fn_mk]; rw [h1, attachmentCount_comm]
  · refine Fintype.sum_equiv invEquiv _ _ fun σ ↦ ?_
    have hlam : lam.parts = (lam.parts ∘ σ.symm) ∘ σ := by funext i; simp
    have h1 : totalAttachments lam.parts (mu.parts ∘ σ) =
        totalAttachments (lam.parts ∘ σ.symm) mu.parts := by
      conv_lhs => rw [hlam]; exact totalAttachments_comp_equiv (lam.parts ∘ σ.symm) mu.parts σ
    dsimp only [invEquiv, Equiv.coe_fn_mk]; rw [h1, totalAttachments_comm]

/-- Largest-part range bound: if $P^\nu_{\lambda,\mu} \ne 0$ in positive dimension, then
$\max(\mu_0, \lambda_0) \le \nu_0 \le \mu_0 + \lambda_0$. -/
theorem partitionProb_ne_zero_imp_head_bounds {l : ℕ} [NeZero l]
    {lam mu nu : LengthPartition l} (h : partitionProb lam mu nu ≠ 0) :
    max (mu.parts 0) (lam.parts 0) ≤ nu.parts 0 ∧ nu.parts 0 ≤ mu.parts 0 + lam.parts 0 := by
  obtain ⟨y, hy, z, hz, hbox⟩ :=
    (partitionAggregatesTo_iff_parts lam mu nu).mp ((partitionProb_ne_zero_iff lam mu nu).mp h)
  rw [mem_partitionOrbit_iff, boxToLengthPartition_eq_iff] at hy
  obtain ⟨σ, rfl⟩ := hy
  obtain ⟨τ, hτ⟩ := exists_perm_boxToLengthPartition z
  rw [mem_partitionOrbit_iff.mp hz] at hτ
  obtain ⟨hb, _⟩ := (boxAggregatesTo_iff lam.parts (mu.parts ∘ σ) z).mp hbox
  have hz_le : ∀ i, z i ≤ nu.parts 0 := fun i ↦ by
    have hi : z i = nu.parts (τ.symm i) := by
      simpa [Function.comp_apply] using (congr_fun hτ (τ.symm i)).symm
    exact hi ▸ nu.antitone (Fin.zero_le _)
  refine ⟨max_le ?_ ?_, ?_⟩
  · exact (show mu.parts 0 = (mu.parts ∘ σ) (σ.symm 0) by simp).trans_le <|
      (le_max_right _ _).trans ((hb _).1.trans (hz_le _))
  · exact (le_max_left _ _).trans ((hb 0).1.trans (hz_le 0))
  · exact (congr_fun hτ 0).trans_le <|
      ((hb (τ 0)).2.trans (add_le_add (lam.antitone (Fin.zero_le _))
        (mu.antitone (Fin.zero_le _)))).trans_eq (add_comm _ _)

/-- If $\nu_0 \notin [\max(\mu_0, \lambda_0), \mu_0 + \lambda_0]$, then
$P^\nu_{\lambda,\mu} = 0$. -/
theorem partitionProb_eq_zero_of_head_not_mem {l : ℕ} [NeZero l]
    {lam mu nu : LengthPartition l}
    (h : ¬ (max (mu.parts 0) (lam.parts 0) ≤ nu.parts 0 ∧
      nu.parts 0 ≤ mu.parts 0 + lam.parts 0)) :
    partitionProb lam mu nu = 0 := by
  by_contra hne; exact h (partitionProb_ne_zero_imp_head_bounds hne)

/-! ### Coordinate multiplicity factorization and benchmark distributions -/

/-- One-dimensional multiplicity of overlap size $w$ for strip lengths $a, b \in \mathbb{Z}_{>0}$:
$|b - a| + 1$ for absorption $w = \max(a, b)$, $2$ for strictly longer overlaps
$\max(a, b) < w \le a + b$, and $0$ outside $[\max(a, b), a + b]$. -/
def coordAttachmentCount (a b w : ℕ+) : ℕ :=
  if max a b ≤ w ∧ w ≤ a + b then
    if w = max a b then Int.natAbs ((b : ℤ) - (a : ℤ)) + 1 else 2
  else 0

theorem coordAttachmentCount_def (a b w : ℕ+) :
    coordAttachmentCount a b w =
      if max a b ≤ w ∧ w ≤ a + b then
        if w = max a b then Int.natAbs ((b : ℤ) - (a : ℤ)) + 1 else 2
      else 0 := by rfl

private theorem coordAttachmentCount_of_bounds {a b w : ℕ+} (h : max a b ≤ w ∧ w ≤ a + b) :
    coordAttachmentCount a b w =
      if w = max a b then Int.natAbs ((b : ℤ) - (a : ℤ)) + 1 else 2 := by
  rw [coordAttachmentCount, ite_eq_iff]; exact Or.inl ⟨h, rfl⟩

private theorem coordAttachmentCount_of_not_bounds {a b w : ℕ+}
    (h : ¬ (max a b ≤ w ∧ w ≤ a + b)) : coordAttachmentCount a b w = 0 := by
  rw [coordAttachmentCount, ite_eq_iff]; exact Or.inr ⟨h, rfl⟩

/-- Coordinate factorization of `attachmentCount x y z` in arbitrary dimension $l$: when at least
one coordinate achieves full attachment $z_j = x_j + y_j$, `attachmentCount x y z` is the product
of the one-dimensional overlap multiplicities `coordAttachmentCount (x i) (y i) (z i)`. -/
theorem attachmentCount_eq_prod_coord {l : ℕ} (x y z : Fin l → ℕ+) :
    attachmentCount x y z =
      if ∃ j, z j = x j + y j then ∏ i, coordAttachmentCount (x i) (y i) (z i) else 0 := by
  split_ifs with hex
  · by_cases hbounds : ∀ i, max (x i) (y i) ≤ z i ∧ z i ≤ x i + y i
    · let S : Fin l → Finset ℤ := fun i ↦
        (Finset.Icc 0 ((x i : ℤ) + (y i : ℤ))).filter fun sᵢ ↦
          max (max (x i : ℤ) (y i : ℤ)) (max ((x i : ℤ) + (y i : ℤ) - sᵢ) sᵢ) = (z i : ℤ)
      have hfilter :
          (paramBoundaryFinset x y).filter (fun s ↦ paramResult x y s = z) =
            Fintype.piFinset S := by
        ext s; simp only [Finset.mem_filter, mem_paramBoundaryFinset_iff, Fintype.mem_piFinset, S,
          Finset.mem_Icc]
        refine ⟨fun ⟨⟨hb, _⟩, hres⟩ i ↦ ⟨hb i, ?_⟩, fun hs ↦ ?_⟩
        · simpa [coe_paramResult_int] using
            congr_arg (fun p : ℕ+ ↦ ((p : ℕ) : ℤ)) (congr_fun hres i)
        · obtain ⟨j, hj⟩ := hex; have hsj := hs j
          have hxj := (x j).pos; have hyj := (y j).pos
          have hjz : ((z j : ℕ) : ℤ) = (x j : ℤ) + (y j : ℤ) := by
            rw [hj, PNat.add_coe]; push_cast; rfl
          refine ⟨⟨fun i ↦ (hs i).1, j, by rw [hjz] at hsj; omega⟩, funext fun i ↦ ?_⟩
          rw [← PNat.coe_inj, ← Int.ofNat_inj, coe_paramResult_int]; exact (hs i).2
      rw [attachmentCount_def, hfilter, Fintype.card_piFinset]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hbi := hbounds i; rw [coordAttachmentCount_of_bounds hbi]
      split_ifs with heq
      · have hSi : S i = Finset.Icc (min (x i : ℤ) (y i : ℤ)) (max (x i : ℤ) (y i : ℤ)) := by
          ext sᵢ; have hxi := (x i).pos; have hyi := (y i).pos
          have hmax_cast : (((z i : ℕ+) : ℕ) : ℤ) = max (x i : ℤ) (y i : ℤ) := by
            rw [heq]; rcases le_total (x i) (y i) with h | h
            · simp [max_eq_right h, max_eq_right (show (x i : ℤ) ≤ (y i : ℤ) by exact_mod_cast h)]
            · simp [max_eq_left h, max_eq_left (show (y i : ℤ) ≤ (x i : ℤ) by exact_mod_cast h)]
          simp only [S, Finset.mem_filter, Finset.mem_Icc, hmax_cast]
          rcases le_total (x i : ℤ) (y i : ℤ) with hle | hle <;>
            [rw [min_eq_left hle, max_eq_right hle]; rw [min_eq_right hle, max_eq_left hle]] <;>
            omega
        rw [hSi, Int.card_Icc]; omega
      · have hgt : max (x i) (y i) < z i := lt_of_le_of_ne hbi.1 (Ne.symm heq)
        have hxi : (x i : ℕ) < (z i : ℕ) := (le_max_left _ _).trans_lt hgt
        have hyi : (y i : ℕ) < (z i : ℕ) := (le_max_right _ _).trans_lt hgt
        have hzi : (z i : ℕ) ≤ (x i : ℕ) + (y i : ℕ) := hbi.2
        have hSi : S i = {(x i : ℤ) + (y i : ℤ) - (z i : ℤ), (z i : ℤ)} := by
          ext sᵢ; simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton]; omega
        rw [hSi, Finset.card_pair (by omega)]
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp hbounds
      have h0 : attachmentCount x y z = 0 := by
        by_contra hne
        have hagg := (boxAggregatesTo_iff_attachmentCount_pos x y z).mpr (Nat.pos_of_ne_zero hne)
        exact hi₀ (((boxAggregatesTo_iff x y z).mp hagg).1 i₀)
      rw [h0, eq_comm]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (coordAttachmentCount_of_not_bounds hi₀)
  · by_contra hne
    have hagg := (boxAggregatesTo_iff_attachmentCount_pos x y z).mpr (Nat.pos_of_ne_zero hne)
    exact hex ((boxAggregatesTo_iff x y z).mp hagg).2

private def rawOrbitCount {l : ℕ} (x y₀ z₀ : Fin l → ℕ+) : ℕ :=
  ∑ y ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin l) ↦ y₀ ∘ σ),
    ∑ z ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin l) ↦ z₀ ∘ σ),
      if ∃ j, z j = x j + y j then ∏ i, coordAttachmentCount (x i) (y i) (z i) else 0

private theorem partitionAttachmentCount_eq_rawOrbitCount {l : ℕ}
    (lam mu nu : LengthPartition l) :
    partitionAttachmentCount lam mu nu = rawOrbitCount lam.parts mu.parts nu.parts := by
  rw [partitionAttachmentCount, partitionOrbit, partitionOrbit, rawOrbitCount]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦
    attachmentCount_eq_prod_coord lam.parts y z

private theorem partitionProb_eq_zero_of_sum_eq_one {l : ℕ} [NeZero l]
    (lam mu : LengthPartition l) (S : Finset (LengthPartition l))
    (hpos : ∀ s ∈ S, 0 < partitionProb lam mu s)
    (hsum : ∑ s ∈ S, partitionProb lam mu s = 1)
    {nu : LengthPartition l} (hnu : nu ∉ S) :
    partitionProb lam mu nu = 0 := by
  by_cases hmem : nu ∈ partitionSupport lam mu
  · have hsub : S ⊆ partitionSupport lam mu := fun s hs ↦ by
      rw [mem_partitionSupport_iff, ← partitionProb_ne_zero_iff]; exact (hpos s hs).ne'
    have hdiff : ∑ w ∈ partitionSupport lam mu \ S, partitionProb lam mu w = 0 := by
      have hsplit := Finset.sum_sdiff hsub (f := partitionProb lam mu)
      linarith [sum_partitionSupport_partitionProb lam mu]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦ partitionProb_nonneg lam mu w)).mp hdiff
      nu (Finset.mem_sdiff.mpr ⟨hmem, hnu⟩)
  · exact partitionProb_eq_zero_of_notMem_partitionSupport hmem

private theorem prob_mkPart2_eq {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ+} {ha : a₂ ≤ a₁} {hb : b₂ ≤ b₁}
    {hc : c₂ ≤ c₁} (hbp : b₂ < b₁) :
    partitionProb (mkPart2 a₁ a₂ ha) (mkPart2 b₁ b₂ hb) (mkPart2 c₁ c₂ hc) =
      (rawOrbitCount ![a₁, a₂] ![b₁, b₂] ![c₁, c₂] : ℝ) /
        ((4 * ((a₁ : ℕ) + (a₂ : ℕ) + (b₁ : ℕ) + (b₂ : ℕ)) : ℕ) : ℝ) := by
  rw [partitionProb, partitionAttachmentCount_eq_rawOrbitCount,
    partitionTotalAttachments_two_of_lt _ (by simpa using hbp)]
  simp only [mkPart2_parts, box2_def, mkPart2_parts_zero, mkPart2_parts_one]

/-- Probability distribution for $[3, 1] + [2, 1]$: outcomes $[5, 2], [5, 1], [4, 3], [4, 2],
[3, 3], [3, 2]$ occur with probabilities $2/14, 1/14, 2/14, 4/14, 3/14, 2/14$, and all other
partitions have probability $0$. -/
theorem partitionProb_table_four :
    let lam := mkPart2 3 1 (by decide); let mu := mkPart2 2 1 (by decide)
    let p (a b : ℕ+) (h : b ≤ a := by decide) := mkPart2 a b h
    partitionProb lam mu (p 5 2) = 2 / 14 ∧ partitionProb lam mu (p 5 1) = 1 / 14 ∧
      partitionProb lam mu (p 4 3) = 2 / 14 ∧ partitionProb lam mu (p 4 2) = 4 / 14 ∧
      partitionProb lam mu (p 3 3) = 3 / 14 ∧ partitionProb lam mu (p 3 2) = 2 / 14 ∧
      ∀ nu ∉ ({p 5 2, p 5 1, p 4 3, p 4 2, p 3 3, p 3 2} : Finset (LengthPartition 2)),
        partitionProb lam mu nu = 0 := by
  intro lam mu p
  have ev (c₁ c₂ : ℕ+) (k : ℕ) (r : ℝ) (hc : c₂ ≤ c₁ := by decide)
      (hk : rawOrbitCount ![3, 1] ![2, 1] ![c₁, c₂] = k := by decide)
      (hr : (k : ℝ) / 28 = r := by norm_num) : partitionProb lam mu (p c₁ c₂ hc) = r := by
    rw [prob_mkPart2_eq (by decide), hk]; exact (by norm_num : _ = (k : ℝ) / 28).trans hr
  have p1 := ev 5 2 4 (2 / 14); have p2 := ev 5 1 2 (1 / 14)
  have p3 := ev 4 3 4 (2 / 14); have p4 := ev 4 2 8 (4 / 14)
  have p5 := ev 3 3 6 (3 / 14); have p6 := ev 3 2 4 (2 / 14)
  refine ⟨p1, p2, p3, p4, p5, p6, fun _ hnu ↦
    partitionProb_eq_zero_of_sum_eq_one _ _ _ ?_ ?_ hnu⟩
  · intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  · repeat rw [Finset.sum_insert (by simp [p])]
    rw [Finset.sum_singleton, p1, p2, p3, p4, p5, p6]; norm_num

/-- Probability distribution for $[4, 2] + [3, 1]$: outcomes $[7, 3], [7, 2], [6, 3], [5, 5],
[5, 4], [5, 3], [4, 3]$ occur with probabilities $1/10, 1/10, 1/10, 1/10, 3/10, 2/10, 1/10$, and
all other partitions have probability $0$. -/
theorem partitionProb_table_five :
    let lam := mkPart2 4 2 (by decide); let mu := mkPart2 3 1 (by decide)
    let p (a b : ℕ+) (h : b ≤ a := by decide) := mkPart2 a b h
    partitionProb lam mu (p 7 3) = 1 / 10 ∧ partitionProb lam mu (p 7 2) = 1 / 10 ∧
      partitionProb lam mu (p 6 3) = 1 / 10 ∧ partitionProb lam mu (p 5 5) = 1 / 10 ∧
      partitionProb lam mu (p 5 4) = 3 / 10 ∧ partitionProb lam mu (p 5 3) = 2 / 10 ∧
      partitionProb lam mu (p 4 3) = 1 / 10 ∧
      ∀ nu ∉ ({p 7 3, p 7 2, p 6 3, p 5 5, p 5 4, p 5 3, p 4 3} : Finset (LengthPartition 2)),
        partitionProb lam mu nu = 0 := by
  intro lam mu p
  have ev (c₁ c₂ : ℕ+) (k : ℕ) (r : ℝ) (hc : c₂ ≤ c₁ := by decide)
      (hk : rawOrbitCount ![4, 2] ![3, 1] ![c₁, c₂] = k := by decide)
      (hr : (k : ℝ) / 40 = r := by norm_num) : partitionProb lam mu (p c₁ c₂ hc) = r := by
    rw [prob_mkPart2_eq (by decide), hk]; exact (by norm_num : _ = (k : ℝ) / 40).trans hr
  have p1 := ev 7 3 4 (1 / 10); have p2 := ev 7 2 4 (1 / 10)
  have p3 := ev 6 3 4 (1 / 10); have p4 := ev 5 5 4 (1 / 10)
  have p5 := ev 5 4 12 (3 / 10); have p6 := ev 5 3 8 (2 / 10); have p7 := ev 4 3 4 (1 / 10)
  refine ⟨p1, p2, p3, p4, p5, p6, p7, fun _ hnu ↦
    partitionProb_eq_zero_of_sum_eq_one _ _ _ ?_ ?_ hnu⟩
  · intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  · repeat rw [Finset.sum_insert (by simp [p])]
    rw [Finset.sum_singleton, p1, p2, p3, p4, p5, p6, p7]; norm_num

/-- Probability distribution for $[4, 2] + [4, 1]$: outcomes $[8, 3], [8, 2], [7, 3], [6, 5],
[6, 4], [6, 3], [5, 5], [5, 4], [5, 3], [4, 3]$ occur with probabilities $2/22, 2/22, 2/22, 2/22,
4/22, 2/22, 2/22, 3/22, 2/22, 1/22$, and all other partitions have probability $0$. -/
theorem partitionProb_table_six :
    let lam := mkPart2 4 2 (by decide); let mu := mkPart2 4 1 (by decide)
    let p (a b : ℕ+) (h : b ≤ a := by decide) := mkPart2 a b h
    partitionProb lam mu (p 8 3) = 2 / 22 ∧ partitionProb lam mu (p 8 2) = 2 / 22 ∧
      partitionProb lam mu (p 7 3) = 2 / 22 ∧ partitionProb lam mu (p 6 5) = 2 / 22 ∧
      partitionProb lam mu (p 6 4) = 4 / 22 ∧ partitionProb lam mu (p 6 3) = 2 / 22 ∧
      partitionProb lam mu (p 5 5) = 2 / 22 ∧ partitionProb lam mu (p 5 4) = 3 / 22 ∧
      partitionProb lam mu (p 5 3) = 2 / 22 ∧ partitionProb lam mu (p 4 3) = 1 / 22 ∧
      ∀ nu ∉ ({p 8 3, p 8 2, p 7 3, p 6 5, p 6 4, p 6 3, p 5 5, p 5 4, p 5 3,
          p 4 3} : Finset (LengthPartition 2)), partitionProb lam mu nu = 0 := by
  intro lam mu p
  have ev (c₁ c₂ : ℕ+) (k : ℕ) (r : ℝ) (hc : c₂ ≤ c₁ := by decide)
      (hk : rawOrbitCount ![4, 2] ![4, 1] ![c₁, c₂] = k := by decide)
      (hr : (k : ℝ) / 44 = r := by norm_num) : partitionProb lam mu (p c₁ c₂ hc) = r := by
    rw [prob_mkPart2_eq (by decide), hk]; exact (by norm_num : _ = (k : ℝ) / 44).trans hr
  have p1 := ev 8 3 4 (2 / 22); have p2 := ev 8 2 4 (2 / 22)
  have p3 := ev 7 3 4 (2 / 22); have p4 := ev 6 5 4 (2 / 22)
  have p5 := ev 6 4 8 (4 / 22); have p6 := ev 6 3 4 (2 / 22)
  have p7 := ev 5 5 4 (2 / 22); have p8 := ev 5 4 6 (3 / 22)
  have p9 := ev 5 3 4 (2 / 22); have p10 := ev 4 3 2 (1 / 22)
  refine ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, fun _ hnu ↦
    partitionProb_eq_zero_of_sum_eq_one _ _ _ ?_ ?_ hnu⟩
  · intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  · repeat rw [Finset.sum_insert (by simp [p])]
    rw [Finset.sum_singleton, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]; norm_num

/-- Total number of attachments in the three-dimensional self-aggregation $[3, 1, 1] + [3, 1, 1]$
is $58 + 66 + 66 = 190$. -/
theorem partitionTotalAttachments_three_one_one :
    partitionTotalAttachments (mkPart3 3 1 1 (by decide) (by decide))
      (mkPart3 3 1 1 (by decide) (by decide)) = 190 := by
  rw [partitionTotalAttachments, partitionOrbit_three_one_one]
  repeat rw [Finset.sum_insert (by simp)]
  rw [Finset.sum_singleton]
  simp only [mkPart3_parts, totalAttachments_three, box3_zero, box3_one, box3_two]; decide

/-- Probability distribution for the three-dimensional self-aggregation $[3, 1, 1] + [3, 1, 1]$:
the $14$ outcomes have probabilities $8/190, 8/190, 2/190, 8/190, 8/190, 16/190, 8/190, 48/190,
24/190, 8/190, 8/190, 36/190, 4/190, 4/190$, and all other partitions have probability $0$. -/
theorem partitionProb_table_seven :
    let p (a b c : ℕ+) (h1 : b ≤ a := by decide) (h2 : c ≤ b := by decide) := mkPart3 a b c h1 h2
    let lam := p 3 1 1
    partitionProb lam lam (p 6 2 2) = 8 / 190 ∧ partitionProb lam lam (p 6 2 1) = 8 / 190 ∧
      partitionProb lam lam (p 6 1 1) = 2 / 190 ∧ partitionProb lam lam (p 5 2 2) = 8 / 190 ∧
      partitionProb lam lam (p 5 2 1) = 8 / 190 ∧ partitionProb lam lam (p 4 4 2) = 16 / 190 ∧
      partitionProb lam lam (p 4 4 1) = 8 / 190 ∧ partitionProb lam lam (p 4 3 2) = 48 / 190 ∧
      partitionProb lam lam (p 4 3 1) = 24 / 190 ∧ partitionProb lam lam (p 4 2 2) = 8 / 190 ∧
      partitionProb lam lam (p 4 2 1) = 8 / 190 ∧ partitionProb lam lam (p 3 3 2) = 36 / 190 ∧
      partitionProb lam lam (p 3 2 2) = 4 / 190 ∧ partitionProb lam lam (p 3 2 1) = 4 / 190 ∧
      ∀ nu ∉ ({p 6 2 2, p 6 2 1, p 6 1 1, p 5 2 2, p 5 2 1, p 4 4 2, p 4 4 1, p 4 3 2, p 4 3 1,
          p 4 2 2, p 4 2 1, p 3 3 2, p 3 2 2, p 3 2 1} : Finset (LengthPartition 3)),
        partitionProb lam lam nu = 0 := by
  intro p lam
  have ev (c₁ c₂ c₃ : ℕ+) (k : ℕ) (r : ℝ) (h1 : c₂ ≤ c₁ := by decide) (h2 : c₃ ≤ c₂ := by decide)
      (hk : rawOrbitCount ![3, 1, 1] ![3, 1, 1] ![c₁, c₂, c₃] = k := by decide)
      (hr : (k : ℝ) / 190 = r := by norm_num) : partitionProb lam lam (p c₁ c₂ c₃ h1 h2) = r := by
    rw [partitionProb, partitionAttachmentCount_eq_rawOrbitCount,
      partitionTotalAttachments_three_one_one]
    simp only [lam, p, mkPart3_parts, box3_def]; rw [hk]; exact hr
  have q1 := ev 6 2 2 8 (8 / 190); have q2 := ev 6 2 1 8 (8 / 190)
  have q3 := ev 6 1 1 2 (2 / 190); have q4 := ev 5 2 2 8 (8 / 190)
  have q5 := ev 5 2 1 8 (8 / 190); have q6 := ev 4 4 2 16 (16 / 190)
  have q7 := ev 4 4 1 8 (8 / 190); have q8 := ev 4 3 2 48 (48 / 190)
  have q9 := ev 4 3 1 24 (24 / 190); have q10 := ev 4 2 2 8 (8 / 190)
  have q11 := ev 4 2 1 8 (8 / 190); have q12 := ev 3 3 2 36 (36 / 190)
  have q13 := ev 3 2 2 4 (4 / 190); have q14 := ev 3 2 1 4 (4 / 190)
  refine ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14,
    fun _ hnu ↦ partitionProb_eq_zero_of_sum_eq_one _ _ _ ?_ ?_ hnu⟩
  · intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> linarith
  · repeat rw [Finset.sum_insert (by simp [p])]
    rw [Finset.sum_singleton, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14]
    norm_num

end Papers.arxiv_2312_03168
