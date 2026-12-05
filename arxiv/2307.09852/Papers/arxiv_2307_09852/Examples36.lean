module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamari Nakic, "A few more Hadamard
   Partitioned Difference Families", arXiv:2307.09852, https://arxiv.org/abs/2307.09852.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Holomorph.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Subgroup.Center
public import Papers.arxiv_2307_09852.DefsAndTwoBlocks

import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Nine Non-Isomorphic Order-36 Groups with `(36, [3, 9, 24], 18)`-HPDFs

Formalization of Subsection 6.2 (`\label{36}`) of Anamari Nakić, *A few more Hadamard Partitioned
Difference Families* (`arXiv:2307.09852v1`) under standard Lean axioms.

We construct all nine non-isomorphic groups of order $36$ listed in Subsection 6.2, prove that
each admits a `(36, [3, 9, 24], 18)`-HPDF (both in indexed `IsMulHPDF`/`IsHPDF` form and as a
`Finpartition` via `IsMulHPDFOfSizes`/`IsHPDFOfSizes`), exhibit an explicit isomorphism between the
two descriptions of the ninth group
($\mathbb{Z}_2 \times (\mathbb{Z}_3^2 \rtimes \mathbb{Z}_2)$ and
$\mathbb{Z}_2 \times (\mathbb{Z}_3 \rtimes D_6)$), and prove all $\binom{9}{2} = 36$ pairwise
non-isomorphisms via the isomorphism invariant `(Nat.card (Subgroup.center G), #{g ≠ 1 | g^2 = 1})`.

## Main declarations

- **Fast verification & signature helpers**: `groupSignature`, `groupSignature_congr`,
  `not_mulEquiv_of_groupSignature_ne`.
- **The nine order-36 groups and HPDFs**:
  1. `Group1` ($\mathbb{Z}_6 \times \mathbb{Z}_6$): `isHPDF_group1`, `isMulHPDF_group1`.
  2. `Group2` ($\mathbb{Z}_3 \times \mathbb{Z}_{12}$): `isHPDF_group2`, `isMulHPDF_group2`.
  3. `Group3` ($\mathbb{Z}_3 \times Q_{12}$): `isMulHPDF_group3`.
  4. `Group4` ($D_6 \times D_6$): `isMulHPDF_group4`.
  5. `Group5` ($\mathbb{Z}_6 \times D_6$): `isMulHPDF_group5`.
  6. `Group6` ($\mathbb{Z}_3 \times A_4$): `isMulHPDF_group6`.
  7. `Group7` ($\mathbb{Z}_3 \rtimes Q_{12}$): `isMulHPDF_group7`.
  8. `Group8` ($\mathbb{Z}_3^2 \rtimes \mathbb{Z}_4$): `isMulHPDF_group8`.
  9. `Group9` ($\mathbb{Z}_2 \times (\mathbb{Z}_3^2 \rtimes \mathbb{Z}_2)$) and `Group9Alt`
     ($\mathbb{Z}_2 \times (\mathbb{Z}_3 \rtimes D_6)$): `group9Iso`, `isMulHPDF_group9`,
     `isMulHPDF_group9Alt`.
- **Pairwise non-isomorphisms**: `Order36Group`, `order36Group_pairwise_not_mulEquiv`,
  `nineOrder36HPDFs`.

## Source correspondence

- `main.tex`: Section 6 (`main.tex:466-472`) for defining
  relations of $D_{2n}$ and $Q_{4n}$, and Subsection 6.2 (`\label{36}`, `main.tex:531-616`) for
  the nine order-36 groups and explicit blocks of the first five (minor LaTeX opening-brace
  typos at `main.tex:547,563,580,611` are read as ordered pairs), together with verified
  explicit witnesses for the remaining four groups.
-/

@[expose] public section

namespace Papers.arxiv_2307_09852

open Finset

section Helpers

private def prodEquivFin {A B : Type*} {m n : ℕ} (eA : Fin m ≃ A) (eB : Fin n ≃ B) :
    Fin (m * n) ≃ A × B :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr eA eB)

private def finZModEquiv (n : ℕ) [NeZero n] : Fin n ≃ Multiplicative (ZMod n) :=
  (ZMod.finEquiv n).toEquiv.trans Multiplicative.ofAdd

private def join39 {α : Type*} (fA : Fin 3 → α) (fB : Fin 9 → α) : Fin 12 → α :=
  fun i ↦ if h : i.val < 3 then fA ⟨i.val, h⟩ else fB ⟨i.val - 3, by omega⟩

private lemma join39_cast3 {α : Type*} (fA : Fin 3 → α) (fB : Fin 9 → α) (i : Fin 3) :
    join39 fA fB ⟨i.val, by omega⟩ = fA i := by simp [join39, i.isLt]

private lemma join39_add3 {α : Type*} (fA : Fin 3 → α) (fB : Fin 9 → α) (j : Fin 9) :
    join39 fA fB ⟨j.val + 3, by omega⟩ = fB j := by
  have h : ¬ j.val + 3 < 3 := by omega
  simp [join39, h]

private lemma image_univ_fin3_eq {α : Type*} [DecidableEq α] (e : Fin 36 ≃ α)
    (f : Fin 3 → Fin 36) (a : Fin 3 → α) (ha : ∀ i, e (f i) = a i) :
    ({a 0, a 1, a 2} : Finset α) = Finset.univ.image (fun i ↦ e (f i)) := by
  ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl) <;> [exact ⟨0, ha 0⟩; exact ⟨1, ha 1⟩; exact ⟨2, ha 2⟩]
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [ha]

private lemma image_univ_fin9_eq {α : Type*} [DecidableEq α] (e : Fin 36 ≃ α)
    (f : Fin 9 → Fin 36) (b : Fin 9 → α) (hb : ∀ j, e (f j) = b j) :
    ({b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8} : Finset α) =
      Finset.univ.image (fun j ↦ e (f j)) := by
  ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      [exact ⟨0, hb 0⟩; exact ⟨1, hb 1⟩; exact ⟨2, hb 2⟩; exact ⟨3, hb 3⟩; exact ⟨4, hb 4⟩;
        exact ⟨5, hb 5⟩; exact ⟨6, hb 6⟩; exact ⟨7, hb 7⟩; exact ⟨8, hb 8⟩]
  · rintro ⟨j, rfl⟩; fin_cases j <;> simp [hb]

private lemma vec3_eq_snoc_pair {α : Type*} [Fintype α] [DecidableEq α] (A B : Finset α) :
    ![A, B, Finset.univ \ (A ∪ B)] =
      Fin.snoc (![A, B] : Fin 2 → Finset α)
        (Finset.univ \ Finset.univ.biUnion (![A, B] : Fin 2 → Finset α)) := by
  have hU : Finset.univ.biUnion (![A, B] : Fin 2 → Finset α) = A ∪ B := by
    ext x; simp [Fin.exists_fin_two]
  ext i x; fin_cases i <;> simp [hU]

private def fin36Op {G : Type*} [Group G] (e : Fin 36 ≃ G) (i j : Fin 36) : Fin 36 :=
  e.symm (e i * (e j)⁻¹)

private lemma mulDiffCount_image_univ_fin {G : Type*} [Group G] [DecidableEq G] {n : ℕ}
    (e : Fin 36 ≃ G) (op : Fin 36 → Fin 36 → Fin 36)
    (hop : ∀ i j, e (op i j) = e i * (e j)⁻¹)
    (f : Fin n → Fin 36) (hf : Function.Injective f) (m : Fin 36) :
    Finset.mulDiffCount (Finset.univ.image (fun i ↦ e (f i)))
        (Finset.univ.image (fun i ↦ e (f i))) (e m) =
      #((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ op (f p.1) (f p.2) = m) := by
  rw [Finset.mulDiffCount_def]; symm
  refine Finset.card_bij (fun p _ ↦ (e (f p.1), e (f p.2))) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp; rw [mem_filter] at hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_univ i),
      mem_image_of_mem _ (mem_univ j)⟩, ?_⟩
    rw [← hop, hp.2]
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; injection h with h₁ h₂
    exact Prod.ext (hf (e.injective h₁)) (hf (e.injective h₂))
  · rintro ⟨a, b⟩ hp; rw [mem_filter, mem_product, mem_image, mem_image] at hp
    rcases hp.1.1 with ⟨i, -, rfl⟩; rcases hp.1.2 with ⟨j, -, rfl⟩
    exact ⟨(i, j), mem_filter.mpr ⟨mem_univ _, e.injective (by rw [hop]; exact hp.2)⟩, rfl⟩

private lemma isMulHPDF_threeNineTwentyFour_of_fin36 {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (e : Fin 36 ≃ G) (op : Fin 36 → Fin 36 → Fin 36)
    (hop : ∀ i j, e (op i j) = e i * (e j)⁻¹) (hi₀ : e 0 = 1)
    (A B : Finset G) (fA : Fin 3 → Fin 36) (fB : Fin 9 → Fin 36)
    (hA : A = Finset.univ.image (fun i ↦ e (fA i)))
    (hB : B = Finset.univ.image (fun j ↦ e (fB j)))
    (hUcard : #(Finset.univ.image (join39 fA fB)) = 12)
    (hcounts : ∀ m : Fin 36, m ≠ 0 →
      (#((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p ↦ op (fA p.1) (fA p.2) = m) +
        #((Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p ↦ op (fB p.1) (fB p.2) = m) +
        #((Finset.univ : Finset (Fin 12 × Fin 12)).filter fun p ↦
          op (join39 fA fB p.1) (join39 fA fB p.2) = m)) = 6) :
    IsMulHPDF ![3, 9, 24] 18 ![A, B, Finset.univ \ (A ∪ B)] := by
  have hcardG : Fintype.card G = 2 * 18 := by rw [← Fintype.card_congr e]; simp
  have hinjU : Function.Injective (join39 fA fB) := by
    have hinj := Finset.card_image_iff.mp
      (hUcard.trans (by simp : (12 : ℕ) = #(Finset.univ : Finset (Fin 12))))
    intro x y hxy; exact hinj (by simp) (by simp) hxy
  have hinjA : Function.Injective fA := fun i₁ i₂ h ↦ by
    have h1 := congrArg Fin.val (hinjU (by simpa [join39_cast3] using h :
      join39 fA fB ⟨i₁.val, by omega⟩ = join39 fA fB ⟨i₂.val, by omega⟩))
    exact Fin.ext (by simpa using h1)
  have hinjB : Function.Injective fB := fun j₁ j₂ h ↦ by
    have h1 := congrArg Fin.val (hinjU (by simpa [join39_add3] using h :
      join39 fA fB ⟨j₁.val + 3, by omega⟩ = join39 fA fB ⟨j₂.val + 3, by omega⟩))
    dsimp only at h1; exact Fin.ext (by omega)
  have hinj_eA : Function.Injective (fun i ↦ e (fA i)) := e.injective.comp hinjA
  have hinj_eB : Function.Injective (fun j ↦ e (fB j)) := e.injective.comp hinjB
  have hcardA : #A = 3 := by rw [hA, Finset.card_image_of_injective _ hinj_eA, card_fin]
  have hcardB : #B = 9 := by rw [hB, Finset.card_image_of_injective _ hinj_eB, card_fin]
  have hneA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hneB : B.Nonempty := Finset.card_pos.mp (by omega)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    rw [hA, mem_image] at hxA; rw [hB, mem_image] at hxB
    rcases hxA with ⟨i, -, rfl⟩; rcases hxB with ⟨j, -, hij⟩
    have h1 : join39 fA fB ⟨i.val, by omega⟩ = join39 fA fB ⟨j.val + 3, by omega⟩ := by
      rw [join39_cast3, join39_add3]; exact e.injective hij.symm
    have h2 := congrArg Fin.val (hinjU h1); dsimp only at h2; omega
  have hAB : A ∪ B = Finset.univ.image (fun k ↦ e (join39 fA fB k)) := by
    ext x; simp only [mem_union, hA, hB, mem_image, mem_univ, true_and]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨⟨i.val, by omega⟩, by rw [join39_cast3]⟩
      · exact ⟨⟨j.val + 3, by omega⟩, by rw [join39_add3]⟩
    · rintro ⟨k, rfl⟩; by_cases hk : k.val < 3
      · left; exact ⟨⟨k.val, hk⟩, by simp [join39, hk]⟩
      · right; exact ⟨⟨k.val - 3, by omega⟩, by simp [join39, hk]⟩
  have hU_eq : Finset.univ.biUnion (![A, B] : Fin 2 → Finset G) =
      Finset.univ.image (fun k ↦ e (join39 fA fB k)) := by
    rw [← hAB]; ext x; simp [Fin.exists_fin_two]
  have hsnoc_k : Fin.snoc (![3, 9] : Fin 2 → ℕ) (2 * 18 - ∑ i : Fin 2, ![3, 9] i) =
      ![3, 9, 24] := by ext i; fin_cases i <;> decide
  rw [vec3_eq_snoc_pair, ← hsnoc_k, isMulHPDF_snoc_sdiff_iff hcardG
    (fun i ↦ by fin_cases i <;> simpa using ‹_›)
    (fun i ↦ by
      fin_cases i
      · exact hneA
      · exact hneB)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | exact hdisj | exact hdisj.symm)
    (by decide) (by decide)]
  intro g hg
  have hm : e.symm g ≠ 0 := fun h0 ↦ hg (by rw [← e.apply_symm_apply g, h0, hi₀])
  have hg_eq : g = e (e.symm g) := (e.apply_symm_apply g).symm
  rw [hg_eq, Fin.sum_univ_two, hU_eq]; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hA, hB, mulDiffCount_image_univ_fin e op hop fA hinjA,
    mulDiffCount_image_univ_fin e op hop fB hinjB,
    mulDiffCount_image_univ_fin e op hop (join39 fA fB) hinjU]
  exact hcounts (e.symm g) hm

private lemma isMulHPDFOfSizes_threeNineTwentyFour {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {B : Fin 3 → Finset G} (hB : IsMulHPDF ![3, 9, 24] 18 B) :
    IsMulHPDFOfSizes {3, 9, 24} 18 hB.1.toFinpartition := by
  have h := hB.isMulHPDFOfSizes_toFinpartition
  rwa [show (List.ofFn ![3, 9, 24] : Multiset ℕ) = {3, 9, 24} by decide] at h

/-- The pair `(Nat.card (Subgroup.center G), #{g : G | g ≠ 1 ∧ g ^ 2 = 1})` serving as a
complete isomorphism invariant distinguishing all nine order-36 groups. -/
noncomputable def groupSignature (G : Type*) [Group G] [Fintype G] [DecidableEq G] : ℕ × ℕ :=
  (Nat.card (Subgroup.center G), #((Finset.univ : Finset G).filter fun g ↦ g ≠ 1 ∧ g ^ 2 = 1))

/-- Definitional unfolding of `groupSignature`. -/
lemma groupSignature_def (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    groupSignature G =
      (Nat.card (Subgroup.center G),
        #((Finset.univ : Finset G).filter fun g ↦ g ≠ 1 ∧ g ^ 2 = 1)) := rfl

/-- Any group isomorphism preserves `groupSignature`. -/
theorem groupSignature_congr {G H : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Group H] [Fintype H] [DecidableEq H] (e : G ≃* H) :
    groupSignature G = groupSignature H := by
  refine Prod.ext (Nat.card_congr (Subgroup.centerCongr e).toEquiv) ?_
  refine Finset.card_bij (fun g _ ↦ e g) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro g hg; rw [mem_filter] at hg
    refine mem_filter.mpr ⟨mem_univ _, fun h ↦ hg.2.1 (e.injective (by simpa using h)), ?_⟩
    rw [← map_pow, hg.2.2, map_one]
  · intro h hh; rw [mem_filter] at hh
    refine ⟨e.symm h, mem_filter.mpr ⟨mem_univ _, fun h1 ↦ hh.2.1 (by
      simpa using congrArg e h1), ?_⟩, e.apply_symm_apply h⟩
    rw [← map_pow, hh.2.2, map_one]

/-- Non-equal `groupSignature` implies `IsEmpty (G ≃* H)`. -/
theorem not_mulEquiv_of_groupSignature_ne {G H : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Group H] [Fintype H] [DecidableEq H] (h : groupSignature G ≠ groupSignature H) :
    IsEmpty (G ≃* H) :=
  ⟨fun e ↦ h (groupSignature_congr e)⟩

private lemma card_involutions_of_fin36 {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (e : Fin 36 ≃ G) (op : Fin 36 → Fin 36 → Fin 36)
    (hop : ∀ i j, e (op i j) = e i * (e j)⁻¹) (hi₀ : e 0 = 1) :
    #((Finset.univ : Finset G).filter fun g ↦ g ≠ 1 ∧ g ^ 2 = 1) =
      #((Finset.univ : Finset (Fin 36)).filter fun k ↦ k ≠ 0 ∧ op 0 k = k) := by
  refine Finset.card_bij (fun g _ ↦ e.symm g) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
  · intro g hg; rw [mem_filter] at hg
    refine mem_filter.mpr ⟨mem_univ _, fun h0 ↦ hg.2.1 (by rw [← e.apply_symm_apply g, h0, hi₀]),
      ?_⟩
    have hinv : (e (e.symm g))⁻¹ = e (e.symm g) := by
      rw [e.apply_symm_apply, inv_eq_iff_mul_eq_one, ← sq, hg.2.2]
    exact e.injective (by rw [hop 0, hi₀, one_mul, hinv])
  · intro k hk; rw [mem_filter] at hk
    refine ⟨e k, mem_filter.mpr ⟨mem_univ _, fun h1 ↦ hk.2.1 (e.injective (h1.trans hi₀.symm)),
      ?_⟩, e.symm_apply_apply k⟩
    have hinv : e k = (e k)⁻¹ := by
      calc e k = e (op 0 k) := by rw [hk.2.2]
        _ = e 0 * (e k)⁻¹ := hop 0 k
        _ = (e k)⁻¹ := by rw [hi₀, one_mul]
    rw [sq, mul_eq_one_iff_eq_inv.mpr hinv]

end Helpers

section Group1

/-! ### 1. Group 1: $\mathbb{Z}_6 \times \mathbb{Z}_6$ -/

/-- Multiplicative realization of Group 1, $\mathbb{Z}_6 \times \mathbb{Z}_6$. -/
abbrev Group1 : Type := Multiplicative (ZMod 6 × ZMod 6)

/-- First block $A$ of size $3$ in $\mathbb{Z}_6 \times \mathbb{Z}_6$. -/
def group1A : Finset (ZMod 6 × ZMod 6) := {(1, 1), (1, 3), (1, 5)}

/-- Second block $B$ of size $9$ in $\mathbb{Z}_6 \times \mathbb{Z}_6$. -/
def group1B : Finset (ZMod 6 × ZMod 6) :=
  {(0, 2), (0, 3), (1, 4), (2, 0), (2, 5), (3, 4), (4, 1), (4, 4), (5, 4)}

/-- Complement block $C = G \setminus (A \cup B)$ of size $24$ in
$\mathbb{Z}_6 \times \mathbb{Z}_6$. -/
def group1C : Finset (ZMod 6 × ZMod 6) := Finset.univ \ (group1A ∪ group1B)

/-- The 3-block partition `![A, B, C]` of $\mathbb{Z}_6 \times \mathbb{Z}_6$. -/
def group1Blocks : Fin 3 → Finset (ZMod 6 × ZMod 6) := ![group1A, group1B, group1C]

/-- Multiplicative image of `group1Blocks` in `Multiplicative (ZMod 6 × ZMod 6)`. -/
def group1MulBlocks : Fin 3 → Finset Group1 :=
  fun i ↦ (group1Blocks i).map Multiplicative.ofAdd.toEmbedding

private def group1Equiv : Fin 36 ≃ Group1 :=
  (prodEquivFin (ZMod.finEquiv 6).toEquiv (ZMod.finEquiv 6).toEquiv).trans
    Multiplicative.ofAdd

private def group1IdxA : Fin 3 → Fin 36 := ![7, 9, 11]
private def group1IdxB : Fin 9 → Fin 36 := ![2, 3, 10, 12, 17, 22, 25, 28, 34]

private lemma mulBlocks_vec3 {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) :
    (fun i : Fin 3 ↦ (![A, B, Finset.univ \ (A ∪ B)] i).map Multiplicative.ofAdd.toEmbedding) =
      ![A.map Multiplicative.ofAdd.toEmbedding, B.map Multiplicative.ofAdd.toEmbedding,
        Finset.univ \ (A.map Multiplicative.ofAdd.toEmbedding ∪
          B.map Multiplicative.ofAdd.toEmbedding)] := by
  ext i x; fin_cases i <;> simp

/-- Multiplicative `(36, [3, 9, 24], 18)`-HPDF in `Multiplicative (ZMod 6 × ZMod 6)`. -/
theorem isMulHPDF_group1 : IsMulHPDF ![3, 9, 24] 18 group1MulBlocks := by
  change IsMulHPDF ![3, 9, 24] 18
    (fun i ↦ (![group1A, group1B, Finset.univ \ (group1A ∪ group1B)] i).map
      Multiplicative.ofAdd.toEmbedding)
  rw [mulBlocks_vec3]
  let m (x y : ZMod 6) : Group1 := Multiplicative.ofAdd (x, y)
  refine isMulHPDF_threeNineTwentyFour_of_fin36 group1Equiv (fin36Op group1Equiv)
    (fun i j ↦ group1Equiv.apply_symm_apply _) (by decide)
    _ _ group1IdxA group1IdxB ?_ ?_ (by decide) (by decide)
  · simpa [group1A, map_insert, map_singleton] using image_univ_fin3_eq group1Equiv group1IdxA
      ![m 1 1, m 1 3, m 1 5] (by decide)
  · simpa [group1B, map_insert, map_singleton] using image_univ_fin9_eq group1Equiv group1IdxB
      ![m 0 2, m 0 3, m 1 4, m 2 0, m 2 5, m 3 4, m 4 1, m 4 4, m 5 4] (by decide)

/-- Additive `(36, [3, 9, 24], 18)`-HPDF in `ZMod 6 × ZMod 6`. -/
theorem isHPDF_group1 : IsHPDF ![3, 9, 24] 18 group1Blocks :=
  isMulHPDF_map_ofAdd_iff.mp isMulHPDF_group1

/-- `Finpartition` form of the `(36, [3, 9, 24], 18)`-HPDF in `ZMod 6 × ZMod 6`. -/
theorem isHPDFOfSizes_group1 :
    IsHPDFOfSizes {3, 9, 24} 18 isHPDF_group1.1.toFinpartition := by
  have h := isHPDF_group1.isHPDFOfSizes_toFinpartition
  rwa [show (List.ofFn ![3, 9, 24] : Multiset ℕ) = {3, 9, 24} by decide] at h

/-- `Finpartition` form of the `(36, [3, 9, 24], 18)`-HPDF in `Group1`. -/
theorem isMulHPDFOfSizes_group1 :
    IsMulHPDFOfSizes {3, 9, 24} 18 isMulHPDF_group1.1.toFinpartition :=
  isMulHPDFOfSizes_threeNineTwentyFour isMulHPDF_group1

end Group1

section Group2

/-! ### 2. Group 2: $\mathbb{Z}_3 \times \mathbb{Z}_{12}$ -/

/-- Multiplicative realization of Group 2, $\mathbb{Z}_3 \times \mathbb{Z}_{12}$. -/
abbrev Group2 : Type := Multiplicative (ZMod 3 × ZMod 12)

/-- First block $A$ of size $3$ in $\mathbb{Z}_3 \times \mathbb{Z}_{12}$. -/
def group2A : Finset (ZMod 3 × ZMod 12) := {(1, 1), (1, 5), (1, 9)}

/-- Second block $B$ of size $9$ in $\mathbb{Z}_3 \times \mathbb{Z}_{12}$. -/
def group2B : Finset (ZMod 3 × ZMod 12) :=
  {(0, 2), (0, 3), (0, 4), (1, 2), (1, 8), (1, 11), (2, 0), (2, 2), (2, 7)}

/-- Complement block $C = G \setminus (A \cup B)$ of size $24$ in
$\mathbb{Z}_3 \times \mathbb{Z}_{12}$. -/
def group2C : Finset (ZMod 3 × ZMod 12) := Finset.univ \ (group2A ∪ group2B)

/-- The 3-block partition `![A, B, C]` of $\mathbb{Z}_3 \times \mathbb{Z}_{12}$. -/
def group2Blocks : Fin 3 → Finset (ZMod 3 × ZMod 12) := ![group2A, group2B, group2C]

/-- Multiplicative image of `group2Blocks` in `Multiplicative (ZMod 3 × ZMod 12)`. -/
def group2MulBlocks : Fin 3 → Finset Group2 :=
  fun i ↦ (group2Blocks i).map Multiplicative.ofAdd.toEmbedding

private def group2Equiv : Fin 36 ≃ Group2 :=
  (prodEquivFin (ZMod.finEquiv 3).toEquiv (ZMod.finEquiv 12).toEquiv).trans Multiplicative.ofAdd

private def group2IdxA : Fin 3 → Fin 36 := ![13, 17, 21]
private def group2IdxB : Fin 9 → Fin 36 := ![2, 3, 4, 14, 20, 23, 24, 26, 31]

/-- Multiplicative `(36, [3, 9, 24], 18)`-HPDF in `Multiplicative (ZMod 3 × ZMod 12)`. -/
theorem isMulHPDF_group2 : IsMulHPDF ![3, 9, 24] 18 group2MulBlocks := by
  change IsMulHPDF ![3, 9, 24] 18
    (fun i ↦ (![group2A, group2B, Finset.univ \ (group2A ∪ group2B)] i).map
      Multiplicative.ofAdd.toEmbedding)
  rw [mulBlocks_vec3]
  let m (x : ZMod 3) (y : ZMod 12) : Group2 := Multiplicative.ofAdd (x, y)
  refine isMulHPDF_threeNineTwentyFour_of_fin36 group2Equiv (fin36Op group2Equiv)
    (fun i j ↦ group2Equiv.apply_symm_apply _) (by decide)
    _ _ group2IdxA group2IdxB ?_ ?_ (by decide) (by decide)
  · simpa [group2A, map_insert, map_singleton] using image_univ_fin3_eq group2Equiv group2IdxA
      ![m 1 1, m 1 5, m 1 9] (by decide)
  · simpa [group2B, map_insert, map_singleton] using image_univ_fin9_eq group2Equiv group2IdxB
      ![m 0 2, m 0 3, m 0 4, m 1 2, m 1 8, m 1 11, m 2 0, m 2 2, m 2 7] (by decide)

/-- Additive `(36, [3, 9, 24], 18)`-HPDF in `ZMod 3 × ZMod 12`. -/
theorem isHPDF_group2 : IsHPDF ![3, 9, 24] 18 group2Blocks :=
  isMulHPDF_map_ofAdd_iff.mp isMulHPDF_group2

/-- `Finpartition` form of the `(36, [3, 9, 24], 18)`-HPDF in `ZMod 3 × ZMod 12`. -/
theorem isHPDFOfSizes_group2 :
    IsHPDFOfSizes {3, 9, 24} 18 isHPDF_group2.1.toFinpartition := by
  have h := isHPDF_group2.isHPDFOfSizes_toFinpartition
  rwa [show (List.ofFn ![3, 9, 24] : Multiset ℕ) = {3, 9, 24} by decide] at h

/-- `Finpartition` form of the `(36, [3, 9, 24], 18)`-HPDF in `Group2`. -/
theorem isMulHPDFOfSizes_group2 :
    IsMulHPDFOfSizes {3, 9, 24} 18 isMulHPDF_group2.1.toFinpartition :=
  isMulHPDFOfSizes_threeNineTwentyFour isMulHPDF_group2

end Group2

section Group3

/-! ### 3. Group 3: $\mathbb{Z}_3 \times Q_{12}$ -/

/-- Group 3: $\mathbb{Z}_3 \times Q_{12}$, realized as
`Multiplicative (ZMod 3) × QuaternionGroup 3`. -/
abbrev Group3 : Type := Multiplicative (ZMod 3) × QuaternionGroup 3

/-- Order-6 generator `x = a 1` of `QuaternionGroup 3`. -/
def q12X : QuaternionGroup 3 := QuaternionGroup.a 1

/-- Order-4 generator `y = xa 0` of `QuaternionGroup 3`. -/
def q12Y : QuaternionGroup 3 := QuaternionGroup.xa 0

private lemma qg_inv_a {n : ℕ} (i : ZMod (2 * n)) :
    (QuaternionGroup.a i)⁻¹ = QuaternionGroup.a (-i) := by
  rw [inv_eq_iff_mul_eq_one, QuaternionGroup.a_mul_a, add_neg_cancel, QuaternionGroup.a_zero]

private lemma q12X_zpow (i : ℤ) : q12X ^ i = QuaternionGroup.a (i : ZMod 6) := by
  cases i with
  | ofNat n => simp [q12X, QuaternionGroup.a_one_pow]
  | negSucc n =>
    rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, q12X,
      QuaternionGroup.a_one_pow, qg_inv_a]
    simp

/-- Defining relations of $Q_{12}$: `x ^ 6 = 1`, `y ^ 2 = x ^ 3`, and `y * x^i = x^(-i) * y`. -/
theorem q12_relations (i : ℤ) :
    q12X ^ 6 = 1 ∧ q12Y ^ 2 = q12X ^ 3 ∧ q12Y * q12X ^ i = q12X ^ (-i) * q12Y := by
  refine ⟨by decide, by decide, ?_⟩
  rw [q12X_zpow, q12X_zpow, q12Y, QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa]
  simp

/-- First block $A$ of size $3$ in $\mathbb{Z}_3 \times Q_{12}$. -/
def group3A : Finset Group3 :=
  {(Multiplicative.ofAdd 0, q12X * q12Y),
   (Multiplicative.ofAdd 1, q12X * q12Y),
   (Multiplicative.ofAdd 2, q12X * q12Y)}

/-- Second block $B$ of size $9$ in $\mathbb{Z}_3 \times Q_{12}$. -/
def group3B : Finset Group3 :=
  {(Multiplicative.ofAdd 1, 1), (Multiplicative.ofAdd 0, q12X ^ 3),
   (Multiplicative.ofAdd 0, q12X ^ 2), (Multiplicative.ofAdd 2, q12Y),
   (Multiplicative.ofAdd 1, q12X ^ 5), (Multiplicative.ofAdd 2, q12X ^ 4 * q12Y),
   (Multiplicative.ofAdd 2, q12X ^ 4), (Multiplicative.ofAdd 2, q12X ^ 2 * q12Y),
   (Multiplicative.ofAdd 2, q12X)}

/-- Complement block $C = G \setminus (A \cup B)$ of size $24$ in $\mathbb{Z}_3 \times Q_{12}$. -/
def group3C : Finset Group3 := Finset.univ \ (group3A ∪ group3B)

/-- The 3-block partition `![A, B, C]` of $\mathbb{Z}_3 \times Q_{12}$. -/
def group3Blocks : Fin 3 → Finset Group3 := ![group3A, group3B, group3C]

private def q12PairEquiv : Fin 2 × ZMod 6 ≃ QuaternionGroup 3 where
  toFun p := if p.1 = 0 then QuaternionGroup.a p.2 else QuaternionGroup.xa p.2
  invFun | QuaternionGroup.a j => (0, j) | QuaternionGroup.xa j => (1, j)
  left_inv p := by rcases p with ⟨t, j⟩; fin_cases t <;> rfl
  right_inv q := by rcases q with j | j <;> rfl

private def q12Equiv : Fin 12 ≃ QuaternionGroup 3 :=
  (prodEquivFin (Equiv.refl (Fin 2)) (ZMod.finEquiv 6).toEquiv).trans q12PairEquiv

private def group3Equiv : Fin 36 ≃ Group3 := prodEquivFin (finZModEquiv 3) q12Equiv

private def group3IdxA : Fin 3 → Fin 36 := ![11, 23, 35]
private def group3IdxB : Fin 9 → Fin 36 := ![12, 3, 2, 30, 17, 32, 28, 34, 25]

/-- Multiplicative `(36, [3, 9, 24], 18)`-HPDF in $\mathbb{Z}_3 \times Q_{12}$. -/
theorem isMulHPDF_group3 : IsMulHPDF ![3, 9, 24] 18 group3Blocks := by
  change IsMulHPDF ![3, 9, 24] 18 ![group3A, group3B, Finset.univ \ (group3A ∪ group3B)]
  let mk (c : ZMod 3) (q : QuaternionGroup 3) : Group3 := (Multiplicative.ofAdd c, q)
  refine isMulHPDF_threeNineTwentyFour_of_fin36 group3Equiv (fin36Op group3Equiv)
    (fun i j ↦ group3Equiv.apply_symm_apply _) (by decide)
    group3A group3B group3IdxA group3IdxB ?_ ?_ (by decide) (by decide)
  · exact image_univ_fin3_eq group3Equiv group3IdxA
      ![mk 0 (q12X * q12Y), mk 1 (q12X * q12Y), mk 2 (q12X * q12Y)] (by decide)
  · exact image_univ_fin9_eq group3Equiv group3IdxB
      ![mk 1 1, mk 0 (q12X ^ 3), mk 0 (q12X ^ 2), mk 2 q12Y, mk 1 (q12X ^ 5),
        mk 2 (q12X ^ 4 * q12Y), mk 2 (q12X ^ 4), mk 2 (q12X ^ 2 * q12Y), mk 2 q12X] (by decide)

/-- `Finpartition` form of the `(36, [3, 9, 24], 18)`-HPDF in $\mathbb{Z}_3 \times Q_{12}$. -/
theorem isMulHPDFOfSizes_group3 :
    IsMulHPDFOfSizes {3, 9, 24} 18 isMulHPDF_group3.1.toFinpartition :=
  isMulHPDFOfSizes_threeNineTwentyFour isMulHPDF_group3

end Group3

section Group4

/-! ### 4. Group 4: $D_6 \times D_6$ -/

/-- Group 4: $D_6 \times D_6$, realized as `DihedralGroup 3 × DihedralGroup 3`. -/
abbrev Group4 : Type := DihedralGroup 3 × DihedralGroup 3

/-- Order-3 rotation generator `x = r 1` of `DihedralGroup 3`. -/
def d6X : DihedralGroup 3 := DihedralGroup.r 1

/-- Order-2 reflection generator `y = sr 0` of `DihedralGroup 3`. -/
def d6Y : DihedralGroup 3 := DihedralGroup.sr 0

/-- Defining relations of $D_6$: `x ^ 3 = 1`, `y ^ 2 = 1`, and `y * x^i = x^(-i) * y`. -/
theorem d6_relations (i : ℤ) :
    d6X ^ 3 = 1 ∧ d6Y ^ 2 = 1 ∧ d6Y * d6X ^ i = d6X ^ (-i) * d6Y := by
  refine ⟨by decide, by decide, ?_⟩
  rw [d6X, d6Y, DihedralGroup.r_one_zpow, DihedralGroup.r_one_zpow,
    DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr]
  simp

/-- First block $A$ of size $3$ in $D_6 \times D_6$. -/
def group4A : Finset Group4 :=
  {(d6Y, d6X * d6Y), (d6X * d6Y, d6X * d6Y), (d6X ^ 2 * d6Y, d6X * d6Y)}

/-- Second block $B$ of size $9$ in $D_6 \times D_6$. -/
def group4B : Finset Group4 :=
  {(1, d6X ^ 2 * d6Y), (d6X, d6Y), (d6X ^ 2, 1), (d6X ^ 2, d6X), (d6X ^ 2, d6X ^ 2),
   (d6X ^ 2, d6X * d6Y), (d6Y, 1), (d6X * d6Y, d6X ^ 2), (d6X ^ 2 * d6Y, d6X)}

/-- Complement block $C = G \setminus (A \cup B)$ of size $24$ in $D_6 \times D_6$. -/
def group4C : Finset Group4 := Finset.univ \ (group4A ∪ group4B)

/-- The 3-block partition `![A, B, C]` of $D_6 \times D_6$. -/
def group4Blocks : Fin 3 → Finset Group4 := ![group4A, group4B, group4C]

private def d6PairEquiv : Fin 2 × ZMod 3 ≃ DihedralGroup 3 where
  toFun p := if p.1 = 0 then DihedralGroup.r p.2 else DihedralGroup.sr p.2
  invFun | DihedralGroup.r j => (0, j) | DihedralGroup.sr j => (1, j)
  left_inv p := by rcases p with ⟨t, j⟩; fin_cases t <;> rfl
  right_inv d := by rcases d with j | j <;> rfl

private def d6Equiv : Fin 6 ≃ DihedralGroup 3 :=
  (prodEquivFin (Equiv.refl (Fin 2)) (ZMod.finEquiv 3).toEquiv).trans d6PairEquiv

private def group4Equiv : Fin 36 ≃ Group4 := prodEquivFin d6Equiv d6Equiv

private def group4IdxA : Fin 3 → Fin 36 := ![23, 35, 29]
private def group4IdxB : Fin 9 → Fin 36 := ![4, 9, 12, 13, 14, 17, 18, 32, 25]

/-- Multiplicative `(36, [3, 9, 24], 18)`-HPDF in $D_6 \times D_6$. -/
theorem isMulHPDF_group4 : IsMulHPDF ![3, 9, 24] 18 group4Blocks := by
  change IsMulHPDF ![3, 9, 24] 18 ![group4A, group4B, Finset.univ \ (group4A ∪ group4B)]
  refine isMulHPDF_threeNineTwentyFour_of_fin36 group4Equiv (fin36Op group4Equiv)
    (fun i j ↦ group4Equiv.apply_symm_apply _) (by decide)
    group4A group4B group4IdxA group4IdxB ?_ ?_ (by decide) (by decide)
  · exact image_univ_fin3_eq group4Equiv group4IdxA
      ![(d6Y, d6X * d6Y), (d6X * d6Y, d6X * d6Y), (d6X ^ 2 * d6Y, d6X * d6Y)] (by decide)
  · exact image_univ_fin9_eq group4Equiv group4IdxB
      ![(1, d6X ^ 2 * d6Y), (d6X, d6Y), (d6X ^ 2, 1), (d6X ^ 2, d6X), (d6X ^ 2, d6X ^ 2),
        (d6X ^ 2, d6X * d6Y), (d6Y, 1), (d6X * d6Y, d6X ^ 2), (d6X ^ 2 * d6Y, d6X)] (by decide)

/-- `Finpartition` form of the `(36, [3, 9, 24], 18)`-HPDF in $D_6 \times D_6$. -/
theorem isMulHPDFOfSizes_group4 :
    IsMulHPDFOfSizes {3, 9, 24} 18 isMulHPDF_group4.1.toFinpartition :=
  isMulHPDFOfSizes_threeNineTwentyFour isMulHPDF_group4

end Group4

section Group5

/-! ### 5. Group 5: $\mathbb{Z}_6 \times D_6$ -/

/-- Group 5: $\mathbb{Z}_6 \times D_6$, realized as
`Multiplicative (ZMod 6) × DihedralGroup 3`. -/
abbrev Group5 : Type := Multiplicative (ZMod 6) × DihedralGroup 3

/-- First block $A$ of size $3$ in $\mathbb{Z}_6 \times D_6$. -/
def group5A : Finset Group5 :=
  {(Multiplicative.ofAdd 1, d6X * d6Y),
   (Multiplicative.ofAdd 3, d6X * d6Y),
   (Multiplicative.ofAdd 5, d6X * d6Y)}

/-- Second block $B$ of size $9$ in $\mathbb{Z}_6 \times D_6$. -/
def group5B : Finset Group5 :=
  {(Multiplicative.ofAdd 0, d6X), (Multiplicative.ofAdd 1, d6X ^ 2),
   (Multiplicative.ofAdd 2, 1), (Multiplicative.ofAdd 3, 1),
   (Multiplicative.ofAdd 4, d6X ^ 2), (Multiplicative.ofAdd 4, d6Y),
   (Multiplicative.ofAdd 4, d6X * d6Y), (Multiplicative.ofAdd 4, d6X ^ 2 * d6Y),
   (Multiplicative.ofAdd 5, d6X)}

/-- Complement block $C = G \setminus (A \cup B)$ of size $24$ in $\mathbb{Z}_6 \times D_6$. -/
def group5C : Finset Group5 := Finset.univ \ (group5A ∪ group5B)

/-- The 3-block partition `![A, B, C]` of $\mathbb{Z}_6 \times D_6$. -/
def group5Blocks : Fin 3 → Finset Group5 := ![group5A, group5B, group5C]

private def group5Equiv : Fin 36 ≃ Group5 := prodEquivFin (finZModEquiv 6) d6Equiv

private def group5IdxA : Fin 3 → Fin 36 := ![11, 23, 35]
private def group5IdxB : Fin 9 → Fin 36 := ![1, 8, 12, 18, 26, 27, 29, 28, 31]

/-- Multiplicative `(36, [3, 9, 24], 18)`-HPDF in $\mathbb{Z}_6 \times D_6$. -/
theorem isMulHPDF_group5 : IsMulHPDF ![3, 9, 24] 18 group5Blocks := by
  change IsMulHPDF ![3, 9, 24] 18 ![group5A, group5B, Finset.univ \ (group5A ∪ group5B)]
  let mk (c : ZMod 6) (d : DihedralGroup 3) : Group5 := (Multiplicative.ofAdd c, d)
  refine isMulHPDF_threeNineTwentyFour_of_fin36 group5Equiv (fin36Op group5Equiv)
    (fun i j ↦ group5Equiv.apply_symm_apply _) (by decide)
    group5A group5B group5IdxA group5IdxB ?_ ?_ (by decide) (by decide)
  · exact image_univ_fin3_eq group5Equiv group5IdxA
      ![mk 1 (d6X * d6Y), mk 3 (d6X * d6Y), mk 5 (d6X * d6Y)] (by decide)
  · exact image_univ_fin9_eq group5Equiv group5IdxB
      ![mk 0 d6X, mk 1 (d6X ^ 2), mk 2 1, mk 3 1, mk 4 (d6X ^ 2), mk 4 d6Y,
        mk 4 (d6X * d6Y), mk 4 (d6X ^ 2 * d6Y), mk 5 d6X] (by decide)

/-- `Finpartition` form of the `(36, [3, 9, 24], 18)`-HPDF in $\mathbb{Z}_6 \times D_6$. -/
theorem isMulHPDFOfSizes_group5 :
    IsMulHPDFOfSizes {3, 9, 24} 18 isMulHPDF_group5.1.toFinpartition :=
  isMulHPDFOfSizes_threeNineTwentyFour isMulHPDF_group5

end Group5

section Group6

/-! ### 6. Group 6: $\mathbb{Z}_3 \times A_4$ -/

/-- Group 6: $\mathbb{Z}_3 \times A_4$, realized as
`Multiplicative (ZMod 3) × alternatingGroup (Fin 4)`. -/
abbrev Group6 : Type := Multiplicative (ZMod 3) × alternatingGroup (Fin 4)

/-- Membership helper showing a product of two transpositions lies in `alternatingGroup (Fin 4)`. -/
lemma swap_prod_mem_alt4 (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d)
    (p : Equiv.Perm (Fin 4)) (hp : p = Equiv.swap a b * Equiv.swap c d) :
    p ∈ alternatingGroup (Fin 4) := by
  subst hp
  exact Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨a, b, hab, rfl⟩ ⟨c, d, hcd, rfl⟩

/-- Identity permutation `![0, 1, 2, 3]` in `alternatingGroup (Fin 4)`. -/
def p0123 : alternatingGroup (Fin 4) :=
  ⟨⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩, by
    rw [show (⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩ : Equiv.Perm (Fin 4)) = 1
      from by decide]
    exact (alternatingGroup (Fin 4)).one_mem⟩
/-- Even permutation `![0, 2, 3, 1]` in `alternatingGroup (Fin 4)`. -/
def p0231 : alternatingGroup (Fin 4) :=
  ⟨⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩,
    swap_prod_mem_alt4 1 2 2 3 (by decide) (by decide) _ (by decide)⟩
/-- Even permutation `![0, 3, 1, 2]` in `alternatingGroup (Fin 4)`. -/
def p0312 : alternatingGroup (Fin 4) :=
  ⟨⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩,
    swap_prod_mem_alt4 2 3 1 2 (by decide) (by decide) _ (by decide)⟩
/-- Even permutation `![1, 0, 3, 2]` in `alternatingGroup (Fin 4)`. -/
def p1032 : alternatingGroup (Fin 4) :=
  ⟨⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩,
    swap_prod_mem_alt4 0 1 2 3 (by decide) (by decide) _ (by decide)⟩
/-- Even permutation `![1, 2, 0, 3]` in `alternatingGroup (Fin 4)`. -/
def p1203 : alternatingGroup (Fin 4) :=
  ⟨⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩,
    swap_prod_mem_alt4 0 1 1 2 (by decide) (by decide) _ (by decide)⟩
/-- Even permutation `![1, 3, 2, 0]` in `alternatingGroup (Fin 4)`. -/
def p1320 : alternatingGroup (Fin 4) :=
  ⟨⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩,
    swap_prod_mem_alt4 0 3 0 1 (by decide) (by decide) _ (by decide)⟩
/-- Even permutation `![2, 0, 1, 3]` in `alternatingGroup (Fin 4)`. -/
def p2013 : alternatingGroup (Fin 4) :=
  ⟨⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩,
    swap_prod_mem_alt4 1 2 0 1 (by decide) (by decide) _ (by decide)⟩
/-- Even permutation `![2, 1, 3, 0]` in `alternatingGroup (Fin 4)`. -/
def p2130 : alternatingGroup (Fin 4) :=
  ⟨⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩,
    swap_prod_mem_alt4 0 2 2 3 (by decide) (by decide) _ (by decide)⟩
/-- Even permutation `![2, 3, 0, 1]` in `alternatingGroup (Fin 4)`. -/
def p2301 : alternatingGroup (Fin 4) :=
  ⟨⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩,
    swap_prod_mem_alt4 0 2 1 3 (by decide) (by decide) _ (by decide)⟩
/-- Even permutation `![3, 0, 2, 1]` in `alternatingGroup (Fin 4)`. -/
def p3021 : alternatingGroup (Fin 4) :=
  ⟨⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩,
    swap_prod_mem_alt4 0 1 0 3 (by decide) (by decide) _ (by decide)⟩
/-- Even permutation `![3, 1, 0, 2]` in `alternatingGroup (Fin 4)`. -/
def p3102 : alternatingGroup (Fin 4) :=
  ⟨⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩,
    swap_prod_mem_alt4 2 3 0 2 (by decide) (by decide) _ (by decide)⟩
/-- Even permutation `![3, 2, 1, 0]` in `alternatingGroup (Fin 4)`. -/
def p3210 : alternatingGroup (Fin 4) :=
  ⟨⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩,
    swap_prod_mem_alt4 0 3 1 2 (by decide) (by decide) _ (by decide)⟩

private def fin12ToAlt4 : Fin 12 → alternatingGroup (Fin 4) :=
  ![p0123, p0231, p0312, p1032, p1203, p1320, p2013, p2130, p2301, p3021, p3102, p3210]

private lemma alt4Idx_lt (a b : Fin 4) (hab : a ≠ b) :
    3 * a.val + (if b.val < a.val then b.val else b.val - 1) < 12 := by
  have ha := a.isLt; have hb := b.isLt
  have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
  split_ifs <;> omega

private def alt4ToFin12 (p : alternatingGroup (Fin 4)) : Fin 12 :=
  ⟨3 * (p.1 0).val + (if (p.1 1).val < (p.1 0).val then (p.1 1).val else (p.1 1).val - 1),
    alt4Idx_lt (p.1 0) (p.1 1) fun h ↦ Fin.zero_ne_one (p.1.injective h)⟩

private lemma fin12ToAlt4_zero_one (a b : Fin 4) (hab : a ≠ b) :
    let r := fin12ToAlt4 ⟨3 * a.val + (if b.val < a.val then b.val else b.val - 1),
      alt4Idx_lt a b hab⟩
    r.1 0 = a ∧ r.1 1 = b := by
  revert a b hab; decide

private lemma alt4_right_inv (p : alternatingGroup (Fin 4)) :
    fin12ToAlt4 (alt4ToFin12 p) = p := by
  let r := fin12ToAlt4 (alt4ToFin12 p)
  have h01 := fin12ToAlt4_zero_one (p.1 0) (p.1 1) fun h ↦ Fin.zero_ne_one (p.1.injective h)
  have hr0 : r.1 0 = p.1 0 := h01.1
  have hr1 : r.1 1 = p.1 1 := h01.2
  let v : alternatingGroup (Fin 4) := r⁻¹ * p
  have hv0 : v.1 0 = 0 := by change r.1.symm (p.1 0) = 0; rw [← hr0, r.1.symm_apply_apply]
  have hv1 : v.1 1 = 1 := by change r.1.symm (p.1 1) = 1; rw [← hr1, r.1.symm_apply_apply]
  have hv2_0 : v.1 2 ≠ 0 := fun h ↦ (by decide : (2 : Fin 4) ≠ 0) (v.1.injective (h.trans hv0.symm))
  have hv2_1 : v.1 2 ≠ 1 := fun h ↦ (by decide : (2 : Fin 4) ≠ 1) (v.1.injective (h.trans hv1.symm))
  have hv3_0 : v.1 3 ≠ 0 := fun h ↦ (by decide : (3 : Fin 4) ≠ 0) (v.1.injective (h.trans hv0.symm))
  have hv3_1 : v.1 3 ≠ 1 := fun h ↦ (by decide : (3 : Fin 4) ≠ 1) (v.1.injective (h.trans hv1.symm))
  have hv23 : v.1 2 ≠ v.1 3 := fun h ↦ (by decide : (2 : Fin 4) ≠ 3) (v.1.injective h)
  have hv1_eq : v.1 = 1 := by
    have h2 : v.1 2 = 2 ∨ v.1 2 = 3 := by
      have : ∀ x : Fin 4, x ≠ 0 → x ≠ 1 → x = 2 ∨ x = 3 := by decide
      exact this _ hv2_0 hv2_1
    rcases h2 with h2 | h2
    · have h3 : v.1 3 = 3 := by
        have : ∀ x : Fin 4, x ≠ 0 → x ≠ 1 → x ≠ 2 → x = 3 := by decide
        exact this _ hv3_0 hv3_1 fun h ↦ hv23 (h2.trans h.symm)
      ext i; fin_cases i <;> [simp [hv0]; simp [hv1]; simp [h2]; simp [h3]]
    · exfalso
      have h3 : v.1 3 = 2 := by
        have : ∀ x : Fin 4, x ≠ 0 → x ≠ 1 → x ≠ 3 → x = 2 := by decide
        exact this _ hv3_0 hv3_1 fun h ↦ hv23 (h2.trans h.symm)
      have hswap : v.1 = Equiv.swap 2 3 := by
        ext i; fin_cases i <;> simp [hv0, hv1, h2, h3, Equiv.swap_apply_def]
      have hsign1 : Equiv.Perm.sign v.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp v.2
      have hsign2 : Equiv.Perm.sign v.1 = -1 := by rw [hswap, Equiv.Perm.sign_swap (by decide)]
      exact (by decide : (1 : ℤˣ) ≠ -1) (hsign1.symm.trans hsign2)
  exact inv_mul_eq_one.mp (Subtype.ext hv1_eq : r⁻¹ * p = 1)

private def alt4Equiv : Fin 12 ≃ alternatingGroup (Fin 4) where
  toFun := fin12ToAlt4
  invFun := alt4ToFin12
  left_inv i := by fin_cases i <;> decide
  right_inv := alt4_right_inv

private def alt4DiffTable : Fin 12 → Fin 12 → Fin 12 :=
  ![![0, 2, 1, 3, 6, 9, 4, 10, 8, 5, 7, 11], ![1, 0, 2, 6, 9, 3, 8, 4, 10, 7, 11, 5],
    ![2, 1, 0, 9, 3, 6, 10, 8, 4, 11, 5, 7], ![3, 4, 5, 0, 10, 7, 2, 6, 11, 1, 9, 8],
    ![4, 5, 3, 7, 0, 10, 6, 11, 2, 8, 1, 9], ![5, 3, 4, 10, 7, 0, 11, 2, 6, 9, 8, 1],
    ![6, 8, 7, 1, 4, 11, 0, 9, 5, 2, 3, 10], ![7, 6, 8, 4, 11, 1, 5, 0, 9, 3, 10, 2],
    ![8, 7, 6, 11, 1, 4, 9, 5, 0, 10, 2, 3], ![9, 10, 11, 2, 8, 5, 1, 3, 7, 0, 6, 4],
    ![10, 11, 9, 5, 2, 8, 3, 7, 1, 4, 0, 6], ![11, 9, 10, 8, 5, 2, 7, 1, 3, 6, 4, 0]]

private lemma alt4DiffTable_spec : ∀ i j : Fin 12,
    (alt4Equiv (alt4DiffTable i j)).1 = (alt4Equiv i * (alt4Equiv j)⁻¹).1 := by
  decide

/-- First block $A$ of size $3$ in $\mathbb{Z}_3 \times A_4$. -/
def group6A : Finset Group6 :=
  {(Multiplicative.ofAdd 0, p1203), (Multiplicative.ofAdd 1, p1203),
   (Multiplicative.ofAdd 2, p1203)}

/-- Second block $B$ of size $9$ in $\mathbb{Z}_3 \times A_4$. -/
def group6B : Finset Group6 :=
  {(Multiplicative.ofAdd 0, p2130), (Multiplicative.ofAdd 0, p0123),
   (Multiplicative.ofAdd 2, p2301), (Multiplicative.ofAdd 0, p2013),
   (Multiplicative.ofAdd 2, p0231), (Multiplicative.ofAdd 0, p0312),
   (Multiplicative.ofAdd 1, p3210), (Multiplicative.ofAdd 0, p3021),
   (Multiplicative.ofAdd 1, p3102)}

/-- Complement block $C = G \setminus (A \cup B)$ of size $24$ in $\mathbb{Z}_3 \times A_4$. -/
def group6C : Finset Group6 := Finset.univ \ (group6A ∪ group6B)

/-- The 3-block partition `![A, B, C]` of $\mathbb{Z}_3 \times A_4$. -/
def group6Blocks : Fin 3 → Finset Group6 := ![group6A, group6B, group6C]

private def group6Equiv : Fin 36 ≃ Group6 := prodEquivFin (finZModEquiv 3) alt4Equiv

private def group6Op (i j : Fin 36) : Fin 36 :=
  finProdFinEquiv (Fin.divNat (m := 3) (n := 12) i - Fin.divNat (m := 3) (n := 12) j,
    alt4DiffTable (Fin.modNat (m := 3) (n := 12) i) (Fin.modNat (m := 3) (n := 12) j))

private lemma group6Op_spec (i j : Fin 36) :
    group6Equiv (group6Op i j) = group6Equiv i * (group6Equiv j)⁻¹ := by
  dsimp only [group6Op, group6Equiv, prodEquivFin, finZModEquiv]
  rw [Equiv.trans_apply, finProdFinEquiv.symm_apply_apply]
  refine Prod.ext ?_ (Subtype.ext (alt4DiffTable_spec _ _))
  change Multiplicative.ofAdd (Fin.divNat (m := 3) (n := 12) i -
      Fin.divNat (m := 3) (n := 12) j : ZMod 3) =
    Multiplicative.ofAdd (Fin.divNat (m := 3) (n := 12) i : ZMod 3) *
      (Multiplicative.ofAdd (Fin.divNat (m := 3) (n := 12) j : ZMod 3))⁻¹
  rw [← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg]

private def group6IdxA : Fin 3 → Fin 36 := ![4, 16, 28]
private def group6IdxB : Fin 9 → Fin 36 := ![7, 0, 32, 6, 25, 2, 23, 9, 22]

/-- Multiplicative `(36, [3, 9, 24], 18)`-HPDF in $\mathbb{Z}_3 \times A_4$. -/
theorem isMulHPDF_group6 : IsMulHPDF ![3, 9, 24] 18 group6Blocks := by
  change IsMulHPDF ![3, 9, 24] 18 ![group6A, group6B, Finset.univ \ (group6A ∪ group6B)]
  let mk (c : ZMod 3) (p : alternatingGroup (Fin 4)) : Group6 := (Multiplicative.ofAdd c, p)
  refine isMulHPDF_threeNineTwentyFour_of_fin36 group6Equiv group6Op group6Op_spec (by decide)
    group6A group6B group6IdxA group6IdxB ?_ ?_ (by decide) (by decide)
  · exact image_univ_fin3_eq group6Equiv group6IdxA ![mk 0 p1203, mk 1 p1203, mk 2 p1203]
      (by decide)
  · exact image_univ_fin9_eq group6Equiv group6IdxB
      ![mk 0 p2130, mk 0 p0123, mk 2 p2301, mk 0 p2013, mk 2 p0231,
        mk 0 p0312, mk 1 p3210, mk 0 p3021, mk 1 p3102] (by decide)

/-- `Finpartition` form of the `(36, [3, 9, 24], 18)`-HPDF in $\mathbb{Z}_3 \times A_4$. -/
theorem isMulHPDFOfSizes_group6 :
    IsMulHPDFOfSizes {3, 9, 24} 18 isMulHPDF_group6.1.toFinpartition :=
  isMulHPDFOfSizes_threeNineTwentyFour isMulHPDF_group6

end Group6

section Group7

/-! ### 7. Group 7: $\mathbb{Z}_3 \rtimes Q_{12}$ -/

/-- Action of $Q_{12}$ on $\mathbb{Z}_3$ sending `a i ↦ id` and `xa i ↦ inv`. -/
def act7 : QuaternionGroup 3 →* MulAut (Multiplicative (ZMod 3)) where
  toFun
    | QuaternionGroup.a _ => 1
    | QuaternionGroup.xa _ => MulEquiv.inv (Multiplicative (ZMod 3))
  map_one' := rfl
  map_mul' g h := by rcases g with i | i <;> rcases h with j | j <;> ext x <;> simp

/-- Group 7: $\mathbb{Z}_3 \rtimes Q_{12}$, realized as
`Multiplicative (ZMod 3) ⋊[act7] QuaternionGroup 3`. -/
abbrev Group7 : Type := Multiplicative (ZMod 3) ⋊[act7] QuaternionGroup 3

/-- First block $A$ of size $3$ in $\mathbb{Z}_3 \rtimes Q_{12}$. -/
def group7A : Finset Group7 :=
  {⟨Multiplicative.ofAdd 0, QuaternionGroup.xa 0⟩,
   ⟨Multiplicative.ofAdd 0, QuaternionGroup.xa 2⟩,
   ⟨Multiplicative.ofAdd 0, QuaternionGroup.xa 4⟩}

/-- Second block $B$ of size $9$ in $\mathbb{Z}_3 \rtimes Q_{12}$. -/
def group7B : Finset Group7 :=
  {⟨Multiplicative.ofAdd 1, QuaternionGroup.xa 1⟩, ⟨Multiplicative.ofAdd 0, QuaternionGroup.a 5⟩,
   ⟨Multiplicative.ofAdd 1, QuaternionGroup.a 2⟩, ⟨Multiplicative.ofAdd 2, QuaternionGroup.xa 1⟩,
   ⟨Multiplicative.ofAdd 1, QuaternionGroup.a 3⟩, ⟨Multiplicative.ofAdd 0, QuaternionGroup.a 0⟩,
   ⟨Multiplicative.ofAdd 2, QuaternionGroup.a 4⟩, ⟨Multiplicative.ofAdd 2, QuaternionGroup.a 1⟩,
   ⟨Multiplicative.ofAdd 0, QuaternionGroup.xa 1⟩}

/-- Complement block $C = G \setminus (A \cup B)$ of size $24$ in
$\mathbb{Z}_3 \rtimes Q_{12}$. -/
def group7C : Finset Group7 := Finset.univ \ (group7A ∪ group7B)

/-- The 3-block partition `![A, B, C]` of $\mathbb{Z}_3 \rtimes Q_{12}$. -/
def group7Blocks : Fin 3 → Finset Group7 := ![group7A, group7B, group7C]

private def group7Equiv : Fin 36 ≃ Group7 :=
  group3Equiv.trans SemidirectProduct.equivProd.symm

private def group7IdxA : Fin 3 → Fin 36 := ![6, 8, 10]
private def group7IdxB : Fin 9 → Fin 36 := ![19, 5, 14, 31, 15, 0, 28, 25, 7]

/-- Multiplicative `(36, [3, 9, 24], 18)`-HPDF in $\mathbb{Z}_3 \rtimes Q_{12}$. -/
theorem isMulHPDF_group7 : IsMulHPDF ![3, 9, 24] 18 group7Blocks := by
  change IsMulHPDF ![3, 9, 24] 18 ![group7A, group7B, Finset.univ \ (group7A ∪ group7B)]
  let mk (c : ZMod 3) (q : QuaternionGroup 3) : Group7 := ⟨Multiplicative.ofAdd c, q⟩
  refine isMulHPDF_threeNineTwentyFour_of_fin36 group7Equiv (fin36Op group7Equiv)
    (fun i j ↦ group7Equiv.apply_symm_apply _) (by decide)
    group7A group7B group7IdxA group7IdxB ?_ ?_ (by decide) (by decide)
  · exact image_univ_fin3_eq group7Equiv group7IdxA
      ![mk 0 (QuaternionGroup.xa 0), mk 0 (QuaternionGroup.xa 2), mk 0 (QuaternionGroup.xa 4)]
      (by decide)
  · exact image_univ_fin9_eq group7Equiv group7IdxB
      ![mk 1 (QuaternionGroup.xa 1), mk 0 (QuaternionGroup.a 5), mk 1 (QuaternionGroup.a 2),
        mk 2 (QuaternionGroup.xa 1), mk 1 (QuaternionGroup.a 3), mk 0 (QuaternionGroup.a 0),
        mk 2 (QuaternionGroup.a 4), mk 2 (QuaternionGroup.a 1), mk 0 (QuaternionGroup.xa 1)]
      (by decide)

/-- `Finpartition` form of the `(36, [3, 9, 24], 18)`-HPDF in $\mathbb{Z}_3 \rtimes Q_{12}$. -/
theorem isMulHPDFOfSizes_group7 :
    IsMulHPDFOfSizes {3, 9, 24} 18 isMulHPDF_group7.1.toFinpartition :=
  isMulHPDFOfSizes_threeNineTwentyFour isMulHPDF_group7

end Group7

section Group8

/-! ### 8. Group 8: $\mathbb{Z}_3^2 \rtimes \mathbb{Z}_4$ -/

/-- Helper for cyclic group homomorphisms out of `Multiplicative (ZMod n)` via `x ^ n = 1`. -/
lemma pow_zmod_add {G : Type*} [Monoid G] {x : G} {n : ℕ} [NeZero n]
    (hxn : x ^ n = 1) (g h : Multiplicative (ZMod n)) :
    x ^ (Multiplicative.toAdd (g * h)).val =
      x ^ (Multiplicative.toAdd g).val * x ^ (Multiplicative.toAdd h).val := by
  rw [toAdd_mul, ZMod.val_add, ← pow_add]
  have hdiv := Nat.div_add_mod ((Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val) n
  calc x ^ (((Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val) % n)
      = (x ^ n) ^ (((Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val) / n) *
          x ^ (((Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val) % n) := by
        rw [hxn, one_pow, one_mul]
    _ = x ^ ((Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val) := by
        rw [← pow_mul, ← pow_add, hdiv]

/-- Order-4 rotation automorphism `(a, b) ↦ (-b, a)` of
`Multiplicative (ZMod 3) × Multiplicative (ZMod 3)`. -/
def rot90Aut : MulAut (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) where
  toFun p := (Multiplicative.ofAdd (-Multiplicative.toAdd p.2),
    Multiplicative.ofAdd (Multiplicative.toAdd p.1))
  invFun p := (Multiplicative.ofAdd (Multiplicative.toAdd p.2),
    Multiplicative.ofAdd (-Multiplicative.toAdd p.1))
  left_inv p := by rcases p with ⟨a, b⟩; simp
  right_inv p := by rcases p with ⟨a, b⟩; simp
  map_mul' p q := by
    rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩; ext <;> simp [add_comm]

/-- `rot90Aut` has order dividing `4`. -/
lemma rot90Aut_pow_four : rot90Aut ^ 4 = 1 := by
  ext x <;> simp [pow_succ, MulAut.mul_apply, rot90Aut]

/-- Action of $\mathbb{Z}_4$ on $\mathbb{Z}_3^2$ sending `ofAdd 1` to `rot90Aut`. -/
def act8 : Multiplicative (ZMod 4) →*
    MulAut (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) where
  toFun g := rot90Aut ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' := pow_zmod_add rot90Aut_pow_four

/-- Evaluation of `act8` on the generator `ofAdd 1`. -/
theorem act8_ofAdd_one (a b : ZMod 3) :
    act8 (Multiplicative.ofAdd (1 : ZMod 4)) (Multiplicative.ofAdd a, Multiplicative.ofAdd b) =
      (Multiplicative.ofAdd (-b), Multiplicative.ofAdd a) := by
  have h1 : (1 : ZMod 4).val = 1 := by decide
  rw [act8, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, h1, pow_one]; rfl

/-- Group 8: $\mathbb{Z}_3^2 \rtimes \mathbb{Z}_4$, realized as
`(Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) ⋊[act8] Multiplicative (ZMod 4)`. -/
abbrev Group8 : Type :=
  (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) ⋊[act8] Multiplicative (ZMod 4)

/-- First block $A$ of size $3$ in $\mathbb{Z}_3^2 \rtimes \mathbb{Z}_4$. -/
def group8A : Finset Group8 :=
  {⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd 0), Multiplicative.ofAdd 0⟩,
   ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 0), Multiplicative.ofAdd 0⟩,
   ⟨(Multiplicative.ofAdd 2, Multiplicative.ofAdd 0), Multiplicative.ofAdd 0⟩}

/-- Second block $B$ of size $9$ in $\mathbb{Z}_3^2 \rtimes \mathbb{Z}_4$. -/
def group8B : Finset Group8 :=
  {⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd 0), Multiplicative.ofAdd 2⟩,
   ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 0), Multiplicative.ofAdd 1⟩,
   ⟨(Multiplicative.ofAdd 2, Multiplicative.ofAdd 2), Multiplicative.ofAdd 1⟩,
   ⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd 1), Multiplicative.ofAdd 3⟩,
   ⟨(Multiplicative.ofAdd 2, Multiplicative.ofAdd 0), Multiplicative.ofAdd 3⟩,
   ⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd 1), Multiplicative.ofAdd 1⟩,
   ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 2), Multiplicative.ofAdd 3⟩,
   ⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd 2), Multiplicative.ofAdd 2⟩,
   ⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd 1), Multiplicative.ofAdd 2⟩}

/-- Complement block $C = G \setminus (A \cup B)$ of size $24$ in
$\mathbb{Z}_3^2 \rtimes \mathbb{Z}_4$. -/
def group8C : Finset Group8 := Finset.univ \ (group8A ∪ group8B)

/-- The 3-block partition `![A, B, C]` of $\mathbb{Z}_3^2 \rtimes \mathbb{Z}_4$. -/
def group8Blocks : Fin 3 → Finset Group8 := ![group8A, group8B, group8C]

private def group8Equiv : Fin 36 ≃ Group8 :=
  (prodEquivFin (prodEquivFin (finZModEquiv 3) (finZModEquiv 3))
    (finZModEquiv 4)).trans SemidirectProduct.equivProd.symm

private def group8IdxA : Fin 3 → Fin 36 := ![0, 12, 24]
private def group8IdxB : Fin 9 → Fin 36 := ![2, 13, 33, 7, 27, 5, 23, 10, 6]

/-- Multiplicative `(36, [3, 9, 24], 18)`-HPDF in $\mathbb{Z}_3^2 \rtimes \mathbb{Z}_4$. -/
theorem isMulHPDF_group8 : IsMulHPDF ![3, 9, 24] 18 group8Blocks := by
  change IsMulHPDF ![3, 9, 24] 18 ![group8A, group8B, Finset.univ \ (group8A ∪ group8B)]
  let mk (a b : ZMod 3) (m : ZMod 4) : Group8 :=
    ⟨(Multiplicative.ofAdd a, Multiplicative.ofAdd b), Multiplicative.ofAdd m⟩
  refine isMulHPDF_threeNineTwentyFour_of_fin36 group8Equiv (fin36Op group8Equiv)
    (fun i j ↦ group8Equiv.apply_symm_apply _) (by decide)
    group8A group8B group8IdxA group8IdxB ?_ ?_ (by decide) (by decide)
  · exact image_univ_fin3_eq group8Equiv group8IdxA ![mk 0 0 0, mk 1 0 0, mk 2 0 0] (by decide)
  · exact image_univ_fin9_eq group8Equiv group8IdxB
      ![mk 0 0 2, mk 1 0 1, mk 2 2 1, mk 0 1 3, mk 2 0 3,
        mk 0 1 1, mk 1 2 3, mk 0 2 2, mk 0 1 2] (by decide)

/-- `Finpartition` form of the `(36, [3, 9, 24], 18)`-HPDF in
$\mathbb{Z}_3^2 \rtimes \mathbb{Z}_4$. -/
theorem isMulHPDFOfSizes_group8 :
    IsMulHPDFOfSizes {3, 9, 24} 18 isMulHPDF_group8.1.toFinpartition :=
  isMulHPDFOfSizes_threeNineTwentyFour isMulHPDF_group8

end Group8

section Group9

/-! ### 9. Group 9: $\mathbb{Z}_2 \times (\mathbb{Z}_3^2 \rtimes \mathbb{Z}_2)$ -/

/-- Action of $\mathbb{Z}_2$ on $\mathbb{Z}_3^2$ sending `ofAdd 0 ↦ id` and `ofAdd 1 ↦ inv`. -/
def act9 : Multiplicative (ZMod 2) →*
    MulAut (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) where
  toFun g := (MulEquiv.inv (Multiplicative (ZMod 3) × Multiplicative (ZMod 3))) ^
    (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' := pow_zmod_add (MulEquiv.ext fun x ↦ by simp [sq, MulAut.mul_apply])

/-- Action of $D_6$ on $\mathbb{Z}_3$ sending `r i ↦ id` and `sr i ↦ inv`. -/
def actD6 : DihedralGroup 3 →* MulAut (Multiplicative (ZMod 3)) where
  toFun
    | DihedralGroup.r _ => 1
    | DihedralGroup.sr _ => MulEquiv.inv (Multiplicative (ZMod 3))
  map_one' := rfl
  map_mul' g h := by rcases g with i | i <;> rcases h with j | j <;> ext x <;> simp

/-- Group 9: $\mathbb{Z}_2 \times (\mathbb{Z}_3^2 \rtimes \mathbb{Z}_2)$. -/
abbrev Group9 : Type := Multiplicative (ZMod 2) ×
  ((Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) ⋊[act9] Multiplicative (ZMod 2))

/-- Alternative realization of Group 9: $\mathbb{Z}_2 \times (\mathbb{Z}_3 \rtimes D_6)$. -/
abbrev Group9Alt : Type :=
  Multiplicative (ZMod 2) × (Multiplicative (ZMod 3) ⋊[actD6] DihedralGroup 3)

private lemma act9_ofAdd_zero : act9 (Multiplicative.ofAdd (0 : ZMod 2)) = 1 := by simp [act9]

private lemma act9_ofAdd_one :
    act9 (Multiplicative.ofAdd (1 : ZMod 2)) =
      MulEquiv.inv (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) := by
  have h1 : (1 : ZMod 2).val = 1 := by decide
  rw [act9, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, h1, pow_one]

private lemma zmod2_mul_cases (k : Multiplicative (ZMod 2)) :
    k = Multiplicative.ofAdd 0 ∨ k = Multiplicative.ofAdd 1 := by
  have h : Multiplicative.toAdd k = 0 ∨ Multiplicative.toAdd k = 1 := by
    revert k; change ∀ x : ZMod 2, x = 0 ∨ x = 1; decide
  rcases h with h | h <;> [left; right] <;> exact Multiplicative.toAdd.injective (by simpa using h)

/-- Explicit isomorphism $\mathbb{Z}_3^2 \rtimes \mathbb{Z}_2 \simeq^* \mathbb{Z}_3 \rtimes D_6$. -/
def semidirect9Iso :
    ((Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) ⋊[act9] Multiplicative (ZMod 2)) ≃*
      (Multiplicative (ZMod 3) ⋊[actD6] DihedralGroup 3) where
  toFun x :=
    match Multiplicative.toAdd x.right with
    | ⟨0, _⟩ => ⟨x.left.1, DihedralGroup.r (Multiplicative.toAdd x.left.2)⟩
    | ⟨_ + 1, _⟩ => ⟨x.left.1, DihedralGroup.sr (-Multiplicative.toAdd x.left.2)⟩
  invFun y :=
    match y.right with
    | DihedralGroup.r i => ⟨(y.left, Multiplicative.ofAdd i), Multiplicative.ofAdd 0⟩
    | DihedralGroup.sr i => ⟨(y.left, Multiplicative.ofAdd (-i)), Multiplicative.ofAdd 1⟩
  left_inv x := by
    rcases x with ⟨⟨a, b⟩, k⟩
    rcases zmod2_mul_cases k with rfl | rfl <;> simp
  right_inv y := by rcases y with ⟨a, i | i⟩ <;> simp
  map_mul' x y := by
    rcases x with ⟨⟨a₁, b₁⟩, k₁⟩; rcases y with ⟨⟨a₂, b₂⟩, k₂⟩
    have h00 : Multiplicative.ofAdd (0 : ZMod 2) * Multiplicative.ofAdd 0 =
        Multiplicative.ofAdd 0 := rfl
    have h01 : Multiplicative.ofAdd (0 : ZMod 2) * Multiplicative.ofAdd 1 =
        Multiplicative.ofAdd 1 := by decide
    have h10 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 0 =
        Multiplicative.ofAdd 1 := by decide
    have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 =
        Multiplicative.ofAdd 0 := by decide
    let mk0 (a b : Multiplicative (ZMod 3)) :
        (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) ⋊[act9] Multiplicative (ZMod 2) :=
      ⟨(a, b), Multiplicative.ofAdd 0⟩
    let mk1 (a b : Multiplicative (ZMod 3)) :
        (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) ⋊[act9] Multiplicative (ZMod 2) :=
      ⟨(a, b), Multiplicative.ofAdd 1⟩
    rcases zmod2_mul_cases k₁ with hk1 | hk1 <;> rcases zmod2_mul_cases k₂ with hk2 | hk2 <;>
      rw [hk1, hk2]
    · dsimp only; rw [SemidirectProduct.mul_right, h00]; ext1
      · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, act9_ofAdd_zero]; rfl
      · change DihedralGroup.r (Multiplicative.toAdd (mk0 a₁ b₁ * mk0 a₂ b₂).left.2) =
          DihedralGroup.r (Multiplicative.toAdd b₁) * DihedralGroup.r (Multiplicative.toAdd b₂)
        rw [SemidirectProduct.mul_left, act9_ofAdd_zero, MulAut.one_apply, Prod.snd_mul,
          toAdd_mul, DihedralGroup.r_mul_r]
    · dsimp only; rw [SemidirectProduct.mul_right, h01]; ext1
      · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, act9_ofAdd_zero]; rfl
      · change DihedralGroup.sr (-Multiplicative.toAdd (mk0 a₁ b₁ * mk1 a₂ b₂).left.2) =
          DihedralGroup.r (Multiplicative.toAdd b₁) * DihedralGroup.sr (-Multiplicative.toAdd b₂)
        rw [SemidirectProduct.mul_left, act9_ofAdd_zero, MulAut.one_apply, Prod.snd_mul,
          toAdd_mul, DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq]; ring
    · dsimp only; rw [SemidirectProduct.mul_right, h10]; ext1
      · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, act9_ofAdd_one]; rfl
      · change DihedralGroup.sr (-Multiplicative.toAdd (mk1 a₁ b₁ * mk0 a₂ b₂).left.2) =
          DihedralGroup.sr (-Multiplicative.toAdd b₁) * DihedralGroup.r (Multiplicative.toAdd b₂)
        rw [SemidirectProduct.mul_left, act9_ofAdd_one, MulEquiv.inv_apply, Prod.snd_mul,
          Prod.snd_inv, toAdd_mul, toAdd_inv, DihedralGroup.sr_mul_r,
          DihedralGroup.sr.injEq]; ring
    · dsimp only; rw [SemidirectProduct.mul_right, h11]; ext1
      · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, act9_ofAdd_one]; rfl
      · change DihedralGroup.r (Multiplicative.toAdd (mk1 a₁ b₁ * mk1 a₂ b₂).left.2) =
          DihedralGroup.sr (-Multiplicative.toAdd b₁) * DihedralGroup.sr (-Multiplicative.toAdd b₂)
        rw [SemidirectProduct.mul_left, act9_ofAdd_one, MulEquiv.inv_apply, Prod.snd_mul,
          Prod.snd_inv, toAdd_mul, toAdd_inv, DihedralGroup.sr_mul_sr,
          DihedralGroup.r.injEq]; ring

/-- Explicit isomorphism between the two realizations of Group 9:
$\mathbb{Z}_2 \times (\mathbb{Z}_3^2 \rtimes \mathbb{Z}_2) \simeq^*
\mathbb{Z}_2 \times (\mathbb{Z}_3 \rtimes D_6)$. -/
def group9Iso : Group9 ≃* Group9Alt :=
  MulEquiv.prodCongr (MulEquiv.refl (Multiplicative (ZMod 2))) semidirect9Iso

/-- First block $A$ of size $3$ in Group 9. -/
def group9A : Finset Group9 :=
  {(Multiplicative.ofAdd 0, ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 0),
    Multiplicative.ofAdd 0⟩),
   (Multiplicative.ofAdd 0, ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 1),
    Multiplicative.ofAdd 0⟩),
   (Multiplicative.ofAdd 0, ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 2),
    Multiplicative.ofAdd 0⟩)}

/-- Second block $B$ of size $9$ in Group 9. -/
def group9B : Finset Group9 :=
  {(Multiplicative.ofAdd 1, ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 1),
    Multiplicative.ofAdd 1⟩),
   (Multiplicative.ofAdd 1, ⟨(Multiplicative.ofAdd 2, Multiplicative.ofAdd 0),
    Multiplicative.ofAdd 0⟩),
   (Multiplicative.ofAdd 0, ⟨(Multiplicative.ofAdd 2, Multiplicative.ofAdd 0),
    Multiplicative.ofAdd 1⟩),
   (Multiplicative.ofAdd 1, ⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd 1),
    Multiplicative.ofAdd 0⟩),
   (Multiplicative.ofAdd 0, ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 0),
    Multiplicative.ofAdd 1⟩),
   (Multiplicative.ofAdd 1, ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 2),
    Multiplicative.ofAdd 0⟩),
   (Multiplicative.ofAdd 0, ⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd 0),
    Multiplicative.ofAdd 1⟩),
   (Multiplicative.ofAdd 1, ⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd 2),
    Multiplicative.ofAdd 1⟩),
   (Multiplicative.ofAdd 1, ⟨(Multiplicative.ofAdd 2, Multiplicative.ofAdd 0),
    Multiplicative.ofAdd 1⟩)}

/-- Complement block $C = G \setminus (A \cup B)$ of size $24$ in Group 9. -/
def group9C : Finset Group9 := Finset.univ \ (group9A ∪ group9B)

/-- The 3-block partition `![A, B, C]` of Group 9. -/
def group9Blocks : Fin 3 → Finset Group9 := ![group9A, group9B, group9C]

/-- Image of `group9Blocks` under `group9Iso` in
$\mathbb{Z}_2 \times (\mathbb{Z}_3 \rtimes D_6)$. -/
def group9AltBlocks : Fin 3 → Finset Group9Alt :=
  fun i ↦ (group9Blocks i).map group9Iso.toEmbedding

private def group9Equiv : Fin 36 ≃ Group9 :=
  (prodEquivFin (finZModEquiv 2)
    (prodEquivFin (prodEquivFin (finZModEquiv 3) (finZModEquiv 3)) (finZModEquiv 2))).trans
    (Equiv.prodCongr (Equiv.refl _) SemidirectProduct.equivProd.symm)

private def group9IdxA : Fin 3 → Fin 36 := ![6, 8, 10]
private def group9IdxB : Fin 9 → Fin 36 := ![27, 30, 13, 20, 7, 28, 1, 23, 31]

/-- Multiplicative `(36, [3, 9, 24], 18)`-HPDF in
$\mathbb{Z}_2 \times (\mathbb{Z}_3^2 \rtimes \mathbb{Z}_2)$. -/
theorem isMulHPDF_group9 : IsMulHPDF ![3, 9, 24] 18 group9Blocks := by
  change IsMulHPDF ![3, 9, 24] 18 ![group9A, group9B, Finset.univ \ (group9A ∪ group9B)]
  let mk (z : ZMod 2) (a b : ZMod 3) (m : ZMod 2) : Group9 :=
    (Multiplicative.ofAdd z, ⟨(Multiplicative.ofAdd a, Multiplicative.ofAdd b),
      Multiplicative.ofAdd m⟩)
  refine isMulHPDF_threeNineTwentyFour_of_fin36 group9Equiv (fin36Op group9Equiv)
    (fun i j ↦ group9Equiv.apply_symm_apply _) (by decide)
    group9A group9B group9IdxA group9IdxB ?_ ?_ (by decide) (by decide)
  · exact image_univ_fin3_eq group9Equiv group9IdxA
      ![mk 0 1 0 0, mk 0 1 1 0, mk 0 1 2 0] (by decide)
  · exact image_univ_fin9_eq group9Equiv group9IdxB
      ![mk 1 1 1 1, mk 1 2 0 0, mk 0 2 0 1, mk 1 0 1 0, mk 0 1 0 1,
        mk 1 1 2 0, mk 0 0 0 1, mk 1 0 2 1, mk 1 2 0 1] (by decide)

/-- `Finpartition` form of the `(36, [3, 9, 24], 18)`-HPDF in
$\mathbb{Z}_2 \times (\mathbb{Z}_3^2 \rtimes \mathbb{Z}_2)$. -/
theorem isMulHPDFOfSizes_group9 :
    IsMulHPDFOfSizes {3, 9, 24} 18 isMulHPDF_group9.1.toFinpartition :=
  isMulHPDFOfSizes_threeNineTwentyFour isMulHPDF_group9

/-- Multiplicative `(36, [3, 9, 24], 18)`-HPDF in
$\mathbb{Z}_2 \times (\mathbb{Z}_3 \rtimes D_6)$. -/
theorem isMulHPDF_group9Alt : IsMulHPDF ![3, 9, 24] 18 group9AltBlocks :=
  (isMulHPDF_map_mulEquiv_iff group9Iso).mpr isMulHPDF_group9

/-- `Finpartition` form of the `(36, [3, 9, 24], 18)`-HPDF in
$\mathbb{Z}_2 \times (\mathbb{Z}_3 \rtimes D_6)$. -/
theorem isMulHPDFOfSizes_group9Alt :
    IsMulHPDFOfSizes {3, 9, 24} 18 isMulHPDF_group9Alt.1.toFinpartition :=
  isMulHPDFOfSizes_threeNineTwentyFour isMulHPDF_group9Alt

end Group9

section PairwiseNonIsomorphism

/-! ### 10. Centers, Signatures, and Pairwise Non-Isomorphisms of All 9 Groups -/

private lemma natCard_center_prod {G H : Type*} [Group G] [Group H] :
    Nat.card (Subgroup.center (G × H)) =
      Nat.card (Subgroup.center G) * Nat.card (Subgroup.center H) := by
  rw [Subgroup.center_prod, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod]

private lemma zpow_eq_one_or_self_of_sq_eq_one {G : Type*} [Group G] {x : G}
    (hx : x ^ 2 = 1) (k : ℤ) : x ^ k = 1 ∨ x ^ k = x := by
  have hxinv : x⁻¹ = x := inv_eq_iff_mul_eq_one.mpr (by simpa [sq] using hx)
  induction k using Int.induction_on with
  | zero => left; simp
  | succ k ih =>
    rcases ih with h | h <;> [right; left]
    · rw [zpow_add, zpow_one, h, one_mul]
    · rw [zpow_add, zpow_one, h, ← sq, hx]
  | pred k ih =>
    rcases ih with h | h <;> [right; left]
    · rw [zpow_sub, zpow_one, h, one_mul, hxinv]
    · rw [zpow_sub, zpow_one, h, hxinv, ← sq, hx]

private lemma center_quaternion3 :
    Subgroup.center (QuaternionGroup 3) = Subgroup.zpowers (QuaternionGroup.a (3 : ZMod 6)) := by
  ext q; rw [Subgroup.mem_center_iff, Subgroup.mem_zpowers_iff]
  constructor
  · intro hq; cases q with
    | a i =>
      have h1 := hq (QuaternionGroup.xa 0)
      rw [QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa, QuaternionGroup.xa.injEq,
        zero_add, zero_sub] at h1
      have hi : i = 0 ∨ i = 3 := by revert h1; revert i; decide
      rcases hi with rfl | rfl <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]
    | xa i =>
      have h1 := hq (QuaternionGroup.a 1)
      rw [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a, QuaternionGroup.xa.injEq] at h1
      exfalso; revert h1; revert i; decide
  · rintro ⟨k, rfl⟩ g
    rcases zpow_eq_one_or_self_of_sq_eq_one (by decide :
        (QuaternionGroup.a (3 : ZMod (2 * 3))) ^ 2 = 1) k with hk1 | hk3
    · simp [hk1]
    · rw [hk3]; cases g with
      | a j => simp [add_comm]
      | xa j =>
        rw [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a, QuaternionGroup.xa.injEq]
        have h3 : (3 : ZMod (2 * 3)) = -3 := by decide
        rw [sub_eq_add_neg, add_comm, ← h3, add_comm]

private lemma center_group7 :
    Subgroup.center Group7 = Subgroup.zpowers ⟨1, QuaternionGroup.a (3 : ZMod 6)⟩ := by
  ext ⟨c, q⟩; rw [Subgroup.mem_center_iff, Subgroup.mem_zpowers_iff]
  constructor
  · intro h
    have h1 := h ⟨Multiplicative.ofAdd 1, 1⟩
    have hact : act7 q (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 := by
      have h1l := congrArg SemidirectProduct.left h1
      simp only [SemidirectProduct.mul_left, map_one, MulAut.one_apply] at h1l
      rw [mul_comm] at h1l
      exact (mul_left_cancel h1l).symm
    cases q with
    | a i =>
      have h2 := h ⟨1, QuaternionGroup.xa 0⟩
      have hleft : act7 (QuaternionGroup.xa 0) c = c := by
        simpa [SemidirectProduct.mul_left] using congrArg SemidirectProduct.left h2
      have hc : c = 1 := by
        apply Multiplicative.toAdd.injective
        have : ∀ x : ZMod 3, -x = x → x = 0 := by decide
        exact this _ (congrArg Multiplicative.toAdd hleft)
      subst hc
      have hright := congrArg SemidirectProduct.right h2
      simp only [SemidirectProduct.mul_right, QuaternionGroup.xa_mul_a,
        QuaternionGroup.a_mul_xa, QuaternionGroup.xa.injEq, zero_add, zero_sub] at hright
      have hi : i = 0 ∨ i = 3 := by revert hright; revert i; decide
      rcases hi with rfl | rfl <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]
    | xa i =>
      exfalso
      have hne : ∀ k : ZMod (2 * 3),
          act7 (QuaternionGroup.xa k) (Multiplicative.ofAdd 1) ≠
            Multiplicative.ofAdd 1 := by decide
      exact absurd hact (hne i)
  · rintro ⟨k, hk⟩ ⟨d, r⟩
    rw [← hk]
    rcases zpow_eq_one_or_self_of_sq_eq_one (by decide :
        (⟨1, QuaternionGroup.a (3 : ZMod 6)⟩ : Group7) ^ 2 = 1) k with hk1 | hk3
    · simp only [hk1, one_mul, mul_one]
    · rw [hk3]; ext1
      · have hact1 : act7 (QuaternionGroup.a (3 : ZMod (2 * 3))) = 1 := rfl
        rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, hact1, MulAut.one_apply,
          map_one, one_mul, mul_one]
      · simp only [SemidirectProduct.mul_right]; cases r with
        | a j => simp [add_comm]
        | xa j =>
          simp only [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a, QuaternionGroup.xa.injEq]
          have h3 : (3 : ZMod (2 * 3)) = -3 := by decide
          rw [sub_eq_add_neg, add_comm, ← h3, add_comm]

private lemma center_group8 : Subgroup.center Group8 = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]; rintro ⟨⟨a, b⟩, m⟩ h
  rw [Subgroup.mem_center_iff] at h
  have h1 := congrArg SemidirectProduct.left (h ⟨1, Multiplicative.ofAdd 1⟩)
  simp only [SemidirectProduct.mul_left, map_one, one_mul, mul_one] at h1
  rw [← ofAdd_toAdd a, ← ofAdd_toAdd b, act8_ofAdd_one] at h1
  have h11 : -Multiplicative.toAdd b = Multiplicative.toAdd a := by
    simpa using congrArg (fun p ↦ Multiplicative.toAdd p.1) h1
  have h12 : Multiplicative.toAdd a = Multiplicative.toAdd b := by
    simpa using congrArg (fun p ↦ Multiplicative.toAdd p.2) h1
  have ha : Multiplicative.toAdd a = 0 := by
    revert h11 h12; generalize Multiplicative.toAdd a = xa; generalize Multiplicative.toAdd b = xb
    revert xa xb; decide
  have hb : Multiplicative.toAdd b = 0 := by rw [← h12, ha]
  have ha1 : a = 1 := Multiplicative.toAdd.injective ha
  have hb1 : b = 1 := Multiplicative.toAdd.injective hb
  subst ha1; subst hb1
  have h2' : act8 m (Multiplicative.ofAdd 1, 1) = (Multiplicative.ofAdd 1, 1) := by
    have h2l := congrArg SemidirectProduct.left (h ⟨(Multiplicative.ofAdd 1, 1), 1⟩)
    simp only [SemidirectProduct.mul_left, map_one, MulAut.one_apply] at h2l
    rw [show ((1, 1) : Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) = 1 from rfl,
      one_mul, mul_one] at h2l
    exact h2l.symm
  have hm : m = 1 := by
    have : ∀ k : ZMod 4,
        act8 (Multiplicative.ofAdd k) (Multiplicative.ofAdd 1, (1 : Multiplicative (ZMod 3))) =
          (Multiplicative.ofAdd 1, 1) → k = 0 := by decide
    exact Multiplicative.toAdd.injective (this (Multiplicative.toAdd m) (by simpa using h2'))
  subst hm; rfl

private lemma center_semidirect9 :
    Subgroup.center ((Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) ⋊[act9]
      Multiplicative (ZMod 2)) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]; rintro ⟨⟨a, b⟩, m⟩ h
  rw [Subgroup.mem_center_iff] at h
  have h1 := congrArg SemidirectProduct.left (h ⟨1, Multiplicative.ofAdd 1⟩)
  simp only [SemidirectProduct.mul_left, map_one, one_mul, mul_one, act9_ofAdd_one,
    MulEquiv.inv_apply] at h1
  have ha : a = 1 := by
    have ha' := congrArg (fun p ↦ Multiplicative.toAdd p.1) h1
    apply Multiplicative.toAdd.injective
    have : ∀ x : ZMod 3, -x = x → x = 0 := by decide
    exact this _ (by simpa using ha')
  have hb : b = 1 := by
    have hb' := congrArg (fun p ↦ Multiplicative.toAdd p.2) h1
    apply Multiplicative.toAdd.injective
    have : ∀ x : ZMod 3, -x = x → x = 0 := by decide
    exact this _ (by simpa using hb')
  subst ha; subst hb
  have h2' : act9 m (Multiplicative.ofAdd 1, 1) = (Multiplicative.ofAdd 1, 1) := by
    have h2l := congrArg SemidirectProduct.left (h ⟨(Multiplicative.ofAdd 1, 1), 1⟩)
    simp only [SemidirectProduct.mul_left, map_one, MulAut.one_apply] at h2l
    rw [show ((1, 1) : Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) = 1 from rfl,
      one_mul, mul_one] at h2l
    exact h2l.symm
  have hm : m = 1 := by
    have : ∀ k : ZMod 2,
        act9 (Multiplicative.ofAdd k) (Multiplicative.ofAdd 1, (1 : Multiplicative (ZMod 3))) =
          (Multiplicative.ofAdd 1, 1) → k = 0 := by decide
    exact Multiplicative.toAdd.injective (this (Multiplicative.toAdd m) (by simpa using h2'))
  subst hm; rfl

private lemma natCard_center_mul_zmod (n : ℕ) [NeZero n] :
    Nat.card (Subgroup.center (Multiplicative (ZMod n))) = n := by
  rw [CommGroup.center_eq_top, Subgroup.card_top, Nat.card_eq_fintype_card,
    Fintype.card_congr Multiplicative.toAdd, ZMod.card]

private lemma groupSignature_eq_of_fin36 {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (e : Fin 36 ≃ G) (op : Fin 36 → Fin 36 → Fin 36)
    (hop : ∀ i j, e (op i j) = e i * (e j)⁻¹) (hi₀ : e 0 = 1) {c inv : ℕ}
    (hc : Nat.card (Subgroup.center G) = c)
    (hinv : #((Finset.univ : Finset (Fin 36)).filter fun k ↦ k ≠ 0 ∧ op 0 k = k) = inv) :
    groupSignature G = (c, inv) := by
  rw [groupSignature_def]
  exact Prod.ext hc ((card_involutions_of_fin36 e op hop hi₀).trans hinv)

/-- `groupSignature Group1 = (36, 3)`. -/
theorem groupSignature_group1 : groupSignature Group1 = (36, 3) :=
  groupSignature_eq_of_fin36 group1Equiv (fin36Op group1Equiv)
    (fun i j ↦ group1Equiv.apply_symm_apply _) (by decide)
    (by rw [CommGroup.center_eq_top, Subgroup.card_top, Nat.card_eq_fintype_card,
      ← Fintype.card_congr group1Equiv]; simp) (by decide)

/-- `groupSignature Group2 = (36, 1)`. -/
theorem groupSignature_group2 : groupSignature Group2 = (36, 1) :=
  groupSignature_eq_of_fin36 group2Equiv (fin36Op group2Equiv)
    (fun i j ↦ group2Equiv.apply_symm_apply _) (by decide)
    (by rw [CommGroup.center_eq_top, Subgroup.card_top, Nat.card_eq_fintype_card,
      ← Fintype.card_congr group2Equiv]; simp) (by decide)

/-- `groupSignature Group3 = (6, 1)`. -/
theorem groupSignature_group3 : groupSignature Group3 = (6, 1) :=
  groupSignature_eq_of_fin36 group3Equiv (fin36Op group3Equiv)
    (fun i j ↦ group3Equiv.apply_symm_apply _) (by decide)
    (by rw [natCard_center_prod, natCard_center_mul_zmod, center_quaternion3, Nat.card_zpowers,
      show orderOf (QuaternionGroup.a (3 : ZMod (2 * 3))) = 2 by
        rw [QuaternionGroup.orderOf_a]; decide]) (by decide)

/-- `groupSignature Group4 = (1, 15)`. -/
theorem groupSignature_group4 : groupSignature Group4 = (1, 15) :=
  groupSignature_eq_of_fin36 group4Equiv (fin36Op group4Equiv)
    (fun i j ↦ group4Equiv.apply_symm_apply _) (by decide)
    (by rw [natCard_center_prod, DihedralGroup.center_eq_bot_of_odd_ne_one (by decide) (by decide),
      Subgroup.card_bot, one_mul]) (by decide)

/-- `groupSignature Group5 = (6, 7)`. -/
theorem groupSignature_group5 : groupSignature Group5 = (6, 7) :=
  groupSignature_eq_of_fin36 group5Equiv (fin36Op group5Equiv)
    (fun i j ↦ group5Equiv.apply_symm_apply _) (by decide)
    (by rw [natCard_center_prod, natCard_center_mul_zmod,
      DihedralGroup.center_eq_bot_of_odd_ne_one (by decide) (by decide),
      Subgroup.card_bot, mul_one]) (by decide)

/-- `groupSignature Group6 = (3, 3)`. -/
theorem groupSignature_group6 : groupSignature Group6 = (3, 3) :=
  groupSignature_eq_of_fin36 group6Equiv group6Op group6Op_spec (by decide)
    (by rw [natCard_center_prod, natCard_center_mul_zmod,
      alternatingGroup.center_eq_bot (by simp), Subgroup.card_bot, mul_one]) (by decide)

/-- `groupSignature Group7 = (2, 1)`. -/
theorem groupSignature_group7 : groupSignature Group7 = (2, 1) :=
  groupSignature_eq_of_fin36 group7Equiv (fin36Op group7Equiv)
    (fun i j ↦ group7Equiv.apply_symm_apply _) (by decide)
    (by rw [center_group7, Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide))
    (by decide)

/-- `groupSignature Group8 = (1, 9)`. -/
theorem groupSignature_group8 : groupSignature Group8 = (1, 9) :=
  groupSignature_eq_of_fin36 group8Equiv (fin36Op group8Equiv)
    (fun i j ↦ group8Equiv.apply_symm_apply _) (by decide)
    (by rw [center_group8, Subgroup.card_bot]) (by decide)

/-- `groupSignature Group9 = (2, 19)`. -/
theorem groupSignature_group9 : groupSignature Group9 = (2, 19) :=
  groupSignature_eq_of_fin36 group9Equiv (fin36Op group9Equiv)
    (fun i j ↦ group9Equiv.apply_symm_apply _) (by decide)
    (by rw [natCard_center_prod, natCard_center_mul_zmod, center_semidirect9,
      Subgroup.card_bot, mul_one]) (by decide)

/-- `groupSignature Group9Alt = (2, 19)`. -/
theorem groupSignature_group9Alt : groupSignature Group9Alt = (2, 19) := by
  rw [← groupSignature_congr group9Iso, groupSignature_group9]

/-- Indexed family of the nine non-isomorphic order-36 groups. -/
def Order36Group : Fin 9 → Type
  | ⟨0, _⟩ => Group1 | ⟨1, _⟩ => Group2 | ⟨2, _⟩ => Group3
  | ⟨3, _⟩ => Group4 | ⟨4, _⟩ => Group5 | ⟨5, _⟩ => Group6
  | ⟨6, _⟩ => Group7 | ⟨7, _⟩ => Group8 | ⟨8, _⟩ => Group9

/-- Canonical `Group` instance on each `Order36Group i`. -/
instance instGroupOrder36Group (i : Fin 9) : Group (Order36Group i) := match i with
  | ⟨0, _⟩ => inferInstanceAs (Group Group1) | ⟨1, _⟩ => inferInstanceAs (Group Group2)
  | ⟨2, _⟩ => inferInstanceAs (Group Group3) | ⟨3, _⟩ => inferInstanceAs (Group Group4)
  | ⟨4, _⟩ => inferInstanceAs (Group Group5) | ⟨5, _⟩ => inferInstanceAs (Group Group6)
  | ⟨6, _⟩ => inferInstanceAs (Group Group7) | ⟨7, _⟩ => inferInstanceAs (Group Group8)
  | ⟨8, _⟩ => inferInstanceAs (Group Group9)

/-- Canonical `Fintype` instance on each `Order36Group i`. -/
instance instFintypeOrder36Group (i : Fin 9) : Fintype (Order36Group i) := match i with
  | ⟨0, _⟩ => inferInstanceAs (Fintype Group1) | ⟨1, _⟩ => inferInstanceAs (Fintype Group2)
  | ⟨2, _⟩ => inferInstanceAs (Fintype Group3) | ⟨3, _⟩ => inferInstanceAs (Fintype Group4)
  | ⟨4, _⟩ => inferInstanceAs (Fintype Group5) | ⟨5, _⟩ => inferInstanceAs (Fintype Group6)
  | ⟨6, _⟩ => inferInstanceAs (Fintype Group7) | ⟨7, _⟩ => inferInstanceAs (Fintype Group8)
  | ⟨8, _⟩ => inferInstanceAs (Fintype Group9)

/-- Canonical `DecidableEq` instance on each `Order36Group i`. -/
instance instDecidableEqOrder36Group (i : Fin 9) : DecidableEq (Order36Group i) := match i with
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq Group1) | ⟨1, _⟩ => inferInstanceAs (DecidableEq Group2)
  | ⟨2, _⟩ => inferInstanceAs (DecidableEq Group3) | ⟨3, _⟩ => inferInstanceAs (DecidableEq Group4)
  | ⟨4, _⟩ => inferInstanceAs (DecidableEq Group5) | ⟨5, _⟩ => inferInstanceAs (DecidableEq Group6)
  | ⟨6, _⟩ => inferInstanceAs (DecidableEq Group7) | ⟨7, _⟩ => inferInstanceAs (DecidableEq Group8)
  | ⟨8, _⟩ => inferInstanceAs (DecidableEq Group9)

/-- Signature table `groupSignature (Order36Group i)` for `i : Fin 9`. -/
theorem groupSignature_order36Group (i : Fin 9) :
    groupSignature (Order36Group i) =
      (![(36, 3), (36, 1), (6, 1), (1, 15), (6, 7), (3, 3), (2, 1), (1, 9), (2, 19)] :
        Fin 9 → ℕ × ℕ) i := by
  fin_cases i <;> [exact groupSignature_group1; exact groupSignature_group2;
    exact groupSignature_group3; exact groupSignature_group4; exact groupSignature_group5;
    exact groupSignature_group6; exact groupSignature_group7; exact groupSignature_group8;
    exact groupSignature_group9]

/-- All $\binom{9}{2} = 36$ pairs of distinct groups in `Order36Group` are non-isomorphic. -/
theorem order36Group_pairwise_not_mulEquiv {i j : Fin 9} (hij : i ≠ j) :
    IsEmpty (Order36Group i ≃* Order36Group j) := by
  refine not_mulEquiv_of_groupSignature_ne ?_
  rw [groupSignature_order36Group i, groupSignature_order36Group j]
  revert hij; revert i j; decide

/-- Summary theorem: every one of the nine non-isomorphic order-36 groups admits a
`(36, [3, 9, 24], 18)`-HPDF (`IsMulHPDFOfSizes {3, 9, 24} 18 P`), and the nine groups are
pairwise non-isomorphic. -/
theorem nineOrder36HPDFs :
    (∀ i : Fin 9, ∃ P : Finpartition (Finset.univ : Finset (Order36Group i)),
      IsMulHPDFOfSizes {3, 9, 24} 18 P) ∧
      (∀ i j : Fin 9, i ≠ j → IsEmpty (Order36Group i ≃* Order36Group j)) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ order36Group_pairwise_not_mulEquiv hij⟩
  fin_cases i <;> [exact ⟨_, isMulHPDFOfSizes_group1⟩; exact ⟨_, isMulHPDFOfSizes_group2⟩;
    exact ⟨_, isMulHPDFOfSizes_group3⟩; exact ⟨_, isMulHPDFOfSizes_group4⟩;
    exact ⟨_, isMulHPDFOfSizes_group5⟩; exact ⟨_, isMulHPDFOfSizes_group6⟩;
    exact ⟨_, isMulHPDFOfSizes_group7⟩; exact ⟨_, isMulHPDFOfSizes_group8⟩;
    exact ⟨_, isMulHPDFOfSizes_group9⟩]

end PairwiseNonIsomorphism

end Papers.arxiv_2307_09852
