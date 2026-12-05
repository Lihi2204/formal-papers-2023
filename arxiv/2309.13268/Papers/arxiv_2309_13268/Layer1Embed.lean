module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Derandomization
   of quantum algorithm for triangle finding", arXiv:2309.13268,
   https://arxiv.org/abs/2309.13268, DOI: https://doi.org/10.1016/j.ic.2025.105295. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13268.Layer1
public import Papers.arxiv_2309_13268.Layer1Update
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layer 1 Full Johnson Edge-Walk Space and 10-Dimensional Invariant Subspace Embedding

This module embeds the 10-dimensional invariant subspace `ℋ₀ = ℂ¹⁰` (`Layer1Subspace.lean`,
`main.tex:789-835`) isometrically into the full Johnson edge-walk position space
`EuclideanSpace ℂ (L1EdgePos n r)` for any 3-element target triangle `Δ ⊆ Fin n`:

* `L1EdgePos n r`: boxed pair `(R₁', R₁)` of `r`-subsets of `Fin n`.
* `l1EdgeFinset n r`, `l1FullSwap`, `l1FullPhiA`, `l1FullSubA`, `l1FullWalk`, `l1FullInit`: full
  edge-walk space operators on `J(n, r)` (`W = S (2 A A† - I)`).
* `l1Class n r Δ i` (`i : Fin 10`): partition of directed edges `(R₁', R₁)` of `J(n, r)` by
  `(|R₁ ∩ Δ|, |R₁' ∩ Δ|) ∈ {(0,0),(0,1),(1,0),(1,1),(1,2),(2,1),(2,2),(2,3),(3,2),(3,3)}`.
* `l1Sub10Embed`: linear isometry `ℂ¹⁰ →ₗᵢ[ℂ] EuclideanSpace ℂ (L1EdgePos n r)` intertwining
  `l1Init`, `l1Swap`, `l1SubA`, `l1Walk`, and target reflection `l1Target = e₃` (`|R₁ ∩ Δ| = 1 ∧
  |R₁' ∩ Δ| = 1`).
-/

public section

namespace Papers.arxiv_2309_13268

open Finset Cslib.Quantum
open scoped InnerProductSpace BigOperators

/-! ### 1. Full Johnson Edge-Walk Position Space and Operators -/

/-- Directed pair `(R₁', R₁)` of `r`-element subsets of `Fin n` (Layer-1 edge-walk position). -/
@[ext] structure L1EdgePos (n r : ℕ) where
  /-- Adjacent neighbor `r`-subset `R₁'`. -/
  R₁' : SubsetCard n r
  /-- Current `r`-subset `R₁`. -/
  R₁ : SubsetCard n r
  deriving DecidableEq

/-- Equivalence between `L1EdgePos n r` and `SubsetCard n r × SubsetCard n r`. -/
@[expose] def L1EdgePos.equivProd (n r : ℕ) :
    L1EdgePos n r ≃ SubsetCard n r × SubsetCard n r where
  toFun p := (p.R₁', p.R₁)
  invFun t := ⟨t.1, t.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

instance (n r : ℕ) : Fintype (L1EdgePos n r) :=
  Fintype.ofEquiv _ (L1EdgePos.equivProd n r).symm

/-- Finset of all directed edges `(R₁', R₁)` of the Johnson graph `J(n, r)`. -/
@[expose] def l1EdgeFinset (n r : ℕ) : Finset (L1EdgePos n r) :=
  Finset.univ.filter fun p ↦ JohnsonAdj p.R₁ p.R₁'

theorem mem_l1EdgeFinset_iff {n r : ℕ} {p : L1EdgePos n r} :
    p ∈ l1EdgeFinset n r ↔ JohnsonAdj p.R₁ p.R₁' := by
  simp [l1EdgeFinset]

/-- Swap permutation `(R₁', R₁) ↦ (R₁, R₁')` on `L1EdgePos n r`. -/
@[expose] def l1FullSwapPerm (n r : ℕ) : Equiv.Perm (L1EdgePos n r) where
  toFun p := ⟨p.R₁, p.R₁'⟩
  invFun p := ⟨p.R₁, p.R₁'⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

theorem l1FullSwapPerm_apply (n r : ℕ) (p : L1EdgePos n r) :
    l1FullSwapPerm n r p = ⟨p.R₁, p.R₁'⟩ := rfl

theorem l1FullSwapPerm_involutive (n r : ℕ) (p : L1EdgePos n r) :
    l1FullSwapPerm n r (l1FullSwapPerm n r p) = p := rfl

/-- Swap unitary `S` on `EuclideanSpace ℂ (L1EdgePos n r)`. -/
@[expose] noncomputable def l1FullSwap (n r : ℕ) :
    EuclideanSpace ℂ (L1EdgePos n r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (L1EdgePos n r) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (l1FullSwapPerm n r)

theorem l1FullSwap_apply (n r : ℕ) (φ : EuclideanSpace ℂ (L1EdgePos n r)) (p : L1EdgePos n r) :
    (l1FullSwap n r φ) p = φ (l1FullSwapPerm n r p) := by rfl

/-- Neighbor fiber state `|φ(R₁)⟩` uniform over all Johnson neighbors `R₁'` of `R₁`. -/
@[expose] noncomputable def l1FullPhiA (n r : ℕ) (R₁ : SubsetCard n r) :
    EuclideanSpace ℂ (L1EdgePos n r) :=
  uniformState (Finset.univ.filter fun p : L1EdgePos n r ↦ p.R₁ = R₁ ∧ JohnsonAdj R₁ p.R₁')

theorem l1FullPhiA_eq_zero_of_not {n r : ℕ} {R₁ : SubsetCard n r} {p : L1EdgePos n r}
    (h : ¬ (p.R₁ = R₁ ∧ JohnsonAdj R₁ p.R₁')) : l1FullPhiA n r R₁ p = 0 := by
  simp [l1FullPhiA, uniformState_apply, h]

/-- Full diffusion column subspace `span { l1FullPhiA n r R₁ }`. -/
@[expose] noncomputable def l1FullSubA (n r : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (L1EdgePos n r)) :=
  Submodule.span ℂ (Set.range (l1FullPhiA n r))

theorem l1FullPhiA_mem_l1FullSubA (n r : ℕ) (R₁ : SubsetCard n r) :
    l1FullPhiA n r R₁ ∈ l1FullSubA n r :=
  Submodule.subset_span ⟨R₁, rfl⟩

theorem mem_orthogonal_l1FullSubA_iff {n r : ℕ} {ψ : EuclideanSpace ℂ (L1EdgePos n r)} :
    ψ ∈ (l1FullSubA n r)ᗮ ↔ ∀ R : SubsetCard n r, ⟪l1FullPhiA n r R, ψ⟫_ℂ = 0 := by
  rw [l1FullSubA, Submodule.mem_orthogonal]
  constructor
  · intro h R; exact h _ (Submodule.subset_span ⟨R, rfl⟩)
  · intro h u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left, h1, h2, add_zero])
      (fun c _ _ h1 ↦ by rw [inner_smul_left, h1, mul_zero]) hu
    rintro _ ⟨R, rfl⟩; exact h R

theorem l1FullSubA_le_iff {n r : ℕ} {S : Submodule ℂ (EuclideanSpace ℂ (L1EdgePos n r))} :
    l1FullSubA n r ≤ S ↔ ∀ R : SubsetCard n r, l1FullPhiA n r R ∈ S := by
  rw [l1FullSubA, Submodule.span_le]
  constructor
  · intro h R; exact h ⟨R, rfl⟩
  · rintro h _ ⟨R, rfl⟩; exact h R

/-- Full Layer-1 quantum edge-walk step `W = S (2 A A† - I)` on `L1EdgePos n r`. -/
@[expose] noncomputable def l1FullWalk (n r : ℕ) :
    EuclideanSpace ℂ (L1EdgePos n r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (L1EdgePos n r) :=
  ((phaseShift (l1FullSubA n r) Real.pi).trans (negEquiv _)).trans (l1FullSwap n r)

theorem l1FullWalk_apply (n r : ℕ) (φ : EuclideanSpace ℂ (L1EdgePos n r)) (p : L1EdgePos n r) :
    (l1FullWalk n r φ) p =
      (((phaseShift (l1FullSubA n r) Real.pi).trans (negEquiv _)) φ) (l1FullSwapPerm n r p) := by
  simp only [l1FullWalk, LinearIsometryEquiv.trans_apply, l1FullSwap_apply]

/-- Uniform superposition over all directed edges of `J(n, r)`. -/
@[expose] noncomputable def l1FullInit (n r : ℕ) : EuclideanSpace ℂ (L1EdgePos n r) :=
  uniformState (l1EdgeFinset n r)

theorem l1FullInit_apply (n r : ℕ) (p : L1EdgePos n r) :
    l1FullInit n r p =
      if p ∈ l1EdgeFinset n r then ((Real.sqrt ((l1EdgeFinset n r).card : ℝ) : ℂ)⁻¹) else 0 :=
  uniformState_apply _ _

theorem l1FullInit_mem_of_ket_mem {n r : ℕ}
    {S : Submodule ℂ (EuclideanSpace ℂ (L1EdgePos n r))}
    (h : ∀ p ∈ l1EdgeFinset n r, ket p ∈ S) : l1FullInit n r ∈ S :=
  uniformState_mem_of_single_mem h

/-! ### 2. Combinatorial Counting of the 10 Johnson Edge Classes -/

/-- Pair `(|R₁ ∩ Δ|, |R₁' ∩ Δ|)` associated with each basis index `i : Fin 10`. -/
@[expose] def l1ClassPair (i : Fin 10) : ℕ × ℕ :=
  match i.1 with
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1) | 4 => (1, 2)
  | 5 => (2, 1) | 6 => (2, 2) | 7 => (2, 3) | 8 => (3, 2) | _ => (3, 3)

/-- Directed Johnson edges `(R₁', R₁)` belonging to class `i : Fin 10` relative to `Δ`. -/
@[expose] def l1Class (n r : ℕ) (Δ : Finset (Fin n)) (i : Fin 10) : Finset (L1EdgePos n r) :=
  (l1EdgeFinset n r).filter fun p ↦
    (p.R₁.val ∩ Δ).card = (l1ClassPair i).1 ∧ (p.R₁'.val ∩ Δ).card = (l1ClassPair i).2

theorem mem_l1Class_iff {n r : ℕ} {Δ : Finset (Fin n)} {i : Fin 10} {p : L1EdgePos n r} :
    p ∈ l1Class n r Δ i ↔
      JohnsonAdj p.R₁ p.R₁' ∧
        (p.R₁.val ∩ Δ).card = (l1ClassPair i).1 ∧ (p.R₁'.val ∩ Δ).card = (l1ClassPair i).2 := by
  simp [l1Class, l1EdgeFinset]

/-- Subspace of marked Layer-1 edges `|R₁ ∩ Δ| = 1 ∧ |R₁' ∩ Δ| = 1` (class `3`). -/
@[expose] noncomputable def l1FullMarkedSubspace (n r : ℕ) (Δ : Finset (Fin n)) :
    Submodule ℂ (EuclideanSpace ℂ (L1EdgePos n r)) :=
  Submodule.span ℂ ((fun p ↦ ket p) '' (l1Class n r Δ 3 : Set (L1EdgePos n r)))

theorem ket_mem_l1FullMarkedSubspace {n r : ℕ} {Δ : Finset (Fin n)} {p : L1EdgePos n r}
    (hp : p ∈ l1Class n r Δ 3) : ket p ∈ l1FullMarkedSubspace n r Δ :=
  Submodule.subset_span ⟨p, hp, rfl⟩

theorem ket_mem_orthogonal_l1FullMarkedSubspace {n r : ℕ} {Δ : Finset (Fin n)} {p : L1EdgePos n r}
    (hp : p ∉ l1Class n r Δ 3) : ket p ∈ (l1FullMarkedSubspace n r Δ)ᗮ := by
  rw [Submodule.mem_orthogonal]; intro u hu
  unfold l1FullMarkedSubspace at hu
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
  rintro _ ⟨q, hq, rfl⟩
  rw [PiLp.inner_apply, Finset.sum_eq_single p]
  · have hne : p ≠ q := fun h ↦ hp (h ▸ hq)
    simp [ket_apply, hne]
  · intro x _ hxp; simp [ket_apply, hxp]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Vertex class `{ R₁ : SubsetCard n r | |R₁ ∩ Δ| = j }`. -/
@[expose] def l1VertexClass (n r : ℕ) (Δ : Finset (Fin n)) (j : ℕ) : Finset (SubsetCard n r) :=
  Finset.univ.filter fun R₁ ↦ (R₁.val ∩ Δ).card = j

/-- Exact cardinality of `l1VertexClass n r Δ j` when `j ≤ r`: `C(3, j) * C(n - 3, r - j)`. -/
theorem card_l1VertexClass_le {n r : ℕ} {Δ : Finset (Fin n)} (hΔ : Δ.card = 3)
    {j : ℕ} (hj : j ≤ r) :
    (l1VertexClass n r Δ j).card = (3).choose j * (n - 3).choose (r - j) := by
  set comp : Finset (Fin n) := Finset.univ \ Δ
  have hcomp : comp.card = n - 3 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hΔ]
  have hbij : (l1VertexClass n r Δ j).card =
      (Δ.powersetCard j ×ˢ comp.powersetCard (r - j)).card := by
    refine Finset.card_bij (fun R₁ _ ↦ (R₁.val ∩ Δ, R₁.val \ Δ)) ?_ ?_ ?_
    · intro R₁ hR₁
      have hjR : (R₁.val ∩ Δ).card = j := (Finset.mem_filter.mp hR₁).2
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_right, hjR⟩, ?_, ?_⟩
      · intro x hx; rw [Finset.mem_sdiff] at hx ⊢; exact ⟨Finset.mem_univ _, hx.2⟩
      · rw [Finset.card_sdiff, Finset.inter_comm Δ R₁.val, hjR, R₁.prop]
    · intro R₁ _ R₂ _ hEq
      have h1 := (Prod.mk.inj hEq).1
      have h2 := (Prod.mk.inj hEq).2
      apply Subtype.ext
      rw [← Finset.sdiff_union_inter R₁.val Δ, ← Finset.sdiff_union_inter R₂.val Δ, h1, h2]
    · rintro ⟨A, B⟩ hAB
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro x hxA hxB
        exact (Finset.mem_sdiff.mp (hAB.2.1 hxB)).2 (hAB.1.1 hxA)
      have hcard : (A ∪ B).card = r := by
        rw [Finset.card_union_of_disjoint hdisj, hAB.1.2, hAB.2.2]; omega
      have hinter : (A ∪ B) ∩ Δ = A := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxA | hxB, hxΔ⟩
          · exact hxA
          · exact absurd hxΔ (Finset.mem_sdiff.mp (hAB.2.1 hxB)).2
        · intro hxA; exact ⟨Or.inl hxA, hAB.1.1 hxA⟩
      have hsdiff : (A ∪ B) \ Δ = B := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxA | hxB, hxΔ⟩
          · exact absurd (hAB.1.1 hxA) hxΔ
          · exact hxB
        · intro hxB; exact ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hAB.2.1 hxB)).2⟩
      refine ⟨⟨A ∪ B, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hinter, hAB.1.2]⟩,
        Prod.ext hinter hsdiff⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hΔ, hcomp]

private theorem johnsonAdj_swapSubset {n r : ℕ} (R₁ : SubsetCard n r) {x x' : Fin n}
    (hx : x ∈ R₁.val) (hx' : x' ∉ R₁.val) :
    JohnsonAdj R₁ (swapSubset R₁ x' x hx' hx) := by
  rw [johnsonAdj_iff, swapSubset_val]
  have hsdiff : R₁.val \ insert x' (R₁.val.erase x) = {x} := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hvR, hnot⟩
      by_contra hne; exact hnot (Or.inr ⟨hne, hvR⟩)
    · rintro rfl; refine ⟨hx, ?_⟩
      rintro (heq | ⟨hne, _⟩)
      · exact hx' (heq ▸ hx)
      · exact hne rfl
  rw [hsdiff, Finset.card_singleton]

private theorem swapSubset_inter_card {n r : ℕ} (R₁ : SubsetCard n r) (Δ : Finset (Fin n))
    {x x' : Fin n} (hx : x ∈ R₁.val) (hx' : x' ∉ R₁.val) :
    ((swapSubset R₁ x' x hx' hx).val ∩ Δ).card =
      (R₁.val ∩ Δ).card + (if x' ∈ Δ then 1 else 0) - (if x ∈ Δ then 1 else 0) := by
  have h1 : (R₁.val.erase x ∩ Δ).card = (R₁.val ∩ Δ).card - (if x ∈ Δ then 1 else 0) := by
    by_cases hxΔ : x ∈ Δ
    · simp only [hxΔ, ↓reduceIte]
      have hEq : R₁.val.erase x ∩ Δ = (R₁.val ∩ Δ).erase x := by
        ext v; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
      rw [hEq, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hx, hxΔ⟩)]
    · simp only [hxΔ, ↓reduceIte, Nat.sub_zero]
      congr 1; ext v; simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hvR⟩, hvΔ⟩; exact ⟨hvR, hvΔ⟩
      · rintro ⟨hvR, hvΔ⟩; exact ⟨⟨fun h ↦ hxΔ (h ▸ hvΔ), hvR⟩, hvΔ⟩
  have h2 : (insert x' (R₁.val.erase x) ∩ Δ).card =
      (R₁.val.erase x ∩ Δ).card + (if x' ∈ Δ then 1 else 0) := by
    by_cases hx'Δ : x' ∈ Δ
    · simp only [hx'Δ, ↓reduceIte]
      have hEq : insert x' (R₁.val.erase x) ∩ Δ = insert x' (R₁.val.erase x ∩ Δ) := by
        ext v; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hv, hvΔ⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hv, hvΔ⟩
        · rintro (rfl | ⟨hv, hvΔ⟩)
          · exact ⟨Or.inl rfl, hx'Δ⟩
          · exact ⟨Or.inr hv, hvΔ⟩
      have hnot : x' ∉ R₁.val.erase x ∩ Δ := fun h ↦
        hx' (Finset.mem_of_mem_erase (Finset.mem_inter.mp h).1)
      rw [hEq, Finset.card_insert_of_notMem hnot]
    · simp only [hx'Δ, ↓reduceIte, add_zero]
      congr 1; ext v; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hv, hvΔ⟩
        · exact absurd hvΔ hx'Δ
        · exact ⟨hv, hvΔ⟩
      · rintro ⟨hv, hvΔ⟩; exact ⟨Or.inr hv, hvΔ⟩
  have hge : (if x ∈ Δ then 1 else 0) ≤ (R₁.val ∩ Δ).card := by
    split_ifs with hxΔ
    · exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hxΔ⟩⟩
    · exact Nat.zero_le _
  rw [swapSubset_val]
  omega

/-- Degree of every vertex `R₁` in `J(n, r)` is `r * (n - r)`. -/
theorem card_l1Neighbors {n r : ℕ} (R₁ : SubsetCard n r) :
    (Finset.univ.filter fun p : L1EdgePos n r ↦ p.R₁ = R₁ ∧ JohnsonAdj R₁ p.R₁').card =
      r * (n - r) := by
  set comp : Finset (Fin n) := Finset.univ \ R₁.val
  have hcomp : comp.card = n - r := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, R₁.prop]
  have hbij : (Finset.univ.filter fun p : L1EdgePos n r ↦ p.R₁ = R₁ ∧ JohnsonAdj R₁ p.R₁').card =
      (R₁.val ×ˢ comp).card := by
    refine Finset.card_bij
      (fun p hp ↦
        let hadj : JohnsonAdj R₁ p.R₁' := (Finset.mem_filter.mp hp).2.2
        (johnsonRemoved R₁ p.R₁' hadj, johnsonAdded R₁ p.R₁' hadj))
      ?_ ?_ ?_
    · intro p hp
      have hadj : JohnsonAdj R₁ p.R₁' := (Finset.mem_filter.mp hp).2.2
      rw [Finset.mem_product, Finset.mem_sdiff]
      exact ⟨(johnsonRemoved_mem hadj).1, Finset.mem_univ _, (johnsonAdded_mem hadj).2⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hrm := (Prod.mk.inj hEq).1
      have had := (Prod.mk.inj hEq).2
      have hR₁' : p₁.R₁' = p₂.R₁' := Subtype.ext (by
        rw [johnsonAdj_insert_erase h1.2, johnsonAdj_insert_erase h2.2, hrm, had])
      exact L1EdgePos.ext hR₁' (h1.1.trans h2.1.symm)
    · rintro ⟨x, x'⟩ hx
      rw [Finset.mem_product, Finset.mem_sdiff] at hx
      set R₁' := swapSubset R₁ x' x hx.2.2 hx.1
      have hadj : JohnsonAdj R₁ R₁' := johnsonAdj_swapSubset R₁ hx.1 hx.2.2
      refine ⟨⟨R₁', R₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hadj⟩, ?_⟩
      have hrm_eq : johnsonRemoved R₁ R₁' hadj = x := by
        have hm := johnsonRemoved_mem hadj
        have hnot : johnsonRemoved R₁ R₁' hadj ∉ insert x' (R₁.val.erase x) :=
          swapSubset_val R₁ x' x hx.2.2 hx.1 ▸ hm.2
        simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and] at hnot
        by_contra hne
        exact hnot.2 hne hm.1
      have had_eq : johnsonAdded R₁ R₁' hadj = x' := by
        have hm := johnsonAdded_mem hadj
        have hmem : johnsonAdded R₁ R₁' hadj ∈ insert x' (R₁.val.erase x) :=
          swapSubset_val R₁ x' x hx.2.2 hx.1 ▸ hm.1
        rcases Finset.mem_insert.mp hmem with h | h
        · exact h
        · exact absurd (Finset.mem_of_mem_erase h) hm.2
      exact Prod.ext hrm_eq had_eq
  rw [hbij, Finset.card_product, R₁.prop, hcomp]

/-- Exact transition degree from a vertex `R₁` with `|R₁ ∩ Δ| = j` to neighbors `R₁'` with
`|R₁' ∩ Δ| = l`. -/
@[expose] def l1ClassDeg (n r j l : ℕ) : ℕ :=
  if l + 1 = j then j * (n - r - 3 + j)
  else if l = j then (r - j) * (n - r - 3 + j) + j * (3 - j)
  else if l = j + 1 then (r - j) * (3 - j)
  else 0

theorem card_l1Neighbors_class {n r : ℕ} {Δ : Finset (Fin n)} (hΔ : Δ.card = 3)
    (_hr : 4 ≤ r) (hn : r + 4 ≤ n) (R₁ : SubsetCard n r) (l : ℕ) :
    (Finset.univ.filter fun p : L1EdgePos n r ↦
        p.R₁ = R₁ ∧ JohnsonAdj R₁ p.R₁' ∧ (p.R₁'.val ∩ Δ).card = l).card =
      l1ClassDeg n r (R₁.val ∩ Δ).card l := by
  set j := (R₁.val ∩ Δ).card
  have hj3 : j ≤ 3 := hΔ ▸ Finset.card_le_card Finset.inter_subset_right
  set comp : Finset (Fin n) := Finset.univ \ R₁.val
  set S_in : Finset (Fin n) := R₁.val ∩ Δ
  set S_out : Finset (Fin n) := R₁.val \ Δ
  set C_in : Finset (Fin n) := Δ \ R₁.val
  set C_out : Finset (Fin n) := comp \ Δ
  have hS_in : S_in.card = j := rfl
  have hS_out : S_out.card = r - j := by
    rw [Finset.card_sdiff, Finset.inter_comm Δ R₁.val, hS_in, R₁.prop]
  have hC_in : C_in.card = 3 - j := by
    rw [Finset.card_sdiff, hS_in, hΔ]
  have hC_out : C_out.card = n - r - 3 + j := by
    have hcomp_card : comp.card = n - r := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, R₁.prop]
    have hci_eq : Δ ∩ comp = C_in := by
      ext v; simp only [Finset.mem_inter, Finset.mem_sdiff, comp, C_in, Finset.mem_univ, true_and]
    rw [Finset.card_sdiff, hci_eq, hC_in, hcomp_card]; omega
  set targetPairs : Finset (Fin n × Fin n) :=
    (R₁.val ×ˢ comp).filter fun xx ↦
      j + (if xx.2 ∈ Δ then 1 else 0) - (if xx.1 ∈ Δ then 1 else 0) = l
  have hbij : (Finset.univ.filter fun p : L1EdgePos n r ↦
        p.R₁ = R₁ ∧ JohnsonAdj R₁ p.R₁' ∧ (p.R₁'.val ∩ Δ).card = l).card = targetPairs.card := by
    refine Finset.card_bij
      (fun p hp ↦
        let hadj : JohnsonAdj R₁ p.R₁' := (Finset.mem_filter.mp hp).2.2.1
        (johnsonRemoved R₁ p.R₁' hadj, johnsonAdded R₁ p.R₁' hadj))
      ?_ ?_ ?_
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      have hadj := h.2.1
      have hrm := johnsonRemoved_mem hadj
      have had := johnsonAdded_mem hadj
      have hsw : p.R₁' = swapSubset R₁ (johnsonAdded R₁ p.R₁' hadj) (johnsonRemoved R₁ p.R₁' hadj)
          had.2 hrm.1 :=
        Subtype.ext ((johnsonAdj_insert_erase hadj).trans (swapSubset_val R₁ _ _ had.2 hrm.1).symm)
      have hcard := swapSubset_inter_card R₁ Δ hrm.1 had.2
      rw [← hsw, h.2.2] at hcard
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
      exact ⟨⟨hrm.1, Finset.mem_univ _, had.2⟩, hcard.symm⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hR₁' : p₁.R₁' = p₂.R₁' := Subtype.ext (by
        rw [johnsonAdj_insert_erase h1.2.1, johnsonAdj_insert_erase h2.2.1,
          (Prod.mk.inj hEq).1, (Prod.mk.inj hEq).2])
      exact L1EdgePos.ext hR₁' (h1.1.trans h2.1.symm)
    · rintro ⟨x, x'⟩ hx
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at hx
      set R₁' := swapSubset R₁ x' x hx.1.2.2 hx.1.1
      have hadj : JohnsonAdj R₁ R₁' := johnsonAdj_swapSubset R₁ hx.1.1 hx.1.2.2
      have hcard : (R₁'.val ∩ Δ).card = l :=
        (swapSubset_inter_card R₁ Δ hx.1.1 hx.1.2.2).trans hx.2
      refine ⟨⟨R₁', R₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hadj, hcard⟩, ?_⟩
      have hrm_eq : johnsonRemoved R₁ R₁' hadj = x := by
        have hm := johnsonRemoved_mem hadj
        have hnot : johnsonRemoved R₁ R₁' hadj ∉ insert x' (R₁.val.erase x) :=
          swapSubset_val R₁ x' x hx.1.2.2 hx.1.1 ▸ hm.2
        simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and] at hnot
        by_contra hne; exact hnot.2 hne hm.1
      have had_eq : johnsonAdded R₁ R₁' hadj = x' := by
        have hm := johnsonAdded_mem hadj
        have hmem : johnsonAdded R₁ R₁' hadj ∈ insert x' (R₁.val.erase x) :=
          swapSubset_val R₁ x' x hx.1.2.2 hx.1.1 ▸ hm.1
        rcases Finset.mem_insert.mp hmem with h | h
        · exact h
        · exact absurd (Finset.mem_of_mem_erase h) hm.2
      exact Prod.ext hrm_eq had_eq
  rw [hbij]
  unfold l1ClassDeg
  split_ifs with h1 h2 h3
  · have hEq : targetPairs = S_in ×ˢ C_out := by
      ext ⟨x, x'⟩
      simp only [targetPairs, S_in, C_out, comp, Finset.mem_filter, Finset.mem_product,
        Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hxΔ : x ∈ Δ <;> by_cases hx'Δ : x' ∈ Δ <;> simp [hxΔ, hx'Δ] <;> omega
    rw [hEq, Finset.card_product, hS_in, hC_out]
  · have hEq : targetPairs = (S_out ×ˢ C_out) ∪ (S_in ×ˢ C_in) := by
      ext ⟨x, x'⟩
      have hjpos : x ∈ R₁.val → x ∈ Δ → 1 ≤ j := fun hR hD ↦
        Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hR, hD⟩⟩
      simp only [targetPairs, S_out, C_out, S_in, C_in, comp, Finset.mem_filter, Finset.mem_union,
        Finset.mem_product, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hxΔ : x ∈ Δ <;> by_cases hx'Δ : x' ∈ Δ <;>
        simp only [hxΔ, hx'Δ, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_true,
          and_false, true_and, false_and, or_false, false_or]
      · exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
      · exact ⟨fun h ↦ by have := hjpos h.1.1 hxΔ; omega, False.elim⟩
      · exact ⟨fun h ↦ by omega, False.elim⟩
      · exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
    have hdisj : Disjoint (S_out ×ˢ C_out) (S_in ×ˢ C_in) := by
      rw [Finset.disjoint_left]; rintro ⟨x, x'⟩ hA hB
      exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hA).1).2
        (Finset.mem_inter.mp (Finset.mem_product.mp hB).1).2
    rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
      hS_out, hC_out, hS_in, hC_in]
  · have hEq : targetPairs = S_out ×ˢ C_in := by
      ext ⟨x, x'⟩
      simp only [targetPairs, S_out, C_in, comp, Finset.mem_filter, Finset.mem_product,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hxΔ : x ∈ Δ <;> by_cases hx'Δ : x' ∈ Δ <;>
        simp only [hxΔ, hx'Δ, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_true,
          and_false, true_and, false_and]
      · exact ⟨fun h ↦ by omega, False.elim⟩
      · exact ⟨fun h ↦ by omega, False.elim⟩
      · exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
      · exact ⟨fun h ↦ by omega, False.elim⟩
    rw [hEq, Finset.card_product, hS_out, hC_in]
  · have hEq : targetPairs = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; rintro ⟨x, x'⟩ hx
      simp only [targetPairs, Finset.mem_filter] at hx
      by_cases hxΔ : x ∈ Δ <;> by_cases hx'Δ : x' ∈ Δ <;> simp [hxΔ, hx'Δ] at hx <;> omega
    rw [hEq, Finset.card_empty]

/-- Cardinality of each of the 10 classes `l1Class n r Δ i`. -/
theorem card_l1Class {n r : ℕ} {Δ : Finset (Fin n)} (hΔ : Δ.card = 3)
    (hr : 4 ≤ r) (hn : r + 4 ≤ n) (i : Fin 10) :
    (l1Class n r Δ i).card =
      (l1VertexClass n r Δ (l1ClassPair i).1).card *
        l1ClassDeg n r (l1ClassPair i).1 (l1ClassPair i).2 := by
  have hsum : (l1Class n r Δ i).card =
      ∑ R₁ ∈ l1VertexClass n r Δ (l1ClassPair i).1,
        ((l1Class n r Δ i).filter fun p ↦ p.R₁ = R₁).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, l1Class, l1VertexClass, Finset.mem_univ,
        true_and]
      constructor
      · intro hp; exact ⟨p.R₁, hp.2.1, hp, rfl⟩
      · rintro ⟨R₁, _, hp, rfl⟩; exact hp
    · intro R₁ _ R₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  rw [hsum]
  have hterm : ∀ R₁ ∈ l1VertexClass n r Δ (l1ClassPair i).1,
      ((l1Class n r Δ i).filter fun p ↦ p.R₁ = R₁).card =
        l1ClassDeg n r (l1ClassPair i).1 (l1ClassPair i).2 := by
    intro R₁ hR₁
    have hj : (R₁.val ∩ Δ).card = (l1ClassPair i).1 := (Finset.mem_filter.mp hR₁).2
    have hEq : (l1Class n r Δ i).filter (fun p ↦ p.R₁ = R₁) =
        Finset.univ.filter (fun p : L1EdgePos n r ↦
          p.R₁ = R₁ ∧ JohnsonAdj R₁ p.R₁' ∧ (p.R₁'.val ∩ Δ).card = (l1ClassPair i).2) := by
      ext p
      simp only [Finset.mem_filter, l1Class, l1EdgeFinset, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hadj, _, hl⟩, rfl⟩; exact ⟨rfl, hadj, hl⟩
      · rintro ⟨rfl, hadj, hl⟩; exact ⟨⟨hadj, hj, hl⟩, rfl⟩
    rw [hEq, card_l1Neighbors_class hΔ hr hn R₁ (l1ClassPair i).2, hj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- Total number of directed edges in `J(n, r)` is `C(n, r) * r * (n - r)`. -/
theorem card_l1EdgeFinset (n r : ℕ) :
    (l1EdgeFinset n r).card = n.choose r * (r * (n - r)) := by
  have hsum : (l1EdgeFinset n r).card =
      ∑ R₁ : SubsetCard n r,
        (Finset.univ.filter fun p : L1EdgePos n r ↦ p.R₁ = R₁ ∧ JohnsonAdj R₁ p.R₁').card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, l1EdgeFinset, Finset.mem_univ, true_and]
      constructor
      · intro hadj; exact ⟨p.R₁, rfl, hadj⟩
      · rintro ⟨R₁, rfl, hadj⟩; exact hadj
    · intro R₁ _ R₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.1.symm.trans (Finset.mem_filter.mp hp2).2.1)
  rw [hsum]
  simp_rw [card_l1Neighbors]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  congr 1
  have hbij :
      Fintype.card (SubsetCard n r) = ((Finset.univ : Finset (Fin n)).powersetCard r).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun S _ ↦ S.val)
      (fun S _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.prop⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun s hs ↦ ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_univ _, rfl⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact real-valued vertex-class ratio `|V_j| / C(n, r) = l1Pi n r j / (n(n-1)(n-2))`. -/
private theorem l1VertexClass_ratio {n r : ℕ} {Δ : Finset (Fin n)} (hΔ : Δ.card = 3)
    (hr : 4 ≤ r) (hn : r + 4 ≤ n) (j : Fin 4) :
    ((l1VertexClass n r Δ j.val).card : ℝ) / ((n.choose r : ℕ) : ℝ) =
      l1Pi (n : ℝ) (r : ℝ) j / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
  have hjr : j.val ≤ r := by have := j.isLt; omega
  rw [card_l1VertexClass_le hΔ hjr]
  have hcho_pos : (0 : ℝ) < ((n.choose r : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
    linarith
  have hden_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by positivity
  rw [div_eq_div_iff hcho_pos.ne' hden_pos.ne']
  have h1 : ∀ a b : ℕ, b ≤ a → ((a + 1 : ℕ) : ℝ) * ((a.choose b : ℕ) : ℝ) =
      (((a + 1 - b : ℕ) : ℝ)) * (((a + 1).choose b : ℕ) : ℝ) := fun a b _ ↦ by
    exact_mod_cast (by linarith [Nat.choose_mul_succ_eq a b] :
      (a + 1) * a.choose b = (a + 1 - b) * (a + 1).choose b)
  have h2 : ∀ a b : ℕ, ((b + 1 : ℕ) : ℝ) * (((a + 1).choose (b + 1) : ℕ) : ℝ) =
      ((a + 1 : ℕ) : ℝ) * ((a.choose b : ℕ) : ℝ) := fun a b ↦ by
    have hnat : (b + 1) * (a + 1).choose (b + 1) = (a + 1) * a.choose b := by
      have s1 := Nat.choose_succ_right_eq (a + 1) b
      have s2 := Nat.choose_mul_succ_eq a b
      linarith
    exact_mod_cast hnat
  have hsub_n : ∀ k ≤ n, ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := fun k hk ↦ Nat.cast_sub hk
  have hsub_r : ∀ k ≤ r, ((r - k : ℕ) : ℝ) = (r : ℝ) - (k : ℝ) := fun k hk ↦ Nat.cast_sub hk
  have hsub_nr : ∀ k ≤ n - r, ((n - r - k : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) - (k : ℝ) := fun k hk ↦ by
    rw [Nat.cast_sub hk, Nat.cast_sub (by omega : r ≤ n)]
  fin_cases j
  · dsimp only; rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, l1Pi_zero]
    simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul]
    have s1 := h1 (n - 3) r (by omega)
    have s2 := h1 (n - 2) r (by omega)
    have s3 := h1 (n - 1) r (by omega)
    have e1 : n - 3 + 1 = n - 2 := by omega
    have e2 : n - 2 + 1 = n - 1 := by omega
    have e3 : n - 1 + 1 = n := by omega
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3
    have e1' : n - 2 - r = n - r - 2 := by omega
    have e2' : n - 1 - r = n - r - 1 := by omega
    rw [e1'] at s1; rw [e2'] at s2
    rw [hsub_n 2 (by omega), hsub_nr 2 (by omega)] at s1
    rw [hsub_n 1 (by omega), hsub_nr 1 (by omega)] at s2
    rw [Nat.cast_sub (by omega : r ≤ n)] at s3
    simp only [Nat.cast_ofNat, Nat.cast_one] at s1 s2
    have hmul : (((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) * (((n - 3).choose r : ℕ) : ℝ) =
        ((n : ℝ) - r) * ((n : ℝ) - r - 1) * ((n : ℝ) - r - 2) * ((n.choose r : ℕ) : ℝ) := by
      calc (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (((n - 3).choose r : ℕ) : ℝ)
          = (n : ℝ) * ((n : ℝ) - 1) * (((n : ℝ) - 2) * (((n - 3).choose r : ℕ) : ℝ)) := by ring
        _ = (n : ℝ) * ((n : ℝ) - 1) * (((n : ℝ) - r - 2) * (((n - 2).choose r : ℕ) : ℝ)) := by
            rw [s1]
        _ = ((n : ℝ) - r - 2) * (n : ℝ) * (((n : ℝ) - 1) * (((n - 2).choose r : ℕ) : ℝ)) := by ring
        _ = ((n : ℝ) - r - 2) * (n : ℝ) * (((n : ℝ) - r - 1) * (((n - 1).choose r : ℕ) : ℝ)) := by
            rw [s2]
        _ = ((n : ℝ) - r - 2) * ((n : ℝ) - r - 1) * ((n : ℝ) * (((n - 1).choose r : ℕ) : ℝ)) := by
            ring
        _ = ((n : ℝ) - r - 2) * ((n : ℝ) - r - 1) * (((n : ℝ) - r) * ((n.choose r : ℕ) : ℝ)) := by
            rw [s3]
        _ = _ := by ring
    linarith only [hmul]
  · dsimp only; rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, l1Pi_one]
    simp only [Nat.choose_one_right, Nat.cast_mul, Nat.cast_ofNat]
    have s1 := h1 (n - 3) (r - 1) (by omega)
    have s2 := h1 (n - 2) (r - 1) (by omega)
    have s3 := h2 (n - 1) (r - 1)
    have e1 : n - 3 + 1 = n - 2 := by omega
    have e2 : n - 2 + 1 = n - 1 := by omega
    have e3 : n - 1 + 1 = n := by omega
    have er : r - 1 + 1 = r := by omega
    rw [e1] at s1; rw [e2] at s2; rw [e3, er] at s3
    have e1' : n - 2 - (r - 1) = n - r - 1 := by omega
    have e2' : n - 1 - (r - 1) = n - r := by omega
    rw [e1'] at s1; rw [e2'] at s2
    rw [hsub_n 2 (by omega), hsub_nr 1 (by omega)] at s1
    rw [hsub_n 1 (by omega), Nat.cast_sub (by omega : r ≤ n)] at s2
    simp only [Nat.cast_ofNat, Nat.cast_one] at s1 s2
    have hmul : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (((n - 3).choose (r - 1) : ℕ) : ℝ) =
        (r : ℝ) * ((n : ℝ) - r) * ((n : ℝ) - r - 1) * ((n.choose r : ℕ) : ℝ) := by
      calc (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (((n - 3).choose (r - 1) : ℕ) : ℝ)
          = (n : ℝ) * ((n : ℝ) - 1) * (((n : ℝ) - 2) * (((n - 3).choose (r - 1) : ℕ) : ℝ)) := by
            ring
        _ = (n : ℝ) * ((n : ℝ) - 1) *
              (((n : ℝ) - r - 1) * (((n - 2).choose (r - 1) : ℕ) : ℝ)) := by rw [s1]
        _ = ((n : ℝ) - r - 1) * (n : ℝ) *
              (((n : ℝ) - 1) * (((n - 2).choose (r - 1) : ℕ) : ℝ)) := by ring
        _ = ((n : ℝ) - r - 1) * (n : ℝ) *
              (((n : ℝ) - r) * (((n - 1).choose (r - 1) : ℕ) : ℝ)) := by rw [s2]
        _ = ((n : ℝ) - r - 1) * ((n : ℝ) - r) *
              ((n : ℝ) * (((n - 1).choose (r - 1) : ℕ) : ℝ)) := by ring
        _ = ((n : ℝ) - r - 1) * ((n : ℝ) - r) * ((r : ℝ) * ((n.choose r : ℕ) : ℝ)) := by rw [← s3]
        _ = _ := by ring
    linarith only [hmul]
  · dsimp only; rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, l1Pi_two]
    simp only [show (3 : ℕ).choose 2 = 3 by decide, Nat.cast_mul, Nat.cast_ofNat]
    have s1 := h1 (n - 3) (r - 2) (by omega)
    have s2 := h2 (n - 2) (r - 2)
    have s3 := h2 (n - 1) (r - 1)
    have e1 : n - 3 + 1 = n - 2 := by omega
    have e2 : n - 2 + 1 = n - 1 := by omega
    have e3 : n - 1 + 1 = n := by omega
    have er1 : r - 2 + 1 = r - 1 := by omega
    have er2 : r - 1 + 1 = r := by omega
    rw [e1] at s1; rw [e2, er1] at s2; rw [e3, er2] at s3
    have e1' : n - 2 - (r - 2) = n - r := by omega
    rw [e1', hsub_n 2 (by omega), Nat.cast_sub (by omega : r ≤ n)] at s1
    rw [hsub_n 1 (by omega), hsub_r 1 (by omega)] at s2
    simp only [Nat.cast_ofNat, Nat.cast_one] at s1 s2
    have hmul : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (((n - 3).choose (r - 2) : ℕ) : ℝ) =
        (r : ℝ) * ((r : ℝ) - 1) * ((n : ℝ) - r) * ((n.choose r : ℕ) : ℝ) := by
      calc (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (((n - 3).choose (r - 2) : ℕ) : ℝ)
          = (n : ℝ) * ((n : ℝ) - 1) * (((n : ℝ) - 2) * (((n - 3).choose (r - 2) : ℕ) : ℝ)) := by
            ring
        _ = (n : ℝ) * ((n : ℝ) - 1) *
              (((n : ℝ) - r) * (((n - 2).choose (r - 2) : ℕ) : ℝ)) := by rw [s1]
        _ = ((n : ℝ) - r) * (n : ℝ) *
              (((n : ℝ) - 1) * (((n - 2).choose (r - 2) : ℕ) : ℝ)) := by ring
        _ = ((n : ℝ) - r) * (n : ℝ) *
              (((r : ℝ) - 1) * (((n - 1).choose (r - 1) : ℕ) : ℝ)) := by rw [← s2]
        _ = ((n : ℝ) - r) * ((r : ℝ) - 1) *
              ((n : ℝ) * (((n - 1).choose (r - 1) : ℕ) : ℝ)) := by ring
        _ = ((n : ℝ) - r) * ((r : ℝ) - 1) * ((r : ℝ) * ((n.choose r : ℕ) : ℝ)) := by rw [← s3]
        _ = _ := by ring
    linarith only [hmul]
  · dsimp only; rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, l1Pi_three]
    simp only [Nat.choose_self, one_mul]
    have s1 := h2 (n - 3) (r - 3)
    have s2 := h2 (n - 2) (r - 2)
    have s3 := h2 (n - 1) (r - 1)
    have e1 : n - 3 + 1 = n - 2 := by omega
    have e2 : n - 2 + 1 = n - 1 := by omega
    have e3 : n - 1 + 1 = n := by omega
    have er0 : r - 3 + 1 = r - 2 := by omega
    have er1 : r - 2 + 1 = r - 1 := by omega
    have er2 : r - 1 + 1 = r := by omega
    rw [e1, er0] at s1; rw [e2, er1] at s2; rw [e3, er2] at s3
    rw [hsub_n 2 (by omega), hsub_r 2 (by omega)] at s1
    rw [hsub_n 1 (by omega), hsub_r 1 (by omega)] at s2
    simp only [Nat.cast_ofNat, Nat.cast_one] at s1 s2
    have hmul : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (((n - 3).choose (r - 3) : ℕ) : ℝ) =
        (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((n.choose r : ℕ) : ℝ) := by
      calc (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (((n - 3).choose (r - 3) : ℕ) : ℝ)
          = (n : ℝ) * ((n : ℝ) - 1) * (((n : ℝ) - 2) * (((n - 3).choose (r - 3) : ℕ) : ℝ)) := by
            ring
        _ = (n : ℝ) * ((n : ℝ) - 1) *
              (((r : ℝ) - 2) * (((n - 2).choose (r - 2) : ℕ) : ℝ)) := by rw [← s1]
        _ = ((r : ℝ) - 2) * (n : ℝ) *
              (((n : ℝ) - 1) * (((n - 2).choose (r - 2) : ℕ) : ℝ)) := by ring
        _ = ((r : ℝ) - 2) * (n : ℝ) *
              (((r : ℝ) - 1) * (((n - 1).choose (r - 1) : ℕ) : ℝ)) := by rw [← s2]
        _ = ((r : ℝ) - 2) * ((r : ℝ) - 1) *
              ((n : ℝ) * (((n - 1).choose (r - 1) : ℕ) : ℝ)) := by ring
        _ = ((r : ℝ) - 2) * ((r : ℝ) - 1) * ((r : ℝ) * ((n.choose r : ℕ) : ℝ)) := by rw [← s3]
        _ = _ := by ring
    linarith only [hmul]

/-- Every class `l1Class n r Δ i` is nonempty when `4 ≤ r` and `r + 4 ≤ n`. -/
theorem l1Class_nonempty {n r : ℕ} {Δ : Finset (Fin n)} (hΔ : Δ.card = 3)
    (hr : 4 ≤ r) (hn : r + 4 ≤ n) (i : Fin 10) : (l1Class n r Δ i).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hc := card_l1Class hΔ hr hn i
  rw [hemp, Finset.card_empty] at hc
  have hjr : (l1ClassPair i).1 ≤ r := by fin_cases i <;> simp [l1ClassPair] <;> omega
  rw [card_l1VertexClass_le hΔ hjr] at hc
  have hpos : 0 < (3).choose (l1ClassPair i).1 * (n - 3).choose (r - (l1ClassPair i).1) *
      l1ClassDeg n r (l1ClassPair i).1 (l1ClassPair i).2 := by
    fin_cases i <;> simp only [l1ClassPair, l1ClassDeg] <;>
      refine mul_pos (mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))) ?_ <;>
      simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, Nat.sub_zero, Nat.add_zero] <;>
      first
      | exact Nat.add_pos_left (mul_pos (by omega) (by omega)) _
      | exact mul_pos (by omega) (by omega)
  omega

/-- Distinct classes `l1Class n r Δ i` and `l1Class n r Δ k` are disjoint. -/
theorem l1Class_disjoint {n r : ℕ} (Δ : Finset (Fin n)) {i k : Fin 10} (hik : i ≠ k) :
    Disjoint (l1Class n r Δ i) (l1Class n r Δ k) := by
  rw [Finset.disjoint_left]; intro p hi hk
  have h1 := (Finset.mem_filter.mp hi).2
  have h2 := (Finset.mem_filter.mp hk).2
  have hp : l1ClassPair i = l1ClassPair k := Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
  exact hik (by fin_cases i <;> fin_cases k <;> simp [l1ClassPair] at hp ⊢)

/-- Every directed Johnson edge belongs to a unique class `i : Fin 10`. -/
theorem mem_l1Class_exists {n r : ℕ} {Δ : Finset (Fin n)} (hΔ : Δ.card = 3)
    {p : L1EdgePos n r} (hp : p ∈ l1EdgeFinset n r) :
    ∃ i : Fin 10, p ∈ l1Class n r Δ i := by
  have hadj : JohnsonAdj p.R₁ p.R₁' := (Finset.mem_filter.mp hp).2
  have hrm := johnsonRemoved_mem hadj
  have had := johnsonAdded_mem hadj
  have hsw : p.R₁' = swapSubset p.R₁ (johnsonAdded p.R₁ p.R₁' hadj)
      (johnsonRemoved p.R₁ p.R₁' hadj) had.2 hrm.1 :=
    Subtype.ext ((johnsonAdj_insert_erase hadj).trans (swapSubset_val p.R₁ _ _ had.2 hrm.1).symm)
  have hcard := swapSubset_inter_card p.R₁ Δ hrm.1 had.2
  rw [← hsw] at hcard
  set j := (p.R₁.val ∩ Δ).card
  set l := (p.R₁'.val ∩ Δ).card
  have hj3 : j ≤ 3 := hΔ ▸ Finset.card_le_card Finset.inter_subset_right
  have hl3 : l ≤ 3 := hΔ ▸ Finset.card_le_card Finset.inter_subset_right
  have hdiff : j ≤ l + 1 ∧ l ≤ j + 1 := by
    by_cases h1 : johnsonAdded p.R₁ p.R₁' hadj ∈ Δ <;>
      by_cases h2 : johnsonRemoved p.R₁ p.R₁' hadj ∈ Δ <;>
      simp [h1, h2] at hcard <;> omega
  have hcases : (j, l) = (0, 0) ∨ (j, l) = (0, 1) ∨ (j, l) = (1, 0) ∨ (j, l) = (1, 1) ∨
      (j, l) = (1, 2) ∨ (j, l) = (2, 1) ∨ (j, l) = (2, 2) ∨ (j, l) = (2, 3) ∨
      (j, l) = (3, 2) ∨ (j, l) = (3, 3) := by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with hj | hj | hj | hj <;>
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with hl | hl | hl | hl <;>
      simp [hj, hl] at hdiff ⊢
  rcases hcases with h | h | h | h | h | h | h | h | h | h
  · exact ⟨0, Finset.mem_filter.mpr ⟨hp, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩⟩
  · exact ⟨1, Finset.mem_filter.mpr ⟨hp, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩⟩
  · exact ⟨2, Finset.mem_filter.mpr ⟨hp, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩⟩
  · exact ⟨3, Finset.mem_filter.mpr ⟨hp, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩⟩
  · exact ⟨4, Finset.mem_filter.mpr ⟨hp, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩⟩
  · exact ⟨5, Finset.mem_filter.mpr ⟨hp, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩⟩
  · exact ⟨6, Finset.mem_filter.mpr ⟨hp, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩⟩
  · exact ⟨7, Finset.mem_filter.mpr ⟨hp, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩⟩
  · exact ⟨8, Finset.mem_filter.mpr ⟨hp, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩⟩
  · exact ⟨9, Finset.mem_filter.mpr ⟨hp, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩⟩

/-! ### 3. 10-Dimensional Isometric Embedding `l1Sub10Embed` and Intertwining -/

/-- Linear isometry `ℂ¹⁰ →ₗᵢ[ℂ] EuclideanSpace ℂ (L1EdgePos n r)` sending basis vector `|e_i⟩` to
the uniform superposition over class `l1Class n r Δ i`. -/
noncomputable def l1Sub10Embed {n r : ℕ} (Δ : Finset (Fin n)) (hΔ : Δ.card = 3)
    (hr : 4 ≤ r) (hn : r + 4 ≤ n) :
    EuclideanSpace ℂ (Fin 10) →ₗᵢ[ℂ] EuclideanSpace ℂ (L1EdgePos n r) where
  toFun v := ∑ i : Fin 10, v i • uniformState (l1Class n r Δ i)
  map_add' x y := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]
  norm_map' v := by
    have hsq : ‖∑ i : Fin 10, v i • uniformState (l1Class n r Δ i)‖ ^ 2 = ‖v‖ ^ 2 := by
      have hC : ⟪∑ i : Fin 10, v i • uniformState (l1Class n r Δ i),
          ∑ i : Fin 10, v i • uniformState (l1Class n r Δ i)⟫_ℂ = ⟪v, v⟫_ℂ := by
        rw [sum_inner, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
            norm_uniformState (l1Class_nonempty hΔ hr hn i)]
          simp [Complex.conj_mul']
        · intro k _ hki
          rw [inner_smul_left, inner_smul_right,
            inner_uniformState_disjoint (l1Class_disjoint Δ hki.symm)]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at hC
      exact_mod_cast hC
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Explicit formula for `l1Sub10Embed`. -/
theorem l1Sub10Embed_apply {n r : ℕ} (Δ : Finset (Fin n)) (hΔ : Δ.card = 3)
    (hr : 4 ≤ r) (hn : r + 4 ≤ n) (v : EuclideanSpace ℂ (Fin 10)) :
    l1Sub10Embed Δ hΔ hr hn v = ∑ i : Fin 10, v i • uniformState (l1Class n r Δ i) := by
  unfold l1Sub10Embed; rfl

/-- `l1Sub10Embed` maps `l1Target = e₃` to `uniformState (l1Class n r Δ 3)`. -/
theorem l1Sub10Embed_target {n r : ℕ} (Δ : Finset (Fin n)) (hΔ : Δ.card = 3)
    (hr : 4 ≤ r) (hn : r + 4 ≤ n) :
    l1Sub10Embed Δ hΔ hr hn l1Target = uniformState (l1Class n r Δ 3) := by
  rw [l1Sub10Embed_apply, Finset.sum_eq_single 3]
  · simp [l1Target_apply]
  · intro i _ hi; simp [l1Target_apply, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `l1Sub10Embed` maps `l1Init n r` to the full uniform edge state `l1FullInit n r`. -/
theorem l1Sub10Embed_init {n r : ℕ} (Δ : Finset (Fin n)) (hΔ : Δ.card = 3)
    (hr : 4 ≤ r) (hn : r + 4 ≤ n) :
    l1Sub10Embed Δ hΔ hr hn (l1Init n r) = l1FullInit n r := by
  have hrR : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnR : (r : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hrR]
  have hnr : (0 : ℝ) < (n : ℝ) - r := by linarith only [hnR]
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith only [hrR, hnR]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hrR, hnR]
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hrR, hnR]
  have hcho_pos : (0 : ℝ) < ((n.choose r : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ n)
  have hratio : ∀ i : Fin 10,
      ((l1Class n r Δ i).card : ℝ) / ((l1EdgeFinset n r).card : ℝ) =
        ((l1Init n r i).re) ^ 2 := by
    intro i
    rw [card_l1Class hΔ hr hn i, card_l1EdgeFinset]
    have hpair_lt : (l1ClassPair i).1 < 4 := by fin_cases i <;> decide
    set j : Fin 4 := ⟨(l1ClassPair i).1, hpair_lt⟩
    have hv := l1VertexClass_ratio hΔ hr hn j
    push_cast
    rw [show (((l1VertexClass n r Δ (l1ClassPair i).1).card : ℝ) *
          (l1ClassDeg n r (l1ClassPair i).1 (l1ClassPair i).2 : ℝ)) /
          (((n.choose r : ℕ) : ℝ) * ((r : ℝ) * ((n - r : ℕ) : ℝ))) =
        (((l1VertexClass n r Δ j.val).card : ℝ) / ((n.choose r : ℕ) : ℝ)) *
          ((l1ClassDeg n r (l1ClassPair i).1 (l1ClassPair i).2 : ℝ) /
            ((r : ℝ) * ((n - r : ℕ) : ℝ))) by ring, hv]
    have hsub_nr : ((n - r : ℕ) : ℝ) = (n : ℝ) - r := Nat.cast_sub (by omega : r ≤ n)
    have hsub_r1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
    have hsub_r2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ r)]; simp
    have hsub_r3 : ((r - 3 : ℕ) : ℝ) = (r : ℝ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ r)]; simp
    have hsub_nr1 : ((n - r - 1 : ℕ) : ℝ) = (n : ℝ) - r - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n - r), hsub_nr]; simp
    have hsub_nr2 : ((n - r - 2 : ℕ) : ℝ) = (n : ℝ) - r - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ n - r), hsub_nr]; simp
    have hsub_nr3 : ((n - r - 3 : ℕ) : ℝ) = (n : ℝ) - r - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ n - r), hsub_nr]; simp
    have hnr1 : (0 : ℝ) < (n : ℝ) - r - 1 := by linarith only [hnR]
    have hnr2 : (0 : ℝ) < (n : ℝ) - r - 2 := by linarith only [hnR]
    have hnr3 : (0 : ℝ) < (n : ℝ) - r - 3 := by linarith only [hnR]
    have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hrR]
    have hr2 : (0 : ℝ) < (r : ℝ) - 2 := by linarith only [hrR]
    have hr3 : (0 : ℝ) < (r : ℝ) - 3 := by linarith only [hrR]
    fin_cases i <;> dsimp only <;>
      (first | rw [show l1Pi (n : ℝ) (r : ℝ) j = l1Pi (n : ℝ) (r : ℝ) 0 from rfl, l1Pi_zero]
             | rw [show l1Pi (n : ℝ) (r : ℝ) j = l1Pi (n : ℝ) (r : ℝ) 1 from rfl, l1Pi_one]
             | rw [show l1Pi (n : ℝ) (r : ℝ) j = l1Pi (n : ℝ) (r : ℝ) 2 from rfl, l1Pi_two]
             | rw [show l1Pi (n : ℝ) (r : ℝ) j = l1Pi (n : ℝ) (r : ℝ) 3 from rfl, l1Pi_three]) <;>
      simp only [l1ClassPair, l1ClassDeg, Nat.reduceAdd, Nat.reduceSub, Nat.reduceEqDiff,
        ↓reduceIte, Nat.sub_zero, Nat.mul_zero, zero_mul, one_mul, mul_one, add_zero,
        Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, hsub_nr, hsub_r1, hsub_r2, hsub_r3,
        hsub_nr3] <;>
      (first | rw [show (⟨0, by decide⟩ : Fin 10) = 0 from rfl, l1Init_0]
             | rw [show (⟨1, by decide⟩ : Fin 10) = 1 from rfl, l1Init_1]
             | rw [show (⟨2, by decide⟩ : Fin 10) = 2 from rfl, l1Init_2]
             | rw [show (⟨3, by decide⟩ : Fin 10) = 3 from rfl, l1Init_3]
             | rw [show (⟨4, by decide⟩ : Fin 10) = 4 from rfl, l1Init_4]
             | rw [show (⟨5, by decide⟩ : Fin 10) = 5 from rfl, l1Init_5]
             | rw [show (⟨6, by decide⟩ : Fin 10) = 6 from rfl, l1Init_6]
             | rw [show (⟨7, by decide⟩ : Fin 10) = 7 from rfl, l1Init_7]
             | rw [show (⟨8, by decide⟩ : Fin 10) = 8 from rfl, l1Init_8]
             | rw [show (⟨9, by decide⟩ : Fin 10) = 9 from rfl, l1Init_9]) <;>
      simp only [Complex.ofReal_re] <;>
      rw [Real.sq_sqrt (by positivity)] <;>
      field_simp [hr0.ne', hnr.ne', hn0.ne', hn1.ne', hn2.ne'] <;>
      (push_cast; ring)
  have hinit_real : ∀ i : Fin 10,
      l1Init n r i = ((l1Init n r i).re : ℂ) ∧ 0 ≤ (l1Init n r i).re := l1Init_real n r
  ext p
  rw [l1Sub10Embed_apply, eucl_sum_apply, l1FullInit, uniformState_apply]
  by_cases hp : p ∈ l1EdgeFinset n r
  · simp only [hp, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := mem_l1Class_exists hΔ hp
    rw [Finset.sum_eq_single i₀]
    · rw [PiLp.smul_apply, smul_eq_mul, uniformState_apply]
      simp only [hi₀, ↓reduceIte]
      have hpos_i : (0 : ℝ) < ((l1Class n r Δ i₀).card : ℝ) :=
        Nat.cast_pos.mpr (l1Class_nonempty hΔ hr hn i₀).card_pos
      have hpos_e : (0 : ℝ) < ((l1EdgeFinset n r).card : ℝ) := by
        rw [card_l1EdgeFinset]; push_cast
        have hnr' : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - r)
        positivity
      rw [(hinit_real i₀).1, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      apply congrArg Complex.ofReal
      have hrt : (l1Init n r i₀).re =
          Real.sqrt ((l1Class n r Δ i₀).card : ℝ) / Real.sqrt ((l1EdgeFinset n r).card : ℝ) := by
        rw [← Real.sqrt_div hpos_i.le, hratio i₀, Real.sqrt_sq (hinit_real i₀).2]
      rw [hrt, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos_i).ne',
        one_mul]
    · intro k _ hki
      have hnot : p ∉ l1Class n r Δ k :=
        Finset.disjoint_left.mp (l1Class_disjoint Δ hki.symm) hi₀
      simp [uniformState_apply, hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hp, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnot : p ∉ l1Class n r Δ i := fun h ↦ hp (Finset.mem_filter.mp h).1
    simp [uniformState_apply, hnot]

/-- `l1FullSwap` intertwines with `l1Swap` under `l1Sub10Embed`. -/
theorem l1FullSwap_embed {n r : ℕ} (Δ : Finset (Fin n)) (hΔ : Δ.card = 3)
    (hr : 4 ≤ r) (hn : r + 4 ≤ n) (v : EuclideanSpace ℂ (Fin 10)) :
    l1FullSwap n r (l1Sub10Embed Δ hΔ hr hn v) = l1Sub10Embed Δ hΔ hr hn (l1Swap v) := by
  have hmem_swap : ∀ (i : Fin 10) (p : L1EdgePos n r),
      l1FullSwapPerm n r p ∈ l1Class n r Δ i ↔ p ∈ l1Class n r Δ (l1SwapPerm i) := by
    intro i p
    simp only [l1Class, l1EdgeFinset, l1FullSwapPerm, Equiv.coe_fn_mk, Finset.mem_filter,
      Finset.mem_univ, true_and]
    have hadj_symm : JohnsonAdj p.R₁' p.R₁ ↔ JohnsonAdj p.R₁ p.R₁' :=
      ⟨johnsonAdj_symm, johnsonAdj_symm⟩
    have hpair : l1ClassPair (l1SwapPerm i) = ((l1ClassPair i).2, (l1ClassPair i).1) := by
      fin_cases i <;> rfl
    rw [hadj_symm, hpair]; tauto
  have hcard_swap : ∀ i : Fin 10, (l1Class n r Δ (l1SwapPerm i)).card = (l1Class n r Δ i).card := by
    intro i
    refine Finset.card_bij (fun p _ ↦ l1FullSwapPerm n r p)
      (fun p hp ↦ (hmem_swap i p).mpr hp)
      (fun _ _ _ _ h ↦ (l1FullSwapPerm n r).injective h)
      (fun q hq ↦ ⟨l1FullSwapPerm n r q, (hmem_swap i _).mp (by
        have : l1FullSwapPerm n r (l1FullSwapPerm n r q) = q := by rcases q with ⟨_, _⟩; rfl
        rwa [this]), by rcases q with ⟨_, _⟩; rfl⟩)
  ext p
  change (l1Sub10Embed Δ hΔ hr hn v).ofLp (l1FullSwapPerm n r p) = _
  rw [l1Sub10Embed_apply, l1Sub10Embed_apply, eucl_sum_apply, eucl_sum_apply]
  refine (Equiv.sum_comp l1SwapPerm _).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change v.ofLp (l1SwapPerm i) * (uniformState (l1Class n r Δ (l1SwapPerm i))).ofLp
      (l1FullSwapPerm n r p) =
    (l1Swap v).ofLp i * (uniformState (l1Class n r Δ i)).ofLp p
  have hlhs : (l1Swap v).ofLp i = v.ofLp (l1SwapPerm i) := by
    change v.ofLp (l1SwapPerm.symm i) = _; rfl
  rw [hlhs, uniformState_apply, uniformState_apply]
  have hsw : l1FullSwapPerm n r p ∈ l1Class n r Δ (l1SwapPerm i) ↔ p ∈ l1Class n r Δ i := by
    rw [hmem_swap]; have : l1SwapPerm (l1SwapPerm i) = i := by fin_cases i <;> rfl
    rw [this]
  rw [hcard_swap i]
  by_cases hp : p ∈ l1Class n r Δ i
  · simp [hp, hsw.mpr hp]
  · simp [hp, mt hsw.mp hp]

private theorem l1ColA_zero (n r : ℕ) (j : Fin 4) (i : Fin 10)
    (hne : (l1ClassPair i).1 ≠ j.val) : l1ColA n r j i = 0 := by
  fin_cases j <;> fin_cases i <;> first | exact absurd rfl hne | rfl

private theorem l1ColA_sq {n r : ℕ} (hr : 4 ≤ r) (hn : r + 4 ≤ n) (j : Fin 4) (i : Fin 10)
    (hmatch : (l1ClassPair i).1 = j.val) :
    ((l1ColA n r j i).re) ^ 2 =
      (l1ClassDeg n r j.val (l1ClassPair i).2 : ℝ) / ((r : ℝ) * ((n : ℝ) - r)) := by
  have hrR : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnR : (r : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hrR]
  have hnr : (0 : ℝ) < (n : ℝ) - r := by linarith only [hnR]
  have hnr1 : (0 : ℝ) < (n : ℝ) - r - 1 := by linarith only [hnR]
  have hnr2 : (0 : ℝ) < (n : ℝ) - r - 2 := by linarith only [hnR]
  have hnr3 : (0 : ℝ) < (n : ℝ) - r - 3 := by linarith only [hnR]
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hrR]
  have hr2 : (0 : ℝ) < (r : ℝ) - 2 := by linarith only [hrR]
  have hr3 : (0 : ℝ) < (r : ℝ) - 3 := by linarith only [hrR]
  have hsub_nr : ((n - r : ℕ) : ℝ) = (n : ℝ) - r := Nat.cast_sub (by omega : r ≤ n)
  have hsub_r1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
  have hsub_r2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ r)]; simp
  have hsub_r3 : ((r - 3 : ℕ) : ℝ) = (r : ℝ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ r)]; simp
  have hsub_nr3 : ((n - r - 3 : ℕ) : ℝ) = (n : ℝ) - r - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ n - r), hsub_nr]; simp
  have hi4 : (l1ClassPair i).1 < 4 := by fin_cases i <;> decide
  have hj_eq : j = ⟨(l1ClassPair i).1, hi4⟩ := Fin.ext hmatch.symm
  rw [hj_eq]
  fin_cases i <;> dsimp only <;>
    (first | rw [show l1ColA n r ⟨(l1ClassPair _).1, _⟩ _ = l1ColA n r 0 0 from rfl, l1ColA_0_0]
           | rw [show l1ColA n r ⟨(l1ClassPair _).1, _⟩ _ = l1ColA n r 0 1 from rfl, l1ColA_0_1]
           | rw [show l1ColA n r ⟨(l1ClassPair _).1, _⟩ _ = l1ColA n r 1 2 from rfl, l1ColA_1_2]
           | rw [show l1ColA n r ⟨(l1ClassPair _).1, _⟩ _ = l1ColA n r 1 3 from rfl, l1ColA_1_3]
           | rw [show l1ColA n r ⟨(l1ClassPair _).1, _⟩ _ = l1ColA n r 1 4 from rfl, l1ColA_1_4]
           | rw [show l1ColA n r ⟨(l1ClassPair _).1, _⟩ _ = l1ColA n r 2 5 from rfl, l1ColA_2_5]
           | rw [show l1ColA n r ⟨(l1ClassPair _).1, _⟩ _ = l1ColA n r 2 6 from rfl, l1ColA_2_6]
           | rw [show l1ColA n r ⟨(l1ClassPair _).1, _⟩ _ = l1ColA n r 2 7 from rfl, l1ColA_2_7]
           | rw [show l1ColA n r ⟨(l1ClassPair _).1, _⟩ _ = l1ColA n r 3 8 from rfl, l1ColA_3_8]
           | rw [show l1ColA n r ⟨(l1ClassPair _).1, _⟩ _ = l1ColA n r 3 9 from rfl,
               l1ColA_3_9]) <;>
    simp only [l1ClassPair, l1ClassDeg, Complex.ofReal_re,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, Nat.sub_zero,
      zero_mul, one_mul, add_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      hsub_r1, hsub_r2, hsub_r3, hsub_nr3] <;>
    rw [Real.sq_sqrt (by positivity)] <;>
    field_simp [hr0.ne', hnr.ne'] <;>
    (push_cast; ring)

private theorem l1Sub10Embed_mem_fullSubA {n r : ℕ} (Δ : Finset (Fin n)) (hΔ : Δ.card = 3)
    (hr : 4 ≤ r) (hn : r + 4 ≤ n) (x : EuclideanSpace ℂ (Fin 10)) (hx : x ∈ l1SubA n r) :
    l1Sub10Embed Δ hΔ hr hn x ∈ l1FullSubA n r := by
  have hsub_nr : ((n - r : ℕ) : ℝ) = (n : ℝ) - r := Nat.cast_sub (by omega : r ≤ n)
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
  rintro _ ⟨j, rfl⟩
  have hVj_pos : 0 < (l1VertexClass n r Δ j.val).card := by
    have hjr : j.val ≤ r := by have := j.isLt; omega
    rw [card_l1VertexClass_le hΔ hjr]
    exact mul_pos (Nat.choose_pos (by have := j.isLt; omega)) (Nat.choose_pos (by omega))
  have hsum : l1Sub10Embed Δ hΔ hr hn (l1ColA n r j) =
      ((Real.sqrt ((l1VertexClass n r Δ j.val).card : ℝ) : ℂ)⁻¹) •
        ∑ R₁ ∈ l1VertexClass n r Δ j.val, l1FullPhiA n r R₁ := by
    ext p
    rw [l1Sub10Embed_apply, eucl_sum_apply, PiLp.smul_apply, smul_eq_mul, eucl_sum_apply]
    by_cases hp : p ∈ l1EdgeFinset n r
    · obtain ⟨i₀, hi₀⟩ := mem_l1Class_exists hΔ hp
      rw [Finset.sum_eq_single i₀]
      · rw [PiLp.smul_apply, smul_eq_mul, uniformState_apply]
        simp only [hi₀, ↓reduceIte]
        by_cases hmatch : (l1ClassPair i₀).1 = j.val
        · have hR₁_mem : p.R₁ ∈ l1VertexClass n r Δ j.val :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi₀).2.1.trans hmatch⟩
          rw [Finset.sum_eq_single p.R₁]
          · have hp_mem : p ∈ Finset.univ.filter
                (fun q : L1EdgePos n r ↦ q.R₁ = p.R₁ ∧ JohnsonAdj p.R₁ q.R₁') :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hp).2⟩
            rw [l1FullPhiA, uniformState_apply]
            simp only [hp_mem, ↓reduceIte, card_l1Neighbors]
            rw [(l1ColA_real n r j i₀).1, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
              ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
            apply congrArg Complex.ofReal
            have hdeg_pos : 0 < (l1ClassDeg n r j.val (l1ClassPair i₀).2 : ℝ) := by
              have hc := card_l1Class hΔ hr hn i₀
              have hne := (l1Class_nonempty hΔ hr hn i₀).card_pos
              rw [hmatch] at hc
              have : 0 < l1ClassDeg n r j.val (l1ClassPair i₀).2 := by
                by_contra h0; push Not at h0
                have h0' : l1ClassDeg n r j.val (l1ClassPair i₀).2 = 0 := by omega
                rw [h0', mul_zero] at hc; omega
              exact_mod_cast this
            have hci : ((l1Class n r Δ i₀).card : ℝ) =
                ((l1VertexClass n r Δ j.val).card : ℝ) *
                  (l1ClassDeg n r j.val (l1ClassPair i₀).2 : ℝ) := by
              rw [card_l1Class hΔ hr hn i₀, hmatch]; push_cast; rfl
            have hcol_val : (l1ColA n r j i₀).re =
                Real.sqrt (l1ClassDeg n r j.val (l1ClassPair i₀).2 : ℝ) /
                  Real.sqrt ((r : ℝ) * ((n : ℝ) - r)) := by
              rw [← Real.sqrt_div (by positivity), ← l1ColA_sq hr hn j i₀ hmatch,
                Real.sqrt_sq (l1ColA_real n r j i₀).2]
            have hV_nn : (0 : ℝ) ≤ ((l1VertexClass n r Δ j.val).card : ℝ) := Nat.cast_nonneg _
            rw [hcol_val, hci, Real.sqrt_mul hV_nn, mul_inv, Nat.cast_mul, hsub_nr]
            set a : ℝ := Real.sqrt (l1ClassDeg n r j.val (l1ClassPair i₀).2 : ℝ)
            set b : ℝ := Real.sqrt ((r : ℝ) * ((n : ℝ) - r))
            set c : ℝ := Real.sqrt ((l1VertexClass n r Δ j.val).card : ℝ)
            have ha : a ≠ 0 := (Real.sqrt_pos.mpr hdeg_pos).ne'
            have hb : b ≠ 0 := (Real.sqrt_pos.mpr (by
              have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
              have : (0 : ℝ) < (n : ℝ) - r := by
                rw [← hsub_nr]; exact_mod_cast (by omega : 0 < n - r)
              positivity)).ne'
            have hc : c ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hVj_pos)).ne'
            field_simp [ha, hb, hc]
          · intro R₁ _ hR₁ne
            simp [l1FullPhiA, uniformState_apply, Ne.symm hR₁ne]
          · intro h; exact absurd hR₁_mem h
        · rw [l1ColA_zero n r j i₀ hmatch, zero_mul]
          symm; rw [mul_eq_zero]; right
          refine Finset.sum_eq_zero fun R₁ hR₁ ↦ ?_
          have hne : p.R₁ ≠ R₁ := fun hEq ↦ by
            apply hmatch
            have h1 := (Finset.mem_filter.mp hi₀).2.1
            have h2 := (Finset.mem_filter.mp hR₁).2
            rw [hEq] at h1; exact h1.symm.trans h2
          simp [l1FullPhiA, uniformState_apply, hne]
      · intro k _ hki
        have hnot : p ∉ l1Class n r Δ k :=
          Finset.disjoint_left.mp (l1Class_disjoint Δ hki.symm) hi₀
        simp [uniformState_apply, hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hL : (∑ i : Fin 10, (l1ColA n r j i • uniformState (l1Class n r Δ i)).ofLp p) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hnot : p ∉ l1Class n r Δ i := fun h ↦ hp (Finset.mem_filter.mp h).1
          simp [uniformState_apply, hnot]
      have hR : (∑ R₁ ∈ l1VertexClass n r Δ j.val, (l1FullPhiA n r R₁).ofLp p) = 0 :=
        Finset.sum_eq_zero fun R₁ _ ↦ by
          have hnot : ¬ (p.R₁ = R₁ ∧ JohnsonAdj R₁ p.R₁') := by
            rintro ⟨rfl, hadj⟩; exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
          simp [l1FullPhiA, uniformState_apply, hnot]
      rw [hL, hR, mul_zero]
  rw [hsum]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun R₁ _ ↦ Submodule.subset_span ⟨R₁, rfl⟩)

private theorem l1Sub10Embed_mem_fullSubA_orth {n r : ℕ} (Δ : Finset (Fin n)) (hΔ : Δ.card = 3)
    (hr : 4 ≤ r) (hn : r + 4 ≤ n) (y : EuclideanSpace ℂ (Fin 10)) (hy : y ∈ (l1SubA n r)ᗮ) :
    l1Sub10Embed Δ hΔ hr hn y ∈ (l1FullSubA n r)ᗮ := by
  have hsub_nr : ((n - r : ℕ) : ℝ) = (n : ℝ) - r := Nat.cast_sub (by omega : r ≤ n)
  rw [l1FullSubA, Submodule.mem_orthogonal]; intro u hu
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
  rintro _ ⟨R₁, rfl⟩
  have hjlt : (R₁.val ∩ Δ).card < 4 := by
    have : (R₁.val ∩ Δ).card ≤ 3 := hΔ ▸ Finset.card_le_card Finset.inter_subset_right; omega
  set j : Fin 4 := ⟨(R₁.val ∩ Δ).card, hjlt⟩
  have hVj_pos : (0 : ℝ) < ((l1VertexClass n r Δ j.val).card : ℝ) := by
    have hjr : j.val ≤ r := by have := j.isLt; omega
    rw [card_l1VertexClass_le hΔ hjr]
    exact_mod_cast mul_pos (Nat.choose_pos (by have := j.isLt; omega))
      (Nat.choose_pos (by omega))
  have hinner : ⟪l1FullPhiA n r R₁, l1Sub10Embed Δ hΔ hr hn y⟫_ℂ =
      ((Real.sqrt ((l1VertexClass n r Δ j.val).card : ℝ) : ℂ)⁻¹) * ⟪l1ColA n r j, y⟫_ℂ := by
    rw [l1Sub10Embed_apply, inner_sum, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, RCLike.inner_apply]
    by_cases hmatch : (l1ClassPair i).1 = j.val
    · have hPhi_i : ⟪l1FullPhiA n r R₁, uniformState (l1Class n r Δ i)⟫_ℂ =
          ((Real.sqrt ((l1VertexClass n r Δ j.val).card : ℝ) : ℂ)⁻¹) *
            (starRingEnd ℂ) (l1ColA n r j i) := by
        rw [PiLp.inner_apply]
        set F : Finset (L1EdgePos n r) := Finset.univ.filter fun p ↦
          p.R₁ = R₁ ∧ JohnsonAdj R₁ p.R₁' ∧ (p.R₁'.val ∩ Δ).card = (l1ClassPair i).2
        have hF_card : F.card = l1ClassDeg n r j.val (l1ClassPair i).2 :=
          card_l1Neighbors_class hΔ hr hn R₁ (l1ClassPair i).2
        have hterm : ∀ p : L1EdgePos n r,
            ⟪(l1FullPhiA n r R₁).ofLp p, (uniformState (l1Class n r Δ i)).ofLp p⟫_ℂ =
              if p ∈ F then
                ((Real.sqrt ((r * (n - r) : ℕ) : ℝ) : ℂ)⁻¹) *
                  ((Real.sqrt ((l1Class n r Δ i).card : ℝ) : ℂ)⁻¹)
              else 0 := fun p ↦ by
          rw [l1FullPhiA, uniformState_apply, uniformState_apply, card_l1Neighbors]
          by_cases hp : p ∈ F
          · have hp' := (Finset.mem_filter.mp hp).2
            have hp1 : p.R₁ = R₁ ∧ JohnsonAdj R₁ p.R₁' := ⟨hp'.1, hp'.2.1⟩
            have hp2 : p ∈ l1Class n r Δ i := Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.1.symm ▸ hp'.2.1⟩,
                hp'.1.symm ▸ hmatch.symm, hp'.2.2⟩
            simp only [hp, Finset.mem_filter, Finset.mem_univ, true_and, hp1, hp2, ↓reduceIte,
              RCLike.inner_apply, map_inv₀, Complex.conj_ofReal, mul_comm]
          · simp only [hp, ↓reduceIte]
            by_cases hp1 : p.R₁ = R₁ ∧ JohnsonAdj R₁ p.R₁'
            · have hp2 : p ∉ l1Class n r Δ i := fun h ↦ hp (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hp1.1, hp1.2, (Finset.mem_filter.mp h).2.2⟩)
              simp [hp1, hp2]
            · simp [hp1]
        simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          hF_card]
        rw [(l1ColA_real n r j i).1, Complex.conj_ofReal, ← Complex.ofReal_inv,
          ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_natCast,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        apply congrArg Complex.ofReal
        have hdeg_pos : 0 < (l1ClassDeg n r j.val (l1ClassPair i).2 : ℝ) := by
          have hc := card_l1Class hΔ hr hn i
          have hne := (l1Class_nonempty hΔ hr hn i).card_pos
          rw [hmatch] at hc
          have : 0 < l1ClassDeg n r j.val (l1ClassPair i).2 := by
            by_contra h0; push Not at h0
            have h0' : l1ClassDeg n r j.val (l1ClassPair i).2 = 0 := by omega
            rw [h0', mul_zero] at hc; omega
          exact_mod_cast this
        have hci : ((l1Class n r Δ i).card : ℝ) =
            ((l1VertexClass n r Δ j.val).card : ℝ) *
              (l1ClassDeg n r j.val (l1ClassPair i).2 : ℝ) := by
          rw [card_l1Class hΔ hr hn i, hmatch]; push_cast; rfl
        have hcol_val : (l1ColA n r j i).re =
            Real.sqrt (l1ClassDeg n r j.val (l1ClassPair i).2 : ℝ) /
              Real.sqrt ((r : ℝ) * ((n : ℝ) - r)) := by
          rw [← Real.sqrt_div (by positivity), ← l1ColA_sq hr hn j i hmatch,
            Real.sqrt_sq (l1ColA_real n r j i).2]
        rw [hcol_val, hci, Real.sqrt_mul hVj_pos.le, mul_inv, Nat.cast_mul, hsub_nr]
        set a : ℝ := Real.sqrt (l1ClassDeg n r j.val (l1ClassPair i).2 : ℝ)
        set b : ℝ := Real.sqrt ((r : ℝ) * ((n : ℝ) - r))
        set c : ℝ := Real.sqrt ((l1VertexClass n r Δ j.val).card : ℝ)
        have hd_sq : (l1ClassDeg n r j.val (l1ClassPair i).2 : ℝ) = a ^ 2 :=
          (Real.sq_sqrt hdeg_pos.le).symm
        have ha : a ≠ 0 := (Real.sqrt_pos.mpr hdeg_pos).ne'
        have hb : b ≠ 0 := (Real.sqrt_pos.mpr (by
          have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
          have : (0 : ℝ) < (n : ℝ) - r := by
            rw [← hsub_nr]; exact_mod_cast (by omega : 0 < n - r)
          positivity)).ne'
        have hc : c ≠ 0 := (Real.sqrt_pos.mpr hVj_pos).ne'
        rw [hd_sq]
        field_simp [ha, hb, hc]
      rw [hPhi_i]; ring
    · have hcol0 : l1ColA n r j i = 0 := l1ColA_zero n r j i hmatch
      have hdisj_i : Disjoint
          (Finset.univ.filter fun p : L1EdgePos n r ↦ p.R₁ = R₁ ∧ JohnsonAdj R₁ p.R₁')
          (l1Class n r Δ i) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have h1 := (Finset.mem_filter.mp hp1).2.1
        have h2 := (Finset.mem_filter.mp hp2).2.1
        rw [h1] at h2; exact hmatch h2.symm
      rw [hcol0, map_zero, mul_zero, mul_zero, l1FullPhiA,
        inner_uniformState_disjoint hdisj_i, mul_zero]
  rw [hinner, (Submodule.mem_orthogonal _ _).mp hy _ (Submodule.subset_span ⟨j, rfl⟩), mul_zero]

/-- `l1FullWalk` intertwines with `l1Walk` under `l1Sub10Embed`. -/
theorem l1FullWalk_embed {n r : ℕ} (Δ : Finset (Fin n)) (hΔ : Δ.card = 3)
    (hr : 4 ≤ r) (hn : r + 4 ≤ n) (v : EuclideanSpace ℂ (Fin 10)) :
    l1FullWalk n r (l1Sub10Embed Δ hΔ hr hn v) = l1Sub10Embed Δ hΔ hr hn (l1Walk n r v) := by
  rw [l1Walk_apply]
  simp only [l1FullWalk, LinearIsometryEquiv.trans_apply, negEquiv_apply]
  have hps : phaseShift (l1FullSubA n r) Real.pi (l1Sub10Embed Δ hΔ hr hn v) =
      l1Sub10Embed Δ hΔ hr hn (phaseShift (l1SubA n r) Real.pi v) := by
    set u := (l1SubA n r).starProjection v
    set w := v - u
    have hu : u ∈ l1SubA n r := Submodule.starProjection_apply_mem _ _
    have hw : w ∈ (l1SubA n r)ᗮ := Submodule.sub_starProjection_mem_orthogonal v
    have hv : v = u + w := by simp [w]
    rw [hv, map_add, map_add, map_add, map_add,
      phaseShift_of_mem _ _ (l1Sub10Embed_mem_fullSubA Δ hΔ hr hn u hu),
      phaseShift_of_mem _ _ hu,
      phaseShift_of_mem_orthogonal _ _ (l1Sub10Embed_mem_fullSubA_orth Δ hΔ hr hn w hw),
      phaseShift_of_mem_orthogonal _ _ hw, map_smul]
  rw [hps, ← map_neg, l1FullSwap_embed]

/-- Target phase-shift intertwining: `markedPhaseShift (l1FullMarkedSubspace n r Δ) θ` acts on
`l1Sub10Embed v` identically to `markedPhaseShift (ℂ ∙ l1Target) θ`. -/
theorem l1FullMarkedPhaseShift_embed {n r : ℕ} (Δ : Finset (Fin n)) (hΔ : Δ.card = 3)
    (hr : 4 ≤ r) (hn : r + 4 ≤ n) (θ : ℝ) (v : EuclideanSpace ℂ (Fin 10)) :
    markedPhaseShift (l1FullMarkedSubspace n r Δ) θ (l1Sub10Embed Δ hΔ hr hn v) =
      l1Sub10Embed Δ hΔ hr hn (markedPhaseShift (ℂ ∙ l1Target) θ v) := by
  have hv : v = ∑ i : Fin 10, v i • EuclideanSpace.single i (1 : ℂ) := by
    ext j; simp [eucl_sum_apply, EuclideanSpace.single]
  have hE_single : ∀ i : Fin 10,
      l1Sub10Embed Δ hΔ hr hn (EuclideanSpace.single i (1 : ℂ)) =
        uniformState (l1Class n r Δ i) := fun i ↦ by
    rw [l1Sub10Embed_apply, Finset.sum_eq_single i]
    · simp [EuclideanSpace.single]
    · intro k _ hki; simp [EuclideanSpace.single, hki]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmem3 : uniformState (l1Class n r Δ 3) ∈ l1FullMarkedSubspace n r Δ :=
    uniformState_mem_of_single_mem fun p hp ↦ ket_mem_l1FullMarkedSubspace hp
  have horth_full : ∀ i : Fin 10, i ≠ 3 →
      uniformState (l1Class n r Δ i) ∈ (l1FullMarkedSubspace n r Δ)ᗮ := fun i hi ↦ by
    rw [Submodule.mem_orthogonal]; intro u hu
    unfold l1FullMarkedSubspace at hu
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
    rintro _ ⟨p, hp, rfl⟩
    rw [PiLp.inner_apply, Finset.sum_eq_single p]
    · have hnot : p ∉ l1Class n r Δ i := Finset.disjoint_left.mp (l1Class_disjoint Δ hi.symm) hp
      simp [ket_apply, uniformState_apply, hnot]
    · intro q _ hqp; simp [ket_apply, hqp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have horth_10 : ∀ i : Fin 10, i ≠ 3 → EuclideanSpace.single i (1 : ℂ) ∈ (ℂ ∙ l1Target)ᗮ :=
    fun i hi ↦ by
      rw [Submodule.mem_orthogonal]; intro u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [inner_smul_left, inner_l1Target_left]
      simp [EuclideanSpace.single, hi]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, hE_single]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = 3
  · subst hi
    change v.ofLp 3 • markedPhaseShift (l1FullMarkedSubspace n r Δ) θ
        (uniformState (l1Class n r Δ 3)) =
      v.ofLp 3 • l1Sub10Embed Δ hΔ hr hn (markedPhaseShift (ℂ ∙ l1Target) θ l1Target)
    rw [markedPhaseShift_of_mem _ hmem3,
      markedPhaseShift_of_mem _ (Submodule.mem_span_singleton_self _), map_smul,
      l1Sub10Embed_target]
  · rw [markedPhaseShift_of_mem_orthogonal _ (horth_full i hi),
      markedPhaseShift_of_mem_orthogonal _ (horth_10 i hi), hE_single]

end Papers.arxiv_2309_13268
