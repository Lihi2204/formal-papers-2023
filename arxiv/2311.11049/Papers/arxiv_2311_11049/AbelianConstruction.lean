module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumana Hatui, "On Projective
   representations of direct product of groups", arXiv:2311.11049,
   https://arxiv.org/abs/2311.11049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11049.AbelianClassification
public import TauCeti.LinearAlgebra.Matrix.Echelon.KernelBasis
public import TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce
public import Mathlib.Algebra.Field.ZMod

import PaperLib.RepresentationTheory.ProjectiveRepresentation.Schur
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Explicit Construction of Irreducible Bilinear Projective Representations (§3.1)

This module formalizes the RREF subgroup `G₃`, transversal `T`, Mackey irreducibility lemma,
general existence of irreducible projective representations for bilinear cocycles, and Example 3.3
`(1)`–`(2)` of Sumana Hatui, *On Projective representations of direct product of groups*
(`arXiv:2311.11049`, Section 3.1, lines 449–541). All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2311_11049.rrefKernelGen`, `Papers.arxiv_2311_11049.rrefKernelSubgroup`,
  `Papers.arxiv_2311_11049.rrefSubgroupG3`, `Papers.arxiv_2311_11049.trivRep`,
  `Papers.arxiv_2311_11049.rrefTransversal`.
* `Papers.arxiv_2311_11049.conj_trivRep_ne_of_mem_transversal`,
  `Papers.arxiv_2311_11049.not_isLinearlyProjectiveEquiv_conj_trivRep`,
  `Papers.arxiv_2311_11049.rrefIndRep`,
  `Papers.arxiv_2311_11049.isIrreducibleProjectiveRep_rrefIndRep`,
  `Papers.arxiv_2311_11049.exists_irreducible_of_isBilinearCocycle`.
* `Papers.arxiv_2311_11049.example1Matrix1`, `Papers.arxiv_2311_11049.example1Rep1`,
  `Papers.arxiv_2311_11049.finrank_example1Rep1`,
  `Papers.arxiv_2311_11049.example1Matrix2`, `Papers.arxiv_2311_11049.example1Rep2`,
  `Papers.arxiv_2311_11049.finrank_example1Rep2`.

## Source correspondence

* `Proj_Abelian.tex` (`arXiv:2311.11049`):
  - Section 3.1 (`\label{construction}`, lines 449–470): RREF kernel generators, `G₃`,
    triviality of `α|_{G₃ × G₃}`, and transversal `T`.
  - Section 3.1 (lines 475–493): Lemma `ρ^{(z)} ≠ ρ` for `z ∈ T \ {1}` and irreducibility of
    `Ind_{G₃}^G(1)` via Mackey's criterion.
  - Section 3.1 (`\label{example1}`, lines 498–541): explicit `p × p` representations for
    `C₁ = !![1, 1; 0, 0]` and `C₂ = !![1, 0; 1, 0]`.

## Formalization Notes

* Line 479 writes `z ≠ 0` for `z ≠ 1` in the multiplicative group `G`, and line 480 writes
  `g ∈ G` where the domain of `ρ^{(z)}` is `G₃`; the corrected statements on `z ∈ T \ {1}` and
  `g ∈ G₃` are formalized faithfully.
-/

public section

namespace Papers.arxiv_2311_11049

open TauCeti ProjectiveRep
open scoped Matrix

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-! ### 1. RREF Kernel Subgroup `G₃` and Transversal `T` (§3.1) -/

section RREFConstruction

/-- Kernel generator `w_j` attached to column `j` of the RREF of `C` (`Proj_Abelian.tex`,
line 454). -/
def rrefKernelGen (p : ℕ) [Fact p.Prime] {t s : ℕ} (C : Matrix (Fin t) (Fin s) (ZMod p))
    (j : Fin s) : G₂ p s :=
  fun c ↦ Multiplicative.ofAdd (TauCeti.kernelVector (List.ofFn C) j c)

/-- Definitional unfolding of `rrefKernelGen`. -/
theorem rrefKernelGen_def (p : ℕ) [Fact p.Prime] {t s : ℕ} (C : Matrix (Fin t) (Fin s) (ZMod p))
    (j : Fin s) :
    rrefKernelGen p C j = fun c ↦ Multiplicative.ofAdd (TauCeti.kernelVector (List.ofFn C) j c) :=
  by rfl

/-- Coordinatewise evaluation of `rrefKernelGen`. -/
@[simp] theorem rrefKernelGen_apply (p : ℕ) [Fact p.Prime] {t s : ℕ}
    (C : Matrix (Fin t) (Fin s) (ZMod p)) (j c : Fin s) :
    rrefKernelGen p C j c = Multiplicative.ofAdd (TauCeti.kernelVector (List.ofFn C) j c) := by
  rfl

/-- Explicit product formula `w_j = (∏ l, y_{k_l}^{-a_{l,j}}) * y_j` for each free column `j`
(`Proj_Abelian.tex`, line 454). -/
theorem rrefKernelGen_eq_prod_yGen (p : ℕ) [Fact p.Prime] {t s : ℕ}
    (C : Matrix (Fin t) (Fin s) (ZMod p)) {j : Fin s}
    (hj : TauCeti.IsFreeColumn (List.ofFn C) j) :
    rrefKernelGen p C j =
      (∏ l : Fin (TauCeti.rowReduce (List.ofFn C)).length,
        yGen p s (TauCeti.pivotColumn (List.ofFn C) l) ^
          (-(TauCeti.rowReduceMatrix (List.ofFn C) l j).val : ℤ)) * yGen p s j := by
  ext c
  rw [rrefKernelGen_apply, Pi.mul_apply, Finset.prod_apply]
  by_cases hc : TauCeti.IsFreeColumn (List.ofFn C) c
  · have hprod : (∏ l : Fin (TauCeti.rowReduce (List.ofFn C)).length,
        (yGen p s (TauCeti.pivotColumn (List.ofFn C) l) ^
          (-(TauCeti.rowReduceMatrix (List.ofFn C) l j).val : ℤ)) c) = 1 := by
      refine Finset.prod_eq_one fun l _ ↦ ?_
      have hne : c ≠ TauCeti.pivotColumn (List.ofFn C) l := fun h ↦
        TauCeti.not_isFreeColumn_pivotColumn (List.ofFn C) l (h ▸ hc)
      simp [yGen_apply, hne]
    rw [hprod, one_mul, TauCeti.kernelVector_apply_of_isFreeColumn hc j, yGen_apply]
    split_ifs <;> rfl
  · obtain ⟨l₀, rfl⟩ := (TauCeti.not_isFreeColumn_iff (List.ofFn C)).mp hc
    have hne_j : TauCeti.pivotColumn (List.ofFn C) l₀ ≠ j := fun h ↦
      TauCeti.not_isFreeColumn_pivotColumn (List.ofFn C) l₀ (h ▸ hj)
    have hprod : (∏ l : Fin (TauCeti.rowReduce (List.ofFn C)).length,
        (yGen p s (TauCeti.pivotColumn (List.ofFn C) l) ^
          (-(TauCeti.rowReduceMatrix (List.ofFn C) l j).val : ℤ))
          (TauCeti.pivotColumn (List.ofFn C) l₀)) =
        Multiplicative.ofAdd (-(TauCeti.rowReduceMatrix (List.ofFn C) l₀ j)) := by
      rw [Finset.prod_eq_single l₀
        (fun l _ hll₀ ↦ by
          have hne : TauCeti.pivotColumn (List.ofFn C) l₀ ≠
              TauCeti.pivotColumn (List.ofFn C) l :=
            (TauCeti.pivotColumn_injective (List.ofFn C)).ne hll₀.symm
          simp [yGen_apply, hne])
        (fun h ↦ absurd (Finset.mem_univ l₀) h)]
      rw [Pi.pow_apply, yGen_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_natCast,
        ZMod.natCast_zmod_val]
    rw [hprod, TauCeti.kernelVector_pivotColumn hj l₀, yGen_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne_j), mul_one]

/-- Subgroup `K₀ ≤ G₂` generated by the RREF kernel vectors `w_j` for free columns `j`. -/
def rrefKernelSubgroup (p : ℕ) [Fact p.Prime] {t s : ℕ}
    (C : Matrix (Fin t) (Fin s) (ZMod p)) : Subgroup (G₂ p s) :=
  Subgroup.closure (Set.range fun j : {j : Fin s // TauCeti.IsFreeColumn (List.ofFn C) j} ↦
    rrefKernelGen p C j.1)

/-- Definitional unfolding of `rrefKernelSubgroup`. -/
theorem rrefKernelSubgroup_def (p : ℕ) [Fact p.Prime] {t s : ℕ}
    (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    rrefKernelSubgroup p C =
      Subgroup.closure (Set.range fun j : {j : Fin s // TauCeti.IsFreeColumn (List.ofFn C) j} ↦
        rrefKernelGen p C j.1) := by
  rfl

/-- Membership in `rrefKernelSubgroup p C` characterizes the kernel `ker C` inside `G₂ p s`. -/
theorem mem_rrefKernelSubgroup_iff (p : ℕ) [Fact p.Prime] {t s : ℕ}
    (C : Matrix (Fin t) (Fin s) (ZMod p)) {b : G₂ p s} :
    b ∈ rrefKernelSubgroup p C ↔ C *ᵥ (fun c ↦ (b c).toAdd) = 0 := by
  constructor
  · intro hb
    rw [rrefKernelSubgroup_def] at hb
    induction hb using Subgroup.closure_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact TauCeti.mulVec_kernelVector C j.1
    | one => exact Matrix.mulVec_zero C
    | mul x y _ _ hx hy =>
      change C *ᵥ ((fun c ↦ (x c).toAdd) + (fun c ↦ (y c).toAdd)) = 0
      rw [Matrix.mulVec_add, hx, hy, add_zero]
    | inv x _ hx =>
      change C *ᵥ (-(fun c ↦ (x c).toAdd)) = 0
      rw [Matrix.mulVec_neg, hx, neg_zero]
  · intro hb
    have hsum := TauCeti.eq_sum_smul_kernelVector_of_mulVec_eq_zero C hb
    have hb_eq : b = ∏ j : {j : Fin s // TauCeti.IsFreeColumn (List.ofFn C) j},
        rrefKernelGen p C j.1 ^ (b j.1).toAdd.val := by
      ext c
      apply Multiplicative.toAdd.injective
      have hc := congrFun hsum c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hc
      have hprod : ((∏ j : {j : Fin s // TauCeti.IsFreeColumn (List.ofFn C) j},
            rrefKernelGen p C j.1 ^ (b j.1).toAdd.val) c).toAdd =
          ∑ j : {j : Fin s // TauCeti.IsFreeColumn (List.ofFn C) j},
            (b j.1).toAdd * TauCeti.kernelVector (List.ofFn C) j.1 c := by
        rw [Finset.prod_apply, toAdd_prod]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Pi.pow_apply, rrefKernelGen_apply, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul,
            ZMod.natCast_zmod_val]
      exact hc.trans hprod.symm
    rw [hb_eq, rrefKernelSubgroup_def]
    exact Subgroup.prod_mem _ fun j _ ↦
      Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self j)) _

/-- Cardinality of `rrefKernelSubgroup p C` equals `p ^ (s - C.rank)`. -/
theorem natCard_rrefKernelSubgroup (p : ℕ) [Fact p.Prime] {t s : ℕ}
    (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    Nat.card (rrefKernelSubgroup p C) = p ^ (s - C.rank) := by
  let e : rrefKernelSubgroup p C ≃ LinearMap.ker C.mulVecLin :=
    { toFun := fun b ↦
        ⟨fun c ↦ (b.1 c).toAdd, LinearMap.mem_ker.mpr ((mem_rrefKernelSubgroup_iff p C).mp b.2)⟩
      invFun := fun v ↦
        ⟨fun c ↦ Multiplicative.ofAdd (v.1 c),
          (mem_rrefKernelSubgroup_iff p C).mpr (LinearMap.mem_ker.mp v.2)⟩
      left_inv := fun b ↦ Subtype.ext (funext fun c ↦ ofAdd_toAdd (b.1 c))
      right_inv := fun v ↦ Subtype.ext (funext fun c ↦ toAdd_ofAdd (v.1 c)) }
  rw [Nat.card_congr e, Nat.card_congr (TauCeti.freeColumnBasis C).equivFun.toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, TauCeti.card_isFreeColumn]

/-- `⊥ × K₀` is contained in the skew-pairing radical `G₀` (`Proj_Abelian.tex`, lines 452–456). -/
theorem bot_prod_rrefKernelSubgroup_le_skewPairingRadical (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    Subgroup.prod (⊥ : Subgroup (G₁ p r)) (rrefKernelSubgroup p C) ≤
      skewPairingRadical (bilinearCocycleOfMatrix p hr C) := by
  rintro ⟨a, b⟩ hab
  rw [Subgroup.mem_prod, Subgroup.mem_bot] at hab
  rcases hab with ⟨rfl, hb⟩
  have hker : C *ᵥ (fun c ↦ (b c).toAdd) = 0 := (mem_rrefKernelSubgroup_iff p C).mp hb
  rw [mem_skewPairingRadical_bilinearCocycleOfMatrix_iff]
  ext x
  rcases x with i | j
  · simp only [coordHom_apply, toAdd_ofAdd, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      skewBlockMatrix_inl_inl, zero_mul, Finset.sum_const_zero, zero_add,
      skewBlockMatrix_inl_inr, Sum.elim_inr, Pi.zero_apply]
    exact congrFun hker i
  · simp [coordHom_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- The subgroup `G₃ = G₁ × K₀` of `AbelianPProd p r s` (`Proj_Abelian.tex`, line 462). -/
def rrefSubgroupG3 (p : ℕ) [Fact p.Prime] {t s : ℕ} (r : Fin t → ℕ)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) : Subgroup (AbelianPProd p r s) :=
  Subgroup.prod (⊤ : Subgroup (G₁ p r)) (rrefKernelSubgroup p C)

/-- Definitional unfolding of `rrefSubgroupG3`. -/
theorem rrefSubgroupG3_def (p : ℕ) [Fact p.Prime] {t s : ℕ} (r : Fin t → ℕ)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    rrefSubgroupG3 p r C = Subgroup.prod (⊤ : Subgroup (G₁ p r)) (rrefKernelSubgroup p C) := by
  rfl

/-- Membership characterization for `rrefSubgroupG3`. -/
@[simp] theorem mem_rrefSubgroupG3_iff (p : ℕ) [Fact p.Prime] {t s : ℕ} (r : Fin t → ℕ)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) {g : AbelianPProd p r s} :
    g ∈ rrefSubgroupG3 p r C ↔ g.2 ∈ rrefKernelSubgroup p C := by
  simp [rrefSubgroupG3_def, Subgroup.mem_prod]

/-- The subgroup `G₃` has index `p ^ C.rank` in `AbelianPProd p r s` (`Proj_Abelian.tex`,
line 462). -/
theorem index_rrefSubgroupG3 (p : ℕ) [Fact p.Prime] {t s : ℕ} (r : Fin t → ℕ)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    (rrefSubgroupG3 p r C).index = p ^ C.rank := by
  have hmul := Subgroup.index_mul_card (rrefSubgroupG3 p r C)
  let e : rrefSubgroupG3 p r C ≃ G₁ p r × rrefKernelSubgroup p C :=
    { toFun := fun g ↦ (g.1.1, ⟨g.1.2, (mem_rrefSubgroupG3_iff p r C).mp g.2⟩)
      invFun := fun x ↦ ⟨(x.1, x.2.1), (mem_rrefSubgroupG3_iff p r C).mpr x.2.2⟩
      left_inv := fun g ↦ Subtype.ext rfl
      right_inv := fun x ↦ Prod.ext rfl (Subtype.ext rfl) }
  have hcardG3 : Nat.card (rrefSubgroupG3 p r C) = Nat.card (G₁ p r) * p ^ (s - C.rank) := by
    rw [Nat.card_congr e, Nat.card_prod, natCard_rrefKernelSubgroup]
  have hcardG : Nat.card (AbelianPProd p r s) =
      p ^ C.rank * (Nat.card (G₁ p r) * p ^ (s - C.rank)) := by
    calc Nat.card (AbelianPProd p r s) = Nat.card (G₁ p r) * p ^ s := by
          rw [Nat.card_prod, natCard_G₂]
      _ = Nat.card (G₁ p r) * p ^ (C.rank + (s - C.rank)) := by
          rw [Nat.add_sub_of_le (Matrix.rank_le_width C)]
      _ = p ^ C.rank * (Nat.card (G₁ p r) * p ^ (s - C.rank)) := by
          rw [pow_add]; ring
  rw [hcardG3, hcardG] at hmul
  have hpos : 0 < Nat.card (G₁ p r) * p ^ (s - C.rank) :=
    mul_pos Nat.card_pos (pow_pos (Nat.Prime.pos Fact.out) _)
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- The bilinear cocycle `bilinearCocycleOfMatrix p hr C` is identically `1` on `G₃ × G₃`
(`Proj_Abelian.tex`, lines 464–469). -/
theorem bilinearCocycleOfMatrix_eq_one_on_rrefSubgroupG3 (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p))
    (x y : rrefSubgroupG3 p r C) :
    bilinearCocycleOfMatrix p hr C x y = 1 := by
  have hy : (1, x.1.2) ∈ skewPairingRadical (bilinearCocycleOfMatrix p hr C) :=
    bot_prod_rrefKernelSubgroup_le_skewPairingRadical p hr C
      (Subgroup.mem_prod.mpr ⟨Subgroup.mem_bot.mpr rfl, (mem_rrefSubgroupG3_iff p r C).mp x.2⟩)
  have hskew := (isAlphaRegular_iff (bilinearCocycleOfMatrix p hr C) (1, x.1.2)).mp
    (mem_skewPairingRadical_iff_isAlphaRegular.mp hy) (y.1.1, 1) (Commute.all _ _)
  have h1 : bilinearCocycleOfMatrix p hr C x.1 y.1 =
      bilinearCocycleOfMatrix p hr C (1, x.1.2) (y.1.1, 1) := by
    simp [bilinearCocycleOfMatrix_def]
  have h2 : bilinearCocycleOfMatrix p hr C (y.1.1, 1) (1, x.1.2) = 1 := by
    simp [bilinearCocycleOfMatrix_def]
  rw [h1, hskew, h2]

/-- Trivial `1`-dimensional representation on a type `H`. -/
def trivRep (H : Type*) : H → (ℂ ≃ₗ[ℂ] ℂ) :=
  fun _ ↦ LinearEquiv.refl ℂ ℂ

/-- Definitional unfolding of `trivRep`. -/
theorem trivRep_def (H : Type*) (x : H) : trivRep H x = LinearEquiv.refl ℂ ℂ := by
  rfl

/-- Evaluation of `trivRep H`. -/
@[simp] theorem trivRep_apply (H : Type*) (x : H) (v : ℂ) : trivRep H x v = v := by
  rfl

/-- The trivial representation `trivRep G₃` is an `α|_{G₃ × G₃}`-projective representation. -/
theorem isProjectiveRep_trivRep_rrefSubgroupG3 (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    IsProjectiveRep (trivRep (rrefSubgroupG3 p r C))
      (fun x y : rrefSubgroupG3 p r C ↦ bilinearCocycleOfMatrix p hr C x y) := by
  refine IsProjectiveRep.of_map_one_mul_apply ?_ fun x y v ↦ ?_
  · ext v; simp
  · simp [bilinearCocycleOfMatrix_eq_one_on_rrefSubgroupG3 p hr C x y]

/-- The trivial `1`-dimensional representation `trivRep H` is irreducible. -/
theorem isIrreducibleProjectiveRep_trivRep (H : Type*) :
    IsIrreducibleProjectiveRep (trivRep H) := by
  refine isIrreducibleProjectiveRep_iff.mpr ⟨inferInstance, fun W _ ↦ ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    rw [eq_top_iff]
    intro z _
    have hsmul : z = (z * w⁻¹) • w := by simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw0]
    rw [hsmul]
    exact W.smul_mem _ hw

/-- Transversal `T = {∏_l y_{k_l}^{r_l} | 0 ≤ r_l < p}` of `G₃` in `G` (`Proj_Abelian.tex`,
line 470). -/
def rrefTransversal (p : ℕ) [Fact p.Prime] {t s : ℕ} (r : Fin t → ℕ)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) : Set (AbelianPProd p r s) :=
  {g | ∃ f : Fin (TauCeti.rowReduce (List.ofFn C)).length → Fin p,
    g = (1, ∏ l, yGen p s (TauCeti.pivotColumn (List.ofFn C) l) ^ (f l : ℕ))}

/-- Definitional unfolding of `rrefTransversal`. -/
theorem rrefTransversal_def (p : ℕ) [Fact p.Prime] {t s : ℕ} (r : Fin t → ℕ)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    rrefTransversal p r C =
      {g | ∃ f : Fin (TauCeti.rowReduce (List.ofFn C)).length → Fin p,
        g = (1, ∏ l, yGen p s (TauCeti.pivotColumn (List.ofFn C) l) ^ (f l : ℕ))} := by
  rfl

/-- Membership characterization for `rrefTransversal`. -/
theorem mem_rrefTransversal_iff (p : ℕ) [Fact p.Prime] {t s : ℕ} (r : Fin t → ℕ)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) {g : AbelianPProd p r s} :
    g ∈ rrefTransversal p r C ↔
      ∃ f : Fin (TauCeti.rowReduce (List.ofFn C)).length → Fin p,
        g = (1, ∏ l, yGen p s (TauCeti.pivotColumn (List.ofFn C) l) ^ (f l : ℕ)) := by
  rw [rrefTransversal_def]; rfl

/-- The identity element belongs to `rrefTransversal`. -/
theorem one_mem_rrefTransversal (p : ℕ) [Fact p.Prime] {t s : ℕ} (r : Fin t → ℕ)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    (1 : AbelianPProd p r s) ∈ rrefTransversal p r C :=
  (mem_rrefTransversal_iff p r C).mpr ⟨fun _ ↦ ⟨0, Nat.Prime.pos Fact.out⟩, by simp; rfl⟩

private theorem dotProduct_rowReduceMatrix_prod_yGen (p : ℕ) [Fact p.Prime] {t s : ℕ}
    (C : Matrix (Fin t) (Fin s) (ZMod p))
    (f : Fin (TauCeti.rowReduce (List.ofFn C)).length → Fin p)
    (l : Fin (TauCeti.rowReduce (List.ofFn C)).length) :
    TauCeti.rowReduceMatrix (List.ofFn C) l ⬝ᵥ
        (fun c ↦ ((∏ l', yGen p s (TauCeti.pivotColumn (List.ofFn C) l') ^ (f l' : ℕ)) c).toAdd) =
      (f l : ZMod p) := by
  have hcoord (c : Fin s) :
      ((∏ l', yGen p s (TauCeti.pivotColumn (List.ofFn C) l') ^ (f l' : ℕ)) c).toAdd =
        ∑ l', if TauCeti.pivotColumn (List.ofFn C) l' = c then (f l' : ZMod p) else 0 := by
    rw [Finset.prod_apply, toAdd_prod]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [Pi.pow_apply, yGen_apply]
    rcases eq_or_ne (TauCeti.pivotColumn (List.ofFn C) l') c with h | h
    · subst h; simp [← ofAdd_nsmul]
    · simp [h, h.symm]
  simp only [dotProduct, hcoord, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, TauCeti.rowReduceMatrix_pivotColumn]
  simp

/-- `rrefTransversal p r C` is a left transversal of `rrefSubgroupG3 p r C` in
`AbelianPProd p r s` (`Proj_Abelian.tex`, line 470). -/
theorem bijective_quotient_mk_rrefTransversal (p : ℕ) [Fact p.Prime] {t s : ℕ} (r : Fin t → ℕ)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    Function.Bijective
      (fun t : rrefTransversal p r C ↦ QuotientGroup.mk (s := rrefSubgroupG3 p r C) t.1) := by
  constructor
  · rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ hq
    obtain ⟨f₁, rfl⟩ := (mem_rrefTransversal_iff p r C).mp hg₁
    obtain ⟨f₂, rfl⟩ := (mem_rrefTransversal_iff p r C).mp hg₂
    rw [QuotientGroup.eq] at hq
    have hmem : (∏ l, yGen p s (TauCeti.pivotColumn (List.ofFn C) l) ^ (f₁ l : ℕ))⁻¹ *
        (∏ l, yGen p s (TauCeti.pivotColumn (List.ofFn C) l) ^ (f₂ l : ℕ)) ∈
        rrefKernelSubgroup p C := (mem_rrefSubgroupG3_iff p r C).mp hq
    have hrow := (TauCeti.mulVec_eq_zero_iff_rowReduceMatrix C _).mp
      ((mem_rrefKernelSubgroup_iff p C).mp hmem)
    have hf : f₁ = f₂ := funext fun l ↦ by
      have hl := hrow l
      have hsub : (fun c ↦ (((∏ l', yGen p s (TauCeti.pivotColumn (List.ofFn C) l') ^
            (f₁ l' : ℕ))⁻¹ *
          (∏ l', yGen p s (TauCeti.pivotColumn (List.ofFn C) l') ^ (f₂ l' : ℕ))) c).toAdd) =
          (fun c ↦ ((∏ l', yGen p s (TauCeti.pivotColumn (List.ofFn C) l') ^
            (f₂ l' : ℕ)) c).toAdd) -
          (fun c ↦ ((∏ l', yGen p s (TauCeti.pivotColumn (List.ofFn C) l') ^
            (f₁ l' : ℕ)) c).toAdd) := by
        ext c; simp [sub_eq_add_neg, add_comm]
      rw [hsub, dotProduct_sub, dotProduct_rowReduceMatrix_prod_yGen,
        dotProduct_rowReduceMatrix_prod_yGen, sub_eq_zero] at hl
      have hv := congrArg ZMod.val hl.symm
      rw [ZMod.val_natCast_of_lt (f₁ l).isLt, ZMod.val_natCast_of_lt (f₂ l).isLt] at hv
      exact Fin.ext hv
    subst hf; rfl
  · intro q
    induction q using QuotientGroup.induction_on with | H x =>
      rcases x with ⟨a, b⟩
      let f : Fin (TauCeti.rowReduce (List.ofFn C)).length → Fin p := fun l ↦
        ⟨(TauCeti.rowReduceMatrix (List.ofFn C) l ⬝ᵥ fun c ↦ (b c).toAdd).val, ZMod.val_lt _⟩
      let yT : G₂ p s := ∏ l, yGen p s (TauCeti.pivotColumn (List.ofFn C) l) ^ (f l : ℕ)
      refine ⟨⟨(1, yT), (mem_rrefTransversal_iff p r C).mpr ⟨f, rfl⟩⟩, QuotientGroup.eq.mpr ?_⟩
      rw [mem_rrefSubgroupG3_iff, Prod.snd_mul, Prod.snd_inv]
      refine (mem_rrefKernelSubgroup_iff p C).mpr
        ((TauCeti.mulVec_eq_zero_iff_rowReduceMatrix C _).mpr fun l ↦ ?_)
      have hsub : (fun c ↦ ((yT⁻¹ * b) c).toAdd) =
          (fun c ↦ (b c).toAdd) - (fun c ↦ (yT c).toAdd) := by
        ext c; simp [sub_eq_add_neg, add_comm]
      rw [hsub, dotProduct_sub, dotProduct_rowReduceMatrix_prod_yGen]
      change TauCeti.rowReduceMatrix (List.ofFn C) l ⬝ᵥ (fun c ↦ (b c).toAdd) -
        ((TauCeti.rowReduceMatrix (List.ofFn C) l ⬝ᵥ (fun c ↦ (b c).toAdd)).val : ZMod p) = 0
      rw [ZMod.natCast_zmod_val, sub_self]

end RREFConstruction

/-! ### 2. Mackey Lemma and Irreducibility of `Ind_{G₃}^G(1)` (§3.1) -/

section MackeyInduction

private theorem exists_witness_cocycle_ne_one_of_mem_rrefTransversal (p : ℕ) [Fact p.Prime]
    {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p))
    {z : AbelianPProd p r s} (hz : z ∈ rrefTransversal p r C) (hz1 : z ≠ 1) :
    ∃ g : rrefSubgroupG3 p r C, bilinearCocycleOfMatrix p hr C z g.1 ≠ 1 ∧
      bilinearCocycleOfMatrix p hr C g.1 z = 1 := by
  obtain ⟨f, rfl⟩ := (mem_rrefTransversal_iff p r C).mp hz
  have hne1 : (∏ l, yGen p s (TauCeti.pivotColumn (List.ofFn C) l) ^ (f l : ℕ)) ≠ 1 :=
    fun h ↦ hz1 (Prod.ext rfl h)
  have hq_ex : ∃ q : Fin (TauCeti.rowReduce (List.ofFn C)).length, (f q : ℕ) ≠ 0 := by
    by_contra! h0
    exact hne1 (Finset.prod_eq_one fun l _ ↦ by rw [h0 l, pow_zero])
  obtain ⟨q, hq0⟩ := hq_ex
  have hspan : TauCeti.rowReduceMatrix (List.ofFn C) q ∈
      Submodule.span (ZMod p) (Set.range C) := by
    have hset : Set.range C = {v | v ∈ List.ofFn C} := Set.ext fun v ↦ (List.mem_ofFn' C v).symm
    rw [hset, ← TauCeti.span_rowReduce (List.ofFn C)]
    exact Submodule.subset_span (List.mem_map.mpr
      ⟨(TauCeti.rowReduce (List.ofFn C)).get q, List.get_mem _ _,
        (TauCeti.rowReduceMatrix_apply (List.ofFn C) q).symm⟩)
  obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp hspan
  let a : G₁ p r := ∏ i : Fin t, xGen p r i ^ (m i).val
  let g : rrefSubgroupG3 p r C :=
    ⟨(a, 1), (mem_rrefSubgroupG3_iff p r C).mpr (Subgroup.one_mem _)⟩
  refine ⟨g, ?_, by simp [bilinearCocycleOfMatrix_def, g]⟩
  have ha_coord (i : Fin t) : castToZModP p (hr i) (a i).toAdd = m i := by
    dsimp only [a]
    rw [Finset.prod_apply, Finset.prod_eq_single i
      (fun i' _ hii' ↦ by simp [xGen_apply, hii'.symm])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp [xGen_apply, ← ofAdd_nsmul]
  have hexp : (∑ i : Fin t, ∑ j : Fin s,
      castToZModP p (hr i) (a i).toAdd * C i j *
        ((∏ l, yGen p s (TauCeti.pivotColumn (List.ofFn C) l) ^ (f l : ℕ)) j).toAdd) =
      (f q : ZMod p) := by
    simp_rw [ha_coord]
    calc
      ∑ i : Fin t, ∑ j : Fin s, m i * C i j *
          ((∏ l, yGen p s (TauCeti.pivotColumn (List.ofFn C) l) ^ (f l : ℕ)) j).toAdd
          = ∑ j : Fin s, (∑ i : Fin t, m i * C i j) *
              ((∏ l, yGen p s (TauCeti.pivotColumn (List.ofFn C) l) ^ (f l : ℕ)) j).toAdd := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul]
      _ = TauCeti.rowReduceMatrix (List.ofFn C) q ⬝ᵥ
            (fun j ↦ ((∏ l, yGen p s (TauCeti.pivotColumn (List.ofFn C) l) ^
              (f l : ℕ)) j).toAdd) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hmj := congrFun hm j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hmj
          rw [hmj]
      _ = (f q : ZMod p) := dotProduct_rowReduceMatrix_prod_yGen p C f q
  rw [bilinearCocycleOfMatrix_def, bilinearPairingOfMatrix_def]
  dsimp only [g]
  rw [hexp]
  simp only [ne_eq, zmodUnitHom_eq_one_iff, ofAdd_eq_one]
  intro hfz
  have hv := congrArg ZMod.val hfz
  rw [ZMod.val_natCast_of_lt (f q).isLt, ZMod.val_zero] at hv
  exact hq0 hv

/-- For every `z ∈ T \ {1}`, the conjugate projective representation `(trivRep G₃)^{(z)}` is not
linearly projectively equivalent to `trivRep G₃` (`Proj_Abelian.tex`, lines 475–493). -/
theorem not_isLinearlyProjectiveEquiv_conj_trivRep (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p))
    {z : AbelianPProd p r s} (hz : z ∈ rrefTransversal p r C) (hz1 : z ≠ 1) :
    ¬ IsLinearlyProjectiveEquiv (trivRep (rrefSubgroupG3 p r C))
      (conjProjectiveRep (bilinearCocycleOfMatrix p hr C)
        (trivRep (rrefSubgroupG3 p r C)) z) := by
  intro heq
  obtain ⟨e⟩ := isLinearlyProjectiveEquiv_iff.mp heq
  obtain ⟨g, hzg, hgz⟩ := exists_witness_cocycle_ne_one_of_mem_rrefTransversal p hr C hz hz1
  have hm := e.map_apply g 1
  have hconj : conjProjectiveRep (bilinearCocycleOfMatrix p hr C)
      (trivRep (rrefSubgroupG3 p r C)) z g (e 1) =
      (((bilinearCocycleOfMatrix p hr C z g.1)⁻¹ : ℂˣ) : ℂ) • e 1 := by
    rw [conjProjectiveRep_apply, conjProjectiveScalar_eq_mul_inv, trivRep_apply]
    have hcomm : z⁻¹ * (g.1 : AbelianPProd p r s) * z = g.1 := by
      rw [mul_comm z⁻¹ g.1, mul_assoc, inv_mul_cancel, mul_one]
    rw [hcomm, hgz, one_mul]
  rw [trivRep_apply, hconj] at hm
  have he1 : e 1 ≠ 0 := fun h0 ↦ one_ne_zero (e.injective (h0.trans e.map_zero.symm))
  have hscal : (((bilinearCocycleOfMatrix p hr C z g.1)⁻¹ : ℂˣ) : ℂ) = (1 : ℂ) := by
    have hsmul : (((bilinearCocycleOfMatrix p hr C z g.1)⁻¹ : ℂˣ) : ℂ) • e 1 = (1 : ℂ) • e 1 := by
      rw [one_smul]; exact hm.symm
    exact smul_left_injective ℂ he1 hsmul
  exact hzg (inv_injective (Units.ext hscal))

/-- **Lemma (`Proj_Abelian.tex`, line 476)**: for every `z ∈ T \ {1}`, `ρ^{(z)} ≠ ρ`. -/
theorem conj_trivRep_ne_of_mem_transversal (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p))
    {z : AbelianPProd p r s} (hz : z ∈ rrefTransversal p r C) (hz1 : z ≠ 1) :
    conjProjectiveRep (bilinearCocycleOfMatrix p hr C)
      (trivRep (rrefSubgroupG3 p r C)) z ≠ trivRep (rrefSubgroupG3 p r C) :=
  fun heq ↦ not_isLinearlyProjectiveEquiv_conj_trivRep p hr C hz hz1 (by rw [heq])

/-- Induced projective representation `Ind_{G₃}^G(trivRep G₃)` attached to `C`. -/
noncomputable def rrefIndRep (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    AbelianPProd p r s →
      ((AbelianPProd p r s ⧸ rrefSubgroupG3 p r C) →₀ ℂ) ≃ₗ[ℂ]
        ((AbelianPProd p r s ⧸ rrefSubgroupG3 p r C) →₀ ℂ) :=
  indProjectiveRep
    (transversalSection (rrefTransversal p r C) (bijective_quotient_mk_rrefTransversal p r C))
    (quotientGroup_mk_transversalSection (rrefTransversal p r C)
      (bijective_quotient_mk_rrefTransversal p r C))
    (bilinearCocycleOfMatrix p hr C) (trivRep (rrefSubgroupG3 p r C))

/-- Definitional unfolding of `rrefIndRep`. -/
theorem rrefIndRep_def (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    rrefIndRep p hr C =
      indProjectiveRep
        (transversalSection (rrefTransversal p r C) (bijective_quotient_mk_rrefTransversal p r C))
        (quotientGroup_mk_transversalSection (rrefTransversal p r C)
          (bijective_quotient_mk_rrefTransversal p r C))
        (bilinearCocycleOfMatrix p hr C) (trivRep (rrefSubgroupG3 p r C)) := by
  rfl

/-- `rrefIndRep p hr C` is a `bilinearCocycleOfMatrix p hr C`-projective representation. -/
theorem isProjectiveRep_rrefIndRep (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    IsProjectiveRep (rrefIndRep p hr C) (bilinearCocycleOfMatrix p hr C) := by
  rw [rrefIndRep_def]
  exact isProjectiveRep_indProjectiveRep _ (isProjectiveRep_trivRep_rrefSubgroupG3 p hr C)

/-- Irreducibility of `rrefIndRep p hr C` via Mackey's criterion (`Proj_Abelian.tex`,
lines 470–493). -/
theorem isIrreducibleProjectiveRep_rrefIndRep (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    IsIrreducibleProjectiveRep (rrefIndRep p hr C) := by
  have (i : Fin t) : NeZero (p ^ r i) := ⟨pow_ne_zero (r i) (Fact.out : p.Prime).ne_zero⟩
  rw [rrefIndRep_def]
  exact (mackey_irreducibility_criterion (rrefTransversal p r C)
    (one_mem_rrefTransversal p r C) (bijective_quotient_mk_rrefTransversal p r C)
    (isProjectiveRep_trivRep_rrefSubgroupG3 p hr C)
    (isIrreducibleProjectiveRep_trivRep (rrefSubgroupG3 p r C))).mpr
    fun z hz hz1 ↦ not_isLinearlyProjectiveEquiv_conj_trivRep p hr C hz hz1

/-- The dimension of `rrefIndRep p hr C` equals `p ^ C.rank`. -/
theorem finrank_rrefIndRep (p : ℕ) [Fact p.Prime] {t s : ℕ} (r : Fin t → ℕ)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    Module.finrank ℂ ((AbelianPProd p r s ⧸ rrefSubgroupG3 p r C) →₀ ℂ) = p ^ C.rank := by
  rw [finrank_indProjectiveRep, Module.finrank_self, mul_one, ← Subgroup.index_eq_card,
    index_rrefSubgroupG3]

/-- Explicit rescaled induced `α`-projective representation for an arbitrary bilinear `2`-cocycle
`α` on `AbelianPProd p r s`. -/
theorem exists_rescaled_rrefIndRep_of_isBilinearCocycle (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i)
    {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α]
    (hα : IsBilinearCocycle (G₁ p r) (G₂ p s) α) :
    let C := bilinearMatrixOfCocycle p hr hα
    ∃ c : AbelianPProd p r s → ℂˣ, c 1 = 1 ∧
      IsProjectiveRep (fun g ↦ (rrefIndRep p hr C g).trans (LinearEquiv.smulOfUnit (c g))) α ∧
      IsIrreducibleProjectiveRep
        (fun g ↦ (rrefIndRep p hr C g).trans (LinearEquiv.smulOfUnit (c g))) := by
  intro C
  have hβ := isProjectiveRep_rrefIndRep p hr C
  refine exists_isIrreducibleProjectiveRep_of_cohomologyClass_eq_comap (MonoidHom.id _)
    Function.surjective_id hβ (isIrreducibleProjectiveRep_rrefIndRep p hr C) ?_
  rw [(hβ.comp (MonoidHom.id _)).cohomologyClass_def]
  have hfac : (hβ.comp (MonoidHom.id _)).factorSet = IsFactorSet.toFactorSet
      (bilinearCocycleOfMatrix p hr C)
      (trivialMulDistribMulAction_smul (G := AbelianPProd p r s) (M := ℂˣ)) :=
    FactorSet.ext fun _ ↦ by
      simp [IsProjectiveRep.factorSet_apply, IsFactorSet.toFactorSet_apply]
  rw [hfac]
  exact cohomologyClass_eq_bilinearCocycleOfMatrix p hr hα

/-- Every bilinear `2`-cocycle `α` on `AbelianPProd p r s` admits a finite-dimensional
irreducible `α`-projective representation of dimension
`p ^ (bilinearMatrixOfCocycle p hr hα).rank` constructed from `rrefIndRep`. -/
theorem exists_irreducible_of_isBilinearCocycle (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i)
    {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α]
    (hα : IsBilinearCocycle (G₁ p r) (G₂ p s) α) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
      (ρ : AbelianPProd p r s → V ≃ₗ[ℂ] V),
      IsProjectiveRep ρ α ∧ IsIrreducibleProjectiveRep ρ ∧
        Module.finrank ℂ V = p ^ (bilinearMatrixOfCocycle p hr hα).rank := by
  have (i : Fin t) : NeZero (p ^ r i) := ⟨pow_ne_zero (r i) (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨c, -, hρ, hirr⟩ := exists_rescaled_rrefIndRep_of_isBilinearCocycle p hr hα
  exact ⟨(AbelianPProd p r s ⧸ rrefSubgroupG3 p r (bilinearMatrixOfCocycle p hr hα)) →₀ ℂ,
    inferInstance, inferInstance, inferInstance, _, hρ, hirr, finrank_rrefIndRep p r _⟩

end MackeyInduction

/-! ### 3. Example 3.3: Cases `(1)` and `(2)` -/

section Example1

private theorem zmodUnitHom_ofAdd_neg_eq_xi_zpow (p : ℕ) [NeZero p] (m : Fin p) :
    ((zmodUnitHom p (Multiplicative.ofAdd (-(m : ZMod p))) : ℂˣ) : ℂ) =
      (xi p : ℂ) ^ (-(m : ℤ)) := by
  have hmul : zmodUnitHom p (Multiplicative.ofAdd (-(m : ZMod p))) *
      zmodUnitHom p (Multiplicative.ofAdd (m : ZMod p)) = 1 := by
    rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
  have hinv : zmodUnitHom p (Multiplicative.ofAdd (-(m : ZMod p))) =
      (zmodUnitHom p (Multiplicative.ofAdd (m : ZMod p)))⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul
  rw [hinv, zmodUnitHom_apply, ZMod.val_natCast_of_lt m.isLt, ← zpow_natCast, ← zpow_neg]
  exact Units.val_zpow_eq_zpow_val _ _

private theorem fin_sub_one_eq_iff (p : ℕ) [NeZero p] (m n : Fin p) :
    (⟨((m : ZMod p) - 1).val, ZMod.val_lt _⟩ : Fin p) = n ↔
      (m : ZMod p) - (n : ZMod p) = 1 := by
  rw [Fin.ext_iff]; dsimp only
  constructor
  · intro h
    have hm1 : (m : ZMod p) - 1 = (n : ZMod p) := by
      have hcast : (((m : ZMod p) - 1).val : ZMod p) = (n : ZMod p) := by rw [h]
      simpa only [ZMod.natCast_zmod_val] using hcast
    linear_combination hm1
  · intro h
    have hm1 : (m : ZMod p) - 1 = (n : ZMod p) := by linear_combination h
    rw [hm1, ZMod.val_natCast_of_lt n.isLt]

private noncomputable def clockShiftEquiv (p : ℕ) [NeZero p] (m k : ZMod p) :
    (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ) where
  toFun v j := ((zmodUnitHom p (Multiplicative.ofAdd (-((j : ZMod p) * m))) : ℂˣ) : ℂ) *
    v ⟨((j : ZMod p) - k).val, ZMod.val_lt _⟩
  map_add' u v := funext fun j ↦ by simp [mul_add]
  map_smul' c v := funext fun j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  invFun v j := ((zmodUnitHom p (Multiplicative.ofAdd (((j : ZMod p) + k) * m)) : ℂˣ) : ℂ) *
    v ⟨((j : ZMod p) + k).val, ZMod.val_lt _⟩
  left_inv v := funext fun j ↦ by
    dsimp only
    let j' : Fin p := ⟨((j : ZMod p) + k).val, ZMod.val_lt _⟩
    have hj' : (j' : ZMod p) = (j : ZMod p) + k := ZMod.natCast_zmod_val _
    have hidx : (⟨((j' : ZMod p) - k).val, ZMod.val_lt _⟩ : Fin p) = j := by
      ext; dsimp only; rw [hj', add_sub_cancel_right, ZMod.val_natCast_of_lt j.isLt]
    change ((zmodUnitHom p (Multiplicative.ofAdd (((j : ZMod p) + k) * m)) : ℂˣ) : ℂ) *
        (((zmodUnitHom p (Multiplicative.ofAdd (-((j' : ZMod p) * m))) : ℂˣ) : ℂ) *
          v ⟨((j' : ZMod p) - k).val, ZMod.val_lt _⟩) = v j
    rw [hidx, ← mul_assoc, ← Units.val_mul, ← map_mul, ← ofAdd_add, hj',
      show ((j : ZMod p) + k) * m + -(((j : ZMod p) + k) * m) = 0 by ring]
    simp
  right_inv v := funext fun j ↦ by
    dsimp only
    let j' : Fin p := ⟨((j : ZMod p) - k).val, ZMod.val_lt _⟩
    have hj' : (j' : ZMod p) = (j : ZMod p) - k := ZMod.natCast_zmod_val _
    have hidx : (⟨((j' : ZMod p) + k).val, ZMod.val_lt _⟩ : Fin p) = j := by
      ext; dsimp only; rw [hj', sub_add_cancel, ZMod.val_natCast_of_lt j.isLt]
    change ((zmodUnitHom p (Multiplicative.ofAdd (-((j : ZMod p) * m))) : ℂˣ) : ℂ) *
        (((zmodUnitHom p (Multiplicative.ofAdd (((j' : ZMod p) + k) * m)) : ℂˣ) : ℂ) *
          v ⟨((j' : ZMod p) + k).val, ZMod.val_lt _⟩) = v j
    rw [hidx, ← mul_assoc, ← Units.val_mul, ← map_mul, ← ofAdd_add, hj',
      show -((j : ZMod p) * m) + ((j : ZMod p) - k + k) * m = 0 by ring]
    simp

private theorem clockShiftEquiv_apply (p : ℕ) [NeZero p] (m k : ZMod p) (v : Fin p → ℂ)
    (j : Fin p) :
    clockShiftEquiv p m k v j =
      ((zmodUnitHom p (Multiplicative.ofAdd (-((j : ZMod p) * m))) : ℂˣ) : ℂ) *
        v ⟨((j : ZMod p) - k).val, ZMod.val_lt _⟩ := by
  rfl

private theorem clockShiftEquiv_comp (p : ℕ) [NeZero p] (m m' k k' : ZMod p) (v : Fin p → ℂ) :
    clockShiftEquiv p m k (clockShiftEquiv p m' k' v) =
      ((zmodUnitHom p (Multiplicative.ofAdd (m' * k)) : ℂˣ) : ℂ) •
        clockShiftEquiv p (m + m') (k + k') v := by
  ext j
  simp only [clockShiftEquiv_apply, Pi.smul_apply, smul_eq_mul]
  let j' : Fin p := ⟨((j : ZMod p) - k).val, ZMod.val_lt _⟩
  have hj' : (j' : ZMod p) = (j : ZMod p) - k := ZMod.natCast_zmod_val _
  change ((zmodUnitHom p (Multiplicative.ofAdd (-((j : ZMod p) * m))) : ℂˣ) : ℂ) *
      (((zmodUnitHom p (Multiplicative.ofAdd (-((j' : ZMod p) * m'))) : ℂˣ) : ℂ) *
        v ⟨((j' : ZMod p) - k').val, ZMod.val_lt _⟩) = _
  rw [hj', sub_sub, ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← map_mul, ← ofAdd_add]
  conv_rhs => rw [← Units.val_mul, ← map_mul, ← ofAdd_add]
  congr 4; ring

private theorem pivotColumn_rank_one_zero_zero (p : ℕ) [Fact p.Prime]
    (C : Matrix (Fin 2) (Fin 2) (ZMod p)) (hrank : C.rank = 1) (hC00 : C 0 0 ≠ 0)
    (h : 0 < (TauCeti.rowReduce (List.ofFn C)).length) :
    TauCeti.pivotColumn (List.ofFn C) ⟨0, h⟩ = 0 := by
  have hk0 : (TauCeti.pivotColumn (List.ofFn C) ⟨0, h⟩ : ℕ) < 2 :=
    (TauCeti.pivotColumn (List.ofFn C) ⟨0, h⟩).isLt
  by_contra hne
  have hk1 : TauCeti.pivotColumn (List.ofFn C) ⟨0, h⟩ = 1 :=
    Fin.ext (by have := Fin.val_ne_of_ne hne; omega)
  have hzero : TauCeti.rowReduceMatrix (List.ofFn C) ⟨0, h⟩ 0 = 0 := by
    rw [TauCeti.rowReduceMatrix_apply]
    refine TauCeti.rowReduce_eq_zero_of_lt (List.ofFn C) (List.get_mem _ _) ?_
    change (0 : Fin 2) < TauCeti.pivotColumn (List.ofFn C) ⟨0, h⟩
    rw [hk1]; decide
  have hlen : (TauCeti.rowReduce (List.ofFn C)).length = 1 := by
    rw [TauCeti.length_rowReduce_ofFn, hrank]
  have hrow0 : C 0 ∈ Submodule.span (ZMod p)
      {v | v ∈ (TauCeti.rowReduce (List.ofFn C)).map Prod.snd} := by
    rw [TauCeti.span_rowReduce]
    exact Submodule.subset_span ((List.mem_ofFn' C _).mpr ⟨0, rfl⟩)
  have hvanish : ∀ v ∈ Submodule.span (ZMod p)
      {w | w ∈ (TauCeti.rowReduce (List.ofFn C)).map Prod.snd}, v 0 = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
      obtain ⟨l, rfl⟩ := List.mem_iff_get.mp hq
      have hl : l = ⟨0, h⟩ := Fin.ext (by omega)
      rw [hl, ← TauCeti.rowReduceMatrix_apply]; exact hzero
    | zero => rfl
    | add _ _ _ _ hx hy => simp [hx, hy]
    | smul c _ _ hx => simp [hx]
  exact hC00 (hvanish _ hrow0)

private theorem prod_fin_one_eq {α : Type*} [CommMonoid α] {n : ℕ} (hn : n = 1)
    (f : Fin n → α) : (∏ l : Fin n, f l) = f ⟨0, hn ▸ zero_lt_one⟩ := by
  have hl : (Finset.univ : Finset (Fin n)) = {⟨0, hn ▸ zero_lt_one⟩} := by
    ext l; simp [Fin.ext_iff, show (l : ℕ) = 0 by omega]
  rw [hl, Finset.prod_singleton]

private theorem rrefTransversal_of_rank_one_pivot_zero (p : ℕ) [Fact p.Prime] (r : Fin 2 → ℕ)
    (C : Matrix (Fin 2) (Fin 2) (ZMod p)) (hrank : C.rank = 1)
    (hk0 : ∀ h : 0 < (TauCeti.rowReduce (List.ofFn C)).length,
      TauCeti.pivotColumn (List.ofFn C) ⟨0, h⟩ = 0) :
    rrefTransversal p r C = {g | ∃ m : Fin p, g = (1, yGen p 2 0 ^ (m : ℕ))} := by
  have hlen : (TauCeti.rowReduce (List.ofFn C)).length = 1 := by
    rw [TauCeti.length_rowReduce_ofFn, hrank]
  ext g; rw [mem_rrefTransversal_iff]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨f ⟨0, hlen ▸ zero_lt_one⟩, Prod.ext rfl ?_⟩
    rw [prod_fin_one_eq hlen, hk0]
  · rintro ⟨m, rfl⟩
    refine ⟨fun _ ↦ m, Prod.ext rfl ?_⟩
    rw [prod_fin_one_eq hlen, hk0]

private noncomputable def example1ProjEquiv (p : ℕ) [Fact p.Prime] {r : Fin 2 → ℕ}
    (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hk0 : ∀ h : 0 < (TauCeti.rowReduce (List.ofFn C)).length,
      TauCeti.pivotColumn (List.ofFn C) ⟨0, h⟩ = 0)
    (hrank : C.rank = 1)
    (mCoord : G₁ p r →* Multiplicative (ZMod p)) (kCoord : G₂ p 2 →* Multiplicative (ZMod p))
    (hα : ∀ (a a' : G₁ p r) (b b' : G₂ p 2),
      bilinearCocycleOfMatrix p hr C (a, b) (a', b') =
        zmodUnitHom p (Multiplicative.ofAdd ((mCoord a').toAdd * (kCoord b).toAdd)))
    (hG3 : ∀ (b : G₂ p 2), b ∈ rrefKernelSubgroup p C ↔ (kCoord b).toAdd = 0)
    (hy1 : (kCoord (yGen p 2 0)).toAdd = 1) :
    ProjectiveLinearEquiv
      (fun g : AbelianPProd p r 2 ↦ clockShiftEquiv p (mCoord g.1).toAdd (kCoord g.2).toAdd)
      (rrefIndRep p hr C) := by
  have hlen : (TauCeti.rowReduce (List.ofFn C)).length = 1 := by
    rw [TauCeti.length_rowReduce_ofFn, hrank]
  have hk0' (l : Fin (TauCeti.rowReduce (List.ofFn C)).length) :
      TauCeti.pivotColumn (List.ofFn C) l = 0 := by
    have hl0 : l = ⟨0, hlen ▸ zero_lt_one⟩ := Fin.ext (by omega)
    rw [hl0]; exact hk0 _
  let gRep : Fin p → AbelianPProd p r 2 := fun n ↦ (1, yGen p 2 0 ^ (n : ℕ))
  have hgRep_mem (n : Fin p) : gRep n ∈ rrefTransversal p r C :=
    (mem_rrefTransversal_iff p r C).mpr
      ⟨fun _ ↦ n, Prod.ext rfl (by rw [prod_fin_one_eq hlen, hk0'])⟩
  have hbij := bijective_quotient_mk_rrefTransversal p r C
  let s := transversalSection (rrefTransversal p r C) hbij
  have hs_gRep (n : Fin p) : s (QuotientGroup.mk (gRep n)) = gRep n :=
    congrArg Subtype.val <| @hbij.1
      ⟨s (QuotientGroup.mk (gRep n)), mem_transversalSection _ hbij _⟩
      ⟨gRep n, hgRep_mem n⟩ (quotientGroup_mk_transversalSection _ hbij _)
  let qEquiv : Fin p ≃ (AbelianPProd p r 2 ⧸ rrefSubgroupG3 p r C) :=
    { toFun := fun n ↦ QuotientGroup.mk (gRep n)
      invFun := fun q ↦ ⟨((s q).2 0).toAdd.val, ZMod.val_lt _⟩
      left_inv := fun n ↦ by
        change ⟨((s (QuotientGroup.mk (gRep n))).2 0).toAdd.val, ZMod.val_lt _⟩ = n
        rw [hs_gRep]; ext; simp [gRep, yGen_apply, ← ofAdd_nsmul, ZMod.val_natCast_of_lt n.isLt]
      right_inv := fun q ↦ by
        obtain ⟨f, hfs⟩ := (mem_rrefTransversal_iff p r C).mp
          (mem_transversalSection (rrefTransversal p r C) hbij q)
        have hs_eq : s q = gRep (f ⟨0, hlen ▸ zero_lt_one⟩) := by
          dsimp only [s]; rw [hfs]; exact Prod.ext rfl (by rw [prod_fin_one_eq hlen, hk0'])
        have hidx : (⟨((s q).2 0).toAdd.val, ZMod.val_lt _⟩ : Fin p) =
            f ⟨0, hlen ▸ zero_lt_one⟩ := by
          ext; dsimp only; rw [hs_eq]
          simp [gRep, yGen_apply, ← ofAdd_nsmul, ZMod.val_natCast_of_lt (f _).isLt]
        change QuotientGroup.mk (gRep ⟨((s q).2 0).toAdd.val, ZMod.val_lt _⟩) = q
        rw [hidx, ← hs_eq]
        exact quotientGroup_mk_transversalSection _ hbij q }
  let e : (Fin p → ℂ) ≃ₗ[ℂ] ((AbelianPProd p r 2 ⧸ rrefSubgroupG3 p r C) →₀ ℂ) :=
    (LinearEquiv.funCongrLeft ℂ ℂ qEquiv.symm).trans
      (Finsupp.linearEquivFunOnFinite ℂ ℂ (AbelianPProd p r 2 ⧸ rrefSubgroupG3 p r C)).symm
  have he_apply (u : Fin p → ℂ) (m : Fin p) : e u (qEquiv m) = u m := by
    change u (qEquiv.symm (qEquiv m)) = u m
    rw [qEquiv.symm_apply_apply]
  refine ProjectiveLinearEquiv.ofBijective e.toLinearMap ?_ e.bijective
  rw [isProjectiveIntertwining_iff]
  intro ⟨a, b⟩ v
  refine Finsupp.ext fun q ↦ ?_
  obtain ⟨m, rfl⟩ := qEquiv.surjective q
  let m' : Fin p := ⟨((m : ZMod p) - (kCoord b).toAdd).val, ZMod.val_lt _⟩
  have hm' : (m' : ZMod p) = (m : ZMod p) - (kCoord b).toAdd := ZMod.natCast_zmod_val _
  have hsmul : ((a, b) : AbelianPProd p r 2)⁻¹ • qEquiv m = qEquiv m' := by
    change QuotientGroup.mk (s := rrefSubgroupG3 p r C) ((a, b)⁻¹ * gRep m) =
      QuotientGroup.mk (gRep m')
    rw [QuotientGroup.eq, mem_rrefSubgroupG3_iff, hG3]
    simp only [gRep, Prod.snd_mul, Prod.snd_inv, map_mul, map_inv, map_pow, toAdd_mul,
      toAdd_inv, toAdd_pow, hy1, nsmul_eq_mul, mul_one, hm']
    ring
  change e (clockShiftEquiv p (mCoord a).toAdd (kCoord b).toAdd v) (qEquiv m) =
    rrefIndRep p hr C (a, b) (e v) (qEquiv m)
  rw [he_apply, clockShiftEquiv_apply, rrefIndRep_def, indProjectiveRep_apply_eval,
    trivRep_apply, hsmul, he_apply, smul_eq_mul]
  congr 1
  rw [indProjectiveScalar_def, show ((a, b) : AbelianPProd p r 2) • qEquiv m' = qEquiv m from
    hsmul ▸ smul_inv_smul ((a, b) : AbelianPProd p r 2) (qEquiv m)]
  change _ = ((bilinearCocycleOfMatrix p hr C (a, b) (s (QuotientGroup.mk (gRep m'))) *
    (bilinearCocycleOfMatrix p hr C (s (QuotientGroup.mk (gRep m)))
      ((s (QuotientGroup.mk (gRep m)))⁻¹ * (a, b) *
        s (QuotientGroup.mk (gRep m'))))⁻¹ : ℂˣ) : ℂ)
  rw [hs_gRep m, hs_gRep m', hα a 1 b (gRep m').2,
    hα (gRep m).1 ((gRep m)⁻¹ * (a, b) * gRep m').1 (gRep m).2 _]
  simp only [gRep, Prod.fst_mul, Prod.fst_inv, inv_one, one_mul, mul_one, map_one, toAdd_one,
    zero_mul, ofAdd_zero, map_pow, toAdd_pow, hy1, nsmul_eq_mul, ← map_inv, ← ofAdd_neg,
    mul_comm (mCoord a).toAdd (m : ZMod p)]

/-- The `2 × 2` matrix `C₁ = !![1, 1; 0, 0]` for Example 3.3 `(1)` (`Proj_Abelian.tex`,
line 505). -/
def example1Matrix1 (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![1, 1; 0, 0]

/-- Definitional unfolding of `example1Matrix1`. -/
theorem example1Matrix1_def (p : ℕ) :
    example1Matrix1 p = !![(1 : ZMod p), 1; 0, 0] := by
  rfl

/-- Evaluation of `bilinearCocycleOfMatrix` for Example 3.3 `(1)` (`Proj_Abelian.tex`,
line 503). -/
theorem bilinearCocycleOfMatrix_example1Matrix1 (p : ℕ) [NeZero p] {r : Fin 2 → ℕ}
    (hr : ∀ i, 1 ≤ r i) (a a' : G₁ p r) (b b' : G₂ p 2) :
    bilinearCocycleOfMatrix p hr (example1Matrix1 p) (a, b) (a', b') =
      xi p ^ (castToZModP p (hr 0) (a' 0).toAdd * ((b 0).toAdd + (b 1).toAdd)).val := by
  simp [bilinearCocycleOfMatrix_apply, example1Matrix1_def, Fin.sum_univ_two, mul_add]

/-- The rank of `example1Matrix1 p` equals `1`. -/
theorem rank_example1Matrix1 (p : ℕ) [Fact p.Prime] : (example1Matrix1 p).rank = 1 := by
  rw [Matrix.rank_eq_finrank_span_row]
  have hspan : Submodule.span (ZMod p) (Set.range (example1Matrix1 p).row) =
      Submodule.span (ZMod p) {(example1Matrix1 p) 0} := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span rfl
      · have hz : (example1Matrix1 p).row 1 = 0 := by
          ext j; fin_cases j <;> simp [example1Matrix1_def]
        change (example1Matrix1 p).row 1 ∈ _
        rw [hz]; exact Submodule.zero_mem _
    · rintro _ rfl; exact Submodule.subset_span ⟨0, rfl⟩
  have hne : (example1Matrix1 p) 0 ≠ 0 := by
    intro h
    have h10 : (1 : ZMod p) = 0 := by simpa [example1Matrix1_def] using congrFun h 0
    exact one_ne_zero h10
  rw [hspan, finrank_span_singleton hne]

private theorem mem_rrefKernelSubgroup_example1Matrix1_iff (p : ℕ) [Fact p.Prime] (b : G₂ p 2) :
    b ∈ rrefKernelSubgroup p (example1Matrix1 p) ↔ (b 0).toAdd + (b 1).toAdd = 0 := by
  rw [mem_rrefKernelSubgroup_iff]
  constructor
  · intro h
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, example1Matrix1_def] using congrFun h 0
  · intro h
    ext i; fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, example1Matrix1_def] using h
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, example1Matrix1_def]

private theorem mem_closure_three_prod {G H : Type*} [Group G] [Group H]
    {g₁ g₂ : G} {h : H} {a : G} {b : H} (n₁ n₂ n₃ : ℕ)
    (ha : a = g₁ ^ n₁ * g₂ ^ n₂) (hb : b = h ^ n₃) :
    ((a, b) : G × H) ∈ Subgroup.closure {(g₁, (1 : H)), (g₂, (1 : H)), ((1 : G), h)} := by
  have heq : (a, b) = (g₁, (1 : H)) ^ n₁ * (g₂, (1 : H)) ^ n₂ * ((1 : G), h) ^ n₃ := by
    refine Prod.ext ?_ ?_
    · change a = g₁ ^ n₁ * g₂ ^ n₂ * (1 : G) ^ n₃
      rw [one_pow, mul_one]; exact ha
    · change b = (1 : H) ^ n₁ * (1 : H) ^ n₂ * h ^ n₃
      rw [one_pow, one_pow, one_mul, one_mul]; exact hb
  rw [heq]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _
    (Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inl rfl)) _)
    (Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inr (Or.inl rfl))) _))
    (Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inr (Or.inr rfl))) _)

/-- Radical `G₀ = ⟨x₁^p, x₂, y₁ y₂⁻¹⟩` for Example 3.3 `(1)` (`Proj_Abelian.tex`, line 507). -/
theorem skewPairingRadical_example1Matrix1 (p : ℕ) [Fact p.Prime] {r : Fin 2 → ℕ}
    (hr : ∀ i, 1 ≤ r i) :
    skewPairingRadical (bilinearCocycleOfMatrix p hr (example1Matrix1 p)) =
      Subgroup.closure
        {(xGen p r 0 ^ p, (1 : G₂ p 2)), (xGen p r 1, (1 : G₂ p 2)),
          ((1 : G₁ p r), yGen p 2 0 * (yGen p 2 1)⁻¹)} := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · rintro ⟨a, b⟩ hab
    rw [mem_skewPairingRadical_bilinearCocycleOfMatrix_iff] at hab
    have hm0 : castToZModP p (hr 0) (a 0).toAdd = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        example1Matrix1_def] using congrFun hab (Sum.inr 0)
    have hk : (b 0).toAdd + (b 1).toAdd = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        example1Matrix1_def] using congrFun hab (Sum.inl 0)
    have hval : ((a 0).toAdd.val : ZMod p) = 0 := by
      rwa [← ZMod.natCast_zmod_val (a 0).toAdd, castToZModP_natCast] at hm0
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (a 0).toAdd.val p).mp hval
    have ha0 : a 0 = ((xGen p r 0 ^ p) ^ q) 0 := by
      apply Multiplicative.toAdd.injective
      simp only [Pi.pow_apply, xGen_apply, ↓reduceIte, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul,
        mul_one]
      have : ((q * p : ℕ) : ZMod (p ^ r 0)) = (a 0).toAdd := by
        rw [mul_comm, ← hq, ZMod.natCast_zmod_val]
      push_cast at this ⊢; linear_combination -this
    have hb_eq : b = (yGen p 2 0 * (yGen p 2 1)⁻¹) ^ (b 0).toAdd.val := by
      ext j; fin_cases j
      · simp [yGen_apply, ← ofAdd_nsmul]
      · have hk1 : (b 1).toAdd = -(b 0).toAdd := eq_neg_of_add_eq_zero_right hk
        apply Multiplicative.toAdd.injective; simp [yGen_apply, ← ofAdd_nsmul, hk1]
    refine mem_closure_three_prod q (a 1).toAdd.val (b 0).toAdd.val (funext fun i ↦ ?_) hb_eq
    simp only [Pi.mul_apply, Pi.pow_apply]
    fin_cases i
    · simpa using ha0
    · apply Multiplicative.toAdd.injective; simp [xGen_apply, ← ofAdd_nsmul]
  · rintro g (rfl | rfl | rfl)
    · rw [SetLike.mem_coe, mem_skewPairingRadical_bilinearCocycleOfMatrix_iff]
      have hker : coordHom p hr (xGen p r 0 ^ p, (1 : G₂ p 2)) = 1 := by
        apply Multiplicative.toAdd.injective
        ext x; rcases x with i | j
        · simp only [coordHom_apply, toAdd_ofAdd, Sum.elim_inl, Pi.pow_apply, xGen_apply,
            toAdd_one, Pi.zero_apply]
          split_ifs
          · simp [← ofAdd_nsmul]
          · simp
        · simp
      rw [hker, toAdd_one, Matrix.mulVec_zero]
    · rw [SetLike.mem_coe, mem_skewPairingRadical_bilinearCocycleOfMatrix_iff]
      ext x
      rcases x with i | j
      · fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          example1Matrix1_def]
    · rw [SetLike.mem_coe, mem_skewPairingRadical_bilinearCocycleOfMatrix_iff]
      ext x
      rcases x with i | j
      · fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          example1Matrix1_def]
      · fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- `G₃ = ⟨x₁, x₂, y₁ y₂⁻¹⟩` for Example 3.3 `(1)` (`Proj_Abelian.tex`, line 509). -/
theorem rrefSubgroupG3_example1Matrix1 (p : ℕ) [Fact p.Prime] (r : Fin 2 → ℕ) :
    rrefSubgroupG3 p r (example1Matrix1 p) =
      Subgroup.closure
        {(xGen p r 0, (1 : G₂ p 2)), (xGen p r 1, (1 : G₂ p 2)),
          ((1 : G₁ p r), yGen p 2 0 * (yGen p 2 1)⁻¹)} := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · rintro ⟨a, b⟩ hab
    have hk := (mem_rrefKernelSubgroup_example1Matrix1_iff p b).mp
      ((mem_rrefSubgroupG3_iff p r _).mp hab)
    have hb_eq : b = (yGen p 2 0 * (yGen p 2 1)⁻¹) ^ (b 0).toAdd.val := by
      ext j; fin_cases j
      · simp [yGen_apply, ← ofAdd_nsmul]
      · have hk1 : (b 1).toAdd = -(b 0).toAdd := eq_neg_of_add_eq_zero_right hk
        apply Multiplicative.toAdd.injective; simp [yGen_apply, ← ofAdd_nsmul, hk1]
    refine mem_closure_three_prod (a 0).toAdd.val (a 1).toAdd.val (b 0).toAdd.val
      (funext fun i ↦ ?_) hb_eq
    simp only [Pi.mul_apply, Pi.pow_apply]
    fin_cases i <;> exact Multiplicative.toAdd.injective (by simp [xGen_apply, ← ofAdd_nsmul])
  · rintro g (rfl | rfl | rfl)
    · rw [SetLike.mem_coe, mem_rrefSubgroupG3_iff]; exact Subgroup.one_mem _
    · rw [SetLike.mem_coe, mem_rrefSubgroupG3_iff]; exact Subgroup.one_mem _
    · rw [SetLike.mem_coe, mem_rrefSubgroupG3_iff, mem_rrefKernelSubgroup_example1Matrix1_iff]
      simp

/-- Transversal `T = {y₁^m | 0 ≤ m < p}` for Example 3.3 `(1)` (`Proj_Abelian.tex`, line 509). -/
theorem rrefTransversal_example1Matrix1 (p : ℕ) [Fact p.Prime] (r : Fin 2 → ℕ) :
    rrefTransversal p r (example1Matrix1 p) = {g | ∃ m : Fin p, g = (1, yGen p 2 0 ^ (m : ℕ))} :=
  rrefTransversal_of_rank_one_pivot_zero p r (example1Matrix1 p) (rank_example1Matrix1 p)
    (pivotColumn_rank_one_zero_zero p (example1Matrix1 p) (rank_example1Matrix1 p)
      (by simp [example1Matrix1_def]))

/-- Explicit `p × p` representation `τ` for Example 3.3 `(1)` (`Proj_Abelian.tex`,
lines 509–517). -/
noncomputable def example1Rep1 (p : ℕ) [NeZero p] {r : Fin 2 → ℕ} (hr : ∀ i, 1 ≤ r i) :
    AbelianPProd p r 2 → (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ) :=
  fun ⟨a, b⟩ ↦ clockShiftEquiv p (castToZModP p (hr 0) (a 0).toAdd) ((b 0).toAdd + (b 1).toAdd)

/-- Definitional unfolding of `example1Rep1`. -/
theorem example1Rep1_def (p : ℕ) [NeZero p] {r : Fin 2 → ℕ} (hr : ∀ i, 1 ≤ r i)
    (g : AbelianPProd p r 2) (v : Fin p → ℂ) :
    example1Rep1 p hr g v = fun j : Fin p ↦
      ((zmodUnitHom p (Multiplicative.ofAdd
        (-((j : ZMod p) * castToZModP p (hr 0) (g.1 0).toAdd))) : ℂˣ) : ℂ) *
        v ⟨((j : ZMod p) - ((g.2 0).toAdd + (g.2 1).toAdd)).val, ZMod.val_lt _⟩ := by
  rfl

/-- Evaluation of `example1Rep1` on `(a, b)` and `v : Fin p → ℂ`. -/
@[simp] theorem example1Rep1_apply (p : ℕ) [NeZero p] {r : Fin 2 → ℕ} (hr : ∀ i, 1 ≤ r i)
    (a : G₁ p r) (b : G₂ p 2) (v : Fin p → ℂ) (j : Fin p) :
    example1Rep1 p hr (a, b) v j =
      ((zmodUnitHom p (Multiplicative.ofAdd
        (-((j : ZMod p) * castToZModP p (hr 0) (a 0).toAdd))) : ℂˣ) : ℂ) *
        v ⟨((j : ZMod p) - ((b 0).toAdd + (b 1).toAdd)).val, ZMod.val_lt _⟩ := by
  rfl

/-- Generator action `τ(x₁)` for Example 3.3 `(1)`: diagonal matrix with `(m, m)` entry
`ξ^{-m}` (`0 ≤ m < p`, i.e., `ξ^{-(m'-1)}` for `1 ≤ m' ≤ p`). -/
theorem example1Rep1_x1_single (p : ℕ) [NeZero p] {r : Fin 2 → ℕ} (hr : ∀ i, 1 ≤ r i)
    (m n : Fin p) :
    example1Rep1 p hr (xGen p r 0, 1) (Pi.single n 1) m =
      if m = n then (xi p : ℂ) ^ (-(m : ℤ)) else 0 := by
  rw [example1Rep1_apply]
  simp only [xGen_apply, ↓reduceIte, toAdd_ofAdd, map_one, mul_one, Pi.one_apply, toAdd_one,
    add_zero, sub_zero, ZMod.val_natCast_of_lt m.isLt, Fin.eta, Pi.single_apply,
    zmodUnitHom_ofAdd_neg_eq_xi_zpow]
  split_ifs <;> simp

/-- Generator action `τ(x₂) = I_p` for Example 3.3 `(1)`. -/
theorem example1Rep1_x2 (p : ℕ) [NeZero p] {r : Fin 2 → ℕ} (hr : ∀ i, 1 ≤ r i) :
    example1Rep1 p hr (xGen p r 1, 1) = 1 := by
  ext v j
  rw [example1Rep1_apply]
  simp [xGen_apply, ZMod.val_natCast_of_lt j.isLt]

/-- Generator action `τ(yᵢ)` (`i ∈ {0, 1}`) for Example 3.3 `(1)`: `(m, n)` entry is `1` if
`m - n ≡ 1 (mod p)` and `0` otherwise. -/
theorem example1Rep1_y_single (p : ℕ) [NeZero p] {r : Fin 2 → ℕ} (hr : ∀ i, 1 ≤ r i)
    (i : Fin 2) (m n : Fin p) :
    example1Rep1 p hr (1, yGen p 2 i) (Pi.single n 1) m =
      if (m : ZMod p) - (n : ZMod p) = 1 then 1 else 0 := by
  rw [example1Rep1_apply]
  have hk : (yGen p 2 i 0).toAdd + (yGen p 2 i 1).toAdd = 1 := by
    fin_cases i <;> simp [yGen_apply]
  simp only [Pi.one_apply, toAdd_one, map_zero, mul_zero, neg_zero, ofAdd_zero, map_one,
    Units.val_one, one_mul, hk, Pi.single_apply, fin_sub_one_eq_iff]

/-- `example1Rep1` is a projective representation for
`bilinearCocycleOfMatrix p hr (example1Matrix1 p)`. -/
theorem isProjectiveRep_example1Rep1 (p : ℕ) [NeZero p] {r : Fin 2 → ℕ} (hr : ∀ i, 1 ≤ r i) :
    IsProjectiveRep (example1Rep1 p hr) (bilinearCocycleOfMatrix p hr (example1Matrix1 p)) := by
  refine IsProjectiveRep.of_map_one_mul_apply ?_ ?_
  · ext v j; change example1Rep1 p hr (1, 1) v j = v j; simp [ZMod.val_natCast_of_lt j.isLt]
  · rintro ⟨a, b⟩ ⟨a', b'⟩ v
    have hcomp := clockShiftEquiv_comp p (castToZModP p (hr 0) (a 0).toAdd)
      (castToZModP p (hr 0) (a' 0).toAdd) ((b 0).toAdd + (b 1).toAdd)
      ((b' 0).toAdd + (b' 1).toAdd) v
    change clockShiftEquiv p (castToZModP p (hr 0) (a 0).toAdd) ((b 0).toAdd + (b 1).toAdd)
        (clockShiftEquiv p (castToZModP p (hr 0) (a' 0).toAdd)
          ((b' 0).toAdd + (b' 1).toAdd) v) = _
    rw [hcomp]
    congr 1
    · rw [bilinearCocycleOfMatrix_example1Matrix1, zmodUnitHom_apply]
    · simp only [example1Rep1, Pi.mul_apply, toAdd_mul, map_add]
      rw [add_add_add_comm]

/-- The representation space of `example1Rep1` has complex dimension `p`. -/
theorem finrank_example1Rep1 (p : ℕ) : Module.finrank ℂ (Fin p → ℂ) = p := by
  simp

/-- `example1Rep1` is linearly projectively equivalent to `Ind_{G₃}^G(1)` for
`example1Matrix1 p`. -/
theorem isLinearlyProjectiveEquiv_example1Rep1_rrefIndRep (p : ℕ) [Fact p.Prime] {r : Fin 2 → ℕ}
    (hr : ∀ i, 1 ≤ r i) :
    IsLinearlyProjectiveEquiv (example1Rep1 p hr)
      (rrefIndRep p hr (example1Matrix1 p)) := by
  let mCoord : G₁ p r →* Multiplicative (ZMod p) :=
    { toFun := fun a ↦ Multiplicative.ofAdd (castToZModP p (hr 0) (a 0).toAdd)
      map_one' := by simp
      map_mul' := fun a₁ a₂ ↦ by simp [Pi.mul_apply, toAdd_mul, ← ofAdd_add] }
  let kCoord : G₂ p 2 →* Multiplicative (ZMod p) :=
    { toFun := fun b ↦ Multiplicative.ofAdd ((b 0).toAdd + (b 1).toAdd)
      map_one' := by simp
      map_mul' := fun b₁ b₂ ↦ by
        simp only [Pi.mul_apply, toAdd_mul, ← ofAdd_add]; congr 1; ring }
  refine isLinearlyProjectiveEquiv_iff.mpr ⟨example1ProjEquiv p hr (example1Matrix1 p)
    (pivotColumn_rank_one_zero_zero p (example1Matrix1 p) (rank_example1Matrix1 p)
      (by simp [example1Matrix1_def]))
    (rank_example1Matrix1 p) mCoord kCoord ?_ ?_ ?_⟩
  · intro a a' b b'
    rw [bilinearCocycleOfMatrix_example1Matrix1, zmodUnitHom_apply]
    rfl
  · intro b
    simp [mem_rrefKernelSubgroup_example1Matrix1_iff, kCoord]
  · simp [kCoord, yGen_apply]

/-- `example1Rep1` is an irreducible projective representation of `AbelianPProd p r 2`. -/
theorem isIrreducibleProjectiveRep_example1Rep1 (p : ℕ) [Fact p.Prime] {r : Fin 2 → ℕ}
    (hr : ∀ i, 1 ≤ r i) :
    IsIrreducibleProjectiveRep (example1Rep1 p hr) :=
  (isLinearlyProjectiveEquiv_example1Rep1_rrefIndRep p hr).isIrreducibleProjectiveRep_iff.mpr
    (isIrreducibleProjectiveRep_rrefIndRep p hr (example1Matrix1 p))

/-- The `2 × 2` matrix `C₂ = !![1, 0; 1, 0]` for Example 3.3 `(2)` (`Proj_Abelian.tex`,
line 525). -/
def example1Matrix2 (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![1, 0; 1, 0]

/-- Definitional unfolding of `example1Matrix2`. -/
theorem example1Matrix2_def (p : ℕ) :
    example1Matrix2 p = !![(1 : ZMod p), 0; 1, 0] := by
  rfl

/-- Evaluation of `bilinearCocycleOfMatrix` for Example 3.3 `(2)` (`Proj_Abelian.tex`,
line 523). -/
theorem bilinearCocycleOfMatrix_example1Matrix2 (p : ℕ) [NeZero p] {r : Fin 2 → ℕ}
    (hr : ∀ i, 1 ≤ r i) (a a' : G₁ p r) (b b' : G₂ p 2) :
    bilinearCocycleOfMatrix p hr (example1Matrix2 p) (a, b) (a', b') =
      xi p ^ ((castToZModP p (hr 0) (a' 0).toAdd +
        castToZModP p (hr 1) (a' 1).toAdd) * (b 0).toAdd).val := by
  simp [bilinearCocycleOfMatrix_apply, example1Matrix2_def, Fin.sum_univ_two, add_mul]

/-- The rank of `example1Matrix2 p` equals `1`. -/
theorem rank_example1Matrix2 (p : ℕ) [Fact p.Prime] : (example1Matrix2 p).rank = 1 := by
  rw [← Matrix.rank_transpose]
  have ht : (example1Matrix2 p)ᵀ = example1Matrix1 p := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [ht, rank_example1Matrix1]

private theorem mem_rrefKernelSubgroup_example1Matrix2_iff (p : ℕ) [Fact p.Prime] (b : G₂ p 2) :
    b ∈ rrefKernelSubgroup p (example1Matrix2 p) ↔ (b 0).toAdd = 0 := by
  rw [mem_rrefKernelSubgroup_iff]
  constructor
  · intro h
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, example1Matrix2_def] using congrFun h 0
  · intro h
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, example1Matrix2_def, h]

/-- Radical `G₀ = ⟨x₁^p, x₂^p, x₁ x₂⁻¹, y₂⟩` for Example 3.3 `(2)` (`Proj_Abelian.tex`,
line 527). -/
theorem skewPairingRadical_example1Matrix2 (p : ℕ) [Fact p.Prime] {r : Fin 2 → ℕ}
    (hr : ∀ i, 1 ≤ r i) :
    skewPairingRadical (bilinearCocycleOfMatrix p hr (example1Matrix2 p)) =
      Subgroup.closure
        {(xGen p r 0 ^ p, (1 : G₂ p 2)), (xGen p r 1 ^ p, (1 : G₂ p 2)),
          (xGen p r 0 * (xGen p r 1)⁻¹, (1 : G₂ p 2)), ((1 : G₁ p r), yGen p 2 1)} := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · rintro ⟨a, b⟩ hab
    rw [mem_skewPairingRadical_bilinearCocycleOfMatrix_iff] at hab
    have hm : castToZModP p (hr 0) (a 0).toAdd + castToZModP p (hr 1) (a 1).toAdd = 0 := by
      have h := congrFun hab (Sum.inr 0)
      simp only [coordHom_apply, toAdd_ofAdd, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, skewBlockMatrix_inr_inl, skewBlockMatrix_inr_inr, Sum.elim_inl,
        Sum.elim_inr, zero_mul, add_zero, Pi.zero_apply, example1Matrix2_def,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
      linear_combination -h
    have hk0 : (b 0).toAdd = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        example1Matrix2_def] using congrFun hab (Sum.inl 0)
    let n₀ : ℕ := (a 0).toAdd.val
    let a' : G₁ p r := a * (xGen p r 0 * (xGen p r 1)⁻¹) ^ (-(n₀ : ℤ))
    have ha'1_mod : castToZModP p (hr 1) (a' 1).toAdd = 0 := by
      have h1 : (a' 1).toAdd = (a 1).toAdd + (n₀ : ZMod (p ^ r 1)) := by
        simp [a', xGen_apply, show (1 : Fin 2) ≠ 0 by decide]
      rw [h1, map_add, castToZModP_natCast]
      have hn0 : (n₀ : ZMod p) = castToZModP p (hr 0) (a 0).toAdd := by
        dsimp [n₀]; rw [← castToZModP_natCast p (hr 0), ZMod.natCast_zmod_val]
      rw [hn0, add_comm]; exact hm
    have hval1 : ((a' 1).toAdd.val : ZMod p) = 0 := by
      rwa [← ZMod.natCast_zmod_val (a' 1).toAdd, castToZModP_natCast] at ha'1_mod
    obtain ⟨q₁, hq₁⟩ := (ZMod.natCast_eq_zero_iff (a' 1).toAdd.val p).mp hval1
    have ha1 : a 1 = ((xGen p r 1 ^ p) ^ q₁ * (xGen p r 0 * (xGen p r 1)⁻¹) ^ (n₀ : ℤ)) 1 := by
      have ha'1 : a' 1 = ((xGen p r 1 ^ p) ^ q₁) 1 := by
        apply Multiplicative.toAdd.injective
        simp only [Pi.pow_apply, xGen_apply, ↓reduceIte, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul,
          mul_one]
        have : ((p * q₁ : ℕ) : ZMod (p ^ r 1)) = (a' 1).toAdd := by
          rw [← hq₁, ZMod.natCast_zmod_val]
        push_cast at this ⊢; linear_combination -this
      have hm_eq : a 1 = a' 1 * ((xGen p r 0 * (xGen p r 1)⁻¹) ^ (n₀ : ℤ)) 1 := by
        simp [a', mul_assoc]
      rw [hm_eq, ha'1]; simp
    have hb_eq : b = yGen p 2 1 ^ (b 1).toAdd.val := by
      ext j; fin_cases j
      · apply Multiplicative.toAdd.injective; simp [yGen_apply, hk0]
      · apply Multiplicative.toAdd.injective; simp [yGen_apply, ← ofAdd_nsmul]
    have hdecomp : (a, b) = (xGen p r 1 ^ p, (1 : G₂ p 2)) ^ q₁ *
        (xGen p r 0 * (xGen p r 1)⁻¹, (1 : G₂ p 2)) ^ (n₀ : ℤ) *
        ((1 : G₁ p r), yGen p 2 1) ^ (b 1).toAdd.val := by
      refine Prod.ext (funext fun i ↦ ?_) ?_
      · simp only [Prod.fst_mul, Prod.pow_fst, Pi.mul_apply, one_pow]
        fin_cases i
        · apply Multiplicative.toAdd.injective
          simp [Pi.pow_apply, xGen_apply, ← ofAdd_zsmul, n₀]
        · simpa using ha1
      · change b = (1 : G₂ p 2) ^ q₁ * (1 : G₂ p 2) ^ (n₀ : ℤ) * yGen p 2 1 ^ (b 1).toAdd.val
        rw [one_pow, one_zpow, one_mul, one_mul]; exact hb_eq
    rw [hdecomp]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inr (Or.inl rfl))) _)
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (Or.inr (Or.inr (Or.inl rfl)))) _))
      (Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inr (Or.inr (Or.inr rfl)))) _)
  · have hker (k : Fin 2) :
        coordHom p hr (xGen p r k ^ p, (1 : G₂ p 2)) = 1 := by
      apply Multiplicative.toAdd.injective
      ext x; rcases x with i | j
      · simp only [coordHom_apply, toAdd_ofAdd, Sum.elim_inl, Pi.pow_apply, xGen_apply,
          toAdd_one, Pi.zero_apply]
        split_ifs
        · simp [← ofAdd_nsmul]
        · simp
      · simp
    rintro g (rfl | rfl | rfl | rfl)
    · rw [SetLike.mem_coe, mem_skewPairingRadical_bilinearCocycleOfMatrix_iff, hker 0, toAdd_one,
        Matrix.mulVec_zero]
    · rw [SetLike.mem_coe, mem_skewPairingRadical_bilinearCocycleOfMatrix_iff, hker 1, toAdd_one,
        Matrix.mulVec_zero]
    · rw [SetLike.mem_coe, mem_skewPairingRadical_bilinearCocycleOfMatrix_iff]
      ext x
      rcases x with i | j
      · fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          example1Matrix2_def]
    · rw [SetLike.mem_coe, mem_skewPairingRadical_bilinearCocycleOfMatrix_iff]
      ext x
      rcases x with i | j
      · fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          example1Matrix2_def]
      · fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- `G₃ = ⟨x₁, x₂, y₂⟩` for Example 3.3 `(2)` (`Proj_Abelian.tex`, line 529). -/
theorem rrefSubgroupG3_example1Matrix2 (p : ℕ) [Fact p.Prime] (r : Fin 2 → ℕ) :
    rrefSubgroupG3 p r (example1Matrix2 p) =
      Subgroup.closure
        {(xGen p r 0, (1 : G₂ p 2)), (xGen p r 1, (1 : G₂ p 2)), ((1 : G₁ p r), yGen p 2 1)} := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · rintro ⟨a, b⟩ hab
    have hk := (mem_rrefKernelSubgroup_example1Matrix2_iff p b).mp
      ((mem_rrefSubgroupG3_iff p r _).mp hab)
    have hb_eq : b = yGen p 2 1 ^ (b 1).toAdd.val := by
      ext j; fin_cases j
      · apply Multiplicative.toAdd.injective; simp [yGen_apply, hk]
      · apply Multiplicative.toAdd.injective; simp [yGen_apply, ← ofAdd_nsmul]
    refine mem_closure_three_prod (a 0).toAdd.val (a 1).toAdd.val (b 1).toAdd.val
      (funext fun i ↦ ?_) hb_eq
    simp only [Pi.mul_apply, Pi.pow_apply]
    fin_cases i <;> exact Multiplicative.toAdd.injective (by simp [xGen_apply, ← ofAdd_nsmul])
  · rintro g (rfl | rfl | rfl)
    · rw [SetLike.mem_coe, mem_rrefSubgroupG3_iff]; exact Subgroup.one_mem _
    · rw [SetLike.mem_coe, mem_rrefSubgroupG3_iff]; exact Subgroup.one_mem _
    · rw [SetLike.mem_coe, mem_rrefSubgroupG3_iff, mem_rrefKernelSubgroup_example1Matrix2_iff]
      simp

/-- Transversal `T = {y₁^m | 0 ≤ m < p}` for Example 3.3 `(2)` (`Proj_Abelian.tex`, line 529). -/
theorem rrefTransversal_example1Matrix2 (p : ℕ) [Fact p.Prime] (r : Fin 2 → ℕ) :
    rrefTransversal p r (example1Matrix2 p) = {g | ∃ m : Fin p, g = (1, yGen p 2 0 ^ (m : ℕ))} :=
  rrefTransversal_of_rank_one_pivot_zero p r (example1Matrix2 p) (rank_example1Matrix2 p)
    (pivotColumn_rank_one_zero_zero p (example1Matrix2 p) (rank_example1Matrix2 p)
      (by simp [example1Matrix2_def]))

/-- Explicit `p × p` representation `τ` for Example 3.3 `(2)` (`Proj_Abelian.tex`,
lines 529–537). -/
noncomputable def example1Rep2 (p : ℕ) [NeZero p] {r : Fin 2 → ℕ} (hr : ∀ i, 1 ≤ r i) :
    AbelianPProd p r 2 → (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ) :=
  fun ⟨a, b⟩ ↦
    clockShiftEquiv p (castToZModP p (hr 0) (a 0).toAdd + castToZModP p (hr 1) (a 1).toAdd)
      (b 0).toAdd

/-- Definitional unfolding of `example1Rep2`. -/
theorem example1Rep2_def (p : ℕ) [NeZero p] {r : Fin 2 → ℕ} (hr : ∀ i, 1 ≤ r i)
    (g : AbelianPProd p r 2) (v : Fin p → ℂ) :
    example1Rep2 p hr g v = fun j : Fin p ↦
      ((zmodUnitHom p (Multiplicative.ofAdd
        (-((j : ZMod p) *
          (castToZModP p (hr 0) (g.1 0).toAdd + castToZModP p (hr 1) (g.1 1).toAdd)))) :
        ℂˣ) : ℂ) *
        v ⟨((j : ZMod p) - (g.2 0).toAdd).val, ZMod.val_lt _⟩ := by
  rfl

/-- Evaluation of `example1Rep2` on `(a, b)` and `v : Fin p → ℂ`. -/
@[simp] theorem example1Rep2_apply (p : ℕ) [NeZero p] {r : Fin 2 → ℕ} (hr : ∀ i, 1 ≤ r i)
    (a : G₁ p r) (b : G₂ p 2) (v : Fin p → ℂ) (j : Fin p) :
    example1Rep2 p hr (a, b) v j =
      ((zmodUnitHom p (Multiplicative.ofAdd
        (-((j : ZMod p) *
          (castToZModP p (hr 0) (a 0).toAdd + castToZModP p (hr 1) (a 1).toAdd)))) : ℂˣ) : ℂ) *
        v ⟨((j : ZMod p) - (b 0).toAdd).val, ZMod.val_lt _⟩ := by
  rfl

/-- Generator action `τ(xᵢ)` (`i ∈ {0, 1}`) for Example 3.3 `(2)`: diagonal matrix with
`(m, m)` entry `ξ^{-m}` (`0 ≤ m < p`, i.e., `ξ^{-(m'-1)}` for `1 ≤ m' ≤ p`). -/
theorem example1Rep2_x_single (p : ℕ) [NeZero p] {r : Fin 2 → ℕ} (hr : ∀ i, 1 ≤ r i)
    (i : Fin 2) (m n : Fin p) :
    example1Rep2 p hr (xGen p r i, 1) (Pi.single n 1) m =
      if m = n then (xi p : ℂ) ^ (-(m : ℤ)) else 0 := by
  rw [example1Rep2_apply]
  have hm : castToZModP p (hr 0) (xGen p r i 0).toAdd +
      castToZModP p (hr 1) (xGen p r i 1).toAdd = 1 := by
    fin_cases i <;> simp [xGen_apply]
  simp only [hm, mul_one, Pi.one_apply, toAdd_one, sub_zero, ZMod.val_natCast_of_lt m.isLt,
    Fin.eta, Pi.single_apply, zmodUnitHom_ofAdd_neg_eq_xi_zpow]
  split_ifs <;> simp

/-- Generator action `τ(y₂) = I_p` for Example 3.3 `(2)`. -/
theorem example1Rep2_y2 (p : ℕ) [NeZero p] {r : Fin 2 → ℕ} (hr : ∀ i, 1 ≤ r i) :
    example1Rep2 p hr (1, yGen p 2 1) = 1 := by
  ext v j
  rw [example1Rep2_apply]
  simp [yGen_apply, ZMod.val_natCast_of_lt j.isLt]

/-- Generator action `τ(y₁)` for Example 3.3 `(2)`: `(m, n)` entry is `1` if `m - n ≡ 1 (mod p)`
and `0` otherwise. -/
theorem example1Rep2_y1_single (p : ℕ) [NeZero p] {r : Fin 2 → ℕ} (hr : ∀ i, 1 ≤ r i)
    (m n : Fin p) :
    example1Rep2 p hr (1, yGen p 2 0) (Pi.single n 1) m =
      if (m : ZMod p) - (n : ZMod p) = 1 then 1 else 0 := by
  rw [example1Rep2_apply]
  simp only [Pi.one_apply, toAdd_one, map_zero, add_zero, mul_zero, neg_zero, ofAdd_zero, map_one,
    Units.val_one, one_mul, yGen_apply, ↓reduceIte, toAdd_ofAdd, Pi.single_apply,
    fin_sub_one_eq_iff]

/-- `example1Rep2` is a projective representation for
`bilinearCocycleOfMatrix p hr (example1Matrix2 p)`. -/
theorem isProjectiveRep_example1Rep2 (p : ℕ) [NeZero p] {r : Fin 2 → ℕ} (hr : ∀ i, 1 ≤ r i) :
    IsProjectiveRep (example1Rep2 p hr) (bilinearCocycleOfMatrix p hr (example1Matrix2 p)) := by
  refine IsProjectiveRep.of_map_one_mul_apply ?_ ?_
  · ext v j; change example1Rep2 p hr (1, 1) v j = v j; simp [ZMod.val_natCast_of_lt j.isLt]
  · rintro ⟨a, b⟩ ⟨a', b'⟩ v
    have hcomp := clockShiftEquiv_comp p
      (castToZModP p (hr 0) (a 0).toAdd + castToZModP p (hr 1) (a 1).toAdd)
      (castToZModP p (hr 0) (a' 0).toAdd + castToZModP p (hr 1) (a' 1).toAdd)
      (b 0).toAdd (b' 0).toAdd v
    change clockShiftEquiv p
        (castToZModP p (hr 0) (a 0).toAdd + castToZModP p (hr 1) (a 1).toAdd) (b 0).toAdd
        (clockShiftEquiv p
          (castToZModP p (hr 0) (a' 0).toAdd + castToZModP p (hr 1) (a' 1).toAdd)
          (b' 0).toAdd v) = _
    rw [hcomp]
    congr 1
    · rw [bilinearCocycleOfMatrix_example1Matrix2, zmodUnitHom_apply]
    · simp only [example1Rep2, Pi.mul_apply, toAdd_mul, map_add]
      rw [add_add_add_comm]

/-- The representation space of `example1Rep2` has complex dimension `p`. -/
theorem finrank_example1Rep2 (p : ℕ) : Module.finrank ℂ (Fin p → ℂ) = p := by
  simp

/-- `example1Rep2` is linearly projectively equivalent to `Ind_{G₃}^G(1)` for
`example1Matrix2 p`. -/
theorem isLinearlyProjectiveEquiv_example1Rep2_rrefIndRep (p : ℕ) [Fact p.Prime] {r : Fin 2 → ℕ}
    (hr : ∀ i, 1 ≤ r i) :
    IsLinearlyProjectiveEquiv (example1Rep2 p hr)
      (rrefIndRep p hr (example1Matrix2 p)) := by
  let mCoord : G₁ p r →* Multiplicative (ZMod p) :=
    { toFun := fun a ↦ Multiplicative.ofAdd
        (castToZModP p (hr 0) (a 0).toAdd + castToZModP p (hr 1) (a 1).toAdd)
      map_one' := by simp
      map_mul' := fun a₁ a₂ ↦ by
        simp only [Pi.mul_apply, toAdd_mul, map_add, ← ofAdd_add]; congr 1; ring }
  let kCoord : G₂ p 2 →* Multiplicative (ZMod p) :=
    { toFun := fun b ↦ Multiplicative.ofAdd (b 0).toAdd
      map_one' := by simp
      map_mul' := fun b₁ b₂ ↦ by simp [Pi.mul_apply] }
  refine isLinearlyProjectiveEquiv_iff.mpr ⟨example1ProjEquiv p hr (example1Matrix2 p)
    (pivotColumn_rank_one_zero_zero p (example1Matrix2 p) (rank_example1Matrix2 p)
      (by simp [example1Matrix2_def]))
    (rank_example1Matrix2 p) mCoord kCoord ?_ ?_ ?_⟩
  · intro a a' b b'
    rw [bilinearCocycleOfMatrix_example1Matrix2, zmodUnitHom_apply]
    rfl
  · intro b
    simp [mem_rrefKernelSubgroup_example1Matrix2_iff, kCoord]
  · simp [kCoord, yGen_apply]

/-- `example1Rep2` is an irreducible projective representation of `AbelianPProd p r 2`. -/
theorem isIrreducibleProjectiveRep_example1Rep2 (p : ℕ) [Fact p.Prime] {r : Fin 2 → ℕ}
    (hr : ∀ i, 1 ≤ r i) :
    IsIrreducibleProjectiveRep (example1Rep2 p hr) :=
  (isLinearlyProjectiveEquiv_example1Rep2_rrefIndRep p hr).isIrreducibleProjectiveRep_iff.mpr
    (isIrreducibleProjectiveRep_rrefIndRep p hr (example1Matrix2 p))

end Example1

end Papers.arxiv_2311_11049
