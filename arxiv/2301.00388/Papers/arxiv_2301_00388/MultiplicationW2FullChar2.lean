module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Dolores Martín Barquero,
   Cándido Martín González, "Conservative algebras of $2$-dimensional algebras, V",
   arXiv:2301.00388, https://arxiv.org/abs/2301.00388v1, DOI:
   https://doi.org/10.33048/semi.2025.22.039. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00388/README.md.
-/

public import PaperLib.Algebra.NonAssociative.MultiplicationAlgebra
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2301_00388.KantorAlgebras
public import Papers.arxiv_2301_00388.MultiplicationW2Full
public import TauCeti.RingTheory.Jacobson.NonUnital

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2.3 (Case B): Multiplication Algebra of $W(2)$ in Characteristic $2$

Formalization of Subsection 2.3, Theorem `\label{norbacne}` Case (B) ($2R = 0$,
$\mathrm{char}(\mathbb{F}) = 2$) of *Conservative algebras of $2$-dimensional algebras, V*
(`arXiv:2301.00388v1`, lines 1447–1510) by Ivan Kaygorodov, Dolores Martín Barquero, and Cándido
Martín González, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_00388.w2FullChar2Ideal`: ideal $I = R(e_5 + e_8) \oplus R(e_6 + e_7)$.
- `Papers.arxiv_2301_00388.w2FullChar2QuotHom`, `w2FullChar2QuotEquivW2`: quotient
  $W(2)_R / I \simeq W_2(R)$.
- `Papers.arxiv_2301_00388.w2FullChar2IdealAnn`,
  `Papers.arxiv_2301_00388.w2FullChar2Ideal_no_ideal_compl`: $4$-dimensional annihilator and
  non-complementability of $I$.
- `Papers.arxiv_2301_00388.w2FullChar2MulQuotAlgHom`, `w2Full_char2_structure`: repaired
  quotient $\mathcal{M}_1(W(2)) \to M_6(\mathbb{F}) \times M_2(\mathbb{F})$ with square-zero
  $12$-dimensional trace/Jacobson radical kernel.
-/

public section

namespace Papers.arxiv_2301_00388

open NonAssocAlgebra

private theorem w2_ext6 {R : Type*} [CommRing R] {x y : W2 R}
    (h0 : x.toFun 0 = y.toFun 0) (h1 : x.toFun 1 = y.toFun 1) (h2 : x.toFun 2 = y.toFun 2)
    (h3 : x.toFun 3 = y.toFun 3) (h4 : x.toFun 4 = y.toFun 4) (h5 : x.toFun 5 = y.toFun 5) :
    x = y := by ext k; fin_cases k <;> assumption

private theorem w2FullChar2_mul_ext {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    (-1 : R) = 1 ∧ (3 : R) = 1 ∧ (-3 : R) = 1 :=
  ⟨by linear_combination -h2, by linear_combination h2, by linear_combination -2 * h2⟩

section CharTwo

variable {R : Type*} [CommRing R]

variable (R) in
/-- In characteristic $2$, the $2$-dimensional ideal $I = R(e_5 + e_8) \oplus R(e_6 + e_7)$
of $W(2)_R$. -/
noncomputable def w2FullChar2Ideal : Submodule R (W2Full R) :=
  Submodule.span R {w2FullBasis R 4 + w2FullBasis R 7, w2FullBasis R 5 + w2FullBasis R 6}

variable (R) in
theorem w2FullChar2Ideal_def :
    w2FullChar2Ideal R =
      Submodule.span R {w2FullBasis R 4 + w2FullBasis R 7, w2FullBasis R 5 + w2FullBasis R 6} :=
  (rfl)

theorem mem_w2FullChar2Ideal_iff (x : W2Full R) :
    x ∈ w2FullChar2Ideal R ↔
      x.toFun 0 = 0 ∧ x.toFun 1 = 0 ∧ x.toFun 2 = 0 ∧ x.toFun 3 = 0 ∧
        x.toFun 4 = x.toFun 7 ∧ x.toFun 5 = x.toFun 6 := by
  rw [w2FullChar2Ideal, Submodule.mem_span_pair]; constructor
  · rintro ⟨a, b, rfl⟩; simp
  · rintro ⟨h0, h1, h2, h3, h47, h56⟩; refine ⟨x.toFun 4, x.toFun 5, ?_⟩
    ext k; fin_cases k <;> simp [h0, h1, h2, h3, h47, h56]

/-- When $2R = 0$, `w2FullChar2Ideal R` lies in the left annihilator of $W(2)_R$. -/
theorem w2FullChar2Ideal_subset_leftAnn (h2 : (2 : R) = 0) {x : W2Full R}
    (hx : x ∈ w2FullChar2Ideal R) (y : W2Full R) : x * y = 0 := by
  obtain ⟨h0, h1, h2c, _, h47, h56⟩ := (mem_w2FullChar2Ideal_iff x).mp hx
  have h3 : (3 : R) = 1 := by linear_combination h2
  have hneg : ∀ a : R, -a = a := fun a ↦ by linear_combination -a * h2
  have hadd : ∀ a : R, a + a = 0 := fun a ↦ by linear_combination a * h2
  apply w2Full_ext8 <;>
    simp only [W2Full.mul_toFun_zero, W2Full.mul_toFun_one, W2Full.mul_toFun_two,
      W2Full.mul_toFun_three, W2Full.mul_toFun_four, W2Full.mul_toFun_five,
      W2Full.mul_toFun_six, W2Full.mul_toFun_seven, W2Full.zero_toFun,
      h0, h1, h2c, h47, h56, h2, h3, hneg, sub_eq_add_neg, zero_mul, mul_zero, one_mul,
      add_zero, zero_add, hadd]

/-- When `R` is nontrivial, `w2FullChar2Ideal R` is not contained in the right annihilator of
$W(2)_R$. -/
theorem w2FullChar2Ideal_not_subset_rightAnn [Nontrivial R] :
    ¬ (∀ x ∈ w2FullChar2Ideal R, ∀ y : W2Full R, y * x = 0) := fun h ↦ by
  have h4 := congrArg (fun z : W2Full R ↦ z.toFun 4)
    (h _ (Submodule.subset_span (Or.inl rfl)) (w2FullBasis R 0))
  simp at h4

/-- When $2R = 0$, `w2FullChar2Ideal R` is a two-sided ideal of $W(2)_R$. -/
theorem w2FullChar2Ideal_isTwoSidedIdeal (h2 : (2 : R) = 0) :
    IsTwoSidedIdealSubmodule R (w2FullChar2Ideal R) := by
  have hneg : ∀ a : R, -a = a := fun a ↦ by linear_combination -a * h2
  have h3 : (3 : R) = 1 := by linear_combination h2
  refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
  · obtain ⟨h0, h1, h2c, h3c, h47, h56⟩ := (mem_w2FullChar2Ideal_iff x).mp hx
    rw [mem_w2FullChar2Ideal_iff]
    refine ⟨by simp [h0, h1, h2c], by simp [h0, h1], by simp [h0, h2c, h3c], by simp [h2c, h3c],
      ?_, ?_⟩ <;>
      simp only [W2Full.mul_toFun_four, W2Full.mul_toFun_five, W2Full.mul_toFun_six,
        W2Full.mul_toFun_seven, h47, h56, h2, hneg, zero_mul, add_zero, sub_eq_add_neg]
  · rw [w2FullChar2Ideal_subset_leftAnn h2 hx a]; exact Submodule.zero_mem _

/-- When $2R = 0$, the canonical surjective algebra homomorphism $W(2)_R \to W_2(R)$ with kernel
`w2FullChar2Ideal R`. -/
def w2FullChar2QuotHom (h2 : (2 : R) = 0) : W2Full R →ₙₐ[R] W2 R where
  toFun x := ⟨fun i ↦
    if i = 0 then x.toFun 0 else if i = 1 then x.toFun 1
    else if i = 2 then x.toFun 2 else if i = 3 then x.toFun 3
    else if i = 4 then x.toFun 4 + x.toFun 7 else x.toFun 5 + x.toFun 6⟩
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_mul' x y := by
    have h3 : (3 : R) = 1 := by linear_combination h2
    have hneg : ∀ a : R, -a = a := fun a ↦ by linear_combination -a * h2
    apply w2_ext6 <;>
      simp only [W2Full.mul_toFun_zero, W2Full.mul_toFun_one, W2Full.mul_toFun_two,
        W2Full.mul_toFun_three, W2Full.mul_toFun_four, W2Full.mul_toFun_five,
        W2Full.mul_toFun_six, W2Full.mul_toFun_seven, W2.mul_toFun_zero, W2.mul_toFun_one,
        W2.mul_toFun_two, W2.mul_toFun_three, W2.mul_toFun_four, W2.mul_toFun_five, h3, h2, hneg,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, sub_eq_add_neg] <;>
      ring

@[simp]
theorem w2FullChar2QuotHom_apply (h2 : (2 : R) = 0) (x : W2Full R) (i : Fin 6) :
    (w2FullChar2QuotHom h2 x).toFun i =
      if i = 0 then x.toFun 0 else if i = 1 then x.toFun 1
      else if i = 2 then x.toFun 2 else if i = 3 then x.toFun 3
      else if i = 4 then x.toFun 4 + x.toFun 7 else x.toFun 5 + x.toFun 6 :=
  (rfl)

@[simp]
theorem w2FullChar2QuotHom_w2ToW2Full (h2 : (2 : R) = 0) (y : W2 R) :
    w2FullChar2QuotHom h2 (w2ToW2Full R y) = y := by
  rw [← (w2Basis R).sum_repr y, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, map_smul, w2ToW2Full_basis]
  congr 1; fin_cases i <;> ext k <;> fin_cases k <;> simp

theorem w2FullChar2QuotHom_surjective (h2 : (2 : R) = 0) :
    Function.Surjective (w2FullChar2QuotHom h2) :=
  fun y ↦ ⟨w2ToW2Full R y, w2FullChar2QuotHom_w2ToW2Full h2 y⟩

@[simp]
theorem w2FullChar2QuotHom_eq_zero_iff (h2 : (2 : R) = 0) (x : W2Full R) :
    w2FullChar2QuotHom h2 x = 0 ↔ x ∈ w2FullChar2Ideal R := by
  rw [mem_w2FullChar2Ideal_iff]; constructor
  · intro h
    have h0 : x.toFun 0 = 0 := by simpa using congrArg (fun y : W2 R ↦ y.toFun 0) h
    have h1 : x.toFun 1 = 0 := by simpa using congrArg (fun y : W2 R ↦ y.toFun 1) h
    have h2' : x.toFun 2 = 0 := by simpa using congrArg (fun y : W2 R ↦ y.toFun 2) h
    have h3 : x.toFun 3 = 0 := by simpa using congrArg (fun y : W2 R ↦ y.toFun 3) h
    have h4 : x.toFun 4 + x.toFun 7 = 0 := by simpa using congrArg (fun y : W2 R ↦ y.toFun 4) h
    have h5 : x.toFun 5 + x.toFun 6 = 0 := by simpa using congrArg (fun y : W2 R ↦ y.toFun 5) h
    exact ⟨h0, h1, h2', h3, by linear_combination h4 - x.toFun 7 * h2,
      by linear_combination h5 - x.toFun 6 * h2⟩
  · rintro ⟨h0, h1, h2c, h3, h47, h56⟩; apply w2_ext6 <;>
      simp only [Fin.isValue, w2FullChar2QuotHom_apply, Fin.reduceEq, ↓reduceIte, W2.zero_toFun]
    · exact h0
    · exact h1
    · exact h2c
    · exact h3
    · rw [← h47]; linear_combination x.toFun 4 * h2
    · rw [← h56]; linear_combination x.toFun 5 * h2

private def w2FullChar2QuotLin (h2 : (2 : R) = 0) : W2Full R →ₗ[R] W2 R where
  toFun := w2FullChar2QuotHom h2; map_add' := map_add _; map_smul' := map_smul _

/-- When $2R = 0$, the induced quotient linear equivalence
$W(2)_R / I \simeq_R W_2(R)$ intertwining multiplication on cosets. -/
noncomputable def w2FullChar2QuotEquivW2 (h2 : (2 : R) = 0) :
    (W2Full R ⧸ w2FullChar2Ideal R) ≃ₗ[R] W2 R :=
  (Submodule.quotEquivOfEq _ _ (by ext x; exact (w2FullChar2QuotHom_eq_zero_iff h2 x).symm)).trans
    ((w2FullChar2QuotLin h2).quotKerEquivOfSurjective (w2FullChar2QuotHom_surjective h2))

@[simp]
theorem w2FullChar2QuotEquivW2_mk (h2 : (2 : R) = 0) (x : W2Full R) :
    w2FullChar2QuotEquivW2 h2 (Submodule.Quotient.mk x) = w2FullChar2QuotHom h2 x := by
  rw [w2FullChar2QuotEquivW2, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _

theorem w2FullChar2QuotEquivW2_mk_mul (h2 : (2 : R) = 0) (x y : W2Full R) :
    w2FullChar2QuotEquivW2 h2 (Submodule.Quotient.mk (x * y)) =
      w2FullChar2QuotEquivW2 h2 (Submodule.Quotient.mk x) *
        w2FullChar2QuotEquivW2 h2 (Submodule.Quotient.mk y) := by simp [map_mul]

variable (R) in
/-- Adapted basis $\{e_1, \dots, e_6, e_5 + e_8, e_6 + e_7\}$ of $W(2)_R$ aligning the last two
basis vectors with `w2FullChar2Ideal R`. -/
noncomputable def w2FullChar2Basis : Module.Basis (Fin 8) R (W2Full R) :=
  (w2FullBasis R).map
    { toFun := fun a ↦ ⟨fun i ↦
        if i = 0 then a.toFun 0 else if i = 1 then a.toFun 1
        else if i = 2 then a.toFun 2 else if i = 3 then a.toFun 3
        else if i = 4 then a.toFun 4 + a.toFun 6 else if i = 5 then a.toFun 5 + a.toFun 7
        else if i = 6 then a.toFun 7 else a.toFun 6⟩
      invFun := fun b ↦ ⟨fun i ↦
        if i = 0 then b.toFun 0 else if i = 1 then b.toFun 1
        else if i = 2 then b.toFun 2 else if i = 3 then b.toFun 3
        else if i = 4 then b.toFun 4 - b.toFun 7 else if i = 5 then b.toFun 5 - b.toFun 6
        else if i = 6 then b.toFun 7 else b.toFun 6⟩
      left_inv := fun a ↦ by ext k; fin_cases k <;> simp
      right_inv := fun b ↦ by ext k; fin_cases k <;> simp
      map_add' := fun _ _ ↦ by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> simp <;> ring }

theorem w2FullChar2Basis_apply (i : Fin 8) :
    w2FullChar2Basis R i =
      if i = 0 then w2FullBasis R 0 else if i = 1 then w2FullBasis R 1
      else if i = 2 then w2FullBasis R 2 else if i = 3 then w2FullBasis R 3
      else if i = 4 then w2FullBasis R 4 else if i = 5 then w2FullBasis R 5
      else if i = 6 then w2FullBasis R 4 + w2FullBasis R 7
      else w2FullBasis R 5 + w2FullBasis R 6 := by
  fin_cases i <;> apply w2Full_ext8 <;> simp [w2FullChar2Basis]

private theorem w2FullChar2Ideal_eq_span_u67 :
    w2FullChar2Ideal R = Submodule.span R {w2FullChar2Basis R 6, w2FullChar2Basis R 7} := by
  simp [w2FullChar2Ideal, w2FullChar2Basis_apply]

/-- When $2R = 0$, $L_{e_1} = \mathrm{id}_{W(2)_R}$. -/
theorem w2Full_char2_mulLeft_e0_eq_one (h2 : (2 : R) = 0) :
    LinearMap.mulLeft R (w2FullBasis R 0) = 1 := by
  apply (w2FullBasis R).ext; intro m
  obtain ⟨hn1, h3, hn3⟩ := w2FullChar2_mul_ext h2
  rw [LinearMap.mulLeft_apply, one_apply_eq_self]
  fin_cases m <;> apply w2Full_ext8 <;> simp [hn1, h3]

/-- When $2R = 0$, $\mathrm{id}_{W(2)_R} \in \mathcal{M}(W(2)_R)$. -/
theorem w2Full_char2_one_mem_mulAlg (h2 : (2 : R) = 0) :
    (1 : Module.End R (W2Full R)) ∈ mulAlg R (W2Full R) :=
  w2Full_char2_mulLeft_e0_eq_one h2 ▸ mulLeft_mem_mulAlg _

private theorem w2Full_char2_L_eq (h2 : (2 : R) = 0) :
    let u := w2FullChar2Basis R; let F := basisEndUnit u
    LinearMap.mulLeft R (w2FullBasis R 1) = F 0 1 + F 3 2 + F 5 4 + F 7 6 ∧
    LinearMap.mulLeft R (w2FullBasis R 2) = F 1 0 + F 2 3 + F 4 5 + F 6 7 ∧
    LinearMap.mulLeft R (w2FullBasis R 4) = F 1 1 + F 2 2 + F 5 5 + F 7 7 := by
  intro u F
  obtain ⟨hn1, h3, hn3⟩ := w2FullChar2_mul_ext h2
  have hn2 : (-2 : R) = 0 := by linear_combination -h2
  have hnegV : ∀ z : W2Full R, -z = z := fun z ↦ by rw [← neg_one_smul R z, hn1, one_smul]
  refine ⟨?_, ?_, ?_⟩ <;> refine u.ext fun m ↦ ?_
  all_goals
    dsimp only [u, F]
    simp only [LinearMap.add_apply, basisEndUnit_apply, LinearMap.mulLeft_apply]
    fin_cases m <;>
      (simp only [w2FullChar2Basis_apply]; norm_num;
       simp only [mul_add, w2Full_e_mul_e, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h2, hn1,
         h3, hnegV, zero_smul, one_smul, neg_zero, add_zero])

private theorem w2Full_char2_R1_eq (h2 : (2 : R) = 0) :
    let u := w2FullChar2Basis R; let F := basisEndUnit u
    LinearMap.mulRight R (w2FullBasis R 0) = F 0 0 + F 1 1 ∧
    LinearMap.mulRight R (w2FullBasis R 1) = F 0 1 + F 2 0 + F 4 1 + F 5 0 ∧
    LinearMap.mulRight R (w2FullBasis R 3) = F 0 3 + F 1 2 ∧
    LinearMap.mulRight R (w2FullBasis R 4) = F 0 4 + F 2 5 + F 5 5 := by
  intro u F
  obtain ⟨hn1, h3, _⟩ := w2FullChar2_mul_ext h2
  have hnegV : ∀ z : W2Full R, -z = z := fun z ↦ by rw [← neg_one_smul R z, hn1, one_smul]
  have h2z : ∀ z : W2Full R, (2 : ℤ) • z = 0 := fun z ↦ by
    rw [← Int.cast_smul_eq_zsmul R 2 z, Int.cast_ofNat, h2, zero_smul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine u.ext fun m ↦ ?_
  all_goals
    dsimp only [u, F]
    simp only [LinearMap.add_apply, basisEndUnit_apply, LinearMap.mulRight_apply]
    fin_cases m <;>
      (simp only [w2FullChar2Basis_apply]; norm_num;
       simp only [add_mul, w2Full_e_mul_e, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h2, hn1,
         h3, hnegV, zero_smul, one_smul, neg_zero, add_zero])
    all_goals (abel_nf; simp [h2z])

private theorem w2Full_char2_R2_eq (h2 : (2 : R) = 0) :
    let u := w2FullChar2Basis R; let F := basisEndUnit u
    LinearMap.mulRight R (w2FullBasis R 5) = F 0 5 + F 1 4 + F 4 5 ∧
    LinearMap.mulRight R (w2FullBasis R 6) = F 0 5 + F 0 7 + F 1 4 + F 1 6 + F 4 5 + F 4 7 ∧
    LinearMap.mulRight R (w2FullBasis R 7) = F 0 4 + F 0 6 + F 2 5 + F 2 7 + F 5 5 + F 5 7 := by
  intro u F
  obtain ⟨hn1, _, _⟩ := w2FullChar2_mul_ext h2
  have hnegV : ∀ z : W2Full R, -z = z := fun z ↦ by rw [← neg_one_smul R z, hn1, one_smul]
  have h2z : ∀ z : W2Full R, (2 : ℤ) • z = 0 := fun z ↦ by
    rw [← Int.cast_smul_eq_zsmul R 2 z, Int.cast_ofNat, h2, zero_smul]
  refine ⟨?_, ?_, ?_⟩ <;> refine u.ext fun m ↦ ?_
  all_goals
    dsimp only [u, F]
    simp only [LinearMap.add_apply, basisEndUnit_apply, LinearMap.mulRight_apply]
    fin_cases m <;>
      (simp only [w2FullChar2Basis_apply]; norm_num;
       simp only [add_mul, w2Full_e_mul_e, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h2,
         hnegV, zero_smul, neg_zero, add_zero])
    all_goals (abel_nf; simp [h2z])

private theorem w2Full_char2_stab62_le_mulAlg (h2 : (2 : R) = 0) :
    (stab62Subalg (w2FullChar2Basis R)).toSubmodule ≤ (mulAlg R (W2Full R)).toSubmodule := by
  let u := w2FullChar2Basis R; let F := basisEndUnit u; let M := mulAlg R (W2Full R)
  let L := fun i : Fin 8 ↦ LinearMap.mulLeft R (w2FullBasis R i)
  let Rm := fun i : Fin 8 ↦ LinearMap.mulRight R (w2FullBasis R i)
  obtain ⟨hL1, hL2, hL4⟩ := w2Full_char2_L_eq h2
  obtain ⟨hR0, hR1, hR3, hR4⟩ := w2Full_char2_R1_eq h2
  obtain ⟨hR5, hR6, hR7⟩ := w2Full_char2_R2_eq h2
  have h2v : ∀ a : W2Full R, a + a = 0 := fun a ↦ by
    rw [← two_smul R a, h2, zero_smul]
  have memMul : ∀ {A B : Module.End R (W2Full R)}, A ∈ M → B ∈ M → ∀ {i j : Fin 8},
      (∀ m : Fin 8, A (B (u m)) = F i j (u m)) → F i j ∈ M := fun {_ _} hA hB {_ _} h ↦
    (u.ext fun m ↦ (mul_apply_eq_comp _ _ (u m)).trans (h m)).symm ▸ mul_mem hA hB
  have memF : ∀ {i k j : Fin 8}, F k j ∈ M → F i k ∈ M → F i j ∈ M := fun {i k j} h1 h2 ↦
    (by dsimp only [F]; rw [basisEndUnit_mul]; simp : F k j * F i k = F i j) ▸
      mul_mem h1 h2
  have hF11 : F 1 1 ∈ M := memMul (mulRight_mem_mulAlg (w2FullBasis R 0))
    (mulLeft_mem_mulAlg (w2FullBasis R 4)) fun m ↦ by
      dsimp only [F, u]; rw [hL4, hR0]; fin_cases m <;> simp
  have hF00 : F 0 0 ∈ M := (by dsimp only [Rm, F]; rw [hR0]; abel : Rm 0 - F 1 1 = F 0 0) ▸
    sub_mem (mulRight_mem_mulAlg _) hF11
  have hF01 : F 0 1 ∈ M := memMul (mulLeft_mem_mulAlg (w2FullBasis R 1)) hF00 fun m ↦ by
    dsimp only [F, u]; rw [hL1]; fin_cases m <;> simp
  have hF10 : F 1 0 ∈ M := memMul hF00 (mulLeft_mem_mulAlg (w2FullBasis R 2)) fun m ↦ by
    dsimp only [F, u]; rw [hL2]; fin_cases m <;> simp
  have hF03 : F 0 3 ∈ M := memMul (mulRight_mem_mulAlg (w2FullBasis R 3)) hF00 fun m ↦ by
    dsimp only [F, u]; rw [hR3]; fin_cases m <;> simp
  have hF02 : F 0 2 ∈ M := memMul (mulLeft_mem_mulAlg (w2FullBasis R 1)) hF03 fun m ↦ by
    dsimp only [F, u]; rw [hL1]; fin_cases m <;> simp
  have hF05 : F 0 5 ∈ M := memMul (mulRight_mem_mulAlg (w2FullBasis R 5)) hF00 fun m ↦ by
    dsimp only [F, u]; rw [hR5]; fin_cases m <;> simp
  have hF14 : F 1 4 ∈ M := memMul (mulRight_mem_mulAlg (w2FullBasis R 5)) hF11 fun m ↦ by
    dsimp only [F, u]; rw [hR5]; fin_cases m <;> simp
  have hF04 : F 0 4 ∈ M := memMul (mulRight_mem_mulAlg (w2FullBasis R 4)) hF00 fun m ↦ by
    dsimp only [F, u]; rw [hR4]; fin_cases m <;> simp
  have hF45 : F 4 5 ∈ M := (by dsimp only [Rm, F]; rw [hR5]; abel :
      Rm 5 - F 0 5 - F 1 4 = F 4 5) ▸ sub_mem (sub_mem (mulRight_mem_mulAlg _) hF05) hF14
  have hF44 : F 4 4 ∈ M := memMul (mulLeft_mem_mulAlg (w2FullBasis R 1)) hF45 fun m ↦ by
    dsimp only [F, u]; rw [hL1]; fin_cases m <;> simp
  have hF55 : F 5 5 ∈ M := memMul hF45 (mulLeft_mem_mulAlg (w2FullBasis R 1)) fun m ↦ by
    dsimp only [F, u]; rw [hL1]; fin_cases m <;> simp
  have hF54 : F 5 4 ∈ M := memMul hF44 (mulLeft_mem_mulAlg (w2FullBasis R 1)) fun m ↦ by
    dsimp only [F, u]; rw [hL1]; fin_cases m <;> simp
  have hF41 : F 4 1 ∈ M := memMul (mulRight_mem_mulAlg (w2FullBasis R 1)) hF44 fun m ↦ by
    dsimp only [F, u]; rw [hR1]; fin_cases m <;> simp
  have hF50 : F 5 0 ∈ M := memMul (mulRight_mem_mulAlg (w2FullBasis R 1)) hF55 fun m ↦ by
    dsimp only [F, u]; rw [hR1]; fin_cases m <;> simp
  have hF20 : F 2 0 ∈ M :=
    (by
      apply u.ext; intro m; dsimp only [Rm, F, u]
      rw [LinearMap.sub_apply, mul_apply_eq_comp, hR1]
      fin_cases m <;> simp :
        F 0 0 * LinearMap.mulRight R (w2FullBasis R 1) - F 5 0 = F 2 0) ▸
      sub_mem (mul_mem hF00 (mulRight_mem_mulAlg (w2FullBasis R 1))) hF50
  have hF22 : F 2 2 ∈ M := memF hF02 hF20
  have hF77 : F 7 7 ∈ M := (by dsimp only [L, F]; rw [hL4]; abel :
      L 4 - F 1 1 - F 2 2 - F 5 5 = F 7 7) ▸
    sub_mem (sub_mem (sub_mem (mulLeft_mem_mulAlg _) hF11) hF22) hF55
  have hF76 : F 7 6 ∈ M := memMul (sub_mem (sub_mem (mulLeft_mem_mulAlg (w2FullBasis R 1)) hF01)
      hF54) hF77 fun m ↦ by
    dsimp only [F, u]; rw [LinearMap.sub_apply, LinearMap.sub_apply, hL1]; fin_cases m <;> simp
  have hF32 : F 3 2 ∈ M := (by dsimp only [L, F]; rw [hL1]; abel :
      L 1 - F 0 1 - F 5 4 - F 7 6 = F 3 2) ▸
    sub_mem (sub_mem (sub_mem (mulLeft_mem_mulAlg _) hF01) hF54) hF76
  have hF23 : F 2 3 ∈ M := memMul (sub_mem (sub_mem (mulLeft_mem_mulAlg (w2FullBasis R 2)) hF10)
      hF45) hF22 fun m ↦ by
    dsimp only [F, u]; rw [LinearMap.sub_apply, LinearMap.sub_apply, hL2]; fin_cases m <;> simp
  have hF67 : F 6 7 ∈ M := (by dsimp only [L, F]; rw [hL2]; abel :
      L 2 - F 1 0 - F 4 5 - F 2 3 = F 6 7) ▸
    sub_mem (sub_mem (sub_mem (mulLeft_mem_mulAlg _) hF10) hF45) hF23
  have hF66 : F 6 6 ∈ M := memF hF76 hF67
  have hF30 : F 3 0 ∈ M := memF hF20 hF32
  have hF40 : F 4 0 ∈ M := memF hF10 hF41
  have hadd2 : ∀ a b : W2Full R, a + (a + b) = b := fun a b ↦ by
    rw [← add_assoc, h2v, zero_add]
  have hF07 : F 0 7 ∈ M := memMul (add_mem (mulRight_mem_mulAlg (w2FullBasis R 5))
      (mulRight_mem_mulAlg (w2FullBasis R 6))) hF00 fun m ↦ by
    dsimp only [F, u]; rw [LinearMap.add_apply, hR5, hR6]; fin_cases m <;> simp [hadd2]
  have hF06 : F 0 6 ∈ M := memMul (add_mem (mulRight_mem_mulAlg (w2FullBasis R 4))
      (mulRight_mem_mulAlg (w2FullBasis R 7))) hF00 fun m ↦ by
    dsimp only [F, u]; rw [LinearMap.add_apply, hR4, hR7]; fin_cases m <;> simp [hadd2]
  exact stab62Subalg_le_of_row0_col0 u M (fun j ↦ by fin_cases j <;> assumption)
    (fun i ↦ by fin_cases i <;> assumption) hF66 hF67 hF76 hF77

private theorem w2Full_char2_mulAlg_eq_stab62 (h2 : (2 : R) = 0) :
    (mulAlg R (W2Full R)).toSubmodule = (stab62Subalg (w2FullChar2Basis R)).toSubmodule := by
  refine le_antisymm ?_ (w2Full_char2_stab62_le_mulAlg h2)
  intro T hT
  rw [Subalgebra.mem_toSubmodule, mem_stab62Subalg_iff, ← w2FullChar2Ideal_eq_span_u67]
  exact fun x hx ↦ apply_mem_of_mem_mulAlg (w2FullChar2Ideal_isTwoSidedIdeal h2) hT hx

/-- When $2R = 0$, $T \in \mathcal{M}(W(2)_R)$ if and only if $T$ preserves
`w2FullChar2Ideal R`. -/
theorem w2Full_char2_mem_mulAlg_iff (h2 : (2 : R) = 0) (T : Module.End R (W2Full R)) :
    T ∈ mulAlg R (W2Full R) ↔ ∀ x ∈ w2FullChar2Ideal R, T x ∈ w2FullChar2Ideal R := by
  have h := SetLike.ext_iff.mp (w2Full_char2_mulAlg_eq_stab62 h2) T
  simpa only [Subalgebra.mem_toSubmodule, NonUnitalSubalgebra.mem_toSubmodule,
    mem_stab62Subalg_iff, w2FullChar2Ideal_eq_span_u67] using h

/-- When $2R = 0$, $\mathcal{M}(W(2)_R) = \mathcal{M}_1(W(2)_R)$. -/
theorem w2Full_char2_mem_mulAlg_iff_unital (h2 : (2 : R) = 0) (T : Module.End R (W2Full R)) :
    T ∈ mulAlg R (W2Full R) ↔ T ∈ unitalMulAlg R (W2Full R) :=
  ⟨mem_unitalMulAlg_of_mem_mulAlg, fun hT ↦ (w2Full_char2_mem_mulAlg_iff h2 T).mpr fun _ hx ↦
    apply_mem_of_mem_unitalMulAlg (w2FullChar2Ideal_isTwoSidedIdeal h2) hT hx⟩

/-- When $\mathrm{char}(\mathbb{F}) = 2$,
$\dim_{\mathbb{F}} \mathcal{M}(W(2)_{\mathbb{F}}) = 52$. -/
theorem w2Full_char2_finrank_mulAlg {F : Type*} [Field F] (h2 : (2 : F) = 0) :
    Module.finrank F (mulAlg F (W2Full F)) = 52 := by
  change Module.finrank F (mulAlg F (W2Full F)).toSubmodule = 52
  rw [w2Full_char2_mulAlg_eq_stab62 h2]; exact finrank_stab62Subalg (w2FullChar2Basis F)

/-- The $12$ trace-orthogonal radical generators $r_1, \dots, r_{12}$ of
$\mathcal{M}(W(2)_{\mathbb{F}})$ in characteristic $2$. -/
noncomputable def w2FullChar2RadGen (F : Type*) [Field F] (k : Fin 12) : Module.End F (W2Full F) :=
  let E := basisMatrixUnit (w2FullBasis F)
  match k.1 with
  | 0 => E 0 4 + E 0 7 | 1 => E 0 5 + E 0 6 | 2 => E 1 4 + E 1 7 | 3 => E 1 5 + E 1 6
  | 4 => E 2 4 + E 2 7 | 5 => E 2 5 + E 2 6 | 6 => E 3 4 + E 3 7 | 7 => E 3 5 + E 3 6
  | 8 => E 4 4 + E 4 7 + E 7 4 + E 7 7 | 9 => E 4 5 + E 4 6 + E 7 5 + E 7 6
  | 10 => E 5 4 + E 5 7 + E 6 4 + E 6 7 | 11 => E 5 5 + E 5 6 + E 6 5 + E 6 6 | _ => 0

private def char2RadPair : Fin 12 → Fin 6 × Fin 2
  | ⟨0, _⟩ => (0, 0) | ⟨1, _⟩ => (0, 1) | ⟨2, _⟩ => (1, 0) | ⟨3, _⟩ => (1, 1)
  | ⟨4, _⟩ => (2, 0) | ⟨5, _⟩ => (2, 1) | ⟨6, _⟩ => (3, 0) | ⟨7, _⟩ => (3, 1)
  | ⟨8, _⟩ => (4, 0) | ⟨9, _⟩ => (4, 1) | ⟨10, _⟩ => (5, 0) | ⟨11, _⟩ => (5, 1)

private theorem w2FullChar2RadGen_eq_rad62Gen {F : Type*} [Field F] (h2 : (2 : F) = 0) :
    Set.range (w2FullChar2RadGen F) = Set.range (rad62Gen (w2FullChar2Basis F)) := by
  let u := w2FullChar2Basis F
  have h2v : ∀ z : W2Full F, z + z = 0 := fun z ↦ by rw [← two_smul F z, h2, zero_smul]
  have hfour : ∀ a b : W2Full F, a + b + a + b = 0 := fun a b ↦ by
    rw [add_assoc]; exact h2v (a + b)
  have hmatch : ∀ k : Fin 12, w2FullChar2RadGen F k = rad62Gen u (char2RadPair k) := fun k ↦
    u.ext fun m ↦ by
      rw [rad62Gen_apply, basisEndUnit_apply]
      dsimp only [u]
      fin_cases k <;> fin_cases m <;>
        simp [w2FullChar2RadGen, char2RadPair, w2FullChar2Basis_apply, basisMatrixUnit_apply,
          hfour]
  ext T; simp only [Set.mem_range]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨char2RadPair k, hk ▸ (hmatch k).symm⟩, fun ⟨⟨i, j⟩, hp⟩ ↦ ?_⟩
  have hsurj : ∃ k : Fin 12, char2RadPair k = (i, j) := by
    fin_cases i <;> fin_cases j <;> simp only [char2RadPair]
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩,
      ⟨8, rfl⟩, ⟨9, rfl⟩, ⟨10, rfl⟩, ⟨11, rfl⟩]
  obtain ⟨k, hk⟩ := hsurj; exact ⟨k, hp ▸ hk ▸ hmatch k⟩

/-- In characteristic $2$, $T \in \mathcal{M}_1(W(2)_{\mathbb{F}})$ lies in the trace-bilinear
radical if and only if $T$ lies in the span of `w2FullChar2RadGen F`. -/
theorem w2Full_char2_mem_traceBilinRadical_iff {F : Type*} [Field F] (h2 : (2 : F) = 0)
    (T : unitalMulAlg F (W2Full F)) :
    T ∈ traceBilinRadical F (W2Full F) (unitalMulAlg F (W2Full F)) ↔
      T.1 ∈ Submodule.span F (Set.range (w2FullChar2RadGen F)) :=
  w2Full_stab62_mem_traceBilinRadical_iff (w2FullChar2Basis F) (w2FullChar2RadGen_eq_rad62Gen h2)
    (w2Full_char2_mulAlg_eq_stab62 h2) (w2Full_char2_mem_mulAlg_iff_unital h2) T

variable (R) in
/-- In characteristic $2$, the two-sided annihilator of $I = R(e_5 + e_8) \oplus R(e_6 + e_7)$,
spanned by $\{e_3 + e_7, e_4, e_5 + e_8, e_6 + e_7\}$. -/
noncomputable def w2FullChar2IdealAnn : Submodule R (W2Full R) :=
  Submodule.span R {w2FullBasis R 2 + w2FullBasis R 6, w2FullBasis R 3,
    w2FullBasis R 4 + w2FullBasis R 7, w2FullBasis R 5 + w2FullBasis R 6}

variable (R) in
theorem w2FullChar2IdealAnn_def :
    w2FullChar2IdealAnn R =
      Submodule.span R {w2FullBasis R 2 + w2FullBasis R 6, w2FullBasis R 3,
        w2FullBasis R 4 + w2FullBasis R 7, w2FullBasis R 5 + w2FullBasis R 6} := (rfl)

theorem mem_w2FullChar2IdealAnn_iff (h2 : (2 : R) = 0) (x : W2Full R) :
    x ∈ w2FullChar2IdealAnn R ↔ ∀ y ∈ w2FullChar2Ideal R, x * y = 0 ∧ y * x = 0 := by
  have h3 : (3 : R) = 1 := by linear_combination h2
  have hneg : ∀ a : R, -a = a := fun a ↦ by linear_combination -a * h2
  have hadd : ∀ a : R, a + a = 0 := fun a ↦ by linear_combination a * h2
  have hcoord : x ∈ w2FullChar2IdealAnn R ↔ x.toFun 0 = 0 ∧ x.toFun 1 = 0 ∧
      x.toFun 4 = x.toFun 7 ∧ x.toFun 2 = x.toFun 5 + x.toFun 6 := by
    simp only [w2FullChar2IdealAnn, Submodule.mem_span_insert, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, _, ⟨b, _, ⟨c, _, ⟨d, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨by simp, by simp, by simp, ?_⟩; simp [add_assoc]; linear_combination -d * h2
    · rintro ⟨h0, h1, h47, h256⟩
      refine ⟨x.toFun 2, _, ⟨x.toFun 3, _, ⟨x.toFun 4, _, ⟨x.toFun 5, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      ext k; fin_cases k <;> simp [h0, h1, h47]; linear_combination -h256 - x.toFun 5 * h2
  rw [hcoord]; constructor
  · rintro ⟨h0, h1, h47, h256⟩ y hy; refine ⟨?_, w2FullChar2Ideal_subset_leftAnn h2 hy x⟩
    obtain ⟨y0, y1, y2, y3, y47, y56⟩ := (mem_w2FullChar2Ideal_iff y).mp hy
    apply w2Full_ext8 <;>
      simp only [W2Full.mul_toFun_zero, W2Full.mul_toFun_one, W2Full.mul_toFun_two,
        W2Full.mul_toFun_three, W2Full.mul_toFun_four, W2Full.mul_toFun_five,
        W2Full.mul_toFun_six, W2Full.mul_toFun_seven, W2Full.zero_toFun,
        h0, h1, h47, h256, y0, y1, y2, y3, y47, y56, h3, h2, hneg, hadd, zero_mul, mul_zero,
        zero_add, sub_eq_add_neg] <;>
      linear_combination (x.toFun 5 * y.toFun 7 + x.toFun 6 * y.toFun 7 +
        x.toFun 7 * y.toFun 6) * h2
  · intro h
    have he58 := (h (w2FullBasis R 4 + w2FullBasis R 7) (Submodule.subset_span (Or.inl rfl))).1
    have he67 := (h (w2FullBasis R 5 + w2FullBasis R 6) (Submodule.subset_span (Or.inr rfl))).1
    have h4 : x.toFun 0 = 0 := by
      have hc := congrArg (fun z : W2Full R ↦ z.toFun 4) he58
      simp only [W2Full.add_toFun, w2FullBasis_toFun, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        add_zero, W2Full.mul_toFun_four, mul_one, mul_zero, sub_zero,
        W2Full.zero_toFun, h2] at hc
      linear_combination -hc
    have h5 : x.toFun 2 = x.toFun 5 + x.toFun 6 := by
      have hc := congrArg (fun z : W2Full R ↦ z.toFun 5) he58
      simp only [W2Full.add_toFun, w2FullBasis_toFun, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        zero_add, add_zero, W2Full.mul_toFun_five, mul_one, mul_zero, W2Full.zero_toFun] at hc
      linear_combination hc
    have h4' : x.toFun 1 = 0 := by
      have hc := congrArg (fun z : W2Full R ↦ z.toFun 4) he67
      simp only [W2Full.add_toFun, w2FullBasis_toFun, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        add_zero, W2Full.mul_toFun_four, mul_one, mul_zero, sub_zero,
        W2Full.zero_toFun, h2] at hc
      linear_combination -hc
    have h5' : x.toFun 0 - x.toFun 4 - x.toFun 7 = 0 := by
      have hc := congrArg (fun z : W2Full R ↦ z.toFun 5) he67
      simp only [W2Full.add_toFun, w2FullBasis_toFun, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        add_zero, W2Full.mul_toFun_five, mul_one, mul_zero, W2Full.zero_toFun] at hc
      linear_combination hc
    exact ⟨h4, h4', by linear_combination h5' - h4 + x.toFun 4 * h2, h5⟩

theorem w2FullChar2IdealAnn_finrank {F : Type*} [Field F] :
    Module.finrank F (w2FullChar2IdealAnn F) = 4 := by
  let g : Fin 4 → W2Full F
    | ⟨0, _⟩ => w2FullBasis F 2 + w2FullBasis F 6 | ⟨1, _⟩ => w2FullBasis F 3
    | ⟨2, _⟩ => w2FullBasis F 4 + w2FullBasis F 7 | ⟨3, _⟩ => w2FullBasis F 5 + w2FullBasis F 6
  have hrange : Set.range g = {w2FullBasis F 2 + w2FullBasis F 6, w2FullBasis F 3,
      w2FullBasis F 4 + w2FullBasis F 7, w2FullBasis F 5 + w2FullBasis F 6} := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [g], fun h ↦ ?_⟩
    rcases h with rfl | rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  have hli : LinearIndependent F g := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have h2' := congrArg (fun z : W2Full F ↦ z.toFun 2) hc
    have h3' := congrArg (fun z : W2Full F ↦ z.toFun 3) hc
    have h4' := congrArg (fun z : W2Full F ↦ z.toFun 4) hc
    have h5' := congrArg (fun z : W2Full F ↦ z.toFun 5) hc
    simp only [Fin.sum_univ_four, g, W2Full.add_toFun, W2Full.smul_toFun, W2Full.zero_toFun,
      w2FullBasis_toFun] at h2' h3' h4' h5'
    fin_cases i <;> simp_all
  rw [w2FullChar2IdealAnn, ← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- In characteristic $2$, `w2FullChar2Ideal F` admits no complementing $6$-dimensional two-sided
ideal in $W(2)_{\mathbb{F}}$. -/
theorem w2FullChar2Ideal_no_ideal_compl {F : Type*} [Field F] (h2 : (2 : F) = 0) :
    ¬ ∃ J : Submodule F (W2Full F),
      IsTwoSidedIdealSubmodule F J ∧ IsCompl (w2FullChar2Ideal F) J := by
  rintro ⟨J, hJ, hcompl⟩
  have _ := Module.Finite.of_basis (w2FullBasis F)
  have hle : J ≤ w2FullChar2IdealAnn F := fun x hx ↦
    (mem_w2FullChar2IdealAnn_iff h2 x).mpr fun y hy ↦ by
      have hxy : x * y ∈ w2FullChar2Ideal F ⊓ J :=
        ⟨(w2FullChar2Ideal_isTwoSidedIdeal h2).1 x y hy, hJ.2 x hx y⟩
      have hyx : y * x ∈ w2FullChar2Ideal F ⊓ J :=
        ⟨(w2FullChar2Ideal_isTwoSidedIdeal h2).2 y hy x, hJ.1 y x hx⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hxy hyx; exact ⟨hxy, hyx⟩
  have hdimI : Module.finrank F (w2FullChar2Ideal F) = 2 :=
    finrank_span_pair_of_coords 4 5 (by simp) (by simp) (by simp) (by simp)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (w2FullChar2Ideal F) J
  rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    (w2FullBasis F).equivFun.finrank_eq, Module.finrank_fin_fun] at hsum
  have hle_dim := Submodule.finrank_mono hle
  rw [w2FullChar2IdealAnn_finrank] at hle_dim; omega

private noncomputable def w2FullChar2UnitalToStab {F : Type*} [Field F] (h2 : (2 : F) = 0) :
    unitalMulAlg F (W2Full F) →ₐ[F] stab62Subalg (w2FullChar2Basis F) where
  toFun T := ⟨T.1, (SetLike.ext_iff.mp (w2Full_char2_mulAlg_eq_stab62 h2) T.1).mp
    ((w2Full_char2_mem_mulAlg_iff_unital h2 T.1).mpr T.2)⟩
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl

/-- Repaired quotient homomorphism $T \mapsto (\bar T, T|_I)$ from
$\mathcal{M}_1(W(2)_{\mathbb{F}})$ onto $M_6(\mathbb{F}) \times M_2(\mathbb{F})$ in
characteristic $2$. -/
noncomputable def w2FullChar2MulQuotAlgHom {F : Type*} [Field F] (h2 : (2 : F) = 0) :
    unitalMulAlg F (W2Full F) →ₐ[F] Matrix (Fin 6) (Fin 6) F × Matrix (Fin 2) (Fin 2) F :=
  (stab62QuotAlgHom (w2FullChar2Basis F)).comp (w2FullChar2UnitalToStab h2)

/-- Non-unital version of `w2FullChar2MulQuotAlgHom` on $\mathcal{M}(W(2)_{\mathbb{F}})$. -/
noncomputable def w2FullChar2MulQuotHom {F : Type*} [Field F] (h2 : (2 : F) = 0) :
    mulAlg F (W2Full F) →ₙₐ[F] Matrix (Fin 6) (Fin 6) F × Matrix (Fin 2) (Fin 2) F where
  toFun T := w2FullChar2MulQuotAlgHom h2 ⟨T.1, mem_unitalMulAlg_of_mem_mulAlg T.2⟩
  map_mul' x y := by
    rw [show (⟨(x * y).1, mem_unitalMulAlg_of_mem_mulAlg (x * y).2⟩ :
          unitalMulAlg F (W2Full F)) =
        ⟨x.1, mem_unitalMulAlg_of_mem_mulAlg x.2⟩ * ⟨y.1, mem_unitalMulAlg_of_mem_mulAlg y.2⟩
        from Subtype.ext (by simp [MulMemClass.coe_mul])]
    exact map_mul (w2FullChar2MulQuotAlgHom h2) _ _
  map_zero' := by
    rw [show (⟨(0 : mulAlg F (W2Full F)).1,
          mem_unitalMulAlg_of_mem_mulAlg (0 : mulAlg F (W2Full F)).2⟩ :
          unitalMulAlg F (W2Full F)) = 0 from Subtype.ext rfl]
    exact map_zero (w2FullChar2MulQuotAlgHom h2)
  map_add' x y := by
    rw [show (⟨(x + y).1, mem_unitalMulAlg_of_mem_mulAlg (x + y).2⟩ :
          unitalMulAlg F (W2Full F)) =
        ⟨x.1, mem_unitalMulAlg_of_mem_mulAlg x.2⟩ + ⟨y.1, mem_unitalMulAlg_of_mem_mulAlg y.2⟩
        from Subtype.ext (by simp [AddMemClass.coe_add])]
    exact map_add (w2FullChar2MulQuotAlgHom h2) _ _
  map_smul' c x := by
    rw [show (⟨(c • x).1, mem_unitalMulAlg_of_mem_mulAlg (c • x).2⟩ :
          unitalMulAlg F (W2Full F)) =
        c • ⟨x.1, mem_unitalMulAlg_of_mem_mulAlg x.2⟩
        from Subtype.ext rfl]
    exact map_smul (w2FullChar2MulQuotAlgHom h2) c _

theorem w2FullChar2MulQuotAlgHom_surjective {F : Type*} [Field F] (h2 : (2 : F) = 0) :
    Function.Surjective (w2FullChar2MulQuotAlgHom h2) := fun P ↦ by
  let S := stab62QuotLift (w2FullChar2Basis F) P
  have hS : S.1 ∈ unitalMulAlg F (W2Full F) := (w2Full_char2_mem_mulAlg_iff_unital h2 S.1).mp
    ((SetLike.ext_iff.mp (w2Full_char2_mulAlg_eq_stab62 h2) S.1).mpr S.2)
  exact ⟨⟨S.1, hS⟩, stab62QuotAlgHom_lift (w2FullChar2Basis F) P⟩

theorem w2FullChar2MulQuotAlgHom_eq_zero_iff {F : Type*} [Field F] (h2 : (2 : F) = 0)
    (T : unitalMulAlg F (W2Full F)) :
    w2FullChar2MulQuotAlgHom h2 T = 0 ↔
      T ∈ traceBilinRadical F (W2Full F) (unitalMulAlg F (W2Full F)) := by
  change stab62QuotAlgHom (w2FullChar2Basis F) (w2FullChar2UnitalToStab h2 T) = 0 ↔ _
  rw [mem_ker_stab62QuotAlgHom_iff, w2Full_char2_mem_traceBilinRadical_iff h2,
    w2FullChar2RadGen_eq_rad62Gen h2]; rfl

theorem w2FullChar2MulQuotAlgHom_fst_quot {F : Type*} [Field F] (h2 : (2 : F) = 0)
    (T : unitalMulAlg F (W2Full F)) (x : W2Full F) :
    w2FullChar2QuotHom h2 (T.1 x) =
      (Matrix.toLin (w2Basis F) (w2Basis F) (w2FullChar2MulQuotAlgHom h2 T).1)
        (w2FullChar2QuotHom h2 x) := by
  let u := w2FullChar2Basis F
  have hTstab : T.1 ∈ stab62Subalg u :=
    (SetLike.ext_iff.mp (w2Full_char2_mulAlg_eq_stab62 h2) T.1).mp
      ((w2Full_char2_mem_mulAlg_iff_unital h2 T.1).mpr T.2)
  have hu : ∀ i : Fin 6, u (Fin.castAdd 2 i) = w2ToW2Full F (w2Basis F i) := fun i ↦ by
    rw [w2ToW2Full_basis]; fin_cases i <;> simp [u, w2FullChar2Basis_apply]
  have h67 : ∀ j : Fin 2, w2FullChar2QuotHom h2 (u (Fin.natAdd 6 j)) = 0 := fun j ↦ by
    rw [w2FullChar2QuotHom_eq_zero_iff h2, w2FullChar2Ideal_eq_span_u67]
    exact Submodule.subset_span (by fin_cases j <;> simp [u])
  have hbasis : ∀ m : Fin 8, w2FullChar2QuotHom h2 (T.1 (u m)) =
      (Matrix.toLin (w2Basis F) (w2Basis F) (w2FullChar2MulQuotAlgHom h2 T).1)
        (w2FullChar2QuotHom h2 (u m)) := fun m ↦ by
    by_cases hm : m.1 < 6
    · have hm' : m = Fin.castAdd 2 ⟨m.1, hm⟩ := Fin.ext rfl
      rw [hm', hu, w2FullChar2QuotHom_w2ToW2Full]
      conv_lhs => rw [← u.sum_repr (T.1 (w2ToW2Full F (w2Basis F ⟨m.1, hm⟩))), map_sum]
      simp only [map_smul, Fin.sum_univ_add (a := 6) (b := 2), h67, smul_zero,
        Finset.sum_const_zero, add_zero]
      rw [Matrix.toLin_self]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hu i, w2FullChar2QuotHom_w2ToW2Full, ← hu ⟨m.1, hm⟩]; congr 1
      change u.repr (T.1 (u (Fin.castAdd 2 ⟨m.1, hm⟩))) (Fin.castAdd 2 i) = _
      rw [w2FullChar2MulQuotAlgHom, AlgHom.comp_apply, stab62QuotAlgHom_fst]; rfl
    · let j : Fin 2 := ⟨m.1 - 6, by omega⟩
      have hm' : m = Fin.natAdd 6 j := Fin.ext (by dsimp [j]; omega)
      have hTm : T.1 (u m) ∈ w2FullChar2Ideal F := by
        rw [w2FullChar2Ideal_eq_span_u67]
        refine (mem_stab62Subalg_iff.mp hTstab) (u m) ?_
        rw [hm']; exact Submodule.subset_span (by
          rcases (by omega : j.1 = 0 ∨ j.1 = 1) with hj | hj <;>
            [left; right] <;> congr 1 <;> exact Fin.ext (by simp [hj]))
      rw [hm', h67, map_zero, w2FullChar2QuotHom_eq_zero_iff h2]; exact hm' ▸ hTm
  rw [← u.sum_repr x]; simp only [map_sum, map_smul]; exact Finset.sum_congr rfl fun m _ ↦ by
    rw [hbasis m]

/-- Bundled Theorem `\label{norbacne}` Case (B) over a field `F` of characteristic $2$:
$2$-dim ideal $I$ with $I \subseteq \mathrm{Lann}(W(2))$, $I \not\subseteq \mathrm{Rann}(W(2))$,
$W(2)/I \simeq W_2$, $\dim \mathcal{M}(W(2)) = 52$, $12$-dimensional square-zero trace/Jacobson
radical $R$ with $R \cdot W(2) = I$, 4-dimensional annihilator and non-complementability of $I$, and
the repaired surjective quotient homomorphism $\mathcal{M}(W(2)) \to M_6(F) \times M_2(F)$ with
kernel $R$. -/
theorem w2Full_char2_structure {F : Type*} [Field F] (h2 : (2 : F) = 0) :
    IsTwoSidedIdealSubmodule F (w2FullChar2Ideal F) ∧
    (∀ x ∈ w2FullChar2Ideal F, ∀ y : W2Full F, x * y = 0) ∧
    ¬ (∀ x ∈ w2FullChar2Ideal F, ∀ y : W2Full F, y * x = 0) ∧
    Function.Surjective (w2FullChar2QuotHom h2) ∧
    (∀ x : W2Full F, w2FullChar2QuotHom h2 x = 0 ↔ x ∈ w2FullChar2Ideal F) ∧
    Module.finrank F (mulAlg F (W2Full F)) = 52 ∧
    (1 : Module.End F (W2Full F)) ∈ mulAlg F (W2Full F) ∧
    (Module.finrank F (traceBilinRadical F (W2Full F) (unitalMulAlg F (W2Full F))) = 12 ∧
      (∀ T, T ∈ traceBilinRadical F (W2Full F) (unitalMulAlg F (W2Full F)) ↔
        T.1 ∈ Submodule.span F (Set.range (w2FullChar2RadGen F))) ∧
      (∀ S T : traceBilinRadical F (W2Full F) (unitalMulAlg F (W2Full F)), S.1.1 * T.1.1 = 0) ∧
      (∀ y : W2Full F, y ∈ w2FullChar2Ideal F ↔
        ∃ T ∈ traceBilinRadical F (W2Full F) (unitalMulAlg F (W2Full F)),
          ∃ x : W2Full F, T.1 x = y) ∧
      (∀ T : mulAlg F (W2Full F), T ∈ TauCeti.nonUnitalJacobson F (mulAlg F (W2Full F)) ↔
        ⟨T.1, mem_unitalMulAlg_of_mem_mulAlg T.2⟩ ∈
          traceBilinRadical F (W2Full F) (unitalMulAlg F (W2Full F)))) ∧
    (Module.finrank F (w2FullChar2IdealAnn F) = 4 ∧
      ¬ ∃ J : Submodule F (W2Full F),
        IsTwoSidedIdealSubmodule F J ∧ IsCompl (w2FullChar2Ideal F) J) ∧
    (Function.Surjective (w2FullChar2MulQuotAlgHom h2) ∧
      ∀ T, w2FullChar2MulQuotAlgHom h2 T = 0 ↔
        T ∈ traceBilinRadical F (W2Full F) (unitalMulAlg F (W2Full F))) := by
  have hsum := w2Full_stab62_rad_summary (w2FullChar2Basis F) w2FullChar2Ideal_eq_span_u67
    (w2FullChar2RadGen_eq_rad62Gen h2) (w2Full_char2_mulAlg_eq_stab62 h2)
    (w2Full_char2_mem_mulAlg_iff_unital h2) (w2Full_char2_mem_traceBilinRadical_iff h2)
  exact ⟨w2FullChar2Ideal_isTwoSidedIdeal h2, fun _ hx y ↦ w2FullChar2Ideal_subset_leftAnn h2 hx y,
    w2FullChar2Ideal_not_subset_rightAnn, w2FullChar2QuotHom_surjective h2,
    w2FullChar2QuotHom_eq_zero_iff h2, w2Full_char2_finrank_mulAlg h2,
    w2Full_char2_one_mem_mulAlg h2, ⟨hsum.1, w2Full_char2_mem_traceBilinRadical_iff h2, hsum.2.1,
      hsum.2.2.1, hsum.2.2.2⟩,
    ⟨w2FullChar2IdealAnn_finrank, w2FullChar2Ideal_no_ideal_compl h2⟩,
    w2FullChar2MulQuotAlgHom_surjective h2, w2FullChar2MulQuotAlgHom_eq_zero_iff h2⟩

end CharTwo

end Papers.arxiv_2301_00388
