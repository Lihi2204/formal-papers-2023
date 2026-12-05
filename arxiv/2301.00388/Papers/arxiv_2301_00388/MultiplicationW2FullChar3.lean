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

public import PaperLib.Algebra.NonAssociative.Division
public import PaperLib.Algebra.NonAssociative.MultiplicationAlgebra
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2301_00388.KantorAlgebras
public import Papers.arxiv_2301_00388.MultiplicationW2Full
public import TauCeti.RingTheory.Jacobson.NonUnital

import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2.3 (Case C): Multiplication Algebra of $W(2)$ in Characteristic $3$

Formalization of Subsection 2.3, Theorem `\label{norbacne}` Case (C) ($3R = 0$,
$\mathrm{char}(\mathbb{F}) = 3$) of *Conservative algebras of $2$-dimensional algebras, V*
(`arXiv:2301.00388v1`, lines 1450–1564) by Ivan Kaygorodov, Dolores Martín Barquero, and Cándido
Martín González, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_00388.w2FullChar3Ideal`: ideal $I_3 = R(e_1 + e_5) \oplus R(e_3 + e_6)$.
- `Papers.arxiv_2301_00388.w2FullChar3RadGen`: $12$ radical generators in $\mathrm{char} = 3$.
- `Papers.arxiv_2301_00388.w2FullChar3Ideal_map_aut_eq`: invariance of $I_3$ under
  $\mathrm{Aut}_R(W(2)_R)$ for every commutative ring $R$ with $3R = 0$.
- `Papers.arxiv_2301_00388.w2Full_char3_structure`: Theorem `\label{norbacne}` Case (C).
-/

public section

namespace Papers.arxiv_2301_00388

open NonAssocAlgebra

section CharThree

variable {R : Type*} [CommRing R]

variable (R) in
/-- In characteristic $3$, the $2$-dimensional ideal $I_3 = R(e_1 + e_5) \oplus R(e_3 + e_6)$ of
$W(2)_R$. -/
noncomputable def w2FullChar3Ideal : Submodule R (W2Full R) :=
  Submodule.span R {w2FullBasis R 0 + w2FullBasis R 4, w2FullBasis R 2 + w2FullBasis R 5}

variable (R) in
theorem w2FullChar3Ideal_def :
    w2FullChar3Ideal R =
      Submodule.span R {w2FullBasis R 0 + w2FullBasis R 4, w2FullBasis R 2 + w2FullBasis R 5} :=
  (rfl)

theorem mem_w2FullChar3Ideal_iff (x : W2Full R) :
    x ∈ w2FullChar3Ideal R ↔
      x.toFun 1 = 0 ∧ x.toFun 3 = 0 ∧ x.toFun 6 = 0 ∧ x.toFun 7 = 0 ∧
        x.toFun 0 = x.toFun 4 ∧ x.toFun 2 = x.toFun 5 := by
  rw [w2FullChar3Ideal, Submodule.mem_span_pair]; constructor
  · rintro ⟨a, b, rfl⟩; simp
  · rintro ⟨h1, h3, h6, h7, h04, h25⟩; refine ⟨x.toFun 0, x.toFun 2, ?_⟩
    ext k; fin_cases k <;> simp [h1, h3, h6, h7, h04, h25]

/-- When $3R = 0$, `w2FullChar3Ideal R` lies in the left annihilator of $W(2)_R$. -/
theorem w2FullChar3Ideal_subset_leftAnn (h3 : (3 : R) = 0) {x : W2Full R}
    (hx : x ∈ w2FullChar3Ideal R) (y : W2Full R) : x * y = 0 := by
  obtain ⟨h1, h3c, h6, h7, h04, h25⟩ := (mem_w2FullChar3Ideal_iff x).mp hx
  have h2c : (2 : R) = -1 := by linear_combination h3
  have hn3 : (-3 : R) = 0 := by linear_combination -h3
  apply w2Full_ext8 <;>
    simp only [W2Full.mul_toFun_zero, W2Full.mul_toFun_one, W2Full.mul_toFun_two,
      W2Full.mul_toFun_three, W2Full.mul_toFun_four, W2Full.mul_toFun_five,
      W2Full.mul_toFun_six, W2Full.mul_toFun_seven, W2Full.zero_toFun,
      h1, h6, h7, h04, h25, h3, h2c, zero_mul, mul_zero, add_zero, sub_zero] <;>
    ring

/-- When $3R = 0$, `w2FullChar3Ideal R` is a two-sided ideal of $W(2)_R$. -/
theorem w2FullChar3Ideal_isTwoSidedIdeal (h3 : (3 : R) = 0) :
    IsTwoSidedIdealSubmodule R (w2FullChar3Ideal R) := by
  have h2c : (2 : R) = -1 := by linear_combination h3
  refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
  · obtain ⟨h1, h3c, _, _, h04, h25⟩ := (mem_w2FullChar3Ideal_iff x).mp hx
    rw [mem_w2FullChar3Ideal_iff]
    refine ⟨?_, ?_, by simp_all, by simp_all, ?_, ?_⟩ <;>
      simp only [W2Full.mul_toFun_zero, W2Full.mul_toFun_one, W2Full.mul_toFun_two,
        W2Full.mul_toFun_three, W2Full.mul_toFun_four, W2Full.mul_toFun_five,
        h1, h3c, h04, h25, h3, h2c, mul_zero, add_zero, sub_zero] <;>
      ring
  · rw [w2FullChar3Ideal_subset_leftAnn h3 hx a]; exact Submodule.zero_mem _

variable (R) in
private noncomputable def w2FullChar3Basis : Module.Basis (Fin 8) R (W2Full R) :=
  (w2FullBasis R).map
    { toFun := fun a ↦ ⟨fun i ↦
        if i = 0 then a.toFun 0 + a.toFun 6 else if i = 1 then a.toFun 1
        else if i = 2 then a.toFun 2 + a.toFun 7 else if i = 3 then a.toFun 3
        else if i = 4 then a.toFun 6 else if i = 5 then a.toFun 7
        else if i = 6 then a.toFun 4 else a.toFun 5⟩
      invFun := fun b ↦ ⟨fun i ↦
        if i = 0 then b.toFun 0 - b.toFun 4 else if i = 1 then b.toFun 1
        else if i = 2 then b.toFun 2 - b.toFun 5 else if i = 3 then b.toFun 3
        else if i = 4 then b.toFun 6 else if i = 5 then b.toFun 7
        else if i = 6 then b.toFun 4 else b.toFun 5⟩
      left_inv := fun a ↦ by ext k; fin_cases k <;> simp
      right_inv := fun b ↦ by ext k; fin_cases k <;> simp
      map_add' := fun _ _ ↦ by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> simp <;> ring }

private theorem w2FullChar3Basis_apply (i : Fin 8) :
    w2FullChar3Basis R i =
      if i = 0 then w2FullBasis R 0 else if i = 1 then w2FullBasis R 1
      else if i = 2 then w2FullBasis R 2 else if i = 3 then w2FullBasis R 3
      else if i = 4 then w2FullBasis R 6 else if i = 5 then w2FullBasis R 7
      else if i = 6 then w2FullBasis R 0 + w2FullBasis R 4
      else w2FullBasis R 2 + w2FullBasis R 5 := by
  fin_cases i <;> apply w2Full_ext8 <;> simp [w2FullChar3Basis]

private theorem w2FullChar3Ideal_eq_span_u67 :
    w2FullChar3Ideal R = Submodule.span R {w2FullChar3Basis R 6, w2FullChar3Basis R 7} := by
  simp [w2FullChar3Ideal, w2FullChar3Basis_apply]

private theorem w2Full_char3_mul_ext (h3 : (3 : R) = 0) :
    (2 : R) = -1 ∧ (-2 : R) = 1 ∧ (-3 : R) = 0 :=
  ⟨by linear_combination h3, by linear_combination -h3, by linear_combination -h3⟩

private theorem w2Full_char3_L_eq (h3 : (3 : R) = 0) :
    let u := w2FullChar3Basis R; let F := basisEndUnit u
    LinearMap.mulLeft R (w2FullBasis R 0) = -F 0 0 + F 2 2 + F 4 4 - F 5 5 - F 6 6 + F 7 7 ∧
    LinearMap.mulLeft R (w2FullBasis R 1) = -F 2 0 + F 3 2 + F 4 5 - F 7 6 ∧
    LinearMap.mulLeft R (w2FullBasis R 2) = F 0 2 - F 1 0 - F 5 4 + F 6 7 ∧
    LinearMap.mulLeft R (w2FullBasis R 7) = F 1 1 - F 2 2 + F 3 3 - F 4 4 - F 7 7 := by
  intro u F; obtain ⟨h2c, _, _⟩ := w2Full_char3_mul_ext h3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine u.ext fun m ↦ ?_
  all_goals
    dsimp only [u, F]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, basisEndUnit_apply,
      LinearMap.mulLeft_apply]
    fin_cases m <;>
      (simp only [w2FullChar3Basis_apply]; norm_num;
       simp only [mul_add, w2Full_e_mul_e, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
         h3, h2c, zero_smul, neg_one_smul])
    all_goals module

private theorem w2Full_char3_R1_eq (h3 : (3 : R) = 0) :
    let u := w2FullChar3Basis R; let F := basisEndUnit u
    LinearMap.mulRight R (w2FullBasis R 0) = -F 0 0 + F 2 2 - F 4 2 ∧
    LinearMap.mulRight R (w2FullBasis R 1) = -F 2 0 + F 4 0 + F 5 1 ∧
    LinearMap.mulRight R (w2FullBasis R 2) = F 0 2 - F 1 0 - F 5 2 ∧
    LinearMap.mulRight R (w2FullBasis R 3) = F 1 2 + F 5 3 := by
  intro u F; obtain ⟨h2c, _, _⟩ := w2Full_char3_mul_ext h3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine u.ext fun m ↦ ?_
  all_goals
    dsimp only [u, F]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, basisEndUnit_apply,
      LinearMap.mulRight_apply]
    fin_cases m <;>
      (simp only [w2FullChar3Basis_apply]; norm_num;
       simp only [add_mul, w2Full_e_mul_e, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
         h3, h2c, zero_smul, neg_one_smul])
    all_goals module

private theorem w2Full_char3_R2_eq (h3 : (3 : R) = 0) :
    let u := w2FullChar3Basis R; let F := basisEndUnit u
    LinearMap.mulRight R (w2FullBasis R 4) = F 0 0 - F 0 6 - F 2 2 + F 2 7 + F 4 2 - F 4 7 ∧
    LinearMap.mulRight R (w2FullBasis R 5) = -F 0 2 + F 0 7 + F 1 0 - F 1 6 + F 5 2 - F 5 7 ∧
    LinearMap.mulRight R (w2FullBasis R 6) = F 0 4 + F 1 5 - F 5 4 := by
  intro u F; obtain ⟨h2c, _, _⟩ := w2Full_char3_mul_ext h3
  refine ⟨?_, ?_, ?_⟩ <;> refine u.ext fun m ↦ ?_
  all_goals
    dsimp only [u, F]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, basisEndUnit_apply,
      LinearMap.mulRight_apply]
    fin_cases m <;>
      (simp only [w2FullChar3Basis_apply]; norm_num;
       simp only [add_mul, w2Full_e_mul_e, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h2c])
    all_goals module

/-- When $3R = 0$, $\mathrm{id}_{W(2)_R} \in \mathcal{M}(W(2)_R)$ via
$P_1 + P_8 - P_1 P_8 = \mathrm{id}$ where $P_1 = L_{e_1}^2$ and $P_8 = L_{e_8}^2$. -/
theorem w2Full_char3_one_mem_mulAlg (h3 : (3 : R) = 0) :
    (1 : Module.End R (W2Full R)) ∈ mulAlg R (W2Full R) := by
  obtain ⟨hL0, _, _, hL7⟩ := w2Full_char3_L_eq h3
  have hid : LinearMap.mulLeft R (w2FullBasis R 0) * LinearMap.mulLeft R (w2FullBasis R 0) +
      LinearMap.mulLeft R (w2FullBasis R 7) * LinearMap.mulLeft R (w2FullBasis R 7) -
      (LinearMap.mulLeft R (w2FullBasis R 0) * LinearMap.mulLeft R (w2FullBasis R 0)) *
        (LinearMap.mulLeft R (w2FullBasis R 7) * LinearMap.mulLeft R (w2FullBasis R 7)) = 1 :=
    (w2FullChar3Basis R).ext fun m ↦ by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp,
        one_apply_eq_self, hL0, hL7]
      fin_cases m <;> simp
  exact hid ▸ sub_mem (add_mem (mul_mem (mulLeft_mem_mulAlg _) (mulLeft_mem_mulAlg _))
    (mul_mem (mulLeft_mem_mulAlg _) (mulLeft_mem_mulAlg _)))
    (mul_mem (mul_mem (mulLeft_mem_mulAlg _) (mulLeft_mem_mulAlg _))
      (mul_mem (mulLeft_mem_mulAlg _) (mulLeft_mem_mulAlg _)))

private theorem w2Full_char3_stab62_le_mulAlg (h3 : (3 : R) = 0) :
    (stab62Subalg (w2FullChar3Basis R)).toSubmodule ≤ (mulAlg R (W2Full R)).toSubmodule := by
  let u := w2FullChar3Basis R; let F := basisEndUnit u; let M := mulAlg R (W2Full R)
  let L := fun i : Fin 8 ↦ LinearMap.mulLeft R (w2FullBasis R i)
  let Rm := fun i : Fin 8 ↦ LinearMap.mulRight R (w2FullBasis R i)
  obtain ⟨_, hL1, hL2, hL7⟩ := w2Full_char3_L_eq h3
  obtain ⟨_, hR1, _, hR3⟩ := w2Full_char3_R1_eq h3
  obtain ⟨hR4, hR5, hR6⟩ := w2Full_char3_R2_eq h3
  have memMul : ∀ {A B : Module.End R (W2Full R)}, A ∈ M → B ∈ M → ∀ {i j : Fin 8},
      (∀ m : Fin 8, A (B (u m)) = F i j (u m)) → F i j ∈ M := fun {_ _} hA hB {_ _} h ↦
    (u.ext fun m ↦ (mul_apply_eq_comp _ _ (u m)).trans (h m)).symm ▸ mul_mem hA hB
  have memMulNeg : ∀ {A B : Module.End R (W2Full R)}, A ∈ M → B ∈ M → ∀ {i j : Fin 8},
      (∀ m : Fin 8, A (B (u m)) = -(F i j (u m))) → F i j ∈ M := fun {A B} hA hB {i j} h ↦ by
    have heq : A * B = -F i j := u.ext fun m ↦
      (mul_apply_eq_comp _ _ (u m)).trans ((h m).trans (LinearMap.neg_apply (F i j) (u m)).symm)
    rw [← neg_neg (F i j), ← heq]; exact neg_mem (mul_mem hA hB)
  have memF : ∀ {i k j : Fin 8}, F k j ∈ M → F i k ∈ M → F i j ∈ M := fun {i k j} h1 h2 ↦
    (by dsimp only [F]; rw [basisEndUnit_mul]; simp : F k j * F i k = F i j) ▸
      mul_mem h1 h2
  have hF12 : F 1 2 ∈ M := memMul (mulRight_mem_mulAlg (w2FullBasis R 3))
    (mulLeft_mem_mulAlg (w2FullBasis R 7)) fun m ↦ by
      dsimp only [F, u]; rw [hL7, hR3]; fin_cases m <;> simp
  have hF53 : F 5 3 ∈ M := (by dsimp only [Rm, F]; rw [hR3]; abel : Rm 3 - F 1 2 = F 5 3) ▸
    sub_mem (mulRight_mem_mulAlg _) hF12
  have hF10 : F 1 0 ∈ M := memMulNeg (mulLeft_mem_mulAlg (w2FullBasis R 1)) hF12 fun m ↦ by
    dsimp only [F, u]; rw [hL1]; fin_cases m <;> simp
  have hF52 : F 5 2 ∈ M := memMul (mulLeft_mem_mulAlg (w2FullBasis R 1)) hF53 fun m ↦ by
    dsimp only [F, u]; rw [hL1]; fin_cases m <;> simp
  have hF50 : F 5 0 ∈ M := memMulNeg (mulLeft_mem_mulAlg (w2FullBasis R 1)) hF52 fun m ↦ by
    dsimp only [F, u]; rw [hL1]; fin_cases m <;> simp
  have hF14 : F 1 4 ∈ M := memMul (mulRight_mem_mulAlg (w2FullBasis R 6)) hF10 fun m ↦ by
    dsimp only [F, u]; rw [hR6]; fin_cases m <;> simp
  have hF54 : F 5 4 ∈ M := memMul (mulRight_mem_mulAlg (w2FullBasis R 6)) hF50 fun m ↦ by
    dsimp only [F, u]; rw [hR6]; fin_cases m <;> simp
  have hF15 : F 1 5 ∈ M := memMul (mulLeft_mem_mulAlg (w2FullBasis R 1)) hF14 fun m ↦ by
    dsimp only [F, u]; rw [hL1]; fin_cases m <;> simp
  have hF55 : F 5 5 ∈ M := memMul (mulLeft_mem_mulAlg (w2FullBasis R 1)) hF54 fun m ↦ by
    dsimp only [F, u]; rw [hL1]; fin_cases m <;> simp
  have hF11 : F 1 1 ∈ M := memMul (mulRight_mem_mulAlg (w2FullBasis R 1)) hF15 fun m ↦ by
    dsimp only [F, u]; rw [hR1]; fin_cases m <;> simp
  have hF51 : F 5 1 ∈ M := memMul (mulRight_mem_mulAlg (w2FullBasis R 1)) hF55 fun m ↦ by
    dsimp only [F, u]; rw [hR1]; fin_cases m <;> simp
  have hF13 : F 1 3 ∈ M := memF hF53 hF15
  have hF45 : F 4 5 ∈ M := memMul hF55 (mulLeft_mem_mulAlg (w2FullBasis R 1)) fun m ↦ by
    dsimp only [F, u]; rw [hL1]; fin_cases m <;> simp
  have hF40 : F 4 0 ∈ M := memF hF50 hF45
  have hF41 : F 4 1 ∈ M := memF hF51 hF45
  have hF42 : F 4 2 ∈ M := memF hF52 hF45
  have hF43 : F 4 3 ∈ M := memF hF53 hF45
  have hF44 : F 4 4 ∈ M := memF hF54 hF45
  have hF04 : F 0 4 ∈ M := (by dsimp only [Rm, F]; rw [hR6]; abel :
      Rm 6 - F 1 5 + F 5 4 = F 0 4) ▸
    add_mem (sub_mem (mulRight_mem_mulAlg _) hF15) hF54
  have hF00 : F 0 0 ∈ M := memF hF40 hF04
  have hF01 : F 0 1 ∈ M := memF hF41 hF04
  have hF02 : F 0 2 ∈ M := memF hF42 hF04
  have hF03 : F 0 3 ∈ M := memF hF43 hF04
  have hF05 : F 0 5 ∈ M := memF hF45 hF04
  have hF20 : F 2 0 ∈ M := memMulNeg hF00 (mulLeft_mem_mulAlg (w2FullBasis R 1)) fun m ↦ by
    dsimp only [F, u]; rw [hL1]; fin_cases m <;> simp
  have hF22 : F 2 2 ∈ M := memF hF02 hF20
  have hF23 : F 2 3 ∈ M := memF hF03 hF20
  have hF32 : F 3 2 ∈ M := memMul hF22 (mulLeft_mem_mulAlg (w2FullBasis R 1)) fun m ↦ by
    dsimp only [F, u]; rw [hL1]; fin_cases m <;> simp
  have hF30 : F 3 0 ∈ M := memF hF20 hF32
  have hF33 : F 3 3 ∈ M := memF hF23 hF32
  have hF77 : F 7 7 ∈ M := (by dsimp only [L, F]; rw [hL7]; abel :
      -(L 7 - F 1 1 + F 2 2 - F 3 3 + F 4 4) = F 7 7) ▸
    neg_mem (add_mem (sub_mem (add_mem (sub_mem (mulLeft_mem_mulAlg _) hF11) hF22) hF33) hF44)
  have hF67 : F 6 7 ∈ M := (by dsimp only [L, F]; rw [hL2]; abel :
      L 2 - F 0 2 + F 1 0 + F 5 4 = F 6 7) ▸
    add_mem (add_mem (sub_mem (mulLeft_mem_mulAlg _) hF02) hF10) hF54
  have hF76 : F 7 6 ∈ M := (by dsimp only [L, F]; rw [hL1]; abel :
      -(L 1 + F 2 0 - F 3 2 - F 4 5) = F 7 6) ▸
    neg_mem (sub_mem (sub_mem (add_mem (mulLeft_mem_mulAlg _) hF20) hF32) hF45)
  have hF66 : F 6 6 ∈ M := memF hF76 hF67
  have hF07 : F 0 7 ∈ M := memMul (add_mem (mulRight_mem_mulAlg (w2FullBasis R 5)) hF02) hF00
    fun m ↦ by dsimp only [F, u]; rw [LinearMap.add_apply, hR5]; fin_cases m <;> simp
  have hF06 : F 0 6 ∈ M := memMulNeg (sub_mem (mulRight_mem_mulAlg (w2FullBasis R 4)) hF00) hF00
    fun m ↦ by dsimp only [F, u]; rw [LinearMap.sub_apply, hR4]; fin_cases m <;> simp
  exact stab62Subalg_le_of_row0_col0 u M (fun j ↦ by fin_cases j <;> assumption)
    (fun i ↦ by fin_cases i <;> assumption) hF66 hF67 hF76 hF77

private theorem w2Full_char3_mulAlg_eq_stab62 (h3 : (3 : R) = 0) :
    (mulAlg R (W2Full R)).toSubmodule = (stab62Subalg (w2FullChar3Basis R)).toSubmodule := by
  refine le_antisymm ?_ (w2Full_char3_stab62_le_mulAlg h3)
  intro T hT
  rw [Subalgebra.mem_toSubmodule, mem_stab62Subalg_iff, ← w2FullChar3Ideal_eq_span_u67]
  exact fun x hx ↦ apply_mem_of_mem_mulAlg (w2FullChar3Ideal_isTwoSidedIdeal h3) hT hx

/-- When $3R = 0$, $T \in \mathcal{M}(W(2)_R)$ if and only if $T$ preserves
`w2FullChar3Ideal R`. -/
theorem w2Full_char3_mem_mulAlg_iff (h3 : (3 : R) = 0) (T : Module.End R (W2Full R)) :
    T ∈ mulAlg R (W2Full R) ↔ ∀ x ∈ w2FullChar3Ideal R, T x ∈ w2FullChar3Ideal R := by
  have h := SetLike.ext_iff.mp (w2Full_char3_mulAlg_eq_stab62 h3) T
  simpa only [Subalgebra.mem_toSubmodule, NonUnitalSubalgebra.mem_toSubmodule,
    mem_stab62Subalg_iff, w2FullChar3Ideal_eq_span_u67] using h

/-- When $3R = 0$, $\mathcal{M}(W(2)_R) = \mathcal{M}_1(W(2)_R)$. -/
theorem w2Full_char3_mem_mulAlg_iff_unital (h3 : (3 : R) = 0) (T : Module.End R (W2Full R)) :
    T ∈ mulAlg R (W2Full R) ↔ T ∈ unitalMulAlg R (W2Full R) :=
  ⟨mem_unitalMulAlg_of_mem_mulAlg, fun hT ↦ (w2Full_char3_mem_mulAlg_iff h3 T).mpr fun _ hx ↦
    apply_mem_of_mem_unitalMulAlg (w2FullChar3Ideal_isTwoSidedIdeal h3) hT hx⟩

/-- When $\mathrm{char}(\mathbb{F}) = 3$,
$\dim_{\mathbb{F}} \mathcal{M}(W(2)_{\mathbb{F}}) = 52$. -/
theorem w2Full_char3_finrank_mulAlg {F : Type*} [Field F] (h3 : (3 : F) = 0) :
    Module.finrank F (mulAlg F (W2Full F)) = 52 := by
  change Module.finrank F (mulAlg F (W2Full F)).toSubmodule = 52
  rw [w2Full_char3_mulAlg_eq_stab62 h3]; exact finrank_stab62Subalg (w2FullChar3Basis F)

/-- Explicit $52$-element spanning set of $\mathcal{M}(W(2)_{\mathbb{F}})$ in characteristic $3$
matching the basis listed in the proof of Theorem `\label{norbacne}` Case (C). -/
theorem w2Full_char3_mulAlg_eq_span_explicit {F : Type*} [Field F] (h3 : (3 : F) = 0) :
    (mulAlg F (W2Full F)).toSubmodule = Submodule.span F
      {T : Module.End F (W2Full F) |
        (∃ i ∈ ({1, 3, 6, 7} : Finset (Fin 8)), ∃ j : Fin 8,
          T = basisMatrixUnit (w2FullBasis F) i j) ∨
        (∃ ab ∈ ({(0, 4), (2, 5), (4, 4), (5, 5)} : Finset (Fin 8 × Fin 8)),
          ∃ ij ∈ ({(0, 4), (2, 5)} : Finset (Fin 8 × Fin 8)),
          T = basisMatrixUnit (w2FullBasis F) ab.1 ij.1 +
            basisMatrixUnit (w2FullBasis F) ab.2 ij.2) ∨
        (∃ ab ∈ ({(0, 4), (2, 5)} : Finset (Fin 8 × Fin 8)),
          ∃ i ∈ ({1, 3, 4, 5, 6, 7} : Finset (Fin 8)),
          T = basisMatrixUnit (w2FullBasis F) ab.1 i -
            basisMatrixUnit (w2FullBasis F) ab.2 i)} := by
  let E := basisMatrixUnit (w2FullBasis F)
  let S : Set (Module.End F (W2Full F)) :=
    {T | (∃ i ∈ ({1, 3, 6, 7} : Finset (Fin 8)), ∃ j, T = E i j) ∨
      (∃ ab ∈ ({(0, 4), (2, 5), (4, 4), (5, 5)} : Finset (Fin 8 × Fin 8)),
        ∃ ij ∈ ({(0, 4), (2, 5)} : Finset (Fin 8 × Fin 8)), T = E ab.1 ij.1 + E ab.2 ij.2) ∨
      (∃ ab ∈ ({(0, 4), (2, 5)} : Finset (Fin 8 × Fin 8)),
        ∃ i ∈ ({1, 3, 4, 5, 6, 7} : Finset (Fin 8)), T = E ab.1 i - E ab.2 i)}
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [w2Full_char3_mulAlg_eq_stab62 h3, stab62Subalg_eq_span, Submodule.span_le]
    let u := w2FullChar3Basis F; let Fb := basisEndUnit u
    let colE : Fin 8 → Fin 8 → Module.End F (W2Full F) := fun c x ↦ match x with
      | ⟨0, _⟩ => E c 0 | ⟨1, _⟩ => E c 1 | ⟨2, _⟩ => E c 2 | ⟨3, _⟩ => E c 3
      | ⟨4, _⟩ => E c 6 | ⟨5, _⟩ => E c 7 | ⟨6, _⟩ => E c 0 + E c 4 | ⟨7, _⟩ => E c 2 + E c 5
    have hcolE_u : ∀ c b m : Fin 8, colE c b (w2FullBasis F m) = if m = c then u b else 0 := by
      intro c b m; fin_cases b <;> dsimp only [colE, u] <;>
        simp [w2FullChar3Basis_apply, E, basisMatrixUnit_apply] <;>
        split_ifs <;> simp
    have hcolE_mem : ∀ c ∈ ({1, 3, 6, 7} : Finset (Fin 8)), ∀ b : Fin 8,
        colE c b ∈ Submodule.span F S := fun c hc b ↦ by
      have h1 : ∀ j, E c j ∈ Submodule.span F S := fun j ↦
        Submodule.subset_span (Or.inl ⟨c, hc, j, rfl⟩)
      fin_cases b
      exacts [h1 0, h1 1, h1 2, h1 3, h1 6, h1 7, Submodule.add_mem _ (h1 0) (h1 4),
        Submodule.add_mem _ (h1 2) (h1 5)]
    have hS2 : ∀ ab ∈ ({(0, 4), (2, 5), (4, 4), (5, 5)} : Finset (Fin 8 × Fin 8)),
        ∀ ij ∈ ({(0, 4), (2, 5)} : Finset (Fin 8 × Fin 8)),
        E ab.1 ij.1 + E ab.2 ij.2 ∈ Submodule.span F S :=
      fun ab hab ij hij ↦ Submodule.subset_span (Or.inr (Or.inl ⟨ab, hab, ij, hij, rfl⟩))
    have hS3 : ∀ ab ∈ ({(0, 4), (2, 5)} : Finset (Fin 8 × Fin 8)),
        ∀ i ∈ ({1, 3, 4, 5, 6, 7} : Finset (Fin 8)),
        E ab.1 i - E ab.2 i ∈ Submodule.span F S :=
      fun ab hab i hi ↦ Submodule.subset_span (Or.inr (Or.inr ⟨ab, hab, i, hi, rfl⟩))
    have hFc : ∀ c, Fb c = (match c.1 with
        | 0 => fun b ↦ colE 0 b - colE 4 b | 1 => colE 1 | 2 => fun b ↦ colE 2 b - colE 5 b
        | 3 => colE 3 | 4 => colE 6 | 5 => colE 7 | 6 => colE 4 | 7 => colE 5 | _ => 0) := by
      intro c; refine funext fun b ↦ u.ext fun m ↦ ?_
      dsimp only [Fb]; rw [basisEndUnit_apply]
      fin_cases c <;>
        (dsimp only; conv_rhs => rw [w2FullChar3Basis_apply]) <;>
        fin_cases m <;> simp [hcolE_u]
    have hmemS2 : ∀ a d : Fin 8, (a, d) ∈ ({(0, 4), (2, 5)} : Finset (Fin 8 × Fin 8)) →
        (a, d) ∈ ({(0, 4), (2, 5), (4, 4), (5, 5)} : Finset (Fin 8 × Fin 8)) := fun a d had ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at had ⊢
      rcases had with h | h <;> simp [h]
    have hrow02 : ∀ a d : Fin 8, (a, d) ∈ ({(0, 4), (2, 5)} : Finset (Fin 8 × Fin 8)) →
        (d, d) ∈ ({(0, 4), (2, 5), (4, 4), (5, 5)} : Finset (Fin 8 × Fin 8)) →
        ∀ b : Fin 8, colE a b - colE d b ∈ Submodule.span F S := fun a d had hdd b ↦ by
      have had' := hmemS2 a d had
      fin_cases b
      · rw [show colE a 0 - colE d 0 = (E a 0 + E d 4) - (E d 0 + E d 4) by dsimp [colE]; abel]
        exact Submodule.sub_mem _ (hS2 (a, d) had' (0, 4) (by simp))
          (hS2 (d, d) hdd (0, 4) (by simp))
      · exact hS3 (a, d) had 1 (by simp)
      · rw [show colE a 2 - colE d 2 = (E a 2 + E d 5) - (E d 2 + E d 5) by dsimp [colE]; abel]
        exact Submodule.sub_mem _ (hS2 (a, d) had' (2, 5) (by simp))
          (hS2 (d, d) hdd (2, 5) (by simp))
      · exact hS3 (a, d) had 3 (by simp)
      · exact hS3 (a, d) had 6 (by simp)
      · exact hS3 (a, d) had 7 (by simp)
      · rw [show colE a 6 - colE d 6 = (E a 0 + E d 4) - (E d 0 + E d 4) + (E a 4 - E d 4) by
            dsimp [colE]; abel]
        exact Submodule.add_mem _ (Submodule.sub_mem _
          (hS2 (a, d) had' (0, 4) (by simp)) (hS2 (d, d) hdd (0, 4) (by simp)))
          (hS3 (a, d) had 4 (by simp))
      · rw [show colE a 7 - colE d 7 = (E a 2 + E d 5) - (E d 2 + E d 5) + (E a 5 - E d 5) by
            dsimp [colE]; abel]
        exact Submodule.add_mem _ (Submodule.sub_mem _
          (hS2 (a, d) had' (2, 5) (by simp)) (hS2 (d, d) hdd (2, 5) (by simp)))
          (hS3 (a, d) had 5 (by simp))
    rintro _ ⟨⟨⟨a, b⟩, hab⟩, rfl⟩; change Fb a b ∈ Submodule.span F S; rw [hFc a]
    fin_cases a
    · exact hrow02 0 4 (by simp) (by simp) b
    · exact hcolE_mem 1 (by simp) b
    · exact hrow02 2 5 (by simp) (by simp) b
    · exact hcolE_mem 3 (by simp) b
    · exact hcolE_mem 6 (by simp) b
    · exact hcolE_mem 7 (by simp) b
    · have hb : b = 6 ∨ b = 7 := by dsimp at hab; omega
      rcases hb with rfl | rfl <;> [exact hS2 (4, 4) (by simp) (0, 4) (by simp);
        exact hS2 (4, 4) (by simp) (2, 5) (by simp)]
    · have hb : b = 6 ∨ b = 7 := by dsimp at hab; omega
      rcases hb with rfl | rfl <;> [exact hS2 (5, 5) (by simp) (0, 4) (by simp);
        exact hS2 (5, 5) (by simp) (2, 5) (by simp)]
  · rintro T hT; change T ∈ mulAlg F (W2Full F); rw [w2Full_char3_mem_mulAlg_iff h3]
    have hbasis : T (w2FullBasis F 0 + w2FullBasis F 4) ∈ w2FullChar3Ideal F ∧
        T (w2FullBasis F 2 + w2FullBasis F 5) ∈ w2FullChar3Ideal F := by
      rcases hT with ⟨i, hi, j, rfl⟩ | ⟨ab, hab, ij, hij, rfl⟩ | ⟨ab, hab, i, hi, rfl⟩
      · fin_cases hi <;> simp
      · have hab' : ab = (0, 4) ∨ ab = (2, 5) ∨ ab = (4, 4) ∨ ab = (5, 5) := by simpa using hab
        have hij' : ij = (0, 4) ∨ ij = (2, 5) := by simpa using hij
        rcases hab' with rfl | rfl | rfl | rfl <;> rcases hij' with rfl | rfl <;>
          simp only [LinearMap.add_apply, map_add, basisMatrixUnit_apply, Fin.reduceEq,
            ↓reduceIte, zero_add, add_zero, w2FullChar3Ideal_def] <;>
          first | exact ⟨Submodule.subset_span (by simp), Submodule.zero_mem _⟩ |
            exact ⟨Submodule.zero_mem _, Submodule.subset_span (by simp)⟩
      · have hab' : ab = (0, 4) ∨ ab = (2, 5) := by simpa using hab
        rcases hab' with rfl | rfl <;> simp
    intro x hx; rw [w2FullChar3Ideal_def, Submodule.mem_span_pair] at hx
    rcases hx with ⟨c₁, c₂, rfl⟩; rw [map_add, map_smul, map_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hbasis.1) (Submodule.smul_mem _ _ hbasis.2)

/-- The $12$ trace-orthogonal radical generators of $\mathcal{M}(W(2)_{\mathbb{F}})$ in
characteristic $3$. -/
noncomputable def w2FullChar3RadGen (F : Type*) [Field F] (k : Fin 12) : Module.End F (W2Full F) :=
  let E := basisMatrixUnit (w2FullBasis F)
  match k.1 with
  | 0 => E 1 0 + E 1 4 | 1 => E 1 2 + E 1 5 | 2 => E 3 0 + E 3 4 | 3 => E 3 2 + E 3 5
  | 4 => E 6 0 + E 6 4 | 5 => E 6 2 + E 6 5 | 6 => E 7 0 + E 7 4 | 7 => E 7 2 + E 7 5
  | 8 => E 0 0 + E 0 4 - E 4 0 + (2 : F) • E 4 4 | 9 => E 0 2 + E 0 5 - E 4 2 + (2 : F) • E 4 5
  | 10 => E 2 0 + E 2 4 - E 5 0 + (2 : F) • E 5 4 | 11 => E 2 2 + E 2 5 - E 5 2 + (2 : F) • E 5 5
  | _ => 0

private def char3RadPair : Fin 12 → Fin 6 × Fin 2
  | ⟨0, _⟩ => (1, 0) | ⟨1, _⟩ => (1, 1) | ⟨2, _⟩ => (3, 0) | ⟨3, _⟩ => (3, 1)
  | ⟨4, _⟩ => (4, 0) | ⟨5, _⟩ => (4, 1) | ⟨6, _⟩ => (5, 0) | ⟨7, _⟩ => (5, 1)
  | ⟨8, _⟩ => (0, 0) | ⟨9, _⟩ => (0, 1) | ⟨10, _⟩ => (2, 0) | ⟨11, _⟩ => (2, 1)

private theorem w2FullChar3RadGen_eq_rad62Gen {F : Type*} [Field F] (h3 : (3 : F) = 0) :
    Set.range (w2FullChar3RadGen F) = Set.range (rad62Gen (w2FullChar3Basis F)) := by
  let u := w2FullChar3Basis F
  have h2c : (2 : F) = -1 := by linear_combination h3
  have hmatch : ∀ k : Fin 12, w2FullChar3RadGen F k = rad62Gen u (char3RadPair k) := fun k ↦
    u.ext fun m ↦ by
      rw [rad62Gen_apply, basisEndUnit_apply]
      fin_cases k <;> fin_cases m <;>
        simp [w2FullChar3RadGen, char3RadPair, u, w2FullChar3Basis_apply, basisMatrixUnit_apply,
          h2c]
  ext T; simp only [Set.mem_range]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨char3RadPair k, hk ▸ (hmatch k).symm⟩, fun ⟨⟨i, j⟩, hp⟩ ↦ ?_⟩
  have hsurj : ∃ k : Fin 12, char3RadPair k = (i, j) := by
    fin_cases i <;> fin_cases j <;> simp only [char3RadPair]
    exacts [⟨8, rfl⟩, ⟨9, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨10, rfl⟩, ⟨11, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩,
      ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]
  obtain ⟨k, hk⟩ := hsurj; exact ⟨k, hp ▸ hk ▸ hmatch k⟩

/-- In characteristic $3$, $T \in \mathcal{M}_1(W(2)_{\mathbb{F}})$ lies in the trace-bilinear
radical if and only if $T$ lies in the span of `w2FullChar3RadGen F`. -/
theorem w2Full_char3_mem_traceBilinRadical_iff {F : Type*} [Field F] (h3 : (3 : F) = 0)
    (T : unitalMulAlg F (W2Full F)) :
    T ∈ traceBilinRadical F (W2Full F) (unitalMulAlg F (W2Full F)) ↔
      T.1 ∈ Submodule.span F (Set.range (w2FullChar3RadGen F)) :=
  w2Full_stab62_mem_traceBilinRadical_iff (w2FullChar3Basis F) (w2FullChar3RadGen_eq_rad62Gen h3)
    (w2Full_char3_mulAlg_eq_stab62 h3) (w2Full_char3_mem_mulAlg_iff_unital h3) T

/-- Over any commutative ring `R` with $3R = 0$, every $R$-algebra automorphism
$\theta \in \mathrm{Aut}_R(W(2)_R)$ preserves the $2$-dimensional ideal `w2FullChar3Ideal R`. -/
theorem w2FullChar3Ideal_mem_aut_iff (h3 : (3 : R) = 0) (θ : NonUnitalAlgAut R (W2Full R))
    (y : W2Full R) : θ y ∈ w2FullChar3Ideal R ↔ y ∈ w2FullChar3Ideal R := by
  let u := w2FullChar3Basis R; have heq := w2Full_char3_mulAlg_eq_stab62 h3
  rw [w2FullChar3Ideal_eq_span_u67, rad62_image_eq_span_u67 u, rad62_image_eq_span_u67 u]
  constructor
  · rintro ⟨T, hT, x, hx⟩
    refine ⟨(θ⁻¹).toEquiv.toLinearEquiv.conj T, w2Full_conj_rad_of_aut u heq θ⁻¹ hT, θ⁻¹ x, ?_⟩
    simp only [LinearEquiv.conj_apply_apply, NonUnitalAlgEquiv.toLinearEquiv_apply,
      NonUnitalAlgEquiv.toLinearEquiv_symm_apply]
    change θ⁻¹ (T (θ (θ⁻¹ x))) = y; rw [θ.apply_inv_apply, hx, θ.inv_apply_apply]
  · rintro ⟨T, hT, x, rfl⟩
    refine ⟨θ.toEquiv.toLinearEquiv.conj T, w2Full_conj_rad_of_aut u heq θ hT, θ x, ?_⟩
    simp only [LinearEquiv.conj_apply_apply, NonUnitalAlgEquiv.toLinearEquiv_apply,
      NonUnitalAlgEquiv.toLinearEquiv_symm_apply]
    change θ (T (θ.toEquiv.symm (θ.toEquiv x))) = θ (T x); rw [θ.toEquiv.symm_apply_apply]

/-- Over any commutative ring `R` with $3R = 0$, every $R$-algebra automorphism
$\theta \in \mathrm{Aut}_R(W(2)_R)$ satisfies $\theta(I_3) = I_3$. -/
theorem w2FullChar3Ideal_map_aut_eq (h3 : (3 : R) = 0) (θ : NonUnitalAlgAut R (W2Full R)) :
    Submodule.map (θ.toEquiv.toLinearEquiv : W2Full R →ₗ[R] W2Full R) (w2FullChar3Ideal R) =
      w2FullChar3Ideal R := by
  ext y; simp only [Submodule.mem_map]
  exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ (w2FullChar3Ideal_mem_aut_iff h3 θ _).mpr hx,
    fun hy ↦ ⟨θ⁻¹ y, (w2FullChar3Ideal_mem_aut_iff h3 θ (θ⁻¹ y)).mp (by simpa using hy),
      θ.apply_inv_apply y⟩⟩

/-- Bundled Theorem `\label{norbacne}` Case (C) over a field `F` of characteristic $3$:
$I_3 = \mathbb{F}(e_1 + e_5) \oplus \mathbb{F}(e_3 + e_6)$ is a $2$-dimensional two-sided ideal,
$\dim \mathcal{M}(W(2)) = 52$, $\mathcal{M}(W(2))$ has a $12$-dimensional square-zero
trace/Jacobson radical $\mathcal{M}^\perp$ with $\mathcal{M}^\perp \cdot W(2) = I_3$. -/
theorem w2Full_char3_structure {F : Type*} [Field F] (h3 : (3 : F) = 0) :
    IsTwoSidedIdealSubmodule F (w2FullChar3Ideal F) ∧
    Module.finrank F (w2FullChar3Ideal F) = 2 ∧
    Module.finrank F (mulAlg F (W2Full F)) = 52 ∧
    (1 : Module.End F (W2Full F)) ∈ mulAlg F (W2Full F) ∧
    (Module.finrank F (traceBilinRadical F (W2Full F) (unitalMulAlg F (W2Full F))) = 12 ∧
      (∀ T, T ∈ traceBilinRadical F (W2Full F) (unitalMulAlg F (W2Full F)) ↔
        T.1 ∈ Submodule.span F (Set.range (w2FullChar3RadGen F))) ∧
      (∀ S T : traceBilinRadical F (W2Full F) (unitalMulAlg F (W2Full F)), S.1.1 * T.1.1 = 0) ∧
      (∀ y : W2Full F, y ∈ w2FullChar3Ideal F ↔
        ∃ T ∈ traceBilinRadical F (W2Full F) (unitalMulAlg F (W2Full F)),
          ∃ x : W2Full F, T.1 x = y) ∧
      (∀ T : mulAlg F (W2Full F), T ∈ TauCeti.nonUnitalJacobson F (mulAlg F (W2Full F)) ↔
        ⟨T.1, mem_unitalMulAlg_of_mem_mulAlg T.2⟩ ∈
          traceBilinRadical F (W2Full F) (unitalMulAlg F (W2Full F)))) := by
  have hsum := w2Full_stab62_rad_summary (w2FullChar3Basis F) w2FullChar3Ideal_eq_span_u67
    (w2FullChar3RadGen_eq_rad62Gen h3) (w2Full_char3_mulAlg_eq_stab62 h3)
    (w2Full_char3_mem_mulAlg_iff_unital h3) (w2Full_char3_mem_traceBilinRadical_iff h3)
  have hdim2 : Module.finrank F (w2FullChar3Ideal F) = 2 :=
    finrank_span_pair_of_coords 0 2 (by simp) (by simp) (by simp) (by simp)
  exact ⟨w2FullChar3Ideal_isTwoSidedIdeal h3, hdim2, w2Full_char3_finrank_mulAlg h3,
    w2Full_char3_one_mem_mulAlg h3, hsum.1, w2Full_char3_mem_traceBilinRadical_iff h3,
    hsum.2.1, hsum.2.2.1, hsum.2.2.2⟩

end CharThree

end Papers.arxiv_2301_00388
