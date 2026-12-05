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
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2301_00388.KantorAlgebras
public import TauCeti.RingTheory.Jacobson.NonUnital

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Section 2.3 (Case A & Shared Stabilizer): Multiplication Algebra of $W(2)$

Formalization of Subsection 2.3 of *Conservative algebras of $2$-dimensional algebras, V*
(`arXiv:2301.00388v1`, lines 1385–1564) by Ivan Kaygorodov, Dolores Martín Barquero, and Cándido
Martín González: $8 \times 8$ multiplication table of $W(2)_R$, Case (A) ($\mathrm{char}(\mathbb{F})
\neq 2, 3$), and the shared $(6 + 2)$ stabilizer/radical machinery used in Cases (B) and (C).

## Main declarations

- `Papers.arxiv_2301_00388.w2Full_e_mul_e`: $8 \times 8$ multiplication table of $W(2)_R$.
- `Papers.arxiv_2301_00388.w2Full_mulAlg_eq_top_and_isSimple`: Theorem `\label{norbacne}`
  Case (A) ($\mathrm{char}(\mathbb{F}) \neq 2, 3$).
- `Papers.arxiv_2301_00388.stab62Subalg`, `Papers.arxiv_2301_00388.rad62Gen`,
  `Papers.arxiv_2301_00388.stab62QuotAlgHom`: shared $(6 + 2)$ stabilizer/radical API for
  characteristic $2$ and $3$.
-/

public section

namespace Papers.arxiv_2301_00388

open NonAssocAlgebra

/-- Componentwise extensionality for elements of `W2Full R`. -/
theorem w2Full_ext8 {R : Type*} [CommRing R] {x y : W2Full R}
    (h0 : x.toFun 0 = y.toFun 0) (h1 : x.toFun 1 = y.toFun 1) (h2 : x.toFun 2 = y.toFun 2)
    (h3 : x.toFun 3 = y.toFun 3) (h4 : x.toFun 4 = y.toFun 4) (h5 : x.toFun 5 = y.toFun 5)
    (h6 : x.toFun 6 = y.toFun 6) (h7 : x.toFun 7 = y.toFun 7) :
    x = y := by ext k; fin_cases k <;> assumption

/-! ### 1. The $8 \times 8$ multiplication table of $W(2)_R$ -/

section MulTable

private noncomputable def w2FullMulTable (R : Type*) [CommRing R] (i j : Fin 8) : W2Full R :=
  match i.1, j.1 with
  | 0, 0 => -w2FullBasis R 0 | 0, 1 => (-3 : R) • w2FullBasis R 1 | 0, 2 => w2FullBasis R 2
  | 0, 3 => (3 : R) • w2FullBasis R 3 | 0, 4 => -w2FullBasis R 4 | 0, 5 => w2FullBasis R 5
  | 0, 6 => w2FullBasis R 6 | 0, 7 => -w2FullBasis R 7
  | 1, 0 => (3 : R) • w2FullBasis R 1 | 1, 2 => (2 : R) • w2FullBasis R 0
  | 1, 3 => w2FullBasis R 2 | 1, 5 => -w2FullBasis R 4 | 1, 6 => w2FullBasis R 7
  | 2, 0 => (-2 : R) • w2FullBasis R 2 | 2, 1 => -w2FullBasis R 0
  | 2, 2 => (-3 : R) • w2FullBasis R 3 | 2, 4 => w2FullBasis R 5 | 2, 7 => -w2FullBasis R 6
  | 4, 0 => (-2 : R) • w2FullBasis R 0 | 4, 1 => (-3 : R) • w2FullBasis R 1
  | 4, 2 => -w2FullBasis R 2 | 4, 4 => (-2 : R) • w2FullBasis R 4
  | 4, 5 => -w2FullBasis R 5 | 4, 6 => -w2FullBasis R 6 | 4, 7 => (-2 : R) • w2FullBasis R 7
  | 5, 0 => (2 : R) • w2FullBasis R 2 | 5, 1 => w2FullBasis R 0
  | 5, 2 => (3 : R) • w2FullBasis R 3 | 5, 4 => -w2FullBasis R 5 | 5, 7 => w2FullBasis R 6
  | 6, 0 => (2 : R) • w2FullBasis R 2 | 6, 1 => w2FullBasis R 0
  | 6, 2 => (3 : R) • w2FullBasis R 3 | 6, 4 => -w2FullBasis R 5 | 6, 7 => w2FullBasis R 6
  | 7, 1 => w2FullBasis R 1 | 7, 2 => -w2FullBasis R 2
  | 7, 3 => (-2 : R) • w2FullBasis R 3 | 7, 5 => -w2FullBasis R 5 | 7, 6 => -w2FullBasis R 6
  | _, _ => 0

variable {R : Type*} [CommRing R]

private theorem w2Full_e0_mul (j : Fin 8) : w2FullBasis R 0 * w2FullBasis R j =
    w2FullMulTable R 0 j := by fin_cases j <;> apply w2Full_ext8 <;> simp [w2FullMulTable]

private theorem w2Full_e1_mul (j : Fin 8) : w2FullBasis R 1 * w2FullBasis R j =
    w2FullMulTable R 1 j := by fin_cases j <;> apply w2Full_ext8 <;> simp [w2FullMulTable]

private theorem w2Full_e2_mul (j : Fin 8) : w2FullBasis R 2 * w2FullBasis R j =
    w2FullMulTable R 2 j := by fin_cases j <;> apply w2Full_ext8 <;> simp [w2FullMulTable]

private theorem w2Full_e3_mul (j : Fin 8) : w2FullBasis R 3 * w2FullBasis R j =
    w2FullMulTable R 3 j := by apply w2Full_ext8 <;> simp [w2FullMulTable]

private theorem w2Full_e4_mul (j : Fin 8) : w2FullBasis R 4 * w2FullBasis R j =
    w2FullMulTable R 4 j := by fin_cases j <;> apply w2Full_ext8 <;> simp [w2FullMulTable]

private theorem w2Full_e5_mul (j : Fin 8) : w2FullBasis R 5 * w2FullBasis R j =
    w2FullMulTable R 5 j := by fin_cases j <;> apply w2Full_ext8 <;> simp [w2FullMulTable]

private theorem w2Full_e6_mul (j : Fin 8) : w2FullBasis R 6 * w2FullBasis R j =
    w2FullMulTable R 6 j := by fin_cases j <;> apply w2Full_ext8 <;> simp [w2FullMulTable]

private theorem w2Full_e7_mul (j : Fin 8) : w2FullBasis R 7 * w2FullBasis R j =
    w2FullMulTable R 7 j := by fin_cases j <;> apply w2Full_ext8 <;> simp [w2FullMulTable]

/-- The $8 \times 8$ multiplication table of $W(2)_R$ relative to `w2FullBasis R` over any
commutative unital ring `R`. -/
theorem w2Full_e_mul_e (i j : Fin 8) :
    w2FullBasis R i * w2FullBasis R j =
      match i.1, j.1 with
      | 0, 0 => -w2FullBasis R 0 | 0, 1 => (-3 : R) • w2FullBasis R 1 | 0, 2 => w2FullBasis R 2
      | 0, 3 => (3 : R) • w2FullBasis R 3 | 0, 4 => -w2FullBasis R 4 | 0, 5 => w2FullBasis R 5
      | 0, 6 => w2FullBasis R 6 | 0, 7 => -w2FullBasis R 7
      | 1, 0 => (3 : R) • w2FullBasis R 1 | 1, 2 => (2 : R) • w2FullBasis R 0
      | 1, 3 => w2FullBasis R 2 | 1, 5 => -w2FullBasis R 4 | 1, 6 => w2FullBasis R 7
      | 2, 0 => (-2 : R) • w2FullBasis R 2 | 2, 1 => -w2FullBasis R 0
      | 2, 2 => (-3 : R) • w2FullBasis R 3 | 2, 4 => w2FullBasis R 5 | 2, 7 => -w2FullBasis R 6
      | 4, 0 => (-2 : R) • w2FullBasis R 0 | 4, 1 => (-3 : R) • w2FullBasis R 1
      | 4, 2 => -w2FullBasis R 2 | 4, 4 => (-2 : R) • w2FullBasis R 4
      | 4, 5 => -w2FullBasis R 5 | 4, 6 => -w2FullBasis R 6 | 4, 7 => (-2 : R) • w2FullBasis R 7
      | 5, 0 => (2 : R) • w2FullBasis R 2 | 5, 1 => w2FullBasis R 0
      | 5, 2 => (3 : R) • w2FullBasis R 3 | 5, 4 => -w2FullBasis R 5 | 5, 7 => w2FullBasis R 6
      | 6, 0 => (2 : R) • w2FullBasis R 2 | 6, 1 => w2FullBasis R 0
      | 6, 2 => (3 : R) • w2FullBasis R 3 | 6, 4 => -w2FullBasis R 5 | 6, 7 => w2FullBasis R 6
      | 7, 1 => w2FullBasis R 1 | 7, 2 => -w2FullBasis R 2
      | 7, 3 => (-2 : R) • w2FullBasis R 3 | 7, 5 => -w2FullBasis R 5 | 7, 6 => -w2FullBasis R 6
      | _, _ => 0 := by
  change w2FullBasis R i * w2FullBasis R j = w2FullMulTable R i j
  fin_cases i
  exacts [w2Full_e0_mul j, w2Full_e1_mul j, w2Full_e2_mul j, w2Full_e3_mul j,
    w2Full_e4_mul j, w2Full_e5_mul j, w2Full_e6_mul j, w2Full_e7_mul j]

end MulTable

/-! ### 2. Theorem `\label{norbacne}` Case (A): $\mathrm{char}(\mathbb{F}) \neq 2, 3$ -/

section CharNeTwoThree

private theorem w2Full_basisLe_mulRight {F : Type*} [Field F] {i j k : Fin 8} {c : F}
    (hc : c ≠ 0) (hmul : w2FullBasis F i * w2FullBasis F j = c • w2FullBasis F k) :
    basisLe (w2FullBasis F) i k :=
  (basisLe_def (w2FullBasis F) i k).mpr ⟨c⁻¹ • LinearMap.mulRight F (w2FullBasis F j),
    SMulMemClass.smul_mem c⁻¹ (mulRight_mem_unitalMulAlg _), by
      rw [LinearMap.smul_apply, LinearMap.mulRight_apply, hmul, smul_smul, inv_mul_cancel₀ hc,
        one_smul]⟩

private theorem w2Full_basisLe_mulLeft {F : Type*} [Field F] {i j k : Fin 8} {c : F}
    (hc : c ≠ 0) (hmul : w2FullBasis F j * w2FullBasis F i = c • w2FullBasis F k) :
    basisLe (w2FullBasis F) i k :=
  (basisLe_def (w2FullBasis F) i k).mpr ⟨c⁻¹ • LinearMap.mulLeft F (w2FullBasis F j),
    SMulMemClass.smul_mem c⁻¹ (mulLeft_mem_unitalMulAlg _), by
      rw [LinearMap.smul_apply, LinearMap.mulLeft_apply, hmul, smul_smul, inv_mul_cancel₀ hc,
        one_smul]⟩

/-- When $\mathrm{char}(\mathbb{F}) \neq 2, 3$, the basis graph of $W(2)_{\mathbb{F}}$ relative
to `w2FullBasis F` is strongly connected. -/
theorem w2Full_stronglyConnected_of_ne_two_three {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) : ∀ i j : Fin 8, basisLe (w2FullBasis F) i j := by
  let b := w2FullBasis F; have h1n : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h04 := w2Full_basisLe_mulRight h1n (by simpa using w2Full_e_mul_e (R := F) 0 4)
  have h45 := w2Full_basisLe_mulRight h1n (by simpa using w2Full_e_mul_e (R := F) 4 5)
  have h56 := w2Full_basisLe_mulRight (c := (1 : F)) one_ne_zero
    (by simpa [one_smul] using w2Full_e_mul_e (R := F) 5 7)
  have h60 := w2Full_basisLe_mulRight (c := (1 : F)) one_ne_zero
    (by simpa [one_smul] using w2Full_e_mul_e (R := F) 6 1)
  have h62 := w2Full_basisLe_mulRight h2 (by simpa using w2Full_e_mul_e (R := F) 6 0)
  have h23 :=
    w2Full_basisLe_mulRight (neg_ne_zero.mpr h3) (by simpa using w2Full_e_mul_e (R := F) 2 2)
  have h32 := w2Full_basisLe_mulLeft (c := (1 : F)) one_ne_zero
    (by simpa [one_smul] using w2Full_e_mul_e (R := F) 1 3)
  have h20 := w2Full_basisLe_mulRight h1n (by simpa using w2Full_e_mul_e (R := F) 2 1)
  have h47 :=
    w2Full_basisLe_mulRight (neg_ne_zero.mpr h2) (by simpa using w2Full_e_mul_e (R := F) 4 7)
  have h71 := w2Full_basisLe_mulRight (c := (1 : F)) one_ne_zero
    (by simpa [one_smul] using w2Full_e_mul_e (R := F) 7 1)
  have h14 := w2Full_basisLe_mulRight h1n (by simpa using w2Full_e_mul_e (R := F) 1 5)
  have h05 := basisLe_trans b h04 h45; have h06 := basisLe_trans b h05 h56
  have h02 := basisLe_trans b h06 h62; have h07 := basisLe_trans b h04 h47
  have h50 := basisLe_trans b h56 h60; have h40 := basisLe_trans b h45 h50
  have h10 := basisLe_trans b h14 h40
  have hfrom0 : ∀ j : Fin 8, basisLe b 0 j := fun j ↦ by
    fin_cases j
    exacts [basisLe_refl b 0, basisLe_trans b h07 h71, h02, basisLe_trans b h02 h23,
      h04, h05, h06, h07]
  have hto0 : ∀ i : Fin 8, basisLe b i 0 := fun i ↦ by
    fin_cases i
    exacts [basisLe_refl b 0, h10, h20, basisLe_trans b h32 h20, h40, h50, h60,
      basisLe_trans b h71 h10]
  exact fun i j ↦ basisLe_trans b (hto0 i) (hfrom0 j)

private theorem matrixUnit_col_closure {F A ι : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [SMulCommClass F A A] [IsScalarTower F A A] (b : Module.Basis ι F A)
    [DecidableEq ι] (hsc : ∀ i j : ι, basisLe b i j) {i j : ι}
    (hij : basisMatrixUnit b i j ∈ mulAlg F A) (k : ι) : basisMatrixUnit b i k ∈ mulAlg F A := by
  obtain ⟨T, hT, hTjk⟩ := (basisLe_def b j k).mp (hsc j k)
  have hcomp : T * basisMatrixUnit b i j = basisMatrixUnit b i k := by
    apply b.ext; intro m; rw [mul_apply_eq_comp, basisMatrixUnit_apply, basisMatrixUnit_apply]
    split_ifs <;> [exact hTjk; exact map_zero T]
  exact hcomp ▸ mul_mem_mulAlg_of_unital_left hT hij

private theorem w2Full_basisMatrixUnit_apply (F : Type*) [Field F] (i j m : Fin 8) :
    basisMatrixUnit (w2FullBasis F) i j (w2FullBasis F m) =
      if m.1 = i.1 then w2FullBasis F j else 0 := by
  rw [basisMatrixUnit_apply]; simp only [Fin.ext_iff]

private theorem w2Full_charNe_ops1 (F : Type*) [Field F] :
    let L := fun i : Fin 8 ↦ LinearMap.mulLeft F (w2FullBasis F i)
    let R := fun i : Fin 8 ↦ LinearMap.mulRight F (w2FullBasis F i)
    let E := basisMatrixUnit (w2FullBasis F)
    L 7 * L 6 * L 7 = (6 : F) • E 2 3 ∧ R 6 * R 6 = -E 1 6 ∧
      L 6 * L 6 = (6 : F) • E 0 3 + (2 : F) • E 1 2 ∧
      L 1 * L 1 = (6 : F) • E 2 1 + (2 : F) • E 3 0 := by
  intro L R E; refine ⟨?_, ?_, ?_, ?_⟩ <;> refine (w2FullBasis F).ext fun m ↦ ?_
  all_goals
    fin_cases m <;> dsimp only [L, R, E] <;>
      simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
        w2Full_basisMatrixUnit_apply, w2Full_e_mul_e, Fin.isValue, Fin.coe_ofNat_eq_mod,
        Nat.reduceMod, mul_smul_comm, mul_neg, neg_mul, smul_smul, smul_zero, neg_zero, mul_zero,
        zero_mul] <;>
      norm_num

private theorem w2Full_charNe_ops2 (F : Type*) [Field F] :
    let L := fun i : Fin 8 ↦ LinearMap.mulLeft F (w2FullBasis F i)
    let R := fun i : Fin 8 ↦ LinearMap.mulRight F (w2FullBasis F i)
    let E := basisMatrixUnit (w2FullBasis F)
    L 1 * R 3 = (3 : F) • E 0 2 + (2 : F) • E 1 0 - (2 : F) • E 7 2 ∧
      L 1 * R 5 = -E 0 4 + E 4 4 + E 7 4 ∧
      L 1 = (3 : F) • E 0 1 + (2 : F) • E 2 0 + E 3 2 - E 5 4 + E 6 7 := by
  intro L R E; refine ⟨?_, ?_, ?_⟩ <;> refine (w2FullBasis F).ext fun m ↦ ?_
  all_goals
    fin_cases m <;> dsimp only [L, R, E] <;>
      simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
        w2Full_basisMatrixUnit_apply, w2Full_e_mul_e, Fin.isValue, Fin.coe_ofNat_eq_mod,
        Nat.reduceMod, mul_smul_comm, mul_neg, neg_zero, mul_zero] <;>
      norm_num

/-- When $\mathrm{char}(\mathbb{F}) \neq 2, 3$,
$\mathcal{M}(W(2)_{\mathbb{F}}) = \mathrm{End}_{\mathbb{F}}(W(2)_{\mathbb{F}})$, and hence
$W(2)_{\mathbb{F}}$ is simple. -/
theorem w2Full_mulAlg_eq_top_and_isSimple {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) : mulAlg F (W2Full F) = ⊤ ∧ NonAssocAlgebra.IsSimple F (W2Full F) := by
  let b := w2FullBasis F; let E := basisMatrixUnit b; let M := mulAlg F (W2Full F)
  let L := fun i : Fin 8 ↦ LinearMap.mulLeft F (b i)
  let R := fun i : Fin 8 ↦ LinearMap.mulRight F (b i)
  have hsc := w2Full_stronglyConnected_of_ne_two_three h2 h3
  have h6 : (6 : F) ≠ 0 := by rw [show (6 : F) = 2 * 3 by ring]; exact mul_ne_zero h2 h3
  obtain ⟨hL767, hR66, hL66, hL11⟩ := w2Full_charNe_ops1 F
  obtain ⟨hL1R3, hL1R5, hL1⟩ := w2Full_charNe_ops2 F
  dsimp only at hL767 hR66 hL66 hL11 hL1R3 hL1R5 hL1
  have hE23 : E 2 3 ∈ M :=
    (by dsimp only [L, E, b]; rw [hL767, smul_smul, inv_mul_cancel₀ h6, one_smul] :
      (6 : F)⁻¹ • (L 7 * L 6 * L 7) = E 2 3) ▸ SMulMemClass.smul_mem _
      (mul_mem (mul_mem (mulLeft_mem_mulAlg _) (mulLeft_mem_mulAlg _)) (mulLeft_mem_mulAlg _))
  have hE16 : E 1 6 ∈ M := (by dsimp only [R, E, b]; rw [hR66, neg_neg] : -(R 6 * R 6) = E 1 6) ▸
    neg_mem (mul_mem (mulRight_mem_mulAlg _) (mulRight_mem_mulAlg _))
  have hE12 := matrixUnit_col_closure b hsc hE16 2
  have hE03 : E 0 3 ∈ M :=
    (by dsimp only [L, E, b]
        rw [hL66, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ h6, one_smul] :
      (6 : F)⁻¹ • (L 6 * L 6 - (2 : F) • E 1 2) = E 0 3) ▸ SMulMemClass.smul_mem _
      (sub_mem (mul_mem (mulLeft_mem_mulAlg _) (mulLeft_mem_mulAlg _))
        (SMulMemClass.smul_mem _ hE12))
  have hE21 := matrixUnit_col_closure b hsc hE23 1
  have hE30 : E 3 0 ∈ M :=
    (by dsimp only [L, E, b]
        rw [hL11, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h2, one_smul] :
      (2 : F)⁻¹ • (L 1 * L 1 - (6 : F) • E 2 1) = E 3 0) ▸ SMulMemClass.smul_mem _
      (sub_mem (mul_mem (mulLeft_mem_mulAlg _) (mulLeft_mem_mulAlg _))
        (SMulMemClass.smul_mem _ hE21))
  have hE02 := matrixUnit_col_closure b hsc hE03 2
  have hE10 := matrixUnit_col_closure b hsc hE16 0
  have hE72 : E 7 2 ∈ M :=
    (by rw [show L 1 * R 3 - (3 : F) • E 0 2 - (2 : F) • E 1 0 = (-2 : F) • E 7 2 by
          dsimp only [L, R, E, b]; rw [hL1R3]; module,
          smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr h2), one_smul] :
      (-2 : F)⁻¹ • (L 1 * R 3 - (3 : F) • E 0 2 - (2 : F) • E 1 0) = E 7 2) ▸
      SMulMemClass.smul_mem _ (sub_mem (sub_mem (mul_mem (mulLeft_mem_mulAlg _)
        (mulRight_mem_mulAlg _)) (SMulMemClass.smul_mem _ hE02)) (SMulMemClass.smul_mem _ hE10))
  have hE04 := matrixUnit_col_closure b hsc hE03 4; have hE74 := matrixUnit_col_closure b hsc hE72 4
  have hE44 : E 4 4 ∈ M := (by dsimp only [L, R, E, b]; rw [hL1R5]; abel :
      L 1 * R 5 + E 0 4 - E 7 4 = E 4 4) ▸
    sub_mem (add_mem (mul_mem (mulLeft_mem_mulAlg _) (mulRight_mem_mulAlg _)) hE04) hE74
  have hE01 := matrixUnit_col_closure b hsc hE03 1; have hE20 := matrixUnit_col_closure b hsc hE23 0
  have hE32 := matrixUnit_col_closure b hsc hE30 2
  have h6578 : -E 5 4 + E 6 7 ∈ M := (by dsimp only [L, E, b]; rw [hL1]; abel :
      L 1 - (3 : F) • E 0 1 - (2 : F) • E 2 0 - E 3 2 = -E 5 4 + E 6 7) ▸
    sub_mem (sub_mem (sub_mem (mulLeft_mem_mulAlg _) (SMulMemClass.smul_mem _ hE01))
      (SMulMemClass.smul_mem _ hE20)) hE32
  have hE77 := matrixUnit_col_closure b hsc hE72 7
  have hE67 : E 6 7 ∈ M := (by simp only [E, mul_add, mul_neg, basisMatrixUnit_mul]; simp :
      E 7 7 * (-E 5 4 + E 6 7) = E 6 7) ▸ mul_mem hE77 h6578
  have hE54 : E 5 4 ∈ M := (by abel : E 6 7 - (-E 5 4 + E 6 7) = E 5 4) ▸ sub_mem hE67 h6578
  have htop : M = ⊤ := mulAlg_eq_top_of_forall_exists_basisMatrixUnit b hsc fun i ↦ by
    fin_cases i
    exacts [⟨3, hE03⟩, ⟨6, hE16⟩, ⟨3, hE23⟩, ⟨0, hE30⟩, ⟨4, hE44⟩, ⟨4, hE54⟩, ⟨7, hE67⟩, ⟨2, hE72⟩]
  exact ⟨htop, isSimple_of_mulAlg_eq_top htop⟩

end CharNeTwoThree

/-! ### 3. Shared `(6 + 2)` stabilizer and radical machinery for characteristics $2$ and $3$ -/

section Stab62

/-- Matrix unit endomorphism sending `b i ↦ b j` and all other `b k ↦ 0`. -/
noncomputable def basisEndUnit {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [DecidableEq ι] (b : Module.Basis ι R M) (i j : ι) : Module.End R M :=
  b.constr R (fun k ↦ if k = i then b j else 0)

@[simp]
theorem basisEndUnit_apply {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [DecidableEq ι] (b : Module.Basis ι R M) (i j k : ι) :
    basisEndUnit b i j (b k) = if k = i then b j else 0 := by simp [basisEndUnit]

theorem basisEndUnit_mul {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [DecidableEq ι] (b : Module.Basis ι R M) (i j k l : ι) :
    basisEndUnit b k l * basisEndUnit b i j = if j = k then basisEndUnit b i l else 0 := by
  apply b.ext; intro m; rw [mul_apply_eq_comp, basisEndUnit_apply]; split_ifs <;> simp_all

private theorem linearIndependent_basisEndUnit {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Finite ι] [DecidableEq ι] (b : Module.Basis ι R M) :
    LinearIndependent R (fun p : ι × ι ↦ basisEndUnit b p.1 p.2) := by
  cases nonempty_fintype ι; rw [Fintype.linearIndependent_iff]; intro c hc p
  have hfun := congrArg (b.coord p.2) (LinearMap.congr_fun hc (b p.1))
  rw [LinearMap.sum_apply, LinearMap.zero_apply, map_sum, map_zero] at hfun
  simp only [LinearMap.smul_apply, map_smul, basisEndUnit_apply, smul_eq_mul] at hfun
  rw [Finset.sum_eq_single p (fun q _ hqp ↦ ?_) (fun hp ↦ absurd (Finset.mem_univ p) hp)] at hfun
  · simpa [b.coord_apply, b.repr_self] using hfun
  · by_cases h1 : p.1 = q.1
    · have h2 : q.2 ≠ p.2 := fun h2 ↦ hqp (Prod.ext h1.symm h2)
      simp [h1, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne h2.symm]
    · simp [h1]

private theorem end_eq_sum_basisEndUnit {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype ι] [DecidableEq ι] (u : Module.Basis ι R M) (T : Module.End R M) :
    T = ∑ i : ι, ∑ j : ι, u.repr (T (u i)) j • basisEndUnit u i j := by
  apply u.ext; intro m
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, basisEndUnit_apply, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  have hinner : (∑ j : ι, ∑ i : ι, if m = i then u.repr (T (u i)) j • u j else 0) =
      ∑ j : ι, u.repr (T (u m)) j • u j := Finset.sum_congr rfl fun _ _ ↦ by simp
  exact (u.sum_repr (T (u m))).symm.trans hinner.symm

private theorem mem_span_u67_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : Module.Basis (Fin 8) R M) (x : M) :
    x ∈ Submodule.span R {u 6, u 7} ↔ ∀ i : Fin 6, u.repr x (Fin.castAdd 2 i) = 0 := by
  rw [Submodule.mem_span_pair]; constructor
  · rintro ⟨a, b, rfl⟩ i
    have hi6 : Fin.castAdd 2 i ≠ (6 : Fin 8) := Fin.ext_iff.not.mpr (by simp; omega)
    have hi7 : Fin.castAdd 2 i ≠ (7 : Fin 8) := Fin.ext_iff.not.mpr (by simp; omega)
    simp [map_add, map_smul, u.repr_self, hi6, hi7]
  · intro h; refine ⟨u.repr x 6, u.repr x 7, u.repr.injective ?_⟩; ext k
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.smul_apply, Pi.add_apply,
      smul_eq_mul, u.repr_self, Finsupp.single_apply]
    by_cases hk : k.1 < 6
    · have h6 : (6 : Fin 8) ≠ k := Fin.ext_iff.not.mpr (by simp; omega)
      have h7 : (7 : Fin 8) ≠ k := Fin.ext_iff.not.mpr (by simp; omega)
      simp only [h6, h7, ↓reduceIte, mul_zero, add_zero]
      rw [show k = Fin.castAdd 2 ⟨k.1, hk⟩ from Fin.ext rfl, h ⟨k.1, hk⟩]
    · have hk67 : k = 6 ∨ k = 7 := by omega
      rcases hk67 with rfl | rfl <;> simp

/-- Subalgebra of endomorphisms stabilizing the span of the last two basis vectors `{u 6, u 7}`.
-/
def stab62Subalg {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : Module.Basis (Fin 8) R M) : Subalgebra R (Module.End R M) where
  carrier := {T | ∀ x ∈ Submodule.span R {u 6, u 7}, T x ∈ Submodule.span R {u 6, u 7}}
  zero_mem' _ _ := Submodule.zero_mem _
  add_mem' ha hb x hx := Submodule.add_mem _ (ha x hx) (hb x hx)
  one_mem' _ hx := hx; mul_mem' ha hb x hx := ha _ (hb x hx)
  algebraMap_mem' r x hx := by
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply]; exact Submodule.smul_mem _ r hx

@[simp]
theorem mem_stab62Subalg_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {u : Module.Basis (Fin 8) R M} {T : Module.End R M} :
    T ∈ stab62Subalg u ↔
      ∀ x ∈ Submodule.span R {u 6, u 7}, T x ∈ Submodule.span R {u 6, u 7} :=
  Iff.rfl

private abbrev StabIdx := {p : Fin 8 × Fin 8 // p.1.1 < 6 ∨ 6 ≤ p.2.1}

private theorem basisEndUnit_mem_stab62 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : Module.Basis (Fin 8) R M) {i j : Fin 8} (h : i.1 < 6 ∨ 6 ≤ j.1) :
    basisEndUnit u i j ∈ stab62Subalg u := fun x hx ↦ by
  have hx0 := (mem_span_u67_iff u x).mp hx; rw [← u.sum_repr x, map_sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_; simp only [map_smul, basisEndUnit_apply]
  split_ifs with hki
  · subst hki; rcases h with hi | hj
    · rw [show k = Fin.castAdd 2 ⟨k.1, hi⟩ from Fin.ext rfl, hx0 ⟨k.1, hi⟩, zero_smul]
      exact Submodule.zero_mem _
    · have hj67 : j = 6 ∨ j = 7 := by omega
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by rcases hj67 with rfl | rfl <;> simp))
  · rw [smul_zero]; exact Submodule.zero_mem _

/-- `stab62Subalg u` is spanned by the `52` basis endomorphisms `basisEndUnit u i j` with
`i < 6 ∨ 6 ≤ j`. -/
theorem stab62Subalg_eq_span {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : Module.Basis (Fin 8) R M) :
    (stab62Subalg u).toSubmodule =
      Submodule.span R (Set.range fun p : {p : Fin 8 × Fin 8 // p.1.1 < 6 ∨ 6 ≤ p.2.1} ↦
        basisEndUnit u p.1.1 p.1.2) := by
  refine le_antisymm (fun T hT ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [end_eq_sum_basisEndUnit u T]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hij : i.1 < 6 ∨ 6 ≤ j.1
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(i, j), hij⟩, rfl⟩)
    · push Not at hij; have hi67 : i = 6 ∨ i = 7 := by omega
      have hui : u i ∈ Submodule.span R {u 6, u 7} :=
        Submodule.subset_span (by rcases hi67 with rfl | rfl <;> simp)
      rw [show j = Fin.castAdd 2 ⟨j.1, hij.2⟩ from Fin.ext rfl,
        (mem_span_u67_iff u (T (u i))).mp (hT (u i) hui) ⟨j.1, hij.2⟩, zero_smul]
      exact Submodule.zero_mem _
  · rintro _ ⟨p, rfl⟩; exact basisEndUnit_mem_stab62 u p.2

/-- Over a field, `stab62Subalg u` has dimension `52`. -/
theorem finrank_stab62Subalg {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    (u : Module.Basis (Fin 8) F M) : Module.finrank F (stab62Subalg u) = 52 := by
  have hli : LinearIndependent F (fun p : StabIdx ↦ basisEndUnit u p.1.1 p.1.2) :=
    (linearIndependent_basisEndUnit u).comp (fun p : StabIdx ↦ p.1) Subtype.val_injective
  change Module.finrank F (stab62Subalg u).toSubmodule = 52
  rw [stab62Subalg_eq_span u, finrank_span_eq_card hli]; decide

/-- Sufficient generating criterion for `stab62Subalg u ≤ S` inside `Module.End R M`. -/
theorem stab62Subalg_le_of_row0_col0 {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (u : Module.Basis (Fin 8) R M) (S : NonUnitalSubalgebra R (Module.End R M))
    (hrow0 : ∀ j : Fin 8, basisEndUnit u 0 j ∈ S)
    (hcol0 : ∀ i : Fin 6, basisEndUnit u (Fin.castAdd 2 i) 0 ∈ S)
    (h66 : basisEndUnit u 6 6 ∈ S) (h67 : basisEndUnit u 6 7 ∈ S)
    (h76 : basisEndUnit u 7 6 ∈ S) (h77 : basisEndUnit u 7 7 ∈ S) :
    (stab62Subalg u).toSubmodule ≤ S.toSubmodule := by
  rw [stab62Subalg_eq_span u, Submodule.span_le]; rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
  by_cases hi : i.1 < 6
  · have hmul : basisEndUnit u 0 j * basisEndUnit u (Fin.castAdd 2 ⟨i.1, hi⟩) 0 =
        basisEndUnit u i j := by
      rw [show Fin.castAdd 2 ⟨i.1, hi⟩ = i from Fin.ext rfl, basisEndUnit_mul]; simp
    change basisEndUnit u i j ∈ S; rw [← hmul]; exact mul_mem (hrow0 j) (hcol0 ⟨i.1, hi⟩)
  · rcases hij with hlt | hj
    · exact absurd hlt hi
    · dsimp at hj; have hi67 : i = 6 ∨ i = 7 := by omega
      have hj67 : j = 6 ∨ j = 7 := by omega
      rcases hi67 with rfl | rfl <;> rcases hj67 with rfl | rfl <;> assumption

/-- Canonical `12` generators `basisEndUnit u i (6 + j)` of the radical of `stab62Subalg u`. -/
noncomputable def rad62Gen {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : Module.Basis (Fin 8) R M) (p : Fin 6 × Fin 2) : Module.End R M :=
  basisEndUnit u (Fin.castAdd 2 p.1) (Fin.natAdd 6 p.2)

@[simp]
theorem rad62Gen_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : Module.Basis (Fin 8) R M) (p : Fin 6 × Fin 2) (x : M) :
    rad62Gen u p x = basisEndUnit u (Fin.castAdd 2 p.1) (Fin.natAdd 6 p.2) x :=
  (rfl)

private theorem rad62_span_mem_stab62 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : Module.Basis (Fin 8) R M) {T : Module.End R M}
    (hT : T ∈ Submodule.span R (Set.range (rad62Gen u))) : T ∈ stab62Subalg u := by
  induction hT using Submodule.span_induction with
  | mem _ h => rcases h with ⟨p, rfl⟩; exact basisEndUnit_mem_stab62 u (Or.inl (Fin.isLt p.1))
  | zero => exact zero_mem _ | add _ _ _ _ ha hb => exact add_mem ha hb
  | smul r _ _ ha => exact SMulMemClass.smul_mem r ha

private theorem linearIndependent_rad62Gen {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (u : Module.Basis (Fin 8) R M) : LinearIndependent R (rad62Gen u) := by
  refine (linearIndependent_basisEndUnit u).comp
    (fun p : Fin 6 × Fin 2 ↦ (Fin.castAdd 2 p.1, Fin.natAdd 6 p.2)) ?_
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h1 : i₁.1 = i₂.1 := by
    simpa only [Fin.val_castAdd] using congrArg (fun q : Fin 8 × Fin 8 ↦ q.1.1) h
  have h2 : j₁.1 = j₂.1 := by
    have hv := congrArg (fun q : Fin 8 × Fin 8 ↦ q.2.1) h
    simp only [Fin.val_natAdd] at hv; omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

private theorem finrank_rad62Gen {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    (u : Module.Basis (Fin 8) F M) :
    Module.finrank F (Submodule.span F (Set.range (rad62Gen u))) = 12 := by
  rw [finrank_span_eq_card (linearIndependent_rad62Gen u), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

private theorem rad62_sq_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : Module.Basis (Fin 8) R M) {A B : Module.End R M}
    (hA : A ∈ Submodule.span R (Set.range (rad62Gen u)))
    (hB : B ∈ Submodule.span R (Set.range (rad62Gen u))) : A * B = 0 := by
  induction hA using Submodule.span_induction generalizing B with
  | mem _ h =>
    rcases h with ⟨p₁, rfl⟩
    induction hB using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨p₂, rfl⟩; rw [rad62Gen, rad62Gen, basisEndUnit_mul]
      have hne : Fin.natAdd 6 p₂.2 ≠ Fin.castAdd 2 p₁.1 := fun heq ↦ by
        have hv := congrArg Fin.val heq; simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
      simp [hne]
    | zero => rw [mul_zero] | add _ _ _ _ hx hy => rw [mul_add, hx, hy, add_zero]
    | smul _ _ _ hx => rw [mul_smul_comm, hx, smul_zero]
  | zero => rw [zero_mul] | add _ _ _ _ hx hy => rw [add_mul, hx hB, hy hB, add_zero]
  | smul _ _ _ hx => rw [smul_mul_assoc, hx hB, smul_zero]

/-- A vector lies in `span {u 6, u 7}` iff it is in the image of the `12`-dimensional radical
span `span (range (rad62Gen u))`. -/
theorem rad62_image_eq_span_u67 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : Module.Basis (Fin 8) R M) (y : M) :
    y ∈ Submodule.span R {u 6, u 7} ↔
      ∃ T ∈ Submodule.span R (Set.range (rad62Gen u)), ∃ x : M, T x = y := by
  constructor
  · intro hy; rw [Submodule.mem_span_pair] at hy; rcases hy with ⟨a, b, rfl⟩
    refine ⟨a • rad62Gen u (0, 0) + b • rad62Gen u (0, 1),
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0, 0), rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0, 1), rfl⟩)), u 0, by simp [rad62Gen]⟩
  · rintro ⟨T, hT, x, rfl⟩
    induction hT using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨⟨i, j⟩, rfl⟩; rw [← u.sum_repr x, map_sum]; simp_rw [map_smul]
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
      rw [rad62Gen, basisEndUnit_apply]; split_ifs
      · fin_cases j <;> exact Submodule.subset_span (by simp)
      · exact Submodule.zero_mem _
    | zero => simp | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
    | smul _ _ _ h => exact Submodule.smul_mem _ _ h

private theorem trace_mul_basisEndUnit {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : Module.Basis (Fin 8) R M) (T : Module.End R M) (i j : Fin 8) :
    LinearMap.trace R M (T * basisEndUnit u j i) = u.repr (T (u i)) j := by
  rw [LinearMap.trace_eq_matrix_trace R u, Matrix.trace]
  have hdiag : ∀ k : Fin 8, (LinearMap.toMatrix u u (T * basisEndUnit u j i)).diag k =
      if k = j then u.repr (T (u i)) j else 0 := fun k ↦ by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, mul_apply_eq_comp, basisEndUnit_apply]
    split_ifs with hk
    · subst hk; rfl
    · simp
  simp_rw [hdiag, Finset.sum_ite_eq']; simp

private theorem trace_mul_rad62_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : Module.Basis (Fin 8) R M) {T U : Module.End R M}
    (hT : T ∈ Submodule.span R (Set.range (rad62Gen u))) (hU : U ∈ stab62Subalg u) :
    LinearMap.trace R M (T * U) = 0 := by
  induction hT using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨⟨i, j⟩, rfl⟩; rw [LinearMap.trace_mul_comm, rad62Gen, trace_mul_basisEndUnit]
    have hu67 : u (Fin.natAdd 6 j) ∈ Submodule.span R {u 6, u 7} :=
      Submodule.subset_span (by fin_cases j <;> simp)
    exact (mem_span_u67_iff u (U (u (Fin.natAdd 6 j)))).mp (hU _ hu67) i
  | zero => simp | add _ _ _ _ ha hb => rw [add_mul, map_add, ha, hb, add_zero]
  | smul _ _ _ ha => rw [smul_mul_assoc, map_smul, ha, smul_zero]

private theorem mem_rad62_of_coords {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : Module.Basis (Fin 8) R M) (T : stab62Subalg u)
    (h01 : ∀ i j : Fin 6, u.repr (T.1 (u (Fin.castAdd 2 i))) (Fin.castAdd 2 j) = 0)
    (h02 : ∀ i j : Fin 2, u.repr (T.1 (u (Fin.natAdd 6 i))) (Fin.natAdd 6 j) = 0) :
    T.1 ∈ Submodule.span R (Set.range (rad62Gen u)) := by
  rw [end_eq_sum_basisEndUnit u T.1]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  have := i.isLt; have := j.isLt
  by_cases hi : i.1 < 6 <;> by_cases hj : 6 ≤ j.1
  · let p : Fin 6 × Fin 2 := (⟨i.1, hi⟩, ⟨j.1 - 6, by omega⟩)
    have hp : rad62Gen u p = basisEndUnit u i j := by
      rw [rad62Gen, show Fin.castAdd 2 p.1 = i from Fin.ext rfl,
        show Fin.natAdd 6 p.2 = j from Fin.ext (by dsimp [p]; omega)]
    rw [← hp]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  · rw [show i = Fin.castAdd 2 ⟨i.1, hi⟩ from Fin.ext rfl,
      show j = Fin.castAdd 2 ⟨j.1, by omega⟩ from Fin.ext rfl,
      h01 ⟨i.1, hi⟩ ⟨j.1, by omega⟩, zero_smul]; exact Submodule.zero_mem _
  · have hi' : i = Fin.natAdd 6 (⟨i.1 - 6, by omega⟩ : Fin 2) := Fin.ext (by simp; omega)
    have hj' : j = Fin.natAdd 6 (⟨j.1 - 6, by omega⟩ : Fin 2) := Fin.ext (by simp; omega)
    rw [hi', hj', h02 (⟨i.1 - 6, by omega⟩ : Fin 2) (⟨j.1 - 6, by omega⟩ : Fin 2), zero_smul]
    exact Submodule.zero_mem _
  · have hi67 : i = 6 ∨ i = 7 := by omega
    have hui : u i ∈ Submodule.span R {u 6, u 7} :=
      Submodule.subset_span (by rcases hi67 with rfl | rfl <;> simp)
    rw [show j = Fin.castAdd 2 ⟨j.1, by omega⟩ from Fin.ext rfl,
      (mem_span_u67_iff u (T.1 (u i))).mp (T.2 (u i) hui) ⟨j.1, by omega⟩, zero_smul]
    exact Submodule.zero_mem _

private theorem mem_rad62_iff_trace_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (u : Module.Basis (Fin 8) R M) {T : Module.End R M} (hT : T ∈ stab62Subalg u) :
    T ∈ Submodule.span R (Set.range (rad62Gen u)) ↔
      ∀ U ∈ stab62Subalg u, LinearMap.trace R M (T * U) = 0 := by
  refine ⟨fun h U hU ↦ trace_mul_rad62_eq_zero u h hU, fun htr ↦ ?_⟩
  refine mem_rad62_of_coords u ⟨T, hT⟩ (fun i j ↦ ?_) (fun i j ↦ ?_) <;>
    rw [← trace_mul_basisEndUnit u T]
  · exact htr _ (basisEndUnit_mem_stab62 u (Or.inl (Fin.isLt j)))
  · exact htr _ (basisEndUnit_mem_stab62 u (Or.inr (by simp)))

private theorem sum_fin8_add {M : Type*} [AddCommMonoid M] (f : Fin 8 → M) :
    ∑ k : Fin 8, f k = (∑ i : Fin 6, f (Fin.castAdd 2 i)) + ∑ j : Fin 2, f (Fin.natAdd 6 j) :=
  Fin.sum_univ_add (a := 6) (b := 2) f

/-- Quotient algebra homomorphism from `stab62Subalg u` onto `M_6(R) × M_2(R)` via the
quotient action on the first `6` coordinates and restriction to `{u 6, u 7}`. -/
noncomputable def stab62QuotAlgHom {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (u : Module.Basis (Fin 8) R M) :
    stab62Subalg u →ₐ[R] Matrix (Fin 6) (Fin 6) R × Matrix (Fin 2) (Fin 2) R where
  toFun T :=
    (Matrix.of fun i j : Fin 6 ↦ u.repr (T.1 (u (Fin.castAdd 2 j))) (Fin.castAdd 2 i),
     Matrix.of fun i j : Fin 2 ↦ u.repr (T.1 (u (Fin.natAdd 6 j))) (Fin.natAdd 6 i))
  map_one' := by
    ext i j <;> simp [Matrix.one_apply, u.repr_self, Finsupp.single_apply, Fin.ext_iff, eq_comm]
  map_mul' S T := by
    ext i j
    · change u.coord (Fin.castAdd 2 i) (S.1 (T.1 (u (Fin.castAdd 2 j)))) =
        ∑ k : Fin 6, u.repr (S.1 (u (Fin.castAdd 2 k))) (Fin.castAdd 2 i) *
          u.repr (T.1 (u (Fin.castAdd 2 j))) (Fin.castAdd 2 k)
      conv_lhs => rw [← u.sum_repr (T.1 (u (Fin.castAdd 2 j)))]
      rw [map_sum, map_sum]; simp only [map_smul, u.coord_apply, sum_fin8_add]
      have h6 : u.repr (S.1 (u 6)) (Fin.castAdd 2 i) = 0 :=
        (mem_span_u67_iff u (S.1 (u 6))).mp (S.2 (u 6) (Submodule.subset_span (Or.inl rfl))) i
      have h7 : u.repr (S.1 (u 7)) (Fin.castAdd 2 i) = 0 :=
        (mem_span_u67_iff u (S.1 (u 7))).mp (S.2 (u 7) (Submodule.subset_span (Or.inr rfl))) i
      simp [Fin.sum_univ_two, h6, h7, mul_comm]
    · change u.coord (Fin.natAdd 6 i) (S.1 (T.1 (u (Fin.natAdd 6 j)))) =
        ∑ k : Fin 2, u.repr (S.1 (u (Fin.natAdd 6 k))) (Fin.natAdd 6 i) *
          u.repr (T.1 (u (Fin.natAdd 6 j))) (Fin.natAdd 6 k)
      have hTu : T.1 (u (Fin.natAdd 6 j)) ∈ Submodule.span R {u 6, u 7} :=
        T.2 _ (Submodule.subset_span (by fin_cases j <;> simp))
      have hzero := (mem_span_u67_iff u (T.1 (u (Fin.natAdd 6 j)))).mp hTu
      conv_lhs => rw [← u.sum_repr (T.1 (u (Fin.natAdd 6 j)))]
      rw [map_sum, map_sum]; simp only [map_smul, u.coord_apply, sum_fin8_add]
      simp [hzero, mul_comm]
  map_zero' := by ext i j <;> simp
  map_add' S T := by ext i j <;> simp
  commutes' r := by
    ext i j <;> simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, map_smul,
      u.repr_self, Finsupp.single_apply, Fin.ext_iff, eq_comm]

@[simp]
theorem stab62QuotAlgHom_fst {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : Module.Basis (Fin 8) R M) (T : stab62Subalg u) (i j : Fin 6) :
    (stab62QuotAlgHom u T).1 i j = u.repr (T.1 (u (Fin.castAdd 2 j))) (Fin.castAdd 2 i) :=
  (rfl)

@[simp]
theorem stab62QuotAlgHom_snd {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : Module.Basis (Fin 8) R M) (T : stab62Subalg u) (i j : Fin 2) :
    (stab62QuotAlgHom u T).2 i j = u.repr (T.1 (u (Fin.natAdd 6 j))) (Fin.natAdd 6 i) :=
  (rfl)

/-- Block-diagonal section `M_6(R) × M_2(R) → stab62Subalg u` right-inverse to
`stab62QuotAlgHom u`. -/
noncomputable def stab62QuotLift {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : Module.Basis (Fin 8) R M) (P : Matrix (Fin 6) (Fin 6) R × Matrix (Fin 2) (Fin 2) R) :
    stab62Subalg u :=
  ⟨(∑ i : Fin 6, ∑ j : Fin 6, P.1 i j • basisEndUnit u (Fin.castAdd 2 j) (Fin.castAdd 2 i)) +
    (∑ i : Fin 2, ∑ j : Fin 2, P.2 i j • basisEndUnit u (Fin.natAdd 6 j) (Fin.natAdd 6 i)),
    add_mem
      (sum_mem fun _ _ ↦ sum_mem fun j _ ↦
        SMulMemClass.smul_mem _ (basisEndUnit_mem_stab62 u (Or.inl (Fin.isLt j))))
      (sum_mem fun _ _ ↦ sum_mem fun _ _ ↦
        SMulMemClass.smul_mem _ (basisEndUnit_mem_stab62 u (Or.inr (by simp))))⟩

/-- `stab62QuotLift u` is a right inverse to `stab62QuotAlgHom u`. -/
theorem stab62QuotAlgHom_lift {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : Module.Basis (Fin 8) R M) (P : Matrix (Fin 6) (Fin 6) R × Matrix (Fin 2) (Fin 2) R) :
    stab62QuotAlgHom u (stab62QuotLift u P) = P := by
  have hne1 : ∀ (b : Fin 6) (y : Fin 2), Fin.castAdd 2 b ≠ Fin.natAdd 6 y := fun _ _ h ↦
    absurd (congrArg Fin.val h) (by simp; omega)
  have hne2 : ∀ (b : Fin 2) (y : Fin 6), Fin.natAdd 6 b ≠ Fin.castAdd 2 y := fun b y h ↦
    hne1 y b h.symm
  have hca : ∀ x y : Fin 6, (Fin.castAdd 2 x = Fin.castAdd 2 y) ↔ x = y := fun _ _ ↦ by
    simp [Fin.ext_iff]
  have hna : ∀ x y : Fin 2, (Fin.natAdd 6 x = Fin.natAdd 6 y) ↔ x = y := fun _ _ ↦ by
    simp [Fin.ext_iff]
  ext a b
  · change u.coord (Fin.castAdd 2 a) ((stab62QuotLift u P).1 (u (Fin.castAdd 2 b))) = P.1 a b
    dsimp only [stab62QuotLift]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      basisEndUnit_apply, hne1, ↓reduceIte, smul_zero, Finset.sum_const_zero, add_zero, map_sum,
      map_smul, smul_ite, u.coord_apply, u.repr_self, hca, Finset.sum_ite_eq, Finset.mem_univ]
    simp only [Finset.sum_apply', Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply, hca, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  · change u.coord (Fin.natAdd 6 a) ((stab62QuotLift u P).1 (u (Fin.natAdd 6 b))) = P.2 a b
    dsimp only [stab62QuotLift]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      basisEndUnit_apply, hne2, ↓reduceIte, smul_zero, Finset.sum_const_zero, zero_add, map_sum,
      map_smul, smul_ite, u.coord_apply, u.repr_self, hna, Finset.sum_ite_eq, Finset.mem_univ]
    simp only [Finset.sum_apply', Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply, hna, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]

/-- The kernel of `stab62QuotAlgHom u` equals the `12`-dimensional radical span. -/
theorem mem_ker_stab62QuotAlgHom_iff {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (u : Module.Basis (Fin 8) R M) (T : stab62Subalg u) :
    stab62QuotAlgHom u T = 0 ↔ T.1 ∈ Submodule.span R (Set.range (rad62Gen u)) := by
  constructor
  · intro h0; refine mem_rad62_of_coords u T (fun i j ↦ ?_) (fun i j ↦ ?_)
    · simpa [stab62QuotAlgHom] using
        congrArg (fun p : Matrix (Fin 6) (Fin 6) R × Matrix (Fin 2) (Fin 2) R ↦ p.1 j i) h0
    · simpa [stab62QuotAlgHom] using
        congrArg (fun p : Matrix (Fin 6) (Fin 6) R × Matrix (Fin 2) (Fin 2) R ↦ p.2 j i) h0
  · intro hrad; ext i j
    · change u.repr (T.1 (u (Fin.castAdd 2 j))) (Fin.castAdd 2 i) = 0
      rw [← trace_mul_basisEndUnit u T.1 (Fin.castAdd 2 j) (Fin.castAdd 2 i)]
      exact trace_mul_rad62_eq_zero u hrad (basisEndUnit_mem_stab62 u (Or.inl (Fin.isLt i)))
    · change u.repr (T.1 (u (Fin.natAdd 6 j))) (Fin.natAdd 6 i) = 0
      rw [← trace_mul_basisEndUnit u T.1 (Fin.natAdd 6 j) (Fin.natAdd 6 i)]
      exact trace_mul_rad62_eq_zero u hrad (basisEndUnit_mem_stab62 u (Or.inr (by simp)))

private theorem mem_nonUnitalJacobson_mulAlg_of_eq_stab62 {F : Type*} [Field F]
    (u : Module.Basis (Fin 8) F (W2Full F))
    (heq : (mulAlg F (W2Full F)).toSubmodule = (stab62Subalg u).toSubmodule)
    (T : mulAlg F (W2Full F)) :
    T ∈ TauCeti.nonUnitalJacobson F (mulAlg F (W2Full F)) ↔
      T.1 ∈ Submodule.span F (Set.range (rad62Gen u)) := by
  let e : mulAlg F (W2Full F) ≃ₙₐ[F] stab62Subalg u :=
    { toFun := fun S ↦ ⟨S.1, (SetLike.ext_iff.mp heq S.1).mp S.2⟩
      invFun := fun S ↦ ⟨S.1, (SetLike.ext_iff.mp heq S.1).mpr S.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  let eRing : mulAlg F (W2Full F) →ₙ+* stab62Subalg u :=
    { toFun := e, map_zero' := map_zero e, map_add' := map_add e, map_mul' := map_mul e }
  let eSymmRing : stab62Subalg u →ₙ+* mulAlg F (W2Full F) :=
    { toFun := e.symm, map_zero' := map_zero e.symm, map_add' := map_add e.symm,
      map_mul' := map_mul e.symm }
  have hjac : T ∈ TauCeti.nonUnitalJacobson F (mulAlg F (W2Full F)) ↔
      e T ∈ TauCeti.nonUnitalJacobson F (stab62Subalg u) := by
    rw [TauCeti.mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul,
      TauCeti.mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul]
    refine ⟨fun h r B ↦ ?_, fun h r B ↦ ?_⟩
    · have hqr := IsQuasiregular.map eRing (h r (e.symm B))
      rwa [show eRing (r • T + e.symm B * T) = r • e T + B * e T from by
        change e (r • T + e.symm B * T) = r • e T + B * e T; simp] at hqr
    · have hqr := IsQuasiregular.map eSymmRing (h r (e B))
      rwa [show eSymmRing (r • e T + (e B) * e T) = r • T + B * T from by
        change e.symm (r • e T + (e B) * e T) = r • T + B * T; simp] at hqr
  rw [hjac, TauCeti.mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul,
    show T.1 ∈ Submodule.span F (Set.range (rad62Gen u)) ↔
      (e T).1 ∈ Submodule.span F (Set.range (rad62Gen u)) from Iff.rfl,
    ← mem_ker_stab62QuotAlgHom_iff]
  constructor
  · intro h
    have h1 : (stab62QuotAlgHom u (e T)).1 ∈ Ring.jacobson (Matrix (Fin 6) (Fin 6) F) := by
      rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]; intro Y
      have hqr := IsQuasiregular.map ((RingHom.fst (Matrix (Fin 6) (Fin 6) F)
        (Matrix (Fin 2) (Fin 2) F)).comp (stab62QuotAlgHom u).toRingHom).toNonUnitalRingHom
          (h 0 (stab62QuotLift u (Y, 0)))
      change IsQuasiregular (stab62QuotAlgHom u (0 • e T + stab62QuotLift u (Y, 0) * e T)).1 at hqr
      rw [map_add, map_smul, zero_smul, zero_add, map_mul, stab62QuotAlgHom_lift] at hqr
      simpa [isQuasiregular_iff_isUnit] using hqr
    have h2 : (stab62QuotAlgHom u (e T)).2 ∈ Ring.jacobson (Matrix (Fin 2) (Fin 2) F) := by
      rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]; intro Y
      have hqr := IsQuasiregular.map ((RingHom.snd (Matrix (Fin 6) (Fin 6) F)
        (Matrix (Fin 2) (Fin 2) F)).comp (stab62QuotAlgHom u).toRingHom).toNonUnitalRingHom
          (h 0 (stab62QuotLift u (0, Y)))
      change IsQuasiregular (stab62QuotAlgHom u (0 • e T + stab62QuotLift u (0, Y) * e T)).2 at hqr
      rw [map_add, map_smul, zero_smul, zero_add, map_mul, stab62QuotAlgHom_lift] at hqr
      simpa [isQuasiregular_iff_isUnit] using hqr
    rw [IsSemisimpleRing.jacobson_eq_bot] at h1 h2
    ext1 <;> exact (Submodule.mem_bot _).mp (by assumption)
  · intro hT r B
    have hz : (r • e T + B * e T).1 ∈ Submodule.span F (Set.range (rad62Gen u)) := by
      rw [← mem_ker_stab62QuotAlgHom_iff, map_add, map_smul, map_mul, hT, smul_zero, mul_zero,
        add_zero]
    have hsq : (r • e T + B * e T) * (r • e T + B * e T) = 0 :=
      Subtype.ext (rad62_sq_zero u hz hz)
    exact isQuasiregular_iff.mpr ⟨-(r • e T + B * e T),
      by rw [mul_neg, hsq, neg_zero, add_zero, neg_add_cancel],
      by rw [neg_mul, hsq, neg_zero, add_zero, add_neg_cancel]⟩

/-- Characterization of `traceBilinRadical` when `mulAlg F (W2Full F)` coincides with
`stab62Subalg u`. -/
theorem w2Full_stab62_mem_traceBilinRadical_iff {F : Type*} [Field F]
    (u : Module.Basis (Fin 8) F (W2Full F))
    {radGen : Fin 12 → Module.End F (W2Full F)}
    (hrad : Set.range radGen = Set.range (rad62Gen u))
    (heq : (mulAlg F (W2Full F)).toSubmodule = (stab62Subalg u).toSubmodule)
    (hunital : ∀ T, T ∈ mulAlg F (W2Full F) ↔ T ∈ unitalMulAlg F (W2Full F))
    (T : unitalMulAlg F (W2Full F)) :
    T ∈ traceBilinRadical F (W2Full F) (unitalMulAlg F (W2Full F)) ↔
      T.1 ∈ Submodule.span F (Set.range radGen) := by
  have hTstab : T.1 ∈ stab62Subalg u := (SetLike.ext_iff.mp heq T.1).mp ((hunital T.1).mpr T.2)
  rw [hrad, mem_traceBilinRadical_iff, mem_rad62_iff_trace_eq_zero _ hTstab]
  exact ⟨fun h U hU ↦ h ⟨U, (hunital U).mp ((SetLike.ext_iff.mp heq U).mpr hU)⟩,
    fun h U ↦ h U.1 ((SetLike.ext_iff.mp heq U.1).mp ((hunital U.1).mpr U.2))⟩

/-- Shared summary of the `12`-dimensional square-zero trace/Jacobson radical for Cases (B) and
(C) of Theorem `\label{norbacne}`. -/
theorem w2Full_stab62_rad_summary {F : Type*} [Field F]
    (u : Module.Basis (Fin 8) F (W2Full F))
    {I : Submodule F (W2Full F)} (hI : I = Submodule.span F {u 6, u 7})
    {radGen : Fin 12 → Module.End F (W2Full F)}
    (hrad : Set.range radGen = Set.range (rad62Gen u))
    (heq : (mulAlg F (W2Full F)).toSubmodule = (stab62Subalg u).toSubmodule)
    (hunital : ∀ T, T ∈ mulAlg F (W2Full F) ↔ T ∈ unitalMulAlg F (W2Full F))
    (htr : ∀ T : unitalMulAlg F (W2Full F),
      T ∈ traceBilinRadical F (W2Full F) (unitalMulAlg F (W2Full F)) ↔
        T.1 ∈ Submodule.span F (Set.range radGen)) :
    Module.finrank F (traceBilinRadical F (W2Full F) (unitalMulAlg F (W2Full F))) = 12 ∧
    (∀ S T : traceBilinRadical F (W2Full F) (unitalMulAlg F (W2Full F)), S.1.1 * T.1.1 = 0) ∧
    (∀ y : W2Full F, y ∈ I ↔
      ∃ T ∈ traceBilinRadical F (W2Full F) (unitalMulAlg F (W2Full F)),
        ∃ x : W2Full F, T.1 x = y) ∧
    (∀ T : mulAlg F (W2Full F), T ∈ TauCeti.nonUnitalJacobson F (mulAlg F (W2Full F)) ↔
      ⟨T.1, mem_unitalMulAlg_of_mem_mulAlg T.2⟩ ∈
        traceBilinRadical F (W2Full F) (unitalMulAlg F (W2Full F))) := by
  have toUnital : ∀ {T}, T ∈ Submodule.span F (Set.range (rad62Gen u)) →
      T ∈ unitalMulAlg F (W2Full F) := fun hT ↦
    (hunital _).mp ((SetLike.ext_iff.mp heq _).mpr (rad62_span_mem_stab62 u hT))
  refine ⟨?_, fun S T ↦ ?_, fun y ↦ ?_, fun T ↦ ?_⟩
  · let e : traceBilinRadical F (W2Full F) (unitalMulAlg F (W2Full F)) ≃ₗ[F]
        Submodule.span F (Set.range (rad62Gen u)) :=
      { toFun := fun T ↦ ⟨T.1.1, by have := (htr T.1).mp T.2; rwa [hrad] at this⟩
        invFun := fun T ↦ ⟨⟨T.1, toUnital T.2⟩, (htr _).mpr (by rw [hrad]; exact T.2)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq]; exact finrank_rad62Gen u
  · have hS := (htr S.1).mp S.2; have hT := (htr T.1).mp T.2
    rw [hrad] at hS hT; exact rad62_sq_zero u hS hT
  · rw [hI, rad62_image_eq_span_u67]
    exact ⟨fun ⟨T, hT, x, hx⟩ ↦ ⟨⟨T, toUnital hT⟩, (htr _).mpr (by rw [hrad]; exact hT), x, hx⟩,
      fun ⟨T, hT, x, hx⟩ ↦ ⟨T.1, by rw [← hrad]; exact (htr T).mp hT, x, hx⟩⟩
  · rw [mem_nonUnitalJacobson_mulAlg_of_eq_stab62 u heq, htr, hrad]

/-- Conjugation by an `R`-algebra automorphism preserves `span (range (rad62Gen u))` whenever
`mulAlg R (W2Full R) = stab62Subalg u`. -/
theorem w2Full_conj_rad_of_aut {R : Type*} [CommRing R]
    (u : Module.Basis (Fin 8) R (W2Full R))
    (heq : (mulAlg R (W2Full R)).toSubmodule = (stab62Subalg u).toSubmodule)
    (θ : NonUnitalAlgAut R (W2Full R)) {T : Module.End R (W2Full R)}
    (hT : T ∈ Submodule.span R (Set.range (rad62Gen u))) :
    θ.toEquiv.toLinearEquiv.conj T ∈ Submodule.span R (Set.range (rad62Gen u)) := by
  have hconj_mul : ∀ (φ : NonUnitalAlgAut R (W2Full R)) {S : Module.End R (W2Full R)},
      S ∈ mulAlg R (W2Full R) → φ.toEquiv.toLinearEquiv.conj S ∈ mulAlg R (W2Full R) := by
    intro φ S hS; rw [mulAlg_def] at hS
    induction hS using NonUnitalAlgebra.adjoin_induction with
    | mem y h =>
      change y ∈ mulGeneratorSet R (W2Full R) at h; rw [mem_mulGeneratorSet_iff] at h
      rcases h with ⟨a, rfl | rfl⟩
      · refine (LinearMap.ext fun x ↦ ?_ :
            φ.toEquiv.toLinearEquiv.conj (LinearMap.mulLeft R a) = LinearMap.mulLeft R (φ a)) ▸
          mulLeft_mem_mulAlg (φ a)
        simp only [LinearEquiv.conj_apply_apply, NonUnitalAlgEquiv.toLinearEquiv_apply,
          NonUnitalAlgEquiv.toLinearEquiv_symm_apply, LinearMap.mulLeft_apply, map_mul,
          φ.toEquiv.apply_symm_apply]; rfl
      · refine (LinearMap.ext fun x ↦ ?_ :
            φ.toEquiv.toLinearEquiv.conj (LinearMap.mulRight R a) = LinearMap.mulRight R (φ a)) ▸
          mulRight_mem_mulAlg (φ a)
        simp only [LinearEquiv.conj_apply_apply, NonUnitalAlgEquiv.toLinearEquiv_apply,
          NonUnitalAlgEquiv.toLinearEquiv_symm_apply, LinearMap.mulRight_apply, map_mul,
          φ.toEquiv.apply_symm_apply]; rfl
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r _ _ ha => rw [map_smul]; exact SMulMemClass.smul_mem r ha
    | mul A B _ _ ha hb =>
      have hc : φ.toEquiv.toLinearEquiv.conj (A * B) =
          φ.toEquiv.toLinearEquiv.conj A * φ.toEquiv.toLinearEquiv.conj B :=
        LinearMap.ext fun x ↦ by
          simp only [LinearEquiv.conj_apply_apply, NonUnitalAlgEquiv.toLinearEquiv_apply,
            NonUnitalAlgEquiv.toLinearEquiv_symm_apply, mul_apply_eq_comp]
          rw [φ.toEquiv.symm_apply_apply]
      exact hc ▸ mul_mem ha hb
  have hconj_stab : ∀ (φ : NonUnitalAlgAut R (W2Full R)) {S},
      S ∈ stab62Subalg u → φ.toEquiv.toLinearEquiv.conj S ∈ stab62Subalg u := fun φ _ hS ↦
    (SetLike.ext_iff.mp heq _).mp (hconj_mul φ ((SetLike.ext_iff.mp heq _).mpr hS))
  let e := θ.toEquiv.toLinearEquiv; have hTstab : T ∈ stab62Subalg u := rad62_span_mem_stab62 u hT
  rw [mem_rad62_iff_trace_eq_zero u (hconj_stab θ hTstab)]; intro U hU
  have htr : LinearMap.trace R (W2Full R) (e.conj T * U) =
      LinearMap.trace R (W2Full R) (T * e.symm.conj U) := by
    rw [← LinearMap.trace_conj' (T * e.symm.conj U) e]
    congr 1; apply LinearMap.ext; intro x; simp [mul_apply_eq_comp, LinearEquiv.conj_apply_apply]
  have hsymm : e.symm.conj U = (θ⁻¹).toEquiv.toLinearEquiv.conj U := LinearMap.ext fun x ↦ by
    simp only [e, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
      NonUnitalAlgEquiv.toLinearEquiv_apply, NonUnitalAlgEquiv.toLinearEquiv_symm_apply]; rfl
  rw [htr, hsymm]; exact (mem_rad62_iff_trace_eq_zero u hTstab).mp hT _ (hconj_stab θ⁻¹ hU)

/-- Dimension `2` criterion for the span of two vectors in `W2Full F` via unit coordinates. -/
theorem finrank_span_pair_of_coords {F : Type*} [Field F] {x y : W2Full F}
    (i j : Fin 8) (hxi : x.toFun i = 1) (hxj : x.toFun j = 0)
    (hyi : y.toFun i = 0) (hyj : y.toFun j = 1) :
    Module.finrank F (Submodule.span F {x, y}) = 2 := by
  let g : Fin 2 → W2Full F := fun k ↦ if k = 0 then x else y
  have hr : Set.range g = {x, y} := by
    ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ by fin_cases k <;> simp [g] at hk <;> simp [hk], fun h ↦ ?_⟩
    rcases h with rfl | rfl; exacts [⟨0, by simp [g]⟩, ⟨1, by simp [g]⟩]
  have hli : LinearIndependent F g := Fintype.linearIndependent_iff.mpr fun c hc k ↦ by
    have hi := congrArg (fun z : W2Full F ↦ z.toFun i) hc
    have hj := congrArg (fun z : W2Full F ↦ z.toFun j) hc
    simp [Fin.sum_univ_two, g, hxi, hxj, hyi, hyj] at hi hj; fin_cases k <;> simp [hi, hj]
  rw [← hr, finrank_span_eq_card hli, Fintype.card_fin]

end Stab62

end Papers.arxiv_2301_00388
