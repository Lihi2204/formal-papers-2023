module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Buican, Rajath Radhakrishnan,
   "Qudit Stabilizer Codes, CFTs, and Topological Surfaces", arXiv:2311.13680 (v1),
   https://arxiv.org/abs/2311.13680v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13680.CodeExamples

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bulk Dualities ($K_1 \leftrightarrow K_2$) and $E_2$ Anomaly-Connectivity Counterexample

Formalization of:
- Section 5.2 bulk duality $K_1 \leftrightarrow K_2$ between $D(\mathbb{Z}_2) \times SU(2)_1$
  and $SU(2)_1 \times SU(2)_{-1} \times SU(2)_1$ (`Qudit_codes_and_CFTs_arXiv.tex`, lines
  1689–1706): integer $K$-matrix congruence $W^T K_1 W = K_2$, induced quadratic isometry,
  distinct codes for the same transferred surface, single-CNOT equivalence, and general
  self-dual code equivalence.
- Section 5.3 & Erratum 4 (`L1764`): Toric Code $E_2$ counterexample showing the
  anomaly-connectivity converse fails on the self-dual subgraph `selfDualOrbifoldGraph` and its
  embedded image in `codeGraph`, even though it holds on the full orbifold graph `orbifoldGraph`.
-/

public section

namespace Papers.arxiv_2311_13680

open TauCeti
open scoped Matrix

section BulkDualityK1K2

/-- $K$-matrix for $D(\mathbb{Z}_2) \times SU(2)_1$ (Eq. 1695). -/
def k1Matrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![0, 2, 0], ![2, 0, 0], ![0, 0, 2]]

/-- $K$-matrix for $SU(2)_1 \times SU(2)_{-1} \times SU(2)_1$ (Eq. 1703). -/
def k2Matrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![2, 0, 0], ![0, -2, 0], ![0, 0, 2]]

/-- Unimodular integer congruence matrix $W$ satisfying $W^T K_1 W = K_2$ and $\det W = 1$. -/
def k1CongruenceMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![1, -1, 0], ![0, 1, -1], ![1, -1, 1]]

theorem det_k1CongruenceMatrix : k1CongruenceMatrix.det = 1 := by
  rw [k1CongruenceMatrix, Matrix.det_fin_three]; decide

theorem transpose_mul_k1Matrix_mul :
    k1CongruenceMatrixᵀ * k1Matrix * k1CongruenceMatrix = k2Matrix := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Decomposition `D(ℤ₂) × SU(2)₁` (`E_2 × A_2`). -/
abbrev decompK1 : MTCDecomposition :=
  ⟨2, fun i ↦ match i with | 0 => .dyadicE 0 | 1 => .dyadicA 0⟩

/-- Decomposition `SU(2)₁ × SU(2)_{-1} × SU(2)₁` (`A_2 × B_2 × A_2`). -/
abbrev decompK2 : MTCDecomposition :=
  ⟨3, fun i ↦ match i with | 0 => .dyadicA 0 | 1 => .dyadicB 0 | 2 => .dyadicA 0⟩

private def eK1Qudits : decompK1.quditIdx ≃ Fin 3 where
  toFun j := match j with | ⟨0, 0⟩ => 0 | ⟨0, 1⟩ => 1 | ⟨1, ()⟩ => 2
  invFun k := match k with | 0 => ⟨0, 0⟩ | 1 => ⟨0, 1⟩ | 2 => ⟨1, ()⟩
  left_inv j := by
    rcases j with ⟨i, j'⟩
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
    rcases hi with rfl | rfl
    · have hj : j' = 0 ∨ j' = 1 := by fin_cases j' <;> [left; right] <;> rfl
      rcases hj with rfl | rfl <;> rfl
    · cases j'; rfl
  right_inv k := by fin_cases k <;> rfl

private theorem hdimK1 (j : decompK1.quditIdx) :
    decompK1.quditDims j = (fun _ : Fin 3 ↦ 2) (eK1Qudits j) := by
  rcases j with ⟨i, j'⟩
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
  rcases hi with rfl | rfl
  · have hj : j' = 0 ∨ j' = 1 := by fin_cases j' <;> [left; right] <;> rfl
    rcases hj with rfl | rfl <;> rfl
  · cases j'; rfl

private def eK2Qudits : decompK2.quditIdx ≃ Fin 3 where
  toFun j := j.1
  invFun k := match k with | 0 => ⟨0, ()⟩ | 1 => ⟨1, ()⟩ | 2 => ⟨2, ()⟩
  left_inv j := by
    rcases j with ⟨i, j'⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
      fin_cases i <;> [left; (right; left); (right; right)] <;> rfl
    rcases hi with rfl | rfl | rfl <;> (cases j'; rfl)
  right_inv k := by fin_cases k <;> rfl

private theorem hdimK2 (j : decompK2.quditIdx) :
    decompK2.quditDims j = (fun _ : Fin 3 ↦ 2) (eK2Qudits j) := by
  rcases j with ⟨i, j'⟩
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i <;> [left; (right; left); (right; right)] <;> rfl
  rcases hi with rfl | rfl | rfl <;> (cases j'; rfl)

/-- Additive equivalence reordering `decompK1.quditDims` to `Fin 3 → ZMod 2`. -/
noncomputable def k1QuditBasisEquiv :
    AbelianPauli decompK1.quditDims ≃+ AbelianPauli (fun _ : Fin 3 ↦ 2) :=
  abelianPauliAddEquiv eK1Qudits hdimK1

/-- Additive equivalence reordering `decompK2.quditDims` to `Fin 3 → ZMod 2`. -/
noncomputable def k2QuditBasisEquiv :
    AbelianPauli decompK2.quditDims ≃+ AbelianPauli (fun _ : Fin 3 ↦ 2) :=
  abelianPauliAddEquiv eK2Qudits hdimK2

private theorem k1QuditBasisEquiv_apply (u : AbelianPauli decompK1.quditDims) :
    k1QuditBasisEquiv u =
      (quditBasisAddEquiv eK1Qudits hdimK1 u.1,
        quditBasisAddEquiv eK1Qudits hdimK1 u.2) :=
  abelianPauliAddEquiv_apply eK1Qudits hdimK1 u

private theorem k2QuditBasisEquiv_apply (u : AbelianPauli decompK2.quditDims) :
    k2QuditBasisEquiv u =
      (quditBasisAddEquiv eK2Qudits hdimK2 u.1,
        quditBasisAddEquiv eK2Qudits hdimK2 u.2) :=
  abelianPauliAddEquiv_apply eK2Qudits hdimK2 u

private noncomputable def k1CoordEquiv : decompK1.toModule ≃+ (Fin 3 → ZMod 2) :=
  decompK1.carrierEquiv.trans (quditBasisAddEquiv eK1Qudits hdimK1)

private noncomputable def k2CoordEquiv : decompK2.toModule ≃+ (Fin 3 → ZMod 2) :=
  decompK2.carrierEquiv.trans (quditBasisAddEquiv eK2Qudits hdimK2)

private def k2ToK1Fin3 : (Fin 3 → ZMod 2) ≃+ (Fin 3 → ZMod 2) where
  toFun y i := match i with | 0 => y 0 - y 1 | 1 => y 1 - y 2 | 2 => y 0 - y 1 + y 2
  invFun x i := match i with | 0 => x 1 + x 2 | 1 => -x 0 + x 1 + x 2 | 2 => x 2 - x 0
  left_inv y := funext fun i ↦ by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
      fin_cases i <;> [left; (right; left); (right; right)] <;> rfl
    rcases hi with rfl | rfl | rfl <;> (dsimp; ring)
  right_inv x := funext fun i ↦ by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
      fin_cases i <;> [left; (right; left); (right; right)] <;> rfl
    rcases hi with rfl | rfl | rfl <;> (dsimp; ring)
  map_add' x y := funext fun i ↦ by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
      fin_cases i <;> [left; (right; left); (right; right)] <;> rfl
    rcases hi with rfl | rfl | rfl <;> (simp only [Pi.add_apply]; ring)

private def zmod2MulEquivAdd : (Fin 3 → ZMod 2) ≃ₗ[ℤ] (Fin 3 → ZMod 2) where
  toAddEquiv := k2ToK1Fin3
  map_smul' c y := funext fun i ↦ by
    have hsmul : ∀ z : Fin 3 → ZMod 2, c • z = fun k ↦ (c : ZMod 2) * z k := fun _ ↦ by
      ext k; simp [zsmul_eq_mul]
    rw [hsmul, RingHom.id_apply, hsmul]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
      fin_cases i <;> [left; (right; left); (right; right)] <;> rfl
    rcases hi with rfl | rfl | rfl <;> (dsimp [k2ToK1Fin3]; ring)

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [left; right] <;> rfl

private theorem zmod2_two_eq_zero : (2 : ZMod 2) = 0 := by decide

private def dyadicU1Equiv : FiniteQuadraticModule.dyadicU 1 ≃+ (ZMod 2 × ZMod 2) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def dyadicCyclic1PosEquiv : FiniteQuadraticModule.dyadicCyclic 1 1 ≃+ ZMod 2 where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def dyadicCyclic1NegEquiv : FiniteQuadraticModule.dyadicCyclic 1 (-1) ≃+ ZMod 2 where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private theorem dyadicU1_quadratic_eq (x : FiniteQuadraticModule.dyadicU 1) :
    (FiniteQuadraticModule.dyadicU 1).quadratic x =
      ((if (dyadicU1Equiv x).1 = 1 ∧ (dyadicU1Equiv x).2 = 1 then (1 / 2 : ℚ) else 0 : ℚ) :
        AddCircle (1 : ℚ)) := by
  rw [FiniteQuadraticModule.dyadicU_quadratic 1 x]
  rcases zmod2_cases (dyadicU1Equiv x).1 with ha | ha <;>
    rcases zmod2_cases (dyadicU1Equiv x).2 with hb | hb
  · change ZMod.toRatAddCircle 2 ((dyadicU1Equiv x).1 * (dyadicU1Equiv x).2) = _
    rw [ha, hb]; simp
  · change ZMod.toRatAddCircle 2 ((dyadicU1Equiv x).1 * (dyadicU1Equiv x).2) = _
    rw [ha, hb]; simp
  · change ZMod.toRatAddCircle 2 ((dyadicU1Equiv x).1 * (dyadicU1Equiv x).2) = _
    rw [ha, hb]; simp
  · change ZMod.toRatAddCircle 2 ((dyadicU1Equiv x).1 * (dyadicU1Equiv x).2) = _
    rw [ha, hb]; simp only [mul_one, and_self, ↓reduceIte]
    rw [show (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) by rfl, ZMod.toRatAddCircle_natCast]
    congr 1

private theorem dyadicCyclic1Pos_quadratic_eq (x : FiniteQuadraticModule.dyadicCyclic 1 1) :
    (FiniteQuadraticModule.dyadicCyclic 1 1).quadratic x =
      ((if dyadicCyclic1PosEquiv x = 0 then (0 : ℚ) else (1 / 4 : ℚ) : ℚ) :
        AddCircle (1 : ℚ)) := by
  rcases zmod2_cases (dyadicCyclic1PosEquiv x) with h0 | h1
  · have hx : x = ((0 : ℤ) : ZMod (2 ^ 1)) := h0
    conv_lhs => rw [hx]
    rw [FiniteQuadraticModule.dyadicCyclic_quadratic_intCast, h0]; simp
  · have hx : x = ((1 : ℤ) : ZMod (2 ^ 1)) := h1
    conv_lhs => rw [hx]
    rw [FiniteQuadraticModule.dyadicCyclic_quadratic_intCast, h1]
    simp only [one_ne_zero, ↓reduceIte, Int.cast_one, one_pow, mul_one]
    congr 1

private theorem dyadicCyclic1Neg_quadratic_eq (x : FiniteQuadraticModule.dyadicCyclic 1 (-1)) :
    (FiniteQuadraticModule.dyadicCyclic 1 (-1)).quadratic x =
      ((if dyadicCyclic1NegEquiv x = 0 then (0 : ℚ) else (-1 / 4 : ℚ) : ℚ) :
        AddCircle (1 : ℚ)) := by
  rcases zmod2_cases (dyadicCyclic1NegEquiv x) with h0 | h1
  · have hx : x = ((0 : ℤ) : ZMod (2 ^ 1)) := h0
    conv_lhs => rw [hx]
    rw [FiniteQuadraticModule.dyadicCyclic_quadratic_intCast, h0]; simp
  · have hx : x = ((1 : ℤ) : ZMod (2 ^ 1)) := h1
    conv_lhs => rw [hx]
    rw [FiniteQuadraticModule.dyadicCyclic_quadratic_intCast, h1]
    simp only [one_ne_zero, ↓reduceIte, Int.cast_one, one_pow, mul_one]
    congr 1

private theorem decompK1_quadratic_eq (x : decompK1.toModule) :
    decompK1.toModule.quadratic x =
      ((if k1CoordEquiv x 0 = 1 ∧ k1CoordEquiv x 1 = 1 then (1 / 2 : ℚ) else 0 : ℚ) :
        AddCircle (1 : ℚ)) +
      ((if k1CoordEquiv x 2 = 0 then (0 : ℚ) else (1 / 4 : ℚ) : ℚ) : AddCircle (1 : ℚ)) := by
  have hpi : decompK1.toModule.quadratic x =
      ∑ i : Fin 2, (decompK1.blocks i).toModule.quadratic (x i) :=
    FiniteQuadraticModule.pi_quadratic (fun i ↦ (decompK1.blocks i).toModule) x
  rw [hpi, Fin.sum_univ_two]
  let x0 : FiniteQuadraticModule.dyadicU 1 := x 0
  let x1 : FiniteQuadraticModule.dyadicCyclic 1 1 := x 1
  change (FiniteQuadraticModule.dyadicU 1).quadratic x0 +
      (FiniteQuadraticModule.dyadicCyclic 1 1).quadratic x1 = _
  rw [dyadicU1_quadratic_eq x0, dyadicCyclic1Pos_quadratic_eq x1]
  have h0 : (dyadicU1Equiv x0).1 = k1CoordEquiv x 0 := by
    rw [show (0 : Fin 3) = eK1Qudits ⟨0, 0⟩ from rfl, k1CoordEquiv, AddEquiv.trans_apply,
      quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK1Qudits hdimK1, castZMod_rfl,
      MTCDecomposition.carrierEquiv_apply]
    dsimp only [decompK1]
    exact (PrimeBlock.carrierEquiv_dyadicE 0 x0 0).symm
  have h1 : (dyadicU1Equiv x0).2 = k1CoordEquiv x 1 := by
    rw [show (1 : Fin 3) = eK1Qudits ⟨0, 1⟩ from rfl, k1CoordEquiv, AddEquiv.trans_apply,
      quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK1Qudits hdimK1, castZMod_rfl,
      MTCDecomposition.carrierEquiv_apply]
    dsimp only [decompK1]
    exact (PrimeBlock.carrierEquiv_dyadicE 0 x0 1).symm
  have h2 : dyadicCyclic1PosEquiv x1 = k1CoordEquiv x 2 := by
    rw [show (2 : Fin 3) = eK1Qudits ⟨1, ()⟩ from rfl, k1CoordEquiv, AddEquiv.trans_apply,
      quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK1Qudits hdimK1, castZMod_rfl,
      MTCDecomposition.carrierEquiv_apply]
    dsimp only [decompK1]
    exact (PrimeBlock.carrierEquiv_dyadicA 0 x1 ()).symm
  rw [h0, h1, h2]

private theorem decompK2_quadratic_eq (y : decompK2.toModule) :
    decompK2.toModule.quadratic y =
      ((if k2CoordEquiv y 0 = 0 then (0 : ℚ) else (1 / 4 : ℚ) : ℚ) : AddCircle (1 : ℚ)) +
      ((if k2CoordEquiv y 1 = 0 then (0 : ℚ) else (-1 / 4 : ℚ) : ℚ) : AddCircle (1 : ℚ)) +
      ((if k2CoordEquiv y 2 = 0 then (0 : ℚ) else (1 / 4 : ℚ) : ℚ) : AddCircle (1 : ℚ)) := by
  have hpi : decompK2.toModule.quadratic y =
      ∑ i : Fin 3, (decompK2.blocks i).toModule.quadratic (y i) :=
    FiniteQuadraticModule.pi_quadratic (fun i ↦ (decompK2.blocks i).toModule) y
  rw [hpi, Fin.sum_univ_three]
  let y0 : FiniteQuadraticModule.dyadicCyclic 1 1 := y 0
  let y1 : FiniteQuadraticModule.dyadicCyclic 1 (-1) := y 1
  let y2 : FiniteQuadraticModule.dyadicCyclic 1 1 := y 2
  change (FiniteQuadraticModule.dyadicCyclic 1 1).quadratic y0 +
      (FiniteQuadraticModule.dyadicCyclic 1 (-1)).quadratic y1 +
      (FiniteQuadraticModule.dyadicCyclic 1 1).quadratic y2 = _
  rw [dyadicCyclic1Pos_quadratic_eq y0, dyadicCyclic1Neg_quadratic_eq y1,
    dyadicCyclic1Pos_quadratic_eq y2]
  have h0 : dyadicCyclic1PosEquiv y0 = k2CoordEquiv y 0 := by
    rw [show (0 : Fin 3) = eK2Qudits ⟨0, ()⟩ from rfl, k2CoordEquiv, AddEquiv.trans_apply,
      quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK2Qudits hdimK2, castZMod_rfl,
      MTCDecomposition.carrierEquiv_apply]
    dsimp only [decompK2]
    exact (PrimeBlock.carrierEquiv_dyadicA 0 y0 ()).symm
  have h1 : dyadicCyclic1NegEquiv y1 = k2CoordEquiv y 1 := by
    rw [show (1 : Fin 3) = eK2Qudits ⟨1, ()⟩ from rfl, k2CoordEquiv, AddEquiv.trans_apply,
      quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK2Qudits hdimK2, castZMod_rfl,
      MTCDecomposition.carrierEquiv_apply]
    dsimp only [decompK2]
    exact (PrimeBlock.carrierEquiv_dyadicB 0 y1 ()).symm
  have h2 : dyadicCyclic1PosEquiv y2 = k2CoordEquiv y 2 := by
    rw [show (2 : Fin 3) = eK2Qudits ⟨2, ()⟩ from rfl, k2CoordEquiv, AddEquiv.trans_apply,
      quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK2Qudits hdimK2, castZMod_rfl,
      MTCDecomposition.carrierEquiv_apply]
    dsimp only [decompK2]
    exact (PrimeBlock.carrierEquiv_dyadicA 0 y2 ()).symm
  rw [h0, h1, h2]

/-- Quadratic isometry `decompK2.toModule ≃_q decompK1.toModule` realizing the $K_1 \leftrightarrow
K_2$ bulk 3d TQFT duality. -/
noncomputable def k1K2Isometry :
    FiniteQuadraticModule.Isometry decompK2.toModule decompK1.toModule where
  toLinearEquiv :=
    (k2CoordEquiv.toIntLinearEquiv.trans zmod2MulEquivAdd).trans
      k1CoordEquiv.symm.toIntLinearEquiv
  map_app' y := by
    change decompK1.toModule.quadratic (k1CoordEquiv.symm (k2ToK1Fin3 (k2CoordEquiv y))) =
      decompK2.toModule.quadratic y
    rw [decompK1_quadratic_eq, decompK2_quadratic_eq, k1CoordEquiv.apply_symm_apply]
    have hm1 : (-1 : ZMod 2) = 1 := by decide
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    have hmk : ∀ a b : ℚ,
        ((a : ℚ) : AddCircle (1 : ℚ)) + ((b : ℚ) : AddCircle (1 : ℚ)) =
          ((a + b : ℚ) : AddCircle (1 : ℚ)) := fun _ _ ↦ rfl
    have hcircle : ∀ a b : ℚ, a - b = 0 ∨ a - b = 1 →
        ((a : ℚ) : AddCircle (1 : ℚ)) = ((b : ℚ) : AddCircle (1 : ℚ)) := by
      rintro a b (h | h) <;>
        rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩
    rw [hmk, hmk, hmk]
    apply hcircle
    rcases zmod2_cases (k2CoordEquiv y 0) with h0 | h0 <;>
      rcases zmod2_cases (k2CoordEquiv y 1) with h1 | h1 <;>
      rcases zmod2_cases (k2CoordEquiv y 2) with h2 | h2
    all_goals
      dsimp only [k2ToK1Fin3]
      simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, h0, h1, h2, zero_sub, sub_zero, add_zero,
        zero_add, sub_self, hm1, h11, one_ne_zero, zero_ne_one, ite_true, ite_false,
        and_true, and_false]
      norm_num

private theorem k1_pairing_eq (x y : decompK1.toModule) :
    decompK1.toModule.toFiniteBilinearModule.pairing x y =
      ZMod.toRatAddCircle 2 (k1CoordEquiv x 0 * k1CoordEquiv y 1 +
        k1CoordEquiv y 0 * k1CoordEquiv x 1) +
      ZMod.toRatAddCircle 2 (k1CoordEquiv x 2 * k1CoordEquiv y 2) := by
  have hpi : decompK1.toModule.toFiniteBilinearModule.pairing x y =
      ∑ i : Fin 2, (decompK1.blocks i).toModule.toFiniteBilinearModule.pairing (x i) (y i) :=
    FiniteQuadraticModule.pi_pairing (fun i ↦ (decompK1.blocks i).toModule) x y
  rw [hpi, Fin.sum_univ_two]
  let x0 : FiniteQuadraticModule.dyadicU 1 := x 0
  let y0 : FiniteQuadraticModule.dyadicU 1 := y 0
  let x1 : FiniteQuadraticModule.dyadicCyclic 1 1 := x 1
  let y1 : FiniteQuadraticModule.dyadicCyclic 1 1 := y 1
  change (FiniteQuadraticModule.dyadicU 1).toFiniteBilinearModule.pairing x0 y0 +
      (FiniteQuadraticModule.dyadicCyclic 1 1).toFiniteBilinearModule.pairing x1 y1 = _
  have he : (FiniteQuadraticModule.dyadicU 1).toFiniteBilinearModule.pairing x0 y0 =
      ZMod.toRatAddCircle 2 (k1CoordEquiv x 0 * k1CoordEquiv y 1 +
        k1CoordEquiv y 0 * k1CoordEquiv x 1) := by
    rw [FiniteQuadraticModule.dyadicU_pairing 1 x0 y0]
    have hx0 : x0.1 = k1CoordEquiv x 0 := by
      rw [show (0 : Fin 3) = eK1Qudits ⟨0, 0⟩ from rfl, k1CoordEquiv, AddEquiv.trans_apply,
        quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK1Qudits hdimK1, castZMod_rfl,
        MTCDecomposition.carrierEquiv_apply]
      dsimp only [decompK1]
      exact (PrimeBlock.carrierEquiv_dyadicE 0 x0 0).symm
    have hx1 : x0.2 = k1CoordEquiv x 1 := by
      rw [show (1 : Fin 3) = eK1Qudits ⟨0, 1⟩ from rfl, k1CoordEquiv, AddEquiv.trans_apply,
        quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK1Qudits hdimK1, castZMod_rfl,
        MTCDecomposition.carrierEquiv_apply]
      dsimp only [decompK1]
      exact (PrimeBlock.carrierEquiv_dyadicE 0 x0 1).symm
    have hy0 : y0.1 = k1CoordEquiv y 0 := by
      rw [show (0 : Fin 3) = eK1Qudits ⟨0, 0⟩ from rfl, k1CoordEquiv, AddEquiv.trans_apply,
        quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK1Qudits hdimK1, castZMod_rfl,
        MTCDecomposition.carrierEquiv_apply]
      dsimp only [decompK1]
      exact (PrimeBlock.carrierEquiv_dyadicE 0 y0 0).symm
    have hy1 : y0.2 = k1CoordEquiv y 1 := by
      rw [show (1 : Fin 3) = eK1Qudits ⟨0, 1⟩ from rfl, k1CoordEquiv, AddEquiv.trans_apply,
        quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK1Qudits hdimK1, castZMod_rfl,
        MTCDecomposition.carrierEquiv_apply]
      dsimp only [decompK1]
      exact (PrimeBlock.carrierEquiv_dyadicE 0 y0 1).symm
    rw [hx0, hx1, hy0, hy1]; rfl
  have ha : (FiniteQuadraticModule.dyadicCyclic 1 1).toFiniteBilinearModule.pairing x1 y1 =
      ZMod.toRatAddCircle 2 (k1CoordEquiv x 2 * k1CoordEquiv y 2) := by
    let u := dyadicCyclic1PosEquiv x1
    let v := dyadicCyclic1PosEquiv y1
    have hx2 : u = k1CoordEquiv x 2 := by
      rw [show (2 : Fin 3) = eK1Qudits ⟨1, ()⟩ from rfl, k1CoordEquiv, AddEquiv.trans_apply,
        quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK1Qudits hdimK1, castZMod_rfl,
        MTCDecomposition.carrierEquiv_apply]
      dsimp only [decompK1]
      exact (PrimeBlock.carrierEquiv_dyadicA 0 x1 ()).symm
    have hy2 : v = k1CoordEquiv y 2 := by
      rw [show (2 : Fin 3) = eK1Qudits ⟨1, ()⟩ from rfl, k1CoordEquiv, AddEquiv.trans_apply,
        quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK1Qudits hdimK1, castZMod_rfl,
        MTCDecomposition.carrierEquiv_apply]
      dsimp only [decompK1]
      exact (PrimeBlock.carrierEquiv_dyadicA 0 y1 ()).symm
    have hu : x1 = ((u.val : ℤ) : ZMod (2 ^ 1)) := by change u = _; simp
    have hv : y1 = ((v.val : ℤ) : ZMod (2 ^ 1)) := by change v = _; simp
    conv_lhs => rw [hu, hv]
    rw [FiniteQuadraticModule.dyadicCyclic_pairing_intCast]
    conv_rhs =>
      rw [← hx2, ← hy2, show u * v = ((u.val * v.val : ℤ) : ZMod 2) by simp,
        ZMod.toRatAddCircle_intCast]
    congr 1; push_cast; ring
  rw [he, ha]

/-- Witness self-dual surface `Q = ⟨((0, 1), 0)⟩` on `decompK1` showing `K₁` and `K₂` produce
distinct codes yet are equivalent via one CNOT gate (`L1705-L1706`). -/
noncomputable def k1WitnessSurface : HigherGauging decompK1.toModule where
  Q := AddSubgroup.zmultiples (k1CoordEquiv.symm ![0, 1, 0])
  ξ := 0
  diag_eq g := by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp g.2
    have hcoord : k1CoordEquiv g.1 = ![0, (k : ZMod 2), 0] := by
      rw [← hk, map_zsmul, k1CoordEquiv.apply_symm_apply]
      ext i; fin_cases i <;> simp [zsmul_eq_mul]
    change (0 : AddCircle (1 : ℚ)) = decompK1.toModule.quadratic g.1
    rw [decompK1_quadratic_eq, hcoord]; simp

private theorem k1WitnessSurface_Q :
    k1WitnessSurface.Q = AddSubgroup.zmultiples (k1CoordEquiv.symm ![0, 1, 0]) := rfl

/-- Explicit witness for Section 5.2 (`K_1 ↔ K_2`): the same physical surface `k1WitnessSurface`
produces `⟨Z₁, X₂, Z₃⟩` in `K₁` and `⟨Z₁ Z₂, X₁ X₂, Z₃⟩` in `K₂` — distinct stabilizer codes
that are conjugated by the single CNOT gate `ctrlClifford (fun _ : Fin 3 ↦ 2) 1 0`. -/
theorem k1_k2_distinct_and_cnot_equivalent
    {S₁ S₂ : Subgroup (pauliGroup (fun _ : Fin 3 ↦ 2))}
    (hS₁ : IsStabilizerSubgroup (fun _ : Fin 3 ↦ 2) S₁)
    (hSab₁ : stabilizerAbelianSubgroup (fun _ : Fin 3 ↦ 2) S₁ =
      (codeMapSubgroup decompK1 (orbifoldSubgroup k1WitnessSurface)).map
        k1QuditBasisEquiv.toAddMonoidHom)
    (hS₂ : IsStabilizerSubgroup (fun _ : Fin 3 ↦ 2) S₂)
    (hSab₂ : stabilizerAbelianSubgroup (fun _ : Fin 3 ↦ 2) S₂ =
      (codeMapSubgroup decompK2 (orbifoldSubgroup
        (higherGaugingComap k1K2Isometry k1WitnessSurface))).map
        k2QuditBasisEquiv.toAddMonoidHom) :
    stabilizerAbelianSubgroup (fun _ : Fin 3 ↦ 2) S₁ ≠
      stabilizerAbelianSubgroup (fun _ : Fin 3 ↦ 2) S₂ ∧
    ((codeMapSubgroup decompK1 (orbifoldSubgroup k1WitnessSurface)).map
      k1QuditBasisEquiv.toAddMonoidHom).map
        (cliffordSymplecticEquiv (fun _ : Fin 3 ↦ 2)
          (ctrlClifford (fun _ : Fin 3 ↦ 2) 1 0 (by decide) rfl)).toAddMonoidHom =
      (codeMapSubgroup decompK2 (orbifoldSubgroup
        (higherGaugingComap k1K2Isometry k1WitnessSurface))).map
        k2QuditBasisEquiv.toAddMonoidHom ∧
    CodeEquivalent (fun _ : Fin 3 ↦ 2) S₁ S₂ := by
  have hk1_mem : ∀ pq : foldedBulk decompK1.toModule,
      pq ∈ orbifoldSubgroup k1WitnessSurface ↔
        k1CoordEquiv pq.1 0 = 0 ∧ k1CoordEquiv pq.2 0 = 0 ∧
        k1CoordEquiv pq.1 2 = k1CoordEquiv pq.2 2 := fun pq ↦ by
    rw [mem_orbifoldSubgroup_iff]; constructor
    · rintro ⟨hq, hsec⟩
      rw [k1WitnessSurface_Q] at hq
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
      have hc := congrArg k1CoordEquiv hk
      rw [map_zsmul, k1CoordEquiv.apply_symm_apply, map_sub] at hc
      have h0 : k1CoordEquiv pq.2 0 = k1CoordEquiv pq.1 0 :=
        sub_eq_zero.mp (by simpa [zsmul_eq_mul] using (congrFun hc 0).symm)
      have h2 : k1CoordEquiv pq.1 2 = k1CoordEquiv pq.2 2 :=
        (sub_eq_zero.mp (by simpa [zsmul_eq_mul] using (congrFun hc 2).symm)).symm
      have hpair := (mem_orbifoldSector_iff_pairing _ _ _).mp hsec
        ⟨k1CoordEquiv.symm ![0, 1, 0], AddSubgroup.mem_zmultiples _⟩
      change decompK1.toModule.toFiniteBilinearModule.pairing _ pq.1 + 0 = 0 at hpair
      rw [add_zero, k1_pairing_eq, k1CoordEquiv.apply_symm_apply] at hpair
      have hsimp : ZMod.toRatAddCircle 2 (k1CoordEquiv pq.1 0) = 0 := by
        simpa using hpair
      rw [ZMod.toRatAddCircle_eq_zero] at hsimp
      exact ⟨hsimp, h0.trans hsimp, h2⟩
    · rintro ⟨hp0, hq0, h2⟩
      have hq : pq.2 - pq.1 ∈ k1WitnessSurface.Q := by
        rw [k1WitnessSurface_Q, AddSubgroup.mem_zmultiples_iff]
        refine ⟨((k1CoordEquiv pq.2 1 - k1CoordEquiv pq.1 1).val : ℤ),
          k1CoordEquiv.injective ?_⟩
        ext i; fin_cases i
        · simp [map_sub, hp0, hq0]
        · simp [map_sub]
        · simp [map_sub, h2]
      refine ⟨hq, (mem_orbifoldSector_iff_pairing _ _ _).mpr fun h ↦ ?_⟩
      have hhmem : h.1 ∈ AddSubgroup.zmultiples (k1CoordEquiv.symm ![0, 1, 0]) := h.2
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hhmem
      change decompK1.toModule.toFiniteBilinearModule.pairing h.1 pq.1 + 0 = 0
      rw [add_zero, k1_pairing_eq]
      have hh : k1CoordEquiv h.1 = ![0, (k : ZMod 2), 0] := by
        rw [← hk, map_zsmul, k1CoordEquiv.apply_symm_apply]
        ext i; fin_cases i <;> simp [zsmul_eq_mul]
      rw [hh]; simp [hp0]
  have hk1_fwd : ∀ pq : foldedBulk decompK1.toModule,
      k1QuditBasisEquiv (foldedCodeEquiv decompK1 pq) =
        (k1CoordEquiv pq.2 - k1CoordEquiv pq.1,
         ![k1CoordEquiv pq.1 1, k1CoordEquiv pq.1 0, k1CoordEquiv pq.1 2]) := fun pq ↦ by
    rw [k1QuditBasisEquiv_apply, foldedCodeEquiv_apply]
    refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
    · dsimp only
      rw [← map_sub k1CoordEquiv pq.2 pq.1]; rfl
    · dsimp only
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by
        fin_cases k <;> [left; (right; left); (right; right)] <;> rfl
      rcases hk with rfl | rfl | rfl
      · conv_lhs => rw [show (0 : Fin 3) = eK1Qudits ⟨0, 0⟩ from rfl]
        rw [quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK1Qudits hdimK1, castZMod_rfl,
          MTCDecomposition.applyL_apply]
        dsimp only [decompK1]
        refine Eq.trans (PrimeBlock.applyL_dyadicE 0 _ 0) ?_
        change (pq.1 0 : ZMod 2 × ZMod 2).2 = k1CoordEquiv pq.1 1
        rw [show (1 : Fin 3) = eK1Qudits ⟨0, 1⟩ from rfl]
        dsimp only [k1CoordEquiv, AddEquiv.trans_apply]
        rw [quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK1Qudits hdimK1, castZMod_rfl,
          MTCDecomposition.carrierEquiv_apply]
        dsimp only [decompK1]
        exact (PrimeBlock.carrierEquiv_dyadicE 0 _ 1).symm
      · conv_lhs => rw [show (1 : Fin 3) = eK1Qudits ⟨0, 1⟩ from rfl]
        rw [quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK1Qudits hdimK1, castZMod_rfl,
          MTCDecomposition.applyL_apply]
        dsimp only [decompK1]
        refine Eq.trans (PrimeBlock.applyL_dyadicE 0 _ 1) ?_
        change (pq.1 0 : ZMod 2 × ZMod 2).1 = k1CoordEquiv pq.1 0
        rw [show (0 : Fin 3) = eK1Qudits ⟨0, 0⟩ from rfl]
        dsimp only [k1CoordEquiv, AddEquiv.trans_apply]
        rw [quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK1Qudits hdimK1, castZMod_rfl,
          MTCDecomposition.carrierEquiv_apply]
        dsimp only [decompK1]
        exact (PrimeBlock.carrierEquiv_dyadicE 0 _ 0).symm
      · conv_lhs => rw [show (2 : Fin 3) = eK1Qudits ⟨1, ()⟩ from rfl]
        rw [quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK1Qudits hdimK1, castZMod_rfl,
          MTCDecomposition.applyL_apply]
        dsimp only [decompK1]
        refine Eq.trans (PrimeBlock.applyL_dyadicA 0 _ ()) ?_
        change (pq.1 1 : ZMod 2) = k1CoordEquiv pq.1 2
        rw [show (2 : Fin 3) = eK1Qudits ⟨1, ()⟩ from rfl]
        dsimp only [k1CoordEquiv, AddEquiv.trans_apply]
        rw [quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK1Qudits hdimK1, castZMod_rfl,
          MTCDecomposition.carrierEquiv_apply]
        dsimp only [decompK1]
        exact (PrimeBlock.carrierEquiv_dyadicA 0 _ ()).symm
  have hk1_inv : ∀ uv : AbelianPauli (fun _ : Fin 3 ↦ 2),
      let w := (foldedCodeEquiv decompK1).symm (k1QuditBasisEquiv.symm uv)
      k1CoordEquiv w.1 0 = uv.2 1 ∧ k1CoordEquiv w.2 0 = uv.2 1 + uv.1 0 ∧
      k1CoordEquiv w.1 2 = uv.2 2 ∧ k1CoordEquiv w.2 2 = uv.2 2 + uv.1 2 := by
    intro uv w
    have happ : k1QuditBasisEquiv (foldedCodeEquiv decompK1 w) = uv := by
      dsimp only [w]; rw [(foldedCodeEquiv decompK1).apply_symm_apply,
        k1QuditBasisEquiv.apply_symm_apply]
    rw [hk1_fwd w] at happ
    have h1 := congrArg Prod.fst happ; have h2 := congrArg Prod.snd happ
    have hb0 : k1CoordEquiv w.1 0 = uv.2 1 := congrFun h2 1
    have hb2 : k1CoordEquiv w.1 2 = uv.2 2 := congrFun h2 2
    have ha0 : k1CoordEquiv w.2 0 - k1CoordEquiv w.1 0 = uv.1 0 := congrFun h1 0
    have ha2 : k1CoordEquiv w.2 2 - k1CoordEquiv w.1 2 = uv.1 2 := congrFun h1 2
    exact ⟨hb0, by linear_combination ha0 + hb0, hb2, by linear_combination ha2 + hb2⟩
  have hW1 : (codeMapSubgroup decompK1 (orbifoldSubgroup k1WitnessSurface)).map
      k1QuditBasisEquiv.toAddMonoidHom =
      AddSubgroup.closure {(0, ![1, 0, 0]), (![0, 1, 0], 0), (0, ![0, 0, 1])} := by
    have hmem : ∀ uv : AbelianPauli (fun _ : Fin 3 ↦ 2),
        uv ∈ AddSubgroup.closure
          ({(0, ![1, 0, 0]), (![0, 1, 0], 0), (0, ![0, 0, 1])} :
            Set (AbelianPauli (fun _ : Fin 3 ↦ 2))) ↔
          uv.1 0 = 0 ∧ uv.2 1 = 0 ∧ uv.1 2 = 0 := fun uv ↦ by
      constructor
      · intro h
        induction h using AddSubgroup.closure_induction with
        | mem u hu =>
          rcases hu with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
        | zero => exact ⟨rfl, rfl, rfl⟩
        | add u v _ _ ihu ihv =>
          exact ⟨by simp [ihu.1, ihv.1], by simp [ihu.2.1, ihv.2.1],
            by simp [ihu.2.2, ihv.2.2]⟩
        | neg u _ ih => exact ⟨by simp [ih.1], by simp [ih.2.1], by simp [ih.2.2]⟩
      · rintro ⟨hu0, hv1, hu2⟩
        have heq : uv = (uv.2 0).val • (0, ![1, 0, 0]) + (uv.1 1).val • (![0, 1, 0], 0) +
            (uv.2 2).val • (0, ![0, 0, 1]) := by
          refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
            fin_cases i <;> simp [hu0, hv1, hu2]
        rw [heq]
        refine AddSubgroup.add_mem _ (AddSubgroup.add_mem _
          (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
          (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) _))
          (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
    ext uv
    rw [AddSubgroup.mem_map_equiv, mem_codeMapSubgroup_iff, hk1_mem, hmem]
    have hinv := hk1_inv uv
    rw [hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by linear_combination h2 - h1, h1, by linear_combination -h3⟩
    · rintro ⟨h0, h1, h2⟩
      exact ⟨h1, by rw [h1, h0, add_zero], by rw [h2, add_zero]⟩
  have hk2_fwd : ∀ pq : foldedBulk decompK2.toModule,
      k2QuditBasisEquiv (foldedCodeEquiv decompK2 pq) =
        (k2CoordEquiv pq.2 - k2CoordEquiv pq.1, k2CoordEquiv pq.1) := fun pq ↦ by
    rw [k2QuditBasisEquiv_apply, foldedCodeEquiv_apply]
    refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
    · dsimp only
      rw [← map_sub k2CoordEquiv pq.2 pq.1]; rfl
    · dsimp only
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by
        fin_cases k <;> [left; (right; left); (right; right)] <;> rfl
      rcases hk with rfl | rfl | rfl
      · conv_lhs => rw [show (0 : Fin 3) = eK2Qudits ⟨0, ()⟩ from rfl]
        rw [quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK2Qudits hdimK2, castZMod_rfl,
          MTCDecomposition.applyL_apply]
        dsimp only [decompK2]
        refine Eq.trans (PrimeBlock.applyL_dyadicA 0 _ ()) ?_
        change (pq.1 0 : ZMod 2) = k2CoordEquiv pq.1 0
        conv_rhs => rw [show (0 : Fin 3) = eK2Qudits ⟨0, ()⟩ from rfl]
        dsimp only [k2CoordEquiv, AddEquiv.trans_apply]
        rw [quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK2Qudits hdimK2, castZMod_rfl,
          MTCDecomposition.carrierEquiv_apply]
        dsimp only [decompK2]
        exact (PrimeBlock.carrierEquiv_dyadicA 0 _ ()).symm
      · conv_lhs => rw [show (1 : Fin 3) = eK2Qudits ⟨1, ()⟩ from rfl]
        rw [quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK2Qudits hdimK2, castZMod_rfl,
          MTCDecomposition.applyL_apply]
        dsimp only [decompK2]
        refine Eq.trans (PrimeBlock.applyL_dyadicB 0 _ ()) ?_
        refine Eq.trans (CharTwo.neg_eq _) ?_
        change (pq.1 1 : ZMod 2) = k2CoordEquiv pq.1 1
        conv_rhs => rw [show (1 : Fin 3) = eK2Qudits ⟨1, ()⟩ from rfl]
        dsimp only [k2CoordEquiv, AddEquiv.trans_apply]
        rw [quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK2Qudits hdimK2, castZMod_rfl,
          MTCDecomposition.carrierEquiv_apply]
        dsimp only [decompK2]
        exact (PrimeBlock.carrierEquiv_dyadicB 0 _ ()).symm
      · conv_lhs => rw [show (2 : Fin 3) = eK2Qudits ⟨2, ()⟩ from rfl]
        rw [quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK2Qudits hdimK2, castZMod_rfl,
          MTCDecomposition.applyL_apply]
        dsimp only [decompK2]
        refine Eq.trans (PrimeBlock.applyL_dyadicA 0 _ ()) ?_
        change (pq.1 2 : ZMod 2) = k2CoordEquiv pq.1 2
        conv_rhs => rw [show (2 : Fin 3) = eK2Qudits ⟨2, ()⟩ from rfl]
        dsimp only [k2CoordEquiv, AddEquiv.trans_apply]
        rw [quditBasisAddEquiv_apply_eq (d := fun _ : Fin 3 ↦ 2) eK2Qudits hdimK2, castZMod_rfl,
          MTCDecomposition.carrierEquiv_apply]
        dsimp only [decompK2]
        exact (PrimeBlock.carrierEquiv_dyadicA 0 _ ()).symm
  have hk2_inv : ∀ uv : AbelianPauli (fun _ : Fin 3 ↦ 2),
      let w := (foldedCodeEquiv decompK2).symm (k2QuditBasisEquiv.symm uv)
      k2CoordEquiv w.1 = uv.2 ∧ k2CoordEquiv w.2 = uv.2 + uv.1 := by
    intro uv w
    have happ : k2QuditBasisEquiv (foldedCodeEquiv decompK2 w) = uv := by
      dsimp only [w]; rw [(foldedCodeEquiv decompK2).apply_symm_apply,
        k2QuditBasisEquiv.apply_symm_apply]
    rw [hk2_fwd w] at happ
    have h1 := congrArg Prod.fst happ; have h2 := congrArg Prod.snd happ
    dsimp only at h1 h2
    exact ⟨h2, by rw [← h1, h2, add_sub_cancel]⟩
  have hW2 : (codeMapSubgroup decompK2 (orbifoldSubgroup
        (higherGaugingComap k1K2Isometry k1WitnessSurface))).map
      k2QuditBasisEquiv.toAddMonoidHom =
      AddSubgroup.closure {(0, ![1, 1, 0]), (![1, 1, 0], 0), (0, ![0, 0, 1])} := by
    have hmem : ∀ uv : AbelianPauli (fun _ : Fin 3 ↦ 2),
        uv ∈ AddSubgroup.closure
          ({(0, ![1, 1, 0]), (![1, 1, 0], 0), (0, ![0, 0, 1])} :
            Set (AbelianPauli (fun _ : Fin 3 ↦ 2))) ↔
          uv.1 0 + uv.1 1 = 0 ∧ uv.2 0 + uv.2 1 = 0 ∧ uv.1 2 = 0 := fun uv ↦ by
      have h2 : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
      constructor
      · intro h
        induction h using AddSubgroup.closure_induction with
        | mem u hu =>
          rcases hu with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
        | zero => exact ⟨by simp, by simp, rfl⟩
        | add u v _ _ ihu ihv =>
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
          exact ⟨by linear_combination ihu.1 + ihv.1,
            by linear_combination ihu.2.1 + ihv.2.1, by simp [ihu.2.2, ihv.2.2]⟩
        | neg u _ ih =>
          simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]
          exact ⟨by linear_combination -ih.1, by linear_combination -ih.2.1, by simp [ih.2.2]⟩
      · rintro ⟨hu01, hv01, hu2⟩
        have hu1 : uv.1 1 = uv.1 0 := by linear_combination h2 (uv.1 1) - hu01
        have hv1 : uv.2 1 = uv.2 0 := by linear_combination h2 (uv.2 1) - hv01
        have heq : uv = (uv.2 0).val • (0, ![1, 1, 0]) + (uv.1 0).val • (![1, 1, 0], 0) +
            (uv.2 2).val • (0, ![0, 0, 1]) := by
          refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
            fin_cases i <;> simp [hu1, hv1, hu2]
        rw [heq]
        refine AddSubgroup.add_mem _ (AddSubgroup.add_mem _
          (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
          (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) _))
          (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
    ext uv
    rw [AddSubgroup.mem_map_equiv, mem_codeMapSubgroup_iff,
      mem_orbifoldSubgroup_higherGaugingComap_iff, hk1_mem, hmem]
    have hinv := hk2_inv uv
    have hmap : ∀ y : decompK2.toModule,
        k1CoordEquiv (k1K2Isometry y) = k2ToK1Fin3 (k2CoordEquiv y) := fun y ↦ by
      have h1 : k1K2Isometry y = k1CoordEquiv.symm (k2ToK1Fin3 (k2CoordEquiv y)) := by
        change k1K2Isometry.toLinearEquiv y = _
        dsimp only [k1K2Isometry]
        rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
          AddEquiv.coe_toIntLinearEquiv, AddEquiv.coe_toIntLinearEquiv]
        rfl
      rw [h1, k1CoordEquiv.apply_symm_apply]
    rw [hmap, hmap, hinv.1, hinv.2]
    dsimp [k2ToK1Fin3]
    have h2 : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
    constructor
    · rintro ⟨hb, ha, hc⟩
      have ha' : (uv.1 0 - uv.1 1) + (uv.2 0 - uv.2 1) = 0 := by linear_combination ha
      have hb' : uv.2 0 + uv.2 1 = 0 := by
        simpa [sub_eq_add_neg, CharTwo.neg_eq] using hb
      have hc' : uv.1 2 = 0 := by linear_combination hb - ha - hc
      exact ⟨by linear_combination ha' - hb + h2 (uv.1 1), hb', hc'⟩
    · rintro ⟨ha, hb, hc⟩
      have hb' : uv.2 0 - uv.2 1 = 0 := by linear_combination hb - h2 (uv.2 1)
      have ha' : (uv.2 0 + uv.1 0) - (uv.2 1 + uv.1 1) = 0 := by
        linear_combination hb + ha - h2 (uv.2 1) - h2 (uv.1 1)
      exact ⟨hb', ha', by linear_combination hb' - ha' - hc⟩
  have hne : stabilizerAbelianSubgroup (fun _ : Fin 3 ↦ 2) S₁ ≠
      stabilizerAbelianSubgroup (fun _ : Fin 3 ↦ 2) S₂ := by
    rw [hSab₁, hSab₂, hW1, hW2]; intro heq
    have hin : ((0, ![1, 0, 0]) : AbelianPauli (fun _ : Fin 3 ↦ 2)) ∈
        AddSubgroup.closure {(0, ![1, 1, 0]), (![1, 1, 0], 0), (0, ![0, 0, 1])} := by
      rw [← heq]; exact AddSubgroup.subset_closure (by simp)
    have hbad : ∀ u ∈ AddSubgroup.closure
        ({(0, ![1, 1, 0]), (![1, 1, 0], 0), (0, ![0, 0, 1])} :
          Set (AbelianPauli (fun _ : Fin 3 ↦ 2))), u.2 0 + u.2 1 = 0 := fun u hu ↦ by
      induction hu using AddSubgroup.closure_induction with
      | mem x hx => rcases hx with rfl | rfl | rfl <;> decide
      | zero => simp
      | add x y _ _ ihx ihy =>
        simp only [Prod.snd_add, Pi.add_apply]; exact by linear_combination ihx + ihy
      | neg x _ ih => simp only [Prod.snd_neg, Pi.neg_apply]; exact by linear_combination -ih
    have h0 := hbad _ hin; revert h0; decide
  let U := ctrlClifford (fun _ : Fin 3 ↦ 2) 1 0 (by decide) rfl
  have hcnot : ((codeMapSubgroup decompK1 (orbifoldSubgroup k1WitnessSurface)).map
      k1QuditBasisEquiv.toAddMonoidHom).map (cliffordSymplecticEquiv _ U).toAddMonoidHom =
      (codeMapSubgroup decompK2 (orbifoldSubgroup
        (higherGaugingComap k1K2Isometry k1WitnessSurface))).map
        k2QuditBasisEquiv.toAddMonoidHom := by
    rw [hW1, hW2, AddMonoidHom.map_closure, Set.image_insert_eq, Set.image_insert_eq,
      Set.image_singleton]
    have hg1 : cliffordSymplecticEquiv (fun _ : Fin 3 ↦ 2) U (0, ![1, 0, 0]) =
        (0, ![1, 1, 0]) := by
      dsimp only [U]; rw [cliffordSymplecticEquiv_ctrlClifford]
      refine Prod.ext (funext fun i ↦ by fin_cases i <;> (simp only [castZMod_rfl]; decide))
        (funext fun i ↦ by fin_cases i <;> (simp only [castZMod_rfl]; decide))
    have hg2 : cliffordSymplecticEquiv (fun _ : Fin 3 ↦ 2) U (![0, 1, 0], 0) =
        (![1, 1, 0], 0) := by
      dsimp only [U]; rw [cliffordSymplecticEquiv_ctrlClifford]
      refine Prod.ext (funext fun i ↦ by fin_cases i <;> (simp only [castZMod_rfl]; decide))
        (funext fun i ↦ by fin_cases i <;> (simp only [castZMod_rfl]; decide))
    have hg3 : cliffordSymplecticEquiv (fun _ : Fin 3 ↦ 2) U (0, ![0, 0, 1]) =
        (0, ![0, 0, 1]) := by
      dsimp only [U]; rw [cliffordSymplecticEquiv_ctrlClifford]
      refine Prod.ext (funext fun i ↦ by fin_cases i <;> (simp only [castZMod_rfl]; decide))
        (funext fun i ↦ by fin_cases i <;> (simp only [castZMod_rfl]; decide))
    change AddSubgroup.closure {cliffordSymplecticEquiv _ U (0, ![1, 0, 0]),
      cliffordSymplecticEquiv _ U (![0, 1, 0], 0),
      cliffordSymplecticEquiv _ U (0, ![0, 0, 1])} = _
    rw [hg1, hg2, hg3]
  exact ⟨hne, hcnot, codeEquivalent_of_symplectic_map _ hS₁ hS₂ hSab₁ hSab₂ U hcnot⟩

/-- **General Section 5.2 Equivalence Theorem (`L1705-L1706`)**: for *any* self-dual surface
operator `D` on `decompK1` (`D(ℤ₂) × SU(2)₁`), its code in `K₁` and the code of its dual
pullback `higherGaugingComap k1K2Isometry D` in `K₂` (`SU(2)₁ × SU(2)_{-1} × SU(2)₁`) are
always Clifford equivalent. -/
theorem k1_k2_codeEquivalent_for_all_selfDual
    (D : HigherGauging decompK1.toModule) (hD : IsSelfDualSurface D)
    {S₁ S₂ : Subgroup (pauliGroup (fun _ : Fin 3 ↦ 2))}
    (hS₁ : IsStabilizerSubgroup (fun _ : Fin 3 ↦ 2) S₁)
    (hSab₁ : stabilizerAbelianSubgroup (fun _ : Fin 3 ↦ 2) S₁ =
      (codeMapSubgroup decompK1 (orbifoldSubgroup D)).map k1QuditBasisEquiv.toAddMonoidHom)
    (hS₂ : IsStabilizerSubgroup (fun _ : Fin 3 ↦ 2) S₂)
    (hSab₂ : stabilizerAbelianSubgroup (fun _ : Fin 3 ↦ 2) S₂ =
      (codeMapSubgroup decompK2 (orbifoldSubgroup
        (higherGaugingComap k1K2Isometry D))).map k2QuditBasisEquiv.toAddMonoidHom) :
    CodeEquivalent (fun _ : Fin 3 ↦ 2) S₁ S₂ := by
  have hLag1 : IsSymplecticLagrangian (fun _ : Fin 3 ↦ 2)
      ((codeMapSubgroup decompK1 (orbifoldSubgroup D)).map k1QuditBasisEquiv.toAddMonoidHom) :=
    (isSymplecticLagrangian_map_abelianPauliAddEquiv eK1Qudits hdimK1 _).mpr
      ((isSymplecticLagrangian_codeMapSubgroup_iff decompK1 D).mpr hD)
  have hLag2 : IsSymplecticLagrangian (fun _ : Fin 3 ↦ 2)
      ((codeMapSubgroup decompK2 (orbifoldSubgroup
        (higherGaugingComap k1K2Isometry D))).map k2QuditBasisEquiv.toAddMonoidHom) :=
    (isSymplecticLagrangian_map_abelianPauliAddEquiv eK2Qudits hdimK2 _).mpr
      ((isSymplecticLagrangian_codeMapSubgroup_iff decompK2 _).mpr
        ((isSelfDualSurface_higherGaugingComap_iff k1K2Isometry D).mpr hD))
  have h2all : ∀ w : AbelianPauli (fun _ : Fin 3 ↦ 2), (2 : ℕ) • w = 0 := fun w ↦
    Prod.ext (funext fun i ↦ by fin_cases i <;> simp [nsmul_eq_mul, zmod2_two_eq_zero])
      (funext fun i ↦ by fin_cases i <;> simp [nsmul_eq_mul, zmod2_two_eq_zero])
  have elem2_equiv : ∀ (W : AddSubgroup (AbelianPauli (fun _ : Fin 3 ↦ 2))),
      IsSymplecticLagrangian (fun _ : Fin 3 ↦ 2) W →
        Nonempty (W ≃+ (Fin 3 → ZMod 2)) := by
    intro W hLag
    classical
    have hW : Nat.card W = 8 := by
      have hc := ((isSymplecticLagrangian_iff_card _ W).mp hLag).2
      simpa using hc
    obtain ⟨κ, hκfin, n, hn, ⟨e₀⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' W
    let _ : ∀ i : κ, NeZero (n i) := fun i ↦ ⟨by have := hn i; omega⟩
    have hn2 : ∀ i : κ, n i = 2 := fun i ↦ by
      let y : DirectSum κ (fun j ↦ ZMod (n j)) := DirectSum.of _ i 1
      have h0 : (2 : ℕ) • e₀.symm y = 0 := Subtype.ext (h2all _)
      have hy0 : (2 : ℕ) • y = 0 :=
        e₀.symm.injective (by rw [map_nsmul, h0, map_zero])
      have hdi := congrArg (fun f : DirectSum κ (fun j ↦ ZMod (n j)) ↦ f i) hy0
      rw [DirectSum.smul_apply] at hdi
      dsimp only [y] at hdi
      rw [DirectSum.of_eq_same] at hdi
      have hi : ((2 : ℕ) : ZMod (n i)) = 0 := by simpa [nsmul_eq_mul] using hdi
      have hdvd : n i ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (n i)).mp hi
      have hle : n i ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      have hgt := hn i
      omega
    let eDS : DirectSum κ (fun i ↦ ZMod (n i)) ≃+ (∀ i : κ, ZMod (n i)) :=
      (DFinsupp.linearEquivFunOnFintype (R := ℤ) :
        (DirectSum κ fun k ↦ ZMod (n k)) ≃ₗ[ℤ] ∀ k : κ, ZMod (n k)).toAddEquiv
    have hcard_eq : Nat.card (∀ i : κ, ZMod (n i)) = 8 := by
      rw [← hW, Nat.card_congr (e₀.trans eDS).symm.toEquiv]
    have hpow : 2 ^ Fintype.card κ = 2 ^ 3 := by
      rw [Nat.card_pi] at hcard_eq
      simp_rw [Nat.card_zmod, hn2, Finset.prod_const, Finset.card_univ] at hcard_eq
      exact hcard_eq.trans (by decide)
    have hκ3 : Fintype.card κ = 3 := Nat.pow_right_injective (by decide : 1 < 2) hpow
    let eκ : κ ≃ Fin 3 := Fintype.equivFinOfCardEq hκ3
    exact ⟨e₀.trans (eDS.trans (quditBasisAddEquiv eκ hn2))⟩
  obtain ⟨U₁, hU₁⟩ := exists_clifford_map_eq_pureZ_of_uniform 3 2 _ hLag1 (elem2_equiv _ hLag1)
  obtain ⟨U₂, hU₂⟩ := exists_clifford_map_eq_pureZ_of_uniform 3 2 _ hLag2 (elem2_equiv _ hLag2)
  let W₁ := (codeMapSubgroup decompK1 (orbifoldSubgroup D)).map k1QuditBasisEquiv.toAddMonoidHom
  let W₂ := (codeMapSubgroup decompK2 (orbifoldSubgroup
    (higherGaugingComap k1K2Isometry D))).map k2QuditBasisEquiv.toAddMonoidHom
  have hcomp : (cliffordSymplecticEquiv (fun _ : Fin 3 ↦ 2) (U₂⁻¹ * U₁)).toAddMonoidHom =
      (cliffordSymplecticEquiv (fun _ : Fin 3 ↦ 2) U₂⁻¹).toAddMonoidHom.comp
        (cliffordSymplecticEquiv (fun _ : Fin 3 ↦ 2) U₁).toAddMonoidHom :=
    AddMonoidHom.ext fun x ↦ cliffordSymplecticEquiv_mul _ U₂⁻¹ U₁ x
  have hcomp2 : (cliffordSymplecticEquiv (fun _ : Fin 3 ↦ 2) U₂⁻¹).toAddMonoidHom.comp
        (cliffordSymplecticEquiv (fun _ : Fin 3 ↦ 2) U₂).toAddMonoidHom =
      AddMonoidHom.id _ :=
    AddMonoidHom.ext fun x ↦ by
      change cliffordSymplecticEquiv _ U₂⁻¹ (cliffordSymplecticEquiv _ U₂ x) = x
      rw [← cliffordSymplecticEquiv_mul, inv_mul_cancel, cliffordSymplecticEquiv_one]
  have hmap : W₁.map (cliffordSymplecticEquiv (fun _ : Fin 3 ↦ 2) (U₂⁻¹ * U₁)).toAddMonoidHom =
      W₂ := by
    calc W₁.map (cliffordSymplecticEquiv _ (U₂⁻¹ * U₁)).toAddMonoidHom
        = W₁.map ((cliffordSymplecticEquiv _ U₂⁻¹).toAddMonoidHom.comp
            (cliffordSymplecticEquiv _ U₁).toAddMonoidHom) := by rw [hcomp]
      _ = (W₁.map (cliffordSymplecticEquiv _ U₁).toAddMonoidHom).map
            (cliffordSymplecticEquiv _ U₂⁻¹).toAddMonoidHom := (AddSubgroup.map_map _ _ _).symm
      _ = (pureZSubgroup _).map (cliffordSymplecticEquiv _ U₂⁻¹).toAddMonoidHom := by rw [hU₁]
      _ = (W₂.map (cliffordSymplecticEquiv _ U₂).toAddMonoidHom).map
            (cliffordSymplecticEquiv _ U₂⁻¹).toAddMonoidHom := by rw [hU₂]
      _ = W₂.map ((cliffordSymplecticEquiv _ U₂⁻¹).toAddMonoidHom.comp
            (cliffordSymplecticEquiv _ U₂).toAddMonoidHom) := AddSubgroup.map_map _ _ _
      _ = W₂ := by rw [hcomp2, AddSubgroup.map_id]
  exact codeEquivalent_of_symplectic_map _ hS₁ hS₂ hSab₁ hSab₂ (U₂⁻¹ * U₁) hmap

end BulkDualityK1K2

/-! ### 2. Section 5.3 & Erratum 4 ($E_2$ Anomaly-Connectivity Counterexample, `L1764`) -/

section AnomalyConnectivityCounterexample

/-- Single-block decomposition for the Toric Code $E_2$ (`dyadicU 1`). -/
abbrev e2Decomp : MTCDecomposition := ⟨1, fun _ ↦ .dyadicE 0⟩

private noncomputable def e2BlockToDyadicU1 :
    FiniteQuadraticModule.Isometry (e2Decomp.blocks 0).toModule
      (FiniteQuadraticModule.dyadicU 1) where
  toLinearEquiv :=
    { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_app' _ := rfl

/-- Canonical isometry identifying `e2Decomp.toModule` with `dyadicU 1`. -/
noncomputable def e2ToDyadicU1 :
    FiniteQuadraticModule.Isometry e2Decomp.toModule (FiniteQuadraticModule.dyadicU 1) :=
  (fin1BlockIsometry (e2Decomp.blocks 0)).trans e2BlockToDyadicU1

@[simp] theorem e2ToDyadicU1_apply (x : e2Decomp.toModule) : e2ToDyadicU1 x = x 0 := by rfl

/-- Classification of self-dual surfaces among the `e2rFamily 1` members (`i ∈ {0, 1, 2, 4}`). -/
theorem isSelfDualSurface_e2rFamily_selfDual_cases (i : Fin 7)
    (hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4) : IsSelfDualSurface (e2rFamily 1 i) := by
  rcases hi with rfl | rfl | rfl | rfl
  · rw [e2rFamily_zero_eq_cardy]; exact isSelfDualSurface_cardyGauging _
  · rw [e2rFamily_one,
      isSelfDualSurface_iff_xi_symm (FiniteQuadraticModule.isNondegenerate_dyadicU 1)]
    intro g h
    rw [e2rTrivialGauging_xi, e2rTrivialGauging_xi]
    have hg : g.1 ∈ AddSubgroup.zmultiples ((0, 1) : FiniteQuadraticModule.dyadicU 1) :=
      (congrArg (g.1 ∈ ·) (e2rTrivialGauging_Q 1 _)).mp g.2
    have hm : h.1 ∈ AddSubgroup.zmultiples ((0, 1) : FiniteQuadraticModule.dyadicU 1) :=
      (congrArg (h.1 ∈ ·) (e2rTrivialGauging_Q 1 _)).mp h.2
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hg
    obtain ⟨m, hm'⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
    have hg1 : g.1.1 = 0 := by
      have hk1 : k • (0 : ZMod 2) = g.1.1 := congrArg Prod.fst hk
      rw [smul_zero] at hk1; exact hk1.symm
    have hh1 : h.1.1 = 0 := by
      have hm1 : m • (0 : ZMod 2) = h.1.1 := congrArg Prod.fst hm'
      rw [smul_zero] at hm1; exact hm1.symm
    rw [hg1, hh1, zero_mul, zero_mul]
  · rw [e2rFamily_two,
      isSelfDualSurface_iff_xi_symm (FiniteQuadraticModule.isNondegenerate_dyadicU 1)]
    intro g h
    rw [e2rTrivialGauging_xi, e2rTrivialGauging_xi]
    have hg : g.1 ∈ AddSubgroup.zmultiples ((1, 0) : FiniteQuadraticModule.dyadicU 1) :=
      (congrArg (g.1 ∈ ·) (e2rTrivialGauging_Q 1 _)).mp g.2
    have hm : h.1 ∈ AddSubgroup.zmultiples ((1, 0) : FiniteQuadraticModule.dyadicU 1) :=
      (congrArg (h.1 ∈ ·) (e2rTrivialGauging_Q 1 _)).mp h.2
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hg
    obtain ⟨m, hm'⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
    have hg2 : g.1.2 = 0 := by
      have hk2 : k • (0 : ZMod 2) = g.1.2 := congrArg Prod.snd hk
      rw [smul_zero] at hk2; exact hk2.symm
    have hh2 : h.1.2 = 0 := by
      have hm2 : m • (0 : ZMod 2) = h.1.2 := congrArg Prod.snd hm'
      rw [smul_zero] at hm2; exact hm2.symm
    rw [hg2, hh2, mul_zero, mul_zero]
  · rw [e2rFamily_four,
      isSelfDualSurface_iff_xi_symm (FiniteQuadraticModule.isNondegenerate_dyadicU 1)]
    intro g h
    rw [e2rTrivialGauging_xi, e2rTrivialGauging_xi]
    have hg : g.1 ∈ AddSubgroup.zmultiples ((1, -1) : FiniteQuadraticModule.dyadicU 1) :=
      (congrArg (g.1 ∈ ·) (e2rTrivialGauging_Q 1 _)).mp g.2
    have hm : h.1 ∈ AddSubgroup.zmultiples ((1, -1) : FiniteQuadraticModule.dyadicU 1) :=
      (congrArg (h.1 ∈ ·) (e2rTrivialGauging_Q 1 _)).mp h.2
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hg
    obtain ⟨m, hm'⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
    have h1g : g.1.1 = (k : ZMod 2) := by
      have hk1 : k • (1 : ZMod 2) = g.1.1 := congrArg Prod.fst hk
      simpa [zsmul_eq_mul] using hk1.symm
    have h2g : g.1.2 = -(k : ZMod 2) := by
      have hk2 : k • (-1 : ZMod 2) = g.1.2 := congrArg Prod.snd hk
      simpa [zsmul_eq_mul] using hk2.symm
    have h1h : h.1.1 = (m : ZMod 2) := by
      have hm1 : m • (1 : ZMod 2) = h.1.1 := congrArg Prod.fst hm'
      simpa [zsmul_eq_mul] using hm1.symm
    have h2h : h.1.2 = -(m : ZMod 2) := by
      have hm2 : m • (-1 : ZMod 2) = h.1.2 := congrArg Prod.snd hm'
      simpa [zsmul_eq_mul] using hm2.symm
    rw [h1g, h2g, h1h, h2h]; congr 1; ring

private theorem not_isSelfDualLagrangian_of_witness
    {A : FiniteQuadraticModule.{0}}
    (L : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L})
    {pq : foldedBulk A} (hmem : pq ∈ L.1) (hnmem : (pq.2, pq.1) ∉ L.1) :
    ¬ IsSelfDualLagrangian L := by
  intro hSD
  obtain ⟨D, hSD', hEq⟩ := (isSelfDualLagrangian_iff L).mp hSD
  have h1 : (pq.2, pq.1) ∈ orbifoldSubgroup (dualGauging D) := by
    rw [orbifoldSubgroup_dualGauging, mem_dualSubgroup_iff, hEq]; exact hmem
  rw [((isSelfDualSurface_iff D).mp hSD'), hEq] at h1
  exact hnmem h1

/-- Exact classification of the 4 self-dual Lagrangian subgroups of `E_2 = dyadicU 1`. -/
theorem e2_selfDualLagrangian_iff
    (L : {L : AddSubgroup (foldedBulk (FiniteQuadraticModule.dyadicU 1)) //
      (foldedBulk (FiniteQuadraticModule.dyadicU 1)).IsLagrangian L}) :
    IsSelfDualLagrangian L ↔
      L.1 = orbifoldSubgroup (e2rFamily 1 0) ∨ L.1 = orbifoldSubgroup (e2rFamily 1 1) ∨
      L.1 = orbifoldSubgroup (e2rFamily 1 2) ∨ L.1 = orbifoldSubgroup (e2rFamily 1 4) := by
  constructor
  · intro hSD
    rcases e2_lagrangian_exhaustive L with h0 | h1 | h2 | h4 | h5 | h6
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr h4))
    · exfalso
      refine not_isSelfDualLagrangian_of_witness L (pq := ((0, 0), (0, 1))) ?_ ?_ hSD
      · rw [h5, mem_orbifoldSubgroup_e2rFamily_five_iff]; exact ⟨rfl, rfl⟩
      · rw [h5, mem_orbifoldSubgroup_e2rFamily_five_iff]; rintro ⟨hbad, _⟩
        change (1 : ZMod 2) = 0 at hbad; revert hbad; decide
    · exfalso
      refine not_isSelfDualLagrangian_of_witness L (pq := ((0, 1), (0, 0))) ?_ ?_ hSD
      · rw [h6, mem_orbifoldSubgroup_e2rFamily_six_iff]; exact ⟨by decide, by decide⟩
      · rw [h6, mem_orbifoldSubgroup_e2rFamily_six_iff]; rintro ⟨hbad, _⟩
        change (1 : ZMod 2) = (2 : ZMod 2) * 0 at hbad; revert hbad; decide
  · rintro (h | h | h | h)
    · exact (isSelfDualLagrangian_iff L).mpr
        ⟨e2rFamily 1 0, isSelfDualSurface_e2rFamily_selfDual_cases 0 (by simp), h.symm⟩
    · exact (isSelfDualLagrangian_iff L).mpr
        ⟨e2rFamily 1 1, isSelfDualSurface_e2rFamily_selfDual_cases 1 (by simp), h.symm⟩
    · exact (isSelfDualLagrangian_iff L).mpr
        ⟨e2rFamily 1 2, isSelfDualSurface_e2rFamily_selfDual_cases 2 (by simp), h.symm⟩
    · exact (isSelfDualLagrangian_iff L).mpr
        ⟨e2rFamily 1 4, isSelfDualSurface_e2rFamily_selfDual_cases 4 (by simp), h.symm⟩

private theorem one_lt_card_of_nonzero_mem {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) {x : G} (hx : x ∈ H) (hne : x ≠ 0) : 1 < Nat.card ↥H :=
  Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨⟨x, hx⟩, 0, fun h ↦ hne (congrArg Subtype.val h)⟩⟩

/-- **Erratum 4 (`L1764`, Section 5.3 Anomaly-Connectivity Counterexample)**:
On Toric Code `E_2 = dyadicU 1`, the Cardy boundary `L₀ = orbifoldSubgroup (e2rFamily 1 0)`
realizes an anomaly-free $\mathbb{Z}_2 \times \mathbb{Z}_2$ symmetry (`¬ HasBoundaryAnomaly`,
witnessed by the non-self-dual electric-magnetic dual gauging `e2rFamily 1 5`), yet in both
`selfDualOrbifoldGraph (dyadicU 1)` and its embedded image in `codeGraph e2Decomp.quditDims`,
`L₀` is adjacent to every other self-dual vertex. Thus the anomaly-connectivity converse holds on
the full `orbifoldGraph`, not on the self-dual subgraph. -/
theorem erratum4_e2_anomaly_connectivity_counterexample :
    let nd := FiniteQuadraticModule.isNondegenerate_dyadicU 1
    let L₀ : SelfDualOrbifold (FiniteQuadraticModule.dyadicU 1) :=
      ⟨⟨orbifoldSubgroup (e2rFamily 1 0), isLagrangian_orbifoldSubgroup nd _⟩,
        (isSelfDualLagrangian_iff _).mpr
          ⟨e2rFamily 1 0, isSelfDualSurface_e2rFamily_selfDual_cases 0 (by simp), rfl⟩⟩
    let L₀' : SelfDualOrbifold e2Decomp.toModule :=
      ⟨⟨orbifoldSubgroup (higherGaugingComap e2ToDyadicU1 (e2rFamily 1 0)),
          isLagrangian_orbifoldSubgroup e2Decomp.isNondegenerate _⟩,
        (isSelfDualLagrangian_iff _).mpr
          ⟨higherGaugingComap e2ToDyadicU1 (e2rFamily 1 0),
            (isSelfDualSurface_higherGaugingComap_iff e2ToDyadicU1 _).mpr
              (isSelfDualSurface_e2rFamily_selfDual_cases 0 (by simp)), rfl⟩⟩
    ¬ HasBoundaryAnomaly (FiniteQuadraticModule.dyadicU 1) L₀.1 ∧
    (∀ L' : SelfDualOrbifold (FiniteQuadraticModule.dyadicU 1),
      L' ≠ L₀ → (selfDualOrbifoldGraph (FiniteQuadraticModule.dyadicU 1)).Adj L₀ L') ∧
    ¬ HasBoundaryAnomaly e2Decomp.toModule L₀'.1 ∧
    (∀ L' : SelfDualOrbifold e2Decomp.toModule, L' ≠ L₀' →
      (codeGraph e2Decomp.quditDims).Adj
        (codeMapGraphEmbedding e2Decomp L₀') (codeMapGraphEmbedding e2Decomp L')) := by
  intro nd L₀ L₀'
  let L₅ : {L : AddSubgroup (foldedBulk (FiniteQuadraticModule.dyadicU 1)) //
      (foldedBulk (FiniteQuadraticModule.dyadicU 1)).IsLagrangian L} :=
    ⟨orbifoldSubgroup (e2rFamily 1 5), isLagrangian_orbifoldSubgroup nd _⟩
  have hdisj : L₀.1.1 ⊓ L₅.1 = ⊥ := by
    rw [eq_bot_iff]; rintro ⟨p, q⟩ hpq
    rw [AddSubgroup.mem_inf] at hpq; rcases hpq with ⟨h0, h5⟩
    dsimp only [L₀] at h0; dsimp only [L₅] at h5
    rw [mem_orbifoldSubgroup_e2rFamily_zero_iff] at h0
    rw [mem_orbifoldSubgroup_e2rFamily_five_iff] at h5
    have hpq_eq : p = q := h0
    have h5' : p.2 = 0 ∧ q.1 = 0 := h5
    have hp1 : p.1 = 0 := (congrArg Prod.fst hpq_eq).trans h5'.2
    have hq2 : q.2 = 0 := (congrArg Prod.snd hpq_eq.symm).trans h5'.1
    exact Prod.ext (Prod.ext hp1 h5'.1) (Prod.ext h5'.2 hq2)
  have hnoAnom : ¬ HasBoundaryAnomaly (FiniteQuadraticModule.dyadicU 1) L₀.1 := by
    rw [hasBoundaryAnomaly_iff]; push Not; exact ⟨L₅, hdisj⟩
  have hadjSelf : ∀ L' : SelfDualOrbifold (FiniteQuadraticModule.dyadicU 1),
      L' ≠ L₀ → (selfDualOrbifoldGraph (FiniteQuadraticModule.dyadicU 1)).Adj L₀ L' := by
    intro L' hne
    rw [selfDualOrbifoldGraph_adj_iff, orbifoldGraph_adj_iff]
    refine ⟨Subtype.coe_ne_coe.mpr hne.symm, ?_⟩
    rcases (e2_selfDualLagrangian_iff L'.1).mp L'.2 with h | h | h | h
    · exact absurd (Subtype.ext (Subtype.ext h)) hne
    · refine one_lt_card_of_nonzero_mem (L₀.1.1 ⊓ L'.1.1) (x := e2rGen₁ 1) ?_
        (fun h0 ↦ absurd (congrArg (fun z : foldedBulk (FiniteQuadraticModule.dyadicU 1) ↦
          z.1.2) h0) (by rw [e2rGen₁_fst]; decide))
      rw [AddSubgroup.mem_inf, h]
      exact ⟨e2rGen₁_mem_e2rFamily_zero 1, e2rGen₁_mem_e2rFamily_one 1⟩
    · refine one_lt_card_of_nonzero_mem (L₀.1.1 ⊓ L'.1.1) (x := e2rGen₂ 1) ?_
        (fun h0 ↦ absurd (congrArg (fun z : foldedBulk (FiniteQuadraticModule.dyadicU 1) ↦
          z.1.1) h0) (by rw [e2rGen₂_fst]; decide))
      rw [AddSubgroup.mem_inf, h]
      exact ⟨e2rGen₂_mem_e2rFamily_zero 1, e2rGen₂_mem_e2rFamily_two 1⟩
    · refine one_lt_card_of_nonzero_mem (L₀.1.1 ⊓ L'.1.1) (x := e2rGen₁ 1 + e2rGen₂ 1) ?_
        (fun h0 ↦ absurd (congrArg (fun z : foldedBulk (FiniteQuadraticModule.dyadicU 1) ↦
          z.1.1) h0) (by change (e2rGen₁ 1).1.1 + (e2rGen₂ 1).1.1 ≠ 0
                         rw [e2rGen₁_fst, e2rGen₂_fst]; decide))
      rw [AddSubgroup.mem_inf, h]
      exact ⟨(mem_orbifoldSubgroup_e2rFamily_zero_iff 1 _).mpr (by simp),
        e2rGen₁_add_e2rGen₂_mem_e2rFamily_four 1⟩
  have hnoAnom' : ¬ HasBoundaryAnomaly e2Decomp.toModule L₀'.1 := by
    rw [hasBoundaryAnomaly_iff]; push Not
    refine ⟨⟨orbifoldSubgroup (higherGaugingComap e2ToDyadicU1 (e2rFamily 1 5)),
        isLagrangian_orbifoldSubgroup e2Decomp.isNondegenerate _⟩, ?_⟩
    rw [eq_bot_iff]; rintro ⟨p, q⟩ hpq
    rw [AddSubgroup.mem_inf] at hpq; rcases hpq with ⟨h0, h5⟩
    dsimp only [L₀'] at h0
    rw [mem_orbifoldSubgroup_higherGaugingComap_iff] at h0 h5
    have hmem : (e2ToDyadicU1 p, e2ToDyadicU1 q) ∈ L₀.1.1 ⊓ L₅.1 :=
      AddSubgroup.mem_inf.mpr ⟨h0, h5⟩
    rw [hdisj, AddSubgroup.mem_bot] at hmem
    exact Prod.ext (e2ToDyadicU1.injective (congrArg Prod.fst hmem))
      (e2ToDyadicU1.injective (congrArg Prod.snd hmem))
  have hadjCode' : ∀ L' : SelfDualOrbifold e2Decomp.toModule, L' ≠ L₀' →
      (codeGraph e2Decomp.quditDims).Adj
        (codeMapGraphEmbedding e2Decomp L₀') (codeMapGraphEmbedding e2Decomp L') := by
    intro L' hne
    rw [codeMapGraphEmbedding_apply, codeMapGraphEmbedding_apply, codeMapGraph_adj_iff]
    obtain ⟨D', hSD', hEq'⟩ := (isSelfDualLagrangian_iff L'.1).mp L'.2
    let D'_u : HigherGauging (FiniteQuadraticModule.dyadicU 1) :=
      higherGaugingComap e2ToDyadicU1.symm D'
    have hSD_u : IsSelfDualSurface D'_u :=
      (isSelfDualSurface_higherGaugingComap_iff e2ToDyadicU1.symm D').mpr hSD'
    let L'_u : SelfDualOrbifold (FiniteQuadraticModule.dyadicU 1) :=
      ⟨⟨orbifoldSubgroup D'_u, isLagrangian_orbifoldSubgroup nd _⟩,
        (isSelfDualLagrangian_iff _).mpr ⟨D'_u, hSD_u, rfl⟩⟩
    have hne_u : L'_u ≠ L₀ := fun heq ↦ hne <| by
      apply Subtype.ext; apply Subtype.ext
      ext ⟨p, q⟩
      have hiff := congrArg (fun z : SelfDualOrbifold (FiniteQuadraticModule.dyadicU 1) ↦
        (e2ToDyadicU1 p, e2ToDyadicU1 q) ∈ z.1.1) heq
      dsimp only [L'_u, L₀, D'_u] at hiff
      rw [mem_orbifoldSubgroup_higherGaugingComap_iff] at hiff
      dsimp only at hiff
      rw [e2ToDyadicU1.symm_apply_apply, e2ToDyadicU1.symm_apply_apply, hEq'] at hiff
      dsimp only [L₀']
      rw [mem_orbifoldSubgroup_higherGaugingComap_iff]
      exact eq_iff_iff.mp hiff
    have hadj_u := hadjSelf L'_u hne_u
    rw [selfDualOrbifoldGraph_adj_iff, orbifoldGraph_adj_iff] at hadj_u ⊢
    refine ⟨Subtype.coe_ne_coe.mpr hne.symm, ?_⟩
    have hcard_eq : Nat.card ↥(L₀'.1.1 ⊓ L'.1.1) = Nat.card ↥(L₀.1.1 ⊓ L'_u.1.1) := by
      refine Nat.card_congr
        { toFun := fun x ↦ ⟨(e2ToDyadicU1 x.1.1, e2ToDyadicU1 x.1.2), ?_⟩
          invFun := fun y ↦ ⟨(e2ToDyadicU1.symm y.1.1, e2ToDyadicU1.symm y.1.2), ?_⟩
          left_inv := fun x ↦ Subtype.ext (Prod.ext (e2ToDyadicU1.symm_apply_apply _)
            (e2ToDyadicU1.symm_apply_apply _))
          right_inv := fun y ↦ Subtype.ext (Prod.ext (e2ToDyadicU1.apply_symm_apply _)
            (e2ToDyadicU1.apply_symm_apply _)) }
      · rcases AddSubgroup.mem_inf.mp x.2 with ⟨hx0, hx'⟩
        dsimp only [L₀'] at hx0; rw [mem_orbifoldSubgroup_higherGaugingComap_iff] at hx0
        refine AddSubgroup.mem_inf.mpr ⟨hx0, ?_⟩
        dsimp only [L'_u, D'_u]
        rw [mem_orbifoldSubgroup_higherGaugingComap_iff, e2ToDyadicU1.symm_apply_apply,
          e2ToDyadicU1.symm_apply_apply, hEq']
        exact hx'
      · rcases AddSubgroup.mem_inf.mp y.2 with ⟨hy0, hy'⟩
        dsimp only [L₀] at hy0; dsimp only [L'_u, D'_u] at hy'
        rw [mem_orbifoldSubgroup_higherGaugingComap_iff] at hy'
        refine AddSubgroup.mem_inf.mpr ⟨?_, ?_⟩
        · dsimp only [L₀']
          rw [mem_orbifoldSubgroup_higherGaugingComap_iff, e2ToDyadicU1.apply_symm_apply,
            e2ToDyadicU1.apply_symm_apply]
          exact hy0
        · rw [← hEq']; exact hy'
    exact hcard_eq ▸ hadj_u.2
  exact ⟨hnoAnom, hadjSelf, hnoAnom', hadjCode'⟩

end AnomalyConnectivityCounterexample

end Papers.arxiv_2311_13680
