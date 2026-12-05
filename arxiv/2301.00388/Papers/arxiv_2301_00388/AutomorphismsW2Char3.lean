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

public import Papers.arxiv_2301_00388.AutomorphismsW2

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Subsection 2.2.2: Automorphisms of $W_2$ in Characteristic $3$

Formalization of Subsection "The case of characteristic $3$" (`arXiv:2301.00388v1`, lines
1237–1317, omitting `\remove{...}` lines 1319–1383) by Ivan Kaygorodov, Dolores Martín Barquero,
and Cándido Martín González, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_00388.w2Char3SquareSubmodule`,
  `Papers.arxiv_2301_00388.w2Char3SquareSubmodule_eq_span_mul`,
  `Papers.arxiv_2301_00388.w2Aut_char3_mem_square`,
  `Papers.arxiv_2301_00388.w2Aut_char3_e4_pedocom`,
  `Papers.arxiv_2301_00388.w2Aut_char3_e3_eq_smul`.
- `Papers.arxiv_2301_00388.w2AutChar3Mat`, `Papers.arxiv_2301_00388.w2AutChar3`,
  `Papers.arxiv_2301_00388.w2AutChar3_rowMat_eq`.
- `Papers.arxiv_2301_00388.w2AutChar3EquivProdAff2`,
  `Papers.arxiv_2301_00388.w2AutChar3EquivProdAffineGroup`.
- `Papers.arxiv_2301_00388.w2AutChar3_center_iff`,
  `Papers.arxiv_2301_00388.w2AutChar3_center_equiv`,
  `Papers.arxiv_2301_00388.w2AutChar3_aff2Factor_normal`,
  `Papers.arxiv_2301_00388.w2AutChar3_aff2Factor_equiv`,
  `Papers.arxiv_2301_00388.w2AutChar3_quotient_equiv`.
-/

public section

namespace Papers.arxiv_2301_00388

open Matrix NonAssocAlgebra

/-! ### 1. The square $W_2(R)^2$ and `\eqref{pedocom}` when `(3 : R) = 0` -/

section Char3Square
variable {R : Type*} [CommRing R]

variable (R) in
/-- The `R`-submodule $R e_1 \oplus R e_3 \oplus R e_5 \oplus R e_6$ of `W2 R`. -/
noncomputable def w2Char3SquareSubmodule : Submodule R (W2 R) :=
  Submodule.span R {w2Basis R 0, w2Basis R 2, w2Basis R 4, w2Basis R 5}

@[simp] theorem mem_w2Char3SquareSubmodule_iff {x : W2 R} :
    x ∈ w2Char3SquareSubmodule R ↔ x.toFun 1 = 0 ∧ x.toFun 3 = 0 := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem _ hz => rcases hz with rfl | rfl | rfl | rfl <;> simp
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha.1, hb.1, ha.2, hb.2]
    | smul _ _ _ ha => simp [ha.1, ha.2]
  · rintro ⟨h1, h3⟩
    rw [show x = x.toFun 0 • w2Basis R 0 + x.toFun 2 • w2Basis R 2 +
      x.toFun 4 • w2Basis R 4 + x.toFun 5 • w2Basis R 5 by apply w2_ext6 <;> simp [h1, h3]]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- When `(3 : R) = 0`, every product `x * y` in `W2 R` lies in `w2Char3SquareSubmodule R`. -/
theorem w2_mul_mem_char3Square (h3 : (3 : R) = 0) (x y : W2 R) :
    x * y ∈ w2Char3SquareSubmodule R := by
  rw [mem_w2Char3SquareSubmodule_iff]; constructor
  · rw [W2.mul_toFun_one]; linear_combination (-(x.toFun 0 * y.toFun 1) +
      x.toFun 1 * y.toFun 0 - x.toFun 4 * y.toFun 1) * h3
  · rw [W2.mul_toFun_three]; linear_combination (x.toFun 0 * y.toFun 3 -
      x.toFun 2 * y.toFun 2 + x.toFun 5 * y.toFun 2) * h3

/-- Under `(3 : R) = 0`, $W_2(R)^2 = R e_1 \oplus R e_3 \oplus R e_5 \oplus R e_6$. -/
theorem w2Char3SquareSubmodule_eq_span_mul (h3 : (3 : R) = 0) :
    w2Char3SquareSubmodule R = Submodule.span R {z : W2 R | ∃ x y : W2 R, z = x * y} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro z (rfl | rfl | rfl | rfl)
    · rw [show w2Basis R 0 = -(w2Basis R 0 * w2Basis R 0) by apply w2_ext6 <;> simp]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨_, _, rfl⟩)
    · rw [show w2Basis R 2 = w2Basis R 0 * w2Basis R 2 by apply w2_ext6 <;> simp]
      exact Submodule.subset_span ⟨_, _, rfl⟩
    · rw [show w2Basis R 4 = -(w2Basis R 0 * w2Basis R 4) by apply w2_ext6 <;> simp]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨_, _, rfl⟩)
    · rw [show w2Basis R 5 = w2Basis R 0 * w2Basis R 5 by apply w2_ext6 <;> simp]
      exact Submodule.subset_span ⟨_, _, rfl⟩
  · rintro _ ⟨x, y, rfl⟩; exact w2_mul_mem_char3Square h3 x y

/-- When `(3 : R) = 0`, every automorphism `θ` maps $e_1, e_3, e_5, e_6$ into
$R e_1 \oplus R e_3 \oplus R e_5 \oplus R e_6$. -/
theorem w2Aut_char3_mem_square (h3 : (3 : R) = 0) (θ : NonUnitalAlgAut R (W2 R)) :
    θ (w2Basis R 0) ∈ w2Char3SquareSubmodule R ∧
      θ (w2Basis R 2) ∈ w2Char3SquareSubmodule R ∧
      θ (w2Basis R 4) ∈ w2Char3SquareSubmodule R ∧
      θ (w2Basis R 5) ∈ w2Char3SquareSubmodule R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show w2Basis R 0 = -(w2Basis R 0 * w2Basis R 0) by apply w2_ext6 <;> simp,
      aut_map_neg, aut_map_mul]
    exact Submodule.neg_mem _ (w2_mul_mem_char3Square h3 _ _)
  · rw [show w2Basis R 2 = w2Basis R 0 * w2Basis R 2 by apply w2_ext6 <;> simp, aut_map_mul]
    exact w2_mul_mem_char3Square h3 _ _
  · rw [show w2Basis R 4 = -(w2Basis R 0 * w2Basis R 4) by apply w2_ext6 <;> simp,
      aut_map_neg, aut_map_mul]
    exact Submodule.neg_mem _ (w2_mul_mem_char3Square h3 _ _)
  · rw [show w2Basis R 5 = w2Basis R 0 * w2Basis R 5 by apply w2_ext6 <;> simp, aut_map_mul]
    exact w2_mul_mem_char3Square h3 _ _

/-- Equation `\eqref{pedocom}`: when `(3 : R) = 0`, using `ell2_aut_invariant` and
$\theta(e_5)^2 = \theta(e_5)$ yields
$\theta(e_5) = \lambda_1 e_1 + \lambda_3 e_3 + (1 + \lambda_1) e_5 + \lambda_6 e_6$. -/
theorem w2Aut_char3_e4_pedocom (h3 : (3 : R) = 0) (θ : NonUnitalAlgAut R (W2 R)) :
    (θ (w2Basis R 4)).toFun 1 = 0 ∧ (θ (w2Basis R 4)).toFun 3 = 0 ∧
      (θ (w2Basis R 4)).toFun 4 = 1 + (θ (w2Basis R 4)).toFun 0 := by
  obtain ⟨h41, h43⟩ := mem_w2Char3SquareSubmodule_iff.mp (w2Aut_char3_mem_square h3 θ).2.2.1
  have he5sq : w2Basis R 4 * w2Basis R 4 = w2Basis R 4 := by
    apply w2_ext6 <;> simp; linear_combination -h3
  have hsq : θ (w2Basis R 4) * θ (w2Basis R 4) = θ (w2Basis R 4) := by rw [← aut_map_mul, he5sq]
  have hc0 := congrArg (·.toFun 0) hsq; have hc4 := congrArg (·.toFun 4) hsq
  have hell2 := ell2_aut_invariant θ (w2Basis R 4)
  simp only [W2.mul_toFun_zero, W2.mul_toFun_four, h41, mul_zero, zero_mul, add_zero,
    sub_zero] at hc0 hc4
  rw [w2CharpolyCoeff2_apply, w2CharpolyCoeff2_apply] at hell2
  simp only [h41, w2Basis_toFun, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    zero_mul, mul_zero, add_zero, sub_zero, mul_one] at hell2
  set l1 := (θ (w2Basis R 4)).toFun 0; set l5 := (θ (w2Basis R 4)).toFun 4
  refine ⟨h41, h43, ?_⟩
  linear_combination hell2 - 11 * hc0 + 11 * hc4 - (3 * l5 ^ 2 + 4 * l1 - 4 * l5 - 10) * h3

/-- Under `(3 : R) = 0`, every `θ : NonUnitalAlgAut R (W2 R)` maps $e_4$ to $t e_4$ for some
$t \in R^\times$. -/
theorem w2Aut_char3_e3_eq_smul (h3 : (3 : R) = 0) (θ : NonUnitalAlgAut R (W2 R)) :
    ∃ t : Rˣ, θ (w2Basis R 3) = (t : R) • w2Basis R 3 := by
  have hspan : ∀ ψ : NonUnitalAlgAut R (W2 R),
      ψ (w2Basis R 3) ∈ Submodule.span R {w2Basis R 3} := fun ψ ↦ by
    have ha : ψ (w2Basis R 3) ∈ w2LeftAnnihilator R := ψ.map_w2LeftAnnihilator_mem
      ((w2LeftAnnihilator_eq (w2Basis R 3)).mpr ⟨0, 0, 1, by simp, by simp⟩)
    obtain ⟨a₁, a₃, _, _, hψ3⟩ := (w2LeftAnnihilator_eq (ψ (w2Basis R 3))).mp ha
    obtain ⟨h41, _, h44⟩ := w2Aut_char3_e4_pedocom h3 ψ
    have hmul : ψ (w2Basis R 4) * ψ (w2Basis R 3) = 0 := by
      rw [← aut_map_mul, show w2Basis R 4 * w2Basis R 3 = 0 by apply w2_ext6 <;> simp,
        aut_map_zero]
    have hc4 := congrArg (·.toFun 4) hmul; have hc5 := congrArg (·.toFun 5) hmul
    rw [hψ3] at hc4 hc5
    simp only [W2.mul_toFun_four, W2.mul_toFun_five, W2.add_toFun, W2.smul_toFun, W2.zero_toFun,
      w2Basis_toFun, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero,
      h41, h44] at hc4 hc5
    have ha1 : a₁ = 0 := by linear_combination hc4 + (1 + (ψ (w2Basis R 4)).toFun 0) * a₁ * h3
    have ha3 : a₃ = 0 := by rw [ha1] at hc5; linear_combination -hc5
    rw [hψ3, ha1, ha3]; simp only [zero_smul, zero_add]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hspan θ)
  obtain ⟨t', ht'⟩ := Submodule.mem_span_singleton.mp (hspan θ⁻¹)
  have htt' : t * t' = 1 := by
    have h := congrArg (·.toFun 3) (θ.inv_apply_apply (w2Basis R 3))
    rw [← ht, aut_map_smul, ← ht'] at h; simpa [mul_comm] using h
  exact ⟨⟨t, t', htt', mul_comm t t' ▸ htt'⟩, ht.symm⟩

end Char3Square

/-! ### 2. The matrix $M_{a,b,c}$ (`\eqref{qaesaev}`) and group structure -/

/-- The $6 \times 6$ automorphism matrix $M_{a, b, c}$ of `\eqref{qaesaev}` in characteristic 3. -/
@[expose] def w2AutChar3Mat (R : Type*) [CommRing R] (a b : Rˣ) (c : R) :
    Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 else if j = 2 then c else 0
    else if i = 1 then if j = 0 then -(c * ((a⁻¹ : Rˣ) : R)) else if j = 1 then ((a⁻¹ : Rˣ) : R)
      else if j = 2 then c ^ 2 * ((a⁻¹ : Rˣ) : R) else if j = 3 then -(c ^ 3 * ((a⁻¹ : Rˣ) : R))
      else 0
    else if i = 2 then if j = 2 then (a : R) else 0
    else if i = 3 then if j = 3 then (a : R) ^ 2 else 0
    else if i = 4 then if j = 0 then (b : R) - 1 else if j = 2 then ((b : R) - 1) * c
      else if j = 4 then (b : R) else if j = 5 then (b : R) * c else 0
    else if j = 2 then (a : R) * ((b : R) - 1) else if j = 5 then (a : R) * (b : R) else 0

@[simp] theorem w2AutChar3Mat_one (R : Type*) [CommRing R] : w2AutChar3Mat R 1 1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [w2AutChar3Mat]

private lemma w2AutChar3Mat_diag_mul {R : Type*} [CommRing R] (b b' : Rˣ) :
    w2AutChar3Mat R 1 b 0 * w2AutChar3Mat R 1 b' 0 = w2AutChar3Mat R 1 (b * b') 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [w2AutChar3Mat, Matrix.mul_apply, Fin.sum_univ_six] <;> ring

private lemma w2AutChar3Mat_b_one_eq_w2AutMat {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (a : Rˣ) (c : R) : w2AutChar3Mat R a 1 c = w2AutMat R (-(c * ((a⁻¹ : Rˣ) : R))) a := by
  have h2 : (2 : R) = -1 := by linear_combination h3
  have ha : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := Units.mul_inv a
  ext i j; fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [w2AutChar3Mat, w2AutMat_apply, Matrix.of_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, Units.val_one, sub_self, mul_zero, zero_mul, one_mul]
  all_goals (try (simp [h3, h2]; done))
  · linear_combination c * (a : R) * ((a⁻¹ : Rˣ) : R) * h3 - c * ha
  · linear_combination -(c ^ 2 * ((a⁻¹ : Rˣ) : R) * ha)
  · linear_combination c ^ 3 * ((a⁻¹ : Rˣ) : R) * ((a : R) * ((a⁻¹ : Rˣ) : R) + 1) * ha
  · linear_combination -c * ha

private lemma w2AutChar3Mat_eq_diag_mul_w2AutMat {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (a b : Rˣ) (c : R) :
    w2AutChar3Mat R a b c =
      w2AutChar3Mat R 1 b 0 * w2AutMat R (-(c * ((a⁻¹ : Rˣ) : R))) a := by
  rw [← w2AutChar3Mat_b_one_eq_w2AutMat h3 a c]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [w2AutChar3Mat, Matrix.mul_apply, Fin.sum_univ_six] <;> ring

private lemma w2AutChar3Mat_diag_comm_w2AutMat {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (b : Rˣ) (x : R) (a : Rˣ) :
    w2AutChar3Mat R 1 b 0 * w2AutMat R x a = w2AutMat R x a * w2AutChar3Mat R 1 b 0 := by
  have h2 : (2 : R) = -1 := by linear_combination h3
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [w2AutChar3Mat, w2AutMat_apply, Matrix.mul_apply, Fin.sum_univ_six, h3, h2] <;> ring

/-- Matrix multiplication group law:
$M_{a,b,c} M_{a',b',c'} = M_{a a', b b', a' c + c'}$ when `(3 : R) = 0`. -/
theorem w2AutChar3Mat_mul {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (a a' b b' : Rˣ) (c c' : R) :
    w2AutChar3Mat R a b c * w2AutChar3Mat R a' b' c' =
      w2AutChar3Mat R (a * a') (b * b') ((a' : R) * c + c') := by
  have hx : -(c * ((a⁻¹ : Rˣ) : R)) + -(c' * ((a'⁻¹ : Rˣ) : R)) * ((a⁻¹ : Rˣ) : R) =
      -(((a' : R) * c + c') * (((a * a')⁻¹ : Rˣ) : R)) := by
    simp only [_root_.mul_inv_rev, Units.val_mul]
    calc -(c * ((a⁻¹ : Rˣ) : R)) + -(c' * ((a'⁻¹ : Rˣ) : R)) * ((a⁻¹ : Rˣ) : R)
        = -(((a' : R) * ((a'⁻¹ : Rˣ) : R)) * c * ((a⁻¹ : Rˣ) : R) +
            c' * ((a'⁻¹ : Rˣ) : R) * ((a⁻¹ : Rˣ) : R)) := by rw [Units.mul_inv, one_mul]; ring
      _ = -(((a' : R) * c + c') * (((a'⁻¹ : Rˣ) : R) * ((a⁻¹ : Rˣ) : R))) := by ring
  rw [w2AutChar3Mat_eq_diag_mul_w2AutMat h3 a b c,
    w2AutChar3Mat_eq_diag_mul_w2AutMat h3 a' b' c', Matrix.mul_assoc,
    ← Matrix.mul_assoc (w2AutMat R _ a), ← w2AutChar3Mat_diag_comm_w2AutMat h3 b' _ a,
    Matrix.mul_assoc, ← Matrix.mul_assoc (w2AutChar3Mat R 1 b 0), w2AutChar3Mat_diag_mul,
    w2AutMat_mul, hx, ← w2AutChar3Mat_eq_diag_mul_w2AutMat h3 (a * a') (b * b') ((a' : R) * c + c')]

theorem w2AutChar3Mat_mul_inv {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (a b : Rˣ) (c : R) :
    w2AutChar3Mat R a b c * w2AutChar3Mat R a⁻¹ b⁻¹ (-(c * ((a⁻¹ : Rˣ) : R))) = 1 := by
  rw [w2AutChar3Mat_mul h3, mul_inv_cancel, mul_inv_cancel,
    show ((a⁻¹ : Rˣ) : R) * c + -(c * ((a⁻¹ : Rˣ) : R)) = 0 by ring, w2AutChar3Mat_one]

theorem w2AutChar3Mat_inv_mul {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (a b : Rˣ) (c : R) :
    w2AutChar3Mat R a⁻¹ b⁻¹ (-(c * ((a⁻¹ : Rˣ) : R))) * w2AutChar3Mat R a b c = 1 := by
  rw [w2AutChar3Mat_mul h3, inv_mul_cancel, inv_mul_cancel,
    show (a : R) * -(c * ((a⁻¹ : Rˣ) : R)) + c = 0 by linear_combination -c * a.mul_inv,
    w2AutChar3Mat_one]

/-- The central diagonal automorphism $M_{1, b, 0}$ of `W2 R` when `(3 : R) = 0`. -/
noncomputable def w2AutChar3Diag (R : Type*) [CommRing R] (h3 : (3 : R) = 0) (b : Rˣ) :
    NonUnitalAlgAut R (W2 R) :=
  w2AutOfRowMat (w2AutChar3Mat R 1 b 0) (w2AutChar3Mat R 1 b⁻¹ 0)
    (by simpa using w2AutChar3Mat_mul_inv h3 1 b 0)
    (by simpa using w2AutChar3Mat_inv_mul h3 1 b 0) (fun x y ↦ by
      have h2 : (2 : R) = -1 := by linear_combination h3
      apply w2_ext6 <;> simp only [w2AutChar3Mat, Matrix.of_apply, w2RowLin_toFun,
        W2.mul_toFun_zero, W2.mul_toFun_one, W2.mul_toFun_two, W2.mul_toFun_three,
        W2.mul_toFun_four, W2.mul_toFun_five, Fin.sum_univ_six, Fin.isValue, Fin.reduceEq,
        one_ne_zero, ↓reduceIte, Units.val_one, inv_one, mul_zero, add_zero, zero_add, h3, h2]
      all_goals ring)

@[simp] theorem w2AutChar3Diag_rowMat {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (b : Rˣ) :
    (w2AutChar3Diag R h3 b).rowMat (w2Basis R) = w2AutChar3Mat R 1 b 0 :=
  w2AutOfRowMat_rowMat _ _ _ _ _

/-- The general characteristic-3 automorphism `w2AutChar3 R h3 a b c : NonUnitalAlgAut R (W2 R)`
whose row matrix is $M_{a,b,c}$ (`\eqref{qaesaev}`), defined via the decomposition
$M_{a,b,c} = M_{1,b,0} M_{a,1,c}$. -/
noncomputable def w2AutChar3 (R : Type*) [CommRing R] (h3 : (3 : R) = 0) (a b : Rˣ) (c : R) :
    NonUnitalAlgAut R (W2 R) :=
  w2Aut R (-(c * ((a⁻¹ : Rˣ) : R))) a * w2AutChar3Diag R h3 b

@[simp] theorem w2AutChar3_rowMat {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (a b : Rˣ) (c : R) :
    (w2AutChar3 R h3 a b c).rowMat (w2Basis R) = w2AutChar3Mat R a b c := by
  rw [w2AutChar3, NonUnitalAlgAut.rowMat_mul, w2AutChar3Diag_rowMat, w2Aut_rowMat,
    ← w2AutChar3Mat_eq_diag_mul_w2AutMat h3]

theorem w2AutChar3_one {R : Type*} [CommRing R] (h3 : (3 : R) = 0) :
    w2AutChar3 R h3 1 1 0 = 1 :=
  NonUnitalAlgAut.rowMat_inj (w2Basis R) (by
    rw [w2AutChar3_rowMat, w2AutChar3Mat_one, NonUnitalAlgAut.rowMat_one])

theorem w2AutChar3_mul {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (a a' b b' : Rˣ) (c c' : R) :
    w2AutChar3 R h3 a b c * w2AutChar3 R h3 a' b' c' =
      w2AutChar3 R h3 (a * a') (b * b') ((a : R) * c' + c) :=
  NonUnitalAlgAut.rowMat_inj (w2Basis R) (by
    rw [NonUnitalAlgAut.rowMat_mul, w2AutChar3_rowMat, w2AutChar3_rowMat, w2AutChar3_rowMat,
      w2AutChar3Mat_mul h3, mul_comm a' a, mul_comm b' b])

theorem w2AutChar3_inv {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (a b : Rˣ) (c : R) :
    (w2AutChar3 R h3 a b c)⁻¹ = w2AutChar3 R h3 a⁻¹ b⁻¹ (-(c * ((a⁻¹ : Rˣ) : R))) :=
  inv_eq_of_mul_eq_one_left (by
    rw [w2AutChar3_mul h3, inv_mul_cancel, inv_mul_cancel,
      show ((a⁻¹ : Rˣ) : R) * c + -(c * ((a⁻¹ : Rˣ) : R)) = 0 by ring, w2AutChar3_one h3])

private lemma w2AutChar3_row23_sparse {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (ψ : NonUnitalAlgAut R (W2 R)) :
    ψ.rowMat (w2Basis R) 2 0 = 0 ∧ ψ.rowMat (w2Basis R) 2 1 = 0 ∧
      ψ.rowMat (w2Basis R) 2 3 = 0 ∧ ψ.rowMat (w2Basis R) 2 4 = 0 ∧
      ψ.rowMat (w2Basis R) 2 5 = 0 ∧ ∀ j : Fin 6, j ≠ 3 → ψ.rowMat (w2Basis R) 3 j = 0 := by
  obtain ⟨k21, k23⟩ := mem_w2Char3SquareSubmodule_iff.mp (w2Aut_char3_mem_square h3 ψ).2.1
  rw [w2RowMat_coord] at k21 k23
  obtain ⟨u, hu⟩ := w2Aut_char3_e3_eq_smul h3 ψ
  have k3j : ∀ j : Fin 6, j ≠ 3 → ψ.rowMat (w2Basis R) 3 j = 0 := fun j hj ↦ by
    rw [← w2RowMat_coord, hu, W2.smul_toFun, w2Basis_toFun,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj, mul_zero]
  have k13 : ψ (w2Basis R 1) * ψ (w2Basis R 3) = ψ (w2Basis R 2) := by
    rw [← aut_map_mul]; congr 1; apply w2_ext6 <;> simp
  have k0 := congrArg (·.toFun 0) k13; have k4 := congrArg (·.toFun 4) k13
  have k5 := congrArg (·.toFun 5) k13
  simp only [W2.mul_toFun_zero, W2.mul_toFun_four, W2.mul_toFun_five, w2RowMat_coord,
    k3j 0 (by decide), k3j 1 (by decide), k3j 2 (by decide), k3j 4 (by decide), k3j 5 (by decide),
    mul_zero, add_zero, sub_zero, neg_zero] at k0 k4 k5
  exact ⟨k0.symm, k21, k23, k4.symm, k5.symm, k3j⟩

private lemma w2AutChar3_col4_sparse {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (ψ : NonUnitalAlgAut R (W2 R)) :
    ψ.rowMat (w2Basis R) 0 4 = 0 ∧ ψ.rowMat (w2Basis R) 1 4 = 0 ∧
      ψ.rowMat (w2Basis R) 2 4 = 0 ∧ ψ.rowMat (w2Basis R) 3 4 = 0 ∧
      ψ.rowMat (w2Basis R) 5 4 = 0 := by
  obtain ⟨h20, h21, h23, h24, h25, h3j⟩ := w2AutChar3_row23_sparse h3 ψ
  obtain ⟨hN20, hN21, hN23, hN24, hN25, _⟩ := w2AutChar3_row23_sparse h3 ψ⁻¹
  have hM22N : ψ.rowMat (w2Basis R) 2 2 * ψ⁻¹.rowMat (w2Basis R) 2 2 = 1 := by
    have h := congrFun (congrFun (ψ.rowMat_mul_inv (w2Basis R)) 2) 2
    rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply_eq] at h
    simpa [-NonUnitalAlgAut.rowMat_apply, h20, h21, h23, h24, h25] using h
  have hNM22 : ψ⁻¹.rowMat (w2Basis R) 2 2 * ψ.rowMat (w2Basis R) 2 2 = 1 := by
    have h := congrFun (congrFun (ψ.rowMat_inv_mul (w2Basis R)) 2) 2
    rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply_eq] at h
    simpa [-NonUnitalAlgAut.rowMat_apply, hN20, hN21, hN23, hN24, hN25] using h
  let a22 : Rˣ := ⟨ψ.rowMat (w2Basis R) 2 2, ψ⁻¹.rowMat (w2Basis R) 2 2, hM22N, hNM22⟩
  obtain ⟨h01, _⟩ := mem_w2Char3SquareSubmodule_iff.mp (w2Aut_char3_mem_square h3 ψ).1
  rw [w2RowMat_coord] at h01
  have he20 : ψ (w2Basis R 2) * ψ (w2Basis R 0) = ψ (w2Basis R 2) := by
    rw [← aut_map_mul, show w2Basis R 2 * w2Basis R 0 = w2Basis R 2 by
      apply w2_ext6 <;> simp; linear_combination -h3]
  have h04 : ψ.rowMat (w2Basis R) 0 4 = 0 := by
    have h5 := congrArg (·.toFun 5) he20
    simp only [W2.mul_toFun_five, w2RowMat_coord, h20, h24, h25, zero_mul, sub_zero,
      zero_add] at h5
    exact a22.isUnit.mul_right_eq_zero.mp h5
  have h00 : ψ.rowMat (w2Basis R) 0 0 = 1 := by
    have hc2 := congrArg (·.toFun 2) he20
    simp only [W2.mul_toFun_two, w2RowMat_coord, h20, h21, h24, h25, mul_zero, zero_mul,
      add_zero, sub_zero] at hc2
    exact a22.isUnit.mul_left_cancel (by
      change ψ.rowMat (w2Basis R) 2 2 * ψ.rowMat (w2Basis R) 0 0 = ψ.rowMat (w2Basis R) 2 2 * 1
      linear_combination hc2 + ψ.rowMat (w2Basis R) 2 2 * ψ.rowMat (w2Basis R) 0 0 * h3)
  have he01 : ψ (w2Basis R 0) * ψ (w2Basis R 1) = 0 := by
    rw [← aut_map_mul, show w2Basis R 0 * w2Basis R 1 = 0 by ext k; fin_cases k <;> simp [h3],
      aut_map_zero]
  have h14 : ψ.rowMat (w2Basis R) 1 4 = 0 := by
    have hc4 := congrArg (·.toFun 4) he01
    simp only [W2.mul_toFun_four, W2.zero_toFun, w2RowMat_coord, h01, h00, h04, zero_mul,
      mul_zero, sub_zero, one_mul] at hc4
    linear_combination -hc4
  have he05 : ψ (w2Basis R 0) * ψ (w2Basis R 5) = ψ (w2Basis R 5) := by
    rw [← aut_map_mul, show w2Basis R 0 * w2Basis R 5 = w2Basis R 5 by apply w2_ext6 <;> simp]
  have h54 : ψ.rowMat (w2Basis R) 5 4 = 0 := by
    have hc4 := congrArg (·.toFun 4) he05
    simp only [W2.mul_toFun_four, w2RowMat_coord, h01, h00, h04, zero_mul, mul_zero, sub_zero,
      one_mul] at hc4
    have h2m : 2 * ψ.rowMat (w2Basis R) 5 4 = 0 := by linear_combination -hc4
    linear_combination ψ.rowMat (w2Basis R) 5 4 * h3 - h2m
  exact ⟨h04, h14, h24, h3j 4 (by decide), h54⟩

/-- Under `(3 : R) = 0`, every `φ : NonUnitalAlgAut R (W2 R)` has row matrix
`w2AutChar3Mat R a b c` (`\eqref{qaesaev}`) for a unique `(a, b, c) : Rˣ × Rˣ × R`. -/
theorem w2AutChar3_rowMat_eq {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (φ : NonUnitalAlgAut R (W2 R)) :
    ∃! p : Rˣ × Rˣ × R, φ.rowMat (w2Basis R) = w2AutChar3Mat R p.1 p.2.1 p.2.2 := by
  obtain ⟨h01, h03⟩ := mem_w2Char3SquareSubmodule_iff.mp (w2Aut_char3_mem_square h3 φ).1
  obtain ⟨h51, h53⟩ := mem_w2Char3SquareSubmodule_iff.mp (w2Aut_char3_mem_square h3 φ).2.2.2
  rw [w2RowMat_coord] at h01 h03 h51 h53
  obtain ⟨h41, h43, h44⟩ := w2Aut_char3_e4_pedocom h3 φ
  simp only [w2RowMat_coord] at h41 h43 h44
  obtain ⟨h20, h21, h23, h24, h25, h3j⟩ := w2AutChar3_row23_sparse h3 φ
  obtain ⟨hN20, hN21, hN23, hN24, hN25, _⟩ := w2AutChar3_row23_sparse h3 φ⁻¹
  obtain ⟨h04, h14, _, _, h54⟩ := w2AutChar3_col4_sparse h3 φ
  obtain ⟨hN04, hN14, _, hN34, hN54⟩ := w2AutChar3_col4_sparse h3 φ⁻¹
  have hM22N : φ.rowMat (w2Basis R) 2 2 * φ⁻¹.rowMat (w2Basis R) 2 2 = 1 := by
    have h := congrFun (congrFun (φ.rowMat_mul_inv (w2Basis R)) 2) 2
    rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply_eq] at h
    simpa [-NonUnitalAlgAut.rowMat_apply, h20, h21, h23, h24, h25] using h
  have hNM22 : φ⁻¹.rowMat (w2Basis R) 2 2 * φ.rowMat (w2Basis R) 2 2 = 1 := by
    have h := congrFun (congrFun (φ.rowMat_inv_mul (w2Basis R)) 2) 2
    rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply_eq] at h
    simpa [-NonUnitalAlgAut.rowMat_apply, hN20, hN21, hN23, hN24, hN25] using h
  let a : Rˣ := ⟨φ.rowMat (w2Basis R) 2 2, φ⁻¹.rowMat (w2Basis R) 2 2, hM22N, hNM22⟩
  have hM44N : φ.rowMat (w2Basis R) 4 4 * φ⁻¹.rowMat (w2Basis R) 4 4 = 1 := by
    have h := congrFun (congrFun (φ.rowMat_mul_inv (w2Basis R)) 4) 4
    rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply_eq] at h
    simpa [-NonUnitalAlgAut.rowMat_apply, hN04, hN14, hN24, hN34, hN54] using h
  have hNM44 : φ⁻¹.rowMat (w2Basis R) 4 4 * φ.rowMat (w2Basis R) 4 4 = 1 := by
    have h := congrFun (congrFun (φ.rowMat_inv_mul (w2Basis R)) 4) 4
    rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply_eq] at h
    simpa [-NonUnitalAlgAut.rowMat_apply, h04, h14, h24, h3j 4 (by decide), h54] using h
  let b : Rˣ := ⟨φ.rowMat (w2Basis R) 4 4, φ⁻¹.rowMat (w2Basis R) 4 4, hM44N, hNM44⟩
  have he20 : φ (w2Basis R 2) * φ (w2Basis R 0) = φ (w2Basis R 2) := by
    rw [← aut_map_mul, show w2Basis R 2 * w2Basis R 0 = w2Basis R 2 by
      apply w2_ext6 <;> simp; linear_combination -h3]
  have h00 : φ.rowMat (w2Basis R) 0 0 = 1 := by
    have hc2 := congrArg (·.toFun 2) he20
    simp only [W2.mul_toFun_two, w2RowMat_coord, h20, h21, h24, h25, mul_zero, zero_mul,
      add_zero, sub_zero] at hc2
    exact a.isUnit.mul_left_cancel (by
      change φ.rowMat (w2Basis R) 2 2 * φ.rowMat (w2Basis R) 0 0 = φ.rowMat (w2Basis R) 2 2 * 1
      linear_combination hc2 + φ.rowMat (w2Basis R) 2 2 * φ.rowMat (w2Basis R) 0 0 * h3)
  have h05 : φ.rowMat (w2Basis R) 0 5 = 0 := by
    have hc5 := congrArg (·.toFun 5) (by rw [← aut_map_mul, show w2Basis R 0 * w2Basis R 0 =
      -w2Basis R 0 by apply w2_ext6 <;> simp, aut_map_neg] :
      φ (w2Basis R 0) * φ (w2Basis R 0) = -φ (w2Basis R 0))
    simp only [W2.mul_toFun_five, W2.neg_toFun, w2RowMat_coord, h00, h04, one_mul, zero_mul,
      sub_zero] at hc5
    linear_combination -hc5 + φ.rowMat (w2Basis R) 0 5 * h3
  set c : R := φ.rowMat (w2Basis R) 0 2
  have he01 : φ (w2Basis R 0) * φ (w2Basis R 1) = 0 := by
    rw [← aut_map_mul, show w2Basis R 0 * w2Basis R 1 = 0 by ext k; fin_cases k <;> simp [h3],
      aut_map_zero]
  have h15 : φ.rowMat (w2Basis R) 1 5 = 0 := by
    have hc5 := congrArg (·.toFun 5) he01
    simp only [W2.mul_toFun_five, W2.zero_toFun, w2RowMat_coord, h00, h04, h05, h14, one_mul,
      mul_zero, zero_mul, sub_zero, add_zero] at hc5
    exact hc5
  have h10_rel : φ.rowMat (w2Basis R) 1 0 = -(c * φ.rowMat (w2Basis R) 1 1) := by
    have hc0 := congrArg (·.toFun 0) he01
    simp only [W2.mul_toFun_zero, W2.zero_toFun, w2RowMat_coord, h00, h01, h04, h05, one_mul,
      mul_zero, zero_mul, sub_zero, add_zero] at hc0
    linear_combination -hc0
  have h12_rel : φ.rowMat (w2Basis R) 1 2 = -(c * φ.rowMat (w2Basis R) 1 0) := by
    have hc2 := congrArg (·.toFun 2) he01
    simp only [W2.mul_toFun_two, W2.zero_toFun, w2RowMat_coord, h00, h01, h04, h05, one_mul,
      mul_zero, zero_mul, sub_zero, add_zero] at hc2
    linear_combination hc2 + c * φ.rowMat (w2Basis R) 1 0 * h3
  have he12 : φ (w2Basis R 1) * φ (w2Basis R 2) = (2 : R) • φ (w2Basis R 0) := by
    rw [← aut_map_mul, show w2Basis R 1 * w2Basis R 2 = (2 : R) • w2Basis R 0 by
      apply w2_ext6 <;> simp, aut_map_smul]
  have h11 : φ.rowMat (w2Basis R) 1 1 = ((a⁻¹ : Rˣ) : R) := by
    have hc0 := congrArg (·.toFun 0) he12
    simp only [W2.mul_toFun_zero, W2.smul_toFun, w2RowMat_coord, h20, h21, h00, mul_zero,
      add_zero, sub_zero, mul_one] at hc0
    exact a.isUnit.mul_right_cancel (by
      change φ.rowMat (w2Basis R) 1 1 * φ.rowMat (w2Basis R) 2 2 = ((a⁻¹ : Rˣ) : R) * (a : R)
      rw [Units.inv_mul]
      linear_combination -hc0 + (φ.rowMat (w2Basis R) 1 1 * φ.rowMat (w2Basis R) 2 2 - 1) * h3)
  have h10 : φ.rowMat (w2Basis R) 1 0 = -(c * ((a⁻¹ : Rˣ) : R)) := by rw [h10_rel, h11]
  have h12 : φ.rowMat (w2Basis R) 1 2 = c ^ 2 * ((a⁻¹ : Rˣ) : R) := by rw [h12_rel, h10]; ring
  have he11 : φ (w2Basis R 1) * φ (w2Basis R 1) = 0 := by
    rw [← aut_map_mul, show w2Basis R 1 * w2Basis R 1 = 0 by apply w2_ext6 <;> simp, aut_map_zero]
  have h13 : φ.rowMat (w2Basis R) 1 3 = -(c ^ 3 * ((a⁻¹ : Rˣ) : R)) := by
    have hc2 := congrArg (·.toFun 2) he11
    simp only [W2.mul_toFun_two, W2.zero_toFun, w2RowMat_coord, h14, h15, zero_mul,
      sub_zero] at hc2
    rw [h10, h11, h12] at hc2
    exact a⁻¹.isUnit.mul_left_cancel (by
      change ((a⁻¹ : Rˣ) : R) * φ.rowMat (w2Basis R) 1 3 =
        ((a⁻¹ : Rˣ) : R) * -(c ^ 3 * ((a⁻¹ : Rˣ) : R))
      linear_combination hc2)
  have he13 : φ (w2Basis R 1) * φ (w2Basis R 3) = φ (w2Basis R 2) := by
    rw [← aut_map_mul]; congr 1; apply w2_ext6 <;> simp
  have h33 : φ.rowMat (w2Basis R) 3 3 = (a : R) ^ 2 := by
    have hc2 := congrArg (·.toFun 2) he13
    simp only [W2.mul_toFun_two, w2RowMat_coord, h3j 0 (by decide), h3j 2 (by decide),
      mul_zero, add_zero, sub_zero, zero_add] at hc2
    rw [h11] at hc2
    exact a⁻¹.isUnit.mul_left_cancel (by
      have hc2' : ((a⁻¹ : Rˣ) : R) * φ.rowMat (w2Basis R) 3 3 = (a : R) := hc2
      rw [hc2', sq, ← mul_assoc, Units.inv_mul, one_mul])
  have he04 : φ (w2Basis R 0) * φ (w2Basis R 4) = -φ (w2Basis R 4) := by
    rw [← aut_map_mul, show w2Basis R 0 * w2Basis R 4 = -w2Basis R 4 by
      apply w2_ext6 <;> simp, aut_map_neg]
  have h40 : φ.rowMat (w2Basis R) 4 0 = (b : R) - 1 := by
    change φ.rowMat (w2Basis R) 4 0 = φ.rowMat (w2Basis R) 4 4 - 1; linear_combination -h44
  have h42 : φ.rowMat (w2Basis R) 4 2 = ((b : R) - 1) * c := by
    have hc2 := congrArg (·.toFun 2) he04
    simp only [W2.mul_toFun_two, W2.neg_toFun, w2RowMat_coord, h00, h01, h04, h05, h43,
      one_mul, mul_zero, zero_mul, add_zero, sub_zero] at hc2
    rw [h40] at hc2; linear_combination -hc2 + (φ.rowMat (w2Basis R) 4 2 - ((b : R) - 1) * c) * h3
  have h45 : φ.rowMat (w2Basis R) 4 5 = (b : R) * c := by
    have hc5 := congrArg (·.toFun 5) he04
    simp only [W2.mul_toFun_five, W2.neg_toFun, w2RowMat_coord, h00, h04, h05, one_mul, zero_mul,
      sub_zero] at hc5
    change φ.rowMat (w2Basis R) 4 5 = φ.rowMat (w2Basis R) 4 4 * c
    linear_combination -hc5 + φ.rowMat (w2Basis R) 4 5 * h3
  have he05 : φ (w2Basis R 0) * φ (w2Basis R 5) = φ (w2Basis R 5) := by
    rw [← aut_map_mul, show w2Basis R 0 * w2Basis R 5 = w2Basis R 5 by apply w2_ext6 <;> simp]
  have h50 : φ.rowMat (w2Basis R) 5 0 = 0 := by
    have hc0 := congrArg (·.toFun 0) he05
    simp only [W2.mul_toFun_zero, w2RowMat_coord, h00, h01, h04, h05, h51, one_mul, mul_zero,
      zero_mul, add_zero, sub_zero] at hc0
    linear_combination hc0 + φ.rowMat (w2Basis R) 5 0 * h3
  have he15 : φ (w2Basis R 1) * φ (w2Basis R 5) = -φ (w2Basis R 4) := by
    rw [← aut_map_mul, show w2Basis R 1 * w2Basis R 5 = -w2Basis R 4 by
      apply w2_ext6 <;> simp, aut_map_neg]
  have h52 : φ.rowMat (w2Basis R) 5 2 = (a : R) * ((b : R) - 1) := by
    have hc0 := congrArg (·.toFun 0) he15
    simp only [W2.mul_toFun_zero, W2.neg_toFun, w2RowMat_coord, h14, h15, h50, h51, mul_zero,
      add_zero, sub_zero] at hc0
    rw [h11, h40] at hc0
    exact a⁻¹.isUnit.mul_left_cancel (by
      change ((a⁻¹ : Rˣ) : R) * φ.rowMat (w2Basis R) 5 2 =
        ((a⁻¹ : Rˣ) : R) * ((a : R) * ((b : R) - 1))
      rw [← mul_assoc, Units.inv_mul, one_mul]
      linear_combination -hc0 + ((a⁻¹ : Rˣ) : R) * φ.rowMat (w2Basis R) 5 2 * h3)
  have h55 : φ.rowMat (w2Basis R) 5 5 = (a : R) * (b : R) := by
    have hc4 := congrArg (·.toFun 4) he15
    simp only [W2.mul_toFun_four, W2.neg_toFun, w2RowMat_coord, h14, h54, mul_zero,
      sub_zero] at hc4
    rw [h11] at hc4
    exact a⁻¹.isUnit.mul_left_cancel (by
      change ((a⁻¹ : Rˣ) : R) * φ.rowMat (w2Basis R) 5 5 = ((a⁻¹ : Rˣ) : R) * ((a : R) * (b : R))
      rw [← mul_assoc, Units.inv_mul, one_mul]
      linear_combination -hc4)
  refine ⟨⟨a, b, c⟩, ?_, fun ⟨a', b', c'⟩ h' ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp <;>
      simp only [w2AutChar3Mat, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exacts [h00, h01, rfl, h03, h04, h05, h10, h11, h12, h13, h14, h15,
      h20, h21, rfl, h23, h24, h25,
      h3j 0 (by decide), h3j 1 (by decide), h3j 2 (by decide), h33,
      h3j 4 (by decide), h3j 5 (by decide),
      h40, h41, h42, h43, rfl, h45, h50, h51, h52, h53, h54, h55]
  · have ha' : a' = a := Units.ext (by
      have h22 := congrFun (congrFun h' 2) 2; simpa [w2AutChar3Mat, a] using h22.symm)
    have hb' : b' = b := Units.ext (by
      have h44' := congrFun (congrFun h' 4) 4; simpa [w2AutChar3Mat, b] using h44'.symm)
    have hc' : c' = c := by
      have h02' := congrFun (congrFun h' 0) 2; simpa [w2AutChar3Mat, c] using h02'.symm
    exact Prod.ext ha' (Prod.ext hb' hc')

/-! ### 3. Direct product $R^\times \times \mathrm{Aff}_2(R)$, center, and `\label{tramart}` -/

private noncomputable def w2AutChar3Unit11 {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (φ : NonUnitalAlgAut R (W2 R)) : Rˣ :=
  ⟨φ.rowMat (w2Basis R) 1 1, φ.rowMat (w2Basis R) 2 2,
    by obtain ⟨⟨a, b, c⟩, hmat, _⟩ := w2AutChar3_rowMat_eq h3 φ
       rw [hmat]; simp [w2AutChar3Mat, Units.inv_mul],
    by obtain ⟨⟨a, b, c⟩, hmat, _⟩ := w2AutChar3_rowMat_eq h3 φ
       rw [hmat]; simp [w2AutChar3Mat, Units.mul_inv]⟩

private noncomputable def w2AutChar3Unit44 {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (φ : NonUnitalAlgAut R (W2 R)) : Rˣ :=
  ⟨φ.rowMat (w2Basis R) 4 4, φ⁻¹.rowMat (w2Basis R) 4 4,
    by obtain ⟨h04, h14, h24, h34, h54⟩ := w2AutChar3_col4_sparse h3 φ⁻¹
       have h := congrFun (congrFun (φ.rowMat_mul_inv (w2Basis R)) 4) 4
       rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply_eq] at h
       simpa [-NonUnitalAlgAut.rowMat_apply, h04, h14, h24, h34, h54] using h,
    by obtain ⟨h04, h14, h24, h34, h54⟩ := w2AutChar3_col4_sparse h3 φ
       have h := congrFun (congrFun (φ.rowMat_inv_mul (w2Basis R)) 4) 4
       rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply_eq] at h
       simpa [-NonUnitalAlgAut.rowMat_apply, h04, h14, h24, h34, h54] using h⟩

private lemma w2AutChar3Unit11_of_eq {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    {φ : NonUnitalAlgAut R (W2 R)} {a b : Rˣ} {c : R}
    (hmat : φ.rowMat (w2Basis R) = w2AutChar3Mat R a b c) :
    w2AutChar3Unit11 h3 φ = a⁻¹ :=
  Units.ext (by change φ.rowMat (w2Basis R) 1 1 = ((a⁻¹ : Rˣ) : R); rw [hmat]; simp [w2AutChar3Mat])

private lemma w2AutChar3Unit44_of_eq {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    {φ : NonUnitalAlgAut R (W2 R)} {a b : Rˣ} {c : R}
    (hmat : φ.rowMat (w2Basis R) = w2AutChar3Mat R a b c) :
    w2AutChar3Unit44 h3 φ = b :=
  Units.ext (by change φ.rowMat (w2Basis R) 4 4 = (b : R); rw [hmat]; simp [w2AutChar3Mat])

/-- In characteristic 3 (`(3 : R) = 0`), $\mathrm{Aut}_R(W_2(R)) \cong R^\times \times
\mathrm{Aff}_2(R)$, sending $M_{a,b,c}$ to $(b, \begin{pmatrix} 1 & -c/a \\ 0 & a^{-1}
\end{pmatrix})$. -/
noncomputable def w2AutChar3EquivProdAff2 (R : Type*) [CommRing R] (h3 : (3 : R) = 0) :
    NonUnitalAlgAut R (W2 R) ≃* Rˣ × aff2Subgroup R where
  toFun φ := (w2AutChar3Unit44 h3 φ,
    aff2Mk (φ.rowMat (w2Basis R) 1 0) (w2AutChar3Unit11 h3 φ))
  invFun p := w2AutChar3 R h3 (aff2DiagUnit p.2)⁻¹ p.1
    (-(((p.2.1 : Matrix (Fin 2) (Fin 2) R) 0 1) * (((aff2DiagUnit p.2)⁻¹ : Rˣ) : R)))
  left_inv φ := by
    obtain ⟨⟨a, b, c⟩, hmat, _⟩ := w2AutChar3_rowMat_eq h3 φ
    apply NonUnitalAlgAut.rowMat_inj (w2Basis R); dsimp only
    rw [w2AutChar3_rowMat, aff2DiagUnit_aff2Mk, w2AutChar3Unit11_of_eq h3 hmat,
      w2AutChar3Unit44_of_eq h3 hmat, inv_inv, aff2Mk_coe_01, hmat]
    simp only [w2AutChar3Mat, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
    congr 2; rw [neg_mul, neg_neg, mul_assoc, Units.inv_mul, mul_one]
  right_inv p := by
    rcases p with ⟨b, h⟩; rcases eq_aff2Mk h with ⟨x, u, rfl⟩; dsimp only
    apply Prod.ext
    · dsimp only; rw [aff2DiagUnit_aff2Mk, aff2Mk_coe_01,
        w2AutChar3Unit44_of_eq h3 (w2AutChar3_rowMat h3 u⁻¹ b (-(x * ((u⁻¹ : Rˣ) : R))))]
    · dsimp only; rw [aff2DiagUnit_aff2Mk, aff2Mk_coe_01]
      congr 1
      · rw [w2AutChar3_rowMat]; simp only [w2AutChar3Mat, Matrix.of_apply, Fin.isValue,
          one_ne_zero, ↓reduceIte, inv_inv, neg_mul, neg_neg]
        linear_combination x * u.inv_mul
      · rw [w2AutChar3Unit11_of_eq h3 (w2AutChar3_rowMat h3 u⁻¹ b (-(x * ((u⁻¹ : Rˣ) : R)))),
          inv_inv]
  map_mul' φ ψ := by
    obtain ⟨⟨a₁, b₁, c₁⟩, h₁, _⟩ := w2AutChar3_rowMat_eq h3 φ
    obtain ⟨⟨a₂, b₂, c₂⟩, h₂, _⟩ := w2AutChar3_rowMat_eq h3 ψ
    have h12 : (φ * ψ).rowMat (w2Basis R) =
        w2AutChar3Mat R (a₁ * a₂) (b₁ * b₂) ((a₁ : R) * c₂ + c₁) := by
      rw [NonUnitalAlgAut.rowMat_mul, h₁, h₂, w2AutChar3Mat_mul h3, mul_comm a₂ a₁, mul_comm b₂ b₁]
    change (w2AutChar3Unit44 h3 (φ * ψ), aff2Mk _ (w2AutChar3Unit11 h3 (φ * ψ))) =
      (w2AutChar3Unit44 h3 φ * w2AutChar3Unit44 h3 ψ,
        aff2Mk _ (w2AutChar3Unit11 h3 φ) * aff2Mk _ (w2AutChar3Unit11 h3 ψ))
    apply Prod.ext
    · dsimp only; rw [w2AutChar3Unit44_of_eq h3 h₁, w2AutChar3Unit44_of_eq h3 h₂,
        w2AutChar3Unit44_of_eq h3 h12]
    · dsimp only; rw [aff2Mk_mul, w2AutChar3Unit11_of_eq h3 h₁, w2AutChar3Unit11_of_eq h3 h₂,
        w2AutChar3Unit11_of_eq h3 h12, _root_.mul_inv_rev, mul_comm a₂⁻¹ a₁⁻¹]
      congr 1; rw [h12, h₁, h₂]
      simp only [w2AutChar3Mat, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
        _root_.mul_inv_rev]
      calc -(((a₁ : R) * c₂ + c₁) * (((a₂⁻¹ : Rˣ) : R) * ((a₁⁻¹ : Rˣ) : R)))
          = -(c₂ * ((a₂⁻¹ : Rˣ) : R)) * ((a₁ : R) * ((a₁⁻¹ : Rˣ) : R)) -
              c₁ * ((a₁⁻¹ : Rˣ) : R) * ((a₂⁻¹ : Rˣ) : R) := by ring
        _ = -(c₂ * ((a₂⁻¹ : Rˣ) : R)) + -(c₁ * ((a₁⁻¹ : Rˣ) : R)) * ((a₂⁻¹ : Rˣ) : R) := by
            rw [Units.mul_inv, mul_one]; ring

@[simp] theorem w2AutChar3EquivProdAff2_apply_w2AutChar3 {R : Type*} [CommRing R]
    (h3 : (3 : R) = 0) (a b : Rˣ) (c : R) :
    w2AutChar3EquivProdAff2 R h3 (w2AutChar3 R h3 a b c) =
      (b, aff2Mk (-(c * ((a⁻¹ : Rˣ) : R))) a⁻¹) := by
  change (w2AutChar3Unit44 h3 (w2AutChar3 R h3 a b c),
    aff2Mk ((w2AutChar3 R h3 a b c).rowMat (w2Basis R) 1 0)
      (w2AutChar3Unit11 h3 (w2AutChar3 R h3 a b c))) = _
  rw [w2AutChar3Unit44_of_eq h3 (w2AutChar3_rowMat h3 a b c),
    w2AutChar3Unit11_of_eq h3 (w2AutChar3_rowMat h3 a b c), w2AutChar3_rowMat]
  simp [w2AutChar3Mat]

/-- Isomorphism `NonUnitalAlgAut R (W2 R) ≃* Rˣ × TauCeti.AffineGroup R` when `(3 : R) = 0`. -/
noncomputable def w2AutChar3EquivProdAffineGroup (R : Type*) [CommRing R] (h3 : (3 : R) = 0) :
    NonUnitalAlgAut R (W2 R) ≃* Rˣ × TauCeti.AffineGroup R :=
  (w2AutChar3EquivProdAff2 R h3).trans
    (MulEquiv.prodCongr (MulEquiv.refl Rˣ) (aff2SubgroupEquivAffineGroup R))

/-- Theorem `\label{tramart}` (center characterization): when `(3 : R) = 0`, an element belongs
to $Z(\mathrm{Aut}_R(W_2(R)))$ iff it is of the form $M_{1,b,0}$ for some $b \in R^\times$. -/
theorem w2AutChar3_center_iff {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (φ : NonUnitalAlgAut R (W2 R)) :
    φ ∈ Subgroup.center (NonUnitalAlgAut R (W2 R)) ↔ ∃ b : Rˣ, φ = w2AutChar3 R h3 1 b 0 := by
  constructor
  · intro hφ
    obtain ⟨⟨a, b, c⟩, hmat, _⟩ := w2AutChar3_rowMat_eq h3 φ
    have hφ_eq : φ = w2AutChar3 R h3 a b c :=
      NonUnitalAlgAut.rowMat_inj (w2Basis R) (by rw [w2AutChar3_rowMat, hmat])
    have hcomm1 : φ * w2AutChar3 R h3 1 1 1 = w2AutChar3 R h3 1 1 1 * φ := hφ.comm _
    rw [hφ_eq, w2AutChar3_mul h3, w2AutChar3_mul h3] at hcomm1
    have hc1 := congrFun (congrFun (congrArg (·.rowMat (w2Basis R)) hcomm1) 0) 2
    simp only [w2AutChar3_rowMat, w2AutChar3Mat, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, Units.val_one, one_mul, mul_one] at hc1
    have ha : a = 1 := Units.ext (by simp only [Units.val_one]; linear_combination hc1)
    have hcomm2 : φ * w2AutChar3 R h3 (-1) 1 0 = w2AutChar3 R h3 (-1) 1 0 * φ := hφ.comm _
    rw [hφ_eq, ha, w2AutChar3_mul h3, w2AutChar3_mul h3] at hcomm2
    have hc2 := congrFun (congrFun (congrArg (·.rowMat (w2Basis R)) hcomm2) 0) 2
    simp only [w2AutChar3_rowMat, w2AutChar3Mat, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, Units.val_neg, Units.val_one, mul_zero, add_zero, zero_add, neg_mul,
      one_mul] at hc2
    have h2c : 2 * c = 0 := by linear_combination hc2
    have hc : c = 0 := by linear_combination c * h3 - h2c
    exact ⟨b, by rw [hφ_eq, ha, hc]⟩
  · rintro ⟨b, rfl⟩; rw [Subgroup.mem_center_iff]; intro ψ
    obtain ⟨⟨a', b', c'⟩, hmat, _⟩ := w2AutChar3_rowMat_eq h3 ψ
    have hψ_eq : ψ = w2AutChar3 R h3 a' b' c' :=
      NonUnitalAlgAut.rowMat_inj (w2Basis R) (by rw [w2AutChar3_rowMat, hmat])
    rw [hψ_eq, w2AutChar3_mul h3, w2AutChar3_mul h3, mul_one, one_mul, Units.val_one, one_mul,
      mul_comm b' b, mul_zero, zero_add, add_zero]

/-- Theorem `\label{tramart}` (center isomorphism): when `(3 : R) = 0`,
$Z(\mathrm{Aut}_R(W_2(R))) \cong R^\times$. -/
noncomputable def w2AutChar3_center_equiv (R : Type*) [CommRing R] (h3 : (3 : R) = 0) :
    Subgroup.center (NonUnitalAlgAut R (W2 R)) ≃* Rˣ where
  toFun φ := w2AutChar3Unit44 h3 φ.1
  invFun b := ⟨w2AutChar3 R h3 1 b 0, (w2AutChar3_center_iff h3 _).mpr ⟨b, rfl⟩⟩
  left_inv φ := by
    obtain ⟨b, hb⟩ := (w2AutChar3_center_iff h3 φ.1).mp φ.2
    ext1; dsimp only; rw [hb, w2AutChar3Unit44_of_eq h3 (w2AutChar3_rowMat h3 1 b 0)]
  right_inv b := by
    dsimp only; rw [w2AutChar3Unit44_of_eq h3 (w2AutChar3_rowMat h3 1 b 0)]
  map_mul' φ ψ := by
    obtain ⟨b₁, h₁⟩ := (w2AutChar3_center_iff h3 φ.1).mp φ.2
    obtain ⟨b₂, h₂⟩ := (w2AutChar3_center_iff h3 ψ.1).mp ψ.2
    change w2AutChar3Unit44 h3 (φ.1 * ψ.1) = _
    rw [h₁, h₂, w2AutChar3_mul h3, w2AutChar3Unit44_of_eq h3 (w2AutChar3_rowMat h3 1 b₁ 0),
      w2AutChar3Unit44_of_eq h3 (w2AutChar3_rowMat h3 1 b₂ 0),
      w2AutChar3Unit44_of_eq h3 (w2AutChar3_rowMat h3 (1 * 1) (b₁ * b₂) ((1 : Rˣ) * 0 + 0))]

@[simp] theorem w2AutChar3EquivProdAff2_center_eq {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (φ : Subgroup.center (NonUnitalAlgAut R (W2 R))) :
    w2AutChar3EquivProdAff2 R h3 φ.1 = (w2AutChar3_center_equiv R h3 φ, 1) := by
  obtain ⟨b, hb⟩ := (w2AutChar3_center_iff h3 φ.1).mp φ.2
  have h1 : w2AutChar3_center_equiv R h3 φ = b := by
    change w2AutChar3Unit44 h3 φ.1 = b
    rw [hb, w2AutChar3Unit44_of_eq h3 (w2AutChar3_rowMat h3 1 b 0)]
  rw [hb, h1, w2AutChar3EquivProdAff2_apply_w2AutChar3]
  congr 1; apply Subtype.ext; apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem w2AutChar3_center_normal (R : Type*) [CommRing R] :
    (Subgroup.center (NonUnitalAlgAut R (W2 R))).Normal := inferInstance

/-- The normal subgroup of `NonUnitalAlgAut R (W2 R)` corresponding to `aff2Subgroup R` (`b = 1`)
when `(3 : R) = 0`. -/
noncomputable def w2AutChar3Aff2Subgroup (R : Type*) [CommRing R] (h3 : (3 : R) = 0) :
    Subgroup (NonUnitalAlgAut R (W2 R)) :=
  ((MonoidHom.fst Rˣ (aff2Subgroup R)).comp (w2AutChar3EquivProdAff2 R h3).toMonoidHom).ker

/-- Theorem `\label{tramart}`: the `Aff₂(R)` factor subgroup is normal and isomorphic to
`aff2Subgroup R`, and the quotient `Aut_R(W₂(R)) / Aff₂(R)` is isomorphic to `Rˣ`. -/
instance instW2AutChar3Aff2SubgroupNormal (R : Type*) [CommRing R] (h3 : (3 : R) = 0) :
    (w2AutChar3Aff2Subgroup R h3).Normal :=
  MonoidHom.normal_ker _

theorem w2AutChar3_aff2Factor_normal (R : Type*) [CommRing R] (h3 : (3 : R) = 0) :
    (w2AutChar3Aff2Subgroup R h3).Normal :=
  instW2AutChar3Aff2SubgroupNormal R h3

/-- Isomorphism between the normal subgroup `w2AutChar3Aff2Subgroup R h3` and `aff2Subgroup R`. -/
noncomputable def w2AutChar3_aff2Factor_equiv (R : Type*) [CommRing R] (h3 : (3 : R) = 0) :
    w2AutChar3Aff2Subgroup R h3 ≃* aff2Subgroup R where
  toFun φ := (w2AutChar3EquivProdAff2 R h3 φ.1).2
  invFun h := ⟨(w2AutChar3EquivProdAff2 R h3).symm (1, h), by
    change ((MonoidHom.fst Rˣ (aff2Subgroup R)).comp
      (w2AutChar3EquivProdAff2 R h3).toMonoidHom) _ = 1
    simp⟩
  left_inv φ := by
    ext1; apply (w2AutChar3EquivProdAff2 R h3).injective
    have h1 : (w2AutChar3EquivProdAff2 R h3 φ.1).1 = 1 := φ.2
    dsimp only; rw [MulEquiv.apply_symm_apply]
    apply Prod.ext <;> [exact h1.symm; rfl]
  right_inv h := by simp
  map_mul' φ ψ := by simp

/-- Quotient isomorphism `(NonUnitalAlgAut R (W2 R)) ⧸ (w2AutChar3Aff2Subgroup R h3) ≃* Rˣ`. -/
noncomputable def w2AutChar3_quotient_equiv (R : Type*) [CommRing R] (h3 : (3 : R) = 0) :
    NonUnitalAlgAut R (W2 R) ⧸ w2AutChar3Aff2Subgroup R h3 ≃* Rˣ :=
  QuotientGroup.quotientKerEquivOfSurjective
    ((MonoidHom.fst Rˣ (aff2Subgroup R)).comp (w2AutChar3EquivProdAff2 R h3).toMonoidHom)
    (fun b ↦ ⟨w2AutChar3 R h3 1 b 0, by simp⟩)

/-- Non-vacuity check over `ZMod 3`: `w2AutChar3 (ZMod 3) rfl 1 (-1) 0` is a nontrivial central
involution in `NonUnitalAlgAut (ZMod 3) (W2 (ZMod 3))`. -/
theorem w2AutChar3_central_involution_zmod3 :
    ∃ φ ∈ Subgroup.center (NonUnitalAlgAut (ZMod 3) (W2 (ZMod 3))),
      φ ≠ 1 ∧ φ * φ = 1 := by
  refine ⟨w2AutChar3 (ZMod 3) rfl 1 (-1) 0,
    (w2AutChar3_center_iff rfl _).mpr ⟨-1, rfl⟩, fun h ↦ ?_, ?_⟩
  · have h44 := congrFun (congrFun (congrArg (·.rowMat (w2Basis (ZMod 3))) h) 4) 4
    rw [w2AutChar3_rowMat, NonUnitalAlgAut.rowMat_one] at h44; revert h44; decide
  · rw [w2AutChar3_mul]; convert w2AutChar3_one (R := ZMod 3) rfl using 2 <;> decide

/-- Non-vacuity check over `ZMod 3`: `NonUnitalAlgAut (ZMod 3) (W2 (ZMod 3))` is non-abelian.
-/
theorem w2AutChar3_nonabelian_zmod3 :
    ∃ φ ψ : NonUnitalAlgAut (ZMod 3) (W2 (ZMod 3)), φ * ψ ≠ ψ * φ := by
  refine ⟨w2AutChar3 (ZMod 3) rfl (-1) 1 0, w2AutChar3 (ZMod 3) rfl 1 1 1, fun h ↦ ?_⟩
  have h02 := congrFun (congrFun (congrArg (·.rowMat (w2Basis (ZMod 3))) h) 0) 2
  rw [w2AutChar3_mul, w2AutChar3_mul, w2AutChar3_rowMat, w2AutChar3_rowMat] at h02
  revert h02; decide

end Papers.arxiv_2301_00388
