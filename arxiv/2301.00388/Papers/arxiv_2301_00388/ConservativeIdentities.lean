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
public import Papers.arxiv_2301_00388.MultiplicationAlgebra
public import Papers.arxiv_2301_00388.MultiplicationW2
public import Papers.arxiv_2301_00388.MultiplicationW2Full

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Conservative Identities, Left Quasi-Units, and Universal Strong Connectedness

Formalization of the conservative, terminal, left quasi-unit, and universal basis-graph
connectivity properties of $S_2$, $W_2$, and $W(2)$ from *Conservative algebras of
$2$-dimensional algebras, V* (`arXiv:2301.00388v1`, lines 150, 168, 185, 1390, 1420–1441) by
Ivan Kaygorodov, Dolores Martín Barquero, and Cándido Martín González, proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2301_00388.s2_isLeftQuasiunit`, `w2_isLeftQuasiunit`,
  `w2Full_isLeftQuasiunit`, `s2ToW2_leftQuasiunit`, `w2ToW2Full_leftQuasiunit`: canonical left
  quasi-unit `-e₁` across `S2 R ↪ W2 R ↪ W2Full R`.
- `Papers.arxiv_2301_00388.s2_isTerminal`, `w2_isTerminal`, `s2_isConservative`,
  `w2_isConservative`, `s2_and_w2_simple_terminal_leftQuasiunit`: terminal and conservative
  properties of $S_2$ and $W_2$.
- `Papers.arxiv_2301_00388.w2FullAssocProd`, `w2FullAssocProd_toFun`,
  `w2Full_isConservative_with_assocProd`, `w2Full_isConservative`,
  `w2Full_isConservative_of_kantorAlg`, `w2Full_not_isTerminal_rat`: universal conservative
  identity for $W(2)_R$ over any commutative unital ring `R`, Kantor-algebra mechanism when `2`
  and `3` are invertible, and non-terminality of $W(2)_{\mathbb{Q}}$.
- `Papers.arxiv_2301_00388.w2Full_graph_path_e2_e3`, `w2Full_basisLe_e2_e3`,
  `w2Full_stronglyConnected`: universal basis-graph strong connectedness of $W(2)_{\mathbb{F}}$
  over any field $\mathbb{F}$.
-/

public section

namespace Papers.arxiv_2301_00388

open NonAssocAlgebra

/-! ### 1. Left quasi-units of $S_2$, $W_2$, and $W(2)$ -/

section LeftQuasiunits

/-- `-e₁` (`-(s2Basis R 0)`) is a left quasi-unit of `S2 R` over any commutative ring `R`. -/
theorem s2_isLeftQuasiunit {R : Type*} [CommRing R] :
    NonAssocAlgebra.IsLeftQuasiunit (-(s2Basis R 0)) := by
  rw [isLeftQuasiunit_iff]
  intro u v
  ext i
  fin_cases i <;> simp <;> ring

/-- `-e₁` (`-(w2Basis R 0)`) is a left quasi-unit of `W2 R` over any commutative ring `R`. -/
theorem w2_isLeftQuasiunit {R : Type*} [CommRing R] :
    NonAssocAlgebra.IsLeftQuasiunit (-(w2Basis R 0)) := by
  rw [isLeftQuasiunit_iff]
  intro u v
  ext i
  fin_cases i <;> simp <;> ring

/-- `-e₁` (`-(w2FullBasis R 0)`) is a left quasi-unit of `W2Full R` over any commutative ring
`R`. -/
theorem w2Full_isLeftQuasiunit {R : Type*} [CommRing R] :
    NonAssocAlgebra.IsLeftQuasiunit (-(w2FullBasis R 0)) := by
  rw [isLeftQuasiunit_iff]
  intro u v
  ext i
  fin_cases i <;> simp <;> ring

/-- `s2ToW2 R` sends the left quasi-unit `-(s2Basis R 0)` to `-(w2Basis R 0)`. -/
theorem s2ToW2_leftQuasiunit (R : Type*) [CommRing R] :
    s2ToW2 R (-(s2Basis R 0)) = -(w2Basis R 0) := by
  rw [map_neg, s2ToW2_basis]
  rfl

/-- `w2ToW2Full R` sends the left quasi-unit `-(w2Basis R 0)` to `-(w2FullBasis R 0)`. -/
theorem w2ToW2Full_leftQuasiunit (R : Type*) [CommRing R] :
    w2ToW2Full R (-(w2Basis R 0)) = -(w2FullBasis R 0) := by
  rw [map_neg, w2ToW2Full_basis]
  rfl

end LeftQuasiunits

/-! ### 2. Terminal and conservative identities for $S_2$ and $W_2$ -/

section TerminalS2W2

/-- `S2 R` is a terminal algebra over any commutative unital ring `R`. -/
theorem s2_isTerminal {R : Type*} [CommRing R] :
    NonAssocAlgebra.IsTerminal R (S2 R) := by
  rw [isTerminal_def]
  intro a b x y
  ext i
  fin_cases i <;> simp <;> ring

/-- `W2 R` is a terminal algebra over any commutative unital ring `R`. -/
theorem w2_isTerminal {R : Type*} [CommRing R] :
    NonAssocAlgebra.IsTerminal R (W2 R) := by
  rw [isTerminal_def]
  intro a b x y
  ext i
  fin_cases i <;> simp <;> ring

/-- Whenever `3` is invertible in `R`, `S2 R` is conservative via `IsTerminal.isConservative`. -/
theorem s2_isConservative {R : Type*} [CommRing R] [Invertible (3 : R)] :
    NonAssocAlgebra.IsConservative R (S2 R) :=
  (s2_isTerminal (R := R)).isConservative

/-- Whenever `3` is invertible in `R`, `W2 R` is conservative via `IsTerminal.isConservative`. -/
theorem w2_isConservative {R : Type*} [CommRing R] [Invertible (3 : R)] :
    NonAssocAlgebra.IsConservative R (W2 R) :=
  (w2_isTerminal (R := R)).isConservative

/-- Over any field `F` with `3 ≠ 0`, both `S2 F` and `W2 F` are simple, terminal, conservative,
and admit a left quasi-unit. -/
theorem s2_and_w2_simple_terminal_leftQuasiunit {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) :
    NonAssocAlgebra.IsSimple F (S2 F) ∧ NonAssocAlgebra.IsTerminal F (S2 F) ∧
      NonAssocAlgebra.IsConservative F (S2 F) ∧
      (∃ e : S2 F, NonAssocAlgebra.IsLeftQuasiunit e) ∧
    NonAssocAlgebra.IsSimple F (W2 F) ∧ NonAssocAlgebra.IsTerminal F (W2 F) ∧
      NonAssocAlgebra.IsConservative F (W2 F) ∧
      (∃ e : W2 F, NonAssocAlgebra.IsLeftQuasiunit e) := by
  let _ : Invertible (3 : F) := invertibleOfNonzero h3
  exact ⟨(s2_mulAlg_eq_top_and_isSimple h3).2, s2_isTerminal, s2_isConservative,
    ⟨-(s2Basis F 0), s2_isLeftQuasiunit⟩,
    (w2_mulAlg_eq_top_and_isSimple h3).2, w2_isTerminal, w2_isConservative,
    ⟨-(w2Basis F 0), w2_isLeftQuasiunit⟩⟩

end TerminalS2W2

/-! ### 3. Universal conservative identity for $W(2)_R$ and non-terminality -/

section ConservativeW2Full

private def w2FullP00 {R : Type*} [CommRing R] (u : W2Full R) : R :=
  u.toFun 0 + 2 * u.toFun 4

private def w2FullP01 {R : Type*} [CommRing R] (u : W2Full R) : R :=
  -u.toFun 2 + u.toFun 5 + u.toFun 6

private def w2FullP10 {R : Type*} [CommRing R] (u : W2Full R) : R :=
  u.toFun 1

private def w2FullP11 {R : Type*} [CommRing R] (u : W2Full R) : R :=
  -u.toFun 0 + u.toFun 4 + u.toFun 7

private def w2FullAssocFun {R : Type*} [CommRing R] (a b : W2Full R) : W2Full R :=
  ⟨fun i ↦
    if i = 0 then -(w2FullP00 b * w2FullP00 a + w2FullP01 b * w2FullP10 a)
    else if i = 1 then -(w2FullP10 b * w2FullP00 a + w2FullP11 b * w2FullP10 a)
    else if i = 2 then w2FullP00 b * w2FullP01 a + w2FullP01 b * w2FullP11 a
    else if i = 7 then -(w2FullP00 b * w2FullP00 a + w2FullP01 b * w2FullP10 a +
        w2FullP10 b * w2FullP01 a + w2FullP11 b * w2FullP11 a)
    else 0⟩

/-- Bilinear associated multiplication `F : W2Full R →ₗ[R] W2Full R →ₗ[R] W2Full R` supported
on coordinates `{0, 1, 2, 7}` realizing Kantor's associated product modulo the left annihilator
over every commutative unital ring `R`. -/
def w2FullAssocProd (R : Type*) [CommRing R] :
    W2Full R →ₗ[R] W2Full R →ₗ[R] W2Full R where
  toFun a :=
    { toFun := fun b ↦ w2FullAssocFun a b
      map_add' := fun b₁ b₂ ↦ by
        apply w2Full_ext8 <;>
          simp only [w2FullAssocFun, W2Full.add_toFun, w2FullP00, w2FullP01, w2FullP10,
            w2FullP11, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring
      map_smul' := fun r b ↦ by
        apply w2Full_ext8 <;>
          simp only [w2FullAssocFun, W2Full.smul_toFun, w2FullP00, w2FullP01, w2FullP10,
            w2FullP11, RingHom.id_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ by
    apply w2Full_ext8 <;>
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, w2FullAssocFun,
        W2Full.add_toFun, w2FullP00, w2FullP01, w2FullP10, w2FullP11, Fin.isValue,
        Fin.reduceEq, ↓reduceIte] <;> ring
  map_smul' r a := LinearMap.ext fun b ↦ by
    apply w2Full_ext8 <;>
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, w2FullAssocFun,
        W2Full.smul_toFun, w2FullP00, w2FullP01, w2FullP10, w2FullP11, RingHom.id_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring

/-- Coordinate formula for `w2FullAssocProd R a b`. -/
@[simp]
theorem w2FullAssocProd_toFun {R : Type*} [CommRing R] (a b : W2Full R) (i : Fin 8) :
    (w2FullAssocProd R a b).toFun i =
      if i = 0 then
        -((b.toFun 0 + 2 * b.toFun 4) * (a.toFun 0 + 2 * a.toFun 4) +
          (-b.toFun 2 + b.toFun 5 + b.toFun 6) * a.toFun 1)
      else if i = 1 then
        -(b.toFun 1 * (a.toFun 0 + 2 * a.toFun 4) +
          (-b.toFun 0 + b.toFun 4 + b.toFun 7) * a.toFun 1)
      else if i = 2 then
        (b.toFun 0 + 2 * b.toFun 4) * (-a.toFun 2 + a.toFun 5 + a.toFun 6) +
          (-b.toFun 2 + b.toFun 5 + b.toFun 6) * (-a.toFun 0 + a.toFun 4 + a.toFun 7)
      else if i = 7 then
        -((b.toFun 0 + 2 * b.toFun 4) * (a.toFun 0 + 2 * a.toFun 4) +
          (-b.toFun 2 + b.toFun 5 + b.toFun 6) * a.toFun 1 +
          b.toFun 1 * (-a.toFun 2 + a.toFun 5 + a.toFun 6) +
          (-b.toFun 0 + b.toFun 4 + b.toFun 7) * (-a.toFun 0 + a.toFun 4 + a.toFun 7))
      else 0 :=
  (rfl)

/-- Explicit conservative identity `[L_b, [L_a, P]] = -[L_{F(a, b)}, P]` for `W2Full R` with
`F = w2FullAssocProd R`, holding over every commutative unital ring `R`. -/
theorem w2Full_isConservative_with_assocProd {R : Type*} [CommRing R] (a b : W2Full R) :
    kantorBracket (LinearMap.mulLeft R b)
        (kantorBracket (LinearMap.mulLeft R a) (LinearMap.mul R (W2Full R))) =
      -kantorBracket (LinearMap.mulLeft R (w2FullAssocProd R a b))
        (LinearMap.mul R (W2Full R)) := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  rw [LinearMap.neg_apply, LinearMap.neg_apply]
  apply w2Full_ext8
  all_goals
    simp only [kantorBracket_apply, LinearMap.mulLeft_apply, LinearMap.mul_apply',
      W2Full.neg_toFun, W2Full.sub_toFun, W2Full.mul_toFun_zero,
      W2Full.mul_toFun_one, W2Full.mul_toFun_two, W2Full.mul_toFun_three, W2Full.mul_toFun_four,
      W2Full.mul_toFun_five, W2Full.mul_toFun_six, W2Full.mul_toFun_seven,
      w2FullAssocProd_toFun, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring

/-- `W2Full R` is conservative over every commutative unital ring `R`. -/
theorem w2Full_isConservative {R : Type*} [CommRing R] :
    NonAssocAlgebra.IsConservative R (W2Full R) :=
  (isConservative_def (R := R) (W2Full R)).mpr
    ⟨w2FullAssocProd R, w2Full_isConservative_with_assocProd⟩

private theorem isConservative_of_nonUnitalAlgEquiv {R A B : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B] [Module R A] [Module R B]
    [SMulCommClass R A A] [IsScalarTower R A A] [SMulCommClass R B B] [IsScalarTower R B B]
    (e : A ≃ₙₐ[R] B) (hB : NonAssocAlgebra.IsConservative R B) :
    NonAssocAlgebra.IsConservative R A := by
  rw [isConservative_def] at hB ⊢
  rcases hB with ⟨F, hF⟩
  let F' : A →ₗ[R] A →ₗ[R] A :=
    { toFun := fun a ↦
        { toFun := fun b ↦ e.symm (F (e a) (e b))
          map_add' := fun b₁ b₂ ↦ by simp only [map_add]
          map_smul' := fun r b ↦ by simp only [map_smul, RingHom.id_apply] }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
      map_smul' := fun r a ↦ LinearMap.ext fun b ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          RingHom.id_apply] }
  refine ⟨F', fun a b ↦ LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ e.injective ?_⟩
  have he : ∀ u v w : A,
      e (kantorBracket (LinearMap.mulLeft R u) (LinearMap.mul R A) v w) =
        kantorBracket (LinearMap.mulLeft R (e u)) (LinearMap.mul R B) (e v) (e w) := by
    intro u v w
    simp only [kantorBracket_apply, LinearMap.mulLeft_apply, LinearMap.mul_apply',
      map_sub, map_mul]
  have hBxy := LinearMap.congr_fun (LinearMap.congr_fun (hF (e a) (e b)) (e x)) (e y)
  simp only [LinearMap.neg_apply] at hBxy
  calc
    e (kantorBracket (LinearMap.mulLeft R b)
        (kantorBracket (LinearMap.mulLeft R a) (LinearMap.mul R A)) x y)
      = e (b * kantorBracket (LinearMap.mulLeft R a) (LinearMap.mul R A) x y -
          kantorBracket (LinearMap.mulLeft R a) (LinearMap.mul R A) (b * x) y -
          kantorBracket (LinearMap.mulLeft R a) (LinearMap.mul R A) x (b * y)) := by
        simp only [kantorBracket_apply, LinearMap.mulLeft_apply]
    _ = e b * e (kantorBracket (LinearMap.mulLeft R a) (LinearMap.mul R A) x y) -
          e (kantorBracket (LinearMap.mulLeft R a) (LinearMap.mul R A) (b * x) y) -
          e (kantorBracket (LinearMap.mulLeft R a) (LinearMap.mul R A) x (b * y)) := by
        simp only [map_sub, map_mul]
    _ = kantorBracket (LinearMap.mulLeft R (e b))
          (kantorBracket (LinearMap.mulLeft R (e a)) (LinearMap.mul R B)) (e x) (e y) := by
        rw [he a x y, he a (b * x) y, he a x (b * y)]
        simp only [kantorBracket_apply, LinearMap.mulLeft_apply, map_mul]
    _ = -kantorBracket (LinearMap.mulLeft R (F (e a) (e b))) (LinearMap.mul R B) (e x) (e y) :=
        hBxy
    _ = -kantorBracket (LinearMap.mulLeft R (e (F' a b))) (LinearMap.mul R B) (e x) (e y) := by
        have hF' : e (F' a b) = F (e a) (e b) := by
          change e (e.symm (F (e a) (e b))) = F (e a) (e b)
          exact e.apply_symm_apply _
        rw [hF']
    _ = e (-kantorBracket (LinearMap.mulLeft R (F' a b)) (LinearMap.mul R A) x y) := by
        rw [map_neg, he (F' a b) x y]

/-- Whenever `2` and `3` are invertible in `R`, `W2Full R` is conservative directly via
`w2FullEquivKantorAlg R` and Kantor's theorem `isConservative_kantorAlg`. -/
theorem w2Full_isConservative_of_kantorAlg {R : Type*} [CommRing R]
    [Invertible (2 : R)] [Invertible (3 : R)] :
    NonAssocAlgebra.IsConservative R (W2Full R) :=
  isConservative_of_nonUnitalAlgEquiv (w2FullEquivKantorAlg R)
    (isConservative_kantorAlg R (Fin 2 → R) (Pi.single 0 1))

/-- `W2Full ℚ` is not a terminal algebra, witnessed by `(e₂, e₇, e₁, e₁)`. -/
theorem w2Full_not_isTerminal_rat : ¬ NonAssocAlgebra.IsTerminal ℚ (W2Full ℚ) := by
  rw [isTerminal_def]
  intro h
  have h0 := congrArg (fun z : W2Full ℚ ↦ z.toFun 0)
    (h (w2FullBasis ℚ 1) (w2FullBasis ℚ 6) (w2FullBasis ℚ 0) (w2FullBasis ℚ 0))
  simp at h0
  norm_num at h0

end ConservativeW2Full

/-! ### 4. Universal basis-graph strong connectedness of $W(2)$ -/

section BasisGraphW2Full

/-- The universal relation `-e₃² + ((e₃ e₂) e₈) e₄ = e₄` in `W2Full R` over any commutative ring
`R` (in 0-based indices, `e₂ * e₂` and `e₂, e₁, e₇, e₃`). -/
theorem w2Full_graph_path_e2_e3 {R : Type*} [CommRing R] :
    -(w2FullBasis R 2 * w2FullBasis R 2) +
      ((w2FullBasis R 2 * w2FullBasis R 1) * w2FullBasis R 7) * w2FullBasis R 3 =
      w2FullBasis R 3 := by
  ext i
  fin_cases i <;> simp
  ring

/-- Over every field `F`, `e₃ ≥ e₄` (`basisLe (w2FullBasis F) 2 3`) holds unconditionally,
including in characteristic `3`. -/
theorem w2Full_basisLe_e2_e3 {F : Type*} [Field F] : basisLe (w2FullBasis F) 2 3 := by
  rw [basisLe_def]
  refine ⟨-LinearMap.mulLeft F (w2FullBasis F 2) +
      LinearMap.mulRight F (w2FullBasis F 3) * LinearMap.mulRight F (w2FullBasis F 7) *
        LinearMap.mulRight F (w2FullBasis F 1),
    add_mem (neg_mem (mulLeft_mem_unitalMulAlg _))
      (mul_mem (mul_mem (mulRight_mem_unitalMulAlg _) (mulRight_mem_unitalMulAlg _))
        (mulRight_mem_unitalMulAlg _)),
    ?_⟩
  simpa [LinearMap.add_apply, LinearMap.neg_apply, mul_apply_eq_comp] using
    w2Full_graph_path_e2_e3 (R := F)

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

private theorem w2Full_stronglyConnected_universal {F : Type*} [Field F] :
    ∀ i j : Fin 8, basisLe (w2FullBasis F) i j := by
  let b := w2FullBasis F
  have h1 : (1 : F) ≠ 0 := one_ne_zero
  have h1n : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h04 := w2Full_basisLe_mulRight h1n (by simpa using w2Full_e_mul_e (R := F) 0 4)
  have h45 := w2Full_basisLe_mulRight h1n (by simpa using w2Full_e_mul_e (R := F) 4 5)
  have h56 := w2Full_basisLe_mulRight h1 (by simpa [one_smul] using w2Full_e_mul_e (R := F) 5 7)
  have h60 := w2Full_basisLe_mulRight h1 (by simpa [one_smul] using w2Full_e_mul_e (R := F) 6 1)
  have h07 := w2Full_basisLe_mulRight h1n (by simpa using w2Full_e_mul_e (R := F) 0 7)
  have h71 := w2Full_basisLe_mulRight h1 (by simpa [one_smul] using w2Full_e_mul_e (R := F) 7 1)
  have h14 := w2Full_basisLe_mulRight h1n (by simpa using w2Full_e_mul_e (R := F) 1 5)
  have h02 := w2Full_basisLe_mulRight h1 (by simpa [one_smul] using w2Full_e_mul_e (R := F) 0 2)
  have h23 : basisLe b 2 3 := w2Full_basisLe_e2_e3
  have h32 := w2Full_basisLe_mulLeft h1 (by simpa [one_smul] using w2Full_e_mul_e (R := F) 1 3)
  have h20 := w2Full_basisLe_mulRight h1n (by simpa using w2Full_e_mul_e (R := F) 2 1)
  have h05 := basisLe_trans b h04 h45
  have h06 := basisLe_trans b h05 h56
  have h50 := basisLe_trans b h56 h60
  have h40 := basisLe_trans b h45 h50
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

/-- Regardless of the characteristic of the field `F`, the basis graph of `W2Full F` relative to
`w2FullBasis F` is strongly connected. -/
theorem w2Full_stronglyConnected {F : Type*} [Field F] :
    ∀ i j : Fin 8, basisLe (w2FullBasis F) i j := by
  by_cases h2 : (2 : F) = 0
  · exact w2Full_stronglyConnected_universal
  · by_cases h3 : (3 : F) = 0
    · exact w2Full_stronglyConnected_universal
    · exact w2Full_stronglyConnected_of_ne_two_three h2 h3

end BasisGraphW2Full

/-! ### 5. Non-vacuity over `ℚ`, `ZMod 2`, and `ZMod 3` -/

section NonVacuity

private theorem conservative_and_leftQuasiunit_instances :
    (NonAssocAlgebra.IsConservative ℚ (W2Full ℚ) ∧
      NonAssocAlgebra.IsConservative (ZMod 2) (W2Full (ZMod 2)) ∧
      NonAssocAlgebra.IsConservative (ZMod 3) (W2Full (ZMod 3))) ∧
    (NonAssocAlgebra.IsLeftQuasiunit (-(w2FullBasis ℚ 0)) ∧
      NonAssocAlgebra.IsLeftQuasiunit (-(w2FullBasis (ZMod 2) 0)) ∧
      NonAssocAlgebra.IsLeftQuasiunit (-(w2FullBasis (ZMod 3) 0))) ∧
    ((∀ i j : Fin 8, basisLe (F := ℚ) (w2FullBasis ℚ) i j) ∧
      (∀ i j : Fin 8, basisLe (F := ZMod 2) (w2FullBasis (ZMod 2)) i j) ∧
      (∀ i j : Fin 8, basisLe (F := ZMod 3) (w2FullBasis (ZMod 3)) i j)) := by
  refine ⟨⟨w2Full_isConservative, w2Full_isConservative, w2Full_isConservative⟩,
    ⟨w2Full_isLeftQuasiunit, w2Full_isLeftQuasiunit, w2Full_isLeftQuasiunit⟩,
    ⟨w2Full_stronglyConnected, w2Full_stronglyConnected, w2Full_stronglyConnected⟩⟩

/-- Non-vacuity instantiation of `s2_and_w2_simple_terminal_leftQuasiunit` over `ℚ` and `ZMod 2`,
together with `w2Full_isConservative`, `w2Full_isLeftQuasiunit`, and `w2Full_stronglyConnected`
over `ℚ`, `ZMod 2`, and `ZMod 3`. -/
theorem conservative_identities_nonvacuity :
    (NonAssocAlgebra.IsSimple ℚ (S2 ℚ) ∧ NonAssocAlgebra.IsTerminal ℚ (S2 ℚ) ∧
      NonAssocAlgebra.IsConservative ℚ (S2 ℚ) ∧
      (∃ e : S2 ℚ, NonAssocAlgebra.IsLeftQuasiunit e) ∧
      NonAssocAlgebra.IsSimple ℚ (W2 ℚ) ∧ NonAssocAlgebra.IsTerminal ℚ (W2 ℚ) ∧
      NonAssocAlgebra.IsConservative ℚ (W2 ℚ) ∧
      (∃ e : W2 ℚ, NonAssocAlgebra.IsLeftQuasiunit e)) ∧
    (NonAssocAlgebra.IsSimple (ZMod 2) (S2 (ZMod 2)) ∧
      NonAssocAlgebra.IsTerminal (ZMod 2) (S2 (ZMod 2)) ∧
      NonAssocAlgebra.IsConservative (ZMod 2) (S2 (ZMod 2)) ∧
      (∃ e : S2 (ZMod 2), NonAssocAlgebra.IsLeftQuasiunit e) ∧
      NonAssocAlgebra.IsSimple (ZMod 2) (W2 (ZMod 2)) ∧
      NonAssocAlgebra.IsTerminal (ZMod 2) (W2 (ZMod 2)) ∧
      NonAssocAlgebra.IsConservative (ZMod 2) (W2 (ZMod 2)) ∧
      (∃ e : W2 (ZMod 2), NonAssocAlgebra.IsLeftQuasiunit e)) ∧
    (NonAssocAlgebra.IsConservative ℚ (W2Full ℚ) ∧
      NonAssocAlgebra.IsConservative (ZMod 2) (W2Full (ZMod 2)) ∧
      NonAssocAlgebra.IsConservative (ZMod 3) (W2Full (ZMod 3))) ∧
    (NonAssocAlgebra.IsLeftQuasiunit (-(w2FullBasis ℚ 0)) ∧
      NonAssocAlgebra.IsLeftQuasiunit (-(w2FullBasis (ZMod 2) 0)) ∧
      NonAssocAlgebra.IsLeftQuasiunit (-(w2FullBasis (ZMod 3) 0))) ∧
    ((∀ i j : Fin 8, basisLe (F := ℚ) (w2FullBasis ℚ) i j) ∧
      (∀ i j : Fin 8, ∃ T ∈ unitalMulAlg (ZMod 2) (W2Full (ZMod 2)),
        T (w2FullBasis (ZMod 2) i) = w2FullBasis (ZMod 2) j) ∧
      (∀ i j : Fin 8, ∃ T ∈ unitalMulAlg (ZMod 3) (W2Full (ZMod 3)),
        T (w2FullBasis (ZMod 3) i) = w2FullBasis (ZMod 3) j)) := by
  have hq3 : (3 : ℚ) ≠ 0 := by norm_num
  have hz3 : (3 : ZMod 2) ≠ 0 := by decide
  have hsc := conservative_and_leftQuasiunit_instances.2.2
  refine ⟨s2_and_w2_simple_terminal_leftQuasiunit hq3,
    s2_and_w2_simple_terminal_leftQuasiunit hz3,
    conservative_and_leftQuasiunit_instances.1,
    conservative_and_leftQuasiunit_instances.2.1,
    hsc.1, fun i j ↦ (basisLe_def _ i j).mp (hsc.2.1 i j),
    fun i j ↦ (basisLe_def _ i j).mp (hsc.2.2 i j)⟩

end NonVacuity

end Papers.arxiv_2301_00388
