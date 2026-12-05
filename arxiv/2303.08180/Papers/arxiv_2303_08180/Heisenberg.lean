module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yang Yang, Xiaomin Tang, and Abror Khudoyberdiyev,
"Transposed Poisson structures on Schrodinger algebra in (n+1)-dimensional space-time",
arXiv:2303.08180, https://arxiv.org/abs/2303.08180.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.Lie.Heisenberg.Basic
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Prod

/-!
# The Schrödinger derivation action on the `(2n + 1)`-dimensional Heisenberg Lie algebra

This file imports the canonical `(2n + 1)`-dimensional Heisenberg Lie algebra
`LieAlgebra.Heisenberg` from `PaperLib.Algebra.Lie.Heisenberg.Basic` and constructs the
Schrödinger derivation action of `sl (Fin 2) R × so (Fin n) R` on `Heisenberg n R` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_08180.Heisenberg`: abbreviation for the canonical shared carrier
  `LieAlgebra.Heisenberg`.
* `Papers.arxiv_2303_08180.schrodingerAction`: the Lie algebra homomorphism
  `(sl (Fin 2) R × so (Fin n) R) →ₗ⁅R⁆ LieDerivation R (Heisenberg n R) (Heisenberg n R)`
  defining the semidirect-product twist of the Schrödinger Lie algebra.
* `Papers.arxiv_2303_08180.schrodingerAction_apply_of`,
  `Papers.arxiv_2303_08180.schrodingerAction_apply_xGen`,
  `Papers.arxiv_2303_08180.schrodingerAction_apply_yGen`, and
  `Papers.arxiv_2303_08180.schrodingerAction_apply_zGen`: `@[simp]` evaluation laws on
  coordinates and canonical Heisenberg generators.

## Source correspondence

* Section 1 (`\label{d1}` and semidirect product presentation
  `\mathcal{S}_n = (\mathfrak{sl}_2 \oplus \mathfrak{so}_n) \ltimes \mathfrak{h}_n`,
  arXiv:2303.08180): the derivation action `schrodingerAction` of
  `\mathfrak{sl}_2 \oplus \mathfrak{so}_n` on the Heisenberg Lie algebra `Heisenberg n R`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_08180

open LieAlgebra.Heisenberg
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The `(2n + 1)`-dimensional Heisenberg Lie algebra over `R`, reusing the canonical shared
carrier `LieAlgebra.Heisenberg`. -/
abbrev Heisenberg (n : ℕ) (R : Type*) [CommRing R] := LieAlgebra.Heisenberg n R

/-! ### The Schrödinger derivation action of `sl₂ × soₙ` on `Heisenberg n R` -/

section SchrodingerAction

private lemma sl_fin_two_diag_add {R : Type*} [CommRing R]
    (A : LieAlgebra.SpecialLinear.sl (Fin 2) R) :
    A.val 0 0 + A.val 1 1 = 0 := by
  have htrace : Matrix.trace A.val = 0 := by
    simpa [LieAlgebra.SpecialLinear.sl] using A.property
  simpa [Matrix.trace, Fin.sum_univ_two] using htrace

private lemma dotProduct_mulVec_add_mulVec_dotProduct_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    (B : LieAlgebra.Orthogonal.so (Fin n) R) (u v : Fin n → R) :
    (∑ i : Fin n, u i * (B.val *ᵥ v) i) + (∑ i : Fin n, (B.val *ᵥ u) i * v i) = 0 := by
  have hB : B.valᵀ = -B.val := (LieAlgebra.Orthogonal.mem_so (Fin n) R B.val).mp B.property
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hij : B.val j i = -B.val i j := by
    have := congrFun (congrFun hB i) j
    simpa using this
  rw [hij]
  ring

private lemma schrodinger_leibniz {n : ℕ} {R : Type*} [CommRing R]
    (A : LieAlgebra.SpecialLinear.sl (Fin 2) R)
    (B : LieAlgebra.Orthogonal.so (Fin n) R)
    (u₁ v₁ u₂ v₂ : Fin n → R) :
    (0 : R) =
      (∑ i : Fin n,
        (u₁ i * (A.val 1 0 • u₂ + A.val 1 1 • v₂ + B.val *ᵥ v₂) i -
         (A.val 0 0 • u₂ + A.val 0 1 • v₂ + B.val *ᵥ u₂) i * v₁ i)) -
      (∑ i : Fin n,
        (u₂ i * (A.val 1 0 • u₁ + A.val 1 1 • v₁ + B.val *ᵥ v₁) i -
         (A.val 0 0 • u₁ + A.val 0 1 • v₁ + B.val *ᵥ u₁) i * v₂ i)) := by
  have htr := sl_fin_two_diag_add A
  have hB₁ := dotProduct_mulVec_add_mulVec_dotProduct_eq_zero B u₁ v₂
  have hB₂ := dotProduct_mulVec_add_mulVec_dotProduct_eq_zero B u₂ v₁
  have hterm : ∀ i : Fin n,
      (u₁ i * (A.val 1 0 • u₂ + A.val 1 1 • v₂ + B.val *ᵥ v₂) i -
       (A.val 0 0 • u₂ + A.val 0 1 • v₂ + B.val *ᵥ u₂) i * v₁ i) -
      (u₂ i * (A.val 1 0 • u₁ + A.val 1 1 • v₁ + B.val *ᵥ v₁) i -
       (A.val 0 0 • u₁ + A.val 0 1 • v₁ + B.val *ᵥ u₁) i * v₂ i) =
      (A.val 0 0 + A.val 1 1) * (u₁ i * v₂ i - u₂ i * v₁ i) +
        (u₁ i * (B.val *ᵥ v₂) i + (B.val *ᵥ u₁) i * v₂ i) -
        (u₂ i * (B.val *ᵥ v₁) i + (B.val *ᵥ u₂) i * v₁ i) := fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  symm
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => hterm i]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [htr, zero_mul, hB₁, hB₂, add_zero, sub_zero]

private def schrodingerLinearMap {n : ℕ} {R : Type*} [CommRing R]
    (p : LieAlgebra.SpecialLinear.sl (Fin 2) R × LieAlgebra.Orthogonal.so (Fin n) R) :
    Heisenberg n R →ₗ[R] Heisenberg n R where
  toFun X :=
    let u := (equiv n R X).1
    let v := (equiv n R X).2.1
    of
      (p.1.val 0 0 • u + p.1.val 0 1 • v + p.2.val *ᵥ u)
      (p.1.val 1 0 • u + p.1.val 1 1 • v + p.2.val *ᵥ v)
      0
  map_add' X Y := by
    simp only [map_add, Prod.fst_add, Prod.snd_add, smul_add, Matrix.mulVec_add, of_add, add_zero]
    congr 1 <;> abel
  map_smul' r X := by
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_comm _ r,
      Matrix.mulVec_smul, of_smul, mul_zero]
    simp only [smul_add]

private lemma schrodingerLinearMap_of {n : ℕ} {R : Type*} [CommRing R]
    (p : LieAlgebra.SpecialLinear.sl (Fin 2) R × LieAlgebra.Orthogonal.so (Fin n) R)
    (u v : Fin n → R) (c : R) :
    schrodingerLinearMap p (of u v c) =
      of
        (p.1.val 0 0 • u + p.1.val 0 1 • v + p.2.val *ᵥ u)
        (p.1.val 1 0 • u + p.1.val 1 1 • v + p.2.val *ᵥ v)
        0 := by
  change of _ _ 0 = _
  simp only [equiv_of]

private def schrodingerDeriv {n : ℕ} {R : Type*} [CommRing R]
    (p : LieAlgebra.SpecialLinear.sl (Fin 2) R × LieAlgebra.Orthogonal.so (Fin n) R) :
    LieDerivation R (Heisenberg n R) (Heisenberg n R) where
  toLinearMap := schrodingerLinearMap p
  leibniz' X Y := by
    obtain ⟨⟨u₁, v₁, c₁⟩, rfl⟩ := (equiv n R).symm.surjective X
    obtain ⟨⟨u₂, v₂, c₂⟩, rfl⟩ := (equiv n R).symm.surjective Y
    simp only [equiv_symm_apply, lie_of, schrodingerLinearMap_of, smul_zero, add_zero,
      Matrix.mulVec_zero, of_zero, of_sub, sub_zero]
    rw [← of_zero]
    congr 1
    exact schrodinger_leibniz p.1 p.2 u₁ v₁ u₂ v₂

private lemma schrodingerDeriv_of {n : ℕ} {R : Type*} [CommRing R]
    (p : LieAlgebra.SpecialLinear.sl (Fin 2) R × LieAlgebra.Orthogonal.so (Fin n) R)
    (u v : Fin n → R) (c : R) :
    schrodingerDeriv p (of u v c) =
      of
        (p.1.val 0 0 • u + p.1.val 0 1 • v + p.2.val *ᵥ u)
        (p.1.val 1 0 • u + p.1.val 1 1 • v + p.2.val *ᵥ v)
        0 :=
  schrodingerLinearMap_of p u v c

/-- The Schrödinger derivation action of `sl (Fin 2) R × so (Fin n) R` on `Heisenberg n R`,
realizing the semidirect-product twist of the Schrödinger Lie algebra. -/
def schrodingerAction (n : ℕ) (R : Type*) [CommRing R] :
    (LieAlgebra.SpecialLinear.sl (Fin 2) R × LieAlgebra.Orthogonal.so (Fin n) R) →ₗ⁅R⁆
      LieDerivation R (Heisenberg n R) (Heisenberg n R) where
  toFun p := schrodingerDeriv p
  map_add' p q := by
    refine LieDerivation.ext fun X => ?_
    obtain ⟨⟨u, v, c⟩, rfl⟩ := (equiv n R).symm.surjective X
    simp only [LieDerivation.coe_add, Pi.add_apply, equiv_symm_apply, schrodingerDeriv_of,
      Prod.fst_add, Prod.snd_add, of_add, add_zero]
    have hA : (p.1 + q.1).val = p.1.val + q.1.val := rfl
    have hB : (p.2 + q.2).val = p.2.val + q.2.val := rfl
    rw [hA, hB, of_inj]
    refine ⟨?_, ?_, rfl⟩ <;> · ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.add_mulVec]; ring
  map_smul' r p := by
    refine LieDerivation.ext fun X => ?_
    obtain ⟨⟨u, v, c⟩, rfl⟩ := (equiv n R).symm.surjective X
    simp only [RingHom.id_apply, LieDerivation.coe_smul, Pi.smul_apply, equiv_symm_apply,
      schrodingerDeriv_of, Prod.smul_fst, Prod.smul_snd, of_smul, mul_zero]
    have hA : (r • p.1).val = r • p.1.val := rfl
    have hB : (r • p.2).val = r • p.2.val := rfl
    rw [hA, hB, of_inj]
    refine ⟨?_, ?_, rfl⟩ <;> · ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.smul_apply, Matrix.smul_mulVec]; ring
  map_lie' {p q} := by
    refine LieDerivation.ext fun X => ?_
    obtain ⟨⟨u, v, c⟩, rfl⟩ := (equiv n R).symm.surjective X
    rw [LieDerivation.lie_apply]
    simp only [equiv_symm_apply, schrodingerDeriv_of, LieAlgebra.Prod.bracket_apply, of_sub,
      sub_zero]
    have hA : ⁅p.1, q.1⁆.val = p.1.val * q.1.val - q.1.val * p.1.val :=
      LieAlgebra.SpecialLinear.sl_bracket (Fin 2) R p.1 q.1
    have hB : ⁅p.2, q.2⁆.val = p.2.val * q.2.val - q.2.val * p.2.val := rfl
    rw [hA, hB, of_inj]
    simp only [Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
      and_true]
    constructor
    · ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_two]
      ring

section ActionEval

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Evaluation of `schrodingerAction` on `LieAlgebra.Heisenberg.of u v c`. -/
@[simp]
theorem schrodingerAction_apply_of
    (p : LieAlgebra.SpecialLinear.sl (Fin 2) R × LieAlgebra.Orthogonal.so (Fin n) R)
    (u v : Fin n → R) (c : R) :
    schrodingerAction n R p (of u v c) =
      of
        (p.1.val 0 0 • u + p.1.val 0 1 • v + p.2.val *ᵥ u)
        (p.1.val 1 0 • u + p.1.val 1 1 • v + p.2.val *ᵥ v)
        0 := by
  exact schrodingerDeriv_of p u v c

/-- Evaluation of `schrodingerAction` on the Heisenberg generator `xGen i`. -/
@[simp]
theorem schrodingerAction_apply_xGen
    (p : LieAlgebra.SpecialLinear.sl (Fin 2) R × LieAlgebra.Orthogonal.so (Fin n) R)
    (i : Fin n) :
    schrodingerAction n R p (xGen i) =
      p.1.val 0 0 • xGen i + p.1.val 1 0 • yGen i + ∑ j : Fin n, p.2.val j i • xGen j := by
  rw [xGen_def, schrodingerAction_apply_of]
  simp only [xGen_def, yGen_def, of_smul, smul_zero, mul_zero, sum_of,
    Finset.sum_const_zero, of_add, add_zero, zero_add, Matrix.mulVec_zero, of_inj, and_true]
  ext k
  simp [Pi.single_apply]

/-- Evaluation of `schrodingerAction` on the Heisenberg generator `yGen i`. -/
@[simp]
theorem schrodingerAction_apply_yGen
    (p : LieAlgebra.SpecialLinear.sl (Fin 2) R × LieAlgebra.Orthogonal.so (Fin n) R)
    (i : Fin n) :
    schrodingerAction n R p (yGen i) =
      p.1.val 0 1 • xGen i + p.1.val 1 1 • yGen i + ∑ j : Fin n, p.2.val j i • yGen j := by
  rw [yGen_def, schrodingerAction_apply_of]
  simp only [xGen_def, yGen_def, of_smul, smul_zero, mul_zero, sum_of,
    Finset.sum_const_zero, of_add, add_zero, zero_add, Matrix.mulVec_zero, of_inj, and_true,
    true_and]
  ext k
  simp [Pi.single_apply]

/-- Evaluation of `schrodingerAction` on the central Heisenberg generator `zGen`. -/
@[simp]
theorem schrodingerAction_apply_zGen
    (p : LieAlgebra.SpecialLinear.sl (Fin 2) R × LieAlgebra.Orthogonal.so (Fin n) R) :
    schrodingerAction n R p zGen = 0 := by
  rw [zGen_def, schrodingerAction_apply_of]
  simp

end ActionEval

end SchrodingerAction

end Papers.arxiv_2303_08180
