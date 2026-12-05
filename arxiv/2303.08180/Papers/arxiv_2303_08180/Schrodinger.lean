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

public import PaperLib.Algebra.Lie.DeltaDerivation.Graded
public import PaperLib.Algebra.TransposedPoisson.LieStructure
public import Mathlib.Algebra.Lie.Sl2
public import Papers.arxiv_2303_08180.Heisenberg

import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# The Schrödinger Lie algebra in `(n + 1)`-dimensional space-time

This file formalizes the Schrödinger Lie algebra `Papers.arxiv_2303_08180.Schrodinger n R` over
an arbitrary commutative ring `R` as the semidirect sum
`Heisenberg n R ⋊⁅schrodingerAction n R⁆ (sl (Fin 2) R × so (Fin n) R)`,
along with its canonical generators, full commutation-relation table, `n = 1` and `n = 2`
specializations, and coordinate linear functionals under standard Lean axioms. The canonical basis,
`ZMod 2`-grading, finite generation, and the special `2⁻¹`-derivation `reMap` on `Schrodinger 2 R`
live in `Papers.arxiv_2303_08180.Grading`.

## Main declarations

* `Papers.arxiv_2303_08180.Schrodinger`: the Schrödinger Lie algebra in `(n + 1)`-dimensional
  space-time.
* `Papers.arxiv_2303_08180.eEl`, `Papers.arxiv_2303_08180.fEl`,
  `Papers.arxiv_2303_08180.hEl`, `Papers.arxiv_2303_08180.zEl`,
  `Papers.arxiv_2303_08180.xEl`, `Papers.arxiv_2303_08180.yEl`,
  `Papers.arxiv_2303_08180.sEl`: canonical generators, non-vanishing, `IsSl2Triple` witness,
  non-abelianness (`not_isLieAbelian_schrodinger`), and complete bracket table.
* `Papers.arxiv_2303_08180.eCoeff`, `Papers.arxiv_2303_08180.fCoeff`,
  `Papers.arxiv_2303_08180.hCoeff`, `Papers.arxiv_2303_08180.zCoeff`,
  `Papers.arxiv_2303_08180.xCoeff`, `Papers.arxiv_2303_08180.yCoeff`,
  `Papers.arxiv_2303_08180.sCoeff`: coordinate extraction functionals and their `@[simp]`
  evaluation table on all generators.

## Source correspondence

* Section 1 (`\label{d1}`, arXiv:2303.08180): `Schrodinger`,
  canonical generators and bracket relations, `n = 1` and `n = 2` specializations, and coordinate
  functionals.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_08180

open LieAlgebra hiding Heisenberg
open LieAlgebra.Heisenberg
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Schrödinger Lie algebra in `(n + 1)`-dimensional space-time over a commutative ring `R`,
defined as the semidirect sum `(sl (Fin 2) R × so (Fin n) R) ⋉ Heisenberg n R`. -/
abbrev Schrodinger (n : ℕ) (R : Type*) [CommRing R] :=
  Heisenberg n R ⋊⁅schrodingerAction n R⁆
    (SpecialLinear.sl (Fin 2) R × Orthogonal.so (Fin n) R)

/-! ### 1. The Schrödinger Lie algebra and its commutation relations -/

section DefinitionAndGenerators

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The raising generator `e` in the `sl₂` subalgebra of `Schrodinger n R`. -/
def eEl : Schrodinger n R :=
  SemiDirectSum.inr _ (SpecialLinear.single 0 1 zero_ne_one 1, 0)

/-- The lowering generator `f` in the `sl₂` subalgebra of `Schrodinger n R`. -/
def fEl : Schrodinger n R :=
  SemiDirectSum.inr _ (SpecialLinear.single 1 0 one_ne_zero 1, 0)

/-- The Cartan generator `h` in the `sl₂` subalgebra of `Schrodinger n R`. -/
def hEl : Schrodinger n R :=
  SemiDirectSum.inr _ (SpecialLinear.singleSubSingle 0 1 1, 0)

/-- The central generator `z` in the Heisenberg ideal of `Schrodinger n R`. -/
def zEl : Schrodinger n R :=
  SemiDirectSum.inl _ zGen

/-- The generator `x_i` in the Heisenberg ideal of `Schrodinger n R`. -/
def xEl (i : Fin n) : Schrodinger n R :=
  SemiDirectSum.inl _ (xGen i)

/-- The generator `y_i` in the Heisenberg ideal of `Schrodinger n R`. -/
def yEl (i : Fin n) : Schrodinger n R :=
  SemiDirectSum.inl _ (yGen i)

/-- The antisymmetric rotation generator `s_{jk} = E_{jk} - E_{kj}` in the `so_n` subalgebra
of `Schrodinger n R`. -/
def sEl (j k : Fin n) : Schrodinger n R :=
  SemiDirectSum.inr _
    (0, ⟨Matrix.single j k 1 - Matrix.single k j 1,
      (Orthogonal.mem_so (Fin n) R _).mpr (by simp [Matrix.transpose_sub])⟩)

/-- Definitional expansion of `eEl`. -/
theorem eEl_def :
    (eEl : Schrodinger n R) = SemiDirectSum.inr _ (SpecialLinear.single 0 1 zero_ne_one 1, 0) := by
  rfl

/-- Definitional expansion of `fEl`. -/
theorem fEl_def :
    (fEl : Schrodinger n R) = SemiDirectSum.inr _ (SpecialLinear.single 1 0 one_ne_zero 1, 0) := by
  rfl

/-- Definitional expansion of `hEl`. -/
theorem hEl_def :
    (hEl : Schrodinger n R) = SemiDirectSum.inr _ (SpecialLinear.singleSubSingle 0 1 1, 0) := by
  rfl

/-- Definitional expansion of `zEl`. -/
theorem zEl_def : (zEl : Schrodinger n R) = SemiDirectSum.inl _ zGen := by rfl

/-- Definitional expansion of `xEl i`. -/
theorem xEl_def (i : Fin n) : (xEl i : Schrodinger n R) = SemiDirectSum.inl _ (xGen i) := by rfl

/-- Definitional expansion of `yEl i`. -/
theorem yEl_def (i : Fin n) : (yEl i : Schrodinger n R) = SemiDirectSum.inl _ (yGen i) := by rfl

/-- Definitional expansion of `sEl j k`. -/
theorem sEl_def (j k : Fin n) :
    (sEl j k : Schrodinger n R) =
      SemiDirectSum.inr _
        (0, ⟨Matrix.single j k 1 - Matrix.single k j 1,
          (Orthogonal.mem_so (Fin n) R _).mpr (by simp [Matrix.transpose_sub])⟩) := by
  rfl

@[simp]
theorem sEl_self (j : Fin n) : (sEl j j : Schrodinger n R) = 0 := by
  ext <;> simp [sEl_def]

/-- Antisymmetry of `sEl`: `s_{kj} = -s_{jk}`. -/
theorem sEl_swap (j k : Fin n) : (sEl k j : Schrodinger n R) = -(sEl j k : Schrodinger n R) := by
  ext <;> simp [sEl_def]

/-- The generator `eEl` is nonzero over any nontrivial commutative ring `R`. -/
theorem eEl_ne_zero [Nontrivial R] : (eEl : Schrodinger n R) ≠ 0 := by
  intro h
  have h01 := congrArg (fun u : Schrodinger n R => u.right.1.val 0 1) h
  simp [eEl_def] at h01

/-- The generator `fEl` is nonzero over any nontrivial commutative ring `R`. -/
theorem fEl_ne_zero [Nontrivial R] : (fEl : Schrodinger n R) ≠ 0 := by
  intro h
  have h10 := congrArg (fun u : Schrodinger n R => u.right.1.val 1 0) h
  simp [fEl_def] at h10

/-- The generator `hEl` is nonzero over any nontrivial commutative ring `R`. -/
theorem hEl_ne_zero [Nontrivial R] : (hEl : Schrodinger n R) ≠ 0 := by
  intro h
  have h00 := congrArg (fun u : Schrodinger n R => u.right.1.val 0 0) h
  simp [hEl_def] at h00

/-- The central generator `zEl` is nonzero over any nontrivial commutative ring `R`. -/
theorem zEl_ne_zero [Nontrivial R] : (zEl : Schrodinger n R) ≠ 0 := by
  intro h
  have hz := congrArg (fun u : Schrodinger n R => u.left) h
  exact zGen_ne_zero (by simpa [zEl_def] using hz)

end DefinitionAndGenerators

section BracketRelations

variable {n : ℕ} {R : Type*} [CommRing R]

private lemma sl2_bracket_ext {A B C : SpecialLinear.sl (Fin 2) R} (h : ⁅A, B⁆ = C) :
    ⁅(SemiDirectSum.inr (schrodingerAction n R) (A, 0) : Schrodinger n R),
      (SemiDirectSum.inr (schrodingerAction n R) (B, 0) : Schrodinger n R)⁆ =
      SemiDirectSum.inr (schrodingerAction n R) (C, 0) := by
  ext <;> simp [h]

/-- Defining `sl₂` bracket relation `⁅e, f⁆ = h` in `Schrodinger n R`. -/
theorem lie_eEl_fEl : ⁅(eEl : Schrodinger n R), (fEl : Schrodinger n R)⁆ = hEl :=
  sl2_bracket_ext (TauCeti.lie_single_single_eq_singleSubSingle zero_ne_one 1)

/-- Skew `sl₂` bracket relation `⁅f, e⁆ = -h` in `Schrodinger n R`. -/
theorem lie_fEl_eEl : ⁅(fEl : Schrodinger n R), (eEl : Schrodinger n R)⁆ = -hEl := by
  rw [← lie_skew, lie_eEl_fEl]

/-- Defining `sl₂` bracket relation `⁅h, e⁆ = 2 • e` in `Schrodinger n R`. -/
theorem lie_hEl_eEl :
    ⁅(hEl : Schrodinger n R), (eEl : Schrodinger n R)⁆ = (2 : R) • eEl := by
  simp [eEl_def, hEl_def]

/-- Skew `sl₂` bracket relation `⁅e, h⁆ = -(2 • e)` in `Schrodinger n R`. -/
theorem lie_eEl_hEl :
    ⁅(eEl : Schrodinger n R), (hEl : Schrodinger n R)⁆ = -((2 : R) • eEl) := by
  rw [← lie_skew, lie_hEl_eEl]

/-- Defining `sl₂` bracket relation `⁅f, h⁆ = 2 • f` in `Schrodinger n R`. -/
theorem lie_fEl_hEl :
    ⁅(fEl : Schrodinger n R), (hEl : Schrodinger n R)⁆ = (2 : R) • fEl := by
  rw [← lie_skew]
  simp [fEl_def, hEl_def]

/-- Defining `sl₂` bracket relation `⁅h, f⁆ = -(2 • f)` in `Schrodinger n R`. -/
theorem lie_hEl_fEl :
    ⁅(hEl : Schrodinger n R), (fEl : Schrodinger n R)⁆ = -((2 : R) • fEl) := by
  rw [← lie_skew, lie_fEl_hEl]

/-- `(hEl, eEl, fEl)` forms an `sl₂` triple in `Schrodinger n R` over any nontrivial ring `R`. -/
theorem isSl2Triple_schrodinger [Nontrivial R] :
    IsSl2Triple (hEl : Schrodinger n R) eEl fEl where
  h_ne_zero := hEl_ne_zero
  lie_e_f := lie_eEl_fEl
  lie_h_e_nsmul := by rw [lie_hEl_eEl, two_smul, two_smul]
  lie_h_f_nsmul := by rw [lie_hEl_fEl, two_smul, two_smul]

/-- `Schrodinger n R` is not abelian over any nontrivial commutative ring `R`. -/
theorem not_isLieAbelian_schrodinger [Nontrivial R] : ¬ IsLieAbelian (Schrodinger n R) := by
  intro hAb
  have h0 : ⁅(eEl : Schrodinger n R), (fEl : Schrodinger n R)⁆ = 0 := hAb.trivial eEl fEl
  rw [lie_eEl_fEl] at h0
  exact hEl_ne_zero h0

/-- Defining Heisenberg bracket relation `⁅x_i, y_j⁆ = δ_{ij} z` in `Schrodinger n R`. -/
theorem lie_xEl_yEl (i j : Fin n) :
    ⁅(xEl i : Schrodinger n R), (yEl j : Schrodinger n R)⁆ = if i = j then zEl else 0 := by
  rw [xEl_def, yEl_def, zEl_def, ← LieHom.map_lie, lie_xGen_yGen]
  split_ifs <;> simp

/-- Skew Heisenberg bracket relation `⁅y_i, x_j⁆ = -δ_{ij} z` in `Schrodinger n R`. -/
theorem lie_yEl_xEl (i j : Fin n) :
    ⁅(yEl i : Schrodinger n R), (xEl j : Schrodinger n R)⁆ = if i = j then -zEl else 0 := by
  rw [← lie_skew, lie_xEl_yEl]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, ne_comm.mp hij]

/-- Pairwise vanishing of `[x_i, x_j]` in `Schrodinger n R`. -/
theorem lie_xEl_xEl (i j : Fin n) :
    ⁅(xEl i : Schrodinger n R), (xEl j : Schrodinger n R)⁆ = 0 := by
  simp [xEl_def]

/-- Pairwise vanishing of `[y_i, y_j]` in `Schrodinger n R`. -/
theorem lie_yEl_yEl (i j : Fin n) :
    ⁅(yEl i : Schrodinger n R), (yEl j : Schrodinger n R)⁆ = 0 := by
  simp [yEl_def]

/-- The element `zEl` lies in the center of `Schrodinger n R` (left bracket). -/
theorem zEl_lie (u : Schrodinger n R) : ⁅(zEl : Schrodinger n R), u⁆ = 0 := by
  ext <;> simp [zEl_def]

/-- The element `zEl` lies in the center of `Schrodinger n R` (right bracket). -/
theorem lie_zEl (u : Schrodinger n R) : ⁅u, (zEl : Schrodinger n R)⁆ = 0 := by
  rw [← lie_skew, zEl_lie, neg_zero]

/-- Defining mixed bracket `[h, x_i] = x_i` in `Schrodinger n R`. -/
theorem lie_hEl_xEl (i : Fin n) :
    ⁅(hEl : Schrodinger n R), (xEl i : Schrodinger n R)⁆ = xEl i := by
  ext <;> simp [hEl_def, xEl_def]

/-- Skew mixed bracket `[x_i, h] = -x_i` in `Schrodinger n R`. -/
theorem lie_xEl_hEl (i : Fin n) :
    ⁅(xEl i : Schrodinger n R), (hEl : Schrodinger n R)⁆ = -xEl i := by
  rw [← lie_skew, lie_hEl_xEl]

/-- Defining mixed bracket `[h, y_i] = -y_i` in `Schrodinger n R`. -/
theorem lie_hEl_yEl (i : Fin n) :
    ⁅(hEl : Schrodinger n R), (yEl i : Schrodinger n R)⁆ = -yEl i := by
  ext <;> simp [hEl_def, yEl_def]

/-- Skew mixed bracket `[y_i, h] = y_i` in `Schrodinger n R`. -/
theorem lie_yEl_hEl (i : Fin n) :
    ⁅(yEl i : Schrodinger n R), (hEl : Schrodinger n R)⁆ = yEl i := by
  rw [← lie_skew, lie_hEl_yEl, neg_neg]

/-- Defining mixed bracket `[e, y_i] = x_i` in `Schrodinger n R`. -/
theorem lie_eEl_yEl (i : Fin n) :
    ⁅(eEl : Schrodinger n R), (yEl i : Schrodinger n R)⁆ = xEl i := by
  ext <;> simp [eEl_def, yEl_def, xEl_def]

/-- Skew mixed bracket `[y_i, e] = -x_i` in `Schrodinger n R`. -/
theorem lie_yEl_eEl (i : Fin n) :
    ⁅(yEl i : Schrodinger n R), (eEl : Schrodinger n R)⁆ = -xEl i := by
  rw [← lie_skew, lie_eEl_yEl]

/-- Defining mixed bracket `[e, x_i] = 0` in `Schrodinger n R`. -/
theorem lie_eEl_xEl (i : Fin n) :
    ⁅(eEl : Schrodinger n R), (xEl i : Schrodinger n R)⁆ = 0 := by
  ext <;> simp [eEl_def, xEl_def]

/-- Skew mixed bracket `[x_i, e] = 0` in `Schrodinger n R`. -/
theorem lie_xEl_eEl (i : Fin n) :
    ⁅(xEl i : Schrodinger n R), (eEl : Schrodinger n R)⁆ = 0 := by
  rw [← lie_skew, lie_eEl_xEl, neg_zero]

/-- Defining mixed bracket `[f, x_i] = y_i` in `Schrodinger n R`. -/
theorem lie_fEl_xEl (i : Fin n) :
    ⁅(fEl : Schrodinger n R), (xEl i : Schrodinger n R)⁆ = yEl i := by
  ext <;> simp [fEl_def, xEl_def, yEl_def]

/-- Skew mixed bracket `[x_i, f] = -y_i` in `Schrodinger n R`. -/
theorem lie_xEl_fEl (i : Fin n) :
    ⁅(xEl i : Schrodinger n R), (fEl : Schrodinger n R)⁆ = -yEl i := by
  rw [← lie_skew, lie_fEl_xEl]

/-- Defining mixed bracket `[f, y_i] = 0` in `Schrodinger n R`. -/
theorem lie_fEl_yEl (i : Fin n) :
    ⁅(fEl : Schrodinger n R), (yEl i : Schrodinger n R)⁆ = 0 := by
  ext <;> simp [fEl_def, yEl_def]

/-- Skew mixed bracket `[y_i, f] = 0` in `Schrodinger n R`. -/
theorem lie_yEl_fEl (i : Fin n) :
    ⁅(yEl i : Schrodinger n R), (fEl : Schrodinger n R)⁆ = 0 := by
  rw [← lie_skew, lie_fEl_yEl, neg_zero]

/-- `soₙ` commutes with `e` in `Schrodinger n R`. -/
theorem lie_sEl_eEl (j k : Fin n) :
    ⁅(sEl j k : Schrodinger n R), (eEl : Schrodinger n R)⁆ = 0 := by
  ext <;> simp [sEl_def, eEl_def]

/-- `e` commutes with `soₙ` in `Schrodinger n R`. -/
theorem lie_eEl_sEl (j k : Fin n) :
    ⁅(eEl : Schrodinger n R), (sEl j k : Schrodinger n R)⁆ = 0 := by
  rw [← lie_skew, lie_sEl_eEl, neg_zero]

/-- `soₙ` commutes with `f` in `Schrodinger n R`. -/
theorem lie_sEl_fEl (j k : Fin n) :
    ⁅(sEl j k : Schrodinger n R), (fEl : Schrodinger n R)⁆ = 0 := by
  ext <;> simp [sEl_def, fEl_def]

/-- `f` commutes with `soₙ` in `Schrodinger n R`. -/
theorem lie_fEl_sEl (j k : Fin n) :
    ⁅(fEl : Schrodinger n R), (sEl j k : Schrodinger n R)⁆ = 0 := by
  rw [← lie_skew, lie_sEl_fEl, neg_zero]

/-- `soₙ` commutes with `h` in `Schrodinger n R`. -/
theorem lie_sEl_hEl (j k : Fin n) :
    ⁅(sEl j k : Schrodinger n R), (hEl : Schrodinger n R)⁆ = 0 := by
  ext <;> simp [sEl_def, hEl_def]

/-- `h` commutes with `soₙ` in `Schrodinger n R`. -/
theorem lie_hEl_sEl (j k : Fin n) :
    ⁅(hEl : Schrodinger n R), (sEl j k : Schrodinger n R)⁆ = 0 := by
  rw [← lie_skew, lie_sEl_hEl, neg_zero]

/-- Defining `soₙ` action `[s_{jk}, x_i] = δ_{ki} x_j - δ_{ji} x_k` in `Schrodinger n R`. -/
theorem lie_sEl_xEl (j k i : Fin n) :
    ⁅(sEl j k : Schrodinger n R), (xEl i : Schrodinger n R)⁆ =
      (if k = i then xEl j else 0) - (if j = i then xEl k else 0) := by
  apply SemiDirectSum.ext
  · simp only [sEl_def, xEl_def, SemiDirectSum.lie_eq_mk, SemiDirectSum.inr_eq_mk,
      SemiDirectSum.inl_eq_mk, lie_zero, schrodingerAction_apply_xGen, Matrix.sub_apply,
      Matrix.single_apply, zero_smul, sub_smul, ite_smul, one_smul, Finset.sum_sub_distrib,
      SemiDirectSum.sub_eq_mk]
    by_cases hki : k = i <;> by_cases hji : j = i <;> simp [hki, hji]
  · simp only [sEl_def, xEl_def, SemiDirectSum.lie_eq_mk, SemiDirectSum.inr_eq_mk,
      SemiDirectSum.inl_eq_mk, lie_zero, SemiDirectSum.sub_eq_mk]
    split_ifs <;> simp

/-- Skew `soₙ` action `[x_i, s_{jk}] = δ_{ji} x_k - δ_{ki} x_j` in `Schrodinger n R`. -/
theorem lie_xEl_sEl (j k i : Fin n) :
    ⁅(xEl i : Schrodinger n R), (sEl j k : Schrodinger n R)⁆ =
      (if j = i then xEl k else 0) - (if k = i then xEl j else 0) := by
  rw [← lie_skew, lie_sEl_xEl, neg_sub]

/-- Defining `soₙ` action `[s_{jk}, y_i] = δ_{ki} y_j - δ_{ji} y_k` in `Schrodinger n R`. -/
theorem lie_sEl_yEl (j k i : Fin n) :
    ⁅(sEl j k : Schrodinger n R), (yEl i : Schrodinger n R)⁆ =
      (if k = i then yEl j else 0) - (if j = i then yEl k else 0) := by
  apply SemiDirectSum.ext
  · simp only [sEl_def, yEl_def, SemiDirectSum.lie_eq_mk, SemiDirectSum.inr_eq_mk,
      SemiDirectSum.inl_eq_mk, lie_zero, schrodingerAction_apply_yGen, Matrix.sub_apply,
      Matrix.single_apply, zero_smul, sub_smul, ite_smul, one_smul, Finset.sum_sub_distrib,
      SemiDirectSum.sub_eq_mk]
    by_cases hki : k = i <;> by_cases hji : j = i <;> simp [hki, hji]
  · simp only [sEl_def, yEl_def, SemiDirectSum.lie_eq_mk, SemiDirectSum.inr_eq_mk,
      SemiDirectSum.inl_eq_mk, lie_zero, SemiDirectSum.sub_eq_mk]
    split_ifs <;> simp

/-- Skew `soₙ` action `[y_i, s_{jk}] = δ_{ji} y_k - δ_{ki} y_j` in `Schrodinger n R`. -/
theorem lie_yEl_sEl (j k i : Fin n) :
    ⁅(yEl i : Schrodinger n R), (sEl j k : Schrodinger n R)⁆ =
      (if j = i then yEl k else 0) - (if k = i then yEl j else 0) := by
  rw [← lie_skew, lie_sEl_yEl, neg_sub]

private lemma sEl_right_snd_val (j k : Fin n) :
    (sEl j k : Schrodinger n R).right.2.val = Matrix.single j k 1 - Matrix.single k j 1 := by
  rfl

/-- Defining `soₙ` commutator relation
`[s_{jk}, s_{lm}] = δ_{lk} s_{jm} + δ_{jm} s_{kl} + δ_{mk} s_{lj} + δ_{lj} s_{mk}`. -/
theorem lie_sEl_sEl (j k l m : Fin n) :
    ⁅(sEl j k : Schrodinger n R), (sEl l m : Schrodinger n R)⁆ =
      (if l = k then sEl j m else 0) + (if j = m then sEl k l else 0) +
        (if m = k then sEl l j else 0) + (if l = j then sEl m k else 0) := by
  have hleft : ∀ (p : Prop) [Decidable p] (u v : Fin n),
      (if p then (sEl u v : Schrodinger n R) else 0).left = 0 := fun p _ u v => by
    split_ifs <;> rfl
  have hfst : ∀ (p : Prop) [Decidable p] (u v : Fin n),
      (if p then (sEl u v : Schrodinger n R) else 0).right.1 = 0 := fun p _ u v => by
    split_ifs <;> rfl
  have hsnd : ∀ (p : Prop) [Decidable p] (u v : Fin n),
      (if p then (sEl u v : Schrodinger n R) else 0).right.2 =
        if p then (sEl u v : Schrodinger n R).right.2 else 0 := fun p _ u v => by
    split_ifs <;> rfl
  apply SemiDirectSum.ext
  · simp only [SemiDirectSum.add_eq_mk, hleft, add_zero]; simp [sEl_def]
  · refine Prod.ext ?_ (Subtype.ext ?_)
    · simp only [SemiDirectSum.add_eq_mk, Prod.fst_add, hfst, add_zero]; simp [sEl_def]
    · simp only [SemiDirectSum.lie_eq_mk, SemiDirectSum.add_eq_mk, Prod.snd_add, hsnd]
      change (⁅(sEl j k : Schrodinger n R).right.2,
        (sEl l m : Schrodinger n R).right.2⁆).val =
        (if l = k then (sEl j m : Schrodinger n R).right.2 else 0).val +
          (if j = m then (sEl k l : Schrodinger n R).right.2 else 0).val +
          (if m = k then (sEl l j : Schrodinger n R).right.2 else 0).val +
          (if l = j then (sEl m k : Schrodinger n R).right.2 else 0).val
      rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, sEl_right_snd_val,
        sEl_right_snd_val]
      have hcomm : ∀ A B : Matrix (Fin n) (Fin n) R, A * B - B * A = ⁅A, B⁆ := fun _ _ => rfl
      rw [hcomm, sub_lie, lie_sub, lie_sub, Matrix.lie_single_single, Matrix.lie_single_single,
        Matrix.lie_single_single, Matrix.lie_single_single]
      simp only [mul_one, apply_ite Subtype.val, ZeroMemClass.coe_zero, sEl_right_snd_val,
        show k = l ↔ l = k from eq_comm, show m = j ↔ j = m from eq_comm,
        show k = m ↔ m = k from eq_comm, show j = l ↔ l = j from eq_comm]
      have h4 : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : Matrix (Fin n) (Fin n) R),
          (a₁ - b₁) - (a₂ - b₂) - ((a₃ - b₃) - (a₄ - b₄)) =
            (a₁ - b₄) + (a₄ - b₁) + (b₃ - a₂) + (b₂ - a₃) := fun _ _ _ _ _ _ _ _ => by abel
      have hpair : ∀ (p : Prop) [Decidable p] (A B : Matrix (Fin n) (Fin n) R),
          (if p then A else 0) - (if p then B else 0) = if p then A - B else 0 :=
        fun p _ A B => by split_ifs <;> simp
      rw [h4, hpair, hpair, hpair, hpair]

/-- In dimension `n = 1`, all rotation generators `s_{jk}` vanish. -/
theorem sEl_fin_one_eq_zero (j k : Fin 1) : (sEl j k : Schrodinger 1 R) = 0 := by
  rw [Subsingleton.elim j k, sEl_self]

/-- In dimension `n = 2`, `[s_{01}, x_0] = -x_1`. -/
theorem lie_sEl_zero_one_xEl_zero :
    ⁅(sEl 0 1 : Schrodinger 2 R), (xEl 0 : Schrodinger 2 R)⁆ = -xEl 1 := by
  rw [lie_sEl_xEl]; simp

/-- In dimension `n = 2`, `[s_{01}, x_1] = x_0`. -/
theorem lie_sEl_zero_one_xEl_one :
    ⁅(sEl 0 1 : Schrodinger 2 R), (xEl 1 : Schrodinger 2 R)⁆ = xEl 0 := by
  rw [lie_sEl_xEl]; simp

/-- In dimension `n = 2`, `[s_{01}, y_0] = -y_1`. -/
theorem lie_sEl_zero_one_yEl_zero :
    ⁅(sEl 0 1 : Schrodinger 2 R), (yEl 0 : Schrodinger 2 R)⁆ = -yEl 1 := by
  rw [lie_sEl_yEl]; simp

/-- In dimension `n = 2`, `[s_{01}, y_1] = y_0`. -/
theorem lie_sEl_zero_one_yEl_one :
    ⁅(sEl 0 1 : Schrodinger 2 R), (yEl 1 : Schrodinger 2 R)⁆ = yEl 0 := by
  rw [lie_sEl_yEl]; simp

end BracketRelations

/-! ### 2. Coordinate extraction functionals -/

section Coordinates

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Linear functional extracting the `eEl` coordinate (`A 0 1` in `sl₂`). -/
def eCoeff : Schrodinger n R →ₗ[R] R where
  toFun u := u.right.1.val 0 1; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Linear functional extracting the `fEl` coordinate (`A 1 0` in `sl₂`). -/
def fCoeff : Schrodinger n R →ₗ[R] R where
  toFun u := u.right.1.val 1 0; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Linear functional extracting the `hEl` coordinate (`A 0 0` in `sl₂`). -/
def hCoeff : Schrodinger n R →ₗ[R] R where
  toFun u := u.right.1.val 0 0; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Linear functional extracting the central `zEl` coordinate in `Heisenberg n R`. -/
def zCoeff : Schrodinger n R →ₗ[R] R where
  toFun u := u.left.val (Sum.inl ()) (Sum.inr (Sum.inr ()))
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Linear functional extracting the `xEl i` coordinate in `Heisenberg n R`. -/
def xCoeff (i : Fin n) : Schrodinger n R →ₗ[R] R where
  toFun u := u.left.val (Sum.inl ()) (Sum.inr (Sum.inl i))
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Linear functional extracting the `yEl i` coordinate in `Heisenberg n R`. -/
def yCoeff (i : Fin n) : Schrodinger n R →ₗ[R] R where
  toFun u := u.left.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ()))
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Linear functional extracting the `(j, k)` entry of the `so_n` component. -/
def sCoeff (j k : Fin n) : Schrodinger n R →ₗ[R] R where
  toFun u := u.right.2.val j k; map_add' _ _ := rfl; map_smul' _ _ := rfl

theorem eCoeff_apply (u : Schrodinger n R) : eCoeff u = u.right.1.val 0 1 := by rfl
theorem fCoeff_apply (u : Schrodinger n R) : fCoeff u = u.right.1.val 1 0 := by rfl
theorem hCoeff_apply (u : Schrodinger n R) : hCoeff u = u.right.1.val 0 0 := by rfl
theorem zCoeff_apply (u : Schrodinger n R) :
    zCoeff u = u.left.val (Sum.inl ()) (Sum.inr (Sum.inr ())) := by rfl
theorem xCoeff_apply (i : Fin n) (u : Schrodinger n R) :
    xCoeff i u = u.left.val (Sum.inl ()) (Sum.inr (Sum.inl i)) := by rfl
theorem yCoeff_apply (i : Fin n) (u : Schrodinger n R) :
    yCoeff i u = u.left.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())) := by rfl
theorem sCoeff_apply (j k : Fin n) (u : Schrodinger n R) :
    sCoeff j k u = u.right.2.val j k := by rfl

@[simp] theorem eCoeff_eEl : eCoeff (eEl : Schrodinger n R) = 1 := by simp [eCoeff_apply, eEl_def]
@[simp] theorem eCoeff_fEl : eCoeff (fEl : Schrodinger n R) = 0 := by simp [eCoeff_apply, fEl_def]
@[simp] theorem eCoeff_hEl : eCoeff (hEl : Schrodinger n R) = 0 := by simp [eCoeff_apply, hEl_def]
@[simp] theorem eCoeff_zEl : eCoeff (zEl : Schrodinger n R) = 0 := by rfl
@[simp] theorem eCoeff_xEl (i : Fin n) : eCoeff (xEl i : Schrodinger n R) = 0 := by rfl
@[simp] theorem eCoeff_yEl (i : Fin n) : eCoeff (yEl i : Schrodinger n R) = 0 := by rfl
@[simp] theorem eCoeff_sEl (j k : Fin n) : eCoeff (sEl j k : Schrodinger n R) = 0 := by rfl

@[simp] theorem fCoeff_eEl : fCoeff (eEl : Schrodinger n R) = 0 := by simp [fCoeff_apply, eEl_def]
@[simp] theorem fCoeff_fEl : fCoeff (fEl : Schrodinger n R) = 1 := by simp [fCoeff_apply, fEl_def]
@[simp] theorem fCoeff_hEl : fCoeff (hEl : Schrodinger n R) = 0 := by simp [fCoeff_apply, hEl_def]
@[simp] theorem fCoeff_zEl : fCoeff (zEl : Schrodinger n R) = 0 := by rfl
@[simp] theorem fCoeff_xEl (i : Fin n) : fCoeff (xEl i : Schrodinger n R) = 0 := by rfl
@[simp] theorem fCoeff_yEl (i : Fin n) : fCoeff (yEl i : Schrodinger n R) = 0 := by rfl
@[simp] theorem fCoeff_sEl (j k : Fin n) : fCoeff (sEl j k : Schrodinger n R) = 0 := by rfl

@[simp] theorem hCoeff_eEl : hCoeff (eEl : Schrodinger n R) = 0 := by simp [hCoeff_apply, eEl_def]
@[simp] theorem hCoeff_fEl : hCoeff (fEl : Schrodinger n R) = 0 := by simp [hCoeff_apply, fEl_def]
@[simp] theorem hCoeff_hEl : hCoeff (hEl : Schrodinger n R) = 1 := by simp [hCoeff_apply, hEl_def]
@[simp] theorem hCoeff_zEl : hCoeff (zEl : Schrodinger n R) = 0 := by rfl
@[simp] theorem hCoeff_xEl (i : Fin n) : hCoeff (xEl i : Schrodinger n R) = 0 := by rfl
@[simp] theorem hCoeff_yEl (i : Fin n) : hCoeff (yEl i : Schrodinger n R) = 0 := by rfl
@[simp] theorem hCoeff_sEl (j k : Fin n) : hCoeff (sEl j k : Schrodinger n R) = 0 := by rfl

@[simp] theorem zCoeff_eEl : zCoeff (eEl : Schrodinger n R) = 0 := by rfl
@[simp] theorem zCoeff_fEl : zCoeff (fEl : Schrodinger n R) = 0 := by rfl
@[simp] theorem zCoeff_hEl : zCoeff (hEl : Schrodinger n R) = 0 := by rfl
@[simp] theorem zCoeff_zEl : zCoeff (zEl : Schrodinger n R) = 1 := by simp [zCoeff_apply, zEl_def]
@[simp] theorem zCoeff_xEl (i : Fin n) : zCoeff (xEl i : Schrodinger n R) = 0 := by
  simp [zCoeff_apply, xEl_def]
@[simp] theorem zCoeff_yEl (i : Fin n) : zCoeff (yEl i : Schrodinger n R) = 0 := by
  simp [zCoeff_apply, yEl_def]
@[simp] theorem zCoeff_sEl (j k : Fin n) : zCoeff (sEl j k : Schrodinger n R) = 0 := by rfl

@[simp] theorem xCoeff_eEl (i : Fin n) : xCoeff i (eEl : Schrodinger n R) = 0 := by rfl
@[simp] theorem xCoeff_fEl (i : Fin n) : xCoeff i (fEl : Schrodinger n R) = 0 := by rfl
@[simp] theorem xCoeff_hEl (i : Fin n) : xCoeff i (hEl : Schrodinger n R) = 0 := by rfl
@[simp] theorem xCoeff_zEl (i : Fin n) : xCoeff i (zEl : Schrodinger n R) = 0 := by
  simp [xCoeff_apply, zEl_def]
@[simp] theorem xCoeff_xEl (i j : Fin n) :
    xCoeff i (xEl j : Schrodinger n R) = if i = j then 1 else 0 := by simp [xCoeff_apply, xEl_def]
@[simp] theorem xCoeff_yEl (i j : Fin n) : xCoeff i (yEl j : Schrodinger n R) = 0 := by
  simp [xCoeff_apply, yEl_def]
@[simp] theorem xCoeff_sEl (i j k : Fin n) : xCoeff i (sEl j k : Schrodinger n R) = 0 := by rfl

@[simp] theorem yCoeff_eEl (i : Fin n) : yCoeff i (eEl : Schrodinger n R) = 0 := by rfl
@[simp] theorem yCoeff_fEl (i : Fin n) : yCoeff i (fEl : Schrodinger n R) = 0 := by rfl
@[simp] theorem yCoeff_hEl (i : Fin n) : yCoeff i (hEl : Schrodinger n R) = 0 := by rfl
@[simp] theorem yCoeff_zEl (i : Fin n) : yCoeff i (zEl : Schrodinger n R) = 0 := by
  simp [yCoeff_apply, zEl_def]
@[simp] theorem yCoeff_xEl (i j : Fin n) : yCoeff i (xEl j : Schrodinger n R) = 0 := by
  simp [yCoeff_apply, xEl_def]
@[simp] theorem yCoeff_yEl (i j : Fin n) :
    yCoeff i (yEl j : Schrodinger n R) = if i = j then 1 else 0 := by simp [yCoeff_apply, yEl_def]
@[simp] theorem yCoeff_sEl (i j k : Fin n) : yCoeff i (sEl j k : Schrodinger n R) = 0 := by rfl

@[simp] theorem sCoeff_eEl (j k : Fin n) : sCoeff j k (eEl : Schrodinger n R) = 0 := by rfl
@[simp] theorem sCoeff_fEl (j k : Fin n) : sCoeff j k (fEl : Schrodinger n R) = 0 := by rfl
@[simp] theorem sCoeff_hEl (j k : Fin n) : sCoeff j k (hEl : Schrodinger n R) = 0 := by rfl
@[simp] theorem sCoeff_zEl (j k : Fin n) : sCoeff j k (zEl : Schrodinger n R) = 0 := by rfl
@[simp] theorem sCoeff_xEl (j k i : Fin n) : sCoeff j k (xEl i : Schrodinger n R) = 0 := by rfl
@[simp] theorem sCoeff_yEl (j k i : Fin n) : sCoeff j k (yEl i : Schrodinger n R) = 0 := by rfl
@[simp] theorem sCoeff_sEl (j k l m : Fin n) :
    sCoeff j k (sEl l m : Schrodinger n R) =
      (if l = j ∧ m = k then 1 else 0) - (if m = j ∧ l = k then 1 else 0) := by
  simp [sCoeff_apply, sEl_def, Matrix.single_apply]

/-- Evaluation of `sCoeff j k` on `sEl l m` when both pairs are strictly ordered (`j < k`,
`l < m`). -/
theorem sCoeff_sEl_of_lt {j k l m : Fin n} (hjk : j < k) (hlm : l < m) :
    sCoeff j k (sEl l m : Schrodinger n R) = if j = l ∧ k = m then 1 else 0 := by
  rw [sCoeff_sEl]
  have hne : ¬(m = j ∧ l = k) := fun ⟨h1, h2⟩ =>
    absurd (lt_trans (h1 ▸ hjk) (h2 ▸ hlm)) (lt_irrefl _)
  simp only [hne, ↓reduceIte, sub_zero]
  by_cases h1 : j = l <;> by_cases h2 : k = m
  · subst h1; subst h2; simp
  · simp [h1, h2, ne_comm.mp h2]
  · simp [h1, h2, ne_comm.mp h1]
  · simp [h1, ne_comm.mp h1]

/-- Antisymmetry of `sCoeff`: `sCoeff k j u = -sCoeff j k u`. -/
theorem sCoeff_swap (j k : Fin n) (u : Schrodinger n R) : sCoeff k j u = -sCoeff j k u := by
  have hso := (Orthogonal.mem_so (Fin n) R u.right.2.val).mp u.right.2.property
  change u.right.2.val k j = -u.right.2.val j k
  simpa using congrFun (congrFun hso j) k

/-- Diagonal `sCoeff j j u` entries vanish when `2` is invertible in `R`. -/
theorem sCoeff_self_eq_zero [Invertible (2 : R)] (j : Fin n) (u : Schrodinger n R) :
    sCoeff j j u = 0 := by
  have h2 : (2 : R) * sCoeff j j u = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp (sCoeff_swap j j u)
  simpa using congrArg (fun x => ⅟(2 : R) * x) h2

end Coordinates

end Papers.arxiv_2303_08180
