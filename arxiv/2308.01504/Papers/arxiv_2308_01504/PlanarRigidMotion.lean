module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Boqing Xue, "New-type
   Quasirandom Groups and Applications", arXiv:2308.01504, https://arxiv.org/abs/2308.01504,
   DOI: https://doi.org/10.1007/s00041-024-10118-7. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Papers.arxiv_2308_01504.Quasirandom
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.FinTwo
import TauCeti.RepresentationTheory.CharacterTable.Completeness

/-!
# Planar Rigid-Motion Group, Representation Classification, and Quasirandomness

This module formalizes Sections 1.2 and 4 of `arXiv:2308.01504` for finite fields `F` of odd
characteristic (`ringChar F ≠ 2`):

1. **Quadratic character and order parameters**:
   $\varepsilon_q = \left(\frac{-1}{q}\right)$, $Q = q - \varepsilon_q$, and
   $Q' = q + \varepsilon_q$, satisfying $Q Q' = q^2 - 1$, $Q \ge 4$, and $Q' \ge 2$.
2. **Structure of $\mathrm{SO}_2(F)$**:
   explicit matrix description, commutativity, cyclicity (`isCyclic_so2`), and cardinality
   $\lvert \mathrm{SO}_2(F) \rvert = Q$ via `finTwoMulEquivUnits` when $-1 \in (F^\times)^2$ and
   via the norm-$1$ subgroup of $(F[X]/(X^2 + 1))^\times$ otherwise.
3. **Rigid-motion group $G_0 = F^2 \rtimes_\varphi \mathrm{SO}_2(F)$**:
   the affine action `rigidApply` preserving the quadratic distance $(x - y) \cdot (x - y)$,
   inversion and conjugation formulas, invertibility of $1 - h$ for $h \ne 1$ (`lem_invertible`),
   and free action / orbit cardinality $Q$ on $F^2 \setminus \{0\}$.
4. **Conjugacy classes and representation classification (`thm_repn_dim_H0`)**:
   $\lvert \mathrm{Cl}(G_0) \rvert = Q + Q'$, explicit construction of the $Q$ Type I degree-$1$
   irreducible representations `typeIRep`, upper bound $\dim \sigma \le Q$ for all irreducible
   representations of $G_0$, equality $\dim \sigma = Q$ for all $Q'$ Type II irreducible
   representations, and $Q$-quasirandomness on $F^2$ (`rigidMotion_isQuasirandomOn`).
5. **Area-preserving affine group $G_1 = F^2 \rtimes_\varphi \mathrm{SL}_2(F)$ (`rm2`)**:
   $Q$-quasirandomness on $F^2$ via restriction to $\mathrm{SO}_2(F)$ and Gowers
   $((q - 1)/2)$-quasirandomness of $G_1$.

## Source correspondence

* Section 1.2 (`main.tex`, lines 343–396): `epsChar`, `so2Order`, `so2DualOrder`,
  `RigidMotionGroup`, `rigidApply`, `rigidMotion_repn_classification`,
  `rigidMotion_isQuasirandomOn`, `sl2Action`, `sl2Affine_isQuasirandom`.
* Section 4 (`main.tex`, lines 694–781): `rigidMotion_inv`, `rigidMotion_conj`,
  `one_sub_isUnit_of_ne_one`, `natCard_so2Orbit`,
  `card_conjClasses_rigidMotion`, `typeILinearChar`, `typeIRep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_01504

open scoped Matrix MatrixGroups

/-! ### 1. Quadratic character `epsChar` and orders `so2Order`, `so2DualOrder` -/

section OrderParameters

/-- The quadratic character value `ε_q = (-1 / q)` of `-1` in a finite field `F`. -/
noncomputable def epsChar (F : Type*) [Field F] [Fintype F] : ℤ :=
  let _ := Classical.decEq F
  quadraticChar F (-1)

theorem epsChar_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    epsChar F = quadraticChar F (-1) := by
  simp only [epsChar]; congr; exact Subsingleton.elim _ _

/-- The order `Q = q - ε_q` of `SO₂(F)` over a finite field `F` of odd characteristic. -/
noncomputable def so2Order (F : Type*) [Field F] [Fintype F] : ℕ :=
  Int.toNat ((Fintype.card F : ℤ) - epsChar F)

theorem so2Order_def (F : Type*) [Field F] [Fintype F] :
    so2Order F = Int.toNat ((Fintype.card F : ℤ) - epsChar F) := by rfl

/-- The dual parameter `Q' = q + ε_q` counting Type II irreducible representations of
`RigidMotionGroup F`. -/
noncomputable def so2DualOrder (F : Type*) [Field F] [Fintype F] : ℕ :=
  Int.toNat ((Fintype.card F : ℤ) + epsChar F)

theorem so2DualOrder_def (F : Type*) [Field F] [Fintype F] :
    so2DualOrder F = Int.toNat ((Fintype.card F : ℤ) + epsChar F) := by rfl

private lemma three_le_card_of_char_ne_two {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) : 3 ≤ Fintype.card F := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  omega

theorem epsChar_eq_chi4 {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    epsChar F = ZMod.χ₄ (Fintype.card F) := by
  let _ := Classical.decEq F
  rw [epsChar_def]
  exact quadraticChar_neg_one hF

theorem epsChar_eq_one_or_neg_one {F : Type*} [Field F] [Fintype F] :
    epsChar F = 1 ∨ epsChar F = -1 := by
  let _ := Classical.decEq F
  rw [epsChar_def]
  exact quadraticChar_dichotomy (neg_ne_zero.mpr one_ne_zero)

theorem epsChar_eq_one_iff_isSquare {F : Type*} [Field F] [Fintype F] :
    epsChar F = 1 ↔ IsSquare (-1 : F) := by
  let _ := Classical.decEq F
  rw [epsChar_def]
  exact quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)

theorem epsChar_eq_neg_one_iff_not_isSquare {F : Type*} [Field F] [Fintype F] :
    epsChar F = -1 ↔ ¬ IsSquare (-1 : F) := by
  let _ := Classical.decEq F
  rw [epsChar_def]
  exact quadraticChar_neg_one_iff_not_isSquare

theorem epsChar_eq_one_iff {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    epsChar F = 1 ↔ Fintype.card F % 4 = 1 := by
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  rw [epsChar_eq_chi4 hF, ZMod.χ₄_nat_eq_if_mod_four]
  simp only [hodd, one_ne_zero, ↓reduceIte]
  split_ifs with hm <;> simp [hm]

theorem epsChar_eq_neg_one_iff {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    epsChar F = -1 ↔ Fintype.card F % 4 = 3 := by
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  rw [epsChar_eq_chi4 hF, ZMod.χ₄_nat_eq_if_mod_four]
  simp only [hodd, one_ne_zero, ↓reduceIte]
  split_ifs with hm
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ by omega⟩
  · exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩

theorem coe_so2Order {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    (so2Order F : ℤ) = (Fintype.card F : ℤ) - epsChar F := by
  have h3 := three_le_card_of_char_ne_two hF
  rcases epsChar_eq_one_or_neg_one (F := F) with h | h <;> rw [so2Order_def] <;> omega

theorem coe_so2DualOrder {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    (so2DualOrder F : ℤ) = (Fintype.card F : ℤ) + epsChar F := by
  have h3 := three_le_card_of_char_ne_two hF
  rcases epsChar_eq_one_or_neg_one (F := F) with h | h <;> rw [so2DualOrder_def] <;> omega

theorem so2Order_mul_so2DualOrder {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    so2Order F * so2DualOrder F = Fintype.card F ^ 2 - 1 := by
  have h3 := three_le_card_of_char_ne_two hF
  have hsq : epsChar F ^ 2 = 1 := by
    rcases epsChar_eq_one_or_neg_one (F := F) with h | h <;> simp [h]
  zify [Nat.one_le_pow 2 (Fintype.card F) (by omega)]
  rw [coe_so2Order hF, coe_so2DualOrder hF]
  linear_combination -hsq

theorem so2Order_add_so2DualOrder {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    so2Order F + so2DualOrder F = 2 * Fintype.card F := by
  zify
  rw [coe_so2Order hF, coe_so2DualOrder hF]
  ring

theorem four_le_so2Order {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    4 ≤ so2Order F := by
  have h3 := three_le_card_of_char_ne_two hF
  have hz := coe_so2Order hF
  rcases epsChar_eq_one_or_neg_one (F := F) with h | h
  · have hmod := (epsChar_eq_one_iff hF).mp h
    omega
  · omega

theorem two_le_so2DualOrder {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    2 ≤ so2DualOrder F := by
  have h3 := three_le_card_of_char_ne_two hF
  have hz := coe_so2DualOrder hF
  rcases epsChar_eq_one_or_neg_one (F := F) with h | h <;> omega

end OrderParameters

/-! ### 2. Structure of `SO₂(F)` -/

section SO2Structure

theorem mem_so2_iff {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M ∈ Matrix.specialOrthogonalGroup (Fin 2) R ↔
      ∃ a b : R, M = !![a, -b; b, a] ∧ a ^ 2 + b ^ 2 = 1 := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
  constructor
  · rintro ⟨h00, h01, hsq⟩
    refine ⟨M 0 0, M 1 0, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, h01]
    · simpa [h01, sq] using hsq
  · rintro ⟨a, b, rfl, hab⟩
    simp [hab]

theorem so2_mul_comm {R : Type*} [CommRing R]
    (h₁ h₂ : Matrix.specialOrthogonalGroup (Fin 2) R) :
    h₁ * h₂ = h₂ * h₁ := by
  obtain ⟨a₁, b₁, h₁eq, _⟩ := (mem_so2_iff h₁.1).mp h₁.2
  obtain ⟨a₂, b₂, h₂eq, _⟩ := (mem_so2_iff h₂.1).mp h₂.2
  apply Subtype.ext
  change h₁.1 * h₂.1 = h₂.1 * h₁.1
  rw [h₁eq, h₂eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Canonical `Fintype` instance on `SO₂(R)` for finite commutative rings `R`. -/
noncomputable scoped instance instFintypeSO2 (R : Type*) [CommRing R] [Fintype R] :
    Fintype (Matrix.specialOrthogonalGroup (Fin 2) R) :=
  let _ := Classical.propDecidable
  Subtype.fintype _

section NonSquareAdjoin

private lemma irreducible_X_sq_add_one {F : Type*} [Field F] (hnsq : ¬ IsSquare (-1 : F)) :
    Irreducible (Polynomial.X ^ 2 + 1 : Polynomial F) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun r hr ↦ ?_
  · have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial F).natDegree = 2 :=
      Polynomial.natDegree_X_pow_add_C
    rw [hdeg]
    decide
  · simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hr
    exact hnsq ⟨r, by linear_combination -hr⟩

private lemma finTwo_adjoinRoot_aux {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (hnsq : ¬ IsSquare (-1 : F)) :
    IsCyclic (Matrix.specialOrthogonalGroup (Fin 2) F) ∧
      Nat.card (Matrix.specialOrthogonalGroup (Fin 2) F) = Fintype.card F + 1 := by
  classical
  let P : Polynomial F := Polynomial.X ^ 2 + 1
  have hP_irr : Irreducible P := irreducible_X_sq_add_one hnsq
  have : Fact (Irreducible P) := ⟨hP_irr⟩
  have hP_monic : P.Monic := Polynomial.monic_X_pow_add_C 1 (by omega)
  have hP_deg : P.natDegree = 2 := Polynomial.natDegree_X_pow_add_C
  let K := AdjoinRoot P
  let i : K := AdjoinRoot.root P
  let ι : F →+* K := AdjoinRoot.of P
  have hi_sq : i ^ 2 = -1 := by
    have hr : P.eval₂ ι i = 0 := AdjoinRoot.eval₂_root P
    simp only [P, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at hr
    exact eq_neg_of_add_eq_zero_left hr
  let pb : PowerBasis F K := AdjoinRoot.powerBasis hP_irr.ne_zero
  have hK_fin : Finite K :=
    Finite.of_equiv (Fin pb.dim → F) pb.basis.equivFun.toEquiv.symm
  let _ : Fintype K := Fintype.ofFinite K
  have hK_card : Fintype.card K = Fintype.card F ^ 2 := by
    have hc := Module.card_eq_pow_finrank (K := F) (V := K)
    have hdim : pb.dim = 2 := (AdjoinRoot.powerBasis_dim hP_irr.ne_zero).trans hP_deg
    rwa [PowerBasis.finrank pb, hdim] at hc
  let q := Fintype.card F
  have hq3 : 3 ≤ q := three_le_card_of_char_ne_two hF
  have hq_mod4 : q % 4 = 3 := by
    by_contra hne
    exact hnsq (FiniteField.isSquare_neg_one_iff.mpr hne)
  have hi_pow_q : i ^ q = -i := by
    have hdiv : q = 4 * (q / 4) + 3 := by omega
    have hi4 : i ^ 4 = 1 := by linear_combination (i ^ 2 - 1) * hi_sq
    have hi3 : i ^ 3 = -i := by linear_combination i * hi_sq
    rw [hdiv, pow_add, pow_mul, hi4, one_pow, one_mul, hi3]
  have hpow_add : ∀ x y : K, (x + y) ^ q = x ^ q + y ^ q := fun x y ↦ by
    obtain ⟨p, _, n, hp, hqpn⟩ := FiniteField.card' F
    have : Fact p.Prime := ⟨hp⟩
    have : CharP K p := charP_of_injective_algebraMap ι.injective p
    have : ExpChar K p := ExpChar.prime hp
    change (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F
    rw [hqpn, add_pow_expChar_pow]
  have hconj : ∀ a b : F, (ι a + i * ι b) ^ q = ι a - i * ι b := fun a b ↦ by
    rw [hpow_add, mul_pow, ← map_pow ι a q, ← map_pow ι b q,
      FiniteField.pow_card a, FiniteField.pow_card b, hi_pow_q]
    ring
  let φ : Matrix.specialOrthogonalGroup (Fin 2) F →* Kˣ :=
    { toFun := fun M ↦ Matrix.SpecialOrthogonalGroup.finTwoToUnit i hi_sq
        (Matrix.SpecialOrthogonalGroup.map ι M)
      map_one' := Units.ext (by simp [Matrix.SpecialOrthogonalGroup.coe_finTwoToUnit])
      map_mul' := fun M N ↦ by
        rw [map_mul, Matrix.SpecialOrthogonalGroup.finTwoToUnit_mul] }
  have hφ_coe : ∀ M, (φ M : K) = ι (M.1 0 0) + i * ι (M.1 0 1) := fun M ↦ by
    simp [φ, Matrix.SpecialOrthogonalGroup.coe_finTwoToUnit,
      Matrix.SpecialOrthogonalGroup.coe_map]
  have hφ_pow : ∀ M, φ M ^ (q + 1) = 1 := fun M ↦ by
    apply Units.ext
    push_cast
    rw [pow_succ, hφ_coe, hconj (M.1 0 0) (M.1 0 1)]
    have hM := (Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp M.2).2.2
    rw [← map_one ι, ← hM, map_add, map_pow, map_pow]
    linear_combination -ι (M.1 0 1) ^ 2 * hi_sq
  let S : Subgroup Kˣ := (powMonoidHom (q + 1) : Kˣ →* Kˣ).ker
  let φ' : Matrix.specialOrthogonalGroup (Fin 2) F →* S :=
    MonoidHom.codRestrict φ S hφ_pow
  have hφ'_inj : Function.Injective φ' := by
    intro M N hMN
    have hcoe : (φ M : K) = (φ N : K) := congrArg (fun x : S ↦ ((x : Kˣ) : K)) hMN
    rw [hφ_coe, hφ_coe] at hcoe
    have hlin : AdjoinRoot.mk P
        (Polynomial.C (M.1 0 0 - N.1 0 0) + Polynomial.C (M.1 0 1 - N.1 0 1) * Polynomial.X) =
        0 := by
      simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      change ι (M.1 0 0 - N.1 0 0) + ι (M.1 0 1 - N.1 0 1) * i = 0
      rw [map_sub, map_sub]
      linear_combination hcoe
    rw [AdjoinRoot.mk_eq_zero] at hlin
    have hdeg_lt : (Polynomial.C (M.1 0 0 - N.1 0 0) +
        Polynomial.C (M.1 0 1 - N.1 0 1) * Polynomial.X).degree < P.degree := by
      rw [Polynomial.degree_eq_natDegree hP_irr.ne_zero, hP_deg]
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
        (Polynomial.degree_C_le.trans_lt (by decide))
        ((Polynomial.degree_C_mul_X_le _).trans_lt (by decide)))
    have hpoly : Polynomial.C (M.1 0 0 - N.1 0 0) +
        Polynomial.C (M.1 0 1 - N.1 0 1) * Polynomial.X = 0 :=
      Polynomial.eq_zero_of_dvd_of_degree_lt hlin hdeg_lt
    have h00 : M.1 0 0 = N.1 0 0 := sub_eq_zero.mp <| by
      simpa using congrArg (fun p : Polynomial F ↦ p.coeff 0) hpoly
    have h01 : M.1 0 1 = N.1 0 1 := sub_eq_zero.mp <| by
      simpa using congrArg (fun p : Polynomial F ↦ p.coeff 1) hpoly
    have hM := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp M.2
    have hN := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp N.2
    apply Subtype.ext
    ext r s
    fin_cases r <;> fin_cases s
    · exact h00
    · exact h01
    · have hM10 : M.1 1 0 = -M.1 0 1 := by simpa using (congrArg Neg.neg hM.2.1).symm
      have hN10 : N.1 1 0 = -N.1 0 1 := by simpa using (congrArg Neg.neg hN.2.1).symm
      simp [hM10, hN10, h01]
    · simp [← hM.1, ← hN.1, h00]
  have hφ'_surj : Function.Surjective φ' := by
    rintro ⟨u, hu⟩
    have huq : (u : K) ^ q = ((u⁻¹ : Kˣ) : K) := by
      have hu_pow : u ^ (q + 1) = 1 := MonoidHom.mem_ker.mp hu
      have hu1 : u ^ q * u = 1 := by simpa [pow_succ] using hu_pow
      exact congrArg Units.val (eq_inv_of_mul_eq_one_left hu1)
    let f : Polynomial F := AdjoinRoot.modByMonicHom hP_monic (u : K)
    let a : F := f.coeff 0
    let b : F := f.coeff 1
    have hf_deg : f.natDegree < 2 := by
      have hlt : f.degree < P.degree := by
        obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (u : K)
        dsimp only [f]
        rw [← hg, AdjoinRoot.modByMonicHom_mk]
        exact Polynomial.degree_modByMonic_lt g hP_monic
      rw [Polynomial.degree_eq_natDegree hP_irr.ne_zero, hP_deg] at hlt
      by_cases hf0 : f = 0
      · simp [hf0]
      · exact Nat.cast_lt.mp ((Polynomial.degree_eq_natDegree hf0).symm ▸ hlt)
    have hf_eq : f = Polynomial.C a + Polynomial.C b * Polynomial.X := by
      ext n
      rcases lt_or_ge n 2 with hn | hn
      · interval_cases n <;> simp [a, b]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf_deg.trans_le hn), Polynomial.coeff_add,
          Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero]
    have hu_repr : (u : K) = ι a + i * ι b := by
      have hmk := AdjoinRoot.mk_leftInverse hP_monic (u : K)
      rw [← hmk]
      change AdjoinRoot.mk P f = ι a + i * ι b
      rw [hf_eq]
      simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      change ι a + ι b * i = ι a + i * ι b
      ring
    have hinv_repr : ((u⁻¹ : Kˣ) : K) = ι a - i * ι b := by
      rw [← huq, hu_repr, hconj a b]
    have hab1 : a ^ 2 + b ^ 2 = 1 := by
      apply ι.injective
      rw [map_one, map_add, map_pow, map_pow]
      have hmul : (u : K) * ((u⁻¹ : Kˣ) : K) = 1 := Units.mul_inv u
      rw [hu_repr, hinv_repr] at hmul
      calc
        ι a ^ 2 + ι b ^ 2 = ι a ^ 2 - i ^ 2 * ι b ^ 2 := by rw [hi_sq]; ring
        _ = (ι a + i * ι b) * (ι a - i * ι b) := by ring
        _ = 1 := hmul
    refine ⟨⟨!![a, b; -b, a], Matrix.of_mem_specialOrthogonalGroup_fin_two_iff.mpr
      ⟨rfl, (neg_neg _).symm, hab1⟩⟩, Subtype.ext (Units.ext ?_)⟩
    change (φ _ : K) = (u : K)
    rw [hφ_coe, hu_repr]
    simp
  have e : Matrix.specialOrthogonalGroup (Fin 2) F ≃* S :=
    MulEquiv.ofBijective φ' ⟨hφ'_inj, hφ'_surj⟩
  have hcyc_SO : IsCyclic (Matrix.specialOrthogonalGroup (Fin 2) F) :=
    isCyclic_of_injective e.toMonoidHom e.injective
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_g : orderOf g = (q - 1) * (q + 1) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, hK_card]
    change q ^ 2 - 1 = (q - 1) * (q + 1)
    zify [Nat.one_le_pow 2 q (by omega), (by omega : 1 ≤ q)]
    ring
  let z : Kˣ := g ^ (q - 1)
  have hS_eq : S = Subgroup.zpowers z := by
    apply le_antisymm
    · intro x hx
      obtain ⟨k, rfl⟩ := hg x
      have hxk : g ^ (k * ((q + 1 : ℕ) : ℤ)) = 1 := by
        rw [zpow_mul, zpow_natCast]
        exact MonoidHom.mem_ker.mp hx
      have hdvd : ((orderOf g : ℕ) : ℤ) ∣ k * ((q + 1 : ℕ) : ℤ) :=
        orderOf_dvd_iff_zpow_eq_one.mpr hxk
      rw [hord_g, Nat.cast_mul] at hdvd
      have hdvd' : ((q - 1 : ℕ) : ℤ) ∣ k :=
        Int.dvd_of_mul_dvd_mul_right (by positivity) hdvd
      obtain ⟨m, rfl⟩ := hdvd'
      exact ⟨m, by simp [z, zpow_mul, zpow_natCast]⟩
    · exact Subgroup.zpowers_le_of_mem (show z ^ (q + 1) = 1 by
        change (g ^ (q - 1)) ^ (q + 1) = 1
        rw [← pow_mul, ← hord_g, pow_orderOf_eq_one])
  have hord_z : orderOf z = q + 1 := by
    rw [orderOf_pow g, hord_g, Nat.gcd_comm,
      Nat.gcd_eq_left (Nat.dvd_mul_right (q - 1) (q + 1)),
      Nat.mul_div_cancel_left (q + 1) (by omega)]
  exact ⟨hcyc_SO, (Nat.card_congr e.toEquiv).trans (by rw [hS_eq, Nat.card_zpowers, hord_z])⟩

private lemma finTwo_square_aux {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (hsq : IsSquare (-1 : F)) :
    IsCyclic (Matrix.specialOrthogonalGroup (Fin 2) F) ∧
      Nat.card (Matrix.specialOrthogonalGroup (Fin 2) F) = Fintype.card F - 1 := by
  let _ := Classical.decEq F
  obtain ⟨i, hi'⟩ := hsq
  have hi : i ^ 2 = -1 := by rw [sq, ← hi']
  have hhalf : 2 * (2 : F)⁻¹ = 1 := mul_inv_cancel₀ (Ring.two_ne_zero hF)
  let e : Matrix.specialOrthogonalGroup (Fin 2) F ≃* Fˣ :=
    Matrix.SpecialOrthogonalGroup.finTwoMulEquivUnits i (2 : F)⁻¹ hi hhalf
  exact ⟨isCyclic_of_injective e.toMonoidHom e.injective,
    by rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_units]⟩

end NonSquareAdjoin

theorem isCyclic_so2 {F : Type*} [Field F] [Finite F] (hF : ringChar F ≠ 2) :
    IsCyclic (Matrix.specialOrthogonalGroup (Fin 2) F) := by
  let _ := Fintype.ofFinite F
  by_cases hsq : IsSquare (-1 : F)
  · exact (finTwo_square_aux hF hsq).1
  · exact (finTwo_adjoinRoot_aux hF hsq).1

theorem natCard_so2 {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    Nat.card (Matrix.specialOrthogonalGroup (Fin 2) F) = so2Order F := by
  have h3 := three_le_card_of_char_ne_two hF
  have hq := coe_so2Order hF
  by_cases hsq : IsSquare (-1 : F)
  · have hcard := (finTwo_square_aux hF hsq).2
    have heps := (epsChar_eq_one_iff_isSquare (F := F)).mpr hsq
    rw [heps] at hq
    omega
  · have hcard := (finTwo_adjoinRoot_aux hF hsq).2
    have heps := (epsChar_eq_neg_one_iff_not_isSquare (F := F)).mpr hsq
    rw [heps] at hq
    omega

theorem card_so2 (F : Type*) [Field F] [Fintype F]
    [Fintype (Matrix.specialOrthogonalGroup (Fin 2) F)] (hF : ringChar F ≠ 2) :
    Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) F) = so2Order F := by
  rw [Fintype.card_eq_nat_card]
  exact natCard_so2 hF

theorem exists_generator_so2 {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    ∃ γ : Matrix.specialOrthogonalGroup (Fin 2) F, ∀ h, ∃ j < so2Order F, γ ^ j = h := by
  have : IsCyclic (Matrix.specialOrthogonalGroup (Fin 2) F) := isCyclic_so2 hF
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Matrix.specialOrthogonalGroup (Fin 2) F)
  have hord : orderOf γ = so2Order F := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, natCard_so2 hF]
  refine ⟨γ, fun h ↦ ?_⟩
  obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr (hγ h)
  have hpos : 0 < so2Order F := by
    have := four_le_so2Order hF
    omega
  refine ⟨j % so2Order F, Nat.mod_lt j hpos, ?_⟩
  rwa [← hord, pow_mod_orderOf]

end SO2Structure

/-! ### 3. Rigid-motion group `G₀ = F² ⋊ SO₂(F)`, conjugation, and orbits -/

section RigidMotionBasics

/-- The natural action of `SO₂(F)` by matrix-vector multiplication on
`Multiplicative (Fin 2 → F)`. -/
def rigidAction (F : Type*) [CommRing F] :
    Matrix.specialOrthogonalGroup (Fin 2) F →* MulAut (Multiplicative (Fin 2 → F)) where
  toFun h :=
    { toFun := fun z ↦ Multiplicative.ofAdd (h.1 *ᵥ z.toAdd)
      invFun := fun z ↦ Multiplicative.ofAdd (h⁻¹.1 *ᵥ z.toAdd)
      left_inv := fun z ↦ by
        dsimp only
        rw [toAdd_ofAdd, Matrix.mulVec_mulVec]
        change Multiplicative.ofAdd ((h⁻¹ * h).1 *ᵥ z.toAdd) = z
        simp
      right_inv := fun z ↦ by
        dsimp only
        rw [toAdd_ofAdd, Matrix.mulVec_mulVec]
        change Multiplicative.ofAdd ((h * h⁻¹).1 *ᵥ z.toAdd) = z
        simp
      map_mul' := fun z₁ z₂ ↦ by simp [Matrix.mulVec_add] }
  map_one' := MulEquiv.ext fun z ↦ by simp
  map_mul' h₁ h₂ := MulEquiv.ext fun z ↦ by simp [Matrix.mulVec_mulVec]

@[simp, grind =]
theorem rigidAction_apply {F : Type*} [CommRing F]
    (h : Matrix.specialOrthogonalGroup (Fin 2) F) (z : Multiplicative (Fin 2 → F)) :
    rigidAction F h z = Multiplicative.ofAdd (h.1 *ᵥ z.toAdd) := by
  rfl

theorem toAdd_rigidAction {F : Type*} [CommRing F]
    (h : Matrix.specialOrthogonalGroup (Fin 2) F) (z : Multiplicative (Fin 2 → F)) :
    (rigidAction F h z).toAdd = h.1 *ᵥ z.toAdd := by
  rfl

/-- The planar rigid-motion group `G₀ = F² ⋊[rigidAction F] SO₂(F)`. -/
abbrev RigidMotionGroup (F : Type*) [CommRing F] :=
  Multiplicative (Fin 2 → F) ⋊[rigidAction F] Matrix.specialOrthogonalGroup (Fin 2) F

theorem natCard_rigidMotion {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    Nat.card (RigidMotionGroup F) = Fintype.card F ^ 2 * so2Order F := by
  rw [Nat.card_eq_fintype_card, fintype_card_semidirectProduct, Fintype.card_eq_nat_card,
    Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, card_so2 F hF]

theorem card_rigidMotion (F : Type*) [Field F] [Fintype F]
    [Fintype (RigidMotionGroup F)] (hF : ringChar F ≠ 2) :
    Fintype.card (RigidMotionGroup F) = Fintype.card F ^ 2 * so2Order F := by
  rw [Fintype.card_eq_nat_card]
  exact natCard_rigidMotion hF

/-- Action of a rigid motion `(z, h) ∈ RigidMotionGroup F` on the plane `Fin 2 → F` by
`x ↦ z + h *ᵥ x`. -/
def rigidApply {F : Type*} [CommRing F] (g : RigidMotionGroup F) (x : Fin 2 → F) :
    Fin 2 → F :=
  g.left.toAdd + g.right.1 *ᵥ x

theorem rigidApply_def {F : Type*} [CommRing F] (g : RigidMotionGroup F) (x : Fin 2 → F) :
    rigidApply g x = g.left.toAdd + g.right.1 *ᵥ x := by
  rfl

theorem rigidApply_apply {F : Type*} [CommRing F]
    (z : Multiplicative (Fin 2 → F)) (h : Matrix.specialOrthogonalGroup (Fin 2) F)
    (x : Fin 2 → F) :
    rigidApply (⟨z, h⟩ : RigidMotionGroup F) x = z.toAdd + h.1 *ᵥ x := by
  rfl

@[simp]
theorem rigidApply_one {F : Type*} [CommRing F] (x : Fin 2 → F) :
    rigidApply (1 : RigidMotionGroup F) x = x := by
  simp [rigidApply_def]

@[simp]
theorem rigidApply_mul {F : Type*} [CommRing F] (g₁ g₂ : RigidMotionGroup F) (x : Fin 2 → F) :
    rigidApply (g₁ * g₂) x = rigidApply g₁ (rigidApply g₂ x) := by
  simp only [rigidApply_def, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    toAdd_mul, toAdd_rigidAction, Submonoid.coe_mul, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  abel

theorem rigidApply_dotProduct_sub {F : Type*} [CommRing F] (g : RigidMotionGroup F)
    (x y : Fin 2 → F) :
    dotProduct (rigidApply g x - rigidApply g y) (rigidApply g x - rigidApply g y) =
      dotProduct (x - y) (x - y) := by
  have hsub : rigidApply g x - rigidApply g y = g.right.1 *ᵥ (x - y) := by
    simp only [rigidApply_def, Matrix.mulVec_sub]
    abel
  rw [hsub]
  have horth : g.right.1ᵀ * g.right.1 = 1 := by
    rw [← Matrix.mem_orthogonalGroup_iff']
    exact (Matrix.mem_specialOrthogonalGroup_iff.mp g.right.2).1
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, horth,
    Matrix.vecMul_one]

theorem rigidMotion_inv {F : Type*} [CommRing F]
    (z : Multiplicative (Fin 2 → F)) (h : Matrix.specialOrthogonalGroup (Fin 2) F) :
    (⟨z, h⟩ : RigidMotionGroup F)⁻¹ = ⟨Multiplicative.ofAdd (-(h⁻¹.1 *ᵥ z.toAdd)), h⁻¹⟩ := by
  apply inv_eq_of_mul_eq_one_right
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    rw [SemidirectProduct.mul_left, SemidirectProduct.one_left]
    dsimp only
    rw [toAdd_mul, toAdd_rigidAction, toAdd_ofAdd, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      toAdd_one]
    change z.toAdd + -((h * h⁻¹).1 *ᵥ z.toAdd) = 0
    simp
  · simp

theorem rigidMotion_conj {F : Type*} [CommRing F]
    (w z : Multiplicative (Fin 2 → F)) (k h : Matrix.specialOrthogonalGroup (Fin 2) F) :
    (⟨w, k⟩ : RigidMotionGroup F) * ⟨z, h⟩ * (⟨w, k⟩)⁻¹ =
      ⟨Multiplicative.ofAdd (k.1 *ᵥ z.toAdd + (1 - h.1) *ᵥ w.toAdd), h⟩ := by
  rw [rigidMotion_inv]
  have hkh : k * h = h * k := so2_mul_comm k h
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, toAdd_mul,
      toAdd_rigidAction, toAdd_ofAdd, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    have hmul : (k * h).1 * k⁻¹.1 = h.1 := by
      rw [hkh, ← Submonoid.coe_mul]
      exact congrArg Subtype.val (mul_inv_cancel_right h k)
    rw [show (k * h).1 * k⁻¹.1 = h.1 from hmul, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  · simp [hkh]

/-- Lemma `\ref{lem_invertible}`: for every nontrivial `h ∈ SO₂(F)` in odd characteristic,
`1 - h` is invertible. -/
theorem one_sub_isUnit_of_ne_one {F : Type*} [Field F] (hF : ringChar F ≠ 2)
    {h : Matrix.specialOrthogonalGroup (Fin 2) F} (hh : h ≠ 1) :
    IsUnit (1 - h.1) := by
  obtain ⟨a, b, hM, hab⟩ := (mem_so2_iff h.1).mp h.2
  have hdet : (1 - h.1).det = 2 * (1 - a) := by
    rw [hM]
    have hmat : (1 - !![a, -b; b, a] : Matrix (Fin 2) (Fin 2) F) =
        !![1 - a, b; -b, 1 - a] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hmat, Matrix.det_fin_two_of]
    linear_combination hab
  have hdet_ne : (1 - h.1).det ≠ 0 := by
    rw [hdet]
    intro h0
    have ha1 : a = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
      (Ring.two_ne_zero hF))).symm
    have hb0 : b = 0 := sq_eq_zero_iff.mp (by linear_combination hab - ha1 * (a + 1))
    apply hh
    apply Subtype.ext
    rw [hM, ha1, hb0]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)

theorem eq_one_of_mulVec_eq {F : Type*} [Field F] (hF : ringChar F ≠ 2)
    {h : Matrix.specialOrthogonalGroup (Fin 2) F} {x : Fin 2 → F}
    (hx : x ≠ 0) (hhx : h.1 *ᵥ x = x) : h = 1 := by
  by_contra hh
  obtain ⟨u, hu⟩ := one_sub_isUnit_of_ne_one hF hh
  have hzero : (1 - h.1) *ᵥ x = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hhx, sub_self]
  have hx0 : x = 0 := by
    calc
      x = (1 : Matrix (Fin 2) (Fin 2) F) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = ((u⁻¹ * u : (Matrix (Fin 2) (Fin 2) F)ˣ) : Matrix (Fin 2) (Fin 2) F) *ᵥ x := by
          rw [inv_mul_cancel, Units.val_one]
      _ = (u⁻¹ : (Matrix (Fin 2) (Fin 2) F)ˣ).1 *ᵥ ((1 - h.1) *ᵥ x) := by
          rw [Units.val_mul, ← hu, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  exact hx hx0

theorem injective_mulVec_of_ne_zero {F : Type*} [Field F] (hF : ringChar F ≠ 2)
    {x : Fin 2 → F} (hx : x ≠ 0) :
    Function.Injective fun h : Matrix.specialOrthogonalGroup (Fin 2) F ↦ h.1 *ᵥ x := by
  intro h₁ h₂ hEq
  dsimp only at hEq
  have hfix : (h₂⁻¹ * h₁).1 *ᵥ x = x := by
    change (h₂⁻¹.1 * h₁.1) *ᵥ x = x
    rw [← Matrix.mulVec_mulVec, hEq, Matrix.mulVec_mulVec]
    change (h₂⁻¹ * h₂).1 *ᵥ x = x
    simp
  exact (eq_of_inv_mul_eq_one (eq_one_of_mulVec_eq hF hx hfix)).symm

theorem natCard_so2Orbit {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    {x : Fin 2 → F} (hx : x ≠ 0) :
    Nat.card (Set.range fun h : Matrix.specialOrthogonalGroup (Fin 2) F ↦ h.1 *ᵥ x) =
      so2Order F := by
  rw [Nat.card_range_of_injective (injective_mulVec_of_ne_zero hF hx), natCard_so2 hF]

theorem card_so2Orbit (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Fintype (Matrix.specialOrthogonalGroup (Fin 2) F)] (hF : ringChar F ≠ 2)
    {x : Fin 2 → F} (hx : x ≠ 0) :
    (Finset.univ.image fun h : Matrix.specialOrthogonalGroup (Fin 2) F ↦ h.1 *ᵥ x).card =
      so2Order F := by
  rw [Finset.card_image_of_injective _ (injective_mulVec_of_ne_zero hF hx), Finset.card_univ,
    card_so2 F hF]

end RigidMotionBasics

/-! ### 4. Conjugacy classes, Type I/II classification, and `thm_repn_dim_H0` -/

section Classification

theorem isConj_rigidMotion_of_right_ne_one {F : Type*} [Field F] (hF : ringChar F ≠ 2)
    {g₁ g₂ : RigidMotionGroup F} (hg : g₁.right ≠ 1) :
    IsConj g₁ g₂ ↔ g₁.right = g₂.right := by
  constructor
  · intro hc
    obtain ⟨c, hc⟩ := isConj_iff.mp hc
    have hc' := congrArg SemidirectProduct.rightHom hc
    simp only [map_mul, map_inv, SemidirectProduct.rightHom_eq_right] at hc'
    rw [so2_mul_comm c.right g₁.right, mul_inv_cancel_right] at hc'
    exact hc'
  · intro hr
    have hconj_zero : ∀ z : Multiplicative (Fin 2 → F),
        IsConj (⟨1, g₁.right⟩ : RigidMotionGroup F) (⟨z, g₁.right⟩ : RigidMotionGroup F) :=
      fun z ↦ by
        obtain ⟨u, hu⟩ := one_sub_isUnit_of_ne_one hF hg
        refine isConj_iff.mpr
          ⟨(⟨Multiplicative.ofAdd ((u⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ z.toAdd),
            1⟩ : RigidMotionGroup F), ?_⟩
        rw [rigidMotion_conj]
        apply SemidirectProduct.ext
        · apply Multiplicative.toAdd.injective
          simp [← hu, Matrix.mulVec_mulVec]
        · rfl
    refine (hconj_zero g₁.left).symm.trans ?_
    have hg₂ : (⟨g₂.left, g₁.right⟩ : RigidMotionGroup F) = g₂ := by
      apply SemidirectProduct.ext <;> simp [hr]
    exact hg₂ ▸ hconj_zero g₂.left

theorem isConj_rigidMotion_inl_iff {F : Type*} [CommRing F]
    (z₁ z₂ : Multiplicative (Fin 2 → F)) :
    IsConj (SemidirectProduct.inl z₁ : RigidMotionGroup F) (SemidirectProduct.inl z₂) ↔
      ∃ k : Matrix.specialOrthogonalGroup (Fin 2) F, k.1 *ᵥ z₁.toAdd = z₂.toAdd := by
  constructor
  · intro hc
    obtain ⟨c, hc⟩ := isConj_iff.mp hc
    refine ⟨c.right, ?_⟩
    change (⟨c.left, c.right⟩ : RigidMotionGroup F) * ⟨z₁, 1⟩ * (⟨c.left, c.right⟩)⁻¹ =
      ⟨z₂, 1⟩ at hc
    rw [rigidMotion_conj] at hc
    simpa using congrArg (fun g : RigidMotionGroup F ↦ g.left.toAdd) hc
  · rintro ⟨k, hk⟩
    refine isConj_iff.mpr ⟨(⟨1, k⟩ : RigidMotionGroup F), ?_⟩
    change (⟨1, k⟩ : RigidMotionGroup F) * ⟨z₁, 1⟩ * (⟨1, k⟩)⁻¹ = ⟨z₂, 1⟩
    rw [rigidMotion_conj]
    ext <;> simp [hk]

private def orbitSetoid (F : Type*) [CommRing F] : Setoid (Fin 2 → F) where
  r x y := ∃ h : Matrix.specialOrthogonalGroup (Fin 2) F, h.1 *ᵥ x = y
  iseqv :=
    { refl := fun x ↦ ⟨1, by simp⟩
      symm := fun ⟨h, hh⟩ ↦ ⟨h⁻¹, by
        rw [← hh, Matrix.mulVec_mulVec]
        change (h⁻¹ * h).1 *ᵥ _ = _
        simp⟩
      trans := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₂ * h₁, by
        rw [← hh₂, ← hh₁, Matrix.mulVec_mulVec]
        rfl⟩ }

theorem card_conjClasses_rigidMotion {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    Nat.card (ConjClasses (RigidMotionGroup F)) = so2Order F + so2DualOrder F := by
  classical
  let H := Matrix.specialOrthogonalGroup (Fin 2) F
  let V := Fin 2 → F
  let Q := Quotient (orbitSetoid F)
  let cproj : ConjClasses (RigidMotionGroup F) → H :=
    Quotient.lift (s := IsConj.setoid (RigidMotionGroup F))
      (fun g : RigidMotionGroup F ↦ g.right) fun g₁ g₂ (hc : IsConj g₁ g₂) ↦ by
        obtain ⟨c, hc⟩ := isConj_iff.mp hc
        have hc' := congrArg SemidirectProduct.rightHom hc
        simp only [map_mul, map_inv, SemidirectProduct.rightHom_eq_right] at hc'
        rwa [so2_mul_comm c.right g₁.right, mul_inv_cancel_right] at hc'
  have hcproj_mk : ∀ g : RigidMotionGroup F, cproj (ConjClasses.mk g) = g.right := fun _ ↦ rfl
  let fwd : ConjClasses (RigidMotionGroup F) → ({h : H // h ≠ 1} ⊕ Q) := fun C ↦
    if h1 : cproj C = 1 then
      Sum.inr <| Quotient.lift (s := IsConj.setoid (RigidMotionGroup F))
        (fun g : RigidMotionGroup F ↦ if g.right = 1 then ⟦g.left.toAdd⟧ else ⟦0⟧)
        (fun g₁ g₂ (hc : IsConj g₁ g₂) ↦ by
          obtain ⟨c, hc⟩ := isConj_iff.mp hc
          by_cases hg₁ : g₁.right = 1
          · have hc' := congrArg SemidirectProduct.rightHom hc
            rw [map_mul, map_mul, map_inv, SemidirectProduct.rightHom_eq_right, hg₁, mul_one,
              mul_inv_cancel] at hc'
            have hg₂ : g₂.right = 1 := hc'.symm
            simp only [hg₁, hg₂, ↓reduceIte]
            apply Quotient.sound
            have hc_eq : (⟨c.left, c.right⟩ : RigidMotionGroup F) * ⟨g₁.left, 1⟩ *
                (⟨c.left, c.right⟩)⁻¹ = ⟨g₂.left, 1⟩ := by
              have h1' : (⟨g₁.left, 1⟩ : RigidMotionGroup F) = g₁ := by ext <;> simp [hg₁]
              have h2' : (⟨g₂.left, 1⟩ : RigidMotionGroup F) = g₂ := by ext <;> simp [hg₂]
              rw [h1', h2']
              exact hc
            rw [rigidMotion_conj] at hc_eq
            exact ⟨c.right, by
              simpa using congrArg (fun g : RigidMotionGroup F ↦ g.left.toAdd) hc_eq⟩
          · have hc' := congrArg SemidirectProduct.rightHom hc
            simp only [map_mul, map_inv, SemidirectProduct.rightHom_eq_right] at hc'
            rw [so2_mul_comm c.right g₁.right, mul_inv_cancel_right] at hc'
            simp [hg₁, show g₂.right ≠ 1 from hc' ▸ hg₁]) C
    else Sum.inl ⟨cproj C, h1⟩
  let bwd : ({h : H // h ≠ 1} ⊕ Q) → ConjClasses (RigidMotionGroup F)
    | Sum.inl ⟨h, _⟩ => ConjClasses.mk ⟨1, h⟩
    | Sum.inr q => Quotient.liftOn q
        (fun x ↦ ConjClasses.mk (SemidirectProduct.inl (Multiplicative.ofAdd x)))
        (fun x y ⟨h, hh⟩ ↦ ConjClasses.mk_eq_mk_iff_isConj.mpr
          ((isConj_rigidMotion_inl_iff _ _).mpr ⟨h, by simpa using hh⟩))
  have e : ConjClasses (RigidMotionGroup F) ≃ ({h : H // h ≠ 1} ⊕ Q) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun C ↦ by
        obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
        by_cases hg : g.right = 1
        · dsimp only [fwd]
          rw [dite_eq_left_iff.mpr fun h1 ↦ False.elim (h1 (hcproj_mk g ▸ hg))]
          dsimp only [bwd]
          conv_lhs => rw [← ConjClasses.quotient_mk_eq_mk, Quotient.lift_mk]
          rw [ite_eq_left_iff.mpr fun h2 ↦ False.elim (h2 hg), Quotient.liftOn_mk, ofAdd_toAdd]
          congr 1
          apply SemidirectProduct.ext <;> simp [hg]
        · dsimp only [fwd]
          split_ifs with h1
          · exact False.elim (hg ((hcproj_mk g).symm.trans h1))
          · dsimp only [bwd]
            exact ConjClasses.mk_eq_mk_iff_isConj.mpr
              ((isConj_rigidMotion_of_right_ne_one hF
                (show (⟨1, g.right⟩ : RigidMotionGroup F).right ≠ 1 from hg)).mpr rfl)
      right_inv := by
        rintro (⟨h, hh⟩ | q)
        · dsimp only [bwd, fwd]
          split_ifs with h1
          · exact False.elim (hh ((hcproj_mk ⟨1, h⟩).symm.trans h1))
          · simp [hcproj_mk]
        · obtain ⟨x, rfl⟩ := Quotient.exists_rep q
          dsimp only [bwd]
          rw [Quotient.liftOn_mk]
          dsimp only [fwd]
          rw [dite_eq_left_iff.mpr fun h1 ↦ False.elim (h1 (by simp [hcproj_mk]))]
          conv_lhs => rw [← ConjClasses.quotient_mk_eq_mk, Quotient.lift_mk]
          rw [ite_eq_left_iff.mpr fun h2 ↦ False.elim (h2 (by simp))]
          simp }
  have hcard_Q : Nat.card Q = so2DualOrder F + 1 := by
    let f : V → Q := Quotient.mk (orbitSetoid F)
    let q0 : Q := f 0
    have hfib : Fintype.card V = ∑ q : Q, (Finset.univ.filter fun x : V ↦ f x = q).card := by
      simpa using Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    have h0_card : (Finset.univ.filter fun x : V ↦ f x = q0).card = 1 := by
      have heq : (Finset.univ.filter fun x : V ↦ f x = q0) = {0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f, q0]
        refine ⟨fun hx ↦ ?_, fun hx ↦ Quotient.sound ⟨1, by simp [hx]⟩⟩
        obtain ⟨h, hh⟩ := Quotient.exact hx
        have h' : h⁻¹.1 *ᵥ (0 : V) = h⁻¹.1 *ᵥ (h.1 *ᵥ x) := by rw [hh]
        rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec] at h'
        change 0 = (h⁻¹ * h).1 *ᵥ x at h'
        simpa using h'.symm
      rw [heq, Finset.card_singleton]
    have hne_card : ∀ q ∈ Finset.univ.erase q0,
        (Finset.univ.filter fun x : V ↦ f x = q).card = so2Order F := by
      intro q hq
      obtain ⟨x, hx_eq⟩ := Quotient.exists_rep q
      have hx0 : x ≠ 0 := fun hx ↦ (Finset.mem_erase.mp hq).1 (by rw [← hx_eq, hx])
      have heq : (Finset.univ.filter fun y : V ↦ f y = q) =
          Finset.univ.image (fun h : H ↦ h.1 *ᵥ x) := by
        rw [← hx_eq]
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
        constructor
        · intro hy
          obtain ⟨h, hh⟩ := Quotient.exact hy
          refine ⟨h⁻¹, ?_⟩
          rw [← hh, Matrix.mulVec_mulVec]
          change (h⁻¹ * h).1 *ᵥ y = y
          simp
        · rintro ⟨h, rfl⟩
          exact Quotient.sound
            ⟨h⁻¹, by rw [Matrix.mulVec_mulVec]; change (h⁻¹ * h).1 *ᵥ x = x; simp⟩
      rw [heq, card_so2Orbit F hF hx0]
    have hsplit : ∑ q : Q, (Finset.univ.filter fun x : V ↦ f x = q).card =
        1 + (Fintype.card Q - 1) * so2Order F := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q0), h0_card,
        Finset.sum_congr rfl hne_card, Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [Fintype.card_fun, Fintype.card_fin, hsplit] at hfib
    have hmul := so2Order_mul_so2DualOrder hF
    have hQpos : 0 < so2Order F := by have := four_le_so2Order hF; omega
    have h1le : 1 ≤ Fintype.card F ^ 2 :=
      Nat.one_le_pow 2 (Fintype.card F) (by have := three_le_card_of_char_ne_two hF; omega)
    have hq_mul : (Fintype.card Q - 1) * so2Order F = so2DualOrder F * so2Order F := by
      rw [mul_comm (so2DualOrder F), hmul]
      omega
    have hq_sub : Fintype.card Q - 1 = so2DualOrder F :=
      Nat.eq_of_mul_eq_mul_right hQpos hq_mul
    have hQ_pos : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q0⟩
    rw [Nat.card_eq_fintype_card]
    omega
  have hcard_H1 : Nat.card {h : H // h ≠ 1} = so2Order F - 1 := by
    have h1 : Fintype.card {h : H // h = 1} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨1, rfl⟩, fun ⟨_, hh⟩ ↦ Subtype.ext hh⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (α := H) (fun h ↦ h = 1), h1,
      card_so2 F hF]
  have h4 := four_le_so2Order hF
  rw [Nat.card_congr e, Nat.card_sum, hcard_H1, hcard_Q]
  omega

private noncomputable def so2IndexEquiv {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) :
    Fin (so2Order F) ≃ Matrix.specialOrthogonalGroup (Fin 2) F :=
  let _ := Classical.decEq F
  have hsurj : Function.Surjective (fun j : Fin (so2Order F) ↦ γ ^ (j : ℕ)) := fun h ↦
    let ⟨j, hj, hjeq⟩ := hγ h
    ⟨⟨j, hj⟩, hjeq⟩
  have hcard : Fintype.card (Fin (so2Order F)) =
      Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) F) := by
    rw [Fintype.card_fin, card_so2 F hF]
  Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩)

private lemma so2_pow_order {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    (γ : Matrix.specialOrthogonalGroup (Fin 2) F) : γ ^ so2Order F = 1 := by
  rw [← natCard_so2 hF]
  exact pow_card_eq_one'

/-- The `r`-th linear character (`0 ≤ r < Q`) of `RigidMotionGroup F` sending `(z, γ^j)` to
`exp (2 * π * I * r * j / Q)`. -/
noncomputable def typeILinearChar (F : Type*) [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) (r : Fin (so2Order F)) :
    RigidMotionGroup F →* ℂˣ :=
  let e := so2IndexEquiv hF γ hγ
  have hQne : (so2Order F : ℂ) ≠ 0 := by
    have := four_le_so2Order hF
    exact_mod_cast (by omega : so2Order F ≠ 0)
  have hpow_exp : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (so2Order F : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * ((e.symm (γ ^ j) : ℕ) : ℂ) /
          (so2Order F : ℂ)) := by
    intro j
    have hdiv : j % so2Order F < so2Order F :=
      Nat.mod_lt j (by have := four_le_so2Order hF; omega)
    have hpow_mod : γ ^ j = γ ^ (j % so2Order F) := by
      conv_lhs => rw [← Nat.div_add_mod j (so2Order F)]
      rw [pow_add, pow_mul, so2_pow_order hF γ, one_pow, one_mul]
    have he_eq : e.symm (γ ^ j) = ⟨j % so2Order F, hdiv⟩ :=
      e.injective (by rw [e.apply_symm_apply]; exact hpow_mod)
    rw [he_eq]
    have hq_eq : (j : ℂ) = ((j / so2Order F : ℕ) : ℂ) * (so2Order F : ℂ) +
        ((j % so2Order F : ℕ) : ℂ) := by
      exact_mod_cast (Nat.div_add_mod j (so2Order F)).symm.trans (by ring)
    have hexp_eq :
        2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (so2Order F : ℂ) =
          2 * Real.pi * Complex.I * (r : ℂ) * ((j % so2Order F : ℕ) : ℂ) / (so2Order F : ℂ) +
            ((r : ℕ) * (j / so2Order F) : ℕ) * (2 * Real.pi * Complex.I) := by
      rw [hq_eq]
      field_simp [hQne]
      push_cast
      ring
    rw [hexp_eq, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  { toFun := fun g ↦
      let j : ℕ := e.symm g.right
      { val := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (so2Order F : ℂ))
        inv := Complex.exp (-(2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (so2Order F : ℂ)))
        val_inv := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        inv_val := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero] }
    map_one' := by
      apply Units.ext
      have he1 : e.symm 1 = ⟨0, by have := four_le_so2Order hF; omega⟩ :=
        e.injective (by rw [e.apply_symm_apply]; exact (pow_zero γ).symm)
      change Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * ((e.symm 1 : ℕ) : ℂ) /
        (so2Order F : ℂ)) = 1
      rw [he1]
      simp
    map_mul' := fun g₁ g₂ ↦ by
      apply Units.ext
      let j₁ : ℕ := e.symm g₁.right
      let j₂ : ℕ := e.symm g₂.right
      have h1 : γ ^ j₁ = g₁.right := e.apply_symm_apply g₁.right
      have h2 : γ ^ j₂ = g₂.right := e.apply_symm_apply g₂.right
      have hmul : g₁.right * g₂.right = γ ^ (j₁ + j₂) := by
        rw [pow_add, h1, h2]
      change Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) *
          ((e.symm (g₁.right * g₂.right) : ℕ) : ℂ) / (so2Order F : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j₁ : ℂ) / (so2Order F : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j₂ : ℂ) / (so2Order F : ℂ))
      rw [hmul, ← hpow_exp (j₁ + j₂), ← Complex.exp_add]
      congr 1
      push_cast
      ring }

theorem typeILinearChar_apply {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) (r : Fin (so2Order F))
    (z : Multiplicative (Fin 2 → F)) (j : ℕ) :
    (typeILinearChar F hF γ hγ r ⟨z, γ ^ j⟩ : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (so2Order F : ℂ)) := by
  let e := so2IndexEquiv hF γ hγ
  have hpow : typeILinearChar F hF γ hγ r ⟨z, γ ^ j⟩ =
      (typeILinearChar F hF γ hγ r ⟨1, γ⟩) ^ j := by
    induction j with
    | zero =>
      rw [pow_zero, pow_zero]
      apply Units.ext
      have he1 : e.symm 1 = ⟨0, by have := four_le_so2Order hF; omega⟩ :=
        e.injective (by rw [e.apply_symm_apply]; exact (pow_zero γ).symm)
      change Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * ((e.symm 1 : ℕ) : ℂ) /
        (so2Order F : ℂ)) = 1
      rw [he1]
      simp
    | succ k ih =>
      have hsplit : (⟨z, γ ^ (k + 1)⟩ : RigidMotionGroup F) = ⟨z, γ ^ k⟩ * ⟨1, γ⟩ := by
        apply SemidirectProduct.ext
        · rw [SemidirectProduct.mul_left]
          dsimp only
          rw [map_one, mul_one]
        · rw [SemidirectProduct.mul_right]
          dsimp only
          rw [pow_succ]
      rw [hsplit, map_mul, ih, pow_succ]
  rw [hpow, Units.val_pow_eq_pow_val]
  have h1 : (typeILinearChar F hF γ hγ r ⟨1, γ⟩ : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (so2Order F : ℂ)) := by
    have he1 : e.symm γ = ⟨1, by have := four_le_so2Order hF; omega⟩ :=
      e.injective (by rw [e.apply_symm_apply]; exact (pow_one γ).symm)
    change Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * ((e.symm γ : ℕ) : ℂ) /
      (so2Order F : ℂ)) = _
    rw [he1]
    simp
  rw [h1, ← Complex.exp_nat_mul]
  congr 1
  ring

@[simp]
theorem typeILinearChar_inl {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) (r : Fin (so2Order F))
    (z : Multiplicative (Fin 2 → F)) :
    typeILinearChar F hF γ hγ r (SemidirectProduct.inl z) = 1 := by
  apply Units.ext
  simpa using typeILinearChar_apply hF γ hγ r z 0

/-- The `r`-th explicit Type I degree-1 complex representation of `RigidMotionGroup F`. -/
noncomputable def typeIRep (F : Type*) [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) (r : Fin (so2Order F)) :
    Representation ℂ (RigidMotionGroup F) ℂ :=
  Representation.ofLinearCharacter (typeILinearChar F hF γ hγ r)

theorem typeIRep_def (F : Type*) [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) (r : Fin (so2Order F)) :
    typeIRep F hF γ hγ r = Representation.ofLinearCharacter (typeILinearChar F hF γ hγ r) := by
  rfl

@[simp, grind =]
theorem typeIRep_apply {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) (r : Fin (so2Order F))
    (g : RigidMotionGroup F) (x : ℂ) :
    typeIRep F hF γ hγ r g x = (typeILinearChar F hF γ hγ r g : ℂ) * x := by
  rw [typeIRep_def, Representation.ofLinearCharacter_apply]

theorem isTypeI_typeIRep {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) (r : Fin (so2Order F)) :
    IsTypeI (typeIRep F hF γ hγ r) := by
  rw [isTypeI_iff_inl_eq_one]
  intro z
  ext
  simp

theorem isIrreducible_typeIRep {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) (r : Fin (so2Order F)) :
    (typeIRep F hF γ hγ r).IsIrreducible := by
  rw [typeIRep_def]
  exact Representation.isIrreducible_ofLinearCharacter _

theorem pairwise_isEmpty_equiv_typeIRep {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) :
    Pairwise fun r s : Fin (so2Order F) ↦
      IsEmpty ((typeIRep F hF γ hγ r).Equiv (typeIRep F hF γ hγ s)) := by
  intro r s hrs
  refine ⟨fun e ↦ hrs ?_⟩
  have hchar := congrFun (Representation.char_iso e) (⟨1, γ ^ 1⟩ : RigidMotionGroup F)
  rw [typeIRep_def, typeIRep_def, Representation.char_ofLinearCharacter,
    Representation.char_ofLinearCharacter, typeILinearChar_apply, typeILinearChar_apply,
    Nat.cast_one, mul_one, mul_one, Complex.exp_eq_exp_iff_exists_int] at hchar
  obtain ⟨m, hm⟩ := hchar
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hQne : (so2Order F : ℂ) ≠ 0 := by
    have := four_le_so2Order hF
    exact_mod_cast (by omega : so2Order F ≠ 0)
  have hsub : ((r : ℂ) - (s : ℂ)) / (so2Order F : ℂ) = m := by
    apply mul_left_cancel₀ hpi
    linear_combination hm
  have hsub_int : (r : ℤ) - (s : ℤ) = m * (so2Order F : ℤ) := by
    have hmul : (r : ℂ) - (s : ℂ) = (m : ℂ) * (so2Order F : ℂ) := by
      calc
        (r : ℂ) - (s : ℂ) = (((r : ℂ) - (s : ℂ)) / (so2Order F : ℂ)) * (so2Order F : ℂ) := by
          field_simp [hQne]
        _ = (m : ℂ) * (so2Order F : ℂ) := by rw [hsub]
    exact_mod_cast hmul
  have hm0 : m = 0 := by
    have hr : (r : ℤ) < (so2Order F : ℤ) := Int.ofNat_lt.mpr r.isLt
    have hs : (s : ℤ) < (so2Order F : ℤ) := Int.ofNat_lt.mpr s.isLt
    nlinarith
  rw [hm0, zero_mul] at hsub_int
  exact Fin.ext (by omega)

theorem exists_equiv_typeIRep_of_isTypeI {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ (RigidMotionGroup F) V) [σ.IsIrreducible]
    (hI : IsTypeI σ) :
    ∃ r : Fin (so2Order F), Nonempty (σ.Equiv (typeIRep F hF γ hγ r)) := by
  let σH := descendRep σ
  have hσ_eq : σ = σH.comp SemidirectProduct.rightHom :=
    (comp_rightHom_descendRep_of_isTypeI hI).symm
  have hσH_irr : σH.IsIrreducible := by
    rwa [← isIrreducible_comp_rightHom_iff (φ := rigidAction F), ← hσ_eq]
  have : σH.IsIrreducible := hσH_irr
  have : Nontrivial V := hσH_irr.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hsmul : ∀ h, ∃ c : ℂ, ∀ v : V, σH h v = c • v := fun h ↦
    hσH_irr.exists_forall_apply_eq_smul (σH h) fun k v ↦ by
      have hcomm : σH h * σH k = σH k * σH h := by rw [← map_mul, ← map_mul, so2_mul_comm]
      simpa [mul_apply_eq_comp] using congrArg (fun f : Module.End ℂ V ↦ f v) hcomm
  let c : Matrix.specialOrthogonalGroup (Fin 2) F → ℂ := fun h ↦ (hsmul h).choose
  have hc : ∀ h (v : V), σH h v = c h • v := fun h ↦ (hsmul h).choose_spec
  have hc1 : c 1 = 1 := by
    apply smul_left_injective ℂ hv₀
    simpa using (hc 1 v₀).symm
  have hcmul : ∀ h₁ h₂, c (h₁ * h₂) = c h₁ * c h₂ := fun h₁ h₂ ↦ by
    apply smul_left_injective ℂ hv₀
    calc
      c (h₁ * h₂) • v₀ = σH (h₁ * h₂) v₀ := (hc (h₁ * h₂) v₀).symm
      _ = σH h₁ (σH h₂ v₀) := by simp
      _ = (c h₁ * c h₂) • v₀ := by rw [hc h₂ v₀, map_smul, hc h₁ v₀, smul_smul, mul_comm]
  let χ : Matrix.specialOrthogonalGroup (Fin 2) F →* ℂˣ :=
    { toFun := fun h ↦ ⟨c h, c h⁻¹, by rw [← hcmul, mul_inv_cancel, hc1],
        by rw [← hcmul, inv_mul_cancel, hc1]⟩
      map_one' := Units.ext hc1
      map_mul' := fun h₁ h₂ ↦ Units.ext (hcmul h₁ h₂) }
  obtain ⟨eH⟩ := (hσH_irr.nonempty_equiv_ofLinearCharacter_iff χ).mpr fun h ↦
    LinearMap.ext fun v ↦ by simpa [χ] using hc h v
  have hχ_pow : (χ γ : ℂ) ^ so2Order F = 1 := by
    have h1 : χ γ ^ so2Order F = 1 := by rw [← map_pow, so2_pow_order hF γ, map_one]
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
  have hQ_pos : 0 < so2Order F := by have := four_le_so2Order hF; omega
  have hnorm : ‖(χ γ : ℂ)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hQ_pos.ne').mp
      (by rw [← norm_pow, hχ_pow, norm_one])
  obtain ⟨t, ht⟩ := Circle.exp_surjective ⟨(χ γ : ℂ), mem_sphere_zero_iff_norm.2 hnorm⟩
  have ht_val : Complex.exp (t * Complex.I) = (χ γ : ℂ) := by
    simpa [Circle.coe_exp] using congrArg Subtype.val ht
  have hQt : Complex.exp (((so2Order F : ℝ) * t) * Complex.I) = 1 := by
    calc
      Complex.exp (((so2Order F : ℝ) * t) * Complex.I)
          = Complex.exp ((so2Order F : ℕ) * (t * Complex.I)) := by push_cast; ring_nf
      _ = (Complex.exp (t * Complex.I)) ^ so2Order F := Complex.exp_nat_mul _ _
      _ = 1 := by rw [ht_val, hχ_pow]
  rw [Complex.exp_eq_one_iff] at hQt
  obtain ⟨m, hm⟩ := hQt
  let rNat : ℕ := (m % (so2Order F : ℤ)).toNat
  have hrLt : rNat < so2Order F := by
    have := Int.emod_lt_of_pos m (by exact_mod_cast hQ_pos : (0 : ℤ) < so2Order F)
    have := Int.emod_nonneg m (by exact_mod_cast hQ_pos.ne' : (so2Order F : ℤ) ≠ 0)
    omega
  let r : Fin (so2Order F) := ⟨rNat, hrLt⟩
  have hQne_c : (so2Order F : ℂ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
  have hχγ_eq : (χ γ : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (so2Order F : ℂ)) := by
    have hdiv := (Int.mul_ediv_add_emod m (so2Order F : ℤ)).symm
    have hmod_nn : 0 ≤ m % (so2Order F : ℤ) :=
      Int.emod_nonneg m (by exact_mod_cast hQ_pos.ne')
    have hk : (m : ℂ) = ((m / (so2Order F : ℤ) : ℤ) : ℂ) * (so2Order F : ℂ) + (rNat : ℂ) := by
      have : m = (m / (so2Order F : ℤ)) * (so2Order F : ℤ) + (rNat : ℤ) := by
        linarith [Int.toNat_of_nonneg hmod_nn, mul_comm (so2Order F : ℤ) (m / (so2Order F : ℤ))]
      exact_mod_cast this
    have ht_eq : (t : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * (r : ℂ) / (so2Order F : ℂ) +
          ((m / (so2Order F : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hm' : ((so2Order F : ℂ) * (t : ℂ)) * Complex.I =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        simpa [mul_assoc] using hm
      calc
        (t : ℂ) * Complex.I = (((so2Order F : ℂ) * (t : ℂ)) * Complex.I) / (so2Order F : ℂ) := by
          field_simp [hQne_c]
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) / (so2Order F : ℂ) := by rw [hm']
        _ = _ := by rw [hk]; field_simp [hQne_c]; simp [r]; ring
    rw [← ht_val, ht_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hχ_eq : χ.comp SemidirectProduct.rightHom = typeILinearChar F hF γ hγ r := by
    ext g
    obtain ⟨j, _, hj⟩ := hγ g.right
    have hg_eq : g = ⟨g.left, γ ^ j⟩ := by ext <;> simp [hj]
    rw [hg_eq, MonoidHom.comp_apply, SemidirectProduct.rightHom_eq_right]
    simp only [map_pow, Units.val_pow_eq_pow_val, typeILinearChar_apply, hχγ_eq,
      ← Complex.exp_nat_mul]
    congr 1
    ring
  refine ⟨r, ⟨?_⟩⟩
  rw [hσ_eq, typeIRep_def, ← hχ_eq, ← Representation.ofLinearCharacter_comp]
  exact (equivCompRightHomEquiv σH (Representation.ofLinearCharacter χ)).symm eH

private lemma finrank_le_card_of_isIrreducible {N H V : Type*} [CommGroup N] [Finite N]
    [Group H] [Finite H] {φ : H →* MulAut N} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (σ : Representation ℂ (N ⋊[φ] H) V) [hσ : σ.IsIrreducible] :
    Module.finrank ℂ V ≤ Nat.card H := by
  classical
  let _ : Fintype N := Fintype.ofFinite N
  let _ : Fintype H := Fintype.ofFinite H
  have : Nontrivial V := hσ.nontrivial
  have hcommon : ∀ s : Finset N, ∃ μ : N → ℂ,
      (⨅ z ∈ s, Module.End.eigenspace (σ (SemidirectProduct.inl z)) (μ z)) ≠ ⊥ := by
    intro s
    induction s using Finset.induction with
    | empty => refine ⟨0, by simp [top_ne_bot]⟩
    | @insert a s ha ih =>
      obtain ⟨μ, hWne⟩ := ih
      let W : Submodule ℂ V := ⨅ z ∈ s, Module.End.eigenspace (σ (SemidirectProduct.inl z)) (μ z)
      have hW_mem : ∀ z ∈ s, ∀ w ∈ W, σ (SemidirectProduct.inl z) w = μ z • w := by
        intro z hz w hw
        simp only [W, Submodule.mem_iInf] at hw
        exact Module.End.mem_eigenspace_iff.mp (hw z hz)
      let T : Module.End ℂ V := σ (SemidirectProduct.inl a)
      have hTW : ∀ w ∈ W, T w ∈ W := fun w hw ↦ by
        simp only [W, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
        intro z hz
        have hcomm : σ (SemidirectProduct.inl z) * T = T * σ (SemidirectProduct.inl z) := by
          simp only [T, ← map_mul, mul_comm z a]
        have hcomm_w := congrArg (fun f : Module.End ℂ V ↦ f w) hcomm
        simp only [mul_apply_eq_comp] at hcomm_w
        rw [hcomm_w, hW_mem z hz w hw, map_smul]
      have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWne
      obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (T.restrict hTW)
      obtain ⟨vW, hvW_mem, hvW_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlam
      have hv_ne : (vW : V) ≠ 0 := by simpa using hvW_ne
      have hv_eig : T (vW : V) = lam • (vW : V) := by
        simpa using congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hvW_mem)
      refine ⟨Function.update μ a lam, (Submodule.ne_bot_iff _).mpr ⟨(vW : V), ?_, hv_ne⟩⟩
      simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzs
      · simpa using hv_eig
      · have hne : z ≠ a := fun h ↦ ha (h ▸ hzs)
        simp only [Function.update_of_ne hne]
        exact hW_mem z hzs (vW : V) vW.2
  obtain ⟨μ, hWne⟩ := hcommon Finset.univ
  obtain ⟨v, hvW, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  have hv_eig : ∀ z : N, σ (SemidirectProduct.inl z) v = μ z • v := fun z ↦ by
    simp only [Submodule.mem_iInf] at hvW
    exact Module.End.mem_eigenspace_iff.mp (hvW z (Finset.mem_univ z))
  let U : Submodule ℂ V := Submodule.span ℂ (Set.range fun h : H ↦ σ (SemidirectProduct.inr h) v)
  let Urep : Subrepresentation σ :=
    { toSubmodule := U
      apply_mem_toSubmodule := fun g w hw ↦ by
        induction hw using Submodule.span_induction with
        | mem _ hx =>
          obtain ⟨h, rfl⟩ := hx
          have hg_eq : g * SemidirectProduct.inr h =
              SemidirectProduct.inr (g.right * h) *
                SemidirectProduct.inl ((φ (g.right * h))⁻¹ g.left) := by ext <;> simp
          change σ g (σ (SemidirectProduct.inr h) v) ∈ U
          rw [← mul_apply_eq_comp, ← map_mul, hg_eq, map_mul, mul_apply_eq_comp, hv_eig, map_smul]
          exact U.smul_mem _ (Submodule.subset_span ⟨g.right * h, rfl⟩)
        | zero => simp
        | add _ _ _ _ ha hb => rw [map_add]; exact U.add_mem ha hb
        | smul c _ _ ha => rw [map_smul]; exact U.smul_mem c ha }
  have hU_ne_bot : Urep ≠ ⊥ := fun hbot ↦ hv_ne <| by
    have hvU : v ∈ Urep.toSubmodule := Submodule.subset_span ⟨1, by simp⟩
    rwa [hbot] at hvU
  have htop : U = ⊤ := congrArg Subrepresentation.toSubmodule
    ((IsSimpleOrder.eq_bot_or_eq_top Urep).resolve_left hU_ne_bot)
  calc
    Module.finrank ℂ V = Module.finrank ℂ U := by rw [htop, finrank_top]
    _ ≤ (Set.range fun h : H ↦ σ (SemidirectProduct.inr h) v).toFinset.card :=
      finrank_span_le_card _
    _ ≤ Fintype.card H := by rw [Set.toFinset_range]; exact Finset.card_image_le.trans le_rfl
    _ = Nat.card H := Nat.card_eq_fintype_card.symm

theorem rigidMotion_finrank_eq_one_of_isTypeI {F : Type*} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (RigidMotionGroup F) V) [σ.IsIrreducible] (hI : IsTypeI σ) :
    Module.finrank ℂ V = 1 := by
  let _ := Fintype.ofFinite F
  let G := RigidMotionGroup F
  have hG_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hG_ne
  let ρ := TauCeti.irreducibleRepresentation ℂ (G := G)
  obtain ⟨i, ⟨e⟩⟩ := TauCeti.ClassFunction.exists_nonempty_equiv ρ
    (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ) (Nat.card_fin _) σ
  obtain ⟨γ, hγ⟩ := exists_generator_so2 hF
  obtain ⟨r, ⟨er⟩⟩ :=
    exists_equiv_typeIRep_of_isTypeI hF γ hγ (ρ i) ((isTypeI_iff_of_equiv e).mp hI)
  simpa using e.toLinearEquiv.finrank_eq.trans er.toLinearEquiv.finrank_eq

theorem rigidMotion_repn_classification {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    let d := TauCeti.characterDegree ℂ (G := RigidMotionGroup F)
    let ρ := TauCeti.irreducibleRepresentation ℂ (G := RigidMotionGroup F)
    (let _ := Classical.propDecidable;
      (Finset.univ.filter fun i ↦ IsTypeI (ρ i) ∧ d i = 1).card = so2Order F) ∧
    (∀ i, IsTypeI (ρ i) → d i = 1) ∧
    (let _ := Classical.propDecidable;
      (Finset.univ.filter fun i ↦ IsTypeII (ρ i) ∧ d i = so2Order F).card = so2DualOrder F) ∧
    (∀ i, IsTypeII (ρ i) → d i = so2Order F) := by
  classical
  let G := RigidMotionGroup F
  let d := TauCeti.characterDegree ℂ (G := G)
  let ρ := TauCeti.irreducibleRepresentation ℂ (G := G)
  obtain ⟨γ, hγ⟩ := exists_generator_so2 hF
  have hd_le : ∀ i, d i ≤ so2Order F := fun i ↦ by
    have hle := finrank_le_card_of_isIrreducible (ρ i)
    rwa [Module.finrank_fin_fun, natCard_so2 hF] at hle
  have hd_I : ∀ i, IsTypeI (ρ i) → d i = 1 := fun i hi ↦ by
    simpa [d] using rigidMotion_finrank_eq_one_of_isTypeI hF (ρ i) hi
  let idx : Fin (so2Order F) → Fin (Nat.card (ConjClasses G)) := fun r ↦
    have := isIrreducible_typeIRep hF γ hγ r
    (TauCeti.ClassFunction.exists_nonempty_equiv ρ
      (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ)
      (Nat.card_fin _) (typeIRep F hF γ hγ r)).choose
  have hidx_eq : ∀ r : Fin (so2Order F),
      Nonempty ((typeIRep F hF γ hγ r).Equiv (ρ (idx r))) := fun r ↦
    have := isIrreducible_typeIRep hF γ hγ r
    (TauCeti.ClassFunction.exists_nonempty_equiv ρ
      (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ)
      (Nat.card_fin _) (typeIRep F hF γ hγ r)).choose_spec
  have hinj_I : Function.Injective idx := by
    intro r s hrs
    by_contra hne
    obtain ⟨er⟩ := hidx_eq r
    obtain ⟨es⟩ := hidx_eq s
    exact (pairwise_isEmpty_equiv_typeIRep hF γ hγ hne).false (er.trans (hrs ▸ es.symm))
  let S₁ : Finset (Fin (Nat.card (ConjClasses G))) := Finset.univ.filter fun i ↦ IsTypeI (ρ i)
  let S₂ : Finset (Fin (Nat.card (ConjClasses G))) := Finset.univ.filter fun i ↦ IsTypeII (ρ i)
  have hS₁_eq : S₁ = Finset.univ.image idx := by
    ext i
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      obtain ⟨r, ⟨er⟩⟩ := exists_equiv_typeIRep_of_isTypeI hF γ hγ (ρ i) hi
      refine ⟨r, ?_⟩
      by_contra hne
      obtain ⟨er'⟩ := hidx_eq r
      exact (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ hne).false
        (er.trans er').symm
    · rintro ⟨r, rfl⟩
      obtain ⟨er⟩ := hidx_eq r
      exact (isTypeI_iff_of_equiv er).mp (isTypeI_typeIRep hF γ hγ r)
  have hS₁_card : S₁.card = so2Order F := by
    rw [hS₁_eq, Finset.card_image_of_injective _ hinj_I, Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
    (isTypeII_iff_not_isTypeI.mp (Finset.mem_filter.mp hi₂).2) (Finset.mem_filter.mp hi₁).2
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext i
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact isTypeI_or_isTypeII (ρ i)
  have hS₂_card : S₂.card = so2DualOrder F := by
    have hpart : S₁.card + S₂.card = Nat.card (ConjClasses G) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hcc : Nat.card (ConjClasses G) = so2Order F + so2DualOrder F :=
      card_conjClasses_rigidMotion hF
    rw [hS₁_card] at hpart
    omega
  have hsum_split : ∑ i ∈ S₁, d i ^ 2 + ∑ i ∈ S₂, d i ^ 2 =
      Fintype.card F ^ 2 * so2Order F := by
    rw [← Finset.sum_union hdisj, hunion]
    have hsum := (TauCeti.sum_characterDegree_sq_eq_card (k := ℂ) (G := G)).trans
      (natCard_rigidMotion hF)
    simpa [d] using hsum
  have hsum_S₁ : ∑ i ∈ S₁, d i ^ 2 = so2Order F := by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [hd_I i (Finset.mem_filter.mp hi).2, one_pow],
      Finset.sum_const, smul_eq_mul, hS₁_card, mul_one]
  have hsum_S₂ : ∑ i ∈ S₂, d i ^ 2 = ∑ _ ∈ S₂, so2Order F ^ 2 := by
    have hmul := so2Order_mul_so2DualOrder hF
    have h1le : 1 ≤ Fintype.card F ^ 2 :=
      Nat.one_le_pow 2 (Fintype.card F) (by have := three_le_card_of_char_ne_two hF; omega)
    rw [hsum_S₁] at hsum_split
    have hS₂_val : ∑ i ∈ S₂, d i ^ 2 = (Fintype.card F ^ 2 - 1) * so2Order F := by
      zify [h1le] at hsum_split ⊢; linarith
    rw [hS₂_val, ← hmul, Finset.sum_const, smul_eq_mul, hS₂_card]
    ring
  have hd_II : ∀ i, IsTypeII (ρ i) → d i = so2Order F := fun i hi ↦ by
    have heq := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ Nat.pow_le_pow_left (hd_le j) 2)).mp
      hsum_S₂ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) heq
  refine ⟨?_, hd_I, ?_, hd_II⟩
  · rw [← hS₁_card]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hd_I i h⟩⟩
  · rw [← hS₂_card]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hd_II i h⟩⟩

theorem rigidMotion_finrank_eq_of_isTypeII {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (RigidMotionGroup F) V) [σ.IsIrreducible] (hII : IsTypeII σ) :
    Module.finrank ℂ V = so2Order F := by
  let G := RigidMotionGroup F
  have hG_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hG_ne
  let ρ := TauCeti.irreducibleRepresentation ℂ (G := G)
  obtain ⟨i, ⟨e⟩⟩ := TauCeti.ClassFunction.exists_nonempty_equiv ρ
    (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ) (Nat.card_fin _) σ
  have hd := (rigidMotion_repn_classification hF).2.2.2 i ((isTypeII_iff_of_equiv e).mp hII)
  have hfin : Module.finrank ℂ (Fin (TauCeti.characterDegree ℂ (G := G) i) → ℂ) =
      TauCeti.characterDegree ℂ (G := G) i := Module.finrank_fin_fun ℂ
  exact (e.toLinearEquiv.finrank_eq.trans hfin).trans hd

theorem rigidMotion_isQuasirandomOn {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    IsQuasirandomOn (rigidAction F) (so2Order F : ℝ) := by
  have hpos : (0 : ℝ) < (so2Order F : ℝ) := by
    have := four_le_so2Order hF
    exact_mod_cast (by omega : 0 < so2Order F)
  refine isQuasirandomOn_iff_irreducible.mpr ⟨hpos, fun V _ _ _ σ _ hII ↦ ?_⟩
  rw [rigidMotion_finrank_eq_of_isTypeII hF σ hII]

end Classification

/-! ### 5. Area-preserving affine group `G₁ = F² ⋊ SL₂(F)` (`Remark \ref{rm2}`) -/

section SL2Affine

/-- The natural action of `SL(2, F)` by matrix-vector multiplication on
`Multiplicative (Fin 2 → F)`. -/
def sl2Action (F : Type*) [CommRing F] :
    SL(2, F) →* MulAut (Multiplicative (Fin 2 → F)) where
  toFun h :=
    { toFun := fun z ↦ Multiplicative.ofAdd (h.1 *ᵥ z.toAdd)
      invFun := fun z ↦ Multiplicative.ofAdd (h⁻¹.1 *ᵥ z.toAdd)
      left_inv := fun z ↦ by
        dsimp only
        rw [toAdd_ofAdd, Matrix.mulVec_mulVec]
        change Multiplicative.ofAdd ((h⁻¹ * h).1 *ᵥ z.toAdd) = z
        simp
      right_inv := fun z ↦ by
        dsimp only
        rw [toAdd_ofAdd, Matrix.mulVec_mulVec]
        change Multiplicative.ofAdd ((h * h⁻¹).1 *ᵥ z.toAdd) = z
        simp
      map_mul' := fun z₁ z₂ ↦ by simp [Matrix.mulVec_add] }
  map_one' := MulEquiv.ext fun z ↦ by simp
  map_mul' h₁ h₂ := MulEquiv.ext fun z ↦ by simp [Matrix.mulVec_mulVec]

@[simp, grind =]
theorem sl2Action_apply {F : Type*} [CommRing F] (h : SL(2, F))
    (z : Multiplicative (Fin 2 → F)) :
    sl2Action F h z = Multiplicative.ofAdd (h.1 *ᵥ z.toAdd) := by
  rfl

theorem toAdd_sl2Action {F : Type*} [CommRing F] (h : SL(2, F))
    (z : Multiplicative (Fin 2 → F)) :
    (sl2Action F h z).toAdd = h.1 *ᵥ z.toAdd := by
  rfl

/-- Inclusion homomorphism `SO₂(F) →* SL(2, F)`. -/
def so2ToSL2 (F : Type*) [CommRing F] : Matrix.specialOrthogonalGroup (Fin 2) F →* SL(2, F) where
  toFun h := ⟨h.1, (Matrix.mem_specialOrthogonalGroup_iff.mp h.2).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem coe_so2ToSL2 {F : Type*} [CommRing F] (h : Matrix.specialOrthogonalGroup (Fin 2) F) :
    (so2ToSL2 F h : Matrix (Fin 2) (Fin 2) F) = h.1 := by
  rfl

theorem rigidAction_eq_sl2Action_comp_so2ToSL2 (F : Type*) [CommRing F] :
    rigidAction F = (sl2Action F).comp (so2ToSL2 F) :=
  MonoidHom.ext fun _ ↦ MulEquiv.ext fun _ ↦ rfl

theorem sl2Affine_isQuasirandomOn {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    IsQuasirandomOn (sl2Action F) (so2Order F : ℝ) := by
  have h := rigidMotion_isQuasirandomOn hF
  rw [rigidAction_eq_sl2Action_comp_so2ToSL2] at h
  exact h.of_comp (so2ToSL2 F)

theorem sl2Affine_isQuasirandom {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    IsQuasirandom (Multiplicative (Fin 2 → F) ⋊[sl2Action F] SL(2, F))
      (((Fintype.card F : ℝ) - 1) / 2) := by
  have hmin := isQuasirandom_min (sl2_isQuasirandom hF) (sl2Affine_isQuasirandomOn hF)
  have hq3 : (3 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast three_le_card_of_char_ne_two hF
  have hq_le : (Fintype.card F : ℤ) - 1 ≤ (so2Order F : ℤ) := by
    rw [coe_so2Order hF]
    rcases epsChar_eq_one_or_neg_one (F := F) with h | h <;> linarith
  have hq_le_real : ((Fintype.card F : ℝ) - 1) / 2 ≤ (so2Order F : ℝ) := by
    have hq_le' : (Fintype.card F : ℝ) - 1 ≤ (so2Order F : ℝ) := by exact_mod_cast hq_le
    linarith
  rwa [min_eq_left hq_le_real] at hmin

end SL2Affine

end Papers.arxiv_2308_01504
