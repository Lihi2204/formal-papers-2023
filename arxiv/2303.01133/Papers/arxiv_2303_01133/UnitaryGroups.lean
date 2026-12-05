module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, "Acceptability of classical
   groups in non-zero characteristic", arXiv:2303.01133, https://arxiv.org/abs/2303.01133, DOI:
   https://doi.org/10.1016/j.laa.2023.03.025. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01133.ArtinSchreier
public import Papers.arxiv_2303_01133.General
public import Papers.arxiv_2303_01133.UnitaryInduction
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Unitary Groups in Positive Characteristic

This module formalizes Section 5 (`uni.tex`) of `arXiv:2303.01133`, building on the
positive-characteristic Artin–Schreier theorem (`ringEquiv_eq_refl_of_involutive_charP`,
imported from `Papers.arxiv_2303_01133.ArtinSchreier`) and the unitary inductive descent
results (`isAcceptable_unitary_identity_of_succ`, `isAcceptable_unitary_antiDiag_of_add_two`, and
`unitaryAntiDiagEquivIdentity`, imported from `Papers.arxiv_2303_01133.UnitaryInduction`).

## Main declarations

- `not_isAcceptable_unitary_four_of_fixed_indep`: non-acceptability of `U(4, K)` over any field
  `K` of prime characteristic `p` admitting a `σ`-fixed element outside `𝔽_p` with `1 ^ 2 ≠ a ^ 2`.
- `not_isAcceptable_unitary_four`: Proposition 5.2 (`prop:unit-4`, `uni.tex:28-30`) over any
  algebraically closed field of prime characteristic (using
  `ringEquiv_eq_refl_of_involutive_charP` from `ArtinSchreier`).
- `isAcceptable_unitary_of_succ`: Lemma 5.1 (`lem:unitary-induction`, `uni.tex:2-4`) over any
  algebraically closed field of prime characteristic (using `isAcceptable_unitary_identity_of_succ`
  and `unitaryAntiDiagEquivIdentity` from `UnitaryInduction`).
- `not_isAcceptable_unitary`: Theorem 5.3 (`thm:unitary-not-acc`, `uni.tex:61-63`): for all
  `n ≥ 4`, `U(n, K)` is not acceptable over an algebraically closed field of prime characteristic.
- `not_isAcceptable_unitary_of_even_fixed_indep`: non-acceptability of `U(2m, K)` for `m ≥ 2`
  over arbitrary fields of prime characteristic with a suitable `σ`-fixed subfield (covering
  nontrivial-involution finite unitary groups `U(2m, 𝔽_{q^2})`, using
  `isAcceptable_unitary_antiDiag_of_add_two` from `UnitaryInduction`).
- `exists_unitary_fixed_indep_witness`, `exists_unitary_algClosed_witness`: concrete non-vacuity
  witnesses over `GaloisField 2 4` with the nontrivial Frobenius involution `σ x = x ^ 4` and over
  `AlgebraicClosure (ZMod 2)` with the identity involution.

## Source correspondence

- `conju.tex:10-16`: unitary group definition `BruhatTits.unitaryGroup σ (antiDiag K n)` (with
  `ringEquiv_eq_refl_of_involutive_charP` imported from `ArtinSchreier`).
- `uni.tex:2-27` (`lem:unitary-induction`): `isAcceptable_unitary_of_succ` (using
  `isAcceptable_unitary_identity_of_succ`, `isAcceptable_unitary_antiDiag_of_add_two`, and
  `unitaryAntiDiagEquivIdentity` imported from `UnitaryInduction`).
- `uni.tex:28-60` (`prop:unit-4`): `not_isAcceptable_unitary_four_of_fixed_indep` and
  `not_isAcceptable_unitary_four`.
- `uni.tex:61-66` (`thm:unitary-not-acc`): `not_isAcceptable_unitary` and
  `not_isAcceptable_unitary_of_even_fixed_indep`.

## Formalization notes

See `Papers/arxiv-2303.01133/README.md`: an algebraically closed field of prime characteristic
admits no nontrivial involutive automorphism (`ringEquiv_eq_refl_of_involutive_charP` in
`ArtinSchreier`), so `U(n, K)` coincides with the orthogonal group preserving `antiDiag K n`; in
addition, the off-diagonal entry `-1` in the lower `2 × 2` block of `X_1, X_a` in `uni.tex:41-51`
lies in position `(2, 3)` rather than `(3, 2)`.
-/

public section

namespace Papers.arxiv_2303_01133

open scoped Matrix

universe u

section PropositionUnitaryFour

private def nilpFour (K : Type u) [Ring K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1
    else if i = 2 ∧ j = 3 then -1
    else 0

private theorem nilpFour_ne_zero {K : Type u} [Field K] : nilpFour K ≠ 0 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M 0 1) h
  simp [nilpFour] at h01

private theorem nilpFour_mul_self {K : Type u} [Field K] : nilpFour K * nilpFour K = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, nilpFour]

private theorem one_add_smul_mul_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type u} [Field K] {N : Matrix ι ι K} (hN2 : N * N = 0) (c : K) :
    (1 + c • N) * (1 + (-c) • N) = 1 := by
  simp only [mul_add, add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, hN2, smul_zero, add_zero, add_assoc, ← add_smul, add_neg_cancel, zero_smul]

private theorem one_add_smul_nilpFour_mem_unitaryGroup {K : Type u} [Field K]
    (σ : K →+* K) {c : K} (hc : σ c = c) :
    ∃ g : BruhatTits.unitaryGroup σ (antiDiag K 4),
      ((g : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) = 1 + c • nilpFour K := by
  have hmul1 : (1 + c • nilpFour K) * (1 + (-c) • nilpFour K) = 1 :=
    one_add_smul_mul_neg nilpFour_mul_self c
  have hmul2 : (1 + (-c) • nilpFour K) * (1 + c • nilpFour K) = 1 := by
    simpa only [neg_neg] using one_add_smul_mul_neg nilpFour_mul_self (-c)
  let g : GL (Fin 4) K := ⟨1 + c • nilpFour K, 1 + (-c) • nilpFour K, hmul1, hmul2⟩
  have hg : g ∈ BruhatTits.unitaryGroup σ (antiDiag K 4) := by
    rw [BruhatTits.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g, Matrix.mul_apply, Fin.sum_univ_four, nilpFour, hc]
  exact ⟨⟨g, hg⟩, rfl⟩

private def diagConjFour {K : Type u} [Field K] (t : K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.diagonal ![t, 1, 1, t⁻¹]

private theorem conj_nilpFour_in_unitaryGroup {K : Type u} [Field K]
    (σ : K →+* K) {c₁ c₂ : K} (hc₁ : σ c₁ = c₁) (hc₂ : σ c₂ = c₂)
    (h1 : c₁ ≠ 0) (h2 : c₂ ≠ 0)
    (g₁ g₂ : BruhatTits.unitaryGroup σ (antiDiag K 4))
    (hg₁ : ((g₁ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) = 1 + c₁ • nilpFour K)
    (hg₂ : ((g₂ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) = 1 + c₂ • nilpFour K) :
    IsConj g₁ g₂ := by
  set t : K := c₂ / c₁
  have ht0 : t ≠ 0 := div_ne_zero h2 h1
  have hσt : σ t = t := by simp only [t, map_div₀, hc₁, hc₂]
  have hmul1 : diagConjFour t * diagConjFour t⁻¹ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagConjFour, Matrix.mul_apply, Fin.sum_univ_four, mul_inv_cancel₀ ht0,
        inv_mul_cancel₀ ht0]
  have hmul2 : diagConjFour t⁻¹ * diagConjFour t = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagConjFour, Matrix.mul_apply, Fin.sum_univ_four, mul_inv_cancel₀ ht0,
        inv_mul_cancel₀ ht0]
  let P_gl : GL (Fin 4) K := ⟨diagConjFour t, diagConjFour t⁻¹, hmul1, hmul2⟩
  have hP_mem : P_gl ∈ BruhatTits.unitaryGroup σ (antiDiag K 4) := by
    rw [BruhatTits.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P_gl, diagConjFour, Matrix.mul_apply, Fin.sum_univ_four, hσt,
        mul_inv_cancel₀ ht0, inv_mul_cancel₀ ht0]
  let P : BruhatTits.unitaryGroup σ (antiDiag K 4) := ⟨P_gl, hP_mem⟩
  rw [isConj_iff]
  refine ⟨P, ?_⟩
  apply Subtype.ext
  apply Units.ext
  change (P_gl : Matrix (Fin 4) (Fin 4) K) * ((g₁ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) *
      ((P_gl⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) =
    ((g₂ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K)
  rw [hg₁, hg₂]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_gl, diagConjFour, nilpFour, Matrix.mul_apply, Fin.sum_univ_four, t] <;>
    field_simp [h1, h2]

/-- Over any field `K` of prime characteristic `p` with a ring endomorphism `σ : K →+* K` fixing
an element `a : K` such that `1, a` are `𝔽_p`-linearly independent and `1 ^ 2 ≠ a ^ 2`, the
unitary group `U(4, K)` with respect to `antiDiag K 4` is not acceptable. -/
theorem not_isAcceptable_unitary_four_of_fixed_indep
    {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (σ : K →+* K) (a : K) (hσa : σ a = a)
    (hlin : ∀ x y : ZMod p,
      ZMod.castHom (dvd_refl p) K x * 1 + ZMod.castHom (dvd_refl p) K y * a = 0 →
        x = 0 ∧ y = 0)
    (hsq : (1 : K) ^ 2 ≠ a ^ 2) :
    ¬ IsAcceptable (BruhatTits.unitaryGroup σ (antiDiag K 4)) := by
  have hfix : ∀ c : K,
      (∃ x y : ZMod p,
        c = ZMod.castHom (dvd_refl p) K x * 1 + ZMod.castHom (dvd_refl p) K y * a) →
      σ c = c := by
    rintro c ⟨x, y, rfl⟩
    have hcast : ∀ z : ZMod p, σ (ZMod.castHom (dvd_refl p) K z) =
        ZMod.castHom (dvd_refl p) K z := fun z ↦ by
      have hcomp : σ.comp (ZMod.castHom (dvd_refl p) K) = ZMod.castHom (dvd_refl p) K :=
        Subsingleton.elim _ _
      exact RingHom.congr_fun hcomp z
    simp only [map_add, map_mul, map_one, hcast, hσa]
  exact not_isAcceptable_subgroup_gl_of_sq_zero
    (BruhatTits.unitaryGroup σ (antiDiag K 4)) (nilpFour K) nilpFour_ne_zero nilpFour_mul_self
    1 a hlin hsq
    (fun c hc ↦ one_add_smul_nilpFour_mem_unitaryGroup σ (hfix c hc))
    (fun c₁ c₂ hc₁ hc₂ h1 h2 g₁ g₂ hg₁ hg₂ ↦
      conj_nilpFour_in_unitaryGroup σ (hfix c₁ hc₁) (hfix c₂ hc₂) h1 h2 g₁ g₂ hg₁ hg₂)

/-- Over an algebraically closed field `K` of prime characteristic `p` with any involutive
automorphism `σ`, the unitary group `U(4, K)` is not acceptable. -/
theorem not_isAcceptable_unitary_four
    {K : Type u} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (σ : K ≃+* K) (hσ : ∀ x : K, σ (σ x) = x) :
    ¬ IsAcceptable (BruhatTits.unitaryGroup (σ : K →+* K) (antiDiag K 4)) := by
  have hσ_id : σ = RingEquiv.refl K := ringEquiv_eq_refl_of_involutive_charP σ hσ
  obtain ⟨a, hlin, hsq⟩ := exists_not_in_primeSubfield_of_isAlgClosed K (p := p)
  exact not_isAcceptable_unitary_four_of_fixed_indep (σ : K →+* K) a
    (by rw [hσ_id]; rfl) hlin hsq

end PropositionUnitaryFour

section UnitaryInduction

private theorem exists_sq_eq_of_isAlgClosed {K : Type u} [Field K] [IsAlgClosed K] (c : K) :
    ∃ r : K, r ^ 2 = c :=
  IsAlgClosed.exists_pow_nat_eq c (by decide)

private theorem charP_two_eq_zero_iff {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] :
    (2 : K) = 0 ↔ p = 2 := by
  have hcast : ((2 : ℕ) : K) = 0 ↔ p ∣ 2 := CharP.cast_eq_zero_iff K p 2
  rw [Nat.cast_ofNat] at hcast
  rw [hcast]
  exact Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two

private def nilpTwo (K : Type u) [Ring K] : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

private def nilpThree (K : Type u) [Ring K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 2 then 1 else 0

private theorem not_isAcceptable_unitary_two_charTwo {K : Type u} [Field K] [IsAlgClosed K]
    [CharP K 2] :
    ¬ IsAcceptable (BruhatTits.unitaryGroup (RingHom.id K) (antiDiag K 2)) := by
  have h2 : (2 : K) = 0 := by simpa using (CharP.cast_eq_zero K 2)
  have hadd_self : ∀ z : K, z + z = 0 := fun z ↦ by
    calc z + z = (2 : K) * z := by ring
    _ = 0 := by rw [h2, zero_mul]
  have hN0 : nilpTwo K ≠ 0 := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 1) h
    simp [nilpTwo] at h01
  have hN2 : nilpTwo K * nilpTwo K = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, nilpTwo]
  obtain ⟨a, hlin, hsq⟩ := exists_not_in_primeSubfield_of_isAlgClosed K (p := 2)
  refine not_isAcceptable_subgroup_gl_of_sq_zero
    (BruhatTits.unitaryGroup (RingHom.id K) (antiDiag K 2)) (nilpTwo K) hN0 hN2 1 a hlin hsq ?_ ?_
  · intro c _
    have hmul1 : (1 + c • nilpTwo K) * (1 + (-c) • nilpTwo K) = 1 :=
      one_add_smul_mul_neg hN2 c
    have hmul2 : (1 + (-c) • nilpTwo K) * (1 + c • nilpTwo K) = 1 := by
      simpa only [neg_neg] using one_add_smul_mul_neg hN2 (-c)
    let g : GL (Fin 2) K := ⟨1 + c • nilpTwo K, 1 + (-c) • nilpTwo K, hmul1, hmul2⟩
    have hg : g ∈ BruhatTits.unitaryGroup (RingHom.id K) (antiDiag K 2) := by
      rw [BruhatTits.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [g, Matrix.mul_apply, Fin.sum_univ_two, nilpTwo, hadd_self, Function.swap]
    exact ⟨⟨g, hg⟩, rfl⟩
  · intro c₁ c₂ _ _ h1 h2' g₁ g₂ hg₁ hg₂
    obtain ⟨t, ht2⟩ := exists_sq_eq_of_isAlgClosed (c₂ / c₁)
    have ht0 : t ≠ 0 := by
      intro h; rw [h, zero_pow (by decide : 2 ≠ 0)] at ht2
      exact div_ne_zero h2' h1 ht2.symm
    let Pmat : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal ![t, t⁻¹]
    let Pinv : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal ![t⁻¹, t]
    have hP1 : Pmat * Pinv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Pmat, Pinv, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ ht0,
          inv_mul_cancel₀ ht0]
    have hP2 : Pinv * Pmat = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Pmat, Pinv, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ ht0,
          inv_mul_cancel₀ ht0]
    let P_gl : GL (Fin 2) K := ⟨Pmat, Pinv, hP1, hP2⟩
    have hP_mem : P_gl ∈ BruhatTits.unitaryGroup (RingHom.id K) (antiDiag K 2) := by
      rw [BruhatTits.mem_unitaryGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P_gl, Pmat, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ ht0,
          inv_mul_cancel₀ ht0]
    rw [isConj_iff]
    refine ⟨⟨P_gl, hP_mem⟩, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change Pmat * ((g₁ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * Pinv =
      ((g₂ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
    rw [hg₁, hg₂]
    have htc : t * c₁ * t = c₂ := by
      calc t * c₁ * t = t ^ 2 * c₁ := by ring
      _ = (c₂ / c₁) * c₁ := by rw [ht2]
      _ = c₂ := div_mul_cancel₀ c₂ h1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Pmat, Pinv, nilpTwo, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ ht0,
        inv_mul_cancel₀ ht0, htc]

private theorem not_isAcceptable_unitary_three_charTwo {K : Type u} [Field K] [IsAlgClosed K]
    [CharP K 2] :
    ¬ IsAcceptable (BruhatTits.unitaryGroup (RingHom.id K) (antiDiag K 3)) := by
  have h2 : (2 : K) = 0 := by simpa using (CharP.cast_eq_zero K 2)
  have hadd_self : ∀ z : K, z + z = 0 := fun z ↦ by
    calc z + z = (2 : K) * z := by ring
    _ = 0 := by rw [h2, zero_mul]
  have hN0 : nilpThree K ≠ 0 := by
    intro h
    have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 0 2) h
    simp [nilpThree] at h02
  have hN2 : nilpThree K * nilpThree K = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, nilpThree]
  obtain ⟨a, hlin, hsq⟩ := exists_not_in_primeSubfield_of_isAlgClosed K (p := 2)
  refine not_isAcceptable_subgroup_gl_of_sq_zero
    (BruhatTits.unitaryGroup (RingHom.id K) (antiDiag K 3)) (nilpThree K) hN0 hN2 1 a hlin hsq ?_ ?_
  · intro c _
    have hmul1 : (1 + c • nilpThree K) * (1 + (-c) • nilpThree K) = 1 :=
      one_add_smul_mul_neg hN2 c
    have hmul2 : (1 + (-c) • nilpThree K) * (1 + c • nilpThree K) = 1 := by
      simpa only [neg_neg] using one_add_smul_mul_neg hN2 (-c)
    let g : GL (Fin 3) K := ⟨1 + c • nilpThree K, 1 + (-c) • nilpThree K, hmul1, hmul2⟩
    have hg : g ∈ BruhatTits.unitaryGroup (RingHom.id K) (antiDiag K 3) := by
      rw [BruhatTits.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [g, Matrix.mul_apply, Fin.sum_univ_three, nilpThree, hadd_self, Function.swap]
    exact ⟨⟨g, hg⟩, rfl⟩
  · intro c₁ c₂ _ _ h1 h2' g₁ g₂ hg₁ hg₂
    obtain ⟨t, ht2⟩ := exists_sq_eq_of_isAlgClosed (c₂ / c₁)
    have ht0 : t ≠ 0 := by
      intro h; rw [h, zero_pow (by decide : 2 ≠ 0)] at ht2
      exact div_ne_zero h2' h1 ht2.symm
    let Pmat : Matrix (Fin 3) (Fin 3) K := Matrix.diagonal ![t, 1, t⁻¹]
    let Pinv : Matrix (Fin 3) (Fin 3) K := Matrix.diagonal ![t⁻¹, 1, t]
    have hP1 : Pmat * Pinv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Pmat, Pinv, Matrix.mul_apply, Fin.sum_univ_three, mul_inv_cancel₀ ht0,
          inv_mul_cancel₀ ht0]
    have hP2 : Pinv * Pmat = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Pmat, Pinv, Matrix.mul_apply, Fin.sum_univ_three, mul_inv_cancel₀ ht0,
          inv_mul_cancel₀ ht0]
    let P_gl : GL (Fin 3) K := ⟨Pmat, Pinv, hP1, hP2⟩
    have hP_mem : P_gl ∈ BruhatTits.unitaryGroup (RingHom.id K) (antiDiag K 3) := by
      rw [BruhatTits.mem_unitaryGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P_gl, Pmat, Matrix.mul_apply, Fin.sum_univ_three, mul_inv_cancel₀ ht0,
          inv_mul_cancel₀ ht0]
    rw [isConj_iff]
    refine ⟨⟨P_gl, hP_mem⟩, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change Pmat * ((g₁ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * Pinv =
      ((g₂ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)
    rw [hg₁, hg₂]
    have htc : t * c₁ * t = c₂ := by
      calc t * c₁ * t = t ^ 2 * c₁ := by ring
      _ = (c₂ / c₁) * c₁ := by rw [ht2]
      _ = c₂ := div_mul_cancel₀ c₂ h1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Pmat, Pinv, nilpThree, Matrix.mul_apply, Fin.sum_univ_three, mul_inv_cancel₀ ht0,
        inv_mul_cancel₀ ht0, htc]

private theorem not_isAcceptable_unitary_ge_two_charTwo {K : Type u} [Field K] [IsAlgClosed K]
    [CharP K 2] :
    ∀ m : ℕ, 2 ≤ m → ¬ IsAcceptable (BruhatTits.unitaryGroup (RingHom.id K) (antiDiag K m)) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    match m with
    | 0 => omega
    | 1 => omega
    | 2 => exact not_isAcceptable_unitary_two_charTwo
    | 3 => exact not_isAcceptable_unitary_three_charTwo
    | k + 4 =>
      obtain ⟨u, hu_fin, hu2⟩ := exists_isOfFinOrder_pow_ne_one K (p := 2) (m := 2) (by decide)
      intro hacc
      exact ih (k + 2) (by omega) (by omega)
        (isAcceptable_unitary_antiDiag_of_add_two (RingHom.id K) u hu_fin rfl hu2 hacc)

/-- Over an algebraically closed field `K` of prime characteristic `p` with any involutive
automorphism `σ`, if `U(n + 1, K)` is acceptable, then `U(n, K)` is acceptable. -/
theorem isAcceptable_unitary_of_succ
    {K : Type u} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (σ : K ≃+* K) (hσ : ∀ x : K, σ (σ x) = x) {n : ℕ}
    (hacc : IsAcceptable (BruhatTits.unitaryGroup (σ : K →+* K) (antiDiag K (n + 1)))) :
    IsAcceptable (BruhatTits.unitaryGroup (σ : K →+* K) (antiDiag K n)) := by
  have hσ_id : σ = RingEquiv.refl K := ringEquiv_eq_refl_of_involutive_charP σ hσ
  have hhom : (σ : K →+* K) = RingHom.id K := by rw [hσ_id]; rfl
  rw [hhom] at hacc ⊢
  by_cases h2 : (2 : K) = 0
  · have hp2 : p = 2 := charP_two_eq_zero_iff.mp h2
    subst hp2
    match n with
    | 0 =>
      have _ : Subsingleton (BruhatTits.unitaryGroup (RingHom.id K) (antiDiag K 0)) := by
        refine ⟨fun x y ↦ ?_⟩
        apply Subtype.ext; apply Units.ext; ext i; exact Fin.elim0 i
      exact isAcceptable_of_subsingleton _
    | 1 =>
      have _ : Subsingleton (BruhatTits.unitaryGroup (RingHom.id K) (antiDiag K 1)) := by
        refine ⟨fun x y ↦ ?_⟩
        have hone : ∀ g : BruhatTits.unitaryGroup (RingHom.id K) (antiDiag K 1),
            ((g : GL (Fin 1) K) : Matrix (Fin 1) (Fin 1) K) = 1 := by
          intro g
          have hg := (BruhatTits.mem_unitaryGroup_iff (σ := RingHom.id K)
            (H := antiDiag K 1) (g := (g : GL (Fin 1) K))).mp g.2
          have hsq : (((g : GL (Fin 1) K) : Matrix (Fin 1) (Fin 1) K) 0 0) ^ 2 = 1 := by
            have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) K ↦ M 0 0) hg
            simpa [Matrix.mul_apply, sq] using h00
          set c := ((g : GL (Fin 1) K) : Matrix (Fin 1) (Fin 1) K) 0 0
          have hc1 : (c + 1) ^ 2 = 0 := by
            calc
              (c + 1) ^ 2 = c ^ 2 + (2 : K) * c + 1 := by ring
              _ = 1 + 0 + 1 := by rw [hsq, h2, zero_mul]
              _ = (2 : K) := by ring
              _ = 0 := h2
          have hc : c = 1 := by
            have h0 : c + 1 = 0 := sq_eq_zero_iff.mp hc1
            calc
              c = (c + 1) + 1 + (2 : K) * (-1) := by ring
              _ = 1 := by rw [h0, h2]; ring
          ext i j
          fin_cases i; fin_cases j
          simpa [c] using hc
        apply Subtype.ext; apply Units.ext
        rw [hone x, hone y]
      exact isAcceptable_of_subsingleton _
    | k + 2 =>
      exact False.elim (not_isAcceptable_unitary_ge_two_charTwo (k + 3) (by omega) hacc)
  · have hacc_id :
        IsAcceptable (BruhatTits.unitaryGroup (RingHom.id K)
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)) :=
      (isAcceptable_iff_of_mulEquiv (unitaryAntiDiagEquivIdentity h2 (n + 1))).mp hacc
    have hneg1_fin : IsOfFinOrder (-1 : Kˣ) := by
      rw [isOfFinOrder_iff_pow_eq_one]
      exact ⟨2, by decide, by simp⟩
    have hneg1_ne : ((-1 : Kˣ) : K) ≠ 1 := by
      intro h
      apply h2
      have h' : (-1 : K) = 1 := by simpa using h
      linear_combination -h'
    have hacc_n_id :
        IsAcceptable (BruhatTits.unitaryGroup (RingHom.id K)
          (1 : Matrix (Fin n) (Fin n) K)) :=
      isAcceptable_unitary_identity_of_succ (RingHom.id K) (-1 : Kˣ) hneg1_fin
        (by simp) hneg1_ne hacc_id
    exact (isAcceptable_iff_of_mulEquiv (unitaryAntiDiagEquivIdentity h2 n)).mpr hacc_n_id

end UnitaryInduction

section MainTheorems

open Polynomial

/-- Over an algebraically closed field `K` of prime characteristic `p` with any involutive
automorphism `σ`, the unitary group `U(n, K)` is not acceptable for every `n ≥ 4`. -/
theorem not_isAcceptable_unitary
    {K : Type u} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (σ : K ≃+* K) (hσ : ∀ x : K, σ (σ x) = x) {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsAcceptable (BruhatTits.unitaryGroup (σ : K →+* K) (antiDiag K n)) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : 4 ≤ k
    · intro hacc
      exact ih hk (isAcceptable_unitary_of_succ σ hσ hacc)
    · have hk3 : k = 3 := by omega
      subst hk3
      exact not_isAcceptable_unitary_four σ hσ

/-- Non-acceptability of even-dimensional unitary groups `U(2m, K)` (`m ≥ 2`) over arbitrary fields
`K` of prime characteristic `p` equipped with an endomorphism `σ` whose fixed subfield contains a
non-prime element `a` (`1 ^ 2 ≠ a ^ 2`) and a finite-order unit `u` with `u ^ 2 ≠ 1` (covering
finite unitary groups `U(2m, 𝔽_{q^2})` for `q = p^f`, `f ≥ 2`). -/
theorem not_isAcceptable_unitary_of_even_fixed_indep
    {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (σ : K →+* K) (a : K) (hσa : σ a = a)
    (hlin : ∀ x y : ZMod p,
      ZMod.castHom (dvd_refl p) K x * 1 + ZMod.castHom (dvd_refl p) K y * a = 0 →
        x = 0 ∧ y = 0)
    (hsq : (1 : K) ^ 2 ≠ a ^ 2)
    (u : Kˣ) (hu_fin : IsOfFinOrder u) (hu_fix : σ (u : K) = (u : K)) (hu2 : u ^ 2 ≠ 1)
    {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsAcceptable (BruhatTits.unitaryGroup σ (antiDiag K (2 * m))) := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : 2 ≤ k
    · intro hacc
      have hstep : IsAcceptable (BruhatTits.unitaryGroup σ (antiDiag K (2 * k + 2))) := by
        simpa [Nat.mul_succ] using hacc
      exact ih hk (isAcceptable_unitary_antiDiag_of_add_two σ u hu_fin hu_fix hu2 hstep)
    · have hk1 : k = 1 := by omega
      subst hk1
      simpa using not_isAcceptable_unitary_four_of_fixed_indep σ a hσa hlin hsq

/-- Non-vacuity witness for `not_isAcceptable_unitary_of_even_fixed_indep`: over `GaloisField 2 4`
equipped with the nontrivial involutive Frobenius `σ x = x ^ 4` (whose fixed subfield `GF(4)` has
size 4), there exist `a` and `u` satisfying all hypotheses of
`not_isAcceptable_unitary_of_even_fixed_indep`, so `U(2m, GF(16))` is not acceptable for every
`m ≥ 2`. -/
theorem exists_unitary_fixed_indep_witness :
    ∃ (σ : GaloisField 2 4 →+* GaloisField 2 4)
      (a : GaloisField 2 4) (u : (GaloisField 2 4)ˣ),
      (∀ x : GaloisField 2 4, σ (σ x) = x) ∧
      σ ≠ RingHom.id (GaloisField 2 4) ∧
      σ a = a ∧
      (∀ x y : ZMod 2,
        ZMod.castHom (dvd_refl 2) (GaloisField 2 4) x * 1 +
          ZMod.castHom (dvd_refl 2) (GaloisField 2 4) y * a = 0 →
          x = 0 ∧ y = 0) ∧
      (1 : GaloisField 2 4) ^ 2 ≠ a ^ 2 ∧
      IsOfFinOrder u ∧
      σ (u : GaloisField 2 4) = (u : GaloisField 2 4) ∧
      u ^ 2 ≠ 1 ∧
      ∀ {m : ℕ}, 2 ≤ m →
        ¬ IsAcceptable (BruhatTits.unitaryGroup σ (antiDiag (GaloisField 2 4) (2 * m))) := by
  classical
  let K := GaloisField 2 4
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fintype K := Fintype.ofFinite K
  let σ : K →+* K := iterateFrobenius K 2 2
  have hcard : Fintype.card K = 16 := by
    simpa [Nat.card_eq_fintype_card] using GaloisField.card 2 4 (by decide)
  have hF16_split : Splits (X ^ 16 - X : K[X]) := by
    have h := splits_X_pow_nat_card_sub_X (K := K)
    simpa [Nat.card_eq_fintype_card, hcard] using h
  have hdvd : (X ^ 4 - X : K[X]) ∣ (X ^ 16 - X : K[X]) :=
    ⟨X ^ 12 + X ^ 9 + X ^ 6 + X ^ 3 + 1, by ring⟩
  have hF4_split : Splits (X ^ 4 - X : K[X]) :=
    hF16_split.of_dvd (X_pow_sub_X_ne_zero (by decide)) hdvd
  have hF4_sep : Separable (X ^ 4 - X : K[X]) := galois_poly_separable 2 4 (by decide)
  let S : Finset K := (X ^ 4 - X : K[X]).roots.toFinset
  have hS_card : S.card = 4 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hF4_sep),
      ← hF4_split.natDegree_eq_card_roots, natDegree_X_pow_sub_X (by decide)]
  have hdiff : (S \ ({0, 1} : Finset K)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hle : S.card ≤ ({0, 1} : Finset K).card :=
      Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hempty)
    have h2le : ({0, 1} : Finset K).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨a, ha⟩ := hdiff
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  obtain ⟨haS, ha0, ha1⟩ := ha
  have hσ_def : ∀ x : K, σ x = x ^ 4 := fun _ ↦ rfl
  have hσa : σ a = a := by
    have hroot : (X ^ 4 - X : K[X]).IsRoot a :=
      (mem_roots (X_pow_sub_X_ne_zero (by decide))).mp (Multiset.mem_toFinset.mp haS)
    simpa [hσ_def, IsRoot, sub_eq_zero] using hroot
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  have ha_eq_one : a + 1 = 0 → a = 1 := fun h ↦ by
    calc
      a = (a + 1) + 1 + (2 : K) * (-1) := by ring
      _ = 1 := by rw [h, h2]; ring
  have hsq : (1 : K) ^ 2 ≠ a ^ 2 := by
    intro h
    apply ha1
    apply ha_eq_one
    apply sq_eq_zero_iff.mp
    calc
      (a + 1) ^ 2 = a ^ 2 + (2 : K) * a + 1 := by ring
      _ = (1 : K) ^ 2 + 0 * a + 1 := by rw [← h, h2]
      _ = (2 : K) := by ring
      _ = 0 := h2
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦
    match z with
    | ⟨0, _⟩ => Or.inl rfl
    | ⟨1, _⟩ => Or.inr rfl
  have hlin : ∀ x y : ZMod 2,
      ZMod.castHom (dvd_refl 2) K x * 1 + ZMod.castHom (dvd_refl 2) K y * a = 0 →
        x = 0 ∧ y = 0 := by
    intro x y hxy
    rcases hz2 x with rfl | rfl <;> rcases hz2 y with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · simp only [map_zero, map_one, zero_mul, one_mul, zero_add] at hxy
      exact absurd hxy ha0
    · simp only [map_zero, map_one, zero_mul, one_mul, add_zero] at hxy
      exact absurd hxy one_ne_zero
    · simp only [map_one, one_mul] at hxy
      exact absurd (ha_eq_one (by linear_combination hxy)) ha1
  let u : Kˣ := Units.mk0 a ha0
  have hu_fin : IsOfFinOrder u := isOfFinOrder_of_finite u
  have hu2 : u ^ 2 ≠ 1 := by
    intro h
    apply hsq
    have h' : a ^ 2 = 1 := by simpa [u] using congrArg Units.val h
    rw [h', one_pow]
  have hσ_invol : ∀ x : K, σ (σ x) = x := by
    intro x
    have hx16 : x ^ 16 = x := by simpa [hcard] using FiniteField.pow_card x
    calc
      σ (σ x) = (x ^ 4) ^ 4 := by simp [hσ_def]
      _ = x ^ 16 := by ring
      _ = x := hx16
  have hσ_ne : σ ≠ RingHom.id K := by
    intro hid
    have hsub : (Finset.univ : Finset K) ⊆ S := fun x _ ↦ by
      rw [Multiset.mem_toFinset, mem_roots (X_pow_sub_X_ne_zero (by decide))]
      have hx4 : x ^ 4 = x := by simpa [hσ_def] using RingHom.congr_fun hid x
      simp [IsRoot, hx4]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, hcard, hS_card] at hle
    omega
  exact ⟨σ, a, u, hσ_invol, hσ_ne, hσa, hlin, hsq, hu_fin, hσa, hu2,
    fun hm ↦ not_isAcceptable_unitary_of_even_fixed_indep σ a hσa hlin hsq u hu_fin hσa hu2 hm⟩

/-- Non-vacuity witness for `not_isAcceptable_unitary`: over `AlgebraicClosure (ZMod 2)` with the
identity involution, `U(n, AlgebraicClosure (ZMod 2))` is not acceptable for every `n ≥ 4`. -/
theorem exists_unitary_algClosed_witness {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsAcceptable (BruhatTits.unitaryGroup
      ((RingEquiv.refl (AlgebraicClosure (ZMod 2)) :
        AlgebraicClosure (ZMod 2) ≃+* AlgebraicClosure (ZMod 2)) :
          AlgebraicClosure (ZMod 2) →+* AlgebraicClosure (ZMod 2))
      (antiDiag (AlgebraicClosure (ZMod 2)) n)) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact not_isAcceptable_unitary (RingEquiv.refl (AlgebraicClosure (ZMod 2))) (fun _ ↦ rfl) hn

end MainTheorems

end Papers.arxiv_2303_01133

