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

public import Papers.arxiv_2303_01133.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Papers.arxiv_2303_01133.General
import Papers.arxiv_2303_01133.SymplecticGroups
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# General and Special Linear Groups

This module formalizes Section 4 (`glsl.tex:1-130`) of `arXiv:2303.01133`, establishing
non-acceptability of `GL(n, K)` and `SL(n, K)` for all `n ≥ 2` over any algebraically closed field
`K` of prime characteristic `p`, together with the `n = 1` boundary cases and the power-map
reductions from `GL(n, K)` to `SL(n, K)`.

## Main declarations

- `isAcceptable_gl_of_succ`: inductive step showing acceptability of `GL(n + 1, K)` implies
  acceptability of `GL(n, K)` (Lemma 4.1, `lem:gl-smaller-case`).
- `not_isAcceptable_gl_two`: `GL(2, K)` is not acceptable (Proposition 4.2, `prop:gl2-not-acc`).
- `isAcceptable_gl_one`: `GL(1, R)` is acceptable over every commutative ring `R` (`n = 1`
  boundary case for Theorem 4.3).
- `not_isAcceptable_gl`: `GL(n, K)` is not acceptable for all `n ≥ 2` (Theorem 4.3,
  `thm:gl-not-acc`, for `n ≥ 2`).
- `not_isAcceptable_sl_odd`: `SL(2n + 1, K)` is not acceptable for all `n ≥ 1` (Corollary 4.4,
  `cor:sl-odd`).
- `isAcceptable_sl_one`: `SL(1, R)` is acceptable over every commutative ring `R` (`n = 1`
  boundary case for Proposition 4.5 and its corollary).
- `surjective_pow_of_isAlgClosed`: over any algebraically closed field `K`, the `n`-th power map
  `x ↦ x ^ n` is surjective for every `0 < n`.
- `isAcceptable_gl_of_sl_of_power_bijective`: over any field `K`, if `x ↦ x ^ n` is bijective on
  `K` and `SL(n, K)` is acceptable, then `GL(n, K)` is acceptable (general reduction underlying
  Proposition 4.5).
- `not_isAcceptable_sl_ge_four`: `SL(n, K)` is not acceptable for all `n ≥ 4` (Proposition 4.7,
  `prop:sl4q-not-acc`).
- `not_isAcceptable_sl`: unified non-acceptability of `SL(n, K)` for all `n ≥ 2` (covering
  Proposition 4.5 and its corollary over algebraically closed fields of prime characteristic `p`).
- `not_isAcceptable_sl_of_power_bijective`: Proposition 4.5 (`prop:sl-not-accep-power-map`) for
  `n ≥ 2` under bijectivity of `x ↦ x ^ n`, proved directly via
  `isAcceptable_gl_of_sl_of_power_bijective`.
- `isAcceptable_gl_of_sl_of_coprime_card`: finite-field coprime power-map reduction underlying the
  unnumbered corollary (`glsl.tex:107-109`).

## Source correspondence

- `glsl.tex:2-19` (`lem:gl-smaller-case`): `isAcceptable_gl_of_succ`.
- `glsl.tex:20-70` (`prop:gl2-not-acc`): `not_isAcceptable_gl_two`.
- `glsl.tex:71-76` (`thm:gl-not-acc`): `isAcceptable_gl_one`, `not_isAcceptable_gl`.
- `glsl.tex:77-94` (`cor:sl-odd`): `not_isAcceptable_sl_odd`.
- `glsl.tex:95-106` (`prop:sl-not-accep-power-map`): `isAcceptable_sl_one`,
  `surjective_pow_of_isAlgClosed`, `isAcceptable_gl_of_sl_of_power_bijective`,
  `not_isAcceptable_sl_of_power_bijective`, `not_isAcceptable_sl`.
- `glsl.tex:107-109`: `isAcceptable_sl_one`, `surjective_pow_of_isAlgClosed`,
  `isAcceptable_gl_of_sl_of_coprime_card`, `not_isAcceptable_sl`.
- `glsl.tex:110-129` (`prop:sl4q-not-acc`): `not_isAcceptable_sl_ge_four`.

## Formalization notes

- At `n = 1`, `GL(1, K) ≃* Kˣ` is abelian and `SL(1, K)` is trivial, so both are acceptable; see
  `isAcceptable_gl_one`, `isAcceptable_sl_one`, and `Papers/arxiv-2303.01133/README.md`.
- The paper's proofs of Lemma 4.1 and Corollary 4.4 use `-1` (which equals `1` in characteristic
  `2`); our proofs choose a finite-order unit `u` via `exists_isOfFinOrder_pow_ne_one` and work in
  every prime characteristic `p`, including `p = 2`.
- Over an algebraically closed field `K` of prime characteristic `p`, the power map `x ↦ x ^ n` is
  always surjective for `0 < n` (`surjective_pow_of_isAlgClosed`), though it is bijective only
  when `n` is a power of `p` (whereas on a finite field `𝔽_q` it is bijective whenever
  `Nat.Coprime (q - 1) n`). Moreover, in the proof of Proposition 4.5 (`glsl.tex:102`), the
  scaling factor requires the inverse `ψ_n⁻¹(det φ_i(x))⁻¹` so that the determinant becomes `1`.
  Thus `not_isAcceptable_sl` establishes unconditional non-acceptability of `SL(n, K)` for all
  `n ≥ 2`, while `isAcceptable_gl_of_sl_of_power_bijective`,
  `not_isAcceptable_sl_of_power_bijective`, and `isAcceptable_gl_of_sl_of_coprime_card` formalize
  the paper's exact reduction mechanisms.
-/

public section

namespace Papers.arxiv_2303_01133

open scoped Matrix

section BlockDiagonalLast

private def blockLast {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (α : R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  (Matrix.fromBlocks A 0 0 (α • (1 : Matrix (Fin 1) (Fin 1) R))).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

private theorem blockLast_one {R : Type*} [CommRing R] {n : ℕ} :
    blockLast (1 : Matrix (Fin n) (Fin n) R) (1 : R) = 1 := by
  simp [blockLast, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

private theorem blockLast_mul {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (α β : R) :
    blockLast A α * blockLast B β = blockLast (A * B) (α * β) := by
  rw [blockLast, blockLast, blockLast, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_smul, smul_smul, mul_comm]

private theorem blockLast_pow {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (α : R) (k : ℕ) :
    blockLast A α ^ k = blockLast (A ^ k) (α ^ k) := by
  induction k with
  | zero => simp [blockLast_one]
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, blockLast_mul]

private theorem blockLast_det {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (α : R) :
    (blockLast A α).det = A.det * α := by
  rw [blockLast, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_smul, Matrix.det_one]
  simp

private theorem blockLast_injective {R : Type*} [CommRing R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} {α β : R}
    (h : blockLast A α = blockLast B β) : A = B ∧ α = β := by
  have hsub : Matrix.fromBlocks A 0 0 (α • (1 : Matrix (Fin 1) (Fin 1) R)) =
      Matrix.fromBlocks B 0 0 (β • (1 : Matrix (Fin 1) (Fin 1) R)) := by
    have h1 := congrArg (fun M ↦ M.submatrix finSumFinEquiv finSumFinEquiv) h
    simpa [blockLast, Matrix.submatrix_submatrix] using h1
  constructor
  · ext i j
    have hij := congrFun (congrFun hsub (Sum.inl i)) (Sum.inl j)
    simpa using hij
  · have h0 := congrFun (congrFun hsub (Sum.inr 0)) (Sum.inr 0)
    simpa using h0

private def blockLastGL {R : Type*} [CommRing R] {n : ℕ}
    (A : GL (Fin n) R) (α : Rˣ) : GL (Fin (n + 1)) R where
  val := blockLast (A : Matrix (Fin n) (Fin n) R) (α : R)
  inv := blockLast ((A⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) ((α⁻¹ : Rˣ) : R)
  val_inv := by
    rw [blockLast_mul]
    have hA : (A : Matrix (Fin n) (Fin n) R) *
        ((A⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 := Units.mul_inv A
    rw [hA, Units.mul_inv, blockLast_one]
  inv_val := by
    rw [blockLast_mul]
    have hA : ((A⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *
        (A : Matrix (Fin n) (Fin n) R) = 1 := Units.inv_mul A
    rw [hA, Units.inv_mul, blockLast_one]

private theorem exists_eq_blockLast_of_comm {K : Type*} [Field K] {n : ℕ}
    {s t : K} (hst : s ≠ t) {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hcomm : blockLast (s • (1 : Matrix (Fin n) (Fin n) K)) t * M =
      M * blockLast (s • (1 : Matrix (Fin n) (Fin n) K)) t) :
    ∃ (A : Matrix (Fin n) (Fin n) K) (α : K), M = blockLast A α := by
  let M' : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) K :=
    M.submatrix finSumFinEquiv finSumFinEquiv
  let D : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) K :=
    Matrix.fromBlocks (s • (1 : Matrix (Fin n) (Fin n) K)) 0 0
      (t • (1 : Matrix (Fin 1) (Fin 1) K))
  have hcomm' : D * M' = M' * D := by
    have hD : (blockLast (s • (1 : Matrix (Fin n) (Fin n) K)) t).submatrix
        finSumFinEquiv finSumFinEquiv = D := by
      simp [blockLast, D, Matrix.submatrix_submatrix]
    calc
      D * M' = (blockLast (s • (1 : Matrix (Fin n) (Fin n) K)) t).submatrix
          finSumFinEquiv finSumFinEquiv * M.submatrix finSumFinEquiv finSumFinEquiv := by
        rw [hD]
      _ = (blockLast (s • (1 : Matrix (Fin n) (Fin n) K)) t * M).submatrix
          finSumFinEquiv finSumFinEquiv := Matrix.submatrix_mul_equiv _ _ _ _ _
      _ = (M * blockLast (s • (1 : Matrix (Fin n) (Fin n) K)) t).submatrix
          finSumFinEquiv finSumFinEquiv := by rw [hcomm]
      _ = M.submatrix finSumFinEquiv finSumFinEquiv *
          (blockLast (s • (1 : Matrix (Fin n) (Fin n) K)) t).submatrix
          finSumFinEquiv finSumFinEquiv := (Matrix.submatrix_mul_equiv _ _ _ _ _).symm
      _ = M' * D := by rw [hD]
  have hM' : M' = Matrix.fromBlocks M'.toBlocks₁₁ M'.toBlocks₁₂ M'.toBlocks₂₁ M'.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks M').symm
  rw [hM'] at hcomm'
  simp only [D, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at hcomm'
  have h12 : M'.toBlocks₁₂ = 0 := by
    have heq : s • M'.toBlocks₁₂ = t • M'.toBlocks₁₂ := by
      ext i j
      have hij := congrFun (congrFun hcomm' (Sum.inl i)) (Sum.inr j)
      simpa using hij
    have hsub : (s - t) • M'.toBlocks₁₂ = 0 := by
      rw [sub_smul, heq, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hst)
  have h21 : M'.toBlocks₂₁ = 0 := by
    have heq : t • M'.toBlocks₂₁ = s • M'.toBlocks₂₁ := by
      ext i j
      have hij := congrFun (congrFun hcomm' (Sum.inr i)) (Sum.inl j)
      simpa using hij
    have hsub : (t - s) • M'.toBlocks₂₁ = 0 := by
      rw [sub_smul, heq, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hst.symm)
  have h22 : M'.toBlocks₂₂ = M'.toBlocks₂₂ 0 0 • (1 : Matrix (Fin 1) (Fin 1) K) := by
    ext i j
    simp [Fin.eq_zero i, Fin.eq_zero j]
  refine ⟨M'.toBlocks₁₁, M'.toBlocks₂₂ 0 0, ?_⟩
  rw [blockLast, ← h12, ← h21, ← h22, ← hM']
  simp [M', Matrix.submatrix_submatrix]

end BlockDiagonalLast

section GeneralLinearGroups

/-- **Lemma 4.1** (`lem:gl-smaller-case`, `glsl.tex:2-4`): over an algebraically closed field `K`
of prime characteristic `p`, if `GL(n + 1, K)` is acceptable then `GL(n, K)` is acceptable. -/
theorem isAcceptable_gl_of_succ
    {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] (n : ℕ)
    (h : IsAcceptable (GL (Fin (n + 1)) K)) :
    IsAcceptable (GL (Fin n) K) := by
  obtain ⟨u, hu_fin, hu_ne1⟩ := exists_isOfFinOrder_pow_ne_one K (m := 1) (by omega)
  have hu_ne : (1 : K) ≠ (u : K) := by
    intro heq
    apply hu_ne1
    rw [pow_one]
    exact Units.ext heq.symm
  let a : GL (Fin (n + 1)) K := blockLastGL 1 u
  have ha_fin : IsOfFinOrder a := by
    obtain ⟨k, hk_pos, hk_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hu_fin
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨k, hk_pos, ?_⟩
    apply Units.ext
    change blockLast (1 : Matrix (Fin n) (Fin n) K) (u : K) ^ k = 1
    rw [blockLast_pow, one_pow]
    have huk : (u : K) ^ k = 1 := by
      simpa using congrArg Units.val hk_pow
    rw [huk, blockLast_one]
  have hcent_acc : IsAcceptable (Subgroup.centralizer ({a} : Set (GL (Fin (n + 1)) K))) :=
    isAcceptable_centralizer_of_isOfFinOrder h ha_fin
  let φ : GL (Fin n) K × Kˣ →* Subgroup.centralizer ({a} : Set (GL (Fin (n + 1)) K)) :=
    { toFun := fun q ↦
        ⟨blockLastGL q.1 q.2, by
          intro x hx
          rcases Set.mem_singleton_iff.mp hx with rfl
          apply Units.ext
          change blockLast (1 : Matrix (Fin n) (Fin n) K) (u : K) *
              blockLast (q.1 : Matrix (Fin n) (Fin n) K) (q.2 : K) =
            blockLast (q.1 : Matrix (Fin n) (Fin n) K) (q.2 : K) *
              blockLast (1 : Matrix (Fin n) (Fin n) K) (u : K)
          rw [blockLast_mul, blockLast_mul, Matrix.one_mul, Matrix.mul_one, mul_comm]⟩
      map_one' := by
        apply Subtype.ext
        apply Units.ext
        exact blockLast_one
      map_mul' := fun q₁ q₂ ↦ by
        apply Subtype.ext
        apply Units.ext
        change blockLast ((q₁.1 * q₂.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
            ((q₁.2 * q₂.2 : Kˣ) : K) =
          blockLast (q₁.1 : Matrix (Fin n) (Fin n) K) (q₁.2 : K) *
            blockLast (q₂.1 : Matrix (Fin n) (Fin n) K) (q₂.2 : K)
        rw [blockLast_mul]
        rfl }
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro q₁ q₂ hq
      have hval : blockLast (q₁.1 : Matrix (Fin n) (Fin n) K) (q₁.2 : K) =
          blockLast (q₂.1 : Matrix (Fin n) (Fin n) K) (q₂.2 : K) :=
        congrArg (fun g : Subgroup.centralizer ({a} : Set (GL (Fin (n + 1)) K)) ↦
          ((g : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K)) hq
      obtain ⟨hA, hα⟩ := blockLast_injective hval
      exact Prod.ext (Units.ext hA) (Units.ext hα)
    · rintro ⟨g, hg⟩
      have hcomm_gl : a * g = g * a := hg a rfl
      have hcomm : blockLast ((1 : K) • (1 : Matrix (Fin n) (Fin n) K)) (u : K) *
          (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
          (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *
          blockLast ((1 : K) • (1 : Matrix (Fin n) (Fin n) K)) (u : K) := by
        have h1 := congrArg Units.val hcomm_gl
        simpa [a, blockLastGL] using h1
      obtain ⟨A, α, hM⟩ := exists_eq_blockLast_of_comm hu_ne hcomm
      have hdet_ne : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K).det ≠ 0 :=
        (Matrix.GeneralLinearGroup.det g).ne_zero
      rw [hM, blockLast_det] at hdet_ne
      have hA_det : A.det ≠ 0 := left_ne_zero_of_mul hdet_ne
      have hα_ne : α ≠ 0 := right_ne_zero_of_mul hdet_ne
      refine ⟨(Matrix.nonsingInvUnit A (isUnit_iff_ne_zero.mpr hA_det), Units.mk0 α hα_ne), ?_⟩
      apply Subtype.ext
      apply Units.ext
      exact hM.symm
  have hprod : IsAcceptable (GL (Fin n) K × Kˣ) :=
    (isAcceptable_iff_of_mulEquiv (MulEquiv.ofBijective φ hφ_bij)).mpr hcent_acc
  exact (isAcceptable_prod_iff.mp hprod).1

/-- **Proposition 4.2** (`prop:gl2-not-acc`, `glsl.tex:20-22`): over any algebraically closed field
`K` of prime characteristic `p`, `GL(2, K)` is not acceptable. -/
theorem not_isAcceptable_gl_two
    {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] :
    ¬ IsAcceptable (GL (Fin 2) K) := by
  let N : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hN0 : N ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [N] at h01
  have hN2 : N * N = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply]
  obtain ⟨b, hlin, hsq⟩ := exists_not_in_primeSubfield_of_isAlgClosed K
  have htop : ¬ IsAcceptable (⊤ : Subgroup (GL (Fin 2) K)) := by
    refine not_isAcceptable_subgroup_gl_of_sq_zero (⊤ : Subgroup (GL (Fin 2) K))
      N hN0 hN2 1 b hlin hsq ?_ ?_
    · intro c _
      let u : GL (Fin 2) K :=
        { val := 1 + c • N
          inv := 1 + (-c) • N
          val_inv := by
            simp [mul_add, add_mul, hN2]
          inv_val := by
            simp [mul_add, add_mul, hN2] }
      exact ⟨⟨u, trivial⟩, rfl⟩
    · intro c₁ c₂ _ _ hc₁ hc₂ g₁ g₂ hg₁ hg₂
      let P : GL (Fin 2) K :=
        { val := Matrix.diagonal ![c₂ / c₁, 1]
          inv := Matrix.diagonal ![c₁ / c₂, 1]
          val_inv := by
            rw [Matrix.diagonal_mul_diagonal]
            ext i j
            fin_cases i <;> fin_cases j <;> simp [mul_comm, hc₁, hc₂]
          inv_val := by
            rw [Matrix.diagonal_mul_diagonal]
            ext i j
            fin_cases i <;> fin_cases j <;> simp [hc₁, hc₂] }
      rw [isConj_iff]
      refine ⟨⟨P, trivial⟩, ?_⟩
      apply Subtype.ext
      apply Units.ext
      have hmul : (P : Matrix (Fin 2) (Fin 2) K) * (1 + c₁ • N) *
          ((P⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = 1 + c₂ • N := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [P, N, Matrix.mul_apply, Fin.sum_univ_two, hc₁, hc₂]
      change (P : Matrix (Fin 2) (Fin 2) K) * ((g₁ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
          ((P⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
          ((g₂ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
      rw [hg₁, hg₂, hmul]
  intro hgl
  exact htop ((isAcceptable_iff_of_mulEquiv (Subgroup.topEquiv (G := GL (Fin 2) K))).mpr hgl)

/-- Counterexample at `n = 1` to the unguarded statement of Theorem 4.3 (`thm:gl-not-acc`,
`glsl.tex:71-73`): `GL(1, R) ≃* Rˣ` is abelian and therefore acceptable over any commutative
ring `R`. -/
theorem isAcceptable_gl_one (R : Type*) [CommRing R] :
    IsAcceptable (GL (Fin 1) R) := by
  let e : GL (Fin 1) R ≃* Rˣ :=
    { toFun := Matrix.GeneralLinearGroup.det
      invFun := fun u ↦
        { val := Matrix.of fun _ _ ↦ (u : R)
          inv := Matrix.of fun _ _ ↦ ((u⁻¹ : Rˣ) : R)
          val_inv := by
            ext i j
            simp [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Matrix.one_apply]
          inv_val := by
            ext i j
            simp [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Matrix.one_apply] }
      left_inv := fun A ↦ by
        apply Units.ext
        ext i j
        simp [Fin.eq_zero i, Fin.eq_zero j, Matrix.GeneralLinearGroup.det]
      right_inv := fun u ↦ by
        apply Units.ext
        simp [Matrix.GeneralLinearGroup.det]
      map_mul' := map_mul Matrix.GeneralLinearGroup.det }
  exact (isAcceptable_iff_of_mulEquiv e).mpr (isAcceptable_of_commGroup Rˣ)

/-- **Repaired Theorem 4.3** (`thm:gl-not-acc`, `glsl.tex:71-73`): over any algebraically closed
field `K` of prime characteristic `p`, `GL(n, K)` is not acceptable for every `n ≥ 2`. -/
theorem not_isAcceptable_gl
    {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsAcceptable (GL (Fin n) K) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact not_isAcceptable_gl_two
      | succ r =>
        intro h
        exact ih (by omega) (isAcceptable_gl_of_succ (r + 2) h)

end GeneralLinearGroups

section SpecialLinearGroups

/-- **Corollary 4.4** (`cor:sl-odd`, `glsl.tex:77-79`): over any algebraically closed field `K` of
prime characteristic `p`, `SL(2n + 1, K)` is not acceptable for every `n ≥ 1`. -/
theorem not_isAcceptable_sl_odd
    {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsAcceptable (Matrix.SpecialLinearGroup (Fin (2 * n + 1)) K) := by
  obtain ⟨u, hu_fin, hu_pow⟩ := exists_isOfFinOrder_pow_ne_one K (m := 2 * n + 1) (by omega)
  let v : Kˣ := (u ^ (2 * n))⁻¹
  have huv : (u : K) ≠ (v : K) := by
    intro heq
    apply hu_pow
    have huv' : u = v := Units.ext heq
    have hmul : u * u ^ (2 * n) = 1 := by
      calc
        u * u ^ (2 * n) = v * u ^ (2 * n) := by rw [huv']
        _ = 1 := inv_mul_cancel (u ^ (2 * n))
    rw [pow_succ']
    exact hmul
  have ha_det : (blockLast ((u : K) • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) K)) (v : K)).det =
      1 := by
    rw [blockLast_det, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    have h1 : (u : K) ^ (2 * n) = ((u ^ (2 * n) : Kˣ) : K) := (Units.val_pow_eq_pow_val u _).symm
    rw [h1]
    exact Units.mul_inv (u ^ (2 * n))
  let a : Matrix.SpecialLinearGroup (Fin (2 * n + 1)) K :=
    ⟨blockLast ((u : K) • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) K)) (v : K), ha_det⟩
  have ha_fin : IsOfFinOrder a := by
    obtain ⟨k, hk_pos, hk_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hu_fin
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨k, hk_pos, ?_⟩
    apply Subtype.ext
    change blockLast ((u : K) • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) K)) (v : K) ^ k = 1
    rw [blockLast_pow, smul_pow, one_pow]
    have huk : (u : K) ^ k = 1 := by simpa using congrArg Units.val hk_pow
    have hvk : (v : K) ^ k = 1 := by
      have hv_pow : v ^ k = 1 := by
        change ((u ^ (2 * n))⁻¹) ^ k = 1
        rw [inv_pow, ← pow_mul, mul_comm (2 * n) k, pow_mul, hk_pow, one_pow, inv_one]
      simpa using congrArg Units.val hv_pow
    rw [huk, one_smul, hvk, blockLast_one]
  intro hsl
  have hcent_acc :
      IsAcceptable (Subgroup.centralizer ({a} :
        Set (Matrix.SpecialLinearGroup (Fin (2 * n + 1)) K))) :=
    isAcceptable_centralizer_of_isOfFinOrder hsl ha_fin
  let φ : GL (Fin (2 * n)) K →*
      Subgroup.centralizer ({a} : Set (Matrix.SpecialLinearGroup (Fin (2 * n + 1)) K)) :=
    { toFun := fun A ↦
        ⟨⟨blockLast (A : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
            (((Matrix.GeneralLinearGroup.det A)⁻¹ : Kˣ) : K), by
            rw [blockLast_det]
            exact Units.mul_inv (Matrix.GeneralLinearGroup.det A)⟩, by
          intro x hx
          rcases Set.mem_singleton_iff.mp hx with rfl
          apply Subtype.ext
          change blockLast ((u : K) • 1) (v : K) *
              blockLast (A : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
                (((Matrix.GeneralLinearGroup.det A)⁻¹ : Kˣ) : K) =
            blockLast (A : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
                (((Matrix.GeneralLinearGroup.det A)⁻¹ : Kˣ) : K) *
              blockLast ((u : K) • 1) (v : K)
          rw [blockLast_mul, blockLast_mul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, mul_comm (v : K)]⟩
      map_one' := by
        apply Subtype.ext
        apply Subtype.ext
        change blockLast (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
          (((Matrix.GeneralLinearGroup.det (1 : GL (Fin (2 * n)) K))⁻¹ : Kˣ) : K) = 1
        simp [blockLast_one]
      map_mul' := fun A B ↦ by
        apply Subtype.ext
        apply Subtype.ext
        change blockLast ((A * B : GL (Fin (2 * n)) K) : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
            (((Matrix.GeneralLinearGroup.det (A * B))⁻¹ : Kˣ) : K) =
          blockLast (A : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
            (((Matrix.GeneralLinearGroup.det A)⁻¹ : Kˣ) : K) *
          blockLast (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
            (((Matrix.GeneralLinearGroup.det B)⁻¹ : Kˣ) : K)
        rw [blockLast_mul, map_mul, mul_inv_rev, mul_comm (Matrix.GeneralLinearGroup.det B)⁻¹]
        rfl }
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro A B hAB
      have hval : blockLast (A : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
            (((Matrix.GeneralLinearGroup.det A)⁻¹ : Kˣ) : K) =
          blockLast (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
            (((Matrix.GeneralLinearGroup.det B)⁻¹ : Kˣ) : K) :=
        congrArg (fun g : Subgroup.centralizer ({a} :
            Set (Matrix.SpecialLinearGroup (Fin (2 * n + 1)) K)) ↦
          ((g : Matrix.SpecialLinearGroup (Fin (2 * n + 1)) K) :
            Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K)) hAB
      exact Units.ext (blockLast_injective hval).1
    · rintro ⟨g, hg⟩
      have hcomm_sl : a * g = g * a := hg a rfl
      have hcomm : blockLast ((u : K) • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) K)) (v : K) *
          (g : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) =
          (g : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) *
          blockLast ((u : K) • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) K)) (v : K) :=
        congrArg Subtype.val hcomm_sl
      obtain ⟨A, α, hM⟩ := exists_eq_blockLast_of_comm huv hcomm
      have hdet1 : A.det * α = 1 := by
        have hg_det : (g : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K).det = 1 := g.2
        rw [hM, blockLast_det] at hg_det
        exact hg_det
      have hA_det : A.det ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hdet1
        exact zero_ne_one hdet1
      let A_gl : GL (Fin (2 * n)) K := Matrix.nonsingInvUnit A (isUnit_iff_ne_zero.mpr hA_det)
      have hα_eq : α = (((Matrix.GeneralLinearGroup.det A_gl)⁻¹ : Kˣ) : K) := by
        have hdetA : (Matrix.GeneralLinearGroup.det A_gl : K) = A.det := rfl
        have hmul : A.det * (((Matrix.GeneralLinearGroup.det A_gl)⁻¹ : Kˣ) : K) = 1 := by
          rw [← hdetA]
          exact Units.mul_inv (Matrix.GeneralLinearGroup.det A_gl)
        exact mul_left_cancel₀ hA_det (hdet1.trans hmul.symm)
      refine ⟨A_gl, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change blockLast A (((Matrix.GeneralLinearGroup.det A_gl)⁻¹ : Kˣ) : K) =
        (g : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K)
      rw [← hα_eq, hM]
  have hgl : IsAcceptable (GL (Fin (2 * n)) K) :=
    (isAcceptable_iff_of_mulEquiv (MulEquiv.ofBijective φ hφ_bij)).mpr hcent_acc
  exact not_isAcceptable_gl (by omega : 2 ≤ 2 * n) hgl

/-- Counterexample at `n = 1` to the unguarded statements of Proposition 4.5
(`prop:sl-not-accep-power-map`, `glsl.tex:95-97`) and its unnumbered corollary (`glsl.tex:107-109`):
`SL(1, R)` is trivial (subsingleton) and therefore acceptable over any commutative ring `R`. -/
theorem isAcceptable_sl_one (R : Type*) [CommRing R] :
    IsAcceptable (Matrix.SpecialLinearGroup (Fin 1) R) := by
  have _ : Subsingleton (Matrix.SpecialLinearGroup (Fin 1) R) := by
    refine ⟨fun A B ↦ ?_⟩
    apply Subtype.ext
    ext i j
    have hA : (A : Matrix (Fin 1) (Fin 1) R) 0 0 = 1 := by
      simpa [Matrix.det_fin_one] using A.2
    have hB : (B : Matrix (Fin 1) (Fin 1) R) 0 0 = 1 := by
      simpa [Matrix.det_fin_one] using B.2
    simp [Fin.eq_zero i, Fin.eq_zero j, hA, hB]
  exact isAcceptable_of_subsingleton (Matrix.SpecialLinearGroup (Fin 1) R)

/-- Over any algebraically closed field `K`, the `n`-th power map `x ↦ x ^ n` is surjective for
every `0 < n`. -/
theorem surjective_pow_of_isAlgClosed
    {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} (hn : 0 < n) :
    Function.Surjective (fun x : K ↦ x ^ n) :=
  fun y ↦ IsAlgClosed.exists_pow_nat_eq y hn

/-- General bijective power-map reduction underlying Proposition 4.5 (`glsl.tex:98-106`):
over any field `K`, if the `n`-th power map `x ↦ x ^ n` is bijective on `K` and `SL(n, K)` is
acceptable, then `GL(n, K)` is acceptable. -/
theorem isAcceptable_gl_of_sl_of_power_bijective
    {K : Type*} [Field K] (n : ℕ)
    (hbij : Function.Bijective (fun x : K ↦ x ^ n))
    (hsl : IsAcceptable (Matrix.SpecialLinearGroup (Fin n) K)) :
    IsAcceptable (GL (Fin n) K) := by
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    have h01 : (0 : K) = 1 := hbij.1 (by simp)
    exact zero_ne_one h01
  let eK : K ≃ K := Equiv.ofBijective (fun x : K ↦ x ^ n) hbij
  have heK_ne : ∀ u : Kˣ, eK.symm (u : K) ≠ 0 := by
    intro u h0
    have h1 : (eK.symm (u : K)) ^ n = (u : K) := eK.apply_symm_apply (u : K)
    rw [h0, zero_pow hn0] at h1
    exact u.ne_zero h1.symm
  let ψ : Kˣ ≃* Kˣ :=
    { toFun := fun u ↦ u ^ n
      invFun := fun u ↦ Units.mk0 (eK.symm (u : K)) (heK_ne u)
      left_inv := fun u ↦ by
        apply Units.ext
        change eK.symm (eK (u : K)) = (u : K)
        exact eK.symm_apply_apply (u : K)
      right_inv := fun u ↦ by
        apply Units.ext
        change (eK.symm (u : K)) ^ n = (u : K)
        exact eK.apply_symm_apply (u : K)
      map_mul' := fun u v ↦ mul_pow u v n }
  let scale : GL (Fin n) K →* Kˣ :=
    { toFun := fun A ↦ (ψ.symm (Matrix.GeneralLinearGroup.det A))⁻¹
      map_one' := by simp
      map_mul' := fun A B ↦ by
        simp only [map_mul, mul_inv_rev]
        exact mul_comm _ _ }
  let normalize : GL (Fin n) K →* Matrix.SpecialLinearGroup (Fin n) K :=
    { toFun := fun A ↦
        ⟨(scale A : K) • (A : Matrix (Fin n) (Fin n) K), by
          rw [Matrix.det_smul, Fintype.card_fin]
          have hpow : (scale A : K) ^ n = (((Matrix.GeneralLinearGroup.det A)⁻¹ : Kˣ) : K) := by
            have h1 : (scale A) ^ n = (Matrix.GeneralLinearGroup.det A)⁻¹ := by
              change ((ψ.symm (Matrix.GeneralLinearGroup.det A))⁻¹) ^ n = _
              rw [inv_pow]
              exact congrArg Inv.inv (ψ.apply_symm_apply (Matrix.GeneralLinearGroup.det A))
            simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
          rw [hpow]
          exact Units.inv_mul (Matrix.GeneralLinearGroup.det A)⟩
      map_one' := by
        apply Subtype.ext
        simp [scale]
      map_mul' := fun A B ↦ by
        apply Subtype.ext
        change (scale (A * B) : K) • ((A : Matrix (Fin n) (Fin n) K) *
            (B : Matrix (Fin n) (Fin n) K)) =
          ((scale A : K) • (A : Matrix (Fin n) (Fin n) K)) *
            ((scale B : K) • (B : Matrix (Fin n) (Fin n) K))
        rw [map_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] }
  rw [isAcceptable_def]
  intro H _ _ φ₁ φ₂ hec
  have hec_sl : IsElementConjugate (normalize.comp φ₁) (normalize.comp φ₂) :=
    hec.map_comp normalize
  obtain ⟨P, hP⟩ :=
    (isGloballyConjugate_iff _ _).mp (hsl.isGloballyConjugate_of_finite hec_sl)
  rw [isGloballyConjugate_iff]
  let P_gl : GL (Fin n) K := Matrix.SpecialLinearGroup.toGL P
  refine ⟨P_gl, fun h ↦ ?_⟩
  have hdet_eq : Matrix.GeneralLinearGroup.det (φ₁ h) = Matrix.GeneralLinearGroup.det (φ₂ h) := by
    obtain ⟨g, hg⟩ := (isElementConjugate_iff φ₁ φ₂).mp hec h
    have h1 := congrArg Matrix.GeneralLinearGroup.det hg
    simp only [map_mul, map_inv] at h1
    rw [mul_comm (Matrix.GeneralLinearGroup.det g), mul_inv_cancel_right] at h1
    exact h1
  have hscale_eq : scale (φ₁ h) = scale (φ₂ h) := by
    simp only [scale, MonoidHom.coe_mk, OneHom.coe_mk, hdet_eq]
  have hPh : (P : Matrix (Fin n) (Fin n) K) * ((scale (φ₁ h) : K) •
      (φ₁ h : Matrix (Fin n) (Fin n) K)) * ((P⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) =
      (scale (φ₂ h) : K) • (φ₂ h : Matrix (Fin n) (Fin n) K) :=
    congrArg Subtype.val (hP h)
  have hP_val : (P_gl : Matrix (Fin n) (Fin n) K) = (P : Matrix (Fin n) (Fin n) K) := rfl
  have hPinv_val : ((P_gl⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((P⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    change ((Matrix.SpecialLinearGroup.toGL P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = _
    rfl
  rw [← hscale_eq, Matrix.mul_smul, Matrix.smul_mul, ← hP_val, ← hPinv_val] at hPh
  have hmat := smul_right_injective (Matrix (Fin n) (Fin n) K) (scale (φ₁ h)).ne_zero hPh
  exact Units.ext hmat

section BlockDiagonalTwo

private def blockDiag2 {R : Type*} [CommRing R] {m : ℕ}
    (α β : R) (A : Matrix (Fin m) (Fin m) R) : Matrix (Fin (2 + m)) (Fin (2 + m)) R :=
  (Matrix.fromBlocks (Matrix.diagonal ![α, β]) 0 0 A).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

private theorem diagonal_one_two {R : Type*} [CommRing R] :
    Matrix.diagonal ![(1 : R), 1] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem blockDiag2_one {R : Type*} [CommRing R] {m : ℕ} :
    blockDiag2 (1 : R) (1 : R) (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  rw [blockDiag2, diagonal_one_two, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

private theorem blockDiag2_mul {R : Type*} [CommRing R] {m : ℕ}
    (α₁ β₁ α₂ β₂ : R) (A B : Matrix (Fin m) (Fin m) R) :
    blockDiag2 α₁ β₁ A * blockDiag2 α₂ β₂ B = blockDiag2 (α₁ * α₂) (β₁ * β₂) (A * B) := by
  rw [blockDiag2, blockDiag2, blockDiag2, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.diagonal_mul_diagonal]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem blockDiag2_pow {R : Type*} [CommRing R] {m : ℕ}
    (α β : R) (A : Matrix (Fin m) (Fin m) R) (k : ℕ) :
    blockDiag2 α β A ^ k = blockDiag2 (α ^ k) (β ^ k) (A ^ k) := by
  induction k with
  | zero => simp [blockDiag2_one]
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, pow_succ, ih, blockDiag2_mul]

private theorem blockDiag2_det {R : Type*} [CommRing R] {m : ℕ}
    (α β : R) (A : Matrix (Fin m) (Fin m) R) :
    (blockDiag2 α β A).det = α * β * A.det := by
  rw [blockDiag2, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_diagonal, Fin.prod_univ_two]
  rfl

private theorem blockDiag2_injective {R : Type*} [CommRing R] {m : ℕ}
    {α₁ β₁ α₂ β₂ : R} {A B : Matrix (Fin m) (Fin m) R}
    (h : blockDiag2 α₁ β₁ A = blockDiag2 α₂ β₂ B) : α₁ = α₂ ∧ β₁ = β₂ ∧ A = B := by
  have hsub : Matrix.fromBlocks (Matrix.diagonal ![α₁, β₁]) 0 0 A =
      Matrix.fromBlocks (Matrix.diagonal ![α₂, β₂]) 0 0 B := by
    have h1 := congrArg (fun M ↦ M.submatrix finSumFinEquiv finSumFinEquiv) h
    simpa [blockDiag2, Matrix.submatrix_submatrix] using h1
  refine ⟨?_, ?_, ?_⟩
  · have h0 := congrFun (congrFun hsub (Sum.inl 0)) (Sum.inl 0)
    simpa using h0
  · have h1 := congrFun (congrFun hsub (Sum.inl 1)) (Sum.inl 1)
    simpa using h1
  · ext i j
    have hij := congrFun (congrFun hsub (Sum.inr i)) (Sum.inr j)
    simpa using hij

private theorem exists_eq_blockDiag2_of_comm {K : Type*} [Field K] {m : ℕ}
    {u : Kˣ} (hu : u ^ 2 ≠ 1) {M : Matrix (Fin (2 + m)) (Fin (2 + m)) K}
    (hcomm : blockDiag2 (u : K) ((u⁻¹ : Kˣ) : K) (1 : Matrix (Fin m) (Fin m) K) * M =
      M * blockDiag2 (u : K) ((u⁻¹ : Kˣ) : K) (1 : Matrix (Fin m) (Fin m) K)) :
    ∃ (α β : K) (A : Matrix (Fin m) (Fin m) K), M = blockDiag2 α β A := by
  have hu1 : (u : K) ≠ 1 := by
    intro h
    apply hu
    have hu' : u = 1 := Units.ext h
    simp [hu']
  have huinv1 : ((u⁻¹ : Kˣ) : K) ≠ 1 := by
    intro h
    apply hu1
    have hu' : u⁻¹ = 1 := Units.ext h
    simpa using congrArg (fun x : Kˣ ↦ (x⁻¹ : K)) hu'
  have hu_ne : (u : K) ≠ ((u⁻¹ : Kˣ) : K) := by
    intro h
    apply hu
    have hu' : u = u⁻¹ := Units.ext h
    rw [sq]
    conv_rhs => rw [← mul_inv_cancel u]
    rw [← hu']
  let M' : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) K :=
    M.submatrix finSumFinEquiv finSumFinEquiv
  let d : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal ![(u : K), ((u⁻¹ : Kˣ) : K)]
  let D : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) K := Matrix.fromBlocks d 0 0 1
  have hcomm' : D * M' = M' * D := by
    have hD : (blockDiag2 (u : K) ((u⁻¹ : Kˣ) : K) (1 : Matrix (Fin m) (Fin m) K)).submatrix
        finSumFinEquiv finSumFinEquiv = D := by
      simp [blockDiag2, D, d, Matrix.submatrix_submatrix]
    calc
      D * M' = (blockDiag2 (u : K) ((u⁻¹ : Kˣ) : K) (1 : Matrix (Fin m) (Fin m) K)).submatrix
          finSumFinEquiv finSumFinEquiv * M.submatrix finSumFinEquiv finSumFinEquiv := by
        rw [hD]
      _ = (blockDiag2 (u : K) ((u⁻¹ : Kˣ) : K) (1 : Matrix (Fin m) (Fin m) K) * M).submatrix
          finSumFinEquiv finSumFinEquiv := Matrix.submatrix_mul_equiv _ _ _ _ _
      _ = (M * blockDiag2 (u : K) ((u⁻¹ : Kˣ) : K) (1 : Matrix (Fin m) (Fin m) K)).submatrix
          finSumFinEquiv finSumFinEquiv := by rw [hcomm]
      _ = M.submatrix finSumFinEquiv finSumFinEquiv *
          (blockDiag2 (u : K) ((u⁻¹ : Kˣ) : K) (1 : Matrix (Fin m) (Fin m) K)).submatrix
          finSumFinEquiv finSumFinEquiv := (Matrix.submatrix_mul_equiv _ _ _ _ _).symm
      _ = M' * D := by rw [hD]
  have hM' : M' = Matrix.fromBlocks M'.toBlocks₁₁ M'.toBlocks₁₂ M'.toBlocks₂₁ M'.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks M').symm
  rw [hM'] at hcomm'
  simp only [D, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.one_mul, Matrix.mul_one] at hcomm'
  have h12 : M'.toBlocks₁₂ = 0 := by
    ext i j
    have hij := congrFun (congrFun hcomm' (Sum.inl i)) (Sum.inr j)
    fin_cases i
    · have heq : (u : K) * M'.toBlocks₁₂ 0 j = M'.toBlocks₁₂ 0 j := by
        simpa [d, Matrix.mul_apply, Fin.sum_univ_two] using hij
      have hsub : ((u : K) - 1) * M'.toBlocks₁₂ 0 j = 0 := by
        rw [sub_mul, one_mul, heq, sub_self]
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu1)
    · have heq : ((u⁻¹ : Kˣ) : K) * M'.toBlocks₁₂ 1 j = M'.toBlocks₁₂ 1 j := by
        simpa [d, Matrix.mul_apply, Fin.sum_univ_two] using hij
      have hsub : (((u⁻¹ : Kˣ) : K) - 1) * M'.toBlocks₁₂ 1 j = 0 := by
        rw [sub_mul, one_mul, heq, sub_self]
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr huinv1)
  have h21 : M'.toBlocks₂₁ = 0 := by
    ext i j
    have hij := congrFun (congrFun hcomm' (Sum.inr i)) (Sum.inl j)
    fin_cases j
    · have heq : M'.toBlocks₂₁ i 0 = M'.toBlocks₂₁ i 0 * (u : K) := by
        simpa [d, Matrix.mul_apply, Fin.sum_univ_two] using hij
      have hsub : ((u : K) - 1) * M'.toBlocks₂₁ i 0 = 0 := by
        rw [sub_mul, one_mul, mul_comm, ← heq, sub_self]
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu1)
    · have heq : M'.toBlocks₂₁ i 1 = M'.toBlocks₂₁ i 1 * ((u⁻¹ : Kˣ) : K) := by
        simpa [d, Matrix.mul_apply, Fin.sum_univ_two] using hij
      have hsub : (((u⁻¹ : Kˣ) : K) - 1) * M'.toBlocks₂₁ i 1 = 0 := by
        rw [sub_mul, one_mul, mul_comm, ← heq, sub_self]
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr huinv1)
  have h11 : M'.toBlocks₁₁ = Matrix.diagonal ![M'.toBlocks₁₁ 0 0, M'.toBlocks₁₁ 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp
    · have hij := congrFun (congrFun hcomm' (Sum.inl 0)) (Sum.inl 1)
      have heq : (u : K) * M'.toBlocks₁₁ 0 1 = M'.toBlocks₁₁ 0 1 * ((u⁻¹ : Kˣ) : K) := by
        simpa [d, Matrix.mul_apply, Fin.sum_univ_two] using hij
      have hsub : ((u : K) - ((u⁻¹ : Kˣ) : K)) * M'.toBlocks₁₁ 0 1 = 0 := by
        rw [sub_mul, heq, mul_comm (M'.toBlocks₁₁ 0 1), sub_self]
      simpa using (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu_ne)
    · have hij := congrFun (congrFun hcomm' (Sum.inl 1)) (Sum.inl 0)
      have heq : ((u⁻¹ : Kˣ) : K) * M'.toBlocks₁₁ 1 0 = M'.toBlocks₁₁ 1 0 * (u : K) := by
        simpa [d, Matrix.mul_apply, Fin.sum_univ_two] using hij
      have hsub : (((u⁻¹ : Kˣ) : K) - (u : K)) * M'.toBlocks₁₁ 1 0 = 0 := by
        rw [sub_mul, heq, mul_comm (M'.toBlocks₁₁ 1 0), sub_self]
      simpa using (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu_ne.symm)
    · simp
  refine ⟨M'.toBlocks₁₁ 0 0, M'.toBlocks₁₁ 1 1, M'.toBlocks₂₂, ?_⟩
  rw [blockDiag2, ← h11, ← h12, ← h21, ← hM']
  simp [M', Matrix.submatrix_submatrix]

private def slFinCongr {R : Type*} [CommRing R] {m n : ℕ} (h : m = n) :
    Matrix.SpecialLinearGroup (Fin m) R ≃* Matrix.SpecialLinearGroup (Fin n) R where
  toFun A :=
    ⟨(A : Matrix (Fin m) (Fin m) R).submatrix (finCongr h).symm (finCongr h).symm, by
      rw [Matrix.det_submatrix_equiv_self]
      exact A.2⟩
  invFun B :=
    ⟨(B : Matrix (Fin n) (Fin n) R).submatrix (finCongr h) (finCongr h), by
      rw [Matrix.det_submatrix_equiv_self]
      exact B.2⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    simp
  right_inv B := by
    apply Subtype.ext
    ext i j
    simp
  map_mul' A B := by
    apply Subtype.ext
    change ((A : Matrix (Fin m) (Fin m) R) * (B : Matrix (Fin m) (Fin m) R)).submatrix
      (finCongr h).symm (finCongr h).symm =
      (A : Matrix (Fin m) (Fin m) R).submatrix (finCongr h).symm (finCongr h).symm *
      (B : Matrix (Fin m) (Fin m) R).submatrix (finCongr h).symm (finCongr h).symm
    rw [Matrix.submatrix_mul_equiv]

private theorem not_isAcceptable_sl_two_add
    {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsAcceptable (Matrix.SpecialLinearGroup (Fin (2 + m)) K) := by
  obtain ⟨u, hu_fin, hu_sq⟩ := exists_isOfFinOrder_pow_ne_one K (m := 2) (by omega)
  have ha_det : (blockDiag2 (u : K) ((u⁻¹ : Kˣ) : K) (1 : Matrix (Fin m) (Fin m) K)).det = 1 := by
    rw [blockDiag2_det, Matrix.det_one, mul_one]
    exact Units.mul_inv u
  let a : Matrix.SpecialLinearGroup (Fin (2 + m)) K :=
    ⟨blockDiag2 (u : K) ((u⁻¹ : Kˣ) : K) (1 : Matrix (Fin m) (Fin m) K), ha_det⟩
  have ha_fin : IsOfFinOrder a := by
    obtain ⟨k, hk_pos, hk_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hu_fin
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨k, hk_pos, ?_⟩
    apply Subtype.ext
    change blockDiag2 (u : K) ((u⁻¹ : Kˣ) : K) (1 : Matrix (Fin m) (Fin m) K) ^ k = 1
    rw [blockDiag2_pow, one_pow]
    have huk : (u : K) ^ k = 1 := by simpa using congrArg Units.val hk_pow
    have huinvk : ((u⁻¹ : Kˣ) : K) ^ k = 1 := by
      have h1 : (u⁻¹) ^ k = 1 := by rw [inv_pow, hk_pow, inv_one]
      simpa using congrArg Units.val h1
    rw [huk, huinvk, blockDiag2_one]
  intro hsl
  have hcent_acc :
      IsAcceptable (Subgroup.centralizer ({a} :
        Set (Matrix.SpecialLinearGroup (Fin (2 + m)) K))) :=
    isAcceptable_centralizer_of_isOfFinOrder hsl ha_fin
  let φ : Kˣ × GL (Fin m) K →*
      Subgroup.centralizer ({a} : Set (Matrix.SpecialLinearGroup (Fin (2 + m)) K)) :=
    { toFun := fun q ↦
        ⟨⟨blockDiag2 (q.1 : K) (((q.1 * Matrix.GeneralLinearGroup.det q.2)⁻¹ : Kˣ) : K)
            (q.2 : Matrix (Fin m) (Fin m) K), by
            rw [blockDiag2_det]
            have hdet : (Matrix.GeneralLinearGroup.det q.2 : K) =
                (q.2 : Matrix (Fin m) (Fin m) K).det := rfl
            rw [← hdet]
            have h1 : (q.1 : K) * (((q.1 * Matrix.GeneralLinearGroup.det q.2)⁻¹ : Kˣ) : K) *
                (Matrix.GeneralLinearGroup.det q.2 : K) =
              (((q.1 * Matrix.GeneralLinearGroup.det q.2) *
                (q.1 * Matrix.GeneralLinearGroup.det q.2)⁻¹ : Kˣ) : K) := by
              simp only [Units.val_mul]
              ring
            rw [h1, mul_inv_cancel, Units.val_one]⟩, by
          intro x hx
          rcases Set.mem_singleton_iff.mp hx with rfl
          apply Subtype.ext
          change blockDiag2 (u : K) ((u⁻¹ : Kˣ) : K) 1 *
              blockDiag2 (q.1 : K) (((q.1 * Matrix.GeneralLinearGroup.det q.2)⁻¹ : Kˣ) : K)
                (q.2 : Matrix (Fin m) (Fin m) K) =
            blockDiag2 (q.1 : K) (((q.1 * Matrix.GeneralLinearGroup.det q.2)⁻¹ : Kˣ) : K)
                (q.2 : Matrix (Fin m) (Fin m) K) *
              blockDiag2 (u : K) ((u⁻¹ : Kˣ) : K) 1
          rw [blockDiag2_mul, blockDiag2_mul, Matrix.one_mul, Matrix.mul_one,
            mul_comm (u : K), mul_comm ((u⁻¹ : Kˣ) : K)]⟩
      map_one' := by
        apply Subtype.ext
        apply Subtype.ext
        change blockDiag2 ((1 : Kˣ) : K)
          ((((1 : Kˣ) * Matrix.GeneralLinearGroup.det (1 : GL (Fin m) K))⁻¹ : Kˣ) : K)
          (1 : Matrix (Fin m) (Fin m) K) = 1
        simp [blockDiag2_one]
      map_mul' := fun q₁ q₂ ↦ by
        apply Subtype.ext
        apply Subtype.ext
        change blockDiag2 ((q₁.1 * q₂.1 : Kˣ) : K)
            ((((q₁.1 * q₂.1) * Matrix.GeneralLinearGroup.det (q₁.2 * q₂.2))⁻¹ : Kˣ) : K)
            ((q₁.2 * q₂.2 : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
          blockDiag2 (q₁.1 : K) (((q₁.1 * Matrix.GeneralLinearGroup.det q₁.2)⁻¹ : Kˣ) : K)
            (q₁.2 : Matrix (Fin m) (Fin m) K) *
          blockDiag2 (q₂.1 : K) (((q₂.1 * Matrix.GeneralLinearGroup.det q₂.2)⁻¹ : Kˣ) : K)
            (q₂.2 : Matrix (Fin m) (Fin m) K)
        rw [blockDiag2_mul]
        congr 1
        · simp only [map_mul, Units.val_mul, mul_inv_rev]
          ring }
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro q₁ q₂ hq
      have hval : blockDiag2 (q₁.1 : K)
            (((q₁.1 * Matrix.GeneralLinearGroup.det q₁.2)⁻¹ : Kˣ) : K)
            (q₁.2 : Matrix (Fin m) (Fin m) K) =
          blockDiag2 (q₂.1 : K)
            (((q₂.1 * Matrix.GeneralLinearGroup.det q₂.2)⁻¹ : Kˣ) : K)
            (q₂.2 : Matrix (Fin m) (Fin m) K) :=
        congrArg (fun g : Subgroup.centralizer ({a} :
            Set (Matrix.SpecialLinearGroup (Fin (2 + m)) K)) ↦
          ((g : Matrix.SpecialLinearGroup (Fin (2 + m)) K) :
            Matrix (Fin (2 + m)) (Fin (2 + m)) K)) hq
      obtain ⟨hα, -, hA⟩ := blockDiag2_injective hval
      exact Prod.ext (Units.ext hα) (Units.ext hA)
    · rintro ⟨g, hg⟩
      have hcomm_sl : a * g = g * a := hg a rfl
      have hcomm : blockDiag2 (u : K) ((u⁻¹ : Kˣ) : K) (1 : Matrix (Fin m) (Fin m) K) *
          (g : Matrix (Fin (2 + m)) (Fin (2 + m)) K) =
          (g : Matrix (Fin (2 + m)) (Fin (2 + m)) K) *
          blockDiag2 (u : K) ((u⁻¹ : Kˣ) : K) (1 : Matrix (Fin m) (Fin m) K) :=
        congrArg Subtype.val hcomm_sl
      obtain ⟨α, β, A, hM⟩ := exists_eq_blockDiag2_of_comm hu_sq hcomm
      have hdet1 : α * β * A.det = 1 := by
        have hg_det : (g : Matrix (Fin (2 + m)) (Fin (2 + m)) K).det = 1 := g.2
        rw [hM, blockDiag2_det] at hg_det
        exact hg_det
      have hα_ne : α ≠ 0 := by
        intro h0
        rw [h0, zero_mul, zero_mul] at hdet1
        exact zero_ne_one hdet1
      have hA_det : A.det ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hdet1
        exact zero_ne_one hdet1
      let α_u : Kˣ := Units.mk0 α hα_ne
      let A_gl : GL (Fin m) K := Matrix.nonsingInvUnit A (isUnit_iff_ne_zero.mpr hA_det)
      have hβ_eq : β = (((α_u * Matrix.GeneralLinearGroup.det A_gl)⁻¹ : Kˣ) : K) := by
        have hprod_ne : (α_u * Matrix.GeneralLinearGroup.det A_gl : K) ≠ 0 :=
          (α_u * Matrix.GeneralLinearGroup.det A_gl).ne_zero
        have h1 : (α_u * Matrix.GeneralLinearGroup.det A_gl : K) * β = 1 := by
          have hdetA : (Matrix.GeneralLinearGroup.det A_gl : K) = A.det := rfl
          have hαv : (α_u : K) = α := rfl
          rw [hdetA, hαv]
          linear_combination hdet1
        have h2 : (α_u * Matrix.GeneralLinearGroup.det A_gl : K) *
            (((α_u * Matrix.GeneralLinearGroup.det A_gl)⁻¹ : Kˣ) : K) = 1 :=
          Units.mul_inv (α_u * Matrix.GeneralLinearGroup.det A_gl)
        exact mul_left_cancel₀ hprod_ne (h1.trans h2.symm)
      refine ⟨(α_u, A_gl), ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change blockDiag2 α (((α_u * Matrix.GeneralLinearGroup.det A_gl)⁻¹ : Kˣ) : K) A =
        (g : Matrix (Fin (2 + m)) (Fin (2 + m)) K)
      rw [← hβ_eq, hM]
  have hprod : IsAcceptable (Kˣ × GL (Fin m) K) :=
    (isAcceptable_iff_of_mulEquiv (MulEquiv.ofBijective φ hφ_bij)).mpr hcent_acc
  exact not_isAcceptable_gl hm (isAcceptable_prod_iff.mp hprod).2

end BlockDiagonalTwo

/-- **Proposition 4.7** (`prop:sl4q-not-acc`, `glsl.tex:110-112`): over any algebraically closed
field `K` of prime characteristic `p`, `SL(n, K)` is not acceptable for every `n ≥ 4`. -/
theorem not_isAcceptable_sl_ge_four
    {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsAcceptable (Matrix.SpecialLinearGroup (Fin n) K) := by
  have heq : 2 + (n - 2) = n := by omega
  rw [← isAcceptable_iff_of_mulEquiv (slFinCongr (R := K) heq)]
  exact not_isAcceptable_sl_two_add (by omega : 2 ≤ n - 2)

/-- Unified non-acceptability of `SL(n, K)` for all `n ≥ 2` over any algebraically closed field `K`
of prime characteristic `p`.

In particular, Proposition 4.5 (`prop:sl-not-accep-power-map`, `glsl.tex:95-97`) and its unnumbered
corollary (`glsl.tex:107-109`) hold unconditionally for all `n ≥ 2` over `K`: by
`surjective_pow_of_isAlgClosed`, the power map `x ↦ x ^ n` is always surjective on `K` for
`0 < n`, though over an algebraically closed field of prime characteristic `p` it is bijective
only when `n` is a power of `p` (whereas over a finite field `𝔽_q` it is bijective whenever
`Nat.Coprime (q - 1) n`). While `isAcceptable_gl_of_sl_of_power_bijective` and
`isAcceptable_gl_of_sl_of_coprime_card` formalize the paper's exact reduction mechanisms (and
`not_isAcceptable_sl_of_power_bijective` applies the bijective reduction over `K`), combining
`n = 2` (`not_isAcceptable_sl_two`), odd `n ≥ 3` (`not_isAcceptable_sl_odd`), and `n ≥ 4`
(`not_isAcceptable_sl_ge_four`) yields `¬ IsAcceptable (SL (Fin n) K)` for every `n ≥ 2`
(with `isAcceptable_sl_one` showing that `n = 1` is the sole exception). -/
theorem not_isAcceptable_sl
    {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsAcceptable (Matrix.SpecialLinearGroup (Fin n) K) := by
  by_cases h2 : n = 2
  · subst h2
    exact not_isAcceptable_sl_two
  · by_cases h3 : n = 3
    · subst h3
      exact not_isAcceptable_sl_odd (n := 1) (by omega)
    · exact not_isAcceptable_sl_ge_four (by omega)

/-- **Proposition 4.5** (`prop:sl-not-accep-power-map`, `glsl.tex:95-97`, bijective power-map
reduction): over any algebraically closed field `K` of prime characteristic `p`, if `n ≥ 2` and
the power map `x ↦ x ^ n` is bijective on `K`, then `SL(n, K)` is not acceptable (directly
combining `isAcceptable_gl_of_sl_of_power_bijective` with `not_isAcceptable_gl`).

Over an algebraically closed field `K` of prime characteristic `p`, `x ↦ x ^ n` is always
surjective for `0 < n` (`surjective_pow_of_isAlgClosed`), though it is bijective only when `n` is a
power of `p`. Nevertheless, Proposition 4.5 (`prop:sl-not-accep-power-map`, `glsl.tex:95-97`) and
its unnumbered corollary (`glsl.tex:107-109`) hold unconditionally for all `n ≥ 2` by
`not_isAcceptable_sl`, while `isAcceptable_gl_of_sl_of_power_bijective` and
`isAcceptable_gl_of_sl_of_coprime_card` formalize the paper's exact reduction mechanisms (and
`isAcceptable_sl_one` shows that both statements fail at `n = 1`). -/
theorem not_isAcceptable_sl_of_power_bijective
    {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {n : ℕ} (hn : 2 ≤ n) (hbij : Function.Bijective (fun x : K ↦ x ^ n)) :
    ¬ IsAcceptable (Matrix.SpecialLinearGroup (Fin n) K) :=
  fun hsl ↦ not_isAcceptable_gl hn (isAcceptable_gl_of_sl_of_power_bijective n hbij hsl)

/-- **Finite-field coprime power-map reduction** (underlying the unnumbered Corollary at
`glsl.tex:107-109`): over a finite field `K` with `0 < n` and `Nat.Coprime (Fintype.card K - 1) n`,
the power map `x ↦ x ^ n` is bijective on `K`, so acceptability of `SL(n, K)` implies acceptability
of `GL(n, K)`. Over an algebraically closed field of prime characteristic `p`,
`not_isAcceptable_sl` yields `¬ IsAcceptable (SL (Fin n) K)` unconditionally for all `n ≥ 2`. -/
theorem isAcceptable_gl_of_sl_of_coprime_card
    {K : Type*} [Field K] [Fintype K] {n : ℕ} (hn : 0 < n)
    (hcop : Nat.Coprime (Fintype.card K - 1) n)
    (hsl : IsAcceptable (Matrix.SpecialLinearGroup (Fin n) K)) :
    IsAcceptable (GL (Fin n) K) := by
  classical
  have hcard : Fintype.card Kˣ = Fintype.card K - 1 := Fintype.card_units K
  have hbij : Function.Bijective (fun x : K ↦ x ^ n) := by
    rw [← Finite.injective_iff_bijective]
    intro x y hxy
    dsimp only at hxy
    by_cases hx : x = 0
    · subst hx
      have hy0 : y ^ n = 0 := by
        rw [← hxy, zero_pow (Nat.ne_of_gt hn)]
      exact (eq_zero_of_pow_eq_zero hy0).symm
    · by_cases hy : y = 0
      · subst hy
        have hx0 : x ^ n = 0 := by
          rw [hxy, zero_pow (Nat.ne_of_gt hn)]
        exact eq_zero_of_pow_eq_zero hx0
      · set ux : Kˣ := Units.mk0 x hx
        set uy : Kˣ := Units.mk0 y hy
        have hpow : ux ^ n = uy ^ n := Units.ext hxy
        have hcop' : IsCoprime (Fintype.card Kˣ : ℤ) (n : ℤ) := by
          rw [hcard]
          exact hcop.isCoprime
        obtain ⟨a, b, hab⟩ := hcop'
        have hux : ux = (ux ^ n) ^ b := by
          have h1 : ux ^ (Fintype.card Kˣ) = 1 := pow_card_eq_one
          have hz : ux ^ ((Fintype.card Kˣ : ℤ) * a + (n : ℤ) * b) = ux ^ (1 : ℤ) := by
            rw [mul_comm (Fintype.card Kˣ : ℤ) a, mul_comm (n : ℤ) b, hab]
          rw [zpow_one, zpow_add, zpow_mul, zpow_natCast, h1, one_zpow, one_mul, zpow_mul,
            zpow_natCast] at hz
          exact hz.symm
        have huy : uy = (uy ^ n) ^ b := by
          have h1 : uy ^ (Fintype.card Kˣ) = 1 := pow_card_eq_one
          have hz : uy ^ ((Fintype.card Kˣ : ℤ) * a + (n : ℤ) * b) = uy ^ (1 : ℤ) := by
            rw [mul_comm (Fintype.card Kˣ : ℤ) a, mul_comm (n : ℤ) b, hab]
          rw [zpow_one, zpow_add, zpow_mul, zpow_natCast, h1, one_zpow, one_mul, zpow_mul,
            zpow_natCast] at hz
          exact hz.symm
        have heq : ux = uy := by rw [hux, huy, hpow]
        exact congrArg Units.val heq
  exact isAcceptable_gl_of_sl_of_power_bijective n hbij hsl

end SpecialLinearGroups

end Papers.arxiv_2303_01133
