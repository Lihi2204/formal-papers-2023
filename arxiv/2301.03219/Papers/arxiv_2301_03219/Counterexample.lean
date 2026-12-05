module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Krylov, Askar Tuganbaev, "Formal
   Matrix Rings: Isomorphism Problem", arXiv:2301.03219v1, https://arxiv.org/abs/2301.03219v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DualNumber
public import Papers.arxiv_2301_03219.IsomorphismTheorem

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Counterexample to Theorem 3.1.2 for $10 \times 10$ $(s1)$-Formal Matrix Rings

This module constructs an explicit counterexample, under standard Lean axioms, showing that the
converse direction (part 2) of Theorem 3.1.2 in P. A. Krylov and A. A. Tuganbaev, *Formal Matrix
Rings: Isomorphism Problem* (`arXiv:2301.03219v1`), fails for $n = 10$ ($k = 4$ diagonal blocks of
sizes $1, 2, 3, 4$) over the commutative dual-number ring
$R = \mathrm{DualNumber}\,\mathbb{Q} \cong \mathbb{Q}[x]/(x^2)$ with central nilpotent element
$s = \varepsilon = \mathrm{DualNumber.eps} \in P(R)$.

## Main declarations

- `dualNumberEps_mem_primeRadical`, `dualNumberQuotPrimeRadicalEquiv`,
  `isIndecomposableRing_dualNumberQuotPrimeRadical`,
  `dualNumberQuotPrimeRadical_nm_condition`: verification that $R = \mathrm{DualNumber}\,\mathbb{Q}$
  and $s = \mathrm{DualNumber.eps}$ satisfy all hypotheses of Theorem 3.1.1 and Theorem 3.1.2
  ($s \in P(R)$, $s^2 \ne 1$, $s^2 \ne s$, and $R/P(R) \simeq+* \mathbb{Q}$ is indecomposable and
  satisfies the $(n, m)$-condition).
- `ceBlock`, `counterexampleFactorSystem₁`, `counterexampleFactorSystem₂`,
  `counterexample_principalFactorMatrix_eq`: two binary $(\varepsilon, 1)$-factor systems on
  `Fin 10` over `DualNumber ℚ` with block map $b = ![0, 1, 1, 2, 2, 2, 3, 3, 3, 3]$ (arising from
  the two cyclic block orders $0 \to 1 \to 2 \to 3 \to 0$ and $0 \to 2 \to 1 \to 3 \to 0$) whose
  principal factor matrices are identical and already in canonical block form.
- `isEmpty_formalMatrix_ringEquiv_counterexample`: proof that the two formal matrix rings
  $K_1 = M(10, \mathrm{DualNumber}\,\mathbb{Q}, \Sigma_1)$ and
  $K_2 = M(10, \mathrm{DualNumber}\,\mathbb{Q}, \Sigma_2)$ are not ring-isomorphic, because any
  ring isomorphism $K_1 \simeq+* K_2$ is $\mathbb{Q}$-linear and maps $P(K_1)^2$ onto $P(K_2)^2$,
  whereas $\dim_{\mathbb{Q}} P(K_1)^2 = 146 \ne 149 = \dim_{\mathbb{Q}} P(K_2)^2$.
- `theorem_3_1_hypotheses_nonvacuous`, `theorem_3_1_part2_false`: joint satisfaction of all
  standing and local hypotheses of Theorem 3.1 and direct refutation of Theorem 3.1.2.
- `theorem_3_1_part1_hypotheses_nonvacuous`, `theorem_3_1_part2_of_le_two_hypotheses_nonvacuous`:
  joint non-vacuity witnesses for Theorem 3.1.1 (with two distinct isomorphic $10 \times 10$
  binary $(\varepsilon, 1)$-formal matrix rings) and Theorem 3.1.2 for $n \le 2$ / $k \le 2$
  blocks (with a non-trivial $2 \times 2$ binary $(\varepsilon, 1)$-formal matrix ring).

## Source correspondence

- `main.tex` (, lines 138–160):
  - Theorem 3.1.1 non-vacuity witness: `theorem_3_1_part1_hypotheses_nonvacuous`.
  - Theorem 3.1.2 ($n \le 2$ / $k \le 2$) non-vacuity witness:
    `theorem_3_1_part2_of_le_two_hypotheses_nonvacuous`.
  - Theorem 3.1.2 counterexample and refutation ($n = 10, k = 4$): `dualNumberEps_mem_primeRadical`,
    `isIndecomposableRing_dualNumberQuotPrimeRadical`, `dualNumberQuotPrimeRadical_nm_condition`,
    `counterexampleFactorSystem₁`, `counterexampleFactorSystem₂`,
    `counterexample_principalFactorMatrix_eq`, `isEmpty_formalMatrix_ringEquiv_counterexample`,
    `theorem_3_1_hypotheses_nonvacuous`, `theorem_3_1_part2_false`.

## Formalization Notes

Theorem 3.1.2 (`arXiv:2301.03219v1`, lines 146 and 160) asserts that when $s \in P(R)$ satisfies
$s^2 \ne 1$ and $s^2 \ne s$, two $(s1)$-formal matrix rings with the same canonical form of
principal factor matrices must be isomorphic, citing Lemma 4.7 of Chen–Deng–Su (2020) for the
claim that the principal factor matrix uniquely determines all remaining factors. However, without
assuming symmetry ($s_{ijk} = s_{kji}$), the relation $s_{iji} = s$ across distinct diagonal blocks
only constrains the product $s_{ijk} s_{jik} = s$. Consequently, cyclic orientations of $k \ge 3$
blocks yield non-isomorphic $(s1)$-formal matrix rings with the same canonical principal factor
matrix whenever $s \in P(R) \setminus \{0\}$ (even when $s^2 \ne 0$). For $n = 10$ ($k = 4$
blocks of sizes $1, 2, 3, 4$) over $R = \mathrm{DualNumber}\,\mathbb{Q}$ with $s = \varepsilon$,
the two cyclic block orders $0 \to 1 \to 2 \to 3 \to 0$ and $0 \to 2 \to 1 \to 3 \to 0$ give
non-isomorphic $(s1)$-rings with identical canonical principal factor matrices
(`isEmpty_formalMatrix_ringEquiv_counterexample`, `theorem_3_1_part2_false`).
-/

public section

namespace Papers.arxiv_2301_03219

open scoped Matrix

/-! ### 1. Prime Radical and $(n, m)$-Condition for `DualNumber ℚ` -/

/-- `DualNumber.eps` squares to `0`, hence `DualNumber.eps ^ 2 ≠ 1`. -/
theorem dualNumberEps_sq_ne_one : (DualNumber.eps : DualNumber ℚ) ^ 2 ≠ 1 := by
  rw [DualNumber.eps_pow_two]
  exact zero_ne_one

/-- `DualNumber.eps` squares to `0`, hence `DualNumber.eps ^ 2 ≠ DualNumber.eps`. -/
theorem dualNumberEps_sq_ne_self :
    (DualNumber.eps : DualNumber ℚ) ^ 2 ≠ (DualNumber.eps : DualNumber ℚ) := by
  rw [DualNumber.eps_pow_two]
  intro h
  exact zero_ne_one (congrArg TrivSqZeroExt.snd h)

/-- `DualNumber.eps` lies in the prime radical of `DualNumber ℚ` because its square is `0`. -/
theorem dualNumberEps_mem_primeRadical :
    (DualNumber.eps : DualNumber ℚ) ∈ ringPrimeRadical (DualNumber ℚ) := by
  let I : TwoSidedIdeal (DualNumber ℚ) :=
    TwoSidedIdeal.span ({(DualNumber.eps : DualNumber ℚ)} : Set (DualNumber ℚ))
  have hsq : I ^ 2 ≤ ringPrimeRadical (DualNumber ℚ) := by
    rw [sq, TwoSidedIdeal.span_mul_span, TwoSidedIdeal.span_le]
    rintro _ ⟨a, ha, w, b, hb, rfl⟩
    simp only [Set.mem_singleton_iff] at ha hb
    subst ha hb
    rw [mul_right_comm, DualNumber.eps_mul_eps, zero_mul]
    exact (ringPrimeRadical (DualNumber ℚ)).zero_mem
  have hle : I ≤ ringPrimeRadical (DualNumber ℚ) :=
    le_ringPrimeRadical_of_pow_le hsq
  exact hle (TwoSidedIdeal.subset_span rfl)

private def mkDual (a b : ℚ) : DualNumber ℚ :=
  TrivSqZeroExt.inl a + TrivSqZeroExt.inr b

@[simp]
private lemma mkDual_fst (a b : ℚ) : (mkDual a b).fst = a := by
  simp [mkDual]

@[simp]
private lemma mkDual_snd (a b : ℚ) : (mkDual a b).snd = b := by
  simp [mkDual]

private def dualNumberFstRingHom : DualNumber ℚ →+* ℚ where
  toFun := TrivSqZeroExt.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma ringPrimeRadical_dualNumber_eq_ker :
    ringPrimeRadical (DualNumber ℚ) =
      TwoSidedIdeal.ker dualNumberFstRingHom.toNonUnitalRingHom := by
  refine le_antisymm ?_ ?_
  · have hsurj : Function.Surjective dualNumberFstRingHom.toNonUnitalRingHom :=
      fun q ↦ ⟨mkDual q 0, by exact mkDual_fst q 0⟩
    have hmax : (TwoSidedIdeal.ker dualNumberFstRingHom.toNonUnitalRingHom).IsMaximal := by
      rw [TwoSidedIdeal.isMaximal_iff_isSimpleRing_quotient]
      let e := TwoSidedIdeal.quotientKerEquivOfSurjective
        dualNumberFstRingHom.toNonUnitalRingHom hsurj
      have : Nontrivial (DualNumber ℚ ⧸
          TwoSidedIdeal.ker dualNumberFstRingHom.toNonUnitalRingHom) :=
        e.toEquiv.nontrivial
      refine IsSimpleRing.of_eq_bot_or_eq_top fun L ↦ ?_
      rcases (inferInstance : IsSimpleRing ℚ).simple.eq_bot_or_eq_top
        (L.comap e.symm.toNonUnitalRingHom) with hbot | htop
      · left
        rw [← TwoSidedIdeal.map_comap_of_surjective e.symm.toNonUnitalRingHom e.symm.surjective L,
          hbot, TwoSidedIdeal.map_bot]
      · right
        rw [← TwoSidedIdeal.map_comap_of_surjective e.symm.toNonUnitalRingHom e.symm.surjective L,
          htop, TwoSidedIdeal.map_top_of_surjective e.symm.toNonUnitalRingHom e.symm.surjective]
    exact ringPrimeRadical_le_of_isPrime hmax.isPrime
  · intro x hx
    rw [TwoSidedIdeal.mem_ker] at hx
    have hx0 : x.fst = 0 := hx
    have hxeq : x = mkDual x.snd 0 * DualNumber.eps := by
      ext <;> simp [hx0]
    rw [hxeq]
    exact (ringPrimeRadical (DualNumber ℚ)).mul_mem_left _ _ dualNumberEps_mem_primeRadical

/-- Ring isomorphism `(DualNumber ℚ) ⧸ ringPrimeRadical (DualNumber ℚ) ≃+* ℚ`. -/
noncomputable def dualNumberQuotPrimeRadicalEquiv :
    (DualNumber ℚ ⧸ ringPrimeRadical (DualNumber ℚ)) ≃+* ℚ :=
  (TwoSidedIdeal.quotEquivOfEq ringPrimeRadical_dualNumber_eq_ker).trans
    (TwoSidedIdeal.quotientKerEquivOfSurjective
      dualNumberFstRingHom.toNonUnitalRingHom
      fun q ↦ ⟨mkDual q 0, by exact mkDual_fst q 0⟩)

/-- `(DualNumber ℚ) ⧸ ringPrimeRadical (DualNumber ℚ)` is indecomposable. -/
theorem isIndecomposableRing_dualNumberQuotPrimeRadical :
    IsIndecomposableRing (DualNumber ℚ ⧸ ringPrimeRadical (DualNumber ℚ)) :=
  (dualNumberQuotPrimeRadicalEquiv.isIndecomposableRing_iff).mpr (Field.isIndecomposableRing ℚ)

/-- `(DualNumber ℚ) ⧸ ringPrimeRadical (DualNumber ℚ)` satisfies the $(n, m)$-condition. -/
theorem dualNumberQuotPrimeRadical_nm_condition :
    SatisfiesMatrixRankInvariance (DualNumber ℚ ⧸ ringPrimeRadical (DualNumber ℚ)) :=
  RingEquiv.satisfiesMatrixRankInvariance dualNumberQuotPrimeRadicalEquiv.symm
    CommRing.satisfiesMatrixRankInvariance

/-! ### 2. Two Binary $(\varepsilon, 1)$-Factor Systems on `Fin 10` -/

/-- Canonical block assignment $b = ![0, 1, 1, 2, 2, 2, 3, 3, 3, 3]$ on $\mathrm{Fin}\,10$
with block sizes $(1, 2, 3, 4)$. -/
def ceBlock : Fin 10 → Fin 4 :=
  ![0, 1, 1, 2, 2, 2, 3, 3, 3, 3]

private def ceOrder₁ : Fin 4 → Fin 4 :=
  ![0, 1, 2, 3]

private def ceOrder₂ : Fin 4 → Fin 4 :=
  ![0, 2, 1, 3]

private def cyclicFin4 (a b c : Fin 4) : Bool :=
  a == b || b == c || (a < b && b < c) || (b < c && c < a) || (c < a && a < b)

private def cyclicFactor (a b c : Fin 4) : DualNumber ℚ :=
  if cyclicFin4 a b c then 1 else DualNumber.eps

private lemma cyclicFactor_self_left (a c : Fin 4) : cyclicFactor a a c = 1 := by
  simp [cyclicFactor, cyclicFin4]

private lemma cyclicFactor_self_right (a c : Fin 4) : cyclicFactor a c c = 1 := by
  simp [cyclicFactor, cyclicFin4]

private lemma cyclicFactor_aba_eq_eps {a b : Fin 4} (hab : a ≠ b) :
    cyclicFactor a b a = DualNumber.eps := by
  have hfalse : ∀ x y : Fin 4, x ≠ y → cyclicFin4 x y x = false := by decide
  simp [cyclicFactor, hfalse a b hab]

private lemma cyclicFactor_assoc (a b c d : Fin 4) :
    cyclicFactor a b c * cyclicFactor a c d = cyclicFactor a b d * cyclicFactor b c d := by
  have h1 : ∀ x y z w : Fin 4,
      (cyclicFin4 x y z && cyclicFin4 x z w) = (cyclicFin4 x y w && cyclicFin4 y z w) := by
    decide
  have h2 : ∀ x y z w : Fin 4,
      (cyclicFin4 x y z == cyclicFin4 x z w) = (cyclicFin4 x y w == cyclicFin4 y z w) := by
    decide
  have hb1 := h1 a b c d
  have hb2 := h2 a b c d
  dsimp only [cyclicFactor]
  cases hc1 : cyclicFin4 a b c <;> cases hc2 : cyclicFin4 a c d <;>
    cases hc3 : cyclicFin4 a b d <;> cases hc4 : cyclicFin4 b c d <;>
    simp_all [DualNumber.eps_mul_eps]

private def orderedFactorSystem (rk : Fin 4 → Fin 4) :
    FactorSystem (Fin 10) (DualNumber ℚ) where
  s i j k := cyclicFactor (rk (ceBlock i)) (rk (ceBlock j)) (rk (ceBlock k))
  s_mem_center _ _ _ := Subring.mem_center_iff.mpr fun _ ↦ mul_comm _ _
  s_self_left _ _ := cyclicFactor_self_left _ _
  s_self_right _ _ := cyclicFactor_self_right _ _
  s_assoc _ _ _ _ := cyclicFactor_assoc _ _ _ _

private lemma ceOrder₁_injective : Function.Injective ceOrder₁ := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [ceOrder₁]

private lemma ceOrder₂_injective : Function.Injective ceOrder₂ := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [ceOrder₂]

/-- First binary $(\varepsilon, 1)$-factor system $\Sigma_1$ on `Fin 10` over `DualNumber ℚ`,
corresponding to the cyclic block order $0 \to 1 \to 2 \to 3 \to 0$. -/
def counterexampleFactorSystem₁ : FactorSystem (Fin 10) (DualNumber ℚ) :=
  orderedFactorSystem ceOrder₁

/-- Second binary $(\varepsilon, 1)$-factor system $\Sigma_2$ on `Fin 10` over `DualNumber ℚ`,
corresponding to the cyclic block order $0 \to 2 \to 1 \to 3 \to 0$. -/
def counterexampleFactorSystem₂ : FactorSystem (Fin 10) (DualNumber ℚ) :=
  orderedFactorSystem ceOrder₂

private lemma orderedFactorSystem_isBinary (rk : Fin 4 → Fin 4) :
    (orderedFactorSystem rk).IsBinary DualNumber.eps := by
  rw [FactorSystem.isBinary_iff]
  intro i j k
  dsimp only [orderedFactorSystem, cyclicFactor]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `counterexampleFactorSystem₁` is a binary `(DualNumber.eps, 1)`-factor system. -/
theorem counterexampleFactorSystem₁_isBinary :
    counterexampleFactorSystem₁.IsBinary DualNumber.eps :=
  orderedFactorSystem_isBinary ceOrder₁

/-- `counterexampleFactorSystem₂` is a binary `(DualNumber.eps, 1)`-factor system. -/
theorem counterexampleFactorSystem₂_isBinary :
    counterexampleFactorSystem₂.IsBinary DualNumber.eps :=
  orderedFactorSystem_isBinary ceOrder₂

private lemma orderedFactorSystem_principal_apply {rk : Fin 4 → Fin 4}
    (hrk : Function.Injective rk) (i j : Fin 10) :
    (orderedFactorSystem rk).principalFactorMatrix i j =
      if ceBlock i = ceBlock j then 1 else DualNumber.eps := by
  rw [FactorSystem.principalFactorMatrix_apply]
  dsimp only [orderedFactorSystem]
  by_cases hij : ceBlock i = ceBlock j
  · simp [hij, cyclicFactor_self_left]
  · simp [hij, cyclicFactor_aba_eq_eps (hrk.ne hij)]

private lemma orderedFactorSystem_principal_isBlockCanonicalForm {rk : Fin 4 → Fin 4}
    (hrk : Function.Injective rk) :
    IsBlockCanonicalForm (DualNumber.eps : DualNumber ℚ)
      (orderedFactorSystem rk).principalFactorMatrix ceBlock := by
  rw [isBlockCanonicalForm_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ceBlock]
  · intro r
    fin_cases r
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨6, rfl⟩
  · intro i j
    rw [orderedFactorSystem_principal_apply hrk]
    constructor
    · intro hij
      simp [hij]
    · intro hij
      simp [hij]

/-- Both `counterexampleFactorSystem₁` and `counterexampleFactorSystem₂` have the exact same
principal factor matrix, already in canonical block form with block map `ceBlock`. -/
theorem counterexample_principalFactorMatrix_eq :
    counterexampleFactorSystem₁.principalFactorMatrix =
      counterexampleFactorSystem₂.principalFactorMatrix := by
  refine Matrix.ext fun i j ↦ ?_
  dsimp only [counterexampleFactorSystem₁, counterexampleFactorSystem₂]
  rw [orderedFactorSystem_principal_apply ceOrder₁_injective,
    orderedFactorSystem_principal_apply ceOrder₂_injective]

/-- The common principal factor matrix is in canonical block form with block map `ceBlock`. -/
theorem counterexample_isBlockCanonicalForm :
    IsBlockCanonicalForm (DualNumber.eps : DualNumber ℚ)
      counterexampleFactorSystem₁.principalFactorMatrix ceBlock :=
  orderedFactorSystem_principal_isBlockCanonicalForm ceOrder₁_injective

/-! ### 3. Non-Isomorphism via $\dim_{\mathbb{Q}} P(K)^2$ -/

private lemma ringEquiv_map_rat_smul {fs₁ fs₂ : FactorSystem (Fin 10) (DualNumber ℚ)}
    (φ : FormalMatrix (Fin 10) (DualNumber ℚ) fs₁ ≃+* FormalMatrix (Fin 10) (DualNumber ℚ) fs₂)
    (q : ℚ) (A : FormalMatrix (Fin 10) (DualNumber ℚ) fs₁) :
    φ (q • A) = q • φ A := by
  have h1 : ∀ (n : ℕ) (B : FormalMatrix (Fin 10) (DualNumber ℚ) fs₁),
      φ ((n : ℚ) • B) = (n : ℚ) • φ B := by
    intro n B
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, Nat.cast_smul_eq_nsmul]
  have h2 : ∀ (z : ℤ), φ ((z : ℚ) • A) = (z : ℚ) • φ A := by
    intro z
    rw [Int.cast_smul_eq_zsmul, map_zsmul, Int.cast_smul_eq_zsmul]
  have hne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq_num : (q.den : ℚ) * q = (q.num : ℚ) := by
    conv_lhs => arg 2; rw [← Rat.num_div_den q]
    exact mul_div_cancel₀ (q.num : ℚ) hne
  have hden : (q.den : ℚ) • φ (q • A) = (q.den : ℚ) • (q • φ A) := by
    calc
      (q.den : ℚ) • φ (q • A) = φ ((q.den : ℚ) • (q • A)) := (h1 q.den (q • A)).symm
      _ = φ (((q.den : ℚ) * q) • A) := congrArg φ (mul_smul (q.den : ℚ) q A).symm
      _ = φ ((q.num : ℚ) • A) := by rw [hq_num]
      _ = (q.num : ℚ) • φ A := h2 q.num
      _ = ((q.den : ℚ) * q) • φ A := by rw [hq_num]
      _ = (q.den : ℚ) • (q • φ A) := mul_smul (q.den : ℚ) q (φ A)
  calc
    φ (q • A) = (q.den : ℚ)⁻¹ • ((q.den : ℚ) • φ (q • A)) := by
      rw [← mul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = (q.den : ℚ)⁻¹ • ((q.den : ℚ) • (q • φ A)) := by rw [hden]
    _ = q • φ A := by rw [← mul_smul, inv_mul_cancel₀ hne, one_smul]

private def hasCyclicMiddle (rk : Fin 4 → Fin 4) (i j : Fin 10) : Prop :=
  ∃ u : Fin 4, ceBlock i ≠ u ∧ u ≠ ceBlock j ∧
    cyclicFin4 (rk (ceBlock i)) (rk u) (rk (ceBlock j)) = true

private instance decidableHasCyclicMiddle (rk : Fin 4 → Fin 4) (i j : Fin 10) :
    Decidable (hasCyclicMiddle rk i j) :=
  Fintype.decidableExistsFintype

private def radicalSqSubspace (rk : Fin 4 → Fin 4) :
    Submodule ℚ (FormalMatrix (Fin 10) (DualNumber ℚ) (orderedFactorSystem rk)) where
  carrier := {X : FormalMatrix (Fin 10) (DualNumber ℚ) (orderedFactorSystem rk) |
    ∀ i j : Fin 10, ¬ hasCyclicMiddle rk i j → (X.toMatrix i j).fst = 0}
  zero_mem' _ _ _ := by simp
  add_mem' {X Y} hX hY i j h := by
    rw [FormalMatrix.toMatrix_add, Matrix.add_apply]
    simp [hX i j h, hY i j h]
  smul_mem' q {X} hX i j h := by
    rw [FormalMatrix.toMatrix_smul, Matrix.smul_apply]
    simp [hX i j h]

private lemma mem_radicalSqSubspace_iff (rk : Fin 4 → Fin 4)
    (X : FormalMatrix (Fin 10) (DualNumber ℚ) (orderedFactorSystem rk)) :
    X ∈ radicalSqSubspace rk ↔
      ∀ i j : Fin 10, ¬ hasCyclicMiddle rk i j → (X.toMatrix i j).fst = 0 :=
  Iff.rfl

private lemma mem_ringPrimeRadical_orderedFactorSystem_sq_iff {rk : Fin 4 → Fin 4}
    (hrk : Function.Injective rk)
    (X : FormalMatrix (Fin 10) (DualNumber ℚ) (orderedFactorSystem rk)) :
    X ∈ ringPrimeRadical (FormalMatrix (Fin 10) (DualNumber ℚ) (orderedFactorSystem rk)) ^ 2 ↔
      X ∈ radicalSqSubspace rk := by
  let fs := orderedFactorSystem rk
  have hrad : ringPrimeRadical (FormalMatrix (Fin 10) (DualNumber ℚ) fs) =
      blockOffDiagRadical (orderedFactorSystem_isBinary rk) dualNumberEps_mem_primeRadical
        isIndecomposableRing_dualNumberQuotPrimeRadical.1
        (orderedFactorSystem_principal_isBlockCanonicalForm hrk) :=
    ringPrimeRadical_formalMatrix_eq (orderedFactorSystem_isBinary rk)
      dualNumberEps_mem_primeRadical isIndecomposableRing_dualNumberQuotPrimeRadical.1
      (orderedFactorSystem_principal_isBlockCanonicalForm hrk)
  have hmem_rad : ∀ A : FormalMatrix (Fin 10) (DualNumber ℚ) fs,
      A ∈ ringPrimeRadical (FormalMatrix (Fin 10) (DualNumber ℚ) fs) ↔
        ∀ i j : Fin 10, ceBlock i = ceBlock j → (A.toMatrix i j).fst = 0 := by
    intro A
    rw [hrad, mem_blockOffDiagRadical_iff]
    refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
    · have hm := h i j hij
      rw [ringPrimeRadical_dualNumber_eq_ker, TwoSidedIdeal.mem_ker] at hm
      exact hm
    · rw [ringPrimeRadical_dualNumber_eq_ker, TwoSidedIdeal.mem_ker]
      exact h i j hij
  rw [mem_radicalSqSubspace_iff]
  constructor
  · intro hX
    rw [sq] at hX
    refine TwoSidedIdeal.mul_induction_on hX ?_ (fun _ _ _ ↦ by simp)
      (fun (Y Z : FormalMatrix (Fin 10) (DualNumber ℚ) fs) h₁ h₂ i j h ↦ by
        rw [FormalMatrix.toMatrix_add, Matrix.add_apply]
        simp [h₁ i j h, h₂ i j h])
      (fun (Y : FormalMatrix (Fin 10) (DualNumber ℚ) fs) h₁ i j h ↦ by
        rw [FormalMatrix.toMatrix_neg, Matrix.neg_apply]
        simp [h₁ i j h])
    intro A hA B hB i j hno_mid
    rw [FormalMatrix.toMatrix_mul_apply]
    have hA' := (hmem_rad A).mp hA
    have hB' := (hmem_rad B).mp hB
    have hfst_sum :
        ((∑ m : Fin 10, fs.s i m j * A.toMatrix i m * B.toMatrix m j)).fst =
          ∑ m : Fin 10, (fs.s i m j * A.toMatrix i m * B.toMatrix m j).fst :=
      map_sum dualNumberFstRingHom
        (fun m : Fin 10 ↦ fs.s i m j * A.toMatrix i m * B.toMatrix m j) Finset.univ
    rw [hfst_sum]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases him : ceBlock i = ceBlock m
    · have h0 : (A.toMatrix i m).fst = 0 := hA' i m him
      simp [h0]
    · by_cases hmj : ceBlock m = ceBlock j
      · have h0 : (B.toMatrix m j).fst = 0 := hB' m j hmj
        simp [h0]
      · have hnot_cyc : cyclicFin4 (rk (ceBlock i)) (rk (ceBlock m)) (rk (ceBlock j)) = false := by
          cases hc : cyclicFin4 (rk (ceBlock i)) (rk (ceBlock m)) (rk (ceBlock j))
          · rfl
          · exact False.elim (hno_mid ⟨ceBlock m, him, hmj, hc⟩)
        have hs_eps : fs.s i m j = DualNumber.eps := by
          dsimp only [fs, orderedFactorSystem, cyclicFactor]
          simp [hnot_cyc]
        rw [hs_eps]
        simp
  · intro hX
    rw [X.eq_sum_single]
    refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_
    have hsingle_eps : ∀ (p q : Fin 10) (d : ℚ),
        FormalMatrix.single (fs := fs) p q (mkDual 0 d) ∈
          ringPrimeRadical (FormalMatrix (Fin 10) (DualNumber ℚ) fs) ^ 2 := by
      intro p q d
      by_cases hpq : ceBlock p = ceBlock q
      · have hex_m : ∃ m : Fin 10, ceBlock m ≠ ceBlock q := by
          by_cases hq0 : ceBlock q = 0
          · exact ⟨1, by rw [hq0]; decide⟩
          · exact ⟨0, fun h ↦ hq0 h.symm⟩
        obtain ⟨m, hmq⟩ := hex_m
        have h1 : FormalMatrix.single (fs := fs) p m (mkDual d 0) ∈
            ringPrimeRadical (FormalMatrix (Fin 10) (DualNumber ℚ) fs) :=
          (hmem_rad _).mpr fun r c hrc_eq ↦ by
            rw [FormalMatrix.toMatrix_single]
            by_cases hrc : p = r ∧ m = c
            · rcases hrc with ⟨rfl, rfl⟩
              exact False.elim (hmq (hrc_eq.symm.trans hpq))
            · rw [Matrix.single_apply_of_ne _ _ _ _ _ hrc]
              rfl
        have h2 : FormalMatrix.single (fs := fs) m q (1 : DualNumber ℚ) ∈
            ringPrimeRadical (FormalMatrix (Fin 10) (DualNumber ℚ) fs) :=
          (hmem_rad _).mpr fun r c hrc_eq ↦ by
            rw [FormalMatrix.toMatrix_single]
            by_cases hrc : m = r ∧ q = c
            · rcases hrc with ⟨rfl, rfl⟩
              exact False.elim (hmq hrc_eq)
            · rw [Matrix.single_apply_of_ne _ _ _ _ _ hrc]
              rfl
        have hprod : FormalMatrix.single (fs := fs) p m (mkDual d 0) *
            FormalMatrix.single (fs := fs) m q (1 : DualNumber ℚ) =
            FormalMatrix.single (fs := fs) p q (mkDual 0 d) := by
          rw [FormalMatrix.single_mul_single, mul_one]
          congr 1
          have hs_eps : fs.s p m q = DualNumber.eps := by
            dsimp only [fs, orderedFactorSystem]
            rw [hpq]
            exact cyclicFactor_aba_eq_eps (hrk.ne hmq.symm)
          rw [hs_eps]
          ext <;> simp
        rw [← hprod, sq]
        exact TwoSidedIdeal.mul_mem_mul h1 h2
      · have h1 : FormalMatrix.single (fs := fs) p p (mkDual 0 d) ∈
            ringPrimeRadical (FormalMatrix (Fin 10) (DualNumber ℚ) fs) :=
          (hmem_rad _).mpr fun r c _ ↦ by
            rw [FormalMatrix.toMatrix_single]
            by_cases hrc : p = r ∧ p = c
            · rcases hrc with ⟨rfl, rfl⟩
              simp
            · rw [Matrix.single_apply_of_ne _ _ _ _ _ hrc]
              rfl
        have h2 : FormalMatrix.single (fs := fs) p q (1 : DualNumber ℚ) ∈
            ringPrimeRadical (FormalMatrix (Fin 10) (DualNumber ℚ) fs) :=
          (hmem_rad _).mpr fun r c hrc_eq ↦ by
            rw [FormalMatrix.toMatrix_single]
            by_cases hrc : p = r ∧ q = c
            · rcases hrc with ⟨rfl, rfl⟩
              exact False.elim (hpq hrc_eq)
            · rw [Matrix.single_apply_of_ne _ _ _ _ _ hrc]
              rfl
        have hprod : FormalMatrix.single (fs := fs) p p (mkDual 0 d) *
            FormalMatrix.single (fs := fs) p q (1 : DualNumber ℚ) =
            FormalMatrix.single (fs := fs) p q (mkDual 0 d) := by
          rw [FormalMatrix.single_mul_single, mul_one, fs.s_self_left, one_mul]
        rw [← hprod, sq]
        exact TwoSidedIdeal.mul_mem_mul h1 h2
    have hsplit_entry : X.toMatrix i j =
        mkDual (X.toMatrix i j).fst 0 + mkDual 0 (X.toMatrix i j).snd := by
      ext <;> simp
    rw [hsplit_entry, FormalMatrix.single_add]
    refine (ringPrimeRadical (FormalMatrix (Fin 10) (DualNumber ℚ) fs) ^ 2).add_mem ?_
      (hsingle_eps i j (X.toMatrix i j).snd)
    by_cases hmid : hasCyclicMiddle rk i j
    · obtain ⟨u, hiu, huj, hcyc⟩ := hmid
      obtain ⟨m, rfl⟩ : ∃ m : Fin 10, ceBlock m = u := by
        fin_cases u
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨6, rfl⟩
      have h1 : FormalMatrix.single (fs := fs) i m (mkDual (X.toMatrix i j).fst 0) ∈
          ringPrimeRadical (FormalMatrix (Fin 10) (DualNumber ℚ) fs) :=
        (hmem_rad _).mpr fun r c hrc_eq ↦ by
          rw [FormalMatrix.toMatrix_single]
          by_cases hrc : i = r ∧ m = c
          · rcases hrc with ⟨rfl, rfl⟩
            exact False.elim (hiu hrc_eq)
          · rw [Matrix.single_apply_of_ne _ _ _ _ _ hrc]
            rfl
      have h2 : FormalMatrix.single (fs := fs) m j (1 : DualNumber ℚ) ∈
          ringPrimeRadical (FormalMatrix (Fin 10) (DualNumber ℚ) fs) :=
        (hmem_rad _).mpr fun r c hrc_eq ↦ by
          rw [FormalMatrix.toMatrix_single]
          by_cases hrc : m = r ∧ j = c
          · rcases hrc with ⟨rfl, rfl⟩
            exact False.elim (huj hrc_eq)
          · rw [Matrix.single_apply_of_ne _ _ _ _ _ hrc]
            rfl
      have hprod :
          FormalMatrix.single (fs := fs) i m (mkDual (X.toMatrix i j).fst 0) *
            FormalMatrix.single (fs := fs) m j (1 : DualNumber ℚ) =
          FormalMatrix.single (fs := fs) i j (mkDual (X.toMatrix i j).fst 0) := by
        rw [FormalMatrix.single_mul_single, mul_one]
        congr 1
        have hs1 : fs.s i m j = 1 := by
          dsimp only [fs, orderedFactorSystem, cyclicFactor]
          simp [hcyc]
        rw [hs1, one_mul]
      rw [← hprod, sq]
      exact TwoSidedIdeal.mul_mem_mul h1 h2
    · have h0 : (X.toMatrix i j).fst = 0 := hX i j hmid
      rw [h0]
      simp [mkDual]

private noncomputable def radicalSqLinearEquiv (rk : Fin 4 → Fin 4) :
    radicalSqSubspace rk ≃ₗ[ℚ]
      ({p : Fin 10 × Fin 10 // hasCyclicMiddle rk p.1 p.2} → ℚ) × (Fin 10 × Fin 10 → ℚ) where
  toFun X :=
    (fun p ↦ (X.1.toMatrix p.1.1 p.1.2).fst, fun p ↦ (X.1.toMatrix p.1 p.2).snd)
  invFun f :=
    ⟨FormalMatrix.ofMatrix (Matrix.of fun i j ↦
        mkDual (if h : hasCyclicMiddle rk i j then f.1 ⟨(i, j), h⟩ else 0) (f.2 (i, j))),
      (mem_radicalSqSubspace_iff rk _).mpr fun i j h ↦ by
        simp only [FormalMatrix.toMatrix_ofMatrix, Matrix.of_apply, mkDual_fst, h, ↓reduceDIte]⟩
  left_inv X := by
    apply Subtype.ext
    refine FormalMatrix.ext fun i j ↦ TrivSqZeroExt.ext ?_ ?_
    · simp only [FormalMatrix.toMatrix_ofMatrix, Matrix.of_apply, mkDual_fst]
      split_ifs with h
      · rfl
      · exact ((mem_radicalSqSubspace_iff rk _).mp X.2 i j h).symm
    · simp only [FormalMatrix.toMatrix_ofMatrix, Matrix.of_apply, mkDual_snd]
  right_inv f := by
    apply Prod.ext
    · funext p
      simp only [FormalMatrix.toMatrix_ofMatrix, Matrix.of_apply, mkDual_fst]
      split_ifs with h
      · rfl
      · exact absurd p.2 h
    · funext p
      simp only [FormalMatrix.toMatrix_ofMatrix, Matrix.of_apply, mkDual_snd]
  map_add' _ _ :=
    Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
  map_smul' q X :=
    Prod.ext
      (funext fun p ↦ by
        change ((q • X.1).toMatrix p.1.1 p.1.2).fst = q * (X.1.toMatrix p.1.1 p.1.2).fst
        simp)
      (funext fun p ↦ by
        change ((q • X.1).toMatrix p.1 p.2).snd = q * (X.1.toMatrix p.1 p.2).snd
        simp)

private lemma finrank_radicalSqSubspace_one :
    Module.finrank ℚ (radicalSqSubspace ceOrder₁) = 146 := by
  rw [(radicalSqLinearEquiv ceOrder₁).finrank_eq, Module.finrank_prod,
    Module.finrank_pi, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
  have hcard : Fintype.card {p : Fin 10 × Fin 10 // hasCyclicMiddle ceOrder₁ p.1 p.2} = 46 := by
    decide
  rw [hcard]

private lemma finrank_radicalSqSubspace_two :
    Module.finrank ℚ (radicalSqSubspace ceOrder₂) = 149 := by
  rw [(radicalSqLinearEquiv ceOrder₂).finrank_eq, Module.finrank_prod,
    Module.finrank_pi, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
  have hcard : Fintype.card {p : Fin 10 × Fin 10 // hasCyclicMiddle ceOrder₂ p.1 p.2} = 49 := by
    decide
  rw [hcard]

private lemma ringEquiv_mem_ringPrimeRadical_iff {R S : Type*} [Ring R] [Ring S]
    (φ : R ≃+* S) (x : R) :
    x ∈ ringPrimeRadical R ↔ φ x ∈ ringPrimeRadical S := by
  rw [mem_ringPrimeRadical_iff, mem_ringPrimeRadical_iff]
  refine ⟨fun hx Q hQ ↦ ?_, fun hy P hP ↦ ?_⟩
  · have hmem : x ∈ Q.comap φ.toNonUnitalRingHom :=
      hx _
        ((TwoSidedIdeal.comap_isPrime_iff_of_surjective φ.toNonUnitalRingHom φ.surjective).mpr hQ)
    exact (TwoSidedIdeal.mem_comap (f := φ.toNonUnitalRingHom)).mp hmem
  · have hcomap : (P.map φ.toNonUnitalRingHom).comap φ.toNonUnitalRingHom = P := by
      rw [TwoSidedIdeal.comap_map_of_surjective φ.toNonUnitalRingHom φ.surjective, sup_eq_left]
      intro y hy
      rw [TwoSidedIdeal.mem_ker] at hy
      change φ y = 0 at hy
      rw [map_eq_zero_iff φ φ.injective] at hy
      rw [hy]
      exact P.zero_mem
    have hQ : (P.map φ.toNonUnitalRingHom).IsPrime :=
      (TwoSidedIdeal.comap_isPrime_iff_of_surjective φ.toNonUnitalRingHom φ.surjective).mp
        (hcomap.symm ▸ hP)
    have hmem := hy _ hQ
    rw [← hcomap, TwoSidedIdeal.mem_comap]
    exact hmem

private lemma ringEquiv_mem_ringPrimeRadical_sq_of_mem {R S : Type*} [Ring R] [Ring S]
    (φ : R ≃+* S) {x : R} (hx : x ∈ ringPrimeRadical R ^ 2) :
    φ x ∈ ringPrimeRadical S ^ 2 := by
  rw [sq] at hx ⊢
  refine TwoSidedIdeal.mul_induction_on hx ?_ (by simp)
    (fun u v hu hv ↦ by
      rw [map_add]
      exact (ringPrimeRadical S * ringPrimeRadical S).add_mem hu hv)
    (fun u hu ↦ by
      rw [map_neg]
      exact (ringPrimeRadical S * ringPrimeRadical S).neg_mem hu)
  intro a ha b hb
  rw [map_mul]
  exact TwoSidedIdeal.mul_mem_mul ((ringEquiv_mem_ringPrimeRadical_iff φ a).mp ha)
    ((ringEquiv_mem_ringPrimeRadical_iff φ b).mp hb)

private lemma ringEquiv_mem_ringPrimeRadical_sq_iff {R S : Type*} [Ring R] [Ring S]
    (φ : R ≃+* S) (x : R) :
    x ∈ ringPrimeRadical R ^ 2 ↔ φ x ∈ ringPrimeRadical S ^ 2 := by
  refine ⟨ringEquiv_mem_ringPrimeRadical_sq_of_mem φ, fun h ↦ ?_⟩
  simpa using ringEquiv_mem_ringPrimeRadical_sq_of_mem φ.symm h

/-- **Counterexample to Theorem 3.1.2**: the formal matrix rings
`FormalMatrix (Fin 10) (DualNumber ℚ) counterexampleFactorSystem₁` and
`FormalMatrix (Fin 10) (DualNumber ℚ) counterexampleFactorSystem₂` are not ring-isomorphic, even
though `DualNumber.eps ∈ ringPrimeRadical (DualNumber ℚ)`, `DualNumber.eps ^ 2 ≠ 1`,
`DualNumber.eps ^ 2 ≠ DualNumber.eps`, `(DualNumber ℚ) ⧸ ringPrimeRadical (DualNumber ℚ)` is
indecomposable and satisfies the $(n, m)$-condition, and the two rings have identical canonical
principal factor matrices. -/
theorem isEmpty_formalMatrix_ringEquiv_counterexample :
    IsEmpty
      (FormalMatrix (Fin 10) (DualNumber ℚ) counterexampleFactorSystem₁ ≃+*
        FormalMatrix (Fin 10) (DualNumber ℚ) counterexampleFactorSystem₂) := by
  refine ⟨fun φ ↦ ?_⟩
  let ψ : FormalMatrix (Fin 10) (DualNumber ℚ) (orderedFactorSystem ceOrder₁) ≃+*
      FormalMatrix (Fin 10) (DualNumber ℚ) (orderedFactorSystem ceOrder₂) := φ
  let eSub : radicalSqSubspace ceOrder₁ ≃ₗ[ℚ] radicalSqSubspace ceOrder₂ :=
    { toFun := fun X ↦
        ⟨ψ X.1, by
          rw [← mem_ringPrimeRadical_orderedFactorSystem_sq_iff ceOrder₂_injective]
          exact (ringEquiv_mem_ringPrimeRadical_sq_iff ψ X.1).mp
            ((mem_ringPrimeRadical_orderedFactorSystem_sq_iff
              ceOrder₁_injective X.1).mpr X.2)⟩
      invFun := fun Y ↦
        ⟨ψ.symm Y.1, by
          rw [← mem_ringPrimeRadical_orderedFactorSystem_sq_iff ceOrder₁_injective]
          exact (ringEquiv_mem_ringPrimeRadical_sq_iff ψ.symm Y.1).mp
            ((mem_ringPrimeRadical_orderedFactorSystem_sq_iff
              ceOrder₂_injective Y.1).mpr Y.2)⟩
      left_inv := fun X ↦ Subtype.ext (ψ.symm_apply_apply X.1)
      right_inv := fun Y ↦ Subtype.ext (ψ.apply_symm_apply Y.1)
      map_add' := fun X Y ↦ Subtype.ext (map_add ψ X.1 Y.1)
      map_smul' := fun q X ↦ Subtype.ext (ringEquiv_map_rat_smul ψ q X.1) }
  have hdim : Module.finrank ℚ (radicalSqSubspace ceOrder₁) =
      Module.finrank ℚ (radicalSqSubspace ceOrder₂) := eSub.finrank_eq
  rw [finrank_radicalSqSubspace_one, finrank_radicalSqSubspace_two] at hdim
  omega

/-- **Non-vacuity witness for Theorem 3.1**: all standing and local hypotheses of Theorem 3.1
hold simultaneously for `n = 10`, `R = DualNumber ℚ`, `s = DualNumber.eps`, and the binary
factor systems `counterexampleFactorSystem₁` and `counterexampleFactorSystem₂`. -/
theorem theorem_3_1_hypotheses_nonvacuous :
    Nontrivial (DualNumber ℚ) ∧
      2 ≤ 10 ∧
      (DualNumber.eps : DualNumber ℚ) ∈ Subring.center (DualNumber ℚ) ∧
      IsIndecomposableRing (DualNumber ℚ ⧸ ringPrimeRadical (DualNumber ℚ)) ∧
      SatisfiesMatrixRankInvariance (DualNumber ℚ ⧸ ringPrimeRadical (DualNumber ℚ)) ∧
      (DualNumber.eps : DualNumber ℚ) ∈ ringPrimeRadical (DualNumber ℚ) ∧
      (DualNumber.eps : DualNumber ℚ) ^ 2 ≠ 1 ∧
      (DualNumber.eps : DualNumber ℚ) ^ 2 ≠ DualNumber.eps ∧
      counterexampleFactorSystem₁.IsBinary DualNumber.eps ∧
      counterexampleFactorSystem₂.IsBinary DualNumber.eps ∧
      SameCanonicalForm (DualNumber.eps : DualNumber ℚ)
        counterexampleFactorSystem₁.principalFactorMatrix
        counterexampleFactorSystem₂.principalFactorMatrix := by
  have hsame : SameCanonicalForm (DualNumber.eps : DualNumber ℚ)
      counterexampleFactorSystem₁.principalFactorMatrix
      counterexampleFactorSystem₂.principalFactorMatrix := by
    rw [← counterexample_principalFactorMatrix_eq, sameCanonicalForm_def]
    exact ⟨4, ceBlock, Equiv.refl _, Equiv.refl _,
      by simpa using counterexample_isBlockCanonicalForm,
      by simpa using counterexample_isBlockCanonicalForm⟩
  exact ⟨inferInstance, by decide, Subring.mem_center_iff.mpr fun _ ↦ mul_comm _ _,
    isIndecomposableRing_dualNumberQuotPrimeRadical,
    dualNumberQuotPrimeRadical_nm_condition, dualNumberEps_mem_primeRadical,
    dualNumberEps_sq_ne_one, dualNumberEps_sq_ne_self,
    counterexampleFactorSystem₁_isBinary, counterexampleFactorSystem₂_isBinary, hsame⟩

/-- **Direct refutation of Theorem 3.1.2**: the universal converse statement of Theorem 3.1.2
is false under all standing and local hypotheses of the paper, witnessed by the $10 \times 10$
counterexample over `DualNumber ℚ` (`isEmpty_formalMatrix_ringEquiv_counterexample`). -/
theorem theorem_3_1_part2_false :
    ¬ ∀ (n : ℕ) (R : Type) [Ring R] [Nontrivial R] (s : R) (fs₁ fs₂ : FactorSystem (Fin n) R),
      2 ≤ n →
      s ∈ Subring.center R →
      IsIndecomposableRing (R ⧸ ringPrimeRadical R) →
      SatisfiesMatrixRankInvariance (R ⧸ ringPrimeRadical R) →
      s ∈ ringPrimeRadical R →
      s ^ 2 ≠ 1 →
      s ^ 2 ≠ s →
      fs₁.IsBinary s →
      fs₂.IsBinary s →
      SameCanonicalForm s fs₁.principalFactorMatrix fs₂.principalFactorMatrix →
      Nonempty (FormalMatrix (Fin n) R fs₁ ≃+* FormalMatrix (Fin n) R fs₂) := by
  intro h
  obtain ⟨_, hn, hs_center, hind, hnm, hs, hs2_one, hs2_self, hbin₁, hbin₂, hsame⟩ :=
    theorem_3_1_hypotheses_nonvacuous
  rcases h 10 (DualNumber ℚ) DualNumber.eps counterexampleFactorSystem₁ counterexampleFactorSystem₂
    hn hs_center hind hnm hs hs2_one hs2_self hbin₁ hbin₂ hsame with ⟨φ⟩
  exact isEmpty_formalMatrix_ringEquiv_counterexample.false φ

/-- **Joint non-vacuity witness for Theorem 3.1.1**: there exist two distinct binary
$(\varepsilon, 1)$-factor systems on `Fin 10` over `DualNumber ℚ` satisfying all hypotheses of
Theorem 3.1.1 (including `Nonempty (FormalMatrix ... fs₁ ≃+* FormalMatrix ... fs₂)`), with
`fs₁ ≠ fs₂` witnessed by reindexing along `Equiv.swap 0 1`. -/
theorem theorem_3_1_part1_hypotheses_nonvacuous :
    ∃ (fs₁ fs₂ : FactorSystem (Fin 10) (DualNumber ℚ)),
      fs₁ ≠ fs₂ ∧
      IsIndecomposableRing (DualNumber ℚ ⧸ ringPrimeRadical (DualNumber ℚ)) ∧
      SatisfiesMatrixRankInvariance (DualNumber ℚ ⧸ ringPrimeRadical (DualNumber ℚ)) ∧
      (DualNumber.eps : DualNumber ℚ) ∈ ringPrimeRadical (DualNumber ℚ) ∧
      fs₁.IsBinary DualNumber.eps ∧
      fs₂.IsBinary DualNumber.eps ∧
      Nonempty (FormalMatrix (Fin 10) (DualNumber ℚ) fs₁ ≃+*
        FormalMatrix (Fin 10) (DualNumber ℚ) fs₂) := by
  let τ : Equiv.Perm (Fin 10) := Equiv.swap 0 1
  let fs₁ : FactorSystem (Fin 10) (DualNumber ℚ) := counterexampleFactorSystem₁
  let fs₂ : FactorSystem (Fin 10) (DualNumber ℚ) := fs₁.reindex τ
  have hne : fs₁ ≠ fs₂ := by
    intro h
    have hs_eq : fs₁.s 0 2 0 = fs₂.s 0 2 0 := by rw [h]
    have h1 : fs₁.s 0 2 0 = DualNumber.eps := by
      dsimp only [fs₁, counterexampleFactorSystem₁, orderedFactorSystem, ceBlock, ceOrder₁]
      exact cyclicFactor_aba_eq_eps (by decide)
    have h2 : fs₂.s 0 2 0 = 1 := by
      have hswap : (Equiv.swap (0 : Fin 10) 1) 2 = 2 := by decide
      dsimp only [fs₂, fs₁, counterexampleFactorSystem₁, orderedFactorSystem, ceOrder₁, τ]
      rw [FactorSystem.reindex_s, hswap]
      change cyclicFactor (ceBlock 1) (ceBlock 2) (ceBlock 1) = 1
      have hb12 : ceBlock 1 = ceBlock 2 := by decide
      rw [hb12]
      exact cyclicFactor_self_left (ceBlock 2) (ceBlock 2)
    have heps1 : (DualNumber.eps : DualNumber ℚ) = 1 := h1.symm.trans (hs_eq.trans h2)
    exact zero_ne_one (congrArg TrivSqZeroExt.fst heps1)
  have hbin₂ : fs₂.IsBinary DualNumber.eps :=
    (FactorSystem.isBinary_reindex τ DualNumber.eps fs₁).mpr counterexampleFactorSystem₁_isBinary
  exact ⟨fs₁, fs₂, hne, isIndecomposableRing_dualNumberQuotPrimeRadical,
    dualNumberQuotPrimeRadical_nm_condition, dualNumberEps_mem_primeRadical,
    counterexampleFactorSystem₁_isBinary, hbin₂, ⟨FormalMatrix.reindexRingEquiv τ fs₁⟩⟩

private def twoBlockFactorSystem : FactorSystem (Fin 2) (DualNumber ℚ) where
  s i j k := if i = j ∨ j = k then 1 else DualNumber.eps
  s_mem_center _ _ _ := Subring.mem_center_iff.mpr fun _ ↦ mul_comm _ _
  s_self_left i k := by simp
  s_self_right i k := by simp
  s_assoc i j k l := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp

/-- **Joint non-vacuity witness for Theorem 3.1.2 ($n \le 2$ / $k \le 2$)**: the non-trivial
$2 \times 2$ binary $(\varepsilon, 1)$-factor system `twoBlockFactorSystem` (which satisfies
`fs.s 0 1 0 = DualNumber.eps ≠ 1` and `IsBlockCanonicalForm DualNumber.eps
fs.principalFactorMatrix id`) simultaneously satisfies all hypotheses of
`theorem_3_1_part2_of_le_two` and `theorem_3_1_part2_of_two_blocks`. -/
theorem theorem_3_1_part2_of_le_two_hypotheses_nonvacuous :
    ∃ (fs : FactorSystem (Fin 2) (DualNumber ℚ)),
      fs.s 0 1 0 = DualNumber.eps ∧
      (DualNumber.eps : DualNumber ℚ) ≠ 1 ∧
      2 ≤ 2 ∧
      (DualNumber.eps : DualNumber ℚ) ^ 2 ≠ 1 ∧
      (DualNumber.eps : DualNumber ℚ) ^ 2 ≠ DualNumber.eps ∧
      fs.IsBinary DualNumber.eps ∧
      IsBlockCanonicalForm (DualNumber.eps : DualNumber ℚ) fs.principalFactorMatrix id ∧
      SameCanonicalForm (DualNumber.eps : DualNumber ℚ)
        fs.principalFactorMatrix fs.principalFactorMatrix := by
  have hs010 : twoBlockFactorSystem.s 0 1 0 = DualNumber.eps := by
    simp [twoBlockFactorSystem]
  have heps1 : (DualNumber.eps : DualNumber ℚ) ≠ 1 := fun h ↦
    zero_ne_one (congrArg TrivSqZeroExt.fst h)
  have hbin : twoBlockFactorSystem.IsBinary DualNumber.eps := by
    rw [FactorSystem.isBinary_iff]
    intro i j k
    dsimp only [twoBlockFactorSystem]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcan : IsBlockCanonicalForm (DualNumber.eps : DualNumber ℚ)
      twoBlockFactorSystem.principalFactorMatrix id := by
    rw [isBlockCanonicalForm_iff]
    refine ⟨monotone_id, Function.surjective_id, fun p q ↦ ⟨fun hpq ↦ ?_, fun hpq ↦ ?_⟩⟩
    · simp only [id_eq] at hpq
      subst hpq
      simp [twoBlockFactorSystem]
    · simp only [id_eq] at hpq
      simp [twoBlockFactorSystem, hpq, hpq.symm]
  have hsame : SameCanonicalForm (DualNumber.eps : DualNumber ℚ)
      twoBlockFactorSystem.principalFactorMatrix twoBlockFactorSystem.principalFactorMatrix := by
    rw [sameCanonicalForm_def]
    exact ⟨2, id, Equiv.refl _, Equiv.refl _, by simpa using hcan, by simpa using hcan⟩
  exact ⟨twoBlockFactorSystem, hs010, heps1, le_rfl, dualNumberEps_sq_ne_one,
    dualNumberEps_sq_ne_self, hbin, hcan, hsame⟩

end Papers.arxiv_2301_03219
