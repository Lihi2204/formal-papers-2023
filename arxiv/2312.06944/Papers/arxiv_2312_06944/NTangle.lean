module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Dobes, Naihuan Jing, "Qubits as
   Hypermatrices and Entanglement", arXiv:2312.06944 (v1), https://arxiv.org/abs/2312.06944,
   DOI: https://doi.org/10.1088/1402-4896/ad3989. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06944.Hyperdeterminant
public import Papers.arxiv_2312_06944.QubitHypermatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hyperdeterminants and $n$-Tangles of $2n$-Qubit States

This module formalizes Section 4 of Isaac Dobes and Naihuan Jing, *"Qubits as Hypermatrices and
Entanglement"* (`arXiv:2312.06944v1`), relating Cayley's combinatorial hyperdeterminant
$\mathrm{hdet}(\widehat{\psi})$ of pure $2n$-qubit states to the $n$-tangle
$\tau_n(\psi) = |\langle \psi | \widetilde{\psi} \rangle|^2$ via the $2n$-fold Kronecker product
of the Pauli-$Y$ matrix $\sigma_y^{\otimes 2n}$.

## Main declarations

* `Papers.arxiv_2312_06944.pauliYTensorPow`, `Papers.arxiv_2312_06944.spinFlipKet`,
  `Papers.arxiv_2312_06944.nTangle`: the $2n$-qubit spin-flip operator
  $\sigma_y^{\otimes 2n}$, the spin-flipped state $|\widetilde{\psi}\rangle$, and the $n$-tangle
  $\tau_n(\psi) = |\langle \psi | \widetilde{\psi} \rangle|^2$.
* `Papers.arxiv_2312_06944.entMatrix`, `Papers.arxiv_2312_06944.isSymm_entMatrix`,
  `Papers.arxiv_2312_06944.dotProduct_entMatrix_mulVec`,
  `Papers.arxiv_2312_06944.dotProduct_ketLexEquiv_entMatrix_mulVec`,
  `Papers.arxiv_2312_06944.entMatrix_unique_symm`: the unique symmetric quadratic-form matrix
  $\widehat{\mathrm{Ent}}_n$ representing $\mathrm{Ent}(\psi) = \mathrm{hdet}(\widehat{\psi})$.
* `Papers.arxiv_2312_06944.combinatorialHyperdet_two_qubit`,
  `Papers.arxiv_2312_06944.entMatrix_one_eq`,
  `Papers.arxiv_2312_06944.combinatorialHyperdet_four_qubit`: explicit $n = 1$ ($2$-qubit) and
  $n = 2$ ($4$-qubit) hyperdeterminant expansions and $\widehat{\mathrm{Ent}}_1$.
* `Papers.arxiv_2312_06944.PWord`, `Papers.arxiv_2312_06944.NWord`,
  `Papers.arxiv_2312_06944.flipWord`, `Papers.arxiv_2312_06944.IsPNWord`,
  `Papers.arxiv_2312_06944.lexEquiv_single_rev`,
  `Papers.arxiv_2312_06944.parityPrefixWord_two_pow_succ`,
  `Papers.arxiv_2312_06944.isPNWord_parityPrefixWord_two_pow`,
  `Papers.arxiv_2312_06944.entSignWord`, `Papers.arxiv_2312_06944.isPNWord_entSignWord`,
  `Papers.arxiv_2312_06944.entSignWord_succ`, `Papers.arxiv_2312_06944.entSignWord_one`,
  `Papers.arxiv_2312_06944.entSignWord_two`,
  `Papers.arxiv_2312_06944.two_smul_entMatrix_antiDiag_eq_entSignWord`,
  `Papers.arxiv_2312_06944.two_smul_entMatrix_props`,
  `Papers.arxiv_2312_06944.kronecker_pauliY_two_antiDiag`,
  `Papers.arxiv_2312_06944.pauliYSignWord`, `Papers.arxiv_2312_06944.isPNWord_pauliYSignWord`,
  `Papers.arxiv_2312_06944.pauliYSignWord_succ`,
  `Papers.arxiv_2312_06944.pauliYTensorPow_antiDiag_eq_pauliYSignWord`: binary-string parity
  decomposition of $\widehat{\mathrm{Ent}}_n$ and $\sigma_y^{\otimes 2n}$ into $\{P, N\}$ blocks.
* `Papers.arxiv_2312_06944.entMatrix_eq_pauliYTensorPow`: Theorem 4.6,
  $\widehat{\mathrm{Ent}}_n = \frac{(-1)^n}{2}\sigma_y^{\otimes 2n}$ for all $n \in \mathbb{N}$.
* `Papers.arxiv_2312_06944.nTangle_eq_four_mul_norm_sq_combinatorialHyperdet`,
  `Papers.arxiv_2312_06944.sloccAct`, `Papers.arxiv_2312_06944.nTangle_slocc_invariant`,
  `Papers.arxiv_2312_06944.nTangle_eq_of_areLUEquivalentStates`: Corollary 4.7,
  $\tau_n(\psi) = 4|\mathrm{hdet}(\widehat{\psi})|^2$, together with $SL(2, \mathbb{C})^{2n}$
  SLOCC invariance, $SU(2)^{2n}$ LU invariance, and $n = 1, 2$ entangled state witnesses.

## Source correspondence

Corresponds to Section 4 of `arXiv:2312.06944v1` (lines 293–499):
* Spin-flip operator and $n$-tangle (lines 294–304): `pauliYTensorPow`, `spinFlipKet`, `nTangle`.
* Quadratic form matrix $\widehat{\mathrm{Ent}}_n$ (lines 306–322): `entMatrix`,
  `isSymm_entMatrix`, `dotProduct_entMatrix_mulVec`, `dotProduct_ketLexEquiv_entMatrix_mulVec`,
  `entMatrix_unique_symm`.
* Example 4.1 (lines 323–347): `combinatorialHyperdet_two_qubit`, `entMatrix_one_eq`,
  `combinatorialHyperdet_four_qubit`, `entSignWord_one`, `entSignWord_two`.
* Fact 1 (lines 376–378): `lexEquiv_single_rev`.
* Lemma 4.2 (lines 382–384): `parityPrefixWord_two_pow_succ`,
  `isPNWord_parityPrefixWord_two_pow`.
* Proposition `\label{p:prop2}` (lines 402–407): `isPNWord_entSignWord`, `entSignWord_succ`.
* Corollary 4.4 (lines 409–411): `two_smul_entMatrix_antiDiag_eq_entSignWord`,
  `two_smul_entMatrix_props`.
* Fact 2 (lines 426–431): `kronecker_pauliY_two_antiDiag`.
* Proposition `\label{p:prop3}` (lines 433–437): `isPNWord_pauliYSignWord`,
  `pauliYSignWord_succ`, `pauliYTensorPow_antiDiag_eq_pauliYSignWord`.
* Theorem `\label{e:entequ}` (lines 440–445): `entMatrix_eq_pauliYTensorPow`.
* Corollary 4.7 and SLOCC/LU invariance (lines 483–498):
  `nTangle_eq_four_mul_norm_sq_combinatorialHyperdet`, `nTangle_slocc_invariant`,
  `nTangle_eq_of_areLUEquivalentStates`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_06944

open scoped InnerProductSpace Kronecker Matrix

/-! ### 1. Spin-flip operator, $n$-tangle, and bit-complement anti-diagonal indexing -/

section SpinFlipAndNTangle

/-- Bitwise complement on `Fin 2`, sending `0 ↦ 1` and `1 ↦ 0`. -/
def bitFlip2 (b : Fin 2) : Fin 2 :=
  if b = 0 then 1 else 0

/-- Definitional expansion of `bitFlip2`. -/
theorem bitFlip2_def (b : Fin 2) : bitFlip2 b = if b = 0 then 1 else 0 :=
  rfl

/-- `bitFlip2 0 = 1`. -/
@[simp, grind =] theorem bitFlip2_zero : bitFlip2 0 = 1 := rfl

/-- `bitFlip2 1 = 0`. -/
@[simp, grind =] theorem bitFlip2_one : bitFlip2 1 = 0 := rfl

/-- `bitFlip2` is an involution on `Fin 2`. -/
@[simp, grind =] theorem bitFlip2_bitFlip2 (b : Fin 2) : bitFlip2 (bitFlip2 b) = b := by
  fin_cases b <;> rfl

/-- `bitFlip2 b` is always distinct from `b`. -/
theorem bitFlip2_ne (b : Fin 2) : bitFlip2 b ≠ b := by
  fin_cases b <;> decide

/-- Equality with `bitFlip2 b` is equivalent to inequality with `b`. -/
theorem eq_bitFlip2_iff {a b : Fin 2} : a = bitFlip2 b ↔ a ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Sum of `bitFlip2 b` and `b` as natural numbers equals `1`. -/
theorem bitFlip2_val_add (b : Fin 2) : (bitFlip2 b : ℕ) + (b : ℕ) = 1 := by
  fin_cases b <;> rfl

/-- Complex parity sign `(-1) ^ #{k | i k = 1}` of a length-`m` binary string `i`. -/
def bitSign {m : ℕ} (i : Fin m → Fin 2) : ℂ :=
  ∏ k : Fin m, if i k = 1 then -1 else 1

/-- Definitional expansion of `bitSign`. -/
theorem bitSign_def {m : ℕ} (i : Fin m → Fin 2) :
    bitSign i = ∏ k : Fin m, if i k = 1 then (-1 : ℂ) else 1 :=
  rfl

/-- `bitSign` on the empty binary string equals `1`. -/
@[simp] theorem bitSign_zero (i : Fin 0 → Fin 2) : bitSign i = 1 := by
  simp [bitSign_def]

/-- Head-tail recurrence for `bitSign`. -/
theorem bitSign_succ {m : ℕ} (i : Fin (m + 1) → Fin 2) :
    bitSign i = (if i 0 = 1 then (-1 : ℂ) else 1) * bitSign (Fin.tail i) := by
  rw [bitSign_def, Fin.prod_univ_succ]
  split_ifs <;> simp [bitSign_def, Fin.tail] <;> rfl

/-- Bit-complementing an even-length binary string preserves `bitSign`. -/
theorem bitSign_bitFlip2_even (n : ℕ) (i : Fin (2 * n) → Fin 2) :
    bitSign (fun k ↦ bitFlip2 (i k)) = bitSign i := by
  simp only [bitSign_def]
  have hterm : ∀ k : Fin (2 * n),
      (if bitFlip2 (i k) = 1 then (-1 : ℂ) else 1) = -(if i k = 1 then (-1 : ℂ) else 1) := by
    intro k
    generalize h : i k = b
    fin_cases b <;> simp
  simp_rw [hterm, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have hpow : (-1 : ℂ) ^ (2 * n) = 1 := by
    rw [pow_mul]
    norm_num
  rw [hpow, one_mul]

private lemma lexEquiv_zero_eq {n : ℕ} :
    (lexEquiv n (fun _ : Fin n ↦ (0 : Fin 2)) : ℕ) = 0 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [lexEquiv_succ_val]
      simp only [Fin.val_zero, zero_mul, zero_add]
      change (lexEquiv n (fun _ : Fin n ↦ (0 : Fin 2)) : ℕ) = 0
      exact ih

/-- Complementing every bit of a binary string `i : Fin m → Fin 2` sends `lexEquiv m i` to
`Fin.rev (lexEquiv m i)`. -/
theorem lexEquiv_bitFlip2 {m : ℕ} (i : Fin m → Fin 2) :
    lexEquiv m (fun k ↦ bitFlip2 (i k)) = Fin.rev (lexEquiv m i) := by
  ext
  rw [Fin.val_rev]
  suffices h : (lexEquiv m (fun k ↦ bitFlip2 (i k)) : ℕ) + (lexEquiv m i : ℕ) = 2 ^ m - 1 by
    have hlt : (lexEquiv m i : ℕ) < 2 ^ m := (lexEquiv m i).isLt
    omega
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [lexEquiv_succ_val, lexEquiv_succ_val]
      have htail := ih (Fin.tail i)
      have hbit := bitFlip2_val_add (i 0)
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      calc ((bitFlip2 (i 0) : ℕ) * 2 ^ m +
              (lexEquiv m (fun k ↦ bitFlip2 (Fin.tail i k)) : ℕ)) +
            ((i 0 : ℕ) * 2 ^ m + (lexEquiv m (Fin.tail i) : ℕ))
          = ((bitFlip2 (i 0) : ℕ) + (i 0 : ℕ)) * 2 ^ m +
              ((lexEquiv m (fun k ↦ bitFlip2 (Fin.tail i k)) : ℕ) +
                (lexEquiv m (Fin.tail i) : ℕ)) := by ring
        _ = 1 * 2 ^ m + (2 ^ m - 1) := by rw [hbit, htail]
        _ = 2 ^ (m + 1) - 1 := by omega

/-- Inverting `lexEquiv m` after `Fin.rev` complements every bit of `(lexEquiv m).symm p`. -/
theorem lexEquiv_symm_rev {m : ℕ} (p : Fin (2 ^ m)) :
    (lexEquiv m).symm (Fin.rev p) = fun k ↦ bitFlip2 ((lexEquiv m).symm p k) := by
  rw [Equiv.symm_apply_eq, lexEquiv_bitFlip2, Equiv.apply_symm_apply]

/-- The $2n$-fold Kronecker product $\sigma_y^{\otimes 2n}$ of the single-qubit Pauli-$Y$ matrix,
acting on the lexicographically ordered $2n$-qubit space $\mathbb{C}^{2^{2n}}$. -/
noncomputable def pauliYTensorPow (n : ℕ) :
    Matrix (Fin (2 ^ (2 * n))) (Fin (2 ^ (2 * n))) ℂ :=
  kronProdMatrix (fun _ : Fin (2 * n) ↦ QuantumInformation.pauliYMat)

/-- Definitional expansion of `pauliYTensorPow`. -/
theorem pauliYTensorPow_def (n : ℕ) :
    pauliYTensorPow n = kronProdMatrix (fun _ : Fin (2 * n) ↦ QuantumInformation.pauliYMat) :=
  rfl

private def pauliYEntry (a : Fin 2) : ℂ :=
  if a = 0 then -Complex.I else Complex.I

private lemma pauliYMat_eq_ite (a b : Fin 2) :
    QuantumInformation.pauliYMat a b = if b = bitFlip2 a then pauliYEntry a else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauliYEntry]

private lemma pauliYEntry_eq_sign_mul_I (a : Fin 2) :
    pauliYEntry a = (if a = 0 then (-1 : ℂ) else 1) * Complex.I := by
  fin_cases a <;> simp [pauliYEntry]

/-- Entrywise formula for `pauliYTensorPow n`: an anti-diagonal matrix with entries
`(-1) ^ n * bitSign ((lexEquiv (2 * n)).symm p)` at `(p, Fin.rev p)`. -/
theorem pauliYTensorPow_apply (n : ℕ) (p q : Fin (2 ^ (2 * n))) :
    pauliYTensorPow n p q =
      if q = Fin.rev p then (-1 : ℂ) ^ n * bitSign ((lexEquiv (2 * n)).symm p) else 0 := by
  obtain ⟨i, rfl⟩ := (lexEquiv (2 * n)).surjective p
  obtain ⟨j, rfl⟩ := (lexEquiv (2 * n)).surjective q
  rw [pauliYTensorPow_def, kronProdMatrix_apply_lexEquiv, Matrix.modeKronOp_apply,
    Equiv.symm_apply_apply, ← lexEquiv_bitFlip2]
  simp only [(lexEquiv (2 * n)).apply_eq_iff_eq]
  simp_rw [pauliYMat_eq_ite]
  by_cases hj : j = fun k ↦ bitFlip2 (i k)
  · subst hj
    simp only [↓reduceIte]
    simp_rw [pauliYEntry_eq_sign_mul_I, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have hI : Complex.I ^ (2 * n) = (-1 : ℂ) ^ n := by
      rw [pow_mul, Complex.I_sq]
    have hsign : (∏ k : Fin (2 * n), (if i k = 0 then (-1 : ℂ) else 1)) = bitSign i := by
      rw [← bitSign_bitFlip2_even n i, bitSign_def]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      generalize h : i k = b
      fin_cases b <;> simp
    rw [hI, hsign, mul_comm]
  · rw [ite_eq_right hj]
    have hex : ∃ k : Fin (2 * n), j k ≠ bitFlip2 (i k) := by
      by_contra hall
      push Not at hall
      exact hj (funext hall)
    obtain ⟨k₀, hk₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right hk₀)

/-- The spin-flipped vector $|\widetilde{\psi}\rangle = \sigma_y^{\otimes 2n} |\psi^*\rangle$ of a
$2n$-qubit state $\psi$. -/
noncomputable def spinFlipKet {n : ℕ} (ψ : QubitStateSpace (2 * n)) :
    EuclideanSpace ℂ (Fin (2 ^ (2 * n))) :=
  WithLp.toLp 2
    (pauliYTensorPow n *ᵥ (fun q ↦ star ((ketLexEquiv (2 * n) ψ).ofLp q)))

/-- Definitional expansion of `spinFlipKet`. -/
theorem spinFlipKet_def {n : ℕ} (ψ : QubitStateSpace (2 * n)) :
    spinFlipKet ψ = WithLp.toLp 2
      (pauliYTensorPow n *ᵥ (fun q ↦ star ((ketLexEquiv (2 * n) ψ).ofLp q))) :=
  rfl

/-- Coordinate evaluation of `spinFlipKet`. -/
@[simp, grind =] theorem spinFlipKet_apply {n : ℕ} (ψ : QubitStateSpace (2 * n))
    (p : Fin (2 ^ (2 * n))) :
    (spinFlipKet ψ).ofLp p =
      (-1 : ℂ) ^ n * bitSign ((lexEquiv (2 * n)).symm p) *
        star ((ketLexEquiv (2 * n) ψ).ofLp (Fin.rev p)) := by
  simp only [spinFlipKet_def, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  simp_rw [pauliYTensorPow_apply]
  rw [Finset.sum_eq_single (Fin.rev p)]
  · simp [mul_assoc]
  · intro q _ hq
    simp [hq]
  · intro hp
    exact False.elim (hp (Finset.mem_univ _))

/-- The $n$-tangle $\tau_n(\psi) = |\langle \psi | \widetilde{\psi} \rangle|^2$ of a $2n$-qubit
state $\psi$. -/
noncomputable def nTangle {n : ℕ} (ψ : QubitStateSpace (2 * n)) : ℝ :=
  ‖⟪ketLexEquiv (2 * n) ψ, spinFlipKet ψ⟫_ℂ‖ ^ 2

/-- Definitional expansion of `nTangle`. -/
theorem nTangle_def {n : ℕ} (ψ : QubitStateSpace (2 * n)) :
    nTangle ψ = ‖⟪ketLexEquiv (2 * n) ψ, spinFlipKet ψ⟫_ℂ‖ ^ 2 :=
  rfl

/-- Nonnegativity of `nTangle`. -/
theorem nTangle_nonneg {n : ℕ} (ψ : QubitStateSpace (2 * n)) : 0 ≤ nTangle ψ :=
  sq_nonneg _

end SpinFlipAndNTangle

/-! ### 2. Hyperdeterminant quadratic form and matrix $\widehat{\mathrm{Ent}}_n$ -/

section HyperdetQuadraticForm

private def permOfBit : Fin 2 ≃ Equiv.Perm (Fin 2) where
  toFun b := if b = 0 then 1 else Equiv.swap 0 1
  invFun τ := τ 0
  left_inv b := by fin_cases b <;> rfl
  right_inv τ := by
    obtain ⟨a, ha⟩ : ∃ a : Fin 2, τ 0 = a := ⟨τ 0, rfl⟩
    fin_cases a
    · have h1 : τ 1 = 1 := by
        have hne : τ 1 ≠ τ 0 := τ.injective.ne (by decide)
        rw [ha] at hne
        obtain ⟨b, hb⟩ : ∃ b : Fin 2, τ 1 = b := ⟨τ 1, rfl⟩
        fin_cases b
        · exact absurd hb hne
        · exact hb
      ext x
      fin_cases x <;> simp [ha, h1]
    · have h1 : τ 1 = 0 := by
        have hne : τ 1 ≠ τ 0 := τ.injective.ne (by decide)
        rw [ha] at hne
        obtain ⟨b, hb⟩ : ∃ b : Fin 2, τ 1 = b := ⟨τ 1, rfl⟩
        fin_cases b
        · exact hb
        · exact absurd hb hne
      ext x
      fin_cases x <;> simp [ha, h1]

private lemma permOfBit_apply_zero (b : Fin 2) : permOfBit b 0 = b := by
  fin_cases b <;> rfl

private lemma permOfBit_apply_one (b : Fin 2) : permOfBit b 1 = bitFlip2 b := by
  fin_cases b <;> rfl

private lemma sign_permOfBit (b : Fin 2) :
    (Equiv.Perm.sign (permOfBit b) : ℂ) = if b = 1 then -1 else 1 := by
  fin_cases b
  · simp [permOfBit]
  · have hswap : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 :=
      Equiv.Perm.sign_swap (by decide)
    simp [permOfBit, hswap]

/-- Exact sum over complementary binary pairs for Cayley's combinatorial hyperdeterminant of a
side-length-`2` cuboid hypermatrix `H` of order `N`. -/
theorem combinatorialHyperdet_side_two {N : ℕ} (H : CuboidHypermatrix N 2 ℂ) :
    combinatorialHyperdet H =
      (1 / 2 : ℂ) * ∑ i : Fin N → Fin 2, bitSign i * H i * H (fun k ↦ bitFlip2 (i k)) := by
  rw [combinatorialHyperdet_def]
  have hfac : ((Nat.factorial 2 : ℕ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by norm_num
  rw [hfac]
  congr 1
  let e : (Fin N → Fin 2) ≃ (Fin N → Equiv.Perm (Fin 2)) :=
    Equiv.piCongrRight (fun _ ↦ permOfBit)
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsign : (∏ k : Fin N, (Equiv.Perm.sign (e i k) : ℂ)) = bitSign i := by
    rw [bitSign_def]
    exact Finset.prod_congr rfl fun k _ ↦ sign_permOfBit (i k)
  have hprod : (∏ j : Fin 2, H (fun k ↦ e i k j)) =
      H i * H (fun k ↦ bitFlip2 (i k)) := by
    rw [Fin.prod_univ_two]
    have h0 : (fun k ↦ e i k 0) = i := funext fun k ↦ permOfBit_apply_zero (i k)
    have h1 : (fun k ↦ e i k 1) = fun k ↦ bitFlip2 (i k) :=
      funext fun k ↦ permOfBit_apply_one (i k)
    rw [h0, h1]
  rw [hsign, hprod, mul_assoc]

/-- Entrywise star conjugation commutes with `toHypermatrix`. -/
theorem toHypermatrix_star {n : ℕ} (ψ : QubitStateSpace n) :
    toHypermatrix (WithLp.toLp 2 (fun i ↦ star (ψ.ofLp i))) = star (toHypermatrix ψ) :=
  rfl

/-- The symmetric quadratic-form matrix $\widehat{\mathrm{Ent}}_n \in \mathbb{C}^{4^n \times 4^n}$
representing $\mathrm{Ent}(\psi) = \mathrm{hdet}(\widehat{\psi})$ on $2n$-qubit states. -/
noncomputable def entMatrix (n : ℕ) : Matrix (Fin (2 ^ (2 * n))) (Fin (2 ^ (2 * n))) ℂ :=
  Matrix.of fun p q ↦
    if q = Fin.rev p then (1 / 2 : ℂ) * bitSign ((lexEquiv (2 * n)).symm p) else 0

/-- Definitional expansion of `entMatrix`. -/
theorem entMatrix_def (n : ℕ) :
    entMatrix n = Matrix.of fun p q ↦
      if q = Fin.rev p then (1 / 2 : ℂ) * bitSign ((lexEquiv (2 * n)).symm p) else 0 :=
  rfl

/-- Coordinate evaluation of `entMatrix`. -/
@[simp, grind =] theorem entMatrix_apply (n : ℕ) (p q : Fin (2 ^ (2 * n))) :
    entMatrix n p q =
      if q = Fin.rev p then (1 / 2 : ℂ) * bitSign ((lexEquiv (2 * n)).symm p) else 0 :=
  rfl

/-- `entMatrix n` is symmetric: `(entMatrix n)ᵀ = entMatrix n`. -/
theorem isSymm_entMatrix (n : ℕ) : (entMatrix n).IsSymm := by
  ext p q
  rw [Matrix.transpose_apply, entMatrix_apply, entMatrix_apply]
  by_cases hqp : q = Fin.rev p
  · subst hqp
    rw [Fin.rev_rev, ite_eq_left rfl, ite_eq_left rfl, lexEquiv_symm_rev, bitSign_bitFlip2_even]
  · have hpq : p ≠ Fin.rev q := fun h ↦ hqp (by rw [h, Fin.rev_rev])
    rw [ite_eq_right hqp, ite_eq_right hpq]

/-- `entMatrix n` represents the quadratic form $x \mapsto \mathrm{hdet}(\widehat{x})$ on
$\mathbb{C}^{2^{2n}}$ for every $n \in \mathbb{N}$. -/
theorem dotProduct_entMatrix_mulVec (n : ℕ) (x : Fin (2 ^ (2 * n)) → ℂ) :
    dotProduct x (entMatrix n *ᵥ x) =
      combinatorialHyperdet
        (toHypermatrix ((ketLexEquiv (2 * n)).symm (WithLp.toLp 2 x))) := by
  rw [combinatorialHyperdet_side_two]
  simp only [dotProduct, Matrix.mulVec, entMatrix_apply]
  rw [← (lexEquiv (2 * n)).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (Fin.rev (lexEquiv (2 * n) i))]
  · simp only [↓reduceIte, Equiv.symm_apply_apply, toHypermatrix_apply, ketLexEquiv_symm_apply,
      ← lexEquiv_bitFlip2]
    ring
  · intro q _ hq
    simp [hq]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- State-level quadratic-form identity:
$|\psi\rangle^T \widehat{\mathrm{Ent}}_n |\psi\rangle = \mathrm{hdet}(\widehat{\psi})$. -/
theorem dotProduct_ketLexEquiv_entMatrix_mulVec {n : ℕ} (ψ : QubitStateSpace (2 * n)) :
    dotProduct (ketLexEquiv (2 * n) ψ).ofLp
        (entMatrix n *ᵥ (ketLexEquiv (2 * n) ψ).ofLp) =
      combinatorialHyperdet (toHypermatrix ψ) := by
  have h := dotProduct_entMatrix_mulVec n (ketLexEquiv (2 * n) ψ).ofLp
  have hψ : (ketLexEquiv (2 * n)).symm (WithLp.toLp 2 (ketLexEquiv (2 * n) ψ).ofLp) = ψ :=
    (ketLexEquiv (2 * n)).symm_apply_apply ψ
  rwa [hψ] at h

/-- Uniqueness of the symmetric quadratic-form matrix representing
$x \mapsto \mathrm{hdet}(\widehat{x})$: any symmetric matrix $Q$ with
$x^T Q x = \mathrm{hdet}(\widehat{x})$ equals $\widehat{\mathrm{Ent}}_n$. -/
theorem entMatrix_unique_symm (n : ℕ)
    (Q : Matrix (Fin (2 ^ (2 * n))) (Fin (2 ^ (2 * n))) ℂ)
    (hQ_symm : Q.IsSymm)
    (hQ_quad : ∀ x : Fin (2 ^ (2 * n)) → ℂ,
      dotProduct x (Q *ᵥ x) =
        combinatorialHyperdet
          (toHypermatrix ((ketLexEquiv (2 * n)).symm (WithLp.toLp 2 x)))) :
    Q = entMatrix n := by
  have hquad : ∀ x : Fin (2 ^ (2 * n)) → ℂ,
      dotProduct x (Q *ᵥ x) = dotProduct x (entMatrix n *ᵥ x) := fun x ↦
    (hQ_quad x).trans (dotProduct_entMatrix_mulVec n x).symm
  ext p q
  let ep : Fin (2 ^ (2 * n)) → ℂ := Pi.single p (1 : ℂ)
  let eq_v : Fin (2 ^ (2 * n)) → ℂ := Pi.single q (1 : ℂ)
  have hpol : 2 * Q p q =
      dotProduct (ep + eq_v) (Q *ᵥ (ep + eq_v)) -
        dotProduct ep (Q *ᵥ ep) - dotProduct eq_v (Q *ᵥ eq_v) := by
    have hdiag : ∀ u : Fin (2 ^ (2 * n)),
        dotProduct (Pi.single u (1 : ℂ)) (Q *ᵥ Pi.single u (1 : ℂ)) = Q u u := fun u ↦ by
      rw [single_dotProduct, one_mul, Matrix.mulVec_single]
      simp
    have hqp : Q q p = Q p q := hQ_symm.apply p q
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hdiag p, hdiag q]
    have hpq1 : dotProduct ep (Q *ᵥ eq_v) = Q p q := by
      rw [single_dotProduct, one_mul, Matrix.mulVec_single]
      simp
    have hpq2 : dotProduct eq_v (Q *ᵥ ep) = Q q p := by
      rw [single_dotProduct, one_mul, Matrix.mulVec_single]
      simp
    rw [hpq1, hpq2, hqp]
    ring
  have hpol_ent : 2 * entMatrix n p q =
      dotProduct (ep + eq_v) (entMatrix n *ᵥ (ep + eq_v)) -
        dotProduct ep (entMatrix n *ᵥ ep) - dotProduct eq_v (entMatrix n *ᵥ eq_v) := by
    have hdiag : ∀ u : Fin (2 ^ (2 * n)),
        dotProduct (Pi.single u (1 : ℂ)) (entMatrix n *ᵥ Pi.single u (1 : ℂ)) =
          entMatrix n u u := fun u ↦ by
      rw [single_dotProduct, one_mul, Matrix.mulVec_single]
      simp
    have hqp : entMatrix n q p = entMatrix n p q := (isSymm_entMatrix n).apply p q
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hdiag p, hdiag q]
    have hpq1 : dotProduct ep (entMatrix n *ᵥ eq_v) = entMatrix n p q := by
      rw [single_dotProduct, one_mul, Matrix.mulVec_single]
      simp
    have hpq2 : dotProduct eq_v (entMatrix n *ᵥ ep) = entMatrix n q p := by
      rw [single_dotProduct, one_mul, Matrix.mulVec_single]
      simp
    rw [hpq1, hpq2, hqp]
    ring
  rw [hquad (ep + eq_v), hquad ep, hquad eq_v, ← hpol_ent] at hpol
  exact mul_left_cancel₀ (by norm_num) hpol

end HyperdetQuadraticForm

/-! ### 3. Example 4.1: Explicit formulas for $n = 1$ ($2$-qubits) and $n = 2$ ($4$-qubits) -/

section ExampleFourOne

private def fin2PairEquiv : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) where
  toFun x := ![x.1, x.2]
  invFun f := (f 0, f 1)
  left_inv _ := rfl
  right_inv f := by ext k; fin_cases k <;> rfl

private def fin2QuadEquiv : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ≃ (Fin 4 → Fin 2) where
  toFun x := ![x.1.1, x.1.2, x.2.1, x.2.2]
  invFun f := ((f 0, f 1), (f 2, f 3))
  left_inv _ := rfl
  right_inv f := by ext k; fin_cases k <;> rfl

/-- Explicit $2$-qubit hyperdeterminant formula (Example 4.1, $n = 1$):
$\mathrm{hdet}(\widehat{\psi}) = \psi_{00}\psi_{11} - \psi_{01}\psi_{10}$. -/
theorem combinatorialHyperdet_two_qubit (ψ : QubitStateSpace 2) :
    combinatorialHyperdet (toHypermatrix ψ) =
      ψ.ofLp ![0, 0] * ψ.ofLp ![1, 1] - ψ.ofLp ![0, 1] * ψ.ofLp ![1, 0] := by
  rw [combinatorialHyperdet_fin_two]
  rfl

/-- Explicit $4 \times 4$ matrix representation of $\widehat{\mathrm{Ent}}_1$ (Example 4.1,
$n = 1$). -/
theorem entMatrix_one_eq :
    entMatrix 1 = (1 / 2 : ℂ) • Matrix.of ![![0, 0, 0, 1], ![0, 0, -1, 0],
      ![0, -1, 0, 0], ![1, 0, 0, 0]] := by
  have h00 : (lexEquiv 2).symm 0 = ![0, 0] := by
    rw [Equiv.symm_apply_eq]; ext; rfl
  have h01 : (lexEquiv 2).symm 1 = ![0, 1] := by
    rw [Equiv.symm_apply_eq]; ext; rfl
  have h10 : (lexEquiv 2).symm 2 = ![1, 0] := by
    rw [Equiv.symm_apply_eq]; ext; rfl
  have h11 : (lexEquiv 2).symm 3 = ![1, 1] := by
    rw [Equiv.symm_apply_eq]; ext; rfl
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [entMatrix_apply, Fin.rev, h00, h01, h10, h11, bitSign_def, Fin.prod_univ_two]

/-- Explicit $8$-term alternating formula for the $4$-qubit hyperdeterminant (Example 4.1,
$n = 2$). -/
theorem combinatorialHyperdet_four_qubit (ψ : QubitStateSpace 4) :
    combinatorialHyperdet (toHypermatrix ψ) =
      ψ.ofLp ![0, 0, 0, 0] * ψ.ofLp ![1, 1, 1, 1] -
      ψ.ofLp ![0, 0, 0, 1] * ψ.ofLp ![1, 1, 1, 0] -
      ψ.ofLp ![0, 0, 1, 0] * ψ.ofLp ![1, 1, 0, 1] +
      ψ.ofLp ![0, 0, 1, 1] * ψ.ofLp ![1, 1, 0, 0] -
      ψ.ofLp ![0, 1, 0, 0] * ψ.ofLp ![1, 0, 1, 1] +
      ψ.ofLp ![0, 1, 0, 1] * ψ.ofLp ![1, 0, 1, 0] +
      ψ.ofLp ![0, 1, 1, 0] * ψ.ofLp ![1, 0, 0, 1] -
      ψ.ofLp ![0, 1, 1, 1] * ψ.ofLp ![1, 0, 0, 0] := by
  rw [combinatorialHyperdet_side_two, ← fin2QuadEquiv.sum_comp]
  have h0 : ∀ a b c d : Fin 2, fin2QuadEquiv ((a, b), (c, d)) = ![a, b, c, d] :=
    fun _ _ _ _ ↦ rfl
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, h0, toHypermatrix_apply,
    bitSign_def, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  have hf : ∀ a b c d : Fin 2,
      (fun k : Fin 4 ↦ bitFlip2 ((![a, b, c, d] : Fin 4 → Fin 2) k)) =
        ![bitFlip2 a, bitFlip2 b, bitFlip2 c, bitFlip2 d] := fun a b c d ↦ by
    ext k; fin_cases k <;> rfl
  simp only [hf, bitFlip2_zero, bitFlip2_one]
  norm_num
  ring

end ExampleFourOne

/-! ### 4. Binary-string parity words $\{P, N\}$, Fact 1, Lemma 4.2, Propositions 4.3 & 4.5 -/

section SignWordsAndPropositions

/-- Basic $4$-entry parity block $P = (+, -, -, +)$. -/
def PWord : List ℤ := [1, -1, -1, 1]

/-- Negated $4$-entry parity block $N = (-, +, +, -)$. -/
def NWord : List ℤ := [-1, 1, 1, -1]

/-- Sign-negating involution $\overline{S}$ on sign words, exchanging $P$ and $N$. -/
def flipWord (w : List ℤ) : List ℤ :=
  w.map (- ·)

/-- `flipWord` on the empty list is `[]`. -/
@[simp] theorem flipWord_nil : flipWord [] = [] := rfl

/-- `flipWord` distributes over list concatenation. -/
@[simp] theorem flipWord_append (w₁ w₂ : List ℤ) :
    flipWord (w₁ ++ w₂) = flipWord w₁ ++ flipWord w₂ :=
  List.map_append

/-- `flipWord` is an involution on sign words. -/
@[simp] theorem flipWord_flipWord (w : List ℤ) : flipWord (flipWord w) = w := by
  simp [flipWord]

/-- `flipWord PWord = NWord`. -/
@[simp] theorem flipWord_PWord : flipWord PWord = NWord := by decide

/-- `flipWord NWord = PWord`. -/
@[simp] theorem flipWord_NWord : flipWord NWord = PWord := by decide

/-- Inductive predicate characterizing words formed by concatenating $P$ and $N$ blocks. -/
inductive IsPNWord : List ℤ → Prop
  | nil : IsPNWord []
  | append_P {w : List ℤ} : IsPNWord w → IsPNWord (w ++ PWord)
  | append_N {w : List ℤ} : IsPNWord w → IsPNWord (w ++ NWord)

/-- Concatenation of two `{P, N}`-words is a `{P, N}`-word. -/
theorem IsPNWord.append {w₁ w₂ : List ℤ} (h₁ : IsPNWord w₁) (h₂ : IsPNWord w₂) :
    IsPNWord (w₁ ++ w₂) := by
  induction h₂ with
  | nil => simpa using h₁
  | append_P _ ih => rw [← List.append_assoc]; exact IsPNWord.append_P ih
  | append_N _ ih => rw [← List.append_assoc]; exact IsPNWord.append_N ih

/-- Applying `flipWord` preserves `{P, N}`-words. -/
theorem IsPNWord.flip {w : List ℤ} (hw : IsPNWord w) : IsPNWord (flipWord w) := by
  induction hw with
  | nil => exact IsPNWord.nil
  | append_P _ ih =>
      rw [flipWord_append, flipWord_PWord]
      exact IsPNWord.append_N ih
  | append_N _ ih =>
      rw [flipWord_append, flipWord_NWord]
      exact IsPNWord.append_P ih

/-- Integer parity sign $\chi(b) \in \{+1, -1\}$ of a binary string `b : Fin L → Fin 2`. -/
def paritySign {L : ℕ} (b : Fin L → Fin 2) : ℤ :=
  ∏ k : Fin L, if b k = 1 then -1 else 1

/-- `paritySign` on the empty binary string equals `1`. -/
@[simp] theorem paritySign_zero (b : Fin 0 → Fin 2) : paritySign b = 1 := by
  simp [paritySign]

/-- Head-tail recurrence for `paritySign`. -/
theorem paritySign_succ {L : ℕ} (b : Fin (L + 1) → Fin 2) :
    paritySign b = (if b 0 = 1 then (-1 : ℤ) else 1) * paritySign (Fin.tail b) := by
  rw [paritySign, Fin.prod_univ_succ]
  split_ifs <;> simp [paritySign, Fin.tail] <;> rfl

/-- Casting `paritySign b` from `ℤ` to `ℂ` yields `bitSign b`. -/
theorem paritySign_cast {L : ℕ} (b : Fin L → Fin 2) :
    (paritySign b : ℂ) = bitSign b := by
  simp [paritySign, bitSign]

/-- **Fact 1 (Section 4)**: In big-endian lexicographic order on binary strings of length `L`,
the string with a single `1` in its `r`-th position from the right (`Fin.rev r`, i.e., `(r + 1)`-th
position from the right in 1-based indexing) occurs at 0-based index `2 ^ r.1`
(i.e., `(2 ^ r.1 + 1)`-th position in 1-based indexing). -/
theorem lexEquiv_single_rev (L : ℕ) (r : Fin L) :
    (lexEquiv L (fun k : Fin L ↦ if k = Fin.rev r then (1 : Fin 2) else 0) : ℕ) = 2 ^ r.1 := by
  induction L with
  | zero =>
      exact Fin.elim0 r
  | succ m ih =>
      rw [lexEquiv_succ_val]
      by_cases hrm : r.1 = m
      · have hrev0 : Fin.rev r = 0 := by
          ext
          rw [Fin.val_rev]
          simp
          omega
        have hhead : (if (0 : Fin (m + 1)) = Fin.rev r then (1 : Fin 2) else 0) = 1 := by
          simp [hrev0]
        have htail_zero :
            Fin.tail (fun k : Fin (m + 1) ↦ if k = Fin.rev r then (1 : Fin 2) else 0) =
              fun _ : Fin m ↦ 0 := by
          ext k
          simp [Fin.tail, hrev0]
        rw [hhead, htail_zero, lexEquiv_zero_eq, hrm]
        simp
      · have hrlt : r.1 < m := by have := r.isLt; omega
        let r' : Fin m := ⟨r.1, hrlt⟩
        have hrev_succ : Fin.rev r = (Fin.rev r').succ := by
          ext
          simp only [Fin.val_rev, Fin.val_succ, r']
          omega
        have hhead : (if (0 : Fin (m + 1)) = Fin.rev r then (1 : Fin 2) else 0) = 0 := by
          rw [hrev_succ]
          exact ite_eq_right (Fin.succ_ne_zero _).symm
        have htail_eq :
            Fin.tail (fun k : Fin (m + 1) ↦ if k = Fin.rev r then (1 : Fin 2) else 0) =
              fun k : Fin m ↦ if k = Fin.rev r' then (1 : Fin 2) else 0 := by
          ext k
          simp [Fin.tail, hrev_succ, Fin.succ_inj]
        rw [hhead, htail_eq, ih r']
        simp [r']

private lemma lexEquiv_symm_succ_lt {n : ℕ} (p : Fin (2 ^ (n + 1))) (hp : (p : ℕ) < 2 ^ n) :
    ((lexEquiv (n + 1)).symm p) 0 = 0 ∧
      Fin.tail ((lexEquiv (n + 1)).symm p) = (lexEquiv n).symm ⟨p.1, hp⟩ := by
  set b := (lexEquiv (n + 1)).symm p
  have hval : (p : ℕ) = (b 0 : ℕ) * 2 ^ n + (lexEquiv n (Fin.tail b) : ℕ) := by
    have h1 := congr_arg Fin.val ((lexEquiv (n + 1)).apply_symm_apply p)
    exact h1.symm.trans (lexEquiv_succ_val b)
  have hb0 : b 0 = 0 := by
    have hb0_lt : (b 0 : ℕ) < 2 := (b 0).isLt
    have hb0_zero : (b 0 : ℕ) = 0 := by nlinarith
    exact Fin.ext hb0_zero
  refine ⟨hb0, ?_⟩
  rw [Equiv.eq_symm_apply]
  ext
  have hb0v : (b 0 : ℕ) = 0 := congr_arg Fin.val hb0
  rw [hb0v, zero_mul, zero_add] at hval
  exact hval.symm

private lemma lexEquiv_symm_succ_ge {n : ℕ} (p : Fin (2 ^ (n + 1))) (hp : 2 ^ n ≤ (p : ℕ)) :
    ((lexEquiv (n + 1)).symm p) 0 = 1 ∧
      Fin.tail ((lexEquiv (n + 1)).symm p) =
        (lexEquiv n).symm ⟨p.1 - 2 ^ n, by
          have := p.isLt
          omega⟩ := by
  set b := (lexEquiv (n + 1)).symm p
  have hval : (p : ℕ) = (b 0 : ℕ) * 2 ^ n + (lexEquiv n (Fin.tail b) : ℕ) := by
    have h1 := congr_arg Fin.val ((lexEquiv (n + 1)).apply_symm_apply p)
    exact h1.symm.trans (lexEquiv_succ_val b)
  have htail_lt : (lexEquiv n (Fin.tail b) : ℕ) < 2 ^ n := (lexEquiv n (Fin.tail b)).isLt
  have hb0 : b 0 = 1 := by
    have hb0_lt : (b 0 : ℕ) < 2 := (b 0).isLt
    have hb0_one : (b 0 : ℕ) = 1 := by nlinarith
    exact Fin.ext hb0_one
  refine ⟨hb0, ?_⟩
  rw [Equiv.eq_symm_apply]
  ext
  have hb0v : (b 0 : ℕ) = 1 := congr_arg Fin.val hb0
  have hval' : (p : ℕ) = (lexEquiv n (Fin.tail b) : ℕ) + 2 ^ n := by
    rw [hb0v, one_mul] at hval
    omega
  exact (Nat.sub_eq_of_eq_add hval').symm

private lemma paritySign_lexEquiv_symm_add_two_pow (L r : ℕ) (hr : r < L) (j : ℕ)
    (hj : j < 2 ^ r) :
    paritySign ((lexEquiv L).symm
        ⟨2 ^ r + j, lt_of_lt_of_le (by
          have h2 : 2 ^ r + j < 2 ^ (r + 1) := by rw [pow_succ]; omega
          exact h2) (Nat.pow_le_pow_right (by decide) hr)⟩) =
      -paritySign ((lexEquiv L).symm
        ⟨j, lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (le_of_lt hr))⟩) := by
  induction L generalizing r j with
  | zero =>
      exact absurd hr (Nat.not_lt_zero r)
  | succ m ih =>
      by_cases hrm : r = m
      · subst hrm
        have hlt : j < 2 ^ r := hj
        have hge : 2 ^ r ≤ 2 ^ r + j := Nat.le_add_right _ _
        obtain ⟨hb1_0, hb1_tail⟩ := lexEquiv_symm_succ_lt
          ⟨j, lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (le_of_lt hr))⟩ hlt
        obtain ⟨hb2_0, hb2_tail⟩ := lexEquiv_symm_succ_ge
          ⟨2 ^ r + j, lt_of_lt_of_le (by rw [pow_succ]; omega)
            (Nat.pow_le_pow_right (by decide) hr)⟩ hge
        have hsub : (2 ^ r + j) - 2 ^ r = j := Nat.add_sub_cancel_left _ _
        rw [paritySign_succ, paritySign_succ, hb1_0, hb2_0, hb1_tail, hb2_tail]
        have hfin : (⟨(2 ^ r + j) - 2 ^ r, by
            have : 2 ^ r + j < 2 ^ (r + 1) := by rw [pow_succ]; omega
            have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
            omega⟩ : Fin (2 ^ r)) = ⟨j, hlt⟩ := Fin.ext hsub
        rw [hfin]
        simp
      · have hrm_lt : r < m := by omega
        have hpow_le : 2 ^ (r + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hrm_lt
        have hlt1 : j < 2 ^ m := by
          have : 2 ^ r < 2 ^ (r + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self r)
          omega
        have hlt2 : 2 ^ r + j < 2 ^ m := by
          have : 2 ^ r + j < 2 ^ (r + 1) := by rw [pow_succ]; omega
          omega
        obtain ⟨hb1_0, hb1_tail⟩ := lexEquiv_symm_succ_lt
          ⟨j, lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (le_of_lt hr))⟩ hlt1
        obtain ⟨hb2_0, hb2_tail⟩ := lexEquiv_symm_succ_lt
          ⟨2 ^ r + j, lt_of_lt_of_le (by rw [pow_succ]; omega)
            (Nat.pow_le_pow_right (by decide) hr)⟩ hlt2
        rw [paritySign_succ, paritySign_succ, hb1_0, hb2_0, hb1_tail, hb2_tail]
        simp only [Fin.isValue, zero_ne_one, ↓reduceIte, one_mul]
        exact ih r hrm_lt j hj

/-- Prefix of length `m` of the lexicographically ordered binary-string parity word in length `L`.
-/
def parityPrefixWord (L m : ℕ) (hm : m ≤ 2 ^ L) : List ℤ :=
  (List.finRange m).map fun j ↦ paritySign ((lexEquiv L).symm ⟨j.1, lt_of_lt_of_le j.2 hm⟩)

/-- Doubling the prefix length from `2 ^ r` to `2 ^ (r + 1)` concatenates the previous sign word
`S` with its sign flip `flipWord S`. -/
theorem parityPrefixWord_two_pow_succ (L r : ℕ) (hr : r < L) :
    parityPrefixWord L (2 ^ (r + 1)) (Nat.pow_le_pow_right (by decide) hr) =
      parityPrefixWord L (2 ^ r) (Nat.pow_le_pow_right (by decide) (le_of_lt hr)) ++
        flipWord (parityPrefixWord L (2 ^ r) (Nat.pow_le_pow_right (by decide) (le_of_lt hr))) := by
  have h2r : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
  refine List.ext_getElem ?_ ?_
  · simp [parityPrefixWord, flipWord, h2r]
  · intro idx hidx1 hidx2
    simp only [parityPrefixWord, flipWord, List.length_map, List.length_finRange,
      List.length_append] at hidx1 hidx2
    by_cases hlt : idx < 2 ^ r
    · rw [List.getElem_append_left (by simp [parityPrefixWord, hlt])]
      simp [parityPrefixWord]
    · have hge : 2 ^ r ≤ idx := Nat.le_of_not_lt hlt
      have hj : idx - 2 ^ r < 2 ^ r := by omega
      rw [List.getElem_append_right (by simp [parityPrefixWord, hge])]
      simp only [parityPrefixWord, flipWord, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      simp only [List.length_map, List.length_finRange]
      have hidx_eq : 2 ^ r + (idx - 2 ^ r) = idx := Nat.add_sub_cancel' hge
      have hsign := paritySign_lexEquiv_symm_add_two_pow L r hr (idx - 2 ^ r) hj
      rw [← hsign]
      congr 2
      ext
      exact hidx_eq.symm

private lemma parityPrefixWord_four_eq_PWord (L : ℕ) (hL : 3 ≤ L) :
    parityPrefixWord L (2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega)) = PWord := by
  have h2L : 2 ≤ L := by omega
  have h0 : paritySign ((lexEquiv L).symm 0) = 1 := by
    have hlex : (lexEquiv L).symm 0 = fun _ ↦ 0 := by
      rw [Equiv.symm_apply_eq]
      ext
      exact (lexEquiv_zero_eq (n := L)).symm
    rw [hlex]
    simp [paritySign]
  have h1 : paritySign ((lexEquiv L).symm ⟨1, lt_of_lt_of_le (by decide)
      (Nat.pow_le_pow_right (by decide) h2L)⟩) = -1 := by
    have hsign := paritySign_lexEquiv_symm_add_two_pow L 0 (by omega) 0 (by decide)
    simpa [h0] using hsign
  have h2 : paritySign ((lexEquiv L).symm ⟨2, lt_of_lt_of_le (by decide)
      (Nat.pow_le_pow_right (by decide) h2L)⟩) = -1 := by
    have hsign := paritySign_lexEquiv_symm_add_two_pow L 1 (by omega) 0 (by decide)
    simpa [h0] using hsign
  have h3 : paritySign ((lexEquiv L).symm ⟨3, lt_of_lt_of_le (by decide)
      (Nat.pow_le_pow_right (by decide) h2L)⟩) = 1 := by
    have hsign := paritySign_lexEquiv_symm_add_two_pow L 1 (by omega) 1 (by decide)
    simpa [h1] using hsign
  have h0' : paritySign ((lexEquiv L).symm ⟨0, lt_of_lt_of_le (by decide)
      (Nat.pow_le_pow_right (by decide) h2L)⟩) = 1 := h0
  simp only [parityPrefixWord, List.finRange, List.ofFn_succ, List.ofFn_zero, List.map_cons,
    List.map_nil, PWord, Fin.val_zero, Fin.val_succ, h0', h1, h2, h3]

/-- For every $2 \le r \le L$ with $L \ge 3$ (covering $k = r + 1 \ge 3$ in 1-based indexing), the
sign word preceding $2^r$ is a concatenation of $P$ and $N$ blocks. -/
theorem isPNWord_parityPrefixWord_two_pow (L r : ℕ) (hr2 : 2 ≤ r) (hrL : r ≤ L) (hL : 3 ≤ L) :
    IsPNWord (parityPrefixWord L (2 ^ r) (Nat.pow_le_pow_right (by decide) hrL)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr2
  clear hr2
  induction m with
  | zero =>
      have h4 : parityPrefixWord L (2 ^ (0 + 2)) (Nat.pow_le_pow_right (by decide) hrL) =
          parityPrefixWord L (2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega)) := by
        congr 1
      rw [h4, parityPrefixWord_four_eq_PWord L hL]
      simpa using IsPNWord.append_P IsPNWord.nil
  | succ m ih =>
      have hmL : m + 2 < L := by omega
      rw [parityPrefixWord_two_pow_succ L (m + 2) hmL]
      have hprev := ih (Nat.le_of_lt hmL)
      exact IsPNWord.append hprev (IsPNWord.flip hprev)

/-- Main anti-diagonal sign sequence of $2\widehat{\mathrm{Ent}}_n$ in $\{+1, -1\}$ of length
$4^n = 2^{2n}$. -/
def entSignWord (n : ℕ) : List ℤ :=
  parityPrefixWord (2 * n) (2 ^ (2 * n)) le_rfl

/-- For every positive integer $n \ge 1$, `entSignWord n` is a sequence of $P$ and $N$ blocks. -/
theorem isPNWord_entSignWord (n : ℕ) (hn : 1 ≤ n) : IsPNWord (entSignWord n) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h0 : paritySign ((lexEquiv 2).symm 0) = 1 := by
      have hlex : (lexEquiv 2).symm 0 = fun _ ↦ 0 := by
        rw [Equiv.symm_apply_eq]; ext; exact lexEquiv_zero_eq
      rw [hlex]; simp [paritySign]
    have h1 : paritySign ((lexEquiv 2).symm 1) = -1 := by
      have h := paritySign_lexEquiv_symm_add_two_pow 2 0 (by decide) 0 (by decide)
      simpa [h0] using h
    have h2 : paritySign ((lexEquiv 2).symm 2) = -1 := by
      have h := paritySign_lexEquiv_symm_add_two_pow 2 1 (by decide) 0 (by decide)
      simpa [h0] using h
    have h3 : paritySign ((lexEquiv 2).symm 3) = 1 := by
      have h := paritySign_lexEquiv_symm_add_two_pow 2 1 (by decide) 1 (by decide)
      simpa [h1] using h
    have hP : entSignWord 1 = PWord := by
      simp [entSignWord, parityPrefixWord, List.finRange, PWord, h0, h1, h2, h3]
    rw [hP]
    simpa using IsPNWord.append_P IsPNWord.nil
  · exact isPNWord_parityPrefixWord_two_pow (2 * n) (2 * n) (by omega) le_rfl (by omega)

private lemma lexEquiv_two_add (m : ℕ) (a : Fin (m + 2) → Fin 2) :
    (lexEquiv (m + 2) a : ℕ) =
      (a 0 : ℕ) * 2 ^ (m + 1) + (a 1 : ℕ) * 2 ^ m +
        (lexEquiv m (Fin.tail (Fin.tail a)) : ℕ) := by
  rw [lexEquiv_succ_val, lexEquiv_succ_val]
  simp [Fin.tail]
  ring

/-- For every $n : \mathbb{N}$, `entSignWord (n + 1)` satisfies the recursion
$S_{n+1} = S_n \overline{S_n} \overline{S_n} S_n$. -/
theorem entSignWord_succ (n : ℕ) :
    entSignWord (n + 1) =
      entSignWord n ++ flipWord (entSignWord n) ++
        flipWord (entSignWord n) ++ entSignWord n := by
  have h1 : entSignWord (n + 1) =
      parityPrefixWord (2 * (n + 1)) (2 ^ (2 * n + 1))
          (Nat.pow_le_pow_right (by decide) (by omega)) ++
        flipWord (parityPrefixWord (2 * (n + 1)) (2 ^ (2 * n + 1))
          (Nat.pow_le_pow_right (by decide) (by omega))) := by
    simpa [entSignWord, Nat.mul_add] using
      parityPrefixWord_two_pow_succ (2 * (n + 1)) (2 * n + 1) (by omega)
  have h2 : parityPrefixWord (2 * (n + 1)) (2 ^ (2 * n + 1))
      (Nat.pow_le_pow_right (by decide) (by omega)) =
      parityPrefixWord (2 * (n + 1)) (2 ^ (2 * n)) (Nat.pow_le_pow_right (by decide) (by omega)) ++
        flipWord (parityPrefixWord (2 * (n + 1)) (2 ^ (2 * n))
          (Nat.pow_le_pow_right (by decide) (by omega))) :=
    parityPrefixWord_two_pow_succ (2 * (n + 1)) (2 * n) (by omega)
  have hpref : parityPrefixWord (2 * (n + 1)) (2 ^ (2 * n))
      (Nat.pow_le_pow_right (by decide) (by omega)) = entSignWord n := by
    refine List.ext_getElem (by simp [entSignWord, parityPrefixWord]) fun idx h1' h2' ↦ ?_
    simp only [entSignWord, parityPrefixWord, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    have hidx : idx < 2 ^ (2 * n) := by simpa [parityPrefixWord] using h1'
    have hsymm : ∀ a b : Fin (2 * n) → Fin 2,
        paritySign (Fin.cons (0 : Fin 2) (Fin.cons (0 : Fin 2) a)) = paritySign a := fun a _ ↦ by
      rw [paritySign_succ, paritySign_succ]
      simp
    have hlex : (lexEquiv (2 * (n + 1))).symm
        ⟨idx, lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by decide) (by omega))⟩ =
        Fin.cons (0 : Fin 2) (Fin.cons (0 : Fin 2) ((lexEquiv (2 * n)).symm ⟨idx, hidx⟩)) := by
      rw [Equiv.symm_apply_eq]
      ext
      change idx = (lexEquiv (2 * n + 2)
        (Fin.cons (0 : Fin 2) (Fin.cons (0 : Fin 2) ((lexEquiv (2 * n)).symm ⟨idx, hidx⟩))) : ℕ)
      rw [lexEquiv_two_add (2 * n)]
      simp
    rw [hlex, hsymm _ ((lexEquiv (2 * n)).symm ⟨idx, hidx⟩)]
  rw [h1, h2, hpref, flipWord_append, flipWord_flipWord]
  simp only [List.append_assoc]

/-- Explicit $n = 1$ anti-diagonal sign word `entSignWord 1 = PWord` (`[1, -1, -1, 1]`). -/
theorem entSignWord_one : entSignWord 1 = PWord := by
  have h0 : paritySign ((lexEquiv 2).symm 0) = 1 := by
    have hlex : (lexEquiv 2).symm 0 = fun _ ↦ 0 := by
      rw [Equiv.symm_apply_eq]; ext; exact lexEquiv_zero_eq
    rw [hlex]; simp [paritySign]
  have h1 : paritySign ((lexEquiv 2).symm 1) = -1 := by
    have h := paritySign_lexEquiv_symm_add_two_pow 2 0 (by decide) 0 (by decide)
    simpa [h0] using h
  have h2 : paritySign ((lexEquiv 2).symm 2) = -1 := by
    have h := paritySign_lexEquiv_symm_add_two_pow 2 1 (by decide) 0 (by decide)
    simpa [h0] using h
  have h3 : paritySign ((lexEquiv 2).symm 3) = 1 := by
    have h := paritySign_lexEquiv_symm_add_two_pow 2 1 (by decide) 1 (by decide)
    simpa [h1] using h
  simp [entSignWord, parityPrefixWord, List.finRange, PWord, h0, h1, h2, h3]

/-- Explicit $n = 2$ anti-diagonal sign word `entSignWord 2 = PWord ++ NWord ++ NWord ++ PWord`. -/
theorem entSignWord_two : entSignWord 2 = PWord ++ NWord ++ NWord ++ PWord := by
  rw [entSignWord_succ 1, entSignWord_one, flipWord_PWord]

/-- Entrywise identification of the main anti-diagonal of `2 • entMatrix n` with `entSignWord n`.
-/
theorem two_smul_entMatrix_antiDiag_eq_entSignWord (n : ℕ) (p : Fin (2 ^ (2 * n))) :
    ((2 : ℂ) • entMatrix n) p (Fin.rev p) =
      ((entSignWord n)[p.1]'(by simp [entSignWord, parityPrefixWord]) : ℂ) := by
  simp only [Matrix.smul_apply, smul_eq_mul, entMatrix_apply, ↓reduceIte, entSignWord,
    parityPrefixWord, List.getElem_map, List.getElem_finRange]
  have hmul : (2 : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
  rw [← mul_assoc, hmul, one_mul, paritySign_cast]
  congr 2

/-- For every $n : \mathbb{N}$ (and in particular every positive integer $n \ge 1$),
$2\widehat{\mathrm{Ent}}_n$ is a symmetric anti-diagonal matrix whose main anti-diagonal entries
lie in $\{+1, -1\}$. -/
theorem two_smul_entMatrix_props (n : ℕ) :
    ((2 : ℂ) • entMatrix n).IsSymm ∧
      (∀ p q : Fin (2 ^ (2 * n)), q ≠ Fin.rev p → ((2 : ℂ) • entMatrix n) p q = 0) ∧
      (∀ p : Fin (2 ^ (2 * n)),
        ((2 : ℂ) • entMatrix n) p (Fin.rev p) = 1 ∨
          ((2 : ℂ) • entMatrix n) p (Fin.rev p) = -1) := by
  refine ⟨?_, ?_, ?_⟩
  · ext p q
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    rw [(isSymm_entMatrix n).apply p q]
  · intro p q hne
    simp [entMatrix_apply, hne]
  · intro p
    simp only [Matrix.smul_apply, smul_eq_mul, entMatrix_apply, ↓reduceIte]
    have hmul : (2 : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
    rw [← mul_assoc, hmul, one_mul, ← paritySign_cast]
    have hpm : paritySign ((lexEquiv (2 * n)).symm p) = 1 ∨
        paritySign ((lexEquiv (2 * n)).symm p) = -1 := by
      have hsq : paritySign ((lexEquiv (2 * n)).symm p) ^ 2 = 1 := by
        simp only [paritySign]
        rw [← Finset.prod_pow]
        exact Finset.prod_eq_one fun k _ ↦ by
          split_ifs <;> norm_num
      exact sq_eq_one_iff.mp hsq
    rcases hpm with h | h <;> simp [h]

/-- If $M$ is an $m \times m$ anti-diagonal matrix with main anti-diagonal entries
$d_a = M_{a, \mathrm{rev}\,a}$, then $\sigma_y^{\otimes 2} \otimes M$ (reindexed via
`finProdFinEquiv`) is an anti-diagonal $4m \times 4m$ matrix whose main anti-diagonal consists of
four blocks $(-d, d, d, -d)$. -/
theorem kronecker_pauliY_two_antiDiag {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (hM : ∀ a b : Fin m, b ≠ Fin.rev a → M a b = 0) :
    let K : Matrix (Fin (4 * m)) (Fin (4 * m)) ℂ :=
      (pauliYTensorPow 1 ⊗ₖ M).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
    (∀ p q : Fin (4 * m), q ≠ Fin.rev p → K p q = 0) ∧
      (∀ (q₄ : Fin 4) (a : Fin m),
        K (finProdFinEquiv (q₄, a)) (Fin.rev (finProdFinEquiv (q₄, a))) =
          (if q₄ = 0 ∨ q₄ = 3 then (-1 : ℂ) else 1) * M a (Fin.rev a)) := by
  intro K
  have hrev : ∀ (q₄ : Fin 4) (a : Fin m),
      Fin.rev (finProdFinEquiv (q₄, a)) = finProdFinEquiv (Fin.rev q₄, Fin.rev a) := by
    intro q₄ a
    ext
    simp only [Fin.val_rev, finProdFinEquiv, Equiv.coe_fn_mk]
    fin_cases q₄ <;> simp <;> omega
  have hY1 : ∀ q₄ r₄ : Fin 4,
      pauliYTensorPow 1 q₄ r₄ =
        if r₄ = Fin.rev q₄ then (if q₄ = 0 ∨ q₄ = 3 then (-1 : ℂ) else 1) else 0 := by
    have h00 : (lexEquiv 2).symm 0 = ![0, 0] := by
      rw [Equiv.symm_apply_eq]; ext; rfl
    have h01 : (lexEquiv 2).symm 1 = ![0, 1] := by
      rw [Equiv.symm_apply_eq]; ext; rfl
    have h10 : (lexEquiv 2).symm 2 = ![1, 0] := by
      rw [Equiv.symm_apply_eq]; ext; rfl
    have h11 : (lexEquiv 2).symm 3 = ![1, 1] := by
      rw [Equiv.symm_apply_eq]; ext; rfl
    intro q₄ r₄
    fin_cases q₄ <;> fin_cases r₄ <;>
      simp [pauliYTensorPow_apply, Fin.rev, h00, h01, h10, h11, bitSign_def, Fin.prod_univ_two]
  refine ⟨?_, ?_⟩
  · intro p q hpq
    obtain ⟨⟨q₄, a⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨r₄, b⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [hrev] at hpq
    simp only [K, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, hY1]
    by_cases hr : r₄ = Fin.rev q₄
    · subst hr
      have hab : b ≠ Fin.rev a := fun h ↦ hpq (congr_arg finProdFinEquiv (Prod.ext rfl h))
      rw [ite_eq_left rfl, hM a b hab, mul_zero]
    · rw [ite_eq_right hr, zero_mul]
  · intro q₄ a
    rw [hrev]
    simp [K, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hY1]

/-- Main anti-diagonal sign sequence of $\sigma_y^{\otimes 2n}$ in $\{+1, -1\}$ of length
$4^n = 2^{2n}$. -/
def pauliYSignWord (n : ℕ) : List ℤ :=
  (List.finRange (2 ^ (2 * n))).map fun p ↦ (-1 : ℤ) ^ n * paritySign ((lexEquiv (2 * n)).symm p)

/-- For every $n \ge 1$, `pauliYSignWord n` is a sequence of $P$ and $N$ blocks. -/
theorem isPNWord_pauliYSignWord (n : ℕ) (hn : 1 ≤ n) : IsPNWord (pauliYSignWord n) := by
  have hrel : pauliYSignWord n =
      if Even n then entSignWord n else flipWord (entSignWord n) := by
    refine List.ext_getElem
      (by split_ifs <;> simp [pauliYSignWord, entSignWord, parityPrefixWord, flipWord]) ?_
    intro idx h1 h2
    simp only [pauliYSignWord, List.getElem_map, List.getElem_finRange]
    split_ifs with hev
    · simp [entSignWord, parityPrefixWord, hev.neg_one_pow]
    · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
      simp [entSignWord, parityPrefixWord, flipWord, hodd.neg_one_pow]
  rw [hrel]
  split_ifs
  · exact isPNWord_entSignWord n hn
  · exact (isPNWord_entSignWord n hn).flip

/-- For every $n : \mathbb{N}$, `pauliYSignWord (n + 1)` satisfies the recursion
$T_{n+1} = \overline{T_n} T_n T_n \overline{T_n}$. -/
theorem pauliYSignWord_succ (n : ℕ) :
    pauliYSignWord (n + 1) =
      flipWord (pauliYSignWord n) ++ pauliYSignWord n ++
        pauliYSignWord n ++ flipWord (pauliYSignWord n) := by
  have hrel : ∀ m : ℕ, pauliYSignWord m =
      if Even m then entSignWord m else flipWord (entSignWord m) := fun m ↦ by
    refine List.ext_getElem
      (by split_ifs <;> simp [pauliYSignWord, entSignWord, parityPrefixWord, flipWord]) ?_
    intro idx h1 h2
    simp only [pauliYSignWord, List.getElem_map, List.getElem_finRange]
    split_ifs with hev
    · simp [entSignWord, parityPrefixWord, hev.neg_one_pow]
    · have hodd : Odd m := Nat.not_even_iff_odd.mp hev
      simp [entSignWord, parityPrefixWord, flipWord, hodd.neg_one_pow]
  rw [hrel (n + 1), hrel n, entSignWord_succ n]
  by_cases hev : Even n
  · have hnot : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hev
    simp [hev, hnot, flipWord_append, flipWord_flipWord, List.append_assoc]
  · have hev1 : Even (n + 1) := Nat.even_add_one.mpr hev
    simp [hev, hev1, flipWord_flipWord, List.append_assoc]

/-- Entrywise identification of the main anti-diagonal of `pauliYTensorPow n` with
`pauliYSignWord n`. -/
theorem pauliYTensorPow_antiDiag_eq_pauliYSignWord (n : ℕ) (p : Fin (2 ^ (2 * n))) :
    pauliYTensorPow n p (Fin.rev p) =
      ((pauliYSignWord n)[p.1]'(by simp [pauliYSignWord]) : ℂ) := by
  simp only [pauliYTensorPow_apply, ↓reduceIte, pauliYSignWord, List.getElem_map,
    List.getElem_finRange, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    paritySign_cast]
  congr 3

end SignWordsAndPropositions

/-! ### 5. Main Theorem 4.6 ($\widehat{\mathrm{Ent}}_n = \frac{(-1)^n}{2}\sigma_y^{\otimes 2n}$)
and Corollary 4.7 ($\tau_n(\psi) = 4|\mathrm{hdet}(\widehat{\psi})|^2$) -/

section MainTheoremAndCorollary

/-- For every $n : \mathbb{N}$ (and in particular every positive integer $n \ge 1$), the matrix
of the combinatorial hyperdeterminant $\widehat{\mathrm{Ent}}_n$ equals
$\frac{(-1)^n}{2}\sigma_y^{\otimes 2n}$. -/
theorem entMatrix_eq_pauliYTensorPow (n : ℕ) :
    entMatrix n = ((-1 : ℂ) ^ n / 2) • pauliYTensorPow n := by
  ext p q
  rw [entMatrix_apply, Matrix.smul_apply, smul_eq_mul, pauliYTensorPow_apply]
  split_ifs with h
  · have hsign : ((-1 : ℂ) ^ n / 2) * ((-1 : ℂ) ^ n * bitSign ((lexEquiv (2 * n)).symm p)) =
        (1 / 2 : ℂ) * bitSign ((lexEquiv (2 * n)).symm p) := by
      have hneg : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc ((-1 : ℂ) ^ n / 2) * ((-1 : ℂ) ^ n * bitSign ((lexEquiv (2 * n)).symm p))
          = (((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) / 2) * bitSign ((lexEquiv (2 * n)).symm p) := by ring
        _ = (1 / 2 : ℂ) * bitSign ((lexEquiv (2 * n)).symm p) := by rw [hneg]
    exact hsign.symm
  · rw [mul_zero]

/-- For every $n : \mathbb{N}$ and every $2n$-qubit state $\psi$, the $n$-tangle equals
$4|\mathrm{hdet}(\widehat{\psi})|^2$: $\tau_n(\psi) = 4|\mathrm{hdet}(\widehat{\psi})|^2$. -/
theorem nTangle_eq_four_mul_norm_sq_combinatorialHyperdet {n : ℕ}
    (ψ : QubitStateSpace (2 * n)) :
    nTangle ψ = 4 * ‖combinatorialHyperdet (toHypermatrix ψ)‖ ^ 2 := by
  let ψConj : QubitStateSpace (2 * n) :=
    WithLp.toLp 2 (fun i ↦ star (ψ.ofLp i))
  have hketConj : (ketLexEquiv (2 * n) ψConj).ofLp =
      fun q ↦ star ((ketLexEquiv (2 * n) ψ).ofLp q) := by
    ext q
    rfl
  have hinner : ⟪ketLexEquiv (2 * n) ψ, spinFlipKet ψ⟫_ℂ =
      2 * (-1 : ℂ) ^ n * star (combinatorialHyperdet (toHypermatrix ψ)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, spinFlipKet_def]
    have hstar : star (ketLexEquiv (2 * n) ψ).ofLp = (ketLexEquiv (2 * n) ψConj).ofLp :=
      hketConj.symm
    have hvec : (fun q ↦ star ((ketLexEquiv (2 * n) ψ).ofLp q)) =
        (ketLexEquiv (2 * n) ψConj).ofLp :=
      hketConj.symm
    rw [hstar, hvec]
    have hP : pauliYTensorPow n = (2 * (-1 : ℂ) ^ n) • entMatrix n := by
      rw [entMatrix_eq_pauliYTensorPow n, smul_smul]
      have hmul : (2 * (-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n / 2) = 1 := by
        have hneg : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]
          norm_num
        calc (2 * (-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n / 2)
            = (-1 : ℂ) ^ n * (-1 : ℂ) ^ n := by ring
          _ = 1 := hneg
      rw [hmul, one_smul]
    rw [hP, Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul,
      dotProduct_comm _ (ketLexEquiv (2 * n) ψConj).ofLp,
      dotProduct_ketLexEquiv_entMatrix_mulVec ψConj, toHypermatrix_star,
      combinatorialHyperdet_star]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hconj : ‖star (combinatorialHyperdet (toHypermatrix ψ))‖ =
      ‖combinatorialHyperdet (toHypermatrix ψ)‖ :=
    Complex.norm_conj _
  rw [nTangle_def, hinner, norm_mul, norm_mul, h2, norm_pow, norm_neg, norm_one, one_pow,
    mul_one, hconj]
  ring

end MainTheoremAndCorollary

/-! ### 6. SLOCC ($SL(2, \mathbb{C})^{2n}$) and LU ($SU(2)^{2n}$) invariance of $n$-tangle
and concrete $n = 1, 2$ entangled state witnesses -/

section InvarianceAndWitnesses

/-- Local SLOCC action of $A \in SL(2, \mathbb{C})^{2n}$ on a $2n$-qubit state $\psi$, defined by
multilinear contraction on $\widehat{\psi}$ transported back via `toHypermatrixEquiv (2 * n)`. -/
noncomputable def sloccAct {n : ℕ}
    (A : Fin (2 * n) → Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (ψ : QubitStateSpace (2 * n)) : QubitStateSpace (2 * n) :=
  (toHypermatrixEquiv (2 * n)).symm
    (Matrix.multilinearContract (fun k ↦ (A k : Matrix (Fin 2) (Fin 2) ℂ)) (toHypermatrix ψ))

/-- Definitional expansion of `sloccAct`. -/
theorem sloccAct_def {n : ℕ}
    (A : Fin (2 * n) → Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (ψ : QubitStateSpace (2 * n)) :
    sloccAct A ψ = (toHypermatrixEquiv (2 * n)).symm
      (Matrix.multilinearContract (fun k ↦ (A k : Matrix (Fin 2) (Fin 2) ℂ))
        (toHypermatrix ψ)) :=
  rfl

/-- Hypermatrix evaluation of `sloccAct`. -/
@[simp] theorem toHypermatrix_sloccAct {n : ℕ}
    (A : Fin (2 * n) → Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (ψ : QubitStateSpace (2 * n)) :
    toHypermatrix (sloccAct A ψ) =
      Matrix.multilinearContract (fun k ↦ (A k : Matrix (Fin 2) (Fin 2) ℂ)) (toHypermatrix ψ) :=
  rfl

/-- **SLOCC invariance of the $n$-tangle**: For any
$A_1, \dots, A_{2n} \in SL(2, \mathbb{C})$, $\tau_n((A_1 \otimes \cdots \otimes A_{2n})\psi) =
\tau_n(\psi)$. -/
theorem nTangle_slocc_invariant {n : ℕ}
    (A : Fin (2 * n) → Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (ψ : QubitStateSpace (2 * n)) :
    nTangle (sloccAct A ψ) = nTangle ψ := by
  rw [nTangle_eq_four_mul_norm_sq_combinatorialHyperdet,
    nTangle_eq_four_mul_norm_sq_combinatorialHyperdet, toHypermatrix_sloccAct,
    combinatorialHyperdet_multilinearContract_specialLinear]

/-- **LU invariance of the $n$-tangle**: Locally unitarily equivalent
$2n$-qubit states have identical $n$-tangle. -/
theorem nTangle_eq_of_areLUEquivalentStates {n : ℕ} {ψ φ : QubitStateSpace (2 * n)}
    (hLU : AreLUEquivalentStates ψ φ) :
    nTangle φ = nTangle ψ := by
  obtain ⟨U, hU⟩ := (areLUEquivalentStates_iff_areLUEquivalentHypermatrices ψ φ).mp hLU
  let A : Fin (2 * n) → Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    fun k ↦ ⟨U k, (Matrix.mem_specialUnitaryGroup_iff.mp (U k).2).2⟩
  have hφ : toHypermatrix φ = toHypermatrix (sloccAct A ψ) := by
    rw [toHypermatrix_sloccAct]
    exact hU
  rw [nTangle_eq_four_mul_norm_sq_combinatorialHyperdet,
    nTangle_eq_four_mul_norm_sq_combinatorialHyperdet, hφ, toHypermatrix_sloccAct,
    combinatorialHyperdet_multilinearContract_specialLinear]

/-- Two-qubit Bell state $|\Phi^+\rangle = \frac{1}{\sqrt{2}}(|00\rangle + |11\rangle)$ ($n = 1$).
-/
noncomputable def bellTwoQubit : QubitStateSpace 2 :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (compBasisKet ![0, 0] + compBasisKet ![1, 1])

@[simp] private lemma bellTwoQubit_apply (i : Fin 2 → Fin 2) :
    bellTwoQubit.ofLp i =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((if i = ![0, 0] then 1 else 0) + (if i = ![1, 1] then 1 else 0)) := by
  simp [bellTwoQubit, mul_add]

private lemma sum_fin2_fin2 {R : Type*} [AddCommMonoid R] (f : (Fin 2 → Fin 2) → R) :
    (∑ i : Fin 2 → Fin 2, f i) =
      f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← fin2PairEquiv.sum_comp]
  have h0 : ∀ x y : Fin 2, fin2PairEquiv (x, y) = ![x, y] := fun _ _ ↦ rfl
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, h0, add_assoc]

/-- `bellTwoQubit` is a normalized pure $2$-qubit state. -/
theorem isPureQubitState_bellTwoQubit : IsPureQubitState bellTwoQubit := by
  rw [isPureQubitState_iff_sum_norm_sq, sum_fin2_fin2]
  simp only [bellTwoQubit_apply]
  norm_num [Fin.ext_iff]

/-- Non-vacuity witness ($n = 1$): the $1$-tangle of `bellTwoQubit` equals `1`. -/
theorem nTangle_bellTwoQubit : nTangle (n := 1) bellTwoQubit = 1 := by
  rw [nTangle_eq_four_mul_norm_sq_combinatorialHyperdet, combinatorialHyperdet_two_qubit]
  simp only [bellTwoQubit_apply]
  norm_num
  have hpos : (0 : ℝ) < Real.sqrt 2 := by positivity
  rw [abs_of_pos hpos, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Four-qubit GHZ state $|\mathrm{GHZ}_4\rangle = \frac{1}{\sqrt{2}}(|0000\rangle + |1111\rangle)$
($n = 2$). -/
noncomputable def ghzFourQubit : QubitStateSpace 4 :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (compBasisKet ![0, 0, 0, 0] + compBasisKet ![1, 1, 1, 1])

@[simp] private lemma ghzFourQubit_apply (i : Fin 4 → Fin 2) :
    ghzFourQubit.ofLp i =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((if i = ![0, 0, 0, 0] then 1 else 0) + (if i = ![1, 1, 1, 1] then 1 else 0)) := by
  simp [ghzFourQubit, mul_add]

private lemma sum_fin4_fin2 {R : Type*} [AddCommMonoid R] (f : (Fin 4 → Fin 2) → R) :
    (∑ i : Fin 4 → Fin 2, f i) =
      f ![0, 0, 0, 0] + f ![0, 0, 0, 1] + f ![0, 0, 1, 0] + f ![0, 0, 1, 1] +
      f ![0, 1, 0, 0] + f ![0, 1, 0, 1] + f ![0, 1, 1, 0] + f ![0, 1, 1, 1] +
      f ![1, 0, 0, 0] + f ![1, 0, 0, 1] + f ![1, 0, 1, 0] + f ![1, 0, 1, 1] +
      f ![1, 1, 0, 0] + f ![1, 1, 0, 1] + f ![1, 1, 1, 0] + f ![1, 1, 1, 1] := by
  rw [← fin2QuadEquiv.sum_comp]
  have h0 : ∀ a b c d : Fin 2, fin2QuadEquiv ((a, b), (c, d)) = ![a, b, c, d] :=
    fun _ _ _ _ ↦ rfl
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, h0, add_assoc]

/-- `ghzFourQubit` is a normalized pure $4$-qubit state. -/
theorem isPureQubitState_ghzFourQubit : IsPureQubitState ghzFourQubit := by
  rw [isPureQubitState_iff_sum_norm_sq, sum_fin4_fin2]
  simp only [ghzFourQubit_apply]
  norm_num [Fin.ext_iff]

/-- Non-vacuity witness ($n = 2$): the $2$-tangle of `ghzFourQubit` equals `1`. -/
theorem nTangle_ghzFourQubit : nTangle (n := 2) ghzFourQubit = 1 := by
  rw [nTangle_eq_four_mul_norm_sq_combinatorialHyperdet, combinatorialHyperdet_four_qubit]
  simp only [ghzFourQubit_apply]
  norm_num
  have hpos : (0 : ℝ) < Real.sqrt 2 := by positivity
  rw [abs_of_pos hpos, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

end InvarianceAndWitnesses

end Papers.arxiv_2312_06944
