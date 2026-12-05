module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nai-Hui Chia, Ching-Yi Lai, Han-Hsuan Lin,
   "Efficient learning of $t$-doped stabilizer states with single-copy measurements",
   arXiv:2308.07014, https://arxiv.org/abs/2308.07014, DOI:
   https://doi.org/10.22331/q-2024-02-12-1250. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07014.MatrixConcentration
public import Papers.arxiv_2308_07014.SymplecticCounting

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MUB Classical Shadows and Matrix-Bernstein Concentration (`arXiv:2308.07014`, Lemma 9)

This module constructs a complete set of $2^n + 1$ mutually unbiased bases (MUBs) on $n$ qubits via
a symplectic spread of Lagrangian subspaces over $\mathbb{F}_{2^n}$, diagonalized by constructive
$O(n^2)$-gate Clifford circuits (`decodingCircuitOfGenerators`). It proves the exact Pauli basis
expansion, the 2-design MUB shadow channel identity, exact first- and second-moment bounds for the
single-copy MUB classical shadow estimator, and operator-norm concentration via
`matrix_bernstein_pmf`.

## Main definitions

* `Papers.arxiv_2308_07014.mubCircuit`: constructive `O(n^2)`-gate Clifford circuit diagonalizing
  the `k`-th MUB Lagrangian (`k : Fin (2 ^ n + 1)`).
* `Papers.arxiv_2308_07014.mubSamplePMF`: Born-rule distribution of one uniform MUB Clifford
  measurement `(k, y)` on a pure `n`-qubit state `ψ`.
* `Papers.arxiv_2308_07014.mubShadowMat`, `mubEmpiricalShadow`: single-shot and `M`-shot MUB
  classical shadow matrices.

## Main results

* `Papers.arxiv_2308_07014.mub_channel_eq`: exact 2-design MUB shadow channel identity
  $\sum_k \sum_y \langle y| U_k A U_k^\dagger |y\rangle U_k^\dagger |y\rangle\langle y| U_k
  = \mathrm{tr}(A)\, I + A$.
* `Papers.arxiv_2308_07014.mubShadow_concentrates`: Ahlswede–Winter operator-norm concentration
  for `M` i.i.d. single-copy MUB measurements.
-/

namespace Papers.arxiv_2308_07014

open InformationTheory.Coding Matrix
open scoped BigOperators Matrix InnerProductSpace MatrixOrder ComplexOrder

public section

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma zmod2_eq_add_iff (a b c : ZMod 2) : a = b + c ↔ c = a + b := by
  revert a b c; decide

private lemma zmod2_sign_sum (a b : ZMod 2) :
    (∑ c : ZMod 2, ((-1 : ℂ) ^ (c * a).val) * ((-1 : ℂ) ^ (c * b).val)) =
      if a = b then 2 else 0 := by
  have hsum : ∀ f : ZMod 2 → ℂ, (∑ c : ZMod 2, f c) = f 0 + f 1 := fun f ↦ Fin.sum_univ_two f
  rw [hsum]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [ZMod.val_zero, ZMod.val_one] <;> norm_num

/-! ### 1. Pauli basis completeness -/

/-- Canonical Hermitian Pauli operator `PauliOp.ofLocalFactors 0 v` associated with symplectic
vector `v : SymplecticSpace n`. -/
def hermPauli {n : ℕ} (v : SymplecticSpace n) : PauliOp (Fin n) :=
  PauliOp.ofLocalFactors 0 v

theorem hermPauli_mul_self {n : ℕ} (v : SymplecticSpace n) :
    hermPauli v * hermPauli v = 1 :=
  ofLocalFactors_zero_mul_self v

theorem hermPauli_xVec {n : ℕ} (v : SymplecticSpace n) :
    (hermPauli v).xVec = fun q ↦ (v q).1 := by
  ext q; simp [hermPauli, PauliOp.ofLocalFactors_def]

theorem hermPauli_zVec {n : ℕ} (v : SymplecticSpace n) :
    (hermPauli v).zVec = fun q ↦ (v q).2 := by
  ext q; simp [hermPauli, PauliOp.ofLocalFactors_def]

theorem hermPauli_symplecticVec {n : ℕ} (v : SymplecticSpace n) :
    (hermPauli v).symplecticVec = v := by
  ext q
  · simp [PauliOp.symplecticVec_apply, hermPauli_xVec]
  · simp [PauliOp.symplecticVec_apply, hermPauli_zVec]

theorem hermPauli_toMatrix_isHermitian {n : ℕ} (v : SymplecticSpace n) :
    (hermPauli v).toMatrix.IsHermitian := by
  rw [Matrix.IsHermitian]
  have h1 : (hermPauli v).toMatrixᴴ * (hermPauli v).toMatrix = 1 :=
    PauliOp.toMatrix_conjTranspose_mul_self (hermPauli v)
  have h2 : (hermPauli v).toMatrix * (hermPauli v).toMatrix = 1 := by
    rw [← PauliOp.toMatrix_mul, hermPauli_mul_self, PauliOp.toMatrix_one]
  calc (hermPauli v).toMatrixᴴ
      = (hermPauli v).toMatrixᴴ * ((hermPauli v).toMatrix * (hermPauli v).toMatrix) := by
          rw [h2, Matrix.mul_one]
    _ = ((hermPauli v).toMatrixᴴ * (hermPauli v).toMatrix) * (hermPauli v).toMatrix := by
          rw [Matrix.mul_assoc]
    _ = (hermPauli v).toMatrix := by rw [h1, Matrix.one_mul]

private lemma pauli_sum_entry {n : ℕ} (u v x y : Fin n → ZMod 2) :
    (∑ w : SymplecticSpace n, (hermPauli w).toMatrix v u * (hermPauli w).toMatrix x y) =
      if u = x ∧ v = y then ((2 ^ n : ℕ) : ℂ) else 0 := by
  have hconj : ∀ w : SymplecticSpace n,
      (hermPauli w).toMatrix v u = (starRingEnd ℂ) ((hermPauli w).toMatrix u v) := fun w ↦ by
    have hH := congrFun (congrFun (hermPauli_toMatrix_isHermitian w).eq v) u
    simpa [Matrix.conjTranspose_apply] using hH.symm
  simp_rw [hconj]
  let e : SymplecticSpace n ≃ (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
    { toFun := fun w ↦ (fun q ↦ (w q).1, fun q ↦ (w q).2)
      invFun := fun p q ↦ (p.1 q, p.2 q)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun p ↦
    (starRingEnd ℂ) ((hermPauli (e.symm p)).toMatrix u v) *
      (hermPauli (e.symm p)).toMatrix x y) fun w ↦ by simp [e]]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (a b : Fin n → ZMod 2),
      (starRingEnd ℂ) ((hermPauli (e.symm (a, b))).toMatrix u v) *
        (hermPauli (e.symm (a, b))).toMatrix x y =
        if a = u + v ∧ a = x + y then
          ∏ q : Fin n, ((-1 : ℂ) ^ (b q * v q).val) * ((-1 : ℂ) ^ (b q * y q).val)
        else 0 := by
    intro a b
    have hxvec : (hermPauli (e.symm (a, b))).xVec = a := by
      ext q; simp [hermPauli, e, PauliOp.ofLocalFactors_def]
    have hzvec : (hermPauli (e.symm (a, b))).zVec = b := by
      ext q; simp [hermPauli, e, PauliOp.ofLocalFactors_def]
    rw [PauliOp.toMatrix_apply, PauliOp.toMatrix_apply, hxvec, hzvec]
    have hiff1' : u = v + a ↔ a = u + v := by
      constructor
      · intro h; ext q; exact (zmod2_eq_add_iff (u q) (v q) (a q)).mp (congrFun h q)
      · intro h; ext q; exact (zmod2_eq_add_iff (u q) (v q) (a q)).mpr (congrFun h q)
    have hiff2' : x = y + a ↔ a = x + y := by
      constructor
      · intro h; ext q; exact (zmod2_eq_add_iff (x q) (y q) (a q)).mp (congrFun h q)
      · intro h; ext q; exact (zmod2_eq_add_iff (x q) (y q) (a q)).mpr (congrFun h q)
    by_cases h1 : a = u + v
    · by_cases h2 : a = x + y
      · rw [ite_eq_left (hiff1'.mpr h1), ite_eq_left (hiff2'.mpr h2), ite_eq_left ⟨h1, h2⟩]
        set ph := (hermPauli (e.symm (a, b))).phase.val
        have hI : (starRingEnd ℂ) (Complex.I ^ ph) * Complex.I ^ ph = 1 := by
          rw [map_pow, ← mul_pow, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_pow]
        have hconj_prod :
            (starRingEnd ℂ) (∏ q : Fin n, (-1 : ℂ) ^ (b q * v q).val) =
              ∏ q : Fin n, (-1 : ℂ) ^ (b q * v q).val := by
          rw [map_prod]
          refine Finset.prod_congr rfl fun q _ ↦ ?_
          rw [map_pow, map_neg, map_one]
        rw [map_mul, hconj_prod]
        calc (starRingEnd ℂ) (Complex.I ^ ph) * (∏ q, (-1 : ℂ) ^ (b q * v q).val) *
              (Complex.I ^ ph * ∏ q, (-1 : ℂ) ^ (b q * y q).val)
            = ((starRingEnd ℂ) (Complex.I ^ ph) * Complex.I ^ ph) *
                ((∏ q, (-1 : ℂ) ^ (b q * v q).val) * ∏ q, (-1 : ℂ) ^ (b q * y q).val) := by ring
          _ = ∏ q, ((-1 : ℂ) ^ (b q * v q).val) * ((-1 : ℂ) ^ (b q * y q).val) := by
              rw [hI, one_mul, Finset.prod_mul_distrib]
      · rw [ite_eq_right (fun h ↦ h2 (hiff2'.mp h)), mul_zero,
          ite_eq_right (fun h ↦ h2 h.2)]
    · rw [ite_eq_right (fun h ↦ h1 (hiff1'.mp h)), map_zero, zero_mul,
        ite_eq_right (fun h ↦ h1 h.1)]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (u + v)]
  · by_cases huv : u + v = x + y
    · have hb_sum :
          (∑ b : Fin n → ZMod 2,
            ∏ q : Fin n, ((-1 : ℂ) ^ (b q * v q).val) * ((-1 : ℂ) ^ (b q * y q).val)) =
            if v = y then ((2 ^ n : ℕ) : ℂ) else 0 := by
        rw [← Fintype.prod_sum (fun q c ↦ ((-1 : ℂ) ^ (c * v q).val) * ((-1 : ℂ) ^ (c * y q).val))]
        simp_rw [zmod2_sign_sum]
        by_cases hvy : v = y
        · subst hvy; simp
        · rw [ite_eq_right hvy]
          have hex : ∃ q : Fin n, v q ≠ y q := by
            by_contra hall
            push Not at hall
            exact hvy (funext hall)
          rcases hex with ⟨q₀, hq₀⟩
          exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [hq₀])
      have hcond :
          (∑ b : Fin n → ZMod 2,
            if u + v = u + v ∧ u + v = x + y then
              ∏ q : Fin n, ((-1 : ℂ) ^ (b q * v q).val) * ((-1 : ℂ) ^ (b q * y q).val)
            else 0) =
          ∑ b : Fin n → ZMod 2,
            ∏ q : Fin n, ((-1 : ℂ) ^ (b q * v q).val) * ((-1 : ℂ) ^ (b q * y q).val) :=
        Finset.sum_congr rfl fun _ _ ↦ ite_eq_left ⟨rfl, huv⟩
      rw [hcond, hb_sum]
      by_cases hvy : v = y
      · have hux : u = x := by
          subst hvy
          ext q
          have hq : u q + v q = x q + v q := congrFun huv q
          have hadd : u q + v q + v q = x q + v q + v q := by rw [hq]
          simpa [add_assoc, zmod2_add_self] using hadd
        rw [ite_eq_left hvy, ite_eq_left ⟨hux, hvy⟩]
      · rw [ite_eq_right hvy, ite_eq_right fun h ↦ hvy h.2]
    · have hnot : ¬ (u = x ∧ v = y) := fun ⟨h1, h2⟩ ↦ huv (by rw [h1, h2])
      rw [ite_eq_right hnot]
      exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h ↦ huv h.2
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h ↦ ha h.1
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact Pauli basis expansion of any $2^n \times 2^n$ complex matrix:
$\sum_{w \in \mathbb{F}_2^{2n}} \mathrm{tr}(P_w A)\, P_w = 2^n A$. -/
theorem pauli_basis_expansion {n : ℕ}
    (A : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    (∑ w : SymplecticSpace n, ((hermPauli w).toMatrix * A).trace • (hermPauli w).toMatrix) =
      ((2 ^ n : ℕ) : ℂ) • A := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply]
  calc ∑ w : SymplecticSpace n,
          (∑ v : Fin n → ZMod 2, ∑ u : Fin n → ZMod 2, (hermPauli w).toMatrix v u * A u v) *
            (hermPauli w).toMatrix x y
      = ∑ w : SymplecticSpace n, ∑ v : Fin n → ZMod 2, ∑ u : Fin n → ZMod 2,
          A u v * ((hermPauli w).toMatrix v u * (hermPauli w).toMatrix x y) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
    _ = ∑ v : Fin n → ZMod 2, ∑ u : Fin n → ZMod 2,
          A u v *
            ∑ w : SymplecticSpace n, (hermPauli w).toMatrix v u * (hermPauli w).toMatrix x y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ((2 ^ n : ℕ) : ℂ) * A x y := by
        simp_rw [pauli_sum_entry]
        rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single x]
          · simp [mul_comm]
          · intro u _ hux; simp [hux]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro v _ hvy
          exact Finset.sum_eq_zero fun u _ ↦ by simp [hvy]
        · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### 2. Symplectic spread of $2^n + 1$ MUB Lagrangians over $\mathbb{F}_{2^n}$ -/

private noncomputable def gfBasis (n : ℕ) (hn : n ≠ 0) :
    Module.Basis (Fin n) (ZMod 2) (GaloisField 2 n) :=
  (Module.finBasis (ZMod 2) (GaloisField 2 n)).reindex
    (finCongr (GaloisField.finrank 2 hn))

private noncomputable def gfDualBasis (n : ℕ) (hn : n ≠ 0) :
    Module.Basis (Fin n) (ZMod 2) (GaloisField 2 n) :=
  (Algebra.traceForm (ZMod 2) (GaloisField 2 n)).dualBasis
    (traceForm_nondegenerate (ZMod 2) (GaloisField 2 n)) (gfBasis n hn)

private lemma gf_dot_repr_dualBasis {n : ℕ} (hn : n ≠ 0) (x z : GaloisField 2 n) :
    (∑ i : Fin n, (gfBasis n hn).repr x i * (gfDualBasis n hn).repr z i) =
      Algebra.trace (ZMod 2) (GaloisField 2 n) (z * x) := by
  have h1 : ∀ i : Fin n,
      (gfDualBasis n hn).repr z i =
        Algebra.traceForm (ZMod 2) (GaloisField 2 n) z (gfBasis n hn i) := fun i ↦
    LinearMap.BilinForm.dualBasis_repr_apply (traceForm_nondegenerate (ZMod 2) (GaloisField 2 n))
      (gfBasis n hn) z i
  simp_rw [h1]
  have h2 :
      (∑ i : Fin n, (gfBasis n hn).repr x i *
          Algebra.traceForm (ZMod 2) (GaloisField 2 n) z (gfBasis n hn i)) =
        Algebra.traceForm (ZMod 2) (GaloisField 2 n) z
          (∑ i : Fin n, (gfBasis n hn).repr x i • gfBasis n hn i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  rw [h2, (gfBasis n hn).sum_repr x, Algebra.traceForm_apply]

private noncomputable def gfEquivFin (n : ℕ) (hn : n ≠ 0) :
    Fin (2 ^ n) ≃ GaloisField 2 n :=
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn])).symm

/-- Constructive tuple of `n` independent commuting Hermitian Pauli generators for the `k`-th
mutually unbiased basis (`k : Fin (2 ^ n + 1)`): for `k < 2^n`, the Lagrangian graph
`{(x, α x) | x ∈ GF(2^n)}`; for `k = 2^n`, the computational `Z`-basis `{Z_0, …, Z_{n-1}}`. -/
noncomputable def mubGen (n : ℕ) (k : Fin (2 ^ n + 1)) : Fin n → PauliOp (Fin n) :=
  if hn : n = 0 then
    fun i ↦ (hn ▸ i).elim0
  else
    if hk : k.1 < 2 ^ n then
      let α := gfEquivFin n hn ⟨k.1, hk⟩
      fun i ↦ hermPauli fun j ↦
        (if j = i then (1 : ZMod 2) else 0,
          (gfDualBasis n hn).repr (α * gfBasis n hn i) j)
    else
      fun i ↦ singleZPauli i

theorem mubGen_mul_self (n : ℕ) (k : Fin (2 ^ n + 1)) (i : Fin n) :
    mubGen n k i * mubGen n k i = 1 := by
  unfold mubGen
  split_ifs with hn hk
  · exact (hn ▸ i).elim0
  · exact hermPauli_mul_self _
  · exact singleZPauli_mul_self i

private lemma equivFunOnFinite_symm_apply {n : ℕ} (f : Fin n → ZMod 2) (q : Fin n) :
    Finsupp.equivFunOnFinite.symm f q = f q :=
  rfl

private lemma finsupp_sum_apply {ι κ M : Type*} [AddCommMonoid M]
    (s : Finset κ) (f : κ → ι →₀ M) (j : ι) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private lemma mubGen_symplecticVec_linearComb (n : ℕ) (hn : n ≠ 0) (k : Fin (2 ^ n + 1))
    (hk : k.1 < 2 ^ n) (c : Fin n → ZMod 2) :
    let α := gfEquivFin n hn ⟨k.1, hk⟩
    let x := ∑ i : Fin n, c i • gfBasis n hn i
    (∑ i : Fin n, c i • (mubGen n k i).symplecticVec) =
      fun j ↦ ((gfBasis n hn).repr x j, (gfDualBasis n hn).repr (α * x) j) := by
  intro α x
  ext j
  · simp only [Finset.sum_apply, Pi.smul_apply, Prod.smul_fst, smul_eq_mul, Prod.fst_sum]
    have hx_repr : (gfBasis n hn).repr x j = c j := by
      dsimp only [x]
      rw [map_sum, finsupp_sum_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hx_repr, Finset.sum_eq_single j]
    · simp [mubGen, hn, hk, PauliOp.symplecticVec_apply, hermPauli_xVec]
    · intro i _ hij
      simp [mubGen, hn, hk, PauliOp.symplecticVec_apply, hermPauli_xVec, Ne.symm hij]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [Finset.sum_apply, Pi.smul_apply, Prod.smul_snd, smul_eq_mul, Prod.snd_sum]
    have hmul : α * x = ∑ i : Fin n, c i • (α * gfBasis n hn i) := by
      dsimp only [x]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.mul_smul_comm]
    rw [hmul, map_sum, finsupp_sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mubGen, hn, hk, PauliOp.symplecticVec_apply, hermPauli_zVec, α]

theorem mubGen_commute (n : ℕ) (k : Fin (2 ^ n + 1)) (i j : Fin n) :
    Commute (mubGen n k i) (mubGen n k j) := by
  rw [PauliOp.commute_iff_symplecticInner_eq_zero]
  by_cases hn : n = 0
  · exact (hn ▸ i).elim0
  · by_cases hk : k.1 < 2 ^ n
    · set α := gfEquivFin n hn ⟨k.1, hk⟩
      have hi : (mubGen n k i).symplecticVec =
          fun q ↦ ((gfBasis n hn).repr (gfBasis n hn i) q,
            (gfDualBasis n hn).repr (α * gfBasis n hn i) q) := by
        ext q
        · simp [mubGen, hn, hk, PauliOp.symplecticVec_apply, hermPauli_xVec,
            Finsupp.single_apply, eq_comm]
        · simp [mubGen, hn, hk, PauliOp.symplecticVec_apply, hermPauli_zVec, α]
      have hj : (mubGen n k j).symplecticVec =
          fun q ↦ ((gfBasis n hn).repr (gfBasis n hn j) q,
            (gfDualBasis n hn).repr (α * gfBasis n hn j) q) := by
        ext q
        · simp [mubGen, hn, hk, PauliOp.symplecticVec_apply, hermPauli_xVec,
            Finsupp.single_apply, eq_comm]
        · simp [mubGen, hn, hk, PauliOp.symplecticVec_apply, hermPauli_zVec, α]
      rw [hi, hj, PauliOp.symplecticInner_def, Finset.sum_add_distrib]
      rw [gf_dot_repr_dualBasis hn (gfBasis n hn i) (α * gfBasis n hn j)]
      have hswap :
          (∑ q : Fin n, (gfDualBasis n hn).repr (α * gfBasis n hn i) q *
              (gfBasis n hn).repr (gfBasis n hn j) q) =
            Algebra.trace (ZMod 2) (GaloisField 2 n) (α * gfBasis n hn i * gfBasis n hn j) := by
        rw [← gf_dot_repr_dualBasis hn (gfBasis n hn j) (α * gfBasis n hn i)]
        exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
      rw [hswap]
      have hcomm : α * gfBasis n hn j * gfBasis n hn i = α * gfBasis n hn i * gfBasis n hn j := by
        ring
      rw [hcomm, zmod2_add_self]
    · simp only [mubGen, hn, hk, ↓reduceDIte, PauliOp.symplecticInner_def]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      simp [PauliOp.symplecticVec_apply]

theorem mubGen_linearIndependent (n : ℕ) (k : Fin (2 ^ n + 1)) :
    LinearIndependent (ZMod 2) (fun i : Fin n ↦ (mubGen n k i).symplecticVec) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_cases hn : n = 0
  · exact (hn ▸ i).elim0
  · by_cases hk : k.1 < 2 ^ n
    · have hi := congrArg Prod.fst (congrFun hc i)
      simp only [Finset.sum_apply, Pi.smul_apply, Prod.smul_fst, smul_eq_mul, Prod.fst_sum,
        Pi.zero_apply, Prod.fst_zero] at hi
      rw [Finset.sum_eq_single i] at hi
      · simpa [mubGen, hn, hk, PauliOp.symplecticVec_apply, hermPauli_xVec] using hi
      · intro j _ hji
        simp [mubGen, hn, hk, PauliOp.symplecticVec_apply, hermPauli_xVec, Ne.symm hji]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hi := congrArg Prod.snd (congrFun hc i)
      simp only [Finset.sum_apply, Pi.smul_apply, Prod.smul_snd, smul_eq_mul, Prod.snd_sum,
        Pi.zero_apply, Prod.snd_zero] at hi
      rw [Finset.sum_eq_single i] at hi
      · simpa [mubGen, hn, hk, PauliOp.symplecticVec_apply] using hi
      · intro j _ hji
        simp [mubGen, hn, hk, PauliOp.symplecticVec_apply, Pi.single_eq_of_ne (Ne.symm hji)]
      · intro h; exact (h (Finset.mem_univ _)).elim

/-- The `k`-th maximal (rank-`n`) MUB stabilizer code (`k : Fin (2 ^ n + 1)`). -/
noncomputable def mubCode (n : ℕ) (k : Fin (2 ^ n + 1)) : StabilizerCode (Fin n) :=
  stabilizerOfGenerators (mubGen n k) (mubGen_mul_self n k)
    (mubGen_commute n k) (mubGen_linearIndependent n k)

theorem stabilizerRank_mubCode (n : ℕ) (k : Fin (2 ^ n + 1)) :
    stabilizerRank (mubCode n k) = n :=
  stabilizerRank_stabilizerOfGenerators (mubGen n k) (mubGen_mul_self n k)
    (mubGen_commute n k) (mubGen_linearIndependent n k)

private lemma mem_mubCode_symplecticSubspace_iff (n : ℕ) (hn : n ≠ 0) (k : Fin (2 ^ n + 1))
    (v : SymplecticSpace n) :
    v ∈ (mubCode n k).symplecticSubspace ↔
      if hk : k.1 < 2 ^ n then
        let α := gfEquivFin n hn ⟨k.1, hk⟩
        (gfDualBasis n hn).repr.symm (Finsupp.equivFunOnFinite.symm fun q ↦ (v q).2) =
          α * (gfBasis n hn).repr.symm (Finsupp.equivFunOnFinite.symm fun q ↦ (v q).1)
      else
        ∀ q : Fin n, (v q).1 = 0 := by
  rw [mubCode, symplecticSubspace_stabilizerOfGenerators, Submodule.mem_span_range_iff_exists_fun]
  split_ifs with hk
  · set α := gfEquivFin n hn ⟨k.1, hk⟩
    constructor
    · rintro ⟨c, hc⟩
      have hlin := mubGen_symplecticVec_linearComb n hn k hk c
      rw [hlin] at hc
      set x := ∑ i : Fin n, c i • gfBasis n hn i
      have hx_eq :
          (gfBasis n hn).repr.symm (Finsupp.equivFunOnFinite.symm fun q ↦ (v q).1) = x := by
        apply (gfBasis n hn).repr.injective
        ext q
        have hq := congrArg Prod.fst (congrFun hc q)
        simpa [equivFunOnFinite_symm_apply] using hq.symm
      have hz_eq :
          (gfDualBasis n hn).repr.symm (Finsupp.equivFunOnFinite.symm fun q ↦ (v q).2) =
            α * x := by
        apply (gfDualBasis n hn).repr.injective
        ext q
        have hq := congrArg Prod.snd (congrFun hc q)
        simpa [equivFunOnFinite_symm_apply] using hq.symm
      rw [hx_eq, hz_eq]
    · intro hrel
      set x := (gfBasis n hn).repr.symm (Finsupp.equivFunOnFinite.symm fun q ↦ (v q).1)
      refine ⟨fun i ↦ (gfBasis n hn).repr x i, ?_⟩
      rw [mubGen_symplecticVec_linearComb n hn k hk]
      have hsumx : (∑ i : Fin n, (gfBasis n hn).repr x i • gfBasis n hn i) = x :=
        (gfBasis n hn).sum_repr x
      rw [hsumx]
      ext q
      · simp [x]
      · rw [← hrel]
        simp
  · constructor
    · rintro ⟨c, hc⟩ q
      have hq := congrArg Prod.fst (congrFun hc q)
      rw [← hq]
      simp [mubGen, hn, hk, PauliOp.symplecticVec_apply, Prod.fst_sum]
    · intro hv1
      refine ⟨fun i ↦ (v i).2, ?_⟩
      ext q
      · simp [mubGen, hn, hk, PauliOp.symplecticVec_apply, Prod.fst_sum, hv1 q]
      · simp only [Finset.sum_apply, Pi.smul_apply, Prod.smul_snd, smul_eq_mul, Prod.snd_sum]
        rw [Finset.sum_eq_single q]
        · simp [mubGen, hn, hk, PauliOp.symplecticVec_apply]
        · intro i _ hiq
          simp [mubGen, hn, hk, PauliOp.symplecticVec_apply, Pi.single_eq_of_ne (Ne.symm hiq)]
        · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Symplectic spread exact-cover theorem**: every nonzero symplectic vector
$v \in \mathbb{F}_2^{2n} \setminus \{0\}$ lies in **exactly one** of the $2^n + 1$ MUB Lagrangians
`mubCode n k`. -/
theorem mubSpread_existsUnique {n : ℕ} {v : SymplecticSpace n} (hv : v ≠ 0) :
    ∃! k : Fin (2 ^ n + 1), v ∈ (mubCode n k).symplecticSubspace := by
  have hn : n ≠ 0 := by
    intro h0
    subst h0
    exact hv (funext fun i ↦ i.elim0)
  set x := (gfBasis n hn).repr.symm (Finsupp.equivFunOnFinite.symm fun q ↦ (v q).1)
  set z := (gfDualBasis n hn).repr.symm (Finsupp.equivFunOnFinite.symm fun q ↦ (v q).2)
  by_cases hx : x = 0
  · have hv1 : ∀ q : Fin n, (v q).1 = 0 := fun q ↦ by
      have h := congrArg (fun a ↦ (gfBasis n hn).repr a q) hx
      simpa [x, equivFunOnFinite_symm_apply] using h
    have hz : z ≠ 0 := by
      intro hz0
      apply hv
      ext q
      · exact hv1 q
      · have h := congrArg (fun a ↦ (gfDualBasis n hn).repr a q) hz0
        simpa [z, equivFunOnFinite_symm_apply] using h
    refine ⟨Fin.last (2 ^ n), ?_, ?_⟩
    · dsimp only
      rw [mem_mubCode_symplecticSubspace_iff n hn]
      simp [hv1]
    · intro k hk
      rw [mem_mubCode_symplecticSubspace_iff n hn] at hk
      by_cases hlt : k.1 < 2 ^ n
      · simp only [hlt, ↓reduceDIte] at hk
        change z = gfEquivFin n hn ⟨k.1, hlt⟩ * x at hk
        rw [hx, mul_zero] at hk
        exact (hz hk).elim
      · ext; dsimp; omega
  · set α : GaloisField 2 n := z * x⁻¹
    set idx : Fin (2 ^ n) := (gfEquivFin n hn).symm α
    refine ⟨⟨idx.1, by omega⟩, ?_, ?_⟩
    · dsimp only
      rw [mem_mubCode_symplecticSubspace_iff n hn]
      simp only [idx.2, ↓reduceDIte]
      change z = gfEquivFin n hn idx * x
      simp [idx, α, mul_assoc, inv_mul_cancel₀ hx]
    · intro k hk
      rw [mem_mubCode_symplecticSubspace_iff n hn] at hk
      by_cases hlt : k.1 < 2 ^ n
      · simp only [hlt, ↓reduceDIte] at hk
        change z = gfEquivFin n hn ⟨k.1, hlt⟩ * x at hk
        have hα : gfEquivFin n hn ⟨k.1, hlt⟩ = α := by
          dsimp only [α]
          rw [hk, mul_assoc, mul_inv_cancel₀ hx, mul_one]
        have hidx : (⟨k.1, hlt⟩ : Fin (2 ^ n)) = idx := by
          apply (gfEquivFin n hn).injective
          simpa [idx] using hα
        exact Fin.ext (congrArg (Fin.val (n := 2 ^ n)) hidx)
      · simp only [hlt, ↓reduceDIte] at hk
        have hx0 : x = 0 := by
          apply (gfBasis n hn).repr.injective
          ext q
          simp [x, hk q]
        exact (hx hx0).elim

/-- Constructive Clifford circuit diagonalizing the `k`-th MUB Lagrangian onto `Z_0, …, Z_{n-1}`. -/
noncomputable def mubCircuit (n : ℕ) (k : Fin (2 ^ n + 1)) : CliffordCircuit n :=
  (decodingCircuitOfGenerators le_rfl (mubGen n k)).val

theorem mubCircuit_length_le (n : ℕ) (k : Fin (2 ^ n + 1)) :
    (mubCircuit n k).length ≤ n * (3 * n + 9) :=
  decodingCircuitOfGenerators_length_le le_rfl (mubGen n k)

theorem mubCircuit_ops_le (n : ℕ) (k : Fin (2 ^ n + 1)) :
    (decodingCircuitOfGenerators le_rfl (mubGen n k)).ops ≤ n * (14 * n ^ 2) :=
  decodingCircuitOfGenerators_ops_le le_rfl (mubGen n k)

/-! ### 3. Exact 2-design MUB shadow channel identity -/

/-- Rank-1 computational-basis projector $|y\rangle\langle y|$. -/
def projKet {n : ℕ} (y : Fin n → ZMod 2) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun a b ↦ if a = y ∧ b = y then 1 else 0

theorem projKet_apply {n : ℕ} (y a b : Fin n → ZMod 2) :
    projKet y a b = if a = y ∧ b = y then 1 else 0 := by
  rfl

theorem projKet_isHermitian {n : ℕ} (y : Fin n → ZMod 2) : (projKet y).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, projKet_apply]
  by_cases h : b = y ∧ a = y
  · simp [h.1, h.2]
  · have h' : ¬ (a = y ∧ b = y) := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩
    simp [h, h']

theorem projKet_mul_self {n : ℕ} (y : Fin n → ZMod 2) :
    projKet y * projKet y = projKet y := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · by_cases ha : a = y <;> by_cases hb : b = y <;> simp [projKet_apply, ha, hb]
  · intro c _ hcy; simp [projKet_apply, hcy]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem projKet_eq_pureState {n : ℕ} (y : Fin n → ZMod 2) :
    projKet y = Cslib.Quantum.pureState (EuclideanSpace.single y (1 : ℂ)) := by
  ext a b
  simp only [projKet_apply, Cslib.Quantum.pureState_apply]
  by_cases ha : a = y
  · subst ha
    by_cases hb : b = a
    · subst hb; simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, hb]
  · simp [EuclideanSpace.single, ha]

/-- Rank-1 MUB frame projector $U_k^\dagger |y\rangle\langle y| U_k$. -/
noncomputable def mubFrameProj (n : ℕ) (k : Fin (2 ^ n + 1)) (y : Fin n → ZMod 2) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  (CliffordCircuit.toMatrix (mubCircuit n k))ᴴ * projKet y *
    CliffordCircuit.toMatrix (mubCircuit n k)

theorem mubFrameProj_isHermitian (n : ℕ) (k : Fin (2 ^ n + 1)) (y : Fin n → ZMod 2) :
    (mubFrameProj n k y).IsHermitian := by
  rw [mubFrameProj, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (projKet_isHermitian y).eq, Matrix.mul_assoc]

theorem mubFrameProj_mul_self (n : ℕ) (k : Fin (2 ^ n + 1)) (y : Fin n → ZMod 2) :
    mubFrameProj n k y * mubFrameProj n k y = mubFrameProj n k y := by
  dsimp only [mubFrameProj]
  set U := CliffordCircuit.toMatrix (mubCircuit n k)
  have hU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff).mp (CliffordCircuit.toMatrix_mem_unitaryGroup (mubCircuit n k))
  calc Uᴴ * projKet y * U * (Uᴴ * projKet y * U)
      = Uᴴ * projKet y * (U * Uᴴ) * projKet y * U := by simp only [Matrix.mul_assoc]
    _ = Uᴴ * (projKet y * projKet y) * U := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Uᴴ * projKet y * U := by rw [projKet_mul_self]

theorem mubFrameProj_opNorm_le (n : ℕ) (k : Fin (2 ^ n + 1)) (y : Fin n → ZMod 2)
    (x : QubitHilbert (Fin n)) :
    ‖(mubFrameProj n k y).toEuclideanLin x‖ ≤ ‖x‖ := by
  let U := CliffordCircuit.toMatrix (mubCircuit n k)
  have hU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp (CliffordCircuit.toMatrix_mem_unitaryGroup (mubCircuit n k))
  have hUU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff).mp (CliffordCircuit.toMatrix_mem_unitaryGroup (mubCircuit n k))
  have hP_pos : (mubFrameProj n k y).PosSemidef := by
    have hproj_psd : (projKet y).PosSemidef := by
      rw [projKet_eq_pureState]
      exact Cslib.Quantum.posSemidef_pureState _
    simpa [mubFrameProj] using hproj_psd.conjTranspose_mul_mul_same U
  have h1sub : (1 - mubFrameProj n k y).PosSemidef := by
    have hdiag : (1 - projKet y).PosSemidef := by
      have hdeq : 1 - projKet y =
          Matrix.diagonal (fun a : Fin n → ZMod 2 ↦ if a = y then (0 : ℂ) else 1) := by
        ext a b
        simp only [Matrix.sub_apply, Matrix.one_apply, projKet_apply, Matrix.diagonal_apply]
        by_cases hab : a = b
        · subst hab; by_cases hay : a = y <;> simp [hay]
        · have hnot : ¬ (a = y ∧ b = y) := fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)
          simp [hab, hnot]
      rw [hdeq, Matrix.posSemidef_diagonal_iff]
      intro a
      split_ifs
      · exact le_rfl
      · rw [Complex.le_def]; exact ⟨by norm_num, by simp⟩
    have heq : 1 - mubFrameProj n k y = Uᴴ * (1 - projKet y) * U := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU]; rfl
    rw [heq]
    exact hdiag.conjTranspose_mul_mul_same U
  have hsq : ‖(mubFrameProj n k y).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hnorm_sq : ‖(mubFrameProj n k y).toEuclideanLin x‖ ^ 2 =
        ((mubFrameProj n k y * Cslib.Quantum.pureState x).trace).re := by
      rw [trace_mul_pureState]
      have h1 : inner ℂ x (WithLp.toLp 2 (mubFrameProj n k y *ᵥ x.ofLp)) =
          inner ℂ ((mubFrameProj n k y).toEuclideanLin x)
            ((mubFrameProj n k y).toEuclideanLin x) := by
        have hself : (mubFrameProj n k y).toEuclideanLin =
            ((mubFrameProj n k y).toEuclideanLin).adjoint := by
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, (mubFrameProj_isHermitian n k y).eq]
        have hcomp :
            ((mubFrameProj n k y).toEuclideanLin).comp ((mubFrameProj n k y).toEuclideanLin) =
              (mubFrameProj n k y).toEuclideanLin := by
          rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
            ← Matrix.toLin_mul (v₂ := (EuclideanSpace.basisFun (Fin n → ZMod 2) ℂ).toBasis),
            mubFrameProj_mul_self]
        calc inner ℂ x (WithLp.toLp 2 (mubFrameProj n k y *ᵥ x.ofLp))
            = inner ℂ x ((mubFrameProj n k y).toEuclideanLin x) := rfl
          _ = inner ℂ x (((mubFrameProj n k y).toEuclideanLin)
                ((mubFrameProj n k y).toEuclideanLin x)) := by
              rw [← LinearMap.comp_apply, hcomp]
          _ = inner ℂ ((mubFrameProj n k y).toEuclideanLin x)
                ((mubFrameProj n k y).toEuclideanLin x) := by
              rw [← LinearMap.adjoint_inner_right, ← hself]
      rw [h1, inner_self_eq_norm_sq_to_K]
      simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hnn := re_trace_mul_pureState_nonneg_of_posSemidef h1sub x
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at hnn
    have htr1 : ((Cslib.Quantum.pureState x).trace).re = ‖x‖ ^ 2 := by
      have h := trace_mul_pureState (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) x
      rw [Matrix.one_mul] at h
      have h1 :
          (WithLp.toLp 2 ((1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) *ᵥ x.ofLp)) = x := by
        ext a; simp
      rw [h1, inner_self_eq_norm_sq_to_K] at h
      have hre := congrArg Complex.re h
      simpa only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
        using hre
    linarith
  nlinarith [norm_nonneg ((mubFrameProj n k y).toEuclideanLin x), norm_nonneg x]

private lemma mubCircuit_conjPauli_xVec_eq_zero_iff (n : ℕ) (k : Fin (2 ^ n + 1))
    (v : SymplecticSpace n) :
    (CliffordCircuit.conjPauli (mubCircuit n k) (hermPauli v)).xVec = 0 ↔
      v ∈ (mubCode n k).symplecticSubspace := by
  let W := mubCircuit n k
  let g := mubGen n k
  have hmaps : ∀ t : Fin n, singleZPauli t ∈
      Subgroup.closure (Set.range fun i : Fin n ↦ CliffordCircuit.conjPauli W (g i)) := by
    intro t
    have h := decodingCircuitOfGenerators_maps_span le_rfl g
      (mubGen_mul_self n k) (mubGen_commute n k) (mubGen_linearIndependent n k) t
    simpa [W, mubCircuit] using h
  have hconj_sub :
      (CliffordCircuit.conjStabilizer W (mubCode n k)).stabilizer =
        Subgroup.closure (Set.range fun i : Fin n ↦ CliffordCircuit.conjPauli W (g i)) := by
    apply le_antisymm
    · intro Q hQ
      have hP := (CliffordCircuit.mem_conjStabilizer_iff W (mubCode n k) Q).mp hQ
      rcases (mem_stabilizerOfGenerators_iff g (mubGen_mul_self n k) (mubGen_commute n k)
        (mubGen_linearIndependent n k) _).mp hP with ⟨c, hc⟩
      have hQeq : Q = CliffordCircuit.conjPauli W (pauliProd g c) := by
        rw [hc, CliffordCircuit.conjPauli_conjPauli_inv]
      rw [hQeq, conjPauli_pauliProd]
      -- `pauliProd` is a product of generators.
      have hmem_prod : ∀ {r : ℕ} (f : Fin r → PauliOp (Fin n)) (a : Fin r → ZMod 2),
          (∀ i, f i ∈ Subgroup.closure
              (Set.range fun j : Fin n ↦ CliffordCircuit.conjPauli W (g j))) →
            pauliProd f a ∈ Subgroup.closure
              (Set.range fun j : Fin n ↦ CliffordCircuit.conjPauli W (g j)) := by
        intro r
        induction r with
        | zero =>
            intro f a _
            rw [Subsingleton.elim a 0, pauliProd_zero]
            exact Subgroup.one_mem _
        | succ r ih =>
            intro f a hf
            rw [pauliProd_succ]
            refine Subgroup.mul_mem _ ?_ (ih _ _ fun i ↦ hf i.succ)
            split_ifs
            · exact Subgroup.one_mem _
            · exact hf 0
      exact hmem_prod _ c fun i ↦ Subgroup.subset_closure ⟨i, rfl⟩
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      change CliffordCircuit.conjPauli W (g i) ∈
        (CliffordCircuit.conjStabilizer W (mubCode n k)).stabilizer
      rw [CliffordCircuit.mem_conjStabilizer_iff, CliffordCircuit.conjPauli_inv_conjPauli]
      exact generator_mem_stabilizerOfGenerators g (mubGen_mul_self n k)
        (mubGen_commute n k) (mubGen_linearIndependent n k) i
  -- `W` maps `(mubCode n k).symplecticSubspace` onto `{u | ∀ q, (u q).1 = 0}`.
  let ZLag : Submodule (ZMod 2) (SymplecticSpace n) :=
    { carrier := {u | ∀ q : Fin n, (u q).1 = 0}
      add_mem' := fun ha hb q ↦ by simp [ha q, hb q]
      zero_mem' := fun _ ↦ rfl
      smul_mem' := fun c _ ha q ↦ by simp [ha q] }
  have hZ_le : ZLag ≤ (CliffordCircuit.conjStabilizer W (mubCode n k)).symplecticSubspace := by
    intro u hu
    have hu_eq : u = ∑ q : Fin n, (u q).2 • (singleZPauli q).symplecticVec := by
      ext q
      · simp [hu q, PauliOp.symplecticVec_apply, Prod.fst_sum]
      · simp only [Finset.sum_apply, Pi.smul_apply, Prod.smul_snd, smul_eq_mul, Prod.snd_sum]
        rw [Finset.sum_eq_single q]
        · simp [PauliOp.symplecticVec_apply]
        · intro j _ hjq; simp [PauliOp.symplecticVec_apply, Pi.single_eq_of_ne (Ne.symm hjq)]
        · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hu_eq]
    refine Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ ?_
    exact (CliffordCircuit.conjStabilizer W (mubCode n k)).mem_symplecticSubspace_iff.mpr
      ⟨singleZPauli q, hconj_sub ▸ hmaps q, rfl⟩
  have hZ_fin : Module.finrank (ZMod 2) ZLag = n := by
    have hind : LinearIndependent (ZMod 2) (fun q : Fin n ↦ (singleZPauli q).symplecticVec) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hi := congrArg Prod.snd (congrFun hc i)
      simp only [Finset.sum_apply, Pi.smul_apply, Prod.smul_snd, smul_eq_mul, Prod.snd_sum,
        Pi.zero_apply, Prod.snd_zero] at hi
      rw [Finset.sum_eq_single i] at hi
      · simpa [PauliOp.symplecticVec_apply] using hi
      · intro j _ hji; simp [PauliOp.symplecticVec_apply, Pi.single_eq_of_ne (Ne.symm hji)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hspan : ZLag =
        Submodule.span (ZMod 2) (Set.range fun q : Fin n ↦ (singleZPauli q).symplecticVec) := by
      apply le_antisymm
      · intro u hu
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨fun q ↦ (u q).2, ?_⟩
        ext q
        · simp [hu q, PauliOp.symplecticVec_apply, Prod.fst_sum]
        · simp only [Finset.sum_apply, Pi.smul_apply, Prod.smul_snd, smul_eq_mul, Prod.snd_sum]
          rw [Finset.sum_eq_single q]
          · simp [PauliOp.symplecticVec_apply]
          · intro j _ hjq; simp [PauliOp.symplecticVec_apply, Pi.single_eq_of_ne (Ne.symm hjq)]
          · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Submodule.span_le]
        rintro _ ⟨q, rfl⟩ i
        simp [PauliOp.symplecticVec_apply]
    rw [hspan, finrank_span_eq_card hind, Fintype.card_fin]
  have hconj_rk :
      Module.finrank (ZMod 2) (CliffordCircuit.conjStabilizer W (mubCode n k)).symplecticSubspace =
        n := by
    have hcard : Nat.card (CliffordCircuit.conjStabilizer W (mubCode n k)).stabilizer =
        Nat.card (mubCode n k).stabilizer :=
      Nat.card_congr
        { toFun := fun Q ↦ ⟨CliffordCircuit.conjPauli (CliffordCircuit.inv W) Q.1,
              (CliffordCircuit.mem_conjStabilizer_iff W (mubCode n k) Q.1).mp Q.2⟩
          invFun := fun P ↦ ⟨CliffordCircuit.conjPauli W P.1,
              (CliffordCircuit.mem_conjStabilizer_iff W (mubCode n k) _).mpr (by simp [P.2])⟩
          left_inv := fun Q ↦ Subtype.ext (CliffordCircuit.conjPauli_conjPauli_inv W Q.1)
          right_inv := fun P ↦ Subtype.ext (CliffordCircuit.conjPauli_inv_conjPauli W P.1) }
    have hpow : (2 : ℕ) ^ stabilizerRank (CliffordCircuit.conjStabilizer W (mubCode n k)) =
        2 ^ stabilizerRank (mubCode n k) := by
      rw [← natCard_stabilizer_eq_two_pow_rank, ← natCard_stabilizer_eq_two_pow_rank, hcard]
    have hrk := Nat.pow_right_injective (by norm_num) hpow
    rwa [stabilizerRank_mubCode] at hrk
  have hZ_eq : ZLag = (CliffordCircuit.conjStabilizer W (mubCode n k)).symplecticSubspace :=
    Submodule.eq_of_le_of_finrank_eq hZ_le (by rw [hZ_fin, hconj_rk])
  have hx_iff :
      (CliffordCircuit.conjPauli W (hermPauli v)).xVec = 0 ↔
        (CliffordCircuit.conjPauli W (hermPauli v)).symplecticVec ∈ ZLag := by
    constructor
    · intro h q
      rw [PauliOp.symplecticVec_apply]
      exact congrFun h q
    · intro h
      ext q
      have hq : ((CliffordCircuit.conjPauli W (hermPauli v)).symplecticVec q).1 = 0 := h q
      rwa [PauliOp.symplecticVec_apply] at hq
  rw [hx_iff, hZ_eq]
  constructor
  · intro hv_mem
    rcases (CliffordCircuit.conjStabilizer W (mubCode n k)).mem_symplecticSubspace_iff.mp hv_mem
      with ⟨Q, hQ, hQsymp⟩
    have hP_mem := (CliffordCircuit.mem_conjStabilizer_iff W (mubCode n k) Q).mp hQ
    have hP_symp : (CliffordCircuit.conjPauli (CliffordCircuit.inv W) Q).symplecticVec = v := by
      have h1 := congrArg (CliffordCircuit.sympEquiv (CliffordCircuit.inv W)) hQsymp
      have hmap : ∀ P : PauliOp (Fin n),
          CliffordCircuit.sympEquiv (CliffordCircuit.inv W) P.symplecticVec =
            (CliffordCircuit.conjPauli (CliffordCircuit.inv W) P).symplecticVec :=
        fun P ↦ CliffordCircuit.sympEquiv_apply_symplecticVec (CliffordCircuit.inv W) P
      rw [hmap, hmap, CliffordCircuit.conjPauli_inv_conjPauli, hermPauli_symplecticVec] at h1
      exact h1
    exact (mubCode n k).mem_symplecticSubspace_iff.mpr ⟨_, hP_mem, hP_symp⟩
  · intro hv_mem
    rcases (mubCode n k).mem_symplecticSubspace_iff.mp hv_mem with ⟨P, hP, hPsymp⟩
    refine (CliffordCircuit.conjStabilizer W (mubCode n k)).mem_symplecticSubspace_iff.mpr
      ⟨CliffordCircuit.conjPauli W P,
        (CliffordCircuit.mem_conjStabilizer_iff W (mubCode n k) _).mpr (by simp [hP]), ?_⟩
    rw [← CliffordCircuit.sympEquiv_apply_symplecticVec W P,
      ← CliffordCircuit.sympEquiv_apply_symplecticVec W (hermPauli v), hPsymp,
      hermPauli_symplecticVec]

private lemma mub_basis_diag_pauli_mem (n : ℕ) (k : Fin (2 ^ n + 1)) (v : SymplecticSpace n)
    (hv : v ∈ (mubCode n k).symplecticSubspace) :
    (∑ y : Fin n → ZMod 2,
      (CliffordCircuit.toMatrix (mubCircuit n k) * (hermPauli v).toMatrix *
        (CliffordCircuit.toMatrix (mubCircuit n k))ᴴ) y y • mubFrameProj n k y) =
      (hermPauli v).toMatrix := by
  let W := mubCircuit n k
  let U := CliffordCircuit.toMatrix W
  let Q := CliffordCircuit.conjPauli W (hermPauli v)
  have hQ : U * (hermPauli v).toMatrix * Uᴴ = Q.toMatrix :=
    CliffordCircuit.toMatrix_mul_pauli_mul_conjTranspose W (hermPauli v)
  have hU1 : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp (CliffordCircuit.toMatrix_mem_unitaryGroup W)
  rw [show CliffordCircuit.toMatrix (mubCircuit n k) = U from rfl, hQ]
  have hsum_conj :
      (∑ y : Fin n → ZMod 2, Q.toMatrix y y • mubFrameProj n k y) =
        Uᴴ * (∑ y : Fin n → ZMod 2, Q.toMatrix y y • projKet y) * U := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [mubFrameProj, U, W]
  rw [hsum_conj]
  have hQx : Q.xVec = 0 := (mubCircuit_conjPauli_xVec_eq_zero_iff n k v).mpr hv
  have hdiag : (∑ y : Fin n → ZMod 2, Q.toMatrix y y • projKet y) = Q.toMatrix := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, projKet_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp
      · intro y _ hya; simp [Ne.symm hya]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have h0 : (∑ y : Fin n → ZMod 2, Q.toMatrix y y * if a = y ∧ b = y then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by
          have hnot : ¬ (a = y ∧ b = y) := fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)
          simp [hnot]
      rw [h0, PauliOp.toMatrix_apply, hQx, add_zero, ite_eq_right hab]
  rw [hdiag, ← hQ]
  calc Uᴴ * (U * (hermPauli v).toMatrix * Uᴴ) * U
      = (Uᴴ * U) * (hermPauli v).toMatrix * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = (hermPauli v).toMatrix := by rw [hU1, Matrix.one_mul, Matrix.mul_one]

private lemma mub_basis_diag_pauli_notMem (n : ℕ) (k : Fin (2 ^ n + 1)) (v : SymplecticSpace n)
    (hv : v ∉ (mubCode n k).symplecticSubspace) :
    (∑ y : Fin n → ZMod 2,
      (CliffordCircuit.toMatrix (mubCircuit n k) * (hermPauli v).toMatrix *
        (CliffordCircuit.toMatrix (mubCircuit n k))ᴴ) y y • mubFrameProj n k y) = 0 := by
  let W := mubCircuit n k
  let U := CliffordCircuit.toMatrix W
  let Q := CliffordCircuit.conjPauli W (hermPauli v)
  have hQ : U * (hermPauli v).toMatrix * Uᴴ = Q.toMatrix :=
    CliffordCircuit.toMatrix_mul_pauli_mul_conjTranspose W (hermPauli v)
  rw [show CliffordCircuit.toMatrix (mubCircuit n k) = U from rfl, hQ]
  have hQx : Q.xVec ≠ 0 := mt (mubCircuit_conjPauli_xVec_eq_zero_iff n k v).mp hv
  have hdiag0 : ∀ y : Fin n → ZMod 2, Q.toMatrix y y = 0 := fun y ↦ by
    rw [PauliOp.toMatrix_apply]
    refine ite_eq_right fun heq ↦ hQx ?_
    ext q
    have hq : y q = y q + Q.xVec q := congrFun heq q
    have hadd : y q + y q = y q + (y q + Q.xVec q) := by
      conv_lhs => rhs; rw [hq]
    simpa [← add_assoc, zmod2_add_self] using hadd.symm
  simp only [hdiag0, zero_smul, Finset.sum_const_zero]

/-- **Exact 2-design MUB shadow channel identity**: for any $2^n \times 2^n$ complex matrix $A$,
$$\sum_{k=0}^{2^n} \sum_{y \in \mathbb{F}_2^n}
  \langle y| U_k A U_k^\dagger |y\rangle\, U_k^\dagger |y\rangle\langle y| U_k
  = \mathrm{tr}(A)\, I + A.$$ -/
theorem mub_channel_eq {n : ℕ}
    (A : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    (∑ k : Fin (2 ^ n + 1), ∑ y : Fin n → ZMod 2,
      (CliffordCircuit.toMatrix (mubCircuit n k) * A *
        (CliffordCircuit.toMatrix (mubCircuit n k))ᴴ) y y • mubFrameProj n k y) =
      A.trace • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) + A := by
  let Φ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ →
      Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ := fun M ↦
    ∑ k : Fin (2 ^ n + 1), ∑ y : Fin n → ZMod 2,
      (CliffordCircuit.toMatrix (mubCircuit n k) * M *
        (CliffordCircuit.toMatrix (mubCircuit n k))ᴴ) y y • mubFrameProj n k y
  have hΦ_smul : ∀ (c : ℂ) (M : Matrix _ _ ℂ), Φ (c • M) = c • Φ M := fun c M ↦ by
    dsimp only [Φ]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [smul_smul]
  have hΦ_sum : ∀ (f : SymplecticSpace n → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ),
      Φ (∑ i : SymplecticSpace n, f i) = ∑ i : SymplecticSpace n, Φ (f i) := fun f ↦ by
    dsimp only [Φ]
    have hstep : ∀ k : Fin (2 ^ n + 1),
        (∑ y : Fin n → ZMod 2,
          (CliffordCircuit.toMatrix (mubCircuit n k) * (∑ i : SymplecticSpace n, f i) *
            (CliffordCircuit.toMatrix (mubCircuit n k))ᴴ) y y • mubFrameProj n k y) =
        ∑ i : SymplecticSpace n, ∑ y : Fin n → ZMod 2,
          (CliffordCircuit.toMatrix (mubCircuit n k) * f i *
            (CliffordCircuit.toMatrix (mubCircuit n k))ᴴ) y y • mubFrameProj n k y := fun k ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Finset.sum_smul]
    simp_rw [hstep]
    rw [Finset.sum_comm]
  have hΦ_pauli : ∀ v : SymplecticSpace n,
      Φ (hermPauli v).toMatrix =
        if v = 0 then ((2 ^ n + 1 : ℕ) : ℂ) • (1 : Matrix _ _ ℂ)
        else (hermPauli v).toMatrix := by
    intro v
    dsimp only [Φ]
    by_cases hv : v = 0
    · subst hv
      rw [ite_eq_left rfl]
      have h1 : (hermPauli (0 : SymplecticSpace n)).toMatrix = 1 := by
        have hp : hermPauli (0 : SymplecticSpace n) = 1 := by
          ext q <;> simp [hermPauli, PauliOp.ofLocalFactors_def]
        rw [hp, PauliOp.toMatrix_one]
      have hterm : ∀ k : Fin (2 ^ n + 1),
          (∑ y : Fin n → ZMod 2,
            (CliffordCircuit.toMatrix (mubCircuit n k) *
              (hermPauli (0 : SymplecticSpace n)).toMatrix *
              (CliffordCircuit.toMatrix (mubCircuit n k))ᴴ) y y • mubFrameProj n k y) = 1 :=
        fun k ↦ by
          rw [mub_basis_diag_pauli_mem n k 0 (Submodule.zero_mem _), h1]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    · rw [ite_eq_right hv]
      obtain ⟨k₀, hk₀, huniq⟩ := mubSpread_existsUnique hv
      rw [Finset.sum_eq_single k₀]
      · exact mub_basis_diag_pauli_mem n k₀ v hk₀
      · intro k _ hkk₀
        have hnot : v ∉ (mubCode n k).symplecticSubspace := fun hm ↦ hkk₀ (huniq k hm)
        exact mub_basis_diag_pauli_notMem n k v hnot
      · intro h; exact (h (Finset.mem_univ _)).elim
  have h2n_ne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := by positivity
  have hscaled : ((2 ^ n : ℕ) : ℂ) • Φ A =
      ((2 ^ n : ℕ) : ℂ) • (A.trace • (1 : Matrix _ _ ℂ) + A) := by
    rw [← hΦ_smul, ← pauli_basis_expansion A, hΦ_sum]
    simp_rw [hΦ_smul, hΦ_pauli]
    have hP0 : (hermPauli (0 : SymplecticSpace n)).toMatrix = 1 := by
      have hp : hermPauli (0 : SymplecticSpace n) = 1 := by
        ext q <;> simp [hermPauli, PauliOp.ofLocalFactors_def]
      rw [hp, PauliOp.toMatrix_one]
    have hsplit :
        (∑ w : SymplecticSpace n, ((hermPauli w).toMatrix * A).trace •
            if w = 0 then ((2 ^ n + 1 : ℕ) : ℂ) • (1 : Matrix _ _ ℂ) else (hermPauli w).toMatrix) =
          A.trace • (((2 ^ n : ℕ) : ℂ) • (1 : Matrix _ _ ℂ)) +
            ∑ w : SymplecticSpace n,
              ((hermPauli w).toMatrix * A).trace • (hermPauli w).toMatrix := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : SymplecticSpace n)),
        ← Finset.add_sum_erase _
          (fun w ↦ ((hermPauli w).toMatrix * A).trace • (hermPauli w).toMatrix)
          (Finset.mem_univ (0 : SymplecticSpace n))]
      have hrest :
          (∑ w ∈ Finset.univ.erase (0 : SymplecticSpace n),
              ((hermPauli w).toMatrix * A).trace •
                if w = 0 then ((2 ^ n + 1 : ℕ) : ℂ) • (1 : Matrix _ _ ℂ)
                else (hermPauli w).toMatrix) =
            ∑ w ∈ Finset.univ.erase (0 : SymplecticSpace n),
              ((hermPauli w).toMatrix * A).trace • (hermPauli w).toMatrix :=
        Finset.sum_congr rfl fun w hw ↦ by
          rw [ite_eq_right (Finset.ne_of_mem_erase hw)]
      rw [hrest, ite_eq_left rfl, hP0, Matrix.one_mul, ← add_assoc]
      congr 1
      simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul, smul_add, smul_smul]
    rw [hsplit, pauli_basis_expansion A, smul_add, smul_smul, smul_smul, mul_comm]
  exact smul_right_injective _ h2n_ne hscaled

/-! ### 4. Single-copy MUB shadow estimator and Ahlswede–Winter concentration -/

/-- Exact Born-rule distribution of one uniform MUB Clifford measurement `(k, y)` on `ψ`. -/
noncomputable def mubSamplePMF (n : ℕ) (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1) :
    PMF (Fin (2 ^ n + 1) × (Fin n → ZMod 2)) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ n + 1))).bind fun k ↦
    (cliffordMeasure (mubCircuit n k) ψ hψ).map fun y ↦ (k, y)

theorem mubSamplePMF_apply (n : ℕ) (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1)
    (k : Fin (2 ^ n + 1)) (y : Fin n → ZMod 2) :
    mubSamplePMF n ψ hψ (k, y) =
      ((2 ^ n + 1 : ℕ) : ENNReal)⁻¹ * cliffordMeasure (mubCircuit n k) ψ hψ y := by
  rw [mubSamplePMF, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single k]
  · rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.map_apply,
      tsum_fintype, Finset.sum_eq_single y]
    · simp
    · intro y' _ hy'y; simp [hy'y.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k' _ hk'k
    have h0 : ((cliffordMeasure (mubCircuit n k') ψ hψ).map fun y' ↦ (k', y')) (k, y) = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      exact Finset.sum_eq_zero fun y' _ ↦ by simp [hk'k.symm]
    rw [h0, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem mubSamplePMF_toReal_eq (n : ℕ) (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1)
    (k : Fin (2 ^ n + 1)) (y : Fin n → ZMod 2) :
    ((mubSamplePMF n ψ hψ (k, y)).toReal : ℂ) =
      (((2 ^ n + 1 : ℕ) : ℂ)⁻¹) *
        (CliffordCircuit.toMatrix (mubCircuit n k) * Cslib.Quantum.pureState ψ *
          (CliffordCircuit.toMatrix (mubCircuit n k))ᴴ) y y := by
  rw [mubSamplePMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
  congr 1
  rw [cliffordMeasure_apply, ENNReal.toReal_ofReal (sq_nonneg _), Complex.ofReal_pow]
  set U := CliffordCircuit.toMatrix (mubCircuit n k)
  have h1 : ((U * Cslib.Quantum.pureState ψ * Uᴴ) y y) =
      ((U *ᵥ ψ.ofLp) y) * (starRingEnd ℂ) ((U *ᵥ ψ.ofLp) y) := by
    simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.conjTranspose_apply,
      Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
      Complex.star_def]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [h1, mul_comm, Complex.conj_mul', CliffordCircuit.eval_apply]

/-- Single-shot MUB classical shadow matrix
$X(k, y) = (2^n + 1)\, U_k^\dagger |y\rangle\langle y| U_k - I$. -/
noncomputable def mubShadowMat (n : ℕ) (ω : Fin (2 ^ n + 1) × (Fin n → ZMod 2)) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  ((2 ^ n + 1 : ℕ) : ℂ) • mubFrameProj n ω.1 ω.2 - 1

/-- Empirical MUB classical shadow $\hat{\rho} = \frac{1}{M}\sum_{i=1}^M X(k_i, y_i)$ from `M`
single-copy MUB measurements. -/
noncomputable def mubEmpiricalShadow (n M : ℕ)
    (f : Fin M → Fin (2 ^ n + 1) × (Fin n → ZMod 2)) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  ((M : ℂ)⁻¹) • ∑ i : Fin M, mubShadowMat n (f i)

theorem mubShadowMat_isHermitian (n : ℕ) (ω : Fin (2 ^ n + 1) × (Fin n → ZMod 2)) :
    (mubShadowMat n ω).IsHermitian := by
  have h1 : (((2 ^ n + 1 : ℕ) : ℂ) • mubFrameProj n ω.1 ω.2).IsHermitian :=
    (mubFrameProj_isHermitian n ω.1 ω.2).smul (by simp [IsSelfAdjoint])
  exact h1.sub Matrix.isHermitian_one

theorem mubEmpiricalShadow_isHermitian (n M : ℕ)
    (f : Fin M → Fin (2 ^ n + 1) × (Fin n → ZMod 2)) :
    (mubEmpiricalShadow n M f).IsHermitian := by
  have hsum : (∑ i : Fin M, mubShadowMat n (f i)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (mubShadowMat_isHermitian n (f i)).eq
  exact hsum.smul (by simp [IsSelfAdjoint])

private lemma pureState_trace_eq_one {n : ℕ} {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1) :
    (Cslib.Quantum.pureState ψ).trace = 1 := by
  have h := trace_mul_pureState (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) ψ
  rw [Matrix.one_mul] at h
  have h1 : WithLp.toLp 2 ((1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) *ᵥ ψ.ofLp) = ψ := by
    ext a; simp
  rw [h1, inner_self_eq_norm_sq_to_K, hψ] at h
  simpa using h

private lemma pureState_mul_self {n : ℕ} {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1) :
    Cslib.Quantum.pureState ψ * Cslib.Quantum.pureState ψ = Cslib.Quantum.pureState ψ := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Cslib.Quantum.pureState_apply]
  have hnorm : (∑ c : Fin n → ZMod 2, (starRingEnd ℂ) (ψ.ofLp c) * ψ.ofLp c) = 1 := by
    have h1 := pureState_trace_eq_one hψ
    rw [Matrix.trace] at h1
    simpa [Matrix.diag_apply, Cslib.Quantum.pureState_apply, mul_comm] using h1
  calc ∑ c : Fin n → ZMod 2,
          ψ.ofLp a * (starRingEnd ℂ) (ψ.ofLp c) * (ψ.ofLp c * (starRingEnd ℂ) (ψ.ofLp b))
      = ψ.ofLp a * (starRingEnd ℂ) (ψ.ofLp b) *
          ∑ c : Fin n → ZMod 2, (starRingEnd ℂ) (ψ.ofLp c) * ψ.ofLp c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
    _ = ψ.ofLp a * (starRingEnd ℂ) (ψ.ofLp b) := by rw [hnorm, mul_one]

private lemma pureState_opNorm_le {n : ℕ} {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1)
    (x : QubitHilbert (Fin n)) :
    ‖(Cslib.Quantum.pureState ψ).toEuclideanLin x‖ ≤ ‖x‖ := by
  have heq : (Cslib.Quantum.pureState ψ).toEuclideanLin x = (inner ℂ ψ x) • ψ := by
    ext a
    change ((Cslib.Quantum.pureState ψ) *ᵥ x.ofLp) a = inner ℂ ψ x * ψ.ofLp a
    rw [Matrix.mulVec, dotProduct, PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Cslib.Quantum.pureState_apply, RCLike.inner_apply, Complex.star_def]
    ring
  rw [heq, norm_smul, hψ, mul_one]
  calc ‖inner ℂ ψ x‖ ≤ ‖ψ‖ * ‖x‖ := norm_inner_le_norm ψ x
    _ = ‖x‖ := by rw [hψ, one_mul]

private lemma mubSamplePMF_sum_toReal {n : ℕ} (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1) :
    (∑ ω : Fin (2 ^ n + 1) × (Fin n → ZMod 2), (mubSamplePMF n ψ hψ ω).toReal) = 1 := by
  have h1 := (mubSamplePMF n ψ hψ).tsum_coe
  rw [tsum_fintype] at h1
  have h := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_sum (fun ω _ ↦ (mubSamplePMF n ψ hψ).apply_ne_top ω),
    ENNReal.toReal_one] at h

/-- Exact first moment of the MUB shadow estimator: $\mathbb{E}[X] = |\psi\rangle\langle\psi|$. -/
theorem mubShadowMat_expectation {n : ℕ} {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1) :
    (∑ ω : Fin (2 ^ n + 1) × (Fin n → ZMod 2),
      ((mubSamplePMF n ψ hψ ω).toReal : ℂ) • mubShadowMat n ω) =
      Cslib.Quantum.pureState ψ := by
  have hd_ne : ((2 ^ n + 1 : ℕ) : ℂ) ≠ 0 := by positivity
  have hframe :
      (∑ ω : Fin (2 ^ n + 1) × (Fin n → ZMod 2),
          ((mubSamplePMF n ψ hψ ω).toReal : ℂ) • mubFrameProj n ω.1 ω.2) =
        (((2 ^ n + 1 : ℕ) : ℂ)⁻¹) • (1 + Cslib.Quantum.pureState ψ) := by
    rw [Fintype.sum_prod_type]
    have hrew :
        (∑ k : Fin (2 ^ n + 1), ∑ y : Fin n → ZMod 2,
            ((mubSamplePMF n ψ hψ (k, y)).toReal : ℂ) • mubFrameProj n k y) =
          (((2 ^ n + 1 : ℕ) : ℂ)⁻¹) •
            ∑ k : Fin (2 ^ n + 1), ∑ y : Fin n → ZMod 2,
              (CliffordCircuit.toMatrix (mubCircuit n k) * Cslib.Quantum.pureState ψ *
                (CliffordCircuit.toMatrix (mubCircuit n k))ᴴ) y y • mubFrameProj n k y := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [mubSamplePMF_toReal_eq, smul_smul]
    rw [hrew, mub_channel_eq, pureState_trace_eq_one hψ, one_smul]
  have hsum1 :
      (∑ ω : Fin (2 ^ n + 1) × (Fin n → ZMod 2),
          ((mubSamplePMF n ψ hψ ω).toReal : ℂ) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)) =
        1 := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, mubSamplePMF_sum_toReal ψ hψ,
      Complex.ofReal_one, one_smul]
  simp only [mubShadowMat, smul_sub, Finset.sum_sub_distrib, hsum1]
  have hcomm :
      (∑ ω : Fin (2 ^ n + 1) × (Fin n → ZMod 2),
          ((mubSamplePMF n ψ hψ ω).toReal : ℂ) •
            (((2 ^ n + 1 : ℕ) : ℂ) • mubFrameProj n ω.1 ω.2)) =
        ((2 ^ n + 1 : ℕ) : ℂ) •
          ∑ ω : Fin (2 ^ n + 1) × (Fin n → ZMod 2),
            ((mubSamplePMF n ψ hψ ω).toReal : ℂ) • mubFrameProj n ω.1 ω.2 := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ smul_comm _ _ _
  rw [hcomm, hframe, smul_smul, mul_inv_cancel₀ hd_ne, one_smul, add_sub_cancel_left]

/-- Exact second-moment Loewner upper bound:
$\mathbb{E}[(X - |\psi\rangle\langle\psi|)^2] \preceq 2 \cdot 2^n \, I$. -/
theorem mubShadowMat_secondMoment_le {n : ℕ} {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1) :
    ((((2 * (2 ^ n : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)) -
      ∑ ω : Fin (2 ^ n + 1) × (Fin n → ZMod 2),
        ((mubSamplePMF n ψ hψ ω).toReal : ℂ) •
          ((mubShadowMat n ω - Cslib.Quantum.pureState ψ) *
            (mubShadowMat n ω - Cslib.Quantum.pureState ψ))).PosSemidef := by
  let ρ := Cslib.Quantum.pureState ψ
  let d : ℂ := ((2 ^ n : ℕ) : ℂ)
  have hd_ne : d + 1 ≠ 0 := by
    dsimp only [d]; rw [← Nat.cast_one, ← Nat.cast_add]; positivity
  have hframe :
      (∑ ω : Fin (2 ^ n + 1) × (Fin n → ZMod 2),
          ((mubSamplePMF n ψ hψ ω).toReal : ℂ) • mubFrameProj n ω.1 ω.2) =
        (d + 1)⁻¹ • (1 + ρ) := by
    rw [Fintype.sum_prod_type]
    have hrew :
        (∑ k : Fin (2 ^ n + 1), ∑ y : Fin n → ZMod 2,
            ((mubSamplePMF n ψ hψ (k, y)).toReal : ℂ) • mubFrameProj n k y) =
          (d + 1)⁻¹ •
            ∑ k : Fin (2 ^ n + 1), ∑ y : Fin n → ZMod 2,
              (CliffordCircuit.toMatrix (mubCircuit n k) * ρ *
                (CliffordCircuit.toMatrix (mubCircuit n k))ᴴ) y y • mubFrameProj n k y := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [mubSamplePMF_toReal_eq, smul_smul]
      simp [d, ρ]
    rw [hrew, mub_channel_eq, pureState_trace_eq_one hψ, one_smul]
  have hsum1 :
      (∑ ω : Fin (2 ^ n + 1) × (Fin n → ZMod 2),
          ((mubSamplePMF n ψ hψ ω).toReal : ℂ) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)) =
        1 := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, mubSamplePMF_sum_toReal ψ hψ,
      Complex.ofReal_one, one_smul]
  have hX2 : ∀ ω : Fin (2 ^ n + 1) × (Fin n → ZMod 2),
      mubShadowMat n ω * mubShadowMat n ω =
        (d ^ 2 - 1) • mubFrameProj n ω.1 ω.2 + 1 := fun ω ↦ by
    dsimp only [mubShadowMat]
    have hc : ((2 ^ n + 1 : ℕ) : ℂ) = d + 1 := by simp [d]
    rw [hc, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, mubFrameProj_mul_self, smul_smul]
    have hsc : ((d + 1) * (d + 1)) • mubFrameProj n ω.1 ω.2 - (d + 1) • mubFrameProj n ω.1 ω.2 -
        (d + 1) • mubFrameProj n ω.1 ω.2 = (d ^ 2 - 1) • mubFrameProj n ω.1 ω.2 := by
      rw [← sub_smul, ← sub_smul]
      congr 1; ring
    calc ((d + 1) * (d + 1)) • mubFrameProj n ω.1 ω.2 - (d + 1) • mubFrameProj n ω.1 ω.2 -
          ((d + 1) • mubFrameProj n ω.1 ω.2 - 1)
        = (((d + 1) * (d + 1)) • mubFrameProj n ω.1 ω.2 - (d + 1) • mubFrameProj n ω.1 ω.2 -
            (d + 1) • mubFrameProj n ω.1 ω.2) + 1 := by abel
      _ = (d ^ 2 - 1) • mubFrameProj n ω.1 ω.2 + 1 := by rw [hsc]
  have hEX2 :
      (∑ ω : Fin (2 ^ n + 1) × (Fin n → ZMod 2),
          ((mubSamplePMF n ψ hψ ω).toReal : ℂ) • (mubShadowMat n ω * mubShadowMat n ω)) =
        d • (1 : Matrix _ _ ℂ) + (d - 1) • ρ := by
    simp_rw [hX2, smul_add, Finset.sum_add_distrib, hsum1]
    have hcomm :
        (∑ ω : Fin (2 ^ n + 1) × (Fin n → ZMod 2),
            ((mubSamplePMF n ψ hψ ω).toReal : ℂ) • ((d ^ 2 - 1) • mubFrameProj n ω.1 ω.2)) =
          (d ^ 2 - 1) • ∑ ω : Fin (2 ^ n + 1) × (Fin n → ZMod 2),
            ((mubSamplePMF n ψ hψ ω).toReal : ℂ) • mubFrameProj n ω.1 ω.2 := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun ω _ ↦ smul_comm _ _ _
    rw [hcomm, hframe, smul_smul]
    have hdiv : (d ^ 2 - 1) * (d + 1)⁻¹ = d - 1 := by
      have hfac : d ^ 2 - 1 = (d - 1) * (d + 1) := by ring
      rw [hfac, mul_assoc, mul_inv_cancel₀ hd_ne, mul_one]
    rw [hdiv, smul_add]
    have h1 : (d - 1) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) + 1 = d • 1 := by
      rw [sub_smul, one_smul, sub_add_cancel]
    calc (d - 1) • (1 : Matrix _ _ ℂ) + (d - 1) • ρ + 1
        = ((d - 1) • (1 : Matrix _ _ ℂ) + 1) + (d - 1) • ρ := by abel
      _ = d • 1 + (d - 1) • ρ := by rw [h1]
  have hEZ2 :
      (∑ ω : Fin (2 ^ n + 1) × (Fin n → ZMod 2),
          ((mubSamplePMF n ψ hψ ω).toReal : ℂ) •
            ((mubShadowMat n ω - ρ) * (mubShadowMat n ω - ρ))) =
        d • (1 : Matrix _ _ ℂ) + (d - 2) • ρ := by
    have hexp : ∀ ω, (mubShadowMat n ω - ρ) * (mubShadowMat n ω - ρ) =
        mubShadowMat n ω * mubShadowMat n ω - mubShadowMat n ω * ρ - ρ * mubShadowMat n ω +
          ρ * ρ := fun ω ↦ by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
    simp_rw [hexp, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hmulR :
        (∑ ω : Fin (2 ^ n + 1) × (Fin n → ZMod 2),
            ((mubSamplePMF n ψ hψ ω).toReal : ℂ) • (mubShadowMat n ω * ρ)) = ρ := by
      have h1 : ∀ ω, ((mubSamplePMF n ψ hψ ω).toReal : ℂ) • (mubShadowMat n ω * ρ) =
          (((mubSamplePMF n ψ hψ ω).toReal : ℂ) • mubShadowMat n ω) * ρ := fun ω ↦
        (Matrix.smul_mul _ _ _).symm
      simp_rw [h1]
      rw [← Finset.sum_mul, mubShadowMat_expectation hψ, pureState_mul_self hψ]
    have hmulL :
        (∑ ω : Fin (2 ^ n + 1) × (Fin n → ZMod 2),
            ((mubSamplePMF n ψ hψ ω).toReal : ℂ) • (ρ * mubShadowMat n ω)) = ρ := by
      have h1 : ∀ ω, ((mubSamplePMF n ψ hψ ω).toReal : ℂ) • (ρ * mubShadowMat n ω) =
          ρ * (((mubSamplePMF n ψ hψ ω).toReal : ℂ) • mubShadowMat n ω) := fun ω ↦
        (Matrix.mul_smul _ _ _).symm
      simp_rw [h1]
      rw [← Finset.mul_sum, mubShadowMat_expectation hψ, pureState_mul_self hψ]
    have hρ2 :
        (∑ ω : Fin (2 ^ n + 1) × (Fin n → ZMod 2),
            ((mubSamplePMF n ψ hψ ω).toReal : ℂ) • (ρ * ρ)) = ρ := by
      rw [pureState_mul_self hψ, ← Finset.sum_smul, ← Complex.ofReal_sum,
        mubSamplePMF_sum_toReal ψ hψ, Complex.ofReal_one, one_smul]
    rw [hEX2, hmulR, hmulL, hρ2]
    have hsub : (d - 1) • ρ - ρ = (d - 2) • ρ := by
      calc (d - 1) • ρ - ρ = (d - 1) • ρ - (1 : ℂ) • ρ := by rw [one_smul]
        _ = (d - 1 - 1) • ρ := (sub_smul _ _ _).symm
        _ = (d - 2) • ρ := by congr 1; ring
    calc d • (1 : Matrix _ _ ℂ) + (d - 1) • ρ - ρ - ρ + ρ
        = d • 1 + ((d - 1) • ρ - ρ) := by abel
      _ = d • 1 + (d - 2) • ρ := by rw [hsub]
  change ((((2 * (2 ^ n : ℝ) : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)) - _) |>.PosSemidef
  rw [hEZ2]
  have h1subρ : ((1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) - ρ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one.sub (Cslib.Quantum.posSemidef_pureState ψ).isHermitian,
      fun x ↦ ?_⟩
    set v : QubitHilbert (Fin n) := WithLp.toLp 2 x
    have hdot : star x ⬝ᵥ (1 - ρ) *ᵥ x = ((‖v‖ ^ 2 - ‖inner ℂ ψ v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      have h1 : star x ⬝ᵥ x = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        have hv : inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; simp
        rw [← hv, PiLp.inner_apply, dotProduct]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [v, Pi.star_apply, RCLike.inner_apply, Complex.star_def, mul_comm]
      have h2 : star x ⬝ᵥ ρ *ᵥ x = ((‖inner ℂ ψ v‖ ^ 2 : ℝ) : ℂ) := by
        have hv : (ρ *ᵥ x) = (inner ℂ ψ v) • ψ.ofLp := by
          ext a
          simp only [Matrix.mulVec, dotProduct, PiLp.inner_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_mul, ρ, v, Cslib.Quantum.pureState_apply, RCLike.inner_apply,
            Complex.star_def]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hv, dotProduct_smul, smul_eq_mul]
        have h3 : star x ⬝ᵥ ψ.ofLp = (starRingEnd ℂ) (inner ℂ ψ v) := by
          rw [PiLp.inner_apply, dotProduct, map_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [v, Pi.star_apply, RCLike.inner_apply, map_mul,
            Complex.star_def, starRingEnd_self_apply]
        rw [h3, mul_comm, Complex.conj_mul', Complex.ofReal_pow]
      rw [h1, h2, Complex.ofReal_sub]
    rw [hdot, Complex.le_def]
    refine ⟨?_, by rw [Complex.zero_im, Complex.ofReal_im]⟩
    rw [Complex.zero_re, Complex.ofReal_re, sub_nonneg]
    have hcs : ‖inner ℂ ψ v‖ ≤ ‖v‖ := by
      calc ‖inner ℂ ψ v‖ ≤ ‖ψ‖ * ‖v‖ := norm_inner_le_norm ψ v
        _ = ‖v‖ := by rw [hψ, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
  have h2d : ((2 * (2 ^ n : ℝ) : ℝ) : ℂ) = 2 * d := by
    dsimp only [d]; push_cast; ring
  rw [h2d]
  by_cases hn0 : n = 0
  · subst hn0
    have hd1 : d = 1 := by simp [d]
    have heq : (2 * d) • (1 : Matrix _ _ ℂ) - (d • 1 + (d - 2) • ρ) = 1 + ρ := by
      rw [hd1]
      have hsc : ((1 : ℂ) - 2) • ρ = -ρ := by
        calc ((1 : ℂ) - 2) • ρ = (-1 : ℂ) • ρ := by congr 1; ring
          _ = -ρ := neg_one_smul _ _
      rw [hsc, one_smul, mul_one, two_smul]
      abel
    rw [heq]
    exact Matrix.PosSemidef.one.add (Cslib.Quantum.posSemidef_pureState ψ)
  · have h2le : (2 : ℝ) ≤ (2 ^ n : ℝ) := by
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hpow : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn1
      exact_mod_cast hpow
    have heq : (2 * d) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) -
        (d • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) + (d - 2) • ρ) =
        (2 : ℂ) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) + (d - 2) • (1 - ρ) := by
      rw [smul_sub, sub_smul, sub_smul, two_smul]
      have h2d' : (2 * d) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) =
          d • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) +
            d • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) := by
        rw [← add_smul, two_mul]
      rw [h2d']
      abel
    rw [heq]
    have hnn2 : (0 : ℂ) ≤ (2 : ℂ) := by
      rw [Complex.le_def]; exact ⟨by norm_num, by simp⟩
    have hnnd2 : (0 : ℂ) ≤ d - 2 := by
      have heq_r : d - 2 = (((2 ^ n : ℝ) - 2 : ℝ) : ℂ) := by dsimp only [d]; push_cast; ring
      rw [heq_r, Complex.le_def]
      exact ⟨by rw [Complex.zero_re, Complex.ofReal_re]; linarith,
        by rw [Complex.zero_im, Complex.ofReal_im]⟩
    exact (Matrix.PosSemidef.one.smul hnn2).add (h1subρ.smul hnnd2)

/-- **MUB classical shadow concentration** (Ahlswede–Winter Matrix Bernstein):
for `M > 0` independent single-copy MUB measurements of an `n`-qubit pure state `ψ`,
$$\Pr\!\left[\|\hat{\rho} - |\psi\rangle\langle\psi|\|_{\mathrm{op}} \ge \eta\right] \le
  2 \cdot 2^n \exp\!\left(-M \min\!\left(\frac{\eta^2}{8 \cdot 2^n},
    \frac{\eta}{2(2^n + 3)}\right)\right).$$ -/
theorem mubShadow_concentrates {n M : ℕ} (hM : 0 < M)
    {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1)
    (pM : PMF (Fin M → Fin (2 ^ n + 1) × (Fin n → ZMod 2)))
    (hpM : ∀ f, pM f = ∏ i : Fin M, mubSamplePMF n ψ hψ (f i))
    {η : ℝ} (hη : 0 < η) :
    (pM.toOuterMeasure {f | ∃ x : QubitHilbert (Fin n), ‖x‖ = 1 ∧
      η ≤ ‖(mubEmpiricalShadow n M f - Cslib.Quantum.pureState ψ).toEuclideanLin x‖}).toReal ≤
      2 * (2 ^ n : ℝ) * Real.exp (-(M : ℝ) *
        min (η ^ 2 / (8 * (2 ^ n : ℝ))) (η / (2 * ((2 ^ n : ℝ) + 3)))) := by
  let Z : Fin (2 ^ n + 1) × (Fin n → ZMod 2) →
      Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
    fun ω ↦ mubShadowMat n ω - Cslib.Quantum.pureState ψ
  have hZ : ∀ ω, (Z ω).IsHermitian := fun ω ↦
    (mubShadowMat_isHermitian n ω).sub (Cslib.Quantum.posSemidef_pureState ψ).isHermitian
  have hR : ∀ ω (x : QubitHilbert (Fin n)),
      ‖(Z ω).toEuclideanLin x‖ ≤ ((2 ^ n : ℝ) + 3) * ‖x‖ := by
    intro ω x
    have hdecomp : (Z ω).toEuclideanLin x =
        ((2 ^ n + 1 : ℕ) : ℂ) • (mubFrameProj n ω.1 ω.2).toEuclideanLin x - x -
          (Cslib.Quantum.pureState ψ).toEuclideanLin x := by
      dsimp only [Z, mubShadowMat]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
      have h1 : (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ).toEuclideanLin x = x := by
        ext a; simp
      rw [h1]
    rw [hdecomp]
    have htri1 := norm_sub_le
      (((2 ^ n + 1 : ℕ) : ℂ) • (mubFrameProj n ω.1 ω.2).toEuclideanLin x - x)
      ((Cslib.Quantum.pureState ψ).toEuclideanLin x)
    have htri2 := norm_sub_le
      (((2 ^ n + 1 : ℕ) : ℂ) • (mubFrameProj n ω.1 ω.2).toEuclideanLin x) x
    have hterm1 :
        ‖((2 ^ n + 1 : ℕ) : ℂ) • (mubFrameProj n ω.1 ω.2).toEuclideanLin x‖ ≤
          ((2 ^ n : ℝ) + 1) * ‖x‖ := by
      rw [norm_smul, Complex.norm_natCast]
      push_cast
      exact mul_le_mul_of_nonneg_left (mubFrameProj_opNorm_le n ω.1 ω.2 x) (by positivity)
    have hterm3 := pureState_opNorm_le hψ x
    linarith
  have hmean : ∑ ω : Fin (2 ^ n + 1) × (Fin n → ZMod 2),
      ((mubSamplePMF n ψ hψ ω).toReal : ℂ) • Z ω = 0 := by
    simp only [Z, smul_sub, Finset.sum_sub_distrib, mubShadowMat_expectation hψ]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, mubSamplePMF_sum_toReal ψ hψ,
      Complex.ofReal_one, one_smul, sub_self]
  have hvar := mubShadowMat_secondMoment_le hψ
  have hcard : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 ^ n : ℝ) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast; rfl
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have havg_eq : ∀ f : Fin M → Fin (2 ^ n + 1) × (Fin n → ZMod 2),
      mubEmpiricalShadow n M f - Cslib.Quantum.pureState ψ =
        ((M : ℂ)⁻¹) • ∑ i : Fin M, Z (f i) := fun f ↦ by
    dsimp only [mubEmpiricalShadow, Z]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ M, smul_sub, smul_smul, inv_mul_cancel₀ hM_ne, one_smul]
  have hbern := matrix_bernstein_pmf hM (mubSamplePMF n ψ hψ) pM hpM Z hZ
    (R := (2 ^ n : ℝ) + 3) (v := 2 * (2 ^ n : ℝ)) (η := η)
    (by positivity) (by positivity) hη hR hmean hvar
  have hset_eq :
      {f : Fin M → Fin (2 ^ n + 1) × (Fin n → ZMod 2) |
        ∃ x : QubitHilbert (Fin n), ‖x‖ = 1 ∧
          η ≤ ‖(mubEmpiricalShadow n M f - Cslib.Quantum.pureState ψ).toEuclideanLin x‖} =
      {f : Fin M → Fin (2 ^ n + 1) × (Fin n → ZMod 2) |
        ∃ x : QubitHilbert (Fin n), ‖x‖ = 1 ∧
          η ≤ ‖(((M : ℂ)⁻¹ • ∑ i : Fin M, Z (f i))).toEuclideanLin x‖} := by
    ext f
    change (∃ x, _) ↔ (∃ x, _)
    simp only [havg_eq f]
  rw [hset_eq]
  refine hbern.trans_eq ?_
  rw [hcard]
  congr 3; congr 1; ring

end

end Papers.arxiv_2308_07014
