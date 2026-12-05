module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocco Mora, "On the matrix code of
   quadratic relationships for a Goppa code", arXiv:2310.20497 (v1),
   https://arxiv.org/abs/2310.20497. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2310_20497.CanonicalBasis

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Section 5 Retrieving the Basis of a GRS Code

Formalizes Section 5 of `arXiv:2310.20497v1` under standard Lean axioms: Frobenius-ordered bases
$\mathcal{B}$, the right $r$-cyclic shift matrix $\mathbf{S}$, shift stability of
$\mathscr{C}_{\mathrm{mat}}(\mathcal{B})$, adjacent $2 \times 2$ block rank-$2$ matrices, GRS-sum
inclusions in kernels, $\mathcal{V}^{(q)} \mathbf{S} = \ker(\mathbf{S}^\top \mathbf{B}^{(q)}
\mathbf{S})$, algebraic recovery and finite-pool iteration lower bound for
$\mathbf{GRS}_2(\mathbf{x}, \mathbf{y})^{q^l}$, bounded shift alignment, Sidelnikov–Shestakov
recovery for degree-$2$ GRS and Goppa codes, and a joint $\mathbb{F}_8$ non-vacuity witness.

## Main declarations

* `IsFrobeniusOrderedBasis`, `cyclicNext`, `cyclicPrev`, `rightCyclicShift`,
  `rightCyclicShiftGL`, `frobenius_basisMatrix_eq_rightCyclicShift_mul`,
  `quadraticRelMatrixCode_stable_frobenius_shift`: Frobenius-ordered bases and shift stability.
* `rowKernel`, `rowImage`, `IsAdjacentTwoBlockAt`, `IsAdjacentTwoBlock`,
  `sum_grsCode_compl_two_le_rowKernel_image`, `frobeniusImage_rowKernel_mul_rightCyclicShift`:
  row-vector operations, adjacent two-block support, and kernel inclusions.
* `grsCode_recovery_of_aligned_pair`, `grsCode_recovery_of_aligned_pair_binary`,
  `card_adjacentTwoBlockAt_eq_of_frobenius_stable`, `alg1_iteration_success_card_ge`,
  `exists_shift_aligned_adjacentTwoBlock`: algebraic recovery, iteration lower bound, alignment.
* `sidelnikov_shestakov_grs2_alternant_recovery`, `exists_nowhere_zero_add_smul_of_card_lt`,
  `exists_nowhere_zero_basis_grs2`, `goppaCode_deg2_recovery_of_frobenius_grs2`,
  `gf8_goppa_deg2_recovery_witness`: Sidelnikov–Shestakov recovery and `GF(8)` joint witness.

## Source correspondence

* `main.tex` (`arXiv:2310.20497v1`, Section 5, L875–1065):
  `\label{assumption: rank2}`, Remark 5.6 (L1061–1063), Sidelnikov–Shestakov recovery (L927–932,
  L1059).

## Formalization Notes

None.
-/

public section

noncomputable section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_2310_20497

open TauCeti InformationTheory

section FrobeniusShift

/-- A family `cB : Fin (m * r) → ι → E` is **Frobenius-ordered** over `F` if each block `l : Fin m`
equals block `0` raised coordinatewise to the `|F|^l`-th power. -/
def IsFrobeniusOrderedBasis (F : Type*) [Fintype F] {E ι : Type*} [Field E] {m r : ℕ}
    (cB : Fin (m * r) → ι → E) : Prop :=
  ∀ (l : Fin m) (a : Fin r) (i : ι), cB (blockRowIndex l a) i =
    (cB (blockRowIndex ⟨0, Nat.zero_lt_of_lt l.2⟩ a) i) ^ (Fintype.card F ^ l.1)

theorem isFrobeniusOrderedBasis_def (F : Type*) [Fintype F] {E ι : Type*} [Field E] {m r : ℕ}
    (cB : Fin (m * r) → ι → E) : IsFrobeniusOrderedBasis F cB = ∀ (l : Fin m) (a : Fin r) (i : ι),
      cB (blockRowIndex l a) i =
        (cB (blockRowIndex ⟨0, Nat.zero_lt_of_lt l.2⟩ a) i) ^ (Fintype.card F ^ l.1) := (rfl)

@[simp, grind =] theorem isFrobeniusOrderedBasis_iff (F : Type*) [Fintype F] {E ι : Type*}
    [Field E] {m r : ℕ} {cB : Fin (m * r) → ι → E} : IsFrobeniusOrderedBasis F cB ↔
      ∀ (l : Fin m) (a : Fin r) (i : ι), cB (blockRowIndex l a) i =
        (cB (blockRowIndex ⟨0, Nat.zero_lt_of_lt l.2⟩ a) i) ^ (Fintype.card F ^ l.1) := Iff.rfl

/-- The canonical generating family `canonicalBasisWord F m r x y` is Frobenius-ordered. -/
theorem isFrobeniusOrderedBasis_canonicalBasisWord (F : Type*) [Fintype F] {E ι : Type*}
    [Field E] (m r : ℕ) (x : ι → E) (y : ι → Eˣ) :
    IsFrobeniusOrderedBasis F (canonicalBasisWord F m r x y) := fun _ _ _ ↦ by simp

/-- Cyclic successor `(l + 1) mod m` on `Fin m`. -/
def cyclicNext (m : ℕ) (l : Fin m) : Fin m := ⟨(l.1 + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt l.2)⟩

/-- Cyclic predecessor `(l + m - 1) mod m` on `Fin m`. -/
def cyclicPrev (m : ℕ) (l : Fin m) : Fin m :=
  ⟨(l.1 + m - 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt l.2)⟩

@[simp, grind =] theorem val_cyclicNext (m : ℕ) (l : Fin m) :
    (cyclicNext m l : ℕ) = (l.1 + 1) % m := (rfl)

@[simp, grind =] theorem val_cyclicPrev (m : ℕ) (l : Fin m) :
    (cyclicPrev m l : ℕ) = (l.1 + m - 1) % m := (rfl)

@[simp] theorem cyclicNext_cyclicPrev (m : ℕ) (l : Fin m) :
    cyclicNext m (cyclicPrev m l) = l := by
  ext; simp only [val_cyclicNext, val_cyclicPrev]
  rcases eq_or_lt_of_le (Nat.zero_le l.1) with hl0 | hlpos
  · rw [← hl0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
      show m - 1 + 1 = m from by omega, Nat.mod_self]
  · rw [show l.1 + m - 1 = (l.1 - 1) + m from by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (a := l.1 - 1) (by omega), show l.1 - 1 + 1 = l.1 from by omega,
      Nat.mod_eq_of_lt l.2]

@[simp] theorem cyclicPrev_cyclicNext (m : ℕ) (l : Fin m) :
    cyclicPrev m (cyclicNext m l) = l := by
  ext; simp only [val_cyclicPrev, val_cyclicNext]
  by_cases hlt : l.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hlt, show l.1 + 1 + m - 1 = l.1 + m from by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt l.2]
  · rw [show l.1 + 1 = m from by omega, Nat.mod_self, zero_add,
      Nat.mod_eq_of_lt (a := m - 1) (by omega)]; omega

private theorem exists_iterate_cyclicNext_eq {m : ℕ} (u v : Fin m) :
    ∃ t : Fin m, (cyclicNext m)^[t.1] u = v := by
  have hval : ∀ k : ℕ, (((cyclicNext m)^[k] u : Fin m) : ℕ) = (u.1 + k) % m := fun k ↦ by
    induction k with
    | zero => simp [Nat.mod_eq_of_lt u.2]
    | succ k ih => rw [Function.iterate_succ_apply', val_cyclicNext, ih, Nat.mod_add_mod, add_assoc]
  refine ⟨⟨(v.1 + m - u.1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt v.2)⟩, Fin.ext ?_⟩
  rw [hval, Nat.add_mod_mod, show u.1 + (v.1 + m - u.1) = v.1 + m from by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt v.2]

private def cyclicBlockPerm (m r : ℕ) : Equiv.Perm (Fin (m * r)) where
  toFun i := blockRowIndex (cyclicNext m ((blockIndexEquiv m r).symm i).1)
    ((blockIndexEquiv m r).symm i).2
  invFun i := blockRowIndex (cyclicPrev m ((blockIndexEquiv m r).symm i).1)
    ((blockIndexEquiv m r).symm i).2
  left_inv i := by obtain ⟨⟨l, a⟩, rfl⟩ := (blockIndexEquiv m r).surjective i; simp
  right_inv i := by obtain ⟨⟨l, a⟩, rfl⟩ := (blockIndexEquiv m r).surjective i; simp

@[simp] private theorem cyclicBlockPerm_blockRowIndex {m r : ℕ} (l : Fin m) (a : Fin r) :
    cyclicBlockPerm m r (blockRowIndex l a) = blockRowIndex (cyclicNext m l) a := by
  simp [cyclicBlockPerm]

@[simp] private theorem cyclicBlockPerm_symm_blockRowIndex {m r : ℕ} (l : Fin m) (a : Fin r) :
    (cyclicBlockPerm m r).symm (blockRowIndex l a) = blockRowIndex (cyclicPrev m l) a := by
  simp [cyclicBlockPerm]

/-- For `3 ≤ m`, the cyclic predecessor and cyclic successor of any `l : Fin m` are distinct. -/
theorem cyclicPrev_ne_cyclicNext_of_three_le {m : ℕ} (hm : 3 ≤ m) (l : Fin m) :
    cyclicPrev m l ≠ cyclicNext m l := by
  intro h; have hval : (l.1 + m - 1) % m = (l.1 + 1) % m := congrArg Fin.val h
  by_cases hl0 : l.1 = 0
  · rw [hl0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  · by_cases hlt : l.1 + 1 < m
    · rw [show l.1 + m - 1 = (l.1 - 1) + m from by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (a := l.1 - 1) (by omega), Nat.mod_eq_of_lt hlt] at hval; omega
    · rw [show l.1 + m - 1 = (m - 2) + m from by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (a := m - 2) (by omega), show l.1 + 1 = m from by omega,
        Nat.mod_self] at hval; omega

private theorem cyclicPrev_ne_self_of_two_le {m : ℕ} (hm : 2 ≤ m) (l : Fin m) :
    cyclicPrev m l ≠ l := by
  intro h; have hval : (l.1 + m - 1) % m = l.1 := congrArg Fin.val h
  by_cases hl0 : l.1 = 0
  · rw [hl0, zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
  · rw [show l.1 + m - 1 = (l.1 - 1) + m from by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (a := l.1 - 1) (by omega)] at hval; omega

/-- The **right `r`-cyclic shift matrix** $\mathbf{S} \in R^{mr \times mr}$ placing $\mathbf{I}_r$
at `(l, cyclicNext m l)` for every `l : Fin m` and `0` elsewhere. -/
def rightCyclicShift (R : Type*) [Semiring R] (m r : ℕ) : Matrix (Fin (m * r)) (Fin (m * r)) R :=
  Matrix.of fun i j ↦ if cyclicBlockPerm m r i = j then 1 else 0

theorem rightCyclicShift_def (R : Type*) [Semiring R] (m r : ℕ) :
    rightCyclicShift R m r = Matrix.of fun i j ↦
      if blockRowIndex (cyclicNext m ((blockIndexEquiv m r).symm i).1)
          ((blockIndexEquiv m r).symm i).2 = j then 1 else 0 := (rfl)

@[simp, grind =] theorem rightCyclicShift_blockRowIndex (R : Type*) [Semiring R] {m r : ℕ}
    (l l' : Fin m) (a a' : Fin r) :
    rightCyclicShift R m r (blockRowIndex l a) (blockRowIndex l' a') =
      if cyclicNext m l = l' ∧ a = a' then 1 else 0 := by
  simp only [rightCyclicShift, Matrix.of_apply, cyclicBlockPerm_blockRowIndex]
  by_cases h : cyclicNext m l = l' ∧ a = a'
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp [h, show blockRowIndex (cyclicNext m l) a ≠ blockRowIndex l' a' from
      fun heq ↦ h (blockRowIndex_injective heq)]

/-- Block structure of `rightCyclicShift`: `(u, v)` is `1` if `v = cyclicNext m u` and `0` else. -/
theorem matrixBlock_rightCyclicShift (R : Type*) [Semiring R] {m r : ℕ} (u v : Fin m) :
    matrixBlock (rightCyclicShift R m r) u v = if v = cyclicNext m u then 1 else 0 := by
  ext b a; rw [matrixBlock_apply, rightCyclicShift_blockRowIndex]
  by_cases hv : v = cyclicNext m u <;> [subst hv; skip] <;> simp [*, Matrix.one_apply, Ne.symm]

@[simp] theorem rightCyclicShift_mul_transpose (R : Type*) [Semiring R] (m r : ℕ) :
    rightCyclicShift R m r * (rightCyclicShift R m r)ᵀ = 1 := by
  ext i k; simp only [Matrix.mul_apply, Matrix.transpose_apply, rightCyclicShift, Matrix.of_apply]
  rw [Finset.sum_eq_single (cyclicBlockPerm m r i)] <;>
    [(by_cases hik : i = k <;> [subst hik; skip] <;>
      simp [*, (cyclicBlockPerm m r).injective.ne (Ne.symm _)]);
     (intro j _ hji; simp [Ne.symm hji]); (intro h; exact absurd (Finset.mem_univ _) h)]

@[simp] theorem transpose_mul_rightCyclicShift (R : Type*) [Semiring R] (m r : ℕ) :
    (rightCyclicShift R m r)ᵀ * rightCyclicShift R m r = 1 := by
  ext i k; simp only [Matrix.mul_apply, Matrix.transpose_apply, rightCyclicShift, Matrix.of_apply]
  rw [Finset.sum_eq_single ((cyclicBlockPerm m r).symm i)] <;>
    [(by_cases hik : i = k <;> [subst hik; skip] <;> simp [*, Ne.symm]);
     (intro j _ hji; simp [show cyclicBlockPerm m r j ≠ i from
       fun h ↦ hji ((cyclicBlockPerm m r).eq_symm_apply.2 h)]);
     (intro h; exact absurd (Finset.mem_univ _) h)]

/-- The right `r`-cyclic shift matrix bundled as an element of `GL_{mr}(R)` with inverse `Sᵀ`. -/
def rightCyclicShiftGL (R : Type*) [CommRing R] (m r : ℕ) :
    Matrix.GeneralLinearGroup (Fin (m * r)) R :=
  ⟨rightCyclicShift R m r, (rightCyclicShift R m r)ᵀ,
    rightCyclicShift_mul_transpose R m r, transpose_mul_rightCyclicShift R m r⟩

@[simp] theorem coe_rightCyclicShiftGL (R : Type*) [CommRing R] (m r : ℕ) :
    (rightCyclicShiftGL R m r : Matrix (Fin (m * r)) (Fin (m * r)) R) =
      rightCyclicShift R m r := (rfl)

theorem coe_rightCyclicShiftGL_inv (R : Type*) [CommRing R] (m r : ℕ) :
    (((rightCyclicShiftGL R m r)⁻¹ : Matrix.GeneralLinearGroup (Fin (m * r)) R) :
        Matrix (Fin (m * r)) (Fin (m * r)) R) = (rightCyclicShift R m r)ᵀ := (rfl)

@[simp] theorem vecMul_rightCyclicShift {R : Type*} [Semiring R] {m r : ℕ}
    (v : Fin (m * r) → R) (l : Fin m) (a : Fin r) :
    (v ᵥ* rightCyclicShift R m r) (blockRowIndex (cyclicNext m l) a) = v (blockRowIndex l a) := by
  simp only [Matrix.vecMul, dotProduct, rightCyclicShift, Matrix.of_apply]
  rw [Finset.sum_eq_single (blockRowIndex l a)] <;> [simp;
    (intro i _ hi; simp [show cyclicBlockPerm m r i ≠ blockRowIndex (cyclicNext m l) a from
      fun h ↦ hi ((cyclicBlockPerm m r).injective
        (h.trans (cyclicBlockPerm_blockRowIndex l a).symm))]);
    (intro h; exact absurd (Finset.mem_univ _) h)]

private theorem vecMul_rightCyclicShift_apply {R : Type*} [Semiring R] {m r : ℕ}
    (v : Fin (m * r) → R) (l : Fin m) (a : Fin r) :
    (v ᵥ* rightCyclicShift R m r) (blockRowIndex l a) = v (blockRowIndex (cyclicPrev m l) a) := by
  simpa using vecMul_rightCyclicShift v (cyclicPrev m l) a

private theorem rightCyclicShift_mul_apply {R α : Type*} [Semiring R] {m r : ℕ}
    (M : Matrix (Fin (m * r)) α R) (l : Fin m) (a : Fin r) (j : α) :
    (rightCyclicShift R m r * M) (blockRowIndex l a) j =
      M (blockRowIndex (cyclicNext m l) a) j := by
  simp only [Matrix.mul_apply, rightCyclicShift, Matrix.of_apply]
  rw [Finset.sum_eq_single (blockRowIndex (cyclicNext m l) a)] <;>
    [simp; (intro k _ hk; simp [Ne.symm hk]); (intro h; exact absurd (Finset.mem_univ _) h)]

private theorem transpose_rightCyclicShift_mul_apply {R α : Type*} [Semiring R] {m r : ℕ}
    (M : Matrix (Fin (m * r)) α R) (l : Fin m) (a : Fin r) (j : α) :
    ((rightCyclicShift R m r)ᵀ * M) (blockRowIndex l a) j =
      M (blockRowIndex (cyclicPrev m l) a) j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rightCyclicShift, Matrix.of_apply]
  rw [Finset.sum_eq_single (blockRowIndex (cyclicPrev m l) a)] <;> [simp;
    (intro k _ hk; simp [show cyclicBlockPerm m r k ≠ blockRowIndex l a from
      fun h ↦ hk (by simpa using congrArg (cyclicBlockPerm m r).symm h)]);
    (intro h; exact absurd (Finset.mem_univ _) h)]

private def frobHom (F : Type*) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] : E →+* E :=
  (FiniteField.frobeniusAlgHom F E).toRingHom

private theorem frobHom_apply (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] (z : E) : frobHom F E z = z ^ Fintype.card F :=
  congrFun (FiniteField.coe_frobeniusAlgHom F E) z

/-- Applying the coordinatewise `|F|`-th power Frobenius map to `basisMatrix cB` of a
Frobenius-ordered family `cB` over a degree-`m` finite extension `E / F` equals left multiplication
by `rightCyclicShift E m r`. -/
theorem frobenius_basisMatrix_eq_rightCyclicShift_mul (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] {m r : ℕ}
    (hm : m = Module.finrank F E) {cB : Fin (m * r) → ι → E}
    (hcB : IsFrobeniusOrderedBasis F cB) :
    (basisMatrix cB).map (fun z ↦ z ^ Fintype.card F) =
      rightCyclicShift E m r * basisMatrix cB := by
  let _ : Fintype E := Fintype.ofFinite E
  ext k i; obtain ⟨⟨l, a⟩, rfl⟩ := (blockIndexEquiv m r).surjective k
  simp only [blockIndexEquiv_apply, Matrix.map_apply, basisMatrix_apply,
    rightCyclicShift_mul_apply, hcB l a i, hcB (cyclicNext m l) a i, ← pow_mul, ← pow_succ]
  by_cases hlt : l.1 + 1 < m
  · simp [Nat.mod_eq_of_lt hlt]
  · have hcardE : Fintype.card E = Fintype.card F ^ m := by
      rw [hm]
      simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := F) (V := E)
    simp [show l.1 + 1 = m from by omega, ← hcardE, FiniteField.pow_card]

/-- Stability of `quadraticRelMatrixCode E cB` under `M ↦ Sᵀ * M^{(q)} * S` for any
Frobenius-ordered family `cB` over a degree-`m` finite field extension `E / F`. -/
theorem quadraticRelMatrixCode_stable_frobenius_shift (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] {m r : ℕ}
    (hm : m = Module.finrank F E) {cB : Fin (m * r) → ι → E}
    (hcB : IsFrobeniusOrderedBasis F cB) {M : Matrix (Fin (m * r)) (Fin (m * r)) E}
    (hM : M ∈ quadraticRelMatrixCode E cB) :
    (rightCyclicShift E m r)ᵀ * M.map (fun z ↦ z ^ Fintype.card F) *
      rightCyclicShift E m r ∈ quadraticRelMatrixCode E cB := by
  obtain ⟨c, hc, rfl⟩ := (mem_quadraticRelMatrixCode_iff E).1 hM
  let c' : UpperTriIndex (m * r) → E := fun p ↦ (c p) ^ Fintype.card F
  let cB' : Fin (m * r) → ι → E := fun k i ↦ (cB k i) ^ Fintype.card F
  have hc' : c' ∈ quadraticRelCode E cB' := by
    rw [mem_quadraticRelCode_iff] at hc ⊢; ext i
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Pi.zero_apply,
      map_sum, map_mul, frobHom_apply, c', cB'] using
      congrArg (frobHom F E) (congrFun hc i) |>.trans (map_zero (frobHom F E))
  have hrel_map : (relMatrix E c).map (fun z ↦ z ^ Fintype.card F) = relMatrix E c' := by
    ext i j; rcases lt_trichotomy i j with hij | rfl | hji <;>
      simp [*, ← frobHom_apply F, map_ofNat, c']
  have hmat : Matrix.of cB' =
      (rightCyclicShiftGL E m r : Matrix (Fin (m * r)) (Fin (m * r)) E) * Matrix.of cB := by
    rw [← basisMatrix_def cB', ← basisMatrix_def cB, coe_rightCyclicShiftGL,
      ← frobenius_basisMatrix_eq_rightCyclicShift_mul F hm hcB]; ext k i; simp [cB']
  exact (mem_quadraticRelMatrixCode_congruence_iff E cB cB' (rightCyclicShiftGL E m r) hmat _).1
    (hrel_map ▸ (mem_quadraticRelMatrixCode_iff E).2 ⟨c', hc', rfl⟩)

end FrobeniusShift

/-! ### Row-vector kernels, adjacent two-block matrices, and kernel inclusions -/

section KernelAndTwoBlock

/-- Left row-vector kernel `{v : Fin k → R | v ᵥ* B = 0}` of a `k × k` matrix `B`. -/
def rowKernel {R : Type*} [CommRing R] {k : ℕ}
    (B : Matrix (Fin k) (Fin k) R) : Submodule R (Fin k → R) :=
  LinearMap.ker (Matrix.vecMulLinear B)

theorem rowKernel_def {R : Type*} [CommRing R] {k : ℕ} (B : Matrix (Fin k) (Fin k) R) :
    rowKernel B = LinearMap.ker (Matrix.vecMulLinear B) := (rfl)

@[simp, grind =] theorem mem_rowKernel_iff {R : Type*} [CommRing R] {k : ℕ}
    {B : Matrix (Fin k) (Fin k) R} {v : Fin k → R} : v ∈ rowKernel B ↔ v ᵥ* B = 0 :=
  LinearMap.mem_ker

/-- When `B` is symmetric, `rowKernel B` coincides with `LinearMap.ker B.mulVecLin`. -/
theorem rowKernel_eq_ker_mulVecLin_of_isSymm {R : Type*} [CommRing R] {k : ℕ}
    {B : Matrix (Fin k) (Fin k) R} (hB : B.IsSymm) : rowKernel B = LinearMap.ker B.mulVecLin := by
  rw [rowKernel_def, ← Matrix.vecMulLinear_transpose, hB.eq]

/-- Right multiplication image `V M = {v ᵥ* M | v ∈ V}` of a row-vector submodule `V` under `M`. -/
def rowImage {R α β : Type*} [CommSemiring R] [Fintype α]
    (V : Submodule R (α → R)) (M : Matrix α β R) : Submodule R (β → R) :=
  V.map (Matrix.vecMulLinear M)

theorem rowImage_def {R α β : Type*} [CommSemiring R] [Fintype α]
    (V : Submodule R (α → R)) (M : Matrix α β R) : rowImage V M = V.map (Matrix.vecMulLinear M) :=
  (rfl)

@[simp, grind =] theorem mem_rowImage_iff {R α β : Type*} [CommSemiring R] [Fintype α]
    {V : Submodule R (α → R)} {M : Matrix α β R} {w : β → R} :
    w ∈ rowImage V M ↔ ∃ v ∈ V, v ᵥ* M = w := by
  rw [rowImage_def, Submodule.mem_map]; simp only [Matrix.vecMulLinear_apply]

/-- Associativity `(V M) N = V (M * N)` for `rowImage`. -/
theorem rowImage_mul {R α β γ : Type*} [CommSemiring R] [Fintype α] [Fintype β]
    (V : Submodule R (α → R)) (M : Matrix α β R) (N : Matrix β γ R) :
    rowImage (rowImage V M) N = rowImage V (M * N) := by
  rw [rowImage_def, rowImage_def, rowImage_def, ← Submodule.map_comp]
  congr 1; exact LinearMap.ext fun v ↦ Matrix.vecMul_vecMul v M N

/-- Distributivity `(V₁ ⊔ V₂) M = V₁ M ⊔ V₂ M` for `rowImage`. -/
theorem rowImage_sup {R α β : Type*} [CommSemiring R] [Fintype α]
    (V₁ V₂ : Submodule R (α → R)) (M : Matrix α β R) :
    rowImage (V₁ ⊔ V₂) M = rowImage V₁ M ⊔ rowImage V₂ M := Submodule.map_sup _ _ _

/-- An `mr × mr` matrix `A` has **adjacent two-block support at `l : Fin m`** if every `r × r`
block `matrixBlock A u v` vanishes outside `{cyclicPrev m l, l} × {cyclicPrev m l, l}`. -/
def IsAdjacentTwoBlockAt {R : Type*} [Zero R] {m r : ℕ} (l : Fin m)
    (A : Matrix (Fin (m * r)) (Fin (m * r)) R) : Prop :=
  ∀ u v : Fin m,
    (u ≠ cyclicPrev m l ∧ u ≠ l) ∨ (v ≠ cyclicPrev m l ∧ v ≠ l) → matrixBlock A u v = 0

theorem isAdjacentTwoBlockAt_def {R : Type*} [Zero R] {m r : ℕ} (l : Fin m)
    (A : Matrix (Fin (m * r)) (Fin (m * r)) R) : IsAdjacentTwoBlockAt l A = ∀ u v : Fin m,
      (u ≠ cyclicPrev m l ∧ u ≠ l) ∨ (v ≠ cyclicPrev m l ∧ v ≠ l) → matrixBlock A u v = 0 := (rfl)

@[simp, grind =] theorem isAdjacentTwoBlockAt_iff {R : Type*} [Zero R] {m r : ℕ} {l : Fin m}
    {A : Matrix (Fin (m * r)) (Fin (m * r)) R} : IsAdjacentTwoBlockAt l A ↔ ∀ u v : Fin m,
      (u ≠ cyclicPrev m l ∧ u ≠ l) ∨ (v ≠ cyclicPrev m l ∧ v ≠ l) → matrixBlock A u v = 0 :=
  Iff.rfl

/-- An `mr × mr` matrix `A` has **adjacent two-block support** if `IsAdjacentTwoBlockAt l A` holds
for some cyclic block index `l : Fin m`. -/
def IsAdjacentTwoBlock {R : Type*} [Zero R] {m r : ℕ}
    (A : Matrix (Fin (m * r)) (Fin (m * r)) R) : Prop := ∃ l : Fin m, IsAdjacentTwoBlockAt l A

theorem isAdjacentTwoBlock_def {R : Type*} [Zero R] {m r : ℕ}
    (A : Matrix (Fin (m * r)) (Fin (m * r)) R) :
    IsAdjacentTwoBlock A = ∃ l : Fin m, IsAdjacentTwoBlockAt l A := (rfl)

@[simp, grind =] theorem isAdjacentTwoBlock_iff {R : Type*} [Zero R] {m r : ℕ}
    {A : Matrix (Fin (m * r)) (Fin (m * r)) R} :
    IsAdjacentTwoBlock A ↔ ∃ l : Fin m, IsAdjacentTwoBlockAt l A := Iff.rfl

/-- Shifting `l` to `cyclicNext m l` rewrites `IsAdjacentTwoBlockAt` on `{l, cyclicNext m l}`. -/
theorem isAdjacentTwoBlockAt_cyclicNext_iff {R : Type*} [Zero R] {m r : ℕ} (l : Fin m)
    (A : Matrix (Fin (m * r)) (Fin (m * r)) R) :
    IsAdjacentTwoBlockAt (cyclicNext m l) A ↔ ∀ u v : Fin m,
      (u ≠ l ∧ u ≠ cyclicNext m l) ∨ (v ≠ l ∧ v ≠ cyclicNext m l) → matrixBlock A u v = 0 := by
  simp [isAdjacentTwoBlockAt_iff]

/-- Equivalence between `{cyclicPrev m l, l}` and `{l, cyclicNext m l}` forms of
`IsAdjacentTwoBlock`. -/
theorem isAdjacentTwoBlock_iff_exists_next {R : Type*} [Zero R] {m r : ℕ}
    (A : Matrix (Fin (m * r)) (Fin (m * r)) R) :
    IsAdjacentTwoBlock A ↔ ∃ l : Fin m, ∀ u v : Fin m,
      (u ≠ l ∧ u ≠ cyclicNext m l) ∨ (v ≠ l ∧ v ≠ cyclicNext m l) → matrixBlock A u v = 0 :=
  ⟨fun ⟨l, hl⟩ ↦ ⟨cyclicPrev m l,
    by rwa [← isAdjacentTwoBlockAt_cyclicNext_iff, cyclicNext_cyclicPrev]⟩,
   fun ⟨l, hl⟩ ↦ ⟨cyclicNext m l, (isAdjacentTwoBlockAt_cyclicNext_iff l A).2 hl⟩⟩

private def blockCoordSubspace (R : Type*) [Semiring R] (m r : ℕ) (S : Set (Fin m)) :
    Submodule R (Fin (m * r) → R) where
  carrier := {d | ∀ u : Fin m, u ∉ S → ∀ a : Fin r, d (blockRowIndex u a) = 0}
  add_mem' hd₁ hd₂ u hu a := by simp [hd₁ u hu a, hd₂ u hu a]
  zero_mem' _ _ _ := rfl
  smul_mem' c _ hd u hu a := by simp [hd u hu a]

@[simp] private theorem mem_blockCoordSubspace {R : Type*} [Semiring R] {m r : ℕ}
    {S : Set (Fin m)} {d : Fin (m * r) → R} : d ∈ blockCoordSubspace R m r S ↔
      ∀ u : Fin m, u ∉ S → ∀ a : Fin r, d (blockRowIndex u a) = 0 := Iff.rfl

private theorem blockCoordSubspace_sup {R : Type*} [Semiring R] (m r : ℕ)
    (S₁ S₂ : Set (Fin m)) : blockCoordSubspace R m r S₁ ⊔ blockCoordSubspace R m r S₂ =
      blockCoordSubspace R m r (S₁ ∪ S₂) := by
  classical
  refine le_antisymm (sup_le (fun d hd u hu a ↦ hd u (fun h ↦ hu (Or.inl h)) a)
    (fun d hd u hu a ↦ hd u (fun h ↦ hu (Or.inr h)) a)) fun d hd ↦ ?_
  let d₁ : Fin (m * r) → R := fun k ↦ if ((blockIndexEquiv m r).symm k).1 ∈ S₁ then d k else 0
  let d₂ : Fin (m * r) → R := fun k ↦ if ((blockIndexEquiv m r).symm k).1 ∈ S₁ then 0 else d k
  refine (show d₁ + d₂ = d from funext fun k ↦ by
    by_cases hk : ((blockIndexEquiv m r).symm k).1 ∈ S₁ <;> simp [d₁, d₂, hk]) ▸
    Submodule.add_mem_sup (fun u hu a ↦ by simp [d₁, hu]) fun u hu a ↦ ?_
  by_cases hu₁ : u ∈ S₁ <;> [simp [d₂, hu₁]; simp [d₂, hu₁, hd u (fun h ↦ h.elim hu₁ hu) a]]

private theorem euclideanDual_blockCoordSubspace {E : Type*} [Field E] (m r : ℕ)
    (S : Set (Fin m)) :
    (blockCoordSubspace E m r S).euclideanDual = blockCoordSubspace E m r Sᶜ := by
  classical
  ext z; rw [Submodule.mem_euclideanDual, mem_blockCoordSubspace]
  refine ⟨fun hz u hu a ↦ ?_, fun hz d hd ↦ ?_⟩
  · simpa using hz (Pi.single (blockRowIndex u a) 1) fun u' hu' a' ↦ Pi.single_eq_of_ne (by
      intro h; rcases blockRowIndex_injective h with ⟨rfl, -⟩; exact hu' (Classical.not_not.1 hu)) 1
  · simp only [dotProduct]; rw [← (blockIndexEquiv m r).sum_comp]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp : p.1 ∈ S <;> [simp [hz p.1 (fun hc ↦ hc hp) p.2]; simp [hd p.1 hp p.2]]

private theorem finrank_blockCoordSubspace {E : Type*} [Field E] (m r : ℕ) (S : Finset (Fin m)) :
    Module.finrank E (blockCoordSubspace E m r (S : Set (Fin m))) = S.card * r := by
  classical
  let e : blockCoordSubspace E m r (S : Set (Fin m)) ≃ₗ[E] (↥S × Fin r → E) :=
    { toFun := fun d p ↦ d.1 (blockRowIndex p.1.1 p.2)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨fun k ↦ if hk : ((blockIndexEquiv m r).symm k).1 ∈ S then
        f (⟨_, hk⟩, ((blockIndexEquiv m r).symm k).2) else 0,
        fun u hu a ↦ by have hu' : u ∉ S := hu; simp [hu']⟩
      left_inv := fun d ↦ Subtype.ext <| funext fun k ↦ by
        obtain ⟨⟨u, a⟩, rfl⟩ := (blockIndexEquiv m r).surjective k
        by_cases hu : u ∈ S <;> [simp [hu]; simp [hu, d.2 u hu a]]
      right_inv := fun f ↦ funext fun ⟨⟨u, hu⟩, a⟩ ↦ by simp [hu] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]

private theorem rowImage_blockCoordSubspace_canonicalBasis (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] (m r : ℕ)
    (x : ι → E) (y : ι → Eˣ) (S : Set (Fin m)) :
    rowImage (blockCoordSubspace E m r S) (basisMatrix (canonicalBasisWord F m r x y)) =
      ⨆ (j : Fin m) (_ : j ∈ S), LinearCode.frobeniusImage F j.1 (grsCode x y r) := by
  classical
  let cA := canonicalBasisWord F m r x y; refine le_antisymm ?_ (iSup₂_le fun j hj ↦ ?_)
  · intro w hw; rcases mem_rowImage_iff.1 hw with ⟨d, hd, rfl⟩
    rw [show d ᵥ* basisMatrix cA = ∑ j ∈ Finset.univ.filter (· ∈ S),
        ∑ a : Fin r, d (blockRowIndex j a) • cA (blockRowIndex j a) from funext fun i ↦ by
      simp only [Matrix.vecMul, dotProduct, basisMatrix_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [← (blockIndexEquiv m r).sum_comp, Fintype.sum_prod_type]
      simp only [blockIndexEquiv_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S),
        Finset.sum_eq_zero (s := Finset.univ.filter fun u ↦ u ∉ S) fun u hu ↦
          Finset.sum_eq_zero fun a _ ↦ by rw [hd u (Finset.mem_filter.1 hu).2 a, zero_mul],
        add_zero]]
    refine Submodule.sum_mem _ fun j hj ↦ le_iSup₂ (f := fun (u : Fin m) (_ : u ∈ S) ↦
      LinearCode.frobeniusImage F u.1 (grsCode x y r)) j (Finset.mem_filter.1 hj).2 ?_
    rw [LinearCode.frobeniusImage_grsCode, ← span_canonicalBasisWord_block F m r x y j]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · rw [LinearCode.frobeniusImage_grsCode, ← span_canonicalBasisWord_block F m r x y j,
      Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    refine mem_rowImage_iff.2 ⟨Pi.single (blockRowIndex j a) 1, fun u hu b ↦ Pi.single_eq_of_ne
      (by intro h; rcases blockRowIndex_injective h with ⟨rfl, -⟩; exact hu hj) 1, ?_⟩
    ext i; simp [Matrix.vecMul]

private theorem blockCoordSubspace_le_rowKernel {R : Type*} [CommRing R] {m r : ℕ}
    {l : Fin m} {A : Matrix (Fin (m * r)) (Fin (m * r)) R} (hA : IsAdjacentTwoBlockAt l A) :
    blockCoordSubspace R m r {u : Fin m | u ≠ cyclicPrev m l ∧ u ≠ l} ≤ rowKernel A := by
  intro d hd; rw [mem_rowKernel_iff]; ext k
  obtain ⟨⟨v, a⟩, rfl⟩ := (blockIndexEquiv m r).surjective k
  simp only [blockIndexEquiv_apply, Matrix.vecMul, dotProduct, Pi.zero_apply]
  rw [← (blockIndexEquiv m r).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hu : u ≠ cyclicPrev m l ∧ u ≠ l
  · simp only [blockIndexEquiv_apply, ← matrixBlock_apply A u v b a,
      hA u v (Or.inl hu), Matrix.zero_apply, mul_zero]
  · simp only [blockIndexEquiv_apply, hd u hu b, zero_mul]

private theorem vecMul_eq_zero_of_mul_right {R : Type*} [CommRing R] {k : ℕ}
    {v : Fin k → R} {A P Pi : Matrix (Fin k) (Fin k) R}
    (hPPi : P * Pi = 1) (h0 : v ᵥ* (A * P) = 0) : v ᵥ* A = 0 := by
  calc v ᵥ* A = v ᵥ* (A * (P * Pi)) := by rw [hPPi, Matrix.mul_one]
    _ = (v ᵥ* (A * P)) ᵥ* Pi := by rw [← Matrix.mul_assoc, ← Matrix.vecMul_vecMul]
    _ = 0 := by rw [h0, Matrix.zero_vecMul]

private theorem mem_rowKernel_of_congruence {R : Type*} [CommRing R] {k : ℕ}
    {P : Matrix.GeneralLinearGroup (Fin k) R} {B : Matrix (Fin k) (Fin k) R} {d : Fin k → R}
    (hd : d ∈ rowKernel (P.1ᵀ * B * P.1)) : d ᵥ* P.1ᵀ ∈ rowKernel B := by
  rw [mem_rowKernel_iff] at hd ⊢; rw [Matrix.vecMul_vecMul]
  exact vecMul_eq_zero_of_mul_right (Units.mul_inv P) hd

/-- Inclusion of $\sum_{j \notin \{l - 1 \bmod m, l\}} \mathbf{GRS}_2(\mathbf{x}, \mathbf{y})^{q^j}$
in $(\ker \mathbf{B}) (\mathbf{P}^{-1})^\top \mathbf{P}^{-1} \mathbf{H}_{\mathcal{B}}$ whenever
$\mathbf{P}^\top \mathbf{B} \mathbf{P}$ has adjacent two-block support at `l`. -/
theorem sum_grsCode_compl_two_le_rowKernel_image (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] {m : ℕ}
    (x : ι → E) (y : ι → Eˣ) {cB : Fin (m * 2) → ι → E}
    {P : Matrix.GeneralLinearGroup (Fin (m * 2)) E}
    (hP : basisMatrix cB = P.1 * basisMatrix (canonicalBasisWord F m 2 x y))
    {B : Matrix (Fin (m * 2)) (Fin (m * 2)) E} {l : Fin m}
    (hB : IsAdjacentTwoBlockAt l (P.1ᵀ * B * P.1)) :
    (⨆ (j : Fin m) (_ : j ≠ cyclicPrev m l ∧ j ≠ l),
        LinearCode.frobeniusImage F j.1 (grsCode x y 2)) ≤
      rowImage (rowImage (rowKernel B) (P⁻¹).1ᵀ) ((P⁻¹).1 * basisMatrix cB) := by
  have hHB : (P⁻¹).1 * basisMatrix cB = basisMatrix (canonicalBasisWord F m 2 x y) := by
    rw [hP, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hPTPiT : P.1ᵀ * (P⁻¹).1ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  rw [hHB]
  change (⨆ (j : Fin m) (_ : j ∈ {j : Fin m | j ≠ cyclicPrev m l ∧ j ≠ l}),
      LinearCode.frobeniusImage F j.1 (grsCode x y 2)) ≤ _
  rw [← rowImage_blockCoordSubspace_canonicalBasis F m 2 x y]
  refine Submodule.map_mono fun d hd ↦ mem_rowImage_iff.2
    ⟨d ᵥ* P.1ᵀ, mem_rowKernel_of_congruence (blockCoordSubspace_le_rowKernel hB hd), ?_⟩
  rw [Matrix.vecMul_vecMul, hPTPiT, Matrix.vecMul_one]

/-- Existential GRS-sum inclusion in $(\ker \mathbf{B}) (\mathbf{P}^{-1})^\top \mathbf{P}^{-1}
\mathbf{H}_{\mathcal{B}}$ under `IsAdjacentTwoBlock (Pᵀ * B * P)`. -/
theorem exists_sum_grsCode_compl_two_le_rowKernel_image (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] {m : ℕ}
    (x : ι → E) (y : ι → Eˣ) {cB : Fin (m * 2) → ι → E}
    {P : Matrix.GeneralLinearGroup (Fin (m * 2)) E}
    (hP : basisMatrix cB = P.1 * basisMatrix (canonicalBasisWord F m 2 x y))
    {B : Matrix (Fin (m * 2)) (Fin (m * 2)) E} (hB : IsAdjacentTwoBlock (P.1ᵀ * B * P.1)) :
    ∃ l : Fin m, (⨆ (j : Fin m) (_ : j ≠ cyclicPrev m l ∧ j ≠ l),
        LinearCode.frobeniusImage F j.1 (grsCode x y 2)) ≤
      rowImage (rowImage (rowKernel B) (P⁻¹).1ᵀ) ((P⁻¹).1 * basisMatrix cB) :=
  let ⟨l, hl⟩ := hB; ⟨l, sum_grsCode_compl_two_le_rowKernel_image F x y hP hl⟩

private theorem frobeniusWordMap_vecMul (F : Type*) [Field F] [Fintype F]
    {E α β : Type*} [Field E] [Algebra F E] [Fintype α] (v : α → E) (M : Matrix α β E) :
    LinearCode.frobeniusWordMap (Fintype.card F ^ 1) E β (v ᵥ* M) =
      LinearCode.frobeniusWordMap (Fintype.card F ^ 1) E α v ᵥ*
        M.map (fun z ↦ z ^ Fintype.card F) := by
  ext j; simp only [LinearCode.frobeniusWordMap_apply, pow_one, Matrix.vecMul, dotProduct,
    Matrix.map_apply, ← frobHom_apply F, map_sum, map_mul]

/-- Frobenius-shifted kernel identity $\mathcal{V}^{(q)} \mathbf{S} = \ker(\mathbf{S}^\top
\mathbf{B}^{(q)} \mathbf{S})$ for $\mathcal{V} = \ker(\mathbf{B})$. -/
theorem frobeniusImage_rowKernel_mul_rightCyclicShift (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Finite E] [Algebra F E] {m r : ℕ}
    (B : Matrix (Fin (m * r)) (Fin (m * r)) E) :
    rowImage (LinearCode.frobeniusImage F 1 (rowKernel B)) (rightCyclicShift E m r) =
      rowKernel ((rightCyclicShift E m r)ᵀ *
        B.map (fun z ↦ z ^ Fintype.card F) * rightCyclicShift E m r) := by
  let S := rightCyclicShift E m r; ext w; rw [mem_rowImage_iff, mem_rowKernel_iff]; constructor
  · rintro ⟨u, hu, rfl⟩; rcases (LinearCode.mem_frobeniusImage_iff F).1 hu with ⟨v, hv, rfl⟩
    have huB : LinearCode.frobeniusWordMap (Fintype.card F ^ 1) E (Fin (m * r)) v ᵥ*
        B.map (fun z ↦ z ^ Fintype.card F) = 0 := by
      rw [← frobeniusWordMap_vecMul F v B, mem_rowKernel_iff.1 hv]
      ext j; simp [zero_pow Fintype.card_ne_zero]
    rw [Matrix.vecMul_vecMul, Matrix.mul_assoc, ← Matrix.mul_assoc S Sᵀ,
      rightCyclicShift_mul_transpose, Matrix.one_mul, ← Matrix.vecMul_vecMul, huB,
      Matrix.zero_vecMul]
  · intro hw
    obtain ⟨v, hv⟩ := LinearCode.surjective_frobeniusWordMap F 1 E (Fin (m * r)) (w ᵥ* Sᵀ)
    refine ⟨w ᵥ* Sᵀ, (LinearCode.mem_frobeniusImage_iff F).2 ⟨v, ?_, hv⟩, ?_⟩
    · rw [mem_rowKernel_iff]
      have hw1 : (w ᵥ* Sᵀ) ᵥ* (B.map (fun z ↦ z ^ Fintype.card F) * S) = 0 := by
        simpa only [Matrix.vecMul_vecMul, Matrix.mul_assoc] using hw
      have hwB : LinearCode.frobeniusWordMap (Fintype.card F ^ 1) E (Fin (m * r)) (v ᵥ* B) = 0 := by
        rw [frobeniusWordMap_vecMul F v B, hv]
        exact vecMul_eq_zero_of_mul_right (rightCyclicShift_mul_transpose E m r) hw1
      ext j; have hj := congrFun hwB j
      simp only [LinearCode.frobeniusWordMap_apply, pow_one, Pi.zero_apply, ← frobHom_apply F] at hj
      exact (frobHom F E).injective (hj.trans (frobHom F E).map_zero.symm)
    · dsimp only [S]; rw [Matrix.vecMul_vecMul, transpose_mul_rightCyclicShift, Matrix.vecMul_one]

end KernelAndTwoBlock

/-! ### Algebraic recovery of $\mathbf{GRS}_2$, iteration lower bound, and shift alignment -/

section RecoveryAndAlignment

private theorem map_frobenius_mul (F : Type*) [Field F] [Fintype F]
    {E α β γ : Type*} [Field E] [Algebra F E] [Fintype β]
    (M : Matrix α β E) (N : Matrix β γ E) :
    (M * N).map (fun z ↦ z ^ Fintype.card F) =
      M.map (fun z ↦ z ^ Fintype.card F) * N.map (fun z ↦ z ^ Fintype.card F) := by
  ext a c; simp only [Matrix.map_apply, Matrix.mul_apply, ← frobHom_apply F, map_sum, map_mul]

private theorem map_frobenius_one (F : Type*) [Field F] [Fintype F]
    {E α : Type*} [Field E] [DecidableEq α] :
    (1 : Matrix α α E).map (fun z ↦ z ^ Fintype.card F) = 1 := by
  ext a b; by_cases hab : a = b <;> [subst hab; skip] <;> simp [*, Fintype.card_ne_zero]

private theorem frobenius_comm_rightCyclicShift_of_basisMatrix (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] {m r : ℕ}
    (hm : m = Module.finrank F E) {x : ι → E} {y : ι → Eˣ}
    (hA_li : LinearIndependent E (canonicalBasisWord F m r x y))
    {cB : Fin (m * r) → ι → E} (hcB : IsFrobeniusOrderedBasis F cB)
    {PM : Matrix (Fin (m * r)) (Fin (m * r)) E}
    (hP : basisMatrix cB = PM * basisMatrix (canonicalBasisWord F m r x y)) :
    PM.map (fun z ↦ z ^ Fintype.card F) * rightCyclicShift E m r =
      rightCyclicShift E m r * PM := by
  let cA := canonicalBasisWord F m r x y
  have heq : (PM.map (fun z ↦ z ^ Fintype.card F) * rightCyclicShift E m r) * basisMatrix cA =
      (rightCyclicShift E m r * PM) * basisMatrix cA := by
    rw [Matrix.mul_assoc, ← frobenius_basisMatrix_eq_rightCyclicShift_mul F hm
      (isFrobeniusOrderedBasis_canonicalBasisWord F m r x y), ← map_frobenius_mul F PM,
      ← hP, frobenius_basisMatrix_eq_rightCyclicShift_mul F hm hcB, hP, Matrix.mul_assoc]
  ext k j; refine sub_eq_zero.1 ?_
  refine Fintype.linearIndependent_iff.1 hA_li
    (fun j ↦ ((PM.map (fun z ↦ z ^ Fintype.card F) * rightCyclicShift E m r) k j -
      (rightCyclicShift E m r * PM) k j)) (funext fun i ↦ ?_) j
  have hi := congrFun (congrFun heq k) i
  simp only [Matrix.mul_apply, basisMatrix_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    sub_mul, Finset.sum_sub_distrib, Pi.zero_apply] at hi ⊢
  exact sub_eq_zero.2 hi

private theorem isAdjacentTwoBlockAt_frobenius_shift (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] {m r : ℕ}
    (hm : m = Module.finrank F E) {x : ι → E} {y : ι → Eˣ}
    (hA_li : LinearIndependent E (canonicalBasisWord F m r x y))
    {cB : Fin (m * r) → ι → E} (hcB : IsFrobeniusOrderedBasis F cB)
    {P : Matrix.GeneralLinearGroup (Fin (m * r)) E}
    (hP : basisMatrix cB = P.1 * basisMatrix (canonicalBasisWord F m r x y))
    {B : Matrix (Fin (m * r)) (Fin (m * r)) E} {l : Fin m}
    (hl : IsAdjacentTwoBlockAt l (P.1ᵀ * B * P.1)) :
    IsAdjacentTwoBlockAt (cyclicNext m l)
      (P.1ᵀ * ((rightCyclicShift E m r)ᵀ * B.map (fun z ↦ z ^ Fintype.card F) *
        rightCyclicShift E m r) * P.1) := by
  let S := rightCyclicShift E m r
  have hcomm := frobenius_comm_rightCyclicShift_of_basisMatrix F hm hA_li hcB hP
  have hcommT : P.1ᵀ * Sᵀ = Sᵀ * P.1ᵀ.map (fun z ↦ z ^ Fintype.card F) := by
    have h := congrArg Matrix.transpose hcomm
    rw [Matrix.transpose_mul, Matrix.transpose_mul] at h; exact h.symm
  have hconj : P.1ᵀ * (Sᵀ * B.map (fun z ↦ z ^ Fintype.card F) * S) * P.1 =
      Sᵀ * (P.1ᵀ * B * P.1).map (fun z ↦ z ^ Fintype.card F) * S := by
    calc P.1ᵀ * (Sᵀ * B.map (fun z ↦ z ^ Fintype.card F) * S) * P.1
        = (P.1ᵀ * Sᵀ) * B.map (fun z ↦ z ^ Fintype.card F) * (S * P.1) := by
          simp only [Matrix.mul_assoc]
      _ = (Sᵀ * P.1ᵀ.map (fun z ↦ z ^ Fintype.card F)) * B.map (fun z ↦ z ^ Fintype.card F) *
            (P.1.map (fun z ↦ z ^ Fintype.card F) * S) := by rw [hcommT, ← hcomm]
      _ = Sᵀ * (P.1ᵀ * B * P.1).map (fun z ↦ z ^ Fintype.card F) * S := by
          simp only [map_frobenius_mul F, Matrix.mul_assoc]
  rw [hconj, isAdjacentTwoBlockAt_cyclicNext_iff]; intro u v huv; ext b a
  simp only [matrixBlock_apply, S,
    show ∀ M : Matrix (Fin (m * r)) (Fin (m * r)) E,
      (M * rightCyclicShift E m r) (blockRowIndex u b) (blockRowIndex v a) =
        M (blockRowIndex u b) (blockRowIndex (cyclicPrev m v) a) from
      fun M ↦ vecMul_rightCyclicShift_apply (M _) v a,
    transpose_rightCyclicShift_mul_apply, Matrix.map_apply, Matrix.zero_apply]
  have huv' : (cyclicPrev m u ≠ cyclicPrev m l ∧ cyclicPrev m u ≠ l) ∨
      (cyclicPrev m v ≠ cyclicPrev m l ∧ cyclicPrev m v ≠ l) :=
    huv.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨fun h ↦ h1 (by simpa using congrArg (cyclicNext m) h),
        fun h ↦ h2 (by simpa using congrArg (cyclicNext m) h)⟩)
      (fun ⟨h1, h2⟩ ↦ Or.inr ⟨fun h ↦ h1 (by simpa using congrArg (cyclicNext m) h),
        fun h ↦ h2 (by simpa using congrArg (cyclicNext m) h)⟩)
  have h0 := congrFun (congrFun (hl (cyclicPrev m u) (cyclicPrev m v) huv') b) a
  simp only [matrixBlock_apply, Matrix.zero_apply] at h0; rw [h0, zero_pow Fintype.card_ne_zero]

private theorem rowImage_inf_rowKernel_eq_blockCoordSubspace {E : Type*} [Field E]
    {m : ℕ} (h2m : 2 ≤ m) {P : Matrix.GeneralLinearGroup (Fin (m * 2)) E}
    {B₁ B₂ : Matrix (Fin (m * 2)) (Fin (m * 2)) E} {l : Fin m}
    (hB₁ : IsAdjacentTwoBlockAt l (P.1ᵀ * B₁ * P.1))
    (hB₂ : IsAdjacentTwoBlockAt l (P.1ᵀ * B₂ * P.1))
    (hdim : Module.finrank E ↥(rowKernel B₁ ⊓ rowKernel B₂) = 2 * m - 4) :
    rowImage (rowKernel B₁ ⊓ rowKernel B₂) (P⁻¹).1ᵀ =
      blockCoordSubspace E m 2 {j : Fin m | j ≠ cyclicPrev m l ∧ j ≠ l} := by
  classical
  have hPTPiT : P.1ᵀ * (P⁻¹).1ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  have hPiTPT : (P⁻¹).1ᵀ * P.1ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  let S₁ : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j ≠ cyclicPrev m l ∧ j ≠ l
  have hcoe : (S₁ : Set (Fin m)) = {j : Fin m | j ≠ cyclicPrev m l ∧ j ≠ l} := by ext j; simp [S₁]
  have hsub : blockCoordSubspace E m 2 (S₁ : Set (Fin m)) ≤
      rowImage (rowKernel B₁ ⊓ rowKernel B₂) (P⁻¹).1ᵀ := by
    rw [hcoe]; intro d hd
    refine mem_rowImage_iff.2 ⟨d ᵥ* P.1ᵀ,
      ⟨mem_rowKernel_of_congruence (blockCoordSubspace_le_rowKernel hB₁ hd),
       mem_rowKernel_of_congruence (blockCoordSubspace_le_rowKernel hB₂ hd)⟩, ?_⟩
    rw [Matrix.vecMul_vecMul, hPTPiT, Matrix.vecMul_one]
  have hS₁_card : S₁.card = m - 2 := by
    have hcomp : S₁ = (Finset.univ.erase (cyclicPrev m l)).erase l := by ext j; simp [S₁, and_comm]
    rw [hcomp, Finset.card_erase_of_mem (Finset.mem_erase.2
      ⟨(cyclicPrev_ne_self_of_two_le h2m l).symm, Finset.mem_univ l⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  let e : (Fin (m * 2) → E) ≃ₗ[E] (Fin (m * 2) → E) :=
    { toFun := Matrix.vecMulLinear (P⁻¹).1ᵀ, map_add' := map_add _, map_smul' := map_smul _
      invFun := Matrix.vecMulLinear P.1ᵀ
      left_inv := fun v ↦ by
        simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, hPiTPT, Matrix.vecMul_one]
      right_inv := fun v ↦ by
        simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, hPTPiT, Matrix.vecMul_one] }
  have hfin_img : Module.finrank E ↥(rowImage (rowKernel B₁ ⊓ rowKernel B₂) (P⁻¹).1ᵀ) =
      2 * m - 4 := by
    rw [rowImage_def, show Matrix.vecMulLinear (P⁻¹).1ᵀ = e.toLinearMap from rfl,
      LinearEquiv.finrank_map_eq, hdim]
  have hfin_blk : Module.finrank E ↥(blockCoordSubspace E m 2 (S₁ : Set (Fin m))) = 2 * m - 4 := by
    rw [finrank_blockCoordSubspace, hS₁_card]; omega
  rw [← hcoe]; exact (Submodule.eq_of_le_of_finrank_eq hsub (hfin_blk.trans hfin_img.symm)).symm

/-- **Deterministic algebraic GRS basis recovery**: if `cB` is a Frobenius-ordered basis related to
`cA` by `H_B = P * H_A`, `3 ≤ m = Module.finrank F E`, and `B₁, B₂` have aligned adjacent two-block
support at `l` under `P` with `finrank E (rowKernel B₁ ⊓ rowKernel B₂) = 2 * m - 4`, then
`(V ⊔ V^{(q)} S)ᗮ H_B = frobeniusImage F l.1 (grsCode x y 2)`. -/
theorem grsCode_recovery_of_aligned_pair (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] {m : ℕ}
    (hm : m = Module.finrank F E) (h3m : 3 ≤ m) {x : ι → E} {y : ι → Eˣ}
    (hA_li : LinearIndependent E (canonicalBasisWord F m 2 x y))
    {cB : Fin (m * 2) → ι → E} (hcB : IsFrobeniusOrderedBasis F cB)
    {P : Matrix.GeneralLinearGroup (Fin (m * 2)) E}
    (hP : basisMatrix cB = P.1 * basisMatrix (canonicalBasisWord F m 2 x y))
    {B₁ B₂ : Matrix (Fin (m * 2)) (Fin (m * 2)) E} {l : Fin m}
    (hB₁ : IsAdjacentTwoBlockAt l (P.1ᵀ * B₁ * P.1))
    (hB₂ : IsAdjacentTwoBlockAt l (P.1ᵀ * B₂ * P.1))
    (hdim : Module.finrank E ↥(rowKernel B₁ ⊓ rowKernel B₂) = 2 * m - 4) :
    let V := rowKernel B₁ ⊓ rowKernel B₂
    rowImage
        (V ⊔ rowImage (LinearCode.frobeniusImage F 1 V) (rightCyclicShift E m 2)).euclideanDual
        (basisMatrix cB) =
      LinearCode.frobeniusImage F l.1 (grsCode x y 2) := by
  intro V; let S := rightCyclicShift E m 2
  have hPTPiT : P.1ᵀ * (P⁻¹).1ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  have hPiTPT : (P⁻¹).1ᵀ * P.1ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have hV_img : rowImage V (P⁻¹).1ᵀ =
      blockCoordSubspace E m 2 {j : Fin m | j ≠ cyclicPrev m l ∧ j ≠ l} :=
    rowImage_inf_rowKernel_eq_blockCoordSubspace (by omega) hB₁ hB₂ hdim
  have hcomm := frobenius_comm_rightCyclicShift_of_basisMatrix F hm hA_li hcB hP
  have hcommT : Sᵀ * P.1ᵀ.map (fun z ↦ z ^ Fintype.card F) = P.1ᵀ * Sᵀ := by
    have h := congrArg Matrix.transpose hcomm; rwa [Matrix.transpose_mul, Matrix.transpose_mul] at h
  have hSPiT : S * (P⁻¹).1ᵀ = (P⁻¹).1ᵀ.map (fun z ↦ z ^ Fintype.card F) * S := by
    have hinv_map : P.1ᵀ.map (fun z ↦ z ^ Fintype.card F) *
        (P⁻¹).1ᵀ.map (fun z ↦ z ^ Fintype.card F) = 1 := by
      rw [← map_frobenius_mul F P.1ᵀ, hPTPiT, map_frobenius_one F]
    calc S * (P⁻¹).1ᵀ
        = S * ((P⁻¹).1ᵀ * (P.1ᵀ * Sᵀ) * (P⁻¹).1ᵀ.map (fun z ↦ z ^ Fintype.card F)) * S := by
          rw [← hcommT]
          simp only [Matrix.mul_assoc, hinv_map, Matrix.mul_one, S, transpose_mul_rightCyclicShift]
      _ = (P⁻¹).1ᵀ.map (fun z ↦ z ^ Fintype.card F) * S := by
          rw [← Matrix.mul_assoc (P⁻¹).1ᵀ P.1ᵀ, hPiTPT, Matrix.one_mul]
          simp only [← Matrix.mul_assoc, S, rightCyclicShift_mul_transpose, Matrix.one_mul]
  have hVq_img : rowImage (rowImage (LinearCode.frobeniusImage F 1 V) S) (P⁻¹).1ᵀ =
      blockCoordSubspace E m 2 {j : Fin m | j ≠ l ∧ j ≠ cyclicNext m l} := by
    rw [rowImage_mul, hSPiT, ← rowImage_mul]
    have hfrob_comm : rowImage (LinearCode.frobeniusImage F 1 V)
        ((P⁻¹).1ᵀ.map (fun z ↦ z ^ Fintype.card F)) =
        LinearCode.frobeniusImage F 1 (rowImage V (P⁻¹).1ᵀ) := by
      ext w; rw [mem_rowImage_iff, LinearCode.mem_frobeniusImage_iff]
      refine ⟨fun ⟨u, hu, hw⟩ ↦ ?_, fun ⟨u, hu, hw⟩ ↦ ?_⟩
      · rcases (LinearCode.mem_frobeniusImage_iff F).1 hu with ⟨v, hv, rfl⟩
        exact ⟨v ᵥ* (P⁻¹).1ᵀ, mem_rowImage_iff.2 ⟨v, hv, rfl⟩,
          (frobeniusWordMap_vecMul F v _).trans hw⟩
      · rcases mem_rowImage_iff.1 hu with ⟨v, hv, rfl⟩
        exact ⟨LinearCode.frobeniusWordMap (Fintype.card F ^ 1) E _ v,
          (LinearCode.mem_frobeniusImage_iff F).2 ⟨v, hv, rfl⟩,
          (frobeniusWordMap_vecMul F v _).symm.trans hw⟩
    rw [hfrob_comm, hV_img]; ext d; rw [mem_rowImage_iff, mem_blockCoordSubspace]; constructor
    · rintro ⟨z, hz, rfl⟩ j hj a
      rcases (LinearCode.mem_frobeniusImage_iff F).1 hz with ⟨u, hu, rfl⟩
      dsimp only [S]; rw [vecMul_rightCyclicShift_apply]
      have hj' : ¬ (cyclicPrev m j ≠ cyclicPrev m l ∧ cyclicPrev m j ≠ l) := fun hc ↦
        hj ⟨fun hjl ↦ hc.1 (congrArg (cyclicPrev m) hjl),
          fun hjn ↦ hc.2 (by rw [hjn, cyclicPrev_cyclicNext])⟩
      simp only [LinearCode.frobeniusWordMap_apply, pow_one, hu (cyclicPrev m j) hj' a,
        ← frobHom_apply F, map_zero]
    · intro hd
      obtain ⟨u, hu⟩ := LinearCode.surjective_frobeniusWordMap F 1 E (Fin (m * 2)) (d ᵥ* Sᵀ)
      refine ⟨d ᵥ* Sᵀ, (LinearCode.mem_frobeniusImage_iff F).2 ⟨u, fun j hj a ↦ ?_, hu⟩, ?_⟩
      · have hST : (d ᵥ* Sᵀ) (blockRowIndex j a) = d (blockRowIndex (cyclicNext m j) a) := by
          have h1 := vecMul_rightCyclicShift (d ᵥ* Sᵀ) j a; dsimp only [S] at h1 ⊢
          rw [Matrix.vecMul_vecMul, transpose_mul_rightCyclicShift, Matrix.vecMul_one] at h1
          exact h1.symm
        have hjn : ¬ (cyclicNext m j ≠ l ∧ cyclicNext m j ≠ cyclicNext m l) := fun hc ↦
          hj ⟨fun hjp ↦ hc.1 (by rw [hjp, cyclicNext_cyclicPrev]),
            fun hjl ↦ hc.2 (congrArg (cyclicNext m) hjl)⟩
        have hu_pow := congrFun hu (blockRowIndex j a)
        simp only [LinearCode.frobeniusWordMap_apply, pow_one, ← frobHom_apply F, hST,
          hd _ hjn a] at hu_pow
        exact (frobHom F E).injective (hu_pow.trans (frobHom F E).map_zero.symm)
      · dsimp only [S]; rw [Matrix.vecMul_vecMul, transpose_mul_rightCyclicShift, Matrix.vecMul_one]
  let W := V ⊔ rowImage (LinearCode.frobeniusImage F 1 V) S
  have hW_img : rowImage W (P⁻¹).1ᵀ = blockCoordSubspace E m 2 {j : Fin m | j ≠ l} := by
    rw [rowImage_sup, hV_img, hVq_img, blockCoordSubspace_sup]
    congr 1; ext j; simp only [Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ h.elim And.right And.left, fun hjl ↦ ?_⟩
    by_cases hjp : j = cyclicPrev m l
    · exact Or.inr ⟨hjl, hjp ▸ cyclicPrev_ne_cyclicNext_of_three_le h3m l⟩
    · exact Or.inl ⟨hjp, hjl⟩
  have hdot_adj : ∀ (a b : Fin (m * 2) → E) (M : Matrix (Fin (m * 2)) (Fin (m * 2)) E),
      (a ᵥ* Mᵀ) ⬝ᵥ b = a ⬝ᵥ (b ᵥ* M) := fun a b M ↦ by
    simp only [dotProduct, Matrix.vecMul, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hW_dual : rowImage W.euclideanDual P.1 = (rowImage W (P⁻¹).1ᵀ).euclideanDual := by
    ext z; rw [mem_rowImage_iff, Submodule.mem_euclideanDual]; constructor
    · rintro ⟨w, hw, rfl⟩ x hx; rcases mem_rowImage_iff.1 hx with ⟨v, hv, rfl⟩
      rw [← hdot_adj, Matrix.vecMul_vecMul, hPiTPT, Matrix.vecMul_one]
      exact Submodule.mem_euclideanDual.1 hw v hv
    · intro hz
      refine ⟨z ᵥ* (P⁻¹).1, Submodule.mem_euclideanDual.2 fun v hv ↦ ?_,
        by rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]⟩
      have hvP : (v ᵥ* (P⁻¹).1ᵀ) ᵥ* P.1ᵀ = v := by
        rw [Matrix.vecMul_vecMul, hPiTPT, Matrix.vecMul_one]
      rw [← hvP, hdot_adj, Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
      exact hz (v ᵥ* (P⁻¹).1ᵀ) (mem_rowImage_iff.2 ⟨v, hv, rfl⟩)
  rw [hP, ← rowImage_mul, hW_dual, hW_img, euclideanDual_blockCoordSubspace,
    show ({j : Fin m | j ≠ l} : Set (Fin m))ᶜ = {l} by ext j; simp,
    rowImage_blockCoordSubspace_canonicalBasis]; simp

/-- Binary positive-dimension specialization of `grsCode_recovery_of_aligned_pair`, deducing
`3 ≤ m` automatically from `Fintype.card F = 2`, `Function.Injective x`, and
`2 * m < Fintype.card ι`. -/
theorem grsCode_recovery_of_aligned_pair_binary (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    {m : ℕ} (hm : m = Module.finrank F E) {x : ι → E} (hx : Function.Injective x)
    (hn : 2 * m < Fintype.card ι) {y : ι → Eˣ}
    (hA_li : LinearIndependent E (canonicalBasisWord F m 2 x y))
    {cB : Fin (m * 2) → ι → E} (hcB : IsFrobeniusOrderedBasis F cB)
    {P : Matrix.GeneralLinearGroup (Fin (m * 2)) E}
    (hP : basisMatrix cB = P.1 * basisMatrix (canonicalBasisWord F m 2 x y))
    {B₁ B₂ : Matrix (Fin (m * 2)) (Fin (m * 2)) E} {l : Fin m}
    (hB₁ : IsAdjacentTwoBlockAt l (P.1ᵀ * B₁ * P.1))
    (hB₂ : IsAdjacentTwoBlockAt l (P.1ᵀ * B₂ * P.1))
    (hdim : Module.finrank E ↥(rowKernel B₁ ⊓ rowKernel B₂) = 2 * m - 4) :
    let V := rowKernel B₁ ⊓ rowKernel B₂
    rowImage
        (V ⊔ rowImage (LinearCode.frobeniusImage F 1 V) (rightCyclicShift E m 2)).euclideanDual
        (basisMatrix cB) = LinearCode.frobeniusImage F l.1 (grsCode x y 2) :=
  grsCode_recovery_of_aligned_pair F hm
    (hm ▸ three_le_finrank_of_binary_deg_two_pos_dim F hF hx (hm ▸ hn))
    hA_li hcB hP hB₁ hB₂ hdim

private theorem ncard_mem_coe_finset_and {α : Type*} (T : Finset α)
    (Q : α → Prop) [DecidablePred Q] :
    ({z : α | z ∈ (T : Set α) ∧ Q z}.ncard : ℝ) = ((T.filter Q).card : ℝ) := by
  congr 1; rw [show {z : α | z ∈ (T : Set α) ∧ Q z} = ((T.filter Q : Finset α) : Set α) by
    ext; simp, Set.ncard_coe_finset]

/-- **Uniform block counts under Frobenius-shift stability**: in any finite candidate pool `S`
closed under `B ↦ Sᵀ * B^{(q)} * S`, all `m` cyclic adjacent two-block fibers have equal
cardinality. -/
theorem card_adjacentTwoBlockAt_eq_of_frobenius_stable (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] {m r : ℕ}
    (hm : m = Module.finrank F E) {x : ι → E} {y : ι → Eˣ}
    (hA_li : LinearIndependent E (canonicalBasisWord F m r x y))
    {cB : Fin (m * r) → ι → E} (hcB : IsFrobeniusOrderedBasis F cB)
    {P : Matrix.GeneralLinearGroup (Fin (m * r)) E}
    (hP : basisMatrix cB = P.1 * basisMatrix (canonicalBasisWord F m r x y))
    {S : Finset (Matrix (Fin (m * r)) (Fin (m * r)) E)}
    (hS_stable : ∀ B ∈ S, (rightCyclicShift E m r)ᵀ * B.map (fun z ↦ z ^ Fintype.card F) *
      rightCyclicShift E m r ∈ S)
    (l₁ l₂ : Fin m) :
    {B ∈ (S : Set _) | IsAdjacentTwoBlockAt l₁ (P.1ᵀ * B * P.1)}.ncard =
      {B ∈ (S : Set _) | IsAdjacentTwoBlockAt l₂ (P.1ᵀ * B * P.1)}.ncard := by
  classical
  let Sh := rightCyclicShift E m r
  let T (B : Matrix (Fin (m * r)) (Fin (m * r)) E) :=
    Shᵀ * B.map (fun z ↦ z ^ Fintype.card F) * Sh
  have hT_inj : Function.Injective T := fun A B hAB ↦ by
    have hinv : ∀ M, Sh * T M * Shᵀ = M.map (fun z ↦ z ^ Fintype.card F) := fun M ↦ by
      simp only [T, Sh, ← Matrix.mul_assoc, rightCyclicShift_mul_transpose, Matrix.one_mul]
      rw [Matrix.mul_assoc, rightCyclicShift_mul_transpose, Matrix.mul_one]
    have hmap : A.map (fun z ↦ z ^ Fintype.card F) = B.map (fun z ↦ z ^ Fintype.card F) := by
      rw [← hinv A, hAB, hinv B]
    ext i j; have hij := congrFun (congrFun hmap i) j
    simp only [Matrix.map_apply, ← frobHom_apply F] at hij; exact (frobHom F E).injective hij
  let c : Fin m → ℕ := fun l ↦ (S.filter fun B ↦ IsAdjacentTwoBlockAt l (P.1ᵀ * B * P.1)).card
  have hc_step : ∀ l : Fin m, c l ≤ c (cyclicNext m l) := fun l ↦
    Finset.card_le_card_of_injOn T (fun B hB ↦ Finset.mem_filter.2 ⟨hS_stable B
      (Finset.mem_filter.1 hB).1, isAdjacentTwoBlockAt_frobenius_shift F hm hA_li hcB hP
      (Finset.mem_filter.1 hB).2⟩) (fun _ _ _ _ h ↦ hT_inj h)
  have hc_iter : ∀ (u : Fin m) (k : ℕ), c u ≤ c ((cyclicNext m)^[k] u) := fun u k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hc_step _)
  have hreach : ∀ u v : Fin m, c u ≤ c v := fun u v ↦
    let ⟨t, ht⟩ := exists_iterate_cyclicNext_eq u v; ht ▸ hc_iter u t.1
  exact Nat.cast_injective (R := ℝ) (by
    rw [ncard_mem_coe_finset_and, ncard_mem_coe_finset_and]
    exact congrArg Nat.cast (le_antisymm (hreach l₁ l₂) (hreach l₂ l₁)))

/-- **Finite-pool iteration success lower bound**: for any nonempty finite candidate pool `S` in
which at least `(1 - ε₁) |S|` (`ε₁ ≤ 1`) matrices satisfy `IsAdjacentTwoBlock (Pᵀ * B * P)` and,
within each block `l : Fin m`, at least `(1 - ε₂)` fraction of aligned pairs intersect in a
`(2 * m - 4)`-dimensional kernel, at least `(1 / m) * (1 - ε₁)^2 * (1 - ε₂)` fraction of pairs in
`S ×ˢ S` recover one of the `m` Frobenius GRS codes `frobeniusImage F l.1 (grsCode x y 2)`. -/
theorem alg1_iteration_success_card_ge (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] {m : ℕ}
    (hm : m = Module.finrank F E) (h3m : 3 ≤ m) {x : ι → E} {y : ι → Eˣ}
    (hA_li : LinearIndependent E (canonicalBasisWord F m 2 x y))
    {cB : Fin (m * 2) → ι → E} (hcB : IsFrobeniusOrderedBasis F cB)
    {P : Matrix.GeneralLinearGroup (Fin (m * 2)) E}
    (hP : basisMatrix cB = P.1 * basisMatrix (canonicalBasisWord F m 2 x y))
    {S : Finset (Matrix (Fin (m * 2)) (Fin (m * 2)) E)} (hS : S.Nonempty)
    {ε₁ ε₂ : ℝ} (hε₁ : ε₁ ≤ 1)
    (hadj : (1 - ε₁) * (S.card : ℝ) ≤
      ({B ∈ (S : Set _) | IsAdjacentTwoBlock (P.1ᵀ * B * P.1)}.ncard : ℝ))
    (halign : ∀ (l : Fin m) B₁, B₁ ∈ S → IsAdjacentTwoBlockAt l (P.1ᵀ * B₁ * P.1) →
      (1 - ε₂) * ({B ∈ (S : Set _) | IsAdjacentTwoBlockAt l (P.1ᵀ * B * P.1)}.ncard : ℝ) ≤
        ({B₂ ∈ (S : Set _) | IsAdjacentTwoBlockAt l (P.1ᵀ * B₂ * P.1) ∧
          Module.finrank E ↥(rowKernel B₁ ⊓ rowKernel B₂) = 2 * m - 4}.ncard : ℝ)) :
    (1 / (m : ℝ)) * (1 - ε₁) ^ 2 * (1 - ε₂) ≤
      (({p : Matrix (Fin (m * 2)) (Fin (m * 2)) E × Matrix (Fin (m * 2)) (Fin (m * 2)) E |
          p ∈ ((S ×ˢ S : Finset _) : Set _) ∧
            let V := rowKernel p.1 ⊓ rowKernel p.2
            rowImage (V ⊔ rowImage (LinearCode.frobeniusImage F 1 V)
                (rightCyclicShift E m 2)).euclideanDual (basisMatrix cB) ∈
              Set.range (fun l : Fin m ↦ LinearCode.frobeniusImage F l.1 (grsCode x y 2))}.ncard :
          ℝ) / ((S ×ˢ S).card : ℝ)) := by
  classical
  let S_l (l : Fin m) := S.filter fun B ↦ IsAdjacentTwoBlockAt l (P.1ᵀ * B * P.1)
  let c (l : Fin m) : ℝ := ((S_l l).card : ℝ)
  have hsum_c : (1 - ε₁) * (S.card : ℝ) ≤ ∑ l : Fin m, c l := by
    refine hadj.trans ?_
    rw [ncard_mem_coe_finset_and S (fun B ↦ IsAdjacentTwoBlock (P.1ᵀ * B * P.1)),
      show S.filter (fun B ↦ IsAdjacentTwoBlock (P.1ᵀ * B * P.1)) = Finset.univ.biUnion S_l by
        ext B; simp [S_l, IsAdjacentTwoBlock]]
    exact (Nat.cast_le.2 Finset.card_biUnion_le).trans_eq (Nat.cast_sum _ _)
  have hcs : ((1 - ε₁) * (S.card : ℝ)) ^ 2 ≤ (m : ℝ) * ∑ l : Fin m, c l ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hsum_c 2
    have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hcauchy; linarith
  let dimOK (A₁ A₂ : Matrix (Fin (m * 2)) (Fin (m * 2)) E) : Prop :=
    Module.finrank E ↥(rowKernel A₁ ⊓ rowKernel A₂) = 2 * m - 4
  let G_l (l : Fin m) := (S_l l ×ˢ S_l l).filter fun p ↦ dimOK p.1 p.2
  have hG_card : ∀ l : Fin m, (1 - ε₂) * c l ^ 2 ≤ ((G_l l).card : ℝ) := fun l ↦ by
    rw [show (G_l l).card = ∑ B₁ ∈ S_l l, ((S_l l).filter (dimOK B₁)).card by
      simp only [G_l, Finset.card_filter, Finset.sum_product], Nat.cast_sum]
    calc (1 - ε₂) * c l ^ 2 = ∑ _B₁ ∈ S_l l, (1 - ε₂) * c l := by
          simp only [Finset.sum_const, nsmul_eq_mul, c]; ring
      _ ≤ ∑ B₁ ∈ S_l l, (((S_l l).filter (dimOK B₁)).card : ℝ) :=
          Finset.sum_le_sum fun B₁ hB₁ ↦ by
            rcases Finset.mem_filter.1 hB₁ with ⟨hB₁S, hB₁l⟩
            have h := halign l B₁ hB₁S hB₁l
            rw [ncard_mem_coe_finset_and, ncard_mem_coe_finset_and] at h
            exact (show S.filter (fun B₂ ↦ IsAdjacentTwoBlockAt l (P.1ᵀ * B₂ * P.1) ∧
                dimOK B₁ B₂) = (S_l l).filter (dimOK B₁) by
              ext B₂; simp [S_l, dimOK, and_assoc]) ▸ h
  have hG_disj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint G_l := by
    intro l₁ _ l₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨B₁, B₂⟩ hp₁ hp₂
    rcases Finset.mem_filter.1 hp₁ with ⟨hprod₁, hdim⟩
    rcases Finset.mem_product.1 hprod₁ with ⟨h1l₁, h2l₁⟩
    rcases Finset.mem_filter.1 hp₂ with ⟨hprod₂, _⟩
    rcases Finset.mem_product.1 hprod₂ with ⟨h1l₂, h2l₂⟩
    have hblk_eq := (rowImage_inf_rowKernel_eq_blockCoordSubspace (by omega)
      (Finset.mem_filter.1 h1l₁).2 (Finset.mem_filter.1 h2l₁).2 hdim).symm.trans
      (rowImage_inf_rowKernel_eq_blockCoordSubspace (by omega)
        (Finset.mem_filter.1 h1l₂).2 (Finset.mem_filter.1 h2l₂).2 hdim)
    have hnot_mem : ∀ u w : Fin m,
        blockCoordSubspace E m 2 {j : Fin m | j ≠ cyclicPrev m u ∧ j ≠ u} =
          blockCoordSubspace E m 2 {j : Fin m | j ≠ cyclicPrev m w ∧ j ≠ w} →
        u = cyclicPrev m w ∨ u = w := fun u w heq_sub ↦ by
      by_contra hnot; push Not at hnot
      have he_mem : (Pi.single (blockRowIndex u ⟨0, by decide⟩) 1 : Fin (m * 2) → E) ∈
          blockCoordSubspace E m 2 {j : Fin m | j ≠ cyclicPrev m w ∧ j ≠ w} :=
        fun v hv a ↦ Pi.single_eq_of_ne (by
          intro h; rcases blockRowIndex_injective h with ⟨rfl, -⟩; exact hv hnot) 1
      rw [← heq_sub] at he_mem; simpa using he_mem u (fun hc ↦ hc.2 rfl) ⟨0, by decide⟩
    exact cyclicPrev_ne_cyclicNext_of_three_le h3m l₁
      (by rw [← (hnot_mem l₂ l₁ hblk_eq.symm).resolve_right hne.symm,
        (hnot_mem l₁ l₂ hblk_eq).resolve_right hne, cyclicNext_cyclicPrev])
  let goodPred (p : Matrix (Fin (m * 2)) (Fin (m * 2)) E ×
      Matrix (Fin (m * 2)) (Fin (m * 2)) E) : Prop :=
    let V := rowKernel p.1 ⊓ rowKernel p.2
    rowImage (V ⊔ rowImage (LinearCode.frobeniusImage F 1 V) (rightCyclicShift E m 2)).euclideanDual
      (basisMatrix cB) ∈
      Set.range (fun l : Fin m ↦ LinearCode.frobeniusImage F l.1 (grsCode x y 2))
  have hG_sub : Finset.univ.biUnion G_l ⊆ (S ×ˢ S).filter goodPred := fun ⟨B₁, B₂⟩ hp ↦ by
    rcases Finset.mem_biUnion.1 hp with ⟨l, _, hpl⟩
    rcases Finset.mem_filter.1 hpl with ⟨hprod, hdim⟩
    rcases Finset.mem_product.1 hprod with ⟨hB₁, hB₂⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨(Finset.mem_filter.1 hB₁).1,
      (Finset.mem_filter.1 hB₂).1⟩, ⟨l, (grsCode_recovery_of_aligned_pair F hm h3m hA_li hcB hP
      (Finset.mem_filter.1 hB₁).2 (Finset.mem_filter.1 hB₂).2 hdim).symm⟩⟩
  have hgood_ge : (1 - ε₂) * ∑ l : Fin m, c l ^ 2 ≤ (((S ×ˢ S).filter goodPred).card : ℝ) := by
    calc (1 - ε₂) * ∑ l : Fin m, c l ^ 2 = ∑ l : Fin m, (1 - ε₂) * c l ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ l : Fin m, ((G_l l).card : ℝ) := Finset.sum_le_sum fun l _ ↦ hG_card l
      _ = ((∑ l : Fin m, (G_l l).card : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
      _ ≤ (((S ×ˢ S).filter goodPred).card : ℝ) :=
          Nat.cast_le.2 (Finset.card_biUnion hG_disj ▸ Finset.card_le_card hG_sub)
  rw [ncard_mem_coe_finset_and (S ×ˢ S) goodPred, Finset.card_product]
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hS.card_pos
  have hprod_pos : (0 : ℝ) < ((S.card * S.card : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; exact mul_pos hScard_pos hScard_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  by_cases hε₂ : 0 ≤ 1 - ε₂
  · rw [le_div_iff₀ hprod_pos, Nat.cast_mul]
    have h1 := mul_le_mul_of_nonneg_left hcs hε₂
    have h2 := mul_le_mul_of_nonneg_left hgood_ge hm_pos.le
    rw [show (1 / (m : ℝ)) * (1 - ε₁) ^ 2 * (1 - ε₂) * ((S.card : ℝ) * (S.card : ℝ)) =
        ((1 - ε₂) * ((1 - ε₁) * (S.card : ℝ)) ^ 2) / (m : ℝ) by ring, div_le_iff₀ hm_pos]
    linarith
  · exact (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (div_nonneg zero_le_one hm_pos.le) (sq_nonneg _)) (by linarith)).trans
      (div_nonneg (Nat.cast_nonneg _) hprod_pos.le)

/-- **Deterministic Frobenius-shift alignment**: for any two matrices `B₁, B₂` whose `P`-congruent
images have adjacent two-block support, there exists `t : Fin m` and `l : Fin m` such that both
`Pᵀ * B₁ * P` and `Pᵀ * ((Sᵀ)^t * B₂^{(q^t)} * S^t) * P` satisfy `IsAdjacentTwoBlockAt l`. -/
theorem exists_shift_aligned_adjacentTwoBlock (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] {m : ℕ}
    (hm : m = Module.finrank F E) {x : ι → E} {y : ι → Eˣ}
    (hA_li : LinearIndependent E (canonicalBasisWord F m 2 x y))
    {cB : Fin (m * 2) → ι → E} (hcB : IsFrobeniusOrderedBasis F cB)
    {P : Matrix.GeneralLinearGroup (Fin (m * 2)) E}
    (hP : basisMatrix cB = P.1 * basisMatrix (canonicalBasisWord F m 2 x y))
    {B₁ B₂ : Matrix (Fin (m * 2)) (Fin (m * 2)) E}
    (hB₁ : IsAdjacentTwoBlock (P.1ᵀ * B₁ * P.1)) (hB₂ : IsAdjacentTwoBlock (P.1ᵀ * B₂ * P.1)) :
    ∃ t l : Fin m, IsAdjacentTwoBlockAt l (P.1ᵀ * B₁ * P.1) ∧
      IsAdjacentTwoBlockAt l (P.1ᵀ * (((rightCyclicShift E m 2)ᵀ) ^ t.1 *
        B₂.map (fun z ↦ z ^ (Fintype.card F ^ t.1)) * (rightCyclicShift E m 2) ^ t.1) * P.1) ∧
      (B₂ ∈ quadraticRelMatrixCode E cB → ((rightCyclicShift E m 2)ᵀ) ^ t.1 *
        B₂.map (fun z ↦ z ^ (Fintype.card F ^ t.1)) *
        (rightCyclicShift E m 2) ^ t.1 ∈ quadraticRelMatrixCode E cB) := by
  obtain ⟨l₁, hl₁⟩ := hB₁; obtain ⟨l₂, hl₂⟩ := hB₂; let S := rightCyclicShift E m 2
  have hS_pow_map : ∀ (M : Matrix (Fin (m * 2)) (Fin (m * 2)) E),
      M.map (fun z ↦ z ^ Fintype.card F) = M →
      ∀ k : ℕ, (M ^ k).map (fun z ↦ z ^ Fintype.card F) = M ^ k := fun M hM k ↦ by
    induction k with
    | zero => exact map_frobenius_one F
    | succ k ih => rw [pow_succ, map_frobenius_mul F, ih, hM]
  have hS_map : S.map (fun z ↦ z ^ Fintype.card F) = S := by
    ext a b; simp only [S, rightCyclicShift, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp [Fintype.card_ne_zero]
  have hST_map : Sᵀ.map (fun z ↦ z ^ Fintype.card F) = Sᵀ :=
    funext fun a ↦ funext fun b ↦ congrFun (congrFun hS_map b) a
  have hstep_eq : ∀ k : ℕ, Sᵀ * ((Sᵀ ^ k * B₂.map (fun z ↦ z ^ (Fintype.card F ^ k)) *
        S ^ k).map (fun z ↦ z ^ Fintype.card F)) * S =
      Sᵀ ^ (k + 1) * B₂.map (fun z ↦ z ^ (Fintype.card F ^ (k + 1))) * S ^ (k + 1) := fun k ↦ by
    have hB_pow : (B₂.map (fun z ↦ z ^ (Fintype.card F ^ k))).map (fun z ↦ z ^ Fintype.card F) =
        B₂.map (fun z ↦ z ^ (Fintype.card F ^ (k + 1))) := by
      ext a b; simp only [Matrix.map_apply, ← pow_mul, ← pow_succ]
    rw [map_frobenius_mul F, map_frobenius_mul F, hS_pow_map Sᵀ hST_map k,
      hS_pow_map S hS_map k, hB_pow, pow_succ' Sᵀ, pow_succ S]; simp only [Matrix.mul_assoc]
  have hB0 : B₂.map (fun z ↦ z ^ (Fintype.card F ^ 0)) = B₂ := by ext a b; simp
  have hiter_adj : ∀ k : ℕ, IsAdjacentTwoBlockAt ((cyclicNext m)^[k] l₂)
      (P.1ᵀ * (Sᵀ ^ k * B₂.map (fun z ↦ z ^ (Fintype.card F ^ k)) * S ^ k) * P.1) := fun k ↦ by
    induction k with
    | zero => simpa [hB0] using hl₂
    | succ k ih => rw [Function.iterate_succ_apply', ← hstep_eq k]
                   exact isAdjacentTwoBlockAt_frobenius_shift F hm hA_li hcB hP ih
  have hiter_mem : B₂ ∈ quadraticRelMatrixCode E cB → ∀ k : ℕ,
      Sᵀ ^ k * B₂.map (fun z ↦ z ^ (Fintype.card F ^ k)) * S ^ k ∈
        quadraticRelMatrixCode E cB := fun hmem k ↦ by
    induction k with
    | zero => simpa [hB0] using hmem
    | succ k ih =>
      rw [← hstep_eq k]; exact quadraticRelMatrixCode_stable_frobenius_shift F hm hcB ih
  obtain ⟨t, htl⟩ := exists_iterate_cyclicNext_eq l₂ l₁
  exact ⟨t, l₁, hl₁, htl ▸ hiter_adj t.1, fun hmem ↦ hiter_mem hmem t.1⟩

end RecoveryAndAlignment

/-! ### Sidelnikov–Shestakov recovery for $\mathbf{GRS}_2$ and $\mathbb{F}_8$ Goppa witness -/

section SidelnikovShestakovAndWitness

private theorem eval_deg_two_eq {E : Type*} [Field E] {P : E[X]}
    (hP : P ∈ Polynomial.degreeLT E 2) (z : E) : P.eval z = P.coeff 0 + P.coeff 1 * z := by
  rw [Polynomial.mem_degreeLT] at hP; by_cases hP0 : P = 0 <;> [subst hP0; skip]
  · simp
  · rw [Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt hP0).2 hP),
      Finset.sum_range_succ, Finset.sum_range_one]; ring

/-- **Sidelnikov–Shestakov recovery for $\mathbf{GRS}_2$**: given any ordered basis `(g₀, g₁)` of
`grsCode x₀ y₀ 2` (`hx₀ : Function.Injective x₀`) with `g₀` nowhere vanishing, setting
`x' i = g₁ i * (g₀ i)⁻¹` and `y' i = Units.mk0 (g₀ i) (hg₀ i)` produces an injective support `x'`
with `grsCode x' y' 2 = grsCode x₀ y₀ 2` and `alternantCode F 2 x' y' = alternantCode F 2 x₀ y₀`. -/
theorem sidelnikov_shestakov_grs2_alternant_recovery (F : Type*) [Field F]
    {E ι : Type*} [Field E] [Algebra F E] [Fintype ι]
    {x₀ : ι → E} (hx₀ : Function.Injective x₀) (y₀ : ι → Eˣ)
    {g₀ g₁ : ι → E} (hli : LinearIndependent E ![g₀, g₁])
    (hspan : Submodule.span E ({g₀, g₁} : Set (ι → E)) = grsCode x₀ y₀ 2)
    (hg₀ : ∀ i : ι, g₀ i ≠ 0) :
    let x' : ι → E := fun i ↦ g₁ i * (g₀ i)⁻¹
    let y' : ι → Eˣ := fun i ↦ Units.mk0 (g₀ i) (hg₀ i)
    Function.Injective x' ∧ grsCode x' y' 2 = grsCode x₀ y₀ 2 ∧
      alternantCode F 2 x' y' = alternantCode F 2 x₀ y₀ := by
  intro x' y'
  have hgrs : grsCode x' y' 2 = grsCode x₀ y₀ 2 := by
    rw [← hspan]; refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · intro w hw; obtain ⟨P, hP, hPw⟩ := mem_grsCode.1 hw
      rw [show w = P.coeff 0 • g₀ + P.coeff 1 • g₁ from funext fun i ↦ by
        rw [← hPw i, eval_deg_two_eq hP]; simp only [y', x', Units.val_mk0, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        calc g₀ i * (P.coeff 0 + P.coeff 1 * (g₁ i * (g₀ i)⁻¹))
            = P.coeff 0 * g₀ i + P.coeff 1 * (g₁ i * ((g₀ i)⁻¹ * g₀ i)) := by ring
          _ = P.coeff 0 * g₀ i + P.coeff 1 * g₁ i := by rw [inv_mul_cancel₀ (hg₀ i), mul_one]]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · intro w hw; rcases Set.mem_insert_iff.1 hw with rfl | hw1
      · exact mem_grsCode.2 ⟨1, Polynomial.mem_degreeLT.2 (by simp), fun i ↦ by simp [y']⟩
      · rw [Set.mem_singleton_iff.1 hw1]
        refine mem_grsCode.2 ⟨Polynomial.X, Polynomial.mem_degreeLT.2 (by simp), fun i ↦ ?_⟩
        simp only [y', x', Units.val_mk0, Polynomial.eval_X]
        rw [mul_left_comm, mul_inv_cancel₀ (hg₀ i), mul_one]
  have halt : alternantCode F 2 x' y' = alternantCode F 2 x₀ y₀ := by
    rw [alternantCode_def, alternantCode_def, hgrs]
  obtain ⟨P₀, hP₀, hP₀g⟩ := mem_grsCode.1 (hspan ▸ Submodule.subset_span (by simp) : g₀ ∈ _)
  obtain ⟨P₁, hP₁, hP₁g⟩ := mem_grsCode.1 (hspan ▸ Submodule.subset_span (by simp) : g₁ ∈ _)
  let a := P₁.coeff 1; let b := P₁.coeff 0; let c := P₀.coeff 1; let d := P₀.coeff 0
  have hg₀_lin : ∀ i, g₀ i = (y₀ i : E) * (c * x₀ i + d) := fun i ↦ by
    rw [← hP₀g i, eval_deg_two_eq hP₀]; dsimp [c, d]; ring
  have hg₁_lin : ∀ i, g₁ i = (y₀ i : E) * (a * x₀ i + b) := fun i ↦ by
    rw [← hP₁g i, eval_deg_two_eq hP₁]; dsimp [a, b]; ring
  have hden : ∀ i, c * x₀ i + d ≠ 0 := fun i h0 ↦ hg₀ i (by rw [hg₀_lin i, h0, mul_zero])
  have hx'_mob : x' = mobiusSupport a b c d x₀ := funext fun i ↦ by
    simp only [x', mobiusSupport_apply, hg₀_lin i, hg₁_lin i, mul_inv]
    rw [mul_assoc (y₀ i : E), mul_left_comm (a * x₀ i + b), ← mul_assoc (y₀ i : E),
      mul_inv_cancel₀ (Units.ne_zero _), one_mul]
  have hnot_smul : ∀ μ : E, g₁ ≠ μ • g₀ := fun μ hμ ↦ one_ne_zero
    (Fintype.linearIndependent_iff.1 hli ![-μ, 1] (by rw [Fin.sum_univ_two]; simp [hμ, neg_smul]) 1)
  have hg₀_ne0 : g₀ ≠ 0 := fun h0 ↦ one_ne_zero
    (Fintype.linearIndependent_iff.1 hli ![1, 0] (by rw [Fin.sum_univ_two]; simp [h0]) 0)
  have hdet : a * d - b * c ≠ 0 := by
    intro h0; have had : a * d = b * c := sub_eq_zero.1 h0
    by_cases hc0 : c = 0
    · have hd0 : d ≠ 0 := fun hd0 ↦ hg₀_ne0 (by ext i; simp [hg₀_lin i, hc0, hd0])
      have ha0 : a = 0 := (mul_eq_zero.1 (by rw [had, hc0, mul_zero] : a * d = 0)).resolve_right hd0
      refine hnot_smul (b * d⁻¹) (funext fun i ↦ ?_)
      simp only [Pi.smul_apply, smul_eq_mul, hg₀_lin i, hg₁_lin i, ha0, hc0, zero_mul, zero_add]
      rw [mul_left_comm (b * d⁻¹), mul_assoc b d⁻¹ d, inv_mul_cancel₀ hd0, mul_one]
    · refine hnot_smul (a * c⁻¹) (funext fun i ↦ ?_)
      have hb_eq : b = a * c⁻¹ * d := by
        rw [show b = b * c * c⁻¹ by rw [mul_assoc, mul_inv_cancel₀ hc0, mul_one], ← had]; ring
      simp only [Pi.smul_apply, smul_eq_mul, hg₀_lin i, hg₁_lin i, hb_eq]
      calc (y₀ i : E) * (a * x₀ i + a * c⁻¹ * d)
          = (y₀ i : E) * (a * (c⁻¹ * c) * x₀ i + a * c⁻¹ * d) := by
            rw [inv_mul_cancel₀ hc0, mul_one]
        _ = a * c⁻¹ * ((y₀ i : E) * (c * x₀ i + d)) := by ring
  exact ⟨hx'_mob ▸ injective_mobiusSupport hx₀ hdet hden, hgrs, halt⟩

private theorem add_smul_basis_grs2 {E ι : Type*} [Field E] {u₀ u₁ : ι → E}
    (hli : LinearIndependent E ![u₀, u₁]) (α : E) :
    LinearIndependent E ![u₀ + α • u₁, u₁] ∧
      Submodule.span E ({u₀ + α • u₁, u₁} : Set (ι → E)) =
        Submodule.span E ({u₀, u₁} : Set (ι → E)) := by
  refine ⟨?_, le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc k; rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
    have hc' : ∑ j : Fin 2, (![c 0, c 0 * α + c 1] j) • (![u₀, u₁] j) = 0 := by
      rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; rw [← hc, smul_add, add_smul, smul_smul, add_assoc]
    have h0 := Fintype.linearIndependent_iff.1 hli ![c 0, c 0 * α + c 1] hc' 0
    have h1 := Fintype.linearIndependent_iff.1 hli ![c 0, c 0 * α + c 1] hc' 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    fin_cases k <;> [exact h0; (rw [h0, zero_mul, zero_add] at h1; exact h1)]
  · rintro w (rfl | hw1)
    · exact Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [Set.mem_singleton_iff.1 hw1]; exact Submodule.subset_span (by simp)
  · rintro w (hw0 | hw1)
    · have hmem : (u₀ + α • u₁) - α • u₁ ∈ Submodule.span E ({u₀ + α • u₁, u₁} : Set (ι → E)) :=
        Submodule.sub_mem _ (Submodule.subset_span (Set.mem_insert _ _))
          (Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      simpa [hw0] using hmem
    · rw [Set.mem_singleton_iff.1 hw1]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

private theorem exists_add_smul_ne_zero_of_support_card_lt {E ι : Type*} [Field E] [Fintype E]
    {x₀ : ι → E} {y₀ : ι → Eˣ} {u₀ u₁ : ι → E}
    (hspan : Submodule.span E ({u₀, u₁} : Set (ι → E)) = grsCode x₀ y₀ 2)
    (T : Finset ι) (hT_card : T.card < Fintype.card E) (hT_supp : ∀ i : ι, i ∉ T → u₁ i = 0) :
    ∃ α : E, ∀ i : ι, (u₀ + α • u₁) i ≠ 0 := by
  classical
  have hnot_both_zero : ∀ i : ι, u₀ i ≠ 0 ∨ u₁ i ≠ 0 := fun i ↦ by
    by_contra hboth; push Not at hboth
    have hy0_mem : ((fun j ↦ (y₀ j : E)) : ι → E) ∈ Submodule.span E ({u₀, u₁} : Set (ι → E)) :=
      hspan.symm ▸ mem_grsCode.2 ⟨1, Polynomial.mem_degreeLT.2 (by simp), fun j ↦ by simp⟩
    exact Units.ne_zero (y₀ i) (Submodule.span_induction (p := fun w _ ↦ w i = 0)
      (fun w hw ↦ (Set.mem_insert_iff.1 hw).elim (· ▸ hboth.1)
        (fun h ↦ Set.mem_singleton_iff.1 h ▸ hboth.2))
      rfl (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hy0_mem)
  have hdiff : ((Finset.univ : Finset E) \ T.image fun i ↦ -u₀ i * (u₁ i)⁻¹).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact not_le_of_gt (Finset.card_image_le.trans_lt hT_card)
      ((Finset.card_univ (α := E)) ▸ Finset.card_le_card hempty)
  obtain ⟨α, hα⟩ := hdiff; refine ⟨α, fun i h0 ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
  by_cases hu1 : u₁ i = 0
  · rw [hu1, mul_zero, add_zero] at h0; exact (hnot_both_zero i).elim (· h0) (· hu1)
  · have hiT : i ∈ T := by by_contra hi; exact hu1 (hT_supp i hi)
    exact (Finset.mem_sdiff.1 hα).2 (Finset.mem_image.2 ⟨i, hiT, by
      rw [show α = (α * u₁ i) * (u₁ i)⁻¹ by rw [mul_assoc, mul_inv_cancel₀ hu1, mul_one],
        eq_neg_of_add_eq_zero_right h0]⟩)

/-- When `Fintype.card ι < Fintype.card E`, for any basis `(u₀, u₁)` of `grsCode x₀ y₀ 2` there
exists `α : E` such that `u₀ + α • u₁` is nowhere zero and `(u₀ + α • u₁, u₁)` remains an ordered
basis of `grsCode x₀ y₀ 2`. -/
theorem exists_nowhere_zero_add_smul_of_card_lt {E ι : Type*} [Field E] [Fintype E] [Fintype ι]
    {x₀ : ι → E} {y₀ : ι → Eˣ} (hcard : Fintype.card ι < Fintype.card E)
    {u₀ u₁ : ι → E} (hli : LinearIndependent E ![u₀, u₁])
    (hspan : Submodule.span E ({u₀, u₁} : Set (ι → E)) = grsCode x₀ y₀ 2) :
    ∃ α : E, (∀ i : ι, (u₀ + α • u₁) i ≠ 0) ∧ LinearIndependent E ![u₀ + α • u₁, u₁] ∧
      Submodule.span E ({u₀ + α • u₁, u₁} : Set (ι → E)) = grsCode x₀ y₀ 2 := by
  obtain ⟨α, hα⟩ := exists_add_smul_ne_zero_of_support_card_lt hspan Finset.univ
    (by simpa using hcard) (fun i hi ↦ absurd (Finset.mem_univ i) hi)
  obtain ⟨hli', hspan'⟩ := add_smul_basis_grs2 hli α; exact ⟨α, hα, hli', hspan'.trans hspan⟩

/-- Over any finite field `E` with injective support `x₀ : ι → E`, every ordered basis `(u₀, u₁)`
of `grsCode x₀ y₀ 2` yields an ordered basis `(g₀, g₁)` with `g₀` nowhere vanishing. -/
theorem exists_nowhere_zero_basis_grs2 {E ι : Type*} [Field E] [Finite E] [Finite ι]
    {x₀ : ι → E} (hx₀ : Function.Injective x₀) (y₀ : ι → Eˣ)
    {u₀ u₁ : ι → E} (hli : LinearIndependent E ![u₀, u₁])
    (hspan : Submodule.span E ({u₀, u₁} : Set (ι → E)) = grsCode x₀ y₀ 2) :
    ∃ g₀ g₁ : ι → E, (∀ i : ι, g₀ i ≠ 0) ∧ LinearIndependent E ![g₀, g₁] ∧
      Submodule.span E ({g₀, g₁} : Set (ι → E)) = grsCode x₀ y₀ 2 := by
  classical
  let _ : Fintype E := Fintype.ofFinite E; let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hu1 : ∀ i : ι, u₁ i ≠ 0
  · refine ⟨u₁, u₀, hu1, Fintype.linearIndependent_iff.2 fun c hc k ↦ ?_,
      by rw [Set.pair_comm, hspan]⟩
    have hc' : ∑ j : Fin 2, (![c 1, c 0] j) • (![u₀, u₁] j) = 0 := by
      rw [Fin.sum_univ_two] at hc ⊢; simpa [add_comm] using hc
    fin_cases k <;> [exact Fintype.linearIndependent_iff.1 hli ![c 1, c 0] hc' 1;
      exact Fintype.linearIndependent_iff.1 hli ![c 1, c 0] hc' 0]
  · push Not at hu1; obtain ⟨i₀, hi₀⟩ := hu1
    have hle : Fintype.card ι ≤ Fintype.card E := Fintype.card_le_of_injective x₀ hx₀
    have herase_lt : (Finset.univ.erase i₀).card < Fintype.card E := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
      have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩; omega
    obtain ⟨α, hα⟩ := exists_add_smul_ne_zero_of_support_card_lt hspan (Finset.univ.erase i₀)
      herase_lt (fun i hi ↦ (Classical.not_not.1 fun hne ↦
        hi (Finset.mem_erase.2 ⟨hne, Finset.mem_univ i⟩)) ▸ hi₀)
    obtain ⟨hli', hspan'⟩ := add_smul_basis_grs2 hli α
    exact ⟨u₀ + α • u₁, u₁, hα, hli', hspan'.trans hspan⟩

/-- **Degree-`2` Goppa code recovery from any Frobenius GRS summand**: if `Γ` has degree `2` and
`grsCode x' y' 2 = frobeniusImage F j (grsCode x (goppaUnit x Γ hΓ) 2)`, then
`alternantCode F 2 x' y' = goppaCode F x Γ hΓ`. -/
theorem goppaCode_deg2_recovery_of_frobenius_grs2 (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    (j : ℕ) (x : ι → E) {Γ : E[X]} (hdeg : Γ.natDegree = 2) (hΓ : ∀ i, Γ.eval (x i) ≠ 0)
    {x' : ι → E} {y' : ι → Eˣ}
    (hgrs : grsCode x' y' 2 = LinearCode.frobeniusImage F j (grsCode x (goppaUnit x Γ hΓ) 2)) :
    alternantCode F 2 x' y' = goppaCode F x Γ hΓ := by
  rw [LinearCode.frobeniusImage_grsCode] at hgrs
  rw [alternantCode_def, hgrs, ← alternantCode_def, alternantCode_frobenius_invariant,
    goppaCode_def, hdeg]

private theorem gf8_witness_rank_eq_two {E : Type*} [Field E]
    {M : Matrix (Fin (3 * 2)) (Fin (3 * 2)) E}
    (hspan : ∀ k : Fin (3 * 2), M.row k ∈ Submodule.span E ({M.row 0, M.row 1} : Set _))
    (h00 : M 0 0 = 0) (h01 : M 0 1 = 1) (h10 : M 1 0 = 1) (h11 : M 1 1 = 0) : M.rank = 2 := by
  rw [Matrix.rank_eq_finrank_span_row]
  have hsp : Submodule.span E (Set.range M.row) =
      Submodule.span E (Set.range ![M.row 0, M.row 1]) := by
    rw [show Set.range ![M.row 0, M.row 1] = ({M.row 0, M.row 1} : Set _) by ext w; simp [or_comm]]
    exact le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 hspan))
      (Submodule.span_mono fun w hw ↦ hw.elim (· ▸ ⟨0, rfl⟩) (· ▸ ⟨1, rfl⟩))
  have hli : LinearIndependent E ![M.row 0, M.row 1] := Fintype.linearIndependent_iff.2 fun c hc b ↦
    by rw [Fin.sum_univ_two] at hc; fin_cases b <;> [simpa [h01, h11] using congrFun hc 1;
      simpa [h00, h10] using congrFun hc 0]
  rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]

private theorem gf8_witness_adj {E : Type*} [Field E] (hneg : ∀ z : E, -z = z)
    (c₀ : StrictUpperIndex (3 * 2) → E)
    (hc₀ : ∀ q : StrictUpperIndex (3 * 2), ¬ (q.1.1.1 ≤ 3 ∧ q.1.2.1 ≤ 3) → c₀ q = 0) :
    IsAdjacentTwoBlockAt (⟨1, by decide⟩ : Fin 3) (Matrix.ofStrictUpper c₀) := fun u v huv ↦ by
  ext b a
  have hnot_le1 : ¬ (u.1 ≤ 1 ∧ v.1 ≤ 1) := fun hle ↦ by
    rcases huv with ⟨hu0, hu1⟩ | ⟨hv0, hv1⟩ <;> [fin_cases u; fin_cases v] <;> simp_all [cyclicPrev]
  have hidx : ¬ ((blockRowIndex u b).1 ≤ 3 ∧ (blockRowIndex v a).1 ≤ 3) := fun hle ↦ hnot_le1
    (by have := b.2; have := a.2; simp only [val_blockRowIndex] at hle; omega)
  simp only [matrixBlock_apply, Matrix.ofStrictUpper_apply, Matrix.zero_apply]
  split_ifs <;> [exact hc₀ _ hidx; (rw [hneg]; exact hc₀ _ fun h ↦ hidx ⟨h.2, h.1⟩); rfl]

private theorem gf8_witness_row_zero_ge {E : Type*} [Field E] (hneg : ∀ z : E, -z = z)
    (c₀ : StrictUpperIndex 6 → E) (m : ℕ)
    (hc₀ : ∀ q : StrictUpperIndex 6, ¬ (q.1.1.1 ≤ m ∧ q.1.2.1 ≤ m) → c₀ q = 0)
    {k : Fin 6} (hk : m < k.1) : (Matrix.ofStrictUpper c₀).row k = 0 := by
  ext j; simp only [Matrix.row_apply, Pi.zero_apply, Matrix.ofStrictUpper_apply]
  split_ifs <;> [exact hc₀ _ (by simp; omega); (rw [hneg]; exact hc₀ _ (by simp; omega)); rfl]

/-- **Joint non-vacuity witness on the `[8, 2]_2` binary Goppa code over `GF(8)`**: constructs two
explicit rank-`2` matrices `B₁, B₂ ∈ quadraticRelMatrixCode (GaloisField 2 3) cA` (with
`matrixBlock B₂ 1 0 ≠ 0`) satisfying all hypotheses of `grsCode_recovery_of_aligned_pair` jointly
at `l = 1` and recovering `frobeniusImage (ZMod 2) 1 (grsCode id y 2)`. -/
theorem gf8_goppa_deg2_recovery_witness :
    let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
    let Γ : (GaloisField 2 3)[X] := Polynomial.X ^ 2 + Polynomial.X + 1
    let y := goppaUnit (id : GaloisField 2 3 → GaloisField 2 3) Γ gf8_goppaPoly_ne_zero
    let cA := canonicalBasisWord (ZMod 2) 3 2 (id : GaloisField 2 3 → GaloisField 2 3) y
    ∃ B₁ B₂ : Matrix (Fin (3 * 2)) (Fin (3 * 2)) (GaloisField 2 3),
      B₁ ∈ quadraticRelMatrixCode (GaloisField 2 3) cA ∧
      B₂ ∈ quadraticRelMatrixCode (GaloisField 2 3) cA ∧
      B₁.rank = 2 ∧ B₂.rank = 2 ∧ matrixBlock B₂ ⟨1, by decide⟩ ⟨0, by decide⟩ ≠ 0 ∧
      IsAdjacentTwoBlockAt ⟨1, by decide⟩ B₁ ∧ IsAdjacentTwoBlockAt ⟨1, by decide⟩ B₂ ∧
      Module.finrank (GaloisField 2 3) ↥(rowKernel B₁ ⊓ rowKernel B₂) = 2 ∧
      (let V := rowKernel B₁ ⊓ rowKernel B₂
       rowImage (V ⊔ rowImage (LinearCode.frobeniusImage (ZMod 2) 1 V)
            (rightCyclicShift (GaloisField 2 3) 3 2)).euclideanDual (basisMatrix cA) =
        LinearCode.frobeniusImage (ZMod 2) 1
          (grsCode (id : GaloisField 2 3 → GaloisField 2 3) y 2)) := by
  classical
  let E := GaloisField 2 3; let _ : Fintype E := Fintype.ofFinite E
  let Γ : E[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  let y := goppaUnit (id : E → E) Γ gf8_goppaPoly_ne_zero
  let cA := canonicalBasisWord (ZMod 2) 3 2 (id : E → E) y
  have hcardE : Fintype.card E = 8 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 3 (by norm_num))
  have hm : 3 = Module.finrank (ZMod 2) E := (GaloisField.finrank 2 (by norm_num)).symm
  have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
  have hadd_self : ∀ z : E, z + z = 0 := fun z ↦ by rw [← two_mul, h2, zero_mul]
  have hneg_eq : ∀ z : E, -z = z := fun z ↦ (eq_neg_of_add_eq_zero_left (hadd_self z)).symm
  have hdegΓ : Γ.natDegree = 2 := by
    have h1 : (Polynomial.X ^ 2 + Polynomial.X : E[X]).natDegree = 2 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
    rw [show Γ = (Polynomial.X ^ 2 + Polynomial.X) + 1 from rfl,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> [exact h1; (rw [h1]; simp)]
  have hsqΓ : Squarefree Γ := by
    have hderiv : Γ.derivative = 1 := by
      dsimp only [Γ]
      rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
        Polynomial.derivative_X, Polynomial.derivative_one, add_zero]
      simp [h2]
    exact (show Polynomial.Separable Γ by
      rw [Polynomial.Separable, hderiv]; exact isCoprime_one_right).squarefree
  have hA_li : LinearIndependent E cA := by
    rw [linearIndependent_canonicalBasisWord_iff (ZMod 2) hm (id : E → E) y (by simp [hcardE])]
    have hg : Module.finrank (ZMod 2)
        (goppaCode (ZMod 2) (id : E → E) Γ gf8_goppaPoly_ne_zero) = 2 :=
      finrank_binaryGoppa_gf8_witness
    rw [goppaCode_def, hdegΓ] at hg; rwa [hcardE]
  let p01 : StrictUpperIndex (3 * 2) := ⟨(0, 1), by decide⟩
  let p02 : StrictUpperIndex (3 * 2) := ⟨(0, 2), by decide⟩
  let p13 : StrictUpperIndex (3 * 2) := ⟨(1, 3), by decide⟩
  let p23 : StrictUpperIndex (3 * 2) := ⟨(2, 3), by decide⟩
  let c₀₁ : StrictUpperIndex (3 * 2) → E := Pi.single p01 1
  let c₀₂ : StrictUpperIndex (3 * 2) → E :=
    Pi.single p01 1 + Pi.single p02 1 + Pi.single p13 1 + Pi.single p23 1
  let B₁ : Matrix (Fin (3 * 2)) (Fin (3 * 2)) E := Matrix.ofStrictUpper c₀₁
  let B₂ : Matrix (Fin (3 * 2)) (Fin (3 * 2)) E := Matrix.ofStrictUpper c₀₂
  have hbr00 : blockRowIndex (⟨0, by decide⟩ : Fin 3) (⟨0, by decide⟩ : Fin 2) = 0 := by ext; simp
  have hbr01 : blockRowIndex (⟨0, by decide⟩ : Fin 3) (⟨1, by decide⟩ : Fin 2) = 1 := by ext; simp
  have hbr10 : blockRowIndex (⟨1, by decide⟩ : Fin 3) (⟨0, by decide⟩ : Fin 2) = 2 := by ext; simp
  have hbr11 : blockRowIndex (⟨1, by decide⟩ : Fin 3) (⟨1, by decide⟩ : Fin 2) = 3 := by ext; simp
  have hcA_eval : ∀ a : E, cA 0 a = (y a : E) ∧ cA 1 a = a * (y a : E) ∧
      cA 2 a = (y a : E) ^ 2 ∧ cA 3 a = a ^ 2 * (y a : E) ^ 2 := fun a ↦ by
    rw [← hbr00, ← hbr01, ← hbr10, ← hbr11]; simp [cA, ZMod.card, mul_pow]
  have hB₁_mem : B₁ ∈ quadraticRelMatrixCode E cA := by
    refine ofStrictUpper_mem_quadraticRelMatrixCode_of_sum_eq_sq E cA c₀₁
      (goppaDual_pow_mem_span_canonicalBasisWord (ZMod 2) (ZMod.card 2) hm
        (id : E → E) hsqΓ hdegΓ gf8_goppaPoly_ne_zero (by decide : 1 < 2 * 2) 2) ?_
    rw [Finset.sum_eq_single p01] <;> [skip; (intro q _ hq; simp [c₀₁, Pi.single_eq_of_ne hq]);
      (intro hm; exact absurd (Finset.mem_univ _) hm)]
    ext a; obtain ⟨h0, h1, _, _⟩ := hcA_eval a
    simp only [c₀₁, p01, Pi.single_eq_same, one_smul, Pi.mul_apply, h0, h1]
    have hpow8 : (a * (y a : E) ^ 2) ^ 8 = a * (y a : E) ^ 2 := by
      simpa [hcardE] using FiniteField.pow_card (a * (y a : E) ^ 2)
    calc (y a : E) * (a * (y a : E)) = (a * (y a : E) ^ 2) ^ 8 := by rw [hpow8]; ring
      _ = (a ^ 1 * (y a : E) ^ 2) ^ (2 ^ 2) * (a ^ 1 * (y a : E) ^ 2) ^ (2 ^ 2) := by ring
  have hB₂_mem : B₂ ∈ quadraticRelMatrixCode E cA := by
    refine ofStrictUpper_mem_quadraticRelMatrixCode_of_sum_eq_sq E cA c₀₂
      (Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        (goppaDual_pow_mem_span_canonicalBasisWord (ZMod 2) (ZMod.card 2) hm
          (id : E → E) hsqΓ hdegΓ gf8_goppaPoly_ne_zero (by decide : 1 < 2 * 2) 0)) ?_
    have hsingle : ∀ p₀ : StrictUpperIndex (3 * 2), (∑ p : StrictUpperIndex (3 * 2),
        (Pi.single p₀ (1 : E) : StrictUpperIndex (3 * 2) → E) p • (cA p.1.1 * cA p.1.2)) =
        cA p₀.1.1 * cA p₀.1.2 := fun p₀ ↦ by
      rw [Finset.sum_eq_single p₀] <;> [simp; (intro q _ hq; simp [Pi.single_eq_of_ne hq]);
        (intro hm; exact absurd (Finset.mem_univ _) hm)]
    simp only [c₀₂, Pi.add_apply, add_smul, Finset.sum_add_distrib, hsingle, p01, p02, p13, p23]
    ext a; obtain ⟨h0, h1, h2', h3⟩ := hcA_eval a
    have ha_ne : a ^ 2 + a + 1 ≠ 0 := by simpa [Γ] using gf8_goppaPoly_ne_zero a
    have hy_val : (y a : E) = (a ^ 2 + a + 1)⁻¹ := by simp [y, Γ]
    have hfac : 1 + a ^ 3 = (1 + a) * (a ^ 2 + a + 1) := by
      rw [show 1 + a ^ 3 = (1 + a) * (a ^ 2 + a + 1) - ((a ^ 2 + a) + (a ^ 2 + a)) by ring,
        hadd_self, sub_zero]
    have hmid : (y a : E) * (y a : E) ^ 2 + a * (y a : E) * (a ^ 2 * (y a : E) ^ 2) =
        (1 + a) * (y a : E) ^ 2 := by
      rw [show (y a : E) * (y a : E) ^ 2 + a * (y a : E) * (a ^ 2 * (y a : E) ^ 2) =
        (1 + a ^ 3) * (y a : E) ^ 3 by ring, hfac, hy_val,
        show (1 + a) * (a ^ 2 + a + 1) * ((a ^ 2 + a + 1)⁻¹) ^ 3 =
          (1 + a) * ((a ^ 2 + a + 1)⁻¹) ^ 2 * ((a ^ 2 + a + 1) * (a ^ 2 + a + 1)⁻¹) by ring,
        mul_inv_cancel₀ ha_ne, mul_one]
    simp only [Pi.add_apply, Pi.mul_apply, h0, h1, h2', h3, pow_zero, pow_one]
    calc (y a : E) * (a * (y a : E)) + (y a : E) * (y a : E) ^ 2 +
          a * (y a : E) * (a ^ 2 * (y a : E) ^ 2) + (y a : E) ^ 2 * (a ^ 2 * (y a : E) ^ 2)
        = (y a : E) * (a * (y a : E)) + ((y a : E) * (y a : E) ^ 2 +
            a * (y a : E) * (a ^ 2 * (y a : E) ^ 2)) +
            (y a : E) ^ 2 * (a ^ 2 * (y a : E) ^ 2) := by ring
      _ = (y a : E) ^ 2 + (a * (y a : E) ^ 2) ^ 2 +
            ((a * (y a : E) ^ 2) + (a * (y a : E) ^ 2)) := by rw [hmid]; ring
      _ = ((y a : E) + a * (y a : E) ^ 2) * ((y a : E) + a * (y a : E) ^ 2) -
            ((y a : E) * (a * (y a : E) ^ 2) + (y a : E) * (a * (y a : E) ^ 2)) := by
          rw [hadd_self, add_zero]; ring
      _ = ((y a : E) + a * (y a : E) ^ 2) * ((y a : E) + a * (y a : E) ^ 2) := by
          rw [hadd_self, sub_zero]
  let l1 : Fin 3 := ⟨1, by decide⟩
  have hc₀₁_out : ∀ m : ℕ, 1 ≤ m → ∀ q : StrictUpperIndex 6,
      ¬ (q.1.1.1 ≤ m ∧ q.1.2.1 ≤ m) → c₀₁ q = 0 := fun m hm q hq ↦
    Pi.single_eq_of_ne (fun h ↦ hq ⟨by simp [h, p01, le_trans (by decide : 0 ≤ 1) hm],
      by simp [h, p01, hm]⟩) _
  have hc₀₂_out : ∀ q : StrictUpperIndex (3 * 2), ¬ (q.1.1.1 ≤ 3 ∧ q.1.2.1 ≤ 3) → c₀₂ q = 0 :=
    fun q hq ↦ by
      have hne : ∀ r : StrictUpperIndex (3 * 2), r.1.1.1 ≤ 3 → r.1.2.1 ≤ 3 → q ≠ r :=
        fun r hr1 hr2 hqr ↦ hq (hqr ▸ ⟨hr1, hr2⟩)
      simp only [c₀₂, Pi.add_apply, Pi.single_eq_of_ne (hne p01 (by decide) (by decide)),
        Pi.single_eq_of_ne (hne p02 (by decide) (by decide)),
        Pi.single_eq_of_ne (hne p13 (by decide) (by decide)),
        Pi.single_eq_of_ne (hne p23 (by decide) (by decide)), add_zero]
  have hB₁_adj : IsAdjacentTwoBlockAt l1 B₁ := gf8_witness_adj hneg_eq c₀₁ (hc₀₁_out 3 (by decide))
  have hB₂_adj : IsAdjacentTwoBlockAt l1 B₂ := gf8_witness_adj hneg_eq c₀₂ hc₀₂_out
  have hB₂_off : matrixBlock B₂ l1 ⟨0, by decide⟩ ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrFun h0 ⟨0, by decide⟩) ⟨0, by decide⟩
    rw [matrixBlock_apply, Matrix.zero_apply, hbr10, hbr00] at hval
    exact one_ne_zero ((by simp [B₂, Matrix.ofStrictUpper_apply, hneg_eq, c₀₂, p01, p02, p13, p23] :
      B₂ 2 0 = 1).symm.trans hval)
  have hB₁_rank : B₁.rank = 2 := by
    have hz : ∀ {k : Fin 6}, 1 < k.1 →
        B₁.row k ∈ Submodule.span E ({B₁.row 0, B₁.row 1} : Set _) := fun hk ↦
      (gf8_witness_row_zero_ge hneg_eq c₀₁ 1 (hc₀₁_out 1 le_rfl) hk).symm ▸ Submodule.zero_mem _
    refine gf8_witness_rank_eq_two (fun k ↦ ?_) ?_ ?_ ?_ ?_
    · fin_cases k <;> [exact Submodule.subset_span (by simp); exact Submodule.subset_span (by simp);
        exact hz (by decide); exact hz (by decide); exact hz (by decide); exact hz (by decide)]
    all_goals simp [B₁, Matrix.ofStrictUpper_apply, hneg_eq, c₀₁, p01]
  have hB₂_rank : B₂.rank = 2 := by
    have hr2 : B₂.row ⟨2, by decide⟩ = B₂.row 1 := by
      ext j; fin_cases j <;> simp [B₂, Matrix.ofStrictUpper_apply, hneg_eq, c₀₂, p01, p02, p13, p23]
    have hr3 : B₂.row ⟨3, by decide⟩ = B₂.row 0 := by
      ext j; fin_cases j <;> simp [B₂, Matrix.ofStrictUpper_apply, hneg_eq, c₀₂, p01, p02, p13, p23]
    have hz : ∀ {k : Fin 6}, 3 < k.1 →
        B₂.row k ∈ Submodule.span E ({B₂.row 0, B₂.row 1} : Set _) := fun hk ↦
      (gf8_witness_row_zero_ge hneg_eq c₀₂ 3 hc₀₂_out hk).symm ▸ Submodule.zero_mem _
    refine gf8_witness_rank_eq_two (fun k ↦ ?_) ?_ ?_ ?_ ?_
    · fin_cases k <;> [exact Submodule.subset_span (by simp); exact Submodule.subset_span (by simp);
        (rw [hr2]; exact Submodule.subset_span (by simp));
        (rw [hr3]; exact Submodule.subset_span (by simp));
        exact hz (by decide); exact hz (by decide)]
    all_goals simp [B₂, Matrix.ofStrictUpper_apply, hneg_eq, c₀₂, p01, p02, p13, p23]
  have hker_eq : rowKernel B₁ ⊓ rowKernel B₂ =
      blockCoordSubspace E 3 2 ({⟨2, by decide⟩} : Finset (Fin 3)) := by
    refine le_antisymm ?_ fun d hd ↦ ?_
    · intro v hv; rcases Submodule.mem_inf.1 hv with ⟨hv1, hv2⟩; rw [mem_rowKernel_iff] at hv1 hv2
      have hrow : ∀ (M : Matrix (Fin (3 * 2)) (Fin (3 * 2)) E),
          v ᵥ* M = 0 → ∀ j, (∑ i : Fin 6, v i * M i j) = 0 := fun M hm j ↦ congrFun hm j
      have hv0 : v 0 = 0 := by simpa [Fin.sum_univ_six, B₁, Matrix.ofStrictUpper_apply,
        hneg_eq, c₀₁, p01] using hrow B₁ hv1 1
      have hv1' : v 1 = 0 := by simpa [Fin.sum_univ_six, B₁, Matrix.ofStrictUpper_apply,
        hneg_eq, c₀₁, p01] using hrow B₁ hv1 0
      have hv2' : v 2 = 0 := by simpa [Fin.sum_univ_six, hv0, hv1', B₂, Matrix.ofStrictUpper_apply,
        hneg_eq, c₀₂, p01, p02, p13, p23] using hrow B₂ hv2 0
      have hv3 : v 3 = 0 := by simpa [Fin.sum_univ_six, hv0, hv1', hv2', B₂,
        Matrix.ofStrictUpper_apply, hneg_eq, c₀₂, p01, p02, p13, p23] using hrow B₂ hv2 1
      intro u hu a; fin_cases u <;> dsimp only at hu ⊢
      · fin_cases a <;> dsimp only <;> [rwa [hbr00]; rwa [hbr01]]
      · fin_cases a <;> dsimp only <;> [rwa [hbr10]; rwa [hbr11]]
      · exact absurd (by simp) hu
    · exact ⟨blockCoordSubspace_le_rowKernel hB₁_adj fun u hu a ↦ hd u (fun h ↦ hu (by
          rcases Finset.mem_singleton.1 (Finset.mem_coe.1 h) with rfl; decide)) a,
        blockCoordSubspace_le_rowKernel hB₂_adj fun u hu a ↦ hd u (fun h ↦ hu (by
          rcases Finset.mem_singleton.1 (Finset.mem_coe.1 h) with rfl; decide)) a⟩
  have hker_dim : Module.finrank E ↥(rowKernel B₁ ⊓ rowKernel B₂) = 2 := by
    rw [hker_eq, finrank_blockCoordSubspace]; simp
  have hP_one : basisMatrix cA =
      (1 : Matrix.GeneralLinearGroup (Fin (3 * 2)) E).1 * basisMatrix cA := by simp
  exact ⟨B₁, B₂, hB₁_mem, hB₂_mem, hB₁_rank, hB₂_rank, hB₂_off, hB₁_adj, hB₂_adj, hker_dim,
    grsCode_recovery_of_aligned_pair (ZMod 2) hm (by decide) hA_li
      (isFrobeniusOrderedBasis_canonicalBasisWord (ZMod 2) 3 2 (id : E → E) y)
      hP_one (by simpa using hB₁_adj) (by simpa using hB₂_adj) hker_dim⟩
end SidelnikovShestakovAndWitness
end Papers.arxiv_2310_20497
