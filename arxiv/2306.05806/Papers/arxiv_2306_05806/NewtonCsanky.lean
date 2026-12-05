module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Size
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# Modular Csanky Formula and Determinant Bounds

This module proves the algebraic backbone of polynomial-space exact determinant evaluation modulo
large primes (`p > N`):

* `csankyLowerMat`: the strictly lower-triangular `(N + 1) × (N + 1)` matrix `L` with entries
  `L_{r, c} = tr(A^{r - c}) / r` for `c < r` over `ZMod p`.
* `det_zmod_eq_csanky`: via Newton's identities (`Matrix.mul_coeff_charpolyRev_eq_neg_sum`),
  `A.det = (-1)^N * ∑_{m=0}^N ((-L)^m)_{N, 0}` in `ZMod p` for every prime `p > N`.
* `abs_det_le_factorial_mul_pow`: elementary factorial magnitude bound `|det A| ≤ N! * B^N` for
  integer matrices with entries bounded by `B`.
-/

public section

namespace Papers.arxiv_2306_05806

open scoped Matrix

/-- The strictly lower-triangular `(N + 1) × (N + 1)` Csanky matrix `L` over `ZMod p`, with
`L_{r, c} = tr(A^{r - c}) * r⁻¹` for `c < r` and `0` otherwise. -/
@[expose] def csankyLowerMat {N p : ℕ} (A : Matrix (Fin N) (Fin N) (ZMod p)) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) (ZMod p) :=
  Matrix.of fun r c =>
    if c.1 < r.1 then (A ^ (r.1 - c.1)).trace * (r.1 : ZMod p)⁻¹ else 0

theorem csankyLowerMat_apply {N p : ℕ} (A : Matrix (Fin N) (Fin N) (ZMod p))
    (r c : Fin (N + 1)) :
    csankyLowerMat A r c =
      if c.1 < r.1 then (A ^ (r.1 - c.1)).trace * (r.1 : ZMod p)⁻¹ else 0 := rfl

/-- Powers of the strictly lower-triangular Csanky matrix vanish on and above the `m`-th
subdiagonal. -/
theorem csankyLowerMat_pow_eq_zero_of_lt {N p : ℕ} (A : Matrix (Fin N) (Fin N) (ZMod p)) :
    ∀ (m : ℕ) (r c : Fin (N + 1)), r.1 < c.1 + m → (csankyLowerMat A ^ m) r c = 0 := by
  intro m
  induction m with
  | zero =>
    intro r c hrc
    have hne : r ≠ c := fun h => by subst h; omega
    simp [Matrix.one_apply_ne hne]
  | succ m ih =>
    intro r c hrc
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hck : c.1 < k.1
    · rw [ih r k (by omega), zero_mul]
    · simp only [csankyLowerMat, Matrix.of_apply, hck, ↓reduceIte, mul_zero]

/-- The `(N + 1)`-th power of `csankyLowerMat A` is zero. -/
theorem csankyLowerMat_pow_succ_eq_zero {N p : ℕ} (A : Matrix (Fin N) (Fin N) (ZMod p)) :
    csankyLowerMat A ^ (N + 1) = 0 := by
  ext r c
  exact csankyLowerMat_pow_eq_zero_of_lt A (N + 1) r c (by omega)

/-- The Neumann series `∑_{m=0}^N (-L)^m` is a left inverse of `1 + L`. -/
theorem sum_neg_csankyLowerMat_mul {N p : ℕ} (A : Matrix (Fin N) (Fin N) (ZMod p)) :
    (∑ m ∈ Finset.range (N + 1), (-csankyLowerMat A) ^ m) * (1 + csankyLowerMat A) = 1 := by
  set L := csankyLowerMat A
  have htel : ∀ n : ℕ, (∑ m ∈ Finset.range n, (-L) ^ m) * (1 + L) = 1 - (-L) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_add, mul_one,
        show (-L) ^ n * L = -((-L) ^ (n + 1)) by rw [pow_succ, mul_neg, neg_neg]]
      abel
  rw [htel (N + 1), neg_pow, csankyLowerMat_pow_succ_eq_zero A, mul_zero, sub_zero]

/-- For prime `p > N`, the vector of reverse characteristic polynomial coefficients satisfies
`(1 + L) *ᵥ v = e₀`. -/
theorem one_add_csankyLowerMat_mulVec_charpolyRev {N p : ℕ} [Fact p.Prime] (hNp : N < p)
    (A : Matrix (Fin N) (Fin N) (ZMod p)) :
    (1 + csankyLowerMat A) *ᵥ (fun k : Fin (N + 1) => (Matrix.charpolyRev A).coeff k.1) =
      Pi.single 0 1 := by
  ext r
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Matrix.mulVec, dotProduct]
  by_cases hr0 : r = 0
  · subst hr0
    have hzero :
        ∀ c : Fin (N + 1), csankyLowerMat A 0 c * (Matrix.charpolyRev A).coeff c.1 = 0 := by
      intro c
      have hnc : ¬ c.1 < (0 : Fin (N + 1)).1 := by simp
      simp only [csankyLowerMat, Matrix.of_apply, hnc, ↓reduceIte, zero_mul]
    rw [Finset.sum_eq_zero fun c _ => hzero c, add_zero, Fin.val_zero,
      Matrix.coeff_charpolyRev_zero, Pi.single_eq_same]
  · have hrpos : 0 < r.1 := Nat.pos_of_ne_zero (fun h => hr0 (Fin.ext h))
    have hr_le : r.1 ≤ N := Nat.le_of_lt_succ r.2
    have hrlt : r.1 < p := lt_of_le_of_lt hr_le hNp
    have hr_ne : (r.1 : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hrpos hrlt
    have hnewton := Matrix.mul_coeff_charpolyRev_eq_neg_sum A r.1
    have hsum :
        ∑ c : Fin (N + 1), csankyLowerMat A r c * (Matrix.charpolyRev A).coeff c.1 =
          (r.1 : ZMod p)⁻¹ *
            ∑ j ∈ Finset.range r.1,
              (Matrix.charpolyRev A).coeff (r.1 - (j + 1)) * (A ^ (j + 1)).trace := by
      rw [Finset.mul_sum]
      have hfilt :
          ∑ c : Fin (N + 1), csankyLowerMat A r c * (Matrix.charpolyRev A).coeff c.1 =
            ∑ c ∈ Finset.univ.filter (fun c : Fin (N + 1) => c.1 < r.1),
              (r.1 : ZMod p)⁻¹ * ((Matrix.charpolyRev A).coeff c.1 * (A ^ (r.1 - c.1)).trace) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin (N + 1) => c.1 < r.1)]
        have hrest :
            ∑ c ∈ Finset.univ.filter (fun c : Fin (N + 1) => ¬ c.1 < r.1),
              csankyLowerMat A r c * (Matrix.charpolyRev A).coeff c.1 = 0 := by
          refine Finset.sum_eq_zero fun c hc => ?_
          have hnc : ¬ c.1 < r.1 := (Finset.mem_filter.mp hc).2
          simp only [csankyLowerMat, Matrix.of_apply, hnc, ↓reduceIte, zero_mul]
        rw [hrest, add_zero]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hcr : c.1 < r.1 := (Finset.mem_filter.mp hc).2
        simp only [csankyLowerMat, Matrix.of_apply, hcr, ↓reduceIte]
        ring
      rw [hfilt]
      refine Finset.sum_bij (fun c hc => r.1 - 1 - c.1) ?_ ?_ ?_ ?_
      · intro c hc
        have hcr : c.1 < r.1 := (Finset.mem_filter.mp hc).2
        exact Finset.mem_range.mpr (by omega)
      · intro c₁ hc₁ c₂ hc₂ heq
        have h1 : c₁.1 < r.1 := (Finset.mem_filter.mp hc₁).2
        have h2 : c₂.1 < r.1 := (Finset.mem_filter.mp hc₂).2
        exact Fin.ext (by omega)
      · intro j hj
        have hjr : j < r.1 := Finset.mem_range.mp hj
        refine ⟨⟨r.1 - 1 - j, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change r.1 - 1 - j < r.1; omega⟩, ?_⟩
        change r.1 - 1 - (r.1 - 1 - j) = j
        omega
      · intro c hc
        have hcr : c.1 < r.1 := (Finset.mem_filter.mp hc).2
        have he1 : r.1 - (r.1 - 1 - c.1 + 1) = c.1 := by omega
        have he2 : r.1 - 1 - c.1 + 1 = r.1 - c.1 := by omega
        rw [he1, he2]
    rw [hsum, ← neg_eq_iff_eq_neg.mpr hnewton, mul_neg, inv_mul_cancel_left₀ hr_ne,
      add_neg_cancel, Pi.single_eq_of_ne hr0]

/-- **Modular Csanky Determinant Identity**: for every prime `p > N` and matrix `A` over `ZMod p`,
`A.det = (-1)^N * ∑_{m=0}^N ((-L)^m)_{N, 0}` where `L = csankyLowerMat A`. -/
theorem det_zmod_eq_csanky {N p : ℕ} [Fact p.Prime] (hNp : N < p)
    (A : Matrix (Fin N) (Fin N) (ZMod p)) :
    A.det = (-1 : ZMod p) ^ N *
      ∑ m ∈ Finset.range (N + 1), ((-csankyLowerMat A) ^ m) (Fin.last N) 0 := by
  let v : Fin (N + 1) → ZMod p := fun k => (Matrix.charpolyRev A).coeff k.1
  let S : Matrix (Fin (N + 1)) (Fin (N + 1)) (ZMod p) :=
    ∑ m ∈ Finset.range (N + 1), (-csankyLowerMat A) ^ m
  have hv : v = S *ᵥ Pi.single 0 1 := by
    calc v = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) (ZMod p)) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (S * (1 + csankyLowerMat A)) *ᵥ v := by rw [sum_neg_csankyLowerMat_mul A]
      _ = S *ᵥ ((1 + csankyLowerMat A) *ᵥ v) := (Matrix.mulVec_mulVec v S _).symm
      _ = S *ᵥ Pi.single 0 1 := by rw [one_add_csankyLowerMat_mulVec_charpolyRev hNp A]
  have hlast := congrArg (fun f => f (Fin.last N)) hv
  have hcard : v (Fin.last N) = (-1 : ZMod p) ^ N * A.det := by
    simpa [v, Fin.val_last, Fintype.card_fin] using Matrix.coeff_charpolyRev_card A
  have hrhs : (S *ᵥ Pi.single 0 1) (Fin.last N) =
      ∑ m ∈ Finset.range (N + 1), ((-csankyLowerMat A) ^ m) (Fin.last N) 0 := by
    simp [S, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.sum_apply]
  rw [hcard, hrhs] at hlast
  have hsq : (-1 : ZMod p) ^ N * (-1 : ZMod p) ^ N = 1 := by
    rw [← mul_pow]; norm_num
  calc A.det = ((-1 : ZMod p) ^ N * (-1 : ZMod p) ^ N) * A.det := by rw [hsq, one_mul]
    _ = (-1 : ZMod p) ^ N * ((-1 : ZMod p) ^ N * A.det) := by ring
    _ = (-1 : ZMod p) ^ N *
        ∑ m ∈ Finset.range (N + 1), ((-csankyLowerMat A) ^ m) (Fin.last N) 0 := by rw [hlast]

/-- Integer determinant cast to `ZMod p` equals the determinant of the reduced matrix. -/
theorem intCast_det_eq_csanky {N p : ℕ} [Fact p.Prime] (hNp : N < p)
    (A : Matrix (Fin N) (Fin N) ℤ) :
    (A.det : ZMod p) = (-1 : ZMod p) ^ N *
      ∑ m ∈ Finset.range (N + 1),
        ((-csankyLowerMat (A.map (Int.castRingHom (ZMod p)))) ^ m) (Fin.last N) 0 := by
  have hmap : (A.det : ZMod p) = (A.map (Int.castRingHom (ZMod p))).det :=
    (RingHom.map_det (Int.castRingHom (ZMod p)) A)
  rw [hmap]
  exact det_zmod_eq_csanky hNp (A.map (Int.castRingHom (ZMod p)))

/-- Elementary factorial magnitude bound on the determinant of an `N × N` integer matrix. -/
theorem abs_det_le_factorial_mul_pow {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) {B : ℤ}
    (hB : 0 ≤ B) (hA : ∀ i j, |A i j| ≤ B) :
    |A.det| ≤ (N.factorial : ℤ) * B ^ N := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ • ∏ i : Fin N, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin N), |Equiv.Perm.sign σ • ∏ i : Fin N, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin N), B ^ N := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hterm : |Equiv.Perm.sign σ • ∏ i : Fin N, A (σ i) i| =
            |∏ i : Fin N, A (σ i) i| := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        have habs_le : ∀ s : Finset (Fin N), |∏ i ∈ s, A (σ i) i| ≤ B ^ s.card := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.prod_cons, Finset.card_cons, pow_succ', abs_mul]
            exact mul_le_mul (hA (σ a) a) ih (abs_nonneg _) hB
        rw [hterm]
        simpa [Finset.card_univ, Fintype.card_fin] using habs_le Finset.univ
    _ = (N.factorial : ℤ) * B ^ N := by
        simp [Fintype.card_perm, Fintype.card_fin]

/-- Power-of-two magnitude bound on the determinant of an `N × N` integer matrix with
`|A_{ij}| ≤ 2^b`. -/
theorem abs_det_le_two_pow {N b : ℕ} (A : Matrix (Fin N) (Fin N) ℤ)
    (hA : ∀ i j, |A i j| ≤ (2 : ℤ) ^ b) :
    |A.det| ≤ (2 : ℤ) ^ (N * (N.size + b)) := by
  have h1 := abs_det_le_factorial_mul_pow A (by positivity) hA
  have hfac : (N.factorial : ℤ) ≤ ((2 ^ N.size : ℕ) : ℤ) ^ N := by
    have hn : N.factorial ≤ N ^ N := Nat.factorial_le_pow N
    have hs : N ≤ 2 ^ N.size := (Nat.lt_size_self N).le
    exact_mod_cast hn.trans (Nat.pow_le_pow_left hs N)
  calc |A.det| ≤ (N.factorial : ℤ) * ((2 : ℤ) ^ b) ^ N := h1
    _ ≤ ((2 ^ N.size : ℕ) : ℤ) ^ N * ((2 : ℤ) ^ b) ^ N :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = (2 : ℤ) ^ (N * (N.size + b)) := by
        push_cast
        rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm N.size N, mul_comm b N, ← mul_add]

end Papers.arxiv_2306_05806
