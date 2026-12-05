module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, "From DK-STP to Non-square
   General Linear Algebras and General Linear Groups", arXiv:2305.19794v1,
   https://arxiv.org/abs/2305.19794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.SemiTensorProduct.Basic
public import PaperLib.LinearAlgebra.SemiTensorProduct.VectorAction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Classical and Dimension-Keeping Semi-Tensor Products

Formalizes Sections 1–2.2 and Appendix-1 notations of Daizhan Cheng, *From DK-STP to Non-square
General Linear Algebras and General Linear Groups*, `arXiv:2305.19794v1`
(`DKSTP-2.tex`, lines 146–443 and 2901–3037), under standard Lean
axioms, reusing `Matrix.allOnesVec`, `Matrix.semiTensor`, `Matrix.semiTensorVec`, and
`Matrix.semiTensorDot` from `PaperLib.LinearAlgebra.SemiTensorProduct.{Basic,VectorAction}`.

## Main declarations

* `lcm_mul_div_eq`, `lcm_div_mul_eq`, `lcm_div_self`, `onesMat`, `avgOnesMat`:
  LCM dimension identities and all-ones/averaging multiplier matrices (`\mathbf{1}_{m\times n}`,
  `J_k = \frac{1}{k}\mathbf{1}_{k\times k}`).
* `mmStp2`, `mvStp2`, `rightMmStp1`, `rightMmStp2`, `rightMvStp1`, `rightMvStp2`, `rightVvStp`:
  second-type left and classical right semi-tensor products and dimension-matching reductions
  (complementing `Matrix.semiTensor`, `Matrix.semiTensorVec`, and `Matrix.semiTensorDot`).
* `WeightFamily`, `IsPositiveWeightFamily`, `onesWeightFamily`, `avgWeightFamily`, `stdNormalCdf`,
  `normalCdfWeightFamily`: weight families, average weights, and standard normal CDF weights.
* `dkStp`, `rightDkStp`, `weightedDkStp`, `weightedRightDkStp`, `dkStpVec`, `rightDkStpVec`,
  `weightedDkStpVec`, `weightedRightDkStpVec`, `weightedVvStp`, `weightedRightVvStp`: all four
  DK-STP variants, vector actions, and entrywise characterizations.

## Source correspondence

* Appendix-1 & Section 1 (`\label{d1.1}`, eqs. `(1.1)`–`(1.301)`): `Matrix.allOnesVec`, `onesMat`,
  `avgOnesMat`, `Matrix.semiTensor`, `mmStp2`, `Matrix.semiTensorVec`, `mvStp2`,
  `Matrix.semiTensorDot`, `rightMmStp1`, `rightMmStp2`, `rightMvStp1`, `rightMvStp2`, `rightVvStp`,
  and reductions.
* Section 2: `dkStp`,
  `dkStpVec`, `rightDkStp`, `rightDkStpVec`, `WeightFamily`, `IsPositiveWeightFamily`,
  `weightedDkStp`, `weightedRightDkStp`, `weightedDkStpVec`, `weightedRightDkStpVec`,
  `avgWeightFamily`, `stdNormalCdf`, `normalCdfWeightFamily`.
* Section 2: `weightedVvStp`,
  `weightedRightVvStp`, `dkStp_apply_eq_semiTensorDot`, `rightDkStp_apply_eq_rightVvStp`,
  `weightedDkStp_apply_eq_weightedVvStp`, `weightedRightDkStp_apply_eq_weightedRightVvStp`.

## Formalization Notes

* In `DKSTP-2.tex` lines 411 and 436 (`\label{r2.302}`(i), (vii),
  eqs. `(2.201)` and `(2.205)`), the column index bound for `C ∈ M_{m×q}` is printed as
  `j = [1, n]` instead of `j ∈ [1, q]`.
-/

public section

namespace Papers.arxiv_2305_19794

open Matrix
open PaperLib.Matrix

/-! ### 1. Arithmetic helpers and multipliers -/

/-- Left-factor inner dimension identity `n * (Nat.lcm n p / n) = p * (Nat.lcm n p / p)`. -/
theorem lcm_mul_div_eq (n p : ℕ) : n * (Nat.lcm n p / n) = p * (Nat.lcm n p / p) :=
  (Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)).trans
    (Nat.mul_div_cancel' (Nat.dvd_lcm_right n p)).symm

/-- Right-factor inner dimension identity `(Nat.lcm n p / n) * n = (Nat.lcm n p / p) * p`. -/
theorem lcm_div_mul_eq (n p : ℕ) : (Nat.lcm n p / n) * n = (Nat.lcm n p / p) * p :=
  (Nat.div_mul_cancel (Nat.dvd_lcm_left n p)).trans
    (Nat.div_mul_cancel (Nat.dvd_lcm_right n p)).symm

/-- Equal-dimension LCM quotient identity `Nat.lcm n n / n = 1` for `n ≠ 0`. -/
theorem lcm_div_self (n : ℕ) [NeZero n] : Nat.lcm n n / n = 1 := by
  rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne n))]

private lemma fin_divNat_eq_cast {m a : ℕ} (ha : a = 1) (hm : m * a = m) (i : Fin (m * a)) :
    i.divNat = Fin.cast hm i := by subst ha; ext; simp [Fin.divNat]
private lemma fin_modNat_eq_cast {m a : ℕ} (hm : a * m = m) (i : Fin (a * m)) :
    i.modNat = Fin.cast hm i := by
  have hi : (i : ℕ) < m := by simpa [hm] using i.isLt
  ext; simp [Fin.modNat, Nat.mod_eq_of_lt hi]

section Multipliers
/-- The length-`k` all-ones vector `\mathbf{1}_k` over `R` (alias of `Matrix.allOnesVec`). -/
abbrev onesVec (k : ℕ) (R : Type*) [One R] : Fin k → R := allOnesVec k R
/-- Entrywise formula for `onesVec`. -/
@[grind =] theorem onesVec_apply (k : ℕ) (R : Type*) [One R] (i : Fin k) :
    onesVec k R i = 1 := allOnesVec_apply k R i
/-- The `m × n` all-ones matrix `\mathbf{1}_{m\times n}` over `R`. -/
def onesMat (m n : ℕ) (R : Type*) [One R] : Matrix (Fin m) (Fin n) R := Matrix.of fun _ _ ↦ 1
/-- Definitional expansion of `onesMat`. -/
theorem onesMat_def (m n : ℕ) (R : Type*) [One R] :
    onesMat m n R = Matrix.of fun _ _ ↦ 1 := by rfl
@[simp, grind =] theorem onesMat_apply (m n : ℕ) (R : Type*) [One R] (i : Fin m) (j : Fin n) :
    onesMat m n R i j = 1 := by rfl
@[simp, grind =] theorem transpose_onesMat (m n : ℕ) (R : Type*) [One R] :
    (onesMat m n R)ᵀ = onesMat n m R := by ext i j; rw [transpose_apply, onesMat_apply]; rfl
/-- Outer-product factorization `\mathbf{1}_m \mathbf{1}_n^T = \mathbf{1}_{m\times n}`. -/
theorem stpColMat_allOnesVec_mul_stpRowMat {R : Type*} [Semiring R] (m n : ℕ) :
    stpColMat (allOnesVec m R) * stpRowMat (allOnesVec n R) = onesMat m n R := by
  ext i j; simp [Matrix.mul_apply]
/-- Product `\mathbf{1}_{m\times k} \mathbf{1}_{k\times n} = k • \mathbf{1}_{m\times n}`. -/
theorem onesMat_mul_onesMat {R : Type*} [Semiring R] (m k n : ℕ) :
    onesMat m k R * onesMat k n R = (k : R) • onesMat m n R := by ext i j; simp [Matrix.mul_apply]
/-- The `k × k` averaging multiplier matrix `J_k = (k : F)⁻¹ • \mathbf{1}_{k\times k}`. -/
def avgOnesMat (k : ℕ) (F : Type*) [DivisionRing F] : Matrix (Fin k) (Fin k) F :=
  (k : F)⁻¹ • onesMat k k F
/-- Definitional expansion of `avgOnesMat`. -/
theorem avgOnesMat_def (k : ℕ) (F : Type*) [DivisionRing F] :
    avgOnesMat k F = (k : F)⁻¹ • onesMat k k F := by rfl
@[simp, grind =] theorem avgOnesMat_apply (k : ℕ) (F : Type*) [DivisionRing F] (i j : Fin k) :
    avgOnesMat k F i j = (k : F)⁻¹ := by simp [avgOnesMat]
@[simp, grind =] theorem transpose_avgOnesMat (k : ℕ) (F : Type*) [DivisionRing F] :
    (avgOnesMat k F)ᵀ = avgOnesMat k F := by ext i j; simp
/-- At dimension `1`, `J_1` equals the `1 × 1` identity matrix. -/
theorem avgOnesMat_one (F : Type*) [DivisionRing F] : avgOnesMat 1 F = 1 := by
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
private lemma avgOnesMat_of_eq_one {k : ℕ} (hk : k = 1) (F : Type*) [DivisionRing F] :
    avgOnesMat k F = 1 := by subst hk; exact avgOnesMat_one F
/-- Idempotence `J_k * J_k = J_k` in characteristic zero for `k ≠ 0`. -/
theorem avgOnesMat_mul_self (k : ℕ) [NeZero k] (F : Type*) [DivisionRing F] [CharZero F] :
    avgOnesMat k F * avgOnesMat k F = avgOnesMat k F := by
  ext i j; simp [Matrix.mul_apply, Nat.cast_ne_zero.mpr (NeZero.ne k)]
end Multipliers

/-! ### 2. Classical left and right semi-tensor products (Section 1) -/

section ClassicalStp
variable {m n p q : ℕ} {R : Type*} [Semiring R] {F : Type*} [DivisionRing F]
section Defs
variable (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) (x : Fin p → R)
variable (AF : Matrix (Fin m) (Fin n) F) (BF : Matrix (Fin p) (Fin q) F) (xF : Fin p → F)
/-- First-type left matrix-matrix STP `(A ⊗ I_{t/n})(B ⊗ I_{t/p})`
(alias of `Matrix.semiTensor`). -/
abbrev mmStp1 : Matrix (Fin (m * (Nat.lcm n p / n))) (Fin (q * (Nat.lcm n p / p))) R :=
  Matrix.semiTensor A B
/-- Compatibility equality `mmStp1 A B = Matrix.semiTensor A B`. -/
theorem mmStp1_eq_semiTensor : mmStp1 A B = Matrix.semiTensor A B := by rfl
/-- Definitional expansion of `mmStp1`. -/
theorem mmStp1_def : mmStp1 A B = kroneckerReindex A (1 : Matrix (Fin (Nat.lcm n p / n)) _ R) *
    (kroneckerReindex B (1 : Matrix (Fin (Nat.lcm n p / p)) _ R)).submatrix
      (Fin.cast (lcm_mul_div_eq n p)) id := Matrix.semiTensor_def A B
/-- First-type left matrix-vector STP `(A ⊗ I_{t/n})(x ⊗ \mathbf{1}_{t/p})`. -/
def mvStp1 : Fin (m * (Nat.lcm n p / n)) → R :=
  kroneckerReindex A (1 : Matrix (Fin (Nat.lcm n p / n)) _ R) *ᵥ
    (vecKronecker x (allOnesVec (Nat.lcm n p / p) R) ∘ Fin.cast (lcm_mul_div_eq n p))
/-- Definitional expansion of `mvStp1`. -/
theorem mvStp1_def : mvStp1 A x = kroneckerReindex A (1 : Matrix (Fin (Nat.lcm n p / n)) _ R) *ᵥ
    (vecKronecker x (allOnesVec (Nat.lcm n p / p) R) ∘ Fin.cast (lcm_mul_div_eq n p)) := by rfl
@[simp, grind =] theorem mvStp1_apply (i : Fin (m * (Nat.lcm n p / n))) :
    mvStp1 A x i = ∑ r : Fin (n * (Nat.lcm n p / n)),
      kroneckerReindex A (1 : Matrix (Fin (Nat.lcm n p / n)) _ R) i r *
        vecKronecker x (allOnesVec (Nat.lcm n p / p) R) (Fin.cast (lcm_mul_div_eq n p) r) := by
  simp [mvStp1, mulVec, dotProduct]
/-- Compatibility equality `mvStp1 A x = Matrix.semiTensorVec A x` over a commutative semiring. -/
theorem mvStp1_eq_semiTensorVec {S : Type*} [CommSemiring S]
    (A' : Matrix (Fin m) (Fin n) S) (x' : Fin p → S) :
    mvStp1 A' x' = Matrix.semiTensorVec A' x' := by
  rw [mvStp1_def, Matrix.semiTensorVec_def]; rfl
/-- Left vector-vector STP `(x ⊗ \mathbf{1}_{t/m})^T (y ⊗ \mathbf{1}_{t/n})`. -/
def vvStp (u : Fin m → R) (v : Fin n → R) : R :=
  vecKronecker u (allOnesVec (Nat.lcm m n / m) R) ⬝ᵥ
    (vecKronecker v (allOnesVec (Nat.lcm m n / n) R) ∘ Fin.cast (lcm_mul_div_eq m n))
/-- Definitional expansion of `vvStp`. -/
theorem vvStp_def (u : Fin m → R) (v : Fin n → R) :
    vvStp u v = vecKronecker u (allOnesVec (Nat.lcm m n / m) R) ⬝ᵥ
      (vecKronecker v (allOnesVec (Nat.lcm m n / n) R) ∘ Fin.cast (lcm_mul_div_eq m n)) := by rfl
/-- Compatibility equality `vvStp u v = Matrix.semiTensorDot u v` over a commutative semiring. -/
theorem vvStp_eq_semiTensorDot {S : Type*} [CommSemiring S] (u : Fin m → S) (v : Fin n → S) :
    vvStp u v = Matrix.semiTensorDot u v := by
  rw [vvStp_def, Matrix.semiTensorDot_def]; rfl
/-- Dimension-matching reduction of `vvStp` to `dotProduct`. -/
theorem vvStp_eq_dotProduct [NeZero m] (u v : Fin m → R) : vvStp u v = u ⬝ᵥ v := by
  have h1 := lcm_div_self m
  rw [vvStp_def, dotProduct, dotProduct,
    ← (finCongr (by rw [h1, mul_one] : m = m * (Nat.lcm m m / m))).sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcast : ∀ (x : Fin m → R),
      vecKronecker x (allOnesVec (Nat.lcm m m / m) R)
        (finCongr (by rw [h1, mul_one] : m = m * (Nat.lcm m m / m)) i) = x i := by
    intro x; simp only [vecKronecker_apply, allOnesVec_apply, mul_one, finProdFinEquiv_symm_apply]
    change x ((Fin.cast (by rw [h1, mul_one]) i).divNat) = x i
    rw [fin_divNat_eq_cast h1 (by rw [h1, mul_one])]; simp
  simpa only [Function.comp_apply, finCongr_apply, Fin.cast_cast] using
    congrArg₂ (· * ·) (hcast u) (hcast v)
/-- Second-type left matrix-matrix STP `(A ⊗ J_{t/n})(B ⊗ J_{t/p})`. -/
def mmStp2 : Matrix (Fin (m * (Nat.lcm n p / n))) (Fin (q * (Nat.lcm n p / p))) F :=
  kroneckerReindex AF (avgOnesMat (Nat.lcm n p / n) F) *
    (kroneckerReindex BF (avgOnesMat (Nat.lcm n p / p) F)).submatrix
      (Fin.cast (lcm_mul_div_eq n p)) id
/-- Definitional expansion of `mmStp2`. -/
theorem mmStp2_def : mmStp2 AF BF = kroneckerReindex AF (avgOnesMat (Nat.lcm n p / n) F) *
    (kroneckerReindex BF (avgOnesMat (Nat.lcm n p / p) F)).submatrix
      (Fin.cast (lcm_mul_div_eq n p)) id := by rfl
@[simp, grind =] theorem mmStp2_apply (i : Fin (m * (Nat.lcm n p / n)))
    (j : Fin (q * (Nat.lcm n p / p))) :
    mmStp2 AF BF i j = ∑ r : Fin (n * (Nat.lcm n p / n)),
      kroneckerReindex AF (avgOnesMat (Nat.lcm n p / n) F) i r *
        kroneckerReindex BF (avgOnesMat (Nat.lcm n p / p) F)
          (Fin.cast (lcm_mul_div_eq n p) r) j := by simp [mmStp2, Matrix.mul_apply]
/-- Second-type left matrix-vector STP `(A ⊗ J_{t/n})(x ⊗ \mathbf{1}_{t/p})`. -/
def mvStp2 : Fin (m * (Nat.lcm n p / n)) → F :=
  kroneckerReindex AF (avgOnesMat (Nat.lcm n p / n) F) *ᵥ
    (vecKronecker xF (allOnesVec (Nat.lcm n p / p) F) ∘ Fin.cast (lcm_mul_div_eq n p))
/-- Definitional expansion of `mvStp2`. -/
theorem mvStp2_def : mvStp2 AF xF = kroneckerReindex AF (avgOnesMat (Nat.lcm n p / n) F) *ᵥ
    (vecKronecker xF (allOnesVec (Nat.lcm n p / p) F) ∘ Fin.cast (lcm_mul_div_eq n p)) := by rfl
@[simp, grind =] theorem mvStp2_apply (i : Fin (m * (Nat.lcm n p / n))) :
    mvStp2 AF xF i = ∑ r : Fin (n * (Nat.lcm n p / n)),
      kroneckerReindex AF (avgOnesMat (Nat.lcm n p / n) F) i r *
        vecKronecker xF (allOnesVec (Nat.lcm n p / p) F) (Fin.cast (lcm_mul_div_eq n p) r) := by
  simp [mvStp2, mulVec, dotProduct]
/-- First-type right matrix-matrix STP `(I_{t/n} ⊗ A)(I_{t/p} ⊗ B)`. -/
def rightMmStp1 : Matrix (Fin ((Nat.lcm n p / n) * m)) (Fin ((Nat.lcm n p / p) * q)) R :=
  kroneckerReindex (1 : Matrix (Fin (Nat.lcm n p / n)) _ R) A *
    (kroneckerReindex (1 : Matrix (Fin (Nat.lcm n p / p)) _ R) B).submatrix
      (Fin.cast (lcm_div_mul_eq n p)) id
/-- Definitional expansion of `rightMmStp1`. -/
theorem rightMmStp1_def :
    rightMmStp1 A B = kroneckerReindex (1 : Matrix (Fin (Nat.lcm n p / n)) _ R) A *
      (kroneckerReindex (1 : Matrix (Fin (Nat.lcm n p / p)) _ R) B).submatrix
        (Fin.cast (lcm_div_mul_eq n p)) id := by rfl
@[simp, grind =] theorem rightMmStp1_apply (i : Fin ((Nat.lcm n p / n) * m))
    (j : Fin ((Nat.lcm n p / p) * q)) :
    rightMmStp1 A B i j = ∑ r : Fin ((Nat.lcm n p / n) * n),
      kroneckerReindex (1 : Matrix (Fin (Nat.lcm n p / n)) _ R) A i r *
        kroneckerReindex (1 : Matrix (Fin (Nat.lcm n p / p)) _ R) B
          (Fin.cast (lcm_div_mul_eq n p) r) j := by simp [rightMmStp1, Matrix.mul_apply]
/-- Second-type right matrix-matrix STP `(J_{t/n} ⊗ A)(J_{t/p} ⊗ B)`. -/
def rightMmStp2 : Matrix (Fin ((Nat.lcm n p / n) * m)) (Fin ((Nat.lcm n p / p) * q)) F :=
  kroneckerReindex (avgOnesMat (Nat.lcm n p / n) F) AF *
    (kroneckerReindex (avgOnesMat (Nat.lcm n p / p) F) BF).submatrix
      (Fin.cast (lcm_div_mul_eq n p)) id
/-- Definitional expansion of `rightMmStp2`. -/
theorem rightMmStp2_def :
    rightMmStp2 AF BF = kroneckerReindex (avgOnesMat (Nat.lcm n p / n) F) AF *
      (kroneckerReindex (avgOnesMat (Nat.lcm n p / p) F) BF).submatrix
        (Fin.cast (lcm_div_mul_eq n p)) id := by rfl
@[simp, grind =] theorem rightMmStp2_apply (i : Fin ((Nat.lcm n p / n) * m))
    (j : Fin ((Nat.lcm n p / p) * q)) :
    rightMmStp2 AF BF i j = ∑ r : Fin ((Nat.lcm n p / n) * n),
      kroneckerReindex (avgOnesMat (Nat.lcm n p / n) F) AF i r *
        kroneckerReindex (avgOnesMat (Nat.lcm n p / p) F) BF
          (Fin.cast (lcm_div_mul_eq n p) r) j := by simp [rightMmStp2, Matrix.mul_apply]
/-- First-type right matrix-vector STP `(I_{t/n} ⊗ A)(\mathbf{1}_{t/p} ⊗ x)`. -/
def rightMvStp1 : Fin ((Nat.lcm n p / n) * m) → R :=
  kroneckerReindex (1 : Matrix (Fin (Nat.lcm n p / n)) _ R) A *ᵥ
    (vecKronecker (allOnesVec (Nat.lcm n p / p) R) x ∘ Fin.cast (lcm_div_mul_eq n p))
/-- Definitional expansion of `rightMvStp1`. -/
theorem rightMvStp1_def :
    rightMvStp1 A x = kroneckerReindex (1 : Matrix (Fin (Nat.lcm n p / n)) _ R) A *ᵥ
      (vecKronecker (allOnesVec (Nat.lcm n p / p) R) x ∘ Fin.cast (lcm_div_mul_eq n p)) := by rfl
@[simp, grind =] theorem rightMvStp1_apply (i : Fin ((Nat.lcm n p / n) * m)) :
    rightMvStp1 A x i = ∑ r : Fin ((Nat.lcm n p / n) * n),
      kroneckerReindex (1 : Matrix (Fin (Nat.lcm n p / n)) _ R) A i r *
        vecKronecker (allOnesVec (Nat.lcm n p / p) R) x (Fin.cast (lcm_div_mul_eq n p) r) := by
  simp [rightMvStp1, mulVec, dotProduct]
/-- Second-type right matrix-vector STP `(J_{t/n} ⊗ A)(\mathbf{1}_{t/p} ⊗ x)`. -/
def rightMvStp2 : Fin ((Nat.lcm n p / n) * m) → F :=
  kroneckerReindex (avgOnesMat (Nat.lcm n p / n) F) AF *ᵥ
    (vecKronecker (allOnesVec (Nat.lcm n p / p) F) xF ∘ Fin.cast (lcm_div_mul_eq n p))
/-- Definitional expansion of `rightMvStp2`. -/
theorem rightMvStp2_def :
    rightMvStp2 AF xF = kroneckerReindex (avgOnesMat (Nat.lcm n p / n) F) AF *ᵥ
      (vecKronecker (allOnesVec (Nat.lcm n p / p) F) xF ∘ Fin.cast (lcm_div_mul_eq n p)) := by rfl
@[simp, grind =] theorem rightMvStp2_apply (i : Fin ((Nat.lcm n p / n) * m)) :
    rightMvStp2 AF xF i = ∑ r : Fin ((Nat.lcm n p / n) * n),
      kroneckerReindex (avgOnesMat (Nat.lcm n p / n) F) AF i r *
        vecKronecker (allOnesVec (Nat.lcm n p / p) F) xF (Fin.cast (lcm_div_mul_eq n p) r) := by
  simp [rightMvStp2, mulVec, dotProduct]
/-- Right vector-vector STP `(\mathbf{1}_{t/m} ⊗ x)^T (\mathbf{1}_{t/n} ⊗ y)`. -/
def rightVvStp (u : Fin m → R) (v : Fin n → R) : R :=
  vecKronecker (allOnesVec (Nat.lcm m n / m) R) u ⬝ᵥ
    (vecKronecker (allOnesVec (Nat.lcm m n / n) R) v ∘ Fin.cast (lcm_div_mul_eq m n))
/-- Definitional expansion of `rightVvStp`. -/
theorem rightVvStp_def (u : Fin m → R) (v : Fin n → R) :
    rightVvStp u v = vecKronecker (allOnesVec (Nat.lcm m n / m) R) u ⬝ᵥ
      (vecKronecker (allOnesVec (Nat.lcm m n / n) R) v ∘ Fin.cast (lcm_div_mul_eq m n)) := by rfl
end Defs
private lemma kroneckerReindex_one_right {k : ℕ} (hk : k = 1) (A : Matrix (Fin m) (Fin n) R) :
    reindex (finCongr (by rw [hk, mul_one])) (finCongr (by rw [hk, mul_one]))
      (kroneckerReindex A (1 : Matrix (Fin k) (Fin k) R)) = A := by
  subst hk; ext i j
  simp [kroneckerReindex_apply, fin_divNat_eq_cast rfl (mul_one _), Matrix.one_apply,
    Subsingleton.elim (Fin.cast _ i).modNat (Fin.cast _ j).modNat]
private lemma kroneckerReindex_one_left {k : ℕ} (hk : k = 1) (A : Matrix (Fin m) (Fin n) R) :
    reindex (finCongr (by rw [hk, one_mul])) (finCongr (by rw [hk, one_mul]))
      (kroneckerReindex (1 : Matrix (Fin k) (Fin k) R) A) = A := by
  subst hk; ext i j
  simp [kroneckerReindex_apply, fin_modNat_eq_cast (one_mul _), Matrix.one_apply,
    Subsingleton.elim (Fin.cast _ i).divNat (Fin.cast _ j).divNat]
private lemma vecKronecker_ones_right {k : ℕ} (hk : k = 1) (x : Fin m → R) :
    vecKronecker x (allOnesVec k R) ∘ Fin.cast (by rw [hk, mul_one] : m = m * k) = x := by
  subst hk; ext i; simp only [Function.comp_apply, vecKronecker_apply, finProdFinEquiv_symm_apply,
    allOnesVec_apply, mul_one]
  change x (Fin.cast (mul_one m).symm i).divNat = x i
  rw [fin_divNat_eq_cast rfl (mul_one m)]; simp
private lemma vecKronecker_ones_left {k : ℕ} (hk : k = 1) (x : Fin m → R) :
    vecKronecker (allOnesVec k R) x ∘ Fin.cast (by rw [hk, one_mul] : m = k * m) = x := by
  subst hk; ext i; simp only [Function.comp_apply, vecKronecker_apply, finProdFinEquiv_symm_apply,
    allOnesVec_apply, one_mul]
  change x (Fin.cast (one_mul m).symm i).modNat = x i
  rw [fin_modNat_eq_cast (one_mul m)]; simp
section Reductions
variable (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin q) R)
variable (AF : Matrix (Fin m) (Fin n) F) (BF : Matrix (Fin n) (Fin q) F)
/-- Dimension-matching reduction of `mmStp2` to classical matrix multiplication. -/
theorem mmStp2_eq_mul [NeZero n] :
    reindex (finCongr (by rw [lcm_div_self, mul_one])) (finCongr (by rw [lcm_div_self, mul_one]))
      (mmStp2 AF BF) = AF * BF := by
  rw [show mmStp2 AF BF = Matrix.semiTensor AF BF by
    rw [mmStp2_def, Matrix.semiTensor_def, avgOnesMat_of_eq_one (lcm_div_self n)],
    Matrix.semiTensor_eq_mul (NeZero.ne n)]
/-- Dimension-matching reduction of `mvStp2` to `Matrix.mulVec`. -/
theorem mvStp2_eq_mulVec [NeZero n] (x : Fin n → F) :
    mvStp2 AF x ∘ Fin.cast (by rw [lcm_div_self, mul_one]) = AF *ᵥ x := by
  have h1 := lcm_div_self n; ext i
  rw [Function.comp_apply, mvStp2_def, avgOnesMat_of_eq_one h1, mulVec, dotProduct, mulVec,
    dotProduct, ← (finCongr (by rw [h1, mul_one] : n = n * (Nat.lcm n n / n))).sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa only [reindex_apply, submatrix_apply, finCongr_symm, finCongr_apply, Function.comp_apply,
    Fin.cast_cast] using congrArg₂ (· * ·)
      (congrFun (congrFun (kroneckerReindex_one_right h1 AF) i) k)
      (congrFun (vecKronecker_ones_right h1 x) k)
/-- Dimension-matching reduction of `rightMmStp1` to classical matrix multiplication. -/
theorem rightMmStp1_eq_mul [NeZero n] :
    reindex (finCongr (by rw [lcm_div_self, one_mul])) (finCongr (by rw [lcm_div_self, one_mul]))
      (rightMmStp1 A B) = A * B := by
  have h1 := lcm_div_self n; ext i j
  rw [reindex_apply, submatrix_apply, rightMmStp1_apply, Matrix.mul_apply,
    ← (finCongr (by rw [h1, one_mul] : n = (Nat.lcm n n / n) * n)).sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa only [reindex_apply, submatrix_apply, finCongr_symm, finCongr_apply, Fin.cast_cast] using
    congrArg₂ (· * ·) (congrFun (congrFun (kroneckerReindex_one_left h1 A) i) k)
      (congrFun (congrFun (kroneckerReindex_one_left h1 B) k) j)
/-- Dimension-matching reduction of `rightMmStp2` to classical matrix multiplication. -/
theorem rightMmStp2_eq_mul [NeZero n] :
    reindex (finCongr (by rw [lcm_div_self, one_mul])) (finCongr (by rw [lcm_div_self, one_mul]))
      (rightMmStp2 AF BF) = AF * BF := by
  rw [show rightMmStp2 AF BF = rightMmStp1 AF BF by
    rw [rightMmStp2_def, rightMmStp1_def, avgOnesMat_of_eq_one (lcm_div_self n)],
    rightMmStp1_eq_mul]
/-- Dimension-matching reduction of `rightMvStp1` to `Matrix.mulVec`. -/
theorem rightMvStp1_eq_mulVec [NeZero n] (x : Fin n → R) :
    rightMvStp1 A x ∘ Fin.cast (by rw [lcm_div_self, one_mul]) = A *ᵥ x := by
  have h1 := lcm_div_self n; ext i
  rw [Function.comp_apply, rightMvStp1_def, mulVec, dotProduct, mulVec, dotProduct,
    ← (finCongr (by rw [h1, one_mul] : n = (Nat.lcm n n / n) * n)).sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa only [reindex_apply, submatrix_apply, finCongr_symm, finCongr_apply, Function.comp_apply,
    Fin.cast_cast] using congrArg₂ (· * ·)
      (congrFun (congrFun (kroneckerReindex_one_left h1 A) i) k)
      (congrFun (vecKronecker_ones_left h1 x) k)
/-- Dimension-matching reduction of `rightMvStp2` to `Matrix.mulVec`. -/
theorem rightMvStp2_eq_mulVec [NeZero n] (x : Fin n → F) :
    rightMvStp2 AF x ∘ Fin.cast (by rw [lcm_div_self, one_mul]) = AF *ᵥ x := by
  rw [show rightMvStp2 AF x = rightMvStp1 AF x by
    rw [rightMvStp2_def, rightMvStp1_def, avgOnesMat_of_eq_one (lcm_div_self n)],
    rightMvStp1_eq_mulVec]
/-- Dimension-matching reduction of `rightVvStp` to `dotProduct`. -/
theorem rightVvStp_eq_dotProduct [NeZero m] (x y : Fin m → R) : rightVvStp x y = x ⬝ᵥ y := by
  have h1 := lcm_div_self m; rw [rightVvStp_def, dotProduct, dotProduct,
    ← (finCongr (by rw [h1, one_mul] : m = (Nat.lcm m m / m) * m)).sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [Function.comp_apply, finCongr_apply, Fin.cast_cast] using
    congrArg₂ (· * ·) (congrFun (vecKronecker_ones_left h1 x) i)
      (congrFun (vecKronecker_ones_left h1 y) i)
end Reductions
end ClassicalStp

/-! ### 3. Weight families, average weights, and standard normal CDF weights -/

section Weights
/-- A family of weight vectors `W_k ∈ R^k` normalized by `W_1 = (1)`. -/
@[ext] structure WeightFamily (R : Type*) [One R] where
  /-- The length-`k` weight vector `W_k`. -/
  vec : ∀ k : ℕ, Fin k → R
  /-- Normalization `W_1(0) = 1`. -/
  vec_one : vec 1 0 = 1
@[simp, grind =] theorem WeightFamily.vec_one_apply {R : Type*} [One R] (w : WeightFamily R)
    (i : Fin 1) : w.vec 1 i = 1 := by rw [Subsingleton.elim i 0, w.vec_one]
/-- Index-cast compatibility for `WeightFamily.vec`. -/
theorem WeightFamily.vec_cast {R : Type*} [One R] (w : WeightFamily R) {a b : ℕ}
    (h : a = b) (i : Fin a) : w.vec b (Fin.cast h i) = w.vec a i := by subst h; rfl
/-- Strict positivity predicate `W_k > 0` for all `k > 0` on a real weight family. -/
def IsPositiveWeightFamily (w : WeightFamily ℝ) : Prop :=
  ∀ (k : ℕ) [NeZero k] (i : Fin k), 0 < w.vec k i
/-- Definitional expansion of `IsPositiveWeightFamily`. -/
theorem isPositiveWeightFamily_def (w : WeightFamily ℝ) :
    IsPositiveWeightFamily w ↔ ∀ (k : ℕ) [NeZero k] (i : Fin k), 0 < w.vec k i := Iff.rfl
@[simp, grind =] theorem isPositiveWeightFamily_iff (w : WeightFamily ℝ) :
    IsPositiveWeightFamily w ↔ ∀ (k : ℕ) (i : Fin k), 0 < w.vec k i :=
  ⟨fun hw k i ↦ @hw k ⟨Nat.ne_zero_of_lt i.isLt⟩ i, fun hw k _ i ↦ hw k i⟩
/-- Pointwise positivity accessor without explicit `[NeZero k]`. -/
theorem IsPositiveWeightFamily.pos {w : WeightFamily ℝ} (hw : IsPositiveWeightFamily w)
    {k : ℕ} (i : Fin k) : 0 < w.vec k i := (isPositiveWeightFamily_iff w).mp hw k i
/-- The all-ones weight family `W_k = \mathbf{1}_k`. -/
def onesWeightFamily (R : Type*) [One R] : WeightFamily R := ⟨fun k ↦ onesVec k R, rfl⟩
@[simp, grind =] theorem onesWeightFamily_vec (R : Type*) [One R] (k : ℕ) :
    (onesWeightFamily R).vec k = onesVec k R := by rfl
/-- The uniform average weight family `W_k = \frac{1}{k}\mathbf{1}_k` over `ℝ`. -/
noncomputable def avgWeightFamily : WeightFamily ℝ := ⟨fun k _ ↦ (k : ℝ)⁻¹, by simp⟩
/-- Definitional expansion of `avgWeightFamily.vec`. -/
theorem avgWeightFamily_vec_def (k : ℕ) : avgWeightFamily.vec k = fun _ ↦ (k : ℝ)⁻¹ := by rfl
@[simp, grind =] theorem avgWeightFamily_vec_apply (k : ℕ) (i : Fin k) :
    avgWeightFamily.vec k i = (k : ℝ)⁻¹ := by rfl
/-- The uniform average weight family has strictly positive entries. -/
theorem isPositiveWeightFamily_avgWeightFamily : IsPositiveWeightFamily avgWeightFamily := by
  rw [isPositiveWeightFamily_iff]; intro k i
  exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.ne_zero_of_lt i.isLt)))
/-- Standard normal CDF `\phi(u) = \frac{1}{\sqrt{2\pi}} \int_{-\infty}^u e^{-x^2/2}\,dx`. -/
noncomputable def stdNormalCdf (u : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * ∫ x in Set.Iic u, Real.exp (-x ^ 2 / 2)
/-- Definitional expansion of `stdNormalCdf`. -/
theorem stdNormalCdf_def (u : ℝ) :
    stdNormalCdf u = (1 / Real.sqrt (2 * Real.pi)) * ∫ x in Set.Iic u, Real.exp (-x ^ 2 / 2) := by
  rfl
private lemma integrable_gaussian_half :
    MeasureTheory.Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) :=
  (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
    (Filter.Eventually.of_forall fun _ ↦ by ring_nf)
private lemma support_gaussian_half :
    Function.support (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) = Set.univ := by
  ext x; simp [Real.exp_ne_zero]
/-- Strict positivity `\phi(u) > 0` for all `u ∈ ℝ`. -/
theorem stdNormalCdf_pos (u : ℝ) : 0 < stdNormalCdf u := by
  rw [stdNormalCdf_def]
  refine mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))) ?_
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) integrable_gaussian_half.integrableOn,
    support_gaussian_half, Set.univ_inter, Real.volume_Iic]; simp
/-- Strict monotonicity of `stdNormalCdf` on `ℝ`. -/
theorem stdNormalCdf_strictMono : StrictMono stdNormalCdf := by
  intro u v huv; rw [stdNormalCdf_def, stdNormalCdf_def]
  refine mul_lt_mul_of_pos_left ?_ (one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
  rw [(Set.Iic_union_Ioc_eq_Iic huv.le).symm, MeasureTheory.setIntegral_union
    (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc integrable_gaussian_half.integrableOn
    integrable_gaussian_half.integrableOn, lt_add_iff_pos_right,
    MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      integrable_gaussian_half.integrableOn, support_gaussian_half, Set.univ_inter, Real.volume_Ioc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
/-- Exact symmetry normalization `\phi(0) = 1 / 2`. -/
theorem stdNormalCdf_zero : stdNormalCdf 0 = 1 / 2 := by
  rw [stdNormalCdf_def]
  have hIic : ∫ x in Set.Iic (0 : ℝ), Real.exp (-x ^ 2 / 2) =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) := by
    have h := integral_comp_neg_Iic (0 : ℝ) (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2))
    simpa only [neg_zero, neg_sq] using h
  have hIoi : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) = Real.sqrt (2 * Real.pi) / 2 := by
    have h := integral_gaussian_Ioi (1 / 2 : ℝ)
    convert h using 2
    · ext x; ring_nf
    · rw [one_div, div_inv_eq_mul, mul_comm Real.pi 2]
  rw [hIic, hIoi]
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsq]
/-- Symmetric standard-normal CDF weight family `W_k` (`W_1 = (1)`, `\phi(-0.1 m)` for `k ≥ 2`). -/
noncomputable def normalCdfWeightFamily : WeightFamily ℝ where
  vec n i :=
    if n = 1 then 1
    else if n % 2 = 0 then
      stdNormalCdf (-0.1 * ((if (i : ℕ) < n / 2 then n / 2 - (i : ℕ)
        else (i : ℕ) - n / 2 + 1 : ℕ) : ℝ))
    else
      stdNormalCdf (-0.1 * ((if (i : ℕ) ≤ n / 2 then n / 2 - (i : ℕ)
        else (i : ℕ) - n / 2 : ℕ) : ℝ))
  vec_one := by simp
/-- Even-length formula for `normalCdfWeightFamily`. -/
theorem normalCdfWeightFamily_vec_even (k : ℕ) (i : Fin (2 * k)) :
    normalCdfWeightFamily.vec (2 * k) i =
      stdNormalCdf (-0.1 * ((if (i : ℕ) < k then k - (i : ℕ) else (i : ℕ) - k + 1 : ℕ) : ℝ)) := by
  dsimp [normalCdfWeightFamily]
  rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim,
    Nat.mul_div_right k two_pos]
/-- Odd-length formula for `normalCdfWeightFamily` (`k ≥ 1`). -/
theorem normalCdfWeightFamily_vec_odd {k : ℕ} (hk : 0 < k) (i : Fin (2 * k + 1)) :
    normalCdfWeightFamily.vec (2 * k + 1) i =
      stdNormalCdf (-0.1 * ((if (i : ℕ) ≤ k then k - (i : ℕ) else (i : ℕ) - k : ℕ) : ℝ)) := by
  dsimp [normalCdfWeightFamily]
  rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
    show (2 * k + 1) / 2 = k by omega]
/-- The standard normal CDF weight family has strictly positive entries. -/
theorem isPositiveWeightFamily_normalCdfWeightFamily :
    IsPositiveWeightFamily normalCdfWeightFamily := by
  rw [isPositiveWeightFamily_iff]; intro n i; dsimp [normalCdfWeightFamily]
  split_ifs <;> first | exact zero_lt_one | exact stdNormalCdf_pos _
/-- Non-constancy of `normalCdfWeightFamily` at length `3`. -/
theorem normalCdfWeightFamily_vec_three_zero_ne_one :
    normalCdfWeightFamily.vec 3 0 ≠ normalCdfWeightFamily.vec 3 1 := by
  have h0 := normalCdfWeightFamily_vec_odd (k := 1) Nat.one_pos 0
  have h1 := normalCdfWeightFamily_vec_odd (k := 1) Nat.one_pos 1
  dsimp at h0 h1; rw [h0, h1]
  exact (stdNormalCdf_strictMono (by norm_num : (-0.1 : ℝ) * ((1 : ℕ) : ℝ) < -0.1 * (0 : ℕ))).ne
end Weights

/-! ### 4. Dimension-keeping semi-tensor products and weighted VV-STPs -/

section DkStpDefs
variable {m n p q : ℕ} {R : Type*} [Semiring R] (w : WeightFamily R)
variable (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R)
/-- Left weighted DK-STP `A ⋉_w B = (A ⊗ W_{t/n}^T)(B ⊗ W_{t/p})`. -/
def weightedDkStp : Matrix (Fin m) (Fin q) R :=
  reindex (finCongr (Nat.mul_one m)) (finCongr (Nat.mul_one q))
    (kroneckerReindex A (stpRowMat (w.vec (Nat.lcm n p / n))) *
      (kroneckerReindex B (stpColMat (w.vec (Nat.lcm n p / p)))).submatrix
        (Fin.cast (lcm_mul_div_eq n p)) id)
/-- Definitional expansion of `weightedDkStp`. -/
theorem weightedDkStp_def :
    weightedDkStp w A B = reindex (finCongr (Nat.mul_one m)) (finCongr (Nat.mul_one q))
      (kroneckerReindex A (stpRowMat (w.vec (Nat.lcm n p / n))) *
        (kroneckerReindex B (stpColMat (w.vec (Nat.lcm n p / p)))).submatrix
          (Fin.cast (lcm_mul_div_eq n p)) id) := by rfl
/-- Left unweighted DK-STP `A ⋉ B = (A ⊗ \mathbf{1}_{t/n}^T)(B ⊗ \mathbf{1}_{t/p})`. -/
def dkStp : Matrix (Fin m) (Fin q) R := weightedDkStp (onesWeightFamily R) A B
/-- Definitional expansion of `dkStp`. -/
theorem dkStp_def : dkStp A B = weightedDkStp (onesWeightFamily R) A B := by rfl
/-- Right weighted DK-STP `A ⋊_w B = (W_{t/n}^T ⊗ A)(W_{t/p} ⊗ B)`. -/
def weightedRightDkStp : Matrix (Fin m) (Fin q) R :=
  reindex (finCongr (Nat.one_mul m)) (finCongr (Nat.one_mul q))
    (kroneckerReindex (stpRowMat (w.vec (Nat.lcm n p / n))) A *
      (kroneckerReindex (stpColMat (w.vec (Nat.lcm n p / p))) B).submatrix
        (Fin.cast (lcm_div_mul_eq n p)) id)
/-- Definitional expansion of `weightedRightDkStp`. -/
theorem weightedRightDkStp_def :
    weightedRightDkStp w A B = reindex (finCongr (Nat.one_mul m)) (finCongr (Nat.one_mul q))
      (kroneckerReindex (stpRowMat (w.vec (Nat.lcm n p / n))) A *
        (kroneckerReindex (stpColMat (w.vec (Nat.lcm n p / p))) B).submatrix
          (Fin.cast (lcm_div_mul_eq n p)) id) := by rfl
/-- Right unweighted DK-STP `A ⋊ B = (\mathbf{1}_{t/n}^T ⊗ A)(\mathbf{1}_{t/p} ⊗ B)`. -/
def rightDkStp : Matrix (Fin m) (Fin q) R := weightedRightDkStp (onesWeightFamily R) A B
/-- Definitional expansion of `rightDkStp`. -/
theorem rightDkStp_def : rightDkStp A B = weightedRightDkStp (onesWeightFamily R) A B := by rfl
/-- Left weighted matrix-vector DK-STP `A ⋉_w x ∈ R^m`. -/
def weightedDkStpVec (x : Fin p → R) : Fin m → R := fun i ↦ weightedDkStp w A (stpColMat x) i 0
/-- Definitional expansion of `weightedDkStpVec`. -/
theorem weightedDkStpVec_def (x : Fin p → R) :
    weightedDkStpVec w A x = fun i ↦ weightedDkStp w A (stpColMat x) i 0 := by rfl
@[simp, grind =] theorem weightedDkStpVec_apply (x : Fin p → R) (i : Fin m) :
    weightedDkStpVec w A x i = weightedDkStp w A (stpColMat x) i 0 := by rfl
/-- Column-matrix compatibility for `weightedDkStpVec`. -/
theorem stpColMat_weightedDkStpVec (x : Fin p → R) :
    stpColMat (weightedDkStpVec w A x) = weightedDkStp w A (stpColMat x) := by
  ext i j; rw [Subsingleton.elim j 0]; simp
/-- Left unweighted matrix-vector DK-STP `A ⋉ x ∈ R^m`. -/
def dkStpVec (x : Fin p → R) : Fin m → R := weightedDkStpVec (onesWeightFamily R) A x
/-- Definitional expansion of `dkStpVec`. -/
theorem dkStpVec_def (x : Fin p → R) :
    dkStpVec A x = weightedDkStpVec (onesWeightFamily R) A x := by rfl
@[simp, grind =] theorem dkStpVec_apply (x : Fin p → R) (i : Fin m) :
    dkStpVec A x i = dkStp A (stpColMat x) i 0 := by rfl
/-- Column-matrix compatibility `stpColMat (dkStpVec A x) = dkStp A (stpColMat x)`. -/
theorem stpColMat_dkStpVec (x : Fin p → R) : stpColMat (dkStpVec A x) = dkStp A (stpColMat x) :=
  stpColMat_weightedDkStpVec (onesWeightFamily R) A x
/-- Right weighted matrix-vector DK-STP `A ⋊_w x ∈ R^m`. -/
def weightedRightDkStpVec (x : Fin p → R) : Fin m → R :=
  fun i ↦ weightedRightDkStp w A (stpColMat x) i 0
/-- Definitional expansion of `weightedRightDkStpVec`. -/
theorem weightedRightDkStpVec_def (x : Fin p → R) :
    weightedRightDkStpVec w A x = fun i ↦ weightedRightDkStp w A (stpColMat x) i 0 := by rfl
@[simp, grind =] theorem weightedRightDkStpVec_apply (x : Fin p → R) (i : Fin m) :
    weightedRightDkStpVec w A x i = weightedRightDkStp w A (stpColMat x) i 0 := by rfl
/-- Column-matrix compatibility for `weightedRightDkStpVec`. -/
theorem stpColMat_weightedRightDkStpVec (x : Fin p → R) :
    stpColMat (weightedRightDkStpVec w A x) = weightedRightDkStp w A (stpColMat x) := by
  ext i j; rw [Subsingleton.elim j 0]; simp
/-- Right unweighted matrix-vector DK-STP `A ⋊ x ∈ R^m`. -/
def rightDkStpVec (x : Fin p → R) : Fin m → R := weightedRightDkStpVec (onesWeightFamily R) A x
/-- Definitional expansion of `rightDkStpVec`. -/
theorem rightDkStpVec_def (x : Fin p → R) :
    rightDkStpVec A x = weightedRightDkStpVec (onesWeightFamily R) A x := by rfl
@[simp, grind =] theorem rightDkStpVec_apply (x : Fin p → R) (i : Fin m) :
    rightDkStpVec A x i = rightDkStp A (stpColMat x) i 0 := by rfl
/-- Column-matrix compatibility for `rightDkStpVec`. -/
theorem stpColMat_rightDkStpVec (x : Fin p → R) :
    stpColMat (rightDkStpVec A x) = rightDkStp A (stpColMat x) :=
  stpColMat_weightedRightDkStpVec (onesWeightFamily R) A x
/-- Left weighted vector-vector STP `(x ⊗ W_{t/m})^T (y ⊗ W_{t/n})`. -/
def weightedVvStp (x : Fin m → R) (y : Fin n → R) : R :=
  vecKronecker x (w.vec (Nat.lcm m n / m)) ⬝ᵥ
    (vecKronecker y (w.vec (Nat.lcm m n / n)) ∘ Fin.cast (lcm_mul_div_eq m n))
/-- Definitional expansion of `weightedVvStp`. -/
theorem weightedVvStp_def (x : Fin m → R) (y : Fin n → R) :
    weightedVvStp w x y = vecKronecker x (w.vec (Nat.lcm m n / m)) ⬝ᵥ
      (vecKronecker y (w.vec (Nat.lcm m n / n)) ∘ Fin.cast (lcm_mul_div_eq m n)) := by rfl
/-- All-ones specialization `weightedVvStp (onesWeightFamily R) x y = vvStp x y`. -/
theorem weightedVvStp_onesWeightFamily (x : Fin m → R) (y : Fin n → R) :
    weightedVvStp (onesWeightFamily R) x y = vvStp x y := by
  rw [weightedVvStp_def, vvStp_def]; rfl
/-- Right weighted vector-vector STP `(W_{t/m} ⊗ x)^T (W_{t/n} ⊗ y)`. -/
def weightedRightVvStp (x : Fin m → R) (y : Fin n → R) : R :=
  vecKronecker (w.vec (Nat.lcm m n / m)) x ⬝ᵥ
    (vecKronecker (w.vec (Nat.lcm m n / n)) y ∘ Fin.cast (lcm_div_mul_eq m n))
/-- Definitional expansion of `weightedRightVvStp`. -/
theorem weightedRightVvStp_def (x : Fin m → R) (y : Fin n → R) :
    weightedRightVvStp w x y = vecKronecker (w.vec (Nat.lcm m n / m)) x ⬝ᵥ
      (vecKronecker (w.vec (Nat.lcm m n / n)) y ∘ Fin.cast (lcm_div_mul_eq m n)) := by rfl
/-- All-ones specialization `weightedRightVvStp (onesWeightFamily R) x y = rightVvStp x y`. -/
theorem weightedRightVvStp_onesWeightFamily (x : Fin m → R) (y : Fin n → R) :
    weightedRightVvStp (onesWeightFamily R) x y = rightVvStp x y := by
  rw [weightedRightVvStp_def, rightVvStp_def]; rfl
@[simp, grind =] theorem weightedDkStp_apply_eq_weightedVvStp (i : Fin m) (j : Fin q) :
    weightedDkStp w A B i j = weightedVvStp w (A i) (fun k ↦ B k j) := by
  rw [weightedDkStp_def, reindex_apply, submatrix_apply, Matrix.mul_apply, weightedVvStp_def,
    dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hi : ((finCongr (Nat.mul_one m)).symm i).divNat = i := by
    rw [fin_divNat_eq_cast rfl (Nat.mul_one m)]; simp
  have hj : ((finCongr (Nat.mul_one q)).symm j).divNat = j := by
    rw [fin_divNat_eq_cast rfl (Nat.mul_one q)]; simp
  simp only [submatrix_apply, id_eq, Function.comp_apply, kroneckerReindex_apply, stpRowMat_apply,
    stpColMat_apply, vecKronecker_apply, hi, hj]; rfl
@[simp, grind =] theorem dkStp_apply_eq_vvStp (i : Fin m) (j : Fin q) :
    dkStp A B i j = vvStp (A i) (fun k ↦ B k j) := by
  rw [dkStp_def, weightedDkStp_apply_eq_weightedVvStp, weightedVvStp_onesWeightFamily]
@[simp, grind =] theorem weightedRightDkStp_apply_eq_weightedRightVvStp (i : Fin m) (j : Fin q) :
    weightedRightDkStp w A B i j = weightedRightVvStp w (A i) (fun k ↦ B k j) := by
  rw [weightedRightDkStp_def, reindex_apply, submatrix_apply, Matrix.mul_apply,
    weightedRightVvStp_def, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hi : ((finCongr (Nat.one_mul m)).symm i).modNat = i := by
    rw [fin_modNat_eq_cast (Nat.one_mul m)]; simp
  have hj : ((finCongr (Nat.one_mul q)).symm j).modNat = j := by
    rw [fin_modNat_eq_cast (Nat.one_mul q)]; simp
  simp only [submatrix_apply, id_eq, Function.comp_apply, kroneckerReindex_apply, stpRowMat_apply,
    stpColMat_apply, vecKronecker_apply, hi, hj]; rfl
@[simp, grind =] theorem rightDkStp_apply_eq_rightVvStp (i : Fin m) (j : Fin q) :
    rightDkStp A B i j = rightVvStp (A i) (fun k ↦ B k j) := by
  rw [rightDkStp_def, weightedRightDkStp_apply_eq_weightedRightVvStp,
    weightedRightVvStp_onesWeightFamily]
end DkStpDefs

end Papers.arxiv_2305_19794
