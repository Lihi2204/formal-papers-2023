module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, "From DK-STP to Non-square
   General Linear Algebras and General Linear Groups", arXiv:2305.19794 (v2),
   https://arxiv.org/abs/2305.19794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2305_19794.Defs

/-!
# Block Multiplication Rules, Bridge Matrices, and Gram Invertibility

Formalizes Sections 2.3–2.4 of Daizhan Cheng, *From DK-STP to Non-square General Linear Algebras
and General Linear Groups*, `arXiv:2305.19794v2` (`DKSTP-2.tex`,
lines 444–656), together with the full-rank staircase injectivity and Gram-invertibility of the
left bridge matrix `\Psi_{m\times n}`, under standard Lean axioms.

## Main declarations

* `vecBlock`, `blockIndex`, `matBlock`: block partitions, block multiplication rules,
  `\gcd(p, q)` erratum witness, and right-STP counterexamples.
* `kroneckerReindex_stpRowMat_eq_mul`, `kroneckerReindex_stpColMat_eq_mul`, `bridgeLeft`,
  `bridgeRight`, `weightedBridgeLeft`, `weightedBridgeRight`: bridge matrices, bilinear
  factorizations, transpose symmetries, and rank inequalities.
* `weightedBridgeLeft_mulVec_eq_zero`, `bridgeLeft_mulVec_eq_zero`,
  `posDef_weightedBridgeLeft_mul_self_of_le`, `isUnit_weightedBridgeLeft_mul_self_of_le`,
  `isUnit_bridgeLeft_mul_self_of_le`, `rank_bridgeLeft`, `rank_weightedBridgeLeft`: staircase
  injectivity and Gram-matrix invertibility.

## Source correspondence

* Section 2: `vvStp_eq_sum_vecBlock`,
  `weightedVvStp_eq_sum_vecBlock`, `dkStp_matBlock`, `weightedDkStp_matBlock`,
  `prop_2_9_gcd_erratum_witness`, `exists_rightVvStp_ne_sum_vecBlock`,
  `exists_rightDkStp_matBlock_ne`.
* Section 2:
  `kroneckerReindex_stpRowMat_eq_mul`, `kroneckerReindex_stpColMat_eq_mul`, `bridgeLeft`,
  `bridgeRight`, `weightedBridgeLeft`, `weightedBridgeRight`, `dkStp_eq_mul_bridgeLeft_mul`,
  `bridgeLeft_mulVec_eq_zero`, `isUnit_bridgeLeft_mul_self_of_le`, `rank_bridgeLeft`,
  `dkStp_eq_mul`, `transpose_bridgeLeft`, `transpose_dkStp`, `rank_dkStp_le`.

## Formalization Notes

* In `DKSTP-2.tex` line 463, the inner block
  count for `A ∈ M_{m×n}` and `B ∈ M_{p×q}` is printed as `r = \gcd(p, q)` instead of
  `r = \gcd(n, p)` (and the prose swaps "rows" and "columns" relative to the displayed block
  matrices). When `n = 3, p = 2, q = 2`, `\gcd(p, q) = 2` does not divide `n = 3`
  (`prop_2_9_gcd_erratum_witness`); `dkStp_matBlock` and `dkStp_matBlock_gcd` state the true
  divisibility condition `r ∣ n` and `r ∣ p` (`r = Nat.gcd n p`).
-/

public section

namespace Papers.arxiv_2305_19794

open Matrix
open PaperLib.Matrix

private lemma fin_divNat_eq_cast {m a : ℕ} (ha : a = 1) (hm : m * a = m) (i : Fin (m * a)) :
    i.divNat = Fin.cast hm i := by subst ha; ext; simp [Fin.divNat]
private lemma fin_modNat_eq_cast {m a : ℕ} (hm : a * m = m) (i : Fin (a * m)) :
    i.modNat = Fin.cast hm i := by
  have hi : (i : ℕ) < m := by simpa [hm] using i.isLt
  ext; simp [Fin.modNat, Nat.mod_eq_of_lt hi]
private lemma lcm_div_left_pos (n m : ℕ) [NeZero n] [NeZero m] : 0 < Nat.lcm n m / n :=
  Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos (Nat.pos_of_ne_zero (NeZero.ne n))
    (Nat.pos_of_ne_zero (NeZero.ne m))) (Nat.dvd_lcm_left n m)) (Nat.pos_of_ne_zero (NeZero.ne n))
private lemma lcm_div_right_pos (n m : ℕ) [NeZero n] [NeZero m] : 0 < Nat.lcm n m / m := by
  rw [Nat.lcm_comm]; exact lcm_div_left_pos m n

/-! ### 1. Block partitions, block multiplication rule, and right-STP counterexamples -/

section BlockPartitions
/-- The `k`-th equal block of length `d` in a vector of length `r * d`. -/
def vecBlock {R : Type*} {r d : ℕ} (x : Fin (r * d) → R) (k : Fin r) : Fin d → R :=
  fun i ↦ x (finProdFinEquiv (k, i))
/-- Definitional expansion of `vecBlock`. -/
theorem vecBlock_def {R : Type*} {r d : ℕ} (x : Fin (r * d) → R) (k : Fin r) :
    vecBlock x k = fun i ↦ x (finProdFinEquiv (k, i)) := by rfl
@[simp, grind =] theorem vecBlock_apply {R : Type*} {r d : ℕ} (x : Fin (r * d) → R) (k : Fin r)
    (i : Fin d) : vecBlock x k i = x (finProdFinEquiv (k, i)) := by rfl
/-- Contiguous block embedding from a block `(i, a)` under a partition `sizes : Fin ℓ → ℕ`. -/
def blockIndex {ℓ : ℕ} (sizes : Fin ℓ → ℕ) (i : Fin ℓ) (a : Fin (sizes i)) :
    Fin (∑ s : Fin ℓ, sizes s) :=
  ⟨(∑ s ∈ Finset.univ.filter (· < i), sizes s) + a.1, by
    have hle : (∑ s ∈ Finset.univ.filter (· < i), sizes s) + sizes i ≤ ∑ s : Fin ℓ, sizes s := by
      calc (∑ s ∈ Finset.univ.filter (· < i), sizes s) + sizes i
          = ∑ s ∈ insert i (Finset.univ.filter (· < i)), sizes s := by
            rw [Finset.sum_insert (by simp), add_comm]
        _ ≤ ∑ s ∈ Finset.univ, sizes s := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega⟩
@[simp, grind =] theorem val_blockIndex {ℓ : ℕ} (sizes : Fin ℓ → ℕ) (i : Fin ℓ)
    (a : Fin (sizes i)) :
    (blockIndex sizes i a : ℕ) = (∑ s ∈ Finset.univ.filter (· < i), sizes s) + a.1 := by rfl
/-- Extraction of block `(i, j)` of a matrix under contiguous partitions `rows`, `cols`. -/
def matBlock {R : Type*} {ℓ μ : ℕ} (rows : Fin ℓ → ℕ) (cols : Fin μ → ℕ)
    (M : Matrix (Fin (∑ s, rows s)) (Fin (∑ t, cols t)) R) (i : Fin ℓ) (j : Fin μ) :
    Matrix (Fin (rows i)) (Fin (cols j)) R := M.submatrix (blockIndex rows i) (blockIndex cols j)
/-- Definitional expansion of `matBlock`. -/
theorem matBlock_def {R : Type*} {ℓ μ : ℕ} (rows : Fin ℓ → ℕ) (cols : Fin μ → ℕ)
    (M : Matrix (Fin (∑ s, rows s)) (Fin (∑ t, cols t)) R) (i : Fin ℓ) (j : Fin μ) :
    matBlock rows cols M i j = M.submatrix (blockIndex rows i) (blockIndex cols j) := by rfl
@[simp, grind =] theorem matBlock_apply {R : Type*} {ℓ μ : ℕ} (rows : Fin ℓ → ℕ)
    (cols : Fin μ → ℕ) (M : Matrix (Fin (∑ s, rows s)) (Fin (∑ t, cols t)) R) (i : Fin ℓ)
    (j : Fin μ) (a : Fin (rows i)) (b : Fin (cols j)) :
    matBlock rows cols M i j a b = M (blockIndex rows i a) (blockIndex cols j b) := by rfl
end BlockPartitions

section BlockRule
variable {R : Type*} [Semiring R]
/-- Weighted equal-block decomposition for `weightedVvStp` whenever `r ∣ m` and `r ∣ n`. -/
theorem weightedVvStp_eq_sum_vecBlock_mul {r a b : ℕ} (w : WeightFamily R)
    (x : Fin (r * a) → R) (y : Fin (r * b) → R) :
    weightedVvStp w x y = ∑ k : Fin r, weightedVvStp w (vecBlock x k) (vecBlock y k) := by
  by_cases hr : r = 0
  · subst hr; simp [weightedVvStp_def, dotProduct]
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr
  have hlcm : Nat.lcm (r * a) (r * b) = r * Nat.lcm a b := Nat.lcm_mul_left r a b
  have ha_eq : Nat.lcm (r * a) (r * b) / (r * a) = Nat.lcm a b / a := by
    rw [hlcm, Nat.mul_div_mul_left _ _ hrpos]
  have hb_eq : Nat.lcm (r * a) (r * b) / (r * b) = Nat.lcm a b / b := by
    rw [hlcm, Nat.mul_div_mul_left _ _ hrpos]
  set da := Nat.lcm (r * a) (r * b) / (r * a); set db := Nat.lcm (r * a) (r * b) / (r * b)
  set da' := Nat.lcm a b / a; set db' := Nat.lcm a b / b
  have hdim : r * a * da = r * (a * da') := by rw [ha_eq, mul_assoc]
  rw [weightedVvStp_def, dotProduct, ← (finCongr hdim.symm).sum_comp, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [weightedVvStp_def, dotProduct]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmul_ab : a * da' = b * db' := lcm_mul_div_eq a b
  have hval : (finCongr hdim.symm (finProdFinEquiv (k, s)) : ℕ) = k.1 * (a * da') + s.1 := by
    simp [finCongr, finProdFinEquiv]; ring
  have hval_b : (finCongr hdim.symm (finProdFinEquiv (k, s)) : ℕ) = k.1 * (b * db') + s.1 :=
    hval.trans (congrArg (fun t ↦ k.1 * t + s.1) hmul_ab)
  have hda_pos : 0 < da' := Nat.pos_of_ne_zero fun h0 ↦ by
    have : a * da' = 0 := by rw [h0, mul_zero]
    linarith [s.isLt]
  have hdb_pos : 0 < db' := Nat.pos_of_ne_zero fun h0 ↦ by
    have : b * db' = 0 := by rw [h0, mul_zero]
    have : s.1 < b * db' := hmul_ab ▸ s.isLt
    linarith
  have ha1 : (finProdFinEquiv.symm (finCongr hdim.symm (finProdFinEquiv (k, s)))).1 =
      finProdFinEquiv (k, (finProdFinEquiv.symm s).1) := by
    ext; simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.divNat]
    change (finCongr hdim.symm (finProdFinEquiv (k, s)) : ℕ) / da = s.1 / da' + a * k.1
    rw [hval, ha_eq, show k.1 * (a * da') + s.1 = s.1 + da' * (k.1 * a) by ring,
      Nat.add_mul_div_left _ _ hda_pos]; ring
  have ha2 : Fin.cast ha_eq
      (finProdFinEquiv.symm (finCongr hdim.symm (finProdFinEquiv (k, s)))).2 =
      (finProdFinEquiv.symm s).2 := by
    ext; change (finCongr hdim.symm (finProdFinEquiv (k, s)) : ℕ) % da = s.1 % da'
    rw [hval, ha_eq, show k.1 * (a * da') + s.1 = s.1 + da' * (k.1 * a) by ring,
      Nat.add_mul_mod_self_left]
  have hb1 : (finProdFinEquiv.symm (Fin.cast (lcm_mul_div_eq (r * a) (r * b))
      (finCongr hdim.symm (finProdFinEquiv (k, s))))).1 =
      finProdFinEquiv (k, (finProdFinEquiv.symm (Fin.cast (lcm_mul_div_eq a b) s)).1) := by
    ext; simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.divNat]
    change (finCongr hdim.symm (finProdFinEquiv (k, s)) : ℕ) / db = s.1 / db' + b * k.1
    rw [hval_b, hb_eq, show k.1 * (b * db') + s.1 = s.1 + db' * (k.1 * b) by ring,
      Nat.add_mul_div_left _ _ hdb_pos]; ring
  have hb2 : Fin.cast hb_eq (finProdFinEquiv.symm (Fin.cast (lcm_mul_div_eq (r * a) (r * b))
      (finCongr hdim.symm (finProdFinEquiv (k, s))))).2 =
      (finProdFinEquiv.symm (Fin.cast (lcm_mul_div_eq a b) s)).2 := by
    ext; change (finCongr hdim.symm (finProdFinEquiv (k, s)) : ℕ) % db = s.1 % db'
    rw [hval_b, hb_eq, show k.1 * (b * db') + s.1 = s.1 + db' * (k.1 * b) by ring,
      Nat.add_mul_mod_self_left]
  simp only [Function.comp_apply, vecKronecker_apply, vecBlock_apply]
  rw [ha1, hb1, ← ha2, ← hb2, w.vec_cast ha_eq, w.vec_cast hb_eq]
/-- Unweighted equal-block decomposition for `vvStp` whenever `r ∣ m` and `r ∣ n`. -/
theorem vvStp_eq_sum_vecBlock_mul {r a b : ℕ} (x : Fin (r * a) → R) (y : Fin (r * b) → R) :
    vvStp x y = ∑ k : Fin r, vvStp (vecBlock x k) (vecBlock y k) := by
  simpa only [weightedVvStp_onesWeightFamily] using
    weightedVvStp_eq_sum_vecBlock_mul (onesWeightFamily R) x y
/-- Equal-block decomposition of `weightedVvStp` for arbitrary divisor `r` of `m` and `n`. -/
theorem weightedVvStp_eq_sum_vecBlock {m n r : ℕ} (hm : r ∣ m) (hn : r ∣ n) (w : WeightFamily R)
    (x : Fin m → R) (y : Fin n → R) :
    weightedVvStp w x y = ∑ k : Fin r,
      weightedVvStp w (vecBlock (x ∘ Fin.cast (Nat.mul_div_cancel' hm)) k)
        (vecBlock (y ∘ Fin.cast (Nat.mul_div_cancel' hn)) k) := by
  have hm' := Nat.mul_div_cancel' hm; have hn' := Nat.mul_div_cancel' hn
  rw [← weightedVvStp_eq_sum_vecBlock_mul w (x ∘ Fin.cast hm') (y ∘ Fin.cast hn')]
  generalize m / r = a at hm'; generalize n / r = b at hn'; subst hm' hn'; rfl
/-- Equal-block decomposition of `vvStp` for arbitrary divisor `r` of `m` and `n`. -/
theorem vvStp_eq_sum_vecBlock {m n r : ℕ} (hm : r ∣ m) (hn : r ∣ n)
    (x : Fin m → R) (y : Fin n → R) :
    vvStp x y = ∑ k : Fin r, vvStp (vecBlock (x ∘ Fin.cast (Nat.mul_div_cancel' hm)) k)
      (vecBlock (y ∘ Fin.cast (Nat.mul_div_cancel' hn)) k) := by
  simpa only [weightedVvStp_onesWeightFamily] using
    weightedVvStp_eq_sum_vecBlock hm hn (onesWeightFamily R) x y
/-- Specialization of `weightedVvStp_eq_sum_vecBlock` to `r = Nat.gcd m n`. -/
theorem weightedVvStp_eq_sum_vecBlock_gcd {m n : ℕ} (w : WeightFamily R)
    (x : Fin m → R) (y : Fin n → R) :
    weightedVvStp w x y = ∑ k : Fin (Nat.gcd m n),
      weightedVvStp w (vecBlock (x ∘ Fin.cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n))) k)
        (vecBlock (y ∘ Fin.cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n))) k) :=
  weightedVvStp_eq_sum_vecBlock (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n) w x y
/-- Specialization of `vvStp_eq_sum_vecBlock` to `r = Nat.gcd m n`. -/
theorem vvStp_eq_sum_vecBlock_gcd {m n : ℕ} (x : Fin m → R) (y : Fin n → R) :
    vvStp x y = ∑ k : Fin (Nat.gcd m n),
      vvStp (vecBlock (x ∘ Fin.cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n))) k)
        (vecBlock (y ∘ Fin.cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n))) k) :=
  vvStp_eq_sum_vecBlock (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n) x y
/-- Block multiplication rule for `weightedDkStp` with `r` equal inner blocks. -/
theorem weightedDkStp_matBlock {ℓ μ r a b : ℕ} (rows : Fin ℓ → ℕ) (cols : Fin μ → ℕ)
    (w : WeightFamily R) (A : Matrix (Fin (∑ s, rows s)) (Fin (r * a)) R)
    (B : Matrix (Fin (r * b)) (Fin (∑ t, cols t)) R) (i : Fin ℓ) (j : Fin μ) :
    matBlock rows cols (weightedDkStp w A B) i j = ∑ k : Fin r, weightedDkStp w
      (matBlock rows (fun _ : Fin r ↦ a)
        (A.submatrix id (Fin.cast (by simp : ∑ _ : Fin r, a = r * a))) i k)
      (matBlock (fun _ : Fin r ↦ b) cols
        (B.submatrix (Fin.cast (by simp : ∑ _ : Fin r, b = r * b)) id) k j) := by
  ext u v; rw [matBlock_apply, weightedDkStp_apply_eq_weightedVvStp,
    weightedVvStp_eq_sum_vecBlock_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [weightedDkStp_apply_eq_weightedVvStp]
  have hcard : (Finset.univ.filter (· < k)).card = k.1 := by
    rw [show Finset.univ.filter (· < k) = Finset.Iio k by ext x; simp, Fin.card_Iio]
  have hrow : (matBlock rows (fun _ : Fin r ↦ a)
      (A.submatrix id (Fin.cast (by simp : ∑ _ : Fin r, a = r * a))) i k u) =
      vecBlock (A (blockIndex rows i u)) k := by
    ext c; simp only [matBlock_apply, submatrix_apply, id_eq, vecBlock_apply]
    congr 1; ext; simp [finProdFinEquiv, hcard]; ring
  have hcol : (fun d : Fin b ↦ matBlock (fun _ : Fin r ↦ b) cols
      (B.submatrix (Fin.cast (by simp : ∑ _ : Fin r, b = r * b)) id) k j d v) =
      vecBlock (fun x ↦ B x (blockIndex cols j v)) k := by
    ext d; simp only [matBlock_apply, submatrix_apply, id_eq, vecBlock_apply]
    congr 1; ext; simp [finProdFinEquiv, hcard]; ring
  rw [hrow, hcol]
/-- Block multiplication rule for `dkStp` with `r` equal inner blocks. -/
theorem dkStp_matBlock {ℓ μ r a b : ℕ} (rows : Fin ℓ → ℕ) (cols : Fin μ → ℕ)
    (A : Matrix (Fin (∑ s, rows s)) (Fin (r * a)) R)
    (B : Matrix (Fin (r * b)) (Fin (∑ t, cols t)) R) (i : Fin ℓ) (j : Fin μ) :
    matBlock rows cols (dkStp A B) i j = ∑ k : Fin r, dkStp
      (matBlock rows (fun _ : Fin r ↦ a)
        (A.submatrix id (Fin.cast (by simp : ∑ _ : Fin r, a = r * a))) i k)
      (matBlock (fun _ : Fin r ↦ b) cols
        (B.submatrix (Fin.cast (by simp : ∑ _ : Fin r, b = r * b)) id) k j) := by
  simp only [dkStp_def]
  exact weightedDkStp_matBlock rows cols (onesWeightFamily R) A B i j
private lemma weightedDkStp_submatrix_cast {m n n' p p' q : ℕ} (w : WeightFamily R) (hn : n' = n)
    (hp : p' = p) (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    weightedDkStp w (A.submatrix id (Fin.cast hn)) (B.submatrix (Fin.cast hp) id) =
      weightedDkStp w A B := by
  subst hn hp; rfl
/-- Specialization of `weightedDkStp_matBlock` to `r = Nat.gcd n p`. -/
theorem weightedDkStp_matBlock_gcd {ℓ μ n p : ℕ} (rows : Fin ℓ → ℕ) (cols : Fin μ → ℕ)
    (w : WeightFamily R) (A : Matrix (Fin (∑ s, rows s)) (Fin n) R)
    (B : Matrix (Fin p) (Fin (∑ t, cols t)) R) (i : Fin ℓ) (j : Fin μ) :
    matBlock rows cols (weightedDkStp w A B) i j = ∑ k : Fin (Nat.gcd n p), weightedDkStp w
      (matBlock rows (fun _ : Fin (Nat.gcd n p) ↦ n / Nat.gcd n p)
        (A.submatrix id (Fin.cast (by simp [Nat.mul_div_cancel' (Nat.gcd_dvd_left n p)]))) i k)
      (matBlock (fun _ : Fin (Nat.gcd n p) ↦ p / Nat.gcd n p) cols
        (B.submatrix (Fin.cast (by simp [Nat.mul_div_cancel' (Nat.gcd_dvd_right n p)])) id)
        k j) := by
  have hn := Nat.mul_div_cancel' (Nat.gcd_dvd_left n p)
  have hp := Nat.mul_div_cancel' (Nat.gcd_dvd_right n p)
  have h := weightedDkStp_matBlock rows cols w
    (A.submatrix id (Fin.cast hn)) (B.submatrix (Fin.cast hp) id) i j
  rwa [weightedDkStp_submatrix_cast w hn hp A B] at h
/-- Specialization of `dkStp_matBlock` to `r = Nat.gcd n p`. -/
theorem dkStp_matBlock_gcd {ℓ μ n p : ℕ} (rows : Fin ℓ → ℕ) (cols : Fin μ → ℕ)
    (A : Matrix (Fin (∑ s, rows s)) (Fin n) R)
    (B : Matrix (Fin p) (Fin (∑ t, cols t)) R) (i : Fin ℓ) (j : Fin μ) :
    matBlock rows cols (dkStp A B) i j = ∑ k : Fin (Nat.gcd n p), dkStp
      (matBlock rows (fun _ : Fin (Nat.gcd n p) ↦ n / Nat.gcd n p)
        (A.submatrix id (Fin.cast (by simp [Nat.mul_div_cancel' (Nat.gcd_dvd_left n p)]))) i k)
      (matBlock (fun _ : Fin (Nat.gcd n p) ↦ p / Nat.gcd n p) cols
        (B.submatrix (Fin.cast (by simp [Nat.mul_div_cancel' (Nat.gcd_dvd_right n p)])) id)
        k j) := by
  simp only [dkStp_def]
  exact weightedDkStp_matBlock_gcd rows cols (onesWeightFamily R) A B i j
/-- Erratum witness for `\label{p2.312}`: for `n = 3, p = 2, q = 2`, `Nat.gcd p q = 2 ∤ 3`. -/
theorem prop_2_9_gcd_erratum_witness : Nat.gcd 2 2 = 2 ∧ ¬ (Nat.gcd 2 2 ∣ 3) := by decide
private lemma rightVvStp_cex_val (x : Fin 2 → ℤ) (y : Fin 4 → ℤ) :
    rightVvStp x y = x 0 * y 0 + x 1 * y 1 + x 0 * y 2 + x 1 * y 3 := by
  rw [rightVvStp_def, dotProduct]
  change ∑ r : Fin 4, vecKronecker (onesVec 2 ℤ) x r * vecKronecker (onesVec 1 ℤ) y r = _
  rw [Fin.sum_univ_four]
  simp only [vecKronecker_apply, onesVec_apply, one_mul, finProdFinEquiv_symm_apply]; rfl
private lemma rightVvStp_one_two_val (x : Fin 1 → ℤ) (y : Fin 2 → ℤ) :
    rightVvStp x y = x 0 * y 0 + x 0 * y 1 := by
  rw [rightVvStp_def, dotProduct]
  change ∑ r : Fin 2, vecKronecker (onesVec 2 ℤ) x r * vecKronecker (onesVec 1 ℤ) y r = _
  rw [Fin.sum_univ_two]
  simp only [vecKronecker_apply, onesVec_apply, one_mul, finProdFinEquiv_symm_apply]; rfl
/-- Counterexample showing equal-block decomposition fails for `rightVvStp`. -/
theorem exists_rightVvStp_ne_sum_vecBlock :
    ∃ (x : Fin (2 * 1) → ℤ) (y : Fin (2 * 2) → ℤ),
      rightVvStp x y ≠ ∑ k : Fin 2, rightVvStp (vecBlock x k) (vecBlock y k) := by
  let x : Fin (2 * 1) → ℤ := ![1, 0]; let y : Fin (2 * 2) → ℤ := ![1, 0, 1, 0]
  refine ⟨x, y, ?_⟩
  rw [rightVvStp_cex_val, Fin.sum_univ_two, rightVvStp_one_two_val, rightVvStp_one_two_val]
  simp [x, y, finProdFinEquiv]
/-- Counterexample showing block multiplication fails for `rightDkStp`. -/
theorem exists_rightDkStp_matBlock_ne :
    ∃ (A : Matrix (Fin 1) (Fin (2 * 1)) ℤ) (B : Matrix (Fin (2 * 2)) (Fin 1) ℤ),
      rightDkStp A B ≠ ∑ k : Fin 2, rightDkStp
        (matBlock (fun _ : Fin 1 ↦ 1) (fun _ : Fin 2 ↦ 1)
          (A.submatrix (Fin.cast (by simp)) (Fin.cast (by simp))) 0 k)
        (matBlock (fun _ : Fin 2 ↦ 2) (fun _ : Fin 1 ↦ 1)
          (B.submatrix (Fin.cast (by simp)) (Fin.cast (by simp))) k 0) := by
  let A : Matrix (Fin 1) (Fin (2 * 1)) ℤ := Matrix.of fun _ j ↦ (![1, 0] : Fin 2 → ℤ) j
  let B : Matrix (Fin (2 * 2)) (Fin 1) ℤ := Matrix.of fun i _ ↦ (![1, 0, 1, 0] : Fin 4 → ℤ) i
  refine ⟨A, B, fun h ↦ ?_⟩; have h00 := congrFun (congrFun h 0) 0
  rw [rightDkStp_apply_eq_rightVvStp, Matrix.sum_apply, Fin.sum_univ_two,
    rightDkStp_apply_eq_rightVvStp, rightDkStp_apply_eq_rightVvStp, rightVvStp_cex_val,
    rightVvStp_one_two_val, rightVvStp_one_two_val] at h00
  have hc0 : (Finset.univ.filter (fun x : Fin 2 ↦ x = 0)).card = 1 := by decide
  simp [A, B, blockIndex, hc0] at h00
end BlockRule

/-! ### 2. Bridge matrices, bilinear factorizations, and rank/Gram invertibility -/

section BridgeMatrices
variable {m n p q α β : ℕ}
/-- Kronecker row factorization `A ⊗ v^T = A * (I_n ⊗ v^T)`. -/
theorem kroneckerReindex_stpRowMat_eq_mul {R : Type*} [Semiring R]
    (A : Matrix (Fin m) (Fin n) R) (v : Fin α → R) :
    reindex (finCongr (Nat.mul_one m)) (finCongr rfl) (kroneckerReindex A (stpRowMat v)) =
      A * reindex (finCongr (Nat.mul_one n)) (finCongr rfl)
        (kroneckerReindex (1 : Matrix (Fin n) (Fin n) R) (stpRowMat v)) := by
  ext i j; rw [reindex_apply, submatrix_apply, Matrix.mul_apply]
  have hi : (Fin.cast (Nat.mul_one m).symm i).divNat = i := by
    rw [fin_divNat_eq_cast rfl (Nat.mul_one m)]; simp
  have hk : ∀ k : Fin n, (Fin.cast (Nat.mul_one n).symm k).divNat = k := fun k ↦ by
    rw [fin_divNat_eq_cast rfl (Nat.mul_one n)]; simp
  simp [kroneckerReindex_apply, Matrix.one_apply, hi, hk]
/-- Kronecker column factorization `A ⊗ v = (I_m ⊗ v) * A`. -/
theorem kroneckerReindex_stpColMat_eq_mul {R : Type*} [CommSemiring R]
    (A : Matrix (Fin m) (Fin n) R) (v : Fin β → R) :
    reindex (finCongr rfl) (finCongr (Nat.mul_one n)) (kroneckerReindex A (stpColMat v)) =
      reindex (finCongr rfl) (finCongr (Nat.mul_one m))
        (kroneckerReindex (1 : Matrix (Fin m) (Fin m) R) (stpColMat v)) * A := by
  ext i j; rw [reindex_apply, submatrix_apply, Matrix.mul_apply]
  have hj : (Fin.cast (Nat.mul_one n).symm j).divNat = j := by
    rw [fin_divNat_eq_cast rfl (Nat.mul_one n)]; simp
  have hk : ∀ k : Fin m, (Fin.cast (Nat.mul_one m).symm k).divNat = k := fun k ↦ by
    rw [fin_divNat_eq_cast rfl (Nat.mul_one m)]; simp
  simp [kroneckerReindex_apply, Matrix.one_apply, hj, hk, mul_comm]
/-- Weighted left bridge matrix `\Psi^w_{n\times p} = (I_n ⊗ W_{t/n}^T)(I_p ⊗ W_{t/p})`. -/
def weightedBridgeLeft {R : Type*} [Semiring R] (w : WeightFamily R) (n p : ℕ) :
    Matrix (Fin n) (Fin p) R :=
  weightedDkStp w (1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin p) (Fin p) R)
/-- Definitional expansion of `weightedBridgeLeft`. -/
theorem weightedBridgeLeft_def {R : Type*} [Semiring R] (w : WeightFamily R) (n p : ℕ) :
    weightedBridgeLeft w n p =
      weightedDkStp w (1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin p) (Fin p) R) := by rfl
/-- Unweighted left bridge matrix `\Psi_{n\times p}`. -/
def bridgeLeft (n p : ℕ) (R : Type*) [Semiring R] : Matrix (Fin n) (Fin p) R :=
  weightedBridgeLeft (onesWeightFamily R) n p
/-- Definitional expansion of `bridgeLeft`. -/
theorem bridgeLeft_def (n p : ℕ) (R : Type*) [Semiring R] :
    bridgeLeft n p R = weightedBridgeLeft (onesWeightFamily R) n p := by rfl
/-- Weighted right bridge matrix `\Phi^w_{n\times p} = (W_{t/n}^T ⊗ I_n)(W_{t/p} ⊗ I_p)`. -/
def weightedBridgeRight {R : Type*} [Semiring R] (w : WeightFamily R) (n p : ℕ) :
    Matrix (Fin n) (Fin p) R :=
  weightedRightDkStp w (1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin p) (Fin p) R)
/-- Definitional expansion of `weightedBridgeRight`. -/
theorem weightedBridgeRight_def {R : Type*} [Semiring R] (w : WeightFamily R) (n p : ℕ) :
    weightedBridgeRight w n p =
      weightedRightDkStp w (1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin p) (Fin p) R) := by rfl
/-- Unweighted right bridge matrix `\Phi_{n\times p}`. -/
def bridgeRight (n p : ℕ) (R : Type*) [Semiring R] : Matrix (Fin n) (Fin p) R :=
  weightedBridgeRight (onesWeightFamily R) n p
/-- Definitional expansion of `bridgeRight`. -/
theorem bridgeRight_def (n p : ℕ) (R : Type*) [Semiring R] :
    bridgeRight n p R = weightedBridgeRight (onesWeightFamily R) n p := by rfl
@[simp, grind =] theorem weightedBridgeLeft_apply {R : Type*} [Semiring R] (w : WeightFamily R)
    (n p : ℕ) (i : Fin n) (j : Fin p) :
    weightedBridgeLeft w n p i j = ∑ r : Fin (n * (Nat.lcm n p / n)),
      (if r.divNat = i then w.vec (Nat.lcm n p / n) r.modNat else 0) *
        (if (Fin.cast (lcm_mul_div_eq n p) r).divNat = j then
          w.vec (Nat.lcm n p / p) (Fin.cast (lcm_mul_div_eq n p) r).modNat else 0) := by
  rw [weightedBridgeLeft_def, weightedDkStp_apply_eq_weightedVvStp, weightedVvStp_def, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Function.comp_apply, vecKronecker_apply, Matrix.one_apply]
  change (if i = r.divNat then 1 else 0) * w.vec (Nat.lcm n p / n) r.modNat *
      ((if (Fin.cast (lcm_mul_div_eq n p) r).divNat = j then 1 else 0) *
        w.vec (Nat.lcm n p / p) (Fin.cast (lcm_mul_div_eq n p) r).modNat) = _
  split_ifs <;> simp_all
/-- Explicit entry formula for `bridgeLeft` as a filtered cardinality cast to `R`. -/
theorem bridgeLeft_apply_eq_card {R : Type*} [Semiring R] (n p : ℕ) (i : Fin n) (j : Fin p) :
    bridgeLeft n p R i j = ((Finset.univ.filter fun r : Fin (Nat.lcm n p) ↦
      r.1 / (Nat.lcm n p / n) = i.1 ∧ r.1 / (Nat.lcm n p / p) = j.1).card : R) := by
  rw [bridgeLeft_def, weightedBridgeLeft_apply]
  have hn : n * (Nat.lcm n p / n) = Nat.lcm n p := Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)
  rw [← (finCongr hn.symm).sum_comp, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hd1 : (finCongr hn.symm r).divNat = i ↔ r.1 / (Nat.lcm n p / n) = i.1 := by
    simp [Fin.ext_iff, Fin.divNat]
  have hd2 : (Fin.cast (lcm_mul_div_eq n p) (finCongr hn.symm r)).divNat = j ↔
      r.1 / (Nat.lcm n p / p) = j.1 := by simp [Fin.ext_iff, Fin.divNat]
  simp only [onesWeightFamily_vec, onesVec_apply, hd1, hd2]; split_ifs <;> simp_all
@[simp, grind =] theorem weightedBridgeRight_apply {R : Type*} [Semiring R] (w : WeightFamily R)
    (n p : ℕ) (i : Fin n) (j : Fin p) :
    weightedBridgeRight w n p i j = ∑ r : Fin ((Nat.lcm n p / n) * n),
      (if r.modNat = i then w.vec (Nat.lcm n p / n) r.divNat else 0) *
        (if (Fin.cast (lcm_div_mul_eq n p) r).modNat = j then
          w.vec (Nat.lcm n p / p) (Fin.cast (lcm_div_mul_eq n p) r).divNat else 0) := by
  rw [weightedBridgeRight_def, weightedRightDkStp_apply_eq_weightedRightVvStp,
    weightedRightVvStp_def, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Function.comp_apply, vecKronecker_apply, Matrix.one_apply]
  change w.vec (Nat.lcm n p / n) r.divNat * (if i = r.modNat then 1 else 0) *
      (w.vec (Nat.lcm n p / p) (Fin.cast (lcm_div_mul_eq n p) r).divNat *
        (if (Fin.cast (lcm_div_mul_eq n p) r).modNat = j then 1 else 0)) = _
  split_ifs <;> simp_all
private lemma kroneckerReindex_stpRowMat_right_eq_mul {R : Type*} [CommSemiring R]
    (v : Fin α → R) (A : Matrix (Fin m) (Fin n) R) :
    reindex (finCongr (Nat.one_mul m)) (finCongr rfl) (kroneckerReindex (stpRowMat v) A) =
      A * reindex (finCongr (Nat.one_mul n)) (finCongr rfl)
        (kroneckerReindex (stpRowMat v) (1 : Matrix (Fin n) (Fin n) R)) := by
  ext i j; rw [reindex_apply, submatrix_apply, Matrix.mul_apply]
  have hi : (Fin.cast (Nat.one_mul m).symm i).modNat = i := by
    rw [fin_modNat_eq_cast (Nat.one_mul m)]; simp
  have hk : ∀ k : Fin n, (Fin.cast (Nat.one_mul n).symm k).modNat = k := fun k ↦ by
    rw [fin_modNat_eq_cast (Nat.one_mul n)]; simp
  simp [kroneckerReindex_apply, Matrix.one_apply, hi, hk, mul_comm]
private lemma kroneckerReindex_stpColMat_right_eq_mul {R : Type*} [Semiring R]
    (v : Fin β → R) (A : Matrix (Fin m) (Fin n) R) :
    reindex (finCongr rfl) (finCongr (Nat.one_mul n)) (kroneckerReindex (stpColMat v) A) =
      reindex (finCongr rfl) (finCongr (Nat.one_mul m))
        (kroneckerReindex (stpColMat v) (1 : Matrix (Fin m) (Fin m) R)) * A := by
  ext i j; rw [reindex_apply, submatrix_apply, Matrix.mul_apply]
  have hj : (Fin.cast (Nat.one_mul n).symm j).modNat = j := by
    rw [fin_modNat_eq_cast (Nat.one_mul n)]; simp
  have hk : ∀ k : Fin m, (Fin.cast (Nat.one_mul m).symm k).modNat = k := fun k ↦ by
    rw [fin_modNat_eq_cast (Nat.one_mul m)]; simp
  simp [kroneckerReindex_apply, Matrix.one_apply, hj, hk]
private lemma reindex_mul_submatrix {R : Type*} [Semiring R] {a a' b b' c c' : ℕ}
    (ha : a = a') (hb : b = b') (hc : c = c')
    (M : Matrix (Fin a) (Fin b) R) (N : Matrix (Fin b') (Fin c) R) :
    reindex (finCongr ha) (finCongr hc) (M * N.submatrix (Fin.cast hb) id) =
      reindex (finCongr ha) (finCongr rfl) M *
        (reindex (finCongr rfl) (finCongr hc) N).submatrix (Fin.cast hb) id := by
  subst ha hb hc; ext i j; simp [Matrix.mul_apply]
private lemma submatrix_cast_mul {R : Type*} [Semiring R] {a b c d : ℕ} (h : a = b)
    (M : Matrix (Fin b) (Fin c) R) (N : Matrix (Fin c) (Fin d) R) :
    (M * N).submatrix (Fin.cast h) id = M.submatrix (Fin.cast h) id * N := by
  ext i j; simp [Matrix.mul_apply]
section BridgeFactorizations
variable {R : Type*} [CommSemiring R] (w : WeightFamily R)
variable (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R)
/-- Bridge factorization `weightedDkStp w A B = A * weightedBridgeLeft w n p * B`. -/
theorem weightedDkStp_eq_mul_weightedBridgeLeft_mul :
    weightedDkStp w A B = A * weightedBridgeLeft w n p * B := by
  rw [weightedDkStp_def, weightedBridgeLeft_def, weightedDkStp_def, reindex_mul_submatrix,
    reindex_mul_submatrix, kroneckerReindex_stpRowMat_eq_mul, kroneckerReindex_stpColMat_eq_mul,
    submatrix_cast_mul]; simp only [Matrix.mul_assoc]
/-- Bridge factorization `dkStp A B = A * bridgeLeft n p R * B`. -/
theorem dkStp_eq_mul_bridgeLeft_mul : dkStp A B = A * bridgeLeft n p R * B := by
  rw [dkStp_def, bridgeLeft_def]
  exact weightedDkStp_eq_mul_weightedBridgeLeft_mul (onesWeightFamily R) A B
/-- Bridge factorization `weightedRightDkStp w A B = A * weightedBridgeRight w n p * B`. -/
theorem weightedRightDkStp_eq_mul_weightedBridgeRight_mul :
    weightedRightDkStp w A B = A * weightedBridgeRight w n p * B := by
  rw [weightedRightDkStp_def, weightedBridgeRight_def, weightedRightDkStp_def,
    reindex_mul_submatrix, reindex_mul_submatrix, kroneckerReindex_stpRowMat_right_eq_mul,
    kroneckerReindex_stpColMat_right_eq_mul, submatrix_cast_mul]; simp only [Matrix.mul_assoc]
/-- Bridge factorization `rightDkStp A B = A * bridgeRight n p R * B`. -/
theorem rightDkStp_eq_mul_bridgeRight_mul : rightDkStp A B = A * bridgeRight n p R * B := by
  rw [rightDkStp_def, bridgeRight_def]
  exact weightedRightDkStp_eq_mul_weightedBridgeRight_mul (onesWeightFamily R) A B
/-- Vector factorization `weightedDkStpVec w A x = (A * weightedBridgeLeft w n p) *ᵥ x`. -/
theorem weightedDkStpVec_eq_mulVec (x : Fin p → R) :
    weightedDkStpVec w A x = (A * weightedBridgeLeft w n p) *ᵥ x := by
  ext i; rw [weightedDkStpVec_apply, weightedDkStp_eq_mul_weightedBridgeLeft_mul,
    Matrix.mul_apply, mulVec, dotProduct]; simp
/-- Vector factorization `dkStpVec A x = (A * bridgeLeft n p R) *ᵥ x`. -/
theorem dkStpVec_eq_mulVec (x : Fin p → R) : dkStpVec A x = (A * bridgeLeft n p R) *ᵥ x := by
  rw [dkStpVec_def, bridgeLeft_def]
  exact weightedDkStpVec_eq_mulVec (onesWeightFamily R) A x
/-- Vector factorization `weightedRightDkStpVec w A x = (A * weightedBridgeRight w n p) *ᵥ x`. -/
theorem weightedRightDkStpVec_eq_mulVec (x : Fin p → R) :
    weightedRightDkStpVec w A x = (A * weightedBridgeRight w n p) *ᵥ x := by
  ext i; rw [weightedRightDkStpVec_apply, weightedRightDkStp_eq_mul_weightedBridgeRight_mul,
    Matrix.mul_apply, mulVec, dotProduct]; simp
/-- Vector factorization `rightDkStpVec A x = (A * bridgeRight n p R) *ᵥ x`. -/
theorem rightDkStpVec_eq_mulVec (x : Fin p → R) :
    rightDkStpVec A x = (A * bridgeRight n p R) *ᵥ x := by
  rw [rightDkStpVec_def, bridgeRight_def]
  exact weightedRightDkStpVec_eq_mulVec (onesWeightFamily R) A x
end BridgeFactorizations
/-- Bridge identity `weightedBridgeLeft w n n = 1` for `n ≠ 0`. -/
theorem weightedBridgeLeft_self {R : Type*} [Semiring R] (w : WeightFamily R) (n : ℕ) [NeZero n] :
    weightedBridgeLeft w n n = 1 := by
  have h1 := lcm_div_self n; have hn : n = n * (Nat.lcm n n / n) := by rw [h1, mul_one]
  ext i j; rw [weightedBridgeLeft_apply, ← (finCongr hn).sum_comp]
  have hd : ∀ k : Fin n, (finCongr hn k).divNat = k := fun k ↦ by
    change (Fin.cast hn k).divNat = k; rw [fin_divNat_eq_cast h1 hn.symm]; simp
  have hd' : ∀ k : Fin n, (Fin.cast (lcm_mul_div_eq n n) (finCongr hn k)).divNat = k := fun k ↦ by
    change (Fin.cast _ (Fin.cast hn k)).divNat = k; rw [fin_divNat_eq_cast h1 hn.symm]; simp
  have hw : ∀ t : Fin (Nat.lcm n n / n), w.vec (Nat.lcm n n / n) t = 1 := fun t ↦ by
    rw [← w.vec_cast h1]; exact w.vec_one_apply _
  simp only [hd, hd', hw]; rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply]
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim
/-- Bridge identity `bridgeLeft n n R = 1` for `n ≠ 0`. -/
theorem bridgeLeft_self (n : ℕ) [NeZero n] (R : Type*) [Semiring R] : bridgeLeft n n R = 1 :=
  weightedBridgeLeft_self (onesWeightFamily R) n
/-- Bridge identity `weightedBridgeRight w n n = 1` for `n ≠ 0`. -/
theorem weightedBridgeRight_self {R : Type*} [Semiring R] (w : WeightFamily R) (n : ℕ)
    [NeZero n] : weightedBridgeRight w n n = 1 := by
  have h1 := lcm_div_self n; have hn : n = (Nat.lcm n n / n) * n := by rw [h1, one_mul]
  ext i j; rw [weightedBridgeRight_apply, ← (finCongr hn).sum_comp]
  have hm : ∀ k : Fin n, (finCongr hn k).modNat = k := fun k ↦ by
    change (Fin.cast hn k).modNat = k; rw [fin_modNat_eq_cast hn.symm]; simp
  have hm' : ∀ k : Fin n, (Fin.cast (lcm_div_mul_eq n n) (finCongr hn k)).modNat = k := fun k ↦ by
    change (Fin.cast _ (Fin.cast hn k)).modNat = k; rw [fin_modNat_eq_cast hn.symm]; simp
  have hw : ∀ t : Fin (Nat.lcm n n / n), w.vec (Nat.lcm n n / n) t = 1 := fun t ↦ by
    rw [← w.vec_cast h1]; exact w.vec_one_apply _
  simp only [hm, hm', hw]; rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply]
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim
/-- Bridge identity `bridgeRight n n R = 1` for `n ≠ 0`. -/
theorem bridgeRight_self (n : ℕ) [NeZero n] (R : Type*) [Semiring R] : bridgeRight n n R = 1 :=
  weightedBridgeRight_self (onesWeightFamily R) n
section Prop26
variable {R : Type*} [CommSemiring R] (w : WeightFamily R)
/-- Dimension-matching reduction `weightedDkStp w A B = A * B`. -/
theorem weightedDkStp_eq_mul [NeZero n] (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin n) (Fin q) R) : weightedDkStp w A B = A * B := by
  rw [weightedDkStp_eq_mul_weightedBridgeLeft_mul, weightedBridgeLeft_self, Matrix.mul_one]
/-- Dimension-matching reduction `dkStp A B = A * B`. -/
theorem dkStp_eq_mul [NeZero n] (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin q) R) :
    dkStp A B = A * B := by
  rw [dkStp_def]; exact weightedDkStp_eq_mul (onesWeightFamily R) A B
/-- Dimension-matching reduction `weightedRightDkStp w A B = A * B`. -/
theorem weightedRightDkStp_eq_mul [NeZero n] (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin n) (Fin q) R) : weightedRightDkStp w A B = A * B := by
  rw [weightedRightDkStp_eq_mul_weightedBridgeRight_mul, weightedBridgeRight_self, Matrix.mul_one]
/-- Dimension-matching reduction `rightDkStp A B = A * B`. -/
theorem rightDkStp_eq_mul [NeZero n] (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin q) R) :
    rightDkStp A B = A * B := by
  rw [rightDkStp_def]; exact weightedRightDkStp_eq_mul (onesWeightFamily R) A B
@[simp, grind =] theorem transpose_weightedBridgeLeft (α β : ℕ) :
    (weightedBridgeLeft w α β)ᵀ = weightedBridgeLeft w β α := by
  have heq : β * (Nat.lcm β α / β) = α * (Nat.lcm α β / α) := by
    rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left β α), Nat.mul_div_cancel' (Nat.dvd_lcm_left α β),
      Nat.lcm_comm]
  have hα : Nat.lcm β α / α = Nat.lcm α β / α := by rw [Nat.lcm_comm]
  have hβ : Nat.lcm β α / β = Nat.lcm α β / β := by rw [Nat.lcm_comm]
  ext i j; rw [transpose_apply, weightedBridgeLeft_apply, weightedBridgeLeft_apply,
    ← (finCongr heq).sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hd1 : (finCongr heq r).divNat = (Fin.cast (lcm_mul_div_eq β α) r).divNat := by
    ext; simp [Fin.divNat, hα]
  have hd2 : (Fin.cast (lcm_mul_div_eq α β) (finCongr heq r)).divNat = r.divNat := by
    ext; simp [Fin.divNat, hβ]
  have hm1 : (finCongr heq r).modNat = Fin.cast hα (Fin.cast (lcm_mul_div_eq β α) r).modNat := by
    ext; simp [Fin.modNat, hα]
  have hm2 : (Fin.cast (lcm_mul_div_eq α β) (finCongr heq r)).modNat = Fin.cast hβ r.modNat := by
    ext; simp [Fin.modNat, hβ]
  rw [hd1, hd2, hm1, hm2, w.vec_cast hα, w.vec_cast hβ, mul_comm]
@[simp, grind =] theorem transpose_bridgeLeft (α β : ℕ) :
    (bridgeLeft α β R)ᵀ = bridgeLeft β α R := transpose_weightedBridgeLeft (onesWeightFamily R) α β
@[simp, grind =] theorem transpose_weightedBridgeRight (α β : ℕ) :
    (weightedBridgeRight w α β)ᵀ = weightedBridgeRight w β α := by
  have heq : (Nat.lcm β α / β) * β = (Nat.lcm α β / α) * α := by
    rw [Nat.div_mul_cancel (Nat.dvd_lcm_left β α), Nat.div_mul_cancel (Nat.dvd_lcm_left α β),
      Nat.lcm_comm]
  have hα : Nat.lcm β α / α = Nat.lcm α β / α := by rw [Nat.lcm_comm]
  have hβ : Nat.lcm β α / β = Nat.lcm α β / β := by rw [Nat.lcm_comm]
  ext i j; rw [transpose_apply, weightedBridgeRight_apply, weightedBridgeRight_apply,
    ← (finCongr heq).sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hm1 : (finCongr heq r).modNat = (Fin.cast (lcm_div_mul_eq β α) r).modNat := by
    ext; simp [Fin.modNat]
  have hm2 : (Fin.cast (lcm_div_mul_eq α β) (finCongr heq r)).modNat = r.modNat := by
    ext; simp [Fin.modNat]
  have hd1 : (finCongr heq r).divNat = Fin.cast hα (Fin.cast (lcm_div_mul_eq β α) r).divNat := by
    ext; simp [Fin.divNat]
  have hd2 : (Fin.cast (lcm_div_mul_eq α β) (finCongr heq r)).divNat = Fin.cast hβ r.divNat := by
    ext; simp [Fin.divNat]
  rw [hm1, hm2, hd1, hd2, w.vec_cast hα, w.vec_cast hβ, mul_comm]
@[simp, grind =] theorem transpose_bridgeRight (α β : ℕ) :
    (bridgeRight α β R)ᵀ = bridgeRight β α R :=
  transpose_weightedBridgeRight (onesWeightFamily R) α β
@[simp, grind =] theorem transpose_weightedDkStp (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin q) R) : (weightedDkStp w A B)ᵀ = weightedDkStp w Bᵀ Aᵀ := by
  rw [weightedDkStp_eq_mul_weightedBridgeLeft_mul, weightedDkStp_eq_mul_weightedBridgeLeft_mul,
    transpose_mul, transpose_mul, transpose_weightedBridgeLeft, Matrix.mul_assoc]
@[simp, grind =] theorem transpose_dkStp (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin q) R) : (dkStp A B)ᵀ = dkStp Bᵀ Aᵀ := by
  simp only [dkStp_def]; exact transpose_weightedDkStp (onesWeightFamily R) A B
@[simp, grind =] theorem transpose_weightedRightDkStp (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin q) R) : (weightedRightDkStp w A B)ᵀ = weightedRightDkStp w Bᵀ Aᵀ := by
  rw [weightedRightDkStp_eq_mul_weightedBridgeRight_mul,
    weightedRightDkStp_eq_mul_weightedBridgeRight_mul, transpose_mul, transpose_mul,
    transpose_weightedBridgeRight, Matrix.mul_assoc]
@[simp, grind =] theorem transpose_rightDkStp (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin q) R) : (rightDkStp A B)ᵀ = rightDkStp Bᵀ Aᵀ := by
  simp only [rightDkStp_def]; exact transpose_weightedRightDkStp (onesWeightFamily R) A B
end Prop26
section RankBounds
variable {F : Type*} [Field F] (w : WeightFamily F)
variable (A : Matrix (Fin m) (Fin n) F) (B : Matrix (Fin p) (Fin q) F)
/-- Rank inequality `rank (weightedDkStp w A B) ≤ min (rank A) (rank B)`. -/
theorem rank_weightedDkStp_le : (weightedDkStp w A B).rank ≤ min A.rank B.rank := by
  rw [weightedDkStp_eq_mul_weightedBridgeLeft_mul]
  exact le_min ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _))
    (Matrix.rank_mul_le_right _ _)
/-- Rank inequality `rank (dkStp A B) ≤ min (rank A) (rank B)`. -/
theorem rank_dkStp_le : (dkStp A B).rank ≤ min A.rank B.rank := by
  rw [dkStp_def]; exact rank_weightedDkStp_le (onesWeightFamily F) A B
/-- Rank inequality `rank (weightedRightDkStp w A B) ≤ min (rank A) (rank B)`. -/
theorem rank_weightedRightDkStp_le : (weightedRightDkStp w A B).rank ≤ min A.rank B.rank := by
  rw [weightedRightDkStp_eq_mul_weightedBridgeRight_mul]
  exact le_min ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _))
    (Matrix.rank_mul_le_right _ _)
/-- Rank inequality `rank (rightDkStp A B) ≤ min (rank A) (rank B)`. -/
theorem rank_rightDkStp_le : (rightDkStp A B).rank ≤ min A.rank B.rank := by
  rw [rightDkStp_def]; exact rank_weightedRightDkStp_le (onesWeightFamily F) A B
end RankBounds

/-! ### 3. Full-rank staircase injectivity and Gram-matrix invertibility -/

/-- Entrywise cast compatibility for `bridgeLeft` under any `RingHom`. -/
theorem map_bridgeLeft {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n p : ℕ) :
    (bridgeLeft n p R).map f = bridgeLeft n p S := by
  ext i j; simp [Matrix.map_apply, bridgeLeft_apply_eq_card]
private def staircaseRow (n m : ℕ) [NeZero n] [NeZero m] (j : Fin m) : Fin n :=
  ⟨j.1 * (Nat.lcm n m / m) / (Nat.lcm n m / n), by
    rw [Nat.div_lt_iff_lt_mul (lcm_div_left_pos n m), lcm_mul_div_eq n m]
    exact Nat.mul_lt_mul_of_pos_right j.isLt (lcm_div_right_pos n m)⟩
private lemma bridgeLeft_staircase_zero {R : Type*} [Semiring R] {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m ≤ n) (j l : Fin m) (hjl : j < l) (w : WeightFamily R) :
    weightedBridgeLeft w n m (staircaseRow n m j) l = 0 := by
  set a := Nat.lcm n m / n; set b := Nat.lcm n m / m
  have ha : 0 < a := lcm_div_left_pos n m
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hab : a ≤ b := by have hmul : n * a = m * b := lcm_mul_div_eq n m; nlinarith
  rw [weightedBridgeLeft_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hr1 : r.divNat = staircaseRow n m j
  · by_cases hr2 : (Fin.cast (lcm_mul_div_eq n m) r).divNat = l
    · exfalso
      have h1 : r.1 / a = j.1 * b / a := congrArg Fin.val hr1
      have h2 : r.1 / b = l.1 := congrArg Fin.val hr2
      have hlt : r.1 < (j.1 * b / a + 1) * a := by
        have h' := Nat.lt_mul_div_succ r.1 ha; rw [h1] at h'; linarith
      have hle1 : (j.1 * b / a + 1) * a ≤ j.1 * b + a := by
        have := Nat.div_mul_le_self (j.1 * b) a; linarith
      have hge : l.1 * b ≤ r.1 := by have := Nat.div_mul_le_self r.1 b; rw [h2] at this; exact this
      have hjl' : j.1 + 1 ≤ l.1 := hjl
      nlinarith
    · simp [hr2]
  · simp [hr1]
private lemma staircase_mulVec_eq_zero {F : Type*} [Field F] {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m ≤ n) (w : WeightFamily F)
    (hdiag : ∀ j : Fin m, weightedBridgeLeft w n m (staircaseRow n m j) j ≠ 0) {u : Fin m → F}
    (hu : weightedBridgeLeft w n m *ᵥ u = 0) : u = 0 := by
  suffices ∀ t : ℕ, ∀ (j : Fin m), j.1 = t → u j = 0 by ext j; exact this j.1 j rfl
  intro t; induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro j hj
    have hrow : (weightedBridgeLeft w n m *ᵥ u) (staircaseRow n m j) = 0 := congrFun hu _
    rw [mulVec, dotProduct, Finset.sum_eq_single j] at hrow
    · exact (mul_eq_zero.mp hrow).resolve_left (hdiag j)
    · intro l _ hlj
      rcases lt_or_gt_of_ne hlj with hlt | hgt
      · rw [ih l.1 (hj ▸ hlt) l rfl, mul_zero]
      · rw [bridgeLeft_staircase_zero hmn j l hgt w, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
/-- Trivial kernel of `weightedBridgeLeft w n m` when `m ≤ n` for positive real weights. -/
theorem weightedBridgeLeft_mulVec_eq_zero {w : WeightFamily ℝ} (hw : IsPositiveWeightFamily w)
    {m n : ℕ} [NeZero m] [NeZero n] (hmn : m ≤ n) {u : Fin m → ℝ}
    (hu : weightedBridgeLeft w n m *ᵥ u = 0) : u = 0 :=
  staircase_mulVec_eq_zero hmn w (fun j ↦ ne_of_gt <| by
    have hb := lcm_div_right_pos n m
    let r₀ : Fin (n * (Nat.lcm n m / n)) := ⟨j.1 * (Nat.lcm n m / m),
      by rw [lcm_mul_div_eq n m]; exact Nat.mul_lt_mul_of_pos_right j.isLt hb⟩
    rw [weightedBridgeLeft_apply]
    refine Finset.sum_pos' (fun r _ ↦ ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
    · split_ifs <;> first | exact mul_nonneg (hw.pos _).le (hw.pos _).le | simp
    · have hd1 : r₀.divNat = staircaseRow n m j := by ext; rfl
      have hd2 : (Fin.cast (lcm_mul_div_eq n m) r₀).divNat = j := by
        ext; exact Nat.mul_div_left j.1 hb
      rw [ite_eq_left_iff.mpr fun h ↦ (h hd1).elim, ite_eq_left_iff.mpr fun h ↦ (h hd2).elim]
      exact mul_pos (hw.pos _) (hw.pos _)) hu
/-- Trivial kernel of `bridgeLeft n m F` when `m ≤ n` over any characteristic-zero field `F`. -/
theorem bridgeLeft_mulVec_eq_zero {F : Type*} [Field F] [CharZero F] {m n : ℕ}
    [NeZero m] [NeZero n] (hmn : m ≤ n) {u : Fin m → F} (hu : bridgeLeft n m F *ᵥ u = 0) :
    u = 0 :=
  staircase_mulVec_eq_zero hmn (onesWeightFamily F) (fun j ↦ by
    change bridgeLeft n m F (staircaseRow n m j) j ≠ 0
    rw [bridgeLeft_apply_eq_card]; refine Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ?_).ne'
    have hb := lcm_div_right_pos n m
    have hlt : j.1 * (Nat.lcm n m / m) < Nat.lcm n m :=
      (Nat.mul_lt_mul_of_pos_right j.isLt hb).trans_eq (Nat.mul_div_cancel' (Nat.dvd_lcm_right n m))
    exact ⟨⟨j.1 * (Nat.lcm n m / m), hlt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Nat.mul_div_left j.1 hb⟩⟩) hu
/-- Positive definiteness of `\Psi^w_{m\times n} \Psi^w_{n\times m}` when `m ≤ n`. -/
theorem posDef_weightedBridgeLeft_mul_self_of_le {w : WeightFamily ℝ}
    (hw : IsPositiveWeightFamily w) {m n : ℕ} [NeZero m] [NeZero n] (hmn : m ≤ n) :
    (weightedBridgeLeft w m n * weightedBridgeLeft w n m).PosDef := by
  have hsym : (weightedBridgeLeft w m n * weightedBridgeLeft w n m).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
      transpose_weightedBridgeLeft, transpose_weightedBridgeLeft]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  rw [← transpose_weightedBridgeLeft w n m, star_trivial, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]
  have hne : weightedBridgeLeft w n m *ᵥ x ≠ 0 := fun h0 ↦
    hx (weightedBridgeLeft_mulVec_eq_zero hw hmn h0)
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, (weightedBridgeLeft w n m *ᵥ x) i ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
/-- Invertibility of `weightedBridgeLeft w m n * weightedBridgeLeft w n m` when `m ≤ n`. -/
theorem isUnit_weightedBridgeLeft_mul_self_of_le {w : WeightFamily ℝ}
    (hw : IsPositiveWeightFamily w) {m n : ℕ} [NeZero m] [NeZero n] (hmn : m ≤ n) :
    IsUnit (weightedBridgeLeft w m n * weightedBridgeLeft w n m) :=
  (isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (posDef_weightedBridgeLeft_mul_self_of_le hw hmn).det_pos.ne')
/-- Positive determinant of `\Psi_{m\times n} \Psi_{n\times m}` over `ℤ` when `m ≤ n`. -/
theorem det_bridgeLeft_mul_self_pos_int {m n : ℕ} [NeZero m] [NeZero n] (hmn : m ≤ n) :
    0 < (bridgeLeft m n ℤ * bridgeLeft n m ℤ).det := by
  have hreal : 0 < (bridgeLeft m n ℝ * bridgeLeft n m ℝ).det :=
    (posDef_weightedBridgeLeft_mul_self_of_le
      ((isPositiveWeightFamily_iff _).mpr fun _ _ ↦ by simp) hmn).det_pos
  have hcast : ((bridgeLeft m n ℤ * bridgeLeft n m ℤ).det : ℝ) =
      (bridgeLeft m n ℝ * bridgeLeft n m ℝ).det := by
    simpa only [eq_intCast, RingHom.mapMatrix_apply, Matrix.map_mul, map_bridgeLeft] using
      (Int.castRingHom ℝ).map_det (bridgeLeft m n ℤ * bridgeLeft n m ℤ)
  exact_mod_cast hcast.symm ▸ hreal
/-- Invertibility of `\Psi_{m\times n} \Psi_{n\times m}` when `m ≤ n` over any characteristic-zero
field `F`. -/
theorem isUnit_bridgeLeft_mul_self_of_le {F : Type*} [Field F] [CharZero F] {m n : ℕ}
    [NeZero m] [NeZero n] (hmn : m ≤ n) : IsUnit (bridgeLeft m n F * bridgeLeft n m F) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hcast : ((bridgeLeft m n ℤ * bridgeLeft n m ℤ).det : F) =
      (bridgeLeft m n F * bridgeLeft n m F).det := by
    simpa only [eq_intCast, RingHom.mapMatrix_apply, Matrix.map_mul, map_bridgeLeft] using
      (Int.castRingHom F).map_det (bridgeLeft m n ℤ * bridgeLeft n m ℤ)
  rw [← hcast]; exact Int.cast_ne_zero.mpr (det_bridgeLeft_mul_self_pos_int hmn).ne'
/-- Symmetric invertibility of `\Psi_{n\times m} \Psi_{m\times n}` when `n ≤ m`. -/
theorem isUnit_bridgeLeft_mul_self_of_ge {F : Type*} [Field F] [CharZero F] {m n : ℕ}
    [NeZero m] [NeZero n] (hnm : n ≤ m) :
    IsUnit (bridgeLeft n m F * bridgeLeft m n F) := isUnit_bridgeLeft_mul_self_of_le hnm
private lemma rank_eq_min_of_gram_isUnit {F : Type*} [Field F] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) F) (N : Matrix (Fin m) (Fin n) F)
    (h1 : m ≤ n → IsUnit (N * M)) (h2 : n ≤ m → IsUnit (M * N)) : M.rank = min n m := by
  apply le_antisymm (le_min (Matrix.rank_le_height M) (Matrix.rank_le_width M))
  rcases le_total m n with hmn | hnm
  · rw [min_eq_right hmn]
    have hcard := Matrix.rank_of_isUnit _ (h1 hmn); rw [Fintype.card_fin] at hcard
    exact hcard.symm.trans_le (Matrix.rank_mul_le_right _ _)
  · rw [min_eq_left hnm]
    have hcard := Matrix.rank_of_isUnit _ (h2 hnm); rw [Fintype.card_fin] at hcard
    exact hcard.symm.trans_le (Matrix.rank_mul_le_left _ _)
/-- Full rank `Matrix.rank (bridgeLeft n m F) = min n m` over characteristic-zero fields. -/
theorem rank_bridgeLeft {F : Type*} [Field F] [CharZero F] (n m : ℕ) [NeZero n] [NeZero m] :
    (bridgeLeft n m F).rank = min n m :=
  rank_eq_min_of_gram_isUnit (bridgeLeft n m F) (bridgeLeft m n F)
    (isUnit_bridgeLeft_mul_self_of_le (F := F)) (isUnit_bridgeLeft_mul_self_of_le (F := F))
/-- Full rank `Matrix.rank (weightedBridgeLeft w n m) = min n m` for any positive real weights. -/
theorem rank_weightedBridgeLeft {w : WeightFamily ℝ} (hw : IsPositiveWeightFamily w)
    (n m : ℕ) [NeZero n] [NeZero m] : (weightedBridgeLeft w n m).rank = min n m :=
  rank_eq_min_of_gram_isUnit (weightedBridgeLeft w n m) (weightedBridgeLeft w m n)
    (isUnit_weightedBridgeLeft_mul_self_of_le hw) (isUnit_weightedBridgeLeft_mul_self_of_le hw)
end BridgeMatrices

end Papers.arxiv_2305_19794
