module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Bertolace, Konstantinos Gatsis,
   Kostas Margellos, "Homomorphically encrypted gradient descent algorithms for quadratic
   programming", arXiv:2309.01559, https://arxiv.org/abs/2309.01559. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2309_01559.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homomorphic Linear Transformations and Matrix Multiplication (`LinTrans` and `MMult`)

Formalizes Section IV-B of Bertolace, Gatsis, and Margellos (`arXiv:2309.01559`,
`main.tex:338-358, 368-421`), including:

- **Algorithm 3 (`algo:HaleviShoup`, `main.tex:342-356`)**: `diagVec`, `linTrans`, exact
  homomorphic decryption `dec_linTrans`, and multiplicative depth `1 ⊙` (`leveled_linTrans_depths`).
- **Permutation matrices `V_k(a)` and `W_k(a)` (`main.tex:375-388`)**: explicit definitions
  `permMatV`, `permMatW`, bijective permutation structure (`permEquivV`, `permEquivW`), exact
  factorization `permMatV = jklsV * jklsUSigma` and `permMatW = jklsW * jklsUTau`, and exact
  `k`-independent nonzero diagonal support sizes (`2 d - 1` for `V_k`, `d` for `W_k`).
- **Algorithm 4 (`algo:MMult`, `main.tex:405-421`)**: `mmult`, exact homomorphic matrix
  multiplication `dec_mmult` (`a • (A * B)`), matrix-vector specialization
  `dec_mmult_replicateCol`, and exact multiplicative depth `1 • + 1 ⊙` with `2` relinearization
  levels (`leveled_mmult_depths`).
- **Table 2 (`tbl:HaleviShoup`, `main.tex:391-403`)**: comparison against `jklsMMult`
  (`1 • + 2 ⊙` and `3` relinearization levels), proving the exact reduction of `1 ⊙` multiplication
  depth and `1` relinearization level.
-/

public section

namespace Papers.arxiv_2309_01559

open Matrix

/-! ### Algorithm 3: Halevi–Shoup Diagonal Linear Transformation (`LinTrans`) -/

section HaleviShoup

/-- The `l`-th cyclic diagonal of an `m × m` matrix `U`:
`(diagVec U l)_r = U_{r, (r + l) mod m}` (`main.tex:340, 348-350`). -/
def diagVec {R : Type*} {m : ℕ} (U : Matrix (Fin m) (Fin m) R) (l : Fin m) : Fin m → R :=
  fun r ↦ U r ⟨(r.1 + l.1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos r).ne')⟩

/-- **Algorithm 3 (`algo:HaleviShoup`, `main.tex:342-356`)**: Halevi–Shoup `LinTrans(c, U)`
evaluating a plaintext linear transformation `U` on an encrypted vector `c` via diagonal encoding,
cyclic rotations, plaintext-ciphertext multiplications `⊙`, additions `⊕`, and relinearization. -/
def linTrans {R : Type*} [CommRing R] {m : ℕ} {C : Type*}
    (H : SimdHEAlgebra R m C) (c : C) (U : Matrix (Fin m) (Fin m) R) : C :=
  match m with
  | 0 => H.zero
  | n + 1 =>
    let init := H.pmul (diagVec U ⟨0, Nat.succ_pos n⟩) c
    let acc := (List.finRange n).foldl
      (fun s (k : Fin n) ↦
        H.add s (H.pmul (diagVec U k.succ) (H.rot c k.succ.1)))
      init
    H.relin acc

private lemma dec_foldl_add {R : Type*} [CommRing R] {m : ℕ} {C : Type*} {α : Type*}
    (H : SimdHEAlgebra R m C) (f : α → C) (L : List α) (init : C) :
    H.dec (L.foldl (fun s a ↦ H.add s (f a)) init) =
      H.dec init + (L.map (fun a ↦ H.dec (f a))).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, H.dec_add, add_assoc]

/-- Exact functional correctness of **Algorithm 3 (`LinTrans`)**: decrypting `linTrans H c U`
produces the exact matrix-vector product `U *ᵥ H.dec c` (`main.tex:340-356`). -/
theorem dec_linTrans {R : Type*} [CommRing R] {m : ℕ} {C : Type*}
    (H : SimdHEAlgebra R m C) (c : C) (U : Matrix (Fin m) (Fin m) R) :
    H.dec (linTrans H c U) = U *ᵥ H.dec c := by
  cases m with
  | zero =>
    ext r
    exact Fin.elim0 r
  | succ n =>
    simp only [linTrans, H.dec_relin]
    rw [dec_foldl_add]
    have hsum_fin : H.dec (H.pmul (diagVec U ⟨0, Nat.succ_pos n⟩) c) +
        ((List.finRange n).map
          (fun k : Fin n ↦ H.dec (H.pmul (diagVec U k.succ) (H.rot c k.succ.1)))).sum =
        ∑ l : Fin (n + 1), diagVec U l * rotVec l.1 (H.dec c) := by
      rw [Fin.sum_univ_succ]
      simp only [H.dec_pmul, H.dec_rot, rotVec_zero, Fin.val_zero]
      congr 1
    rw [hsum_fin]
    ext r
    simp only [Finset.sum_apply, Pi.mul_apply, diagVec, rotVec_apply, mulVec, dotProduct]
    let e : Fin (n + 1) ≃ Fin (n + 1) :=
      { toFun := fun l ↦ ⟨(r.1 + l.1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
        invFun := fun j ↦ ⟨(j.1 + (n + 1 - r.1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
        left_inv := fun l ↦ by
          apply Fin.ext
          dsimp only
          have hr : r.1 < n + 1 := r.2
          have hl : l.1 < n + 1 := l.2
          rw [Nat.mod_add_mod]
          have h1 : r.1 + l.1 + (n + 1 - r.1) = l.1 + (n + 1) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hl]
        right_inv := fun j ↦ by
          apply Fin.ext
          dsimp only
          have hr : r.1 < n + 1 := r.2
          have hj : j.1 < n + 1 := j.2
          rw [Nat.add_mod_mod]
          have h1 : r.1 + (j.1 + (n + 1 - r.1)) = j.1 + (n + 1) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj] }
    exact Fintype.sum_equiv e
      (fun l ↦ U r (e l) * H.dec c (e l))
      (fun j ↦ U r j * H.dec c j)
      (fun _ ↦ rfl)

private lemma leveled_foldl_add_const_depth {R : Type*} [CommRing R] {m : ℕ} {α : Type*}
    (f : α → LeveledCipher R m) (L : List α) (init : LeveledCipher R m)
    {dc dp dm dr : ℕ}
    (hinit : init.ccMulDepth = dc ∧ init.pcMulDepth = dp ∧ init.mulDepth = dm ∧
      init.relinDepth = dr)
    (hf : ∀ a ∈ L, (f a).ccMulDepth = dc ∧ (f a).pcMulDepth = dp ∧ (f a).mulDepth = dm ∧
      (f a).relinDepth = dr) :
    let res := L.foldl (fun s a ↦ (leveledSimd R m).add s (f a)) init
    res.ccMulDepth = dc ∧ res.pcMulDepth = dp ∧ res.mulDepth = dm ∧ res.relinDepth = dr := by
  induction L generalizing init with
  | nil => exact hinit
  | cons a tl ih =>
    simp only [List.foldl_cons]
    have ha := hf a (List.mem_cons_self ..)
    refine ih _ ?_ (fun b hb ↦ hf b (List.mem_cons_of_mem a hb))
    simp only [leveledSimd_add_ccMulDepth, leveledSimd_add_pcMulDepth, leveledSimd_add_mulDepth,
      leveledSimd_add_relinDepth, hinit.1, hinit.2.1, hinit.2.2.1, hinit.2.2.2,
      ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, max_self, and_self]

/-- Exact multiplicative and relinearization depth of **Algorithm 3 (`LinTrans`)** on
`LeveledCipher`: `0 • + 1 ⊙` (`mulDepth + 1`) and `1` relinearization (`main.tex:342-356, 397`). -/
theorem leveled_linTrans_depths {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m)
    (c : LeveledCipher R m) (U : Matrix (Fin m) (Fin m) R) :
    let out := linTrans (leveledSimd R m) c U
    out.ccMulDepth = c.ccMulDepth ∧
      out.pcMulDepth = c.pcMulDepth + 1 ∧
      out.mulDepth = c.mulDepth + 1 ∧
      out.relinDepth = c.relinDepth + 1 := by
  cases m with
  | zero => exact absurd hm (Nat.lt_irrefl 0)
  | succ n =>
    simp only [linTrans, leveledSimd_relin_ccMulDepth, leveledSimd_relin_pcMulDepth,
      leveledSimd_relin_mulDepth, leveledSimd_relin_relinDepth]
    have hfold := leveled_foldl_add_const_depth
      (f := fun k : Fin n ↦
        (leveledSimd R (n + 1)).pmul (diagVec U k.succ) ((leveledSimd R (n + 1)).rot c k.succ.1))
      (L := List.finRange n)
      (init := (leveledSimd R (n + 1)).pmul (diagVec U ⟨0, Nat.succ_pos n⟩) c)
      (dc := c.ccMulDepth) (dp := c.pcMulDepth + 1) (dm := c.mulDepth + 1) (dr := c.relinDepth)
      (by simp)
      (fun _ _ ↦ by simp)
    exact ⟨hfold.1, hfold.2.1, hfold.2.2.1, by rw [hfold.2.2.2]⟩

end HaleviShoup

/-! ### Permutation Matrices `V_k`, `W_k`, JKLS Factorization, and Diagonal Sparsity -/

section PermMatrices

/-- Permutation matrix `V_k(a)` (`main.tex:375-380, 412`): entry `(d * i + j, l)` equals `a` if
`l = d * i + (i + j + k) mod d`, and `0` otherwise. -/
def permMatV (R : Type*) [Zero R] (d : ℕ) (k : Fin d) (a : R) :
    Matrix (Fin (d * d)) (Fin (d * d)) R :=
  Matrix.of fun r l ↦
    if l.1 = d * (r.1 / d) + (r.1 / d + r.1 % d + k.1) % d then a else 0

/-- Permutation matrix `W_k(a)` (`main.tex:381-386, 413`): entry `(d * i + j, l)` equals `a` if
`l = d * ((i + j + k) mod d) + j`, and `0` otherwise. -/
def permMatW (R : Type*) [Zero R] (d : ℕ) (k : Fin d) (a : R) :
    Matrix (Fin (d * d)) (Fin (d * d)) R :=
  Matrix.of fun r l ↦
    if l.1 = d * ((r.1 / d + r.1 % d + k.1) % d) + r.1 % d then a else 0

/-- Entry formula for `permMatV` at row `d * i + j` and column `l` (`main.tex:375-380`). -/
theorem permMatV_apply {R : Type*} [Zero R] {d : ℕ} (k : Fin d) (a : R)
    (i j : Fin d) (l : Fin (d * d)) :
    permMatV R d k a ⟨d * i.1 + j.1, rowMajorIdx_lt i j⟩ l =
      if l.1 = d * i.1 + (i.1 + j.1 + k.1) % d then a else 0 := by
  have hd : 0 < d := Nat.pos_of_ne_zero (Fin.pos i).ne'
  simp only [permMatV, Matrix.of_apply, Nat.mul_add_div hd, Nat.div_eq_of_lt j.2, add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]

/-- Entry formula for `permMatW` at row `d * i + j` and column `l` (`main.tex:381-386`). -/
theorem permMatW_apply {R : Type*} [Zero R] {d : ℕ} (k : Fin d) (a : R)
    (i j : Fin d) (l : Fin (d * d)) :
    permMatW R d k a ⟨d * i.1 + j.1, rowMajorIdx_lt i j⟩ l =
      if l.1 = d * ((i.1 + j.1 + k.1) % d) + j.1 then a else 0 := by
  have hd : 0 < d := Nat.pos_of_ne_zero (Fin.pos i).ne'
  simp only [permMatW, Matrix.of_apply, Nat.mul_add_div hd, Nat.div_eq_of_lt j.2, add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]

/-- Explicit underlying permutation on `Fin (d * d)` realized by `permMatV R d k 1`:
`d * i + j ↦ d * i + (i + j + k) mod d`. -/
def permEquivV (d : ℕ) (k : Fin d) : Equiv.Perm (Fin (d * d)) :=
  have hd : 0 < d := Nat.pos_of_ne_zero (Fin.pos k).ne'
  { toFun := fun r ↦
      ⟨d * (r.1 / d) + (r.1 / d + r.1 % d + k.1) % d,
        rowMajorIdx_lt ⟨r.1 / d, (Nat.div_lt_iff_lt_mul hd).mpr r.2⟩
          ⟨(r.1 / d + r.1 % d + k.1) % d, Nat.mod_lt _ hd⟩⟩
    invFun := fun l ↦
      ⟨d * (l.1 / d) + (l.1 % d + (d - l.1 / d) + (d - k.1)) % d,
        rowMajorIdx_lt ⟨l.1 / d, (Nat.div_lt_iff_lt_mul hd).mpr l.2⟩
          ⟨(l.1 % d + (d - l.1 / d) + (d - k.1)) % d, Nat.mod_lt _ hd⟩⟩
    left_inv := fun r ↦ by
      apply Fin.ext
      dsimp only
      have hi : r.1 / d < d := (Nat.div_lt_iff_lt_mul hd).mpr r.2
      have hj : r.1 % d < d := Nat.mod_lt r.1 hd
      have hk : k.1 < d := k.2
      have hm : (r.1 / d + r.1 % d + k.1) % d < d := Nat.mod_lt _ hd
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hm, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
      have hmod : ((r.1 / d + r.1 % d + k.1) % d + (d - r.1 / d) + (d - k.1)) % d = r.1 % d := by
        rw [Nat.add_assoc, Nat.mod_add_mod]
        have hsum : r.1 / d + r.1 % d + k.1 + (d - r.1 / d + (d - k.1)) = r.1 % d + 2 * d := by
          omega
        rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      rw [hmod]
      exact Nat.div_add_mod r.1 d
    right_inv := fun l ↦ by
      apply Fin.ext
      dsimp only
      have hi : l.1 / d < d := (Nat.div_lt_iff_lt_mul hd).mpr l.2
      have hj : l.1 % d < d := Nat.mod_lt l.1 hd
      have hk : k.1 < d := k.2
      have hm : (l.1 % d + (d - l.1 / d) + (d - k.1)) % d < d := Nat.mod_lt _ hd
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hm, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
      have hmod :
          (l.1 / d + (l.1 % d + (d - l.1 / d) + (d - k.1)) % d + k.1) % d = l.1 % d := by
        rw [Nat.add_comm (l.1 / d), Nat.add_assoc, Nat.mod_add_mod]
        have hsum : l.1 % d + (d - l.1 / d) + (d - k.1) + (l.1 / d + k.1) = l.1 % d + 2 * d := by
          omega
        rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      rw [hmod]
      exact Nat.div_add_mod l.1 d }

/-- Explicit underlying permutation on `Fin (d * d)` realized by `permMatW R d k 1`:
`d * i + j ↦ d * ((i + j + k) mod d) + j`. -/
def permEquivW (d : ℕ) (k : Fin d) : Equiv.Perm (Fin (d * d)) :=
  have hd : 0 < d := Nat.pos_of_ne_zero (Fin.pos k).ne'
  { toFun := fun r ↦
      ⟨d * ((r.1 / d + r.1 % d + k.1) % d) + r.1 % d,
        rowMajorIdx_lt ⟨(r.1 / d + r.1 % d + k.1) % d, Nat.mod_lt _ hd⟩
          ⟨r.1 % d, Nat.mod_lt _ hd⟩⟩
    invFun := fun l ↦
      ⟨d * ((l.1 / d + (d - l.1 % d) + (d - k.1)) % d) + l.1 % d,
        rowMajorIdx_lt ⟨(l.1 / d + (d - l.1 % d) + (d - k.1)) % d, Nat.mod_lt _ hd⟩
          ⟨l.1 % d, Nat.mod_lt _ hd⟩⟩
    left_inv := fun r ↦ by
      apply Fin.ext
      dsimp only
      have hi : r.1 / d < d := (Nat.div_lt_iff_lt_mul hd).mpr r.2
      have hj : r.1 % d < d := Nat.mod_lt r.1 hd
      have hk : k.1 < d := k.2
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hj, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      have hmod : ((r.1 / d + r.1 % d + k.1) % d + (d - r.1 % d) + (d - k.1)) % d = r.1 / d := by
        rw [Nat.add_assoc, Nat.mod_add_mod]
        have hsum : r.1 / d + r.1 % d + k.1 + (d - r.1 % d + (d - k.1)) = r.1 / d + 2 * d := by
          omega
        rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
      rw [hmod]
      exact Nat.div_add_mod r.1 d
    right_inv := fun l ↦ by
      apply Fin.ext
      dsimp only
      have hi : l.1 / d < d := (Nat.div_lt_iff_lt_mul hd).mpr l.2
      have hj : l.1 % d < d := Nat.mod_lt l.1 hd
      have hk : k.1 < d := k.2
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hj, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      have hmod :
          ((l.1 / d + (d - l.1 % d) + (d - k.1)) % d + l.1 % d + k.1) % d = l.1 / d := by
        rw [Nat.add_assoc, Nat.mod_add_mod]
        have hsum : l.1 / d + (d - l.1 % d) + (d - k.1) + (l.1 % d + k.1) = l.1 / d + 2 * d := by
          omega
        rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
      rw [hmod]
      exact Nat.div_add_mod l.1 d }

/-- `permMatV R d k 1` is the exact permutation matrix of `permEquivV d k`. -/
theorem permMatV_one_eq_permMatrix (R : Type*) [Zero R] [One R] {d : ℕ} (k : Fin d) :
    permMatV R d k 1 = Matrix.of (fun r l ↦ if l = permEquivV d k r then (1 : R) else 0) := by
  ext r l
  simp [permMatV, permEquivV, Fin.ext_iff]

/-- `permMatW R d k 1` is the exact permutation matrix of `permEquivW d k`. -/
theorem permMatW_one_eq_permMatrix (R : Type*) [Zero R] [One R] {d : ℕ} (k : Fin d) :
    permMatW R d k 1 = Matrix.of (fun r l ↦ if l = permEquivW d k r then (1 : R) else 0) := by
  ext r l
  simp [permMatW, permEquivW, Fin.ext_iff]

/-- Action of `permMatV R d k a` on any length-`d²` vector `v`. -/
theorem permMatV_mulVec {R : Type*} [Semiring R] {d : ℕ} (k : Fin d) (a : R)
    (v : Fin (d * d) → R) (r : Fin (d * d)) :
    (permMatV R d k a *ᵥ v) r = a * v (permEquivV d k r) := by
  simp only [mulVec, dotProduct, permMatV, Matrix.of_apply]
  rw [Finset.sum_eq_single (permEquivV d k r)]
  · simp [permEquivV]
  · intro l _ hne
    have hval : l.1 ≠ d * (r.1 / d) + (r.1 / d + r.1 % d + k.1) % d := fun h ↦
      hne (Fin.ext h)
    simp [hval]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Action of `permMatW R d k a` on any length-`d²` vector `v`. -/
theorem permMatW_mulVec {R : Type*} [Semiring R] {d : ℕ} (k : Fin d) (a : R)
    (v : Fin (d * d) → R) (r : Fin (d * d)) :
    (permMatW R d k a *ᵥ v) r = a * v (permEquivW d k r) := by
  simp only [mulVec, dotProduct, permMatW, Matrix.of_apply]
  rw [Finset.sum_eq_single (permEquivW d k r)]
  · simp [permEquivW]
  · intro l _ hne
    have hval : l.1 ≠ d * ((r.1 / d + r.1 % d + k.1) % d) + r.1 % d := fun h ↦
      hne (Fin.ext h)
    simp [hval]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Action of `permMatV R d k a` on a row-major encoded matrix `A`:
`(V_k(a) *ᵥ rowMajorEncode A)_{d*i + j} = a * A_{i, (i + j + k) mod d}`. -/
theorem permMatV_mulVec_rowMajorEncode {R : Type*} [Semiring R] {d : ℕ} (k : Fin d) (a : R)
    (A : Matrix (Fin d) (Fin d) R) (i j : Fin d) :
    (permMatV R d k a *ᵥ rowMajorEncode A) ⟨d * i.1 + j.1, rowMajorIdx_lt i j⟩ =
      a * A i ⟨(i.1 + j.1 + k.1) % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')⟩ := by
  have hd : 0 < d := Nat.pos_of_ne_zero (Fin.pos i).ne'
  let col : Fin d := ⟨(i.1 + j.1 + k.1) % d, Nat.mod_lt _ hd⟩
  rw [permMatV_mulVec]
  have hp : permEquivV d k ⟨d * i.1 + j.1, rowMajorIdx_lt i j⟩ =
      ⟨d * i.1 + col.1, rowMajorIdx_lt i col⟩ := by
    apply Fin.ext
    simp only [permEquivV, Equiv.coe_fn_mk, Nat.mul_add_div hd, Nat.div_eq_of_lt j.2, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt j.2, col]
  rw [hp, rowMajorEncode_apply A i col]

/-- Action of `permMatW R d k a` on a row-major encoded matrix `B`:
`(W_k(a) *ᵥ rowMajorEncode B)_{d*i + j} = a * B_{(i + j + k) mod d, j}`. -/
theorem permMatW_mulVec_rowMajorEncode {R : Type*} [Semiring R] {d : ℕ} (k : Fin d) (a : R)
    (B : Matrix (Fin d) (Fin d) R) (i j : Fin d) :
    (permMatW R d k a *ᵥ rowMajorEncode B) ⟨d * i.1 + j.1, rowMajorIdx_lt i j⟩ =
      a * B ⟨(i.1 + j.1 + k.1) % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')⟩ j := by
  have hd : 0 < d := Nat.pos_of_ne_zero (Fin.pos i).ne'
  let row : Fin d := ⟨(i.1 + j.1 + k.1) % d, Nat.mod_lt _ hd⟩
  rw [permMatW_mulVec]
  have hp : permEquivW d k ⟨d * i.1 + j.1, rowMajorIdx_lt i j⟩ =
      ⟨d * row.1 + j.1, rowMajorIdx_lt row j⟩ := by
    apply Fin.ext
    simp only [permEquivW, Equiv.coe_fn_mk, Nat.mul_add_div hd, Nat.div_eq_of_lt j.2, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt j.2, row]
  rw [hp, rowMajorEncode_apply B row j]

/-- JKLS initial left-matrix alignment permutation `U_σ` (`[JKLS18]`, cited at `main.tex:358, 396`):
entry `(d * i + j, l)` is `1` iff `l = d * i + (i + j) mod d`. -/
def jklsUSigma (R : Type*) [Zero R] [One R] (d : ℕ) :
    Matrix (Fin (d * d)) (Fin (d * d)) R :=
  Matrix.of fun r l ↦
    if l.1 = d * (r.1 / d) + (r.1 / d + r.1 % d) % d then 1 else 0

/-- JKLS initial right-matrix alignment permutation `U_τ` (`[JKLS18]`, `main.tex:358, 396`):
entry `(d * i + j, l)` is `1` iff `l = d * ((i + j) mod d) + j`. -/
def jklsUTau (R : Type*) [Zero R] [One R] (d : ℕ) :
    Matrix (Fin (d * d)) (Fin (d * d)) R :=
  Matrix.of fun r l ↦
    if l.1 = d * ((r.1 / d + r.1 % d) % d) + r.1 % d then 1 else 0

/-- JKLS column-shift permutation `V_k^{\mathrm{JKLS}}` (`[JKLS18]`, cited at `main.tex:358, 396`):
entry `(d * i + j, l)` is `1` iff `l = d * i + (j + k) mod d`. -/
def jklsV (R : Type*) [Zero R] [One R] (d : ℕ) (k : Fin d) :
    Matrix (Fin (d * d)) (Fin (d * d)) R :=
  Matrix.of fun r l ↦
    if l.1 = d * (r.1 / d) + (r.1 % d + k.1) % d then 1 else 0

/-- JKLS row-shift permutation `W_k^{\mathrm{JKLS}}` (`[JKLS18]`, cited at `main.tex:358, 396`):
entry `(d * i + j, l)` is `1` iff `l = d * ((i + k) mod d) + j`. -/
def jklsW (R : Type*) [Zero R] [One R] (d : ℕ) (k : Fin d) :
    Matrix (Fin (d * d)) (Fin (d * d)) R :=
  Matrix.of fun r l ↦
    if l.1 = d * ((r.1 / d + k.1) % d) + r.1 % d then 1 else 0

/-- Exact factorization proving the paper's `V_k` fuses the two JKLS linear stages into one:
`permMatV R d k 1 = jklsV R d k * jklsUSigma R d` (`main.tex:368-380`). -/
theorem permMatV_eq_jklsV_mul_jklsUSigma (R : Type*) [Semiring R] {d : ℕ} (k : Fin d) :
    permMatV R d k 1 = jklsV R d k * jklsUSigma R d := by
  have hd : 0 < d := Nat.pos_of_ne_zero (Fin.pos k).ne'
  ext r l
  simp only [Matrix.mul_apply, permMatV, jklsV, jklsUSigma, Matrix.of_apply]
  let m : Fin (d * d) :=
    ⟨d * (r.1 / d) + (r.1 % d + k.1) % d,
      rowMajorIdx_lt ⟨r.1 / d, (Nat.div_lt_iff_lt_mul hd).mpr r.2⟩
        ⟨(r.1 % d + k.1) % d, Nat.mod_lt _ hd⟩⟩
  rw [Finset.sum_eq_single m]
  · have hm_div : m.1 / d = r.1 / d := by
      dsimp only [m]
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt (Nat.mod_lt _ hd), add_zero]
    have hm_mod : m.1 % d = (r.1 % d + k.1) % d := by
      dsimp only [m]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hd)]
    have hcond : d * (m.1 / d) + (m.1 / d + m.1 % d) % d =
        d * (r.1 / d) + (r.1 / d + r.1 % d + k.1) % d := by
      rw [hm_div, hm_mod, Nat.add_mod_mod, Nat.add_assoc]
    have hm_val : m.1 = d * (r.1 / d) + (r.1 % d + k.1) % d := rfl
    rw [hm_val, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul, ← hm_val, hcond]
  · intro x _ hx
    have hne : x.1 ≠ d * (r.1 / d) + (r.1 % d + k.1) % d := fun h ↦ hx (Fin.ext h)
    simp only [hne, ↓reduceIte, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Exact factorization proving the paper's `W_k` fuses the two JKLS linear stages into one:
`permMatW R d k 1 = jklsW R d k * jklsUTau R d` (`main.tex:368-386`). -/
theorem permMatW_eq_jklsW_mul_jklsUTau (R : Type*) [Semiring R] {d : ℕ} (k : Fin d) :
    permMatW R d k 1 = jklsW R d k * jklsUTau R d := by
  have hd : 0 < d := Nat.pos_of_ne_zero (Fin.pos k).ne'
  ext r l
  simp only [Matrix.mul_apply, permMatW, jklsW, jklsUTau, Matrix.of_apply]
  let m : Fin (d * d) :=
    ⟨d * ((r.1 / d + k.1) % d) + r.1 % d,
      rowMajorIdx_lt ⟨(r.1 / d + k.1) % d, Nat.mod_lt _ hd⟩ ⟨r.1 % d, Nat.mod_lt _ hd⟩⟩
  rw [Finset.sum_eq_single m]
  · have hm_div : m.1 / d = (r.1 / d + k.1) % d := by
      dsimp only [m]
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt (Nat.mod_lt _ hd), add_zero]
    have hm_mod : m.1 % d = r.1 % d := by
      dsimp only [m]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hd)]
    have hcond : d * ((m.1 / d + m.1 % d) % d) + m.1 % d =
        d * ((r.1 / d + r.1 % d + k.1) % d) + r.1 % d := by
      rw [hm_div, hm_mod, Nat.mod_add_mod]
      have hcomm : r.1 / d + k.1 + r.1 % d = r.1 / d + r.1 % d + k.1 := by omega
      rw [hcomm]
    have hm_val : m.1 = d * ((r.1 / d + k.1) % d) + r.1 % d := rfl
    rw [hm_val, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul, ← hm_val, hcond]
  · intro x _ hx
    have hne : x.1 ≠ d * ((r.1 / d + k.1) % d) + r.1 % d := fun h ↦ hx (Fin.ext h)
    simp only [hne, ↓reduceIte, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Every nonzero diagonal index `l` of `permMatV R d k a` belongs to the `k`-independent set
`{0, ..., d - 1} ∪ {d² - d + 1, ..., d² - 1}` of size `2 d - 1`. -/
theorem diagVec_permMatV_ne_zero_mem {R : Type*} [Zero R] {d : ℕ} (k : Fin d) (a : R)
    {l : Fin (d * d)} (hl : diagVec (permMatV R d k a) l ≠ 0) :
    l.1 < d ∨ d * d - d < l.1 := by
  have hd : 0 < d := Nat.pos_of_ne_zero (Fin.pos k).ne'
  have ⟨r, hr⟩ : ∃ r : Fin (d * d), diagVec (permMatV R d k a) l r ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hl (funext hall)
  simp only [diagVec, permMatV, Matrix.of_apply] at hr
  have heq : (r.1 + l.1) % (d * d) = d * (r.1 / d) + (r.1 / d + r.1 % d + k.1) % d := by
    by_contra hne
    exact hr (by simp [hne])
  have hrm : r.1 = d * (r.1 / d) + r.1 % d := (Nat.div_add_mod r.1 d).symm
  have hj : r.1 % d < d := Nat.mod_lt r.1 hd
  have hm : (r.1 / d + r.1 % d + k.1) % d < d := Nat.mod_lt _ hd
  have hrlt : r.1 < d * d := r.2
  have hllt : l.1 < d * d := l.2
  by_cases hsum : r.1 + l.1 < d * d
  · rw [Nat.mod_eq_of_lt hsum] at heq
    omega
  · have hsum2 : r.1 + l.1 < 2 * (d * d) := by omega
    have hmod : (r.1 + l.1) % (d * d) = r.1 + l.1 - d * d := by
      have : r.1 + l.1 = (r.1 + l.1 - d * d) + d * d := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at heq
    omega

/-- Every nonzero diagonal index `l` of `permMatW R d k a` is a multiple of `d` (a `k`-independent
set `{0, d, ..., (d - 1) * d}` of size `d`). -/
theorem diagVec_permMatW_ne_zero_dvd {R : Type*} [Zero R] {d : ℕ} (k : Fin d) (a : R)
    {l : Fin (d * d)} (hl : diagVec (permMatW R d k a) l ≠ 0) :
    d ∣ l.1 := by
  have hd : 0 < d := Nat.pos_of_ne_zero (Fin.pos k).ne'
  have ⟨r, hr⟩ : ∃ r : Fin (d * d), diagVec (permMatW R d k a) l r ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hl (funext hall)
  simp only [diagVec, permMatW, Matrix.of_apply] at hr
  have heq : (r.1 + l.1) % (d * d) = d * ((r.1 / d + r.1 % d + k.1) % d) + r.1 % d := by
    by_contra hne
    exact hr (by simp [hne])
  have hmod_d : ((r.1 + l.1) % (d * d)) % d = (r.1 + l.1) % d :=
    Nat.mod_mod_of_dvd (r.1 + l.1) (dvd_mul_left d d)
  have hrhs_mod : (d * ((r.1 / d + r.1 % d + k.1) % d) + r.1 % d) % d = r.1 % d := by
    rw [Nat.mul_add_mod, Nat.mod_mod]
  have hcong : (r.1 + l.1) % d = r.1 % d := by
    rw [← hmod_d, heq, hrhs_mod]
  have hdiv : l.1 % d = 0 := by
    have h1 : (r.1 % d + l.1 % d) % d = r.1 % d := by
      rwa [← Nat.add_mod]
    have hr1 : r.1 % d < d := Nat.mod_lt _ hd
    have hl1 : l.1 % d < d := Nat.mod_lt _ hd
    by_cases hlt : r.1 % d + l.1 % d < d
    · rw [Nat.mod_eq_of_lt hlt] at h1
      omega
    · have hsub : (r.1 % d + l.1 % d) % d = r.1 % d + l.1 % d - d := by
        have : r.1 % d + l.1 % d = (r.1 % d + l.1 % d - d) + d := by omega
        conv_lhs => rw [this]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h1
      omega
  exact Nat.dvd_of_mod_eq_zero hdiv

/-- Exact cardinality `2 d - 1` of the `k`-independent diagonal support bounding all `V_k`. -/
theorem card_permMatV_diagSupport {d : ℕ} (hd : 0 < d) :
    (Finset.univ.filter (fun l : Fin (d * d) ↦ l.1 < d ∨ d * d - d < l.1)).card = 2 * d - 1 := by
  have hd_le : d ≤ d * d := Nat.le_mul_self d
  let s1 : Finset (Fin (d * d)) := Finset.univ.filter (fun l ↦ l.1 < d)
  let s2 : Finset (Fin (d * d)) := Finset.univ.filter (fun l ↦ d * d - d < l.1)
  have hunion : Finset.univ.filter (fun l : Fin (d * d) ↦ l.1 < d ∨ d * d - d < l.1) = s1 ∪ s2 := by
    ext l
    simp [s1, s2]
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and] at hl1 hl2
    have : d + d ≤ d * d ∨ d = 1 := by
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hd) with rfl | hd2
      · right; rfl
      · left; nlinarith
    rcases this with h2 | rfl <;> omega
  have hcard1 : s1.card = d := by
    refine (Finset.card_bij (s := s1) (t := (Finset.univ : Finset (Fin d)))
      (fun l hl ↦ (⟨l.1, (Finset.mem_filter.mp hl).2⟩ : Fin d))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ h ↦ Fin.ext (congrArg (Fin.val (n := d)) h))
      (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hd_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)).trans (Fintype.card_fin d)
  have hcard2 : s2.card = d - 1 := by
    refine Finset.card_bij
      (fun l hl ↦ (⟨l.1 - (d * d - d + 1), by
        simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and] at hl
        have := l.2
        omega⟩ : Fin (d - 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ ha₁ a₂ ha₂ h ↦ by
        simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
        have hval := congrArg Fin.val h
        dsimp only at hval
        exact Fin.ext (by omega))
      (fun j _ ↦ ⟨⟨d * d - d + 1 + j.1, by have := j.2; omega⟩,
        by simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
        Fin.ext (by dsimp only; omega)⟩) |>.trans (Fintype.card_fin (d - 1))
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]
  omega

/-- Exact cardinality `d` of the `k`-independent diagonal support bounding all `W_k`. -/
theorem card_permMatW_diagSupport {d : ℕ} (hd : 0 < d) :
    (Finset.univ.filter (fun l : Fin (d * d) ↦ d ∣ l.1)).card = d := by
  refine Finset.card_bij
    (fun l hl ↦ (⟨l.1 / d, (Nat.div_lt_iff_lt_mul hd).mpr l.2⟩ : Fin d))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a₁ ha₁ a₂ ha₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      have hval := congrArg Fin.val h
      dsimp only at hval
      exact Fin.ext (by
        rw [← Nat.mul_div_cancel' ha₁, ← Nat.mul_div_cancel' ha₂, hval]))
    (fun j _ ↦ ⟨⟨d * j.1, by
      calc d * j.1 < d * d := Nat.mul_lt_mul_of_pos_left j.2 hd⟩,
      by simp [dvd_mul_right],
      Fin.ext (by dsimp only; exact Nat.mul_div_cancel_left j.1 hd)⟩) |>.trans (Fintype.card_fin d)

end PermMatrices

/-! ### Algorithm 4 (`MMult`) and Comparison with JKLS (Table 2) -/

section MMultAlgorithm

/-- **Algorithm 4 (`algo:MMult`, `main.tex:405-421`)**: Homomorphic matrix multiplication
`MMult(A, B, d, a)` computing the row-major encryption of `a • (A * B)` using `V_k(a)` and
`W_k(1)` in multiplicative depth `1 • + 1 ⊙` (`2` total) and `2` relinearization levels. -/
def mmult {R : Type*} [CommRing R] {d : ℕ} {C : Type*}
    (H : SimdHEAlgebra R (d * d) C) (cA cB : C) (a : R) : C :=
  (List.finRange d).foldl
    (fun acc k ↦
      let cAk := linTrans H cA (permMatV R d k a)
      let cBk := linTrans H cB (permMatW R d k 1)
      let cABk := H.relin (H.mul cAk cBk)
      H.add acc cABk)
    H.zero

/-- Exact homomorphic correctness of **Algorithm 4 (`MMult`, `main.tex:368-421`)**:
if `cA` encrypts `rowMajorEncode A` and `cB` encrypts `rowMajorEncode B`, then `mmult H cA cB a`
decrypts to `rowMajorEncode (a • (A * B))`. -/
theorem dec_mmult {R : Type*} [CommRing R] {d : ℕ} {C : Type*}
    (H : SimdHEAlgebra R (d * d) C) {cA cB : C}
    {A B : Matrix (Fin d) (Fin d) R} (hA : H.dec cA = rowMajorEncode A)
    (hB : H.dec cB = rowMajorEncode B) (a : R) :
    H.dec (mmult H cA cB a) = rowMajorEncode (a • (A * B)) := by
  simp only [mmult]
  rw [dec_foldl_add, H.dec_zero, zero_add]
  have hsum : ((List.finRange d).map (fun k : Fin d ↦
      H.dec (H.relin (H.mul (linTrans H cA (permMatV R d k a))
        (linTrans H cB (permMatW R d k 1)))))).sum =
      ∑ k : Fin d, (permMatV R d k a *ᵥ rowMajorEncode A) *
        (permMatW R d k 1 *ᵥ rowMajorEncode B) := by
    rw [Finset.sum_eq_multiset_sum, Fin.univ_def]
    congr 1
    apply List.map_congr_left
    intro k _
    rw [H.dec_relin, H.dec_mul, dec_linTrans, dec_linTrans, hA, hB]
  rw [hsum]
  ext r
  have hd : 0 < d := by
    by_contra h
    have h0 : d = 0 := Nat.eq_zero_of_not_pos h
    exact absurd r.2 (by simp [h0])
  let i : Fin d := ⟨r.1 / d, (Nat.div_lt_iff_lt_mul hd).mpr r.2⟩
  let j : Fin d := ⟨r.1 % d, Nat.mod_lt r.1 hd⟩
  have hr : r = ⟨d * i.1 + j.1, rowMajorIdx_lt i j⟩ := Fin.ext (Nat.div_add_mod r.1 d).symm
  rw [hr, rowMajorEncode_apply, Finset.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Finset.mul_sum]
  let e : Fin d ≃ Fin d :=
    { toFun := fun k ↦ ⟨(i.1 + j.1 + k.1) % d, Nat.mod_lt _ hd⟩
      invFun := fun m ↦ ⟨(m.1 + (d - i.1) + (d - j.1)) % d, Nat.mod_lt _ hd⟩
      left_inv := fun k ↦ by
        apply Fin.ext
        dsimp only
        have hi := i.2; have hj := j.2; have hk := k.2
        rw [Nat.add_assoc, Nat.mod_add_mod]
        have h1 : i.1 + j.1 + k.1 + (d - i.1 + (d - j.1)) = k.1 + 2 * d := by omega
        rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
      right_inv := fun m ↦ by
        apply Fin.ext
        dsimp only
        have hi := i.2; have hj := j.2; have hm := m.2
        rw [Nat.add_mod_mod]
        have h1 : i.1 + j.1 + (m.1 + (d - i.1) + (d - j.1)) = m.1 + 2 * d := by omega
        rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm] }
  refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  simp only [Pi.mul_apply, permMatV_mulVec_rowMajorEncode, permMatW_mulVec_rowMajorEncode, one_mul,
    e, Equiv.coe_fn_mk]
  ring

/-- Matrix-vector specialization of **Algorithm 4 (`MMult`)** used in Algorithms 1 and 2
(`main.tex:302, 325`): encrypting `Q` and `replicateColVec x` computes `η • (Q *ᵥ x)`. -/
theorem dec_mmult_replicateCol {R : Type*} [CommRing R] {d : ℕ} {C : Type*}
    (H : SimdHEAlgebra R (d * d) C) {cQ cx : C}
    {Q : Matrix (Fin d) (Fin d) R} {x : Fin d → R}
    (hQ : H.dec cQ = rowMajorEncode Q)
    (hx : H.dec cx = rowMajorEncode (replicateColVec x)) (η : R) :
    H.dec (mmult H cQ cx η) = rowMajorEncode (replicateColVec (η • (Q *ᵥ x))) := by
  rw [dec_mmult H hQ hx η, mul_replicateColVec, replicateColVec_smul]

private lemma leveled_foldl_add_from_zero_depth {R : Type*} [CommRing R] {m : ℕ} {α : Type*}
    (f : α → LeveledCipher R m) (L : List α) (hL : L ≠ [])
    {dc dp dm dr : ℕ}
    (hf : ∀ a ∈ L, (f a).ccMulDepth = dc ∧ (f a).pcMulDepth = dp ∧ (f a).mulDepth = dm ∧
      (f a).relinDepth = dr) :
    let res := L.foldl (fun s a ↦ (leveledSimd R m).add s (f a)) (leveledSimd R m).zero
    res.ccMulDepth = dc ∧ res.pcMulDepth = dp ∧ res.mulDepth = dm ∧ res.relinDepth = dr := by
  cases L with
  | nil => exact absurd rfl hL
  | cons a tl =>
    simp only [List.foldl_cons]
    have ha := hf a (List.mem_cons_self ..)
    refine leveled_foldl_add_const_depth f tl _ ?_ (fun b hb ↦ hf b (List.mem_cons_of_mem a hb))
    simp only [leveledSimd_zero, leveledSimd_add_ccMulDepth, leveledSimd_add_pcMulDepth,
      leveledSimd_add_mulDepth, leveledSimd_add_relinDepth, LeveledCipher.fresh_ccMulDepth,
      LeveledCipher.fresh_pcMulDepth, LeveledCipher.fresh_mulDepth,
      LeveledCipher.fresh_relinDepth, Nat.zero_max, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, and_self]

/-- Exact multiplicative and relinearization depth of **Algorithm 4 (`MMult`)** (**Table 2**,
`tbl:HaleviShoup`, `main.tex:397`): `1 • + 1 ⊙` (`mulDepth + 2`) and `2` relinearization levels. -/
theorem leveled_mmult_depths {R : Type*} [CommRing R] {d : ℕ} (hd : 0 < d)
    (cA cB : LeveledCipher R (d * d)) (a : R) :
    let out := mmult (leveledSimd R (d * d)) cA cB a
    out.ccMulDepth = max cA.ccMulDepth cB.ccMulDepth + 1 ∧
      out.pcMulDepth = max cA.pcMulDepth cB.pcMulDepth + 1 ∧
      out.mulDepth = max cA.mulDepth cB.mulDepth + 2 ∧
      out.relinDepth = max cA.relinDepth cB.relinDepth + 2 := by
  have hd2 : 0 < d * d := Nat.mul_pos hd hd
  have hne : List.finRange d ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_finRange, List.length_nil] at hlen
    omega
  refine leveled_foldl_add_from_zero_depth _ (List.finRange d) hne fun k _ ↦ ?_
  have hA := leveled_linTrans_depths hd2 cA (permMatV R d k a)
  have hB := leveled_linTrans_depths hd2 cB (permMatW R d k 1)
  simp only [leveledSimd_relin_ccMulDepth, leveledSimd_relin_pcMulDepth,
    leveledSimd_relin_mulDepth, leveledSimd_relin_relinDepth,
    leveledSimd_mul_ccMulDepth, leveledSimd_mul_pcMulDepth,
    leveledSimd_mul_mulDepth, leveledSimd_mul_relinDepth,
    hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

/-- Reference JKLS homomorphic matrix multiplication algorithm (`[JKLS18]`, cited at
`main.tex:358, 396`) using two sequential `LinTrans` stages (`U_σ, U_τ` followed by
`V_k^{\mathrm{JKLS}}, W_k^{\mathrm{JKLS}}`). -/
def jklsMMult {R : Type*} [CommRing R] {d : ℕ} {C : Type*}
    (H : SimdHEAlgebra R (d * d) C) (cA cB : C) : C :=
  let cA₀ := linTrans H cA (jklsUSigma R d)
  let cB₀ := linTrans H cB (jklsUTau R d)
  (List.finRange d).foldl
    (fun acc k ↦
      let cAk := linTrans H cA₀ (jklsV R d k)
      let cBk := linTrans H cB₀ (jklsW R d k)
      let cABk := H.relin (H.mul cAk cBk)
      H.add acc cABk)
    H.zero

/-- Exact homomorphic correctness of `jklsMMult` (`[JKLS18]`, cited at `main.tex:358, 396`). -/
theorem dec_jklsMMult {R : Type*} [CommRing R] {d : ℕ} {C : Type*}
    (H : SimdHEAlgebra R (d * d) C) {cA cB : C}
    {A B : Matrix (Fin d) (Fin d) R} (hA : H.dec cA = rowMajorEncode A)
    (hB : H.dec cB = rowMajorEncode B) :
    H.dec (jklsMMult H cA cB) = rowMajorEncode (A * B) := by
  have heq : H.dec (jklsMMult H cA cB) = H.dec (mmult H cA cB 1) := by
    simp only [jklsMMult, mmult]
    rw [dec_foldl_add, dec_foldl_add, H.dec_zero, zero_add, zero_add]
    congr 1
    apply List.map_congr_left
    intro k _
    rw [H.dec_relin, H.dec_relin, H.dec_mul, H.dec_mul,
      dec_linTrans, dec_linTrans, dec_linTrans, dec_linTrans, dec_linTrans, dec_linTrans,
      mulVec_mulVec, mulVec_mulVec,
      ← permMatV_eq_jklsV_mul_jklsUSigma, ← permMatW_eq_jklsW_mul_jklsUTau]
  rw [heq, dec_mmult H hA hB 1, one_smul]

/-- Exact multiplicative and relinearization depth of JKLS (`tbl:HaleviShoup`, `main.tex:396`):
`1 • + 2 ⊙` (`mulDepth + 3`) and `3` relinearization levels. -/
theorem leveled_jklsMMult_depths {R : Type*} [CommRing R] {d : ℕ} (hd : 0 < d)
    (cA cB : LeveledCipher R (d * d)) :
    let out := jklsMMult (leveledSimd R (d * d)) cA cB
    out.ccMulDepth = max cA.ccMulDepth cB.ccMulDepth + 1 ∧
      out.pcMulDepth = max cA.pcMulDepth cB.pcMulDepth + 2 ∧
      out.mulDepth = max cA.mulDepth cB.mulDepth + 3 ∧
      out.relinDepth = max cA.relinDepth cB.relinDepth + 3 := by
  have hd2 : 0 < d * d := Nat.mul_pos hd hd
  have hne : List.finRange d ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_finRange, List.length_nil] at hlen
    omega
  have hA₀ := leveled_linTrans_depths hd2 cA (jklsUSigma R d)
  have hB₀ := leveled_linTrans_depths hd2 cB (jklsUTau R d)
  refine leveled_foldl_add_from_zero_depth _ (List.finRange d) hne fun k _ ↦ ?_
  have hAk := leveled_linTrans_depths hd2 (linTrans (leveledSimd R (d * d)) cA (jklsUSigma R d))
    (jklsV R d k)
  have hBk := leveled_linTrans_depths hd2 (linTrans (leveledSimd R (d * d)) cB (jklsUTau R d))
    (jklsW R d k)
  simp only [leveledSimd_relin_ccMulDepth, leveledSimd_relin_pcMulDepth,
    leveledSimd_relin_mulDepth, leveledSimd_relin_relinDepth,
    leveledSimd_mul_ccMulDepth, leveledSimd_mul_pcMulDepth,
    leveledSimd_mul_mulDepth, leveledSimd_mul_relinDepth,
    hAk.1, hAk.2.1, hAk.2.2.1, hAk.2.2.2, hBk.1, hBk.2.1, hBk.2.2.1, hBk.2.2.2,
    hA₀.1, hA₀.2.1, hA₀.2.2.1, hA₀.2.2.2, hB₀.1, hB₀.2.1, hB₀.2.2.1, hB₀.2.2.2]
  refine ⟨trivial, ?_, ?_, ?_⟩ <;> omega

/-- **Table 2 (`tbl:HaleviShoup`, `main.tex:368, 391-403`)**: `mmult` strictly reduces both
plaintext-ciphertext multiplicative depth (`⊙`), total multiplicative depth, and relinearization
depth by exactly `1` relative to `jklsMMult`, while keeping `•`-depth equal. -/
theorem mmult_depth_savings_over_jkls {R : Type*} [CommRing R] {d : ℕ} (hd : 0 < d)
    (cA cB : LeveledCipher R (d * d)) (a : R) :
    let m := mmult (leveledSimd R (d * d)) cA cB a
    let j := jklsMMult (leveledSimd R (d * d)) cA cB
    m.ccMulDepth = j.ccMulDepth ∧
      m.pcMulDepth + 1 = j.pcMulDepth ∧
      m.mulDepth + 1 = j.mulDepth ∧
      m.relinDepth + 1 = j.relinDepth := by
  have hm := leveled_mmult_depths hd cA cB a
  have hj := leveled_jklsMMult_depths hd cA cB
  dsimp only
  omega

end MMultAlgorithm

end Papers.arxiv_2309_01559

end
