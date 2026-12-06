module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Ide, Akihiro Narimatsu, "A Spectral
   Analysis of The Correlated Random Walk", arXiv:2310.20220, https://arxiv.org/abs/2310.20220.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2310_20220.Basic
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Jacobi Matrix Similarity and Simple Real Spectrum

This module formalizes Section 3 of Ide and Narimatsu (`arXiv:2310.20220v1`):
- the `(n + 1) × (n + 1)` Jacobi matrix `B` (`CRWPath.jacobiMat`) induced by the coin eigenvectors
  `q_x(L), q_x(R)` and its matrix-element inner products with `S` and `U = S * C`,
- the stationary weights `π(x)` (`CRWPath.piWeight`), diagonal similarity `D_{π^{1/2}}`, and
  real symmetric tridiagonal matrix `J = D_{π^{1/2}}^{-1} B D_{π^{1/2}}` (`CRWPath.symJacobiMat`),
- `Lemma 3.2`: isospectrality of `B` and `J`,
- `Proposition 3.1`: `B` has `n + 1` simple real eigenvalues
  `λ_0 > λ_1 > ... > λ_n` (`CRWPath.jacobiEigVal`) with normalized eigenvectors `v_m`
  (`CRWPath.jacobiEigVec`).

## Main declarations

- `Papers.arxiv_2310_20220.CRWPath.jacobiMat`: Jacobi matrix `B`.
- `Papers.arxiv_2310_20220.CRWPath.piWeight`, `CRWPath.symJacobiMat`: Stationary weights `π`
  and symmetrized Jacobi matrix `J`.
- `Papers.arxiv_2310_20220.CRWPath.jacobiMat_mulVec_iff_symJacobiMat_mulVec`,
  `Papers.arxiv_2310_20220.CRWPath.hasEigenvalue_jacobiMat_iff_symJacobiMat`: Isospectrality of
  `B` and `J` (`Lemma 3.2`).
- `Papers.arxiv_2310_20220.CRWPath.jacobiEigVal`, `CRWPath.jacobiEigVec`,
  `Papers.arxiv_2310_20220.CRWPath.jacobiEigVal_strictAnti`: The `n + 1` simple real eigenvalues
  and normalized eigenvectors of `B` (`Proposition 3.1`).

## Source correspondence

Corresponds to `main.tex` (Section 3, lines 126–197):
- Lines 126–159: `CRWPath.jacobiMat` and `inner_leftEig2_evolOp_rightEig2`.
- Lines 164–180: `CRWPath.piConst`, `CRWPath.piWeight`, `CRWPath.symJacobiMat`.
- `Lemma 3.2` (lines 186–195): `CRWPath.jacobiMat_mulVec_iff_symJacobiMat_mulVec`,
  `CRWPath.hasEigenvalue_jacobiMat_iff_symJacobiMat`.
- `Proposition 3.1` (lines 182–184, 197): `CRWPath.jacobiEigVal_strictAnti`,
  `CRWPath.eq_smul_jacobiEigVec_of_mulVec_eq`.

## Formalization Notes

In lines 155–158 of `main.tex`, the inner products `(⟨q_{2,y}| ⊗ ⟨y|) U (|x⟩ ⊗ |w_{2,x}⟩)` equal
`-ν_{2,x} (B)_{y,x}` rather than `+ν_{2,x} (B)_{y,x}` (i.e., `+ν_{2,x} (B)_{y,x}` holds when
paired with `⟨-q_{2,y}|`); see `README.md#formalization-notes`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2310_20220

noncomputable section

/-! ### 1. Tensor Product States and Jacobi Matrix `B` -/

/-- Tensor-product state `∑_x v(x) |x⟩ ⊗ |c_x⟩` in `StateSpace n`. -/
def tensorState {n : ℕ} (v : Fin (n + 1) → ℝ) (c : Fin (n + 1) → CoinDir → ℝ) :
    StateSpace n :=
  fun s ↦ v s.1 * c s.1 s.2

/-- Definitional expansion of `tensorState`. -/
theorem tensorState_def {n : ℕ} (v : Fin (n + 1) → ℝ) (c : Fin (n + 1) → CoinDir → ℝ) :
    tensorState v c = fun s ↦ v s.1 * c s.1 s.2 := by rfl

@[simp]
theorem tensorState_apply {n : ℕ} (v : Fin (n + 1) → ℝ) (c : Fin (n + 1) → CoinDir → ℝ)
    (x : Fin (n + 1)) (j : CoinDir) :
    tensorState v c (x, j) = v x * c x j := by rfl

namespace CRWPath

variable {n : ℕ} (w : CRWPath n)

/-- The `(n + 1) × (n + 1)` Jacobi matrix `B` induced by the coin eigenvectors `q_x(L), q_x(R)`
(lines 128–134 of `main.tex`). -/
def jacobiMat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun (i j : Fin (n + 1)) ↦
    if j.1 + 1 = i.1 then w.qL i / Real.sqrt 2
    else if i.1 + 1 = j.1 then -w.qR i / Real.sqrt 2
    else if i.1 = 0 ∧ j.1 = 0 then -w.qL 0 / Real.sqrt 2
    else if i.1 = n ∧ j.1 = n then w.qR ⟨n, Nat.lt_succ_self n⟩ / Real.sqrt 2
    else 0

/-- Definitional expansion of `CRWPath.jacobiMat`. -/
theorem jacobiMat_def :
    w.jacobiMat = Matrix.of fun (i j : Fin (n + 1)) ↦
      if j.1 + 1 = i.1 then w.qL i / Real.sqrt 2
      else if i.1 + 1 = j.1 then -w.qR i / Real.sqrt 2
      else if i.1 = 0 ∧ j.1 = 0 then -w.qL 0 / Real.sqrt 2
      else if i.1 = n ∧ j.1 = n then w.qR ⟨n, Nat.lt_succ_self n⟩ / Real.sqrt 2
      else 0 := by rfl

theorem jacobiMat_apply_sub_one {x : Fin (n + 1)} (hx : 0 < x.1) :
    w.jacobiMat x ⟨x.1 - 1, by omega⟩ = w.qL x / Real.sqrt 2 := by
  have h1 : (x.1 - 1) + 1 = x.1 := by omega
  simp [jacobiMat_def, h1]

theorem jacobiMat_apply_add_one {x : Fin (n + 1)} (hx : x.1 < n) :
    w.jacobiMat x ⟨x.1 + 1, by omega⟩ = -w.qR x / Real.sqrt 2 := by
  have h1 : (x.1 + 1) + 1 ≠ x.1 := by omega
  simp [jacobiMat_def, h1]

theorem jacobiMat_apply_zero :
    w.jacobiMat 0 0 = -w.qL 0 / Real.sqrt 2 := by
  simp [jacobiMat_def]

theorem jacobiMat_apply_last :
    w.jacobiMat ⟨n, Nat.lt_succ_self n⟩ ⟨n, Nat.lt_succ_self n⟩ =
      w.qR ⟨n, Nat.lt_succ_self n⟩ / Real.sqrt 2 := by
  have hn0 : n ≠ 0 := by have := w.hn; omega
  simp [jacobiMat_def, hn0]

theorem jacobiMat_apply_eq_zero {i j : Fin (n + 1)}
    (h1 : j.1 + 1 ≠ i.1) (h2 : i.1 + 1 ≠ j.1)
    (h0 : ¬ (i.1 = 0 ∧ j.1 = 0)) (hn : ¬ (i.1 = n ∧ j.1 = n)) :
    w.jacobiMat i j = 0 := by
  dsimp [jacobiMat]
  split_ifs <;> first | contradiction | rfl

/-- Row-by-row action `(B v)_x` of `B` on `v : Fin (n + 1) → ℝ`. -/
theorem jacobiMat_mulVec_apply (v : Fin (n + 1) → ℝ) (x : Fin (n + 1)) :
    (w.jacobiMat *ᵥ v) x =
      (if hx0 : 0 < x.1 then (w.qL x / Real.sqrt 2) * v ⟨x.1 - 1, by omega⟩
        else (-w.qL 0 / Real.sqrt 2) * v 0) +
      (if hxn : x.1 < n then (-w.qR x / Real.sqrt 2) * v ⟨x.1 + 1, by omega⟩
        else (w.qR ⟨n, Nat.lt_succ_self n⟩ / Real.sqrt 2) * v ⟨n, Nat.lt_succ_self n⟩) := by
  have hn_pos : 0 < n := w.hn
  rw [Matrix.mulVec, dotProduct]
  by_cases hx0 : 0 < x.1
  · by_cases hxn : x.1 < n
    · rw [dite_eq_left hx0, dite_eq_left hxn]
      let jm : Fin (n + 1) := ⟨x.1 - 1, by omega⟩
      let jp : Fin (n + 1) := ⟨x.1 + 1, by omega⟩
      have hjmp : jm ≠ jp := fun h ↦ by have := congrArg Fin.val h; dsimp [jm, jp] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jm),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjmp.symm, Finset.mem_univ jp⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase jm).erase jp, w.jacobiMat x j * v j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjp : j ≠ jp := (Finset.mem_erase.mp hj).1
        have hjm : j ≠ jm := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have h0 : w.jacobiMat x j = 0 := by
          apply w.jacobiMat_apply_eq_zero
          · intro h; exact hjm (Fin.ext (by dsimp [jm]; omega))
          · intro h; exact hjp (Fin.ext (by dsimp [jp]; omega))
          · omega
          · omega
        rw [h0, zero_mul]
      rw [hrest, add_zero, w.jacobiMat_apply_sub_one hx0, w.jacobiMat_apply_add_one hxn]
    · have hxn_eq : x.1 = n := by have := x.2; omega
      have hxeq : x = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hxn_eq
      rw [dite_eq_left hx0, dite_eq_right hxn]
      let jm : Fin (n + 1) := ⟨x.1 - 1, by omega⟩
      let jn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      have hjmn : jm ≠ jn := fun h ↦ by have := congrArg Fin.val h; dsimp [jm, jn] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jm),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjmn.symm, Finset.mem_univ jn⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase jm).erase jn, w.jacobiMat x j * v j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjn : j ≠ jn := (Finset.mem_erase.mp hj).1
        have hjm : j ≠ jm := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have h0 : w.jacobiMat x j = 0 := by
          apply w.jacobiMat_apply_eq_zero
          · intro h; exact hjm (Fin.ext (by dsimp [jm]; omega))
          · have := j.2; omega
          · omega
          · intro h; exact hjn (Fin.ext h.2)
        rw [h0, zero_mul]
      rw [hrest, add_zero, w.jacobiMat_apply_sub_one hx0]
      have hlast : w.jacobiMat x jn = w.qR jn / Real.sqrt 2 := by
        rw [hxeq]; exact w.jacobiMat_apply_last
      rw [hlast]
  · have hx0_eq : x.1 = 0 := by omega
    have hxeq : x = 0 := Fin.ext hx0_eq
    have hxn : x.1 < n := by omega
    rw [dite_eq_right hx0, dite_eq_left hxn]
    let j0 : Fin (n + 1) := 0
    let j1 : Fin (n + 1) := ⟨x.1 + 1, by omega⟩
    have hj01 : j0 ≠ j1 := fun h ↦ by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase j0).erase j1, w.jacobiMat x j * v j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have h0 : w.jacobiMat x j = 0 := by
        apply w.jacobiMat_apply_eq_zero
        · omega
        · intro h; exact hj1 (Fin.ext (by dsimp [j1]; omega))
        · intro h; exact hj0 (Fin.ext h.2)
        · omega
      rw [h0, zero_mul]
    rw [hrest, add_zero, w.jacobiMat_apply_add_one hxn]
    have hzero : w.jacobiMat x j0 = -w.qL 0 / Real.sqrt 2 := by
      rw [hxeq]; exact w.jacobiMat_apply_zero
    rw [hzero]

/-! ### 2. Inner-Product Relations with `S` and `U` -/

/-- Matrix-element identity `(⟨-q_{2,y}| ⊗ ⟨y|) S (|x⟩ ⊗ |w_2⟩) = (B)_{y,x}` for all `y, x`. -/
theorem inner_negLeftEig2_shiftOp_rightEig2 (y x : Fin (n + 1)) :
    (tensorState (Pi.single y 1) (fun z ↦ -w.leftEig2 z)) ⬝ᵥ
      (shiftOp n *ᵥ tensorState (Pi.single x 1) (fun _ ↦ rightEig2)) = w.jacobiMat y x := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single y]
  · rw [sum_coinDir]
    simp only [tensorState_apply, Pi.single_eq_same, one_mul, Pi.neg_apply, leftEig2_L,
      leftEig2_R, shiftOp_mulVec]
    by_cases hy0 : 0 < y.1
    · by_cases hyn : y.1 < n
      · rw [shiftStep_L_of_pos y hy0, shiftStep_R_of_lt y hyn]
        by_cases hxm : x = ⟨y.1 - 1, by omega⟩
        · subst hxm
          have hne : (⟨y.1 + 1, by omega⟩ : Fin (n + 1)) ≠ ⟨y.1 - 1, by omega⟩ :=
            fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
          simp [hne, w.jacobiMat_apply_sub_one hy0]
          ring
        · by_cases hxp : x = ⟨y.1 + 1, by omega⟩
          · subst hxp
            have hne : (⟨y.1 - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨y.1 + 1, by omega⟩ :=
              fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
            simp [hne, w.jacobiMat_apply_add_one hyn]
            ring
          · have h1 : (⟨y.1 - 1, by omega⟩ : Fin (n + 1)) ≠ x := Ne.symm hxm
            have h2 : (⟨y.1 + 1, by omega⟩ : Fin (n + 1)) ≠ x := Ne.symm hxp
            have h0 : w.jacobiMat y x = 0 := by
              apply w.jacobiMat_apply_eq_zero
              · intro h; exact hxm (Fin.ext (by dsimp; omega))
              · intro h; exact hxp (Fin.ext (by dsimp; omega))
              · omega
              · omega
            simp [h1, h2, h0]
      · have hyn_eq : y.1 = n := by have := y.2; omega
        have hyeq : y = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hyn_eq
        rw [shiftStep_L_of_pos y hy0, shiftStep_R_of_not_lt y hyn]
        by_cases hxm : x = ⟨y.1 - 1, by omega⟩
        · subst hxm
          have hne : y ≠ ⟨y.1 - 1, by omega⟩ :=
            fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
          simp [hne, w.jacobiMat_apply_sub_one hy0]
          ring
        · by_cases hxn : x = y
          · subst hxn
            have hlast : w.jacobiMat x x = w.qR ⟨n, Nat.lt_succ_self n⟩ / Real.sqrt 2 := by
              rw [hyeq]; exact w.jacobiMat_apply_last
            simp only [tensorState_apply, rightEig2_R]
            rw [hlast, Pi.single_eq_of_ne (by
              intro h; have := congrArg Fin.val h; dsimp at this; omega)]
            simp only [hyeq, Pi.single_eq_same, one_mul, zero_mul, mul_zero, zero_add]
            ring
          · have h1 : (⟨y.1 - 1, by omega⟩ : Fin (n + 1)) ≠ x := Ne.symm hxm
            have h2 : y ≠ x := Ne.symm hxn
            have h0 : w.jacobiMat y x = 0 := by
              apply w.jacobiMat_apply_eq_zero
              · intro h; exact hxm (Fin.ext (by dsimp; omega))
              · have := x.2; omega
              · omega
              · intro h; exact hxn (Fin.ext (by omega))
            simp [h1, h2, h0]
    · have hy0_eq : y.1 = 0 := by omega
      have hyeq : y = 0 := Fin.ext hy0_eq
      have hyn : y.1 < n := by have := w.hn; omega
      rw [shiftStep_L_of_not_pos y hy0, shiftStep_R_of_lt y hyn]
      by_cases hx0 : x = y
      · subst hx0
        have hzero : w.jacobiMat x x = -w.qL 0 / Real.sqrt 2 := by
          rw [hyeq]; exact w.jacobiMat_apply_zero
        simp only [tensorState_apply, rightEig2_L]
        rw [hzero, Pi.single_eq_of_ne (i := x) (i' := ⟨x.1 + 1, by omega⟩) (by
          intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        simp only [hyeq, Pi.single_eq_same, one_mul, zero_mul, mul_zero, add_zero]
        ring
      · by_cases hx1 : x = ⟨y.1 + 1, by omega⟩
        · subst hx1
          have hne : y ≠ ⟨y.1 + 1, by omega⟩ :=
            fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
          simp [hne, w.jacobiMat_apply_add_one hyn]
          ring
        · have h1 : y ≠ x := Ne.symm hx0
          have h2 : (⟨y.1 + 1, by omega⟩ : Fin (n + 1)) ≠ x := Ne.symm hx1
          have h0 : w.jacobiMat y x = 0 := by
            apply w.jacobiMat_apply_eq_zero
            · omega
            · intro h; exact hx1 (Fin.ext (by dsimp; omega))
            · intro h; exact hx0 (Fin.ext (by omega))
            · omega
          simp [h1, h2, h0]
  · intro z _ hzy
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hzy]
  · intro hy; exact absurd (Finset.mem_univ y) hy

/-- Action of `U` on a localized mode `|x⟩ ⊗ |w_2⟩`:
`U (|x⟩ ⊗ |w_2⟩) = ν_{2,x} S (|x⟩ ⊗ |w_2⟩)`. -/
theorem evolOp_mulVec_single_rightEig2 (x : Fin (n + 1)) :
    w.evolOp *ᵥ tensorState (Pi.single x 1) (fun _ ↦ rightEig2) =
      w.nu2 x • (shiftOp n *ᵥ tensorState (Pi.single x 1) (fun _ ↦ rightEig2)) := by
  rw [w.evolOp_mulVec]
  have hcoin : w.coinOp *ᵥ tensorState (Pi.single x 1) (fun _ ↦ rightEig2) =
      w.nu2 x • tensorState (Pi.single x 1) (fun _ ↦ rightEig2) := by
    ext ⟨y, j⟩
    rw [w.coinOp_mulVec, Pi.smul_apply, smul_eq_mul, tensorState_apply]
    by_cases hyx : y = x
    · subst hyx
      have hrow := congrFun (w.coinMat_mulVec_rightEig2 y) j
      rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
      simpa using hrow
    · simp [hyx]
  rw [hcoin, Matrix.mulVec_smul]

/-- Inner product `(⟨q_{2,y}| ⊗ ⟨y|) U (|x⟩ ⊗ |w_2⟩) = -ν_{2,x} (B)_{y,x}` (lines 155–158 of
`main.tex`, with corrected sign). -/
theorem inner_leftEig2_evolOp_rightEig2 (y x : Fin (n + 1)) :
    (tensorState (Pi.single y 1) w.leftEig2) ⬝ᵥ
      (w.evolOp *ᵥ tensorState (Pi.single x 1) (fun _ ↦ rightEig2)) =
        -w.nu2 x * w.jacobiMat y x := by
  rw [w.evolOp_mulVec_single_rightEig2, dotProduct_smul, smul_eq_mul]
  have hneg : tensorState (Pi.single y 1) w.leftEig2 =
      -tensorState (Pi.single y 1) (fun z ↦ -w.leftEig2 z) := by
    ext s
    simp only [tensorState_def, Pi.neg_apply, mul_neg, neg_neg]
  rw [hneg, neg_dotProduct, w.inner_negLeftEig2_shiftOp_rightEig2]
  ring

/-! ### 3. Stationary Weights `π` and Symmetrized Jacobi Matrix `J` -/

/-- Unnormalized stationary weight ratio `∏_{y=1}^x q_y(L) / ∏_{y=0}^{x-1} (-q_y(R))`
(line 167 of `main.tex`). -/
def piRatio (x : Fin (n + 1)) : ℝ :=
  ∏ k : Fin x.1, (w.qL ⟨k.1 + 1, by omega⟩ / (-w.qR ⟨k.1, by omega⟩))

/-- Definitional expansion of `CRWPath.piRatio`. -/
theorem piRatio_def (x : Fin (n + 1)) :
    w.piRatio x = ∏ k : Fin x.1, (w.qL ⟨k.1 + 1, by omega⟩ / (-w.qR ⟨k.1, by omega⟩)) := by rfl

@[simp]
theorem piRatio_zero : w.piRatio 0 = 1 := by
  rw [piRatio_def]
  exact Finset.prod_eq_one fun k _ ↦ Fin.elim0 k

theorem piRatio_pos (x : Fin (n + 1)) : 0 < w.piRatio x := by
  rw [piRatio_def]
  exact Finset.prod_pos fun k _ ↦ div_pos (w.qL_pos _) (w.neg_qR_pos _)

theorem piRatio_succ {k : ℕ} (hk : k < n) :
    w.piRatio ⟨k + 1, by omega⟩ =
      w.piRatio ⟨k, by omega⟩ * (w.qL ⟨k + 1, by omega⟩ / (-w.qR ⟨k, by omega⟩)) := by
  simp only [piRatio_def]
  rw [Fin.prod_univ_castSucc]
  rfl

/-- Normalization constant `C_π = (∑_{x=0}^n piRatio(x))⁻¹` (line 169 of `main.tex`). -/
def piConst : ℝ :=
  (∑ x : Fin (n + 1), w.piRatio x)⁻¹

/-- Definitional expansion of `CRWPath.piConst`. -/
theorem piConst_def : w.piConst = (∑ x : Fin (n + 1), w.piRatio x)⁻¹ := by rfl

theorem piConst_pos : 0 < w.piConst := by
  rw [piConst, inv_pos]
  exact Finset.sum_pos (fun x _ ↦ w.piRatio_pos x) Finset.univ_nonempty

/-- Stationary weight `π(x)` on `{0, ..., n}` (lines 166–168 of `main.tex`). -/
def piWeight (x : Fin (n + 1)) : ℝ :=
  w.piRatio x * w.piConst

/-- Definitional expansion of `CRWPath.piWeight`. -/
theorem piWeight_def (x : Fin (n + 1)) : w.piWeight x = w.piRatio x * w.piConst := by rfl

theorem piWeight_pos (x : Fin (n + 1)) : 0 < w.piWeight x :=
  mul_pos (w.piRatio_pos x) w.piConst_pos

theorem sum_piWeight_eq_one : ∑ x : Fin (n + 1), w.piWeight x = 1 := by
  simp_rw [piWeight_def]
  rw [← Finset.sum_mul, piConst, mul_inv_cancel₀]
  exact (Finset.sum_pos (fun x _ ↦ w.piRatio_pos x) Finset.univ_nonempty).ne'

theorem piWeight_succ_mul_neg_qR {k : ℕ} (hk : k < n) :
    w.piWeight ⟨k + 1, by omega⟩ * (-w.qR ⟨k, by omega⟩) =
      w.piWeight ⟨k, by omega⟩ * w.qL ⟨k + 1, by omega⟩ := by
  have hqR : -w.qR ⟨k, by omega⟩ ≠ 0 := (w.neg_qR_pos _).ne'
  rw [piWeight_def, piWeight_def, w.piRatio_succ hk]
  calc w.piRatio ⟨k, by omega⟩ * (w.qL ⟨k + 1, by omega⟩ / -w.qR ⟨k, by omega⟩) *
        w.piConst * -w.qR ⟨k, by omega⟩
      = w.piRatio ⟨k, by omega⟩ * w.qL ⟨k + 1, by omega⟩ * w.piConst *
          ((-w.qR ⟨k, by omega⟩) / (-w.qR ⟨k, by omega⟩)) := by ring
    _ = w.piRatio ⟨k, by omega⟩ * w.piConst * w.qL ⟨k + 1, by omega⟩ := by
        rw [div_self hqR, mul_one]; ring

/-- Diagonal similarity matrix `D_{π^{1/2}} = diag(√π(0), ..., √π(n))` (line 181 of `main.tex`). -/
def diagSqrtPi : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal fun x ↦ Real.sqrt (w.piWeight x)

/-- Definitional expansion of `CRWPath.diagSqrtPi`. -/
theorem diagSqrtPi_def :
    w.diagSqrtPi = Matrix.diagonal fun x ↦ Real.sqrt (w.piWeight x) := by rfl

/-- Inverse diagonal similarity matrix `D_{π^{1/2}}^{-1}` (line 181 of `main.tex`). -/
def diagSqrtPiInv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal fun x ↦ (Real.sqrt (w.piWeight x))⁻¹

/-- Definitional expansion of `CRWPath.diagSqrtPiInv`. -/
theorem diagSqrtPiInv_def :
    w.diagSqrtPiInv = Matrix.diagonal fun x ↦ (Real.sqrt (w.piWeight x))⁻¹ := by rfl

@[simp]
theorem diagSqrtPiInv_mul_diagSqrtPi : w.diagSqrtPiInv * w.diagSqrtPi = 1 := by
  rw [diagSqrtPiInv, diagSqrtPi, Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (w.piWeight_pos i)).ne'
  · rfl

@[simp]
theorem diagSqrtPi_mul_diagSqrtPiInv : w.diagSqrtPi * w.diagSqrtPiInv = 1 := by
  rw [diagSqrtPiInv, diagSqrtPi, Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (w.piWeight_pos i)).ne'
  · rfl

/-- Symmetrized Jacobi matrix `J = D_{π^{1/2}}^{-1} B D_{π^{1/2}}` (line 172 of `main.tex`). -/
def symJacobiMat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  w.diagSqrtPiInv * w.jacobiMat * w.diagSqrtPi

/-- Definitional expansion of `CRWPath.symJacobiMat`. -/
theorem symJacobiMat_def :
    w.symJacobiMat = w.diagSqrtPiInv * w.jacobiMat * w.diagSqrtPi := by rfl

theorem symJacobiMat_apply (i j : Fin (n + 1)) :
    w.symJacobiMat i j =
      (Real.sqrt (w.piWeight i))⁻¹ * w.jacobiMat i j * Real.sqrt (w.piWeight j) := by
  rw [symJacobiMat_def, diagSqrtPiInv, diagSqrtPi, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Explicit off-diagonal formula `(J)_{k+1,k} = (J)_{k,k+1} = √(-q_k(R) q_{k+1}(L)) / √2`
(lines 174–178 of `main.tex`). -/
theorem symJacobiMat_apply_succ_left {k : ℕ} (hk : k < n) :
    w.symJacobiMat ⟨k + 1, by omega⟩ ⟨k, by omega⟩ =
      Real.sqrt (-w.qR ⟨k, by omega⟩ * w.qL ⟨k + 1, by omega⟩) / Real.sqrt 2 := by
  let ik : Fin (n + 1) := ⟨k, by omega⟩
  let ik1 : Fin (n + 1) := ⟨k + 1, by omega⟩
  have hpi_k : 0 < w.piWeight ik := w.piWeight_pos ik
  have hpi_k1 : 0 < w.piWeight ik1 := w.piWeight_pos ik1
  have hqL : 0 < w.qL ik1 := w.qL_pos ik1
  have hbal : w.piWeight ik1 * (-w.qR ik) = w.piWeight ik * w.qL ik1 :=
    w.piWeight_succ_mul_neg_qR hk
  have hsub : w.jacobiMat ik1 ik = w.qL ik1 / Real.sqrt 2 :=
    w.jacobiMat_apply_sub_one (by dsimp [ik1]; omega)
  rw [w.symJacobiMat_apply, hsub]
  have hlhs : Real.sqrt (w.piWeight ik1) * Real.sqrt (-w.qR ik * w.qL ik1) =
      Real.sqrt (w.piWeight ik1 * (-w.qR ik * w.qL ik1)) :=
    (Real.sqrt_mul hpi_k1.le _).symm
  have hrhs : w.qL ik1 * Real.sqrt (w.piWeight ik) =
      Real.sqrt (w.qL ik1 ^ 2 * w.piWeight ik) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hqL.le]
  have hsq : Real.sqrt (w.piWeight ik1) * Real.sqrt (-w.qR ik * w.qL ik1) =
      w.qL ik1 * Real.sqrt (w.piWeight ik) := by
    rw [hlhs, hrhs]
    congr 1
    calc w.piWeight ik1 * (-w.qR ik * w.qL ik1)
        = (w.piWeight ik1 * (-w.qR ik)) * w.qL ik1 := by ring
      _ = (w.piWeight ik * w.qL ik1) * w.qL ik1 := by rw [hbal]
      _ = w.qL ik1 ^ 2 * w.piWeight ik := by ring
  have hs1 : Real.sqrt (w.piWeight ik1) ≠ 0 := (Real.sqrt_pos.mpr hpi_k1).ne'
  dsimp [ik, ik1] at hs1 hsq ⊢
  calc (Real.sqrt (w.piWeight ⟨k + 1, by omega⟩))⁻¹ *
        (w.qL ⟨k + 1, by omega⟩ / Real.sqrt 2) * Real.sqrt (w.piWeight ⟨k, by omega⟩)
      = (w.qL ⟨k + 1, by omega⟩ * Real.sqrt (w.piWeight ⟨k, by omega⟩)) /
          (Real.sqrt (w.piWeight ⟨k + 1, by omega⟩) * Real.sqrt 2) := by ring
    _ = (Real.sqrt (w.piWeight ⟨k + 1, by omega⟩) *
          Real.sqrt (-w.qR ⟨k, by omega⟩ * w.qL ⟨k + 1, by omega⟩)) /
          (Real.sqrt (w.piWeight ⟨k + 1, by omega⟩) * Real.sqrt 2) := by rw [hsq]
    _ = Real.sqrt (-w.qR ⟨k, by omega⟩ * w.qL ⟨k + 1, by omega⟩) / Real.sqrt 2 :=
        mul_div_mul_left _ _ hs1

theorem symJacobiMat_apply_succ_right {k : ℕ} (hk : k < n) :
    w.symJacobiMat ⟨k, by omega⟩ ⟨k + 1, by omega⟩ =
      Real.sqrt (-w.qR ⟨k, by omega⟩ * w.qL ⟨k + 1, by omega⟩) / Real.sqrt 2 := by
  let ik : Fin (n + 1) := ⟨k, by omega⟩
  let ik1 : Fin (n + 1) := ⟨k + 1, by omega⟩
  have hpi_k : 0 < w.piWeight ik := w.piWeight_pos ik
  have hpi_k1 : 0 < w.piWeight ik1 := w.piWeight_pos ik1
  have hqR : 0 < -w.qR ik := w.neg_qR_pos ik
  have hbal : w.piWeight ik1 * (-w.qR ik) = w.piWeight ik * w.qL ik1 :=
    w.piWeight_succ_mul_neg_qR hk
  have hsup : w.jacobiMat ik ik1 = -w.qR ik / Real.sqrt 2 :=
    w.jacobiMat_apply_add_one (by dsimp [ik]; omega)
  rw [w.symJacobiMat_apply, hsup]
  have hlhs : Real.sqrt (w.piWeight ik) * Real.sqrt (-w.qR ik * w.qL ik1) =
      Real.sqrt (w.piWeight ik * (-w.qR ik * w.qL ik1)) :=
    (Real.sqrt_mul hpi_k.le _).symm
  have hrhs : (-w.qR ik) * Real.sqrt (w.piWeight ik1) =
      Real.sqrt ((-w.qR ik) ^ 2 * w.piWeight ik1) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hqR.le]
  have hsq : Real.sqrt (w.piWeight ik) * Real.sqrt (-w.qR ik * w.qL ik1) =
      (-w.qR ik) * Real.sqrt (w.piWeight ik1) := by
    rw [hlhs, hrhs]
    congr 1
    calc w.piWeight ik * (-w.qR ik * w.qL ik1)
        = (-w.qR ik) * (w.piWeight ik * w.qL ik1) := by ring
      _ = (-w.qR ik) * (w.piWeight ik1 * (-w.qR ik)) := by rw [← hbal]
      _ = (-w.qR ik) ^ 2 * w.piWeight ik1 := by ring
  have hs0 : Real.sqrt (w.piWeight ik) ≠ 0 := (Real.sqrt_pos.mpr hpi_k).ne'
  dsimp [ik, ik1] at hs0 hsq ⊢
  calc (Real.sqrt (w.piWeight ⟨k, by omega⟩))⁻¹ *
        (-w.qR ⟨k, by omega⟩ / Real.sqrt 2) * Real.sqrt (w.piWeight ⟨k + 1, by omega⟩)
      = ((-w.qR ⟨k, by omega⟩) * Real.sqrt (w.piWeight ⟨k + 1, by omega⟩)) /
          (Real.sqrt (w.piWeight ⟨k, by omega⟩) * Real.sqrt 2) := by ring
    _ = (Real.sqrt (w.piWeight ⟨k, by omega⟩) *
          Real.sqrt (-w.qR ⟨k, by omega⟩ * w.qL ⟨k + 1, by omega⟩)) /
          (Real.sqrt (w.piWeight ⟨k, by omega⟩) * Real.sqrt 2) := by rw [hsq]
    _ = Real.sqrt (-w.qR ⟨k, by omega⟩ * w.qL ⟨k + 1, by omega⟩) / Real.sqrt 2 :=
        mul_div_mul_left _ _ hs0

theorem symJacobiMat_apply_succ_pos {k : ℕ} (hk : k < n) :
    0 < w.symJacobiMat ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := by
  rw [w.symJacobiMat_apply_succ_right hk]
  exact div_pos (Real.sqrt_pos.mpr (mul_pos (w.neg_qR_pos _) (w.qL_pos _)))
    (Real.sqrt_pos.mpr zero_lt_two)

/-- `J` is real symmetric (`Jᵀ = J`). -/
theorem symJacobiMat_isSymm : w.symJacobiMat.IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases h1 : j.1 + 1 = i.1
    · have hj_lt : j.1 < n := by have := i.2; omega
      have hi_eq : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h1.symm
      rw [hi_eq, w.symJacobiMat_apply_succ_left hj_lt, w.symJacobiMat_apply_succ_right hj_lt]
    · by_cases h2 : i.1 + 1 = j.1
      · have hi_lt : i.1 < n := by have := j.2; omega
        have hj_eq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h2.symm
        rw [hj_eq, w.symJacobiMat_apply_succ_right hi_lt, w.symJacobiMat_apply_succ_left hi_lt]
      · have h0a : w.jacobiMat j i = 0 :=
          w.jacobiMat_apply_eq_zero h2 h1 (by omega) (by omega)
        have h0b : w.jacobiMat i j = 0 :=
          w.jacobiMat_apply_eq_zero h1 h2 (by omega) (by omega)
        simp [symJacobiMat_apply, h0a, h0b]

/-- `J` is Hermitian over `ℝ`. -/
theorem symJacobiMat_isHermitian : w.symJacobiMat.IsHermitian :=
  w.symJacobiMat_isSymm

/-! ### 4. Isospectrality (`Lemma 3.2`) and Simple Spectrum (`Proposition 3.1`) -/

/-- **Lemma 3.2**: `v` is a `λ`-eigenvector of `B` if and only if
`D_{π^{1/2}}^{-1} v` is a `λ`-eigenvector of `J`. -/
theorem jacobiMat_mulVec_iff_symJacobiMat_mulVec (v : Fin (n + 1) → ℝ) (lam : ℝ) :
    w.jacobiMat *ᵥ v = lam • v ↔
      w.symJacobiMat *ᵥ (w.diagSqrtPiInv *ᵥ v) = lam • (w.diagSqrtPiInv *ᵥ v) := by
  constructor
  · intro hv
    rw [symJacobiMat_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec v w.diagSqrtPi w.diagSqrtPiInv, w.diagSqrtPi_mul_diagSqrtPiInv,
      Matrix.one_mulVec, hv, Matrix.mulVec_smul]
  · intro hu
    have h1 := congrArg (fun z ↦ w.diagSqrtPi *ᵥ z) hu
    rw [Matrix.mulVec_smul, symJacobiMat_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec _ w.diagSqrtPi w.diagSqrtPiInv, w.diagSqrtPi_mul_diagSqrtPiInv,
      Matrix.one_mulVec, Matrix.mulVec_mulVec v w.diagSqrtPi w.diagSqrtPiInv,
      w.diagSqrtPi_mul_diagSqrtPiInv, Matrix.one_mulVec] at h1
    exact h1

/-- **Lemma 3.2**: `B` and `J` have the exact same eigenvalues. -/
theorem hasEigenvalue_jacobiMat_iff_symJacobiMat (lam : ℝ) :
    (∃ v : Fin (n + 1) → ℝ, v ≠ 0 ∧ w.jacobiMat *ᵥ v = lam • v) ↔
      (∃ u : Fin (n + 1) → ℝ, u ≠ 0 ∧ w.symJacobiMat *ᵥ u = lam • u) := by
  constructor
  · rintro ⟨v, hv0, hv⟩
    refine ⟨w.diagSqrtPiInv *ᵥ v, ?_, (w.jacobiMat_mulVec_iff_symJacobiMat_mulVec v lam).mp hv⟩
    intro h0
    apply hv0
    calc v = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (w.diagSqrtPi * w.diagSqrtPiInv) *ᵥ v := by rw [w.diagSqrtPi_mul_diagSqrtPiInv]
      _ = w.diagSqrtPi *ᵥ (w.diagSqrtPiInv *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  · rintro ⟨u, hu0, hu⟩
    refine ⟨w.diagSqrtPi *ᵥ u, ?_, ?_⟩
    · intro h0
      apply hu0
      calc u = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
        _ = (w.diagSqrtPiInv * w.diagSqrtPi) *ᵥ u := by rw [w.diagSqrtPiInv_mul_diagSqrtPi]
        _ = w.diagSqrtPiInv *ᵥ (w.diagSqrtPi *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    · rw [w.jacobiMat_mulVec_iff_symJacobiMat_mulVec]
      have hinv : w.diagSqrtPiInv *ᵥ (w.diagSqrtPi *ᵥ u) = u := by
        rw [Matrix.mulVec_mulVec, w.diagSqrtPiInv_mul_diagSqrtPi, Matrix.one_mulVec]
      rwa [hinv]

/-- Row action of `J` on `u : Fin (n + 1) → ℝ`. -/
private lemma symJacobiMat_mulVec_apply (u : Fin (n + 1) → ℝ) (x : Fin (n + 1)) :
    (w.symJacobiMat *ᵥ u) x =
      (if hx0 : 0 < x.1 then w.symJacobiMat x ⟨x.1 - 1, by omega⟩ * u ⟨x.1 - 1, by omega⟩
        else 0) +
      w.symJacobiMat x x * u x +
      (if hxn : x.1 < n then w.symJacobiMat x ⟨x.1 + 1, by omega⟩ * u ⟨x.1 + 1, by omega⟩
        else 0) := by
  have hdiag (d : Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℝ) (z : Fin (n + 1)) :
      (Matrix.diagonal d *ᵥ v) z = d z * v z := by
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal]
  have h1 : w.symJacobiMat *ᵥ u = w.diagSqrtPiInv *ᵥ (w.jacobiMat *ᵥ (w.diagSqrtPi *ᵥ u)) := by
    rw [symJacobiMat_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [h1, diagSqrtPiInv, diagSqrtPi, hdiag, w.jacobiMat_mulVec_apply]
  simp only [hdiag]
  by_cases hx0 : 0 < x.1
  · by_cases hxn : x.1 < n
    · rw [dite_eq_left hx0, dite_eq_left hxn, dite_eq_left hx0, dite_eq_left hxn]
      simp [symJacobiMat_apply, w.jacobiMat_apply_sub_one hx0, w.jacobiMat_apply_add_one hxn,
        w.jacobiMat_apply_eq_zero (i := x) (j := x) (by omega) (by omega) (by omega) (by omega)]
      ring
    · have hxn_eq : x.1 = n := by have := x.2; omega
      have hxeq : x = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hxn_eq
      rw [dite_eq_left hx0, dite_eq_right hxn, dite_eq_left hx0, dite_eq_right hxn]
      simp only [symJacobiMat_apply, hxeq]
      simp only [w.jacobiMat_apply_sub_one (x := ⟨n, Nat.lt_succ_self n⟩) w.hn,
        w.jacobiMat_apply_last]
      ring
  · have hx0_eq : x.1 = 0 := by omega
    have hxeq : x = 0 := Fin.ext hx0_eq
    have hxn : x.1 < n := by have := w.hn; omega
    rw [dite_eq_right hx0, dite_eq_left hxn, dite_eq_right hx0, dite_eq_left hxn]
    simp only [symJacobiMat_apply, hxeq]
    simp only [w.jacobiMat_apply_add_one (x := 0) w.hn, w.jacobiMat_apply_zero]
    ring

/-- Any eigenvector `u` of `J` whose `0`-th coordinate vanishes is identically zero. -/
private lemma eq_zero_of_symJacobiMat_mulVec_eq_of_zero {lam : ℝ} {u : Fin (n + 1) → ℝ}
    (hu : w.symJacobiMat *ᵥ u = lam • u) (hu0 : u 0 = 0) : u = 0 := by
  have hall : ∀ k : ℕ, (hk : k ≤ n) → u ⟨k, by omega⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      cases k with
      | zero => exact hu0
      | succ m =>
        have hm_lt : m < n := by omega
        have hm_zero : u ⟨m, by omega⟩ = 0 := ih m (Nat.lt_succ_self m) (by omega)
        have hrow := congrFun hu ⟨m, by omega⟩
        rw [symJacobiMat_mulVec_apply w, Pi.smul_apply, smul_eq_mul, dite_eq_left hm_lt] at hrow
        have hsup_ne : w.symJacobiMat ⟨m, by omega⟩ ⟨m + 1, by omega⟩ ≠ 0 :=
          (w.symJacobiMat_apply_succ_pos hm_lt).ne'
        by_cases hm0 : 0 < m
        · have hm1_zero : u ⟨m - 1, by omega⟩ = 0 := ih (m - 1) (by omega) (by omega)
          rw [dite_eq_left hm0] at hrow
          dsimp at hrow
          rw [hm_zero, hm1_zero] at hrow
          simp only [mul_zero, add_zero, zero_add] at hrow
          exact (mul_eq_zero.mp hrow).resolve_left hsup_ne
        · have hmeq : m = 0 := by omega
          subst hmeq
          rw [dite_eq_right (Nat.lt_irrefl 0)] at hrow
          have h0 : u (0 : Fin (n + 1)) = 0 := hm_zero
          dsimp at hrow
          rw [h0] at hrow
          simp only [mul_zero, add_zero, zero_add] at hrow
          exact (mul_eq_zero.mp hrow).resolve_left hsup_ne
  ext ⟨k, hk⟩
  exact hall k (by omega)

/-- The `n + 1` eigenvalues of `J` from `Matrix.IsHermitian.eigenvalues` are pairwise distinct. -/
theorem symJacobiMat_eigenvalues_injective :
    Function.Injective w.symJacobiMat_isHermitian.eigenvalues := by
  intro i j hij
  by_contra hne
  let ei := w.symJacobiMat_isHermitian.eigenvectorBasis i
  let ej := w.symJacobiMat_isHermitian.eigenvectorBasis j
  have hei : w.symJacobiMat *ᵥ (ei : Fin (n + 1) → ℝ) =
      w.symJacobiMat_isHermitian.eigenvalues i • (ei : Fin (n + 1) → ℝ) :=
    w.symJacobiMat_isHermitian.mulVec_eigenvectorBasis i
  have hej : w.symJacobiMat *ᵥ (ej : Fin (n + 1) → ℝ) =
      w.symJacobiMat_isHermitian.eigenvalues i • (ej : Fin (n + 1) → ℝ) := by
    rw [hij]
    exact w.symJacobiMat_isHermitian.mulVec_eigenvectorBasis j
  let diff : Fin (n + 1) → ℝ := ej 0 • (ei : Fin (n + 1) → ℝ) - ei 0 • (ej : Fin (n + 1) → ℝ)
  have hdiff_eig : w.symJacobiMat *ᵥ diff = w.symJacobiMat_isHermitian.eigenvalues i • diff := by
    dsimp [diff]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hei, hej]
    module
  have hdiff0 : diff 0 = 0 := by simp [diff]; ring
  have hdiff_zero : diff = 0 := eq_zero_of_symJacobiMat_mulVec_eq_of_zero w hdiff_eig hdiff0
  have horth : inner ℝ ei ej = 0 :=
    w.symJacobiMat_isHermitian.eigenvectorBasis.orthonormal.2 hne
  have hinner_eq : (ei : Fin (n + 1) → ℝ) ⬝ᵥ (ej : Fin (n + 1) → ℝ) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    simpa [dotProduct_comm] using horth
  have hnorm_i : (ei : Fin (n + 1) → ℝ) ⬝ᵥ (ei : Fin (n + 1) → ℝ) = 1 := by
    have h1 := w.symJacobiMat_isHermitian.eigenvectorBasis.orthonormal.1 i
    have h2 : inner ℝ ei ei = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, h1, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
    simpa using h2
  have hnorm_j : (ej : Fin (n + 1) → ℝ) ⬝ᵥ (ej : Fin (n + 1) → ℝ) = 1 := by
    have h1 := w.symJacobiMat_isHermitian.eigenvectorBasis.orthonormal.1 j
    have h2 : inner ℝ ej ej = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, h1, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
    simpa using h2
  have hdot1 : (ei : Fin (n + 1) → ℝ) ⬝ᵥ diff = 0 := by rw [hdiff_zero, dotProduct_zero]
  have hdot2 : (ej : Fin (n + 1) → ℝ) ⬝ᵥ diff = 0 := by rw [hdiff_zero, dotProduct_zero]
  dsimp [diff] at hdot1 hdot2
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    hnorm_i, hinner_eq] at hdot1
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (ej : Fin (n + 1) → ℝ) (ei : Fin (n + 1) → ℝ), hinner_eq, hnorm_j] at hdot2
  have hej0 : ej 0 = 0 := by linarith
  have hei0 : ei 0 = 0 := by linarith
  have hei_zero : (ei : Fin (n + 1) → ℝ) = 0 :=
    eq_zero_of_symJacobiMat_mulVec_eq_of_zero w hei hei0
  rw [hei_zero, zero_dotProduct] at hnorm_i
  exact zero_ne_one hnorm_i

/-- Finite set of eigenvalues of `J`. -/
def symEigFinset : Finset ℝ :=
  Finset.univ.image w.symJacobiMat_isHermitian.eigenvalues

/-- Definitional expansion of `CRWPath.symEigFinset`. -/
theorem symEigFinset_def :
    w.symEigFinset = Finset.univ.image w.symJacobiMat_isHermitian.eigenvalues := by rfl

theorem card_symEigFinset : w.symEigFinset.card = n + 1 := by
  rw [symEigFinset, Finset.card_image_of_injective _ w.symJacobiMat_eigenvalues_injective,
    Finset.card_univ, Fintype.card_fin]

/-- Strictly decreasing real eigenvalues `λ_0 > λ_1 > ... > λ_n` of `B` (0-indexed in Lean,
corresponding to `λ_1 > ... > λ_{n+1}` in `Proposition 3.1` of `main.tex`). -/
def jacobiEigVal (m : Fin (n + 1)) : ℝ :=
  (w.symEigFinset.orderIsoOfFin w.card_symEigFinset ⟨n - m.1, by omega⟩ : ℝ)

/-- Definitional expansion of `CRWPath.jacobiEigVal`. -/
theorem jacobiEigVal_def (m : Fin (n + 1)) :
    w.jacobiEigVal m =
      (w.symEigFinset.orderIsoOfFin w.card_symEigFinset ⟨n - m.1, by omega⟩ : ℝ) := by rfl

/-- **Proposition 3.1**: The `n + 1` real eigenvalues `jacobiEigVal m` of `B`
are strictly decreasing (`λ_0 > λ_1 > ... > λ_n`), hence pairwise distinct. -/
theorem jacobiEigVal_strictAnti : StrictAnti w.jacobiEigVal := by
  intro m₁ m₂ hm
  have hrev : (⟨n - m₂.1, by omega⟩ : Fin (n + 1)) < ⟨n - m₁.1, by omega⟩ := by
    rw [Fin.lt_def] at hm ⊢
    dsimp
    omega
  exact Subtype.coe_lt_coe.mpr ((w.symEigFinset.orderIsoOfFin w.card_symEigFinset).strictMono hrev)

theorem jacobiEigVal_injective : Function.Injective w.jacobiEigVal :=
  w.jacobiEigVal_strictAnti.injective

theorem jacobiEigVal_mem_symEigFinset (m : Fin (n + 1)) :
    w.jacobiEigVal m ∈ w.symEigFinset :=
  (w.symEigFinset.orderIsoOfFin w.card_symEigFinset ⟨n - m.1, by omega⟩).2

/-- Index in `Fin (n + 1)` of the `m`-th ordered eigenvalue in `symJacobiMat_isHermitian`. -/
private def jacobiBasisIdx (m : Fin (n + 1)) : Fin (n + 1) :=
  Classical.choose (Finset.mem_image.mp (w.jacobiEigVal_mem_symEigFinset m))

private lemma eigenvalues_jacobiBasisIdx (m : Fin (n + 1)) :
    w.symJacobiMat_isHermitian.eigenvalues (w.jacobiBasisIdx m) = w.jacobiEigVal m :=
  (Classical.choose_spec (Finset.mem_image.mp (w.jacobiEigVal_mem_symEigFinset m))).2

/-- Unnormalized eigenvector `D_{π^{1/2}} e_m` of `B`. -/
private def unnormJacobiEigVec (m : Fin (n + 1)) : Fin (n + 1) → ℝ :=
  w.diagSqrtPi *ᵥ (w.symJacobiMat_isHermitian.eigenvectorBasis (w.jacobiBasisIdx m) :
    Fin (n + 1) → ℝ)

private lemma unnormJacobiEigVec_ne_zero (m : Fin (n + 1)) :
    w.unnormJacobiEigVec m ≠ 0 := by
  intro h0
  let e := w.symJacobiMat_isHermitian.eigenvectorBasis (w.jacobiBasisIdx m)
  have he_zero : (e : Fin (n + 1) → ℝ) = 0 := by
    calc (e : Fin (n + 1) → ℝ)
        = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ (e : Fin (n + 1) → ℝ) :=
          (Matrix.one_mulVec _).symm
      _ = (w.diagSqrtPiInv * w.diagSqrtPi) *ᵥ (e : Fin (n + 1) → ℝ) := by
          rw [w.diagSqrtPiInv_mul_diagSqrtPi]
      _ = w.diagSqrtPiInv *ᵥ w.unnormJacobiEigVec m :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have h1 := w.symJacobiMat_isHermitian.eigenvectorBasis.orthonormal.1 (w.jacobiBasisIdx m)
  have hnorm : ‖e‖ = 0 := by
    rw [EuclideanSpace.norm_eq]
    simp [he_zero]
  rw [hnorm] at h1
  exact zero_ne_one h1

private lemma unnormJacobiEigVec_zero_ne_zero (m : Fin (n + 1)) :
    w.unnormJacobiEigVec m 0 ≠ 0 := by
  intro h0
  let e : Fin (n + 1) → ℝ :=
    (w.symJacobiMat_isHermitian.eigenvectorBasis (w.jacobiBasisIdx m) : Fin (n + 1) → ℝ)
  have he_eig : w.symJacobiMat *ᵥ e = w.jacobiEigVal m • e := by
    rw [w.symJacobiMat_isHermitian.mulVec_eigenvectorBasis, w.eigenvalues_jacobiBasisIdx]
  have hu0 : Real.sqrt (w.piWeight 0) * e 0 = 0 := by
    simpa [unnormJacobiEigVec, diagSqrtPi, Matrix.mulVec_diagonal] using h0
  have he0 : e 0 = 0 :=
    (mul_eq_zero.mp hu0).resolve_left (Real.sqrt_pos.mpr (w.piWeight_pos 0)).ne'
  have he_zero : e = 0 := w.eq_zero_of_symJacobiMat_mulVec_eq_of_zero he_eig he0
  apply w.unnormJacobiEigVec_ne_zero m
  simp [unnormJacobiEigVec, e, he_zero]

/-- Euclidean norm `‖D_{π^{1/2}} e_m‖₂`. -/
private def unnormJacobiEigVecNorm (m : Fin (n + 1)) : ℝ :=
  Real.sqrt (∑ x : Fin (n + 1), (w.unnormJacobiEigVec m x) ^ 2)

private lemma unnormJacobiEigVecNorm_pos (m : Fin (n + 1)) :
    0 < w.unnormJacobiEigVecNorm m := by
  rw [unnormJacobiEigVecNorm, Real.sqrt_pos]
  by_contra hle
  push Not at hle
  have hsum0 : ∑ x : Fin (n + 1), (w.unnormJacobiEigVec m x) ^ 2 = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun x _ ↦ sq_nonneg _)
  have hall : ∀ x ∈ (Finset.univ : Finset (Fin (n + 1))), (w.unnormJacobiEigVec m x) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ sq_nonneg _).mp hsum0
  apply w.unnormJacobiEigVec_ne_zero m
  ext x
  exact sq_eq_zero_iff.mp (hall x (Finset.mem_univ x))

/-- Canonical sign factor orienting `jacobiEigVec m` so that `0 < jacobiEigVec m 0`. -/
private def jacobiEigVecSign (m : Fin (n + 1)) : ℝ :=
  if 0 < w.unnormJacobiEigVec m 0 then 1 else -1

private lemma jacobiEigVecSign_sq (m : Fin (n + 1)) : (w.jacobiEigVecSign m) ^ 2 = 1 := by
  by_cases h : 0 < w.unnormJacobiEigVec m 0 <;> simp [jacobiEigVecSign, h]

/-- Normalized eigenvector `v_m = ^T[v_m(0), ..., v_m(n)]` of `B` corresponding to
`jacobiEigVal m` (`∑ x, (v_m x)^2 = 1`), oriented so `v_m(0) > 0`. -/
def jacobiEigVec (m : Fin (n + 1)) (x : Fin (n + 1)) : ℝ :=
  (w.jacobiEigVecSign m * (w.unnormJacobiEigVecNorm m)⁻¹) * w.unnormJacobiEigVec m x

theorem jacobiEigVec_zero_pos (m : Fin (n + 1)) : 0 < w.jacobiEigVec m 0 := by
  have hne : w.unnormJacobiEigVec m 0 ≠ 0 := w.unnormJacobiEigVec_zero_ne_zero m
  have hnorm : 0 < (w.unnormJacobiEigVecNorm m)⁻¹ := inv_pos.mpr (w.unnormJacobiEigVecNorm_pos m)
  rw [jacobiEigVec, jacobiEigVecSign]
  by_cases h : 0 < w.unnormJacobiEigVec m 0
  · simp only [h, ↓reduceIte, one_mul]
    exact mul_pos hnorm h
  · have hlt : w.unnormJacobiEigVec m 0 < 0 := lt_of_le_of_ne (not_lt.mp h) hne
    simp only [h, ↓reduceIte, neg_mul, one_mul]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hnorm hlt)

/-- `B v_m = λ_m v_m`. -/
theorem jacobiMat_mulVec_jacobiEigVec (m : Fin (n + 1)) :
    w.jacobiMat *ᵥ w.jacobiEigVec m = w.jacobiEigVal m • w.jacobiEigVec m := by
  have heq : w.jacobiEigVec m =
      (w.jacobiEigVecSign m * (w.unnormJacobiEigVecNorm m)⁻¹) • w.unnormJacobiEigVec m := by rfl
  rw [heq, Matrix.mulVec_smul]
  have hun : w.jacobiMat *ᵥ w.unnormJacobiEigVec m =
      w.jacobiEigVal m • w.unnormJacobiEigVec m := by
    rw [w.jacobiMat_mulVec_iff_symJacobiMat_mulVec]
    have hinv : w.diagSqrtPiInv *ᵥ w.unnormJacobiEigVec m =
        (w.symJacobiMat_isHermitian.eigenvectorBasis (w.jacobiBasisIdx m) :
          Fin (n + 1) → ℝ) := by
      rw [unnormJacobiEigVec, Matrix.mulVec_mulVec, w.diagSqrtPiInv_mul_diagSqrtPi,
        Matrix.one_mulVec]
    rw [hinv, w.symJacobiMat_isHermitian.mulVec_eigenvectorBasis, w.eigenvalues_jacobiBasisIdx]
  rw [hun, smul_smul, mul_comm, ← smul_smul]

/-- Normalization `‖v_m‖² = ∑_{x=0}^n v_m(x)² = 1`. -/
theorem sum_sq_jacobiEigVec (m : Fin (n + 1)) :
    ∑ x : Fin (n + 1), (w.jacobiEigVec m x) ^ 2 = 1 := by
  simp_rw [jacobiEigVec, mul_pow]
  rw [← Finset.mul_sum, w.jacobiEigVecSign_sq m, one_mul, inv_pow,
    ← Real.sq_sqrt (Finset.sum_nonneg fun x _ ↦ sq_nonneg _), ← unnormJacobiEigVecNorm]
  exact inv_mul_cancel₀ (sq_pos_of_pos (w.unnormJacobiEigVecNorm_pos m)).ne'

theorem jacobiEigVec_ne_zero (m : Fin (n + 1)) : w.jacobiEigVec m ≠ 0 := by
  intro h0
  have h1 := w.sum_sq_jacobiEigVec m
  simp [h0] at h1

/-- Simplicity of the eigenspaces of `B`: every `λ_m`-eigenvector of `B` is a scalar multiple of
`v_m`. -/
theorem eq_smul_jacobiEigVec_of_mulVec_eq {m : Fin (n + 1)} {u : Fin (n + 1) → ℝ}
    (hu : w.jacobiMat *ᵥ u = w.jacobiEigVal m • u) :
    ∃ c : ℝ, u = c • w.jacobiEigVec m := by
  let uJ := w.diagSqrtPiInv *ᵥ u
  let vJ := w.diagSqrtPiInv *ᵥ w.jacobiEigVec m
  have huJ : w.symJacobiMat *ᵥ uJ = w.jacobiEigVal m • uJ :=
    (w.jacobiMat_mulVec_iff_symJacobiMat_mulVec u _).mp hu
  have hvJ : w.symJacobiMat *ᵥ vJ = w.jacobiEigVal m • vJ :=
    (w.jacobiMat_mulVec_iff_symJacobiMat_mulVec (w.jacobiEigVec m) _).mp
      (w.jacobiMat_mulVec_jacobiEigVec m)
  have hvJ0 : vJ 0 ≠ 0 := by
    intro h0
    have hvJ_zero : vJ = 0 := w.eq_zero_of_symJacobiMat_mulVec_eq_of_zero hvJ h0
    apply w.jacobiEigVec_ne_zero m
    calc w.jacobiEigVec m
        = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ w.jacobiEigVec m :=
          (Matrix.one_mulVec _).symm
      _ = (w.diagSqrtPi * w.diagSqrtPiInv) *ᵥ w.jacobiEigVec m := by
          rw [w.diagSqrtPi_mul_diagSqrtPiInv]
      _ = w.diagSqrtPi *ᵥ vJ := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hvJ_zero, Matrix.mulVec_zero]
  let c : ℝ := uJ 0 / vJ 0
  let diff := uJ - c • vJ
  have hdiff_eig : w.symJacobiMat *ᵥ diff = w.jacobiEigVal m • diff := by
    dsimp [diff]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, huJ, hvJ]
    module
  have hdiff0 : diff 0 = 0 := by
    simp only [diff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
    field_simp [hvJ0]
    ring
  have hdiff_zero : diff = 0 := w.eq_zero_of_symJacobiMat_mulVec_eq_of_zero hdiff_eig hdiff0
  have huJ_eq : uJ = c • vJ := sub_eq_zero.mp hdiff_zero
  refine ⟨c, ?_⟩
  calc u = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
    _ = (w.diagSqrtPi * w.diagSqrtPiInv) *ᵥ u := by rw [w.diagSqrtPi_mul_diagSqrtPiInv]
    _ = w.diagSqrtPi *ᵥ uJ := (Matrix.mulVec_mulVec _ _ _).symm
    _ = w.diagSqrtPi *ᵥ (c • vJ) := by rw [huJ_eq]
    _ = c • (w.diagSqrtPi *ᵥ vJ) := Matrix.mulVec_smul _ _ _
    _ = c • ((w.diagSqrtPi * w.diagSqrtPiInv) *ᵥ w.jacobiEigVec m) := by
        rw [← Matrix.mulVec_mulVec]
    _ = c • w.jacobiEigVec m := by rw [w.diagSqrtPi_mul_diagSqrtPiInv, Matrix.one_mulVec]

end CRWPath

end

end Papers.arxiv_2310_20220
