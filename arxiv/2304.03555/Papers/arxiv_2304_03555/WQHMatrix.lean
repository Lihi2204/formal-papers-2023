/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Francesco Belardo, Antonina P.
   Khramova, "A switching method for constructing cospectral gain graphs", arXiv:2304.03555,
   https://arxiv.org/abs/2304.03555, DOI: https://doi.org/10.1016/j.disc.2023.113838. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03555.WQHPartition

/-!
# WQH Reflection Matrix `Q_α` and Block Conjugation

Block-reflection matrix `Q_α = diag(I_{n_0}, Q_{n_1}, …, Q_{n_k})` associated to a vertex
partition `(C₀, C)` over any ring `α` equipped with `[Module ℚ α]`:

1. **Definition and entrywise formulas (`wqhCoeff`, `wqhMatrix`)**:
   - Rational coefficients `wqhCoeff` and matrix `wqhMatrix α k C₀ C`, together with entrywise
     evaluation across `C₀`, same diagonal subblocks `C i a × C i a`, complementary paired
     subblocks `C i a × C i b`, and distinct pair blocks `C i a × C j b`.
2. **Algebraic properties**:
   - Symmetry (`wqhMatrix_transpose`), Hermitianity (`wqhMatrix_conjTranspose`,
     `isHermitian_wqhMatrix`), ring-homomorphism preservation (`map_wqhMatrix`), and scalar-subring
     containment (`wqhMatrix_mem_range_singleOneRingHom`).
3. **Block-entry conjugation and involution**:
   - Explicit conjugation formulas on `C₀ × C₀`, `C₀ × C j b`, `C i a × C₀`, and `C i a × C j b`
     (reducing interior block conjugation to `Matrix.wqhBlock_mul_conj_eq`), yielding the
     involution identity `wqhMatrix_mul_self`.

## Main declarations

* `Papers.arxiv_2304_03555.wqhCoeff`, `Papers.arxiv_2304_03555.wqhMatrix`,
  `Papers.arxiv_2304_03555.wqhMatrix_transpose`,
  `Papers.arxiv_2304_03555.wqhMatrix_conjTranspose`,
  `Papers.arxiv_2304_03555.isHermitian_wqhMatrix`, `Papers.arxiv_2304_03555.map_wqhMatrix`,
  `Papers.arxiv_2304_03555.wqhMatrix_mem_range_singleOneRingHom`.
* `Papers.arxiv_2304_03555.wqhMatrix_mul_conj_apply_C₀_C₀`,
  `Papers.arxiv_2304_03555.wqhMatrix_mul_conj_apply_C₀_C`,
  `Papers.arxiv_2304_03555.wqhMatrix_mul_conj_apply_C₀_C_of_sum_eq`,
  `Papers.arxiv_2304_03555.wqhMatrix_mul_conj_apply_C₀_C_of_const`,
  `Papers.arxiv_2304_03555.wqhMatrix_mul_conj_apply_C_C₀`,
  `Papers.arxiv_2304_03555.wqhMatrix_mul_conj_apply_C_C₀_of_sum_eq`,
  `Papers.arxiv_2304_03555.wqhMatrix_mul_conj_apply_C_C₀_of_const`,
  `Papers.arxiv_2304_03555.wqhBlock_mul_conj_eq`,
  `Papers.arxiv_2304_03555.wqhMatrix_mul_conj_apply_C_C`,
  `Papers.arxiv_2304_03555.wqhMatrix_mul_self`.

## Source correspondence

* `main.tex` (lines 211–245): `Q_α` and block conjugation via
  `\label{l:block}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_03555

open scoped Matrix GroupStarAlgebra

/-! ### 1. Rational Coefficients and Matrix Definition -/

section WQHMatrix

/-- Rational entry `(u, v)` of the WQH reflection matrix `Q_α` (`main.tex` lines 211–219). -/
noncomputable def wqhCoeff {V : Type*} (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V)
    (u v : V) : ℚ := by
  classical
  exact (if u = v then (1 : ℚ) else 0) +
    if u ∉ C₀ ∧ v ∉ C₀ then
      ∑ i : Fin k,
        (if (u ∈ C i 0 ∧ v ∈ C i 1) ∨ (u ∈ C i 1 ∧ v ∈ C i 0) then ((C i 0).card : ℚ)⁻¹
         else if (u ∈ C i 0 ∧ v ∈ C i 0) ∨ (u ∈ C i 1 ∧ v ∈ C i 1) then -((C i 0).card : ℚ)⁻¹
         else 0)
    else 0

private lemma wqhCoeff_symm {V : Type*} (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V)
    (u v : V) : wqhCoeff k C₀ C v u = wqhCoeff k C₀ C u v := by
  classical
  dsimp only [wqhCoeff]
  have h0 : (v = u) ↔ (u = v) := eq_comm
  have h1 : (v ∉ C₀ ∧ u ∉ C₀) ↔ (u ∉ C₀ ∧ v ∉ C₀) := and_comm
  have ha : ∀ i, ((v ∈ C i 0 ∧ u ∈ C i 1) ∨ (v ∈ C i 1 ∧ u ∈ C i 0)) ↔
      ((u ∈ C i 0 ∧ v ∈ C i 1) ∨ (u ∈ C i 1 ∧ v ∈ C i 0)) := fun _ ↦ by tauto
  have hb : ∀ i, ((v ∈ C i 0 ∧ u ∈ C i 0) ∨ (v ∈ C i 1 ∧ u ∈ C i 1)) ↔
      ((u ∈ C i 0 ∧ v ∈ C i 0) ∨ (u ∈ C i 1 ∧ v ∈ C i 1)) := fun _ ↦ by tauto
  simp only [h0, h1, ha, hb]

/-- The block-reflection matrix `Q_α = diag(I_{n_0}, Q_{n_1}, …, Q_{n_k})` (`main.tex` lines
211–219) over any ring `α` equipped with a `ℚ`-module structure. -/
noncomputable def wqhMatrix {V : Type*} (α : Type*) [Ring α] [Module ℚ α] (k : ℕ)
    (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) : Matrix V V α :=
  Matrix.of fun u v ↦ wqhCoeff k C₀ C u v • (1 : α)

/-- Definitional formula for `wqhMatrix`. -/
theorem wqhMatrix_def {V : Type*} (α : Type*) [Ring α] [Module ℚ α] (k : ℕ)
    (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) :
    wqhMatrix α k C₀ C = Matrix.of fun u v ↦ wqhCoeff k C₀ C u v • (1 : α) := rfl

section Entrywise

variable {V : Type*} (α : Type*) [Ring α] [Module ℚ α]
  {k : ℕ} {C₀ : Finset V} {C : Fin k → Fin 2 → Finset V}

/-- Entry of `wqhMatrix α k C₀ C` when the row index `u` lies in `C₀`. -/
theorem wqhMatrix_apply_C₀_left [DecidableEq V] {u : V} (hu : u ∈ C₀) (v : V) :
    wqhMatrix α k C₀ C u v = if u = v then (1 : α) else 0 := by
  classical
  dsimp only [wqhMatrix, Matrix.of_apply, wqhCoeff]
  simp only [hu, not_true_eq_false, false_and, ↓reduceIte, add_zero]
  by_cases huv : u = v <;> simp [huv]

/-- Entry of `wqhMatrix α k C₀ C` when the column index `v` lies in `C₀`. -/
theorem wqhMatrix_apply_C₀_right [DecidableEq V] (u : V) {v : V} (hv : v ∈ C₀) :
    wqhMatrix α k C₀ C u v = if u = v then (1 : α) else 0 := by
  classical
  have h := wqhMatrix_apply_C₀_left α (k := k) (C := C) hv u
  simp only [wqhMatrix_def, Matrix.of_apply, wqhCoeff_symm] at h ⊢
  rcases eq_or_ne u v with rfl | huv
  · simpa using h
  · simpa [huv, huv.symm] using h

/-- Entry of `wqhMatrix α k C₀ C` on `C₀ × C₀ᶜ`. -/
theorem wqhMatrix_apply_C₀_not_C₀ {u v : V} (hu : u ∈ C₀) (hv : v ∉ C₀) :
    wqhMatrix α k C₀ C u v = 0 := by
  classical simp [wqhMatrix_apply_C₀_left α hu v, show u ≠ v from fun h ↦ hv (h ▸ hu)]

/-- Entry of `wqhMatrix α k C₀ C` on `C₀ᶜ × C₀`. -/
theorem wqhMatrix_apply_not_C₀_C₀ {u v : V} (hu : u ∉ C₀) (hv : v ∈ C₀) :
    wqhMatrix α k C₀ C u v = 0 := by
  classical simp [wqhMatrix_apply_C₀_right α u hv, show u ≠ v from fun h ↦ hu (h ▸ hv)]

private lemma wqhCoeff_eq_of_not_C₀ [DecidableEq V] {k : ℕ} {C₀ : Finset V}
    {C : Fin k → Fin 2 → Finset V} {u v : V} (hu : u ∉ C₀) (hv : v ∉ C₀) (q : ℚ)
    (hq : (∑ j : Fin k,
      (if (u ∈ C j 0 ∧ v ∈ C j 1) ∨ (u ∈ C j 1 ∧ v ∈ C j 0) then ((C j 0).card : ℚ)⁻¹
       else if (u ∈ C j 0 ∧ v ∈ C j 0) ∨ (u ∈ C j 1 ∧ v ∈ C j 1) then -((C j 0).card : ℚ)⁻¹
       else 0)) = q) :
    wqhCoeff k C₀ C u v = (if u = v then (1 : ℚ) else 0) + q := by
  classical
  dsimp only [wqhCoeff]
  simp only [hu, hv, not_false_eq_true, and_self, ↓reduceIte]
  convert congrArg ((if u = v then (1 : ℚ) else 0) + ·) hq

/-- Entry of `wqhMatrix α k C₀ C` inside the same diagonal subblock `C i a × C i a`. -/
theorem wqhMatrix_apply_C_same_same [Fintype V] [DecidableEq V]
    (hpart : IsVertexPartition C₀ C) {i : Fin k} {a : Fin 2}
    {u v : V} (hu : u ∈ C i a) (hv : v ∈ C i a) :
    wqhMatrix α k C₀ C u v =
      (if u = v then (1 : α) else 0) - ((C i 0).card : ℚ)⁻¹ • (1 : α) := by
  classical
  have hu0 : u ∉ C₀ := hpart.notMem_C₀_of_mem_C hu
  have hv0 : v ∉ C₀ := hpart.notMem_C₀_of_mem_C hv
  have hq : wqhCoeff k C₀ C u v = (if u = v then (1 : ℚ) else 0) + -((C i 0).card : ℚ)⁻¹ := by
    refine wqhCoeff_eq_of_not_C₀ hu0 hv0 (-((C i 0).card : ℚ)⁻¹) ?_
    rw [Finset.sum_eq_single i]
    · rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      · simp [hu, hv, hpart.notMem_C_of_mem_C hu (by simp : (i, (0 : Fin 2)) ≠ (i, 1)),
          hpart.notMem_C_of_mem_C hv (by simp : (i, (0 : Fin 2)) ≠ (i, 1))]
      · simp [hu, hv, hpart.notMem_C_of_mem_C hu (by simp : (i, (1 : Fin 2)) ≠ (i, 0)),
          hpart.notMem_C_of_mem_C hv (by simp : (i, (1 : Fin 2)) ≠ (i, 0))]
    · intro j _ hji
      have hne : ∀ c : Fin 2, (i, a) ≠ (j, c) := fun _ hp ↦ hji (Prod.mk.inj hp).1.symm
      simp [hpart.notMem_C_of_mem_C hu (hne 0), hpart.notMem_C_of_mem_C hu (hne 1)]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  rw [wqhMatrix_def, Matrix.of_apply, hq]
  by_cases huv : u = v <;> simp [huv, add_smul, sub_eq_add_neg]

/-- Entry of `wqhMatrix α k C₀ C` across complementary paired subblocks `C i a × C i b`
with `a ≠ b`. -/
theorem wqhMatrix_apply_C_same_diff [Fintype V] [DecidableEq V]
    (hpart : IsVertexPartition C₀ C) {i : Fin k} {a b : Fin 2}
    (hab : a ≠ b) {u v : V} (hu : u ∈ C i a) (hv : v ∈ C i b) :
    wqhMatrix α k C₀ C u v = ((C i 0).card : ℚ)⁻¹ • (1 : α) := by
  classical
  have huv : u ≠ v := fun h ↦ hab (hpart.eq_of_mem_C hu (h ▸ hv)).2
  have hq : wqhCoeff k C₀ C u v = (if u = v then (1 : ℚ) else 0) + ((C i 0).card : ℚ)⁻¹ := by
    refine wqhCoeff_eq_of_not_C₀ (hpart.notMem_C₀_of_mem_C hu)
      (hpart.notMem_C₀_of_mem_C hv) (((C i 0).card : ℚ)⁻¹) ?_
    rw [Finset.sum_eq_single i]
    · rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
        rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · exact absurd rfl hab
      · simp [hu, hv]
      · simp [hu, hv]
      · exact absurd rfl hab
    · intro j _ hji
      have hne : ∀ c : Fin 2, (i, a) ≠ (j, c) := fun _ hp ↦ hji (Prod.mk.inj hp).1.symm
      simp [hpart.notMem_C_of_mem_C hu (hne 0), hpart.notMem_C_of_mem_C hu (hne 1)]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  rw [wqhMatrix_def, Matrix.of_apply, hq]; simp [huv]

/-- Entry of `wqhMatrix α k C₀ C` across distinct pair blocks `C i a × C j b` (`i ≠ j`). -/
theorem wqhMatrix_apply_C_diff_block [Fintype V] [DecidableEq V]
    (hpart : IsVertexPartition C₀ C) {i j : Fin k} {a b : Fin 2}
    (hij : i ≠ j) {u v : V} (hu : u ∈ C i a) (hv : v ∈ C j b) :
    wqhMatrix α k C₀ C u v = 0 := by
  classical
  have huv : u ≠ v := fun h ↦ hij (hpart.eq_of_mem_C hu (h ▸ hv)).1
  have hq : wqhCoeff k C₀ C u v = (if u = v then (1 : ℚ) else 0) + 0 := by
    refine wqhCoeff_eq_of_not_C₀ (hpart.notMem_C₀_of_mem_C hu) (hpart.notMem_C₀_of_mem_C hv) _ ?_
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : m = i
    · subst hm
      have hne : ∀ c : Fin 2, (j, b) ≠ (m, c) := fun _ hp ↦ hij (Prod.mk.inj hp).1.symm
      simp [hpart.notMem_C_of_mem_C hv (hne 0), hpart.notMem_C_of_mem_C hv (hne 1)]
    · have hne : ∀ c : Fin 2, (i, a) ≠ (m, c) := fun _ hp ↦ hm (Prod.mk.inj hp).1.symm
      simp [hpart.notMem_C_of_mem_C hu (hne 0), hpart.notMem_C_of_mem_C hu (hne 1)]
  rw [wqhMatrix_def, Matrix.of_apply, hq]; simp [huv]

end Entrywise

/-! ### 2. Algebraic Properties -/

section AlgebraicProps

private lemma star_rat_smul_one {α : Type*} [Ring α] [Module ℚ α] [StarRing α] (q : ℚ) :
    star (q • (1 : α)) = q • (1 : α) := by
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hmul : (q.den : ℚ) • star (q • (1 : α)) = (q.den : ℚ) • (q • (1 : α)) := by
    rw [Nat.cast_smul_eq_nsmul ℚ q.den _, ← star_nsmul, ← Nat.cast_smul_eq_nsmul ℚ q.den,
      smul_smul, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num, Int.cast_smul_eq_zsmul ℚ,
      zsmul_one, star_intCast, ← zsmul_one, ← Int.cast_smul_eq_zsmul ℚ,
      ← Rat.mul_den_eq_num, mul_comm q (q.den : ℚ), ← smul_smul]
  calc
    star (q • (1 : α)) = (q.den : ℚ)⁻¹ • ((q.den : ℚ) • star (q • (1 : α))) := by
      rw [smul_smul, inv_mul_cancel₀ hden, one_smul]
    _ = (q.den : ℚ)⁻¹ • ((q.den : ℚ) • (q • (1 : α))) := by rw [hmul]
    _ = q • (1 : α) := by rw [smul_smul, inv_mul_cancel₀ hden, one_smul]

/-- `wqhMatrix α k C₀ C` is symmetric. -/
@[simp]
theorem wqhMatrix_transpose {V : Type*} (α : Type*) [Ring α] [Module ℚ α] (k : ℕ)
    (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) :
    (wqhMatrix α k C₀ C)ᵀ = wqhMatrix α k C₀ C := by
  refine Matrix.ext fun u v ↦ ?_
  simp only [Matrix.transpose_apply, wqhMatrix_def, Matrix.of_apply, wqhCoeff_symm]

/-- `wqhMatrix α k C₀ C` is self-adjoint under conjugate transpose over any `StarRing α`. -/
@[simp]
theorem wqhMatrix_conjTranspose {V : Type*} (α : Type*) [Ring α] [Module ℚ α] [StarRing α]
    (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) :
    (wqhMatrix α k C₀ C)ᴴ = wqhMatrix α k C₀ C := by
  refine Matrix.ext fun u v ↦ ?_
  simp only [Matrix.conjTranspose_apply, wqhMatrix_def, Matrix.of_apply, star_rat_smul_one,
    wqhCoeff_symm]

/-- `wqhMatrix α k C₀ C` is Hermitian over any `StarRing α`. -/
theorem isHermitian_wqhMatrix {V : Type*} (α : Type*) [Ring α] [Module ℚ α] [StarRing α]
    (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) :
    (wqhMatrix α k C₀ C).IsHermitian :=
  wqhMatrix_conjTranspose α k C₀ C

/-- `wqhMatrix α k C₀ C` is preserved by any ring homomorphism between `ℚ`-module rings. -/
theorem map_wqhMatrix {V α β : Type*} [Ring α] [Module ℚ α] [Ring β] [Module ℚ β]
    (f : α →+* β) (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) :
    (wqhMatrix α k C₀ C).map f = wqhMatrix β k C₀ C := by
  refine Matrix.ext fun u v ↦ ?_
  simp only [Matrix.map_apply, wqhMatrix_def, Matrix.of_apply, map_rat_smul, map_one]

/-- Every entry of `wqhMatrix (MonoidAlgebra R G) k C₀ C` lies in the scalar subring
`Set.range (MonoidAlgebra.singleOneRingHom R G)`. -/
theorem wqhMatrix_mem_range_singleOneRingHom {V : Type*} (R G : Type*) [Ring R] [Module ℚ R]
    [Group G] (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) (u v : V) :
    wqhMatrix (MonoidAlgebra R G) k C₀ C u v ∈
      Set.range (MonoidAlgebra.singleOneRingHom (R := R) (M := G)) :=
  ⟨wqhCoeff k C₀ C u v • (1 : R),
    by simp only [map_rat_smul, map_one, wqhMatrix_def, Matrix.of_apply]⟩

end AlgebraicProps

/-! ### 3. Block-Entry Conjugation and Involution -/

private lemma sum_fin_equiv_finset {V β : Type*} [AddCommMonoid β] {s : Finset V} {n : ℕ}
    (e : Fin n ≃ ↥s) (f : V → β) : (∑ t : Fin n, f (e t).1) = ∑ x ∈ s, f x := by
  rw [Fintype.sum_equiv e _ (fun x : ↥s ↦ f x.1) (fun _ ↦ rfl), Finset.sum_coe_sort s]

private lemma inv_card_smul_sum_const {V α : Type*} [Ring α] [Module ℚ α] {n : ℕ}
    {s : Finset V} {f : V → α} {c : α} (hn : n ≠ 0) (hs : s.card = n) (hf : ∀ x ∈ s, f x = c) :
    (n : ℚ)⁻¹ • (∑ x ∈ s, f x) = c := by
  rw [Finset.sum_congr rfl hf, Finset.sum_const, hs, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]

section Conjugation

variable {V : Type*} [Fintype V] [DecidableEq V] {α : Type*} [Ring α] [Module ℚ α]
  {k : ℕ} {C₀ : Finset V} {C : Fin k → Fin 2 → Finset V}

private lemma wqhMatrix_mul_apply_C₀ (hpart : IsVertexPartition C₀ C) (M : Matrix V V α)
    {u : V} (hu : u ∈ C₀) (w : V) : (wqhMatrix α k C₀ C * M) u w = M u w := by
  rw [Matrix.mul_apply, hpart.sum_eq_sum_C₀_of_not_mem _ (fun x hx ↦ by
    rw [wqhMatrix_apply_C₀_not_C₀ α hu hx, zero_mul])]
  have hterm : (∑ x ∈ C₀, wqhMatrix α k C₀ C u x * M x w) =
      ∑ x ∈ C₀, (if u = x then M u w else 0) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [wqhMatrix_apply_C₀_left α hu x]; by_cases hux : u = x <;> simp [hux]
  rw [hterm, Finset.sum_ite_eq]; simp [hu]

private lemma mul_wqhMatrix_apply_C₀ (hpart : IsVertexPartition C₀ C) (M : Matrix V V α)
    (w : V) {v : V} (hv : v ∈ C₀) : (M * wqhMatrix α k C₀ C) w v = M w v := by
  rw [Matrix.mul_apply, hpart.sum_eq_sum_C₀_of_not_mem _ (fun y hy ↦ by
    rw [wqhMatrix_apply_not_C₀_C₀ α hy hv, mul_zero])]
  have hterm : (∑ y ∈ C₀, M w y * wqhMatrix α k C₀ C y v) =
      ∑ y ∈ C₀, (if y = v then M w v else 0) :=
    Finset.sum_congr rfl fun y _ ↦ by
      rw [wqhMatrix_apply_C₀_right α y hv]; by_cases hyv : y = v <;> simp [hyv]
  rw [hterm, Finset.sum_ite_eq']; simp [hv]

/-- Conjugating `M` by `wqhMatrix α k C₀ C` leaves `(C₀ × C₀)` entries unchanged. -/
theorem wqhMatrix_mul_conj_apply_C₀_C₀ (hpart : IsVertexPartition C₀ C) (M : Matrix V V α)
    {u v : V} (hu : u ∈ C₀) (hv : v ∈ C₀) :
    (wqhMatrix α k C₀ C * M * wqhMatrix α k C₀ C) u v = M u v := by
  rw [Matrix.mul_assoc, wqhMatrix_mul_apply_C₀ hpart (M * wqhMatrix α k C₀ C) hu v,
    mul_wqhMatrix_apply_C₀ hpart M u hv]

private lemma sum_mul_wqh_same (hpart : IsVertexPartition C₀ C) (M : Matrix V V α)
    {u v : V} {j : Fin k} {b : Fin 2} (hv : v ∈ C j b) :
    (∑ y ∈ C j b, M u y * wqhMatrix α k C₀ C y v) =
      M u v - ((C j 0).card : ℚ)⁻¹ • (∑ y ∈ C j b, M u y) := by
  have hterm : (∑ y ∈ C j b, M u y * wqhMatrix α k C₀ C y v) =
      ∑ y ∈ C j b, ((if y = v then M u v else 0) - ((C j 0).card : ℚ)⁻¹ • M u y) :=
    Finset.sum_congr rfl fun y hy ↦ by
      rw [wqhMatrix_apply_C_same_same α hpart hy hv, mul_sub, mul_smul_comm, mul_one]
      by_cases hyv : y = v <;> simp [hyv]
  rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.smul_sum]; simp [hv]

private lemma sum_mul_wqh_diff (hpart : IsVertexPartition C₀ C) (M : Matrix V V α)
    {u v : V} {j : Fin k} {a b : Fin 2} (hab : a ≠ b) (hv : v ∈ C j b) :
    (∑ y ∈ C j a, M u y * wqhMatrix α k C₀ C y v) =
      ((C j 0).card : ℚ)⁻¹ • (∑ y ∈ C j a, M u y) := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun y hy ↦ by
    rw [wqhMatrix_apply_C_same_diff α hpart hab hy hv, mul_smul_comm, mul_one]

/-- Conjugating `M` by `wqhMatrix α k C₀ C` on `(C₀ × C j b)`. -/
theorem wqhMatrix_mul_conj_apply_C₀_C (hpart : IsVertexPartition C₀ C) (M : Matrix V V α)
    {u v : V} {j : Fin k} {b : Fin 2} (hu : u ∈ C₀) (hv : v ∈ C j b) :
    (wqhMatrix α k C₀ C * M * wqhMatrix α k C₀ C) u v =
      if b = 0 then
        M u v - ((C j 0).card : ℚ)⁻¹ • (∑ y ∈ C j 0, M u y) +
          ((C j 0).card : ℚ)⁻¹ • (∑ y ∈ C j 1, M u y)
      else
        M u v + ((C j 0).card : ℚ)⁻¹ • (∑ y ∈ C j 0, M u y) -
          ((C j 0).card : ℚ)⁻¹ • (∑ y ∈ C j 1, M u y) := by
  have hv0 : v ∉ C₀ := hpart.notMem_C₀_of_mem_C hv
  rw [Matrix.mul_assoc, wqhMatrix_mul_apply_C₀ hpart (M * wqhMatrix α k C₀ C) hu v,
    Matrix.mul_apply, hpart.sum_eq_sum_C_pair_of_not_mem j _ (fun y hy0 hy1 ↦ by
      rcases hpart.mem_or_exists_mem y with hy | ⟨m, c, hym⟩
      · rw [wqhMatrix_apply_C₀_not_C₀ α hy hv0, mul_zero]
      · have hmj : m ≠ j := fun hEq ↦ by subst hEq; fin_cases c <;> contradiction
        rw [wqhMatrix_apply_C_diff_block α hpart hmj hym hv, mul_zero])]
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · rw [sum_mul_wqh_same hpart M hv, sum_mul_wqh_diff hpart M (by decide) hv]; simp
  · rw [sum_mul_wqh_diff hpart M (by decide) hv, sum_mul_wqh_same hpart M hv]
    simp [sub_eq_add_neg, add_assoc, add_left_comm]

/-- When `∑ y ∈ C j 0, M u y = ∑ y ∈ C j 1, M u y`, `(wqhMatrix α k C₀ C * M *
wqhMatrix α k C₀ C) u v = M u v` for `u ∈ C₀`, `v ∈ C j b`. -/
theorem wqhMatrix_mul_conj_apply_C₀_C_of_sum_eq (hpart : IsVertexPartition C₀ C)
    (M : Matrix V V α) {u v : V} {j : Fin k} {b : Fin 2} (hu : u ∈ C₀) (hv : v ∈ C j b)
    (hsum : (∑ y ∈ C j 0, M u y) = ∑ y ∈ C j 1, M u y) :
    (wqhMatrix α k C₀ C * M * wqhMatrix α k C₀ C) u v = M u v := by
  rw [wqhMatrix_mul_conj_apply_C₀_C hpart M hu hv, hsum]; split_ifs <;> abel

/-- When `M u y` takes constant value `c₀` on `C j 0` and `c₁` on `C j 1`,
`(wqhMatrix α k C₀ C * M * wqhMatrix α k C₀ C) u v = if b = 0 then c₁ else c₀`. -/
theorem wqhMatrix_mul_conj_apply_C₀_C_of_const (hpart : IsVertexPartition C₀ C)
    (hcard : ∀ i : Fin k, (C i 0).card = (C i 1).card) (M : Matrix V V α)
    {u v : V} {j : Fin k} {b : Fin 2} (hu : u ∈ C₀) (hv : v ∈ C j b) {c₀ c₁ : α}
    (h₀ : ∀ y ∈ C j 0, M u y = c₀) (h₁ : ∀ y ∈ C j 1, M u y = c₁) :
    (wqhMatrix α k C₀ C * M * wqhMatrix α k C₀ C) u v = if b = 0 then c₁ else c₀ := by
  have hpos : (C j 0).card ≠ 0 := by
    have hne : (C j b).card ≠ 0 := Finset.card_ne_zero.mpr ⟨v, hv⟩
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> simpa [hcard j] using hne
  rw [wqhMatrix_mul_conj_apply_C₀_C hpart M hu hv,
    inv_card_smul_sum_const hpos rfl h₀, inv_card_smul_sum_const hpos (hcard j).symm h₁]
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · rw [h₀ v hv]; simp
  · rw [h₁ v hv]; simp

private lemma sum_wqh_mul_same (hpart : IsVertexPartition C₀ C) (M : Matrix V V α)
    {u v : V} {i : Fin k} {a : Fin 2} (hu : u ∈ C i a) :
    (∑ x ∈ C i a, wqhMatrix α k C₀ C u x * M x v) =
      M u v - ((C i 0).card : ℚ)⁻¹ • (∑ x ∈ C i a, M x v) := by
  have hterm : (∑ x ∈ C i a, wqhMatrix α k C₀ C u x * M x v) =
      ∑ x ∈ C i a, ((if u = x then M u v else 0) - ((C i 0).card : ℚ)⁻¹ • M x v) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [wqhMatrix_apply_C_same_same α hpart hu hx, sub_mul, smul_mul_assoc, one_mul]
      by_cases hux : u = x <;> simp [hux]
  rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.smul_sum]; simp [hu]

private lemma sum_wqh_mul_diff (hpart : IsVertexPartition C₀ C) (M : Matrix V V α)
    {u v : V} {i : Fin k} {a b : Fin 2} (hab : a ≠ b) (hu : u ∈ C i a) :
    (∑ x ∈ C i b, wqhMatrix α k C₀ C u x * M x v) =
      ((C i 0).card : ℚ)⁻¹ • (∑ x ∈ C i b, M x v) := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun x hx ↦ by
    rw [wqhMatrix_apply_C_same_diff α hpart hab hu hx, smul_mul_assoc, one_mul]

/-- Conjugating `M` by `wqhMatrix α k C₀ C` on `(C i a × C₀)`. -/
theorem wqhMatrix_mul_conj_apply_C_C₀ (hpart : IsVertexPartition C₀ C) (M : Matrix V V α)
    {u v : V} {i : Fin k} {a : Fin 2} (hu : u ∈ C i a) (hv : v ∈ C₀) :
    (wqhMatrix α k C₀ C * M * wqhMatrix α k C₀ C) u v =
      if a = 0 then
        M u v - ((C i 0).card : ℚ)⁻¹ • (∑ x ∈ C i 0, M x v) +
          ((C i 0).card : ℚ)⁻¹ • (∑ x ∈ C i 1, M x v)
      else
        M u v + ((C i 0).card : ℚ)⁻¹ • (∑ x ∈ C i 0, M x v) -
          ((C i 0).card : ℚ)⁻¹ • (∑ x ∈ C i 1, M x v) := by
  have hu0 : u ∉ C₀ := hpart.notMem_C₀_of_mem_C hu
  rw [mul_wqhMatrix_apply_C₀ hpart (wqhMatrix α k C₀ C * M) u hv, Matrix.mul_apply,
    hpart.sum_eq_sum_C_pair_of_not_mem i _ (fun x hx0 hx1 ↦ by
      rcases hpart.mem_or_exists_mem x with hx | ⟨m, c, hxm⟩
      · rw [wqhMatrix_apply_not_C₀_C₀ α hu0 hx, zero_mul]
      · have hmi : m ≠ i := fun hEq ↦ by subst hEq; fin_cases c <;> contradiction
        rw [wqhMatrix_apply_C_diff_block α hpart hmi.symm hu hxm, zero_mul])]
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
  · rw [sum_wqh_mul_same hpart M hu, sum_wqh_mul_diff hpart M (by decide) hu]; simp
  · rw [sum_wqh_mul_diff hpart M (by decide) hu, sum_wqh_mul_same hpart M hu]
    simp [sub_eq_add_neg, add_assoc, add_left_comm]

/-- When `∑ x ∈ C i 0, M x v = ∑ x ∈ C i 1, M x v`, `(wqhMatrix α k C₀ C * M *
wqhMatrix α k C₀ C) u v = M u v` for `u ∈ C i a`, `v ∈ C₀`. -/
theorem wqhMatrix_mul_conj_apply_C_C₀_of_sum_eq (hpart : IsVertexPartition C₀ C)
    (M : Matrix V V α) {u v : V} {i : Fin k} {a : Fin 2} (hu : u ∈ C i a) (hv : v ∈ C₀)
    (hsum : (∑ x ∈ C i 0, M x v) = ∑ x ∈ C i 1, M x v) :
    (wqhMatrix α k C₀ C * M * wqhMatrix α k C₀ C) u v = M u v := by
  rw [wqhMatrix_mul_conj_apply_C_C₀ hpart M hu hv, hsum]; split_ifs <;> abel

/-- When `M x v` takes constant value `c₀` on `C i 0` and `c₁` on `C i 1`,
`(wqhMatrix α k C₀ C * M * wqhMatrix α k C₀ C) u v = if a = 0 then c₁ else c₀`. -/
theorem wqhMatrix_mul_conj_apply_C_C₀_of_const (hpart : IsVertexPartition C₀ C)
    (hcard : ∀ m : Fin k, (C m 0).card = (C m 1).card) (M : Matrix V V α)
    {u v : V} {i : Fin k} {a : Fin 2} (hu : u ∈ C i a) (hv : v ∈ C₀) {c₀ c₁ : α}
    (h₀ : ∀ x ∈ C i 0, M x v = c₀) (h₁ : ∀ x ∈ C i 1, M x v = c₁) :
    (wqhMatrix α k C₀ C * M * wqhMatrix α k C₀ C) u v = if a = 0 then c₁ else c₀ := by
  have hpos : (C i 0).card ≠ 0 := by
    have hne : (C i a).card ≠ 0 := Finset.card_ne_zero.mpr ⟨u, hu⟩
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> simpa [hcard i] using hne
  rw [wqhMatrix_mul_conj_apply_C_C₀ hpart M hu hv,
    inv_card_smul_sum_const hpos rfl h₀, inv_card_smul_sum_const hpos (hcard i).symm h₁]
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
  · rw [h₀ u hu]; simp
  · rw [h₁ u hu]; simp

private lemma wqhMatrix_subblock_eq (hpart : IsVertexPartition C₀ C) {i : Fin k} {n : ℕ}
    (hn : n = (C i 0).card) (e₀ : Fin n ≃ ↥(C i 0)) (e₁ : Fin n ≃ ↥(C i 1))
    (s₁ s₂ : Fin n ⊕ Fin n) :
    wqhMatrix α k C₀ C (Sum.elim (fun s ↦ (e₀ s).1) (fun s ↦ (e₁ s).1) s₁)
        (Sum.elim (fun s ↦ (e₀ s).1) (fun s ↦ (e₁ s).1) s₂) =
      Matrix.wqhBlock (Fin n) α s₁ s₂ := by
  rcases s₁ with s₁ | s₁ <;> rcases s₂ with s₂ | s₂
  · have hinj : (e₀ s₁).1 = (e₀ s₂).1 ↔ s₁ = s₂ :=
      ⟨fun h ↦ e₀.injective (Subtype.ext h), fun h ↦ congrArg (fun s ↦ (e₀ s).1) h⟩
    simp only [Sum.elim_inl]
    rw [wqhMatrix_apply_C_same_same α hpart (e₀ s₁).2 (e₀ s₂).2,
      Matrix.wqhBlock_apply_inl_inl, Fintype.card_fin, ← hn]
    simp [hinj]
  · simp only [Sum.elim_inl, Sum.elim_inr]
    rw [wqhMatrix_apply_C_same_diff α hpart (by decide) (e₀ s₁).2 (e₁ s₂).2,
      Matrix.wqhBlock_apply_inl_inr, Fintype.card_fin, ← hn]
  · simp only [Sum.elim_inr, Sum.elim_inl]
    rw [wqhMatrix_apply_C_same_diff α hpart (by decide) (e₁ s₁).2 (e₀ s₂).2,
      Matrix.wqhBlock_apply_inr_inl, Fintype.card_fin, ← hn]
  · have hinj : (e₁ s₁).1 = (e₁ s₂).1 ↔ s₁ = s₂ :=
      ⟨fun h ↦ e₁.injective (Subtype.ext h), fun h ↦ congrArg (fun s ↦ (e₁ s).1) h⟩
    simp only [Sum.elim_inr]
    rw [wqhMatrix_apply_C_same_same α hpart (e₁ s₁).2 (e₁ s₂).2,
      Matrix.wqhBlock_apply_inr_inr, Fintype.card_fin, ← hn]
    simp [hinj]

/-- Block-entry conjugation lemma on `(C i a × C j b)`: under constant block row and column
sums, `(wqhMatrix α k C₀ C * M * wqhMatrix α k C₀ C) u v = M u v` via
`Matrix.wqhBlock_mul_conj_eq`. -/
theorem wqhMatrix_mul_conj_apply_C_C (hpart : IsVertexPartition C₀ C)
    {i j : Fin k} (hcardᵢ : (C i 0).card = (C i 1).card)
    (hcardⱼ : (C j 0).card = (C j 1).card) (M : Matrix V V α) (r₁ c₁ r₂ c₂ : α)
    (hr₀₀ : ∀ x ∈ C i 0, (∑ y ∈ C j 0, M x y) = r₁)
    (hr₁₁ : ∀ x ∈ C i 1, (∑ y ∈ C j 1, M x y) = r₁)
    (hc₀₀ : ∀ y ∈ C j 0, (∑ x ∈ C i 0, M x y) = c₁)
    (hc₁₁ : ∀ y ∈ C j 1, (∑ x ∈ C i 1, M x y) = c₁)
    (hr₀₁ : ∀ x ∈ C i 0, (∑ y ∈ C j 1, M x y) = r₂)
    (hr₁₀ : ∀ x ∈ C i 1, (∑ y ∈ C j 0, M x y) = r₂)
    (hc₀₁ : ∀ y ∈ C j 1, (∑ x ∈ C i 0, M x y) = c₂)
    (hc₁₀ : ∀ y ∈ C j 0, (∑ x ∈ C i 1, M x y) = c₂)
    {u v : V} {a b : Fin 2} (hu : u ∈ C i a) (hv : v ∈ C j b) :
    (wqhMatrix α k C₀ C * M * wqhMatrix α k C₀ C) u v = M u v := by
  let n₁ := (C i 0).card; let n₂ := (C j 0).card
  let eᵢ₀ : Fin n₁ ≃ ↥(C i 0) := (C i 0).equivFin.symm
  let eᵢ₁ : Fin n₁ ≃ ↥(C i 1) := ((C i 1).equivFin.trans (finCongr hcardᵢ.symm)).symm
  let eⱼ₀ : Fin n₂ ≃ ↥(C j 0) := (C j 0).equivFin.symm
  let eⱼ₁ : Fin n₂ ≃ ↥(C j 1) := ((C j 1).equivFin.trans (finCongr hcardⱼ.symm)).symm
  let φᵢ : Fin n₁ ⊕ Fin n₁ → V := Sum.elim (fun s ↦ (eᵢ₀ s).1) (fun s ↦ (eᵢ₁ s).1)
  let φⱼ : Fin n₂ ⊕ Fin n₂ → V := Sum.elim (fun t ↦ (eⱼ₀ t).1) (fun t ↦ (eⱼ₁ t).1)
  have hQᵢ := wqhMatrix_subblock_eq (α := α) hpart rfl eᵢ₀ eᵢ₁
  have hQⱼ := wqhMatrix_subblock_eq (α := α) hpart rfl eⱼ₀ eⱼ₁
  have hp_ex : ∃ p : Fin n₁ ⊕ Fin n₁, φᵢ p = u := by
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · exact ⟨Sum.inl (eᵢ₀.symm ⟨u, hu⟩), by simp [φᵢ]⟩
    · exact ⟨Sum.inr (eᵢ₁.symm ⟨u, hu⟩), by simp [φᵢ]⟩
  have hq_ex : ∃ q : Fin n₂ ⊕ Fin n₂, φⱼ q = v := by
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · exact ⟨Sum.inl (eⱼ₀.symm ⟨v, hv⟩), by simp [φⱼ]⟩
    · exact ⟨Sum.inr (eⱼ₁.symm ⟨v, hv⟩), by simp [φⱼ]⟩
  rcases hp_ex with ⟨p, rfl⟩; rcases hq_ex with ⟨q, rfl⟩
  have hrow_reduce : ∀ y : V,
      (wqhMatrix α k C₀ C * M) (φᵢ p) y =
        ∑ s : Fin n₁ ⊕ Fin n₁, Matrix.wqhBlock (Fin n₁) α p s * M (φᵢ s) y := fun y ↦ by
    rw [Matrix.mul_apply, hpart.sum_eq_sum_C_pair_of_not_mem i _ (fun x hx0 hx1 ↦ by
      rcases hpart.mem_or_exists_mem x with hx | ⟨m, c, hxm⟩
      · rw [wqhMatrix_apply_not_C₀_C₀ α (hpart.notMem_C₀_of_mem_C hu) hx, zero_mul]
      · have hmi : i ≠ m := fun hEq ↦ by subst hEq; fin_cases c <;> contradiction
        rw [wqhMatrix_apply_C_diff_block α hpart hmi hu hxm, zero_mul])]
    rw [Fintype.sum_sum_type, ← sum_fin_equiv_finset eᵢ₀, ← sum_fin_equiv_finset eᵢ₁]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
      (Finset.sum_congr rfl fun s _ ↦ ?_)
    · change wqhMatrix α k C₀ C (φᵢ p) (φᵢ (Sum.inl s)) * M (φᵢ (Sum.inl s)) y = _; rw [hQᵢ]
    · change wqhMatrix α k C₀ C (φᵢ p) (φᵢ (Sum.inr s)) * M (φᵢ (Sum.inr s)) y = _; rw [hQᵢ]
  have hconj_eq :
      (wqhMatrix α k C₀ C * M * wqhMatrix α k C₀ C) (φᵢ p) (φⱼ q) =
        (Matrix.wqhBlock (Fin n₁) α * M.submatrix φᵢ φⱼ * Matrix.wqhBlock (Fin n₂) α) p q := by
    rw [Matrix.mul_apply, hpart.sum_eq_sum_C_pair_of_not_mem j _ (fun y hy0 hy1 ↦ by
      rcases hpart.mem_or_exists_mem y with hy | ⟨m, c, hym⟩
      · rw [wqhMatrix_apply_C₀_not_C₀ α hy (hpart.notMem_C₀_of_mem_C hv), mul_zero]
      · have hmj : m ≠ j := fun hEq ↦ by subst hEq; fin_cases c <;> contradiction
        rw [wqhMatrix_apply_C_diff_block α hpart hmj hym hv, mul_zero])]
    rw [← sum_fin_equiv_finset eⱼ₀, ← sum_fin_equiv_finset eⱼ₁,
      Matrix.mul_apply, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
      (Finset.sum_congr rfl fun t _ ↦ ?_)
    · change (wqhMatrix α k C₀ C * M) (φᵢ p) (φⱼ (Sum.inl t)) *
          wqhMatrix α k C₀ C (φⱼ (Sum.inl t)) (φⱼ q) =
        ((Matrix.wqhBlock (Fin n₁) α * M.submatrix φᵢ φⱼ) p (Sum.inl t)) *
          Matrix.wqhBlock (Fin n₂) α (Sum.inl t) q
      rw [hrow_reduce, hQⱼ]; rfl
    · change (wqhMatrix α k C₀ C * M) (φᵢ p) (φⱼ (Sum.inr t)) *
          wqhMatrix α k C₀ C (φⱼ (Sum.inr t)) (φⱼ q) =
        ((Matrix.wqhBlock (Fin n₁) α * M.submatrix φᵢ φⱼ) p (Sum.inr t)) *
          Matrix.wqhBlock (Fin n₂) α (Sum.inr t) q
      rw [hrow_reduce, hQⱼ]; rfl
  have hsub := Matrix.wqhBlock_mul_conj_eq (M.submatrix φᵢ φⱼ) r₁ c₁ r₂ c₂
    (fun s ↦ (sum_fin_equiv_finset eⱼ₀ (M (eᵢ₀ s).1)).trans (hr₀₀ _ (eᵢ₀ s).2))
    (fun s ↦ (sum_fin_equiv_finset eⱼ₁ (M (eᵢ₁ s).1)).trans (hr₁₁ _ (eᵢ₁ s).2))
    (fun t ↦ (sum_fin_equiv_finset eᵢ₀ (fun x ↦ M x (eⱼ₀ t).1)).trans (hc₀₀ _ (eⱼ₀ t).2))
    (fun t ↦ (sum_fin_equiv_finset eᵢ₁ (fun x ↦ M x (eⱼ₁ t).1)).trans (hc₁₁ _ (eⱼ₁ t).2))
    (fun s ↦ (sum_fin_equiv_finset eⱼ₁ (M (eᵢ₀ s).1)).trans (hr₀₁ _ (eᵢ₀ s).2))
    (fun s ↦ (sum_fin_equiv_finset eⱼ₀ (M (eᵢ₁ s).1)).trans (hr₁₀ _ (eᵢ₁ s).2))
    (fun t ↦ (sum_fin_equiv_finset eᵢ₀ (fun x ↦ M x (eⱼ₁ t).1)).trans (hc₀₁ _ (eⱼ₁ t).2))
    (fun t ↦ (sum_fin_equiv_finset eᵢ₁ (fun x ↦ M x (eⱼ₀ t).1)).trans (hc₁₀ _ (eⱼ₀ t).2))
  rw [hconj_eq]
  exact congrArg (fun N ↦ N p q) hsub

/-- `wqhMatrix α k C₀ C` is an involution: `wqhMatrix α k C₀ C * wqhMatrix α k C₀ C = 1`. -/
theorem wqhMatrix_mul_self (hpart : IsVertexPartition C₀ C)
    (hcard : ∀ i : Fin k, (C i 0).card = (C i 1).card) :
    wqhMatrix α k C₀ C * wqhMatrix α k C₀ C = 1 := by
  refine Matrix.ext fun u v ↦ ?_
  have h1 : (wqhMatrix α k C₀ C * wqhMatrix α k C₀ C) u v =
      (wqhMatrix α k C₀ C * (1 : Matrix V V α) * wqhMatrix α k C₀ C) u v := by rw [Matrix.mul_one]
  rw [h1]
  have hdisj_row : ∀ {s t : Finset V}, Disjoint s t →
      ∀ x ∈ s, (∑ y ∈ t, (1 : Matrix V V α) x y) = 0 := fun hst x hx ↦
    Finset.sum_eq_zero fun y hy ↦ Matrix.one_apply_ne fun h ↦
      Finset.disjoint_left.mp hst hx (h ▸ hy)
  have hdisj_col : ∀ {s t : Finset V}, Disjoint s t →
      ∀ y ∈ t, (∑ x ∈ s, (1 : Matrix V V α) x y) = 0 := fun hst y hy ↦
    Finset.sum_eq_zero fun x hx ↦ Matrix.one_apply_ne fun h ↦
      Finset.disjoint_right.mp hst hy (h.symm ▸ hx)
  rcases hpart.mem_or_exists_mem u with hu | ⟨i, a, hu⟩ <;>
    rcases hpart.mem_or_exists_mem v with hv | ⟨j, b, hv⟩
  · exact wqhMatrix_mul_conj_apply_C₀_C₀ hpart (1 : Matrix V V α) hu hv
  · exact wqhMatrix_mul_conj_apply_C₀_C_of_sum_eq hpart (1 : Matrix V V α) hu hv
      (by rw [hdisj_row (hpart.disjoint_C₀_C j 0) u hu, hdisj_row (hpart.disjoint_C₀_C j 1) u hu])
  · exact wqhMatrix_mul_conj_apply_C_C₀_of_sum_eq hpart (1 : Matrix V V α) hu hv
      (by rw [hdisj_col (hpart.disjoint_C_C₀ i 0) v hv, hdisj_col (hpart.disjoint_C_C₀ i 1) v hv])
  · by_cases hij : i = j
    · subst hij
      have hdiag : ∀ (c : Fin 2) (x : V), x ∈ C i c → (∑ y ∈ C i c, (1 : Matrix V V α) x y) = 1 :=
        fun c x hx ↦ by simp [Matrix.one_apply, Finset.sum_ite_eq, hx]
      have hcol : ∀ (c : Fin 2) (y : V), y ∈ C i c → (∑ x ∈ C i c, (1 : Matrix V V α) x y) = 1 :=
        fun c y hy ↦ by simp [Matrix.one_apply, Finset.sum_ite_eq', hy]
      exact wqhMatrix_mul_conj_apply_C_C hpart (hcard i) (hcard i) (1 : Matrix V V α) 1 1 0 0
        (hdiag 0) (hdiag 1) (hcol 0) (hcol 1)
        (hdisj_row (hpart.disjoint_C (by simp))) (hdisj_row (hpart.disjoint_C (by simp)))
        (hdisj_col (hpart.disjoint_C (by simp))) (hdisj_col (hpart.disjoint_C (by simp))) hu hv
    · have hne : ∀ c₁ c₂ : Fin 2, Disjoint (C i c₁) (C j c₂) :=
        fun c₁ c₂ ↦ hpart.disjoint_C fun hp ↦ hij (Prod.mk.inj hp).1
      exact wqhMatrix_mul_conj_apply_C_C hpart (hcard i) (hcard j) (1 : Matrix V V α) 0 0 0 0
        (hdisj_row (hne 0 0)) (hdisj_row (hne 1 1))
        (hdisj_col (hne 0 0)) (hdisj_col (hne 1 1))
        (hdisj_row (hne 0 1)) (hdisj_row (hne 1 0))
        (hdisj_col (hne 0 1)) (hdisj_col (hne 1 0)) hu hv

end Conjugation

/-- **WQH block invariance lemma** (`\label{l:block}`, `main.tex` lines 223–229): if a `2n₁ × 2n₂`
block matrix `A : Matrix (ι₁ ⊕ ι₁) (ι₂ ⊕ ι₂) α` has equal constant row and column sums on
`(A.toBlocks₁₁, A.toBlocks₂₂)` and on `(A.toBlocks₁₂, A.toBlocks₂₁)`, then
`Matrix.wqhBlock ι₁ α * A * Matrix.wqhBlock ι₂ α = A`. -/
theorem wqhBlock_mul_conj_eq
    {ι₁ ι₂ α : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Ring α] [Module ℚ α] (A : Matrix (ι₁ ⊕ ι₁) (ι₂ ⊕ ι₂) α) (r₁ c₁ r₂ c₂ : α)
    (hr₁₁ : ∀ i : ι₁, (∑ j : ι₂, A.toBlocks₁₁ i j) = r₁)
    (hr₂₂ : ∀ i : ι₁, (∑ j : ι₂, A.toBlocks₂₂ i j) = r₁)
    (hc₁₁ : ∀ j : ι₂, (∑ i : ι₁, A.toBlocks₁₁ i j) = c₁)
    (hc₂₂ : ∀ j : ι₂, (∑ i : ι₁, A.toBlocks₂₂ i j) = c₁)
    (hr₁₂ : ∀ i : ι₁, (∑ j : ι₂, A.toBlocks₁₂ i j) = r₂)
    (hr₂₁ : ∀ i : ι₁, (∑ j : ι₂, A.toBlocks₂₁ i j) = r₂)
    (hc₁₂ : ∀ j : ι₂, (∑ i : ι₁, A.toBlocks₁₂ i j) = c₂)
    (hc₂₁ : ∀ j : ι₂, (∑ i : ι₁, A.toBlocks₂₁ i j) = c₂) :
    Matrix.wqhBlock ι₁ α * A * Matrix.wqhBlock ι₂ α = A :=
  Matrix.wqhBlock_mul_conj_eq A r₁ c₁ r₂ c₂ hr₁₁ hr₂₂ hc₁₁ hc₂₂ hr₁₂ hr₂₁ hc₁₂ hc₂₁

end WQHMatrix

end Papers.arxiv_2304_03555
