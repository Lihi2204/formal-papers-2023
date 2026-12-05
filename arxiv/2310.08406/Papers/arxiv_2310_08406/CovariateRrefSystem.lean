module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Numair Sani, Atalanti A. Mastakouri,
   "Tightening Bounds on Probabilities of Causation By Merging Datasets", arXiv:2310.08406 (v1),
   https://arxiv.org/abs/2310.08406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08406.RrefEquivalence

/-!
# Stratified Covariate Linear System and Block-Diagonal RREF Reduction

This module formalizes the stratified free-parameter solution equivalence (`lem:RREF-y-c-delta`)
and the block-diagonal reduced row echelon equivalence Proposition $P(m, n)$
(`matrix:rref-with-covariates`) across discrete covariate strata $C : \mathrm{Fin}(m + 1)$ and
auxiliary values $Y : \mathrm{Fin}(n + 2)$ for `arXiv:2310.08406v1`.

## Main declarations

- `IsCovRrefSolution`, `isCovRrefSolution_iff`, `covMarginal_system_iff_isCovRrefSolution`
- `diagBlock`, `stackAug`, `covAugMatrix`, `covRrefMatrix`, `covRrefCompatBlockMatrix`,
  `covRowPerm`, `covRrefCompatSortedMatrix`, `covRrefLeftMult`, `covRrefLeftInv`
- `covRrefLeftMult_mul_covAugMatrix`, `covAugMatrix_rowEquivalent_covRrefMatrix`,
  `covAugMatrix_rowEquivalent_covRrefCompatSorted`, `isReducedRowEchelon_covRrefCompatSorted`
- `covRrefStepLeft_mul_lift` (inductive step $P(m, n - 1) \to P(m, n)$) and
  `covAugMatrix_rowEquivalent_succ` (inductive step $P(m, n) \to P(m + 1, n)$)

## Source correspondence

- `Appendix/appendix_main.tex`: Lemma `\label{lem:RREF-y-c-delta}` (L2144--2170) and
  Proposition $P(m, n)$ (`\label{matrix:rref-with-covariates}`, L3076--3290).

## Formalization Notes

None for these statements; in the displayed matrix definition (L3103), $p_x - \delta^i_X$ in the
last entry of $A_{i, n}$ is a harmless typographical slip for $p_x + \delta^i_X$ (written
correctly in L3099--3102, L3142--3147, and L3274).
-/

namespace Papers.arxiv_2310_08406

public section

section CovariateLinearSystem

/-- Stratified free-parameter RREF solution predicate (`lem:RREF-y-c-delta`) across all strata
$c : \mathrm{Fin}(M + 1)$ with stratum-wise assignment probability $q_x(c) = p_x + \delta^c_X$. -/
def IsCovRrefSolution (N M_dim : ℕ) (px : ℝ) (δX : Fin (M_dim + 1) → ℝ)
    (py : Fin (N + 1) → ℝ) (pT11 : Fin (M_dim + 1) → ℝ)
    (pE : Fin (N + 1) → Fin (M_dim + 1) → ℝ)
    (z : Bool → Fin (N + 1) → Fin (M_dim + 1) → ℝ) : Prop :=
  ∀ c : Fin (M_dim + 1),
    IsRrefSolution N (px + δX c) py (pT11 c) (fun i ↦ pE i c) (fun b i ↦ z b i c)

/-- Definitional characterization of `IsCovRrefSolution`. -/
lemma isCovRrefSolution_iff (N M_dim : ℕ) (px : ℝ) (δX : Fin (M_dim + 1) → ℝ)
    (py : Fin (N + 1) → ℝ) (pT11 : Fin (M_dim + 1) → ℝ)
    (pE : Fin (N + 1) → Fin (M_dim + 1) → ℝ)
    (z : Bool → Fin (N + 1) → Fin (M_dim + 1) → ℝ) :
    IsCovRrefSolution N M_dim px δX py pT11 pE z ↔
      ∀ c : Fin (M_dim + 1),
        IsRrefSolution N (px + δX c) py (pT11 c) (fun i ↦ pE i c) (fun b i ↦ z b i c) :=
  .rfl

/-- **Lemma (`lem:RREF-y-c-delta`)**: equivalence between the stratified marginalization constraints
across $C : \mathrm{Fin}(M + 1)$ and the RREF solution in terms of free parameters
$z(1, n, c) = P(Z = 1 \mid X = 1, Y = n, C = c)$ for $n \in \{1, \dots, N\}$. -/
theorem covMarginal_system_iff_isCovRrefSolution {N M_dim : ℕ} {px : ℝ}
    {δX : Fin (M_dim + 1) → ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : Fin (M_dim + 1) → ℝ} {pE : Fin (N + 1) → Fin (M_dim + 1) → ℝ}
    (hq1 : ∀ c, 1 - px - δX c ≠ 0) (hpy0 : py 0 ≠ 0)
    (hcompat : ∀ c, pT11 c * (px + δX c) + pT10 c * (1 - px - δX c) =
      ∑ i : Fin (N + 1), py i * pE i c)
    (z : Bool → Fin (N + 1) → Fin (M_dim + 1) → ℝ) :
    (∀ c : Fin (M_dim + 1),
      (∑ i : Fin (N + 1), py i * z false i c = pT10 c) ∧
        (∑ i : Fin (N + 1), py i * z true i c = pT11 c) ∧
        (∀ i : Fin (N + 1),
          (px + δX c) * z true i c + (1 - px - δX c) * z false i c = pE i c)) ↔
      IsCovRrefSolution N M_dim px δX py pT11 pE z := by
  rw [isCovRrefSolution_iff]
  refine forall_congr' fun c ↦ ?_
  have hq1' : 1 - (px + δX c) ≠ 0 := by simpa only [sub_add_eq_sub_sub] using hq1 c
  have hcompat' : pT11 c * (px + δX c) + pT10 c * (1 - (px + δX c)) =
      ∑ i : Fin (N + 1), py i * pE i c := by
    simpa only [sub_add_eq_sub_sub] using hcompat c
  simpa only [sub_add_eq_sub_sub] using
    marginal_system_iff_isRrefSolution hq1' hpy0 hcompat' (fun b i ↦ z b i c)

end CovariateLinearSystem

section BlockOperators

private lemma mul_add_div_right_self {q d r : ℕ} (hr : r < d) :
    (q * d + r) / d = q := by
  rw [Nat.mul_comm q d, Nat.mul_add_div (Nat.zero_lt_of_lt hr), Nat.div_eq_of_lt hr, add_zero]

private lemma mul_add_mod_right_self {q d r : ℕ} (hr : r < d) :
    (q * d + r) % d = r := by
  rw [Nat.mul_comm q d, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- Explicit block-row equivalence between `Fin (m + 1) × Fin (n + 4)` and
`Fin ((m + 1) * (n + 4))` in row-major order. -/
private def blockRowEquiv (m n : ℕ) : Fin (m + 1) × Fin (n + 4) ≃ Fin ((m + 1) * (n + 4)) where
  toFun p := ⟨p.1.val * (n + 4) + p.2.val, by
    have h1 : p.1.val + 1 ≤ m + 1 := p.1.isLt
    have h2 : p.2.val < n + 4 := p.2.isLt
    nlinarith⟩
  invFun r :=
    (⟨r.val / (n + 4), (Nat.div_lt_iff_lt_mul (by omega)).mpr r.isLt⟩,
      ⟨r.val % (n + 4), Nat.mod_lt _ (by omega)⟩)
  left_inv p := by
    ext
    · dsimp only
      exact mul_add_div_right_self p.2.isLt
    · dsimp only
      exact mul_add_mod_right_self p.2.isLt
  right_inv r := by
    ext; dsimp only
    rw [Nat.mul_comm (r.val / (n + 4)) (n + 4), Nat.div_add_mod]

/-- Block-diagonal square matrix of size `(m + 1)(n + 4) × (m + 1)(n + 4)` assembled from
`(n + 4) × (n + 4)` blocks `L i`. -/
noncomputable def diagBlock {m n : ℕ}
    (L : Fin (m + 1) → Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ) :
    Matrix (Fin ((m + 1) * (n + 4))) (Fin ((m + 1) * (n + 4))) ℝ :=
  Matrix.of fun r s ↦
    if r.val / (n + 4) = s.val / (n + 4) then
      L ⟨r.val / (n + 4), (Nat.div_lt_iff_lt_mul (by omega)).mpr r.isLt⟩
        ⟨r.val % (n + 4), Nat.mod_lt _ (by omega)⟩
        ⟨s.val % (n + 4), Nat.mod_lt _ (by omega)⟩
    else 0

/-- Block-diagonal augmented matrix $(A \mid b)_{m, n}$ of size
`(m + 1)(n + 4) × ((m + 1)(2n + 4) + 1)` assembled from single-stratum augmented matrices
`B i : Matrix (Fin (n + 4)) (Fin (2 * n + 5)) ℝ` sharing the rightmost RHS column. -/
noncomputable def stackAug {m n : ℕ}
    (B : Fin (m + 1) → Matrix (Fin (n + 4)) (Fin (2 * n + 5)) ℝ) :
    Matrix (Fin ((m + 1) * (n + 4))) (Fin ((m + 1) * (2 * n + 4) + 1)) ℝ :=
  Matrix.of fun r c ↦
    let ri : Fin (n + 4) := ⟨r.val % (n + 4), Nat.mod_lt _ (by omega)⟩
    let bi : Fin (m + 1) := ⟨r.val / (n + 4), (Nat.div_lt_iff_lt_mul (by omega)).mpr r.isLt⟩
    if c.val = (m + 1) * (2 * n + 4) then
      B bi ri ⟨2 * n + 4, by omega⟩
    else if c.val / (2 * n + 4) = bi.val then
      B bi ri ⟨c.val % (2 * n + 4), by have := Nat.mod_lt c.val (by omega : 0 < 2 * n + 4); omega⟩
    else 0

private lemma sum_diagBlock_mul {m n : ℕ}
    (L : Fin (m + 1) → Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ)
    (r : Fin ((m + 1) * (n + 4))) (f : Fin ((m + 1) * (n + 4)) → ℝ) :
    (∑ k : Fin ((m + 1) * (n + 4)), diagBlock L r k * f k) =
      ∑ kl : Fin (n + 4),
        L ⟨r.val / (n + 4), (Nat.div_lt_iff_lt_mul (by omega)).mpr r.isLt⟩
          ⟨r.val % (n + 4), Nat.mod_lt _ (by omega)⟩ kl *
          f (blockRowEquiv m n
            (⟨r.val / (n + 4), (Nat.div_lt_iff_lt_mul (by omega)).mpr r.isLt⟩, kl)) := by
  let bi : Fin (m + 1) := ⟨r.val / (n + 4), (Nat.div_lt_iff_lt_mul (by omega)).mpr r.isLt⟩
  rw [← Equiv.sum_comp (blockRowEquiv m n) (fun k ↦ diagBlock L r k * f k),
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single bi]
  · refine Finset.sum_congr rfl fun kl _ ↦ ?_
    have hdiv : (blockRowEquiv m n (bi, kl)).val / (n + 4) = bi.val :=
      mul_add_div_right_self kl.isLt
    have hmod : (blockRowEquiv m n (bi, kl)).val % (n + 4) = kl.val :=
      mul_add_mod_right_self kl.isLt
    dsimp [diagBlock]
    rw [ite_eq_left hdiv.symm]
    have hkl : (⟨(blockRowEquiv m n (bi, kl)).val % (n + 4), Nat.mod_lt _ (by omega)⟩ :
        Fin (n + 4)) = kl := Fin.ext hmod
    rw [hkl]
  · intro b _ hb
    refine Finset.sum_eq_zero fun kl _ ↦ ?_
    have hdiv : (blockRowEquiv m n (b, kl)).val / (n + 4) = b.val :=
      mul_add_div_right_self kl.isLt
    have hne : r.val / (n + 4) ≠ (blockRowEquiv m n (b, kl)).val / (n + 4) := by
      rw [hdiv]; exact fun h ↦ hb (Fin.ext h.symm)
    dsimp [diagBlock]
    rw [ite_eq_right hne, zero_mul]
  · simp

/-- `diagBlock` preserves matrix multiplication. -/
lemma diagBlock_mul_diagBlock {m n : ℕ}
    (L R : Fin (m + 1) → Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ) :
    diagBlock L * diagBlock R = diagBlock (fun i ↦ L i * R i) := by
  ext r s
  rw [Matrix.mul_apply, sum_diagBlock_mul]
  dsimp [diagBlock]
  by_cases hrs : r.val / (n + 4) = s.val / (n + 4)
  · rw [ite_eq_left hrs, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun kl _ ↦ ?_
    have hdiv : (blockRowEquiv m n
        (⟨r.val / (n + 4), (Nat.div_lt_iff_lt_mul (by omega)).mpr r.isLt⟩, kl)).val / (n + 4) =
        s.val / (n + 4) :=
      (mul_add_div_right_self kl.isLt).trans hrs
    have hmod : (blockRowEquiv m n
        (⟨r.val / (n + 4), (Nat.div_lt_iff_lt_mul (by omega)).mpr r.isLt⟩, kl)).val % (n + 4) =
        kl.val :=
      mul_add_mod_right_self kl.isLt
    rw [ite_eq_left hdiv]
    have hbi : (⟨(blockRowEquiv m n
        (⟨r.val / (n + 4), (Nat.div_lt_iff_lt_mul (by omega)).mpr r.isLt⟩, kl)).val / (n + 4),
        (Nat.div_lt_iff_lt_mul (by omega)).mpr
          (blockRowEquiv m n _).isLt⟩ : Fin (m + 1)) =
        ⟨r.val / (n + 4), (Nat.div_lt_iff_lt_mul (by omega)).mpr r.isLt⟩ :=
      Fin.ext (mul_add_div_right_self kl.isLt)
    have hkl : (⟨(blockRowEquiv m n
        (⟨r.val / (n + 4), (Nat.div_lt_iff_lt_mul (by omega)).mpr r.isLt⟩, kl)).val % (n + 4),
        Nat.mod_lt _ (by omega)⟩ : Fin (n + 4)) = kl := Fin.ext hmod
    rw [hbi, hkl]
  · rw [ite_eq_right hrs]
    refine Finset.sum_eq_zero fun kl _ ↦ ?_
    have hdiv : (blockRowEquiv m n
        (⟨r.val / (n + 4), (Nat.div_lt_iff_lt_mul (by omega)).mpr r.isLt⟩, kl)).val / (n + 4) ≠
        s.val / (n + 4) := by
      rw [show (blockRowEquiv m n _).val / (n + 4) = r.val / (n + 4) from
        mul_add_div_right_self kl.isLt]
      exact hrs
    rw [ite_eq_right hdiv, mul_zero]

/-- `diagBlock` sends the constant identity family to the `(m + 1)(n + 4) × (m + 1)(n + 4)`
identity matrix. -/
lemma diagBlock_one {m n : ℕ} : diagBlock (fun _ : Fin (m + 1) ↦ (1 : Matrix (Fin (n + 4))
    (Fin (n + 4)) ℝ)) = 1 := by
  ext r s
  dsimp [diagBlock]
  simp only [Matrix.one_apply]
  by_cases hrs : r = s
  · subst hrs; simp
  · have hneq : r.val / (n + 4) ≠ s.val / (n + 4) ∨ r.val % (n + 4) ≠ s.val % (n + 4) := by
      by_contra h
      push Not at h
      apply hrs; ext
      rw [← Nat.div_add_mod r.val (n + 4), ← Nat.div_add_mod s.val (n + 4), h.1, h.2]
    rw [ite_eq_right hrs]
    rcases hneq with h1 | h2
    · rw [ite_eq_right h1]
    · by_cases h1 : r.val / (n + 4) = s.val / (n + 4)
      · rw [ite_eq_left h1, ite_eq_right (fun h ↦ h2 (congrArg Fin.val h))]
      · rw [ite_eq_right h1]

/-- Left multiplication by `diagBlock L` acts blockwise on `stackAug B`. -/
lemma diagBlock_mul_stackAug {m n : ℕ}
    (L : Fin (m + 1) → Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ)
    (B : Fin (m + 1) → Matrix (Fin (n + 4)) (Fin (2 * n + 5)) ℝ) :
    diagBlock L * stackAug B = stackAug (fun i ↦ L i * B i) := by
  ext r c
  rw [Matrix.mul_apply, sum_diagBlock_mul]
  dsimp [stackAug]
  have hbi_eq (kl : Fin (n + 4)) :
      (⟨(blockRowEquiv m n
          (⟨r.val / (n + 4), (Nat.div_lt_iff_lt_mul (by omega)).mpr r.isLt⟩, kl)).val / (n + 4),
          (Nat.div_lt_iff_lt_mul (by omega)).mpr
            (blockRowEquiv m n _).isLt⟩ : Fin (m + 1)) =
        ⟨r.val / (n + 4), (Nat.div_lt_iff_lt_mul (by omega)).mpr r.isLt⟩ :=
    Fin.ext (mul_add_div_right_self kl.isLt)
  have hkl_eq (kl : Fin (n + 4)) :
      (⟨(blockRowEquiv m n
          (⟨r.val / (n + 4), (Nat.div_lt_iff_lt_mul (by omega)).mpr r.isLt⟩, kl)).val % (n + 4),
          Nat.mod_lt _ (by omega)⟩ : Fin (n + 4)) = kl :=
    Fin.ext (mul_add_mod_right_self kl.isLt)
  by_cases hcr : c.val = (m + 1) * (2 * n + 4)
  · rw [ite_eq_left hcr, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun kl _ ↦ ?_
    rw [ite_eq_left hcr, hbi_eq kl, hkl_eq kl]
  · rw [ite_eq_right hcr]
    by_cases hcb : c.val / (2 * n + 4) = r.val / (n + 4)
    · rw [ite_eq_left hcb, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun kl _ ↦ ?_
      have hcb' : c.val / (2 * n + 4) =
          (⟨(blockRowEquiv m n
            (⟨r.val / (n + 4), (Nat.div_lt_iff_lt_mul (by omega)).mpr r.isLt⟩, kl)).val / (n + 4),
            (Nat.div_lt_iff_lt_mul (by omega)).mpr
              (blockRowEquiv m n _).isLt⟩ : Fin (m + 1)).val := by
        rw [hbi_eq kl]; exact hcb
      rw [ite_eq_right hcr, ite_eq_left hcb', hbi_eq kl, hkl_eq kl]
    · rw [ite_eq_right hcb]
      refine Finset.sum_eq_zero fun kl _ ↦ ?_
      have hcb' : c.val / (2 * n + 4) ≠
          (⟨(blockRowEquiv m n
            (⟨r.val / (n + 4), (Nat.div_lt_iff_lt_mul (by omega)).mpr r.isLt⟩, kl)).val / (n + 4),
            (Nat.div_lt_iff_lt_mul (by omega)).mpr
              (blockRowEquiv m n _).isLt⟩ : Fin (m + 1)).val := by
        rw [hbi_eq kl]; exact hcb
      rw [ite_eq_right hcr, ite_eq_right hcb', mul_zero]

/-- Row permutation matrix in `GL ι ℝ` for any permutation `π : Equiv.Perm ι`. -/
noncomputable def permGL {ι : Type*} [Fintype ι] [DecidableEq ι] (π : Equiv.Perm ι) : GL ι ℝ where
  val := Matrix.of fun i j ↦ if π i = j then 1 else 0
  inv := Matrix.of fun i j ↦ if π.symm i = j then 1 else 0
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (π i)]
    · simp only [Matrix.of_apply, ite_true, one_mul, Equiv.symm_apply_apply]
    · intro k _ hk; simp [Matrix.of_apply, Ne.symm hk]
    · simp
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (π.symm i)]
    · simp only [Matrix.of_apply, ite_true, one_mul, Equiv.apply_symm_apply]
    · intro k _ hk; simp [Matrix.of_apply, Ne.symm hk]
    · simp

/-- Multiplying on the left by `permGL π` permutes rows by `π`. -/
lemma permGL_mul {ι c : Type*} [Fintype ι] [DecidableEq ι] (π : Equiv.Perm ι)
    (M : Matrix ι c ℝ) : (permGL π).val * M = M.submatrix π id := by
  ext i j
  rw [Matrix.mul_apply, Matrix.submatrix_apply, Finset.sum_eq_single (π i)]
  · simp [permGL]
  · intro k _ hk; simp [permGL, Ne.symm hk]
  · simp

/-- Reindexing rows of any matrix by a permutation `π : Equiv.Perm ι` preserves
`Matrix.RowEquivalent`. -/
lemma rowEquivalent_submatrix_perm {ι c : Type*} [Fintype ι] [DecidableEq ι] (π : Equiv.Perm ι)
    (M : Matrix ι c ℝ) : Matrix.RowEquivalent M (M.submatrix π id) :=
  ⟨permGL π, permGL_mul π M⟩

end BlockOperators

section CovariateRref

/-- Block-diagonal augmented matrix $(A \mid b)_{m, n}$ for $C : \mathrm{Fin}(m + 1)$ and
$Y : \mathrm{Fin}(n + 2)$ (`matrix:rref-with-covariates`). -/
noncomputable def covAugMatrix (m n : ℕ) (px : ℝ) (δX : Fin (m + 1) → ℝ)
    (py : Fin (n + 2) → ℝ) (pT10 pT11 : Fin (m + 1) → ℝ)
    (pE : Fin (n + 2) → Fin (m + 1) → ℝ) :
    Matrix (Fin ((m + 1) * (n + 4))) (Fin ((m + 1) * (2 * n + 4) + 1)) ℝ :=
  stackAug fun i ↦ augMatrix n (px + δX i) py (pT10 i) (pT11 i) (fun j ↦ pE j i)

/-- Intermediate block-diagonal reduced matrix before zero-row sorting. -/
noncomputable def covRrefMatrix (m n : ℕ) (px : ℝ) (δX : Fin (m + 1) → ℝ)
    (py : Fin (n + 2) → ℝ) (pT10 pT11 : Fin (m + 1) → ℝ)
    (pE : Fin (n + 2) → Fin (m + 1) → ℝ) :
    Matrix (Fin ((m + 1) * (n + 4))) (Fin ((m + 1) * (2 * n + 4) + 1)) ℝ :=
  stackAug fun i ↦ rrefMatrix n (px + δX i) py (pT10 i) (pT11 i) (fun j ↦ pE j i)

/-- Compatible block-diagonal reduced matrix before shuffling the zero rows of each block to the
bottom. -/
noncomputable def covRrefCompatBlockMatrix (m n : ℕ) (px : ℝ) (δX : Fin (m + 1) → ℝ)
    (py : Fin (n + 2) → ℝ) (pT11 : Fin (m + 1) → ℝ) (pE : Fin (n + 2) → Fin (m + 1) → ℝ) :
    Matrix (Fin ((m + 1) * (n + 4))) (Fin ((m + 1) * (2 * n + 4) + 1)) ℝ :=
  stackAug fun i ↦ rrefCompatMatrix n (px + δX i) py (pT11 i) (fun j ↦ pE j i)

private def covRowToFun (m n : ℕ) (k : Fin ((m + 1) * (n + 4))) : Fin ((m + 1) * (n + 4)) :=
  if hk : k.val < (m + 1) * (n + 3) then
    ⟨(k.val / (n + 3)) * (n + 4) + k.val % (n + 3), by
      have hi : k.val / (n + 3) < m + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hk
      have hr : k.val % (n + 3) < n + 3 := Nat.mod_lt _ (by omega)
      nlinarith⟩
  else
    ⟨(k.val - (m + 1) * (n + 3)) * (n + 4) + (n + 3), by
      have hi : k.val - (m + 1) * (n + 3) < m + 1 := by
        have hk' := k.isLt
        have hmul : (m + 1) * (n + 4) = (m + 1) * (n + 3) + (m + 1) := by ring
        omega
      nlinarith⟩

private def covRowInvFun (m n : ℕ) (s : Fin ((m + 1) * (n + 4))) : Fin ((m + 1) * (n + 4)) :=
  if hs : s.val % (n + 4) < n + 3 then
    ⟨(s.val / (n + 4)) * (n + 3) + s.val % (n + 4), by
      have hi : s.val / (n + 4) < m + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr s.isLt
      nlinarith⟩
  else
    ⟨(m + 1) * (n + 3) + s.val / (n + 4), by
      have hi : s.val / (n + 4) < m + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr s.isLt
      nlinarith⟩

private lemma covRowToFun_val_lt {m n : ℕ} {k : Fin ((m + 1) * (n + 4))}
    (hk : k.val < (m + 1) * (n + 3)) :
    (covRowToFun m n k).val = (k.val / (n + 3)) * (n + 4) + k.val % (n + 3) := by
  dsimp [covRowToFun]; rw [dite_eq_left hk]

private lemma covRowToFun_val_ge {m n : ℕ} {k : Fin ((m + 1) * (n + 4))}
    (hk : ¬ k.val < (m + 1) * (n + 3)) :
    (covRowToFun m n k).val = (k.val - (m + 1) * (n + 3)) * (n + 4) + (n + 3) := by
  dsimp [covRowToFun]; rw [dite_eq_right hk]

private lemma covRowInvFun_val_lt {m n : ℕ} {s : Fin ((m + 1) * (n + 4))}
    (hs : s.val % (n + 4) < n + 3) :
    (covRowInvFun m n s).val = (s.val / (n + 4)) * (n + 3) + s.val % (n + 4) := by
  dsimp [covRowInvFun]; rw [dite_eq_left hs]

private lemma covRowInvFun_val_ge {m n : ℕ} {s : Fin ((m + 1) * (n + 4))}
    (hs : ¬ s.val % (n + 4) < n + 3) :
    (covRowInvFun m n s).val = (m + 1) * (n + 3) + s.val / (n + 4) := by
  dsimp [covRowInvFun]; rw [dite_eq_right hs]

/-- Explicit row permutation moving the `(m + 1) * (n + 3)` pivot rows first and the `(m + 1)`
last rows (zero under compatibility) to the bottom (`Appendix/appendix_main.tex`, L3190, L3258).
-/
def covRowPerm (m n : ℕ) : Equiv.Perm (Fin ((m + 1) * (n + 4))) where
  toFun := covRowToFun m n
  invFun := covRowInvFun m n
  left_inv k := by
    ext
    by_cases hk : k.val < (m + 1) * (n + 3)
    · have hval := covRowToFun_val_lt hk
      have hmod_lt : k.val % (n + 3) < n + 4 :=
        Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)
      have hdiv : (covRowToFun m n k).val / (n + 4) = k.val / (n + 3) := by
        rw [hval]; exact mul_add_div_right_self hmod_lt
      have hmod : (covRowToFun m n k).val % (n + 4) = k.val % (n + 3) := by
        rw [hval]; exact mul_add_mod_right_self hmod_lt
      have hlt : (covRowToFun m n k).val % (n + 4) < n + 3 := by
        rw [hmod]; exact Nat.mod_lt _ (by omega)
      rw [covRowInvFun_val_lt hlt, hdiv, hmod, Nat.mul_comm (k.val / (n + 3)) (n + 3),
        Nat.div_add_mod]
    · have hval := covRowToFun_val_ge hk
      have hdiv : (covRowToFun m n k).val / (n + 4) = k.val - (m + 1) * (n + 3) := by
        rw [hval]; exact mul_add_div_right_self (by omega : n + 3 < n + 4)
      have hmod : (covRowToFun m n k).val % (n + 4) = n + 3 := by
        rw [hval]; exact mul_add_mod_right_self (by omega : n + 3 < n + 4)
      have hnot : ¬ (covRowToFun m n k).val % (n + 4) < n + 3 := by rw [hmod]; omega
      rw [covRowInvFun_val_ge hnot, hdiv]
      omega
  right_inv s := by
    ext
    by_cases hs : s.val % (n + 4) < n + 3
    · have hval := covRowInvFun_val_lt hs
      have hlt : (covRowInvFun m n s).val < (m + 1) * (n + 3) := by
        rw [hval]
        have hi : s.val / (n + 4) < m + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr s.isLt
        nlinarith
      have hdiv : (covRowInvFun m n s).val / (n + 3) = s.val / (n + 4) := by
        rw [hval]; exact mul_add_div_right_self hs
      have hmod : (covRowInvFun m n s).val % (n + 3) = s.val % (n + 4) := by
        rw [hval]; exact mul_add_mod_right_self hs
      rw [covRowToFun_val_lt hlt, hdiv, hmod, Nat.mul_comm (s.val / (n + 4)) (n + 4),
        Nat.div_add_mod]
    · have hval := covRowInvFun_val_ge hs
      have hmod_eq : s.val % (n + 4) = n + 3 := by
        have := Nat.mod_lt s.val (by omega : 0 < n + 4); omega
      have hnot : ¬ (covRowInvFun m n s).val < (m + 1) * (n + 3) :=
        Nat.not_lt.mpr (hval.symm ▸ Nat.le_add_right _ _)
      rw [covRowToFun_val_ge hnot, hval]
      have hsub : (m + 1) * (n + 3) + s.val / (n + 4) - (m + 1) * (n + 3) = s.val / (n + 4) := by
        omega
      rw [hsub, ← hmod_eq, Nat.mul_comm (s.val / (n + 4)) (n + 4), Nat.div_add_mod]

/-- Sorted reduced row echelon form `{A | b}^R_{m, n}` (`matrix:rref-with-covariates`) obtained
from `covRrefCompatBlockMatrix` via `covRowPerm`. -/
noncomputable def covRrefCompatSortedMatrix (m n : ℕ) (px : ℝ) (δX : Fin (m + 1) → ℝ)
    (py : Fin (n + 2) → ℝ) (pT11 : Fin (m + 1) → ℝ) (pE : Fin (n + 2) → Fin (m + 1) → ℝ) :
    Matrix (Fin ((m + 1) * (n + 4))) (Fin ((m + 1) * (2 * n + 4) + 1)) ℝ :=
  (covRrefCompatBlockMatrix m n px δX py pT11 pE).submatrix (covRowPerm m n) id

/-- Block-diagonal left multiplier reducing `covAugMatrix` to `covRrefMatrix`. -/
noncomputable def covRrefLeftMult (m n : ℕ) (px : ℝ) (δX : Fin (m + 1) → ℝ)
    (py : Fin (n + 2) → ℝ) :
    Matrix (Fin ((m + 1) * (n + 4))) (Fin ((m + 1) * (n + 4))) ℝ :=
  diagBlock fun i ↦ rrefLeftMult n (px + δX i) py

/-- Explicit inverse of `covRrefLeftMult`. -/
noncomputable def covRrefLeftInv (m n : ℕ) (px : ℝ) (δX : Fin (m + 1) → ℝ)
    (py : Fin (n + 2) → ℝ) :
    Matrix (Fin ((m + 1) * (n + 4))) (Fin ((m + 1) * (n + 4))) ℝ :=
  diagBlock fun i ↦ rrefLeftInv n (px + δX i) py

/-- Left multiplication identity `covRrefLeftMult * covAugMatrix = covRrefMatrix`. -/
theorem covRrefLeftMult_mul_covAugMatrix (m n : ℕ) {px : ℝ} {δX : Fin (m + 1) → ℝ}
    {py : Fin (n + 2) → ℝ} (pT10 pT11 : Fin (m + 1) → ℝ)
    (pE : Fin (n + 2) → Fin (m + 1) → ℝ)
    (hq1 : ∀ i, 1 - px - δX i ≠ 0) (hpy : ∀ j, py j ≠ 0) :
    covRrefLeftMult m n px δX py * covAugMatrix m n px δX py pT10 pT11 pE =
      covRrefMatrix m n px δX py pT10 pT11 pE := by
  rw [covRrefLeftMult, covAugMatrix, covRrefMatrix, diagBlock_mul_stackAug]
  congr 1; funext i
  have hq1' : 1 - (px + δX i) ≠ 0 := by simpa only [sub_add_eq_sub_sub] using hq1 i
  exact rrefLeftMult_mul_augMatrix n (pT10 i) (pT11 i) (fun j ↦ pE j i) hq1' hpy

/-- Row equivalence `covAugMatrix ~ covRrefMatrix`. -/
theorem covAugMatrix_rowEquivalent_covRrefMatrix (m n : ℕ) {px : ℝ} {δX : Fin (m + 1) → ℝ}
    {py : Fin (n + 2) → ℝ} (pT10 pT11 : Fin (m + 1) → ℝ)
    (pE : Fin (n + 2) → Fin (m + 1) → ℝ)
    (hq1 : ∀ i, 1 - px - δX i ≠ 0) (hpy : ∀ j, py j ≠ 0) :
    Matrix.RowEquivalent (covAugMatrix m n px δX py pT10 pT11 pE)
      (covRrefMatrix m n px δX py pT10 pT11 pE) := by
  have hq1' (i : Fin (m + 1)) : 1 - (px + δX i) ≠ 0 := by
    simpa only [sub_add_eq_sub_sub] using hq1 i
  let U : GL (Fin ((m + 1) * (n + 4))) ℝ :=
    { val := covRrefLeftMult m n px δX py
      inv := covRrefLeftInv m n px δX py
      val_inv := by
        rw [covRrefLeftMult, covRrefLeftInv, diagBlock_mul_diagBlock]
        simp_rw [rrefLeftMult_mul_inv n (hq1' _) hpy]
        exact diagBlock_one
      inv_val := by
        rw [covRrefLeftInv, covRrefLeftMult, diagBlock_mul_diagBlock]
        simp_rw [rrefLeftInv_mul_mult n (hq1' _) hpy]
        exact diagBlock_one }
  exact ⟨U, covRrefLeftMult_mul_covAugMatrix m n pT10 pT11 pE hq1 hpy⟩

/-- Under stratum-wise marginal compatibility, `covRrefMatrix = covRrefCompatBlockMatrix`. -/
theorem covRrefMatrix_eq_covRrefCompatBlockMatrix_of_compat (m n : ℕ) {px : ℝ}
    {δX : Fin (m + 1) → ℝ} {py : Fin (n + 2) → ℝ} {pT10 pT11 : Fin (m + 1) → ℝ}
    {pE : Fin (n + 2) → Fin (m + 1) → ℝ} (hpyN : py ⟨n + 1, by omega⟩ ≠ 0)
    (hcompat : ∀ i, pT11 i * (px + δX i) + pT10 i * (1 - px - δX i) =
      ∑ j : Fin (n + 2), py j * pE j i) :
    covRrefMatrix m n px δX py pT10 pT11 pE =
      covRrefCompatBlockMatrix m n px δX py pT11 pE := by
  rw [covRrefMatrix, covRrefCompatBlockMatrix]
  congr 1; funext i
  have hcompat' : pT11 i * (px + δX i) + pT10 i * (1 - (px + δX i)) =
      ∑ j : Fin (n + 2), py j * pE j i := by
    simpa only [sub_add_eq_sub_sub] using hcompat i
  exact rrefMatrix_eq_rrefCompatMatrix_of_compat n hpyN hcompat'

/-- **Proposition $P(m, n)$ (`matrix:rref-with-covariates`)**: under stratum-wise marginal
compatibility, `covAugMatrix` is `Matrix.RowEquivalent` to the zero-row-sorted matrix
`covRrefCompatSortedMatrix`. -/
theorem covAugMatrix_rowEquivalent_covRrefCompatSorted (m n : ℕ) {px : ℝ}
    {δX : Fin (m + 1) → ℝ} {py : Fin (n + 2) → ℝ} {pT10 pT11 : Fin (m + 1) → ℝ}
    {pE : Fin (n + 2) → Fin (m + 1) → ℝ}
    (hq1 : ∀ i, 1 - px - δX i ≠ 0) (hpy : ∀ j, py j ≠ 0)
    (hcompat : ∀ i, pT11 i * (px + δX i) + pT10 i * (1 - px - δX i) =
      ∑ j : Fin (n + 2), py j * pE j i) :
    Matrix.RowEquivalent (covAugMatrix m n px δX py pT10 pT11 pE)
      (covRrefCompatSortedMatrix m n px δX py pT11 pE) := by
  have h1 := covAugMatrix_rowEquivalent_covRrefMatrix m n pT10 pT11 pE hq1 hpy
  rw [covRrefMatrix_eq_covRrefCompatBlockMatrix_of_compat m n (hpy ⟨n + 1, by omega⟩) hcompat] at h1
  exact h1.trans (rowEquivalent_submatrix_perm (covRowPerm m n) _)

end CovariateRref

section CovariateReducedRowEchelon

private def covPivotLoc (r : ℕ) : ℕ :=
  if r = 0 then 0 else if r = 1 then 1 else 2 * (r - 1)

private lemma covPivotLoc_lt {n r : ℕ} (hr : r < n + 3) : covPivotLoc r < 2 * n + 4 := by
  dsimp [covPivotLoc]; split_ifs <;> omega

private lemma covPivotLoc_strictMono {r₁ r₂ : ℕ} (h12 : r₁ < r₂) :
    covPivotLoc r₁ < covPivotLoc r₂ := by
  dsimp [covPivotLoc]; split_ifs <;> omega

private lemma covPivotCol_lt_cols {m n : ℕ} {k : Fin ((m + 1) * (n + 4))}
    (hk : k.val < (m + 1) * (n + 3)) :
    (k.val / (n + 3)) * (2 * n + 4) + covPivotLoc (k.val % (n + 3)) <
      (m + 1) * (2 * n + 4) + 1 := by
  have hi : k.val / (n + 3) < m + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hk
  have hp : covPivotLoc (k.val % (n + 3)) < 2 * n + 4 := covPivotLoc_lt (Nat.mod_lt _ (by omega))
  nlinarith

private lemma covRrefCompatSortedMatrix_apply_lt {m n : ℕ} (px : ℝ) (δX : Fin (m + 1) → ℝ)
    (py : Fin (n + 2) → ℝ) (pT11 : Fin (m + 1) → ℝ) (pE : Fin (n + 2) → Fin (m + 1) → ℝ)
    {k : Fin ((m + 1) * (n + 4))} (hk : k.val < (m + 1) * (n + 3))
    (c : Fin ((m + 1) * (2 * n + 4) + 1)) :
    covRrefCompatSortedMatrix m n px δX py pT11 pE k c =
      let i : Fin (m + 1) := ⟨k.val / (n + 3), (Nat.div_lt_iff_lt_mul (by omega)).mpr hk⟩
      let r : Fin (n + 4) := ⟨k.val % (n + 3),
        Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩
      if c.val = (m + 1) * (2 * n + 4) then
        rrefCompatMatrix n (px + δX i) py (pT11 i) (fun j ↦ pE j i) r ⟨2 * n + 4, by omega⟩
      else if c.val / (2 * n + 4) = i.val then
        rrefCompatMatrix n (px + δX i) py (pT11 i) (fun j ↦ pE j i) r
          ⟨c.val % (2 * n + 4), by have := Nat.mod_lt c.val (by omega : 0 < 2 * n + 4); omega⟩
      else 0 := by
  dsimp [covRrefCompatSortedMatrix, covRrefCompatBlockMatrix, stackAug]
  have hrow : (covRowPerm m n k).val = (k.val / (n + 3)) * (n + 4) + k.val % (n + 3) :=
    covRowToFun_val_lt hk
  have hmod_lt : k.val % (n + 3) < n + 4 := Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)
  have hmod : (covRowPerm m n k).val % (n + 4) = k.val % (n + 3) := by
    rw [hrow]; exact mul_add_mod_right_self hmod_lt
  have hdiv : (covRowPerm m n k).val / (n + 4) = k.val / (n + 3) := by
    rw [hrow]; exact mul_add_div_right_self hmod_lt
  simp_rw [hmod, hdiv]

private lemma covRrefCompatSortedMatrix_row_zero {m n : ℕ} (px : ℝ) (δX : Fin (m + 1) → ℝ)
    (py : Fin (n + 2) → ℝ) (pT11 : Fin (m + 1) → ℝ) (pE : Fin (n + 2) → Fin (m + 1) → ℝ)
    {k : Fin ((m + 1) * (n + 4))} (hk : ¬ k.val < (m + 1) * (n + 3))
    (c : Fin ((m + 1) * (2 * n + 4) + 1)) :
    covRrefCompatSortedMatrix m n px δX py pT11 pE k c = 0 := by
  dsimp [covRrefCompatSortedMatrix, covRrefCompatBlockMatrix, stackAug]
  have hrow : (covRowPerm m n k).val =
      (k.val - (m + 1) * (n + 3)) * (n + 4) + (n + 3) :=
    covRowToFun_val_ge hk
  have hmod : (covRowPerm m n k).val % (n + 4) = n + 3 := by
    rw [hrow]; exact mul_add_mod_right_self (by omega : n + 3 < n + 4)
  split_ifs with hc1 hc2
  · rw [rrefCompatMatrix_apply]; simp [hmod]
  · rw [rrefCompatMatrix_apply]; simp [hmod]
  · rfl

private lemma rrefCompatMatrix_entry_pivot {n : ℕ} (qx : ℝ) (py : Fin (n + 2) → ℝ) (pT11 : ℝ)
    (pE : Fin (n + 2) → ℝ) {r : Fin (n + 4)} (hr : r.val < n + 3) :
    rrefCompatMatrix n qx py pT11 pE r ⟨covPivotLoc r.val, by
      have := covPivotLoc_lt hr; omega⟩ = 1 := by
  rw [rrefCompatMatrix_apply]
  dsimp [covPivotLoc]
  split_ifs <;> first | rfl | omega

private lemma rrefCompatMatrix_entry_lt_pivot {n : ℕ} (qx : ℝ) (py : Fin (n + 2) → ℝ) (pT11 : ℝ)
    (pE : Fin (n + 2) → ℝ) {r : Fin (n + 4)} (hr : r.val < n + 3)
    {c : Fin (2 * n + 5)} (hc : c.val < covPivotLoc r.val) :
    rrefCompatMatrix n qx py pT11 pE r c = 0 := by
  dsimp [covPivotLoc] at hc
  rw [rrefCompatMatrix_apply]
  split_ifs at hc <;> (dsimp only; split_ifs) <;> first | rfl | omega

private lemma rrefCompatMatrix_entry_pivot_ne {n : ℕ} (qx : ℝ) (py : Fin (n + 2) → ℝ) (pT11 : ℝ)
    (pE : Fin (n + 2) → ℝ) {r₁ r₂ : Fin (n + 4)} (hne : r₁ ≠ r₂) (hr₂ : r₂.val < n + 3) :
    rrefCompatMatrix n qx py pT11 pE r₁ ⟨covPivotLoc r₂.val, by
      have := covPivotLoc_lt hr₂; omega⟩ = 0 := by
  have hne' : r₁.val ≠ r₂.val := fun h ↦ hne (Fin.ext h)
  rw [rrefCompatMatrix_apply]
  dsimp [covPivotLoc]
  split_ifs <;> first | rfl | contradiction | omega

private lemma covRrefCompatSortedMatrix_pivot_one {m n : ℕ} (px : ℝ) (δX : Fin (m + 1) → ℝ)
    (py : Fin (n + 2) → ℝ) (pT11 : Fin (m + 1) → ℝ) (pE : Fin (n + 2) → Fin (m + 1) → ℝ)
    {k : Fin ((m + 1) * (n + 4))} (hk : k.val < (m + 1) * (n + 3)) :
    covRrefCompatSortedMatrix m n px δX py pT11 pE k
      ⟨(k.val / (n + 3)) * (2 * n + 4) + covPivotLoc (k.val % (n + 3)),
        covPivotCol_lt_cols hk⟩ = 1 := by
  rw [covRrefCompatSortedMatrix_apply_lt px δX py pT11 pE hk]
  have hi : k.val / (n + 3) < m + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hk
  have hp : covPivotLoc (k.val % (n + 3)) < 2 * n + 4 := covPivotLoc_lt (Nat.mod_lt _ (by omega))
  have hnot : (k.val / (n + 3)) * (2 * n + 4) + covPivotLoc (k.val % (n + 3)) ≠
      (m + 1) * (2 * n + 4) := by nlinarith
  have hdiv : ((k.val / (n + 3)) * (2 * n + 4) + covPivotLoc (k.val % (n + 3))) / (2 * n + 4) =
      k.val / (n + 3) :=
    mul_add_div_right_self hp
  have hmod : ((k.val / (n + 3)) * (2 * n + 4) + covPivotLoc (k.val % (n + 3))) % (2 * n + 4) =
      covPivotLoc (k.val % (n + 3)) :=
    mul_add_mod_right_self hp
  dsimp only
  rw [ite_eq_right hnot, ite_eq_left hdiv]
  have hrlt : (k.val % (n + 3)) < n + 3 := Nat.mod_lt _ (by omega)
  have hmod_lt : ((k.val / (n + 3)) * (2 * n + 4) + covPivotLoc (k.val % (n + 3))) %
      (2 * n + 4) < 2 * n + 5 :=
    Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)
  have heq : (⟨((k.val / (n + 3)) * (2 * n + 4) + covPivotLoc (k.val % (n + 3))) % (2 * n + 4),
      hmod_lt⟩ : Fin (2 * n + 5)) = ⟨covPivotLoc (k.val % (n + 3)), by omega⟩ := Fin.ext hmod
  rw [heq]
  exact rrefCompatMatrix_entry_pivot _ _ _ _ hrlt

private lemma covRrefCompatSortedMatrix_lt_pivot_zero {m n : ℕ} (px : ℝ) (δX : Fin (m + 1) → ℝ)
    (py : Fin (n + 2) → ℝ) (pT11 : Fin (m + 1) → ℝ) (pE : Fin (n + 2) → Fin (m + 1) → ℝ)
    {k : Fin ((m + 1) * (n + 4))} (hk : k.val < (m + 1) * (n + 3))
    {c : Fin ((m + 1) * (2 * n + 4) + 1)}
    (hc : c.val < (k.val / (n + 3)) * (2 * n + 4) + covPivotLoc (k.val % (n + 3))) :
    covRrefCompatSortedMatrix m n px δX py pT11 pE k c = 0 := by
  have hi : k.val / (n + 3) < m + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hk
  have hp : covPivotLoc (k.val % (n + 3)) < 2 * n + 4 := covPivotLoc_lt (Nat.mod_lt _ (by omega))
  have hnot : c.val ≠ (m + 1) * (2 * n + 4) := by nlinarith
  rw [covRrefCompatSortedMatrix_apply_lt px δX py pT11 pE hk]
  dsimp only
  rw [ite_eq_right hnot]
  by_cases hdiv : c.val / (2 * n + 4) = k.val / (n + 3)
  · rw [ite_eq_left hdiv]
    have hclt : c.val % (2 * n + 4) < covPivotLoc (k.val % (n + 3)) := by
      have hdecomp := Nat.div_add_mod c.val (2 * n + 4)
      rw [hdiv, Nat.mul_comm (2 * n + 4) (k.val / (n + 3))] at hdecomp
      omega
    exact rrefCompatMatrix_entry_lt_pivot _ _ _ _ (Nat.mod_lt _ (by omega)) hclt
  · rw [ite_eq_right hdiv]

private lemma covRrefCompatSortedMatrix_isLeadingEntry_pivot {m n : ℕ} (px : ℝ)
    (δX : Fin (m + 1) → ℝ) (py : Fin (n + 2) → ℝ) (pT11 : Fin (m + 1) → ℝ)
    (pE : Fin (n + 2) → Fin (m + 1) → ℝ) {k : Fin ((m + 1) * (n + 4))}
    (hk : k.val < (m + 1) * (n + 3)) :
    (covRrefCompatSortedMatrix m n px δX py pT11 pE).IsLeadingEntry k
      ⟨(k.val / (n + 3)) * (2 * n + 4) + covPivotLoc (k.val % (n + 3)),
        covPivotCol_lt_cols hk⟩ :=
  ⟨fun _ hc ↦ covRrefCompatSortedMatrix_lt_pivot_zero px δX py pT11 pE hk hc,
    by rw [covRrefCompatSortedMatrix_pivot_one px δX py pT11 pE hk]; exact one_ne_zero⟩

/-- `covRrefCompatSortedMatrix` is genuinely in reduced row echelon form
(`Matrix.IsReducedRowEchelon`) for all $m, n : \mathbb{N}$. -/
theorem isReducedRowEchelon_covRrefCompatSorted (m n : ℕ) (px : ℝ) (δX : Fin (m + 1) → ℝ)
    (py : Fin (n + 2) → ℝ) (pT11 : Fin (m + 1) → ℝ) (pE : Fin (n + 2) → Fin (m + 1) → ℝ) :
    (covRrefCompatSortedMatrix m n px δX py pT11 pE).IsReducedRowEchelon := by
  constructor
  · intro k₁ k₂ h12 c₂ hc₂
    by_cases hk₂ : k₂.val < (m + 1) * (n + 3)
    · have hk₁ : k₁.val < (m + 1) * (n + 3) := lt_trans h12 hk₂
      let p₁ : Fin ((m + 1) * (2 * n + 4) + 1) :=
        ⟨(k₁.val / (n + 3)) * (2 * n + 4) + covPivotLoc (k₁.val % (n + 3)),
          covPivotCol_lt_cols hk₁⟩
      have hle : c₂.val ≤ p₁.val := by
        by_contra hgt
        have hlt : p₁ < c₂ := by dsimp [p₁]; exact Nat.lt_of_not_le hgt
        have h0 := hc₂ p₁ hlt
        rw [covRrefCompatSortedMatrix_pivot_one px δX py pT11 pE hk₁] at h0
        exact one_ne_zero h0
      have hmono : p₁.val <
          (k₂.val / (n + 3)) * (2 * n + 4) + covPivotLoc (k₂.val % (n + 3)) := by
        dsimp [p₁]
        have hlt : k₁.val < k₂.val := h12
        by_cases hq : k₁.val / (n + 3) = k₂.val / (n + 3)
        · rw [hq]
          have hm : k₁.val % (n + 3) < k₂.val % (n + 3) := by
            have h1 := Nat.div_add_mod k₁.val (n + 3)
            have h2 := Nat.div_add_mod k₂.val (n + 3)
            rw [hq] at h1
            omega
          exact Nat.add_lt_add_left (covPivotLoc_strictMono hm) _
        · have hq_lt : k₁.val / (n + 3) < k₂.val / (n + 3) :=
            lt_of_le_of_ne (Nat.div_le_div_right hlt.le) hq
          have hp₁ := covPivotLoc_lt (Nat.mod_lt k₁.val (by omega : 0 < n + 3))
          nlinarith
      exact covRrefCompatSortedMatrix_lt_pivot_zero px δX py pT11 pE hk₂ (lt_of_le_of_lt hle hmono)
    · exact covRrefCompatSortedMatrix_row_zero px δX py pT11 pE hk₂ c₂
  · intro k c hc
    by_cases hk : k.val < (m + 1) * (n + 3)
    · have hlead := covRrefCompatSortedMatrix_isLeadingEntry_pivot px δX py pT11 pE hk
      rw [hc.unique hlead]
      exact covRrefCompatSortedMatrix_pivot_one px δX py pT11 pE hk
    · exact False.elim (hc.2 (covRrefCompatSortedMatrix_row_zero px δX py pT11 pE hk c))
  · intro k₁ k₂ c h12 hc
    by_cases hk₂ : k₂.val < (m + 1) * (n + 3)
    · have hlead := covRrefCompatSortedMatrix_isLeadingEntry_pivot px δX py pT11 pE hk₂
      rw [hc.unique hlead]
      by_cases hk₁ : k₁.val < (m + 1) * (n + 3)
      · rw [covRrefCompatSortedMatrix_apply_lt px δX py pT11 pE hk₁]
        have hi₂ : k₂.val / (n + 3) < m + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hk₂
        have hp₂ := covPivotLoc_lt (Nat.mod_lt k₂.val (by omega : 0 < n + 3))
        have hnot : (k₂.val / (n + 3)) * (2 * n + 4) + covPivotLoc (k₂.val % (n + 3)) ≠
            (m + 1) * (2 * n + 4) := by nlinarith
        have hdiv : ((k₂.val / (n + 3)) * (2 * n + 4) + covPivotLoc (k₂.val % (n + 3))) /
            (2 * n + 4) = k₂.val / (n + 3) :=
          mul_add_div_right_self hp₂
        have hmod : ((k₂.val / (n + 3)) * (2 * n + 4) + covPivotLoc (k₂.val % (n + 3))) %
            (2 * n + 4) = covPivotLoc (k₂.val % (n + 3)) :=
          mul_add_mod_right_self hp₂
        dsimp only
        rw [ite_eq_right hnot]
        by_cases hq : k₂.val / (n + 3) = k₁.val / (n + 3)
        · rw [ite_eq_left (by rw [hdiv, hq])]
          have hmod_lt : ((k₂.val / (n + 3)) * (2 * n + 4) + covPivotLoc (k₂.val % (n + 3))) %
              (2 * n + 4) < 2 * n + 5 :=
            Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)
          have heq : (⟨((k₂.val / (n + 3)) * (2 * n + 4) + covPivotLoc (k₂.val % (n + 3))) %
              (2 * n + 4), hmod_lt⟩ : Fin (2 * n + 5)) =
              ⟨covPivotLoc (k₂.val % (n + 3)), by omega⟩ := Fin.ext hmod
          rw [heq]
          have hne_r : (⟨k₁.val % (n + 3),
              Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin (n + 4)) ≠
              ⟨k₂.val % (n + 3), Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩ := by
            intro h
            have hm : k₁.val % (n + 3) = k₂.val % (n + 3) := congrArg Fin.val h
            have h1 := Nat.div_add_mod k₁.val (n + 3)
            have h2 := Nat.div_add_mod k₂.val (n + 3)
            rw [← hq, hm] at h1
            exact h12.ne (Fin.ext (by omega))
          have hq_fin : (⟨k₁.val / (n + 3), (Nat.div_lt_iff_lt_mul (by omega)).mpr hk₁⟩ :
              Fin (m + 1)) = ⟨k₂.val / (n + 3), hi₂⟩ := Fin.ext hq.symm
          rw [hq_fin]
          exact rrefCompatMatrix_entry_pivot_ne _ _ _ _ hne_r (Nat.mod_lt _ (by omega))
        · rw [ite_eq_right (by rw [hdiv]; exact hq)]
      · exact covRrefCompatSortedMatrix_row_zero px δX py pT11 pE hk₁ _
    · exact False.elim (hc.2 (covRrefCompatSortedMatrix_row_zero px δX py pT11 pE hk₂ c))

end CovariateReducedRowEchelon

section DoubleInduction

/-- **Induction Step I** ($P(m, n - 1) \to P(m, n)$): lifting the single-block inductive step
`rrefStepLeft_mul_lift` via `diagBlock` derives `covRrefLeftMult m (n + 1) px δX py` from
`covRrefLeftMult m n px δX (Fin.init py)`. -/
theorem covRrefStepLeft_mul_lift (m n : ℕ) {px : ℝ} {δX : Fin (m + 1) → ℝ}
    {py : Fin (n + 3) → ℝ} (hq1 : ∀ i, 1 - px - δX i ≠ 0) (hpy : ∀ j, py j ≠ 0) :
    (diagBlock fun i ↦ rrefStepLeft n (px + δX i) py) *
        (diagBlock fun i ↦ liftLeftMult n (rrefLeftMult n (px + δX i) (Fin.init py))) =
      covRrefLeftMult m (n + 1) px δX py := by
  rw [diagBlock_mul_diagBlock, covRrefLeftMult]
  congr 1; funext i
  have hq1' : 1 - (px + δX i) ≠ 0 := by simpa only [sub_add_eq_sub_sub] using hq1 i
  exact rrefStepLeft_mul_lift n hq1' hpy

/-- Block-embedding `covAugMatrix (m + 1) n` splits into `covAugMatrix m n` on rows
`0..(m+1)*(n+4)-1` and the `(m + 1)`-st stratum `augMatrix n` on the bottom `(n + 4)` rows,
matching Induction Step II (`Appendix/appendix_main.tex`, L3192--3258). -/
lemma covAugMatrix_succ_top_bottom (m n : ℕ) (px : ℝ) (δX : Fin (m + 2) → ℝ)
    (py : Fin (n + 2) → ℝ) (pT10 pT11 : Fin (m + 2) → ℝ)
    (pE : Fin (n + 2) → Fin (m + 2) → ℝ) :
    (∀ (r : Fin ((m + 1) * (n + 4))) (c : Fin ((m + 1) * (2 * n + 4) + 1)),
      covAugMatrix (m + 1) n px δX py pT10 pT11 pE
        ⟨r.val, by have := r.isLt; nlinarith⟩
        (if c.val = (m + 1) * (2 * n + 4) then
           ⟨(m + 2) * (2 * n + 4), by have : m + 2 = m + 1 + 1 := rfl; rw [this]; omega⟩
         else ⟨c.val, by have := c.isLt; nlinarith⟩) =
        covAugMatrix m n px (Fin.init δX) py (Fin.init pT10) (Fin.init pT11)
          (fun j ↦ Fin.init (pE j)) r c) ∧
    (∀ (r : Fin (n + 4)) (c : Fin (2 * n + 5)),
      covAugMatrix (m + 1) n px δX py pT10 pT11 pE
        ⟨(m + 1) * (n + 4) + r.val, by have := r.isLt; nlinarith⟩
        ⟨(m + 1) * (2 * n + 4) + c.val, by have := c.isLt; nlinarith⟩ =
        augMatrix n (px + δX (Fin.last (m + 1))) py (pT10 (Fin.last (m + 1)))
          (pT11 (Fin.last (m + 1))) (fun j ↦ pE j (Fin.last (m + 1))) r c) := by
  constructor
  · intro r c
    have hrdiv : r.val / (n + 4) < m + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr r.isLt
    by_cases hcr : c.val = (m + 1) * (2 * n + 4)
    · rw [ite_eq_left hcr]
      dsimp [covAugMatrix, stackAug]
      rw [ite_eq_left (by ring : (m + 2) * (2 * n + 4) = (m + 1 + 1) * (2 * n + 4)),
        ite_eq_left hcr]
      simp [Fin.init, Fin.castSucc]
    · rw [ite_eq_right hcr]
      dsimp [covAugMatrix, stackAug]
      have hclt : c.val < (m + 1) * (2 * n + 4) := by omega
      have hcnot : c.val ≠ (m + 1 + 1) * (2 * n + 4) := by nlinarith
      rw [ite_eq_right hcnot, ite_eq_right hcr]
      simp [Fin.init, Fin.castSucc]
  · intro r c
    have hdiv : ((m + 1) * (n + 4) + r.val) / (n + 4) = m + 1 :=
      mul_add_div_right_self r.isLt
    have hmod : ((m + 1) * (n + 4) + r.val) % (n + 4) = r.val :=
      mul_add_mod_right_self r.isLt
    dsimp [covAugMatrix, stackAug]
    by_cases hcr : c.val = 2 * n + 4
    · have hceq : (m + 1) * (2 * n + 4) + c.val = (m + 1 + 1) * (2 * n + 4) := by
        rw [hcr]; ring
      have hc_fin : c = ⟨2 * n + 4, by omega⟩ := Fin.ext hcr
      rw [ite_eq_left hceq, hc_fin]
      simp [hdiv, hmod, Fin.last]
    · have hclt : c.val < 2 * n + 4 := by omega
      have hcne : (m + 1) * (2 * n + 4) + c.val ≠ (m + 1 + 1) * (2 * n + 4) := by nlinarith
      have hcdiv : ((m + 1) * (2 * n + 4) + c.val) / (2 * n + 4) = m + 1 :=
        mul_add_div_right_self hclt
      have hcmod : ((m + 1) * (2 * n + 4) + c.val) % (2 * n + 4) = c.val :=
        mul_add_mod_right_self hclt
      rw [ite_eq_right hcne, ite_eq_left (by simp [hdiv, hcdiv])]
      simp [hdiv, hmod, hcmod, Fin.last]

/-- **Induction Step II** ($P(m, n) \to P(m + 1, n)$): if every prefix `0..m` has non-zero
$(1 - p_x - \delta^i_X)$ and the $(m + 1)$-st block also satisfies
$(1 - p_x - \delta^{m+1}_X) \ne 0$ and marginal compatibility, then `covAugMatrix (m + 1) n` is
row-equivalent to `covRrefCompatSortedMatrix (m + 1) n` and hence in RREF. -/
theorem covAugMatrix_rowEquivalent_succ (m n : ℕ) {px : ℝ} {δX : Fin (m + 2) → ℝ}
    {py : Fin (n + 2) → ℝ} {pT10 pT11 : Fin (m + 2) → ℝ}
    {pE : Fin (n + 2) → Fin (m + 2) → ℝ}
    (hprev_q : ∀ i : Fin (m + 1), 1 - px - Fin.init δX i ≠ 0)
    (hlast_q : 1 - px - δX (Fin.last (m + 1)) ≠ 0)
    (hpy : ∀ j, py j ≠ 0)
    (hcompat : ∀ i, pT11 i * (px + δX i) + pT10 i * (1 - px - δX i) =
      ∑ j : Fin (n + 2), py j * pE j i) :
    Matrix.RowEquivalent (covAugMatrix (m + 1) n px δX py pT10 pT11 pE)
      (covRrefCompatSortedMatrix (m + 1) n px δX py pT11 pE) := by
  have hq1 : ∀ i : Fin (m + 2), 1 - px - δX i ≠ 0 := fun i ↦ by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact hprev_q j
    · exact hlast_q
  exact covAugMatrix_rowEquivalent_covRrefCompatSorted (m + 1) n hq1 hpy hcompat

end DoubleInduction

end

end Papers.arxiv_2310_08406
