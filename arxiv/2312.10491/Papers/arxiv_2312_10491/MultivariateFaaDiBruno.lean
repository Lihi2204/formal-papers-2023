module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael P. Evers, Markus Kontny, "A
   Generalized Representation of Fa\'a di Bruno's Formula Using Multivariate Bell Polynomials",
   arXiv:2312.10491, https://arxiv.org/abs/2312.10491. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2312_10491.MatrixCalculus
public import Papers.arxiv_2312_10491.ShuffleRecurrence
public import Papers.arxiv_2312_10491.Symmetrizer
public import Papers.arxiv_2312_10491.Univariate
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Multivariate Bell Polynomial Recurrences and Generalized Faà di Bruno's Formula

This module formalizes the differential recurrences for multivariate matrix-valued partial Bell
polynomials, the preparatory composition invariance lemma, the inductive proof of the generalized
multivariate Faà di Bruno formula, and the Holmquist-symmetrized derivative matrix formula of
Evers and Kontny (`arXiv:2312.10491v1`) under standard Lean axioms.

## Main declarations

* `mul_matrixDeriv_mvPartialBellPoly_of_invariant` and `mvPartialBellPoly_recurrence_deriv`:
  symmetric-row and `rowKroneckerPow` forms of the Magnus--Neudecker derivative recurrence for
  `mvPartialBellPoly`.
* `mul_mvPartialBellPoly_succ_of_invariant` and `mvPartialBellPoly_recurrence_succ`:
  symmetric-row and `rowKroneckerPow` forms of the order-stepping recurrence for
  `mvPartialBellPoly`.
* `prepFaa_right` and `prepFaa_left`: preparatory composition invariance identities for right and
  left Kronecker placements of `derivMatrix 1 g x`.
* `faaDiBruno_multivariate`, `faaDiBruno_multivariate_on`, and
  `iteratedFDeriv_comp_eq_mvPartialBellPoly`: generalized multivariate Faà di Bruno formula for
  higher total differentials and iterated Fréchet derivatives.
* `derivMatrix_comp_eq_sum_mul_symmetrizer`: Holmquist-symmetrized derivative matrix formula for
  compositions.

## Source correspondence

* Section 4, Proposition 1 ii)--iii):
  `mul_matrixDeriv_mvPartialBellPoly_of_invariant`, `mvPartialBellPoly_recurrence_deriv`,
  `mul_mvPartialBellPoly_succ_of_invariant`, `mvPartialBellPoly_recurrence_succ`.
* Section 5, Lemma 3 and Theorem 4:
  `prepFaa_right`, `prepFaa_left`, `faaDiBruno_multivariate`, `faaDiBruno_multivariate_on`,
  `iteratedFDeriv_comp_eq_mvPartialBellPoly`.
* Section 6 and Appendix B: `derivMatrix_comp_eq_sum_mul_symmetrizer`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_10491

open scoped Matrix Kronecker Topology ContDiff

/-! ### Kronecker Power Splitting, Factor Permutations, and Bell Slot Bijections -/

private lemma finProdFinEquiv_zero_right' {t : ℕ} (j : Fin t) :
    finProdFinEquiv (j, (0 : Fin 1)) = finCongr (mul_one t).symm j := by
  ext; simp [finProdFinEquiv_apply_val]

private lemma flatKronecker_zero_left {r₁ c₁ r₂ c₂ : ℕ} (B : Matrix (Fin r₂) (Fin c₂) ℝ) :
    flatKronecker (0 : Matrix (Fin r₁) (Fin c₁) ℝ) B = 0 := by ext; simp

private lemma zero_submatrix' {r c r' c' : ℕ} (e₁ : Fin r' → Fin r) (e₂ : Fin c' → Fin c) :
    (0 : Matrix (Fin r) (Fin c) ℝ).submatrix e₁ e₂ = 0 := rfl

private lemma submatrix_sum {ι : Type*} {r c r' c' : ℕ} (S : Finset ι)
    (A : ι → Matrix (Fin r) (Fin c) ℝ) (e₁ : Fin r' → Fin r) (e₂ : Fin c' → Fin c) :
    (∑ a ∈ S, A a).submatrix e₁ e₂ = ∑ a ∈ S, (A a).submatrix e₁ e₂ := by
  ext; simp [Matrix.sum_apply]

private lemma submatrix_smul {r c r' c' : ℕ} (a : ℝ) (A : Matrix (Fin r) (Fin c) ℝ)
    (e₁ : Fin r' → Fin r) (e₂ : Fin c' → Fin c) :
    (a • A).submatrix e₁ e₂ = a • A.submatrix e₁ e₂ := rfl

private lemma flatKronecker_sum_left {ι : Type*} {r₁ c₁ r₂ c₂ : ℕ} (S : Finset ι)
    (A : ι → Matrix (Fin r₁) (Fin c₁) ℝ) (B : Matrix (Fin r₂) (Fin c₂) ℝ) :
    flatKronecker (∑ a ∈ S, A a) B = ∑ a ∈ S, flatKronecker (A a) B := by
  ext; simp [Matrix.sum_apply, Finset.sum_mul]

private lemma flatKronecker_smul_left {r₁ c₁ r₂ c₂ : ℕ} (c : ℝ)
    (A : Matrix (Fin r₁) (Fin c₁) ℝ) (B : Matrix (Fin r₂) (Fin c₂) ℝ) :
    flatKronecker (c • A) B = c • flatKronecker A B := by ext; simp [mul_assoc]

private lemma colKroneckerPow_succ_apply {d n : ℕ} (X : Matrix (Fin d) (Fin 1) ℝ)
    (a : Fin (d ^ n)) (u : Fin d) :
    colKroneckerPow (n + 1) X (finCongr (pow_succ d n).symm (finProdFinEquiv (a, u))) 0 =
      colKroneckerPow n X a 0 * X u 0 := by
  rw [← colKroneckerPow_succ n X]
  change (flatKronecker (colKroneckerPow n X) X) (finProdFinEquiv (a, u))
      (finCongr (mul_one 1).symm 0) = _
  rw [← finProdFinEquiv_zero_right' (0 : Fin 1), flatKronecker_finProdFinEquiv]

private lemma colKroneckerPow_one_apply {d : ℕ} (X : Matrix (Fin d) (Fin 1) ℝ) (u : Fin (d ^ 1)) :
    colKroneckerPow 1 X u 0 = X (finCongr (pow_one d) u) 0 := by
  have hu : u = finCongr (Fin.prod_const 1 d)
      (Matrix.lexMultiIndexEquiv (fun _ : Fin 1 ↦ d) fun _ ↦ finCongr (pow_one d) u) := by
    ext; simp [Matrix.lexMultiIndexEquiv_val]
  conv_lhs => rw [hu]
  rw [colKroneckerPow_apply_lex, Fin.prod_univ_one]

private lemma colKroneckerPow_split {d p q m : ℕ} (X : Matrix (Fin d) (Fin 1) ℝ)
    (hm : p + q = m) (a : Fin (d ^ p)) (b : Fin (d ^ q))
    (idx : Fin (d ^ m)) (hidx : idx.val = a.val * d ^ q + b.val) :
    colKroneckerPow m X idx 0 = colKroneckerPow p X a 0 * colKroneckerPow q X b 0 := by
  induction q generalizing m with
  | zero =>
    obtain rfl : p = m := by omega
    have hb0 : b.val = 0 := by have := b.isLt; simp only [pow_zero] at this; omega
    have hia : idx = a := Fin.ext (by
      simp only [pow_zero, mul_one, hb0, add_zero] at hidx; exact hidx)
    have hb : b = finCongr (Fin.prod_const 0 d)
        (Matrix.lexMultiIndexEquiv (fun _ : Fin 0 ↦ d) Fin.elim0) := Fin.ext (by simp [hb0])
    rw [hia, hb, colKroneckerPow_apply_lex]; simp
  | succ q ih =>
    obtain rfl : (p + q) + 1 = m := by omega
    obtain ⟨⟨b₁, u⟩, hb⟩ := finProdFinEquiv.surjective (finCongr (pow_succ d q) b)
    have hb_val : b.val = b₁.val * d + u.val := by
      have hv := congrArg Fin.val hb
      simp only [finProdFinEquiv_apply_val, finCongr_apply, Fin.val_cast] at hv; linarith
    have hlt : a.val * d ^ q + b₁.val < d ^ (p + q) := by
      have hmul := Nat.mul_le_mul_right (d ^ q) (a.isLt : a.val + 1 ≤ d ^ p)
      have := b₁.isLt; rw [Nat.succ_eq_add_one, add_mul, one_mul, ← pow_add] at hmul; omega
    let idx₁ : Fin (d ^ (p + q)) := ⟨a.val * d ^ q + b₁.val, hlt⟩
    have hidx_eq : idx = finCongr (pow_succ d (p + q)).symm (finProdFinEquiv (idx₁, u)) := by
      ext; simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, idx₁,
        hidx, hb_val, pow_succ]; ring
    have hb_eq : b = finCongr (pow_succ d q).symm (finProdFinEquiv (b₁, u)) :=
      (finCongr (pow_succ d q)).injective (by simpa using hb.symm)
    rw [hidx_eq, colKroneckerPow_succ_apply, ih rfl b₁ idx₁ rfl, hb_eq,
      colKroneckerPow_succ_apply, mul_assoc]

private lemma commutationMatrix_mul_apply {m n c : ℕ}
    (M : Matrix (Fin (n * m)) (Fin c) ℝ) (a : Fin m) (b : Fin n) (j : Fin c) :
    (commutationMatrix m n * M) (finProdFinEquiv (a, b)) j = M (finProdFinEquiv (b, a)) j := by
  rw [commutationMatrix_def, Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, finProdFinEquiv.symm_apply_apply, Matrix.kroneckerComm_apply,
    Prod.swap_prod_mk, Prod.mk.injEq, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro _ _ ha'; simp [ha'.symm]
    · exact fun ha ↦ absurd (Finset.mem_univ a) ha
  · intro _ _ hb'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hb'.symm]
  · exact fun hb ↦ absurd (Finset.mem_univ b) hb

private lemma flatKronecker_one_comm_mul_colKroneckerPow {n_x cL cR a b n : ℕ}
    (hcL : cL = n_x ^ a) (hcR : cR = n_x ^ b) (hab : a + b = n)
    (hrow : cL * (n_x * cR) = n_x ^ (n + 1)) (hcol : cL * (cR * n_x) = n_x ^ (n + 1))
    (X : Matrix (Fin n_x) (Fin 1) ℝ) :
    (flatKronecker (1 : Matrix (Fin cL) (Fin cL) ℝ) (commutationMatrix n_x cR)).submatrix
        (finCongr hrow.symm) (finCongr hcol.symm) * colKroneckerPow (n + 1) X =
      colKroneckerPow (n + 1) X := by
  ext r z; rw [Subsingleton.elim z 0, Matrix.mul_apply, ← (finCongr hcol).sum_comp,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  obtain ⟨⟨r₁, r₂₃⟩, hr⟩ := finProdFinEquiv.surjective (finCongr hrow.symm r)
  obtain ⟨⟨u, r₂⟩, rfl⟩ := finProdFinEquiv.surjective r₂₃
  have hcast_col : ∀ p, finCongr hcol.symm (finCongr hcol p) = p := fun _ ↦ Fin.ext rfl
  have hstep : (∑ x : Fin cL, ∑ y : Fin (cR * n_x),
      (flatKronecker (1 : Matrix (Fin cL) (Fin cL) ℝ) (commutationMatrix n_x cR)).submatrix
        (finCongr hrow.symm) (finCongr hcol.symm) r (finCongr hcol (finProdFinEquiv (x, y))) *
        colKroneckerPow (n + 1) X (finCongr hcol (finProdFinEquiv (x, y))) 0) =
      colKroneckerPow (n + 1) X
        (finCongr hcol (finProdFinEquiv (r₁, finProdFinEquiv (r₂, u)))) 0 := by
    rw [Finset.sum_eq_single r₁]
    · simp_rw [Matrix.submatrix_apply, ← hr, hcast_col, flatKronecker_finProdFinEquiv,
        Matrix.one_apply_eq, one_mul]
      exact commutationMatrix_mul_apply (Matrix.of fun y (_ : Fin 1) ↦
        colKroneckerPow (n + 1) X (finCongr hcol (finProdFinEquiv (r₁, y))) 0) u r₂ 0
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [Matrix.submatrix_apply, ← hr, hcast_col, flatKronecker_finProdFinEquiv]; simp [hx.symm]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hstep]
  let r₁' : Fin (n_x ^ a) := finCongr hcL r₁
  let r₂' : Fin (n_x ^ b) := finCongr hcR r₂
  let u' : Fin (n_x ^ 1) := finCongr (pow_one n_x).symm u
  let q_t := finCongr hcol (finProdFinEquiv (r₁, finProdFinEquiv (r₂, u)))
  have h_ub : u.val * n_x ^ b + r₂'.val < n_x ^ (1 + b) := by
    rw [pow_add, pow_one]; have := u.isLt; have := r₂'.isLt; nlinarith
  have h_bu : r₂'.val * n_x ^ 1 + u.val < n_x ^ (b + 1) := by
    rw [pow_add, pow_one]; have := u.isLt; have := r₂'.isLt; nlinarith
  let m_ub : Fin (n_x ^ (1 + b)) := ⟨u.val * n_x ^ b + r₂'.val, h_ub⟩
  let m_bu : Fin (n_x ^ (b + 1)) := ⟨r₂'.val * n_x ^ 1 + u.val, h_bu⟩
  have hq_val : q_t.val = r₁'.val * n_x ^ (b + 1) + m_bu.val := by
    have hv : q_t.val = (u.val + n_x * r₂'.val) + (cR * n_x) * r₁'.val := by
      simp [q_t, r₁', r₂', finProdFinEquiv_apply_val]
    rw [hcR] at hv; simp only [m_bu, pow_add, pow_one, hv]; ring
  have hr_val : r.val = r₁'.val * n_x ^ (1 + b) + m_ub.val := by
    have hv : r.val = (r₂'.val + cR * u.val) + (n_x * cR) * r₁'.val := by
      have h0 := congrArg Fin.val hr
      simp only [finProdFinEquiv_apply_val, finCongr_apply, Fin.val_cast] at h0
      simp only [r₁', r₂', finCongr_apply, Fin.val_cast]; linarith
    rw [hcR] at hv; simp only [m_ub, pow_add, pow_one, hv]; ring
  rw [colKroneckerPow_split X (by omega : a + (b + 1) = n + 1) r₁' m_bu q_t hq_val,
    colKroneckerPow_split X rfl r₂' u' m_bu rfl,
    colKroneckerPow_split X (by omega : a + (1 + b) = n + 1) r₁' m_ub r hr_val,
    colKroneckerPow_split X rfl u' r₂' m_ub rfl]; ring

private lemma ofFn_bellFactorOrder {n k : ℕ} {j : Fin (n + 1 - k) → ℕ}
    (hj : j ∈ bellMultiIndices n k) : List.ofFn (bellFactorOrder j hj) = bellFactorList j := by
  have hlen : (bellFactorList j).length = k := by
    rw [length_bellFactorList, (mem_bellMultiIndices.mp hj).1]
  exact List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp [bellFactorOrder_def]

private lemma bellFactorOrder_bounds {n k : ℕ} {j : Fin (n + 1 - k) → ℕ}
    (hj : j ∈ bellMultiIndices n k) (s : Fin k) :
    1 ≤ bellFactorOrder j hj s ∧ bellFactorOrder j hj s ≤ n + 1 - k := by
  have hmem : bellFactorOrder j hj s ∈ bellFactorList j := by
    rw [← ofFn_bellFactorOrder hj]; exact List.mem_ofFn.mpr ⟨s, rfl⟩
  rw [bellFactorList_def, List.mem_flatten] at hmem
  obtain ⟨L, hL, hd⟩ := hmem; obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hL
  have := List.eq_of_mem_replicate hd; exact ⟨by omega, by have := l.isLt; omega⟩

private lemma count_bellFactorList' {M : ℕ} (j : Fin M → ℕ) (q : ℕ) :
    (bellFactorList j).count q = if hq : 1 ≤ q ∧ q - 1 < M then j ⟨q - 1, hq.2⟩ else 0 := by
  rw [bellFactorList_def, List.count_flatten, List.map_ofFn]
  simp only [Function.comp_def, List.count_replicate, List.sum_ofFn]
  by_cases hq : 1 ≤ q ∧ q - 1 < M
  · simp only [hq]; rw [Finset.sum_eq_single ⟨q - 1, hq.2⟩]
    · simp [Nat.sub_add_cancel hq.1]
    · intro l _ hl; simp [show l.val + 1 ≠ q from fun heq ↦ hl (Fin.ext (by simp; omega))]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · simp only [hq]; exact Finset.sum_eq_zero fun l _ ↦ by
      simp [show l.val + 1 ≠ q from fun _ ↦ hq ⟨by omega, by have := l.isLt; omega⟩]

private lemma card_filter_eq_count_ofFn {k : ℕ} (f : Fin k → ℕ) (q : ℕ) :
    (Finset.univ.filter (fun s : Fin k ↦ f s = q)).card = (List.ofFn f).count q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter, ih]
    simp only [List.ofFn_succ, List.count_cons, beq_iff_eq]; split_ifs <;> omega

private lemma count_ofFn_update_add {k : ℕ} (f : Fin k → ℕ) (s₀ : Fin k) (v q : ℕ) :
    (List.ofFn (Function.update f s₀ v)).count q + (if f s₀ = q then 1 else 0) =
      (List.ofFn f).count q + (if v = q then 1 else 0) := by
  rw [← card_filter_eq_count_ofFn, ← card_filter_eq_count_ofFn, Finset.card_filter,
    Finset.card_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ s₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
  have herase := Finset.sum_congr rfl fun s (hs : s ∈ Finset.univ.erase s₀) ↦
    (by simp [Finset.ne_of_mem_erase hs] :
      (if Function.update f s₀ v s = q then 1 else 0) = if f s = q then 1 else 0)
  rw [Function.update_self, herase]; omega

private lemma exists_perm_of_list_perm' {L₁ L₂ : List ℕ} (hp : L₁.Perm L₂) :
    ∃ σ : Equiv.Perm (Fin L₂.length), ∀ s : Fin L₂.length,
      L₁[(σ s).val]'(by rw [hp.length_eq]; exact (σ s).isLt) = L₂[s.val] := by
  induction hp with
  | nil => exact ⟨1, fun s ↦ Fin.elim0 s⟩
  | @cons x l₁ l₂ hp ih =>
    obtain ⟨σ, hσ⟩ := ih
    exact ⟨{ toFun := Fin.cases 0 fun s ↦ (σ s).succ
             invFun := Fin.cases 0 fun s ↦ (σ.symm s).succ
             left_inv := fun s ↦ Fin.cases rfl (fun _ ↦ by simp) s
             right_inv := fun s ↦ Fin.cases rfl (fun _ ↦ by simp) s },
      fun s ↦ Fin.cases rfl (fun t ↦ by simpa using hσ t) s⟩
  | swap x y l =>
    refine ⟨Equiv.swap 0 1, fun ⟨k, hn⟩ ↦ ?_⟩
    rcases k with _ | _ | n
    · rfl
    · rfl
    · simp [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp) : (⟨n + 2, hn⟩ : Fin _) ≠ 0)
        (Fin.ne_of_val_ne (by simp) : (⟨n + 2, hn⟩ : Fin _) ≠ 1)]
  | @trans l₁ l₂ l₃ hp₁ hp₂ ih₁ ih₂ =>
    obtain ⟨σ₁, hσ₁⟩ := ih₁; obtain ⟨σ₂, hσ₂⟩ := ih₂
    let e : Fin l₃.length ≃ Fin l₂.length := finCongr hp₂.length_eq.symm
    exact ⟨σ₂.trans ((e.trans σ₁).trans e.symm),
      fun s ↦ by simpa [e] using (hσ₁ (e (σ₂ s))).trans (hσ₂ s)⟩

private noncomputable def derivFactorProd {n_x n_y k N : ℕ}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) (f : Fin k → ℕ) (hf : (∏ s : Fin k, n_x ^ f s) = n_x ^ N) :
    Matrix (Fin (n_y ^ k)) (Fin (n_x ^ N)) ℝ :=
  (Matrix.iteratedLexKronecker fun s : Fin k ↦ derivMatrix (f s) g x).submatrix
    (finCongr (Fin.prod_const k n_y).symm) (finCongr hf.symm)

private lemma derivFactorProd_congr {n_x n_y k N : ℕ}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) {f₁ f₂ : Fin k → ℕ} (hfg : f₁ = f₂)
    (hf₁ : (∏ s : Fin k, n_x ^ f₁ s) = n_x ^ N) (hf₂ : (∏ s : Fin k, n_x ^ f₂ s) = n_x ^ N) :
    derivFactorProd g x f₁ hf₁ = derivFactorProd g x f₂ hf₂ := by subst hfg; rfl

private lemma mul_derivFactorProd_perm {r n_x n_y k N : ℕ}
    {M : Matrix (Fin r) (Fin (n_y ^ k)) ℝ}
    (hM : ∀ τ : Equiv.Perm (Fin k), M * uniformShuffleMatrix n_y k τ = M)
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) (f : Fin k → ℕ) (hsum : ∑ s : Fin k, f s = N)
    (hf : (∏ s : Fin k, n_x ^ f s) = n_x ^ N)
    (σ : Equiv.Perm (Fin k)) (hf_perm : (∏ s : Fin k, n_x ^ f (σ s)) = n_x ^ N)
    (X : Matrix (Fin n_x) (Fin 1) ℝ) :
    M * derivFactorProd g x f hf * colKroneckerPow N X =
      M * derivFactorProd g x (fun s ↦ f (σ s)) hf_perm * colKroneckerPow N X := by
  have hcomm := dangeli_kronecker_comm (fun _ : Fin k ↦ n_y) (fun s : Fin k ↦ n_x ^ f s)
    (fun s ↦ derivMatrix (f s) g x) σ.symm
  let R₀ := (shuffleMatrix (fun s ↦ n_x ^ f (σ.symm.symm s)) σ.symm.symm).submatrix
    (finCongr (Finset.prod_congr rfl fun s _ ↦
      (congrArg (fun t ↦ n_x ^ f t) (σ.symm.symm_apply_apply s)).symm)) id
  let R := (shuffleMatrix (fun s ↦ n_x ^ f (σ s)) σ).submatrix
    (finCongr (hf.symm.trans (Finset.prod_congr rfl fun s _ ↦
      congrArg (n_x ^ f ·) (σ.apply_symm_apply s).symm))) (finCongr hf_perm.symm)
  have hR : R = R₀.submatrix (finCongr hf.symm) (finCongr hf_perm.symm) := rfl
  have hperm_eq : derivFactorProd g x (fun s ↦ f (σ s)) hf_perm =
      uniformShuffleMatrix n_y k σ.symm * derivFactorProd g x f hf * R := by
    symm; rw [hR, uniformShuffleMatrix_def, derivFactorProd, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, hcomm, derivFactorProd]; rfl
  have hsum_p : ∑ s : Fin k, f (σ s) = N := by
    rw [Equiv.Perm.sum_comp σ Finset.univ f (by simp), hsum]
  have hX := shuffleMatrix_mul_colKroneckerPow X σ (fun s ↦ f (σ s)) hsum_p
  rw [hperm_eq]
  calc M * derivFactorProd g x f hf * colKroneckerPow N X
      = (M * uniformShuffleMatrix n_y k σ.symm) * derivFactorProd g x f hf *
          (R * colKroneckerPow N X) := by rw [hM σ.symm, hX]
    _ = M * (uniformShuffleMatrix n_y k σ.symm * derivFactorProd g x f hf * R) *
          colKroneckerPow N X := by simp only [Matrix.mul_assoc]

private lemma derivFactorProd_castSucc {n_x n_y m n₁ n₂ N : ℕ}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) (F : Fin (m + 1) → ℕ)
    (hF : (∏ s : Fin (m + 1), n_x ^ F s) = n_x ^ N)
    (f : Fin m → ℕ) (hf_eq : f = fun s ↦ F s.castSucc)
    (hf : (∏ s : Fin m, n_x ^ f s) = n_x ^ n₁)
    (hlast : F (Fin.last m) = n₂) (hN : N = n₁ + n₂) :
    derivFactorProd g x F hF =
      (flatKronecker (derivFactorProd g x f hf) (derivMatrix n₂ g x)).submatrix
        (finCongr (pow_succ n_y m))
        (finCongr ((congrArg (n_x ^ ·) hN).trans (pow_add n_x n₁ n₂))) := by
  subst hf_eq; subst hlast; subst hN
  have hcast : Matrix.iteratedLexKronecker (fun s : Fin (m + 1) ↦ derivMatrix (F s) g x) =
      (flatKronecker (Matrix.iteratedLexKronecker fun s : Fin m ↦ derivMatrix (F s.castSucc) g x)
        (derivMatrix (F (Fin.last m)) g x)).submatrix
        (finCongr (Fin.prod_univ_castSucc fun _ : Fin (m + 1) ↦ n_y))
        (finCongr (Fin.prod_univ_castSucc fun s : Fin (m + 1) ↦ n_x ^ F s)) := by
    ext p q
    obtain ⟨u, rfl⟩ := (Matrix.lexMultiIndexEquiv fun _ : Fin (m + 1) ↦ n_y).surjective p
    obtain ⟨v, rfl⟩ := (Matrix.lexMultiIndexEquiv fun s : Fin (m + 1) ↦ n_x ^ F s).surjective q
    rw [Matrix.iteratedLexKronecker_apply_lex, Fin.prod_univ_castSucc, Matrix.submatrix_apply,
      Matrix.lexMultiIndexEquiv_castSucc, Matrix.lexMultiIndexEquiv_castSucc]
    have hp : finCongr (Fin.prod_univ_castSucc fun _ : Fin (m + 1) ↦ n_y)
        (finCongr (Fin.prod_univ_castSucc fun _ : Fin (m + 1) ↦ n_y).symm
          (finProdFinEquiv (Matrix.lexMultiIndexEquiv _ fun s ↦ u s.castSucc, u (Fin.last m)))) =
        finProdFinEquiv (Matrix.lexMultiIndexEquiv _ fun s ↦ u s.castSucc, u (Fin.last m)) :=
      Fin.ext rfl
    have hq : finCongr (Fin.prod_univ_castSucc fun s : Fin (m + 1) ↦ n_x ^ F s)
        (finCongr (Fin.prod_univ_castSucc fun s : Fin (m + 1) ↦ n_x ^ F s).symm
          (finProdFinEquiv (Matrix.lexMultiIndexEquiv _ fun s ↦ v s.castSucc, v (Fin.last m)))) =
        finProdFinEquiv (Matrix.lexMultiIndexEquiv _ fun s ↦ v s.castSucc, v (Fin.last m)) :=
      Fin.ext rfl
    rw [hp, hq, flatKronecker_finProdFinEquiv, Matrix.iteratedLexKronecker_apply_lex]
  rw [derivFactorProd, hcast]; ext p q; simp only [Matrix.submatrix_apply, derivFactorProd]
  obtain ⟨⟨r₁, r₂⟩, hr⟩ := finProdFinEquiv.surjective (finCongr (pow_succ n_y m) p)
  obtain ⟨⟨c₁, c₂⟩, hc⟩ := finProdFinEquiv.surjective
    (finCongr (pow_add n_x n₁ (F (Fin.last m))) q)
  have hp : finCongr (Fin.prod_univ_castSucc fun _ : Fin (m + 1) ↦ n_y)
      (finCongr (Fin.prod_const (m + 1) n_y).symm p) =
      finProdFinEquiv (finCongr (Fin.prod_const m n_y).symm r₁, r₂) := by
    ext; have hv : p.val = r₂.val + n_y * r₁.val := by
      simpa [finProdFinEquiv_apply_val] using (congrArg Fin.val hr).symm
    simp [finProdFinEquiv_apply_val, hv]
  have hq : finCongr (Fin.prod_univ_castSucc fun s : Fin (m + 1) ↦ n_x ^ F s)
      (finCongr hF.symm q) = finProdFinEquiv (finCongr hf.symm c₁, c₂) := by
    ext; have hv : q.val = c₂.val + n_x ^ F (Fin.last m) * c₁.val := by
      simpa [finProdFinEquiv_apply_val] using (congrArg Fin.val hc).symm
    simp [finProdFinEquiv_apply_val, hv]
  rw [← hr, ← hc, hp, hq, flatKronecker_finProdFinEquiv, flatKronecker_finProdFinEquiv,
    Matrix.submatrix_apply]

private lemma sum_fin_eq_of_le' {α : Type*} [AddCommMonoid α] {M' M : ℕ} (hM : M' ≤ M)
    (f : ℕ → α) (hf : ∀ m, M' ≤ m → m < M → f m = 0) :
    (∑ r : Fin M', f r.val) = ∑ s : Fin M, f s.val := by
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  exact Finset.sum_subset (Finset.range_mono hM) fun m hm hnot ↦
    hf m (Nat.le_of_not_lt (Finset.mem_range.not.mp hnot)) (Finset.mem_range.mp hm)

private lemma prod_fin_eq_of_le' {α : Type*} [CommMonoid α] {M' M : ℕ} (hM : M' ≤ M)
    (f : ℕ → α) (hf : ∀ m, M' ≤ m → m < M → f m = 1) :
    (∏ r : Fin M', f r.val) = ∏ s : Fin M, f s.val := by
  rw [Fin.prod_univ_eq_prod_range, Fin.prod_univ_eq_prod_range]
  exact Finset.prod_subset (Finset.range_mono hM) fun m hm hnot ↦
    hf m (Nat.le_of_not_lt (Finset.mem_range.not.mp hnot)) (Finset.mem_range.mp hm)

private def mvSlotDec {n k : ℕ} (l : Fin (n + 1 - k)) (j : Fin (n + 1 - k) → ℕ) :
    Fin (n - (l.val + 1) + 1 - (k - 1)) → ℕ :=
  fun r ↦ j ⟨r.val, by omega⟩ - if r.val = l.val then 1 else 0

private def mvSlotInc {n k : ℕ} (l : Fin (n + 1 - k))
    (j' : Fin (n - (l.val + 1) + 1 - (k - 1)) → ℕ) : Fin (n + 1 - k) → ℕ :=
  fun s ↦ (if hs : s.val < n - (l.val + 1) + 1 - (k - 1) then j' ⟨s.val, hs⟩ else 0) +
    if s.val = l.val then 1 else 0

private lemma mvSlotDec_sums_and_vanish {n k : ℕ} (hk : 1 ≤ k)
    (l : Fin (n + 1 - k)) {j : Fin (n + 1 - k) → ℕ} (hj : j ∈ bellMultiIndices n k)
    (hjl : 1 ≤ j l) :
    (∑ r : Fin (n + 1 - k), (j r - if r = l then 1 else 0) = k - 1) ∧
      (∑ r : Fin (n + 1 - k), (r.val + 1) * (j r - if r = l then 1 else 0) = n - (l.val + 1)) ∧
      ∀ s : Fin (n + 1 - k), n - (l.val + 1) + 1 - (k - 1) ≤ s.val →
        j s - (if s = l then 1 else 0) = 0 := by
  rcases mem_bellMultiIndices.mp hj with ⟨hsum_k, hsum_n⟩
  have hl_lt := l.isLt
  set d : Fin (n + 1 - k) → ℕ := fun r ↦ j r - if r = l then 1 else 0
  have hjd : ∀ r, j r = d r + if r = l then 1 else 0 := fun r ↦ by
    dsimp [d]; split_ifs with hrl <;> subst_vars <;> omega
  have hd_k : ∑ r, d r = k - 1 := by
    have h1 : ∑ r, j r = (∑ r, d r) + 1 := by simp_rw [hjd]; rw [Finset.sum_add_distrib]; simp
    rw [hsum_k] at h1; omega
  have hd_n : ∑ r, (r.val + 1) * d r = n - (l.val + 1) := by
    have hp : ∀ r, (r.val + 1) * j r = (r.val + 1) * d r + if r = l then l.val + 1 else 0 :=
      fun r ↦ by rw [hjd r]; split_ifs with hrl <;> subst_vars <;> ring
    have h2 : ∑ r, (r.val + 1) * j r = (∑ r, (r.val + 1) * d r) + (l.val + 1) := by
      simp_rw [hp]; rw [Finset.sum_add_distrib]; simp
    rw [hsum_n] at h2; omega
  refine ⟨hd_k, hd_n, fun s hs ↦ ?_⟩
  change d s = 0; by_contra hds
  have hsplit : ∑ r, (r.val + 1) * d r = (∑ r, d r) + ∑ r, r.val * d r := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs_le := Finset.single_le_sum (f := fun r : Fin (n + 1 - k) ↦ r.val * d r)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
  have hs_mul := Nat.le_mul_of_pos_right s.val (Nat.pos_of_ne_zero hds)
  omega

private lemma mvSlotDec_mem {n k : ℕ} (hk : 1 ≤ k)
    (l : Fin (n + 1 - k)) {j : Fin (n + 1 - k) → ℕ} (hj : j ∈ bellMultiIndices n k)
    (hjl : 1 ≤ j l) : mvSlotDec l j ∈ bellMultiIndices (n - (l.val + 1)) (k - 1) := by
  obtain ⟨hd_k, hd_n, hvan⟩ := mvSlotDec_sums_and_vanish hk l hj hjl
  have hl_lt := l.isLt
  have hM : n - (l.val + 1) + 1 - (k - 1) ≤ n + 1 - k := by omega
  set d : ℕ → ℕ := fun m ↦
    if hm : m < n + 1 - k then j ⟨m, hm⟩ - if (⟨m, hm⟩ : Fin (n + 1 - k)) = l then 1 else 0 else 0
  have hd0 : ∀ m, n - (l.val + 1) + 1 - (k - 1) ≤ m → m < n + 1 - k → d m = 0 := fun m h1 h2 ↦ by
    simp only [d, h2, ↓reduceDIte]; exact hvan ⟨m, h2⟩ h1
  have hdec : ∀ r : Fin (n - (l.val + 1) + 1 - (k - 1)), mvSlotDec l j r = d r.val := fun r ↦ by
    simp only [mvSlotDec, d, Nat.lt_of_lt_of_le r.isLt hM, ↓reduceDIte, Fin.ext_iff]
  have hdfin : ∀ s : Fin (n + 1 - k), d s.val = j s - if s = l then 1 else 0 := fun s ↦ by
    simp only [d, s.isLt, ↓reduceDIte, Fin.eta]
  rw [mem_bellMultiIndices]; refine ⟨?_, ?_⟩
  · simp_rw [hdec]; rw [sum_fin_eq_of_le' hM d hd0]; simpa only [hdfin] using hd_k
  · simp_rw [hdec]
    rw [sum_fin_eq_of_le' hM (fun m ↦ (m + 1) * d m)
      (fun m h1 h2 ↦ by rw [hd0 m h1 h2, mul_zero])]
    simpa only [hdfin] using hd_n

private lemma mvSlotInc_mem {n k : ℕ} (hk : 1 ≤ k)
    (l : Fin (n + 1 - k)) {j' : Fin (n - (l.val + 1) + 1 - (k - 1)) → ℕ}
    (hj' : j' ∈ bellMultiIndices (n - (l.val + 1)) (k - 1)) :
    mvSlotInc l j' ∈ bellMultiIndices n k ∧ 1 ≤ mvSlotInc l j' l := by
  rcases mem_bellMultiIndices.mp hj' with ⟨hsum_k, hsum_n⟩
  have hl_lt := l.isLt
  have hM : n - (l.val + 1) + 1 - (k - 1) ≤ n + 1 - k := by omega
  set e : ℕ → ℕ := fun m ↦ if hm : m < n - (l.val + 1) + 1 - (k - 1) then j' ⟨m, hm⟩ else 0
  have he0 : ∀ m, n - (l.val + 1) + 1 - (k - 1) ≤ m → m < n + 1 - k → e m = 0 := fun m h1 _ ↦ by
    simp [e, Nat.not_lt.mpr h1]
  have he_k : ∑ s : Fin (n + 1 - k), e s.val = k - 1 := by
    rw [← sum_fin_eq_of_le' hM e he0]; simpa [e] using hsum_k
  have he_n : ∑ s : Fin (n + 1 - k), (s.val + 1) * e s.val = n - (l.val + 1) := by
    rw [← sum_fin_eq_of_le' hM (fun m ↦ (m + 1) * e m)
      (fun m h1 h2 ↦ by rw [he0 m h1 h2, mul_zero])]; simpa [e] using hsum_n
  have hinc : ∀ s : Fin (n + 1 - k), mvSlotInc l j' s = e s.val + if s = l then 1 else 0 :=
    fun s ↦ by simp [mvSlotInc, e, Fin.ext_iff]
  refine ⟨mem_bellMultiIndices.mpr ⟨?_, ?_⟩, by simp [mvSlotInc]⟩
  · have h1 : ∑ s, mvSlotInc l j' s = (∑ s : Fin (n + 1 - k), e s.val) + 1 := by
      simp_rw [hinc]; rw [Finset.sum_add_distrib]; simp
    rw [h1, he_k]; omega
  · have hp : ∀ s : Fin (n + 1 - k),
        (s.val + 1) * mvSlotInc l j' s = (s.val + 1) * e s.val + if s = l then l.val + 1 else 0 :=
      fun s ↦ by rw [hinc s]; split_ifs with hsl <;> subst_vars <;> ring
    have h2 : ∑ s, (s.val + 1) * mvSlotInc l j' s =
        (∑ s : Fin (n + 1 - k), (s.val + 1) * e s.val) + (l.val + 1) := by
      simp_rw [hp]; rw [Finset.sum_add_distrib]; simp
    rw [h2, he_n]; omega

private lemma mvSlotInc_mvSlotDec {n k : ℕ} (hk : 1 ≤ k)
    (l : Fin (n + 1 - k)) {j : Fin (n + 1 - k) → ℕ} (hj : j ∈ bellMultiIndices n k)
    (hjl : 1 ≤ j l) : mvSlotInc l (mvSlotDec l j) = j := by
  ext s; by_cases hs : s.val < n - (l.val + 1) + 1 - (k - 1)
  · simp only [mvSlotInc, hs, ↓reduceDIte, mvSlotDec, Fin.eta]
    split_ifs with hsl
    · obtain rfl : s = l := Fin.ext hsl; omega
    · omega
  · have hvan := (mvSlotDec_sums_and_vanish hk l hj hjl).2.2 s (Nat.le_of_not_lt hs)
    simp only [mvSlotInc, hs, ↓reduceDIte, zero_add]
    split_ifs with hsl
    · obtain rfl : s = l := Fin.ext hsl; simp at hvan; omega
    · simpa [show s ≠ l from fun h ↦ hsl (congrArg Fin.val h)] using hvan.symm

private lemma mvSlotDec_mvSlotInc {n k : ℕ} (l : Fin (n + 1 - k))
    (j' : Fin (n - (l.val + 1) + 1 - (k - 1)) → ℕ) : mvSlotDec l (mvSlotInc l j') = j' := by
  ext r; simp [mvSlotDec, mvSlotInc, r.isLt]

private lemma bellAlphaCoeff_mul_slot {n k : ℕ} (hk : 1 ≤ k)
    (l : Fin (n + 1 - k)) {j : Fin (n + 1 - k) → ℕ} (hj : j ∈ bellMultiIndices n k)
    (hjl : 1 ≤ j l) :
    bellAlphaCoeff n j * (j l : ℝ) =
      (Nat.choose n (l.val + 1) : ℝ) * bellAlphaCoeff (n - (l.val + 1)) (mvSlotDec l j) := by
  have hl_lt := l.isLt
  have hi_le : l.val + 1 ≤ n := by omega
  have hM : n - (l.val + 1) + 1 - (k - 1) ≤ n + 1 - k := by omega
  set j' := mvSlotDec l j
  set e : ℕ → ℕ := fun m ↦ if hm : m < n - (l.val + 1) + 1 - (k - 1) then j' ⟨m, hm⟩ else 0
  have hj_val : ∀ s : Fin (n + 1 - k), j s = e s.val + if s = l then 1 else 0 := fun s ↦ by
    rw [← mvSlotInc_mvSlotDec hk l hj hjl]; simp [mvSlotInc, e, j', Fin.ext_iff]
  have he0 : ∀ m, n - (l.val + 1) + 1 - (k - 1) ≤ m → m < n + 1 - k → e m = 0 := fun m h1 _ ↦ by
    simp [e, Nat.not_lt.mpr h1]
  set facTerm : ℕ → ℕ → ℝ := fun m c ↦ (c.factorial : ℝ) * (((m + 1).factorial : ℝ) ^ c)
  have hfac_pos : ∀ m c, 0 < facTerm m c := fun m c ↦
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos c))
      (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))) c)
  have hprod_j' : (∏ r : Fin (n - (l.val + 1) + 1 - (k - 1)), facTerm r.val (j' r)) =
      ∏ s : Fin (n + 1 - k), facTerm s.val (e s.val) := by
    rw [← prod_fin_eq_of_le' hM (fun m ↦ facTerm m (e m))
      (fun m h1 h2 ↦ by simp [facTerm, he0 m h1 h2])]
    exact Finset.prod_congr rfl fun r _ ↦ by simp [e, r.isLt]
  have hprod_j : (∏ s : Fin (n + 1 - k), facTerm s.val (j s)) =
      (j l : ℝ) * ((l.val + 1).factorial : ℝ) *
        ∏ r : Fin (n - (l.val + 1) + 1 - (k - 1)), facTerm r.val (j' r) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun s : Fin (n + 1 - k) ↦ facTerm s.val (j s))
      (Finset.mem_univ l)]
    have herase : (∏ s ∈ Finset.univ.erase l, facTerm s.val (j s)) =
        ∏ s ∈ Finset.univ.erase l, facTerm s.val (e s.val) :=
      Finset.prod_congr rfl fun s hs ↦ by simp [hj_val s, Finset.ne_of_mem_erase hs]
    have hhead : facTerm l.val (j l) =
        (j l : ℝ) * ((l.val + 1).factorial : ℝ) * facTerm l.val (e l.val) := by
      have hjl_eq : j l = e l.val + 1 := by simp [hj_val l]
      dsimp [facTerm]; conv_lhs => rw [hjl_eq, Nat.factorial_succ, pow_succ]
      rw [← hjl_eq]; push_cast; ring
    rw [herase, hhead, mul_assoc,
      Finset.mul_prod_erase Finset.univ (fun s : Fin (n + 1 - k) ↦ facTerm s.val (e s.val))
        (Finset.mem_univ l), ← hprod_j']
  have hchoose : (n.factorial : ℝ) = (Nat.choose n (l.val + 1) : ℝ) *
      ((l.val + 1).factorial : ℝ) * ((n - (l.val + 1)).factorial : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi_le).symm
  have hjl_ne : (j l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hjl)
  have hifac_ne : ((l.val + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP_ne : (∏ r : Fin (n - (l.val + 1) + 1 - (k - 1)), facTerm r.val (j' r)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun r _ ↦ hfac_pos r.val (j' r))
  rw [bellAlphaCoeff_def, bellAlphaCoeff_def]
  change ((n.factorial : ℝ) / ∏ s : Fin (n + 1 - k), facTerm s.val (j s)) * (j l : ℝ) =
    (Nat.choose n (l.val + 1) : ℝ) * (((n - (l.val + 1)).factorial : ℝ) /
      ∏ r : Fin (n - (l.val + 1) + 1 - (k - 1)), facTerm r.val (j' r))
  rw [hprod_j, hchoose]; field_simp

private lemma differentiableAt_mvPartialBellBase_apply {n_x n_y n k : ℕ} (hkn : k ≤ n)
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)}
    {x : EuclideanSpace ℝ (Fin n_x)} (hg : ContDiffAt ℝ (n - k + 2 : ℕ) g x)
    {j : Fin (n + 1 - k) → ℕ} (hj : j ∈ bellMultiIndices n k)
    (p : Fin (n_y ^ k)) (q : Fin (n_x ^ n)) :
    DifferentiableAt ℝ (fun z ↦ mvPartialBellBase g z n k j hj p q) x := by
  obtain ⟨u, hu⟩ := (Matrix.lexMultiIndexEquiv fun _ : Fin k ↦ n_y).surjective
    (finCongr (Fin.prod_const k n_y).symm p)
  obtain ⟨v, hv⟩ := (Matrix.lexMultiIndexEquiv fun s : Fin k ↦
    n_x ^ bellFactorOrder j hj s).surjective (finCongr (prod_pow_bellFactorOrder n_x j hj).symm q)
  rw [show (fun z ↦ mvPartialBellBase g z n k j hj p q) =
      fun z ↦ ∏ s : Fin k, derivMatrix (bellFactorOrder j hj s) g z (u s) (v s) from
    funext fun z ↦ by
      rw [mvPartialBellBase_def, Matrix.submatrix_apply, ← hu, ← hv,
        Matrix.iteratedLexKronecker_apply_lex]]
  have hprod : ∀ S : Finset (Fin k),
      DifferentiableAt ℝ
        (fun z ↦ ∏ s ∈ S, derivMatrix (bellFactorOrder j hj s) g z (u s) (v s)) x := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert s S hs ih =>
      simp_rw [Finset.prod_insert hs]
      have hb := (bellFactorOrder_bounds hj s).2
      exact (differentiableAt_derivMatrix_apply (by omega) hg (u s) (v s)).fun_mul ih
  exact hprod Finset.univ

private lemma differentiableAt_mvPartialBellPoly_apply {n_x n_y n k : ℕ} (hkn : k ≤ n)
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)}
    {x : EuclideanSpace ℝ (Fin n_x)} (hg : ContDiffAt ℝ (n - k + 2 : ℕ) g x)
    (p : Fin (n_y ^ k)) (q : Fin (n_x ^ n)) :
    DifferentiableAt ℝ (fun z ↦ mvPartialBellPoly g z n k p q) x := by
  rw [show (fun z ↦ mvPartialBellPoly g z n k p q) = fun z ↦ ∑ j ∈ (bellMultiIndices n k).attach,
      bellAlphaCoeff n j.1 * mvPartialBellBase g z n k j.1 j.2 p q from
    funext fun z ↦ by simp [mvPartialBellPoly_def, Matrix.sum_apply]]
  exact DifferentiableAt.fun_sum fun j _ ↦
    (differentiableAt_mvPartialBellBase_apply hkn hg j.2 p q).const_mul (bellAlphaCoeff n j.1)

private lemma count_bellFactorList_mvSlotDec {n k : ℕ} (hk : 1 ≤ k)
    (l : Fin (n + 1 - k)) {j : Fin (n + 1 - k) → ℕ} (hj : j ∈ bellMultiIndices n k)
    (hjl : 1 ≤ j l) (q : ℕ) :
    (bellFactorList (mvSlotDec l j)).count q + (if l.val + 1 = q then 1 else 0) =
      (bellFactorList j).count q := by
  rw [count_bellFactorList', count_bellFactorList']
  have hl_lt := l.isLt
  by_cases h2 : 1 ≤ q ∧ q - 1 < n + 1 - k
  · rcases h2 with ⟨hq1, hq2⟩
    simp only [hq1, hq2, and_self, ↓reduceDIte]
    by_cases hq1' : q - 1 < n - (l.val + 1) + 1 - (k - 1)
    · simp only [hq1', and_self, ↓reduceDIte, mvSlotDec]
      change (j ⟨q - 1, hq2⟩ - if q - 1 = l.val then 1 else 0) +
        (if l.val + 1 = q then 1 else 0) = j ⟨q - 1, hq2⟩
      by_cases hql : l.val + 1 = q
      · have heq : (⟨q - 1, hq2⟩ : Fin (n + 1 - k)) = l := Fin.ext (by dsimp; omega)
        have hql' : q - 1 = l.val := by omega
        rw [heq]; simp only [hql, hql', ↓reduceIte]; omega
      · have hql' : q - 1 ≠ l.val := by omega
        simp only [hql, hql', ↓reduceIte, tsub_zero, add_zero]
    · simp only [hq1', and_false, ↓reduceDIte, zero_add]
      have hvan :=
        (mvSlotDec_sums_and_vanish hk l hj hjl).2.2 ⟨q - 1, hq2⟩ (Nat.le_of_not_lt hq1')
      by_cases hql : l.val + 1 = q
      · have heq : (⟨q - 1, hq2⟩ : Fin (n + 1 - k)) = l := Fin.ext (by dsimp; omega)
        rw [heq] at hvan ⊢; simp only [hql, ↓reduceIte] at hvan ⊢; omega
      · have hne : (⟨q - 1, hq2⟩ : Fin (n + 1 - k)) ≠ l := fun h ↦
          hql (by have := congrArg Fin.val h; dsimp at this; omega)
        simp only [hql, hne, ↓reduceIte, tsub_zero] at hvan ⊢; exact hvan.symm
  · have h1 : ¬ (1 ≤ q ∧ q - 1 < n - (l.val + 1) + 1 - (k - 1)) :=
      fun ⟨ha, hb⟩ ↦ h2 ⟨ha, by omega⟩
    have hql : l.val + 1 ≠ q := fun heq ↦ h2 ⟨by omega, by omega⟩
    simp only [h1, h2, hql, ↓reduceDIte, ↓reduceIte, add_zero]

private lemma submatrix_mul_right_cast {r₀ r₁ c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℕ}
    (A : Matrix (Fin r₀) (Fin c₀) ℝ) (B : Matrix (Fin c₂) (Fin c₃) ℝ)
    (er : Fin r₁ → Fin r₀) (h₀ : c₁ = c₀) (h₁ : c₂ = c₁) (h₂ : c₄ = c₃)
    (h₃ : c₅ = c₄) (h₄ : c₆ = c₅) (hA : c₇ = c₀) (hB₁ : c₇ = c₂) (hB₂ : c₆ = c₃) :
    ((((A.submatrix id (finCongr h₀)).submatrix id (finCongr h₁) * B).submatrix id
        (finCongr h₂)).submatrix er (finCongr h₃)).submatrix id (finCongr h₄) =
      A.submatrix er (finCongr hA) * B.submatrix (finCongr hB₁) (finCongr hB₂) := by
  ext p q; simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
  rw [← (finCongr hB₁.symm).sum_comp]
  exact Finset.sum_congr rfl fun _ _ ↦ by congr 2

private lemma mul_matrixDeriv_mvPartialBellBase_mul {r n_x n_y n m : ℕ}
    (hmn : m + 1 ≤ n) {M : Matrix (Fin r) (Fin (n_y ^ (m + 1))) ℝ}
    (hM : ∀ τ : Equiv.Perm (Fin (m + 1)), M * uniformShuffleMatrix n_y (m + 1) τ = M)
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)}
    {x : EuclideanSpace ℝ (Fin n_x)} (hg : ContDiffAt ℝ (n - (m + 1) + 2 : ℕ) g x)
    {j : Fin (n + 1 - (m + 1)) → ℕ} (hj : j ∈ bellMultiIndices n (m + 1))
    (X : Matrix (Fin n_x) (Fin 1) ℝ) :
    M * (matrixDeriv (fun z ↦ mvPartialBellBase g z n (m + 1) j hj) x).submatrix
        id (finCongr (pow_succ n_x n)) * colKroneckerPow (n + 1) X =
      ∑ l : Fin (n + 1 - (m + 1)),
        if hjl : 1 ≤ j l then
          (j l : ℝ) •
            (M * (flatKronecker
                (mvPartialBellBase g x (n - (l.val + 1)) m (mvSlotDec l j)
                  (mvSlotDec_mem (Nat.succ_pos m) l hj hjl))
                (derivMatrix (l.val + 2) g x)).submatrix (finCongr (pow_succ n_y m))
                (finCongr (by rw [← pow_add, show n - (l.val + 1) + (l.val + 2) = n + 1 by
                  have := l.isLt; omega])) * colKroneckerPow (n + 1) X)
        else 0 := by
  let d : Fin (m + 1) → ℕ := bellFactorOrder j hj
  let c : Fin (m + 1) → ℕ := fun s ↦ n_x ^ d s
  have hd_sum : ∑ s : Fin (m + 1), d s = n := sum_bellFactorOrder j hj
  have hd_bds : ∀ s : Fin (m + 1), 1 ≤ d s ∧ d s ≤ n + 1 - (m + 1) :=
    fun s ↦ bellFactorOrder_bounds hj s
  have hA : ∀ (s : Fin (m + 1)) (row : Fin n_y) (col : Fin (c s)),
      DifferentiableAt ℝ (fun z ↦ derivMatrix (d s) g z row col) x := fun s row col ↦ by
    have hb := (hd_bds s).2; exact differentiableAt_derivMatrix_apply (by omega) hg row col
  have hupd_sum : ∀ s₀ : Fin (m + 1), ∑ s, Function.update d s₀ (d s₀ + 1) s = n + 1 :=
    fun s₀ ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀), Function.update_self,
        Finset.sum_congr rfl fun s hs ↦ Function.update_of_ne (Finset.ne_of_mem_erase hs) _ d,
        add_right_comm]
      exact congrArg (· + 1)
        ((Finset.add_sum_erase Finset.univ d (Finset.mem_univ s₀)).trans hd_sum)
  have hupd_prod : ∀ s₀ : Fin (m + 1),
      (∏ s, n_x ^ Function.update d s₀ (d s₀ + 1) s) = n_x ^ (n + 1) := fun s₀ ↦ by
    rw [Finset.prod_pow_eq_pow_sum, hupd_sum s₀]
  have hstep1 : M * (matrixDeriv (fun z ↦ mvPartialBellBase g z n (m + 1) j hj) x).submatrix
      id (finCongr (pow_succ n_x n)) * colKroneckerPow (n + 1) X =
      ∑ s₀ : Fin (m + 1), M * derivFactorProd g x (Function.update d s₀ (d s₀ + 1))
        (hupd_prod s₀) * colKroneckerPow (n + 1) X := by
    simp_rw [mvPartialBellBase_def]
    rw [matrixDeriv_submatrix_finCongr
        (fun z ↦ Matrix.iteratedLexKronecker fun s : Fin (m + 1) ↦ derivMatrix (d s) g z)
        (finCongr (Fin.prod_const (m + 1) n_y).symm) (prod_pow_bellFactorOrder n_x j hj).symm x,
      matrixDeriv_iteratedLexKronecker hA, submatrix_sum, submatrix_sum, Matrix.mul_sum,
      Matrix.sum_mul]
    refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
    let a := ∑ s ∈ Finset.univ.filter (· ≤ s₀), d s
    let b := ∑ s ∈ Finset.univ.filter (s₀ < ·), d s
    have hab : a + b = n := by
      dsimp [a, b]; rw [← show Finset.univ.filter (fun s : Fin (m + 1) ↦ ¬ s ≤ s₀) =
          Finset.univ.filter (s₀ < ·) by ext; simp,
        Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ s₀) d, hd_sum]
    have hcL : (∏ s ∈ Finset.univ.filter (· ≤ s₀), c s) = n_x ^ a :=
      Finset.prod_pow_eq_pow_sum _ _ _
    have hcR : Matrix.lexStride c s₀ = n_x ^ b := by
      rw [Matrix.lexStride_def]; exact Finset.prod_pow_eq_pow_sum _ _ _
    have hrow_c : (∏ s ∈ Finset.univ.filter (· ≤ s₀), c s) *
        (n_x * Matrix.lexStride c s₀) = n_x ^ (n + 1) := by
      rw [hcL, hcR, ← hab]; simp only [pow_add, pow_one]; ring
    have hcol_c : (∏ s ∈ Finset.univ.filter (· ≤ s₀), c s) *
        (Matrix.lexStride c s₀ * n_x) = n_x ^ (n + 1) := by
      rw [hcL, hcR, ← hab, add_assoc, pow_add, pow_add, pow_one]
    have hK := flatKronecker_one_comm_mul_colKroneckerPow hcL hcR hab hrow_c hcol_c X
    rw [lexKroneckerDerivFactor_derivMatrix, submatrix_mul_right_cast _ _ _ _ _ _ _ _
      (hupd_prod s₀).symm hrow_c.symm hcol_c.symm]
    change M * (derivFactorProd g x (Function.update d s₀ (d s₀ + 1)) (hupd_prod s₀) * _) *
      colKroneckerPow (n + 1) X = _
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hK, ← Matrix.mul_assoc]
  rw [hstep1]
  let slotOf : Fin (m + 1) → Fin (n + 1 - (m + 1)) := fun s₀ ↦
    ⟨d s₀ - 1, by have hb := hd_bds s₀; omega⟩
  have hcard : ∀ l, (Finset.univ.filter (fun s₀ : Fin (m + 1) ↦ slotOf s₀ = l)).card = j l :=
    fun l ↦ by
      have hfilt : Finset.univ.filter (fun s₀ : Fin (m + 1) ↦ slotOf s₀ = l) =
          Finset.univ.filter (fun s₀ : Fin (m + 1) ↦ d s₀ = l.val + 1) := by
        ext s₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and, slotOf, Fin.ext_iff]
        have := (hd_bds s₀).1; omega
      rw [hfilt, card_filter_eq_count_ofFn, ofFn_bellFactorOrder hj, count_bellFactorList']
      split_ifs with hl_c
      · simp
      · exfalso; exact hl_c ⟨Nat.succ_pos _, by have := l.isLt; omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
    (g := slotOf) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hjl : 1 ≤ j l
  · simp only [hjl, ↓reduceDIte]
    let j' := mvSlotDec l j
    have hj' : j' ∈ bellMultiIndices (n - (l.val + 1)) m :=
      mvSlotDec_mem (Nat.succ_pos m) l hj hjl
    have hterm_eq : ∀ s₀ ∈ Finset.univ.filter (fun s₀ : Fin (m + 1) ↦ slotOf s₀ = l),
        M * derivFactorProd g x (Function.update d s₀ (d s₀ + 1)) (hupd_prod s₀) *
          colKroneckerPow (n + 1) X =
        M * (flatKronecker (mvPartialBellBase g x (n - (l.val + 1)) m j' hj')
            (derivMatrix (l.val + 2) g x)).submatrix (finCongr (pow_succ n_y m))
            (finCongr (by rw [← pow_add, show n - (l.val + 1) + (l.val + 2) = n + 1 by
              have := l.isLt; omega])) * colKroneckerPow (n + 1) X := by
      intro s₀ hs₀
      have hds₀ : d s₀ = l.val + 1 := by
        have hsl := congrArg Fin.val (Finset.mem_filter.mp hs₀).2
        have hb := (hd_bds s₀).1; dsimp [slotOf] at hsl; omega
      let F_rhs : Fin (m + 1) → ℕ := Fin.lastCases (l.val + 2) (bellFactorOrder j' hj')
      have hperm : (List.ofFn (Function.update d s₀ (d s₀ + 1))).Perm (List.ofFn F_rhs) := by
        rw [List.perm_iff_count]; intro q
        apply Nat.add_right_cancel (m := if d s₀ = q then 1 else 0)
        rw [count_ofFn_update_add, ofFn_bellFactorOrder hj, hds₀,
          ← card_filter_eq_count_ofFn F_rhs, Finset.card_filter, Fin.sum_univ_castSucc]
        simp only [F_rhs, Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [← Finset.card_filter, card_filter_eq_count_ofFn, ofFn_bellFactorOrder hj']
        have hslot_cnt := count_bellFactorList_mvSlotDec (Nat.succ_pos m) l hj hjl q
        have heq_if : (if l.val + 1 + 1 = q then 1 else 0) = if l.val + 2 = q then 1 else 0 := rfl
        rw [heq_if]; dsimp only [j']; omega
      obtain ⟨σ₀, hσ₀⟩ := exists_perm_of_list_perm' hperm
      let e : Fin (m + 1) ≃ Fin (List.ofFn F_rhs).length := finCongr List.length_ofFn.symm
      let σ : Equiv.Perm (Fin (m + 1)) := (e.trans σ₀).trans e.symm
      have hfun_eq : (fun s ↦ Function.update d s₀ (d s₀ + 1) (σ s)) = F_rhs :=
        funext fun s ↦ by
          have hs := hσ₀ (e s); rw [List.getElem_ofFn, List.getElem_ofFn] at hs; exact hs
      have hN : n + 1 = n - (l.val + 1) + (l.val + 2) := by have := l.isLt; omega
      have hF_prod : (∏ s, n_x ^ F_rhs s) = n_x ^ (n + 1) := by
        rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_castSucc]
        have hs1 : ∑ x : Fin m, F_rhs x.castSucc = n - (l.val + 1) := by
          simp only [F_rhs, Fin.lastCases_castSucc]; exact sum_bellFactorOrder j' hj'
        have hs2 : F_rhs (Fin.last m) = l.val + 2 := by simp [F_rhs]
        rw [hs1, hs2, ← hN]
      have hperm_prod : (∏ s, n_x ^ Function.update d s₀ (d s₀ + 1) (σ s)) = n_x ^ (n + 1) := by
        simp_rw [congrFun hfun_eq]; exact hF_prod
      have hf_eq : bellFactorOrder j' hj' = fun s ↦ F_rhs s.castSucc :=
        funext fun s ↦ by simp only [F_rhs, Fin.lastCases_castSucc]
      have hlast_v : F_rhs (Fin.last m) = l.val + 2 := by simp only [F_rhs, Fin.lastCases_last]
      have hlast := derivFactorProd_castSucc g x F_rhs hF_prod (bellFactorOrder j' hj')
        hf_eq (prod_pow_bellFactorOrder n_x j' hj') hlast_v hN
      rw [mul_derivFactorProd_perm hM g x _ (hupd_sum s₀) (hupd_prod s₀) σ hperm_prod X,
        derivFactorProd_congr g x hfun_eq hperm_prod hF_prod, hlast]; rfl
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, hcard l, ← Nat.cast_smul_eq_nsmul ℝ]
  · simp only [hjl, ↓reduceDIte]
    have h0 : (Finset.univ.filter (fun s₀ : Fin (m + 1) ↦ slotOf s₀ = l)).card = 0 := by
      have := hcard l; omega
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]

/-! ### Multivariate Partial Bell Polynomial Differential Recurrences -/

/-- General symmetric-row form of the Magnus--Neudecker derivative recurrence for
`mvPartialBellPoly`: for any matrix `M` right-invariant under `uniformShuffleMatrix n_y k`,
multiplying `matrixDeriv (fun z ↦ mvPartialBellPoly g z n k) x` between `M` and
`colKroneckerPow (n + 1) X` yields the binomial convolution of
`flatKronecker (mvPartialBellPoly g x (n - i) (k - 1)) (derivMatrix (i + 1) g x)`. -/
theorem mul_matrixDeriv_mvPartialBellPoly_of_invariant {r n_x n_y n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) {M : Matrix (Fin r) (Fin (n_y ^ k)) ℝ}
    (hM : ∀ τ : Equiv.Perm (Fin k), M * uniformShuffleMatrix n_y k τ = M)
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)}
    {x : EuclideanSpace ℝ (Fin n_x)} (hg : ContDiffAt ℝ (n - k + 2 : ℕ) g x)
    (X : Matrix (Fin n_x) (Fin 1) ℝ) :
    M * (matrixDeriv (fun z ↦ mvPartialBellPoly g z n k) x).submatrix
        id (finCongr (pow_succ n_x n)) * colKroneckerPow (n + 1) X =
      M * (∑ i ∈ (Finset.Icc 1 (n - k + 1)).attach,
          (Nat.choose n i.1 : ℝ) •
            (flatKronecker (mvPartialBellPoly g x (n - i.1) (k - 1))
              (derivMatrix (i.1 + 1) g x)).submatrix
              (finCongr (by rw [← pow_succ, Nat.sub_add_cancel hk]))
              (finCongr (by rw [← pow_add, show n - i.1 + (i.1 + 1) = n + 1 by
                have := (Finset.mem_Icc.mp i.2).2; omega]))) *
        colKroneckerPow (n + 1) X := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hdiff : ∀ a ∈ (bellMultiIndices n (m + 1)).attach, ∀ p q, DifferentiableAt ℝ
      (fun z ↦ (bellAlphaCoeff n a.1 • mvPartialBellBase g z n (m + 1) a.1 a.2) p q) x :=
    fun a _ p q ↦ (differentiableAt_mvPartialBellBase_apply hkn hg a.2 p q).const_mul _
  conv_lhs =>
    rw [show (fun z ↦ mvPartialBellPoly g z n (m + 1)) =
        fun z ↦ ∑ a ∈ (bellMultiIndices n (m + 1)).attach,
          bellAlphaCoeff n a.1 • mvPartialBellBase g z n (m + 1) a.1 a.2 from
      funext fun z ↦ mvPartialBellPoly_def g z n (m + 1)]
  rw [matrixDeriv_sum _ hdiff, submatrix_sum, Matrix.mul_sum, Matrix.sum_mul]
  let BTerm : (l : Fin (n + 1 - (m + 1))) → (Fin (n - (l.val + 1) + 1 - m) → ℕ) →
      Matrix (Fin r) (Fin 1) ℝ := fun l j' ↦
    if hj' : j' ∈ bellMultiIndices (n - (l.val + 1)) m then
      M * (flatKronecker (mvPartialBellBase g x (n - (l.val + 1)) m j' hj')
          (derivMatrix (l.val + 2) g x)).submatrix (finCongr (pow_succ n_y m))
          (finCongr (by rw [← pow_add, show n - (l.val + 1) + (l.val + 2) = n + 1 by
            have := l.isLt; omega])) * colKroneckerPow (n + 1) X
    else 0
  trans ∑ l : Fin (n + 1 - (m + 1)),
      ∑ j ∈ (bellMultiIndices n (m + 1)).filter (fun j ↦ 1 ≤ j l),
        (bellAlphaCoeff n j * (j l : ℝ)) • BTerm l (mvSlotDec l j)
  · trans ∑ j ∈ bellMultiIndices n (m + 1), ∑ l : Fin (n + 1 - (m + 1)),
        if 1 ≤ j l then (bellAlphaCoeff n j * (j l : ℝ)) • BTerm l (mvSlotDec l j) else 0
    · rw [← Finset.sum_attach (bellMultiIndices n (m + 1))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [matrixDeriv_smul, submatrix_smul, Matrix.mul_smul, Matrix.smul_mul,
        mul_matrixDeriv_mvPartialBellBase_mul hkn hM hg a.2 X, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hjl : 1 ≤ a.1 l
      · have hj' : mvSlotDec l a.1 ∈ bellMultiIndices (n - (l.val + 1)) m :=
          mvSlotDec_mem (Nat.succ_pos m) l a.2 hjl
        simp only [hjl, ↓reduceDIte, ↓reduceIte, smul_smul, BTerm, hj']
      · simp only [hjl, ↓reduceDIte, ↓reduceIte, smul_zero]
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ ↦ (Finset.sum_filter _ _).symm
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_bij
      (fun l _ ↦ ⟨l.val + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos l.val, by have := l.isLt; omega⟩⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using Subtype.ext_iff.mp h))
      (fun i _ ↦ ⟨⟨i.1 - 1, by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp i.2; omega⟩,
        Finset.mem_univ _, Subtype.ext (by have := (Finset.mem_Icc.mp i.2).1; simp; omega)⟩)
      (fun l _ ↦ ?_)
    let i := l.val + 1
    change _ = M * ((Nat.choose n i : ℝ) •
      (flatKronecker (mvPartialBellPoly g x (n - i) m)
        (derivMatrix (i + 1) g x)).submatrix (finCongr _) (finCongr _)) *
      colKroneckerPow (n + 1) X
    rw [mvPartialBellPoly_def, flatKronecker_sum_left, submatrix_sum]
    simp_rw [flatKronecker_smul_left, submatrix_smul]
    rw [Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul]
    trans ∑ j' ∈ bellMultiIndices (n - i) m,
        ((Nat.choose n i : ℝ) * bellAlphaCoeff (n - i) j') • BTerm l j'
    · refine Finset.sum_bij (fun j hj ↦ mvSlotDec l j)
        (fun j hj ↦ mvSlotDec_mem (Nat.succ_pos m) l
          (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by
          rw [Finset.mem_filter] at hj₁ hj₂
          rw [← mvSlotInc_mvSlotDec (Nat.succ_pos m) l hj₁.1 hj₁.2, heq,
            mvSlotInc_mvSlotDec (Nat.succ_pos m) l hj₂.1 hj₂.2])
        (fun j' hj' ↦ ⟨mvSlotInc l j',
          Finset.mem_filter.mpr (mvSlotInc_mem (Nat.succ_pos m) l hj'), mvSlotDec_mvSlotInc l j'⟩)
        (fun j hj ↦ by
          rw [Finset.mem_filter] at hj
          rw [bellAlphaCoeff_mul_slot (Nat.succ_pos m) l hj.1 hj.2])
    · rw [← Finset.sum_attach (bellMultiIndices (n - i) m)]
      exact Finset.sum_congr rfl fun j' _ ↦ by
        have hj'_mem : j'.1 ∈ bellMultiIndices (n - (l.val + 1)) m := j'.2
        simp only [smul_smul, Matrix.mul_smul, Matrix.smul_mul, BTerm, hj'_mem, ↓reduceDIte, i]

/-- Derivative recurrence for multivariate matrix-valued partial Bell polynomials sandwiched
between `rowKroneckerPow k D` and `colKroneckerPow (n + 1) X`. -/
theorem mvPartialBellPoly_recurrence_deriv {n_x n_y n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (D : Matrix (Fin 1) (Fin n_y) ℝ)
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)}
    {x : EuclideanSpace ℝ (Fin n_x)} (hg : ContDiffAt ℝ (n - k + 2 : ℕ) g x)
    (X : Matrix (Fin n_x) (Fin 1) ℝ) :
    rowKroneckerPow k D *
        (matrixDeriv (fun z ↦ mvPartialBellPoly g z n k) x).submatrix
          id (finCongr (pow_succ n_x n)) * colKroneckerPow (n + 1) X =
      rowKroneckerPow k D *
        (∑ i ∈ (Finset.Icc 1 (n - k + 1)).attach,
          (Nat.choose n i.1 : ℝ) •
            (flatKronecker (mvPartialBellPoly g x (n - i.1) (k - 1))
              (derivMatrix (i.1 + 1) g x)).submatrix
              (finCongr (by rw [← pow_succ, Nat.sub_add_cancel hk]))
              (finCongr (by rw [← pow_add, show n - i.1 + (i.1 + 1) = n + 1 by
                have := (Finset.mem_Icc.mp i.2).2; omega]))) *
        colKroneckerPow (n + 1) X :=
  mul_matrixDeriv_mvPartialBellPoly_of_invariant hk hkn
    (rowKroneckerPow_mul_uniformShuffleMatrix D) hg X

private lemma flatKronecker_mvPartialBellPoly_congr {n_x n_y n₁ n₂ k m r c : ℕ}
    (hn : n₁ = n₂) (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x))
    (hr : r = n_y ^ k * n_y) (hc₁ : c = n_x ^ n₁ * n_x ^ m) (hc₂ : c = n_x ^ n₂ * n_x ^ m) :
    (flatKronecker (mvPartialBellPoly g x n₁ k) (derivMatrix m g x)).submatrix
        (finCongr hr) (finCongr hc₁) =
      (flatKronecker (mvPartialBellPoly g x n₂ k) (derivMatrix m g x)).submatrix
        (finCongr hr) (finCongr hc₂) := by subst hn; rfl

/-- General symmetric-row form of the order-stepping recurrence for `mvPartialBellPoly`:
for `1 ≤ k` and any matrix `M` right-invariant under `uniformShuffleMatrix n_y k`,
`M * mvPartialBellPoly g x (n + 1) k * colKroneckerPow (n + 1) X` decomposes into
`flatKronecker (mvPartialBellPoly g x n (k - 1)) (derivMatrix 1 g x)` plus
`matrixDeriv (fun z ↦ mvPartialBellPoly g z n k) x` sandwiched between `M` and
`colKroneckerPow (n + 1) X`. -/
theorem mul_mvPartialBellPoly_succ_of_invariant {r n_x n_y n k : ℕ} (hk : 1 ≤ k)
    {M : Matrix (Fin r) (Fin (n_y ^ k)) ℝ}
    (hM : ∀ τ : Equiv.Perm (Fin k), M * uniformShuffleMatrix n_y k τ = M)
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)}
    {x : EuclideanSpace ℝ (Fin n_x)} (hg : ContDiffAt ℝ (n + 2 - k : ℕ) g x)
    (X : Matrix (Fin n_x) (Fin 1) ℝ) :
    M * mvPartialBellPoly g x (n + 1) k * colKroneckerPow (n + 1) X =
      M * ((flatKronecker (mvPartialBellPoly g x n (k - 1)) (derivMatrix 1 g x)).submatrix
          (finCongr (by rw [← pow_succ, Nat.sub_add_cancel hk]))
          (finCongr (by rw [← pow_add])) +
        (matrixDeriv (fun z ↦ mvPartialBellPoly g z n k) x).submatrix
          id (finCongr (pow_succ n_x n))) *
        colKroneckerPow (n + 1) X := by
  rcases lt_trichotomy k (n + 1) with hlt | rfl | hgt
  · have hkn : k ≤ n := Nat.lt_succ_iff.mp hlt
    have hg' : ContDiffAt ℝ (n - k + 2 : ℕ) g x := (show n - k + 2 = n + 2 - k by omega) ▸ hg
    rw [mul_mvPartialBellPoly_recurrence_one_of_invariant hk (by omega : k ≤ n + 1) hM g x X,
      Matrix.mul_add, Matrix.add_mul,
      mul_matrixDeriv_mvPartialBellPoly_of_invariant hk hkn hM hg' X]
    let term : ℕ → Matrix (Fin r) (Fin 1) ℝ := fun m ↦
      if hm : m ≤ n + 1 then
        M * ((Nat.choose n (m - 1) : ℝ) •
          (flatKronecker (mvPartialBellPoly g x (n + 1 - m) (k - 1))
            (derivMatrix m g x)).submatrix (finCongr (by rw [← pow_succ, Nat.sub_add_cancel hk]))
            (finCongr (by rw [← pow_add, Nat.sub_add_cancel hm]))) * colKroneckerPow (n + 1) X
      else 0
    trans ∑ m ∈ Finset.Icc 1 (n - k + 2), term m
    · rw [Matrix.mul_sum, Matrix.sum_mul]
      trans ∑ j ∈ (Finset.Icc 1 (n + 1 - k + 1)).attach, term j.1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj_le : j.1 ≤ n + 1 := by have := (Finset.mem_Icc.mp j.2).2; omega
        simp only [term, hj_le, ↓reduceDIte, add_tsub_cancel_right]
      · rw [Finset.sum_attach (Finset.Icc 1 (n + 1 - k + 1)) term,
          show n + 1 - k + 1 = n - k + 2 by omega]
    · symm; trans term 1 + ∑ m ∈ Finset.Icc 2 (n - k + 2), term m
      · congr 1
        · simp only [term, Nat.le_add_left 1 n, ↓reduceDIte, tsub_self, Nat.choose_zero_right,
            Nat.cast_one, one_smul]
          rw [flatKronecker_mvPartialBellPoly_congr (add_tsub_cancel_right n 1).symm]
        · rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
            (fun i _ ↦ by
              have := Finset.mem_Icc.mp i.2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun _ _ _ _ h ↦ Subtype.ext (Nat.succ.inj h))
            (fun m hm ↦ ⟨⟨m - 1, by rw [Finset.mem_Icc] at hm ⊢; omega⟩,
              Finset.mem_attach _ _, by rw [Finset.mem_Icc] at hm; dsimp; omega⟩)
            (fun i _ ↦ ?_)
          have hi_le : i.1 + 1 ≤ n + 1 := by have := (Finset.mem_Icc.mp i.2).2; omega
          simp only [term, hi_le, ↓reduceDIte, add_tsub_cancel_right]
          rw [flatKronecker_mvPartialBellPoly_congr (add_tsub_add_eq_tsub_right n 1 i.1).symm]
      · rw [← Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 (n - k + 2)),
          show insert 1 (Finset.Icc 2 (n - k + 2)) = Finset.Icc 1 (n - k + 2) by
            ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
  · have hzero : (fun z ↦ mvPartialBellPoly g z n (n + 1)) = fun _ ↦ 0 :=
      funext fun z ↦ mvPartialBellPoly_of_gt (Nat.lt_succ_self n) g z
    rw [hzero, matrixDeriv_const, zero_submatrix', add_zero,
      mul_mvPartialBellPoly_recurrence_one_of_invariant hk le_rfl hM g x X]
    have hmem1 : (1 : ℕ) ∈ Finset.Icc 1 (n + 1 - (n + 1) + 1) := by simp
    have hatt : (Finset.Icc 1 (n + 1 - (n + 1) + 1)).attach = {⟨1, hmem1⟩} := by
      ext ⟨m, hm⟩
      simp only [tsub_self, zero_add, Finset.Icc_self, Finset.mem_singleton] at hm; simp [hm]
    rw [hatt, Finset.sum_singleton]
    simp only [add_tsub_cancel_right, tsub_self, Nat.choose_zero_right, Nat.cast_one, one_smul]
    rw [flatKronecker_mvPartialBellPoly_congr (add_tsub_cancel_right n 1)]
  · rw [mvPartialBellPoly_of_gt hgt g x, mvPartialBellPoly_of_gt (by omega) g x,
      show (fun z ↦ mvPartialBellPoly g z n k) = fun _ ↦ 0 from
        funext fun z ↦ mvPartialBellPoly_of_gt (Nat.lt_of_succ_lt hgt) g z,
      flatKronecker_zero_left, zero_submatrix', matrixDeriv_const, zero_submatrix', add_zero,
      Matrix.mul_zero, Matrix.zero_mul]

/-- Order-stepping recurrence for multivariate matrix-valued partial Bell polynomials sandwiched
between `rowKroneckerPow k D` and `colKroneckerPow (n + 1) X`. -/
theorem mvPartialBellPoly_recurrence_succ {n_x n_y n k : ℕ} (hk : 1 ≤ k)
    (D : Matrix (Fin 1) (Fin n_y) ℝ)
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)}
    {x : EuclideanSpace ℝ (Fin n_x)} (hg : ContDiffAt ℝ (n + 2 - k : ℕ) g x)
    (X : Matrix (Fin n_x) (Fin 1) ℝ) :
    rowKroneckerPow k D * mvPartialBellPoly g x (n + 1) k * colKroneckerPow (n + 1) X =
      rowKroneckerPow k D *
        ((flatKronecker (mvPartialBellPoly g x n (k - 1)) (derivMatrix 1 g x)).submatrix
            (finCongr (by rw [← pow_succ, Nat.sub_add_cancel hk]))
            (finCongr (by rw [← pow_add])) +
          (matrixDeriv (fun z ↦ mvPartialBellPoly g z n k) x).submatrix
            id (finCongr (pow_succ n_x n))) * colKroneckerPow (n + 1) X :=
  mul_mvPartialBellPoly_succ_of_invariant hk (rowKroneckerPow_mul_uniformShuffleMatrix D) hg X

/-! ### Preparatory Composition Invariance Lemma -/

private lemma commutationMatrix_pow_eq_uniformShuffleMatrix (n_y m : ℕ) :
    ∃ σ : Equiv.Perm (Fin (m + 1)),
      (commutationMatrix n_y (n_y ^ m)).submatrix
        (finCongr (pow_succ' n_y m)) (finCongr (pow_succ n_y m)) =
        uniformShuffleMatrix n_y (m + 1) σ := by
  let τ : Equiv.Perm (Fin (m + 1)) :=
    { toFun := Fin.cases (Fin.last m) Fin.castSucc, invFun := Fin.lastCases 0 Fin.succ
      left_inv := Fin.cases (by simp) fun _ ↦ by simp
      right_inv := Fin.lastCases (by simp) fun _ ↦ by simp }
  refine ⟨τ.symm, ?_⟩; ext p q
  obtain ⟨u, hu⟩ := (Matrix.lexMultiIndexEquiv fun _ : Fin (m + 1) ↦ n_y).surjective
    (finCongr (Fin.prod_const (m + 1) n_y).symm p)
  obtain ⟨v, hv⟩ := (Matrix.lexMultiIndexEquiv fun _ : Fin (m + 1) ↦ n_y).surjective
    (finCongr (Fin.prod_const (m + 1) n_y).symm q)
  let u_tail : Fin (n_y ^ m) := finCongr (Fin.prod_const m n_y)
    (Matrix.lexMultiIndexEquiv (fun _ : Fin m ↦ n_y) fun s ↦ u s.succ)
  let v_init : Fin (n_y ^ m) := finCongr (Fin.prod_const m n_y)
    (Matrix.lexMultiIndexEquiv (fun _ : Fin m ↦ n_y) fun s ↦ v s.castSucc)
  have hp2 : finCongr (pow_succ' n_y m) p = finProdFinEquiv (u 0, u_tail) := by
    have hval := congrArg Fin.val hu; rw [Matrix.lexMultiIndexEquiv_succ] at hval
    ext; simpa [u_tail, finProdFinEquiv_apply_val] using hval.symm
  have hq2 : finCongr (pow_succ n_y m) q = finProdFinEquiv (v_init, v (Fin.last m)) := by
    have hval := congrArg Fin.val hv; rw [Matrix.lexMultiIndexEquiv_castSucc] at hval
    ext; simpa [v_init, finProdFinEquiv_apply_val] using hval.symm
  rw [Matrix.submatrix_apply, hp2, hq2, commutationMatrix_def, Matrix.submatrix_apply,
    finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply,
    Matrix.kroneckerComm_apply, uniformShuffleMatrix_def, Matrix.submatrix_apply, ← hu, ← hv,
    shuffleMatrix_eq_kroneckerPermMatrix, Matrix.kroneckerPermMatrix_apply]
  refine if_congr ?_ rfl rfl
  rw [← Equiv.eq_symm_apply, Matrix.lexPermEquiv_symm_lexMultiIndexEquiv,
    EmbeddingLike.apply_eq_iff_eq, Equiv.symm_symm, funext_iff, Fin.forall_fin_succ,
    Prod.swap_prod_mk, Prod.mk.injEq, and_comm]
  refine and_congr (by simp [τ]) ?_
  simp only [u_tail, v_init, EmbeddingLike.apply_eq_iff_eq, funext_iff]; rfl

private lemma commutationMatrix_pow_mul_colKroneckerPow {n_x n : ℕ}
    (X : Matrix (Fin n_x) (Fin 1) ℝ) :
    (commutationMatrix (n_x ^ n) (n_x ^ 1)).submatrix
        (finCongr (by rw [← pow_add])) (finCongr (by rw [← pow_add, Nat.add_comm 1 n])) *
      colKroneckerPow (n + 1) X = colKroneckerPow (n + 1) X := by
  have heq1 : n_x ^ (n + 1) = n_x ^ n * n_x ^ 1 := by rw [← pow_add]
  have heq2 : n_x ^ (n + 1) = n_x ^ 1 * n_x ^ n := by rw [← pow_add, Nat.add_comm 1 n]
  ext r z; rw [Subsingleton.elim z 0, Matrix.mul_apply, ← (finCongr heq2.symm).sum_comp]
  obtain ⟨⟨r₁, r₂⟩, hr⟩ := finProdFinEquiv.surjective (finCongr heq1 r)
  have hcast2 : ∀ y, finCongr heq2 (finCongr heq2.symm y) = y := fun _ ↦ Fin.ext rfl
  have hstep : (∑ y : Fin (n_x ^ 1 * n_x ^ n),
      (commutationMatrix (n_x ^ n) (n_x ^ 1)).submatrix (finCongr heq1) (finCongr heq2) r
        (finCongr heq2.symm y) * colKroneckerPow (n + 1) X (finCongr heq2.symm y) 0) =
      colKroneckerPow (n + 1) X (finCongr heq2.symm (finProdFinEquiv (r₂, r₁))) 0 := by
    simp_rw [Matrix.submatrix_apply, ← hr, hcast2]
    exact commutationMatrix_mul_apply
      (Matrix.of fun y (_ : Fin 1) ↦ colKroneckerPow (n + 1) X (finCongr heq2.symm y) 0) r₁ r₂ 0
  rw [hstep]
  have hr_val : r.val = r₁.val * n_x ^ 1 + r₂.val := by
    have hv := congrArg Fin.val hr
    simp only [finProdFinEquiv_apply_val, finCongr_apply, Fin.val_cast] at hv; linarith
  have hq_val : (finCongr heq2.symm (finProdFinEquiv (r₂, r₁))).val =
      r₂.val * n_x ^ n + r₁.val := by simp [finProdFinEquiv_apply_val]; ring
  rw [colKroneckerPow_split X (Nat.add_comm 1 n) r₂ r₁ _ hq_val,
    colKroneckerPow_split X rfl r₁ r₂ r hr_val, mul_comm]

/-- Preparatory Faà di Bruno recurrence (right Kronecker placement): multiplying
`mvPartialBellPoly g x (n + 1) k` on the left by `derivMatrix k f (g x)` and on the right by
`colKroneckerPow (n + 1) (vecToCol dx)` decomposes it into
`flatKronecker (mvPartialBellPoly g x n (k - 1)) (derivMatrix 1 g x)` plus
`matrixDeriv (fun z ↦ mvPartialBellPoly g z n k) x`. -/
theorem prepFaa_right {n_x n_y n_f n k : ℕ} (hk : 1 ≤ k)
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)}
    {f : EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_f)}
    {x : EuclideanSpace ℝ (Fin n_x)} (dx : EuclideanSpace ℝ (Fin n_x))
    (hf : ContDiffAt ℝ (k : ℕ) f (g x)) (hg : ContDiffAt ℝ (n + 2 - k : ℕ) g x) :
    derivMatrix k f (g x) * mvPartialBellPoly g x (n + 1) k *
        colKroneckerPow (n + 1) (vecToCol dx) =
      derivMatrix k f (g x) *
        ((flatKronecker (mvPartialBellPoly g x n (k - 1)) (derivMatrix 1 g x)).submatrix
            (finCongr (by rw [← pow_succ, Nat.sub_add_cancel hk]))
            (finCongr (by rw [← pow_add])) +
          (matrixDeriv (fun z ↦ mvPartialBellPoly g z n k) x).submatrix
            id (finCongr (pow_succ n_x n))) *
        colKroneckerPow (n + 1) (vecToCol dx) :=
  mul_mvPartialBellPoly_succ_of_invariant hk (derivMatrix_mul_uniformShuffleMatrix hf) hg
    (vecToCol dx)

/-- Preparatory Faà di Bruno recurrence (left Kronecker placement): multiplying
`mvPartialBellPoly g x (n + 1) k` on the left by `derivMatrix k f (g x)` and on the right by
`colKroneckerPow (n + 1) (vecToCol dx)` decomposes it into
`flatKronecker (derivMatrix 1 g x) (mvPartialBellPoly g x n (k - 1))` plus
`matrixDeriv (fun z ↦ mvPartialBellPoly g z n k) x`. -/
theorem prepFaa_left {n_x n_y n_f n k : ℕ} (hk : 1 ≤ k)
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)}
    {f : EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_f)}
    {x : EuclideanSpace ℝ (Fin n_x)} (dx : EuclideanSpace ℝ (Fin n_x))
    (hf : ContDiffAt ℝ (k : ℕ) f (g x)) (hg : ContDiffAt ℝ (n + 2 - k : ℕ) g x) :
    derivMatrix k f (g x) * mvPartialBellPoly g x (n + 1) k *
        colKroneckerPow (n + 1) (vecToCol dx) =
      derivMatrix k f (g x) *
        ((flatKronecker (derivMatrix 1 g x) (mvPartialBellPoly g x n (k - 1))).submatrix
            (finCongr (by rw [← pow_succ', Nat.sub_add_cancel hk]))
            (finCongr (by rw [← pow_add, Nat.add_comm 1 n])) +
          (matrixDeriv (fun z ↦ mvPartialBellPoly g z n k) x).submatrix
            id (finCongr (pow_succ n_x n))) *
        colKroneckerPow (n + 1) (vecToCol dx) := by
  rw [prepFaa_right hk dx hf hg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
  congr 1; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨σ, hσ⟩ := commutationMatrix_pow_eq_uniformShuffleMatrix n_y m
  have hcomm := commutationMatrix_mul_flatKronecker_mul
    (mvPartialBellPoly g x n m) (derivMatrix 1 g x)
  let KR := (flatKronecker (mvPartialBellPoly g x n m) (derivMatrix 1 g x)).submatrix
    (finCongr (pow_succ n_y m)) (finCongr (by rw [← pow_add]))
  let KL := (flatKronecker (derivMatrix 1 g x) (mvPartialBellPoly g x n m)).submatrix
    (finCongr (pow_succ' n_y m)) (finCongr (by rw [← pow_add, Nat.add_comm 1 n]))
  let C := (commutationMatrix (n_x ^ n) (n_x ^ 1)).submatrix
    (finCongr (by rw [← pow_add])) (finCongr (by rw [← pow_add, Nat.add_comm 1 n]))
  have hsub : KL = uniformShuffleMatrix n_y (m + 1) σ * KR * C := by
    symm; dsimp only [KL, KR, C]
    rw [← hσ, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hcomm]
  change derivMatrix (m + 1) f (g x) * KR * colKroneckerPow (n + 1) (vecToCol dx) =
    derivMatrix (m + 1) f (g x) * KL * colKroneckerPow (n + 1) (vecToCol dx)
  rw [hsub]
  calc derivMatrix (m + 1) f (g x) * KR * colKroneckerPow (n + 1) (vecToCol dx)
      = (derivMatrix (m + 1) f (g x) * uniformShuffleMatrix n_y (m + 1) σ) * KR *
          (C * colKroneckerPow (n + 1) (vecToCol dx)) := by
          rw [derivMatrix_mul_uniformShuffleMatrix hf σ]
          dsimp only [C]; rw [commutationMatrix_pow_mul_colKroneckerPow]
    _ = derivMatrix (m + 1) f (g x) * (uniformShuffleMatrix n_y (m + 1) σ * KR * C) *
          colKroneckerPow (n + 1) (vecToCol dx) := by simp only [Matrix.mul_assoc]

/-! ### Generalized Multivariate Faà di Bruno's Formula and Symmetrized Form -/

private lemma comp_differential_mul_bell_eq {n_x n_y n_f N k : ℕ}
    (A : Matrix (Fin n_f) (Fin (n_y ^ k * n_y)) ℝ)
    (B : Matrix (Fin (n_y ^ k)) (Fin (n_x ^ N)) ℝ)
    (G1 : Matrix (Fin n_y) (Fin (n_x ^ 1)) ℝ) (X : Matrix (Fin n_x) (Fin 1) ℝ) :
    (A * flatKronecker (1 : Matrix (Fin (n_y ^ k)) (Fin (n_y ^ k)) ℝ)
        (G1.submatrix id (finCongr (pow_one n_x).symm) * X)).submatrix
        id (finCongr (mul_one (n_y ^ k)).symm) * (B * colKroneckerPow N X) =
    A.submatrix id (finCongr (pow_succ n_y k)) *
      (flatKronecker B G1).submatrix
        (finCongr (pow_succ n_y k)) (finCongr (by rw [← pow_add])) *
      colKroneckerPow (N + 1) X := by
  let V : Matrix (Fin n_y) (Fin 1) ℝ := G1.submatrix id (finCongr (pow_one n_x).symm) * X
  let W : Matrix (Fin (n_y ^ k)) (Fin 1) ℝ := B * colKroneckerPow N X
  have h1 : (A * flatKronecker (1 : Matrix (Fin (n_y ^ k)) (Fin (n_y ^ k)) ℝ) V).submatrix
      id (finCongr (mul_one (n_y ^ k)).symm) * W =
      (A * flatKronecker W V).submatrix id (finCongr (mul_one 1).symm) := by
    have hW : W = (flatKronecker W (1 : Matrix (Fin 1) (Fin 1) ℝ)).submatrix
        (finCongr (mul_one (n_y ^ k)).symm) (finCongr (mul_one 1).symm) := by
      ext p z; rw [Subsingleton.elim z 0, Matrix.submatrix_apply, ← finProdFinEquiv_zero_right' p,
        ← finProdFinEquiv_zero_right' (0 : Fin 1), flatKronecker_finProdFinEquiv,
        Matrix.one_apply_eq, mul_one]
    conv_lhs => rw [hW]
    rw [Matrix.submatrix_mul_equiv, Matrix.mul_assoc A, flatKronecker_mul_flatKronecker,
      Matrix.one_mul, Matrix.mul_one]
  have hV : V = G1 * X.submatrix (finCongr (pow_one n_x)) id := by
    ext row z; dsimp only [V]
    rw [Subsingleton.elim z 0, Matrix.mul_apply, Matrix.mul_apply,
      ← (finCongr (pow_one n_x).symm).sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Matrix.submatrix_apply, id_eq]; congr 2
  have hX_succ : (flatKronecker (colKroneckerPow N X)
      (X.submatrix (finCongr (pow_one n_x)) id)).submatrix
      (finCongr (by rw [← pow_add])) (finCongr (mul_one 1).symm) = colKroneckerPow (N + 1) X := by
    ext p z; rw [Subsingleton.elim z 0, ← colKroneckerPow_succ N X]
    obtain ⟨⟨c₁, c₂⟩, hc⟩ := finProdFinEquiv.surjective (finCongr (pow_succ n_x N) p)
    have hp1 : finCongr (by rw [← pow_add] : n_x ^ (N + 1) = n_x ^ N * n_x ^ 1) p =
        finProdFinEquiv (c₁, finCongr (pow_one n_x).symm c₂) := by
      ext; simpa [finProdFinEquiv_apply_val] using (congrArg Fin.val hc).symm
    change flatKronecker (colKroneckerPow N X) (X.submatrix (finCongr (pow_one n_x)) id)
        (finCongr _ p) (finCongr (mul_one 1).symm 0) =
      flatKronecker (colKroneckerPow N X) X (finCongr (pow_succ n_x N) p)
        (finCongr (mul_one 1).symm 0)
    rw [← finProdFinEquiv_zero_right' (0 : Fin 1), hp1, ← hc, flatKronecker_finProdFinEquiv,
      flatKronecker_finProdFinEquiv, Matrix.submatrix_apply, id_eq]; congr 2
  change (A * flatKronecker (1 : Matrix (Fin (n_y ^ k)) (Fin (n_y ^ k)) ℝ) V).submatrix
      id (finCongr (mul_one (n_y ^ k)).symm) * W = _
  rw [h1]; dsimp only [W]; rw [hV, ← flatKronecker_mul_flatKronecker]; symm
  rw [← hX_succ, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.mul_assoc]

/-- Generalized multivariate Faà di Bruno formula at a point `x`: for `1 ≤ n`, if `g` is `C^n` at
`x` and `f` is `C^n` at `g x`, then the `n`-th order total differential `d^n (f ∘ g)(x)(dx)`
equals `\sum_{k=1}^n f_{g^k}(g(x)) \mathbf{B}^g_{n,k}(x) (dx)^{\otimes n}`. -/
theorem faaDiBruno_multivariate {n_x n_y n_f n : ℕ} (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)}
    {f : EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_f)}
    {x dx : EuclideanSpace ℝ (Fin n_x)}
    (hg : ContDiffAt ℝ (n : ℕ) g x) (hf : ContDiffAt ℝ (n : ℕ) f (g x)) :
    totalDifferential n (f ∘ g) x dx =
      ∑ k ∈ Finset.Icc 1 n,
        derivMatrix k f (g x) * mvPartialBellPoly g x n k * colKroneckerPow n (vecToCol dx) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  induction m generalizing x with
  | zero =>
    have hg' : DifferentiableAt ℝ g x := hg.differentiableAt (by simp)
    have hf' : DifferentiableAt ℝ f (g x) := hf.differentiableAt (by simp)
    have hX1 : colKroneckerPow 1 (vecToCol dx) =
        (vecToCol dx).submatrix (finCongr (pow_one n_x)) id := by
      ext u z; rw [Subsingleton.elim z 0, colKroneckerPow_one_apply]; rfl
    rw [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton,
      (first_order_differential (hf'.comp x hg') dx).1, derivMatrix_one_comp hg' hf',
      mvPartialBellPoly_one_one, hX1]
    ext i z; rw [Subsingleton.elim z 0, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
    rw [← (finCongr (pow_one n_x).symm).sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hux : finCongr (pow_one n_x) (finCongr (pow_one n_x).symm u) = u := Fin.ext rfl
    rw [hux]; congr 1; rw [← (finCongr (pow_one n_y).symm).sum_comp]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hwy : finCongr (pow_one n_y) (finCongr (pow_one n_y).symm w) = w := Fin.ext rfl
    rw [hwy]
  | succ m ih =>
    set N := m + 1
    let X := vecToCol dx
    have hg_ev : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ (N : ℕ) g z :=
      (hg.of_le (by exact_mod_cast Nat.le_succ N)).eventually (by simp)
    have hf_ev : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ (N : ℕ) f (g z) :=
      hg.continuousAt.eventually
        ((hf.of_le (by exact_mod_cast Nat.le_succ N)).eventually (by simp))
    have hev : ∀ i j, (fun z ↦ totalDifferential N (f ∘ g) z dx i j) =ᶠ[𝓝 x]
        fun z ↦ (∑ k ∈ Finset.Icc 1 N,
          derivMatrix k f (g z) * mvPartialBellPoly g z N k * colKroneckerPow N X) i j :=
      fun i j ↦ by
        filter_upwards [hg_ev, hf_ev] with z hgz hfz; exact congrFun (congrFun (ih hgz hfz) i) j
    have hg_diff : DifferentiableAt ℝ g x := hg.differentiableAt (by simp)
    have hF_diff : ∀ k ∈ Finset.Icc 1 N, ∀ i col,
        DifferentiableAt ℝ (fun z ↦ (derivMatrix k f ∘ g) z i col) x := fun k hk i col ↦ by
      have := (Finset.mem_Icc.mp hk).2
      exact (differentiableAt_derivMatrix_apply (by omega : k + 1 ≤ N + 1) hf i col).comp
        x hg_diff
    have hB_diff : ∀ k ∈ Finset.Icc 1 N, ∀ row col,
        DifferentiableAt ℝ (fun z ↦ mvPartialBellPoly g z N k row col) x := fun k hk row col ↦
      differentiableAt_mvPartialBellPoly_apply (Finset.mem_Icc.mp hk).2
        (hg.of_le (by exact_mod_cast (show N - k + 2 ≤ N + 1 by
          have := (Finset.mem_Icc.mp hk).1; omega))) row col
    have hH_diff : ∀ k ∈ Finset.Icc 1 N, ∀ row j,
        DifferentiableAt ℝ (fun z ↦ (mvPartialBellPoly g z N k * colKroneckerPow N X) row j) x :=
      fun k hk row j ↦ by
        simp_rw [Matrix.mul_apply]
        exact DifferentiableAt.fun_sum fun col _ ↦ (hB_diff k hk row col).mul_const _
    have hsum_diff : ∀ k ∈ Finset.Icc 1 N, ∀ i j, DifferentiableAt ℝ
        (fun z ↦ (derivMatrix k f (g z) * mvPartialBellPoly g z N k *
          colKroneckerPow N X) i j) x := fun k hk i j ↦ by
      simp_rw [Matrix.mul_assoc, Matrix.mul_apply]
      exact DifferentiableAt.fun_sum fun col _ ↦
        (hF_diff k hk i col).fun_mul (hH_diff k hk col j)
    rw [show m + 1 + 1 = N + 1 from rfl, totalDifferential_succ,
      matrixDifferential_congr_of_eventuallyEq dx hev, matrixDifferential_sum _ hsum_diff]
    have hterm_step : ∀ k ∈ Finset.Icc 1 N,
        matrixDifferential
          (fun z ↦ derivMatrix k f (g z) * mvPartialBellPoly g z N k * colKroneckerPow N X) x dx =
        derivMatrix (k + 1) f (g x) *
          (flatKronecker (mvPartialBellPoly g x N k) (derivMatrix 1 g x)).submatrix
            (finCongr (pow_succ n_y k)) (finCongr (by rw [← pow_add])) *
          colKroneckerPow (N + 1) X +
        derivMatrix k f (g x) * (matrixDeriv (fun z ↦ mvPartialBellPoly g z N k) x).submatrix
          id (finCongr (pow_succ n_x N)) * colKroneckerPow (N + 1) X := by
      intro k hk; have hk_le := (Finset.mem_Icc.mp hk).2
      have hfk_y : ∀ i col, DifferentiableAt ℝ (fun y ↦ derivMatrix k f y i col) (g x) :=
        fun i col ↦ differentiableAt_derivMatrix_apply (by omega : k + 1 ≤ N + 1) hf i col
      rw [show (fun z ↦ derivMatrix k f (g z) * mvPartialBellPoly g z N k * colKroneckerPow N X) =
          fun z ↦ (derivMatrix k f ∘ g) z * (mvPartialBellPoly g z N k * colKroneckerPow N X) from
          funext fun _ ↦ Matrix.mul_assoc _ _ _,
        matrixDifferential_mul_leibniz dx (hF_diff k hk) (hH_diff k hk),
        (matrixDifferential_comp dx hg_diff hfk_y).1,
        matrixDifferential_mul (H := fun _ ↦ colKroneckerPow N X) dx (hB_diff k hk)
          (fun _ _ ↦ differentiableAt_const _),
        matrixDifferential_const, Matrix.mul_zero, add_zero]
      have hH_step : (matrixDeriv (fun z ↦ mvPartialBellPoly g z N k) x *
            flatKronecker (colKroneckerPow N X) X).submatrix id (finCongr (mul_one 1).symm) =
          (matrixDeriv (fun z ↦ mvPartialBellPoly g z N k) x).submatrix
            id (finCongr (pow_succ n_x N)) * colKroneckerPow (N + 1) X := by
        ext i z; rw [Subsingleton.elim z 0, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
          Matrix.mul_apply, ← (finCongr (pow_succ n_x N)).symm.sum_comp]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hpc : finCongr (pow_succ n_x N) ((finCongr (pow_succ n_x N)).symm p) = p :=
          Fin.ext rfl
        rw [Matrix.submatrix_apply, id_eq, hpc, ← colKroneckerPow_succ N X]; rfl
      have hA_cast : (matrixDeriv (derivMatrix k f) (g x)).submatrix id
          (finCongr (pow_succ n_y k)) = derivMatrix (k + 1) f (g x) := by ext; rfl
      rw [hH_step, Function.comp_apply, ← Matrix.mul_assoc (derivMatrix k f (g x)),
        comp_differential_mul_bell_eq (matrixDeriv (derivMatrix k f) (g x))
          (mvPartialBellPoly g x N k) (derivMatrix 1 g x) X, hA_cast]
    rw [Finset.sum_congr rfl hterm_step, Finset.sum_add_distrib]
    let LTerm : ℕ → Matrix (Fin n_f) (Fin 1) ℝ := fun k ↦
      if hk : 1 ≤ k then
        derivMatrix k f (g x) *
          (flatKronecker (mvPartialBellPoly g x N (k - 1)) (derivMatrix 1 g x)).submatrix
            (finCongr (by rw [← pow_succ, Nat.sub_add_cancel hk]))
            (finCongr (by rw [← pow_add])) * colKroneckerPow (N + 1) X
      else 0
    trans (∑ k ∈ Finset.Icc 1 (N + 1), LTerm k) +
      ∑ k ∈ Finset.Icc 1 (N + 1), derivMatrix k f (g x) *
        (matrixDeriv (fun z ↦ mvPartialBellPoly g z N k) x).submatrix
          id (finCongr (pow_succ n_x N)) * colKroneckerPow (N + 1) X
    · congr 1
      · trans ∑ k ∈ Finset.Icc 2 (N + 1), LTerm k
        · exact Finset.sum_bij (fun k _ ↦ k + 1)
            (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega) (fun _ _ _ _ h ↦ Nat.succ.inj h)
            (fun k hk ↦ ⟨k - 1, by rw [Finset.mem_Icc] at hk ⊢; omega,
              by rw [Finset.mem_Icc] at hk; omega⟩)
            (fun k _ ↦ by simp only [LTerm, Nat.le_add_left 1 k, ↓reduceDIte]; rfl)
        · refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by decide)) fun k hk hnot ↦ ?_
          obtain rfl : k = 1 := by rw [Finset.mem_Icc] at hk hnot; omega
          simp only [LTerm, le_rfl, ↓reduceDIte]
          change derivMatrix 1 f (g x) *
            (flatKronecker (mvPartialBellPoly g x (m + 1) 0) (derivMatrix 1 g x)).submatrix
              (finCongr _) (finCongr _) * colKroneckerPow (N + 1) X = 0
          rw [mvPartialBellPoly_succ_zero, flatKronecker_zero_left, zero_submatrix',
            Matrix.mul_zero, Matrix.zero_mul]
      · refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_succ N)) fun k hk hnot ↦ ?_
        obtain rfl : k = N + 1 := by rw [Finset.mem_Icc] at hk hnot; omega
        rw [show (fun z ↦ mvPartialBellPoly g z N (N + 1)) = fun _ ↦ 0 from
            funext fun z ↦ mvPartialBellPoly_of_gt (Nat.lt_succ_self N) g z,
          matrixDeriv_const, zero_submatrix', Matrix.mul_zero, Matrix.zero_mul]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      simp only [LTerm, hk1, ↓reduceDIte]
      rw [← Matrix.add_mul, ← Matrix.mul_add, ← prepFaa_right hk1 dx
        (hf.of_le (by exact_mod_cast hk2))
        (hg.of_le (by exact_mod_cast (show N + 2 - k ≤ N + 1 by omega)))]

/-- Open-domain formulation of the generalized multivariate Faà di Bruno formula for `C^n` maps on
open subsets `D_g ⊆ ℝ^{n_x}` and `D_f ⊆ ℝ^{n_y}`. -/
theorem faaDiBruno_multivariate_on {n_x n_y n_f n : ℕ} (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)}
    {f : EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_f)}
    {D_g : Set (EuclideanSpace ℝ (Fin n_x))} {D_f : Set (EuclideanSpace ℝ (Fin n_y))}
    {x dx : EuclideanSpace ℝ (Fin n_x)} (hDg : IsOpen D_g) (hDf : IsOpen D_f)
    (hg : ContDiffOn ℝ (n : ℕ) g D_g) (hf : ContDiffOn ℝ (n : ℕ) f D_f)
    (hx : x ∈ D_g) (hgx : g x ∈ D_f) :
    totalDifferential n (f ∘ g) x dx =
      ∑ k ∈ Finset.Icc 1 n,
        derivMatrix k f (g x) * mvPartialBellPoly g x n k * colKroneckerPow n (vecToCol dx) :=
  faaDiBruno_multivariate hn (hg.contDiffAt (hDg.mem_nhds hx)) (hf.contDiffAt (hDf.mem_nhds hgx))

/-- Identification of the `n`-th iterated Fréchet derivative `iteratedFDeriv ℝ n (f ∘ g) x`
evaluated along the constant tuple `fun _ ↦ dx` with the multivariate Bell polynomial sum. -/
theorem iteratedFDeriv_comp_eq_mvPartialBellPoly {n_x n_y n_f n : ℕ} (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)}
    {f : EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_f)}
    {x dx : EuclideanSpace ℝ (Fin n_x)}
    (hg : ContDiffAt ℝ (n : ℕ) g x) (hf : ContDiffAt ℝ (n : ℕ) f (g x)) :
    vecToCol (iteratedFDeriv ℝ n (f ∘ g) x (fun _ ↦ dx)) =
      ∑ k ∈ Finset.Icc 1 n,
        derivMatrix k f (g x) * mvPartialBellPoly g x n k * colKroneckerPow n (vecToCol dx) := by
  rw [← (kth_order_differential (hf.comp x hg) dx).2]
  exact faaDiBruno_multivariate hn hg hf

/-- Symmetrized multivariate Faà di Bruno formula: the `n`-th order derivative matrix
`derivMatrix n (f ∘ g) x` equals `\sum_{k=1}^n f_{g^k}(g(x)) \mathbf{B}^g_{n,k}(x)`
right-multiplied by Holmquist's symmetrizer matrix `symmetrizerMatrix n_x n`. -/
theorem derivMatrix_comp_eq_sum_mul_symmetrizer {n_x n_y n_f n : ℕ} (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)}
    {f : EuclideanSpace ℝ (Fin n_y) → EuclideanSpace ℝ (Fin n_f)}
    {x : EuclideanSpace ℝ (Fin n_x)}
    (hg : ContDiffAt ℝ (n : ℕ) g x) (hf : ContDiffAt ℝ (n : ℕ) f (g x)) :
    derivMatrix n (f ∘ g) x =
      (∑ k ∈ Finset.Icc 1 n, derivMatrix k f (g x) * mvPartialBellPoly g x n k) *
        symmetrizerMatrix n_x n := by
  apply eq_of_isSymmRight_of_forall_colKroneckerPow_eq
  · exact (mul_symmetrizerMatrix_eq_self_iff _).mpr
      (derivMatrix_mul_uniformShuffleMatrix (hf.comp x hg))
  · rw [Matrix.mul_assoc, symmetrizerMatrix_mul_self]
  · intro dx
    rw [← (kth_order_differential (hf.comp x hg) dx).1, faaDiBruno_multivariate hn hg hf,
      Matrix.mul_assoc, symmetrizerMatrix_mul_colKroneckerPow, Matrix.sum_mul]

end Papers.arxiv_2312_10491
