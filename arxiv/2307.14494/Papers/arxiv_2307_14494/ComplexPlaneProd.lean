module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, Vladimir Rokhlin, "Finding
   roots of complex analytic functions via generalized colleague matrices", arXiv:2307.14494,
   https://arxiv.org/abs/2307.14494, DOI: https://doi.org/10.1007/s10444-024-10174-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14494.ComplexRotations
public import Papers.arxiv_2307_14494.RankOneHessenberg

/-!
# Adjacent-Plane Complex Orthogonal Products and Sub-Subdiagonal Inference

This module formalizes the adjacent-plane complex orthogonal suffix products
$V_s = U_{s+1} \cdots U_n \in \mathrm{SO}_n(\mathbb{C})$, lower Hessenberg preservation under right
multiplication by $U^T$, and sub-subdiagonal inference for intermediate QR iterates in Section 4.1
and Section 4.2 of Hanwen Zhang and Vladimir Rokhlin, *Finding roots of complex analytic functions
via generalized colleague matrices* (`arXiv:2307.14494`), under standard Lean axioms.

## Main declarations

* `Matrix.planeSuffixProd`, `Matrix.planeProduct`: adjacent-plane products
  $U_{s+1} \cdots U_n$ and $U_2 \cdots U_n$ in `Matrix.specialOrthogonalGroup`
  and `Matrix.orthogonalGroup`.
* `Matrix.isLowerHessenberg_mul_planeProduct_transpose`: right multiplication by
  $(U_2 \cdots U_n)^T$ restores lower Hessenberg form from lower triangular form.
* `Matrix.subsubdiag_mul_planeSuffixProd_transpose_eq`,
  `Matrix.subsubdiag_planeSuffixProd_mul_eq`: sub-subdiagonal entry inference
  $b^{(k+1)}_{k, k-2} = -\tilde{q}^{(k+1)}_k p^{(k+1)}_{k-2}$ during superdiagonal elimination.

## Source correspondence

* Section 4.1 & Section 4.2 (`\label{eq:Udef}`, `\label{eq:middle}`–`\label{eq:infer}`,
  `main.tex:768-805`, `883-905`).

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Matrix

/-! ### Products of adjacent-plane complex orthogonal transforms -/

private lemma suffix_induction {m : ℕ} (P : ℕ → Prop) (hbase : P m)
    (hstep : ∀ k < m, P (k + 1) → P k) : ∀ s ≤ m, P s := by
  intro s hs
  obtain ⟨d, rfl⟩ : ∃ d, s = m - d := ⟨m - s, by omega⟩
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    by_cases hd : d < m
    · exact hstep (m - (d + 1)) (by omega) ((show m - d = m - (d + 1) + 1 by omega) ▸ ih (by omega))
    · exact (show m - (d + 1) = m - d by omega) ▸ ih (by omega)

private def planeRotVec {n : ℕ} {s : ℕ} (hs : s < n - 1) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin n → ℂ) : Fin n → ℂ :=
  let k0 : Fin n := ⟨s, by omega⟩
  let k1 : Fin n := ⟨s + 1, by omega⟩
  let w := Q *ᵥ ![v k0, v k1]
  Function.update (Function.update v k0 (w 0)) k1 (w 1)

private lemma planeRotVec_eq_planeOrthogonal_mulVec {n : ℕ} {s : ℕ} (hs : s < n - 1)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin n → ℂ) :
    planeRotVec hs Q v = planeOrthogonal ⟨s, by omega⟩ (show s + 1 < n by omega) Q *ᵥ v := by
  let k0 : Fin n := ⟨s, by omega⟩
  let k1 : Fin n := ⟨s + 1, by omega⟩
  have hne : k0 ≠ k1 := Fin.ne_of_val_ne (show s ≠ s + 1 by omega)
  ext i
  by_cases hi1 : i = k1
  · subst hi1; rw [planeRotVec, Function.update_self, planeOrthogonal_mulVec_succ]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · by_cases hi0 : i = k0
    · subst hi0
      rw [planeRotVec, Function.update_of_ne hne, Function.update_self, planeOrthogonal_mulVec_self]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [planeRotVec, Function.update_of_ne hi1, Function.update_of_ne hi0,
        planeOrthogonal_mulVec_of_ne k0 (show s + 1 < n by omega) Q v hi0 hi1]

/-- Partial suffix product $U_s U_{s+1} \cdots U_{n-2} \in \mathbb{C}^{n \times n}$ of $(r, r+1)$
plane embeddings of $Q$, equal to the identity matrix when $n - 1 \le s$. -/
def planeSuffixProd {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) (s : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  if hs : s < n - 1 then
    planeOrthogonal ⟨s, by omega⟩ (show s + 1 < n by omega) (Q ⟨s, hs⟩) * planeSuffixProd Q (s + 1)
  else 1
termination_by (n - 1) - s

theorem planeSuffixProd_def {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) (s : ℕ) :
    planeSuffixProd Q s =
      if hs : s < n - 1 then
        planeOrthogonal ⟨s, by omega⟩ (show s + 1 < n by omega) (Q ⟨s, hs⟩) *
          planeSuffixProd Q (s + 1)
      else 1 := by rw [planeSuffixProd]

@[simp, grind =]
theorem planeSuffixProd_of_ge {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) {s : ℕ}
    (hs : n - 1 ≤ s) : planeSuffixProd Q s = 1 := by
  rw [planeSuffixProd_def, dite_eq_right (by omega)]

@[simp, grind =]
theorem planeSuffixProd_of_lt {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) {s : ℕ}
    (hs : s < n - 1) :
    planeSuffixProd Q s =
      planeOrthogonal ⟨s, by omega⟩ (show s + 1 < n by omega) (Q ⟨s, hs⟩) *
        planeSuffixProd Q (s + 1) := by
  rw [planeSuffixProd_def, dite_eq_left hs]

/-- Full product $U_0 U_1 \cdots U_{n-2} \in \mathbb{C}^{n \times n}$ of $(k, k+1)$-plane
embeddings of $Q$, equal to the identity matrix when $n \le 1$. -/
def planeProduct {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := planeSuffixProd Q 0

theorem planeProduct_def {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    planeProduct Q = planeSuffixProd Q 0 := by rfl

@[simp, grind =]
theorem planeProduct_of_le_one {n : ℕ} (hn : n ≤ 1)
    (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) : planeProduct Q = 1 := by
  rw [planeProduct_def, planeSuffixProd_of_ge Q (by omega)]

/-- If every $Q_r \in \mathrm{O}_2(\mathbb{C})$, then `planeSuffixProd Q s` belongs to
$\mathrm{O}_n(\mathbb{C})$. -/
theorem planeSuffixProd_mem_orthogonalGroup {n : ℕ}
    {Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : ∀ r : Fin (n - 1), Q r ∈ orthogonalGroup (Fin 2) ℂ) (s : ℕ) :
    planeSuffixProd Q s ∈ orthogonalGroup (Fin n) ℂ := by
  by_cases hs : n - 1 ≤ s
  · rw [planeSuffixProd_of_ge Q hs]; exact Submonoid.one_mem _
  · refine suffix_induction (m := n - 1)
      (fun t ↦ planeSuffixProd Q t ∈ orthogonalGroup (Fin n) ℂ)
      (by rw [planeSuffixProd_of_ge Q le_rfl]; exact Submonoid.one_mem _)
      (fun k hk ih ↦ by
        rw [planeSuffixProd_of_lt Q hk]
        exact Submonoid.mul_mem _
          (planeOrthogonal_mem_orthogonalGroup ⟨k, by omega⟩ (show k + 1 < n by omega)
            (hQ ⟨k, hk⟩)) ih) s (by omega)

/-- If every $Q_r \in \mathrm{SO}_2(\mathbb{C})$, then `planeSuffixProd Q s` belongs to
$\mathrm{SO}_n(\mathbb{C})$. -/
theorem planeSuffixProd_mem_specialOrthogonalGroup {n : ℕ}
    {Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : ∀ r : Fin (n - 1), Q r ∈ specialOrthogonalGroup (Fin 2) ℂ) (s : ℕ) :
    planeSuffixProd Q s ∈ specialOrthogonalGroup (Fin n) ℂ := by
  by_cases hs : n - 1 ≤ s
  · rw [planeSuffixProd_of_ge Q hs]; exact Submonoid.one_mem _
  · refine suffix_induction (m := n - 1)
      (fun t ↦ planeSuffixProd Q t ∈ specialOrthogonalGroup (Fin n) ℂ)
      (by rw [planeSuffixProd_of_ge Q le_rfl]; exact Submonoid.one_mem _)
      (fun k hk ih ↦ by
        rw [planeSuffixProd_of_lt Q hk]
        exact Submonoid.mul_mem _
          (planeOrthogonal_mem_specialOrthogonalGroup ⟨k, by omega⟩ (show k + 1 < n by omega)
            (hQ ⟨k, hk⟩)) ih) s (by omega)

/-- If every $Q_r \in \mathrm{O}_2(\mathbb{C})$, `planeProduct Q ∈ orthogonalGroup (Fin n) ℂ`. -/
theorem planeProduct_mem_orthogonalGroup {n : ℕ} {Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : ∀ r : Fin (n - 1), Q r ∈ orthogonalGroup (Fin 2) ℂ) :
    planeProduct Q ∈ orthogonalGroup (Fin n) ℂ := planeSuffixProd_mem_orthogonalGroup hQ 0

/-- If every $Q_r \in \mathrm{SO}_2(\mathbb{C})$, `planeProduct Q` belongs to
$\mathrm{SO}_n(\mathbb{C})$. -/
theorem planeProduct_mem_specialOrthogonalGroup {n : ℕ}
    {Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : ∀ r : Fin (n - 1), Q r ∈ specialOrthogonalGroup (Fin 2) ℂ) :
    planeProduct Q ∈ specialOrthogonalGroup (Fin n) ℂ :=
  planeSuffixProd_mem_specialOrthogonalGroup hQ 0

/-- Left multiplication by `planeSuffixProd Q s` leaves rows strictly before `s` unchanged. -/
theorem planeSuffixProd_mul_apply_of_lt {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (s : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) {i : Fin n} (hi : (i : ℕ) < s) (j : Fin n) :
    (planeSuffixProd Q s * M) i j = M i j := by
  by_cases hs : n - 1 ≤ s
  · simp [planeSuffixProd_of_ge Q hs]
  · refine suffix_induction (m := n - 1)
      (fun t ↦ ∀ M' : Matrix (Fin n) (Fin n) ℂ, (i : ℕ) < t →
        (planeSuffixProd Q t * M') i j = M' i j) (fun _ _ ↦ by simp)
      (fun k hk ih M' hik ↦ by
        rw [planeSuffixProd_of_lt Q hk, Matrix.mul_assoc,
          planeOrthogonal_mul_apply_of_ne ⟨k, by omega⟩ (show k + 1 < n by omega) (Q ⟨k, hk⟩) _
            (Fin.ne_of_val_ne (show (i : ℕ) ≠ k by omega))
            (Fin.ne_of_val_ne (show (i : ℕ) ≠ k + 1 by omega)), ih M' (by omega)]) s (by omega) M hi

/-- Right multiplication by `(planeSuffixProd Q s)ᵀ` preserves columns strictly before `s`. -/
theorem mul_planeSuffixProd_transpose_apply_of_lt {n : ℕ}
    (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) (s : ℕ)
    (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) {j : Fin n} (hj : (j : ℕ) < s) :
    (M * (planeSuffixProd Q s)ᵀ) i j = M i j := by
  have h : (M * (planeSuffixProd Q s)ᵀ) i j = (planeSuffixProd Q s * Mᵀ) j i := by
    rw [← Matrix.transpose_apply (planeSuffixProd Q s * Mᵀ), Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [h, planeSuffixProd_mul_apply_of_lt Q s Mᵀ hj i, Matrix.transpose_apply]

/-- Applying `planeSuffixProd Q s` to a vector leaves coordinates strictly before `s` unchanged. -/
theorem planeSuffixProd_mulVec_of_lt {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) (s : ℕ)
    (v : Fin n → ℂ) {i : Fin n} (hi : (i : ℕ) < s) : (planeSuffixProd Q s *ᵥ v) i = v i := by
  by_cases hs : n - 1 ≤ s
  · simp [planeSuffixProd_of_ge Q hs]
  · refine suffix_induction (m := n - 1)
      (fun t ↦ (i : ℕ) < t → (planeSuffixProd Q t *ᵥ v) i = v i) (fun _ ↦ by simp)
      (fun k hk ih hik ↦ by
        rw [planeSuffixProd_of_lt Q hk, ← Matrix.mulVec_mulVec,
          planeOrthogonal_mulVec_of_ne ⟨k, by omega⟩ (show k + 1 < n by omega) (Q ⟨k, hk⟩) _
            (Fin.ne_of_val_ne (show (i : ℕ) ≠ k by omega))
            (Fin.ne_of_val_ne (show (i : ℕ) ≠ k + 1 by omega)), ih (by omega)]) s (by omega) hi

private lemma planeSuffixProd_apply_of_col_lt {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (s : ℕ) (i : Fin n) {j : Fin n} (hj : (j : ℕ) < s) :
    planeSuffixProd Q s i j = if i = j then 1 else 0 := by
  by_cases hs : n - 1 ≤ s
  · simp [planeSuffixProd_of_ge Q hs, Matrix.one_apply]
  · refine suffix_induction (m := n - 1)
      (fun t ↦ ∀ i' : Fin n, (j : ℕ) < t → planeSuffixProd Q t i' j = if i' = j then 1 else 0)
      (fun _ _ ↦ by simp [Matrix.one_apply])
      (fun k hk ih i' hjk ↦ by
        rw [planeSuffixProd_of_lt Q hk]
        let k0 : Fin n := ⟨k, by omega⟩; let k1 : Fin n := ⟨k + 1, by omega⟩
        have h0 : k0 ≠ j := Fin.ne_of_val_ne (show k ≠ (j : ℕ) by omega)
        have h1 : k1 ≠ j := Fin.ne_of_val_ne (show k + 1 ≠ (j : ℕ) by omega)
        by_cases hi0 : i' = k0
        · subst hi0; rw [planeOrthogonal_mul_apply_self, ih k0 (by omega), ih k1 (by omega)]
          simp [h0, h1]
        · by_cases hi1 : i' = k1
          · subst hi1; rw [planeOrthogonal_mul_apply_succ, ih k0 (by omega), ih k1 (by omega)]
            simp [h0, h1]
          · rw [planeOrthogonal_mul_apply_of_ne k0 (show k + 1 < n by omega) (Q ⟨k, hk⟩) _ hi0 hi1,
              ih i' (by omega)]) s (by omega) i hj

private lemma mul_planeSuffixProd_transpose_eq_zero {n : ℕ}
    (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) {L : Matrix (Fin n) (Fin n) ℂ}
    (hL : L.IsLowerTriangular) {s : ℕ} (hs : s ≤ n - 1) {i j : Fin n}
    (hij : (i : ℕ) + 1 < (j : ℕ) ∨ ((i : ℕ) < (j : ℕ) ∧ (j : ℕ) ≤ s)) :
    (L * (planeSuffixProd Q s)ᵀ) i j = 0 := by
  refine suffix_induction (m := n - 1)
    (fun t ↦ ∀ a b : Fin n, ((a : ℕ) + 1 < (b : ℕ) ∨ ((a : ℕ) < (b : ℕ) ∧ (b : ℕ) ≤ t)) →
      (L * (planeSuffixProd Q t)ᵀ) a b = 0)
    (fun a b hab ↦ by
      rw [planeSuffixProd_of_ge Q le_rfl, Matrix.transpose_one, Matrix.mul_one]
      have hab_nat : (a : ℕ) < (b : ℕ) := by omega
      exact hL (Fin.lt_def.mpr hab_nat)) ?_ s hs i j hij
  intro k hk ih a b hab
  rw [planeSuffixProd_of_lt Q hk, Matrix.transpose_mul, ← Matrix.mul_assoc]
  let k0 : Fin n := ⟨k, by omega⟩; let k1 : Fin n := ⟨k + 1, by omega⟩
  by_cases hb0 : b = k0
  · have hbval : (b : ℕ) = k := congr_arg Fin.val hb0
    have hak : (a : ℕ) < k := by omega
    rw [hb0, mul_planeOrthogonal_transpose_apply_self,
      ih a k0 (Or.inr ⟨hak, show k ≤ k + 1 by omega⟩),
      ih a k1 (Or.inl (show (a : ℕ) + 1 < k + 1 by omega))]; ring
  · by_cases hb1 : b = k1
    · have hbval : (b : ℕ) = k + 1 := congr_arg Fin.val hb1
      have hak : (a : ℕ) < k := by omega
      rw [hb1, mul_planeOrthogonal_transpose_apply_succ,
        ih a k0 (Or.inr ⟨hak, show k ≤ k + 1 by omega⟩),
        ih a k1 (Or.inl (show (a : ℕ) + 1 < k + 1 by omega))]; ring
    · have hb_ne0 : (b : ℕ) ≠ k := fun hv ↦ hb0 (Fin.ext hv)
      rw [mul_planeOrthogonal_transpose_apply_of_ne k0 (show k + 1 < n by omega)
        (Q ⟨k, hk⟩) _ a hb0 hb1]
      exact ih a b (by omega)

/-- For every $2 \times 2$ family $Q$ and lower triangular $L \in \mathbb{C}^{n \times n}$,
$L (U_0 U_1 \cdots U_{n-2})^T$ is lower Hessenberg. -/
theorem isLowerHessenberg_mul_planeProduct_transpose {n : ℕ}
    (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) {L : Matrix (Fin n) (Fin n) ℂ}
    (hL : L.IsLowerTriangular) : (L * (planeProduct Q)ᵀ).IsLowerHessenberg := by
  rw [isLowerHessenberg_iff, planeProduct_def]
  exact fun _ _ hij ↦ mul_planeSuffixProd_transpose_eq_zero Q hL (Nat.zero_le _) (Or.inl hij)

/-- Sub-subdiagonal right-invariance: for $2 \le s < n$, right-multiplying any matrix $B$ by
`(planeSuffixProd Q s)ᵀ` leaves entry $(s, s-2)$ unchanged. -/
theorem subsubdiag_mul_planeSuffixProd_transpose_eq {n : ℕ}
    (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    {s : ℕ} (hs2 : 2 ≤ s) (hsn : s < n) :
    (B * (planeSuffixProd Q s)ᵀ) ⟨s, hsn⟩ ⟨s - 2, by omega⟩ =
      B ⟨s, hsn⟩ ⟨s - 2, by omega⟩ :=
  mul_planeSuffixProd_transpose_apply_of_lt Q s B ⟨s, hsn⟩ (show s - 2 < s by omega)

/-- Sub-subdiagonal inference formula: letting $V_s = \mathrm{planeSuffixProd}\, Q\, s$,
$A = \mathrm{symmFromGenerators}\, d\, \beta\, p\, q$, $B^{(s)} = V_s A$, $p^{(s)} = V_s p$, and
$\tilde{q}^{(s)} = V_s q$, entry $(s, s-2)$ of $B^{(s)}$ ($2 \le s < n$) equals
$-\tilde{q}^{(s)}_s p^{(s)}_{s-2}$. -/
theorem subsubdiag_planeSuffixProd_mul_eq {n : ℕ}
    (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ)
    {s : ℕ} (hs2 : 2 ≤ s) (hsn : s < n) :
    let V := planeSuffixProd Q s
    let B := V * symmFromGenerators d β p q
    B ⟨s, hsn⟩ ⟨s - 2, by omega⟩ = -(V *ᵥ q) ⟨s, hsn⟩ * (V *ᵥ p) ⟨s - 2, by omega⟩ := by
  intro V B
  let A : Matrix (Fin n) (Fin n) ℂ := symmFromGenerators d β p q
  let C : Matrix (Fin n) (Fin n) ℂ := A + vecMulVec p q
  let idxS : Fin n := ⟨s, hsn⟩
  let idxSm2 : Fin n := ⟨s - 2, by omega⟩
  have hT : (V * A * Vᵀ)ᵀ = V * A * Vᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_symmFromGenerators d β p q).eq, Matrix.mul_assoc]
  have hsymm_entry : (V * A * Vᵀ) idxS idxSm2 = (V * A * Vᵀ) idxSm2 idxS := by
    simpa [Matrix.transpose_apply] using
      congr_arg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M idxSm2 idxS) hT
  have hCzero : (V * C * Vᵀ) idxSm2 idxS = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [planeSuffixProd_mul_apply_of_lt Q s C (show s - 2 < s by omega) l, Matrix.transpose_apply]
    by_cases hls : (l : ℕ) < s
    · have hne : idxS ≠ l := Fin.ne_of_val_ne (show s ≠ (l : ℕ) by omega)
      have hV : planeSuffixProd Q s idxS l = 0 := by
        rw [planeSuffixProd_apply_of_col_lt Q s idxS hls, ite_eq_right hne]
      change C idxSm2 l * planeSuffixProd Q s idxS l = 0
      rw [hV, mul_zero]
    · have hC : C idxSm2 l = 0 := by
        dsimp only [C, A]
        exact symmFromGenerators_add_vecMulVec_apply_gt d β p q
          (i := idxSm2) (j := l) (show (s - 2) + 1 < (l : ℕ) by omega)
      rw [hC, zero_mul]
  have hdecomp : V * C * Vᵀ = V * A * Vᵀ + vecMulVec (V *ᵥ p) (V *ᵥ q) := by
    change V * (A + vecMulVec p q) * Vᵀ = V * A * Vᵀ + vecMulVec (V *ᵥ p) (V *ᵥ q)
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      Matrix.vecMul_transpose]
  have hsum : (V * A * Vᵀ) idxSm2 idxS + (V *ᵥ p) idxSm2 * (V *ᵥ q) idxS = 0 := by
    rwa [hdecomp, Matrix.add_apply, Matrix.vecMulVec_apply] at hCzero
  calc B idxS idxSm2 = (V * A * Vᵀ) idxS idxSm2 :=
        (subsubdiag_mul_planeSuffixProd_transpose_eq Q B hs2 hsn).symm
    _ = (V * A * Vᵀ) idxSm2 idxS := hsymm_entry
    _ = -((V *ᵥ p) idxSm2 * (V *ᵥ q) idxS) := eq_neg_of_add_eq_zero_left hsum
    _ = -(V *ᵥ q) idxS * (V *ᵥ p) idxSm2 := by ring


end Matrix

end
