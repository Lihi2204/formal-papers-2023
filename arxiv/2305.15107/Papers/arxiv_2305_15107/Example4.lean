module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven-Erik Ekström, David Meadon, "On the
   eigenvalues of Toeplitz matrices with two off-diagonals", arXiv:2305.15107,
   https://arxiv.org/abs/2305.15107. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15107.SpectralSplits

/-!
# Example 4: `{r, s} = {3, 5}` and `B_3^{231,38,39}` (Subsections 3.4–3.5)

Formalization of Subsection 3.4 (`main.tex:736-953`) and `B_3^{231,38,39}` (`main.tex:987-996`) of
Ekström–Meadon (`arXiv:2305.15107`): `example4_permOrder`, `example4_rawMP_and_matrixMP`,
algebraic corner perturbation formulas for all even `m ≥ 9` (`example4_rawBMatrix_corner_mod6/7`,
`example4_cornerPerturbationR_mod6/7`), concrete `10 × 10`, `4 × 4`, `5 × 5` matrices
(`example4_matrices_86_87`, `example4_matrices_38_39_46_47`), and `section35_B_3_231_38_39`.

Errata note: `main.tex:824,826` prints `(T_{10}^ᵀ(e^{-iθ}c(θ)))⁻¹`, whereas
`\eqref{eq:realEigMatCode}` (`rawBMatrix 87 3 5`) uses `upperBidiagInv 10` (`main.tex:829-842`).
-/

public section

namespace Papers.arxiv_2305_15107

open Matrix

/-! ### 1. Permutation and Exponent Matrices for `{r, s} = {3, 5}` -/

/-- Column permutation `p_perm` for `{r, s} = {3, 5}` (`main.tex:769`): `τ = 5 % 3 = 2`,
giving 0-indexed `[1, 0, 2]` (1-indexed `(2, 1, 3)`). -/
theorem example4_permOrder :
    5 % 3 = 2 ∧ List.ofFn (permOrder 3 5) = ([1, 0, 2] : List (Fin 3)) ∧
      permOrder 3 5 = ![1, 0, 2] :=
  ⟨by decide, by decide, funext fun k ↦ by fin_cases k <;> decide⟩

/-- Unpermuted `8 × 3` matrices `ℳ_raw, 𝒫_raw` (`main.tex:741-767`) and permuted matrices
`matrixM 3 5`, `matrixP 3 5` (`main.tex:771-797`). -/
theorem example4_rawMP_and_matrixMP :
    let mArray : List ℤ := (List.range 8).flatMap fun x ↦ List.replicate 3 ((x + 1 : ℕ) : ℤ)
    let pArray : List ℤ := (List.range 7).flatMap fun x ↦ List.replicate 3 ((x : ℤ) - 1)
    appendixRectToeplitz 8 3 ((mArray.drop 2).take 8) (List.replicate 3 1) =
        !![1, 1, 1; 2, 1, 1; 2, 2, 1; 2, 2, 2; 3, 2, 2; 3, 3, 2; 3, 3, 3; 4, 3, 3] ∧
      appendixRectToeplitz 8 3 (((pArray.drop 1).take 8).reverse) ((pArray.drop 8).take 3) =
        !![1, 2, 2; 1, 1, 2; 1, 1, 1; 0, 1, 1; 0, 0, 1; 0, 0, 0; -1, 0, 0; -1, -1, 0] ∧
      matrixM 3 5 =
        !![1, 1, 1; 1, 2, 1; 2, 2, 1; 2, 2, 2; 2, 3, 2; 3, 3, 2; 3, 3, 3; 3, 4, 3] ∧
      matrixP 3 5 =
        !![2, 1, 2; 1, 1, 2; 1, 1, 1; 1, 0, 1; 0, 0, 1; 0, 0, 0; 0, -1, 0; -1, -1, 0] := by
  dsimp only
  have hmp := appendixConstructMP_eq (r := 3) (s := 5) (by omega) (by omega)
  rw [appendixConstructMP_def] at hmp
  rcases Prod.ext_iff.mp hmp with ⟨hm, hp⟩; dsimp only at hm hp; refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; rw [appendixRectToeplitz_apply]; fin_cases i <;> fin_cases j <;> decide
  · ext i j; rw [appendixRectToeplitz_apply]; fin_cases i <;> fin_cases j <;> decide
  · rw [← hm, example4_permOrder.2.2]; ext i k
    simp only [of_apply, appendixRectToeplitz_apply]; fin_cases i <;> fin_cases k <;> decide
  · rw [← hp, example4_permOrder.2.2]; ext i k
    simp only [of_apply, appendixRectToeplitz_apply]; fin_cases i <;> fin_cases k <;> decide

/-! ### 2. Algebraic Corner Perturbation Identities and Closed Forms -/

private def shiftBinomInt (d : ℕ) (k : ℤ) : ℤ :=
  if -1 ≤ k ∧ k < (d : ℤ) then (Nat.choose d (k + 1).toNat : ℤ) else 0

private lemma toeplitz_shiftBinom_one_apply (m : ℕ) (i j : Fin m) :
    toeplitz m (shiftBinomialCoeff 1 (R := ℤ)) i j =
      if i.1 = j.1 ∨ i.1 + 1 = j.1 then 1 else 0 := by
  rw [toeplitz_apply, shiftBinomialCoeff_def]; split_ifs <;> try omega
  rcases show (i : ℤ) - j = 0 ∨ (i : ℤ) - j = -1 by omega with h | h <;> simp [h]

private lemma toeplitz_shiftBinom_one_mul_vec {m : ℕ} (v : Fin m → ℤ) (i : Fin m) :
    ∑ k : Fin m, toeplitz m (shiftBinomialCoeff 1 (R := ℤ)) i k * v k =
      v i + if h : i.1 + 1 < m then v ⟨i.1 + 1, h⟩ else 0 := by
  by_cases hi : i.1 + 1 < m
  · rw [dite_eq_left hi]; let k₁ : Fin m := ⟨i.1 + 1, hi⟩
    have hterm (k : Fin m) : toeplitz m (shiftBinomialCoeff 1 (R := ℤ)) i k * v k =
        (if k = i then v i else 0) + (if k = k₁ then v k₁ else 0) := by
      rw [toeplitz_shiftBinom_one_apply]
      by_cases h1 : k = i
      · subst h1; simp [show k ≠ k₁ from Fin.ne_of_val_ne (by dsimp [k₁]; omega)]
      by_cases h2 : k = k₁; · subst h2; simp [h1, show i.1 + 1 = k₁.1 from rfl]
      have := Fin.val_ne_of_ne h1; have := Fin.val_ne_of_ne h2
      simp [h1, h2, show ¬(i.1 = k.1 ∨ i.1 + 1 = k.1) by dsimp [k₁] at *; omega]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl
  · rw [dite_eq_right hi, add_zero, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro k _ hk; rw [toeplitz_shiftBinom_one_apply]
      simp [show ¬(i.1 = k.1 ∨ i.1 + 1 = k.1) by have := Fin.val_ne_of_ne hk; omega]

private lemma vec_mul_toeplitz_shiftBinom_one {m : ℕ} (v : Fin m → ℤ) (j : Fin m) :
    ∑ k : Fin m, v k * toeplitz m (shiftBinomialCoeff 1 (R := ℤ)) k j =
      (if h : 0 < j.1 then v ⟨j.1 - 1, by omega⟩ else 0) + v j := by
  by_cases hj : 0 < j.1
  · rw [dite_eq_left hj]; let j₀ : Fin m := ⟨j.1 - 1, by omega⟩
    have hterm (k : Fin m) : v k * toeplitz m (shiftBinomialCoeff 1 (R := ℤ)) k j =
        (if k = j₀ then v j₀ else 0) + (if k = j then v j else 0) := by
      rw [toeplitz_shiftBinom_one_apply]
      by_cases h1 : k = j
      · subst h1; simp [show k ≠ j₀ from Fin.ne_of_val_ne (by dsimp [j₀]; omega)]
      by_cases h2 : k = j₀; · subst h2; simp [h1, show j₀.1 + 1 = j.1 by dsimp [j₀]; omega]
      have := Fin.val_ne_of_ne h1; have := Fin.val_ne_of_ne h2
      simp [h1, h2, show ¬(k.1 = j.1 ∨ k.1 + 1 = j.1) by dsimp [j₀] at *; omega]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl
  · rw [dite_eq_right hj, zero_add, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp
    · intro k _ hk; rw [toeplitz_shiftBinom_one_apply]
      simp [show ¬(k.1 = j.1 ∨ k.1 + 1 = j.1) by have := Fin.val_ne_of_ne hk; omega]

private lemma toeplitz_shiftBinomial_one_mul_upperBidiagInv (m : ℕ) :
    toeplitz m (shiftBinomialCoeff 1 (R := ℤ)) * upperBidiagInv m = 1 := by
  ext i j; rw [Matrix.mul_apply, toeplitz_shiftBinom_one_mul_vec]
  rcases lt_trichotomy i.1 j.1 with hij | hij | hij
  · have hi : i.1 + 1 < m := by have := j.isLt; omega
    rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega)), dite_eq_left hi,
      upperBidiagInv_apply, upperBidiagInv_apply]
    simp [show i.1 ≤ j.1 by omega, show i.1 + 1 ≤ j.1 by omega,
      show j.1 - i.1 = (j.1 - (i.1 + 1)) + 1 by omega, pow_succ]
  · have h : i = j := Fin.ext hij; subst h
    rw [Matrix.one_apply_eq]; split_ifs <;> simp [upperBidiagInv_apply]
  · rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega))]
    split_ifs <;> simp [upperBidiagInv_apply,
      show ¬i.1 ≤ j.1 by omega, show ¬i.1 + 1 ≤ j.1 by omega]

private lemma shiftBinomialCoeff_succ (d : ℕ) (t : ℤ) :
    shiftBinomialCoeff d (R := ℤ) (t - 1) + shiftBinomialCoeff d (R := ℤ) t =
      shiftBinomialCoeff (d + 1) (R := ℤ) t := by
  simp only [shiftBinomialCoeff_def]; split_ifs with h1 h2 h3 h4 h5 h6 <;> try omega
  · rw [show (t - 1 + 1).toNat = t.toNat by omega,
      show (t + 1).toNat = t.toNat + 1 by omega, Nat.choose_succ_succ']; push_cast; ring
  · rw [show t = d by omega]; simp [show ((d : ℤ) + 1).toNat = d + 1 by omega]
  · rw [show t = -1 by omega]; simp

/-- Exact product formula `(T_m(d))ᵀ * T_m(1) = (T_m(d + 1))ᵀ - E_{0,0}`. -/
theorem toeplitz_shiftBinomial_transpose_mul_one (m d : ℕ) :
    (toeplitz m (shiftBinomialCoeff d (R := ℤ)))ᵀ * toeplitz m (shiftBinomialCoeff 1 (R := ℤ)) =
      (toeplitz m (shiftBinomialCoeff (d + 1) (R := ℤ)))ᵀ -
        Matrix.of fun i j : Fin m ↦ if i.1 = 0 ∧ j.1 = 0 then (1 : ℤ) else 0 := by
  ext i j
  rw [Matrix.mul_apply, vec_mul_toeplitz_shiftBinom_one, Matrix.sub_apply, Matrix.of_apply,
    transpose_apply, toeplitz_apply]
  by_cases hj : 0 < j.1
  · rw [dite_eq_left hj, transpose_apply, transpose_apply, toeplitz_apply, toeplitz_apply,
      ite_eq_right_iff.mpr (by intro h; omega), sub_zero, Fin.val_mk,
      show (((j.1 - 1 : ℕ) : ℤ) - i) = ((j : ℤ) - i) - 1 by omega]
    exact shiftBinomialCoeff_succ d ((j : ℤ) - i)
  · rw [dite_eq_right hj, zero_add, transpose_apply, toeplitz_apply]
    by_cases hi0 : i.1 = 0
    · rw [show (j : ℤ) - i = 0 by omega, hi0, show j.1 = 0 by omega]; simp
    simp only [hi0, false_and, ite_false, sub_zero]
    by_cases hi1 : i.1 = 1; · rw [show (j : ℤ) - i = -1 by omega]; simp
    rw [shiftBinomialCoeff_def, shiftBinomialCoeff_def,
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

/-- Exact inverse-step identity for `1 ≤ m`:
`(T_m(d + 1))ᵀ * upperBidiagInv m = (T_m(d))ᵀ + R₀`, where `R₀ i j = if i.1 = 0 then (-1)^j.1
else 0`. -/
theorem toeplitz_shiftBinomial_succ_transpose_mul_upperBidiagInv (m d : ℕ) (hm : 1 ≤ m) :
    (toeplitz m (shiftBinomialCoeff (d + 1) (R := ℤ)))ᵀ * upperBidiagInv m =
      (toeplitz m (shiftBinomialCoeff d (R := ℤ)))ᵀ +
        Matrix.of fun i j : Fin m ↦ if i.1 = 0 then (-1 : ℤ) ^ j.1 else 0 := by
  have h2 := sub_eq_iff_eq_add.mp (toeplitz_shiftBinomial_transpose_mul_one m d).symm
  rw [h2, Matrix.add_mul, Matrix.mul_assoc, toeplitz_shiftBinomial_one_mul_upperBidiagInv,
    Matrix.mul_one]; congr 1; ext i j
  rw [Matrix.mul_apply, of_apply, Finset.sum_eq_single_of_mem ⟨0, hm⟩ (Finset.mem_univ _)]
  · rw [of_apply, upperBidiagInv_apply]; by_cases hi0 : i.1 = 0 <;> simp [hi0]
  · intro k _ hk0; rw [of_apply]; simp [show k.1 ≠ 0 from Fin.val_ne_of_ne hk0]

private lemma transpose_toeplitz_shiftBinomial_upper_band (m d : ℕ) (hd : 1 ≤ d) (i j : Fin m)
    (h : (toeplitz m (shiftBinomialCoeff d (R := ℤ)))ᵀ i j ≠ 0) : j.1 ≤ i.1 + (d - 1) := by
  rw [transpose_apply, toeplitz_apply, shiftBinomialCoeff_def] at h; split_ifs at h <;> omega

private lemma mul_upper_band {m a b : ℕ} {A B : Matrix (Fin m) (Fin m) ℤ}
    (hA : ∀ i j : Fin m, A i j ≠ 0 → j.1 ≤ i.1 + a)
    (hB : ∀ i j : Fin m, B i j ≠ 0 → j.1 ≤ i.1 + b) :
    ∀ i j : Fin m, (A * B) i j ≠ 0 → j.1 ≤ i.1 + (a + b) := by
  intro i j hij; rw [Matrix.mul_apply] at hij; by_contra hgt
  exact hij (Finset.sum_eq_zero fun k _ ↦ by
    by_cases h1 : A i k = 0; · simp [h1]
    by_cases h2 : B k j = 0; · simp [h2]
    have := hA i k h1; have := hB k j h2; omega)

private lemma upper_band3 {m a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    {i j : Fin m} (hij : i.1 + ((a - 1) + (b - 1) + (c - 1)) < j.1) :
    ((toeplitz m (shiftBinomialCoeff a (R := ℤ)))ᵀ *
      (toeplitz m (shiftBinomialCoeff b (R := ℤ)))ᵀ *
      (toeplitz m (shiftBinomialCoeff c (R := ℤ)))ᵀ) i j = 0 := by
  by_contra hne
  have := mul_upper_band (mul_upper_band (transpose_toeplitz_shiftBinomial_upper_band m a ha)
    (transpose_toeplitz_shiftBinomial_upper_band m b hb))
    (transpose_toeplitz_shiftBinomial_upper_band m c hc) i j hne; omega

private def cornerR0 (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j : Fin m ↦ if i.1 = 0 then (-1 : ℤ) ^ j.1 else 0

private lemma cornerR0_mul_self (m : ℕ) (hm : 1 ≤ m) : cornerR0 m * cornerR0 m = cornerR0 m := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem ⟨0, hm⟩ (Finset.mem_univ _)]
  · by_cases hi0 : i.1 = 0 <;> simp [cornerR0, hi0]
  · intro k _ hk0; simp [cornerR0, show k.1 ≠ 0 from Fin.val_ne_of_ne hk0]

private lemma inv_step (m d : ℕ) (hm : 1 ≤ m) :
    (toeplitz m (shiftBinomialCoeff (d + 1) (R := ℤ)))ᵀ * upperBidiagInv m =
      (toeplitz m (shiftBinomialCoeff d (R := ℤ)))ᵀ + cornerR0 m :=
  toeplitz_shiftBinomial_succ_transpose_mul_upperBidiagInv m d hm

private lemma transpose_toeplitz_shiftBinom_apply (m d : ℕ) (k j : Fin m) :
    (toeplitz m (shiftBinomialCoeff d (R := ℤ)))ᵀ k j = shiftBinomInt d ((j : ℤ) - k) := by
  rw [transpose_apply, toeplitz_apply, shiftBinomialCoeff_def, shiftBinomInt]

private lemma altSum_transpose_toeplitz1 {m : ℕ} (hm : 2 ≤ m) (heven : m % 2 = 0) (j : Fin m) :
    ∑ k : Fin m, (-1 : ℤ) ^ k.1 * (toeplitz m (shiftBinomialCoeff 1 (R := ℤ)))ᵀ k j =
      if j.1 = m - 1 then -1 else 0 := by
  simp_rw [transpose_apply, mul_comm ((-1 : ℤ) ^ _) _]; rw [toeplitz_shiftBinom_one_mul_vec]
  by_cases hj : j.1 + 1 < m
  · rw [dite_eq_left hj, ite_eq_right_iff.mpr (by intro h; omega), pow_succ]; ring
  · have hjm : j.1 = m - 1 := by have := j.isLt; omega
    obtain ⟨q, hq⟩ : ∃ q : ℕ, m = 2 * q + 2 := ⟨m / 2 - 1, by omega⟩
    rw [dite_eq_right hj, add_zero, ite_eq_left_iff.mpr (fun h ↦ absurd hjm h),
      show j.1 = 2 * q + 1 by omega, pow_add, pow_mul]; norm_num

private lemma altSum_transpose_toeplitz_step {m d : ℕ} (hd : 1 ≤ d)
    (ih : ∀ a : Fin m, d - 1 ≤ a.1 →
      ∑ k : Fin m, (-1 : ℤ) ^ k.1 * (toeplitz m (shiftBinomialCoeff d (R := ℤ)))ᵀ k a =
        if a.1 = m - 1 then -1 else 0)
    {j : Fin m} (hj : d ≤ j.1) :
    ∑ k : Fin m, (-1 : ℤ) ^ k.1 * (toeplitz m (shiftBinomialCoeff (d + 1) (R := ℤ)))ᵀ k j =
      if j.1 = m - 1 then -1 else 0 := by
  have hmat := sub_eq_iff_eq_add.mp (toeplitz_shiftBinomial_transpose_mul_one m d).symm
  have h1 (k : Fin m) : (toeplitz m (shiftBinomialCoeff (d + 1) (R := ℤ)))ᵀ k j =
      ∑ a : Fin m, (toeplitz m (shiftBinomialCoeff d (R := ℤ)))ᵀ k a *
        toeplitz m (shiftBinomialCoeff 1 (R := ℤ)) a j := by
    simpa [Matrix.mul_apply, show j.1 ≠ 0 by omega] using congrFun (congrFun hmat k) j
  simp_rw [h1, Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [← mul_assoc, ← Finset.sum_mul]
  rw [vec_mul_toeplitz_shiftBinom_one, dite_eq_left (by omega : 0 < j.1),
    ih ⟨j.1 - 1, by omega⟩ (by dsimp; omega), ih j (by omega)]
  have := j.isLt; simp [show j.1 - 1 ≠ m - 1 by omega]

private lemma altSum_transpose_toeplitz3_of_ge2 {m : ℕ} (hm : 3 ≤ m) (heven : m % 2 = 0)
    {j : Fin m} (hj2 : 2 ≤ j.1) :
    ∑ k : Fin m, (-1 : ℤ) ^ k.1 * (toeplitz m (shiftBinomialCoeff 3 (R := ℤ)))ᵀ k j =
      if j.1 = m - 1 then -1 else 0 :=
  altSum_transpose_toeplitz_step (d := 2) (by omega)
    (fun a ha ↦ altSum_transpose_toeplitz_step (d := 1) (by omega)
      (fun b _ ↦ altSum_transpose_toeplitz1 (by omega) heven b) ha) hj2

private lemma mul_cornerR0_mul_entry {m d : ℕ} (hm : 1 ≤ m) (i j : Fin m) :
    ((toeplitz m (shiftBinomialCoeff d (R := ℤ)))ᵀ * cornerR0 m *
        (toeplitz m (shiftBinomialCoeff 3 (R := ℤ)))ᵀ) i j =
      shiftBinomialCoeff d (R := ℤ) (-(i : ℤ)) *
        ∑ k : Fin m, (-1 : ℤ) ^ k.1 * (toeplitz m (shiftBinomialCoeff 3 (R := ℤ)))ᵀ k j := by
  rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem ⟨0, hm⟩ (Finset.mem_univ _)]
  · simp [cornerR0, transpose_apply, toeplitz_apply, mul_assoc]
  · intro a _ ha0; simp [cornerR0, show a.1 ≠ 0 from Fin.val_ne_of_ne ha0]

private lemma cornerR0_mul_transpose3_sq_entry {m : ℕ} (hm : 9 ≤ m) (heven : m % 2 = 0)
    {i j : Fin m} (hm2 : m - 2 ≤ j.1) :
    (cornerR0 m * (toeplitz m (shiftBinomialCoeff 3 (R := ℤ)))ᵀ *
        (toeplitz m (shiftBinomialCoeff 3 (R := ℤ)))ᵀ) i j =
      if i.1 = 0 then (if j.1 = m - 2 then -1 else -3) else 0 := by
  rw [Matrix.mul_apply]; by_cases hi0 : i.1 = 0
  · have hrow (k : Fin m) : (cornerR0 m * (toeplitz m (shiftBinomialCoeff 3 (R := ℤ)))ᵀ) i k =
        ∑ a : Fin m, (-1 : ℤ) ^ a.1 * (toeplitz m (shiftBinomialCoeff 3 (R := ℤ)))ᵀ a k := by
      rw [Matrix.mul_apply]; simp [cornerR0, hi0]
    simp_rw [hrow, hi0, ite_true]; rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
    · rw [altSum_transpose_toeplitz3_of_ge2 (by omega) heven (by dsimp; omega),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), neg_one_mul,
        transpose_toeplitz_shiftBinom_apply]
      have hj := j.isLt
      by_cases hjm2 : j.1 = m - 2
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjm2 h),
          show (j : ℤ) - (⟨m - 1, by omega⟩ : Fin m) = -1 by dsimp; omega]; decide
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjm2),
          show (j : ℤ) - (⟨m - 1, by omega⟩ : Fin m) = 0 by dsimp; omega]; decide
    · intro k _ hkne
      by_cases hT : (toeplitz m (shiftBinomialCoeff 3 (R := ℤ)))ᵀ k j = 0
      · rw [hT, mul_zero]
      · have := transpose_toeplitz_shiftBinomial_upper_band m 3 (by omega) k j hT
        have hklt : k.1 ≠ m - 1 := fun h ↦ hkne (Fin.ext (by dsimp; omega))
        rw [altSum_transpose_toeplitz3_of_ge2 (by omega) heven (by omega),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hklt), zero_mul]
    · simp
  · simp [hi0, Matrix.mul_apply, cornerR0]

private lemma rawBMatrix_3_5_prod (n : ℕ) (β : Fin 8) (hβ : n % 8 = β.1) :
    rawBMatrix n 3 5 =
      ((toeplitz (nSigma n 3 5) (shiftBinomialCoeff (matrixM 3 5 β 0).toNat (R := ℤ)))ᵀ *
        toeplitzTwoOffDiagFactor (nSigma n 3 5) 1 (matrixP 3 5 β 0)) *
      ((toeplitz (nSigma n 3 5) (shiftBinomialCoeff (matrixM 3 5 β 1).toNat (R := ℤ)))ᵀ *
        toeplitzTwoOffDiagFactor (nSigma n 3 5) 1 (matrixP 3 5 β 1)) *
      ((toeplitz (nSigma n 3 5) (shiftBinomialCoeff (matrixM 3 5 β 2).toNat (R := ℤ)))ᵀ *
        toeplitzTwoOffDiagFactor (nSigma n 3 5) 1 (matrixP 3 5 β 2)) := by
  have hβlt : n % (3 + 5) < 3 + 5 := by omega
  rw [rawBMatrix_def, toeplitzTwoOffDiagRawBlock_def, dite_eq_left hβlt,
    show (⟨n % (3 + 5), hβlt⟩ : Fin (3 + 5)) = β from Fin.ext hβ, ← matrixM_def, ← matrixP_def]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, List.prod_cons, List.prod_nil, Matrix.mul_one, Matrix.mul_assoc]; rfl

private lemma rawBMatrix_mod6_eq_prod (m : ℕ) :
    rawBMatrix (8 * m + 6) 3 5 =
      (toeplitz (nSigma (8 * m + 6) 3 5) (shiftBinomialCoeff 3 (R := ℤ)))ᵀ *
        ((toeplitz (nSigma (8 * m + 6) 3 5) (shiftBinomialCoeff 3 (R := ℤ)))ᵀ *
          upperBidiagInv (nSigma (8 * m + 6) 3 5)) *
        (toeplitz (nSigma (8 * m + 6) 3 5) (shiftBinomialCoeff 3 (R := ℤ)))ᵀ := by
  rw [rawBMatrix_3_5_prod (8 * m + 6) ⟨6, by omega⟩ (by dsimp only; omega),
    example4_rawMP_and_matrixMP.2.2.1, example4_rawMP_and_matrixMP.2.2.2]
  simp [toeplitzTwoOffDiagFactor_def, Matrix.mul_assoc]

private lemma rawBMatrix_mod7_eq_prod (m : ℕ) :
    rawBMatrix (8 * m + 7) 3 5 =
      ((toeplitz (nSigma (8 * m + 7) 3 5) (shiftBinomialCoeff 3 (R := ℤ)))ᵀ *
          upperBidiagInv (nSigma (8 * m + 7) 3 5)) *
        ((toeplitz (nSigma (8 * m + 7) 3 5) (shiftBinomialCoeff 4 (R := ℤ)))ᵀ *
          upperBidiagInv (nSigma (8 * m + 7) 3 5)) *
        (toeplitz (nSigma (8 * m + 7) 3 5) (shiftBinomialCoeff 3 (R := ℤ)))ᵀ := by
  rw [rawBMatrix_3_5_prod (8 * m + 7) ⟨7, by omega⟩ (by dsimp only; omega),
    example4_rawMP_and_matrixMP.2.2.1, example4_rawMP_and_matrixMP.2.2.2]
  simp [toeplitzTwoOffDiagFactor_def, Matrix.mul_assoc]

private lemma corner_mod6_mat (m : ℕ) (hm : 9 ≤ m) (heven : m % 2 = 0) (i j : Fin m)
    (hi : i.1 < 2) (hj : m - 2 ≤ j.1) :
    ((toeplitz m (shiftBinomialCoeff 3 (R := ℤ)))ᵀ *
        ((toeplitz m (shiftBinomialCoeff 3 (R := ℤ)))ᵀ * upperBidiagInv m) *
        (toeplitz m (shiftBinomialCoeff 3 (R := ℤ)))ᵀ) i j =
      if i.1 = 0 ∧ j.1 = m - 1 then -3 else if i.1 = 1 ∧ j.1 = m - 1 then -1 else 0 := by
  rw [inv_step m 2 (by omega), Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
    upper_band3 (a := 3) (b := 2) (c := 3) (by omega) (by omega) (by omega) (by omega),
    zero_add, mul_cornerR0_mul_entry (by omega) i j,
    altSum_transpose_toeplitz3_of_ge2 (by omega) heven (by omega)]
  rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi0 | hi1
  · rw [show (-(i : ℤ)) = 0 by omega, shiftBinomialCoeff_zero]; split_ifs <;> omega
  · rw [show (-(i : ℤ)) = -1 by omega, shiftBinomialCoeff_neg_one]; split_ifs <;> omega

private lemma corner_mod7_mat (m : ℕ) (hm : 9 ≤ m) (heven : m % 2 = 0) (i j : Fin m)
    (hi : i.1 < 2) (hj : m - 2 ≤ j.1) :
    (((toeplitz m (shiftBinomialCoeff 3 (R := ℤ)))ᵀ * upperBidiagInv m) *
        ((toeplitz m (shiftBinomialCoeff 4 (R := ℤ)))ᵀ * upperBidiagInv m) *
        (toeplitz m (shiftBinomialCoeff 3 (R := ℤ)))ᵀ) i j =
      if i.1 = 0 then (if j.1 = m - 2 then -1 else -6)
      else if j.1 = m - 1 then -1 else 0 := by
  have hsum3 := altSum_transpose_toeplitz3_of_ge2 (m := m) (by omega) heven (j := j) (by omega)
  have hterm2 := mul_cornerR0_mul_entry (m := m) (d := 2) (by omega) i j; rw [hsum3] at hterm2
  have hterm4 : (cornerR0 m * cornerR0 m * (toeplitz m (shiftBinomialCoeff 3 (R := ℤ)))ᵀ) i j =
      if i.1 = 0 then (if j.1 = m - 1 then -1 else 0) else 0 := by
    rw [cornerR0_mul_self m (by omega), Matrix.mul_apply]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ite_true, cornerR0, Matrix.of_apply]; exact hsum3
    · simp [hi0, cornerR0]
  rw [inv_step m 2 (by omega), inv_step m 3 (by omega)]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply]
  rw [upper_band3 (a := 2) (b := 3) (c := 3) (by omega) (by omega) (by omega) (by omega),
    zero_add, hterm2, cornerR0_mul_transpose3_sq_entry hm heven hj, hterm4]
  rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi0 | hi1
  · rw [show (-(i : ℤ)) = 0 by omega, shiftBinomialCoeff_zero]
    by_cases hjm2 : j.1 = m - 2
    · simp only [hi0, hjm2, ite_true, ite_false, show m - 2 ≠ m - 1 by omega]; norm_num
    · have hjm1 : j.1 = m - 1 := by have := j.isLt; omega
      simp only [hi0, hjm1, ite_true, ite_false, show m - 1 ≠ m - 2 by omega]; norm_num
  · rw [show (-(i : ℤ)) = -1 by omega, shiftBinomialCoeff_neg_one]
    by_cases hjm1 : j.1 = m - 1 <;> simp [show i.1 ≠ 0 by omega, hjm1]

private lemma nSigma_3_5 (N : ℕ) : nSigma N 3 5 = (N - N % 8) / 8 := by
  rw [nSigma_def, betaSigma_def, sigmaParam_def]

private lemma nSigma_64 (β : ℕ) (hβ : β < 8) : nSigma (8 * 64 + β) 3 5 = 64 := by
  rw [nSigma_3_5]; omega

/-- Top-right `2 × 2` corner of `rawBMatrix (8 * m + 6) 3 5` equals `!![0, -3; 0, -1]` for
every even `m ≥ 9` (covering both `m = 10` and `mLarge = 64`). -/
theorem example4_rawBMatrix_corner_mod6 (m : ℕ) (hm : 9 ≤ m) (heven : m % 2 = 0)
    (i j : Fin (nSigma (8 * m + 6) 3 5)) (hi : i.1 < 2) (hj : m - 2 ≤ j.1) :
    rawBMatrix (8 * m + 6) 3 5 i j =
      if i.1 = 0 ∧ j.1 = m - 1 then -3 else if i.1 = 1 ∧ j.1 = m - 1 then -1 else 0 := by
  have hm_eq : nSigma (8 * m + 6) 3 5 = m := by rw [nSigma_3_5]; omega
  rw [rawBMatrix_mod6_eq_prod, corner_mod6_mat _ (by omega) (by omega) i j hi (by omega),
    show nSigma (8 * m + 6) 3 5 - 1 = m - 1 by omega]

/-- Top-right `2 × 2` corner of `rawBMatrix (8 * m + 7) 3 5` equals `!![-1, -6; 0, -1]` for
every even `m ≥ 9` (covering both `m = 10` and `mLarge = 64`). -/
theorem example4_rawBMatrix_corner_mod7 (m : ℕ) (hm : 9 ≤ m) (heven : m % 2 = 0)
    (i j : Fin (nSigma (8 * m + 7) 3 5)) (hi : i.1 < 2) (hj : m - 2 ≤ j.1) :
    rawBMatrix (8 * m + 7) 3 5 i j =
      if i.1 = 0 then (if j.1 = m - 2 then -1 else -6)
      else if j.1 = m - 1 then -1 else 0 := by
  have hm_eq : nSigma (8 * m + 7) 3 5 = m := by rw [nSigma_3_5]; omega
  rw [rawBMatrix_mod7_eq_prod, corner_mod7_mat _ (by omega) (by omega) i j hi (by omega),
    show nSigma (8 * m + 7) 3 5 - 2 = m - 2 by omega,
    show nSigma (8 * m + 7) 3 5 - 1 = m - 1 by omega]

private lemma cornerPerturbationR_apply_3_5 {n β : ℕ} (hβ : n % 8 = β) (hβ5 : 5 < β)
    (hm : 2 ≤ nSigma n 3 5) (i j : Fin (nSigma n 3 5)) :
    cornerPerturbationR n 3 5 i j =
      if _hi : i.1 < 2 ∧ nSigma n 3 5 - 2 ≤ j.1 then
        |rawBMatrix (8 * 64 + β) 3 5
          ⟨i.1, by rw [nSigma_64 β (hβ ▸ Nat.mod_lt n (by decide))]; have := i.isLt; omega⟩
          ⟨j.1 - (nSigma n 3 5 - 2) + 62,
            by rw [nSigma_64 β (hβ ▸ Nat.mod_lt n (by decide))]; have := j.isLt; omega⟩|
      else 0 := by
  have h8 : β < 8 := hβ ▸ Nat.mod_lt n (by decide)
  rw [cornerPerturbationR_def, dite_eq_left (by omega : 5 < n % (3 + 5) ∧ 0 < 3 + 5),
    Matrix.of_apply]
  let nL := (3 + 5) ^ 3 + n % (3 + 5); have hnL : nL = 8 * 64 + β := by dsimp [nL]; omega
  have hmin : min (3 - 1) (nSigma n 3 5) = 2 := by omega
  by_cases hi : i.1 < 2 ∧ nSigma n 3 5 - 2 ≤ j.1
  · have hj := j.isLt; have hmL : (nL - nL % (3 + 5)) / (3 + 5) = 64 := by dsimp [nL]; omega
    rw [dite_eq_left (by omega), dite_eq_left (by rw [hmL, hmin]; omega), dite_eq_left hi]
    have hraw : ∀ (N : ℕ) (hN : N = 8 * 64 + β) (a b : Fin ((N - N % (3 + 5)) / (3 + 5)))
        (a' b' : Fin (nSigma (8 * 64 + β) 3 5)), a.1 = a'.1 → b.1 = b'.1 →
        toeplitzTwoOffDiagRawBlock N 3 5 a b = rawBMatrix (8 * 64 + β) 3 5 a' b' := by
      rintro N rfl a b a' b' ha hb; rw [rawBMatrix_def]
      exact congrArg₂ (toeplitzTwoOffDiagRawBlock _ 3 5) (Fin.ext ha) (Fin.ext hb)
    congr 1; exact hraw nL hnL _ _ _ _ rfl (by dsimp only; rw [hmL, hmin])
  · rw [dite_eq_right (by omega), dite_eq_right hi]

/-- Closed-form corner perturbation `R_{n_σ}^{n,3,5}` for all `n` with `n % 8 = 6` and
`2 ≤ nSigma n 3 5`. -/
theorem example4_cornerPerturbationR_mod6 (n : ℕ) (hβ : n % 8 = 6) (hm : 2 ≤ nSigma n 3 5) :
    cornerPerturbationR n 3 5 =
      Matrix.of fun i j : Fin (nSigma n 3 5) ↦
        if j.1 = nSigma n 3 5 - 1 then (if i.1 = 0 then 3 else if i.1 = 1 then 1 else 0)
        else 0 := by
  ext i j; rw [cornerPerturbationR_apply_3_5 hβ (by omega) hm, Matrix.of_apply]; have hj := j.isLt
  by_cases hi : i.1 < 2 ∧ nSigma n 3 5 - 2 ≤ j.1
  · have hm64 := nSigma_64 6 (by decide)
    rw [dite_eq_left hi, example4_rawBMatrix_corner_mod6 64 (by omega) (by decide)
      ⟨i.1, by omega⟩ ⟨j.1 - (nSigma n 3 5 - 2) + 62, by omega⟩ hi.1 (by dsimp; omega)]
    dsimp only; have hi01 : i.1 = 0 ∨ i.1 = 1 := by omega
    by_cases hj1 : j.1 = nSigma n 3 5 - 1
    · simp only [show j.1 - (nSigma n 3 5 - 2) + 62 = 63 by omega]
      rcases hi01 with h | h <;> simp [h, hj1]
    · simp only [show j.1 - (nSigma n 3 5 - 2) + 62 = 62 by omega]
      rcases hi01 with h | h <;> simp [h, hj1]
  · rw [dite_eq_right hi]; split_ifs <;> omega

/-- Closed-form corner perturbation `R_{n_σ}^{n,3,5}` for all `n` with `n % 8 = 7` and
`2 ≤ nSigma n 3 5`. -/
theorem example4_cornerPerturbationR_mod7 (n : ℕ) (hβ : n % 8 = 7) (hm : 2 ≤ nSigma n 3 5) :
    cornerPerturbationR n 3 5 =
      Matrix.of fun i j : Fin (nSigma n 3 5) ↦
        if i.1 = 0 ∧ j.1 = nSigma n 3 5 - 2 then 1
        else if i.1 = 0 ∧ j.1 = nSigma n 3 5 - 1 then 6
        else if i.1 = 1 ∧ j.1 = nSigma n 3 5 - 1 then 1
        else 0 := by
  ext i j; rw [cornerPerturbationR_apply_3_5 hβ (by omega) hm, Matrix.of_apply]; have hj := j.isLt
  by_cases hi : i.1 < 2 ∧ nSigma n 3 5 - 2 ≤ j.1
  · have hm64 := nSigma_64 7 (by decide)
    rw [dite_eq_left hi, example4_rawBMatrix_corner_mod7 64 (by omega) (by decide)
      ⟨i.1, by omega⟩ ⟨j.1 - (nSigma n 3 5 - 2) + 62, by omega⟩ hi.1 (by dsimp; omega)]
    dsimp only; have hi01 : i.1 = 0 ∨ i.1 = 1 := by omega
    have hne : nSigma n 3 5 - 2 ≠ nSigma n 3 5 - 1 := by omega
    by_cases hj2 : j.1 = nSigma n 3 5 - 2
    · simp only [show j.1 - (nSigma n 3 5 - 2) + 62 = 62 by omega]
      rcases hi01 with h | h <;> simp [h, hj2, hne]
    · simp only [show j.1 - (nSigma n 3 5 - 2) + 62 = 63 by omega]
      have hj1 : j.1 = nSigma n 3 5 - 1 := by omega
      rcases hi01 with h | h <;> simp [h, hj1, hne.symm]
  · rw [dite_eq_right hi]; split_ifs <;> omega

/-! ### 3. Concrete List-Matrix Bridge and Explicit `10 × 10`, `4 × 4`, `5 × 5` Blocks -/

private def transposeShiftBinomList (m d : ℕ) : List (List ℤ) :=
  List.ofFn fun i : Fin m ↦ List.ofFn fun j : Fin m ↦ shiftBinomInt d ((j : ℤ) - i)

private def upperBidiagInvList (m : ℕ) : List (List ℤ) :=
  List.ofFn fun i : Fin m ↦ List.ofFn fun j : Fin m ↦
    if i.1 ≤ j.1 then (-1 : ℤ) ^ (j.1 - i.1) else 0

private lemma listRowMatches_ofFn {m : ℕ} (f : Fin m → Fin m → ℤ) :
    listRowMatches m (List.ofFn fun i : Fin m ↦ List.ofFn fun j : Fin m ↦ f i j) = true := by
  change ((List.ofFn fun i : Fin m ↦ List.ofFn fun j : Fin m ↦ f i j).length == m) &&
    (List.ofFn fun i : Fin m ↦ List.ofFn fun j : Fin m ↦ f i j).all (·.length == m) = true
  simp

private lemma listRowMatches_T (m d : ℕ) :
    listRowMatches m (transposeShiftBinomList m d) = true := listRowMatches_ofFn _

private lemma listRowMatches_U (m : ℕ) :
    listRowMatches m (upperBidiagInvList m) = true := listRowMatches_ofFn _

private lemma transpose_toeplitz_shiftBinomial_eq_listToMatrix (m d : ℕ) :
    (toeplitz m (shiftBinomialCoeff d (R := ℤ)))ᵀ =
      listToMatrix m (transposeShiftBinomList m d) := by
  ext i j; rw [transpose_toeplitz_shiftBinom_apply]
  simp [listToMatrix_apply, transposeShiftBinomList]

private lemma upperBidiagInv_eq_listToMatrix (m : ℕ) :
    upperBidiagInv m = listToMatrix m (upperBidiagInvList m) := by
  ext i j; simp [upperBidiagInv_apply, listToMatrix_apply, upperBidiagInvList]

private lemma listToMatrix_eq_ofFn {d : ℕ} (L : List (List ℤ)) (M : Matrix (Fin d) (Fin d) ℤ)
    (h : List.ofFn (fun i : Fin d ↦ List.ofFn fun j : Fin d ↦ M i j) = L) :
    listToMatrix d L = M := by ext i j; simp [listToMatrix_apply, ← h]

private lemma matrix_eq_of_ofFn {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℤ}
    (h : (List.ofFn fun i : Fin m ↦ List.ofFn fun j : Fin m ↦ A i j) =
      List.ofFn fun i : Fin m ↦ List.ofFn fun j : Fin m ↦ B i j) : A = B := by
  ext i j; simpa using congrArg (fun L ↦ (L.getD i.1 []).getD j.1 0) h

private abbrev raw6List (d : ℕ) : List (List ℤ) :=
  listMatMul d (listMatMul d (transposeShiftBinomList d 3)
    (listMatMul d (transposeShiftBinomList d 3) (upperBidiagInvList d)))
    (transposeShiftBinomList d 3)

private abbrev raw7List (d : ℕ) : List (List ℤ) :=
  listMatMul d (listMatMul d (listMatMul d (transposeShiftBinomList d 3) (upperBidiagInvList d))
    (listMatMul d (transposeShiftBinomList d 4) (upperBidiagInvList d)))
    (transposeShiftBinomList d 3)

private lemma raw6_eq (m : ℕ) {M : Matrix (Fin (nSigma (8 * m + 6) 3 5))
    (Fin (nSigma (8 * m + 6) 3 5)) ℤ}
    (h : raw6List (nSigma (8 * m + 6) 3 5) = List.ofFn fun i ↦ List.ofFn fun j ↦ M i j) :
    rawBMatrix (8 * m + 6) 3 5 = M := by
  let d := nSigma (8 * m + 6) 3 5
  have h1 := listMatMul_valid (listRowMatches_T d 3) (listRowMatches_U d)
  have h2 := listMatMul_valid (listRowMatches_T d 3) h1.1
  have h3 := listMatMul_valid h2.1 (listRowMatches_T d 3)
  rw [rawBMatrix_mod6_eq_prod, transpose_toeplitz_shiftBinomial_eq_listToMatrix,
    upperBidiagInv_eq_listToMatrix, ← h1.2, ← h2.2, ← h3.2]
  exact listToMatrix_eq_ofFn _ _ h.symm

private lemma raw7_eq (m : ℕ) {M : Matrix (Fin (nSigma (8 * m + 7) 3 5))
    (Fin (nSigma (8 * m + 7) 3 5)) ℤ}
    (h : raw7List (nSigma (8 * m + 7) 3 5) = List.ofFn fun i ↦ List.ofFn fun j ↦ M i j) :
    rawBMatrix (8 * m + 7) 3 5 = M := by
  let d := nSigma (8 * m + 7) 3 5
  have h3 := listMatMul_valid (listRowMatches_T d 3) (listRowMatches_U d)
  have h4 := listMatMul_valid (listRowMatches_T d 4) (listRowMatches_U d)
  have h34 := listMatMul_valid h3.1 h4.1
  have hAll := listMatMul_valid h34.1 (listRowMatches_T d 3)
  rw [rawBMatrix_mod7_eq_prod, transpose_toeplitz_shiftBinomial_eq_listToMatrix,
    transpose_toeplitz_shiftBinomial_eq_listToMatrix, upperBidiagInv_eq_listToMatrix,
    ← h3.2, ← h4.2, ← h34.2, ← hAll.2]
  exact listToMatrix_eq_ofFn _ _ h.symm

private lemma triple_even {n : ℕ} (he : nSigma n 3 5 % 2 = 0)
    {A B C : Matrix (Fin (nSigma n 3 5)) (Fin (nSigma n 3 5)) ℤ}
    (hA : rawBMatrix n 3 5 = A) (hB : cornerPerturbationR n 3 5 = B)
    (hC : (List.ofFn fun i ↦ List.ofFn fun j ↦ (A + B) i j) =
      List.ofFn fun i ↦ List.ofFn fun j ↦ C i j) :
    rawBMatrix n 3 5 = A ∧ cornerPerturbationR n 3 5 = B ∧ reducedBMatrix n 3 5 = C :=
  ⟨hA, hB, by rw [eq_add_of_sub_eq (rawBMatrix_eq_reduced_sub_corner_of_even n 3 5 he).symm,
               hA, hB]; exact matrix_eq_of_ofFn hC⟩

private lemma triple_odd {n : ℕ} (ho : nSigma n 3 5 % 2 = 1)
    {A B C : Matrix (Fin (nSigma n 3 5)) (Fin (nSigma n 3 5)) ℤ}
    (hA : rawBMatrix n 3 5 = A) (hB : cornerPerturbationR n 3 5 = B)
    (hC : (List.ofFn fun i ↦ List.ofFn fun j ↦ (A - B) i j) =
      List.ofFn fun i ↦ List.ofFn fun j ↦ C i j) :
    rawBMatrix n 3 5 = A ∧ cornerPerturbationR n 3 5 = B ∧ reducedBMatrix n 3 5 = C :=
  ⟨hA, hB, by rw [eq_sub_of_add_eq (rawBMatrix_eq_reduced_add_corner_of_odd n 3 5 ho).symm,
               hA, hB]; exact matrix_eq_of_ofFn hC⟩

/-- Exact `10 × 10` raw, corner-perturbation, and reduced matrices for `(86, 3, 5)` and
`(87, 3, 5)` (`main.tex:802-843`). -/
theorem example4_matrices_86_87 :
    (rawBMatrix 86 3 5 = !![43,65,55,28,8,1,0,0,0,-3; 27,56,70,56,28,8,1,0,0,-1;
        8,28,56,70,56,28,8,1,0,0; 1,8,28,56,70,56,28,8,1,0; 0,1,8,28,56,70,56,28,8,1;
        0,0,1,8,28,56,70,56,28,8; 0,0,0,1,8,28,56,70,56,28; 0,0,0,0,1,8,28,56,70,55;
        0,0,0,0,0,1,8,28,55,62; 0,0,0,0,0,0,1,8,25,37] ∧
      cornerPerturbationR 86 3 5 = !![0,0,0,0,0,0,0,0,0,3; 0,0,0,0,0,0,0,0,0,1;
        0,0,0,0,0,0,0,0,0,0; 0,0,0,0,0,0,0,0,0,0; 0,0,0,0,0,0,0,0,0,0; 0,0,0,0,0,0,0,0,0,0;
        0,0,0,0,0,0,0,0,0,0; 0,0,0,0,0,0,0,0,0,0; 0,0,0,0,0,0,0,0,0,0; 0,0,0,0,0,0,0,0,0,0] ∧
      reducedBMatrix 86 3 5 = !![43,65,55,28,8,1,0,0,0,0; 27,56,70,56,28,8,1,0,0,0;
        8,28,56,70,56,28,8,1,0,0; 1,8,28,56,70,56,28,8,1,0; 0,1,8,28,56,70,56,28,8,1;
        0,0,1,8,28,56,70,56,28,8; 0,0,0,1,8,28,56,70,56,28; 0,0,0,0,1,8,28,56,70,55;
        0,0,0,0,0,1,8,28,55,62; 0,0,0,0,0,0,1,8,25,37]) ∧
      (rawBMatrix 87 3 5 = !![43,65,55,28,8,1,0,0,-1,-6; 27,56,70,56,28,8,1,0,0,-1;
        8,28,56,70,56,28,8,1,0,0; 1,8,28,56,70,56,28,8,1,0; 0,1,8,28,56,70,56,28,8,1;
        0,0,1,8,28,56,70,56,28,8; 0,0,0,1,8,28,56,70,56,28; 0,0,0,0,1,8,28,56,70,55;
        0,0,0,0,0,1,8,28,56,65; 0,0,0,0,0,0,1,8,27,43] ∧
      cornerPerturbationR 87 3 5 = !![0,0,0,0,0,0,0,0,1,6; 0,0,0,0,0,0,0,0,0,1;
        0,0,0,0,0,0,0,0,0,0; 0,0,0,0,0,0,0,0,0,0; 0,0,0,0,0,0,0,0,0,0; 0,0,0,0,0,0,0,0,0,0;
        0,0,0,0,0,0,0,0,0,0; 0,0,0,0,0,0,0,0,0,0; 0,0,0,0,0,0,0,0,0,0; 0,0,0,0,0,0,0,0,0,0] ∧
      reducedBMatrix 87 3 5 = !![43,65,55,28,8,1,0,0,0,0; 27,56,70,56,28,8,1,0,0,0;
        8,28,56,70,56,28,8,1,0,0; 1,8,28,56,70,56,28,8,1,0; 0,1,8,28,56,70,56,28,8,1;
        0,0,1,8,28,56,70,56,28,8; 0,0,0,1,8,28,56,70,56,28; 0,0,0,0,1,8,28,56,70,55;
        0,0,0,0,0,1,8,28,56,65; 0,0,0,0,0,0,1,8,27,43]) := by
  refine ⟨triple_even (by decide) (raw6_eq 10 (by decide)) ?_ (by decide),
    triple_even (by decide) (raw7_eq 10 (by decide)) ?_ (by decide)⟩
  · rw [example4_cornerPerturbationR_mod6 86 rfl (by decide)]; exact matrix_eq_of_ofFn (by decide)
  · rw [example4_cornerPerturbationR_mod7 87 rfl (by decide)]; exact matrix_eq_of_ofFn (by decide)

/-- Exact `4 × 4` (`n = 38, 39`, even `n_σ = 4`) and `5 × 5` (`n = 46, 47`, odd `n_σ = 5`)
raw, corner-perturbation, and reduced matrices together with their corner-removal identities
(`main.tex:846-952`). -/
theorem example4_matrices_38_39_46_47 :
    (rawBMatrix 38 3 5 = !![43, 65, 55, 25; 27, 56, 70, 54; 8, 28, 55, 62; 1, 8, 25, 37] ∧
      cornerPerturbationR 38 3 5 = !![0, 0, 0, 3; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] ∧
      reducedBMatrix 38 3 5 = !![43, 65, 55, 28; 27, 56, 70, 55; 8, 28, 55, 62; 1, 8, 25, 37]) ∧
      rawBMatrix 38 3 5 = reducedBMatrix 38 3 5 - cornerPerturbationR 38 3 5 ∧
      (rawBMatrix 39 3 5 = !![43, 65, 54, 22; 27, 56, 70, 54; 8, 28, 56, 65; 1, 8, 27, 43] ∧
      cornerPerturbationR 39 3 5 = !![0, 0, 1, 6; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] ∧
      reducedBMatrix 39 3 5 = !![43, 65, 55, 28; 27, 56, 70, 55; 8, 28, 56, 65; 1, 8, 27, 43]) ∧
      rawBMatrix 39 3 5 = reducedBMatrix 39 3 5 - cornerPerturbationR 39 3 5 ∧
      (rawBMatrix 46 3 5 = !![43, 65, 55, 28, 11; 27, 56, 70, 56, 29; 8, 28, 56, 70, 55;
        1, 8, 28, 55, 62; 0, 1, 8, 25, 37] ∧
      cornerPerturbationR 46 3 5 = !![0,0,0,0,3; 0,0,0,0,1; 0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0] ∧
      reducedBMatrix 46 3 5 = !![43, 65, 55, 28, 8; 27, 56, 70, 56, 28; 8, 28, 56, 70, 55;
        1, 8, 28, 55, 62; 0, 1, 8, 25, 37]) ∧
      rawBMatrix 46 3 5 = reducedBMatrix 46 3 5 + cornerPerturbationR 46 3 5 ∧
      (rawBMatrix 47 3 5 = !![43, 65, 55, 29, 14; 27, 56, 70, 56, 29; 8, 28, 56, 70, 55;
        1, 8, 28, 56, 65; 0, 1, 8, 27, 43] ∧
      cornerPerturbationR 47 3 5 = !![0,0,0,1,6; 0,0,0,0,1; 0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0] ∧
      reducedBMatrix 47 3 5 = !![43, 65, 55, 28, 8; 27, 56, 70, 56, 28; 8, 28, 56, 70, 55;
        1, 8, 28, 56, 65; 0, 1, 8, 27, 43]) ∧
      rawBMatrix 47 3 5 = reducedBMatrix 47 3 5 + cornerPerturbationR 47 3 5 := by
  refine ⟨triple_even (by decide) (raw6_eq 4 (by decide)) ?_ (by decide),
    rawBMatrix_eq_reduced_sub_corner_of_even 38 3 5 (by decide),
    triple_even (by decide) (raw7_eq 4 (by decide)) ?_ (by decide),
    rawBMatrix_eq_reduced_sub_corner_of_even 39 3 5 (by decide),
    triple_odd (by decide) (raw6_eq 5 (by decide)) ?_ (by decide),
    rawBMatrix_eq_reduced_add_corner_of_odd 46 3 5 (by decide),
    triple_odd (by decide) (raw7_eq 5 (by decide)) ?_ (by decide),
    rawBMatrix_eq_reduced_add_corner_of_odd 47 3 5 (by decide)⟩
  · rw [example4_cornerPerturbationR_mod6 38 rfl (by decide)]; exact matrix_eq_of_ofFn (by decide)
  · rw [example4_cornerPerturbationR_mod7 39 rfl (by decide)]; exact matrix_eq_of_ofFn (by decide)
  · rw [example4_cornerPerturbationR_mod6 46 rfl (by decide)]; exact matrix_eq_of_ofFn (by decide)
  · rw [example4_cornerPerturbationR_mod7 47 rfl (by decide)]; exact matrix_eq_of_ofFn (by decide)

/-! ### 4. Subsection 3.5: Large-Entry Matrix `B_3^{231,38,39}` -/

private lemma permOrder_38_39 (k : Fin 38) : permOrder 38 39 k = k := by
  rw [permOrder_def, toeplitzTwoOffDiagPerm_def, dite_eq_left (by omega)]
  have := k.isLt; dsimp only; split_ifs <;> exact Fin.ext (by dsimp; omega)

private def listMatPow3 (L : List (List ℤ)) : ℕ → List (List ℤ)
  | 0 => [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
  | k + 1 => listMatMul 3 (listMatPow3 L k) L

private lemma listToMatrix_listMatPow3 (L : List (List ℤ)) (hL : listRowMatches 3 L = true)
    (k : ℕ) : listRowMatches 3 (listMatPow3 L k) = true ∧
      (listToMatrix 3 L) ^ k = listToMatrix 3 (listMatPow3 L k) := by
  induction k with
  | zero => rw [listMatPow3, pow_zero]
            exact ⟨by decide, (listToMatrix_eq_ofFn (d := 3) _ _ (by decide)).symm⟩
  | succ k ih =>
    have hm := listMatMul_valid ih.1 hL; rw [listMatPow3, pow_succ, ih.2, ← hm.2]
    exact ⟨hm.1, rfl⟩

private lemma prod_ofFn_replicate_snoc {α : Type*} [Monoid α] (n : ℕ) (a b : α) :
    (List.ofFn fun k : Fin (n + 1) ↦ if k.1 < n then a else b).prod = a ^ n * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ite_eq_left_iff.mpr (by simp),
      show (fun k : Fin (n + 1) ↦ if k.succ.1 < n + 1 then a else b) = fun k : Fin (n + 1) ↦
        if k.1 < n then a else b from funext fun _ ↦ by simp, ih, ← mul_assoc, ← pow_succ']

/-- Exact `3 × 3` matrix `B_3^{231,38,39}` (`main.tex:989-996`) with entries exceeding 64-bit
signed integers. -/
theorem section35_B_3_231_38_39 :
    reducedBMatrix 231 38 39 =
      !![2937189730080557577, 9536995145808582886, 11892438427558067162;
         6599805415728025309, 21429433573366650048, 26722066585196691901;
         5292633011830041853, 17185071439388109015, 21429433573366650048] := by
  have hβlt : 231 % (38 + 39) < 38 + 39 := by decide
  rw [reducedBMatrix_def, toeplitzTwoOffDiagReducedMatrix_def, dite_eq_right (by decide),
    toeplitzTwoOffDiagRawBlock_def, dite_eq_left hβlt]
  let m38L : List (List ℤ) := [[1, 1, 0], [1, 2, 1], [0, 1, 2]]
  let n38L : List (List ℤ) := [[1, 2, 1], [1, 3, 3], [0, 1, 3]]
  let m38 := listToMatrix 3 m38L; let n38 := listToMatrix 3 n38L
  let T1 := toeplitz 3 (shiftBinomialCoeff 1 (R := ℤ))
  have hT1 : T1 = !![1, 1, 0; 0, 1, 1; 0, 0, 1] := by
    ext i j; dsimp only [T1]; rw [toeplitz_apply, shiftBinomialCoeff_def]
    fin_cases i <;> fin_cases j <;> decide
  have hm38 : T1ᵀ * T1 = m38 := by rw [hT1]; exact matrix_eq_of_ofFn (by decide)
  have hn38 : T1ᵀ * T1 ^ 2 = n38 := by
    rw [sq, ← Matrix.mul_assoc, hm38, hT1]; exact matrix_eq_of_ofFn (by decide)
  trans (List.ofFn fun k : Fin 38 ↦ if k.1 < 37 then m38 else n38).prod
  · dsimp only; refine congrArg List.prod (congrArg List.ofFn (funext fun k ↦ ?_))
    rw [toeplitzTwoOffDiagM_zero 38 39 (by decide) k,
      show (⟨231 % (38 + 39), hβlt⟩ : Fin (38 + 39)) = ⟨0, by omega⟩ from rfl,
      toeplitzTwoOffDiagP_zero, ← permOrder_def, permOrder_38_39]; dsimp only
    rw [show 39 % 38 = 1 from rfl, show (((39 - 39 % 38) / 38 : ℕ) : ℤ) = 1 from rfl]
    change T1ᵀ * toeplitzTwoOffDiagFactor 3 1 _ = _
    by_cases hk : k.1 < 37
    · rw [ite_eq_left_iff.mpr (by intro h; omega), toeplitzTwoOffDiagFactor_def]
      simp only [hk, ite_true, Int.reduceToNat, Int.reduceLE, pow_one]; exact hm38
    · rw [ite_eq_right_iff.mpr (by intro h; omega), show (1 : ℤ) + 1 = 2 from rfl,
        toeplitzTwoOffDiagFactor_def]
      simp only [hk, ite_true, ite_false, Int.reduceToNat, Int.reduceLE]; exact hn38
  · rw [prod_ofFn_replicate_snoc 37 m38 n38]
    have hpow := listToMatrix_listMatPow3 m38L (by decide) 37
    have hmul := (listMatMul_valid hpow.1 (by decide : listRowMatches 3 n38L = true)).2
    rw [hpow.2, ← hmul, show listMatMul 3 (listMatPow3 m38L 37) n38L =
        [[2937189730080557577, 9536995145808582886, 11892438427558067162],
         [6599805415728025309, 21429433573366650048, 26722066585196691901],
         [5292633011830041853, 17185071439388109015, 21429433573366650048]] by decide]
    exact listToMatrix_eq_ofFn (d := 3) _ _ (by decide)

end Papers.arxiv_2305_15107
