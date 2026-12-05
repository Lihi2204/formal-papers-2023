module

public import Papers.arxiv_2312_01683.Defs

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisheng Song, Jinjie Liu, "Copositivity
   criteria of a class of fourth order 3-dimensional symmetric tensors", arXiv:2312.01683,
   https://arxiv.org/abs/2312.01683. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Analytic Copositivity Criteria for Matrices (Theorems 1.1 and 1.2)

Formalizes Theorem 1.1 (Baston's 1969 copositivity criterion for `±1` symmetric matrices with unit
diagonal) and Theorem 1.2 (Simpson–Spector / Hadeler / Nadler / Chang–Sederberg /
Andersson–Chang–Elfving analytic criteria for copositivity and strict copositivity of `2 × 2` and
`3 × 3` symmetric matrices) together with their order-2 `CubicTensor` corollaries.
-/

@[expose] public section

namespace Papers.arxiv_2312_01683

open CubicTensor Matrix

/-! ### Section 1: Theorem 1.1 (Baston's Criterion for `±1` Symmetric Matrices) -/

private lemma dotProduct_mulVec_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (x y : Fin n → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]

private lemma quadForm_add {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (x y : Fin n → ℝ) :
    (x + y) ⬝ᵥ (M *ᵥ (x + y)) =
      x ⬝ᵥ (M *ᵥ x) + 2 * (x ⬝ᵥ (M *ᵥ y)) + y ⬝ᵥ (M *ᵥ y) := by
  simp only [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_mulVec_symm hM y x]
  ring

private lemma single_dotProduct_mulVec_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) (a b : ℝ) :
    (Pi.single i a : Fin n → ℝ) ⬝ᵥ (M *ᵥ (Pi.single j b : Fin n → ℝ)) = a * b * M i j := by
  rw [single_dotProduct, mulVec_single, Pi.smul_apply, op_smul_eq_mul, col_apply]
  ring

private lemma entry_eq_one_or_neg_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (habs : ∀ i j, |M i j| = 1) (i j : Fin n) : M i j = 1 ∨ M i j = -1 :=
  abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (habs i j)

private lemma neg_one_le_entry {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (habs : ∀ i j, |M i j| = 1) (i j : Fin n) : -1 ≤ M i j :=
  (abs_le.mp (le_of_eq (habs i j))).1

private lemma baston_perturbation_quadForm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (hdiag : ∀ i, M i i = 1) {u v : Fin n} (huv : M u v = 1)
    (x : Fin n → ℝ) (t : ℝ) :
    (x + (Pi.single u (-t) + Pi.single v t)) ⬝ᵥ
        (M *ᵥ (x + (Pi.single u (-t) + Pi.single v t))) =
      x ⬝ᵥ (M *ᵥ x) - 2 * t * ((M *ᵥ x) u - (M *ᵥ x) v) := by
  set d : Fin n → ℝ := Pi.single u (-t) + Pi.single v t
  have hd_quad : d ⬝ᵥ (M *ᵥ d) = 0 := by
    dsimp [d]
    rw [quadForm_add hM, single_dotProduct_mulVec_single, single_dotProduct_mulVec_single,
      single_dotProduct_mulVec_single, hdiag u, hdiag v, huv]
    ring
  have hxd : x ⬝ᵥ (M *ᵥ d) = -t * ((M *ᵥ x) u - (M *ᵥ x) v) := by
    rw [dotProduct_mulVec_symm hM]
    dsimp [d]
    rw [add_dotProduct, single_dotProduct, single_dotProduct]
    ring
  rw [quadForm_add hM x d, hxd, hd_quad]
  ring

private lemma quadForm_nonneg_of_support_subset_pair {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (hdiag : ∀ i, M i i = 1) (habs : ∀ i j, |M i j| = 1)
    {x : Fin n → ℝ} (hx0 : ∀ i, 0 ≤ x i) {u v : Fin n}
    (hsupp : ∀ i, x i ≠ 0 → i = u ∨ i = v) :
    0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  by_cases huv : u = v
  · subst huv
    have hx_eq : x = Pi.single u (x u) := by
      ext i
      by_cases hiu : i = u
      · subst hiu; simp
      · rw [Pi.single_eq_of_ne hiu]
        by_contra hne
        rcases hsupp i hne with rfl | rfl <;> exact hiu rfl
    rw [hx_eq, single_dotProduct_mulVec_single, hdiag u, mul_one]
    exact mul_self_nonneg (x u)
  · have hx_eq : x = Pi.single u (x u) + Pi.single v (x v) := by
      ext i
      by_cases hiu : i = u
      · subst hiu; simp [Pi.single_eq_of_ne huv]
      · by_cases hiv : i = v
        · subst hiv; simp [Pi.single_eq_of_ne (Ne.symm huv)]
        · simp only [Pi.add_apply, Pi.single_eq_of_ne hiu, Pi.single_eq_of_ne hiv, add_zero]
          by_contra hne
          rcases hsupp i hne with rfl | rfl
          · exact hiu rfl
          · exact hiv rfl
    rw [hx_eq, quadForm_add hM, single_dotProduct_mulVec_single,
      single_dotProduct_mulVec_single, single_dotProduct_mulVec_single, hdiag u, hdiag v]
    have hge : -1 ≤ M u v := neg_one_le_entry habs u v
    have hprod : 0 ≤ x u * x v := mul_nonneg (hx0 u) (hx0 v)
    nlinarith [sq_nonneg (x u - x v)]

private lemma baston_inductive_step {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (hdiag : ∀ i, M i i = 1) (habs : ∀ i j, |M i j| = 1)
    (hno : ∀ r s t : Fin n, ¬ (M r s = -1 ∧ M r t = -1 ∧ M s t = -1)) :
    ∀ (k : ℕ) (x : Fin n → ℝ), (∀ i, 0 ≤ x i) →
      (Finset.univ.filter fun i ↦ x i ≠ 0).card ≤ k → 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  intro k
  induction k with
  | zero =>
    intro x _ hcard
    have hzero : x = 0 := by
      ext i
      by_contra hne
      have hi : i ∈ Finset.univ.filter (fun j ↦ x j ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      have hpos : 0 < (Finset.univ.filter fun j ↦ x j ≠ 0).card :=
        Finset.card_pos.mpr ⟨i, hi⟩
      omega
    simp [hzero]
  | succ k ih =>
    intro x hx0 hcard
    set S := Finset.univ.filter fun i ↦ x i ≠ 0
    have hcardS : S.card ≤ k + 1 := hcard
    by_cases hle2 : S.card ≤ 2
    · rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with h0 | h1 | h2
      · exact ih x hx0 (by change S.card ≤ k; omega)
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
        refine quadForm_nonneg_of_support_subset_pair hM hdiag habs hx0 (u := u) (v := u)
          fun i hi ↦ Or.inl ?_
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hu] at hiS
        exact Finset.mem_singleton.mp hiS
      · obtain ⟨u, v, _, huv⟩ := Finset.card_eq_two.mp h2
        refine quadForm_nonneg_of_support_subset_pair hM hdiag habs hx0 (u := u) (v := v)
          fun i hi ↦ ?_
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [huv] at hiS
        rcases Finset.mem_insert.mp hiS with rfl | hiv
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_singleton.mp hiv)
    · have hgt2 : 2 < S.card := Nat.lt_of_not_ge hle2
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hcard_er : 1 < (S.erase r).card := by
        rw [Finset.card_erase_of_mem hr]; omega
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase r).card)
      have hcard_ers : 0 < ((S.erase r).erase s).card := by
        rw [Finset.card_erase_of_mem hs]; omega
      obtain ⟨t, ht⟩ := Finset.card_pos.mp hcard_ers
      have hts : t ≠ s := (Finset.mem_erase.mp ht).1
      have ht_er : t ∈ S.erase r := (Finset.mem_erase.mp ht).2
      have htr : t ≠ r := (Finset.mem_erase.mp ht_er).1
      have htS : t ∈ S := (Finset.mem_erase.mp ht_er).2
      have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
      have hsS : s ∈ S := (Finset.mem_erase.mp hs).2
      have hex_pair : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ M u v = 1 := by
        rcases entry_eq_one_or_neg_one habs r s with hrs | hrs
        · exact ⟨r, hr, s, hsS, hsr.symm, hrs⟩
        · rcases entry_eq_one_or_neg_one habs r t with hrt | hrt
          · exact ⟨r, hr, t, htS, htr.symm, hrt⟩
          · rcases entry_eq_one_or_neg_one habs s t with hst | hst
            · exact ⟨s, hsS, t, htS, hts.symm, hst⟩
            · exact absurd ⟨hrs, hrt, hst⟩ (hno r s t)
      obtain ⟨u₀, hu₀, v₀, hv₀, huv₀, hMuv₀⟩ := hex_pair
      have hex_ord : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ M u v = 1 ∧ (M *ᵥ x) v ≤ (M *ᵥ x) u := by
        rcases le_total ((M *ᵥ x) v₀) ((M *ᵥ x) u₀) with hle | hle
        · exact ⟨u₀, hu₀, v₀, hv₀, huv₀, hMuv₀, hle⟩
        · refine ⟨v₀, hv₀, u₀, hu₀, huv₀.symm, ?_, hle⟩
          exact (hM.apply u₀ v₀).trans hMuv₀
      obtain ⟨u, huS, v, hvS, huv, hMuv, hMv_le⟩ := hex_ord
      let y : Fin n → ℝ := x + (Pi.single u (-x u) + Pi.single v (x u))
      have hy_u : y u = 0 := by
        simp [y, Pi.single_eq_of_ne huv]
      have hy0 : ∀ i, 0 ≤ y i := by
        intro i
        by_cases hiu : i = u
        · subst hiu; simp [hy_u]
        · by_cases hiv : i = v
          · subst hiv
            simp only [y, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm huv), Pi.single_eq_same,
              zero_add]
            exact add_nonneg (hx0 i) (hx0 u)
          · simp only [y, Pi.add_apply, Pi.single_eq_of_ne hiu, Pi.single_eq_of_ne hiv, add_zero]
            exact hx0 i
      have hy_supp : (Finset.univ.filter fun i ↦ y i ≠ 0) ⊆ S.erase u := by
        intro i hi
        have hiy : y i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hiu : i ≠ u := by
          rintro rfl
          exact hiy hy_u
        refine Finset.mem_erase.mpr ⟨hiu, ?_⟩
        by_cases hiv : i = v
        · rw [hiv]; exact hvS
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          intro hxi0
          apply hiy
          simp [y, Pi.single_eq_of_ne hiu, Pi.single_eq_of_ne hiv, hxi0]
      have hy_card : (Finset.univ.filter fun i ↦ y i ≠ 0).card ≤ k := by
        have h1 : (Finset.univ.filter fun i ↦ y i ≠ 0).card ≤ (S.erase u).card :=
          Finset.card_le_card hy_supp
        have h2 : (S.erase u).card = S.card - 1 := Finset.card_erase_of_mem huS
        omega
      have hy_nonneg : 0 ≤ y ⬝ᵥ (M *ᵥ y) := ih y hy0 hy_card
      have hy_eq : y ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ (M *ᵥ x) - 2 * x u * ((M *ᵥ x) u - (M *ᵥ x) v) :=
        baston_perturbation_quadForm hM hdiag hMuv x (x u)
      have hdiff_nonneg : 0 ≤ 2 * x u * ((M *ᵥ x) u - (M *ᵥ x) v) :=
        mul_nonneg (mul_nonneg zero_le_two (hx0 u)) (sub_nonneg.mpr hMv_le)
      linarith

/-- **Theorem 1.1 (Baston [1969], `\label{thm:11}`, `main.tex:175-177`)**:
A symmetric `n × n` matrix `M` with unit diagonal (`M i i = 1`) and `±1` entries (`|M i j| = 1`) is
copositive if and only if there is no triple `(r, s, t)` with `M r s = M r t = M s t = -1`. -/
theorem thm11_baston_copositive_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (hdiag : ∀ i, M i i = 1) (habs : ∀ i j, |M i j| = 1) :
    M.IsCopositive ↔ ¬ ∃ r s t : Fin n, M r s = -1 ∧ M r t = -1 ∧ M s t = -1 := by
  constructor
  · rintro hcop ⟨r, s, t, hrs, hrt, hst⟩
    let x : Fin n → ℝ := Pi.single r 1 + Pi.single s 1 + Pi.single t 1
    have hx0 : ∀ i, 0 ≤ x i := by
      intro i
      dsimp [x]
      have h1 : ∀ j : Fin n, 0 ≤ (Pi.single j (1 : ℝ) : Fin n → ℝ) i := by
        intro j
        by_cases hij : i = j
        · subst hij; simp
        · simp [Pi.single_eq_of_ne hij]
      linarith [h1 r, h1 s, h1 t]
    have hnonneg : 0 ≤ x ⬝ᵥ (M *ᵥ x) := hcop x hx0
    have hquad : x ⬝ᵥ (M *ᵥ x) = -3 := by
      dsimp [x]
      rw [quadForm_add hM, quadForm_add hM]
      simp only [add_dotProduct, single_dotProduct_mulVec_single, hdiag, hrs, hrt, hst]
      ring
    linarith
  · intro hno
    have hforall : ∀ r s t : Fin n, ¬ (M r s = -1 ∧ M r t = -1 ∧ M s t = -1) := by
      intro r s t h
      exact hno ⟨r, s, t, h⟩
    intro x hx0
    exact baston_inductive_step hM hdiag habs hforall n x hx0
      ((Finset.card_le_univ _).trans (by simp))

/-- Order-2 tensor corollary of Theorem 1.1 (`\label{thm:11}`). -/
theorem thm11_baston_tensor_copositive_iff {n : ℕ} {T : CubicTensor 2 n ℝ}
    (hT : T.IsSymmetric) (hdiag : ∀ i, T ![i, i] = 1) (habs : ∀ idx, |T idx| = 1) :
    T.IsCopositive ↔ ¬ ∃ r s t : Fin n, T ![r, s] = -1 ∧ T ![r, t] = -1 ∧ T ![s, t] = -1 := by
  rw [isCopositive_two_iff_toMatrix]
  have hM : T.toMatrix.IsSymm := hT.isSymm_toMatrix
  have hdiagM : ∀ i, T.toMatrix i i = 1 := fun i ↦ by
    rw [toMatrix_apply, hdiag i]
  have habsM : ∀ i j, |T.toMatrix i j| = 1 := fun i j ↦ by
    rw [toMatrix_apply, habs ![i, j]]
  simp_rw [← toMatrix_apply]
  exact thm11_baston_copositive_iff hM hdiagM habsM

/-! ### Section 1: Theorem 1.2 (2 × 2 and 3 × 3 Analytic Copositivity Criteria) -/

private lemma quadForm_fin2_eq {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm)
    (x : Fin 2 → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 := by
  have h10 : M 1 0 = M 0 1 := hM.apply 0 1
  simp only [dotProduct, mulVec, Fin.sum_univ_two, h10]
  ring

private lemma quadForm_fin2_sos {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm)
    (h00 : 0 ≤ M 0 0) (h11 : 0 ≤ M 1 1) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (M *ᵥ x) =
      (Real.sqrt (M 0 0) * x 0 - Real.sqrt (M 1 1) * x 1) ^ 2 +
      2 * (M 0 1 + Real.sqrt (M 0 0 * M 1 1)) * x 0 * x 1 := by
  rw [quadForm_fin2_eq hM, Real.sqrt_mul h00]
  have hs0 : Real.sqrt (M 0 0) ^ 2 = M 0 0 := Real.sq_sqrt h00
  have hs1 : Real.sqrt (M 1 1) ^ 2 = M 1 1 := Real.sq_sqrt h11
  linear_combination -x 0 ^ 2 * hs0 - x 1 ^ 2 * hs1

/-- **Theorem 1.2 (`\label{thm:12}`, `2 × 2` copositive case, `main.tex:180-184`)**:
A symmetric `2 × 2` matrix `M` is copositive if and only if
`0 ≤ M 0 0`, `0 ≤ M 1 1`, and `0 ≤ M 0 1 + √(M 0 0 * M 1 1)`. -/
theorem thm12_fin2_isCopositive_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) :
    M.IsCopositive ↔
      0 ≤ M 0 0 ∧ 0 ≤ M 1 1 ∧ 0 ≤ M 0 1 + Real.sqrt (M 0 0 * M 1 1) := by
  constructor
  · intro hcop
    have h00 : 0 ≤ M 0 0 := by
      have h := hcop ![1, 0] (fun i ↦ by fin_cases i <;> norm_num)
      rw [quadForm_fin2_eq hM] at h
      simpa using h
    have h11 : 0 ≤ M 1 1 := by
      have h := hcop ![0, 1] (fun i ↦ by fin_cases i <;> norm_num)
      rw [quadForm_fin2_eq hM] at h
      simpa using h
    refine ⟨h00, h11, ?_⟩
    by_contra hlt
    push Not at hlt
    by_cases h0 : M 0 0 = 0
    · have hM01 : M 0 1 < 0 := by simpa [h0] using hlt
      let x : Fin 2 → ℝ := ![1 - M 1 1 / (2 * M 0 1), 1]
      have hx0 : ∀ i, 0 ≤ x i := by
        intro i
        fin_cases i
        · dsimp [x]
          have hdiv : M 1 1 / (2 * M 0 1) ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos h11 (by linarith)
          linarith
        · dsimp [x]; norm_num
      have hq := hcop x hx0
      rw [quadForm_fin2_eq hM] at hq
      dsimp [x] at hq
      rw [h0] at hq
      have hne : M 0 1 ≠ 0 := hM01.ne
      have hval : 0 * (1 - M 1 1 / (2 * M 0 1)) ^ 2 +
          2 * M 0 1 * (1 - M 1 1 / (2 * M 0 1)) * 1 + M 1 1 * 1 ^ 2 = 2 * M 0 1 := by
        field_simp
        ring
      linarith
    · by_cases h1 : M 1 1 = 0
      · have hM01 : M 0 1 < 0 := by simpa [h1] using hlt
        let x : Fin 2 → ℝ := ![1, 1 - M 0 0 / (2 * M 0 1)]
        have hx0 : ∀ i, 0 ≤ x i := by
          intro i
          fin_cases i
          · dsimp [x]; norm_num
          · dsimp [x]
            have hdiv : M 0 0 / (2 * M 0 1) ≤ 0 :=
              div_nonpos_of_nonneg_of_nonpos h00 (by linarith)
            linarith
        have hq := hcop x hx0
        rw [quadForm_fin2_eq hM] at hq
        dsimp [x] at hq
        rw [h1] at hq
        have hne : M 0 1 ≠ 0 := hM01.ne
        have hval : M 0 0 * 1 ^ 2 +
            2 * M 0 1 * 1 * (1 - M 0 0 / (2 * M 0 1)) +
            0 * (1 - M 0 0 / (2 * M 0 1)) ^ 2 = 2 * M 0 1 := by
          field_simp
          ring
        linarith
      · have h00_pos : 0 < M 0 0 := lt_of_le_of_ne h00 (Ne.symm h0)
        have h11_pos : 0 < M 1 1 := lt_of_le_of_ne h11 (Ne.symm h1)
        let x : Fin 2 → ℝ := ![Real.sqrt (M 1 1), Real.sqrt (M 0 0)]
        have hx0 : ∀ i, 0 ≤ x i := fun i ↦ by
          fin_cases i <;> exact Real.sqrt_nonneg _
        have hq := hcop x hx0
        rw [quadForm_fin2_sos hM h00 h11] at hq
        dsimp [x] at hq
        have hsq : (Real.sqrt (M 0 0) * Real.sqrt (M 1 1) -
            Real.sqrt (M 1 1) * Real.sqrt (M 0 0)) ^ 2 = 0 := by ring
        rw [hsq, zero_add] at hq
        have hpos : 0 < Real.sqrt (M 1 1) * Real.sqrt (M 0 0) :=
          mul_pos (Real.sqrt_pos.mpr h11_pos) (Real.sqrt_pos.mpr h00_pos)
        nlinarith
  · rintro ⟨h00, h11, hα⟩ x hx0
    rw [quadForm_fin2_sos hM h00 h11]
    have hprod : 0 ≤ x 0 * x 1 := mul_nonneg (hx0 0) (hx0 1)
    nlinarith [sq_nonneg (Real.sqrt (M 0 0) * x 0 - Real.sqrt (M 1 1) * x 1)]

/-- **Theorem 1.2 (`\label{thm:12}`, `2 × 2` strictly copositive case, `main.tex:180-184`)**:
A symmetric `2 × 2` matrix `M` is strictly copositive if and only if
`0 < M 0 0`, `0 < M 1 1`, and `0 < M 0 1 + √(M 0 0 * M 1 1)`. -/
theorem thm12_fin2_isStrictlyCopositive_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) :
    IsStrictlyCopositiveMatrix M ↔
      0 < M 0 0 ∧ 0 < M 1 1 ∧ 0 < M 0 1 + Real.sqrt (M 0 0 * M 1 1) := by
  constructor
  · intro hscop
    have h00 : 0 < M 0 0 := by
      have h := hscop ![1, 0] (fun i ↦ by fin_cases i <;> norm_num)
        (fun h0 ↦ by have := congr_fun h0 0; norm_num at this)
      rw [quadForm_fin2_eq hM] at h
      simpa using h
    have h11 : 0 < M 1 1 := by
      have h := hscop ![0, 1] (fun i ↦ by fin_cases i <;> norm_num)
        (fun h0 ↦ by have := congr_fun h0 1; norm_num at this)
      rw [quadForm_fin2_eq hM] at h
      simpa using h
    refine ⟨h00, h11, ?_⟩
    let x : Fin 2 → ℝ := ![Real.sqrt (M 1 1), Real.sqrt (M 0 0)]
    have hx0 : ∀ i, 0 ≤ x i := fun i ↦ by
      fin_cases i <;> exact Real.sqrt_nonneg _
    have hx_ne : x ≠ 0 := by
      intro h0
      have h1 : Real.sqrt (M 1 1) = 0 := congr_fun h0 0
      linarith [Real.sqrt_pos.mpr h11]
    have hq := hscop x hx0 hx_ne
    rw [quadForm_fin2_sos hM h00.le h11.le] at hq
    dsimp [x] at hq
    have hsq : (Real.sqrt (M 0 0) * Real.sqrt (M 1 1) -
        Real.sqrt (M 1 1) * Real.sqrt (M 0 0)) ^ 2 = 0 := by ring
    rw [hsq, zero_add] at hq
    have hpos : 0 < Real.sqrt (M 1 1) * Real.sqrt (M 0 0) :=
      mul_pos (Real.sqrt_pos.mpr h11) (Real.sqrt_pos.mpr h00)
    nlinarith
  · rintro ⟨h00, h11, hα⟩ x hx0 hx_ne
    rw [quadForm_fin2_sos hM h00.le h11.le]
    have hsq : 0 ≤ (Real.sqrt (M 0 0) * x 0 - Real.sqrt (M 1 1) * x 1) ^ 2 := sq_nonneg _
    have hprod : 0 ≤ x 0 * x 1 := mul_nonneg (hx0 0) (hx0 1)
    by_cases hx0_pos : 0 < x 0 ∧ 0 < x 1
    · have h2 : 0 < 2 * (M 0 1 + Real.sqrt (M 0 0 * M 1 1)) * x 0 * x 1 := by
        have := mul_pos hα (mul_pos hx0_pos.1 hx0_pos.2)
        linarith
      linarith
    · have hzero : x 0 = 0 ∨ x 1 = 0 := by
        by_contra hnot
        push Not at hnot
        exact hx0_pos ⟨lt_of_le_of_ne (hx0 0) (Ne.symm hnot.1),
          lt_of_le_of_ne (hx0 1) (Ne.symm hnot.2)⟩
      rcases hzero with h0 | h1
      · have hx1_ne : x 1 ≠ 0 := by
          intro h1
          exact hx_ne (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
        have hx1_pos : 0 < x 1 := lt_of_le_of_ne (hx0 1) (Ne.symm hx1_ne)
        have hsq_pos : 0 < (Real.sqrt (M 0 0) * x 0 - Real.sqrt (M 1 1) * x 1) ^ 2 := by
          rw [h0, mul_zero, zero_sub, neg_sq]
          exact sq_pos_of_pos (mul_pos (Real.sqrt_pos.mpr h11) hx1_pos)
        nlinarith
      · have hx0_ne : x 0 ≠ 0 := by
          intro h0
          exact hx_ne (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
        have hx0_pos' : 0 < x 0 := lt_of_le_of_ne (hx0 0) (Ne.symm hx0_ne)
        have hsq_pos : 0 < (Real.sqrt (M 0 0) * x 0 - Real.sqrt (M 1 1) * x 1) ^ 2 := by
          rw [h1, mul_zero, sub_zero]
          exact sq_pos_of_pos (mul_pos (Real.sqrt_pos.mpr h00) hx0_pos')
        nlinarith

/-! ### Unit-Diagonal 3 × 3 Quadratic Form Helpers for Theorem 1.2 -/

private def unitQuad3 (u v w x0 x1 x2 : ℝ) : ℝ :=
  x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + 2 * (u - 1) * x0 * x1 + 2 * (v - 1) * x0 * x2 +
    2 * (w - 1) * x1 * x2

private lemma unitQuad3_complete_sq (u v w x0 x1 x2 : ℝ) :
    unitQuad3 u v w x0 x1 x2 =
      (x0 + (u - 1) * x1 + (v - 1) * x2) ^ 2 +
      u * (2 - u) * x1 ^ 2 + 2 * (u + v + w - 2 - u * v) * x1 * x2 + v * (2 - v) * x2 ^ 2 := by
  dsimp [unitQuad3]
  ring

private lemma unitQuad3_disc_identity (u v w : ℝ) :
    u * (2 - u) * (v * (2 - v)) - (u + v + w - 2 - u * v) ^ 2 =
      2 * u * v * w - (u + v + w - 2) ^ 2 := by
  ring

private lemma unitQuad3_two_ge_one (u v w x0 x1 x2 : ℝ) :
    unitQuad3 u v w x0 x1 x2 =
      x0 ^ 2 + 2 * (u - 1) * x0 * x1 + 2 * (v - 1) * x0 * x2 +
      (x1 - x2) ^ 2 + 2 * w * x1 * x2 := by
  dsimp [unitQuad3]
  ring

private lemma unitQuad3_binary_sos {u v w : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (x0 x1 x2 : ℝ) :
    unitQuad3 u v w x0 x1 x2 =
      (x0 + (u - 1) * x1 + (v - 1) * x2) ^ 2 +
      (Real.sqrt (u * (2 - u)) * x1 - Real.sqrt (v * (2 - v)) * x2) ^ 2 +
      2 * (u + v + w - 2 - u * v + Real.sqrt (u * (2 - u) * (v * (2 - v)))) * x1 * x2 := by
  have hA : 0 ≤ u * (2 - u) := mul_nonneg hu0 (by linarith)
  have hC : 0 ≤ v * (2 - v) := mul_nonneg hv0 (by linarith)
  rw [unitQuad3_complete_sq, Real.sqrt_mul hA]
  have hsA : Real.sqrt (u * (2 - u)) ^ 2 = u * (2 - u) := Real.sq_sqrt hA
  have hsC : Real.sqrt (v * (2 - v)) ^ 2 = v * (2 - v) := Real.sq_sqrt hC
  linear_combination -x1 ^ 2 * hsA - x2 ^ 2 * hsC

private lemma unitQuad3_sub_disc_nonneg {u v w : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hw0 : 0 ≤ w)
    (hcond : 0 ≤ u + v + w - 2 + Real.sqrt (2 * u * v * w)) :
    0 ≤ u + v + w - 2 - u * v + Real.sqrt (u * (2 - u) * (v * (2 - v))) := by
  set B := u + v + w - 2 - u * v
  set A := u * (2 - u)
  set C := v * (2 - v)
  have hA : 0 ≤ A := mul_nonneg hu0 (by linarith)
  have hC : 0 ≤ C := mul_nonneg hv0 (by linarith)
  by_cases hB : 0 ≤ B
  · exact add_nonneg hB (Real.sqrt_nonneg _)
  · push Not at hB
    have hAC_ge_B2 : B ^ 2 ≤ A * C := by
      by_cases hsum : u + v + w - 2 < 0
      · have h1 : 0 ≤ -(u + v + w - 2) := by linarith
        have h2 : -(u + v + w - 2) ≤ Real.sqrt (2 * u * v * w) := by linarith
        have hsq : (u + v + w - 2) ^ 2 ≤ 2 * u * v * w := by
          have h3 := mul_le_mul h2 h2 h1 (Real.sqrt_nonneg _)
          have h4 : 0 ≤ 2 * u * v * w := by positivity
          rwa [neg_mul_neg, ← sq, Real.mul_self_sqrt h4] at h3
        have hid := unitQuad3_disc_identity u v w
        linarith
      · push Not at hsum
        have hB_ge : -(u * v) ≤ B := by dsimp [B]; linarith
        have hB2_le : B ^ 2 ≤ (u * v) ^ 2 := by nlinarith
        have hAC_ge : (u * v) ^ 2 ≤ A * C := by
          dsimp [A, C]
          have h2u : u ≤ 2 - u := by linarith
          have h2v : v ≤ 2 - v := by linarith
          have hp1 : u * v ≤ (2 - u) * (2 - v) :=
            mul_le_mul h2u h2v hv0 (by linarith)
          have hp2 : 0 ≤ u * v := mul_nonneg hu0 hv0
          nlinarith
        exact hB2_le.trans hAC_ge
    have hsqrt_le : -B ≤ Real.sqrt (A * C) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ -B), neg_sq]
      exact Real.sqrt_le_sqrt hAC_ge_B2
    linarith

private lemma unitQuad3_sub_disc_pos {u v w : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hv0 : 0 < v) (hv1 : v < 1) (hw0 : 0 < w)
    (hcond : 0 < u + v + w - 2 + Real.sqrt (2 * u * v * w)) :
    0 < u + v + w - 2 - u * v + Real.sqrt (u * (2 - u) * (v * (2 - v))) := by
  set B := u + v + w - 2 - u * v
  set A := u * (2 - u)
  set C := v * (2 - v)
  have hA : 0 < A := mul_pos hu0 (by linarith)
  have hC : 0 < C := mul_pos hv0 (by linarith)
  by_cases hB : 0 ≤ B
  · exact add_pos_of_nonneg_of_pos hB (Real.sqrt_pos.mpr (mul_pos hA hC))
  · push Not at hB
    have hAC_gt_B2 : B ^ 2 < A * C := by
      by_cases hsum : u + v + w - 2 < 0
      · have h1 : 0 < -(u + v + w - 2) := by linarith
        have h2 : -(u + v + w - 2) < Real.sqrt (2 * u * v * w) := by linarith
        have hsq : (u + v + w - 2) ^ 2 < 2 * u * v * w := by
          have h3 := mul_lt_mul' h2.le h2 h1.le (Real.sqrt_pos.mpr (by positivity))
          have h4 : 0 ≤ 2 * u * v * w := by positivity
          rwa [neg_mul_neg, ← sq, Real.mul_self_sqrt h4] at h3
        have hid := unitQuad3_disc_identity u v w
        linarith
      · push Not at hsum
        have hB_ge : -(u * v) ≤ B := by dsimp [B]; linarith
        have hB2_le : B ^ 2 ≤ (u * v) ^ 2 := by nlinarith
        have hAC_gt : (u * v) ^ 2 < A * C := by
          dsimp [A, C]
          have h2u : u < 2 - u := by linarith
          have h2v : v < 2 - v := by linarith
          have hp1 : u * v < (2 - u) * (2 - v) :=
            mul_lt_mul'' h2u h2v hu0.le hv0.le
          have hp2 : 0 < u * v := mul_pos hu0 hv0
          nlinarith
        exact hB2_le.trans_lt hAC_gt
    have hsqrt_lt : -B < Real.sqrt (A * C) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ -B), neg_sq]
      exact Real.sqrt_lt_sqrt (sq_nonneg B) hAC_gt_B2
    linarith

private lemma unitQuad3_nonneg_pair {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hcond : 0 ≤ u + v + w - 2 + Real.sqrt (2 * u * v * w))
    (hcase : (1 ≤ u ∧ 1 ≤ v) ∨ (u < 1 ∧ v < 1))
    {x0 x1 x2 : ℝ} (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) :
    0 ≤ unitQuad3 u v w x0 x1 x2 := by
  rcases hcase with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
  · rw [unitQuad3_two_ge_one]
    have h1 : 0 ≤ 2 * (u - 1) * x0 * x1 := by
      have : 0 ≤ u - 1 := by linarith
      positivity
    have h2 : 0 ≤ 2 * (v - 1) * x0 * x2 := by
      have : 0 ≤ v - 1 := by linarith
      positivity
    have h3 : 0 ≤ 2 * w * x1 * x2 := by positivity
    nlinarith [sq_nonneg x0, sq_nonneg (x1 - x2)]
  · rw [unitQuad3_binary_sos hu hu1.le hv hv1.le]
    have hdisc := unitQuad3_sub_disc_nonneg hu hu1 hv hv1 hw hcond
    have hprod : 0 ≤ x1 * x2 := mul_nonneg hx1 hx2
    nlinarith [sq_nonneg (x0 + (u - 1) * x1 + (v - 1) * x2),
      sq_nonneg (Real.sqrt (u * (2 - u)) * x1 - Real.sqrt (v * (2 - v)) * x2)]

private lemma unitQuad3_pos_pair {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hcond : 0 < u + v + w - 2 + Real.sqrt (2 * u * v * w))
    (hcase : (1 ≤ u ∧ 1 ≤ v) ∨ (u < 1 ∧ v < 1))
    {x0 x1 x2 : ℝ} (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2)
    (hne : ¬ (x0 = 0 ∧ x1 = 0 ∧ x2 = 0)) :
    0 < unitQuad3 u v w x0 x1 x2 := by
  rcases hcase with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
  · rw [unitQuad3_two_ge_one]
    have h1 : 0 ≤ 2 * (u - 1) * x0 * x1 := by
      have : 0 ≤ u - 1 := by linarith
      positivity
    have h2 : 0 ≤ 2 * (v - 1) * x0 * x2 := by
      have : 0 ≤ v - 1 := by linarith
      positivity
    have h3 : 0 ≤ 2 * w * x1 * x2 := by positivity
    by_cases hx0_zero : x0 = 0
    · by_cases hx12_eq : x1 = x2
      · have hx1_pos : 0 < x1 := by
          refine lt_of_le_of_ne hx1 (Ne.symm fun h ↦ hne ⟨hx0_zero, h, ?_⟩)
          linarith
        have h3_pos : 0 < 2 * w * x1 * x2 := by
          rw [← hx12_eq]
          positivity
        nlinarith [sq_nonneg x0, sq_nonneg (x1 - x2)]
      · have hsq_pos : 0 < (x1 - x2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx12_eq)
        nlinarith [sq_nonneg x0]
    · have hsq0 : 0 < x0 ^ 2 := sq_pos_of_ne_zero hx0_zero
      nlinarith [sq_nonneg (x1 - x2)]
  · rw [unitQuad3_binary_sos hu.le hu1.le hv.le hv1.le]
    have hdisc := unitQuad3_sub_disc_pos hu hu1 hv hv1 hw hcond
    have hA : 0 < u * (2 - u) := mul_pos hu (by linarith)
    have hC : 0 < v * (2 - v) := mul_pos hv (by linarith)
    have hsq1 : 0 ≤ (x0 + (u - 1) * x1 + (v - 1) * x2) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (Real.sqrt (u * (2 - u)) * x1 - Real.sqrt (v * (2 - v)) * x2) ^ 2 :=
      sq_nonneg _
    have hprod : 0 ≤ x1 * x2 := mul_nonneg hx1 hx2
    by_cases hx12_pos : 0 < x1 ∧ 0 < x2
    · have hterm3 : 0 < 2 * (u + v + w - 2 - u * v +
          Real.sqrt (u * (2 - u) * (v * (2 - v)))) * x1 * x2 := by
        have := mul_pos hdisc (mul_pos hx12_pos.1 hx12_pos.2)
        linarith
      linarith
    · have hzero : x1 = 0 ∨ x2 = 0 := by
        by_contra hnot
        push Not at hnot
        exact hx12_pos ⟨lt_of_le_of_ne hx1 (Ne.symm hnot.1),
          lt_of_le_of_ne hx2 (Ne.symm hnot.2)⟩
      rcases hzero with h1 | h2
      · by_cases h2 : x2 = 0
        · have hx0_ne : x0 ≠ 0 := fun h0 ↦ hne ⟨h0, h1, h2⟩
          have hsq1_pos : 0 < (x0 + (u - 1) * x1 + (v - 1) * x2) ^ 2 := by
            rw [h1, h2]
            simpa using sq_pos_of_ne_zero hx0_ne
          nlinarith
        · have hx2_pos : 0 < x2 := lt_of_le_of_ne hx2 (Ne.symm h2)
          have hsq2_pos :
              0 < (Real.sqrt (u * (2 - u)) * x1 - Real.sqrt (v * (2 - v)) * x2) ^ 2 := by
            rw [h1, mul_zero, zero_sub, neg_sq]
            exact sq_pos_of_pos (mul_pos (Real.sqrt_pos.mpr hC) hx2_pos)
          nlinarith
      · by_cases h1 : x1 = 0
        · have hx0_ne : x0 ≠ 0 := fun h0 ↦ hne ⟨h0, h1, h2⟩
          have hsq1_pos : 0 < (x0 + (u - 1) * x1 + (v - 1) * x2) ^ 2 := by
            rw [h1, h2]
            simpa using sq_pos_of_ne_zero hx0_ne
          nlinarith
        · have hx1_pos : 0 < x1 := lt_of_le_of_ne hx1 (Ne.symm h1)
          have hsq2_pos :
              0 < (Real.sqrt (u * (2 - u)) * x1 - Real.sqrt (v * (2 - v)) * x2) ^ 2 := by
            rw [h2, mul_zero, sub_zero]
            exact sq_pos_of_pos (mul_pos (Real.sqrt_pos.mpr hA) hx1_pos)
          nlinarith

private lemma unitQuad3_nonneg_of_conds {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hcond : 0 ≤ u + v + w - 2 + Real.sqrt (2 * u * v * w))
    {x0 x1 x2 : ℝ} (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) :
    0 ≤ unitQuad3 u v w x0 x1 x2 := by
  by_cases h1 : (1 ≤ u ∧ 1 ≤ v) ∨ (u < 1 ∧ v < 1)
  · exact unitQuad3_nonneg_pair hu hv hw hcond h1 hx0 hx1 hx2
  · by_cases h2 : (1 ≤ u ∧ 1 ≤ w) ∨ (u < 1 ∧ w < 1)
    · have heq : unitQuad3 u v w x0 x1 x2 = unitQuad3 u w v x1 x0 x2 := by
        dsimp [unitQuad3]; ring
      have hcond' : 0 ≤ u + w + v - 2 + Real.sqrt (2 * u * w * v) := by
        rw [show u + w + v - 2 = u + v + w - 2 by ring,
          show 2 * u * w * v = 2 * u * v * w by ring]
        exact hcond
      rw [heq]
      exact unitQuad3_nonneg_pair hu hw hv hcond' h2 hx1 hx0 hx2
    · have h3 : (1 ≤ v ∧ 1 ≤ w) ∨ (v < 1 ∧ w < 1) := by
        rcases lt_or_ge u 1 with hu1 | hu1 <;>
          rcases lt_or_ge v 1 with hv1 | hv1 <;>
          rcases lt_or_ge w 1 with hw1 | hw1
        · exact Or.inr ⟨hv1, hw1⟩
        · exact absurd (Or.inr ⟨hu1, hv1⟩) h1
        · exact absurd (Or.inr ⟨hu1, hw1⟩) h2
        · exact Or.inl ⟨hv1, hw1⟩
        · exact Or.inr ⟨hv1, hw1⟩
        · exact absurd (Or.inl ⟨hu1, hw1⟩) h2
        · exact absurd (Or.inl ⟨hu1, hv1⟩) h1
        · exact Or.inl ⟨hv1, hw1⟩
      have heq : unitQuad3 u v w x0 x1 x2 = unitQuad3 v w u x2 x0 x1 := by
        dsimp [unitQuad3]; ring
      have hcond' : 0 ≤ v + w + u - 2 + Real.sqrt (2 * v * w * u) := by
        rw [show v + w + u - 2 = u + v + w - 2 by ring,
          show 2 * v * w * u = 2 * u * v * w by ring]
        exact hcond
      rw [heq]
      exact unitQuad3_nonneg_pair hv hw hu hcond' h3 hx2 hx0 hx1

private lemma unitQuad3_pos_of_conds {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hcond : 0 < u + v + w - 2 + Real.sqrt (2 * u * v * w))
    {x0 x1 x2 : ℝ} (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2)
    (hne : ¬ (x0 = 0 ∧ x1 = 0 ∧ x2 = 0)) :
    0 < unitQuad3 u v w x0 x1 x2 := by
  by_cases h1 : (1 ≤ u ∧ 1 ≤ v) ∨ (u < 1 ∧ v < 1)
  · exact unitQuad3_pos_pair hu hv hw hcond h1 hx0 hx1 hx2 hne
  · by_cases h2 : (1 ≤ u ∧ 1 ≤ w) ∨ (u < 1 ∧ w < 1)
    · have heq : unitQuad3 u v w x0 x1 x2 = unitQuad3 u w v x1 x0 x2 := by
        dsimp [unitQuad3]; ring
      have hcond' : 0 < u + w + v - 2 + Real.sqrt (2 * u * w * v) := by
        rw [show u + w + v - 2 = u + v + w - 2 by ring,
          show 2 * u * w * v = 2 * u * v * w by ring]
        exact hcond
      rw [heq]
      exact unitQuad3_pos_pair hu hw hv hcond' h2 hx1 hx0 hx2
        (fun ⟨h1', h0, h2'⟩ ↦ hne ⟨h0, h1', h2'⟩)
    · have h3 : (1 ≤ v ∧ 1 ≤ w) ∨ (v < 1 ∧ w < 1) := by
        rcases lt_or_ge u 1 with hu1 | hu1 <;>
          rcases lt_or_ge v 1 with hv1 | hv1 <;>
          rcases lt_or_ge w 1 with hw1 | hw1
        · exact Or.inr ⟨hv1, hw1⟩
        · exact absurd (Or.inr ⟨hu1, hv1⟩) h1
        · exact absurd (Or.inr ⟨hu1, hw1⟩) h2
        · exact Or.inl ⟨hv1, hw1⟩
        · exact Or.inr ⟨hv1, hw1⟩
        · exact absurd (Or.inl ⟨hu1, hw1⟩) h2
        · exact absurd (Or.inl ⟨hu1, hv1⟩) h1
        · exact Or.inl ⟨hv1, hw1⟩
      have heq : unitQuad3 u v w x0 x1 x2 = unitQuad3 v w u x2 x0 x1 := by
        dsimp [unitQuad3]; ring
      have hcond' : 0 < v + w + u - 2 + Real.sqrt (2 * v * w * u) := by
        rw [show v + w + u - 2 = u + v + w - 2 by ring,
          show 2 * v * w * u = 2 * u * v * w by ring]
        exact hcond
      rw [heq]
      exact unitQuad3_pos_pair hv hw hu hcond' h3 hx2 hx0 hx1
        (fun ⟨h2', h0, h1'⟩ ↦ hne ⟨h0, h1', h2'⟩)

private lemma exists_neg_unitQuad3_pair {u v w : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hw0 : 0 ≤ w)
    (hneg : u + v + w - 2 + Real.sqrt (2 * u * v * w) < 0) :
    ∃ x0 x1 x2 : ℝ, 0 < x0 ∧ 0 < x1 ∧ 0 < x2 ∧ unitQuad3 u v w x0 x1 x2 < 0 := by
  set B := u + v + w - 2 - u * v
  set A := u * (2 - u)
  set C := v * (2 - v)
  have hA : 0 ≤ A := mul_nonneg hu0 (by linarith)
  have hC : 0 ≤ C := mul_nonneg hv0 (by linarith)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (2 * u * v * w) := Real.sqrt_nonneg _
  have hsum_neg : u + v + w - 2 < 0 := by linarith
  have hB_neg : B < 0 := by
    dsimp [B]
    have : 0 ≤ u * v := mul_nonneg hu0 hv0
    linarith
  have hAC_lt_B2 : A * C < B ^ 2 := by
    have h1 : Real.sqrt (2 * u * v * w) < -(u + v + w - 2) := by linarith
    have hsq : 2 * u * v * w < (u + v + w - 2) ^ 2 := by
      have h2 := mul_lt_mul' h1.le h1 hsqrt_nonneg (by linarith)
      have h3 : 0 ≤ 2 * u * v * w := by positivity
      rwa [neg_mul_neg, Real.mul_self_sqrt h3, ← sq] at h2
    have hid := unitQuad3_disc_identity u v w
    linarith
  have hdisc_neg : B + Real.sqrt (A * C) < 0 := by
    have hsqrt_lt : Real.sqrt (A * C) < -B := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ -B), neg_sq]
      exact Real.sqrt_lt_sqrt (mul_nonneg hA hC) hAC_lt_B2
    linarith
  by_cases hA0 : A = 0
  · let x1 : ℝ := 1 - C / (2 * B)
    let x2 : ℝ := 1
    let x0 : ℝ := (1 - u) * x1 + (1 - v) * x2
    have hx1 : 0 < x1 := by
      dsimp [x1]
      have : C / (2 * B) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hC (by linarith)
      linarith
    have hx2 : 0 < x2 := by dsimp [x2]; norm_num
    have hx0 : 0 < x0 := add_pos (mul_pos (by linarith) hx1) (mul_pos (by linarith) hx2)
    refine ⟨x0, x1, x2, hx0, hx1, hx2, ?_⟩
    rw [unitQuad3_complete_sq]
    have hsq0 : (x0 + (u - 1) * x1 + (v - 1) * x2) ^ 2 = 0 := by dsimp [x0]; ring
    change (x0 + (u - 1) * x1 + (v - 1) * x2) ^ 2 + A * x1 ^ 2 + 2 * B * x1 * x2 + C * x2 ^ 2 < 0
    rw [hsq0, hA0]
    dsimp [x1, x2]
    have hBne : B ≠ 0 := hB_neg.ne
    have hval : 0 + 0 * (1 - C / (2 * B)) ^ 2 + 2 * B * (1 - C / (2 * B)) * 1 + C * 1 ^ 2 =
        2 * B := by
      field_simp
      ring
    linarith
  · by_cases hC0 : C = 0
    · let x1 : ℝ := 1
      let x2 : ℝ := 1 - A / (2 * B)
      let x0 : ℝ := (1 - u) * x1 + (1 - v) * x2
      have hx1 : 0 < x1 := by dsimp [x1]; norm_num
      have hx2 : 0 < x2 := by
        dsimp [x2]
        have : A / (2 * B) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hA (by linarith)
        linarith
      have hx0 : 0 < x0 := add_pos (mul_pos (by linarith) hx1) (mul_pos (by linarith) hx2)
      refine ⟨x0, x1, x2, hx0, hx1, hx2, ?_⟩
      rw [unitQuad3_complete_sq]
      have hsq0 : (x0 + (u - 1) * x1 + (v - 1) * x2) ^ 2 = 0 := by dsimp [x0]; ring
      change (x0 + (u - 1) * x1 + (v - 1) * x2) ^ 2 + A * x1 ^ 2 + 2 * B * x1 * x2 + C * x2 ^ 2 < 0
      rw [hsq0, hC0]
      dsimp [x1, x2]
      have hBne : B ≠ 0 := hB_neg.ne
      have hval : 0 + A * 1 ^ 2 + 2 * B * 1 * (1 - A / (2 * B)) +
          0 * (1 - A / (2 * B)) ^ 2 = 2 * B := by
        field_simp
        ring
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      let x1 : ℝ := Real.sqrt C
      let x2 : ℝ := Real.sqrt A
      let x0 : ℝ := (1 - u) * x1 + (1 - v) * x2
      have hx1 : 0 < x1 := Real.sqrt_pos.mpr hC_pos
      have hx2 : 0 < x2 := Real.sqrt_pos.mpr hA_pos
      have hx0 : 0 < x0 := add_pos (mul_pos (by linarith) hx1) (mul_pos (by linarith) hx2)
      refine ⟨x0, x1, x2, hx0, hx1, hx2, ?_⟩
      rw [unitQuad3_binary_sos hu0 hu1.le hv0 hv1.le]
      have hsq1 : (x0 + (u - 1) * x1 + (v - 1) * x2) ^ 2 = 0 := by dsimp [x0]; ring
      have hsq2 : (Real.sqrt A * x1 - Real.sqrt C * x2) ^ 2 = 0 := by dsimp [x1, x2]; ring
      change (x0 + (u - 1) * x1 + (v - 1) * x2) ^ 2 +
        (Real.sqrt A * x1 - Real.sqrt C * x2) ^ 2 +
        2 * (B + Real.sqrt (A * C)) * x1 * x2 < 0
      rw [hsq1, hsq2]
      have hprod : 0 < x1 * x2 := mul_pos hx1 hx2
      nlinarith

private lemma exists_nonpos_unitQuad3_pair {u v w : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hv0 : 0 < v) (hv1 : v < 1) (hw0 : 0 < w)
    (hnonpos : u + v + w - 2 + Real.sqrt (2 * u * v * w) ≤ 0) :
    ∃ x0 x1 x2 : ℝ, 0 < x0 ∧ 0 < x1 ∧ 0 < x2 ∧ unitQuad3 u v w x0 x1 x2 ≤ 0 := by
  set B := u + v + w - 2 - u * v
  set A := u * (2 - u)
  set C := v * (2 - v)
  have hA : 0 < A := mul_pos hu0 (by linarith)
  have hC : 0 < C := mul_pos hv0 (by linarith)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (2 * u * v * w) := Real.sqrt_nonneg _
  have hB_neg : B < 0 := by
    dsimp [B]
    have : 0 < u * v := mul_pos hu0 hv0
    linarith
  have hAC_le_B2 : A * C ≤ B ^ 2 := by
    have h1 : Real.sqrt (2 * u * v * w) ≤ -(u + v + w - 2) := by linarith
    have hsq : 2 * u * v * w ≤ (u + v + w - 2) ^ 2 := by
      have h2 := mul_le_mul h1 h1 hsqrt_nonneg (by linarith)
      have h3 : 0 ≤ 2 * u * v * w := by positivity
      rwa [neg_mul_neg, Real.mul_self_sqrt h3, ← sq] at h2
    have hid := unitQuad3_disc_identity u v w
    linarith
  have hdisc_nonpos : B + Real.sqrt (A * C) ≤ 0 := by
    have hsqrt_le : Real.sqrt (A * C) ≤ -B := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ -B), neg_sq]
      exact Real.sqrt_le_sqrt hAC_le_B2
    linarith
  let x1 : ℝ := Real.sqrt C
  let x2 : ℝ := Real.sqrt A
  let x0 : ℝ := (1 - u) * x1 + (1 - v) * x2
  have hx1 : 0 < x1 := Real.sqrt_pos.mpr hC
  have hx2 : 0 < x2 := Real.sqrt_pos.mpr hA
  have hx0 : 0 < x0 := add_pos (mul_pos (by linarith) hx1) (mul_pos (by linarith) hx2)
  refine ⟨x0, x1, x2, hx0, hx1, hx2, ?_⟩
  rw [unitQuad3_binary_sos hu0.le hu1.le hv0.le hv1.le]
  have hsq1 : (x0 + (u - 1) * x1 + (v - 1) * x2) ^ 2 = 0 := by dsimp [x0]; ring
  have hsq2 : (Real.sqrt A * x1 - Real.sqrt C * x2) ^ 2 = 0 := by dsimp [x1, x2]; ring
  change (x0 + (u - 1) * x1 + (v - 1) * x2) ^ 2 +
    (Real.sqrt A * x1 - Real.sqrt C * x2) ^ 2 +
    2 * (B + Real.sqrt (A * C)) * x1 * x2 ≤ 0
  rw [hsq1, hsq2]
  have hprod : 0 < x1 * x2 := mul_pos hx1 hx2
  nlinarith

/-! ### 3 × 3 Principal Submatrix Extraction and Rescaling for Theorem 1.2 -/

private def subMat2 (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![M i i, M i j], ![M j i, M j j]]

private lemma isSymm_subMat2 {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) (i j : Fin 3) :
    (subMat2 M i j).IsSymm := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [subMat2, hM.apply i j]

private lemma isCopositive_subMat2 {M : Matrix (Fin 3) (Fin 3) ℝ} (hcop : M.IsCopositive)
    {i j : Fin 3} (hij : i ≠ j) : (subMat2 M i j).IsCopositive := by
  intro y hy0
  let x : Fin 3 → ℝ := Pi.single i (y 0) + Pi.single j (y 1)
  have hx0 : ∀ k, 0 ≤ x k := by
    intro k
    dsimp [x]
    by_cases hki : k = i
    · subst hki; simp [Pi.single_eq_of_ne hij, hy0 0]
    · by_cases hkj : k = j
      · subst hkj; simp [Pi.single_eq_of_ne (Ne.symm hij), hy0 1]
      · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
  have hq := hcop x hx0
  have heq : y ⬝ᵥ (subMat2 M i j *ᵥ y) = x ⬝ᵥ (M *ᵥ x) := by
    dsimp [x, subMat2]
    simp only [mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct_mulVec_single]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  linarith

private lemma isStrictlyCopositive_subMat2 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hscop : IsStrictlyCopositiveMatrix M) {i j : Fin 3} (hij : i ≠ j) :
    IsStrictlyCopositiveMatrix (subMat2 M i j) := by
  intro y hy0 hy_ne
  let x : Fin 3 → ℝ := Pi.single i (y 0) + Pi.single j (y 1)
  have hx0 : ∀ k, 0 ≤ x k := by
    intro k
    dsimp [x]
    by_cases hki : k = i
    · subst hki; simp [Pi.single_eq_of_ne hij, hy0 0]
    · by_cases hkj : k = j
      · subst hkj; simp [Pi.single_eq_of_ne (Ne.symm hij), hy0 1]
      · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
  have hx_ne : x ≠ 0 := by
    intro h0
    apply hy_ne
    ext a
    fin_cases a
    · have hi : x i = 0 := congr_fun h0 i
      dsimp [x] at hi
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero] at hi
      exact hi
    · have hj : x j = 0 := congr_fun h0 j
      dsimp [x] at hj
      rw [Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_same, zero_add] at hj
      exact hj
  have hq := hscop x hx0 hx_ne
  have heq : y ⬝ᵥ (subMat2 M i j *ᵥ y) = x ⬝ᵥ (M *ᵥ x) := by
    dsimp [x, subMat2]
    simp only [mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct_mulVec_single]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  linarith

private lemma quadForm_fin3_eq {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (x : Fin 3 → ℝ) :
    x ⬝ᵥ (M *ᵥ x) =
      M 0 0 * x 0 ^ 2 + M 1 1 * x 1 ^ 2 + M 2 2 * x 2 ^ 2 +
      2 * M 0 1 * x 0 * x 1 + 2 * M 0 2 * x 0 * x 2 + 2 * M 1 2 * x 1 * x 2 := by
  have h10 : M 1 0 = M 0 1 := hM.apply 0 1
  have h20 : M 2 0 = M 0 2 := hM.apply 0 2
  have h21 : M 2 1 = M 1 2 := hM.apply 1 2
  simp only [dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

private lemma quadForm_fin3_eq_unitQuad3 {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (h00 : 0 < M 0 0) (h11 : 0 < M 1 1) (h22 : 0 < M 2 2) (x : Fin 3 → ℝ) :
    let s0 := Real.sqrt (M 0 0)
    let s1 := Real.sqrt (M 1 1)
    let s2 := Real.sqrt (M 2 2)
    let α := M 0 1 + Real.sqrt (M 0 0 * M 1 1)
    let β := M 0 2 + Real.sqrt (M 0 0 * M 2 2)
    let γ := M 1 2 + Real.sqrt (M 1 1 * M 2 2)
    x ⬝ᵥ (M *ᵥ x) =
      unitQuad3 (α / (s0 * s1)) (β / (s0 * s2)) (γ / (s1 * s2))
        (s0 * x 0) (s1 * x 1) (s2 * x 2) := by
  intro s0 s1 s2 α β γ
  rw [quadForm_fin3_eq hM, unitQuad3]
  have hq0 : (s0 * x 0) ^ 2 = M 0 0 * x 0 ^ 2 := by
    dsimp [s0]; rw [mul_pow, Real.sq_sqrt h00.le]
  have hq1 : (s1 * x 1) ^ 2 = M 1 1 * x 1 ^ 2 := by
    dsimp [s1]; rw [mul_pow, Real.sq_sqrt h11.le]
  have hq2 : (s2 * x 2) ^ 2 = M 2 2 * x 2 ^ 2 := by
    dsimp [s2]; rw [mul_pow, Real.sq_sqrt h22.le]
  rw [hq0, hq1, hq2]
  dsimp [α, β, γ, s0, s1, s2]
  have hs0_ne : Real.sqrt (M 0 0) ≠ 0 := (Real.sqrt_pos.mpr h00).ne'
  have hs1_ne : Real.sqrt (M 1 1) ≠ 0 := (Real.sqrt_pos.mpr h11).ne'
  have hs2_ne : Real.sqrt (M 2 2) ≠ 0 := (Real.sqrt_pos.mpr h22).ne'
  rw [Real.sqrt_mul h00.le (M 1 1), Real.sqrt_mul h00.le (M 2 2), Real.sqrt_mul h11.le (M 2 2)]
  field_simp
  ring

private lemma fin3_seventh_cond_eq_scale {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h00 : 0 < M 0 0) (h11 : 0 < M 1 1) (h22 : 0 < M 2 2) :
    let s0 := Real.sqrt (M 0 0)
    let s1 := Real.sqrt (M 1 1)
    let s2 := Real.sqrt (M 2 2)
    let α := M 0 1 + Real.sqrt (M 0 0 * M 1 1)
    let β := M 0 2 + Real.sqrt (M 0 0 * M 2 2)
    let γ := M 1 2 + Real.sqrt (M 1 1 * M 2 2)
    let u := α / (s0 * s1)
    let v := β / (s0 * s2)
    let w := γ / (s1 * s2)
    α * s2 + β * s1 + γ * s0 - 2 * Real.sqrt (M 0 0 * M 1 1 * M 2 2) +
        Real.sqrt (2 * α * β * γ) =
      s0 * s1 * s2 * (u + v + w - 2 + Real.sqrt (2 * u * v * w)) := by
  intro s0 s1 s2 α β γ u v w
  have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr h00
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr h11
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr h22
  have hs_prod : Real.sqrt (M 0 0 * M 1 1 * M 2 2) = s0 * s1 * s2 := by
    dsimp [s0, s1, s2]
    rw [Real.sqrt_mul (mul_nonneg h00.le h11.le), Real.sqrt_mul h00.le]
  have h2uvw : 2 * α * β * γ = (s0 * s1 * s2) ^ 2 * (2 * u * v * w) := by
    dsimp [u, v, w]
    have hs0_ne : s0 ≠ 0 := hs0_pos.ne'
    have hs1_ne : s1 ≠ 0 := hs1_pos.ne'
    have hs2_ne : s2 ≠ 0 := hs2_pos.ne'
    field_simp
  have hsqrt_2αβγ : Real.sqrt (2 * α * β * γ) = s0 * s1 * s2 * Real.sqrt (2 * u * v * w) := by
    rw [h2uvw, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mul_pos (mul_pos hs0_pos hs1_pos) hs2_pos).le]
  rw [hs_prod, hsqrt_2αβγ]
  dsimp [u, v, w]
  have hs0_ne : s0 ≠ 0 := hs0_pos.ne'
  have hs1_ne : s1 ≠ 0 := hs1_pos.ne'
  have hs2_ne : s2 ≠ 0 := hs2_pos.ne'
  field_simp

/-- **Theorem 1.2 (`\label{thm:12}`, `3 × 3` strictly copositive case, `main.tex:185-190`)**:
A symmetric `3 × 3` matrix `M` is strictly copositive if and only if
`0 < M 0 0`, `0 < M 1 1`, `0 < M 2 2`, `0 < α`, `0 < β`, `0 < γ`, and
`0 < α √(M 2 2) + β √(M 1 1) + γ √(M 0 0) - 2 √(M 0 0 * M 1 1 * M 2 2) + √(2 α β γ)`. -/
theorem thm12_fin3_isStrictlyCopositive_iff {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    let α := M 0 1 + Real.sqrt (M 0 0 * M 1 1)
    let β := M 0 2 + Real.sqrt (M 0 0 * M 2 2)
    let γ := M 1 2 + Real.sqrt (M 1 1 * M 2 2)
    IsStrictlyCopositiveMatrix M ↔
      0 < M 0 0 ∧ 0 < M 1 1 ∧ 0 < M 2 2 ∧ 0 < α ∧ 0 < β ∧ 0 < γ ∧
      0 < α * Real.sqrt (M 2 2) + β * Real.sqrt (M 1 1) + γ * Real.sqrt (M 0 0) -
        2 * Real.sqrt (M 0 0 * M 1 1 * M 2 2) + Real.sqrt (2 * α * β * γ) := by
  intro α β γ
  set s0 := Real.sqrt (M 0 0)
  set s1 := Real.sqrt (M 1 1)
  set s2 := Real.sqrt (M 2 2)
  set u := α / (s0 * s1)
  set v := β / (s0 * s2)
  set w := γ / (s1 * s2)
  constructor
  · intro hscop
    have h01 := (thm12_fin2_isStrictlyCopositive_iff (isSymm_subMat2 hM 0 1)).mp
      (isStrictlyCopositive_subMat2 hscop (by decide))
    have h02 := (thm12_fin2_isStrictlyCopositive_iff (isSymm_subMat2 hM 0 2)).mp
      (isStrictlyCopositive_subMat2 hscop (by decide))
    have h12 := (thm12_fin2_isStrictlyCopositive_iff (isSymm_subMat2 hM 1 2)).mp
      (isStrictlyCopositive_subMat2 hscop (by decide))
    simp only [subMat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01 h02 h12
    obtain ⟨h00, h11, hα⟩ := h01
    obtain ⟨_, h22, hβ⟩ := h02
    obtain ⟨_, _, hγ⟩ := h12
    refine ⟨h00, h11, h22, hα, hβ, hγ, ?_⟩
    have hs0 : 0 < s0 := Real.sqrt_pos.mpr h00
    have hs1 : 0 < s1 := Real.sqrt_pos.mpr h11
    have hs2 : 0 < s2 := Real.sqrt_pos.mpr h22
    have hu : 0 < u := div_pos hα (mul_pos hs0 hs1)
    have hv : 0 < v := div_pos hβ (mul_pos hs0 hs2)
    have hw : 0 < w := div_pos hγ (mul_pos hs1 hs2)
    rw [fin3_seventh_cond_eq_scale h00 h11 h22]
    refine mul_pos (mul_pos (mul_pos hs0 hs1) hs2) ?_
    by_contra hnonpos
    push Not at hnonpos
    have hsum_le2 : u + v + w ≤ 2 := by
      have : 0 ≤ Real.sqrt (2 * u * v * w) := Real.sqrt_nonneg _
      linarith
    have hpair_lt1 : (u < 1 ∧ v < 1) ∨ (u < 1 ∧ w < 1) ∨ (v < 1 ∧ w < 1) := by
      rcases lt_or_ge u 1 with hu1 | hu1 <;>
        rcases lt_or_ge v 1 with hv1 | hv1 <;>
        rcases lt_or_ge w 1 with hw1 | hw1
      · exact Or.inl ⟨hu1, hv1⟩
      · exact Or.inl ⟨hu1, hv1⟩
      · exact Or.inr (Or.inl ⟨hu1, hw1⟩)
      · linarith
      · exact Or.inr (Or.inr ⟨hv1, hw1⟩)
      · linarith
      · linarith
      · linarith
    have hex_unit : ∃ y0 y1 y2 : ℝ, 0 < y0 ∧ 0 < y1 ∧ 0 < y2 ∧
        unitQuad3 u v w y0 y1 y2 ≤ 0 := by
      rcases hpair_lt1 with ⟨hu1, hv1⟩ | ⟨hu1, hw1⟩ | ⟨hv1, hw1⟩
      · exact exists_nonpos_unitQuad3_pair hu hu1 hv hv1 hw hnonpos
      · have hnonpos' : u + w + v - 2 + Real.sqrt (2 * u * w * v) ≤ 0 := by
          rw [show u + w + v - 2 = u + v + w - 2 by ring,
            show 2 * u * w * v = 2 * u * v * w by ring]
          exact hnonpos
        obtain ⟨y1, y0, y2, hy1, hy0, hy2, hq⟩ :=
          exists_nonpos_unitQuad3_pair hu hu1 hw hw1 hv hnonpos'
        refine ⟨y0, y1, y2, hy0, hy1, hy2, ?_⟩
        rw [show unitQuad3 u v w y0 y1 y2 = unitQuad3 u w v y1 y0 y2 by dsimp [unitQuad3]; ring]
        exact hq
      · have hnonpos' : v + w + u - 2 + Real.sqrt (2 * v * w * u) ≤ 0 := by
          rw [show v + w + u - 2 = u + v + w - 2 by ring,
            show 2 * v * w * u = 2 * u * v * w by ring]
          exact hnonpos
        obtain ⟨y2, y0, y1, hy2, hy0, hy1, hq⟩ :=
          exists_nonpos_unitQuad3_pair hv hv1 hw hw1 hu hnonpos'
        refine ⟨y0, y1, y2, hy0, hy1, hy2, ?_⟩
        rw [show unitQuad3 u v w y0 y1 y2 = unitQuad3 v w u y2 y0 y1 by dsimp [unitQuad3]; ring]
        exact hq
    obtain ⟨y0, y1, y2, hy0, hy1, hy2, hq_le⟩ := hex_unit
    let x : Fin 3 → ℝ := ![y0 / s0, y1 / s1, y2 / s2]
    have hx0 : ∀ i, 0 ≤ x i := by
      intro i
      fin_cases i
      · exact (div_pos hy0 hs0).le
      · exact (div_pos hy1 hs1).le
      · exact (div_pos hy2 hs2).le
    have hx_ne : x ≠ 0 := by
      intro h0
      have := congr_fun h0 0
      dsimp [x] at this
      linarith [div_pos hy0 hs0]
    have hq_pos := hscop x hx0 hx_ne
    rw [quadForm_fin3_eq_unitQuad3 hM h00 h11 h22 x] at hq_pos
    dsimp [x] at hq_pos
    rw [mul_div_cancel₀ _ hs0.ne', mul_div_cancel₀ _ hs1.ne', mul_div_cancel₀ _ hs2.ne'] at hq_pos
    exact lt_irrefl 0 (hq_pos.trans_le hq_le)
  · rintro ⟨h00, h11, h22, hα, hβ, hγ, h7⟩ x hx0 hx_ne
    have hs0 : 0 < s0 := Real.sqrt_pos.mpr h00
    have hs1 : 0 < s1 := Real.sqrt_pos.mpr h11
    have hs2 : 0 < s2 := Real.sqrt_pos.mpr h22
    have hu : 0 < u := div_pos hα (mul_pos hs0 hs1)
    have hv : 0 < v := div_pos hβ (mul_pos hs0 hs2)
    have hw : 0 < w := div_pos hγ (mul_pos hs1 hs2)
    rw [fin3_seventh_cond_eq_scale h00 h11 h22] at h7
    have hcond : 0 < u + v + w - 2 + Real.sqrt (2 * u * v * w) :=
      pos_of_mul_pos_right h7 (mul_pos (mul_pos hs0 hs1) hs2).le
    rw [quadForm_fin3_eq_unitQuad3 hM h00 h11 h22 x]
    refine unitQuad3_pos_of_conds hu hv hw hcond
      (mul_nonneg hs0.le (hx0 0)) (mul_nonneg hs1.le (hx0 1)) (mul_nonneg hs2.le (hx0 2)) ?_
    rintro ⟨h0, h1, h2⟩
    have hx0' : x 0 = 0 := (mul_eq_zero.mp h0).resolve_left hs0.ne'
    have hx1' : x 1 = 0 := (mul_eq_zero.mp h1).resolve_left hs1.ne'
    have hx2' : x 2 = 0 := (mul_eq_zero.mp h2).resolve_left hs2.ne'
    exact hx_ne (funext fun i ↦ by fin_cases i <;> assumption)

/-- **Theorem 1.2 (`\label{thm:12}`, `3 × 3` copositive case, `main.tex:185-190`)**:
A symmetric `3 × 3` matrix `M` is copositive if and only if
`0 ≤ M 0 0`, `0 ≤ M 1 1`, `0 ≤ M 2 2`, `0 ≤ α`, `0 ≤ β`, `0 ≤ γ`, and
`0 ≤ α √(M 2 2) + β √(M 1 1) + γ √(M 0 0) - 2 √(M 0 0 * M 1 1 * M 2 2) + √(2 α β γ)`. -/
theorem thm12_fin3_isCopositive_iff {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    let α := M 0 1 + Real.sqrt (M 0 0 * M 1 1)
    let β := M 0 2 + Real.sqrt (M 0 0 * M 2 2)
    let γ := M 1 2 + Real.sqrt (M 1 1 * M 2 2)
    M.IsCopositive ↔
      0 ≤ M 0 0 ∧ 0 ≤ M 1 1 ∧ 0 ≤ M 2 2 ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
      0 ≤ α * Real.sqrt (M 2 2) + β * Real.sqrt (M 1 1) + γ * Real.sqrt (M 0 0) -
        2 * Real.sqrt (M 0 0 * M 1 1 * M 2 2) + Real.sqrt (2 * α * β * γ) := by
  intro α β γ
  set s0 := Real.sqrt (M 0 0)
  set s1 := Real.sqrt (M 1 1)
  set s2 := Real.sqrt (M 2 2)
  set u := α / (s0 * s1)
  set v := β / (s0 * s2)
  set w := γ / (s1 * s2)
  constructor
  · intro hcop
    have h01 := (thm12_fin2_isCopositive_iff (isSymm_subMat2 hM 0 1)).mp
      (isCopositive_subMat2 hcop (by decide))
    have h02 := (thm12_fin2_isCopositive_iff (isSymm_subMat2 hM 0 2)).mp
      (isCopositive_subMat2 hcop (by decide))
    have h12 := (thm12_fin2_isCopositive_iff (isSymm_subMat2 hM 1 2)).mp
      (isCopositive_subMat2 hcop (by decide))
    simp only [subMat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01 h02 h12
    obtain ⟨h00, h11, hα⟩ := h01
    obtain ⟨_, h22, hβ⟩ := h02
    obtain ⟨_, _, hγ⟩ := h12
    refine ⟨h00, h11, h22, hα, hβ, hγ, ?_⟩
    by_cases h0 : M 0 0 = 0
    · simp only [h0, zero_mul, Real.sqrt_zero, mul_zero, sub_zero]
      positivity
    · by_cases h1 : M 1 1 = 0
      · simp only [h1, mul_zero, zero_mul, Real.sqrt_zero, sub_zero]
        positivity
      · by_cases h2 : M 2 2 = 0
        · simp only [h2, mul_zero, Real.sqrt_zero, sub_zero]
          positivity
        · have h00_pos : 0 < M 0 0 := lt_of_le_of_ne h00 (Ne.symm h0)
          have h11_pos : 0 < M 1 1 := lt_of_le_of_ne h11 (Ne.symm h1)
          have h22_pos : 0 < M 2 2 := lt_of_le_of_ne h22 (Ne.symm h2)
          have hs0 : 0 < s0 := Real.sqrt_pos.mpr h00_pos
          have hs1 : 0 < s1 := Real.sqrt_pos.mpr h11_pos
          have hs2 : 0 < s2 := Real.sqrt_pos.mpr h22_pos
          have hu : 0 ≤ u := div_nonneg hα (mul_pos hs0 hs1).le
          have hv : 0 ≤ v := div_nonneg hβ (mul_pos hs0 hs2).le
          have hw : 0 ≤ w := div_nonneg hγ (mul_pos hs1 hs2).le
          rw [fin3_seventh_cond_eq_scale h00_pos h11_pos h22_pos]
          refine mul_nonneg (mul_pos (mul_pos hs0 hs1) hs2).le ?_
          by_contra hneg
          push Not at hneg
          have hsum_lt2 : u + v + w < 2 := by
            have : 0 ≤ Real.sqrt (2 * u * v * w) := Real.sqrt_nonneg _
            linarith
          have hpair_lt1 : (u < 1 ∧ v < 1) ∨ (u < 1 ∧ w < 1) ∨ (v < 1 ∧ w < 1) := by
            rcases lt_or_ge u 1 with hu1 | hu1 <;>
              rcases lt_or_ge v 1 with hv1 | hv1 <;>
              rcases lt_or_ge w 1 with hw1 | hw1
            · exact Or.inl ⟨hu1, hv1⟩
            · exact Or.inl ⟨hu1, hv1⟩
            · exact Or.inr (Or.inl ⟨hu1, hw1⟩)
            · linarith
            · exact Or.inr (Or.inr ⟨hv1, hw1⟩)
            · linarith
            · linarith
            · linarith
          have hex_unit : ∃ y0 y1 y2 : ℝ, 0 < y0 ∧ 0 < y1 ∧ 0 < y2 ∧
              unitQuad3 u v w y0 y1 y2 < 0 := by
            rcases hpair_lt1 with ⟨hu1, hv1⟩ | ⟨hu1, hw1⟩ | ⟨hv1, hw1⟩
            · exact exists_neg_unitQuad3_pair hu hu1 hv hv1 hw hneg
            · have hneg' : u + w + v - 2 + Real.sqrt (2 * u * w * v) < 0 := by
                rw [show u + w + v - 2 = u + v + w - 2 by ring,
                  show 2 * u * w * v = 2 * u * v * w by ring]
                exact hneg
              obtain ⟨y1, y0, y2, hy1, hy0, hy2, hq⟩ :=
                exists_neg_unitQuad3_pair hu hu1 hw hw1 hv hneg'
              refine ⟨y0, y1, y2, hy0, hy1, hy2, ?_⟩
              rw [show unitQuad3 u v w y0 y1 y2 = unitQuad3 u w v y1 y0 y2 by
                dsimp [unitQuad3]; ring]
              exact hq
            · have hneg' : v + w + u - 2 + Real.sqrt (2 * v * w * u) < 0 := by
                rw [show v + w + u - 2 = u + v + w - 2 by ring,
                  show 2 * v * w * u = 2 * u * v * w by ring]
                exact hneg
              obtain ⟨y2, y0, y1, hy2, hy0, hy1, hq⟩ :=
                exists_neg_unitQuad3_pair hv hv1 hw hw1 hu hneg'
              refine ⟨y0, y1, y2, hy0, hy1, hy2, ?_⟩
              rw [show unitQuad3 u v w y0 y1 y2 = unitQuad3 v w u y2 y0 y1 by
                dsimp [unitQuad3]; ring]
              exact hq
          obtain ⟨y0, y1, y2, hy0, hy1, hy2, hq_lt⟩ := hex_unit
          let x : Fin 3 → ℝ := ![y0 / s0, y1 / s1, y2 / s2]
          have hx0 : ∀ i, 0 ≤ x i := by
            intro i
            fin_cases i
            · exact (div_pos hy0 hs0).le
            · exact (div_pos hy1 hs1).le
            · exact (div_pos hy2 hs2).le
          have hq_nonneg := hcop x hx0
          rw [quadForm_fin3_eq_unitQuad3 hM h00_pos h11_pos h22_pos x] at hq_nonneg
          dsimp [x] at hq_nonneg
          rw [mul_div_cancel₀ _ hs0.ne', mul_div_cancel₀ _ hs1.ne',
            mul_div_cancel₀ _ hs2.ne'] at hq_nonneg
          exact lt_irrefl 0 (hq_nonneg.trans_lt hq_lt)
  · rintro ⟨h00, h11, h22, hα, hβ, hγ, h7⟩ x hx0
    by_cases h0 : M 0 0 = 0
    · have hM01 : 0 ≤ M 0 1 := by simpa [α, h0] using hα
      have hM02 : 0 ≤ M 0 2 := by simpa [β, h0] using hβ
      have hsub12 : (subMat2 M 1 2).IsCopositive :=
        (thm12_fin2_isCopositive_iff (isSymm_subMat2 hM 1 2)).mpr ⟨h11, h22, hγ⟩
      have hq12 := hsub12 ![x 1, x 2] (fun i ↦ by fin_cases i <;> simp [hx0])
      rw [quadForm_fin2_eq (isSymm_subMat2 hM 1 2)] at hq12
      simp only [subMat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hq12
      rw [quadForm_fin3_eq hM, h0]
      have ht1 : 0 ≤ 2 * M 0 1 * x 0 * x 1 := by
        have := mul_nonneg hM01 (mul_nonneg (hx0 0) (hx0 1)); linarith
      have ht2 : 0 ≤ 2 * M 0 2 * x 0 * x 2 := by
        have := mul_nonneg hM02 (mul_nonneg (hx0 0) (hx0 2)); linarith
      linarith
    · by_cases h1 : M 1 1 = 0
      · have hM01 : 0 ≤ M 0 1 := by simpa [α, h1] using hα
        have hM12 : 0 ≤ M 1 2 := by simpa [γ, h1] using hγ
        have hsub02 : (subMat2 M 0 2).IsCopositive :=
          (thm12_fin2_isCopositive_iff (isSymm_subMat2 hM 0 2)).mpr ⟨h00, h22, hβ⟩
        have hq02 := hsub02 ![x 0, x 2] (fun i ↦ by fin_cases i <;> simp [hx0])
        rw [quadForm_fin2_eq (isSymm_subMat2 hM 0 2)] at hq02
        simp only [subMat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hq02
        rw [quadForm_fin3_eq hM, h1]
        have ht1 : 0 ≤ 2 * M 0 1 * x 0 * x 1 := by
          have := mul_nonneg hM01 (mul_nonneg (hx0 0) (hx0 1)); linarith
        have ht2 : 0 ≤ 2 * M 1 2 * x 1 * x 2 := by
          have := mul_nonneg hM12 (mul_nonneg (hx0 1) (hx0 2)); linarith
        linarith
      · by_cases h2 : M 2 2 = 0
        · have hM02 : 0 ≤ M 0 2 := by simpa [β, h2] using hβ
          have hM12 : 0 ≤ M 1 2 := by simpa [γ, h2] using hγ
          have hsub01 : (subMat2 M 0 1).IsCopositive :=
            (thm12_fin2_isCopositive_iff (isSymm_subMat2 hM 0 1)).mpr ⟨h00, h11, hα⟩
          have hq01 := hsub01 ![x 0, x 1] (fun i ↦ by fin_cases i <;> simp [hx0])
          rw [quadForm_fin2_eq (isSymm_subMat2 hM 0 1)] at hq01
          simp only [subMat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hq01
          rw [quadForm_fin3_eq hM, h2]
          have ht1 : 0 ≤ 2 * M 0 2 * x 0 * x 2 := by
            have := mul_nonneg hM02 (mul_nonneg (hx0 0) (hx0 2)); linarith
          have ht2 : 0 ≤ 2 * M 1 2 * x 1 * x 2 := by
            have := mul_nonneg hM12 (mul_nonneg (hx0 1) (hx0 2)); linarith
          linarith
        · have h00_pos : 0 < M 0 0 := lt_of_le_of_ne h00 (Ne.symm h0)
          have h11_pos : 0 < M 1 1 := lt_of_le_of_ne h11 (Ne.symm h1)
          have h22_pos : 0 < M 2 2 := lt_of_le_of_ne h22 (Ne.symm h2)
          have hs0 : 0 < s0 := Real.sqrt_pos.mpr h00_pos
          have hs1 : 0 < s1 := Real.sqrt_pos.mpr h11_pos
          have hs2 : 0 < s2 := Real.sqrt_pos.mpr h22_pos
          have hu : 0 ≤ u := div_nonneg hα (mul_pos hs0 hs1).le
          have hv : 0 ≤ v := div_nonneg hβ (mul_pos hs0 hs2).le
          have hw : 0 ≤ w := div_nonneg hγ (mul_pos hs1 hs2).le
          rw [fin3_seventh_cond_eq_scale h00_pos h11_pos h22_pos] at h7
          have hcond : 0 ≤ u + v + w - 2 + Real.sqrt (2 * u * v * w) :=
            nonneg_of_mul_nonneg_right h7 (mul_pos (mul_pos hs0 hs1) hs2)
          rw [quadForm_fin3_eq_unitQuad3 hM h00_pos h11_pos h22_pos x]
          exact unitQuad3_nonneg_of_conds hu hv hw hcond
            (mul_nonneg hs0.le (hx0 0)) (mul_nonneg hs1.le (hx0 1)) (mul_nonneg hs2.le (hx0 2))

end Papers.arxiv_2312_01683
