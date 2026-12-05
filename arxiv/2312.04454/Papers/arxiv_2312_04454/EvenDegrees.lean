module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bedert, "On the zeros of
   reciprocal Littlewood polynomials", arXiv:2312.04454, https://arxiv.org/abs/2312.04454v1, DOI:
   https://doi.org/10.4064/aa231207-20-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04454.PropOne

/-!
# Even-Degree Reciprocal Littlewood Polynomials and Cosine Polynomials (Section 5 & Theorem 2)

Formalization of the even-degree limit `Z_{\mathcal{L}}(2N) \to \infty`
(`tendsto_minReciprocalLittlewoodZeros_even`, `main.tex:310-371`) and Theorem 2
(`cosinetheorem` / `tendsto_cosineLittlewoodZeros`, `Z_{\{\pm 1\}}(N) \to \infty`,
`main.tex:123-126, 372`) from Benjamin Bedert, *"On the zeros of reciprocal Littlewood
polynomials"* (`arXiv:2312.04454v1`), proved under standard Lean axioms and
`Fourier.sahasrabudhe_boundedComplexity` using `PropOne` (`prop1` and
`exists_gt_trigZeroCount_of_pm_structure`).

## Main declarations

- `eventually_lt_minReciprocalLittlewoodZeros_even` / `tendsto_minReciprocalLittlewoodZeros_even`:
  `Z_{\mathcal{L}}(2 N) → ∞` (`main.tex:310-371`).
- `cosineLittlewoodZeros_ne_top`: finiteness of `cosineLittlewoodZeros N` for every `N`.
- `cosinetheorem` / `tendsto_cosineLittlewoodZeros`: Theorem 2 (`main.tex:123-126, 372`),
  `Z_{\{\pm 1\}}(N) → ∞`.

## Source correspondence

- `main.tex:310-371`: Section 5 proof of `Z_{\mathcal{L}}(2 N) → ∞`.
- `main.tex:123-126, 372`: Theorem 2 (`cosinetheorem`).
-/

namespace Papers.arxiv_2312_04454

open scoped BigOperators
open Polynomial Complex Real Set Finset Filter

private lemma exp_I_injOn_Ico' :
    Set.InjOn (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) (Set.Ico 0 (2 * Real.pi)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq; rcases heq with ⟨k, hk⟩
  have hreal : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_add, Complex.intCast_im,
      Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
    have hpi : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by norm_num
    rw [hpi] at him; linarith
  have hk0 : k = 0 := by
    by_contra hkne; rcases lt_or_gt_of_ne hkne with hneg | hpos
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith [h₁.1, h₂.2, Real.pi_pos]
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
      nlinarith [h₁.2, h₂.1, Real.pi_pos]
  subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at hreal; exact hreal

public section

/-- Lower bound growth for even degrees (`main.tex:310-371`): for every `d : ℕ`, all
sufficiently large `N` satisfy `(d : ℕ∞) < minReciprocalLittlewoodZeros (2 * N)`. -/
theorem eventually_lt_minReciprocalLittlewoodZeros_even (d : ℕ) :
    ∀ᶠ N in Filter.atTop, (d : ℕ∞) < minReciprocalLittlewoodZeros (2 * N) := by
  classical
  by_contra hnot
  let S : Set ℕ := {N : ℕ | 1 ≤ N ∧ minReciprocalLittlewoodZeros (2 * N) ≤ (d : ℕ∞)}
  have hS_inf : S.Infinite := infinite_le_of_not_eventually_lt hnot
  have hex_P : ∀ N ∈ S, ∃ P : ℂ[X],
      IsReciprocalLittlewood (2 * N) P ∧ unimodularZeroCount P ≤ (d : ℕ∞) := fun N hN ↦
    exists_le_of_sInf_le hN.2
  choose P_raw hP_rec hP_roots using hex_P
  let Q : ℕ → ℂ[X] := fun N ↦
    if h : N ∈ S then C (2 : ℂ) * evenHalfPoly N (P_raw N h) - C ((P_raw N h).coeff N) else 0
  have hQ_coeff : ∀ (N : ℕ) (hN : N ∈ S) (n : ℕ),
      (Q N).coeff n = if n = 0 then (P_raw N hN).coeff N
        else if n ≤ N then 2 * (P_raw N hN).coeff (N + n) else 0 := fun N hN n ↦ by
    simp only [Q, hN, ↓reduceDIte, coeff_sub, coeff_C_mul, coeff_evenHalfPoly, coeff_C]
    by_cases hn0 : n = 0
    · subst hn0; simp; ring
    · by_cases hnN : n ≤ N
      · simp [hn0, hnN]
      · simp [hn0, hnN]
  have hQ_deg : ∀ N ∈ S, (Q N).natDegree = N := fun N hN ↦ by
    have hrec := (isReciprocalLittlewood_iff_coeff (2 * N) (P_raw N hN)).mp (hP_rec N hN)
    refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
    · rw [natDegree_le_iff_coeff_eq_zero]; intro k hk
      rw [hQ_coeff N hN k]; simp [show k ≠ 0 by omega, show ¬k ≤ N by omega]
    · have hN0 : N ≠ 0 := by have := hN.1; omega
      rw [hQ_coeff N hN N, ite_eq_right_iff.mpr fun h ↦ absurd h hN0,
        ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      rcases hrec.2.1 (2 * N) le_rfl with h1 | h1 <;> simp [show N + N = 2 * N by omega, h1]
  have hQ_R : ∀ N ∈ S, ∀ n ≤ N, ∃ c ∈ ({-2, -1, 1, 2} : Finset ℤ), (Q N).coeff n = (c : ℂ) :=
    fun N hN n hn ↦ by
      have hrec := (isReciprocalLittlewood_iff_coeff (2 * N) (P_raw N hN)).mp (hP_rec N hN)
      rw [hQ_coeff N hN n]; split_ifs
      · rcases hrec.2.1 N (by omega) with h1 | h1
        · exact ⟨1, by simp, by simp [h1]⟩
        · exact ⟨-1, by simp, by simp [h1]⟩
      · rcases hrec.2.1 (N + n) (by omega) with h1 | h1
        · exact ⟨2, by simp, by simp [h1]⟩
        · exact ⟨-2, by simp, by simp [h1]⟩
  have hQ_pm : ∀ N ∈ S, ∀ n, 1 ≤ n → n ≤ N →
      (Q N).coeff n = ((2 : ℤ) : ℂ) ∨ (Q N).coeff n = -((2 : ℤ) : ℂ) :=
    fun N hN n hn1 hn2 ↦ by
      have hrec := (isReciprocalLittlewood_iff_coeff (2 * N) (P_raw N hN)).mp (hP_rec N hN)
      rw [hQ_coeff N hN n, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
      rcases hrec.2.1 (N + n) (by omega) with h1 | h1 <;> simp [h1]
  have hQ_roots : ∀ N ∈ S,
      trigZeroCount (fun θ ↦ ((Q N).eval (Complex.exp ((θ : ℂ) * Complex.I))).re) ≤ d + 1 :=
    fun N hN ↦ by
      have hrec := hP_rec N hN
      have hspec := (isReciprocalLittlewood_iff_coeff (2 * N) (P_raw N hN)).mp hrec
      have hreal : ∀ k, ((P_raw N hN).coeff k).im = 0 := fun k ↦ by
        by_cases hk : k ≤ 2 * N
        · rcases hspec.2.1 k hk with h1 | h1 <;> simp [h1]
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hspec.1]; omega), Complex.zero_im]
      have heval_eq : (fun θ : ℝ ↦ ((Q N).eval (Complex.exp ((θ : ℂ) * Complex.I))).re) =
          (fun θ : ℝ ↦ (2 * (evenHalfPoly N (P_raw N hN)).eval (Complex.exp ((θ : ℂ) * Complex.I)) -
            ((P_raw N hN).coeff N : ℂ)).re) := by
        ext θ; simp only [Q, hN, ↓reduceDIte, eval_sub, eval_mul, eval_C]
      rw [heval_eq]
      exact encard_re_evenHalfPoly_le_of_unimodularZeroCount_le hspec.1 hrec.2 hreal (hP_roots N hN)
  exact exists_gt_trigZeroCount_of_pm_structure ({-2, -1, 1, 2} : Finset ℤ) (d + 1) hS_inf Q
    hQ_deg hQ_R (by decide : (0 : ℤ) < 2) hQ_pm hQ_roots

/-- Even-degree theorem (`main.tex:310-371`):
`Filter.Tendsto (fun N ↦ (minReciprocalLittlewoodZeros (2 * N)).toNat) Filter.atTop`
`Filter.atTop`. -/
theorem tendsto_minReciprocalLittlewoodZeros_even :
    Filter.Tendsto (fun N ↦ (minReciprocalLittlewoodZeros (2 * N)).toNat)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro d
  rcases Filter.eventually_atTop.mp (eventually_lt_minReciprocalLittlewoodZeros_even d) with
    ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hlt := hN₀ N hN
  rw [← ENat.natCast_toNat (minReciprocalLittlewoodZeros_ne_top (2 * N)), Nat.cast_lt] at hlt
  exact hlt.le

/-- Every degree `N` has finite `cosineLittlewoodZeros N` (`≠ ⊤`). -/
theorem cosineLittlewoodZeros_ne_top (N : ℕ) : cosineLittlewoodZeros N ≠ ⊤ := by
  let A : ℕ → ℤ := fun _ ↦ 1
  have hA : isCosineLittlewood N A := fun _ _ ↦ Or.inl rfl
  have hspec := evenReciprocalOfCosine_spec hA
  have hP_ne : evenReciprocalOfCosine N A ≠ 0 := fun h0 ↦ by
    have hdeg := hspec.1; rw [h0, natDegree_zero] at hdeg
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hc := hspec.2.2.2.1 0 le_rfl; rw [h0, coeff_zero] at hc; norm_num [A] at hc
    · omega
  have hfin : {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | Fourier.trigCosSinEval N A 0 θ = 0}.Finite := by
    have hsub : {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | Fourier.trigCosSinEval N A 0 θ = 0} ⊆
        ({θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
          (evenReciprocalOfCosine N A).eval (Complex.exp ((θ : ℂ) * Complex.I)) = 0} ∪
          {2 * Real.pi}) := fun θ hθ ↦ by
      rcases eq_or_lt_of_le hθ.1.2 with rfl | hlt
      · exact Or.inr rfl
      · left; exact ⟨⟨hθ.1.1, hlt⟩, by rw [hspec.2.2.2.2 θ, hθ.2]; simp⟩
    refine Set.Finite.subset (Set.Finite.union ?_ (Set.finite_singleton _)) hsub
    refine Set.Finite.of_finite_image (f := fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I))
      ?_ (exp_I_injOn_Ico'.mono fun _ h ↦ h.1)
    refine (evenReciprocalOfCosine N A).roots.toFinset.finite_toSet.subset ?_
    rintro _ ⟨θ, hθ, rfl⟩; rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
    exact hθ.2
  have hlt : trigZeroCount (Fourier.trigCosSinEval N A 0) ≠ ⊤ := by
    rw [trigZeroCount_apply, encard_ne_top_iff]; exact hfin
  exact ne_top_of_le_ne_top hlt (cosineLittlewoodZeros_le hA)

/-- Theorem 2 (`main.tex:123-126, 372`): for every `d : ℕ`, all sufficiently large `N` satisfy
`(d : ℕ∞) < cosineLittlewoodZeros N`. -/
theorem cosinetheorem (d : ℕ) :
    ∀ᶠ N in Filter.atTop, (d : ℕ∞) < cosineLittlewoodZeros N := by
  classical
  by_contra hnot
  let S : Set ℕ := {N : ℕ | 1 ≤ N ∧ cosineLittlewoodZeros N ≤ (d : ℕ∞)}
  have hS_inf : S.Infinite := infinite_le_of_not_eventually_lt hnot
  have hex_A : ∀ N ∈ S, ∃ A : ℕ → ℤ,
      isCosineLittlewood N A ∧ trigZeroCount (Fourier.trigCosSinEval N A 0) ≤ (d : ℕ∞) :=
    fun N hN ↦ exists_le_of_sInf_le hN.2
  choose A_raw hA_cos hA_roots using hex_A
  let Q : ℕ → ℂ[X] := fun N ↦
    if h : N ∈ S then
      C (2 : ℂ) * evenHalfPoly N (evenReciprocalOfCosine N (A_raw N h)) -
        C ((evenReciprocalOfCosine N (A_raw N h)).coeff N)
    else 0
  have hQ_coeff : ∀ (N : ℕ) (hN : N ∈ S) (n : ℕ),
      (Q N).coeff n = if n = 0 then ((2 * A_raw N hN 0 : ℤ) : ℂ)
        else if n ≤ N then ((2 * A_raw N hN n : ℤ) : ℂ) else 0 := fun N hN n ↦ by
    have hspec := evenReciprocalOfCosine_spec (hA_cos N hN)
    simp only [Q, hN, ↓reduceDIte, coeff_sub, coeff_C_mul, coeff_evenHalfPoly, coeff_C]
    have hP0 := hspec.2.2.2.1 0 (Nat.zero_le N)
    simp only [add_zero, ↓reduceIte] at hP0
    by_cases hn0 : n = 0
    · subst hn0; simp [hP0]; ring
    · by_cases hnN : n ≤ N
      · have hPn := hspec.2.2.2.1 n hnN
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0] at hPn
        simp only [hn0, hnN, ↓reduceIte, sub_zero, hPn]; push_cast; ring
      · simp [hn0, hnN]
  have hQ_deg : ∀ N ∈ S, (Q N).natDegree = N := fun N hN ↦ by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
    · rw [natDegree_le_iff_coeff_eq_zero]; intro k hk
      rw [hQ_coeff N hN k]; simp [show k ≠ 0 by omega, show ¬k ≤ N by omega]
    · have hN0 : N ≠ 0 := by have := hN.1; omega
      rw [hQ_coeff N hN N, ite_eq_right_iff.mpr fun h ↦ absurd h hN0,
        ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      rcases hA_cos N hN N le_rfl with h1 | h1 <;> simp [h1]
  have hQ_R : ∀ N ∈ S, ∀ n ≤ N, ∃ c ∈ ({-2, -1, 1, 2} : Finset ℤ), (Q N).coeff n = (c : ℂ) :=
    fun N hN n hn ↦ by
      rw [hQ_coeff N hN n]; split_ifs
      · rcases hA_cos N hN 0 (Nat.zero_le N) with h1 | h1
        · exact ⟨2, by simp, by simp [h1]⟩
        · exact ⟨-2, by simp, by simp [h1]⟩
      · rcases hA_cos N hN n hn with h1 | h1
        · exact ⟨2, by simp, by simp [h1]⟩
        · exact ⟨-2, by simp, by simp [h1]⟩
  have hQ_pm : ∀ N ∈ S, ∀ n, 1 ≤ n → n ≤ N →
      (Q N).coeff n = ((2 : ℤ) : ℂ) ∨ (Q N).coeff n = -((2 : ℤ) : ℂ) :=
    fun N hN n hn1 hn2 ↦ by
      rw [hQ_coeff N hN n, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
      rcases hA_cos N hN n hn2 with h1 | h1 <;> simp [h1]
  have hQ_roots : ∀ N ∈ S,
      trigZeroCount (fun θ ↦ ((Q N).eval (Complex.exp ((θ : ℂ) * Complex.I))).re) ≤ d + 1 := by
    intro N hN
    have hspec := evenReciprocalOfCosine_spec (hA_cos N hN)
    have hev_eq : ∀ θ : ℝ, ((Q N).eval (Complex.exp ((θ : ℂ) * Complex.I))).re =
        2 * Fourier.trigCosSinEval N (A_raw N hN) 0 θ := fun θ ↦ by
      have he1 := evenHalfPoly_eval_exp hspec.1 hspec.2.1 hspec.2.2.1 θ
      have hC := mul_left_cancel₀ (Complex.exp_ne_zero ((N : ℂ) * θ * Complex.I))
        (he1.symm.trans (hspec.2.2.2.2 θ))
      have hre := congrArg Complex.re hC
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
        zero_mul, sub_zero] at hre
      simpa only [Q, hN, ↓reduceDIte, eval_sub, eval_mul, eval_C] using hre
    have hcnt : trigZeroCount (fun θ ↦ ((Q N).eval (Complex.exp ((θ : ℂ) * Complex.I))).re) =
        trigZeroCount (Fourier.trigCosSinEval N (A_raw N hN) 0) := by
      simp only [trigZeroCount_apply, hev_eq]; congr 1; ext θ; simp
    rw [hcnt]; exact (hA_roots N hN).trans (by exact_mod_cast Nat.le_succ d)
  exact exists_gt_trigZeroCount_of_pm_structure ({-2, -1, 1, 2} : Finset ℤ) (d + 1) hS_inf Q
    hQ_deg hQ_R (by decide : (0 : ℤ) < 2) hQ_pm hQ_roots

/-- Filter-limit form of Theorem 2 (`main.tex:123-126, 372`):
`Filter.Tendsto (fun N ↦ (cosineLittlewoodZeros N).toNat) Filter.atTop Filter.atTop`. -/
theorem tendsto_cosineLittlewoodZeros :
    Filter.Tendsto (fun N ↦ (cosineLittlewoodZeros N).toNat) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro d
  rcases Filter.eventually_atTop.mp (cosinetheorem d) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hlt := hN₀ N hN
  rw [← ENat.natCast_toNat (cosineLittlewoodZeros_ne_top N), Nat.cast_lt] at hlt
  exact hlt.le

end

end Papers.arxiv_2312_04454
