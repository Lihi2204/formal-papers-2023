module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Yackushenoks, Fedor Ivanov,
   "Cryptoanalysis McEliece-type cryptosystem based on correction of errors and erasures",
   arXiv:2312.15912, https://arxiv.org/abs/2312.15912. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15912.Decryption

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Syndrome cryptanalysis: minimum distance of `C'` and unique decoding (Section 3, Attack 1)

This module formalizes the first cryptanalysis in Section 3 (`main.tex:190-213`) of Yackushenoks
and Ivanov (`arXiv:2312.15912`), together with the counterexample and sharp repair for the
intermediate injectivity claims at `main.tex:195-198`.

## Main results

* `Papers.arxiv_2312_15912.KTKSystem.errorErasureMat_vecMul_injective` and
  `errorErasureMat_vecMul_ne_zero`: the sharp repaired consequences of nonsingularity of
  `W D P₁ + P₂` (`main.tex:194-198`).
* `Papers.arxiv_2312_15912.KTKSystem.exists_ne_zero_vecMul_WDP₁_eq_zero` and
  `exists_ne_vecMul_WDP₁_eq`: general refutation of the literal claims at `main.tex:195-198`
  for `W D P₁` (which is singular of rank `r(D) < d ≤ n` on every valid system).
* `Papers.arxiv_2312_15912.KTKSystem.hammingNorm_ge_of_mem_attackCode`:
  every nonzero codeword `e ∈ C'` satisfies `wt(e) ≥ 2 t + a` when `r(D) + 2 t + a = d`
  (`main.tex:199-210`).
* `Papers.arxiv_2312_15912.KTKSystem.le_attackCode_minDist`:
  the attack code `C'` has minimum distance `d' ≥ 2 t + a` (`main.tex:212`).
* `Papers.arxiv_2312_15912.KTKSystem.unique_syndrome_solution_of_weight_le` and
  `existsUnique_syndrome_solution_of_encrypt`:
  when `a ≥ 1`, the syndrome equation `x H_*ᵀ = s` has a unique solution of weight at most `t`
  (`main.tex:70`, `main.tex:212`).
-/

public section

noncomputable section

open Matrix TauCeti

namespace Papers.arxiv_2312_15912

namespace KTKSystem

variable {F ι κ : Type*} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι] [Fintype κ]
variable (sys : KTKSystem F ι κ)

/-- Repaired consequence 1 of nonsingularity of `W D P₁ + P₂` (`main.tex:194-196`):
distinct vectors have distinct images under right-multiplication by `W D P₁ + P₂`. -/
theorem errorErasureMat_vecMul_injective :
    Function.Injective (fun e : ι → F ↦ e ᵥ* sys.errorErasureMat) :=
  vecMul_injective_of_isUnit sys.isUnit_errorErasureMat

/-- Repaired consequence 2 of nonsingularity of `W D P₁ + P₂` (`main.tex:194-197`):
every nonzero vector maps to a nonzero vector under `W D P₁ + P₂`. -/
theorem errorErasureMat_vecMul_ne_zero {e : ι → F} (he : e ≠ 0) :
    e ᵥ* sys.errorErasureMat ≠ 0 :=
  vecMul_ne_zero_of_isUnit sys.isUnit_errorErasureMat he

/-- Refutation of literal item 2 at `main.tex:197` (`if e ≠ 0 then e W D P₁ ≠ 0`):
under all standing hypotheses of Section 2 (`r(D) < d(C) ≤ n`, `W` invertible, `P₁` permutation,
`W D P₁ + P₂` invertible), `W D P₁` has rank `r(D) < n`, so there always exists a nonzero vector
`e ≠ 0` with `e W D P₁ = 0`. -/
theorem exists_ne_zero_vecMul_WDP₁_eq_zero :
    ∃ e : ι → F, e ≠ 0 ∧ e ᵥ* (sys.W * sys.diagMat * sys.permMat₁) = 0 := by
  have hd_le : sys.minDist ≤ Fintype.card ι := by
    rw [sys.minDist_eq_hammingMinDist]
    exact Set.hammingMinDist_le_card
  have hlt : sys.erasureIdx.card < Fintype.card ι := by
    have hr := sys.erasureRank_lt_minDist
    rw [sys.erasureRank_eq_card] at hr
    omega
  have hne_univ : sys.erasureIdx ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨i₀, -, hi₀⟩ : ∃ i₀ ∈ (Finset.univ : Finset ι), i₀ ∉ sys.erasureIdx := by
    by_contra hall
    push Not at hall
    apply hne_univ
    ext i
    simp only [Finset.mem_univ, iff_true]
    exact hall i (Finset.mem_univ i)
  let v : ι → F := Pi.single i₀ (1 : F)
  let e : ι → F := v ᵥ* sys.W⁻¹
  have hv_ne : v ≠ 0 := by
    intro h
    have h1 : (v i₀ : F) = 0 := congrFun h i₀
    simp only [v, Pi.single_eq_same, one_ne_zero] at h1
  have he_ne : e ≠ 0 := by
    intro h
    apply hv_ne
    calc v = v ᵥ* (1 : Matrix ι ι F) := (Matrix.vecMul_one v).symm
      _ = v ᵥ* (sys.W⁻¹ * sys.W) := by rw [sys.inv_mul_W]
      _ = e ᵥ* sys.W := (Matrix.vecMul_vecMul v sys.W⁻¹ sys.W).symm
      _ = 0 := by rw [h, Matrix.zero_vecMul]
  refine ⟨e, he_ne, ?_⟩
  have hWD : e ᵥ* (sys.W * sys.diagMat) = 0 := by
    dsimp only [e]
    rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, sys.inv_mul_W, Matrix.one_mul]
    ext j
    rw [sys.diagMat_eq_erasureDiag, vecMul_erasureDiag_apply, Pi.zero_apply]
    split_ifs with hj
    · have hne : j ≠ i₀ := fun h ↦ hi₀ (h ▸ hj)
      simp only [v, Pi.single_eq_of_ne hne]
    · rfl
  rw [← Matrix.vecMul_vecMul, hWD, Matrix.zero_vecMul]

/-- Refutation of literal item 1 at `main.tex:196` (`if e₁ ≠ e₂ then e₁ W D P₁ ≠ e₂ W D P₁`):
under all standing hypotheses, there always exist distinct vectors with identical images under
`W D P₁`. -/
theorem exists_ne_vecMul_WDP₁_eq :
    ∃ e₁ e₂ : ι → F, e₁ ≠ e₂ ∧
      e₁ ᵥ* (sys.W * sys.diagMat * sys.permMat₁) =
        e₂ ᵥ* (sys.W * sys.diagMat * sys.permMat₁) := by
  obtain ⟨e, he_ne, he_zero⟩ := sys.exists_ne_zero_vecMul_WDP₁_eq_zero
  exact ⟨e, 0, he_ne, by rw [he_zero, Matrix.zero_vecMul]⟩

section MinimumDistance

variable {ρ : Type*} {H : Matrix ρ ι F}

/-- Core weight lower bound of Section 3 (`main.tex:199-210`): if `r(D) + 2 t + a = d(C)` and
`e ≠ 0` satisfies `e H_*ᵀ = 0` (i.e. `e ∈ C'`), then `wt(e) ≥ 2 t + a`. -/
theorem hammingNorm_ge_of_mem_attackCode
    (hH : sys.code.IsParityCheckMatrix H) {t a : ℕ}
    (hparam : sys.erasureRank + 2 * t + a = sys.minDist)
    {e : ι → F} (he_ne : e ≠ 0) (he_mem : e ∈ sys.attackCode H) :
    2 * t + a ≤ hammingNorm e := by
  have hc_mem : e ᵥ* sys.errorErasureMat ∈ sys.code :=
    (sys.mem_attackCode_iff H hH).mp he_mem
  have hc_ne : e ᵥ* sys.errorErasureMat ≠ 0 :=
    sys.errorErasureMat_vecMul_ne_zero he_ne
  have hd_le : sys.minDist ≤ hammingNorm (e ᵥ* sys.errorErasureMat) := by
    rw [sys.minDist_eq_hammingMinDist]
    exact Set.hammingMinDist_le_hammingNorm sys.code.zero_mem hc_mem hc_ne
  have htri :
      hammingNorm (e ᵥ* sys.errorErasureMat) ≤
        hammingNorm (e ᵥ* (sys.W * sys.diagMat * sys.permMat₁)) +
          hammingNorm (e ᵥ* sys.permMat₂) := by
    rw [sys.errorErasureMat_eq, Matrix.vecMul_add]
    exact hammingNorm_add_le_add _ _
  have herase : hammingNorm (e ᵥ* (sys.W * sys.diagMat * sys.permMat₁)) ≤ sys.erasureRank :=
    sys.hammingNorm_vecMul_erasureTerm_le e
  have hperm : hammingNorm (e ᵥ* sys.permMat₂) = hammingNorm e := by
    rw [sys.permMat₂_eq, hammingNorm_vecMul_permMatrix]
  omega

/-- The attack code `C'` is nontrivial whenever `C` is (automatic from `r(D) < d(C)`). -/
theorem attackCode_nontrivial (hH : sys.code.IsParityCheckMatrix H) :
    (sys.attackCode H : Set (ι → F)).Nontrivial := by
  obtain ⟨c, hc, c', hc', hne⟩ := sys.code_nontrivial
  have hnz : c - c' ≠ 0 := sub_ne_zero.mpr hne
  have hsub : c - c' ∈ sys.code := sys.code.sub_mem hc hc'
  let e := (c - c') ᵥ* sys.errorErasureMat⁻¹
  have he_mem : e ∈ sys.attackCode H := by
    rw [sys.mem_attackCode_iff H hH, Matrix.vecMul_vecMul, sys.inv_mul_errorErasureMat,
      Matrix.vecMul_one]
    exact hsub
  have he_ne : e ≠ 0 := by
    intro h
    apply hnz
    calc c - c' = (c - c') ᵥ* (1 : Matrix ι ι F) := (Matrix.vecMul_one _).symm
      _ = (c - c') ᵥ* (sys.errorErasureMat⁻¹ * sys.errorErasureMat) := by
          rw [sys.inv_mul_errorErasureMat]
      _ = e ᵥ* sys.errorErasureMat := (Matrix.vecMul_vecMul _ _ _).symm
      _ = 0 := by rw [h, Matrix.zero_vecMul]
  exact ⟨e, he_mem, 0, (sys.attackCode H).zero_mem, he_ne⟩

/-- Minimum distance lower bound for the attack code `C'` (`main.tex:212`):
if `r(D) + 2 t + a = d(C)`, then `d(C') ≥ 2 t + a`. -/
theorem le_attackCode_minDist
    (hH : sys.code.IsParityCheckMatrix H) {t a : ℕ}
    (hparam : sys.erasureRank + 2 * t + a = sys.minDist) :
    2 * t + a ≤ (sys.attackCode H : Set (ι → F)).hammingMinDist := by
  have hbot : (sys.attackCode H).toAddSubgroup ≠ ⊥ := by
    intro h
    obtain ⟨x, hx, y, hy, hxy⟩ := sys.attackCode_nontrivial hH
    have hx0 : x = 0 := AddSubgroup.mem_bot.mp (h ▸ hx)
    have hy0 : y = 0 := AddSubgroup.mem_bot.mp (h ▸ hy)
    exact hxy (hx0.trans hy0.symm)
  rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hbot]
  intro e he he_ne
  exact sys.hammingNorm_ge_of_mem_attackCode hH hparam he_ne he

/-- Uniqueness of syndrome decoding up to weight `t` (`main.tex:70`, `main.tex:212`):
if `r(D) + 2 t + a = d(C)` with `a ≥ 1`, any two vectors of Hamming weight at most `t` having the
same attack syndrome `e H_*ᵀ` are equal. -/
theorem unique_syndrome_solution_of_weight_le
    (hH : sys.code.IsParityCheckMatrix H) {t a : ℕ}
    (hparam : sys.erasureRank + 2 * t + a = sys.minDist) (ha : 1 ≤ a)
    {e₁ e₂ : ι → F} (he₁ : hammingNorm e₁ ≤ t) (he₂ : hammingNorm e₂ ≤ t)
    (hsyn : e₁ ᵥ* (sys.attackParityCheck H)ᵀ = e₂ ᵥ* (sys.attackParityCheck H)ᵀ) :
    e₁ = e₂ := by
  by_contra hne
  have hsub_ne : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsub_mem : e₁ - e₂ ∈ sys.attackCode H := by
    rw [sys.mem_attackCode_iff_vecMul_zero, Matrix.sub_vecMul, hsyn, sub_self]
  have hlb : 2 * t + a ≤ hammingNorm (e₁ - e₂) :=
    sys.hammingNorm_ge_of_mem_attackCode hH hparam hsub_ne hsub_mem
  have hub : hammingNorm (e₁ - e₂) ≤ 2 * t := by
    calc hammingNorm (e₁ - e₂) ≤ hammingNorm e₁ + hammingNorm e₂ := hammingNorm_sub_le_add _ _
      _ ≤ t + t := Nat.add_le_add he₁ he₂
      _ = 2 * t := by omega
  omega

/-- Unique existence of the low-weight syndrome solution for a valid ciphertext (`main.tex:70`,
`main.tex:120`, `main.tex:212`): for `y = m G_pub + e E_pub` with `wt(e) ≤ t` and
`r(D) + 2 t + a = d(C)` (`a ≥ 1`), the true error vector `e` is the unique vector `x` of Hamming
weight at most `t` solving `x H_*ᵀ = y H_pubᵀ`. -/
theorem existsUnique_syndrome_solution_of_encrypt
    (hH : sys.code.IsParityCheckMatrix H) {t a : ℕ}
    (hparam : sys.erasureRank + 2 * t + a = sys.minDist) (ha : 1 ≤ a)
    (m : κ → F) {e : ι → F} (he : hammingNorm e ≤ t) :
    ∃! x : ι → F, hammingNorm x ≤ t ∧
      x ᵥ* (sys.attackParityCheck H)ᵀ = sys.syndrome H (sys.encrypt m e) := by
  refine ⟨e, ⟨he, (sys.syndrome_encrypt_eq hH m e).symm⟩, ?_⟩
  rintro x ⟨hx, hxsyn⟩
  rw [sys.syndrome_encrypt_eq hH m e] at hxsyn
  exact sys.unique_syndrome_solution_of_weight_le hH hparam ha hx he hxsyn

end MinimumDistance

end KTKSystem

end Papers.arxiv_2312_15912
