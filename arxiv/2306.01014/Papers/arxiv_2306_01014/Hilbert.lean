module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Functional
   Ghobber-Jaming Uncertainty Principle", arXiv:2306.01014, https://arxiv.org/abs/2306.01014,
   DOI: https://doi.org/10.1134/S000143462411018X. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01014.Uncertainty

/-!
# Hilbert-Space Ghobber–Jaming Specialization and Non-Vacuity Witnesses

This module formalizes the Hilbert-space specialization, the classical Ghobber–Jaming Uncertainty
Principle on $\mathbb{C}^n$, and intended-domain non-vacuity and sharpness witnesses for
K. Mahesh Krishna's *Functional Ghobber-Jaming Uncertainty Principle* (`arXiv:2306.01014`,
version `arXiv:2306.01014v1`).

## Main declarations

* `Papers.arxiv_2306_01014.hilbertPairingMax`, `Papers.arxiv_2306_01014.hilbertPairingMax_def`:
  maximum inner-product pairing `max_{j ∈ M, k ∈ N} ‖⟪τ j, ω k⟫_𝕜‖`.
* `Papers.arxiv_2306_01014.hilbert_ghobber_jaming`,
  `Papers.arxiv_2306_01014.hilbert_ghobber_jaming_div`,
  `Papers.arxiv_2306_01014.eq_zero_of_support_hilbert`,
  `Papers.arxiv_2306_01014.eq_zero_of_support_hilbert_div`: Hilbert-space Ghobber–Jaming
  uncertainty principle and support uniqueness deduced from the Banach-space theorem via `p = q = 2`
  and Riesz dual functionals.
* `Papers.arxiv_2306_01014.ghobber_jaming_complex`,
  `Papers.arxiv_2306_01014.ghobber_jaming_complex_div`,
  `Papers.arxiv_2306_01014.eq_zero_of_support_complex`,
  `Papers.arxiv_2306_01014.eq_zero_of_support_complex_div`: Ghobber–Jaming uncertainty principle
  on $\mathbb{C}^n$ (`EuclideanSpace ℂ (Fin n)`).
* `Papers.arxiv_2306_01014.witness_ell3_fin3`,
  `Papers.arxiv_2306_01014.witness_complex_fin2`,
  `Papers.arxiv_2306_01014.witness_functional_ghobber_jaming_div`: intended-domain non-vacuity
  and sharpness witnesses on $\ell^3([3])$ and $\mathbb{C}^2$.

## Source correspondence

* `GHOBBER-JAMING.tex` (`arXiv:2306.01014v1`):
  * Corollary 2.6 (lines 252--261):
    `Papers.arxiv_2306_01014.hilbert_ghobber_jaming`,
    `Papers.arxiv_2306_01014.hilbert_ghobber_jaming_div`,
    `Papers.arxiv_2306_01014.eq_zero_of_support_hilbert`,
    `Papers.arxiv_2306_01014.eq_zero_of_support_hilbert_div`.
  * Theorem 1.2 (`\label{GJ}`, lines 116--126):
    `Papers.arxiv_2306_01014.ghobber_jaming_complex`,
    `Papers.arxiv_2306_01014.ghobber_jaming_complex_div`,
    `Papers.arxiv_2306_01014.eq_zero_of_support_complex`,
    `Papers.arxiv_2306_01014.eq_zero_of_support_complex_div`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01014

open PaperLib
open scoped BigOperators ENNReal InnerProductSpace NNReal

/-- Maximum inner-product pairing `max_{j ∈ M, k ∈ N} ‖⟪τ j, ω k⟫_𝕜‖` between two families in a
Hilbert space (returning `0` if `M` or `N` is empty). -/
def hilbertPairingMax (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {n : ℕ} (τ ω : Fin n → H) (M N : Finset (Fin n)) : ℝ :=
  (((M ×ˢ N).sup fun jk : Fin n × Fin n ↦ ‖⟪τ jk.1, ω jk.2⟫_𝕜‖₊ : ℝ≥0) : ℝ)

/-- Definitional unfolding of `hilbertPairingMax`. -/
lemma hilbertPairingMax_def (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {n : ℕ} (τ ω : Fin n → H) (M N : Finset (Fin n)) :
    hilbertPairingMax 𝕜 τ ω M N =
      (((M ×ˢ N).sup fun jk : Fin n × Fin n ↦ ‖⟪τ jk.1, ω jk.2⟫_𝕜‖₊ : ℝ≥0) : ℝ) := by
  rw [hilbertPairingMax]

section HilbertSpecialization

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma hilbertPairingMax_eq_crossPairingMax {n : ℕ} (τ : Fin n → H)
    (ω : OrthonormalBasis (Fin n) 𝕜 H) (M N : Finset (Fin n)) :
    hilbertPairingMax 𝕜 τ ω M N =
      crossPairingMax (NormedSpace.orthonormalBasisDual ω) τ M N := by
  rw [hilbertPairingMax_def, crossPairingMax_def]
  congr 2
  ext jk
  simp [NormedSpace.orthonormalBasisDual_apply, norm_inner_symm]

private lemma hilbertPairingMax_pos_of_neZero {n : ℕ} [NeZero n]
    (τ ω : OrthonormalBasis (Fin n) 𝕜 H) :
    0 < hilbertPairingMax 𝕜 τ ω Finset.univ Finset.univ := by
  rw [hilbertPairingMax_eq_crossPairingMax]
  exact crossPairingMax_pos_of_neZero
    (InnerProductSpace.isFinitePOrthonormalBasis_orthonormalBasis τ)
    (InnerProductSpace.isFinitePOrthonormalBasis_orthonormalBasis ω)

/-- **Hilbert-space Ghobber–Jaming Uncertainty Principle (product form)**: for two finite
orthonormal bases `τ, ω : OrthonormalBasis (Fin n) 𝕜 H` and subsets `M, N : Finset (Fin n)` with
`o(M) * o(N) * max_{j,k} ‖⟪τ j, ω k⟫_𝕜‖^2 < 1`, deduced from `functional_ghobber_jaming` with
`p = q = 2` and Riesz coordinate functionals. -/
theorem hilbert_ghobber_jaming {n : ℕ}
    (τ ω : OrthonormalBasis (Fin n) 𝕜 H) {M N : Finset (Fin n)}
    (hMN : (M.card : ℝ) * (N.card : ℝ) *
      hilbertPairingMax 𝕜 τ ω Finset.univ Finset.univ ^ 2 < 1)
    (h : H) :
    ‖h‖ ≤
      (1 + 1 / (1 - Real.sqrt ((M.card : ℝ) * (N.card : ℝ)) *
        hilbertPairingMax 𝕜 τ ω Finset.univ Finset.univ)) *
      ((∑ j ∈ Mᶜ, ‖⟪h, τ j⟫_𝕜‖ ^ 2) ^ (1 / (2 : ℝ)) +
        (∑ k ∈ Nᶜ, ‖⟪h, ω k⟫_𝕜‖ ^ 2) ^ (1 / (2 : ℝ))) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hsqrt : Real.sqrt ((M.card : ℝ) * (N.card : ℝ)) =
      (M.card : ℝ) ^ (1 / (2 : ℝ)) * (N.card : ℝ) ^ (1 / (2 : ℝ)) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hlt1 : (M.card : ℝ) ^ (1 / (2 : ℝ)) * (N.card : ℝ) ^ (1 / (2 : ℝ)) *
      crossPairingMax (NormedSpace.orthonormalBasisDual ω) τ
        Finset.univ Finset.univ < 1 := by
    rw [← hilbertPairingMax_eq_crossPairingMax, ← hsqrt]
    have hsq : (Real.sqrt ((M.card : ℝ) * (N.card : ℝ)) *
        hilbertPairingMax 𝕜 τ ω Finset.univ Finset.univ) ^ 2 =
        (M.card : ℝ) * (N.card : ℝ) *
          hilbertPairingMax 𝕜 τ ω Finset.univ Finset.univ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (Real.sqrt ((M.card : ℝ) * (N.card : ℝ)) *
      hilbertPairingMax 𝕜 τ ω Finset.univ Finset.univ - 1)]
  have hfgj := functional_ghobber_jaming
    (InnerProductSpace.isFinitePOrthonormalBasis_orthonormalBasis τ)
    (InnerProductSpace.isFinitePOrthonormalBasis_orthonormalBasis ω) hpq (M := M) (N := N) hlt1 h
  rw [hsqrt]
  simpa only [hilbertPairingMax_eq_crossPairingMax, NormedSpace.norm_orthonormalBasisDual_apply,
    Real.rpow_two] using hfgj

/-- **Hilbert-space Ghobber–Jaming Uncertainty Principle (division form)** on `Fin n` with
`[NeZero n]`. -/
theorem hilbert_ghobber_jaming_div {n : ℕ} [NeZero n]
    (τ ω : OrthonormalBasis (Fin n) 𝕜 H) {M N : Finset (Fin n)}
    (hMN : (M.card : ℝ) * (N.card : ℝ) <
      1 / hilbertPairingMax 𝕜 τ ω Finset.univ Finset.univ ^ 2)
    (h : H) :
    ‖h‖ ≤
      (1 + 1 / (1 - Real.sqrt ((M.card : ℝ) * (N.card : ℝ)) *
        hilbertPairingMax 𝕜 τ ω Finset.univ Finset.univ)) *
      ((∑ j ∈ Mᶜ, ‖⟪h, τ j⟫_𝕜‖ ^ 2) ^ (1 / (2 : ℝ)) +
        (∑ k ∈ Nᶜ, ‖⟪h, ω k⟫_𝕜‖ ^ 2) ^ (1 / (2 : ℝ))) := by
  have hpos : 0 < hilbertPairingMax 𝕜 τ ω Finset.univ Finset.univ ^ 2 :=
    sq_pos_of_pos (hilbertPairingMax_pos_of_neZero τ ω)
  exact hilbert_ghobber_jaming τ ω ((lt_div_iff₀ hpos).mp hMN) h

/-- Hilbert-space support-uniqueness corollary (product form) for two finite orthonormal bases. -/
theorem eq_zero_of_support_hilbert {n : ℕ}
    (τ ω : OrthonormalBasis (Fin n) 𝕜 H) {M N : Finset (Fin n)}
    (hMN : (M.card : ℝ) * (N.card : ℝ) *
      hilbertPairingMax 𝕜 τ ω Finset.univ Finset.univ ^ 2 < 1)
    {h : H} (hhM : ∀ j ∉ M, ⟪h, τ j⟫_𝕜 = 0) (hhN : ∀ k ∉ N, ⟪h, ω k⟫_𝕜 = 0) :
    h = 0 := by
  have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hlt1 : (M.card : ℝ) ^ (1 / (2 : ℝ)) * (N.card : ℝ) ^ (1 / (2 : ℝ)) *
      crossPairingMax (NormedSpace.orthonormalBasisDual ω) τ
        Finset.univ Finset.univ < 1 := by
    rw [← hilbertPairingMax_eq_crossPairingMax]
    have hsqrt : Real.sqrt ((M.card : ℝ) * (N.card : ℝ)) *
        hilbertPairingMax 𝕜 τ ω Finset.univ Finset.univ =
        (M.card : ℝ) ^ (1 / (2 : ℝ)) * (N.card : ℝ) ^ (1 / (2 : ℝ)) *
          hilbertPairingMax 𝕜 τ ω Finset.univ Finset.univ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have hsq : (Real.sqrt ((M.card : ℝ) * (N.card : ℝ)) *
        hilbertPairingMax 𝕜 τ ω Finset.univ Finset.univ) ^ 2 =
        (M.card : ℝ) * (N.card : ℝ) *
          hilbertPairingMax 𝕜 τ ω Finset.univ Finset.univ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [← hsqrt]
    nlinarith [sq_nonneg (Real.sqrt ((M.card : ℝ) * (N.card : ℝ)) *
      hilbertPairingMax 𝕜 τ ω Finset.univ Finset.univ - 1)]
  refine eq_zero_of_support
    (InnerProductSpace.isFinitePOrthonormalBasis_orthonormalBasis τ)
    (InnerProductSpace.isFinitePOrthonormalBasis_orthonormalBasis ω) hpq (M := M) (N := N) hlt1
    (fun j hj ↦ ?_) (fun k hk ↦ ?_)
  · rw [NormedSpace.orthonormalBasisDual_apply, ← inner_conj_symm, hhM j hj, map_zero]
  · rw [NormedSpace.orthonormalBasisDual_apply, ← inner_conj_symm, hhN k hk, map_zero]

/-- Hilbert-space support-uniqueness corollary (division form) on `Fin n` with `[NeZero n]`. -/
theorem eq_zero_of_support_hilbert_div {n : ℕ} [NeZero n]
    (τ ω : OrthonormalBasis (Fin n) 𝕜 H) {M N : Finset (Fin n)}
    (hMN : (M.card : ℝ) * (N.card : ℝ) <
      1 / hilbertPairingMax 𝕜 τ ω Finset.univ Finset.univ ^ 2)
    {h : H} (hhM : ∀ j ∉ M, ⟪h, τ j⟫_𝕜 = 0) (hhN : ∀ k ∉ N, ⟪h, ω k⟫_𝕜 = 0) :
    h = 0 :=
  eq_zero_of_support_hilbert τ ω
    ((lt_div_iff₀ (sq_pos_of_pos (hilbertPairingMax_pos_of_neZero τ ω))).mp hMN) hhM hhN

end HilbertSpecialization

section ComplexEuclideanUncertainty

/-- **Ghobber–Jaming Uncertainty Principle on `ℂ^n` (product form)**: for two orthonormal bases
`τ, ω` of `EuclideanSpace ℂ (Fin n)` and subsets `M, N` satisfying
`o(M) * o(N) * max_{j,k} ‖⟪τ j, ω k⟫_ℂ‖^2 < 1`, every `h : EuclideanSpace ℂ (Fin n)` satisfies the
Ghobber–Jaming `L²`-tail inequality. -/
theorem ghobber_jaming_complex {n : ℕ}
    (τ ω : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    {M N : Finset (Fin n)}
    (hMN : (M.card : ℝ) * (N.card : ℝ) *
      hilbertPairingMax ℂ τ ω Finset.univ Finset.univ ^ 2 < 1)
    (h : EuclideanSpace ℂ (Fin n)) :
    ‖h‖ ≤
      (1 + 1 / (1 - Real.sqrt ((M.card : ℝ) * (N.card : ℝ)) *
        hilbertPairingMax ℂ τ ω Finset.univ Finset.univ)) *
      ((∑ j ∈ Mᶜ, ‖⟪h, τ j⟫_ℂ‖ ^ 2) ^ (1 / (2 : ℝ)) +
        (∑ k ∈ Nᶜ, ‖⟪h, ω k⟫_ℂ‖ ^ 2) ^ (1 / (2 : ℝ))) :=
  hilbert_ghobber_jaming τ ω hMN h

/-- **Ghobber–Jaming Uncertainty Principle on `ℂ^n` (division form)** on
`EuclideanSpace ℂ (Fin n)` with `[NeZero n]`. -/
theorem ghobber_jaming_complex_div {n : ℕ} [NeZero n]
    (τ ω : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    {M N : Finset (Fin n)}
    (hMN : (M.card : ℝ) * (N.card : ℝ) <
      1 / hilbertPairingMax ℂ τ ω Finset.univ Finset.univ ^ 2)
    (h : EuclideanSpace ℂ (Fin n)) :
    ‖h‖ ≤
      (1 + 1 / (1 - Real.sqrt ((M.card : ℝ) * (N.card : ℝ)) *
        hilbertPairingMax ℂ τ ω Finset.univ Finset.univ)) *
      ((∑ j ∈ Mᶜ, ‖⟪h, τ j⟫_ℂ‖ ^ 2) ^ (1 / (2 : ℝ)) +
        (∑ k ∈ Nᶜ, ‖⟪h, ω k⟫_ℂ‖ ^ 2) ^ (1 / (2 : ℝ))) :=
  hilbert_ghobber_jaming_div τ ω hMN h

/-- Support-uniqueness corollary on `EuclideanSpace ℂ (Fin n)` (product form). -/
theorem eq_zero_of_support_complex {n : ℕ}
    (τ ω : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    {M N : Finset (Fin n)}
    (hMN : (M.card : ℝ) * (N.card : ℝ) *
      hilbertPairingMax ℂ τ ω Finset.univ Finset.univ ^ 2 < 1)
    {h : EuclideanSpace ℂ (Fin n)}
    (hhM : ∀ j ∉ M, ⟪h, τ j⟫_ℂ = 0) (hhN : ∀ k ∉ N, ⟪h, ω k⟫_ℂ = 0) :
    h = 0 :=
  eq_zero_of_support_hilbert τ ω hMN hhM hhN

/-- Support-uniqueness corollary on `EuclideanSpace ℂ (Fin n)` (division form) with
`[NeZero n]`. -/
theorem eq_zero_of_support_complex_div {n : ℕ} [NeZero n]
    (τ ω : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    {M N : Finset (Fin n)}
    (hMN : (M.card : ℝ) * (N.card : ℝ) <
      1 / hilbertPairingMax ℂ τ ω Finset.univ Finset.univ ^ 2)
    {h : EuclideanSpace ℂ (Fin n)}
    (hhM : ∀ j ∉ M, ⟪h, τ j⟫_ℂ = 0) (hhN : ∀ k ∉ N, ⟪h, ω k⟫_ℂ = 0) :
    h = 0 :=
  eq_zero_of_support_hilbert_div τ ω hMN hhM hhN

end ComplexEuclideanUncertainty

section Witnesses

/-- Intended-domain non-vacuity and sharpness witness on the non-Hilbert Banach space `ℓ^3([3])`:
there exist two $3$-orthonormal bases `(f, τ)` and `(g, ω)` and nonempty subsets `M, N` such that
the subset-localized product hypothesis holds strictly (`crossPairingMax g τ M N = 0`) while the
global cross-pairing maximum equals `1`. -/
theorem witness_ell3_fin3 :
    ∃ (p q : ℝ) (_ : p.HolderConjugate q) (_ : Fact (1 ≤ ENNReal.ofReal p))
      (f g : Fin 3 → StrongDual ℝ (PiLp (ENNReal.ofReal p) (fun _ : Fin 3 ↦ ℝ)))
      (τ ω : Fin 3 → PiLp (ENNReal.ofReal p) (fun _ : Fin 3 ↦ ℝ))
      (M N : Finset (Fin 3)),
      NormedSpace.IsFinitePOrthonormalBasis p f τ ∧
      NormedSpace.IsFinitePOrthonormalBasis p g ω ∧
      M.Nonempty ∧ N.Nonempty ∧
      (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) *
        crossPairingMax g τ M N < 1 ∧
      crossPairingMax g τ Finset.univ Finset.univ = 1 := by
  let hpFact : Fact (1 ≤ ENNReal.ofReal 3) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
  have hpq : (3 : ℝ).HolderConjugate (3 / 2) := ⟨by norm_num, by norm_num, by norm_num⟩
  let f := NormedSpace.piLpCoordCLM 3 ℝ (Fin 3)
  let τ := NormedSpace.piLpBasisFun 3 ℝ (Fin 3)
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let V : PiLp (ENNReal.ofReal 3) (fun _ : Fin 3 ↦ ℝ) ≃ₗᵢ[ℝ]
      PiLp (ENNReal.ofReal 3) (fun _ : Fin 3 ↦ ℝ) :=
    LinearIsometryEquiv.piLpCongrLeft (ENNReal.ofReal 3) ℝ ℝ σ
  let g : Fin 3 → StrongDual ℝ (PiLp (ENNReal.ofReal 3) (fun _ : Fin 3 ↦ ℝ)) :=
    fun j ↦ (f j).comp V.symm.toLinearIsometry.toContinuousLinearMap
  let ω : Fin 3 → PiLp (ENNReal.ofReal 3) (fun _ : Fin 3 ↦ ℝ) := fun j ↦ V (τ j)
  have hfτ : NormedSpace.IsFinitePOrthonormalBasis 3 f τ :=
    NormedSpace.isFinitePOrthonormalBasis_piLp (by norm_num) ℝ (Fin 3)
  have hgω : NormedSpace.IsFinitePOrthonormalBasis 3 g ω := compLinearIsometryEquiv hfτ V
  have hτ_single : ∀ j : Fin 3, τ j = PiLp.single (ENNReal.ofReal 3) j (1 : ℝ) := fun j ↦ by
    dsimp [τ]
    rw [NormedSpace.piLpBasisFun_def]
    rfl
  have hV_symm : ∀ j : Fin 3, V.symm (τ j) = τ (σ.symm j) := fun j ↦ by
    rw [hτ_single j, hτ_single (σ.symm j)]
    simp [V]
  refine ⟨3, 3 / 2, hpq, hpFact, f, g, τ, ω, {0}, {0}, hfτ, hgω,
    Finset.singleton_nonempty 0, Finset.singleton_nonempty 0, ?_, ?_⟩
  · have hg0 : g 0 (τ 0) = 0 := by
      have h01 : (0 : Fin 3) ≠ σ.symm 0 := by decide
      simpa [g, hV_symm 0] using hfτ.apply_basis_ne h01
    have hmax0 : crossPairingMax g τ {0} {0} = 0 := by
      apply le_antisymm
      · rw [crossPairingMax_le_iff _ _ _ _ le_rfl]
        intro j hj k hk
        rw [Finset.mem_singleton] at hj hk
        subst hj hk
        simp [hg0]
      · exact crossPairingMax_nonneg _ _ _ _
    rw [hmax0, mul_zero]
    exact zero_lt_one
  · apply le_antisymm
    · rw [crossPairingMax_le_iff _ _ _ _ zero_le_one]
      intro j _ k _
      calc
        ‖g k (τ j)‖ ≤ ‖g k‖ * ‖τ j‖ := (g k).le_opNorm (τ j)
        _ = 1 * 1 := by rw [hgω.norm_dual k, hfτ.norm_vec j]
        _ = 1 := one_mul 1
    · have hg01 : ‖g 0 (τ 1)‖ = 1 := by
        have hσ1 : σ.symm (1 : Fin 3) = 0 := by decide
        have hval : g 0 (τ 1) = 1 := by
          simpa [g, hV_symm 1, hσ1] using hfτ.apply_basis_self 0
        rw [hval, norm_one]
      rw [← hg01]
      exact norm_apply_le_crossPairingMax g τ (Finset.mem_univ 1) (Finset.mem_univ 0)

private noncomputable def hadamardBasis2 :
    OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) := by
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let w : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun k ↦
    WithLp.toLp 2 (fun j : Fin 2 ↦ if k = 0 then c else if j = 0 then c else -c)
  have hc_mul : c * c = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    dsimp [c]
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hc_conj : starRingEnd ℂ c = c := Complex.conj_ofReal ((Real.sqrt 2)⁻¹ : ℝ)
  have hc_normSq : (‖c‖ : ℂ) ^ 2 = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    dsimp [c]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    norm_cast
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro j k
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases j <;> fin_cases k <;>
      simp [w, hc_conj, hc_mul, hc_normSq] <;>
      norm_num
  let b : Module.Basis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    basisOfLinearIndependentOfCardEqFinrank hw.linearIndependent (by simp)
  have hb_coe : (b : Fin 2 → EuclideanSpace ℂ (Fin 2)) = w :=
    coe_basisOfLinearIndependentOfCardEqFinrank hw.linearIndependent (by simp)
  exact b.toOrthonormalBasis (by rw [hb_coe]; exact hw)

private lemma norm_inner_basisFun_hadamardBasis2 (j k : Fin 2) :
    ‖⟪EuclideanSpace.basisFun (Fin 2) ℂ j, hadamardBasis2 k⟫_ℂ‖ = (Real.sqrt 2)⁻¹ := by
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let w : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun k ↦
    WithLp.toLp 2 (fun j : Fin 2 ↦ if k = 0 then c else if j = 0 then c else -c)
  have hω_coe : (hadamardBasis2 : Fin 2 → EuclideanSpace ℂ (Fin 2)) = w := by
    dsimp [hadamardBasis2]
    rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  have h1 : ⟪EuclideanSpace.basisFun (Fin 2) ℂ j, hadamardBasis2 k⟫_ℂ = w k j := by
    rw [EuclideanSpace.basisFun_inner, hω_coe]
  rw [h1]
  fin_cases j <;> fin_cases k <;> simp [w, c, Complex.norm_real]

/-- Intended-domain non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: the standard orthonormal
basis and the unitary Hadamard basis have global inner-product pairing maximum at most `1 / √2`, so
singleton supports `M = {0}` and `N = {0}` satisfy
`o(M) * o(N) < 1 / max_{j,k} ‖⟪τ j, ω k⟫_ℂ‖^2` and force any jointly supported vector `h` to
vanish. -/
theorem witness_complex_fin2 :
    ∃ (τ ω : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)))
      (M N : Finset (Fin 2)),
      M.Nonempty ∧ N.Nonempty ∧
      (M.card : ℝ) * (N.card : ℝ) <
        1 / hilbertPairingMax ℂ τ ω Finset.univ Finset.univ ^ 2 ∧
      ∀ h : EuclideanSpace ℂ (Fin 2),
        (∀ j ∉ M, ⟪h, τ j⟫_ℂ = 0) → (∀ k ∉ N, ⟪h, ω k⟫_ℂ = 0) → h = 0 := by
  let τ : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℂ
  let ω : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) := hadamardBasis2
  have hmax_le : hilbertPairingMax ℂ τ ω Finset.univ Finset.univ ≤ (Real.sqrt 2)⁻¹ := by
    rw [hilbertPairingMax_def]
    let r : ℝ≥0 := ⟨(Real.sqrt 2)⁻¹, by positivity⟩
    have hr : (r : ℝ) = (Real.sqrt 2)⁻¹ := rfl
    rw [← hr, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro jk _
    rw [← NNReal.coe_le_coe, coe_nnNorm, hr]
    exact le_of_eq (norm_inner_basisFun_hadamardBasis2 jk.1 jk.2)
  have hmax_pos : 0 < hilbertPairingMax ℂ τ ω Finset.univ Finset.univ :=
    hilbertPairingMax_pos_of_neZero τ ω
  have hsq_le : hilbertPairingMax ℂ τ ω Finset.univ Finset.univ ^ 2 ≤ (2 : ℝ)⁻¹ := by
    calc
      hilbertPairingMax ℂ τ ω Finset.univ Finset.univ ^ 2
        ≤ ((Real.sqrt 2)⁻¹) ^ 2 := by gcongr
      _ = (2 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hdiv : (({0} : Finset (Fin 2)).card : ℝ) * (({0} : Finset (Fin 2)).card : ℝ) <
      1 / hilbertPairingMax ℂ τ ω Finset.univ Finset.univ ^ 2 := by
    have hpos_sq : 0 < hilbertPairingMax ℂ τ ω Finset.univ Finset.univ ^ 2 :=
      sq_pos_of_pos hmax_pos
    rw [lt_div_iff₀ hpos_sq]
    simp only [Finset.card_singleton, Nat.cast_one, one_mul]
    linarith
  exact ⟨τ, ω, {0}, {0}, Finset.singleton_nonempty 0, Finset.singleton_nonempty 0, hdiv,
    fun h hhM hhN ↦ eq_zero_of_support_complex_div τ ω hdiv hhM hhN⟩

/-- Intended-domain non-vacuity witness for the Banach-space division-form uncertainty principles
(`functional_ghobber_jaming_div`, `functional_ghobber_jaming_swap_div`,
`functional_ghobber_jaming_subset_div`, and `functional_ghobber_jaming_subset_swap_div`): on
`EuclideanSpace ℂ (Fin 2)` with `p = q = 2`, the standard and Hadamard `2`-orthonormal bases and
nonempty subsets `M = {0}`, `N = {0}` have strictly positive localized cross-pairing maximum and
satisfy all four strict division-form hypotheses simultaneously. -/
theorem witness_functional_ghobber_jaming_div :
    ∃ (p q : ℝ) (_ : p.HolderConjugate q)
      (f g : Fin 2 → StrongDual ℂ (EuclideanSpace ℂ (Fin 2)))
      (τ ω : Fin 2 → EuclideanSpace ℂ (Fin 2))
      (M N : Finset (Fin 2)),
      NormedSpace.IsFinitePOrthonormalBasis p f τ ∧
      NormedSpace.IsFinitePOrthonormalBasis p g ω ∧
      M.Nonempty ∧ N.Nonempty ∧
      0 < crossPairingMax g τ M N ∧
      0 < crossPairingMax f ω M N ∧
      (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) <
        1 / crossPairingMax g τ Finset.univ Finset.univ ∧
      (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) <
        1 / crossPairingMax f ω Finset.univ Finset.univ ∧
      (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) <
        1 / crossPairingMax g τ M N ∧
      (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) <
        1 / crossPairingMax f ω M N := by
  let τ : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℂ
  let ω : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) := hadamardBasis2
  let f := NormedSpace.orthonormalBasisDual τ
  let g := NormedSpace.orthonormalBasisDual ω
  have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hfτ : NormedSpace.IsFinitePOrthonormalBasis 2 f τ :=
    InnerProductSpace.isFinitePOrthonormalBasis_orthonormalBasis τ
  have hgω : NormedSpace.IsFinitePOrthonormalBasis 2 g ω :=
    InnerProductSpace.isFinitePOrthonormalBasis_orthonormalBasis ω
  have hval_g : ∀ j k : Fin 2, ‖g k (τ j)‖ = (Real.sqrt 2)⁻¹ := fun j k ↦ by
    dsimp only [g, τ, ω]
    rw [NormedSpace.orthonormalBasisDual_apply, norm_inner_symm,
      norm_inner_basisFun_hadamardBasis2 j k]
  have hval_f : ∀ k j : Fin 2, ‖f j (ω k)‖ = (Real.sqrt 2)⁻¹ := fun k j ↦ by
    dsimp only [f, τ, ω]
    rw [NormedSpace.orthonormalBasisDual_apply, norm_inner_basisFun_hadamardBasis2 j k]
  have hr_pos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have hr_lt_one : (Real.sqrt 2)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hcard : (({0} : Finset (Fin 2)).card : ℝ) ^ (1 / (2 : ℝ)) *
      (({0} : Finset (Fin 2)).card : ℝ) ^ (1 / (2 : ℝ)) = 1 := by
    simp
  have hmax_eq_g : ∀ M N : Finset (Fin 2), M.Nonempty → N.Nonempty →
      crossPairingMax g τ M N = (Real.sqrt 2)⁻¹ := by
    intro M N ⟨j₀, hj₀⟩ ⟨k₀, hk₀⟩
    apply le_antisymm
    · rw [crossPairingMax_le_iff _ _ _ _ hr_pos.le]
      intro j _ k _
      exact le_of_eq (hval_g j k)
    · rw [← hval_g j₀ k₀]
      exact norm_apply_le_crossPairingMax g τ hj₀ hk₀
  have hmax_eq_f : ∀ M N : Finset (Fin 2), M.Nonempty → N.Nonempty →
      crossPairingMax f ω M N = (Real.sqrt 2)⁻¹ := by
    intro M N ⟨k₀, hk₀⟩ ⟨j₀, hj₀⟩
    apply le_antisymm
    · rw [crossPairingMax_le_iff _ _ _ _ hr_pos.le]
      intro k _ j _
      exact le_of_eq (hval_f k j)
    · rw [← hval_f k₀ j₀]
      exact norm_apply_le_crossPairingMax f ω hk₀ hj₀
  have hM : ({0} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty 0
  have hU : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have h1_lt : (1 : ℝ) < 1 / (Real.sqrt 2)⁻¹ := by
    rw [lt_div_iff₀ hr_pos, one_mul]
    exact hr_lt_one
  refine ⟨2, 2, hpq, f, g, τ, ω, {0}, {0}, hfτ, hgω, hM, hM, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmax_eq_g {0} {0} hM hM]; exact hr_pos
  · rw [hmax_eq_f {0} {0} hM hM]; exact hr_pos
  · rw [hcard, hmax_eq_g Finset.univ Finset.univ hU hU]; exact h1_lt
  · rw [hcard, hmax_eq_f Finset.univ Finset.univ hU hU]; exact h1_lt
  · rw [hcard, hmax_eq_g {0} {0} hM hM]; exact h1_lt
  · rw [hcard, hmax_eq_f {0} {0} hM hM]; exact h1_lt

end Witnesses

end Papers.arxiv_2306_01014
