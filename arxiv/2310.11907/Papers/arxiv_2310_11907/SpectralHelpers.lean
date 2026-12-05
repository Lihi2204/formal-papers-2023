/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Title: Interlacing Properties of Eigenvalues of Laplacian and Net-Laplacian Matrix of Signed
Graphs
Authors: Satyam Guragain, Ravi Srivastava
Source: arXiv:2310.11907 (2023-10-18), https://arxiv.org/abs/2310.11907
Copyright: Copyright (c) 2023 Satyam Guragain, Ravi Srivastava
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Analysis.Matrix.Interlacing

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Matrix Variational and Weyl Spectral Interlacing Helpers

This module develops ascending-eigenvalue Rayleigh-quotient comparison bounds, coupled-subspace
variational transfer, diagonal Weyl perturbation bounds, negation reversal, and reindexing lemmas
for Hermitian matrices over real and `RCLike` scalars, used throughout the formalization of
Guragain and Srivastava (`arXiv:2310.11907`).

## Main declarations

- **Rayleigh-quotient and subspace variational bounds**:
  `Papers.arxiv_2310_11907.eigenvaluesInc_le_of_rayleigh_le`,
  `Papers.arxiv_2310_11907.le_eigenvaluesInc_of_le_rayleigh`,
  `Papers.arxiv_2310_11907.eigenvaluesInc_le_of_subspace_rayleigh_le`,
  `Papers.arxiv_2310_11907.le_eigenvaluesInc_of_subspace_rayleigh_ge`,
  `Papers.arxiv_2310_11907.eigenvaluesInc_le_of_coupled_rayleigh`.
- **Ascending Weyl and spectral-enclosure bounds**:
  `Papers.arxiv_2310_11907.eigenvaluesInc_neg_rev`,
  `Papers.arxiv_2310_11907.eigenvaluesInc_add_le_add_last`,
  `Papers.arxiv_2310_11907.le_eigenvaluesInc_add_zero_add`,
  `Papers.arxiv_2310_11907.eigenvaluesInc_bounds`,
  `Papers.arxiv_2310_11907.eigenvaluesInc_add_bounds`,
  `Papers.arxiv_2310_11907.eigenvaluesInc_add_diagonal_bounds`,
  `Papers.arxiv_2310_11907.eigenvaluesInc_add_diagonal_const`,
  `Papers.arxiv_2310_11907.stepInterlaces_reindex`.

## Source correspondence

Corresponds to Section 1 (Notations I–VI: ordered spectrum, Courant–Fischer min-max/max-min
theorem `\label{v}`, and Weyl's eigenvalue inequality `\label{vi}`) of `arXiv:2310.11907`
(`main.tex`, lines 61–85).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_11907

open Finset Matrix

section SpectralHelpers

private lemma exists_mem_ne_zero_of_finrank_pos {n : Type*} {F : Submodule ℝ (n → ℝ)}
    (hk : 1 ≤ Module.finrank ℝ F) : ∃ x ∈ F, x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot fun h ↦ by rw [h, finrank_bot] at hk; omega

private lemma exists_submodule_le_finrank_eq' {n : Type*} (B : Submodule ℝ (n → ℝ)) {k : ℕ}
    (hk : k ≤ Module.finrank ℝ B) :
    ∃ F : Submodule ℝ (n → ℝ), F ≤ B ∧ Module.finrank ℝ F = k := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hk
  have hv' := hv.map' B.subtype (Submodule.ker_subtype _)
  exact ⟨Submodule.span ℝ (Set.range (B.subtype ∘ v)),
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (v j).2),
    by rw [finrank_span_eq_card hv', Fintype.card_fin]⟩

/-- One-sided Rayleigh lower bound: if an injective linear map `e` satisfies
`rayleighQuotient A (e x) ≤ rayleighQuotient B x` for all `x ≠ 0`, then
`λ_j(A) ≤ λ_j(B)` in ascending order. -/
theorem eigenvaluesInc_le_of_rayleigh_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {B : Matrix m m ℝ} {A : Matrix n n ℝ}
    (hB : B.IsHermitian) (hA : A.IsHermitian) {e : (m → ℝ) →ₗ[ℝ] (n → ℝ)}
    (he : Function.Injective e)
    (hle : ∀ x : m → ℝ, x ≠ 0 → rayleighQuotient A (e x) ≤ rayleighQuotient B x)
    (j : Fin (Fintype.card m)) :
    hA.eigenvaluesInc (Fin.castLE (by
      simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective he) j) ≤
      hB.eigenvaluesInc j := by
  have hcard : Fintype.card m ≤ Fintype.card n := by
    simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective he
  obtain ⟨cA, hcA⟩ := hA.bddBelow_rayleighQuotient ⊤
  calc hA.eigenvaluesInc (Fin.castLE hcard j)
      = minMaxFunctional (rayleighQuotient A) (j.1 + 1) :=
        hA.eigenvaluesInc_eq_minMaxFunctional (Fin.castLE hcard j)
    _ ≤ minMaxSubspaceFunctional (rayleighQuotient A) (LinearMap.range e) (j.1 + 1) :=
        minMaxFunctional_le_minMaxSubspaceFunctional (LinearMap.range e) (Nat.succ_pos _)
          (by rw [LinearMap.finrank_range_of_inj he, Module.finrank_pi]; exact j.2)
          ⟨cA, fun _ ⟨x, hx0, hr⟩ ↦ hr ▸ hcA ⟨x, trivial, hx0, rfl⟩⟩
    _ = minMaxSubspaceFunctional (rayleighQuotient A ∘ e) ⊤ (j.1 + 1) := by
        rw [minMaxSubspaceFunctional_range (rayleighQuotient A) he, minMaxSubspaceFunctional_top]
    _ ≤ minMaxSubspaceFunctional (rayleighQuotient B) ⊤ (j.1 + 1) :=
        minMaxSubspaceFunctional_mono ⊤ (Nat.succ_pos _)
          (by simpa only [finrank_top, Module.finrank_pi] using Nat.succ_le_of_lt j.2)
          (fun x _ hx0 ↦ hle x hx0)
          ⟨cA, fun _ ⟨x, _, hx0, hr⟩ ↦
            hr ▸ hcA ⟨e x, trivial, fun h ↦ hx0 (he (h.trans (map_zero e).symm)), rfl⟩⟩
          (hB.bddAbove_rayleighQuotient ⊤)
    _ = hB.eigenvaluesInc j := by
        rw [minMaxSubspaceFunctional_top]; exact (hB.eigenvaluesInc_eq_minMaxFunctional j).symm

/-- Dual one-sided Rayleigh upper bound: if an injective linear map `e` satisfies
`rayleighQuotient B x ≤ rayleighQuotient A (e x)` for all `x ≠ 0`, then
`λ_j(B) ≤ λ_{j + (|n| - |m|)}(A)` in ascending order. -/
theorem le_eigenvaluesInc_of_le_rayleigh {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {B : Matrix m m ℝ} {A : Matrix n n ℝ}
    (hB : B.IsHermitian) (hA : A.IsHermitian) {e : (m → ℝ) →ₗ[ℝ] (n → ℝ)}
    (he : Function.Injective e)
    (hhigh : ∀ x : m → ℝ, x ≠ 0 → rayleighQuotient B x ≤ rayleighQuotient A (e x))
    (j : Fin (Fintype.card m)) :
    hB.eigenvaluesInc j ≤
      hA.eigenvaluesInc ⟨j.1 + (Fintype.card n - Fintype.card m), by
        have hcard : Fintype.card m ≤ Fintype.card n := by
          simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective he
        have hj := j.2
        omega⟩ := by
  have hcard : Fintype.card m ≤ Fintype.card n := by
    simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective he
  have hneg := eigenvaluesInc_le_of_rayleigh_le hB.neg hA.neg he (fun x hx0 ↦ by
    rw [rayleighQuotient_neg_matrix, rayleighQuotient_neg_matrix]
    exact neg_le_neg (hhigh x hx0)) j.rev
  rw [hA.eigenvaluesInc_neg, hB.eigenvaluesInc_neg, Fin.rev_rev, neg_le_neg_iff] at hneg
  exact hneg.trans (le_of_eq (congrArg hA.eigenvaluesInc (Fin.ext (by
    simp only [Fin.val_rev, Fin.val_castLE]; have := j.2; omega))))

/-- Negation symmetry for ascending eigenvalues: `λ_j(A) = -λ_{j.rev}(-A)`. -/
theorem eigenvaluesInc_neg_rev {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (j : Fin (Fintype.card n)) :
    hA.eigenvaluesInc j = -hA.neg.eigenvaluesInc j.rev := by
  rw [hA.eigenvaluesInc_neg, Fin.rev_rev, neg_neg]

/-- If `rayleighQuotient A x ≤ c` on nonzero vectors of a `k`-dimensional subspace (`1 ≤ k`), then
the `(k - 1)`-st ascending eigenvalue of `A` is at most `c`. -/
theorem eigenvaluesInc_le_of_subspace_rayleigh_le {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (H : Submodule ℝ (n → ℝ))
    {k : ℕ} (hk1 : 1 ≤ k) (hH : Module.finrank ℝ H = k) {c : ℝ}
    (hle : ∀ x ∈ H, x ≠ 0 → rayleighQuotient A x ≤ c) :
    hA.eigenvaluesInc ⟨k - 1, by
      have hle_n : Module.finrank ℝ H ≤ Fintype.card n := by
        simpa only [Module.finrank_pi] using Submodule.finrank_le H
      omega⟩ ≤ c := by
  have hle_n : k ≤ Fintype.card n := by
    rw [← hH]
    simpa only [Module.finrank_pi] using Submodule.finrank_le H
  set j : Fin (Fintype.card n) := ⟨k - 1, by omega⟩
  have hjk : j.1 + 1 = k := by simp [j]; omega
  obtain ⟨cA, hcA⟩ := hA.bddBelow_rayleighQuotient ⊤
  have hbdd : BddBelow {r : ℝ | ∃ F : Submodule ℝ (n → ℝ),
      Module.finrank ℝ F = k ∧ subspaceSupNonZero (rayleighQuotient A) F = r} := by
    refine ⟨min cA 0, fun _ ⟨F, hFk, hr⟩ ↦ hr ▸ ?_⟩
    by_cases hb : BddAbove {r : ℝ | ∃ x ∈ F, x ≠ 0 ∧ rayleighQuotient A x = r}
    · obtain ⟨x, hxF, hx0⟩ := exists_mem_ne_zero_of_finrank_pos (hFk ▸ hk1)
      exact (min_le_left cA 0).trans
        ((hcA ⟨x, trivial, hx0, rfl⟩).trans (le_csSup hb ⟨x, hxF, hx0, rfl⟩))
    · rw [subspaceSupNonZero_def, Real.sSup_of_not_bddAbove hb]; exact min_le_right cA 0
  obtain ⟨x₀, hx₀H, hx₀0⟩ := exists_mem_ne_zero_of_finrank_pos (hH ▸ hk1)
  have hsup : subspaceSupNonZero (rayleighQuotient A) H ≤ c :=
    csSup_le ⟨_, x₀, hx₀H, hx₀0, rfl⟩ fun _ ⟨x, hxH, hx0, hrx⟩ ↦ hrx ▸ hle x hxH hx0
  rw [hA.eigenvaluesInc_eq_minMaxFunctional j, hjk, minMaxFunctional_def]
  exact (csInf_le hbdd ⟨H, hH, rfl⟩).trans hsup

/-- If `c ≤ rayleighQuotient A x` on nonzero vectors of a `k`-dimensional subspace (`1 ≤ k`), then
`c` is at most the `(|n| - k)`-th ascending eigenvalue of `A`. -/
theorem le_eigenvaluesInc_of_subspace_rayleigh_ge {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (H : Submodule ℝ (n → ℝ))
    {k : ℕ} (hk1 : 1 ≤ k) (hH : Module.finrank ℝ H = k) {c : ℝ}
    (hge : ∀ x ∈ H, x ≠ 0 → c ≤ rayleighQuotient A x) :
    c ≤ hA.eigenvaluesInc ⟨Fintype.card n - k, by
      have hle_n : Module.finrank ℝ H ≤ Fintype.card n := by
        simpa only [Module.finrank_pi] using Submodule.finrank_le H
      omega⟩ := by
  have hle_n : k ≤ Fintype.card n := by
    rw [← hH]
    simpa only [Module.finrank_pi] using Submodule.finrank_le H
  have hneg := eigenvaluesInc_le_of_subspace_rayleigh_le hA.neg H hk1 hH (c := -c)
    fun x hx hx0 ↦ by rw [rayleighQuotient_neg_matrix]; exact neg_le_neg (hge x hx hx0)
  rw [hA.eigenvaluesInc_neg] at hneg
  have hrev :
      (⟨k - 1, by omega⟩ : Fin (Fintype.card n)).rev = ⟨Fintype.card n - k, by omega⟩ := by
    ext; simp; omega
  rw [hrev] at hneg
  linarith

/-- Coupled-subspace variational transfer: if `H₀` has codimension `1`, `T₁, T₂` are injective
on `H₀`, and `rayleighQuotient A (T₁ γ) ≤ rayleighQuotient B (T₂ γ)` for nonzero `γ ∈ H₀`, then
`λ_{p-1}(A) ≤ λ_p(B)` for `1 ≤ p`. -/
theorem eigenvaluesInc_le_of_coupled_rayleigh {n : Type*} [Fintype n] [DecidableEq n]
    {B A : Matrix n n ℝ} (hB : B.IsHermitian) (hA : A.IsHermitian) (H₀ : Submodule ℝ (n → ℝ))
    (hH₀ : Module.finrank ℝ H₀ + 1 = Fintype.card n) (T₁ T₂ : (n → ℝ) →ₗ[ℝ] (n → ℝ))
    (hT₁ : Function.Injective (T₁ ∘ₗ H₀.subtype))
    (hT₂ : Function.Injective (T₂ ∘ₗ H₀.subtype))
    (hle : ∀ γ ∈ H₀, γ ≠ 0 → rayleighQuotient A (T₁ γ) ≤ rayleighQuotient B (T₂ γ))
    (p : Fin (Fintype.card n)) (hp : 1 ≤ p.1) :
    hA.eigenvaluesInc ⟨p.1 - 1, by omega⟩ ≤ hB.eigenvaluesInc p := by
  let ι₁ : H₀ →ₗ[ℝ] (n → ℝ) := T₁ ∘ₗ H₀.subtype
  let ι₂ : H₀ →ₗ[ℝ] (n → ℝ) := T₂ ∘ₗ H₀.subtype
  let H₂ : Submodule ℝ (n → ℝ) := LinearMap.range ι₂
  have hH₂ : Module.finrank ℝ H₂ = Module.finrank ℝ H₀ := LinearMap.finrank_range_of_inj hT₂
  obtain ⟨cA, hcA⟩ := hA.bddBelow_rayleighQuotient ⊤
  have hbddA : BddBelow {r : ℝ | ∃ F : Submodule ℝ (n → ℝ),
      Module.finrank ℝ F = p.1 ∧ subspaceSupNonZero (rayleighQuotient A) F = r} := by
    refine ⟨min cA 0, fun _ ⟨F, hFk, hr⟩ ↦ hr ▸ ?_⟩
    by_cases hb : BddAbove {r : ℝ | ∃ x ∈ F, x ≠ 0 ∧ rayleighQuotient A x = r}
    · obtain ⟨x, hxF, hx0⟩ := exists_mem_ne_zero_of_finrank_pos (by omega : 1 ≤ Module.finrank ℝ F)
      exact (min_le_left cA 0).trans
        ((hcA ⟨x, trivial, hx0, rfl⟩).trans (le_csSup hb ⟨x, hxF, hx0, rfl⟩))
    · rw [subspaceSupNonZero_def, Real.sSup_of_not_bddAbove hb]; exact min_le_right cA 0
  have hstep : ∀ F : Submodule ℝ (n → ℝ), Module.finrank ℝ F = p.1 + 1 →
      hA.eigenvaluesInc ⟨p.1 - 1, by omega⟩ ≤ subspaceSupNonZero (rayleighQuotient B) F := by
    intro F hF
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq F H₂
    have hsup_le : Module.finrank ℝ (F ⊔ H₂ : Submodule ℝ (n → ℝ)) ≤ Fintype.card n := by
      simpa only [Module.finrank_pi] using Submodule.finrank_le (F ⊔ H₂ : Submodule ℝ (n → ℝ))
    have hinf_ge : p.1 ≤ Module.finrank ℝ (F ⊓ H₂ : Submodule ℝ (n → ℝ)) := by omega
    obtain ⟨G', hG'le, hG'dim⟩ :=
      exists_submodule_le_finrank_eq' (F ⊓ H₂ : Submodule ℝ (n → ℝ)) hinf_ge
    let G : Submodule ℝ H₀ := G'.comap ι₂
    have hG_map : G.map ι₂ = G' := by
      rw [Submodule.map_comap_eq, inf_eq_right]
      exact hG'le.trans inf_le_right
    have hGdim : Module.finrank ℝ G = p.1 := by
      have heq := (Submodule.equivMapOfInjective ι₂ hT₂ G).finrank_eq
      rwa [hG_map, hG'dim] at heq
    let G'' : Submodule ℝ (n → ℝ) := G.map ι₁
    have hG''dim : Module.finrank ℝ G'' = p.1 := by
      rw [← (Submodule.equivMapOfInjective ι₁ hT₁ G).finrank_eq, hGdim]
    obtain ⟨x₀, hx₀G'', hx₀0⟩ := exists_mem_ne_zero_of_finrank_pos (hG''dim ▸ hp)
    have hsub_le : subspaceSupNonZero (rayleighQuotient A) G'' ≤
        subspaceSupNonZero (rayleighQuotient B) F := by
      refine csSup_le ⟨_, x₀, hx₀G'', hx₀0, rfl⟩ fun _ ⟨x, hxG'', hx0, hrx⟩ ↦ ?_
      obtain ⟨γ, hγG, hγx⟩ := Submodule.mem_map.mp hxG''
      have hγ0 : (γ : n → ℝ) ≠ 0 := fun h0 ↦ hx0 (by rw [← hγx]; simp [ι₁, h0])
      have hy_mem : ι₂ γ ∈ F := (hG'le (hG_map ▸ Submodule.mem_map_of_mem hγG)).1
      have hy_ne : ι₂ γ ≠ 0 :=
        fun h0 ↦ hγ0 (Subtype.ext_iff.mp (hT₂ (h0.trans (map_zero ι₂).symm)))
      have hrate : rayleighQuotient A x ≤ rayleighQuotient B (ι₂ γ) := by
        rw [← hγx]
        exact hle γ.1 γ.2 hγ0
      exact hrx ▸ hrate.trans
        (le_csSup (hB.bddAbove_rayleighQuotient F) ⟨ι₂ γ, hy_mem, hy_ne, rfl⟩)
    rw [hA.eigenvaluesInc_eq_minMaxFunctional ⟨p.1 - 1, by omega⟩,
      show (⟨p.1 - 1, by omega⟩ : Fin (Fintype.card n)).1 + 1 = p.1 by simp; omega,
      minMaxFunctional_def]
    exact (csInf_le hbddA ⟨G'', hG''dim, rfl⟩).trans hsub_le
  rw [hB.eigenvaluesInc_eq_minMaxFunctional p, minMaxFunctional_def]
  obtain ⟨F₀, _, hF₀⟩ := exists_submodule_le_finrank_eq' (⊤ : Submodule ℝ (n → ℝ))
    (by simpa only [finrank_top, Module.finrank_pi] using Nat.succ_le_of_lt p.2)
  exact le_csInf ⟨_, F₀, hF₀, rfl⟩ fun _ ⟨F, hFk, hr⟩ ↦ hr ▸ hstep F hFk

/-- Ascending Weyl upper bound: `λ_i(A + B) ≤ λ_i(A) + λ_last(B)`. -/
theorem eigenvaluesInc_add_le_add_last {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] [Nonempty n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : Fin (Fintype.card n)) :
    (hA.add hB).eigenvaluesInc i ≤
      hA.eigenvaluesInc i + hB.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos
        Nat.one_pos⟩ := by
  have hk : (i.rev : ℕ) + ((⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
      Fin (Fintype.card n)).rev : ℕ) ≤ (i.rev : ℕ) := by
    simp only [Fin.val_rev]; have := Fintype.card_pos (α := n); omega
  have hw := hA.eigenvalues₀_add_le hB hk
  simpa only [IsHermitian.eigenvaluesInc_def, Fin.rev_rev] using hw

/-- Ascending Weyl lower bound: `λ_i(A) + λ_0(B) ≤ λ_i(A + B)`. -/
theorem le_eigenvaluesInc_add_zero_add {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] [Nonempty n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : Fin (Fintype.card n)) :
    hA.eigenvaluesInc i + hB.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤
      (hA.add hB).eigenvaluesInc i := by
  have hk : (i.rev : ℕ) + Fintype.card n ≤
      (i.rev : ℕ) + ((⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n)).rev : ℕ) + 1 := by
    simp only [Fin.val_rev]; have := Fintype.card_pos (α := n); omega
  have hw := hA.le_eigenvalues₀_add hB hk
  simpa only [IsHermitian.eigenvaluesInc_def, Fin.rev_rev] using hw

/-- Spectral enclosure from quadratic-form bounds: if `c₁ (x ⬝ᵥ x) ≤ x ⬝ᵥ B *ᵥ x ≤ c₂ (x ⬝ᵥ x)`,
then every ascending eigenvalue of `B` lies in `[c₁, c₂]`. -/
theorem eigenvaluesInc_bounds {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.IsHermitian) {c₁ c₂ : ℝ}
    (hlow : ∀ x : n → ℝ, c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ B *ᵥ x)
    (hhigh : ∀ x : n → ℝ, x ⬝ᵥ B *ᵥ x ≤ c₂ * (x ⬝ᵥ x)) (i : Fin (Fintype.card n)) :
    c₁ ≤ hB.eigenvaluesInc i ∧ hB.eigenvaluesInc i ≤ c₂ := by
  have hne : Nonempty n := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt i.2)
  have hdim : Module.finrank ℝ (⊤ : Submodule ℝ (n → ℝ)) = Fintype.card n := by
    rw [finrank_top, Module.finrank_pi]
  have h0 : c₁ ≤ hB.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
    have hge := le_eigenvaluesInc_of_subspace_rayleigh_ge hB (⊤ : Submodule ℝ (n → ℝ))
      Fintype.card_pos hdim (c := c₁) fun x _ hx0 ↦
        (le_rayleighQuotient_iff hx0).mpr (hlow x)
    simpa only [Nat.sub_self] using hge
  have hlast :
      hB.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ c₂ :=
    eigenvaluesInc_le_of_subspace_rayleigh_le hB (⊤ : Submodule ℝ (n → ℝ))
      Fintype.card_pos hdim (c := c₂) fun x _ hx0 ↦
        (rayleighQuotient_le_iff hx0).mpr (hhigh x)
  exact ⟨h0.trans (hB.eigenvaluesInc_mono (Nat.zero_le _)),
    (hB.eigenvaluesInc_mono (Nat.le_pred_of_lt i.2)).trans hlast⟩

/-- Weyl perturbation bounds from quadratic-form bounds on the perturbation matrix `B`. -/
theorem eigenvaluesInc_add_bounds {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) {c₁ c₂ : ℝ}
    (hlow : ∀ x : n → ℝ, c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ B *ᵥ x)
    (hhigh : ∀ x : n → ℝ, x ⬝ᵥ B *ᵥ x ≤ c₂ * (x ⬝ᵥ x)) (i : Fin (Fintype.card n)) :
    hA.eigenvaluesInc i + c₁ ≤ (hA.add hB).eigenvaluesInc i ∧
      (hA.add hB).eigenvaluesInc i ≤ hA.eigenvaluesInc i + c₂ := by
  have hne : Nonempty n := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt i.2)
  have hB0 := (eigenvaluesInc_bounds hB hlow hhigh ⟨0, Fintype.card_pos⟩).1
  have hBlast := (eigenvaluesInc_bounds hB hlow hhigh
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩).2
  exact ⟨by linarith [le_eigenvaluesInc_add_zero_add hA hB i],
    by linarith [eigenvaluesInc_add_le_add_last hA hB i]⟩

/-- Weyl perturbation bounds for adding a real diagonal matrix bounded entrywise by `[c₁, c₂]`. -/
theorem eigenvaluesInc_add_diagonal_bounds {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (d : n → ℝ) {c₁ c₂ : ℝ}
    (hd : ∀ v, c₁ ≤ d v ∧ d v ≤ c₂) (i : Fin (Fintype.card n)) :
    hA.eigenvaluesInc i + c₁ ≤ (hA.add (isHermitian_diagonal d)).eigenvaluesInc i ∧
      (hA.add (isHermitian_diagonal d)).eigenvaluesInc i ≤ hA.eigenvaluesInc i + c₂ := by
  refine eigenvaluesInc_add_bounds hA (isHermitian_diagonal d) (fun x ↦ ?_) (fun x ↦ ?_) i
  · simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hsq : 0 ≤ x v * x v := mul_self_nonneg (x v)
    nlinarith [(hd v).1]
  · simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hsq : 0 ≤ x v * x v := mul_self_nonneg (x v)
    nlinarith [(hd v).2]

/-- Adding a constant multiple of the identity matrix shifts all ascending eigenvalues by that
constant. -/
theorem eigenvaluesInc_add_diagonal_const {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (c : ℝ) (i : Fin (Fintype.card n)) :
    (hA.add (isHermitian_diagonal (fun _ ↦ c))).eigenvaluesInc i = hA.eigenvaluesInc i + c := by
  have hb := eigenvaluesInc_add_diagonal_bounds hA (fun _ ↦ c) (fun _ ↦ ⟨le_rfl, le_rfl⟩) i
  exact le_antisymm hb.2 hb.1

/-- Reindexing both matrices preserves single-step interlacing. -/
theorem stepInterlaces_reindex {𝕜 m n m' n' : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']
    {B : Matrix m m 𝕜} {A : Matrix n n 𝕜} {hB : B.IsHermitian} {hA : A.IsHermitian}
    (h : StepInterlaces hB hA) (eB : m ≃ m') (eA : n ≃ n') :
    StepInterlaces (hB.reindex eB) (hA.reindex eA) := by
  rw [stepInterlaces_iff_card_succ_eq_and_interlaces]
  have hcm : Fintype.card m' = Fintype.card m := (Fintype.card_congr eB).symm
  have hcn : Fintype.card n' = Fintype.card n := (Fintype.card_congr eA).symm
  exact ⟨by have := h.card_succ_eq; omega, h.interlaces.reindex eB eA⟩

end SpectralHelpers

end Papers.arxiv_2310_11907
