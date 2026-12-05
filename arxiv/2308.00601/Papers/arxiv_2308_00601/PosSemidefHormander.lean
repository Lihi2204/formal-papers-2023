module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudra Kamat, "On Simultaneous Symplectic
   Diagonalization in the sense of Williamson's Theorem", arXiv:2308.00601,
   https://arxiv.org/abs/2308.00601v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2308_00601.Williamson

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Geometry.Symplectic.Darboux.Basis
import TauCeti.Geometry.Symplectic.Finrank

/-!
# Positive-Semidefinite Hörmander Theorem and Appendix 6.1 (`arXiv:2308.00601` §2 & App. 6.1)

Formalization of the positive-semidefinite normal-form theorem of Hörmander (`arXiv:2308.00601`,
§2 L204–329) and its symplectic-kernel matrix specialization in Appendix 6.1 (L788–944).

## Main declarations

* `Papers.arxiv_2308_00601.complexSymplectic_eq_zero_of_mem_maxGenEigenspace`: generalized
  eigenspaces of `complexSkewEnd ω f` for `μ + ν ≠ 0` are `ω_ℂ`-orthogonal (`lem9`).
* `Papers.arxiv_2308_00601.assocForm_eq_zero_of_apply_eq_zero_of_nonneg`,
  `Papers.arxiv_2308_00601.mem_ker_skewEnd_of_apply_eq_zero_of_nonneg`: isotropic vectors of a
  positive-semidefinite quadratic form lie in the radical / kernel of `skewEnd ω f` (`prop1`).
* `Papers.arxiv_2308_00601.maxGenEigenspace_skewEnd_nonzero_purelyImaginary`: nonzero eigenvalues
  of `complexSkewEnd ω f` for `f ≥ 0` are purely imaginary (`lem7`).
* `Papers.arxiv_2308_00601.range_eq_orthogonal_ker_of_skewAdjoint`: `Im(T) = (ker T)^ω` for
  `ω`-skew-adjoint endomorphisms `T` (`lem6`).
* `Papers.arxiv_2308_00601.maxGenEigenspace_skewEnd_eq_eigenspace`: generalized eigenspaces of
  `complexSkewEnd ω f` for `μ ≠ 0` coincide with ordinary eigenspaces (`lem8`).
* `Papers.arxiv_2308_00601.horm1_k_ge_one_counterexample`,
  `Papers.arxiv_2308_00601.hormander_posSemidef`,
  `Papers.arxiv_2308_00601.hormander_posSemidef_matrix`: repaired positive-semidefinite
  Hörmander theorem (`0 ≤ k`, `k + l ≤ n`), counterexample to `1 ≤ k`, and block matrix form.
* `Papers.arxiv_2308_00601.hormander_posSemidef_of_isSymplectic_ker`,
  `Papers.arxiv_2308_00601.hormander_posSemidef_of_isSymplectic_ker_matrix`: Corollary `semi`
  (`l = 0` when `ker F` is symplectic) and its block matrix form.
* `Papers.arxiv_2308_00601.posSemidef_matrix_williamson_of_isSymplectic_ker`: Appendix 6.1
  sorted symplectic diagonalization for positive-semidefinite matrices with symplectic kernel.

## Formalization notes

* `horm1_k_ge_one_counterexample`: Theorem `horm1` writes `1 ≤ k ≤ k + l ≤ n`, which fails when
  `f = 0` (or `f(q, p) = q^2`) on `ℝ^2`; the sharp bound is `0 ≤ k` (`k + l ≤ n`).
-/

public section

noncomputable section

open Module TauCeti TauCeti.SymplecticForm
open scoped BigOperators InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2308_00601

/-! ### 1. Generalized Eigenspaces and Radical Lemmas (`lem9`, `prop1`, `lem7`, `lem6`, `lem8`) -/

section Lemmas

private lemma omega_zero_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : SymplecticForm V) (v : V) : ω 0 v = 0 := by
  change ω.toBilinForm 0 v = 0; simp

private lemma omega_zero_right {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : SymplecticForm V) (v : V) : ω v 0 = 0 := by
  change ω.toBilinForm v 0 = 0; simp

private lemma realPart_complexSkewEnd' {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (f : QuadraticForm ℝ V) (v : ℂ ⊗[ℝ] V) :
    TauCeti.realPart V (complexSkewEnd ω f v) = skewEnd ω f (TauCeti.realPart V v) := by
  rw [complexSkewEnd_eq_baseChange, TauCeti.realPart_baseChange]

private lemma imaginaryPart_complexSkewEnd' {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (f : QuadraticForm ℝ V) (v : ℂ ⊗[ℝ] V) :
    TauCeti.imaginaryPart V (complexSkewEnd ω f v) =
      skewEnd ω f (TauCeti.imaginaryPart V v) := by
  rw [complexSkewEnd_eq_baseChange, TauCeti.imaginaryPart_baseChange]

private lemma complexSymplectic_eq_zero_of_mem_genEigenspace {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {ω : SymplecticForm V} {f : QuadraticForm ℝ V}
    {μ ν : ℂ} (hsum : μ + ν ≠ 0) :
    ∀ (n k m : ℕ) {v w : ℂ ⊗[ℝ] V},
      k + m ≤ n →
      v ∈ Module.End.genEigenspace (complexSkewEnd ω f) μ k →
      w ∈ Module.End.genEigenspace (complexSkewEnd ω f) ν m →
      complexSymplectic ω v w = 0 := by
  intro n
  induction n with
  | zero =>
    intro k m v w hkm hv hw
    obtain rfl : k = 0 := by omega
    rw [Nat.cast_zero, Module.End.genEigenspace_zero, Submodule.mem_bot] at hv
    simp [hv]
  | succ n ih =>
    intro k m v w hkm hv hw
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Nat.cast_zero, Module.End.genEigenspace_zero, Submodule.mem_bot] at hv; simp [hv]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.cast_zero, Module.End.genEigenspace_zero, Submodule.mem_bot] at hw; simp [hw]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    let F := complexSkewEnd ω f
    have hv' : (F - μ • (1 : Module.End ℂ (ℂ ⊗[ℝ] V))) v ∈ Module.End.genEigenspace F μ k' := by
      rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hv ⊢
      rwa [← mul_apply_eq_comp, ← pow_succ]
    have hw' : (F - ν • (1 : Module.End ℂ (ℂ ⊗[ℝ] V))) w ∈ Module.End.genEigenspace F ν m' := by
      rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hw ⊢
      rwa [← mul_apply_eq_comp, ← pow_succ]
    have h1 : complexSymplectic ω ((F - μ • 1) v) w = 0 := ih k' (m' + 1) (by omega) hv' hw
    have h2 : complexSymplectic ω v ((F - ν • 1) w) = 0 := ih (k' + 1) m' (by omega) hv hw'
    have h1' : complexSymplectic ω (F v) w - μ * complexSymplectic ω v w = 0 := by
      simpa [F, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul] using h1
    have h2' : complexSymplectic ω v (F w) - ν * complexSymplectic ω v w = 0 := by
      simpa [F, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul] using h2
    have h0 : (μ + ν) * complexSymplectic ω v w = 0 := by
      have hskew := complexSymplectic_complexSkewEnd_left ω f v w
      change complexSymplectic ω (F v) w = -complexSymplectic ω v (F w) at hskew
      linear_combination -h1' - h2' + hskew
    exact (mul_eq_zero.1 h0).resolve_left hsum

/-- Lemma `lem9`: generalized eigenvectors of `complexSkewEnd ω f` for eigenvalues `μ, ν` with
`μ + ν ≠ 0` are `ω_ℂ`-orthogonal. -/
theorem complexSymplectic_eq_zero_of_mem_maxGenEigenspace {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {ω : SymplecticForm V} {f : QuadraticForm ℝ V}
    {μ ν : ℂ} {v w : ℂ ⊗[ℝ] V}
    (hv : v ∈ Module.End.maxGenEigenspace (complexSkewEnd ω f) μ)
    (hw : w ∈ Module.End.maxGenEigenspace (complexSkewEnd ω f) ν) (hsum : μ + ν ≠ 0) :
    complexSymplectic ω v w = 0 := by
  rw [Module.End.maxGenEigenspace, Module.End.mem_genEigenspace_top] at hv hw
  obtain ⟨k, hk⟩ := hv
  obtain ⟨m, hm⟩ := hw
  exact complexSymplectic_eq_zero_of_mem_genEigenspace hsum (k + m) k m le_rfl
    (Module.End.mem_genEigenspace_nat.2 hk) (Module.End.mem_genEigenspace_nat.2 hm)

/-- Proposition `prop1`: if `f ≥ 0` and `f v = 0`, then `assocForm f v w = 0` for all `w`. -/
theorem assocForm_eq_zero_of_apply_eq_zero_of_nonneg {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f : QuadraticForm ℝ V} (hf : ∀ x, 0 ≤ f x) {v : V} (hv : f v = 0) (w : V) :
    assocForm f v w = 0 := by
  let a : ℝ := assocForm f v w
  have hexp : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * f w := fun t ↦ by
    have h := hf (v + t • w)
    have hpol : f (v + t • w) = f v + f (t • w) + 2 * assocForm f v (t • w) := by
      have hp := assocForm_eq_half_polar f v (t • w)
      rw [QuadraticMap.polar] at hp
      linarith
    have ha_smul : assocForm f v (t • w) = t * a := by simp [a]
    rw [hpol, hv, zero_add, QuadraticMap.map_smul, smul_eq_mul, ha_smul] at h
    linarith
  by_cases hfw : f w = 0
  · have ht := hexp (-a)
    rw [hfw, mul_zero, add_zero] at ht
    nlinarith [sq_nonneg a]
  · have hfw_pos : 0 < f w := lt_of_le_of_ne (hf w) (Ne.symm hfw)
    have ht := hexp (-a / f w)
    have hcalc : 2 * (-a / f w) * a + (-a / f w) ^ 2 * f w = -(a ^ 2) / f w := by
      field_simp; ring
    rw [hcalc, le_div_iff₀ hfw_pos, zero_mul] at ht
    nlinarith [sq_nonneg a]

/-- Proposition `prop1` (operator form): if `f ≥ 0` and `f v = 0`, then
`v ∈ LinearMap.ker (skewEnd ω f)`. -/
theorem mem_ker_skewEnd_of_apply_eq_zero_of_nonneg {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) {f : QuadraticForm ℝ V}
    (hf : ∀ x, 0 ≤ f x) {v : V} (hv : f v = 0) : v ∈ LinearMap.ker (skewEnd ω f) := by
  rw [ker_skewEnd, radical_eq_ker_assocForm, LinearMap.mem_ker]
  exact LinearMap.ext fun w ↦ assocForm_eq_zero_of_apply_eq_zero_of_nonneg hf hv w

/-- Lemma `lem7`: if `f ≥ 0`, every nonzero eigenvalue of `complexSkewEnd ω f` is purely
imaginary. -/
theorem maxGenEigenspace_skewEnd_nonzero_purelyImaginary {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {ω : SymplecticForm V} {f : QuadraticForm ℝ V}
    (hf : ∀ x, 0 ≤ f x) {μ : ℂ} {v : ℂ ⊗[ℝ] V} (hv0 : v ≠ 0)
    (hv : v ∈ Module.End.maxGenEigenspace (complexSkewEnd ω f) μ) (hμ0 : μ ≠ 0) : μ.re = 0 := by
  by_contra hre
  have hsum_conj : μ + star μ ≠ 0 := by
    intro h; apply hre
    have h1 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at h1
    linarith
  have hsum_self : μ + μ ≠ 0 := by
    intro h; apply hμ0
    have h2 : (2 : ℂ) * μ = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
  have hsum_conj_self : star μ + star μ ≠ 0 := by
    intro h; apply hsum_self
    have h' := congrArg star h
    simpa [star_add] using h'
  have hker_real : ∀ u ∈ Module.End.maxGenEigenspace (complexSkewEnd ω f) μ,
      TauCeti.realPart V u ∈ LinearMap.ker (skewEnd ω f) := by
    intro u hu
    have hFu : complexSkewEnd ω f u ∈ Module.End.maxGenEigenspace (complexSkewEnd ω f) μ :=
      Module.End.genEigenspace_mem_invtSubmodule (complexSkewEnd ω f) μ ⊤ hu
    have huC : TauCeti.tmulConj V u ∈
        Module.End.maxGenEigenspace (complexSkewEnd ω f) (star μ) := by
      rw [complexSkewEnd_eq_baseChange] at hu ⊢
      exact tmulConj_mem_maxGenEigenspace (skewEnd ω f) hu
    have hFuC : TauCeti.tmulConj V (complexSkewEnd ω f u) ∈
        Module.End.maxGenEigenspace (complexSkewEnd ω f) (star μ) := by
      rw [complexSkewEnd_eq_baseChange] at hFu ⊢
      exact tmulConj_mem_maxGenEigenspace (skewEnd ω f) hFu
    have hu_sum : (2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart V u) = u + TauCeti.tmulConj V u := by
      apply TauCeti.complexification_ext <;> simp [TauCeti.realPart_tmulConj,
        TauCeti.imaginaryPart_tmulConj, two_smul]
    have hFu_sum : (2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] skewEnd ω f (TauCeti.realPart V u)) =
        complexSkewEnd ω f u + TauCeti.tmulConj V (complexSkewEnd ω f u) := by
      rw [← realPart_complexSkewEnd']
      apply TauCeti.complexification_ext <;> simp [TauCeti.realPart_tmulConj,
        TauCeti.imaginaryPart_tmulConj, two_smul]
    have h4 : (4 : ℂ) * ((f (TauCeti.realPart V u) : ℝ) : ℂ) = 0 := by
      have hL : complexSymplectic ω ((2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart V u))
          ((2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] skewEnd ω f (TauCeti.realPart V u))) =
          (4 : ℂ) * ((f (TauCeti.realPart V u) : ℝ) : ℂ) := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, complexSymplectic_tmul,
          apply_skewEnd, assocForm_self]
        ring
      have hR : complexSymplectic ω (u + TauCeti.tmulConj V u)
          (complexSkewEnd ω f u + TauCeti.tmulConj V (complexSkewEnd ω f u)) = 0 := by
        simp only [map_add, LinearMap.add_apply]
        rw [complexSymplectic_eq_zero_of_mem_maxGenEigenspace hu hFu hsum_self,
          complexSymplectic_eq_zero_of_mem_maxGenEigenspace hu hFuC hsum_conj,
          complexSymplectic_eq_zero_of_mem_maxGenEigenspace huC hFu (add_comm μ _ ▸ hsum_conj),
          complexSymplectic_eq_zero_of_mem_maxGenEigenspace huC hFuC hsum_conj_self]
        ring
      rw [← hL, hu_sum, hFu_sum, hR]
    have hf0 : f (TauCeti.realPart V u) = 0 :=
      Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (by norm_num))
    exact mem_ker_skewEnd_of_apply_eq_zero_of_nonneg ω hf hf0
  have hre_ker : TauCeti.realPart V v ∈ LinearMap.ker (skewEnd ω f) := hker_real v hv
  have him_ker : TauCeti.imaginaryPart V v ∈ LinearMap.ker (skewEnd ω f) := by
    have hIv := Submodule.smul_mem _ (-Complex.I) hv
    have hIm : TauCeti.realPart V (-Complex.I • v) = TauCeti.imaginaryPart V v := by
      simp [TauCeti.realPart_smul]
    exact hIm ▸ hker_real (-Complex.I • v) hIv
  have hv_zero : v ∈ Module.End.maxGenEigenspace (complexSkewEnd ω f) 0 := by
    rw [Module.End.maxGenEigenspace, Module.End.mem_genEigenspace_top]
    refine ⟨1, ?_⟩
    rw [pow_one, zero_smul, sub_zero, LinearMap.mem_ker]
    apply TauCeti.complexification_ext
    · rw [realPart_complexSkewEnd', LinearMap.mem_ker.1 hre_ker, map_zero]
    · rw [imaginaryPart_complexSkewEnd', LinearMap.mem_ker.1 him_ker, map_zero]
  have hdisj : Disjoint (Module.End.maxGenEigenspace (complexSkewEnd ω f) μ)
      (Module.End.maxGenEigenspace (complexSkewEnd ω f) 0) :=
    (Module.End.independent_maxGenEigenspace (complexSkewEnd ω f) μ).mono_right
      (le_iSup_of_le (0 : ℂ) (le_iSup (fun (_ : (0 : ℂ) ≠ μ) ↦
        Module.End.maxGenEigenspace (complexSkewEnd ω f) 0) hμ0.symm))
  exact hv0 ((Submodule.disjoint_def.1 hdisj) v hv hv_zero)

/-- Lemma `lem6`: for any `ω`-skew-adjoint operator `T`, `range T = (ker T)^ω`. -/
theorem range_eq_orthogonal_ker_of_skewAdjoint {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) {T : Module.End ℝ V}
    (hT : T ∈ skewAdjointLieSubalgebra ω.toBilinForm) :
    LinearMap.range T = ω.orthogonal (LinearMap.ker T) := by
  have hle : LinearMap.range T ≤ ω.orthogonal (LinearMap.ker T) := by
    rintro _ ⟨v, rfl⟩
    rw [ω.mem_orthogonal_iff]
    intro k hk
    have hskew : ω k (T v) = -ω (T k) v := by
      have h0 := (LinearMap.mem_skewAdjointSubmodule _).1 hT k v
      change (ω.toBilinForm (T k)) v = (ω.toBilinForm k) (-T v) at h0
      rw [map_neg] at h0
      linarith
    rw [hskew, LinearMap.mem_ker.1 hk, omega_zero_left, neg_zero]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h1 := LinearMap.finrank_range_add_finrank_ker T
  have h2 := ω.finrank_add_finrank_orthogonal (LinearMap.ker T)
  omega

/-- Lemma `lem8`: when `f ≥ 0`, every generalized eigenspace of `complexSkewEnd ω f` for `μ ≠ 0`
equals the ordinary eigenspace. -/
theorem maxGenEigenspace_skewEnd_eq_eigenspace {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ω : SymplecticForm V} {f : QuadraticForm ℝ V}
    (hf : ∀ x, 0 ≤ f x) {μ : ℂ} (hμ : μ ≠ 0) :
    Module.End.maxGenEigenspace (complexSkewEnd ω f) μ =
      Module.End.eigenspace (complexSkewEnd ω f) μ := by
  classical
  refine le_antisymm ?_ Module.End.eigenspace_le_maxGenEigenspace
  let F := complexSkewEnd ω f
  let S : Submodule ℂ (ℂ ⊗[ℝ] V) := ⨆ (ν : ℂ) (_ : ν ≠ 0), Module.End.maxGenEigenspace F ν
  have hS_conj : ∀ s ∈ S, TauCeti.tmulConj V s ∈ S := fun s hs ↦ by
    have hle : S ≤ Submodule.comap
        (TauCeti.tmulConj V : ℂ ⊗[ℝ] V →ₛₗ[starRingEnd ℂ] ℂ ⊗[ℝ] V) S := by
      refine iSup₂_le fun ν hν x hx ↦ ?_
      have hx' : TauCeti.tmulConj V x ∈ Module.End.maxGenEigenspace F (star ν) := by
        rw [show F = (skewEnd ω f).baseChange ℂ from complexSkewEnd_eq_baseChange ω f] at hx ⊢
        exact tmulConj_mem_maxGenEigenspace (skewEnd ω f) hx
      exact Submodule.mem_iSup_of_mem (star ν) (Submodule.mem_iSup_of_mem
        (fun h ↦ hν (by simpa using congrArg star h)) hx')
    exact hle hs
  have hS_inv : ∀ s ∈ S, F s ∈ S := fun s hs ↦ by
    have hle : S ≤ S.comap F := iSup₂_le fun ν hν x hx ↦ Submodule.mem_iSup_of_mem ν
      (Submodule.mem_iSup_of_mem hν (Module.End.genEigenspace_mem_invtSubmodule F ν ⊤ hx))
    exact hle hs
  have hdisj : Disjoint (Module.End.maxGenEigenspace F 0) S :=
    Module.End.independent_maxGenEigenspace F 0
  have hsup : Module.End.maxGenEigenspace F 0 ⊔ S = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top F]
    refine iSup_le fun ν ↦ ?_
    by_cases hν0 : ν = 0
    · subst hν0; exact le_sup_left
    · exact le_sup_of_le_right
        (le_iSup_of_le ν (le_iSup (fun (_ : ν ≠ 0) ↦ Module.End.maxGenEigenspace F ν) hν0))
  have horth_S : ∀ x ∈ Module.End.maxGenEigenspace F 0, ∀ y ∈ S, complexSymplectic ω x y = 0 := by
    intro x hx
    have hle : S ≤ LinearMap.ker (complexSymplectic ω x) := iSup₂_le fun ν hν y hy ↦
      complexSymplectic_eq_zero_of_mem_maxGenEigenspace hx hy (by simp [hν])
    exact fun y hy ↦ hle hy
  let U : Submodule ℝ V :=
    { carrier := {x : V | (1 : ℂ) ⊗ₜ[ℝ] x ∈ S}
      zero_mem' := by simp [S.zero_mem]
      add_mem' := fun {a b} ha hb ↦ by
        rw [Set.mem_ofPred_eq, TensorProduct.tmul_add]; exact S.add_mem ha hb
      smul_mem' := fun c {a} ha ↦ by
        rw [Set.mem_ofPred_eq, ← TensorProduct.smul_tmul, Complex.real_smul]
        exact S.smul_mem (c : ℂ) ha }
  have hre_U : ∀ s ∈ S, TauCeti.realPart V s ∈ U := fun s hs ↦ by
    have h2 : (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart V s = (2⁻¹ : ℂ) • (s + TauCeti.tmulConj V s) := by
      apply TauCeti.complexification_ext <;> simp [TauCeti.realPart_tmulConj,
        TauCeti.imaginaryPart_tmulConj]
      module
    change (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart V s ∈ S
    rw [h2]; exact S.smul_mem _ (S.add_mem hs (hS_conj s hs))
  have him_U : ∀ s ∈ S, TauCeti.imaginaryPart V s ∈ U := fun s hs ↦ by
    have him : TauCeti.imaginaryPart V s = TauCeti.realPart V (-Complex.I • s) := by
      simp [TauCeti.realPart_smul]
    rw [him]; exact hre_U (-Complex.I • s) (S.smul_mem _ hs)
  have hU_inv : ∀ x ∈ U, skewEnd ω f x ∈ U := fun x hx ↦ by
    change (1 : ℂ) ⊗ₜ[ℝ] skewEnd ω f x ∈ S
    rw [← complexSkewEnd_tmul ω f 1 x]; exact hS_inv _ hx
  have hU_symp : ω.IsSymplectic U := by
    rw [isSymplectic_iff_forall_ne_zero_exists]
    intro u hu hu0
    by_contra hnone; push Not at hnone
    have h1u : (1 : ℂ) ⊗ₜ[ℝ] u = 0 := (complexSymplectic_nondegenerate ω).1 _ fun z ↦ by
      have hz : z ∈ Module.End.maxGenEigenspace F 0 ⊔ S := hsup.symm ▸ Submodule.mem_top
      obtain ⟨z₀, hz₀, z₁, hz₁, rfl⟩ := Submodule.mem_sup.1 hz
      have h0 : complexSymplectic ω ((1 : ℂ) ⊗ₜ[ℝ] u) z₀ = 0 := by
        rw [← neg_eq_zero, ← complexSymplectic_skew]; exact horth_S z₀ hz₀ _ hu
      have h1 : complexSymplectic ω ((1 : ℂ) ⊗ₜ[ℝ] u) z₁ = 0 := by
        rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart V z₁, map_add]
        simp only [complexSymplectic_tmul, hnone _ (hre_U z₁ hz₁), hnone _ (him_U z₁ hz₁),
          Complex.ofReal_zero, mul_zero, add_zero]
      rw [map_add, h0, h1, add_zero]
    exact hu0 (by simpa using congrArg (TauCeti.realPart V) h1u)
  have hndU : (ω.toBilinForm.restrict U).Nondegenerate := hU_symp.nondegenerate_restrict
  have hfU : (f.restrict U).PosDef := fun u hu ↦ by
    by_contra hle; push Not at hle
    have h0 : f (u : V) = 0 := le_antisymm hle (hf u)
    have hker : (u : V) ∈ LinearMap.ker (skewEnd ω f) :=
      mem_ker_skewEnd_of_apply_eq_zero_of_nonneg ω hf h0
    have h1u_0 : (1 : ℂ) ⊗ₜ[ℝ] (u : V) ∈ Module.End.maxGenEigenspace F 0 := by
      rw [Module.End.maxGenEigenspace, Module.End.mem_genEigenspace_top]
      refine ⟨1, ?_⟩
      rw [pow_one, zero_smul, sub_zero, LinearMap.mem_ker]
      change F ((1 : ℂ) ⊗ₜ[ℝ] (u : V)) = 0
      rw [complexSkewEnd_tmul, LinearMap.mem_ker.1 hker, TensorProduct.tmul_zero]
    exact hu (Subtype.ext (by
      simpa using congrArg (TauCeti.realPart V) ((Submodule.disjoint_def.1 hdisj) _ h1u_0 u.2)))
  obtain ⟨m, bU, ν, _, _, hFU, _⟩ := williamson_posDef (ω.restrict U hndU) hfU
  have hU_eig : ∀ u ∈ U, (1 : ℂ) ⊗ₜ[ℝ] u ∈ ⨆ σ : ℂ, Module.End.eigenspace F σ := fun u hu ↦ by
    let uU : U := ⟨u, hu⟩
    have hu_sum : (1 : ℂ) ⊗ₜ[ℝ] u =
        ∑ p : Fin m × Fin 2, (bU.repr uU p : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (bU p : V)) := by
      have h' := congrArg (fun x : V ↦ (1 : ℂ) ⊗ₜ[ℝ] x)
        (congrArg Subtype.val (bU.sum_repr uU).symm)
      simp only [uU, Submodule.coe_sum, SetLike.val_smul, TensorProduct.tmul_sum] at h'
      exact h'.trans (Finset.sum_congr rfl fun p _ ↦ by
        rw [← TensorProduct.smul_tmul, Complex.real_smul, ← smul_eq_mul,
          ← TensorProduct.smul_tmul'])
    rw [hu_sum]
    refine Submodule.sum_mem _ fun ⟨j, a⟩ _ ↦ Submodule.smul_mem _ _ ?_
    let uminus : ℂ ⊗[ℝ] V := 1 ⊗ₜ[ℝ] (bU (j, 0) : V) - Complex.I ⊗ₜ[ℝ] (bU (j, 1) : V)
    let uplus : ℂ ⊗[ℝ] V := 1 ⊗ₜ[ℝ] (bU (j, 0) : V) + Complex.I ⊗ₜ[ℝ] (bU (j, 1) : V)
    have hF0 : skewEnd ω f (bU (j, 0) : V) = ν j • (bU (j, 1) : V) := by
      have h0 := congrArg Subtype.val (hFU j).1
      rwa [skewEnd_restrict_apply ω f hndU hU_inv] at h0
    have hF1 : skewEnd ω f (bU (j, 1) : V) = -(ν j) • (bU (j, 0) : V) := by
      have h1 := congrArg Subtype.val (hFU j).2
      rwa [skewEnd_restrict_apply ω f hndU hU_inv] at h1
    have hm_in : uminus ∈ ⨆ σ : ℂ, Module.End.eigenspace F σ :=
      Submodule.mem_iSup_of_mem (Complex.I * (ν j : ℂ)) (by
        rw [Module.End.mem_eigenspace_iff]
        apply TauCeti.complexification_ext
        · simp [F, uminus, hF0, hF1, TauCeti.realPart_smul]
        · simp [F, uminus, hF0, hF1, TauCeti.imaginaryPart_smul])
    have hp_in : uplus ∈ ⨆ σ : ℂ, Module.End.eigenspace F σ :=
      Submodule.mem_iSup_of_mem (-(Complex.I * (ν j : ℂ))) (by
        rw [Module.End.mem_eigenspace_iff]
        apply TauCeti.complexification_ext
        · simp [F, uplus, hF0, hF1, TauCeti.realPart_smul]
        · simp [F, uplus, hF0, hF1, TauCeti.imaginaryPart_smul])
    fin_cases a
    · have hb0 : (1 : ℂ) ⊗ₜ[ℝ] (bU (j, 0) : V) = (2⁻¹ : ℂ) • (uplus + uminus) := by
        apply TauCeti.complexification_ext <;> simp [uplus, uminus]; module
      exact hb0 ▸ Submodule.smul_mem _ _ (Submodule.add_mem _ hp_in hm_in)
    · have hb1 : (1 : ℂ) ⊗ₜ[ℝ] (bU (j, 1) : V) = (2 * Complex.I)⁻¹ • (uplus - uminus) := by
        have hdiff : uplus - uminus = (2 * Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ] (bU (j, 1) : V)) := by
          apply TauCeti.complexification_ext
          · simp [uplus, uminus]
          · simp [uplus, uminus, two_smul]
        rw [hdiff, smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero),
          one_smul]
      exact hb1 ▸ Submodule.smul_mem _ _ (Submodule.sub_mem _ hp_in hm_in)
  intro v hv
  have hvS : v ∈ S := Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hv)
  have hv_eig : v ∈ ⨆ σ : ℂ, Module.End.eigenspace F σ := by
    rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart V v]
    have hI : Complex.I ⊗ₜ[ℝ] TauCeti.imaginaryPart V v =
        Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] TauCeti.imaginaryPart V v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hI]
    exact Submodule.add_mem _ (hU_eig _ (hre_U v hvS))
      (Submodule.smul_mem _ _ (hU_eig _ (him_U v hvS)))
  obtain ⟨g, hg, hgv⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hv_eig
  have hsub : v - g μ = ∑ σ ∈ g.support.erase μ, g σ := by
    rw [← hgv, Finsupp.sum]
    by_cases hmem : μ ∈ g.support
    · rw [← Finset.add_sum_erase g.support g hmem]; module
    · rw [Finset.erase_eq_of_notMem hmem, Finsupp.notMem_support_iff.1 hmem, sub_zero]
  have hlhs : v - g μ ∈ Module.End.maxGenEigenspace F μ :=
    Submodule.sub_mem _ hv (Module.End.eigenspace_le_maxGenEigenspace (hg μ))
  have hrhs : v - g μ ∈ ⨆ (σ : ℂ) (_ : σ ≠ μ), Module.End.maxGenEigenspace F σ := by
    rw [hsub]
    refine Submodule.sum_mem _ fun σ hσ ↦ Submodule.mem_iSup_of_mem σ
      (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hσ)
        (Module.End.eigenspace_le_maxGenEigenspace (hg σ)))
  have heq0 : v - g μ = 0 :=
    (Submodule.disjoint_def.1 (Module.End.independent_maxGenEigenspace F μ)) _ hlhs hrhs
  rw [sub_eq_zero.1 heq0]
  exact hg μ

end Lemmas

/-! ### 2. Positive-Semidefinite Hörmander Theorem (`horm1`) and Corollary `semi` -/

section PosSemidefHormander

private lemma split_joinDarbouxBasis_pair {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (f : QuadraticForm ℝ V)
    {x₁ y₁ : V} (hx₁y₁ : ω x₁ y₁ = 1)
    (hW_inv : ∀ z ∈ Submodule.span ℝ ({x₁, y₁} : Set V),
      skewEnd ω f z ∈ Submodule.span ℝ ({x₁, y₁} : Set V))
    {n' : ℕ}
    (bO : Basis (Fin n' × Fin 2) ℝ (ω.orthogonal (Submodule.span ℝ ({x₁, y₁} : Set V))))
    (v₀ : V) :
    let W := Submodule.span ℝ ({x₁, y₁} : Set V)
    let hW := isSymplectic_span_pair ω (by simp [hx₁y₁])
    let b := joinDarbouxBasis ω hW (darbouxBasisSpanPair ω hx₁y₁) bO
    let w' : V := b.repr v₀ (Fin.castAdd n' 0, 0) • x₁ +
      b.repr v₀ (Fin.castAdd n' 0, 1) • y₁
    let zO : ω.orthogonal W := ∑ j : Fin n',
      (b.repr v₀ (Fin.natAdd 1 j, 0) • bO (j, 0) +
        b.repr v₀ (Fin.natAdd 1 j, 1) • bO (j, 1))
    f v₀ = f w' + f (zO : V) ∧
      (∀ j a, bO.repr zO (j, a) = b.repr v₀ (Fin.natAdd 1 j, a)) := by
  intro W hW b w' zO
  have hw_mem : w' ∈ W := Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hv_eq : v₀ = w' + (zO : V) := by
    conv_lhs => rw [(b.sum_repr v₀).symm]
    rw [Fintype.sum_prod_type, Fin.sum_univ_add, Fin.sum_univ_one]
    simp only [Fin.sum_univ_two, Fin.isValue, b, joinDarbouxBasis_castAdd,
      joinDarbouxBasis_natAdd, zO, Submodule.coe_sum, Submodule.coe_add, SetLike.val_smul]
    rw [darbouxBasisSpanPair_zero, darbouxBasisSpanPair_one]
  refine ⟨?_, fun j a ↦ ?_⟩
  · rw [hv_eq, apply_add_of_mem_orthogonal ω f hW_inv hw_mem zO.2]
  · rw [← Basis.equivFun_apply, map_sum, Finset.sum_apply]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Basis.equivFun_apply, Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_single j]
    · fin_cases a <;> simp
    · intro k' _ hk'; fin_cases a <;> simp [hk']
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj

private lemma matrix_ker_skewEnd_eq (n : ℕ) {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.IsSymm) :
    LinearMap.ker (skewEnd (matrixSymplecticForm n) M.toBilin'.toQuadraticMap) =
      LinearMap.ker M.mulVecLin := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_ker, skewEnd_toMatrix_eq n hM]
  simp only [Matrix.mulVecLin_apply, Matrix.neg_mulVec, neg_eq_zero]
  constructor
  · intro h
    have h1 := congrArg (fun u ↦ -(Matrix.symplecticJ n *ᵥ u)) h
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.symplecticJ_mul_symplecticJ,
      Matrix.neg_mul, Matrix.one_mul, Matrix.neg_mulVec, neg_neg, Matrix.mulVec_zero,
      neg_zero] at h1
    exact h1
  · intro h
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private lemma matrix_darboux_quad_eval {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {b : Basis (Fin n × Fin 2) ℝ (Fin n ⊕ Fin n → ℝ)}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hS_eq : ∀ q p : Fin n → ℝ,
      S *ᵥ Sum.elim q p = (∑ j, q j • b (j, 0)) + ∑ j, p j • b (j, 1))
    (x : Fin n ⊕ Fin n → ℝ) :
    x ⬝ᵥ ((Sᵀ * M * S) *ᵥ x) = M.toBilin'.toQuadraticMap (S *ᵥ x) ∧
      ∀ (j : Fin n) (a : Fin 2),
        b.repr (S *ᵥ x) (j, a) = if a = 0 then x (Sum.inl j) else x (Sum.inr j) := by
  let q : Fin n → ℝ := fun i ↦ x (Sum.inl i)
  let p : Fin n → ℝ := fun i ↦ x (Sum.inr i)
  have hx_eq : x = Sum.elim q p := by ext (i | i) <;> rfl
  refine ⟨?_, fun j a ↦ ?_⟩
  · calc x ⬝ᵥ ((Sᵀ * M * S) *ᵥ x)
        = x ⬝ᵥ (Sᵀ *ᵥ (M *ᵥ (S *ᵥ x))) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (S *ᵥ x) ⬝ᵥ (M *ᵥ (S *ᵥ x)) := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = M.toBilin'.toQuadraticMap (S *ᵥ x) := by
          simp [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply']
  · have hSx : S *ᵥ x = ∑ p' : Fin n × Fin 2, (if p'.2 = 0 then q p'.1 else p p'.1) • b p' := by
      rw [hx_eq, hS_eq, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, Finset.sum_add_distrib]
    rw [← Basis.equivFun_apply, hSx, map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Basis.equivFun_apply, Basis.repr_self,
      Finsupp.single_apply]
    rw [Finset.sum_eq_single (j, a)]
    · simp [q, p]
    · rintro ⟨k', a'⟩ _ hka; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hka), mul_zero]
    · exact fun hj ↦ absurd (Finset.mem_univ (j, a)) hj

private lemma sum_if_lt_sq {n k : ℕ} (hk : k ≤ n) (μ : Fin k → ℝ) (v : Fin n → ℝ) :
    (∑ i : Fin n, (if h : (i : ℕ) < k then μ ⟨i, h⟩ else 0) * v i ^ 2) =
      ∑ j : Fin k, μ j * v ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Fin.sum_univ_add]
  have hz : ∑ i : Fin m, (if h : (Fin.natAdd k i : ℕ) < k then μ ⟨_, h⟩ else 0) *
      v (Fin.natAdd k i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by
    have hge : ¬ (Fin.natAdd k i : ℕ) < k := by simp
    rw [dite_eq_right_of_eq_false (eq_false hge), zero_mul]
  have hk_sum : ∑ j : Fin k, (if h : (Fin.castAdd m j : ℕ) < k then μ ⟨_, h⟩ else 0) *
      v (Fin.castAdd m j) ^ 2 =
      ∑ j : Fin k, μ j * v ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hlt : (Fin.castAdd m j : ℕ) < k := by simp
      rw [dite_eq_left_of_eq_true (eq_true hlt)]; rfl
  rw [hk_sum, hz, add_zero]

private lemma sum_if_lt_add_sq {n k l : ℕ} (hkl : k + l ≤ n) (μ : Fin k → ℝ) (v : Fin n → ℝ) :
    (∑ i : Fin n, (if h1 : (i : ℕ) < k then μ ⟨i, h1⟩
        else if (i : ℕ) < k + l then 1 else 0) * v i ^ 2) =
      (∑ j : Fin k, μ j * v ⟨j, by omega⟩ ^ 2) + ∑ j : Fin l, v ⟨k + j, by omega⟩ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have hz : ∑ i : Fin m, (if h1 : (Fin.natAdd (k + l) i : ℕ) < k then μ ⟨_, h1⟩
        else if (Fin.natAdd (k + l) i : ℕ) < k + l then 1 else 0) *
      v (Fin.natAdd (k + l) i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by
    have hge1 : ¬ (Fin.natAdd (k + l) i : ℕ) < k := by simp; omega
    have hge2 : ¬ (Fin.natAdd (k + l) i : ℕ) < k + l := by simp
    rw [dite_eq_right_of_eq_false (eq_false hge1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hge2), zero_mul]
  have hl : ∑ j : Fin l,
      (if h1 : (Fin.castAdd m (Fin.natAdd k j) : ℕ) < k then μ ⟨_, h1⟩
        else if (Fin.castAdd m (Fin.natAdd k j) : ℕ) < k + l then 1 else 0) *
      v (Fin.castAdd m (Fin.natAdd k j)) ^ 2 =
      ∑ j : Fin l, v ⟨k + j, by omega⟩ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
    have hge : ¬ (Fin.castAdd m (Fin.natAdd k j) : ℕ) < k := by simp
    have hlt : (Fin.castAdd m (Fin.natAdd k j) : ℕ) < k + l := by simp
    rw [dite_eq_right_of_eq_false (eq_false hge),
      ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), one_mul]; rfl
  have hk_sum : ∑ j : Fin k,
      (if h1 : (Fin.castAdd m (Fin.castAdd l j) : ℕ) < k then μ ⟨_, h1⟩
        else if (Fin.castAdd m (Fin.castAdd l j) : ℕ) < k + l then 1 else 0) *
      v (Fin.castAdd m (Fin.castAdd l j)) ^ 2 =
      ∑ j : Fin k, μ j * v ⟨j, by omega⟩ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
    have hlt : (Fin.castAdd m (Fin.castAdd l j) : ℕ) < k := by simp
    rw [dite_eq_left_of_eq_true (eq_true hlt)]; rfl
  rw [hk_sum, hl, hz, add_zero]

/-- Counterexample showing that Theorem `horm1`'s literal claim `1 ≤ k` fails for `f = 0` on
`ℝ^2`. -/
theorem horm1_k_ge_one_counterexample :
    let ω := matrixSymplecticForm 1
    let f : QuadraticForm ℝ (Fin 1 ⊕ Fin 1 → ℝ) := 0
    ¬ ∃ (k l : ℕ) (_ : 1 ≤ k) (_ : k + l ≤ 1)
        (b : Basis (Fin 1 × Fin 2) ℝ (Fin 1 ⊕ Fin 1 → ℝ)) (μ : Fin k → ℝ),
        ω.IsDarbouxBasis b ∧ (∀ j, 0 < μ j) ∧
          ∀ v, f v = (∑ j : Fin k, μ j * (b.repr v (⟨j, by omega⟩, 0) ^ 2 +
            b.repr v (⟨j, by omega⟩, 1) ^ 2)) +
            ∑ j : Fin l, b.repr v (⟨k + j, by omega⟩, 0) ^ 2 := by
  intro ω f ⟨k, l, hk1, hkln, b, μ, _, hμpos, hf_eq⟩
  have h0 := hf_eq (b (0, 0))
  have hk_eq : k = 1 := by omega
  subst hk_eq
  have hl_eq : l = 0 := by omega
  subst hl_eq
  have hμ0 : (0 : ℝ) = μ 0 := by
    simpa [f, zero_apply, Fin.sum_univ_one, Fin.val_zero, Basis.repr_self,
      Finsupp.single_apply, Prod.mk.injEq, Fin.ext_iff] using h0
  linarith [hμpos 0]

private lemma hormander_posSemidef_nilpotent_aux : ∀ (d : ℕ) {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (ω : SymplecticForm V) {f : QuadraticForm ℝ V},
    Module.finrank ℝ V = d → (∀ v, 0 ≤ f v) →
    (∀ μ : ℂ, μ ≠ 0 → ¬ Module.End.HasEigenvalue (complexSkewEnd ω f) μ) →
    ∃ (n l : ℕ) (hln : l ≤ n) (b : Basis (Fin n × Fin 2) ℝ V),
      ω.IsDarbouxBasis b ∧
      ∀ v, f v = ∑ j : Fin l, b.repr v (⟨j, Nat.lt_of_lt_of_le j.2 hln⟩, 0) ^ 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ ω f hd hf hnil
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · have : Subsingleton V := (Module.finrank_zero_iff).1 hd
      refine ⟨0, 0, le_rfl, Basis.empty V,
        ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩, fun v ↦ by
        simp [Subsingleton.elim v 0]⟩
    · have hnil_orth : ∀ {W : Submodule ℝ V} (hnd : (ω.toBilinForm.restrict W).Nondegenerate)
          (hW_inv : ∀ z ∈ W, skewEnd ω f z ∈ W) (μ : ℂ),
          μ ≠ 0 → ¬ Module.End.HasEigenvalue (complexSkewEnd (ω.restrict W hnd) (f.restrict W))
            μ := by
        intro W hnd hW_inv μ hμ0 heig
        obtain ⟨u, hu_mem, hu0⟩ := heig.exists_hasEigenvector
        let ι : ℂ ⊗[ℝ] W →ₗ[ℂ] ℂ ⊗[ℝ] V := W.subtype.baseChange ℂ
        have hι_inj : Function.Injective ι := fun a b hab ↦ by
          apply TauCeti.complexification_ext
          · have h := congrArg (TauCeti.realPart V) hab
            rw [TauCeti.realPart_baseChange, TauCeti.realPart_baseChange] at h
            exact Subtype.ext h
          · have h := congrArg (TauCeti.imaginaryPart V) hab
            rw [TauCeti.imaginaryPart_baseChange, TauCeti.imaginaryPart_baseChange] at h
            exact Subtype.ext h
        have hι_comm : ι (complexSkewEnd (ω.restrict W hnd) (f.restrict W) u) =
            complexSkewEnd ω f (ι u) := by
          apply TauCeti.complexification_ext
          · simp only [ι, TauCeti.realPart_baseChange, realPart_complexSkewEnd']
            exact skewEnd_restrict_apply ω f hnd hW_inv _
          · simp only [ι, TauCeti.imaginaryPart_baseChange, imaginaryPart_complexSkewEnd']
            exact skewEnd_restrict_apply ω f hnd hW_inv _
        have hmem : ι u ∈ Module.End.eigenspace (complexSkewEnd ω f) μ := by
          rw [Module.End.mem_eigenspace_iff] at hu_mem ⊢; rw [← hι_comm, hu_mem, map_smul]
        exact hnil μ hμ0 (Module.End.hasEigenvalue_of_hasEigenvector ⟨hmem, fun h ↦
          hu0 (hι_inj (h.trans (map_zero ι).symm))⟩)
      by_cases hB2 : ∃ u ∈ LinearMap.ker (skewEnd ω f),
          ∃ v ∈ LinearMap.ker (skewEnd ω f), ω u v ≠ 0
      · obtain ⟨u, hu, v, hv, huv⟩ := hB2
        let x₁ : V := u
        let y₁ : V := (ω u v)⁻¹ • v
        have hx₁y₁ : ω x₁ y₁ = 1 := by
          change ω.toBilinForm u ((ω u v)⁻¹ • v) = 1
          rw [map_smul, smul_eq_mul, inv_mul_cancel₀ huv]
        have hx₁_ker : skewEnd ω f x₁ = 0 := LinearMap.mem_ker.1 hu
        have hy₁_ker : skewEnd ω f y₁ = 0 := by
          change skewEnd ω f ((ω u v)⁻¹ • v) = 0
          rw [map_smul, LinearMap.mem_ker.1 hv, smul_zero]
        let W : Submodule ℝ V := Submodule.span ℝ ({x₁, y₁} : Set V)
        have hW : ω.IsSymplectic W := isSymplectic_span_pair ω (by simp [hx₁y₁])
        have hW_inv : ∀ z ∈ W, skewEnd ω f z ∈ W := fun z hz ↦ by
          obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hz
          rw [map_add, LinearMap.map_smul _ a x₁, LinearMap.map_smul _ b y₁, hx₁_ker, hy₁_ker,
            smul_zero, smul_zero, add_zero]
          exact W.zero_mem
        have hO_inv : ∀ z ∈ ω.orthogonal W, skewEnd ω f z ∈ ω.orthogonal W :=
          mapsTo_orthogonal_of_skewAdjoint ω (skewEnd_mem_skewAdjoint ω f) hW_inv
        have hOdim : Module.finrank ℝ (ω.orthogonal W) = d - 2 := by
          have hWdim : Module.finrank ℝ W = 2 := by
            rw [Module.finrank_eq_card_basis (darbouxBasisSpanPair ω hx₁y₁),
              Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          have := ω.finrank_add_finrank_orthogonal W; omega
        have hndO : (ω.toBilinForm.restrict (ω.orthogonal W)).Nondegenerate :=
          ω.nondegenerate_restrict_orthogonal_of_isCompl hW.isCompl
        obtain ⟨n', l', hl'n', bO, hbO, hfO⟩ := ih (d - 2) (by omega)
          (ω.restrict (ω.orthogonal W) hndO) hOdim (fun z ↦ hf (z : V))
          (hnil_orth hndO hO_inv)
        let b₀ := joinDarbouxBasis ω hW (darbouxBasisSpanPair ω hx₁y₁) bO
        let σ : Fin (n' + 1) ≃ Fin (1 + n') :=
          { toFun := Fin.lastCases (Fin.castAdd n' 0) (fun i ↦ Fin.natAdd 1 i)
            invFun := Fin.addCases (fun _ ↦ Fin.last n') Fin.castSucc
            left_inv := Fin.lastCases (by simp) (fun i ↦ by simp)
            right_inv := Fin.addCases (fun i ↦ by obtain rfl := Fin.eq_zero i; simp)
              (fun i ↦ by simp) }
        let b := b₀.reindex (σ.symm.prodCongr (Equiv.refl (Fin 2)))
        refine ⟨n' + 1, l', by omega, b,
          isDarbouxBasis_reindex_perm
            (isDarbouxBasis_joinDarbouxBasis ω hW (isDarbouxBasis_darbouxBasisSpanPair ω hx₁y₁) hbO)
            σ.symm,
          fun v₀ ↦ ?_⟩
        obtain ⟨hsplit, hz_repr⟩ := split_joinDarbouxBasis_pair ω f hx₁y₁ hW_inv bO v₀
        have hfw : f (b₀.repr v₀ (Fin.castAdd n' 0, 0) • x₁ +
            b₀.repr v₀ (Fin.castAdd n' 0, 1) • y₁) = 0 := by
          have hFw : skewEnd ω f (b₀.repr v₀ (Fin.castAdd n' 0, 0) • x₁ +
              b₀.repr v₀ (Fin.castAdd n' 0, 1) • y₁) = 0 := by
            simp only [map_add, LinearMap.map_smul _ _ x₁, LinearMap.map_smul _ _ y₁,
              hx₁_ker, hy₁_ker, smul_zero, add_zero]
          rw [← assocForm_self f, ← apply_skewEnd ω f, hFw, omega_zero_right]
        let zO : ω.orthogonal W := ∑ j : Fin n',
          (b₀.repr v₀ (Fin.natAdd 1 j, 0) • bO (j, 0) +
            b₀.repr v₀ (Fin.natAdd 1 j, 1) • bO (j, 1))
        rw [hsplit, hfw, zero_add]
        have h1 : f (zO : V) =
            ∑ j : Fin l', bO.repr zO (⟨j, Nat.lt_of_lt_of_le j.2 hl'n'⟩, 0) ^ 2 := by
          simpa [QuadraticMap.restrict_apply] using hfO zO
        rw [h1]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hz_repr]
        have hidx : (⟨(j : ℕ), Nat.lt_of_lt_of_le j.2 (by omega)⟩ : Fin (n' + 1)) =
            Fin.castSucc ⟨j, Nat.lt_of_lt_of_le j.2 hl'n'⟩ := rfl
        rw [hidx]
        dsimp only [b]
        rw [Basis.repr_reindex_apply]
        have hσj_fst : σ (Fin.castSucc ⟨j, Nat.lt_of_lt_of_le j.2 hl'n'⟩) =
            Fin.natAdd 1 ⟨j, Nat.lt_of_lt_of_le j.2 hl'n'⟩ :=
          Fin.lastCases_castSucc (motive := fun _ ↦ Fin (1 + n')) _
        exact congrArg (fun x ↦ b₀.repr v₀ (x, (0 : Fin 2)) ^ 2) hσj_fst.symm
      · by_cases hB1 : ∃ y ∈ LinearMap.ker (skewEnd ω f ^ 2), f y ≠ 0
        · obtain ⟨y, hy2, hfy0⟩ := hB1
          have hfy_pos : 0 < f y := lt_of_le_of_ne (hf y) (Ne.symm hfy0)
          let c : ℝ := Real.sqrt (f y)⁻¹
          have hcsq : c * c * f y = 1 := by
            rw [Real.mul_self_sqrt (inv_nonneg.2 hfy_pos.le)]
            exact inv_mul_cancel₀ hfy_pos.ne'
          let x₁ : V := c • y
          let y₁ : V := c • skewEnd ω f y
          have hx₁y₁ : ω x₁ y₁ = 1 := by
            change ω.toBilinForm (c • y) (c • skewEnd ω f y) = 1
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
            change c * (c * ω y (skewEnd ω f y)) = 1
            rw [apply_skewEnd, assocForm_self, ← mul_assoc, hcsq]
          have hx₁F : skewEnd ω f x₁ = y₁ := by
            change skewEnd ω f (c • y) = c • skewEnd ω f y; rw [map_smul]
          have hy₁F : skewEnd ω f y₁ = 0 := by
            change skewEnd ω f (c • skewEnd ω f y) = 0
            rw [map_smul, ← mul_apply_eq_comp, ← sq, LinearMap.mem_ker.1 hy2, smul_zero]
          let W : Submodule ℝ V := Submodule.span ℝ ({x₁, y₁} : Set V)
          have hW : ω.IsSymplectic W := isSymplectic_span_pair ω (by simp [hx₁y₁])
          have hW_inv : ∀ z ∈ W, skewEnd ω f z ∈ W := fun z hz ↦ by
            obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hz
            rw [map_add, LinearMap.map_smul _ a x₁, LinearMap.map_smul _ b y₁, hx₁F, hy₁F,
              smul_zero, add_zero]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
          have hO_inv : ∀ z ∈ ω.orthogonal W, skewEnd ω f z ∈ ω.orthogonal W :=
            mapsTo_orthogonal_of_skewAdjoint ω (skewEnd_mem_skewAdjoint ω f) hW_inv
          have hOdim : Module.finrank ℝ (ω.orthogonal W) = d - 2 := by
            have hWdim : Module.finrank ℝ W = 2 := by
              rw [Module.finrank_eq_card_basis (darbouxBasisSpanPair ω hx₁y₁),
                Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
            have := ω.finrank_add_finrank_orthogonal W; omega
          have hndO : (ω.toBilinForm.restrict (ω.orthogonal W)).Nondegenerate :=
            ω.nondegenerate_restrict_orthogonal_of_isCompl hW.isCompl
          obtain ⟨n', l', hl'n', bO, hbO, hfO⟩ := ih (d - 2) (by omega)
            (ω.restrict (ω.orthogonal W) hndO) hOdim (fun z ↦ hf (z : V))
            (hnil_orth hndO hO_inv)
          let b := joinDarbouxBasis ω hW (darbouxBasisSpanPair ω hx₁y₁) bO
          refine ⟨1 + n', 1 + l', by omega, b,
            isDarbouxBasis_joinDarbouxBasis ω hW (isDarbouxBasis_darbouxBasisSpanPair ω hx₁y₁) hbO,
            fun v₀ ↦ ?_⟩
          obtain ⟨hsplit, hz_repr⟩ := split_joinDarbouxBasis_pair ω f hx₁y₁ hW_inv bO v₀
          have hfw : f (b.repr v₀ (Fin.castAdd n' 0, 0) • x₁ +
              b.repr v₀ (Fin.castAdd n' 0, 1) • y₁) =
              b.repr v₀ (Fin.castAdd n' 0, 0) ^ 2 := by
            have hFw : skewEnd ω f (b.repr v₀ (Fin.castAdd n' 0, 0) • x₁ +
                b.repr v₀ (Fin.castAdd n' 0, 1) • y₁) =
                b.repr v₀ (Fin.castAdd n' 0, 0) • y₁ := by
              simp only [map_add, LinearMap.map_smul _ _ x₁, LinearMap.map_smul _ _ y₁,
                hx₁F, hy₁F, smul_zero, add_zero]
            have hxy' : ω.toBilinForm x₁ y₁ = 1 := hx₁y₁
            have hyy' : ω.toBilinForm y₁ y₁ = 0 := ω.self_eq_zero y₁
            rw [← assocForm_self f, ← apply_skewEnd ω f, hFw]
            change ω.toBilinForm (b.repr v₀ (Fin.castAdd n' 0, 0) • x₁ +
                b.repr v₀ (Fin.castAdd n' 0, 1) • y₁) (b.repr v₀ (Fin.castAdd n' 0, 0) • y₁) = _
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              hyy', hxy']
            ring
          let zO : ω.orthogonal W := ∑ j : Fin n',
            (b.repr v₀ (Fin.natAdd 1 j, 0) • bO (j, 0) +
              b.repr v₀ (Fin.natAdd 1 j, 1) • bO (j, 1))
          have hfz : f (zO : V) = ∑ j : Fin l',
              b.repr v₀ (Fin.natAdd 1 ⟨j, Nat.lt_of_lt_of_le j.2 hl'n'⟩, 0) ^ 2 := by
            have h1 : f (zO : V) =
                ∑ j : Fin l', bO.repr zO (⟨j, Nat.lt_of_lt_of_le j.2 hl'n'⟩, 0) ^ 2 := by
              simpa [QuadraticMap.restrict_apply] using hfO zO
            rw [h1]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [hz_repr]
          rw [hsplit, hfw, hfz]
          symm
          rw [Fin.sum_univ_add, Fin.sum_univ_one]
          rfl
        · push Not at hB2 hB1
          have hker_le : LinearMap.ker (skewEnd ω f) ≤ ω.orthogonal (LinearMap.ker (skewEnd ω f)) :=
            fun u hu ↦ (ω.mem_orthogonal_iff').2 fun v hv ↦ hB2 u hu v hv
          have hker_bot : LinearMap.ker (skewEnd ω f) = ⊥ := by
            rw [Submodule.eq_bot_iff]
            intro z hz
            have hrange := range_eq_orthogonal_ker_of_skewAdjoint ω (skewEnd_mem_skewAdjoint ω f)
            obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 (hrange ▸ hker_le hz)
            have hy2 : y ∈ LinearMap.ker (skewEnd ω f ^ 2) := by
              rw [LinearMap.mem_ker, sq, mul_apply_eq_comp]
              exact LinearMap.mem_ker.1 hz
            exact LinearMap.mem_ker.1 (mem_ker_skewEnd_of_apply_eq_zero_of_nonneg ω hf (hB1 y hy2))
          have : Nontrivial V := Module.finrank_pos_iff.1 (hd ▸ hdpos)
          have : Nontrivial (ℂ ⊗[ℝ] V) := by
            obtain ⟨x, hx⟩ := exists_ne (0 : V)
            exact ⟨⟨1 ⊗ₜ[ℝ] x, 0, fun h ↦ hx (by simpa using congrArg (TauCeti.realPart V) h)⟩⟩
          obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (complexSkewEnd ω f)
          have hμ0 : μ = 0 := by by_contra hne; exact hnil μ hne hμ
          subst hμ0
          obtain ⟨v, hvmem, hv0⟩ := hμ.exists_hasEigenvector
          rw [Module.End.mem_eigenspace_iff, zero_smul] at hvmem
          have hre0 : TauCeti.realPart V v = 0 := (Submodule.mem_bot ℝ).1
            (hker_bot ▸ LinearMap.mem_ker.2 (by rw [← realPart_complexSkewEnd', hvmem, map_zero]))
          have him0 : TauCeti.imaginaryPart V v = 0 := (Submodule.mem_bot ℝ).1
            (hker_bot ▸ LinearMap.mem_ker.2
              (by rw [← imaginaryPart_complexSkewEnd', hvmem, map_zero]))
          exact False.elim (hv0 (TauCeti.complexification_ext
            (hre0.trans (map_zero _).symm) (him0.trans (map_zero _).symm)))

private lemma hormander_posSemidef_aux : ∀ (d : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) {f : QuadraticForm ℝ V},
    Module.finrank ℝ V = d → (∀ v, 0 ≤ f v) →
    ∃ (n k l : ℕ) (hkln : k + l ≤ n) (b : Basis (Fin n × Fin 2) ℝ V) (μ : Fin k → ℝ),
      ω.IsDarbouxBasis b ∧ (∀ j, 0 < μ j) ∧
      ∀ v, f v =
        (∑ j : Fin k, μ j * (b.repr v (⟨j, by omega⟩, 0) ^ 2 +
          b.repr v (⟨j, by omega⟩, 1) ^ 2)) +
        ∑ j : Fin l, b.repr v (⟨k + j, by omega⟩, 0) ^ 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ ω f hd hf
    by_cases hnonzero : ∃ μ : ℂ, μ ≠ 0 ∧ Module.End.HasEigenvalue (complexSkewEnd ω f) μ
    · obtain ⟨lam, hlam0, hlam⟩ := hnonzero
      obtain ⟨v, hvmem, hv0⟩ := hlam.exists_hasEigenvector
      have hre : lam.re = 0 := maxGenEigenspace_skewEnd_nonzero_purelyImaginary hf hv0
        (Module.End.eigenspace_le_maxGenEigenspace hvmem) hlam0
      have him0 : lam.im ≠ 0 := fun him ↦ hlam0 (Complex.ext hre him)
      have hex : ∃ (μ₁ : ℝ) (w : ℂ ⊗[ℝ] V), 0 < μ₁ ∧ w ≠ 0 ∧
          w ∈ Module.End.eigenspace (complexSkewEnd ω f) (Complex.I * (μ₁ : ℂ)) := by
        rcases lt_or_gt_of_ne him0 with him | him
        · refine ⟨-lam.im, TauCeti.tmulConj V v, neg_pos.2 him, ?_, ?_⟩
          · intro h0
            have := congrArg (TauCeti.tmulConj V) h0
            rw [TauCeti.tmulConj_tmulConj, map_zero] at this; exact hv0 this
          · have hstar : star lam = Complex.I * ((-lam.im : ℝ) : ℂ) := by
              apply Complex.ext <;> simp [hre]
            rw [complexSkewEnd_eq_baseChange] at hvmem ⊢
            exact hstar ▸ tmulConj_mem_eigenspace (skewEnd ω f) hvmem
        · have hlam_eq : lam = Complex.I * (lam.im : ℂ) := by apply Complex.ext <;> simp [hre]
          exact ⟨lam.im, v, him, hv0, hlam_eq ▸ hvmem⟩
      obtain ⟨μ₁, w, hμ₁, hw0, hwmem⟩ := hex
      obtain ⟨hxF, hyF, hsum_eq, _⟩ := eigenspace_purelyImaginary_real_imag_parts hwmem
      let x := TauCeti.realPart V w
      let y := TauCeti.imaginaryPart V w
      have hfpos : 0 < f x + f y := by
        by_contra hle; push Not at hle
        have hfx0 : f x = 0 := le_antisymm (by linarith [hf y]) (hf x)
        have hfy0 : f y = 0 := le_antisymm (by linarith [hf x]) (hf y)
        have hx0 : x = 0 := by
          have hFy0 := LinearMap.mem_ker.1 (mem_ker_skewEnd_of_apply_eq_zero_of_nonneg ω hf hfy0)
          exact (smul_eq_zero.1 (by rw [← hyF, hFy0] : μ₁ • x = 0)).resolve_left hμ₁.ne'
        have hy0 : y = 0 := by
          have hFx0 := LinearMap.mem_ker.1 (mem_ker_skewEnd_of_apply_eq_zero_of_nonneg ω hf hfx0)
          exact (smul_eq_zero.1 (by rw [← hxF, hFx0] : (-μ₁) • y = 0)).resolve_left
            (neg_ne_zero.2 hμ₁.ne')
        exact hw0 (TauCeti.complexification_ext (hx0.trans (map_zero _).symm)
          (hy0.trans (map_zero _).symm))
      have hωlt : ω x y < 0 := by nlinarith
      let c : ℝ := Real.sqrt (-ω x y)⁻¹
      have hcsq : c * c * (-ω x y) = 1 := by
        rw [Real.mul_self_sqrt (inv_nonneg.2 (neg_nonneg.2 hωlt.le))]
        exact inv_mul_cancel₀ (neg_ne_zero.2 hωlt.ne)
      let x₁ : V := c • y
      let y₁ : V := c • x
      have hx₁y₁ : ω x₁ y₁ = 1 := by
        have hneg : ω y x = -ω x y := (ω.neg_eq x y).symm
        have hbil : ω (c • y) (c • x) = c * c * ω y x := by
          change ω.toBilinForm (c • y) (c • x) = _; simp [mul_assoc]
        rw [show x₁ = c • y from rfl, show y₁ = c • x from rfl, hbil, hneg, hcsq]
      have hx₁F : skewEnd ω f x₁ = μ₁ • y₁ := by
        change skewEnd ω f (c • y) = μ₁ • (c • x)
        rw [map_smul, hyF, smul_smul, smul_smul, mul_comm]
      have hy₁F : skewEnd ω f y₁ = -μ₁ • x₁ := by
        change skewEnd ω f (c • x) = -μ₁ • (c • y)
        rw [map_smul, hxF, smul_smul, smul_smul, mul_comm]
      let W : Submodule ℝ V := Submodule.span ℝ ({x₁, y₁} : Set V)
      have hW : ω.IsSymplectic W := isSymplectic_span_pair ω (by simp [hx₁y₁])
      have hW_inv : ∀ z ∈ W, skewEnd ω f z ∈ W := fun z hz ↦ by
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hz
        rw [map_add, LinearMap.map_smul _ a x₁, LinearMap.map_smul _ b y₁, hx₁F, hy₁F]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      have hOdim : Module.finrank ℝ (ω.orthogonal W) = d - 2 := by
        have hWdim : Module.finrank ℝ W = 2 := by
          rw [Module.finrank_eq_card_basis (darbouxBasisSpanPair ω hx₁y₁),
            Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        have := ω.finrank_add_finrank_orthogonal W; omega
      have hndO : (ω.toBilinForm.restrict (ω.orthogonal W)).Nondegenerate :=
        ω.nondegenerate_restrict_orthogonal_of_isCompl hW.isCompl
      have hdpos : 0 < d := by
        have := (Module.finrank_pos_iff (R := ℝ)).2 ⟨⟨x₁, 0, fun h ↦ by
          have := hx₁y₁; rw [h, omega_zero_left] at this; norm_num at this⟩⟩
        omega
      obtain ⟨n', k', l', hk'l'n', bO, μO, hbO, hμO, hfO⟩ := ih (d - 2) (by omega)
        (ω.restrict (ω.orthogonal W) hndO) (f := f.restrict (ω.orthogonal W)) hOdim
        (fun z ↦ hf (z : V))
      let b := joinDarbouxBasis ω hW (darbouxBasisSpanPair ω hx₁y₁) bO
      let μ : Fin (1 + k') → ℝ := Fin.addCases (fun _ ↦ μ₁) μO
      refine ⟨1 + n', 1 + k', l', by omega, b, μ,
        isDarbouxBasis_joinDarbouxBasis ω hW (isDarbouxBasis_darbouxBasisSpanPair ω hx₁y₁) hbO,
        Fin.addCases (fun _ ↦ by simpa [μ] using hμ₁) (fun j ↦ by simpa [μ] using hμO j),
        fun v₀ ↦ ?_⟩
      obtain ⟨hsplit, hz_repr⟩ := split_joinDarbouxBasis_pair ω f hx₁y₁ hW_inv bO v₀
      have hfw : f (b.repr v₀ (Fin.castAdd n' 0, 0) • x₁ +
          b.repr v₀ (Fin.castAdd n' 0, 1) • y₁) = μ₁ * (b.repr v₀ (Fin.castAdd n' 0, 0) ^ 2 +
          b.repr v₀ (Fin.castAdd n' 0, 1) ^ 2) := by
        have hFw : skewEnd ω f (b.repr v₀ (Fin.castAdd n' 0, 0) • x₁ +
            b.repr v₀ (Fin.castAdd n' 0, 1) • y₁) =
            (b.repr v₀ (Fin.castAdd n' 0, 0) * μ₁) • y₁ -
            (b.repr v₀ (Fin.castAdd n' 0, 1) * μ₁) • x₁ := by
          simp only [map_add, map_smul]; rw [hx₁F, hy₁F]; module
        have hyx : ω y₁ x₁ = -1 := by rw [← ω.neg_eq, hx₁y₁]
        have hxx' : ω.toBilinForm x₁ x₁ = 0 := ω.self_eq_zero x₁
        have hyy' : ω.toBilinForm y₁ y₁ = 0 := ω.self_eq_zero y₁
        have hxy' : ω.toBilinForm x₁ y₁ = 1 := hx₁y₁
        have hyx' : ω.toBilinForm y₁ x₁ = -1 := hyx
        rw [← assocForm_self f, ← apply_skewEnd ω f, hFw]
        change ω.toBilinForm (b.repr v₀ (Fin.castAdd n' 0, 0) • x₁ +
            b.repr v₀ (Fin.castAdd n' 0, 1) • y₁) ((b.repr v₀ (Fin.castAdd n' 0, 0) * μ₁) • y₁ -
            (b.repr v₀ (Fin.castAdd n' 0, 1) * μ₁) • x₁) = _
        simp only [map_add, map_sub, map_smul, LinearMap.add_apply,
          LinearMap.smul_apply, smul_eq_mul, hxx', hyy', hxy', hyx']; ring
      let zO : ω.orthogonal W := ∑ j : Fin n',
        (b.repr v₀ (Fin.natAdd 1 j, 0) • bO (j, 0) +
          b.repr v₀ (Fin.natAdd 1 j, 1) • bO (j, 1))
      have hz_repr' : ∀ j a, bO.repr zO (j, a) = b.repr v₀ (Fin.natAdd 1 j, a) := hz_repr
      have hfz : f (zO : V) = (∑ j : Fin k', μO j * (b.repr v₀ (Fin.natAdd 1 ⟨j, by omega⟩, 0) ^ 2 +
            b.repr v₀ (Fin.natAdd 1 ⟨j, by omega⟩, 1) ^ 2)) +
          ∑ j : Fin l', b.repr v₀ (Fin.natAdd 1 ⟨k' + j, by omega⟩, 0) ^ 2 := by
        have h1 := hfO zO
        simp only [QuadraticMap.restrict_apply, hz_repr'] at h1
        exact h1
      rw [hsplit, hfw, hfz, Fin.sum_univ_add, Fin.sum_univ_one]
      have hfst : μ (Fin.castAdd k' 0) * (b.repr v₀ (⟨(Fin.castAdd k' 0 : Fin (1 + k')).1,
          by omega⟩, 0) ^ 2 + b.repr v₀ (⟨(Fin.castAdd k' 0 : Fin (1 + k')).1, by omega⟩, 1) ^ 2) =
          μ₁ * (b.repr v₀ (Fin.castAdd n' 0, 0) ^ 2 + b.repr v₀ (Fin.castAdd n' 0, 1) ^ 2) := rfl
      have hrest : ∑ j : Fin k', μ (Fin.natAdd 1 j) *
          (b.repr v₀ (⟨(Fin.natAdd 1 j : Fin (1 + k')).1, by omega⟩, 0) ^ 2 +
            b.repr v₀ (⟨(Fin.natAdd 1 j : Fin (1 + k')).1, by omega⟩, 1) ^ 2) =
          ∑ j : Fin k', μO j * (b.repr v₀ (Fin.natAdd 1 ⟨j, by omega⟩, 0) ^ 2 +
            b.repr v₀ (Fin.natAdd 1 ⟨j, by omega⟩, 1) ^ 2) :=
        Finset.sum_congr rfl fun j _ ↦ by simp only [μ, Fin.addCases_right]; rfl
      have htail : ∑ j : Fin l', b.repr v₀ (⟨1 + k' + j, by omega⟩, 0) ^ 2 =
          ∑ j : Fin l', b.repr v₀ (Fin.natAdd 1 ⟨k' + j, by omega⟩, 0) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by
          congr 2
          exact Prod.ext (Fin.ext (by simp [Nat.add_assoc])) rfl
      rw [hfst, hrest, htail]; ring
    · push Not at hnonzero
      obtain ⟨n, l, hln, b, hb, hf_eq⟩ := hormander_posSemidef_nilpotent_aux d ω hd hf hnonzero
      refine ⟨n, 0, l, by omega, b, Fin.elim0, hb, fun j ↦ j.elim0, fun v ↦ ?_⟩
      simpa using hf_eq v

/-- Theorem `horm1` (repaired `0 ≤ k` bound): for any positive-semidefinite quadratic form `f`
on a finite-dimensional symplectic space `(V, ω)`, there exist `k, l : ℕ` with `k + l ≤ n`,
a Darboux basis `b`, and positive `μ : Fin k → ℝ` bringing `f` into Hörmander's normal form. -/
theorem hormander_posSemidef {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) {f : QuadraticForm ℝ V} (hf : ∀ v, 0 ≤ f v) :
    ∃ (n k l : ℕ) (hkln : k + l ≤ n) (b : Basis (Fin n × Fin 2) ℝ V) (μ : Fin k → ℝ),
      ω.IsDarbouxBasis b ∧ (∀ j, 0 < μ j) ∧
      ∀ v, f v =
        (∑ j : Fin k, μ j * (b.repr v (⟨j, by omega⟩, 0) ^ 2 +
          b.repr v (⟨j, by omega⟩, 1) ^ 2)) +
        ∑ j : Fin l, b.repr v (⟨k + j, by omega⟩, 0) ^ 2 :=
  hormander_posSemidef_aux (Module.finrank ℝ V) ω rfl hf

/-- Matrix block form of Theorem `horm1`: for any positive-semidefinite symmetric `2n × 2n` real
matrix `M`, there exist `k + l ≤ n`, `S ∈ Sp(ℝ^{2n})`, and `μ : Fin k → ℝ` (`μ > 0`) with
`Sᵀ * M * S = Matrix.fromBlocks A_n 0 0 B_n`. -/
theorem hormander_posSemidef_matrix (n : ℕ) {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.PosSemidef) :
    ∃ (k l : ℕ), k + l ≤ n ∧ ∃ S ∈ Matrix.symplecticGroup (Fin n) ℝ, ∃ (μ : Fin k → ℝ),
      (∀ j, 0 < μ j) ∧
      let aDiag : Fin n → ℝ := fun i ↦
        if h1 : (i : ℕ) < k then μ ⟨i, h1⟩ else if (i : ℕ) < k + l then 1 else 0
      let bDiag : Fin n → ℝ := fun i ↦ if h1 : (i : ℕ) < k then μ ⟨i, h1⟩ else 0
      Sᵀ * M * S = Matrix.fromBlocks (Matrix.diagonal aDiag) 0 0 (Matrix.diagonal bDiag) := by
  let f : QuadraticForm ℝ (Fin n ⊕ Fin n → ℝ) := M.toBilin'.toQuadraticMap
  have hf : ∀ v, 0 ≤ f v := fun v ↦ by
    change 0 ≤ M.toBilin' v v; rw [Matrix.toBilin'_apply']; exact hM.dotProduct_mulVec_nonneg v
  obtain ⟨m, k, l, hklm, b₀, μ, hb₀, hμ, hf_eq₀⟩ :=
    hormander_posSemidef (matrixSymplecticForm n) hf
  have hm : m = n := by
    have hcard := Module.finrank_eq_card_basis b₀
    rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at hcard; omega
  subst m
  obtain ⟨S, hS, hS_eq⟩ := exists_symplecticGroup_of_isDarbouxBasis n hb₀
  refine ⟨k, l, hklm, S, hS, μ, hμ, ?_⟩
  dsimp only
  have hsymm_lhs : (Sᵀ * M * S).IsSymm := by
    change (Sᵀ * M * S)ᵀ = Sᵀ * M * S
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hM.isHermitian.isSymm.eq, Matrix.mul_assoc]
  have hsymm_rhs : (Matrix.fromBlocks
      (Matrix.diagonal fun i : Fin n ↦
        if h1 : (i : ℕ) < k then μ ⟨i, h1⟩ else if (i : ℕ) < k + l then 1 else 0) 0 0
      (Matrix.diagonal fun i : Fin n ↦ if h1 : (i : ℕ) < k then μ ⟨i, h1⟩ else 0)).IsSymm := by
    change (Matrix.fromBlocks _ 0 0 _ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ᵀ = _
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.diagonal_transpose,
      Matrix.diagonal_transpose]
  refine eq_of_symm_toQuadraticMap_eq hsymm_lhs hsymm_rhs fun x ↦ ?_
  obtain ⟨hlhs, hrepr⟩ := matrix_darboux_quad_eval hS_eq x
  let q : Fin n → ℝ := fun i ↦ x (Sum.inl i)
  let p : Fin n → ℝ := fun i ↦ x (Sum.inr i)
  have hx_eq : x = Sum.elim q p := by ext (i | i) <;> rfl
  have hrhs : x ⬝ᵥ ((Matrix.fromBlocks
      (Matrix.diagonal fun i : Fin n ↦
        if h1 : (i : ℕ) < k then μ ⟨i, h1⟩ else if (i : ℕ) < k + l then 1 else 0) 0 0
      (Matrix.diagonal fun i : Fin n ↦ if h1 : (i : ℕ) < k then μ ⟨i, h1⟩ else 0)) *ᵥ x) =
      (∑ j : Fin k, μ j * (q ⟨j, by omega⟩ ^ 2 + p ⟨j, by omega⟩ ^ 2)) +
      ∑ j : Fin l, q ⟨k + j, by omega⟩ ^ 2 := by
    rw [hx_eq, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, Matrix.mulVec_diagonal, dotProduct,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    have hq_sq : (∑ i : Fin n, q i * ((if h1 : (i : ℕ) < k then μ ⟨i, h1⟩
        else if (i : ℕ) < k + l then 1 else 0) * q i)) =
        (∑ j : Fin k, μ j * q ⟨j, by omega⟩ ^ 2) + ∑ j : Fin l, q ⟨k + j, by omega⟩ ^ 2 := by
      rw [← sum_if_lt_add_sq hklm μ q]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hp_sq : (∑ i : Fin n, p i * ((if h1 : (i : ℕ) < k then μ ⟨i, h1⟩ else 0) * p i)) =
        ∑ j : Fin k, μ j * p ⟨j, by omega⟩ ^ 2 := by
      rw [← sum_if_lt_sq (by omega : k ≤ n) μ p]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hq_sq, hp_sq]
    have hadd : (∑ j : Fin k, μ j * q ⟨j, by omega⟩ ^ 2) +
        ∑ j : Fin k, μ j * p ⟨j, by omega⟩ ^ 2 =
        ∑ j : Fin k, μ j * (q ⟨j, by omega⟩ ^ 2 + p ⟨j, by omega⟩ ^ 2) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  rw [hlhs, hrhs, hf_eq₀ (S *ᵥ x)]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hrepr ⟨j, by omega⟩ 0, hrepr ⟨j, by omega⟩ 1]; simp [q, p]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hrepr ⟨k + j, by omega⟩ 0]; simp [q]

/-- Corollary `semi`: if `f ≥ 0` and `ker (skewEnd ω f)` is a symplectic subspace, then `l = 0` in
Hörmander's normal form. -/
theorem hormander_posSemidef_of_isSymplectic_ker {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) {f : QuadraticForm ℝ V}
    (hf : ∀ v, 0 ≤ f v) (hker : ω.IsSymplectic (LinearMap.ker (skewEnd ω f))) :
    ∃ (n k : ℕ) (hkn : k ≤ n) (b : Basis (Fin n × Fin 2) ℝ V) (μ : Fin k → ℝ),
      ω.IsDarbouxBasis b ∧ (∀ j, 0 < μ j) ∧
      ∀ v, f v = ∑ j : Fin k, μ j * (b.repr v (⟨j, by omega⟩, 0) ^ 2 +
        b.repr v (⟨j, by omega⟩, 1) ^ 2) := by
  obtain ⟨n, k, l, hkln, b, μ, hb, hμ, hf_eq⟩ := hormander_posSemidef ω hf
  have hl0 : l = 0 := by
    by_contra hl
    have hlpos : 0 < l := Nat.pos_of_ne_zero hl
    let y : V := b (⟨k, by omega⟩, 1)
    have hfy0 : f y = 0 := by
      rw [hf_eq y]
      have hs1 : ∑ j : Fin k, μ j * (b.repr y (⟨j, by omega⟩, 0) ^ 2 +
          b.repr y (⟨j, by omega⟩, 1) ^ 2) = 0 := Finset.sum_eq_zero fun j _ ↦ by
        have hne1 : ((⟨k, by omega⟩ : Fin n), (1 : Fin 2)) ≠ (⟨j, by omega⟩, (1 : Fin 2)) := by
          intro h; have := congrArg (fun p : Fin n × Fin 2 ↦ (p.1 : ℕ)) h; simp at this; omega
        simp [y, Basis.repr_self, hne1]
      have hs2 : ∑ j : Fin l, b.repr y (⟨k + j, by omega⟩, 0) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [y, Basis.repr_self]
      rw [hs1, hs2, zero_add]
    have hy_ker : y ∈ LinearMap.ker (skewEnd ω f) :=
      mem_ker_skewEnd_of_apply_eq_zero_of_nonneg ω hf hfy0
    have hy_orth : y ∈ ω.orthogonal (LinearMap.ker (skewEnd ω f)) := by
      rw [ω.mem_orthogonal_iff']
      intro w hw
      have hfw : f w = 0 := by
        rw [← assocForm_self f w, ← apply_skewEnd ω f, LinearMap.mem_ker.1 hw, omega_zero_right]
      have hs_eq := hf_eq w
      rw [hfw] at hs_eq
      have h1_nonneg : 0 ≤ ∑ j : Fin k, μ j * (b.repr w (⟨j, by omega⟩, 0) ^ 2 +
          b.repr w (⟨j, by omega⟩, 1) ^ 2) := Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hμ j).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hterm0 : b.repr w (⟨k, by omega⟩, 0) ^ 2 = 0 := by
        have h2_nonpos : ∑ j : Fin l, b.repr w (⟨k + j, by omega⟩, 0) ^ 2 ≤ 0 := by linarith
        have hle := Finset.single_le_sum (f := fun j : Fin l ↦
            b.repr w (⟨k + j, by omega⟩, 0) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ ⟨0, hlpos⟩)
        exact le_antisymm (hle.trans h2_nonpos) (sq_nonneg _)
      have hw0 : b.repr w (⟨k, by omega⟩, 0) = 0 := sq_eq_zero_iff.1 hterm0
      rw [hb.apply_snd ⟨k, by omega⟩ w, hw0, neg_zero]
    exact b.ne_zero (⟨k, by omega⟩, 1)
      ((Submodule.disjoint_def.1 (ω.isSymplectic_iff_disjoint.1 hker)) y hy_ker hy_orth)
  subst hl0
  refine ⟨n, k, by omega, b, μ, hb, hμ, fun v ↦ ?_⟩
  simpa using hf_eq v

/-- Matrix block form of Corollary `semi`: if `M.PosSemidef` has symplectic kernel, then
`Sᵀ * M * S = Matrix.fromBlocks D_n 0 0 D_n`. -/
theorem hormander_posSemidef_of_isSymplectic_ker_matrix (n : ℕ)
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosSemidef)
    (hker : (matrixSymplecticForm n).IsSymplectic (LinearMap.ker M.mulVecLin)) :
    ∃ (k : ℕ), k ≤ n ∧ ∃ S ∈ Matrix.symplecticGroup (Fin n) ℝ, ∃ (μ : Fin k → ℝ),
      (∀ j, 0 < μ j) ∧
      let dDiag : Fin n → ℝ := fun i ↦ if h : (i : ℕ) < k then μ ⟨i, h⟩ else 0
      Sᵀ * M * S = Matrix.fromBlocks (Matrix.diagonal dDiag) 0 0 (Matrix.diagonal dDiag) := by
  let f : QuadraticForm ℝ (Fin n ⊕ Fin n → ℝ) := M.toBilin'.toQuadraticMap
  have hf : ∀ v, 0 ≤ f v := fun v ↦ by
    change 0 ≤ M.toBilin' v v; rw [Matrix.toBilin'_apply']; exact hM.dotProduct_mulVec_nonneg v
  have hker_eq := matrix_ker_skewEnd_eq n hM.isHermitian.isSymm
  obtain ⟨m, k, hkm, b₀, μ, hb₀, hμ, hf_eq₀⟩ :=
    hormander_posSemidef_of_isSymplectic_ker (matrixSymplecticForm n) hf (hker_eq ▸ hker)
  have hm : m = n := by
    have hcard := Module.finrank_eq_card_basis b₀
    rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at hcard; omega
  subst m
  obtain ⟨S, hS, hS_eq⟩ := exists_symplecticGroup_of_isDarbouxBasis n hb₀
  refine ⟨k, hkm, S, hS, μ, hμ, ?_⟩
  dsimp only
  have hsymm_lhs : (Sᵀ * M * S).IsSymm := by
    change (Sᵀ * M * S)ᵀ = Sᵀ * M * S
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hM.isHermitian.isSymm.eq, Matrix.mul_assoc]
  have hsymm_rhs : (Matrix.fromBlocks
      (Matrix.diagonal fun i : Fin n ↦ if h : (i : ℕ) < k then μ ⟨i, h⟩ else 0) 0 0
      (Matrix.diagonal fun i : Fin n ↦ if h : (i : ℕ) < k then μ ⟨i, h⟩ else 0)).IsSymm := by
    change (Matrix.fromBlocks _ 0 0 _ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ᵀ = _
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.diagonal_transpose]
  refine eq_of_symm_toQuadraticMap_eq hsymm_lhs hsymm_rhs fun x ↦ ?_
  obtain ⟨hlhs, hrepr⟩ := matrix_darboux_quad_eval hS_eq x
  let q : Fin n → ℝ := fun i ↦ x (Sum.inl i)
  let p : Fin n → ℝ := fun i ↦ x (Sum.inr i)
  have hx_eq : x = Sum.elim q p := by ext (i | i) <;> rfl
  have hrhs : x ⬝ᵥ ((Matrix.fromBlocks
      (Matrix.diagonal fun i : Fin n ↦ if h : (i : ℕ) < k then μ ⟨i, h⟩ else 0) 0 0
      (Matrix.diagonal fun i : Fin n ↦ if h : (i : ℕ) < k then μ ⟨i, h⟩ else 0)) *ᵥ x) =
      ∑ j : Fin k, μ j * (q ⟨j, by omega⟩ ^ 2 + p ⟨j, by omega⟩ ^ 2) := by
    rw [hx_eq, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, Matrix.mulVec_diagonal, dotProduct,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    have hq_sq : (∑ i : Fin n, q i * ((if h : (i : ℕ) < k then μ ⟨i, h⟩ else 0) * q i)) =
        ∑ j : Fin k, μ j * q ⟨j, hkm.trans_lt' j.2⟩ ^ 2 := by
      rw [← sum_if_lt_sq hkm μ q]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hp_sq : (∑ i : Fin n, p i * ((if h : (i : ℕ) < k then μ ⟨i, h⟩ else 0) * p i)) =
        ∑ j : Fin k, μ j * p ⟨j, hkm.trans_lt' j.2⟩ ^ 2 := by
      rw [← sum_if_lt_sq hkm μ p]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hq_sq, hp_sq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlhs, hrhs, hf_eq₀ (S *ᵥ x)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hrepr ⟨j, by omega⟩ 0, hrepr ⟨j, by omega⟩ 1]; simp [q, p]

end PosSemidefHormander

/-! ### 3. Appendix 6.1: `V = ℝ^{2n}` Symplectic-Kernel Matrix Specialization -/

section Appendix

/-- Appendix 6.1: if `M` is a real symmetric positive-semidefinite `2n × 2n` matrix whose kernel
is a symplectic subspace of `ℝ^{2n}` of dimension `2 (n - k)`, then there exist
`S ∈ Sp(ℝ^{2n})` and sorted `0 < λ₁ ≤ ... ≤ λ_k`, `λ_{k+1} = ... = λ_n = 0` such that
`Sᵀ M S = williamsonDiag λ` and `(S x)ᵀ M (S x) = ∑ j < k, λ_j (x_j^2 + p_j^2)`. -/
theorem posSemidef_matrix_williamson_of_isSymplectic_ker (n k : ℕ) (hk : k ≤ n)
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosSemidef)
    (hker : (matrixSymplecticForm n).IsSymplectic (LinearMap.ker M.mulVecLin))
    (hdim : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 2 * (n - k)) :
    ∃ S ∈ Matrix.symplecticGroup (Fin n) ℝ, ∃ lam : Fin n → ℝ,
      (∀ i : Fin k, 0 < lam ⟨i, Nat.lt_of_lt_of_le i.2 hk⟩) ∧
      (∀ i j : Fin k, i ≤ j →
        lam ⟨i, Nat.lt_of_lt_of_le i.2 hk⟩ ≤ lam ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩) ∧
      (∀ j : Fin n, k ≤ (j : ℕ) → lam j = 0) ∧
      Sᵀ * M * S = Matrix.williamsonDiag lam ∧
      ∀ q p : Fin n → ℝ,
        (S *ᵥ Sum.elim q p) ⬝ᵥ (M *ᵥ (S *ᵥ Sum.elim q p)) =
          ∑ j : Fin k, lam ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩ *
            (q ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩ ^ 2 + p ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩ ^ 2) := by
  let f : QuadraticForm ℝ (Fin n ⊕ Fin n → ℝ) := M.toBilin'.toQuadraticMap
  have hf : ∀ v, 0 ≤ f v := fun v ↦ by
    change 0 ≤ M.toBilin' v v; rw [Matrix.toBilin'_apply']; exact hM.dotProduct_mulVec_nonneg v
  have hker_eq := matrix_ker_skewEnd_eq n hM.isHermitian.isSymm
  obtain ⟨m, k', hk'm, b₀, μ₀, hb₀, hμ₀, hf_eq₀⟩ :=
    hormander_posSemidef_of_isSymplectic_ker (matrixSymplecticForm n) hf (hker_eq ▸ hker)
  have hm : m = n := by
    have hcard := Module.finrank_eq_card_basis b₀
    rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at hcard; omega
  subst m
  have hker_dim : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 2 * (n - k') := by
    rw [← hker_eq]
    have hker_iff : ∀ v : Fin n ⊕ Fin n → ℝ,
        v ∈ LinearMap.ker (skewEnd (matrixSymplecticForm n) f) ↔
          ∀ j : Fin k', b₀.repr v (⟨j, by omega⟩, 0) = 0 ∧
            b₀.repr v (⟨j, by omega⟩, 1) = 0 := fun v ↦ by
      constructor
      · intro hv j
        have hfv : f v = 0 := by
          rw [← assocForm_self f v, ← apply_skewEnd (matrixSymplecticForm n) f,
            LinearMap.mem_ker.1 hv, omega_zero_right]
        rw [hf_eq₀ v] at hfv
        have hterm : μ₀ j * (b₀.repr v (⟨j, by omega⟩, 0) ^ 2 +
            b₀.repr v (⟨j, by omega⟩, 1) ^ 2) = 0 := by
          have hle := Finset.single_le_sum (f := fun i : Fin k' ↦ μ₀ i *
              (b₀.repr v (⟨i, by omega⟩, 0) ^ 2 + b₀.repr v (⟨i, by omega⟩, 1) ^ 2))
            (fun i _ ↦ mul_nonneg (hμ₀ i).le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
            (Finset.mem_univ j)
          have hnonneg : 0 ≤ μ₀ j * (b₀.repr v (⟨j, by omega⟩, 0) ^ 2 +
              b₀.repr v (⟨j, by omega⟩, 1) ^ 2) :=
            mul_nonneg (hμ₀ j).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
          linarith
        have hsq : b₀.repr v (⟨j, by omega⟩, 0) ^ 2 + b₀.repr v (⟨j, by omega⟩, 1) ^ 2 = 0 :=
          (mul_eq_zero.1 hterm).resolve_left (hμ₀ j).ne'
        exact ⟨sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (b₀.repr v (⟨j, by omega⟩, 1))]),
          sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (b₀.repr v (⟨j, by omega⟩, 0))])⟩
      · intro hj
        refine mem_ker_skewEnd_of_apply_eq_zero_of_nonneg (matrixSymplecticForm n) hf ?_
        rw [hf_eq₀ v]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [(hj j).1, (hj j).2]; ring
    let eKer : LinearMap.ker (skewEnd (matrixSymplecticForm n) f) ≃ₗ[ℝ]
        (Fin (n - k') × Fin 2 → ℝ) :=
      { toFun := fun v p ↦ b₀.repr v.1 (⟨k' + p.1, by omega⟩, p.2)
        invFun := fun g ↦ ⟨∑ p : Fin (n - k') × Fin 2,
          g p • b₀ (⟨k' + p.1, by omega⟩, p.2), (hker_iff _).2 fun j ↦ by
            have hcoeff : ∀ a : Fin 2, b₀.repr (∑ p : Fin (n - k') × Fin 2,
                g p • b₀ (⟨k' + p.1, by omega⟩, p.2)) (⟨j, by omega⟩, a) = 0 := fun a ↦ by
              rw [← Basis.equivFun_apply, map_sum, Finset.sum_apply]
              refine Finset.sum_eq_zero fun p _ ↦ ?_
              have hne : ((⟨k' + p.1, by omega⟩ : Fin n), p.2) ≠
                  ((⟨(j : ℕ), by omega⟩ : Fin n), a) := by
                intro h; have := congrArg (fun q : Fin n × Fin 2 ↦ (q.1 : ℕ)) h
                simp at this; omega
              simp [Basis.equivFun_apply, Basis.repr_self, hne]
            exact ⟨hcoeff 0, hcoeff 1⟩⟩
        map_add' := fun u v ↦ by ext p; simp
        map_smul' := fun c u ↦ by ext p; simp
        left_inv := fun ⟨v, hv⟩ ↦ by
          ext1
          dsimp only
          have hv' := (hker_iff v).1 hv
          conv_rhs => rw [← b₀.sum_repr v]
          rw [Fintype.sum_prod_type]
          have hsplit : n = k' + (n - k') := by omega
          have hL : ∑ i : Fin n, (b₀.repr v (i, 0) • b₀ (i, 0) + b₀.repr v (i, 1) • b₀ (i, 1)) =
              ∑ i : Fin k', (b₀.repr v (⟨i, by omega⟩, 0) • b₀ (⟨i, by omega⟩, 0) +
                b₀.repr v (⟨i, by omega⟩, 1) • b₀ (⟨i, by omega⟩, 1)) +
              ∑ i : Fin (n - k'), (b₀.repr v (⟨k' + i, by omega⟩, 0) • b₀ (⟨k' + i, by omega⟩, 0) +
                b₀.repr v (⟨k' + i, by omega⟩, 1) • b₀ (⟨k' + i, by omega⟩, 1)) := by
            rw [← Fin.sum_congr' (fun i ↦ b₀.repr v (i, 0) • b₀ (i, 0) +
              b₀.repr v (i, 1) • b₀ (i, 1)) hsplit.symm, Fin.sum_univ_add]
            rfl
          have hk0 : ∑ i : Fin k', (b₀.repr v (⟨i, by omega⟩, 0) • b₀ (⟨i, by omega⟩, 0) +
              b₀.repr v (⟨i, by omega⟩, 1) • b₀ (⟨i, by omega⟩, 1)) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              rw [(hv' i).1, (hv' i).2, zero_smul, zero_smul, add_zero]
          simp only [Fin.sum_univ_two] at hL ⊢
          rw [Fintype.sum_prod_type]
          simp only [Fin.sum_univ_two]
          rw [hL, hk0, zero_add]
        right_inv := fun g ↦ by
          ext ⟨j, a⟩
          dsimp only
          rw [← Basis.equivFun_apply, map_sum, Finset.sum_apply]
          rw [Finset.sum_eq_single (j, a)]
          · simp [Basis.equivFun_apply, Basis.repr_self]
          · rintro ⟨j', a'⟩ _ hj'
            have hne : ((⟨k' + j', by omega⟩ : Fin n), a') ≠
                ((⟨k' + (j : ℕ), by omega⟩ : Fin n), a) := by
              intro h
              rw [Prod.mk.injEq, Fin.ext_iff] at h
              rcases h with ⟨h1, h2⟩
              dsimp only at h1
              exact hj' (Prod.ext (Fin.ext (Nat.add_left_cancel h1)) h2)
            simp [Basis.equivFun_apply, Basis.repr_self, hne]
          · exact fun hj ↦ absurd (Finset.mem_univ (j, a)) hj }
    rw [eKer.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  have hk'_eq : k' = k := by omega
  subst k'
  let σ₀ : Equiv.Perm (Fin k) := Tuple.sort μ₀
  let eSplit : Fin n ≃ Fin k ⊕ Fin (n - k) :=
    (finCongr (by omega : n = k + (n - k))).trans finSumFinEquiv.symm
  let σ : Equiv.Perm (Fin n) := eSplit.trans ((σ₀.sumCongr (Equiv.refl _)).trans eSplit.symm)
  have hσ_lt : ∀ j : Fin k, σ ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩ =
      ⟨σ₀ j, Nat.lt_of_lt_of_le (σ₀ j).2 hk⟩ := fun j ↦ by
    have he1 : eSplit ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩ = Sum.inl j := by
      rw [← Equiv.eq_symm_apply]
      ext
      simp [eSplit]
    have he2 : eSplit.symm (Sum.inl (σ₀ j)) = ⟨σ₀ j, Nat.lt_of_lt_of_le (σ₀ j).2 hk⟩ := by
      ext
      simp [eSplit]
    change eSplit.symm ((σ₀.sumCongr (Equiv.refl _)) (eSplit ⟨j, _⟩)) = _
    rw [he1]; exact he2
  let b := b₀.reindex (σ.symm.prodCongr (Equiv.refl (Fin 2)))
  obtain ⟨S, hS, hS_eq⟩ := exists_symplecticGroup_of_isDarbouxBasis n
    (isDarbouxBasis_reindex_perm hb₀ σ.symm)
  let lam : Fin n → ℝ := fun i ↦ if h : (i : ℕ) < k then μ₀ (σ₀ ⟨i, h⟩) else 0
  have hquad_eval : ∀ q p : Fin n → ℝ,
      f (S *ᵥ Sum.elim q p) = ∑ j : Fin k, lam ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩ *
        (q ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩ ^ 2 + p ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩ ^ 2) :=
    fun q p ↦ by
      obtain ⟨_, hrepr⟩ := matrix_darboux_quad_eval (M := M) hS_eq (Sum.elim q p)
      rw [hf_eq₀ (S *ᵥ Sum.elim q p), ← Equiv.sum_comp σ₀ (fun i ↦ μ₀ i *
        (b₀.repr (S *ᵥ Sum.elim q p) (⟨i, by omega⟩, 0) ^ 2 +
          b₀.repr (S *ᵥ Sum.elim q p) (⟨i, by omega⟩, 1) ^ 2))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h0 : b₀.repr (S *ᵥ Sum.elim q p) (⟨σ₀ j, Nat.lt_of_lt_of_le (σ₀ j).2 hk⟩, 0) =
          q ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩ := by
        rw [← hσ_lt j]
        have h : b₀.repr (S *ᵥ Sum.elim q p) (σ ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩, 0) =
            b.repr (S *ᵥ Sum.elim q p) (⟨j, Nat.lt_of_lt_of_le j.2 hk⟩, 0) := by
          simp [b]
        rw [h, hrepr]; simp
      have h1 : b₀.repr (S *ᵥ Sum.elim q p) (⟨σ₀ j, Nat.lt_of_lt_of_le (σ₀ j).2 hk⟩, 1) =
          p ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩ := by
        rw [← hσ_lt j]
        have h : b₀.repr (S *ᵥ Sum.elim q p) (σ ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩, 1) =
            b.repr (S *ᵥ Sum.elim q p) (⟨j, Nat.lt_of_lt_of_le j.2 hk⟩, 1) := by
          simp [b]
        rw [h, hrepr]; simp
      rw [h0, h1]; simp [lam, j.2]
  refine ⟨S, hS, lam, fun i ↦ by simp [lam, hμ₀ (σ₀ i)], fun i j hij ↦ ?_,
      fun j hj ↦ by simp [lam, (show ¬ (j : ℕ) < k by omega)], ?_, fun q p ↦ ?_⟩
  · have hi : ((⟨(i : ℕ), Nat.lt_of_lt_of_le i.2 hk⟩ : Fin n) : ℕ) < k := i.2
    have hj : ((⟨(j : ℕ), Nat.lt_of_lt_of_le j.2 hk⟩ : Fin n) : ℕ) < k := j.2
    simp only [lam, dite_eq_left hi, dite_eq_left hj]
    exact Tuple.monotone_sort μ₀ hij
  · have hsymm_lhs : (Sᵀ * M * S).IsSymm := by
      change (Sᵀ * M * S)ᵀ = Sᵀ * M * S
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hM.isHermitian.isSymm.eq, Matrix.mul_assoc]
    have hsymm_rhs : (Matrix.williamsonDiag lam).IsSymm := by
      change (Matrix.williamsonDiag lam)ᵀ = Matrix.williamsonDiag lam
      simp [Matrix.williamsonDiag_def]
    refine eq_of_symm_toQuadraticMap_eq hsymm_lhs hsymm_rhs fun x ↦ ?_
    obtain ⟨hlhs, _⟩ := matrix_darboux_quad_eval hS_eq x
    let q : Fin n → ℝ := fun i ↦ x (Sum.inl i)
    let p : Fin n → ℝ := fun i ↦ x (Sum.inr i)
    have hx_eq : x = Sum.elim q p := by ext (i | i) <;> rfl
    have hrhs : x ⬝ᵥ (Matrix.williamsonDiag lam *ᵥ x) =
        ∑ j : Fin k, lam ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩ *
          (q ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩ ^ 2 + p ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩ ^ 2) := by
      rw [hx_eq, Matrix.williamsonDiag_def, Matrix.fromBlocks_mulVec]
      simp only [Matrix.zero_mulVec, add_zero, zero_add, Matrix.mulVec_diagonal, dotProduct,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
      have hq_sq : (∑ i : Fin n, q i * (lam i * q i)) =
          ∑ j : Fin k, μ₀ (σ₀ j) * q ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩ ^ 2 := by
        rw [← sum_if_lt_sq hk (fun j ↦ μ₀ (σ₀ j)) q]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [lam]; ring
      have hp_sq : (∑ i : Fin n, p i * (lam i * p i)) =
          ∑ j : Fin k, μ₀ (σ₀ j) * p ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩ ^ 2 := by
        rw [← sum_if_lt_sq hk (fun j ↦ μ₀ (σ₀ j)) p]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [lam]; ring
      rw [hq_sq, hp_sq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : ((⟨(j : ℕ), Nat.lt_of_lt_of_le j.2 hk⟩ : Fin n) : ℕ) < k := j.2
      simp only [lam, dite_eq_left hj]; ring
    rw [hlhs, hx_eq, hquad_eval q p, ← hx_eq, hrhs]
  · simpa [f, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply'] using hquad_eval q p

end Appendix

end Papers.arxiv_2308_00601
