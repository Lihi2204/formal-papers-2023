module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Pal, Kiran Kumari, "Euler-type
   integrals for the generalized hypergeometric matrix function", arXiv:2302.14322,
   https://arxiv.org/abs/2302.14322. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14322.MatrixAnalysis

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.PSeries
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Joint Spectral Idempotents and Nilpotent-Block Norm Estimates

This module establishes simultaneous spectral decomposition and contour/holomorphic-calculus norm
estimates for commuting complex matrices in `arXiv:2302.14322`:

* Simultaneous upper triangularization and linear-combination spectral mapping
  (`exists_diag_of_commute_triple`, `isPositiveStable_add_of_commute`).
* Polynomial Chinese Remainder Theorem spectral idempotents (`exists_spectral_idempotents`) and
  joint projections for commuting triples (`exists_joint_spectral_idempotents`).
* Uniform compact-set bounds for `((s)_m / m!)` and `(m! / (s)_m)`
  (`norm_ascPochhammer_div_factorial_uniform`, `norm_factorial_div_ascPochhammer_uniform`).
* Nilpotent-block matrix shift `spectralBlockShift` and single-eigenvalue norm bounds for
  `matrixPochhammer`, `matrixChoose`, and `(matrixPochhammer · m)⁻¹` via
  `ContinuousLinearMap.norm_holoCalc_le_of_isSpectralCycle`.

## Main declarations

* `exists_diag_of_commute_triple`, `isPositiveStable_add_of_commute`.
* `exists_spectral_idempotents`, `exists_joint_spectral_idempotents`.
* `norm_ascPochhammer_div_factorial_uniform`, `norm_factorial_div_ascPochhammer_uniform`.
* `spectralBlockShift`, `norm_matrixPochhammer_div_factorial_le_of_spectrum_singleton`,
  `norm_matrixChoose_le_of_spectrum_singleton`,
  `norm_factorial_mul_inv_matrixPochhammer_le_of_spectrum_singleton`.

## Source correspondence

Supports the convergence and parameter-shift arguments in Section 1 and Section 2 of
`main.tex` (`arXiv:2302.14322`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set Topology
open scoped Interval Matrix.Norms.L2Operator

namespace Papers.arxiv_2302_14322

section CommutingSpectralMapping

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma spectrum_reindex_eq {m : Type*} [Fintype m] [DecidableEq m]
    (e : n ≃ m) (A : Matrix n n ℂ) :
    spectrum ℂ (Matrix.reindex e e A) = spectrum ℂ A := by
  ext z
  rw [Matrix.mem_spectrum_iff_charpoly_eval_eq_zero,
    Matrix.mem_spectrum_iff_charpoly_eval_eq_zero, Matrix.charpoly_reindex]

private lemma isUpperTriangular_smul {d : ℕ} (c : ℂ) {T : Matrix (Fin d) (Fin d) ℂ}
    (hT : T.IsUpperTriangular) : (c • T).IsUpperTriangular := by
  intro i j hij
  simp [hT hij]

private lemma isUpperTriangular_one {d : ℕ} :
    (1 : Matrix (Fin d) (Fin d) ℂ).IsUpperTriangular := by
  intro i j hij
  exact Matrix.one_apply_ne (ne_of_gt hij)

/-- Simultaneous eigenvalue ordering for a pairwise commuting triple `(P, Q, R)`: there exist
diagonal indexings `α, β, γ : n → ℂ` of `spectrum ℂ P`, `spectrum ℂ Q`, `spectrum ℂ R` such that
for any linear combination `a • P + b • Q + c • R + k • 1`, its spectrum is
`Set.range (fun i ↦ a * α i + b * β i + c * γ i + k)`. -/
theorem exists_diag_of_commute_triple {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R) :
    ∃ (α β γ : n → ℂ),
      spectrum ℂ P = Set.range α ∧
      spectrum ℂ Q = Set.range β ∧
      spectrum ℂ R = Set.range γ ∧
      ∀ a b c k : ℂ,
        spectrum ℂ (a • P + b • Q + c • R + k • (1 : Matrix n n ℂ)) =
          Set.range (fun i ↦ a * α i + b * β i + c * γ i + k) := by
  let d := Fintype.card n
  let e : n ≃ Fin d := Fintype.equivFin n
  let rEquiv := Matrix.reindexRingEquiv ℂ e
  let P' := rEquiv P
  let Q' := rEquiv Q
  let R' := rEquiv R
  have hPQ' : Commute P' Q' := hPQ.map rEquiv
  have hPR' : Commute P' R' := hPR.map rEquiv
  have hQR' : Commute Q' R' := hQR.map rEquiv
  let F : Fin 3 → Matrix (Fin d) (Fin d) ℂ := ![P', Q', R']
  have hpair : Pairwise fun i j : Fin 3 ↦ Commute (F i) (F j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hPQ'
    · exact hPR'
    · exact hPQ'.symm
    · exact absurd rfl hij
    · exact hQR'
    · exact hPR'.symm
    · exact hQR'.symm
    · exact absurd rfl hij
  obtain ⟨U, hU, htri⟩ :=
    Matrix.exists_mem_unitaryGroup_forall_isUpperTriangular_of_pairwise_commute F hpair
  have hTP : (star U * P' * U).IsUpperTriangular := htri 0
  have hTQ : (star U * Q' * U).IsUpperTriangular := htri 1
  have hTR : (star U * R' * U).IsUpperTriangular := htri 2
  let α : n → ℂ := fun i ↦ (star U * P' * U) (e i) (e i)
  let β : n → ℂ := fun i ↦ (star U * Q' * U) (e i) (e i)
  let γ : n → ℂ := fun i ↦ (star U * R' * U) (e i) (e i)
  have hU_mul : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  have hspec_lin : ∀ a b c k : ℂ,
      spectrum ℂ (a • P + b • Q + c • R + k • (1 : Matrix n n ℂ)) =
        Set.range (fun i ↦ a * α i + b * β i + c * γ i + k) := by
    intro a b c k
    let M : Matrix n n ℂ := a • P + b • Q + c • R + k • (1 : Matrix n n ℂ)
    let M' : Matrix (Fin d) (Fin d) ℂ := rEquiv M
    have hM'_eq : M' = a • P' + b • Q' + c • R' + k • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext x y
      by_cases hxy : x = y <;> simp [M, M', rEquiv, P', Q', R', hxy, e.symm.injective.eq_iff]
    have hconj : star U * M' * U =
        a • (star U * P' * U) + b • (star U * Q' * U) + c • (star U * R' * U) +
          k • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [hM'_eq]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      rw [hU_mul]
    have hTM : (star U * M' * U).IsUpperTriangular := by
      rw [hconj]
      exact (((isUpperTriangular_smul a hTP).add (isUpperTriangular_smul b hTQ)).add
        (isUpperTriangular_smul c hTR)).add (isUpperTriangular_smul k isUpperTriangular_one)
    have hchar := Matrix.charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular hU hTM
    ext z
    have hzM : z ∈ spectrum ℂ M ↔ M'.charpoly.eval z = 0 := by
      rw [← spectrum_reindex_eq e M, Matrix.mem_spectrum_iff_charpoly_eval_eq_zero]
      rfl
    rw [hzM, hchar, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, Set.mem_range]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨e.symm j, ?_⟩
      have hdiag : (star U * M' * U) j j =
          a * α (e.symm j) + b * β (e.symm j) + c * γ (e.symm j) + k := by
        rw [hconj]
        simp [α, β, γ]
      rw [← hdiag]
      exact (sub_eq_zero.mp hj).symm
    · rintro ⟨i, rfl⟩
      refine ⟨e i, ?_⟩
      have hdiag : (star U * M' * U) (e i) (e i) = a * α i + b * β i + c * γ i + k := by
        rw [hconj]
        simp [α, β, γ]
      rw [hdiag, sub_self]
  refine ⟨α, β, γ, ?_, ?_, ?_, hspec_lin⟩
  · simpa using hspec_lin 1 0 0 0
  · simpa using hspec_lin 0 1 0 0
  · simpa using hspec_lin 0 0 1 0

/-- The sum of two commuting positive stable matrices is positive stable. -/
theorem isPositiveStable_add_of_commute {P Q : Matrix n n ℂ} (hPQ : Commute P Q)
    (hP : IsPositiveStable P) (hQ : IsPositiveStable Q) :
    IsPositiveStable (P + Q) := by
  obtain ⟨α, β, _, hα, hβ, _, hlin⟩ :=
    exists_diag_of_commute_triple hPQ (Commute.zero_right P) (Commute.zero_right Q)
  rw [isPositiveStable_def]
  intro z hz
  have h1 : z ∈ spectrum ℂ ((1 : ℂ) • P + (1 : ℂ) • Q + (0 : ℂ) • (0 : Matrix n n ℂ) +
      (0 : ℂ) • (1 : Matrix n n ℂ)) := by
    simpa using hz
  rw [hlin 1 1 0 0] at h1
  obtain ⟨i, rfl⟩ := h1
  have hαi : α i ∈ spectrum ℂ P := hα.symm ▸ Set.mem_range_self i
  have hβi : β i ∈ spectrum ℂ Q := hβ.symm ▸ Set.mem_range_self i
  have hpos := add_pos ((isPositiveStable_def P).mp hP (α i) hαi)
    ((isPositiveStable_def Q).mp hQ (β i) hβi)
  simpa using hpos

end CommutingSpectralMapping

section SpectralIdempotents

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma commute_aeval_of_commute {A B : Matrix n n ℂ} (hBA : Commute B A) (p : ℂ[X]) :
    Commute B (Polynomial.aeval A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (hBA.pow_right k).smul_right a

private lemma commute_inv_of_commute {A B : Matrix n n ℂ} (hA : IsUnit A)
    (hBA : Commute B A) : Commute B A⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hL : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hR : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  rw [commute_iff_eq]
  calc B * A⁻¹ = (A⁻¹ * A) * (B * A⁻¹) := by rw [hL, one_mul]
    _ = A⁻¹ * (A * B) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * (B * A) * A⁻¹ := by rw [hBA.eq]
    _ = A⁻¹ * B * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * B := by rw [hR, mul_one]

/-- Single-matrix spectral decomposition via polynomial Chinese Remainder Theorem on `A.charpoly`:
produces idempotent projectors `E μ` (`μ ∈ S = spectrum ℂ A`) summing to `1`, pairwise
orthogonal, commuting with every matrix commuting with `A`, and annihilating `(A - μ • 1) ^ d`. -/
theorem exists_spectral_idempotents (A : Matrix n n ℂ) :
    ∃ (S : Finset ℂ) (E : ℂ → Matrix n n ℂ) (d : ℕ),
      1 ≤ d ∧
      (∀ μ ∈ S, μ ∈ spectrum ℂ A) ∧
      (∀ μ ∈ spectrum ℂ A, μ ∈ S) ∧
      (∑ μ ∈ S, E μ = 1) ∧
      (∀ μ ∈ S, E μ * E μ = E μ) ∧
      (∀ μ ∈ S, ∀ ν ∈ S, μ ≠ ν → E μ * E ν = 0) ∧
      (∀ μ ∈ S, (A - μ • (1 : Matrix n n ℂ)) ^ d * E μ = 0) ∧
      (∀ B : Matrix n n ℂ, Commute B A → ∀ μ ∈ S, Commute B (E μ)) := by
  let p : ℂ[X] := A.charpoly
  have hp_monic : p.Monic := Matrix.charpoly_monic A
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  have hp_splits : p.Splits := IsAlgClosed.splits p
  let S : Finset ℂ := p.roots.toFinset
  have hS_iff : ∀ μ : ℂ, μ ∈ S ↔ μ ∈ spectrum ℂ A := fun μ ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def,
      ← Matrix.mem_spectrum_iff_charpoly_eval_eq_zero]
  have hp_prod : p = ∏ μ ∈ S, (X - C μ) ^ (p.roots.count μ) := by
    have h1 := hp_splits.eq_prod_roots_of_monic hp_monic
    rw [Finset.prod_multiset_map_count p.roots (fun a : ℂ ↦ X - C a)] at h1
    exact h1
  let f : ℂ → ℂ[X] := fun μ ↦ (X - C μ) ^ (p.roots.count μ)
  let g : ℂ → ℂ[X] := fun μ ↦ ∏ ν ∈ S.erase μ, f ν
  have hfg : ∀ μ ∈ S, f μ * g μ = p := fun μ hμ ↦ by
    rw [hp_prod, Finset.mul_prod_erase S f hμ]
  have hlin_cop : ∀ {μ ν : ℂ}, μ ≠ ν → IsCoprime (X - C μ) (X - C ν) := fun {μ ν} hμν ↦ by
    refine ⟨C (ν - μ)⁻¹, -C (ν - μ)⁻¹, ?_⟩
    have hne : ν - μ ≠ 0 := sub_ne_zero.mpr hμν.symm
    have h1 : C (ν - μ)⁻¹ * (X - C μ) + -C (ν - μ)⁻¹ * (X - C ν) =
        C ((ν - μ)⁻¹ * (ν - μ)) := by
      rw [map_mul, map_sub]; ring
    rw [h1, inv_mul_cancel₀ hne, map_one]
  have hf_cop : ∀ μ ∈ S, ∀ ν ∈ S, μ ≠ ν → IsCoprime (f μ) (f ν) := fun μ _ ν _ hμν ↦
    (hlin_cop hμν).pow
  have hfg_cop : ∀ μ ∈ S, IsCoprime (f μ) (g μ) := fun μ hμ ↦
    IsCoprime.prod_right fun ν hν ↦
      hf_cop μ hμ ν (Finset.mem_of_mem_erase hν) (Finset.ne_of_mem_erase hν).symm
  have hbez : ∀ μ : ℂ, ∃ uv : ℂ[X] × ℂ[X],
      μ ∈ S → uv.1 * f μ + uv.2 * g μ = 1 := fun μ ↦ by
    by_cases hμ : μ ∈ S
    · obtain ⟨u, v, huv⟩ := hfg_cop μ hμ
      exact ⟨(u, v), fun _ ↦ huv⟩
    · exact ⟨(0, 0), fun h ↦ absurd h hμ⟩
  let u : ℂ → ℂ[X] := fun μ ↦ (hbez μ).choose.1
  let v : ℂ → ℂ[X] := fun μ ↦ (hbez μ).choose.2
  have huv_eq : ∀ μ ∈ S, u μ * f μ + v μ * g μ = 1 := fun μ hμ ↦ (hbez μ).choose_spec hμ
  let e : ℂ → ℂ[X] := fun μ ↦ v μ * g μ
  let E : ℂ → Matrix n n ℂ := fun μ ↦ if μ ∈ S then Polynomial.aeval A (e μ) else 0
  let d : ℕ := Fintype.card n + 1
  have haeval_p : Polynomial.aeval A p = 0 := Matrix.aeval_self_charpoly A
  have hdvd_zero : ∀ q : ℂ[X], p ∣ q → Polynomial.aeval A q = 0 := by
    rintro q ⟨k, rfl⟩
    rw [map_mul, haeval_p, zero_mul]
  refine ⟨S, E, d, by omega, fun μ hμ ↦ (hS_iff μ).mp hμ, fun μ hμ ↦ (hS_iff μ).mpr hμ,
    ?_, ?_, ?_, ?_, ?_⟩
  · have hpair : (S : Set ℂ).Pairwise fun μ ν ↦ IsCoprime (f μ) (f ν) :=
      fun μ hμ ν hν hμν ↦ hf_cop μ hμ ν hν hμν
    have hdvd_all : ∀ ν ∈ S, f ν ∣ (1 - ∑ μ ∈ S, e μ) := fun ν hν ↦ by
      have hsplit : 1 - ∑ μ ∈ S, e μ = u ν * f ν - ∑ μ ∈ S.erase ν, e μ := by
        rw [← huv_eq ν hν, ← Finset.add_sum_erase S e hν]
        dsimp only [e]
        ring
      rw [hsplit]
      refine dvd_sub ⟨u ν, mul_comm _ _⟩ (Finset.dvd_sum fun μ hμ ↦ ?_)
      have hν_in : ν ∈ S.erase μ := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hμ).symm, hν⟩
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f hν_in) (v μ)
    have hp_dvd : p ∣ (1 - ∑ μ ∈ S, e μ) := by
      rw [hp_prod]
      exact Finset.prod_dvd_of_coprime hpair hdvd_all
    have hzero := hdvd_zero _ hp_dvd
    rw [map_sub, map_one, map_sum, sub_eq_zero] at hzero
    have hsum_E : ∑ μ ∈ S, E μ = ∑ μ ∈ S, Polynomial.aeval A (e μ) :=
      Finset.sum_congr rfl fun μ hμ ↦ by simp [E, hμ]
    rw [hsum_E, ← hzero]
  · intro μ hμ
    have hEμ : E μ = Polynomial.aeval A (e μ) := by simp [E, hμ]
    have hp_dvd : p ∣ (e μ * (1 - e μ)) := by
      have hid : e μ * (1 - e μ) = (v μ * u μ) * (f μ * g μ) := by
        calc e μ * (1 - e μ) = (v μ * g μ) * (1 - v μ * g μ) := rfl
          _ = (v μ * g μ) * (u μ * f μ) := by rw [← huv_eq μ hμ]; ring
          _ = (v μ * u μ) * (f μ * g μ) := by ring
      rw [hid, hfg μ hμ]
      exact dvd_mul_left p _
    have hzero := hdvd_zero _ hp_dvd
    rw [map_mul, map_sub, map_one, ← hEμ, mul_sub, mul_one, sub_eq_zero] at hzero
    exact hzero.symm
  · intro μ hμ ν hν hμν
    have hEμ : E μ = Polynomial.aeval A (e μ) := by simp [E, hμ]
    have hEν : E ν = Polynomial.aeval A (e ν) := by simp [E, hν]
    have hp_dvd : p ∣ e μ * e ν := by
      have hfν : f ν ∣ g μ := Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨hμν.symm, hν⟩)
      have h1 : p ∣ f ν * g ν := by rw [hfg ν hν]
      have h2 : f ν * g ν ∣ g μ * g ν := mul_dvd_mul_right hfν (g ν)
      have h3 : g μ * g ν ∣ e μ * e ν := by
        refine ⟨v μ * v ν, ?_⟩
        dsimp only [e]; ring
      exact h1.trans (h2.trans h3)
    have hzero := hdvd_zero _ hp_dvd
    rw [map_mul, ← hEμ, ← hEν] at hzero
    exact hzero
  · intro μ hμ
    have hEμ : E μ = Polynomial.aeval A (e μ) := by simp [E, hμ]
    have hcount_le : p.roots.count μ ≤ d := by
      have hc1 : p.roots.count μ ≤ p.roots.card := Multiset.count_le_card _ _
      have hc2 : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
      have hc3 : p.natDegree = Fintype.card n := Matrix.charpoly_natDegree_eq_dim A
      omega
    have hp_dvd : p ∣ ((X - C μ) ^ d * e μ) := by
      have hf_dvd : f μ ∣ (X - C μ) ^ d := pow_dvd_pow (X - C μ) hcount_le
      obtain ⟨q, hq⟩ := hf_dvd
      refine ⟨q * v μ, ?_⟩
      calc (X - C μ) ^ d * e μ = (f μ * q) * (v μ * g μ) := by rw [hq]
        _ = (q * v μ) * (f μ * g μ) := by ring
        _ = (q * v μ) * p := by rw [hfg μ hμ]
        _ = p * (q * v μ) := mul_comm _ _
    have hzero := hdvd_zero _ hp_dvd
    rw [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, ← hEμ] at hzero
    exact hzero
  · intro B hBA μ hμ
    dsimp only [E]
    simp only [hμ, ↓reduceIte]
    exact commute_aeval_of_commute hBA (e μ)

private lemma pow_add_mul_eq_zero_of_commute {X Y E : Matrix n n ℂ} {d₁ d₂ : ℕ}
    (hXY : Commute X Y) (hXE : Commute X E) (hYE : Commute Y E)
    (hX : X ^ d₁ * E = 0) (hY : Y ^ d₂ * E = 0) :
    (X + Y) ^ (d₁ + d₂) * E = 0 := by
  have hpow := hXY.add_pow (d₁ + d₂)
  rw [hpow, Finset.sum_mul]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_le : k ≤ d₁ + d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsmul : ((X ^ k * Y ^ (d₁ + d₂ - k)) * ((d₁ + d₂).choose k : Matrix n n ℂ)) * E =
      ((d₁ + d₂).choose k : ℂ) • ((X ^ k * Y ^ (d₁ + d₂ - k)) * E) := by
    rw [← nsmul_eq_mul', smul_mul_assoc, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hsmul]
  suffices hterm : (X ^ k * Y ^ (d₁ + d₂ - k)) * E = 0 by rw [hterm, smul_zero]
  by_cases hkd : d₁ ≤ k
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hkd
    have hpowX : X ^ k = X ^ d₁ * X ^ r := by rw [hr, pow_add]
    rw [hpowX]
    have hcomm : Commute (X ^ r * Y ^ (d₁ + d₂ - k)) E :=
      (hXE.pow_left r).mul_left (hYE.pow_left _)
    calc X ^ d₁ * X ^ r * Y ^ (d₁ + d₂ - k) * E
        = X ^ d₁ * ((X ^ r * Y ^ (d₁ + d₂ - k)) * E) := by simp only [Matrix.mul_assoc]
      _ = X ^ d₁ * (E * (X ^ r * Y ^ (d₁ + d₂ - k))) := by rw [hcomm.eq]
      _ = (X ^ d₁ * E) * (X ^ r * Y ^ (d₁ + d₂ - k)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hX, zero_mul]
  · have hk2 : d₂ ≤ d₁ + d₂ - k := by omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk2
    rw [hr, pow_add]
    calc X ^ k * (Y ^ d₂ * Y ^ r) * E
        = X ^ k * Y ^ d₂ * (Y ^ r * E) := by simp only [Matrix.mul_assoc]
      _ = X ^ k * Y ^ d₂ * (E * Y ^ r) := by rw [(hYE.pow_left r).eq]
      _ = X ^ k * (Y ^ d₂ * E) * Y ^ r := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hY, mul_zero, zero_mul]

/-- Joint spectral projections for a pairwise commuting triple `(P, Q, R)`: a finite family of
pairwise orthogonal idempotents `E t` (`t = (λ, μ, ν) ∈ T`) summing to `1` such that every
linear combination `a • P + b • Q + c • R + k • 1` has `(L - (aλ + bμ + cν + k) • 1)^D * E t = 0`,
and whenever `E t ≠ 0`, `aλ + bμ + cν + k ∈ spectrum ℂ L`. -/
theorem exists_joint_spectral_idempotents {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R) :
    ∃ (T : Finset (ℂ × ℂ × ℂ)) (E : ℂ × ℂ × ℂ → Matrix n n ℂ) (D : ℕ),
      1 ≤ D ∧
      (∀ t ∈ T, t.1 ∈ spectrum ℂ P ∧ t.2.1 ∈ spectrum ℂ Q ∧ t.2.2 ∈ spectrum ℂ R) ∧
      (∑ t ∈ T, E t = 1) ∧
      (∀ t ∈ T, E t * E t = E t) ∧
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → E t₁ * E t₂ = 0) ∧
      (∀ t ∈ T, Commute P (E t) ∧ Commute Q (E t) ∧ Commute R (E t)) ∧
      (∀ t ∈ T, ∀ a b c k : ℂ,
        ((a • P + b • Q + c • R + k • (1 : Matrix n n ℂ)) -
          (a * t.1 + b * t.2.1 + c * t.2.2 + k) • (1 : Matrix n n ℂ)) ^ D * E t = 0) ∧
      (∀ t ∈ T, E t ≠ 0 → ∀ a b c k : ℂ,
        a * t.1 + b * t.2.1 + c * t.2.2 + k ∈
          spectrum ℂ (a • P + b • Q + c • R + k • (1 : Matrix n n ℂ))) := by
  obtain ⟨SP, EP, dP, hdP, hSP_mem, _, hSP_sum, hEP_idem, hEP_orth, hEP_nil, hEP_comm⟩ :=
    exists_spectral_idempotents P
  obtain ⟨SQ, EQ, dQ, hdQ, hSQ_mem, _, hSQ_sum, hEQ_idem, hEQ_orth, hEQ_nil, hEQ_comm⟩ :=
    exists_spectral_idempotents Q
  obtain ⟨SR, ER, dR, hdR, hSR_mem, _, hSR_sum, hER_idem, hER_orth, hER_nil, hER_comm⟩ :=
    exists_spectral_idempotents R
  let T : Finset (ℂ × ℂ × ℂ) := SP ×ˢ SQ ×ˢ SR
  let E : ℂ × ℂ × ℂ → Matrix n n ℂ := fun t ↦ EP t.1 * EQ t.2.1 * ER t.2.2
  let D : ℕ := dP + dQ + dR
  have hD : 1 ≤ D := by omega
  have hEP_comm_Q : ∀ l ∈ SP, Commute Q (EP l) := fun l hl ↦
    hEP_comm Q hPQ.symm l hl
  have hEP_comm_R : ∀ l ∈ SP, Commute R (EP l) := fun l hl ↦
    hEP_comm R hPR.symm l hl
  have hEQ_comm_P : ∀ m ∈ SQ, Commute P (EQ m) := fun m hm ↦
    hEQ_comm P hPQ m hm
  have hEQ_comm_R : ∀ m ∈ SQ, Commute R (EQ m) := fun m hm ↦
    hEQ_comm R hQR.symm m hm
  have hER_comm_P : ∀ r ∈ SR, Commute P (ER r) := fun r hr ↦
    hER_comm P hPR r hr
  have hER_comm_Q : ∀ r ∈ SR, Commute Q (ER r) := fun r hr ↦
    hER_comm Q hQR r hr
  have hE_comm_PQ : ∀ l ∈ SP, ∀ m ∈ SQ, Commute (EP l) (EQ m) := fun l hl m hm ↦
    (hEP_comm (EQ m) (hEQ_comm_P m hm).symm l hl).symm
  have hE_comm_PR : ∀ l ∈ SP, ∀ r ∈ SR, Commute (EP l) (ER r) := fun l hl r hr ↦
    (hEP_comm (ER r) (hER_comm_P r hr).symm l hl).symm
  have hE_comm_QR : ∀ m ∈ SQ, ∀ r ∈ SR, Commute (EQ m) (ER r) := fun m hm r hr ↦
    (hEQ_comm (ER r) (hER_comm_Q r hr).symm m hm).symm
  have hcomm_tri : ∀ t ∈ T, Commute P (E t) ∧ Commute Q (E t) ∧ Commute R (E t) := by
    intro t ht
    obtain ⟨hl, hm⟩ := Finset.mem_product.mp ht
    obtain ⟨hm', hr'⟩ := Finset.mem_product.mp hm
    refine ⟨?_, ?_, ?_⟩
    · exact ((hEP_comm P (Commute.refl P) t.1 hl).mul_right (hEQ_comm_P t.2.1 hm')).mul_right
        (hER_comm_P t.2.2 hr')
    · exact ((hEP_comm_Q t.1 hl).mul_right (hEQ_comm Q (Commute.refl Q) t.2.1 hm')).mul_right
        (hER_comm_Q t.2.2 hr')
    · exact ((hEP_comm_R t.1 hl).mul_right (hEQ_comm_R t.2.1 hm')).mul_right
        (hER_comm R (Commute.refl R) t.2.2 hr')
  have hE_idem : ∀ t ∈ T, E t * E t = E t := by
    intro t ht
    obtain ⟨hl, hm⟩ := Finset.mem_product.mp ht
    obtain ⟨hm, hr⟩ := Finset.mem_product.mp hm
    let A := EP t.1
    let B := EQ t.2.1
    let C := ER t.2.2
    have hAB : Commute A B := hE_comm_PQ t.1 hl t.2.1 hm
    have hAC : Commute A C := hE_comm_PR t.1 hl t.2.2 hr
    have hBC : Commute B C := hE_comm_QR t.2.1 hm t.2.2 hr
    calc (A * B * C) * (A * B * C)
        = A * (B * (C * A) * B) * C := by simp only [Matrix.mul_assoc]
      _ = A * (B * (A * C) * B) * C := by rw [hAC.eq]
      _ = A * (B * A * C * B) * C := by simp only [Matrix.mul_assoc]
      _ = A * ((A * B) * (B * C)) * C := by rw [hAB.eq, hBC.eq]; simp only [Matrix.mul_assoc]
      _ = (A * A) * (B * B) * (C * C) := by simp only [Matrix.mul_assoc]
      _ = A * B * C := by rw [hEP_idem t.1 hl, hEQ_idem t.2.1 hm, hER_idem t.2.2 hr]
  have hnil : ∀ t ∈ T, ∀ a b c k : ℂ,
      ((a • P + b • Q + c • R + k • (1 : Matrix n n ℂ)) -
        (a * t.1 + b * t.2.1 + c * t.2.2 + k) • (1 : Matrix n n ℂ)) ^ D * E t = 0 := by
    intro t ht a b c k
    obtain ⟨hl, hm⟩ := Finset.mem_product.mp ht
    obtain ⟨hm, hr⟩ := Finset.mem_product.mp hm
    let X : Matrix n n ℂ := a • (P - t.1 • 1)
    let Y : Matrix n n ℂ := b • (Q - t.2.1 • 1)
    let Z : Matrix n n ℂ := c • (R - t.2.2 • 1)
    have hlin_eq : (a • P + b • Q + c • R + k • (1 : Matrix n n ℂ)) -
        (a * t.1 + b * t.2.1 + c * t.2.2 + k) • (1 : Matrix n n ℂ) = X + Y + Z := by
      simp only [X, Y, Z, smul_sub, smul_smul, add_smul]
      abel
    rw [hlin_eq]
    have hPX : Commute P (P - t.1 • 1) :=
      (Commute.refl P).sub_right ((Commute.one_right P).smul_right _)
    have hX_comm_Y : Commute X Y := by
      refine Commute.smul_left (Commute.smul_right ?_ b) a
      exact (hPQ.sub_right ((Commute.one_right P).smul_right _)).sub_left
        ((Commute.one_left Q).smul_left _ |>.sub_right
          (((Commute.one_right (1 : Matrix n n ℂ)).smul_left _).smul_right _))
    have hX_comm_Z : Commute X Z := by
      refine Commute.smul_left (Commute.smul_right ?_ c) a
      exact (hPR.sub_right ((Commute.one_right P).smul_right _)).sub_left
        ((Commute.one_left R).smul_left _ |>.sub_right
          (((Commute.one_right (1 : Matrix n n ℂ)).smul_left _).smul_right _))
    have hY_comm_Z : Commute Y Z := by
      refine Commute.smul_left (Commute.smul_right ?_ c) b
      exact (hQR.sub_right ((Commute.one_right Q).smul_right _)).sub_left
        ((Commute.one_left R).smul_left _ |>.sub_right
          (((Commute.one_right (1 : Matrix n n ℂ)).smul_left _).smul_right _))
    have hXE : Commute X (E t) :=
      ((hcomm_tri t ht).1.sub_left ((Commute.one_left (E t)).smul_left _)).smul_left a
    have hYE : Commute Y (E t) :=
      ((hcomm_tri t ht).2.1.sub_left ((Commute.one_left (E t)).smul_left _)).smul_left b
    have hZE : Commute Z (E t) :=
      ((hcomm_tri t ht).2.2.sub_left ((Commute.one_left (E t)).smul_left _)).smul_left c
    have hX_nil : X ^ dP * E t = 0 := by
      dsimp only [X, E]
      rw [smul_pow, smul_mul_assoc]
      simp only [← Matrix.mul_assoc]
      rw [hEP_nil t.1 hl, zero_mul, zero_mul, smul_zero]
    have hY_nil : Y ^ dQ * E t = 0 := by
      dsimp only [Y, E]
      have hcomm1 : Commute (Q - t.2.1 • 1) (EP t.1) :=
        (hEP_comm_Q t.1 hl).sub_left ((Commute.one_left _).smul_left _)
      rw [smul_pow, smul_mul_assoc]
      have hid : (Q - t.2.1 • 1) ^ dQ * (EP t.1 * EQ t.2.1 * ER t.2.2) =
          EP t.1 * ((Q - t.2.1 • 1) ^ dQ * EQ t.2.1) * ER t.2.2 := by
        calc (Q - t.2.1 • 1) ^ dQ * (EP t.1 * EQ t.2.1 * ER t.2.2)
            = ((Q - t.2.1 • 1) ^ dQ * EP t.1) * EQ t.2.1 * ER t.2.2 := by
              simp only [Matrix.mul_assoc]
          _ = (EP t.1 * (Q - t.2.1 • 1) ^ dQ) * EQ t.2.1 * ER t.2.2 := by
              rw [(hcomm1.pow_left dQ).eq]
          _ = EP t.1 * ((Q - t.2.1 • 1) ^ dQ * EQ t.2.1) * ER t.2.2 := by
              simp only [Matrix.mul_assoc]
      rw [hid, hEQ_nil t.2.1 hm, mul_zero, zero_mul, smul_zero]
    have hZ_nil : Z ^ dR * E t = 0 := by
      dsimp only [Z, E]
      have hcomm1 : Commute (R - t.2.2 • 1) (EP t.1 * EQ t.2.1) :=
        ((hEP_comm_R t.1 hl).sub_left ((Commute.one_left _).smul_left _)).mul_right
          ((hEQ_comm_R t.2.1 hm).sub_left ((Commute.one_left _).smul_left _))
      have hcomm1' : Commute ((R - t.2.2 • 1) ^ dR) (EP t.1 * EQ t.2.1) := hcomm1.pow_left dR
      rw [smul_pow, smul_mul_assoc, ← Matrix.mul_assoc, hcomm1'.eq, Matrix.mul_assoc,
        hER_nil t.2.2 hr, mul_zero, smul_zero]
    have hXY_nil := pow_add_mul_eq_zero_of_commute hX_comm_Y hXE hYE hX_nil hY_nil
    exact pow_add_mul_eq_zero_of_commute (hX_comm_Z.add_left hY_comm_Z) (hXE.add_left hYE) hZE
      hXY_nil hZ_nil
  refine ⟨T, E, D, hD, ?_, ?_, hE_idem, ?_, hcomm_tri, hnil, ?_⟩
  · intro t ht
    obtain ⟨hl, hm⟩ := Finset.mem_product.mp ht
    obtain ⟨hm, hr⟩ := Finset.mem_product.mp hm
    exact ⟨hSP_mem t.1 hl, hSQ_mem t.2.1 hm, hSR_mem t.2.2 hr⟩
  · calc ∑ t ∈ T, E t
        = ∑ l ∈ SP, ∑ x ∈ SQ ×ˢ SR, EP l * EQ x.1 * ER x.2 := by
          rw [Finset.sum_product]
      _ = ∑ l ∈ SP, ∑ m ∈ SQ, ∑ r ∈ SR, EP l * EQ m * ER r := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_product]
      _ = ∑ l ∈ SP, ∑ m ∈ SQ, (EP l * EQ m) * ∑ r ∈ SR, ER r := by
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← Finset.mul_sum]
      _ = ∑ l ∈ SP, (EP l * ∑ m ∈ SQ, EQ m) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp_rw [hSR_sum, mul_one, ← Finset.mul_sum]
      _ = (∑ l ∈ SP, EP l) := by
          refine Finset.sum_congr rfl fun l _ ↦ by rw [hSQ_sum, mul_one]
      _ = 1 := hSP_sum
  · intro t₁ ht₁ t₂ ht₂ hne
    obtain ⟨hl₁, hm₁⟩ := Finset.mem_product.mp ht₁
    obtain ⟨hm₁, hr₁⟩ := Finset.mem_product.mp hm₁
    obtain ⟨hl₂, hm₂⟩ := Finset.mem_product.mp ht₂
    obtain ⟨hm₂, hr₂⟩ := Finset.mem_product.mp hm₂
    let A₁ := EP t₁.1; let B₁ := EQ t₁.2.1; let C₁ := ER t₁.2.2
    let A₂ := EP t₂.1; let B₂ := EQ t₂.2.1; let C₂ := ER t₂.2.2
    have hperm : (A₁ * B₁ * C₁) * (A₂ * B₂ * C₂) = (A₁ * A₂) * (B₁ * B₂) * (C₁ * C₂) := by
      have hC₁B₂ := (hE_comm_QR t₂.2.1 hm₂ t₁.2.2 hr₁).symm
      have hA₂B₁ := (hE_comm_PQ t₂.1 hl₂ t₁.2.1 hm₁).symm
      have hC₁A₂' := (hE_comm_PR t₂.1 hl₂ t₁.2.2 hr₁).symm
      calc (A₁ * B₁ * C₁) * (A₂ * B₂ * C₂)
          = A₁ * B₁ * (C₁ * A₂) * B₂ * C₂ := by simp only [Matrix.mul_assoc]
        _ = A₁ * B₁ * (A₂ * C₁) * B₂ * C₂ := by rw [hC₁A₂'.eq]
        _ = A₁ * (B₁ * A₂) * (C₁ * B₂) * C₂ := by simp only [Matrix.mul_assoc]
        _ = A₁ * (A₂ * B₁) * (B₂ * C₁) * C₂ := by rw [hA₂B₁.eq, hC₁B₂.eq]
        _ = (A₁ * A₂) * (B₁ * B₂) * (C₁ * C₂) := by simp only [Matrix.mul_assoc]
    change (A₁ * B₁ * C₁) * (A₂ * B₂ * C₂) = 0
    rw [hperm]
    by_cases h1 : t₁.1 = t₂.1
    · by_cases h2 : t₁.2.1 = t₂.2.1
      · have h3 : t₁.2.2 ≠ t₂.2.2 := fun h3 ↦ hne (Prod.ext h1 (Prod.ext h2 h3))
        rw [hER_orth t₁.2.2 hr₁ t₂.2.2 hr₂ h3, mul_zero]
      · rw [hEQ_orth t₁.2.1 hm₁ t₂.2.1 hm₂ h2, mul_zero, zero_mul]
    · rw [hEP_orth t₁.1 hl₁ t₂.1 hl₂ h1, zero_mul, zero_mul]
  · intro t ht hEt a b c k
    let L := a • P + b • Q + c • R + k • (1 : Matrix n n ℂ)
    let w := a * t.1 + b * t.2.1 + c * t.2.2 + k
    have hpow := hnil t ht a b c k
    by_contra hw
    rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hw
    have hu : IsUnit (L - w • (1 : Matrix n n ℂ)) := by
      simpa only [neg_sub] using hw.neg
    obtain ⟨u, hu_eq⟩ := hu.pow D
    have hzero : E t = 0 := by
      calc E t = ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * ((u : Matrix n n ℂ) * E t) := by
            rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
        _ = ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
              ((L - w • (1 : Matrix n n ℂ)) ^ D * E t) := by
            rw [hu_eq]
        _ = 0 := by rw [hpow, mul_zero]
    exact hEt hzero

end SpectralIdempotents

section UniformScalarPochhammer

/-- Uniform bound on scalar Pochhammer ratios `(s)_m / m!` for `s` in a compact set `K`
satisfying `s.re ≤ M_re`. -/
theorem norm_ascPochhammer_div_factorial_uniform {K : Set ℂ} (hK : IsCompact K) (M_re : ℝ)
    (hre : ∀ s ∈ K, s.re ≤ M_re) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ K, ∀ m : ℕ,
      ‖(ascPochhammer ℂ m).eval s / (m.factorial : ℂ)‖ ≤ C * (m + 1 : ℝ) ^ (M_re - 1) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ hs ↦ hs.elim⟩
  obtain ⟨M₀, hM₀⟩ := hK.isBounded.subset_closedBall 0
  let M : ℝ := max 1 M₀
  have hs_le : ∀ s ∈ K, ‖s - 1‖ ≤ M + 1 := fun s hs ↦
    (norm_sub_le s 1).trans (by
      have hsM : ‖s‖ ≤ M := (mem_closedBall_zero_iff.mp (hM₀ hs)).trans (le_max_right 1 M₀)
      rw [norm_one]; linarith)
  let k₀ : ℕ := Nat.ceil (M + 1) + 1
  let coeff : ℂ → ℕ → ℂ := fun s m ↦ (ascPochhammer ℂ m).eval s / (m.factorial : ℂ)
  have hstep : ∀ s : ℂ, ∀ k : ℕ, coeff s (k + 1) = coeff s k * (1 + (s - 1) / (k + 1 : ℂ)) :=
    fun s k ↦ by
      dsimp only [coeff]
      rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
      have hk1 : (k + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero k
      field_simp [hk1, Nat.cast_ne_zero.mpr k.factorial_ne_zero]
      push_cast; ring
  let E_err : ℝ := (M + 1) ^ 2 / 2
  have hprod_ge : ∀ s ∈ K, ∀ m : ℕ, k₀ ≤ m →
      ‖coeff s m‖ ≤ ‖coeff s k₀‖ *
        Real.exp ((M_re - 1) * (∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ)⁻¹)) +
          E_err * ∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ) ^ 2)⁻¹) := by
    intro s hs m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, hstep s (k₀ + d), norm_mul]
      have hfac := norm_one_add_le_exp ((s - 1) / ((k₀ + d : ℕ) + 1 : ℂ))
      have hre_step : ((s - 1) / ((k₀ + d : ℕ) + 1 : ℂ)).re ≤
          (M_re - 1) * ((k₀ + d : ℕ) + 1 : ℝ)⁻¹ := by
        have hcast : ((k₀ + d : ℕ) + 1 : ℂ) = (((k₀ + d : ℕ) + 1 : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal, Complex.sub_re,
          Complex.one_re]
        exact mul_le_mul_of_nonneg_right (sub_le_sub_right (hre s hs) 1) (by positivity)
      have hnsq_step : ‖(s - 1) / ((k₀ + d : ℕ) + 1 : ℂ)‖ ^ 2 / 2 ≤
          E_err * (((k₀ + d : ℕ) + 1 : ℝ) ^ 2)⁻¹ := by
        have hcast : ((k₀ + d : ℕ) + 1 : ℂ) = (((k₀ + d : ℕ) + 1 : ℝ) : ℂ) := by
          push_cast; rfl
        rw [norm_div, div_pow, hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hsq : ‖s - 1‖ ^ 2 ≤ (M + 1) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hs_le s hs) 2
        dsimp only [E_err]
        have hpos : (0 : ℝ) ≤ (((k₀ + d : ℕ) + 1 : ℝ) ^ 2)⁻¹ := by positivity
        calc ‖s - 1‖ ^ 2 / ((k₀ + d : ℕ) + 1 : ℝ) ^ 2 / 2
            = (‖s - 1‖ ^ 2 / 2) * (((k₀ + d : ℕ) + 1 : ℝ) ^ 2)⁻¹ := by ring
          _ ≤ ((M + 1) ^ 2 / 2) * (((k₀ + d : ℕ) + 1 : ℝ) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq (by norm_num)) hpos
      have hfac' := hfac.trans (Real.exp_le_exp.mpr (add_le_add hre_step hnsq_step))
      have hico : Finset.Ico k₀ (k₀ + d + 1) = insert (k₀ + d) (Finset.Ico k₀ (k₀ + d)) := by
        ext x; simp [Finset.mem_Ico]
      have hnotmem : k₀ + d ∉ Finset.Ico k₀ (k₀ + d) := by simp
      calc ‖coeff s (k₀ + d)‖ * ‖1 + (s - 1) / ((k₀ + d : ℕ) + 1 : ℂ)‖
          ≤ (‖coeff s k₀‖ * Real.exp ((M_re - 1) * ∑ k ∈ Finset.Ico k₀ (k₀ + d), ((k + 1 : ℝ)⁻¹) +
              E_err * ∑ k ∈ Finset.Ico k₀ (k₀ + d), ((k + 1 : ℝ) ^ 2)⁻¹)) *
            Real.exp ((M_re - 1) * ((k₀ + d : ℕ) + 1 : ℝ)⁻¹ +
              E_err * (((k₀ + d : ℕ) + 1 : ℝ) ^ 2)⁻¹) :=
            mul_le_mul ih hfac' (norm_nonneg _) (by positivity)
        _ = ‖coeff s k₀‖ * Real.exp ((M_re - 1) *
              ∑ k ∈ Finset.Ico k₀ (k₀ + d + 1), ((k + 1 : ℝ)⁻¹) +
              E_err * ∑ k ∈ Finset.Ico k₀ (k₀ + d + 1), ((k + 1 : ℝ) ^ 2)⁻¹) := by
            rw [mul_assoc, ← Real.exp_add, hico, Finset.sum_insert hnotmem,
              Finset.sum_insert hnotmem]
            congr 2; push_cast; ring
  have hfin_bound : ∀ m : ℕ, ∃ C_m : ℝ, 0 < C_m ∧ ∀ s ∈ K,
      ‖coeff s m‖ ≤ C_m * (m + 1 : ℝ) ^ (M_re - 1) := fun m ↦ by
    let g : ℂ → ℝ := fun s ↦ ‖coeff s m‖ / (m + 1 : ℝ) ^ (M_re - 1)
    have hcont : ContinuousOn g K := by
      refine ContinuousOn.div (ContinuousOn.norm ?_) continuousOn_const fun _ _ ↦
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      exact ((ascPochhammer ℂ m).continuous.div_const _).continuousOn
    obtain ⟨s₀, _, hs₀⟩ := hK.exists_isMaxOn hKne hcont
    let C_m : ℝ := max 1 (g s₀)
    refine ⟨C_m, by positivity, fun s hs ↦ ?_⟩
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mp
      ((hs₀ hs).trans (le_max_right _ _))
  have hle_k₀ : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ m ≤ k₀, ∀ s ∈ K,
      ‖coeff s m‖ ≤ C₀ * (m + 1 : ℝ) ^ (M_re - 1) := by
    induction k₀ with
    | zero =>
      obtain ⟨C₀, hC₀, hb⟩ := hfin_bound 0
      exact ⟨C₀, hC₀, fun m hm s hs ↦ Nat.le_zero.mp hm ▸ hb s hs⟩
    | succ N ih =>
      obtain ⟨C₁, hC₁, hb₁⟩ := ih
      obtain ⟨C₂, hC₂, hb₂⟩ := hfin_bound (N + 1)
      refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun m hm s hs ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hm with hlt | rfl
      · exact (hb₁ m (Nat.lt_succ_iff.mp hlt) s hs).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))
      · exact (hb₂ s hs).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))
  obtain ⟨C₀, hC₀pos, hfin⟩ := hle_k₀
  have hs_sum : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2)⁻¹) := by
    have hp := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    simpa [one_div] using (summable_nat_add_iff 1).mpr hp
  let S₂ : ℝ := ∑' k : ℕ, ((k + 1 : ℝ) ^ 2)⁻¹
  let H₀ : ℝ := ∑ k ∈ Finset.range k₀, ((k + 1 : ℝ)⁻¹)
  let B_exp : ℝ := |M_re - 1| * (1 + H₀) + E_err * S₂
  let C_fin : ℝ := C₀ * (k₀ + 1 : ℝ) ^ (M_re - 1)
  let C : ℝ := max C₀ (C_fin * Real.exp B_exp)
  refine ⟨C, lt_of_lt_of_le hC₀pos (le_max_left _ _), fun s hs m ↦ ?_⟩
  by_cases hm : m ≤ k₀
  · exact (hfin m hm s hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))
  · have hm_ge : k₀ ≤ m := le_of_not_ge hm
    have hsplit : ∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ)⁻¹) =
        (∑ k ∈ Finset.range m, ((k + 1 : ℝ)⁻¹)) - H₀ := by
      have hu : Finset.range k₀ ∪ Finset.Ico k₀ m = Finset.range m := by
        ext x; simp [Finset.mem_Ico]; omega
      have hd : Disjoint (Finset.range k₀) (Finset.Ico k₀ m) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by simp at hx1 hx2; omega
      rw [← hu, Finset.sum_union hd]; ring
    have hlog := harmonic_sub_log_bounds m
    have hH0 : 0 ≤ H₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hre_le : (M_re - 1) * (∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ)⁻¹)) ≤
        (M_re - 1) * Real.log (m + 1) + |M_re - 1| * (1 + H₀) := by
      rw [hsplit]
      rcases le_or_gt 0 (M_re - 1) with hpos | hneg
      · rw [abs_of_nonneg hpos]; nlinarith [hlog.2]
      · rw [abs_of_neg hneg]; nlinarith [hlog.1]
    have hs2_le : ∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ) ^ 2)⁻¹ ≤ S₂ :=
      hs_sum.sum_le_tsum _ fun _ _ ↦ by positivity
    have hE_nn : 0 ≤ E_err := by dsimp [E_err]; positivity
    have hrhs_exp : Real.exp ((M_re - 1) * Real.log (m + 1) + B_exp) =
        Real.exp B_exp * (m + 1 : ℝ) ^ (M_re - 1) := by
      rw [Real.exp_add, mul_comm (M_re - 1),
        ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < m + 1), mul_comm]
    have hk0_le := hfin k₀ le_rfl s hs
    calc ‖coeff s m‖
        ≤ ‖coeff s k₀‖ * Real.exp ((M_re - 1) * ∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ)⁻¹) +
            E_err * ∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ) ^ 2)⁻¹) := hprod_ge s hs m hm_ge
      _ ≤ C_fin * Real.exp ((M_re - 1) * Real.log (m + 1) + B_exp) := by
          refine mul_le_mul hk0_le (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
            (by dsimp [C_fin]; positivity)
          dsimp only [B_exp]
          nlinarith [hre_le, hs2_le, hE_nn]
      _ = (C_fin * Real.exp B_exp) * (m + 1 : ℝ) ^ (M_re - 1) := by rw [hrhs_exp]; ring
      _ ≤ C * (m + 1 : ℝ) ^ (M_re - 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)

/-- Uniform bound on reciprocal scalar Pochhammer ratios `m! / (s)_m` for `s` in a compact set
`K` avoiding non-positive integer poles and satisfying `m_re ≤ s.re`. -/
theorem norm_factorial_div_ascPochhammer_uniform {K : Set ℂ} (hK : IsCompact K) (m_re : ℝ)
    (hre : ∀ s ∈ K, m_re ≤ s.re) (hpos : ∀ s ∈ K, ∀ k : ℕ, s + (k : ℂ) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ K, ∀ m : ℕ,
      ‖(m.factorial : ℂ) / (ascPochhammer ℂ m).eval s‖ ≤ C * (m + 1 : ℝ) ^ (1 - m_re) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ hs ↦ hs.elim⟩
  obtain ⟨M₀, hM₀⟩ := hK.isBounded.subset_closedBall 0
  let M : ℝ := max 1 M₀
  have hs_le : ∀ s ∈ K, ‖s‖ ≤ M := fun s hs ↦
    (mem_closedBall_zero_iff.mp (hM₀ hs)).trans (le_max_right _ _)
  let k₀ : ℕ := Nat.ceil (2 * M + 2) + 1
  have hs_ge : ∀ s ∈ K, ∀ k : ℕ, k₀ ≤ k → ((k + 1 : ℝ) / 2) ≤ ‖s + (k : ℂ)‖ :=
    fun s hs k hk ↦ by
      have hk_ge : 2 * M + 2 ≤ (k : ℝ) := by
        have h1 : (k₀ : ℝ) ≤ k := Nat.cast_le.mpr hk
        have h2 : 2 * M + 2 ≤ Nat.ceil (2 * M + 2) := Nat.le_ceil _
        have h3 : (k₀ : ℝ) = Nat.ceil (2 * M + 2) + 1 := by dsimp [k₀]; push_cast; rfl
        linarith
      have hrev := norm_sub_norm_le (k : ℂ) (-s)
      rw [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at hrev
      have htri : (k : ℝ) - ‖s‖ ≤ ‖s + (k : ℂ)‖ := by simpa [add_comm] using hrev
      linarith [hs_le s hs]
  let ratio : ℂ → ℕ → ℂ := fun s m ↦ (m.factorial : ℂ) / (ascPochhammer ℂ m).eval s
  have hpoch_ne : ∀ s ∈ K, ∀ m : ℕ, (ascPochhammer ℂ m).eval s ≠ 0 := fun s hs m ↦ by
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, _, hk⟩
    exact hpos s hs k (by rw [hk]; ring)
  have hfin_bound : ∀ m : ℕ, ∃ C_m : ℝ, 0 < C_m ∧ ∀ s ∈ K,
      ‖ratio s m‖ ≤ C_m * (m + 1 : ℝ) ^ (1 - m_re) := fun m ↦ by
    let g : ℂ → ℝ := fun s ↦ ‖ratio s m‖ / (m + 1 : ℝ) ^ (1 - m_re)
    have hcont : ContinuousOn g K := by
      refine ContinuousOn.div (ContinuousOn.norm ?_) continuousOn_const fun _ _ ↦
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      exact continuousOn_const.div (ascPochhammer ℂ m).continuous.continuousOn
        fun s hs ↦ hpoch_ne s hs m
    obtain ⟨s₀, _, hs₀⟩ := hK.exists_isMaxOn hKne hcont
    let C_m : ℝ := max 1 (g s₀)
    refine ⟨C_m, by positivity, fun s hs ↦ ?_⟩
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mp
      ((hs₀ hs).trans (le_max_right _ _))
  have hle_k₀ : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ m ≤ k₀, ∀ s ∈ K,
      ‖ratio s m‖ ≤ C₀ * (m + 1 : ℝ) ^ (1 - m_re) := by
    induction k₀ with
    | zero =>
      obtain ⟨C₀, hC₀, hb⟩ := hfin_bound 0
      exact ⟨C₀, hC₀, fun m hm s hs ↦ Nat.le_zero.mp hm ▸ hb s hs⟩
    | succ N ih =>
      obtain ⟨C₁, hC₁, hb₁⟩ := ih
      obtain ⟨C₂, hC₂, hb₂⟩ := hfin_bound (N + 1)
      refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun m hm s hs ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hm with hlt | rfl
      · exact (hb₁ m (Nat.lt_succ_iff.mp hlt) s hs).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))
      · exact (hb₂ s hs).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))
  obtain ⟨C₀, hC₀pos, hfin⟩ := hle_k₀
  let E_err : ℝ := 2 * (1 + M) * (1 + M) + 2 * (1 + M) ^ 2
  have hstep : ∀ s ∈ K, ∀ k : ℕ, k₀ ≤ k →
      ‖1 + (1 - s) / (s + (k : ℂ))‖ ≤
        Real.exp ((1 - m_re) * (k + 1 : ℝ)⁻¹ + E_err * ((k + 1 : ℝ) ^ 2)⁻¹) := by
    intro s hs k hk
    have hfac := norm_one_add_le_exp ((1 - s) / (s + (k : ℂ)))
    have hden := hs_ge s hs k hk
    have hden_pos : (0 : ℝ) < (k + 1 : ℝ) / 2 := by positivity
    have hs1_le : ‖1 - s‖ ≤ 1 + M := by
      have hsM : ‖s‖ ≤ M := hs_le s hs
      calc ‖(1 : ℂ) - s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_sub_le _ _
        _ ≤ 1 + M := by rw [norm_one]; linarith
    have hinv_diff : ‖(s + (k : ℂ))⁻¹ - (k + 1 : ℂ)⁻¹‖ ≤
        2 * (1 + M) * ((k + 1 : ℝ) ^ 2)⁻¹ := by
      have hk1 : (k + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero k
      have hsk : s + (k : ℂ) ≠ 0 := hpos s hs k
      have heq : (s + (k : ℂ))⁻¹ - (k + 1 : ℂ)⁻¹ =
          (1 - s) / ((s + (k : ℂ)) * (k + 1 : ℂ)) := by
        field_simp [hk1, hsk]; ring
      rw [heq, norm_div, norm_mul, ← Nat.cast_add_one, Complex.norm_natCast]
      have hprod_ge : ((k + 1 : ℝ) ^ 2 / 2) ≤ ‖s + (k : ℂ)‖ * (k + 1 : ℝ) := by
        calc (k + 1 : ℝ) ^ 2 / 2 = ((k + 1 : ℝ) / 2) * (k + 1 : ℝ) := by ring
          _ ≤ ‖s + (k : ℂ)‖ * (k + 1 : ℝ) := mul_le_mul_of_nonneg_right hden (by positivity)
      calc ‖1 - s‖ / (‖s + (k : ℂ)‖ * ↑(k + 1))
          ≤ (1 + M) / ((k + 1 : ℝ) ^ 2 / 2) := by
            push_cast
            exact div_le_div₀ (by positivity) hs1_le (by positivity) hprod_ge
        _ = 2 * (1 + M) * ((k + 1 : ℝ) ^ 2)⁻¹ := by field_simp
    have hre_step : ((1 - s) / (s + (k : ℂ))).re ≤
        (1 - m_re) * (k + 1 : ℝ)⁻¹ + 2 * (1 + M) * (1 + M) * ((k + 1 : ℝ) ^ 2)⁻¹ := by
      have hsplit : (1 - s) / (s + (k : ℂ)) =
          (1 - s) * (k + 1 : ℂ)⁻¹ + (1 - s) * ((s + (k : ℂ))⁻¹ - (k + 1 : ℂ)⁻¹) := by ring
      rw [hsplit, Complex.add_re]
      have hre1 : ((1 - s) * (k + 1 : ℂ)⁻¹).re ≤ (1 - m_re) * (k + 1 : ℝ)⁻¹ := by
        have hc : (k + 1 : ℂ) = ((k + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hc, ← Complex.ofReal_inv, Complex.re_mul_ofReal, Complex.sub_re, Complex.one_re]
        exact mul_le_mul_of_nonneg_right (sub_le_sub_left (hre s hs) 1) (by positivity)
      have hre2 : ((1 - s) * ((s + (k : ℂ))⁻¹ - (k + 1 : ℂ)⁻¹)).re ≤
          2 * (1 + M) * (1 + M) * ((k + 1 : ℝ) ^ 2)⁻¹ := by
        calc ((1 - s) * ((s + (k : ℂ))⁻¹ - (k + 1 : ℂ)⁻¹)).re
            ≤ ‖(1 - s) * ((s + (k : ℂ))⁻¹ - (k + 1 : ℂ)⁻¹)‖ := Complex.re_le_norm _
          _ = ‖1 - s‖ * ‖(s + (k : ℂ))⁻¹ - (k + 1 : ℂ)⁻¹‖ := norm_mul _ _
          _ ≤ (1 + M) * (2 * (1 + M) * ((k + 1 : ℝ) ^ 2)⁻¹) :=
              mul_le_mul hs1_le hinv_diff (norm_nonneg _) (by positivity)
          _ = 2 * (1 + M) * (1 + M) * ((k + 1 : ℝ) ^ 2)⁻¹ := by ring
      linarith
    have hnsq : ‖(1 - s) / (s + (k : ℂ))‖ ^ 2 / 2 ≤
        2 * (1 + M) ^ 2 * ((k + 1 : ℝ) ^ 2)⁻¹ := by
      rw [norm_div, div_pow]
      have hsq_ge : ((k + 1 : ℝ) / 2) ^ 2 ≤ ‖s + (k : ℂ)‖ ^ 2 :=
        pow_le_pow_left₀ hden_pos.le hden 2
      have hsq_num : ‖1 - s‖ ^ 2 ≤ (1 + M) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hs1_le 2
      calc ‖1 - s‖ ^ 2 / ‖s + (k : ℂ)‖ ^ 2 / 2
          ≤ (1 + M) ^ 2 / ((k + 1 : ℝ) / 2) ^ 2 / 2 := by gcongr
        _ = 2 * (1 + M) ^ 2 * ((k + 1 : ℝ) ^ 2)⁻¹ := by field_simp
    refine hfac.trans (Real.exp_le_exp.mpr ?_)
    dsimp only [E_err]
    linarith
  have hprod_ge : ∀ s ∈ K, ∀ m : ℕ, k₀ ≤ m →
      ‖ratio s m‖ ≤ ‖ratio s k₀‖ *
        Real.exp ((1 - m_re) * ∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ)⁻¹) +
          E_err * ∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ) ^ 2)⁻¹) := by
    intro s hs m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction d with
    | zero => simp
    | succ d ih =>
      have hmul_step : ratio s (k₀ + d + 1) =
          ratio s (k₀ + d) * (1 + (1 - s) / (s + (k₀ + d : ℕ))) := by
        dsimp only [ratio]
        rw [Nat.factorial_succ, Nat.cast_mul, ascPochhammer_succ_eval]
        have hden0 : s + (k₀ + d : ℕ) ≠ 0 := hpos s hs (k₀ + d)
        field_simp [hpoch_ne s hs (k₀ + d), hden0]
        push_cast; ring
      rw [← add_assoc, hmul_step, norm_mul]
      have hfac := hstep s hs (k₀ + d) (Nat.le_add_right k₀ d)
      have hico : Finset.Ico k₀ (k₀ + d + 1) = insert (k₀ + d) (Finset.Ico k₀ (k₀ + d)) := by
        ext x; simp [Finset.mem_Ico]
      have hnotmem : k₀ + d ∉ Finset.Ico k₀ (k₀ + d) := by simp
      calc ‖ratio s (k₀ + d)‖ * ‖1 + (1 - s) / (s + ↑(k₀ + d))‖
          ≤ (‖ratio s k₀‖ * Real.exp ((1 - m_re) *
              ∑ k ∈ Finset.Ico k₀ (k₀ + d), ((k + 1 : ℝ)⁻¹) +
              E_err * ∑ k ∈ Finset.Ico k₀ (k₀ + d), ((k + 1 : ℝ) ^ 2)⁻¹)) *
            Real.exp ((1 - m_re) * ((k₀ + d : ℕ) + 1 : ℝ)⁻¹ +
              E_err * (((k₀ + d : ℕ) + 1 : ℝ) ^ 2)⁻¹) :=
            mul_le_mul ih hfac (norm_nonneg _) (by positivity)
        _ = ‖ratio s k₀‖ * Real.exp ((1 - m_re) *
              ∑ k ∈ Finset.Ico k₀ (k₀ + d + 1), ((k + 1 : ℝ)⁻¹) +
              E_err * ∑ k ∈ Finset.Ico k₀ (k₀ + d + 1), ((k + 1 : ℝ) ^ 2)⁻¹) := by
            rw [mul_assoc, ← Real.exp_add, hico, Finset.sum_insert hnotmem,
              Finset.sum_insert hnotmem]
            congr 2; push_cast; ring
  have hs_sum : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2)⁻¹) := by
    have hp := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    simpa [one_div] using (summable_nat_add_iff 1).mpr hp
  let S₂ : ℝ := ∑' k : ℕ, ((k + 1 : ℝ) ^ 2)⁻¹
  let H₀ : ℝ := ∑ k ∈ Finset.range k₀, ((k + 1 : ℝ)⁻¹)
  let B_exp : ℝ := |1 - m_re| * (1 + H₀) + E_err * S₂
  let C_fin : ℝ := C₀ * (k₀ + 1 : ℝ) ^ (1 - m_re)
  let C : ℝ := max C₀ (C_fin * Real.exp B_exp)
  refine ⟨C, lt_of_lt_of_le hC₀pos (le_max_left _ _), fun s hs m ↦ ?_⟩
  by_cases hm : m ≤ k₀
  · exact (hfin m hm s hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))
  · have hm_ge : k₀ ≤ m := le_of_not_ge hm
    have hsplit : ∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ)⁻¹) =
        (∑ k ∈ Finset.range m, ((k + 1 : ℝ)⁻¹)) - H₀ := by
      have hu : Finset.range k₀ ∪ Finset.Ico k₀ m = Finset.range m := by
        ext x; simp [Finset.mem_Ico]; omega
      have hd : Disjoint (Finset.range k₀) (Finset.Ico k₀ m) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by simp at hx1 hx2; omega
      rw [← hu, Finset.sum_union hd]; ring
    have hlog := harmonic_sub_log_bounds m
    have hH0 : 0 ≤ H₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hre_le : (1 - m_re) * (∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ)⁻¹)) ≤
        (1 - m_re) * Real.log (m + 1) + |1 - m_re| * (1 + H₀) := by
      rw [hsplit]
      rcases le_or_gt 0 (1 - m_re) with hpos | hneg
      · rw [abs_of_nonneg hpos]; nlinarith [hlog.2]
      · rw [abs_of_neg hneg]; nlinarith [hlog.1]
    have hs2_le : ∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ) ^ 2)⁻¹ ≤ S₂ :=
      hs_sum.sum_le_tsum _ fun _ _ ↦ by positivity
    have hE_nn : 0 ≤ E_err := by dsimp [E_err]; positivity
    have hrhs_exp : Real.exp ((1 - m_re) * Real.log (m + 1) + B_exp) =
        Real.exp B_exp * (m + 1 : ℝ) ^ (1 - m_re) := by
      rw [Real.exp_add, mul_comm (1 - m_re),
        ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < m + 1), mul_comm]
    have hk0_le := hfin k₀ le_rfl s hs
    calc ‖ratio s m‖
        ≤ ‖ratio s k₀‖ * Real.exp ((1 - m_re) * ∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ)⁻¹) +
            E_err * ∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ) ^ 2)⁻¹) := hprod_ge s hs m hm_ge
      _ ≤ C_fin * Real.exp ((1 - m_re) * Real.log (m + 1) + B_exp) := by
          refine mul_le_mul hk0_le (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
            (by dsimp [C_fin]; positivity)
          dsimp only [B_exp]
          nlinarith [hre_le, hs2_le, hE_nn]
      _ = (C_fin * Real.exp B_exp) * (m + 1 : ℝ) ^ (1 - m_re) := by rw [hrhs_exp]; ring
      _ ≤ C * (m + 1 : ℝ) ^ (1 - m_re) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)

end UniformScalarPochhammer

section NilpotentContourBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Replace the complement of an invariant idempotent block `E` by a scalar `w • (1 - E)`. -/
def spectralBlockShift (A E : Matrix n n ℂ) (w : ℂ) : Matrix n n ℂ :=
  E * A + w • (1 - E)

/-- Unfolding lemma for `spectralBlockShift`. -/
theorem spectralBlockShift_def (A E : Matrix n n ℂ) (w : ℂ) :
    spectralBlockShift A E w = E * A + w • (1 - E) := by rw [spectralBlockShift]

/-- On the range of an idempotent `E` commuting with `A`, `spectralBlockShift A E w` agrees
with `A`. -/
theorem spectralBlockShift_mul_idem {A E : Matrix n n ℂ} {w : ℂ} (hE : E * E = E)
    (hAE : Commute A E) : spectralBlockShift A E w * E = A * E := by
  rw [spectralBlockShift_def, Matrix.add_mul, Matrix.mul_assoc, hAE.eq, ← Matrix.mul_assoc, hE,
    smul_mul_assoc, Matrix.sub_mul, Matrix.one_mul, hE, sub_self, smul_zero, add_zero, ← hAE.eq]

/-- `spectralBlockShift A E w` commutes with `E`. -/
theorem spectralBlockShift_comm_idem {A E : Matrix n n ℂ} {w : ℂ} (hE : E * E = E)
    (hAE : Commute A E) : Commute (spectralBlockShift A E w) E := by
  rw [commute_iff_eq, spectralBlockShift_mul_idem hE hAE, spectralBlockShift_def, Matrix.mul_add,
    ← Matrix.mul_assoc, hE, mul_smul_comm, Matrix.mul_sub, Matrix.mul_one, hE, sub_self, smul_zero,
    add_zero, hAE.eq]

/-- If `(A - w • 1)^d * E = 0`, then `(spectralBlockShift A E w - w • 1)^d = 0`. -/
theorem sub_smul_one_pow_spectralBlockShift_eq_zero {A E : Matrix n n ℂ} {w : ℂ} {d : ℕ}
    (hE : E * E = E) (hAE : Commute A E) (hd : 1 ≤ d)
    (hNil : (A - w • (1 : Matrix n n ℂ)) ^ d * E = 0) :
    (spectralBlockShift A E w - w • (1 : Matrix n n ℂ)) ^ d = 0 := by
  have hsub : spectralBlockShift A E w - w • (1 : Matrix n n ℂ) =
      E * (A - w • (1 : Matrix n n ℂ)) := by
    rw [spectralBlockShift_def]
    ext i j
    simp [Matrix.mul_sub]
    ring
  have hcomm : Commute E (A - w • (1 : Matrix n n ℂ)) :=
    hAE.symm.sub_right ((Commute.one_right E).smul_right w)
  have hEpow : E ^ d = E := by
    clear hNil
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
    clear hd
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, hE]
  rw [hsub, hcomm.mul_pow, hEpow, (hcomm.pow_right d).eq, hNil]

/-- Any nilpotent-block shift `A'` with `(A' - w • 1)^d = 0` has `spectrum ℂ A' ⊆ {w}`. -/
theorem spectrum_subset_singleton_of_sub_pow_eq_zero {A' : Matrix n n ℂ} {w : ℂ} {d : ℕ}
    (hpow : (A' - w • (1 : Matrix n n ℂ)) ^ d = 0) :
    spectrum ℂ A' ⊆ {w} := by
  intro z hz
  by_contra hzw
  have hzw' : z - w ≠ 0 := sub_ne_zero.mpr hzw
  have hwz' : w - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hzw)
  have hnil : IsNilpotent ((w - z)⁻¹ • (A' - w • (1 : Matrix n n ℂ))) :=
    ⟨d, by rw [smul_pow, hpow, smul_zero]⟩
  have hunit1 : IsUnit (1 + (w - z)⁻¹ • (A' - w • (1 : Matrix n n ℂ))) :=
    hnil.isUnit_one_add
  have hunit2 : IsUnit (algebraMap ℂ (Matrix n n ℂ) (z - w) *
      (1 + (w - z)⁻¹ • (A' - w • (1 : Matrix n n ℂ)))) :=
    ((isUnit_iff_ne_zero.mpr hzw').map (algebraMap ℂ (Matrix n n ℂ)).toMonoidHom).mul hunit1
  have heq : algebraMap ℂ (Matrix n n ℂ) (z - w) *
      (1 + (w - z)⁻¹ • (A' - w • (1 : Matrix n n ℂ))) =
      algebraMap ℂ (Matrix n n ℂ) z - A' := by
    have hneg1 : (z - w) * (w - z)⁻¹ = -1 := by field_simp [hwz']; ring
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_add, smul_smul, hneg1,
      neg_one_smul, Algebra.algebraMap_eq_smul_one, sub_smul]
    abel
  rw [heq] at hunit2
  exact (spectrum.mem_iff.mp hz) hunit2

/-- Spectrum inclusion for `spectralBlockShift A E w`. -/
theorem spectrum_spectralBlockShift_subset {A E : Matrix n n ℂ} {w : ℂ} {d : ℕ}
    (hE : E * E = E) (hAE : Commute A E) (hd : 1 ≤ d)
    (hNil : (A - w • (1 : Matrix n n ℂ)) ^ d * E = 0) :
    spectrum ℂ (spectralBlockShift A E w) ⊆ {w} :=
  spectrum_subset_singleton_of_sub_pow_eq_zero
    (sub_smul_one_pow_spectralBlockShift_eq_zero hE hAE hd hNil)

/-- Positive stability of `spectralBlockShift A E w` whenever `0 < w.re`. -/
theorem isPositiveStable_spectralBlockShift {A E : Matrix n n ℂ} {w : ℂ} {d : ℕ}
    (hE : E * E = E) (hAE : Commute A E) (hd : 1 ≤ d)
    (hNil : (A - w • (1 : Matrix n n ℂ)) ^ d * E = 0) (hw : 0 < w.re) :
    IsPositiveStable (spectralBlockShift A E w) := by
  rw [isPositiveStable_def]
  intro z hz
  have hzw := spectrum_spectralBlockShift_subset hE hAE hd hNil hz
  rw [Set.mem_singleton_iff] at hzw
  rwa [hzw]

private lemma aeval_spectralBlockShift_mul_idem {A E : Matrix n n ℂ} {w : ℂ} (hE : E * E = E)
    (hAE : Commute A E) (p : ℂ[X]) :
    Polynomial.aeval (spectralBlockShift A E w) p * E = Polynomial.aeval A p * E := by
  have hshift_mul := spectralBlockShift_mul_idem (w := w) hE hAE
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.add_mul, Matrix.add_mul, hp, hq]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    congr 1
    induction k with
    | zero => simp
    | succ k ih =>
      calc spectralBlockShift A E w ^ (k + 1) * E
          = spectralBlockShift A E w ^ k * (spectralBlockShift A E w * E) := by
            rw [pow_succ, Matrix.mul_assoc]
        _ = spectralBlockShift A E w ^ k * (A * E) := by rw [hshift_mul]
        _ = (spectralBlockShift A E w ^ k * E) * A := by
            rw [hAE.eq, ← Matrix.mul_assoc]
        _ = (A ^ k * E) * A := by rw [ih]
        _ = A ^ (k + 1) * E := by
            rw [Matrix.mul_assoc, ← hAE.eq, ← Matrix.mul_assoc, ← pow_succ]

/-- Pochhammer projection identity `matrixPochhammer (spectralBlockShift A E w) m * E = ...`. -/
theorem matrixPochhammer_spectralBlockShift_mul {A E : Matrix n n ℂ} {w : ℂ}
    (hE : E * E = E) (hAE : Commute A E) (m : ℕ) :
    matrixPochhammer (spectralBlockShift A E w) m * E = matrixPochhammer A m * E := by
  rw [matrixPochhammer_def, matrixPochhammer_def]
  exact aeval_spectralBlockShift_mul_idem hE hAE _

/-- Inverse Pochhammer projection identity. -/
theorem inv_matrixPochhammer_spectralBlockShift_mul {A E : Matrix n n ℂ} {w : ℂ}
    (hE : E * E = E) (hAE : Commute A E) {m : ℕ}
    (hA_u : IsUnit (matrixPochhammer A m))
    (hS_u : IsUnit (matrixPochhammer (spectralBlockShift A E w) m)) :
    (matrixPochhammer (spectralBlockShift A E w) m)⁻¹ * E =
      (matrixPochhammer A m)⁻¹ * E := by
  let S := spectralBlockShift A E w
  have hS_mul : matrixPochhammer S m * E = matrixPochhammer A m * E :=
    matrixPochhammer_spectralBlockShift_mul hE hAE m
  have hA_det : IsUnit (matrixPochhammer A m).det := (Matrix.isUnit_iff_isUnit_det _).mp hA_u
  have hS_det : IsUnit (matrixPochhammer S m).det := (Matrix.isUnit_iff_isUnit_det _).mp hS_u
  have hA_invL : (matrixPochhammer A m)⁻¹ * matrixPochhammer A m = 1 :=
    Matrix.nonsing_inv_mul _ hA_det
  have hS_invL : (matrixPochhammer S m)⁻¹ * matrixPochhammer S m = 1 :=
    Matrix.nonsing_inv_mul _ hS_det
  have hA_comm_E : Commute (matrixPochhammer A m)⁻¹ E :=
    (commute_inv_of_commute hA_u (matrixPochhammer_comm hAE.symm m)).symm
  calc (matrixPochhammer S m)⁻¹ * E
      = (matrixPochhammer S m)⁻¹ * (E * ((matrixPochhammer A m)⁻¹ * matrixPochhammer A m)) := by
        rw [hA_invL, mul_one]
    _ = (matrixPochhammer S m)⁻¹ * ((matrixPochhammer A m)⁻¹ * (matrixPochhammer A m * E)) := by
        rw [← Matrix.mul_assoc E _, hA_comm_E.symm.eq, Matrix.mul_assoc,
          (matrixPochhammer_comm hAE.symm m).eq]
    _ = (matrixPochhammer S m)⁻¹ * ((matrixPochhammer A m)⁻¹ * (matrixPochhammer S m * E)) := by
        rw [hS_mul]
    _ = ((matrixPochhammer S m)⁻¹ * matrixPochhammer S m) * ((matrixPochhammer A m)⁻¹ * E) := by
        have hSA : Commute S A := by
          dsimp only [S, spectralBlockShift]
          exact (hAE.symm.mul_left (Commute.refl A)).add_left
            (((Commute.one_left A).sub_left hAE.symm).smul_left w)
        have hcomm : Commute (matrixPochhammer S m) (matrixPochhammer A m)⁻¹ :=
          commute_inv_of_commute hA_u
            (matrixPochhammer_comm (matrixPochhammer_comm hSA.symm m).symm m)
        rw [← Matrix.mul_assoc (matrixPochhammer A m)⁻¹ (matrixPochhammer S m),
          hcomm.symm.eq, Matrix.mul_assoc, ← Matrix.mul_assoc (matrixPochhammer S m)⁻¹]
    _ = (matrixPochhammer A m)⁻¹ * E := by rw [hS_invL, one_mul]

/-- Generalized binomial projection identity
`matrixChoose (spectralBlockShift A E w) m * E = matrixChoose A m * E`. -/
theorem matrixChoose_spectralBlockShift_mul {A E : Matrix n n ℂ} {w : ℂ}
    (hE : E * E = E) (hAE : Commute A E) (m : ℕ) :
    matrixChoose (spectralBlockShift A E w) m * E = matrixChoose A m * E := by
  rw [matrixChoose_def, matrixChoose_def, smul_mul_assoc, smul_mul_assoc]
  congr 1
  exact aeval_spectralBlockShift_mul_idem hE hAE _

/-- Matrix power projection identity `matrixPow c (spectralBlockShift A E w) * E = ...`. -/
theorem matrixPow_spectralBlockShift_mul (c : ℂ) {A E : Matrix n n ℂ} {w : ℂ}
    (hE : E * E = E) (hAE : Commute A E) :
    matrixPow c (spectralBlockShift A E w) * E = matrixPow c A * E := by
  let S := spectralBlockShift A E w
  have hs_S : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • (Complex.log c • S) ^ k)
      (matrixPow c S) := by
    rw [matrixPow_def]
    simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Complex.log c • S)
  have hs_A : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • (Complex.log c • A) ^ k)
      (matrixPow c A) := by
    rw [matrixPow_def]
    simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Complex.log c • A)
  have hS_mul := hs_S.map (AddMonoidHom.mulRight E) (continuous_id.mul continuous_const)
  have hA_mul := hs_A.map (AddMonoidHom.mulRight E) (continuous_id.mul continuous_const)
  refine hS_mul.unique (hA_mul.congr_fun fun k ↦ ?_)
  dsimp only [Function.comp_def, AddMonoidHom.coe_mulRight]
  rw [smul_mul_assoc, smul_mul_assoc, smul_pow, smul_pow, smul_mul_assoc, smul_mul_assoc]
  congr 2
  have hpow := aeval_spectralBlockShift_mul_idem (w := w) hE hAE (X ^ k)
  simpa using hpow

/-- Contour operator norm estimate on an open disk `Metric.ball w ε` containing `spectrum ℂ A'`:
there exists `C > 0` depending only on `(A', w, ε)` such that `‖Matrix.holoCalc (ball w ε) φ A'‖
≤ C * M` for every holomorphic `φ` bounded by `M` on `Metric.ball w ε`. -/
theorem norm_holoCalc_ball_le_of_spectrum_subset (A' : Matrix n n ℂ) {w : ℂ} {ε : ℝ}
    (hspec : spectrum ℂ A' ⊆ Metric.ball w ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℂ), DifferentiableOn ℂ φ (Metric.ball w ε) →
      ∀ M : ℝ, 0 ≤ M → (∀ s ∈ Metric.ball w ε, ‖φ s‖ ≤ M) →
      ‖Matrix.holoCalc (Metric.ball w ε) φ A'‖ ≤ C * M := by
  let T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A'
  have hspecT : spectrum ℂ T ⊆ Metric.ball w ε := by
    rwa [show spectrum ℂ T = spectrum ℂ A' from
      AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv A']
  obtain ⟨C_cyc, hC, hnull, hw⟩ :=
    (spectrum.isCompact T).exists_cycle_windingNumber_eq_one Metric.isOpen_ball hspecT
  have hC_res : C_cyc.IsIn (resolventSet ℂ T) :=
    TauCeti.Contour.Cycle.isIn_iff.mpr fun _ hz ↦
      spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hC hz).2
  have hcont_res : ContinuousOn (_root_.resolvent T) C_cyc.trace :=
    TauCeti.Contour.Cycle.continuousOn_resolvent hC_res
  obtain ⟨MR, hMR⟩ := (TauCeti.Contour.Cycle.isCompact_trace C_cyc).exists_bound_of_continuousOn
    hcont_res
  let MR' : ℝ := max MR 0
  let L : ℝ := ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ *
    (∑ γ ∈ FreeAbelianGroup.support C_cyc,
      |(FreeAbelianGroup.coeff γ C_cyc : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖)
  let K₀ : ℝ := max 1 (L * MR')
  refine ⟨K₀, by positivity, fun φ hφ M hM_nn hφ_le ↦ ?_⟩
  let U : TopologicalSpace.Opens ℂ := ⟨Metric.ball w ε, Metric.isOpen_ball⟩
  let f : TauCeti.holomorphicFunctions U := TauCeti.HolomorphicFunctions.of U φ hφ
  have hf_le : ∀ z ∈ C_cyc.trace, ‖TauCeti.HolomorphicFunctions.extend f z‖ ≤ M := fun z hz ↦ by
    have hzU : z ∈ Metric.ball w ε := (TauCeti.Contour.Cycle.isIn_iff.mp hC hz).1
    rw [TauCeti.HolomorphicFunctions.extend_apply f ⟨z, hzU⟩,
      TauCeti.HolomorphicFunctions.of_apply]
    exact hφ_le z hzU
  have hR_le : ∀ z ∈ C_cyc.trace, ‖_root_.resolvent T z‖ ≤ MR' := fun z hz ↦
    (hMR z hz).trans (le_max_left _ _)
  have hclm := TauCeti.norm_holomorphicCalculusOn_le T U hspecT f C_cyc hC hnull hw hf_le hR_le
  rw [← Matrix.l2_opNorm_toEuclideanCLM,
    Matrix.toEuclideanCLM_holoCalc_eq Metric.isOpen_ball hspec hφ]
  have h1 : ‖TauCeti.holomorphicCalculusOn T U hspecT f‖ ≤ L * (M * MR') := by
    simpa [L, mul_assoc] using hclm
  calc ‖TauCeti.holomorphicCalculusOn T U hspecT f‖
      ≤ (L * MR') * M := h1.trans_eq (by ring)
    _ ≤ K₀ * M := mul_le_mul_of_nonneg_right (le_max_right _ _) hM_nn

/-- Polynomial growth bound for `(A')_m / m!` when `spectrum ℂ A' ⊆ {w}`: for any `ε > 0`,
`‖((m.factorial : ℂ)⁻¹) • matrixPochhammer A' m‖ ≤ C * (m + 1 : ℝ) ^ (w.re - 1 + ε)`. -/
theorem norm_matrixPochhammer_div_factorial_le_of_spectrum_singleton {A' : Matrix n n ℂ} {w : ℂ}
    (hspec : spectrum ℂ A' ⊆ {w}) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      ‖((m.factorial : ℂ)⁻¹) • matrixPochhammer A' m‖ ≤ C * (m + 1 : ℝ) ^ (w.re - 1 + ε) := by
  have hball : spectrum ℂ A' ⊆ Metric.ball w ε :=
    hspec.trans (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hε))
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := norm_holoCalc_ball_le_of_spectrum_subset A' hball
  have hre : ∀ s ∈ Metric.closedBall w ε, s.re ≤ w.re + ε := fun s hs ↦ by
    have h1 : (s - w).re ≤ ‖s - w‖ := Complex.re_le_norm _
    have h2 : ‖s - w‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
    rw [Complex.sub_re] at h1
    linarith
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    norm_ascPochhammer_div_factorial_uniform (isCompact_closedBall w ε) (w.re + ε) hre
  refine ⟨K₀ * C₁, mul_pos hK₀_pos hC₁_pos, fun m ↦ ?_⟩
  let φ : ℂ → ℂ := fun s ↦ (ascPochhammer ℂ m).eval s / (m.factorial : ℂ)
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball w ε) :=
    ((ascPochhammer ℂ m).differentiable.div_const _).differentiableOn
  have hcalc : Matrix.holoCalc (Metric.ball w ε) φ A' =
      ((m.factorial : ℂ)⁻¹) • matrixPochhammer A' m := by
    have hφ_eq : φ = fun s ↦ (m.factorial : ℂ)⁻¹ * (ascPochhammer ℂ m).eval s := by
      ext s; simp [φ, div_eq_mul_inv, mul_comm]
    rw [hφ_eq, Matrix.holoCalc_smul,
      Matrix.holoCalc_polynomial Metric.isOpen_ball hball (ascPochhammer ℂ m), matrixPochhammer_def]
  have hM : ∀ s ∈ Metric.ball w ε, ‖φ s‖ ≤ C₁ * (m + 1 : ℝ) ^ (w.re - 1 + ε) := fun s hs ↦ by
    have hs_cl : s ∈ Metric.closedBall w ε := Metric.ball_subset_closedBall hs
    have h := hC₁ s hs_cl m
    rw [show w.re + ε - 1 = w.re - 1 + ε by ring] at h
    exact h
  have hbound := hK₀ φ hφ_diff (C₁ * (m + 1 : ℝ) ^ (w.re - 1 + ε))
    (mul_nonneg hC₁_pos.le (Real.rpow_nonneg (by positivity) _)) hM
  rw [hcalc] at hbound
  exact hbound.trans_eq (by ring)

/-- Polynomial growth bound for `matrixChoose A' m` when `spectrum ℂ A' ⊆ {w}`: for any `ε > 0`,
`‖matrixChoose A' m‖ ≤ C * (m + 1 : ℝ) ^ (-w.re - 1 + ε)`. -/
theorem norm_matrixChoose_le_of_spectrum_singleton {A' : Matrix n n ℂ} {w : ℂ}
    (hspec : spectrum ℂ A' ⊆ {w}) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      ‖matrixChoose A' m‖ ≤ C * (m + 1 : ℝ) ^ (-w.re - 1 + ε) := by
  have hspec_neg : spectrum ℂ (-A') ⊆ {-w} := fun z hz ↦ by
    have hz' : -z ∈ spectrum ℂ A' := (neg_mem_spectrum_neg_iff A' (-z)).mp (by simpa using hz)
    have heq := Set.mem_singleton_iff.mp (hspec hz')
    exact Set.mem_singleton_iff.mpr (by rw [← heq, neg_neg])
  obtain ⟨C, hC_pos, hC⟩ :=
    norm_matrixPochhammer_div_factorial_le_of_spectrum_singleton hspec_neg hε
  refine ⟨C, hC_pos, fun m ↦ ?_⟩
  have hch' : matrixChoose A' m = (-1 : ℂ) ^ m •
      (((m.factorial : ℂ)⁻¹) • matrixPochhammer (-A') m) := by
    have hnn := matrixChoose_neg (-A') m
    rw [neg_neg] at hnn
    rw [hnn, smul_smul, div_eq_mul_inv]
  rw [hch', norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  simpa [Complex.neg_re] using hC m

/-- Polynomial decay bound for `m! • ((A')_m)⁻¹` when `spectrum ℂ A' ⊆ {w}` and `0 < ε < w.re`:
`‖(m.factorial : ℂ) • (matrixPochhammer A' m)⁻¹‖ ≤ C * (m + 1 : ℝ) ^ (1 - w.re + ε)`. -/
theorem norm_factorial_mul_inv_matrixPochhammer_le_of_spectrum_singleton {A' : Matrix n n ℂ} {w : ℂ}
    (hspec : spectrum ℂ A' ⊆ {w}) {ε : ℝ} (hε : 0 < ε) (hεw : ε < w.re) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      ‖(m.factorial : ℂ) • (matrixPochhammer A' m)⁻¹‖ ≤ C * (m + 1 : ℝ) ^ (1 - w.re + ε) := by
  have hball : spectrum ℂ A' ⊆ Metric.ball w ε :=
    hspec.trans (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hε))
  have hpos_stab : IsPositiveStable A' := by
    rw [isPositiveStable_def]
    intro z hz
    have hzw := Set.mem_singleton_iff.mp (hspec hz)
    rw [hzw]
    linarith
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := norm_holoCalc_ball_le_of_spectrum_subset A' hball
  have hre_ge : ∀ s ∈ Metric.closedBall w ε, w.re - ε ≤ s.re := fun s hs ↦ by
    have h1 : (w - s).re ≤ ‖w - s‖ := Complex.re_le_norm _
    have h2 : ‖w - s‖ ≤ ε := by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hs
    rw [Complex.sub_re] at h1
    linarith
  have hnonneg : ∀ s ∈ Metric.closedBall w ε, ∀ k : ℕ, s + (k : ℂ) ≠ 0 := fun s hs k h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    have hsre := hre_ge s hs
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := norm_factorial_div_ascPochhammer_uniform
    (isCompact_closedBall w ε) (w.re - ε) hre_ge hnonneg
  refine ⟨K₀ * C₁, mul_pos hK₀_pos hC₁_pos, fun m ↦ ?_⟩
  let ψ : ℂ → ℂ := fun s ↦ (m.factorial : ℂ) / (ascPochhammer ℂ m).eval s
  have hpoch_ne : ∀ s ∈ Metric.ball w ε, (ascPochhammer ℂ m).eval s ≠ 0 := fun s hs ↦ by
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, _, hk⟩
    exact hnonneg s (Metric.ball_subset_closedBall hs) k (by rw [hk]; ring)
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball w ε) :=
    DifferentiableOn.div (differentiableOn_const _)
      (ascPochhammer ℂ m).differentiable.differentiableOn hpoch_ne
  have hmul_calc : matrixPochhammer A' m * Matrix.holoCalc (Metric.ball w ε) ψ A' =
      (m.factorial : ℂ) • (1 : Matrix n n ℂ) := by
    rw [matrixPochhammer_def,
      ← Matrix.holoCalc_polynomial Metric.isOpen_ball hball (ascPochhammer ℂ m),
      ← Matrix.holoCalc_mul Metric.isOpen_ball hball
        (ascPochhammer ℂ m).differentiable.differentiableOn hψ_diff]
    have hcongr : Set.EqOn (fun s ↦ (ascPochhammer ℂ m).eval s * ψ s)
        (fun _ ↦ (m.factorial : ℂ)) (Metric.ball w ε) := fun s hs ↦
      mul_div_cancel₀ _ (hpoch_ne s hs)
    rw [Matrix.holoCalc_congr Metric.isOpen_ball hball hcongr,
      Matrix.holoCalc_const (m.factorial : ℂ) Metric.isOpen_ball hball]
  have hunit := isUnit_matrixPochhammer_of_isPositiveStable hpos_stab m
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hcalc : Matrix.holoCalc (Metric.ball w ε) ψ A' =
      (m.factorial : ℂ) • (matrixPochhammer A' m)⁻¹ := by
    calc Matrix.holoCalc (Metric.ball w ε) ψ A'
        = ((matrixPochhammer A' m)⁻¹ * matrixPochhammer A' m) *
            Matrix.holoCalc (Metric.ball w ε) ψ A' := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = (matrixPochhammer A' m)⁻¹ *
            (matrixPochhammer A' m * Matrix.holoCalc (Metric.ball w ε) ψ A') :=
          Matrix.mul_assoc _ _ _
      _ = (matrixPochhammer A' m)⁻¹ * ((m.factorial : ℂ) • (1 : Matrix n n ℂ)) := by
          rw [hmul_calc]
      _ = (m.factorial : ℂ) • (matrixPochhammer A' m)⁻¹ := by
          rw [mul_smul_comm, Matrix.mul_one]
  have hM : ∀ s ∈ Metric.ball w ε, ‖ψ s‖ ≤ C₁ * (m + 1 : ℝ) ^ (1 - w.re + ε) := fun s hs ↦ by
    have hs_cl : s ∈ Metric.closedBall w ε := Metric.ball_subset_closedBall hs
    have h := hC₁ s hs_cl m
    rw [show 1 - (w.re - ε) = 1 - w.re + ε by ring] at h
    exact h
  have hbound := hK₀ ψ hψ_diff (C₁ * (m + 1 : ℝ) ^ (1 - w.re + ε))
    (mul_nonneg hC₁_pos.le (Real.rpow_nonneg (by positivity) _)) hM
  rw [hcalc] at hbound
  exact hbound.trans_eq (by ring)

end NilpotentContourBounds

end Papers.arxiv_2302_14322
