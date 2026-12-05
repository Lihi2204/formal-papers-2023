module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Payoff-based learning with matrix multiplicative weights in
   quantum games", arXiv:2311.02423 (v1), https://arxiv.org/abs/2311.02423. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02423.MirrorStep

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Variational Stability, Discontinuity of Relative Entropy, and Spectral Gap

This module establishes the deterministic geometric and spectral foundations for variationally
stable equilibria in `N`-player quantum games (`Body/GeneralGames.tex:14-21`,
`Appendix/App-General.tex:121-143`) of `arXiv:2311.02423v1`:

1. **Discontinuity of `jointRealRelativeEntropy Xstar` at pure states**
   (`Appendix/App-General.tex:134`): `exists_norm_sub_lt_and_lt_jointRealRelativeEntropy`,
   `not_mem_nhdsWithin_jointRealRelativeEntropy_sublevel`.
2. **Characterization of `QuantumGame.IsVariationallyStable`** (`Body/GeneralGames.tex:14-21`):
   `QuantumGame.IsVariationallyStable.isPure_and_spectralGap`,
   `QuantumGame.IsVariationallyStable.isNashEquilibrium`.

## Main declarations

- `Papers.arxiv_2311_02423.exists_norm_sub_lt_and_lt_jointRealRelativeEntropy`,
  `Papers.arxiv_2311_02423.not_mem_nhdsWithin_jointRealRelativeEntropy_sublevel`.
- `Papers.arxiv_2311_02423.QuantumGame.IsVariationallyStable.isPure_and_spectralGap`,
  `Papers.arxiv_2311_02423.QuantumGame.IsVariationallyStable.isNashEquilibrium`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_02423

open Filter Topology
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Private Spectral & Euclidean Helpers -/

private lemma star_dotProduct_self_eq_norm_sq {m : Type*} [Fintype m]
    (v : EuclideanSpace ℂ m) : star v.ofLp ⬝ᵥ v.ofLp = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  have h := EuclideanSpace.inner_eq_star_dotProduct v v
  rw [inner_self_eq_norm_sq_to_K, dotProduct_comm] at h
  exact_mod_cast h.symm

private lemma inner_pureStateDensity_eq_norm_inner_sq {m : Type*} [Fintype m]
    (u v : EuclideanSpace ℂ m) :
    star v.ofLp ⬝ᵥ (pureStateDensity u).mulVec v.ofLp = ((‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : star v.ofLp ⬝ᵥ (pureStateDensity u).mulVec v.ofLp =
      (∑ a : m, star (v.ofLp a) * u.ofLp a) * (∑ b : m, star (u.ofLp b) * v.ofLp b) := by
    rw [Finset.sum_mul_sum]
    simp only [dotProduct, Matrix.mulVec, pureStateDensity_apply, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have h2 : ∑ b : m, star (u.ofLp b) * v.ofLp b = ⟪u, v⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  have h3 : ∑ a : m, star (v.ofLp a) * u.ofLp a = star ⟪u, v⟫_ℂ := by
    rw [← h2, star_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [mul_comm]
  rw [h1, h2, h3, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma re_trace_pureStateDensity_mul_pureStateDensity {m : Type*} [Fintype m]
    (u v : EuclideanSpace ℂ m) :
    RCLike.re (pureStateDensity u * pureStateDensity v).trace = ‖⟪u, v⟫_ℂ‖ ^ 2 := by
  rw [trace_mul_pureStateDensity, inner_pureStateDensity_eq_norm_inner_sq, RCLike.re_to_complex,
    Complex.ofReal_re]

private lemma norm_sq_pureStateDensity_sub {m : Type*} [Fintype m]
    {u v : EuclideanSpace ℂ m} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖pureStateDensity u - pureStateDensity v‖ ^ 2 = 2 * (1 - ‖⟪u, v⟫_ℂ‖ ^ 2) := by
  have hH : (pureStateDensity u - pureStateDensity v).IsHermitian :=
    (isHermitian_pureStateDensity u).sub (isHermitian_pureStateDensity v)
  have hsq : ‖pureStateDensity u - pureStateDensity v‖ ^ 2 =
      RCLike.re ((pureStateDensity u - pureStateDensity v) *
        (pureStateDensity u - pureStateDensity v)).trace := by
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) (pureStateDensity u - pureStateDensity v)
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hH.eq] at h
    exact h.symm
  have hexp : (pureStateDensity u - pureStateDensity v) *
      (pureStateDensity u - pureStateDensity v) =
      pureStateDensity u * pureStateDensity u - pureStateDensity u * pureStateDensity v -
        pureStateDensity v * pureStateDensity u + pureStateDensity v * pureStateDensity v := by
    noncomm_ring
  have huu : ‖⟪u, u⟫_ℂ‖ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
  have hvv : ‖⟪v, v⟫_ℂ‖ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  rw [hsq, hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, map_add, map_sub, map_sub,
    Matrix.trace_mul_comm (pureStateDensity v), re_trace_pureStateDensity_mul_pureStateDensity,
    re_trace_pureStateDensity_mul_pureStateDensity, re_trace_pureStateDensity_mul_pureStateDensity,
    huu, hvv]
  ring

private lemma isHermitian_rayleigh_eq_sum_eigenvalues {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (v : EuclideanSpace ℂ m) :
    RCLike.re (star v.ofLp ⬝ᵥ A.mulVec v.ofLp) =
      ∑ k : m, hA.eigenvalues k * ‖⟪hA.eigenvectorBasis k, v⟫_ℂ‖ ^ 2 := by
  have hdecomp : v = ∑ k : m, ⟪hA.eigenvectorBasis k, v⟫_ℂ • hA.eigenvectorBasis k :=
    (hA.eigenvectorBasis.sum_repr' v).symm
  have hinner : star v.ofLp ⬝ᵥ A.mulVec v.ofLp = ⟪v, Matrix.toEuclideanLin A v⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [Matrix.toLpLin_apply, dotProduct, mul_comm]
  rw [hinner]
  conv_lhs => rw [hdecomp]
  rw [Matrix.IsHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis hA, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [RCLike.re_to_complex, ← Complex.ofReal_pow]

private lemma isHermitian_eq_sum_eigenvalues_pureStateDensity {m : Type*} [Fintype m]
    [DecidableEq m] {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    A = ∑ k : m, hA.eigenvalues k • pureStateDensity (hA.eigenvectorBasis k) := by
  ext a b
  rw [Matrix.IsHermitian.apply_eq_sum_eigenvalues hA a b]
  simp only [Matrix.sum_apply, Matrix.smul_apply, pureStateDensity_apply, Complex.real_smul,
    Matrix.IsHermitian.eigenvectorUnitary_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc]
  rfl

private lemma re_trace_mul_eq_sum_eigenvalues_rayleigh {m : Type*} [Fintype m] [DecidableEq m]
    {A ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) :
    RCLike.re (A * ρ).trace =
      ∑ k : m, hρ.eigenvalues k *
        RCLike.re (star (hρ.eigenvectorBasis k).ofLp ⬝ᵥ
          A.mulVec (hρ.eigenvectorBasis k).ofLp) := by
  conv_lhs => rw [isHermitian_eq_sum_eigenvalues_pureStateDensity hρ]
  rw [Finset.mul_sum, Matrix.trace_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_smul_comm, Matrix.trace_smul, RCLike.smul_re, trace_mul_pureStateDensity]

private lemma rayleigh_sub_le_norm {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} {u : EuclideanSpace ℂ m} (hu : ‖u‖ = 1) :
    |RCLike.re (star u.ofLp ⬝ᵥ A.mulVec u.ofLp) -
      RCLike.re (star u.ofLp ⬝ᵥ B.mulVec u.ofLp)| ≤ ‖A - B‖ := by
  have hsub : RCLike.re (star u.ofLp ⬝ᵥ A.mulVec u.ofLp) -
      RCLike.re (star u.ofLp ⬝ᵥ B.mulVec u.ofLp) =
      RCLike.re ((A - B) * pureStateDensity u).trace := by
    rw [sub_mul, Matrix.trace_sub, map_sub, trace_mul_pureStateDensity, trace_mul_pureStateDensity]
  have hinner : RCLike.re ((A - B) * pureStateDensity u).trace =
      RCLike.re ⟪(A - B)ᴴ, pureStateDensity u⟫_ℂ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hconj : ‖(A - B)ᴴ‖ = ‖A - B‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (A - B)),
      Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, star_sub, Complex.star_def,
      ← map_sub, Complex.normSq_conj]
  have hpu : ‖pureStateDensity u‖ ≤ 1 :=
    (isDensityMatrix_pureStateDensity_iff.mpr hu).frobenius_norm_le_one
  rw [hsub, hinner]
  calc |RCLike.re ⟪(A - B)ᴴ, pureStateDensity u⟫_ℂ|
      ≤ ‖(A - B)ᴴ‖ * ‖pureStateDensity u‖ :=
        (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖A - B‖ * 1 := by rw [hconj]; exact mul_le_mul_of_nonneg_left hpu (norm_nonneg _)
    _ = ‖A - B‖ := mul_one _

private lemma exists_unit_orth_of_nontrivial {m : Type*} [Fintype m] [Nontrivial m]
    {ψ : EuclideanSpace ℂ m} (hψ : ‖ψ‖ = 1) :
    ∃ φ : EuclideanSpace ℂ m, ‖φ‖ = 1 ∧ ⟪ψ, φ⟫_ℂ = 0 := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne m
  let ea : EuclideanSpace ℂ m := EuclideanSpace.basisFun m ℂ a
  let eb : EuclideanSpace ℂ m := EuclideanSpace.basisFun m ℂ b
  let w : EuclideanSpace ℂ m := ea - ⟪ψ, ea⟫_ℂ • ψ
  have hψw : ⟪ψ, w⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
    simp
  by_cases hw : w = 0
  · refine ⟨eb, (EuclideanSpace.basisFun m ℂ).orthonormal.norm_eq_one b, ?_⟩
    have hea : ea = ⟪ψ, ea⟫_ℂ • ψ := sub_eq_zero.mp hw
    have hab0 : ⟪ea, eb⟫_ℂ = 0 := (EuclideanSpace.basisFun m ℂ).orthonormal.2 hab
    rw [hea, inner_smul_left] at hab0
    rcases mul_eq_zero.mp hab0 with hc | h0
    · have hne : ⟪ψ, ea⟫_ℂ ≠ 0 := by
        intro hzero
        have he0 : ea = 0 := by rw [hea, hzero, zero_smul]
        have hn := (EuclideanSpace.basisFun m ℂ).orthonormal.norm_eq_one a
        change ‖ea‖ = 1 at hn
        rw [he0, norm_zero] at hn
        exact zero_ne_one hn
      exact absurd (star_eq_zero.mp (by simpa [Complex.star_def] using hc)) hne
    · exact h0
  · refine ⟨(‖w‖⁻¹ : ℝ) • w, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    · rw [← Complex.coe_smul, inner_smul_right, hψw, mul_zero]

/-! ### Section 1: Discontinuity of `jointRealRelativeEntropy` at Pure Equilibria -/

section RelativeEntropyDiscontinuity

private lemma pureStateDensity_mul_self {m : Type*} [Fintype m] {u : EuclideanSpace ℂ m}
    (hu : ‖u‖ = 1) : pureStateDensity u * pureStateDensity u = pureStateDensity u := by
  ext a b
  simp only [Matrix.mul_apply, pureStateDensity_apply]
  have hsum : ∑ c : m, u.ofLp a * star (u.ofLp c) * (u.ofLp c * star (u.ofLp b)) =
      u.ofLp a * star (u.ofLp b) * ∑ c : m, star (u.ofLp c) * u.ofLp c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hsum]
  have h1 : ∑ c : m, star (u.ofLp c) * u.ofLp c = 1 := by
    have htr := trace_pureStateDensity u
    rw [hu] at htr
    simp only [Matrix.trace, Matrix.diag_apply, pureStateDensity_apply, one_pow,
      Complex.ofReal_one] at htr
    simpa [mul_comm] using htr
  rw [h1, mul_one]

private lemma pureStateDensity_mul_cfc_log_self {m : Type*} [Fintype m] [DecidableEq m]
    {ψ : EuclideanSpace ℂ m} (hψ : ‖ψ‖ = 1) :
    pureStateDensity ψ * cfc Real.log (pureStateDensity ψ) = 0 := by
  have hH : (pureStateDensity ψ).IsHermitian := isHermitian_pureStateDensity ψ
  have hidem := pureStateDensity_mul_self hψ
  have hspec : ∀ k : m, hH.eigenvalues k = 0 ∨ hH.eigenvalues k = 1 := fun k ↦ by
    have hev : (pureStateDensity ψ).mulVec (hH.eigenvectorBasis k).ofLp =
        (hH.eigenvalues k : ℂ) • (hH.eigenvectorBasis k).ofLp := by
      simpa [← Complex.coe_smul] using hH.mulVec_eigenvectorBasis k
    have hnorm : star (hH.eigenvectorBasis k).ofLp ⬝ᵥ (hH.eigenvectorBasis k).ofLp = 1 := by
      rw [star_dotProduct_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.norm_eq_one k]; simp
    have hmul := congrArg (fun M : Matrix m m ℂ ↦
      star (hH.eigenvectorBasis k).ofLp ⬝ᵥ M.mulVec (hH.eigenvectorBasis k).ofLp) hidem
    have hlhs : star (hH.eigenvectorBasis k).ofLp ⬝ᵥ
        (pureStateDensity ψ * pureStateDensity ψ).mulVec (hH.eigenvectorBasis k).ofLp =
        ((hH.eigenvalues k ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, hev, Matrix.mulVec_smul, hev, dotProduct_smul, dotProduct_smul,
        hnorm]
      simp [sq]
    have hrhs : star (hH.eigenvectorBasis k).ofLp ⬝ᵥ
        (pureStateDensity ψ).mulVec (hH.eigenvectorBasis k).ofLp = (hH.eigenvalues k : ℂ) := by
      rw [hev, dotProduct_smul, hnorm]; simp
    rw [hlhs, hrhs] at hmul
    have hreal : hH.eigenvalues k ^ 2 = hH.eigenvalues k := Complex.ofReal_injective hmul
    rcases mul_eq_zero.mp (show hH.eigenvalues k * (hH.eigenvalues k - 1) = 0 by linarith) with
      h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  rw [hH.mul_cfc]
  have hzero : ∀ x ∈ spectrum ℝ (pureStateDensity ψ), x * Real.log x = 0 := by
    intro x hx
    rw [Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues hH] at hx
    obtain ⟨k, rfl⟩ := hx
    rcases hspec k with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [cfc_congr hzero, cfc_const_zero ℝ (pureStateDensity ψ)]

private lemma realRelativeEntropy_pure_add_inv_card_smul_one {m : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] {ψ φ : EuclideanSpace ℂ m} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (horth : ⟪ψ, φ⟫_ℂ = 0) (θ δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let u : EuclideanSpace ℂ m := Real.cos θ • ψ + Real.sin θ • φ
    let σ : Matrix m m ℂ :=
      (1 - δ) • pureStateDensity u + δ • ((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ))
    σ.IsDensityMatrix ∧ σ.PosDef ∧
      ‖σ - pureStateDensity ψ‖ ≤ 2 * (|Real.sin θ| + δ) ∧
      Matrix.realRelativeEntropy (pureStateDensity ψ) σ =
        -(Real.cos θ ^ 2 * Real.log (1 - δ + δ / Fintype.card m) +
          Real.sin θ ^ 2 * Real.log (δ / Fintype.card m)) := by
  intro u σ
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      have horth' : ⟪Real.cos θ • ψ, Real.sin θ • φ⟫_ℂ = 0 := by
        rw [← Complex.coe_smul (Real.cos θ), ← Complex.coe_smul (Real.sin θ), inner_smul_left,
          inner_smul_right, horth, mul_zero, mul_zero]
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth'
      simp only [u, norm_smul, Real.norm_eq_abs, hψ, hφ, mul_one, ← sq, sq_abs] at h ⊢
      rw [h]; simpa [sq] using Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg u]
  have hσ_den : σ.IsDensityMatrix := Matrix.convex_setOf_isDensityMatrix
    (isDensityMatrix_pureStateDensity_iff.mpr hu_norm) Matrix.isDensityMatrix_inv_card_smul_one
    (by linarith) hδ0.le (by ring)
  set P : Matrix m m ℂ := pureStateDensity u
  set b : ℝ := δ / Fintype.card m
  set a : ℝ := 1 - δ + b
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hb_pos : 0 < b := div_pos hδ0 hm_pos
  have hab_pos : 0 < a - b := by dsimp [a]; linarith
  have ha_pos : 0 < a := by linarith
  have hσ_eq : σ = a • P + b • (1 - P) := by
    dsimp [σ, a, b, P]; rw [smul_sub, sub_smul, smul_smul, div_eq_mul_inv]
    ext x y; simp [Complex.real_smul]; ring
  have hP_idem : P * P = P := pureStateDensity_mul_self hu_norm
  have hσ_herm : σ.IsHermitian := hσ_den.isHermitian
  have hpoly : (σ - a • (1 : Matrix m m ℂ)) * (σ - b • (1 : Matrix m m ℂ)) = 0 := by
    have h1 : σ - a • (1 : Matrix m m ℂ) = (b - a) • (1 - P) := by
      rw [hσ_eq]; ext x y; simp [Complex.real_smul]; ring
    have h2 : σ - b • (1 : Matrix m m ℂ) = (a - b) • P := by
      rw [hσ_eq]; ext x y; simp [Complex.real_smul]; ring
    rw [h1, h2, smul_mul_assoc, mul_smul_comm, sub_mul, one_mul, hP_idem, sub_self, smul_zero,
      smul_zero]
  have hspec_sub : ∀ μ ∈ spectrum ℝ σ, μ = a ∨ μ = b := fun μ hμ ↦ by
    rw [Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues hσ_herm] at hμ
    obtain ⟨k, rfl⟩ := hμ
    have hev : σ.mulVec (hσ_herm.eigenvectorBasis k).ofLp =
        (hσ_herm.eigenvalues k : ℂ) • (hσ_herm.eigenvectorBasis k).ofLp := by
      simpa [RCLike.real_smul_eq_coe_smul] using hσ_herm.mulVec_eigenvectorBasis k
    have hnorm : star (hσ_herm.eigenvectorBasis k).ofLp ⬝ᵥ
        (hσ_herm.eigenvectorBasis k).ofLp = 1 := by
      rw [star_dotProduct_self_eq_norm_sq, hσ_herm.eigenvectorBasis.orthonormal.norm_eq_one k]
      simp
    have hmul := congrArg (fun M : Matrix m m ℂ ↦
      star (hσ_herm.eigenvectorBasis k).ofLp ⬝ᵥ M.mulVec (hσ_herm.eigenvectorBasis k).ofLp) hpoly
    have hsub1 : (σ - b • (1 : Matrix m m ℂ)).mulVec (hσ_herm.eigenvectorBasis k).ofLp =
        ((hσ_herm.eigenvalues k - b : ℝ) : ℂ) • (hσ_herm.eigenvectorBasis k).ofLp := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hev,
        ← Complex.coe_smul b, Complex.ofReal_sub, sub_smul]
    have hsub2 : (σ - a • (1 : Matrix m m ℂ)).mulVec (hσ_herm.eigenvectorBasis k).ofLp =
        ((hσ_herm.eigenvalues k - a : ℝ) : ℂ) • (hσ_herm.eigenvectorBasis k).ofLp := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hev,
        ← Complex.coe_smul a, Complex.ofReal_sub, sub_smul]
    rw [← Matrix.mulVec_mulVec, hsub1, Matrix.mulVec_smul, hsub2, smul_smul, dotProduct_smul,
      hnorm, Matrix.zero_mulVec, dotProduct_zero, smul_eq_mul, mul_one] at hmul
    have hreal : (hσ_herm.eigenvalues k - b) * (hσ_herm.eigenvalues k - a) = 0 :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using hmul)
    rcases mul_eq_zero.mp hreal with hb0 | ha0
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hσ_pos : σ.PosDef := by
    rw [Matrix.IsHermitian.posDef_iff_eigenvalues_pos hσ_herm]
    intro k
    rcases hspec_sub (hσ_herm.eigenvalues k) (hσ_herm.eigenvalues_mem_spectrum_real k) with
      hk_a | hk_b <;> [exact hk_a ▸ ha_pos; exact hk_b ▸ hb_pos]
  have hψu : ‖⟪ψ, u⟫_ℂ‖ = |Real.cos θ| := by
    have h : ⟪ψ, u⟫_ℂ = (Real.cos θ : ℂ) := by
      dsimp [u]
      rw [inner_add_right, ← Complex.coe_smul (Real.cos θ), ← Complex.coe_smul (Real.sin θ),
        inner_smul_right, inner_smul_right, horth, mul_zero, add_zero,
        inner_self_eq_norm_sq_to_K, hψ]
      simp
    rw [h, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_uψ : ‖P - pureStateDensity ψ‖ ≤ 2 * |Real.sin θ| := by
    have hsq := norm_sq_pureStateDensity_sub hu_norm hψ
    have hsym : ‖⟪u, ψ⟫_ℂ‖ = |Real.cos θ| := by
      rw [← hψu, ← inner_conj_symm, RCLike.norm_conj]
    have hsin : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
    rw [hsym, sq_abs, hsin] at hsq
    have hle : ‖P - pureStateDensity ψ‖ ^ 2 ≤ (2 * |Real.sin θ|) ^ 2 := by
      rw [hsq]; nlinarith [sq_abs (Real.sin θ), sq_nonneg (Real.sin θ)]
    nlinarith [norm_nonneg (P - pureStateDensity ψ), abs_nonneg (Real.sin θ)]
  have hnorm_σψ : ‖σ - pureStateDensity ψ‖ ≤ 2 * (|Real.sin θ| + δ) := by
    have hsplit : σ - pureStateDensity ψ =
        (P - pureStateDensity ψ) +
          δ • ((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ) - P) := by
      dsimp [σ, P]; rw [sub_smul, one_smul, smul_sub]; abel
    have hvu : ‖(Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ) - P‖ ≤ 2 :=
      (norm_sub_le _ _).trans <| by
        linarith [Matrix.isDensityMatrix_inv_card_smul_one.frobenius_norm_le_one (m := m) (𝕜 := ℂ),
          (isDensityMatrix_pureStateDensity_iff.mpr hu_norm).frobenius_norm_le_one]
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ0]
    nlinarith
  set slope : ℝ := (Real.log a - Real.log b) / (a - b)
  set c0 : ℝ := Real.log b - slope * b
  have hlog_σ : cfc Real.log σ = Real.log a • P + Real.log b • (1 - P) := by
    have hlin : ∀ x ∈ spectrum ℝ σ, Real.log x = slope * x + c0 := fun x hx ↦ by
      rcases hspec_sub x hx with rfl | rfl
      · dsimp [slope, c0]; field_simp [hab_pos.ne']; ring
      · dsimp [slope, c0]; ring
    rw [cfc_congr hlin, cfc_add σ (fun x : ℝ ↦ slope * x) (fun _ : ℝ ↦ c0)
        (continuous_const.mul continuous_id).continuousOn continuous_const.continuousOn,
      cfc_const_mul_id slope σ hσ_herm.isSelfAdjoint,
      cfc_const c0 σ hσ_herm.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, hσ_eq]
    have ha_eq : slope * a + c0 = Real.log a := by
      dsimp [slope, c0]; field_simp [hab_pos.ne']; ring
    have hb_eq : slope * b + c0 = Real.log b := by dsimp [slope, c0]; ring
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Complex.real_smul]
    calc (slope : ℂ) * ((a : ℂ) * P x y + (b : ℂ) * ((if x = y then 1 else 0) - P x y)) +
          (c0 : ℂ) * (if x = y then 1 else 0)
        = ((slope * a + c0 : ℝ) : ℂ) * P x y +
            ((slope * b + c0 : ℝ) : ℂ) * ((if x = y then 1 else 0) - P x y) := by
          push_cast; ring
      _ = (Real.log a : ℂ) * P x y +
            (Real.log b : ℂ) * ((if x = y then 1 else 0) - P x y) := by rw [ha_eq, hb_eq]
  refine ⟨hσ_den, hσ_pos, hnorm_σψ, ?_⟩
  have htr_psi : (pureStateDensity ψ).trace = 1 :=
    (isDensityMatrix_pureStateDensity_iff.mpr hψ).trace
  have htr_psi_P : RCLike.re (pureStateDensity ψ * P).trace = Real.cos θ ^ 2 := by
    change RCLike.re (pureStateDensity ψ * pureStateDensity u).trace = _
    rw [re_trace_pureStateDensity_mul_pureStateDensity, hψu, sq_abs]
  have htr_psi_1mP : RCLike.re (pureStateDensity ψ * (1 - P)).trace = Real.sin θ ^ 2 := by
    rw [mul_sub, mul_one, Matrix.trace_sub, map_sub, htr_psi, htr_psi_P]
    simp [RCLike.one_re]; linarith [Real.cos_sq_add_sin_sq θ]
  rw [Matrix.realRelativeEntropy_def, mul_sub, pureStateDensity_mul_cfc_log_self hψ, zero_sub,
    Matrix.trace_neg, map_neg, hlog_σ, mul_add, mul_smul_comm, mul_smul_comm, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, map_add, RCLike.smul_re, RCLike.smul_re, htr_psi_P,
    htr_psi_1mP]
  ring

/-- Counterexample to continuity of `jointRealRelativeEntropy Xstar` at a pure component
(`Appendix/App-General.tex:134`): if player `i₀` has `Nontrivial (d i₀)` and `Xstar i₀` is a
pure state, then on every Frobenius ball around `Xstar` inside the positive-definite interior of
`jointSpectraplex d`, `jointRealRelativeEntropy Xstar X` takes arbitrarily large values. -/
theorem exists_norm_sub_lt_and_lt_jointRealRelativeEntropy {ι : Type*} [Fintype ι]
    {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)]
    {Xstar : JointMatrix d} (hXstar : Xstar ∈ jointSpectraplex d) (i₀ : ι) [Nontrivial (d i₀)]
    {ψ₀ : EuclideanSpace ℂ (d i₀)} (hψ₀ : ‖ψ₀‖ = 1) (hX₀ : Xstar i₀ = pureStateDensity ψ₀)
    {ρ : ℝ} (hρ : 0 < ρ) (M : ℝ) :
    ∃ X ∈ jointSpectraplex d,
      (∀ i, (X i).PosDef) ∧ ‖X - Xstar‖ < ρ ∧ M < jointRealRelativeEntropy Xstar X := by
  classical
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨φ, hφ, horth⟩ := exists_unit_orth_of_nontrivial hψ₀
  let θ : ℝ := min (Real.pi / 4) (ρ / (8 * (Fintype.card ι : ℝ)))
  have hθ_pos : 0 < θ := lt_min (by positivity) (div_pos hρ (by positivity))
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos
    (lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos]))
  let m₀ : ℝ := Fintype.card (d i₀)
  have hm₀_pos : 0 < m₀ := Nat.cast_pos.mpr Fintype.card_pos
  let K : ℝ := (|M| + 1) / Real.sin θ ^ 2
  let δ : ℝ := min (min (1 / 2 : ℝ) (ρ / (8 * (Fintype.card ι : ℝ)))) (m₀ * Real.exp (-K))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (by norm_num) (div_pos hρ (by positivity))) (mul_pos hm₀_pos (Real.exp_pos _))
  have hδ_lt_one : δ < 1 :=
    lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  let u : EuclideanSpace ℂ (d i₀) := Real.cos θ • ψ₀ + Real.sin θ • φ
  let σ₀ : Matrix (d i₀) (d i₀) ℂ :=
    (1 - δ) • pureStateDensity u + δ • ((Fintype.card (d i₀) : ℝ)⁻¹ • (1 : Matrix (d i₀) (d i₀) ℂ))
  have hrel0 := realRelativeEntropy_pure_add_inv_card_smul_one hψ₀ hφ horth θ δ hδ_pos hδ_lt_one
  dsimp only at hrel0
  rcases hrel0 with ⟨hσ₀_den, hσ₀_pos, hσ₀_norm, hσ₀_ent⟩
  let δ' : ℝ := min (1 / 2 : ℝ) (ρ / (4 * (Fintype.card ι : ℝ)))
  have hδ'_pos : 0 < δ' := lt_min (by norm_num) (div_pos hρ (by positivity))
  have hδ'_lt_one : δ' < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let Xfn : ∀ i, Matrix (d i) (d i) ℂ := fun i ↦
    if h : i = i₀ then h ▸ σ₀
    else (1 - δ') • Xstar i + δ' • ((Fintype.card (d i) : ℝ)⁻¹ • (1 : Matrix (d i) (d i) ℂ))
  let X : JointMatrix d := WithLp.toLp 2 Xfn
  have hX_mem : X ∈ jointSpectraplex d := mem_jointSpectraplex_of_forall fun i ↦ by
    dsimp [X, Xfn]
    split_ifs with hi
    · subst hi; exact hσ₀_den
    · exact Matrix.convex_setOf_isDensityMatrix (isDensityMatrix_of_mem_jointSpectraplex hXstar i)
        Matrix.isDensityMatrix_inv_card_smul_one (by linarith) hδ'_pos.le (by ring)
  have hX_pos : ∀ i, (X i).PosDef := fun i ↦ by
    dsimp [X, Xfn]
    split_ifs with hi
    · subst hi; exact hσ₀_pos
    · rw [add_comm]
      exact (Matrix.posDef_inv_card_smul_one.smul hδ'_pos).add_posSemidef
        ((isDensityMatrix_of_mem_jointSpectraplex hXstar i).posSemidef.smul (by linarith))
  have hX_norm : ‖X - Xstar‖ < ρ := by
    have hcoord : ∀ i, ‖X i - Xstar i‖ ≤ ρ / (2 * (Fintype.card ι : ℝ)) := fun i ↦ by
      dsimp [X, Xfn]
      split_ifs with hi
      · subst hi; rw [hX₀]
        have hsin_le : |Real.sin θ| ≤ θ := (abs_of_pos hsin_pos).symm ▸ Real.sin_le hθ_pos.le
        have hθ_le : θ ≤ ρ / (8 * (Fintype.card ι : ℝ)) := min_le_right _ _
        have hδ_le : δ ≤ ρ / (8 * (Fintype.card ι : ℝ)) :=
          (min_le_left _ _).trans (min_le_right _ _)
        have hle_sum : 2 * (|Real.sin θ| + δ) ≤ ρ / (2 * (Fintype.card ι : ℝ)) := by
          calc 2 * (|Real.sin θ| + δ) ≤
                2 * (ρ / (8 * (Fintype.card ι : ℝ)) + ρ / (8 * (Fintype.card ι : ℝ))) :=
                mul_le_mul_of_nonneg_left (add_le_add (hsin_le.trans hθ_le) hδ_le) (by norm_num)
            _ = ρ / (2 * (Fintype.card ι : ℝ)) := by ring
        exact hσ₀_norm.trans hle_sum
      · have hsplit : ((1 - δ') • Xstar i +
            δ' • ((Fintype.card (d i) : ℝ)⁻¹ • (1 : Matrix (d i) (d i) ℂ))) - Xstar i =
            δ' • ((Fintype.card (d i) : ℝ)⁻¹ • (1 : Matrix (d i) (d i) ℂ) - Xstar i) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        have hdiff_le :
            ‖(Fintype.card (d i) : ℝ)⁻¹ • (1 : Matrix (d i) (d i) ℂ) - Xstar i‖ ≤ 2 :=
          (norm_sub_le _ _).trans <| by
            linarith [Matrix.isDensityMatrix_inv_card_smul_one.frobenius_norm_le_one
                (m := d i) (𝕜 := ℂ),
              (isDensityMatrix_of_mem_jointSpectraplex hXstar i).frobenius_norm_le_one]
        rw [hsplit, norm_smul, Real.norm_eq_abs, abs_of_pos hδ'_pos]
        calc δ' * ‖(Fintype.card (d i) : ℝ)⁻¹ • (1 : Matrix (d i) (d i) ℂ) - Xstar i‖
            ≤ (ρ / (4 * (Fintype.card ι : ℝ))) * 2 :=
              mul_le_mul (min_le_right _ _) hdiff_le (norm_nonneg _) (by positivity)
          _ = ρ / (2 * (Fintype.card ι : ℝ)) := by ring
    have hsq : ‖X - Xstar‖ ^ 2 ≤ (ρ / 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hcard_one : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
      calc ∑ i : ι, ‖X i - Xstar i‖ ^ 2
          ≤ ∑ _i : ι, (ρ / (2 * (Fintype.card ι : ℝ))) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
        _ = (ρ / 2) ^ 2 / (Fintype.card ι : ℝ) := by simp; field_simp
        _ ≤ (ρ / 2) ^ 2 := div_le_self (by positivity) hcard_one
    have hle : ‖X - Xstar‖ ≤ ρ / 2 := by nlinarith [norm_nonneg (X - Xstar)]
    linarith
  have hX_ent : M < jointRealRelativeEntropy Xstar X := by
    rw [jointRealRelativeEntropy_def]
    have hterm_nn : ∀ i, 0 ≤ Matrix.realRelativeEntropy (Xstar i) (X i) := fun i ↦ by
      have hker : LinearMap.ker (X i).mulVecLin ≤ LinearMap.ker (Xstar i).mulVecLin := by
        rw [LinearMap.ker_eq_bot.mpr (hX_pos i).mulVec_injective]; exact bot_le
      have hpin := (isDensityMatrix_of_mem_jointSpectraplex
        hXstar i).half_frobenius_norm_sub_sq_le_realRelativeEntropy
        (isDensityMatrix_of_mem_jointSpectraplex hX_mem i) hker
      nlinarith [sq_nonneg ‖Xstar i - X i‖]
    have hi₀_le : Matrix.realRelativeEntropy (Xstar i₀) (X i₀) ≤
        ∑ i, Matrix.realRelativeEntropy (Xstar i) (X i) :=
      Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ i₀)
    have hXi₀ : X i₀ = σ₀ := by simp [X, Xfn]
    have hm₀_ge_one : 1 ≤ m₀ := by dsimp [m₀]; exact_mod_cast (Fintype.card_pos (α := d i₀))
    have hlog_a : Real.log (1 - δ + δ / m₀) ≤ 0 :=
      Real.log_nonpos (by linarith [div_pos hδ_pos hm₀_pos])
        (by linarith [div_le_self hδ_pos.le hm₀_ge_one])
    have hlog_b : Real.log (δ / m₀) ≤ -K := by
      rw [← Real.log_exp (-K)]
      refine Real.log_le_log (div_pos hδ_pos hm₀_pos) ((div_le_iff₀ hm₀_pos).mpr ?_)
      rw [mul_comm]
      exact min_le_right _ _
    have h_ent_i₀ : M < Matrix.realRelativeEntropy (Xstar i₀) (X i₀) := by
      rw [hXi₀, hX₀, hσ₀_ent]
      have h1 : 0 ≤ -(Real.cos θ ^ 2 * Real.log (1 - δ + δ / m₀)) :=
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hlog_a)
      have h2 : |M| + 1 ≤ -(Real.sin θ ^ 2 * Real.log (δ / m₀)) := by
        have hmul := mul_le_mul_of_nonneg_left hlog_b (sq_nonneg (Real.sin θ))
        have heq : Real.sin θ ^ 2 * (-K) = -(|M| + 1) := by
          dsimp [K]; field_simp [(pow_pos hsin_pos 2).ne']
        linarith
      linarith [le_abs_self M]
    exact lt_of_lt_of_le h_ent_i₀ hi₀_le
  exact ⟨X, hX_mem, hX_pos, hX_norm, hX_ent⟩

/-- The sublevel sets `{X ∈ jointSpectraplex d | jointRealRelativeEntropy Xstar X < ε}` fail to
be neighborhoods of `Xstar` in `jointSpectraplex d` whenever some player `i₀` has
`Nontrivial (d i₀)` and `Xstar i₀` is pure (`Appendix/App-General.tex:134`). -/
theorem not_mem_nhdsWithin_jointRealRelativeEntropy_sublevel {ι : Type*} [Fintype ι]
    {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)]
    {Xstar : JointMatrix d} (hXstar : Xstar ∈ jointSpectraplex d) (i₀ : ι) [Nontrivial (d i₀)]
    {ψ₀ : EuclideanSpace ℂ (d i₀)} (hψ₀ : ‖ψ₀‖ = 1) (hX₀ : Xstar i₀ = pureStateDensity ψ₀)
    (ε : ℝ) :
    {X ∈ jointSpectraplex d | jointRealRelativeEntropy Xstar X < ε} ∉
      nhdsWithin Xstar (jointSpectraplex d) := by
  intro hmem
  erw [Metric.mem_nhdsWithin_iff] at hmem
  obtain ⟨ρ, hρ, hsub⟩ := hmem
  obtain ⟨X, hX_mem, _, hX_norm, hX_ent⟩ :=
    exists_norm_sub_lt_and_lt_jointRealRelativeEntropy hXstar i₀ hψ₀ hX₀ hρ ε
  have hlt : jointRealRelativeEntropy Xstar X < ε :=
    (hsub ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hX_norm, hX_mem⟩).2
  linarith

end RelativeEntropyDiscontinuity

/-! ### Section 2: Exact Characterization of Variational Stability (`eq:VS`) -/

section VariationalStabilityCharacterization

private lemma pureStateDensity_cos_sin_perturb {m : Type*} [Fintype m] [DecidableEq m]
    {V : Matrix m m ℂ} (hV : V.IsHermitian) {ψ φ : EuclideanSpace ℂ m} (hψ : ‖ψ‖ = 1)
    (hφ : ‖φ‖ = 1) (horth : ⟪ψ, φ⟫_ℂ = 0) {z : ℂ} (hz : ‖z‖ = 1) (α : ℝ) :
    let w : EuclideanSpace ℂ m := (Real.cos α : ℂ) • ψ + ((Real.sin α : ℂ) * z) • φ
    ‖w‖ = 1 ∧ ‖pureStateDensity w - pureStateDensity ψ‖ ≤ 2 * |Real.sin α| ∧
      (Real.sin α ≠ 0 → pureStateDensity w ≠ pureStateDensity ψ) ∧
      RCLike.re (V * (pureStateDensity w - pureStateDensity ψ)).trace =
        2 * Real.cos α * Real.sin α * (z * (star ψ.ofLp ⬝ᵥ V.mulVec φ.ofLp)).re +
          Real.sin α ^ 2 * (RCLike.re (star φ.ofLp ⬝ᵥ V.mulVec φ.ofLp) -
            RCLike.re (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp)) := by
  intro w
  have ho : ⟪(Real.cos α : ℂ) • ψ, ((Real.sin α : ℂ) * z) • φ⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
  have hw_norm : ‖w‖ = 1 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
    simp only [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hψ, hφ, hz,
      mul_one] at h
    have hsq : ‖w‖ ^ 2 = 1 := by
      change ‖(Real.cos α : ℂ) • ψ + ((Real.sin α : ℂ) * z) • φ‖ ^ 2 = 1
      rw [sq, h, ← sq, ← sq, sq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq α
    nlinarith [norm_nonneg w]
  have hψw : ‖⟪ψ, w⟫_ℂ‖ = |Real.cos α| := by
    have h : ⟪ψ, w⟫_ℂ = (Real.cos α : ℂ) := by
      dsimp [w]
      rw [inner_add_right, ← Complex.coe_smul (Real.cos α), inner_smul_right, inner_smul_right,
        horth, mul_zero, add_zero, inner_self_eq_norm_sq_to_K, hψ]
      simp
    rw [h, Complex.norm_real, Real.norm_eq_abs]
  have hsq : ‖pureStateDensity w - pureStateDensity ψ‖ ^ 2 = 2 * Real.sin α ^ 2 := by
    have hsym : ‖⟪w, ψ⟫_ℂ‖ = |Real.cos α| := by rw [← hψw, ← inner_conj_symm, RCLike.norm_conj]
    rw [norm_sq_pureStateDensity_sub hw_norm hψ, hsym, sq_abs]
    linarith [Real.cos_sq_add_sin_sq α]
  have hdist : ‖pureStateDensity w - pureStateDensity ψ‖ ≤ 2 * |Real.sin α| := by
    have hle : ‖pureStateDensity w - pureStateDensity ψ‖ ^ 2 ≤ (2 * |Real.sin α|) ^ 2 := by
      rw [hsq]; nlinarith [sq_abs (Real.sin α), sq_nonneg (Real.sin α)]
    nlinarith [norm_nonneg (pureStateDensity w - pureStateDensity ψ), abs_nonneg (Real.sin α)]
  have hne : Real.sin α ≠ 0 → pureStateDensity w ≠ pureStateDensity ψ := fun hs heq ↦ by
    have h0 : ‖pureStateDensity w - pureStateDensity ψ‖ ^ 2 = 0 := by
      rw [heq, sub_self, norm_zero]; norm_num
    rw [hsq] at h0
    exact hs (sq_eq_zero_iff.mp (by linarith : Real.sin α ^ 2 = 0))
  have htr : RCLike.re (V * (pureStateDensity w - pureStateDensity ψ)).trace =
      2 * Real.cos α * Real.sin α * (z * (star ψ.ofLp ⬝ᵥ V.mulVec φ.ofLp)).re +
        Real.sin α ^ 2 * (RCLike.re (star φ.ofLp ⬝ᵥ V.mulVec φ.ofLp) -
          RCLike.re (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp)) := by
    rw [mul_sub, Matrix.trace_sub, map_sub, trace_mul_pureStateDensity, trace_mul_pureStateDensity]
    have hw_vec : w.ofLp = (Real.cos α : ℂ) • ψ.ofLp + ((Real.sin α : ℂ) * z) • φ.ofLp := rfl
    have hcross : star φ.ofLp ⬝ᵥ V.mulVec ψ.ofLp = star (star ψ.ofLp ⬝ᵥ V.mulVec φ.ofLp) :=
      (hV.star_dotProduct_mulVec_comm ψ.ofLp φ.ofLp).symm
    have hquad : star w.ofLp ⬝ᵥ V.mulVec w.ofLp =
        (Real.cos α : ℂ) ^ 2 * (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp) +
          (Real.sin α : ℂ) ^ 2 * (star φ.ofLp ⬝ᵥ V.mulVec φ.ofLp) +
          (Real.cos α : ℂ) * (Real.sin α : ℂ) *
            (z * (star ψ.ofLp ⬝ᵥ V.mulVec φ.ofLp) +
              star (z * (star ψ.ofLp ⬝ᵥ V.mulVec φ.ofLp))) := by
      have hconj_cos : star (Real.cos α : ℂ) = (Real.cos α : ℂ) := Complex.conj_ofReal _
      have hconj_sin : star (Real.sin α : ℂ) = (Real.sin α : ℂ) := Complex.conj_ofReal _
      have hz2 : star z * z = 1 := by rw [Complex.star_def, Complex.conj_mul', hz]; simp
      have hstar_mul : star (z * (star ψ.ofLp ⬝ᵥ V.mulVec φ.ofLp)) =
          star z * star (star ψ.ofLp ⬝ᵥ V.mulVec φ.ofLp) := by
        rw [star_mul, mul_comm]
      rw [hw_vec]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul, dotProduct_add,
        add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, star_mul',
        hconj_cos, hconj_sin, hcross]
      calc _ = (Real.cos α : ℂ) ^ 2 * (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp) +
              (Real.sin α : ℂ) ^ 2 * ((star z * z) * (star φ.ofLp ⬝ᵥ V.mulVec φ.ofLp)) +
              (Real.cos α : ℂ) * (Real.sin α : ℂ) *
                (z * (star ψ.ofLp ⬝ᵥ V.mulVec φ.ofLp) +
                  star z * star (star ψ.ofLp ⬝ᵥ V.mulVec φ.ofLp)) := by ring
        _ = _ := by rw [hz2, one_mul]
    have him_diag : ∀ v : EuclideanSpace ℂ m, (star v.ofLp ⬝ᵥ V.mulVec v.ofLp).im = 0 := fun v ↦
      Complex.conj_eq_iff_im.mp (by simpa using hV.star_dotProduct_mulVec_comm v.ofLp v.ofLp)
    have hre_psi : star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp =
        ((RCLike.re (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp) : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [him_diag ψ])
    have hre_phi : star φ.ofLp ⬝ᵥ V.mulVec φ.ofLp =
        ((RCLike.re (star φ.ofLp ⬝ᵥ V.mulVec φ.ofLp) : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [him_diag φ])
    have hsum_conj : ∀ u : ℂ, u + star u = ((2 * u.re : ℝ) : ℂ) := fun u ↦
      Complex.ext (by simp; ring) (by simp)
    rw [hquad, hre_psi, hre_phi, hsum_conj]
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [show Real.cos α ^ 2 = 1 - Real.sin α ^ 2 by linarith [Real.cos_sq_add_sin_sq α]]
    ring
  exact ⟨hw_norm, hdist, hne, htr⟩

private lemma unit_orthogonal_rayleigh_gap_of_variationallyStable {m : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] {V : Matrix m m ℂ} (hV : V.IsHermitian) {ψ : EuclideanSpace ℂ m}
    (hψ : ‖ψ‖ = 1)
    (hlocal : ∃ r > 0, ∀ M : Matrix m m ℂ, M.IsDensityMatrix → ‖M - pureStateDensity ψ‖ < r →
      M ≠ pureStateDensity ψ → RCLike.re (V * (M - pureStateDensity ψ)).trace < 0) :
    (∀ φ : EuclideanSpace ℂ m, ‖φ‖ = 1 → ⟪ψ, φ⟫_ℂ = 0 →
      ⟪ψ, Matrix.toEuclideanLin V φ⟫_ℂ = 0) ∧
    (∃ δ > 0, ∀ φ : EuclideanSpace ℂ m, ‖φ‖ = 1 → ⟪ψ, φ⟫_ℂ = 0 →
      δ ≤ RCLike.re (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp) -
        RCLike.re (star φ.ofLp ⬝ᵥ V.mulVec φ.ofLp)) := by
  classical
  obtain ⟨r, hr0, hloc⟩ := hlocal
  have horth_zero : ∀ φ : EuclideanSpace ℂ m, ‖φ‖ = 1 → ⟪ψ, φ⟫_ℂ = 0 →
      ⟪ψ, Matrix.toEuclideanLin V φ⟫_ℂ = 0 := by
    intro φ hφ horth
    let c : ℂ := star ψ.ofLp ⬝ᵥ V.mulVec φ.ofLp
    have hc_eq : c = ⟪ψ, Matrix.toEuclideanLin V φ⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [c, Matrix.toLpLin_apply, dotProduct, mul_comm]
    rw [← hc_eq]
    by_contra hc0
    let z : ℂ := star c / ‖c‖
    have hz_norm : ‖z‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_star,
        abs_of_nonneg (norm_nonneg c), div_self (norm_ne_zero_iff.mpr hc0)]
    have hzc : (z * c).re = ‖c‖ := by
      have h1 : z * c = ((‖c‖ : ℝ) : ℂ) := by
        dsimp [z]
        rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc0))]
      rw [h1, Complex.ofReal_re]
    set B : ℝ := |RCLike.re (star φ.ofLp ⬝ᵥ V.mulVec φ.ofLp) -
      RCLike.re (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp)| + 1
    have hB0 : 0 < B := by positivity
    let α : ℝ := min (Real.pi / 4) (min (r / 4) (‖c‖ / (2 * B)))
    have hα0 : 0 < α :=
      lt_min (by positivity) (lt_min (div_pos hr0 (by positivity))
        (div_pos (norm_pos_iff.mpr hc0) (by positivity)))
    have hsin0 : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0
      (lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos]))
    have hcos_ge : 1 / 2 ≤ Real.cos α := by
      have hpi3 : α ≤ Real.pi / 3 := (min_le_left _ _).trans (by linarith [Real.pi_pos])
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hα0.le (by linarith [Real.pi_pos]) hpi3
    obtain ⟨hw_norm, hw_dist, hw_ne, htr⟩ :=
      pureStateDensity_cos_sin_perturb hV hψ hφ horth hz_norm α
    have hdist_r : ‖pureStateDensity ((Real.cos α : ℂ) • ψ + ((Real.sin α : ℂ) * z) • φ) -
        pureStateDensity ψ‖ < r :=
      lt_of_le_of_lt hw_dist <| by
        have hsin_le : |Real.sin α| ≤ α := (abs_of_pos hsin0).symm ▸ Real.sin_le hα0.le
        have hα_le : α ≤ r / 4 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
    have hneg := hloc _ (isDensityMatrix_pureStateDensity_iff.mpr hw_norm) hdist_r (hw_ne hsin0.ne')
    have hsin_le2 : Real.sin α ≤ ‖c‖ / (2 * B) :=
      (Real.sin_le hα0.le).trans ((min_le_right _ _).trans (min_le_right _ _))
    have htr_pos : 0 < RCLike.re (V * (pureStateDensity ((Real.cos α : ℂ) • ψ +
        ((Real.sin α : ℂ) * z) • φ) - pureStateDensity ψ)).trace := by
      rw [htr, hzc]
      have h1 : Real.sin α * ‖c‖ ≤ 2 * Real.cos α * Real.sin α * ‖c‖ := by
        have hmul := mul_le_mul_of_nonneg_right hcos_ge (mul_pos hsin0 (norm_pos_iff.mpr hc0)).le
        linarith
      have h2 : Real.sin α ^ 2 * B ≤ Real.sin α * (‖c‖ / 2) := by
        have hm : Real.sin α * B ≤ ‖c‖ / 2 := by
          calc Real.sin α * B ≤ (‖c‖ / (2 * B)) * B :=
                mul_le_mul_of_nonneg_right hsin_le2 hB0.le
            _ = ‖c‖ / 2 := by field_simp [hB0.ne']
        nlinarith [hsin0]
      have h3 : -(Real.sin α ^ 2 * B) ≤
          Real.sin α ^ 2 * (RCLike.re (star φ.ofLp ⬝ᵥ V.mulVec φ.ofLp) -
            RCLike.re (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp)) := by
        nlinarith [neg_abs_le (RCLike.re (star φ.ofLp ⬝ᵥ V.mulVec φ.ofLp) -
          RCLike.re (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp)), sq_nonneg (Real.sin α)]
      have hcpos : 0 < Real.sin α * (‖c‖ / 2) :=
        mul_pos hsin0 (div_pos (norm_pos_iff.mpr hc0) (by norm_num))
      linarith
    linarith
  have hdiff_pos : ∀ φ : EuclideanSpace ℂ m, ‖φ‖ = 1 → ⟪ψ, φ⟫_ℂ = 0 →
      0 < RCLike.re (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp) -
        RCLike.re (star φ.ofLp ⬝ᵥ V.mulVec φ.ofLp) := by
    intro φ hφ horth
    let t : ℝ := min (1 / 2 : ℝ) (r / 4)
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hr0 (by positivity))
    let M : Matrix m m ℂ := (1 - t) • pureStateDensity ψ + t • pureStateDensity φ
    have hM_den : M.IsDensityMatrix := Matrix.convex_setOf_isDensityMatrix
      (isDensityMatrix_pureStateDensity_iff.mpr hψ)
      (isDensityMatrix_pureStateDensity_iff.mpr hφ)
      (by linarith [min_le_left (1 / 2 : ℝ) (r / 4)]) ht0.le (by ring)
    have hM_sub : M - pureStateDensity ψ = t • (pureStateDensity φ - pureStateDensity ψ) := by
      dsimp [M]; rw [sub_smul, one_smul, smul_sub]; abel
    have hnorm_p : ‖pureStateDensity φ - pureStateDensity ψ‖ ^ 2 = 2 := by
      rw [norm_sq_pureStateDensity_sub hφ hψ, ← inner_conj_symm, horth, map_zero, norm_zero]
      norm_num
    have hnorm_p_le : ‖pureStateDensity φ - pureStateDensity ψ‖ ≤ 2 := by
      nlinarith [norm_nonneg (pureStateDensity φ - pureStateDensity ψ)]
    have hM_dist : ‖M - pureStateDensity ψ‖ < r := by
      rw [hM_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      nlinarith [min_le_right (1 / 2 : ℝ) (r / 4)]
    have hM_ne : M ≠ pureStateDensity ψ := fun heq ↦ by
      have h0 : ‖M - pureStateDensity ψ‖ ^ 2 = 0 := by rw [heq, sub_self, norm_zero]; norm_num
      rw [hM_sub, norm_smul, mul_pow, hnorm_p, Real.norm_eq_abs, sq_abs] at h0
      nlinarith [sq_pos_of_pos ht0]
    have hneg := hloc M hM_den hM_dist hM_ne
    rw [hM_sub, mul_smul_comm, Matrix.trace_smul, RCLike.smul_re, mul_sub,
      Matrix.trace_sub, map_sub, trace_mul_pureStateDensity, trace_mul_pureStateDensity] at hneg
    nlinarith
  refine ⟨horth_zero, ?_⟩
  by_cases hsub : Subsingleton m
  · refine ⟨1, one_pos, fun φ hφ horth ↦ ?_⟩
    exfalso
    obtain ⟨a0⟩ := ‹Nonempty m›
    have h1 : ⟪ψ, φ⟫_ℂ = star (ψ.ofLp a0) * φ.ofLp a0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Finset.sum_eq_single a0 (fun k _ hk ↦ absurd (Subsingleton.elim k a0) hk)
          (fun h ↦ absurd (Finset.mem_univ a0) h)]
      exact mul_comm _ _
    have hψ0 : ψ.ofLp a0 ≠ 0 := fun h0 ↦ by
      have hns := EuclideanSpace.norm_sq_eq ψ
      rw [hψ, one_pow, Finset.sum_eq_single a0 (fun k _ hk ↦ absurd (Subsingleton.elim k a0) hk)
        (fun h ↦ absurd (Finset.mem_univ a0) h), h0, norm_zero, zero_pow two_ne_zero] at hns
      norm_num at hns
    have hφa : φ.ofLp a0 = 0 :=
      (mul_eq_zero.mp (h1.symm.trans horth)).resolve_left (star_ne_zero.mpr hψ0)
    have hφ0 : φ = 0 := by ext a; rw [Subsingleton.elim a a0, hφa]; rfl
    rw [hφ0, norm_zero] at hφ
    exact zero_ne_one hφ
  · have : Nontrivial m := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨φ₀, hφ₀, horth₀⟩ := exists_unit_orth_of_nontrivial hψ
    let S : Set (EuclideanSpace ℂ m) :=
      Metric.sphere 0 1 ∩ {φ : EuclideanSpace ℂ m | ⟪ψ, φ⟫_ℂ = 0}
    have hS_compact : IsCompact S :=
      (isCompact_closedBall (0 : EuclideanSpace ℂ m) 1).of_isClosed_subset
        (Metric.isClosed_sphere.inter
          (isClosed_eq (continuous_const.inner continuous_id) continuous_const))
        fun _ hx ↦ Metric.sphere_subset_closedBall hx.1
    let f : EuclideanSpace ℂ m → ℝ := fun φ ↦
      RCLike.re (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp) -
        RCLike.re (star φ.ofLp ⬝ᵥ V.mulVec φ.ofLp)
    have hf_cont : Continuous f := by
      have hquad (φ : EuclideanSpace ℂ m) :
          ⟪φ, Matrix.toEuclideanLin V φ⟫_ℂ = star φ.ofLp ⬝ᵥ V.mulVec φ.ofLp := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        simp [Matrix.toLpLin_apply]
      have hfeq : f = fun φ ↦ RCLike.re (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp) -
          RCLike.re ⟪φ, Matrix.toEuclideanLin V φ⟫_ℂ := by
        ext φ; simp [f, hquad]
      rw [hfeq]
      exact continuous_const.sub (RCLike.continuous_re.comp
        (continuous_id.inner (Matrix.toEuclideanLin V).continuous_of_finiteDimensional))
    obtain ⟨φmin, hφmin_mem, hmin⟩ := hS_compact.exists_isMinOn
      ⟨φ₀, mem_sphere_zero_iff_norm.mpr hφ₀, horth₀⟩ hf_cont.continuousOn
    exact ⟨f φmin, hdiff_pos φmin (mem_sphere_zero_iff_norm.mp hφmin_mem.1) hφmin_mem.2,
      fun φ hφ horth ↦ hmin ⟨mem_sphere_zero_iff_norm.mpr hφ, horth⟩⟩

private lemma rayleigh_gap_of_orthogonal_eigenvector {m : Type*} [Fintype m] [DecidableEq m]
    {V : Matrix m m ℂ} (hV : V.IsHermitian) {ψ : EuclideanSpace ℂ m} (hψ : ‖ψ‖ = 1)
    {δ : ℝ} (horth_zero : ∀ φ : EuclideanSpace ℂ m, ‖φ‖ = 1 → ⟪ψ, φ⟫_ℂ = 0 →
      ⟪ψ, Matrix.toEuclideanLin V φ⟫_ℂ = 0)
    (hgap : ∀ φ : EuclideanSpace ℂ m, ‖φ‖ = 1 → ⟪ψ, φ⟫_ℂ = 0 →
      δ ≤ RCLike.re (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp) -
        RCLike.re (star φ.ofLp ⬝ᵥ V.mulVec φ.ofLp))
    {w : EuclideanSpace ℂ m} (hw : ‖w‖ = 1) :
    δ * (1 - ‖⟪ψ, w⟫_ℂ‖ ^ 2) ≤
      RCLike.re (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp) -
        RCLike.re (star w.ofLp ⬝ᵥ V.mulVec w.ofLp) := by
  let r : EuclideanSpace ℂ m := w - ⟪ψ, w⟫_ℂ • ψ
  have hψr : ⟪ψ, r⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]; simp
  have hr_sq : ‖r‖ ^ 2 = 1 - ‖⟪ψ, w⟫_ℂ‖ ^ 2 := by
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (⟪ψ, w⟫_ℂ • ψ) r
      (by rw [inner_smul_left, hψr, mul_zero])
    have hadd : ⟪ψ, w⟫_ℂ • ψ + r = w := by dsimp [r]; abel
    rw [hadd, hw, norm_smul, hψ, mul_one] at hpyth
    linarith [sq ‖⟪ψ, w⟫_ℂ‖, sq ‖r‖]
  have hVψr : ⟪ψ, Matrix.toEuclideanLin V r⟫_ℂ = 0 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hnorm : ‖(‖r‖⁻¹ : ℝ) • r‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg r)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr0)]
      have h0 := horth_zero _ hnorm
        (by rw [← Complex.coe_smul, inner_smul_right, hψr, mul_zero])
      rw [← Complex.coe_smul, map_smul, inner_smul_right] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr
        (inv_ne_zero (norm_ne_zero_iff.mpr hr0)))
  have hcross : star ψ.ofLp ⬝ᵥ V.mulVec r.ofLp = 0 := by
    have h : ⟪ψ, Matrix.toEuclideanLin V r⟫_ℂ = star ψ.ofLp ⬝ᵥ V.mulVec r.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [Matrix.toLpLin_apply, dotProduct, mul_comm]
    exact h.symm.trans hVψr
  have hcross' : star r.ofLp ⬝ᵥ V.mulVec ψ.ofLp = 0 := by
    rw [← hV.star_dotProduct_mulVec_comm ψ.ofLp r.ofLp, hcross, star_zero]
  have hw_exp : star w.ofLp ⬝ᵥ V.mulVec w.ofLp =
      ((‖⟪ψ, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp) +
        star r.ofLp ⬝ᵥ V.mulVec r.ofLp := by
    have hw_vec : w.ofLp = ⟪ψ, w⟫_ℂ • ψ.ofLp + r.ofLp := by
      dsimp [r]; simp
    rw [hw_vec]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hcross, hcross', mul_zero,
      add_zero, zero_add]
    have hmul : ⟪ψ, w⟫_ℂ * star ⟪ψ, w⟫_ℂ = ((‖⟪ψ, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.conj_mul', Complex.ofReal_pow]
    calc ⟪ψ, w⟫_ℂ * (star ⟪ψ, w⟫_ℂ * (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp)) +
          star r.ofLp ⬝ᵥ V.mulVec r.ofLp
        = (⟪ψ, w⟫_ℂ * star ⟪ψ, w⟫_ℂ) * (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp) +
            star r.ofLp ⬝ᵥ V.mulVec r.ofLp := by ring
      _ = _ := by rw [hmul]
  have him_ψ : (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp).im = 0 :=
    Complex.conj_eq_iff_im.mp (by simpa using hV.star_dotProduct_mulVec_comm ψ.ofLp ψ.ofLp)
  have hre_exp : RCLike.re (star w.ofLp ⬝ᵥ V.mulVec w.ofLp) =
      ‖⟪ψ, w⟫_ℂ‖ ^ 2 * RCLike.re (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp) +
        RCLike.re (star r.ofLp ⬝ᵥ V.mulVec r.ofLp) := by
    rw [hw_exp]
    have hre_sq : ((‖⟪ψ, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ).re = ‖⟪ψ, w⟫_ℂ‖ ^ 2 := Complex.ofReal_re _
    have him_sq : ((‖⟪ψ, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
    rw [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, hre_sq, him_sq, him_ψ, zero_mul,
      sub_zero]
    rfl
  by_cases hr0 : r = 0
  · have hnorm0 : ‖r‖ ^ 2 = 0 := by rw [hr0, norm_zero]; norm_num
    have hr_eval : star r.ofLp ⬝ᵥ V.mulVec r.ofLp = 0 := by simp [hr0]
    rw [← hr_sq, hnorm0, mul_zero]
    rw [hr_sq] at hnorm0
    rw [hre_exp, show ‖⟪ψ, w⟫_ℂ‖ ^ 2 = 1 by linarith, hr_eval, map_zero, add_zero, one_mul,
      sub_self]
  · let u : EuclideanSpace ℂ m := (‖r‖⁻¹ : ℝ) • r
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg r)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr0)]
    have hu_orth : ⟪ψ, u⟫_ℂ = 0 := by
      dsimp [u]; rw [← Complex.coe_smul, inner_smul_right, hψr, mul_zero]
    have hgap_u := hgap u hu_norm hu_orth
    have hru : RCLike.re (star r.ofLp ⬝ᵥ V.mulVec r.ofLp) =
        ‖r‖ ^ 2 * RCLike.re (star u.ofLp ⬝ᵥ V.mulVec u.ofLp) := by
      have hr_eq : r.ofLp = (‖r‖ : ℂ) • u.ofLp := by
        dsimp [u]
        change r.ofLp = (‖r‖ : ℂ) • (‖r‖⁻¹ : ℝ) • r.ofLp
        rw [← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr0)]
        simp
      rw [hr_eq, Matrix.mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      simp [RCLike.re_to_complex]
      ring
    rw [hre_exp, hru, ← hr_sq]
    have hdiff : RCLike.re (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp) -
        (‖⟪ψ, w⟫_ℂ‖ ^ 2 * RCLike.re (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp) +
          ‖r‖ ^ 2 * RCLike.re (star u.ofLp ⬝ᵥ V.mulVec u.ofLp)) =
        ‖r‖ ^ 2 * (RCLike.re (star ψ.ofLp ⬝ᵥ V.mulVec ψ.ofLp) -
          RCLike.re (star u.ofLp ⬝ᵥ V.mulVec u.ofLp)) := by
      rw [hr_sq]; ring
    rw [hdiff, mul_comm δ _]
    exact mul_le_mul_of_nonneg_left hgap_u (sq_nonneg _)

namespace QuantumGame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*} [∀ i, Fintype (d i)]
  [∀ i, DecidableEq (d i)] {Outcomes : Type*} [Fintype Outcomes] {G : QuantumGame ι d Outcomes}

/-- **Characterization of Variational Stability (`\label{eq:VS}`, `Body/GeneralGames.tex:14-21`)**:
every variationally stable strategy profile `Xstar` is a pure-state profile
`Xstar i = pureStateDensity (ψstar i)` with `‖ψstar i‖ = 1`, and each gradient
`G.payoffGrad i Xstar` has `ψstar i` as an eigenvector with a uniform spectral gap `Δ > 0` over
all unit vectors. -/
theorem IsVariationallyStable.isPure_and_spectralGap [∀ i, Nonempty (d i)]
    {Xstar : JointMatrix d} (hVS : G.IsVariationallyStable Xstar) :
    ∃ ψstar : ∀ i, EuclideanSpace ℂ (d i), (∀ i, ‖ψstar i‖ = 1) ∧
      (∀ i, Xstar i = pureStateDensity (ψstar i)) ∧
      ∃ Δ > 0, ∀ i, ∀ w : EuclideanSpace ℂ (d i), ‖w‖ = 1 →
        Δ * (1 - ‖⟪ψstar i, w⟫_ℂ‖ ^ 2) ≤
          RCLike.re (star (ψstar i).ofLp ⬝ᵥ (G.payoffGrad i Xstar).mulVec (ψstar i).ofLp) -
            RCLike.re (star w.ofLp ⬝ᵥ (G.payoffGrad i Xstar).mulVec w.ofLp) := by
  classical
  rw [isVariationallyStable_iff] at hVS
  rcases hVS with ⟨hXstar_mem, U, hU_nhds, hU⟩
  obtain ⟨r, hr0, hr_ball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hpure : ∀ i, ∃ ψ : EuclideanSpace ℂ (d i), ‖ψ‖ = 1 ∧ Xstar i = pureStateDensity ψ := by
    intro i
    have hXi_den := isDensityMatrix_of_mem_jointSpectraplex hXstar_mem i
    have hXi_herm := hXi_den.isHermitian
    have hsum1 : ∑ k : d i, hXi_herm.eigenvalues k = 1 := by
      have htr := hXi_den.re_trace
      rw [isHermitian_eq_sum_eigenvalues_pureStateDensity hXi_herm, Matrix.trace_sum, map_sum]
        at htr
      simpa [RCLike.smul_re, (isDensityMatrix_pureStateDensity_iff.mpr
        (hXi_herm.eigenvectorBasis.orthonormal.norm_eq_one _)).re_trace] using htr
    have hpos_ex : ∃ k₀ : d i, 0 < hXi_herm.eigenvalues k₀ := by
      by_contra hall
      push Not at hall
      have hle : ∑ k : d i, hXi_herm.eigenvalues k ≤ 0 := Finset.sum_nonpos fun k _ ↦ hall k
      linarith
    obtain ⟨k₀, hk₀⟩ := hpos_ex
    have hother_zero : ∀ k : d i, k ≠ k₀ → hXi_herm.eigenvalues k = 0 := by
      intro k hk_ne
      by_contra hk0
      have hk_pos : 0 < hXi_herm.eigenvalues k :=
        lt_of_le_of_ne (hXi_den.posSemidef.eigenvalues_nonneg k) (Ne.symm hk0)
      let D : Matrix (d i) (d i) ℂ :=
        pureStateDensity (hXi_herm.eigenvectorBasis k₀) -
          pureStateDensity (hXi_herm.eigenvectorBasis k)
      have hD_norm : ‖D‖ ^ 2 = 2 := by
        rw [norm_sq_pureStateDensity_sub (hXi_herm.eigenvectorBasis.orthonormal.norm_eq_one k₀)
          (hXi_herm.eigenvectorBasis.orthonormal.norm_eq_one k),
          hXi_herm.eigenvectorBasis.orthonormal.2 hk_ne.symm, norm_zero]; norm_num
      have hD_ne : D ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hD_norm; norm_num at hD_norm
      let ε : ℝ := min (min (hXi_herm.eigenvalues k₀) (hXi_herm.eigenvalues k)) (r / 4)
      have hε0 : 0 < ε := lt_min (lt_min hk₀ hk_pos) (div_pos hr0 (by positivity))
      have hpert : ∀ s ∈ ({1, -1} : Set ℝ),
          let M : Matrix (d i) (d i) ℂ := Xstar i + (s * ε) • D
          M.IsDensityMatrix ∧ ‖M - Xstar i‖ < r ∧ M ≠ Xstar i := by
        intro s hs
        have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
        let coeffs : d i → ℝ := fun j ↦
          if j = k₀ then hXi_herm.eigenvalues k₀ + s * ε
          else if j = k then hXi_herm.eigenvalues k - s * ε
          else hXi_herm.eigenvalues j
        have hc_nn : ∀ j, 0 ≤ coeffs j := fun j ↦ by
          have hε_k₀ : ε ≤ hXi_herm.eigenvalues k₀ := (min_le_left _ _).trans (min_le_left _ _)
          have hε_k : ε ≤ hXi_herm.eigenvalues k := (min_le_left _ _).trans (min_le_right _ _)
          dsimp [coeffs]
          split_ifs with h1 h2
          · rcases hs with rfl | rfl <;> linarith
          · rcases hs with rfl | rfl <;> linarith
          · exact hXi_den.posSemidef.eigenvalues_nonneg j
        have hc_sum : ∑ j : d i, coeffs j = 1 := by
          have hsub_sum : ∑ j : d i, (coeffs j - hXi_herm.eigenvalues j) = 0 := by
            have hterm (j : d i) : coeffs j - hXi_herm.eigenvalues j =
                if j = k₀ then s * ε else if j = k then -(s * ε) else 0 := by
              dsimp [coeffs]; split_ifs with h1 h2
              · subst h1; ring
              · subst h2; ring
              · ring
            simp_rw [hterm]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀),
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
            rw [← Finset.add_sum_erase (Finset.univ.erase k₀) _
              (Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ k⟩),
              ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
            have hrest : ∑ j ∈ (Finset.univ.erase k₀).erase k,
                (if j = k₀ then s * ε else if j = k then -(s * ε) else 0) = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by
                have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
                have hjk0 : j ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                simp [hjk, hjk0]
            rw [hrest]; ring
          rw [← hsum1, ← sub_eq_zero, ← Finset.sum_sub_distrib, hsub_sum]
        have hM_eq : Xstar i + (s * ε) • D =
            ∑ j : d i, coeffs j • pureStateDensity (hXi_herm.eigenvectorBasis j) := by
          nth_rw 1 [isHermitian_eq_sum_eigenvalues_pureStateDensity hXi_herm]
          symm
          rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
          have hterm (j : d i) :
              coeffs j • pureStateDensity (hXi_herm.eigenvectorBasis j) -
                hXi_herm.eigenvalues j • pureStateDensity (hXi_herm.eigenvectorBasis j) =
              if j = k₀ then (s * ε) • pureStateDensity (hXi_herm.eigenvectorBasis k₀)
              else if j = k then -(s * ε) • pureStateDensity (hXi_herm.eigenvectorBasis k)
              else 0 := by
            rw [← sub_smul]
            dsimp [coeffs]
            split_ifs with h1 h2
            · subst h1; simp
            · subst h2; rw [sub_sub_cancel_left, neg_smul]
            · simp
          simp_rw [hterm]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀),
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          rw [← Finset.add_sum_erase (Finset.univ.erase k₀) _
            (Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ k⟩),
            ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          have hrest : ∑ j ∈ (Finset.univ.erase k₀).erase k,
              (if j = k₀ then (s * ε) • pureStateDensity (hXi_herm.eigenvectorBasis k₀)
               else if j = k then -(s * ε) • pureStateDensity (hXi_herm.eigenvectorBasis k)
               else 0) = 0 := Finset.sum_eq_zero fun j hj ↦ by
            have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
            have hjk0 : j ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [hjk, hjk0]
          rw [hrest, add_zero, neg_smul, ← sub_eq_add_neg, ← smul_sub]
        have hM_den : (Xstar i + (s * ε) • D).IsDensityMatrix := by
          rw [hM_eq, Matrix.isDensityMatrix_iff]
          refine ⟨?_, ?_⟩
          · refine Finset.sum_induction _ (fun A : Matrix (d i) (d i) ℂ ↦ A.PosSemidef)
              (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun j _ ↦ ?_
            exact (posSemidef_pureStateDensity _).smul (hc_nn j)
          · rw [Matrix.trace_sum]
            simp_rw [Matrix.trace_smul, trace_pureStateDensity,
              hXi_herm.eigenvectorBasis.orthonormal.norm_eq_one _, one_pow, Complex.ofReal_one,
              Complex.real_smul, mul_one]
            exact_mod_cast hc_sum
        have hM_dist : ‖(Xstar i + (s * ε) • D) - Xstar i‖ < r := by
          have hD_le : ‖D‖ ≤ 2 := by nlinarith [norm_nonneg D]
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, hs_abs, one_mul,
            abs_of_pos hε0]
          have hε_r : ε ≤ r / 4 := min_le_right _ _
          nlinarith
        have hM_ne : Xstar i + (s * ε) • D ≠ Xstar i := fun heq ↦ by
          have h0 : (s * ε) • D = 0 := add_eq_left.mp heq
          rcases smul_eq_zero.mp h0 with hs0 | hD0
          · have hse : |s * ε| = ε := by rw [abs_mul, hs_abs, one_mul, abs_of_pos hε0]
            rw [hs0, abs_zero] at hse; linarith
          · exact hD_ne hD0
        exact ⟨hM_den, hM_dist, hM_ne⟩
      have htrace_neg : ∀ s ∈ ({1, -1} : Set ℝ),
          RCLike.re (G.payoffGrad i Xstar * ((s * ε) • D)).trace < 0 := fun s hs ↦ by
        obtain ⟨hM_den, hM_dist, hM_ne⟩ := hpert s hs
        let X : JointMatrix d :=
          WithLp.toLp 2 (Function.update Xstar.ofLp i (Xstar i + (s * ε) • D))
        have hX_mem : X ∈ jointSpectraplex d := mem_jointSpectraplex_of_forall fun j ↦ by
          dsimp [X]; by_cases hji : j = i
          · subst hji; simpa using hM_den
          · simpa [Function.update_of_ne hji] using
              isDensityMatrix_of_mem_jointSpectraplex hXstar_mem j
        have hX_dist : ‖X - Xstar‖ < r := by
          have hsq : ‖X - Xstar‖ ^ 2 = ‖(Xstar i + (s * ε) • D) - Xstar i‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
            · simp [X]
            · intro j _ hji; simp [X, Function.update_of_ne hji]
            · exact fun h ↦ absurd (Finset.mem_univ i) h
          have hnorm_eq : ‖X - Xstar‖ = ‖(Xstar i + (s * ε) • D) - Xstar i‖ :=
            (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
          linarith
        have hX_ne : X ≠ Xstar := fun heq ↦ hM_ne <| by
          have hi := congrArg (fun Z : JointMatrix d ↦ Z i) heq
          simpa [X] using hi
        have hvs := hU X ⟨hr_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hX_dist),
          hX_mem⟩ hX_ne
        have hsum_eq : ∑ j : ι, RCLike.re (G.payoffGrad j X * (X j - Xstar j)).trace =
            RCLike.re (G.payoffGrad i Xstar * ((s * ε) • D)).trace := by
          rw [Finset.sum_eq_single i]
          · simp [X]
          · intro j _ hji; simp [X, Function.update_of_ne hji]
          · exact fun h ↦ absurd (Finset.mem_univ i) h
        linarith
      have hpos := htrace_neg 1 (Or.inl rfl)
      have hneg := htrace_neg (-1) (Or.inr rfl)
      rw [one_mul, mul_smul_comm, Matrix.trace_smul, RCLike.smul_re] at hpos
      rw [neg_one_mul, neg_smul, mul_neg, mul_smul_comm, Matrix.trace_neg, Matrix.trace_smul,
        map_neg, RCLike.smul_re] at hneg
      linarith
    have hcoeff1 : hXi_herm.eigenvalues k₀ = 1 := by
      rw [← hsum1, Finset.sum_eq_single k₀ (fun k _ hk ↦ hother_zero k hk)
        (fun h ↦ absurd (Finset.mem_univ k₀) h)]
    refine ⟨hXi_herm.eigenvectorBasis k₀, hXi_herm.eigenvectorBasis.orthonormal.norm_eq_one k₀, ?_⟩
    have hspec_sum := isHermitian_eq_sum_eigenvalues_pureStateDensity hXi_herm
    rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by rw [hother_zero k hk, zero_smul])
        (fun h ↦ absurd (Finset.mem_univ k₀) h), hcoeff1, one_smul] at hspec_sum
    exact hspec_sum
  choose ψstar hψstar_norm hψstar_eq using hpure
  have hlocal_player : ∀ i, ∃ r_i > 0, ∀ M : Matrix (d i) (d i) ℂ,
      M.IsDensityMatrix → ‖M - pureStateDensity (ψstar i)‖ < r_i →
      M ≠ pureStateDensity (ψstar i) →
        RCLike.re (G.payoffGrad i Xstar * (M - pureStateDensity (ψstar i))).trace < 0 := by
    intro i
    refine ⟨r, hr0, fun M hM hM_dist hM_ne ↦ ?_⟩
    let X : JointMatrix d := WithLp.toLp 2 (Function.update Xstar.ofLp i M)
    have hX_mem : X ∈ jointSpectraplex d := mem_jointSpectraplex_of_forall fun j ↦ by
      dsimp [X]; by_cases hji : j = i
      · subst hji; simpa using hM
      · simpa [Function.update_of_ne hji] using
          isDensityMatrix_of_mem_jointSpectraplex hXstar_mem j
    have hX_dist : ‖X - Xstar‖ < r := by
      have hsq : ‖X - Xstar‖ ^ 2 = ‖M - pureStateDensity (ψstar i)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
        · simp [X, hψstar_eq i]
        · intro j _ hji; simp [X, Function.update_of_ne hji]
        · exact fun h ↦ absurd (Finset.mem_univ i) h
      have hnorm_eq : ‖X - Xstar‖ = ‖M - pureStateDensity (ψstar i)‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      linarith
    have hX_ne : X ≠ Xstar := fun heq ↦ hM_ne <| by
      have hi := congrArg (fun Z : JointMatrix d ↦ Z i) heq
      simpa [X, hψstar_eq i] using hi
    have hvs := hU X ⟨hr_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hX_dist),
      hX_mem⟩ hX_ne
    have hsum_eq : ∑ j : ι, RCLike.re (G.payoffGrad j X * (X j - Xstar j)).trace =
        RCLike.re (G.payoffGrad i Xstar * (M - pureStateDensity (ψstar i))).trace := by
      rw [Finset.sum_eq_single i]
      · simp [X, hψstar_eq i]
      · intro j _ hji; simp [X, Function.update_of_ne hji]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    linarith
  have hplayer_gap : ∀ i, ∃ δ_i > 0, ∀ w : EuclideanSpace ℂ (d i), ‖w‖ = 1 →
      δ_i * (1 - ‖⟪ψstar i, w⟫_ℂ‖ ^ 2) ≤
        RCLike.re (star (ψstar i).ofLp ⬝ᵥ (G.payoffGrad i Xstar).mulVec (ψstar i).ofLp) -
          RCLike.re (star w.ofLp ⬝ᵥ (G.payoffGrad i Xstar).mulVec w.ofLp) := fun i ↦ by
    have hVi := G.payoffGrad_isHermitian i fun j ↦
      (isDensityMatrix_of_mem_jointSpectraplex hXstar_mem j).isHermitian
    obtain ⟨horth0, δi, hδi0, hgap_i⟩ :=
      unit_orthogonal_rayleigh_gap_of_variationallyStable hVi (hψstar_norm i) (hlocal_player i)
    exact ⟨δi, hδi0, fun w hw ↦
      rayleigh_gap_of_orthogonal_eigenvector hVi (hψstar_norm i) horth0 hgap_i hw⟩
  choose δ hδ_pos hδ_gap using hplayer_gap
  by_cases hι : Nonempty ι
  · refine ⟨ψstar, hψstar_norm, hψstar_eq, Finset.univ.inf' Finset.univ_nonempty δ, ?_, ?_⟩
    · exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ_pos i
    · intro i w hw
      have hle : Finset.univ.inf' Finset.univ_nonempty δ ≤ δ i :=
        Finset.inf'_le δ (Finset.mem_univ i)
      have hnn : 0 ≤ 1 - ‖⟪ψstar i, w⟫_ℂ‖ ^ 2 := by
        have hcs : ‖⟪ψstar i, w⟫_ℂ‖ ≤ 1 := by
          calc ‖⟪ψstar i, w⟫_ℂ‖ ≤ ‖ψstar i‖ * ‖w‖ := norm_inner_le_norm _ _
            _ = 1 := by rw [hψstar_norm i, hw, mul_one]
        nlinarith [norm_nonneg ⟪ψstar i, w⟫_ℂ]
      exact (mul_le_mul_of_nonneg_right hle hnn).trans (hδ_gap i w hw)
  · refine ⟨ψstar, hψstar_norm, hψstar_eq, 1, one_pos, fun i ↦ absurd ⟨i⟩ hι⟩

/-- Every variationally stable strategy profile of a quantum game is a Nash equilibrium
(`Body/GeneralGames.tex:13-21`). -/
theorem IsVariationallyStable.isNashEquilibrium [∀ i, Nonempty (d i)] {Xstar : JointMatrix d}
    (hVS : G.IsVariationallyStable Xstar) : G.IsNashEquilibrium Xstar := by
  obtain ⟨ψstar, hψstar_norm, hψstar_eq, Δ, hΔ, hgap⟩ := hVS.isPure_and_spectralGap
  rw [isNashEquilibrium_iff]
  refine ⟨(G.isVariationallyStable_iff.mp hVS).1, fun i Z hZ ↦ ?_⟩
  have hZ_den := mem_spectraplex_iff.mp hZ
  have hZ_herm := hZ_den.isHermitian
  have hsum1 : ∑ k : d i, hZ_herm.eigenvalues k = 1 := by
    have htr := hZ_den.re_trace
    rw [isHermitian_eq_sum_eigenvalues_pureStateDensity hZ_herm, Matrix.trace_sum, map_sum] at htr
    simpa [RCLike.smul_re, (isDensityMatrix_pureStateDensity_iff.mpr
      (hZ_herm.eigenvectorBasis.orthonormal.norm_eq_one _)).re_trace] using htr
  rw [G.expectedPayoff_update_eq_re_trace_mul_payoffGrad,
    G.expectedPayoff_eq_re_trace_mul_payoffGrad, Matrix.trace_mul_comm Z,
    Matrix.trace_mul_comm (Xstar i), hψstar_eq i, trace_mul_pureStateDensity,
    re_trace_mul_eq_sum_eigenvalues_rayleigh hZ_herm]
  calc ∑ k : d i, hZ_herm.eigenvalues k *
          RCLike.re (star (hZ_herm.eigenvectorBasis k).ofLp ⬝ᵥ
            (G.payoffGrad i Xstar).mulVec (hZ_herm.eigenvectorBasis k).ofLp)
      ≤ ∑ k : d i, hZ_herm.eigenvalues k *
          RCLike.re (star (ψstar i).ofLp ⬝ᵥ (G.payoffGrad i Xstar).mulVec (ψstar i).ofLp) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hwk := hZ_herm.eigenvectorBasis.orthonormal.norm_eq_one k
        have hcs : ‖⟪ψstar i, hZ_herm.eigenvectorBasis k⟫_ℂ‖ ≤ 1 := by
          calc ‖⟪ψstar i, hZ_herm.eigenvectorBasis k⟫_ℂ‖
              ≤ ‖ψstar i‖ * ‖hZ_herm.eigenvectorBasis k‖ := norm_inner_le_norm _ _
            _ = 1 := by rw [hψstar_norm i, hwk, mul_one]
        have hnn : 0 ≤ 1 - ‖⟪ψstar i, hZ_herm.eigenvectorBasis k⟫_ℂ‖ ^ 2 := by
          nlinarith [norm_nonneg ⟪ψstar i, hZ_herm.eigenvectorBasis k⟫_ℂ]
        have hle := hgap i (hZ_herm.eigenvectorBasis k) hwk
        exact mul_le_mul_of_nonneg_left (by nlinarith) (hZ_den.posSemidef.eigenvalues_nonneg k)
    _ = RCLike.re (star (ψstar i).ofLp ⬝ᵥ (G.payoffGrad i Xstar).mulVec (ψstar i).ofLp) := by
        rw [← Finset.sum_mul, hsum1, one_mul]

end QuantumGame

end VariationalStabilityCharacterization

end Papers.arxiv_2311_02423
