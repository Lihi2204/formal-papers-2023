module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Rimerman, Nate Strawn, "Numerical
   Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing", arXiv:2304.13239,
   https://arxiv.org/abs/2304.13239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13239.IsometryOptimality
public import Papers.arxiv_2304_13239.SSQVEigenbasis

/-!
# Minimum Mean Spatial-Spectral Quadratic Variation (`mmssqv`) Minimizers

This module establishes the exact lower bound, attainment, and unique-minimizer characterization
for the mean spatial-spectral quadratic variation `mmssqv α x Φ` (`α > 0`) over `L²`-isometric
embeddings `Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1` (Section 3 of Rimerman and
Strawn, *Numerical Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing*,
`arXiv:2304.13239`, `numericalAndrews.tex`), using standard Lean axioms:

1. **`mmssqv` and `mmssqv_lower_bound`**: `mmssqv α x Φ` is bounded below by
   `n⁻¹ ∑_{m < d} λ_m(B_α) σ_m(X)²` via `thm1_quadForm_hermitian_l2Z` and `lemEvenOdd_quadForm`.
2. **`mmssqv_attained`**: every signed Sobolev eigenbasis embedding
   `y ↦ ∑ m, ⟪u_m, y⟫ (ε_m ssqvEigenSobolev hα m)` (`ε_m ∈ {1, -1}`) is an `L²`-isometry
   attaining the lower bound.
3. **`mmssqv_unique_minimizer` and `eq_sum_sign_ssqvEigenSobolev_of_minimizer`**: when the singular
   values of `dataMatrix x` are distinct and positive, an `L²`-isometry minimizes `mmssqv α x` iff
   `Φ (u_m) = ± ssqvEigenSobolev hα m` for all `m : Fin d`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace LinearPMap Matrix Real

namespace Papers.arxiv_2304_13239

local instance instFactZeroLtOneMMSSQVMin : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Mean spatial-spectral quadratic variation `MMSSQV(Φ)` of an embedding
`Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1` on a dataset `x_0, …, x_{n-1}`. -/
def mmssqv {d n : ℕ} (α : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, spatialSpectralQuadForm α (Φ (x i))

/-- Definitional expansion of `mmssqv`. -/
theorem mmssqv_def {d n : ℕ} (α : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1) :
    mmssqv α x Φ = (n : ℝ)⁻¹ * ∑ i : Fin n, spatialSpectralQuadForm α (Φ (x i)) := by
  unfold mmssqv; rfl

private lemma summable_abs_mul_ssqvEigenbasis_repr_sq {α : ℝ} (hα : 0 < α)
    (f : AddCircle.Sobolev 1 1) :
    Summable (fun m : ℕ ↦
      |ssqvEigenvalue hα m| *
        ‖(ssqvEigenbasis hα).repr
          (fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f)) m‖ ^ 2) := by
  let ψ := fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f)
  have hq : (wholeLineSSQVOp α).MemQuadFormDomain ψ := (lemEvenOdd_quadForm hα f).1
  obtain ⟨e₁, lam₁, he₁, hsum₁⟩ := (LinearPMap.memQuadFormDomain_def _ _).mp hq
  have hA := (isSelfAdjoint_wholeLineSSQVOp α).isFormalAdjoint
  have hlam : ssqvEigenvalue hα = lam₁ :=
    (isOrderedEigenbasis_ssqvEigenbasis hα).eq_of_isOrderedEigenbasis hA he₁
  refine hsum₁.congr fun m ↦ ?_
  have he_ne : e₁ m ≠ 0 := fun h0 ↦ by
    have hn := e₁.orthonormal.1 m
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have he_eig : wholeLineSSQVOp α ⟨e₁ m, he₁.mem_domain m⟩ =
      (ssqvEigenvalue hα m : ℂ) • e₁ m := by
    rw [hlam]
    exact he₁.apply_eq m
  have hs_eig : wholeLineSSQVOp α
      ⟨ssqvEigenbasis hα m, (isOrderedEigenbasis_ssqvEigenbasis hα).mem_domain m⟩ =
      (ssqvEigenvalue hα m : ℂ) • ssqvEigenbasis hα m :=
    (isOrderedEigenbasis_ssqvEigenbasis hα).apply_eq m
  obtain ⟨c, hc⟩ := wholeLineSSQVOp_eigenvector_collinear hα
    ⟨e₁ m, he₁.mem_domain m⟩
    ⟨ssqvEigenbasis hα m, (isOrderedEigenbasis_ssqvEigenbasis hα).mem_domain m⟩
    he_ne he_eig hs_eig
  dsimp only at hc
  have hcnorm : ‖c‖ = 1 := by
    have hn := congrArg norm hc
    rw [(ssqvEigenbasis hα).orthonormal.1 m, norm_smul, e₁.orthonormal.1 m, mul_one] at hn
    exact hn.symm
  have hrepr : (ssqvEigenbasis hα).repr ψ m = star c * e₁.repr ψ m := by
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, hc, inner_smul_left,
      RCLike.star_def]
  rw [hrepr, norm_mul, norm_star, hcnorm, one_mul, hlam]

/-- **MMSSQV lower bound**: for every `α > 0`, dataset `x_0, …, x_{n-1} ∈ ℝ^d`, and
`L²`-isometric `Φ : ℝ^d → AddCircle.Sobolev 1 1`, `mmssqv α x Φ` is at least
`n⁻¹ ∑_{m < d} λ_m(B_α) σ_m(X)²`. -/
theorem mmssqv_lower_bound {d n : ℕ} {α : ℝ} (hα : 0 < α) (hn : 0 < n)
    (Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1)
    (hiso : ∀ y : EuclideanSpace ℝ (Fin d), ‖AddCircle.Sobolev.toLp 1 1 (Φ y)‖ = ‖y‖)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ m : Fin d,
        (wholeLineSSQVOp α).sortedEigenvalue m * sigmaPad (dataMatrix x) m ^ 2 ≤
      mmssqv α x Φ := by
  let Ψ := sobolevToFourierIso Φ hiso
  have hsum : ∀ i : Fin n, Summable (fun m : ℕ ↦
      |ssqvEigenvalue hα m| * ‖(ssqvEigenbasis hα).repr (Ψ (x i)) m‖ ^ 2) := fun i ↦ by
    simpa only [Ψ, sobolevToFourierIso_apply] using
      summable_abs_mul_ssqvEigenbasis_repr_sq hα (Φ (x i))
  have hherm : ∀ (y : EuclideanSpace ℝ (Fin d)) (k : ℤ), Ψ y (-k) = star (Ψ y k) :=
    fun y k ↦ by
      dsimp only [Ψ]
      rw [sobolevToFourierIso_apply]
      exact fourierSeqCLM_neg _ k
  have hlb := thm1_quadForm_hermitian_l2Z (isSelfAdjoint_wholeLineSSQVOp α).isFormalAdjoint
    (isOrderedEigenbasis_ssqvEigenbasis hα) Ψ x hsum hherm
  have hrhs : ∑ i : Fin n, (wholeLineSSQVOp α).spectralQuadForm (Ψ (x i)) =
      ∑ i : Fin n, spatialSpectralQuadForm α (Φ (x i)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      simpa only [Ψ, sobolevToFourierIso_apply] using
        (lemEvenOdd_quadForm hα (Φ (x i))).2.2.2.1.symm
  rw [hrhs] at hlb
  rw [mmssqv_def]
  exact mul_le_mul_of_nonneg_left hlb (inv_pos.mpr (Nat.cast_pos.mpr hn)).le

private lemma orthonormal_toLp_signed_ssqvEigenSobolev {d : ℕ} {α : ℝ} (hα : 0 < α)
    (ε : Fin d → ℝ) (hε : ∀ m : Fin d, ε m = 1 ∨ ε m = -1) :
    Orthonormal ℝ (fun m : Fin d ↦ AddCircle.Sobolev.toLp 1 1 (ε m • ssqvEigenSobolev hα m)) :=
  by
  rw [orthonormal_iff_ite]
  intro m₁ m₂
  rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
    orthonormal_iff_ite.mp (orthonormal_toLp_ssqvEigenSobolev hα) m₁.1 m₂.1]
  by_cases h12 : m₁ = m₂
  · subst h12
    simp only [↓reduceIte, mul_one]
    rcases hε m₁ with h | h <;> rw [h] <;> norm_num
  · have hval : m₁.1 ≠ m₂.1 := Fin.val_ne_of_ne h12
    simp [h12, hval]

/-- **MMSSQV attainment**: for every `α > 0`, dataset `x`, and sign vector `ε : Fin d → {1, -1}`,
the PCA-aligned embedding `Φ_ε(y) = ∑ m, ⟪u_m, y⟫ (ε_m φ_m)` using the first `d` Sobolev
eigenfunctions `ssqvEigenSobolev hα m` is an `L²`-isometry attaining the lower bound of
`mmssqv_lower_bound`. -/
theorem mmssqv_attained {d n : ℕ} {α : ℝ} (hα : 0 < α) (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (ε : Fin d → ℝ) (hε : ∀ m : Fin d, ε m = 1 ∨ ε m = -1) :
    let u := leftSingularBasis (dataMatrix x)
    let φ : Fin d → AddCircle.Sobolev 1 1 := fun m ↦ ε m • ssqvEigenSobolev hα m
    let Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1 :=
      { toFun y := ∑ m : Fin d, ⟪u m, y⟫_ℝ • φ m
        map_add' y z := by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
        map_smul' r y := by
          simp only [inner_smul_right, RingHom.id_apply, smul_smul, Finset.smul_sum] }
    (∀ y : EuclideanSpace ℝ (Fin d), ‖AddCircle.Sobolev.toLp 1 1 (Φ y)‖ = ‖y‖) ∧
      mmssqv α x Φ =
        (n : ℝ)⁻¹ * ∑ m : Fin d,
          (wholeLineSSQVOp α).sortedEigenvalue m * sigmaPad (dataMatrix x) m ^ 2 := by
  intro u φ Φ
  have hφ_ortho : Orthonormal ℝ (fun m : Fin d ↦ AddCircle.Sobolev.toLp 1 1 (φ m)) :=
    orthonormal_toLp_signed_ssqvEigenSobolev hα ε hε
  have hiso : ∀ y : EuclideanSpace ℝ (Fin d), ‖AddCircle.Sobolev.toLp 1 1 (Φ y)‖ = ‖y‖ :=
    fun y ↦ by
      have htoLp : AddCircle.Sobolev.toLp 1 1 (Φ y) =
          isoOfBasis u (fun m ↦ AddCircle.Sobolev.toLp 1 1 (φ m)) hφ_ortho y := by
        simp [Φ, map_sum, map_smul, isoOfBasis_apply]
      rw [htoLp, (isoOfBasis u (fun m ↦ AddCircle.Sobolev.toLp 1 1 (φ m)) hφ_ortho).norm_map]
  refine ⟨hiso, ?_⟩
  let φf : AddCircle.Sobolev 1 1 → lp (fun _ : ℤ ↦ ℂ) 2 := fun f ↦
    fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f)
  have hΨ_x : ∀ i : Fin n, φf (Φ (x i)) = ∑ m : Fin d,
      ((⟪u m, x i⟫_ℝ * ε m : ℝ) : ℂ) • ssqvEigenbasis hα m.1 := fun i ↦ by
    change fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1)
      (∑ m : Fin d, ⟪u m, x i⟫_ℝ • (ε m • ssqvEigenSobolev hα m.1))) = _
    simp only [map_sum, map_smul, fourierSeqCLM_ssqvEigenSobolev]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_smul]
    exact (Complex.coe_smul _ _).symm
  have hdom_x : ∀ i : Fin n, φf (Φ (x i)) ∈ (wholeLineSSQVOp α).domain := fun i ↦ by
    rw [hΨ_x i]
    exact Submodule.sum_mem _ fun m _ ↦
      (wholeLineSSQVOp α).domain.smul_mem _
        ((isOrderedEigenbasis_ssqvEigenbasis hα).mem_domain m.1)
  have hterm : ∀ i : Fin n,
      spatialSpectralQuadForm α (Φ (x i)) =
        ∑ m : Fin d, (wholeLineSSQVOp α).sortedEigenvalue m.1 * ⟪u m, x i⟫_ℝ ^ 2 := fun i ↦ by
    have hsp := (spatialSpectralQuadForm_eq_re_inner hα.le (Φ (x i)) (hdom_x i)).2.2.1
    rw [hsp]
    have hsub : (⟨φf (Φ (x i)), hdom_x i⟩ : (wholeLineSSQVOp α).domain) =
        ∑ m : Fin d, ((⟪u m, x i⟫_ℝ * ε m : ℝ) : ℂ) •
          ⟨ssqvEigenbasis hα m.1, (isOrderedEigenbasis_ssqvEigenbasis hα).mem_domain m.1⟩ := by
      ext1
      rw [Submodule.coe_sum]
      simp only [SetLike.val_smul]
      exact hΨ_x i
    have hAx : (wholeLineSSQVOp α ⟨φf (Φ (x i)), hdom_x i⟩ : lp (fun _ : ℤ ↦ ℂ) 2) =
        ∑ m : Fin d,
          ((⟪u m, x i⟫_ℝ * ε m * ssqvEigenvalue hα m.1 : ℝ) : ℂ) • ssqvEigenbasis hα m.1 := by
      have h2 := congrArg (fun z : (wholeLineSSQVOp α).domain ↦
        ((wholeLineSSQVOp α).toFun z : lp (fun _ : ℤ ↦ ℂ) 2)) hsub
      rw [map_sum] at h2
      change (wholeLineSSQVOp α ⟨φf (Φ (x i)), hdom_x i⟩ : lp (fun _ : ℤ ↦ ℂ) 2) = _ at h2
      rw [h2]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      change (wholeLineSSQVOp α (((⟪u m, x i⟫_ℝ * ε m : ℝ) : ℂ) •
          ⟨ssqvEigenbasis hα m.1, (isOrderedEigenbasis_ssqvEigenbasis hα).mem_domain m.1⟩) :
          lp (fun _ : ℤ ↦ ℂ) 2) = _
      rw [LinearPMap.map_smul, (isOrderedEigenbasis_ssqvEigenbasis hα).apply_eq m.1,
        smul_smul, ← Complex.ofReal_mul]
    change RCLike.re
        ⟪φf (Φ (x i)), (wholeLineSSQVOp α ⟨φf (Φ (x i)), hdom_x i⟩ : lp (fun _ : ℤ ↦ ℂ) 2)⟫_ℂ =
      _
    rw [hAx, hΨ_x i, sum_inner, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single m]
    · have hε_sq : ε m * ε m = 1 := by rcases hε m with h | h <;> rw [h] <;> norm_num
      rw [inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp (ssqvEigenbasis hα).orthonormal m.1 m.1,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, Complex.conj_ofReal,
        ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re,
        sortedEigenvalue_wholeLineSSQVOp_eq hα]
      calc (⟪u m, x i⟫_ℝ * ε m) * (⟪u m, x i⟫_ℝ * ε m * ssqvEigenvalue hα m.1)
          = ssqvEigenvalue hα m.1 * ⟪u m, x i⟫_ℝ ^ 2 * (ε m * ε m) := by ring
        _ = ssqvEigenvalue hα m.1 * ⟪u m, x i⟫_ℝ ^ 2 := by rw [hε_sq, mul_one]
    · intro l _ hlm
      have hne : m.1 ≠ l.1 := Fin.val_ne_of_ne hlm.symm
      rw [inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp (ssqvEigenbasis hα).orthonormal m.1 l.1,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hn0 : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  rw [mmssqv_def]
  simp_rw [hterm]
  rw [Finset.sum_comm, mul_right_inj' hn0]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.mul_sum]
  have hsq := sum_inner_leftSingularVec_mul x m m
  simp only [↓reduceIte, ← sq, ← leftSingularBasis_apply] at hsq
  rw [hsq]

/-- **MMSSQV unique minimizer characterization**: when `sigmaPad (dataMatrix x)` is strictly
decreasing and positive, an `L²`-isometric `Φ : ℝ^d → AddCircle.Sobolev 1 1` minimizes
`mmssqv α x` (`α > 0`) iff `Φ (u_m) = ± ssqvEigenSobolev hα m` for every `m : Fin d`. -/
theorem mmssqv_unique_minimizer {d n : ℕ} {α : ℝ} (hα : 0 < α) (hn : 0 < n)
    (Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1)
    (hiso : ∀ y : EuclideanSpace ℝ (Fin d), ‖AddCircle.Sobolev.toLp 1 1 (Φ y)‖ = ‖y‖)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hstrict : StrictAnti (sigmaPad (dataMatrix x)))
    (hpos : ∀ m : Fin d, 0 < sigmaPad (dataMatrix x) m) :
    mmssqv α x Φ =
        (n : ℝ)⁻¹ * ∑ m : Fin d,
          (wholeLineSSQVOp α).sortedEigenvalue m * sigmaPad (dataMatrix x) m ^ 2 ↔
      ∀ m : Fin d,
        Φ (leftSingularVec (dataMatrix x) m) = ssqvEigenSobolev hα m ∨
          Φ (leftSingularVec (dataMatrix x) m) = -ssqvEigenSobolev hα m := by
  have hn_inv : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  by_cases hd : d = 0
  · subst hd
    rw [mmssqv_def, mul_right_inj' hn_inv]
    constructor
    · intro _ m; exact Fin.elim0 m
    · intro _
      have hx0 : ∀ i : Fin n, x i = 0 := fun i ↦ Subsingleton.elim _ _
      simp [hx0, map_zero, spatialSpectralQuadForm_def]
  · let Ψ := sobolevToFourierIso Φ hiso
    have hsum : ∀ i : Fin n, Summable (fun m : ℕ ↦
        |ssqvEigenvalue hα m| * ‖(ssqvEigenbasis hα).repr (Ψ (x i)) m‖ ^ 2) := fun i ↦ by
      simpa only [Ψ, sobolevToFourierIso_apply] using
        summable_abs_mul_ssqvEigenbasis_repr_sq hα (Φ (x i))
    have hherm : ∀ (y : EuclideanSpace ℝ (Fin d)) (k : ℤ), Ψ y (-k) = star (Ψ y k) :=
      fun y k ↦ by
        dsimp only [Ψ]
        rw [sobolevToFourierIso_apply]
        exact fourierSeqCLM_neg _ k
    have him := inner_im_zero_of_hermitian_l2Z Ψ hherm
    have heq := thm1_quadForm_unique_minimizer (isSelfAdjoint_wholeLineSSQVOp α).isFormalAdjoint
      (isOrderedEigenbasis_ssqvEigenbasis hα) Ψ x hsum him hstrict hpos
    have hquad_eq :
        ∑ i : Fin n, (wholeLineSSQVOp α).spectralQuadForm (Ψ (x i)) =
          ∑ i : Fin n, spatialSpectralQuadForm α (Φ (x i)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simpa only [Ψ, sobolevToFourierIso_apply] using
          (lemEvenOdd_quadForm hα (Φ (x i))).2.2.2.1.symm
    rw [mmssqv_def, mul_right_inj' hn_inv, ← hquad_eq]
    refine heq.trans (forall_congr' fun m ↦ ?_)
    constructor
    · rintro ⟨hm, heig⟩
      have hnorm : ‖Ψ (leftSingularVec (dataMatrix x) m)‖ = 1 := by
        rw [Ψ.norm_map, ← leftSingularBasis_apply]
        exact (leftSingularBasis (dataMatrix x)).orthonormal.1 m
      have hpm := wholeLineSSQVOp_hermitian_unit_eigenvector_eq hα ⟨_, hm⟩ hnorm
        (hherm (leftSingularVec (dataMatrix x) m)) heig
      dsimp only [Ψ] at hpm
      exact eq_or_neg_ssqvEigenSobolev_of_fourier hα
        (hpm.imp
          (fun h ↦ (sobolevToFourierIso_apply Φ hiso _).symm.trans h)
          (fun h ↦ (sobolevToFourierIso_apply Φ hiso _).symm.trans h))
    · intro hpm
      have hΨ_pm : Ψ (leftSingularVec (dataMatrix x) m) = ssqvEigenbasis hα m.1 ∨
          Ψ (leftSingularVec (dataMatrix x) m) = -ssqvEigenbasis hα m.1 := by
        rcases hpm with h | h
        · left; simp [Ψ, sobolevToFourierIso_apply, h, fourierSeqCLM_ssqvEigenSobolev]
        · right; simp [Ψ, sobolevToFourierIso_apply, h, fourierSeqCLM_ssqvEigenSobolev]
      have hdom_m := (isOrderedEigenbasis_ssqvEigenbasis hα).mem_domain m.1
      have heig_m : wholeLineSSQVOp α ⟨ssqvEigenbasis hα m.1, hdom_m⟩ =
          ((wholeLineSSQVOp α).sortedEigenvalue m.1 : ℂ) • ssqvEigenbasis hα m.1 := by
        rw [sortedEigenvalue_wholeLineSSQVOp_eq hα]
        exact (isOrderedEigenbasis_ssqvEigenbasis hα).apply_eq m.1
      rcases hΨ_pm with h | h
      · have hdom : Ψ (leftSingularVec (dataMatrix x) m) ∈ (wholeLineSSQVOp α).domain := by
          rw [h]; exact hdom_m
        refine ⟨hdom, ?_⟩
        have hsub : (⟨Ψ (leftSingularVec (dataMatrix x) m), hdom⟩ :
            (wholeLineSSQVOp α).domain) = ⟨ssqvEigenbasis hα m.1, hdom_m⟩ := Subtype.ext h
        exact (congrArg (wholeLineSSQVOp α) hsub).trans
          (heig_m.trans (congrArg _ h.symm))
      · have hdom : Ψ (leftSingularVec (dataMatrix x) m) ∈ (wholeLineSSQVOp α).domain := by
          rw [h]; exact (wholeLineSSQVOp α).domain.neg_mem hdom_m
        refine ⟨hdom, ?_⟩
        have hsub : (⟨Ψ (leftSingularVec (dataMatrix x) m), hdom⟩ :
            (wholeLineSSQVOp α).domain) = -⟨ssqvEigenbasis hα m.1, hdom_m⟩ := Subtype.ext h
        exact (congrArg (wholeLineSSQVOp α) hsub).trans
          ((LinearPMap.map_neg _ _).trans
            (by rw [heig_m]; exact (smul_neg _ _).symm.trans (congrArg _ h.symm)))

/-- Expresses any `Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1` satisfying
`Φ (u_m) = ± ssqvEigenSobolev hα m` in canonical sign-vector form
`Φ y = ∑ m, ⟪u_m, y⟫_ℝ • (ε m • ssqvEigenSobolev hα m)`. -/
theorem eq_sum_sign_ssqvEigenSobolev_of_minimizer {d n : ℕ} {α : ℝ} (hα : 0 < α)
    (Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hpm : ∀ m : Fin d,
      Φ (leftSingularVec (dataMatrix x) m) = ssqvEigenSobolev hα m ∨
        Φ (leftSingularVec (dataMatrix x) m) = -ssqvEigenSobolev hα m) :
    ∃ ε : Fin d → ℝ, (∀ m : Fin d, ε m = 1 ∨ ε m = -1) ∧
      ∀ y : EuclideanSpace ℝ (Fin d),
        Φ y = ∑ m : Fin d, ⟪leftSingularBasis (dataMatrix x) m, y⟫_ℝ •
          (ε m • ssqvEigenSobolev hα m.1) := by
  classical
  let ε : Fin d → ℝ := fun m ↦
    if Φ (leftSingularVec (dataMatrix x) m) = ssqvEigenSobolev hα m.1 then 1 else -1
  have hε : ∀ m : Fin d, ε m = 1 ∨ ε m = -1 := fun m ↦ by
    dsimp only [ε]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hΦ_m : ∀ m : Fin d, Φ (leftSingularBasis (dataMatrix x) m) =
      ε m • ssqvEigenSobolev hα m.1 := fun m ↦ by
    rw [leftSingularBasis_apply]
    dsimp only [ε]
    split_ifs with h1
    · rw [h1, one_smul]
    · have hneg := (hpm m).resolve_left h1
      rw [hneg, neg_one_smul]
  refine ⟨ε, hε, fun y ↦ ?_⟩
  have hy : y = ∑ m : Fin d, ⟪leftSingularBasis (dataMatrix x) m, y⟫_ℝ •
      leftSingularBasis (dataMatrix x) m :=
    ((leftSingularBasis (dataMatrix x)).sum_repr' y).symm
  conv_lhs => rw [hy]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, hΦ_m m]

end Papers.arxiv_2304_13239
