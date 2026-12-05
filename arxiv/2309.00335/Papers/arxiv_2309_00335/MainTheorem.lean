module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hironobu Yoshida, "Uniqueness of steady
   states of Gorini-Kossakowski-Sudarshan-Lindblad equations: a simple proof", arXiv:2309.00335
   (v1), https://arxiv.org/abs/2309.00335v1, DOI: https://doi.org/10.1103/PhysRevA.109.022218.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00335.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniqueness and Existence of Steady States of GKSL Equations

This module proves the main uniqueness and positivity results for non-equilibrium steady states
(NESSs) of finite-dimensional Gorini-Kossakowski-Sudarshan-Lindblad (GKSL) equations, together
with finite-dimensional existence of a NESS and Frigerio's commutant characterization.

## Main declarations

* `Papers.arxiv_2309_00335.adjoin_conjTranspose_eq_top_iff` and
  `Papers.arxiv_2309_00335.adjoin_effectiveHamiltonian_ad_eq_top_iff`: equivalence between
  algebraic generation by $\{H - \frac{i}{2}\sum_m L_m^\dagger L_m, L_m\}$ and by its adjoint
  set $\{H + \frac{i}{2}\sum_m L_m^\dagger L_m, L_m^\dagger\}$.
* `Papers.arxiv_2309_00335.posDef_or_eq_zero_of_lindbladian_eq_zero`: Lemma 2 (`lem:main2`),
  showing every positive semidefinite operator in $\ker \hat{\mathcal{L}}$ is positive definite
  or zero under the algebraic generation condition.
* `Papers.arxiv_2309_00335.unique_isNESS_and_posDef`: Theorem 1 (`thm:main1`), establishing
  uniqueness and strict positive definiteness of the NESS.
* `Papers.arxiv_2309_00335.unique_isNESS_eq_one_div_card_of_isHermitian`: Corollary 3
  (`cor:main3`), specializing uniqueness to $\mathbb{I}_d / d$ when all $L_m$ are Hermitian.
* `Papers.arxiv_2309_00335.exists_isNESS`: existence of a NESS in finite dimensions via a
  first-order Kraus/Trotter product approximation to $e^{t\hat{\mathcal{L}}}$ and Cesàro
  compactness.
* `Papers.arxiv_2309_00335.centralizer_eq_scalars_iff_adjoin_eq_top` and
  `Papers.arxiv_2309_00335.centralizer_eq_scalars_of_unique_posDef_isNESS`: Appendix A
  (`sec:frigerio`), characterizing the commutant and proving Frigerio's necessity direction.

## Source correspondence

* Section 1: finite-dimensional existence of at least one NESS.
* Section 2 (`lem:main2`, `thm:main1`, `cor:main3`): kernel invariance, Rayleigh-quotient
  interpolation, uniqueness, and positive definiteness of the NESS.
* Appendix A (`sec:frigerio`): commutant characterization and Frigerio's criterion when a
  unique positive definite NESS exists.
* Formalized from `arXiv:2309.00335v1` (`uniqueness_Lindblad.tex`).

## Formalization Notes

None.
-/

@[expose] public section
open scoped ComplexOrder Matrix InnerProductSpace
namespace Papers.arxiv_2309_00335
section Generation
variable {n ι : Type*} [Fintype n] [DecidableEq n]
/-- Conjugate-transposing a generating set preserves generation of the full matrix algebra
`Matrix n n ℂ`. -/
theorem adjoin_conjTranspose_eq_top_iff (S : Set (Matrix n n ℂ)) :
    Algebra.adjoin ℂ (Matrix.conjTranspose '' S) = ⊤ ↔ Algebra.adjoin ℂ S = ⊤ := by
  suffices h : ∀ T : Set (Matrix n n ℂ),
      Algebra.adjoin ℂ T = ⊤ → Algebra.adjoin ℂ (Matrix.conjTranspose '' T) = ⊤ by
    refine ⟨fun hS ↦ ?_, h S⟩
    have hSS : Matrix.conjTranspose '' (Matrix.conjTranspose '' S) = S := by
      ext M; simp only [Set.mem_image, exists_exists_and_eq_and, Matrix.conjTranspose_conjTranspose,
        exists_eq_right]
    simpa [hSS] using h (Matrix.conjTranspose '' S) hS
  intro T hT; rw [eq_top_iff]; intro M _
  have hM : Mᴴ ∈ Algebra.adjoin ℂ T := hT ▸ trivial
  suffices key : ∀ X ∈ Algebra.adjoin ℂ T, Xᴴ ∈ Algebra.adjoin ℂ (Matrix.conjTranspose '' T) by
    simpa using key Mᴴ hM
  intro X hX
  induction hX using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
  | algebraMap r =>
    have hmap : (algebraMap ℂ (Matrix n n ℂ) r)ᴴ = algebraMap ℂ (Matrix n n ℂ) (star r) := by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.algebraMap_eq_diagonal,
        Matrix.diagonal_apply, eq_comm]; split_ifs <;> simp
    rw [hmap]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ ihx ihy => rw [Matrix.conjTranspose_add]; exact add_mem ihx ihy
  | mul x y _ _ ihx ihy => rw [Matrix.conjTranspose_mul]; exact mul_mem ihy ihx
/-- When `H` is Hermitian, `{H - (I / 2) • ∑ m, (L m)ᴴ * L m, L m}` generates `Matrix n n ℂ`
if and only if `{H + (I / 2) • ∑ m, (L m)ᴴ * L m, (L m)ᴴ}` does. -/
theorem adjoin_effectiveHamiltonian_ad_eq_top_iff [Fintype ι]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (L : ι → Matrix n n ℂ) :
    Algebra.adjoin ℂ (insert (H - (Complex.I / 2) • ∑ m, (L m)ᴴ * L m) (Set.range L)) = ⊤ ↔
      Algebra.adjoin ℂ
        (insert (H + (Complex.I / 2) • ∑ m, (L m)ᴴ * L m) (Set.range fun m ↦ (L m)ᴴ)) = ⊤ := by
  have hadj : (H - (Complex.I / 2) • ∑ m, (L m)ᴴ * L m)ᴴ =
      H + (Complex.I / 2) • ∑ m, (L m)ᴴ * L m := by
    have hsum : (∑ m : ι, (L m)ᴴ * L m)ᴴ = ∑ m : ι, (L m)ᴴ * L m := by
      simp [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul]
    have hstar : star (Complex.I / 2) = -(Complex.I / 2) := by simp [div_eq_mul_inv]
    rw [Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul, hstar, hsum, neg_smul,
      sub_neg_eq_add]
  have himg : Matrix.conjTranspose ''
      insert (H - (Complex.I / 2) • ∑ m, (L m)ᴴ * L m) (Set.range L) =
      insert (H + (Complex.I / 2) • ∑ m, (L m)ᴴ * L m) (Set.range fun m ↦ (L m)ᴴ) := by
    rw [Set.image_insert_eq, hadj, ← Set.range_comp]; rfl
  rw [← himg, adjoin_conjTranspose_eq_top_iff]
end Generation
section RayleighHelpers
variable {n : Type*} [Fintype n]

private lemma rayleigh_re_eq_self {A : Matrix n n ℂ} (hA : A.IsHermitian) (v : n → ℂ) :
    ((RCLike.re (star v ⬝ᵥ A *ᵥ v) : ℝ) : ℂ) = star v ⬝ᵥ A *ᵥ v :=
  Complex.conj_eq_iff_re.mp (hA.star_dotProduct_mulVec_comm v v)

private lemma rayleigh_re_bound (A : Matrix n n ℂ) {v : n → ℂ} (hv : ‖v‖ = 1) :
    |RCLike.re (star v ⬝ᵥ A *ᵥ v)| ≤ ∑ i : n, ∑ j : n, ‖A i j‖ := by
  have hvi : ∀ i : n, ‖v i‖ ≤ 1 := fun i ↦ (norm_le_pi_norm v i).trans hv.le
  calc
    |RCLike.re (star v ⬝ᵥ A *ᵥ v)| ≤ ‖star v ⬝ᵥ A *ᵥ v‖ := Complex.abs_re_le_norm _
    _ = ‖∑ i : n, star (v i) * ∑ j : n, A i j * v j‖ := by simp [dotProduct, Matrix.mulVec]
    _ ≤ ∑ i : n, ‖star (v i) * ∑ j : n, A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ i : n, ∑ j : n, ‖A i j‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_mul, norm_star]
      calc
        ‖v i‖ * ‖∑ j : n, A i j * v j‖ ≤ 1 * ∑ j : n, ‖A i j * v j‖ :=
          mul_le_mul (hvi i) (norm_sum_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ ∑ j : n, ‖A i j‖ := by
          rw [one_mul]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (hvi j)

private lemma rayleigh_re_scale_norm (A : Matrix n n ℂ) {v : n → ℂ} (hv : v ≠ 0) :
    let w : n → ℂ := (‖v‖ : ℂ)⁻¹ • v
    ‖w‖ = 1 ∧ RCLike.re (star v ⬝ᵥ A *ᵥ v) = ‖v‖ ^ 2 * RCLike.re (star w ⬝ᵥ A *ᵥ w) := by
  dsimp only
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hnvC : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnv
  have hv_eq : v = (‖v‖ : ℂ) • ((‖v‖ : ℂ)⁻¹ • v) := by simp [smul_smul, mul_inv_cancel₀ hnvC]
  refine ⟨by simp [norm_smul, hnv], ?_⟩
  have hcalc : star v ⬝ᵥ A *ᵥ v =
      ((‖v‖ ^ 2 : ℝ) : ℂ) * (star ((‖v‖ : ℂ)⁻¹ • v) ⬝ᵥ A *ᵥ ((‖v‖ : ℂ)⁻¹ • v)) := by
    conv_lhs => rw [hv_eq]
    simp [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, sq]; ring
  rw [hcalc]
  change (((‖v‖ ^ 2 : ℝ) : ℂ) * (star ((‖v‖ : ℂ)⁻¹ • v) ⬝ᵥ A *ᵥ ((‖v‖ : ℂ)⁻¹ • v))).re =
    ‖v‖ ^ 2 * (star ((‖v‖ : ℂ)⁻¹ • v) ⬝ᵥ A *ᵥ ((‖v‖ : ℂ)⁻¹ • v)).re
  exact Complex.re_ofReal_mul _ _

private lemma posSemidef_of_sphere_rayleigh_nonneg {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hsphere : ∀ w : n → ℂ, ‖w‖ = 1 → 0 ≤ RCLike.re (star w ⬝ᵥ A *ᵥ w)) :
    A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨hw_norm, hre_eq⟩ := rayleigh_re_scale_norm A hv
  rw [← rayleigh_re_eq_self hA v, Complex.nonneg_iff, hre_eq]
  exact ⟨mul_nonneg (sq_nonneg _) (hsphere _ hw_norm), rfl⟩

omit [Fintype n] in
private lemma exists_pos_smul_add_posDef [Finite n] [Nonempty n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.IsHermitian) :
    ∃ ε : ℝ, 0 < ε ∧ (A + (ε : ℂ) • B).PosDef := by
  have := Fintype.ofFinite n
  let S : Set (n → ℂ) := Metric.sphere (0 : n → ℂ) 1
  have hS_compact : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := ⟨fun _ ↦ (1 : ℂ), by simp [S, pi_norm_const]⟩
  have hcont : Continuous fun v : n → ℂ ↦ RCLike.re (star v ⬝ᵥ A *ᵥ v) := by fun_prop
  obtain ⟨vmin, hvminS, hvmin⟩ := hS_compact.exists_isMinOn hS_ne hcont.continuousOn
  have hvmin_ne : vmin ≠ 0 := fun h0 ↦ by simp [S, h0] at hvminS
  set μ : ℝ := RCLike.re (star vmin ⬝ᵥ A *ᵥ vmin)
  have hμ : 0 < μ := hA.re_dotProduct_pos hvmin_ne
  set C : ℝ := ∑ i : n, ∑ j : n, ‖B i j‖
  refine ⟨μ / (C + 1), div_pos hμ (by positivity), ?_⟩
  set ε : ℝ := μ / (C + 1)
  have hherm : (A + (ε : ℂ) • B).IsHermitian :=
    hA.isHermitian.add (IsSelfAdjoint.smul (Complex.conj_ofReal ε) hB)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv ↦ ?_
  obtain ⟨hw1, hre_eq⟩ := rayleigh_re_scale_norm (A + (ε : ℂ) • B) hv
  set w : n → ℂ := (‖v‖ : ℂ)⁻¹ • v
  have hqw : 0 < RCLike.re (star w ⬝ᵥ (A + (ε : ℂ) • B) *ᵥ w) := by
    have hlin : RCLike.re (star w ⬝ᵥ (A + (ε : ℂ) • B) *ᵥ w) =
        RCLike.re (star w ⬝ᵥ A *ᵥ w) + ε * RCLike.re (star w ⬝ᵥ B *ᵥ w) := by
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    have hAw : μ ≤ RCLike.re (star w ⬝ᵥ A *ᵥ w) := hvmin (by simpa [S] using hw1)
    have hBw : -C ≤ RCLike.re (star w ⬝ᵥ B *ᵥ w) := (abs_le.mp (rayleigh_re_bound B hw1)).1
    have hε_pos : 0 < ε := div_pos hμ (by positivity)
    have hεC : ε * C < μ := by
      rw [show ε = μ / (C + 1) from rfl, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have hz : ((RCLike.re (star v ⬝ᵥ (A + (ε : ℂ) • B) *ᵥ v) : ℝ) : ℂ) =
      star v ⬝ᵥ (A + (ε : ℂ) • B) *ᵥ v := rayleigh_re_eq_self hherm v
  rw [← hz, Complex.pos_iff, hre_eq]
  exact ⟨mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)) hqw, rfl⟩

end RayleighHelpers

section MainTheorems

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

omit [DecidableEq n] in
private lemma lindbladian_mulVec_of_ker_inv
    (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) {ρ : Matrix n n ℂ} {ψ : n → ℂ}
    (hψ : ρ *ᵥ ψ = 0) (hLψ : ∀ m : ι, ρ *ᵥ ((L m)ᴴ *ᵥ ψ) = 0) :
    lindbladian H L ρ *ᵥ ψ =
      Complex.I • (ρ *ᵥ ((H + (Complex.I / 2) • ∑ m : ι, (L m)ᴴ * L m) *ᵥ ψ)) := by
  classical
  rw [lindbladian_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec ψ H ρ, hψ, Matrix.mulVec_zero, zero_sub, smul_neg, neg_smul, neg_neg,
    Matrix.sum_mulVec]
  have hsum : ∑ m : ι, ((L m * ρ * (L m)ᴴ -
      ((1 : ℂ) / 2) • ((L m)ᴴ * L m * ρ + ρ * ((L m)ᴴ * L m))) *ᵥ ψ) =
      -((1 : ℂ) / 2) • (ρ *ᵥ ((∑ m : ι, (L m)ᴴ * L m) *ᵥ ψ)) := by
    have hterm : ∀ m : ι,
        (L m * ρ * (L m)ᴴ - ((1 : ℂ) / 2) • ((L m)ᴴ * L m * ρ + ρ * ((L m)ᴴ * L m))) *ᵥ ψ =
          -((1 : ℂ) / 2) • (ρ *ᵥ (((L m)ᴴ * L m) *ᵥ ψ)) := by
      intro m
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
        ← Matrix.mulVec_mulVec ψ (L m * ρ) (L m)ᴴ, ← Matrix.mulVec_mulVec ((L m)ᴴ *ᵥ ψ) (L m) ρ,
        hLψ m, Matrix.mulVec_zero, zero_sub,
        ← Matrix.mulVec_mulVec ψ ((L m)ᴴ * L m) ρ, hψ, Matrix.mulVec_zero, zero_add,
        ← Matrix.mulVec_mulVec ψ ρ ((L m)ᴴ * L m), neg_smul]
    simp_rw [hterm, ← Finset.smul_sum, ← Matrix.mulVec_sum, ← Matrix.sum_mulVec]
  have hI : Complex.I * (Complex.I / 2) = -((1 : ℂ) / 2) := by
    calc
      Complex.I * (Complex.I / 2) = (Complex.I * Complex.I) / 2 := by ring
      _ = -1 / 2 := by rw [Complex.I_mul_I]
      _ = -((1 : ℂ) / 2) := by ring
  rw [hsum, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
    smul_add, smul_smul, hI, ← Matrix.mulVec_mulVec ψ ρ H]

/-- **Lemma 2 (`lem:main2`)**: If `{H - (I / 2) • ∑ m, (L m)ᴴ * L m, L m}` generates
`Matrix n n ℂ` and `ρ` is positive semidefinite with `lindbladian H L ρ = 0`, then `ρ` is
either positive definite or zero. -/
theorem posDef_or_eq_zero_of_lindbladian_eq_zero
    {H : Matrix n n ℂ} {L : ι → Matrix n n ℂ} (hH : H.IsHermitian)
    (hgen : Algebra.adjoin ℂ
      (insert (H - (Complex.I / 2) • ∑ m, (L m)ᴴ * L m) (Set.range L)) = ⊤)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hL : lindbladian H L ρ = 0) :
    ρ.PosDef ∨ ρ = 0 := by
  by_cases hpd : ρ.PosDef
  · exact Or.inl hpd
  right
  obtain ⟨ψ, hψ_ne, hψ_not_pos⟩ :
      ∃ ψ : n → ℂ, ψ ≠ 0 ∧ ¬ (0 < RCLike.re (star ψ ⬝ᵥ (ρ *ᵥ ψ))) := by
    by_contra! hall
    refine hpd (Matrix.PosDef.of_dotProduct_mulVec_pos hρ.isHermitian fun x hx ↦ ?_)
    rw [← rayleigh_re_eq_self hρ.isHermitian x, Complex.pos_iff]
    exact ⟨hall x hx, by simp⟩
  have hψ_re : RCLike.re (star ψ ⬝ᵥ (ρ *ᵥ ψ)) = 0 :=
    le_antisymm (not_lt.mp hψ_not_pos) (hρ.re_dotProduct_nonneg ψ)
  have hψ_dot : star ψ ⬝ᵥ (ρ *ᵥ ψ) = 0 := by
    rw [← rayleigh_re_eq_self hρ.isHermitian ψ, hψ_re, Complex.ofReal_zero]
  have hψ_ker : ρ *ᵥ ψ = 0 := hρ.dotProduct_mulVec_zero_iff.mp hψ_dot
  let K : Submodule ℂ (n → ℂ) := LinearMap.ker ρ.mulVecLin
  have hmemK : ∀ v : n → ℂ, v ∈ K ↔ ρ *ᵥ v = 0 := fun v ↦ by simp [K, LinearMap.mem_ker]
  have hL_inv : ∀ v ∈ K, ∀ m : ι, (L m)ᴴ *ᵥ v ∈ K := by
    intro v hv m
    have hv0 : ρ *ᵥ v = 0 := (hmemK v).mp hv
    have hsum0 : ∑ k : ι, star ((L k)ᴴ *ᵥ v) ⬝ᵥ (ρ *ᵥ ((L k)ᴴ *ᵥ v)) = 0 := by
      have hid := dotProduct_lindbladian_mulVec_of_mulVec_eq_zero H L hρ.isHermitian hv0
      rw [hL, Matrix.zero_mulVec, dotProduct_zero] at hid
      exact hid.symm
    have hterm0 : star ((L m)ᴴ *ᵥ v) ⬝ᵥ (ρ *ᵥ ((L m)ᴴ *ᵥ v)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hρ.dotProduct_mulVec_nonneg _).mp hsum0 m
        (Finset.mem_univ m)
    exact (hmemK _).mpr (hρ.dotProduct_mulVec_zero_iff.mp hterm0)
  have hHeff_inv : ∀ v ∈ K, (H + (Complex.I / 2) • ∑ m, (L m)ᴴ * L m) *ᵥ v ∈ K := by
    intro v hv
    have hid := lindbladian_mulVec_of_ker_inv H L ((hmemK v).mp hv)
      fun m ↦ (hmemK _).mp (hL_inv v hv m)
    rw [hL, Matrix.zero_mulVec] at hid
    exact (hmemK _).mpr ((smul_eq_zero.mp hid.symm).resolve_left Complex.I_ne_zero)
  have hgen_ad : Algebra.adjoin ℂ
      (insert (H + (Complex.I / 2) • ∑ m, (L m)ᴴ * L m) (Set.range fun m ↦ (L m)ᴴ)) = ⊤ :=
    (adjoin_effectiveHamiltonian_ad_eq_top_iff hH L).mp hgen
  have hall_inv : ∀ M : Matrix n n ℂ, ∀ v ∈ K, M *ᵥ v ∈ K := by
    intro M
    have hM : M ∈ Algebra.adjoin ℂ
        (insert (H + (Complex.I / 2) • ∑ m, (L m)ᴴ * L m) (Set.range fun m ↦ (L m)ᴴ)) :=
      hgen_ad ▸ trivial
    induction hM using Algebra.adjoin_induction with
    | mem X hX =>
      rcases Set.mem_insert_iff.mp hX with rfl | ⟨m, rfl⟩
      · exact hHeff_inv
      · intro v hv; exact hL_inv v hv m
    | algebraMap c =>
      intro v hv
      have hsmul : algebraMap ℂ (Matrix n n ℂ) c *ᵥ v = c • v := by
        ext i; simp [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal]
      rw [hsmul]; exact K.smul_mem c hv
    | add X Y _ _ ihX ihY =>
      intro v hv; rw [Matrix.add_mulVec]; exact K.add_mem (ihX v hv) (ihY v hv)
    | mul X Y _ _ ihX ihY => intro v hv; rw [← Matrix.mulVec_mulVec]; exact ihX (Y *ᵥ v) (ihY v hv)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : n, ψ j₀ ≠ 0 := Function.ne_iff.mp hψ_ne
  ext i j
  let M : Matrix n n ℂ := Matrix.of fun a b ↦ if b = j₀ then (if a = i then (ψ j₀)⁻¹ else 0) else 0
  have hMψ : M *ᵥ ψ = Pi.single i 1 := by
    ext a; simp [M, Matrix.mulVec, dotProduct, Pi.single_apply, hj₀]
  have hsingle : Pi.single i (1 : ℂ) ∈ K := by
    rw [← hMψ]; exact hall_inv M ψ ((hmemK ψ).mpr hψ_ker)
  have hcol : ρ *ᵥ Pi.single i 1 = 0 := (hmemK _).mp hsingle
  have hentry := congr_fun hcol j
  rw [Matrix.mulVec_single] at hentry
  simpa [hρ.isHermitian.apply i j] using congr_arg star hentry

/-- **Theorem 1 (`thm:main1`)**: If `{H - (I / 2) • ∑ m, (L m)ᴴ * L m, L m}` generates
`Matrix n n ℂ`, then every NESS is positive definite and the NESS is unique. -/
theorem unique_isNESS_and_posDef [Nonempty n]
    {H : Matrix n n ℂ} {L : ι → Matrix n n ℂ} (hH : H.IsHermitian)
    (hgen : Algebra.adjoin ℂ
      (insert (H - (Complex.I / 2) • ∑ m, (L m)ᴴ * L m) (Set.range L)) = ⊤) :
    (∀ {ρ}, IsNESS H L ρ → ρ.PosDef) ∧
      (∀ {ρ₁ ρ₂}, IsNESS H L ρ₁ → IsNESS H L ρ₂ → ρ₁ = ρ₂) := by
  have hpos : ∀ {ρ}, IsNESS H L ρ → ρ.PosDef := fun hρ ↦
    (posDef_or_eq_zero_of_lindbladian_eq_zero hH hgen hρ.isDensityMatrix.posSemidef
      hρ.lindbladian_eq_zero).resolve_right hρ.isDensityMatrix.ne_zero
  refine ⟨hpos, fun {ρ₁ ρ₂} hρ₁ hρ₂ ↦ ?_⟩
  have hpd₁ : ρ₁.PosDef := hpos hρ₁
  have hpd₂ : ρ₂.PosDef := hpos hρ₂
  let ρ_un : ℝ → Matrix n n ℂ := fun x ↦ ((1 - x : ℝ) : ℂ) • ρ₁ - (x : ℂ) • ρ₂
  have hρ_un_herm : ∀ x : ℝ, (ρ_un x).IsHermitian := fun x ↦
    (IsSelfAdjoint.smul (Complex.conj_ofReal _) hpd₁.isHermitian).sub
      (IsSelfAdjoint.smul (Complex.conj_ofReal _) hpd₂.isHermitian)
  have hρ_un_ker : ∀ x : ℝ, lindbladian H L (ρ_un x) = 0 := fun x ↦ by
    simp [ρ_un, map_sub, map_smul, hρ₁.lindbladian_eq_zero, hρ₂.lindbladian_eq_zero]
  let S : Set (n → ℂ) := Metric.sphere (0 : n → ℂ) 1
  have hS_compact : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := ⟨fun _ ↦ (1 : ℂ), by simp [S, pi_norm_const]⟩
  let q : ℝ → (n → ℂ) → ℝ := fun x v ↦ RCLike.re (star v ⬝ᵥ ρ_un x *ᵥ v)
  have hq_cont : ∀ x : ℝ, Continuous (q x) := fun x ↦ by unfold q ρ_un; fun_prop
  let f : ℝ → ℝ := fun x ↦ sInf (q x '' S)
  have hf_le : ∀ x : ℝ, ∀ v ∈ S, f x ≤ q x v := fun x v hvS ↦
    csInf_le ⟨-(∑ i, ∑ j, ‖ρ_un x i j‖), by
      rintro _ ⟨w, hwS, rfl⟩
      exact (abs_le.mp (rayleigh_re_bound (ρ_un x) (by simpa [S] using hwS))).1⟩ ⟨v, hvS, rfl⟩
  have hf_attained : ∀ x : ℝ, ∃ v ∈ S, f x = q x v := by
    intro x
    obtain ⟨v, hvS, hvmin⟩ := hS_compact.exists_isMinOn hS_ne (hq_cont x).continuousOn
    refine ⟨v, hvS, le_antisymm (hf_le x v hvS) (le_csInf (hS_ne.image _) ?_)⟩
    rintro _ ⟨w, hwS, rfl⟩; exact hvmin hwS
  set C : ℝ := (∑ i, ∑ j, ‖ρ₁ i j‖) + (∑ i, ∑ j, ‖ρ₂ i j‖)
  have hq_lip : ∀ x y : ℝ, ∀ v ∈ S, |q x v - q y v| ≤ C * |x - y| := by
    intro x y v hvS
    have hv1 : ‖v‖ = 1 := by simpa [S] using hvS
    have hq_eval : ∀ z : ℝ, q z v = (1 - z) * RCLike.re (star v ⬝ᵥ ρ₁ *ᵥ v) -
        z * RCLike.re (star v ⬝ᵥ ρ₂ *ᵥ v) := fun z ↦ by
      simp [q, ρ_un, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
    have hdiff : q x v - q y v =
        (y - x) * (RCLike.re (star v ⬝ᵥ ρ₁ *ᵥ v) + RCLike.re (star v ⬝ᵥ ρ₂ *ᵥ v)) := by
      rw [hq_eval x, hq_eval y]; ring
    rw [hdiff, abs_mul, abs_sub_comm, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((abs_add_le (RCLike.re (star v ⬝ᵥ ρ₁ *ᵥ v)) (RCLike.re (star v ⬝ᵥ ρ₂ *ᵥ v))).trans
        (add_le_add (rayleigh_re_bound ρ₁ hv1) (rayleigh_re_bound ρ₂ hv1))) (abs_nonneg _)
  have hf_sub : ∀ a b : ℝ, f a - f b ≤ C * |a - b| := by
    intro a b
    obtain ⟨vb, hvbS, hfb⟩ := hf_attained b
    calc
      f a - f b ≤ q a vb - q b vb := by rw [hfb]; exact sub_le_sub_right (hf_le a vb hvbS) _
      _ ≤ |q a vb - q b vb| := le_abs_self (q a vb - q b vb)
      _ ≤ C * |a - b| := hq_lip a b vb hvbS
  have hf_cont : Continuous f := by
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / (C + 1), div_pos hε (by positivity), ?_⟩
    intro y hy
    rw [Real.dist_eq] at hy ⊢
    have h1 : f x - f y ≤ C * |y - x| := by simpa [abs_sub_comm] using hf_sub x y
    have hlip : |f y - f x| ≤ C * |y - x| := abs_le.mpr ⟨by linarith, hf_sub y x⟩
    calc
      |f y - f x| ≤ C * |y - x| := hlip
      _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hy.le (by positivity)
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [show 0 ≤ C by positivity]
  have hf0 : 0 < f 0 := by
    obtain ⟨v₀, hv₀S, hf0_eq⟩ := hf_attained 0
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [S, h0] at hv₀S
    have hq0 : q 0 v₀ = RCLike.re (star v₀ ⬝ᵥ ρ₁ *ᵥ v₀) := by simp [q, ρ_un]
    rw [hf0_eq, hq0]; exact hpd₁.re_dotProduct_pos hv₀_ne
  have hf1 : f 1 < 0 := by
    obtain ⟨v₁, hv₁S⟩ := hS_ne
    have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by simp [S, h0] at hv₁S
    have hle : f 1 ≤ q 1 v₁ := hf_le 1 v₁ hv₁S
    have hq1 : q 1 v₁ = -RCLike.re (star v₁ ⬝ᵥ ρ₂ *ᵥ v₁) := by
      simp [q, ρ_un, Matrix.neg_mulVec, dotProduct_neg]
    have hpos2 : 0 < RCLike.re (star v₁ ⬝ᵥ ρ₂ *ᵥ v₁) := hpd₂.re_dotProduct_pos hv₁_ne
    linarith
  obtain ⟨x₀, _, hx₀⟩ :=
    intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hf_cont.continuousOn ⟨hf1.le, hf0.le⟩
  have hρ_un_psd : (ρ_un x₀).PosSemidef := by
    refine posSemidef_of_sphere_rayleigh_nonneg (hρ_un_herm x₀) fun w hw1 ↦ ?_
    have hle := hf_le x₀ w (by simpa [S] using hw1)
    linarith
  have hρ_un_not_pd : ¬ (ρ_un x₀).PosDef := by
    intro hpd0
    obtain ⟨vmin, hvminS, hfx₀⟩ := hf_attained x₀
    have hvmin_ne : vmin ≠ 0 := fun h0 ↦ by simp [S, h0] at hvminS
    have hpos_vmin : 0 < q x₀ vmin := hpd0.re_dotProduct_pos hvmin_ne
    linarith
  have hρ_un_zero : ρ_un x₀ = 0 :=
    (posDef_or_eq_zero_of_lindbladian_eq_zero hH hgen hρ_un_psd (hρ_un_ker x₀)).resolve_left
      hρ_un_not_pd
  have htr : (ρ_un x₀).trace = 0 := by rw [hρ_un_zero, Matrix.trace_zero]
  have htr_calc : (ρ_un x₀).trace = ((1 - 2 * x₀ : ℝ) : ℂ) := by
    simp only [ρ_un, Matrix.trace_sub, Matrix.trace_smul, hρ₁.isDensityMatrix.trace_eq_one,
      hρ₂.isDensityMatrix.trace_eq_one, smul_eq_mul, mul_one, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [htr_calc, Complex.ofReal_eq_zero] at htr
  have hx₀_half : x₀ = 1 / 2 := by linarith
  rw [hx₀_half] at hρ_un_zero
  have hsub0 : ((1 / 2 : ℂ)) • (ρ₁ - ρ₂) = 0 := by
    have hrew : ρ_un (1 / 2) = ((1 / 2 : ℂ)) • (ρ₁ - ρ₂) := by ext i j; simp [ρ_un]; ring
    rwa [hrew] at hρ_un_zero
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_left (by norm_num))

/-- **Corollary 3 (`cor:main3`)**: If every Lindblad operator `L m` is Hermitian and
`{H, L m}` generates `Matrix n n ℂ`, then the completely mixed state `(Fintype.card n : ℂ)⁻¹ • 1`
is the unique NESS. -/
theorem unique_isNESS_eq_one_div_card_of_isHermitian [Nonempty n]
    {H : Matrix n n ℂ} {L : ι → Matrix n n ℂ}
    (hH : H.IsHermitian) (hL : ∀ m, (L m).IsHermitian)
    (hgen : Algebra.adjoin ℂ (insert H (Set.range L)) = ⊤) :
    IsNESS H L ((Fintype.card n : ℂ)⁻¹ • 1) ∧
      ∀ {ρ}, IsNESS H L ρ → ρ = (Fintype.card n : ℂ)⁻¹ • 1 := by
  have hmix : IsNESS H L ((Fintype.card n : ℂ)⁻¹ • 1) :=
    isNESS_one_div_card_of_isHermitian H hL
  refine ⟨hmix, ?_⟩
  let R := Algebra.adjoin ℂ (insert (H - (Complex.I / 2) • ∑ m, (L m)ᴴ * L m) (Set.range L))
  have hgen' : R = ⊤ := by
    rw [eq_top_iff, ← hgen]
    refine Algebra.adjoin_le fun X hX ↦ ?_
    rcases Set.mem_insert_iff.mp hX with hXH | ⟨m, rfl⟩
    · rw [hXH]
      have hsum_mem : ∑ m : ι, (L m)ᴴ * L m ∈ R := by
        refine sum_mem fun m _ ↦ ?_
        rw [(hL m).eq]
        have hm_mem : L m ∈ R := Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨m, rfl⟩)
        exact mul_mem hm_mem hm_mem
      have hheff_mem : H - (Complex.I / 2) • ∑ m, (L m)ᴴ * L m ∈ R :=
        Algebra.subset_adjoin (Set.mem_insert _ _)
      rw [show H = (H - (Complex.I / 2) • ∑ m, (L m)ᴴ * L m) +
        (Complex.I / 2) • ∑ m, (L m)ᴴ * L m by abel]
      exact add_mem hheff_mem (Subalgebra.smul_mem _ hsum_mem _)
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨m, rfl⟩)
  intro ρ hρ
  exact (unique_isNESS_and_posDef hH hgen').2 hρ hmix

end MainTheorems

section Existence

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- First-order Kraus/Trotter step approximating `1 + h • lindbladian H L` for `0 ≤ h`. -/
noncomputable def trotterStep (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) (h : ℝ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun ρ :=
    let K := Complex.I • H + ((1 : ℂ) / 2) • ∑ m, (L m)ᴴ * L m
    (1 - (h : ℂ) • K) * ρ * (1 - (h : ℂ) • K)ᴴ +
      ∑ m, ((Real.sqrt h : ℂ) • L m) * ρ * ((Real.sqrt h : ℂ) • L m)ᴴ
  map_add' ρ₁ ρ₂ := by
    dsimp only; simp only [mul_add, add_mul, Finset.sum_add_distrib]; abel
  map_smul' c ρ := by
    dsimp only [RingHom.id_apply]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, Finset.smul_sum]

private lemma trotterStep_posSemidef (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ)
    (h : ℝ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (trotterStep H L h ρ).PosSemidef := by
  dsimp only [trotterStep, LinearMap.coe_mk, AddHom.coe_mk]
  exact (hρ.mul_mul_conjTranspose_same _).add
    (Matrix.posSemidef_sum Finset.univ fun m _ ↦ hρ.mul_mul_conjTranspose_same _)

private lemma trotterStep_expansion {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (L : ι → Matrix n n ℂ) {h : ℝ} (hh : 0 ≤ h) (ρ : Matrix n n ℂ) :
    let K := Complex.I • H + ((1 : ℂ) / 2) • ∑ m, (L m)ᴴ * L m
    trotterStep H L h ρ = ρ + (h : ℂ) • lindbladian H L ρ + ((h ^ 2 : ℝ) : ℂ) • (K * ρ * Kᴴ) := by
  dsimp only [trotterStep, LinearMap.coe_mk, AddHom.coe_mk]
  set K := Complex.I • H + ((1 : ℂ) / 2) • ∑ m, (L m)ᴴ * L m
  have hL_K : lindbladian H L ρ = -(K * ρ + ρ * Kᴴ) + ∑ m, L m * ρ * (L m)ᴴ := by
    rw [lindbladian_apply]
    have hsum_split : ∑ m : ι, (L m * ρ * (L m)ᴴ -
        ((1 : ℂ) / 2) • ((L m)ᴴ * L m * ρ + ρ * ((L m)ᴴ * L m))) =
        (∑ m : ι, L m * ρ * (L m)ᴴ) -
          ((1 : ℂ) / 2) • ((∑ m, (L m)ᴴ * L m) * ρ + ρ * ∑ m, (L m)ᴴ * L m) := by
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum]
    have hKh : Kᴴ = -(Complex.I • H) + ((1 : ℂ) / 2) • ∑ m, (L m)ᴴ * L m := by
      have hsum : (∑ m : ι, (L m)ᴴ * L m)ᴴ = ∑ m : ι, (L m)ᴴ * L m := by
        simp [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul]
      simp [K, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH.eq, Complex.conj_I,
        neg_smul, hsum]
    rw [hsum_split, hKh]
    have hK_expand : K * ρ + ρ * (-(Complex.I • H) + ((1 : ℂ) / 2) • ∑ m, (L m)ᴴ * L m) =
        Complex.I • (H * ρ) - Complex.I • (ρ * H) +
          ((1 : ℂ) / 2) • ((∑ m, (L m)ᴴ * L m) * ρ + ρ * ∑ m, (L m)ᴴ * L m) := by
      rw [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_smul]
      simp only [K, Matrix.add_mul, Matrix.smul_mul, smul_add, sub_eq_add_neg]; abel_nf
    rw [hK_expand]; simp only [smul_add, sub_eq_add_neg]; abel_nf
    simp only [smul_assoc, smul_neg, neg_smul]; abel_nf
  have hsqrt : ∑ m : ι, ((Real.sqrt h : ℂ) • L m) * ρ * ((Real.sqrt h : ℂ) • L m)ᴴ =
      (h : ℂ) • ∑ m : ι, L m * ρ * (L m)ᴴ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsq : ((Real.sqrt h : ℂ) * (Real.sqrt h : ℂ)) = (h : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hh]
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  have hfirst : (1 - (h : ℂ) • K) * ρ * (1 - (h : ℂ) • K)ᴴ =
      ρ - (h : ℂ) • (K * ρ + ρ * Kᴴ) + ((h ^ 2 : ℝ) : ℂ) • (K * ρ * Kᴴ) := by
    have hconj : (1 - (h : ℂ) • K)ᴴ = 1 - (h : ℂ) • Kᴴ := by
      simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul]
    rw [hconj, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Complex.ofReal_pow]
    simp only [Matrix.smul_mul, smul_smul, ← sq, smul_add, sub_eq_add_neg]; abel_nf
  rw [hfirst, hsqrt, hL_K]; simp only [smul_add, smul_neg, sub_eq_add_neg]; abel

private lemma norm_exp_sub_one_sub_le {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    [CompleteSpace E] (h1_norm : ‖(1 : E)‖ ≤ 1) {x : E} (hx : ‖x‖ ≤ 1) :
    ‖NormedSpace.exp x - (1 + x)‖ ≤ Real.exp 1 * ‖x‖ ^ 2 := by
  have hpow_le : ∀ m : ℕ, ‖x ^ m‖ ≤ ‖x‖ ^ m := fun m ↦ by
    induction m with
    | zero => simpa using h1_norm
    | succ m ih =>
      rw [pow_succ', pow_succ']
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
  rw [NormedSpace.exp_eq_expSeries_sum ℂ, NormedSpace.expSeries_sum_eq]
  have hsum : Summable fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • x ^ k := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖x‖) fun k ↦ ?_
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hpow_le k) (by positivity)
  have hsplit := hsum.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
    Nat.factorial_one, pow_one] at hsplit
  rw [← hsplit, add_sub_cancel_left]
  have htail_sum : Summable fun k : ℕ ↦ ‖(((k + 2).factorial : ℂ)⁻¹) • x ^ (k + 2)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_nat_add_iff 2).mpr (Real.summable_pow_div_factorial ‖x‖))
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hpow_le (k + 2)) (by positivity)
  refine (norm_tsum_le_tsum_norm htail_sum).trans ?_
  have hterm_le : ∀ k : ℕ, ‖(((k + 2).factorial : ℂ)⁻¹) • x ^ (k + 2)‖ ≤
      (2⁻¹ * Real.exp 1 * ‖x‖ ^ 2) * (2⁻¹ : ℝ) ^ k := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hfact : 2 * (2 : ℝ) ^ k ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast (by
        induction k with
        | zero => norm_num
        | succ k ih => rw [pow_succ', Nat.factorial_succ]; nlinarith [Nat.factorial_pos (k + 2)])
    have hpow : ‖x ^ (k + 2)‖ ≤ ‖x‖ ^ 2 := by
      calc
        ‖x ^ (k + 2)‖ ≤ ‖x‖ ^ (k + 2) := hpow_le (k + 2)
        _ = ‖x‖ ^ 2 * ‖x‖ ^ k := by rw [add_comm k 2, pow_add]
        _ ≤ ‖x‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hx) (sq_nonneg _)
        _ = ‖x‖ ^ 2 := mul_one _
    have hinv : (((k + 2).factorial : ℝ))⁻¹ ≤ (2 * (2 : ℝ) ^ k)⁻¹ := inv_anti₀ (by positivity) hfact
    have hnn : 0 ≤ ‖x‖ ^ 2 * (2⁻¹ * (2⁻¹ : ℝ) ^ k) := mul_nonneg (sq_nonneg _) (by positivity)
    calc
      (((k + 2).factorial : ℝ))⁻¹ * ‖x ^ (k + 2)‖ ≤ (2 * (2 : ℝ) ^ k)⁻¹ * ‖x‖ ^ 2 :=
        mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
      _ = 1 * (‖x‖ ^ 2 * (2⁻¹ * (2⁻¹ : ℝ) ^ k)) := by rw [mul_inv_rev, inv_pow]; ring
      _ ≤ Real.exp 1 * (‖x‖ ^ 2 * (2⁻¹ * (2⁻¹ : ℝ) ^ k)) :=
        mul_le_mul_of_nonneg_right (Real.one_le_exp zero_le_one) hnn
      _ = (2⁻¹ * Real.exp 1 * ‖x‖ ^ 2) * (2⁻¹ : ℝ) ^ k := by ring
  refine (Summable.tsum_le_tsum hterm_le htail_sum
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    show (1 - (2⁻¹ : ℝ))⁻¹ = 2 by norm_num]
  nlinarith [Real.exp_pos 1, sq_nonneg ‖x‖]

private lemma norm_pow_sub_pow_le {E : Type*} [NormedRing E] (h1_norm : ‖(1 : E)‖ ≤ 1)
    (A B : E) {M : ℝ} (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) (hM : 0 ≤ M) (m : ℕ) :
    ‖A ^ m - B ^ m‖ ≤ (m : ℝ) * M ^ (m - 1) * ‖A - B‖ := by
  have hB_pow : ∀ k : ℕ, ‖B ^ k‖ ≤ M ^ k := fun k ↦ by
    induction k with
    | zero => simpa using h1_norm
    | succ k ih =>
      rw [pow_succ', pow_succ']
      exact (norm_mul_le _ _).trans (mul_le_mul hB ih (norm_nonneg _) hM)
  induction m with
  | zero => rw [pow_zero, pow_zero, sub_self, norm_zero]; positivity
  | succ k ih =>
    have hsplit : A ^ (k + 1) - B ^ (k + 1) = (A - B) * B ^ k + A * (A ^ k - B ^ k) := by
      simp only [pow_succ', sub_mul, mul_sub]; abel
    have h1 : ‖(A - B) * B ^ k‖ ≤ M ^ k * ‖A - B‖ :=
      (norm_mul_le _ _).trans <|
        (mul_le_mul_of_nonneg_left (hB_pow k) (norm_nonneg _)).trans_eq (mul_comm _ _)
    have h2 : ‖A * (A ^ k - B ^ k)‖ ≤ (k : ℝ) * M ^ k * ‖A - B‖ := by
      cases k with
      | zero => simp
      | succ j =>
        calc
          ‖A * (A ^ (j + 1) - B ^ (j + 1))‖ ≤ ‖A‖ * ‖A ^ (j + 1) - B ^ (j + 1)‖ := norm_mul_le _ _
          _ ≤ M * (((j + 1 : ℕ) : ℝ) * M ^ j * ‖A - B‖) := mul_le_mul hA ih (norm_nonneg _) hM
          _ = ((j + 1 : ℕ) : ℝ) * M ^ (j + 1) * ‖A - B‖ := by rw [pow_succ']; ring
    calc
      ‖A ^ (k + 1) - B ^ (k + 1)‖ ≤ ‖(A - B) * B ^ k‖ + ‖A * (A ^ k - B ^ k)‖ :=
        hsplit ▸ norm_add_le _ _
      _ ≤ M ^ k * ‖A - B‖ + (k : ℝ) * M ^ k * ‖A - B‖ := add_le_add h1 h2
      _ = ((k + 1 : ℕ) : ℝ) * M ^ k * ‖A - B‖ := by push_cast; ring

omit [DecidableEq n] in
private lemma isDensityMatrix_pi_norm_le_one {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) :
    ‖(fun i j ↦ ρ i j : n → n → ℂ)‖ ≤ 1 := by
  classical
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j
  have hdiag_le : ∀ k : n, ‖ρ k k‖ ≤ 1 := by
    intro k
    have hk_nonneg : 0 ≤ (ρ k k).re := (Complex.nonneg_iff.mp hρ.posSemidef.diag_nonneg).1
    have hk_im : (ρ k k).im = 0 := (Complex.nonneg_iff.mp hρ.posSemidef.diag_nonneg).2.symm
    have hsum_le : (ρ k k).re ≤ ∑ a : n, (ρ a a).re :=
      Finset.single_le_sum (f := fun a : n ↦ (ρ a a).re)
        (fun a _ ↦ (Complex.nonneg_iff.mp hρ.posSemidef.diag_nonneg).1) (Finset.mem_univ k)
    have htr : ∑ a : n, (ρ a a).re = 1 := by
      have := congr_arg Complex.re hρ.trace_eq_one; simpa [Matrix.trace, Matrix.diag] using this
    have hnorm : ‖ρ k k‖ = (ρ k k).re := by
      rw [Complex.norm_def, Complex.normSq_apply, hk_im, mul_zero, add_zero,
        Real.sqrt_mul_self hk_nonneg]
    linarith
  by_cases hij : i = j
  · subst hij; exact hdiag_le i
  obtain ⟨c, hc_norm, hc_mul⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ c * ρ i j = (‖ρ i j‖ : ℂ) := by
    by_cases h0 : ρ i j = 0
    · exact ⟨1, norm_one, by simp [h0]⟩
    · refine ⟨(‖ρ i j‖ : ℂ) / ρ i j, ?_, div_mul_cancel₀ _ h0⟩
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr h0)]
  let v : n → ℂ := Pi.single i 1 - c • Pi.single j 1
  have hquad : 0 ≤ RCLike.re (star v ⬝ᵥ ρ *ᵥ v) := hρ.posSemidef.re_dotProduct_nonneg v
  have hquad_eval : star v ⬝ᵥ ρ *ᵥ v =
      ρ i i - c * ρ i j - star c * ρ j i + (star c * c) * ρ j j := by
    simp only [v, star_sub, star_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
      dotProduct_sub, dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      Matrix.mulVec_single]
    simp [dotProduct, Pi.single_apply]; ring
  have hji : ρ j i = star (ρ i j) := (hρ.isHermitian.apply j i).symm
  have hsc : star c * c = 1 := by
    change starRingEnd ℂ c * c = 1
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc_norm, one_pow,
      Complex.ofReal_one]
  have hre_eval : RCLike.re (star v ⬝ᵥ ρ *ᵥ v) = (ρ i i).re + (ρ j j).re - 2 * ‖ρ i j‖ := by
    rw [hquad_eval, hji, hsc, one_mul, hc_mul,
      show star c * star (ρ i j) = star (c * ρ i j) by rw [star_mul, mul_comm], hc_mul]
    simp; ring
  linarith [hdiag_le i, hdiag_le j,
    show (ρ i i).re ≤ ‖ρ i i‖ from Complex.re_le_norm _,
    show (ρ j j).re ≤ ‖ρ j j‖ from Complex.re_le_norm _]

omit [Fintype n] [DecidableEq n] in
private lemma isClosed_pi_posSemidef [Finite n] :
    IsClosed {ρ : n → n → ℂ | (Matrix.of ρ).PosSemidef} := by
  have := Fintype.ofFinite n; classical
  have heq : {ρ : n → n → ℂ | (Matrix.of ρ).PosSemidef} =
      (⋂ i : n, ⋂ j : n, {ρ : n → n → ℂ | ρ j i = star (ρ i j)}) ∩
        ⋂ v : n → ℂ, {ρ : n → n → ℂ | 0 ≤ RCLike.re (star v ⬝ᵥ (Matrix.of ρ) *ᵥ v)} := by
    ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    refine ⟨fun hpsd ↦ ⟨fun i j ↦ (hpsd.isHermitian.apply j i).symm,
        fun v ↦ hpsd.re_dotProduct_nonneg v⟩, fun ⟨hH, hre⟩ ↦ ?_⟩
    have hHerm : (Matrix.of ρ).IsHermitian := Matrix.ext fun i j ↦ (hH j i).symm
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
    rw [← rayleigh_re_eq_self hHerm v, Complex.nonneg_iff]; exact ⟨hre v, rfl⟩
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq (continuous_apply_apply j i) (continuous_star.comp (continuous_apply_apply i j)))
    (isClosed_iInter fun v ↦ isClosed_le continuous_const (by fun_prop))

omit [DecidableEq n] in
private lemma isCompact_pi_isDensityMatrix :
    IsCompact {ρ : n → n → ℂ | IsDensityMatrix (Matrix.of ρ)} := by
  classical
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have heq : {ρ : n → n → ℂ | IsDensityMatrix (Matrix.of ρ)} =
        {ρ : n → n → ℂ | (Matrix.of ρ).PosSemidef} ∩ {ρ : n → n → ℂ | ∑ i : n, ρ i i = 1} := rfl
    rw [heq]; exact isClosed_pi_posSemidef.inter (isClosed_eq (by fun_prop) continuous_const)
  · rw [isBounded_iff_forall_norm_le]; exact ⟨1, fun _ hρ ↦ isDensityMatrix_pi_norm_le_one hρ⟩

private lemma tendsto_pow_div_of_sub_one_add_smul_le {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    [NormedAlgebra ℚ E] [CompleteSpace E] (h1_norm : ‖(1 : E)‖ ≤ 1) {T : ℝ → E} {ℒ Q : E}
    (hT : ∀ h : ℝ, 0 ≤ h → T h - (1 + (h : ℂ) • ℒ) = ((h ^ 2 : ℝ) : ℂ) • Q)
    {t : ℝ} (ht : 0 ≤ t) :
    Filter.Tendsto (fun m : ℕ ↦ (T (t / (m : ℝ))) ^ m) Filter.atTop
      (nhds (NormedSpace.exp ((t : ℂ) • ℒ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B_exp, hB_exp⟩ :
      ∃ B : ℝ, B = Real.exp (t * ‖ℒ‖ + (Real.exp 1 * ‖ℒ‖ ^ 2 + ‖Q‖) * t ^ 2) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (Real.exp 1 * ‖ℒ‖ ^ 2 + ‖Q‖) * t ^ 2 := ⟨_, rfl⟩
  have hB_pos : 0 < B_exp := hB_exp ▸ Real.exp_pos _
  obtain ⟨M₁, hM₁⟩ := exists_nat_ge (t * ‖ℒ‖)
  obtain ⟨M₂, hM₂⟩ := exists_nat_ge (B_exp * C / ε)
  refine ⟨max (max M₁ (M₂ + 1)) 1, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hM₁_le : t * ‖ℒ‖ ≤ m := hM₁.trans (Nat.cast_le.mpr
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm))
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = t / (m : ℝ) := ⟨_, rfl⟩
  have hδ_nonneg : 0 ≤ δ := hδ ▸ div_nonneg ht hm_pos.le
  have hδL_le1 : ‖(δ : ℂ) • ℒ‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ_nonneg, hδ, div_mul_eq_mul_div,
      div_le_one hm_pos]
    exact hM₁_le
  have hpow_exp : NormedSpace.exp ((t : ℂ) • ℒ) = (NormedSpace.exp ((δ : ℂ) • ℒ)) ^ m := by
    have hpow_smul : ∀ k : ℕ,
        (NormedSpace.exp ((δ : ℂ) • ℒ)) ^ k = NormedSpace.exp (((k : ℂ) * (δ : ℂ)) • ℒ) := by
      intro k; induction k with
      | zero => simp [NormedSpace.exp_zero]
      | succ k ih =>
        have hcomm : Commute (((k : ℂ) * (δ : ℂ)) • ℒ) ((δ : ℂ) • ℒ) :=
          ((Commute.refl ℒ).smul_left _).smul_right _
        rw [pow_succ, ih, ← NormedSpace.exp_add_of_commute hcomm]
        refine congr_arg NormedSpace.exp ?_
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_smul]
    rw [hpow_smul]; congr 2
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hδ, mul_div_cancel₀ _ hmC]
  have hrem_exp : ‖NormedSpace.exp ((δ : ℂ) • ℒ) - (1 + (δ : ℂ) • ℒ)‖ ≤
      (Real.exp 1 * ‖ℒ‖ ^ 2 * t ^ 2) / (m : ℝ) ^ 2 := by
    refine (norm_exp_sub_one_sub_le h1_norm hδL_le1).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ_nonneg, hδ,
      div_mul_eq_mul_div, div_pow]
    ring_nf; exact le_rfl
  have hdiff_step : ‖T δ - NormedSpace.exp ((δ : ℂ) • ℒ)‖ ≤ C / (m : ℝ) ^ 2 := by
    have h1 : ‖T δ - (1 + (δ : ℂ) • ℒ)‖ ≤ (‖Q‖ * t ^ 2) / (m : ℝ) ^ 2 := by
      rw [hT δ hδ_nonneg, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg δ),
        hδ, div_pow]
      ring_nf; exact le_rfl
    calc
      ‖T δ - NormedSpace.exp ((δ : ℂ) • ℒ)‖
          ≤ ‖T δ - (1 + (δ : ℂ) • ℒ)‖ +
              ‖(1 + (δ : ℂ) • ℒ) - NormedSpace.exp ((δ : ℂ) • ℒ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖T δ - (1 + (δ : ℂ) • ℒ)‖ +
            ‖NormedSpace.exp ((δ : ℂ) • ℒ) - (1 + (δ : ℂ) • ℒ)‖ := by
        rw [norm_sub_rev (1 + (δ : ℂ) • ℒ) (NormedSpace.exp ((δ : ℂ) • ℒ))]
      _ ≤ (‖Q‖ * t ^ 2) / (m : ℝ) ^ 2 + (Real.exp 1 * ‖ℒ‖ ^ 2 * t ^ 2) / (m : ℝ) ^ 2 :=
        add_le_add h1 hrem_exp
      _ = C / (m : ℝ) ^ 2 := by rw [hC]; ring
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
  have hsq_le : δ ^ 2 ≤ t ^ 2 / m := by
    rw [hδ, sq, sq, div_mul_div_comm, div_le_div_iff₀ (mul_pos hm_pos hm_pos) hm_pos]
    have ht2 : 0 ≤ t * t := mul_self_nonneg t
    have hm2 : (m : ℝ) ≤ m * m := by nlinarith
    nlinarith
  have hbound_exp : ‖NormedSpace.exp ((δ : ℂ) • ℒ)‖ ≤
      Real.exp ((t * ‖ℒ‖ + (Real.exp 1 * ‖ℒ‖ ^ 2 + ‖Q‖) * t ^ 2) / m) := by
    have hsplit : NormedSpace.exp ((δ : ℂ) • ℒ) =
        1 + (δ : ℂ) • ℒ + (NormedSpace.exp ((δ : ℂ) • ℒ) - (1 + (δ : ℂ) • ℒ)) := by abel
    have hrem_le : (Real.exp 1 * ‖ℒ‖ ^ 2 * t ^ 2) / (m : ℝ) ^ 2 ≤
        ((Real.exp 1 * ‖ℒ‖ ^ 2 + ‖Q‖) * t ^ 2) / m := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hm_pos) hm_pos]
      have hnn : 0 ≤ Real.exp 1 * ‖ℒ‖ ^ 2 * t ^ 2 := by positivity
      have hqnn : 0 ≤ ‖Q‖ * t ^ 2 * (m : ℝ) ^ 2 := by positivity
      nlinarith [show (m : ℝ) ≤ (m : ℝ) ^ 2 by nlinarith]
    calc
      ‖NormedSpace.exp ((δ : ℂ) • ℒ)‖
          ≤ ‖(1 : E)‖ + ‖(δ : ℂ) • ℒ‖ +
              ‖NormedSpace.exp ((δ : ℂ) • ℒ) - (1 + (δ : ℂ) • ℒ)‖ := by
        conv_lhs => rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ 1 + (t * ‖ℒ‖ + (Real.exp 1 * ‖ℒ‖ ^ 2 + ‖Q‖) * t ^ 2) / m := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ_nonneg, add_div]
        have hl_le : δ * ‖ℒ‖ = (t * ‖ℒ‖) / m := by simp [hδ, div_mul_eq_mul_div]
        linarith [h1_norm, hrem_exp, hrem_le, hl_le]
      _ ≤ Real.exp ((t * ‖ℒ‖ + (Real.exp 1 * ‖ℒ‖ ^ 2 + ‖Q‖) * t ^ 2) / m) :=
        (Real.add_one_le_exp _).trans' (by linarith)
  have hbound_T : ‖T δ‖ ≤ Real.exp ((t * ‖ℒ‖ + (Real.exp 1 * ‖ℒ‖ ^ 2 + ‖Q‖) * t ^ 2) / m) := by
    have hT_decomp : T δ = 1 + (δ : ℂ) • ℒ + ((δ ^ 2 : ℝ) : ℂ) • Q := by
      have h0 := hT δ hδ_nonneg; rw [sub_eq_iff_eq_add] at h0; rw [h0]; abel
    calc
      ‖T δ‖ ≤ ‖(1 : E)‖ + ‖(δ : ℂ) • ℒ‖ + ‖((δ ^ 2 : ℝ) : ℂ) • Q‖ := by
        rw [hT_decomp]; exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ 1 + (t * ‖ℒ‖ + (Real.exp 1 * ‖ℒ‖ ^ 2 + ‖Q‖) * t ^ 2) / m := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ_nonneg, norm_smul,
          Complex.norm_real, Real.norm_of_nonneg (sq_nonneg δ), add_div, add_mul, add_div]
        have hq_le : δ ^ 2 * ‖Q‖ ≤ (‖Q‖ * t ^ 2) / m :=
          (mul_le_mul_of_nonneg_right hsq_le (norm_nonneg Q)).trans_eq (by ring)
        have hl_le : δ * ‖ℒ‖ = (t * ‖ℒ‖) / m := by simp [hδ, div_mul_eq_mul_div]
        have hexp_nn : 0 ≤ (Real.exp 1 * ‖ℒ‖ ^ 2 * t ^ 2) / (m : ℝ) := by positivity
        linarith [h1_norm, hq_le, hl_le, hexp_nn]
      _ ≤ Real.exp ((t * ‖ℒ‖ + (Real.exp 1 * ‖ℒ‖ ^ 2 + ‖Q‖) * t ^ 2) / m) :=
        (Real.add_one_le_exp _).trans' (by linarith)
  obtain ⟨M_step, hM_step⟩ :
      ∃ M : ℝ, M = Real.exp ((t * ‖ℒ‖ + (Real.exp 1 * ‖ℒ‖ ^ 2 + ‖Q‖) * t ^ 2) / m) := ⟨_, rfl⟩
  have hM_step_pow : M_step ^ (m - 1) ≤ B_exp := by
    have hle1 : M_step ^ (m - 1) ≤ M_step ^ m :=
      pow_le_pow_right₀ (hM_step ▸ Real.one_le_exp (by positivity)) (Nat.sub_le m 1)
    have heq_m : M_step ^ m = B_exp := by
      rw [hM_step, hB_exp, ← Real.exp_nat_mul]; congr 1; field_simp [hm_pos.ne']
    exact hle1.trans_eq heq_m
  rw [dist_eq_norm, hpow_exp, ← hδ]
  calc
    ‖(T δ) ^ m - (NormedSpace.exp ((δ : ℂ) • ℒ)) ^ m‖
        ≤ (m : ℝ) * M_step ^ (m - 1) * ‖T δ - NormedSpace.exp ((δ : ℂ) • ℒ)‖ :=
      norm_pow_sub_pow_le h1_norm _ _ (hM_step ▸ hbound_T) (hM_step ▸ hbound_exp)
        (hM_step ▸ (Real.exp_pos _).le) m
    _ ≤ (m : ℝ) * B_exp * (C / (m : ℝ) ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hM_step_pow hm_pos.le) hdiff_step
        (norm_nonneg _) (mul_nonneg hm_pos.le hB_pos.le)
    _ = (B_exp * C) / (m : ℝ) := by field_simp [hm_pos.ne']
    _ < ε := by
      have hM₂_lt : B_exp * C / ε < m := by
        have hle : M₂ + 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
        have hleR : (M₂ : ℝ) + 1 ≤ m := by exact_mod_cast hle
        linarith
      rw [div_lt_iff₀ hm_pos]
      nlinarith [(div_lt_iff₀ hε).mp hM₂_lt]

omit [DecidableEq n] in
private noncomputable def lindbladianPi (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) :
    (n → n → ℂ) →ₗ[ℂ] (n → n → ℂ) := lindbladian H L

omit [DecidableEq n] in
private noncomputable def trotterStepPi (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) (h : ℝ) :
    (n → n → ℂ) →ₗ[ℂ] (n → n → ℂ) := trotterStep H L h

omit [DecidableEq n] in
private lemma exp_lindbladian_mem_isDensityMatrix {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (L : ι → Matrix n n ℂ) {t : ℝ} (ht : 0 ≤ t) {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix
      (Matrix.of (NormedSpace.exp ((t : ℂ) • (lindbladianPi H L).toContinuousLinearMap) ρ)) := by
  classical
  let V := n → n → ℂ
  let ρV : V := ρ
  let ℒ : V →L[ℂ] V := (lindbladianPi H L).toContinuousLinearMap
  let T : ℝ → V →L[ℂ] V := fun h ↦ (trotterStepPi H L h).toContinuousLinearMap
  let K : Matrix n n ℂ := Complex.I • H + ((1 : ℂ) / 2) • ∑ m, (L m)ᴴ * L m
  let Q : V →L[ℂ] V :=
    { toFun := fun σ ↦ K * Matrix.of σ * Kᴴ
      map_add' := fun σ₁ σ₂ ↦ by
        change (K * (Matrix.of σ₁ + Matrix.of σ₂) * Kᴴ : n → n → ℂ) =
          K * Matrix.of σ₁ * Kᴴ + K * Matrix.of σ₂ * Kᴴ
        rw [mul_add, add_mul]
      map_smul' := fun c σ ↦ by
        change (K * (c • Matrix.of σ) * Kᴴ : n → n → ℂ) = c • (K * Matrix.of σ * Kᴴ)
        rw [Matrix.mul_smul, Matrix.smul_mul] }
  have hT_exp : ∀ h : ℝ, 0 ≤ h → T h - (1 + (h : ℂ) • ℒ) = ((h ^ 2 : ℝ) : ℂ) • Q := by
    intro h hh; ext σ i j
    have hexp := trotterStep_expansion hH L hh (Matrix.of σ)
    change (trotterStep H L h (Matrix.of σ) -
      (Matrix.of σ + (h : ℂ) • lindbladian H L (Matrix.of σ))) i j =
      (((h ^ 2 : ℝ) : ℂ) • (K * Matrix.of σ * Kᴴ)) i j
    rw [hexp]; simp [K]
  have h1_norm : ‖(1 : V →L[ℂ] V)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  refine ⟨?_, ?_⟩
  · have h_op := @tendsto_pow_div_of_sub_one_add_smul_le (V →L[ℂ] V) _ _
      (NormedAlgebra.restrictScalars ℚ ℂ _) _ h1_norm T ℒ Q hT_exp t ht
    have htend : Filter.Tendsto (fun m : ℕ ↦ ((T (t / (m : ℝ))) ^ m) ρV) Filter.atTop
        (nhds (NormedSpace.exp ((t : ℂ) • ℒ) ρV)) :=
      (ContinuousLinearMap.apply ℂ V ρV).continuous.tendsto _ |>.comp h_op
    refine isClosed_pi_posSemidef.mem_of_tendsto htend (Filter.Eventually.of_forall fun m ↦ ?_)
    have hpow_psd : ∀ k : ℕ, (Matrix.of (((T (t / (m : ℝ))) ^ k) ρV)).PosSemidef := fun k ↦ by
      induction k with
      | zero => exact hρ.posSemidef
      | succ j ih =>
        rw [pow_succ', mul_apply_eq_comp]; exact trotterStep_posSemidef H L _ ih
    exact hpow_psd m
  · let trL : V →L[ℂ] ℂ := (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap
    let ev : (V →L[ℂ] V) →L[ℂ] V := ContinuousLinearMap.apply ℂ V ρV
    have htr_pow : ∀ k : ℕ, trL ((((t : ℂ) • ℒ) ^ (k + 1)) ρV) = 0 := fun k ↦ by
      rw [pow_succ', mul_apply_eq_comp, smul_apply]
      change ((t : ℂ) • lindbladian H L (Matrix.of ((((t : ℂ) • ℒ) ^ k) ρV))).trace = 0
      rw [Matrix.trace_smul, trace_lindbladian, smul_zero]
    have h1 : Summable fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • ((t : ℂ) • ℒ) ^ k := by
      rw [← NormedSpace.expSeries_apply_eq' (𝕂 := ℂ)]
      exact NormedSpace.expSeries_summable_of_mem_ball (𝕂 := ℂ) ((t : ℂ) • ℒ)
        (by rw [NormedSpace.expSeries_radius_eq_top]; exact ENNReal.coe_lt_top)
    have hsum : Summable fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • (((t : ℂ) • ℒ) ^ k) ρV :=
      (ev.summable h1).congr fun _ ↦ rfl
    have htr_sum : trL (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • (((t : ℂ) • ℒ) ^ k) ρV) =
        ∑' k : ℕ, trL (((k.factorial : ℂ)⁻¹) • (((t : ℂ) • ℒ) ^ k) ρV) := trL.map_tsum hsum
    rw [NormedSpace.exp_eq_expSeries_sum ℂ, NormedSpace.expSeries_sum_eq]
    change trL (ev (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • ((t : ℂ) • ℒ) ^ k)) = 1
    rw [ev.map_tsum h1]
    change trL (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • (((t : ℂ) • ℒ) ^ k) ρV) = 1
    rw [htr_sum, Summable.tsum_eq_zero_add (trL.summable hsum)]
    have htail0 : ∑' k : ℕ,
        trL ((((k + 1).factorial : ℂ)⁻¹) • (((t : ℂ) • ℒ) ^ (k + 1)) ρV) = 0 := by
      simp_rw [map_smul, htr_pow, smul_zero]; exact tsum_zero
    rw [htail0, add_zero]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, Complex.coe_smul, pow_zero,
      one_apply_eq_self, one_smul]
    exact hρ.trace_eq_one

omit [DecidableEq n] in
/-- **Section 1 (Existence of NESS)**: Every finite-dimensional GKSL generator with Hermitian
Hamiltonian `H` admits at least one non-equilibrium steady state `ρ`. -/
theorem exists_isNESS [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (L : ι → Matrix n n ℂ) :
    ∃ ρ : Matrix n n ℂ, IsNESS H L ρ := by
  classical
  let V := n → n → ℂ
  let D : Set V := {ρ : V | IsDensityMatrix (Matrix.of ρ)}
  have hD_compact : IsCompact D := isCompact_pi_isDensityMatrix
  have hD_conv : Convex ℝ D := fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab ↦ by
    have hsmul : ∀ (r : ℝ) (M : Matrix n n ℂ), r • M = (r : ℂ) • M := fun r M ↦ by
      ext i j; exact Complex.real_smul
    refine ⟨by change (a • Matrix.of ρ₁ + b • Matrix.of ρ₂).PosSemidef; rw [hsmul, hsmul]
               exact (hρ₁.posSemidef.smul (Complex.nonneg_iff.mpr ⟨ha, rfl⟩)).add
                 (hρ₂.posSemidef.smul (Complex.nonneg_iff.mpr ⟨hb, rfl⟩)), ?_⟩
    change (a • Matrix.of ρ₁ + b • Matrix.of ρ₂).trace = 1
    rw [Matrix.trace_add, hsmul, hsmul, Matrix.trace_smul, Matrix.trace_smul,
      hρ₁.trace_eq_one, hρ₂.trace_eq_one, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← Complex.ofReal_add, hab, Complex.ofReal_one]
  let ρ₀ : V := ((Fintype.card n : ℂ)⁻¹ • (1 : Matrix n n ℂ))
  have hρ₀ : ρ₀ ∈ D := isDensityMatrix_one_div_card
  let ℒ : V →L[ℂ] V := (lindbladianPi H L).toContinuousLinearMap
  let Φ : ℝ → V →L[ℂ] V := fun t ↦ NormedSpace.exp ((t : ℂ) • ℒ)
  have h1_norm : ‖(1 : V →L[ℂ] V)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have hΦ_maps : ∀ t : ℝ, 0 ≤ t → ∀ ρ ∈ D, Φ t ρ ∈ D := fun t ht ρ hρ ↦
    exp_lindbladian_mem_isDensityMatrix hH L ht hρ
  have hΦ_pow : ∀ (t : ℝ), 0 ≤ t → ∀ (k : ℕ), ((Φ t) ^ k) ρ₀ ∈ D := fun t ht k ↦ by
    induction k with
    | zero => simpa using hρ₀
    | succ j ih => rw [pow_succ', mul_apply_eq_comp]; exact hΦ_maps t ht _ ih
  have hexists_fixed : ∀ m : ℕ, ∃ ρ ∈ D, Φ (1 / (m + 1 : ℝ)) ρ = ρ := by
    intro m; set t : ℝ := 1 / (m + 1 : ℝ); have ht : 0 ≤ t := by positivity
    let σ : ℕ → V := fun N ↦ ∑ k ∈ Finset.range (N + 1), (N + 1 : ℝ)⁻¹ • ((Φ t) ^ k) ρ₀
    have hσ_mem : ∀ N : ℕ, σ N ∈ D := fun N ↦
      hD_conv.sum_mem (fun _ _ ↦ by positivity)
        (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
              Nat.cast_one]; exact mul_inv_cancel₀ (by positivity))
        (fun k _ ↦ hΦ_pow t ht k)
    obtain ⟨ρ_m, hρ_mD, φ, hφ_mono, hφ_lim⟩ := hD_compact.tendsto_subseq hσ_mem
    refine ⟨ρ_m, hρ_mD, ?_⟩
    have hΦ_rsmul : ∀ (r : ℝ) (x : V), Φ t (r • x) = r • Φ t x := fun r x ↦ by
      have hr : ∀ y : V, r • y = (r : ℂ) • y := fun y ↦ by ext i j; exact Complex.real_smul
      rw [hr x, map_smul, hr (Φ t x)]
    have hdiff_tendsto : Filter.Tendsto (fun N : ℕ ↦ Φ t (σ N) - σ N) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 / ε)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have htele : Φ t (σ N) - σ N = (N + 1 : ℝ)⁻¹ • (((Φ t) ^ (N + 1)) ρ₀ - ρ₀) := by
        simp only [σ, map_sum, hΦ_rsmul, ← mul_apply_eq_comp, ← pow_succ']
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [pow_zero, one_apply_eq_self, smul_sub]; abel
      have hnorm_diff : ‖((Φ t) ^ (N + 1)) ρ₀ - ρ₀‖ ≤ 2 := by
        have h1 : ‖((Φ t) ^ (N + 1)) ρ₀‖ ≤ 1 := isDensityMatrix_pi_norm_le_one (hΦ_pow t ht (N + 1))
        have h2 : ‖ρ₀‖ ≤ 1 := isDensityMatrix_pi_norm_le_one hρ₀
        linarith [norm_sub_le (((Φ t) ^ (N + 1)) ρ₀) ρ₀]
      rw [dist_zero_right, htele, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hN_pos : (0 : ℝ) < N + 1 := by positivity
      calc
        (N + 1 : ℝ)⁻¹ * ‖((Φ t) ^ (N + 1)) ρ₀ - ρ₀‖ ≤ (N + 1 : ℝ)⁻¹ * 2 :=
          mul_le_mul_of_nonneg_left hnorm_diff (by positivity)
        _ = 2 / (N + 1 : ℝ) := by ring
        _ < ε := by
          rw [div_lt_iff₀ hN_pos, mul_comm]; rw [div_le_iff₀ hε] at hN₀
          have hN_ge : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr hN; nlinarith
    have hlim1 : Filter.Tendsto (fun j : ℕ ↦ Φ t (σ (φ j)) - σ (φ j)) Filter.atTop (nhds 0) :=
      hdiff_tendsto.comp hφ_mono.tendsto_atTop
    have hlim2 : Filter.Tendsto (fun j : ℕ ↦ Φ t (σ (φ j)) - σ (φ j)) Filter.atTop
        (nhds (Φ t ρ_m - ρ_m)) := ((Φ t).continuous.tendsto _ |>.comp hφ_lim).sub hφ_lim
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim2 hlim1)
  choose ρ_seq hρ_seqD hρ_seq_fix using hexists_fixed
  obtain ⟨ρ, hρD, ψ, hψ_mono, hψ_lim⟩ := hD_compact.tendsto_subseq hρ_seqD
  refine ⟨Matrix.of ρ, hρD, ?_⟩
  have hL_tendsto : Filter.Tendsto (fun m : ℕ ↦ ℒ (ρ_seq m)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M₁, hM₁⟩ := exists_nat_ge ‖ℒ‖
    obtain ⟨M₂, hM₂⟩ := exists_nat_ge (Real.exp 1 * ‖ℒ‖ ^ 2 / ε)
    refine ⟨max M₁ M₂, fun m hm ↦ ?_⟩
    set t : ℝ := 1 / (m + 1 : ℝ)
    have ht_pos : 0 < t := by positivity
    have hm_pos : (0 : ℝ) < m + 1 := by positivity
    have hM₁_le : ‖ℒ‖ ≤ m + 1 := by
      have : (M₁ : ℝ) ≤ m := Nat.cast_le.mpr (le_trans (le_max_left _ _) hm); linarith
    have htL_le1 : ‖(t : ℂ) • ℒ‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      simp only [t]; rw [one_div, inv_mul_le_iff₀ hm_pos, mul_one]; exact hM₁_le
    have hfix : Φ t (ρ_seq m) - ρ_seq m = 0 := sub_eq_zero.mpr (hρ_seq_fix m)
    have hdecomp : ℒ (ρ_seq m) = -((m + 1 : ℝ) : ℂ) • ((Φ t - (1 + (t : ℂ) • ℒ)) (ρ_seq m)) := by
      have hmC : ((m + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
      have hmul : ((m + 1 : ℝ) : ℂ) * (t : ℂ) = 1 := by
        simp only [t, Complex.ofReal_div, Complex.ofReal_one]; exact mul_one_div_cancel hmC
      have h0 : ((m + 1 : ℝ) : ℂ) • ((Φ t - (1 + (t : ℂ) • ℒ)) (ρ_seq m)) =
          ((m + 1 : ℝ) : ℂ) • (Φ t (ρ_seq m) - ρ_seq m) - ℒ (ρ_seq m) := by
        simp only [sub_apply, add_apply, one_apply_eq_self, smul_apply, smul_add, smul_sub,
          smul_smul, hmul, one_smul]; abel
      rw [hfix, smul_zero, zero_sub, eq_neg_iff_add_eq_zero] at h0
      exact (eq_neg_of_add_eq_zero_right h0).trans (neg_smul _ _).symm
    rw [dist_zero_right, hdecomp, norm_smul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hm_pos.le]
    have hrem : ‖(Φ t - (1 + (t : ℂ) • ℒ)) (ρ_seq m)‖ ≤ Real.exp 1 * ‖ℒ‖ ^ 2 * t ^ 2 := by
      calc
        ‖(Φ t - (1 + (t : ℂ) • ℒ)) (ρ_seq m)‖
            ≤ ‖Φ t - (1 + (t : ℂ) • ℒ)‖ * ‖ρ_seq m‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖Φ t - (1 + (t : ℂ) • ℒ)‖ * 1 :=
          mul_le_mul_of_nonneg_left (isDensityMatrix_pi_norm_le_one (hρ_seqD m)) (norm_nonneg _)
        _ = ‖NormedSpace.exp ((t : ℂ) • ℒ) - (1 + (t : ℂ) • ℒ)‖ := mul_one _
        _ ≤ Real.exp 1 * ‖(t : ℂ) • ℒ‖ ^ 2 := norm_exp_sub_one_sub_le h1_norm htL_le1
        _ = Real.exp 1 * ‖ℒ‖ ^ 2 * t ^ 2 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; ring
    calc
      (m + 1 : ℝ) * ‖(Φ t - (1 + (t : ℂ) • ℒ)) (ρ_seq m)‖
          ≤ (m + 1 : ℝ) * (Real.exp 1 * ‖ℒ‖ ^ 2 * t ^ 2) :=
        mul_le_mul_of_nonneg_left hrem hm_pos.le
      _ = (Real.exp 1 * ‖ℒ‖ ^ 2) / (m + 1 : ℝ) := by simp only [t]; field_simp [hm_pos.ne']
      _ < ε := by
        rw [div_lt_iff₀ hm_pos, mul_comm]; rw [div_le_iff₀ hε] at hM₂
        have : (M₂ : ℝ) ≤ m := Nat.cast_le.mpr (le_trans (le_max_right _ _) hm); nlinarith
  have hlim1 : Filter.Tendsto (fun j : ℕ ↦ ℒ (ρ_seq (ψ j))) Filter.atTop (nhds 0) :=
    hL_tendsto.comp hψ_mono.tendsto_atTop
  have hlim2 : Filter.Tendsto (fun j : ℕ ↦ ℒ (ρ_seq (ψ j))) Filter.atTop (nhds (ℒ ρ)) :=
    ℒ.continuous.tendsto _ |>.comp hψ_lim
  exact congr_arg Matrix.of (tendsto_nhds_unique hlim2 hlim1)

end Existence

section Frigerio

variable {n ι : Type*} [Fintype n] [DecidableEq n]

private lemma inv_submodule_eq_bot_or_top_of_centralizer_eq_scalars
    {𝒜 : Set (Matrix n n ℂ)} (h𝒜 : ∀ A ∈ 𝒜, Aᴴ ∈ 𝒜)
    (hcent : {X : Matrix n n ℂ | ∀ A ∈ 𝒜, Commute X A} =
      Set.range (algebraMap ℂ (Matrix n n ℂ)))
    (U : Submodule ℂ (EuclideanSpace ℂ n))
    (hU : ∀ M ∈ Algebra.adjoin ℂ 𝒜, ∀ u ∈ U, WithLp.toLp 2 (M *ᵥ u.ofLp) ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  let P : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := U.starProjection
  let P_mat : Matrix n n ℂ := Matrix.of fun i j ↦ (P (WithLp.toLp 2 (Pi.single j 1))).ofLp i
  have hP_mat_apply : ∀ u : EuclideanSpace ℂ n, WithLp.toLp 2 (P_mat *ᵥ u.ofLp) = P u := by
    intro u; ext i
    have hu_eq : u = ∑ j : n, u.ofLp j • WithLp.toLp 2 (Pi.single j (1 : ℂ)) := by
      ext k; simp [Pi.single_apply]
    conv_rhs => rw [hu_eq, map_sum]
    simp [P_mat, Matrix.mulVec, dotProduct, mul_comm]
  have hP_comm : ∀ A ∈ 𝒜, Commute P_mat A := by
    intro A hA
    have hA_mem : A ∈ Algebra.adjoin ℂ 𝒜 := Algebra.subset_adjoin hA
    have hAdj_mem : Aᴴ ∈ Algebra.adjoin ℂ 𝒜 := h𝒜 A hA |> Algebra.subset_adjoin
    have hU_orth : ∀ z ∈ Uᗮ, WithLp.toLp 2 (A *ᵥ z.ofLp) ∈ Uᗮ := by
      intro z hz; rw [Submodule.mem_orthogonal] at hz ⊢; intro w hw
      have hinner_eq : ⟪w, WithLp.toLp 2 (A *ᵥ z.ofLp)⟫_ℂ =
          ⟪WithLp.toLp 2 (Aᴴ *ᵥ w.ofLp), z⟫_ℂ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.star_mulVec,
          Matrix.conjTranspose_conjTranspose]
        rw [dotProduct_comm (A *ᵥ z.ofLp), Matrix.dotProduct_mulVec, dotProduct_comm z.ofLp]
      rw [hinner_eq]; exact hz _ (hU Aᴴ hAdj_mem w hw)
    have hP_comm_vec : ∀ u : EuclideanSpace ℂ n,
        P (WithLp.toLp 2 (A *ᵥ u.ofLp)) = WithLp.toLp 2 (A *ᵥ (P u).ofLp) := by
      intro u
      have hAu_split : WithLp.toLp 2 (A *ᵥ u.ofLp) =
          WithLp.toLp 2 (A *ᵥ (P u).ofLp) + WithLp.toLp 2 (A *ᵥ (u - P u).ofLp) := by
        ext i; change (A *ᵥ u.ofLp) i = (A *ᵥ (P u).ofLp) i + (A *ᵥ (u.ofLp - (P u).ofLp)) i
        simp [Matrix.mulVec_sub]
      exact U.eq_starProjection_of_mem_orthogonal'
        (hU A hA_mem (P u) (U.starProjection_apply_mem u))
        (hU_orth (u - P u) (U.sub_starProjection_mem_orthogonal u)) hAu_split
    ext i j
    have h1 := congr_arg (fun x : EuclideanSpace ℂ n ↦ x.ofLp i)
      (hP_comm_vec (WithLp.toLp 2 (Pi.single j 1)))
    rw [← hP_mat_apply, ← hP_mat_apply] at h1
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, P_mat, Pi.single_apply] using h1
  obtain ⟨c, hc⟩ : P_mat ∈ Set.range (algebraMap ℂ (Matrix n n ℂ)) := hcent ▸ hP_comm
  have hP_smul : ∀ u : EuclideanSpace ℂ n, P u = c • u := fun u ↦ by
    rw [← hP_mat_apply, ← hc]; ext i; simp [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal]
  by_cases hU0 : U = ⊥
  · exact Or.inl hU0
  right; obtain ⟨w, hwU, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
  have hPw : P w = w := U.eq_starProjection_of_mem_orthogonal hwU (by simp)
  rw [hP_smul] at hPw
  have hc1 : c = 1 := sub_eq_zero.mp
    ((smul_eq_zero.mp (by rw [sub_smul, one_smul, hPw, sub_self])).resolve_right hw_ne)
  rw [eq_top_iff]; intro u _; have hmem : P u ∈ U := U.starProjection_apply_mem u
  rwa [hP_smul, hc1, one_smul] at hmem

omit [Fintype n] [DecidableEq n] in
private lemma linearIndependent_snoc_sub {k : ℕ} {v : Fin (k + 2) → EuclideanSpace ℂ n}
    (hv : LinearIndependent ℂ v) (c : ℂ) :
    LinearIndependent ℂ
      (Fin.snoc (Fin.init (Fin.init v)) (v (Fin.last (k + 1)) - c • v (Fin.last k).castSucc)) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  let g' : Fin (k + 2) → ℂ := fun i ↦
    if h : i.val < k then g ⟨i.val, Nat.lt_succ_of_lt h⟩
    else if i = (Fin.last k).castSucc then -(c * g (Fin.last k))
    else g (Fin.last k)
  have hg'_sum : ∑ i : Fin (k + 2), g' i • v i = 0 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hinit : ∑ i : Fin k, g' i.castSucc.castSucc • v i.castSucc.castSucc =
        ∑ i : Fin k, g i.castSucc • Fin.init (Fin.init v) i :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hi : (i.castSucc.castSucc : Fin (k + 2)).val < k := i.isLt
        simp only [g', hi, ↓reduceDIte, Fin.init]; rfl
    have hlast_k : g' (Fin.last k).castSucc • v (Fin.last k).castSucc =
        -(g (Fin.last k) * c) • v (Fin.last k).castSucc := by simp [g', mul_comm]
    have hlast_k1 : g' (Fin.last (k + 1)) • v (Fin.last (k + 1)) =
        g (Fin.last k) • v (Fin.last (k + 1)) := by
      have hne2 : (Fin.last (k + 1)) ≠ (Fin.last k).castSucc := by simp [Fin.ext_iff]
      simp [g', hne2]
    rw [Fin.sum_univ_castSucc] at hg
    simp only [Fin.snoc_castSucc, Fin.snoc_last, smul_sub] at hg
    rw [hinit, hlast_k, hlast_k1, ← hg, ← mul_smul, sub_eq_add_neg, neg_smul]; abel
  have hg'_zero := hv g' hg'_sum
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hne2 : (Fin.last (k + 1)) ≠ (Fin.last k).castSucc := by simp [Fin.ext_iff]
    simpa [g', hne2] using hg'_zero (Fin.last (k + 1))
  · have hj : j.castSucc.castSucc.val < k := j.isLt
    have hfin : (⟨j.castSucc.castSucc.val, Nat.lt_succ_of_lt hj⟩ : Fin (k + 1)) = j.castSucc :=
      Fin.ext rfl
    have h1 := hg'_zero j.castSucc.castSucc
    simp only [g', hj, ↓reduceDIte, hfin] at h1; exact h1

private lemma jacobson_interpolation_of_centralizer_eq_scalars
    {𝒜 : Set (Matrix n n ℂ)} (h𝒜 : ∀ A ∈ 𝒜, Aᴴ ∈ 𝒜)
    (hcent : {X : Matrix n n ℂ | ∀ A ∈ 𝒜, Commute X A} =
      Set.range (algebraMap ℂ (Matrix n n ℂ))) :
    ∀ (k : ℕ) (v w : Fin k → EuclideanSpace ℂ n),
      LinearIndependent ℂ v →
      ∃ M ∈ Algebra.adjoin ℂ 𝒜, ∀ i : Fin k, WithLp.toLp 2 (M *ᵥ (v i).ofLp) = w i := by
  let R := Algebra.adjoin ℂ 𝒜
  have hsim := inv_submodule_eq_bot_or_top_of_centralizer_eq_scalars h𝒜 hcent
  intro k; induction k with
  | zero => intro v w _; exact ⟨0, R.zero_mem, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro v w hv
    have hv_init : LinearIndependent ℂ (Fin.init v) :=
      hv.comp Fin.castSucc (Fin.castSucc_injective k)
    obtain ⟨M₀, hM₀, hM₀_eq⟩ := ih (Fin.init v) (Fin.init w) hv_init
    let target : EuclideanSpace ℂ n := w (Fin.last k) - WithLp.toLp 2 (M₀ *ᵥ (v (Fin.last k)).ofLp)
    let W : Submodule ℂ (EuclideanSpace ℂ n) :=
      { carrier := {x | ∃ M ∈ R, (∀ i : Fin k, M *ᵥ (v i.castSucc).ofLp = 0) ∧
          WithLp.toLp 2 (M *ᵥ (v (Fin.last k)).ofLp) = x}
        add_mem' := by
          rintro _ _ ⟨M₁, h₁, h1, rfl⟩ ⟨M₂, h₂, h2, rfl⟩
          exact ⟨M₁ + M₂, R.add_mem h₁ h₂, fun i ↦ by simp [Matrix.add_mulVec, h1 i, h2 i],
            by ext a; simp [Matrix.add_mulVec]⟩
        zero_mem' := ⟨0, R.zero_mem, fun _ ↦ by simp, by ext a; simp⟩
        smul_mem' := by
          rintro c _ ⟨M, hM, h0, rfl⟩
          exact ⟨c • M, Subalgebra.smul_mem R hM c, fun i ↦ by simp [Matrix.smul_mulVec, h0 i],
            by ext a; simp [Matrix.smul_mulVec]⟩ }
    have hW_inv : ∀ M' ∈ R, ∀ x ∈ W, WithLp.toLp 2 (M' *ᵥ x.ofLp) ∈ W := by
      rintro M' hM' _ ⟨M, hM, h0, rfl⟩
      exact ⟨M' * M, R.mul_mem hM' hM,
        fun i ↦ by rw [← Matrix.mulVec_mulVec, h0 i, Matrix.mulVec_zero],
        by ext a; simp [Matrix.mulVec_mulVec]⟩
    have htarget_mem : target ∈ W := by
      rcases hsim W hW_inv with hbot | htop
      · have hW_bot : ∀ M ∈ R, (∀ i : Fin k, M *ᵥ (v i.castSucc).ofLp = 0) →
            M *ᵥ (v (Fin.last k)).ofLp = 0 := fun M hM h0 ↦ by
          have hmem : WithLp.toLp 2 (M *ᵥ (v (Fin.last k)).ofLp) ∈ W := ⟨M, hM, h0, rfl⟩
          rw [hbot, Submodule.mem_bot] at hmem; exact congr_arg WithLp.ofLp hmem
        cases k with
        | zero =>
          exfalso; have h0 := hW_bot 1 R.one_mem (fun i ↦ Fin.elim0 i)
          rw [Matrix.one_mulVec] at h0; exact hv.ne_zero 0 (by ext a; exact congr_fun h0 a)
        | succ m =>
          let u : EuclideanSpace ℂ n := v (Fin.last (m + 1))
          have hu_ne : u ≠ 0 := hv.ne_zero (Fin.last (m + 1))
          obtain ⟨S, hS, hS_eq⟩ := ih (Fin.init v) (Pi.single (Fin.last m) u) hv_init
          have hS_init : ∀ i : Fin m, S *ᵥ (v i.castSucc.castSucc).ofLp = 0 := fun i ↦ by
            simpa [Fin.init, Pi.single_apply, Fin.castSucc_ne_last i] using
              congr_arg WithLp.ofLp (hS_eq i.castSucc)
          have hS_last : S *ᵥ (v (Fin.last m).castSucc).ofLp = u.ofLp := by
            simpa [Fin.init] using congr_arg WithLp.ofLp (hS_eq (Fin.last m))
          let O_u : Submodule ℂ (EuclideanSpace ℂ n) :=
            { carrier := {x | ∃ M ∈ R, WithLp.toLp 2 (M *ᵥ u.ofLp) = x}
              add_mem' := by rintro _ _ ⟨M₁, h₁, rfl⟩ ⟨M₂, h₂, rfl⟩
                             exact ⟨M₁ + M₂, R.add_mem h₁ h₂, by ext a; simp [Matrix.add_mulVec]⟩
              zero_mem' := ⟨0, R.zero_mem, by ext a; simp⟩
              smul_mem' := by
                rintro c _ ⟨M, hM, rfl⟩
                exact ⟨c • M, Subalgebra.smul_mem R hM c, by ext a; simp [Matrix.smul_mulVec]⟩ }
          have hO_inv : ∀ M' ∈ R, ∀ x ∈ O_u, WithLp.toLp 2 (M' *ᵥ x.ofLp) ∈ O_u := by
            rintro M' hM' _ ⟨M, hM, rfl⟩
            exact ⟨M' * M, R.mul_mem hM' hM, by ext a; simp [Matrix.mulVec_mulVec]⟩
          have hO_top : O_u = ⊤ := (hsim O_u hO_inv).resolve_left fun hbotO ↦ hu_ne <| by
            have hu_mem : u ∈ O_u := ⟨1, R.one_mem, by ext a; simp⟩
            rwa [hbotO, Submodule.mem_bot] at hu_mem
          have hM_witness : ∀ x : EuclideanSpace ℂ n, ∃ M ∈ R, WithLp.toLp 2 (M *ᵥ u.ofLp) = x :=
            fun x ↦ by have hx : x ∈ O_u := hO_top ▸ trivial; exact hx
          have hwell_def : ∀ M₁ ∈ R, ∀ M₂ ∈ R,
              M₁ *ᵥ u.ofLp = M₂ *ᵥ u.ofLp → M₁ *ᵥ (S *ᵥ u.ofLp) = M₂ *ᵥ (S *ᵥ u.ofLp) := by
            intro M₁ hM₁ M₂ hM₂ hMeq
            have hdiff_ann : ∀ i : Fin (m + 1), ((M₁ - M₂) * S) *ᵥ (v i.castSucc).ofLp = 0 :=
              Fin.lastCases
                (by rw [← Matrix.mulVec_mulVec, hS_last, Matrix.sub_mulVec, hMeq, sub_self])
                (fun j ↦ by rw [← Matrix.mulVec_mulVec, hS_init j, Matrix.mulVec_zero])
            have h0 := hW_bot ((M₁ - M₂) * S) (R.mul_mem (R.sub_mem hM₁ hM₂) hS) hdiff_ann
            rwa [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, sub_eq_zero] at h0
          let T_mat : Matrix n n ℂ := Matrix.of fun i j ↦
            ((hM_witness (WithLp.toLp 2 (Pi.single j 1))).choose *ᵥ (S *ᵥ u.ofLp)) i
          have hT_apply : ∀ M ∈ R, T_mat *ᵥ (M *ᵥ u.ofLp) = M *ᵥ (S *ᵥ u.ofLp) := by
            intro M hM; ext i
            have hlin : ∀ x : EuclideanSpace ℂ n,
                T_mat *ᵥ x.ofLp = (hM_witness x).choose *ᵥ (S *ᵥ u.ofLp) := by
              intro x
              have hx_eq : x.ofLp = ∑ j : n, x.ofLp j • Pi.single j (1 : ℂ) := by
                ext a; simp [Pi.single_apply]
              let M_sum : Matrix n n ℂ :=
                ∑ j : n, x.ofLp j • (hM_witness (WithLp.toLp 2 (Pi.single j 1))).choose
              have hM_sum_mem : M_sum ∈ R := sum_mem fun j _ ↦ Subalgebra.smul_mem R
                (hM_witness (WithLp.toLp 2 (Pi.single j 1))).choose_spec.1 _
              have hM_sum_u : M_sum *ᵥ u.ofLp = x.ofLp := by
                rw [hx_eq]; simp only [M_sum, Matrix.sum_mulVec, Matrix.smul_mulVec]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                congr 1; exact congr_arg WithLp.ofLp
                  (hM_witness (WithLp.toLp 2 (Pi.single j 1))).choose_spec.2
              have hwd := hwell_def M_sum hM_sum_mem (hM_witness x).choose
                (hM_witness x).choose_spec.1
                (hM_sum_u.trans (congr_arg WithLp.ofLp (hM_witness x).choose_spec.2).symm)
              rw [← hwd]; ext a
              have h1 : (T_mat *ᵥ x.ofLp) a = ∑ j : n,
                  ((hM_witness (WithLp.toLp 2 (Pi.single j 1))).choose *ᵥ (S *ᵥ u.ofLp)) a *
                    x.ofLp j := by simp [T_mat, Matrix.mulVec, dotProduct]
              have h2 : (M_sum *ᵥ (S *ᵥ u.ofLp)) a = ∑ j : n, x.ofLp j *
                  ((hM_witness (WithLp.toLp 2 (Pi.single j 1))).choose *ᵥ (S *ᵥ u.ofLp)) a := by
                change ((∑ j : n, x.ofLp j •
                  (hM_witness (WithLp.toLp 2 (Pi.single j 1))).choose) *ᵥ (S *ᵥ u.ofLp)) a = _
                rw [Matrix.sum_mulVec, Finset.sum_apply]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
              rw [h1, h2]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
            have hwM := hM_witness (WithLp.toLp 2 (M *ᵥ u.ofLp))
            exact (congr_fun (hlin (WithLp.toLp 2 (M *ᵥ u.ofLp))) i).trans
              (congr_fun (hwell_def _ hwM.choose_spec.1 M hM
                (congr_arg WithLp.ofLp hwM.choose_spec.2)) i)
          have hT_comm : ∀ A ∈ 𝒜, Commute T_mat A := by
            intro A hA; have hA_mem : A ∈ R := Algebra.subset_adjoin hA; ext i j
            obtain ⟨M_j, hM_j, hM_j_eq⟩ := hM_witness (WithLp.toLp 2 (Pi.single j 1))
            have hM_j_u : M_j *ᵥ u.ofLp = Pi.single j 1 := congr_arg WithLp.ofLp hM_j_eq
            have h1 : (T_mat * A) *ᵥ (Pi.single j 1) = (A * T_mat) *ᵥ (Pi.single j 1) := by
              calc
                (T_mat * A) *ᵥ (Pi.single j 1) = T_mat *ᵥ ((A * M_j) *ᵥ u.ofLp) := by
                  rw [← hM_j_u, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
                _ = (A * M_j) *ᵥ (S *ᵥ u.ofLp) := hT_apply (A * M_j) (R.mul_mem hA_mem hM_j)
                _ = A *ᵥ (T_mat *ᵥ (M_j *ᵥ u.ofLp)) := by
                  rw [hT_apply M_j hM_j, Matrix.mulVec_mulVec, Matrix.mul_assoc,
                    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
                _ = (A * T_mat) *ᵥ (Pi.single j 1) := by rw [Matrix.mulVec_mulVec, hM_j_u]
            simpa [Matrix.mulVec_single] using congr_fun h1 i
          obtain ⟨c, hc⟩ : T_mat ∈ Set.range (algebraMap ℂ (Matrix n n ℂ)) := hcent ▸ hT_comm
          have hSu_eq : S *ᵥ u.ofLp = c • u.ofLp := by
            have h1 := hT_apply 1 R.one_mem; rw [Matrix.one_mulVec, ← hc] at h1
            ext i; simpa [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal] using
              (congr_fun h1 i).symm
          let v'_last : EuclideanSpace ℂ n := u - c • v (Fin.last m).castSucc
          have hS_v'_last : S *ᵥ v'_last.ofLp = 0 := by
            change S *ᵥ (u.ofLp - c • (v (Fin.last m).castSucc).ofLp) = 0
            rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hS_last, hSu_eq, sub_self]
          let v' : Fin (m + 1) → EuclideanSpace ℂ n := Fin.snoc (Fin.init (Fin.init v)) v'_last
          obtain ⟨S', hS', hS'_eq⟩ :=
            ih v' (Pi.single (Fin.last m) target) (linearIndependent_snoc_sub hv c)
          have hS'_init : ∀ i : Fin m, S' *ᵥ (v i.castSucc.castSucc).ofLp = 0 := fun i ↦ by
            simpa [v', Fin.snoc_castSucc, Fin.init, Pi.single_apply, Fin.castSucc_ne_last i] using
              congr_arg WithLp.ofLp (hS'_eq i.castSucc)
          have hS'_last : WithLp.toLp 2 (S' *ᵥ v'_last.ofLp) = target := by
            simpa [v', Fin.snoc_last] using hS'_eq (Fin.last m)
          obtain ⟨Q, hQ, hQ_eq⟩ := hM_witness (WithLp.toLp 2 (S' *ᵥ (v (Fin.last m).castSucc).ofLp))
          have hQ_u : Q *ᵥ u.ofLp = S' *ᵥ (v (Fin.last m).castSucc).ofLp :=
            congr_arg WithLp.ofLp hQ_eq
          let M₁ : Matrix n n ℂ := S' - Q * S
          have hM₁_ann : ∀ i : Fin (m + 1), M₁ *ᵥ (v i.castSucc).ofLp = 0 := Fin.lastCases
            (by simp [M₁, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hS_last, hQ_u])
            (fun j ↦ by simp [M₁, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hS'_init j, hS_init j])
          have hM₁_target : WithLp.toLp 2 (M₁ *ᵥ u.ofLp) = target := by
            have hM₁_u : M₁ *ᵥ u.ofLp = S' *ᵥ v'_last.ofLp := by
              rw [show u.ofLp = v'_last.ofLp + c • (v (Fin.last m).castSucc).ofLp by simp [v'_last],
                Matrix.mulVec_add, Matrix.mulVec_smul, hM₁_ann (Fin.last m), smul_zero, add_zero]
              simp [M₁, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hS_v'_last]
            ext a; simpa [hM₁_u] using congr_arg (fun x : EuclideanSpace ℂ n ↦ x.ofLp a) hS'_last
          exact ⟨M₁, R.sub_mem hS' (R.mul_mem hQ hS), hM₁_ann, hM₁_target⟩
      · exact htop ▸ trivial
    obtain ⟨M₁, hM₁, hM₁_init, hM₁_last⟩ := htarget_mem
    refine ⟨M₀ + M₁, R.add_mem hM₀ hM₁, Fin.lastCases ?_ fun j ↦ ?_⟩
    · ext a; have ha1 := congr_arg (fun x : EuclideanSpace ℂ n ↦ x.ofLp a) hM₁_last
      change (M₁ *ᵥ (v (Fin.last k)).ofLp) a =
        (w (Fin.last k)).ofLp a - (M₀ *ᵥ (v (Fin.last k)).ofLp) a at ha1
      change ((M₀ + M₁) *ᵥ (v (Fin.last k)).ofLp) a = (w (Fin.last k)).ofLp a
      rw [Matrix.add_mulVec, Pi.add_apply, ha1, add_sub_cancel]
    · ext a; have ha0 := congr_arg (fun x : EuclideanSpace ℂ n ↦ x.ofLp a) (hM₀_eq j)
      change (M₀ *ᵥ (v j.castSucc).ofLp) a = (w j.castSucc).ofLp a at ha0
      change ((M₀ + M₁) *ᵥ (v j.castSucc).ofLp) a = (w j.castSucc).ofLp a
      rw [Matrix.add_mulVec, Pi.add_apply, ha0, hM₁_init j, Pi.zero_apply, add_zero]

/-- **Appendix A (`sec:frigerio`)**: For a `conjTranspose`-closed set `𝒜` of matrices on `n`,
the commutant `𝒜'` consists solely of scalar multiples of the identity if and only if `𝒜`
generates `Matrix n n ℂ` as a `ℂ`-algebra. -/
theorem centralizer_eq_scalars_iff_adjoin_eq_top
    {𝒜 : Set (Matrix n n ℂ)} (h𝒜 : ∀ A ∈ 𝒜, Aᴴ ∈ 𝒜) :
    {X : Matrix n n ℂ | ∀ A ∈ 𝒜, Commute X A} =
        Set.range (algebraMap ℂ (Matrix n n ℂ)) ↔ Algebra.adjoin ℂ 𝒜 = ⊤ := by
  constructor
  · intro hcent; rw [eq_top_iff]; intro M _
    let e := Fintype.equivFin n
    let v : Fin (Fintype.card n) → EuclideanSpace ℂ n :=
      fun i ↦ WithLp.toLp 2 (Pi.single (e.symm i) 1)
    have hv : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have hi := congr_arg (fun x : EuclideanSpace ℂ n ↦ x.ofLp (e.symm i)) hg
      simpa [v, Pi.single_apply, e.symm.injective.eq_iff] using hi
    obtain ⟨M', hM', hM'_eq⟩ := jacobson_interpolation_of_centralizer_eq_scalars h𝒜 hcent
      (Fintype.card n) v (fun i ↦ WithLp.toLp 2 (M *ᵥ (v i).ofLp)) hv
    have hMeq : M' = M := by
      ext a b; simpa [v, e.symm_apply_apply, Matrix.mulVec_single] using
        congr_arg (fun x : EuclideanSpace ℂ n ↦ x.ofLp a) (hM'_eq (e b))
    rwa [← hMeq]
  · intro hgen; ext X; simp only [Set.mem_ofPred_eq, Set.mem_range]
    refine ⟨fun hX ↦ ?_, fun ⟨c, hc⟩ A _ ↦ hc ▸ Algebra.commutes c A⟩
    have hcomm : ∀ M : Matrix n n ℂ, Commute X M := fun M ↦ by
      have hM : M ∈ Algebra.adjoin ℂ 𝒜 := hgen ▸ trivial
      induction hM using Algebra.adjoin_induction with
      | mem A hA => exact hX A hA
      | algebraMap c => exact (Algebra.commutes c X).symm
      | add _ _ _ _ ih₁ ih₂ => exact ih₁.add_right ih₂
      | mul _ _ _ _ ih₁ ih₂ => exact ih₁.mul_right ih₂
    rcases isEmpty_or_nonempty n with _ | ⟨⟨i₀⟩⟩
    · exact ⟨0, by ext i; exact isEmptyElim i⟩
    · refine ⟨X i₀ i₀, ?_⟩; ext i j; by_cases hij : i = j
      · subst hij; have hc := congr_fun (congr_fun (hcomm (Matrix.single i₀ i 1)) i₀) i
        simpa [Matrix.mul_apply, Matrix.single_apply, Matrix.algebraMap_eq_diagonal] using hc
      · have hc := congr_fun (congr_fun (hcomm (Matrix.single j j 1)) i) j
        simpa [Matrix.mul_apply, Matrix.single_apply, Matrix.algebraMap_eq_diagonal, hij,
          eq_comm] using hc

/-- **Appendix A (`sec:frigerio`, necessity direction)**: If `H` is Hermitian and `ρ₀` is a
positive definite NESS that is the unique NESS of `(H, L)`, then every matrix commuting with
`H`, `L m`, and `(L m)ᴴ` is a scalar multiple of the identity. -/
theorem centralizer_eq_scalars_of_unique_posDef_isNESS [Fintype ι]
    {H : Matrix n n ℂ} {L : ι → Matrix n n ℂ} (hH : H.IsHermitian)
    {ρ₀ : Matrix n n ℂ} (hρ₀_pd : ρ₀.PosDef) (hρ₀ : IsNESS H L ρ₀)
    (huniq : ∀ ρ, IsNESS H L ρ → ρ = ρ₀)
    {X : Matrix n n ℂ} (hXH : Commute X H) (hXL : ∀ m, Commute X (L m))
    (hXL_adj : ∀ m, Commute X (L m)ᴴ) : ∃ c : ℂ, X = algebraMap ℂ (Matrix n n ℂ) c := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact ⟨0, by ext i; exact isEmptyElim i⟩
  have hX_adj_H : Commute Xᴴ H := by
    rw [Commute, SemiconjBy]; simpa [Matrix.conjTranspose_mul, hH.eq] using
      (congr_arg Matrix.conjTranspose hXH.eq).symm
  have hX_adj_L : ∀ m : ι, Commute Xᴴ (L m) := fun m ↦ by
    rw [Commute, SemiconjBy]; simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      using (congr_arg Matrix.conjTranspose (hXL_adj m).eq).symm
  have hX_adj_L_adj : ∀ m : ι, Commute Xᴴ (L m)ᴴ := fun m ↦ by
    rw [Commute, SemiconjBy]; simpa [Matrix.conjTranspose_mul] using
      (congr_arg Matrix.conjTranspose (hXL m).eq).symm
  have hherm_case : ∀ A : Matrix n n ℂ, A.IsHermitian →
      Commute A H → (∀ m, Commute A (L m)) → (∀ m, Commute A (L m)ᴴ) →
      ∃ c : ℂ, A = algebraMap ℂ (Matrix n n ℂ) c := by
    intro A hA hAH hAL hAL_adj
    have hL_right : lindbladian H L (ρ₀ * A) = 0 := by
      have hcomm_eq : lindbladian H L (ρ₀ * A) = lindbladian H L ρ₀ * A := by
        simp only [lindbladian_apply, Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul,
          Finset.sum_mul]; congr 1
        · congr 1; rw [← Matrix.mul_assoc H ρ₀ A, Matrix.mul_assoc ρ₀ A H, hAH.eq,
            ← Matrix.mul_assoc ρ₀ H A]
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hL_adj_L : Commute A ((L m)ᴴ * L m) := (hAL_adj m).mul_right (hAL m)
          have h1 : L m * (ρ₀ * A) * (L m)ᴴ = L m * ρ₀ * (L m)ᴴ * A := by
            rw [Matrix.mul_assoc (L m) (ρ₀ * A) (L m)ᴴ, Matrix.mul_assoc ρ₀ A (L m)ᴴ,
              (hAL_adj m).eq, ← Matrix.mul_assoc ρ₀ (L m)ᴴ A,
              ← Matrix.mul_assoc (L m) (ρ₀ * (L m)ᴴ) A, ← Matrix.mul_assoc (L m) ρ₀ (L m)ᴴ]
          have h2 : (L m)ᴴ * L m * (ρ₀ * A) = (L m)ᴴ * L m * ρ₀ * A := (Matrix.mul_assoc _ _ _).symm
          have h3 : ρ₀ * A * ((L m)ᴴ * L m) = ρ₀ * ((L m)ᴴ * L m) * A := by
            rw [Matrix.mul_assoc ρ₀ A _, hL_adj_L.eq, ← Matrix.mul_assoc ρ₀ _ A]
          rw [h1, h2, h3]
      rw [hcomm_eq, hρ₀.lindbladian_eq_zero, Matrix.zero_mul]
    have hL_left : lindbladian H L (A * ρ₀) = 0 := by
      have hadj : (lindbladian H L (ρ₀ * A))ᴴ = lindbladian H L (A * ρ₀) := by
        rw [conjTranspose_lindbladian hH, Matrix.conjTranspose_mul, hA.eq,
          hρ₀.isDensityMatrix.isHermitian.eq]
      rw [← hadj, hL_right, Matrix.conjTranspose_zero]
    let M : Matrix n n ℂ := ρ₀ * A + A * ρ₀
    have hM_herm : M.IsHermitian := by
      change Mᴴ = M; simp [M, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hA.eq,
        hρ₀.isDensityMatrix.isHermitian.eq, add_comm]
    have hLM : lindbladian H L M = 0 := by simp [M, map_add, hL_right, hL_left]
    obtain ⟨ε, hε_pos, hpd_pert⟩ := exists_pos_smul_add_posDef hρ₀_pd hM_herm
    let P : Matrix n n ℂ := ρ₀ + (ε : ℂ) • M
    have htr_pos : 0 < P.trace.re := (Complex.pos_iff.mp hpd_pert.trace_pos).1
    have htr_im : 0 = P.trace.im := (Complex.pos_iff.mp hpd_pert.trace_pos).2
    have htr_ne : P.trace ≠ 0 := fun h0 ↦ by simp [h0] at htr_pos
    let ρ₁ : Matrix n n ℂ := P.trace⁻¹ • P
    have hρ₁_ness : IsNESS H L ρ₁ := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have hinv_nonneg : (0 : ℂ) ≤ P.trace⁻¹ := by
          have hP_eq : P.trace = (P.trace.re : ℂ) := Complex.ext rfl htr_im.symm
          have hinv_eq : P.trace⁻¹ = ((P.trace.re)⁻¹ : ℝ) := by rw [hP_eq, Complex.ofReal_inv]; rfl
          rw [Complex.nonneg_iff, hinv_eq, Complex.ofReal_re, Complex.ofReal_im]
          exact ⟨inv_nonneg.mpr htr_pos.le, rfl⟩
        exact hpd_pert.posSemidef.smul hinv_nonneg
      · simp [ρ₁, Matrix.trace_smul, inv_mul_cancel₀ htr_ne]
      · simp [ρ₁, P, map_add, map_smul, hρ₀.lindbladian_eq_zero, hLM]
    have hP_eq : P = P.trace • ρ₀ := by
      simpa [ρ₁, smul_smul, mul_inv_cancel₀ htr_ne] using
        congr_arg (fun Z : Matrix n n ℂ ↦ P.trace • Z) (huniq ρ₁ hρ₁_ness)
    let c₀ : ℂ := (ε : ℂ)⁻¹ * (P.trace - 1)
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
    have hM_eq : M = c₀ • ρ₀ := by
      have hsub : (ε : ℂ) • M = (P.trace - 1) • ρ₀ := by
        have h1 : (ε : ℂ) • M = P - ρ₀ := by dsimp only [P]; abel
        rw [h1]; conv_lhs => rw [hP_eq]
        rw [sub_smul, one_smul]
      have h3 := congr_arg (fun Z : Matrix n n ℂ ↦ (ε : ℂ)⁻¹ • Z) hsub
      rwa [smul_smul, inv_mul_cancel₀ hεC, one_smul, smul_smul] at h3
    let c : ℂ := c₀ / 2
    let B : Matrix n n ℂ := A - algebraMap ℂ (Matrix n n ℂ) c
    have hc_real : star c = c := by
      have htr_M : M.trace = c₀ := by
        rw [hM_eq, Matrix.trace_smul, hρ₀.isDensityMatrix.trace_eq_one, smul_eq_mul, mul_one]
      have htr_herm : star M.trace = M.trace := by rw [← Matrix.trace_conjTranspose, hM_herm.eq]
      have hc₀_star : star c₀ = c₀ := by rwa [htr_M] at htr_herm
      simp [c, hc₀_star, div_eq_mul_inv]
    have hB_herm : B.IsHermitian := hA.sub <| by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.algebraMap_eq_diagonal,
        Matrix.diagonal_apply, eq_comm]; split_ifs <;> simp [hc_real]
    have hanticomm : ρ₀ * B + B * ρ₀ = 0 := by
      have hscal : algebraMap ℂ (Matrix n n ℂ) c = c • (1 : Matrix n n ℂ) := by
        ext i j; simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      have h1 : ρ₀ * B + B * ρ₀ = M - (2 * c) • ρ₀ := by
        simp only [B, M, hscal, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul, two_mul, add_smul]; abel
      rw [h1, show 2 * c = c₀ by simp [c]; ring, hM_eq, sub_self]
    have heig_zero : ∀ k : n, hB_herm.eigenvalues k = 0 := by
      intro k
      let v : n → ℂ := (hB_herm.eigenvectorBasis k).ofLp
      have hv_ne : v ≠ 0 := fun hv0 ↦ hB_herm.eigenvectorBasis.orthonormal.ne_zero k
        (by ext i; exact congr_fun hv0 i)
      have hv_eig : B *ᵥ v = ((hB_herm.eigenvalues k : ℝ) : ℂ) • v := by
        simpa [v] using hB_herm.mulVec_eigenvectorBasis k
      have hquad0 : star v ⬝ᵥ ((ρ₀ * B + B * ρ₀) *ᵥ v) = 0 := by
        rw [hanticomm, Matrix.zero_mulVec, dotProduct_zero]
      have hquad_eval : star v ⬝ᵥ ((ρ₀ * B + B * ρ₀) *ᵥ v) =
          ((2 * hB_herm.eigenvalues k : ℝ) : ℂ) * (star v ⬝ᵥ (ρ₀ *ᵥ v)) := by
        rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hv_eig, Matrix.mulVec_smul, dotProduct_smul]
        have hleft : star v ⬝ᵥ (B *ᵥ (ρ₀ *ᵥ v)) =
            ((hB_herm.eigenvalues k : ℝ) : ℂ) * (star v ⬝ᵥ (ρ₀ *ᵥ v)) := by
          rw [Matrix.dotProduct_mulVec]
          have hstarB : star v ᵥ* B = ((hB_herm.eigenvalues k : ℝ) : ℂ) • star v := by
            conv_lhs => rw [← hB_herm.eq]
            rw [← Matrix.star_mulVec, hv_eig, star_smul, Complex.star_def, Complex.conj_ofReal]
          rw [hstarB, smul_dotProduct, smul_eq_mul]
        rw [hleft, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      rw [hquad_eval] at hquad0
      have h2eig0 : ((2 * hB_herm.eigenvalues k : ℝ) : ℂ) = 0 :=
        (mul_eq_zero.mp hquad0).resolve_right (ne_of_gt (hρ₀_pd.dotProduct_mulVec_pos hv_ne))
      rw [Complex.ofReal_eq_zero] at h2eig0; linarith
    have hB_zero : B = 0 := by
      rw [hB_herm.spectral_theorem]
      have hdiag0 : Matrix.diagonal (Complex.ofReal ∘ hB_herm.eigenvalues) = 0 := by
        ext i j; simp [Matrix.diagonal_apply, heig_zero]
      simp [hdiag0]
    exact ⟨c, sub_eq_zero.mp hB_zero⟩
  let Y : Matrix n n ℂ := ((1 : ℂ) / 2) • (X + Xᴴ)
  let Z : Matrix n n ℂ := (-(Complex.I / 2)) • (X - Xᴴ)
  have hY_herm : Y.IsHermitian := by
    change Yᴴ = Y; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, show star ((1 : ℂ) / 2) = (1 : ℂ) / 2 by
        simp [div_eq_mul_inv], add_comm]
  have hZ_herm : Z.IsHermitian := by
    change Zᴴ = Z; simp only [Z, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, show star (-(Complex.I / 2)) = Complex.I / 2 by
        simp [div_eq_mul_inv]]
    ext i j; simp [sub_eq_add_neg]; ring
  obtain ⟨cY, hcY⟩ := hherm_case Y hY_herm ((hXH.add_left hX_adj_H).smul_left _)
    (fun m ↦ ((hXL m).add_left (hX_adj_L m)).smul_left _)
    (fun m ↦ ((hXL_adj m).add_left (hX_adj_L_adj m)).smul_left _)
  obtain ⟨cZ, hcZ⟩ := hherm_case Z hZ_herm ((hXH.sub_left hX_adj_H).smul_left _)
    (fun m ↦ ((hXL m).sub_left (hX_adj_L m)).smul_left _)
    (fun m ↦ ((hXL_adj m).sub_left (hX_adj_L_adj m)).smul_left _)
  refine ⟨cY + Complex.I * cZ, ?_⟩
  have hX_decomp : X = Y + Complex.I • Z := by
    ext i j; simp only [Y, Z, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination ((X i j - Xᴴ i j) / 2) * Complex.I_sq
  rw [hX_decomp, hcY, hcZ, map_add, map_mul]
  ext i j; simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]

end Frigerio

end Papers.arxiv_2309_00335
