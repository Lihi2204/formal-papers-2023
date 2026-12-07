module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Umekawa, Jaeha Lee, Naomichi Hatano,
   "Advantages of the Kirkwood-Dirac distribution among general quasi-probabilities for
   finite-state quantum systems", arXiv:2309.06836 (v1), https://arxiv.org/abs/2309.06836, DOI:
   https://doi.org/10.1093/ptep/ptae005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06836.SpinHalfExamples

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# General Finite-State Quantum Systems and Quasi-Probability Bounds

This module formalizes Section 5 and the marginal-consistency, Lie-Trotter limit, and Wigner
non-discreteness complements of Subsections 2.1, 3.2, and 3.4 of Shun Umekawa, Jaeha Lee, and
Naomichi Hatano, *Advantages of the Kirkwood-Dirac distribution among general quasi-probabilities
for finite-state quantum systems* (`arXiv:2309.06836v1`), under standard Lean axioms.

## Main declarations

- **Marginal consistency (Subsec. 2.1, Eqs. 21-22)**: `qjpd_unitaryExp_eq_sum_delta`,
  `qjpd_marginal_left_eq_sum_delta`, `qjpd_marginal_right_eq_sum_delta`,
  `sum_filter_planeWave_marginal_left_eq_bornProb`,
  `sum_filter_planeWave_marginal_right_eq_bornProb`.
- **Lie-Trotter & Wigner non-delta (Subsecs. 2.1, 3.2, 3.4)**:
  `tendsto_kirkwoodDiracPow_wignerHashedOp2`,
  `tendsto_kirkwoodDiracPow_wignerHashedOp2_spinHalf_xy`,
  `wignerDist2_spinHalf_xy_rhoZPlus_not_eq_sum_delta`.
- **Possible-value support (Prop. 5.1)**: `kirkwoodDiracWeight`, `kirkwoodDiracWeight_def`,
  `kirkwoodDiracHashedOp_eq_planeWave_sum`, `kirkwoodDiracDist_eq_sum_delta`,
  `dsupport_kirkwoodDiracDist_subset`, `isVanishingOn_kirkwoodDiracDist`,
  `sum_kirkwoodDiracCoeff_eq_trace`, `kirkwoodDirac_product_ansatz_counterexample`.
- **Degeneracy bounds (Prop. 5.2, Cors. 5.1-5.2) & `3 x 3` counterexample**:
  `tracelessHermitianSubmodule`, `finrank_tracelessHermitianSubmodule`,
  `exists_pos_isDensityMatrix_add_smul`,
  `card_eigenvalueFinset_ineq_of_isStateDistinguishable_kirkwoodDiracDist2`,
  `card_eigenvalueFinset_same_bound`, `card_eigenvalueFinset_nondegenerate_bound`,
  `nondegenerate_fin_two_eq`, `nondegenerate_fin_three_eq`, `redSpinA`, `redSpinB`,
  `redRhoPlus`, `redRhoMinus`, `eigenvalueFinset_redSpinA`, `eigenvalueFinset_redSpinB`,
  `redSpin_satisfies_degeneracy_ineq`, `not_isStateDistinguishable_kirkwoodDiracDist2_redSpin`.

## Source correspondence

Corresponds to `umekawa-lee-hatano.tex` (`arXiv:2309.06836v1`):
- Subsections 2.1, 3.2, and 3.4 (Equations (12), (21)–(22), and (48), lines 189, 234–245,
  579–590, and 838): marginal consistency, Lie–Trotter limit, and Wigner non-discreteness.
- Section 5, Subsections 5.1–5.2 (Propositions 5.1–5.2, Corollaries 5.1–5.2, and
  Equations (160)–(171), lines 1511–1640): `kirkwoodDiracDist_eq_sum_delta`,
  `dsupport_kirkwoodDiracDist_subset`, degeneracy bounds, and `redSpinA`/`redSpinB`.

## Formalization notes

In Proposition 5.1, Equation (165) (lines 1560–1563) writes the `n`-observable Kirkwood-Dirac
distribution as a factorized product `∏_{k=1}^n ∑_{l=1}^N c_{kl} δ(x_k - α_{kl})`, which does not
hold in general: `kirkwoodDiracDist_eq_sum_delta` proves the unfactorized delta-sum expansion, and
`kirkwoodDirac_product_ansatz_counterexample` refutes the printed product ansatz for `(J₁, J₂)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_06836

open Complex Filter MeasureTheory Set
open scoped ComplexOrder ContDiff ENNReal FourierTransform InnerProductSpace Matrix SchwartzMap
  Topology

private lemma sum_dist_apply {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (g : ι → 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    (∑ i ∈ s, g i) φ = ∑ i ∈ s, g i φ := by
  induction s using Finset.cons_induction <;> simp [*]

private lemma continuous_rescaled_trace {n : ℕ} {m : Type*} [Fintype m]
    {H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ} (hH : IsAdmissibleHashedOp H)
    (ρ : Matrix m m ℂ) :
    Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦ (H ((2 * Real.pi) • ξ) * ρ).trace := by
  have hcont := (isAdmissibleHashedOp_iff.mp hH).1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; fun_prop

private lemma memLp_rescaled_trace {n : ℕ} {m : Type*} [Fintype m]
    {H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ} (hH : IsAdmissibleHashedOp H)
    (ρ : Matrix m m ℂ) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (H ((2 * Real.pi) • ξ) * ρ).trace) ⊤
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  rcases isAdmissibleHashedOp_iff.mp hH with ⟨_, C, hC⟩
  refine memLp_top_of_bound (continuous_rescaled_trace hH ρ).aestronglyMeasurable
    (∑ i : m, ∑ j : m, ‖ρ j i‖ * |C|) (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left ((hC ((2 * Real.pi) • ξ) i j).trans (le_abs_self C))
    (norm_nonneg _)

private lemma coeFn_sum_smul_toLp {E ι : Type*} [MeasurableSpace E]
    {μ : Measure E} (s : Finset ι) (c : ι → ℂ) (g : ι → E → ℂ) (hg : ∀ b, MemLp (g b) ⊤ μ) :
    (⇑(∑ b ∈ s, c b • (hg b).toLp (g b)) : E → ℂ) =ᵐ[μ] fun ξ ↦ ∑ b ∈ s, c b * g b ξ := by
  induction s using Finset.cons_induction with
  | empty => filter_upwards [Lp.coeFn_zero ℂ ⊤ μ] with ξ hξ; simpa using hξ
  | cons a s _ ih =>
      simp_rw [Finset.sum_cons]
      filter_upwards [Lp.coeFn_add (c a • (hg a).toLp (g a)) (∑ b ∈ s, c b • (hg b).toLp (g b)),
        Lp.coeFn_smul (c a) ((hg a).toLp (g a)), (hg a).coeFn_toLp, ih]
        with ξ hadd hsm ha hs
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, ha, hs]

private lemma fourierInv_sum_dist {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Finset ι) (g : ι → 𝓢'(E, ℂ)) : 𝓕⁻ (∑ i ∈ s, g i) = ∑ i ∈ s, 𝓕⁻ (g i) := by
  induction s using Finset.cons_induction with
  | empty => ext φ; simp
  | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ← ih]; ext φ
      simp [TemperedDistribution.fourierInv_apply]

private lemma fourierInv_smul_dist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (c : ℂ) (u : 𝓢'(E, ℂ)) : 𝓕⁻ (c • u) = c • 𝓕⁻ u := by
  ext φ; simp [TemperedDistribution.fourierInv_apply]

private lemma qjpd_eq_fourierInv_toLp_trace {n : ℕ} {m : Type*} [Fintype m]
    {H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ} (hH : IsAdmissibleHashedOp H)
    (ρ : Matrix m m ℂ) :
    qjpd H ρ =
      𝓕⁻ ((((memLp_rescaled_trace hH ρ).toLp
        fun ξ ↦ (H ((2 * Real.pi) • ξ) * ρ).trace) :
        Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
  let T := MeasureTheory.Lp.toTemperedDistributionCLM ℂ
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤
  rw [qjpd_def, qjpdOfQJSD_def]; simp_rw [qjsd_apply_of_admissible hH]
  change (∑ i : m, ∑ j : m,
      ρ j i • 𝓕⁻ (T ((hH.memLp_rescaled i j).toLp fun ξ ↦ H ((2 * Real.pi) • ξ) i j))) =
    𝓕⁻ (T ((memLp_rescaled_trace hH ρ).toLp fun ξ ↦ (H ((2 * Real.pi) • ξ) * ρ).trace))
  rw [← Fintype.sum_prod_type' fun i j ↦
    ρ j i • 𝓕⁻ (T ((hH.memLp_rescaled i j).toLp fun ξ ↦ H ((2 * Real.pi) • ξ) i j)),
    Finset.sum_congr rfl fun x _ ↦ (fourierInv_smul_dist _ _).symm, ← fourierInv_sum_dist,
    show (∑ x : m × m, ρ x.2 x.1 •
        T ((hH.memLp_rescaled x.1 x.2).toLp fun ξ ↦ H ((2 * Real.pi) • ξ) x.1 x.2)) =
      T (∑ x : m × m, ρ x.2 x.1 •
        ((hH.memLp_rescaled x.1 x.2).toLp fun ξ ↦ H ((2 * Real.pi) • ξ) x.1 x.2)) by
      rw [map_sum]; exact Finset.sum_congr rfl fun x _ ↦ (map_smul T _ _).symm]
  congr 2; rw [Lp.ext_iff]
  have hae : (fun ξ ↦ ∑ p : m × m, ρ p.2 p.1 * H ((2 * Real.pi) • ξ) p.1 p.2) =ᵐ[volume]
      fun ξ ↦ (H ((2 * Real.pi) • ξ) * ρ).trace := Filter.Eventually.of_forall fun ξ ↦ by
    dsimp only; rw [Fintype.sum_prod_type, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  exact (coeFn_sum_smul_toLp Finset.univ (fun p : m × m ↦ ρ p.2 p.1)
    (fun p ξ ↦ H ((2 * Real.pi) • ξ) p.1 p.2) (fun p ↦ hH.memLp_rescaled p.1 p.2)).trans
    (hae.trans (memLp_rescaled_trace hH ρ).coeFn_toLp.symm)

private lemma rescaled_trace_eq_of_qjpd_eq_fourierInv_toLp {n : ℕ} {m : Type*} [Fintype m]
    {H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ} (hH : IsAdmissibleHashedOp H)
    (ρ : Matrix m m ℂ) {g : EuclideanSpace ℝ (Fin n) → ℂ} (hcont_g : Continuous g)
    (hg_mem : MemLp g ⊤ (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (heq : qjpd H ρ = 𝓕⁻ (((hg_mem.toLp g :
        Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ)))) :
    ∀ ξ, (H ((2 * Real.pi) • ξ) * ρ).trace = g ξ := by
  rw [qjpd_eq_fourierInv_toLp_trace hH ρ] at heq
  have hf := congrArg 𝓕 heq; simp only [FourierTransform.fourier_fourierInv_eq] at hf
  let T := MeasureTheory.Lp.toTemperedDistributionCLM ℂ
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤
  have hker : (memLp_rescaled_trace hH ρ).toLp (fun ξ ↦ (H ((2 * Real.pi) • ξ) * ρ).trace) -
      hg_mem.toLp g ∈ T.ker := LinearMap.mem_ker.mpr <| by
    change T ((memLp_rescaled_trace hH ρ).toLp _ - hg_mem.toLp g) = 0
    rw [map_sub, MeasureTheory.Lp.toTemperedDistributionCLM_apply,
      MeasureTheory.Lp.toTemperedDistributionCLM_apply, hf, sub_self]
  rw [MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot] at hker
  have hae : (fun ξ ↦ (H ((2 * Real.pi) • ξ) * ρ).trace) =ᵐ[volume] g :=
    (memLp_rescaled_trace hH ρ).coeFn_toLp.symm.trans <| by
      rw [sub_eq_zero.mp hker]; exact hg_mem.coeFn_toLp
  exact congrFun ((Continuous.ae_eq_iff_eq (μ := volume)
    (continuous_rescaled_trace hH ρ) hcont_g).mp hae)

private lemma qjpd_eq_iff_trace_eq {n : ℕ} {m : Type*} [Fintype m]
    {H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ} (hH : IsAdmissibleHashedOp H)
    (ρ ρ' : Matrix m m ℂ) :
    qjpd H ρ = qjpd H ρ' ↔ ∀ p, (H p * ρ).trace = (H p * ρ').trace := by
  constructor
  · intro heq p; rw [qjpd_eq_fourierInv_toLp_trace hH ρ'] at heq
    have hpt := rescaled_trace_eq_of_qjpd_eq_fourierInv_toLp hH ρ
      (continuous_rescaled_trace hH ρ') (memLp_rescaled_trace hH ρ') heq ((2 * Real.pi)⁻¹ • p)
    rwa [smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul] at hpt
  · intro hall; rw [qjpd_eq_fourierInv_toLp_trace hH ρ, qjpd_eq_fourierInv_toLp_trace hH ρ']
    congr 2; apply MemLp.toLp_congr; exact Filter.Eventually.of_forall fun ξ ↦ hall _

/-! ### 1. Marginal Consistency (Subsection 2.1, Equations 21-22) -/

private def embed1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ x
private lemma embed1_inj : Function.Injective embed1 := fun _ _ h ↦ by
  simpa [embed1] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
private lemma embed1_ofLp_zero (x : ℝ) : (embed1 x).ofLp 0 = x := by rfl
private lemma embed1_eta (v : EuclideanSpace ℝ (Fin 1)) : embed1 (v.ofLp 0) = v := by
  ext i; fin_cases i; rfl
private lemma inner_embed1 (s : EuclideanSpace ℝ (Fin 1)) (x : ℝ) :
    ⟪s, embed1 x⟫_ℝ = s.ofLp 0 * x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [embed1, dotProduct, mul_comm]

/-- Single-observable QJPD generated by `s ↦ unitaryExp A s` equals the discrete Born-rule
sum `∑_{μ ∈ σ(A)} Tr[E_A(μ) ρ] δ_μ` on `ℝ¹`. -/
theorem qjpd_unitaryExp_eq_sum_delta {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (ρ : Matrix m m ℂ) :
    qjpd (fun s : EuclideanSpace ℝ (Fin 1) ↦ unitaryExp A (s.ofLp 0)) ρ =
      ∑ μ ∈ hA.eigenvalueFinset,
        (hA.eigenvalueProj μ * ρ).trace •
          TemperedDistribution.delta (WithLp.toLp 2 fun _ : Fin 1 ↦ μ) := by
  classical
  let S : Finset (EuclideanSpace ℝ (Fin 1)) := hA.eigenvalueFinset.image embed1
  let M : EuclideanSpace ℝ (Fin 1) → Matrix m m ℂ := fun α ↦ hA.eigenvalueProj (α.ofLp 0)
  have hH : ∀ s : EuclideanSpace ℝ (Fin 1), unitaryExp A (s.ofLp 0) =
      ∑ α ∈ S, Complex.exp (-Complex.I * (⟪s, α⟫_ℝ : ℂ)) • M α := fun s ↦ by
    rw [unitaryExp_eq_sum_eigenvalueProj hA, Finset.sum_image (fun _ _ _ _ h ↦ embed1_inj h)]
    exact Finset.sum_congr rfl fun μ _ ↦ by
      simp only [M, embed1_ofLp_zero, inner_embed1]; congr 2; push_cast; ring
  rw [qjpd_eq_sum_delta_of_planeWave_sum S M hH ρ,
    Finset.sum_image (fun _ _ _ _ h ↦ embed1_inj h)]
  exact Finset.sum_congr rfl fun μ _ ↦ by simp [M, embed1]

/-- Left marginal consistency (Equation 22): restricting an admissible hashed operator satisfying
`HasStandardMarginals2 A B H` to `(s, 0)` yields the discrete Born-rule delta sum of `A`. -/
theorem qjpd_marginal_left_eq_sum_delta {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hA : A.IsHermitian) {H : EuclideanSpace ℝ (Fin 2) → Matrix m m ℂ}
    (hH : HasStandardMarginals2 A B H) (ρ : Matrix m m ℂ) :
    qjpd (fun s : EuclideanSpace ℝ (Fin 1) ↦ H (phaseVec2 (s.ofLp 0) 0)) ρ =
      ∑ μ ∈ hA.eigenvalueFinset,
        (hA.eigenvalueProj μ * ρ).trace •
          TemperedDistribution.delta (WithLp.toLp 2 fun _ : Fin 1 ↦ μ) := by
  rw [show (fun s : EuclideanSpace ℝ (Fin 1) ↦ H (phaseVec2 (s.ofLp 0) 0)) =
      fun s ↦ unitaryExp A (s.ofLp 0) from funext fun s ↦ hH.left (s.ofLp 0)]
  exact qjpd_unitaryExp_eq_sum_delta hA ρ

/-- Right marginal consistency (Equation 22): restricting an admissible hashed operator satisfying
`HasStandardMarginals2 A B H` to `(0, t)` yields the discrete Born-rule delta sum of `B`. -/
theorem qjpd_marginal_right_eq_sum_delta {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hB : B.IsHermitian) {H : EuclideanSpace ℝ (Fin 2) → Matrix m m ℂ}
    (hH : HasStandardMarginals2 A B H) (ρ : Matrix m m ℂ) :
    qjpd (fun t : EuclideanSpace ℝ (Fin 1) ↦ H (phaseVec2 0 (t.ofLp 0))) ρ =
      ∑ ν ∈ hB.eigenvalueFinset,
        (hB.eigenvalueProj ν * ρ).trace •
          TemperedDistribution.delta (WithLp.toLp 2 fun _ : Fin 1 ↦ ν) := by
  rw [show (fun t : EuclideanSpace ℝ (Fin 1) ↦ H (phaseVec2 0 (t.ofLp 0))) =
      fun t ↦ unitaryExp B (t.ofLp 0) from funext fun t ↦ hH.right (t.ofLp 0)]
  exact qjpd_unitaryExp_eq_sum_delta hB ρ

/-- Left fiber-sum marginal consistency for discrete plane-wave decompositions: if
`H p = ∑ α ∈ S, exp (-i⟪p, α⟫) • M α` satisfies `HasStandardMarginals2 A B H`, then summing the
delta weights `(M α * ρ).trace` over the fiber `α.ofLp 0 = μ` yields `Tr[E_A(μ) ρ]`. -/
theorem sum_filter_planeWave_marginal_left_eq_bornProb {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hA : A.IsHermitian) {H : EuclideanSpace ℝ (Fin 2) → Matrix m m ℂ}
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (M : EuclideanSpace ℝ (Fin 2) → Matrix m m ℂ)
    (hplane : ∀ p, H p = ∑ α ∈ S, Complex.exp (-Complex.I * (⟪p, α⟫_ℝ : ℂ)) • M α)
    (hH : HasStandardMarginals2 A B H) (ρ : Matrix m m ℂ) (μ : ℝ) :
    ∑ α ∈ S with α.ofLp 0 = μ, (M α * ρ).trace = (hA.eigenvalueProj μ * ρ).trace := by
  classical
  let S₀ : Finset (EuclideanSpace ℝ (Fin 1)) := S.image fun α ↦ embed1 (α.ofLp 0)
  let M₀ : EuclideanSpace ℝ (Fin 1) → Matrix m m ℂ := fun x ↦
    ∑ α ∈ S with α.ofLp 0 = x.ofLp 0, M α
  have hL : ∀ s : EuclideanSpace ℝ (Fin 1), H (phaseVec2 (s.ofLp 0) 0) =
      ∑ x ∈ S₀, Complex.exp (-Complex.I * (⟪s, x⟫_ℝ : ℂ)) • M₀ x := fun s ↦ by
    rw [hplane (phaseVec2 (s.ofLp 0) 0), ← Finset.sum_fiberwise_of_maps_to
      (fun α hα ↦ Finset.mem_image_of_mem (fun α : EuclideanSpace ℝ (Fin 2) ↦
        embed1 (α.ofLp 0)) hα)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hfib : (S.filter fun α ↦ embed1 (α.ofLp 0) = x) =
        S.filter fun α ↦ α.ofLp 0 = x.ofLp 0 := by
      ext α; simp only [Finset.mem_filter]
      exact and_congr_right fun _ ↦
        ⟨fun h ↦ by rw [← embed1_ofLp_zero (α.ofLp 0), h], fun h ↦ by rw [← embed1_eta x, h]⟩
    rw [hfib]; simp only [M₀, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [show ⟪phaseVec2 (s.ofLp 0) 0, α⟫_ℝ = ⟪s, x⟫_ℝ by
      rw [← phaseVec2_eta α, inner_phaseVec2, zero_mul, add_zero, (Finset.mem_filter.mp hα).2,
        ← inner_embed1, embed1_eta]]
  have hdist : (∑ x ∈ S₀, (M₀ x * ρ).trace • TemperedDistribution.delta x) =
      ∑ ν ∈ hA.eigenvalueFinset,
        (hA.eigenvalueProj ν * ρ).trace • TemperedDistribution.delta (embed1 ν) := by
    rw [← qjpd_eq_sum_delta_of_planeWave_sum S₀ M₀ hL ρ]
    exact qjpd_marginal_left_eq_sum_delta hA hH ρ
  let T : Finset (EuclideanSpace ℝ (Fin 1)) := S₀ ∪ hA.eigenvalueFinset.image embed1 ∪ {embed1 μ}
  have hT_L : (∑ x ∈ S₀, (M₀ x * ρ).trace • TemperedDistribution.delta x) =
      ∑ x ∈ T, (M₀ x * ρ).trace • TemperedDistribution.delta x :=
    Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left) fun x _ hxS₀ ↦ by
      have hfilt : S.filter (fun α ↦ α.ofLp 0 = x.ofLp 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun α hα heq ↦
          hxS₀ (Finset.mem_image.mpr ⟨α, hα, by rw [heq, embed1_eta]⟩)
      simp [M₀, hfilt]
  have hT_R : (∑ ν ∈ hA.eigenvalueFinset,
        (hA.eigenvalueProj ν * ρ).trace • TemperedDistribution.delta (embed1 ν)) =
      ∑ x ∈ T, (hA.eigenvalueProj (x.ofLp 0) * ρ).trace • TemperedDistribution.delta x := by
    rw [show (∑ ν ∈ hA.eigenvalueFinset, (hA.eigenvalueProj ν * ρ).trace •
        TemperedDistribution.delta (embed1 ν)) = ∑ x ∈ hA.eigenvalueFinset.image embed1,
          (hA.eigenvalueProj (x.ofLp 0) * ρ).trace • TemperedDistribution.delta x by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ embed1_inj h)]
        exact Finset.sum_congr rfl fun ν _ ↦ by simp [embed1_ofLp_zero]]
    refine Finset.sum_subset (Finset.subset_union_right.trans Finset.subset_union_left) ?_
    intro x _ hxImg
    simp [hA.eigenvalueProj_eq_zero_of_notMem fun hmem ↦
      hxImg (Finset.mem_image.mpr ⟨x.ofLp 0, hmem, embed1_eta x⟩)]
  rw [hT_L, hT_R] at hdist
  have hcoeff := (TemperedDistribution.sum_smul_delta_eq_iff T
    (fun x ↦ (M₀ x * ρ).trace) (fun x ↦ (hA.eigenvalueProj (x.ofLp 0) * ρ).trace)).mp hdist
    (embed1 μ) (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  dsimp only [M₀] at hcoeff; rw [embed1_ofLp_zero] at hcoeff
  simpa only [Finset.sum_mul, Matrix.trace_sum] using hcoeff

/-- Right fiber-sum marginal consistency for discrete plane-wave decompositions: if
`H p = ∑ α ∈ S, exp (-i⟪p, α⟫) • M α` satisfies `HasStandardMarginals2 A B H`, then summing the
delta weights `(M α * ρ).trace` over the fiber `α.ofLp 1 = ν` yields `Tr[E_B(ν) ρ]`. -/
theorem sum_filter_planeWave_marginal_right_eq_bornProb {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hB : B.IsHermitian) {H : EuclideanSpace ℝ (Fin 2) → Matrix m m ℂ}
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (M : EuclideanSpace ℝ (Fin 2) → Matrix m m ℂ)
    (hplane : ∀ p, H p = ∑ α ∈ S, Complex.exp (-Complex.I * (⟪p, α⟫_ℝ : ℂ)) • M α)
    (hH : HasStandardMarginals2 A B H) (ρ : Matrix m m ℂ) (ν : ℝ) :
    ∑ α ∈ S with α.ofLp 1 = ν, (M α * ρ).trace = (hB.eigenvalueProj ν * ρ).trace := by
  classical
  let swap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ phaseVec2 (p.ofLp 1) (p.ofLp 0)
  have hswap_inj : Function.Injective swap := fun p q h ↦ by
    have hp := phaseVec2_inj.mp h; rw [← phaseVec2_eta p, ← phaseVec2_eta q, hp.1, hp.2]
  have hswap_inv : ∀ α, swap (swap α) = α := fun α ↦ by
    simp [swap, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, phaseVec2_eta]
  let H' : EuclideanSpace ℝ (Fin 2) → Matrix m m ℂ := fun p ↦ H (swap p)
  let S' := S.image swap; let M' : EuclideanSpace ℝ (Fin 2) → Matrix m m ℂ := fun β ↦ M (swap β)
  have hplane' : ∀ p, H' p = ∑ β ∈ S', Complex.exp (-Complex.I * (⟪p, β⟫_ℝ : ℂ)) • M' β := by
    intro p; rw [Finset.sum_image (fun _ _ _ _ h ↦ hswap_inj h)]
    dsimp only [H']; rw [hplane (swap p)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hinner : ⟪swap p, α⟫_ℝ = ⟪p, swap α⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp [swap, Fin.sum_univ_two, dotProduct]; ring
    rw [hinner]; simp [M', hswap_inv]
  have hH' : HasStandardMarginals2 B A H' := by
    rw [hasStandardMarginals2_iff]; refine ⟨fun s ↦ ?_, fun t ↦ ?_⟩ <;>
      dsimp only [H', swap] <;> rw [phaseVec2_ofLp_one, phaseVec2_ofLp_zero]
    exacts [hH.right s, hH.left t]
  have hres := sum_filter_planeWave_marginal_left_eq_bornProb hB S' M' hplane' hH' ρ ν
  have hfilt : (S'.filter fun β ↦ β.ofLp 0 = ν) = (S.filter fun α ↦ α.ofLp 1 = ν).image swap := by
    ext β; simp only [S', Finset.mem_filter, Finset.mem_image]
    exact ⟨by rintro ⟨⟨α, hα, rfl⟩, h0⟩; exact ⟨α, ⟨hα, by simpa [swap] using h0⟩, rfl⟩,
      by rintro ⟨α, ⟨hα, h1⟩, rfl⟩; exact ⟨⟨α, hα, rfl⟩, by simpa [swap] using h1⟩⟩
  rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ hswap_inj h)] at hres
  exact (Finset.sum_congr rfl fun α _ ↦ by simp [M', hswap_inv]).trans hres

/-! ### 2. Lie-Trotter Hashed-Operator Limit and Wigner Non-Delta Property -/

section LieTrotter

open scoped Matrix.Norms.Operator

private lemma matrix_norm_pow_le {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (Z : Matrix m m ℂ) : ∀ k : ℕ, ‖Z ^ k‖ ≤ ‖Z‖ ^ k
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (matrix_norm_pow_le Z k) (norm_nonneg Z))

private lemma matrix_norm_exp_le {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (Z : Matrix m m ℂ) : ‖NormedSpace.exp Z‖ ≤ Real.exp ‖Z‖ := by
  rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  have hsumZ := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) Z
  refine (norm_tsum_le_tsum_norm hsumZ).trans
    (hsumZ.tsum_le_tsum (fun k ↦ ?_) (NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖Z‖))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (matrix_norm_pow_le Z k) (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma matrix_norm_exp_sub_one_sub_le {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (Z : Matrix m m ℂ) : ‖NormedSpace.exp Z - 1 - Z‖ ≤ ‖Z‖ ^ 2 * Real.exp ‖Z‖ := by
  let f : ℕ → Matrix m m ℂ := fun k ↦ (k.factorial⁻¹ : ℝ) • Z ^ k
  have hf : Summable f := NormedSpace.expSeries_summable' (𝕂 := ℝ) Z
  have hsub : NormedSpace.exp Z - 1 - Z = ∑' k : ℕ, f (k + 2) := by
    have hf1 : Summable (fun b ↦ f (b + 1)) := hf.comp_injective Nat.succ_injective
    have h01 : NormedSpace.exp Z = 1 + Z + ∑' k : ℕ, f (k + 2) := by
      rw [NormedSpace.exp_eq_tsum ℝ]; change ∑' k : ℕ, f k = _
      rw [hf.tsum_eq_zero_add, hf1.tsum_eq_zero_add]; simp [f, add_assoc]
    rw [h01]; abel
  have hnorm_f : Summable fun k : ℕ ↦ ‖f (k + 2)‖ :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) Z).comp_injective (add_left_injective 2)
  have hsumR : Summable fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) * ‖Z‖ ^ k := by
    simpa [smul_eq_mul] using NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖Z‖
  have hreal : ‖Z‖ ^ 2 * Real.exp ‖Z‖ = ∑' k : ℕ, ‖Z‖ ^ 2 * ((k.factorial⁻¹ : ℝ) * ‖Z‖ ^ k) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ, ← tsum_mul_left]; simp [smul_eq_mul]
  have hle : ∀ k : ℕ, ‖f (k + 2)‖ ≤ ‖Z‖ ^ 2 * ((k.factorial⁻¹ : ℝ) * ‖Z‖ ^ k) := fun k ↦ by
    have hnn : (0 : ℝ) ≤ ((k + 2).factorial : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    simp only [f, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn]
    have hfact : ((k + 2).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
      inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))
        (by exact_mod_cast Nat.factorial_le (Nat.le_add_right k 2))
    have hpow : ‖Z ^ (k + 2)‖ ≤ ‖Z‖ ^ 2 * ‖Z‖ ^ k :=
      (matrix_norm_pow_le Z (k + 2)).trans (by rw [pow_add, mul_comm])
    exact (mul_le_mul hfact hpow (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [hsub, hreal]
  exact (norm_tsum_le_tsum_norm hnorm_f).trans (hnorm_f.tsum_le_tsum hle (hsumR.mul_left _))

private lemma sub_pow_eq_sum_range {R : Type*} [Ring R] (U V : R) :
    ∀ N : ℕ, U ^ N - V ^ N = ∑ k ∈ Finset.range N, U ^ k * (U - V) * V ^ (N - 1 - k)
  | 0 => by simp
  | N + 1 => by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hdecomp : U ^ (N + 1) - V ^ (N + 1) = (U ^ N - V ^ N) * V + U ^ N * (U - V) := by
        rw [pow_succ, pow_succ]; noncomm_ring
      rw [hdecomp, sub_pow_eq_sum_range U V N, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < N := Finset.mem_range.mp hk
      rw [mul_assoc, ← pow_succ, show N - 1 - k + 1 = N - k by omega]

private lemma matrix_lieTrotter_entry_bound {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (A B : Matrix m m ℂ) (s t : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → ∀ i j : m,
      ‖((unitaryExp A (s / (N : ℝ)) * unitaryExp B (t / (N : ℝ))) ^ N) i j -
          wignerHashedOp2 A B (phaseVec2 s t) i j‖ ≤ K / (N : ℝ) := by
  let X : Matrix m m ℂ := (-Complex.I * (s : ℂ)) • A
  let Y : Matrix m m ℂ := (-Complex.I * (t : ℂ)) • B
  let M : ℝ := ‖X‖ + ‖Y‖
  let C : ℝ := ‖X‖ * ‖Y‖ + (‖X‖ ^ 2 + (1 + ‖X‖) * ‖Y‖ ^ 2 + ‖X + Y‖ ^ 2) * Real.exp M
  have hM : 0 ≤ M := add_nonneg (norm_nonneg X) (norm_nonneg Y)
  refine ⟨C * Real.exp M, by positivity, fun N hN1 i j ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1; have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let r : ℝ := (N : ℝ)⁻¹
  have hr0 : 0 ≤ r := inv_nonneg.mpr hN_pos.le
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN1)
  have hXY_sum : wignerHashedOp2 A B (phaseVec2 s t) = NormedSpace.exp (X + Y) := by
    rw [wignerHashedOp2_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one]
    congr 1; ext a b; simp [X, Y]; ring
  have hUX : unitaryExp A (s / (N : ℝ)) = NormedSpace.exp (r • X) := by
    rw [unitaryExp_def]; congr 1; ext a b; simp [X, r, Complex.real_smul]; ring
  have hUY : unitaryExp B (t / (N : ℝ)) = NormedSpace.exp (r • Y) := by
    rw [unitaryExp_def]; congr 1; ext a b; simp [Y, r, Complex.real_smul]; ring
  let E_X := NormedSpace.exp (r • X); let E_Y := NormedSpace.exp (r • Y)
  let U := E_X * E_Y; let V := NormedSpace.exp (r • (X + Y))
  have hV_pow : V ^ N = wignerHashedOp2 A B (phaseVec2 s t) := by
    rw [hXY_sum, ← Matrix.exp_nsmul]; congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ N (r • (X + Y)), smul_smul, mul_inv_cancel₀ hN_ne, one_smul]
  have hEX_norm : ‖E_X‖ ≤ Real.exp (r * ‖X‖) :=
    (matrix_norm_exp_le _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hr0])
  have hEY_norm : ‖E_Y‖ ≤ Real.exp (r * ‖Y‖) :=
    (matrix_norm_exp_le _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hr0])
  have hU_norm : ‖U‖ ≤ Real.exp (r * M) := (norm_mul_le E_X E_Y).trans <|
    (mul_le_mul hEX_norm hEY_norm (norm_nonneg _) (Real.exp_pos _).le).trans_eq <| by
      rw [← Real.exp_add]; congr 1; dsimp [M]; ring
  have hV_norm : ‖V‖ ≤ Real.exp (r * M) := (matrix_norm_exp_le _).trans <|
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (norm_add_le X Y) hr0)).trans_eq'
      (by rw [norm_smul, Real.norm_of_nonneg hr0])
  have hR_bound : ∀ Z : Matrix m m ℂ, ‖Z‖ ≤ M →
      ‖NormedSpace.exp (r • Z) - 1 - r • Z‖ ≤ r ^ 2 * (‖Z‖ ^ 2 * Real.exp M) := fun Z hZM ↦ by
    have h1 := matrix_norm_exp_sub_one_sub_le (r • Z)
    rw [norm_smul, Real.norm_of_nonneg hr0, mul_pow] at h1
    have hexp : Real.exp (r * ‖Z‖) ≤ Real.exp M :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hr1 (norm_nonneg Z)).trans (by simpa))
    exact h1.trans ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by ring))
  let R_X := E_X - 1 - r • X; let R_Y := E_Y - 1 - r • Y; let R_V := V - 1 - r • (X + Y)
  have hUV_eq : U - V = (r ^ 2) • (X * Y) + R_X * E_Y + (1 + r • X) * R_Y - R_V := by
    have hEX : E_X = 1 + r • X + R_X := by dsimp [R_X]; abel
    have hEY : E_Y = 1 + r • Y + R_Y := by dsimp [R_Y]; abel
    have hV : V = 1 + r • (X + Y) + R_V := by dsimp [R_V]; abel
    dsimp only [U]; rw [hEX, hV, add_mul, hEY]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_smul_comm, ← sq]; abel
  have h1rX : ‖1 + r • X‖ ≤ 1 + ‖X‖ := (norm_add_le _ _).trans <| by
    rw [norm_one, norm_smul, Real.norm_of_nonneg hr0]; nlinarith [norm_nonneg X]
  have hUV_norm : ‖U - V‖ ≤ C * r ^ 2 := by
    have ht1 : ‖(r ^ 2) • (X * Y)‖ ≤ r ^ 2 * (‖X‖ * ‖Y‖) := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg r)]
      exact mul_le_mul_of_nonneg_left (norm_mul_le X Y) (sq_nonneg r)
    have hEY_expM : ‖R_X * E_Y‖ ≤ r ^ 2 * (‖X‖ ^ 2 * Real.exp M) := by
      have h1 := matrix_norm_exp_sub_one_sub_le (r • X)
      rw [norm_smul, Real.norm_of_nonneg hr0, mul_pow] at h1
      have hexp : Real.exp (r * ‖X‖) * Real.exp (r * ‖Y‖) ≤ Real.exp M := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by dsimp [M]; nlinarith [norm_nonneg X, norm_nonneg Y])
      exact (norm_mul_le _ _).trans <|
        (mul_le_mul h1 hEY_norm (norm_nonneg _) (by positivity)).trans <| by
          rw [mul_assoc (r ^ 2 * ‖X‖ ^ 2)]
          exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by ring)
    have ht3 : ‖(1 + r • X) * R_Y‖ ≤ r ^ 2 * ((1 + ‖X‖) * ‖Y‖ ^ 2 * Real.exp M) :=
      (norm_mul_le _ _).trans <| (mul_le_mul h1rX
        (hR_bound Y (le_add_of_nonneg_left (norm_nonneg X)))
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    rw [hUV_eq]; dsimp only [C]
    linarith [norm_sub_le ((r ^ 2) • (X * Y) + R_X * E_Y + (1 + r • X) * R_Y) R_V,
      norm_add_le ((r ^ 2) • (X * Y) + R_X * E_Y) ((1 + r • X) * R_Y),
      norm_add_le ((r ^ 2) • (X * Y)) (R_X * E_Y), hR_bound (X + Y) (norm_add_le X Y)]
  have hpow_le : ∀ k ∈ Finset.range N, ‖U ^ k * (U - V) * V ^ (N - 1 - k)‖ ≤
      C * r ^ 2 * Real.exp M := fun k hk ↦ by
    have hklt : k < N := Finset.mem_range.mp hk
    have ht1 := (matrix_norm_pow_le U k).trans (pow_le_pow_left₀ (norm_nonneg U) hU_norm k)
    have ht2 := (matrix_norm_pow_le V (N - 1 - k)).trans
      (pow_le_pow_left₀ (norm_nonneg V) hV_norm (N - 1 - k))
    have hexp_N : Real.exp (r * M) ^ (N - 1) ≤ Real.exp M :=
      (pow_le_pow_right₀ (Real.one_le_exp (mul_nonneg hr0 hM)) (Nat.sub_le N 1)).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; dsimp [r]; field_simp [hN_ne])
    refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _))).trans <| (mul_le_mul (mul_le_mul ht1 hUV_norm (norm_nonneg _)
        (by positivity)) ht2 (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_comm (Real.exp (r * M) ^ k), mul_assoc, ← pow_add,
      show k + (N - 1 - k) = N - 1 by omega]
    exact mul_le_mul_of_nonneg_left hexp_N (by positivity)
  have hnorm_N : ‖U ^ N - V ^ N‖ ≤ (C * Real.exp M) / (N : ℝ) := by
    rw [sub_pow_eq_sum_range]
    exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum hpow_le).trans_eq <| by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, r]; field_simp [hN_ne]
  rw [show ((unitaryExp A (s / (N : ℝ)) * unitaryExp B (t / (N : ℝ))) ^ N) i j -
      wignerHashedOp2 A B (phaseVec2 s t) i j = (U ^ N - V ^ N) i j by
    rw [← Matrix.sub_apply, hUX, hUY, hV_pow]]
  exact (Matrix.norm_apply_le_linfty_opNorm (U ^ N - V ^ N) i j).trans hnorm_N

end LieTrotter

/-- Equation (12) and line 838 (Lie-Trotter product formula for hashed operators):
`(e^{-i (s/N) A} e^{-i (t/N) B})^N → e^{-i (s A + t B)}` as `N → ∞`. -/
theorem tendsto_kirkwoodDiracPow_wignerHashedOp2 {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) (s t : ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦ (unitaryExp A (s / (N : ℝ)) * unitaryExp B (t / (N : ℝ))) ^ N)
      Filter.atTop (𝓝 (wignerHashedOp2 A B (phaseVec2 s t))) := by
  cases isEmpty_or_nonempty m
  · simp_rw [show ∀ N : ℕ, (unitaryExp A (s / (N : ℝ)) * unitaryExp B (t / (N : ℝ))) ^ N =
      wignerHashedOp2 A B (phaseVec2 s t) from fun _ ↦ Subsingleton.elim _ _]
    exact tendsto_const_nhds
  obtain ⟨K, hK_nonneg, hentry_bound⟩ := matrix_lieTrotter_entry_bound A B s t
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun N : ℕ ↦ K / (N : ℝ)) Filter.atTop (𝓝 0))) ε hε
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hdistN := hN₀ N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hK_nonneg (Nat.cast_nonneg _))] at hdistN
  rw [dist_eq_norm]
  exact (hentry_bound N (le_trans (le_max_right _ _) hN) i j).trans_lt hdistN

/-- Spin-1/2 corollary of the Lie-Trotter hashed-operator limit:
`(e^{-i (s/N) J₁} e^{-i (t/N) J₂})^N → wignerHashedOp2 (spinHalf 0) (spinHalf 1) (phaseVec2 s t)`
as `N → ∞`. -/
theorem tendsto_kirkwoodDiracPow_wignerHashedOp2_spinHalf_xy (s t : ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (unitaryExp (spinHalf 0) (s / (N : ℝ)) * unitaryExp (spinHalf 1) (t / (N : ℝ))) ^ N)
      Filter.atTop (𝓝 (wignerHashedOp2 (spinHalf 0) (spinHalf 1) (phaseVec2 s t))) :=
  tendsto_kirkwoodDiracPow_wignerHashedOp2 (spinHalf 0) (spinHalf 1) s t

private lemma continuous_sum_planeWave {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n) → ℂ) :
    Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ∑ α ∈ S, c α * TemperedDistribution.planeWave α ξ := by
  induction S using Finset.cons_induction with
  | empty => simp [continuous_const]
  | cons a S _ ih =>
      simp_rw [Finset.sum_cons]
      exact (continuous_const.mul (TemperedDistribution.continuous_planeWave a)).add ih

/-- Subsection 3.2 (Equation 48 / line 579): the spin-1/2 Wigner distribution `W_{z+}` cannot be
expressed as any linear combination of Dirac deltas supported on `spinHalfPossibleValues`. -/
theorem wignerDist2_spinHalf_xy_rhoZPlus_not_eq_sum_delta :
    ∀ c : EuclideanSpace ℝ (Fin 2) → ℂ,
      wignerDist2 (spinHalf 0) (spinHalf 1) rhoZPlus ≠
        ∑ α ∈ spinHalfPossibleValues, c α • TemperedDistribution.delta α := by
  intro c heq
  have hadm :=
    isAdmissibleHashedOp_wignerHashedOp2 (isHermitian_spinHalf 0) (isHermitian_spinHalf 1)
  let g : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun ξ ↦ ∑ α ∈ spinHalfPossibleValues, c α * TemperedDistribution.planeWave α ξ
  have hcont_g : Continuous g := continuous_sum_planeWave spinHalfPossibleValues c
  have hg_mem : MemLp g ⊤ (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    refine memLp_top_of_bound hcont_g.aestronglyMeasurable
      (∑ α ∈ spinHalfPossibleValues, ‖c α‖) (Filter.Eventually.of_forall fun ξ ↦ ?_)
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun α _ ↦ by
      rw [norm_mul, TemperedDistribution.norm_planeWave, mul_one])
  have hrhs :
      (∑ α ∈ spinHalfPossibleValues, c α • TemperedDistribution.delta α) =
        𝓕⁻ (((hg_mem.toLp g : Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
          𝓢'(EuclideanSpace ℝ (Fin 2), ℂ))) := by
    let T := MeasureTheory.Lp.toTemperedDistributionCLM ℂ
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤
    let pw : EuclideanSpace ℝ (Fin 2) → Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
      fun α ↦ (TemperedDistribution.memLp_top_planeWave α).toLp (TemperedDistribution.planeWave α)
    have hsum_pw : hg_mem.toLp g = ∑ α ∈ spinHalfPossibleValues, c α • pw α := by
      rw [Lp.ext_iff]
      exact hg_mem.coeFn_toLp.trans (coeFn_sum_smul_toLp spinHalfPossibleValues c
        (fun α ↦ TemperedDistribution.planeWave α)
        (fun α ↦ TemperedDistribution.memLp_top_planeWave α)).symm
    change _ = 𝓕⁻ (T (hg_mem.toLp g))
    rw [hsum_pw, map_sum,
      Finset.sum_congr rfl (fun α _ ↦ map_smul T (c α) (pw α)), fourierInv_sum_dist]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [fourierInv_smul_dist, MeasureTheory.Lp.toTemperedDistributionCLM_apply,
        ← TemperedDistribution.fourierInv_toLp_top_planeWave α]
  rw [wignerDist2_def, hrhs] at heq
  have hpt := rescaled_trace_eq_of_qjpd_eq_fourierInv_toLp hadm rhoZPlus hcont_g hg_mem heq
  have hf_val : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      (wignerHashedOp2 (spinHalf 0) (spinHalf 1) ((2 * Real.pi) • ξ) * rhoZPlus).trace =
        (Real.cos (Real.pi * Real.sqrt (ξ.ofLp 0 ^ 2 + ξ.ofLp 1 ^ 2)) : ℂ) := fun ξ ↦ by
    have htr : (wignerHashedOp2 (spinHalf 0) (spinHalf 1) ((2 * Real.pi) • ξ) * rhoZPlus).trace =
        wignerHashedOp2 (spinHalf 0) (spinHalf 1) ((2 * Real.pi) • ξ) 0 0 := by
      rw [rhoZPlus_eq, Matrix.trace]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hp : (2 * Real.pi) • ξ =
        phaseVec2 (2 * Real.pi * ξ.ofLp 0) (2 * Real.pi * ξ.ofLp 1) := by
      conv_lhs => rw [← phaseVec2_eta ξ, phaseVec2_smul]
    rw [htr, hp, (wignerHashedOp2_spinHalf_xy _ _).1]; congr 2
    rw [show (2 * Real.pi * ξ.ofLp 0 / 2) ^ 2 + (2 * Real.pi * ξ.ofLp 1 / 2) ^ 2 =
        Real.pi ^ 2 * (ξ.ofLp 0 ^ 2 + ξ.ofLp 1 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le]
  have hg_22 : g (phaseVec2 2 2) = ∑ α ∈ spinHalfPossibleValues, c α := by
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hα_mem : α ∈ possibleValueFinset (A := ![spinHalf 0, spinHalf 1])
        (fun k ↦ by fin_cases k <;> exact isHermitian_spinHalf _) := by
      rwa [possibleValueFinset_spinHalf_xy]
    rw [mem_possibleValueFinset_iff, isPossibleValue_iff] at hα_mem
    have hp0 : α.ofLp 0 = 1 / 2 ∨ α.ofLp 0 = -1 / 2 := by
      simpa [eigenvalueFinset_spinHalf] using hα_mem 0
    have hp1 : α.ofLp 1 = 1 / 2 ∨ α.ofLp 1 = -1 / 2 := by
      simpa [eigenvalueFinset_spinHalf] using hα_mem 1
    have hinner : ⟪phaseVec2 2 2, α⟫_ℝ = 2 * α.ofLp 0 + 2 * α.ofLp 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Fin.sum_univ_two, dotProduct]; ring
    obtain ⟨k, hk⟩ : ∃ k : ℤ, 2 * α.ofLp 0 + 2 * α.ofLp 1 = 2 * (k : ℝ) := by
      rcases hp0 with h0' | h0' <;> rcases hp1 with h1' | h1'
      · exact ⟨1, by norm_num [h0', h1']⟩
      · exact ⟨0, by norm_num [h0', h1']⟩
      · exact ⟨0, by norm_num [h0', h1']⟩
      · exact ⟨-1, by norm_num [h0', h1']⟩
    rw [TemperedDistribution.planeWave_apply, hinner, hk,
      show (-2 * (Real.pi : ℂ) * Complex.I * ((2 * (k : ℝ) : ℝ) : ℂ)) =
        (-2 * k : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hf0 := hpt 0; rw [hf_val] at hf0
  have hf22 := hpt (phaseVec2 2 2); rw [hf_val] at hf22
  have hcos_eq : Real.cos (2 * Real.sqrt 2 * Real.pi) = 1 := by
    have hsq : Real.pi * Real.sqrt ((phaseVec2 2 2).ofLp 0 ^ 2 + (phaseVec2 2 2).ofLp 1 ^ 2) =
        2 * Real.sqrt 2 * Real.pi := by
      simp only [phaseVec2_ofLp_zero, phaseVec2_ofLp_one]
      rw [show (2 : ℝ) ^ 2 + 2 ^ 2 = 2 ^ 2 * 2 by ring, Real.sqrt_mul (sq_nonneg 2),
        Real.sqrt_sq (by norm_num)]; ring
    rw [hsq] at hf22
    have hcosC : (Real.cos (2 * Real.sqrt 2 * Real.pi) : ℂ) = 1 := by
      rw [hf22, hg_22, ← show g 0 = ∑ α ∈ spinHalfPossibleValues, c α by
        simp [g, TemperedDistribution.planeWave_apply], ← hf0]; simp
    exact Complex.ofReal_inj.mp hcosC
  let y : ℝ := 2 * Real.sqrt 2 * Real.pi - 2 * Real.pi
  have hsqrt2_gt : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hcos_lt : Real.cos y < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos])
  rw [Real.cos_zero, show Real.cos y = Real.cos (2 * Real.sqrt 2 * Real.pi) by
    rw [← show y + 2 * Real.pi = 2 * Real.sqrt 2 * Real.pi by dsimp [y]; ring,
      Real.cos_add_two_pi], hcos_eq] at hcos_lt
  exact lt_irrefl 1 hcos_lt

/-! ### 3. Proposition 5.1: Discrete Possible-Value Support of Kirkwood-Dirac Distributions -/

/-- Joint spectral weight matrix `∏_{k=1}^n E_{A_k}(α_k)` at phase-space vector `α ∈ ℝⁿ`. -/
def kirkwoodDiracWeight {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : Fin n → Matrix m m ℂ} (hA : ∀ k, (A k).IsHermitian)
    (α : EuclideanSpace ℝ (Fin n)) : Matrix m m ℂ :=
  (List.ofFn fun k : Fin n ↦ (hA k).eigenvalueProj (α.ofLp k)).prod

/-- Definitional formula for `kirkwoodDiracWeight`. -/
theorem kirkwoodDiracWeight_def {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : Fin n → Matrix m m ℂ} (hA : ∀ k, (A k).IsHermitian)
    (α : EuclideanSpace ℝ (Fin n)) :
    kirkwoodDiracWeight hA α =
      (List.ofFn fun k : Fin n ↦ (hA k).eigenvalueProj (α.ofLp k)).prod := by rfl

private lemma list_ofFn_smul_prod {m : Type*} [Fintype m] [DecidableEq m] :
    ∀ (n : ℕ) (c : Fin n → ℂ) (P : Fin n → Matrix m m ℂ),
      (List.ofFn fun k : Fin n ↦ c k • P k).prod =
        (∏ k : Fin n, c k) • (List.ofFn fun k : Fin n ↦ P k).prod
  | 0, _, _ => by simp
  | n + 1, c, P => by
      simp only [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
      rw [list_ofFn_smul_prod n (fun k ↦ c k.succ) (fun k ↦ P k.succ), smul_mul_smul_comm]

private lemma list_ofFn_sum_prod {m : Type*} [Fintype m] [DecidableEq m] :
    ∀ (n : ℕ) (S : Fin n → Finset ℝ) (f : Fin n → ℝ → Matrix m m ℂ),
      (List.ofFn fun k : Fin n ↦ ∑ μ ∈ S k, f k μ).prod =
        ∑ g ∈ Fintype.piFinset S, (List.ofFn fun k : Fin n ↦ f k (g k)).prod
  | 0, S, f => by
      have huniv : (Fintype.piFinset S : Finset (∀ _ : Fin 0, ℝ)) = {Fin.elim0} := by
        ext g; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ ↦ funext fun k ↦ Fin.elim0 k, fun _ k ↦ Fin.elim0 k⟩
      rw [huniv, Finset.sum_singleton]; simp
  | n + 1, S, f => by
      classical
      rw [List.ofFn_succ, List.prod_cons, list_ofFn_sum_prod n (fun k ↦ S k.succ)
        (fun k ↦ f k.succ), Finset.sum_mul]
      simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      refine Finset.sum_bijective (fun p : ℝ × (Fin n → ℝ) ↦ Fin.cons p.1 p.2)
        ⟨fun p q h ↦ Prod.ext (by simpa using congrFun h 0)
            (funext fun k ↦ by simpa using congrFun h k.succ),
         fun g ↦ ⟨⟨g 0, fun k ↦ g k.succ⟩, funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k⟩⟩
        (fun p ↦ by
          simp only [Finset.mem_product, Fintype.mem_piFinset]
          exact ⟨fun ⟨h0, htail⟩ k ↦ Fin.cases h0 htail k, fun h ↦ ⟨h 0, fun k ↦ h k.succ⟩⟩)
        (fun p _ ↦ by rw [List.ofFn_succ, List.prod_cons]; simp)

private lemma possibleValueFinset_eq_image {n : ℕ} {m : Type*} [Fintype m]
    {A : Fin n → Matrix m m ℂ} (hA : ∀ k, (A k).IsHermitian) :
    possibleValueFinset hA =
      (Fintype.piFinset fun k : Fin n ↦ (hA k).eigenvalueFinset).image (WithLp.toLp 2) := by
  classical
  ext α; rw [mem_possibleValueFinset_iff, isPossibleValue_iff, Finset.mem_image]
  exact ⟨fun hα ↦ ⟨α.ofLp, Fintype.mem_piFinset.mpr hα, WithLp.toLp_ofLp 2 α⟩,
    by rintro ⟨g, hg, rfl⟩ k; exact Fintype.mem_piFinset.mp hg k⟩

/-- Plane-wave spectral expansion of the `n`-observable Kirkwood-Dirac hashed operator
`kirkwoodDiracHashedOp A s` over `possibleValueFinset hA`. -/
theorem kirkwoodDiracHashedOp_eq_planeWave_sum {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : Fin n → Matrix m m ℂ} (hA : ∀ k, (A k).IsHermitian) (s : EuclideanSpace ℝ (Fin n)) :
    kirkwoodDiracHashedOp A s =
      ∑ α ∈ possibleValueFinset hA,
        Complex.exp (-Complex.I * (⟪s, α⟫_ℝ : ℂ)) • kirkwoodDiracWeight hA α := by
  rw [kirkwoodDiracHashedOp_def]
  have hterm :
      (List.ofFn fun k : Fin n ↦ unitaryExp (A k) (s.ofLp k)).prod =
        (List.ofFn fun k : Fin n ↦ ∑ μ ∈ (hA k).eigenvalueFinset,
          Complex.exp (-Complex.I * (s.ofLp k : ℂ) * (μ : ℂ)) •
            (hA k).eigenvalueProj μ).prod :=
    congrArg List.prod (congrArg List.ofFn
      (funext fun k ↦ unitaryExp_eq_sum_eigenvalueProj (hA k) (s.ofLp k)))
  rw [hterm, list_ofFn_sum_prod, possibleValueFinset_eq_image hA,
    Finset.sum_image (fun _ _ _ _ heq ↦ (WithLp.toLp_injective 2) heq)]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [list_ofFn_smul_prod, ← Complex.exp_sum, kirkwoodDiracWeight_def]
  have hinner : (∑ k : Fin n, -Complex.I * (s.ofLp k : ℂ) * (g k : ℂ)) =
      -Complex.I * (⟪s, WithLp.toLp 2 g⟫_ℝ : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hinner]

/-- Proposition 5.1 (spectral delta form): the `n`-observable Kirkwood-Dirac distribution of any
matrix `ρ` is a linear combination of Dirac deltas supported on `possibleValueFinset hA`. -/
theorem kirkwoodDiracDist_eq_sum_delta {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : Fin n → Matrix m m ℂ} (hA : ∀ k, (A k).IsHermitian) (ρ : Matrix m m ℂ) :
    kirkwoodDiracDist A ρ =
      ∑ α ∈ possibleValueFinset hA,
        (kirkwoodDiracWeight hA α * ρ).trace • TemperedDistribution.delta α := by
  rw [kirkwoodDiracDist_def]
  exact qjpd_eq_sum_delta_of_planeWave_sum (possibleValueFinset hA) (kirkwoodDiracWeight hA)
    (kirkwoodDiracHashedOp_eq_planeWave_sum hA) ρ

/-- Proposition 5.1 (support inclusion): the distributional support of `kirkwoodDiracDist A ρ` is
contained in `possibleValueFinset hA`. -/
theorem dsupport_kirkwoodDiracDist_subset {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : Fin n → Matrix m m ℂ} (hA : ∀ k, (A k).IsHermitian) (ρ : Matrix m m ℂ) :
    Distribution.dsupport (kirkwoodDiracDist A ρ) ⊆
      (possibleValueFinset hA : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [kirkwoodDiracDist_eq_sum_delta hA ρ]
  exact TemperedDistribution.dsupport_coe_sum_smul_delta_subset _ _

/-- Proposition 5.1 (vanishing on the complement): `kirkwoodDiracDist A ρ` vanishes on the
complement of `possibleValueFinset hA`. -/
theorem isVanishingOn_kirkwoodDiracDist {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : Fin n → Matrix m m ℂ} (hA : ∀ k, (A k).IsHermitian) (ρ : Matrix m m ℂ) :
    Distribution.IsVanishingOn (kirkwoodDiracDist A ρ)
      (possibleValueFinset hA : Set (EuclideanSpace ℝ (Fin n)))ᶜ := by
  intro φ hφ; rw [kirkwoodDiracDist_eq_sum_delta hA ρ, sum_dist_apply]
  exact Finset.sum_eq_zero fun α hα ↦ by
    simp [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hφ hmem hα)]

/-- Normalization identity for Proposition 5.1: summing the Kirkwood-Dirac delta coefficients over
`possibleValueFinset hA` yields `Tr[ρ]` (hence `1` for any density matrix `ρ`). -/
theorem sum_kirkwoodDiracCoeff_eq_trace {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : Fin n → Matrix m m ℂ} (hA : ∀ k, (A k).IsHermitian) (ρ : Matrix m m ℂ) :
    ∑ α ∈ possibleValueFinset hA, (kirkwoodDiracWeight hA α * ρ).trace = ρ.trace := by
  have h0 := kirkwoodDiracHashedOp_eq_planeWave_sum hA 0
  have hlhs : kirkwoodDiracHashedOp A 0 = 1 := by
    rw [kirkwoodDiracHashedOp_def]
    have hones :
        (List.ofFn fun k : Fin n ↦ unitaryExp (A k) ((0 : EuclideanSpace ℝ (Fin n)).ofLp k)) =
          List.replicate n 1 := List.ext_getElem (by simp) fun i _ _ ↦ by simp [unitaryExp_zero]
    rw [hones, List.prod_replicate, one_pow]
  have hsum1 : ∑ α ∈ possibleValueFinset hA, kirkwoodDiracWeight hA α = 1 := by
    have hrhs : (∑ α ∈ possibleValueFinset hA,
        Complex.exp (-Complex.I * (⟪(0 : EuclideanSpace ℝ (Fin n)), α⟫_ℝ : ℂ)) •
          kirkwoodDiracWeight hA α) = ∑ α ∈ possibleValueFinset hA, kirkwoodDiracWeight hA α :=
      Finset.sum_congr rfl fun α _ ↦ by simp
    rw [← hlhs, h0, hrhs]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hsum1, Matrix.one_mul]

/-- Printed-ansatz refutation (Equation (165), line 1561): the factorized product ansatz
`∏_{k=1}^n ∑_l c_{kl} δ(x_k - α_{kl})` written in the proof of Proposition 5.1 fails for the
spin-1/2 Kirkwood-Dirac distribution `K_{z+}` of `(J₁, J₂)`. -/
theorem kirkwoodDirac_product_ansatz_counterexample :
    ¬ ∃ c : Fin 2 → ℝ → ℂ,
      kirkwoodDiracDist2 (spinHalf 0) (spinHalf 1) rhoZPlus =
        ∑ α ∈ spinHalfPossibleValues,
          (c 0 (α.ofLp 0) * c 1 (α.ofLp 1)) • TemperedDistribution.delta α := by
  rintro ⟨c, hc⟩
  have hS : spinHalfPossibleValues =
      {phaseVec2 (1 / 2) (1 / 2), phaseVec2 (1 / 2) (-1 / 2),
        phaseVec2 (-1 / 2) (1 / 2), phaseVec2 (-1 / 2) (-1 / 2)} := by
    ext p
    rw [← possibleValueFinset_spinHalf_xy, mem_possibleValueFinset_iff, isPossibleValue_iff]
    have h0 := eigenvalueFinset_spinHalf 0; have h1 := eigenvalueFinset_spinHalf 1
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hp ↦ ?_, by rintro (rfl | rfl | rfl | rfl) k <;> fin_cases k <;> simp [h0, h1]⟩
    have hp0 : p.ofLp 0 = 1 / 2 ∨ p.ofLp 0 = -1 / 2 := by simpa [h0] using hp 0
    have hp1 : p.ofLp 1 = 1 / 2 ∨ p.ofLp 1 = -1 / 2 := by simpa [h1] using hp 1
    rw [← phaseVec2_eta p]
    rcases hp0 with h0' | h0' <;> rcases hp1 with h1' | h1' <;> simp [h0', h1']
  let kCoeff : EuclideanSpace ℝ (Fin 2) → ℂ := fun α ↦
    (1 + Complex.I * ((2 * α.ofLp 0 : ℝ) : ℂ) * ((2 * α.ofLp 1 : ℝ) : ℂ)) / 4
  have hK : kirkwoodDiracDist2 (spinHalf 0) (spinHalf 1) rhoZPlus =
      ∑ α ∈ spinHalfPossibleValues, kCoeff α • TemperedDistribution.delta α := by
    rw [kirkwoodDiracDist2_spinHalf_xy_rhoZPlus, hS,
      Finset.sum_insert (by norm_num [phaseVec2_inj]),
      Finset.sum_insert (by norm_num [phaseVec2_inj]),
      Finset.sum_insert (by norm_num [phaseVec2_inj]), Finset.sum_singleton]
    ext φ; simp only [kCoeff, add_apply, sub_apply, smul_apply, smul_eq_mul,
      phaseVec2_ofLp_zero, phaseVec2_ofLp_one]; push_cast; ring
  rw [hK] at hc
  have hcoeff := (TemperedDistribution.sum_smul_delta_eq_iff spinHalfPossibleValues
    kCoeff (fun α ↦ c 0 (α.ofLp 0) * c 1 (α.ofLp 1))).mp hc
  have hval (a b : ℝ) (ha : a = 1 / 2 ∨ a = -1 / 2) (hb : b = 1 / 2 ∨ b = -1 / 2) :
      c 0 a * c 1 b = (1 + Complex.I * ((2 * a : ℝ) : ℂ) * ((2 * b : ℝ) : ℂ)) / 4 := by
    have hmem : phaseVec2 a b ∈ spinHalfPossibleValues := by
      rw [hS]; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
    simpa [kCoeff] using (hcoeff (phaseVec2 a b) hmem).symm
  have hprod : (c 0 (1 / 2) * c 1 (1 / 2)) * (c 0 (-1 / 2) * c 1 (-1 / 2)) =
      (c 0 (1 / 2) * c 1 (-1 / 2)) * (c 0 (-1 / 2) * c 1 (1 / 2)) := by ring
  rw [hval _ _ (.inl rfl) (.inl rfl), hval _ _ (.inr rfl) (.inr rfl),
    hval _ _ (.inl rfl) (.inr rfl), hval _ _ (.inr rfl) (.inl rfl),
    show ((2 * (1 / 2 : ℝ) : ℝ) : ℂ) = 1 by norm_num,
    show ((2 * (-1 / 2 : ℝ) : ℝ) : ℂ) = -1 by norm_num] at hprod
  have him := congrArg Complex.im (show ((1 + Complex.I) / 4) * ((1 + Complex.I) / 4) =
      ((1 - Complex.I) / 4) * ((1 - Complex.I) / 4) by linear_combination hprod)
  simp only [Complex.mul_im, Complex.div_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im] at him
  norm_num at him

/-! ### 4. Proposition 5.2, Corollaries 5.1-5.2, and Reducible 3 x 3 Counterexample -/

/-- Real vector space of traceless Hermitian `m × m` complex matrices (`dim_ℝ = N² - 1`). -/
def tracelessHermitianSubmodule (m : Type*) [Fintype m] : Submodule ℝ (Matrix m m ℂ) where
  carrier := {X : Matrix m m ℂ | X.IsHermitian ∧ X.trace = 0}
  add_mem' := fun {X Y} hX hY ↦
    ⟨hX.1.add hY.1, by rw [Matrix.trace_add, hX.2, hY.2, add_zero]⟩
  zero_mem' := ⟨Matrix.isHermitian_zero, Matrix.trace_zero _ _⟩
  smul_mem' := fun r {X} hX ↦
    ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hX.1.eq, star_trivial],
     by rw [Matrix.trace_smul, hX.2, smul_zero]⟩

/-- Definitional carrier formula for `tracelessHermitianSubmodule`. -/
theorem tracelessHermitianSubmodule_def (m : Type*) [Fintype m] :
    (tracelessHermitianSubmodule m : Set (Matrix m m ℂ)) =
      {X : Matrix m m ℂ | X.IsHermitian ∧ X.trace = 0} := by rfl

/-- Membership characterization of `tracelessHermitianSubmodule`. -/
@[simp]
theorem mem_tracelessHermitianSubmodule_iff {m : Type*} [Fintype m] {X : Matrix m m ℂ} :
    X ∈ tracelessHermitianSubmodule m ↔ X.IsHermitian ∧ X.trace = 0 := by rfl

private lemma finrank_tracelessHermitian_fin (N : ℕ) (hN : 0 < N) :
    Module.finrank ℝ (tracelessHermitianSubmodule (Fin N)) = N ^ 2 - 1 := by
  let z : Fin N := ⟨0, hN⟩; let idxDiag := {i : Fin N // i ≠ z}
  let idxUpper := {p : Fin N × Fin N // p.1 < p.2}
  let e : tracelessHermitianSubmodule (Fin N) ≃ₗ[ℝ] (idxDiag → ℝ) × (idxUpper → ℝ × ℝ) :=
    { toFun := fun X ↦
        (fun i ↦ (X.1 i.1 i.1).re, fun p ↦ ((X.1 p.1.1 p.1.2).re, (X.1 p.1.1 p.1.2).im))
      invFun := fun y ↦
        ⟨Matrix.of fun i j ↦
            if hlt : i < j then ⟨(y.2 ⟨(i, j), hlt⟩).1, (y.2 ⟨(i, j), hlt⟩).2⟩
            else if hgt : j < i then star ⟨(y.2 ⟨(j, i), hgt⟩).1, (y.2 ⟨(j, i), hgt⟩).2⟩
            else if hi : i = z then (-(∑ k : idxDiag, y.1 k) : ℝ) else (y.1 ⟨i, hi⟩ : ℝ),
          by ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
             rcases lt_trichotomy i j with hij | rfl | hij
             · simp [hij, not_lt.mpr hij.le]
             · simp only [lt_irrefl, ↓reduceDIte]; split_ifs <;> simp
             · simp [hij, not_lt.mpr hij.le],
          by rw [Matrix.trace]
             simp only [Matrix.diag_apply, Matrix.of_apply, lt_irrefl, ↓reduceDIte]
             rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]; simp only [↓reduceDIte]
             have hsum : (∑ i ∈ Finset.univ.erase z, if hi : i = z then
                 ((-(∑ k : idxDiag, y.1 k) : ℝ) : ℂ) else (y.1 ⟨i, hi⟩ : ℂ)) =
                 ((∑ k : idxDiag, y.1 k : ℝ) : ℂ) := by
               rw [Complex.ofReal_sum]
               exact (Finset.sum_subtype (Finset.univ.erase z) (p := fun i ↦ i ≠ z)
                 (fun i ↦ by simp) _).trans (Finset.sum_congr rfl fun k _ ↦ by simp [k.2])
             rw [hsum, Complex.ofReal_neg, neg_add_cancel]⟩
      map_add' := fun _ _ ↦ Prod.ext rfl (funext fun _ ↦ Prod.ext rfl rfl)
      map_smul' := fun r X ↦ Prod.ext
        (funext fun i ↦ by change (r • X.1 i.1 i.1).re = _; simp [Complex.real_smul])
        (funext fun p ↦ Prod.ext
          (by change (r • X.1 p.1.1 p.1.2).re = _; simp [Complex.real_smul])
          (by change (r • X.1 p.1.1 p.1.2).im = _; simp [Complex.real_smul]))
      left_inv := fun X ↦ by
        rcases X with ⟨X, hXH, hXtr⟩; ext i j; simp only [Matrix.of_apply]
        rcases lt_trichotomy i j with hij | rfl | hij
        · simp [hij]
        · have him : ∀ k : Fin N, (X k k).im = 0 := fun k ↦ Complex.conj_eq_iff_im.mp <| by
            simpa [Matrix.conjTranspose_apply, Complex.star_def] using
              congrFun (congrFun hXH.eq k) k
          have h0_eq : (X z z).re = -∑ k : idxDiag, (X k.1 k.1).re := by
            have htr := congrArg Complex.re hXtr; rw [Matrix.trace] at htr
            simp only [Matrix.diag_apply, Complex.re_sum, Complex.zero_re] at htr
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), Finset.sum_subtype
              (Finset.univ.erase z) (p := fun k ↦ k ≠ z) (fun k ↦ by simp)
              (fun k ↦ (X k k).re)] at htr
            linarith
          simp only [lt_irrefl, ↓reduceDIte]; split_ifs with hiz
          · subst hiz; apply Complex.ext <;> simp [h0_eq, him z]
          · apply Complex.ext <;> simp [him i]
        · simp only [not_lt.mpr hij.le, ↓reduceDIte, hij, Complex.eta]
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hXH.eq i) j
      right_inv := fun y ↦
        Prod.ext (funext fun i ↦ by dsimp; simp [i.2]) (funext fun p ↦ by dsimp; simp [p.2]) }
  have hfin_e := e.finrank_eq
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype, Module.finrank_prod,
    Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hfin_e
  have hcard_diag : Fintype.card idxDiag = N - 1 := by
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ z),
      Finset.card_fin]
  have hcard_upper : 2 * Fintype.card idxUpper + N = N * N := by
    let eqv : (idxUpper ⊕ idxUpper) ⊕ Fin N ≃ Fin N × Fin N :=
      { toFun := fun | .inl (.inl p) => p.1 | .inl (.inr p) => (p.1.2, p.1.1) | .inr i => (i, i)
        invFun := fun p ↦ if h1 : p.1 < p.2 then .inl (.inl ⟨p, h1⟩)
          else if h2 : p.2 < p.1 then .inl (.inr ⟨(p.2, p.1), h2⟩) else .inr p.1
        left_inv := by rintro ((⟨p, hp⟩ | ⟨p, hp⟩) | i); · simp [hp]
                       · simp [hp, hp.not_gt]
                       · simp
        right_inv := by rintro ⟨a, b⟩; rcases lt_trichotomy a b with h | rfl | h
                        · simp [h]
                        · simp
                        · simp [h, h.not_gt] }
    have hc := Fintype.card_congr eqv
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc; omega
  rw [hcard_diag] at hfin_e; rw [hfin_e, show N ^ 2 = N * N from sq N]; omega

/-- Real dimension of `tracelessHermitianSubmodule m` is `(Fintype.card m)^2 - 1`. -/
theorem finrank_tracelessHermitianSubmodule (m : Type*) [Fintype m] [Nonempty m] :
    Module.finrank ℝ (tracelessHermitianSubmodule m) = Fintype.card m ^ 2 - 1 := by
  classical
  let eqv : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let iso : tracelessHermitianSubmodule m ≃ₗ[ℝ]
      tracelessHermitianSubmodule (Fin (Fintype.card m)) :=
    { toFun := fun X ↦ ⟨X.1.submatrix eqv.symm eqv.symm,
        by ext i j; simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using
            congrFun (congrFun X.2.1.eq (eqv.symm i)) (eqv.symm j),
        by rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.submatrix_apply]
           rw [Fintype.sum_equiv eqv.symm _ (fun a ↦ X.1 a a) (fun _ ↦ rfl)]; exact X.2.2⟩
      invFun := fun Y ↦ ⟨Y.1.submatrix eqv eqv,
        by ext i j; simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using
            congrFun (congrFun Y.2.1.eq (eqv i)) (eqv j),
        by rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.submatrix_apply]
           rw [Fintype.sum_equiv eqv _ (fun a ↦ Y.1 a a) (fun _ ↦ rfl)]; exact Y.2.2⟩
      map_add' := fun _ _ ↦ by ext i j; simp
      map_smul' := fun _ _ ↦ by ext i j; simp
      left_inv := fun _ ↦ by ext i j; simp
      right_inv := fun _ ↦ by ext i j; simp }
  exact iso.finrank_eq.trans (finrank_tracelessHermitian_fin _ Fintype.card_pos)

private lemma dotProduct_mulVec_eq_sum {m : Type*} [Fintype m] (M : Matrix m m ℂ) (v : m → ℂ) :
    star v ⬝ᵥ M *ᵥ v = ∑ i : m, ∑ j : m, star (v i) * M i j * v j := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Every traceless Hermitian matrix `X` can be added with a small positive weight `ε > 0` to the
maximally mixed state `(card m)⁻¹ • 1` to obtain a valid density matrix. -/
theorem exists_pos_isDensityMatrix_add_smul {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {X : Matrix m m ℂ} (hX : X ∈ tracelessHermitianSubmodule m) :
    ∃ ε : ℝ, 0 < ε ∧
      (((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ) + ε • X).IsDensityMatrix) := by
  rcases mem_tracelessHermitianSubmodule_iff.mp hX with ⟨hXH, hXtr⟩
  let N : ℝ := (Fintype.card m : ℝ); have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let C : ℝ := ∑ i : m, ∑ j : m, ‖X i j‖
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  let ε : ℝ := (N * (C + 1))⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (mul_pos hN_pos (by linarith))
  refine ⟨ε, hε_pos, ?_⟩
  let ρ : Matrix m m ℂ := (N⁻¹ : ℝ) • (1 : Matrix m m ℂ) + ε • X
  have hρH : ρ.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hXH.eq]; simp [ρ]
  have hρtr : ρ.trace = 1 := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, hXtr, smul_zero,
      add_zero, Complex.real_smul]; dsimp [N]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hN_pos.ne',
      Complex.ofReal_one]
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hρH, fun v ↦ ?_⟩, hρtr⟩
  let S : ℝ := ∑ i : m, ‖v i‖ ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h1_dot : star v ⬝ᵥ (1 : Matrix m m ℂ) *ᵥ v = (S : ℂ) := by
    rw [Matrix.one_mulVec, dotProduct, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hρ_im : (star v ⬝ᵥ ρ *ᵥ v).im = 0 := by
    refine Complex.conj_eq_iff_im.mp ?_
    rw [← Complex.star_def, dotProduct_mulVec_eq_sum]; simp only [star_sum, star_mul', star_star]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show star (ρ j i) = ρ i j by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hρH.eq i) j]; ring
  have hX_norm : ‖star v ⬝ᵥ X *ᵥ v‖ ≤ C * S := by
    rw [dotProduct_mulVec_eq_sum]
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _).trans ?_
    calc ∑ i : m, ∑ j : m, ‖star (v i) * X i j * v j‖
        ≤ ∑ i : m, ∑ j : m, ‖X i j‖ * S := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ by
            have hvi := Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖v k‖) (Finset.mem_univ i)
            have hvj := Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖v k‖) (Finset.mem_univ j)
            have hpair : ‖v i‖ * ‖v j‖ ≤ S := by nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]
            rw [norm_mul, norm_mul, norm_star]
            exact (by ring : ‖v i‖ * ‖X i j‖ * ‖v j‖ = ‖X i j‖ * (‖v i‖ * ‖v j‖)) ▸
              mul_le_mul_of_nonneg_left hpair (norm_nonneg _)
      _ = C * S := by simp_rw [← Finset.sum_mul, C]
  have hre_bound : -((star v ⬝ᵥ X *ᵥ v).re) ≤ C * S := by
    linarith [neg_le_abs ((star v ⬝ᵥ X *ᵥ v).re),
      Complex.abs_re_le_norm (star v ⬝ᵥ X *ᵥ v), hX_norm]
  have hρ_re : 0 ≤ (star v ⬝ᵥ ρ *ᵥ v).re := by
    have hρ_dot : star v ⬝ᵥ ρ *ᵥ v = (N⁻¹ : ℝ) • (S : ℂ) + ε • (star v ⬝ᵥ X *ᵥ v) := by
      simp only [ρ, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        h1_dot]
    simp only [hρ_dot, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hsub : N⁻¹ - ε * C = ε := by
      dsimp [ε]; field_simp [hN_pos.ne', (show C + 1 ≠ 0 by linarith)]; ring
    nlinarith [mul_nonneg hε_pos.le hS_nonneg]
  exact RCLike.nonneg_iff.mpr ⟨hρ_re, hρ_im⟩

private lemma kirkwoodDiracDist2_add {m : Type*} [Fintype m] [DecidableEq m]
    (A B ρ₁ ρ₂ : Matrix m m ℂ) :
    kirkwoodDiracDist2 A B (ρ₁ + ρ₂) =
      kirkwoodDiracDist2 A B ρ₁ + kirkwoodDiracDist2 A B ρ₂ := by
  ext φ
  simp [kirkwoodDiracDist2_def, qjpd_def, qjpdOfQJSD_apply, add_mul, Finset.sum_add_distrib]

private lemma kirkwoodDiracDist2_smul {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) (c : ℂ) (ρ : Matrix m m ℂ) :
    kirkwoodDiracDist2 A B (c • ρ) = c • kirkwoodDiracDist2 A B ρ := by
  ext φ; simp only [kirkwoodDiracDist2_def, qjpd_def, qjpdOfQJSD_apply, Matrix.smul_apply,
    smul_eq_mul, smul_apply]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Proposition 5.2 (degeneracy bound for state distinguishability): if the Kirkwood-Dirac
distribution of Hermitian observables `A, B` on an `N`-state system distinguishes all density
matrices, then the counts `N_A, N_B` of their distinct eigenvalues satisfy
`2 N² - 1 ≤ (2 N_A - 1)(2 N_B - 1)`. -/
theorem card_eigenvalueFinset_ineq_of_isStateDistinguishable_kirkwoodDiracDist2
    {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdist : IsStateDistinguishable (kirkwoodDiracDist2 A B)) :
    2 * Fintype.card m ^ 2 - 1 ≤
      (2 * hA.eigenvalueFinset.card - 1) * (2 * hB.eigenvalueFinset.card - 1) := by
  classical
  obtain ⟨α₀, hα₀⟩ := hA.eigenvalueFinset_nonempty
  obtain ⟨β₀, hβ₀⟩ := hB.eigenvalueFinset_nonempty
  let K : Matrix m m ℂ → ℝ → ℝ → ℂ := fun X α β ↦
    (hA.eigenvalueProj α * hB.eigenvalueProj β * X).trace
  let P1 := {p : hA.eigenvalueFinset × hB.eigenvalueFinset // p ≠ (⟨α₀, hα₀⟩, ⟨β₀, hβ₀⟩)}
  let P2 := {p : hA.eigenvalueFinset × hB.eigenvalueFinset // (p.1 : ℝ) ≠ α₀ ∧ (p.2 : ℝ) ≠ β₀}
  let Target := (P1 → ℝ) × (P2 → ℝ)
  let Φ : tracelessHermitianSubmodule m →ₗ[ℝ] Target :=
    { toFun := fun X ↦ (fun p ↦ (K X.1 p.1.1 p.1.2).re, fun p ↦ (K X.1 p.1.1 p.1.2).im)
      map_add' := fun X Y ↦ Prod.ext
        (funext fun p ↦ by
          change (K (X.1 + Y.1) p.1.1 p.1.2).re =
            (K X.1 p.1.1 p.1.2).re + (K Y.1 p.1.1 p.1.2).re
          simp [K, mul_add, Matrix.trace_add])
        (funext fun p ↦ by
          change (K (X.1 + Y.1) p.1.1 p.1.2).im =
            (K X.1 p.1.1 p.1.2).im + (K Y.1 p.1.1 p.1.2).im
          simp [K, mul_add, Matrix.trace_add])
      map_smul' := fun r X ↦ Prod.ext
        (funext fun p ↦ by
          change (K (r • X.1) p.1.1 p.1.2).re = r * (K X.1 p.1.1 p.1.2).re
          simp [K, Algebra.mul_smul_comm, Matrix.trace_smul, Complex.real_smul])
        (funext fun p ↦ by
          change (K (r • X.1) p.1.1 p.1.2).im = r * (K X.1 p.1.1 p.1.2).im
          simp [K, Algebra.mul_smul_comm, Matrix.trace_smul, Complex.real_smul]) }
  have hker : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']; intro X hΦ
    have ⟨hXH, hXtr⟩ := mem_tracelessHermitianSubmodule_iff.mp X.2
    have hfst : ∀ p : hA.eigenvalueFinset × hB.eigenvalueFinset,
        p ≠ (⟨α₀, hα₀⟩, ⟨β₀, hβ₀⟩) → (K X.1 p.1 p.2).re = 0 :=
      fun p hp ↦ congrFun (congrArg Prod.fst hΦ) ⟨p, hp⟩
    have hsnd : ∀ p : hA.eigenvalueFinset × hB.eigenvalueFinset,
        (p.1 : ℝ) ≠ α₀ → (p.2 : ℝ) ≠ β₀ → (K X.1 p.1 p.2).im = 0 :=
      fun p h1 h2 ↦ congrFun (congrArg Prod.snd hΦ) ⟨p, h1, h2⟩
    have htot : ∑ α ∈ hA.eigenvalueFinset, ∑ β ∈ hB.eigenvalueFinset, K X.1 α β = 0 := by
      simp_rw [K, ← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum,
        hB.sum_eigenvalueProj, Matrix.mul_one, hA.sum_eigenvalueProj, Matrix.one_mul, hXtr]
    have hleft_im : ∀ α ∈ hA.eigenvalueFinset,
        ∑ β ∈ hB.eigenvalueFinset, (K X.1 α β).im = 0 := fun α _ ↦ by
      rw [← Complex.im_sum]; simp_rw [K, ← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum,
        hB.sum_eigenvalueProj, Matrix.mul_one]; exact im_trace_eigenvalueProj_mul hA hXH α
    have hright_im : ∀ β ∈ hB.eigenvalueFinset,
        ∑ α ∈ hA.eigenvalueFinset, (K X.1 α β).im = 0 := fun β _ ↦ by
      rw [← Complex.im_sum]; simp_rw [K, ← Matrix.trace_sum, ← Finset.sum_mul,
        hA.sum_eigenvalueProj, Matrix.one_mul]; exact im_trace_eigenvalueProj_mul hB hXH β
    have hre_zero : ∀ α ∈ hA.eigenvalueFinset, ∀ β ∈ hB.eigenvalueFinset,
        (K X.1 α β).re = 0 := by
      have htot_re : ∑ α ∈ hA.eigenvalueFinset, ∑ β ∈ hB.eigenvalueFinset, (K X.1 α β).re = 0 :=
        by simpa [Complex.re_sum] using congrArg Complex.re htot
      have h00_re : (K X.1 α₀ β₀).re = 0 := by
        rw [← Finset.add_sum_erase _ _ hα₀, ← Finset.add_sum_erase _ _ hβ₀,
          Finset.sum_eq_zero (fun β hβ ↦ hfst (⟨α₀, hα₀⟩, ⟨β, (Finset.mem_erase.mp hβ).2⟩)
            fun h ↦ (Finset.mem_erase.mp hβ).1 (congrArg Subtype.val (congrArg Prod.snd h))),
          Finset.sum_eq_zero (fun α hα ↦ Finset.sum_eq_zero fun β hβ ↦
            hfst (⟨α, (Finset.mem_erase.mp hα).2⟩, ⟨β, hβ⟩) fun h ↦
              (Finset.mem_erase.mp hα).1 (congrArg Subtype.val (congrArg Prod.fst h)))] at htot_re
        linarith
      intro α hα β hβ
      by_cases hp : ((⟨α, hα⟩, ⟨β, hβ⟩) : hA.eigenvalueFinset × hB.eigenvalueFinset) =
          (⟨α₀, hα₀⟩, ⟨β₀, hβ₀⟩)
      · simp only [Prod.mk.injEq, Subtype.mk.injEq] at hp; rw [hp.1, hp.2, h00_re]
      · exact hfst (⟨α, hα⟩, ⟨β, hβ⟩) hp
    have him_zero : ∀ α ∈ hA.eigenvalueFinset, ∀ β ∈ hB.eigenvalueFinset,
        (K X.1 α β).im = 0 := by
      have ha_ne : ∀ α ∈ hA.eigenvalueFinset, α ≠ α₀ → (K X.1 α β₀).im = 0 := fun α hα hne ↦ by
        have hs := hleft_im α hα; rw [← Finset.add_sum_erase _ _ hβ₀, Finset.sum_eq_zero
          fun β hβ ↦ hsnd (⟨α, hα⟩, ⟨β, (Finset.mem_erase.mp hβ).2⟩) hne
            (Finset.mem_erase.mp hβ).1] at hs; linarith
      have hb_ne : ∀ β ∈ hB.eigenvalueFinset, β ≠ β₀ → (K X.1 α₀ β).im = 0 := fun β hβ hne ↦ by
        have hs := hright_im β hβ; rw [← Finset.add_sum_erase _ _ hα₀, Finset.sum_eq_zero
          fun α hα ↦ hsnd (⟨α, (Finset.mem_erase.mp hα).2⟩, ⟨β, hβ⟩)
            (Finset.mem_erase.mp hα).1 hne] at hs; linarith
      have h00_im : (K X.1 α₀ β₀).im = 0 := by
        have hs := hleft_im α₀ hα₀; rw [← Finset.add_sum_erase _ _ hβ₀, Finset.sum_eq_zero
          fun β hβ ↦ hb_ne β (Finset.mem_erase.mp hβ).2 (Finset.mem_erase.mp hβ).1] at hs
        linarith
      intro α hα β hβ
      by_cases ha : α = α₀ <;> by_cases hb : β = β₀
      · subst ha hb; exact h00_im
      · subst ha; exact hb_ne β hβ hb
      · subst hb; exact ha_ne α hα ha
      · exact hsnd (⟨α, hα⟩, ⟨β, hβ⟩) ha hb
    have hKD_zero : kirkwoodDiracDist2 A B X.1 = 0 := by
      let hAB : ∀ k : Fin 2, (![A, B] k).IsHermitian := fun k ↦ by fin_cases k <;> assumption
      rw [← kirkwoodDiracDist_fin_two, kirkwoodDiracDist_eq_sum_delta hAB X.1]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [mem_possibleValueFinset_iff, isPossibleValue_iff] at hp
      have hw : kirkwoodDiracWeight hAB p =
          hA.eigenvalueProj (p.ofLp 0) * hB.eigenvalueProj (p.ofLp 1) := by
        rw [kirkwoodDiracWeight_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
          List.prod_cons, List.prod_cons, List.prod_nil, mul_one]; rfl
      rw [hw]; change K X.1 (p.ofLp 0) (p.ofLp 1) • TemperedDistribution.delta p = 0
      rw [show K X.1 (p.ofLp 0) (p.ofLp 1) = 0 from
        Complex.ext (hre_zero _ (by simpa using hp 0) _ (by simpa using hp 1))
          (him_zero _ (by simpa using hp 0) _ (by simpa using hp 1)), zero_smul]
    obtain ⟨ε, hε_pos, hρ_dm⟩ := exists_pos_isDensityMatrix_add_smul X.2
    let ρ₀ : Matrix m m ℂ := (Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ)
    have hkd_eq : kirkwoodDiracDist2 A B (ρ₀ + ε • X.1) = kirkwoodDiracDist2 A B ρ₀ := by
      have hsm : (ε • X.1 : Matrix m m ℂ) = (ε : ℂ) • X.1 := by ext i j; simp [Complex.real_smul]
      rw [kirkwoodDiracDist2_add, hsm, kirkwoodDiracDist2_smul, hKD_zero, smul_zero, add_zero]
    have hmat_eq := (isStateDistinguishable_iff.mp hdist)
      hρ_dm Matrix.isDensityMatrix_inv_card_smul_one hkd_eq
    have hsm0 : ε • X.1 = 0 := by simpa [add_sub_cancel_left] using congrArg (· - ρ₀) hmat_eq
    exact Subtype.ext ((smul_eq_zero.mp hsm0).resolve_left hε_pos.ne')
  have hfin_le := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker)
  rw [finrank_tracelessHermitianSubmodule m] at hfin_le
  have hcard_P1 : Fintype.card P1 = hA.eigenvalueFinset.card * hB.eigenvalueFinset.card - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_coe]
  have hcard_P2 : Fintype.card P2 =
      (hA.eigenvalueFinset.card - 1) * (hB.eigenvalueFinset.card - 1) := by
    let eqvP2 : P2 ≃ {a : hA.eigenvalueFinset // a ≠ ⟨α₀, hα₀⟩} ×
        {b : hB.eigenvalueFinset // b ≠ ⟨β₀, hβ₀⟩} :=
      { toFun := fun p ↦ (⟨p.1.1, fun h ↦ p.2.1 (congrArg Subtype.val h)⟩,
          ⟨p.1.2, fun h ↦ p.2.2 (congrArg Subtype.val h)⟩)
        invFun := fun q ↦ ⟨(q.1.1, q.2.1), fun h ↦ q.1.2 (Subtype.ext h),
          fun h ↦ q.2.2 (Subtype.ext h)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eqvP2, Fintype.card_prod, Fintype.card_subtype_compl,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_subtype_eq,
      Fintype.card_coe, Fintype.card_coe]
  have hfin_target : Module.finrank ℝ Target =
      (hA.eigenvalueFinset.card * hB.eigenvalueFinset.card - 1) +
        (hA.eigenvalueFinset.card - 1) * (hB.eigenvalueFinset.card - 1) := by
    change Module.finrank ℝ ((P1 → ℝ) × (P2 → ℝ)) = _
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, hcard_P1, hcard_P2]
  rw [hfin_target] at hfin_le
  have hm2 : 1 ≤ Fintype.card m ^ 2 := one_le_pow₀ Fintype.card_pos
  have hA_pos := hA.card_eigenvalueFinset_pos; have hB_pos := hB.card_eigenvalueFinset_pos
  have hz : ((Fintype.card m ^ 2 - 1 : ℕ) : ℤ) ≤
      ((hA.eigenvalueFinset.card * hB.eigenvalueFinset.card - 1 +
        (hA.eigenvalueFinset.card - 1) * (hB.eigenvalueFinset.card - 1) : ℕ) : ℤ) :=
    Int.ofNat_le.mpr hfin_le
  push_cast [hm2, Nat.mul_pos hA_pos hB_pos, hA_pos, hB_pos] at hz
  rw [← Int.ofNat_le]; push_cast [show 1 ≤ 2 * Fintype.card m ^ 2 by omega,
    show 1 ≤ 2 * hA.eigenvalueFinset.card by omega,
    show 1 ≤ 2 * hB.eigenvalueFinset.card by omega]
  nlinarith

/-- Corollary 5.1: if `A` and `B` have the same number `N'` of distinct eigenvalues and their
Kirkwood-Dirac distribution distinguishes all states on an `N`-dimensional system, then
`N' ≥ (1/2)(√(2 N² - 1) + 1)`. -/
theorem card_eigenvalueFinset_same_bound {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdist : IsStateDistinguishable (kirkwoodDiracDist2 A B))
    {N' : ℕ} (hNA : hA.eigenvalueFinset.card = N') (hNB : hB.eigenvalueFinset.card = N') :
    (1 / 2 : ℝ) * (Real.sqrt (2 * (Fintype.card m : ℝ) ^ 2 - 1) + 1) ≤ (N' : ℝ) := by
  have hineq :=
    card_eigenvalueFinset_ineq_of_isStateDistinguishable_kirkwoodDiracDist2 hA hB hdist
  rw [hNA, hNB] at hineq
  have hN'_pos : 1 ≤ N' := hNA ▸ hA.card_eigenvalueFinset_pos
  have h1 : 1 ≤ 2 * Fintype.card m ^ 2 := by have := Fintype.card_pos (α := m); nlinarith
  have hr : ((2 * Fintype.card m ^ 2 - 1 : ℕ) : ℝ) ≤
      (((2 * N' - 1) * (2 * N' - 1) : ℕ) : ℝ) := by exact_mod_cast hineq
  push_cast [h1, show 1 ≤ 2 * N' by omega] at hr
  have hN'_ge : (1 : ℝ) ≤ N' := by exact_mod_cast hN'_pos
  have hsqrt : Real.sqrt (2 * (Fintype.card m : ℝ) ^ 2 - 1) ≤ 2 * (N' : ℝ) - 1 :=
    (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
  linarith

/-- Corollary 5.2: if `A` is non-degenerate (`N_A = N`) and `B` has `N'` distinct eigenvalues,
then state distinguishability of their Kirkwood-Dirac distribution requires
`N' ≥ (N² + N - 1) / (2 N - 1)`. -/
theorem card_eigenvalueFinset_nondegenerate_bound {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdist : IsStateDistinguishable (kirkwoodDiracDist2 A B))
    (hnondeg : hA.eigenvalueFinset.card = Fintype.card m)
    {N' : ℕ} (hNB : hB.eigenvalueFinset.card = N') :
    ((Fintype.card m : ℝ) ^ 2 + (Fintype.card m : ℝ) - 1) / (2 * (Fintype.card m : ℝ) - 1) ≤
      (N' : ℝ) := by
  have hineq :=
    card_eigenvalueFinset_ineq_of_isStateDistinguishable_kirkwoodDiracDist2 hA hB hdist
  rw [hnondeg, hNB] at hineq
  have hm_pos : 1 ≤ Fintype.card m := Fintype.card_pos
  have hN'_pos : 1 ≤ N' := hNB ▸ hB.card_eigenvalueFinset_pos
  have h1 : 1 ≤ 2 * Fintype.card m ^ 2 := by nlinarith
  have hr : ((2 * Fintype.card m ^ 2 - 1 : ℕ) : ℝ) ≤
      (((2 * Fintype.card m - 1) * (2 * N' - 1) : ℕ) : ℝ) := by exact_mod_cast hineq
  push_cast [h1, show 1 ≤ 2 * Fintype.card m by omega, show 1 ≤ 2 * N' by omega] at hr
  have hden : 0 < 2 * (Fintype.card m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Fintype.card m := by exact_mod_cast hm_pos
    linarith
  rw [div_le_iff₀ hden]; linarith

private lemma nondegenerate_fin_eq_of_ineq {N : ℕ} (hN : 1 ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdist : IsStateDistinguishable (kirkwoodDiracDist2 A B))
    (hnondeg : hA.eigenvalueFinset.card = N)
    (hlt : ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) < (N : ℝ) ^ 2 + (N : ℝ) - 1) :
    hB.eigenvalueFinset.card = N := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hb := card_eigenvalueFinset_nondegenerate_bound hA hB hdist (by simpa using hnondeg) rfl
  simp only [Fintype.card_fin] at hb
  have hle : hB.eigenvalueFinset.card ≤ N := by simpa using hB.card_eigenvalueFinset_le_card
  have hge : N ≤ hB.eigenvalueFinset.card := by
    by_contra hlt'
    have hc : (hB.eigenvalueFinset.card : ℝ) ≤ N - 1 := by
      have : hB.eigenvalueFinset.card ≤ N - 1 := Nat.le_pred_of_lt (lt_of_not_ge hlt')
      exact_mod_cast (by omega : (hB.eigenvalueFinset.card : ℤ) ≤ (N : ℤ) - 1)
    have hden : 0 < 2 * (N : ℝ) - 1 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have h1 := mul_le_mul_of_nonneg_right hc hden.le
    rw [div_le_iff₀ hden] at hb; linarith
  omega

/-- Consequence of Corollary 5.2 for `N = 2` (line 1621): when `A` is non-degenerate (`N_A = 2`)
and `(A, B)` distinguishes all states, `B` must also have `N_B = 2` distinct eigenvalues. -/
theorem nondegenerate_fin_two_eq {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdist : IsStateDistinguishable (kirkwoodDiracDist2 A B))
    (hnondeg : hA.eigenvalueFinset.card = 2) : hB.eigenvalueFinset.card = 2 :=
  nondegenerate_fin_eq_of_ineq (by norm_num) hA hB hdist hnondeg (by norm_num)

/-- Consequence of Corollary 5.2 for `N = 3` (line 1621): when `A` is non-degenerate (`N_A = 3`)
and `(A, B)` distinguishes all states, `B` must also have `N_B = 3` distinct eigenvalues. -/
theorem nondegenerate_fin_three_eq {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdist : IsStateDistinguishable (kirkwoodDiracDist2 A B))
    (hnondeg : hA.eigenvalueFinset.card = 3) : hB.eigenvalueFinset.card = 3 :=
  nondegenerate_fin_eq_of_ineq (by norm_num) hA hB hdist hnondeg (by norm_num)

/-- Reducible `3 × 3` spin-`x` matrix `A = σ₁ ⊕ 0` from Subsection 5.2 (line 1625). -/
def redSpinA : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]

/-- Definitional formula for `redSpinA`. -/
theorem redSpinA_def : redSpinA = Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]] := by rfl

/-- Reducible `3 × 3` spin-`y` matrix `B = σ₂ ⊕ 0` from Subsection 5.2 (line 1631). -/
def redSpinB : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, -Complex.I, 0], ![Complex.I, 0, 0], ![0, 0, 0]]

/-- Definitional formula for `redSpinB`. -/
theorem redSpinB_def :
    redSpinB = Matrix.of ![![0, -Complex.I, 0], ![Complex.I, 0, 0], ![0, 0, 0]] := by rfl

/-- `redSpinA` is Hermitian. -/
theorem isHermitian_redSpinA : redSpinA.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [redSpinA_def]

/-- `redSpinB` is Hermitian. -/
theorem isHermitian_redSpinB : redSpinB.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [redSpinB_def]

private lemma complex_sq_sub_one_ne_zero {μ : ℝ} (h1 : μ ≠ 1) (hm1 : μ ≠ -1) :
    (μ : ℂ) ^ 2 - 1 ≠ 0 := by
  have hr : μ ^ 2 - 1 ≠ 0 := fun h ↦ by
    rcases mul_eq_zero.mp (show (μ - 1) * (μ + 1) = 0 by linarith) with h' | h'
    · exact h1 (by linarith)
    · exact hm1 (by linarith)
  exact_mod_cast hr

/-- Distinct eigenvalues of `redSpinA` are `{1, 0, -1}`. -/
theorem eigenvalueFinset_redSpinA :
    isHermitian_redSpinA.eigenvalueFinset = {1, 0, -1} := by
  ext μ; rw [isHermitian_redSpinA.mem_eigenvalueFinset_iff_exists_eigenvector]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨v, hv, hAv⟩; by_contra hne; push Not at hne; apply hv
    have eq0 : v 1 = (μ : ℂ) * v 0 := by
      simpa [redSpinA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hAv 0
    have eq1 : v 0 = (μ : ℂ) * v 1 := by
      simpa [redSpinA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hAv 1
    have eq2 : 0 = (μ : ℂ) * v 2 := by
      simpa [redSpinA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hAv 2
    have hv0 : v 0 = 0 := (mul_eq_zero.mp (show ((μ : ℂ) ^ 2 - 1) * v 0 = 0 by
      linear_combination -(μ : ℂ) * eq0 - eq1)).resolve_left
      (complex_sq_sub_one_ne_zero hne.1 hne.2.2)
    have hv1 : v 1 = 0 := by rw [hv0, mul_zero] at eq0; exact eq0
    have hv2 : v 2 = 0 :=
      (mul_eq_zero.mp eq2.symm).resolve_left (Complex.ofReal_ne_zero.mpr hne.2.1)
    ext i; fin_cases i <;> assumption
  · rintro (rfl | rfl | rfl)
    · exact ⟨![1, 1, 0], fun h ↦ one_ne_zero (congrFun h 0), by
        ext i; fin_cases i <;> simp [redSpinA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
    · exact ⟨![0, 0, 1], fun h ↦ one_ne_zero (congrFun h 2), by
        ext i; fin_cases i <;> simp [redSpinA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
    · exact ⟨![1, -1, 0], fun h ↦ one_ne_zero (congrFun h 0), by
        ext i; fin_cases i <;> simp [redSpinA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩

/-- Distinct eigenvalues of `redSpinB` are `{1, 0, -1}`. -/
theorem eigenvalueFinset_redSpinB :
    isHermitian_redSpinB.eigenvalueFinset = {1, 0, -1} := by
  ext μ; rw [isHermitian_redSpinB.mem_eigenvalueFinset_iff_exists_eigenvector]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨v, hv, hBv⟩; by_contra hne; push Not at hne; apply hv
    have eq0 : -Complex.I * v 1 = (μ : ℂ) * v 0 := by
      simpa [redSpinB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hBv 0
    have eq1 : Complex.I * v 0 = (μ : ℂ) * v 1 := by
      simpa [redSpinB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hBv 1
    have eq2 : 0 = (μ : ℂ) * v 2 := by
      simpa [redSpinB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hBv 2
    have hv0 : v 0 = 0 := (mul_eq_zero.mp (show ((μ : ℂ) ^ 2 - 1) * v 0 = 0 by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(μ : ℂ) * eq0 + Complex.I * eq1 - v 0 * hI2)).resolve_left
      (complex_sq_sub_one_ne_zero hne.1 hne.2.2)
    have hv1 : v 1 = 0 := by
      rw [hv0, mul_zero] at eq0
      exact (mul_eq_zero.mp eq0).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
    have hv2 : v 2 = 0 :=
      (mul_eq_zero.mp eq2.symm).resolve_left (Complex.ofReal_ne_zero.mpr hne.2.1)
    ext i; fin_cases i <;> assumption
  · rintro (rfl | rfl | rfl)
    · exact ⟨![1, Complex.I, 0], fun h ↦ one_ne_zero (congrFun h 0), by
        ext i; fin_cases i <;> simp [redSpinB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
    · exact ⟨![0, 0, 1], fun h ↦ one_ne_zero (congrFun h 2), by
        ext i; fin_cases i <;> simp [redSpinB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
    · exact ⟨![1, -Complex.I, 0], fun h ↦ one_ne_zero (congrFun h 0), by
        ext i; fin_cases i <;> simp [redSpinB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩

/-- Both `redSpinA` and `redSpinB` satisfy the degeneracy inequality of Proposition 5.2
(`17 ≤ 25`). -/
theorem redSpin_satisfies_degeneracy_ineq :
    2 * Fintype.card (Fin 3) ^ 2 - 1 ≤
      (2 * isHermitian_redSpinA.eigenvalueFinset.card - 1) *
        (2 * isHermitian_redSpinB.eigenvalueFinset.card - 1) := by
  rw [eigenvalueFinset_redSpinA, eigenvalueFinset_redSpinB, Fintype.card_fin]; norm_num

/-- First witness state `redRhoPlus = (|0⟩ + |2⟩)(⟨0| + ⟨2|) / 2` for the `3 × 3` reducible
counterexample. -/
def redRhoPlus : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![((1 / 2 : ℝ) : ℂ), 0, ((1 / 2 : ℝ) : ℂ)], ![0, 0, 0],
    ![((1 / 2 : ℝ) : ℂ), 0, ((1 / 2 : ℝ) : ℂ)]]

/-- Definitional formula for `redRhoPlus`. -/
theorem redRhoPlus_def :
    redRhoPlus = Matrix.of ![![((1 / 2 : ℝ) : ℂ), 0, ((1 / 2 : ℝ) : ℂ)], ![0, 0, 0],
      ![((1 / 2 : ℝ) : ℂ), 0, ((1 / 2 : ℝ) : ℂ)]] := by rfl

/-- Second witness state `redRhoMinus = (|0⟩ - |2⟩)(⟨0| - ⟨2|) / 2` for the `3 × 3` reducible
counterexample. -/
def redRhoMinus : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![((1 / 2 : ℝ) : ℂ), 0, -((1 / 2 : ℝ) : ℂ)], ![0, 0, 0],
    ![-((1 / 2 : ℝ) : ℂ), 0, ((1 / 2 : ℝ) : ℂ)]]

/-- Definitional formula for `redRhoMinus`. -/
theorem redRhoMinus_def :
    redRhoMinus = Matrix.of ![![((1 / 2 : ℝ) : ℂ), 0, -((1 / 2 : ℝ) : ℂ)], ![0, 0, 0],
      ![-((1 / 2 : ℝ) : ℂ), 0, ((1 / 2 : ℝ) : ℂ)]] := by rfl

private lemma isDensityMatrix_half_ket {c : ℝ} (hc : c ^ 2 = 1) :
    (Matrix.of ![![((1 / 2 : ℝ) : ℂ), 0, ((c / 2 : ℝ) : ℂ)], ![0, 0, 0],
      ![((c / 2 : ℝ) : ℂ), 0, ((1 / 2 : ℝ) : ℂ)]]).IsDensityMatrix := by
  let ψ : Fin 3 → ℂ := ![((Real.sqrt 2 : ℝ)⁻¹ : ℂ), 0, (c : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)]
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hcC : (c : ℂ) ^ 2 = 1 := by exact_mod_cast hc
  have hvec : Matrix.of ![![((1 / 2 : ℝ) : ℂ), 0, ((c / 2 : ℝ) : ℂ)], ![0, 0, 0],
      ![((c / 2 : ℝ) : ℂ), 0, ((1 / 2 : ℝ) : ℂ)]] = Matrix.vecMulVec ψ (star ψ) := by
    ext i j
    match i, j with
    | 0, 0 => simp [ψ, Matrix.vecMulVec_apply]; linear_combination -hsq
    | 0, 2 | 2, 0 => simp [ψ, Matrix.vecMulVec_apply]; linear_combination -((c : ℂ) * hsq)
    | 2, 2 =>
        simp [ψ, Matrix.vecMulVec_apply]
        linear_combination -((c : ℂ) ^ 2 * hsq + (1 / 2 : ℂ) * hcC)
    | 0, 1 | 1, 0 | 1, 1 | 1, 2 | 2, 1 => simp [ψ, Matrix.vecMulVec_apply]
  rw [hvec, Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.posSemidef_vecMulVec_self_star ψ, ?_⟩
  rw [← hvec, Matrix.trace]; simp [Fin.sum_univ_three]; ring

/-- `redRhoPlus` is a genuine `3 × 3` density matrix. -/
theorem isDensityMatrix_redRhoPlus : redRhoPlus.IsDensityMatrix := by
  rw [redRhoPlus_def]; simpa using isDensityMatrix_half_ket (c := 1) (by norm_num)

/-- `redRhoMinus` is a genuine `3 × 3` density matrix. -/
theorem isDensityMatrix_redRhoMinus : redRhoMinus.IsDensityMatrix := by
  rw [redRhoMinus_def]
  simpa [div_eq_mul_inv] using isDensityMatrix_half_ket (c := -1) (by norm_num)

/-- `redRhoPlus` and `redRhoMinus` are distinct density matrices. -/
theorem redRhoPlus_ne_redRhoMinus : redRhoPlus ≠ redRhoMinus := by
  intro h; have h02 := congrFun (congrFun h 0) 2
  simp only [redRhoPlus_def, redRhoMinus_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val] at h02
  have hre := congrArg Complex.re h02; norm_num at hre

private def blockTwoOneSubalgebra : Subalgebra ℚ (Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := {M : Matrix (Fin 3) (Fin 3) ℂ | M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0}
  one_mem' := by simp
  mul_mem' := fun {A B} hA hB ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_three,
      hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2]
  zero_mem' := by simp
  add_mem' := fun {A B} hA hB ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2,
      hB.1, hB.2.1, hB.2.2.1, hB.2.2.2]
  algebraMap_mem' := fun _ ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Algebra.algebraMap_eq_smul_one]

private lemma isClosed_blockTwoOneSubalgebra :
    IsClosed (blockTwoOneSubalgebra : Set (Matrix (Fin 3) (Fin 3) ℂ)) := by
  have hc : ∀ i j : Fin 3, Continuous fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M i j := fun i j ↦
    (continuous_apply j).comp (continuous_apply i)
  change IsClosed {M : Matrix (Fin 3) (Fin 3) ℂ |
    M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0}
  simp only [Set.ofPred_and]
  exact ((isClosed_singleton (x := (0 : ℂ))).preimage (hc 0 2)).inter
    (((isClosed_singleton (x := (0 : ℂ))).preimage (hc 1 2)).inter
      (((isClosed_singleton (x := (0 : ℂ))).preimage (hc 2 0)).inter
        ((isClosed_singleton (x := (0 : ℂ))).preimage (hc 2 1))))

/-- Counterexample showing Proposition 5.2 is only necessary (lines 1622-1638): the reducible
`3 × 3` spin matrices `redSpinA` and `redSpinB` satisfy the degeneracy inequality `17 ≤ 25`, yet
their Kirkwood-Dirac distribution fails to distinguish `redRhoPlus` and `redRhoMinus`. -/
theorem not_isStateDistinguishable_kirkwoodDiracDist2_redSpin :
    ¬ IsStateDistinguishable (kirkwoodDiracDist2 redSpinA redSpinB) := by
  intro hdist
  have hA_mem : ∀ s : ℝ, (-Complex.I * (s : ℂ)) • redSpinA ∈ blockTwoOneSubalgebra := fun s ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [redSpinA_def]
  have hB_mem : ∀ t : ℝ, (-Complex.I * (t : ℂ)) • redSpinB ∈ blockTwoOneSubalgebra := fun t ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [redSpinB_def]
  have hKD_mem : ∀ p : EuclideanSpace ℝ (Fin 2),
      kirkwoodDiracHashedOp2 redSpinA redSpinB p ∈ blockTwoOneSubalgebra := fun p ↦ by
    rw [kirkwoodDiracHashedOp2_apply, unitaryExp_def, unitaryExp_def]
    exact blockTwoOneSubalgebra.mul_mem
      (NormedSpace.exp_mem isClosed_blockTwoOneSubalgebra (hA_mem (p.ofLp 0)))
      (NormedSpace.exp_mem isClosed_blockTwoOneSubalgebra (hB_mem (p.ofLp 1)))
  have htrace_eq : ∀ p : EuclideanSpace ℝ (Fin 2),
      (kirkwoodDiracHashedOp2 redSpinA redSpinB p * redRhoPlus).trace =
        (kirkwoodDiracHashedOp2 redSpinA redSpinB p * redRhoMinus).trace := fun p ↦ by
    have hM := hKD_mem p
    rw [redRhoPlus_def, redRhoMinus_def, Matrix.trace, Matrix.trace]
    simp only [Fin.sum_univ_three, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hM.1, hM.2.2.1, zero_mul,
      mul_zero, add_zero, zero_add]
  have hadm :=
    isAdmissibleHashedOp_kirkwoodDiracHashedOp2 isHermitian_redSpinA isHermitian_redSpinB
  exact redRhoPlus_ne_redRhoMinus ((isStateDistinguishable_iff.mp hdist)
    isDensityMatrix_redRhoPlus isDensityMatrix_redRhoMinus <| by
      rw [kirkwoodDiracDist2_def, kirkwoodDiracDist2_def,
        qjpd_eq_iff_trace_eq hadm redRhoPlus redRhoMinus]
      exact htrace_eq)

end Papers.arxiv_2309_06836
