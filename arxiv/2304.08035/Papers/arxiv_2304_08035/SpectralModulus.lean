module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhankar Mondal, M. Thamban Nair, "A
   source identification problem in a bi-parabolic equation: convergence rates and some optimal
   results", arXiv:2304.08035 (v1), https://arxiv.org/abs/2304.08035v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.ModulusContinuity
public import Papers.arxiv_2304_08035.APosteriori

/-!
# Fractional Forward Operator Powers, Source Ellipsoids, and Modulus of Continuity Bounds

Formalization of the first half of Section 5 (Optimality) of Subhankar Mondal and M. Thamban Nair,
*A source identification problem in a bi-parabolic equation: convergence rates and some optimal
results* (`arXiv:2304.08035v1`).

## Main declarations

- **Fractional powers $|\mathbb{T}|^\nu$, domain $\mathcal{D}_\nu$, and $|\mathbb{T}|^{-\nu}$**:
  `psiSupNorm_pos_of_lower`, `bddAbove_abs_rpow_modalEigenvalue`, `absForwardOpPow`,
  `absForwardOpPow_two_eq`, `adjoint_comp_forwardOp_eq`, `spectralDom`, `absForwardOpNegPow`,
  `absForwardOpPow_absForwardOpNegPow`, `absForwardOpNegPow_absForwardOpPow`.
- **Source-set characterizations ($M_{r, p}$ vs $S_{\varrho, p}$)**:
  `spectralSourceSet_eq_image_absForwardOpPow`, `spectralSourceSet_eq_spectralDom`,
  `inv_abs_modalEigenvalue_between`, `inv_abs_modalEigenvalue_rpow_between`,
  `sourceSet_subset_spectralSourceSet`, `spectralSourceSet_subset_sourceSet`,
  `bddAbove_norm_sourceSet`.
- **Modulus of continuity, repaired Theorem 5.1, and counterexamples**:
  `half_modulusOfContinuity_two_mul_sourceSet_le_worstCaseError`,
  `half_modulusOfContinuity_two_mul_sourceSet_le_of_errBound`,
  `modulusOfContinuity_sourceSet_mono_delta`, `modulusOfContinuity_spectralSourceSet_mono_delta`,
  `modulusOfContinuity_spectralSourceSet_mono_set_sourceSet`,
  `modulusOfContinuity_spectralSourceSet_le`, `modulusOfContinuity_spectralSourceSet_eq_repaired`,
  `modulusOfContinuity_spectralSourceSet_two_sided_repaired`,
  `onePointModulus_spectralSourceSet_eq_of_mem_spectrum`,
  `onePointModulus_spectralSourceSet_two_sided`, `exists_modulusOfContinuity_gt_literal_minmax_i`,
  `exists_unitSquareDomain_minmax_i_counterexample`.

## Source correspondence

Corresponds to compiled `main.tex` (`arXiv:2304.08035v1`),
Section 5 (lines 812–947):
- `\eqref{lambda-mu}`, `\eqref{upper_lower_bound_for_e_psi}`, `\eqref{equiv_source_cond}`, and
  `\eqref{source-set}`: `absForwardOpPow`, `absForwardOpPow_two_eq`, `adjoint_comp_forwardOp_eq`,
  `spectralDom`, `absForwardOpNegPow`, `spectralSourceSet_eq_image_absForwardOpPow`,
  `spectralSourceSet_eq_spectralDom`, `inv_abs_modalEigenvalue_between`,
  `inv_abs_modalEigenvalue_rpow_between`, `sourceSet_subset_spectralSourceSet`,
  `spectralSourceSet_subset_sourceSet`.
- `\eqref{uni_lower_bound_for_worst_case_error}`, `\eqref{monotone_prop_mod_cont}`, and
  `\eqref{set_monotone_prop_mod_cont}`:
  `half_modulusOfContinuity_two_mul_sourceSet_le_worstCaseError`,
  `half_modulusOfContinuity_two_mul_sourceSet_le_of_errBound`,
  `modulusOfContinuity_sourceSet_mono_delta`,
  `modulusOfContinuity_spectralSourceSet_mono_delta`,
  `modulusOfContinuity_spectralSourceSet_mono_set_sourceSet`.
- Theorem 5.1:
  `modulusOfContinuity_spectralSourceSet_le`, `modulusOfContinuity_spectralSourceSet_eq_repaired`,
  `modulusOfContinuity_spectralSourceSet_two_sided_repaired`,
  `onePointModulus_spectralSourceSet_eq_of_mem_spectrum`,
  `onePointModulus_spectralSourceSet_two_sided`,
  `exists_modulusOfContinuity_gt_literal_minmax_i`,
  `exists_unitSquareDomain_minmax_i_counterexample`.

## Formalization Notes

- **Theorem 5.1(i)–(ii) factor-of-2 discrepancy for the two-point modulus** (lines 900–947):
  Because $\omega(\delta, M_{r, p}) = 2\,\tilde{\omega}(\delta / 2, M_{r, p})$, literal Theorem
  5.1(i)–(ii) omits $2^{\frac{2}{p+2}}$ and shifts the spectral condition
  (`exists_modulusOfContinuity_gt_literal_minmax_i`,
  `exists_unitSquareDomain_minmax_i_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2304_08035

open DirichletLaplacian Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Fractional Powers $|\mathbb{T}|^\nu$, Domain $\mathcal{D}_\nu$, and Source Sets -/

section FractionalPowersAndSource

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Positivity of `psiSupNorm ψ τ` whenever `C / (κ 0) ^ 2 ≤ |modalEigenvalue κ ψ τ 0|` for
`0 < C`, `0 < κ 0`, `0 ≤ τ`, and `ψ` continuous on `[0, τ]`. -/
theorem psiSupNorm_pos_of_lower {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ C : ℝ}
    (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (hκ0 : 0 < κ 0) (hC_pos : 0 < C)
    (hC0 : C / (κ 0) ^ 2 ≤ |modalEigenvalue κ ψ τ 0|) :
    0 < psiSupNorm ψ τ := by
  have hle := hC0.trans (abs_modalEigenvalue_le hκ0 hτ hψ)
  have hc_le : C ≤ psiSupNorm ψ τ := by
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg (κ 0))
    rwa [div_mul_cancel₀ _ (sq_pos_of_pos hκ0).ne',
      div_mul_cancel₀ _ (sq_pos_of_pos hκ0).ne'] at hmul
  exact lt_of_lt_of_le hC_pos hc_le

/-- Uniform boundedness of `|(|modalEigenvalue κ ψ τ n| ^ ν)|` for `ν ≥ 0` when
$\kappa_n \to +\infty$, $\tau \ge 0$, and $\psi \in C([0, \tau])$. -/
theorem bddAbove_abs_rpow_modalEigenvalue
    {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ ν : ℝ}
    (hκ : Tendsto κ atTop atTop) (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (hν : 0 ≤ ν) :
    BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ ν)|) := by
  obtain ⟨M, hM⟩ := bddAbove_abs_modalEigenvalue hκ hτ hψ
  refine HilbertBasis.bddAbove_abs_of_forall_le (C := (max M 0) ^ ν) fun n ↦ ?_
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) ν)]
  exact Real.rpow_le_rpow (abs_nonneg _) ((hM ⟨n, rfl⟩).trans (le_max_left M 0)) hν

/-- Fractional power $|\mathbb{T}|^\nu : L^2(\Omega) \to_L L^2(\Omega)$ acting diagonally by
$|\mu_n|^\nu$ whenever $(|\mu_n|^\nu)_{n \in \mathbb{N}}$ is bounded. -/
noncomputable def absForwardOpPow
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ ν : ℝ)
    (hbddν : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ ν)|)) :
    L2Space Ω →L[ℝ] L2Space Ω :=
  basis.diagonalCLM (fun n ↦ |modalEigenvalue κ ψ τ n| ^ ν) hbddν

/-- Definitional expansion of `absForwardOpPow`. -/
theorem absForwardOpPow_def
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ ν : ℝ)
    (hbddν : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ ν)|)) :
    absForwardOpPow basis κ ψ τ ν hbddν =
      basis.diagonalCLM (fun n ↦ |modalEigenvalue κ ψ τ n| ^ ν) hbddν :=
  rfl

/-- Modal coordinate formula for `absForwardOpPow`:
$\langle \varphi_n, |\mathbb{T}|^\nu \varphi \rangle =
|\mu_n|^\nu \langle \varphi_n, \varphi \rangle$. -/
@[simp, grind =]
theorem repr_absForwardOpPow
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ ν : ℝ)
    (hbddν : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ ν)|))
    (φ : L2Space Ω) (n : ℕ) :
    basis.repr (absForwardOpPow basis κ ψ τ ν hbddν φ) n =
      |modalEigenvalue κ ψ τ n| ^ ν * basis.repr φ n := by
  rw [absForwardOpPow_def, HilbertBasis.repr_diagonalCLM_apply]

/-- Eigenbasis action $|\mathbb{T}|^\nu \varphi_n = |\mu_n|^\nu \varphi_n$. -/
@[simp, grind =]
theorem absForwardOpPow_basis
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ ν : ℝ)
    (hbddν : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ ν)|)) (n : ℕ) :
    absForwardOpPow basis κ ψ τ ν hbddν (basis n) =
      (|modalEigenvalue κ ψ τ n| ^ ν) • basis n := by
  rw [absForwardOpPow_def, HilbertBasis.diagonalCLM_basis]

/-- Self-adjointness of $|\mathbb{T}|^\nu$ on $L^2(\Omega)$. -/
theorem isSelfAdjoint_absForwardOpPow
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ ν : ℝ)
    (hbddν : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ ν)|)) :
    IsSelfAdjoint (absForwardOpPow basis κ ψ τ ν hbddν) :=
  basis.isSelfAdjoint_diagonalCLM _ hbddν

/-- Transport of `absForwardOpPow` along an exponent equality $\nu_1 = \nu_2$. -/
theorem absForwardOpPow_eq_of_eq
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ : ℝ)
    {ν₁ ν₂ : ℝ} (hν : ν₁ = ν₂)
    (hbdd₁ : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ ν₁)|))
    (hbdd₂ : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ ν₂)|)) :
    absForwardOpPow basis κ ψ τ ν₁ hbdd₁ = absForwardOpPow basis κ ψ τ ν₂ hbdd₂ := by
  subst hν; rfl

/-- Identification $|\mathbb{T}|^2 = \mathbb{T}^2$. -/
theorem absForwardOpPow_two_eq
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ : ℝ)
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|))
    (hbdd2 : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ (2 : ℝ))|)) :
    absForwardOpPow basis κ ψ τ 2 hbdd2 =
      (forwardOp basis κ ψ τ hbdd).comp (forwardOp basis κ ψ τ hbdd) := by
  apply ContinuousLinearMap.ext; intro φ
  apply basis.repr.injective; ext n
  rw [ContinuousLinearMap.comp_apply, repr_absForwardOpPow, repr_forwardOp, repr_forwardOp,
    Real.rpow_two, sq_abs]
  ring

/-- Identification $\mathbb{T}^* \mathbb{T} = |\mathbb{T}|^2$. -/
theorem adjoint_comp_forwardOp_eq
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ : ℝ)
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|))
    (hbdd2 : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ (2 : ℝ))|)) :
    (ContinuousLinearMap.adjoint (forwardOp basis κ ψ τ hbdd)).comp
        (forwardOp basis κ ψ τ hbdd) =
      absForwardOpPow basis κ ψ τ 2 hbdd2 := by
  rw [(isSelfAdjoint_forwardOp basis κ ψ τ hbdd).adjoint_eq, absForwardOpPow_two_eq]

/-- Square-root identity $|\mathbb{T}| \circ |\mathbb{T}| = |\mathbb{T}|^2$. -/
theorem absForwardOpPow_one_comp_self
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ : ℝ)
    (hbdd1 : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ (1 : ℝ))|))
    (hbdd2 : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ (2 : ℝ))|)) :
    (absForwardOpPow basis κ ψ τ 1 hbdd1).comp (absForwardOpPow basis κ ψ τ 1 hbdd1) =
      absForwardOpPow basis κ ψ τ 2 hbdd2 := by
  apply ContinuousLinearMap.ext; intro φ
  apply basis.repr.injective; ext n
  simp only [ContinuousLinearMap.comp_apply, repr_absForwardOpPow, Real.rpow_one, Real.rpow_two]
  ring

/-- Semigroup composition law $|\mathbb{T}|^{\nu_1} \circ |\mathbb{T}|^{\nu_2} =
|\mathbb{T}|^{\nu_1 + \nu_2}$ for $\nu_1, \nu_2 > 0$. -/
theorem absForwardOpPow_comp
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ ν₁ ν₂ : ℝ)
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hbdd₁ : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ ν₁)|))
    (hbdd₂ : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ ν₂)|))
    (hbdd₁₂ : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ (ν₁ + ν₂))|)) :
    (absForwardOpPow basis κ ψ τ ν₁ hbdd₁).comp (absForwardOpPow basis κ ψ τ ν₂ hbdd₂) =
      absForwardOpPow basis κ ψ τ (ν₁ + ν₂) hbdd₁₂ := by
  apply ContinuousLinearMap.ext; intro φ
  apply basis.repr.injective; ext n
  rw [ContinuousLinearMap.comp_apply, repr_absForwardOpPow, repr_absForwardOpPow,
    repr_absForwardOpPow, ← mul_assoc,
    ← Real.rpow_add' (abs_nonneg _) (by positivity : ν₁ + ν₂ ≠ 0)]

/-- Spectral power identity $|\mathbb{T}|^2 \circ |\mathbb{T}|^p = |\mathbb{T}|^{p + 2}$
corresponding to $|\mathbb{T}|^2 \varphi(|\mathbb{T}|^2) = |\mathbb{T}|^{p + 2}$ for $p > 0$. -/
theorem absForwardOpPow_two_comp_rpow
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ p : ℝ) (hp : 0 < p)
    (hbdd2 : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ (2 : ℝ))|))
    (hbddp : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ p)|))
    (hbdd2p : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ (p + 2))|)) :
    (absForwardOpPow basis κ ψ τ 2 hbdd2).comp (absForwardOpPow basis κ ψ τ p hbddp) =
      absForwardOpPow basis κ ψ τ (p + 2) hbdd2p := by
  have hbdd2p' : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ (2 + p))|) := by
    simpa only [add_comm 2 p] using hbdd2p
  rw [absForwardOpPow_comp basis κ ψ τ 2 p two_pos hp hbdd2 hbddp hbdd2p']
  exact absForwardOpPow_eq_of_eq basis κ ψ τ (add_comm 2 p) hbdd2p' hbdd2p

/-- Domain $\mathcal{D}_\nu = \{\varphi \in L^2(\Omega) :
\sum_{n=0}^\infty |\mu_n|^{-2\nu} |\langle \varphi, \varphi_n \rangle|^2 < \infty\}$
of the unbounded inverse fractional operator $|\mathbb{T}|^{-\nu}$. -/
noncomputable def spectralDom
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ ν : ℝ) :
    Submodule ℝ (L2Space Ω) :=
  basis.hilbertScaleSubmodule (fun n ↦ |modalEigenvalue κ ψ τ n|⁻¹) ν

/-- Definitional expansion of `spectralDom`. -/
theorem spectralDom_def
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ ν : ℝ) :
    spectralDom basis κ ψ τ ν =
      basis.hilbertScaleSubmodule (fun n ↦ |modalEigenvalue κ ψ τ n|⁻¹) ν :=
  rfl

/-- Membership characterization for `spectralDom`: when $\mu_n \ne 0$ for all $n$,
$\varphi \in \mathcal{D}_\nu$ iff
$\sum_{n=0}^\infty |\mu_n|^{-2\nu} \langle \varphi, \varphi_n \rangle^2 < \infty$. -/
@[simp, grind =]
theorem mem_spectralDom_iff
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ ν : ℝ}
    (hμne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0) (φ : L2Space Ω) :
    φ ∈ spectralDom basis κ ψ τ ν ↔
      Summable fun n ↦ |modalEigenvalue κ ψ τ n| ^ (-2 * ν) * (basis.repr φ n) ^ 2 := by
  rw [spectralDom_def, HilbertBasis.mem_hilbertScaleSubmodule, HilbertBasis.memHilbertScale_def]
  refine summable_congr fun n ↦ ?_
  have hpos : 0 < |modalEigenvalue κ ψ τ n| := abs_pos.mpr (hμne n)
  rw [Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, ← neg_mul]

/-- Characterization $\mathcal{D}_\nu = \mathrm{ran}(|\mathbb{T}|^\nu)$ whenever $\mu_n \ne 0$
for all $n$ and $(|\mu_n|^\nu)_{n \in \mathbb{N}}$ is bounded. -/
theorem mem_spectralDom_iff_mem_range_absForwardOpPow
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ ν : ℝ}
    (hμne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0)
    (hbddν : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ ν)|)) (φ : L2Space Ω) :
    φ ∈ spectralDom basis κ ψ τ ν ↔
      φ ∈ LinearMap.range
        (absForwardOpPow basis κ ψ τ ν hbddν : L2Space Ω →ₗ[ℝ] L2Space Ω) := by
  rw [mem_spectralDom_iff basis hμne]
  constructor
  · intro hsum
    have hmem : Memℓp (fun n ↦ |modalEigenvalue κ ψ τ n| ^ (-ν) * basis.repr φ n) 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      refine hsum.congr fun n ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow]
      rw [← Real.rpow_two (|modalEigenvalue κ ψ τ n| ^ (-ν)), ← Real.rpow_mul (abs_nonneg _),
        show -ν * 2 = -2 * ν by ring]
    let g : L2Space Ω :=
      basis.repr.symm ⟨fun n ↦ |modalEigenvalue κ ψ τ n| ^ (-ν) * basis.repr φ n, hmem⟩
    refine ⟨g, ?_⟩
    change absForwardOpPow basis κ ψ τ ν hbddν g = φ
    apply basis.repr.injective; ext n
    rw [repr_absForwardOpPow]
    have hg_n : basis.repr g n = |modalEigenvalue κ ψ τ n| ^ (-ν) * basis.repr φ n := by
      simp [g]
    have hpos : 0 < |modalEigenvalue κ ψ τ n| := abs_pos.mpr (hμne n)
    rw [hg_n, ← mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]
  · rintro ⟨g, hg⟩
    have hg' : absForwardOpPow basis κ ψ τ ν hbddν g = φ := hg
    have hsum_g : Summable fun n ↦ (basis.repr g n) ^ 2 := by
      simpa only [basis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
        basis.summable_norm_sq_inner g
    refine hsum_g.congr fun n ↦ ?_
    have hcoord := congrArg (fun x : L2Space Ω ↦ basis.repr x n) hg'
    rw [repr_absForwardOpPow] at hcoord
    have hpos : 0 < |modalEigenvalue κ ψ τ n| := abs_pos.mpr (hμne n)
    rw [← hcoord, mul_pow, ← mul_assoc, ← Real.rpow_two (|modalEigenvalue κ ψ τ n| ^ ν),
      ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos,
      show -2 * ν + ν * 2 = 0 by ring, Real.rpow_zero, one_mul]

/-- Square-summability of the rescaled modal coefficients
$|\mu_n|^{-\nu} \langle \varphi_n, \varphi \rangle$ for $\varphi \in \mathcal{D}_\nu$. -/
theorem memℓp_absForwardOpNegPow
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ ν : ℝ}
    (hμne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0) (φ : spectralDom basis κ ψ τ ν) :
    Memℓp (fun n ↦ |modalEigenvalue κ ψ τ n| ^ (-ν) * basis.repr φ.1 n) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hsum := (mem_spectralDom_iff basis hμne φ.1).mp φ.2
  refine hsum.congr fun n ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [← Real.rpow_two (|modalEigenvalue κ ψ τ n| ^ (-ν)), ← Real.rpow_mul (abs_nonneg _),
    show -ν * 2 = -2 * ν by ring]

/-- Unbounded inverse operator
$|\mathbb{T}|^{-\nu} : \mathcal{D}_\nu \to L^2(\Omega)$ given by
$|\mathbb{T}|^{-\nu} \varphi = \sum_{n=0}^\infty |\mu_n|^{-\nu}
\langle \varphi, \varphi_n \rangle \varphi_n$. -/
noncomputable def absForwardOpNegPow
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ ν : ℝ)
    (hμne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0) :
    spectralDom basis κ ψ τ ν →ₗ[ℝ] L2Space Ω where
  toFun φ :=
    basis.repr.symm
      ⟨fun n ↦ |modalEigenvalue κ ψ τ n| ^ (-ν) * basis.repr φ.1 n,
        memℓp_absForwardOpNegPow basis hμne φ⟩
  map_add' φ₁ φ₂ := by
    apply basis.repr.injective; ext n
    simp only [LinearIsometryEquiv.apply_symm_apply, Submodule.coe_add, map_add, lp.coeFn_add,
      Pi.add_apply]
    ring
  map_smul' r φ := by
    apply basis.repr.injective; ext n
    simp only [LinearIsometryEquiv.apply_symm_apply, SetLike.val_smul, map_smul, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Modal coordinate formula for `absForwardOpNegPow`:
$\langle \varphi_n, |\mathbb{T}|^{-\nu} \varphi \rangle =
|\mu_n|^{-\nu} \langle \varphi_n, \varphi \rangle$. -/
@[simp, grind =]
theorem repr_absForwardOpNegPow
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ ν : ℝ)
    (hμne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0)
    (φ : spectralDom basis κ ψ τ ν) (n : ℕ) :
    basis.repr (absForwardOpNegPow basis κ ψ τ ν hμne φ) n =
      |modalEigenvalue κ ψ τ n| ^ (-ν) * basis.repr φ.1 n := by
  change basis.repr (basis.repr.symm
    ⟨fun k ↦ |modalEigenvalue κ ψ τ k| ^ (-ν) * basis.repr φ.1 k,
      memℓp_absForwardOpNegPow basis hμne φ⟩) n = _
  simp only [LinearIsometryEquiv.apply_symm_apply]

/-- Norm identity $\|\,|\mathbb{T}|^{-\nu} \varphi\,\|_{L^2(\Omega)} =
\|\varphi\|_{\mathbb{H}_\nu(|\mu_\cdot|^{-1})}$. -/
theorem norm_absForwardOpNegPow
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ ν : ℝ)
    (hμne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0) (φ : spectralDom basis κ ψ τ ν) :
    ‖absForwardOpNegPow basis κ ψ τ ν hμne φ‖ =
      basis.hilbertScaleNorm (fun n ↦ |modalEigenvalue κ ψ τ n|⁻¹) ν φ.1 := by
  have hsq : ‖absForwardOpNegPow basis κ ψ τ ν hμne φ‖ ^ 2 =
      (basis.hilbertScaleNorm (fun n ↦ |modalEigenvalue κ ψ τ n|⁻¹) ν φ.1) ^ 2 := by
    rw [← basis.tsum_norm_sq_inner,
      basis.hilbertScaleNorm_sq (fun n ↦ inv_nonneg.mpr (abs_nonneg _)) ν φ.1]
    refine tsum_congr fun n ↦ ?_
    have hpos : 0 < |modalEigenvalue κ ψ τ n| := abs_pos.mpr (hμne n)
    rw [← basis.repr_apply_apply, repr_absForwardOpNegPow, Real.norm_eq_abs, sq_abs, mul_pow,
      ← Real.rpow_two (|modalEigenvalue κ ψ τ n| ^ (-ν)), ← Real.rpow_mul hpos.le,
      Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, show -ν * 2 = -(2 * ν) by ring]
  exact (pow_left_inj₀ (norm_nonneg _)
    (basis.hilbertScaleNorm_nonneg (fun n ↦ |modalEigenvalue κ ψ τ n|⁻¹) ν φ.1)
    two_ne_zero).mp hsq

/-- Right-inverse identity $|\mathbb{T}|^\nu (|\mathbb{T}|^{-\nu} \varphi) = \varphi$
for $\varphi \in \mathcal{D}_\nu$. -/
theorem absForwardOpPow_absForwardOpNegPow
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ ν : ℝ}
    (hμne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0)
    (hbddν : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ ν)|))
    (φ : spectralDom basis κ ψ τ ν) :
    absForwardOpPow basis κ ψ τ ν hbddν (absForwardOpNegPow basis κ ψ τ ν hμne φ) = φ.1 := by
  apply basis.repr.injective; ext n
  rw [repr_absForwardOpPow, repr_absForwardOpNegPow, ← mul_assoc,
    ← Real.rpow_add (abs_pos.mpr (hμne n)), add_neg_cancel, Real.rpow_zero, one_mul]

/-- Left-inverse identity $|\mathbb{T}|^{-\nu} (|\mathbb{T}|^\nu g) = g$ for $g \in L^2(\Omega)$.
-/
theorem absForwardOpNegPow_absForwardOpPow
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ ν : ℝ}
    (hμne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0)
    (hbddν : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ ν)|)) (g : L2Space Ω) :
    absForwardOpNegPow basis κ ψ τ ν hμne
        ⟨absForwardOpPow basis κ ψ τ ν hbddν g,
          (mem_spectralDom_iff_mem_range_absForwardOpPow basis hμne hbddν _).mpr ⟨g, rfl⟩⟩ = g := by
  apply basis.repr.injective; ext n
  rw [repr_absForwardOpNegPow, repr_absForwardOpPow, ← mul_assoc,
    ← Real.rpow_add (abs_pos.mpr (hμne n)), neg_add_cancel, Real.rpow_zero, one_mul]

/-- Operator-range description of the spectral source ellipsoid:
$M_{r, p} = \{g \in L^2(\Omega) : g = |\mathbb{T}|^{p/2} \tilde{g},\,
\|\tilde{g}\|_{L^2(\Omega)} \le r\}$. -/
theorem spectralSourceSet_eq_image_absForwardOpPow
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ r p : ℝ}
    (hμne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0)
    (hbdd : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ (p / 2))|)) (g : L2Space Ω) :
    g ∈ basis.spectralSourceSet (modalEigenvalue κ ψ τ) r p ↔
      ∃ gTilde : L2Space Ω, ‖gTilde‖ ≤ r ∧
        g = absForwardOpPow basis κ ψ τ (p / 2) hbdd gTilde := by
  rw [HilbertBasis.spectralSourceSet_eq_range basis hμne]
  constructor
  · rintro ⟨v, hv, hcoord⟩
    refine ⟨v, hv, basis.repr.injective ?_⟩
    ext n; rw [repr_absForwardOpPow, hcoord n]
  · rintro ⟨gTilde, hgTilde, rfl⟩
    exact ⟨gTilde, hgTilde, fun n ↦ repr_absForwardOpPow basis κ ψ τ (p / 2) hbdd gTilde n⟩

/-- Domain-norm description of the spectral source ellipsoid:
$M_{r, p} = \{g \in \mathcal{D}_{p/2} : \||\mathbb{T}|^{-p/2} g\|_{L^2(\Omega)} \le r\}$. -/
theorem spectralSourceSet_eq_spectralDom
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ r p : ℝ}
    (hμne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0) (g : L2Space Ω) :
    g ∈ basis.spectralSourceSet (modalEigenvalue κ ψ τ) r p ↔
      ∃ hg : g ∈ spectralDom basis κ ψ τ (p / 2),
        ‖absForwardOpNegPow basis κ ψ τ (p / 2) hμne ⟨g, hg⟩‖ ≤ r := by
  rw [HilbertBasis.spectralSourceSet_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hmem, hnorm⟩
    have hg : g ∈ spectralDom basis κ ψ τ (p / 2) := hmem
    exact ⟨hg, (norm_absForwardOpNegPow basis κ ψ τ (p / 2) hμne ⟨g, hg⟩).trans_le hnorm⟩
  · rintro ⟨hg, hnorm⟩
    exact ⟨hg, (norm_absForwardOpNegPow basis κ ψ τ (p / 2) hμne ⟨g, hg⟩).symm.trans_le hnorm⟩

/-- Two-sided reciprocal modal eigenvalue inequality:
$\frac{\kappa_n^2}{\|\psi\|_\infty} \le \frac{1}{|\mu_n|} \le \frac{\kappa_n^2}{C}$. -/
theorem inv_abs_modalEigenvalue_between
    {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n) {ψ : ℝ → ℝ} {τ C : ℝ}
    (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) :
    0 < psiSupNorm ψ τ ∧
      ∀ n, (κ n) ^ 2 / psiSupNorm ψ τ ≤ (|modalEigenvalue κ ψ τ n|)⁻¹ ∧
        (|modalEigenvalue κ ψ τ n|)⁻¹ ≤ (κ n) ^ 2 / C := by
  have hpsi_pos : 0 < psiSupNorm ψ τ := psiSupNorm_pos_of_lower hτ hψ (hκ 0) hC_pos (hC 0)
  refine ⟨hpsi_pos, fun n ↦ ?_⟩
  have hκn : 0 < κ n := hκ n
  have hμ_low : C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n| := hC n
  have hμ_high : |modalEigenvalue κ ψ τ n| ≤ psiSupNorm ψ τ / (κ n) ^ 2 :=
    abs_modalEigenvalue_le hκn hτ hψ
  have hμ_pos : 0 < |modalEigenvalue κ ψ τ n| :=
    lt_of_lt_of_le (div_pos hC_pos (sq_pos_of_pos hκn)) hμ_low
  constructor
  · have h1 := inv_anti₀ hμ_pos hμ_high
    rwa [inv_div] at h1
  · have h2 := inv_anti₀ (div_pos hC_pos (sq_pos_of_pos hκn)) hμ_low
    rwa [inv_div] at h2

/-- Two-sided power-weighted reciprocal eigenvalue inequality: for $p \ge 0$,
$\frac{\kappa_n^{2p}}{\|\psi\|_\infty^p} \le \frac{1}{|\mu_n|^p} \le \frac{\kappa_n^{2p}}{C^p}$.
-/
theorem inv_abs_modalEigenvalue_rpow_between
    {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n) {ψ : ℝ → ℝ} {τ C p : ℝ}
    (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) (hp : 0 ≤ p) (n : ℕ) :
    (κ n) ^ (2 * p) / (psiSupNorm ψ τ) ^ p ≤ ((|modalEigenvalue κ ψ τ n|) ^ p)⁻¹ ∧
      ((|modalEigenvalue κ ψ τ n|) ^ p)⁻¹ ≤ (κ n) ^ (2 * p) / C ^ p := by
  obtain ⟨hpsi_pos, hbet⟩ := inv_abs_modalEigenvalue_between hκ hτ hψ hC_pos hC
  obtain ⟨hlow, hhigh⟩ := hbet n
  have hκn : 0 < κ n := hκ n
  have hμ_pos : 0 < |modalEigenvalue κ ψ τ n| :=
    lt_of_lt_of_le (div_pos hC_pos (sq_pos_of_pos hκn)) (hC n)
  have hinv_rpow : ((|modalEigenvalue κ ψ τ n|)⁻¹) ^ p = ((|modalEigenvalue κ ψ τ n|) ^ p)⁻¹ :=
    Real.inv_rpow hμ_pos.le p
  have hκ_rpow : ((κ n) ^ 2) ^ p = (κ n) ^ (2 * p) := by
    rw [← Real.rpow_natCast (κ n) 2, ← Real.rpow_mul hκn.le, Nat.cast_ofNat]
  refine ⟨?_, ?_⟩
  · have h1 := Real.rpow_le_rpow (div_nonneg (sq_nonneg _) hpsi_pos.le) hlow hp
    rwa [Real.div_rpow (sq_nonneg _) hpsi_pos.le, hκ_rpow, hinv_rpow] at h1
  · have h2 := Real.rpow_le_rpow (inv_nonneg.mpr hμ_pos.le) hhigh hp
    rwa [Real.div_rpow (sq_nonneg _) hC_pos.le, hκ_rpow, hinv_rpow] at h2

/-- Embedding $S_{\varrho, p} \subseteq M_{r_1, p}$ with $r_1 = C^{-p/2} \varrho$. -/
theorem sourceSet_subset_spectralSourceSet
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    {ψ : ℝ → ℝ} {τ ϱ p C : ℝ} (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hp : 0 ≤ p) (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) :
    sourceSet basis κ ϱ p ⊆
      basis.spectralSourceSet (modalEigenvalue κ ψ τ) (C ^ (-(p / 2)) * ϱ) p := by
  intro f hf
  rw [mem_sourceSet_iff, HilbertBasis.memHilbertScale_def] at hf
  rw [HilbertBasis.spectralSourceSet_def, Set.mem_ofPred_eq, HilbertBasis.memHilbertScale_def]
  have hbound : ∀ n, ((|modalEigenvalue κ ψ τ n|⁻¹) ^ (2 * (p / 2))) * (basis.repr f n) ^ 2 ≤
      C ^ (-p) * ((κ n) ^ (2 * p) * (basis.repr f n) ^ 2) := fun n ↦ by
    have hμ_pos : 0 < |modalEigenvalue κ ψ τ n| :=
      lt_of_lt_of_le (div_pos hC_pos (sq_pos_of_pos (hκ n))) (hC n)
    have hle := (inv_abs_modalEigenvalue_rpow_between hκ hτ hψ hC_pos hC hp n).2
    rw [show 2 * (p / 2) = p by ring, Real.inv_rpow hμ_pos.le]
    calc (|modalEigenvalue κ ψ τ n| ^ p)⁻¹ * (basis.repr f n) ^ 2
        ≤ ((κ n) ^ (2 * p) / C ^ p) * (basis.repr f n) ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = C ^ (-p) * ((κ n) ^ (2 * p) * (basis.repr f n) ^ 2) := by
          rw [Real.rpow_neg hC_pos.le, div_eq_mul_inv]; ring
  have hsum : Summable fun n ↦
      (|modalEigenvalue κ ψ τ n|⁻¹) ^ (2 * (p / 2)) * (basis.repr f n) ^ 2 :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr
      (abs_nonneg _)) _) (sq_nonneg _)) hbound (hf.1.mul_left (C ^ (-p)))
  refine ⟨hsum, ?_⟩
  have hsq : (basis.hilbertScaleNorm (fun n ↦ |modalEigenvalue κ ψ τ n|⁻¹) (p / 2) f) ^ 2 ≤
      (C ^ (-(p / 2)) * ϱ) ^ 2 := by
    rw [basis.hilbertScaleNorm_sq (fun n ↦ inv_nonneg.mpr (abs_nonneg _)) (p / 2) f]
    calc ∑' n, (|modalEigenvalue κ ψ τ n|⁻¹) ^ (2 * (p / 2)) * (basis.repr f n) ^ 2
        ≤ ∑' n, C ^ (-p) * ((κ n) ^ (2 * p) * (basis.repr f n) ^ 2) :=
          hsum.tsum_le_tsum hbound (hf.1.mul_left _)
      _ = C ^ (-p) * (basis.hilbertScaleNorm κ p f) ^ 2 := by
          rw [tsum_mul_left, basis.hilbertScaleNorm_sq (fun n ↦ (hκ n).le) p f]
      _ ≤ C ^ (-p) * ϱ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (basis.hilbertScaleNorm_nonneg κ p f) hf.2 2)
            (Real.rpow_nonneg hC_pos.le _)
      _ = (C ^ (-(p / 2)) * ϱ) ^ 2 := by
          rw [mul_pow, ← Real.rpow_two (C ^ (-(p / 2))), ← Real.rpow_mul hC_pos.le,
            show -(p / 2) * 2 = -p by ring]
  have hϱ_nn : 0 ≤ ϱ := (basis.hilbertScaleNorm_nonneg κ p f).trans hf.2
  exact (pow_le_pow_iff_left₀
    (basis.hilbertScaleNorm_nonneg (fun n ↦ |modalEigenvalue κ ψ τ n|⁻¹) (p / 2) f)
    (mul_nonneg (Real.rpow_nonneg hC_pos.le (-(p / 2))) hϱ_nn) two_ne_zero).mp hsq

/-- Embedding $M_{r_2, p} \subseteq S_{\varrho, p}$ with $r_2 = \|\psi\|_\infty^{-p/2} \varrho$. -/
theorem spectralSourceSet_subset_sourceSet
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    {ψ : ℝ → ℝ} {τ ϱ p C : ℝ} (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hp : 0 ≤ p) (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) :
    basis.spectralSourceSet (modalEigenvalue κ ψ τ) ((psiSupNorm ψ τ) ^ (-(p / 2)) * ϱ) p ⊆
      sourceSet basis κ ϱ p := by
  have hpsi_pos : 0 < psiSupNorm ψ τ := psiSupNorm_pos_of_lower hτ hψ (hκ 0) hC_pos (hC 0)
  intro f hf
  rw [HilbertBasis.spectralSourceSet_def, Set.mem_ofPred_eq,
    HilbertBasis.memHilbertScale_def] at hf
  rw [mem_sourceSet_iff, HilbertBasis.memHilbertScale_def]
  have hbound : ∀ n, (κ n) ^ (2 * p) * (basis.repr f n) ^ 2 ≤
      (psiSupNorm ψ τ) ^ p *
        ((|modalEigenvalue κ ψ τ n|⁻¹) ^ (2 * (p / 2)) * (basis.repr f n) ^ 2) := fun n ↦ by
    have hμ_pos : 0 < |modalEigenvalue κ ψ τ n| :=
      lt_of_lt_of_le (div_pos hC_pos (sq_pos_of_pos (hκ n))) (hC n)
    have hle := (inv_abs_modalEigenvalue_rpow_between hκ hτ hψ hC_pos hC hp n).1
    have hmul : (κ n) ^ (2 * p) ≤
        (psiSupNorm ψ τ) ^ p * ((|modalEigenvalue κ ψ τ n| ^ p)⁻¹) := by
      have h1 := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hpsi_pos.le p)
      rwa [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hpsi_pos p).ne'] at h1
    rw [show 2 * (p / 2) = p by ring, Real.inv_rpow hμ_pos.le]
    calc (κ n) ^ (2 * p) * (basis.repr f n) ^ 2
        ≤ ((psiSupNorm ψ τ) ^ p * (|modalEigenvalue κ ψ τ n| ^ p)⁻¹) * (basis.repr f n) ^ 2 :=
          mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
      _ = (psiSupNorm ψ τ) ^ p *
            ((|modalEigenvalue κ ψ τ n| ^ p)⁻¹ * (basis.repr f n) ^ 2) := by ring
  have hsum : Summable fun n ↦ (κ n) ^ (2 * p) * (basis.repr f n) ^ 2 :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Real.rpow_nonneg (hκ n).le _) (sq_nonneg _))
      hbound (hf.1.mul_left ((psiSupNorm ψ τ) ^ p))
  refine ⟨hsum, ?_⟩
  have hr₂_nn : 0 ≤ (psiSupNorm ψ τ) ^ (-(p / 2)) * ϱ :=
    (basis.hilbertScaleNorm_nonneg (fun n ↦ |modalEigenvalue κ ψ τ n|⁻¹) (p / 2) f).trans hf.2
  have hϱ_nn : 0 ≤ ϱ :=
    nonneg_of_mul_nonneg_right hr₂_nn (Real.rpow_pos_of_pos hpsi_pos _)
  have hsq : (basis.hilbertScaleNorm κ p f) ^ 2 ≤ ϱ ^ 2 := by
    rw [basis.hilbertScaleNorm_sq (fun n ↦ (hκ n).le) p f]
    calc ∑' n, (κ n) ^ (2 * p) * (basis.repr f n) ^ 2
        ≤ ∑' n, (psiSupNorm ψ τ) ^ p *
            ((|modalEigenvalue κ ψ τ n|⁻¹) ^ (2 * (p / 2)) * (basis.repr f n) ^ 2) :=
          hsum.tsum_le_tsum hbound (hf.1.mul_left _)
      _ = (psiSupNorm ψ τ) ^ p *
            (basis.hilbertScaleNorm (fun n ↦ |modalEigenvalue κ ψ τ n|⁻¹) (p / 2) f) ^ 2 := by
          rw [tsum_mul_left,
            basis.hilbertScaleNorm_sq (fun n ↦ inv_nonneg.mpr (abs_nonneg _)) (p / 2) f]
      _ ≤ (psiSupNorm ψ τ) ^ p * ((psiSupNorm ψ τ) ^ (-(p / 2)) * ϱ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (basis.hilbertScaleNorm_nonneg _ _ _) hf.2 2)
            (Real.rpow_nonneg hpsi_pos.le _)
      _ = ϱ ^ 2 := by
          rw [mul_pow, ← Real.rpow_two ((psiSupNorm ψ τ) ^ (-(p / 2))),
            ← Real.rpow_mul hpsi_pos.le, show -(p / 2) * 2 = -p by ring, ← mul_assoc,
            ← Real.rpow_add hpsi_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  exact (pow_le_pow_iff_left₀ (basis.hilbertScaleNorm_nonneg κ p f) hϱ_nn two_ne_zero).mp hsq

/-- Every source set $S_{\varrho, p}$ with $p \ge 0$ is uniformly norm-bounded in $L^2(\Omega)$. -/
theorem bddAbove_norm_sourceSet
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ0 : 0 < κ 0) (hmono : Monotone κ)
    (ϱ : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ∃ K : ℝ, ∀ g ∈ sourceSet basis κ ϱ p, ‖g‖ ≤ K := by
  refine ⟨(κ 0) ^ (-p) * ϱ, fun g hg ↦ ?_⟩
  rw [mem_sourceSet_iff] at hg
  have hnorm := basis.norm_le_mul_hilbertScaleNorm hκ0 (fun n ↦ hmono (Nat.zero_le n)) hp hg.1
  exact hnorm.trans (mul_le_mul_of_nonneg_left hg.2 (Real.rpow_nonneg hκ0.le (-p)))

end FractionalPowersAndSource

/-! ### 2. Modulus of Continuity, Repaired Theorem 5.1, and Errata Counterexamples -/

section ModulusAndMinmax

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma two_mul_half_rpow_eq {r p δ : ℝ} (hp : 0 < p) (hδ : 0 ≤ δ) :
    2 * (r ^ (2 / (p + 2)) * (δ / 2) ^ (p / (p + 2))) =
      2 ^ (2 / (p + 2)) * r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
  rw [Real.div_rpow hδ (by norm_num : (0 : ℝ) ≤ 2)]
  have hpow2 : (2 : ℝ) * (r ^ (2 / (p + 2)) * (δ ^ (p / (p + 2)) / (2 : ℝ) ^ (p / (p + 2)))) =
      ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(p / (p + 2)))) * r ^ (2 / (p + 2)) *
        δ ^ (p / (p + 2)) := by
    rw [Real.rpow_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]; ring
  rw [hpow2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    show 1 + -(p / (p + 2)) = 2 / (p + 2) by field_simp [show p + 2 ≠ 0 by linarith]; ring]

private lemma rpow_half_add_two_mul_sq {x p : ℝ} :
    (|x| ^ ((p + 2) / 2)) ^ 2 = |x| ^ (p + 2) := by
  rw [← Real.rpow_two (|x| ^ ((p + 2) / 2)), ← Real.rpow_mul (abs_nonneg _),
    div_mul_cancel₀ _ two_ne_zero]

private lemma norm_sq_two_modes {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) {k : ℕ} (hk : k ≠ 0) (a c : ℝ) :
    ‖a • b 0 + c • b k‖ ^ 2 = a ^ 2 + c ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, b.orthonormal.1 0, b.orthonormal.1 k, mul_one,
    mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left,
    inner_smul_right, b.orthonormal.2 hk.symm, mul_zero, mul_zero, mul_zero, add_zero]

private lemma rpow_p_add_two_factor {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) :
    (a ^ ((p + 2) / 2)) ^ (p / (p + 2)) = a ^ (p / 2) := by
  rw [← Real.rpow_mul ha, show (p + 2) / 2 * (p / (p + 2)) = p / 2 by
    field_simp [show p + 2 ≠ 0 by linarith]]

/-- Universal lower bound on worst-case reconstruction error, guarded by boundedness of the
reconstruction error set on $S_{\varrho, p}$. -/
theorem half_modulusOfContinuity_two_mul_sourceSet_le_worstCaseError
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ : ℝ)
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|))
    (R : L2Space Ω → L2Space Ω) (δ ϱ p : ℝ)
    (hbddErr : BddAbove {r : ℝ | ∃ f ∈ sourceSet basis κ ϱ p,
      ∃ hNoisy : L2Space Ω, ‖forwardOp basis κ ψ τ hbdd f - hNoisy‖ ≤ δ ∧
        r = ‖R hNoisy - f‖}) :
    (1 / 2 : ℝ) * (forwardOp basis κ ψ τ hbdd).modulusOfContinuity (2 * δ)
        (sourceSet basis κ ϱ p) ≤
      (forwardOp basis κ ψ τ hbdd).worstCaseError R δ (sourceSet basis κ ϱ p) :=
  (forwardOp basis κ ψ τ hbdd).half_modulusOfContinuity_two_mul_le_worstCaseError R δ
    (sourceSet basis κ ϱ p) hbddErr

/-- Universal lower bound on worst-case reconstruction error without any boundedness hypothesis on
$R$: any method $R$ with uniform error bound $B$ on $S_{\varrho, p}$ satisfies
$\frac{1}{2} \omega(2\delta, S_{\varrho, p}) \le B$. -/
theorem half_modulusOfContinuity_two_mul_sourceSet_le_of_errBound
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ : ℝ)
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|))
    (R : L2Space Ω → L2Space Ω) {δ ϱ p B : ℝ} (hδ : 0 ≤ δ) (hϱ : 0 ≤ ϱ)
    (hB : ∀ f ∈ sourceSet basis κ ϱ p, ∀ hNoisy : L2Space Ω,
      ‖forwardOp basis κ ψ τ hbdd f - hNoisy‖ ≤ δ → ‖R hNoisy - f‖ ≤ B) :
    (1 / 2 : ℝ) * (forwardOp basis κ ψ τ hbdd).modulusOfContinuity (2 * δ)
        (sourceSet basis κ ϱ p) ≤ B :=
  (forwardOp basis κ ψ τ hbdd).half_modulusOfContinuity_two_mul_le_of_errBound R δ
    (sourceSet basis κ ϱ p) ⟨0, zero_mem_sourceSet basis κ hϱ p⟩ hδ B hB

/-- Monotonicity of $\omega(\cdot, S_{\varrho, p})$ in the noise level. -/
theorem modulusOfContinuity_sourceSet_mono_delta
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ0 : 0 < κ 0) (hmono : Monotone κ)
    (ψ : ℝ → ℝ) (τ : ℝ) (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|))
    (ϱ : ℝ) {p δ₁ δ₂ : ℝ} (hp : 0 ≤ p) (hδ : δ₁ ≤ δ₂) :
    (forwardOp basis κ ψ τ hbdd).modulusOfContinuity δ₁ (sourceSet basis κ ϱ p) ≤
      (forwardOp basis κ ψ τ hbdd).modulusOfContinuity δ₂ (sourceSet basis κ ϱ p) :=
  (forwardOp basis κ ψ τ hbdd).modulusOfContinuity_mono_delta_of_bounded
    (bddAbove_norm_sourceSet basis hκ0 hmono ϱ hp) hδ

/-- Monotonicity of $\omega(\cdot, M_{r, p})$ in the noise level. -/
theorem modulusOfContinuity_spectralSourceSet_mono_delta
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ : ℝ}
    (hμne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0) (hκ : Tendsto κ atTop atTop)
    (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|))
    (r : ℝ) {p δ₁ δ₂ : ℝ} (hp : 0 ≤ p) (hδ : δ₁ ≤ δ₂) :
    (forwardOp basis κ ψ τ hbdd).modulusOfContinuity δ₁
        (basis.spectralSourceSet (modalEigenvalue κ ψ τ) r p) ≤
      (forwardOp basis κ ψ τ hbdd).modulusOfContinuity δ₂
        (basis.spectralSourceSet (modalEigenvalue κ ψ τ) r p) :=
  (forwardOp basis κ ψ τ hbdd).modulusOfContinuity_mono_delta_of_bounded
    (basis.bddAbove_norm_spectralSourceSet hμne (tendsto_modalEigenvalue_zero hκ hτ hψ) r p hp) hδ

/-- Set monotonicity $\omega(\delta, M_{r_2, p}) \le \omega(\delta, S_{\varrho, p})$ for
$r_2 = \|\psi\|_\infty^{-p/2} \varrho$. -/
theorem modulusOfContinuity_spectralSourceSet_mono_set_sourceSet
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n) (hmono : Monotone κ)
    {ψ : ℝ → ℝ} {τ δ ϱ p C : ℝ} (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hp : 0 ≤ p) (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)) :
    (forwardOp basis κ ψ τ hbdd).modulusOfContinuity δ
        (basis.spectralSourceSet (modalEigenvalue κ ψ τ) ((psiSupNorm ψ τ) ^ (-(p / 2)) * ϱ) p) ≤
      (forwardOp basis κ ψ τ hbdd).modulusOfContinuity δ (sourceSet basis κ ϱ p) :=
  (forwardOp basis κ ψ τ hbdd).modulusOfContinuity_mono_set δ
    (spectralSourceSet_subset_sourceSet basis hκ hτ hψ hp hC_pos hC)
    ((forwardOp basis κ ψ τ hbdd).bddAbove_modulusOfContinuity δ
      (bddAbove_norm_sourceSet basis (hκ 0) hmono ϱ hp))

/-- Universal upper bound on the two-point modulus of continuity over $M_{r, p}$:
$\omega(\delta, M_{r, p}) \le 2^{\frac{2}{p+2}} r^{\frac{2}{p+2}} \delta^{\frac{p}{p+2}}$. -/
theorem modulusOfContinuity_spectralSourceSet_le
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ r p δ : ℝ}
    (hμne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0) (hκ : Tendsto κ atTop atTop)
    (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ)
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)) :
    (forwardOp basis κ ψ τ hbdd).modulusOfContinuity δ
        (basis.spectralSourceSet (modalEigenvalue κ ψ τ) r p) ≤
      2 ^ (2 / (p + 2)) * r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
  let T := forwardOp basis κ ψ τ hbdd
  have hμtend : Tendsto (modalEigenvalue κ ψ τ) atTop (𝓝 0) := tendsto_modalEigenvalue_zero hκ hτ hψ
  have h2δ : δ = 2 * (δ / 2) := by ring
  nth_rw 1 [h2δ]
  rw [T.modulusOfContinuity_two_mul_eq_two_mul_onePointModulus (δ / 2)
    (basis.spectralSourceSet (modalEigenvalue κ ψ τ) r p)
    (basis.zero_mem_spectralSourceSet _ hr.le p)
    (fun _ h ↦ basis.neg_mem_spectralSourceSet _ r p h)
    (basis.convex_spectralSourceSet hμne r p) (half_pos hδ).le
    (basis.bddAbove_norm_spectralSourceSet hμne hμtend r p hp.le)]
  have h1 := basis.onePointModulus_spectralSourceSet_le hμne
    (fun n ↦ forwardOp_basis basis κ ψ τ hbdd n) hr hp (half_pos hδ)
  exact (mul_le_mul_of_nonneg_left h1 zero_le_two).trans_eq (two_mul_half_rpow_eq hp hδ.le)

/-- Exact two-point modulus of continuity on $M_{r, p}$ in the spectral case: whenever
$\frac{(\delta/2)^2}{r^2} \in \mathbf{spec}(|\mathbb{T}|^{p+2})$,
$\omega(\delta, M_{r, p}) = 2^{\frac{2}{p+2}} r^{\frac{2}{p+2}} \delta^{\frac{p}{p+2}}$. -/
theorem modulusOfContinuity_spectralSourceSet_eq_repaired
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ r p δ : ℝ}
    (hμne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0) (hκ : Tendsto κ atTop atTop)
    (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ)
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|))
    (hbddp2 : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ (p + 2))|))
    (hspec : ((δ / 2) / r) ^ 2 ∈ spectrum ℝ (absForwardOpPow basis κ ψ τ (p + 2) hbddp2)) :
    (forwardOp basis κ ψ τ hbdd).modulusOfContinuity δ
        (basis.spectralSourceSet (modalEigenvalue κ ψ τ) r p) =
      2 ^ (2 / (p + 2)) * r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
  have hμtend := tendsto_modalEigenvalue_zero hκ hτ hψ
  rw [absForwardOpPow_def] at hspec
  have hex := (basis.sq_div_mem_spectrum_diagonalCLM_rpow_iff hμtend hp hbddp2
    (div_ne_zero (half_pos hδ).ne' hr.ne')).mp hspec
  exact basis.modulusOfContinuity_spectralSourceSet_eq hμne hμtend
    (forwardOp_basis basis κ ψ τ hbdd) hr hp hδ hex

/-- Two-sided two-point modulus of continuity estimate on $M_{r, p}$: for all
$0 < \delta \le 2 r \sup_n |\mu_n|^{\frac{p+2}{2}}$,
$2^{\frac{2}{p+2}} (\inf_n \frac{|\mu_{n+1}|^{p/2}}{|\mu_n|^{p/2}}) r^{\frac{2}{p+2}}
\delta^{\frac{p}{p+2}} \le \omega(\delta, M_{r, p}) \le 2^{\frac{2}{p+2}} r^{\frac{2}{p+2}}
\delta^{\frac{p}{p+2}}$. -/
theorem modulusOfContinuity_spectralSourceSet_two_sided_repaired
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ r p δ : ℝ}
    (hμne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0) (hκ : Tendsto κ atTop atTop)
    (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ)
    (hδle : δ ≤ 2 * r * (⨆ n, |modalEigenvalue κ ψ τ n| ^ ((p + 2) / 2)))
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)) :
    2 ^ (2 / (p + 2)) * (⨅ n, (|modalEigenvalue κ ψ τ (n + 1)| /
          |modalEigenvalue κ ψ τ n|) ^ (p / 2)) *
        r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) ≤
      (forwardOp basis κ ψ τ hbdd).modulusOfContinuity δ
        (basis.spectralSourceSet (modalEigenvalue κ ψ τ) r p) ∧
    (forwardOp basis κ ψ τ hbdd).modulusOfContinuity δ
        (basis.spectralSourceSet (modalEigenvalue κ ψ τ) r p) ≤
      2 ^ (2 / (p + 2)) * r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
  have hμtend := tendsto_modalEigenvalue_zero hκ hτ hψ
  have hδ2_le : δ / 2 ≤ r * (⨆ n, |modalEigenvalue κ ψ τ n| ^ ((p + 2) / 2)) := by linarith
  have htwo := basis.modulusOfContinuity_two_mul_spectralSourceSet_two_sided_iInf hμne hμtend
    (forwardOp_basis basis κ ψ τ hbdd) hr hp (half_pos hδ) hδ2_le
  rw [show 2 * (δ / 2) = δ by ring] at htwo
  refine ⟨?_, (htwo.2.trans_eq (mul_assoc _ _ _)).trans_eq
    (two_mul_half_rpow_eq (r := r) hp hδ.le)⟩
  have heq : 2 * (⨅ n, (|modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n|) ^ (p / 2)) *
      r ^ (2 / (p + 2)) * (δ / 2) ^ (p / (p + 2)) =
      2 ^ (2 / (p + 2)) * (⨅ n, (|modalEigenvalue κ ψ τ (n + 1)| /
          |modalEigenvalue κ ψ τ n|) ^ (p / 2)) *
        r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
    have hbase := two_mul_half_rpow_eq (r := r) (p := p) (δ := δ) hp hδ.le
    calc 2 * (⨅ n, (|modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n|) ^ (p / 2)) *
          r ^ (2 / (p + 2)) * (δ / 2) ^ (p / (p + 2))
        = (⨅ n, (|modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n|) ^ (p / 2)) *
            (2 * (r ^ (2 / (p + 2)) * (δ / 2) ^ (p / (p + 2)))) := by ring
      _ = (⨅ n, (|modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n|) ^ (p / 2)) *
            (2 ^ (2 / (p + 2)) * r ^ (2 / (p + 2)) * δ ^ (p / (p + 2))) := by rw [hbase]
      _ = 2 ^ (2 / (p + 2)) * (⨅ n, (|modalEigenvalue κ ψ τ (n + 1)| /
              |modalEigenvalue κ ψ τ n|) ^ (p / 2)) *
            r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by ring
  exact heq ▸ htwo.1

/-- Tautenhahn's one-point modulus identity for $\mathbb{T}$ when
$\frac{\delta^2}{r^2} \in \mathbf{spec}(|\mathbb{T}|^{p+2})$:
$\tilde{\omega}(\delta, M_{r, p}) = r^{\frac{2}{p+2}} \delta^{\frac{p}{p+2}}$. -/
theorem onePointModulus_spectralSourceSet_eq_of_mem_spectrum
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ r p δ : ℝ}
    (hμne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0) (hκ : Tendsto κ atTop atTop)
    (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ)
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|))
    (hbddp2 : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ (p + 2))|))
    (hspec : (δ / r) ^ 2 ∈ spectrum ℝ (absForwardOpPow basis κ ψ τ (p + 2) hbddp2)) :
    (forwardOp basis κ ψ τ hbdd).onePointModulus δ
        (basis.spectralSourceSet (modalEigenvalue κ ψ τ) r p) =
      r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
  have hμtend := tendsto_modalEigenvalue_zero hκ hτ hψ
  rw [absForwardOpPow_def] at hspec
  have hex := (basis.sq_div_mem_spectrum_diagonalCLM_rpow_iff hμtend hp hbddp2
    (div_ne_zero hδ.ne' hr.ne')).mp hspec
  exact basis.onePointModulus_spectralSourceSet_eq hμne hμtend
    (forwardOp_basis basis κ ψ τ hbdd) hr hp hδ hex

/-- Tautenhahn's two-sided one-point modulus bound for $\mathbb{T}$ when
$0 < \delta \le r \sup_n |\mu_n|^{\frac{p+2}{2}}$. -/
theorem onePointModulus_spectralSourceSet_two_sided
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ r p δ : ℝ}
    (hμne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0) (hκ : Tendsto κ atTop atTop)
    (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ)
    (hδle : δ ≤ r * (⨆ n, |modalEigenvalue κ ψ τ n| ^ ((p + 2) / 2)))
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)) :
    (⨅ n, (|modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n|) ^ (p / 2)) *
        r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) ≤
      (forwardOp basis κ ψ τ hbdd).onePointModulus δ
        (basis.spectralSourceSet (modalEigenvalue κ ψ τ) r p) ∧
    (forwardOp basis κ ψ τ hbdd).onePointModulus δ
        (basis.spectralSourceSet (modalEigenvalue κ ψ τ) r p) ≤
      r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) :=
  basis.onePointModulus_spectralSourceSet_two_sided_iInf hμne
    (tendsto_modalEigenvalue_zero hκ hτ hψ) (forwardOp_basis basis κ ψ τ hbdd) hr hp hδ hδle

/-- General lower bound refuting the unscaled one-point formula on the two-point modulus: for any
positive $r, p > 0$ and nonvanishing modal eigenvalues $\mu_n \to 0$, at
$\delta = r |\mu_0|^{\frac{p+2}{2}}$ we have
$\frac{\delta^2}{r^2} \in \mathbf{spec}(|\mathbb{T}|^{p+2})$ while
$r^{\frac{2}{p+2}} \delta^{\frac{p}{p+2}} < \omega(\delta, M_{r, p})$ strictly. -/
theorem exists_modulusOfContinuity_gt_literal_minmax_i
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ r p : ℝ}
    (hκ : Tendsto κ atTop atTop) (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hμne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0) (hr : 0 < r) (hp : 0 < p)
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|))
    (hbddp2 : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ (p + 2))|)) :
    let δ : ℝ := r * |modalEigenvalue κ ψ τ 0| ^ ((p + 2) / 2)
    0 < δ ∧
      (δ / r) ^ 2 ∈ spectrum ℝ (absForwardOpPow basis κ ψ τ (p + 2) hbddp2) ∧
      r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) <
        (forwardOp basis κ ψ τ hbdd).modulusOfContinuity δ
          (basis.spectralSourceSet (modalEigenvalue κ ψ τ) r p) := by
  intro δ
  let μ := modalEigenvalue κ ψ τ
  have hμtend : Tendsto μ atTop (𝓝 0) := tendsto_modalEigenvalue_zero hκ hτ hψ
  have hμ₀_pos : 0 < |μ 0| := abs_pos.mpr (hμne 0)
  have hδ : 0 < δ := mul_pos hr (Real.rpow_pos_of_pos hμ₀_pos _)
  have hp2 : 0 < p + 2 := by linarith
  have hspec : (δ / r) ^ 2 ∈ spectrum ℝ (absForwardOpPow basis κ ψ τ (p + 2) hbddp2) := by
    rw [absForwardOpPow_def, basis.sq_div_mem_spectrum_diagonalCLM_rpow_iff hμtend hp hbddp2
      (div_ne_zero hδ.ne' hr.ne')]
    refine ⟨0, ?_⟩
    have hdiv : δ / r = |μ 0| ^ ((p + 2) / 2) := by
      dsimp only [δ, μ]
      rw [mul_div_cancel_left₀ _ hr.ne']
    rw [hdiv, rpow_half_add_two_mul_sq]
  have htend_rpow : Tendsto (fun n ↦ |μ n| ^ (p + 2)) atTop (𝓝 0) :=
    (by simpa only [abs_zero] using hμtend.abs :
      Tendsto (fun n ↦ |μ n|) atTop (𝓝 0)).rpow_const_nhds_zero hp2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_rpow ((1 / 4 : ℝ) * |μ 0| ^ (p + 2))
    (by positivity)
  let k : ℕ := N
  have hk_bd : |μ k| ^ (p + 2) < (1 / 4 : ℝ) * |μ 0| ^ (p + 2) := by
    have hdist := hN k le_rfl
    rwa [dist_zero_right, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at hdist
  have hk0_ne : k ≠ 0 := by
    intro hk0; rw [hk0] at hk_bd; linarith [Real.rpow_pos_of_pos hμ₀_pos (p + 2)]
  have hμk_pos : 0 < |μ k| := abs_pos.mpr (hμne k)
  let q : ℝ := |μ k| ^ (p + 2) / |μ 0| ^ (p + 2)
  have hq_pos : 0 < q := div_pos (Real.rpow_pos_of_pos hμk_pos _) (Real.rpow_pos_of_pos hμ₀_pos _)
  have hq_lt : q < 1 / 4 := (div_lt_iff₀ (Real.rpow_pos_of_pos hμ₀_pos _)).mpr hk_bd
  have h1q : 0 < 1 - q := by linarith
  let x : ℝ := Real.sqrt ((1 / 4 - q) / (1 - q))
  let y : ℝ := Real.sqrt ((3 / 4) / (1 - q))
  have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos (by norm_num) h1q)
  have hx_sq : x ^ 2 = (1 / 4 - q) / (1 - q) :=
    Real.sq_sqrt (div_nonneg (by linarith) h1q.le)
  have hy_sq : y ^ 2 = (3 / 4) / (1 - q) := Real.sq_sqrt (div_nonneg (by norm_num) h1q.le)
  have hxy1 : x ^ 2 + y ^ 2 = 1 := by rw [hx_sq, hy_sq]; field_simp [h1q.ne']; ring
  have hxyq : x ^ 2 + q * y ^ 2 = 1 / 4 := by rw [hx_sq, hy_sq]; field_simp [h1q.ne']; ring
  let hbdd_half := bddAbove_abs_rpow_modalEigenvalue hκ hτ hψ (div_nonneg hp.le two_pos.le)
  let v : L2Space Ω := (r * x) • basis 0 + (r * y) • basis k
  have hv_norm : ‖v‖ ≤ r := by
    have hv_sq : ‖v‖ ^ 2 = r ^ 2 := by
      rw [norm_sq_two_modes basis hk0_ne (r * x) (r * y),
        show (r * x) ^ 2 + (r * y) ^ 2 = r ^ 2 * (x ^ 2 + y ^ 2) by ring, hxy1, mul_one]
    exact (pow_le_pow_iff_left₀ (norm_nonneg v) hr.le two_ne_zero).mp hv_sq.le
  let g : L2Space Ω := absForwardOpPow basis κ ψ τ (p / 2) hbdd_half v
  have hg_mem : g ∈ basis.spectralSourceSet μ r p :=
    (spectralSourceSet_eq_image_absForwardOpPow basis hμne hbdd_half g).mpr ⟨v, hv_norm, rfl⟩
  have hg_neg_mem : -g ∈ basis.spectralSourceSet μ r p :=
    basis.neg_mem_spectralSourceSet μ r p hg_mem
  have hg_eq : g = (r * x * |μ 0| ^ (p / 2)) • basis 0 +
      (r * y * |μ k| ^ (p / 2)) • basis k := by
    dsimp only [g, v]
    rw [map_add, map_smul, map_smul, absForwardOpPow_basis, absForwardOpPow_basis,
      smul_smul, smul_smul]
  let T := forwardOp basis κ ψ τ hbdd
  have hTg_eq : T g = (r * x * |μ 0| ^ (p / 2) * μ 0) • basis 0 +
      (r * y * |μ k| ^ (p / 2) * μ k) • basis k := by
    dsimp only [T]
    rw [hg_eq, map_add, map_smul, map_smul, forwardOp_basis, forwardOp_basis, smul_smul, smul_smul]
  have hTg_norm : ‖T g - T (-g)‖ ≤ δ := by
    have hTg_sq : ‖T g‖ ^ 2 = (δ / 2) ^ 2 := by
      rw [hTg_eq, norm_sq_two_modes basis hk0_ne]
      have h0 : (r * x * |μ 0| ^ (p / 2) * μ 0) ^ 2 =
          r ^ 2 * |μ 0| ^ (p + 2) * x ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, ← sq_abs (μ 0),
          ← Real.rpow_two (|μ 0| ^ (p / 2)), ← Real.rpow_mul hμ₀_pos.le,
          div_mul_cancel₀ _ two_ne_zero, ← Real.rpow_two |μ 0|]
        have h0p2 : |μ 0| ^ p * |μ 0| ^ (2 : ℝ) = |μ 0| ^ (p + 2) :=
          (Real.rpow_add hμ₀_pos p 2).symm
        calc r ^ 2 * x ^ 2 * |μ 0| ^ p * |μ 0| ^ (2 : ℝ)
            = r ^ 2 * (|μ 0| ^ p * |μ 0| ^ (2 : ℝ)) * x ^ 2 := by ring
          _ = r ^ 2 * |μ 0| ^ (p + 2) * x ^ 2 := by rw [h0p2]
      have hk_term : (r * y * |μ k| ^ (p / 2) * μ k) ^ 2 =
          r ^ 2 * |μ 0| ^ (p + 2) * (q * y ^ 2) := by
        rw [mul_pow, mul_pow, mul_pow, ← sq_abs (μ k),
          ← Real.rpow_two (|μ k| ^ (p / 2)), ← Real.rpow_mul hμk_pos.le,
          div_mul_cancel₀ _ two_ne_zero, ← Real.rpow_two |μ k|]
        have hkp2 : |μ k| ^ p * |μ k| ^ (2 : ℝ) = |μ k| ^ (p + 2) :=
          (Real.rpow_add hμk_pos p 2).symm
        dsimp only [q]
        calc r ^ 2 * y ^ 2 * |μ k| ^ p * |μ k| ^ (2 : ℝ)
            = r ^ 2 * (|μ k| ^ p * |μ k| ^ (2 : ℝ)) * y ^ 2 := by ring
          _ = r ^ 2 * |μ k| ^ (p + 2) * y ^ 2 := by rw [hkp2]
          _ = r ^ 2 * |μ 0| ^ (p + 2) * (|μ k| ^ (p + 2) / |μ 0| ^ (p + 2) * y ^ 2) := by
              field_simp [(Real.rpow_pos_of_pos hμ₀_pos (p + 2)).ne']
      have hδ_sq : (δ / 2) ^ 2 = r ^ 2 * |μ 0| ^ (p + 2) * (1 / 4) := by
        dsimp only [δ]; rw [div_pow, mul_pow, rpow_half_add_two_mul_sq]; ring
      rw [h0, hk_term, ← mul_add, hxyq, hδ_sq]
    have hTg_le : ‖T g‖ ≤ δ / 2 :=
      (pow_le_pow_iff_left₀ (norm_nonneg (T g)) (half_pos hδ).le two_ne_zero).mp hTg_sq.le
    rw [show T g - T (-g) = (2 : ℝ) • T g by rw [map_neg, sub_neg_eq_add, two_smul],
      norm_smul, Real.norm_of_nonneg zero_le_two]
    linarith
  have ht_lt_one : |μ k| / |μ 0| < 1 := by
    by_contra hge
    have h1 : 1 ≤ (|μ k| / |μ 0|) ^ (p + 2) := Real.one_le_rpow (not_lt.mp hge) hp2.le
    rw [Real.div_rpow hμk_pos.le hμ₀_pos.le] at h1
    linarith [show q < 1 by linarith]
  have hq_lt_pow : q < (|μ k| / |μ 0|) ^ p := by
    have hdiv_pos : 0 < |μ k| / |μ 0| := div_pos hμk_pos hμ₀_pos
    have hstrict := Real.rpow_lt_rpow_of_exponent_gt hdiv_pos ht_lt_one (by linarith : p < p + 2)
    rwa [Real.div_rpow hμk_pos.le hμ₀_pos.le] at hstrict
  have hcomb_gt : 1 / 4 < x ^ 2 + (|μ k| / |μ 0|) ^ p * y ^ 2 := by
    rw [← hxyq]; linarith [mul_lt_mul_of_pos_right hq_lt_pow (pow_pos hy_pos 2)]
  have htarget_eq : r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) = r * |μ 0| ^ (p / 2) := by
    dsimp only [δ]
    rw [Real.mul_rpow hr.le (Real.rpow_nonneg hμ₀_pos.le _), rpow_p_add_two_factor hμ₀_pos.le hp,
      ← mul_assoc, ← Real.rpow_add hr,
      show 2 / (p + 2) + p / (p + 2) = 1 by field_simp [hp2.ne']; ring, Real.rpow_one]
  have hdiff_gt : r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) < ‖g - (-g)‖ := by
    have hg_sq : ‖g‖ ^ 2 =
        r ^ 2 * |μ 0| ^ p * (x ^ 2 + (|μ k| / |μ 0|) ^ p * y ^ 2) := by
      rw [hg_eq, norm_sq_two_modes basis hk0_ne]
      have h0 : (r * x * |μ 0| ^ (p / 2)) ^ 2 = r ^ 2 * |μ 0| ^ p * x ^ 2 := by
        rw [mul_pow, mul_pow, ← Real.rpow_two (|μ 0| ^ (p / 2)), ← Real.rpow_mul hμ₀_pos.le,
          div_mul_cancel₀ _ two_ne_zero]; ring
      have hk_term : (r * y * |μ k| ^ (p / 2)) ^ 2 =
          r ^ 2 * |μ 0| ^ p * ((|μ k| / |μ 0|) ^ p * y ^ 2) := by
        rw [mul_pow, mul_pow, ← Real.rpow_two (|μ k| ^ (p / 2)), ← Real.rpow_mul hμk_pos.le,
          div_mul_cancel₀ _ two_ne_zero, Real.div_rpow hμk_pos.le hμ₀_pos.le]
        field_simp [(Real.rpow_pos_of_pos hμ₀_pos p).ne']
      rw [h0, hk_term]; ring
    have hlhs_sq : (r ^ (2 / (p + 2)) * δ ^ (p / (p + 2))) ^ 2 = r ^ 2 * |μ 0| ^ p := by
      rw [htarget_eq, mul_pow, ← Real.rpow_two (|μ 0| ^ (p / 2)), ← Real.rpow_mul hμ₀_pos.le,
        div_mul_cancel₀ _ two_ne_zero]
    have hrhs_sq : ‖g - (-g)‖ ^ 2 =
        4 * (r ^ 2 * |μ 0| ^ p * (x ^ 2 + (|μ k| / |μ 0|) ^ p * y ^ 2)) := by
      rw [show g - (-g) = (2 : ℝ) • g by rw [sub_neg_eq_add, two_smul], norm_smul,
        Real.norm_of_nonneg zero_le_two, mul_pow, hg_sq]
      ring
    have hrp_pos : 0 < r ^ 2 * |μ 0| ^ p :=
      mul_pos (sq_pos_of_pos hr) (Real.rpow_pos_of_pos hμ₀_pos p)
    have hdiff_sq : (r ^ (2 / (p + 2)) * δ ^ (p / (p + 2))) ^ 2 < ‖g - (-g)‖ ^ 2 := by
      rw [hlhs_sq, hrhs_sq]
      have hmul := mul_lt_mul_of_pos_left hcomb_gt hrp_pos
      linarith
    exact (pow_lt_pow_iff_left₀
      (mul_nonneg (Real.rpow_nonneg hr.le (2 / (p + 2))) (Real.rpow_nonneg hδ.le (p / (p + 2))))
      (norm_nonneg (g - (-g))) two_ne_zero).mp hdiff_sq
  have hbdd_mod := T.bddAbove_modulusOfContinuity δ
    (basis.bddAbove_norm_spectralSourceSet hμne hμtend r p hp.le)
  exact ⟨hδ, hspec,
    hdiff_gt.trans_le (T.le_modulusOfContinuity δ hbdd_mod hg_mem hg_neg_mem hTg_norm)⟩

/-- Counterexample on `(0, 1)²` with `smoothSignChangePsi` showing that for $r = 1, p = 1$, there
exists $\delta > 0$ with $\delta^2 / r^2 \in \mathbf{spec}(|\mathbb{T}|^3)$ for which
$r^{\frac{2}{3}} \delta^{\frac{1}{3}} < \omega(\delta, M_{1, 1})$. -/
theorem exists_unitSquareDomain_minmax_i_counterexample :
    ∃ (basis : HilbertBasis ℕ ℝ (L2Space unitSquareDomain))
      (κ : ℕ → ℝ) (u : ℕ → W1p0 volume unitSquareDomain 2)
      (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ smoothSignChangePsi 2 n|))
      (hbdd3 : BddAbove (Set.range fun n ↦
        |(|modalEigenvalue κ smoothSignChangePsi 2 n| ^ (3 : ℝ))|))
      (δ : ℝ),
      IsDirichletLaplacianEigensystem unitSquareDomain basis κ u ∧
      AssumptionMain smoothSignChangePsi 2 ∧ 0 < δ ∧
      (δ / 1) ^ 2 ∈ spectrum ℝ (absForwardOpPow basis κ smoothSignChangePsi 2 3 hbdd3) ∧
      (1 : ℝ) ^ (2 / (1 + 2 : ℝ)) * δ ^ (1 / (1 + 2 : ℝ)) <
        (forwardOp basis κ smoothSignChangePsi 2 hbdd).modulusOfContinuity δ
          (basis.spectralSourceSet (modalEigenvalue κ smoothSignChangePsi 2) 1 1) := by
  obtain ⟨basis, κ, u, heig, hκ0_pos, -⟩ := exists_unitSquareDomain_eigensystem
  have hψ : ContinuousOn smoothSignChangePsi (Set.Icc 0 2) :=
    contDiff_smoothSignChangePsi.continuous.continuousOn
  have hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto (by norm_num : (0 : ℝ) ≤ 2) hψ
  have hbdd3 := bddAbove_abs_rpow_modalEigenvalue heig.eigval_tendsto (by norm_num : (0 : ℝ) ≤ 2)
    hψ (by norm_num : (0 : ℝ) ≤ 3)
  have hbdd12 :
      BddAbove (Set.range fun n ↦
        |(|modalEigenvalue κ smoothSignChangePsi 2 n| ^ (1 + 2 : ℝ))|) := by
    simpa only [show (1 : ℝ) + 2 = 3 by norm_num] using hbdd3
  have hμne : ∀ n, modalEigenvalue κ smoothSignChangePsi 2 n ≠ 0 :=
    modalEigenvalue_ne_zero (by norm_num : (0 : ℝ) < 2) hψ assumptionMain_smoothSignChangePsi
      hκ0_pos heig.eigval_mono
  obtain ⟨hδ, hspec, hlt⟩ := exists_modulusOfContinuity_gt_literal_minmax_i basis
    heig.eigval_tendsto (by norm_num : (0 : ℝ) ≤ 2) hψ hμne one_pos one_pos hbdd hbdd12
  rw [absForwardOpPow_eq_of_eq basis κ smoothSignChangePsi 2
    (show (1 : ℝ) + 2 = 3 by norm_num) hbdd12 hbdd3] at hspec
  exact ⟨basis, κ, u, hbdd, hbdd3, _, heig, assumptionMain_smoothSignChangePsi, hδ, hspec, hlt⟩

end ModulusAndMinmax

end Papers.arxiv_2304_08035
