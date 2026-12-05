module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Marcos R. do Carmo, Marcos S.
   Ferreira, "On the invariant subspace problem via universal Toeplitz operators on the Hardy
   space $H^{2}(\\mathbb{D}^{2})$", arXiv:2309.03427v1, https://arxiv.org/abs/2309.03427v1, DOI:
   https://doi.org/10.1007/s00574-024-00386-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03427.BidiskSliceDecomposition
public import Papers.arxiv_2309_03427.DiskOrbitSeries
public import Papers.arxiv_2309_03427.UniversalCriteria

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Translation Generalized Inner Functions and Sufficient Conditions for the ISP

This module formalizes under standard Lean axioms the main results of Sections 1, 3, and 4 of
João Marcos R. do Carmo and Marcos S. Ferreira, *On the invariant subspace problem via universal
Toeplitz operators on the Hardy space $H^2(\mathbb{D}^2)$* (`arXiv:2309.03427`):

1. **Minimality equivalence for the Invariant Subspace Problem**
   (`isInvariantSubspaceProblem_iff_forall_minimal_finrank_eq_one`).
2. **Translation generalized inner functions and universal translations on $H^2(\mathbb{D}^2)$**
   (`PolydiscHInfty.IsTranslationGeneralizedInner`,
   `exists_inCaradusClass_adjoint_sub_smul_of_isTranslationGeneralizedInner`,
   `exists_isUniversal_adjoint_sub_smul_of_isTranslationGeneralizedInner`, `liftDiskHInfty`,
   `isTranslationGeneralizedInner_liftDiskHInfty`,
   `exists_isUniversal_adjoint_bidiskToeplitz_sub_smul`, and the constant-inner counterexample
   `not_isTranslationGeneralizedInner_liftDiskHInfty_const`).
3. **Invariant subspaces of $T_\varphi^*|_M$ and sufficient conditions for the ISP**
   (`exists_closedInvariant_dense_bidiskSliceProj`,
   `exists_isProperNonzeroClosedInvariant_of_finrank_bidiskSliceProj_pos`,
   `bidiskSliceProj_zero_bidiskSliceSubspace_one_eq_bot`,
   `exists_infiniteDimensional_bidiskSliceProj_and_ne_top`,
   `exists_isProperNonzeroClosedInvariant_of_isClosed_bidiskSliceProj`,
   `embedSlice_diskOrbitSeriesCLM_mem_bidiskSliceProj`,
   `not_isMinimalInvariantSubspace_of_inter_diskOrbitSeriesCLM_ne_bot`,
   `hilbertSpaceISP_of_exists_nonconstantInnerMultiplier`).

## Main declarations

- `Papers.«arxiv-2309.03427».isInvariantSubspaceProblem_iff_forall_minimal_finrank_eq_one`
- `Papers.«arxiv-2309.03427».PolydiscHInfty.IsTranslationGeneralizedInner`,
  `Papers.«arxiv-2309.03427».
    exists_inCaradusClass_adjoint_sub_smul_of_isTranslationGeneralizedInner`,
  `Papers.«arxiv-2309.03427».exists_isUniversal_adjoint_sub_smul_of_isTranslationGeneralizedInner`,
  `Papers.«arxiv-2309.03427».liftDiskHInfty`,
  `Papers.«arxiv-2309.03427».isTranslationGeneralizedInner_liftDiskHInfty`,
  `Papers.«arxiv-2309.03427».exists_isUniversal_adjoint_bidiskToeplitz_sub_smul`,
  `Papers.«arxiv-2309.03427».not_isTranslationGeneralizedInner_liftDiskHInfty_const`
- `Papers.«arxiv-2309.03427».exists_closedInvariant_dense_bidiskSliceProj`,
  `Papers.«arxiv-2309.03427».exists_isProperNonzeroClosedInvariant_of_finrank_bidiskSliceProj_pos`,
  `Papers.«arxiv-2309.03427».bidiskSliceProj_zero_bidiskSliceSubspace_one_eq_bot`,
  `Papers.«arxiv-2309.03427».exists_infiniteDimensional_bidiskSliceProj_and_ne_top`,
  `Papers.«arxiv-2309.03427».exists_isProperNonzeroClosedInvariant_of_isClosed_bidiskSliceProj`,
  `Papers.«arxiv-2309.03427».embedSlice_diskOrbitSeriesCLM_mem_bidiskSliceProj`,
  `Papers.«arxiv-2309.03427».not_isMinimalInvariantSubspace_of_inter_diskOrbitSeriesCLM_ne_bot`,
  `Papers.«arxiv-2309.03427».hilbertSpaceISP_of_exists_nonconstantInnerMultiplier`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.03427`):
- Section 1 (unnumbered equivalence, lines 88–90):
  `isInvariantSubspaceProblem_iff_forall_minimal_finrank_eq_one`.
- Section 3 (Definition 6, Example 7, and Proposition 8, lines 185–209):
  `PolydiscHInfty.IsTranslationGeneralizedInner`,
  `exists_inCaradusClass_adjoint_sub_smul_of_isTranslationGeneralizedInner`,
  `exists_isUniversal_adjoint_sub_smul_of_isTranslationGeneralizedInner`,
  `isTranslationGeneralizedInner_liftDiskHInfty`,
  `exists_isUniversal_adjoint_bidiskToeplitz_sub_smul`.
- Section 4 (Lemma 12, Theorem 13, post-Theorem 13 example, Theorem 14, Lemma 15, Theorem 16,
  Theorem 17, lines 260–342): `exists_closedInvariant_dense_bidiskSliceProj`,
  `exists_isProperNonzeroClosedInvariant_of_finrank_bidiskSliceProj_pos`,
  `exists_infiniteDimensional_bidiskSliceProj_and_ne_top`,
  `exists_isProperNonzeroClosedInvariant_of_isClosed_bidiskSliceProj`,
  `embedSlice_diskOrbitSeriesCLM_mem_bidiskSliceProj`,
  `not_isMinimalInvariantSubspace_of_inter_diskOrbitSeriesCLM_ne_bot`,
  `hilbertSpaceISP_of_exists_nonconstantInnerMultiplier`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set Submodule
  TopologicalSpace Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal

namespace Papers.arxiv_2309_03427

open scoped Papers.arxiv_2309_03427

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private lemma measurePreserving_evalZero' :
    MeasurePreserving (fun θ : UnitAddTorus (Fin 2) ↦ θ 0) (torusHaar 2) μT :=
  MeasureTheory.measurePreserving_fst.comp (MeasureTheory.measurePreserving_finTwoArrow μT)

private lemma norm_pow_apply_le_of_norm_le_one' {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℂ H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (i : ℕ) (x : H) : ‖(T ^ i) x‖ ≤ ‖x‖ := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (T.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hT).trans ih)

/-- Every constant unimodular symbol `Lp.const ∞ μT c` (`‖c‖ = 1`) is a 1D inner multiplier. -/
theorem isInnerMultiplier_const {c : ℂ} (hc : ‖c‖ = 1) :
    TauCeti.IsInnerMultiplier (Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) c) := by
  rw [TauCeti.isInnerMultiplier_iff]
  refine ⟨?_, ?_⟩
  · have heq : Lp.const ∞ μT c = algebraMap ℂ (Lp ℂ ∞ μT) c := by
      rw [Lp.algebraMap_eq_const, Algebra.algebraMap_self_apply]
    rw [heq]
    exact Subalgebra.algebraMap_mem TauCeti.hardyMultiplierAlgebra c
  · filter_upwards [Lp.coeFn_const ∞ μT c] with t ht
    rw [ht, Function.const_apply, hc]

/-! ### Section 1: Minimality Equivalence for the Invariant Subspace Problem -/

/-- **Equivalent formulation of the Invariant Subspace Problem.** If $U \in \mathcal{B}(H)$ is
universal on a separable infinite-dimensional complex Hilbert space $H$, then `HilbertSpaceISP`
holds if and only if every minimal closed $U$-invariant subspace has complex dimension $1$. -/
theorem isInvariantSubspaceProblem_iff_forall_minimal_finrank_eq_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {U : H →L[ℂ] H} (hU : U.IsUniversal) :
    ContinuousLinearMap.HilbertSpaceISP ↔
      ∀ M : Submodule ℂ H, U.IsMinimalInvariantSubspace M → Module.finrank ℂ M = 1 :=
  ContinuousLinearMap.hilbertSpaceISP_iff_minimal_finrank_one hinf hU

/-! ### Section 2: Translation Generalized Inner Functions and Proposition 8 -/

/-- A bounded analytic function $\varphi \in H^\infty(\mathbb{D}^n)$ is a *translation generalized
inner function* if there exist $z_0 \in \mathbb{D}^n$ and $\delta > 0$ such that
$|\varphi^*(\theta) - \varphi(z_0)| > \delta$ almost everywhere on $\mathbb{T}^n$. -/
@[expose] def PolydiscHInfty.IsTranslationGeneralizedInner {n : ℕ} (φ : PolydiscHInfty n) : Prop :=
  ∃ (z₀ : Fin n → ℂ) (_ : z₀ ∈ unitPolydisc n) (δ : ℝ) (_ : 0 < δ),
    ∀ᵐ θ ∂torusHaar n, δ < ‖φ.boundaryLp θ - φ z₀‖

/-- Definitional unfolding of `PolydiscHInfty.IsTranslationGeneralizedInner`. -/
theorem PolydiscHInfty.isTranslationGeneralizedInner_def {n : ℕ} (φ : PolydiscHInfty n) :
    φ.IsTranslationGeneralizedInner =
      ∃ (z₀ : Fin n → ℂ) (_ : z₀ ∈ unitPolydisc n) (δ : ℝ) (_ : 0 < δ),
        ∀ᵐ θ ∂torusHaar n, δ < ‖φ.boundaryLp θ - φ z₀‖ := rfl

@[simp, grind =]
theorem PolydiscHInfty.isTranslationGeneralizedInner_iff {n : ℕ} (φ : PolydiscHInfty n) :
    φ.IsTranslationGeneralizedInner ↔
      ∃ (z₀ : Fin n → ℂ) (_ : z₀ ∈ unitPolydisc n) (δ : ℝ) (_ : 0 < δ),
        ∀ᵐ θ ∂torusHaar n, δ < ‖φ.boundaryLp θ - φ z₀‖ := Iff.rfl

/-- If $\varphi \in H^\infty(\mathbb{D}^n)$ ($n > 1$) is a translation generalized inner function
witnessed at $z_0 \in \mathbb{D}^n$, then $T_\varphi^* - \overline{\varphi(z_0)} I$ satisfies the
Caradus universality criterion on $H^2(\mathbb{D}^n)$. -/
theorem exists_inCaradusClass_adjoint_sub_smul_of_isTranslationGeneralizedInner
    {n : ℕ} (hn : 1 < n) {φ : PolydiscHInfty n} (hφ : φ.IsTranslationGeneralizedInner) :
    ∃ z₀ ∈ unitPolydisc n,
      ((polydiscToeplitz n φ.boundaryLp)† -
        star (φ z₀) • ContinuousLinearMap.id ℂ (PolydiscHardySpace n)).InCaradusClass := by
  obtain ⟨z₀, hz₀, δ, hδ, hae⟩ := hφ
  let ψ : PolydiscHInfty n := φ - PolydiscHInfty.const n (φ z₀)
  have hψ_bd : ψ.boundaryLp = φ.boundaryLp - Lp.const ∞ (torusHaar n) (φ z₀) := by
    rw [PolydiscHInfty.boundaryLp_sub, PolydiscHInfty.const_def, PolydiscHInfty.boundaryLp_smul,
      PolydiscHInfty.boundaryLp_one]
    congr 1
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (φ z₀) (1 : Lp ℂ ∞ (torusHaar n)),
      Lp.coeFn_one (E := ℂ) (μ := torusHaar n),
      Lp.coeFn_const ∞ (torusHaar n) (φ z₀)] with θ h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.one_apply, smul_eq_mul, mul_one, h3, Function.const_apply]
  have hae_ψ : ∀ᵐ θ ∂torusHaar n, δ ≤ ‖ψ.boundaryLp θ‖ := by
    filter_upwards [hae, Lp.coeFn_sub φ.boundaryLp (Lp.const ∞ (torusHaar n) (φ z₀)),
      Lp.coeFn_const ∞ (torusHaar n) (φ z₀)] with θ h1 h2 h3
    rw [hψ_bd, h2, Pi.sub_apply, h3, Function.const_apply]
    exact h1.le
  have hmem_inv : MemLp (fun θ ↦ (ψ.boundaryLp θ)⁻¹) ∞ (torusHaar n) :=
    memLp_top_of_bound
      (aestronglyMeasurable_iff_aemeasurable.mpr
        (Lp.aestronglyMeasurable ψ.boundaryLp).aemeasurable.inv)
      δ⁻¹ (hae_ψ.mono fun θ hθ ↦ by rw [norm_inv]; exact inv_anti₀ hδ hθ)
  let b : Lp ℂ ∞ (torusHaar n) := hmem_inv.toLp _
  have hmul : ψ.boundaryLp * b = 1 := Lp.ext <| by
    filter_upwards [Lp.coeFn_mul ψ.boundaryLp b, hmem_inv.coeFn_toLp,
      Lp.coeFn_one (E := ℂ) (μ := torusHaar n), hae_ψ] with θ h1 h2 h3 hge
    have hnz : ψ.boundaryLp θ ≠ 0 := norm_pos_iff.mp (hδ.trans_le hge)
    rw [h1, Pi.mul_apply, h2, h3, Pi.one_apply, mul_inv_cancel₀ hnz]
  have hunit : IsUnit ψ.boundaryLp := ⟨⟨ψ.boundaryLp, b, hmul, by rw [mul_comm, hmul]⟩, rfl⟩
  have hnonunit : ¬ IsUnit ψ := by
    rintro ⟨u, hu⟩
    have h0 : (u : PolydiscHInfty n) z₀ = 0 := by
      rw [hu]; simp [ψ, PolydiscHInfty.const_apply_of_mem n (φ z₀) hz₀]
    have h1 : (u : PolydiscHInfty n) z₀ * (↑u⁻¹ : PolydiscHInfty n) z₀ = 1 := by
      have hm := congrArg (fun f : PolydiscHInfty n ↦ f z₀) u.mul_inv
      rw [PolydiscHInfty.mul_apply, PolydiscHInfty.one_apply_of_mem hz₀] at hm
      exact hm
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hcar := (inCaradusClass_adjoint_polydiscToeplitz_iff hn ψ).mpr ⟨hunit, hnonunit⟩
  have hop_eq : (polydiscToeplitz n ψ.boundaryLp)† =
      (polydiscToeplitz n φ.boundaryLp)† -
        star (φ z₀) • ContinuousLinearMap.id ℂ (PolydiscHardySpace n) := by
    rw [hψ_bd, map_sub, LinearIsometryEquiv.map_sub, polydiscToeplitz_const,
      LinearIsometryEquiv.map_smulₛₗ, ContinuousLinearMap.adjoint_id, ← RCLike.star_def]
  rw [hop_eq] at hcar
  exact ⟨z₀, hz₀, hcar⟩

/-- If $\varphi \in H^\infty(\mathbb{D}^n)$ ($n > 1$) is a translation generalized inner function
witnessed at $z_0 \in \mathbb{D}^n$, then $T_\varphi^* - \overline{\varphi(z_0)} I$ is universal on
$H^2(\mathbb{D}^n)$. -/
theorem exists_isUniversal_adjoint_sub_smul_of_isTranslationGeneralizedInner
    {n : ℕ} (hn : 1 < n) {φ : PolydiscHInfty n} (hφ : φ.IsTranslationGeneralizedInner) :
    ∃ z₀ ∈ unitPolydisc n,
      ((polydiscToeplitz n φ.boundaryLp)† -
        star (φ z₀) • ContinuousLinearMap.id ℂ (PolydiscHardySpace n)).IsUniversal := by
  obtain ⟨z₀, hz₀, hcar⟩ :=
    exists_inCaradusClass_adjoint_sub_smul_of_isTranslationGeneralizedInner hn hφ
  exact ⟨z₀, hz₀, hcar.isUniversal (not_finiteDimensional_polydiscHardySpace (by omega))⟩

/-- Canonical lifting of a 1D analytic multiplier `φ ∈ H^∞(𝕋)` to `PolydiscHInfty 2` depending only
on the first coordinate `z 0`. -/
def liftDiskHInfty {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hφ : φ ∈ TauCeti.hardyMultiplierAlgebra) : PolydiscHInfty 2 :=
  (PolydiscHInfty.toMultiplierAlgEquiv 2).symm
    ⟨liftDiskSymbol φ, mem_polydiscMultiplierAlgebra_two_liftDiskSymbol hφ⟩

@[simp, grind =]
theorem boundaryLp_liftDiskHInfty {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hφ : φ ∈ TauCeti.hardyMultiplierAlgebra) :
    (liftDiskHInfty hφ).boundaryLp = liftDiskSymbol φ := by
  have h := congrArg Subtype.val
    ((PolydiscHInfty.toMultiplierAlgEquiv 2).apply_symm_apply
      ⟨liftDiskSymbol φ, mem_polydiscMultiplierAlgebra_two_liftDiskSymbol hφ⟩)
  simpa only [liftDiskHInfty, PolydiscHInfty.boundaryLp_def] using h

@[simp, grind =]
theorem liftDiskHInfty_apply_of_mem {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hφ : φ ∈ TauCeti.hardyMultiplierAlgebra) {z : Fin 2 → ℂ} (hz : z ∈ unitPolydisc 2) :
    liftDiskHInfty hφ z = (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction (z 0) := by
  rw [← PolydiscHInfty.diskFunction_polydiscToeplitz_boundaryLp_zero (liftDiskHInfty hφ),
    boundaryLp_liftDiskHInfty hφ]
  have hb0 : polydiscHardyBasis 2 0 = embedSlice 0 (TauCeti.hardyBasis 0) := by
    rw [embedSlice_hardyBasis]; congr 1; ext i; fin_cases i <;> rfl
  rw [hb0, bidiskToeplitz_liftDiskSymbol_embedSlice, diskFunction_embedSlice 0 _ hz,
    pow_zero, mul_one]

private lemma isTranslationGeneralizedInner_of_eq_liftDiskSymbol
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : IsNonconstantInnerMultiplier φ)
    (ψ : PolydiscHInfty 2) (hbd : ψ.boundaryLp = liftDiskSymbol φ)
    (h0 : ψ 0 = (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction 0) :
    ψ.IsTranslationGeneralizedInner := by
  obtain ⟨hw₀, hae⟩ := ae_lt_norm_sub_diskFunction_of_isNonconstantInnerMultiplier hφ
    (Metric.mem_ball_self zero_lt_one)
  have hae2 : ∀ᵐ θ ∂torusHaar 2,
      (1 - ‖(TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction 0‖) / 2 <
        ‖φ (θ 0) - (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction 0‖ :=
    measurePreserving_evalZero'.quasiMeasurePreserving.tendsto_ae hae
  refine ⟨0, zero_mem_unitPolydisc 2,
    (1 - ‖(TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction 0‖) / 2, by linarith, ?_⟩
  filter_upwards [coeFn_liftDiskSymbol φ, hae2] with θ hθ h1
  have hsub : ψ.boundaryLp θ - ψ 0 =
      φ (θ 0) - (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction 0 := by
    rw [hbd, hθ, h0]
  rw [hsub]
  exact h1

/-- **Example 7 (Section 3).** Every non-constant 1D inner function lifts to a translation
generalized inner function in $H^\infty(\mathbb{D}^2)$. -/
theorem isTranslationGeneralizedInner_liftDiskHInfty
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : IsNonconstantInnerMultiplier φ) :
    (liftDiskHInfty
      hφ.isInnerMultiplier.mem_hardyMultiplierAlgebra).IsTranslationGeneralizedInner :=
  isTranslationGeneralizedInner_of_eq_liftDiskSymbol hφ _
    (boundaryLp_liftDiskHInfty hφ.isInnerMultiplier.mem_hardyMultiplierAlgebra)
    (liftDiskHInfty_apply_of_mem hφ.isInnerMultiplier.mem_hardyMultiplierAlgebra
      (zero_mem_unitPolydisc 2))

/-- **Proposition 8 (Universal Translation for Non-Constant 1D Inner Symbols).** If
$\varphi \in H^\infty(\mathbb{D})$ is a non-constant inner function, then $T_\varphi^*$ admits a
scalar translation $T_\varphi^* - \overline{\varphi(0)} I$ that is universal on $H^2(\mathbb{D}^2)$.
-/
theorem exists_isUniversal_adjoint_bidiskToeplitz_sub_smul
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : IsNonconstantInnerMultiplier φ) :
    ∃ c : ℂ,
      ((polydiscToeplitz 2 (liftDiskSymbol φ))† -
        c • ContinuousLinearMap.id ℂ BidiskHardySpace).IsUniversal := by
  have hφ_alg := hφ.isInnerMultiplier.mem_hardyMultiplierAlgebra
  obtain ⟨z₀, _, huniv⟩ := exists_isUniversal_adjoint_sub_smul_of_isTranslationGeneralizedInner
    (by norm_num : 1 < 2) (isTranslationGeneralizedInner_liftDiskHInfty hφ)
  rw [boundaryLp_liftDiskHInfty hφ_alg] at huniv
  exact ⟨star (liftDiskHInfty hφ_alg z₀), huniv⟩

/-- **Counterexample for constant unimodular symbols.** No constant unimodular symbol
$\varphi(z) \equiv c$ ($|c| = 1$) is a translation generalized inner function. -/
theorem not_isTranslationGeneralizedInner_liftDiskHInfty_const {c : ℂ} (hc : ‖c‖ = 1) :
    ¬ PolydiscHInfty.IsTranslationGeneralizedInner
      (liftDiskHInfty (isInnerMultiplier_const hc).mem_hardyMultiplierAlgebra) := by
  have hφ_alg := (isInnerMultiplier_const hc).mem_hardyMultiplierAlgebra
  rintro ⟨z₀, hz₀, δ, hδ, hae⟩
  have hval : liftDiskHInfty hφ_alg z₀ = c := by
    rw [liftDiskHInfty_apply_of_mem hφ_alg hz₀, TauCeti.toeplitz_const, smul_apply,
      ContinuousLinearMap.id_apply, TauCeti.HardySpace.diskFunction_smul,
      TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]
  have hbd : (liftDiskHInfty hφ_alg).boundaryLp = Lp.const ∞ (torusHaar 2) c := by
    rw [boundaryLp_liftDiskHInfty hφ_alg, liftDiskSymbol_const]
  have hfalse : ∀ᵐ θ ∂torusHaar 2, δ < (0 : ℝ) := by
    filter_upwards [hae, Lp.coeFn_const ∞ (torusHaar 2) c] with θ h1 h2
    rw [hbd, h2, Function.const_apply, hval, sub_self, norm_zero] at h1
    exact h1
  obtain ⟨θ, hθ⟩ := hfalse.exists
  linarith

/-- **Counterexample for scalar translations of constant-symbol Toeplitz operators.** For any
constant unimodular symbol $c$ ($|c| = 1$) and any $\mu \in \mathbb{C}$, $T_c^* + \mu I =
(\overline{c} + \mu) I$ is never universal on $H^2(\mathbb{D}^2)$. -/
theorem not_isUniversal_adjoint_bidiskToeplitz_const_add_smul {c : ℂ} (μ : ℂ) :
    ¬ (((polydiscToeplitz 2 (liftDiskSymbol (Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) c)))†) +
        μ • ContinuousLinearMap.id ℂ BidiskHardySpace).IsUniversal := by
  have hop :
      ((polydiscToeplitz 2 (liftDiskSymbol (Lp.const ∞ μT c)))†) +
        μ • ContinuousLinearMap.id ℂ BidiskHardySpace =
      (star c + μ) • ContinuousLinearMap.id ℂ BidiskHardySpace := by
    rw [liftDiskSymbol_const, polydiscToeplitz_const, LinearIsometryEquiv.map_smulₛₗ,
      ContinuousLinearMap.adjoint_id, ← RCLike.star_def, add_smul]
  rw [hop]
  intro huniv
  have hinf := not_finiteDimensional_polydiscHardySpace (by norm_num : 1 ≤ 2)
  have : Nontrivial BidiskHardySpace :=
    ⟨⟨polydiscHardyBasis 2 0, 0, (polydiscHardyBasis 2).orthonormal.ne_zero 0⟩⟩
  by_cases h0 : star c + μ = 0
  · rw [h0, zero_smul] at huniv
    exact ContinuousLinearMap.not_isUniversal_zero huniv
  · have hunit : IsUnit ((star c + μ) • ContinuousLinearMap.id ℂ BidiskHardySpace) :=
      ⟨⟨(star c + μ) • ContinuousLinearMap.id ℂ BidiskHardySpace,
        (star c + μ)⁻¹ • ContinuousLinearMap.id ℂ BidiskHardySpace,
        ContinuousLinearMap.ext fun x ↦ by
          simp only [mul_apply_eq_comp, one_apply_eq_self, smul_apply,
            ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ h0, one_smul],
        ContinuousLinearMap.ext fun x ↦ by
          simp only [mul_apply_eq_comp, one_apply_eq_self, smul_apply,
            ContinuousLinearMap.id_apply, smul_smul, inv_mul_cancel₀ h0, one_smul]⟩,
        rfl⟩
    exact huniv.not_isUnit hinf hunit

/-! ### Section 3: Invariant Subspaces of $T_\varphi^*|_M$ and Sufficient Conditions for the ISP -/

private lemma sliceCoord_mem_invtSubmodule_of_mem
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {M : Submodule ℂ BidiskHardySpace}
    (hM : M ∈ Module.End.invtSubmodule ((polydiscToeplitz 2 (liftDiskSymbol φ))†).toLinearMap)
    (n : ℕ) :
    M.map (sliceCoord n).toLinearMap ∈
      Module.End.invtSubmodule ((TauCeti.toeplitz φ)†).toLinearMap := by
  rintro _ ⟨g, hgM, rfl⟩
  change ((TauCeti.toeplitz φ)†) (sliceCoord n g) ∈ M.map (sliceCoord n).toLinearMap
  rw [← sliceCoord_adjoint_bidiskToeplitz_liftDiskSymbol φ n g]
  exact ⟨((polydiscToeplitz 2 (liftDiskSymbol φ))†) g, hM hgM, rfl⟩

/-- **Lemma 12 (Closed $t_\varphi^*$-Invariant Closure of $P_n(M)$).** If
$\varphi \in L^\infty(\mathbb{T})$ and $M \subseteq H^2(\mathbb{D}^2)$ is a closed
$T_\varphi^*$-invariant subspace, then there exists a closed $t_\varphi^*$-invariant subspace
$V \subseteq H^2(\mathbb{D})$ such that $P_n(M) \subseteq V w^n$ and $P_n(M)$ is dense in $V w^n$.
-/
theorem exists_closedInvariant_dense_bidiskSliceProj
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {M : Submodule ℂ BidiskHardySpace}
    (hM : ((polydiscToeplitz 2 (liftDiskSymbol φ))†).IsClosedInvariantSubspace M)
    (n : ℕ) :
    ∃ V : Submodule ℂ TauCeti.HardySpace,
      ((TauCeti.toeplitz φ)†).IsClosedInvariantSubspace V ∧
      M.map (bidiskSliceProj n).toLinearMap ≤ V.map (embedSlice n).toLinearMap ∧
      (V.map (embedSlice n).toLinearMap : Set BidiskHardySpace) ⊆
        closure (M.map (bidiskSliceProj n).toLinearMap : Set BidiskHardySpace) := by
  let V : Submodule ℂ TauCeti.HardySpace := (M.map (sliceCoord n).toLinearMap).topologicalClosure
  refine ⟨V,
    ContinuousLinearMap.IsClosedInvariantSubspace.topologicalClosure
      (sliceCoord_mem_invtSubmodule_of_mem hM.2 n), ?_, ?_⟩
  · rintro _ ⟨g, hgM, rfl⟩
    exact ⟨sliceCoord n g, Submodule.le_topologicalClosure _ ⟨g, hgM, rfl⟩, rfl⟩
  · rintro _ ⟨v, hvV, rfl⟩
    have hv_cl : v ∈ closure (M.map (sliceCoord n).toLinearMap : Set TauCeti.HardySpace) := hvV
    have hmap := image_closure_subset_closure_image (embedSlice n).continuous ⟨v, hv_cl, rfl⟩
    refine closure_mono ?_ hmap
    rintro _ ⟨_, ⟨g, hgM, rfl⟩, rfl⟩
    exact ⟨g, hgM, rfl⟩

/-- **Theorem 13 (Finite-Dimensional Slice Projection Criterion).** Let
$\varphi \in L^\infty(\mathbb{T})$ and let $M \subseteq H^2(\mathbb{D}^2)$ be a closed
$T_\varphi^*$-invariant subspace with $\dim M > 1$. If there exists $n \in \mathbb{N}$ such that
$P_n(M)$ is finite-dimensional and nonzero, then $T_\varphi^*|_M$ admits a proper nonzero closed
invariant subspace. -/
theorem exists_isProperNonzeroClosedInvariant_of_finrank_bidiskSliceProj_pos
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {M : Submodule ℂ BidiskHardySpace}
    (hM : ((polydiscToeplitz 2 (liftDiskSymbol φ))†).IsClosedInvariantSubspace M)
    (hrank : 1 < Module.rank ℂ M) (n : ℕ)
    (hfin : FiniteDimensional ℂ (M.map (bidiskSliceProj n).toLinearMap))
    (hne : M.map (bidiskSliceProj n).toLinearMap ≠ ⊥) :
    ∃ N : Submodule ℂ M,
      (((polydiscToeplitz 2 (liftDiskSymbol φ))†).restrictInvariant
        hM.2).IsProperNonzeroClosedInvariant N := by
  let T : BidiskHardySpace →L[ℂ] BidiskHardySpace := (polydiscToeplitz 2 (liftDiskSymbol φ))†
  let V₀ : Submodule ℂ TauCeti.HardySpace := M.map (sliceCoord n).toLinearMap
  have hV₀_inv : V₀ ∈ Module.End.invtSubmodule ((TauCeti.toeplitz φ)†).toLinearMap :=
    sliceCoord_mem_invtSubmodule_of_mem hM.2 n
  have hV₀_ne : V₀ ≠ ⊥ := fun hbot ↦ hne <| by
    rw [eq_bot_iff]
    rintro _ ⟨g, hgM, rfl⟩
    have h0 : sliceCoord n g ∈ (⊥ : Submodule ℂ TauCeti.HardySpace) := hbot ▸ ⟨g, hgM, rfl⟩
    rw [Submodule.mem_bot] at h0
    change bidiskSliceProj n g ∈ (⊥ : Submodule ℂ BidiskHardySpace)
    rw [Submodule.mem_bot, bidiskSliceProj_def, h0, map_zero]
  have hV₀_fin : FiniteDimensional ℂ V₀ := by
    have : FiniteDimensional ℂ (M.map (bidiskSliceProj n).toLinearMap) := hfin
    let ι : V₀ →ₗ[ℂ] M.map (bidiskSliceProj n).toLinearMap :=
      { toFun := fun v ↦ ⟨embedSlice n v.1, by
          rcases v.2 with ⟨g, hgM, hgv⟩
          refine ⟨g, hgM, ?_⟩
          change embedSlice n (sliceCoord n g) = embedSlice n v.1
          exact congrArg (embedSlice n) hgv⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    exact FiniteDimensional.of_injective ι fun u v huv ↦
      Subtype.ext ((embedSlice n).injective (congrArg Subtype.val huv))
  have : Nontrivial V₀ := by
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV₀_ne
    exact ⟨⟨⟨u, hu⟩, 0, fun h ↦ hu0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨μ, hμ⟩ :=
    Module.End.exists_eigenvalue (((TauCeti.toeplitz φ)†).restrictInvariant hV₀_inv).toLinearMap
  obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
  have hu0 : (u : TauCeti.HardySpace) ≠ 0 := fun h ↦ hu.2 (Subtype.ext h)
  have hu_eig :
      ((TauCeti.toeplitz φ)†) (u : TauCeti.HardySpace) = μ • (u : TauCeti.HardySpace) := by
    simpa using congrArg Subtype.val hu.apply_eq_smul
  rcases u.2 with ⟨g, hgM, hgu⟩
  have hgu' : sliceCoord n g = (u : TauCeti.HardySpace) := hgu
  have hg0 : g ≠ 0 := fun h ↦ hu0 (by rw [← hgu', h, map_zero])
  let h : BidiskHardySpace := T g - μ • g
  have hhM : h ∈ M := M.sub_mem (hM.2 hgM) (M.smul_mem μ hgM)
  have hh_slice : sliceCoord n h = 0 := by
    dsimp only [h, T]
    rw [map_sub, map_smul, sliceCoord_adjoint_bidiskToeplitz_liftDiskSymbol, hgu', hu_eig, sub_self]
  by_cases hh0 : h = 0
  · have hg_eig : T g = μ • g := sub_eq_zero.mp hh0
    let gM : M := ⟨g, hgM⟩
    have hgM0 : gM ≠ 0 := fun h0 ↦ hg0 (congrArg Subtype.val h0)
    let N : Submodule ℂ M := Submodule.span ℂ {gM}
    have hN_inv : N ∈ Module.End.invtSubmodule (T.restrictInvariant hM.2).toLinearMap := by
      intro x hx
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      change (T.restrictInvariant hM.2) (c • gM) ∈ N
      rw [map_smul, show T.restrictInvariant hM.2 gM = μ • gM from Subtype.ext hg_eig]
      exact N.smul_mem c (N.smul_mem μ (Submodule.mem_span_singleton_self gM))
    refine ⟨N, ⟨Submodule.isClosed_of_finiteDimensional N, hN_inv⟩,
      fun hbot ↦ hgM0 ((Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.mem_span_singleton_self gM)),
      fun htop ↦ ?_⟩
    have hfinN : Module.finrank ℂ N = 1 := finrank_span_singleton hgM0
    have hrankN : Module.rank ℂ N = 1 := by
      rw [← Module.finrank_eq_rank ℂ N, hfinN, Nat.cast_one]
    rw [htop, rank_top] at hrankN
    exact not_lt_of_ge hrankN.le hrank
  · let K : Submodule ℂ BidiskHardySpace := ContinuousLinearMap.closedCyclicSubspace T h
    have hK_inv : T.IsClosedInvariantSubspace K :=
      ContinuousLinearMap.isClosedInvariantSubspace_closedCyclicSubspace T h
    have hKM : K ≤ M := (ContinuousLinearMap.closedCyclicSubspace_le_iff hM).mpr hhM
    have hK_ker : K ≤ (bidiskSliceProj n).ker := by
      dsimp only [K]
      rw [ContinuousLinearMap.closedCyclicSubspace_def]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (bidiskSliceProj n).isClosed_ker
      rintro _ ⟨k, rfl⟩
      change bidiskSliceProj n ((T ^ k) h) = 0
      rw [bidiskSliceProj_def]
      dsimp only [T]
      rw [sliceCoord_adjoint_bidiskToeplitz_liftDiskSymbol_pow, hh_slice, map_zero, map_zero]
    have hg_not_K : g ∉ K := fun hgK ↦ by
      have hk0 : bidiskSliceProj n g = 0 := hK_ker hgK
      rw [bidiskSliceProj_def, hgu'] at hk0
      exact hu0 ((embedSlice n).injective (by simpa using hk0))
    let N : Submodule ℂ M := K.comap M.subtype
    have hN_map : N.map M.subtype = K := Submodule.map_comap_eq_self (by simpa using hKM)
    refine ⟨N, (ContinuousLinearMap.isClosedInvariantSubspace_map_subtype_iff hM N).mp
      (hN_map ▸ hK_inv), fun hbot ↦ hh0 ?_, fun htop ↦ hg_not_K ?_⟩
    · have hm_bot : (⟨h, hhM⟩ : M) ∈ (⊥ : Submodule ℂ M) := by
        rw [← hbot]; change h ∈ K; exact ContinuousLinearMap.self_mem_closedCyclicSubspace T h
      exact congrArg Subtype.val ((Submodule.mem_bot ℂ).mp hm_bot)
    · rw [← hN_map, htop, Submodule.map_top, Submodule.range_subtype]
      exact hgM

/-- **Zero-slice counterexample for Theorem 13 when $P_n(M) = \{0\}$.** On the reducing slice
subspace $M = H_1 = H^2(z) w$, we have $P_0(H_1) = \{0\}$ (so $\dim P_0(H_1) = 0 < \infty$),
whereas $T_\varphi^*|_{H_1}$ is unitarily equivalent to $t_\varphi^*$ on $H^2(\mathbb{D})$. -/
theorem bidiskSliceProj_zero_bidiskSliceSubspace_one_eq_bot :
    (bidiskSliceSubspace 1).map (bidiskSliceProj 0).toLinearMap = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨g, hg, rfl⟩
  rw [← range_embedSlice 1] at hg
  rcases hg with ⟨f, rfl⟩
  simp [bidiskSliceProj_apply_embedSlice_of_ne (by omega : (1 : ℕ) ≠ 0)]

/-- **Post-Theorem 13 Example.** If $g \in H^2(\mathbb{D})$ has an infinite-dimensional closed
$t_\varphi^*$-cyclic subspace and $0 < |\lambda| < 1$, then $f = \sum_{n=0}^\infty \lambda^n
(g w^n) \in H^2(\mathbb{D}^2)$ generates a proper closed $T_\varphi^*$-invariant subspace
$M = V_{T_\varphi^*, f} \neq H^2(\mathbb{D}^2)$ with $\dim P_n(M) = \infty$ for all $n$. -/
theorem exists_infiniteDimensional_bidiskSliceProj_and_ne_top
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {g : TauCeti.HardySpace}
    (hg_inf : ¬ FiniteDimensional ℂ
      (ContinuousLinearMap.closedCyclicSubspace ((TauCeti.toeplitz φ)†) g))
    {c : ℂ} (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1) :
    ∃ M : Submodule ℂ BidiskHardySpace,
      ((polydiscToeplitz 2 (liftDiskSymbol φ))†).IsClosedInvariantSubspace M ∧
      M ≠ ⊤ ∧
      ∀ n : ℕ, ¬ FiniteDimensional ℂ (M.map (bidiskSliceProj n).toLinearMap) := by
  let T : BidiskHardySpace →L[ℂ] BidiskHardySpace := (polydiscToeplitz 2 (liftDiskSymbol φ))†
  have hgeom : Summable (fun n : ℕ ↦ ‖c‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg c) hc1
  have hterm_sum : Summable (fun n : ℕ ↦ (c ^ n) • embedSlice n g) :=
    Summable.of_norm_bounded (hgeom.mul_right ‖g‖) fun n ↦ by
      rw [norm_smul, norm_pow, (embedSlice n).norm_map]
  let f : BidiskHardySpace := ∑' n : ℕ, (c ^ n) • embedSlice n g
  have hslice_f (n : ℕ) : sliceCoord n f = (c ^ n) • g := by
    rw [(sliceCoord n).map_tsum hterm_sum, tsum_eq_single n fun m hm ↦ by
      rw [map_smul, sliceCoord_embedSlice_of_ne hm, smul_zero]]
    rw [map_smul, sliceCoord_embedSlice]
  let M : Submodule ℂ BidiskHardySpace := ContinuousLinearMap.closedCyclicSubspace T f
  have hM_inv : T.IsClosedInvariantSubspace M :=
    ContinuousLinearMap.isClosedInvariantSubspace_closedCyclicSubspace T f
  refine ⟨M, hM_inv, ?_, ?_⟩
  · intro htop
    let L : BidiskHardySpace →L[ℂ] TauCeti.HardySpace :=
      sliceCoord 1 - c • sliceCoord 0
    have hM_ker : M ≤ L.ker := by
      dsimp only [M]
      rw [ContinuousLinearMap.closedCyclicSubspace_def]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) L.isClosed_ker
      rintro _ ⟨k, rfl⟩
      change L ((T ^ k) f) = 0
      dsimp only [L, T]
      rw [sub_apply, smul_apply, sliceCoord_adjoint_bidiskToeplitz_liftDiskSymbol_pow,
        sliceCoord_adjoint_bidiskToeplitz_liftDiskSymbol_pow, hslice_f 1, hslice_f 0,
        pow_one, pow_zero, one_smul, map_smul, sub_self]
    have he01 : embedSlice 1 (TauCeti.hardyBasis 0) ∈ M := by rw [htop]; exact Submodule.mem_top
    have h0 : L (embedSlice 1 (TauCeti.hardyBasis 0)) = 0 := hM_ker he01
    dsimp only [L] at h0
    rw [sub_apply, smul_apply, sliceCoord_embedSlice,
      sliceCoord_embedSlice_of_ne (by omega : (1 : ℕ) ≠ 0), smul_zero, sub_zero] at h0
    exact TauCeti.hardyBasis.orthonormal.ne_zero 0 h0
  · intro n hfin
    have : FiniteDimensional ℂ (M.map (bidiskSliceProj n).toLinearMap) := hfin
    let Vn : Submodule ℂ TauCeti.HardySpace := M.map (sliceCoord n).toLinearMap
    have hVn_fin : FiniteDimensional ℂ Vn := by
      let ι : Vn →ₗ[ℂ] M.map (bidiskSliceProj n).toLinearMap :=
        { toFun := fun v ↦ ⟨embedSlice n v.1, by
            rcases v.2 with ⟨x, hxM, hxv⟩
            refine ⟨x, hxM, ?_⟩
            change embedSlice n (sliceCoord n x) = embedSlice n v.1
            exact congrArg (embedSlice n) hxv⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
      exact FiniteDimensional.of_injective ι fun u v huv ↦
        Subtype.ext ((embedSlice n).injective (congrArg Subtype.val huv))
    have hVn_cl : IsClosed (Vn : Set TauCeti.HardySpace) :=
      Submodule.isClosed_of_finiteDimensional Vn
    have hcn : c ^ n ≠ 0 := pow_ne_zero n (norm_pos_iff.mp hc0)
    have hcyc_le : ContinuousLinearMap.closedCyclicSubspace ((TauCeti.toeplitz φ)†) g ≤ Vn := by
      rw [ContinuousLinearMap.closedCyclicSubspace_def]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hVn_cl
      rintro _ ⟨k, rfl⟩
      have hmem : sliceCoord n ((T ^ k) f) ∈ Vn :=
        ⟨(T ^ k) f, ContinuousLinearMap.pow_mem_closedCyclicSubspace T f k, rfl⟩
      dsimp only [T] at hmem
      rw [sliceCoord_adjoint_bidiskToeplitz_liftDiskSymbol_pow, hslice_f n, map_smul] at hmem
      simpa [smul_smul, inv_mul_cancel₀ hcn] using Vn.smul_mem (c ^ n)⁻¹ hmem
    have : FiniteDimensional ℂ
        (ContinuousLinearMap.closedCyclicSubspace ((TauCeti.toeplitz φ)†) g) :=
      FiniteDimensional.of_injective (Submodule.inclusion hcyc_le)
        (Submodule.inclusion_injective hcyc_le)
    exact hg_inf this

/-- **Theorem 14 (Closed Infinite-Dimensional Slice Projection Criterion).** Let
$\varphi \in L^\infty(\mathbb{T})$ and let $M \subseteq H^2(\mathbb{D}^2)$ be a closed
$T_\varphi^*$-invariant subspace such that for some $n \in \mathbb{N}$, $P_n(M)$ is closed and
infinite-dimensional. If every infinite-dimensional closed $t_\varphi^*$-invariant subspace of
$H^2(\mathbb{D})$ admits a proper nonzero closed invariant subspace, then $T_\varphi^*|_M$ admits a
proper nonzero closed invariant subspace. -/
theorem exists_isProperNonzeroClosedInvariant_of_isClosed_bidiskSliceProj
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {M : Submodule ℂ BidiskHardySpace}
    (hM : ((polydiscToeplitz 2 (liftDiskSymbol φ))†).IsClosedInvariantSubspace M)
    (n : ℕ) (hcl : IsClosed (M.map (bidiskSliceProj n).toLinearMap : Set BidiskHardySpace))
    (hinf : ¬ FiniteDimensional ℂ (M.map (bidiskSliceProj n).toLinearMap))
    (h1d : ∀ (V : Submodule ℂ TauCeti.HardySpace)
      (hV : ((TauCeti.toeplitz φ)†).IsClosedInvariantSubspace V), ¬ FiniteDimensional ℂ V →
        ∃ V₀ : Submodule ℂ V,
          (((TauCeti.toeplitz φ)†).restrictInvariant hV.2).IsProperNonzeroClosedInvariant V₀) :
    ∃ N : Submodule ℂ M,
      (((polydiscToeplitz 2 (liftDiskSymbol φ))†).restrictInvariant
        hM.2).IsProperNonzeroClosedInvariant N := by
  let T : BidiskHardySpace →L[ℂ] BidiskHardySpace := (polydiscToeplitz 2 (liftDiskSymbol φ))†
  let V : Submodule ℂ TauCeti.HardySpace := M.map (sliceCoord n).toLinearMap
  have hV_pre : (V : Set TauCeti.HardySpace) =
      (embedSlice n) ⁻¹' (M.map (bidiskSliceProj n).toLinearMap : Set BidiskHardySpace) := by
    ext v
    simp only [SetLike.mem_coe, Set.mem_preimage, Submodule.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨g, hgM, rfl⟩; exact ⟨g, hgM, rfl⟩
    · rintro ⟨g, hgM, hgv⟩
      exact ⟨g, hgM, (embedSlice n).injective hgv⟩
  have hV_cl : IsClosed (V : Set TauCeti.HardySpace) := by
    rw [hV_pre]; exact hcl.preimage (embedSlice n).continuous
  have hV_inv : ((TauCeti.toeplitz φ)†).IsClosedInvariantSubspace V :=
    ⟨hV_cl, sliceCoord_mem_invtSubmodule_of_mem hM.2 n⟩
  have hV_inf : ¬ FiniteDimensional ℂ V := fun hfin ↦ by
    have : FiniteDimensional ℂ V := hfin
    let eV : V →ₗ[ℂ] M.map (bidiskSliceProj n).toLinearMap :=
      { toFun := fun v ↦ ⟨embedSlice n v.1, by
          rcases v.2 with ⟨g, hgM, hgv⟩
          refine ⟨g, hgM, ?_⟩
          change embedSlice n (sliceCoord n g) = embedSlice n v.1
          exact congrArg (embedSlice n) hgv⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    have heV_surj : Function.Surjective eV := by
      rintro ⟨_, g, hgM, rfl⟩
      exact ⟨⟨sliceCoord n g, ⟨g, hgM, rfl⟩⟩, rfl⟩
    exact hinf (Module.Finite.of_surjective eV heV_surj)
  obtain ⟨V₀, hV₀_inv, hV₀_bot, hV₀_top⟩ := h1d V hV_inv hV_inf
  let V₁ : Submodule ℂ TauCeti.HardySpace := V₀.map V.subtype
  have hV₁_inv : ((TauCeti.toeplitz φ)†).IsClosedInvariantSubspace V₁ :=
    (ContinuousLinearMap.isClosedInvariantSubspace_map_subtype_iff hV_inv V₀).mpr hV₀_inv
  have hV₁_ne_bot : V₁ ≠ ⊥ := fun hbot ↦ hV₀_bot <| eq_bot_iff.mpr fun x hx ↦
    Subtype.ext (show (x : TauCeti.HardySpace) ∈ (⊥ : Submodule ℂ TauCeti.HardySpace) from
      hbot ▸ ⟨x, hx, rfl⟩)
  have hV₁_lt_V : V₁ < V := lt_of_le_of_ne (by rintro _ ⟨x, -, rfl⟩; exact x.2) fun heq ↦
    hV₀_top <| eq_top_iff.mpr fun x _ ↦ by
      rcases (heq.symm ▸ x.2 : (x : TauCeti.HardySpace) ∈ V₁) with ⟨y, hy, hyx⟩
      exact (Subtype.ext hyx) ▸ hy
  let U : Submodule ℂ BidiskHardySpace := V₁.comap (sliceCoord n).toLinearMap
  have hU_inv : T.IsClosedInvariantSubspace U :=
    ⟨hV₁_inv.1.preimage (sliceCoord n).continuous, fun g hg ↦ by
      change sliceCoord n (T g) ∈ V₁
      dsimp only [T]
      rw [sliceCoord_adjoint_bidiskToeplitz_liftDiskSymbol]
      exact hV₁_inv.2 hg⟩
  let N : Submodule ℂ M := (M ⊓ U).comap M.subtype
  have hN_map : N.map M.subtype = M ⊓ U := Submodule.map_comap_eq_self (by simp)
  refine ⟨N,
    (ContinuousLinearMap.isClosedInvariantSubspace_map_subtype_iff hM N).mp
      (hN_map ▸ hM.inf hU_inv),
    fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · obtain ⟨v, hv₁, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV₁_ne_bot
    have hvV : v ∈ V := hV₁_lt_V.le hv₁
    rcases hvV with ⟨g, hgM, hgv⟩
    have hgv' : sliceCoord n g = v := hgv
    have hg_mem : g ∈ M ⊓ U := ⟨hgM, by change sliceCoord n g ∈ V₁; rw [hgv']; exact hv₁⟩
    have hm_bot : (⟨g, hgM⟩ : M) ∈ (⊥ : Submodule ℂ M) := by
      rw [← hbot]; change g ∈ M ⊓ U; exact hg_mem
    have hg_zero : g = 0 := congrArg Subtype.val ((Submodule.mem_bot ℂ).mp hm_bot)
    exact hv0 (by rw [← hgv', hg_zero, map_zero])
  · have hMU : M ⊓ U = M := by
      rw [← hN_map, htop, Submodule.map_top, Submodule.range_subtype]
    have hV_le_V₁ : V ≤ V₁ := by
      rintro _ ⟨g, hgM, hgv⟩
      rw [← hgv]
      exact inf_eq_left.mp hMU hgM
    exact not_le_of_gt hV₁_lt_V hV_le_V₁

/-- **Lemma 15 ($\ell^1$ Orbit Series Containment in $P_n(M)$).** If
$\varphi \in L^\infty(\mathbb{T})$ satisfies $\|\varphi\| \le 1$, $M \subseteq H^2(\mathbb{D}^2)$
is a closed $T_\varphi^*$-invariant subspace, $g \in M$, and
$\beta \in \ell^1(\mathbb{N}; \mathbb{C})$, then $J_{g_n, \varphi}(\beta) w^n \in P_n(M)$. -/
theorem embedSlice_diskOrbitSeriesCLM_mem_bidiskSliceProj
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : ‖φ‖ ≤ 1)
    {M : Submodule ℂ BidiskHardySpace}
    (hM : ((polydiscToeplitz 2 (liftDiskSymbol φ))†).IsClosedInvariantSubspace M)
    {g : BidiskHardySpace} (hgM : g ∈ M) (n : ℕ) (β : lp (fun _ : ℕ ↦ ℂ) 1) :
    embedSlice n (diskOrbitSeriesCLM φ hφ (sliceCoord n g) β) ∈
      M.map (bidiskSliceProj n).toLinearMap := by
  let T : BidiskHardySpace →L[ℂ] BidiskHardySpace := (polydiscToeplitz 2 (liftDiskSymbol φ))†
  have hT_le : ‖T‖ ≤ 1 := by
    dsimp only [T]
    rw [LinearIsometryEquiv.norm_map, norm_polydiscToeplitz, norm_liftDiskSymbol]
    exact hφ
  have hβ_sum : Summable (fun i : ℕ ↦ ‖β i‖) := by
    simpa using (lp.hasSum_norm (by norm_num : 0 < (1 : ℝ≥0∞).toReal) β).summable
  have hsum_norm : Summable (fun i : ℕ ↦ ‖(β i : ℂ) • ((T ^ i) g)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun i ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (norm_pow_apply_le_of_norm_le_one' hT_le i g)
          (norm_nonneg _))
      (hβ_sum.mul_right ‖g‖)
  let x : BidiskHardySpace := ∑' i : ℕ, (β i : ℂ) • ((T ^ i) g)
  have hxM : x ∈ M :=
    hM.1.mem_of_tendsto hsum_norm.of_norm.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun _ ↦ M.sum_mem fun i _ ↦ M.smul_mem (β i) ((hM.pow i).2 hgM))
  refine ⟨x, hxM, ?_⟩
  change bidiskSliceProj n x = embedSlice n (diskOrbitSeriesCLM φ hφ (sliceCoord n g) β)
  rw [bidiskSliceProj_def]
  congr 1
  rw [(sliceCoord n).map_tsum hsum_norm.of_norm, diskOrbitSeriesCLM_def]
  refine tsum_congr fun i ↦ ?_
  rw [map_smul, sliceCoord_adjoint_bidiskToeplitz_liftDiskSymbol_pow]

/-- **Theorem 16 (Non-Minimality Criterion via $J_{g, \varphi}$).** Let
$\varphi \in L^\infty(\mathbb{T})$ be an inner multiplier and let $M \subseteq H^2(\mathbb{D}^2)$
be a closed $T_\varphi^*$-invariant subspace with $\dim M > 1$. If for every nonzero
$g \in H^2(\mathbb{D})$ there exists a proper closed $t_\varphi^*$-invariant subspace
$U \subsetneq V_{t_\varphi^*, g}$ such that $U \cap J_{g, \varphi}(\ell^1(\mathbb{N}; \mathbb{C}))
\neq \{0\}$, then $M$ is not a minimal invariant subspace for $T_\varphi^*$. -/
theorem not_isMinimalInvariantSubspace_of_inter_diskOrbitSeriesCLM_ne_bot
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ_in : TauCeti.IsInnerMultiplier φ)
    {M : Submodule ℂ BidiskHardySpace}
    (hM : ((polydiscToeplitz 2 (liftDiskSymbol φ))†).IsClosedInvariantSubspace M)
    (hrank : 1 < Module.rank ℂ M)
    (hcrit : ∀ g : TauCeti.HardySpace, g ≠ 0 →
      ∃ U : Submodule ℂ TauCeti.HardySpace,
        ((TauCeti.toeplitz φ)†).IsClosedInvariantSubspace U ∧
        U < ContinuousLinearMap.closedCyclicSubspace ((TauCeti.toeplitz φ)†) g ∧
        (U ⊓ LinearMap.range
          (diskOrbitSeriesCLM φ hφ_in.norm_eq_one.le g).toLinearMap) ≠ ⊥) :
    ¬ ((polydiscToeplitz 2 (liftDiskSymbol φ))†).IsMinimalInvariantSubspace M := by
  intro hmin
  let T : BidiskHardySpace →L[ℂ] BidiskHardySpace := (polydiscToeplitz 2 (liftDiskSymbol φ))†
  have hex_n : ∃ n : ℕ, M.map (bidiskSliceProj n).toLinearMap ≠ ⊥ := by
    by_contra hall; push Not at hall
    have hM_bot : M = ⊥ := eq_bot_iff.mpr fun x hxM ↦ by
      rw [Submodule.mem_bot]
      refine eq_zero_of_forall_bidiskSliceProj_eq_zero fun n ↦ ?_
      have hm : bidiskSliceProj n x ∈ (⊥ : Submodule ℂ BidiskHardySpace) :=
        hall n ▸ ⟨x, hxM, rfl⟩
      exact (Submodule.mem_bot ℂ).mp hm
    rw [hM_bot, rank_bot] at hrank
    exact not_lt_of_ge zero_le_one hrank
  obtain ⟨n, hn_ne⟩ := hex_n
  by_cases hfin : FiniteDimensional ℂ (M.map (bidiskSliceProj n).toLinearMap)
  · obtain ⟨N, hN_inv, hN_bot, hN_top⟩ :=
      exists_isProperNonzeroClosedInvariant_of_finrank_bidiskSliceProj_pos hM hrank n hfin hn_ne
    rcases hmin.2.2 _
        ((ContinuousLinearMap.isClosedInvariantSubspace_map_subtype_iff hM N).mpr hN_inv)
        (by rintro _ ⟨x, -, rfl⟩; exact x.2) with hbot | htop
    · exact hN_bot (eq_bot_iff.mpr fun x hx ↦
        Subtype.ext (show (x : BidiskHardySpace) ∈ (⊥ : Submodule ℂ BidiskHardySpace) from
          hbot ▸ ⟨x, hx, rfl⟩))
    · exact hN_top (eq_top_iff.mpr fun x _ ↦ by
        rcases (htop.symm ▸ x.2 : (x : BidiskHardySpace) ∈ N.map M.subtype) with ⟨y, hy, hyx⟩
        exact (Subtype.ext hyx) ▸ hy)
  · have hex_f : ∃ f ∈ M, sliceCoord n f ≠ 0 := by
      by_contra hall; push Not at hall
      refine hn_ne (eq_bot_iff.mpr ?_)
      rintro _ ⟨f, hfM, hfeq⟩
      rw [Submodule.mem_bot, ← hfeq]
      change bidiskSliceProj n f = 0
      rw [bidiskSliceProj_def, hall f hfM, map_zero]
    obtain ⟨f, hfM, hg0⟩ := hex_f
    set g := sliceCoord n f
    obtain ⟨U, hU_inv, hU_lt, hU_inter⟩ := hcrit g hg0
    obtain ⟨u, hu_mem, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_inter
    rcases hu_mem with ⟨huU, β, hβu⟩
    have hu_slice : embedSlice n u ∈ M.map (bidiskSliceProj n).toLinearMap := by
      rw [← hβu]
      exact embedSlice_diskOrbitSeriesCLM_mem_bidiskSliceProj hφ_in.norm_eq_one.le hM hfM n β
    rcases hu_slice with ⟨h, hhM, hhu⟩
    let W : Submodule ℂ BidiskHardySpace := U.comap (sliceCoord n).toLinearMap
    have hW_inv : T.IsClosedInvariantSubspace W :=
      ⟨hU_inv.1.preimage (sliceCoord n).continuous, fun x hx ↦ by
        change sliceCoord n (T x) ∈ U
        dsimp only [T]
        rw [sliceCoord_adjoint_bidiskToeplitz_liftDiskSymbol]
        exact hU_inv.2 hx⟩
    rcases hmin.2.2 (M ⊓ W) (hM.inf hW_inv) inf_le_left with hbot | htop
    · have hhW : h ∈ W := by
        change sliceCoord n h ∈ U
        have h1 : sliceCoord n (bidiskSliceProj n h) = sliceCoord n (embedSlice n u) :=
          congrArg (sliceCoord n) hhu
        rw [bidiskSliceProj_def, sliceCoord_embedSlice, sliceCoord_embedSlice] at h1
        rwa [h1]
      have hh0 : h ∈ (⊥ : Submodule ℂ BidiskHardySpace) := hbot ▸ ⟨hhM, hhW⟩
      rw [Submodule.mem_bot] at hh0
      rw [hh0, map_zero] at hhu
      exact hu0 ((embedSlice n).injective (by simpa using hhu.symm))
    · have hM_le_W : M ≤ W := by
        intro x hxM
        have hx : x ∈ M ⊓ W := by rw [htop]; exact hxM
        exact hx.2
      have hcyc_le_U :
          ContinuousLinearMap.closedCyclicSubspace ((TauCeti.toeplitz φ)†) g ≤ U := by
        rw [ContinuousLinearMap.closedCyclicSubspace_le_iff hU_inv]
        exact hM_le_W hfM
      exact not_le_of_gt hU_lt hcyc_le_U

/-- **Theorem 17 (Sufficient Condition for the Invariant Subspace Problem).** If there exists a
non-constant inner function $\varphi \in H^\infty(\mathbb{D})$ such that for every nonzero
$g \in H^2(\mathbb{D})$ there exists a proper closed $t_\varphi^*$-invariant subspace
$U \subsetneq V_{t_\varphi^*, g}$ with $U \cap J_{g, \varphi}(\ell^1(\mathbb{N}; \mathbb{C}))
\neq \{0\}$, then `ContinuousLinearMap.HilbertSpaceISP` holds. -/
theorem hilbertSpaceISP_of_exists_nonconstantInnerMultiplier
    (hex : ∃ (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
      (hφ : IsNonconstantInnerMultiplier φ),
      ∀ g : TauCeti.HardySpace, g ≠ 0 →
        ∃ U : Submodule ℂ TauCeti.HardySpace,
          ((TauCeti.toeplitz φ)†).IsClosedInvariantSubspace U ∧
          U < ContinuousLinearMap.closedCyclicSubspace ((TauCeti.toeplitz φ)†) g ∧
          (U ⊓ LinearMap.range
            (diskOrbitSeriesCLM φ hφ.isInnerMultiplier.norm_eq_one.le g).toLinearMap) ≠ ⊥) :
    ContinuousLinearMap.HilbertSpaceISP := by
  obtain ⟨φ, hφ, hcrit⟩ := hex
  obtain ⟨c, huniv⟩ := exists_isUniversal_adjoint_bidiskToeplitz_sub_smul hφ
  rw [isInvariantSubspaceProblem_iff_forall_minimal_finrank_eq_one
    (not_finiteDimensional_polydiscHardySpace (by norm_num : 1 ≤ 2)) huniv]
  intro M hM_min_shift
  have hM_min :
      ((polydiscToeplitz 2 (liftDiskSymbol φ))†).IsMinimalInvariantSubspace M :=
    (ContinuousLinearMap.isMinimalInvariantSubspace_sub_smul_id_iff c).mp hM_min_shift
  have hrank_le : Module.rank ℂ M ≤ 1 := by
    by_contra hgt; push Not at hgt
    exact not_isMinimalInvariantSubspace_of_inter_diskOrbitSeriesCLM_ne_bot
      hφ.isInnerMultiplier hM_min.1 hgt hcrit hM_min
  have hM_fin : FiniteDimensional ℂ M := by
    refine Module.rank_lt_aleph0_iff.mp ?_
    exact lt_of_le_of_lt hrank_le Cardinal.one_lt_aleph0
  have : Nontrivial M := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM_min.2.1
    exact ⟨⟨⟨x, hx⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩
  have hpos : 0 < Module.finrank ℂ M := Module.finrank_pos
  have hfin_le : Module.finrank ℂ M ≤ 1 := by
    have h1 : (Module.finrank ℂ M : Cardinal) ≤ 1 := by
      rwa [Module.finrank_eq_rank ℂ M]
    exact_mod_cast h1
  omega

end Papers.arxiv_2309_03427

end
