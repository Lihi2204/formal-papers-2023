module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu, James C.
   McWilliams, "Optimal Parameterizing Manifolds for Anticipating Tipping Points and
   Higher-order Critical Transitions", arXiv:2307.06537v2, https://arxiv.org/abs/2307.06537v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06537.Defs
public import Papers.arxiv_2307_06537.BackwardForward
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Spectral Splitting, Adjoint Eigenbasis, and Modewise Parameterization

This module develops the biorthogonal spectral-splitting machinery, non-resonance bridges,
modewise backward-forward (BF) parameterization, and asymptotic homological limit from
Sections 2–3.2 of M. D. Chekroun, H. Liu, and J. C. McWilliams, *Optimal Parameterizing
Manifolds for Anticipating Tipping Points and Higher-order Critical Transitions*
(`arXiv:2307.06537v2`, compiled from `OPM_transitions_arXiv_v2.tex`), proved under standard Lean
axioms:

1. **Spectral projection operator wrappers**: `coarseLinearOp`, `smallLinearOp`, and
   `smallPolyMap`, together with smoothness (`contDiff_smallPolyMap`) and continuity
   (`continuous_smallPolyMap`).
2. **Spectral-splitting and adjoint eigenbasis helpers**: projector identities, action of
   `opExp` on eigenmodes, modewise backward ODE expansion (`Eq_p_soln`), and
   `IsBiorthogonalEigenbasis.adjoint_eigen`.
3. **Non-resonance bridge lemmas**: sufficient spectral conditions relating
   `SatisfiesNonResonance`, `SatisfiesSubsetNonResonance`, and `SatisfiesFullNonResonance`.
4. **BF system specializations and homological limit**: the unforced BF specialization
   `eq_h1_tau` (`Eq_BF`, `Eq_h1_tau`), the modewise multi-`τ` parameterization `opmMultiTauParam`
   (`Eq_Htau`, `Eq_app0`, `Eq_app2`), and convergence of the perturbed homological PDE
   `lemma_foundation_homological_pde_tendsto` (`Eq_homological_NDS`).

## Main declarations

- `Papers.arxiv_2307_06537.coarseLinearOp`
- `Papers.arxiv_2307_06537.smallLinearOp`
- `Papers.arxiv_2307_06537.smallPolyMap`
- `Papers.arxiv_2307_06537.contDiff_smallPolyMap`
- `Papers.arxiv_2307_06537.continuous_smallPolyMap`
- `Papers.arxiv_2307_06537.spectralCoarseProj_add_smallProj`
- `Papers.arxiv_2307_06537.IsBiorthogonalEigenbasis.adjoint_eigen`
- `Papers.arxiv_2307_06537.opExp_restrictScalars_eigen`
- `Papers.arxiv_2307_06537.bfBackwardSolConst_mode_expansion`
- `Papers.arxiv_2307_06537.satisfiesSubsetNonResonance_of_le_two`
- `Papers.arxiv_2307_06537.satisfiesSubsetNonResonance_of_re_nonneg`
- `Papers.arxiv_2307_06537.eq_h1_tau`
- `Papers.arxiv_2307_06537.opmMultiTauParam`
- `Papers.arxiv_2307_06537.opmMultiTauParam_const_tau`
- `Papers.arxiv_2307_06537.opmMultiTauParam_eq_sum_mode_integral`
- `Papers.arxiv_2307_06537.lemma_foundation_homological_pde_tendsto`

## Source correspondence

Corresponds to Section 2 (`Eq_Htau`, `Eq_app2`), Section 3.1 (`Eq_BF`, `Eq_h1_tau`, `Eq_app0`,
`Eq_homological_NDS`), and Section 3.2 (`Eq_p_soln`, `Thm_BF`, `Eq_NR`) in
`OPM_transitions_arXiv_v2.tex` (`arXiv:2307.06537v2`).

## Formalization notes

See `Papers/arxiv_2307_06537/README.md` (`## Formalization Notes`, Items 1 and 5) for the
missing small-scale projector `Π_s` and non-resonance requirement in `Eq_homological_NDS`
(`OPM_transitions_arXiv_v2.tex`, lines 354–361), repaired in
`lemma_foundation_homological_pde_tendsto`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_06537

open scoped InnerProductSpace Topology ContDiff Nat
open MeasureTheory NormedSpace Set Filter ContinuousLinearMap

/-! ### Spectral Projection Operator Wrappers -/

section ProjectionWrappers

/-- The coarse-scale linear operator `A_c = Π_c ∘ A` on `EuclideanSpace ℂ (Fin N)`. -/
def coarseLinearOp {N : ℕ} (A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  (spectralCoarseProj e eStar mc).comp A

/-- Definitional equality for `coarseLinearOp`. -/
lemma coarseLinearOp_def {N : ℕ} (A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ) :
    coarseLinearOp A e eStar mc = (spectralCoarseProj e eStar mc).comp A := by rfl

/-- Evaluation of `coarseLinearOp` at a vector `x`. -/
@[simp]
lemma coarseLinearOp_apply {N : ℕ} (A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ) (x : EuclideanSpace ℂ (Fin N)) :
    coarseLinearOp A e eStar mc x = spectralCoarseProj e eStar mc (A x) := by rfl

/-- The small-scale linear operator `A_s = Π_s ∘ A` on `EuclideanSpace ℂ (Fin N)`. -/
def smallLinearOp {N : ℕ} (A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  (spectralSmallProj e eStar mc).comp A

/-- Definitional equality for `smallLinearOp`. -/
lemma smallLinearOp_def {N : ℕ} (A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ) :
    smallLinearOp A e eStar mc = (spectralSmallProj e eStar mc).comp A := by rfl

/-- Evaluation of `smallLinearOp` at a vector `x`. -/
@[simp]
lemma smallLinearOp_apply {N : ℕ} (A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ) (x : EuclideanSpace ℂ (Fin N)) :
    smallLinearOp A e eStar mc x = spectralSmallProj e eStar mc (A x) := by rfl

/-- The small-scale polynomial nonlinearity `G_s(y) = Π_s G_k(y, ..., y)`. -/
def smallPolyMap {N k : ℕ}
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ)
    (y : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  spectralSmallProj e eStar mc (Gk (fun _ ↦ y))

/-- Definitional equality for `smallPolyMap`. -/
lemma smallPolyMap_def {N k : ℕ}
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ) :
    smallPolyMap Gk e eStar mc = fun y ↦ spectralSmallProj e eStar mc (Gk (fun _ ↦ y)) := by rfl

/-- Evaluation of `smallPolyMap` at a vector `y`. -/
@[simp]
lemma smallPolyMap_apply {N k : ℕ}
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ)
    (y : EuclideanSpace ℂ (Fin N)) :
    smallPolyMap Gk e eStar mc y = spectralSmallProj e eStar mc (Gk (fun _ ↦ y)) := by rfl

/-- `smallPolyMap Gk e eStar mc` is `ℝ`-smooth of any order `n` because `Gk` is a continuous
`ℂ`-multilinear map and `spectralSmallProj` is `ℂ`-linear. -/
theorem contDiff_smallPolyMap {N k : ℕ}
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (smallPolyMap Gk e eStar mc) := by
  have hdiag : ContDiff ℂ n (fun y : EuclideanSpace ℂ (Fin N) ↦ fun _ : Fin k ↦ y) :=
    contDiff_pi.2 fun _ ↦ contDiff_id
  have h : ContDiff ℂ n (smallPolyMap Gk e eStar mc) :=
    (spectralSmallProj e eStar mc).contDiff.comp (Gk.contDiff.comp hdiag)
  exact h.restrict_scalars ℝ

/-- `smallPolyMap Gk e eStar mc` is continuous. -/
theorem continuous_smallPolyMap {N k : ℕ}
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ) :
    Continuous (smallPolyMap Gk e eStar mc) :=
  (spectralSmallProj e eStar mc).continuous.comp (Gk.cont.comp (continuous_pi fun _ ↦
    continuous_id))

end ProjectionWrappers

/-! ### Part 1: Spectral-Splitting Helpers on `EuclideanSpace ℂ (Fin N)` -/

section SpectralHelpers

variable {N : ℕ}
variable {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
variable {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}

/-- The coarse and small spectral projectors partition the identity: `Π_c x + Π_s x = x`. -/
theorem spectralCoarseProj_add_smallProj (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) (x : EuclideanSpace ℂ (Fin N)) :
    spectralCoarseProj e eStar mc x + spectralSmallProj e eStar mc x = x := by
  obtain ⟨_, _, hexp⟩ := (isBiorthogonalEigenbasis_iff A lam e eStar).1 hA
  rw [spectralCoarseProj_apply, spectralSmallProj_apply]
  have hnot : Finset.univ.filter (fun j : Fin N ↦ mc ≤ j.val) =
      Finset.univ.filter (fun j : Fin N ↦ ¬ j.val < mc) := by ext j; simp [not_lt]
  rw [hnot, Finset.sum_filter_add_sum_filter_not]
  exact (hexp x).symm

/-- Coarse projector acts as the identity on coarse eigenmodes (`j < mc`). -/
theorem spectralCoarseProj_eigen_of_lt (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) {j : Fin N} (hj : j.val < mc) :
    spectralCoarseProj e eStar mc (e j) = e j := by
  obtain ⟨_, hbiorth, _⟩ := (isBiorthogonalEigenbasis_iff A lam e eStar).1 hA
  rw [spectralCoarseProj_apply, Finset.sum_eq_single j]
  · simp [hbiorth]
  · intro i _ hij; simp [hbiorth, hij.symm]
  · intro hmem; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) hmem

/-- Coarse projector annihilates small eigenmodes (`mc ≤ n`). -/
theorem spectralCoarseProj_eigen_of_ge (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) {n : Fin N} (hn : mc ≤ n.val) :
    spectralCoarseProj e eStar mc (e n) = 0 := by
  obtain ⟨_, hbiorth, _⟩ := (isBiorthogonalEigenbasis_iff A lam e eStar).1 hA
  rw [spectralCoarseProj_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' : i.val < mc := (Finset.mem_filter.1 hi).2
  simp [hbiorth, show n ≠ i from fun h ↦ by omega]

/-- Small projector annihilates coarse eigenmodes (`j < mc`). -/
theorem spectralSmallProj_eigen_of_lt (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) {j : Fin N} (hj : j.val < mc) :
    spectralSmallProj e eStar mc (e j) = 0 := by
  obtain ⟨_, hbiorth, _⟩ := (isBiorthogonalEigenbasis_iff A lam e eStar).1 hA
  rw [spectralSmallProj_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' : mc ≤ i.val := (Finset.mem_filter.1 hi).2
  simp [hbiorth, show j ≠ i from fun h ↦ by omega]

/-- Small projector acts as the identity on small eigenmodes (`mc ≤ n`). -/
theorem spectralSmallProj_eigen_of_ge (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) {n : Fin N} (hn : mc ≤ n.val) :
    spectralSmallProj e eStar mc (e n) = e n := by
  obtain ⟨_, hbiorth, _⟩ := (isBiorthogonalEigenbasis_iff A lam e eStar).1 hA
  rw [spectralSmallProj_apply, Finset.sum_eq_single n]
  · simp [hbiorth]
  · intro i _ hin; simp [hbiorth, hin.symm]
  · intro hmem; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ n, hn⟩) hmem

/-- Coarse spectral projection is idempotent: `Π_c (Π_c x) = Π_c x`. -/
theorem spectralCoarseProj_idem (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) (x : EuclideanSpace ℂ (Fin N)) :
    spectralCoarseProj e eStar mc (spectralCoarseProj e eStar mc x) =
      spectralCoarseProj e eStar mc x := by
  conv_lhs => arg 2; rw [spectralCoarseProj_apply]
  rw [map_sum, spectralCoarseProj_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [map_smul, spectralCoarseProj_eigen_of_lt hA mc (Finset.mem_filter.1 hj).2]

/-- Small spectral projection is idempotent: `Π_s (Π_s x) = Π_s x`. -/
theorem spectralSmallProj_idem (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) (x : EuclideanSpace ℂ (Fin N)) :
    spectralSmallProj e eStar mc (spectralSmallProj e eStar mc x) =
      spectralSmallProj e eStar mc x := by
  conv_lhs => arg 2; rw [spectralSmallProj_apply]
  rw [map_sum, spectralSmallProj_apply]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [map_smul, spectralSmallProj_eigen_of_ge hA mc (Finset.mem_filter.1 hn).2]

/-- `x ∈ range Π_c` if and only if `Π_c x = x`. -/
theorem mem_range_spectralCoarseProj_iff (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) (x : EuclideanSpace ℂ (Fin N)) :
    x ∈ Set.range (spectralCoarseProj e eStar mc) ↔ spectralCoarseProj e eStar mc x = x :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ spectralCoarseProj_idem hA mc y, fun hx ↦ ⟨x, hx⟩⟩

/-- Mode coordinates of `Π_c x`. -/
theorem inner_eStar_spectralCoarseProj (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) (j : Fin N) (x : EuclideanSpace ℂ (Fin N)) :
    inner ℂ (eStar j) (spectralCoarseProj e eStar mc x) =
      if j.val < mc then inner ℂ (eStar j) x else 0 := by
  obtain ⟨_, hbiorth, _⟩ := (isBiorthogonalEigenbasis_iff A lam e eStar).1 hA
  rw [spectralCoarseProj_apply, inner_sum]
  simp_rw [inner_smul_right, hbiorth, mul_ite, mul_one, mul_zero]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hmem; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) hmem
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [show i ≠ j from fun h ↦ hj (h ▸ (Finset.mem_filter.1 hi).2)]

/-- Mode coordinates of `Π_s x`. -/
theorem inner_eStar_spectralSmallProj (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) (n : Fin N) (x : EuclideanSpace ℂ (Fin N)) :
    inner ℂ (eStar n) (spectralSmallProj e eStar mc x) =
      if mc ≤ n.val then inner ℂ (eStar n) x else 0 := by
  obtain ⟨_, hbiorth, _⟩ := (isBiorthogonalEigenbasis_iff A lam e eStar).1 hA
  rw [spectralSmallProj_apply, inner_sum]
  simp_rw [inner_smul_right, hbiorth, mul_ite, mul_one, mul_zero]
  split_ifs with hn
  · rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hin; simp [hin]
    · intro hmem; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ n, hn⟩) hmem
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [show i ≠ n from fun h ↦ hn (h ▸ (Finset.mem_filter.1 hi).2)]

/-- Each biorthogonal basis element `eStar j` is an eigenvector of the Hilbert-space adjoint
`A†` with conjugate eigenvalue `conj (lam j)`. -/
theorem IsBiorthogonalEigenbasis.adjoint_eigen (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (j : Fin N) :
    ContinuousLinearMap.adjoint A (eStar j) = (starRingEnd ℂ (lam j)) • eStar j := by
  obtain ⟨hAe, hbiorth, hexp⟩ := (isBiorthogonalEigenbasis_iff A lam e eStar).1 hA
  refine ext_inner_right ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_smul_left, starRingEnd_self_apply]
  have hAv : A v = ∑ i : Fin N, (inner ℂ (eStar i) v * lam i) • e i := by
    calc A v = A (∑ i : Fin N, inner ℂ (eStar i) v • e i) := by rw [← hexp v]
      _ = ∑ i : Fin N, (inner ℂ (eStar i) v * lam i) • e i := by
          simp only [map_sum, map_smul, hAe, smul_smul]
  rw [hAv]
  simp only [inner_sum, inner_smul_right, hbiorth, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro i _ hij; simp [hij]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

/-- Action of `A_c = Π_c ∘ A` on coarse eigenmodes (`j < mc`). -/
theorem coarseOp_eigen_of_lt (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) {j : Fin N} (hj : j.val < mc) :
    ((spectralCoarseProj e eStar mc).comp A) (e j) = lam j • e j := by
  obtain ⟨hAe, _, _⟩ := (isBiorthogonalEigenbasis_iff A lam e eStar).1 hA
  rw [comp_apply, hAe, map_smul, spectralCoarseProj_eigen_of_lt hA mc hj]

/-- Action of `A_c = Π_c ∘ A` on small eigenmodes (`mc ≤ n`). -/
theorem coarseOp_eigen_of_ge (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) {n : Fin N} (hn : mc ≤ n.val) :
    ((spectralCoarseProj e eStar mc).comp A) (e n) = 0 := by
  obtain ⟨hAe, _, _⟩ := (isBiorthogonalEigenbasis_iff A lam e eStar).1 hA
  rw [comp_apply, hAe, map_smul, spectralCoarseProj_eigen_of_ge hA mc hn, smul_zero]

/-- Action of `A_s = Π_s ∘ A` on small eigenmodes (`mc ≤ n`). -/
theorem smallOp_eigen_of_ge (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) {n : Fin N} (hn : mc ≤ n.val) :
    ((spectralSmallProj e eStar mc).comp A) (e n) = lam n • e n := by
  obtain ⟨hAe, _, _⟩ := (isBiorthogonalEigenbasis_iff A lam e eStar).1 hA
  rw [comp_apply, hAe, map_smul, spectralSmallProj_eigen_of_ge hA mc hn]

/-- Action of `A_s = Π_s ∘ A` on coarse eigenmodes (`j < mc`). -/
theorem smallOp_eigen_of_lt (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) {j : Fin N} (hj : j.val < mc) :
    ((spectralSmallProj e eStar mc).comp A) (e j) = 0 := by
  obtain ⟨hAe, _, _⟩ := (isBiorthogonalEigenbasis_iff A lam e eStar).1 hA
  rw [comp_apply, hAe, map_smul, spectralSmallProj_eigen_of_lt hA mc hj, smul_zero]

/-- Action of the real-time operator exponential `opExp (B.restrictScalars ℝ) t` on any
complex eigenvector `B v = μ • v`. -/
theorem opExp_restrictScalars_eigen
    (B : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    {v : EuclideanSpace ℂ (Fin N)} {μ : ℂ} (hv : B v = μ • v) (t : ℝ) :
    opExp (B.restrictScalars ℝ) t v = Complex.exp ((t : ℂ) * μ) • v := by
  let u : ℝ → EuclideanSpace ℂ (Fin N) := fun s ↦ Complex.exp ((s : ℂ) * μ) • v
  have hu0 : u 0 = v := by simp [u]
  have hud : ∀ s : ℝ, HasDerivAt u ((B.restrictScalars ℝ) (u s) + (0 : ℝ → _) s) s := by
    intro s
    have hmul : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * μ) μ s := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const μ
    have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp ((r : ℂ) * μ))
        (Complex.exp ((s : ℂ) * μ) * μ) s := by simpa using hmul.cexp
    convert hexp.smul_const v using 1
    change B (Complex.exp ((s : ℂ) * μ) • v) + 0 = (Complex.exp ((s : ℂ) * μ) * μ) • v
    rw [add_zero, map_smul, hv, smul_smul]
  have heq := eq_bfBackwardSol_of_hasDerivAt (B.restrictScalars ℝ) continuous_zero hu0 hud
  simpa [u, bfBackwardSol_zero_forcing] using (congrFun heq t).symm

/-- `opExp (B.restrictScalars ℝ) t` is `ℂ`-homogeneous for any `ℂ`-linear operator `B`. -/
theorem opExp_restrictScalars_smul
    (B : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (t : ℝ) (c : ℂ) (v : EuclideanSpace ℂ (Fin N)) :
    opExp (B.restrictScalars ℝ) t (c • v) = c • opExp (B.restrictScalars ℝ) t v := by
  let u2 : ℝ → EuclideanSpace ℂ (Fin N) := fun s ↦ c • opExp (B.restrictScalars ℝ) s v
  have hu20 : u2 0 = c • v := by simp [u2, opExp_apply]
  have hu2d : ∀ s : ℝ, HasDerivAt u2 ((B.restrictScalars ℝ) (u2 s) + (0 : ℝ → _) s) s := by
    intro s
    have hdv : HasDerivAt (fun r ↦ opExp (B.restrictScalars ℝ) r v)
        ((B.restrictScalars ℝ) (opExp (B.restrictScalars ℝ) s v)) s := by
      simpa only [opExp_apply, mul_apply_eq_comp, map_zero, add_zero] using
        (hasDerivAt_exp_smul_const' (B.restrictScalars ℝ) s).clm_apply (hasDerivAt_const s v)
    convert hdv.const_smul c using 1
    change B (c • opExp (B.restrictScalars ℝ) s v) + 0 =
      c • B (opExp (B.restrictScalars ℝ) s v)
    rw [add_zero, map_smul]
  have h2 := eq_bfBackwardSol_of_hasDerivAt (B.restrictScalars ℝ) continuous_zero hu20 hu2d
  simpa [u2, bfBackwardSol_zero_forcing] using (congrFun h2 t).symm

/-- `opExp (A_s.restrictScalars ℝ) t` acts on small eigenmodes by `exp (t λ_n)`. -/
theorem opExp_smallOp_eigen_of_ge (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) {n : Fin N} (hn : mc ≤ n.val) (t : ℝ) :
    opExp (((spectralSmallProj e eStar mc).comp A).restrictScalars ℝ) t (e n) =
      Complex.exp ((t : ℂ) * lam n) • e n :=
  opExp_restrictScalars_eigen _ (smallOp_eigen_of_ge hA mc hn) t

/-- `opExp (A_s.restrictScalars ℝ) t` fixes coarse eigenmodes. -/
theorem opExp_smallOp_eigen_of_lt (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) {j : Fin N} (hj : j.val < mc) (t : ℝ) :
    opExp (((spectralSmallProj e eStar mc).comp A).restrictScalars ℝ) t (e j) = e j := by
  simpa using opExp_restrictScalars_eigen ((spectralSmallProj e eStar mc).comp A) (μ := 0)
    (by rw [smallOp_eigen_of_lt hA mc hj, zero_smul]) t

/-- `opExp (A_c.restrictScalars ℝ) t` acts on coarse eigenmodes by `exp (t λ_j)`. -/
theorem opExp_coarseOp_eigen_of_lt (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) {j : Fin N} (hj : j.val < mc) (t : ℝ) :
    opExp (((spectralCoarseProj e eStar mc).comp A).restrictScalars ℝ) t (e j) =
      Complex.exp ((t : ℂ) * lam j) • e j :=
  opExp_restrictScalars_eigen _ (coarseOp_eigen_of_lt hA mc hj) t

/-- `opExp (A_c.restrictScalars ℝ) t` fixes small eigenmodes. -/
theorem opExp_coarseOp_eigen_of_ge (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) {n : Fin N} (hn : mc ≤ n.val) (t : ℝ) :
    opExp (((spectralCoarseProj e eStar mc).comp A).restrictScalars ℝ) t (e n) = e n := by
  simpa using opExp_restrictScalars_eigen ((spectralCoarseProj e eStar mc).comp A) (μ := 0)
    (by rw [coarseOp_eigen_of_ge hA mc hn, zero_smul]) t

/-- Action of `opExp (A_s.restrictScalars ℝ) t` on a small-scale vector `Π_s y`. -/
theorem opExp_smallOp_apply_smallProj (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) (t : ℝ) (y : EuclideanSpace ℂ (Fin N)) :
    opExp (((spectralSmallProj e eStar mc).comp A).restrictScalars ℝ) t
        (spectralSmallProj e eStar mc y) =
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val),
        (Complex.exp ((t : ℂ) * lam n) * inner ℂ (eStar n) y) • e n := by
  rw [spectralSmallProj_apply, map_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [opExp_restrictScalars_smul, opExp_smallOp_eigen_of_ge hA mc (Finset.mem_filter.1 hn).2,
    smul_smul, mul_comm]

/-- Scalar forcing kernel `(exp (s μ) - 1) / μ` for `μ ≠ 0` and `s` for `μ = 0`. -/
private def modeForceKernel (μ : ℂ) (s : ℝ) : ℂ :=
  if μ = 0 then (s : ℂ) else (Complex.exp ((s : ℂ) * μ) - 1) / μ

private lemma hasDerivAt_modeForceKernel (μ : ℂ) (s : ℝ) :
    HasDerivAt (modeForceKernel μ) (μ * modeForceKernel μ s + 1) s := by
  by_cases hμ : μ = 0
  · subst hμ
    have hfun : modeForceKernel 0 = Complex.ofRealCLM := by
      funext r; simp [modeForceKernel]
    rw [hfun]
    simpa only [zero_mul, zero_add, Complex.ofRealCLM_apply, Complex.ofReal_one] using
      Complex.ofRealCLM.hasDerivAt (x := s)
  · have hfun : modeForceKernel μ = fun r : ℝ ↦ (Complex.exp ((r : ℂ) * μ) - 1) / μ := by
      funext r; simp [modeForceKernel, hμ]
    rw [hfun]
    have hmul : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * μ) μ s := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const μ
    have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp ((r : ℂ) * μ))
        (Complex.exp ((s : ℂ) * μ) * μ) s := by simpa using hmul.cexp
    convert (hexp.sub_const 1).div_const μ using 1
    field_simp [hμ]
    ring

/-- Modewise expansion of the constant-forcing backward ODE solution `p(s)` for
`X ∈ range Π_c`. -/
theorem bfBackwardSolConst_mode_expansion (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) (F X : EuclideanSpace ℂ (Fin N)) (hX : spectralCoarseProj e eStar mc X = X) (s : ℝ) :
    bfBackwardSolConst (((spectralCoarseProj e eStar mc).comp A).restrictScalars ℝ)
        (spectralCoarseProj e eStar mc F) X s =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < mc),
        (Complex.exp ((s : ℂ) * lam j) * inner ℂ (eStar j) X +
          (if lam j = 0 then (s : ℂ) else (Complex.exp ((s : ℂ) * lam j) - 1) / lam j) *
            inner ℂ (eStar j) F) • e j := by
  let Ac := (spectralCoarseProj e eStar mc).comp A
  let c : Fin N → ℝ → ℂ := fun j r ↦
    Complex.exp ((r : ℂ) * lam j) * inner ℂ (eStar j) X +
      modeForceKernel (lam j) r * inner ℂ (eStar j) F
  let p : ℝ → EuclideanSpace ℂ (Fin N) := fun r ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < mc), c j r • e j
  have hp0 : p 0 = X := by
    simp only [p, c, modeForceKernel, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      sub_self, zero_div, ite_self, one_mul, add_zero]
    rwa [← spectralCoarseProj_apply]
  have hpd : ∀ r : ℝ, HasDerivAt p
      ((Ac.restrictScalars ℝ) (p r) + spectralCoarseProj e eStar mc F) r := by
    intro r
    have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < mc),
        HasDerivAt (fun u : ℝ ↦ c j u • e j)
          ((lam j * c j r + inner ℂ (eStar j) F) • e j) r := by
      intro j _
      have hmul : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * lam j) (lam j) r := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const (lam j)
      have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * lam j))
          (Complex.exp ((r : ℂ) * lam j) * lam j) r := by simpa using hmul.cexp
      have hc : HasDerivAt (c j) (lam j * c j r + inner ℂ (eStar j) F) r := by
        convert (hexp.mul_const (inner ℂ (eStar j) X)).add
          ((hasDerivAt_modeForceKernel (lam j) r).mul_const (inner ℂ (eStar j) F)) using 1
        simp only [c]; ring
      exact hc.smul_const (e j)
    convert HasDerivAt.fun_sum hterm using 1
    change Ac (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < mc), c j r • e j) +
        spectralCoarseProj e eStar mc F = _
    rw [map_sum, spectralCoarseProj_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [map_smul, coarseOp_eigen_of_lt hA mc (Finset.mem_filter.1 hj).2, smul_smul, add_smul,
      mul_comm]
  have heq := eq_bfBackwardSol_of_hasDerivAt (Ac.restrictScalars ℝ) continuous_const hp0 hpd
  simpa only [bfBackwardSolConst_def, p, c, modeForceKernel] using (congrFun heq s).symm

/-- The backward solution with `X ∈ range Π_c` remains in `range Π_c` at all times `s`. -/
theorem spectralCoarseProj_bfBackwardSolConst (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) (F X : EuclideanSpace ℂ (Fin N)) (hX : spectralCoarseProj e eStar mc X = X) (s : ℝ) :
    spectralCoarseProj e eStar mc
        (bfBackwardSolConst (((spectralCoarseProj e eStar mc).comp A).restrictScalars ℝ)
          (spectralCoarseProj e eStar mc F) X s) =
      bfBackwardSolConst (((spectralCoarseProj e eStar mc).comp A).restrictScalars ℝ)
        (spectralCoarseProj e eStar mc F) X s := by
  rw [bfBackwardSolConst_mode_expansion hA mc F X hX s, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [map_smul, spectralCoarseProj_eigen_of_lt hA mc (Finset.mem_filter.1 hj).2]

/-- Modewise expansion of `opExp (A_c.restrictScalars ℝ) s X` for `X ∈ range Π_c`. -/
theorem opExp_coarseOp_apply_coarse (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (mc : ℕ) (X : EuclideanSpace ℂ (Fin N)) (hX : spectralCoarseProj e eStar mc X = X) (s : ℝ) :
    opExp (((spectralCoarseProj e eStar mc).comp A).restrictScalars ℝ) s X =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < mc),
        (Complex.exp ((s : ℂ) * lam j) * inner ℂ (eStar j) X) • e j := by
  have h := bfBackwardSolConst_mode_expansion hA mc 0 X hX s
  simpa only [map_zero, bfBackwardSolConst_apply, intervalIntegral.integral_zero, sub_zero,
    inner_zero_right, mul_zero, add_zero] using h

end SpectralHelpers

/-! ### Part 2: Non-Resonance Bridge Lemmas -/

section NonResonanceBridge

variable {N k : ℕ} {mc : ℕ} {lam : Fin N → ℂ}
variable {Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
  (EuclideanSpace ℂ (Fin N))}
variable {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}

/-- For degree `k ≤ 2`, subset non-resonance `SatisfiesSubsetNonResonance` follows automatically
from `SatisfiesNonResonance`, small-scale stability `Re σ(A_s) < 0`, and spectral separation
`Re λ_n < Re λ_j`. -/
theorem satisfiesSubsetNonResonance_of_le_two (hk : k ≤ 2)
    (hstable : ∀ n : Fin N, mc ≤ n.val → (lam n).re < 0)
    (hsep : ∀ j n : Fin N, j.val < mc → mc ≤ n.val → (lam n).re < (lam j).re)
    (hNR : SatisfiesNonResonance mc lam Gk e eStar) :
    SatisfiesSubsetNonResonance mc lam Gk e eStar := by
  rw [satisfiesSubsetNonResonance_def]
  rw [satisfiesNonResonance_def] at hNR
  intro j n S hj hn hG
  have hcard : S.card ≤ 2 := (S.card_le_univ.trans (by simp)).trans hk
  interval_cases hc : S.card
  · rw [Finset.card_eq_zero.1 hc]; simpa using hstable n hn
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 hc
    simp only [Finset.sum_singleton, Complex.sub_re, sub_lt_zero]
    exact hsep (j p) n (hj p) hn
  · have hSu : S = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by simp [hc, hk])
    rw [hSu]; exact hNR j n hj hn hG

/-- When all coarse eigenmodes have nonnegative real part (`0 ≤ Re λ_j` for `j < mc`) and all
small eigenmodes are stable (`Re λ_n < 0`), subset non-resonance holds for every degree `k`. -/
theorem satisfiesSubsetNonResonance_of_re_nonneg
    (hstable : ∀ n : Fin N, mc ≤ n.val → (lam n).re < 0)
    (hnonneg : ∀ j : Fin N, j.val < mc → 0 ≤ (lam j).re) :
    SatisfiesSubsetNonResonance mc lam Gk e eStar := by
  rw [satisfiesSubsetNonResonance_def]
  intro j n S hj hn _
  rw [Complex.sub_re, Complex.re_sum]
  linarith [hstable n hn, Finset.sum_nonneg fun p (_ : p ∈ S) ↦ hnonneg (j p) (hj p)]

/-- Under `Re λ_n < 0 ≤ Re λ_j`, ordinary non-resonance `SatisfiesNonResonance` holds for all
degrees `k`. -/
theorem satisfiesNonResonance_of_re_nonneg
    (hstable : ∀ n : Fin N, mc ≤ n.val → (lam n).re < 0)
    (hnonneg : ∀ j : Fin N, j.val < mc → 0 ≤ (lam j).re) :
    SatisfiesNonResonance mc lam Gk e eStar := by
  have h := satisfiesSubsetNonResonance_of_re_nonneg (Gk := Gk) (e := e) (eStar := eStar)
    hstable hnonneg
  rw [satisfiesSubsetNonResonance_def] at h
  rw [satisfiesNonResonance_def]
  intro j n hj hn hG; exact h j n Finset.univ hj hn hG

/-- Under `Re λ_n < 0 ≤ Re λ_j`, full non-resonance `SatisfiesFullNonResonance` holds for all
orders `k`. -/
theorem satisfiesFullNonResonance_of_re_nonneg
    (hstable : ∀ n : Fin N, mc ≤ n.val → (lam n).re < 0)
    (hnonneg : ∀ j : Fin N, j.val < mc → 0 ≤ (lam j).re) :
    SatisfiesFullNonResonance mc k lam := by
  rw [satisfiesFullNonResonance_def]
  intro m _ _ j n hj hn hzero
  have hre : ((∑ p : Fin m, lam (j p)) - lam n).re = 0 := by rw [hzero]; simp
  rw [Complex.sub_re, Complex.re_sum] at hre
  linarith [hstable n hn, Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦ hnonneg (j p) (hj p)]

end NonResonanceBridge

/-! ### BF System Specializations, Multi-`τ` Parameterization, and Homological Limit -/

section ModewiseBFAndLimit

/-- Unforced backward-forward parameterization formula: specialization of
`lemma_foundation_bf_sol` at terminal time `t = 0` and zero forcing `Fs = 0`, showing that the
unique forward solution on `[-τ, 0]` evaluates at `s = 0` to
`bfNonlinearPart Ac As Gs τ X`. -/
theorem eq_h1_tau {Hc Hs : Type*} [NormedAddCommGroup Hc] [NormedSpace ℝ Hc] [CompleteSpace Hc]
    [NormedAddCommGroup Hs] [NormedSpace ℝ Hs] [CompleteSpace Hs]
    (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) {Gs : Hc → Hs} (hGs : Continuous Gs)
    (τ : ℝ) (X : Hc) :
    ∃! q : ℝ → Hs, q (-τ) = 0 ∧
      (∀ s : ℝ, HasDerivAt q (As (q s) + Gs (opExp Ac s X)) s) ∧
      q 0 = bfNonlinearPart Ac As Gs τ X := by
  have h := lemma_foundation_bf_sol Ac As hGs (Fs := 0) continuous_zero τ 0 X
  have hbf : bfForwardSolZeroCoarse Ac As Gs 0 τ X 0 = bfNonlinearPart Ac As Gs τ X := by
    simp [bfForwardSolZeroCoarse_apply, bfForcingPart_apply]
  simpa only [zero_sub, sub_zero, Pi.zero_apply, add_zero, hbf] using h

/-- Modewise variational parameterization `Φ_τ(X, t)` with per-mode backward integration times
`τ : Fin N → ℝ`. -/
def opmMultiTauParam {N k : ℕ}
    (A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (Fc Fs : ℝ → EuclideanSpace ℂ (Fin N)) (τ : Fin N → ℝ)
    (X : EuclideanSpace ℂ (Fin N)) (t : ℝ) : EuclideanSpace ℂ (Fin N) :=
  ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val),
    spectralModeProj e eStar n
      (bfForwardSol ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
        ((smallLinearOp A e eStar mc).restrictScalars ℝ)
        (smallPolyMap Gk e eStar mc) Fc Fs (τ n) X t)

/-- Definitional equality for `opmMultiTauParam`. -/
lemma opmMultiTauParam_def {N k : ℕ}
    (A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (Fc Fs : ℝ → EuclideanSpace ℂ (Fin N)) (τ : Fin N → ℝ) :
    opmMultiTauParam A e eStar mc Gk Fc Fs τ =
      fun X t ↦
        ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val),
          spectralModeProj e eStar n
            (bfForwardSol ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
              ((smallLinearOp A e eStar mc).restrictScalars ℝ)
              (smallPolyMap Gk e eStar mc) Fc Fs (τ n) X t) := by
  rfl

/-- Evaluation of `opmMultiTauParam` at `(X, t)`. -/
@[simp]
lemma opmMultiTauParam_apply {N k : ℕ}
    (A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (Fc Fs : ℝ → EuclideanSpace ℂ (Fin N)) (τ : Fin N → ℝ)
    (X : EuclideanSpace ℂ (Fin N)) (t : ℝ) :
    opmMultiTauParam A e eStar mc Gk Fc Fs τ X t =
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val),
        spectralModeProj e eStar n
          (bfForwardSol ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
            ((smallLinearOp A e eStar mc).restrictScalars ℝ)
            (smallPolyMap Gk e eStar mc) Fc Fs (τ n) X t) := by
  rfl

/-- When all modewise backward integration times coincide (`τ = fun _ ↦ τ₀`), `opmMultiTauParam`
equals the small-scale spectral projection `Π_s` applied to the single-`τ` forward solution. -/
theorem opmMultiTauParam_const_tau {N k : ℕ}
    (A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (Fc Fs : ℝ → EuclideanSpace ℂ (Fin N)) (τ₀ : ℝ)
    (X : EuclideanSpace ℂ (Fin N)) (t : ℝ) :
    opmMultiTauParam A e eStar mc Gk Fc Fs (fun _ ↦ τ₀) X t =
      spectralSmallProj e eStar mc
        (bfForwardSol ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
          ((smallLinearOp A e eStar mc).restrictScalars ℝ)
          (smallPolyMap Gk e eStar mc) Fc Fs τ₀ X t) := by
  simp [opmMultiTauParam_apply, spectralSmallProj_apply, spectralModeProj_apply]

/-- Modewise coordinate formula for `opExp (smallLinearOp A e eStar mc) t y` on small modes
`mc ≤ n.val`. -/
private lemma inner_eStar_opExp_smallLinearOp {N : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ) {n : Fin N} (hn : mc ≤ n.val)
    (t : ℝ) (y : EuclideanSpace ℂ (Fin N)) :
    inner ℂ (eStar n) (opExp ((smallLinearOp A e eStar mc).restrictScalars ℝ) t y) =
      Complex.exp ((t : ℂ) * lam n) * inner ℂ (eStar n) y := by
  obtain ⟨_, hbiorth, hexp⟩ := (isBiorthogonalEigenbasis_iff A lam e eStar).1 hA
  rw [smallLinearOp_def]
  have hsum : opExp (((spectralSmallProj e eStar mc).comp A).restrictScalars ℝ) t y =
      ∑ j : Fin N, inner ℂ (eStar j) y •
        opExp (((spectralSmallProj e eStar mc).comp A).restrictScalars ℝ) t (e j) := by
    calc opExp (((spectralSmallProj e eStar mc).comp A).restrictScalars ℝ) t y
        = opExp (((spectralSmallProj e eStar mc).comp A).restrictScalars ℝ) t
            (∑ j : Fin N, inner ℂ (eStar j) y • e j) := by rw [← hexp y]
      _ = ∑ j : Fin N, inner ℂ (eStar j) y •
            opExp (((spectralSmallProj e eStar mc).comp A).restrictScalars ℝ) t (e j) := by
          simp only [map_sum, opExp_restrictScalars_smul]
  rw [hsum, inner_sum]
  rw [Finset.sum_eq_single n]
  · rw [opExp_smallOp_eigen_of_ge hA mc hn, inner_smul_right, inner_smul_right, hbiorth]
    simp [mul_comm]
  · intro j _ hjn
    by_cases hj : j.val < mc
    · rw [inner_smul_right, opExp_smallOp_eigen_of_lt hA mc hj, hbiorth]
      simp [hjn]
    · rw [inner_smul_right, opExp_smallOp_eigen_of_ge hA mc (Nat.le_of_not_lt hj),
        inner_smul_right, hbiorth]
      simp [hjn]
  · intro hmem; exact absurd (Finset.mem_univ n) hmem

/-- Modewise integral representation of `opmMultiTauParam` as a sum over small eigenmodes
`mc ≤ n` of `∫_{-τ_n}^0 exp (-s λ_n) ⟨e_n^*, G_k(p_t(s)) + F_s(s + t)⟩ ds • e_n`, where
`p_t(s) = exp (s A_c) X - ∫_s^0 exp ((s - r) A_c) F_c(r + t) dr`. -/
theorem opmMultiTauParam_eq_sum_mode_integral {N k : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    {Fc Fs : ℝ → EuclideanSpace ℂ (Fin N)} (hFc : Continuous Fc) (hFs : Continuous Fs)
    (τ : Fin N → ℝ) (X : EuclideanSpace ℂ (Fin N)) (t : ℝ) :
    opmMultiTauParam A e eStar mc Gk Fc Fs τ X t =
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val),
        (∫ s in (-τ n)..(0 : ℝ),
          Complex.exp (-(s : ℂ) * lam n) *
            (inner ℂ (eStar n)
              (Gk (fun _ ↦
                opExp ((coarseLinearOp A e eStar mc).restrictScalars ℝ) s X -
                  ∫ r in s..(0 : ℝ),
                    opExp ((coarseLinearOp A e eStar mc).restrictScalars ℝ) (s - r)
                      (Fc (r + t)))) +
              inner ℂ (eStar n) (Fs (s + t)))) • e n := by
  let Ac := coarseLinearOp A e eStar mc
  let As := smallLinearOp A e eStar mc
  let Gs := smallPolyMap Gk e eStar mc
  let p : ℝ → EuclideanSpace ℂ (Fin N) := fun s ↦
    opExp (Ac.restrictScalars ℝ) s X -
      ∫ r in s..(0 : ℝ), opExp (Ac.restrictScalars ℝ) (s - r) (Fc (r + t))
  have hp_cont : Continuous p := by
    have hcont := continuous_iff_continuousAt.2 fun s ↦
      (hasDerivAt_bfBackwardSol (Ac.restrictScalars ℝ) (Fc := fun r ↦ Fc (r + t))
        (hFc.comp (continuous_id.add continuous_const)) 0 X s).continuousAt
    simpa only [bfBackwardSol_def, sub_zero] using hcont
  let g : ℝ → EuclideanSpace ℂ (Fin N) := fun s ↦
    opExp (As.restrictScalars ℝ) (-s) (Gs (p s) + Fs (s + t))
  have hg_cont : Continuous g := by
    have hexp : Continuous (fun s : ℝ ↦ opExp (As.restrictScalars ℝ) (-s)) := by
      rw [opExp_def]
      exact (differentiable_exp_smul_const ℝ (As.restrictScalars ℝ)).continuous.comp
        continuous_neg
    have hgs : Continuous (fun s : ℝ ↦ Gs (p s)) :=
      (continuous_smallPolyMap Gk e eStar mc).comp hp_cont
    have hfs : Continuous (fun s : ℝ ↦ Fs (s + t)) :=
      hFs.comp (continuous_id.add continuous_const)
    exact hexp.clm_apply (hgs.add hfs)
  rw [opmMultiTauParam_apply]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn' : mc ≤ n.val := (Finset.mem_filter.1 hn).2
  rw [spectralModeProj_apply]
  congr 1
  rw [bfForwardSol_eq_shift]
  have hint : IntervalIntegrable g volume (-τ n) 0 := hg_cont.intervalIntegrable (-τ n) 0
  have hcomm := ((innerSL ℂ (eStar n)).restrictScalars ℝ).intervalIntegral_comp_comm hint
  change ((innerSL ℂ (eStar n)).restrictScalars ℝ) (∫ s in (-τ n)..(0 : ℝ), g s) = _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change inner ℂ (eStar n) (g s) = _
  dsimp only [g, As, Gs]
  rw [inner_eStar_opExp_smallLinearOp hA mc hn', inner_add_right, smallPolyMap_apply,
    inner_eStar_spectralSmallProj hA mc n, ite_eq_left_iff.mpr fun h ↦ absurd hn' h]
  simp only [Complex.ofReal_neg, neg_mul]
  rfl

/-- Asymptotic convergence of the perturbed homological PDE as `τ → ∞`: under a biorthogonal
eigenbasis, small-scale stability `Re λ_n < 0` for `mc ≤ n`, non-resonance
`SatisfiesNonResonance`, bounded continuous forcing `Fs`, and `X ∈ range Π_c`, both boundary
decay terms vanish and the homological PDE LHS and RHS converge to
`smallPolyMap Gk e eStar mc X + Π_s (Fs t)`. -/
theorem lemma_foundation_homological_pde_tendsto {N k : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (hstable : ∀ n : Fin N, mc ≤ n.val → (lam n).re < 0)
    (hNR : SatisfiesNonResonance mc lam Gk e eStar)
    {Fs : ℝ → EuclideanSpace ℂ (Fin N)} (hFs : Continuous Fs)
    (hFs_bdd : ∃ M : ℝ, ∀ s : ℝ, ‖Fs s‖ ≤ M)
    (X : EuclideanSpace ℂ (Fin N)) (hX : spectralCoarseProj e eStar mc X = X) (t : ℝ) :
    Tendsto
      (fun τ : ℝ ↦
        opExp ((smallLinearOp A e eStar mc).restrictScalars ℝ) τ
          (smallPolyMap Gk e eStar mc
            (opExp ((coarseLinearOp A e eStar mc).restrictScalars ℝ) (-τ) X)))
      atTop (𝓝 0) ∧
    Tendsto
      (fun τ : ℝ ↦
        opExp ((smallLinearOp A e eStar mc).restrictScalars ℝ) τ
          (spectralSmallProj e eStar mc (Fs (t - τ))))
      atTop (𝓝 0) ∧
    Tendsto
      (fun τ : ℝ ↦
        (smallPolyMap Gk e eStar mc X -
          opExp ((smallLinearOp A e eStar mc).restrictScalars ℝ) τ
            (smallPolyMap Gk e eStar mc
              (opExp ((coarseLinearOp A e eStar mc).restrictScalars ℝ) (-τ) X))) +
          (spectralSmallProj e eStar mc (Fs t) -
            opExp ((smallLinearOp A e eStar mc).restrictScalars ℝ) τ
              (spectralSmallProj e eStar mc (Fs (t - τ)))))
      atTop (𝓝 (smallPolyMap Gk e eStar mc X + spectralSmallProj e eStar mc (Fs t))) ∧
    Tendsto
      (fun τ : ℝ ↦
        deriv (fun s ↦ bfForwardSolZeroCoarse
          ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
          ((smallLinearOp A e eStar mc).restrictScalars ℝ)
          (smallPolyMap Gk e eStar mc)
          (fun r ↦ spectralSmallProj e eStar mc (Fs r)) τ X s) t +
        homologicalOp
          ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
          ((smallLinearOp A e eStar mc).restrictScalars ℝ)
          (fun Y ↦ bfForwardSolZeroCoarse
            ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
            ((smallLinearOp A e eStar mc).restrictScalars ℝ)
            (smallPolyMap Gk e eStar mc)
            (fun r ↦ spectralSmallProj e eStar mc (Fs r)) τ Y t) X)
      atTop (𝓝 (smallPolyMap Gk e eStar mc X + spectralSmallProj e eStar mc (Fs t))) := by
  let coarseIdx := Finset.univ.filter (fun j : Fin N ↦ j.val < mc)
  let smallIdx := Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val)
  let coarseTuples := Fintype.piFinset (fun _ : Fin k ↦ coarseIdx)
  have hT1_eq : ∀ τ : ℝ,
      opExp ((smallLinearOp A e eStar mc).restrictScalars ℝ) τ
        (smallPolyMap Gk e eStar mc
          (opExp ((coarseLinearOp A e eStar mc).restrictScalars ℝ) (-τ) X)) =
      ∑ n ∈ smallIdx,
        (∑ tuple ∈ coarseTuples,
          (interactionCoeff Gk e eStar tuple n * ∏ p : Fin k, inner ℂ (eStar (tuple p)) X) *
            Complex.exp ((lam n - ∑ p : Fin k, lam (tuple p)) * (τ : ℂ))) • e n := by
    intro τ
    rw [smallLinearOp_def, coarseLinearOp_def, smallPolyMap_apply,
      opExp_smallOp_apply_smallProj hA mc τ, opExp_coarseOp_apply_coarse hA mc X hX (-τ)]
    have hmulti := Gk.toMultilinearMap.map_sum_finset
      (g := fun (_ : Fin k) (j : Fin N) ↦
        (Complex.exp (((-τ : ℝ) : ℂ) * lam j) * inner ℂ (eStar j) X) • e j)
      (A := fun _ : Fin k ↦ coarseIdx)
    simp only [ContinuousMultilinearMap.coe_coe, ContinuousMultilinearMap.map_smul_univ] at hmulti
    rw [hmulti]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun tuple _ ↦ ?_
    rw [inner_smul_right, ← interactionCoeff_def, Finset.prod_mul_distrib, ← Complex.exp_sum]
    have hexp_mul :
        Complex.exp ((τ : ℂ) * lam n) *
            Complex.exp (∑ p : Fin k, ((-τ : ℝ) : ℂ) * lam (tuple p)) =
          Complex.exp ((lam n - ∑ p : Fin k, lam (tuple p)) * (τ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; rw [← Finset.mul_sum]; push_cast; ring
    calc Complex.exp ((τ : ℂ) * lam n) *
          (Complex.exp (∑ p : Fin k, ((-τ : ℝ) : ℂ) * lam (tuple p)) *
            (∏ p : Fin k, inner ℂ (eStar (tuple p)) X) * interactionCoeff Gk e eStar tuple n)
        = (interactionCoeff Gk e eStar tuple n * ∏ p : Fin k, inner ℂ (eStar (tuple p)) X) *
            (Complex.exp ((τ : ℂ) * lam n) *
              Complex.exp (∑ p : Fin k, ((-τ : ℝ) : ℂ) * lam (tuple p))) := by ring
      _ = _ := by rw [hexp_mul]
  have hT1 : Tendsto
      (fun τ : ℝ ↦
        opExp ((smallLinearOp A e eStar mc).restrictScalars ℝ) τ
          (smallPolyMap Gk e eStar mc
            (opExp ((coarseLinearOp A e eStar mc).restrictScalars ℝ) (-τ) X)))
      atTop (𝓝 0) := by
    simp_rw [hT1_eq]
    have h0 : (0 : EuclideanSpace ℂ (Fin N)) =
        ∑ _ ∈ smallIdx, (0 : EuclideanSpace ℂ (Fin N)) := by simp
    rw [h0]
    refine tendsto_finsetSum smallIdx fun n hn ↦ ?_
    rw [← zero_smul ℂ (e n)]
    refine Filter.Tendsto.smul_const ?_ (e n)
    have h0c : (0 : ℂ) = ∑ _ ∈ coarseTuples, (0 : ℂ) := by simp
    rw [h0c]
    refine tendsto_finsetSum coarseTuples fun tuple htuple ↦ ?_
    by_cases hG : interactionCoeff Gk e eStar tuple n = 0
    · simp [hG]
    · have hlt : (lam n - ∑ p : Fin k, lam (tuple p)).re < 0 := by
        rw [satisfiesNonResonance_def] at hNR
        have hj : ∀ p : Fin k, (tuple p).val < mc := fun p ↦
          (Finset.mem_filter.1 (Fintype.mem_piFinset.1 htuple p)).2
        exact hNR tuple n hj (Finset.mem_filter.1 hn).2 hG
      have hre : Tendsto
          (fun τ : ℝ ↦ ((lam n - ∑ p : Fin k, lam (tuple p)) * (τ : ℂ)).re)
          atTop atBot := by
        have hmul_re : (fun τ : ℝ ↦ ((lam n - ∑ p : Fin k, lam (tuple p)) * (τ : ℂ)).re) =
            fun τ : ℝ ↦ (lam n - ∑ p : Fin k, lam (tuple p)).re * τ := by
          funext τ; simp [Complex.mul_re]
        rw [hmul_re]
        exact tendsto_id.const_mul_atTop_of_neg hlt
      have hexp : Tendsto
          (fun τ : ℝ ↦ Complex.exp ((lam n - ∑ p : Fin k, lam (tuple p)) * (τ : ℂ)))
          atTop (𝓝 0) :=
        Complex.tendsto_exp_nhds_zero_iff.2 hre
      simpa only [mul_zero] using
        hexp.const_mul (interactionCoeff Gk e eStar tuple n *
          ∏ p : Fin k, inner ℂ (eStar (tuple p)) X)
  have hT2 : Tendsto
      (fun τ : ℝ ↦
        opExp ((smallLinearOp A e eStar mc).restrictScalars ℝ) τ
          (spectralSmallProj e eStar mc (Fs (t - τ))))
      atTop (𝓝 0) := by
    have hrew : (fun τ : ℝ ↦
        opExp ((smallLinearOp A e eStar mc).restrictScalars ℝ) τ
          (spectralSmallProj e eStar mc (Fs (t - τ)))) =
        fun τ : ℝ ↦ ∑ n ∈ smallIdx,
          (Complex.exp ((τ : ℂ) * lam n) * inner ℂ (eStar n) (Fs (t - τ))) • e n := by
      funext τ
      rw [smallLinearOp_def, opExp_smallOp_apply_smallProj hA mc τ (Fs (t - τ))]
    have h0 : (0 : EuclideanSpace ℂ (Fin N)) =
        ∑ _ ∈ smallIdx, (0 : EuclideanSpace ℂ (Fin N)) := by simp
    rw [hrew, h0]
    refine tendsto_finsetSum smallIdx fun n hn ↦ ?_
    obtain ⟨M, hM⟩ := hFs_bdd
    have hn' : mc ≤ n.val := (Finset.mem_filter.1 hn).2
    have hre : Tendsto (fun τ : ℝ ↦ (lam n).re * τ) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (hstable n hn')
    have hexp_r : Tendsto (fun τ : ℝ ↦ Real.exp ((lam n).re * τ)) atTop (𝓝 0) :=
      Real.tendsto_exp_comp_nhds_zero.2 hre
    have hbound : Tendsto (fun τ : ℝ ↦ Real.exp ((lam n).re * τ) * (‖eStar n‖ * M * ‖e n‖))
        atTop (𝓝 0) := by
      simpa only [zero_mul] using hexp_r.mul_const (‖eStar n‖ * M * ‖e n‖)
    refine squeeze_zero_norm (fun τ ↦ ?_) hbound
    rw [norm_smul, norm_mul, Complex.norm_exp]
    have hre_eq : ((τ : ℂ) * lam n).re = (lam n).re * τ := by
      simp [Complex.mul_re, mul_comm]
    rw [hre_eq, ← mul_assoc (Real.exp ((lam n).re * τ)) (‖eStar n‖ * M) ‖e n‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc Real.exp ((lam n).re * τ) * ‖inner ℂ (eStar n) (Fs (t - τ))‖
        ≤ Real.exp ((lam n).re * τ) * (‖eStar n‖ * ‖Fs (t - τ)‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm (eStar n) (Fs (t - τ)))
            (Real.exp_pos _).le
      _ ≤ Real.exp ((lam n).re * τ) * (‖eStar n‖ * M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hM (t - τ)) (norm_nonneg _)) (Real.exp_pos _).le
  have hRHS : Tendsto
      (fun τ : ℝ ↦
        (smallPolyMap Gk e eStar mc X -
          opExp ((smallLinearOp A e eStar mc).restrictScalars ℝ) τ
            (smallPolyMap Gk e eStar mc
              (opExp ((coarseLinearOp A e eStar mc).restrictScalars ℝ) (-τ) X))) +
          (spectralSmallProj e eStar mc (Fs t) -
            opExp ((smallLinearOp A e eStar mc).restrictScalars ℝ) τ
              (spectralSmallProj e eStar mc (Fs (t - τ)))))
      atTop (𝓝 (smallPolyMap Gk e eStar mc X + spectralSmallProj e eStar mc (Fs t))) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds.sub hT1).add (tendsto_const_nhds.sub hT2)
  have hGs_cd : ContDiff ℝ 1 (smallPolyMap Gk e eStar mc) := contDiff_smallPolyMap Gk e eStar mc
  have hFs'_cont : Continuous (fun r : ℝ ↦ spectralSmallProj e eStar mc (Fs r)) :=
    (spectralSmallProj e eStar mc).continuous.comp hFs
  have hLHS : Tendsto
      (fun τ : ℝ ↦
        deriv (fun s ↦ bfForwardSolZeroCoarse
          ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
          ((smallLinearOp A e eStar mc).restrictScalars ℝ)
          (smallPolyMap Gk e eStar mc)
          (fun r ↦ spectralSmallProj e eStar mc (Fs r)) τ X s) t +
        homologicalOp
          ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
          ((smallLinearOp A e eStar mc).restrictScalars ℝ)
          (fun Y ↦ bfForwardSolZeroCoarse
            ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
            ((smallLinearOp A e eStar mc).restrictScalars ℝ)
            (smallPolyMap Gk e eStar mc)
            (fun r ↦ spectralSmallProj e eStar mc (Fs r)) τ Y t) X)
      atTop (𝓝 (smallPolyMap Gk e eStar mc X + spectralSmallProj e eStar mc (Fs t))) := by
    refine hRHS.congr' (Filter.Eventually.of_forall fun τ ↦ ?_)
    exact (lemma_foundation_homological_pde
      ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
      ((smallLinearOp A e eStar mc).restrictScalars ℝ)
      hGs_cd hFs'_cont τ X t).symm
  exact ⟨hT1, hT2, hRHS, hLHS⟩

end ModewiseBFAndLimit

end Papers.arxiv_2307_06537

end
