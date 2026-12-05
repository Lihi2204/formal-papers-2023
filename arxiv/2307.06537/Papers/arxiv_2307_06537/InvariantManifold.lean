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
public import Papers.arxiv_2307_06537.SpectralSplitting
public import Papers.arxiv_2307_06537.LyapunovPerron
public import Papers.arxiv_2307_06537.TaylorHomological
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases

/-!
# Invariant Manifold Approximation, FMT Comparison, and Non-Self-Adjoint Witness

This module completes the formalization of Theorem `Thm_BF` (leading-order invariant manifold
approximation), Remark `Rem_FMT` (`Eq_FMTgen`), and Appendix D (`Eq_h2`, `Eq_FMT`) of
M. D. Chekroun, H. Liu, and J. C. McWilliams, *Optimal Parameterizing Manifolds for Anticipating
Tipping Points and Higher-order Critical Transitions* (`arXiv:2307.06537v2`, compiled from
`OPM_transitions_arXiv_v2.tex`), proved under standard Lean axioms:

1. **Invariant manifold leading-order approximation (`Thm_BF`)**:
   `thm_bf_invariant_manifold_approx` and `thm_bf_invariant_manifold_approx_of_re_nonneg` prove that
   for a local `C^k` (`k ≥ 2`) invariant manifold `h` tangent to `H_c` at `0`, under non-resonance
   and full non-resonance up to order `k`, `‖𝔍(X) - h(X)‖ = o(‖X‖^k)` along `H_c`.
2. **Foias–Manley–Temam (FMT) comparison (`Rem_FMT`, `Eq_FMTgen`, `Eq_h2`, `Eq_FMT`)**:
   defines the small-scale inverse operator `smallOpInv` (`A_s⁻¹`), proves its left/right inverse
   identities on `H_s`, proves the exact spectral difference
   `lyapunovPerronIntegralUnforced_sub_fmt_eq` and asymptotic estimate
   `lyapunovPerronIntegralUnforced_sub_fmt_isBigO` (`𝔍(X) = -A_s⁻¹ Π_s G_k(X) + O(‖X‖^k)`), and
   establishes the quadratic modewise specializations
   `lyapunovPerronIntegralUnforced_quad_eq_imQuadParam` and
   `neg_smallOpInv_smallPolyMap_quad_eq_fmtQuadParam`.
3. **Non-self-adjoint non-vacuity witness**: constructs a concrete non-self-adjoint operator `A` on
   `EuclideanSpace ℂ (Fin 2)` with `A ≠ A†`, `mc = 1`, `k = 2`, a non-polynomial-truncated
   nonlinearity `G = G_2 + O(‖y‖^3)`, and an exact `C^∞` invariant manifold `h ≠ 𝔍`, jointly
   instantiating `thm_bf_invariant_manifold_approx` and
   `lyapunovPerronIntegralUnforced_sub_fmt_isBigO`.

## Main declarations

- `Papers.arxiv_2307_06537.thm_bf_invariant_manifold_approx`
- `Papers.arxiv_2307_06537.thm_bf_invariant_manifold_approx_of_re_nonneg`
- `Papers.arxiv_2307_06537.smallOpInv`
- `Papers.arxiv_2307_06537.smallOpInv_smallLinearOp`
- `Papers.arxiv_2307_06537.smallLinearOp_smallOpInv`
- `Papers.arxiv_2307_06537.lyapunovPerronIntegralUnforced_sub_fmt_eq`
- `Papers.arxiv_2307_06537.lyapunovPerronIntegralUnforced_sub_fmt_isBigO`
- `Papers.arxiv_2307_06537.lyapunovPerronIntegralUnforced_quad_eq_imQuadParam`
- `Papers.arxiv_2307_06537.neg_smallOpInv_smallPolyMap_quad_eq_fmtQuadParam`
- `Papers.arxiv_2307_06537.witnessNSA_not_selfAdjoint`
- `Papers.arxiv_2307_06537.witnessNSA_thm_bf_approx`
- `Papers.arxiv_2307_06537.witnessNSA_fmt_isBigO`

## Source correspondence

Corresponds to Theorem `Thm_BF` (lines 412–415), Remark `Rem_FMT` (`Eq_FMTgen`, lines 474–479),
and Appendix D (`Eq_h2`, `Eq_FMT`, lines 1235–1257) in `OPM_transitions_arXiv_v2.tex`
(`arXiv:2307.06537v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_06537

open scoped InnerProductSpace Topology ContDiff Nat
open Set Filter Asymptotics ContinuousLinearMap

/-! ### Part 1: Theorem `Thm_BF` — Invariant Manifold Leading-Order Approximation -/

section InvariantManifoldApprox

private lemma inner_eStar_coarseLinearOp {N : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ) {j : Fin N} (hj : j.val < mc)
    (x : EuclideanSpace ℂ (Fin N)) :
    inner ℂ (eStar j) (coarseLinearOp A e eStar mc x) = lam j * inner ℂ (eStar j) x := by
  obtain ⟨_, hbiorth, hexp⟩ := (isBiorthogonalEigenbasis_iff A lam e eStar).1 hA
  conv_lhs => rw [hexp x]
  rw [coarseLinearOp_def]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right]
  rw [Finset.sum_eq_single j]
  · rw [coarseOp_eigen_of_lt hA mc hj, inner_smul_right, hbiorth]; simp [mul_comm]
  · intro i _ hij
    by_cases hi : i.val < mc
    · rw [coarseOp_eigen_of_lt hA mc hi, inner_smul_right, hbiorth]; simp [hij]
    · rw [coarseOp_eigen_of_ge hA mc (Nat.le_of_not_lt hi)]; simp
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

private lemma inner_eStar_smallLinearOp {N : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ) {n : Fin N} (hn : mc ≤ n.val)
    (x : EuclideanSpace ℂ (Fin N)) :
    inner ℂ (eStar n) (smallLinearOp A e eStar mc x) = lam n * inner ℂ (eStar n) x := by
  obtain ⟨_, hbiorth, hexp⟩ := (isBiorthogonalEigenbasis_iff A lam e eStar).1 hA
  conv_lhs => rw [hexp x]
  rw [smallLinearOp_def]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right]
  rw [Finset.sum_eq_single n]
  · rw [smallOp_eigen_of_ge hA mc hn, inner_smul_right, hbiorth]; simp [mul_comm]
  · intro i _ hin
    by_cases hi : mc ≤ i.val
    · rw [smallOp_eigen_of_ge hA mc hi, inner_smul_right, hbiorth]; simp [hin]
    · rw [smallOp_eigen_of_lt hA mc (Nat.lt_of_not_le hi)]; simp
  · intro hmem; exact absurd (Finset.mem_univ n) hmem

private lemma smallPolyMap_eq_sum_coarse {N k : ℕ}
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ)
    (X : EuclideanSpace ℂ (Fin N)) (hX : spectralCoarseProj e eStar mc X = X) :
    smallPolyMap Gk e eStar mc X =
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val),
        (∑ j ∈ Fintype.piFinset (fun _ : Fin k ↦
            Finset.univ.filter (fun i : Fin N ↦ i.val < mc)),
          interactionCoeff Gk e eStar j n * ∏ p : Fin k, inner ℂ (eStar (j p)) X) • e n := by
  rw [smallPolyMap_apply, spectralSmallProj_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  conv_lhs => rw [← hX, spectralCoarseProj_apply]
  have hmulti := Gk.toMultilinearMap.map_sum_finset
    (g := fun (_ : Fin k) (i : Fin N) ↦ inner ℂ (eStar i) X • e i)
    (A := fun _ : Fin k ↦ Finset.univ.filter (fun i : Fin N ↦ i.val < mc))
  simp only [ContinuousMultilinearMap.coe_coe, ContinuousMultilinearMap.map_smul_univ] at hmulti
  rw [hmulti, inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, ← interactionCoeff_def, mul_comm]

/-- Explicit `k`-multilinear map representing `𝔍` on `H_c = range Π_c`. -/
private def lpUnforcedMultilinear {N k : ℕ} (lam : Fin N → ℂ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)) :=
  ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val),
    ∑ j ∈ Fintype.piFinset (fun _ : Fin k ↦
        Finset.univ.filter (fun i : Fin N ↦ i.val < mc)),
      (interactionCoeff Gk e eStar j n / ((∑ p : Fin k, lam (j p)) - lam n)) •
        (ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (e n)).compContinuousLinearMap
          (fun p ↦ innerSL ℂ (eStar (j p)))

private lemma lpUnforcedMultilinear_apply {N k : ℕ} (lam : Fin N → ℂ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ)
    (v : Fin k → EuclideanSpace ℂ (Fin N)) :
    lpUnforcedMultilinear lam Gk e eStar mc v =
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val),
        (∑ j ∈ Fintype.piFinset (fun _ : Fin k ↦
            Finset.univ.filter (fun i : Fin N ↦ i.val < mc)),
          (interactionCoeff Gk e eStar j n / ((∑ p : Fin k, lam (j p)) - lam n)) *
            ∏ p : Fin k, inner ℂ (eStar (j p)) (v p)) • e n := by
  simp only [lpUnforcedMultilinear, _root_.sum_apply, _root_.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, innerSL_apply_apply, Finset.sum_smul, smul_smul]

private lemma lpUnforcedMultilinear_eq_lyapunovPerronIntegralUnforced {N k : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (hNR : SatisfiesNonResonance mc lam Gk e eStar)
    (X : EuclideanSpace ℂ (Fin N)) (hX : spectralCoarseProj e eStar mc X = X) :
    lpUnforcedMultilinear lam Gk e eStar mc (fun _ ↦ X) =
      lyapunovPerronIntegralUnforced ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
        ((smallLinearOp A e eStar mc).restrictScalars ℝ) (smallPolyMap Gk e eStar mc) X := by
  rw [lyapunovPerronIntegralUnforced_eq_sum hA mc Gk hNR X hX, lpUnforcedMultilinear_apply]
  have hfilter : Fintype.piFinset (fun _ : Fin k ↦
        Finset.univ.filter (fun i : Fin N ↦ i.val < mc)) =
      Finset.univ.filter (fun j : Fin k → Fin N ↦ ∀ p : Fin k, (j p).val < mc) := by
    ext j; simp
  rw [hfilter]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_filter]

private lemma spectralSmallProj_lpUnforcedMultilinear {N k : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (v : Fin k → EuclideanSpace ℂ (Fin N)) :
    spectralSmallProj e eStar mc (lpUnforcedMultilinear lam Gk e eStar mc v) =
      lpUnforcedMultilinear lam Gk e eStar mc v := by
  rw [lpUnforcedMultilinear_apply, map_sum]
  exact Finset.sum_congr rfl fun n hn ↦ by
    rw [map_smul, spectralSmallProj_eigen_of_ge hA mc (Finset.mem_filter.1 hn).2]

private lemma nonResonance_denom_ne_zero {N k : ℕ} {mc : ℕ} {lam : Fin N → ℂ}
    {Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N))}
    {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hNR : SatisfiesNonResonance mc lam Gk e eStar) {j : Fin k → Fin N} {n : Fin N}
    (hj : ∀ p : Fin k, (j p).val < mc) (hn : mc ≤ n.val)
    (hG : interactionCoeff Gk e eStar j n ≠ 0) :
    (∑ p : Fin k, lam (j p)) - lam n ≠ 0 := by
  rw [satisfiesNonResonance_def] at hNR
  have hlt := hNR j n hj hn hG
  intro h0
  have hre : ((∑ p : Fin k, lam (j p)) - lam n).re = 0 := by rw [h0]; simp
  simp only [Complex.sub_re] at hlt hre
  linarith

private lemma homological_lpUnforcedMultilinear {N k : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (hNR : SatisfiesNonResonance mc lam Gk e eStar)
    (X : EuclideanSpace ℂ (Fin N)) (hX : spectralCoarseProj e eStar mc X = X) :
    fderiv ℂ (fun Y ↦ lpUnforcedMultilinear lam Gk e eStar mc (fun _ ↦ Y)) X
        (coarseLinearOp A e eStar mc X) -
      smallLinearOp A e eStar mc (lpUnforcedMultilinear lam Gk e eStar mc (fun _ ↦ X)) =
      smallPolyMap Gk e eStar mc X := by
  let M := lpUnforcedMultilinear lam Gk e eStar mc
  let Ac := coarseLinearOp A e eStar mc
  let As := smallLinearOp A e eStar mc
  let smallIdx := Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val)
  let coarseTuples := Fintype.piFinset (fun _ : Fin k ↦
    Finset.univ.filter (fun i : Fin N ↦ i.val < mc))
  have hd : fderiv ℂ (fun Y ↦ M (fun _ ↦ Y)) X (Ac X) =
      ∑ q : Fin k, M (Function.update (fun _ ↦ X) q (Ac X)) := by
    have hfd : HasFDerivAt (fun Y ↦ M (fun _ ↦ Y))
        (∑ p : Fin k, (M.toContinuousLinearMap (fun _ ↦ X) p).comp
          (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)))) X :=
      HasFDerivAt.multilinear_comp (f := M) (fun _ : Fin k ↦ hasFDerivAt_id X)
    rw [hfd.fderiv]; simp [ContinuousMultilinearMap.toContinuousLinearMap_apply]
  have hterm : ∀ q : Fin k,
      M (Function.update (fun _ ↦ X) q (Ac X)) =
        ∑ n ∈ smallIdx,
          (∑ j ∈ coarseTuples,
            lam (j q) * (interactionCoeff Gk e eStar j n / ((∑ p : Fin k, lam (j p)) - lam n)) *
              ∏ p : Fin k, inner ℂ (eStar (j p)) X) • e n := fun q ↦ by
    rw [lpUnforcedMultilinear_apply]
    refine Finset.sum_congr rfl fun n _ ↦ congrArg (· • e n) (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hjq : (j q).val < mc := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hj q)).2
    have hprod : (∏ p : Fin k, inner ℂ (eStar (j p)) (Function.update (fun _ ↦ X) q (Ac X) p)) =
        lam (j q) * ∏ p : Fin k, inner ℂ (eStar (j p)) X := by
      rw [← Finset.mul_prod_erase Finset.univ
          (fun p ↦ inner ℂ (eStar (j p)) (Function.update (fun _ ↦ X) q (Ac X) p))
          (Finset.mem_univ q),
        ← Finset.mul_prod_erase Finset.univ (fun p ↦ inner ℂ (eStar (j p)) X) (Finset.mem_univ q),
        Function.update_self, inner_eStar_coarseLinearOp hA mc hjq, mul_assoc]
      congr 2
      exact Finset.prod_congr rfl fun p hp ↦ by simp [Function.update, (Finset.mem_erase.1 hp).1]
    rw [hprod]; ring
  have hAsM : As (M (fun _ ↦ X)) =
      ∑ n ∈ smallIdx,
        (∑ j ∈ coarseTuples,
          lam n * (interactionCoeff Gk e eStar j n / ((∑ p : Fin k, lam (j p)) - lam n)) *
            ∏ p : Fin k, inner ℂ (eStar (j p)) X) • e n := by
    rw [lpUnforcedMultilinear_apply]
    dsimp only [As]; rw [smallLinearOp_def, map_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [map_smul, smallOp_eigen_of_ge hA mc (Finset.mem_filter.1 hn).2, smul_smul, mul_comm,
      Finset.mul_sum]
    exact congrArg (· • e n) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hd]; simp_rw [hterm]
  rw [Finset.sum_comm, hAsM, ← Finset.sum_sub_distrib,
    smallPolyMap_eq_sum_coarse Gk e eStar mc X hX]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [← Finset.sum_smul, ← sub_smul]
  refine congrArg (· • e n) ?_
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← sub_mul, ← sub_mul]
  by_cases hG : interactionCoeff Gk e eStar j n = 0
  · simp [hG]
  · have hden := nonResonance_denom_ne_zero hNR
      (fun p ↦ (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hj p)).2) (Finset.mem_filter.1 hn).2 hG
    congr 1; field_simp [hden]

private lemma norm_multilinear_add_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {k : ℕ} (M : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) F) (X Y : E) :
    ‖M (fun _ ↦ X + Y) - M (fun _ ↦ X)‖ ≤
      (k : ℝ) * ‖M‖ * ‖Y‖ * (‖X‖ + ‖Y‖) ^ (k - 1) := by
  let w : ℕ → Fin k → E := fun i p ↦ if p.val < i then X + Y else X
  have hw0 : w 0 = fun _ ↦ X := by funext p; simp [w]
  have hwk : w k = fun _ ↦ X + Y := by funext p; simp [w, p.isLt]
  have htele : M (fun _ ↦ X + Y) - M (fun _ ↦ X) =
      ∑ i ∈ Finset.range k, (M (w (i + 1)) - M (w i)) := by
    rw [Finset.sum_range_sub (fun i ↦ M (w i)), hwk, hw0]
  rw [htele]
  calc ‖∑ i ∈ Finset.range k, (M (w (i + 1)) - M (w i))‖
      ≤ ∑ i ∈ Finset.range k, ‖M (w (i + 1)) - M (w i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range k, (‖M‖ * ‖Y‖ * (‖X‖ + ‖Y‖) ^ (k - 1)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        let idx : Fin k := ⟨i, Finset.mem_range.1 hi⟩
        have hupd : w (i + 1) = Function.update (w i) idx (X + Y) := by
          funext p
          by_cases hp : p = idx
          · subst hp; simp [w, idx]
          · have hne : p.val ≠ i := fun h ↦ hp (Fin.ext h)
            simp only [w, Function.update, hp]
            have hiff : p.val < i + 1 ↔ p.val < i := by omega
            simp [hiff]
        have hupdX : Function.update (w i) idx X = w i := by
          funext p; by_cases hp : p = idx <;> simp [w, idx, Function.update, hp]
        rw [hupd, M.map_update_add, hupdX, add_sub_cancel_left]
        have hprod : ∏ p : Fin k, ‖Function.update (w i) idx Y p‖ ≤
            ‖Y‖ * (‖X‖ + ‖Y‖) ^ (k - 1) := by
          rw [← Finset.mul_prod_erase Finset.univ
              (fun p ↦ ‖Function.update (w i) idx Y p‖) (Finset.mem_univ idx),
            Function.update_self]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg Y)
          have hcard : (Finset.univ.erase idx).card = k - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ idx), Finset.card_univ, Fintype.card_fin]
          calc ∏ p ∈ Finset.univ.erase idx, ‖Function.update (w i) idx Y p‖
              ≤ ∏ _p ∈ Finset.univ.erase idx, (‖X‖ + ‖Y‖) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ by
                  rw [Function.update_of_ne (Finset.mem_erase.1 hp).1]; dsimp only [w]
                  split_ifs
                  · exact norm_add_le X Y
                  · linarith [norm_nonneg Y]
            _ = (‖X‖ + ‖Y‖) ^ (k - 1) := by rw [Finset.prod_const, hcard]
        calc ‖M (Function.update (w i) idx Y)‖
            ≤ ‖M‖ * ∏ p : Fin k, ‖Function.update (w i) idx Y p‖ := M.le_opNorm _
          _ ≤ ‖M‖ * (‖Y‖ * (‖X‖ + ‖Y‖) ^ (k - 1)) :=
              mul_le_mul_of_nonneg_left hprod (norm_nonneg M)
          _ = ‖M‖ * ‖Y‖ * (‖X‖ + ‖Y‖) ^ (k - 1) := by ring
    _ = (k : ℝ) * ‖M‖ * ‖Y‖ * (‖X‖ + ‖Y‖) ^ (k - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma homological_multilinear_smul_real {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {m : ℕ} (Ac : E →L[ℂ] E) (As : F →L[ℂ] F)
    (M : ContinuousMultilinearMap ℂ (fun _ : Fin m ↦ E) F) (t : ℝ) (X : E) :
    fderiv ℂ (fun Y ↦ M (fun _ ↦ Y)) (t • X) (Ac (t • X)) - As (M (fun _ ↦ t • X)) =
      t ^ m • (fderiv ℂ (fun Y ↦ M (fun _ ↦ Y)) X (Ac X) - As (M (fun _ ↦ X))) := by
  have hd_at : ∀ Z : E, fderiv ℂ (fun Y ↦ M (fun _ ↦ Y)) Z (Ac Z) =
      ∑ q : Fin m, M (Function.update (fun _ ↦ Z) q (Ac Z)) := fun Z ↦ by
    have hfd : HasFDerivAt (fun Y ↦ M (fun _ ↦ Y))
        (∑ p : Fin m, (M.toContinuousLinearMap (fun _ ↦ Z) p).comp
          (ContinuousLinearMap.id ℂ E)) Z :=
      HasFDerivAt.multilinear_comp (f := M) (fun _ : Fin m ↦ hasFDerivAt_id Z)
    rw [hfd.fderiv]; simp [ContinuousMultilinearMap.toContinuousLinearMap_apply]
  have hM_smul : ∀ v : Fin m → E, M (fun p ↦ (t : ℝ) • v p) = (t ^ m : ℝ) • M v := fun v ↦ by
    have h1 : (fun p : Fin m ↦ (t : ℝ) • v p) = fun p : Fin m ↦ (t : ℂ) • v p :=
      funext fun p ↦ (Complex.coe_smul t (v p)).symm
    rw [h1, M.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.ofReal_pow, Complex.coe_smul]
  rw [hd_at (t • X), hd_at X, smul_sub, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hupd : Function.update (fun _ : Fin m ↦ t • X) q (Ac (t • X)) =
        fun p : Fin m ↦ t • Function.update (fun _ : Fin m ↦ X) q (Ac X) p := by
      funext p; by_cases hp : p = q
      · subst hp; simp [Ac.map_smul_of_tower]
      · simp [Function.update, hp]
    rw [hupd, hM_smul]
  · rw [hM_smul, As.map_smul_of_tower]

private lemma isBigO_norm_pow_of_le {E : Type*} [NormedAddCommGroup E] {a b : ℕ} (hab : a ≤ b) :
    (fun x : E ↦ ‖x‖ ^ b) =O[𝓝 (0 : E)] (fun x : E ↦ ‖x‖ ^ a) := by
  refine Asymptotics.isBigO_iff.2 ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : E) zero_lt_one] with x hx
  have hx1 : ‖x‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_eq_norm] using hx : ‖x‖ < 1).le
  rw [one_mul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) _),
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) _)]
  exact pow_le_pow_of_le_one (norm_nonneg x) hx1 hab

private lemma isLittleO_norm_pow_succ {E : Type*} [NormedAddCommGroup E] (k : ℕ) :
    (fun x : E ↦ ‖x‖ ^ (k + 1)) =o[𝓝 (0 : E)] (fun x : E ↦ ‖x‖ ^ k) := by
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : E) hc] with x hx
  have hxc : ‖x‖ ≤ c := (by simpa [Metric.mem_ball, dist_eq_norm] using hx : ‖x‖ < c).le
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) _),
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) _), pow_succ']
  exact mul_le_mul_of_nonneg_right hxc (pow_nonneg (norm_nonneg x) _)

private lemma ray_norm_pow_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (X : E) :
    (fun t : ℝ ↦ ‖t • X‖ ^ k) =O[𝓝[Ioi 0] 0] (fun t : ℝ ↦ t ^ k) := by
  refine Asymptotics.isBigO_iff.2 ⟨‖X‖ ^ k, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.le k) (pow_nonneg (norm_nonneg X) k)),
    Real.norm_of_nonneg (pow_nonneg ht.le k), mul_comm]

/-- Theorem `Thm_BF` (Invariant Manifold Leading-Order Approximation, lines 412–415):
Under a biorthogonal eigenbasis, non-resonance `SatisfiesNonResonance`, and full non-resonance
`SatisfiesFullNonResonance` up to order `k ≥ 2`, any local `C^k` invariant manifold `h` tangent
to `H_c` at `0` (`h 0 = 0`, `fderiv ℂ h 0 = 0`, mapping `H_c` into `H_s`) is approximated to
order `o(‖X‖^k)` along `H_c = Set.range (spectralCoarseProj e eStar mc)` by the unforced
Lyapunov–Perron integral `𝔍(X)`. -/
theorem thm_bf_invariant_manifold_approx {N k : ℕ} (hk : 2 ≤ k)
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (hNR : SatisfiesNonResonance mc lam Gk e eStar)
    (hFullNR : SatisfiesFullNonResonance mc k lam)
    {G : EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ (Fin N)}
    (hG_lead : (fun y ↦ G y - Gk (fun _ ↦ y)) =o[𝓝 0] (fun y ↦ ‖y‖ ^ k))
    {h : EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ (Fin N)}
    (hh_cd : ContDiffAt ℂ k h 0) (hh0 : h 0 = 0) (hdh0 : fderiv ℂ h 0 = 0)
    (hh_small : ∀ X : EuclideanSpace ℂ (Fin N),
      spectralCoarseProj e eStar mc X = X → spectralSmallProj e eStar mc (h X) = h X)
    (hinv : ∀ᶠ X in 𝓝[Set.range (spectralCoarseProj e eStar mc)] 0,
      fderiv ℂ h X (coarseLinearOp A e eStar mc X +
        spectralCoarseProj e eStar mc (G (X + h X))) =
      smallLinearOp A e eStar mc (h X) + spectralSmallProj e eStar mc (G (X + h X))) :
    (fun X ↦ lyapunovPerronIntegralUnforced
        ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
        ((smallLinearOp A e eStar mc).restrictScalars ℝ)
        (smallPolyMap Gk e eStar mc) X - h X)
      =o[𝓝[Set.range (spectralCoarseProj e eStar mc)] 0] (fun X ↦ ‖X‖ ^ k) := by
  let Pc := spectralCoarseProj e eStar mc
  let Ps := spectralSmallProj e eStar mc
  let Ac := coarseLinearOp A e eStar mc
  let As := smallLinearOp A e eStar mc
  let HcSet : Set (EuclideanSpace ℂ (Fin N)) := Set.range Pc
  let Pm : ∀ m : ℕ, ContinuousMultilinearMap ℂ (fun _ : Fin m ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)) :=
    fun m ↦ (m ! : ℂ)⁻¹ • iteratedFDeriv ℂ m h 0
  let J0M := lpUnforcedMultilinear lam Gk e eStar mc
  have hsum_eq : ∀ X, ∑ m ∈ Finset.range (k + 1),
      (m ! : ℂ)⁻¹ • iteratedFDeriv ℂ m h 0 (fun _ ↦ X) =
      ∑ m ∈ Finset.Icc 2 k, Pm m (fun _ ↦ X) := fun X ↦ by
    have hsplit : Finset.range (k + 1) = insert 0 (insert 1 (Finset.Icc 2 k)) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp [Pm, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, hh0, hdh0]
  have hh_taylor : (fun X ↦ h X - ∑ m ∈ Finset.Icc 2 k, Pm m (fun _ ↦ X))
      =o[𝓝 0] (fun X ↦ ‖X‖ ^ k) :=
    (isLittleO_sub_taylor_sum_of_contDiffAt (by omega : 1 ≤ k) hh_cd).congr_left fun X ↦ by
      rw [hsum_eq X]
  have hPm_bigO : ∀ m : ℕ, (fun X : EuclideanSpace ℂ (Fin N) ↦ Pm m (fun _ ↦ X))
      =O[𝓝 0] (fun X : EuclideanSpace ℂ (Fin N) ↦ ‖X‖ ^ m) := fun m ↦
    Asymptotics.isBigO_iff.2 ⟨‖Pm m‖, Filter.Eventually.of_forall fun X ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg X) m)]
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (Pm m).le_opNorm (fun _ : Fin m ↦ X)⟩
  have hh_bigO2 : h =O[𝓝 0] (fun X ↦ ‖X‖ ^ 2) := by
    have hsum_bigO : (fun X ↦ ∑ m ∈ Finset.Icc 2 k, Pm m (fun _ ↦ X))
        =O[𝓝 0] (fun X ↦ ‖X‖ ^ 2) := by
      have h1 := Asymptotics.IsBigO.sum (s := Finset.Icc 2 k) fun m hm ↦
        (hPm_bigO m).trans (isBigO_norm_pow_of_le (Finset.mem_Icc.1 hm).1)
      exact h1.congr_left fun X ↦ Finset.sum_apply X _ _
    simpa only [sub_add_cancel] using
      (hh_taylor.isBigO.trans (isBigO_norm_pow_of_le hk)).add hsum_bigO
  have hdh_cd : ContDiffAt ℂ ((k - 1 : ℕ) : ℕ∞ω) (fderiv ℂ h) 0 :=
    hh_cd.fderiv_right (by norm_cast; omega)
  have hdh_taylor_raw : (fun X ↦ fderiv ℂ h X -
        ∑ j ∈ Finset.Icc 1 (k - 1), (j ! : ℂ)⁻¹ • iteratedFDeriv ℂ j (fderiv ℂ h) 0 (fun _ ↦ X))
      =o[𝓝 0] (fun X ↦ ‖X‖ ^ (k - 1)) := by
    have ht := isLittleO_sub_taylor_sum_of_contDiffAt (by omega : 1 ≤ k - 1) hdh_cd
    refine ht.congr_left fun X ↦ ?_
    have hpart : Finset.range (k - 1 + 1) = insert 0 (Finset.Icc 1 (k - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hpart, Finset.sum_insert (by simp [Finset.mem_Icc])]
    simp [iteratedFDeriv_zero_apply, hdh0]
  have hdh_bigO1 : fderiv ℂ h =O[𝓝 0] (fun X ↦ ‖X‖) := by
    have hrem : (fun X ↦ fderiv ℂ h X -
          ∑ j ∈ Finset.Icc 1 (k - 1),
            (j ! : ℂ)⁻¹ • iteratedFDeriv ℂ j (fderiv ℂ h) 0 (fun _ ↦ X))
        =O[𝓝 0] (fun X ↦ ‖X‖) := by
      simpa only [pow_one] using
        hdh_taylor_raw.isBigO.trans (isBigO_norm_pow_of_le (a := 1) (by omega))
    have hsum : (fun X ↦ ∑ j ∈ Finset.Icc 1 (k - 1),
          (j ! : ℂ)⁻¹ • iteratedFDeriv ℂ j (fderiv ℂ h) 0 (fun _ ↦ X))
        =O[𝓝 0] (fun X ↦ ‖X‖) := by
      have h1 := Asymptotics.IsBigO.sum (s := Finset.Icc 1 (k - 1)) fun j hj ↦ by
        have hterm : (fun X : EuclideanSpace ℂ (Fin N) ↦
              (j ! : ℂ)⁻¹ • iteratedFDeriv ℂ j (fderiv ℂ h) 0 (fun _ ↦ X))
            =O[𝓝 0] (fun X ↦ ‖X‖ ^ j) :=
          Asymptotics.isBigO_iff.2 ⟨‖(j ! : ℂ)⁻¹‖ * ‖iteratedFDeriv ℂ j (fderiv ℂ h) 0‖,
            Filter.Eventually.of_forall fun X ↦ by
              rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg X) j), mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
                (iteratedFDeriv ℂ j (fderiv ℂ h) 0).le_opNorm (fun _ : Fin j ↦ X)⟩
        simpa only [pow_one] using hterm.trans (isBigO_norm_pow_of_le (Finset.mem_Icc.1 hj).1)
      exact h1.congr_left fun X ↦ Finset.sum_apply X _ _
    simpa only [sub_add_cancel] using hrem.add hsum
  have hdh_Ac_taylor : (fun X ↦ fderiv ℂ h X (Ac X) -
        ∑ m ∈ Finset.Icc 2 k, fderiv ℂ (fun Y ↦ Pm m (fun _ ↦ Y)) X (Ac X))
      =o[𝓝 0] (fun X ↦ ‖X‖ ^ k) := by
    have hAc_bigO : (fun X ↦ Ac X) =O[𝓝 0] (fun X ↦ ‖X‖) :=
      Asymptotics.isBigO_iff.2 ⟨‖Ac‖, Filter.Eventually.of_forall fun X ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg X)]; exact Ac.le_opNorm X⟩
    have hmul : (fun X ↦ (fderiv ℂ h X -
          ∑ j ∈ Finset.Icc 1 (k - 1),
            (j ! : ℂ)⁻¹ • iteratedFDeriv ℂ j (fderiv ℂ h) 0 (fun _ ↦ X)) (Ac X))
        =o[𝓝 0] (fun X ↦ ‖X‖ ^ k) := by
      have hprod := hdh_taylor_raw.norm_left.mul_isBigO hAc_bigO.norm_left
      have hpow : (fun X : EuclideanSpace ℂ (Fin N) ↦ ‖X‖ ^ (k - 1) * ‖X‖) =
          fun X ↦ ‖X‖ ^ k := funext fun X ↦ by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      rw [hpow] at hprod
      refine Asymptotics.IsBigO.trans_isLittleO ?_ hprod
      exact Asymptotics.isBigO_iff.2 ⟨1, Filter.Eventually.of_forall fun X ↦ by
        rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact ContinuousLinearMap.le_opNorm _ (Ac X)⟩
    refine hmul.congr_left fun X ↦ ?_
    rw [_root_.sub_apply, FunLike.coe_sum, Finset.sum_apply]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ by have := Finset.mem_Icc.1 hj; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun m hm ↦ by
        have hm' := Finset.mem_Icc.1 hm
        exact ⟨m - 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj ↦ by
        have hjle : j + 1 ≤ k := by have := (Finset.mem_Icc.1 hj).2; omega
        exact (fderiv_taylorTerm_eq (hh_cd.of_le (by exact_mod_cast hjle)) X (Ac X)).symm)
  have hh1 : h =O[𝓝 0] (fun X ↦ ‖X‖) := by
    simpa only [pow_one] using hh_bigO2.trans (isBigO_norm_pow_of_le (a := 1) (b := 2) (by omega))
  have hG_diff_o : (fun X ↦ G (X + h X) - Gk (fun _ ↦ X)) =o[𝓝 0] (fun X ↦ ‖X‖ ^ k) := by
    have hu_bigO : (fun X : EuclideanSpace ℂ (Fin N) ↦ X + h X) =O[𝓝 0] (fun X ↦ ‖X‖) :=
      (Asymptotics.isBigO_iff.2 ⟨1, Filter.Eventually.of_forall fun _ ↦ by simp⟩).add hh1
    have hu_tendsto : Tendsto (fun X : EuclideanSpace ℂ (Fin N) ↦ X + h X) (𝓝 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun X ↦ X + h X) 0 := continuousAt_id.add hh_cd.continuousAt
      simpa [hh0] using hcont.tendsto
    have hG_comp := (hG_lead.comp_tendsto hu_tendsto).trans_isBigO (hu_bigO.norm_left.pow k)
    have hsum_norm : (fun X : EuclideanSpace ℂ (Fin N) ↦ ‖X‖ + ‖h X‖) =O[𝓝 0] (fun X ↦ ‖X‖) :=
      (Asymptotics.isBigO_refl _ _).add hh1.norm_left
    have hpow_bigO : (fun X ↦ ‖h X‖ * (‖X‖ + ‖h X‖) ^ (k - 1))
        =O[𝓝 0] (fun X ↦ ‖X‖ ^ (k + 1)) := by
      have h1 := hh_bigO2.norm_left.mul (hsum_norm.pow (k - 1))
      have heq : (fun X : EuclideanSpace ℂ (Fin N) ↦ ‖X‖ ^ 2 * ‖X‖ ^ (k - 1)) =
          fun X ↦ ‖X‖ ^ (k + 1) := funext fun X ↦ by
        rw [← pow_add, show 2 + (k - 1) = k + 1 by omega]
      rwa [heq] at h1
    have hGk_diff : (fun X ↦ Gk (fun _ ↦ X + h X) - Gk (fun _ ↦ X))
        =o[𝓝 0] (fun X ↦ ‖X‖ ^ k) := by
      have hbound : (fun X ↦ Gk (fun _ ↦ X + h X) - Gk (fun _ ↦ X))
          =O[𝓝 0] (fun X ↦ ‖h X‖ * (‖X‖ + ‖h X‖) ^ (k - 1)) :=
        Asymptotics.isBigO_iff.2 ⟨(k : ℝ) * ‖Gk‖, Filter.Eventually.of_forall fun X ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
            (pow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _))]
          simpa only [mul_assoc] using norm_multilinear_add_sub_le Gk X (h X)⟩
      exact (hbound.trans hpow_bigO).trans_isLittleO (isLittleO_norm_pow_succ k)
    exact (hG_comp.add hGk_diff).congr_left fun X ↦ by simp
  have hPcG_rem_o : (fun X ↦ fderiv ℂ h X (Pc (G (X + h X)))) =o[𝓝 0] (fun X ↦ ‖X‖ ^ k) := by
    have hGk_bigO : (fun X : EuclideanSpace ℂ (Fin N) ↦ Gk (fun _ ↦ X))
        =O[𝓝 0] (fun X ↦ ‖X‖ ^ k) :=
      Asymptotics.isBigO_iff.2 ⟨‖Gk‖, Filter.Eventually.of_forall fun X ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg X) k)]
        simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          Gk.le_opNorm (fun _ : Fin k ↦ X)⟩
    have hPcG_bigO : (fun X ↦ Pc (G (X + h X))) =O[𝓝 0] (fun X ↦ ‖X‖ ^ k) :=
      (Pc.isBigO_comp _ _).trans
        (by simpa only [sub_add_cancel] using hG_diff_o.isBigO.add hGk_bigO)
    have hbound : (fun X ↦ fderiv ℂ h X (Pc (G (X + h X))))
        =O[𝓝 0] (fun X ↦ ‖fderiv ℂ h X‖ * ‖Pc (G (X + h X))‖) :=
      Asymptotics.isBigO_iff.2 ⟨1, Filter.Eventually.of_forall fun X ↦ by
        rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact ContinuousLinearMap.le_opNorm _ _⟩
    have hprod : (fun X ↦ ‖fderiv ℂ h X‖ * ‖Pc (G (X + h X))‖)
        =O[𝓝 0] (fun X ↦ ‖X‖ ^ (k + 1)) := by
      simpa only [← pow_succ'] using hdh_bigO1.norm_left.mul hPcG_bigO.norm_left
    exact (hbound.trans hprod).trans_isLittleO (isLittleO_norm_pow_succ k)
  have hAs_taylor : (fun X ↦ As (h X) - ∑ m ∈ Finset.Icc 2 k, As (Pm m (fun _ ↦ X)))
      =o[𝓝 0] (fun X ↦ ‖X‖ ^ k) :=
    ((As.isBigO_comp _ (𝓝 0)).trans_isLittleO hh_taylor).congr_left fun X ↦ by
      rw [map_sub, map_sum]
  have hPs_G_o : (fun X ↦ Ps (G (X + h X)) - smallPolyMap Gk e eStar mc X)
      =o[𝓝 0] (fun X ↦ ‖X‖ ^ k) :=
    ((Ps.isBigO_comp _ (𝓝 0)).trans_isLittleO hG_diff_o).congr_left fun X ↦ by
      rw [map_sub, smallPolyMap_apply]
  have hhom_sum_o : (fun X ↦
        (∑ m ∈ Finset.Icc 2 k,
          (fderiv ℂ (fun Y ↦ Pm m (fun _ ↦ Y)) X (Ac X) - As (Pm m (fun _ ↦ X)))) -
          smallPolyMap Gk e eStar mc X)
      =o[𝓝[HcSet] 0] (fun X ↦ ‖X‖ ^ k) := by
    have h1 : (fun X ↦ fderiv ℂ h X (Ac X) - As (h X) - Ps (G (X + h X)))
        =o[𝓝[HcSet] 0] (fun X ↦ ‖X‖ ^ k) := by
      have hev : (fun X ↦ fderiv ℂ h X (Ac X) - As (h X) - Ps (G (X + h X)))
          =ᶠ[𝓝[HcSet] 0] fun X ↦ -(fderiv ℂ h X (Pc (G (X + h X)))) := by
        filter_upwards [hinv] with X hX
        rw [map_add] at hX
        dsimp only [Ac, As, Pc, Ps]
        have := congrArg (fun v ↦ v - smallLinearOp A e eStar mc (h X) -
          spectralSmallProj e eStar mc (G (X + h X)) -
          fderiv ℂ h X (spectralCoarseProj e eStar mc (G (X + h X)))) hX
        abel_nf at this ⊢; exact this
      exact (hPcG_rem_o.mono nhdsWithin_le_nhds).neg_left.congr' hev.symm EventuallyEq.rfl
    have h2 : (fun X ↦
          (fderiv ℂ h X (Ac X) - ∑ m ∈ Finset.Icc 2 k,
            fderiv ℂ (fun Y ↦ Pm m (fun _ ↦ Y)) X (Ac X)) -
          (As (h X) - ∑ m ∈ Finset.Icc 2 k, As (Pm m (fun _ ↦ X))) -
          (Ps (G (X + h X)) - smallPolyMap Gk e eStar mc X))
        =o[𝓝[HcSet] 0] (fun X ↦ ‖X‖ ^ k) :=
      ((hdh_Ac_taylor.mono nhdsWithin_le_nhds).sub (hAs_taylor.mono nhdsWithin_le_nhds)).sub
        (hPs_G_o.mono nhdsWithin_le_nhds)
    refine (h1.sub h2).congr_left fun X ↦ ?_
    rw [Finset.sum_sub_distrib]; abel
  -- Each Taylor term `Pm m` maps `H_c` into `H_s`.
  have hPm_small : ∀ m ∈ Finset.Icc 2 k, ∀ X : EuclideanSpace ℂ (Fin N),
      Pc X = X → Ps (Pm m (fun _ ↦ X)) = Pm m (fun _ ↦ X) := by
    intro m hm X hX
    have htend : Tendsto (fun t : ℝ ↦ t • X) (𝓝[Ioi 0] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ t • X) := continuous_id.smul continuous_const
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hPs_h_o : (fun Y ↦ Ps (h Y) - h Y -
          ∑ j ∈ Finset.Icc 2 k, (Ps (Pm j (fun _ ↦ Y)) - Pm j (fun _ ↦ Y)))
        =o[𝓝 0] (fun Y ↦ ‖Y‖ ^ k) :=
      (((Ps.isBigO_comp _ (𝓝 0)).trans_isLittleO hh_taylor).sub hh_taylor).congr_left fun Y ↦ by
        rw [map_sub, map_sum, Finset.sum_sub_distrib]; abel
    have hray : (fun t : ℝ ↦ ∑ j ∈ Finset.Icc 2 k,
          t ^ j • (Ps (Pm j (fun _ ↦ X)) - Pm j (fun _ ↦ X)))
        =o[𝓝[Ioi 0] 0] (fun t : ℝ ↦ t ^ k) := by
      have hc := ((hPs_h_o.comp_tendsto htend).trans_isBigO (ray_norm_pow_isBigO k X)).neg_left
      refine hc.congr_left fun t ↦ ?_
      simp only [Function.comp_def]
      have htX : Pc (t • X) = t • X := by rw [Pc.map_smul_of_tower, hX]
      dsimp only [Ps]
      rw [hh_small (t • X) htX, sub_self, zero_sub, neg_neg]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hPm_smul : Pm j (fun _ ↦ t • X) = t ^ j • Pm j (fun _ ↦ X) := by
        have h1 : (fun _ : Fin j ↦ (t : ℝ) • X) = fun _ : Fin j ↦ (t : ℂ) • X :=
          funext fun _ ↦ (Complex.coe_smul t X).symm
        rw [h1, (Pm j).map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Complex.ofReal_pow, Complex.coe_smul]
      rw [hPm_smul, (spectralSmallProj e eStar mc).map_smul_of_tower, smul_sub]
    exact sub_eq_zero.1 (homog_sum_eq_zero_of_isLittleO hray m hm)
  -- Extract degree-by-degree homological equations on `H_c`.
  have hhom_deg : ∀ X : EuclideanSpace ℂ (Fin N), Pc X = X →
      (∀ m ∈ Finset.Icc 2 k, m < k →
        fderiv ℂ (fun Y ↦ Pm m (fun _ ↦ Y)) X (Ac X) - As (Pm m (fun _ ↦ X)) = 0) ∧
      (fderiv ℂ (fun Y ↦ (Pm k - J0M) (fun _ ↦ Y)) X (Ac X) -
        As ((Pm k - J0M) (fun _ ↦ X)) = 0) := by
    intro X hX
    let v : ℕ → EuclideanSpace ℂ (Fin N) := fun m ↦
      if m = k then
        fderiv ℂ (fun Y ↦ (Pm k - J0M) (fun _ ↦ Y)) X (Ac X) - As ((Pm k - J0M) (fun _ ↦ X))
      else
        fderiv ℂ (fun Y ↦ Pm m (fun _ ↦ Y)) X (Ac X) - As (Pm m (fun _ ↦ X))
    have htend : Tendsto (fun t : ℝ ↦ t • X) (𝓝[Ioi 0] 0) (𝓝[HcSet] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        have hcont : Continuous (fun t : ℝ ↦ t • X) := continuous_id.smul continuous_const
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds,
        Filter.eventually_of_mem self_mem_nhdsWithin fun t _ ↦
          (mem_range_spectralCoarseProj_iff hA mc (t • X)).2 (by rw [Pc.map_smul_of_tower, hX])⟩
    have hray : (fun t : ℝ ↦ ∑ m ∈ Finset.Icc 2 k, t ^ m • v m)
        =o[𝓝[Ioi 0] 0] (fun t : ℝ ↦ t ^ k) := by
      refine ((hhom_sum_o.comp_tendsto htend).trans_isBigO (ray_norm_pow_isBigO k X)).congr_left
        fun t ↦ ?_
      simp only [Function.comp_def]
      have htX : Pc (t • X) = t • X := by rw [Pc.map_smul_of_tower, hX]
      rw [← homological_lpUnforcedMultilinear hA mc Gk hNR (t • X) htX]
      have hsub_fd : fderiv ℂ (fun Y ↦ (Pm k - J0M) (fun _ ↦ Y)) (t • X) =
          fderiv ℂ (fun Y ↦ Pm k (fun _ ↦ Y)) (t • X) -
            fderiv ℂ (fun Y ↦ J0M (fun _ ↦ Y)) (t • X) := by
        have h1 : DifferentiableAt ℂ (fun Y ↦ Pm k (fun _ ↦ Y)) (t • X) :=
          (HasFDerivAt.multilinear_comp (f := Pm k)
            (fun _ ↦ hasFDerivAt_id (t • X))).differentiableAt
        have h2 : DifferentiableAt ℂ (fun Y ↦ J0M (fun _ ↦ Y)) (t • X) :=
          (HasFDerivAt.multilinear_comp (f := J0M)
            (fun _ ↦ hasFDerivAt_id (t • X))).differentiableAt
        exact fderiv_sub h1 h2
      have hmem_k : k ∈ Finset.Icc 2 k := Finset.mem_Icc.2 ⟨hk, le_rfl⟩
      symm
      rw [← Finset.add_sum_erase _ _ hmem_k,
        ← Finset.add_sum_erase (Finset.Icc 2 k) (fun m ↦
          fderiv ℂ (fun Y ↦ Pm m (fun _ ↦ Y)) (t • X) (Ac (t • X)) -
            As (Pm m (fun _ ↦ t • X))) hmem_k]
      have htail : ∑ m ∈ (Finset.Icc 2 k).erase k, t ^ m • v m =
          ∑ m ∈ (Finset.Icc 2 k).erase k,
            (fderiv ℂ (fun Y ↦ Pm m (fun _ ↦ Y)) (t • X) (Ac (t • X)) -
              As (Pm m (fun _ ↦ t • X))) :=
        Finset.sum_congr rfl fun m hm ↦ by
          simp only [v, (Finset.mem_erase.1 hm).1, ↓reduceIte]
          exact (homological_multilinear_smul_real Ac As (Pm m) t X).symm
      have hk_term : t ^ k • v k =
          (fderiv ℂ (fun Y ↦ Pm k (fun _ ↦ Y)) (t • X) (Ac (t • X)) -
            As (Pm k (fun _ ↦ t • X))) -
          (fderiv ℂ (fun Y ↦ J0M (fun _ ↦ Y)) (t • X) (Ac (t • X)) -
            As (J0M (fun _ ↦ t • X))) := by
        simp only [v, ↓reduceIte]
        rw [← homological_multilinear_smul_real Ac As (Pm k - J0M) t X, hsub_fd,
          _root_.sub_apply, _root_.sub_apply, map_sub]; abel
      rw [htail, hk_term]; abel
    have hv0 := homog_sum_eq_zero_of_isLittleO hray
    exact ⟨fun m hm hlt ↦ by simpa [v, ne_of_lt hlt] using hv0 m hm,
      by simpa [v] using hv0 k (Finset.mem_Icc.2 ⟨hk, le_rfl⟩)⟩
  -- Apply `homological_multilinear_eq_zero` to each degree `2 ≤ m < k` and to `m = k`.
  rw [satisfiesFullNonResonance_def] at hFullNR
  have hPm_zero : ∀ m ∈ Finset.Icc 2 k, m < k →
      ∀ X : EuclideanSpace ℂ (Fin N), Pc X = X → Pm m (fun _ ↦ X) = 0 := fun m hm hlt ↦
    homological_multilinear_eq_zero hA mc
      (hFullNR m (Finset.mem_Icc.1 hm).1 (Finset.mem_Icc.1 hm).2) (Pm m)
      (hPm_small m hm) (fun X hX ↦ (hhom_deg X hX).1 m hm hlt)
  have hPk_eq : ∀ X : EuclideanSpace ℂ (Fin N), Pc X = X →
      Pm k (fun _ ↦ X) = J0M (fun _ ↦ X) := by
    have hdiff_zero := homological_multilinear_eq_zero hA mc
      (hFullNR k hk le_rfl) (Pm k - J0M)
      (fun X hX ↦ by
        rw [_root_.sub_apply, map_sub, hPm_small k (Finset.mem_Icc.2 ⟨hk, le_rfl⟩) X hX,
          spectralSmallProj_lpUnforcedMultilinear hA mc Gk])
      (fun X hX ↦ (hhom_deg X hX).2)
    intro X hX; exact sub_eq_zero.1 (by simpa [_root_.sub_apply] using hdiff_zero X hX)
  have hcongr : (fun X ↦ lyapunovPerronIntegralUnforced (Ac.restrictScalars ℝ)
        (As.restrictScalars ℝ) (smallPolyMap Gk e eStar mc) X - h X)
      =ᶠ[𝓝[HcSet] 0]
      fun X ↦ -(h X - ∑ m ∈ Finset.Icc 2 k, Pm m (fun _ ↦ X)) := by
    filter_upwards [self_mem_nhdsWithin] with X hXmem
    have hX : Pc X = X := (mem_range_spectralCoarseProj_iff hA mc X).1 hXmem
    have hsum_k : ∑ m ∈ Finset.Icc 2 k, Pm m (fun _ ↦ X) = Pm k (fun _ ↦ X) :=
      Finset.sum_eq_single k
        (fun m hm hmk ↦ hPm_zero m hm (lt_of_le_of_ne (Finset.mem_Icc.1 hm).2 hmk) X hX)
        (fun hnot ↦ absurd (Finset.mem_Icc.2 ⟨hk, le_rfl⟩) hnot)
    rw [hsum_k, hPk_eq X hX,
      lpUnforcedMultilinear_eq_lyapunovPerronIntegralUnforced hA mc Gk hNR X hX, neg_sub]
  exact (hh_taylor.mono nhdsWithin_le_nhds).neg_left.congr' hcongr.symm EventuallyEq.rfl

/-- Convenience corollary of `thm_bf_invariant_manifold_approx` when small modes are stable
(`Re λ_n < 0`) and coarse modes have nonnegative real part (`0 ≤ Re λ_j`), discharging both
`SatisfiesNonResonance` and `SatisfiesFullNonResonance` automatically. -/
theorem thm_bf_invariant_manifold_approx_of_re_nonneg {N k : ℕ} (hk : 2 ≤ k)
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (hstable : ∀ n : Fin N, mc ≤ n.val → (lam n).re < 0)
    (hnonneg : ∀ j : Fin N, j.val < mc → 0 ≤ (lam j).re)
    {G : EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ (Fin N)}
    (hG_lead : (fun y ↦ G y - Gk (fun _ ↦ y)) =o[𝓝 0] (fun y ↦ ‖y‖ ^ k))
    {h : EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ (Fin N)}
    (hh_cd : ContDiffAt ℂ k h 0) (hh0 : h 0 = 0) (hdh0 : fderiv ℂ h 0 = 0)
    (hh_small : ∀ X : EuclideanSpace ℂ (Fin N),
      spectralCoarseProj e eStar mc X = X → spectralSmallProj e eStar mc (h X) = h X)
    (hinv : ∀ᶠ X in 𝓝[Set.range (spectralCoarseProj e eStar mc)] 0,
      fderiv ℂ h X (coarseLinearOp A e eStar mc X +
        spectralCoarseProj e eStar mc (G (X + h X))) =
      smallLinearOp A e eStar mc (h X) + spectralSmallProj e eStar mc (G (X + h X))) :
    (fun X ↦ lyapunovPerronIntegralUnforced
        ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
        ((smallLinearOp A e eStar mc).restrictScalars ℝ)
        (smallPolyMap Gk e eStar mc) X - h X)
      =o[𝓝[Set.range (spectralCoarseProj e eStar mc)] 0] (fun X ↦ ‖X‖ ^ k) :=
  thm_bf_invariant_manifold_approx hk hA mc Gk
    (satisfiesNonResonance_of_re_nonneg hstable hnonneg)
    (satisfiesFullNonResonance_of_re_nonneg hstable hnonneg)
    hG_lead hh_cd hh0 hdh0 hh_small hinv

end InvariantManifoldApprox

/-! ### Part 2: Remark `Rem_FMT` (`Eq_FMTgen`) and Appendix D (`Eq_h2`, `Eq_FMT`) -/

section RemarkFMT

/-- The inverse of the small-scale linear operator `A_s` on `H_s` (extended by `0` on `H_c`):
`A_s⁻¹ x = ∑_{n ≥ mc} λ_n⁻¹ ⟨e_n^*, x⟩ e_n`. -/
def smallOpInv {N : ℕ} (lam : Fin N → ℂ)
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val),
    ((lam n)⁻¹ • (innerSL ℂ (eStar n))).smulRight (e n)

/-- Definitional equality for `smallOpInv`. -/
lemma smallOpInv_def {N : ℕ} (lam : Fin N → ℂ)
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ) :
    smallOpInv lam e eStar mc =
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val),
        ((lam n)⁻¹ • (innerSL ℂ (eStar n))).smulRight (e n) := by rfl

/-- Evaluation of `smallOpInv` at a vector `x`. -/
@[simp]
lemma smallOpInv_apply {N : ℕ} (lam : Fin N → ℂ)
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ)
    (x : EuclideanSpace ℂ (Fin N)) :
    smallOpInv lam e eStar mc x =
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val),
        ((lam n)⁻¹ * inner ℂ (eStar n) x) • e n := by
  simp [smallOpInv]

/-- `smallOpInv` is a left inverse to `smallLinearOp` on `H_s = range Π_s` whenever all small
eigenvalues are nonzero. -/
theorem smallOpInv_smallLinearOp {N : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ)
    (hlam_ne : ∀ n : Fin N, mc ≤ n.val → lam n ≠ 0)
    (x : EuclideanSpace ℂ (Fin N)) (hx : spectralSmallProj e eStar mc x = x) :
    smallOpInv lam e eStar mc (smallLinearOp A e eStar mc x) = x := by
  rw [smallOpInv_apply]
  conv_rhs => rw [← hx, spectralSmallProj_apply]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn' : mc ≤ n.val := (Finset.mem_filter.1 hn).2
  rw [inner_eStar_smallLinearOp hA mc hn', ← mul_assoc, inv_mul_cancel₀ (hlam_ne n hn'), one_mul]

/-- `smallOpInv` is a right inverse to `smallLinearOp` on `H_s = range Π_s` whenever all small
eigenvalues are nonzero. -/
theorem smallLinearOp_smallOpInv {N : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ)
    (hlam_ne : ∀ n : Fin N, mc ≤ n.val → lam n ≠ 0)
    (x : EuclideanSpace ℂ (Fin N)) (hx : spectralSmallProj e eStar mc x = x) :
    smallLinearOp A e eStar mc (smallOpInv lam e eStar mc x) = x := by
  rw [smallOpInv_apply, smallLinearOp_def, map_sum]
  conv_rhs => rw [← hx, spectralSmallProj_apply]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn' : mc ≤ n.val := (Finset.mem_filter.1 hn).2
  rw [map_smul, smallOp_eigen_of_ge hA mc hn', smul_smul, mul_comm, ← mul_assoc,
    mul_inv_cancel₀ (hlam_ne n hn'), one_mul]

private lemma neg_smallOpInv_smallPolyMap_eq_sum {N k : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (X : EuclideanSpace ℂ (Fin N)) (hX : spectralCoarseProj e eStar mc X = X) :
    -smallOpInv lam e eStar mc (smallPolyMap Gk e eStar mc X) =
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val),
        (∑ j : Fin k → Fin N,
          if (∀ p : Fin k, (j p).val < mc) then
            (-(interactionCoeff Gk e eStar j n / lam n)) *
              ∏ p : Fin k, inner ℂ (eStar (j p)) X
          else 0) • e n := by
  rw [smallOpInv_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn' : mc ≤ n.val := (Finset.mem_filter.1 hn).2
  rw [← neg_smul]
  refine congrArg (· • e n) ?_
  rw [smallPolyMap_apply, inner_eStar_spectralSmallProj hA mc n,
    ite_eq_left_iff.mpr fun h ↦ absurd hn' h]
  conv_lhs => rw [← hX, spectralCoarseProj_apply]
  have hmulti := Gk.toMultilinearMap.map_sum_finset
    (g := fun (_ : Fin k) (i : Fin N) ↦ inner ℂ (eStar i) X • e i)
    (A := fun _ : Fin k ↦ Finset.univ.filter (fun i : Fin N ↦ i.val < mc))
  simp only [ContinuousMultilinearMap.coe_coe, ContinuousMultilinearMap.map_smul_univ] at hmulti
  rw [hmulti, inner_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hfilter : Fintype.piFinset (fun _ : Fin k ↦
        Finset.univ.filter (fun i : Fin N ↦ i.val < mc)) =
      Finset.univ.filter (fun j : Fin k → Fin N ↦ ∀ p : Fin k, (j p).val < mc) := by
    ext j; simp
  rw [hfilter, ← Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, ← interactionCoeff_def]; ring

/-- Exact spectral expansion of the difference between the unforced Lyapunov–Perron integral `𝔍(X)`
and the FMT parameterization `-A_s⁻¹ Π_s G_k(X)` for `X ∈ H_c` (Remark `Rem_FMT`). -/
theorem lyapunovPerronIntegralUnforced_sub_fmt_eq {N k : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (hlam_ne : ∀ n : Fin N, mc ≤ n.val → lam n ≠ 0)
    (hNR : SatisfiesNonResonance mc lam Gk e eStar)
    (X : EuclideanSpace ℂ (Fin N)) (hX : spectralCoarseProj e eStar mc X = X) :
    lyapunovPerronIntegralUnforced
        ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
        ((smallLinearOp A e eStar mc).restrictScalars ℝ)
        (smallPolyMap Gk e eStar mc) X -
      (-smallOpInv lam e eStar mc (smallPolyMap Gk e eStar mc X)) =
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val),
        (∑ j : Fin k → Fin N,
          if (∀ p : Fin k, (j p).val < mc) then
            (interactionCoeff Gk e eStar j n * (∑ p : Fin k, lam (j p)) /
              (lam n * ((∑ p : Fin k, lam (j p)) - lam n))) *
              ∏ p : Fin k, inner ℂ (eStar (j p)) X
          else 0) • e n := by
  rw [lyapunovPerronIntegralUnforced_eq_sum hA mc Gk hNR X hX,
    neg_smallOpInv_smallPolyMap_eq_sum hA mc Gk X hX, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn' : mc ≤ n.val := (Finset.mem_filter.1 hn).2
  rw [← sub_smul, ← Finset.sum_sub_distrib]
  refine congrArg (· • e n) (Finset.sum_congr rfl fun j _ ↦ ?_)
  split_ifs with hj
  · by_cases hG : interactionCoeff Gk e eStar j n = 0
    · simp [hG]
    · have hden := nonResonance_denom_ne_zero hNR hj hn' hG
      have hln : lam n ≠ 0 := hlam_ne n hn'
      field_simp [hden, hln]; ring
  · simp

/-- Remark `Rem_FMT` (`Eq_FMTgen`, lines 474–479): under a biorthogonal eigenbasis, small-scale
stability `Re σ(A_s) < 0`, and non-resonance `SatisfiesNonResonance`, the unforced Lyapunov–Perron
integral `𝔍(X)` satisfies `𝔍(X) - (-A_s⁻¹ Π_s G_k(X)) = O(‖X‖^k)` along `H_c`. -/
theorem lyapunovPerronIntegralUnforced_sub_fmt_isBigO {N k : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (hstable : ∀ n : Fin N, mc ≤ n.val → (lam n).re < 0)
    (hNR : SatisfiesNonResonance mc lam Gk e eStar) :
    (fun X ↦ lyapunovPerronIntegralUnforced
        ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
        ((smallLinearOp A e eStar mc).restrictScalars ℝ)
        (smallPolyMap Gk e eStar mc) X -
      (-smallOpInv lam e eStar mc (smallPolyMap Gk e eStar mc X)))
      =O[𝓝[Set.range (spectralCoarseProj e eStar mc)] 0] (fun X ↦ ‖X‖ ^ k) := by
  have hlam_ne : ∀ n : Fin N, mc ≤ n.val → lam n ≠ 0 := fun n hn h0 ↦ by
    have hlt := hstable n hn; rw [h0, Complex.zero_re] at hlt; exact lt_irrefl 0 hlt
  let c : Fin N → (Fin k → Fin N) → ℂ := fun n j ↦
    interactionCoeff Gk e eStar j n * (∑ p : Fin k, lam (j p)) /
      (lam n * ((∑ p : Fin k, lam (j p)) - lam n))
  let C : ℝ := ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val),
    (∑ j : Fin k → Fin N,
      if (∀ p : Fin k, (j p).val < mc) then ‖c n j‖ * ∏ p : Fin k, ‖eStar (j p)‖ else 0) * ‖e n‖
  refine Asymptotics.isBigO_iff.2 ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with X hXmem
  have hX : spectralCoarseProj e eStar mc X = X :=
    (mem_range_spectralCoarseProj_iff hA mc X).1 hXmem
  rw [lyapunovPerronIntegralUnforced_sub_fmt_eq hA mc Gk hlam_ne hNR X hX,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg X) k)]
  calc ‖∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val),
          (∑ j : Fin k → Fin N,
            if (∀ p : Fin k, (j p).val < mc) then
              c n j * ∏ p : Fin k, inner ℂ (eStar (j p)) X else 0) • e n‖
      ≤ ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val),
          ((∑ j : Fin k → Fin N,
            if (∀ p : Fin k, (j p).val < mc) then
              ‖c n j‖ * ∏ p : Fin k, ‖eStar (j p)‖ else 0) * ‖e n‖) * ‖X‖ ^ k := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
        rw [norm_smul, mul_right_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (e n))
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        split_ifs
        · rw [norm_mul, norm_prod, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          calc ∏ p : Fin k, ‖inner ℂ (eStar (j p)) X‖
              ≤ ∏ p : Fin k, (‖eStar (j p)‖ * ‖X‖) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p _ ↦
                  norm_inner_le_norm (eStar (j p)) X
            _ = (∏ p : Fin k, ‖eStar (j p)‖) * ‖X‖ ^ k := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        · simp
    _ = C * ‖X‖ ^ k := by rw [← Finset.sum_mul]

private lemma sum_coarse_pairs_eq_double_sum {N mc : ℕ} (hmc : mc ≤ N)
    (f : (Fin 2 → Fin N) → ℂ) :
    (∑ j : Fin 2 → Fin N, if (∀ p : Fin 2, (j p).val < mc) then f j else 0) =
      ∑ i : Fin mc, ∑ j : Fin mc, f ![Fin.castLE hmc i, Fin.castLE hmc j] := by
  rw [← Finset.sum_filter, ← Fintype.sum_prod_type']
  refine Finset.sum_bij (fun (t : Fin 2 → Fin N) ht ↦
      (⟨(t 0).val, (Finset.mem_filter.1 ht).2 0⟩, ⟨(t 1).val, (Finset.mem_filter.1 ht).2 1⟩))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun t₁ _ t₂ _ heq ↦ by
      have h0 : (t₁ 0).val = (t₂ 0).val := congrArg (fun p : Fin mc × Fin mc ↦ p.1.val) heq
      have h1 : (t₁ 1).val = (t₂ 1).val := congrArg (fun p : Fin mc × Fin mc ↦ p.2.val) heq
      funext p; fin_cases p
      · exact Fin.ext h0
      · exact Fin.ext h1)
    (fun ⟨i, j⟩ _ ↦ ⟨![Fin.castLE hmc i, Fin.castLE hmc j],
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun p ↦ by fin_cases p <;> simp [i.isLt, j.isLt]⟩,
      by ext <;> simp⟩)
    (fun t _ ↦ congrArg f (funext fun p ↦ by fin_cases p <;> exact Fin.ext rfl))

/-- Appendix D, Eq. `Eq_h2` (line 1236): quadratic specialization of the unforced Lyapunov–Perron
integral `𝔍(X)` equals the modewise sum of `imQuadParam` over small modes `mc ≤ n`. -/
theorem lyapunovPerronIntegralUnforced_quad_eq_imQuadParam {N mc : ℕ} (hmc : mc ≤ N)
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (G2 : ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (hNR : SatisfiesNonResonance mc lam G2 e eStar)
    (X : EuclideanSpace ℂ (Fin N)) (hX : spectralCoarseProj e eStar mc X = X) :
    lyapunovPerronIntegralUnforced
        ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
        ((smallLinearOp A e eStar mc).restrictScalars ℝ)
        (smallPolyMap G2 e eStar mc) X =
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val),
        imQuadParam (fun i : Fin mc ↦ lam (Fin.castLE hmc i)) (lam n)
          (fun i j : Fin mc ↦
            interactionCoeff G2 e eStar ![Fin.castLE hmc i, Fin.castLE hmc j] n)
          (fun i : Fin mc ↦ inner ℂ (eStar (Fin.castLE hmc i)) X) • e n := by
  rw [lyapunovPerronIntegralUnforced_eq_sum hA mc G2 hNR X hX]
  refine Finset.sum_congr rfl fun n _ ↦ congrArg (· • e n) ?_
  rw [sum_coarse_pairs_eq_double_sum hmc, imQuadParam_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    spectralGap_def]; ring

/-- Appendix D, Eq. `Eq_FMT` (line 1256): quadratic specialization of the FMT parameterization
`-A_s⁻¹ Π_s G_2(X)` equals the modewise sum of `fmtQuadParam` over small modes `mc ≤ n`
whenever all small eigenvalues are nonzero (`λ_n ≠ 0` for `m_c ≤ n`). -/
theorem neg_smallOpInv_smallPolyMap_quad_eq_fmtQuadParam {N mc : ℕ} (hmc : mc ≤ N)
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar)
    (G2 : ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (hlam_ne : ∀ n : Fin N, mc ≤ n.val → lam n ≠ 0)
    (X : EuclideanSpace ℂ (Fin N)) (hX : spectralCoarseProj e eStar mc X = X) :
    -smallOpInv lam e eStar mc (smallPolyMap G2 e eStar mc X) =
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val),
        fmtQuadParam (lam n)
          (fun i j : Fin mc ↦
            interactionCoeff G2 e eStar ![Fin.castLE hmc i, Fin.castLE hmc j] n)
          (fun i : Fin mc ↦ inner ℂ (eStar (Fin.castLE hmc i)) X) • e n := by
  rw [neg_smallOpInv_smallPolyMap_eq_sum hA mc G2 X hX]
  refine Finset.sum_congr rfl fun n hn ↦ congrArg (· • e n) ?_
  have hln : lam n ≠ 0 := hlam_ne n (Finset.mem_filter.1 hn).2
  rw [sum_coarse_pairs_eq_double_sum hmc, fmtQuadParam_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine mul_right_cancel₀ hln ?_
  set B := interactionCoeff G2 e eStar ![Fin.castLE hmc i, Fin.castLE hmc j] n
  set x := inner ℂ (eStar (Fin.castLE hmc i)) X
  set y := inner ℂ (eStar (Fin.castLE hmc j)) X
  calc -(B / lam n) * (x * y) * lam n
      = -(B / lam n * lam n) * (x * y) := by ring
    _ = -B * (x * y) := by rw [div_mul_cancel₀ B hln]
    _ = -(B / lam n * lam n * x * y) := by rw [div_mul_cancel₀ B hln]; ring
    _ = -(B / lam n * x * y) * lam n := by ring

end RemarkFMT

/-! ### Part 3: Concrete Non-Self-Adjoint Intended-Domain Non-Vacuity Witness -/

section NonSelfAdjointWitness

/-- Right eigenbasis of the upper-triangular non-self-adjoint operator `[[1, 2], [0, -1]]`:
`e_0 = (1, 0)` and `e_1 = (-1, 1)`. -/
def witnessNSABasis (j : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (if j = 0 then ![1, 0] else ![-1, 1])

lemma witnessNSABasis_def (j : Fin 2) :
    witnessNSABasis j = WithLp.toLp 2 (if j = 0 then ![1, 0] else ![-1, 1]) := by rfl

@[simp]
lemma witnessNSABasis_apply (j i : Fin 2) :
    witnessNSABasis j i = (if j = 0 then ![(1 : ℂ), 0] else ![-1, 1]) i := by rfl

/-- Biorthogonal left eigenbasis (eigenvectors of `A†`): `e_0^* = (1, 1)` and `e_1^* = (0, 1)`. -/
def witnessNSADual (j : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (if j = 0 then ![1, 1] else ![0, 1])

lemma witnessNSADual_def (j : Fin 2) :
    witnessNSADual j = WithLp.toLp 2 (if j = 0 then ![1, 1] else ![0, 1]) := by rfl

@[simp]
lemma witnessNSADual_apply (j i : Fin 2) :
    witnessNSADual j i = (if j = 0 then ![(1 : ℂ), 1] else ![0, 1]) i := by rfl

/-- Eigenvalues `(1, -1)` of the non-self-adjoint witness operator. -/
def witnessNSALam (j : Fin 2) : ℂ := if j = 0 then 1 else -1

lemma witnessNSALam_def (j : Fin 2) :
    witnessNSALam j = if j = 0 then 1 else -1 := by rfl

@[simp] lemma witnessNSALam_zero : witnessNSALam 0 = 1 := by simp [witnessNSALam]
@[simp] lemma witnessNSALam_one : witnessNSALam 1 = -1 := by simp [witnessNSALam]

/-- Upper-triangular non-self-adjoint linear operator `A = [[1, 2], [0, -1]]` on
`EuclideanSpace ℂ (Fin 2)`. -/
def witnessNSAOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (innerSL ℂ (witnessNSADual 0)).smulRight (witnessNSABasis 0) +
    ((-1 : ℂ) • innerSL ℂ (witnessNSADual 1)).smulRight (witnessNSABasis 1)

lemma witnessNSAOp_def :
    witnessNSAOp =
      (innerSL ℂ (witnessNSADual 0)).smulRight (witnessNSABasis 0) +
        ((-1 : ℂ) • innerSL ℂ (witnessNSADual 1)).smulRight (witnessNSABasis 1) := by rfl

private lemma inner_witnessNSADual_zero (x : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ (witnessNSADual 0) x = x 0 + x 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, witnessNSADual_apply,
    mul_comm]

private lemma inner_witnessNSADual_one (x : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ (witnessNSADual 1) x = x 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, witnessNSADual_apply]

/-- Coordinate action of `witnessNSAOp`: `(x_0, x_1) ↦ (x_0 + 2 x_1, -x_1)`. -/
@[simp]
lemma witnessNSAOp_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    witnessNSAOp x i = if i = 0 then x 0 + 2 * x 1 else -x 1 := by
  rw [witnessNSAOp_def]
  fin_cases i
  · simp [inner_witnessNSADual_zero, inner_witnessNSADual_one, witnessNSABasis_apply]; ring
  · simp [inner_witnessNSADual_zero, inner_witnessNSADual_one, witnessNSABasis_apply]

/-- `(witnessNSABasis, witnessNSADual, witnessNSALam)` is a biorthogonal eigenbasis of
`witnessNSAOp`. -/
theorem witnessNSA_biorthogonal :
    IsBiorthogonalEigenbasis witnessNSAOp witnessNSALam witnessNSABasis witnessNSADual := by
  rw [isBiorthogonalEigenbasis_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro j; ext i; fin_cases j <;> fin_cases i <;> simp; norm_num
  · intro i j; fin_cases j <;> fin_cases i <;>
      simp [inner_witnessNSADual_zero, inner_witnessNSADual_one]
  · intro x; ext i; rw [Fin.sum_univ_two]
    fin_cases i <;>
      simp [inner_witnessNSADual_zero, inner_witnessNSADual_one, witnessNSABasis_apply]

/-- `witnessNSAOp` is genuinely non-self-adjoint: `A ≠ A†`. -/
theorem witnessNSA_not_selfAdjoint :
    witnessNSAOp ≠ ContinuousLinearMap.adjoint witnessNSAOp := by
  intro heq
  have hadj := witnessNSA_biorthogonal.adjoint_eigen 1
  have hval := congrArg (fun T ↦ T (witnessNSADual 1) 0) heq
  rw [hadj] at hval
  simp [witnessNSAOp_apply, witnessNSADual_apply] at hval

/-- Nontrivial quadratic multilinear map `G_2(u, v) = ⟨e_0^*, u⟩ ⟨e_0^*, v⟩ e_1`. -/
def witnessNSAG2 :
    ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2)) :=
  (ContinuousMultilinearMap.mkPiRing ℂ (Fin 2) (witnessNSABasis 1)).compContinuousLinearMap
    (fun _ ↦ innerSL ℂ (witnessNSADual 0))

lemma witnessNSAG2_def :
    witnessNSAG2 =
      (ContinuousMultilinearMap.mkPiRing ℂ (Fin 2) (witnessNSABasis 1)).compContinuousLinearMap
        (fun _ ↦ innerSL ℂ (witnessNSADual 0)) := by rfl

@[simp]
lemma witnessNSAG2_apply (v : Fin 2 → EuclideanSpace ℂ (Fin 2)) :
    witnessNSAG2 v =
      (inner ℂ (witnessNSADual 0) (v 0) * inner ℂ (witnessNSADual 0) (v 1)) •
        witnessNSABasis 1 := by
  simp [witnessNSAG2, Fin.prod_univ_two]

/-- Full nonlinearity `G(y) = ⟨e_0^*, y⟩^2 e_1 + ⟨e_0^*, y⟩^3 e_1` with leading quadratic term
`witnessNSAG2` and nonzero cubic perturbation. -/
def witnessNSAG (y : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  witnessNSAG2 (fun _ ↦ y) + (inner ℂ (witnessNSADual 0) y) ^ 3 • witnessNSABasis 1

lemma witnessNSAG_def :
    witnessNSAG =
      fun y ↦ witnessNSAG2 (fun _ ↦ y) +
        (inner ℂ (witnessNSADual 0) y) ^ 3 • witnessNSABasis 1 := by rfl

@[simp]
lemma witnessNSAG_apply (y : EuclideanSpace ℂ (Fin 2)) :
    witnessNSAG y =
      witnessNSAG2 (fun _ ↦ y) + (inner ℂ (witnessNSADual 0) y) ^ 3 • witnessNSABasis 1 := by rfl

/-- Exact global `C^∞` invariant manifold
`h(X) = (1/3 ⟨e_0^*, X⟩^2 + 1/4 ⟨e_0^*, X⟩^3) e_1`. -/
def witnessNSAManifold (X : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  ((3 : ℂ)⁻¹ * (inner ℂ (witnessNSADual 0) X) ^ 2 +
    (4 : ℂ)⁻¹ * (inner ℂ (witnessNSADual 0) X) ^ 3) • witnessNSABasis 1

lemma witnessNSAManifold_def :
    witnessNSAManifold =
      fun X ↦ ((3 : ℂ)⁻¹ * (inner ℂ (witnessNSADual 0) X) ^ 2 +
        (4 : ℂ)⁻¹ * (inner ℂ (witnessNSADual 0) X) ^ 3) • witnessNSABasis 1 := by rfl

@[simp]
lemma witnessNSAManifold_apply (X : EuclideanSpace ℂ (Fin 2)) :
    witnessNSAManifold X =
      ((3 : ℂ)⁻¹ * (inner ℂ (witnessNSADual 0) X) ^ 2 +
        (4 : ℂ)⁻¹ * (inner ℂ (witnessNSADual 0) X) ^ 3) • witnessNSABasis 1 := by rfl

private lemma witnessNSA_stable : ∀ n : Fin 2, 1 ≤ n.val → (witnessNSALam n).re < 0 := by
  intro n hn; fin_cases n <;> simp at hn ⊢

private lemma witnessNSA_nonneg : ∀ j : Fin 2, j.val < 1 → 0 ≤ (witnessNSALam j).re := by
  intro j hj; fin_cases j <;> simp at hj ⊢

private lemma witnessNSA_hasFDerivAt_manifold (X : EuclideanSpace ℂ (Fin 2)) :
    HasFDerivAt witnessNSAManifold
      ((((2 : ℂ) * (3 : ℂ)⁻¹ * inner ℂ (witnessNSADual 0) X +
        (3 : ℂ) * (4 : ℂ)⁻¹ * (inner ℂ (witnessNSADual 0) X) ^ 2) •
        innerSL ℂ (witnessNSADual 0)).smulRight (witnessNSABasis 1)) X := by
  let L : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := innerSL ℂ (witnessNSADual 0)
  have hL : HasFDerivAt (fun Y ↦ L Y) L X := L.hasFDerivAt
  have hsq : HasFDerivAt (fun Y ↦ (L Y) ^ 2) ((2 * L X) • L) X := by
    convert hL.mul hL using 1
    · funext Y; simp [pow_two]
    · ext v; simp [L]; ring
  have hcu : HasFDerivAt (fun Y ↦ (L Y) ^ 3) ((3 * (L X) ^ 2) • L) X := by
    convert hsq.mul hL using 1
    · funext Y; simp [pow_succ]
    · ext v; simp [L]; ring
  have hsc : HasFDerivAt
      (fun Y ↦ (3 : ℂ)⁻¹ * (L Y) ^ 2 + (4 : ℂ)⁻¹ * (L Y) ^ 3)
      (((2 : ℂ) * (3 : ℂ)⁻¹ * L X + (3 : ℂ) * (4 : ℂ)⁻¹ * (L X) ^ 2) • L) X := by
    convert (hsq.const_mul (3 : ℂ)⁻¹).add (hcu.const_mul (4 : ℂ)⁻¹) using 1
    ext v; simp [L]; ring
  simpa only [witnessNSAManifold_def, L, innerSL_apply_apply] using
    hsc.smul_const (witnessNSABasis 1)

/-- Direct instantiation of `thm_bf_invariant_manifold_approx` on the non-self-adjoint witness
`witnessNSAOp` (`A ≠ A†`), proving `𝔍(X) - h(X) = o(‖X‖^2)` along `H_c`. -/
theorem witnessNSA_thm_bf_approx :
    (fun X ↦ lyapunovPerronIntegralUnforced
        ((coarseLinearOp witnessNSAOp witnessNSABasis witnessNSADual 1).restrictScalars ℝ)
        ((smallLinearOp witnessNSAOp witnessNSABasis witnessNSADual 1).restrictScalars ℝ)
        (smallPolyMap witnessNSAG2 witnessNSABasis witnessNSADual 1) X -
      witnessNSAManifold X)
      =o[𝓝[Set.range (spectralCoarseProj witnessNSABasis witnessNSADual 1)] 0]
      (fun X ↦ ‖X‖ ^ 2) := by
  refine thm_bf_invariant_manifold_approx_of_re_nonneg (k := 2) (G := witnessNSAG) le_rfl
    witnessNSA_biorthogonal 1 witnessNSAG2 witnessNSA_stable witnessNSA_nonneg ?_ ?_ ?_ ?_ ?_ ?_
  · have hbigO3 : (fun y ↦ witnessNSAG y - witnessNSAG2 (fun _ ↦ y)) =O[𝓝 0] (fun y ↦ ‖y‖ ^ 3) :=
      Asymptotics.isBigO_iff.2 ⟨‖witnessNSADual 0‖ ^ 3 * ‖witnessNSABasis 1‖,
        Filter.Eventually.of_forall fun y ↦ by
          rw [witnessNSAG_apply, add_sub_cancel_left, norm_smul, norm_pow,
            Real.norm_of_nonneg (pow_nonneg (norm_nonneg y) 3)]
          have h1 : ‖inner ℂ (witnessNSADual 0) y‖ ^ 3 ≤ (‖witnessNSADual 0‖ * ‖y‖) ^ 3 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 3
          rw [mul_pow] at h1
          calc ‖inner ℂ (witnessNSADual 0) y‖ ^ 3 * ‖witnessNSABasis 1‖
              ≤ ‖witnessNSADual 0‖ ^ 3 * ‖y‖ ^ 3 * ‖witnessNSABasis 1‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ = ‖witnessNSADual 0‖ ^ 3 * ‖witnessNSABasis 1‖ * ‖y‖ ^ 3 := by ring⟩
    exact hbigO3.trans_isLittleO (isLittleO_norm_pow_succ 2)
  · have hL : ContDiff ℂ (2 : ℕ) (fun X ↦ inner ℂ (witnessNSADual 0) X) :=
      (innerSL ℂ (witnessNSADual 0)).contDiff
    exact (((contDiff_const.mul (hL.pow 2)).add (contDiff_const.mul (hL.pow 3))).smul
      contDiff_const).contDiffAt
  · simp [witnessNSAManifold_apply]
  · rw [(witnessNSA_hasFDerivAt_manifold 0).fderiv]; ext v; simp
  · intro X _
    rw [witnessNSAManifold_apply, map_smul,
      spectralSmallProj_eigen_of_ge witnessNSA_biorthogonal 1 (by simp)]
  · refine Filter.Eventually.of_forall fun X ↦ ?_
    rw [(witnessNSA_hasFDerivAt_manifold X).fderiv]
    have hPc_e1 := spectralCoarseProj_eigen_of_ge witnessNSA_biorthogonal 1 (n := 1) (by simp)
    have hPs_e1 := spectralSmallProj_eigen_of_ge witnessNSA_biorthogonal 1 (n := 1) (by simp)
    have hinner_e1 : inner ℂ (witnessNSADual 0) (witnessNSABasis 1) = 0 := by
      simpa using ((isBiorthogonalEigenbasis_iff _ _ _ _).1 witnessNSA_biorthogonal).2.1 1 0
    have hinner_Xh : inner ℂ (witnessNSADual 0) (X + witnessNSAManifold X) =
        inner ℂ (witnessNSADual 0) X := by
      rw [inner_add_right, witnessNSAManifold_apply, inner_smul_right, hinner_e1, mul_zero,
        add_zero]
    have hG_Xh : witnessNSAG (X + witnessNSAManifold X) =
        ((inner ℂ (witnessNSADual 0) X) ^ 2 + (inner ℂ (witnessNSADual 0) X) ^ 3) •
          witnessNSABasis 1 := by
      rw [witnessNSAG_apply, witnessNSAG2_apply, hinner_Xh, add_smul, pow_two]
    have hinner_Ac : inner ℂ (witnessNSADual 0)
        (coarseLinearOp witnessNSAOp witnessNSABasis witnessNSADual 1 X) =
        inner ℂ (witnessNSADual 0) X := by
      rw [inner_eStar_coarseLinearOp witnessNSA_biorthogonal 1 (by simp), witnessNSALam_zero,
        one_mul]
    rw [hG_Xh, map_smul, hPc_e1, smul_zero, add_zero, map_smul, hPs_e1,
      witnessNSAManifold_apply, smallLinearOp_def, map_smul,
      smallOp_eigen_of_ge witnessNSA_biorthogonal 1 (by simp), witnessNSALam_one, smul_smul,
      ← add_smul]
    simp only [smulRight_apply, smul_apply, innerSL_apply_apply, hinner_Ac, smul_eq_mul]
    congr 1; ring

/-- Direct instantiation of `lyapunovPerronIntegralUnforced_sub_fmt_isBigO` (Remark `Rem_FMT`) on
the non-self-adjoint witness `witnessNSAOp`. -/
theorem witnessNSA_fmt_isBigO :
    (fun X ↦ lyapunovPerronIntegralUnforced
        ((coarseLinearOp witnessNSAOp witnessNSABasis witnessNSADual 1).restrictScalars ℝ)
        ((smallLinearOp witnessNSAOp witnessNSABasis witnessNSADual 1).restrictScalars ℝ)
        (smallPolyMap witnessNSAG2 witnessNSABasis witnessNSADual 1) X -
      (-smallOpInv witnessNSALam witnessNSABasis witnessNSADual 1
        (smallPolyMap witnessNSAG2 witnessNSABasis witnessNSADual 1 X)))
      =O[𝓝[Set.range (spectralCoarseProj witnessNSABasis witnessNSADual 1)] 0]
      (fun X ↦ ‖X‖ ^ 2) :=
  lyapunovPerronIntegralUnforced_sub_fmt_isBigO witnessNSA_biorthogonal 1 witnessNSAG2
    witnessNSA_stable (satisfiesNonResonance_of_re_nonneg witnessNSA_stable witnessNSA_nonneg)

/-- Non-degeneracy of the witness at `e_0 ∈ H_c`: `𝔍(e_0) = (1/3) e_1`, `h(e_0) = (7/12) e_1`,
`-A_s⁻¹ Π_s G_2(e_0) = e_1`, so `𝔍(e_0) ≠ h(e_0)` and `𝔍(e_0) ≠ -A_s⁻¹ Π_s G_2(e_0)`. -/
theorem witnessNSA_nontrivial :
    lyapunovPerronIntegralUnforced
        ((coarseLinearOp witnessNSAOp witnessNSABasis witnessNSADual 1).restrictScalars ℝ)
        ((smallLinearOp witnessNSAOp witnessNSABasis witnessNSADual 1).restrictScalars ℝ)
        (smallPolyMap witnessNSAG2 witnessNSABasis witnessNSADual 1) (witnessNSABasis 0) =
      (3 : ℂ)⁻¹ • witnessNSABasis 1 ∧
    -smallOpInv witnessNSALam witnessNSABasis witnessNSADual 1
        (smallPolyMap witnessNSAG2 witnessNSABasis witnessNSADual 1 (witnessNSABasis 0)) =
      witnessNSABasis 1 ∧
    witnessNSAManifold (witnessNSABasis 0) ≠
      lyapunovPerronIntegralUnforced
        ((coarseLinearOp witnessNSAOp witnessNSABasis witnessNSADual 1).restrictScalars ℝ)
        ((smallLinearOp witnessNSAOp witnessNSABasis witnessNSADual 1).restrictScalars ℝ)
        (smallPolyMap witnessNSAG2 witnessNSABasis witnessNSADual 1) (witnessNSABasis 0) := by
  have he0_coarse := spectralCoarseProj_eigen_of_lt witnessNSA_biorthogonal 1 (j := 0) (by simp)
  have hinner0 : inner ℂ (witnessNSADual 0) (witnessNSABasis 0) = 1 := by
    rw [inner_witnessNSADual_zero]; simp
  have hinner1 : inner ℂ (witnessNSADual 1) (witnessNSABasis 1) = 1 := by
    rw [inner_witnessNSADual_one]; simp
  have hfilt : Finset.univ.filter (fun n : Fin 2 ↦ 1 ≤ n.val) = {1} := by decide
  have hJ : lyapunovPerronIntegralUnforced
      ((coarseLinearOp witnessNSAOp witnessNSABasis witnessNSADual 1).restrictScalars ℝ)
      ((smallLinearOp witnessNSAOp witnessNSABasis witnessNSADual 1).restrictScalars ℝ)
      (smallPolyMap witnessNSAG2 witnessNSABasis witnessNSADual 1) (witnessNSABasis 0) =
      (3 : ℂ)⁻¹ • witnessNSABasis 1 := by
    rw [lyapunovPerronIntegralUnforced_quad_eq_imQuadParam (by omega : 1 ≤ 2)
      witnessNSA_biorthogonal witnessNSAG2
      (satisfiesNonResonance_of_re_nonneg witnessNSA_stable witnessNSA_nonneg)
      (witnessNSABasis 0) he0_coarse, hfilt, Finset.sum_singleton, imQuadParam_def,
      Fin.sum_univ_one, Fin.sum_univ_one, interactionCoeff_def, spectralGap_def]
    simp only [Fin.castLE_zero, Matrix.cons_val_zero, Matrix.cons_val_one, witnessNSAG2_apply,
      witnessNSALam_zero, witnessNSALam_one, hinner0, mul_one, one_smul, hinner1]
    congr 1; norm_num
  have hFMT : -smallOpInv witnessNSALam witnessNSABasis witnessNSADual 1
      (smallPolyMap witnessNSAG2 witnessNSABasis witnessNSADual 1 (witnessNSABasis 0)) =
      witnessNSABasis 1 := by
    have hlam_ne : ∀ n : Fin 2, 1 ≤ n.val → witnessNSALam n ≠ 0 := fun n hn h0 ↦ by
      have h := witnessNSA_stable n hn
      rw [h0, Complex.zero_re] at h
      exact lt_irrefl 0 h
    rw [neg_smallOpInv_smallPolyMap_quad_eq_fmtQuadParam (by omega : 1 ≤ 2)
      witnessNSA_biorthogonal witnessNSAG2 hlam_ne (witnessNSABasis 0) he0_coarse, hfilt,
      Finset.sum_singleton, fmtQuadParam_def, Fin.sum_univ_one, Fin.sum_univ_one,
      interactionCoeff_def]
    simp [witnessNSAG2_apply, witnessNSALam_one, hinner0, hinner1]
  refine ⟨hJ, hFMT, ?_⟩
  rw [hJ, witnessNSAManifold_apply, hinner0]
  intro heq
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) heq
  simp only [PiLp.smul_apply, witnessNSABasis_apply, Fin.one_eq_zero_iff, smul_eq_mul] at h1
  norm_num at h1

end NonSelfAdjointWitness

end Papers.arxiv_2307_06537

end
