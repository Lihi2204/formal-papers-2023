module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernd Hofmann, Chantal Klinkhammer, Robert Plato, "New results for variational regularization with
oversmoothing penalty term in Banach spaces", arXiv:2305.00232 (v1),
https://arxiv.org/abs/2305.00232. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.PositiveTypeOperator.Logarithm
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2305_00232.Assumptions
public import Papers.arxiv_2305_00232.LowOrderPrep
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Counterexamples to Source Statement Discrepancies (Parts 1--2)

This file records the compiling counterexamples for the first two literal statement discrepancies
identified in `HKP_arxiv.tex` (`arXiv:2305.00232v1`):

1. **Section 7.3, item (d) (`\label{it:low_oder_prep_d}`, line 1211)**:
   The source writes $\phi(\chi_{\pm 1, q}(t)) \sim q \phi(t)$ as $t \to 0$, whereas the true
   asymptotic prefactor is $q^{-1}$ (proved in `LowOrderPrep.lean`). At $q = 2$,
   $\phi(\chi_{\pm 1, 2}(t)) / (2 \phi(t)) \to 1/4 \ne 1$, re-exported as
   `erratum_lowOrderPrep_d_pos_counterexample` and `erratum_lowOrderPrep_d_neg_counterexample`.

2. **Section 3, Theorem `\ref{th:apriori}`, item 3 (lines 430--437)**:
   The source asserts that for any $u^\dagger \in D(\log G)$ and a priori parameter choice
   $\alpha(\delta) \sim \delta$, $\|u_{\alpha(\delta)}^\delta - u^\dagger\| = O(\phi(\delta))$ as
   $\delta \to 0^+$. Under Assumption `\ref{th:main_assump}`, however, when $0 < r \le a / (a + 1)$
   (equivalently $\kappa a \ge 1$), the stability term $\delta / \alpha(\delta)^{\kappa a}$ fails
   to vanish. We construct an explicit Hilbert-space example on $\ell^2(\mathbb{N}, \mathbb{R})$
   with $X = Y = Z = \ell^2(\mathbb{N}, \mathbb{R})$, $e_Z$ the Riesz duality isometry,
   $G = F = \mathrm{diag}(2^{-n})$, $u^\dagger = \bar{u} = 0 \in D(\log G)$, $a = 1$,
   $\kappa_* = 1$, $r = 1/2 = a / (a + 1)$, and $\alpha(\delta) = \delta$, satisfying every
   hypothesis of `MainAssumptions` (`erratumEll2Assumptions`) while for noisy data
   $f_\delta = \delta e_k$ ($2\delta \le 2^{-k} < 4\delta$), every Tikhonov minimizer $u_\delta$
   satisfies $\|u_\delta - u^\dagger\| \ge 3 / 16$ (`erratumEll2_norm_ge`), refuting both
   $O(\phi(\delta))$ convergence (`erratumEll2_not_isBigO_lowOrderPhi`) and convergence to $0$
   (`erratumEll2_not_tendsto_zero`). In `apriori_lowOrder`, adding the sharp condition
   $a / (a + 1) < r$ restores the theorem.

For the third discrepancy (statements omitting $u^\dagger \in \overline{\mathcal{R}(G)}$ on
$L^\infty(0, 1)$), see `Papers.arxiv_2305_00232.ErrataNonDense`.

## Main declarations

* `Papers.arxiv_2305_00232.erratum_lowOrderPrep_d_pos_counterexample`,
  `Papers.arxiv_2305_00232.erratum_lowOrderPrep_d_neg_counterexample`
* `Papers.arxiv_2305_00232.erratumEll2Dual`,
  `Papers.arxiv_2305_00232.erratumEll2Dual_apply_apply`,
  `Papers.arxiv_2305_00232.erratumEll2Seq`,
  `Papers.arxiv_2305_00232.erratumEll2Seq_apply`,
  `Papers.arxiv_2305_00232.erratumEll2G`,
  `Papers.arxiv_2305_00232.erratumEll2G_apply`,
  `Papers.arxiv_2305_00232.erratumEll2Assumptions`
* `Papers.arxiv_2305_00232.erratumEll2Assumptions_r_eq`,
  `Papers.arxiv_2305_00232.erratumEll2_u_dag_mem_logDomain`,
  `Papers.arxiv_2305_00232.erratumIndex`,
  `Papers.arxiv_2305_00232.erratumEll2NoisyData`,
  `Papers.arxiv_2305_00232.erratumEll2_noisyData_norm_le`,
  `Papers.arxiv_2305_00232.erratumEll2_norm_ge`,
  `Papers.arxiv_2305_00232.erratumEll2_not_isBigO_lowOrderPhi`,
  `Papers.arxiv_2305_00232.erratumEll2_not_tendsto_zero`

## Source correspondence

Formalizes counterexamples to literal statements in `HKP_arxiv.tex`
(`arXiv:2305.00232v1`):
* Section 7.3, item (d) (`\label{it:low_oder_prep_d}`, line 1211).
* Section 3, Theorem `\ref{th:apriori}`, item 3 (lines 430--437).

## Formalization notes

See `Papers/arxiv_2305_00232/README.md` (`## Formalization Notes`, Items 1--2).
-/

public section
noncomputable section

open Asymptotics Filter Set Topology
open scoped lp ENNReal NNReal

namespace Papers.arxiv_2305_00232

/-! ### 1. Section 7.3(d) Counterexample at `q = 2` -/

section LowOrderPrepErratum

/-- Counterexample to the literal `q * φ(t)` prefactor in Section 7.3(d) for `χ_{1, 2}`. -/
theorem erratum_lowOrderPrep_d_pos_counterexample :
    ¬ Tendsto (fun t ↦ lowOrderPhi (lowOrderChiPos 2 t) / (2 * lowOrderPhi t))
      (𝓝[>] 0) (𝓝 1) :=
  not_tendsto_lowOrderPhi_comp_lowOrderChiPos_div_mul

/-- Counterexample to the literal `q * φ(t)` prefactor in Section 7.3(d) for `χ_{-1, 2}`. -/
theorem erratum_lowOrderPrep_d_neg_counterexample :
    ¬ Tendsto (fun t ↦ lowOrderPhi (lowOrderChiNeg 2 t) / (2 * lowOrderPhi t))
      (𝓝[>] 0) (𝓝 1) :=
  not_tendsto_lowOrderPhi_comp_lowOrderChiNeg_div_mul

end LowOrderPrepErratum

/-! ### 2. `ℓ²(ℕ, ℝ)` Counterexample to Literal Theorem `\ref{th:apriori}`, Item 3 (`r = 1 / 2`) -/

section AprioriLowOrderErratum

/-- Real Riesz linear isometric isomorphism `ℓ²(ℕ, ℝ) ≃ₗᵢ[ℝ] StrongDual ℝ ℓ²(ℕ, ℝ)`. -/
def erratumEll2Dual : ℓ²(ℕ, ℝ) ≃ₗᵢ[ℝ] StrongDual ℝ ℓ²(ℕ, ℝ) :=
  { toFun := fun x ↦ InnerProductSpace.toDual ℝ ℓ²(ℕ, ℝ) x
    invFun := (InnerProductSpace.toDual ℝ ℓ²(ℕ, ℝ)).symm
    left_inv := (InnerProductSpace.toDual ℝ ℓ²(ℕ, ℝ)).left_inv
    right_inv := (InnerProductSpace.toDual ℝ ℓ²(ℕ, ℝ)).right_inv
    map_add' := fun x y ↦ map_add (InnerProductSpace.toDual ℝ ℓ²(ℕ, ℝ)) x y
    map_smul' := fun c x ↦ by
      ext y
      simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real]
    norm_map' := (InnerProductSpace.toDual ℝ ℓ²(ℕ, ℝ)).norm_map }

/-- Evaluation of `erratumEll2Dual x y` as the real `ℓ²` inner product `⟪x, y⟫`. -/
@[simp]
theorem erratumEll2Dual_apply_apply (x y : ℓ²(ℕ, ℝ)) :
    erratumEll2Dual x y = inner ℝ x y :=
  InnerProductSpace.toDual_apply_apply

private def erratumNNSeq (n : ℕ) : ℝ≥0 :=
  (2⁻¹ : ℝ≥0) ^ n

private lemma erratumNNSeq_antitone : Antitone erratumNNSeq :=
  antitone_nat_of_succ_le fun n ↦ by
    dsimp [erratumNNSeq]
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (by positivity) n) (by norm_num)

/-- Bounded scalar sequence `n ↦ (2 : ℝ)⁻¹ ^ n` in `ℓ^∞(ℕ, ℝ)`. -/
def erratumEll2Seq : ℓ^∞(ℕ, ℝ) :=
  lp.ofAntitone ℝ erratumNNSeq_antitone

/-- Evaluation of `erratumEll2Seq n`. -/
@[simp]
theorem erratumEll2Seq_apply (n : ℕ) : erratumEll2Seq n = (2⁻¹ : ℝ) ^ n := by
  simp [erratumEll2Seq, erratumNNSeq]

private lemma erratumEll2Seq_pos (n : ℕ) : 0 < erratumEll2Seq n := by
  rw [erratumEll2Seq_apply]
  positivity

/-- Resolvent sequence `n ↦ (2⁻¹ ^ n + s)⁻¹` in `ℓ^∞(ℕ, ℝ)` for `s > 0`. -/
private def erratumResolventSeq (s : ℝ) (hs : 0 < s) : ℓ^∞(ℕ, ℝ) :=
  ⟨fun n ↦ (erratumEll2Seq n + s)⁻¹, memℓp_infty ⟨s⁻¹, by
    rintro _ ⟨n, rfl⟩
    change ‖(erratumEll2Seq n + s)⁻¹‖ ≤ s⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (add_pos (erratumEll2Seq_pos n) hs).le)]
    exact inv_anti₀ hs (le_add_of_nonneg_left (erratumEll2Seq_pos n).le)⟩⟩

private lemma erratumResolventSeq_apply (s : ℝ) (hs : 0 < s) (n : ℕ) :
    erratumResolventSeq s hs n = (erratumEll2Seq n + s)⁻¹ :=
  rfl

/-- Diagonal scale generator `G = diag(2⁻¹ ^ n)` on `ℓ²(ℕ, ℝ)`. -/
def erratumEll2G : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ) :=
  lp.diagonalCLM erratumEll2Seq

/-- Coordinatewise action of `erratumEll2G`. -/
@[simp]
theorem erratumEll2G_apply (x : ℓ²(ℕ, ℝ)) (n : ℕ) :
    erratumEll2G x n = (2⁻¹ : ℝ) ^ n * x n := by
  simp [erratumEll2G]

private lemma isPositiveType_erratumEll2G : erratumEll2G.IsPositiveType 1 := by
  refine ContinuousLinearMap.isPositiveType_iff.mpr ⟨one_pos, fun s hs ↦ ?_⟩
  let R : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ) := lp.diagonalCLM (erratumResolventSeq s hs)
  have hmulL : R.comp (erratumEll2G + s • ContinuousLinearMap.id ℝ ℓ²(ℕ, ℝ)) =
      ContinuousLinearMap.id ℝ ℓ²(ℕ, ℝ) := by
    ext x n
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, R, erratumEll2G, lp.diagonalCLM_apply, lp.coeFn_add,
      Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, erratumResolventSeq_apply]
    have hne : erratumEll2Seq n + s ≠ 0 := (add_pos (erratumEll2Seq_pos n) hs).ne'
    calc (erratumEll2Seq n + s)⁻¹ * (erratumEll2Seq n * x n + s * x n)
        = ((erratumEll2Seq n + s)⁻¹ * (erratumEll2Seq n + s)) * x n := by ring
      _ = x n := by rw [inv_mul_cancel₀ hne, one_mul]
  have hmulR : (erratumEll2G + s • ContinuousLinearMap.id ℝ ℓ²(ℕ, ℝ)).comp R =
      ContinuousLinearMap.id ℝ ℓ²(ℕ, ℝ) := by
    ext x n
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, R, erratumEll2G, lp.diagonalCLM_apply, lp.coeFn_add,
      Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, erratumResolventSeq_apply]
    have hne : erratumEll2Seq n + s ≠ 0 := (add_pos (erratumEll2Seq_pos n) hs).ne'
    calc erratumEll2Seq n * ((erratumEll2Seq n + s)⁻¹ * x n) +
          s * ((erratumEll2Seq n + s)⁻¹ * x n)
        = ((erratumEll2Seq n + s) * (erratumEll2Seq n + s)⁻¹) * x n := by ring
      _ = x n := by rw [mul_inv_cancel₀ hne, one_mul]
  let e : ℓ²(ℕ, ℝ) ≃L[ℝ] ℓ²(ℕ, ℝ) :=
    ContinuousLinearEquiv.equivOfInverse
      (erratumEll2G + s • ContinuousLinearMap.id ℝ ℓ²(ℕ, ℝ)) R
      (fun x ↦ DFunLike.congr_fun hmulL x) (fun x ↦ DFunLike.congr_fun hmulR x)
  refine ⟨e, rfl, ?_⟩
  change ‖R‖ ≤ 1 / s
  dsimp only [R]
  rw [lp.norm_diagonalCLM]
  refine lp.norm_le_of_forall_le (by positivity) fun n ↦ ?_
  rw [erratumResolventSeq_apply,
    Real.norm_of_nonneg (inv_nonneg.mpr (add_pos (erratumEll2Seq_pos n) hs).le), one_div]
  exact inv_anti₀ hs (le_add_of_nonneg_left (erratumEll2Seq_pos n).le)

private lemma injective_erratumEll2G : Function.Injective erratumEll2G := by
  intro x y hxy
  ext n
  have h : erratumEll2G x n = erratumEll2G y n := congrArg (fun f : ℓ²(ℕ, ℝ) ↦ f n) hxy
  rw [erratumEll2G_apply, erratumEll2G_apply] at h
  exact mul_left_cancel₀ (pow_ne_zero n (by norm_num)) h

private lemma unboundedInv_erratumEll2G :
    ¬ ∃ C : ℝ, ∀ u : ℓ²(ℕ, ℝ), ‖u‖ ≤ C * ‖erratumEll2G u‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.logb 2 (max C 1) + 1)
  let e : ℓ²(ℕ, ℝ) := lp.single 2 n 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hGe : erratumEll2G e = (2⁻¹ : ℝ) ^ n • e := by
    refine lp.ext (funext fun k ↦ ?_)
    change erratumEll2G e k = ((2⁻¹ : ℝ) ^ n • e) k
    rw [erratumEll2G_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = n
    · subst hk
      rfl
    · dsimp only [e]
      rw [lp.coeFn_single]
      simp [hk]
  have hGe_norm : ‖erratumEll2G e‖ = (2⁻¹ : ℝ) ^ n := by
    rw [hGe, norm_smul, he_norm, mul_one, Real.norm_of_nonneg (by positivity)]
  have hle := hC e
  rw [he_norm, hGe_norm] at hle
  have hpow_gt : max C 1 < (2 : ℝ) ^ n := by
    have hlog : Real.logb 2 (max C 1) < (n : ℝ) := by linarith
    have hlt := (Real.logb_lt_iff_lt_rpow one_lt_two (by positivity)).mp hlog
    simpa [Real.rpow_natCast] using hlt
  have hC_lt : C < (2 : ℝ) ^ n := (le_max_left C 1).trans_lt hpow_gt
  have h1 : (2 : ℝ) ^ n ≤ C := by
    calc (2 : ℝ) ^ n = ((2⁻¹ : ℝ) ^ n)⁻¹ := by rw [inv_pow, inv_inv]
      _ ≤ (C * (2⁻¹ : ℝ) ^ n) / (2⁻¹ : ℝ) ^ n := by
          rw [inv_eq_one_div]
          exact div_le_div_of_nonneg_right hle (by positivity)
      _ = C := mul_div_cancel_right₀ C (pow_ne_zero n (by norm_num))
  linarith

private lemma not_finiteDimensional_ell2 : ¬ FiniteDimensional ℝ ℓ²(ℕ, ℝ) := by
  intro hfin
  have hcard : Cardinal.mk ℕ ≤ Module.rank ℝ ℓ²(ℕ, ℝ) :=
    (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).cardinal_le_rank
  have hlt : Module.rank ℝ ℓ²(ℕ, ℝ) < Cardinal.aleph0 := Module.rank_lt_aleph0 ℝ ℓ²(ℕ, ℝ)
  have hnat : Cardinal.aleph0 ≤ Module.rank ℝ ℓ²(ℕ, ℝ) := by simpa using hcard
  exact hlt.not_ge hnat

private lemma hasPreadjoint_erratumEll2G : HasPreadjoint erratumEll2Dual erratumEll2G := by
  rw [hasPreadjoint_iff]
  refine ⟨erratumEll2G, fun u v ↦ ?_⟩
  rw [erratumEll2Dual_apply_apply, erratumEll2Dual_apply_apply, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [erratumEll2G_apply, erratumEll2G_apply, Real.inner_apply, Real.inner_apply]
  ring

private lemma posTypeScaleNorm_neg_one_erratumEll2G (u : ℓ²(ℕ, ℝ)) :
    erratumEll2G.posTypeScaleNorm (-1) u = ‖erratumEll2G u‖ := by
  rw [erratumEll2G.posTypeScaleNorm_neg zero_le_one, erratumEll2G.posTypePow_one]

local instance instSeparableSpaceEll2 : TopologicalSpace.SeparableSpace ℓ²(ℕ, ℝ) :=
  lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)

/-- `MainAssumptions` inhabitant on `X = Y = Z = ℓ²(ℕ, ℝ)` with `G = F = erratumEll2G`,
`u† = ubar = 0`, `a = 1`, `κ_* = 1`, `r = 1 / 2 = a / (a + 1)`, and `c_a = c_b = c₀ = c₁ = 1`.
This satisfies every standing assumption of `arXiv:2305.00232v1` (Assumption `\ref{th:main_assump}`)
with `κ * a = 1`. -/
def erratumEll2Assumptions :
    MainAssumptions (X := ℓ²(ℕ, ℝ)) (Y := ℓ²(ℕ, ℝ)) (Z := ℓ²(ℕ, ℝ)) erratumEll2Dual where
  G := erratumEll2G
  κ := 1
  isPositiveType_G := isPositiveType_erratumEll2G
  injective_G := injective_erratumEll2G
  unboundedInv_G := unboundedInv_erratumEll2G
  infiniteDim_X := not_finiteDimensional_ell2
  preadjoint_G := hasPreadjoint_erratumEll2G
  F := erratumEll2G
  DF := Set.univ
  weakStarToWeakCont_F := (isWeakStarToWeakSeqContOn_iff).mpr fun u u₀ _ _ hu ↦ by
    rw [weakTendsto_iff]
    intro φ
    obtain ⟨v, hv⟩ := (InnerProductSpace.toDual ℝ ℓ²(ℕ, ℝ)).surjective φ
    have h_inner : ∀ y : ℓ²(ℕ, ℝ), φ y = erratumEll2Dual y v := fun y ↦ by
      rw [← hv, InnerProductSpace.toDual_apply_apply, erratumEll2Dual_apply_apply,
        real_inner_comm]
    have hG := weakStarTendsto_map_of_hasPreadjoint hasPreadjoint_erratumEll2G hu
    have hv_lim := (weakStarTendsto_iff.mp hG) v
    simpa only [h_inner] using hv_lim
  seqWeakStarClosed_DF := (isSeqWeakStarClosed_iff).mpr fun _ _ _ _ ↦ trivial
  r := 1 / 2
  r_pos := by norm_num
  u_dag := 0
  f_dag := 0
  eq_u_dag := map_zero erratumEll2G
  u_dag_mem_interior := by simp
  ubar := 0
  ubar_mem_DF := trivial
  ubar_mem_range := Submodule.zero_mem _
  a := 1
  c_a := 1
  c_b := 1
  c₀ := 1
  c₁ := 1
  a_pos := one_pos
  c_a_pos := one_pos
  c_a_le_c_b := le_rfl
  c₀_pos := one_pos
  c₁_pos := one_pos
  norm_sub_le_upper := fun u _ _ _ ↦ by
    rw [sub_zero, sub_zero, posTypeScaleNorm_neg_one_erratumEll2G, one_mul]
  lower_le_norm_sub := fun u _ _ _ ↦ by
    rw [sub_zero, sub_zero, posTypeScaleNorm_neg_one_erratumEll2G, one_mul]

/-- Field equation `erratumEll2Assumptions.G = erratumEll2G`. -/
@[simp]
theorem erratumEll2Assumptions_G : erratumEll2Assumptions.G = erratumEll2G := by
  rw [erratumEll2Assumptions]

/-- Field equation `erratumEll2Assumptions.F = erratumEll2G`. -/
@[simp]
theorem erratumEll2Assumptions_F : erratumEll2Assumptions.F = erratumEll2G := by
  rw [erratumEll2Assumptions]

/-- Field equation `erratumEll2Assumptions.DF = Set.univ`. -/
@[simp]
theorem erratumEll2Assumptions_DF : erratumEll2Assumptions.DF = Set.univ := by
  rw [erratumEll2Assumptions]

/-- Field equation `erratumEll2Assumptions.r = 1 / 2`. -/
@[simp]
theorem erratumEll2Assumptions_r : erratumEll2Assumptions.r = 1 / 2 := by
  rw [erratumEll2Assumptions]

/-- Field equation `erratumEll2Assumptions.u_dag = 0`. -/
@[simp]
theorem erratumEll2Assumptions_u_dag : erratumEll2Assumptions.u_dag = 0 := by
  rw [erratumEll2Assumptions]

/-- Field equation `erratumEll2Assumptions.f_dag = 0`. -/
@[simp]
theorem erratumEll2Assumptions_f_dag : erratumEll2Assumptions.f_dag = 0 := by
  rw [erratumEll2Assumptions]

/-- Field equation `erratumEll2Assumptions.ubar = 0`. -/
@[simp]
theorem erratumEll2Assumptions_ubar : erratumEll2Assumptions.ubar = 0 := by
  rw [erratumEll2Assumptions]

/-- Field equation `erratumEll2Assumptions.a = 1`. -/
@[simp]
theorem erratumEll2Assumptions_a : erratumEll2Assumptions.a = 1 := by
  rw [erratumEll2Assumptions]

/-- The penalty exponent in `erratumEll2Assumptions` satisfies `r = 1 / 2 = a / (a + 1)`, so
`kappaParam r a * a = 1`. -/
theorem erratumEll2Assumptions_r_eq :
    erratumEll2Assumptions.r = 1 / 2 ∧
      erratumEll2Assumptions.r = erratumEll2Assumptions.a / (erratumEll2Assumptions.a + 1) ∧
      kappaParam erratumEll2Assumptions.r erratumEll2Assumptions.a *
        erratumEll2Assumptions.a = 1 := by
  rw [erratumEll2Assumptions_r, erratumEll2Assumptions_a]
  refine ⟨rfl, by norm_num, ?_⟩
  rw [kappaParam_def]; norm_num

/-- `u† = 0` belongs to `D(log erratumEll2G)` (low-order smoothness holds). -/
theorem erratumEll2_u_dag_mem_logDomain :
    erratumEll2Assumptions.u_dag ∈ erratumEll2Assumptions.G.posTypeLogDomain := by
  rw [erratumEll2Assumptions_u_dag]
  exact Submodule.zero_mem _

/-- Index `k(δ)` choosing `2 * δ ≤ (2⁻¹ : ℝ) ^ k < 4 * δ` for `0 < δ ≤ 1 / 4`. -/
def erratumIndex (δ : ℝ) : ℕ :=
  Nat.floor (Real.logb 2 (1 / (2 * δ)))

/-- Definitional unfolding of `erratumIndex`. -/
theorem erratumIndex_def (δ : ℝ) :
    erratumIndex δ = Nat.floor (Real.logb 2 (1 / (2 * δ))) := by
  rw [erratumIndex]

private lemma erratumIndex_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    2 * δ ≤ (2⁻¹ : ℝ) ^ erratumIndex δ ∧ (2⁻¹ : ℝ) ^ erratumIndex δ < 4 * δ := by
  rw [erratumIndex_def]
  have hx_ge : 2 ≤ 1 / (2 * δ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlog_ge : 1 ≤ Real.logb 2 (1 / (2 * δ)) := by
    refine (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mpr ?_
    simpa only [Real.rpow_one] using hx_ge
  have hlog_nn : 0 ≤ Real.logb 2 (1 / (2 * δ)) := le_trans zero_le_one hlog_ge
  have hk_le : (Nat.floor (Real.logb 2 (1 / (2 * δ))) : ℝ) ≤ Real.logb 2 (1 / (2 * δ)) :=
    Nat.floor_le hlog_nn
  have hlt_k1 : Real.logb 2 (1 / (2 * δ)) < (Nat.floor (Real.logb 2 (1 / (2 * δ))) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h2k_le : (2 : ℝ) ^ Nat.floor (Real.logb 2 (1 / (2 * δ))) ≤ 1 / (2 * δ) := by
    rw [← Real.rpow_natCast]
    exact (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mp hk_le
  have hlt_2k1 : 1 / (2 * δ) < (2 : ℝ) ^ (Nat.floor (Real.logb 2 (1 / (2 * δ))) + 1) := by
    rw [← Real.rpow_natCast]
    push_cast
    exact (Real.logb_lt_iff_lt_rpow one_lt_two (by positivity)).mp hlt_k1
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ Nat.floor (Real.logb 2 (1 / (2 * δ))) := by positivity
  refine ⟨?_, ?_⟩
  · rw [inv_pow, inv_eq_one_div, le_div_iff₀ h2k_pos]
    have h2 : (2 * δ) * (2 : ℝ) ^ Nat.floor (Real.logb 2 (1 / (2 * δ))) ≤
        (2 * δ) * (1 / (2 * δ)) :=
      mul_le_mul_of_nonneg_left h2k_le (by positivity)
    rwa [mul_one_div_cancel (show 2 * δ ≠ 0 by positivity)] at h2
  · rw [inv_pow, inv_eq_one_div, div_lt_iff₀ h2k_pos]
    have hpow1 : (2 : ℝ) ^ (Nat.floor (Real.logb 2 (1 / (2 * δ))) + 1) =
        2 * (2 : ℝ) ^ Nat.floor (Real.logb 2 (1 / (2 * δ))) := by
      rw [pow_succ']
    rw [hpow1] at hlt_2k1
    have h1 : (2 * δ) * (1 / (2 * δ)) <
        (2 * δ) * (2 * (2 : ℝ) ^ Nat.floor (Real.logb 2 (1 / (2 * δ)))) :=
      mul_lt_mul_of_pos_left hlt_2k1 (by positivity)
    rw [mul_one_div_cancel (show 2 * δ ≠ 0 by positivity)] at h1
    linarith

/-- Perturbed right-hand side `fδ(δ) = δ • lp.single 2 (erratumIndex δ) 1` in `ℓ²(ℕ, ℝ)`. -/
def erratumEll2NoisyData (δ : ℝ) : ℓ²(ℕ, ℝ) :=
  δ • lp.single 2 (erratumIndex δ) 1

/-- Definitional unfolding of `erratumEll2NoisyData`. -/
theorem erratumEll2NoisyData_def (δ : ℝ) :
    erratumEll2NoisyData δ = δ • lp.single 2 (erratumIndex δ) 1 := by
  rw [erratumEll2NoisyData]

/-- Exact noise bound `‖erratumEll2NoisyData δ - f_dag‖ ≤ δ` for `0 ≤ δ`. -/
theorem erratumEll2_noisyData_norm_le {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖erratumEll2NoisyData δ - erratumEll2Assumptions.f_dag‖ ≤ δ := by
  rw [erratumEll2Assumptions_f_dag, sub_zero, erratumEll2NoisyData_def, norm_smul,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs, norm_one, mul_one,
    abs_of_nonneg hδ]

/-- For `0 < δ ≤ 1 / 4`, every Tikhonov minimizer `u` for `erratumEll2Assumptions` at parameter
`α = δ` and data `fδ = erratumEll2NoisyData δ` satisfies `3 / 16 ≤ ‖u - u†‖`, failing to vanish
as `δ → 0⁺`. -/
theorem erratumEll2_norm_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) {u : ℓ²(ℕ, ℝ)}
    (hu : IsTikhonovMinimizer erratumEll2Assumptions.G erratumEll2Assumptions.F
      erratumEll2Assumptions.DF erratumEll2Assumptions.r δ erratumEll2Assumptions.ubar
      (erratumEll2NoisyData δ) u) :
    (3 / 16 : ℝ) ≤ ‖u - erratumEll2Assumptions.u_dag‖ := by
  let k : ℕ := erratumIndex δ
  have hk := erratumIndex_bounds hδ0 hδ1
  have hck_pos : 0 < (2⁻¹ : ℝ) ^ k := by positivity
  let v : ℓ²(ℕ, ℝ) := lp.single 2 k (δ * ((2⁻¹ : ℝ) ^ k)⁻¹)
  let w : ℓ²(ℕ, ℝ) := lp.single 2 k (δ * (((2⁻¹ : ℝ) ^ k)⁻¹) ^ 2)
  have hGv : erratumEll2G v = erratumEll2NoisyData δ := by
    refine lp.ext (funext fun j ↦ ?_)
    change erratumEll2G v j = erratumEll2NoisyData δ j
    rw [erratumEll2G_apply, erratumEll2NoisyData_def, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    dsimp only [v, k]
    rw [lp.single_apply, lp.single_apply]
    by_cases hj : j = erratumIndex δ
    · subst hj
      simp only [Pi.single_eq_same, mul_one]
      have hne : (2⁻¹ : ℝ) ^ erratumIndex δ ≠ 0 := by positivity
      field_simp [hne]
    · simp [hj]
  have hGw : erratumEll2G w = v := by
    refine lp.ext (funext fun j ↦ ?_)
    change erratumEll2G w j = v j
    rw [erratumEll2G_apply]
    dsimp only [w, v]
    rw [lp.coeFn_single, lp.coeFn_single]
    by_cases hj : j = k
    · subst j
      simp only [Pi.single_eq_same]
      field_simp [hck_pos.ne']
    · simp [hj]
  have hw_norm : ‖w‖ = δ * (((2⁻¹ : ℝ) ^ k)⁻¹) ^ 2 := by
    dsimp only [w]
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_of_nonneg
      (mul_nonneg hδ0.le (sq_nonneg _))]
  have hv_range : v - erratumEll2Assumptions.ubar ∈
      LinearMap.range (erratumEll2Assumptions.G : ℓ²(ℕ, ℝ) →ₗ[ℝ] ℓ²(ℕ, ℝ)) := by
    rw [erratumEll2Assumptions_ubar, erratumEll2Assumptions_G, sub_zero]
    exact ⟨w, hGw⟩
  have hv_scale : erratumEll2G.posTypeScaleNorm 1 (v - erratumEll2Assumptions.ubar) = ‖w‖ := by
    rw [erratumEll2Assumptions_ubar, sub_zero, ← hGw,
      erratumEll2G.posTypeScaleNorm_one_apply injective_erratumEll2G]
  have hw_le_inv : ‖w‖ ≤ (4 * δ)⁻¹ := by
    rw [hw_norm]
    have hinv : ((2⁻¹ : ℝ) ^ k)⁻¹ ≤ (2 * δ)⁻¹ := inv_anti₀ (by positivity) hk.1
    have hinv_sq : (((2⁻¹ : ℝ) ^ k)⁻¹) ^ 2 ≤ ((2 * δ)⁻¹) ^ 2 := by
      gcongr
    calc δ * (((2⁻¹ : ℝ) ^ k)⁻¹) ^ 2
        ≤ δ * ((2 * δ)⁻¹) ^ 2 := mul_le_mul_of_nonneg_left hinv_sq hδ0.le
      _ = (4 * δ)⁻¹ := by field_simp [hδ0.ne']; ring
  have hopt := hu.real_le injective_erratumEll2G erratumEll2Assumptions.r_pos hδ0 trivial
    trivial hv_range
  rw [erratumEll2Assumptions_F, erratumEll2Assumptions_r, erratumEll2Assumptions_ubar] at hopt
  have hGv0 : ‖erratumEll2G v - erratumEll2NoisyData δ‖ ^ (1 / 2 : ℝ) = 0 := by
    rw [hGv, sub_self, norm_zero, Real.zero_rpow (by norm_num)]
  have hpen_v : δ * erratumEll2G.posTypeScaleNorm 1 (v - 0) ^ (1 / 2 : ℝ) ≤
      (δ / 4) ^ (1 / 2 : ℝ) := by
    rw [← erratumEll2Assumptions_ubar, hv_scale]
    have hpow : ‖w‖ ^ (1 / 2 : ℝ) ≤ ((4 * δ)⁻¹) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg w) hw_le_inv (by norm_num)
    have hδ_eq : δ = (δ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul hδ0.le, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    calc δ * ‖w‖ ^ (1 / 2 : ℝ)
        ≤ δ * ((4 * δ)⁻¹) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hpow hδ0.le
      _ = (δ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * ((4 * δ)⁻¹) ^ (1 / 2 : ℝ) := by rw [← hδ_eq]
      _ = (δ ^ (2 : ℝ) * (4 * δ)⁻¹) ^ (1 / 2 : ℝ) := by
          rw [← Real.mul_rpow (Real.rpow_nonneg hδ0.le _) (inv_nonneg.mpr (by positivity))]
      _ = (δ / 4) ^ (1 / 2 : ℝ) := by
          congr 1
          rw [Real.rpow_two]
          field_simp [hδ0.ne']
  have hpen_u_nn : 0 ≤ δ * erratumEll2G.posTypeScaleNorm 1 (u - 0) ^ (1 / 2 : ℝ) :=
    mul_nonneg hδ0.le (Real.rpow_nonneg (erratumEll2G.posTypeScaleNorm_nonneg 1 _) _)
  have hmis_rpow : ‖erratumEll2G u - erratumEll2NoisyData δ‖ ^ (1 / 2 : ℝ) ≤
      (δ / 4) ^ (1 / 2 : ℝ) := by
    linarith
  have hmis_le : ‖erratumEll2G u - erratumEll2NoisyData δ‖ ≤ δ / 4 := by
    have hsq := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hmis_rpow
      (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hsq
  have hcoord : |(erratumEll2G u - erratumEll2NoisyData δ) k| ≤ δ / 4 := by
    have ha := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (erratumEll2G u - erratumEll2NoisyData δ) k
    rw [Real.norm_eq_abs] at ha
    exact ha.trans hmis_le
  have hcoord_eq : (erratumEll2G u - erratumEll2NoisyData δ) k = (2⁻¹ : ℝ) ^ k * u k - δ := by
    rw [lp.coeFn_sub, Pi.sub_apply, erratumEll2G_apply, erratumEll2NoisyData_def, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, lp.coeFn_single, Pi.single_eq_same, mul_one]
  rw [hcoord_eq] at hcoord
  have hge_prod : 3 * δ / 4 ≤ (2⁻¹ : ℝ) ^ k * |u k| := by
    have htri : δ - |(2⁻¹ : ℝ) ^ k * u k - δ| ≤ |(2⁻¹ : ℝ) ^ k * u k| := by
      have h1 := abs_sub_abs_le_abs_sub δ ((2⁻¹ : ℝ) ^ k * u k)
      rw [abs_of_pos hδ0, abs_sub_comm] at h1
      linarith
    have h2 : δ - δ / 4 ≤ δ - |(2⁻¹ : ℝ) ^ k * u k - δ| := by linarith
    have h3 : (2⁻¹ : ℝ) ^ k * |u k| = |(2⁻¹ : ℝ) ^ k * u k| := by
      rw [abs_mul, abs_of_pos hck_pos]
    linarith [htri, h2]
  have hlt_prod : (2⁻¹ : ℝ) ^ k * |u k| ≤ (4 * δ) * |u k| :=
    mul_le_mul_of_nonneg_right hk.2.le (abs_nonneg _)
  have h316 : (3 / 16 : ℝ) ≤ |u k| := by
    have h4 : 3 * δ / 4 ≤ (4 * δ) * |u k| := hge_prod.trans hlt_prod
    have h5 : (3 * δ / 4) / (4 * δ) ≤ |u k| := (div_le_iff₀' (by positivity)).mpr h4
    have h6 : (3 * δ / 4) / (4 * δ) = 3 / 16 := by field_simp [hδ0.ne']; norm_num
    linarith
  have huk_le : |u k| ≤ ‖u - erratumEll2Assumptions.u_dag‖ := by
    rw [erratumEll2Assumptions_u_dag, sub_zero]
    have ha := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u k
    rwa [Real.norm_eq_abs] at ha
  linarith

/-- Non-convergence of Tikhonov minimizers in `erratumEll2Assumptions` at `α(δ) = δ` and
noisy data `fδ = erratumEll2NoisyData δ`: any family of minimizers fails to converge to
`u† = 0` as `δ → 0⁺`, refuting literal Theorem `\ref{th:apriori}`, item 3 when
`r = a / (a + 1)`. -/
theorem erratumEll2_not_tendsto_zero {u : ℝ → ℓ²(ℕ, ℝ)}
    (hu : ∀ δ > 0, IsTikhonovMinimizer erratumEll2Assumptions.G erratumEll2Assumptions.F
      erratumEll2Assumptions.DF erratumEll2Assumptions.r δ erratumEll2Assumptions.ubar
      (erratumEll2NoisyData δ) (u δ)) :
    ¬ Tendsto (fun δ : ℝ ↦ ‖u δ - erratumEll2Assumptions.u_dag‖) (𝓝[>] 0) (𝓝 0) := by
  intro htend
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      δ ∈ Ioc (0 : ℝ) (1 / 4) ∧ ‖u δ - erratumEll2Assumptions.u_dag‖ < 3 / 16 :=
    Filter.Eventually.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))
      (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 3 / 16)))
  obtain ⟨δ, hδ⟩ := hev.exists
  have hge := erratumEll2_norm_ge hδ.1.1 hδ.1.2 (hu δ hδ.1.1)
  linarith [hδ.2]

/-- Direct counterexample to the literal `O(φ(δ))` claim in Theorem `\ref{th:apriori}`, item 3
when `r = 1 / 2 = a / (a + 1)`: there exists an explicit `MainAssumptions` instance
(`erratumEll2Assumptions`), `u† ∈ D(log G)`, `α(δ) = δ`, noisy data `‖fδ - f†‖ ≤ δ`, and
Tikhonov minimizers `u(δ)` satisfying `¬ (fun δ ↦ ‖u(δ) - u†‖) =O[𝓝[>] 0] lowOrderPhi`. -/
theorem erratumEll2_not_isBigO_lowOrderPhi :
    ∃ u : ℝ → ℓ²(ℕ, ℝ),
      (∀ δ > 0, IsTikhonovMinimizer erratumEll2Assumptions.G erratumEll2Assumptions.F
        erratumEll2Assumptions.DF erratumEll2Assumptions.r δ erratumEll2Assumptions.ubar
        (erratumEll2NoisyData δ) (u δ)) ∧
      (∀ δ ≥ 0, ‖erratumEll2NoisyData δ - erratumEll2Assumptions.f_dag‖ ≤ δ) ∧
      erratumEll2Assumptions.u_dag ∈ erratumEll2Assumptions.G.posTypeLogDomain ∧
      ¬ (fun δ : ℝ ↦ ‖u δ - erratumEll2Assumptions.u_dag‖) =O[𝓝[>] 0] lowOrderPhi := by
  classical
  let u : ℝ → ℓ²(ℕ, ℝ) := fun δ ↦
    if hδ : 0 < δ then
      (erratumEll2Assumptions.exists_tikhonovMinimizer hδ (erratumEll2NoisyData δ)).choose
    else 0
  have hu : ∀ δ > 0, IsTikhonovMinimizer erratumEll2Assumptions.G erratumEll2Assumptions.F
      erratumEll2Assumptions.DF erratumEll2Assumptions.r δ erratumEll2Assumptions.ubar
      (erratumEll2NoisyData δ) (u δ) := fun δ hδ ↦ by
    dsimp only [u]
    rw [dite_eq_left hδ]
    exact (erratumEll2Assumptions.exists_tikhonovMinimizer hδ
      (erratumEll2NoisyData δ)).choose_spec.2.2
  refine ⟨u, hu, fun _ hδ ↦ erratumEll2_noisyData_norm_le hδ,
    erratumEll2_u_dag_mem_logDomain, fun hO ↦ ?_⟩
  have hzero : Tendsto (fun δ : ℝ ↦ ‖u δ - erratumEll2Assumptions.u_dag‖) (𝓝[>] 0) (𝓝 0) := by
    have h0 := hO.trans_tendsto tendsto_lowOrderPhi_zero
    simpa only [norm_norm] using h0
  exact erratumEll2_not_tendsto_zero hu hzero

end AprioriLowOrderErratum

end Papers.arxiv_2305_00232
