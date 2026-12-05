module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "Higher order interactions lead to "reluctant" synchrony breaking", arXiv:2311.17186,
   https://arxiv.org/abs/2311.17186, DOI: https://doi.org/10.1098/rspa.2023.0945. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fintype.Quotient
public import Papers.arxiv_2311_17186.AlternatingPolynomials

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Multivariate Taylor Jets and Half-Symmetric Auxiliary Jet Spaces

Develops multivariate Taylor polynomial extraction and ray uniqueness on finite-dimensional real
product spaces `(ι → ℝ) → ℝ`, together with the finite-dimensional half-symmetric $K$-jet carrier
`Hypernetwork.AuxJetSpace`, linear jet extraction and polynomial realization maps, and the
equivariant Taylor expansion of admissible auxiliary response functions $F(Y, \mathbf{X}; \lambda)$
from Section 4 of Sören von der Gracht, Eddie Nijholt, and Bob Rink,
*Higher order interactions lead to "reluctant" synchrony breaking* (`arXiv:2311.17186v2`).

## Main declarations

- **Multivariate Taylor jet extraction and ray uniqueness**:
  - `Hypernetwork.mvTaylorPoly`, `Hypernetwork.eval_mvTaylorPoly`: canonical degree-$\le K$
    multivariate Taylor polynomial of `f : (ι → ℝ) → ℝ` at the origin and its evaluation formula.
  - `Hypernetwork.totalDegree_mvTaylorPoly_le`, `Hypernetwork.constantCoeff_mvTaylorPoly`,
    `Hypernetwork.mvTaylorPoly_isBigO_at`, `Hypernetwork.mvTaylorPoly_isBigO`: degree bound,
    constant-term formula, and $O(\|v\|^{K + 1})$ remainder estimate at $0$.
  - `Hypernetwork.mvPoly_eq_of_eval_sub_isLittleO`, `Hypernetwork.eq_mvTaylorPoly_of_isLittleO`,
    `Hypernetwork.eq_mvTaylorPoly_of_isBigO`: ray uniqueness of multivariate Taylor polynomials.
  - `Hypernetwork.mvTaylorPoly_add`, `Hypernetwork.mvTaylorPoly_smul`,
    `Hypernetwork.mvTaylorPoly_neg`, `Hypernetwork.mvTaylorPoly_sub`,
    `Hypernetwork.mvTaylorPoly_eval_eq_self`, `Hypernetwork.mvTaylorPoly_rename_eq`: linearity,
    reproduction of polynomials of degree $\le K$, and permutation equivariance.
- **Half-symmetric auxiliary response functions and $K$-jet space**:
  - `Hypernetwork.IsAdmissibleAuxResponse`: smooth auxiliary response functions
    $F(Y, \mathbf{X}; \lambda)$ vanishing at $(0, 0, 0)$ and half-permutation-invariant in
    $\mathbf{X}$.
  - `Hypernetwork.AuxJetIdx`, `Hypernetwork.AuxJetSpace`: finite index of half-symmetric monomial
    orbits of degree $1 \le \deg \le K$ and finite-dimensional jet vector space.
  - `Hypernetwork.auxJetExtract`, `Hypernetwork.auxJetRealize`,
    `Hypernetwork.isAdmissibleAuxResponse_auxJetRealize`,
    `Hypernetwork.auxJetExtract_auxJetRealize`, `Hypernetwork.auxJetRealize_isBigO`: linear jet
    projection, right-inverse polynomial realization, and $O(\|(Y, \mathbf{X}, \lambda)\|^{K + 1})$
    remainder bound.
  - `Hypernetwork.auxJetLinearCoeff`, `Hypernetwork.auxJetLinearPoly`,
    `Hypernetwork.auxJetSlicePoly`, `Hypernetwork.auxJetSliceCoeffPoly`,
    `Hypernetwork.auxJetLinearCoeff_extract`, `Hypernetwork.auxResponse_taylor_expansion`:
    decomposition into $a Y + \sum_{\ell, m \le K} Q_{\ell, m}(\mathbf{X}) Y^\ell \lambda^m +
    O(\|(Y, \mathbf{X}, \lambda)\|^{K + 1})$ with $a = \partial_Y F(0, 0, 0)$, half-symmetric
    $Q_{\ell, m}$, $Q_{0, 0}(0) = 0$, $Q_{1, 0}(0) = 0$, and polynomial dependence of all
    coefficients on the jet vector.

## Source correspondence

- Equation `\label{eq:iterativesolve0}` and surrounding jet invariance analysis (Section 4,
  lines 639–650): `Hypernetwork.IsAdmissibleAuxResponse`, `Hypernetwork.AuxJetIdx`,
  `Hypernetwork.AuxJetSpace`, `Hypernetwork.auxJetExtract`, `Hypernetwork.auxJetRealize`,
  `Hypernetwork.auxJetLinearCoeff`, `Hypernetwork.auxJetSlicePoly`,
  `Hypernetwork.auxResponse_taylor_expansion`.

## Formalization Notes

None.
-/

public section

open Filter Finset Asymptotics
open scoped ContDiff Topology BigOperators

namespace Papers.arxiv_2311_17186.Hypernetwork

/-! ### 1. Multivariate Taylor Polynomial Extraction and Ray Uniqueness -/

section MvTaylor

private noncomputable def multilinearPoly {ι : Type*} [Fintype ι] {m : ℕ}
    (M : (ι → ℝ) [×m]→L[ℝ] ℝ) : MvPolynomial ι ℝ := by
  classical
  exact ∑ α : Fin m → ι,
    MvPolynomial.C (M fun r ↦ Pi.single (α r) (1 : ℝ)) * ∏ r : Fin m, MvPolynomial.X (α r)

private theorem eval_multilinearPoly {ι : Type*} [Fintype ι] {m : ℕ}
    (M : (ι → ℝ) [×m]→L[ℝ] ℝ) (v : ι → ℝ) :
    MvPolynomial.eval v (multilinearPoly M) = M (fun _ ↦ v) := by
  classical
  have hv : v = ∑ j : ι, v j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have h1 : M (fun _ ↦ v) = M (fun _ ↦ ∑ j : ι, v j • Pi.single j (1 : ℝ)) := by rw [← hv]
  rw [h1, ContinuousMultilinearMap.map_sum, multilinearPoly, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp [smul_eq_mul, mul_comm]

private theorem totalDegree_multilinearPoly_le {ι : Type*} [Fintype ι] {m : ℕ}
    (M : (ι → ℝ) [×m]→L[ℝ] ℝ) : (multilinearPoly M).totalDegree ≤ m := by
  classical
  rw [multilinearPoly]
  refine MvPolynomial.totalDegree_finsetSum_le fun α _ ↦ ?_
  rw [MvPolynomial.C_mul']
  refine (MvPolynomial.totalDegree_smul_le _ _).trans
    ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
  exact (Finset.sum_le_sum fun r (_ : r ∈ (Finset.univ : Finset (Fin m))) ↦
    (by simp : (MvPolynomial.X (α r) : MvPolynomial ι ℝ).totalDegree ≤ 1)).trans (by simp)

private theorem constantCoeff_multilinearPoly_succ {ι : Type*} [Fintype ι] {m : ℕ}
    (M : (ι → ℝ) [×(m + 1)]→L[ℝ] ℝ) :
    MvPolynomial.constantCoeff (multilinearPoly M) = 0 := by
  rw [← MvPolynomial.eval_zero, eval_multilinearPoly]
  have h0 : (fun _ : Fin (m + 1) ↦ (0 : ι → ℝ)) = Function.update (fun _ ↦ 0) 0 0 := by ext; simp
  rw [h0, M.map_coord_zero 0 rfl]

/-- Multivariate Taylor polynomial of degree at most `K` of `f : (ι → ℝ) → ℝ` at the origin `0`. -/
noncomputable def mvTaylorPoly {ι : Type*} [Fintype ι] (K : ℕ) (f : (ι → ℝ) → ℝ) :
    MvPolynomial ι ℝ :=
  ∑ m ∈ Finset.range (K + 1),
    MvPolynomial.C ((m.factorial : ℝ)⁻¹) * multilinearPoly (iteratedFDeriv ℝ m f 0)

private theorem mvTaylorPoly_def {ι : Type*} [Fintype ι] (K : ℕ) (f : (ι → ℝ) → ℝ) :
    mvTaylorPoly K f =
      ∑ m ∈ Finset.range (K + 1),
        MvPolynomial.C ((m.factorial : ℝ)⁻¹) * multilinearPoly (iteratedFDeriv ℝ m f 0) := by
  rfl

/-- Evaluation of `mvTaylorPoly K f` at `v : ι → ℝ` in terms of `iteratedFDeriv ℝ m f 0`. -/
theorem eval_mvTaylorPoly {ι : Type*} [Fintype ι] (K : ℕ) (f : (ι → ℝ) → ℝ) (v : ι → ℝ) :
    MvPolynomial.eval v (mvTaylorPoly K f) =
      ∑ m ∈ Finset.range (K + 1),
        (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m f 0 (fun _ ↦ v) := by
  rw [mvTaylorPoly_def, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, eval_multilinearPoly]

/-- The total degree of `mvTaylorPoly K f` is at most `K`. -/
theorem totalDegree_mvTaylorPoly_le {ι : Type*} [Fintype ι] (K : ℕ) (f : (ι → ℝ) → ℝ) :
    (mvTaylorPoly K f).totalDegree ≤ K := by
  rw [mvTaylorPoly_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  rw [MvPolynomial.C_mul']
  exact (MvPolynomial.totalDegree_smul_le _ _).trans
    ((totalDegree_multilinearPoly_le (iteratedFDeriv ℝ m f 0)).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))

/-- The constant term of `mvTaylorPoly K f` equals `f 0`. -/
@[simp]
theorem constantCoeff_mvTaylorPoly {ι : Type*} [Fintype ι] (K : ℕ) (f : (ι → ℝ) → ℝ) :
    MvPolynomial.constantCoeff (mvTaylorPoly K f) = f 0 := by
  rw [← MvPolynomial.eval_zero, eval_mvTaylorPoly]
  have hrange : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  have h0 : (Nat.factorial 0 : ℝ)⁻¹ * iteratedFDeriv ℝ 0 f 0 (fun _ ↦ 0) = f 0 := by simp
  have htail : ∑ m ∈ Finset.Icc 1 K,
      (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m f 0 (fun _ ↦ 0) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Icc.mp hm).1
    rw [add_comm 1 n, ← eval_multilinearPoly, MvPolynomial.eval_zero,
      constantCoeff_multilinearPoly_succ, mul_zero]
  rw [h0, htail, add_zero]

/-- Taylor remainder bound at `0`: if `f : (ι → ℝ) → ℝ` is `ContDiffAt ℝ ∞` at `0`, then
`f v - MvPolynomial.eval v (mvTaylorPoly K f) = O(‖v‖ ^ (K + 1))` as `v → 0`. -/
theorem mvTaylorPoly_isBigO_at {ι : Type*} [Fintype ι] (K : ℕ) {f : (ι → ℝ) → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) :
    (fun v ↦ f v - MvPolynomial.eval v (mvTaylorPoly K f)) =O[𝓝 0]
      (fun v ↦ ‖v‖ ^ (K + 1)) := by
  have hfK : ContDiffAt ℝ ((K + 1 : ℕ) : ℕ∞ω) f 0 :=
    hf.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨U, hU_nhds, hcd_U⟩ := hfK.contDiffOn le_rfl (by simp)
  obtain ⟨R, hR_pos, hball_U⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR_pos
  let B_open : Set (ι → ℝ) := Metric.ball 0 R
  let B_closed : Set (ι → ℝ) := Metric.closedBall 0 r
  have hsub_closed : B_closed ⊆ B_open := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]; dsimp [r] at hz; linarith
  have hcd_open : ContDiffOn ℝ (K + 1 : ℕ) f B_open := hcd_U.mono hball_U
  have hud_open : UniqueDiffOn ℝ B_open := Metric.isOpen_ball.uniqueDiffOn
  have hcont_ifd : ContinuousOn (fun z ↦ ‖iteratedFDeriv ℝ (K + 1) f z‖) B_closed := by
    have hcont_within : ContinuousOn (iteratedFDerivWithin ℝ (K + 1) f B_open) B_open :=
      hcd_open.continuousOn_iteratedFDerivWithin le_rfl hud_open
    refine Continuous.comp_continuousOn continuous_norm
      ((hcont_within.mono hsub_closed).congr fun z hz ↦ ?_)
    exact (iteratedFDerivWithin_eq_iteratedFDeriv hud_open
      (hcd_open.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub_closed hz)))
      (hsub_closed hz)).symm
  obtain ⟨z_max, _, hz_max⟩ := (isCompact_closedBall (0 : ι → ℝ) r).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hr_pos.le⟩ hcont_ifd
  let M : ℝ := max 0 ‖iteratedFDeriv ℝ (K + 1) f z_max‖
  have hM_bound : ∀ z ∈ B_closed, ‖iteratedFDeriv ℝ (K + 1) f z‖ ≤ M := fun z hz ↦
    (hz_max hz).trans (le_max_right _ _)
  refine isBigO_iff.mpr ⟨M / ((K + 1).factorial : ℝ), ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ι → ℝ) hr_pos] with v hv
  let g : ℝ →L[ℝ] (ι → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  have hg_apply : ∀ t : ℝ, g t = t • v := fun _ ↦ rfl
  have hmem_closed : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ∈ B_closed := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, hg_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    have hv_norm : ‖v‖ ≤ r := by simpa [B_closed, dist_zero_right] using hv
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans hv_norm
  let V : Set ℝ := g ⁻¹' B_open
  have hV_open : IsOpen V := Metric.isOpen_ball.preimage g.continuous
  have hcd_comp : ContDiffOn ℝ (K + 1 : ℕ) (f ∘ g) V := hcd_open.comp_continuousLinearMap g
  have hray_deriv : ∀ {m : ℕ} (hm : m ≤ K + 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1),
      iteratedDeriv m (f ∘ g) t = iteratedFDeriv ℝ m f (t • v) (fun _ ↦ v) := by
    intro m hm t ht
    have ht_open : g t ∈ B_open := hsub_closed (hmem_closed t ht)
    have hcomp_eq := g.iteratedFDerivWithin_comp_right hcd_open hud_open hV_open.uniqueDiffOn
      ht_open (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hm))
    have hleft : iteratedFDerivWithin ℝ m (f ∘ g) V t = iteratedFDeriv ℝ m (f ∘ g) t :=
      iteratedFDerivWithin_eq_iteratedFDeriv hV_open.uniqueDiffOn
        ((hcd_comp.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hm))).contDiffAt
          (hV_open.mem_nhds ht_open)) ht_open
    have hright : iteratedFDerivWithin ℝ m f B_open (g t) = iteratedFDeriv ℝ m f (g t) :=
      iteratedFDerivWithin_eq_iteratedFDeriv hud_open
        ((hcd_open.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hm))).contDiffAt
          (Metric.isOpen_ball.mem_nhds ht_open)) ht_open
    rw [hleft, hright] at hcomp_eq
    rw [iteratedDeriv_eq_iteratedFDeriv, hcomp_eq]; simp [hg_apply]
  have htaylor_eq : taylorWithinEval (f ∘ g) K Set.univ 0 1 =
      MvPolynomial.eval v (mvTaylorPoly K f) := by
    rw [taylor_within_apply, eval_mvTaylorPoly]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [iteratedDerivWithin_univ, hray_deriv (Finset.mem_range.mp hm).le ⟨le_rfl, zero_le_one⟩,
      zero_smul]
    simp [smul_eq_mul]
  have hcd_ray : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ContDiffAt ℝ (K + 1 : ℕ) (f ∘ g) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hcd_comp.contDiffAt (hV_open.mem_nhds (hsub_closed (hmem_closed t ht)))
  have hbound_ray : ∀ t ∈ Set.uIoo (0 : ℝ) 1,
      |iteratedDeriv (K + 1) (f ∘ g) t| ≤ M * ‖v‖ ^ (K + 1) := fun t ht ↦ by
    rw [Set.uIoo_of_lt zero_lt_one] at ht
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    rw [hray_deriv le_rfl ht_Icc, ← Real.norm_eq_abs]
    calc
      ‖iteratedFDeriv ℝ (K + 1) f (t • v) (fun _ ↦ v)‖
          ≤ ‖iteratedFDeriv ℝ (K + 1) f (t • v)‖ * ∏ _ : Fin (K + 1), ‖v‖ :=
            (iteratedFDeriv ℝ (K + 1) f (t • v)).le_opNorm _
      _ ≤ M * ‖v‖ ^ (K + 1) := by
            rw [Finset.prod_const, Finset.card_fin]
            exact mul_le_mul_of_nonneg_right (hM_bound (g t) (hmem_closed t ht_Icc))
              (pow_nonneg (norm_nonneg v) _)
  have hrem := TauCeti.abs_sub_taylorWithinEval_le hcd_ray hbound_ray
  have hg1 : (f ∘ g) 1 = f v := by simp [hg_apply]
  rw [hg1, htaylor_eq, sub_zero, abs_one, one_pow, mul_one] at hrem
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg v) _)]
  exact hrem.trans_eq (by ring)

/-- Global smoothness specialization: for `ContDiff ℝ ∞ f`, `mvTaylorPoly K f` approximates `f` to
order `O(‖v‖ ^ (K + 1))` at `0`. -/
theorem mvTaylorPoly_isBigO {ι : Type*} [Fintype ι] (K : ℕ) {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    (fun v ↦ f v - MvPolynomial.eval v (mvTaylorPoly K f)) =O[𝓝 0]
      (fun v ↦ ‖v‖ ^ (K + 1)) :=
  mvTaylorPoly_isBigO_at K hf.contDiffAt

private theorem poly_eq_zero_of_eval_isLittleO_nhdsNE :
    ∀ (K : ℕ) {p : Polynomial ℝ}, p.natDegree ≤ K →
      ((fun t : ℝ ↦ Polynomial.eval t p) =o[𝓝[≠] (0 : ℝ)] (fun t : ℝ ↦ t ^ K)) → p = 0
  | 0, p, hp, ho => by
    rw [Polynomial.eq_C_of_natDegree_le_zero hp] at ho ⊢
    have hlim : Tendsto (fun _ : ℝ ↦ p.coeff 0) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using ho.tendsto_div_nhds_zero
    rw [tendsto_nhds_unique tendsto_const_nhds hlim, map_zero]
  | K + 1, p, hp, ho => by
    have hpow0 : Tendsto (fun t : ℝ ↦ t ^ (K + 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using ((continuous_pow (K + 1)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have h0 : p.eval 0 = 0 :=
      tendsto_nhds_unique ((p.continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
        (ho.trans_tendsto hpow0)
    obtain ⟨q, hq_eq⟩ : Polynomial.X ∣ p := by simpa using Polynomial.dvd_iff_isRoot.mpr h0
    by_cases hq0 : q = 0
    · simp [hq_eq, hq0]
    · have hdeg_q : q.natDegree ≤ K := by
        have hmul_deg := Polynomial.natDegree_mul Polynomial.X_ne_zero hq0
        rw [← hq_eq, Polynomial.natDegree_X] at hmul_deg; omega
      have ho_q : (fun t : ℝ ↦ q.eval t) =o[𝓝[≠] (0 : ℝ)] (fun t : ℝ ↦ t ^ K) := by
        rw [isLittleO_iff]
        intro c hc
        filter_upwards [(isLittleO_iff.mp ho) hc, self_mem_nhdsWithin] with t ht ht0
        simp only [hq_eq, Polynomial.eval_mul, Polynomial.eval_X, pow_succ', norm_mul] at ht
        exact le_of_mul_le_mul_left (by simpa [mul_left_comm] using ht) (norm_pos_iff.mpr ht0)
      rw [hq_eq, poly_eq_zero_of_eval_isLittleO_nhdsNE K hdeg_q ho_q, mul_zero]

/-- Ray uniqueness for multivariate polynomials: if `P₁, P₂ : MvPolynomial ι ℝ` have total degree
at most `K` and their evaluations agree to order `o(‖v‖ ^ K)` at `0`, then `P₁ = P₂`. -/
theorem mvPoly_eq_of_eval_sub_isLittleO {ι : Type*} [Fintype ι] {K : ℕ}
    {P₁ P₂ : MvPolynomial ι ℝ} (hdeg₁ : P₁.totalDegree ≤ K) (hdeg₂ : P₂.totalDegree ≤ K)
    (ho : (fun v ↦ MvPolynomial.eval v P₁ - MvPolynomial.eval v P₂) =o[𝓝 0]
      (fun v ↦ ‖v‖ ^ K)) :
    P₁ = P₂ := by
  classical
  let P : MvPolynomial ι ℝ := P₁ - P₂
  have hdeg : P.totalDegree ≤ K := by
    dsimp [P]; rw [sub_eq_add_neg, show -P₂ = (-1 : ℝ) • P₂ by simp]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le hdeg₁ ((MvPolynomial.totalDegree_smul_le _ _).trans hdeg₂))
  suffices hP0 : P = 0 from sub_eq_zero.mp hP0
  apply MvPolynomial.funext; intro v; rw [map_zero]
  let p : Polynomial ℝ :=
    MvPolynomial.eval₂ Polynomial.C (fun i ↦ Polynomial.C (v i) * Polynomial.X) P
  have hp_eval : ∀ t : ℝ, p.eval t = MvPolynomial.eval (t • v) P := fun t ↦ by
    rw [MvPolynomial.polynomial_eval_eval₂]
    have hcomp : (Polynomial.evalRingHom t).comp (Polynomial.C : ℝ →+* Polynomial ℝ) =
        RingHom.id ℝ := by ext r; simp
    rw [hcomp]
    simp only [MvPolynomial.eval_eq, MvPolynomial.eval₂_id, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul, mul_comm t]
  have hp_deg : p.natDegree ≤ K := by
    dsimp [p]; rw [MvPolynomial.eval₂_eq']
    refine (Polynomial.natDegree_sum_le _ _).trans
      ((Finset.fold_max_le K).mpr ⟨Nat.zero_le K, fun d _ ↦ ?_⟩)
    dsimp only [Function.comp_apply]
    by_cases hc0 : P.coeff d = 0
    · simp [hc0]
    · have hd_mem : d ∈ P.support := MvPolynomial.mem_support_iff.mpr hc0
      have hterm : ∀ i ∈ (Finset.univ : Finset ι),
          ((Polynomial.C (v i) * Polynomial.X) ^ d i).natDegree ≤ d i := fun i _ ↦ by
        have h1 : (Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
        exact Polynomial.natDegree_pow_le.trans
          ((Nat.mul_le_mul_left (d i) h1).trans_eq (mul_one _))
      have hsum_d : ∑ i : ι, d i = d.sum (fun _ c ↦ c) :=
        (Finsupp.sum_fintype d (fun _ c ↦ c) (fun _ ↦ rfl)).symm
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_prod_le _ _).trans
          ((Finset.sum_le_sum hterm).trans
            (hsum_d.le.trans ((MvPolynomial.le_totalDegree hd_mem).trans hdeg))))
  have hray_cont : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
  have hray_tendsto : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 0) := by
    simpa using hray_cont.tendsto 0
  have ho_ray : (fun t : ℝ ↦ p.eval t) =o[𝓝 0] (fun t : ℝ ↦ t ^ K) := by
    have ho_comp := (ho.congr_left fun u ↦ (map_sub (MvPolynomial.eval u) P₁ P₂).symm).comp_tendsto
      hray_tendsto
    have hO_norm : (fun t : ℝ ↦ ‖t • v‖ ^ K) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ K) := by
      have heq : (fun t : ℝ ↦ ‖t • v‖ ^ K) = fun t : ℝ ↦ ‖v‖ ^ K * |t| ^ K := by
        ext t; rw [norm_smul, Real.norm_eq_abs, mul_pow, mul_comm]
      rw [heq]
      exact ((isBigO_refl (fun t : ℝ ↦ t ^ K) (𝓝 0)).norm_left.congr_left
        (fun _ ↦ by simp)).const_mul_left (‖v‖ ^ K)
    exact (ho_comp.trans_isBigO hO_norm).congr_left fun t ↦ (hp_eval t).symm
  simpa [poly_eq_zero_of_eval_isLittleO_nhdsNE K hp_deg (ho_ray.mono nhdsWithin_le_nhds)] using
    (hp_eval 1).symm

private theorem norm_pow_succ_isLittleO {ι : Type*} [Fintype ι] (K : ℕ) :
    (fun v : ι → ℝ ↦ ‖v‖ ^ (K + 1)) =o[𝓝 0] (fun v : ι → ℝ ↦ ‖v‖ ^ K) := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ι → ℝ) hc] with v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg v) _),
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg v) _), pow_succ']
  exact mul_le_mul_of_nonneg_right hv.le (pow_nonneg (norm_nonneg v) K)

/-- Uniqueness of `mvTaylorPoly K f` from an `o(‖v‖ ^ K)` approximation at `0`. -/
theorem eq_mvTaylorPoly_of_isLittleO {ι : Type*} [Fintype ι] {K : ℕ} {f : (ι → ℝ) → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) {P : MvPolynomial ι ℝ} (hdeg : P.totalDegree ≤ K)
    (ho : (fun v ↦ f v - MvPolynomial.eval v P) =o[𝓝 0] (fun v ↦ ‖v‖ ^ K)) :
    P = mvTaylorPoly K f := by
  have ho_taylor := (mvTaylorPoly_isBigO_at K hf).trans_isLittleO (norm_pow_succ_isLittleO K)
  refine mvPoly_eq_of_eval_sub_isLittleO hdeg (totalDegree_mvTaylorPoly_le K f) ?_
  exact (ho_taylor.sub ho).congr_left fun _ ↦ by ring

/-- Uniqueness of `mvTaylorPoly K f` from an `O(‖v‖ ^ (K + 1))` approximation at `0`. -/
theorem eq_mvTaylorPoly_of_isBigO {ι : Type*} [Fintype ι] {K : ℕ} {f : (ι → ℝ) → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) {P : MvPolynomial ι ℝ} (hdeg : P.totalDegree ≤ K)
    (hO : (fun v ↦ f v - MvPolynomial.eval v P) =O[𝓝 0] (fun v ↦ ‖v‖ ^ (K + 1))) :
    P = mvTaylorPoly K f :=
  eq_mvTaylorPoly_of_isLittleO hf hdeg (hO.trans_isLittleO (norm_pow_succ_isLittleO K))

/-- Additivity of `mvTaylorPoly K` on functions smooth at `0`. -/
theorem mvTaylorPoly_add {ι : Type*} [Fintype ι] (K : ℕ) {f g : (ι → ℝ) → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    mvTaylorPoly K (f + g) = mvTaylorPoly K f + mvTaylorPoly K g := by
  symm
  refine eq_mvTaylorPoly_of_isBigO (hf.add hg)
    ((MvPolynomial.totalDegree_add _ _).trans
      (max_le (totalDegree_mvTaylorPoly_le K f) (totalDegree_mvTaylorPoly_le K g))) ?_
  exact ((mvTaylorPoly_isBigO_at K hf).add (mvTaylorPoly_isBigO_at K hg)).congr_left fun v ↦ by
    change (f v - MvPolynomial.eval v (mvTaylorPoly K f)) +
        (g v - MvPolynomial.eval v (mvTaylorPoly K g)) =
      (f v + g v) - MvPolynomial.eval v (mvTaylorPoly K f + mvTaylorPoly K g)
    rw [map_add]; ring

/-- Scalar linearity of `mvTaylorPoly K` on functions smooth at `0`. -/
theorem mvTaylorPoly_smul {ι : Type*} [Fintype ι] (K : ℕ) (c : ℝ) {f : (ι → ℝ) → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) :
    mvTaylorPoly K (c • f) = c • mvTaylorPoly K f := by
  symm
  refine eq_mvTaylorPoly_of_isBigO (contDiffAt_const.smul hf)
    ((MvPolynomial.totalDegree_smul_le _ _).trans (totalDegree_mvTaylorPoly_le K f)) ?_
  exact ((mvTaylorPoly_isBigO_at K hf).const_mul_left c).congr_left fun v ↦ by
    change c * (f v - MvPolynomial.eval v (mvTaylorPoly K f)) =
      c * f v - MvPolynomial.eval v (c • mvTaylorPoly K f)
    simp [Algebra.smul_def]; ring

/-- Negation equivariance of `mvTaylorPoly K` on functions smooth at `0`. -/
theorem mvTaylorPoly_neg {ι : Type*} [Fintype ι] (K : ℕ) {f : (ι → ℝ) → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) :
    mvTaylorPoly K (-f) = -mvTaylorPoly K f := by
  simpa using mvTaylorPoly_smul K (-1 : ℝ) hf

/-- Subtraction linearity of `mvTaylorPoly K` on functions smooth at `0`. -/
theorem mvTaylorPoly_sub {ι : Type*} [Fintype ι] (K : ℕ) {f g : (ι → ℝ) → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    mvTaylorPoly K (f - g) = mvTaylorPoly K f - mvTaylorPoly K g := by
  have hneg : ContDiffAt ℝ ∞ (-g) 0 := hg.neg
  rw [sub_eq_add_neg, mvTaylorPoly_add K hf hneg, mvTaylorPoly_neg K hg, ← sub_eq_add_neg]

private theorem contDiff_mvPoly_eval {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℝ) :
    ContDiff ℝ ∞ (fun v : ι → ℝ ↦ MvPolynomial.eval v P) := by
  classical
  rw [funext fun v ↦ MvPolynomial.eval_eq v P]
  exact ContDiff.sum fun d _ ↦ contDiff_const.mul
    (contDiff_prod fun i _ ↦ (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).pow (d i))

/-- `mvTaylorPoly K` reproduces every multivariate polynomial of total degree at most `K`. -/
@[simp]
theorem mvTaylorPoly_eval_eq_self {ι : Type*} [Fintype ι] (K : ℕ) {P : MvPolynomial ι ℝ}
    (hdeg : P.totalDegree ≤ K) :
    mvTaylorPoly K (fun v ↦ MvPolynomial.eval v P) = P := by
  symm
  refine eq_mvTaylorPoly_of_isBigO (contDiff_mvPoly_eval P).contDiffAt hdeg ?_
  simpa only [sub_self] using isBigO_zero (fun v : ι → ℝ ↦ ‖v‖ ^ (K + 1)) (𝓝 0)

/-- Permutation equivariance of `mvTaylorPoly K`: if `f (v ∘ σ) = f v` for all `v`, then
`MvPolynomial.rename σ (mvTaylorPoly K f) = mvTaylorPoly K f`. -/
theorem mvTaylorPoly_rename_eq {ι : Type*} [Fintype ι] (K : ℕ) {f : (ι → ℝ) → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (σ : Equiv.Perm ι) (hinv : ∀ v : ι → ℝ, f (v ∘ σ) = f v) :
    MvPolynomial.rename σ (mvTaylorPoly K f) = mvTaylorPoly K f := by
  refine eq_mvTaylorPoly_of_isBigO hf
    ((MvPolynomial.totalDegree_rename_le σ _).trans (totalDegree_mvTaylorPoly_le K f)) ?_
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    { toFun := fun v ↦ v ∘ σ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_pi fun i ↦ continuous_apply (σ i) }
  have hnorm_eq : ∀ v : ι → ℝ, ‖L v‖ = ‖v‖ := fun v ↦ le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i ↦ norm_le_pi_norm v (σ i))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (L v))).mpr fun i ↦ by
      simpa [L] using norm_le_pi_norm (L v) (σ.symm i))
  have hcomp := (mvTaylorPoly_isBigO_at K hf).comp_tendsto
    (by simpa using L.continuous.tendsto (0 : ι → ℝ))
  refine (hcomp.congr_right fun v ↦ by dsimp; rw [hnorm_eq]).congr_left fun v ↦ ?_
  dsimp [L]; rw [MvPolynomial.eval_rename, hinv v]

end MvTaylor

/-! ### 2. Half-Symmetric Auxiliary Response Functions and Finite-Dimensional $K$-Jet Space -/

section AuxJetSpace

/-- Admissible smooth auxiliary response functions $F(Y, \mathbf{X}; \lambda)$ vanishing at
`(0, 0, 0)` and half-permutation-invariant in the slice variable `X` for each `(Y, lam)`. -/
def IsAdmissibleAuxResponse (k : ℕ)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ F (0, 0, 0) = 0 ∧
    ∀ (y : ℝ) (lam : ℝ), IsHalfPermInvariant (fun X ↦ F (y, X, lam))

theorem isAdmissibleAuxResponse_def (k : ℕ)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ) :
    IsAdmissibleAuxResponse k F =
      (ContDiff ℝ ∞ F ∧ F (0, 0, 0) = 0 ∧
        ∀ (y : ℝ) (lam : ℝ), IsHalfPermInvariant (fun X ↦ F (y, X, lam))) := by
  rfl

@[simp, grind =]
theorem isAdmissibleAuxResponse_iff {k : ℕ}
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ} :
    IsAdmissibleAuxResponse k F ↔
      ContDiff ℝ ∞ F ∧ F (0, 0, 0) = 0 ∧
        ∀ (y : ℝ) (lam : ℝ), IsHalfPermInvariant (fun X ↦ F (y, X, lam)) := by
  rfl

/-- Addition of admissible auxiliary response functions preserves `IsAdmissibleAuxResponse`. -/
theorem IsAdmissibleAuxResponse.add {k : ℕ}
    {F₁ F₂ : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (h₁ : IsAdmissibleAuxResponse k F₁) (h₂ : IsAdmissibleAuxResponse k F₂) :
    IsAdmissibleAuxResponse k (F₁ + F₂) := by
  rw [isAdmissibleAuxResponse_iff] at h₁ h₂ ⊢
  refine ⟨h₁.1.add h₂.1, by simp [h₁.2.1, h₂.2.1], fun y lam ↦
    isHalfPermInvariant_iff.mpr fun π X ↦ ?_⟩
  change F₁ (y, X ∘ π, lam) + F₂ (y, X ∘ π, lam) = F₁ (y, X, lam) + F₂ (y, X, lam)
  rw [isHalfPermInvariant_iff.mp (h₁.2.2 y lam) π X,
    isHalfPermInvariant_iff.mp (h₂.2.2 y lam) π X]

/-- Scalar multiplication preserves `IsAdmissibleAuxResponse`. -/
theorem IsAdmissibleAuxResponse.smul {k : ℕ} (c : ℝ)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (h : IsAdmissibleAuxResponse k F) :
    IsAdmissibleAuxResponse k (c • F) := by
  rw [isAdmissibleAuxResponse_iff] at h ⊢
  refine ⟨contDiff_const.smul h.1, by simp [h.2.1], fun y lam ↦
    isHalfPermInvariant_iff.mpr fun π X ↦ ?_⟩
  change c * F (y, X ∘ π, lam) = c * F (y, X, lam)
  rw [isHalfPermInvariant_iff.mp (h.2.2 y lam) π X]

/-- Negation preserves `IsAdmissibleAuxResponse`. -/
theorem IsAdmissibleAuxResponse.neg {k : ℕ}
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (h : IsAdmissibleAuxResponse k F) :
    IsAdmissibleAuxResponse k (-F) := by
  simpa using h.smul (-1 : ℝ)

/-- Subtraction preserves `IsAdmissibleAuxResponse`. -/
theorem IsAdmissibleAuxResponse.sub {k : ℕ}
    {F₁ F₂ : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (h₁ : IsAdmissibleAuxResponse k F₁) (h₂ : IsAdmissibleAuxResponse k F₂) :
    IsAdmissibleAuxResponse k (F₁ - F₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

private abbrev AuxVar (k : ℕ) : Type := Bool ⊕ (EvenPerm (k + 1) × Fin k)

private def auxDomainToVec {k : ℕ}
    (p : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ) : AuxVar k → ℝ
  | Sum.inl false => p.1
  | Sum.inl true => p.2.2
  | Sum.inr u => p.2.1 u.1 u.2

private def vecToAuxDomain {k : ℕ}
    (v : AuxVar k → ℝ) : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ :=
  (v (Sum.inl false), (fun σ r ↦ v (Sum.inr (σ, r)), v (Sum.inl true)))

private theorem vecToAuxDomain_auxDomainToVec {k : ℕ}
    (p : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ) :
    vecToAuxDomain (auxDomainToVec p) = p := by
  rcases p with ⟨_, _, _⟩; rfl

private theorem auxDomainToVec_vecToAuxDomain {k : ℕ} (v : AuxVar k → ℝ) :
    auxDomainToVec (vecToAuxDomain v) = v := by
  ext (b | ⟨_, _⟩); · cases b <;> rfl
  · rfl

private theorem contDiff_vecToAuxDomain (k : ℕ) :
    ContDiff ℝ ∞ (vecToAuxDomain (k := k)) :=
  (contDiff_apply ℝ (fun _ : AuxVar k ↦ ℝ) (Sum.inl false)).prodMk
    ((contDiff_pi.mpr fun σ ↦ contDiff_pi.mpr fun r ↦
      contDiff_apply ℝ (fun _ : AuxVar k ↦ ℝ) (Sum.inr (σ, r))).prodMk
      (contDiff_apply ℝ (fun _ : AuxVar k ↦ ℝ) (Sum.inl true)))

private theorem contDiff_auxDomainToVec (k : ℕ) :
    ContDiff ℝ ∞ (auxDomainToVec (k := k)) := by
  rw [contDiff_pi]; rintro (b | ⟨σ, r⟩)
  · cases b
    · exact contDiff_fst
    · exact contDiff_snd.comp contDiff_snd
  · exact (contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) r).comp
      ((contDiff_apply ℝ (fun _ : EvenPerm (k + 1) ↦ Fin k → ℝ) σ).comp
        (contDiff_fst.comp contDiff_snd))

private theorem norm_auxDomainToVec_le {k : ℕ}
    (p : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ) :
    ‖auxDomainToVec p‖ ≤ ‖p‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr ?_
  rintro (b | ⟨σ, r⟩)
  · cases b
    · exact le_max_left ‖p.1‖ ‖p.2‖
    · exact (le_max_right ‖p.2.1‖ ‖p.2.2‖).trans (le_max_right ‖p.1‖ ‖p.2‖)
  · exact ((norm_le_pi_norm (p.2.1 σ) r).trans (norm_le_pi_norm p.2.1 σ)).trans
      ((le_max_left ‖p.2.1‖ ‖p.2.2‖).trans (le_max_right ‖p.1‖ ‖p.2‖))

private def auxVarPerm {k : ℕ} (π : Equiv.Perm (EvenPerm (k + 1))) : Equiv.Perm (AuxVar k) :=
  Equiv.sumCongr (Equiv.refl Bool) (Equiv.prodCongr π (Equiv.refl (Fin k)))

private abbrev AuxExp (k K : ℕ) : Type := AuxVar k → Fin (K + 1)

private def auxExpDeg {k K : ℕ} (e : AuxExp k K) : ℕ :=
  ∑ u : AuxVar k, (e u).1

private abbrev AuxMonomial (k K : ℕ) : Type :=
  {e : AuxExp k K // 1 ≤ auxExpDeg e ∧ auxExpDeg e ≤ K}

private noncomputable instance instFintypeAuxMonomial (k K : ℕ) : Fintype (AuxMonomial k K) :=
  Fintype.ofFinite (AuxMonomial k K)

private noncomputable def auxMonomialToFinsupp {k K : ℕ} (d : AuxMonomial k K) : AuxVar k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun u ↦ (d.1 u).1)

@[simp]
private theorem auxMonomialToFinsupp_apply {k K : ℕ} (d : AuxMonomial k K) (u : AuxVar k) :
    auxMonomialToFinsupp d u = (d.1 u).1 := by simp [auxMonomialToFinsupp]

private theorem auxMonomialToFinsupp_injective {k K : ℕ} :
    Function.Injective (auxMonomialToFinsupp (k := k) (K := K)) := fun _ _ h ↦ by
  ext1; ext u; simpa using congr_arg (fun f : AuxVar k →₀ ℕ ↦ f u) h

private theorem sum_auxMonomialToFinsupp {k K : ℕ} (d : AuxMonomial k K) :
    (auxMonomialToFinsupp d).sum (fun _ c ↦ c) = auxExpDeg d.1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp [auxExpDeg]

private def auxMonomialPerm {k K : ℕ} (π : Equiv.Perm (EvenPerm (k + 1)))
    (d : AuxMonomial k K) : AuxMonomial k K :=
  ⟨d.1 ∘ (auxVarPerm π).symm, by
    rw [show auxExpDeg (d.1 ∘ (auxVarPerm π).symm) = auxExpDeg d.1 from
      Equiv.sum_comp (auxVarPerm π).symm fun u ↦ (d.1 u).1]; exact d.2⟩

private theorem auxMonomialPerm_one {k K : ℕ} (d : AuxMonomial k K) :
    auxMonomialPerm 1 d = d := by ext1; ext (_ | ⟨_, _⟩) <;> rfl

private theorem auxMonomialPerm_mul {k K : ℕ} (π₁ π₂ : Equiv.Perm (EvenPerm (k + 1)))
    (d : AuxMonomial k K) :
    auxMonomialPerm (π₁ * π₂) d = auxMonomialPerm π₁ (auxMonomialPerm π₂ d) := by
  ext1; ext (_ | ⟨_, _⟩) <;> rfl

private theorem mapDomain_auxMonomialToFinsupp {k K : ℕ} (π : Equiv.Perm (EvenPerm (k + 1)))
    (d : AuxMonomial k K) :
    Finsupp.mapDomain (auxVarPerm π) (auxMonomialToFinsupp d) =
      auxMonomialToFinsupp (auxMonomialPerm π d) := by
  ext u; rw [Finsupp.mapDomain_equiv_apply]; simp [auxMonomialPerm]

private def auxMonomialSetoid (k K : ℕ) : Setoid (AuxMonomial k K) where
  r d₁ d₂ := ∃ π : Equiv.Perm (EvenPerm (k + 1)), auxMonomialPerm π d₁ = d₂
  iseqv :=
    { refl := fun d ↦ ⟨1, auxMonomialPerm_one d⟩
      symm := fun ⟨π, h⟩ ↦ ⟨π⁻¹, by
        rw [← h, ← auxMonomialPerm_mul, inv_mul_cancel, auxMonomialPerm_one]⟩
      trans := fun ⟨π₁, h₁⟩ ⟨π₂, h₂⟩ ↦ ⟨π₂ * π₁, by rw [← h₂, ← h₁, auxMonomialPerm_mul]⟩ }

/-- Finite quotient index of `Equiv.Perm (EvenPerm (k + 1))`-orbits of monomials on `AuxVar k` of
degree `1 ≤ deg ≤ K`. -/
def AuxJetIdx (k K : ℕ) : Type :=
  Quotient (auxMonomialSetoid k K)

/-- Finiteness of the half-symmetric monomial orbit index `AuxJetIdx k K`. -/
theorem finite_auxJetIdx (k K : ℕ) : Finite (AuxJetIdx k K) := by
  rw [AuxJetIdx]; infer_instance

/-- Finite cardinality instance on `AuxJetIdx k K`. -/
noncomputable instance instFintypeAuxJetIdx (k K : ℕ) : Fintype (AuxJetIdx k K) :=
  @Fintype.ofFinite (AuxJetIdx k K) (finite_auxJetIdx k K)

/-- Finite-dimensional real vector space of half-symmetric auxiliary $K$-jets at `(0, 0, 0)`. -/
abbrev AuxJetSpace (k K : ℕ) : Type := AuxJetIdx k K → ℝ

private def auxOrbitOf {k K : ℕ} (d : AuxMonomial k K) : AuxJetIdx k K :=
  Quotient.mk (auxMonomialSetoid k K) d

private theorem auxOrbitOf_perm {k K : ℕ} (π : Equiv.Perm (EvenPerm (k + 1)))
    (d : AuxMonomial k K) :
    auxOrbitOf (auxMonomialPerm π d) = auxOrbitOf d :=
  Quotient.sound ⟨π⁻¹, by rw [← auxMonomialPerm_mul, inv_mul_cancel, auxMonomialPerm_one]⟩

private noncomputable def auxJetPoly {k K : ℕ} (J : AuxJetSpace k K) : MvPolynomial (AuxVar k) ℝ :=
  ∑ d : AuxMonomial k K, MvPolynomial.monomial (auxMonomialToFinsupp d) (J (auxOrbitOf d))

private theorem coeff_auxJetPoly_monomial {k K : ℕ} (J : AuxJetSpace k K) (d : AuxMonomial k K) :
    (auxJetPoly J).coeff (auxMonomialToFinsupp d) = J (auxOrbitOf d) := by
  rw [auxJetPoly, MvPolynomial.coeff_sum, Finset.sum_eq_single d]
  · simp
  · intro d' _ hd'
    have hne : auxMonomialToFinsupp d' ≠ auxMonomialToFinsupp d :=
      fun heq ↦ hd' (auxMonomialToFinsupp_injective heq)
    simp [MvPolynomial.coeff_monomial, hne]
  · simp

private theorem totalDegree_auxJetPoly_le {k K : ℕ} (J : AuxJetSpace k K) :
    (auxJetPoly J).totalDegree ≤ K := by
  rw [auxJetPoly]
  refine MvPolynomial.totalDegree_finsetSum_le fun d _ ↦ ?_
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  change (auxMonomialToFinsupp d).sum (fun _ c ↦ c) ≤ K
  rw [sum_auxMonomialToFinsupp]; exact d.2.2

private theorem constantCoeff_auxJetPoly {k K : ℕ} (J : AuxJetSpace k K) :
    MvPolynomial.constantCoeff (auxJetPoly J) = 0 := by
  rw [MvPolynomial.constantCoeff_eq, auxJetPoly, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  have hne : auxMonomialToFinsupp d ≠ 0 := fun h0 ↦ by
    have hsum := sum_auxMonomialToFinsupp d
    rw [h0, Finsupp.sum_zero_index] at hsum; linarith [d.2.1]
  simp [MvPolynomial.coeff_monomial, hne]

private theorem rename_auxJetPoly {k K : ℕ} (J : AuxJetSpace k K)
    (π : Equiv.Perm (EvenPerm (k + 1))) :
    MvPolynomial.rename (auxVarPerm π) (auxJetPoly J) = auxJetPoly J := by
  let e : Equiv.Perm (AuxMonomial k K) :=
    { toFun := auxMonomialPerm π
      invFun := auxMonomialPerm π⁻¹
      left_inv := fun d ↦ by rw [← auxMonomialPerm_mul, inv_mul_cancel, auxMonomialPerm_one]
      right_inv := fun d ↦ by rw [← auxMonomialPerm_mul, mul_inv_cancel, auxMonomialPerm_one] }
  rw [auxJetPoly, map_sum]
  have hterm : ∀ d : AuxMonomial k K,
      MvPolynomial.rename (auxVarPerm π)
          (MvPolynomial.monomial (auxMonomialToFinsupp d) (J (auxOrbitOf d))) =
        MvPolynomial.monomial (auxMonomialToFinsupp (e d)) (J (auxOrbitOf (e d))) := fun d ↦ by
    rw [MvPolynomial.rename_monomial, mapDomain_auxMonomialToFinsupp]
    change MvPolynomial.monomial (auxMonomialToFinsupp (e d)) (J (auxOrbitOf d)) =
      MvPolynomial.monomial (auxMonomialToFinsupp (e d)) (J (auxOrbitOf (auxMonomialPerm π d)))
    rw [auxOrbitOf_perm π d]
  simp_rw [hterm]
  exact Equiv.sum_comp e fun d ↦
    MvPolynomial.monomial (auxMonomialToFinsupp d) (J (auxOrbitOf d))

/-- Linear extraction of the half-symmetric $K$-jet of `F` at `(0, 0, 0)`. -/
noncomputable def auxJetExtract (k K : ℕ)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ) : AuxJetSpace k K :=
  fun o ↦ (mvTaylorPoly K (F ∘ vecToAuxDomain)).coeff (auxMonomialToFinsupp o.out)

/-- Polynomial realization of a jet vector `J : AuxJetSpace k K` as an admissible auxiliary
response function of degree at most `K`. -/
noncomputable def auxJetRealize (k K : ℕ) (J : AuxJetSpace k K)
    (p : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ) : ℝ :=
  MvPolynomial.eval (auxDomainToVec p) (auxJetPoly J)

@[simp]
theorem auxJetRealize_zero (k K : ℕ) : auxJetRealize k K 0 = 0 := by
  ext p; simp [auxJetRealize, auxJetPoly]

/-- Additivity of `auxJetRealize k K`. -/
theorem auxJetRealize_add (k K : ℕ) (J₁ J₂ : AuxJetSpace k K) :
    auxJetRealize k K (J₁ + J₂) = auxJetRealize k K J₁ + auxJetRealize k K J₂ := by
  ext p
  simp only [auxJetRealize, auxJetPoly, Pi.add_apply, map_add, Finset.sum_add_distrib]

/-- Scalar linearity of `auxJetRealize k K`. -/
theorem auxJetRealize_smul (k K : ℕ) (c : ℝ) (J : AuxJetSpace k K) :
    auxJetRealize k K (c • J) = c • auxJetRealize k K J := by
  ext p
  simp only [auxJetRealize, auxJetPoly, Pi.smul_apply, smul_eq_mul, map_sum,
    MvPolynomial.eval_monomial, Finset.mul_sum, mul_assoc]

/-- Every jet vector `J : AuxJetSpace k K` realizes a smooth admissible auxiliary response. -/
theorem isAdmissibleAuxResponse_auxJetRealize (k K : ℕ) (J : AuxJetSpace k K) :
    IsAdmissibleAuxResponse k (auxJetRealize k K J) := by
  rw [isAdmissibleAuxResponse_iff]
  refine ⟨(contDiff_mvPoly_eval (auxJetPoly J)).comp (contDiff_auxDomainToVec k), ?_, ?_⟩
  · have h0 : auxDomainToVec (k := k) (0, 0, 0) = 0 := by
      ext (b | ⟨_, _⟩); · cases b <;> rfl
      · rfl
    rw [auxJetRealize, h0, MvPolynomial.eval_zero, constantCoeff_auxJetPoly]
  · intro y lam
    rw [isHalfPermInvariant_iff]; intro π X
    have hcomp : auxDomainToVec (y, X ∘ π, lam) = auxDomainToVec (y, X, lam) ∘ auxVarPerm π := by
      ext (b | ⟨_, _⟩); · cases b <;> rfl
      · rfl
    rw [auxJetRealize, hcomp, ← MvPolynomial.eval_rename, rename_auxJetPoly, auxJetRealize]

/-- `auxJetExtract k K` is a left inverse to `auxJetRealize k K`. -/
@[simp]
theorem auxJetExtract_auxJetRealize (k K : ℕ) (J : AuxJetSpace k K) :
    auxJetExtract k K (auxJetRealize k K J) = J := by
  ext o
  have hcomp : auxJetRealize k K J ∘ vecToAuxDomain =
      fun v ↦ MvPolynomial.eval v (auxJetPoly J) := by
    ext v; simp [auxJetRealize, auxDomainToVec_vecToAuxDomain]
  rw [auxJetExtract, hcomp, mvTaylorPoly_eval_eq_self K (totalDegree_auxJetPoly_le J),
    coeff_auxJetPoly_monomial]
  exact congr_arg J (Quotient.out_eq o)

/-- Additivity of `auxJetExtract k K` on smooth functions. -/
theorem auxJetExtract_add (k K : ℕ)
    {F₁ F₂ : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (h₁ : ContDiff ℝ ∞ F₁) (h₂ : ContDiff ℝ ∞ F₂) :
    auxJetExtract k K (F₁ + F₂) = auxJetExtract k K F₁ + auxJetExtract k K F₂ := by
  have hc₁ : ContDiffAt ℝ ∞ (F₁ ∘ vecToAuxDomain) 0 :=
    (h₁.comp (contDiff_vecToAuxDomain k)).contDiffAt
  have hc₂ : ContDiffAt ℝ ∞ (F₂ ∘ vecToAuxDomain) 0 :=
    (h₂.comp (contDiff_vecToAuxDomain k)).contDiffAt
  ext o
  have hadd_comp : (F₁ + F₂) ∘ vecToAuxDomain =
      (F₁ ∘ vecToAuxDomain) + (F₂ ∘ vecToAuxDomain) := rfl
  simp [auxJetExtract, hadd_comp, mvTaylorPoly_add K hc₁ hc₂]

/-- Scalar linearity of `auxJetExtract k K` on smooth functions. -/
theorem auxJetExtract_smul (k K : ℕ) (c : ℝ)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    auxJetExtract k K (c • F) = c • auxJetExtract k K F := by
  have hc : ContDiffAt ℝ ∞ (F ∘ vecToAuxDomain) 0 :=
    (hF.comp (contDiff_vecToAuxDomain k)).contDiffAt
  ext o
  have hsmul_comp : (c • F) ∘ vecToAuxDomain = c • (F ∘ vecToAuxDomain) := rfl
  simp only [auxJetExtract, Pi.smul_apply, smul_eq_mul, hsmul_comp, mvTaylorPoly_smul K c hc,
    MvPolynomial.coeff_smul]

/-- Affine jet shift identity: adding `auxJetRealize k K J` shifts the $K$-jet of `F` by `J`. -/
@[simp]
theorem auxJetExtract_add_auxJetRealize (k K : ℕ)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (J : AuxJetSpace k K) :
    auxJetExtract k K (F + auxJetRealize k K J) = auxJetExtract k K F + J := by
  rw [auxJetExtract_add k K hF (isAdmissibleAuxResponse_auxJetRealize k K J).1,
    auxJetExtract_auxJetRealize]

private theorem auxJetPoly_auxJetExtract_eq {k : ℕ} (K : ℕ)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ} (hF : IsAdmissibleAuxResponse k F) :
    auxJetPoly (auxJetExtract k K F) = mvTaylorPoly K (F ∘ vecToAuxDomain) := by
  rw [isAdmissibleAuxResponse_iff] at hF
  let P : MvPolynomial (AuxVar k) ℝ := mvTaylorPoly K (F ∘ vecToAuxDomain)
  have hf_cd : ContDiffAt ℝ ∞ (F ∘ vecToAuxDomain) 0 :=
    (hF.1.comp (contDiff_vecToAuxDomain k)).contDiffAt
  have hP_inv : ∀ π : Equiv.Perm (EvenPerm (k + 1)), MvPolynomial.rename (auxVarPerm π) P = P :=
    fun π ↦ mvTaylorPoly_rename_eq K hf_cd (auxVarPerm π) fun v ↦ by
      have hvec : vecToAuxDomain (v ∘ auxVarPerm π) =
          (v (Sum.inl false), ((fun σ r ↦ v (Sum.inr (σ, r))) ∘ π, v (Sum.inl true))) := rfl
      rw [Function.comp_apply, hvec]
      exact isHalfPermInvariant_iff.mp (hF.2.2 _ _) π _
  have hP_deg : P.totalDegree ≤ K := totalDegree_mvTaylorPoly_le K _
  have hP_const : P.coeff 0 = 0 := by
    rw [← MvPolynomial.constantCoeff_eq, constantCoeff_mvTaylorPoly]; exact hF.2.1
  have hcoeff_orb : ∀ d : AuxMonomial k K,
      auxJetExtract k K F (auxOrbitOf d) = P.coeff (auxMonomialToFinsupp d) := fun d ↦ by
    rcases Quotient.exact (Quotient.out_eq (auxOrbitOf d)).symm with ⟨π, hπ⟩
    rw [auxJetExtract]; change P.coeff (auxMonomialToFinsupp (auxOrbitOf d).out) = _
    rw [← hπ, ← mapDomain_auxMonomialToFinsupp]
    rw [← hP_inv π, MvPolynomial.coeff_rename_mapDomain _ (auxVarPerm π).injective _ _, hP_inv π]
  ext m
  by_cases hm0 : m = 0
  · subst hm0; rw [← MvPolynomial.constantCoeff_eq, constantCoeff_auxJetPoly, hP_const]
  · by_cases hdeg_le : (m.sum fun _ c ↦ c) ≤ K
    · have hle_sum : ∀ u : AuxVar k, m u ≤ m.sum (fun _ c ↦ c) := fun u ↦ by
        by_cases hu : u ∈ m.support
        · exact Finset.single_le_sum (f := fun x ↦ m x) (fun _ _ ↦ Nat.zero_le _) hu
        · rw [Finsupp.notMem_support_iff.mp hu]; exact Nat.zero_le _
      have hpos_deg : 1 ≤ (m.sum fun _ c ↦ c) := by
        by_contra hlt; apply hm0; ext u
        have hle : m u ≤ m.sum (fun _ c ↦ c) := hle_sum u
        exact Nat.eq_zero_of_le_zero (hle.trans_eq (by omega))
      have hm_ub : ∀ u : AuxVar k, m u < K + 1 := fun u ↦
        Nat.lt_succ_of_le ((hle_sum u).trans hdeg_le)
      let d : AuxMonomial k K := ⟨fun u ↦ ⟨m u, hm_ub u⟩, by
        rw [show auxExpDeg (fun u ↦ (⟨m u, hm_ub u⟩ : Fin (K + 1))) = m.sum fun _ c ↦ c by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; rfl]
        exact ⟨hpos_deg, hdeg_le⟩⟩
      have hd_eq : auxMonomialToFinsupp d = m := by ext u; simp [d]
      rw [← hd_eq, coeff_auxJetPoly_monomial, hcoeff_orb]
    · have hP_zero : P.coeff m = 0 := by
        by_contra hne
        exact hdeg_le ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans
          hP_deg)
      have hjet_zero : (auxJetPoly (auxJetExtract k K F)).coeff m = 0 := by
        by_contra hne
        exact hdeg_le ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans
          (totalDegree_auxJetPoly_le _))
      rw [hjet_zero, hP_zero]

/-- Taylor jet approximation for admissible auxiliary responses:
`F p - auxJetRealize k K (auxJetExtract k K F) p = O(‖p‖ ^ (K + 1))` as `p → 0`. -/
theorem auxJetRealize_isBigO {k : ℕ} (K : ℕ)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ} (hF : IsAdmissibleAuxResponse k F) :
    (fun p ↦ F p - auxJetRealize k K (auxJetExtract k K F) p) =O[𝓝 0]
      (fun p ↦ ‖p‖ ^ (K + 1)) := by
  have hf_cd : ContDiff ℝ ∞ (F ∘ vecToAuxDomain) := hF.1.comp (contDiff_vecToAuxDomain k)
  have h0_map : auxDomainToVec (k := k) 0 = 0 := by ext (_ | _) <;> [cases ‹_› <;> rfl; rfl]
  have hcomp := (mvTaylorPoly_isBigO K hf_cd).comp_tendsto
    (by simpa [h0_map] using (contDiff_auxDomainToVec k).continuous.tendsto 0)
  have hnorm_O : (fun p : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ ↦
      ‖auxDomainToVec p‖ ^ (K + 1)) =O[𝓝 0] (fun p ↦ ‖p‖ ^ (K + 1)) :=
    isBigO_of_le (𝓝 0) fun p ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_auxDomainToVec_le p) (K + 1)
  refine (hcomp.trans hnorm_O).congr_left fun p ↦ ?_
  dsimp only [Function.comp_apply, auxJetRealize]
  rw [vecToAuxDomain_auxDomainToVec, auxJetPoly_auxJetExtract_eq K hF]

/-! ### 3. Equivariant Slice Decomposition of Auxiliary Jets -/

private def yLinearExp (k : ℕ) {K : ℕ} (hK : 1 ≤ K) : AuxExp k K
  | Sum.inl false => ⟨1, by omega⟩
  | Sum.inl true => 0
  | Sum.inr _ => 0

private def yLinearMonomial (k : ℕ) {K : ℕ} (hK : 1 ≤ K) : AuxMonomial k K :=
  ⟨yLinearExp k hK, by
    rw [show auxExpDeg (yLinearExp k hK) = 1 by
      rw [auxExpDeg, Fintype.sum_sum_type, Fintype.sum_bool]; simp [yLinearExp]]
    exact ⟨le_rfl, hK⟩⟩

/-- Coordinate polynomial extracting the `Y`-linear jet coefficient `a` from `J : AuxJetSpace k K`
(for `1 ≤ K`). -/
noncomputable def auxJetLinearPoly (k K : ℕ) : MvPolynomial (AuxJetIdx k K) ℝ :=
  if hK : 1 ≤ K then MvPolynomial.X (auxOrbitOf (yLinearMonomial k hK)) else 0

/-- `Y`-linear jet coefficient `a` associated to `J : AuxJetSpace k K`. -/
noncomputable def auxJetLinearCoeff (k K : ℕ) (J : AuxJetSpace k K) : ℝ :=
  MvPolynomial.eval J (auxJetLinearPoly k K)

theorem eval_auxJetLinearPoly (k K : ℕ) (J : AuxJetSpace k K) :
    MvPolynomial.eval J (auxJetLinearPoly k K) = auxJetLinearCoeff k K J := by rfl

private noncomputable def mkAuxFinsupp {k : ℕ} (l m : ℕ)
    (dX : (EvenPerm (k + 1) × Fin k) →₀ ℕ) : AuxVar k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun
    | Sum.inl false => l
    | Sum.inl true => m
    | Sum.inr u => dX u

@[simp]
private theorem mkAuxFinsupp_inl_false {k : ℕ} (l m : ℕ)
    (dX : (EvenPerm (k + 1) × Fin k) →₀ ℕ) :
    mkAuxFinsupp l m dX (Sum.inl false) = l := by simp [mkAuxFinsupp]

@[simp]
private theorem mkAuxFinsupp_inl_true {k : ℕ} (l m : ℕ)
    (dX : (EvenPerm (k + 1) × Fin k) →₀ ℕ) :
    mkAuxFinsupp l m dX (Sum.inl true) = m := by simp [mkAuxFinsupp]

@[simp]
private theorem mkAuxFinsupp_inr {k : ℕ} (l m : ℕ)
    (dX : (EvenPerm (k + 1) × Fin k) →₀ ℕ) (u : EvenPerm (k + 1) × Fin k) :
    mkAuxFinsupp l m dX (Sum.inr u) = dX u := by simp [mkAuxFinsupp]

private theorem mkAuxFinsupp_deg {k : ℕ} (l m : ℕ)
    (dX : (EvenPerm (k + 1) × Fin k) →₀ ℕ) :
    (mkAuxFinsupp l m dX).sum (fun _ c ↦ c) = l + m + dX.sum (fun _ c ↦ c) := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_bool]
  simp; omega

private noncomputable def mkSliceAuxExp {k K l m : ℕ}
    {dX : (EvenPerm (k + 1) × Fin k) →₀ ℕ}
    (hK : l + m + dX.sum (fun _ c ↦ c) ≤ K) : AuxExp k K :=
  fun u ↦ ⟨mkAuxFinsupp l m dX u, by
    have hle : mkAuxFinsupp l m dX u ≤ (mkAuxFinsupp l m dX).sum (fun _ c ↦ c) := by
      by_cases hu : u ∈ (mkAuxFinsupp l m dX).support
      · exact Finset.single_le_sum (f := fun x ↦ mkAuxFinsupp l m dX x)
          (fun _ _ ↦ Nat.zero_le _) hu
      · rw [Finsupp.notMem_support_iff.mp hu]; exact Nat.zero_le _
    exact Nat.lt_succ_of_le (hle.trans (mkAuxFinsupp_deg l m dX ▸ hK))⟩

private noncomputable def mkSliceAuxMonomial {k K l m : ℕ}
    {dX : (EvenPerm (k + 1) × Fin k) →₀ ℕ}
    (h1 : 1 ≤ l + m + dX.sum (fun _ c ↦ c))
    (hK : l + m + dX.sum (fun _ c ↦ c) ≤ K) : AuxMonomial k K :=
  ⟨mkSliceAuxExp hK, by
    have hdeg : auxExpDeg (mkSliceAuxExp hK) = l + m + dX.sum (fun _ c ↦ c) := by
      rw [← mkAuxFinsupp_deg, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; rfl
    rw [hdeg]; exact ⟨h1, hK⟩⟩

private theorem auxMonomialToFinsupp_mkSliceAuxMonomial {k K l m : ℕ}
    {dX : (EvenPerm (k + 1) × Fin k) →₀ ℕ}
    (h1 : 1 ≤ l + m + dX.sum (fun _ c ↦ c))
    (hK : l + m + dX.sum (fun _ c ↦ c) ≤ K) :
    auxMonomialToFinsupp (mkSliceAuxMonomial (k := k) (K := K) h1 hK) = mkAuxFinsupp l m dX := by
  ext u; change (mkSliceAuxExp hK u).1 = mkAuxFinsupp l m dX u; rfl

/-- Polynomial in the jet coordinates `J : AuxJetSpace k K` giving the `dX`-coefficient of
`Q_{l, m}` (with `(1, 0, 0)` separated into `auxJetLinearPoly`). -/
noncomputable def auxJetSliceCoeffPoly (k K l m : ℕ)
    (dX : (EvenPerm (k + 1) × Fin k) →₀ ℕ) : MvPolynomial (AuxJetIdx k K) ℝ := by
  classical
  exact
    if l = 1 ∧ m = 0 ∧ dX = 0 then 0
    else if h : 1 ≤ l + m + dX.sum (fun _ c ↦ c) ∧ l + m + dX.sum (fun _ c ↦ c) ≤ K then
      MvPolynomial.X (auxOrbitOf (mkSliceAuxMonomial (k := k) (K := K) h.1 h.2))
    else 0

private abbrev SliceExp (k K : ℕ) : Type := (EvenPerm (k + 1) × Fin k) → Fin (K + 1)

private noncomputable def sliceExpToFinsupp {k K : ℕ} (e : SliceExp k K) :
    (EvenPerm (k + 1) × Fin k) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun u ↦ (e u).1)

@[simp]
private theorem sliceExpToFinsupp_apply {k K : ℕ} (e : SliceExp k K)
    (u : EvenPerm (k + 1) × Fin k) : sliceExpToFinsupp e u = (e u).1 := by
  simp [sliceExpToFinsupp]

private theorem sliceExpToFinsupp_injective {k K : ℕ} :
    Function.Injective (sliceExpToFinsupp (k := k) (K := K)) := fun _ _ h ↦ by
  ext u; simpa using congr_arg (fun f : (EvenPerm (k + 1) × Fin k) →₀ ℕ ↦ f u) h

/-- Half-symmetric polynomial `Q_{l, m}(X)` extracted from `J : AuxJetSpace k K` at powers
`Y ^ l * lam ^ m`. -/
noncomputable def auxJetSlicePoly (k K : ℕ) (J : AuxJetSpace k K) (l m : ℕ) :
    MvPolynomial (EvenPerm (k + 1) × Fin k) ℝ :=
  ∑ e : SliceExp k K,
    MvPolynomial.monomial (sliceExpToFinsupp e)
      (MvPolynomial.eval J (auxJetSliceCoeffPoly k K l m (sliceExpToFinsupp e)))

/-- Coefficient of `dX` in `auxJetSlicePoly k K J l m` equals `auxJetSliceCoeffPoly` evaluated at
`J`. -/
theorem coeff_auxJetSlicePoly (k K : ℕ) (J : AuxJetSpace k K) (l m : ℕ)
    (dX : (EvenPerm (k + 1) × Fin k) →₀ ℕ) :
    (auxJetSlicePoly k K J l m).coeff dX =
      MvPolynomial.eval J (auxJetSliceCoeffPoly k K l m dX) := by
  classical
  by_cases hdeg : dX.sum (fun _ c ↦ c) ≤ K
  · have hub : ∀ u, dX u < K + 1 := fun u ↦ by
      by_cases hu : u ∈ dX.support
      · exact Nat.lt_succ_of_le
          ((Finset.single_le_sum (f := fun x ↦ dX x) (fun _ _ ↦ Nat.zero_le _) hu).trans hdeg)
      · rw [Finsupp.notMem_support_iff.mp hu]; exact Nat.succ_pos K
    let e₀ : SliceExp k K := fun u ↦ ⟨dX u, hub u⟩
    have he₀ : sliceExpToFinsupp e₀ = dX := by ext u; simp [e₀]
    rw [auxJetSlicePoly, MvPolynomial.coeff_sum, Finset.sum_eq_single e₀]
    · simp [he₀]
    · intro e _ he
      have hne : sliceExpToFinsupp e ≠ dX :=
        fun h ↦ he (sliceExpToFinsupp_injective (h.trans he₀.symm))
      simp [MvPolynomial.coeff_monomial, hne]
    · simp
  · have hrhs : auxJetSliceCoeffPoly k K l m dX = 0 := by
      rw [auxJetSliceCoeffPoly]; split_ifs <;> first | rfl | omega
    rw [hrhs, map_zero, auxJetSlicePoly, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases heq : sliceExpToFinsupp e = dX <;> simp [MvPolynomial.coeff_monomial, heq, hrhs]

/-- Every `auxJetSlicePoly k K J l m` has total degree at most `K`. -/
theorem totalDegree_auxJetSlicePoly_le (k K : ℕ) (J : AuxJetSpace k K) (l m : ℕ) :
    (auxJetSlicePoly k K J l m).totalDegree ≤ K := by
  rw [auxJetSlicePoly]
  refine MvPolynomial.totalDegree_finsetSum_le fun e _ ↦ ?_
  by_cases hc0 : MvPolynomial.eval J (auxJetSliceCoeffPoly k K l m (sliceExpToFinsupp e)) = 0
  · simp [hc0]
  · refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    change (sliceExpToFinsupp e).sum (fun _ c ↦ c) ≤ K
    by_contra hgt; apply hc0
    have hz : auxJetSliceCoeffPoly k K l m (sliceExpToFinsupp e) = 0 := by
      rw [auxJetSliceCoeffPoly]; split_ifs <;> first | rfl | omega
    rw [hz, map_zero]

/-- Every `auxJetSlicePoly k K J l m` is half-symmetric (`IsHalfSymmetricPoly`). -/
theorem isHalfSymmetricPoly_auxJetSlicePoly (k K : ℕ) (J : AuxJetSpace k K) (l m : ℕ) :
    IsHalfSymmetricPoly (auxJetSlicePoly k K J l m) := by
  classical
  rw [isHalfSymmetricPoly_iff]; intro π; ext dX
  have hinj : Function.Injective (Prod.map π (id : Fin k → Fin k)) :=
    π.injective.prodMap Function.injective_id
  let dX' := Finsupp.mapDomain (Prod.map π.symm id) dX
  have hdX_eq : Finsupp.mapDomain (Prod.map π id) dX' = dX := by
    dsimp [dX']; rw [← Finsupp.mapDomain_comp]
    have hcomp : Prod.map π (id : Fin k → Fin k) ∘ Prod.map π.symm id = id := by ext ⟨_, _⟩ <;> simp
    rw [hcomp, Finsupp.mapDomain_id]
  rw [← hdX_eq, MvPolynomial.coeff_rename_mapDomain _ hinj, coeff_auxJetSlicePoly,
    coeff_auxJetSlicePoly]; congr 1
  have hsum_eq : (Finsupp.mapDomain (Prod.map π id) dX').sum (fun _ c ↦ c) =
      dX'.sum (fun _ c ↦ c) := Finsupp.sum_mapDomain_index_inj hinj
  have hzero_iff : (l = 1 ∧ m = 0 ∧ Finsupp.mapDomain (Prod.map π id) dX' = 0) ↔
      (l = 1 ∧ m = 0 ∧ dX' = 0) := by
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    have h1 := congr_arg (Finsupp.mapDomain (Prod.map π.symm id)) h
    have hcomp' : Prod.map π.symm (id : Fin k → Fin k) ∘ Prod.map π id = id := by
      ext ⟨_, _⟩ <;> simp
    rwa [Finsupp.mapDomain_zero, ← Finsupp.mapDomain_comp, hcomp', Finsupp.mapDomain_id] at h1
  rw [auxJetSliceCoeffPoly, auxJetSliceCoeffPoly]
  by_cases h1 : l = 1 ∧ m = 0 ∧ dX' = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hzero_iff.mpr h1) h,
      ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
  · have h1L : ¬ (l = 1 ∧ m = 0 ∧ Finsupp.mapDomain (Prod.map π id) dX' = 0) :=
      fun h ↦ h1 (hzero_iff.mp h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1L, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    by_cases h2 : 1 ≤ l + m + dX'.sum (fun _ c ↦ c) ∧ l + m + dX'.sum (fun _ c ↦ c) ≤ K
    · have h2L : 1 ≤ l + m + (Finsupp.mapDomain (Prod.map π id) dX').sum (fun _ c ↦ c) ∧
          l + m + (Finsupp.mapDomain (Prod.map π id) dX').sum (fun _ c ↦ c) ≤ K := by rwa [hsum_eq]
      rw [dite_eq_left h2L, dite_eq_left h2]; congr 1
      have hperm : mkSliceAuxMonomial (k := k) (K := K) h2L.1 h2L.2 =
          auxMonomialPerm π (mkSliceAuxMonomial (k := k) (K := K) h2.1 h2.2) := by
        apply auxMonomialToFinsupp_injective
        rw [← mapDomain_auxMonomialToFinsupp, auxMonomialToFinsupp_mkSliceAuxMonomial,
          auxMonomialToFinsupp_mkSliceAuxMonomial]
        ext (b | ⟨σ, r⟩)
        · rw [Finsupp.mapDomain_equiv_apply]; cases b <;> simp [auxVarPerm]
        · rw [mkAuxFinsupp_inr, Finsupp.mapDomain_equiv_apply]
          have heq_map : Finsupp.mapDomain (Prod.map π (id : Fin k → Fin k)) dX' =
              Finsupp.mapDomain (Equiv.prodCongr π (Equiv.refl (Fin k))) dX' := rfl
          rw [heq_map, Finsupp.mapDomain_equiv_apply]; rfl
      rw [hperm, auxOrbitOf_perm]
    · have h2L : ¬ (1 ≤ l + m + (Finsupp.mapDomain (Prod.map π id) dX').sum (fun _ c ↦ c) ∧
          l + m + (Finsupp.mapDomain (Prod.map π id) dX').sum (fun _ c ↦ c) ≤ K) := by rwa [hsum_eq]
      rw [dite_eq_right h2L, dite_eq_right h2]

/-- Constant-monomial slice-coefficient polynomial `auxJetSliceCoeffPoly k K 0 0 0` vanishes. -/
@[simp]
theorem auxJetSliceCoeffPoly_zero_zero_zero (k K : ℕ) :
    auxJetSliceCoeffPoly k K 0 0 0 = 0 := by
  rw [auxJetSliceCoeffPoly]; simp

/-- Constant term of `auxJetSlicePoly k K J 0 0` vanishes (`Q_{0, 0}(0) = 0`). -/
@[simp]
theorem constantCoeff_auxJetSlicePoly_zero_zero (k K : ℕ) (J : AuxJetSpace k K) :
    MvPolynomial.constantCoeff (auxJetSlicePoly k K J 0 0) = 0 := by
  rw [MvPolynomial.constantCoeff_eq, coeff_auxJetSlicePoly, auxJetSliceCoeffPoly_zero_zero_zero,
    map_zero]

/-- Constant term of `auxJetSlicePoly k K J 1 0` vanishes (`Q_{1, 0}(0) = 0`). -/
@[simp]
theorem constantCoeff_auxJetSlicePoly_one_zero (k K : ℕ) (J : AuxJetSpace k K) :
    MvPolynomial.constantCoeff (auxJetSlicePoly k K J 1 0) = 0 := by
  rw [MvPolynomial.constantCoeff_eq, coeff_auxJetSlicePoly]
  have hz : auxJetSliceCoeffPoly k K 1 0 0 = 0 := by rw [auxJetSliceCoeffPoly]; simp
  rw [hz, map_zero]

private theorem auxJetPoly_eq_linear_add_sum {k K : ℕ} (J : AuxJetSpace k K) :
    auxJetPoly J =
      MvPolynomial.C (auxJetLinearCoeff k K J) * MvPolynomial.X (Sum.inl false) +
        ∑ l ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
          MvPolynomial.rename Sum.inr (auxJetSlicePoly k K J l m) *
            MvPolynomial.X (Sum.inl false) ^ l * MvPolynomial.X (Sum.inl true) ^ m := by
  classical
  have hslice_term : ∀ (l m : ℕ) (Q : MvPolynomial (EvenPerm (k + 1) × Fin k) ℝ),
      MvPolynomial.rename Sum.inr Q *
          MvPolynomial.X (Sum.inl false) ^ l * MvPolynomial.X (Sum.inl true) ^ m =
        ∑ dX ∈ Q.support, MvPolynomial.monomial (mkAuxFinsupp l m dX) (Q.coeff dX) := by
    intro l m Q; conv_lhs => rw [Q.as_sum]
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun dX _ ↦ ?_
    rw [MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
    refine congr_arg (fun s ↦ MvPolynomial.monomial s (Q.coeff dX)) (Finsupp.ext fun x ↦ ?_)
    rcases x with (_ | _) | u <;> simp [Finsupp.mapDomain_apply, Finsupp.single_apply, eq_comm]
  simp_rw [hslice_term]; ext d
  let l₀ : ℕ := d (Sum.inl false)
  let m₀ : ℕ := d (Sum.inl true)
  let dX₀ : (EvenPerm (k + 1) × Fin k) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun u ↦ d (Sum.inr u))
  have hdX₀_apply : ∀ u, dX₀ u = d (Sum.inr u) := fun u ↦ by simp [dX₀]
  have hd_mk : mkAuxFinsupp l₀ m₀ dX₀ = d := by
    ext (b | u) <;> [cases b <;> simp [l₀, m₀]; simp [hdX₀_apply]]
  have hd_deg : d.sum (fun _ c ↦ c) = l₀ + m₀ + dX₀.sum (fun _ c ↦ c) := by
    rw [← hd_mk, mkAuxFinsupp_deg]
  have hsingle_iff : Finsupp.single (Sum.inl false : AuxVar k) 1 = d ↔
      l₀ = 1 ∧ m₀ = 0 ∧ dX₀ = 0 := by
    refine ⟨fun h ↦ ?_, fun ⟨hl, hm, hdX⟩ ↦ ?_⟩
    · dsimp only [l₀, m₀]; rw [← h]
      exact ⟨by simp, by simp, Finsupp.ext fun u ↦ by rw [hdX₀_apply, ← h]; simp⟩
    · rw [← hd_mk, hl, hm, hdX]; ext (b | u) <;> [cases b <;> simp; simp]
  have hmk_ne_of : ∀ {l m dX}, (l ≠ l₀ ∨ m ≠ m₀ ∨ dX ≠ dX₀) → mkAuxFinsupp l m dX ≠ d := by
    rintro l m dX (hl | hm | hdX) h
    · exact hl (by simpa [l₀] using congr_arg (fun f : AuxVar k →₀ ℕ ↦ f (Sum.inl false)) h)
    · exact hm (by simpa [m₀] using congr_arg (fun f : AuxVar k →₀ ℕ ↦ f (Sum.inl true)) h)
    · exact hdX (Finsupp.ext fun u ↦ by
        simpa [hdX₀_apply] using congr_arg (fun f : AuxVar k →₀ ℕ ↦ f (Sum.inr u)) h)
  have hrhs_sum :
      (∑ l ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
        (∑ dX ∈ (auxJetSlicePoly k K J l m).support,
          MvPolynomial.monomial (mkAuxFinsupp l m dX)
            ((auxJetSlicePoly k K J l m).coeff dX)).coeff d) =
        MvPolynomial.eval J (auxJetSliceCoeffPoly k K l₀ m₀ dX₀) := by
    by_cases hlm : l₀ ≤ K ∧ m₀ ≤ K
    · rw [Finset.sum_eq_single l₀, Finset.sum_eq_single m₀]
      · rw [MvPolynomial.coeff_sum, ← coeff_auxJetSlicePoly]
        by_cases hmem : dX₀ ∈ (auxJetSlicePoly k K J l₀ m₀).support
        · rw [Finset.sum_eq_single dX₀]
          · simp [hd_mk]
          · intro dX _ hne; simp [MvPolynomial.coeff_monomial, hmk_ne_of (Or.inr (Or.inr hne))]
          · intro hnot; exact absurd hmem hnot
        · rw [Finsupp.notMem_support_iff.mp hmem]
          exact Finset.sum_eq_zero fun dX hdX ↦ by
            simp [MvPolynomial.coeff_monomial,
              hmk_ne_of (Or.inr (Or.inr fun heq ↦ hmem (heq ▸ hdX)))]
      · intro m _ hm; rw [MvPolynomial.coeff_sum]
        exact Finset.sum_eq_zero fun _ _ ↦ by
          simp [MvPolynomial.coeff_monomial, hmk_ne_of (Or.inr (Or.inl hm))]
      · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
      · intro l _ hl; refine Finset.sum_eq_zero fun _ _ ↦ ?_; rw [MvPolynomial.coeff_sum]
        exact Finset.sum_eq_zero fun _ _ ↦ by
          simp [MvPolynomial.coeff_monomial, hmk_ne_of (Or.inl hl)]
      · intro hl; exact absurd (Finset.mem_range.mpr (by omega)) hl
    · have hz : auxJetSliceCoeffPoly k K l₀ m₀ dX₀ = 0 := by
        rw [auxJetSliceCoeffPoly]; split_ifs <;> first | rfl | omega
      rw [hz, map_zero]
      refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun m hm ↦ ?_
      rw [MvPolynomial.coeff_sum]; refine Finset.sum_eq_zero fun dX _ ↦ ?_
      have hne : l ≠ l₀ ∨ m ≠ m₀ := by
        by_contra hnot; push Not at hnot
        exact hlm ⟨by have := Finset.mem_range.mp hl; omega,
          by have := Finset.mem_range.mp hm; omega⟩
      simp [MvPolynomial.coeff_monomial,
        hmk_ne_of (hne.elim Or.inl (fun hm' ↦ Or.inr (Or.inl hm')))]
  have hsplit_coeff :
      (MvPolynomial.C (auxJetLinearCoeff k K J) * MvPolynomial.X (Sum.inl false) +
        ∑ l ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
          ∑ dX ∈ (auxJetSlicePoly k K J l m).support,
            MvPolynomial.monomial (mkAuxFinsupp l m dX)
              ((auxJetSlicePoly k K J l m).coeff dX)).coeff d =
        (MvPolynomial.C (auxJetLinearCoeff k K J) * MvPolynomial.X (Sum.inl false)).coeff d +
          MvPolynomial.eval J (auxJetSliceCoeffPoly k K l₀ m₀ dX₀) := by
    rw [← hrhs_sum]; simp
  rw [hsplit_coeff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  by_cases h100 : l₀ = 1 ∧ m₀ = 0 ∧ dX₀ = 0
  · have hsingle : Finsupp.single (Sum.inl false : AuxVar k) 1 = d := hsingle_iff.mpr h100
    have hz : auxJetSliceCoeffPoly k K l₀ m₀ dX₀ = 0 := by
      rw [auxJetSliceCoeffPoly, ite_eq_left_iff.mpr fun h ↦ absurd h100 h]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsingle h, mul_one, hz, map_zero, add_zero]
    rcases Nat.eq_zero_or_pos K with rfl | hK1
    · have hemp : IsEmpty (AuxMonomial k 0) := ⟨fun x ↦ by linarith [x.2.1, x.2.2]⟩
      simp [auxJetPoly, auxJetLinearCoeff, auxJetLinearPoly]
    · have hK1' : 1 ≤ K := hK1
      have hd_y : auxMonomialToFinsupp (yLinearMonomial k hK1') = d := by
        rw [← hsingle]; ext (b | u) <;> [cases b <;> simp [yLinearMonomial, yLinearExp];
          simp [yLinearMonomial, yLinearExp]]
      rw [← hd_y, coeff_auxJetPoly_monomial, auxJetLinearCoeff, auxJetLinearPoly,
        dite_eq_left hK1', MvPolynomial.eval_X]
  · have hnot_single : Finsupp.single (Sum.inl false : AuxVar k) 1 ≠ d :=
      fun h ↦ h100 (hsingle_iff.mp h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_single, mul_zero, zero_add]
    by_cases hdeg_ok : 1 ≤ l₀ + m₀ + dX₀.sum (fun _ c ↦ c) ∧
        l₀ + m₀ + dX₀.sum (fun _ c ↦ c) ≤ K
    · have hdm : auxMonomialToFinsupp
          (mkSliceAuxMonomial (k := k) (K := K) hdeg_ok.1 hdeg_ok.2) = d :=
        (auxMonomialToFinsupp_mkSliceAuxMonomial hdeg_ok.1 hdeg_ok.2).trans hd_mk
      rw [← hdm, coeff_auxJetPoly_monomial, auxJetSliceCoeffPoly,
        ite_eq_right_iff.mpr fun h ↦ absurd h h100, dite_eq_left hdeg_ok, MvPolynomial.eval_X]
    · have hz : auxJetSliceCoeffPoly k K l₀ m₀ dX₀ = 0 := by
        rw [auxJetSliceCoeffPoly, ite_eq_right_iff.mpr fun h ↦ absurd h h100,
          dite_eq_right hdeg_ok]
      rw [hz, map_zero, auxJetPoly, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun dm _ ↦ ?_
      have hne : auxMonomialToFinsupp dm ≠ d := fun h ↦ hdeg_ok <| by
        have hsum := sum_auxMonomialToFinsupp dm; rw [h, hd_deg] at hsum; rw [hsum]; exact dm.2
      simp [MvPolynomial.coeff_monomial, hne]

/-- Exact algebraic decomposition of `auxJetRealize k K J` into `a * Y` plus slice polynomials
`Q_{l, m}(X) * Y ^ l * lam ^ m`. -/
theorem auxJetRealize_eq_linear_add_sum {k K : ℕ} (J : AuxJetSpace k K)
    (Y : ℝ) (X : EvenPerm (k + 1) → Fin k → ℝ) (lam : ℝ) :
    auxJetRealize k K J (Y, X, lam) =
      auxJetLinearCoeff k K J * Y +
        ∑ l ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
          evalHalfPoly (auxJetSlicePoly k K J l m) X * Y ^ l * lam ^ m := by
  rw [auxJetRealize, auxJetPoly_eq_linear_add_sum, map_add, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]; congr 2
  rw [map_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_pow, MvPolynomial.eval_rename, MvPolynomial.eval_X,
    MvPolynomial.eval_X, evalHalfPoly_apply]; rfl

/-- For `1 ≤ K` and any admissible auxiliary response `F`, the extracted linear coefficient
`auxJetLinearCoeff k K (auxJetExtract k K F)` equals `deriv (fun y ↦ F (y, 0, 0)) 0`. -/
theorem auxJetLinearCoeff_extract {k K : ℕ} (hK : 1 ≤ K)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ} (hF : IsAdmissibleAuxResponse k F) :
    auxJetLinearCoeff k K (auxJetExtract k K F) = deriv (fun y ↦ F (y, 0, 0)) 0 := by
  let J : AuxJetSpace k K := auxJetExtract k K F
  let a : ℝ := auxJetLinearCoeff k K J
  let g : ℝ → ℝ := fun y ↦ F (y, 0, 0)
  suffices hd : HasDerivAt g a 0 from hd.deriv.symm
  rw [hasDerivAt_iff_isLittleO]
  have hjet_O : (fun y : ℝ ↦ g y - auxJetRealize k K J (y, 0, 0)) =O[𝓝 0]
      (fun y : ℝ ↦ |y| ^ (K + 1)) := by
    have hin_cont : Continuous (fun y : ℝ ↦
        (y, ((0 : EvenPerm (k + 1) → Fin k → ℝ), (0 : ℝ)))) :=
      continuous_id.prodMk continuous_const
    have h0_eq : ((0 : ℝ), ((0 : EvenPerm (k + 1) → Fin k → ℝ), (0 : ℝ))) = 0 := rfl
    have htend : Tendsto (fun y : ℝ ↦ (y, ((0 : EvenPerm (k + 1) → Fin k → ℝ), (0 : ℝ))))
        (𝓝 0) (𝓝 0) := by rw [← h0_eq]; exact hin_cont.tendsto 0
    refine ((auxJetRealize_isBigO K hF).comp_tendsto htend).congr' EventuallyEq.rfl
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply]; simp [Prod.norm_def]
  have hpow_o : ∀ {n : ℕ}, 2 ≤ n → (fun y : ℝ ↦ y ^ n) =o[𝓝 0] (fun y : ℝ ↦ y) := fun {n} hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [isLittleO_iff]; intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hc zero_lt_one)] with y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, show 2 + m = m + 2 by omega,
      pow_succ, pow_succ]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) (hy.le.trans (min_le_right _ _)) m)
        (hy.le.trans (min_le_left _ _)) (abs_nonneg y) (by positivity))
      (abs_nonneg y)).trans_eq (by ring)
  have hjet_o : (fun y : ℝ ↦ g y - auxJetRealize k K J (y, 0, 0)) =o[𝓝 0] (fun y : ℝ ↦ y) :=
    hjet_O.trans_isLittleO ((hpow_o (n := K + 1) (by omega)).norm_left.congr_left fun _ ↦ by simp)
  have hreal_eq : ∀ y : ℝ,
      auxJetRealize k K J (y, 0, 0) =
        a * y + ∑ l ∈ Finset.Icc 2 K,
          MvPolynomial.constantCoeff (auxJetSlicePoly k K J l 0) * y ^ l := fun y ↦ by
    rw [auxJetRealize_eq_linear_add_sum]; congr 1
    have hm_zero : ∀ l : ℕ,
        (∑ m ∈ Finset.range (K + 1),
          evalHalfPoly (auxJetSlicePoly k K J l m) 0 * y ^ l * (0 : ℝ) ^ m) =
          MvPolynomial.constantCoeff (auxJetSlicePoly k K J l 0) * y ^ l := fun l ↦ by
      have hr : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp)]
      have htail : ∑ m ∈ Finset.Icc 1 K,
          evalHalfPoly (auxJetSlicePoly k K J l m) 0 * y ^ l * (0 : ℝ) ^ m = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          rw [zero_pow (by have := (Finset.mem_Icc.mp hm).1; omega), mul_zero]
      have h0_fn : Function.uncurry (0 : EvenPerm (k + 1) → Fin k → ℝ) = 0 := by ext ⟨_, _⟩; rfl
      rw [htail, add_zero, pow_zero, mul_one, evalHalfPoly_apply, h0_fn, MvPolynomial.eval_zero]
    simp_rw [hm_zero]
    have hl_split : Finset.range (K + 1) = insert 0 (insert 1 (Finset.Icc 2 K)) := by
      ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hl_split, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      constantCoeff_auxJetSlicePoly_zero_zero, zero_mul, zero_add,
      constantCoeff_auxJetSlicePoly_one_zero, zero_mul, zero_add]
  have hquad_o : (fun y : ℝ ↦ ∑ l ∈ Finset.Icc 2 K,
      MvPolynomial.constantCoeff (auxJetSlicePoly k K J l 0) * y ^ l) =o[𝓝 0]
      (fun y : ℝ ↦ y) :=
    IsLittleO.fun_sum fun l hl ↦ (hpow_o (Finset.mem_Icc.mp hl).1).const_mul_left _
  refine ((hjet_o.add hquad_o).congr_left ?_).congr_right fun y ↦ (sub_zero y).symm
  intro y; dsimp only [g]; rw [hreal_eq y, hF.2.1]; simp [smul_eq_mul]; ring

/-- Equivariant Taylor expansion of any admissible auxiliary response `F`:
`F (Y, X, lam) = a * Y + ∑ l ≤ K, ∑ m ≤ K, evalHalfPoly (Q l m) X * Y ^ l * lam ^ m +
O(‖(Y, X, lam)‖ ^ (K + 1))` at `0`, with `a = deriv (fun y ↦ F (y, 0, 0)) 0`, half-symmetric
polynomials `Q l m = auxJetSlicePoly k K (auxJetExtract k K F) l m` of degree `≤ K`,
`constantCoeff (Q 0 0) = 0`, and `constantCoeff (Q 1 0) = 0`. -/
theorem auxResponse_taylor_expansion {k : ℕ} (K : ℕ)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ} (hF : IsAdmissibleAuxResponse k F) :
    let J := auxJetExtract k K F
    let Q := auxJetSlicePoly k K J
    (∀ l m : ℕ, (Q l m).totalDegree ≤ K ∧ IsHalfSymmetricPoly (Q l m)) ∧
      MvPolynomial.constantCoeff (Q 0 0) = 0 ∧
      MvPolynomial.constantCoeff (Q 1 0) = 0 ∧
      (fun p : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ ↦
        F p - (deriv (fun y ↦ F (y, 0, 0)) 0 * p.1 +
          ∑ l ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
            evalHalfPoly (Q l m) p.2.1 * p.1 ^ l * p.2.2 ^ m)) =O[𝓝 0]
        (fun p ↦ ‖p‖ ^ (K + 1)) := by
  refine ⟨fun l m ↦ ⟨totalDegree_auxJetSlicePoly_le k K _ l m,
      isHalfSymmetricPoly_auxJetSlicePoly k K _ l m⟩,
    constantCoeff_auxJetSlicePoly_zero_zero k K _,
    constantCoeff_auxJetSlicePoly_one_zero k K _, ?_⟩
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · have hjet_O := auxJetRealize_isBigO 0 hF
    have h0_real : ∀ p, auxJetRealize k 0 (auxJetExtract k 0 F) p = 0 := fun p ↦ by
      have hemp : IsEmpty (AuxMonomial k 0) := ⟨fun x ↦ by linarith [x.2.1, x.2.2]⟩
      simp [auxJetRealize, auxJetPoly]
    have hF_O : F =O[𝓝 0] (fun p ↦ ‖p‖ ^ 1) :=
      hjet_O.congr_left fun p ↦ by rw [h0_real, sub_zero]
    have hQ0 : auxJetSlicePoly k 0 (auxJetExtract k 0 F) 0 0 = 0 := by
      ext dX; rw [coeff_auxJetSlicePoly]
      have hz : auxJetSliceCoeffPoly k 0 0 0 dX = 0 := by
        rw [auxJetSliceCoeffPoly]; split_ifs <;> first | rfl | omega
      simp [hz]
    have hlin_O : (fun p : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ ↦
        deriv (fun y ↦ F (y, 0, 0)) 0 * p.1) =O[𝓝 0] (fun p ↦ ‖p‖ ^ 1) := by
      refine (isBigO_of_le (𝓝 0) fun p : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ ↦ ?_).const_mul_left
        (deriv (fun y ↦ F (y, 0, 0)) 0)
      rw [pow_one, Real.norm_of_nonneg (norm_nonneg p)]; exact le_max_left ‖p.1‖ ‖p.2‖
    exact (hF_O.sub hlin_O).congr_left fun _ ↦ by simp [hQ0, evalHalfPoly_apply]
  · refine (auxJetRealize_isBigO K hF).congr_left fun ⟨Y, X, lam⟩ ↦ ?_
    rw [auxJetRealize_eq_linear_add_sum, auxJetLinearCoeff_extract hK_pos hF]

end AuxJetSpace

end Papers.arxiv_2311_17186.Hypernetwork
