module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Taimur Rahman,
   "Generalized weighted composition-differentiation operators on weighted Bergman spaces",
   arXiv:2308.13197 (v1), https://arxiv.org/abs/2308.13197. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2308_13197.WeightedBergmanOperators

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Self-Adjointness and Kernels of Generalized Weighted Composition-Differentiation Operators

Establishes Hermitian (`IsSelfAdjoint`) characterizations and operator-kernel formulas for bounded
weighted composition-differentiation operators $D_{n,\psi,\phi}$ (`weightedCompDiffOp`) and
generalized weighted composition-differentiation operators
$L_{n,\psi,\phi} = \sum_{k=1}^n c_k D_{k,\psi_k,\phi}$ (`genWeightedCompDiffOp`) on the weighted
Bergman Hilbert space $\mathcal{A}^2_\alpha(\mathbb{D})$ (`WeightedBergmanHilbert α`, $\alpha > -1$)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_13197.weightedCompDiffOp_isSelfAdjoint_iff`,
  `Papers.arxiv_2308_13197.weightedCompDiffOp_one_isSelfAdjoint_iff`: necessary and sufficient
  symbol conditions for $D_{n,\psi,\phi}$ (for every $n \in \mathbb{N}$) and $D_{1,\psi,\phi}$ to be
  Hermitian on `WeightedBergmanHilbert α`.
* `Papers.arxiv_2308_13197.genWeightedCompDiffOp_isSelfAdjoint_iff_kernel`,
  `Papers.arxiv_2308_13197.genWeightedCompDiffOp_isSelfAdjoint_of_symbol`,
  `Papers.arxiv_2308_13197.genWeightedCompDiffOp_isSelfAdjoint_componentwise_iff`: reproducing
  kernel criterion, real-parameter linear-fractional sufficiency, and nonzero componentwise
  equivalence for self-adjointness of $L_{n,\psi,\phi}$.
* `Papers.arxiv_2308_13197.polySubmodule`, `Papers.arxiv_2308_13197.IsNonConstantOnDisk`,
  `Papers.arxiv_2308_13197.minNonzeroOrder`,
  `Papers.arxiv_2308_13197.ker_weightedCompDiffOp_eq_polySubmodule`,
  `Papers.arxiv_2308_13197.ker_weightedCompDiffOp_and_adjoint_eq_polySubmodule`,
  `Papers.arxiv_2308_13197.ker_weightedCompDiffOp_one_and_adjoint_eq_span_const`,
  `Papers.arxiv_2308_13197.polySubmodule_le_ker_genWeightedCompDiffOp`,
  `Papers.arxiv_2308_13197.ker_adjoint_eq_polySubmodule_of_ker_eq`,
  `Papers.arxiv_2308_13197.ker_genWeightedCompDiffOp_monomial_symbol_iff`: polynomial submodules
  $\mathbb{P}_{m-1}(\mathbb{C})$ and sharp kernel characterizations for $D_{n,\psi,\phi}$,
  $L_{n,\psi,\phi}$, and their Hilbert-space adjoints.
* `Papers.arxiv_2308_13197.exists_nondegenerate_selfAdjoint_genWeightedCompDiffOp`: concrete
  non-degenerate multi-term self-adjoint operator witness for every $\alpha > -1$.

## Source correspondence

* Section 2 (`main.tex`, lines 506--616): Theorem 2.3, unnumbered single-term corollary (lines
  516--522), and Corollary 2.5.
* Section 3 (`main.tex`, lines 617--722): Theorem 3.1, Corollary 3.1, and Corollary 3.2.

## Formalization Notes

* In Theorem 2.3 (`\label{thm-2.3}`, lines 507--514, 547--553), passing from the summed kernel
  identity to each $k$-th summand requires ruling out zero coefficients and cross-term cancellation;
  this module separates the exact kernel equivalence
  (`genWeightedCompDiffOp_isSelfAdjoint_iff_kernel`), the unconditional sufficiency direction
  (`genWeightedCompDiffOp_isSelfAdjoint_of_symbol`), and the nonzero componentwise characterization
  (`genWeightedCompDiffOp_isSelfAdjoint_componentwise_iff`).
* In Section 3 (`\label{thm-3.1}`, lines 621--722), the open
  mapping step ($\phi(\mathbb{D})$ open) requires `IsNonConstantOnDisk φ`, and for multi-term sums
  the reverse kernel inclusion requires nonvanishing monomial symbol combinations above
  `minNonzeroOrder n c`, formalized sharply in `ker_genWeightedCompDiffOp_monomial_symbol_iff`. See
  `README.md#formalization-notes`.
-/

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open PaperLib
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal InnerProductSpace Real

namespace Papers.arxiv_2308_13197

public section
noncomputable section

/-! ### 1. Analytic Helpers: Right Half-Plane Powers, Zero-Order Factoring, and Conjugation -/

private lemma isSelfAdjoint_iff_adjoint_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} :
    IsSelfAdjoint T ↔ T.adjoint = T := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]

private lemma mul_cpow_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) (s : ℂ) :
    (x * y) ^ s = x ^ s * y ^ s := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy
  have hx_arg : |x.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)
  have hy_arg : |y.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy)
  have harg : (x * y).arg = x.arg + y.arg :=
    Complex.arg_mul hx0 hy0 ⟨by linarith [abs_lt.mp hx_arg, abs_lt.mp hy_arg],
      by linarith [abs_lt.mp hx_arg, abs_lt.mp hy_arg]⟩
  have hlog : Complex.log (x * y) = Complex.log x + Complex.log y := by
    rw [Complex.log, Complex.log, Complex.log, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr hx0) (norm_ne_zero_iff.mpr hy0), harg]
    push_cast; ring
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hx0 hy0), Complex.cpow_def_of_ne_zero hx0,
    Complex.cpow_def_of_ne_zero hy0, hlog, add_mul, Complex.exp_add]

private lemma star_one_sub_cpow_ofReal {u : ℂ} (hu : ‖u‖ < 1) (s : ℝ) :
    star ((1 - star u) ^ ((s : ℝ) : ℂ)) = (1 - u) ^ ((s : ℝ) : ℂ) := by
  have hconj := Complex.conj_cpow (1 - u) ((s : ℝ) : ℂ)
    (Complex.slitPlane_arg_ne_pi (one_sub_mem_slitPlane_of_norm_lt_one hu))
  simp only [map_sub, map_one, Complex.conj_ofReal] at hconj
  exact (congrArg (starRingEnd ℂ) hconj).trans (Complex.conj_conj _)

private lemma norm_mul_lt_one_of_mem_ball {u v : ℂ} (hu : u ∈ ball (0 : ℂ) 1)
    (hv : v ∈ ball (0 : ℂ) 1) : ‖u * v‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg u) (mem_ball_zero_iff.mp hv).le).trans_lt
    (mem_ball_zero_iff.mp hu)

private lemma one_sub_cpow_ne_zero {u : ℂ} (hu : ‖u‖ < 1) (s : ℂ) : (1 - u) ^ s ≠ 0 :=
  fun h0 ↦ one_sub_ne_zero_of_norm_lt_one hu ((Complex.cpow_eq_zero_iff _ _).mp h0).1

private lemma hasDerivAt_star_comp_star {f : ℂ → ℂ} {f' u : ℂ}
    (hf : HasDerivAt f f' (star u)) :
    HasDerivAt (fun w : ℂ ↦ star (f (star w))) (star f') u := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hstar0 : Tendsto (star : ℂ → ℂ) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa using (continuous_star.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
  have hstar_nhds : Tendsto (star : ℂ → ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hstar0, eventually_nhdsWithin_of_forall fun t ht ↦
      Set.mem_compl_singleton_iff.mpr (star_ne_zero.mpr (Set.mem_compl_singleton_iff.mp ht))⟩
  refine (continuous_star.continuousAt.tendsto.comp (hf.comp hstar_nhds)).congr fun t ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul, star_mul', star_inv₀, star_sub, star_add, star_star]

private lemma iteratedDeriv_succ_id_mul_zero (j : ℕ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    iteratedDeriv (j + 1) (fun z : ℂ ↦ z * g z) 0 =
      ((j + 1 : ℕ) : ℂ) * iteratedDeriv j g 0 := by
  have hg_an : AnalyticAt ℂ g 0 :=
    hg.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hid_cd : ContDiffAt ℂ (j + 1) (fun z : ℂ ↦ z) 0 := contDiffAt_id
  have hid_pow : (fun z : ℂ ↦ z) = fun z : ℂ ↦ z ^ 1 := funext fun z ↦ (pow_one z).symm
  rw [iteratedDeriv_fun_mul hid_cd (hg_an.contDiffAt.of_le le_top), Finset.sum_eq_single 1]
  · simp
  · intro i _ hi1
    have hpow : iteratedDeriv i (fun z : ℂ ↦ z) 0 = 0 := by
      rw [hid_pow, iteratedDeriv_fun_pow_zero]; simp [hi1]
    rw [hpow, mul_zero, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.one_lt_succ_succ j)) hmem

private lemma factor_pow_of_iteratedDeriv_eq_zero :
    ∀ (m : ℕ) {ψ : ℂ → ℂ}, DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) →
      (∀ j < m, iteratedDeriv j ψ 0 = 0) →
      iteratedDeriv m ψ 0 ≠ 0 →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 ≠ 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, ψ z = z ^ m * g z
  | 0, ψ, hψ, _, hne => ⟨ψ, hψ, by simpa using hne, fun z _ ↦ by simp⟩
  | m + 1, ψ, hψ, hzero, hne => by
    have hψ0 : ψ 0 = 0 := by simpa using hzero 0 (Nat.zero_lt_succ m)
    let ψ₁ : ℂ → ℂ := dslope ψ 0
    have hψ₁_diff : DifferentiableOn ℂ ψ₁ (ball (0 : ℂ) 1) :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hψ
    have hψ_eq : ∀ z : ℂ, ψ z = z * ψ₁ z := fun z ↦ by
      simpa [ψ₁, hψ0, smul_eq_mul] using (sub_smul_dslope ψ 0 z).symm
    have hfun : ψ = fun z : ℂ ↦ z * ψ₁ z := funext hψ_eq
    have hzero₁ : ∀ j < m, iteratedDeriv j ψ₁ 0 = 0 := fun j hj ↦ by
      have h1 := hzero (j + 1) (Nat.add_lt_add_right hj 1)
      rw [hfun, iteratedDeriv_succ_id_mul_zero j hψ₁_diff] at h1
      exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
    have hne₁ : iteratedDeriv m ψ₁ 0 ≠ 0 := fun hm0 ↦
      hne (by rw [hfun, iteratedDeriv_succ_id_mul_zero m hψ₁_diff, hm0, mul_zero])
    obtain ⟨g, hg_diff, hg0, hg_eq⟩ :=
      factor_pow_of_iteratedDeriv_eq_zero m hψ₁_diff hzero₁ hne₁
    exact ⟨g, hg_diff, hg0, fun z hz ↦ by rw [hψ_eq z, hg_eq z hz, pow_succ', mul_assoc]⟩

private lemma exists_zero_order_factor {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hψ_ne : ∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0) :
    ∃ (m : ℕ) (g : ℂ → ℂ), DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 ≠ 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, ψ z = z ^ m * g z := by
  classical
  have hex : ∃ k : ℕ, iteratedDeriv k ψ 0 ≠ 0 := by
    by_contra h_all
    push Not at h_all
    obtain ⟨z₀, hz₀, hz₀_ne⟩ := hψ_ne
    have hsum := Complex.hasSum_taylorSeries_on_ball hψ hz₀
    simp only [sub_zero, h_all, smul_zero] at hsum
    exact hz₀_ne (hsum.unique hasSum_zero)
  let m := Nat.find hex
  obtain ⟨g, hg_diff, hg0, hg_eq⟩ := factor_pow_of_iteratedDeriv_eq_zero m hψ
    (fun j hj ↦ Classical.not_not.mp (Nat.find_min hex hj)) (Nat.find_spec hex)
  exact ⟨m, g, hg_diff, hg0, hg_eq⟩

private def invNatAddTwo (k : ℕ) : ℂ := (((k : ℝ) + 2)⁻¹ : ℝ)

private lemma tendsto_invNatAddTwo : Tendsto invNatAddTwo atTop (𝓝 0) := by
  have hreal : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 2)⁻¹ : ℝ)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact ((Complex.continuous_ofReal.tendsto 0).comp hreal).congr fun _ ↦ rfl

private lemma invNatAddTwo_mem_ball (k : ℕ) : invNatAddTwo k ∈ ball (0 : ℂ) 1 := by
  rw [invNatAddTwo, mem_ball_zero_iff, Complex.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  exact inv_lt_one_of_one_lt₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])

private lemma invNatAddTwo_ne_zero (k : ℕ) : invNatAddTwo k ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))

private lemma eq_at_zero_of_eq_on_ball_ne_zero {f₁ f₂ : ℂ → ℂ} (h₁ : ContinuousAt f₁ 0)
    (h₂ : ContinuousAt f₂ 0) (heq : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → f₁ w = f₂ w) :
    f₁ 0 = f₂ 0 :=
  tendsto_nhds_unique (h₁.tendsto.comp tendsto_invNatAddTwo)
    ((h₂.tendsto.comp tendsto_invNatAddTwo).congr fun k ↦
      (heq _ (invNatAddTwo_mem_ball k) (invNatAddTwo_ne_zero k)).symm)

/-! ### 2. Single-Term and Multi-Term Self-Adjointness Characterizations -/

private lemma symbol_kernel_term_eq (s : ℝ) {a c₀ : ℝ} {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1)
    {ψ φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) (k : ℕ)
    (hψ : ∀ z ∈ ball (0 : ℂ) 1, ψ z = (a : ℂ) * z ^ k / (1 - star b * z) ^ ((s : ℝ) : ℂ))
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = b + (c₀ : ℂ) * z / (1 - star b * z))
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    ψ z * star w ^ k / (1 - star w * φ z) ^ ((s : ℝ) : ℂ) =
      star (ψ w) * z ^ k / (1 - star (φ w) * z) ^ ((s : ℝ) : ℂ) := by
  have hbz : ‖star b * z‖ < 1 := norm_mul_lt_one_of_mem_ball (by simpa using hb) hz
  have hbw : ‖b * star w‖ < 1 := norm_mul_lt_one_of_mem_ball hb (by simpa using hw)
  have hwφz : ‖star w * φ z‖ < 1 := norm_mul_lt_one_of_mem_ball (by simpa using hw) (hφ.mapsTo hz)
  have hφwz : ‖star (φ w) * z‖ < 1 := norm_mul_lt_one_of_mem_ball (by simpa using hφ.mapsTo hw) hz
  have h1bz_ne : 1 - star b * z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hbz
  have h1bw_ne : 1 - b * star w ≠ 0 := one_sub_ne_zero_of_norm_lt_one hbw
  have h1bw_ne' : 1 - star w * b ≠ 0 := by rwa [mul_comm] at h1bw_ne
  have hψw_star : star (ψ w) = (a : ℂ) * star w ^ k / (1 - b * star w) ^ ((s : ℝ) : ℂ) := by
    rw [hψ w hw, div_eq_mul_inv, star_mul', star_mul', Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def, star_pow, star_inv₀,
      show star b * w = star (b * star w) by simp [star_mul'],
      star_one_sub_cpow_ofReal hbw s, div_eq_mul_inv]
  have hφw_star : star (φ w) = star b + (c₀ : ℂ) * star w / (1 - b * star w) := by
    rw [hφ_eq w hw, star_add, div_eq_mul_inv, star_mul', star_mul', Complex.star_def,
      Complex.conj_ofReal, ← Complex.star_def, star_inv₀, star_sub, star_one, star_mul',
      star_star, div_eq_mul_inv]
  have hmul1 : ((1 - star b * z) ^ ((s : ℝ) : ℂ)) * ((1 - star w * φ z) ^ ((s : ℝ) : ℂ)) =
      ((1 - star b * z) * (1 - star w * φ z)) ^ ((s : ℝ) : ℂ) :=
    (mul_cpow_of_re_pos (re_one_sub_pos_of_norm_lt_one hbz)
      (re_one_sub_pos_of_norm_lt_one hwφz) ((s : ℝ) : ℂ)).symm
  have hmul2 : ((1 - b * star w) ^ ((s : ℝ) : ℂ)) * ((1 - star (φ w) * z) ^ ((s : ℝ) : ℂ)) =
      ((1 - b * star w) * (1 - star (φ w) * z)) ^ ((s : ℝ) : ℂ) :=
    (mul_cpow_of_re_pos (re_one_sub_pos_of_norm_lt_one hbw)
      (re_one_sub_pos_of_norm_lt_one hφwz) ((s : ℝ) : ℂ)).symm
  have hbase_eq : (1 - star b * z) * (1 - star w * φ z) =
      (1 - b * star w) * (1 - star (φ w) * z) := by
    rw [hφ_eq z hz, hφw_star]
    field_simp [h1bz_ne, h1bw_ne, h1bw_ne']
    ring
  rw [hψ z hz, hψw_star, div_mul_eq_mul_div, div_div, div_mul_eq_mul_div, div_div, hmul1, hmul2,
    hbase_eq]
  congr 1; ring

private lemma continuousAt_cpow_one_sub_star_phi_zero {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    (z s : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    ContinuousAt (fun w : ℂ ↦ (1 - star (φ w) * z) ^ s) 0 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hφ_cont : ContinuousAt φ 0 :=
    hφ.differentiableOn.continuousOn.continuousAt (isOpen_ball.mem_nhds h0)
  have hinner : ContinuousAt (fun w : ℂ ↦ 1 - star (φ w) * z) 0 :=
    continuousAt_const.sub ((continuous_star.continuousAt.comp hφ_cont).mul continuousAt_const)
  have hslit : 1 - star (φ 0) * z ∈ Complex.slitPlane :=
    one_sub_mem_slitPlane_of_norm_lt_one
      (norm_mul_lt_one_of_mem_ball (u := star (φ 0)) (by simpa using hφ.mapsTo h0) hz)
  exact hinner.tendsto.cpow tendsto_const_nhds hslit

private lemma continuousAt_cpow_one_sub_star_mul_zero (u s : ℂ) :
    ContinuousAt (fun w : ℂ ↦ (1 - star w * u) ^ s) 0 := by
  have hinner : ContinuousAt (fun w : ℂ ↦ 1 - star w * u) 0 :=
    continuousAt_const.sub (continuous_star.continuousAt.mul continuousAt_const)
  have hslit : 1 - star (0 : ℂ) * u ∈ Complex.slitPlane := by simp [Complex.one_mem_slitPlane]
  exact hinner.tendsto.cpow tendsto_const_nhds hslit

private lemma extract_linear_fractional_phi {s : ℝ} (hs : s ≠ 0) {b : ℂ}
    (hb : b ∈ ball (0 : ℂ) 1) {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) (hφ0 : φ 0 = b)
    (heq : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      (1 - star b * z) ^ ((s : ℝ) : ℂ) * (1 - star w * φ z) ^ ((s : ℝ) : ℂ) =
        (1 - b * star w) ^ ((s : ℝ) : ℂ) * (1 - star (φ w) * z) ^ ((s : ℝ) : ℂ)) :
    ∃ c₀ : ℝ, ∀ z ∈ ball (0 : ℂ) 1, φ z = b + (c₀ : ℂ) * z / (1 - star b * z) := by
  let sc : ℂ := ((s : ℝ) : ℂ)
  have hsc_ne : sc ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  let φc : ℂ → ℂ := fun u ↦ star (φ (star u))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hφ_diff0 : HasDerivAt φ (deriv φ 0) (star (0 : ℂ)) := by
    simpa using (hφ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hφc_deriv0 : HasDerivAt φc (star (deriv φ 0)) 0 := hasDerivAt_star_comp_star hφ_diff0
  have hφc0 : φc 0 = star b := by simp [φc, hφ0]
  have hform_star : ∀ z ∈ ball (0 : ℂ) 1,
      φ z = b + star (deriv φ 0) * z / (1 - star b * z) := fun z hz ↦ by
    let fL : ℂ → ℂ := fun u ↦ (1 - φ z * u) ^ sc
    let fR1 : ℂ → ℂ := fun u ↦ (1 - b * u) ^ sc
    let fR2 : ℂ → ℂ := fun u ↦ (1 - z * φc u) ^ sc
    have hLR : (fun u ↦ (1 - star b * z) ^ sc * fL u) =ᶠ[𝓝 (0 : ℂ)] fun u ↦ fR1 u * fR2 u := by
      filter_upwards [isOpen_ball.mem_nhds h0] with u hu
      have hsu : star u ∈ ball (0 : ℂ) 1 := by simpa using hu
      simpa [fL, fR1, fR2, φc, sc, star_star, mul_comm] using heq z hz (star u) hsu
    have hfL_deriv : HasDerivAt fL (sc * (-φ z)) 0 := by
      have h1 : HasDerivAt (fun u : ℂ ↦ 1 - φ z * u) (-φ z) 0 :=
        ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub
          ((hasDerivAt_const (0 : ℂ) (φ z)).mul (hasDerivAt_id (0 : ℂ)))).congr_deriv (by ring)
      exact (h1.cpow_const (c := sc) (by simp [Complex.one_mem_slitPlane])).congr_deriv (by simp)
    have hL_deriv : HasDerivAt (fun u ↦ (1 - star b * z) ^ sc * fL u)
        ((1 - star b * z) ^ sc * (sc * (-φ z))) 0 := by
      have hprod := (hasDerivAt_const (0 : ℂ) ((1 - star b * z) ^ sc)).mul hfL_deriv
      exact hprod.congr_deriv (by ring)
    have hbz_norm : ‖star b * z‖ < 1 := norm_mul_lt_one_of_mem_ball (by simpa using hb) hz
    have h1bz_ne : 1 - star b * z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hbz_norm
    have hfR1_deriv : HasDerivAt fR1 (sc * (-b)) 0 := by
      have h1 : HasDerivAt (fun u : ℂ ↦ 1 - b * u) (-b) 0 :=
        ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub
          ((hasDerivAt_const (0 : ℂ) b).mul (hasDerivAt_id (0 : ℂ)))).congr_deriv (by ring)
      exact (h1.cpow_const (c := sc) (by simp [Complex.one_mem_slitPlane])).congr_deriv (by simp)
    have hfR2_deriv : HasDerivAt fR2
        (sc * (1 - star b * z) ^ (sc - 1) * (-(z * star (deriv φ 0)))) 0 := by
      have h1 : HasDerivAt (fun u : ℂ ↦ 1 - z * φc u) (-(z * star (deriv φ 0))) 0 :=
        ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub
          ((hasDerivAt_const (0 : ℂ) z).mul hφc_deriv0)).congr_deriv (by ring)
      have hslit : 1 - z * φc 0 ∈ Complex.slitPlane := by
        rw [hφc0, mul_comm z (star b)]
        exact one_sub_mem_slitPlane_of_norm_lt_one hbz_norm
      exact (h1.cpow_const (c := sc) hslit).congr_deriv (by rw [hφc0, mul_comm z (star b)])
    have hR_deriv : HasDerivAt (fun u ↦ fR1 u * fR2 u)
        ((sc * (-b)) * (1 - star b * z) ^ sc +
          sc * (1 - star b * z) ^ (sc - 1) * (-(z * star (deriv φ 0)))) 0 :=
      (hfR1_deriv.mul hfR2_deriv).congr_deriv
        (by dsimp only [fR1, fR2]; rw [hφc0, mul_comm z (star b)]; simp)
    have hd_eq : (1 - star b * z) ^ sc * (sc * (-φ z)) =
        (sc * (-b)) * (1 - star b * z) ^ sc +
          sc * (1 - star b * z) ^ (sc - 1) * (-(z * star (deriv φ 0))) :=
      (hLR.hasDerivAt_iff.mp hL_deriv).unique hR_deriv
    have hpow_split : (1 - star b * z) ^ sc =
        (1 - star b * z) ^ (sc - 1) * (1 - star b * z) := by
      rw [Complex.cpow_sub sc 1 h1bz_ne, Complex.cpow_one, div_mul_cancel₀ _ h1bz_ne]
    have hpow_ne : (1 - star b * z) ^ (sc - 1) ≠ 0 := one_sub_cpow_ne_zero hbz_norm (sc - 1)
    rw [hpow_split] at hd_eq
    have hlin : (1 - star b * z) * φ z = b * (1 - star b * z) + star (deriv φ 0) * z := by
      apply mul_left_cancel₀ (mul_ne_zero hsc_ne hpow_ne)
      linear_combination -hd_eq
    apply mul_left_cancel₀ h1bz_ne
    rw [mul_add, mul_comm (1 - star b * z) (_ / _), div_mul_cancel₀ _ h1bz_ne]
    linear_combination hlin
  have hderiv_self : deriv φ 0 = star (deriv φ 0) := by
    let d : ℂ := star (deriv φ 0)
    have hev : φ =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ ↦ b + d * z / (1 - star b * z) := by
      filter_upwards [isOpen_ball.mem_nhds h0] with z hz
      exact hform_star z hz
    have hd1 : HasDerivAt (fun z : ℂ ↦ d * z) d 0 :=
      ((hasDerivAt_const (0 : ℂ) d).mul (hasDerivAt_id (0 : ℂ))).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun z : ℂ ↦ 1 - star b * z) (-star b) 0 :=
      ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub
        ((hasDerivAt_const (0 : ℂ) (star b)).mul (hasDerivAt_id (0 : ℂ)))).congr_deriv (by ring)
    have hquot : HasDerivAt (fun z : ℂ ↦ d * z / (1 - star b * z)) d 0 :=
      (hd1.div hd2 (by norm_num)).congr_deriv (by norm_num)
    have hrhs : HasDerivAt (fun z : ℂ ↦ b + d * z / (1 - star b * z)) d 0 :=
      ((hasDerivAt_const (0 : ℂ) b).add hquot).congr_deriv (by ring)
    exact (hφ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt.unique
      (hev.hasDerivAt_iff.mpr hrhs)
  let c₀ : ℝ := (deriv φ 0).re
  have hc₀ : (c₀ : ℂ) = star (deriv φ 0) := by
    rw [← hderiv_self]
    apply Complex.ext
    · simp [c₀]
    · have him := congrArg Complex.im hderiv_self
      simp only [Complex.star_def, Complex.conj_im] at him
      simp [c₀, show (deriv φ 0).im = 0 by linarith]
  exact ⟨c₀, fun z hz ↦ by rw [hform_star z hz, hc₀]⟩

-- Unnumbered Corollary (`main.tex`, lines 516--522)
/-- Necessary and sufficient condition for a bounded weighted composition-differentiation operator
$D_{n,\psi,\phi}$ (`n : ℕ`) with analytic self-map `φ` and nonzero analytic weight `ψ` on
`Metric.ball (0 : ℂ) 1` to be self-adjoint on `WeightedBergmanHilbert α`: there exist real
parameters `a, c₀ : ℝ` and `b ∈ Metric.ball (0 : ℂ) 1` such that
$\psi(z) = \frac{a z^n}{(1 - \overline{b} z)^{n + \alpha + 2}}$ and
$\phi(z) = b + \frac{c_0 z}{1 - \overline{b} z}$ on the unit disc. -/
theorem weightedCompDiffOp_isSelfAdjoint_iff {α : ℝ} [Fact (-1 < α)] {n : ℕ} {ψ φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hψ_ne : ∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0) (hD : IsBoundedWeightedCompDiff α n ψ φ) :
    IsSelfAdjoint (weightedCompDiffOp hD) ↔
      ∃ (a c₀ : ℝ) (b : ℂ), b ∈ ball (0 : ℂ) 1 ∧
        (∀ z ∈ ball (0 : ℂ) 1,
          ψ z = (a : ℂ) * z ^ n / (1 - star b * z) ^ (((n : ℝ) + α + 2 : ℝ) : ℂ)) ∧
        (∀ z ∈ ball (0 : ℂ) 1, φ z = b + (c₀ : ℂ) * z / (1 - star b * z)) := by
  have hα : -1 < α := Fact.out
  let s : ℝ := (n : ℝ) + α + 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hp_ne : (pochhammerWeight α n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pochhammerWeight_pos hα n).ne'
  rw [isSelfAdjoint_iff_adjoint_eq]
  constructor
  · intro hadj
    have hker_eq : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
        star (ψ w) * z ^ n / (1 - star (φ w) * z) ^ ((s : ℝ) : ℂ) =
          ψ z * star w ^ n / (1 - star w * φ z) ^ ((s : ℝ) : ℂ) := fun z hz w hw ↦ by
      have hpt := congrArg (fun f : WeightedBergmanHilbert α ↦ f z)
        (congrArg (fun T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α ↦
          T (reproducingKernel α w hw)) hadj)
      rw [adjoint_weightedCompDiffOp_reproducingKernel hφ hD hw, WeightedBergmanHilbert.smul_apply,
        derivReproducingKernel_apply_of_mem α n (φ w) (hφ.mapsTo hw) hz,
        weightedCompDiffOp_apply_of_mem hD _ hz, weightedCompDiffFun_apply,
        iteratedDeriv_reproducingKernel α n hw (hφ.mapsTo hz)] at hpt
      exact mul_left_cancel₀ hp_ne (by linear_combination hpt)
    obtain ⟨m, g, hg_diff, hg0, hg_eq⟩ := exists_zero_order_factor hψ hψ_ne
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hg_cont0 : ContinuousAt g 0 := hg_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds h0)
    let A : ℂ → ℂ → ℂ := fun z w ↦ star (g w) / (1 - star (φ w) * z) ^ ((s : ℝ) : ℂ)
    let B : ℂ → ℂ → ℂ := fun z w ↦ g z / (1 - star w * φ z) ^ ((s : ℝ) : ℂ)
    have hAB_pow : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
        z ^ n * star w ^ m * A z w = z ^ m * star w ^ n * B z w := fun z hz w hw ↦ by
      have h := hker_eq z hz w hw
      rw [hg_eq z hz, hg_eq w hw, star_mul', star_pow] at h
      dsimp only [A, B]
      linear_combination h
    have hA_cont_w : ∀ z ∈ ball (0 : ℂ) 1, ContinuousAt (fun w ↦ A z w) 0 := fun z hz ↦
      (continuous_star.continuousAt.comp hg_cont0).div
        (continuousAt_cpow_one_sub_star_phi_zero hφ z ((s : ℝ) : ℂ) hz)
        (one_sub_cpow_ne_zero (norm_mul_lt_one_of_mem_ball (by simpa using hφ.mapsTo h0) hz) _)
    have hB_cont_w : ∀ z ∈ ball (0 : ℂ) 1, ContinuousAt (fun w ↦ B z w) 0 := fun _ _ ↦
      continuousAt_const.div (continuousAt_cpow_one_sub_star_mul_zero _ _) (by simp)
    have hmn : m = n := by
      rcases lt_trichotomy m n with hlt | heq | hgt
      · exfalso
        let d := n - m
        let z₁ : ℂ := 1 / 2
        have hz₁ : z₁ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num [z₁]
        have hz₁_ne : z₁ ≠ 0 := by norm_num [z₁]
        have hA0 : z₁ ^ d * A z₁ 0 = star (0 : ℂ) ^ d * B z₁ 0 :=
          eq_at_zero_of_eq_on_ball_ne_zero
            (f₁ := fun w ↦ z₁ ^ d * A z₁ w) (f₂ := fun w ↦ star w ^ d * B z₁ w)
            (continuousAt_const.mul (hA_cont_w z₁ hz₁))
            ((continuous_star.continuousAt.pow d).mul (hB_cont_w z₁ hz₁))
            fun w hw hw_ne ↦ by
              have h := hAB_pow z₁ hz₁ w hw
              have hn_eq : n = m + d := by omega
              rw [hn_eq, pow_add, pow_add] at h
              exact mul_left_cancel₀
                (mul_ne_zero (pow_ne_zero m hz₁_ne) (pow_ne_zero m (star_ne_zero.mpr hw_ne)))
                (by linear_combination h)
        rw [star_zero, zero_pow (by omega), zero_mul] at hA0
        have hA0' : A z₁ 0 = 0 := (mul_eq_zero.mp hA0).resolve_left (pow_ne_zero d hz₁_ne)
        have hden_ne :=
          one_sub_cpow_ne_zero (norm_mul_lt_one_of_mem_ball (u := star (φ 0))
            (by simpa using hφ.mapsTo h0) hz₁) ((s : ℝ) : ℂ)
        exact hg0 (star_eq_zero.mp ((div_eq_zero_iff.mp hA0').resolve_right hden_ne))
      · exact heq
      · exfalso
        let d := m - n
        have hgz_zero : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → g z = 0 := fun z hz hz_ne ↦ by
          have hB0 : star (0 : ℂ) ^ d * A z 0 = z ^ d * B z 0 :=
            eq_at_zero_of_eq_on_ball_ne_zero
              (f₁ := fun w ↦ star w ^ d * A z w) (f₂ := fun w ↦ z ^ d * B z w)
              ((continuous_star.continuousAt.pow d).mul (hA_cont_w z hz))
              (continuousAt_const.mul (hB_cont_w z hz))
              fun w hw hw_ne ↦ by
                have h := hAB_pow z hz w hw
                have hm_eq : m = n + d := by omega
                rw [hm_eq, pow_add, pow_add] at h
                exact mul_left_cancel₀
                  (mul_ne_zero (pow_ne_zero n hz_ne) (pow_ne_zero n (star_ne_zero.mpr hw_ne)))
                  (by linear_combination h)
          rw [star_zero, zero_pow (by omega), zero_mul, eq_comm] at hB0
          have hB0' : B z 0 = 0 := (mul_eq_zero.mp hB0).resolve_left (pow_ne_zero d hz_ne)
          simpa [B] using hB0'
        exact hg0 (eq_at_zero_of_eq_on_ball_ne_zero hg_cont0 continuousAt_const hgz_zero)
    subst hmn
    have hAB_nz : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ∀ w ∈ ball (0 : ℂ) 1, A z w = B z w := by
      intro z hz hz_ne w hw
      by_cases hw_ne : w = 0
      · subst hw_ne
        exact eq_at_zero_of_eq_on_ball_ne_zero (hA_cont_w z hz) (hB_cont_w z hz) fun w hw' hwn ↦
          mul_left_cancel₀
            (mul_ne_zero (pow_ne_zero m hz_ne) (pow_ne_zero m (star_ne_zero.mpr hwn)))
            (hAB_pow z hz w hw')
      · exact mul_left_cancel₀
          (mul_ne_zero (pow_ne_zero m hz_ne) (pow_ne_zero m (star_ne_zero.mpr hw_ne)))
          (hAB_pow z hz w hw)
    have hAB : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, A z w = B z w := by
      intro z hz w hw
      by_cases hz_ne : z = 0
      · subst hz_ne
        have hA_inner : ContinuousAt (fun ζ : ℂ ↦ 1 - star (φ w) * ζ) 0 :=
          continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
        have hA_cont_z : ContinuousAt (fun ζ ↦ A ζ w) 0 :=
          continuousAt_const.div
            (hA_inner.tendsto.cpow tendsto_const_nhds (by simp [Complex.one_mem_slitPlane]))
            (by simp)
        have hB_inner : ContinuousAt (fun ζ : ℂ ↦ 1 - star w * φ ζ) 0 :=
          continuousAt_const.sub (continuousAt_const.mul
            (hφ.differentiableOn.continuousOn.continuousAt (isOpen_ball.mem_nhds h0)))
        have hB_cont_z : ContinuousAt (fun ζ ↦ B ζ w) 0 :=
          hg_cont0.div
            (hB_inner.tendsto.cpow tendsto_const_nhds
              (one_sub_mem_slitPlane_of_norm_lt_one
                (norm_mul_lt_one_of_mem_ball (u := star w) (by simpa using hw) (hφ.mapsTo h0))))
            (one_sub_cpow_ne_zero
              (norm_mul_lt_one_of_mem_ball (u := star w) (by simpa using hw) (hφ.mapsTo h0)) _)
        exact eq_at_zero_of_eq_on_ball_ne_zero hA_cont_z hB_cont_z fun ζ hζ hζ_ne ↦
          hAB_nz ζ hζ hζ_ne w hw
      · exact hAB_nz z hz hz_ne w hw
    let b : ℂ := φ 0
    have hb : b ∈ ball (0 : ℂ) 1 := hφ.mapsTo h0
    have hg0_real : star (g 0) = g 0 := by simpa [A, B] using hAB 0 h0 0 h0
    let a : ℝ := (g 0).re
    have ha_coe : (a : ℂ) = g 0 := by
      apply Complex.ext
      · simp [a]
      · have him := congrArg Complex.im hg0_real
        simp only [Complex.star_def, Complex.conj_im] at him
        simp [a, show (g 0).im = 0 by linarith]
    have ha_ne : (a : ℂ) ≠ 0 := by rwa [ha_coe]
    have hg_form : ∀ z ∈ ball (0 : ℂ) 1, g z = (a : ℂ) / (1 - star b * z) ^ ((s : ℝ) : ℂ) :=
      fun z hz ↦ by simpa [A, B, b, hg0_real, ← ha_coe] using (hAB z hz 0 h0).symm
    have hψ_form : ∀ z ∈ ball (0 : ℂ) 1,
        ψ z = (a : ℂ) * z ^ m / (1 - star b * z) ^ ((s : ℝ) : ℂ) := fun z hz ↦ by
      rw [hg_eq z hz, hg_form z hz]; ring
    have hden_eq : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
        (1 - star b * z) ^ ((s : ℝ) : ℂ) * (1 - star w * φ z) ^ ((s : ℝ) : ℂ) =
          (1 - b * star w) ^ ((s : ℝ) : ℂ) * (1 - star (φ w) * z) ^ ((s : ℝ) : ℂ) :=
      fun z hz w hw ↦ by
        have h := hAB z hz w hw
        have hgw_star : star (g w) = (a : ℂ) / (1 - b * star w) ^ ((s : ℝ) : ℂ) := by
          rw [hg_form w hw, div_eq_mul_inv, star_mul', Complex.star_def, Complex.conj_ofReal,
            ← Complex.star_def, star_inv₀,
            show star b * w = star (b * star w) by simp [star_mul'],
            star_one_sub_cpow_ofReal
              (norm_mul_lt_one_of_mem_ball (v := star w) hb (by simpa using hw)) s,
            div_eq_mul_inv]
        dsimp only [A, B] at h
        rw [hgw_star, hg_form z hz, div_div, div_div] at h
        have hd1 := mul_ne_zero
          (one_sub_cpow_ne_zero
            (norm_mul_lt_one_of_mem_ball (v := star w) hb (by simpa using hw)) ((s : ℝ) : ℂ))
          (one_sub_cpow_ne_zero
            (norm_mul_lt_one_of_mem_ball (u := star (φ w)) (by simpa using hφ.mapsTo hw) hz)
            ((s : ℝ) : ℂ))
        have hd2 := mul_ne_zero
          (one_sub_cpow_ne_zero
            (norm_mul_lt_one_of_mem_ball (u := star b) (by simpa using hb) hz) ((s : ℝ) : ℂ))
          (one_sub_cpow_ne_zero
            (norm_mul_lt_one_of_mem_ball (u := star w) (by simpa using hw) (hφ.mapsTo hz))
            ((s : ℝ) : ℂ))
        rw [div_eq_div_iff hd1 hd2] at h
        exact mul_left_cancel₀ ha_ne (by linear_combination h)
    obtain ⟨c₀, hφ_form⟩ := extract_linear_fractional_phi hs_pos.ne' hb hφ rfl hden_eq
    exact ⟨a, c₀, b, hb, hψ_form, hφ_form⟩
  · rintro ⟨a, c₀, b, hb, hψ_eq, hφ_eq⟩
    refine eq_of_eq_on_reproducingKernel fun w hw ↦ WeightedBergmanHilbert.ext fun z hz ↦ ?_
    rw [adjoint_weightedCompDiffOp_reproducingKernel hφ hD hw, WeightedBergmanHilbert.smul_apply,
      derivReproducingKernel_apply_of_mem α n (φ w) (hφ.mapsTo hw) hz,
      weightedCompDiffOp_apply_of_mem hD _ hz, weightedCompDiffFun_apply,
      iteratedDeriv_reproducingKernel α n hw (hφ.mapsTo hz)]
    have hterm := symbol_kernel_term_eq s hb hφ n hψ_eq hφ_eq hz hw
    dsimp only [s] at hterm
    linear_combination (pochhammerWeight α n : ℂ) * hterm.symm

-- Corollary 2.5 (`\label{cor-2.5}`, `main.tex`, lines 523--529)
/-- Order-one specialization characterizing self-adjointness of a bounded weighted
composition-differentiation operator $D_{1,\psi,\phi}$ on `WeightedBergmanHilbert α`:
$D_{1,\psi,\phi}$ is self-adjoint if and only if
$\psi(z) = \frac{a z}{(1 - \overline{b} z)^{\alpha + 3}}$ and
$\phi(z) = b + \frac{c_0 z}{1 - \overline{b} z}$ for some `a, c₀ : ℝ` and
`b ∈ Metric.ball (0 : ℂ) 1`. -/
theorem weightedCompDiffOp_one_isSelfAdjoint_iff {α : ℝ} [Fact (-1 < α)] {ψ φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hψ_ne : ∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0) (hD : IsBoundedWeightedCompDiff α 1 ψ φ) :
    IsSelfAdjoint (weightedCompDiffOp hD) ↔
      ∃ (a c₀ : ℝ) (b : ℂ), b ∈ ball (0 : ℂ) 1 ∧
        (∀ z ∈ ball (0 : ℂ) 1,
          ψ z = (a : ℂ) * z / (1 - star b * z) ^ ((α + 3 : ℝ) : ℂ)) ∧
        (∀ z ∈ ball (0 : ℂ) 1, φ z = b + (c₀ : ℂ) * z / (1 - star b * z)) := by
  have hexp : ((((1 : ℕ) : ℝ) + α + 2 : ℝ) : ℂ) = ((α + 3 : ℝ) : ℂ) := by push_cast; ring
  simp only [weightedCompDiffOp_isSelfAdjoint_iff hφ hψ hψ_ne hD, pow_one, hexp]

private lemma sum_weightedBergmanHilbert_apply_local {α : ℝ} {ι : Type*} (s : Finset ι)
    (F : ι → WeightedBergmanHilbert α) (z : ℂ) : (∑ i ∈ s, F i) z = ∑ i ∈ s, F i z := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, WeightedBergmanHilbert.add_apply, ih]

-- Theorem 2.3 kernel equivalence (`\label{thm-2.3}`, lines 532--548)
/-- Reproducing-kernel characterization of self-adjointness for a bounded generalized weighted
composition-differentiation operator $L_{n,\psi,\phi} = \sum_{k=1}^n c_k D_{k,\psi_k,\phi}$ on
`WeightedBergmanHilbert α`. -/
theorem genWeightedCompDiffOp_isSelfAdjoint_iff_kernel {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {c : ℕ → ℂ} {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    (hL : IsBoundedGenWeightedCompDiff α n c ψ φ) :
    IsSelfAdjoint (genWeightedCompDiffOp hL) ↔
      ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
        ∑ k ∈ Finset.Icc 1 n,
          c k * (pochhammerWeight α k : ℂ) * ψ k z * star w ^ k /
            (1 - star w * φ z) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ) =
        ∑ k ∈ Finset.Icc 1 n,
          star (c k * ψ k w) * (pochhammerWeight α k : ℂ) * z ^ k /
            (1 - star (φ w) * z) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ) := by
  rw [isSelfAdjoint_iff_adjoint_eq]
  constructor
  · intro hadj z hz w hw
    have hpt := congrArg (fun f : WeightedBergmanHilbert α ↦ f z)
      (congrArg (fun T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α ↦
        T (reproducingKernel α w hw)) hadj.symm)
    rw [genWeightedCompDiffOp_apply_of_mem hL _ hz, genWeightedCompDiffFun_apply,
      adjoint_genWeightedCompDiffOp_reproducingKernel hφ hL hw,
      sum_weightedBergmanHilbert_apply_local] at hpt
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
      (hpt.trans (Finset.sum_congr rfl fun k _ ↦ ?_))
    · rw [weightedCompDiffFun_apply, iteratedDeriv_reproducingKernel α k hw (hφ.mapsTo hz)]; ring
    · rw [WeightedBergmanHilbert.smul_apply,
        derivReproducingKernel_apply_of_mem α k (φ w) (hφ.mapsTo hw) hz]; ring
  · intro hsum
    refine eq_of_eq_on_reproducingKernel fun w hw ↦ WeightedBergmanHilbert.ext fun z hz ↦ ?_
    rw [adjoint_genWeightedCompDiffOp_reproducingKernel hφ hL hw,
      sum_weightedBergmanHilbert_apply_local, genWeightedCompDiffOp_apply_of_mem hL _ hz,
      genWeightedCompDiffFun_apply]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
      ((hsum z hz w hw).symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_))
    · rw [WeightedBergmanHilbert.smul_apply,
        derivReproducingKernel_apply_of_mem α k (φ w) (hφ.mapsTo hw) hz]; ring
    · rw [weightedCompDiffFun_apply, iteratedDeriv_reproducingKernel α k hw (hφ.mapsTo hz)]; ring

-- Theorem 2.3 sufficiency (`\label{thm-2.3}`, lines 601--616)
/-- Sufficiency criterion for self-adjointness of $L_{n,\psi,\phi}$: whenever `c k` and `a k` are
real, `c₀ : ℝ`, `b ∈ Metric.ball (0 : ℂ) 1`,
$\psi_k(z) = \frac{a_k z^k}{(1 - \overline{b} z)^{k + \alpha + 2}}$ (`1 ≤ k ≤ n`), and
$\phi(z) = b + \frac{c_0 z}{1 - \overline{b} z}$ on `Metric.ball (0 : ℂ) 1`, the bounded operator
`genWeightedCompDiffOp hL` is self-adjoint on `WeightedBergmanHilbert α`. -/
theorem genWeightedCompDiffOp_isSelfAdjoint_of_symbol {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {c a : ℕ → ℝ} {c₀ : ℝ} {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ)
    (hL : IsBoundedGenWeightedCompDiff α n (fun k ↦ (c k : ℂ)) ψ φ)
    (hψ : ∀ k ∈ Finset.Icc 1 n, ∀ z ∈ ball (0 : ℂ) 1,
      ψ k z = (a k : ℂ) * z ^ k / (1 - star b * z) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ))
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = b + (c₀ : ℂ) * z / (1 - star b * z)) :
    IsSelfAdjoint (genWeightedCompDiffOp hL) := by
  rw [genWeightedCompDiffOp_isSelfAdjoint_iff_kernel hφ hL]
  intro z hz w hw
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hterm := symbol_kernel_term_eq ((k : ℝ) + α + 2) hb hφ k (hψ k hk) hφ_eq hz hw
  have hc_star : star ((c k : ℂ) * ψ k w) = (c k : ℂ) * star (ψ k w) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  rw [hc_star]
  linear_combination (c k : ℂ) * (pochhammerWeight α k : ℂ) * hterm

private lemma isSelfAdjoint_ofReal_smul_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℝ} (hr : r ≠ 0) {T : H →L[ℂ] H} :
    IsSelfAdjoint ((r : ℂ) • T) ↔ IsSelfAdjoint T := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [IsSelfAdjoint, IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal,
    smul_right_inj hrc]

-- Theorem 2.3 componentwise characterization (`\label{thm-2.3}`, lines 507--600)
/-- Componentwise self-adjointness characterization: for `1 ≤ n` and nonzero real scalars `c k`
(`1 ≤ k ≤ n`), every component `(c k : ℂ) • weightedCompDiffOp (hD k hk)` is self-adjoint on
`WeightedBergmanHilbert α` if and only if there exist real parameters `a : ℕ → ℝ`, `c₀ : ℝ`, and
`b ∈ Metric.ball (0 : ℂ) 1` such that
$\psi_k(z) = \frac{a_k z^k}{(1 - \overline{b} z)^{k + \alpha + 2}}$ (`1 ≤ k ≤ n`) and
$\phi(z) = b + \frac{c_0 z}{1 - \overline{b} z}$ on `Metric.ball (0 : ℂ) 1`. -/
theorem genWeightedCompDiffOp_isSelfAdjoint_componentwise_iff {α : ℝ} [Fact (-1 < α)]
    {n : ℕ} (hn : 1 ≤ n) {c : ℕ → ℝ} (hc : ∀ k ∈ Finset.Icc 1 n, c k ≠ 0)
    {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    (hψ : ∀ k ∈ Finset.Icc 1 n, DifferentiableOn ℂ (ψ k) (ball (0 : ℂ) 1))
    (hψ_ne : ∀ k ∈ Finset.Icc 1 n, ∃ z ∈ ball (0 : ℂ) 1, ψ k z ≠ 0)
    (hD : ∀ k ∈ Finset.Icc 1 n, IsBoundedWeightedCompDiff α k (ψ k) φ) :
    (∀ (k : ℕ) (hk : k ∈ Finset.Icc 1 n),
      IsSelfAdjoint ((c k : ℂ) • weightedCompDiffOp (hD k hk))) ↔
      ∃ (a : ℕ → ℝ) (c₀ : ℝ) (b : ℂ), b ∈ ball (0 : ℂ) 1 ∧
        (∀ k ∈ Finset.Icc 1 n, ∀ z ∈ ball (0 : ℂ) 1,
          ψ k z = (a k : ℂ) * z ^ k /
            (1 - star b * z) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ)) ∧
        (∀ z ∈ ball (0 : ℂ) 1, φ z = b + (c₀ : ℂ) * z / (1 - star b * z)) := by
  classical
  constructor
  · intro hcomp
    have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    have hcomp' : ∀ (k : ℕ) (hk : k ∈ Finset.Icc 1 n),
        ∃ (ak ck : ℝ) (bk : ℂ), bk ∈ ball (0 : ℂ) 1 ∧
          (∀ z ∈ ball (0 : ℂ) 1,
            ψ k z = (ak : ℂ) * z ^ k / (1 - star bk * z) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ)) ∧
          (∀ z ∈ ball (0 : ℂ) 1, φ z = bk + (ck : ℂ) * z / (1 - star bk * z)) := fun k hk ↦
      (weightedCompDiffOp_isSelfAdjoint_iff hφ (hψ k hk) (hψ_ne k hk) (hD k hk)).mp
        ((isSelfAdjoint_ofReal_smul_iff (hc k hk)).mp (hcomp k hk))
    obtain ⟨_, c₀, b, hb, _, hφ_eq⟩ := hcomp' 1 h1_mem
    have hb_eq : φ 0 = b := by simpa using hφ_eq 0 (mem_ball_self zero_lt_one)
    let a : ℕ → ℝ := fun k ↦ if hk : k ∈ Finset.Icc 1 n then (hcomp' k hk).choose else 0
    refine ⟨a, c₀, b, hb, fun k hk z hz ↦ ?_, hφ_eq⟩
    have ha_k : a k = (hcomp' k hk).choose := by dsimp only [a]; split_ifs; rfl
    obtain ⟨_, bk, _, hψk, hφk⟩ := (hcomp' k hk).choose_spec
    have hbk : bk = b := by
      have h0 := hφk 0 (mem_ball_self zero_lt_one)
      simpa [hb_eq] using h0.symm
    rw [ha_k, ← hbk]
    exact hψk z hz
  · rintro ⟨a, c₀, b, hb, hψ_eq, hφ_eq⟩ k hk
    rw [isSelfAdjoint_ofReal_smul_iff (hc k hk),
      weightedCompDiffOp_isSelfAdjoint_iff hφ (hψ k hk) (hψ_ne k hk) (hD k hk)]
    exact ⟨a k, c₀, b, hb, hψ_eq k hk, hφ_eq⟩

/-! ### 3. Polynomial Submodules $\mathbb{P}_{m-1}(\mathbb{C})$ and Operator Kernels -/

/-- The finite-dimensional submodule $\mathbb{P}_{m-1}(\mathbb{C})$ of `WeightedBergmanHilbert α`
spanned by the analytic monomials `{z^j : j < m}` (equal to `⊥` when `m = 0`). -/
def polySubmodule (α : ℝ) [Fact (-1 < α)] (m : ℕ) : Submodule ℂ (WeightedBergmanHilbert α) :=
  Submodule.span ℂ (monomial α '' Set.Iio m)

/-- Definitional expansion of `polySubmodule`. -/
theorem polySubmodule_def (α : ℝ) [Fact (-1 < α)] (m : ℕ) :
    polySubmodule α m = Submodule.span ℂ (monomial α '' Set.Iio m) := by rfl

/-- At `m = 0`, `polySubmodule α 0` is the zero submodule `⊥`. -/
@[simp]
theorem polySubmodule_zero (α : ℝ) [Fact (-1 < α)] : polySubmodule α 0 = ⊥ := by
  simp [polySubmodule_def]

/-- At `m = 1`, `polySubmodule α 1` is the one-dimensional span of `monomial α 0`. -/
theorem polySubmodule_one (α : ℝ) [Fact (-1 < α)] :
    polySubmodule α 1 = Submodule.span ℂ {monomial α 0} := by
  have hIio : Set.Iio 1 = ({0} : Set ℕ) := by ext k; simp
  rw [polySubmodule_def, hIio, Set.image_singleton]

/-- Taylor-coefficient characterization of `polySubmodule α m`: `f` belongs to `polySubmodule α m`
if and only if `taylorCoeffCLM α k f = 0` for all `k ≥ m`. -/
theorem mem_polySubmodule_iff_taylorCoeffCLM {α : ℝ} [Fact (-1 < α)] {m : ℕ}
    {f : WeightedBergmanHilbert α} :
    f ∈ polySubmodule α m ↔ ∀ k ≥ m, taylorCoeffCLM α k f = 0 := by
  constructor
  · intro hf k hkm
    rw [polySubmodule_def] at hf
    refine Submodule.span_induction (p := fun g _ ↦ taylorCoeffCLM α k g = 0) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨j, hj, rfl⟩
      have hj' : j < m := Set.mem_Iio.mp hj
      rw [taylorCoeffCLM_monomial, ite_eq_right_iff]
      intro hkj; omega
    · exact map_zero _
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro c x _ hx; rw [map_smul, hx, smul_zero]
  · intro hzero
    let g : WeightedBergmanHilbert α := ∑ j ∈ Finset.range m, taylorCoeffCLM α j f • monomial α j
    have hg_mem : g ∈ polySubmodule α m := by
      rw [polySubmodule_def]
      exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j, Set.mem_Iio.mpr (Finset.mem_range.mp hj), rfl⟩)
    have hfg : f = g := ext_of_taylorCoeffCLM_eq fun k ↦ by
      simp only [g, map_sum, map_smul, smul_eq_mul, taylorCoeffCLM_monomial]
      by_cases hkm : k < m
      · rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [Ne.symm hjk]
        · intro hmem; exact absurd (Finset.mem_range.mpr hkm) hmem
      · rw [hzero k (Nat.le_of_not_lt hkm), eq_comm]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjk : k ≠ j := by have := Finset.mem_range.mp hj; omega
        simp [hjk]
    rwa [hfg]

private lemma eq_sum_monomial_of_mem_polySubmodule {α : ℝ} [Fact (-1 < α)] {m : ℕ}
    {f : WeightedBergmanHilbert α} (hf : f ∈ polySubmodule α m) :
    f = ∑ j ∈ Finset.range m, taylorCoeffCLM α j f • monomial α j := by
  have hzero := mem_polySubmodule_iff_taylorCoeffCLM.mp hf
  refine ext_of_taylorCoeffCLM_eq fun k ↦ ?_
  simp only [map_sum, map_smul, smul_eq_mul, taylorCoeffCLM_monomial]
  by_cases hkm : k < m
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hmem; exact absurd (Finset.mem_range.mpr hkm) hmem
  · rw [hzero k (Nat.le_of_not_lt hkm), eq_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : k ≠ j := by have := Finset.mem_range.mp hj; omega
    simp [hjk]

private lemma iteratedDeriv_zero_fun (d : ℕ) (z : ℂ) :
    iteratedDeriv d (fun _ : ℂ ↦ (0 : ℂ)) z = 0 := by
  induction d generalizing z with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ, funext ih, deriv_const]

/-- Iterated-derivative characterization of `polySubmodule α m`: `f ∈ polySubmodule α m` if and only
if `iteratedDeriv m f` vanishes identically on `Metric.ball (0 : ℂ) 1`. -/
theorem mem_polySubmodule_iff_iteratedDeriv {α : ℝ} [Fact (-1 < α)] {m : ℕ}
    {f : WeightedBergmanHilbert α} :
    f ∈ polySubmodule α m ↔ ∀ z ∈ ball (0 : ℂ) 1, iteratedDeriv m f z = 0 := by
  constructor
  · intro hf z hz
    rw [polySubmodule_def] at hf
    refine Submodule.span_induction
      (p := fun (g : WeightedBergmanHilbert α) _ ↦ iteratedDeriv m g z = 0) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨j, hj, rfl⟩
      have heq : Set.EqOn (monomial α j : ℂ → ℂ) (· ^ j) (ball (0 : ℂ) 1) :=
        fun w hw ↦ monomial_apply_of_mem α j hw
      rw [heq.iteratedDeriv_of_isOpen isOpen_ball m hz, iteratedDeriv_pow,
        Nat.descFactorial_eq_zero_iff_lt.mpr (Set.mem_Iio.mp hj), Nat.cast_zero, zero_mul]
    · exact iteratedDeriv_zero_fun m z
    · intro x y _ _ hx hy
      change iteratedDeriv m ((x : ℂ → ℂ) + (y : ℂ → ℂ)) z = 0
      rw [iteratedDeriv_add ((x.analyticAt hz).contDiffAt.of_le le_top)
        ((y.analyticAt hz).contDiffAt.of_le le_top), hx, hy, add_zero]
    · intro c x _ hx
      change iteratedDeriv m (fun w ↦ c * x w) z = 0
      rw [iteratedDeriv_const_mul_field c x, hx, mul_zero]
  · intro hderiv
    rw [mem_polySubmodule_iff_taylorCoeffCLM]
    intro k hkm
    rw [taylorCoeffCLM_apply]
    have hk_eq : k = (k - m) + m := (Nat.sub_add_cancel hkm).symm
    have hev : iteratedDeriv m (f : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (0 : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
      exact hderiv z hz
    rw [hk_eq, iteratedDeriv_eq_iterate, Function.iterate_add_apply, ← iteratedDeriv_eq_iterate,
      ← iteratedDeriv_eq_iterate, hev.iteratedDeriv_eq (k - m), iteratedDeriv_zero_fun, mul_zero]

/-- Polynomial characterization of `polySubmodule α m`: `f ∈ polySubmodule α m` if and only if `f`
agrees on `Metric.ball (0 : ℂ) 1` with `p.eval` for some `p : Polynomial ℂ` of degree strictly less
than `m`. -/
theorem mem_polySubmodule_iff_polynomial {α : ℝ} [Fact (-1 < α)] {m : ℕ}
    {f : WeightedBergmanHilbert α} :
    f ∈ polySubmodule α m ↔
      ∃ p : Polynomial ℂ, p.degree < (m : WithBot ℕ) ∧ ∀ z ∈ ball (0 : ℂ) 1, f z = p.eval z := by
  constructor
  · intro hf
    let p : Polynomial ℂ :=
      ∑ j ∈ Finset.range m, Polynomial.C (taylorCoeffCLM α j f) * Polynomial.X ^ j
    have hdeg : p.degree < (m : WithBot ℕ) :=
      (Polynomial.degree_sum_le (Finset.range m) _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun j hj ↦
          (Polynomial.degree_C_mul_X_pow_le j _).trans_lt
            (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj)))
    refine ⟨p, hdeg, fun z hz ↦ ?_⟩
    conv_lhs => rw [eq_sum_monomial_of_mem_polySubmodule hf]
    rw [sum_weightedBergmanHilbert_apply_local, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [WeightedBergmanHilbert.smul_apply, monomial_apply_of_mem α j hz]
  · rintro ⟨p, hdeg, hfeq⟩
    rcases eq_or_ne p 0 with rfl | hp0
    · have hf0 : f = 0 := WeightedBergmanHilbert.ext fun z hz ↦ by simp [hfeq z hz]
      rw [hf0]; exact Submodule.zero_mem _
    · have hndeg : p.natDegree < m := by
        rw [Polynomial.degree_eq_natDegree hp0] at hdeg
        exact WithBot.coe_lt_coe.mp hdeg
      let g : WeightedBergmanHilbert α := ∑ j ∈ Finset.range m, p.coeff j • monomial α j
      have hg_mem : g ∈ polySubmodule α m := by
        rw [polySubmodule_def]
        exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨j, Set.mem_Iio.mpr (Finset.mem_range.mp hj), rfl⟩)
      have hfg : f = g := WeightedBergmanHilbert.ext fun z hz ↦ by
        rw [hfeq z hz, Polynomial.eval_eq_sum_range' hndeg, sum_weightedBergmanHilbert_apply_local]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [WeightedBergmanHilbert.smul_apply, monomial_apply_of_mem α j hz]
      rwa [hfg]

private lemma weightedBergmanConj_mem_polySubmodule {α : ℝ} [Fact (-1 < α)] {μ η : ℂ}
    (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) {m : ℕ} {f : WeightedBergmanHilbert α}
    (hf : f ∈ polySubmodule α m) :
    weightedBergmanConj α μ η hμ hη f ∈ polySubmodule α m := by
  rw [polySubmodule_def] at hf ⊢
  refine Submodule.span_induction
    (p := fun g _ ↦ weightedBergmanConj α μ η hμ hη g ∈
      Submodule.span ℂ (monomial α '' Set.Iio m)) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨j, hj, rfl⟩
    rw [weightedBergmanConj_monomial]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hx

/-- Invariance of `polySubmodule α m` under the antiunitary conjugation `weightedBergmanConj`. -/
@[simp]
theorem weightedBergmanConj_mem_polySubmodule_iff {α : ℝ} [Fact (-1 < α)] (μ η : ℂ)
    (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) (m : ℕ) (f : WeightedBergmanHilbert α) :
    weightedBergmanConj α μ η hμ hη f ∈ polySubmodule α m ↔ f ∈ polySubmodule α m := by
  refine ⟨fun hf ↦ ?_, weightedBergmanConj_mem_polySubmodule hμ hη⟩
  have h := weightedBergmanConj_mem_polySubmodule hμ hη hf
  rwa [(isConjugation_weightedBergmanConj α μ η hμ hη).apply_apply f] at h

/-- Predicate asserting that `φ : ℂ → ℂ` is not constant on the open unit disc
`Metric.ball (0 : ℂ) 1`. -/
def IsNonConstantOnDisk (φ : ℂ → ℂ) : Prop :=
  ¬ ∃ b : ℂ, ∀ z ∈ ball (0 : ℂ) 1, φ z = b

/-- Definitional expansion of `IsNonConstantOnDisk`. -/
theorem isNonConstantOnDisk_def (φ : ℂ → ℂ) :
    IsNonConstantOnDisk φ = ¬ ∃ b : ℂ, ∀ z ∈ ball (0 : ℂ) 1, φ z = b := by rfl

/-- Characterization of `IsNonConstantOnDisk`. -/
@[simp, grind =]
theorem isNonConstantOnDisk_iff {φ : ℂ → ℂ} :
    IsNonConstantOnDisk φ ↔ ¬ ∃ b : ℂ, ∀ z ∈ ball (0 : ℂ) 1, φ z = b := by rfl

private lemma analyticOnNhd_iteratedDeriv_local (n : ℕ) {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (iteratedDeriv n f) U := by
  induction n generalizing f with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ']; exact ih fun z hz ↦ (hf z hz).deriv

-- Corollary 3.1 unconditional kernel formula (`\label{cor-3.1}`, lines 684--705)
/-- Unconditional kernel formula for a bounded weighted composition-differentiation operator
$D_{n,\psi,\phi}$ (`n : ℕ`): whenever `φ` is a non-constant analytic self-map of
`Metric.ball (0 : ℂ) 1` and `ψ` is analytic and not identically zero on `Metric.ball (0 : ℂ) 1`,
`LinearMap.ker (weightedCompDiffOp hD).toLinearMap = polySubmodule α n`. -/
theorem ker_weightedCompDiffOp_eq_polySubmodule {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {ψ φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) (hφ_nc : IsNonConstantOnDisk φ)
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1)) (hψ_ne : ∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0)
    (hD : IsBoundedWeightedCompDiff α n ψ φ) :
    LinearMap.ker (weightedCompDiffOp hD).toLinearMap = polySubmodule α n := by
  apply le_antisymm
  · intro f hf
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf
    let F : ℂ → ℂ := iteratedDeriv n f
    have hF_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) :=
      analyticOnNhd_iteratedDeriv_local n f.analyticOnNhd
    have hψ_an : AnalyticOnNhd ℂ ψ (ball (0 : ℂ) 1) := hψ.analyticOnNhd isOpen_ball
    have hφ_an : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) := hφ.differentiableOn.analyticOnNhd isOpen_ball
    have hcomp_an : AnalyticOnNhd ℂ (fun z ↦ F (φ z)) (ball (0 : ℂ) 1) :=
      fun z hz ↦ (hF_an (φ z) (hφ.mapsTo hz)).comp (hφ_an z hz)
    have hprod_zero : ∀ z ∈ ball (0 : ℂ) 1, ψ z • F (φ z) = 0 := fun z hz ↦ by
      have h0 := congrArg (fun g : WeightedBergmanHilbert α ↦ g z) hf
      simpa [F, smul_eq_mul, weightedCompDiffOp_apply_of_mem hD f hz] using h0
    have hFφ_zero : ∀ z ∈ ball (0 : ℂ) 1, F (φ z) = 0 := by
      rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_smul_eq_zero hψ_an hcomp_an hprod_zero
          (convex_ball (0 : ℂ) 1).isPreconnected with hψ0 | hFφ0
      · obtain ⟨z₀, hz₀, hz₀_ne⟩ := hψ_ne
        exact absurd (hψ0 z₀ hz₀) hz₀_ne
      · exact hFφ0
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hfreq_φ : ∃ᶠ z in 𝓝 (0 : ℂ), φ z ≠ φ 0 := by
      by_contra hnot
      rw [Filter.not_frequently] at hnot
      have hsub_an : AnalyticOnNhd ℂ (fun z ↦ φ z - φ 0) (ball (0 : ℂ) 1) :=
        hφ_an.sub analyticOnNhd_const
      have hev_sub : (fun z ↦ φ z - φ 0) =ᶠ[𝓝 (0 : ℂ)] 0 :=
        hnot.mono fun z hz ↦ sub_eq_zero.mpr (Classical.not_not.mp hz)
      have hall := hsub_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected h0 hev_sub
      exact isNonConstantOnDisk_iff.mp hφ_nc ⟨φ 0, fun z hz ↦ sub_eq_zero.mp (hall hz)⟩
    have hfreq_F : ∃ᶠ w in 𝓝[≠] (φ 0), F w = 0 := by
      rw [Filter.frequently_iff]
      intro V hV
      rw [mem_nhdsWithin] at hV
      obtain ⟨U, hU_open, hφ0_U, hUV⟩ := hV
      have hφ_cont0 := hφ.differentiableOn.continuousOn.continuousAt (isOpen_ball.mem_nhds h0)
      have hpre : φ ⁻¹' U ∩ ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) :=
        Filter.inter_mem (hφ_cont0.preimage_mem_nhds (hU_open.mem_nhds hφ0_U))
          (isOpen_ball.mem_nhds h0)
      obtain ⟨z, ⟨hzU, hzB⟩, hz_ne⟩ := Filter.frequently_iff.mp hfreq_φ hpre
      exact ⟨φ z, hUV ⟨hzU, hz_ne⟩, hFφ_zero z hzB⟩
    have hF_zero := hF_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected (hφ.mapsTo h0) hfreq_F
    exact mem_polySubmodule_iff_iteratedDeriv.mpr fun z hz ↦ hF_zero hz
  · intro f hf
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hderiv := mem_polySubmodule_iff_iteratedDeriv.mp hf
    refine WeightedBergmanHilbert.ext fun z hz ↦ ?_
    rw [weightedCompDiffOp_apply_of_mem hD f hz, weightedCompDiffFun_apply,
      hderiv (φ z) (hφ.mapsTo hz), mul_zero, WeightedBergmanHilbert.zero_apply]

/-- Adjoint kernel symmetry on `polySubmodule α m`: if `T` is $C$-symmetric with respect to
`weightedBergmanConj α μ η hμ hη` and `LinearMap.ker T.toLinearMap = polySubmodule α m`, then
`LinearMap.ker T.adjoint.toLinearMap = polySubmodule α m`. -/
theorem ker_adjoint_eq_polySubmodule_of_ker_eq {α : ℝ} [Fact (-1 < α)] {μ η : ℂ}
    (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) {m : ℕ}
    {T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α}
    (hCS : ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη) T)
    (hker : LinearMap.ker T.toLinearMap = polySubmodule α m) :
    LinearMap.ker T.adjoint.toLinearMap = polySubmodule α m := by
  let C := weightedBergmanConj α μ η hμ hη
  have hC := isConjugation_weightedBergmanConj α μ η hμ hη
  ext f
  have hmem := hCS.mem_ker_iff hC (C f)
  rw [hC.apply_apply f, hker, weightedBergmanConj_mem_polySubmodule_iff] at hmem
  exact hmem.symm

-- Corollary 3.1 (`\label{cor-3.1}`, `main.tex`, lines 672--722)
/-- Kernel and adjoint-kernel characterization for a bounded $\mathcal{C}_{\mu,\eta}$-symmetric
weighted composition-differentiation operator $D_{n,\psi,\phi}$ with non-constant analytic self-map
`φ` and nonzero analytic weight `ψ`: both `LinearMap.ker (weightedCompDiffOp hD).toLinearMap` and
`LinearMap.ker (weightedCompDiffOp hD).adjoint.toLinearMap` equal `polySubmodule α n`. -/
theorem ker_weightedCompDiffOp_and_adjoint_eq_polySubmodule {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {ψ φ : ℂ → ℂ} {μ η : ℂ} (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1)
    (hφ : IsAnalyticSelfMap φ) (hφ_nc : IsNonConstantOnDisk φ)
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1)) (hψ_ne : ∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0)
    (hD : IsBoundedWeightedCompDiff α n ψ φ)
    (hCS : ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
      (weightedCompDiffOp hD)) :
    LinearMap.ker (weightedCompDiffOp hD).toLinearMap = polySubmodule α n ∧
      LinearMap.ker (weightedCompDiffOp hD).adjoint.toLinearMap = polySubmodule α n := by
  have hker := ker_weightedCompDiffOp_eq_polySubmodule hφ hφ_nc hψ hψ_ne hD
  exact ⟨hker, ker_adjoint_eq_polySubmodule_of_ker_eq hμ hη hCS hker⟩

-- Corollary 3.2 (`\label{cor-3.2}`, `main.tex`, lines 676--678)
/-- Order-one specialization: for a bounded $\mathcal{C}_{\mu,\eta}$-symmetric operator
$D_{1,\psi,\phi}$ with non-constant analytic self-map `φ` and nonzero analytic weight `ψ`, both
`LinearMap.ker (weightedCompDiffOp hD).toLinearMap` and
`LinearMap.ker (weightedCompDiffOp hD).adjoint.toLinearMap` equal the one-dimensional
constant-function submodule `Submodule.span ℂ {monomial α 0}`. -/
theorem ker_weightedCompDiffOp_one_and_adjoint_eq_span_const {α : ℝ} [Fact (-1 < α)]
    {ψ φ : ℂ → ℂ} {μ η : ℂ} (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1)
    (hφ : IsAnalyticSelfMap φ) (hφ_nc : IsNonConstantOnDisk φ)
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1)) (hψ_ne : ∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0)
    (hD : IsBoundedWeightedCompDiff α 1 ψ φ)
    (hCS : ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
      (weightedCompDiffOp hD)) :
    LinearMap.ker (weightedCompDiffOp hD).toLinearMap = Submodule.span ℂ {monomial α 0} ∧
      LinearMap.ker (weightedCompDiffOp hD).adjoint.toLinearMap =
        Submodule.span ℂ {monomial α 0} := by
  rw [← polySubmodule_one α]
  exact ker_weightedCompDiffOp_and_adjoint_eq_polySubmodule hμ hη hφ hφ_nc hψ hψ_ne hD hCS

/-- Minimal active differentiation order $m = \min\{k \in \{1,\dots,n\} : c_k \neq 0\}$ of a
generalized weighted composition-differentiation sum (taking value `0` if all `c_k = 0`). -/
def minNonzeroOrder (n : ℕ) (c : ℕ → ℂ) : ℕ :=
  sInf {k : ℕ | k ∈ Finset.Icc 1 n ∧ c k ≠ 0}

/-- Definitional expansion of `minNonzeroOrder`. -/
theorem minNonzeroOrder_def (n : ℕ) (c : ℕ → ℂ) :
    minNonzeroOrder n c = sInf {k : ℕ | k ∈ Finset.Icc 1 n ∧ c k ≠ 0} := by rfl

/-- When at least one coefficient `c k` (`1 ≤ k ≤ n`) is nonzero, `minNonzeroOrder n c` lies in
`Finset.Icc 1 n` and satisfies `c (minNonzeroOrder n c) ≠ 0`. -/
theorem minNonzeroOrder_mem {n : ℕ} {c : ℕ → ℂ} (hc : ∃ k ∈ Finset.Icc 1 n, c k ≠ 0) :
    minNonzeroOrder n c ∈ Finset.Icc 1 n ∧ c (minNonzeroOrder n c) ≠ 0 := by
  have hne : {k : ℕ | k ∈ Finset.Icc 1 n ∧ c k ≠ 0}.Nonempty :=
    let ⟨k, hk1, hk2⟩ := hc; ⟨k, hk1, hk2⟩
  rw [minNonzeroOrder_def]
  exact Nat.sInf_mem hne

/-- Every index `k ∈ Finset.Icc 1 n` strictly below `minNonzeroOrder n c` has `c k = 0`. -/
theorem c_eq_zero_of_lt_minNonzeroOrder {n : ℕ} {c : ℕ → ℂ} {k : ℕ}
    (hk : k ∈ Finset.Icc 1 n) (hlt : k < minNonzeroOrder n c) : c k = 0 := by
  by_contra hck
  have hle : minNonzeroOrder n c ≤ k := by
    rw [minNonzeroOrder_def]
    exact Nat.sInf_le ⟨hk, hck⟩
  omega

-- Theorem 3.1 forward inclusion (`\label{thm-3.1}`, lines 641--648)
/-- Unconditional polynomial inclusion
`polySubmodule α (minNonzeroOrder n c) ≤ LinearMap.ker (genWeightedCompDiffOp hL).toLinearMap` for
any bounded generalized weighted composition-differentiation operator with analytic self-map `φ`. -/
theorem polySubmodule_le_ker_genWeightedCompDiffOp {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {c : ℕ → ℂ} {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    (hL : IsBoundedGenWeightedCompDiff α n c ψ φ) :
    polySubmodule α (minNonzeroOrder n c) ≤
      LinearMap.ker (genWeightedCompDiffOp hL).toLinearMap := by
  by_cases hc : ∃ k ∈ Finset.Icc 1 n, c k ≠ 0
  · intro f hf
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    refine WeightedBergmanHilbert.ext fun z hz ↦ ?_
    rw [genWeightedCompDiffOp_apply_of_mem hL f hz, genWeightedCompDiffFun_apply,
      WeightedBergmanHilbert.zero_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rcases lt_or_ge k (minNonzeroOrder n c) with hlt | hge
    · rw [c_eq_zero_of_lt_minNonzeroOrder hk hlt, zero_mul]
    · have hf_k : f ∈ polySubmodule α k := by
        rw [polySubmodule_def] at hf ⊢
        exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hge)) hf
      rw [weightedCompDiffFun_apply,
        mem_polySubmodule_iff_iteratedDeriv.mp hf_k (φ z) (hφ.mapsTo hz), mul_zero, mul_zero]
  · have hemp : {k : ℕ | k ∈ Finset.Icc 1 n ∧ c k ≠ 0} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hk, hck⟩; exact hc ⟨k, hk, hck⟩
    rw [minNonzeroOrder_def, hemp, Nat.sInf_empty, polySubmodule_zero]
    exact bot_le

private lemma genWeightedCompDiffOp_monomial_eq {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {c a : ℕ → ℂ} {c₀ : ℂ} {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (hL : IsBoundedGenWeightedCompDiff α n c ψ φ)
    (hψ : ∀ k ∈ Finset.Icc 1 n, ∀ z ∈ ball (0 : ℂ) 1, ψ k z = a k * z ^ k)
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = c₀ * z) (j : ℕ) :
    genWeightedCompDiffOp hL (monomial α j) =
      (∑ k ∈ Finset.Icc 1 (min n j),
        c k * a k * (Nat.descFactorial j k : ℂ) * c₀ ^ (j - k)) • monomial α j := by
  refine WeightedBergmanHilbert.ext fun z hz ↦ ?_
  rw [genWeightedCompDiffOp_apply_of_mem hL _ hz, genWeightedCompDiffFun_apply,
    WeightedBergmanHilbert.smul_apply, monomial_apply_of_mem α j hz, Finset.sum_mul]
  have hsub : Finset.Icc 1 (min n j) ⊆ Finset.Icc 1 n :=
    Finset.Icc_subset_Icc_right (min_le_left n j)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ∈ Finset.Icc 1 n := hsub hk
    have hkj : k ≤ j := (Finset.mem_Icc.mp hk).2.trans (min_le_right n j)
    have heq_mon : Set.EqOn (monomial α j : ℂ → ℂ) (· ^ j) (ball (0 : ℂ) 1) :=
      fun w hw ↦ monomial_apply_of_mem α j hw
    rw [weightedCompDiffFun_apply, hψ k hkn z hz,
      heq_mon.iteratedDeriv_of_isOpen isOpen_ball k (hφ.mapsTo hz), iteratedDeriv_pow,
      hφ_eq z hz, mul_pow]
    have hpow : z ^ k * z ^ (j - k) = z ^ j := by rw [← pow_add, Nat.add_sub_of_le hkj]
    linear_combination (c k * a k * (Nat.descFactorial j k : ℂ) * c₀ ^ (j - k)) * hpow
  · intro k hkn hk_not
    have hjk : j < k := by
      have h1 := (Finset.mem_Icc.mp hkn).1
      by_contra hle
      exact hk_not (Finset.mem_Icc.mpr
        ⟨h1, le_min (Finset.mem_Icc.mp hkn).2 (Nat.le_of_not_lt hle)⟩)
    have heq_mon : Set.EqOn (monomial α j : ℂ → ℂ) (· ^ j) (ball (0 : ℂ) 1) :=
      fun w hw ↦ monomial_apply_of_mem α j hw
    rw [weightedCompDiffFun_apply,
      heq_mon.iteratedDeriv_of_isOpen isOpen_ball k (hφ.mapsTo hz), iteratedDeriv_pow,
      Nat.descFactorial_eq_zero_iff_lt.mpr hjk, Nat.cast_zero, zero_mul, mul_zero, mul_zero]

private lemma adjoint_diagonal_on_monomial {α : ℝ} [Fact (-1 < α)]
    {T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α} {eig : ℕ → ℂ}
    (hT : ∀ j : ℕ, T (monomial α j) = eig j • monomial α j) (j : ℕ) :
    T.adjoint (monomial α j) = star (eig j) • monomial α j := by
  let L₁ : WeightedBergmanHilbert α →L[ℂ] ℂ := innerSL ℂ (T.adjoint (monomial α j))
  let L₂ : WeightedBergmanHilbert α →L[ℂ] ℂ := innerSL ℂ (star (eig j) • monomial α j)
  have hEq : L₁ = L₂ := eq_of_eq_on_monomial fun i ↦ by
    simp only [L₁, L₂, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left, hT i,
      inner_smul_right, inner_smul_left, inner_monomial_monomial]
    split_ifs with hji
    · subst hji; rw [← Complex.star_def, star_star]
    · simp
  exact ext_inner_right ℂ fun f ↦ congrArg (fun L ↦ L f) hEq

private lemma taylorCoeffCLM_diagonal {α : ℝ} [Fact (-1 < α)]
    {S : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α} {μ : ℕ → ℂ}
    (hS_adj : ∀ j : ℕ, S.adjoint (monomial α j) = star (μ j) • monomial α j)
    (f : WeightedBergmanHilbert α) (j : ℕ) :
    taylorCoeffCLM α j (S f) = μ j * taylorCoeffCLM α j f := by
  have hα : -1 < α := Fact.out
  have hpos : 0 < (j.factorial : ℝ) / pochhammerWeight α j :=
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos j)) (pochhammerWeight_pos hα j)
  have hc_ne : (((j.factorial : ℝ) / pochhammerWeight α j : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  have hin : ⟪monomial α j, S f⟫_ℂ =
      μ j * ((((j.factorial : ℝ) / pochhammerWeight α j : ℝ) : ℂ) * taylorCoeffCLM α j f) := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hS_adj j, inner_smul_left, ← Complex.star_def,
      star_star, inner_monomial_eq_taylorCoeffCLM]
  rw [inner_monomial_eq_taylorCoeffCLM] at hin
  exact mul_left_cancel₀ hc_ne (by linear_combination hin)

private lemma ker_eq_polySubmodule_of_diagonal {α : ℝ} [Fact (-1 < α)]
    {S : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α} {μ : ℕ → ℂ} {m : ℕ}
    (hS_adj : ∀ j : ℕ, S.adjoint (monomial α j) = star (μ j) • monomial α j)
    (hzero_lt : ∀ j < m, μ j = 0) (hne_ge : ∀ j ≥ m, μ j ≠ 0) :
    LinearMap.ker S.toLinearMap = polySubmodule α m := by
  ext f
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mem_polySubmodule_iff_taylorCoeffCLM]
  constructor
  · intro hSf j hjm
    have ht := taylorCoeffCLM_diagonal hS_adj f j
    rw [hSf, map_zero, eq_comm, mul_eq_zero] at ht
    exact ht.resolve_left (hne_ge j hjm)
  · intro hf
    refine ext_of_taylorCoeffCLM_eq fun j ↦ ?_
    rw [taylorCoeffCLM_diagonal hS_adj f j, map_zero]
    rcases lt_or_ge j m with hlt | hge
    · rw [hzero_lt j hlt, zero_mul]
    · rw [hf j hge, mul_zero]

-- Theorem 3.1 sharp characterization (`\label{thm-3.1}`, lines 621--670)
/-- Sharp kernel and adjoint-kernel characterization for a bounded generalized weighted
composition-differentiation operator $L_{n,\psi,\phi}$ with canonical origin-fixing symbols
$\psi_k(z) = a_k z^k$ (`1 ≤ k ≤ n`) and $\phi(z) = c_0 z$: both
`LinearMap.ker (genWeightedCompDiffOp hL).toLinearMap` and
`LinearMap.ker (genWeightedCompDiffOp hL).adjoint.toLinearMap` equal
`polySubmodule α (minNonzeroOrder n c)` if and only if for every `j ≥ minNonzeroOrder n c`, the
$j$-th monomial eigenvalue $\sum_{k=1}^{\min(n,j)} c_k a_k j^{\underline{k}} c_0^{j-k}$ is
nonzero. -/
theorem ker_genWeightedCompDiffOp_monomial_symbol_iff {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {c a : ℕ → ℂ} {c₀ : ℂ} {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ)
    (hL : IsBoundedGenWeightedCompDiff α n c ψ φ)
    (hψ : ∀ k ∈ Finset.Icc 1 n, ∀ z ∈ ball (0 : ℂ) 1, ψ k z = a k * z ^ k)
    (hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = c₀ * z) :
    (LinearMap.ker (genWeightedCompDiffOp hL).toLinearMap =
        polySubmodule α (minNonzeroOrder n c) ∧
      LinearMap.ker (genWeightedCompDiffOp hL).adjoint.toLinearMap =
        polySubmodule α (minNonzeroOrder n c)) ↔
      ∀ j ≥ minNonzeroOrder n c,
        ∑ k ∈ Finset.Icc 1 (min n j),
          c k * a k * (Nat.descFactorial j k : ℂ) * c₀ ^ (j - k) ≠ 0 := by
  let L := genWeightedCompDiffOp hL
  let m := minNonzeroOrder n c
  let eig : ℕ → ℂ := fun j ↦
    ∑ k ∈ Finset.Icc 1 (min n j), c k * a k * (Nat.descFactorial j k : ℂ) * c₀ ^ (j - k)
  have hL_mon : ∀ j : ℕ, L (monomial α j) = eig j • monomial α j :=
    genWeightedCompDiffOp_monomial_eq hφ hL hψ hφ_eq
  have hLadj_mon : ∀ j : ℕ, L.adjoint (monomial α j) = star (eig j) • monomial α j :=
    adjoint_diagonal_on_monomial hL_mon
  have hadj_adj : ∀ j : ℕ, L.adjoint.adjoint (monomial α j) = star (star (eig j)) • monomial α j :=
    fun j ↦ by rw [ContinuousLinearMap.adjoint_adjoint, star_star]; exact hL_mon j
  have heig_lt : ∀ j < m, eig j = 0 := fun j hj ↦ by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k ∈ Finset.Icc 1 n := Finset.Icc_subset_Icc_right (min_le_left n j) hk
    have hkm : k < m := lt_of_le_of_lt ((Finset.mem_Icc.mp hk).2.trans (min_le_right n j)) hj
    rw [c_eq_zero_of_lt_minNonzeroOrder hkn hkm, zero_mul, zero_mul, zero_mul]
  constructor
  · rintro ⟨hker, _⟩ j hjm heig0
    change eig j = 0 at heig0
    have hmem : monomial α j ∈ LinearMap.ker L.toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hL_mon j, heig0, zero_smul]
    rw [hker, mem_polySubmodule_iff_taylorCoeffCLM] at hmem
    have h1 := hmem j hjm
    rw [taylorCoeffCLM_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1
    exact one_ne_zero h1
  · intro hne
    exact ⟨ker_eq_polySubmodule_of_diagonal hLadj_mon heig_lt hne,
      ker_eq_polySubmodule_of_diagonal hadj_adj (fun j hj ↦ by simp [heig_lt j hj])
        (fun j hj ↦ star_ne_zero.mpr (hne j hj))⟩

/-! ### 4. Non-Degenerate Intended-Domain Witness (`n = 2`, `b = 1/4`, `c₀ = 1/4`) -/

/-- Concrete non-degenerate multi-term witness (`n = 2`, `b = 1/4`, `c₀ = 1/4`, `c = 1`, `a = 1`)
inhabiting `IsBoundedGenWeightedCompDiff`, `IsAnalyticSelfMap`, `IsNonConstantOnDisk` (with
`φ 0 ≠ 0`), and `IsSelfAdjoint` on `WeightedBergmanHilbert α` for every `-1 < α`. -/
theorem exists_nondegenerate_selfAdjoint_genWeightedCompDiffOp (α : ℝ) [Fact (-1 < α)] :
    ∃ (ψ : ℕ → ℂ → ℂ) (φ : ℂ → ℂ)
      (hL : IsBoundedGenWeightedCompDiff α 2 (fun _ ↦ (1 : ℂ)) ψ φ),
      IsAnalyticSelfMap φ ∧ IsNonConstantOnDisk φ ∧ φ 0 ≠ 0 ∧
      (∀ k ∈ Finset.Icc 1 2, DifferentiableOn ℂ (ψ k) (ball (0 : ℂ) 1) ∧
        ∃ z ∈ ball (0 : ℂ) 1, ψ k z ≠ 0) ∧
      IsSelfAdjoint (genWeightedCompDiffOp hL) ∧
      genWeightedCompDiffOp hL ≠ 0 := by
  have hα : -1 < α := Fact.out
  let b : ℂ := 1 / 4
  have hb : b ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num [b]
  have hb_norm : ‖b‖ = 1 / 4 := by norm_num [b]
  let φ : ℂ → ℂ := fun z ↦ b + ((1 / 4 : ℝ) : ℂ) * z / (1 - star b * z)
  let ψ : ℕ → ℂ → ℂ := fun k z ↦
    ((1 : ℝ) : ℂ) * z ^ k / (1 - star b * z) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ)
  have hden_ge : ∀ z ∈ ball (0 : ℂ) 1, (3 / 4 : ℝ) ≤ ‖1 - star b * z‖ := fun z hz ↦ by
    have h := Complex.norm_one_sub_star_mul_ge (z := b) le_rfl (mem_ball_zero_iff.mp hz)
    linarith [hb_norm]
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
    (differentiableOn_const b).add
      (((differentiableOn_const _).mul differentiableOn_id).div
        ((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul (star b)))
        fun z hz ↦ one_sub_ne_zero_of_norm_lt_one
          (norm_mul_lt_one_of_mem_ball (by simpa using hb) hz))
  have hφ_closed : Set.MapsTo φ (ball (0 : ℂ) 1) (closedBall (0 : ℂ) (7 / 12)) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    have hge := hden_ge z hz
    have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    have hdiv_le : ‖((1 / 4 : ℝ) : ℂ) * z / (1 - star b * z)‖ ≤ 1 / 3 := by
      rw [norm_div, norm_mul, show ‖((1 / 4 : ℝ) : ℂ)‖ = 1 / 4 by norm_num]
      calc (1 / 4 : ℝ) * ‖z‖ / ‖1 - star b * z‖
          ≤ (1 / 4 : ℝ) * 1 / (3 / 4) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul (by linarith) (inv_anti₀ (by norm_num) hge)
              (inv_nonneg.mpr (norm_nonneg _)) (by norm_num)
        _ = 1 / 3 := by norm_num
    calc ‖φ z‖ ≤ ‖b‖ + ‖((1 / 4 : ℝ) : ℂ) * z / (1 - star b * z)‖ := norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 3 := add_le_add (le_of_eq hb_norm) hdiv_le
      _ = 7 / 12 := by norm_num
  have hφ_self : IsAnalyticSelfMap φ :=
    isAnalyticSelfMap_iff.mpr ⟨hφ_diff, hφ_closed.mono_right (closedBall_subset_ball (by norm_num))⟩
  have hφ0_ne : φ 0 ≠ 0 := by norm_num [φ, b]
  have hφ_nc : IsNonConstantOnDisk φ := by
    rw [isNonConstantOnDisk_iff]
    rintro ⟨c_const, hc_const⟩
    have h0 := hc_const 0 (mem_ball_self zero_lt_one)
    have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have heq01 : φ 0 = φ (1 / 2) := h0.trans (hc_const (1 / 2) hhalf).symm
    norm_num [φ, b] at heq01
  have hψ_diff : ∀ k ∈ Finset.Icc 1 2, DifferentiableOn ℂ (ψ k) (ball (0 : ℂ) 1) := fun k _ ↦ by
    have hp_ne : (pochhammerWeight α k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pochhammerWeight_pos hα k).ne'
    refine (((derivReproducingKernel α k b hb).differentiableOn).const_mul
      (pochhammerWeight α k : ℂ)⁻¹).congr fun z hz ↦ ?_
    rw [derivReproducingKernel_apply_of_mem α k b hb hz]
    dsimp only [ψ]; push_cast; field_simp [hp_ne]
  have hψ_bdd : ∀ k ∈ Finset.Icc 1 2, ∃ M ≥ 0, ∀ z ∈ ball (0 : ℂ) 1, ‖ψ k z‖ ≤ M := fun k _ ↦ by
    let s : ℝ := (k : ℝ) + α + 2
    have hs_nonneg : 0 ≤ s := by dsimp only [s]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    refine ⟨((3 / 4 : ℝ) ^ s)⁻¹, by positivity, fun z hz ↦ ?_⟩
    have hge := hden_ge z hz
    have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    rw [show ψ k z = z ^ k / (1 - star b * z) ^ ((s : ℝ) : ℂ) by simp [ψ, s],
      norm_div, norm_pow,
      Complex.norm_cpow_of_ne_zero (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hge)),
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one, div_eq_mul_inv]
    calc ‖z‖ ^ k * (‖1 - star b * z‖ ^ s)⁻¹
        ≤ 1 * ((3 / 4 : ℝ) ^ s)⁻¹ :=
          mul_le_mul (pow_le_one₀ (norm_nonneg z) hz1)
            (inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) s)
              (Real.rpow_le_rpow (by norm_num) hge hs_nonneg))
            (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) s)) zero_le_one
      _ = ((3 / 4 : ℝ) ^ s)⁻¹ := one_mul _
  have hL : IsBoundedGenWeightedCompDiff α 2 (fun _ ↦ ((1 : ℝ) : ℂ)) ψ φ :=
    isBoundedGenWeightedCompDiff_of_mapsTo_closedBall 2 (fun _ ↦ ((1 : ℝ) : ℂ)) hψ_diff hψ_bdd
      hφ_diff ⟨7 / 12, by norm_num, by norm_num, hφ_closed⟩
  have hSA : IsSelfAdjoint (genWeightedCompDiffOp hL) :=
    genWeightedCompDiffOp_isSelfAdjoint_of_symbol (c := fun _ ↦ 1) (a := fun _ ↦ 1) (c₀ := 1 / 4)
      hb hφ_self hL (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hψ_nz : ∀ k ∈ Finset.Icc 1 2, ∃ z ∈ ball (0 : ℂ) 1, ψ k z ≠ 0 := fun k _ ↦
    ⟨1 / 2, hhalf, div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero k (by norm_num)))
      (one_sub_cpow_ne_zero (norm_mul_lt_one_of_mem_ball (by simpa using hb) hhalf) _)⟩
  have hL_ne : genWeightedCompDiffOp hL ≠ 0 := by
    intro hzero
    have hpt := congrArg (fun f : WeightedBergmanHilbert α ↦ f (1 / 2))
      (congrArg (fun T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α ↦
        T (monomial α 1)) hzero)
    have heq_mon : Set.EqOn (monomial α 1 : ℂ → ℂ) (· ^ 1) (ball (0 : ℂ) 1) :=
      fun w hw ↦ monomial_apply_of_mem α 1 hw
    have hd1 : iteratedDeriv 1 (monomial α 1) (φ (1 / 2)) = 1 := by
      rw [heq_mon.iteratedDeriv_of_isOpen isOpen_ball 1 (hφ_self.mapsTo hhalf), iteratedDeriv_pow]
      simp
    have hd2 : iteratedDeriv 2 (monomial α 1) (φ (1 / 2)) = 0 := by
      rw [heq_mon.iteratedDeriv_of_isOpen isOpen_ball 2 (hφ_self.mapsTo hhalf), iteratedDeriv_pow]
      simp
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [genWeightedCompDiffOp_apply_of_mem hL _ hhalf, genWeightedCompDiffFun_apply, hIcc,
      Finset.sum_pair (by decide), weightedCompDiffFun_apply, weightedCompDiffFun_apply, hd1, hd2,
      zero_apply, WeightedBergmanHilbert.zero_apply] at hpt
    simp only [Complex.ofReal_one, one_mul, mul_one, mul_zero, add_zero] at hpt
    have hψ1_nz : ψ 1 (1 / 2) ≠ 0 :=
      div_ne_zero (by norm_num)
        (one_sub_cpow_ne_zero (norm_mul_lt_one_of_mem_ball (by simpa using hb) hhalf) _)
    exact hψ1_nz hpt
  have hL' : IsBoundedGenWeightedCompDiff α 2 (fun _ ↦ (1 : ℂ)) ψ φ := by simpa using hL
  refine ⟨ψ, φ, hL', hφ_self, hφ_nc, hφ0_ne, fun k hk ↦ ⟨hψ_diff k hk, hψ_nz k hk⟩, ?_, ?_⟩
  · convert hSA using 2
  · convert hL_ne using 2

end
end

end Papers.arxiv_2308_13197
