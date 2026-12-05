module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Huo-Jun Ruan, "Box dimension of
   generalized affine fractal interpolation functions (II)", arXiv:2308.07786 (v2),
   https://arxiv.org/abs/2308.07786, DOI: https://doi.org/10.4171/jfg/165. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07786.Defs
public import Papers.arxiv_2308_07786.FIFExistence
public import Papers.arxiv_2308_07786.SumFuncDim
public import Papers.arxiv_2308_07786.MatrixBoxDim
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Papers.arxiv_2308_07786.BoxDimOsc
import Papers.arxiv_2308_07786.MatrixMonotonicity
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Applications: Classical Weierstrass Functions and Generalized Weierstrass-Type FIF

This module formalizes both applications in Section 6.1 of Jiang and Ruan (`arXiv:2308.07786v2`):

1. **Classical Weierstrass function**: for an integer $N \ge 2$ and $1 / N < \lambda < 1$,
   the Weierstrass function $W_{N, \lambda}(x) = \sum_{k=0}^\infty \lambda^k \cos(2\pi N^k x)$
   agrees on $[0, 1]$ with a generalized affine FIF having constant scaling $\lambda$ and
   zero-sum forcing, so its graph has box dimension $2 + \log \lambda / \log N$ by Corollary 5.6
   (`cor:3-8`).
2. **Generalized Weierstrass-type FIF with non-constant positive scaling functions (`exam-1`)**:
   - Disproof of the literal endpoint typo $y_0 = y_2 = 2$, $y_1 = y_3 = 1/2$ violating the
     join-up conditions.
   - Verification of the repaired system ($y_0 = y_3 = 2$, $y_1 = y_2 = 1/2$), its sum function
     $\gamma(x) = 3/2 + \sin(2\pi x)/4$, bounds $\gamma_* = 5/4$, $\gamma^* = 7/4$, Lipschitz
     bound $\mathrm{Var}(\gamma, [0, 1]) \le \pi/2$, uniform bound $M_f \le 4$, certified lower
     bound $O_6(f, [0, 1]) > 8\pi$, infinite total variation $\mathrm{Var}(f, [0, 1]) = \infty$,
     exact level-$1$ vertical scaling matrices $\overline{M}_1$ and $\underline{M}_1$, and exact
     box dimension $1 + \log \rho_{\mathbf{S}} / \log 3$ with $\rho_* = \rho^* \in [5/4, 7/4]$
     by Theorem 2.2 (`thm:Main-Results-2`).

All proofs rely only on standard Lean axioms.
-/

public section

open Set Metric
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2308_07786

/-! ### Common Trigonometric and Bounded-Variation Helpers -/

private lemma eVariationOn_le_of_lipschitzWith {K : ℝ≥0} {g : ℝ → ℝ}
    (hg : LipschitzWith K g) (a b : ℝ) :
    eVariationOn g (Icc a b) ≤ (K : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
  rw [eVariationOn]
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))
      ≤ ∑ i ∈ Finset.range n, (K : ℝ≥0∞) * ENNReal.ofReal (u (i + 1) - u i) :=
        Finset.sum_le_sum fun i _ ↦ (hg (u (i + 1)) (u i)).trans_eq (by
          rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hu_mono (Nat.le_succ i)))])
    _ = (K : ℝ≥0∞) * ENNReal.ofReal (∑ i ∈ Finset.range n, (u (i + 1) - u i)) := by
        rw [← Finset.mul_sum,
          ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (hu_mono (Nat.le_succ i))]
    _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
        rw [Finset.sum_range_sub u n]
        exact mul_le_mul' le_rfl
          (ENNReal.ofReal_le_ofReal (by linarith [(hu_mem 0).1, (hu_mem n).2]))

private lemma boundedVariationOn_of_lipschitzWith {K : ℝ≥0} {g : ℝ → ℝ}
    (hg : LipschitzWith K g) (a b : ℝ) : BoundedVariationOn g (Icc a b) := by
  rw [BoundedVariationOn]
  exact ne_of_lt (lt_of_le_of_lt (eVariationOn_le_of_lipschitzWith hg a b)
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top))

private lemma lipschitzWith_cos_affine (a b : ℝ) :
    LipschitzWith ⟨|a|, abs_nonneg a⟩ (fun x ↦ Real.cos (a * x + b)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hcos := Real.lipschitzWith_cos.dist_le_mul (a * x + b) (a * y + b)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hcos ⊢
    exact hcos.trans_eq (by rw [show a * x + b - (a * y + b) = a * (x - y) by ring, abs_mul]; rfl)

private lemma lipschitzWith_sin_affine (a b : ℝ) :
    LipschitzWith ⟨|a|, abs_nonneg a⟩ (fun x ↦ Real.sin (a * x + b)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hsin := Real.lipschitzWith_sin.dist_le_mul (a * x + b) (a * y + b)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hsin ⊢
    exact hsin.trans_eq (by rw [show a * x + b - (a * y + b) = a * (x - y) by ring, abs_mul]; rfl)

/-! ### Part 1: Classical Weierstrass Function -/

/-- Classical Weierstrass function
$W_{N, \lambda}(x) = \sum_{k=0}^\infty \lambda^k \cos(2\pi N^k x)$. -/
noncomputable def weierstrassFun (N : ℕ) (lam : ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, lam ^ k * Real.cos (2 * Real.pi * (N : ℝ) ^ k * x)

lemma weierstrassFun_def (N : ℕ) (lam : ℝ) :
    weierstrassFun N lam =
      fun x ↦ ∑' k : ℕ, lam ^ k * Real.cos (2 * Real.pi * (N : ℝ) ^ k * x) := by rfl

@[simp]
lemma weierstrassFun_apply (N : ℕ) (lam : ℝ) (x : ℝ) :
    weierstrassFun N lam x =
      ∑' k : ℕ, lam ^ k * Real.cos (2 * Real.pi * (N : ℝ) ^ k * x) := by rfl

private lemma summable_weierstrassTerm {N : ℕ} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (x : ℝ) : Summable (fun k : ℕ ↦ lam ^ k * Real.cos (2 * Real.pi * (N : ℝ) ^ k * x)) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hlam0 hlam1) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hlam0 k)]
  exact mul_le_of_le_one_right (pow_nonneg hlam0 k) (Real.abs_cos_le_one _)

private lemma continuous_weierstrassFun {N : ℕ} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    Continuous (weierstrassFun N lam) := by
  rw [weierstrassFun_def]
  refine continuous_tsum (fun k ↦ by fun_prop) (summable_geometric_of_lt_one hlam0 hlam1)
    fun k x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hlam0 k)]
  exact mul_le_of_le_one_right (pow_nonneg hlam0 k) (Real.abs_cos_le_one _)

private lemma weierstrassFun_shift {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (i : ℕ) (x : ℝ) :
    weierstrassFun N lam ((x + (i : ℝ)) / (N : ℝ)) =
      Real.cos (2 * Real.pi * (x + (i : ℝ)) / (N : ℝ)) + lam * weierstrassFun N lam x := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [weierstrassFun_apply, (summable_weierstrassTerm hlam0 hlam1 _).tsum_eq_zero_add]
  congr 1
  · simp only [pow_zero, one_mul, mul_one, mul_div_assoc]
  · rw [weierstrassFun_apply, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have harg : 2 * Real.pi * (N : ℝ) ^ (k + 1) * ((x + (i : ℝ)) / (N : ℝ)) =
        2 * Real.pi * (N : ℝ) ^ k * x + ((N ^ k * i : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast
      rw [pow_succ]
      field_simp [hN0]
    rw [harg, Real.cos_add_nat_mul_two_pi, pow_succ']
    ring

/-- Generalized affine FIF system realizing the classical Weierstrass function
$W_{N, \lambda}|_{[0, 1]}$ with constant vertical scaling $\lambda$ and forcing functions
$q_i(x) = \cos(2\pi (x + i) / N)$. -/
noncomputable def weierstrassFIF (N : ℕ) (hN : 2 ≤ N) (lam : ℝ) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) : GenAffineFIF where
  N := N
  hN := hN
  x₀ := 0
  xN := 1
  hx := zero_lt_one
  y := fun k ↦ weierstrassFun N lam ((k : ℝ) / (N : ℝ))
  S := fun _ _ ↦ lam
  q := fun i x ↦ Real.cos (2 * Real.pi * (x + (i : ℝ)) / (N : ℝ))
  hS_cont := fun _ ↦ continuousOn_const
  hS_bv := fun _ ↦ boundedVariationOn_of_lipschitzWith (LipschitzWith.const lam) 0 1
  hS_lt_one := fun _ _ _ ↦ by rw [abs_of_pos hlam0]; exact hlam1
  hq_cont := fun _ ↦ (by fun_prop : Continuous _).continuousOn
  hq_bv := fun i ↦ by
    have hEq : (fun x ↦ Real.cos (2 * Real.pi * (x + (i : ℝ)) / (N : ℝ))) =
        fun x ↦ Real.cos ((2 * Real.pi / (N : ℝ)) * x + 2 * Real.pi * (i : ℝ) / (N : ℝ)) := by
      ext x; congr 1; ring
    rw [hEq]
    exact boundedVariationOn_of_lipschitzWith (lipschitzWith_cos_affine _ _) 0 1
  h_left := fun i ↦ by
    have h := weierstrassFun_shift (by omega : 1 ≤ N) hlam0.le hlam1 i.1 0
    simp only [Fin.val_zero, Nat.cast_zero, zero_div, zero_add, Fin.val_castSucc] at h ⊢
    linarith
  h_right := fun i ↦ by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h := weierstrassFun_shift (by omega : 1 ≤ N) hlam0.le hlam1 i.1 1
    simp only [Fin.val_last, div_self hN0, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h ⊢
    rw [show (i : ℝ) + 1 = 1 + (i : ℝ) by ring]
    linarith

/-- The classical Weierstrass function agrees on $[0, 1]$ with the unique FIF determined by
`weierstrassFIF`. -/
theorem weierstrassFun_eqOn_fif {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    EqOn (weierstrassFun N lam) (weierstrassFIF N hN lam hlam0 hlam1).fif (Icc 0 1) := by
  let G := weierstrassFIF N hN lam hlam0 hlam1
  refine G.eqOn_fif_of_functional_eq (continuous_weierstrassFun hlam0.le hlam1).continuousOn
    fun i x _ ↦ ?_
  have hL : G.LMap i x = (x + (i : ℝ)) / (N : ℝ) := by
    rw [GenAffineFIF.LMap_apply, GenAffineFIF.knot_def]
    change (x - 0) / (N : ℝ) + (0 + (i.1 : ℝ) * (1 - 0) / (N : ℝ)) = (x + (i.1 : ℝ)) / (N : ℝ)
    ring
  rw [hL]
  have h := weierstrassFun_shift (by omega : 1 ≤ N) hlam0.le hlam1 i.1 x
  change weierstrassFun N lam ((x + (i.1 : ℝ)) / (N : ℝ)) =
    lam * weierstrassFun N lam x + Real.cos (2 * Real.pi * (x + (i.1 : ℝ)) / (N : ℝ))
  linarith

/-- The shifted cosine forcing functions sum identically to zero:
$\sum_{i=0}^{N-1} \cos(2\pi (x + i) / N) = 0$ for every integer $N \ge 2$ and $x \in \mathbb{R}$. -/
theorem weierstrassFIF_sum_q_eq_zero {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    ∑ i : Fin N, Real.cos (2 * Real.pi * (x + (i : ℝ)) / (N : ℝ)) = 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hζ_pow : ζ ^ N = 1 := by
    rw [← Complex.exp_nat_mul, show (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) =
      2 * Real.pi * Complex.I by field_simp [hN0], Complex.exp_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hdiv : (1 : ℂ) / (N : ℂ) = (n : ℂ) := mul_right_cancel₀ h2piI (by
      rw [show (1 : ℂ) / (N : ℂ) * (2 * Real.pi * Complex.I) =
        2 * Real.pi * Complex.I / (N : ℂ) by ring, hn])
    have hmul : (1 : ℂ) = (n : ℂ) * (N : ℂ) := by
      have := congrArg (· * (N : ℂ)) hdiv; rwa [one_div_mul_cancel hN0] at this
    have hint : (1 : ℤ) = n * (N : ℤ) := by exact_mod_cast hmul
    have hle : (N : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨n, by linarith⟩
    omega
  have hgeom : ∑ i ∈ Finset.range N, ζ ^ i = 0 := by
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]
  have hsumC : ∑ i : Fin N, Complex.exp (2 * Real.pi * Complex.I *
      ((x : ℂ) + (i : ℂ)) / (N : ℂ)) = 0 := by
    have hfac : ∀ i : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) + (i : ℂ)) / (N : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (N : ℂ)) * ζ ^ i.1 := fun i ↦ by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
    simp_rw [hfac, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k), hgeom, mul_zero]
  have hre := congrArg Complex.re hsumC
  rw [Complex.zero_re, Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (2 * Real.pi * Complex.I * ((x : ℂ) + (i : ℂ)) / (N : ℂ)) =
      ((2 * Real.pi * (x + (i : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- The classical Weierstrass function is non-constant on $[0, 1]$ for all $N \ge 2$ and
$0 \le \lambda < 1$: $W_{N, \lambda}(0) \neq W_{N, \lambda}(1/N)$. -/
theorem weierstrassFun_not_const {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) :
    weierstrassFun N lam 0 ≠ weierstrassFun N lam (1 / (N : ℝ)) := by
  have h0 := weierstrassFun_shift (by omega : 1 ≤ N) hlam0 hlam1 0 0
  have h1 := weierstrassFun_shift (by omega : 1 ≤ N) hlam0 hlam1 1 0
  simp only [Nat.cast_zero, add_zero, zero_div, mul_zero, Real.cos_zero, Nat.cast_one,
    zero_add, mul_one] at h0 h1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2le : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have harg_pos : 0 < 2 * Real.pi / (N : ℝ) := div_pos (by positivity) hNpos
  have harg_le : 2 * Real.pi / (N : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hNpos]; nlinarith [Real.pi_pos]
  have hcos_lt : Real.cos (2 * Real.pi / (N : ℝ)) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨harg_pos.le, harg_le⟩ harg_pos
  intro heq
  linarith

/-- Box dimension of the classical Weierstrass function graph on $[0, 1]$: for every integer
$N \ge 2$ and $1/N < \lambda < 1$,
$\dim_B(\Gamma W_{N, \lambda}) = 2 + \log \lambda / \log N$. -/
theorem hasBoxDim_graphSet_weierstrass {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam_lo : 1 / (N : ℝ) < lam) (hlam_hi : lam < 1) :
    HasBoxDim (graphSet (weierstrassFun N lam) 0 1)
      (ENNReal.ofReal (2 + Real.log lam / Real.log (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlam0 : 0 < lam := (div_pos one_pos hNpos).trans hlam_lo
  set G := weierstrassFIF N hN lam hlam0 hlam_hi
  have heqOn := weierstrassFun_eqOn_fif hN hlam0 hlam_hi
  have hgraph : graphSet (weierstrassFun N lam) 0 1 = graphSet G.fif G.x₀ G.xN := by
    ext ⟨x, y⟩
    simp only [mem_graphSet_iff]
    constructor
    · rintro ⟨hx, rfl⟩; exact ⟨hx, (heqOn hx).symm⟩
    · rintro ⟨hx, rfl⟩; exact ⟨hx, heqOn hx⟩
  rw [hgraph]
  have hsign : (∀ i : Fin G.N, ∀ x ∈ G.domainI, 0 ≤ G.S i x) ∨
      (∀ i : Fin G.N, ∀ x ∈ G.domainI, G.S i x ≤ 0) :=
    Or.inl fun _ _ _ ↦ hlam0.le
  have hγ : ∀ x ∈ G.domainI, G.sumFunc x = (N : ℝ) * lam := fun x _ ↦ by
    rw [GenAffineFIF.sumFunc_apply]
    change ∑ _ : Fin N, |lam| = (N : ℝ) * lam
    rw [abs_of_pos hlam0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hq : ∀ x ∈ G.domainI, ∑ i : Fin G.N, G.q i x = 0 := fun x _ ↦
    weierstrassFIF_sum_q_eq_zero hN x
  have hγ1 : 1 < (N : ℝ) * lam := by
    have := (div_lt_iff₀ hNpos).mp hlam_lo
    linarith
  have h0mem : (0 : ℝ) ∈ G.domainI := ⟨le_rfl, zero_le_one⟩
  have h1Nmem : (1 / (N : ℝ) : ℝ) ∈ G.domainI :=
    ⟨div_nonneg zero_le_one hNpos.le, (div_le_one hNpos).mpr hNgt1.le⟩
  have hne : G.fif 0 ≠ G.fif (1 / (N : ℝ)) := by
    rw [← heqOn h0mem, ← heqOn h1Nmem]
    exact weierstrassFun_not_const hN hlam0.le hlam_hi
  have hdim := (G.hasBoxDim_graphSet_fif_of_const_sumFunc_sum_q hsign hγ hq).1
    ⟨hγ1, 0, h0mem, 1 / (N : ℝ), h1Nmem, hne⟩
  have hlog : 1 + Real.log ((N : ℝ) * lam) / Real.log (G.N : ℝ) =
      2 + Real.log lam / Real.log (N : ℝ) := by
    change 1 + Real.log ((N : ℝ) * lam) / Real.log (N : ℝ) =
      2 + Real.log lam / Real.log (N : ℝ)
    have hlogN : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hNgt1).ne'
    rw [Real.log_mul hNpos.ne' hlam0.ne', add_div, div_self hlogN]
    ring
  rwa [hlog] at hdim

/-! ### Part 2: Generalized Weierstrass-Type FIF (Example 6.1) -/

/-- Vertical scaling functions of Example 6.1:
$S_0(x) = S_1(x) = \frac{1}{2} + \frac{\sin(2\pi x)}{4}$ and
$S_2(x) = \frac{1}{2} - \frac{\sin(2\pi x)}{4}$. -/
noncomputable def exam1S (i : Fin 3) (x : ℝ) : ℝ :=
  if i.1 < 2 then 1 / 2 + Real.sin (2 * Real.pi * x) / 4
  else 1 / 2 - Real.sin (2 * Real.pi * x) / 4

lemma exam1S_def (i : Fin 3) :
    exam1S i = fun x ↦
      if i.1 < 2 then 1 / 2 + Real.sin (2 * Real.pi * x) / 4
      else 1 / 2 - Real.sin (2 * Real.pi * x) / 4 := by rfl

@[simp]
lemma exam1S_apply (i : Fin 3) (x : ℝ) :
    exam1S i x =
      if i.1 < 2 then 1 / 2 + Real.sin (2 * Real.pi * x) / 4
      else 1 / 2 - Real.sin (2 * Real.pi * x) / 4 := by rfl

/-- Forcing functions of Example 6.1: $q_i(x) = \cos(2\pi (x + i) / 3)$ for $i \in \{0, 1, 2\}$. -/
noncomputable def exam1q (i : Fin 3) (x : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * (x + (i : ℝ)) / 3)

lemma exam1q_def (i : Fin 3) :
    exam1q i = fun x ↦ Real.cos (2 * Real.pi * (x + (i : ℝ)) / 3) := by rfl

@[simp]
lemma exam1q_apply (i : Fin 3) (x : ℝ) :
    exam1q i x = Real.cos (2 * Real.pi * (x + (i : ℝ)) / 3) := by rfl

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_three]

/-- Disproof of the literal endpoint specification $y_0 = y_2 = 2$, $y_1 = y_3 = 1/2$ in
Example 6.1: the right join-up condition at $i = 0$ fails since
$S_0(1) y_3 + q_0(1) = -1/4 \neq 1/2 = y_1$. -/
theorem example_6_1_literal_endpoints_fail :
    let y : Fin 4 → ℝ := ![2, 1 / 2, 2, 1 / 2]
    ¬ (∀ i : Fin 3,
      exam1S i 0 * y 0 + exam1q i 0 = y i.castSucc ∧
      exam1S i 1 * y (Fin.last 3) + exam1q i 1 = y i.succ) := by
  intro y h
  have h0 := (h 0).2
  simp only [exam1S_apply, exam1q_apply, Fin.val_zero, Nat.ofNat_pos, ↓reduceIte, mul_one,
    Real.sin_two_pi, zero_div, add_zero, Nat.cast_zero, Fin.succ_zero_eq_one,
    y, Matrix.cons_val_one, Matrix.cons_val_zero] at h0
  rw [cos_two_pi_div_three] at h0
  norm_num at h0

private lemma lipschitzWith_exam1S (i : Fin 3) :
    LipschitzWith ⟨Real.pi / 2, by positivity⟩ (exam1S i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, exam1S_apply, exam1S_apply]
  have hsin := (lipschitzWith_sin_affine (2 * Real.pi) 0).dist_le_mul x y
  simp only [add_zero, Real.dist_eq, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hsin
  change |Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)| ≤ 2 * Real.pi * |x - y|
    at hsin
  split_ifs
  · rw [show 1 / 2 + Real.sin (2 * Real.pi * x) / 4 -
        (1 / 2 + Real.sin (2 * Real.pi * y) / 4) =
        (Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)) / 4 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    change |Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)| / 4 ≤ Real.pi / 2 * |x - y|
    linarith
  · rw [show 1 / 2 - Real.sin (2 * Real.pi * x) / 4 -
        (1 / 2 - Real.sin (2 * Real.pi * y) / 4) =
        -(Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)) / 4 by ring,
      abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    change |Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)| / 4 ≤ Real.pi / 2 * |x - y|
    linarith

private lemma exam1S_lip (i : Fin 3) :
    LipschitzOnWith ⟨Real.pi / 2, by positivity⟩ (exam1S i) (Icc 0 1) :=
  (lipschitzWith_exam1S i).lipschitzOnWith

private lemma exam1S_bounds (i : Fin 3) (x : ℝ) :
    1 / 4 ≤ exam1S i x ∧ exam1S i x ≤ 3 / 4 := by
  have h1 := Real.neg_one_le_sin (2 * Real.pi * x)
  have h2 := Real.sin_le_one (2 * Real.pi * x)
  rw [exam1S_apply]
  split_ifs <;> constructor <;> linarith

private lemma exam1q_bv (i : Fin 3) : BoundedVariationOn (exam1q i) (Icc 0 1) := by
  have hEq : exam1q i = fun x ↦
      Real.cos ((2 * Real.pi / 3) * x + 2 * Real.pi * (i : ℝ) / 3) := by
    ext x; rw [exam1q_apply]; congr 1; ring
  rw [hEq]
  exact boundedVariationOn_of_lipschitzWith (lipschitzWith_cos_affine _ _) 0 1

private lemma exam1_h_left (i : Fin 3) :
    exam1S i 0 * (![2, 1 / 2, 1 / 2, 2] : Fin 4 → ℝ) 0 + exam1q i 0 =
      (![2, 1 / 2, 1 / 2, 2] : Fin 4 → ℝ) i.castSucc := by
  fin_cases i
  · simp [Real.sin_zero, Real.cos_zero]; norm_num
  · simp [Real.sin_zero, cos_two_pi_div_three]; norm_num
  · simp only [Fin.reduceFinMk, exam1S_apply, exam1q_apply, Fin.val_two,
      lt_self_iff_false, ↓reduceIte, mul_zero, Real.sin_zero, zero_div, sub_zero, zero_add,
      Nat.cast_ofNat, Matrix.cons_val_zero]
    rw [show 2 * Real.pi * 2 / 3 = 4 * Real.pi / 3 by ring, cos_four_pi_div_three]
    norm_num

private lemma exam1_h_right (i : Fin 3) :
    exam1S i 1 * (![2, 1 / 2, 1 / 2, 2] : Fin 4 → ℝ) (Fin.last 3) + exam1q i 1 =
      (![2, 1 / 2, 1 / 2, 2] : Fin 4 → ℝ) i.succ := by
  fin_cases i
  · simp only [Fin.zero_eta, exam1S_apply, exam1q_apply, Fin.val_zero, Nat.ofNat_pos, ↓reduceIte,
      mul_one, Real.sin_two_pi, zero_div, add_zero, Nat.cast_zero,
      Fin.succ_zero_eq_one, Matrix.cons_val]
    rw [cos_two_pi_div_three]; norm_num
  · simp only [Fin.mk_one, exam1S_apply, exam1q_apply, Fin.val_one, Nat.one_lt_ofNat, ↓reduceIte,
      mul_one, Real.sin_two_pi, zero_div, add_zero, Nat.cast_one, Fin.succ_one_eq_two,
      Matrix.cons_val]
    rw [show 2 * Real.pi * (1 + 1) / 3 = 4 * Real.pi / 3 by ring, cos_four_pi_div_three]
    norm_num
  · simp only [Fin.reduceFinMk, exam1S_apply, exam1q_apply, Fin.val_two, lt_self_iff_false,
      ↓reduceIte, mul_one, Real.sin_two_pi, zero_div, sub_zero, Nat.cast_ofNat]
    rw [show 2 * Real.pi * (1 + 2) / 3 = 2 * Real.pi by ring, Real.cos_two_pi]
    norm_num

/-- Repaired generalized affine FIF system of Example 6.1 on $[0, 1]$ with $N = 3$ and
corrected interpolation ordinates $y_0 = y_3 = 2$, $y_1 = y_2 = 1/2$. -/
@[expose] noncomputable def example61FIF : GenAffineFIF where
  N := 3
  hN := by decide
  x₀ := 0
  xN := 1
  hx := zero_lt_one
  y := ![2, 1 / 2, 1 / 2, 2]
  S := exam1S
  q := exam1q
  hS_cont := by exact fun i ↦ (exam1S_lip i).continuousOn
  hS_bv := by exact fun i ↦ boundedVariationOn_of_lipschitzWith (lipschitzWith_exam1S i) 0 1
  hS_lt_one := fun i x _ ↦ by
    have ⟨h1, h2⟩ := exam1S_bounds i x
    rw [abs_of_nonneg (by linarith)]
    linarith
  hq_cont := fun i ↦ (by
    rw [exam1q_def]; fun_prop : Continuous (exam1q i)).continuousOn
  hq_bv := by exact exam1q_bv
  h_left := by exact exam1_h_left
  h_right := by exact exam1_h_right

private lemma example61FIF_N : example61FIF.N = 3 := rfl
private lemma example61FIF_x₀ : example61FIF.x₀ = 0 := rfl
private lemma example61FIF_xN : example61FIF.xN = 1 := rfl

private lemma example61FIF_S_eq (i : Fin example61FIF.N) (x : ℝ) :
    example61FIF.S i x =
      if i.1 < 2 then 1 / 2 + Real.sin (2 * Real.pi * x) / 4
      else 1 / 2 - Real.sin (2 * Real.pi * x) / 4 := by
  let i3 : Fin 3 := ⟨i.1, i.isLt⟩
  exact exam1S_apply i3 x

private lemma example61FIF_LMap_eq (i : Fin example61FIF.N) (x : ℝ) :
    example61FIF.LMap i x = (x + (i.1 : ℝ)) / 3 := by
  have hN : (example61FIF.N : ℝ) = 3 := rfl
  rw [GenAffineFIF.LMap_apply, GenAffineFIF.knot_def]
  simp only [Fin.val_castSucc]
  rw [example61FIF_x₀, example61FIF_xN, hN]
  ring

/-- Every vertical scaling function $S_i$ of `example61FIF` is strictly positive on $[0, 1]$. -/
theorem example61FIF_S_pos :
    ∀ i : Fin 3, ∀ x ∈ example61FIF.domainI, 0 < example61FIF.S i x := fun i x _ ↦ by
  have ⟨h1, _⟩ := exam1S_bounds i x
  change 0 < exam1S i x
  linarith

/-- Explicit formula $\gamma(x) = 3/2 + \sin(2\pi x)/4$ for the sum function of `example61FIF`. -/
theorem example61FIF_sumFunc (x : ℝ) :
    example61FIF.sumFunc x = 3 / 2 + Real.sin (2 * Real.pi * x) / 4 := by
  rw [GenAffineFIF.sumFunc_apply]
  change ∑ i : Fin 3, |exam1S i x| = 3 / 2 + Real.sin (2 * Real.pi * x) / 4
  rw [Fin.sum_univ_three]
  have h0 := (exam1S_bounds 0 x).1
  have h1 := (exam1S_bounds 1 x).1
  have h2 := (exam1S_bounds 2 x).1
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  simp only [exam1S_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.ofNat_pos,
    Nat.one_lt_ofNat, lt_self_iff_false, ↓reduceIte]
  ring

/-- Minimum $\gamma_* = 5/4$ of the sum function of `example61FIF`. -/
theorem example61FIF_gammaInf : example61FIF.gammaInf = 5 / 4 := by
  refine le_antisymm ?_ ?_
  · have hmem : (3 / 4 : ℝ) ∈ example61FIF.domainI := by
      rw [GenAffineFIF.domainI_def, example61FIF_x₀, example61FIF_xN]; norm_num
    have hle := example61FIF.gammaInf_le_sumFunc hmem
    rw [example61FIF_sumFunc, show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two] at hle
    linarith
  · obtain ⟨x, _, hx⟩ := example61FIF.exists_eq_gammaInf
    rw [← hx, example61FIF_sumFunc]; linarith [Real.neg_one_le_sin (2 * Real.pi * x)]

/-- Maximum $\gamma^* = 7/4$ of the sum function of `example61FIF`. -/
theorem example61FIF_gammaSup : example61FIF.gammaSup = 7 / 4 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, _, hx⟩ := example61FIF.exists_eq_gammaSup
    rw [← hx, example61FIF_sumFunc]; linarith [Real.sin_le_one (2 * Real.pi * x)]
  · have hmem : (1 / 4 : ℝ) ∈ example61FIF.domainI := by
      rw [GenAffineFIF.domainI_def, example61FIF_x₀, example61FIF_xN]; norm_num
    have hge := example61FIF.sumFunc_le_gammaSup hmem
    rw [example61FIF_sumFunc, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
      Real.sin_pi_div_two] at hge
    linarith

/-- Lipschitz bound $|\gamma(x) - \gamma(y)| \le (\pi / 2) |x - y|$ for `example61FIF`. -/
theorem example61FIF_sumFunc_lip (x y : ℝ) :
    |example61FIF.sumFunc x - example61FIF.sumFunc y| ≤ (Real.pi / 2) * |x - y| := by
  rw [example61FIF_sumFunc, example61FIF_sumFunc]
  have hsin := (lipschitzWith_sin_affine (2 * Real.pi) 0).dist_le_mul x y
  simp only [add_zero, Real.dist_eq, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hsin
  change |Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)| ≤ 2 * Real.pi * |x - y|
    at hsin
  rw [show 3 / 2 + Real.sin (2 * Real.pi * x) / 4 -
      (3 / 2 + Real.sin (2 * Real.pi * y) / 4) =
      (Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)) / 4 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

/-- The forcing functions of `example61FIF` sum identically to zero. -/
theorem example61FIF_sum_q_eq_zero (x : ℝ) :
    ∑ i : Fin 3, example61FIF.q i x = 0 :=
  weierstrassFIF_sum_q_eq_zero (N := 3) (by decide) x

/-- Uniform bound $M_f \le 4$ for the FIF of `example61FIF`. -/
theorem example61FIF_maxAbsF_le_four : example61FIF.maxAbsF ≤ 4 := by
  obtain ⟨x, hx, hEq⟩ := example61FIF.exists_eq_maxAbsF
  rw [GenAffineFIF.domainI_def, example61FIF_x₀, example61FIF_xN] at hx
  obtain ⟨i, t, ht, hxt⟩ : ∃ (i : Fin example61FIF.N) (t : ℝ), t ∈ example61FIF.domainI ∧
      example61FIF.LMap i t = x := by
    simp only [GenAffineFIF.domainI_def, example61FIF_x₀, example61FIF_xN, mem_Icc]
    by_cases h1 : x ≤ 1 / 3
    · exact ⟨⟨0, by decide⟩, 3 * x, ⟨by linarith [hx.1], by linarith⟩, by
        rw [example61FIF_LMap_eq]; norm_num⟩
    · by_cases h2 : x ≤ 2 / 3
      · exact ⟨⟨1, by decide⟩, 3 * x - 1, ⟨by linarith, by linarith⟩, by
          rw [example61FIF_LMap_eq]; norm_num⟩
      · exact ⟨⟨2, by decide⟩, 3 * x - 2, ⟨by linarith, by linarith [hx.2]⟩, by
          rw [example61FIF_LMap_eq]; norm_num⟩
  have hrec := example61FIF.fif_LMap i ht
  rw [hxt] at hrec
  have hS := exam1S_bounds i t
  have hSabs : |example61FIF.S i t| ≤ 3 / 4 := by
    change |exam1S i t| ≤ 3 / 4; rw [abs_of_nonneg (by linarith [hS.1])]; exact hS.2
  have hqabs : |example61FIF.q i t| ≤ 1 := Real.abs_cos_le_one _
  have hft : |example61FIF.fif t| ≤ example61FIF.maxAbsF := example61FIF.abs_fif_le_maxAbsF ht
  have hle : |example61FIF.fif x| ≤ (3 / 4) * example61FIF.maxAbsF + 1 := by
    calc |example61FIF.fif x|
        = |example61FIF.S i t * example61FIF.fif t + example61FIF.q i t| := by rw [hrec]
      _ ≤ |example61FIF.S i t| * |example61FIF.fif t| + |example61FIF.q i t| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul])
      _ ≤ (3 / 4) * example61FIF.maxAbsF + 1 := by
          nlinarith [abs_nonneg (example61FIF.S i t), abs_nonneg (example61FIF.fif t),
            example61FIF.maxAbsF_nonneg]
  linarith

/-! ### Certified Integer Interval Arithmetic for $O_6(f, [0, 1]) > 8\pi$ -/

private lemma example61FIF_fif_zero : example61FIF.fif 0 = 2 := by
  have h := example61FIF.fif_knot 0; rwa [GenAffineFIF.knot_zero, example61FIF_x₀] at h

private lemma example61FIF_fif_one : example61FIF.fif 1 = 2 := by
  have h := example61FIF.fif_knot (Fin.last example61FIF.N)
  rwa [GenAffineFIF.knot_last, example61FIF_xN] at h

private lemma example61FIF_fif_half : example61FIF.fif (1 / 2) = -2 := by
  have hmem : (1 / 2 : ℝ) ∈ example61FIF.domainI := by
    rw [GenAffineFIF.domainI_def, example61FIF_x₀, example61FIF_xN]; norm_num
  let i1 : Fin example61FIF.N := ⟨1, by decide⟩
  have hrec := example61FIF.fif_LMap i1 hmem
  have hL : example61FIF.LMap i1 (1 / 2) = 1 / 2 := by rw [example61FIF_LMap_eq]; norm_num
  have hS : example61FIF.S i1 (1 / 2) = 1 / 2 := by
    change exam1S ⟨1, by decide⟩ (1 / 2) = 1 / 2
    simp only [exam1S_apply, Nat.one_lt_ofNat, ↓reduceIte]
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]; norm_num
  have hq : example61FIF.q i1 (1 / 2) = -1 := by
    change exam1q ⟨1, by decide⟩ (1 / 2) = -1
    simp only [exam1q_apply, Nat.cast_one]
    rw [show 2 * Real.pi * (1 / 2 + 1) / 3 = Real.pi by ring, Real.cos_pi]
  rw [hL, hS, hq] at hrec; linarith

private abbrev scD : ℤ := 1000

private lemma int_ediv_le_div {a b : ℤ} (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

private lemma div_le_int_cdiv {a b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℤ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hZ : a ≤ (a + b - 1) / b * b := by
    have hlt := Int.lt_ediv_add_one_mul_self (a + b - 1) hb
    linarith
  exact_mod_cast hZ

private def tLo (a b : ℤ) : ℤ := (2 * 3141 * a) / b
private def tHi (a b : ℤ) : ℤ := (2 * 3142 * a + b - 1) / b

private lemma tLo_le_tHi_bounds {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) (hoct : 8 * a ≤ b) :
    0 ≤ tLo a b ∧
    (tLo a b : ℝ) / scD ≤ 2 * Real.pi * (a : ℝ) / (b : ℝ) ∧
    2 * Real.pi * (a : ℝ) / (b : ℝ) ≤ (tHi a b : ℝ) / scD ∧
    (tHi a b : ℝ) / scD ≤ 786 / 1000 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have habR : (0 : ℝ) ≤ (a : ℝ) * (b : ℝ) := mul_nonneg haR hbR.le
  have hpiLo : (3141 : ℝ) / 1000 < Real.pi := by linarith [Real.pi_gt_d4]
  have hpiHi : Real.pi < (3142 : ℝ) / 1000 := by linarith [Real.pi_lt_d4]
  refine ⟨Int.ediv_nonneg (by positivity) hb.le, ?_, ?_, ?_⟩
  · have h1 := int_ediv_le_div (a := 2 * 3141 * a) hb
    have h2 : ((2 * 3141 * a : ℤ) : ℝ) / (b : ℝ) / (1000 : ℝ) ≤
        2 * Real.pi * (a : ℝ) / (b : ℝ) := by
      push_cast; rw [div_div, div_le_div_iff₀ (by positivity) hbR]; nlinarith
    exact (div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 1000)).trans h2
  · have h1 := div_le_int_cdiv (a := 2 * 3142 * a) hb
    have h2 : 2 * Real.pi * (a : ℝ) / (b : ℝ) ≤
        ((2 * 3142 * a : ℤ) : ℝ) / (b : ℝ) / (1000 : ℝ) := by
      push_cast; rw [div_div, div_le_div_iff₀ hbR (by positivity)]; nlinarith
    exact h2.trans (div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 1000))
  · have hZ : tHi a b ≤ 786 := by
      dsimp only [tHi]
      have hnum : 2 * 3142 * a + b - 1 < 787 * b := by omega
      have hdiv := Int.ediv_mul_le (2 * 3142 * a + b - 1) hb.ne'
      nlinarith
    have hR : (tHi a b : ℝ) ≤ 786 := by exact_mod_cast hZ
    change (tHi a b : ℝ) / 1000 ≤ 786 / 1000
    linarith

private def sinOct (a b : ℤ) : ℤ × ℤ :=
  let tl := tLo a b
  let th := tHi a b
  (tl - (tl * tl * tl + 6000000 - 1) / 6000000 - 3,
   th - th * th * th / 6000000 + 3)

private def cosOct (a b : ℤ) : ℤ × ℤ :=
  let tl := tLo a b
  let th := tHi a b
  let tl2 := tl * tl
  let th2 := th * th
  let tl2h := (tl2 + 1000 - 1) / 1000
  let th2h := (th2 + 1000 - 1) / 1000
  (1000 - (th2 + 2000 - 1) / 2000 - (5 * th2h * th2h + 96000 - 1) / 96000,
   1000 - tl2 / 2000 + (5 * tl2h * tl2h + 96000 - 1) / 96000)

private lemma sinOct_spec {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) (hoct : 8 * a ≤ b) :
    ((sinOct a b).1 : ℝ) / scD ≤ Real.sin (2 * Real.pi * (a : ℝ) / (b : ℝ)) ∧
    Real.sin (2 * Real.pi * (a : ℝ) / (b : ℝ)) ≤ ((sinOct a b).2 : ℝ) / scD := by
  obtain ⟨htl0, htl, hth, hth786⟩ := tLo_le_tHi_bounds ha hb hoct
  set tl := tLo a b
  set th := tHi a b
  set t := 2 * Real.pi * (a : ℝ) / (b : ℝ)
  have htlR0 : (0 : ℝ) ≤ (tl : ℝ) / scD := div_nonneg (by exact_mod_cast htl0) (by norm_num)
  have hthR0 : (0 : ℝ) ≤ (th : ℝ) / scD := htlR0.trans (htl.trans hth)
  have htl786 : (tl : ℝ) / scD ≤ 786 / 1000 := (htl.trans hth).trans hth786
  have htl1 : (tl : ℝ) / scD ≤ 1 := htl786.trans (by norm_num)
  have hth1 : (th : ℝ) / scD ≤ 1 := hth786.trans (by norm_num)
  have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_d4]
  have hsin_lo := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) htl
  have hsin_hi := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hth
  have hbl := Real.sin_bound (x := (tl : ℝ) / scD) (by rw [abs_of_nonneg htlR0]; exact htl1)
  have hbh := Real.sin_bound (x := (th : ℝ) / scD) (by rw [abs_of_nonneg hthR0]; exact hth1)
  rw [abs_of_nonneg htlR0, abs_le] at hbl
  rw [abs_of_nonneg hthR0, abs_le] at hbh
  have herr_lo : ((tl : ℝ) / scD) ^ 5 / 100 ≤ 3 / (scD : ℝ) := by
    have := pow_le_pow_left₀ htlR0 htl786 5
    have : ((786 / 1000 : ℝ) ^ 5) / 100 ≤ 3 / 1000 := by norm_num
    change ((tl : ℝ) / scD) ^ 5 / 100 ≤ 3 / 1000; linarith
  have herr_hi : ((th : ℝ) / scD) ^ 5 / 100 ≤ 3 / (scD : ℝ) := by
    have := pow_le_pow_left₀ hthR0 hth786 5
    have : ((786 / 1000 : ℝ) ^ 5) / 100 ≤ 3 / 1000 := by norm_num
    change ((th : ℝ) / scD) ^ 5 / 100 ≤ 3 / 1000; linarith
  dsimp only [sinOct]
  have hd2 : (0 : ℤ) < 6000000 := by decide
  constructor
  · have h3 := div_le_int_cdiv (a := tl * tl * tl) hd2
    have h3' : ((tl : ℝ) / scD) ^ 3 / 6 ≤
        (((tl * tl * tl + 6000000 - 1) / 6000000 : ℤ) : ℝ) / scD := by
      have : ((tl : ℝ) / scD) ^ 3 / 6 =
          ((tl * tl * tl : ℤ) : ℝ) / ((6000000 : ℤ) : ℝ) / scD := by push_cast; ring
      rw [this]; exact div_le_div_of_nonneg_right h3 (by norm_num)
    push_cast; linarith [hbl.1]
  · have h3 := int_ediv_le_div (a := th * th * th) hd2
    have h3' : (((th * th * th / 6000000 : ℤ) : ℝ)) / scD ≤ ((th : ℝ) / scD) ^ 3 / 6 := by
      have : ((th : ℝ) / scD) ^ 3 / 6 =
          ((th * th * th : ℤ) : ℝ) / ((6000000 : ℤ) : ℝ) / scD := by push_cast; ring
      rw [this]; exact div_le_div_of_nonneg_right h3 (by norm_num)
    push_cast; linarith [hbh.2]

private lemma cosOct_pow4_le (z : ℤ) :
    ((z : ℝ) / scD) ^ 4 * (5 / 96) ≤
      (((5 * ((z * z + 1000 - 1) / 1000) * ((z * z + 1000 - 1) / 1000) + 96000 - 1) /
        96000 : ℤ) : ℝ) / scD := by
  set z2h : ℤ := (z * z + 1000 - 1) / 1000
  have hz2h : ((z : ℝ) / scD) ^ 2 ≤ (z2h : ℝ) / scD := by
    have h := div_le_int_cdiv (a := z * z) (by decide : (0 : ℤ) < 1000)
    have : ((z : ℝ) / scD) ^ 2 = ((z * z : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) / scD := by
      push_cast; ring
    rw [this]; exact div_le_div_of_nonneg_right h (by norm_num)
  have hsq : ((z : ℝ) / scD) ^ 4 ≤ ((z2h : ℝ) / scD) ^ 2 := by
    have h := pow_le_pow_left₀ (sq_nonneg ((z : ℝ) / scD)) hz2h 2
    linarith [show (((z : ℝ) / scD) ^ 2) ^ 2 = ((z : ℝ) / scD) ^ 4 by ring]
  have h4 := div_le_int_cdiv (a := 5 * z2h * z2h) (by decide : (0 : ℤ) < 96000)
  have heq : ((z2h : ℝ) / scD) ^ 2 * (5 / 96) =
      ((5 * z2h * z2h : ℤ) : ℝ) / ((96000 : ℤ) : ℝ) / scD := by push_cast; ring
  exact (mul_le_mul_of_nonneg_right hsq (by norm_num)).trans
    (heq ▸ div_le_div_of_nonneg_right h4 (by norm_num))

private lemma cosOct_spec {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) (hoct : 8 * a ≤ b) :
    ((cosOct a b).1 : ℝ) / scD ≤ Real.cos (2 * Real.pi * (a : ℝ) / (b : ℝ)) ∧
    Real.cos (2 * Real.pi * (a : ℝ) / (b : ℝ)) ≤ ((cosOct a b).2 : ℝ) / scD := by
  obtain ⟨htl0, htl, hth, hth786⟩ := tLo_le_tHi_bounds ha hb hoct
  set tl := tLo a b
  set th := tHi a b
  set t := 2 * Real.pi * (a : ℝ) / (b : ℝ)
  have htlR0 : (0 : ℝ) ≤ (tl : ℝ) / scD := div_nonneg (by exact_mod_cast htl0) (by norm_num)
  have hthR0 : (0 : ℝ) ≤ (th : ℝ) / scD := htlR0.trans (htl.trans hth)
  have htl1 : (tl : ℝ) / scD ≤ 1 := ((htl.trans hth).trans hth786).trans (by norm_num)
  have hth1 : (th : ℝ) / scD ≤ 1 := hth786.trans (by norm_num)
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
  have hcos_lo : Real.cos ((th : ℝ) / scD) ≤ Real.cos t :=
    Real.strictAntiOn_cos.antitoneOn ⟨htlR0.trans htl, hth.trans (hth1.trans hpi)⟩
      ⟨hthR0, hth1.trans hpi⟩ hth
  have hcos_hi : Real.cos t ≤ Real.cos ((tl : ℝ) / scD) :=
    Real.strictAntiOn_cos.antitoneOn ⟨htlR0, htl1.trans hpi⟩
      ⟨htlR0.trans htl, hth.trans (hth1.trans hpi)⟩ htl
  have hbl := Real.cos_bound (x := (tl : ℝ) / scD) (by rw [abs_of_nonneg htlR0]; exact htl1)
  have hbh := Real.cos_bound (x := (th : ℝ) / scD) (by rw [abs_of_nonneg hthR0]; exact hth1)
  rw [abs_of_nonneg htlR0, abs_le] at hbl
  rw [abs_of_nonneg hthR0, abs_le] at hbh
  dsimp only [cosOct]
  have hd1 : (0 : ℤ) < 2000 := by decide
  constructor
  · have h2 := div_le_int_cdiv (a := th * th) hd1
    have h2' : ((th : ℝ) / scD) ^ 2 / 2 ≤ (((th * th + 2000 - 1) / 2000 : ℤ) : ℝ) / scD := by
      have : ((th : ℝ) / scD) ^ 2 / 2 = ((th * th : ℤ) : ℝ) / ((2000 : ℤ) : ℝ) / scD := by
        push_cast; ring
      rw [this]; exact div_le_div_of_nonneg_right h2 (by norm_num)
    have h4' := cosOct_pow4_le th
    push_cast; linarith [hbh.1]
  · have h2 := int_ediv_le_div (a := tl * tl) hd1
    have h2' : (((tl * tl / 2000 : ℤ) : ℝ)) / scD ≤ ((tl : ℝ) / scD) ^ 2 / 2 := by
      have : ((tl : ℝ) / scD) ^ 2 / 2 = ((tl * tl : ℤ) : ℝ) / ((2000 : ℤ) : ℝ) / scD := by
        push_cast; ring
      rw [this]; exact div_le_div_of_nonneg_right h2 (by norm_num)
    have h4' := cosOct_pow4_le tl
    push_cast; linarith [hbl.2]

private def sinQ1 (a b : ℤ) : ℤ × ℤ :=
  if 8 * a ≤ b then sinOct a b else cosOct (b - 4 * a) (4 * b)

private def cosQ1 (a b : ℤ) : ℤ × ℤ :=
  if 8 * a ≤ b then cosOct a b else sinOct (b - 4 * a) (4 * b)

private lemma sinQ1_spec {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) (hq : 4 * a ≤ b) :
    ((sinQ1 a b).1 : ℝ) / scD ≤ Real.sin (2 * Real.pi * (a : ℝ) / (b : ℝ)) ∧
    Real.sin (2 * Real.pi * (a : ℝ) / (b : ℝ)) ≤ ((sinQ1 a b).2 : ℝ) / scD := by
  dsimp only [sinQ1]; split_ifs with h
  · exact sinOct_spec ha hb h
  · have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have harg : 2 * Real.pi * ((b - 4 * a : ℤ) : ℝ) / ((4 * b : ℤ) : ℝ) =
        Real.pi / 2 - 2 * Real.pi * (a : ℝ) / (b : ℝ) := by push_cast; field_simp [hbR]; ring
    have hc := cosOct_spec (a := b - 4 * a) (b := 4 * b) (by omega) (by omega) (by omega)
    rwa [harg, Real.cos_pi_div_two_sub] at hc

private lemma cosQ1_spec {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) (hq : 4 * a ≤ b) :
    ((cosQ1 a b).1 : ℝ) / scD ≤ Real.cos (2 * Real.pi * (a : ℝ) / (b : ℝ)) ∧
    Real.cos (2 * Real.pi * (a : ℝ) / (b : ℝ)) ≤ ((cosQ1 a b).2 : ℝ) / scD := by
  dsimp only [cosQ1]; split_ifs with h
  · exact cosOct_spec ha hb h
  · have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have harg : 2 * Real.pi * ((b - 4 * a : ℤ) : ℝ) / ((4 * b : ℤ) : ℝ) =
        Real.pi / 2 - 2 * Real.pi * (a : ℝ) / (b : ℝ) := by push_cast; field_simp [hbR]; ring
    have hs := sinOct_spec (a := b - 4 * a) (b := 4 * b) (by omega) (by omega) (by omega)
    rwa [harg, Real.sin_pi_div_two_sub] at hs

private def sinH1 (a b : ℤ) : ℤ × ℤ :=
  if 4 * a ≤ b then sinQ1 a b else sinQ1 (b - 2 * a) (2 * b)

private def cosH1 (a b : ℤ) : ℤ × ℤ :=
  if 4 * a ≤ b then cosQ1 a b
  else match cosQ1 (b - 2 * a) (2 * b) with | (lo, hi) => (-hi, -lo)

private lemma sinH1_spec {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) (hh : 2 * a ≤ b) :
    ((sinH1 a b).1 : ℝ) / scD ≤ Real.sin (2 * Real.pi * (a : ℝ) / (b : ℝ)) ∧
    Real.sin (2 * Real.pi * (a : ℝ) / (b : ℝ)) ≤ ((sinH1 a b).2 : ℝ) / scD := by
  dsimp only [sinH1]; split_ifs with h
  · exact sinQ1_spec ha hb h
  · have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have harg : 2 * Real.pi * ((b - 2 * a : ℤ) : ℝ) / ((2 * b : ℤ) : ℝ) =
        Real.pi - 2 * Real.pi * (a : ℝ) / (b : ℝ) := by push_cast; field_simp [hbR]
    have hs := sinQ1_spec (a := b - 2 * a) (b := 2 * b) (by omega) (by omega) (by omega)
    rwa [harg, Real.sin_pi_sub] at hs

private lemma cosH1_spec {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) (hh : 2 * a ≤ b) :
    ((cosH1 a b).1 : ℝ) / scD ≤ Real.cos (2 * Real.pi * (a : ℝ) / (b : ℝ)) ∧
    Real.cos (2 * Real.pi * (a : ℝ) / (b : ℝ)) ≤ ((cosH1 a b).2 : ℝ) / scD := by
  dsimp only [cosH1]; split_ifs with h
  · exact cosQ1_spec ha hb h
  · have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have harg : 2 * Real.pi * ((b - 2 * a : ℤ) : ℝ) / ((2 * b : ℤ) : ℝ) =
        Real.pi - 2 * Real.pi * (a : ℝ) / (b : ℝ) := by push_cast; field_simp [hbR]
    have hc := cosQ1_spec (a := b - 2 * a) (b := 2 * b) (by omega) (by omega) (by omega)
    rw [harg, Real.cos_pi_sub] at hc
    constructor <;> (push_cast; linarith [hc.1, hc.2])

private def sinUnit (a b : ℤ) : ℤ × ℤ :=
  if 2 * a ≤ b then sinH1 a b
  else match sinH1 (b - a) b with | (lo, hi) => (-hi, -lo)

private def cosUnit (a b : ℤ) : ℤ × ℤ :=
  if 2 * a ≤ b then cosH1 a b else cosH1 (b - a) b

private lemma sinUnit_spec {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) (hu : a ≤ b) :
    ((sinUnit a b).1 : ℝ) / scD ≤ Real.sin (2 * Real.pi * (a : ℝ) / (b : ℝ)) ∧
    Real.sin (2 * Real.pi * (a : ℝ) / (b : ℝ)) ≤ ((sinUnit a b).2 : ℝ) / scD := by
  dsimp only [sinUnit]; split_ifs with h
  · exact sinH1_spec ha hb h
  · have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have harg : 2 * Real.pi * ((b - a : ℤ) : ℝ) / (b : ℝ) =
        2 * Real.pi - 2 * Real.pi * (a : ℝ) / (b : ℝ) := by push_cast; field_simp [hbR]
    have hs := sinH1_spec (a := b - a) (b := b) (by omega) hb (by omega)
    rw [harg, Real.sin_two_pi_sub] at hs
    constructor <;> (push_cast; linarith [hs.1, hs.2])

private lemma cosUnit_spec {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) (hu : a ≤ b) :
    ((cosUnit a b).1 : ℝ) / scD ≤ Real.cos (2 * Real.pi * (a : ℝ) / (b : ℝ)) ∧
    Real.cos (2 * Real.pi * (a : ℝ) / (b : ℝ)) ≤ ((cosUnit a b).2 : ℝ) / scD := by
  dsimp only [cosUnit]; split_ifs with h
  · exact cosH1_spec ha hb h
  · have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have harg : 2 * Real.pi * ((b - a : ℤ) : ℝ) / (b : ℝ) =
        2 * Real.pi - 2 * Real.pi * (a : ℝ) / (b : ℝ) := by push_cast; field_simp [hbR]
    have hc := cosH1_spec (a := b - a) (b := b) (by omega) hb (by omega)
    rwa [harg, Real.cos_two_pi_sub] at hc

private def mulPosInt (slo shi flo fhi : ℤ) : ℤ × ℤ :=
  ((if 0 ≤ flo then slo * flo else shi * flo) / scD,
   ((if 0 ≤ fhi then shi * fhi else slo * fhi) + scD - 1) / scD)

private lemma mulPosInt_spec {slo shi flo fhi : ℤ} {sv fv : ℝ}
    (hs0 : 0 ≤ slo) (hs1 : (slo : ℝ) / scD ≤ sv) (hs2 : sv ≤ (shi : ℝ) / scD)
    (hf1 : (flo : ℝ) / scD ≤ fv) (hf2 : fv ≤ (fhi : ℝ) / scD) :
    ((mulPosInt slo shi flo fhi).1 : ℝ) / scD ≤ sv * fv ∧
    sv * fv ≤ ((mulPosInt slo shi flo fhi).2 : ℝ) / scD := by
  have hsv0 : 0 ≤ sv := (div_nonneg (by exact_mod_cast hs0) (by norm_num)).trans hs1
  have hDpos : (0 : ℤ) < scD := by decide
  dsimp only [mulPosInt]
  constructor
  · have h1 := int_ediv_le_div (a := if 0 ≤ flo then slo * flo else shi * flo) hDpos
    have h2 : (((if 0 ≤ flo then slo * flo else shi * flo : ℤ) : ℝ) / scD) / scD ≤
        sv * ((flo : ℝ) / scD) := by
      split_ifs with hf
      · have : (0 : ℝ) ≤ (flo : ℝ) := by exact_mod_cast hf
        push_cast; nlinarith
      · have : (flo : ℝ) ≤ 0 := by exact_mod_cast (show flo ≤ 0 by omega)
        push_cast; nlinarith
    exact (div_le_div_of_nonneg_right h1 (by norm_num)).trans
      (h2.trans (mul_le_mul_of_nonneg_left hf1 hsv0))
  · have h1 := div_le_int_cdiv (a := if 0 ≤ fhi then shi * fhi else slo * fhi) hDpos
    have h2 : sv * ((fhi : ℝ) / scD) ≤
        (((if 0 ≤ fhi then shi * fhi else slo * fhi : ℤ) : ℝ) / scD) / scD := by
      split_ifs with hf
      · have : (0 : ℝ) ≤ (fhi : ℝ) := by exact_mod_cast hf
        push_cast; nlinarith
      · have : (fhi : ℝ) ≤ 0 := by exact_mod_cast (show fhi ≤ 0 by omega)
        push_cast; nlinarith
    exact ((mul_le_mul_of_nonneg_left hf2 hsv0).trans h2).trans
      (div_le_div_of_nonneg_right h1 (by norm_num))

private def exam1StepElem (M Mnext i r : ℕ) (fB : ℤ × ℤ) : ℤ × ℤ :=
  match fB, sinUnit (r : ℤ) (M : ℤ), cosUnit ((i * M + r : ℕ) : ℤ) (Mnext : ℤ) with
  | (flo, fhi), (slo, shi), (qlo, qhi) =>
    let sLo : ℤ := if i < 2 then max 250 (500 + slo / 4) else max 250 (500 - (shi + 3) / 4)
    let sHi : ℤ := if i < 2 then min 750 (500 + (shi + 3) / 4) else min 750 (500 - slo / 4)
    match mulPosInt sLo sHi flo fhi with
    | (plo, phi) => (plo + qlo, phi + qhi)

private def mapBranch (M Mnext i : ℕ) : ℕ → List (ℤ × ℤ) → List (ℤ × ℤ)
  | _, [] => []
  | r, fB :: rest => exam1StepElem M Mnext i r fB :: mapBranch M Mnext i (r + 1) rest

private def exam1NextLevel (k : ℕ) (prev : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  let M : ℕ := 2 * 3 ^ k
  let Mnext : ℕ := 2 * 3 ^ (k + 1)
  mapBranch M Mnext 0 0 (prev.take M) ++
    mapBranch M Mnext 1 0 (prev.take M) ++
    mapBranch M Mnext 2 0 prev

private def exam1Level : ℕ → List (ℤ × ℤ)
  | 0 => [(2000, 2000), (-2000, -2000), (2000, 2000)]
  | k + 1 => exam1NextLevel k (exam1Level k)

private lemma mapBranch_length (M Mnext i r : ℕ) (l : List (ℤ × ℤ)) :
    (mapBranch M Mnext i r l).length = l.length := by
  induction l generalizing r with
  | nil => rfl
  | cons x xs ih => simp [mapBranch, ih]

private lemma mapBranch_getElem (M Mnext i r : ℕ) (l : List (ℤ × ℤ)) (idx : ℕ)
    (hidx : idx < l.length) :
    (mapBranch M Mnext i r l)[idx]'(by rw [mapBranch_length]; exact hidx) =
      exam1StepElem M Mnext i (r + idx) (l[idx]'hidx) := by
  induction l generalizing r idx with
  | nil => simp at hidx
  | cons x xs ih =>
    cases idx with
    | zero => simp [mapBranch]
    | succ idx =>
      simp only [mapBranch, List.getElem_cons_succ]
      rw [ih (r + 1) idx (by simpa using hidx)]
      congr 1; omega

private lemma exam1Level_length (k : ℕ) : (exam1Level k).length = 2 * 3 ^ k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [exam1Level, exam1NextLevel, List.length_append, mapBranch_length,
      List.length_take, ih]
    have hle : 2 * 3 ^ k ≤ 2 * 3 ^ k + 1 := Nat.le_succ _
    rw [min_eq_left hle, pow_succ]
    omega

private lemma exam1StepElem_spec {k i r : ℕ} (hi : i < 3) (hr : r ≤ 2 * 3 ^ k)
    {fB : ℤ × ℤ}
    (hf1 : (fB.1 : ℝ) / scD ≤ example61FIF.fif ((r : ℝ) / ((2 * 3 ^ k : ℕ) : ℝ)))
    (hf2 : example61FIF.fif ((r : ℝ) / ((2 * 3 ^ k : ℕ) : ℝ)) ≤ (fB.2 : ℝ) / scD) :
    let M := 2 * 3 ^ k
    let Mnext := 2 * 3 ^ (k + 1)
    let res := exam1StepElem M Mnext i r fB
    (res.1 : ℝ) / scD ≤ example61FIF.fif (((i * M + r : ℕ) : ℝ) / (Mnext : ℝ)) ∧
    example61FIF.fif (((i * M + r : ℕ) : ℝ) / (Mnext : ℝ)) ≤ (res.2 : ℝ) / scD := by
  set M : ℕ := 2 * 3 ^ k
  set Mnext : ℕ := 2 * 3 ^ (k + 1)
  have hMpos : 0 < M := by positivity
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hMnext_eq : Mnext = 3 * M := by dsimp only [M, Mnext]; rw [pow_succ]; ring
  have hm_le : i * M + r ≤ Mnext := by
    rw [hMnext_eq]
    have h1 : i * M ≤ 2 * M := Nat.mul_le_mul_right M (by omega)
    omega
  let iF : Fin example61FIF.N := ⟨i, hi⟩
  have hx_mem : ((r : ℝ) / (M : ℝ)) ∈ example61FIF.domainI := by
    rw [GenAffineFIF.domainI_def, example61FIF_x₀, example61FIF_xN]
    exact ⟨div_nonneg (Nat.cast_nonneg _) hMposR.le,
      (div_le_one hMposR).mpr (by exact_mod_cast hr)⟩
  have hL : example61FIF.LMap iF ((r : ℝ) / (M : ℝ)) =
      ((i * M + r : ℕ) : ℝ) / (Mnext : ℝ) := by
    rw [example61FIF_LMap_eq]
    have hMnR : (Mnext : ℝ) = 3 * (M : ℝ) := by exact_mod_cast hMnext_eq
    push_cast; rw [hMnR]; field_simp [hMposR.ne']; ring
  have hrec := example61FIF.fif_LMap iF hx_mem
  rw [hL] at hrec
  have hsin := sinUnit_spec (a := (r : ℤ)) (b := (M : ℤ)) (Int.natCast_nonneg r)
    (by exact_mod_cast hMpos) (by exact_mod_cast hr)
  have hq := cosUnit_spec (a := ((i * M + r : ℕ) : ℤ)) (b := (Mnext : ℤ))
    (Int.natCast_nonneg _) (by positivity) (by exact_mod_cast hm_le)
  have hq_eq : example61FIF.q iF ((r : ℝ) / (M : ℝ)) =
      Real.cos (2 * Real.pi * (((i * M + r : ℕ) : ℤ) : ℝ) / ((Mnext : ℤ) : ℝ)) := by
    change Real.cos (2 * Real.pi * ((r : ℝ) / (M : ℝ) + (i : ℝ)) / 3) = _
    congr 1
    have hMnR : (Mnext : ℝ) = 3 * (M : ℝ) := by exact_mod_cast hMnext_eq
    push_cast; rw [hMnR]; field_simp [hMposR.ne']; ring
  have hsin_eq : Real.sin (2 * Real.pi * ((r : ℝ) / (M : ℝ))) =
      Real.sin (2 * Real.pi * ((r : ℤ) : ℝ) / ((M : ℤ) : ℝ)) := by
    congr 1; simp only [Int.cast_natCast]; ring
  rcases fB with ⟨flo, fhi⟩
  rcases hsinB : sinUnit (r : ℤ) (M : ℤ) with ⟨slo, shi⟩
  rcases hqB : cosUnit ((i * M + r : ℕ) : ℤ) (Mnext : ℤ) with ⟨qlo, qhi⟩
  rw [hsinB] at hsin
  rw [hqB] at hq
  dsimp only [exam1StepElem]
  rw [hsinB, hqB]
  set sLo : ℤ := if i < 2 then max 250 (500 + slo / 4) else max 250 (500 - (shi + 3) / 4)
  set sHi : ℤ := if i < 2 then min 750 (500 + (shi + 3) / 4) else min 750 (500 - slo / 4)
  have hs0 : 0 ≤ sLo := by dsimp only [sLo]; split_ifs <;> omega
  have hSbd : (sLo : ℝ) / scD ≤ example61FIF.S iF ((r : ℝ) / (M : ℝ)) ∧
      example61FIF.S iF ((r : ℝ) / (M : ℝ)) ≤ (sHi : ℝ) / scD := by
    have h4pos : (0 : ℤ) < 4 := by decide
    have h1000 : (0 : ℝ) < 1000 := by norm_num
    have hlo4 : ((slo / 4 : ℤ) : ℝ) ≤ (slo : ℝ) / 4 := int_ediv_le_div (a := slo) h4pos
    have hhi4 : (shi : ℝ) / 4 ≤ (((shi + 3) / 4 : ℤ) : ℝ) := by
      rw [show shi + 3 = shi + 4 - 1 by omega]; exact div_le_int_cdiv (a := shi) h4pos
    have hsinLo : -1 ≤ Real.sin (2 * Real.pi * (r : ℝ) / (M : ℝ)) := Real.neg_one_le_sin _
    have hsinHi : Real.sin (2 * Real.pi * (r : ℝ) / (M : ℝ)) ≤ 1 := Real.sin_le_one _
    push_cast at hsin
    rw [example61FIF_S_eq, hsin_eq]
    push_cast
    dsimp only [sLo, sHi, iF]
    split_ifs with hlt
    · constructor
      · rw [div_le_iff₀ h1000, Int.cast_max]
        refine max_le (by norm_num; linarith) ?_
        push_cast; linarith [hsin.1, hlo4]
      · rw [le_div_iff₀ h1000, Int.cast_min]
        refine le_min (by norm_num; linarith) ?_
        push_cast; linarith [hsin.2, hhi4]
    · constructor
      · rw [div_le_iff₀ h1000, Int.cast_max]
        refine max_le (by norm_num; linarith) ?_
        push_cast; linarith [hsin.2, hhi4]
      · rw [le_div_iff₀ h1000, Int.cast_min]
        refine le_min (by norm_num; linarith) ?_
        push_cast; linarith [hsin.1, hlo4]
  have hmul := mulPosInt_spec hs0 hSbd.1 hSbd.2 hf1 hf2
  rcases hmulB : mulPosInt sLo sHi flo fhi with ⟨plo, phi⟩
  rw [hmulB] at hmul
  rw [hrec, hq_eq]
  push_cast at hq ⊢
  constructor <;> linarith [hmul.1, hmul.2, hq.1, hq.2]

private lemma exam1Level_spec (k : ℕ) :
    ∀ (m : ℕ) (hm : m < (exam1Level k).length),
      (((exam1Level k)[m]'hm).1 : ℝ) / scD ≤
        example61FIF.fif ((m : ℝ) / ((2 * 3 ^ k : ℕ) : ℝ)) ∧
      example61FIF.fif ((m : ℝ) / ((2 * 3 ^ k : ℕ) : ℝ)) ≤
        (((exam1Level k)[m]'hm).2 : ℝ) / scD := by
  induction k with
  | zero =>
    intro m hm
    rcases (by have : m < 3 := hm; omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · simp only [exam1Level, List.getElem_cons_zero, Nat.cast_zero, zero_div,
        example61FIF_fif_zero]; norm_num
    · simp only [exam1Level, List.getElem_cons_succ, List.getElem_cons_zero, Nat.cast_one,
        pow_zero, mul_one, Nat.cast_ofNat]; rw [example61FIF_fif_half]; norm_num
    · simp only [exam1Level, List.getElem_cons_succ, List.getElem_cons_zero, pow_zero, mul_one,
        Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0)]
      rw [example61FIF_fif_one]; norm_num
  | succ k ih =>
    intro m hm
    set M : ℕ := 2 * 3 ^ k
    set Mnext : ℕ := 2 * 3 ^ (k + 1)
    have hlen : (exam1Level k).length = M + 1 := exam1Level_length k
    have htake : ((exam1Level k).take M).length = M := by
      rw [List.length_take, hlen]; exact min_eq_left (Nat.le_succ M)
    have hb0 : (mapBranch M Mnext 0 0 ((exam1Level k).take M)).length = M := by
      rw [mapBranch_length, htake]
    have hb1 : (mapBranch M Mnext 1 0 ((exam1Level k).take M)).length = M := by
      rw [mapBranch_length, htake]
    have hm_lt : m < 3 * M + 1 := by
      have hlen1 := exam1Level_length (k + 1)
      have h3M : 2 * 3 ^ (k + 1) = 3 * M := by dsimp only [M]; rw [pow_succ]; ring
      omega
    simp only [exam1Level, exam1NextLevel] at hm ⊢
    by_cases hm0 : m < M
    · have hget : (mapBranch M Mnext 0 0 ((exam1Level k).take M) ++
          mapBranch M Mnext 1 0 ((exam1Level k).take M) ++
          mapBranch M Mnext 2 0 (exam1Level k))[m]'hm =
          exam1StepElem M Mnext 0 m ((exam1Level k)[m]'(by omega)) := by
        rw [List.getElem_append_left (by rw [List.length_append, hb0, hb1]; omega),
          List.getElem_append_left (by rw [hb0]; omega),
          mapBranch_getElem _ _ _ _ _ _ (by rw [htake]; omega), List.getElem_take, zero_add]
      rw [hget]
      have hih := ih m (by omega)
      have hres := exam1StepElem_spec (k := k) (i := 0) (r := m) (by decide) (by omega) hih.1 hih.2
      dsimp only at hres
      rwa [zero_mul, zero_add] at hres
    · by_cases hm1 : m < 2 * M
      · have hget : (mapBranch M Mnext 0 0 ((exam1Level k).take M) ++
            mapBranch M Mnext 1 0 ((exam1Level k).take M) ++
            mapBranch M Mnext 2 0 (exam1Level k))[m]'hm =
            exam1StepElem M Mnext 1 (m - M) ((exam1Level k)[m - M]'(by omega)) := by
          rw [List.getElem_append_left (by rw [List.length_append, hb0, hb1]; omega),
            List.getElem_append_right (by rw [hb0]; omega)]
          simp only [hb0]
          rw [mapBranch_getElem _ _ _ _ _ _ (by rw [htake]; omega), List.getElem_take, zero_add]
        rw [hget]
        have hih := ih (m - M) (by omega)
        have hres := exam1StepElem_spec (k := k) (i := 1) (r := m - M) (by decide) (by omega)
          hih.1 hih.2
        dsimp only at hres
        rwa [show 1 * (2 * 3 ^ k) + (m - M) = m by omega] at hres
      · have hget : (mapBranch M Mnext 0 0 ((exam1Level k).take M) ++
            mapBranch M Mnext 1 0 ((exam1Level k).take M) ++
            mapBranch M Mnext 2 0 (exam1Level k))[m]'hm =
            exam1StepElem M Mnext 2 (m - 2 * M) ((exam1Level k)[m - 2 * M]'(by omega)) := by
          rw [List.getElem_append_right (by rw [List.length_append, hb0, hb1]; omega)]
          simp only [List.length_append, hb0, hb1, show M + M = 2 * M by omega]
          rw [mapBranch_getElem _ _ _ _ _ _ (by omega), zero_add]
        rw [hget]
        have hih := ih (m - 2 * M) (by omega)
        have hres := exam1StepElem_spec (k := k) (i := 2) (r := m - 2 * M) (by decide) (by omega)
          hih.1 hih.2
        dsimp only at hres
        rwa [show 2 * (2 * 3 ^ k) + (m - 2 * M) = m by omega] at hres

private def intGap (a b : ℤ × ℤ) : ℤ := max 0 (max (a.1 - b.2) (b.1 - a.2))

private lemma intGap_le_abs_sub {a b : ℤ × ℤ} {u v : ℝ}
    (ha1 : (a.1 : ℝ) / scD ≤ u) (ha2 : u ≤ (a.2 : ℝ) / scD)
    (hb1 : (b.1 : ℝ) / scD ≤ v) (hb2 : v ≤ (b.2 : ℝ) / scD) :
    (intGap a b : ℝ) / scD ≤ |u - v| := by
  have hscDpos : (0 : ℝ) < (scD : ℝ) := by norm_num
  dsimp only [intGap]
  rw [div_le_iff₀ hscDpos, Int.cast_max, Int.cast_max, Int.cast_zero]
  refine max_le (by positivity) (max_le ?_ ?_)
  · push_cast; linarith [le_abs_self (u - v)]
  · push_cast; linarith [neg_le_abs (u - v)]

private def triGap (a m b : ℤ × ℤ) : ℤ := max (intGap a m) (max (intGap b m) (intGap a b))

private def sumTri (g : ℕ → ℤ × ℤ → ℤ × ℤ → ℤ × ℤ → ℤ) : ℕ → List (ℤ × ℤ) → ℤ
  | r, a :: m :: b :: rest => g r a m b + sumTri g (r + 2) (b :: rest)
  | _, _ => 0

private lemma sumTri_eq_sum (g : ℕ → ℤ × ℤ → ℤ × ℤ → ℤ × ℤ → ℤ)
    (r : ℕ) (l : List (ℤ × ℤ)) (n : ℕ) (hlen : l.length = 2 * n + 1) :
    sumTri g r l = ∑ j : Fin n,
      g (r + 2 * j.1) (l[2 * j.1]'(by omega)) (l[2 * j.1 + 1]'(by omega))
        (l[2 * j.1 + 2]'(by omega)) := by
  induction n generalizing r l with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨m, rest⟩⟩
    · simp at hlen
    · simp [sumTri]
    · simp at hlen
  | succ n ih =>
    rcases l with _ | ⟨a, _ | ⟨m, _ | ⟨b, rest⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp only [sumTri]
      rw [ih (r + 2) (b :: rest) (by simp at hlen ⊢; omega), Fin.sum_univ_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : r + 2 + 2 * j.1 = r + 2 * (j.1 + 1) := by omega
      simp [Nat.mul_add, h1]

private def sumOscBranch (i : ℕ) : ℕ → List (ℤ × ℤ) → ℤ :=
  sumTri fun r a m b ↦
    triGap (exam1StepElem 54 162 i r a) (exam1StepElem 54 162 i (r + 1) m)
      (exam1StepElem 54 162 i (r + 2) b)

private lemma sumOscBranch_eq_sum (i r : ℕ) (l : List (ℤ × ℤ)) (n : ℕ)
    (hlen : l.length = 2 * n + 1) :
    sumOscBranch i r l = ∑ j : Fin n,
      triGap (exam1StepElem 54 162 i (r + 2 * j.1) (l[2 * j.1]'(by omega)))
        (exam1StepElem 54 162 i (r + 2 * j.1 + 1) (l[2 * j.1 + 1]'(by omega)))
        (exam1StepElem 54 162 i (r + 2 * j.1 + 2) (l[2 * j.1 + 2]'(by omega))) :=
  sumTri_eq_sum _ r l n hlen

private def exam1L1 : List (ℤ × ℤ) := [
  (1998, 2002), (-506, -494), (494, 506), (-2002, -1998), (494, 506), (-506, -494), (1998, 2002)]

private def exam1L2 : List (ℤ × ℤ) := [
  (1997, 2004), (574, 589), (1094, 1133), (-508, -493), (309, 323), (-323, -309), (493, 508),
  (-1133, -1094), (-589, -574), (-2004, -1997), (-802, -792), (-915, -881), (493, 508),
  (-323, -309), (309, 323), (-508, -493), (1094, 1133), (574, 589), (1997, 2004)]

private def exam1L3_0 : List (ℤ × ℤ) := [
  (1996, 2005), (1327, 1341), (1691, 1726), (572, 589), (1118, 1137), (582, 608), (1094, 1135),
  (-71, -32), (246, 266), (-509, -492), (58, 73), (-31, -7), (309, 324), (-29, -16), (16, 29),
  (-324, -309), (79, 105), (-163, -146)]

private def exam1L3_1 : List (ℤ × ℤ) := [
  (492, 509), (-266, -246), (32, 71), (-1135, -1094), (-608, -582), (-1137, -1118),
  (-589, -572), (-1726, -1691), (-1341, -1327), (-2005, -1996), (-1329, -1319), (-1288, -1268),
  (-802, -791), (-978, -966), (-760, -741), (-916, -881), (-319, -293), (-364, -346)]

private def exam1L3_2 : List (ℤ × ℤ) := [
  (492, 509), (-163, -146), (79, 105), (-324, -309), (16, 29), (-29, -16), (309, 324),
  (-105, -79), (146, 163), (-509, -492), (121, 139), (74, 108), (1094, 1135), (582, 608),
  (1118, 1137), (572, 589), (1691, 1726), (1327, 1341), (1996, 2005)]

private lemma exam1Level_one_eq : exam1Level 1 = exam1L1 := by decide
private lemma exam1Level_two_eq : exam1Level 2 = exam1L2 := by
  change exam1NextLevel 1 (exam1Level 1) = exam1L2; rw [exam1Level_one_eq]; decide
private lemma exam1Level_three_eq : exam1Level 3 = exam1L3_0 ++ exam1L3_1 ++ exam1L3_2 := by
  change exam1NextLevel 2 (exam1Level 2) = _; rw [exam1Level_two_eq]
  have h0 : mapBranch 18 54 0 0 (exam1L2.take 18) = exam1L3_0 := by decide
  have h1 : mapBranch 18 54 1 0 (exam1L2.take 18) = exam1L3_1 := by decide
  have h2 : mapBranch 18 54 2 0 exam1L2 = exam1L3_2 := by decide
  change mapBranch 18 54 0 0 (exam1L2.take 18) ++ mapBranch 18 54 1 0 (exam1L2.take 18) ++
    mapBranch 18 54 2 0 exam1L2 = _
  rw [h0, h1, h2]

private lemma exam1Osc4_branch0 : 8600 < sumOscBranch 0 0 (exam1Level 3) := by
  rw [exam1Level_three_eq]; decide
private lemma exam1Osc4_branch1 : 9100 < sumOscBranch 1 0 (exam1Level 3) := by
  rw [exam1Level_three_eq]; decide
private lemma exam1Osc4_branch2 : 8200 < sumOscBranch 2 0 (exam1Level 3) := by
  rw [exam1Level_three_eq]; decide

/-- Certified lower bound $8\pi < O_6(f, [0, 1])$ for `example61FIF`. -/
theorem example61FIF_oscSum_six_gt_eight_pi :
    8 * Real.pi < oscSum 3 example61FIF.fif 0 1 6 := by
  have h4 : 8 * Real.pi < oscSum 3 example61FIF.fif 0 1 4 := by
    rw [oscSum_def]
    have hlen3 : (exam1Level 3).length = 2 * 27 + 1 := exam1Level_length 3
    have hscDpos : (0 : ℝ) < (scD : ℝ) := by norm_num
    have hbdd : ∀ k : Fin (3 ^ 4),
        Bornology.IsBounded (example61FIF.fif '' subIcc 3 0 1 4 k) := fun k ↦
      ((isCompact_subIcc 3 0 1 4 k).image_of_continuousOn
        (example61FIF.continuousOn_fif.mono
          (subIcc_subset_Icc (by decide : 0 < 3) zero_le_one 4 k))).isBounded
    have hterm : ∀ (i : Fin 3) (j : Fin 27),
        (triGap
          (exam1StepElem 54 162 i.1 (2 * j.1) ((exam1Level 3)[2 * j.1]'(by omega)))
          (exam1StepElem 54 162 i.1 (2 * j.1 + 1) ((exam1Level 3)[2 * j.1 + 1]'(by omega)))
          (exam1StepElem 54 162 i.1 (2 * j.1 + 2) ((exam1Level 3)[2 * j.1 + 2]'(by omega))) : ℝ) /
          scD ≤ osc example61FIF.fif (subIcc 3 0 1 4 ⟨27 * i.1 + j.1, by omega⟩) := by
      intro i j
      let idx : Fin (3 ^ 4) := ⟨27 * i.1 + j.1, by omega⟩
      have hmem : ∀ d : ℕ, d ≤ 2 →
          ((i.1 * 54 + (2 * j.1 + d) : ℕ) : ℝ) / (162 : ℝ) ∈ subIcc 3 0 1 4 idx := fun d hd ↦ by
        rw [subIcc_def]; simp only [zero_add, sub_zero, mul_one, mem_Icc, idx]
        have hdR : (d : ℝ) ≤ 2 := by exact_mod_cast hd
        constructor <;> (push_cast; linarith)
      have ha3 := exam1Level_spec 3 (2 * j.1) (by omega)
      have hm3 := exam1Level_spec 3 (2 * j.1 + 1) (by omega)
      have hb3 := exam1Level_spec 3 (2 * j.1 + 2) (by omega)
      have haB := exam1StepElem_spec (k := 3) (i := i.1) (r := 2 * j.1) i.isLt (by omega)
        ha3.1 ha3.2
      have hmB := exam1StepElem_spec (k := 3) (i := i.1) (r := 2 * j.1 + 1) i.isLt (by omega)
        hm3.1 hm3.2
      have hbB := exam1StepElem_spec (k := 3) (i := i.1) (r := 2 * j.1 + 2) i.isLt (by omega)
        hb3.1 hb3.2
      dsimp only [triGap]
      rw [div_le_iff₀ hscDpos, Int.cast_max, Int.cast_max]
      refine max_le ?_ (max_le ?_ ?_)
      · rw [← div_le_iff₀ hscDpos]
        exact (intGap_le_abs_sub haB.1 haB.2 hmB.1 hmB.2).trans
          (abs_sub_le_osc (hbdd idx) (by simpa using hmem 0 (by decide)) (hmem 1 (by decide)))
      · rw [← div_le_iff₀ hscDpos]
        exact (intGap_le_abs_sub hbB.1 hbB.2 hmB.1 hmB.2).trans
          (abs_sub_le_osc (hbdd idx) (hmem 2 (by decide)) (hmem 1 (by decide)))
      · rw [← div_le_iff₀ hscDpos]
        exact (intGap_le_abs_sub haB.1 haB.2 hbB.1 hbB.2).trans
          (abs_sub_le_osc (hbdd idx) (by simpa using hmem 0 (by decide)) (hmem 2 (by decide)))
    let e : Fin 3 × Fin 27 ≃ Fin (3 ^ 4) :=
      { toFun := fun p ↦ ⟨27 * p.1.1 + p.2.1, by omega⟩
        invFun := fun k ↦ (⟨k.1 / 27, by omega⟩, ⟨k.1 % 27, by omega⟩)
        left_inv := fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ by apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
        right_inv := fun ⟨k, hk⟩ ↦ by apply Fin.ext; dsimp; omega }
    have hsum : (∑ i : Fin 3, (sumOscBranch i.1 0 (exam1Level 3) : ℝ)) / scD ≤
        ∑ k : Fin (3 ^ 4), osc example61FIF.fif (subIcc 3 0 1 4 k) := by
      rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [sumOscBranch_eq_sum i.1 0 (exam1Level 3) 27 hlen3, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simpa only [zero_add, e, Equiv.coe_fn_mk] using hterm i j
    have htot : (25900 : ℝ) < ∑ i : Fin 3, (sumOscBranch i.1 0 (exam1Level 3) : ℝ) := by
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      have h0 : (8600 : ℝ) < (sumOscBranch 0 0 (exam1Level 3) : ℝ) := by
        exact_mod_cast exam1Osc4_branch0
      have h1 : (9100 : ℝ) < (sumOscBranch 1 0 (exam1Level 3) : ℝ) := by
        exact_mod_cast exam1Osc4_branch1
      have h2 : (8200 : ℝ) < (sumOscBranch 2 0 (exam1Level 3) : ℝ) := by
        exact_mod_cast exam1Osc4_branch2
      linarith
    have hgt : (25900 : ℝ) / scD <
        (∑ i : Fin 3, (sumOscBranch i.1 0 (exam1Level 3) : ℝ)) / scD :=
      div_lt_div_of_pos_right htot hscDpos
    have hpi : 8 * Real.pi < (25900 : ℝ) / scD := by
      change 8 * Real.pi < (25900 : ℝ) / 1000; linarith [Real.pi_lt_d4]
    exact hpi.trans (hgt.trans_le hsum)
  exact h4.trans_le (oscSum_mono (by decide : 0 < 3) zero_le_one example61FIF.continuousOn_fif
    (by decide : 4 ≤ 6))

/-- The FIF of `example61FIF` has infinite total variation on $[0, 1]$. -/
theorem example61FIF_eVariationOn_eq_top :
    eVariationOn example61FIF.fif example61FIF.domainI = ⊤ := by
  have hγ1 : 1 < example61FIF.gammaInf := by rw [example61FIF_gammaInf]; norm_num
  have hsign : (∀ i : Fin example61FIF.N, ∀ x ∈ example61FIF.domainI, 0 ≤ example61FIF.S i x) ∨
      (∀ i : Fin example61FIF.N, ∀ x ∈ example61FIF.domainI, example61FIF.S i x ≤ 0) :=
    Or.inl fun i x hx ↦ (example61FIF_S_pos i x hx).le
  have hvarγ : (eVariationOn example61FIF.sumFunc example61FIF.domainI).toReal ≤ Real.pi / 2 := by
    let K : ℝ≥0 := ⟨Real.pi / 2, by positivity⟩
    have hlip : LipschitzWith K example61FIF.sumFunc :=
      LipschitzWith.of_dist_le_mul fun x y ↦ example61FIF_sumFunc_lip x y
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [GenAffineFIF.domainI_def, example61FIF_x₀, example61FIF_xN]
    exact (eVariationOn_le_of_lipschitzWith hlip 0 1).trans_eq
      (by rw [sub_zero, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_coe_nnreal]; rfl)
  rw [example61FIF.eVariationOn_fif_eq_top_iff_of_nonneg_S hγ1 hsign]
  refine ⟨6, by decide, ?_⟩
  have hvarQ : eVariationOn (fun x ↦ ∑ i : Fin example61FIF.N, example61FIF.q i x)
      example61FIF.domainI = 0 := (eVariationOn.eq_zero_iff _).mpr fun x _ y _ ↦ by
    have hx : ∑ i : Fin example61FIF.N, example61FIF.q i x = 0 := example61FIF_sum_q_eq_zero x
    have hy : ∑ i : Fin example61FIF.N, example61FIF.q i y = 0 := example61FIF_sum_q_eq_zero y
    simp [hx, hy]
  rw [hvarQ, ENNReal.toReal_zero, add_zero, example61FIF_gammaInf]
  have h1 : example61FIF.maxAbsF *
      (eVariationOn example61FIF.sumFunc example61FIF.domainI).toReal ≤ 4 * (Real.pi / 2) :=
    mul_le_mul example61FIF_maxAbsF_le_four hvarγ ENNReal.toReal_nonneg (by norm_num)
  have h2 : example61FIF.maxAbsF *
      (eVariationOn example61FIF.sumFunc example61FIF.domainI).toReal /
      ((5 / 4 : ℝ) - 1) ≤ 8 * Real.pi := by
    rw [show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num, div_div_eq_mul_div, div_one]; linarith
  exact h2.trans_lt example61FIF_oscSum_six_gt_eight_pi

/-! ### Exact Level-$1$ Vertical Scaling Matrices $\overline{M}_1$ and $\underline{M}_1$ -/

private lemma sin_two_pi_on_first_third {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 3)) :
    0 ≤ Real.sin (2 * Real.pi * x) ∧ Real.sin (2 * Real.pi * x) ≤ 1 :=
  ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hx.1])
    (by nlinarith [Real.pi_pos, hx.2]), Real.sin_le_one _⟩

private lemma sin_two_pi_on_middle_third {x : ℝ} (hx : x ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    -(Real.sqrt 3 / 2) ≤ Real.sin (2 * Real.pi * x) ∧
    Real.sin (2 * Real.pi * x) ≤ Real.sqrt 3 / 2 := by
  have h1 : Real.pi - 2 * Real.pi * x ∈ Icc (-(Real.pi / 3)) (Real.pi / 3) :=
    ⟨by nlinarith [Real.pi_pos, hx.2], by nlinarith [Real.pi_pos, hx.1]⟩
  rw [← Real.sin_pi_sub (2 * Real.pi * x)]
  refine ⟨?_, ?_⟩
  · simpa [Real.sin_neg, Real.sin_pi_div_three] using Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos, h1.2]) h1.1
  · simpa [Real.sin_pi_div_three] using Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, h1.1]) (by linarith [Real.pi_pos]) h1.2

private lemma sin_two_pi_on_last_third {x : ℝ} (hx : x ∈ Icc (2 / 3 : ℝ) 1) :
    -1 ≤ Real.sin (2 * Real.pi * x) ∧ Real.sin (2 * Real.pi * x) ≤ 0 := by
  have h := sin_two_pi_on_first_third (x := 1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [show 2 * Real.pi * (1 - x) = 2 * Real.pi - 2 * Real.pi * x by ring,
    Real.sin_two_pi_sub] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

private lemma sin_range_on_subIcc (j : Fin (example61FIF.N ^ 1)) :
    let lo : ℝ := if j.1 = 0 then 0 else if j.1 = 1 then -(Real.sqrt 3 / 2) else -1
    let hi : ℝ := if j.1 = 0 then 1 else if j.1 = 1 then Real.sqrt 3 / 2 else 0
    (∀ x ∈ subIcc example61FIF.N example61FIF.x₀ example61FIF.xN 1 j,
      lo ≤ Real.sin (2 * Real.pi * x) ∧ Real.sin (2 * Real.pi * x) ≤ hi) ∧
    (∃ x ∈ subIcc example61FIF.N example61FIF.x₀ example61FIF.xN 1 j,
      Real.sin (2 * Real.pi * x) = lo) ∧
    (∃ x ∈ subIcc example61FIF.N example61FIF.x₀ example61FIF.xN 1 j,
      Real.sin (2 * Real.pi * x) = hi) := by
  have hj : j.1 < 3 := j.isLt
  have hsub : subIcc example61FIF.N example61FIF.x₀ example61FIF.xN 1 j =
      Icc ((j.1 : ℝ) / 3) (((j.1 : ℝ) + 1) / 3) := by
    have hN : (example61FIF.N : ℝ) = 3 := rfl
    rw [subIcc_def, example61FIF_x₀, example61FIF_xN, hN]; simp
  rw [hsub]
  rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) with h | h | h <;> simp only [h]
  · norm_num
    refine ⟨fun x hx1 hx2 ↦ sin_two_pi_on_first_third ⟨hx1, hx2⟩,
      ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩, ⟨1 / 4, ⟨by norm_num, by norm_num⟩, by
        rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]⟩⟩
  · norm_num
    refine ⟨fun x hx1 hx2 ↦ sin_two_pi_on_middle_third ⟨hx1, hx2⟩,
      ⟨2 / 3, ⟨by norm_num, le_rfl⟩, by
        rw [show 2 * Real.pi * (2 / 3 : ℝ) = Real.pi / 3 + Real.pi by ring,
          Real.sin_add_pi, Real.sin_pi_div_three]⟩,
      ⟨1 / 3, ⟨le_rfl, by norm_num⟩, by
        rw [show 2 * Real.pi * (1 / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
          Real.sin_pi_sub, Real.sin_pi_div_three]⟩⟩
  · norm_num
    refine ⟨fun x hx1 hx2 ↦ sin_two_pi_on_last_third ⟨hx1, hx2⟩,
      ⟨3 / 4, ⟨by norm_num, by norm_num⟩, by
        rw [show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring,
          Real.sin_add_pi, Real.sin_pi_div_two]⟩,
      ⟨1, ⟨by norm_num, le_rfl⟩, by simp [Real.sin_two_pi]⟩⟩

private lemma example61FIF_abs_S_eq (i : Fin example61FIF.N) (x : ℝ) :
    |example61FIF.S i x| =
      if i.1 < 2 then 1 / 2 + Real.sin (2 * Real.pi * x) / 4
      else 1 / 2 - Real.sin (2 * Real.pi * x) / 4 := by
  rw [example61FIF_S_eq, abs_of_nonneg]
  split_ifs <;>
    linarith [Real.neg_one_le_sin (2 * Real.pi * x), Real.sin_le_one (2 * Real.pi * x)]

private lemma example61FIF_sBar_one_formula (i : Fin example61FIF.N)
    (j : Fin (example61FIF.N ^ 1)) :
    let lo : ℝ := if j.1 = 0 then 0 else if j.1 = 1 then -(Real.sqrt 3 / 2) else -1
    let hi : ℝ := if j.1 = 0 then 1 else if j.1 = 1 then Real.sqrt 3 / 2 else 0
    example61FIF.sBar 1 i j = if i.1 < 2 then 1 / 2 + hi / 4 else 1 / 2 - lo / 4 := by
  obtain ⟨hbds, ⟨xlo, hxlo, hsinlo⟩, ⟨xhi, hxhi, hsinhi⟩⟩ := sin_range_on_subIcc j
  dsimp only; by_cases hi2 : i.1 < 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hi2).elim)]; refine le_antisymm ?_ ?_
    · obtain ⟨x, hx, hEq⟩ := example61FIF.exists_eq_sBar 1 i j
      rw [← hEq, example61FIF_abs_S_eq, ite_eq_left_iff.mpr (fun h ↦ (h hi2).elim)]
      linarith [(hbds x hx).2]
    · have hle := example61FIF.abs_S_le_sBar (i := i) hxhi
      rwa [example61FIF_abs_S_eq, ite_eq_left_iff.mpr (fun h ↦ (h hi2).elim), hsinhi] at hle
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hi2 h).elim)]; refine le_antisymm ?_ ?_
    · obtain ⟨x, hx, hEq⟩ := example61FIF.exists_eq_sBar 1 i j
      rw [← hEq, example61FIF_abs_S_eq, ite_eq_right_iff.mpr (fun h ↦ (hi2 h).elim)]
      linarith [(hbds x hx).1]
    · have hle := example61FIF.abs_S_le_sBar (i := i) hxlo
      rwa [example61FIF_abs_S_eq, ite_eq_right_iff.mpr (fun h ↦ (hi2 h).elim), hsinlo] at hle

private lemma example61FIF_sUnder_one_formula (i : Fin example61FIF.N)
    (j : Fin (example61FIF.N ^ 1)) :
    let lo : ℝ := if j.1 = 0 then 0 else if j.1 = 1 then -(Real.sqrt 3 / 2) else -1
    let hi : ℝ := if j.1 = 0 then 1 else if j.1 = 1 then Real.sqrt 3 / 2 else 0
    example61FIF.sUnder 1 i j = if i.1 < 2 then 1 / 2 + lo / 4 else 1 / 2 - hi / 4 := by
  obtain ⟨hbds, ⟨xlo, hxlo, hsinlo⟩, ⟨xhi, hxhi, hsinhi⟩⟩ := sin_range_on_subIcc j
  dsimp only; by_cases hi2 : i.1 < 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hi2).elim)]; refine le_antisymm ?_ ?_
    · have hle := example61FIF.sUnder_le_abs_S (i := i) hxlo
      rwa [example61FIF_abs_S_eq, ite_eq_left_iff.mpr (fun h ↦ (h hi2).elim), hsinlo] at hle
    · obtain ⟨x, hx, hEq⟩ := example61FIF.exists_eq_sUnder 1 i j
      rw [← hEq, example61FIF_abs_S_eq, ite_eq_left_iff.mpr (fun h ↦ (h hi2).elim)]
      linarith [(hbds x hx).1]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hi2 h).elim)]; refine le_antisymm ?_ ?_
    · have hle := example61FIF.sUnder_le_abs_S (i := i) hxhi
      rwa [example61FIF_abs_S_eq, ite_eq_right_iff.mpr (fun h ↦ (hi2 h).elim), hsinhi] at hle
    · obtain ⟨x, hx, hEq⟩ := example61FIF.exists_eq_sUnder 1 i j
      rw [← hEq, example61FIF_abs_S_eq, ite_eq_right_iff.mpr (fun h ↦ (hi2 h).elim)]
      linarith [(hbds x hx).2]

/-- Exact level-$1$ upper vertical scaling matrix $\overline{M}_1$ of `example61FIF`. -/
theorem example61FIF_upperMat_one :
    example61FIF.upperMat 1 le_rfl =
      Matrix.of fun r j : Fin 3 ↦
        if r.1 < 2 then
          if j.1 = 0 then (3 / 4 : ℝ) else if j.1 = 1 then 1 / 2 + Real.sqrt 3 / 8 else 1 / 2
        else
          if j.1 = 0 then (1 / 2 : ℝ) else if j.1 = 1 then 1 / 2 + Real.sqrt 3 / 8 else 3 / 4 := by
  ext r j
  have hcond : j.1 / example61FIF.N = r.1 % example61FIF.N ^ (1 - 1) := by
    have hj : j.1 < 3 := j.isLt; change j.1 / 3 = r.1 % 3 ^ 0; omega
  have hdiv : r.1 / example61FIF.N ^ (1 - 1) = r.1 := by change r.1 / 3 ^ 0 = r.1; omega
  rw [GenAffineFIF.upperMat_apply, ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim),
    example61FIF_sBar_one_formula]
  simp only [hdiv]
  have htab : ∀ r' j' : Fin 3,
      (if r'.1 < 2 then 1 / 2 + (if j'.1 = 0 then (1 : ℝ) else if j'.1 = 1 then Real.sqrt 3 / 2
        else 0) / 4
      else 1 / 2 - (if j'.1 = 0 then (0 : ℝ) else if j'.1 = 1 then -(Real.sqrt 3 / 2)
        else -1) / 4) =
      if r'.1 < 2 then
        if j'.1 = 0 then (3 / 4 : ℝ) else if j'.1 = 1 then 1 / 2 + Real.sqrt 3 / 8 else 1 / 2
      else
        if j'.1 = 0 then (1 / 2 : ℝ) else if j'.1 = 1 then 1 / 2 + Real.sqrt 3 / 8 else 3 / 4 := by
    intro r' j'; fin_cases r' <;> fin_cases j' <;> simp <;> ring
  exact htab ⟨r.1, r.isLt⟩ ⟨j.1, j.isLt⟩

/-- Exact level-$1$ lower vertical scaling matrix $\underline{M}_1$ of `example61FIF`. -/
theorem example61FIF_lowerMat_one :
    example61FIF.lowerMat 1 le_rfl =
      Matrix.of fun r j : Fin 3 ↦
        if r.1 < 2 then
          if j.1 = 0 then (1 / 2 : ℝ) else if j.1 = 1 then 1 / 2 - Real.sqrt 3 / 8 else 1 / 4
        else
          if j.1 = 0 then (1 / 4 : ℝ) else if j.1 = 1 then 1 / 2 - Real.sqrt 3 / 8 else 1 / 2 := by
  ext r j
  have hcond : j.1 / example61FIF.N = r.1 % example61FIF.N ^ (1 - 1) := by
    have hj : j.1 < 3 := j.isLt; change j.1 / 3 = r.1 % 3 ^ 0; omega
  have hdiv : r.1 / example61FIF.N ^ (1 - 1) = r.1 := by change r.1 / 3 ^ 0 = r.1; omega
  rw [GenAffineFIF.lowerMat_apply, ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim),
    example61FIF_sUnder_one_formula]
  simp only [hdiv]
  have htab : ∀ r' j' : Fin 3,
      (if r'.1 < 2 then 1 / 2 + (if j'.1 = 0 then (0 : ℝ) else if j'.1 = 1 then -(Real.sqrt 3 / 2)
        else -1) / 4
      else 1 / 2 - (if j'.1 = 0 then (1 : ℝ) else if j'.1 = 1 then Real.sqrt 3 / 2
        else 0) / 4) =
      if r'.1 < 2 then
        if j'.1 = 0 then (1 / 2 : ℝ) else if j'.1 = 1 then 1 / 2 - Real.sqrt 3 / 8 else 1 / 4
      else
        if j'.1 = 0 then (1 / 4 : ℝ) else if j'.1 = 1 then 1 / 2 - Real.sqrt 3 / 8 else 1 / 2 := by
    intro r' j'; fin_cases r' <;> fin_cases j' <;> simp <;> ring
  exact htab ⟨r.1, r.isLt⟩ ⟨j.1, j.isLt⟩

/-! ### Exact Box Dimension of Example 6.1 -/

/-- Exact box dimension of Example 6.1: $\rho_* = \rho^* \in [5/4, 7/4]$ and
$\dim_B(\Gamma f) = 1 + \log \rho^* / \log 3$. -/
theorem example61FIF_hasBoxDim :
    example61FIF.rhoInf = example61FIF.rhoSup ∧
    (5 / 4 : ℝ) ≤ example61FIF.rhoSup ∧
    example61FIF.rhoSup ≤ 7 / 4 ∧
    HasBoxDim (graphSet example61FIF.fif 0 1)
      (ENNReal.ofReal (1 + Real.log example61FIF.rhoSup / Real.log 3)) := by
  obtain ⟨heq, hdim⟩ := example61FIF.hasBoxDim_graphSet_fif_of_pos_S fun i x hx ↦
    abs_pos.mpr (example61FIF_S_pos i x hx).ne'
  have h54 : (5 / 4 : ℝ) ≤ example61FIF.rhoSup := by
    linarith [example61FIF.gammaInf_le_rhoInf, example61FIF_gammaInf]
  have h74 : example61FIF.rhoSup ≤ 7 / 4 := by
    linarith [example61FIF.rhoSup_le_gammaSup, example61FIF_gammaSup]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨example61FIF_eVariationOn_eq_top, by linarith⟩ h] at hdim
  exact ⟨heq, h54, h74, hdim⟩

end Papers.arxiv_2308_07786
