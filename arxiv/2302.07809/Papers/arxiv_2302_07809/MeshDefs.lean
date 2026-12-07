module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Bacuta, Daniel Hayes, Tyler
   O'Grady, "Notes on Finite Element Discretization for a Model Convection-Diffusion Problem",
   arXiv:2302.07809, https://arxiv.org/abs/2302.07809. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07809.Defs
public import PaperLib.NumericalAnalysis.FiniteElement.BrambleHilbert
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform-Mesh Spaces, Stiffness/Convection Matrices, and SD Forms for `arXiv:2302.07809v1`

Discrete finite element subspaces (`P^1`, `P^2`, bubble-enriched Petrov-Galerkin), stiffness and
convection matrices, load vectors, streamline-diffusion bilinear forms, and balanced norms.

## Main declarations (`namespace Papers.«arxiv-2302.07809»`)

* Uniform mesh & subspaces: `meshStep`, `meshNode`, `hatFun`, `hatDerivFun`, `hatBasisH01`,
  `p1Subspace`, `bubbleFun`, `bubbleDerivFun`, `bubbleH01`, `p2Subspace`, `pgTestBasis`,
  `pgTestSubspace`, `pgWeightedTestBasis`, `pgWeightedTestSubspace`
* Matrices, vectors & SD forms: `stiffnessMatrixS`, `convectionMatrixC`, `standardLoadVec`,
  `pgLoadVec`, `cellInnerL`, `cellDerivForcing`, `sdBilinearForm`, `sdForcing`, `sdLoadVec`,
  `sdNormSq`, `balancedNormSq`

## Source correspondence

`NotesArxivFE4CD-V2.tex` (`arXiv:2302.07809v1`):
* Section 4 (`\eqref{dVF}`–`\eqref{1d-LS}`, `\eqref{ssec:PGbubbles}`–`\eqref{1d-PG-ls}`,
  `\eqref{SD4model-h}`–`\eqref{eq:RHS-sd}`, `F_{SD}`, SD norm)
* Section 5 (balanced norm `\|\cdot\|_B`)
-/

public section

noncomputable section

namespace Papers.arxiv_2302_07809

open MeasureTheory Set Matrix
open scoped ENNReal InnerProductSpace RealInnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Uniform Mesh on `[0, 1]` and `P^1` / `P^2` / Petrov-Galerkin Subspaces -/

/-- Uniform mesh step `h = 1 / n` for `n` equal subintervals of `[0, 1]`. -/
def meshStep (n : ℕ) : ℝ := Real.uniformMeshStep 0 1 n

/-- Unfolding identity for `meshStep`. -/
theorem meshStep_def (n : ℕ) : meshStep n = Real.uniformMeshStep 0 1 n := by rfl

/-- Step-size formula `meshStep n = 1 / (n : ℝ)`. -/
@[simp, grind =]
theorem meshStep_eq (n : ℕ) : meshStep n = 1 / (n : ℝ) := by
  rw [meshStep_def, Real.uniformMeshStep_def, sub_zero]

/-- Positivity `0 < meshStep n` whenever `1 ≤ n`. -/
theorem meshStep_pos {n : ℕ} (hn : 1 ≤ n) : 0 < meshStep n :=
  Real.uniformMeshStep_pos zero_lt_one hn

/-- Uniform grid node `x_j = j / n` on `[0, 1]`. -/
def meshNode (n j : ℕ) : ℝ := Real.uniformMeshNode 0 1 n j

/-- Unfolding identity for `meshNode`. -/
theorem meshNode_def (n j : ℕ) : meshNode n j = Real.uniformMeshNode 0 1 n j := by rfl

/-- Node value `meshNode n j = (j : ℝ) / (n : ℝ)`. -/
@[grind =]
theorem meshNode_eq (n j : ℕ) : meshNode n j = (j : ℝ) / (n : ℝ) := by
  rw [meshNode_def, Real.uniformMeshNode_def, Real.uniformMeshStep_def]
  ring

/-- Left boundary node `x_0 = 0`. -/
@[simp, grind =]
theorem meshNode_zero (n : ℕ) : meshNode n 0 = 0 := by simp [meshNode_eq]

/-- Right boundary node `x_n = 1` when `1 ≤ n`. -/
@[simp, grind =]
theorem meshNode_self {n : ℕ} (hn : 1 ≤ n) : meshNode n n = 1 :=
  Real.uniformMeshNode_self 0 1 (by omega)

/-- Consecutive node spacing `meshNode n (j + 1) - meshNode n j = meshStep n`. -/
@[simp, grind =]
theorem meshNode_succ_sub (n j : ℕ) : meshNode n (j + 1) - meshNode n j = meshStep n :=
  Real.uniformMeshNode_succ_sub 0 1 n j

/-- Piecewise-linear nodal hat function `φ_j(x)` on the `n`-cell uniform mesh of `[0, 1]`. -/
def hatFun (n j : ℕ) (x : ℝ) : ℝ := Real.hatBasisFun 0 1 n j x

/-- Unfolding identity for `hatFun`. -/
theorem hatFun_def (n j : ℕ) (x : ℝ) : hatFun n j x = Real.hatBasisFun 0 1 n j x := by rfl

/-- Continuity of `hatFun n j` on `ℝ`. -/
theorem continuous_hatFun (n j : ℕ) : Continuous (hatFun n j) :=
  Real.continuous_hatBasisFun 0 1 n j

/-- Nodal Kronecker-delta evaluation `hatFun n j (meshNode n k)`. -/
@[simp, grind =]
theorem hatFun_node {n : ℕ} (hn : 1 ≤ n) (j k : ℕ) :
    hatFun n j (meshNode n k) = if j = k then 1 else 0 :=
  Real.hatBasisFun_node zero_lt_one hn j k

/-- Piecewise-constant weak derivative `φ_j'` of `hatFun n j` on `(0, 1)`. -/
def hatDerivFun (n j : ℕ) (x : ℝ) : ℝ :=
  if 1 ≤ j then
    (Ioo (meshNode n (j - 1)) (meshNode n j)).indicator (fun _ ↦ (n : ℝ)) x -
      (Ioo (meshNode n j) (meshNode n (j + 1))).indicator (fun _ ↦ (n : ℝ)) x
  else
    -(Ioo (meshNode n 0) (meshNode n 1)).indicator (fun _ ↦ (n : ℝ)) x

/-- Unfolding identity for `hatDerivFun`. -/
theorem hatDerivFun_def (n j : ℕ) (x : ℝ) :
    hatDerivFun n j x =
      if 1 ≤ j then
        (Ioo (meshNode n (j - 1)) (meshNode n j)).indicator (fun _ ↦ (n : ℝ)) x -
          (Ioo (meshNode n j) (meshNode n (j + 1))).indicator (fun _ ↦ (n : ℝ)) x
      else
        -(Ioo (meshNode n 0) (meshNode n 1)).indicator (fun _ ↦ (n : ℝ)) x := by rfl

private lemma integrableOn_indicator_const_Ioo (a b c : ℝ) :
    IntegrableOn ((Ioo a b).indicator (fun _ : ℝ ↦ c)) (Ioo (0 : ℝ) 1) volume :=
  (integrableOn_const (by simp : volume (Ioo (0 : ℝ) 1) ≠ ⊤)).indicator measurableSet_Ioo

private lemma memLp_indicator_const_Ioo (a b c : ℝ) :
    MemLp ((Ioo a b).indicator (fun _ : ℝ ↦ c)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (memLp_const c).indicator measurableSet_Ioo.nullMeasurableSet

private lemma setIntegral_indicator_Ioo_const {a b : ℝ} (hab : a ≤ b)
    (h0a : 0 ≤ a) (hb1 : b ≤ 1) (c : ℝ) :
    ∫ s in (0 : ℝ)..1, (Ioo a b).indicator (fun _ : ℝ ↦ c) s = c * (b - a) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right (Ioo_subset_Ioo h0a hb1), setIntegral_const, smul_eq_mul,
    measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm]

private lemma hatDerivFun_succ_eq (n j : ℕ) :
    hatDerivFun n (j + 1) = fun x ↦
      (Ioo (meshNode n j) (meshNode n (j + 1))).indicator (fun _ ↦ (n : ℝ)) x -
        (Ioo (meshNode n (j + 1)) (meshNode n (j + 1 + 1))).indicator (fun _ ↦ (n : ℝ)) x := by
  ext x; simp [hatDerivFun_def]

private lemma hatDerivFun_memLp (n : ℕ) (j : Fin (n - 1)) :
    MemLp (hatDerivFun n (j.1 + 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h1 := memLp_indicator_const_Ioo (meshNode n j.1) (meshNode n (j.1 + 1)) (n : ℝ)
  have h2 := memLp_indicator_const_Ioo (meshNode n (j.1 + 1)) (meshNode n (j.1 + 1 + 1)) (n : ℝ)
  rw [hatDerivFun_succ_eq]
  exact h1.sub h2

private lemma hatDerivFun_integral_zero (n : ℕ) (j : Fin (n - 1)) :
    ∫ s in (0 : ℝ)..1, hatDerivFun n (j.1 + 1) s = 0 := by
  have hj_lt := j.isLt
  have hn1 : 1 ≤ n := by omega
  have hlt1 : meshNode n j.1 ≤ meshNode n (j.1 + 1) :=
    Real.uniformMeshNode_mono zero_le_one n (Nat.le_succ _)
  have hlt2 : meshNode n (j.1 + 1) ≤ meshNode n (j.1 + 1 + 1) :=
    Real.uniformMeshNode_mono zero_le_one n (Nat.le_succ _)
  have hj0 : 0 ≤ meshNode n j.1 := by simp only [meshNode_eq]; positivity
  have hj1 : 0 ≤ meshNode n (j.1 + 1) := hj0.trans hlt1
  have hj2 : meshNode n (j.1 + 1 + 1) ≤ 1 := by
    rw [← meshNode_self hn1]; exact Real.uniformMeshNode_mono zero_le_one n (by omega)
  have hj1_le : meshNode n (j.1 + 1) ≤ 1 := hlt2.trans hj2
  have hi1 : IntervalIntegrable
      ((Ioo (meshNode n j.1) (meshNode n (j.1 + 1))).indicator (fun _ : ℝ ↦ (n : ℝ)))
      volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_indicator_const_Ioo _ _ _)
  have hi2 : IntervalIntegrable
      ((Ioo (meshNode n (j.1 + 1)) (meshNode n (j.1 + 1 + 1))).indicator (fun _ : ℝ ↦ (n : ℝ)))
      volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_indicator_const_Ioo _ _ _)
  rw [hatDerivFun_succ_eq, intervalIntegral.integral_sub hi1 hi2,
    setIntegral_indicator_Ioo_const hlt1 hj0 hj1_le (n : ℝ),
    setIntegral_indicator_Ioo_const hlt2 hj1 hj2 (n : ℝ),
    meshNode_succ_sub, meshNode_succ_sub, sub_self]

/-- The `j`-th interior uniform-mesh `P^1` hat function `φ_{j + 1}` as an element of
`H_0^1(0, 1)`. -/
def hatBasisH01 (n : ℕ) (j : Fin (n - 1)) : H01 :=
  ⟨(hatDerivFun_memLp n j).toLp (hatDerivFun n (j.1 + 1)), by
    change (hatDerivFun_memLp n j).toLp (hatDerivFun n (j.1 + 1)) ∈
      TauCeti.d1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2
    rw [Sobolev.mem_d1p0Submodule_Ioo_iff (by norm_num) zero_lt_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine (integral_congr_ae (hatDerivFun_memLp n j).coeFn_toLp).trans ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact hatDerivFun_integral_zero n j⟩

/-- Weak derivative formula for `hatBasisH01 n j`. -/
theorem hatBasisH01_coe_ae (n : ℕ) (j : Fin (n - 1)) :
    ((hatBasisH01 n j : UnitIntervalL2) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      hatDerivFun n (j.1 + 1) :=
  (hatDerivFun_memLp n j).coeFn_toLp

private lemma integral_hatDerivFun_eq_hatFun {n : ℕ} (hn : 1 ≤ n) (j : Fin (n - 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..x, hatDerivFun n (j.1 + 1) s = hatFun n (j.1 + 1) x := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set a := meshNode n j.1
  set m := meshNode n (j.1 + 1)
  set b := meshNode n (j.1 + 1 + 1)
  have ham : a < m := Real.uniformMeshNode_strictMono zero_lt_one hn (Nat.lt_succ_self _)
  have hmb : m < b := Real.uniformMeshNode_strictMono zero_lt_one hn (Nat.lt_succ_self _)
  have hma_step : m - a = 1 / (n : ℝ) := by simp [m, a]
  have hbm_step : b - m = 1 / (n : ℝ) := by simp [b, m]
  have hnm : (n : ℝ) * (m - a) = 1 := by rw [hma_step]; field_simp [hn_ne]
  have hnb : (n : ℝ) * (b - m) = 1 := by rw [hbm_step]; field_simp [hn_ne]
  have ha0 : 0 ≤ a := by simp only [a, meshNode_eq]; positivity
  have hsplit : ∫ s in (0 : ℝ)..x, hatDerivFun n (j.1 + 1) s =
      (∫ s in (0 : ℝ)..x, (Ioo a m).indicator (fun _ : ℝ ↦ (n : ℝ)) s) -
      ∫ s in (0 : ℝ)..x, (Ioo m b).indicator (fun _ : ℝ ↦ (n : ℝ)) s := by
    have hi1 : IntervalIntegrable ((Ioo a m).indicator (fun _ : ℝ ↦ (n : ℝ))) volume 0 x :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).mpr
        ((integrableOn_indicator_const_Ioo a m (n : ℝ)).mono_set (Ioo_subset_Ioo_right hx.2))
    have hi2 : IntervalIntegrable ((Ioo m b).indicator (fun _ : ℝ ↦ (n : ℝ))) volume 0 x :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).mpr
        ((integrableOn_indicator_const_Ioo m b (n : ℝ)).mono_set (Ioo_subset_Ioo_right hx.2))
    rw [hatDerivFun_succ_eq, intervalIntegral.integral_sub hi1 hi2]
  have hI_ind : ∀ (p q : ℝ), p ≤ q → 0 ≤ p →
      ∫ s in (0 : ℝ)..x, (Ioo p q).indicator (fun _ : ℝ ↦ (n : ℝ)) s =
        (n : ℝ) * (min x q - min x p) := fun p q hpq h0p ↦ by
    rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo,
      setIntegral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, measureReal_def,
      Set.Ioo_inter_Ioo, Real.volume_Ioo, ENNReal.toReal_ofReal', max_eq_right h0p]
    rcases le_total x p with hxp | hpx
    · have hmin1 : min x q ≤ p := (min_le_left _ _).trans hxp
      rw [max_eq_right (sub_nonpos.mpr hmin1), zero_mul,
        min_eq_left (hxp.trans hpq), min_eq_left hxp, sub_self, mul_zero]
    · rcases le_total x q with hxq | hqx
      · rw [min_eq_left hxq, max_eq_left (sub_nonneg.mpr hpx), min_eq_right hpx, mul_comm]
      · rw [min_eq_right hqx, max_eq_left (sub_nonneg.mpr hpq),
          min_eq_right hpx, mul_comm]
  rw [hsplit, hI_ind a m ham.le ha0, hI_ind m b hmb.le (ha0.trans ham.le),
    hatFun_def, Real.hatBasisFun_def,
    show Real.uniformMeshNode 0 1 n (j.1 + 1) = m from rfl,
    show Real.uniformMeshStep 0 1 n = 1 / (n : ℝ) from by simp [Real.uniformMeshStep_def]]
  rcases le_total x a with hxa | hax
  · rw [min_eq_left hxa, min_eq_left (hxa.trans ham.le),
      min_eq_left (hxa.trans (ham.le.trans hmb.le))]
    have hzero : (n : ℝ) * (x - x) - (n : ℝ) * (x - x) = 0 := by ring
    rw [hzero, eq_comm, max_eq_left]
    rw [sub_nonpos, one_le_div (by positivity), abs_sub_comm,
      abs_of_nonneg (by linarith : 0 ≤ m - x)]
    linarith [hma_step]
  · rcases le_total x m with hxm | hmx
    · rw [min_eq_left hxm, min_eq_right hax, min_eq_left (hxm.trans hmb.le), sub_self, mul_zero,
        sub_zero, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxm),
        div_div_eq_mul_div, div_one, mul_comm _ (n : ℝ)]
      have hval : 1 - (n : ℝ) * (m - x) = (n : ℝ) * (x - a) := by linear_combination -hnm
      rw [hval, max_eq_right (mul_nonneg hn_pos.le (sub_nonneg.mpr hax))]
    · rcases le_total x b with hxb | hbx
      · rw [min_eq_right hmx, min_eq_right (ham.le.trans hmx), min_eq_left hxb,
          abs_of_nonneg (sub_nonneg.mpr hmx), div_div_eq_mul_div, div_one, mul_comm _ (n : ℝ)]
        have hval1 : (n : ℝ) * (m - a) - (n : ℝ) * (x - m) = (n : ℝ) * (b - x) := by
          linear_combination hnm - hnb
        have hval2 : 1 - (n : ℝ) * (x - m) = (n : ℝ) * (b - x) := by linear_combination -hnb
        rw [hval1, hval2, max_eq_right (mul_nonneg hn_pos.le (sub_nonneg.mpr hxb))]
      · rw [min_eq_right hmx, min_eq_right (ham.le.trans hmx), min_eq_right hbx]
        have hsub : (n : ℝ) * (m - a) - (n : ℝ) * (b - m) = 0 := by rw [hnm, hnb, sub_self]
        rw [hsub, eq_comm, max_eq_left]
        rw [sub_nonpos, one_le_div (by positivity), abs_of_nonneg (by linarith : 0 ≤ x - m)]
        linarith [hbm_step]

/-- Continuous representative identity `h01Rep (hatBasisH01 n j) x = hatFun n (j.1 + 1) x`
for `x ∈ [0, 1]`. -/
@[simp, grind =]
theorem h01Rep_hatBasisH01 (n : ℕ) (j : Fin (n - 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    h01Rep (hatBasisH01 n j) x = hatFun n (j.1 + 1) x := by
  have hj_lt := j.isLt
  have hn1 : 1 ≤ n := by omega
  rw [h01Rep_eq_intervalIntegral hx, intervalIntegral.integral_of_le hx.1,
    integral_Ioc_eq_integral_Ioo]
  refine (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (Ioo_subset_Ioo_right hx.2) (hatBasisH01_coe_ae n j))).trans ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1]
  exact integral_hatDerivFun_eq_hatFun hn1 j hx

/-- Homogeneous `P^1` finite element subspace `ℳ_h = span{φ_1, …, φ_{n-1}} ⊂ H_0^1(0, 1)`. -/
def p1Subspace (n : ℕ) : Submodule ℝ H01 := Submodule.span ℝ (Set.range (hatBasisH01 n))

/-- Unfolding identity for `p1Subspace`. -/
theorem p1Subspace_def (n : ℕ) :
    p1Subspace n = Submodule.span ℝ (Set.range (hatBasisH01 n)) := by rfl

@[simp]
theorem hatBasisH01_mem_p1Subspace (n : ℕ) (j : Fin (n - 1)) :
    hatBasisH01 n j ∈ p1Subspace n := Submodule.subset_span ⟨j, rfl⟩

instance instFiniteDimensional_p1Subspace (n : ℕ) : FiniteDimensional ℝ (p1Subspace n) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

instance instCompleteSpace_p1Subspace (n : ℕ) : CompleteSpace (p1Subspace n) :=
  FiniteDimensional.completeSpace ℝ (p1Subspace n)

/-- Nodal bubble function `B_i = 4 φ_i φ_{i + 1}` supported on `[x_i, x_{i + 1}]`
(`i : Fin n` corresponds to subinterval `[x_i, x_{i+1}]`). -/
def bubbleFun (n : ℕ) (i : Fin n) (x : ℝ) : ℝ :=
  4 * hatFun n i.1 x * hatFun n (i.1 + 1) x

/-- Unfolding identity for `bubbleFun`. -/
theorem bubbleFun_def (n : ℕ) (i : Fin n) (x : ℝ) :
    bubbleFun n i x = 4 * hatFun n i.1 x * hatFun n (i.1 + 1) x := by rfl

/-- Continuity of `bubbleFun n i` on `ℝ`. -/
theorem continuous_bubbleFun (n : ℕ) (i : Fin n) : Continuous (bubbleFun n i) := by
  have h : bubbleFun n i = fun x ↦ 4 * hatFun n i.1 x * hatFun n (i.1 + 1) x := rfl
  rw [h]; exact (continuous_const.mul (continuous_hatFun n i.1)).mul (continuous_hatFun n (i.1 + 1))

/-- Local formula `bubbleFun n i x = 4 n^2 (x - x_i)(x_{i+1} - x)` on `[x_i, x_{i+1}]`
and `0` outside. -/
theorem bubbleFun_eq_indicator {n : ℕ} (hn : 1 ≤ n) (i : Fin n) (x : ℝ) :
    bubbleFun n i x =
      (Icc (meshNode n i.1) (meshNode n (i.1 + 1))).indicator
        (fun t ↦ 4 * (n : ℝ) ^ 2 * (t - meshNode n i.1) * (meshNode n (i.1 + 1) - t)) x := by
  set a := meshNode n i.1
  set b := meshNode n (i.1 + 1)
  have hstep : b - a = 1 / (n : ℝ) := by simp [a, b]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hba : (n : ℝ) * (b - a) = 1 := by rw [hstep]; field_simp [hn_ne]
  by_cases hx : x ∈ Icc a b
  · rw [Set.indicator_of_mem hx, bubbleFun_def, hatFun_def, hatFun_def,
      Real.hatBasisFun_def, Real.hatBasisFun_def]
    have hx1 : 0 ≤ x - a := sub_nonneg.mpr hx.1
    have hx2 : 0 ≤ b - x := sub_nonneg.mpr hx.2
    have h1 : 1 - (n : ℝ) * (x - a) = (n : ℝ) * (b - x) := by linear_combination -hba
    have h2 : 1 - (n : ℝ) * (b - x) = (n : ℝ) * (x - a) := by linear_combination -hba
    rw [show Real.uniformMeshNode 0 1 n i.1 = a from rfl,
      show Real.uniformMeshNode 0 1 n (i.1 + 1) = b from rfl,
      show Real.uniformMeshStep 0 1 n = 1 / (n : ℝ) from by simp [Real.uniformMeshStep_def],
      abs_of_nonneg hx1, abs_sub_comm, abs_of_nonneg hx2]
    simp_rw [div_div_eq_mul_div, div_one, mul_comm _ (n : ℝ)]
    rw [h1, h2, max_eq_right (mul_nonneg hn_pos.le hx2), max_eq_right (mul_nonneg hn_pos.le hx1)]
    ring
  · rw [Set.indicator_of_notMem hx, bubbleFun_def, hatFun_def, hatFun_def]
    rcases not_and_or.mp hx with hlt | hgt
    · have hle : x ≤ a := le_of_not_ge hlt
      have h0 := Real.hatBasisFun_eq_zero_of_le_pred zero_lt_one hn (Nat.succ_pos i.1) hle
      rw [h0]; ring
    · have hge : b ≤ x := le_of_not_ge hgt
      have h0 := Real.hatBasisFun_eq_zero_of_succ_le zero_lt_one hn i.1 hge
      rw [h0]; ring

/-- Piecewise-polynomial derivative `B_i'` of `bubbleFun n i` on `(0, 1)`. -/
def bubbleDerivFun (n : ℕ) (i : Fin n) (x : ℝ) : ℝ :=
  (Ioo (meshNode n i.1) (meshNode n (i.1 + 1))).indicator
    (fun t ↦ 4 * (n : ℝ) ^ 2 * (meshNode n i.1 + meshNode n (i.1 + 1) - 2 * t)) x

/-- Unfolding identity for `bubbleDerivFun`. -/
theorem bubbleDerivFun_def (n : ℕ) (i : Fin n) (x : ℝ) :
    bubbleDerivFun n i x =
      (Ioo (meshNode n i.1) (meshNode n (i.1 + 1))).indicator
        (fun t ↦ 4 * (n : ℝ) ^ 2 * (meshNode n i.1 + meshNode n (i.1 + 1) - 2 * t)) x := by rfl

private lemma bubbleDerivFun_memLp (n : ℕ) (i : Fin n) :
    MemLp (bubbleDerivFun n i) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hc : Continuous fun t : ℝ ↦
      4 * (n : ℝ) ^ 2 * (meshNode n i.1 + meshNode n (i.1 + 1) - 2 * t) := by fun_prop
  have hm := memLp_unitInterval_of_continuousOn hc.continuousOn
  exact hm.indicator measurableSet_Ioo.nullMeasurableSet

private lemma hasDerivAt_bubble_poly (n : ℕ) (a b t : ℝ) :
    HasDerivAt (fun s ↦ 4 * (n : ℝ) ^ 2 * (s - a) * (b - s))
      (4 * (n : ℝ) ^ 2 * (a + b - 2 * t)) t := by
  have h1 : HasDerivAt (fun s ↦ s - a) 1 t := (hasDerivAt_id' t).sub_const a
  have h2 : HasDerivAt (fun s ↦ b - s) (-1) t :=
    by simpa using (hasDerivAt_const t b).fun_sub (hasDerivAt_id' t)
  exact ((h1.const_mul (4 * (n : ℝ) ^ 2)).mul h2).congr_deriv (by ring)

private lemma bubbleDerivFun_integral_zero (n : ℕ) (i : Fin n) :
    ∫ s in (0 : ℝ)..1, bubbleDerivFun n i s = 0 := by
  have hi_lt := i.isLt
  have hn1 : 1 ≤ n := by omega
  set a := meshNode n i.1
  set b := meshNode n (i.1 + 1)
  have hab : a < b := Real.uniformMeshNode_strictMono zero_lt_one hn1 (Nat.lt_succ_self _)
  have ha0 : 0 ≤ a := by simp only [a, meshNode_eq]; positivity
  have hb1 : b ≤ 1 := by
    rw [← meshNode_self hn1]; exact Real.uniformMeshNode_mono zero_le_one n (by omega)
  have hind : bubbleDerivFun n i =
      (Ioo a b).indicator (fun t ↦ 4 * (n : ℝ) ^ 2 * (a + b - 2 * t)) := by
    ext t; simp [bubbleDerivFun_def, a, b]
  rw [hind, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right (Ioo_subset_Ioo ha0 hb1),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_bubble_poly n a b t)
      ((by fun_prop : Continuous fun t ↦ 4 * (n : ℝ) ^ 2 * (a + b - 2 * t)).intervalIntegrable
        a b)]
  ring

/-- Cell bubble function `B_{i + 1} = 4 φ_i φ_{i + 1}` as an element of `H_0^1(0, 1)`. -/
def bubbleH01 (n : ℕ) (i : Fin n) : H01 :=
  ⟨(bubbleDerivFun_memLp n i).toLp (bubbleDerivFun n i), by
    change (bubbleDerivFun_memLp n i).toLp (bubbleDerivFun n i) ∈
      TauCeti.d1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2
    rw [Sobolev.mem_d1p0Submodule_Ioo_iff (by norm_num) zero_lt_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine (integral_congr_ae (bubbleDerivFun_memLp n i).coeFn_toLp).trans ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact bubbleDerivFun_integral_zero n i⟩

/-- Weak derivative formula for `bubbleH01 n i`. -/
theorem bubbleH01_coe_ae (n : ℕ) (i : Fin n) :
    ((bubbleH01 n i : UnitIntervalL2) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      bubbleDerivFun n i :=
  (bubbleDerivFun_memLp n i).coeFn_toLp

/-- Continuous representative identity `h01Rep (bubbleH01 n i) x = bubbleFun n i x`
for `x ∈ [0, 1]`. -/
@[simp, grind =]
theorem h01Rep_bubbleH01 (n : ℕ) (i : Fin n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    h01Rep (bubbleH01 n i) x = bubbleFun n i x := by
  have hi_lt := i.isLt
  have hn1 : 1 ≤ n := by omega
  rw [h01Rep_eq_intervalIntegral hx, intervalIntegral.integral_of_le hx.1,
    integral_Ioc_eq_integral_Ioo]
  have hcongr : ∫ s in Ioo 0 x, (bubbleH01 n i : ℝ → ℝ) s =
      ∫ s in Ioo 0 x, bubbleDerivFun n i s :=
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right hx.2) (bubbleH01_coe_ae n i))
  rw [hcongr, bubbleFun_eq_indicator hn1 i x]
  set a := meshNode n i.1
  set b := meshNode n (i.1 + 1)
  have hab : a < b := Real.uniformMeshNode_strictMono zero_lt_one hn1 (Nat.lt_succ_self _)
  have ha0 : 0 ≤ a := by simp only [a, meshNode_eq]; positivity
  let f' : ℝ → ℝ := fun t ↦ 4 * (n : ℝ) ^ 2 * (a + b - 2 * t)
  have hf'_cont : Continuous f' := by dsimp [f']; fun_prop
  have hind : (fun s ↦ bubbleDerivFun n i s) = (Ioo a b).indicator f' := by
    ext t; simp [bubbleDerivFun_def, f', a, b]
  rw [hind, setIntegral_indicator measurableSet_Ioo, Set.Ioo_inter_Ioo]
  rcases le_or_gt x a with hxa | hax
  · have hinter : Ioo (max 0 a) (min x b) = ∅ := by
      ext s; simp only [mem_Ioo, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith [le_max_right (0 : ℝ) a, min_le_left x b]
    rw [hinter, setIntegral_empty]
    rcases eq_or_lt_of_le hxa with rfl | hlt
    · rw [Set.indicator_of_mem (left_mem_Icc.mpr hab.le)]; ring
    · rw [Set.indicator_of_notMem (fun (h : x ∈ Icc a b) ↦ hlt.not_ge h.1)]
  · rcases le_or_gt x b with hxb | hbx
    · have hinter : Ioo (max 0 a) (min x b) = Ioo a x := by
        rw [max_eq_right ha0, min_eq_left hxb]
      rw [hinter, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_bubble_poly n a b t)
          (hf'_cont.intervalIntegrable a x),
        Set.indicator_of_mem (show x ∈ Icc a b from ⟨hax.le, hxb⟩)]
      ring
    · have hinter : Ioo (max 0 a) (min x b) = Ioo a b := by
        rw [max_eq_right ha0, min_eq_right hbx.le]
      rw [hinter, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_bubble_poly n a b t)
          (hf'_cont.intervalIntegrable a b),
        Set.indicator_of_notMem (show x ∉ Icc a b from fun h ↦ hbx.not_ge h.2)]
      ring

/-- Continuous piecewise quadratic subspace `V_h^{P^2} ⊂ H_0^1(0, 1)`, spanned by the `P^1`
nodal hats and the cell bubbles. -/
def p2Subspace (n : ℕ) : Submodule ℝ H01 :=
  Submodule.span ℝ (Set.range (hatBasisH01 n) ∪ Set.range (bubbleH01 n))

/-- Unfolding identity for `p2Subspace`. -/
theorem p2Subspace_def (n : ℕ) :
    p2Subspace n = Submodule.span ℝ (Set.range (hatBasisH01 n) ∪ Set.range (bubbleH01 n)) := by
  rfl

/-- Inclusion `p1Subspace n ≤ p2Subspace n`. -/
theorem p1Subspace_le_p2Subspace (n : ℕ) : p1Subspace n ≤ p2Subspace n :=
  Submodule.span_mono Set.subset_union_left

instance instFiniteDimensional_p2Subspace (n : ℕ) : FiniteDimensional ℝ (p2Subspace n) :=
  FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).union (Set.finite_range _))

instance instCompleteSpace_p2Subspace (n : ℕ) : CompleteSpace (p2Subspace n) :=
  FiniteDimensional.completeSpace ℝ (p2Subspace n)

/-- Bubble-enriched Petrov-Galerkin test basis element `φ_j + B_j - B_{j + 1}` in `H_0^1(0, 1)`. -/
def pgTestBasis (n : ℕ) (k : Fin (n - 1)) : H01 :=
  hatBasisH01 n k + bubbleH01 n ⟨k.1, by omega⟩ - bubbleH01 n ⟨k.1 + 1, by omega⟩

/-- Unfolding identity for `pgTestBasis`. -/
theorem pgTestBasis_def (n : ℕ) (k : Fin (n - 1)) :
    pgTestBasis n k =
      hatBasisH01 n k + bubbleH01 n ⟨k.1, by omega⟩ - bubbleH01 n ⟨k.1 + 1, by omega⟩ := by rfl

/-- Upwinding Petrov-Galerkin test space `V_h^{PG} = span{φ_j + B_j - B_{j+1}} ⊂ H_0^1(0, 1)`. -/
def pgTestSubspace (n : ℕ) : Submodule ℝ H01 :=
  Submodule.span ℝ (Set.range (pgTestBasis n))

/-- Unfolding identity for `pgTestSubspace`. -/
theorem pgTestSubspace_def (n : ℕ) :
    pgTestSubspace n = Submodule.span ℝ (Set.range (pgTestBasis n)) := by rfl

/-- Weighted upwinding Petrov-Galerkin test basis `φ_j + σ_j (B_j - B_{j + 1})`. -/
def pgWeightedTestBasis (n : ℕ) (σ : Fin (n - 1) → ℝ) (k : Fin (n - 1)) : H01 :=
  hatBasisH01 n k + σ k • (bubbleH01 n ⟨k.1, by omega⟩ - bubbleH01 n ⟨k.1 + 1, by omega⟩)

/-- Unfolding identity for `pgWeightedTestBasis`. -/
theorem pgWeightedTestBasis_def (n : ℕ) (σ : Fin (n - 1) → ℝ) (k : Fin (n - 1)) :
    pgWeightedTestBasis n σ k =
      hatBasisH01 n k + σ k • (bubbleH01 n ⟨k.1, by omega⟩ - bubbleH01 n ⟨k.1 + 1, by omega⟩) :=
  by rfl

/-- Weighted upwinding Petrov-Galerkin test space. -/
def pgWeightedTestSubspace (n : ℕ) (σ : Fin (n - 1) → ℝ) : Submodule ℝ H01 :=
  Submodule.span ℝ (Set.range (pgWeightedTestBasis n σ))

/-- Unfolding identity for `pgWeightedTestSubspace`. -/
theorem pgWeightedTestSubspace_def (n : ℕ) (σ : Fin (n - 1) → ℝ) :
    pgWeightedTestSubspace n σ = Submodule.span ℝ (Set.range (pgWeightedTestBasis n σ)) := by rfl

/-- Inclusion `pgTestSubspace n ≤ p2Subspace n`. -/
theorem pgTestSubspace_le_p2Subspace (n : ℕ) : pgTestSubspace n ≤ p2Subspace n := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  rw [SetLike.mem_coe, pgTestBasis_def]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.subset_span (Or.inl ⟨k, rfl⟩))
    (Submodule.subset_span (Or.inr ⟨⟨k.1, by omega⟩, rfl⟩)))
    (Submodule.subset_span (Or.inr ⟨⟨k.1 + 1, by omega⟩, rfl⟩))

instance instFiniteDimensional_pgTestSubspace (n : ℕ) : FiniteDimensional ℝ (pgTestSubspace n) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

instance instCompleteSpace_pgTestSubspace (n : ℕ) : CompleteSpace (pgTestSubspace n) :=
  FiniteDimensional.completeSpace ℝ (pgTestSubspace n)

/-! ### 2. Stiffness/Convection Matrices, Load Vectors, Streamline Diffusion & Norms -/

/-- `(n - 1) × (n - 1)` 1D Dirichlet stiffness stencil matrix `S` (`2` on diagonal, `-1` off). -/
def stiffnessMatrixS (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.poissonTridiag (n - 1)

/-- Unfolding identity for `stiffnessMatrixS`. -/
theorem stiffnessMatrixS_def (n : ℕ) :
    stiffnessMatrixS n = Matrix.poissonTridiag (n - 1) := by rfl

/-- Entry evaluation lemma for `stiffnessMatrixS`. -/
@[simp, grind =]
theorem stiffnessMatrixS_apply (n : ℕ) (i j : Fin (n - 1)) :
    stiffnessMatrixS n i j =
      if i.1 = j.1 then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := by
  rw [stiffnessMatrixS_def, Matrix.poissonTridiag_apply]

/-- `(n - 1) × (n - 1)` skew-symmetric convection matrix `C` (`±1/2` on super/sub-diagonals). -/
def convectionMatrixC (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 + 1 = j.1 then (1 / 2 : ℝ) else if j.1 + 1 = i.1 then -(1 / 2 : ℝ) else 0

/-- Unfolding identity for `convectionMatrixC`. -/
theorem convectionMatrixC_def (n : ℕ) :
    convectionMatrixC n = Matrix.of fun i j ↦
      if i.1 + 1 = j.1 then (1 / 2 : ℝ) else if j.1 + 1 = i.1 then -(1 / 2 : ℝ) else 0 := by rfl

/-- Entry evaluation lemma for `convectionMatrixC`. -/
@[simp, grind =]
theorem convectionMatrixC_apply (n : ℕ) (i j : Fin (n - 1)) :
    convectionMatrixC n i j =
      if i.1 + 1 = j.1 then (1 / 2 : ℝ) else if j.1 + 1 = i.1 then -(1 / 2 : ℝ) else 0 := by
  rw [convectionMatrixC_def, Matrix.of_apply]

/-- Standard `P^1` nodal load vector `F_i = (f, φ_i)`. -/
def standardLoadVec (n : ℕ) (f : UnitIntervalL2) : Fin (n - 1) → ℝ :=
  fun i ↦ l2Forcing f (hatBasisH01 n i)

/-- Entry evaluation lemma for `standardLoadVec`. -/
@[simp, grind =]
theorem standardLoadVec_apply (n : ℕ) (f : UnitIntervalL2) (i : Fin (n - 1)) :
    standardLoadVec n f i = l2Forcing f (hatBasisH01 n i) := by rfl

/-- Bubble-enriched Petrov-Galerkin load vector `F_{PG,i} = (f, φ_i) + (f, B_i - B_{i+1})`. -/
def pgLoadVec (n : ℕ) (f : UnitIntervalL2) : Fin (n - 1) → ℝ :=
  fun i ↦ l2Forcing f (pgTestBasis n i)

/-- Entry evaluation lemma for `pgLoadVec`. -/
@[simp, grind =]
theorem pgLoadVec_apply (n : ℕ) (f : UnitIntervalL2) (i : Fin (n - 1)) :
    pgLoadVec n f i = l2Forcing f (pgTestBasis n i) := by rfl

private lemma unitIntervalL2_intervalIntegrable_mul (g₁ g₂ : UnitIntervalL2)
    {a b : ℝ} (h0a : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    IntervalIntegrable (fun x ↦ (g₁ : ℝ → ℝ) x * (g₂ : ℝ → ℝ) x) volume a b := by
  have hi : IntegrableOn (fun x ↦ (g₁ : ℝ → ℝ) x * (g₂ : ℝ → ℝ) x) (Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp g₁).integrable_mul (Lp.memLp g₂)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    (hi.mono_set (Ioo_subset_Ioo h0a hb1))

private lemma unitIntervalL2_abs_intervalIntegral_mul_le (g₁ g₂ : UnitIntervalL2)
    {a b : ℝ} (h0a : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    |∫ x in a..b, (g₁ : ℝ → ℝ) x * (g₂ : ℝ → ℝ) x| ≤ ‖g₁‖ * ‖g₂‖ := by
  have hm₁ : MemLp (fun x ↦ ‖(g₁ : ℝ → ℝ) x‖) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Lp.memLp g₁).norm
  have hm₂ : MemLp (fun x ↦ ‖(g₂ : ℝ → ℝ) x‖) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Lp.memLp g₂).norm
  have hint_01 : Integrable (fun x ↦ ‖(g₁ : ℝ → ℝ) x‖ * ‖(g₂ : ℝ → ℝ) x‖)
      (volume.restrict (Ioo (0 : ℝ) 1)) := hm₁.integrable_mul hm₂
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmono : (∫ x in Ioo a b, ‖(g₁ : ℝ → ℝ) x * (g₂ : ℝ → ℝ) x‖) ≤
      ∫ x in Ioo (0 : ℝ) 1, ‖(g₁ : ℝ → ℝ) x‖ * ‖(g₂ : ℝ → ℝ) x‖ := by
    simp_rw [norm_mul]
    exact setIntegral_mono_set hint_01
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Filter.Eventually.of_forall fun x hx ↦ Ioo_subset_Ioo h0a hb1 hx)
  refine hmono.trans ?_
  have heq_inner : ∫ x in Ioo (0 : ℝ) 1, ‖(g₁ : ℝ → ℝ) x‖ * ‖(g₂ : ℝ → ℝ) x‖ =
      ⟪hm₁.toLp (fun x ↦ ‖(g₁ : ℝ → ℝ) x‖), hm₂.toLp (fun x ↦ ‖(g₂ : ℝ → ℝ) x‖)⟫_ℝ := by
    rw [inner_toLp_unitInterval hm₁ hm₂, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
  rw [heq_inner]
  refine (abs_le.mp (abs_real_inner_le_norm _ _)).2.trans_eq ?_
  have hn1 : ‖hm₁.toLp (fun x ↦ ‖(g₁ : ℝ → ℝ) x‖)‖ = ‖g₁‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]; congr 1; rw [eLpNorm_norm _ (Lp.aestronglyMeasurable g₁)]
  have hn2 : ‖hm₂.toLp (fun x ↦ ‖(g₂ : ℝ → ℝ) x‖)‖ = ‖g₂‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]; congr 1; rw [eLpNorm_norm _ (Lp.aestronglyMeasurable g₂)]
  rw [hn1, hn2]

private lemma cell_interval_bounds (n : ℕ) (i : Fin n) :
    0 ≤ meshNode n i.1 ∧ meshNode n i.1 ≤ meshNode n (i.1 + 1) ∧ meshNode n (i.1 + 1) ≤ 1 := by
  have hi_lt := i.isLt
  have hn1 : 1 ≤ n := by omega
  refine ⟨by simp only [meshNode_eq]; positivity,
    Real.uniformMeshNode_mono zero_le_one n (Nat.le_succ _), ?_⟩
  rw [← meshNode_self hn1]; exact Real.uniformMeshNode_mono zero_le_one n (by omega)

private lemma unitIntervalL2_cell_integral_add (g u₁ u₂ : UnitIntervalL2)
    {a b : ℝ} (h0a : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ∫ x in a..b, (g : ℝ → ℝ) x * ((u₁ + u₂ : UnitIntervalL2) : ℝ → ℝ) x =
      (∫ x in a..b, (g : ℝ → ℝ) x * (u₁ : ℝ → ℝ) x) +
        ∫ x in a..b, (g : ℝ → ℝ) x * (u₂ : ℝ → ℝ) x := by
  have hint₁ := unitIntervalL2_intervalIntegrable_mul g u₁ h0a hab hb1
  have hint₂ := unitIntervalL2_intervalIntegrable_mul g u₂ h0a hab hb1
  rw [← intervalIntegral.integral_add hint₁ hint₂,
    intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo h0a hb1)
    (Lp.coeFn_add u₁ u₂)] with x hx
  rw [hx, Pi.add_apply, mul_add]

private lemma unitIntervalL2_cell_integral_smul (g u : UnitIntervalL2) (c : ℝ)
    {a b : ℝ} (h0a : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ∫ x in a..b, (g : ℝ → ℝ) x * ((c • u : UnitIntervalL2) : ℝ → ℝ) x =
      c * ∫ x in a..b, (g : ℝ → ℝ) x * (u : ℝ → ℝ) x := by
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo h0a hb1)
    (Lp.coeFn_smul c u)] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul]
  ring

private def cellInnerVal (n : ℕ) (i : Fin n) (v u : H01) : ℝ :=
  ∫ x in meshNode n i.1..meshNode n (i.1 + 1), (u : ℝ → ℝ) x * (v : ℝ → ℝ) x

private def cellInnerFun (n : ℕ) (i : Fin n) (v : H01) : H01 →ₗ[ℝ] ℝ where
  toFun u := cellInnerVal n i v u
  map_add' u₁ u₂ := by
    obtain ⟨h0, h1, h2⟩ := cell_interval_bounds n i
    change ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
        (((u₁ : UnitIntervalL2) + (u₂ : UnitIntervalL2) : UnitIntervalL2) : ℝ → ℝ) x *
          (v : ℝ → ℝ) x = _
    simpa only [cellInnerVal, mul_comm] using
      unitIntervalL2_cell_integral_add (v : UnitIntervalL2)
        (u₁ : UnitIntervalL2) (u₂ : UnitIntervalL2) h0 h1 h2
  map_smul' c u := by
    obtain ⟨h0, h1, h2⟩ := cell_interval_bounds n i
    change ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
        ((c • (u : UnitIntervalL2) : UnitIntervalL2) : ℝ → ℝ) x * (v : ℝ → ℝ) x = _
    simpa only [cellInnerVal, RingHom.id_apply, smul_eq_mul, mul_comm] using
      unitIntervalL2_cell_integral_smul (v : UnitIntervalL2)
        (u : UnitIntervalL2) c h0 h1 h2

/-- Cellwise inner product `(v, u) ↦ ∫_{x_i}^{x_{i+1}} u'(x) v'(x) dx` on `H_0^1(0, 1)`. -/
def cellInnerL (n : ℕ) (i : Fin n) : H01 →L[ℝ] H01 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := cellInnerFun n i
      map_add' := fun v₁ v₂ ↦ by
        ext u
        obtain ⟨h0, h1, h2⟩ := cell_interval_bounds n i
        change ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
            (u : ℝ → ℝ) x *
              (((v₁ : UnitIntervalL2) + (v₂ : UnitIntervalL2) : UnitIntervalL2) : ℝ → ℝ) x =
          cellInnerVal n i v₁ u + cellInnerVal n i v₂ u
        exact unitIntervalL2_cell_integral_add (u : UnitIntervalL2)
          (v₁ : UnitIntervalL2) (v₂ : UnitIntervalL2) h0 h1 h2
      map_smul' := fun c v ↦ by
        ext u
        obtain ⟨h0, h1, h2⟩ := cell_interval_bounds n i
        change ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
            (u : ℝ → ℝ) x * ((c • (v : UnitIntervalL2) : UnitIntervalL2) : ℝ → ℝ) x =
          c * cellInnerVal n i v u
        exact unitIntervalL2_cell_integral_smul (u : UnitIntervalL2)
          (v : UnitIntervalL2) c h0 h1 h2 }
    1
    fun v u ↦ by
      obtain ⟨h0, h1, h2⟩ := cell_interval_bounds n i
      change |cellInnerVal n i v u| ≤ 1 * ‖v‖ * ‖u‖
      rw [one_mul, mul_comm ‖v‖ ‖u‖]
      exact unitIntervalL2_abs_intervalIntegral_mul_le
        (u : UnitIntervalL2) (v : UnitIntervalL2) h0 h1 h2

/-- Evaluation formula for `cellInnerL`. -/
@[simp, grind =]
theorem cellInnerL_apply (n : ℕ) (i : Fin n) (v u : H01) :
    cellInnerL n i v u =
      ∫ x in meshNode n i.1..meshNode n (i.1 + 1), (u : ℝ → ℝ) x * (v : ℝ → ℝ) x := by
  unfold cellInnerL
  rw [LinearMap.mkContinuous₂_apply]
  rfl

private def cellDerivFun (n : ℕ) (i : Fin n) (f : UnitIntervalL2) : H01 →ₗ[ℝ] ℝ where
  toFun v := ∫ x in meshNode n i.1..meshNode n (i.1 + 1), (f : ℝ → ℝ) x * (v : ℝ → ℝ) x
  map_add' v₁ v₂ := by
    obtain ⟨h0, h1, h2⟩ := cell_interval_bounds n i
    change ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
        (f : ℝ → ℝ) x *
          (((v₁ : UnitIntervalL2) + (v₂ : UnitIntervalL2) : UnitIntervalL2) : ℝ → ℝ) x = _
    exact unitIntervalL2_cell_integral_add f
      (v₁ : UnitIntervalL2) (v₂ : UnitIntervalL2) h0 h1 h2
  map_smul' c v := by
    obtain ⟨h0, h1, h2⟩ := cell_interval_bounds n i
    change ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
        (f : ℝ → ℝ) x * ((c • (v : UnitIntervalL2) : UnitIntervalL2) : ℝ → ℝ) x = _
    simpa only [RingHom.id_apply, smul_eq_mul] using
      unitIntervalL2_cell_integral_smul f (v : UnitIntervalL2) c h0 h1 h2

/-- Cellwise streamline-diffusion forcing `v ↦ ∫_{x_i}^{x_{i+1}} f(x) v'(x) dx`. -/
def cellDerivForcing (n : ℕ) (i : Fin n) (f : UnitIntervalL2) : StrongDual ℝ H01 :=
  LinearMap.mkContinuous (cellDerivFun n i f) ‖f‖ fun v ↦ by
    obtain ⟨h0, h1, h2⟩ := cell_interval_bounds n i
    change |∫ x in meshNode n i.1..meshNode n (i.1 + 1),
        (f : ℝ → ℝ) x * (v : ℝ → ℝ) x| ≤ ‖f‖ * ‖v‖
    exact unitIntervalL2_abs_intervalIntegral_mul_le f (v : UnitIntervalL2) h0 h1 h2

/-- Evaluation formula for `cellDerivForcing`. -/
@[simp, grind =]
theorem cellDerivForcing_apply (n : ℕ) (i : Fin n) (f : UnitIntervalL2) (v : H01) :
    cellDerivForcing n i f v =
      ∫ x in meshNode n i.1..meshNode n (i.1 + 1), (f : ℝ → ℝ) x * (v : ℝ → ℝ) x := by
  unfold cellDerivForcing
  rw [LinearMap.mkContinuous_apply]
  rfl

/-- Streamline-diffusion bilinear form `\eqref{SD4model-h}`:
`b_{sd}(w, u) = ε (u', w') + (u', w) + ∑_i δ_i ∫_{x_{i-1}}^{x_i} u' w'`. -/
def sdBilinearForm (n : ℕ) (ε : ℝ) (δ : Fin n → ℝ) : H01 →L[ℝ] H01 →L[ℝ] ℝ :=
  convDiffForm ε + ∑ i : Fin n, δ i • cellInnerL n i

/-- Unfolding identity for `sdBilinearForm`. -/
theorem sdBilinearForm_def (n : ℕ) (ε : ℝ) (δ : Fin n → ℝ) :
    sdBilinearForm n ε δ = convDiffForm ε + ∑ i : Fin n, δ i • cellInnerL n i := by rfl

/-- Evaluation formula for `sdBilinearForm`. -/
@[simp, grind =]
theorem sdBilinearForm_apply (n : ℕ) (ε : ℝ) (δ : Fin n → ℝ) (w u : H01) :
    sdBilinearForm n ε δ w u =
      ε * ⟪u, w⟫_ℝ + convectionForm w u +
        ∑ i : Fin n, δ i *
          ∫ x in meshNode n i.1..meshNode n (i.1 + 1), (u : ℝ → ℝ) x * (w : ℝ → ℝ) x := by
  simp [sdBilinearForm_def]

/-- Streamline-diffusion right-hand-side functional `\eqref{SD4model-h}`:
`F_{sd}(w) = (f, w) + ∑_i δ_i ∫_{x_{i-1}}^{x_i} f w'`. -/
def sdForcing (n : ℕ) (δ : Fin n → ℝ) (f : UnitIntervalL2) : StrongDual ℝ H01 :=
  l2Forcing f + ∑ i : Fin n, δ i • cellDerivForcing n i f

/-- Unfolding identity for `sdForcing`. -/
theorem sdForcing_def (n : ℕ) (δ : Fin n → ℝ) (f : UnitIntervalL2) :
    sdForcing n δ f = l2Forcing f + ∑ i : Fin n, δ i • cellDerivForcing n i f := by rfl

/-- Evaluation formula for `sdForcing`. -/
@[simp, grind =]
theorem sdForcing_apply (n : ℕ) (δ : Fin n → ℝ) (f : UnitIntervalL2) (w : H01) :
    sdForcing n δ f w =
      l2Forcing f w +
        ∑ i : Fin n, δ i *
          ∫ x in meshNode n i.1..meshNode n (i.1 + 1), (f : ℝ → ℝ) x * (w : ℝ → ℝ) x := by
  simp [sdForcing_def]

/-- Streamline-diffusion load vector `F_{SD}` with uniform weight `δ = 2h/3`. -/
def sdLoadVec (n : ℕ) (f : UnitIntervalL2) : Fin (n - 1) → ℝ :=
  fun i ↦ sdForcing n (fun _ ↦ 2 * meshStep n / 3) f (hatBasisH01 n i)

/-- Entry evaluation lemma for `sdLoadVec`. -/
@[simp, grind =]
theorem sdLoadVec_apply (n : ℕ) (f : UnitIntervalL2) (i : Fin (n - 1)) :
    sdLoadVec n f i =
      sdForcing n (fun _ ↦ 2 * meshStep n / 3) f (hatBasisH01 n i) := by rfl

/-- Squared streamline-diffusion norm `‖v‖_{sd}^2 = ε |v|^2 + δ |v|^2`. -/
def sdNormSq (ε δ : ℝ) (v : H01) : ℝ := (ε + δ) * ‖v‖ ^ 2

/-- Unfolding identity for `sdNormSq`. -/
theorem sdNormSq_def (ε δ : ℝ) (v : H01) : sdNormSq ε δ v = (ε + δ) * ‖v‖ ^ 2 := by rfl

/-- Squared balanced norm `‖v‖_B^2 = ε |v|^2 + ‖v‖_{L^2}^2`. -/
def balancedNormSq (ε : ℝ) (v : H01) : ℝ := ε * ‖v‖ ^ 2 + ‖h01ValueL v‖ ^ 2

/-- Unfolding identity for `balancedNormSq`. -/
theorem balancedNormSq_def (ε : ℝ) (v : H01) :
    balancedNormSq ε v = ε * ‖v‖ ^ 2 + ‖h01ValueL v‖ ^ 2 := by rfl

end Papers.arxiv_2302_07809

end
