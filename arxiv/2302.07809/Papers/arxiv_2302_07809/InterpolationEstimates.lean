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

public import Papers.arxiv_2302_07809.GreenStability
public import Papers.arxiv_2302_07809.Linear1D
public import PaperLib.Analysis.Sobolev.IntervalWirtinger
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import PaperLib.NumericalAnalysis.FiniteElement.BrambleHilbert

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Appendix 7.2: `L^2` Linear Interpolation Estimates (`arXiv:2302.07809v2`)

Formalization of Appendix Subsection 7.2 ("Linear interpolant approximation properties"):

1. **Full uniform `P^1` interpolant**: `fullP1Interp`, continuity, coincidence with
   `Real.globalP1Interp` under homogeneous Dirichlet boundary values, nodal interpolation, and
   cellwise agreement with `Real.endpointLinearInterp`.
2. **First-order `O(h)` `L^2` estimates** (`\eqref{eq:L2split}`, `\eqref{eq:L2-estim}`,
   Proposition 7.4 `\eqref{eq:L2err-Int}`, `\eqref{eq:L2err-Int2}`): `W^{1,2}(0, 1)` functions
   with `u' ∈ L^\infty(0, 1)`, `C([0, 1]) ∩ C^1(0, 1)` functions, and classical/variational
   convection-diffusion solutions (`ε`-uniform `O(h)` rate).
3. **Second-order `O(h^2)` `L^2` estimates** (`\eqref{eq:P}`, `\eqref{eq:L2-estim2}`,
   `\eqref{eq:L2err-Int4}`): zero-mean Neumann Poincaré–Wirtinger inequality, cellwise and global
   `H^2(0, 1)` error bounds, and the `ε`-dependent `O(h^2)` rate `(2 / (ε π)) h^2 ‖f‖_∞` for
   classical and variational solutions.

## Main declarations (`namespace Papers.«arxiv-2302.07809»`)

* `fullP1Interp`, `continuous_fullP1Interp`, `fullP1Interp_eq_globalP1Interp`,
  `fullP1Interp_node`, `fullP1Interp_eq_endpointLinearInterp`
* `w1pRep`, `continuous_w1pRep`, `w1pRep_ae_eq_value`, `l2ErrorSq_eq_sum_mesh`,
  `cell_l2ErrorSq_fullP1Interp_le`, `l2ErrorSq_fullP1Interp_le`, `l2Err_fullP1Interp_le`,
  `l2ErrorSq_fullP1Interp_le_of_hasDerivAt`, `l2Err_fullP1Interp_le_of_hasDerivAt`,
  `l2Err_fullP1Interp_classical_le`, `l2Err_fullP1Interp_variational_le`
* `interval_wirtinger_zero_mean`, `interval_wirtinger_zero_mean_of_continuousOn`,
  `cell_deriv_l2ErrorSq_le_h2`, `cell_l2ErrorSq_fullP1Interp_h2_le_sharp`,
  `cell_l2ErrorSq_fullP1Interp_h2_le`, `l2ErrorSq_fullP1Interp_h2_le`,
  `l2Err_fullP1Interp_h2_le`, `l2Err_fullP1Interp_h2_le_norm`,
  `l2Err_fullP1Interp_classical_h2_le`, `l2Err_fullP1Interp_variational_h2_le`

## Source correspondence

`NotesArxivFE4CD-V2.tex` (`arXiv:2302.07809v2`):
* Appendix Subsection 7.2 (`\eqref{eq:L2split}`–`\eqref{eq:L2err-Int4}`, Proposition 7.4,
  lines 1401–1479)
-/

public section

noncomputable section

namespace Papers.arxiv_2302_07809

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

local instance instIsFiniteMeasureIoo01Interp :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

local instance instIsFiniteMeasureOpensIoo01Interp :
    IsFiniteMeasure (volume.restrict
      ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-! ### 1. Full Uniform `P^1` Nodal Interpolant on `[0, 1]` -/

/-- Full uniform-mesh piecewise-linear nodal interpolant `u_I` on `[0, 1]`, retaining both
endpoint terms `u(0) φ_0 + u(1) φ_n` together with the interior `Real.globalP1Interp`. -/
def fullP1Interp (n : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u 0 * hatFun n 0 x + Real.globalP1Interp 0 1 n u x + u 1 * hatFun n n x

/-- Unfolding identity for `fullP1Interp`. -/
theorem fullP1Interp_def (n : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    fullP1Interp n u x =
      u 0 * hatFun n 0 x + Real.globalP1Interp 0 1 n u x + u 1 * hatFun n n x := by rfl

/-- Continuity of `fullP1Interp n u` on `ℝ`. -/
theorem continuous_fullP1Interp (n : ℕ) (u : ℝ → ℝ) : Continuous (fullP1Interp n u) := by
  rw [show fullP1Interp n u =
      fun x ↦ u 0 * hatFun n 0 x + Real.globalP1Interp 0 1 n u x + u 1 * hatFun n n x from rfl]
  exact ((continuous_const.mul (continuous_hatFun n 0)).add
    (Real.continuous_globalP1Interp 0 1 n u)).add (continuous_const.mul (continuous_hatFun n n))

/-- When `u 0 = 0` and `u 1 = 0`, `fullP1Interp n u` coincides everywhere with
`Real.globalP1Interp 0 1 n u`. -/
theorem fullP1Interp_eq_globalP1Interp {n : ℕ} {u : ℝ → ℝ} (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    fullP1Interp n u = Real.globalP1Interp 0 1 n u := by
  ext x
  simp [fullP1Interp_def, hu0, hu1]

/-- Nodal interpolation identity `(fullP1Interp n u)(x_k) = u(x_k)` for every node `0 ≤ k ≤ n`
when `1 ≤ n`. -/
@[simp, grind =]
theorem fullP1Interp_node {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (u : ℝ → ℝ) :
    fullP1Interp n u (meshNode n k) = u (meshNode n k) := by
  rw [fullP1Interp_def]
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
  · have h0n : (n : ℕ) ≠ 0 := by omega
    rw [meshNode_zero, Real.globalP1Interp_left zero_lt_one n u, ← meshNode_zero n,
      hatFun_node hn 0 0, hatFun_node hn n 0]
    simp [h0n, meshNode_zero]
  · rcases eq_or_lt_of_le hk with hkn_eq | hkn
    · have hn0 : (0 : ℕ) ≠ n := by omega
      rw [hkn_eq, meshNode_self hn, Real.globalP1Interp_right zero_lt_one n u, ← meshNode_self hn,
        hatFun_node hn 0 n, hatFun_node hn n n]
      simp [hn0, meshNode_self hn]
    · have h0k : (0 : ℕ) ≠ k := by omega
      have hnk : (n : ℕ) ≠ k := by omega
      rw [hatFun_node hn 0 k, hatFun_node hn n k,
        ite_eq_right_iff.mpr (fun h ↦ absurd h h0k),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnk),
        meshNode_def, Real.globalP1Interp_node zero_lt_one hk0 hkn u]
      ring

private lemma fullP1Interp_eq_sum_range {n : ℕ} (hn : 1 ≤ n) (u : ℝ → ℝ) (x : ℝ) :
    fullP1Interp n u x = ∑ k ∈ Finset.range (n + 1), u (meshNode n k) * hatFun n k x := by
  have hIoo_sub : Finset.Ioo 0 n ⊆ Finset.range (n + 1) := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_Ioo.mp hk).2)
  have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hn_mem : n ∈ (Finset.range (n + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (Nat.lt_succ_self n)⟩
  have hrest : ((Finset.range (n + 1)).erase 0).erase n = Finset.Ioo 0 n := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ioo]
    omega
  rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hn_mem, hrest,
    meshNode_zero, meshNode_self hn, fullP1Interp_def, Real.globalP1Interp_def]
  simp_rw [← meshNode_def, ← hatFun_def]
  ring

private lemma hatFun_on_cell_right_interp {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {x : ℝ}
    (hx : x ∈ Icc (meshNode n m) (meshNode n (m + 1))) :
    hatFun n m x = (meshNode n (m + 1) - x) / meshStep n := by
  have hh := meshStep_pos hn
  have hdiff := meshNode_succ_sub n m
  rw [hatFun_def, Real.hatBasisFun_def, ← meshNode_def, ← meshStep_def,
    abs_of_nonneg (sub_nonneg.mpr hx.1),
    show 1 - (x - meshNode n m) / meshStep n = (meshNode n (m + 1) - x) / meshStep n by
      rw [eq_div_iff hh.ne']; linarith [div_mul_cancel₀ (x - meshNode n m) hh.ne'],
    max_eq_right (div_nonneg (sub_nonneg.mpr hx.2) hh.le)]

private lemma hatFun_on_cell_left_interp {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {x : ℝ}
    (hx : x ∈ Icc (meshNode n m) (meshNode n (m + 1))) :
    hatFun n (m + 1) x = (x - meshNode n m) / meshStep n := by
  have hh := meshStep_pos hn
  have hdiff := meshNode_succ_sub n m
  rw [hatFun_def, Real.hatBasisFun_def, ← meshNode_def, ← meshStep_def, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hx.2),
    show 1 - (meshNode n (m + 1) - x) / meshStep n = (x - meshNode n m) / meshStep n by
      rw [eq_div_iff hh.ne']; linarith [div_mul_cancel₀ (meshNode n (m + 1) - x) hh.ne'],
    max_eq_right (div_nonneg (sub_nonneg.mpr hx.1) hh.le)]

private lemma hatFun_on_cell_other_interp {n : ℕ} (hn : 1 ≤ n) (m r : ℕ) (hrm : r ≠ m)
    (hrm1 : r ≠ m + 1) {x : ℝ} (hx : x ∈ Icc (meshNode n m) (meshNode n (m + 1))) :
    hatFun n r x = 0 := by
  rw [hatFun_def]
  rcases lt_or_gt_of_ne hrm with hlt | hgt
  · have hle : Real.uniformMeshNode 0 1 n (r + 1) ≤ x := by
      rw [← meshNode_def]; exact (meshNode_mono (by omega : r + 1 ≤ m)).trans hx.1
    exact Real.hatBasisFun_eq_zero_of_succ_le zero_lt_one hn r hle
  · have hle : x ≤ Real.uniformMeshNode 0 1 n (r - 1) := by
      rw [← meshNode_def]; exact hx.2.trans (meshNode_mono (by omega : m + 1 ≤ r - 1))
    exact Real.hatBasisFun_eq_zero_of_le_pred zero_lt_one hn (by omega) hle

/-- Cellwise coincidence of `fullP1Interp n u` with the local endpoint interpolant
`Real.endpointLinearInterp (meshNode n i.1) (meshNode n (i.1 + 1)) u` on `[x_i, x_{i+1}]`. -/
theorem fullP1Interp_eq_endpointLinearInterp {n : ℕ} (hn : 1 ≤ n) (u : ℝ → ℝ) (i : Fin n)
    {x : ℝ} (hx : x ∈ Icc (meshNode n i.1) (meshNode n (i.1 + 1))) :
    fullP1Interp n u x =
      Real.endpointLinearInterp (meshNode n i.1) (meshNode n (i.1 + 1)) u x := by
  have hh := meshStep_pos hn
  have hdiff := meshNode_succ_sub n i.1
  have hi_mem : i.1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_lt i.isLt)
  have hi1_mem : i.1 + 1 ∈ (Finset.range (n + 1)).erase i.1 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [fullP1Interp_eq_sum_range hn, ← Finset.add_sum_erase _ _ hi_mem,
    ← Finset.add_sum_erase _ _ hi1_mem]
  have hrest : ∑ k ∈ ((Finset.range (n + 1)).erase i.1).erase (i.1 + 1),
      u (meshNode n k) * hatFun n k x = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    rw [hatFun_on_cell_other_interp hn i.1 k hk.2.1 hk.1 hx, mul_zero]
  rw [hrest, add_zero, hatFun_on_cell_right_interp hn i.1 hx,
    hatFun_on_cell_left_interp hn i.1 hx, Real.endpointLinearInterp_def, hdiff]
  have hx1_eq : meshNode n (i.1 + 1) = meshNode n i.1 + meshStep n := by linarith
  rw [hx1_eq]
  field_simp [hh.ne']
  ring

/-! ### 2. `W^{1,2}` Representative, `L^2` Splitting, and First-Order `O(h)` Bounds -/

/-- Canonical continuous representative on `ℝ` (clamped outside `[0, 1]`) of
`u ∈ W^{1,2}(0, 1)`. -/
def w1pRep (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) (x : ℝ) : ℝ :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one u (projIcc (0 : ℝ) 1 zero_le_one x)

/-- Unfolding identity for `w1pRep`. -/
theorem w1pRep_def (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) (x : ℝ) :
    w1pRep u x =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one u
        (projIcc (0 : ℝ) 1 zero_le_one x) := by rfl

/-- Continuity of `w1pRep u` on `ℝ`. -/
theorem continuous_w1pRep (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    Continuous (w1pRep u) := by
  have heq : w1pRep u =
      fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u
        (projIcc (0 : ℝ) 1 zero_le_one x) := by
    ext x; rfl
  rw [heq]
  exact (TauCeti.W1p.intervalRepresentativeL zero_lt_one u).continuous.comp continuous_projIcc

/-- `w1pRep u` agrees almost everywhere on `(0, 1)` with `TauCeti.W1p.value u`. -/
theorem w1pRep_ae_eq_value (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    w1pRep u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (TauCeti.W1p.value u : ℝ → ℝ) :=
  (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u).symm

/-- Agreement of `w1pRep u` with any continuous representative `g` on `[0, 1]`. -/
theorem w1pRep_eq_of_continuousOn (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hae : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    w1pRep u x = g x := by
  rw [w1pRep_def, projIcc_of_mem zero_le_one hx]
  exact TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn zero_lt_one u hg hae hx

private lemma w1pRep_sub_eq_integral (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    w1pRep u b - w1pRep u a = ∫ s in a..b, (TauCeti.W1p.gradient u : ℝ → ℝ) s := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one u
    ⟨a, ha⟩ ⟨b, hb⟩
  rw [w1pRep_def, w1pRep_def, projIcc_of_mem zero_le_one ha, projIcc_of_mem zero_le_one hb]
  exact hftc.symm

private lemma intervalIntegral_eq_of_ae_Ioo_cell {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) :
    ∫ s in a..b, f s = ∫ s in a..b, g s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

private lemma intervalIntegral_mono_ae_Ioo_cell {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ᵐ s ∂volume.restrict (Ioo a b), f s ≤ g s) :
    ∫ s in a..b, f s ≤ ∫ s in a..b, g s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hf)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hg) h

private lemma meshNode_mem_Icc01 {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ n) :
    meshNode n k ∈ Icc (0 : ℝ) 1 :=
  ⟨meshNode_nonneg n k, meshNode_le_one hn hk⟩

private lemma fullP1Interp_eqOn_of_eqOn {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ}
    (h : EqOn f g (Icc (0 : ℝ) 1)) :
    fullP1Interp n f = fullP1Interp n g := by
  ext x
  rw [fullP1Interp_eq_sum_range hn, fullP1Interp_eq_sum_range hn]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [h (meshNode_mem_Icc01 hn hk_le)]

/-- Cellwise `L^2` splitting `\eqref{eq:L2split}` of `‖g - u_I‖^2_{L^2(0, 1)}` across the `n`
uniform subintervals `[x_i, x_{i+1}]`. -/
theorem l2ErrorSq_eq_sum_mesh {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    ∫ x in (0 : ℝ)..1, (g x - fullP1Interp n g x) ^ 2 =
      ∑ i : Fin n, ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
        (g x - fullP1Interp n g x) ^ 2 := by
  have hint : IntervalIntegrable (fun x ↦ (g x - fullP1Interp n g x) ^ 2) volume 0 1 :=
    ((hg.sub (continuous_fullP1Interp n g).continuousOn).pow 2).intervalIntegrable_of_Icc
      zero_le_one
  exact (sum_intervalIntegral_mesh hn hint).symm

/-- Master cell error inequality: if `v` is continuous on `[a, b]` (`a ≤ b`) and
`v(x) = ∫_a^x v'(s) ds` for all `x ∈ [a, b]` with `v' ∈ L^2(a, b)`, then
`∫_a^b v(x)^2 dx ≤ ((b - a)^2 / 2) ∫_a^b v'(s)^2 ds`. -/
private lemma cell_l2ErrorSq_le_integral_deriv_sq {a b : ℝ} (hab : a ≤ b) {v v' : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc a b))
    (hv'_sq : IntervalIntegrable (fun s ↦ v' s ^ 2) volume a b)
    (hftc : ∀ x ∈ Icc a b, v x = ∫ s in a..x, v' s) :
    ∫ x in a..b, v x ^ 2 ≤ ((b - a) ^ 2 / 2) * ∫ s in a..b, v' s ^ 2 := by
  have hint_nn : 0 ≤ ∫ s in a..b, v' s ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hpt : ∀ x ∈ Icc a b, v x ^ 2 ≤ (x - a) * ∫ s in a..b, v' s ^ 2 := fun x hx ↦ by
    have hx_u : x ∈ uIcc a b := by rw [uIcc_of_le hab]; exact hx
    have hax_sq : IntervalIntegrable (fun s ↦ v' s ^ 2) volume a x :=
      hv'_sq.mono_set (uIcc_subset_uIcc left_mem_uIcc hx_u)
    have hxb_sq : IntervalIntegrable (fun s ↦ v' s ^ 2) volume x b :=
      hv'_sq.mono_set (uIcc_subset_uIcc hx_u right_mem_uIcc)
    have hcs0 := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq (g := fun s ↦ |v' s|)
      hx.1 (by simpa only [sq_abs] using hax_sq)
    simp only [sq_abs] at hcs0
    have hnorm : |v x| ≤ ∫ s in a..x, |v' s| := by
      rw [hftc x hx, ← Real.norm_eq_abs]
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm hx.1 (f := v') (μ := volume)
    have hle_sqrt : |v x| ≤ √(x - a) * √(∫ s in a..x, v' s ^ 2) := hnorm.trans hcs0
    have hsq1 : v x ^ 2 ≤ (x - a) * ∫ s in a..x, v' s ^ 2 := by
      have hsq_ax : 0 ≤ ∫ s in a..x, v' s ^ 2 :=
        intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ sq_nonneg _
      calc
        v x ^ 2 = |v x| ^ 2 := (sq_abs _).symm
        _ ≤ (√(x - a) * √(∫ s in a..x, v' s ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hle_sqrt 2
        _ = (x - a) * ∫ s in a..x, v' s ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hx.1), Real.sq_sqrt hsq_ax]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hax_sq hxb_sq
    have hxb_nn : 0 ≤ ∫ s in x..b, v' s ^ 2 :=
      intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ sq_nonneg _
    have hmono_int : ∫ s in a..x, v' s ^ 2 ≤ ∫ s in a..b, v' s ^ 2 := by linarith
    exact hsq1.trans (mul_le_mul_of_nonneg_left hmono_int (sub_nonneg.mpr hx.1))
  have hlhs_int : IntervalIntegrable (fun x ↦ v x ^ 2) volume a b :=
    (hv_cont.pow 2).intervalIntegrable_of_Icc hab
  have hrhs_int : IntervalIntegrable (fun x ↦ (x - a) * ∫ s in a..b, v' s ^ 2) volume a b :=
    ((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable a b
  have hmono := intervalIntegral.integral_mono_on hab hlhs_int hrhs_int hpt
  have hlin : ∫ x in a..b, (x - a) = (b - a) ^ 2 / 2 := by
    have hprim : ∀ x ∈ uIcc a b, HasDerivAt (fun t ↦ (t - a) ^ 2 / 2) (x - a) x := fun x _ ↦
      ((((hasDerivAt_id' x).sub_const a).pow 2).div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((continuous_id.sub continuous_const).intervalIntegrable a b)]
    ring
  rw [intervalIntegral.integral_mul_const, hlin] at hmono
  exact hmono

private lemma w1p_cell_error_ftc (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a < b) :
    let slope := (w1pRep u b - w1pRep u a) / (b - a)
    (∀ x ∈ Icc a b,
      w1pRep u x - Real.endpointLinearInterp a b (w1pRep u) x =
        ∫ s in a..x, ((TauCeti.W1p.gradient u : ℝ → ℝ) s - slope)) ∧
    IntervalIntegrable (fun s ↦ ((TauCeti.W1p.gradient u : ℝ → ℝ) s - slope) ^ 2) volume a b := by
  intro slope
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
  have hu'_ii01 : IntervalIntegrable (TauCeti.W1p.gradient u : ℝ → ℝ) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      ((Lp.memLp (TauCeti.W1p.gradient u)).integrable one_le_two)
  have hu'2_ii01 : IntervalIntegrable (fun s ↦ (TauCeti.W1p.gradient u : ℝ → ℝ) s ^ 2)
      volume 0 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 ?_
    exact (Lp.memLp (TauCeti.W1p.gradient u)).integrable_sq
  have hab_u : uIcc a b ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hab.le, uIcc_of_le zero_le_one]; exact hsub
  have hu'_ab : IntervalIntegrable (TauCeti.W1p.gradient u : ℝ → ℝ) volume a b :=
    hu'_ii01.mono_set hab_u
  have hu'2_ab : IntervalIntegrable (fun s ↦ (TauCeti.W1p.gradient u : ℝ → ℝ) s ^ 2)
      volume a b := hu'2_ii01.mono_set hab_u
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have hax_u : uIcc a x ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc ha.1 (hx.2.trans hb.2)
    have hu'_ax : IntervalIntegrable (TauCeti.W1p.gradient u : ℝ → ℝ) volume a x :=
      hu'_ii01.mono_set hax_u
    rw [intervalIntegral.integral_sub hu'_ax intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul,
      ← w1pRep_sub_eq_integral u ha (hsub hx), Real.endpointLinearInterp_def]
    dsimp only [slope]; ring
  · have hexp : (fun s ↦ ((TauCeti.W1p.gradient u : ℝ → ℝ) s - slope) ^ 2) =
        fun s ↦ (TauCeti.W1p.gradient u : ℝ → ℝ) s ^ 2 -
          (2 * slope) * (TauCeti.W1p.gradient u : ℝ → ℝ) s + slope ^ 2 := by ext s; ring
    rw [hexp]
    exact (hu'2_ab.sub (hu'_ab.const_mul (2 * slope))).add intervalIntegrable_const

private lemma meshCell_geom {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    meshNode n i.1 < meshNode n (i.1 + 1) ∧
      meshNode n (i.1 + 1) - meshNode n i.1 = meshStep n ∧
      meshNode n i.1 ∈ Icc (0 : ℝ) 1 ∧ meshNode n (i.1 + 1) ∈ Icc (0 : ℝ) 1 :=
  ⟨meshNode_lt_succ hn i.1, meshNode_succ_sub n i.1,
    meshNode_mem_Icc01 hn (Nat.le_of_lt i.isLt), meshNode_mem_Icc01 hn i.isLt⟩

private lemma cell_l2ErrorSq_fullP1Interp_le_deriv_sq {n : ℕ} (hn : 1 ≤ n)
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) (i : Fin n) :
    ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
      (w1pRep u x - fullP1Interp n (w1pRep u) x) ^ 2 ≤
      (meshStep n ^ 2 / 2) *
        ∫ s in meshNode n i.1..meshNode n (i.1 + 1),
          ((TauCeti.W1p.gradient u : ℝ → ℝ) s -
            (w1pRep u (meshNode n (i.1 + 1)) - w1pRep u (meshNode n i.1)) / meshStep n) ^ 2 := by
  obtain ⟨hab, hba, ha, hb⟩ := meshCell_geom hn i
  set a := meshNode n i.1
  set b := meshNode n (i.1 + 1)
  have hcongr : ∫ x in a..b, (w1pRep u x - fullP1Interp n (w1pRep u) x) ^ 2 =
      ∫ x in a..b, (w1pRep u x - Real.endpointLinearInterp a b (w1pRep u) x) ^ 2 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le hab.le] at hx
      rw [fullP1Interp_eq_endpointLinearInterp hn (w1pRep u) i hx]
  rw [hcongr]
  obtain ⟨hftc, herr'_ii⟩ := w1p_cell_error_ftc u ha hb hab
  have hv_cont : ContinuousOn (fun x ↦ w1pRep u x - Real.endpointLinearInterp a b (w1pRep u) x)
      (Icc a b) :=
    ((continuous_w1pRep u).sub (Real.continuous_endpointLinearInterp a b (w1pRep u))).continuousOn
  have hmaster := cell_l2ErrorSq_le_integral_deriv_sq hab.le hv_cont herr'_ii hftc
  rwa [hba] at hmaster

/-- Cellwise `L^2` interpolation estimate `\eqref{eq:L2-estim}`: for `u ∈ W^{1,2}(0, 1)` with
`|u'| ≤ M` a.e. on `(0, 1)`, on every cell `[x_i, x_{i+1}]` of step `h = 1 / n`,
`∫_{x_i}^{x_{i+1}} (u - u_I)^2 ≤ (h^3 / 2) M^2`. -/
theorem cell_l2ErrorSq_fullP1Interp_le {n : ℕ} (hn : 1 ≤ n)
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) {M : ℝ}
    (hu' : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), |(TauCeti.W1p.gradient u : ℝ → ℝ) s| ≤ M)
    (i : Fin n) :
    ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
      (w1pRep u x - fullP1Interp n (w1pRep u) x) ^ 2 ≤
        (meshStep n ^ 3 / 2) * M ^ 2 := by
  obtain ⟨hab, hba, ha, hb⟩ := meshCell_geom hn i
  set a := meshNode n i.1
  set b := meshNode n (i.1 + 1)
  have hmaster := cell_l2ErrorSq_fullP1Interp_le_deriv_sq hn u i
  set slope := (w1pRep u b - w1pRep u a) / meshStep n
  have hu'_ab : IntervalIntegrable (TauCeti.W1p.gradient u : ℝ → ℝ) volume a b :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      ((Lp.memLp (TauCeti.W1p.gradient u)).integrable one_le_two)).mono_set
        (by rw [uIcc_of_le hab.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha.1 hb.2)
  have hu'2_ab : IntervalIntegrable (fun s ↦ (TauCeti.W1p.gradient u : ℝ → ℝ) s ^ 2)
      volume a b := by
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 ?_).mono_set
      (by rw [uIcc_of_le hab.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha.1 hb.2)
    exact (Lp.memLp (TauCeti.W1p.gradient u)).integrable_sq
  have hint_g : ∫ s in a..b, (TauCeti.W1p.gradient u : ℝ → ℝ) s = (b - a) * slope := by
    rw [← w1pRep_sub_eq_integral u ha hb, hba]
    dsimp only [slope]
    rw [mul_div_cancel₀ _ (meshStep_pos hn).ne']
  have horth : ∫ s in a..b, ((TauCeti.W1p.gradient u : ℝ → ℝ) s - slope) ^ 2 ≤
      ∫ s in a..b, (TauCeti.W1p.gradient u : ℝ → ℝ) s ^ 2 := by
    have hexp : (fun s ↦ ((TauCeti.W1p.gradient u : ℝ → ℝ) s - slope) ^ 2) =
        fun s ↦ (TauCeti.W1p.gradient u : ℝ → ℝ) s ^ 2 -
          (2 * slope) * (TauCeti.W1p.gradient u : ℝ → ℝ) s + slope ^ 2 := by ext s; ring
    rw [hexp, intervalIntegral.integral_add
        (hu'2_ab.sub (hu'_ab.const_mul (2 * slope))) intervalIntegrable_const,
      intervalIntegral.integral_sub hu'2_ab (hu'_ab.const_mul (2 * slope)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hint_g]
    nlinarith [hab, sq_nonneg slope]
  have hM_bound : ∫ s in a..b, (TauCeti.W1p.gradient u : ℝ → ℝ) s ^ 2 ≤ (b - a) * M ^ 2 := by
    have hle_ae : ∀ᵐ s ∂volume.restrict (Ioo a b),
        (TauCeti.W1p.gradient u : ℝ → ℝ) s ^ 2 ≤ M ^ 2 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (meshCell_subset_Ioo hn i) hu']
        with s hs
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    have hmono := intervalIntegral_mono_ae_Ioo_cell hab.le hu'2_ab
      intervalIntegrable_const hle_ae
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hcomb := hmaster.trans
    (mul_le_mul_of_nonneg_left (horth.trans hM_bound) (div_nonneg (sq_nonneg _) zero_le_two))
  rw [hba] at hcomb
  linarith [show (meshStep n ^ 2 / 2) * (meshStep n * M ^ 2) = (meshStep n ^ 3 / 2) * M ^ 2 by
    ring]

/-- **Proposition 7.4** (`\eqref{eq:L2err-Int}`, squared `L^2` form): for `u ∈ W^{1,2}(0, 1)`
with `|u'| ≤ M` a.e. on `(0, 1)` and uniform step `h = 1 / n` (`1 ≤ n`),
`∫_0^1 (u - u_I)^2 dx ≤ (h^2 / 2) M^2`. -/
theorem l2ErrorSq_fullP1Interp_le {n : ℕ} (hn : 1 ≤ n)
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) {M : ℝ}
    (hu' : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), |(TauCeti.W1p.gradient u : ℝ → ℝ) s| ≤ M) :
    ∫ x in (0 : ℝ)..1, (w1pRep u x - fullP1Interp n (w1pRep u) x) ^ 2 ≤
      (meshStep n ^ 2 / 2) * M ^ 2 := by
  rw [l2ErrorSq_eq_sum_mesh hn (continuous_w1pRep u).continuousOn]
  have hsum : ∑ i : Fin n, ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
      (w1pRep u x - fullP1Interp n (w1pRep u) x) ^ 2 ≤
      ∑ _i : Fin n, (meshStep n ^ 3 / 2) * M ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ cell_l2ErrorSq_fullP1Interp_le hn u hu' i
  refine hsum.trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, meshStep_eq]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn0]

/-- **Proposition 7.4** (`\eqref{eq:L2err-Int}`, `L^2`-norm form):
`‖u - u_I‖_{L^2(0, 1)} ≤ (h / √2) M`. -/
theorem l2Err_fullP1Interp_le {n : ℕ} (hn : 1 ≤ n)
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) {M : ℝ} (hM : 0 ≤ M)
    (hu' : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), |(TauCeti.W1p.gradient u : ℝ → ℝ) s| ≤ M) :
    Real.sqrt (∫ x in (0 : ℝ)..1, (w1pRep u x - fullP1Interp n (w1pRep u) x) ^ 2) ≤
      (meshStep n / Real.sqrt 2) * M := by
  have hsq := l2ErrorSq_fullP1Interp_le hn u hu'
  have hrhs_eq : (meshStep n ^ 2 / 2) * M ^ 2 = ((meshStep n / Real.sqrt 2) * M) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
  rw [hrhs_eq] at hsq
  have hnn : 0 ≤ (meshStep n / Real.sqrt 2) * M :=
    mul_nonneg (div_nonneg (meshStep_pos hn).le (Real.sqrt_nonneg 2)) hM
  simpa only [Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hsq

private lemma exists_w1p_of_hasDerivAt_Ioo {u u' : ℝ → ℝ}
    (hc : ContinuousOn u (Icc (0 : ℝ) 1))
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (u' x) x)
    {M : ℝ} (hbd : ∀ x ∈ Ioo (0 : ℝ) 1, |u' x| ≤ M) :
    ∃ w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      (∀ x ∈ Icc (0 : ℝ) 1, w1pRep w x = u x) ∧
      (TauCeti.W1p.gradient w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u' := by
  have hderiv_eq : (deriv u) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u' := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (hd x hx).deriv
  have hu'_meas : AEStronglyMeasurable u' (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (aestronglyMeasurable_deriv u _).congr hderiv_eq
  have hu_memLp : MemLp u 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hc.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hu'_memLp : MemLp u' 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine MemLp.of_bound hu'_meas M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa only [Real.norm_eq_abs] using hbd x hx
  have hweak_line : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ u u' 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((hc.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      (IntegrableOn.locallyIntegrableOn (hu'_memLp.integrable one_le_two)) fun x hx ↦ ?_
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hd x hx).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hweak : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (hu_memLp.toLp u) (fun x ↦ innerSL ℝ (hu'_memLp.toLp u' x)) := by
    refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hsmul := hweak_line.smul_direction v
    simp only [smul_eq_mul, mul_one] at hsmul
    refine (hsmul.congr_ae hu_memLp.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hu'_memLp.coeFn_toLp] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, hx, innerSL_apply_apply, RCLike.inner_apply,
      conj_trivial]
  let w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.mk (hu_memLp.toLp u) (hu'_memLp.toLp u') hweak
  refine ⟨w, fun x hx ↦ ?_, ?_⟩
  · refine w1pRep_eq_of_continuousOn w hc ?_ hx
    rw [TauCeti.W1p.value_mk]
    exact hu_memLp.coeFn_toLp
  · rw [TauCeti.W1p.gradient_mk]; exact hu'_memLp.coeFn_toLp

/-- Squared `L^2` `O(h^2)` error bound of Proposition 7.4 for `C([0, 1]) ∩ C^1(0, 1)` functions
with bounded derivative `|u'(x)| ≤ M` on `(0, 1)`. -/
theorem l2ErrorSq_fullP1Interp_le_of_hasDerivAt {n : ℕ} (hn : 1 ≤ n) {u u' : ℝ → ℝ}
    (hc : ContinuousOn u (Icc (0 : ℝ) 1)) (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (u' x) x)
    {M : ℝ} (hbd : ∀ x ∈ Ioo (0 : ℝ) 1, |u' x| ≤ M) :
    ∫ x in (0 : ℝ)..1, (u x - fullP1Interp n u x) ^ 2 ≤ (meshStep n ^ 2 / 2) * M ^ 2 := by
  obtain ⟨w, hw_rep, hw_grad⟩ := exists_w1p_of_hasDerivAt_Ioo hc hd hbd
  have hgrad_bd : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1),
      |(TauCeti.W1p.gradient w : ℝ → ℝ) s| ≤ M := by
    filter_upwards [hw_grad, ae_restrict_mem measurableSet_Ioo] with s hs hsI
    rw [hs]; exact hbd s hsI
  have hI_eq : fullP1Interp n (w1pRep w) = fullP1Interp n u :=
    fullP1Interp_eqOn_of_eqOn hn hw_rep
  have hint_eq : ∫ x in (0 : ℝ)..1, (u x - fullP1Interp n u x) ^ 2 =
      ∫ x in (0 : ℝ)..1, (w1pRep w x - fullP1Interp n (w1pRep w) x) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [hI_eq, hw_rep x hx]
  rw [hint_eq]
  exact l2ErrorSq_fullP1Interp_le hn w hgrad_bd

/-- `L^2` `O(h)` error bound of Proposition 7.4 for `C([0, 1]) ∩ C^1(0, 1)` functions with
bounded derivative `|u'(x)| ≤ M` on `(0, 1)`. -/
theorem l2Err_fullP1Interp_le_of_hasDerivAt {n : ℕ} (hn : 1 ≤ n) {u u' : ℝ → ℝ}
    (hc : ContinuousOn u (Icc (0 : ℝ) 1)) (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (u' x) x)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x ∈ Ioo (0 : ℝ) 1, |u' x| ≤ M) :
    Real.sqrt (∫ x in (0 : ℝ)..1, (u x - fullP1Interp n u x) ^ 2) ≤
      (meshStep n / Real.sqrt 2) * M := by
  have hsq := l2ErrorSq_fullP1Interp_le_of_hasDerivAt hn hc hd hbd
  have hrhs_eq : (meshStep n ^ 2 / 2) * M ^ 2 = ((meshStep n / Real.sqrt 2) * M) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
  rw [hrhs_eq] at hsq
  have hnn : 0 ≤ (meshStep n / Real.sqrt 2) * M :=
    mul_nonneg (div_nonneg (meshStep_pos hn).le (Real.sqrt_nonneg 2)) hM
  simpa only [Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hsq

/-- **`\eqref{eq:L2err-Int2}` (`ε`-uniform `O(h)` interpolation bound, classical solutions)**:
if `0 < ε`, `f ∈ C([0, 1])` with `∫_0^1 f = 0`, and `u` is a classical solution
`IsClassicalSolution1D ε f u`, then `‖u - u_I‖_{L^2(0, 1)} ≤ (h / √2) ‖f‖_∞`. -/
theorem l2Err_fullP1Interp_classical_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {f u : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hf0 : ∫ s in (0 : ℝ)..1, f s = 0)
    (hu : IsClassicalSolution1D ε f u) :
    Real.sqrt (∫ x in (0 : ℝ)..1, (u x - fullP1Interp n u x) ^ 2) ≤
      (meshStep n / Real.sqrt 2) * fSupNorm f := by
  have hup := upBound_classical hε hf hf0 hu
  rw [isClassicalSolution1D_def] at hu
  refine l2Err_fullP1Interp_le_of_hasDerivAt hn hu.1 (fun x hx ↦ ?_) (fSupNorm_nonneg f) hup.2
  exact (hu.2.2.2.1.differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt

/-- **`\eqref{eq:L2err-Int2}` (`ε`-uniform `O(h)` interpolation bound, variational solutions)**:
for `u ∈ H_0^1(0, 1)` solving `IsVariational1D ε f u` with `f ∈ C([0, 1])` and `∫_0^1 f = 0`,
`‖u - u_I‖_{L^2(0, 1)} ≤ (h / √2) ‖f‖_∞`. -/
theorem l2Err_fullP1Interp_variational_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hf0 : ∫ s in (0 : ℝ)..1, f s = 0)
    {u : H01} (hu : IsVariational1D ε ((memLp_unitInterval_of_continuousOn hf).toLp f) u) :
    Real.sqrt (∫ x in (0 : ℝ)..1, (h01Rep u x - fullP1Interp n (h01Rep u) x) ^ 2) ≤
      (meshStep n / Real.sqrt 2) * fSupNorm f :=
  l2Err_fullP1Interp_classical_le hn hε hf hf0
    (isClassicalSolution1D_h01Rep_of_isVariational1D hε hf hu)

/-! ### 3. Zero-Mean Poincaré–Wirtinger `\eqref{eq:P}` and `O(h^2)` `\eqref{eq:L2err-Int4}` -/

/-- **Zero-mean Poincaré–Wirtinger inequality `\eqref{eq:P}` (`W^{1,2}` form)**: for
`w ∈ H^1(a, b)` (`a < b`) with `∫_a^b w = 0`,
`‖w‖_{L^2(a, b)}^2 ≤ ((b - a) / π)^2 ‖w'‖_{L^2(a, b)}^2`. -/
theorem interval_wirtinger_zero_mean {a b : ℝ} (hab : a < b)
    (w : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hw0 : ∫ x in a..b, (TauCeti.W1p.value w : ℝ → ℝ) x = 0) :
    ∫ x in a..b, TauCeti.W1p.value w x ^ 2 ≤
      ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, TauCeti.W1p.gradient w x ^ 2 := by
  simpa only [sub_zero] using
    TauCeti.W1p.integral_sub_const_sq_le_wirtinger_of_integral_eq hab w
      (c := 0) (by simpa only [mul_zero] using hw0)

/-- **Zero-mean Poincaré–Wirtinger inequality `\eqref{eq:P}` (continuous `H^1` form)**:
for `w ∈ C([a, b]) ∩ H^1(a, b)` (`a < b`) with `∫_a^b w = 0`,
`∫_a^b w^2 ≤ ((b - a) / π)^2 ∫_a^b (w')^2`. -/
theorem interval_wirtinger_zero_mean_of_continuousOn {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hc : ContinuousOn w (Icc a b))
    (hw : ∃ u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] w)
    (hw0 : ∫ x in a..b, w x = 0) :
    ∫ x in a..b, w x ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, deriv w x ^ 2 := by
  simpa only [sub_zero] using
    TauCeti.integral_sub_const_sq_le_wirtinger_of_integral_eq hab hc hw
      (c := 0) (by simpa only [mul_zero] using hw0)

private lemma restrictW1p_Ioo {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (v : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    ∃ w : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] (TauCeti.W1p.value v : ℝ → ℝ) ∧
      (TauCeti.W1p.gradient w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        (TauCeti.W1p.gradient v : ℝ → ℝ) := by
  have hsub : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ :=
    Ioo_subset_Ioo ha0 hb1
  have hμ : volume.restrict (Ioo a b) ≤ volume.restrict (Ioo (0 : ℝ) 1) :=
    Measure.restrict_mono (Ioo_subset_Ioo ha0 hb1) le_rfl
  have hm_val : MemLp (TauCeti.W1p.value v : ℝ → ℝ) 2 (volume.restrict (Ioo a b)) :=
    (Lp.memLp (TauCeti.W1p.value v)).mono_measure hμ
  have hm_grad : MemLp (TauCeti.W1p.gradient v : ℝ → ℝ) 2 (volume.restrict (Ioo a b)) :=
    (Lp.memLp (TauCeti.W1p.gradient v)).mono_measure hμ
  have hweak : TauCeti.HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (hm_val.toLp (TauCeti.W1p.value v))
      (fun x ↦ innerSL ℝ (hm_grad.toLp (TauCeti.W1p.gradient v) x)) := by
    refine (((TauCeti.W1p.hasWeakFDerivOn v).mono hsub).congr_ae
      hm_val.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hm_grad.coeFn_toLp] with x hx
    rw [hx]
  refine ⟨TauCeti.W1p.mk (hm_val.toLp (TauCeti.W1p.value v))
      (hm_grad.toLp (TauCeti.W1p.gradient v)) hweak, ?_, ?_⟩
  · rw [TauCeti.W1p.value_mk]; exact hm_val.coeFn_toLp
  · rw [TauCeti.W1p.gradient_mk]; exact hm_grad.coeFn_toLp

/-- Cellwise `H^1` derivative error bound for `u ∈ W^{2,2}(0, 1)` via `\eqref{eq:P}`:
`∫_{x_i}^{x_{i+1}} (u'(s) - slope_i)^2 ds ≤ (h / π)^2 ∫_{x_i}^{x_{i+1}} (u''(s))^2 ds`. -/
theorem cell_deriv_l2ErrorSq_le_h2 {n : ℕ} (hn : 1 ≤ n)
    (u : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) (i : Fin n) :
    ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
      ((TauCeti.W1p.value (TauCeti.Wkp.derivW1pL 0 1 2 u) : ℝ → ℝ) x -
        (w1pRep (TauCeti.Wkp.lowerOrder 1 u) (meshNode n (i.1 + 1)) -
          w1pRep (TauCeti.Wkp.lowerOrder 1 u) (meshNode n i.1)) / meshStep n) ^ 2 ≤
      (meshStep n / Real.pi) ^ 2 *
        ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
          TauCeti.Wkp.iteratedGradient 1 u x 1 ^ 2 := by
  obtain ⟨hab, hba, ha, hb⟩ := meshCell_geom hn i
  set a := meshNode n i.1
  set b := meshNode n (i.1 + 1)
  set u₁ := TauCeti.Wkp.lowerOrder 1 u
  set u' := TauCeti.Wkp.derivW1pL 0 1 2 u
  set slope := (w1pRep u₁ b - w1pRep u₁ a) / meshStep n
  obtain ⟨w, hw_val, hw_grad⟩ := restrictW1p_Ioo ha.1 hb.2 u'
  have hint_w : ∫ x in a..b, (TauCeti.W1p.value w : ℝ → ℝ) x = (b - a) * slope := by
    have h1 : ∫ x in a..b, (TauCeti.W1p.value w : ℝ → ℝ) x =
        ∫ x in a..b, (TauCeti.W1p.value u' : ℝ → ℝ) x :=
      intervalIntegral_eq_of_ae_Ioo_cell hab.le hw_val
    rw [h1, TauCeti.Wkp.value_derivW1pL u, ← w1pRep_sub_eq_integral u₁ ha hb, hba]
    dsimp only [slope]
    rw [mul_div_cancel₀ _ (meshStep_pos hn).ne']
  have hwirt := TauCeti.W1p.integral_sub_const_sq_le_wirtinger_of_integral_eq hab w hint_w
  have hL : ∫ x in a..b, (TauCeti.W1p.value w x - slope) ^ 2 =
      ∫ x in a..b, ((TauCeti.W1p.value u' : ℝ → ℝ) x - slope) ^ 2 :=
    intervalIntegral_eq_of_ae_Ioo_cell hab.le (hw_val.mono fun x hx ↦ by dsimp only; rw [hx])
  have hR : ∫ x in a..b, TauCeti.W1p.gradient w x ^ 2 =
      ∫ x in a..b, TauCeti.Wkp.iteratedGradient 1 u x 1 ^ 2 := by
    refine intervalIntegral_eq_of_ae_Ioo_cell hab.le ?_
    filter_upwards [hw_grad,
      ae_restrict_of_ae_restrict_of_subset (meshCell_subset_Ioo hn i)
        (TauCeti.Wkp.gradient_derivW1pL_ae u)] with x hx1 hx2
    rw [hx1, hx2]
  rwa [hL, hR, hba] at hwirt

/-- Sharp cellwise `H^2` `L^2` interpolation bound (`h^4 / (2 π^2)` factor): for
`u ∈ W^{2,2}(0, 1)`, on every cell `[x_i, x_{i+1}]`,
`∫_{x_i}^{x_{i+1}} (u - u_I)^2 dx ≤ (h^4 / (2 π^2)) ∫_{x_i}^{x_{i+1}} (u'')^2 dx`. -/
theorem cell_l2ErrorSq_fullP1Interp_h2_le_sharp {n : ℕ} (hn : 1 ≤ n)
    (u : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) (i : Fin n) :
    ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
      (w1pRep (TauCeti.Wkp.lowerOrder 1 u) x -
        fullP1Interp n (w1pRep (TauCeti.Wkp.lowerOrder 1 u)) x) ^ 2 ≤
      (meshStep n ^ 4 / (2 * Real.pi ^ 2)) *
        ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
          TauCeti.Wkp.iteratedGradient 1 u x 1 ^ 2 := by
  have hmaster := cell_l2ErrorSq_fullP1Interp_le_deriv_sq hn (TauCeti.Wkp.lowerOrder 1 u) i
  have hderiv := cell_deriv_l2ErrorSq_le_h2 hn u i
  simp_rw [TauCeti.Wkp.value_derivW1pL u] at hderiv
  have hcomb := hmaster.trans
    (mul_le_mul_of_nonneg_left hderiv (div_nonneg (sq_nonneg _) zero_le_two))
  refine hcomb.trans_eq ?_
  field_simp [Real.pi_ne_zero]

/-- Cellwise `H^2` `L^2` interpolation estimate `\eqref{eq:L2-estim2}`: for `u ∈ W^{2,2}(0, 1)`,
on every cell `[x_i, x_{i+1}]`,
`∫_{x_i}^{x_{i+1}} (u - u_I)^2 dx ≤ (h^4 / π^2) ∫_{x_i}^{x_{i+1}} (u'')^2 dx`. -/
theorem cell_l2ErrorSq_fullP1Interp_h2_le {n : ℕ} (hn : 1 ≤ n)
    (u : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) (i : Fin n) :
    ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
      (w1pRep (TauCeti.Wkp.lowerOrder 1 u) x -
        fullP1Interp n (w1pRep (TauCeti.Wkp.lowerOrder 1 u)) x) ^ 2 ≤
      (meshStep n ^ 4 / Real.pi ^ 2) *
        ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
          TauCeti.Wkp.iteratedGradient 1 u x 1 ^ 2 := by
  have hsharp := cell_l2ErrorSq_fullP1Interp_h2_le_sharp hn u i
  have hint_nn : 0 ≤ ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
      TauCeti.Wkp.iteratedGradient 1 u x 1 ^ 2 :=
    intervalIntegral.integral_nonneg (meshNode_lt_succ hn i.1).le fun _ _ ↦ sq_nonneg _
  have hconst : meshStep n ^ 4 / (2 * Real.pi ^ 2) ≤ meshStep n ^ 4 / Real.pi ^ 2 := by
    have hp : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    rw [div_le_div_iff₀ (by positivity) hp]
    nlinarith [pow_nonneg (meshStep_pos hn).le 4, hp]
  exact hsharp.trans (mul_le_mul_of_nonneg_right hconst hint_nn)

private lemma intervalIntegrable_iteratedGradient_sq
    (u : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    IntervalIntegrable (fun x ↦ TauCeti.Wkp.iteratedGradient 1 u x 1 ^ 2) volume 0 1 := by
  have hgrad : Integrable (fun x ↦ (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 1 2 u) x) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 1 2 u))).integrable_sq
  have hcongr : Integrable (fun x ↦ TauCeti.Wkp.iteratedGradient 1 u x 1 ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine hgrad.congr ?_
    filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae u] with x hx
    exact congrArg (· ^ 2) hx
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hcongr

/-- Global `H^2` squared `L^2` interpolation bound: for `u ∈ W^{2,2}(0, 1)` and `1 ≤ n`,
`∫_0^1 (u - u_I)^2 dx ≤ (h^4 / π^2) ∫_0^1 (u'')^2 dx`. -/
theorem l2ErrorSq_fullP1Interp_h2_le {n : ℕ} (hn : 1 ≤ n)
    (u : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    ∫ x in (0 : ℝ)..1,
      (w1pRep (TauCeti.Wkp.lowerOrder 1 u) x -
        fullP1Interp n (w1pRep (TauCeti.Wkp.lowerOrder 1 u)) x) ^ 2 ≤
      (meshStep n ^ 4 / Real.pi ^ 2) *
        ∫ x in (0 : ℝ)..1, TauCeti.Wkp.iteratedGradient 1 u x 1 ^ 2 := by
  refine (l2ErrorSq_eq_sum_mesh hn
      (continuous_w1pRep (TauCeti.Wkp.lowerOrder 1 u)).continuousOn).trans_le ?_
  rw [← sum_intervalIntegral_mesh hn (intervalIntegrable_iteratedGradient_sq u), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ cell_l2ErrorSq_fullP1Interp_h2_le hn u i

/-- **`\eqref{eq:L2err-Int4}` (general `H^2` `O(h^2)` bound)**: for `u ∈ W^{2,2}(0, 1)` and
`1 ≤ n`, `‖u - u_I‖_{L^2(0, 1)} ≤ (h^2 / π) ‖u''‖_{L^2(0, 1)}`. -/
theorem l2Err_fullP1Interp_h2_le {n : ℕ} (hn : 1 ≤ n)
    (u : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    Real.sqrt (∫ x in (0 : ℝ)..1,
      (w1pRep (TauCeti.Wkp.lowerOrder 1 u) x -
        fullP1Interp n (w1pRep (TauCeti.Wkp.lowerOrder 1 u)) x) ^ 2) ≤
      (meshStep n ^ 2 / Real.pi) *
        Real.sqrt (∫ x in (0 : ℝ)..1, TauCeti.Wkp.iteratedGradient 1 u x 1 ^ 2) := by
  have hsq := l2ErrorSq_fullP1Interp_h2_le hn u
  have hconst_nn : 0 ≤ meshStep n ^ 2 / Real.pi :=
    div_nonneg (sq_nonneg _) Real.pi_pos.le
  have hrhs_eq : (meshStep n ^ 4 / Real.pi ^ 2) = (meshStep n ^ 2 / Real.pi) ^ 2 := by ring
  rw [hrhs_eq] at hsq
  have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..1, TauCeti.Wkp.iteratedGradient 1 u x 1 ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  calc
    Real.sqrt (∫ x in (0 : ℝ)..1,
        (w1pRep (TauCeti.Wkp.lowerOrder 1 u) x -
          fullP1Interp n (w1pRep (TauCeti.Wkp.lowerOrder 1 u)) x) ^ 2)
        ≤ Real.sqrt ((meshStep n ^ 2 / Real.pi) ^ 2 *
            ∫ x in (0 : ℝ)..1, TauCeti.Wkp.iteratedGradient 1 u x 1 ^ 2) :=
          Real.sqrt_le_sqrt hsq
    _ = (meshStep n ^ 2 / Real.pi) *
          Real.sqrt (∫ x in (0 : ℝ)..1, TauCeti.Wkp.iteratedGradient 1 u x 1 ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hconst_nn]

/-- **`\eqref{eq:L2err-Int4}` (`L^2`-norm expression)**:
`‖u - u_I‖_{L^2(0, 1)} ≤ (h^2 / π) ‖∇(derivW1pL 0 1 2 u)‖_{L^2(0, 1)}`. -/
theorem l2Err_fullP1Interp_h2_le_norm {n : ℕ} (hn : 1 ≤ n)
    (u : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    Real.sqrt (∫ x in (0 : ℝ)..1,
      (w1pRep (TauCeti.Wkp.lowerOrder 1 u) x -
        fullP1Interp n (w1pRep (TauCeti.Wkp.lowerOrder 1 u)) x) ^ 2) ≤
      (meshStep n ^ 2 / Real.pi) * ‖TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 1 2 u)‖ := by
  have heq : ∫ x in (0 : ℝ)..1, TauCeti.Wkp.iteratedGradient 1 u x 1 ^ 2 =
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 1 2 u)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ x in Ioo (0 : ℝ) 1, TauCeti.Wkp.iteratedGradient 1 u x 1 ^ 2 =
        ∫ x in Ioo (0 : ℝ) 1,
          ‖(TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 1 2 u) : ℝ → ℝ) x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae u] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    rw [hcongr, ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq
      (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 1 2 u))]
    simp only [Opens.coe_mk]
  have h := l2Err_fullP1Interp_h2_le hn u
  rwa [heq, Real.sqrt_sq (norm_nonneg _)] at h

private lemma exists_wkp_of_isClassicalSolution1D {ε : ℝ} (hε : 0 < ε) {f u : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hf0 : ∫ s in (0 : ℝ)..1, f s = 0)
    (hu : IsClassicalSolution1D ε f u) :
    ∃ w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2,
      (∀ x ∈ Icc (0 : ℝ) 1, w1pRep (TauCeti.Wkp.lowerOrder 1 w) x = u x) ∧
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ (deriv u x - f x) / ε := by
  have hup := upBound_classical hε hf hf0 hu
  have hsec : ∀ x ∈ Ioo (0 : ℝ) 1, |(deriv u x - f x) / ε| ≤ (2 / ε) * fSupNorm f := by
    intro x hx
    have h2 := secondDerivBound_classical hε hf hf0 hu hx
    rw [isClassicalSolution1D_def] at hu
    rwa [(hu.2.2.2.2 x hx).deriv] at h2
  rw [isClassicalSolution1D_def] at hu
  let u' : ℝ → ℝ := deriv u
  let u'' : ℝ → ℝ := fun x ↦ (deriv u x - f x) / ε
  have hu'_cont : ContinuousOn u' (Ioo (0 : ℝ) 1) := fun x hx ↦
    (hu.2.2.2.2 x hx).continuousAt.continuousWithinAt
  have hu''_cont : ContinuousOn u'' (Ioo (0 : ℝ) 1) :=
    ((hu'_cont.sub (hf.mono Ioo_subset_Icc_self)).div_const ε)
  have hu_memLp : MemLp u 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hu.1.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hu'_memLp : MemLp u' 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine MemLp.of_bound (hu'_cont.aestronglyMeasurable measurableSet_Ioo) (fSupNorm f) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa only [Real.norm_eq_abs] using hup.2 x hx
  have hu''_memLp : MemLp u'' 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine MemLp.of_bound (hu''_cont.aestronglyMeasurable measurableSet_Ioo)
      ((2 / ε) * fSupNorm f) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa only [Real.norm_eq_abs] using hsec x hx
  have hd₁ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ u u' 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((hu.1.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      (IntegrableOn.locallyIntegrableOn (hu'_memLp.integrable one_le_two)) fun x hx ↦ ?_
    have hdx := (hu.2.2.2.1.differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hdx.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hd₂ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ u' u'' 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (IntegrableOn.locallyIntegrableOn (hu'_memLp.integrable one_le_two))
      (IntegrableOn.locallyIntegrableOn (hu''_memLp.integrable one_le_two)) fun x hx ↦ ?_
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hu.2.2.2.2 x hx).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  obtain ⟨w, hw0, -, hw2⟩ :=
    TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn hu_memLp hu'_memLp hu''_memLp hd₁ hd₂
  have hw_val : (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] u := by
    rwa [TauCeti.Wkp.value_lowerOrder_one]
  exact ⟨w, fun x hx ↦ w1pRep_eq_of_continuousOn (TauCeti.Wkp.lowerOrder 1 w) hu.1 hw_val hx, hw2⟩

/-- **`\eqref{eq:L2err-Int4}` (`O(h^2)` interpolation bound, classical solutions)**:
for `0 < ε`, `f ∈ C([0, 1])` with `∫_0^1 f = 0`, and `IsClassicalSolution1D ε f u`,
`‖u - u_I‖_{L^2(0, 1)} ≤ (2 / (ε π)) h^2 ‖f‖_∞`. -/
theorem l2Err_fullP1Interp_classical_h2_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {f u : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hf0 : ∫ s in (0 : ℝ)..1, f s = 0)
    (hu : IsClassicalSolution1D ε f u) :
    Real.sqrt (∫ x in (0 : ℝ)..1, (u x - fullP1Interp n u x) ^ 2) ≤
      (2 / (ε * Real.pi)) * meshStep n ^ 2 * fSupNorm f := by
  obtain ⟨w, hw_rep, hw2⟩ := exists_wkp_of_isClassicalSolution1D hε hf hf0 hu
  have hI_eq : fullP1Interp n (w1pRep (TauCeti.Wkp.lowerOrder 1 w)) = fullP1Interp n u :=
    fullP1Interp_eqOn_of_eqOn hn hw_rep
  have hint_eq : ∫ x in (0 : ℝ)..1, (u x - fullP1Interp n u x) ^ 2 =
      ∫ x in (0 : ℝ)..1, (w1pRep (TauCeti.Wkp.lowerOrder 1 w) x -
        fullP1Interp n (w1pRep (TauCeti.Wkp.lowerOrder 1 w)) x) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [hI_eq, hw_rep x hx]
  have hw_est := l2Err_fullP1Interp_h2_le hn w
  rw [← hint_eq] at hw_est
  have hupp_bd : ∫ x in (0 : ℝ)..1, TauCeti.Wkp.iteratedGradient 1 w x 1 ^ 2 ≤
      ((2 / ε) * fSupNorm f) ^ 2 := by
    have hae : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        TauCeti.Wkp.iteratedGradient 1 w x 1 ^ 2 ≤ ((2 / ε) * fSupNorm f) ^ 2 := by
      filter_upwards [hw2, ae_restrict_mem measurableSet_Ioo] with x hx hxI
      have h2 := secondDerivBound_classical hε hf hf0 hu hxI
      have hdx : (deriv u x - f x) / ε = deriv (deriv u) x := by
        rw [isClassicalSolution1D_def] at hu
        exact (hu.2.2.2.2 x hxI).deriv.symm
      rw [hx, hdx, ← sq_abs (deriv (deriv u) x)]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hmono := intervalIntegral_mono_ae_Ioo_cell zero_le_one
      (intervalIntegrable_iteratedGradient_sq w) intervalIntegrable_const hae
    simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] using hmono
  have hsqrt_bd : Real.sqrt (∫ x in (0 : ℝ)..1, TauCeti.Wkp.iteratedGradient 1 w x 1 ^ 2) ≤
      (2 / ε) * fSupNorm f := by
    have hnn : 0 ≤ (2 / ε) * fSupNorm f :=
      mul_nonneg (div_nonneg zero_le_two hε.le) (fSupNorm_nonneg f)
    simpa only [Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hupp_bd
  have hcomb := hw_est.trans
    (mul_le_mul_of_nonneg_left hsqrt_bd (div_nonneg (sq_nonneg _) Real.pi_pos.le))
  refine hcomb.trans_eq ?_
  ring

/-- **`\eqref{eq:L2err-Int4}` (`O(h^2)` interpolation bound, variational solutions)**:
for `0 < ε`, `f ∈ C([0, 1])` with `∫_0^1 f = 0`, and `IsVariational1D ε f u`,
`‖u - u_I‖_{L^2(0, 1)} ≤ (2 / (ε π)) h^2 ‖f‖_∞`. -/
theorem l2Err_fullP1Interp_variational_h2_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hf0 : ∫ s in (0 : ℝ)..1, f s = 0)
    {u : H01} (hu : IsVariational1D ε ((memLp_unitInterval_of_continuousOn hf).toLp f) u) :
    Real.sqrt (∫ x in (0 : ℝ)..1, (h01Rep u x - fullP1Interp n (h01Rep u) x) ^ 2) ≤
      (2 / (ε * Real.pi)) * meshStep n ^ 2 * fSupNorm f :=
  l2Err_fullP1Interp_classical_h2_le hn hε hf hf0
    (isClassicalSolution1D_h01Rep_of_isVariational1D hε hf hu)

end Papers.arxiv_2302_07809

end
