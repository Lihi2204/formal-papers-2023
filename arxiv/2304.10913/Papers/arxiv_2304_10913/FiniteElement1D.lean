module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth L. Mansfield, "On discrete
   analogues of potential vorticity for variational shallow water systems", arXiv:2304.10913,
   https://arxiv.org/abs/2304.10913v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2304_10913.VariationalCalculus

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# 1D Finite Element Euler–Lagrange Equations and Noether Identities

Formalization of the one-dimensional finite element variational calculus and Noether identities
from Section 3 of Elizabeth L. Mansfield, *On discrete analogues of potential vorticity for
variational shallow water systems* (`arXiv:2304.10913`, lines 449–502):

1. **1D Partitioned Interval Mesh and Facet Jumps**:
   Additive decomposition of interval integrals over arbitrary partitions `pts : Fin (N + 1) → ℝ`,
   interior facet jumps `interiorJump1D`, full facet-and-boundary jump functionals `facetJump1D`,
   and telescoping summation identities.
2. **First Variation and Finite Element Euler–Lagrange Equation**:
   Differentiation of the elementwise action functional `action1D` along variations `U + ε V`,
   piecewise integration by parts into elementwise Euler–Lagrange residuals plus facet jumps of
   `∂L/∂U_x`, and equivalence of vanishing first variation with `FEMEL` for `H¹₀`-conforming
   piecewise `C²` test functions.
3. **1D Finite Element Noether Identity and Linear Momentum**:
   Elementwise integration of `noether_identity_1D1` yielding the off-shell Finite Element Noether
   identity without assuming `U` solves the Euler–Lagrange equations, together with its
   specialization to spatial translation `(ξ, φ) = (1, 0)`.
4. **Concrete Continuous Piecewise-Linear (`P₁`) Witness**:
   Two-element continuous piecewise-linear function with a kink at `x = 1` for the Dirichlet
   Lagrangian `L(x, u, u_x) = u_x^2 / 2`, demonstrating non-vacuity and showing that the
   elementwise Euler–Lagrange residual vanishes while the interior facet jump is nonzero.

## Main declarations

* `Papers.arxiv_2304_10913.intervalIntegral_eq_sum_partition`,
  `Papers.arxiv_2304_10913.interiorJump1D`, `Papers.arxiv_2304_10913.facetJump1D`,
  `Papers.arxiv_2304_10913.sum_partition_sub_eq_sum_facetJump1D`,
  `Papers.arxiv_2304_10913.sum_facetJump1D_eq_outer_add_interior`.
* `Papers.arxiv_2304_10913.action1D`, `Papers.arxiv_2304_10913.hasDerivAt_action1D`,
  `Papers.arxiv_2304_10913.fe_eulerLagrange_1D_firstVariation`,
  `Papers.arxiv_2304_10913.fe_eulerLagrange_1D_iff_firstVariation_zero`.
* `Papers.arxiv_2304_10913.fe_noether_identity_1D`,
  `Papers.arxiv_2304_10913.fe_noether_conservation_1D`,
  `Papers.arxiv_2304_10913.fe_noether_linearMomentum_1D`,
  `Papers.arxiv_2304_10913.p1_fe_translation_witness`.

## Source correspondence

* `PotVortPrePr-FEMv2.tex`:
  * Lines 454–464: `action1D`, `hasDerivAt_action1D`,
    `fe_eulerLagrange_1D_firstVariation`, `fe_eulerLagrange_1D_iff_firstVariation_zero`.
  * Lines 465–482: `fe_noether_identity_1D`,
    `fe_noether_conservation_1D`.
  * Lines 483–501: `fe_noether_linearMomentum_1D`,
    `p1_fe_translation_witness`.

## Formalization Notes

None (lines 449–502 contain no printed sign errors; note that when symmetry generators `(ξ, φ)` do
not vanish on `∂Ω`, as in `(ξ, φ) = (1, 0)` for linear momentum, the facet sum `\int_{\mathcal{F}}`
includes the oriented outer boundary contributions at `pts 0` and `pts (Fin.last N)` alongside the
interior node jumps).
-/

public section

namespace Papers.arxiv_2304_10913

open Filter MeasureTheory Real Set Topology

/-! ### 1. 1D Partitioned Interval Mesh and Facet Jumps -/

section Partition1D

/-- Additive decomposition of an interval integral over a 1D partition `pts : Fin (N + 1) → ℝ`:
`∫_{x_0}^{x_N} f = ∑_{k=0}^{N-1} ∫_{x_k}^{x_{k+1}} f`. -/
theorem intervalIntegral_eq_sum_partition {N : ℕ} (pts : Fin (N + 1) → ℝ) {f : ℝ → ℝ}
    (hint : ∀ k : Fin N, IntervalIntegrable f volume (pts k.castSucc) (pts k.succ)) :
    ∫ x in pts 0..pts (Fin.last N), f x =
      ∑ k : Fin N, ∫ x in pts k.castSucc..pts k.succ, f x := by
  let a : ℕ → ℝ := fun i ↦ if h : i ≤ N then pts ⟨i, Nat.lt_succ_of_le h⟩ else pts (Fin.last N)
  have ha0 : a 0 = pts 0 := by simp [a]
  have haN : a N = pts (Fin.last N) := by simp [a, Fin.last]
  have hint' : ∀ k < N, IntervalIntegrable f volume (a k) (a (k + 1)) := fun k hk ↦ by
    have hk1 : a k = pts ⟨k, Nat.lt_succ_of_lt hk⟩ := by simp [a, hk.le]
    have hk2 : a (k + 1) = pts ⟨k + 1, Nat.succ_lt_succ hk⟩ := by simp [a, hk]
    rw [hk1, hk2]; exact hint ⟨k, hk⟩
  rw [← ha0, ← haN, ← intervalIntegral.sum_integral_adjacent_intervals hint']
  refine (Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x in a k..a (k + 1), f x) N)).symm
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk1 : a k.1 = pts k.castSucc := by simp [a, k.isLt.le]; rfl
  have hk2 : a (k.1 + 1) = pts k.succ := by simp [a, k.isLt]; rfl
  rw [hk1, hk2]

/-- Interior facet jump `⟦F⟧_{x_{j+1}} = F_j(x_{j+1}) - F_{j+1}(x_{j+1})` at the `(j + 1)`-st mesh
node `pts ⟨j.1 + 1, ...⟩` (`j : Fin (N - 1)`), oriented with outward unit normal `+1` from the
left element `[x_j, x_{j+1}]` and `-1` from the right element `[x_{j+1}, x_{j+2}]`. -/
def interiorJump1D {N : ℕ} (pts : Fin (N + 1) → ℝ) (F : Fin N → ℝ → ℝ) (j : Fin (N - 1)) : ℝ :=
  F ⟨j.1, by omega⟩ (pts ⟨j.1 + 1, by omega⟩) - F ⟨j.1 + 1, by omega⟩ (pts ⟨j.1 + 1, by omega⟩)

lemma interiorJump1D_def {N : ℕ} (pts : Fin (N + 1) → ℝ) (F : Fin N → ℝ → ℝ) (j : Fin (N - 1)) :
    interiorJump1D pts F j = F ⟨j.1, by omega⟩ (pts ⟨j.1 + 1, by omega⟩) -
      F ⟨j.1 + 1, by omega⟩ (pts ⟨j.1 + 1, by omega⟩) := by rfl

/-- Oriented facet-and-boundary jump functional `⟦F⟧_{x_j}` at every mesh node `j : Fin (N + 1)`:
`-F_0(x_0)` at the left boundary (`j = 0`, outward normal `-1`), `F_{N-1}(x_N)` at the right
boundary (`j = N`, outward normal `+1`), and `F_{j-1}(x_j) - F_j(x_j)` at interior nodes
`1 ≤ j ≤ N - 1` (and `0` when `N = 0`). -/
def facetJump1D {N : ℕ} (pts : Fin (N + 1) → ℝ) (F : Fin N → ℝ → ℝ) (j : Fin (N + 1)) : ℝ :=
  (if hL : 0 < j.1 then F ⟨j.1 - 1, by omega⟩ (pts j) else 0) -
    (if hR : j.1 < N then F ⟨j.1, hR⟩ (pts j) else 0)

lemma facetJump1D_def {N : ℕ} (pts : Fin (N + 1) → ℝ) (F : Fin N → ℝ → ℝ) (j : Fin (N + 1)) :
    facetJump1D pts F j = (if hL : 0 < j.1 then F ⟨j.1 - 1, by omega⟩ (pts j) else 0) -
      (if hR : j.1 < N then F ⟨j.1, hR⟩ (pts j) else 0) := by rfl

@[simp]
lemma facetJump1D_zero {N : ℕ} (hN : 0 < N) (pts : Fin (N + 1) → ℝ) (F : Fin N → ℝ → ℝ) :
    facetJump1D pts F 0 = -F ⟨0, hN⟩ (pts 0) := by simp [facetJump1D_def, hN]

@[simp]
lemma facetJump1D_last {N : ℕ} (hN : 0 < N) (pts : Fin (N + 1) → ℝ) (F : Fin N → ℝ → ℝ) :
    facetJump1D pts F (Fin.last N) =
      F ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ (pts (Fin.last N)) := by simp [facetJump1D_def, hN]

lemma facetJump1D_interior {N : ℕ} (pts : Fin (N + 1) → ℝ) (F : Fin N → ℝ → ℝ) (j : Fin (N - 1)) :
    facetJump1D pts F ⟨j.1 + 1, by omega⟩ = interiorJump1D pts F j := by
  simp only [facetJump1D_def, interiorJump1D_def, Nat.succ_pos', ↓reduceDIte, Nat.add_sub_cancel]
  have hlt : j.1 + 1 < N := by omega
  simp [hlt]

/-- Telescoping identity: summing element endpoint differences `F_k(x_{k+1}) - F_k(x_k)` over all
elements `k : Fin N` equals summing the oriented facet jumps `facetJump1D pts F j` over all mesh
nodes `j : Fin (N + 1)`. -/
theorem sum_partition_sub_eq_sum_facetJump1D {N : ℕ} (pts : Fin (N + 1) → ℝ) (F : Fin N → ℝ → ℝ) :
    ∑ k : Fin N, (F k (pts k.succ) - F k (pts k.castSucc)) =
      ∑ j : Fin (N + 1), facetJump1D pts F j := by
  simp only [facetJump1D_def, Finset.sum_sub_distrib]
  have hL : ∑ j : Fin (N + 1), (if h : 0 < j.1 then F ⟨j.1 - 1, by omega⟩ (pts j) else 0) =
      ∑ k : Fin N, F k (pts k.succ) := by
    rw [Fin.sum_univ_succ (fun j : Fin (N + 1) ↦
      if h : 0 < j.1 then F ⟨j.1 - 1, by omega⟩ (pts j) else 0)]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Fin.val_succ, Nat.succ_pos',
      Nat.add_sub_cancel, Fin.eta, zero_add]
  have hR : ∑ j : Fin (N + 1), (if h : j.1 < N then F ⟨j.1, h⟩ (pts j) else 0) =
      ∑ k : Fin N, F k (pts k.castSucc) := by
    have hcs := Fin.sum_univ_castSucc (f := fun j : Fin (N + 1) ↦
      if h : j.1 < N then F ⟨j.1, h⟩ (pts j) else 0)
    rw [hcs]; simp
  rw [hL, hR]

/-- Decomposition of the full facet sum into outer boundary contributions at `x_0, x_N` plus the
sum of interior node jumps `interiorJump1D`. -/
theorem sum_facetJump1D_eq_outer_add_interior {N : ℕ} (hN : 0 < N) (pts : Fin (N + 1) → ℝ)
    (F : Fin N → ℝ → ℝ) :
    ∑ j : Fin (N + 1), facetJump1D pts F j =
      (F ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ (pts (Fin.last N)) - F ⟨0, hN⟩ (pts 0)) +
        ∑ j : Fin (N - 1), interiorJump1D pts F j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [Fin.sum_univ_succ (fun j : Fin (m + 1 + 1) ↦ facetJump1D pts F j),
    facetJump1D_zero (Nat.succ_pos m),
    Fin.sum_univ_castSucc (f := fun i : Fin (m + 1) ↦ facetJump1D pts F i.succ)]
  change -F ⟨0, Nat.succ_pos m⟩ (pts 0) + (∑ i : Fin m, facetJump1D pts F i.castSucc.succ +
      facetJump1D pts F (Fin.last (m + 1))) = _
  rw [facetJump1D_last (Nat.succ_pos m)]; simp only [Nat.succ_sub_one]
  have hint : ∑ i : Fin m, facetJump1D pts F i.castSucc.succ =
      ∑ j : Fin m, interiorJump1D pts F j := Finset.sum_congr rfl fun i _ ↦ by
    have hi : i.castSucc.succ = (⟨i.1 + 1, by omega⟩ : Fin (m + 1 + 1)) := by ext; simp
    rw [hi, facetJump1D_interior]
  rw [hint]; ring

/-- When a piecewise function `V` agrees on each element with a continuous global function `v`,
`v(x_j)` factors out of the facet jump of `P_k * V_k` at every mesh node `j`. -/
lemma facetJump1D_mul_of_eq_on {N : ℕ} (pts : Fin (N + 1) → ℝ) (P V : Fin N → ℝ → ℝ) (v : ℝ → ℝ)
    (hV : ∀ k : Fin N, ∀ x ∈ Icc (pts k.castSucc) (pts k.succ), V k x = v x)
    (hpts : Monotone pts) (j : Fin (N + 1)) :
    facetJump1D pts (fun k x ↦ P k x * V k x) j = facetJump1D pts P j * v (pts j) := by
  simp only [facetJump1D_def]
  by_cases hL : 0 < j.1 <;> by_cases hR : j.1 < N <;> simp only [hL, hR, ↓reduceDIte]
  · rw [hV ⟨j.1 - 1, by omega⟩ (pts j)
        ⟨hpts (Fin.mk_le_mk.mpr (Nat.sub_le _ _)), hpts (Fin.mk_le_mk.mpr (by omega))⟩,
      hV ⟨j.1, hR⟩ (pts j) ⟨le_rfl, hpts (Fin.mk_le_mk.mpr (Nat.le_succ _))⟩]; ring
  · rw [hV ⟨j.1 - 1, by omega⟩ (pts j)
        ⟨hpts (Fin.mk_le_mk.mpr (Nat.sub_le _ _)), hpts (Fin.mk_le_mk.mpr (by omega))⟩]; ring
  · rw [hV ⟨j.1, hR⟩ (pts j) ⟨le_rfl, hpts (Fin.mk_le_mk.mpr (Nat.le_succ _))⟩]; ring
  · ring

end Partition1D

/-! ### 2. First Variation and Finite Element Euler–Lagrange Equations -/

section FiniteElementEL1D

/-- Elementwise 1D action functional
`I_h[U] = ∑_{k=0}^{N-1} ∫_{x_k}^{x_{k+1}} L(x, U_k, U_{k,x}) dx` over a 1D partition
`pts : Fin (N + 1) → ℝ`. -/
noncomputable def action1D {N : ℕ} (pts : Fin (N + 1) → ℝ) (L : ℝ × ℝ × ℝ → ℝ)
    (U : Fin N → ℝ → ℝ) : ℝ :=
  ∑ k : Fin N, ∫ x in pts k.castSucc..pts k.succ, L (x, U k x, deriv (U k) x)

lemma action1D_def {N : ℕ} (pts : Fin (N + 1) → ℝ) (L : ℝ × ℝ × ℝ → ℝ) (U : Fin N → ℝ → ℝ) :
    action1D pts L U =
      ∑ k : Fin N, ∫ x in pts k.castSucc..pts k.succ, L (x, U k x, deriv (U k) x) := by rfl

private lemma exists_open_contDiffOn2 {a b : ℝ} {u : ℝ → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 u x) :
    ∃ W, IsOpen W ∧ Icc a b ⊆ W ∧ ContDiffOn ℝ 2 u W ∧
      ContinuousOn u (Icc a b) ∧ ContinuousOn (deriv u) (Icc a b) := by
  let W := interior {x | ContDiffAt ℝ 2 u x}
  have hW_sub : Icc a b ⊆ W := fun x hx ↦
    mem_interior_iff_mem_nhds.mpr ((hu x hx).eventually (by decide))
  have hu_on : ContDiffOn ℝ 2 u W := fun _ hy ↦ (interior_subset hy).contDiffWithinAt
  have hdu_on : ContDiffOn ℝ 1 (deriv u) W := hu_on.deriv_of_isOpen isOpen_interior (m := 1) le_rfl
  exact ⟨W, isOpen_interior, hW_sub, hu_on, hu_on.continuousOn.mono hW_sub,
    hdu_on.continuousOn.mono hW_sub⟩

private lemma continuousOn_partial1D_path {a b : ℝ} {L : ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 u x)
    (hL : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 L (x, u x, deriv u x)) :
    ContinuousOn (fun x ↦ partial1Du L (x, u x, deriv u x)) (Icc a b) ∧
      ContinuousOn (fun x ↦ partial1Dux L (x, u x, deriv u x)) (Icc a b) := by
  obtain ⟨_, _, _, _, hu_cont, hdu_cont⟩ := exists_open_contDiffOn2 hu
  let Oset := interior {q : ℝ × ℝ × ℝ | ContDiffAt ℝ 1 L q}
  have hO_on : ContDiffOn ℝ 1 L Oset := fun _ hq ↦ (interior_subset hq).contDiffWithinAt
  have hfd_L : ContinuousOn (fderiv ℝ L) Oset :=
    hO_on.continuousOn_fderiv_of_isOpen isOpen_interior le_rfl
  have hpath_cont : ContinuousOn (fun x ↦ (x, u x, deriv u x)) (Icc a b) :=
    continuousOn_id.prodMk (hu_cont.prodMk hdu_cont)
  have hpath_mem : MapsTo (fun x ↦ (x, u x, deriv u x)) (Icc a b) Oset := fun x hx ↦
    mem_interior_iff_mem_nhds.mpr ((hL x hx).eventually (by decide))
  have hc1 : ContinuousOn (fun _ : ℝ × ℝ × ℝ ↦ ((0 : ℝ), (1 : ℝ), (0 : ℝ))) Oset :=
    continuousOn_const
  have hc2 : ContinuousOn (fun _ : ℝ × ℝ × ℝ ↦ ((0 : ℝ), (0 : ℝ), (1 : ℝ))) Oset :=
    continuousOn_const
  refine ⟨?_, ?_⟩
  · rw [show (fun x ↦ partial1Du L (x, u x, deriv u x)) =
        ((fun q ↦ fderiv ℝ L q (0, 1, 0)) ∘ fun x ↦ (x, u x, deriv u x)) from
      funext fun _ ↦ partial1Du_def L _]; exact (hfd_L.clm_apply hc1).comp hpath_cont hpath_mem
  · rw [show (fun x ↦ partial1Dux L (x, u x, deriv u x)) =
        ((fun q ↦ fderiv ℝ L q (0, 0, 1)) ∘ fun x ↦ (x, u x, deriv u x)) from
      funext fun _ ↦ partial1Dux_def L _]; exact (hfd_L.clm_apply hc2).comp hpath_cont hpath_mem

private lemma hasDerivAt_single_element_action {a b : ℝ} (hab : a ≤ b) {L : ℝ × ℝ × ℝ → ℝ}
    {u v : ℝ → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 u x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 v x)
    (hL : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 L (x, u x, deriv u x)) :
    HasDerivAt (fun ε ↦ ∫ x in a..b, L (x, u x + ε * v x, deriv u x + ε * deriv v x))
      (∫ x in a..b, partial1Du L (x, u x, deriv u x) * v x +
        partial1Dux L (x, u x, deriv u x) * deriv v x) 0 := by
  obtain ⟨W1, hW1_open, hW1_sub, hu_on, _, _⟩ := exists_open_contDiffOn2 hu
  obtain ⟨W2, hW2_open, hW2_sub, hv_on, hv_cont, hdv_cont⟩ := exists_open_contDiffOn2 hv
  let W := W1 ∩ W2
  have hW_open : IsOpen W := hW1_open.inter hW2_open
  have hW_sub : Icc a b ⊆ W := subset_inter hW1_sub hW2_sub
  have hdu_on : ContDiffOn ℝ 1 (deriv u) W :=
    (hu_on.mono inter_subset_left).deriv_of_isOpen hW_open (m := 1) le_rfl
  have hdv_on : ContDiffOn ℝ 1 (deriv v) W :=
    (hv_on.mono inter_subset_right).deriv_of_isOpen hW_open (m := 1) le_rfl
  let f : ℝ → ℝ → ℝ := fun ε x ↦ L (x, u x + ε * v x, deriv u x + ε * deriv v x)
  have hf_at : ∀ x ∈ Icc a b,
      ∀ᶠ p : ℝ × ℝ in 𝓝 (0, x), ContDiffAt ℝ 1 (Function.uncurry f) p := fun x hx ↦ by
    have hL_ev : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (x, u x, deriv u x), ContDiffAt ℝ 1 L q :=
      (hL x hx).eventually (by decide)
    have hmap_cont : ContinuousAt
        (fun p : ℝ × ℝ ↦ (p.2, u p.2 + p.1 * v p.2, deriv u p.2 + p.1 * deriv v p.2)) (0, x) := by
      have hxW : x ∈ W := hW_sub hx
      have hcu : ContinuousAt u x := ((hu_on.mono inter_subset_left).contDiffAt
        (hW_open.mem_nhds hxW)).continuousAt
      have hcv : ContinuousAt v x := ((hv_on.mono inter_subset_right).contDiffAt
        (hW_open.mem_nhds hxW)).continuousAt
      have hcdu : ContinuousAt (deriv u) x :=
        hdu_on.continuousOn.continuousAt (hW_open.mem_nhds hxW)
      have hcdv : ContinuousAt (deriv v) x :=
        hdv_on.continuousOn.continuousAt (hW_open.mem_nhds hxW)
      fun_prop
    have hL_pull : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, x),
        ContDiffAt ℝ 1 L (p.2, u p.2 + p.1 * v p.2, deriv u p.2 + p.1 * deriv v p.2) := by
      simpa using hmap_cont.tendsto.eventually (by simpa using hL_ev)
    have hW_mem : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, x), p.2 ∈ W :=
      continuousAt_snd.tendsto.eventually (hW_open.mem_nhds (hW_sub hx))
    filter_upwards [hL_pull, hW_mem] with p hpL hpW
    have hp_u : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ u q.2) p :=
      (((hu_on.mono inter_subset_left).contDiffAt (hW_open.mem_nhds hpW)).of_le
        (by norm_num)).comp p contDiffAt_snd
    have hp_v : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ v q.2) p :=
      (((hv_on.mono inter_subset_right).contDiffAt (hW_open.mem_nhds hpW)).of_le
        (by norm_num)).comp p contDiffAt_snd
    have hp_du : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ deriv u q.2) p :=
      (hdu_on.contDiffAt (hW_open.mem_nhds hpW)).comp p contDiffAt_snd
    have hp_dv : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ deriv v q.2) p :=
      (hdv_on.contDiffAt (hW_open.mem_nhds hpW)).comp p contDiffAt_snd
    exact hpL.comp p (contDiffAt_snd.prodMk
      ((hp_u.add (contDiffAt_fst.mul hp_v)).prodMk (hp_du.add (contDiffAt_fst.mul hp_dv))))
  have hsubN : ({(0 : ℝ)} ×ˢ Icc a b) ⊆ interior {p | ContDiffAt ℝ 1 (Function.uncurry f) p} := by
    rintro ⟨ε, x⟩ ⟨hε, hx⟩; rw [mem_singleton_iff] at hε; subst hε
    exact mem_interior_iff_mem_nhds.mpr (hf_at x hx)
  obtain ⟨U, _, hU_open, _, h0U, hIV, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hsubN
  have hf_on : ContDiffOn ℝ 1 (Function.uncurry f) (U ×ˢ uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun p hp ↦ (interior_subset (hUV_sub ⟨hp.1, hIV hp.2⟩)).contDiffWithinAt
  refine (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (hU_open.mem_nhds (h0U rfl)) hf_on).hasDerivAt.congr_deriv ?_
  let g : ℝ → ℝ := fun x ↦
    partial1Du L (x, u x, deriv u x) * v x + partial1Dux L (x, u x, deriv u x) * deriv v x
  have hpt_d : ∀ x ∈ Icc a b, HasDerivAt (fun ε ↦ f ε x) (g x) 0 := fun x hx ↦ by
    have h2d : HasDerivAt (fun ε : ℝ ↦ u x + ε * v x) (v x) 0 :=
      ((hasDerivAt_const (0 : ℝ) (u x)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (v x))).congr_deriv (by simp)
    have h3d : HasDerivAt (fun ε : ℝ ↦ deriv u x + ε * deriv v x) (deriv v x) 0 :=
      ((hasDerivAt_const (0 : ℝ) (deriv u x)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (deriv v x))).congr_deriv (by simp)
    have harg : HasDerivAt (fun ε : ℝ ↦ (x, u x + ε * v x, deriv u x + ε * deriv v x))
        (0, v x, deriv v x) 0 := (hasDerivAt_const (0 : ℝ) x).prodMk (h2d.prodMk h3d)
    have hL' : HasFDerivAt L (fderiv ℝ L (x, u x, deriv u x))
        (x, u x + (0 : ℝ) * v x, deriv u x + (0 : ℝ) * deriv v x) := by
      simpa using ((hL x hx).differentiableAt (by decide)).hasFDerivAt
    refine (hL'.comp_hasDerivAt (0 : ℝ) harg).congr_deriv ?_
    have hsplit : ((0 : ℝ), v x, deriv v x) =
        v x • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + deriv v x • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [g, partial1Du_def, partial1Dux_def]; ring
  obtain ⟨hp1u, hp1ux⟩ := continuousOn_partial1D_path hu hL
  have hg_cont : ContinuousOn g (Icc a b) := (hp1u.mul hv_cont).add (hp1ux.mul hdv_cont)
  have hfd_eq : ∀ x ∈ uIcc a b, fderiv ℝ (fun y ↦ f y x) 0 = g x • (1 : ℝ →L[ℝ] ℝ) := fun x hx ↦
    ContinuousLinearMap.ext fun _ ↦ by
      rw [(hpt_d x (uIcc_of_le hab ▸ hx)).hasFDerivAt.fderiv]; simp [smul_eq_mul]; ring
  have hcont_fd : ContinuousOn (fun x ↦ fderiv ℝ (fun y ↦ f y x) 0) (uIcc a b) :=
    ContinuousOn.congr (by rw [uIcc_of_le hab]; exact hg_cont.smul continuousOn_const) hfd_eq
  simp only [intervalIntegral.integral_of_le hab, ← uIoc_of_le hab]
  rw [ContinuousLinearMap.integral_apply (intervalIntegrable_iff.mp hcont_fd.intervalIntegrable)]
  exact setIntegral_congr_fun measurableSet_uIoc fun x hx ↦ by
    rw [hfd_eq x (uIoc_subset_uIcc hx)]; simp [g]

/-- Derivative of the elementwise action functional `I_h[U + ε V]` at `ε = 0` equals
`∑_{k=0}^{N-1} ∫_{x_k}^{x_{k+1}} (∂L/∂u · V_k + ∂L/∂u_x · V_{k,x}) dx`. -/
theorem hasDerivAt_action1D {N : ℕ} (pts : Fin (N + 1) → ℝ) (hpts : Monotone pts)
    {L : ℝ × ℝ × ℝ → ℝ} {U V : Fin N → ℝ → ℝ}
    (hU : ∀ k : Fin N, ∀ x ∈ Icc (pts k.castSucc) (pts k.succ), ContDiffAt ℝ 2 (U k) x)
    (hV : ∀ k : Fin N, ∀ x ∈ Icc (pts k.castSucc) (pts k.succ), ContDiffAt ℝ 2 (V k) x)
    (hL : ∀ k : Fin N, ∀ x ∈ Icc (pts k.castSucc) (pts k.succ),
      ContDiffAt ℝ 1 L (x, U k x, deriv (U k) x)) :
    HasDerivAt (fun ε ↦ action1D pts L (fun k x ↦ U k x + ε * V k x))
      (∑ k : Fin N, ∫ x in pts k.castSucc..pts k.succ,
        partial1Du L (x, U k x, deriv (U k) x) * V k x +
          partial1Dux L (x, U k x, deriv (U k) x) * deriv (V k) x) 0 := by
  have heq : (fun ε ↦ action1D pts L (fun k x ↦ U k x + ε * V k x)) =
      fun ε ↦ ∑ k : Fin N, ∫ x in pts k.castSucc..pts k.succ,
        L (x, U k x + ε * V k x, deriv (U k) x + ε * deriv (V k) x) := by
    ext ε; simp only [action1D_def]
    refine Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (hpts (Fin.castSucc_le_succ k))] at hx
    have hUx : DifferentiableAt ℝ (U k) x := (hU k x hx).differentiableAt (by decide)
    have hVx : DifferentiableAt ℝ (V k) x := (hV k x hx).differentiableAt (by decide)
    have hd : deriv (fun y ↦ U k y + ε * V k y) x = deriv (U k) x + ε * deriv (V k) x := by
      change deriv (U k + fun y ↦ ε * V k y) x = deriv (U k) x + ε * deriv (V k) x
      rw [deriv_add hUx (hVx.const_mul ε), deriv_const_mul ε hVx]
    rw [hd]
  rw [heq]
  convert HasDerivAt.sum (u := Finset.univ) (fun k _ ↦
    hasDerivAt_single_element_action (hpts (Fin.castSucc_le_succ k)) (hU k) (hV k) (hL k)) using 1
  ext ε; simp only [Finset.sum_apply]

/-- **First Variation Integration-by-Parts Identity (`\label{FEMEL}`, general variation)**:
Integrating `(∂L/∂u_x) V_{k,x}` by parts on every element `[x_k, x_{k+1}]` decomposes the first
variation of `action1D` into the elementwise Euler–Lagrange residual plus the facet-and-boundary
jump sum of `(∂L/∂U_x) V`. -/
theorem fe_eulerLagrange_1D_firstVariation {N : ℕ} (pts : Fin (N + 1) → ℝ) (hpts : Monotone pts)
    {L : ℝ × ℝ × ℝ → ℝ} {U V : Fin N → ℝ → ℝ}
    (hU : ∀ k : Fin N, ∀ x ∈ Icc (pts k.castSucc) (pts k.succ), ContDiffAt ℝ 2 (U k) x)
    (hV : ∀ k : Fin N, ∀ x ∈ Icc (pts k.castSucc) (pts k.succ), ContDiffAt ℝ 2 (V k) x)
    (hL : ∀ k : Fin N, ∀ x ∈ Icc (pts k.castSucc) (pts k.succ),
      ContDiffAt ℝ 1 L (x, U k x, deriv (U k) x))
    (hpux : ∀ k : Fin N, ∀ x ∈ Icc (pts k.castSucc) (pts k.succ),
      DifferentiableAt ℝ (fun s ↦ partial1Dux L (s, U k s, deriv (U k) s)) x)
    (hpux_cont : ∀ k : Fin N,
      ContinuousOn (deriv (fun s ↦ partial1Dux L (s, U k s, deriv (U k) s)))
        (Icc (pts k.castSucc) (pts k.succ))) :
    HasDerivAt (fun ε ↦ action1D pts L (fun k x ↦ U k x + ε * V k x))
      ((∑ k : Fin N, ∫ x in pts k.castSucc..pts k.succ,
          eulerLagrange1D1 L (U k) x * V k x) +
        ∑ j : Fin (N + 1),
          facetJump1D pts (fun k x ↦ partial1Dux L (x, U k x, deriv (U k) x) * V k x) j) 0 := by
  refine (hasDerivAt_action1D pts hpts hU hV hL).congr_deriv ?_
  have helem : ∀ k : Fin N,
      (∫ x in pts k.castSucc..pts k.succ,
        partial1Du L (x, U k x, deriv (U k) x) * V k x +
          partial1Dux L (x, U k x, deriv (U k) x) * deriv (V k) x) =
      (∫ x in pts k.castSucc..pts k.succ, eulerLagrange1D1 L (U k) x * V k x) +
        (partial1Dux L (pts k.succ, U k (pts k.succ), deriv (U k) (pts k.succ)) *
            V k (pts k.succ) -
          partial1Dux L (pts k.castSucc, U k (pts k.castSucc), deriv (U k) (pts k.castSucc)) *
            V k (pts k.castSucc)) := fun k ↦ by
    have hab : pts k.castSucc ≤ pts k.succ := hpts (Fin.castSucc_le_succ k)
    let P : ℝ → ℝ := fun s ↦ partial1Dux L (s, U k s, deriv (U k) s)
    let Q : ℝ → ℝ := fun s ↦ partial1Du L (s, U k s, deriv (U k) s)
    obtain ⟨_, _, _, _, hV_icc, hdV_icc⟩ := exists_open_contDiffOn2 (hV k)
    have hV_cont : ContinuousOn (V k) (uIcc (pts k.castSucc) (pts k.succ)) :=
      uIcc_of_le hab ▸ hV_icc
    have hdV_cont : ContinuousOn (deriv (V k)) (uIcc (pts k.castSucc) (pts k.succ)) :=
      uIcc_of_le hab ▸ hdV_icc
    have hP_diff : ∀ x ∈ uIcc (pts k.castSucc) (pts k.succ), DifferentiableAt ℝ P x :=
      fun x hx ↦ hpux k x (uIcc_of_le hab ▸ hx)
    have hP_cont : ContinuousOn P (uIcc (pts k.castSucc) (pts k.succ)) :=
      fun x hx ↦ (hP_diff x hx).continuousAt.continuousWithinAt
    have hdP_cont : ContinuousOn (deriv P) (uIcc (pts k.castSucc) (pts k.succ)) :=
      uIcc_of_le hab ▸ hpux_cont k
    have hQ_cont : ContinuousOn Q (uIcc (pts k.castSucc) (pts k.succ)) :=
      uIcc_of_le hab ▸ (continuousOn_partial1D_path (hU k) (hL k)).1
    have hibp : ∫ x in pts k.castSucc..pts k.succ, P x * deriv (V k) x =
        P (pts k.succ) * V k (pts k.succ) - P (pts k.castSucc) * V k (pts k.castSucc) -
          ∫ x in pts k.castSucc..pts k.succ, deriv P x * V k x :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x hx ↦ (hP_diff x hx).hasDerivAt)
        (fun x hx ↦ ((hV k x (uIcc_of_le hab ▸ hx)).differentiableAt (by decide)).hasDerivAt)
        hdP_cont.intervalIntegrable hdV_cont.intervalIntegrable
    rw [intervalIntegral.integral_add (f := fun x ↦ Q x * V k x) (g := fun x ↦ P x * deriv (V k) x)
      (hQ_cont.mul hV_cont).intervalIntegrable (hP_cont.mul hdV_cont).intervalIntegrable, hibp]
    have hsub : (∫ x in pts k.castSucc..pts k.succ, Q x * V k x) -
        (∫ x in pts k.castSucc..pts k.succ, deriv P x * V k x) =
        ∫ x in pts k.castSucc..pts k.succ, eulerLagrange1D1 L (U k) x * V k x := by
      rw [← intervalIntegral.integral_sub (f := fun x ↦ Q x * V k x)
        (g := fun x ↦ deriv P x * V k x) (hQ_cont.mul hV_cont).intervalIntegrable
        (hdP_cont.mul hV_cont).intervalIntegrable]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        dsimp only [P, Q]; rw [eulerLagrange1D1_def]; ring
    rw [← hsub]; ring
  simp_rw [helem, Finset.sum_add_distrib]
  rw [sum_partition_sub_eq_sum_facetJump1D pts
    (fun k x ↦ partial1Dux L (x, U k x, deriv (U k) x) * V k x)]

/-- **Finite Element Euler–Lagrange Equivalence**:
For a continuous piecewise-`C²` test function `v : ℝ → ℝ` vanishing on the boundary
`v(x_0) = v(x_N) = 0` (`H¹₀`-conforming test space `V₀`), the first variation of the elementwise
action functional at `U` in direction `v` vanishes if and only if `U` satisfies the weak Finite
Element Euler–Lagrange equation (`FEMEL`, lines 456–464):
`0 = ∑_k ∫_{x_k}^{x_{k+1}} E^u|_{u=U} v dx + ∑_{j=1}^{N-1} ⟦∂L/∂U_x⟧_{x_j} v(x_j)`. -/
theorem fe_eulerLagrange_1D_iff_firstVariation_zero {N : ℕ} (hN : 0 < N)
    (pts : Fin (N + 1) → ℝ) (hpts : Monotone pts)
    {L : ℝ × ℝ × ℝ → ℝ} {U V : Fin N → ℝ → ℝ} {v : ℝ → ℝ}
    (hU : ∀ k : Fin N, ∀ x ∈ Icc (pts k.castSucc) (pts k.succ), ContDiffAt ℝ 2 (U k) x)
    (hV : ∀ k : Fin N, ∀ x ∈ Icc (pts k.castSucc) (pts k.succ), ContDiffAt ℝ 2 (V k) x)
    (hV_eq : ∀ k : Fin N, ∀ x ∈ Icc (pts k.castSucc) (pts k.succ), V k x = v x)
    (hv_bdry : v (pts 0) = 0 ∧ v (pts (Fin.last N)) = 0)
    (hL : ∀ k : Fin N, ∀ x ∈ Icc (pts k.castSucc) (pts k.succ),
      ContDiffAt ℝ 1 L (x, U k x, deriv (U k) x))
    (hpux : ∀ k : Fin N, ∀ x ∈ Icc (pts k.castSucc) (pts k.succ),
      DifferentiableAt ℝ (fun s ↦ partial1Dux L (s, U k s, deriv (U k) s)) x)
    (hpux_cont : ∀ k : Fin N,
      ContinuousOn (deriv (fun s ↦ partial1Dux L (s, U k s, deriv (U k) s)))
        (Icc (pts k.castSucc) (pts k.succ))) :
    deriv (fun ε ↦ action1D pts L (fun k x ↦ U k x + ε * V k x)) 0 = 0 ↔
      (∑ k : Fin N, ∫ x in pts k.castSucc..pts k.succ, eulerLagrange1D1 L (U k) x * v x) +
        ∑ j : Fin (N - 1), interiorJump1D pts
          (fun k x ↦ partial1Dux L (x, U k x, deriv (U k) x)) j * v (pts ⟨j.1 + 1, by omega⟩) =
        0 := by
  rw [(fe_eulerLagrange_1D_firstVariation pts hpts hU hV hL hpux hpux_cont).deriv]
  have hvol : ∑ k : Fin N, ∫ x in pts k.castSucc..pts k.succ, eulerLagrange1D1 L (U k) x * V k x =
      ∑ k : Fin N, ∫ x in pts k.castSucc..pts k.succ, eulerLagrange1D1 L (U k) x * v x :=
    Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_congr fun x hx ↦ by
      rw [hV_eq k x (uIcc_of_le (hpts (Fin.castSucc_le_succ k)) ▸ hx)]
  have hfac : ∑ j : Fin (N + 1),
      facetJump1D pts (fun k x ↦ partial1Dux L (x, U k x, deriv (U k) x) * V k x) j =
      ∑ j : Fin (N - 1), interiorJump1D pts (fun k x ↦ partial1Dux L (x, U k x, deriv (U k) x)) j *
        v (pts ⟨j.1 + 1, by omega⟩) := by
    trans ∑ j : Fin (N + 1),
        facetJump1D pts (fun k x ↦ partial1Dux L (x, U k x, deriv (U k) x)) j * v (pts j)
    · exact Finset.sum_congr rfl fun j _ ↦ facetJump1D_mul_of_eq_on pts _ V v hV_eq hpts j
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]; simp only [hv_bdry.1, mul_zero, zero_add]
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
      rw [hlast, hv_bdry.2, mul_zero, add_zero]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : j.castSucc.succ = (⟨j.1 + 1, by omega⟩ : Fin (m + 1 + 1)) := by ext; simp
      rw [hj, facetJump1D_interior]
  rw [hvol, hfac]

end FiniteElementEL1D

/-! ### 3. 1D Finite Element Noether Identity & Linear Momentum -/

section FiniteElementNoether1D

private lemma differentiableAt_noetherFlux1D1 {L : ℝ × ℝ × ℝ → ℝ} {ξ φ : ℝ → ℝ → ℝ}
    {u : ℝ → ℝ} {x : ℝ}
    (hL : DifferentiableAt ℝ L (x, u x, deriv u x))
    (hu1 : DifferentiableAt ℝ u x) (hu2 : DifferentiableAt ℝ (deriv u) x)
    (hξ : DifferentiableAt ℝ (fun s ↦ ξ s (u s)) x)
    (hφ : DifferentiableAt ℝ (fun s ↦ φ s (u s)) x)
    (hpux : DifferentiableAt ℝ (fun s ↦ partial1Dux L (s, u s, deriv u s)) x) :
    DifferentiableAt ℝ (noetherFlux1D1 L ξ φ u) x := by
  rw [funext (noetherFlux1D1_def L ξ φ u)]
  exact ((hL.comp x (differentiableAt_id.prodMk (hu1.prodMk hu2))).mul hξ).add
    (hpux.mul (hφ.sub (hu2.mul hξ)))

/-- **1D Finite Element Noether Identity (`\label{FEMconlaw}`, off-shell)**:
Integrating `noether_identity_1D1` elementwise over `pts : Fin (N + 1) → ℝ` and applying the
Fundamental Theorem of Calculus to `d/dx (noetherFlux1D1 L ξ φ (U k))` yields
`∑_k ∫_{x_k}^{x_{k+1}} noetherCrit1D1 L ξ φ U_k dx` equal to
`∑_k ∫_{x_k}^{x_{k+1}} E^u(U_k)(φ - U_{k,x} ξ) dx + ∑_facets ⟦(∂L/∂U_x)(φ - U_x ξ) + L ξ⟧`,
holding for arbitrary piecewise-smooth `U` even when `U` is not a critical point (`E^u ≠ 0`). -/
theorem fe_noether_identity_1D {N : ℕ} (pts : Fin (N + 1) → ℝ)
    {L : ℝ × ℝ × ℝ → ℝ} {ξ φ : ℝ → ℝ → ℝ} {U : Fin N → ℝ → ℝ}
    (hL : ∀ k : Fin N, ∀ x ∈ uIcc (pts k.castSucc) (pts k.succ),
      DifferentiableAt ℝ L (x, U k x, deriv (U k) x))
    (hU1 : ∀ k : Fin N, ∀ x ∈ uIcc (pts k.castSucc) (pts k.succ), DifferentiableAt ℝ (U k) x)
    (hU2 : ∀ k : Fin N, ∀ x ∈ uIcc (pts k.castSucc) (pts k.succ),
      DifferentiableAt ℝ (deriv (U k)) x)
    (hξ : ∀ k : Fin N, ∀ x ∈ uIcc (pts k.castSucc) (pts k.succ),
      DifferentiableAt ℝ (fun s ↦ ξ s (U k s)) x)
    (hφ : ∀ k : Fin N, ∀ x ∈ uIcc (pts k.castSucc) (pts k.succ),
      DifferentiableAt ℝ (fun s ↦ φ s (U k s)) x)
    (hpux : ∀ k : Fin N, ∀ x ∈ uIcc (pts k.castSucc) (pts k.succ),
      DifferentiableAt ℝ (fun s ↦ partial1Dux L (s, U k s, deriv (U k) s)) x)
    (hint_el : ∀ k : Fin N,
      IntervalIntegrable
        (fun x ↦ eulerLagrange1D1 L (U k) x * (φ x (U k x) - deriv (U k) x * ξ x (U k x)))
        volume (pts k.castSucc) (pts k.succ))
    (hint_flux : ∀ k : Fin N,
      IntervalIntegrable (deriv (noetherFlux1D1 L ξ φ (U k)))
        volume (pts k.castSucc) (pts k.succ)) :
    (∑ k : Fin N, ∫ x in pts k.castSucc..pts k.succ, noetherCrit1D1 L ξ φ (U k) x) =
      (∑ k : Fin N, ∫ x in pts k.castSucc..pts k.succ,
        eulerLagrange1D1 L (U k) x * (φ x (U k x) - deriv (U k) x * ξ x (U k x))) +
      ∑ j : Fin (N + 1),
        facetJump1D pts (fun k x ↦
          partial1Dux L (x, U k x, deriv (U k) x) * (φ x (U k x) - deriv (U k) x * ξ x (U k x)) +
            L (x, U k x, deriv (U k) x) * ξ x (U k x)) j := by
  have helem : ∀ k : Fin N,
      (∫ x in pts k.castSucc..pts k.succ, noetherCrit1D1 L ξ φ (U k) x) =
      (∫ x in pts k.castSucc..pts k.succ,
        eulerLagrange1D1 L (U k) x * (φ x (U k x) - deriv (U k) x * ξ x (U k x))) +
      (noetherFlux1D1 L ξ φ (U k) (pts k.succ) -
        noetherFlux1D1 L ξ φ (U k) (pts k.castSucc)) := fun k ↦ by
    have hid_eq : EqOn (noetherCrit1D1 L ξ φ (U k))
        (fun x ↦ eulerLagrange1D1 L (U k) x * (φ x (U k x) - deriv (U k) x * ξ x (U k x)) +
          deriv (noetherFlux1D1 L ξ φ (U k)) x)
        (uIcc (pts k.castSucc) (pts k.succ)) := fun x hx ↦ by
      rw [noether_identity_1D1 (hL k x hx) (hU1 k x hx) (hU2 k x hx) (hξ k x hx) (hφ k x hx)
        (hpux k x hx)]; ring
    rw [intervalIntegral.integral_congr hid_eq,
      intervalIntegral.integral_add (hint_el k) (hint_flux k),
      intervalIntegral.integral_deriv_eq_sub
        (fun x hx ↦ differentiableAt_noetherFlux1D1 (hL k x hx) (hU1 k x hx) (hU2 k x hx)
          (hξ k x hx) (hφ k x hx) (hpux k x hx)) (hint_flux k)]
  simp_rw [helem, Finset.sum_add_distrib, sum_partition_sub_eq_sum_facetJump1D]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [facetJump1D_def, noetherFlux1D1_def]; split_ifs <;> ring

/-- **1D Finite Element Noether Conservation Law**:
When the infinitesimal criterion `noetherCrit1D1` vanishes elementwise,
`0 = ∑_k ∫_{x_k}^{x_{k+1}} E^u|_{u=U} (φ - U_x ξ) dx + ∑_facets ⟦(∂L/∂U_x)(φ - U_x ξ) + L ξ⟧`. -/
theorem fe_noether_conservation_1D {N : ℕ} (pts : Fin (N + 1) → ℝ)
    {L : ℝ × ℝ × ℝ → ℝ} {ξ φ : ℝ → ℝ → ℝ} {U : Fin N → ℝ → ℝ}
    (hL : ∀ k : Fin N, ∀ x ∈ uIcc (pts k.castSucc) (pts k.succ),
      DifferentiableAt ℝ L (x, U k x, deriv (U k) x))
    (hU1 : ∀ k : Fin N, ∀ x ∈ uIcc (pts k.castSucc) (pts k.succ), DifferentiableAt ℝ (U k) x)
    (hU2 : ∀ k : Fin N, ∀ x ∈ uIcc (pts k.castSucc) (pts k.succ),
      DifferentiableAt ℝ (deriv (U k)) x)
    (hξ : ∀ k : Fin N, ∀ x ∈ uIcc (pts k.castSucc) (pts k.succ),
      DifferentiableAt ℝ (fun s ↦ ξ s (U k s)) x)
    (hφ : ∀ k : Fin N, ∀ x ∈ uIcc (pts k.castSucc) (pts k.succ),
      DifferentiableAt ℝ (fun s ↦ φ s (U k s)) x)
    (hpux : ∀ k : Fin N, ∀ x ∈ uIcc (pts k.castSucc) (pts k.succ),
      DifferentiableAt ℝ (fun s ↦ partial1Dux L (s, U k s, deriv (U k) s)) x)
    (hint_el : ∀ k : Fin N,
      IntervalIntegrable
        (fun x ↦ eulerLagrange1D1 L (U k) x * (φ x (U k x) - deriv (U k) x * ξ x (U k x)))
        volume (pts k.castSucc) (pts k.succ))
    (hint_flux : ∀ k : Fin N,
      IntervalIntegrable (deriv (noetherFlux1D1 L ξ φ (U k)))
        volume (pts k.castSucc) (pts k.succ))
    (hcrit : ∀ k : Fin N, ∀ x ∈ uIcc (pts k.castSucc) (pts k.succ),
      noetherCrit1D1 L ξ φ (U k) x = 0) :
    0 = (∑ k : Fin N, ∫ x in pts k.castSucc..pts k.succ,
          eulerLagrange1D1 L (U k) x * (φ x (U k x) - deriv (U k) x * ξ x (U k x))) +
        ∑ j : Fin (N + 1), facetJump1D pts (fun k x ↦
          partial1Dux L (x, U k x, deriv (U k) x) * (φ x (U k x) - deriv (U k) x * ξ x (U k x)) +
            L (x, U k x, deriv (U k) x) * ξ x (U k x)) j := by
  have hid := fe_noether_identity_1D pts hL hU1 hU2 hξ hφ hpux hint_el hint_flux
  have hzero :
      (∑ k : Fin N, ∫ x in pts k.castSucc..pts k.succ, noetherCrit1D1 L ξ φ (U k) x) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [intervalIntegral.integral_congr (hcrit k)]; simp
  linarith

/-- **1D Finite Element Noether Identity for Spatial Translation**:
For an `x`-translation-invariant Lagrangian (`∂L/∂x = 0`), specializing `(ξ, φ) = (1, 0)` in
`fe_noether_conservation_1D` yields
`0 = ∑_k ∫_{x_k}^{x_{k+1}} E^u|_{u=U} (-U_x) dx + ∑_facets ⟦(∂L/∂U_x)(-U_x) + L⟧`. -/
theorem fe_noether_linearMomentum_1D {N : ℕ} (pts : Fin (N + 1) → ℝ)
    {L : ℝ × ℝ × ℝ → ℝ} {U : Fin N → ℝ → ℝ}
    (hL : ∀ k : Fin N, ∀ x ∈ uIcc (pts k.castSucc) (pts k.succ),
      DifferentiableAt ℝ L (x, U k x, deriv (U k) x))
    (hU1 : ∀ k : Fin N, ∀ x ∈ uIcc (pts k.castSucc) (pts k.succ), DifferentiableAt ℝ (U k) x)
    (hU2 : ∀ k : Fin N, ∀ x ∈ uIcc (pts k.castSucc) (pts k.succ),
      DifferentiableAt ℝ (deriv (U k)) x)
    (hpux : ∀ k : Fin N, ∀ x ∈ uIcc (pts k.castSucc) (pts k.succ),
      DifferentiableAt ℝ (fun s ↦ partial1Dux L (s, U k s, deriv (U k) s)) x)
    (hint_el : ∀ k : Fin N,
      IntervalIntegrable (fun x ↦ eulerLagrange1D1 L (U k) x * (-deriv (U k) x))
        volume (pts k.castSucc) (pts k.succ))
    (hint_flux : ∀ k : Fin N,
      IntervalIntegrable (deriv (noetherFlux1D1 L (fun _ _ ↦ 1) (fun _ _ ↦ 0) (U k)))
        volume (pts k.castSucc) (pts k.succ))
    (hLx : ∀ k : Fin N, ∀ x ∈ uIcc (pts k.castSucc) (pts k.succ),
      partial1Dx L (x, U k x, deriv (U k) x) = 0) :
    0 = (∑ k : Fin N, ∫ x in pts k.castSucc..pts k.succ,
          eulerLagrange1D1 L (U k) x * (-deriv (U k) x)) +
        ∑ j : Fin (N + 1), facetJump1D pts (fun k x ↦
          partial1Dux L (x, U k x, deriv (U k) x) * (-deriv (U k) x) +
            L (x, U k x, deriv (U k) x)) j := by
  have hcrit : ∀ k : Fin N, ∀ x ∈ uIcc (pts k.castSucc) (pts k.succ),
      noetherCrit1D1 L (fun _ _ ↦ 1) (fun _ _ ↦ 0) (U k) x = 0 := fun k x hx ↦ by
    simp only [noetherCrit1D1_def, deriv_const', hLx k x hx]; ring
  simpa using fe_noether_conservation_1D pts hL hU1 hU2 (fun _ _ _ ↦ differentiableAt_const 1)
    (fun _ _ _ ↦ differentiableAt_const 0) hpux (by simpa using hint_el) hint_flux hcrit

end FiniteElementNoether1D

/-! ### 4. Concrete Two-Element Continuous Piecewise-Linear (`P₁`) Witness -/

section ConcreteP1Witness

/-- **Concrete `P₁` Finite Element Translation Witness**:
On the 2-element partition `0 < 1 < 2`, the continuous piecewise-linear function
`u(x) = x` on `[0, 1]` and `u(x) = 3x - 2` on `[1, 2]` (which has a slope kink at `x = 1`) and
the Dirichlet Lagrangian `L(x, u, u_x) = u_x^2 / 2` satisfy all hypotheses of
`fe_noether_linearMomentum_1D`:
1. `StrictMono pts` (`0 < 1 < 2`), `Continuous u`, and `u` agrees with the elementwise affine
   functions `U_0(x) = x`, `U_1(x) = 3x - 2` on each element;
2. both `noetherCrit1D1` and `eulerLagrange1D1` vanish identically on each element (so the
   elementwise Euler–Lagrange integral vanishes);
3. the interior facet jump at `x = 1` of `∂L/∂U_x` is `-2 ≠ 0` and the interior facet jump of the
   linear momentum flux `(∂L/∂U_x)(-U_x) + L` is `4 ≠ 0`;
4. the full facet sum `∑ j, facetJump1D ... j` vanishes, satisfying `\label{FEMconlawLM}`. -/
theorem p1_fe_translation_witness :
    let pts : Fin 3 → ℝ := ![0, 1, 2]
    let L : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.2 ^ 2 / 2
    let u : ℝ → ℝ := fun x ↦ if x ≤ 1 then x else 3 * x - 2
    let U : Fin 2 → ℝ → ℝ := ![fun x ↦ x, fun x ↦ 3 * x - 2]
    StrictMono pts ∧ Continuous u ∧
    (∀ k : Fin 2, ∀ x ∈ Icc (pts k.castSucc) (pts k.succ), u x = U k x) ∧
    (∀ k : Fin 2, ∀ x, noetherCrit1D1 L (fun _ _ ↦ 1) (fun _ _ ↦ 0) (U k) x = 0) ∧
    (∀ k : Fin 2, ∀ x, eulerLagrange1D1 L (U k) x = 0) ∧
    interiorJump1D pts (fun k x ↦ partial1Dux L (x, U k x, deriv (U k) x)) ⟨0, by omega⟩ = -2 ∧
    interiorJump1D pts (fun k x ↦ partial1Dux L (x, U k x, deriv (U k) x) * (-deriv (U k) x) +
      L (x, U k x, deriv (U k) x)) ⟨0, by omega⟩ = 4 ∧
    (0 = (∑ k : Fin 2, ∫ x in pts k.castSucc..pts k.succ,
        eulerLagrange1D1 L (U k) x * (-deriv (U k) x)) +
      ∑ j : Fin 3, facetJump1D pts (fun k x ↦
        partial1Dux L (x, U k x, deriv (U k) x) * (-deriv (U k) x) +
          L (x, U k x, deriv (U k) x)) j) := by
  intro pts L u U
  have hmono : StrictMono pts := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [pts]
  have hcont : Continuous u := Continuous.if (fun x hx ↦ by
    change x ∈ frontier (Iic (1 : ℝ)) at hx
    rw [frontier_Iic, mem_singleton_iff] at hx; subst hx; norm_num) continuous_id (by fun_prop)
  have hagree : ∀ k : Fin 2, ∀ x ∈ Icc (pts k.castSucc) (pts k.succ), u x = U k x := fun k x hx ↦ by
    fin_cases k <;> dsimp only at hx ⊢
    · rw [mem_Icc] at hx; have hx1 : x ≤ 1 := hx.2; simp [u, U, hx1]
    · rw [mem_Icc] at hx
      by_cases hle : x ≤ 1
      · have hx1 : x = 1 := le_antisymm hle hx.1; subst hx1; simp [u, U]; norm_num
      · simp [u, U, hle]
  have hL_fderiv : ∀ p : ℝ × ℝ × ℝ, HasFDerivAt L
      (p.2.2 • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
    fun p ↦ by
      have hsnd : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
        hasFDerivAt_snd.comp p hasFDerivAt_snd
      convert (hsnd.mul hsnd).const_smul (2 : ℝ)⁻¹ using 1
      · ext q; simp [L, div_eq_mul_inv, mul_comm, sq]
      · refine ContinuousLinearMap.ext fun _ ↦ ?_; simp [smul_eq_mul]; ring
  have hp_val : ∀ p, partial1Dx L p = 0 ∧ partial1Du L p = 0 ∧ partial1Dux L p = p.2.2 := fun p ↦ by
    have hfd := (hL_fderiv p).fderiv
    exact ⟨by simp [partial1Dx_def, hfd], by simp [partial1Du_def, hfd],
      by simp [partial1Dux_def, hfd]⟩
  have hdU0 : ∀ x, deriv (U ⟨0, by omega⟩) x = 1 := fun x ↦ by
    change deriv (fun y : ℝ ↦ y) x = 1; exact (hasDerivAt_id x).deriv
  have hdU1 : ∀ x, deriv (U ⟨1, by omega⟩) x = 3 := fun x ↦ by
    change deriv (fun y : ℝ ↦ 3 * y - 2) x = 3
    exact (((hasDerivAt_id x).const_mul 3).sub_const (2 : ℝ) |>.congr_deriv (by ring)).deriv
  have hcrit : ∀ k : Fin 2, ∀ x, noetherCrit1D1 L (fun _ _ ↦ 1) (fun _ _ ↦ 0) (U k) x = 0 :=
    fun _ _ ↦ by simp only [noetherCrit1D1_def, deriv_const', (hp_val _).1]; ring
  have hpux0 : (fun s ↦ partial1Dux L (s, U ⟨0, by omega⟩ s, deriv (U ⟨0, by omega⟩) s)) =
      fun _ ↦ 1 := funext fun s ↦ by rw [(hp_val _).2.2, hdU0 s]
  have hpux1 : (fun s ↦ partial1Dux L (s, U ⟨1, by omega⟩ s, deriv (U ⟨1, by omega⟩) s)) =
      fun _ ↦ 3 := funext fun s ↦ by rw [(hp_val _).2.2, hdU1 s]
  have hEL : ∀ k : Fin 2, ∀ x, eulerLagrange1D1 L (U k) x = 0 := fun k x ↦ by
    fin_cases k <;> dsimp only <;> simp only [eulerLagrange1D1_def, (hp_val _).2.1]
    · rw [hpux0, deriv_const']; ring
    · rw [hpux1, deriv_const']; ring
  have hjump_pux : interiorJump1D pts
      (fun k x ↦ partial1Dux L (x, U k x, deriv (U k) x)) ⟨0, by omega⟩ = -2 := by
    simp only [interiorJump1D_def, (hp_val _).2.2]; rw [hdU0, hdU1]; norm_num
  have hjump_flux : interiorJump1D pts
      (fun k x ↦ partial1Dux L (x, U k x, deriv (U k) x) * (-deriv (U k) x) +
        L (x, U k x, deriv (U k) x)) ⟨0, by omega⟩ = 4 := by
    simp only [interiorJump1D_def, L, (hp_val _).2.2]; rw [hdU0, hdU1]; norm_num
  have hlm : 0 = (∑ k : Fin 2, ∫ x in pts k.castSucc..pts k.succ,
        eulerLagrange1D1 L (U k) x * (-deriv (U k) x)) +
      ∑ j : Fin 3, facetJump1D pts (fun k x ↦
        partial1Dux L (x, U k x, deriv (U k) x) * (-deriv (U k) x) +
          L (x, U k x, deriv (U k) x)) j := by
    refine fe_noether_linearMomentum_1D pts (fun _ _ _ ↦ (hL_fderiv _).differentiableAt)
      (fun k x _ ↦ ?_) (fun k x _ ↦ ?_) (fun k x _ ↦ ?_) (fun _ ↦ by simp [hEL]) (fun k ↦ ?_)
      (fun _ _ _ ↦ (hp_val _).1)
    · fin_cases k <;> dsimp only
      · change DifferentiableAt ℝ (fun y : ℝ ↦ y) x; fun_prop
      · change DifferentiableAt ℝ (fun y : ℝ ↦ 3 * y - 2) x; fun_prop
    · fin_cases k <;> dsimp only
      · rw [funext hdU0]; exact differentiableAt_const 1
      · rw [funext hdU1]; exact differentiableAt_const 3
    · fin_cases k <;> dsimp only
      · rw [hpux0]; exact differentiableAt_const 1
      · rw [hpux1]; exact differentiableAt_const 3
    · fin_cases k <;> dsimp only
      · rw [show noetherFlux1D1 L (fun _ _ ↦ 1) (fun _ _ ↦ 0) (U ⟨0, by omega⟩) =
            fun _ ↦ -(1 / 2 : ℝ) from funext fun s ↦ by
          simp only [noetherFlux1D1_def, L, (hp_val _).2.2, hdU0]; ring, deriv_const']
        exact intervalIntegrable_const
      · rw [show noetherFlux1D1 L (fun _ _ ↦ 1) (fun _ _ ↦ 0) (U ⟨1, by omega⟩) =
            fun _ ↦ -(9 / 2 : ℝ) from funext fun s ↦ by
          simp only [noetherFlux1D1_def, L, (hp_val _).2.2, hdU1]; ring, deriv_const']
        exact intervalIntegrable_const
  exact ⟨hmono, hcont, hagree, hcrit, hEL, hjump_pux, hjump_flux, hlm⟩

end ConcreteP1Witness

end Papers.arxiv_2304_10913
