module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Binghui Peng, "Memory-Query
   Tradeoffs for Randomized Convex Optimization", arXiv:2306.12534v1,
   https://arxiv.org/abs/2306.12534v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2306_12534.Defs

/-!
# Hard Convex Optimization Instance and Claim 3.3 (Section 3)

This module formalizes the hard family of $1$-Lipschitz convex functions, first-order subgradient
oracles, correlation times, and Claim 3.3 from Section 3 of Xi Chen and Binghui Peng,
*Memory-Query Tradeoffs for Randomized Convex Optimization* (`arXiv:2306.12534`,
`main.tex:589-705`):

- `hardObj`, `hardSubgrad`, `hardOracleTag`, and `hardInstance` (verified convex, $1$-Lipschitz,
  and subgradient-sound via `TauCeti.subdifferential`).
- `hardObj_le_inv_iff_matMulInfNorm_le` and `hardObj_hardSubgrad_of_tag` (exact oracle
  reconstruction identities used in Bob's simulation in Figure \ref{fig:reduction}).
- `IsCorrRound` and `corrTime` (Definition \ref{def:corrtime}, `main.tex:636-644`).
- `hardObjWithout`, `hardSubgradWithout`, and `no_subgradient_before_corrTime`
  (Claim \ref{claim:hehe}, `main.tex:679-698`).
-/

public section

noncomputable section

open Metric ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2306_12534

/-! ### 1. The Hard Convex Objective and First-Order Oracle -/

/-- The `i`-th Nemirovski affine term $\langle \mathbf{v}_i, \mathbf{x} \rangle - (i+1)\gamma$
(1-indexed as $i+1 \in \{1, \dots, N\}$). -/
def nemTerm {d N : ℕ} (V : Fin N → Fin d → Bool) (γ : ℝ) (i : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪rademacherSphereVec d (V i), x⟫_ℝ - ((i.1 + 1 : ℕ) : ℝ) * γ

/-- Evaluation formula for `nemTerm`. -/
theorem nemTerm_eq {d N : ℕ} (V : Fin N → Fin d → Bool) (γ : ℝ) (i : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) :
    nemTerm V γ i x = ⟪rademacherSphereVec d (V i), x⟫_ℝ - ((i.1 + 1 : ℕ) : ℝ) * γ := by
  rfl

/-- Maximum of the Nemirovski terms $\max_{i \in [N]} (\langle \mathbf{v}_i, \mathbf{x} \rangle -
i\gamma)$ (returns `0` if `N = 0`). -/
def nemMax {d N : ℕ} (V : Fin N → Fin d → Bool) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : 0 < N then
    Finset.univ.sup' (⟨⟨0, h⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin N)).Nonempty)
      (fun i : Fin N => nemTerm V γ i x)
  else
    0

/-- Projection penalty term $L \|\mathbf{A}\mathbf{x}\|_\infty - 1$. -/
def projTerm {d : ℕ} (A : SignMatrix (d / 2) d) (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  L * matMulInfNorm A x - 1

/-- Evaluation formula for `projTerm`. -/
theorem projTerm_eq {d : ℕ} (A : SignMatrix (d / 2) d) (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    projTerm A L x = L * matMulInfNorm A x - 1 := by
  rfl

/-- The hard convex objective function (`main.tex:591`):
$$F(\mathbf{x}) = \frac{1}{\sqrt{d} L} \max\left\{L \|\mathbf{A}\mathbf{x}\|_\infty - 1,
\max_{i \in [N]} (\langle \mathbf{v}_i, \mathbf{x} \rangle - i\gamma)\right\}.$$ -/
def hardObj {d N : ℕ} (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ L : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.sqrt d * L)⁻¹ * max (projTerm A L x) (nemMax V γ x)

/-- Evaluation formula for `hardObj`. -/
theorem hardObj_eq {d N : ℕ} (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ L : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hardObj A V γ L x = (Real.sqrt d * L)⁻¹ * max (projTerm A L x) (nemMax V γ x) := by
  rfl

/-- Smallest index `i : Fin N` achieving `nemMax V γ x` (for `0 < N`). -/
def argmaxNem {d N : ℕ} (hN : 0 < N) (V : Fin N → Fin d → Bool) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin N :=
  let _ : DecidablePred (fun i : Fin N => nemTerm V γ i x = nemMax V γ x) := Classical.decPred _
  let s := Finset.univ.filter (fun i : Fin N => nemTerm V γ i x = nemMax V γ x)
  have hne : s.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
      (⟨⟨0, hN⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin N)).Nonempty)
      (fun i : Fin N => nemTerm V γ i x)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by unfold nemMax; simp [hN, hi]⟩⟩
  s.min' hne

/-- Smallest row index `j : Fin (d / 2)` achieving `matMulInfNorm A x` (for `0 < d / 2`). -/
def argmaxRow {d : ℕ} (hm : 0 < d / 2) (A : SignMatrix (d / 2) d)
    (x : EuclideanSpace ℝ (Fin d)) : Fin (d / 2) :=
  let _ : DecidablePred (fun j : Fin (d / 2) => |⟪rowVec A j, x⟫_ℝ| = matMulInfNorm A x) :=
    Classical.decPred _
  let s := Finset.univ.filter (fun j : Fin (d / 2) => |⟪rowVec A j, x⟫_ℝ| = matMulInfNorm A x)
  have hne : s.Nonempty := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup'
      (⟨⟨0, hm⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (d / 2))).Nonempty)
      (fun j : Fin (d / 2) => |⟪rowVec A j, x⟫_ℝ|)
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
    have hle : matMulInfNorm A x ≤ |⟪rowVec A j, x⟫_ℝ| := by
      rw [matMulInfNorm_le_iff A x (abs_nonneg _)]
      intro k
      rw [← hj]
      exact Finset.le_sup' (fun i : Fin (d / 2) => |⟪rowVec A i, x⟫_ℝ|) (Finset.mem_univ k)
    exact le_antisymm (abs_inner_rowVec_le_matMulInfNorm A x j) hle
  s.min' hne

/-- First-order oracle tag matching Round 3 of Figure \ref{fig:reduction} (`main.tex:942-946`):
returns `some (A j)` when a row `A j` achieves the maximum in `hardObj`, and `none` (`nil`)
otherwise. -/
def hardOracleTag {d N : ℕ} (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ L : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Option (Fin d → Bool) :=
  if hm : 0 < d / 2 then
    if nemMax V γ x ≤ projTerm A L x then some (A (argmaxRow hm A x)) else none
  else
    none

/-- Every non-`none` value of `hardOracleTag` is a row of `A`. -/
theorem hardOracleTag_rows_mem {d N : ℕ} (A : SignMatrix (d / 2) d)
    (V : Fin N → Fin d → Bool) (γ L : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {r : Fin d → Bool} (hr : hardOracleTag A V γ L x = some r) :
    ∃ i : Fin (d / 2), A i = r := by
  unfold hardOracleTag at hr
  split_ifs at hr with hm hcase
  exact ⟨argmaxRow hm A x, Option.some.inj hr⟩

/-- Subgradient returned by the first-order oracle of `hardObj` (`main.tex:600-610`). -/
def hardSubgrad {d N : ℕ} (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ L : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if hm : 0 < d / 2 then
    if nemMax V γ x ≤ projTerm A L x then
      let r := rowVec A (argmaxRow hm A x)
      if 0 ≤ ⟪r, x⟫_ℝ then (Real.sqrt d)⁻¹ • r else -((Real.sqrt d)⁻¹ • r)
    else if hN : 0 < N then
      (Real.sqrt d * L)⁻¹ • rademacherSphereVec d (V (argmaxNem hN V γ x))
    else
      0
  else
    0

/-- Every Nemirovski term is bounded above by `nemMax`. -/
theorem nemTerm_le_nemMax {d N : ℕ} (V : Fin N → Fin d → Bool) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    nemTerm V γ i x ≤ nemMax V γ x := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  unfold nemMax
  simp only [hN, ↓reduceDIte]
  exact Finset.le_sup' (fun j : Fin N => nemTerm V γ j x) (Finset.mem_univ i)

/-- Characterization of `nemMax V γ x ≤ c` when `0 < N`. -/
theorem nemMax_le_iff {d N : ℕ} (hN : 0 < N) (V : Fin N → Fin d → Bool) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {c : ℝ} :
    nemMax V γ x ≤ c ↔ ∀ i : Fin N, nemTerm V γ i x ≤ c := by
  unfold nemMax
  simp only [hN, ↓reduceDIte]
  constructor
  · intro h i
    exact le_trans (Finset.le_sup' (fun j : Fin N => nemTerm V γ j x) (Finset.mem_univ i)) h
  · intro h
    exact Finset.sup'_le _ _ fun i _ => h i

/-- `argmaxNem` achieves `nemMax`. -/
theorem nemTerm_argmaxNem {d N : ℕ} (hN : 0 < N) (V : Fin N → Fin d → Bool) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    nemTerm V γ (argmaxNem hN V γ x) x = nemMax V γ x := by
  let : DecidablePred (fun i : Fin N => nemTerm V γ i x = nemMax V γ x) := Classical.decPred _
  have hmem : argmaxNem hN V γ x ∈
      Finset.univ.filter (fun i : Fin N => nemTerm V γ i x = nemMax V γ x) :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

/-- `argmaxRow` achieves `matMulInfNorm`. -/
theorem abs_inner_argmaxRow {d : ℕ} (hm : 0 < d / 2) (A : SignMatrix (d / 2) d)
    (x : EuclideanSpace ℝ (Fin d)) :
    |⟪rowVec A (argmaxRow hm A x), x⟫_ℝ| = matMulInfNorm A x := by
  let : DecidablePred (fun j : Fin (d / 2) => |⟪rowVec A j, x⟫_ℝ| = matMulInfNorm A x) :=
    Classical.decPred _
  have hmem : argmaxRow hm A x ∈
      Finset.univ.filter (fun j : Fin (d / 2) => |⟪rowVec A j, x⟫_ℝ| = matMulInfNorm A x) :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

/-- Subgradient soundness: `hardSubgrad A V γ L x` is a global subgradient of `hardObj`
(and hence lies in `subdifferentialOnBall`) whenever `2 ≤ d`, `1 ≤ N`, `0 < L`. -/
theorem hardSubgrad_mem_subdifferentialOnBall {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ : ℝ) {L : ℝ} (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitBall d) :
    hardSubgrad A V γ L x ∈ subdifferentialOnBall (hardObj A V γ L) x := by
  have hm : 0 < d / 2 := by omega
  have hN' : 0 < N := hN
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hscale_pos : 0 < (Real.sqrt d * L)⁻¹ := inv_pos.mpr (mul_pos hsqrt_pos hL)
  rw [mem_subdifferentialOnBall_iff hx]
  intro y _
  unfold hardSubgrad hardObj
  simp only [hm, ↓reduceDIte]
  by_cases hcase : nemMax V γ x ≤ projTerm A L x
  · simp only [hcase, ↓reduceIte]
    by_cases hsign : 0 ≤ ⟪rowVec A (argmaxRow hm A x), x⟫_ℝ
    · simp only [hsign, ↓reduceIte]
      set r := rowVec A (argmaxRow hm A x)
      have hmax_x : max (projTerm A L x) (nemMax V γ x) = L * ⟪r, x⟫_ℝ - 1 := by
        rw [max_eq_left hcase, projTerm, ← abs_inner_argmaxRow hm A x, abs_of_nonneg hsign]
      have hmax_y : L * ⟪r, y⟫_ℝ - 1 ≤ max (projTerm A L y) (nemMax V γ y) := by
        refine le_trans ?_ (le_max_left _ _)
        unfold projTerm
        have h1 : ⟪r, y⟫_ℝ ≤ matMulInfNorm A y :=
          (le_abs_self _).trans (abs_inner_rowVec_le_matMulInfNorm A y _)
        linarith [mul_le_mul_of_nonneg_left h1 hL.le]
      rw [hmax_x]
      have hinner : ⟪y - x, (Real.sqrt d)⁻¹ • r⟫_ℝ =
          (Real.sqrt d * L)⁻¹ * (L * ⟪r, y⟫_ℝ - L * ⟪r, x⟫_ℝ) := by
        rw [inner_smul_right, inner_sub_left, real_inner_comm r y, real_inner_comm r x]
        field_simp [hsqrt_pos.ne', hL.ne']
      rw [hinner]
      have hrew : (Real.sqrt d * L)⁻¹ * (L * ⟪r, x⟫_ℝ - 1) +
          (Real.sqrt d * L)⁻¹ * (L * ⟪r, y⟫_ℝ - L * ⟪r, x⟫_ℝ) =
          (Real.sqrt d * L)⁻¹ * (L * ⟪r, y⟫_ℝ - 1) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hmax_y hscale_pos.le
    · simp only [hsign, ↓reduceIte]
      set r := rowVec A (argmaxRow hm A x)
      have hneg : ⟪r, x⟫_ℝ < 0 := lt_of_not_ge hsign
      have hmax_x : max (projTerm A L x) (nemMax V γ x) = L * (-⟪r, x⟫_ℝ) - 1 := by
        rw [max_eq_left hcase, projTerm, ← abs_inner_argmaxRow hm A x, abs_of_neg hneg]
      have hmax_y : L * (-⟪r, y⟫_ℝ) - 1 ≤ max (projTerm A L y) (nemMax V γ y) := by
        refine le_trans ?_ (le_max_left _ _)
        unfold projTerm
        have h1 : -⟪r, y⟫_ℝ ≤ matMulInfNorm A y :=
          (neg_le_abs _).trans (abs_inner_rowVec_le_matMulInfNorm A y _)
        linarith [mul_le_mul_of_nonneg_left h1 hL.le]
      rw [hmax_x]
      have hinner : ⟪y - x, -((Real.sqrt d)⁻¹ • r)⟫_ℝ =
          (Real.sqrt d * L)⁻¹ * (L * (-⟪r, y⟫_ℝ) - L * (-⟪r, x⟫_ℝ)) := by
        rw [inner_neg_right, inner_smul_right, inner_sub_left, real_inner_comm r y,
          real_inner_comm r x]
        field_simp [hsqrt_pos.ne', hL.ne']; ring
      rw [hinner]
      have hrew : (Real.sqrt d * L)⁻¹ * (L * (-⟪r, x⟫_ℝ) - 1) +
          (Real.sqrt d * L)⁻¹ * (L * (-⟪r, y⟫_ℝ) - L * (-⟪r, x⟫_ℝ)) =
          (Real.sqrt d * L)⁻¹ * (L * (-⟪r, y⟫_ℝ) - 1) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hmax_y hscale_pos.le
  · simp only [hcase, ↓reduceIte, hN', ↓reduceDIte]
    set i := argmaxNem hN' V γ x
    have hmax_x : max (projTerm A L x) (nemMax V γ x) = nemTerm V γ i x := by
      rw [max_eq_right (le_of_not_ge hcase), nemTerm_argmaxNem hN' V γ x]
    have hmax_y : nemTerm V γ i y ≤ max (projTerm A L y) (nemMax V γ y) :=
      (nemTerm_le_nemMax V γ y i).trans (le_max_right _ _)
    rw [hmax_x]
    have hinner : ⟪y - x, (Real.sqrt d * L)⁻¹ • rademacherSphereVec d (V i)⟫_ℝ =
        (Real.sqrt d * L)⁻¹ * (nemTerm V γ i y - nemTerm V γ i x) := by
      rw [inner_smul_right, inner_sub_left, real_inner_comm (rademacherSphereVec d (V i)) y,
        real_inner_comm (rademacherSphereVec d (V i)) x]
      unfold nemTerm
      ring
    rw [hinner]
    have hrew : (Real.sqrt d * L)⁻¹ * nemTerm V γ i x +
        (Real.sqrt d * L)⁻¹ * (nemTerm V γ i y - nemTerm V γ i x) =
        (Real.sqrt d * L)⁻¹ * nemTerm V γ i y := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hmax_y hscale_pos.le

/-- `hardObj` is convex on `unitBall d`. -/
theorem hardObj_convexOn {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ : ℝ) {L : ℝ} (hL : 0 < L) :
    ConvexOn ℝ (unitBall d) (hardObj A V γ L) := by
  refine ⟨convex_closedBall 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  set z := a • x + b • y
  have hz : z ∈ unitBall d := convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 hx hy ha hb hab
  have hg := (mem_subdifferentialOnBall_iff hz).mp
    (hardSubgrad_mem_subdifferentialOnBall hd hN A V γ hL hz)
  have hx' := hg x hx
  have hy' := hg y hy
  have hcomb : a * (hardObj A V γ L z + ⟪x - z, hardSubgrad A V γ L z⟫_ℝ) +
      b * (hardObj A V γ L z + ⟪y - z, hardSubgrad A V γ L z⟫_ℝ) ≤
      a * hardObj A V γ L x + b * hardObj A V γ L y :=
    add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
  have hlin : a * ⟪x - z, hardSubgrad A V γ L z⟫_ℝ + b * ⟪y - z, hardSubgrad A V γ L z⟫_ℝ = 0 := by
    have hzero : a • (x - z) + b • (y - z) = 0 := by
      have hmod : a • (x - (a • x + b • y)) + b • (y - (a • x + b • y)) =
          (1 - (a + b)) • (a • x + b • y) := by module
      simp only [z]
      rw [hmod, hab, sub_self, zero_smul]
    calc
      a * ⟪x - z, hardSubgrad A V γ L z⟫_ℝ + b * ⟪y - z, hardSubgrad A V γ L z⟫_ℝ
          = ⟪a • (x - z) + b • (y - z), hardSubgrad A V γ L z⟫_ℝ := by
            rw [inner_add_left, inner_smul_left, inner_smul_left]
            simp
      _ = 0 := by rw [hzero, inner_zero_left]
  have hlhs : a * (hardObj A V γ L z + ⟪x - z, hardSubgrad A V γ L z⟫_ℝ) +
      b * (hardObj A V γ L z + ⟪y - z, hardSubgrad A V γ L z⟫_ℝ) = hardObj A V γ L z := by
    have : a * (hardObj A V γ L z + ⟪x - z, hardSubgrad A V γ L z⟫_ℝ) +
        b * (hardObj A V γ L z + ⟪y - z, hardSubgrad A V γ L z⟫_ℝ) =
        (a + b) * hardObj A V γ L z +
          (a * ⟪x - z, hardSubgrad A V γ L z⟫_ℝ + b * ⟪y - z, hardSubgrad A V γ L z⟫_ℝ) := by ring
    rw [this, hab, one_mul, hlin, add_zero]
  simpa only [smul_eq_mul] using hlhs ▸ hcomb

/-- Every subgradient returned by `hardSubgrad` has norm at most `1` whenever `2 ≤ d` and
`1 ≤ L`. -/
theorem norm_hardSubgrad_le_one {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ : ℝ) {L : ℝ} (hL : 1 ≤ L)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖hardSubgrad A V γ L x‖ ≤ 1 := by
  have hm : 0 < d / 2 := by omega
  have hN' : 0 < N := hN
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsqrt_ge : 1 ≤ Real.sqrt d := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    simpa using Real.sqrt_le_sqrt hd1
  unfold hardSubgrad
  simp only [hm, ↓reduceDIte]
  by_cases hcase : nemMax V γ x ≤ projTerm A L x
  · simp only [hcase, ↓reduceIte]
    split_ifs
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hsqrt_pos.le, norm_rowVec,
        inv_mul_cancel₀ hsqrt_pos.ne']
    · rw [norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg hsqrt_pos.le, norm_rowVec,
        inv_mul_cancel₀ hsqrt_pos.ne']
  · simp only [hcase, ↓reduceIte, hN', ↓reduceDIte]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (mul_nonneg hsqrt_pos.le (by linarith)),
      norm_rademacherSphereVec (by omega), mul_one]
    exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hsqrt_ge hL)

/-- `hardObj` is `1`-Lipschitz on `unitBall d` (`2 ≤ d`, `1 ≤ N`, `1 ≤ L`). -/
theorem hardObj_lipschitzOn {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ : ℝ) {L : ℝ} (hL : 1 ≤ L) :
    LipschitzOnWith 1 (hardObj A V γ L) (unitBall d) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have h1 := (mem_subdifferentialOnBall_iff hx).mp
    (hardSubgrad_mem_subdifferentialOnBall hd hN A V γ hL0 hx) y hy
  have h2 := (mem_subdifferentialOnBall_iff hy).mp
    (hardSubgrad_mem_subdifferentialOnBall hd hN A V γ hL0 hy) x hx
  have hgx : ‖hardSubgrad A V γ L x‖ ≤ 1 := norm_hardSubgrad_le_one hd hN A V γ hL x
  have hgy : ‖hardSubgrad A V γ L y‖ ≤ 1 := norm_hardSubgrad_le_one hd hN A V γ hL y
  have hcs1 : |⟪y - x, hardSubgrad A V γ L x⟫_ℝ| ≤ dist x y := by
    calc
      |⟪y - x, hardSubgrad A V γ L x⟫_ℝ|
          ≤ ‖y - x‖ * ‖hardSubgrad A V γ L x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖y - x‖ * 1 := mul_le_mul_of_nonneg_left hgx (norm_nonneg _)
      _ = dist x y := by rw [mul_one, dist_comm, dist_eq_norm]
  have hcs2 : |⟪x - y, hardSubgrad A V γ L y⟫_ℝ| ≤ dist x y := by
    calc
      |⟪x - y, hardSubgrad A V γ L y⟫_ℝ|
          ≤ ‖x - y‖ * ‖hardSubgrad A V γ L y‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x - y‖ * 1 := mul_le_mul_of_nonneg_left hgy (norm_nonneg _)
      _ = dist x y := by rw [mul_one, dist_eq_norm]
  rw [abs_le]
  constructor
  · linarith [(abs_le.mp hcs2).1]
  · linarith [(abs_le.mp hcs1).1]

/-- Bundled valid first-order convex optimization instance for `(A, V, γ, L)`. -/
def hardInstance {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ : ℝ) {L : ℝ} (hL : 1 ≤ L) :
    ValidFirstOrderInstance d where
  obj := hardObj A V γ L
  subgrad := hardSubgrad A V γ L
  convexOn_ball := hardObj_convexOn hd hN A V γ (lt_of_lt_of_le zero_lt_one hL)
  lipschitzOn_ball := hardObj_lipschitzOn hd hN A V γ hL
  subgrad_mem := fun _ hx =>
    hardSubgrad_mem_subdifferentialOnBall hd hN A V γ (lt_of_lt_of_le zero_lt_one hL) hx

/-- Objective projection of `hardInstance`. -/
@[simp]
theorem hardInstance_obj {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ : ℝ) {L : ℝ} (hL : 1 ≤ L) :
    (hardInstance hd hN A V γ hL).obj = hardObj A V γ L := by
  rfl

/-- Subgradient projection of `hardInstance`. -/
@[simp]
theorem hardInstance_subgrad {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ : ℝ) {L : ℝ} (hL : 1 ≤ L) :
    (hardInstance hd hN A V γ hL).subgrad = hardSubgrad A V γ L := by
  rfl

/-- Key threshold equivalence used by Bob in Figure \ref{fig:reduction} (`main.tex:968`):
for any `x ∈ unitBall d`, `hardObj A V γ L x ≤ 1 / (√d * L)` iff `‖A x‖_∞ ≤ 2 / L`. -/
theorem hardObj_le_inv_iff_matMulInfNorm_le {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) {γ L : ℝ} (hγ : 0 < γ) (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitBall d) :
    hardObj A V γ L x ≤ (Real.sqrt d * L)⁻¹ ↔ matMulInfNorm A x ≤ 2 / L := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hscale_pos : 0 < (Real.sqrt d * L)⁻¹ := inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr hd_pos) hL)
  have hnorm_x : ‖x‖ ≤ 1 := mem_unitBall_iff.mp hx
  have hnem_le_one : nemMax V γ x ≤ 1 := by
    rw [nemMax_le_iff hN]
    intro i
    unfold nemTerm
    have hcs : ⟪rademacherSphereVec d (V i), x⟫_ℝ ≤ 1 := by
      calc
        ⟪rademacherSphereVec d (V i), x⟫_ℝ
            ≤ |⟪rademacherSphereVec d (V i), x⟫_ℝ| := le_abs_self _
        _ ≤ ‖rademacherSphereVec d (V i)‖ * ‖x‖ := abs_real_inner_le_norm _ _
        _ = 1 * ‖x‖ := by rw [norm_rademacherSphereVec (by omega)]
        _ ≤ 1 := by linarith
    have hi_pos : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) * γ := by positivity
    linarith
  unfold hardObj
  conv_rhs => rw [le_div_iff₀' hL]
  constructor
  · intro h
    have hmax : max (projTerm A L x) (nemMax V γ x) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h (mul_pos (Real.sqrt_pos.mpr hd_pos) hL).le
      rwa [← mul_assoc, mul_inv_cancel₀ (mul_pos (Real.sqrt_pos.mpr hd_pos) hL).ne', one_mul] at
        this
    have hproj : projTerm A L x ≤ 1 := le_trans (le_max_left _ _) hmax
    unfold projTerm at hproj
    linarith
  · intro h
    have hmax : max (projTerm A L x) (nemMax V γ x) ≤ 1 :=
      max_le (by unfold projTerm; linarith) hnem_le_one
    have := mul_le_mul_of_nonneg_left hmax hscale_pos.le
    simpa only [mul_one] using this

/-- Reconstruction identities for Bob's simulation (`main.tex:960-967`): from `hardOracleTag`
alone (without knowing `A`), Bob recovers the exact `(hardObj, hardSubgrad)` pair. -/
theorem hardObj_hardSubgrad_of_tag {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ L : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∀ r : Fin d → Bool, hardOracleTag A V γ L x = some r →
      hardObj A V γ L x =
        (Real.sqrt d * L)⁻¹ * (L * |⟪rademacherEuclideanVec (Fin d) r, x⟫_ℝ| - 1) ∧
      hardSubgrad A V γ L x =
        if 0 ≤ ⟪rademacherEuclideanVec (Fin d) r, x⟫_ℝ then
          (Real.sqrt d)⁻¹ • rademacherEuclideanVec (Fin d) r
        else
          -((Real.sqrt d)⁻¹ • rademacherEuclideanVec (Fin d) r)) ∧
    (hardOracleTag A V γ L x = none →
      hardObj A V γ L x = (Real.sqrt d * L)⁻¹ * nemMax V γ x ∧
      hardSubgrad A V γ L x =
        (Real.sqrt d * L)⁻¹ • rademacherSphereVec d (V (argmaxNem hN V γ x))) := by
  have hm : 0 < d / 2 := by omega
  have hN' : 0 < N := hN
  constructor
  · intro r hr
    unfold hardOracleTag at hr
    simp only [hm, ↓reduceDIte] at hr
    by_cases hcase : nemMax V γ x ≤ projTerm A L x
    · simp only [hcase, ↓reduceIte] at hr
      have hr_eq : A (argmaxRow hm A x) = r := Option.some.inj hr
      have habs : |⟪rademacherEuclideanVec (Fin d) r, x⟫_ℝ| = matMulInfNorm A x := by
        rw [← hr_eq, ← rowVec_eq_rademacher]
        exact abs_inner_argmaxRow hm A x
      constructor
      · unfold hardObj
        rw [max_eq_left hcase]
        unfold projTerm
        rw [habs]
      · unfold hardSubgrad
        simp only [hm, ↓reduceDIte, hcase, ↓reduceIte]
        simp only [rowVec_eq_rademacher, hr_eq]
    · simp only [hcase, ↓reduceIte] at hr
      cases hr
  · intro hnone
    unfold hardOracleTag at hnone
    simp only [hm, ↓reduceDIte] at hnone
    by_cases hcase : nemMax V γ x ≤ projTerm A L x
    · simp only [hcase, ↓reduceIte] at hnone
      cases hnone
    · constructor
      · unfold hardObj
        rw [max_eq_right (le_of_not_ge hcase)]
      · unfold hardSubgrad
        simp only [hm, ↓reduceDIte, hcase, ↓reduceIte, hN']

/-! ### 2. Correlation Time and Claim 3.3 (No Subgradient Before Correlation Time) -/

/-- Predicate asserting that query `t : Fin T` satisfies both correlation-time conditions for
vector `i : Fin N`: `‖A x_t‖_∞ ≤ 2 / L` and `|⟨x_t, v_i⟩| ≥ γ / 4`. -/
def IsCorrRound {d S T N : ℕ} (alg : DetConvexOptAlg d S T)
    (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ L : ℝ)
    (i : Fin N) (t : Fin T) : Prop :=
  let x := alg.queryAt (hardObj A V γ L) (hardSubgrad A V γ L) t
  matMulInfNorm A x ≤ 2 / L ∧ γ / 4 ≤ |⟪rademacherSphereVec d (V i), x⟫_ℝ|

/-- Characterization of `IsCorrRound`. -/
theorem isCorrRound_iff {d S T N : ℕ} (alg : DetConvexOptAlg d S T)
    (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ L : ℝ)
    (i : Fin N) (t : Fin T) :
    IsCorrRound alg A V γ L i t ↔
      matMulInfNorm A (alg.queryAt (hardObj A V γ L) (hardSubgrad A V γ L) t) ≤ 2 / L ∧
        γ / 4 ≤ |⟪rademacherSphereVec d (V i),
          alg.queryAt (hardObj A V γ L) (hardSubgrad A V γ L) t⟫_ℝ| := by
  rfl

/-- The correlation time $t_i \in \{0, \dots, T-1\} \cup \{\infty\}$ (Definition
\ref{def:corrtime}, `main.tex:636-644`): the first round `t : Fin T` (0-indexed) at which
`IsCorrRound` holds, or `⊤` (`∞`) if no such round occurs. -/
def corrTime {d S T N : ℕ} (alg : DetConvexOptAlg d S T)
    (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ L : ℝ) (i : Fin N) : WithTop ℕ :=
  let _ : DecidablePred (IsCorrRound alg A V γ L i) := Classical.decPred _
  let s := Finset.univ.filter (IsCorrRound alg A V γ L i)
  if h : s.Nonempty then ((s.min' h).1 : WithTop ℕ) else ⊤

/-- `corrTime` is `⊤` iff no round satisfies `IsCorrRound`. -/
theorem corrTime_eq_top_iff {d S T N : ℕ} (alg : DetConvexOptAlg d S T)
    (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ L : ℝ) (i : Fin N) :
    corrTime alg A V γ L i = ⊤ ↔ ∀ t : Fin T, ¬ IsCorrRound alg A V γ L i t := by
  classical
  unfold corrTime
  dsimp only
  split_ifs with h
  · constructor
    · intro heq; exact (WithTop.coe_ne_top heq).elim
    · intro hno
      obtain ⟨t, ht⟩ := h
      exact (hno t (Finset.mem_filter.mp ht).2).elim
  · constructor
    · intro _ t ht
      exact h ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
    · intro _; rfl

/-- If `IsCorrRound` holds at round `t`, then `corrTime ≤ t.1`. -/
theorem corrTime_le_of_isCorrRound {d S T N : ℕ} (alg : DetConvexOptAlg d S T)
    (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ L : ℝ) (i : Fin N)
    {t : Fin T} (ht : IsCorrRound alg A V γ L i t) :
    corrTime alg A V γ L i ≤ (t.1 : WithTop ℕ) := by
  classical
  unfold corrTime
  dsimp only
  have hne : (Finset.univ.filter (IsCorrRound alg A V γ L i)).Nonempty :=
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  simp only [hne, ↓reduceDIte]
  exact WithTop.coe_le_coe.mpr
    (Finset.min'_le _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩))

/-- If `corrTime = (k : ℕ)`, then `k < T`, `IsCorrRound` holds at `⟨k, _⟩`, and it fails at
every earlier round. -/
theorem isCorrRound_of_corrTime_eq {d S T N : ℕ} (alg : DetConvexOptAlg d S T)
    (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ L : ℝ) (i : Fin N)
    {k : ℕ} (hk : corrTime alg A V γ L i = (k : WithTop ℕ)) :
    ∃ hlt : k < T, IsCorrRound alg A V γ L i ⟨k, hlt⟩ ∧
      ∀ t : Fin T, t.1 < k → ¬ IsCorrRound alg A V γ L i t := by
  classical
  unfold corrTime at hk
  dsimp only at hk
  split_ifs at hk with hne
  · set m := (Finset.univ.filter (IsCorrRound alg A V γ L i)).min' hne
    have hmk : m.1 = k := WithTop.coe_eq_coe.mp hk
    have hm_mem : IsCorrRound alg A V γ L i m := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hlt : k < T := hmk ▸ m.2
    refine ⟨hlt, ?_, ?_⟩
    · have : (⟨k, hlt⟩ : Fin T) = m := Fin.ext hmk.symm
      rwa [this]
    · intro t ht hcorr
      have hle := Finset.min'_le _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hcorr⟩)
      have : m.1 ≤ t.1 := hle
      omega
  · exact (WithTop.top_ne_coe hk).elim

/-- Any round `t` strictly before `corrTime` fails `IsCorrRound`. -/
theorem not_isCorrRound_of_lt_corrTime {d S T N : ℕ} (alg : DetConvexOptAlg d S T)
    (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ L : ℝ) (i : Fin N)
    {t : Fin T} (hlt : (t.1 : WithTop ℕ) < corrTime alg A V γ L i) :
    ¬ IsCorrRound alg A V γ L i t := by
  intro hc
  exact not_le_of_gt hlt (corrTime_le_of_isCorrRound alg A V γ L i hc)

/-- Reduced Nemirovski maximum omitting a single index `skip : Fin N`. -/
def nemMaxWithout {d N : ℕ} (V : Fin N → Fin d → Bool) (γ : ℝ) (skip : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : (Finset.univ.erase skip).Nonempty then
    (Finset.univ.erase skip).sup' h (fun i : Fin N => nemTerm V γ i x)
  else
    0

/-- Reduced hard objective omitting the `skip`-th Nemirovski vector (used for the clean
independence coupling in Lemma \ref{lem:first-time} and Section 3 reduction). -/
def hardObjWithout {d N : ℕ} (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ L : ℝ)
    (skip : Fin N) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.sqrt d * L)⁻¹ * max (projTerm A L x) (nemMaxWithout V γ skip x)

/-- Reduced first-order oracle omitting the `skip`-th Nemirovski vector. -/
def hardSubgradWithout {d N : ℕ} (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) (γ L : ℝ)
    (skip : Fin N) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let _ : DecidablePred (fun i : Fin N => nemTerm V γ i x = nemMaxWithout V γ skip x) :=
    Classical.decPred _
  if hm : 0 < d / 2 then
    if nemMaxWithout V γ skip x ≤ projTerm A L x then
      let r := rowVec A (argmaxRow hm A x)
      if 0 ≤ ⟪r, x⟫_ℝ then (Real.sqrt d)⁻¹ • r else -((Real.sqrt d)⁻¹ • r)
    else if hne : (Finset.univ.erase skip).Nonempty then
      let s := (Finset.univ.erase skip).filter
        (fun i : Fin N => nemTerm V γ i x = nemMaxWithout V γ skip x)
      have hs : s.Nonempty := by
        obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_sup' hne (fun i => nemTerm V γ i x)
        exact ⟨i, Finset.mem_filter.mpr ⟨hi_mem, by unfold nemMaxWithout; simp [hne, hi_eq]⟩⟩
      (Real.sqrt d * L)⁻¹ • rademacherSphereVec d (V (s.min' hs))
    else
      0
  else
    0

/-- **Claim \ref{claim:hehe} (`main.tex:679-698`)**: if a query `x ∈ unitBall d` fails
`IsCorrRound` for both `i` and `i + 1`, then the `(i + 1)`-th Nemirovski term is strictly
smaller than the maximum of the remaining terms, so the oracle neither returns
`v_{i+1} / (√d L)` nor depends on `v_{i+1}` at `x`. -/
theorem no_subgradient_before_corrTime {d N : ℕ} (hd : 2 ≤ d)
    (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool) {γ L : ℝ} (hγ : 0 < γ) (hL : 0 < L)
    (i : Fin N) (hi : i.1 + 1 < N) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitBall d)
    (hni : ¬ (matMulInfNorm A x ≤ 2 / L ∧ γ / 4 ≤ |⟪rademacherSphereVec d (V i), x⟫_ℝ|))
    (hni1 : ¬ (matMulInfNorm A x ≤ 2 / L ∧
      γ / 4 ≤ |⟪rademacherSphereVec d (V ⟨i.1 + 1, hi⟩), x⟫_ℝ|)) :
    let i₁ : Fin N := ⟨i.1 + 1, hi⟩
    nemTerm V γ i₁ x < max (projTerm A L x) (nemMaxWithout V γ i₁ x) ∧
    hardObj A V γ L x = hardObjWithout A V γ L i₁ x ∧
    hardSubgrad A V γ L x = hardSubgradWithout A V γ L i₁ x := by
  classical
  intro i₁
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  have hm : 0 < d / 2 := by omega
  have hi_ne : i ≠ i₁ := fun h => by have := congrArg Fin.val h; simp [i₁] at this
  have hi_mem : i ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i⟩
  have hne : (Finset.univ.erase i₁).Nonempty := ⟨i, hi_mem⟩
  have hnorm_x : ‖x‖ ≤ 1 := mem_unitBall_iff.mp hx
  have hstrict : nemTerm V γ i₁ x < max (projTerm A L x) (nemMaxWithout V γ i₁ x) := by
    by_cases hproj : matMulInfNorm A x ≤ 2 / L
    · have h1 : |⟪rademacherSphereVec d (V i), x⟫_ℝ| < γ / 4 :=
        lt_of_not_ge fun h => hni ⟨hproj, h⟩
      have h2 : |⟪rademacherSphereVec d (V i₁), x⟫_ℝ| < γ / 4 :=
        lt_of_not_ge fun h => hni1 ⟨hproj, h⟩
      have hlt_i : nemTerm V γ i₁ x < nemTerm V γ i x := by
        unfold nemTerm
        have hstep : (((i₁.1 + 1 : ℕ) : ℝ) * γ) = (((i.1 + 1 : ℕ) : ℝ) * γ) + γ := by
          simp only [i₁]; push_cast; ring
        rw [hstep]
        linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).2]
      have hle_without : nemTerm V γ i x ≤ nemMaxWithout V γ i₁ x := by
        unfold nemMaxWithout
        simp only [hne, ↓reduceDIte]
        exact Finset.le_sup' (fun j : Fin N => nemTerm V γ j x) hi_mem
      exact lt_of_lt_of_le hlt_i (hle_without.trans (le_max_right _ _))
    · push Not at hproj
      have hproj_gt : 1 < projTerm A L x := by
        unfold projTerm
        have := (div_lt_iff₀' hL).mp hproj
        linarith
      have hnem_lt : nemTerm V γ i₁ x < 1 := by
        unfold nemTerm
        have hcs : ⟪rademacherSphereVec d (V i₁), x⟫_ℝ ≤ 1 := by
          calc
            ⟪rademacherSphereVec d (V i₁), x⟫_ℝ
                ≤ |⟪rademacherSphereVec d (V i₁), x⟫_ℝ| := le_abs_self _
            _ ≤ ‖rademacherSphereVec d (V i₁)‖ * ‖x‖ := abs_real_inner_le_norm _ _
            _ = 1 * ‖x‖ := by rw [norm_rademacherSphereVec (by omega)]
            _ ≤ 1 := by linarith
        have hpos : (0 : ℝ) < ((i₁.1 + 1 : ℕ) : ℝ) * γ := by positivity
        linarith
      exact (hnem_lt.trans hproj_gt).trans_le (le_max_left _ _)
  have hnem_eq_max : nemMax V γ x = max (nemTerm V γ i₁ x) (nemMaxWithout V γ i₁ x) := by
    apply le_antisymm
    · rw [nemMax_le_iff hN]
      intro j
      by_cases hj : j = i₁
      · subst hj; exact le_max_left _ _
      · refine le_trans ?_ (le_max_right _ _)
        unfold nemMaxWithout
        simp only [hne, ↓reduceDIte]
        exact Finset.le_sup' (fun k : Fin N => nemTerm V γ k x)
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    · refine max_le (nemTerm_le_nemMax V γ x i₁) ?_
      unfold nemMaxWithout
      simp only [hne, ↓reduceDIte]
      exact Finset.sup'_le _ _ fun j _ => nemTerm_le_nemMax V γ x j
  have hmax_eq : max (projTerm A L x) (nemMax V γ x) =
      max (projTerm A L x) (nemMaxWithout V γ i₁ x) := by
    rw [hnem_eq_max]
    apply le_antisymm
    · exact max_le (le_max_left _ _) (max_le hstrict.le (le_max_right _ _))
    · exact max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨hstrict, ?_, ?_⟩
  · unfold hardObj hardObjWithout
    rw [hmax_eq]
  · unfold hardSubgrad hardSubgradWithout
    simp only [hm, ↓reduceDIte]
    have hiff : nemMax V γ x ≤ projTerm A L x ↔ nemMaxWithout V γ i₁ x ≤ projTerm A L x := by
      rw [hnem_eq_max, max_le_iff]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      exact hstrict.le.trans (max_le le_rfl h)
    by_cases hcase : nemMaxWithout V γ i₁ x ≤ projTerm A L x
    · simp only [hiff.mpr hcase, hcase, ↓reduceIte]
    · have hcase' : ¬ nemMax V γ x ≤ projTerm A L x := fun h => hcase (hiff.mp h)
      simp only [hcase', hcase, ↓reduceIte, hN, hne, ↓reduceDIte]
      have hnem_lt : nemTerm V γ i₁ x < nemMaxWithout V γ i₁ x := by
        have hlt_p : projTerm A L x < nemMaxWithout V γ i₁ x := lt_of_not_ge hcase
        simpa only [max_eq_right hlt_p.le] using hstrict
      have hnem_eq : nemMax V γ x = nemMaxWithout V γ i₁ x := by
        rw [hnem_eq_max, max_eq_right hnem_lt.le]
      congr 3
      unfold argmaxNem
      have hs_eq : (Finset.univ.filter fun j : Fin N => nemTerm V γ j x = nemMax V γ x) =
          (Finset.univ.erase i₁).filter
            (fun j : Fin N => nemTerm V γ j x = nemMaxWithout V γ i₁ x) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
          hnem_eq]
        refine ⟨fun hj => ⟨?_, hj⟩, fun hj => hj.2⟩
        rintro rfl
        linarith
      have hmin_eq : ∀ {s₁ s₂ : Finset (Fin N)} (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty),
          s₁ = s₂ → s₁.min' h₁ = s₂.min' h₂ := by
        intro s₁ s₂ _ _ h; subst h; rfl
      exact hmin_eq _ _ hs_eq

/-- `hardObjWithout` and `hardSubgradWithout` do not depend on `V skip`. -/
theorem hardObjWithout_congr {d N : ℕ} (A : SignMatrix (d / 2) d)
    {V₁ V₂ : Fin N → Fin d → Bool} (γ L : ℝ) (skip : Fin N)
    (hagree : ∀ j : Fin N, j ≠ skip → V₁ j = V₂ j) (x : EuclideanSpace ℝ (Fin d)) :
    hardObjWithout A V₁ γ L skip x = hardObjWithout A V₂ γ L skip x ∧
    hardSubgradWithout A V₁ γ L skip x = hardSubgradWithout A V₂ γ L skip x := by
  classical
  have hterm : ∀ j ∈ Finset.univ.erase skip, nemTerm V₁ γ j x = nemTerm V₂ γ j x := by
    intro j hj
    unfold nemTerm
    rw [hagree j (Finset.mem_erase.mp hj).1]
  have hmax : nemMaxWithout V₁ γ skip x = nemMaxWithout V₂ γ skip x := by
    unfold nemMaxWithout
    split_ifs with hne
    · exact Finset.sup'_congr hne rfl fun j hj => hterm j hj
    · rfl
  constructor
  · unfold hardObjWithout; rw [hmax]
  · unfold hardSubgradWithout
    by_cases hm : 0 < d / 2
    · simp only [hm, ↓reduceDIte]
      by_cases hcase : nemMaxWithout V₁ γ skip x ≤ projTerm A L x
      · have hcase2 : nemMaxWithout V₂ γ skip x ≤ projTerm A L x := hmax ▸ hcase
        simp only [hcase, hcase2, ↓reduceIte]
      · have hcase2 : ¬ nemMaxWithout V₂ γ skip x ≤ projTerm A L x := fun h => hcase (hmax ▸ h)
        simp only [hcase, hcase2, ↓reduceIte]
        by_cases hne : (Finset.univ.erase skip).Nonempty
        · simp only [hne, ↓reduceDIte]
          have hs_eq : ((Finset.univ.erase skip).filter
              fun j : Fin N => nemTerm V₁ γ j x = nemMaxWithout V₁ γ skip x) =
              ((Finset.univ.erase skip).filter
                fun j : Fin N => nemTerm V₂ γ j x = nemMaxWithout V₂ γ skip x) := by
            ext j
            simp only [Finset.mem_filter, hmax]
            exact ⟨fun ⟨hj, heq⟩ => ⟨hj, (hterm j hj) ▸ heq⟩,
              fun ⟨hj, heq⟩ => ⟨hj, (hterm j hj).symm ▸ heq⟩⟩
          have hmin_eq : ∀ {s₁ s₂ : Finset (Fin N)} (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty),
              s₁ = s₂ → s₁.min' h₁ = s₂.min' h₂ := by
            intro s₁ s₂ _ _ h; subst h; rfl
          set s₁ := (Finset.univ.erase skip).filter
            (fun j : Fin N => nemTerm V₁ γ j x = nemMaxWithout V₁ γ skip x)
          have hs₁ : s₁.Nonempty := by
            obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_sup' hne (fun i => nemTerm V₁ γ i x)
            exact ⟨i, Finset.mem_filter.mpr ⟨hi_mem, by unfold nemMaxWithout; simp [hne, hi_eq]⟩⟩
          have hne_skip : s₁.min' hs₁ ≠ skip :=
            (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.min'_mem s₁ hs₁)).1).1
          congr 2
          rw [hagree _ hne_skip]
          congr 1
          exact hmin_eq hs₁ _ hs_eq
        · simp only [hne, ↓reduceDIte]
    · simp only [hm, ↓reduceDIte]

end Papers.arxiv_2306_12534
