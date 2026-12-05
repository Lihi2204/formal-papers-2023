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

public import Papers.arxiv_2302_07809.Linear1D

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# `(P^1-P^2)` Saddle-Point Least Squares Discretization (`arXiv:2302.07809`)

Formalization of Subsection 4.2 (`\ref{sec:MMD}`) of
`NotesArxivFE4CD-V2.tex`, covering:

1. Continuous SPLS system `\eqref{SPLS4model2}` equivalence with `\eqref{VF1d}` and well-posedness.
2. Discrete `(P^1-P^2)` SPLS system `\eqref{SPLS4model-h}` inf–sup stability (`m_h ≥ ε`), unique
   solvability, and two-sided SPLS error estimates.
3. Orthogonal cell-bubble properties (`inner_bubbleH01_*`, `intervalIntegral_bubbleFun`,
   `inner_hatBasisH01_bubbleH01`) and cellwise `P^1` slopes (`p1CellSlope`).
4. Reduced (`ε = 0`) `(P^1-P^2)` SPLS discrete inf–sup stability (`m_h ≥ h / (2 √3)`), unique
   solvability of `\eqref{SPLS4model-h-R}`, and two-sided error bounds.

## Source correspondence

`NotesArxivFE4CD-V2.tex` (`arXiv:2302.07809`), Subsection 4.2
(`\eqref{SPLS4model2}`–`\eqref{SPLS4model-h-R}`, lines 751–795).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_07809

open MeasureTheory Set Matrix
open scoped ENNReal InnerProductSpace RealInnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

local instance instIsFiniteMeasureIoo01SPLS1D :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

private lemma integral_on_meshCell_spls {n : ℕ} (hn : 1 ≤ n) (m : Fin n) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo (meshNode n m.1) (meshNode n (m.1 + 1)))] g) :
    (∫ x in meshNode n m.1..meshNode n (m.1 + 1), f x) =
      ∫ x in meshNode n m.1..meshNode n (m.1 + 1), g x := by
  have hle := (meshNode_lt_succ hn m.1).le
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

private lemma intervalIntegrable_unitIntervalL2_mul_spls (g₁ g₂ : UnitIntervalL2) :
    IntervalIntegrable (fun x ↦ (g₁ : ℝ → ℝ) x * (g₂ : ℝ → ℝ) x) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    ((Lp.memLp g₁).integrable_mul (Lp.memLp g₂))

private lemma intervalIntegrable_unitIntervalL2_mul_h01Rep_spls (g : UnitIntervalL2) (v : H01) :
    IntervalIntegrable (fun x ↦ (g : ℝ → ℝ) x * h01Rep v x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine (integrable_congr ?_).mp ((Lp.memLp g).integrable_mul (Lp.memLp (h01ValueL v)))
  filter_upwards [h01ValueL_ae_eq_h01Rep v] with x hx; rw [Pi.mul_apply, hx]

/-! ### 1. Continuous and `(P^1-P^2)` Discrete SPLS for `0 < ε` -/

/-- Continuity bound `|(u', v)| ≤ (1 / π) * ‖v‖ * ‖u‖` for `convectionForm`. -/
theorem abs_convectionForm_le (v u : H01) :
    |convectionForm v u| ≤ (1 / Real.pi) * ‖v‖ * ‖u‖ := by
  rw [convectionForm_apply, h01DerivL_apply]
  calc |⟪(u : UnitIntervalL2), h01ValueL v⟫_ℝ|
      ≤ ‖(u : UnitIntervalL2)‖ * ‖h01ValueL v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * ((1 / Real.pi) * ‖v‖) := by
        rw [Submodule.norm_coe]
        exact mul_le_mul_of_nonneg_left (poincare_h01ValueL_le v) (norm_nonneg u)
    _ = (1 / Real.pi) * ‖v‖ * ‖u‖ := by ring

/-- Equivalence of the continuous SPLS system `\eqref{SPLS4model2}` with `w = 0` and
`IsVariational1D ε f u` for `0 < ε`. -/
theorem spls1D_iff_isVariational1D {ε : ℝ} (hε : 0 < ε) (f : UnitIntervalL2) (w u : H01) :
    ((∀ v : H01, h01InnerForm w v + convDiffForm ε v u = l2Forcing f v) ∧
        (∀ q : H01, convDiffForm ε w q = 0)) ↔
      w = 0 ∧ IsVariational1D ε f u := by
  rw [isVariational1D_def]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_,
    fun ⟨hw, hu⟩ ↦ ⟨fun v ↦ by simp [hw, hu v], fun q ↦ by simp [hw]⟩⟩
  have hww := h2 w; rw [convDiffForm_self] at hww
  have hw0 : w = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hww).resolve_left hε.ne'))
  refine ⟨hw0, fun v ↦ ?_⟩
  have hv := h1 v; rwa [hw0, map_zero, zero_apply, zero_add] at hv

/-- Well-posedness of the continuous SPLS formulation `\eqref{SPLS4model2}` for `0 < ε`. -/
theorem existsUnique_spls_1d {ε : ℝ} (hε : 0 < ε) (f : UnitIntervalL2) :
    ∃! wu : H01 × H01,
      (∀ v : H01, h01InnerForm wu.1 v + convDiffForm ε v wu.2 = l2Forcing f v) ∧
        (∀ q : H01, convDiffForm ε wu.1 q = 0) := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_isVariational1D hε f
  refine ⟨(0, u), (spls1D_iff_isVariational1D hε f 0 u).mpr ⟨rfl, hu⟩, fun ⟨w, u'⟩ hw ↦ ?_⟩
  obtain ⟨rfl, hu'⟩ := (spls1D_iff_isVariational1D hε f w u').mp hw
  exact Prod.ext rfl (huniq u' hu')

/-- Discrete inf–sup stability with constant `ε` on `(p2Subspace n, p1Subspace n)` for
`convDiffForm ε` (`0 < ε`). -/
theorem convDiff_p1_p2_satisfiesInfSupWith (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ((convDiffForm ε).bilinearComp (p2Subspace n).subtypeL
      (p1Subspace n).subtypeL).flip.SatisfiesInfSupWith ε := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨hε, fun q_h ↦ ?_⟩
  let B :=
    ((convDiffForm ε).bilinearComp (p2Subspace n).subtypeL (p1Subspace n).subtypeL).flip
  let v_h : p2Subspace n := ⟨q_h.1, p1Subspace_le_p2Subspace n q_h.2⟩
  have hv_norm : ‖v_h‖ = ‖q_h‖ := by simp [v_h]
  by_cases hq0 : ‖q_h‖ = 0
  · rw [hq0, mul_zero]; exact norm_nonneg _
  · have hmul : ε * ‖q_h‖ * ‖q_h‖ ≤ ‖B q_h‖ * ‖q_h‖ := calc
      ε * ‖q_h‖ * ‖q_h‖ = convDiffForm ε v_h.1 q_h.1 := by
        change _ = convDiffForm ε q_h.1 q_h.1
        rw [convDiffForm_self, Submodule.norm_coe, mul_assoc, ← sq]
      _ ≤ |B q_h v_h| := le_abs_self _
      _ ≤ ‖B q_h‖ * ‖v_h‖ := by simpa [Real.norm_eq_abs] using (B q_h).le_opNorm v_h
      _ = ‖B q_h‖ * ‖q_h‖ := by rw [hv_norm]
    exact le_of_mul_le_mul_right hmul (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq0))

/-- Well-posedness of the discrete `(P^1-P^2)` SPLS system `\eqref{SPLS4model-h}` for `0 < ε`. -/
theorem existsUnique_spls_p1_p2 (n : ℕ) {ε : ℝ} (hε : 0 < ε) (f : UnitIntervalL2) :
    ∃! wu : p2Subspace n × p1Subspace n,
      (∀ v_h : p2Subspace n,
          h01InnerForm wu.1.1 v_h.1 + convDiffForm ε v_h.1 wu.2.1 = l2Forcing f v_h.1) ∧
        (∀ q_h : p1Subspace n, convDiffForm ε wu.1.1 q_h.1 = 0) := by
  simpa only [h01InnerForm_apply, ContinuousLinearMap.bilinearComp_apply,
    Submodule.subtypeL_apply] using
    (convDiffForm ε).existsUnique_spls (p2Subspace n) (p1Subspace n)
      (convDiff_p1_p2_satisfiesInfSupWith n hε) (l2Forcing f)

/-- Quasi-optimal two-sided SPLS error estimate for `\eqref{SPLS4model-h}` when `2 ≤ n`,
`0 < ε`, and `u` solves `\eqref{VF1d}`. -/
theorem spls_p1_p2_error_bounds {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (f : UnitIntervalL2)
    {u : H01} (hu : IsVariational1D ε f u) :
    let hm := convDiff_p1_p2_satisfiesInfSupWith n hε
    let w_h := (convDiffForm ε).splsResidual (p2Subspace n) (p1Subspace n) hm (l2Forcing f)
    let u_h := (convDiffForm ε).splsPrimal (p2Subspace n) (p1Subspace n) hm (l2Forcing f)
    ‖w_h.1‖ / (ε + 1 / Real.pi) ≤ ‖u - u_h.1‖ ∧
      ‖u - u_h.1‖ ≤ ((ε + 1 / Real.pi) / ε) * Metric.infDist u (p1Subspace n : Set H01) := by
  have : Nontrivial (p1Subspace n) := nontrivial_p1Subspace hn
  have hM : ∀ v q : H01, |convDiffForm ε v q| ≤ (ε + 1 / Real.pi) * ‖v‖ * ‖q‖ := fun v q ↦ by
    simpa only [abs_of_pos hε] using abs_convDiffForm_le ε v q
  exact (convDiffForm ε).spls_error_bounds (p2Subspace n) (p1Subspace n)
    (convDiff_p1_p2_satisfiesInfSupWith n hε) (by positivity) hM
    fun v_h ↦ (isVariational1D_def ε f u).mp hu v_h.1

/-! ### 2. Bubble Integrals, Cell Slopes, and Reduced (`ε = 0`) `(P^1-P^2)` SPLS -/

/-- Disjoint cell bubbles `B_i, B_j` (`i ≠ j`) are orthogonal in `H_0^1(0, 1)`. -/
theorem inner_bubbleH01_eq_zero_of_ne (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    ⟪bubbleH01 n i, bubbleH01 n j⟫_ℝ = 0 := by
  rw [← h01InnerForm_apply, h01InnerForm_eq_intervalIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [bubbleH01_coe_ae n i, bubbleH01_coe_ae n j] with x hxi hxj
  change ((bubbleH01 n i : UnitIntervalL2) : ℝ → ℝ) x *
      ((bubbleH01 n j : UnitIntervalL2) : ℝ → ℝ) x = 0
  rw [show ((bubbleH01 n i : UnitIntervalL2) : ℝ → ℝ) x = bubbleDerivFun n i x from hxi,
    show ((bubbleH01 n j : UnitIntervalL2) : ℝ → ℝ) x = bubbleDerivFun n j x from hxj,
    bubbleDerivFun_def, bubbleDerivFun_def]
  by_cases hmem : x ∈ Ioo (meshNode n i.1) (meshNode n (i.1 + 1))
  · rw [Set.indicator_of_notMem
      (fun h ↦ meshCell_notMem_Icc (Fin.val_ne_of_ne hij) hmem (Ioo_subset_Icc_self h)), mul_zero]
  · rw [Set.indicator_of_notMem hmem, zero_mul]

/-- Exact diagonal `H_0^1(0, 1)` energy `|B_i|^2 = 16 / (3 h)` of `bubbleH01 n i`. -/
theorem inner_bubbleH01_self (n : ℕ) (i : Fin n) :
    ⟪bubbleH01 n i, bubbleH01 n i⟫_ℝ = 16 / (3 * meshStep n) := by
  have hi_lt := i.isLt; have hn : 1 ≤ n := by omega
  set a := meshNode n i.1; set b := meshNode n (i.1 + 1)
  have hab := meshNode_lt_succ hn i.1; have hba : b - a = 1 / (n : ℝ) := by simp [a, b]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  let f' : ℝ → ℝ := fun t ↦ (4 * (n : ℝ) ^ 2 * (a + b - 2 * t)) ^ 2
  have hprim : ∀ t,
      HasDerivAt (fun s ↦ -(8 * (n : ℝ) ^ 4 / 3) * (a + b - 2 * s) ^ 3) (f' t) t := fun t ↦
    ((((hasDerivAt_id' t).const_mul 2).const_sub (a + b)).pow 3 |>.const_mul
      (-(8 * (n : ℝ) ^ 4 / 3))).congr_deriv (by dsimp [f']; ring)
  rw [← h01InnerForm_apply, h01InnerForm_eq_intervalIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_congr_ae (g := (Ioo a b).indicator f') ?_, setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right (meshCell_subset_Ioo hn i), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprim t)
      ((by dsimp [f']; fun_prop : Continuous f').intervalIntegrable a b),
    show a + b - 2 * b = -(b - a) by ring, show a + b - 2 * a = b - a by ring,
    hba, meshStep_eq]
  · field_simp [hn0]; ring
  · filter_upwards [bubbleH01_coe_ae n i] with x hx
    change ((bubbleH01 n i : UnitIntervalL2) : ℝ → ℝ) x *
        ((bubbleH01 n i : UnitIntervalL2) : ℝ → ℝ) x = _
    rw [show ((bubbleH01 n i : UnitIntervalL2) : ℝ → ℝ) x = bubbleDerivFun n i x from hx,
      bubbleDerivFun_def]
    by_cases hm : x ∈ Ioo (meshNode n i.1) (meshNode n (i.1 + 1)) <;> simp [a, b, hm, f', sq]

/-- Cell integral `∫_{x_i}^{x_{i+1}} B_i(x) dx = 2 h / 3`. -/
theorem cellIntegral_bubbleFun (n : ℕ) (i : Fin n) :
    ∫ x in meshNode n i.1..meshNode n (i.1 + 1), bubbleFun n i x = 2 * meshStep n / 3 := by
  have hi_lt := i.isLt; have hn : 1 ≤ n := by omega
  set a := meshNode n i.1; set b := meshNode n (i.1 + 1)
  have hba : b - a = 1 / (n : ℝ) := by simp [a, b]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hprim : ∀ t, HasDerivAt
      (fun s ↦ 4 * (n : ℝ) ^ 2 * ((b - a) * (s - a) ^ 2 / 2 - (s - a) ^ 3 / 3))
      (4 * (n : ℝ) ^ 2 * (t - a) * (b - t)) t := fun t ↦
    ((((((hasDerivAt_id' t).sub_const a).pow 2).const_mul (b - a)).div_const 2).sub
      ((((hasDerivAt_id' t).sub_const a).pow 3).div_const 3)).const_mul
      (4 * (n : ℝ) ^ 2) |>.congr_deriv (by ring)
  rw [intervalIntegral.integral_congr fun x hx ↦ by
      rw [bubbleFun_eq_indicator hn i x,
        Set.indicator_of_mem ((uIcc_of_le (meshNode_lt_succ hn i.1).le) ▸ hx)],
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprim t)
      ((by fun_prop : Continuous fun t ↦
        4 * (n : ℝ) ^ 2 * (t - a) * (b - t)).intervalIntegrable a b)]
  simp [hba, meshStep_eq]; field_simp [hn0]; ring

/-- Exact cell integral `∫_0^1 B_i(x) dx = 2 h / 3` of a cell bubble `bubbleFun n i`. -/
theorem intervalIntegral_bubbleFun (n : ℕ) (i : Fin n) :
    ∫ x in (0 : ℝ)..1, bubbleFun n i x = 2 * meshStep n / 3 := by
  have hi_lt := i.isLt; have hn : 1 ≤ n := by omega
  rw [← sum_intervalIntegral_mesh hn ((continuous_bubbleFun n i).intervalIntegrable 0 1),
    Finset.sum_eq_single i]
  · exact cellIntegral_bubbleFun n i
  · intro m _ hmi
    rw [intervalIntegral.integral_of_le (meshNode_lt_succ hn m.1).le,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [bubbleFun_eq_indicator hn i x,
      Set.indicator_of_notMem (meshCell_notMem_Icc (Fin.val_ne_of_ne hmi) hx)]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- Orthogonality `⟪φ_j, B_i⟫_{H_0^1} = 0` of `P^1` hat functions and cell bubbles. -/
theorem inner_hatBasisH01_bubbleH01 (n : ℕ) (j : Fin (n - 1)) (i : Fin n) :
    ⟪hatBasisH01 n j, bubbleH01 n i⟫_ℝ = 0 := by
  let c : ℝ := if i.1 = j.1 then (n : ℝ) else if i.1 = j.1 + 1 then -(n : ℝ) else 0
  rw [← h01InnerForm_apply, h01InnerForm_eq_intervalIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_congr_ae (g := fun x ↦ c * bubbleDerivFun n i x) ?_, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    show ∫ x in (0 : ℝ)..1, bubbleDerivFun n i x = 0 by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        integral_congr_ae (bubbleH01_coe_ae n i).symm, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      exact TauCeti.D1p0.intervalIntegral_eq_zero zero_le_one (bubbleH01 n i),
    mul_zero]
  filter_upwards [hatBasisH01_coe_ae n j, bubbleH01_coe_ae n i] with x hxj hxi
  change ((hatBasisH01 n j : UnitIntervalL2) : ℝ → ℝ) x *
      ((bubbleH01 n i : UnitIntervalL2) : ℝ → ℝ) x = _
  rw [show ((hatBasisH01 n j : UnitIntervalL2) : ℝ → ℝ) x = hatDerivFun n (j.1 + 1) x from hxj,
    show ((bubbleH01 n i : UnitIntervalL2) : ℝ → ℝ) x = bubbleDerivFun n i x from hxi,
    bubbleDerivFun_def]
  by_cases hx : x ∈ Ioo (meshNode n i.1) (meshNode n (i.1 + 1))
  · rw [Set.indicator_of_mem hx, hatDerivFun_on_cell i j.1 hx]
  · rw [Set.indicator_of_notMem hx, mul_zero, mul_zero]

/-- Constant slope `(q(x_{i+1}) - q(x_i)) / h` of a `P^1` function on cell `i`. -/
def p1CellSlope (n : ℕ) (q_h : H01) (i : Fin n) : ℝ :=
  (h01Rep q_h (meshNode n (i.1 + 1)) - h01Rep q_h (meshNode n i.1)) / meshStep n

/-- Unfolding identity for `p1CellSlope`. -/
theorem p1CellSlope_def (n : ℕ) (q_h : H01) (i : Fin n) :
    p1CellSlope n q_h i =
      (h01Rep q_h (meshNode n (i.1 + 1)) - h01Rep q_h (meshNode n i.1)) / meshStep n := by rfl

@[simp]
theorem p1CellSlope_add (n : ℕ) (q₁ q₂ : H01) (i : Fin n) :
    p1CellSlope n (q₁ + q₂) i = p1CellSlope n q₁ i + p1CellSlope n q₂ i := by
  simp only [p1CellSlope_def, h01Rep_add]; ring

@[simp]
theorem p1CellSlope_smul (n : ℕ) (c : ℝ) (q_h : H01) (i : Fin n) :
    p1CellSlope n (c • q_h) i = c * p1CellSlope n q_h i := by
  simp only [p1CellSlope_def, h01Rep_smul]; ring

/-- Almost-everywhere constant derivative formula `q_h' = p1CellSlope n q_h i` on `(x_i, x_{i+1})`
for `q_h ∈ p1Subspace n`. -/
theorem p1Subspace_coe_ae_eq_slope {n : ℕ} (hn : 1 ≤ n) {q_h : H01}
    (hq : q_h ∈ p1Subspace n) (i : Fin n) :
    ((q_h : UnitIntervalL2) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo (meshNode n i.1) (meshNode n (i.1 + 1)))]
      fun _ ↦ p1CellSlope n q_h i := by
  have ha0 := meshNode_nonneg n i.1; have hb1 := meshNode_le_one hn i.isLt
  have hlt := meshNode_lt_succ hn i.1; rw [p1Subspace_def] at hq
  induction hq using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩
    let c : ℝ := if i.1 = j.1 then (n : ℝ) else if i.1 = j.1 + 1 then -(n : ℝ) else 0
    have hc_eq : p1CellSlope n (hatBasisH01 n j) i = c := by
      rw [p1CellSlope_def, h01Rep_hatBasisH01 n j ⟨ha0.trans hlt.le, hb1⟩,
        h01Rep_hatBasisH01 n j ⟨ha0, hlt.le.trans hb1⟩, hatFun_node hn, hatFun_node hn,
        meshStep_eq]
      dsimp only [c]
      split_ifs <;> first | omega | simp
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (meshCell_subset_Ioo hn i)
        (hatBasisH01_coe_ae n j), ae_restrict_mem measurableSet_Ioo] with t ht htm
    change ((hatBasisH01 n j : UnitIntervalL2) : ℝ → ℝ) t = _ at ht
    rw [ht, hatDerivFun_on_cell i j.1 htm, hc_eq]
  | zero =>
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (meshCell_subset_Ioo hn i)
        (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))] with t ht
    rwa [show p1CellSlope n 0 i = 0 by simp [p1CellSlope_def]]
  | add x y _ _ ihx ihy =>
    filter_upwards [ihx, ihy, ae_restrict_of_ae_restrict_of_subset (meshCell_subset_Ioo hn i)
        (Lp.coeFn_add (x : UnitIntervalL2) (y : UnitIntervalL2))] with t hx hy hadd
    rw [p1CellSlope_add]
    change (((x : UnitIntervalL2) + (y : UnitIntervalL2) : UnitIntervalL2) : ℝ → ℝ) t =
        _ at hadd
    change ((x + y : H01) : UnitIntervalL2) t = _
    rw [show ((x + y : H01) : UnitIntervalL2) = (x : UnitIntervalL2) + (y : UnitIntervalL2)
        from rfl, hadd, Pi.add_apply, hx, hy]
  | smul a x _ ihx =>
    filter_upwards [ihx, ae_restrict_of_ae_restrict_of_subset (meshCell_subset_Ioo hn i)
        (Lp.coeFn_smul a (x : UnitIntervalL2))] with t hx hsmul
    rw [p1CellSlope_smul]
    change ((a • (x : UnitIntervalL2) : UnitIntervalL2) : ℝ → ℝ) t = _ at hsmul
    change ((a • x : H01) : UnitIntervalL2) t = _
    rw [show ((a • x : H01) : UnitIntervalL2) = a • (x : UnitIntervalL2) from rfl,
      hsmul, Pi.smul_apply, smul_eq_mul, hx]

/-- Bubble-pairing stability lemma for `\eqref{SPLS4model-h-R}`: for every `q_h ∈ p1Subspace n`
(`1 ≤ n`), choosing `v_h = ∑ i, (q_h(x_{i+1}) - q_h(x_i)) B_i ∈ p2Subspace n` yields
`⟪v_h, q_h⟫ = 0`, `(q_h', v_h) = (2h / 3) ‖q_h‖^2`, and `‖v_h‖ = (4 / √3) ‖q_h‖`. -/
theorem convectionForm_bubble_p1_pairing {n : ℕ} (hn : 1 ≤ n) (q_h : p1Subspace n) :
    ∃ v_h : p2Subspace n,
      ⟪(v_h : H01), q_h.1⟫_ℝ = 0 ∧
        convectionForm v_h.1 q_h.1 = (2 * meshStep n / 3) * ‖q_h‖ ^ 2 ∧
          ‖v_h‖ = (4 / Real.sqrt 3) * ‖q_h‖ := by
  let coeff : Fin n → ℝ := fun i ↦ meshStep n * p1CellSlope n q_h.1 i
  let v_elem : H01 := ∑ i : Fin n, coeff i • bubbleH01 n i
  let v_h : p2Subspace n := ⟨v_elem, p2Subspace_def n ▸ Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩))⟩
  have hnorm_q : ‖q_h‖ ^ 2 = ∑ i : Fin n, meshStep n * (p1CellSlope n q_h.1 i) ^ 2 := by
    rw [← Submodule.norm_coe q_h, ← real_inner_self_eq_norm_sq, ← h01InnerForm_apply,
      h01InnerForm_eq_intervalIntegral,
      ← sum_intervalIntegral_mesh hn (intervalIntegrable_unitIntervalL2_mul_spls _ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_on_meshCell_spls hn i (g := fun _ ↦ (p1CellSlope n q_h.1 i) ^ 2) (by
        filter_upwards [p1Subspace_coe_ae_eq_slope hn q_h.2 i] with x hx
        change ((q_h.1 : UnitIntervalL2) : ℝ → ℝ) x *
            ((q_h.1 : UnitIntervalL2) : ℝ → ℝ) x = _
        rw [show ((q_h.1 : UnitIntervalL2) : ℝ → ℝ) x = p1CellSlope n q_h.1 i from hx, sq]),
      intervalIntegral.integral_const, smul_eq_mul, meshNode_succ_sub]
  have hconv_i : ∀ i : Fin n, convectionForm (bubbleH01 n i) q_h.1 =
      p1CellSlope n q_h.1 i * (2 * meshStep n / 3) := fun i ↦ by
    rw [convectionForm_eq_intervalIntegral, ← sum_intervalIntegral_mesh hn
      (intervalIntegrable_unitIntervalL2_mul_h01Rep_spls
        (q_h.1 : UnitIntervalL2) (bubbleH01 n i)),
      Finset.sum_eq_single i]
    · have hle := (meshNode_lt_succ hn i.1).le
      rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
        integral_congr_ae (g := fun x ↦ p1CellSlope n q_h.1 i * bubbleFun n i x) (by
          filter_upwards [p1Subspace_coe_ae_eq_slope hn q_h.2 i,
            ae_restrict_mem measurableSet_Ioo] with x hx hxm
          change ((q_h.1 : UnitIntervalL2) : ℝ → ℝ) x * h01Rep (bubbleH01 n i) x = _
          rw [show ((q_h.1 : UnitIntervalL2) : ℝ → ℝ) x = p1CellSlope n q_h.1 i from hx,
            h01Rep_bubbleH01 n i (Icc_subset_Icc (meshNode_nonneg n i.1)
              (meshNode_le_one hn i.isLt) (Ioo_subset_Icc_self hxm))]),
        integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
        cellIntegral_bubbleFun n i]
    · intro m _ hmi
      rw [intervalIntegral.integral_of_le (meshNode_lt_succ hn m.1).le,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rw [h01Rep_bubbleH01 n i (Icc_subset_Icc (meshNode_nonneg n m.1)
          (meshNode_le_one hn m.isLt) (Ioo_subset_Icc_self hx)),
        bubbleFun_eq_indicator hn i x,
        Set.indicator_of_notMem (meshCell_notMem_Icc (Fin.val_ne_of_ne hmi) hx), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  refine ⟨v_h, ?_, ?_, ?_⟩
  · have hq_span : ∀ q ∈ Submodule.span ℝ (Set.range (hatBasisH01 n)),
        ⟪v_elem, q⟫_ℝ = 0 := by
      intro q hq
      induction hq using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨j, rfl⟩; rw [real_inner_comm]
        simp only [v_elem, inner_sum, real_inner_smul_right, inner_hatBasisH01_bubbleH01,
          mul_zero, Finset.sum_const_zero]
      | zero => simp
      | add _ _ _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
      | smul _ _ _ ha => rw [real_inner_smul_right, ha, mul_zero]
    exact hq_span q_h.1 (p1Subspace_def n ▸ q_h.2)
  · change convectionForm v_elem q_h.1 = _
    simp only [v_elem, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, hconv_i]
    rw [hnorm_q, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [coeff]; ring
  · have hnorm_v_sq : ‖v_h‖ ^ 2 = (16 / 3) * ‖q_h‖ ^ 2 := by
      rw [← Submodule.norm_coe v_h, ← real_inner_self_eq_norm_sq]
      change ⟪∑ i : Fin n, coeff i • bubbleH01 n i,
          ∑ j : Fin n, coeff j • bubbleH01 n j⟫_ℝ = _
      simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      have hdiag : ∀ i : Fin n,
          (∑ j : Fin n, coeff i * (coeff j * ⟪bubbleH01 n i, bubbleH01 n j⟫_ℝ)) =
            coeff i * (coeff i * (16 / (3 * meshStep n))) := fun i ↦ by
        rw [Finset.sum_eq_single i]
        · rw [inner_bubbleH01_self]
        · intro j _ hji; rw [inner_bubbleH01_eq_zero_of_ne n hji.symm, mul_zero, mul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ i) h
      simp_rw [hdiag, hnorm_q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hh := (meshStep_pos hn).ne'; dsimp [coeff]; field_simp [hh]
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp
      (by rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), hnorm_v_sq]; ring)

/-- Discrete inf–sup stability of `convectionForm` on `(p2Subspace n, p1Subspace n)` for `1 ≤ n`
with constant `h / (2 √3)`. -/
theorem p1_p2_convectionForm_infSup {n : ℕ} (hn : 1 ≤ n) :
    (convectionForm.bilinearComp (p2Subspace n).subtypeL
      (p1Subspace n).subtypeL).flip.SatisfiesInfSupWith
      (meshStep n / (2 * Real.sqrt 3)) := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  have hh_pos := meshStep_pos hn
  refine ⟨by positivity, fun q_h ↦ ?_⟩
  let B :=
    (convectionForm.bilinearComp (p2Subspace n).subtypeL (p1Subspace n).subtypeL).flip
  by_cases hq0 : ‖q_h‖ = 0
  · rw [hq0, mul_zero]; exact norm_nonneg _
  · obtain ⟨v_h, -, hconv, hv_norm⟩ := convectionForm_bubble_p1_pairing hn q_h
    have h1 : (meshStep n / (2 * Real.sqrt 3)) * ‖q_h‖ * ‖v_h‖ =
        convectionForm v_h.1 q_h.1 := by
      rw [hv_norm, hconv]
      have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs3]; rw [Real.sq_sqrt (by norm_num)]; ring
    have h2 : convectionForm v_h.1 q_h.1 ≤ ‖B q_h‖ * ‖v_h‖ := calc
      convectionForm v_h.1 q_h.1 ≤ |B q_h v_h| := le_abs_self _
      _ ≤ ‖B q_h‖ * ‖v_h‖ := by simpa [Real.norm_eq_abs] using (B q_h).le_opNorm v_h
    exact le_of_mul_le_mul_right (h1.trans_le h2) (by rw [hv_norm]; positivity)

/-- Existence and uniqueness of the reduced `(P^1-P^2)` SPLS system `\eqref{SPLS4model-h-R}`
for every `1 ≤ n` and every `f ∈ L^2(0, 1)`. -/
theorem existsUnique_spls_reduced_p1_p2 {n : ℕ} (hn : 1 ≤ n) (f : UnitIntervalL2) :
    ∃! wu : p2Subspace n × p1Subspace n,
      (∀ v_h : p2Subspace n,
          h01InnerForm wu.1.1 v_h.1 + convectionForm v_h.1 wu.2.1 = l2Forcing f v_h.1) ∧
        (∀ q_h : p1Subspace n, ∫ x in (0 : ℝ)..1, (q_h.1 : ℝ → ℝ) x * h01Rep wu.1.1 x = 0) := by
  have heq : ∀ wu : p2Subspace n × p1Subspace n,
      ((∀ v_h : p2Subspace n,
          h01InnerForm wu.1.1 v_h.1 + convectionForm v_h.1 wu.2.1 = l2Forcing f v_h.1) ∧
        (∀ q_h : p1Subspace n, ∫ x in (0 : ℝ)..1, (q_h.1 : ℝ → ℝ) x * h01Rep wu.1.1 x = 0)) ↔
      ((∀ v_h : p2Subspace n,
          ⟪wu.1.1, v_h.1⟫_ℝ + convectionForm v_h.1 wu.2.1 = l2Forcing f v_h.1) ∧
        (∀ q_h : p1Subspace n, convectionForm wu.1.1 q_h.1 = 0)) := fun wu ↦ by
    simp_rw [h01InnerForm_apply, ← convectionForm_eq_intervalIntegral]
  simp_rw [heq]
  exact convectionForm.existsUnique_spls (p2Subspace n) (p1Subspace n)
    (p1_p2_convectionForm_infSup hn) (l2Forcing f)

/-- Quasi-optimal two-sided SPLS error estimate for `\eqref{SPLS4model-h-R}` when `2 ≤ n` and
`f` has zero mean (`IsSimplified1D f w_exact`). -/
theorem spls_reduced_p1_p2_error_bounds {n : ℕ} (hn : 2 ≤ n) (f : UnitIntervalL2)
    {w_exact : H01} (hw : IsSimplified1D f w_exact) :
    let hm := p1_p2_convectionForm_infSup (by omega : 1 ≤ n)
    let w_h := convectionForm.splsResidual (p2Subspace n) (p1Subspace n) hm (l2Forcing f)
    let u_h := convectionForm.splsPrimal (p2Subspace n) (p1Subspace n) hm (l2Forcing f)
    ‖w_h.1‖ / (1 / Real.pi) ≤ ‖w_exact - u_h.1‖ ∧
      ‖w_exact - u_h.1‖ ≤
        ((1 / Real.pi) / (meshStep n / (2 * Real.sqrt 3))) *
          Metric.infDist w_exact (p1Subspace n : Set H01) := by
  have : Nontrivial (p1Subspace n) := nontrivial_p1Subspace hn
  exact convectionForm.spls_error_bounds (p2Subspace n) (p1Subspace n)
    (p1_p2_convectionForm_infSup (by omega : 1 ≤ n)) (one_div_pos.mpr Real.pi_pos)
    abs_convectionForm_le fun v_h ↦ (isSimplified1D_def f w_exact).mp hw v_h.1

end Papers.arxiv_2302_07809

end
