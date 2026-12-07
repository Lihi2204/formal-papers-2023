module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian J. Eckhardt, Patrick Kappl, Anna
   Kauch, Karsten Held, "A functional-analysis derivation of the parquet equation",
   arXiv:2305.16050 (v2), https://arxiv.org/abs/2305.16050, DOI:
   https://doi.org/10.21468/SciPostPhys.15.5.203. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2305_16050.Defs
public import Papers.arxiv_2305_16050.SecondLegendre
public import Papers.arxiv_2305_16050.Phi4Integral
public import Papers.arxiv_2305_16050.GaussianModel
public import Papers.arxiv_2305_16050.GaussianWick
public import Papers.arxiv_2305_16050.GaussianQuarticVar
public import Papers.arxiv_2305_16050.CoupledSmoothness

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Perturbative Expansion of the $\Phi^4$ Free Energy to Second Order

Coupled Schwinger PDE on `coupledPosDomain k N V₄` for the `C^k`-regularized interacting
free energy `phi4CoupledFreeEnergy`, exact first- and second-order `ε`-derivatives at `ε = 0`
matching all `O(V₄²)` vacuum diagrams of `Fig. 1` (`halfVar_phi4Quartic_gaussian`), and right-hand
coupling derivative of `phi4FreeEnergy` along `t • V₄` at `t = 0`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_16050.partial1_phi4CoupledPartition`,
  `Papers.arxiv_2305_16050.partial2_phi4CoupledPartition`,
  `Papers.arxiv_2305_16050.partial1_partial1_phi4CoupledPartition`,
  `Papers.arxiv_2305_16050.partial2_phi4CoupledPartition_eq_half_partial1_partial1`.
* `Papers.arxiv_2305_16050.partial1_phi4CoupledFreeEnergy`,
  `Papers.arxiv_2305_16050.partial2_phi4CoupledFreeEnergy`,
  `Papers.arxiv_2305_16050.partial1_partial1_phi4CoupledFreeEnergy`,
  `Papers.arxiv_2305_16050.partial2_phi4CoupledFreeEnergy_eq`,
  `Papers.arxiv_2305_16050.hasSchwinger2Rel_phi4CoupledFreeEnergy`.
* `Papers.arxiv_2305_16050.deriv2_coupling_phi4CoupledPartition_zero`,
  `Papers.arxiv_2305_16050.deriv_coupling_phi4CoupledFreeEnergy_eq`,
  `Papers.arxiv_2305_16050.deriv2_coupling_phi4CoupledFreeEnergy_zero`,
  `Papers.arxiv_2305_16050.deriv2_coupling_phi4CoupledFreeEnergy_zero_v1_zero`,
  `Papers.arxiv_2305_16050.half_deriv2_coupling_phi4CoupledFreeEnergy_zero`,
  `Papers.arxiv_2305_16050.hasDerivWithinAt_phi4FreeEnergy_smul_zero`.

## Source correspondence

Formalizes the `O(V₄²)` vacuum free-energy expansion in `Fig. 1` (`fig:DiagramsForW`) and the
coupled Schwinger relations underlying Appendix C (`sec:appendix_concreteExample`) of
`Paper.tex` (arXiv:2305.16050v2).

## Formalization Notes

See `README.md#formalization-notes` for the combinatorial correction `1/16 → 1/12` in `Fig. 1`
row 2.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace ContDiff

namespace Papers.arxiv_2305_16050

section CoupledFreeEnergySecondOrder

variable {p : ℕ}

private lemma hasFDerivAt_pair_right' (ε : ℝ) (z : ParamSpace p) :
    HasFDerivAt (fun w : ParamSpace p ↦ (ε, w))
      (ContinuousLinearMap.inr ℝ ℝ (ParamSpace p)) z :=
  (hasFDerivAt_const ε z).prodMk (hasFDerivAt_id z)

private lemma posDef_coercivity_quad (V₂ : SymMat p)
    (hV₂ : (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).PosDef) :
    ∃ μ > 0, ∀ x : FieldSpace p, phi4Quadratic V₂ x ≤ -(μ / 2) * ‖x‖ ^ 2 := by
  by_cases hp : p = 0
  · subst hp
    exact ⟨1, one_pos, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
    let q : FieldSpace p → ℝ := fun x ↦ -2 * phi4Quadratic V₂ x
    have hq_cont : Continuous q := continuous_const.mul (continuous_phi4Quadratic V₂)
    have hS_ne : (Metric.sphere (0 : FieldSpace p) 1).Nonempty :=
      ⟨eVec ⟨0, hp_pos⟩, by simp [eVec_def, PiLp.norm_single]⟩
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      (isCompact_sphere (0 : FieldSpace p) 1).exists_isMinOn hS_ne hq_cont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
      have hn : ‖x₀‖ = 1 := by simpa using hx₀_mem
      rw [h0, norm_zero] at hn; exact zero_ne_one hn
    have hq_pos : 0 < q x₀ := by
      have hdot := hV₂.dotProduct_mulVec_pos fun h0 ↦ hx₀_ne (WithLp.ofLp_injective 2 h0)
      have heq : q x₀ = star x₀.ofLp ⬝ᵥ ((-(V₂ : Matrix (Fin p) (Fin p) ℝ)) *ᵥ x₀.ofLp) := by
        simp only [q, phi4Quadratic_def, star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply,
          neg_mul, Finset.sum_neg_distrib, Finset.mul_sum]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [mul_neg, neg_inj, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      simpa [heq] using hdot
    refine ⟨q x₀, hq_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmin : q x₀ ≤ q ((‖x‖⁻¹) • x) := hx₀_min (by simp [norm_smul, inv_mul_cancel₀ hnx.ne'])
      have hqu : q ((‖x‖⁻¹) • x) = (‖x‖⁻¹) ^ 2 * q x := by
        simp only [q, phi4Quadratic_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hqu] at hmin
      have hmul : q x₀ * ‖x‖ ^ 2 ≤ q x := by
        have hm := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖x‖)
        have hsq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnx.ne'
        calc q x₀ * ‖x‖ ^ 2 ≤ (‖x‖⁻¹) ^ 2 * q x * ‖x‖ ^ 2 := hm
          _ = q x := by field_simp
      dsimp only [q] at hmul
      linarith

private lemma abs_phi4Quadratic_le (V₂ : SymMat p) :
    ∃ C₂ ≥ 0, ∀ x : FieldSpace p, |phi4Quadratic V₂ x| ≤ C₂ * (1 + ‖x‖) ^ 2 := by
  let C₂ : ℝ := (1 / 2 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, |(V₂ : Matrix (Fin p) (Fin p) ℝ) a b|
  refine ⟨C₂, by positivity, fun x ↦ ?_⟩
  rw [phi4Quadratic_def, abs_mul, abs_of_nonneg (by norm_num)]
  have hx (i : Fin p) : |x i| ≤ 1 + ‖x‖ :=
    (PiLp.norm_apply_le x i).trans (by linarith [norm_nonneg x])
  have hsum : |∑ a : Fin p, ∑ b : Fin p, (V₂ : Matrix (Fin p) (Fin p) ℝ) a b * x a * x b| ≤
      ∑ a : Fin p, ∑ b : Fin p, |(V₂ : Matrix (Fin p) (Fin p) ℝ) a b| * (1 + ‖x‖) ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_))
    simp only [abs_mul]
    have ha := hx a; have hb := hx b
    exact (by gcongr : |(V₂ : Matrix (Fin p) (Fin p) ℝ) a b| * |x a| * |x b| ≤
      |(V₂ : Matrix (Fin p) (Fin p) ℝ) a b| * (1 + ‖x‖) * (1 + ‖x‖)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq
    (by simp only [C₂, ← Finset.sum_mul]; ring)

private lemma abs_phi4Quartic_le (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    ∃ C₄ ≥ 0, ∀ x : FieldSpace p, |phi4Quartic V₄ x| ≤ C₄ * (1 + ‖x‖) ^ 4 := by
  let C₄ : ℝ := (1 / 24 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, |V₄ a b c d|
  refine ⟨C₄, by positivity, fun x ↦ ?_⟩
  rw [phi4Quartic_def, abs_mul, abs_of_nonneg (by norm_num)]
  have hx (i : Fin p) : |x i| ≤ 1 + ‖x‖ :=
    (PiLp.norm_apply_le x i).trans (by linarith [norm_nonneg x])
  calc (1 / 24 : ℝ) * |∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          V₄ a b c d * x a * x b * x c * x d|
      ≤ (1 / 24 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          |V₄ a b c d| * (1 + ‖x‖) ^ 4 := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_))))
        simp only [abs_mul]
        have ha := hx a; have hb := hx b; have hc := hx c; have hd := hx d
        exact (by gcongr : |V₄ a b c d| * |x a| * |x b| * |x c| * |x d| ≤
          |V₄ a b c d| * (1 + ‖x‖) * (1 + ‖x‖) * (1 + ‖x‖) * (1 + ‖x‖)).trans_eq (by ring)
    _ = C₄ * (1 + ‖x‖) ^ 4 := by simp only [C₄, ← Finset.sum_mul]; ring

private lemma abs_taylorExpCut_mul_phi4Quartic_poly (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (j : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K ≥ 0, ∀ ε : ℝ, |ε| ≤ R → ∀ x : FieldSpace p,
      |taylorExpCut j (ε * phi4Quartic V₄ x)| ≤ K * (1 + ‖x‖) ^ (4 * j) := by
  obtain ⟨C₄, _, hq⟩ := abs_phi4Quartic_le V₄
  refine ⟨(j + 1 : ℝ) * (1 + R * C₄) ^ j, by positivity, fun ε hε x ↦ ?_⟩
  have ht : |ε * phi4Quartic V₄ x| ≤ R * C₄ * (1 + ‖x‖) ^ 4 := by
    rw [abs_mul]; exact (mul_le_mul hε (hq x) (abs_nonneg _) hR).trans_eq (by ring)
  have h1x : (1 : ℝ) ≤ (1 + ‖x‖) ^ 4 := one_le_pow₀ (by linarith [norm_nonneg x])
  have hpow : (1 + |ε * phi4Quartic V₄ x|) ^ j ≤ ((1 + R * C₄) * (1 + ‖x‖) ^ 4) ^ j :=
    pow_le_pow_left₀ (by positivity) (by linarith) j
  rw [mul_pow, ← pow_mul] at hpow
  exact (abs_taylorExpCut_le j _).trans
    ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring))

private lemma exists_bound_pow_mul_exp_sub_sq (R c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ C > 0, ∀ r : ℝ, 0 ≤ r →
      (1 + r) ^ N * Real.exp (R * r - c * r ^ 2) ≤ C * Real.exp (-r) := by
  let α : ℝ := c / (2 * (N + 1 : ℝ))
  have hα : 0 < α := by positivity
  let M : ℝ := max 1 α⁻¹
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMα : 1 ≤ M * α := by
    rw [← inv_mul_cancel₀ hα.ne']; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hα.le
  refine ⟨(2 * M) ^ N * Real.exp ((R + 1) ^ 2 / (2 * c)), by positivity, fun r hr ↦ ?_⟩
  have hexp_N : (1 + α * r ^ 2) ^ N ≤ Real.exp ((c / 2) * r ^ 2) := by
    calc (1 + α * r ^ 2) ^ N ≤ (Real.exp (α * r ^ 2)) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (α * r ^ 2)]) N
      _ = Real.exp ((N : ℝ) * α * r ^ 2) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp ((c / 2) * r ^ 2) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (sq_nonneg r))
          rw [show (N : ℝ) * α = ((N : ℝ) / (N + 1 : ℝ)) * (c / 2) by simp [α]; field_simp]
          exact (mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith))
            (by positivity)).trans_eq (one_mul _)
  have hpow : (1 + r) ^ N ≤ (2 * M) ^ N * Real.exp ((c / 2) * r ^ 2) := by
    have h1 : 1 + r ≤ 2 * M * (1 + α * r ^ 2) := by
      nlinarith [sq_nonneg (r - 1 / 2), sq_nonneg r]
    exact ((pow_le_pow_left₀ (by linarith) h1 N).trans_eq (mul_pow _ _ _)).trans
      (mul_le_mul_of_nonneg_left hexp_N (by positivity))
  have hsq : (R + 1) * r - (c / 2) * r ^ 2 ≤ (R + 1) ^ 2 / (2 * c) := by
    have hnn : 0 ≤ (c / 2) * (r - (R + 1) / c) ^ 2 := by positivity
    linarith [show (c / 2) * (r - (R + 1) / c) ^ 2 =
      (c / 2) * r ^ 2 - (R + 1) * r + (R + 1) ^ 2 / (2 * c) by field_simp; ring]
  have hexp2 : Real.exp ((c / 2) * r ^ 2) * Real.exp (R * r - c * r ^ 2) ≤
      Real.exp ((R + 1) ^ 2 / (2 * c)) * Real.exp (-r) := by
    rw [← Real.exp_add, show (c / 2) * r ^ 2 + (R * r - c * r ^ 2) =
      ((R + 1) * r - (c / 2) * r ^ 2) + (-r) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsq) (Real.exp_pos _).le
  calc (1 + r) ^ N * Real.exp (R * r - c * r ^ 2)
      ≤ ((2 * M) ^ N * Real.exp ((c / 2) * r ^ 2)) * Real.exp (R * r - c * r ^ 2) := by gcongr
    _ = (2 * M) ^ N * (Real.exp ((c / 2) * r ^ 2) * Real.exp (R * r - c * r ^ 2)) := by ring
    _ ≤ ((2 * M) ^ N * Real.exp ((R + 1) ^ 2 / (2 * c))) * Real.exp (-r) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp2 (by positivity)

private lemma integrable_mul_exp_taylorExpCut
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (j : ℕ) (ε : ℝ)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p)
    {P : FieldSpace p → ℝ} (hP_cont : Continuous P)
    (hP_poly : ∃ C M, ∀ x : FieldSpace p, |P x| ≤ C * (1 + ‖x‖) ^ M) :
    Integrable (fun x : FieldSpace p ↦
      P x * Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x) *
        taylorExpCut j (ε * phi4Quartic V₄ x)) volume := by
  obtain ⟨C, M, hP⟩ := hP_poly
  obtain ⟨K, _, hK⟩ := abs_taylorExpCut_mul_phi4Quartic_poly V₄ j (abs_nonneg ε)
  have hcont : Continuous (fun x : FieldSpace p ↦
      P x * Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x) *
        taylorExpCut j (ε * phi4Quartic V₄ x)) :=
    ((hP_cont.mul (Real.continuous_exp.comp
      ((continuous_const.inner continuous_id).add (continuous_phi4Quadratic z.2)))).mul
      ((continuous_taylorExpCut j).comp (continuous_const.mul (continuous_phi4Quartic V₄))))
  have hbase := (integrable_norm_pow_mul_exp_phi4Action isRepulsive4Tensor_zero hz
    (M + 4 * j)).const_mul (|C| * K)
  refine hbase.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hPx : |P x| ≤ |C| * (1 + ‖x‖) ^ M :=
    (hP x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have hKx := hK ε le_rfl x
  have hact : ⟪z.1, x⟫ + phi4Quadratic z.2 x = phi4Action z.1 z.2 0 x := by
    simp [phi4Action_def, phi4Quartic_def]
  rw [hact]
  calc |P x| * Real.exp (phi4Action z.1 z.2 0 x) * |taylorExpCut j (ε * phi4Quartic V₄ x)|
      ≤ (|C| * (1 + ‖x‖) ^ M) * Real.exp (phi4Action z.1 z.2 0 x) * (K * (1 + ‖x‖) ^ (4 * j)) := by
        gcongr
    _ = |C| * K * ((1 + ‖x‖) ^ (M + 4 * j) * Real.exp (phi4Action z.1 z.2 0 x)) := by
        rw [pow_add]; ring

private lemma hasDerivAt_integral_dir_coupled
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (j : ℕ) (ε : ℝ)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) (v : ParamSpace p)
    {P : FieldSpace p → ℝ} (hP_cont : Continuous P)
    (hP_poly : ∃ C M, ∀ x : FieldSpace p, |P x| ≤ C * (1 + ‖x‖) ^ M) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ x : FieldSpace p,
        P x * Real.exp (⟪z.1 + t • v.1, x⟫ + phi4Quadratic (z.2 + t • v.2) x) *
          taylorExpCut j (ε * phi4Quartic V₄ x))
      (∫ x : FieldSpace p,
        (P x * (⟪v.1, x⟫ + phi4Quadratic v.2 x)) *
          Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x) *
          taylorExpCut j (ε * phi4Quartic V₄ x))
      0 := by
  obtain ⟨C, M, hP⟩ := hP_poly
  obtain ⟨K, _, hK⟩ := abs_taylorExpCut_mul_phi4Quartic_poly V₄ j (abs_nonneg ε)
  obtain ⟨μ, hμ, hco⟩ := posDef_coercivity_quad z.2 ((mem_posDefNegDomain_iff z).mp hz)
  obtain ⟨C₂, _, hC₂⟩ := abs_phi4Quadratic_le v.2
  let q : FieldSpace p → ℝ := fun x ↦ ⟪v.1, x⟫ + phi4Quadratic v.2 x
  have hq_cont : Continuous q := (continuous_const.inner continuous_id).add
    (continuous_phi4Quadratic v.2)
  have hq_bound (x : FieldSpace p) : |q x| ≤ (‖v.1‖ + C₂) * (1 + ‖x‖) ^ 2 := by
    have h1 : |⟪v.1, x⟫| ≤ ‖v.1‖ * (1 + ‖x‖) ^ 2 :=
      (abs_real_inner_le_norm v.1 x).trans
        (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg x]) (norm_nonneg _))
    exact (abs_add_le _ _).trans ((add_le_add h1 (hC₂ x)).trans_eq (by ring))
  let C_q : ℝ := 2 * (‖v.1‖ + C₂)
  let δ : ℝ := (μ / 4) / (C_q + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨C_e, _, hbound⟩ :=
    exists_bound_pow_mul_exp_sub_sq ‖z.1‖ (μ / 4) (by positivity) (M + 2 + 4 * j)
  let bound : FieldSpace p → ℝ :=
    fun x ↦ (|C| * (‖v.1‖ + C₂) * K * Real.exp (μ / 4) * C_e) * Real.exp (-‖x‖)
  have hbound_int : Integrable bound volume := by
    simpa [one_mul, bound] using
      (TauCeti.integrable_exp_neg_mul_norm (volume : Measure (FieldSpace p)) one_pos).const_mul
        (|C| * (‖v.1‖ + C₂) * K * Real.exp (μ / 4) * C_e)
  let F : ℝ → FieldSpace p → ℝ := fun t x ↦
    P x * Real.exp (⟪z.1 + t • v.1, x⟫ + phi4Quadratic (z.2 + t • v.2) x) *
      taylorExpCut j (ε * phi4Quartic V₄ x)
  let F' : ℝ → FieldSpace p → ℝ := fun t x ↦
    (P x * q x) * Real.exp (⟪z.1 + t • v.1, x⟫ + phi4Quadratic (z.2 + t • v.2) x) *
      taylorExpCut j (ε * phi4Quartic V₄ x)
  have hF0 : Integrable (F 0) volume := by
    simpa [F] using integrable_mul_exp_taylorExpCut V₄ j ε hz hP_cont ⟨C, M, hP⟩
  have hF'0 : Integrable (F' 0) volume := by
    refine (integrable_mul_exp_taylorExpCut V₄ j ε hz (hP_cont.mul hq_cont)
      ⟨|C| * (‖v.1‖ + C₂), M + 2, fun x ↦ ?_⟩).congr (Filter.Eventually.of_forall fun x ↦ by
        simp [F', q])
    rw [Pi.mul_apply, abs_mul]
    have hPx : |P x| ≤ |C| * (1 + ‖x‖) ^ M :=
      (hP x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    exact (mul_le_mul hPx (hq_bound x) (abs_nonneg _) (by positivity)).trans_eq
      (by rw [pow_add]; ring)
  have hint := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (x₀ := (0 : ℝ)) (bound := bound) (Metric.ball_mem_nhds 0 hδ)
    (Filter.Eventually.of_forall fun t ↦
      ((hP_cont.mul (Real.continuous_exp.comp ((continuous_const.inner continuous_id).add
        (continuous_phi4Quadratic (z.2 + t • v.2))))).mul
        ((continuous_taylorExpCut j).comp
          (continuous_const.mul (continuous_phi4Quartic V₄)))).aestronglyMeasurable)
    hF0 hF'0.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x t ht ↦ by
      have htd : |t| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
      have hqt : t * q x ≤ (μ / 4) * (1 + ‖x‖ ^ 2) := by
        have h1 : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (‖x‖ - 1)]
        have h2 : |q x| ≤ C_q * (1 + ‖x‖ ^ 2) :=
          (hq_bound x).trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
            (by simp only [C_q]; ring))
        have hδC : δ * C_q ≤ μ / 4 := by
          simp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
        calc t * q x ≤ |t| * |q x| := le_abs_self _ |>.trans (by rw [abs_mul])
          _ ≤ δ * (C_q * (1 + ‖x‖ ^ 2)) := mul_le_mul htd.le h2 (abs_nonneg _) hδ.le
          _ = (δ * C_q) * (1 + ‖x‖ ^ 2) := by ring
          _ ≤ (μ / 4) * (1 + ‖x‖ ^ 2) := mul_le_mul_of_nonneg_right hδC (by positivity)
      have hexp_arg : ⟪z.1 + t • v.1, x⟫ + phi4Quadratic (z.2 + t • v.2) x =
          ⟪z.1, x⟫ + phi4Quadratic z.2 x + t * q x := by
        simp only [q, inner_add_left, inner_smul_left, conj_trivial, phi4Quadratic_add_left,
          phi4Quadratic_smul_left]
        ring
      have hle_exp : ⟪z.1 + t • v.1, x⟫ + phi4Quadratic (z.2 + t • v.2) x ≤
          (μ / 4) + (‖z.1‖ * ‖x‖ - (μ / 4) * ‖x‖ ^ 2) := by
        rw [hexp_arg]
        linarith [real_inner_le_norm z.1 x, hco x]
      have hexp_b : Real.exp (⟪z.1 + t • v.1, x⟫ + phi4Quadratic (z.2 + t • v.2) x) ≤
          Real.exp (μ / 4) * Real.exp (‖z.1‖ * ‖x‖ - (μ / 4) * ‖x‖ ^ 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hle_exp
      have hPx : |P x| ≤ |C| * (1 + ‖x‖) ^ M :=
        (hP x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      have hKx := hK ε le_rfl x
      rw [Real.norm_eq_abs]
      calc |F' t x| = |P x| * |q x| * |taylorExpCut j (ε * phi4Quartic V₄ x)| *
              Real.exp (⟪z.1 + t • v.1, x⟫ + phi4Quadratic (z.2 + t • v.2) x) := by
            simp only [F', abs_mul, abs_of_pos (Real.exp_pos _)]; ring
        _ ≤ (|C| * (1 + ‖x‖) ^ M) * ((‖v.1‖ + C₂) * (1 + ‖x‖) ^ 2) * (K * (1 + ‖x‖) ^ (4 * j)) *
              (Real.exp (μ / 4) * Real.exp (‖z.1‖ * ‖x‖ - (μ / 4) * ‖x‖ ^ 2)) := by
            gcongr; exact hq_bound x
        _ = (|C| * (‖v.1‖ + C₂) * K * Real.exp (μ / 4)) *
              ((1 + ‖x‖) ^ (M + 2 + 4 * j) * Real.exp (‖z.1‖ * ‖x‖ - (μ / 4) * ‖x‖ ^ 2)) := by
            rw [pow_add, pow_add]; ring
        _ ≤ (|C| * (‖v.1‖ + C₂) * K * Real.exp (μ / 4)) * (C_e * Real.exp (-‖x‖)) :=
            mul_le_mul_of_nonneg_left (hbound ‖x‖ (norm_nonneg x)) (by positivity)
        _ = bound x := by simp only [bound]; ring)
    hbound_int
    (Filter.Eventually.of_forall fun x t _ ↦ by
      have harg : (fun s : ℝ ↦ ⟪z.1 + s • v.1, x⟫ + phi4Quadratic (z.2 + s • v.2) x) =
          fun s ↦ (⟪z.1, x⟫ + phi4Quadratic z.2 x) + s * q x := by
        ext s
        simp only [q, inner_add_left, inner_smul_left, conj_trivial, phi4Quadratic_add_left,
          phi4Quadratic_smul_left]
        ring
      have hder_arg : HasDerivAt
          (fun s : ℝ ↦ ⟪z.1 + s • v.1, x⟫ + phi4Quadratic (z.2 + s • v.2) x) (q x) t := by
        rw [harg]
        simpa using ((hasDerivAt_id t).mul_const (q x)).const_add (⟪z.1, x⟫ + phi4Quadratic z.2 x)
      have hres := ((hder_arg.exp.const_mul (P x)).mul_const
        (taylorExpCut j (ε * phi4Quartic V₄ x)))
      refine hres.congr_deriv ?_
      dsimp only [F']
      ring)
  simpa [F, F', q] using hint.2

private lemma hasDerivAt_coupledPartition_dir {k : ℕ} (hk : 1 ≤ k) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (ε : ℝ) {z : ParamSpace p}
    (hz : z ∈ posDefNegDomain p) (v : ParamSpace p) :
    HasDerivAt (fun t : ℝ ↦ phi4CoupledPartition k N V₄ (ε, z + t • v))
      (fderiv ℝ (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w)) z v) 0 := by
  have hZ : ContDiffOn ℝ 1 (phi4CoupledPartition k N V₄) (Set.univ ×ˢ posDefNegDomain p) :=
    (contDiffOn_phi4CoupledPartition k N V₄).of_le (by exact_mod_cast hk)
  have hslice : DifferentiableAt ℝ (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w)) z :=
    ((hZ.contDiffAt ((isOpen_univ.prod (isOpen_posDefNegDomain p)).mem_nhds
      ⟨Set.mem_univ _, hz⟩)).differentiableAt one_ne_zero).comp z
      (hasFDerivAt_pair_right' ε z).differentiableAt
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z)
  have hz0 : z + (0 : ℝ) • v = z := by simp
  have hfd : HasFDerivAt (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w))
      (fderiv ℝ (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w)) z)
      (z + (0 : ℝ) • v) := by
    rw [hz0]; exact hslice.hasFDerivAt
  simpa only [Function.comp_def] using hfd.comp_hasDerivAt 0 hline

theorem partial1_phi4CoupledPartition {k : ℕ} (hk : 1 ≤ k) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (ε : ℝ) {z : ParamSpace p}
    (hz : z ∈ posDefNegDomain p) (a : Fin p) :
    partial1 (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w)) a z =
      N * ∫ x : FieldSpace p,
        x a * Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x) *
          taylorExpCut k (ε * phi4Quartic V₄ x) := by
  have h1 := hasDerivAt_coupledPartition_dir hk N V₄ ε hz (eVec a, 0)
  have h2 := (hasDerivAt_integral_dir_coupled V₄ k ε hz (eVec a, 0)
    (P := fun _ : FieldSpace p ↦ (1 : ℝ)) continuous_const ⟨1, 0, fun _ ↦ by simp⟩).const_mul N
  have heq : (fun t : ℝ ↦ phi4CoupledPartition k N V₄ (ε, z + t • (eVec a, (0 : SymMat p)))) =
      fun t ↦ N * ∫ x : FieldSpace p,
        (1 : ℝ) * Real.exp (⟪z.1 + t • eVec a, x⟫ + phi4Quadratic (z.2 + t • 0) x) *
          taylorExpCut k (ε * phi4Quartic V₄ x) := by
    ext t; simp [phi4CoupledPartition_def]
  rw [heq] at h1
  rw [partial1_def, h1.deriv.symm.trans h2.deriv]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [one_mul, inner_eVec_left]

theorem partial2_phi4CoupledPartition {k : ℕ} (hk : 1 ≤ k) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (ε : ℝ) {z : ParamSpace p}
    (hz : z ∈ posDefNegDomain p) (a b : Fin p) :
    partial2 (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w)) a b z =
      (1 / 2 : ℝ) * (N * ∫ x : FieldSpace p,
        (x a * x b) * Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x) *
          taylorExpCut k (ε * phi4Quartic V₄ x)) := by
  have h1 := hasDerivAt_coupledPartition_dir hk N V₄ ε hz (0, symBasisMat a b)
  have h2 := (hasDerivAt_integral_dir_coupled V₄ k ε hz (0, symBasisMat a b)
    (P := fun _ : FieldSpace p ↦ (1 : ℝ)) continuous_const ⟨1, 0, fun _ ↦ by simp⟩).const_mul N
  have heq : (fun t : ℝ ↦
      phi4CoupledPartition k N V₄ (ε, z + t • ((0 : FieldSpace p), symBasisMat a b))) =
      fun t ↦ N * ∫ x : FieldSpace p,
        (1 : ℝ) * Real.exp (⟪z.1 + t • 0, x⟫ + phi4Quadratic (z.2 + t • symBasisMat a b) x) *
          taylorExpCut k (ε * phi4Quartic V₄ x) := by
    ext t; simp [phi4CoupledPartition_def]
  rw [heq] at h1
  rw [partial2_def, h1.deriv.symm.trans h2.deriv, ← mul_assoc, mul_comm (1 / 2 : ℝ) N, mul_assoc]
  congr 1
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [phi4Quadratic_symBasisMat]; ring

theorem partial1_partial1_phi4CoupledPartition {k : ℕ} (hk : 2 ≤ k) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (ε : ℝ) {z : ParamSpace p}
    (hz : z ∈ posDefNegDomain p) (a b : Fin p) :
    partial1 (partial1 (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w)) a) b z =
      N * ∫ x : FieldSpace p,
        (x a * x b) * Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x) *
          taylorExpCut k (ε * phi4Quartic V₄ x) := by
  have hk1 : 1 ≤ k := by omega
  have hZ : ContDiffOn ℝ (1 + 1 : ℕ) (phi4CoupledPartition k N V₄)
      (Set.univ ×ˢ posDefNegDomain p) :=
    (contDiffOn_phi4CoupledPartition k N V₄).of_le (by exact_mod_cast hk)
  have hcd1 : ContDiffOn ℝ (1 : ℕ)
      (fun u : ℝ × ParamSpace p ↦ partial1 (fun w ↦ phi4CoupledPartition k N V₄ (u.1, w)) a u.2)
      (Set.univ ×ˢ posDefNegDomain p) :=
    contDiffOn_slice_partial1 (isOpen_univ.prod (isOpen_posDefNegDomain p)) hZ a
  have hdiff_p1 :
      DifferentiableAt ℝ (partial1 (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w)) a)
        z :=
    ((hcd1.contDiffAt ((isOpen_univ.prod (isOpen_posDefNegDomain p)).mem_nhds
      ⟨Set.mem_univ _, hz⟩)).differentiableAt one_ne_zero).comp z
      (hasFDerivAt_pair_right' ε z).differentiableAt
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • (eVec b, (0 : SymMat p))) (eVec b, 0) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (eVec b, (0 : SymMat p))).const_add z)
  have hz0 : z + (0 : ℝ) • (eVec b, (0 : SymMat p)) = z := by simp
  have hfd : HasFDerivAt
      (partial1 (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w)) a)
      (fderiv ℝ (partial1 (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w)) a) z)
      (z + (0 : ℝ) • (eVec b, (0 : SymMat p))) := by
    rw [hz0]; exact hdiff_p1.hasFDerivAt
  have h1 : HasDerivAt
      (fun t : ℝ ↦ partial1 (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w)) a
        (z + t • (eVec b, (0 : SymMat p))))
      (fderiv ℝ (partial1 (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w)) a) z
        (eVec b, 0)) 0 := by
    simpa only [Function.comp_def] using hfd.comp_hasDerivAt 0 hline
  have h1_ev := h1.congr_of_eventuallyEq ((hline.continuousAt.eventually_mem
    ((isOpen_posDefNegDomain p).mem_nhds (hz0.symm ▸ hz))).mono fun t ht ↦
      (partial1_phi4CoupledPartition hk1 N V₄ ε ht a).symm)
  have h2 := (hasDerivAt_integral_dir_coupled V₄ k ε hz (eVec b, 0)
    (P := fun x : FieldSpace p ↦ x a) (PiLp.continuous_apply 2 _ a)
    ⟨1, 1, fun x ↦ by
      rw [one_mul, pow_one]
      exact (PiLp.norm_apply_le x a).trans (by linarith [norm_nonneg x])⟩).const_mul N
  rw [partial1_def, h1_ev.deriv.symm.trans h2.deriv]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [inner_eVec_left]

/-- Coupled Schwinger PDE for `phi4CoupledPartition k N V₄` (`2 ≤ k`). -/
theorem partial2_phi4CoupledPartition_eq_half_partial1_partial1 {k : ℕ} (hk : 2 ≤ k) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (ε : ℝ) {z : ParamSpace p}
    (hz : z ∈ posDefNegDomain p) (a b : Fin p) :
    partial2 (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w)) a b z =
      (1 / 2 : ℝ) *
        partial1 (partial1 (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w)) a) b z := by
  rw [partial2_phi4CoupledPartition (by omega) N V₄ ε hz a b,
    partial1_partial1_phi4CoupledPartition hk N V₄ ε hz a b]

private lemma coupledSlice_isOpen (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (ε : ℝ) :
    IsOpen {w : ParamSpace p | (ε, w) ∈ coupledPosDomain k N V₄} :=
  (isOpen_coupledPosDomain k N V₄).preimage (continuous_const.prodMk continuous_id)

theorem partial1_phi4CoupledFreeEnergy {k : ℕ} (hk : 1 ≤ k) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {ε : ℝ} {z : ParamSpace p}
    (hz : (ε, z) ∈ coupledPosDomain k N V₄) (a : Fin p) :
    partial1 (fun w : ParamSpace p ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) a z =
      partial1 (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w)) a z /
        phi4CoupledPartition k N V₄ (ε, z) := by
  obtain ⟨hz1, hz2⟩ := (mem_coupledPosDomain_iff k N V₄ (ε, z)).mp hz
  have hZ_cd : ContDiffOn ℝ 1 (phi4CoupledPartition k N V₄) (Set.univ ×ˢ posDefNegDomain p) :=
    (contDiffOn_phi4CoupledPartition k N V₄).of_le (by exact_mod_cast hk)
  have hZ_diff :
      DifferentiableAt ℝ (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w)) z :=
    ((hZ_cd.contDiffAt ((isOpen_univ.prod (isOpen_posDefNegDomain p)).mem_nhds
      ⟨Set.mem_univ _, hz1⟩)).differentiableAt one_ne_zero).comp z
      (hasFDerivAt_pair_right' ε z).differentiableAt
  have hlog := hZ_diff.hasFDerivAt.log hz2.ne'
  rw [partial1_def, show (fun w : ParamSpace p ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) =
      fun w ↦ Real.log (phi4CoupledPartition k N V₄ (ε, w)) from
        funext fun w ↦ phi4CoupledFreeEnergy_def k N V₄ (ε, w),
    hlog.fderiv, smul_apply, smul_eq_mul, partial1_def, inv_mul_eq_div]

theorem partial2_phi4CoupledFreeEnergy {k : ℕ} (hk : 1 ≤ k) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {ε : ℝ} {z : ParamSpace p}
    (hz : (ε, z) ∈ coupledPosDomain k N V₄) (a b : Fin p) :
    partial2 (fun w : ParamSpace p ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) a b z =
      partial2 (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w)) a b z /
        phi4CoupledPartition k N V₄ (ε, z) := by
  obtain ⟨hz1, hz2⟩ := (mem_coupledPosDomain_iff k N V₄ (ε, z)).mp hz
  have hZ_cd : ContDiffOn ℝ 1 (phi4CoupledPartition k N V₄) (Set.univ ×ˢ posDefNegDomain p) :=
    (contDiffOn_phi4CoupledPartition k N V₄).of_le (by exact_mod_cast hk)
  have hZ_diff :
      DifferentiableAt ℝ (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w)) z :=
    ((hZ_cd.contDiffAt ((isOpen_univ.prod (isOpen_posDefNegDomain p)).mem_nhds
      ⟨Set.mem_univ _, hz1⟩)).differentiableAt one_ne_zero).comp z
      (hasFDerivAt_pair_right' ε z).differentiableAt
  have hlog := hZ_diff.hasFDerivAt.log hz2.ne'
  rw [partial2_def, show (fun w : ParamSpace p ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) =
      fun w ↦ Real.log (phi4CoupledPartition k N V₄ (ε, w)) from
        funext fun w ↦ phi4CoupledFreeEnergy_def k N V₄ (ε, w),
    hlog.fderiv, smul_apply, smul_eq_mul, partial2_def, inv_mul_eq_div]

theorem partial1_partial1_phi4CoupledFreeEnergy {k : ℕ} (hk : 2 ≤ k) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {ε : ℝ} {z : ParamSpace p}
    (hz : (ε, z) ∈ coupledPosDomain k N V₄) (a b : Fin p) :
    partial1 (partial1 (fun w : ParamSpace p ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) a) b z =
      partial1 (partial1 (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w)) a) b z /
          phi4CoupledPartition k N V₄ (ε, z) -
        partial1 (fun w : ParamSpace p ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) a z *
          partial1 (fun w : ParamSpace p ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) b z := by
  obtain ⟨hz1, hz2⟩ := (mem_coupledPosDomain_iff k N V₄ (ε, z)).mp hz
  have hk1 : 1 ≤ k := by omega
  have hop := coupledSlice_isOpen k N V₄ ε
  have hZ_cd : ContDiffOn ℝ 2 (phi4CoupledPartition k N V₄) (Set.univ ×ˢ posDefNegDomain p) :=
    (contDiffOn_phi4CoupledPartition k N V₄).of_le (by exact_mod_cast hk)
  have hp1_cd : ContDiffOn ℝ 1
      (fun u : ℝ × ParamSpace p ↦ partial1 (fun w ↦ phi4CoupledPartition k N V₄ (u.1, w)) a u.2)
      (Set.univ ×ˢ posDefNegDomain p) :=
    contDiffOn_slice_partial1 (isOpen_univ.prod (isOpen_posDefNegDomain p)) hZ_cd a
  have hp1_diff :
      DifferentiableAt ℝ (partial1 (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w)) a)
        z :=
    ((hp1_cd.contDiffAt ((isOpen_univ.prod (isOpen_posDefNegDomain p)).mem_nhds
      ⟨Set.mem_univ _, hz1⟩)).differentiableAt one_ne_zero).comp z
      (hasFDerivAt_pair_right' ε z).differentiableAt
  have hZ_diff :
      DifferentiableAt ℝ (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w)) z :=
    ((hZ_cd.contDiffAt ((isOpen_univ.prod (isOpen_posDefNegDomain p)).mem_nhds
      ⟨Set.mem_univ _, hz1⟩)).differentiableAt (by norm_num)).comp z
      (hasFDerivAt_pair_right' ε z).differentiableAt
  have hev : partial1 (fun w : ParamSpace p ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) a =ᶠ[𝓝 z]
      fun w ↦ partial1 (fun u : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, u)) a w *
        (phi4CoupledPartition k N V₄ (ε, w))⁻¹ := by
    filter_upwards [hop.mem_nhds hz] with w hw
    rw [partial1_phi4CoupledFreeEnergy hk1 N V₄ hw a, div_eq_mul_inv]
  have hinv_diff :
      DifferentiableAt ℝ (fun w : ParamSpace p ↦ (phi4CoupledPartition k N V₄ (ε, w))⁻¹) z :=
    hZ_diff.inv hz2.ne'
  have hinv_p1 : partial1 (fun w : ParamSpace p ↦ (phi4CoupledPartition k N V₄ (ε, w))⁻¹) b z =
      -partial1 (fun w : ParamSpace p ↦ phi4CoupledPartition k N V₄ (ε, w)) b z /
        (phi4CoupledPartition k N V₄ (ε, z)) ^ 2 := by
    have hfd := (hasFDerivAt_inv hz2.ne').comp z hZ_diff.hasFDerivAt
    have hfd' : fderiv ℝ (fun w : ParamSpace p ↦ (phi4CoupledPartition k N V₄ (ε, w))⁻¹) z =
        ContinuousLinearMap.toSpanSingleton ℝ (-(phi4CoupledPartition k N V₄ (ε, z) ^ 2)⁻¹) ∘SL
          fderiv ℝ (fun w ↦ phi4CoupledPartition k N V₄ (ε, w)) z := hfd.fderiv
    rw [partial1_def, hfd']
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, partial1_def]
    ring
  rw [partial1_congr_of_eventuallyEq hev b, partial1_mul hp1_diff hinv_diff, hinv_p1,
    partial1_phi4CoupledFreeEnergy hk1 N V₄ hz a, partial1_phi4CoupledFreeEnergy hk1 N V₄ hz b]
  have hZne : phi4CoupledPartition k N V₄ (ε, z) ≠ 0 := hz2.ne'
  field_simp [hZne]; ring

/-- Exact second Schwinger relation for `phi4CoupledFreeEnergy k N V₄` (`2 ≤ k`) on
`coupledPosDomain k N V₄`. -/
theorem partial2_phi4CoupledFreeEnergy_eq {k : ℕ} (hk : 2 ≤ k) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {ε : ℝ} {z : ParamSpace p}
    (hz : (ε, z) ∈ coupledPosDomain k N V₄) (a b : Fin p) :
    partial2 (fun w : ParamSpace p ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) a b z =
      (1 / 2 : ℝ) *
        (partial1 (partial1 (fun w : ParamSpace p ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) a) b z +
          partial1 (fun w : ParamSpace p ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) a z *
            partial1 (fun w : ParamSpace p ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)) b z) := by
  have hz1 : z ∈ posDefNegDomain p := ((mem_coupledPosDomain_iff k N V₄ (ε, z)).mp hz).1
  rw [partial2_phi4CoupledFreeEnergy (by omega) N V₄ hz a b,
    partial1_partial1_phi4CoupledFreeEnergy hk N V₄ hz a b,
    partial2_phi4CoupledPartition_eq_half_partial1_partial1 hk N V₄ ε hz1 a b]
  ring

/-- `HasSchwinger2Rel` for the fixed-`ε` slice of `phi4CoupledFreeEnergy k N V₄` (`2 ≤ k`). -/
theorem hasSchwinger2Rel_phi4CoupledFreeEnergy {k : ℕ} (hk : 2 ≤ k) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (ε : ℝ) :
    HasSchwinger2Rel (fun w : ParamSpace p ↦ phi4CoupledFreeEnergy k N V₄ (ε, w))
      {w : ParamSpace p | (ε, w) ∈ coupledPosDomain k N V₄} :=
  (HasSchwinger2Rel_iff _ _).mpr fun _ hz a b ↦ by
    simp only [paramG2_def, paramG1_def]
    exact partial2_phi4CoupledFreeEnergy_eq hk N V₄ hz a b

theorem hasDerivAt_coupling_integral_mul_exp_taylorExpCut
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (j : ℕ) (ε₀ : ℝ)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p)
    {P : FieldSpace p → ℝ} (hP_cont : Continuous P)
    (hP_poly : ∃ C M, ∀ x : FieldSpace p, |P x| ≤ C * (1 + ‖x‖) ^ M) :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ x : FieldSpace p,
        P x * Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x) *
          taylorExpCut (j + 1) (ε * phi4Quartic V₄ x))
      (∫ x : FieldSpace p,
        (P x * phi4Quartic V₄ x) * Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x) *
          taylorExpCut j (ε₀ * phi4Quartic V₄ x))
      ε₀ := by
  obtain ⟨C, M, hP⟩ := hP_poly
  obtain ⟨C₄, _, hq⟩ := abs_phi4Quartic_le V₄
  obtain ⟨K, _, hK⟩ :=
    abs_taylorExpCut_mul_phi4Quartic_poly V₄ j (show 0 ≤ |ε₀| + 1 by positivity)
  let bound : FieldSpace p → ℝ := fun x ↦
    (|C| * C₄ * K) * ((1 + ‖x‖) ^ (M + 4 + 4 * j) * Real.exp (phi4Action z.1 z.2 0 x))
  have hbound_int : Integrable bound volume := by
    simpa [bound] using (integrable_norm_pow_mul_exp_phi4Action isRepulsive4Tensor_zero hz
      (M + 4 + 4 * j)).const_mul (|C| * C₄ * K)
  let F : ℝ → FieldSpace p → ℝ := fun ε x ↦
    P x * Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x) *
      taylorExpCut (j + 1) (ε * phi4Quartic V₄ x)
  let F' : ℝ → FieldSpace p → ℝ := fun ε x ↦
    (P x * phi4Quartic V₄ x) * Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x) *
      taylorExpCut j (ε * phi4Quartic V₄ x)
  have hF0 : Integrable (F ε₀) volume :=
    integrable_mul_exp_taylorExpCut V₄ (j + 1) ε₀ hz hP_cont ⟨C, M, hP⟩
  have hF'0 : Integrable (F' ε₀) volume := by
    refine integrable_mul_exp_taylorExpCut V₄ j ε₀ hz
      (hP_cont.mul (continuous_phi4Quartic V₄)) ⟨|C| * C₄, M + 4, fun x ↦ ?_⟩
    rw [abs_mul]
    have hPx : |P x| ≤ |C| * (1 + ‖x‖) ^ M :=
      (hP x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    exact (mul_le_mul hPx (hq x) (abs_nonneg _) (by positivity)).trans_eq (by rw [pow_add]; ring)
  have hint := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (x₀ := ε₀) (bound := bound) (Metric.ball_mem_nhds ε₀ one_pos)
    (Filter.Eventually.of_forall fun ε ↦
      ((hP_cont.mul (Real.continuous_exp.comp
        ((continuous_const.inner continuous_id).add (continuous_phi4Quadratic z.2)))).mul
        ((continuous_taylorExpCut (j + 1)).comp
          (continuous_const.mul (continuous_phi4Quartic V₄)))).aestronglyMeasurable)
    hF0 hF'0.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ε hε ↦ by
      have hε_le : |ε| ≤ |ε₀| + 1 := by
        have hd : |ε - ε₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hε
        linarith [abs_sub_abs_le_abs_sub ε ε₀]
      have hPx : |P x| ≤ |C| * (1 + ‖x‖) ^ M :=
        (hP x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      have hKx := hK ε hε_le x
      have hact : ⟪z.1, x⟫ + phi4Quadratic z.2 x = phi4Action z.1 z.2 0 x := by
        simp [phi4Action_def, phi4Quartic_def]
      rw [Real.norm_eq_abs]
      calc |F' ε x| = |P x| * |phi4Quartic V₄ x| * |taylorExpCut j (ε * phi4Quartic V₄ x)| *
              Real.exp (phi4Action z.1 z.2 0 x) := by
            simp only [F', abs_mul, abs_of_pos (Real.exp_pos _), hact]; ring
        _ ≤ (|C| * (1 + ‖x‖) ^ M) * (C₄ * (1 + ‖x‖) ^ 4) * (K * (1 + ‖x‖) ^ (4 * j)) *
              Real.exp (phi4Action z.1 z.2 0 x) := by
            gcongr; exact hq x
        _ = bound x := by simp only [bound, pow_add]; ring)
    hbound_int
    (Filter.Eventually.of_forall fun x ε _ ↦ by
      have hcut := (hasDerivAt_taylorExpCut j (ε * phi4Quartic V₄ x)).comp ε
        ((hasDerivAt_id ε).mul_const (phi4Quartic V₄ x))
      have hmul := hcut.const_mul (P x * Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x))
      refine hmul.congr_deriv ?_
      simp only [F', mul_assoc]; ring)
  simpa [F, F'] using hint.2

/-- Exact second coupling derivative of `phi4CoupledPartition k N V₄` at `ε = 0` (`2 ≤ k`). -/
theorem deriv2_coupling_phi4CoupledPartition_zero {k : ℕ} (hk : 2 ≤ k) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {z : ParamSpace p}
    (hz : z ∈ posDefNegDomain p) :
    deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦ phi4CoupledPartition k N V₄ (ε, z)) s) 0 =
      N * ∫ x : FieldSpace p, phi4Quartic V₄ x ^ 2 * Real.exp (phi4Action z.1 z.2 0 x) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hev : (fun s : ℝ ↦ deriv (fun ε : ℝ ↦ phi4CoupledPartition (m + 2) N V₄ (ε, z)) s) =
      fun s ↦ N * ∫ x : FieldSpace p,
        phi4Quartic V₄ x * Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x) *
          taylorExpCut (m + 1) (s * phi4Quartic V₄ x) := by
    ext s; exact (hasDerivAt_coupling_phi4CoupledPartition (m + 1) N V₄ s hz).deriv
  obtain ⟨C₄, _, hq⟩ := abs_phi4Quartic_le V₄
  have hd := (hasDerivAt_coupling_integral_mul_exp_taylorExpCut V₄ m 0 hz
    (continuous_phi4Quartic V₄) ⟨C₄, 4, hq⟩).const_mul N
  rw [hev, hd.deriv]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [phi4Action_def, phi4Quartic_def, sq]

/-- First-order coupling derivative formula for `phi4CoupledFreeEnergy (k + 1) N V₄` at any
`(ε, z) ∈ coupledPosDomain (k + 1) N V₄`. -/
theorem deriv_coupling_phi4CoupledFreeEnergy_eq (k : ℕ) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {ε : ℝ} {z : ParamSpace p}
    (hz : (ε, z) ∈ coupledPosDomain (k + 1) N V₄) :
    deriv (fun t : ℝ ↦ phi4CoupledFreeEnergy (k + 1) N V₄ (t, z)) ε =
      (N * ∫ x : FieldSpace p,
        phi4Quartic V₄ x * Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x) *
          taylorExpCut k (ε * phi4Quartic V₄ x)) /
        phi4CoupledPartition (k + 1) N V₄ (ε, z) := by
  obtain ⟨hz1, hz2⟩ := (mem_coupledPosDomain_iff (k + 1) N V₄ (ε, z)).mp hz
  have hZ := hasDerivAt_coupling_phi4CoupledPartition k N V₄ ε hz1
  have hlog := hZ.log hz2.ne'
  rw [show (fun t : ℝ ↦ phi4CoupledFreeEnergy (k + 1) N V₄ (t, z)) =
      fun t ↦ Real.log (phi4CoupledPartition (k + 1) N V₄ (t, z)) from
        funext fun t ↦ phi4CoupledFreeEnergy_def (k + 1) N V₄ (t, z),
    hlog.deriv]

/-- Exact second coupling derivative of `phi4CoupledFreeEnergy k N V₄` at `ε = 0` (`2 ≤ k`):
`d²/dε² |_{ε=0} W_k(ε, z) = ⟨Φ₄²⟩₀ - ⟨Φ₄⟩₀²`. -/
theorem deriv2_coupling_phi4CoupledFreeEnergy_zero {k : ℕ} (hk : 2 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {z : ParamSpace p}
    (hz : z ∈ posDefNegDomain p) :
    deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦ phi4CoupledFreeEnergy k N V₄ (ε, z)) s) 0 =
      phi4Expect 0 z (fun x ↦ phi4Quartic V₄ x ^ 2) -
        (phi4Expect 0 z (phi4Quartic V₄)) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨δ, hδ, hpos⟩ := phi4CoupledPartition_pos_near_zero (m + 2) hN V₄ hz
  let f : ℝ → ℝ := fun ε ↦ phi4CoupledPartition (m + 2) N V₄ (ε, z)
  let f' : ℝ → ℝ := fun ε ↦ N * ∫ x : FieldSpace p,
    phi4Quartic V₄ x * Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x) *
      taylorExpCut (m + 1) (ε * phi4Quartic V₄ x)
  have hev : (fun ε : ℝ ↦ deriv (fun t : ℝ ↦ phi4CoupledFreeEnergy (m + 2) N V₄ (t, z)) ε) =ᶠ[𝓝 0]
      fun ε ↦ f' ε / f ε := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with ε hε
    exact deriv_coupling_phi4CoupledFreeEnergy_eq (m + 1) N V₄
      ((mem_coupledPosDomain_iff (m + 2) N V₄ (ε, z)).mpr ⟨hz, hpos ε hε⟩)
  have hf : HasDerivAt f (f' 0) 0 := hasDerivAt_coupling_phi4CoupledPartition (m + 1) N V₄ 0 hz
  obtain ⟨C₄, _, hq⟩ := abs_phi4Quartic_le V₄
  have hf'_raw : HasDerivAt f' (N * ∫ x : FieldSpace p,
      (phi4Quartic V₄ x * phi4Quartic V₄ x) *
        Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x) *
        taylorExpCut m ((0 : ℝ) * phi4Quartic V₄ x)) 0 :=
    (hasDerivAt_coupling_integral_mul_exp_taylorExpCut V₄ m 0 hz
      (continuous_phi4Quartic V₄) ⟨C₄, 4, hq⟩).const_mul N
  have hf' : HasDerivAt f' (N * ∫ x : FieldSpace p,
      phi4Quartic V₄ x ^ 2 * Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x)) 0 := by
    refine hf'_raw.congr_deriv (congrArg (N * ·) (MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun x ↦ ?_)))
    simp [sq]
  have hf0_ne : f 0 ≠ 0 := by
    simpa [f, phi4CoupledPartition_zero_coupling] using
      phi4Partition_ne_zero hN isRepulsive4Tensor_zero hz
  have hdiv : HasDerivAt (fun ε : ℝ ↦ f' ε / f ε)
      (((N * ∫ x : FieldSpace p,
          phi4Quartic V₄ x ^ 2 * Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x)) * f 0 -
          f' 0 * f' 0) / f 0 ^ 2) 0 :=
    hf'.div hf hf0_ne
  rw [hev.deriv_eq, hdiv.deriv]
  have hf0_eq : f 0 = phi4Partition N 0 z := phi4CoupledPartition_zero_coupling (m + 2) N V₄ z
  have hf'0_eq : f' 0 / f 0 = phi4Expect 0 z (phi4Quartic V₄) := by
    rw [hf0_eq, phi4Expect_eq_div_phi4Partition hN.ne']
    simp [f', phi4Action_def, phi4Quartic_def]
  have hf''0_eq :
      (N * ∫ x : FieldSpace p,
          phi4Quartic V₄ x ^ 2 * Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x)) / f 0 =
        phi4Expect 0 z (fun x ↦ phi4Quartic V₄ x ^ 2) := by
    rw [hf0_eq, phi4Expect_eq_div_phi4Partition hN.ne']
    simp [phi4Action_def, phi4Quartic_def]
  calc ((N * ∫ x : FieldSpace p,
          phi4Quartic V₄ x ^ 2 * Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x)) * f 0 -
          f' 0 * f' 0) / f 0 ^ 2
      = (N * ∫ x : FieldSpace p,
          phi4Quartic V₄ x ^ 2 * Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x)) / f 0 -
          (f' 0 / f 0) ^ 2 := by
        field_simp [hf0_ne]
    _ = phi4Expect 0 z (fun x ↦ phi4Quartic V₄ x ^ 2) - (phi4Expect 0 z (phi4Quartic V₄)) ^ 2 := by
        rw [hf''0_eq, hf'0_eq]

/-- Exact centered (`V₁ = 0`) second coupling derivative `(1 / 2) * d²/dε² |_{ε=0} W_k(ε, 0, V₂)`
matching row 3 of `Fig. 1` (`1/16` triple-bubble + `1/48` watermelon). -/
theorem deriv2_coupling_phi4CoupledFreeEnergy_zero_v1_zero {k : ℕ} (hk : 2 ≤ k) {N : ℝ}
    (hN : 0 < N) {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) :
    let G₀ := (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹
    (1 / 2 : ℝ) *
        deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦ phi4CoupledFreeEnergy k N V₄ (ε, (0, V₂))) s) 0 =
      (1 / 16 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a b e f * G₀ e f * G₀ a c * G₀ b d * V₄ c d g h * G₀ g h +
        (1 / 48 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a b c d * G₀ a e * G₀ b f * G₀ c g * G₀ d h * V₄ e f g h := by
  intro G₀
  rw [deriv2_coupling_phi4CoupledFreeEnergy_zero hk hN V₄ hV₂,
    phi4Expect_quartic_sq_sub_sq_gaussian_zero hV₂ hV₄]
  ring

/-- Full 8-diagram expansion of `(1 / 2) * d²/dε² |_{ε=0} W_k(ε, V₁, V₂)` (`2 ≤ k`) matching
all `O(V₄²)` vacuum diagrams of `Fig. 1` (`1/72, 1/16, 1/12, 1/8, 1/8, 1/12, 1/16, 1/48`, repairing
the 4-leg tadpole coefficient `1/16 → 1/12`). -/
theorem half_deriv2_coupling_phi4CoupledFreeEnergy_zero {k : ℕ} (hk : 2 ≤ k) {N : ℝ}
    (hN : 0 < N) {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) :
    let G₀ := (-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹
    let μ := G₀.toEuclideanLin z.1
    (1 / 2 : ℝ) *
        deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦ phi4CoupledFreeEnergy k N V₄ (ε, z)) s) 0 =
      (1 / 72 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a b c d * V₄ e f g h * μ a * μ b * μ c * μ e * μ f * μ g * G₀ d h +
        (1 / 16 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a b c d * V₄ e f g h * μ a * μ b * μ e * μ f * G₀ c g * G₀ d h +
        (1 / 12 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a b c d * V₄ e f g h * μ a * μ b * μ c * μ e * G₀ d f * G₀ g h +
        ((1 / 8 : ℝ) * ∑ a : Fin p, ∑ e : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
              V₄ a b c d * V₄ e f g h * G₀ b c * G₀ d f * G₀ g h * μ a * μ e +
          (1 / 8 : ℝ) * ∑ a : Fin p, ∑ e : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
              V₄ a e c d * V₄ b f g h * G₀ c b * G₀ d f * G₀ g h * μ a * μ e +
          (1 / 12 : ℝ) * ∑ a : Fin p, ∑ e : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
              V₄ a b c d * V₄ e f g h * G₀ b f * G₀ c g * G₀ d h * μ a * μ e) +
        ((1 / 16 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
              V₄ a b e f * G₀ e f * G₀ a c * G₀ b d * V₄ c d g h * G₀ g h +
          (1 / 48 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
              V₄ a b c d * G₀ a e * G₀ b f * G₀ c g * G₀ d h * V₄ e f g h) := by
  intro G₀ μ
  rw [deriv2_coupling_phi4CoupledFreeEnergy_zero hk hN V₄ hz]
  exact halfVar_phi4Quartic_gaussian hV₄ hz

/-- Right-hand coupling derivative at `t = 0` of the repulsive path-integral free energy
`phi4FreeEnergy N (fun a b c d ↦ t * V₄ a b c d) z`, coinciding with
`deriv_coupling_phi4CoupledFreeEnergy_zero`. -/
theorem hasDerivWithinAt_phi4FreeEnergy_smul_zero {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) :
    HasDerivWithinAt
      (fun t : ℝ ↦ phi4FreeEnergy N (fun a b c d ↦ t * V₄ a b c d) z)
      (phi4Expect 0 z (phi4Quartic V₄)) (Ici 0) 0 := by
  have hZ := hasDerivAt_coupling_phi4CoupledPartition 0 N V₄ 0 hz
  have hZ_ne : phi4CoupledPartition 1 N V₄ (0, z) ≠ 0 := by
    rw [phi4CoupledPartition_zero_coupling]
    exact phi4Partition_ne_zero hN isRepulsive4Tensor_zero hz
  have hW := (hZ.log hZ_ne).hasDerivWithinAt (s := Ici 0)
  have heq : Set.EqOn
      (fun t : ℝ ↦ phi4FreeEnergy N (fun a b c d ↦ t * V₄ a b c d) z)
      (fun t : ℝ ↦ Real.log (phi4CoupledPartition 1 N V₄ (t, z))) (Ici 0) := fun t ht ↦ by
    dsimp only
    rw [← phi4CoupledFreeEnergy_def, phi4CoupledFreeEnergy_eq_of_nonneg 1 N hV₄ ht z]
  refine (hW.congr heq (heq Set.self_mem_Ici)).congr_deriv ?_
  rw [phi4CoupledPartition_zero_coupling, phi4Expect_eq_div_phi4Partition hN.ne']
  simp [phi4Action_def, phi4Quartic_def]

end CoupledFreeEnergySecondOrder

end Papers.arxiv_2305_16050
