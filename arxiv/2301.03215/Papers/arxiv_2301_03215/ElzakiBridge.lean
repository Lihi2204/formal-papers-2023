module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourav Arora, Rajesh Kumar, Youcef Mammeri,
   "Elzaki Transform Based Accelerated Homotopy Perturbation Method for Multi-dimensional
   Smoluchowski's Coagulation and Coupled Coagulation-fragmentation Equations",
   arXiv:2301.03215v1, https://arxiv.org/abs/2301.03215. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.03215/README.md.
-/

public import Papers.arxiv_2301_03215.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Elzaki--Volterra Inverse Bridge, Lerch Uniqueness, and Literal Recursion Witnesses

This module connects the operational inverse-Elzaki step $E^{-1}\{v^n E[\cdot]\}$ used in
`files/HPM.tex` (Table 2) and `files/AHPETM.tex` of Gourav Arora, Rajesh Kumar, and Youcef Mammeri
(`arXiv:2301.03215v1`) to the causal iterated Volterra operator `ElzakiTransform.iteratedVolterra`,
establishes Lerch-type uniqueness on $(0, \infty)$ for the $n$-fold inverse Elzaki relation,
computes the forward Elzaki transforms of the AHPETM recursion components, and formalizes
concrete counterexamples to three literal formula discrepancies in Section 4 (`files/AHPETM.tex`).

## Main declarations

- **Elzaki--Volterra bridge & Lerch uniqueness**:
  `continuousOn_iteratedVolterra_of_elzakiIntegrableOn`,
  `eqOn_iteratedVolterra_of_elzakiTransform_eq`,
  `elzakiTransform_ahpetmGeneralTerm_one`,
  `elzakiTransform_ahpetmGeneralTerm_succ_succ`,
  `integrableOn_elzakiIntegrand_of_mem_elzakiSetA`.
- **Section 4 literal formula discrepancy witnesses**:
  `elzaki_fe_transformed_literal_discrepancy`,
  `sce_literal_sum_to_n_vanishes`,
  `sce_literal_agg_iterations_discrepancy`,
  `sce_literal_outside_vE_discrepancy`,
  `sce_literal_H_sign_flip_discrepancy`,
  `fe_literal_vx_not_integrable`,
  `ccfe_literal_agg_break_iterations_discrepancy`.
-/

@[expose] public section

namespace Papers.arxiv_2301_03215

open Filter Function MeasureTheory Set Topology

/-! ### 1. Elzaki--Volterra Inverse Bridge and Lerch Uniqueness -/

section ElzakiVolterraBridge

private lemma continuousOn_iteratedVolterra_of_pos_scale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 1 ≤ n) {f : ℝ → E} {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hint : IntegrableOn (fun t ↦ Real.exp (-t / v₀) • f t) (Ioi 0)) :
    ContinuousOn (ElzakiTransform.iteratedVolterra n f) (Ioi 0) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [ElzakiTransform.iteratedVolterra_succ, ElzakiTransform.iteratedVolterra_zero]
    exact ElzakiTransform.continuousOn_volterraIntegral_of_elzakiIntegrableOn hint
  | succ m _ _ =>
    rw [ElzakiTransform.iteratedVolterra_succ]
    exact ElzakiTransform.continuousOn_volterraIntegral_of_elzakiIntegrableOn
      (ElzakiTransform.integrableOn_elzakiIntegrand_iteratedVolterra m hv₀ hint)

/-- Continuity on $(0, \infty)$ of the $n$-fold iterated Volterra integral ($n \ge 1$) of any
Elzaki-integrable function. -/
theorem continuousOn_iteratedVolterra_of_elzakiIntegrableOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 1 ≤ n) {f : ℝ → E} {v₀ : ℝ}
    (hint : IntegrableOn (fun t ↦ Real.exp (-t / v₀) • f t) (Ioi 0)) :
    ContinuousOn (ElzakiTransform.iteratedVolterra n f) (Ioi 0) := by
  rcases lt_or_ge 0 v₀ with hv₀ | hv₀
  · exact continuousOn_iteratedVolterra_of_pos_scale hn hv₀ hint
  · have h_unit : IntegrableOn (fun t ↦ Real.exp (-t / 1) • f t) (Ioi 0) := by
      have heq : (fun t ↦ Real.exp (-t / 1) • f t) =
          fun t ↦ Real.exp (t / v₀ - t / 1) • (Real.exp (-t / v₀) • f t) := funext fun t ↦ by
        rw [smul_smul, ← Real.exp_add]; congr 2; ring
      have h_meas : AEStronglyMeasurable (fun t ↦ Real.exp (-t / 1) • f t)
          (volume.restrict (Ioi 0)) := by
        rw [heq]
        exact (Continuous.aestronglyMeasurable (by fun_prop)).smul hint.aestronglyMeasurable
      refine hint.norm.mono' h_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [congr_fun heq t, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (t / v₀ - t / 1) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have h1 : t / v₀ ≤ 0 := div_nonpos_of_nonneg_of_nonpos (mem_Ioi.mp ht).le hv₀
        linarith [mem_Ioi.mp ht]
      nlinarith [norm_nonneg (Real.exp (-t / v₀) • f t)]
    exact continuousOn_iteratedVolterra_of_pos_scale hn zero_lt_one h_unit

/-- Lerch-type uniqueness for the $n$-fold inverse Elzaki relation ($n \ge 1$): if $h$ is
continuous on $(0, \infty)$ and satisfies $\mathcal{E}[h](v) = v^n \mathcal{E}[f](v)$ on
$(0, v_0)$ ($v_0 > 0$), then $h$ coincides with $V^n f$ on $(0, \infty)$. -/
theorem eqOn_iteratedVolterra_of_elzakiTransform_eq
    {n : ℕ} (hn : 1 ≤ n) {h f : ℝ → ℝ} {v₀ : ℝ}
    (hh_cont : ContinuousOn h (Ioi 0)) (hv₀ : 0 < v₀)
    (hh_int : IntegrableOn (fun t ↦ Real.exp (-t / v₀) * h t) (Ioi 0))
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-t / v₀) * f t) (Ioi 0))
    (heq : ∀ v ∈ Ioo 0 v₀,
      ElzakiTransform.elzakiTransform h v = v ^ n * ElzakiTransform.elzakiTransform f v) :
    EqOn h (ElzakiTransform.iteratedVolterra n f) (Ioi 0) := by
  let v₁ : ℝ := v₀ / 2
  have hv₁_pos : 0 < v₁ := half_pos hv₀
  have hv₁_le : v₁ ≤ v₀ := half_le_self hv₀.le
  have hh_int₁ : IntegrableOn (fun t ↦ Real.exp (-t / v₁) * h t) (Ioi 0) :=
    ElzakiTransform.integrableOn_elzakiIntegrand_of_le hv₁_pos hv₁_le hh_int
  have hf_int₁ : IntegrableOn (fun t ↦ Real.exp (-t / v₁) * f t) (Ioi 0) :=
    ElzakiTransform.integrableOn_elzakiIntegrand_of_le hv₁_pos hv₁_le hf_int
  have hVn_int₁ : IntegrableOn
      (fun t ↦ Real.exp (-t / v₁) * ElzakiTransform.iteratedVolterra n f t) (Ioi 0) :=
    ElzakiTransform.integrableOn_elzakiIntegrand_iteratedVolterra n hv₁_pos hf_int₁
  refine ElzakiTransform.eqOn_of_elzakiTransform_eq hh_cont
    (continuousOn_iteratedVolterra_of_elzakiIntegrableOn hn hf_int₁)
    hv₁_pos hh_int₁ hVn_int₁ fun v hv ↦ ?_
  have hv_oo : v ∈ Ioo 0 v₀ := ⟨hv.1, hv.2.trans_lt (half_lt_self hv₀)⟩
  rw [heq v hv_oo,
    ElzakiTransform.elzakiTransform_iteratedVolterra_of_integrableOn n hv.1
      (ElzakiTransform.integrableOn_elzakiIntegrand_of_le hv.1 hv.2 hf_int₁),
    smul_eq_mul]

/-- Forward Elzaki transform of the first repaired AHPETM component $v_1(x, \cdot)$ at scale
$v > 0$. -/
theorem elzakiTransform_ahpetmGeneralTerm_one {α : Type*} (n : ℕ)
    (L N : (α → ℝ → ℝ) → α → ℝ → ℝ) (b : α → ℝ) (g : ℕ → α → ℝ) (x : α) {v : ℝ}
    (hv : 0 < v)
    (hint : IntegrableOn
      (fun t ↦ Real.exp (-t / v) *
        (b x - L (ahpetmGeneralTerm n L N b g 0) x t -
          accelHePoly N (ahpetmGeneralTerm n L N b g) 0 x t)) (Ioi 0)) :
    ElzakiTransform.elzakiTransform (ahpetmGeneralTerm n L N b g 1 x) v =
      (∑ k ∈ (Finset.range n).erase 0, v ^ (k + 2) * g k x) +
        v ^ n * ElzakiTransform.elzakiTransform
          (fun s ↦ b x - L (ahpetmGeneralTerm n L N b g 0) x s -
            accelHePoly N (ahpetmGeneralTerm n L N b g) 0 x s) v := by
  let stage : ℝ → ℝ := fun s ↦ b x - L (ahpetmGeneralTerm n L N b g 0) x s -
    accelHePoly N (ahpetmGeneralTerm n L N b g) 0 x s
  let poly : ℝ → ℝ := fun t ↦ ∑ k ∈ (Finset.range n).erase 0, t ^ k / (Nat.factorial k : ℝ) * g k x
  have hv1_eq : ahpetmGeneralTerm n L N b g 1 x = poly + ElzakiTransform.iteratedVolterra n stage :=
    funext fun t ↦ ahpetmGeneralTerm_one n L N b g x t
  have hterm_int : ∀ k ∈ (Finset.range n).erase 0,
      IntegrableOn (fun t ↦ Real.exp (-t / v) • (t ^ k / (Nat.factorial k : ℝ) * g k x))
        (Ioi 0) := fun k _ ↦ by
    have hpow := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k (one_div_pos.mpr hv)).const_mul
      (g k x / (Nat.factorial k : ℝ))
    have hcongr : (fun t : ℝ ↦ (g k x / (Nat.factorial k : ℝ)) *
          (t ^ k * Real.exp (-((1 / v) * t)))) =
        fun t : ℝ ↦ Real.exp (-t / v) • (t ^ k / (Nat.factorial k : ℝ) * g k x) :=
      funext fun t ↦ by
        simp only [smul_eq_mul]
        have harg : -((1 / v) * t) = -t / v := by ring
        rw [harg]; ring
    rwa [hcongr] at hpow
  have hpoly_int : IntegrableOn (fun t ↦ Real.exp (-t / v) • poly t) (Ioi 0) := by
    have hcongr : (fun t ↦ Real.exp (-t / v) • poly t) =
        fun t ↦ ∑ k ∈ (Finset.range n).erase 0,
          Real.exp (-t / v) • (t ^ k / (Nat.factorial k : ℝ) * g k x) :=
      funext fun t ↦ by simp [poly, Finset.mul_sum]
    rw [hcongr]
    exact integrable_finsetSum _ hterm_int
  have hvolt_int : IntegrableOn
      (fun t ↦ Real.exp (-t / v) • ElzakiTransform.iteratedVolterra n stage t) (Ioi 0) :=
    ElzakiTransform.integrableOn_elzakiIntegrand_iteratedVolterra n hv hint
  rw [hv1_eq, ElzakiTransform.elzakiTransform_add hpoly_int hvolt_int,
    ElzakiTransform.elzakiTransform_finset_sum _ hterm_int,
    ElzakiTransform.elzakiTransform_iteratedVolterra_of_integrableOn n hv hint, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrew : (fun t : ℝ ↦ t ^ k / (Nat.factorial k : ℝ) * g k x) =
      fun t : ℝ ↦ (g k x / (Nat.factorial k : ℝ)) * t ^ k := funext fun _ ↦ by ring
  have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hrew, ElzakiTransform.elzakiTransform_const_mul, ElzakiTransform.elzakiTransform_pow k hv]
  field_simp [hfac_ne]

/-- Forward Elzaki transform of the higher repaired AHPETM components $v_{m+2}(x, \cdot)$
($m \ge 0$) at scale $v > 0$. -/
theorem elzakiTransform_ahpetmGeneralTerm_succ_succ {α : Type*} (n : ℕ)
    (L N : (α → ℝ → ℝ) → α → ℝ → ℝ) (b : α → ℝ) (g : ℕ → α → ℝ) (m : ℕ) (x : α) {v : ℝ}
    (hv : 0 < v)
    (hint : IntegrableOn
      (fun t ↦ Real.exp (-t / v) *
        (L (ahpetmGeneralTerm n L N b g (m + 1)) x t +
          accelHePoly N (ahpetmGeneralTerm n L N b g) (m + 1) x t)) (Ioi 0)) :
    ElzakiTransform.elzakiTransform (ahpetmGeneralTerm n L N b g (m + 2) x) v =
      -(v ^ n * ElzakiTransform.elzakiTransform
        (fun s ↦ L (ahpetmGeneralTerm n L N b g (m + 1)) x s +
          accelHePoly N (ahpetmGeneralTerm n L N b g) (m + 1) x s) v) := by
  have hvm2 : ahpetmGeneralTerm n L N b g (m + 2) x =
      -ElzakiTransform.iteratedVolterra n
        (fun s ↦ L (ahpetmGeneralTerm n L N b g (m + 1)) x s +
          accelHePoly N (ahpetmGeneralTerm n L N b g) (m + 1) x s) :=
    funext fun t ↦ ahpetmGeneralTerm_succ_succ n L N b g m x t
  rw [hvm2, ElzakiTransform.elzakiTransform_neg,
    ElzakiTransform.elzakiTransform_iteratedVolterra_of_integrableOn n hv hint, smul_eq_mul]

/-- Every measurable function in `elzakiSetA` has an integrable Elzaki integrand on $(0, \infty)$
for all $v \in (0, k)$ for some $k > 0$. -/
theorem integrableOn_elzakiIntegrand_of_mem_elzakiSetA {f : ℝ → ℝ}
    (hf : f ∈ elzakiSetA) (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0))) :
    ∃ k > 0, ∀ v ∈ Ioo 0 k, IntegrableOn (fun t ↦ Real.exp (-t / v) * f t) (Ioi 0) := by
  rw [mem_elzakiSetA_iff] at hf
  rcases hf.isExponentialOrder with ⟨_, _, k, hk, hbd⟩
  exact ⟨k, hk, fun v hv ↦
    ElzakiTransform.integrableOn_elzakiIntegrand_of_exp_bound hf_meas hv.1 hv.2 fun t ht ↦
      hbd t ht.le⟩

end ElzakiVolterraBridge

/-! ### 2. Literal Formula Discrepancy Witnesses -/

section LiteralFormulaWitnesses

/-- Witness that omitting the factor $v$ multiplying the right-hand Elzaki transform in
`\eqref{breakage_transformed}` (`files/AHPETM.tex:31`) fails on the genuine pure-fragmentation PDE
solution $u(x, t) = (1 + t)^2 \mathrm{e}^{-(1 + t) x}$ ($B(x, y) = 2 / y$, $S(x) = x$), with
$u(1, \cdot) \in A$, at $x = 1$ and $v = 1 / 2$
($\frac{17}{54}\mathrm{e}^{-1} \ne \frac{41}{108}\mathrm{e}^{-1}$). -/
theorem elzaki_fe_transformed_literal_discrepancy :
    let B : ℝ → ℝ → ℝ := fun _ y ↦ 2 / y
    let S : ℝ → ℝ := fun x ↦ x
    let u : ℝ → ℝ → ℝ := fun x t ↦ (1 + t) ^ 2 * Real.exp (-(1 + t) * x)
    (∀ x > 0, ∀ t > 0, deriv (u x) t = breakageOp B S (fun y ↦ u y t) x) ∧
      u 1 ∈ elzakiSetA ∧
      ElzakiTransform.elzakiTransform (u 1) (1 / 2) ≠
        (1 / 2) ^ 2 * u 1 0 +
          ElzakiTransform.elzakiTransform
            (fun t ↦ breakageOp B S (fun y ↦ u y t) 1) (1 / 2) := by
  intro B S u
  have hderiv_u : ∀ x t : ℝ,
      HasDerivAt (u x)
        (2 * (1 + t) * Real.exp (-(1 + t) * x) - x * (1 + t) ^ 2 * Real.exp (-(1 + t) * x)) t := by
    intro x t
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2) (2 * (1 + t)) t := by
      have hp := hlin.pow 2
      exact (hp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by norm_num)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 + s) * x))
        (Real.exp (-(1 + t) * x) * (-x)) t := by
      have harg : HasDerivAt (fun s : ℝ ↦ -(1 + s) * x) (-x) t := by
        have hneg := (hlin.neg.mul_const x).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        exact hneg.congr_deriv (by ring)
      exact harg.exp
    exact ((h1.mul h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by ring)
  have hpde : ∀ x > 0, ∀ t > 0, deriv (u x) t = breakageOp B S (fun y ↦ u y t) x := by
    intro x hx t ht
    have ht1 : 0 < 1 + t := by linarith
    have hgain : breakageGainOp B S (fun y ↦ u y t) x =
        2 * (1 + t) * Real.exp (-(1 + t) * x) := by
      rw [breakageGainOp_apply]
      have hcongr : EqOn (fun y : ℝ ↦ B x y * S y * u y t)
          (fun y : ℝ ↦ 2 * (1 + t) ^ 2 * Real.exp (-(1 + t) * y)) (Ioi x) := fun y hy ↦ by
        dsimp only [B, S, u]
        have hy_pos : 0 < y := hx.trans hy
        field_simp [hy_pos.ne']
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        integral_exp_mul_Ioi (by linarith : -(1 + t) < 0) x]
      field_simp [ht1.ne']
    rw [(hderiv_u x t).deriv, breakageOp_apply, hgain, breakageLossOp_apply]
    dsimp only [S, u]; ring
  have hu_mem : u 1 ∈ elzakiSetA := by
    rw [mem_elzakiSetA_iff, ElzakiTransform.isTwoSidedElzakiClass_iff]
    refine ⟨1, zero_lt_one, 1 / 3, by norm_num, 1, zero_lt_one, ?_, ?_⟩
    · intro t ht
      dsimp only [u]
      rw [mul_one, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _),
        abs_of_nonpos ht, one_mul]
      have hsq : (1 + t) ^ 2 ≤ Real.exp (2 * (-t)) := by
        have habs : |1 + t| ≤ 1 + (-t) := abs_le.mpr ⟨by linarith, by linarith⟩
        have hle : |1 + t| ≤ Real.exp (-t) := habs.trans (by linarith [Real.add_one_le_exp (-t)])
        calc (1 + t) ^ 2 = |1 + t| ^ 2 := (sq_abs _).symm
          _ ≤ (Real.exp (-t)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
          _ = Real.exp (2 * (-t)) := by rw [sq, ← Real.exp_add]; congr 1; ring
      have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      calc (1 + t) ^ 2 * Real.exp (-(1 + t))
          ≤ Real.exp (2 * (-t)) * Real.exp (-(1 + t)) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
        _ = Real.exp (-1) * Real.exp (-t / (1 / 3)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ < 1 * Real.exp (-t / (1 / 3)) := mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos _)
        _ = Real.exp (-t / (1 / 3)) := one_mul _
    · intro t ht
      dsimp only [u]
      rw [mul_one, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _),
        abs_of_nonneg ht, one_mul, div_one]
      have hsq : (1 + t) ^ 2 ≤ Real.exp (2 * t) := by
        have hle : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
        calc (1 + t) ^ 2 ≤ (Real.exp t) ^ 2 := pow_le_pow_left₀ (by linarith) hle 2
          _ = Real.exp (2 * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
      have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      calc (1 + t) ^ 2 * Real.exp (-(1 + t))
          ≤ Real.exp (2 * t) * Real.exp (-(1 + t)) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
        _ = Real.exp (-1) * Real.exp t := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ < 1 * Real.exp t := mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos _)
        _ = Real.exp t := one_mul _
  refine ⟨hpde, hu_mem, ?_⟩
  let p : ℕ → ℝ → ℝ := fun m t ↦ t ^ m * Real.exp (-t)
  have hpow_int : ∀ m : ℕ,
      IntegrableOn (fun t : ℝ ↦ Real.exp (-t / (1 / 2 : ℝ)) • p m t) (Ioi 0) :=
    fun m ↦ by
      have heq : (fun t : ℝ ↦ Real.exp (-t / (1 / 2 : ℝ)) • p m t) =
          fun t : ℝ ↦ t ^ m * Real.exp (-(3 * t)) := funext fun t ↦ by
        simp only [p, smul_eq_mul]
        rw [show Real.exp (-t / (1 / 2 : ℝ)) * (t ^ m * Real.exp (-t)) =
            t ^ m * (Real.exp (-t / (1 / 2 : ℝ)) * Real.exp (-t)) by ring, ← Real.exp_add]
        congr 2; ring
      rw [heq]
      exact TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi m (by norm_num : (0 : ℝ) < 3)
  have hpow_eval : ∀ m : ℕ,
      ElzakiTransform.elzakiTransform (p m) (1 / 2) =
        (1 / 2 : ℝ) * ((Nat.factorial m : ℝ) / (3 : ℝ) ^ (m + 1)) := fun m ↦ by
    rw [ElzakiTransform.elzakiTransform_apply, smul_eq_mul]
    congr 1
    have heq : (fun t : ℝ ↦ Real.exp (-t / (1 / 2 : ℝ)) • p m t) =
        fun t : ℝ ↦ t ^ m * Real.exp (-(3 * t)) := funext fun t ↦ by
      simp only [p, smul_eq_mul]
      rw [show Real.exp (-t / (1 / 2 : ℝ)) * (t ^ m * Real.exp (-t)) =
          t ^ m * (Real.exp (-t / (1 / 2 : ℝ)) * Real.exp (-t)) by ring, ← Real.exp_add]
      congr 2; ring
    rw [heq, TauCeti.integral_pow_mul_exp_neg_mul_Ioi m (by norm_num : (0 : ℝ) < 3)]
  have h2p1_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t / (1 / 2 : ℝ)) • ((2 : ℝ) • p 1) t)
      (Ioi 0) := by
    have heq : (fun t : ℝ ↦ Real.exp (-t / (1 / 2 : ℝ)) • ((2 : ℝ) • p 1) t) =
        fun t : ℝ ↦ (2 : ℝ) • (Real.exp (-t / (1 / 2 : ℝ)) • p 1 t) := funext fun t ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]
    exact (hpow_int 1).smul (2 : ℝ)
  have h01_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t / (1 / 2 : ℝ)) • (p 0 + (2 : ℝ) • p 1) t) (Ioi 0) := by
    have heq : (fun t : ℝ ↦ Real.exp (-t / (1 / 2 : ℝ)) • (p 0 + (2 : ℝ) • p 1) t) =
        (fun t : ℝ ↦ Real.exp (-t / (1 / 2 : ℝ)) • p 0 t) +
          fun t : ℝ ↦ Real.exp (-t / (1 / 2 : ℝ)) • ((2 : ℝ) • p 1) t := funext fun t ↦ by
      simp only [Pi.add_apply, smul_add]
    rw [heq]
    exact (hpow_int 0).add h2p1_int
  have h_lhs : ElzakiTransform.elzakiTransform (u 1) (1 / 2) = (17 / 54 : ℝ) * Real.exp (-1) := by
    have hu_eq : u 1 = Real.exp (-1) • (p 0 + (2 : ℝ) • p 1 + p 2) := funext fun t ↦ by
      simp only [u, p, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have hexp : Real.exp (-(1 + t) * 1) = Real.exp (-1) * Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [hu_eq, ElzakiTransform.elzakiTransform_smul, smul_eq_mul,
      ElzakiTransform.elzakiTransform_add h01_int (hpow_int 2),
      ElzakiTransform.elzakiTransform_add (hpow_int 0) h2p1_int,
      ElzakiTransform.elzakiTransform_smul, smul_eq_mul,
      hpow_eval 0, hpow_eval 1, hpow_eval 2]
    norm_num [Nat.factorial]; ring
  have h_brk_elz : ElzakiTransform.elzakiTransform
      (fun t ↦ breakageOp B S (fun y ↦ u y t) 1) (1 / 2) = (7 / 54 : ℝ) * Real.exp (-1) := by
    have hcongr : ElzakiTransform.elzakiTransform
        (fun t ↦ breakageOp B S (fun y ↦ u y t) 1) (1 / 2) =
        ElzakiTransform.elzakiTransform (Real.exp (-1) • (p 0 - p 2)) (1 / 2) := by
      simp only [ElzakiTransform.elzakiTransform_apply]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [← hpde 1 zero_lt_one t ht, (hderiv_u 1 t).deriv]
      simp only [p, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hexp : Real.exp (-(1 + t) * 1) = Real.exp (-1) * Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [hcongr, ElzakiTransform.elzakiTransform_smul, smul_eq_mul,
      ElzakiTransform.elzakiTransform_sub (hpow_int 0) (hpow_int 2),
      hpow_eval 0, hpow_eval 2]
    norm_num [Nat.factorial]; ring
  have hu0 : u 1 0 = Real.exp (-1) := by dsimp only [u]; norm_num
  rw [h_lhs, h_brk_elz, hu0]
  linarith [Real.exp_pos (-1 : ℝ)]

/-- Subtracting $\sum_{i=0}^n H_i$ in place of $\sum_{i=0}^{n-1} H_i$ makes the accelerated
nonlinear residual $G(\sum_{i=0}^n v_i) - \sum_{i=0}^n H_i$ vanish identically for every
$n \in \mathbb{N}$. -/
theorem sce_literal_sum_to_n_vanishes {α : Type*}
    (G : (α → ℝ → ℝ) → α → ℝ → ℝ) (v : ℕ → α → ℝ → ℝ) (n : ℕ) (x : α) (t : ℝ) :
    G (fun x' t' ↦ ∑ i ∈ Finset.range (n + 1), v i x' t') x t -
      ∑ i ∈ Finset.range (n + 1), accelHePoly G v i x t = 0 := by
  have hv_eq : (fun x' t' ↦ ∑ i ∈ Finset.range (n + 1), v i x' t') =
      ∑ i ∈ Finset.range (n + 1), v i := by
    ext x' t'; simp [Finset.sum_apply]
  have hH_eq : (∑ i ∈ Finset.range (n + 1), accelHePoly G v i x t) =
      (∑ i ∈ Finset.range (n + 1), accelHePoly G v i) x t := by
    simp [Finset.sum_apply]
  rw [hv_eq, hH_eq, sum_accelHePoly_range, sub_self]

/-- Non-vanishing witness showing that the zero iterate produced by `sce_literal_sum_to_n_vanishes`
differs from the true first coagulation iterate $v_1(1, 1) = -\frac{1}{2} \mathrm{e}^{-1}$ for
$K \equiv 1$ and $u_0(x) = \mathrm{e}^{-x}$. -/
theorem sce_literal_agg_iterations_discrepancy :
    (0 : ℝ) ≠ sceTerm (Coagulation.constKernel 1) (fun z ↦ Real.exp (-z)) 1 1 1 := by
  rw [sceTerm_one_of_nonneg _ _ _ zero_le_one, one_mul, Coagulation.smoluchowskiOp_apply,
    Coagulation.gainOp_apply, Coagulation.lossOp_apply, Coagulation.lossRate_apply]
  have hgain_congr : EqOn (fun w : ℝ ↦ Coagulation.constKernel 1 (1 - w) w *
      Real.exp (-(1 - w)) * Real.exp (-w)) (fun _ : ℝ ↦ Real.exp (-1)) (Ioo 0 1) := fun w _ ↦ by
    simp only [Coagulation.constKernel_apply, one_mul, ← Real.exp_add]
    congr 1; ring
  have hgain_int : (∫ w in Ioo (0 : ℝ) 1,
      Coagulation.constKernel 1 (1 - w) w * Real.exp (-(1 - w)) * Real.exp (-w)) =
      Real.exp (-1) := by
    rw [setIntegral_congr_fun measurableSet_Ioo hgain_congr, setIntegral_const,
      Real.volume_real_Ioo_of_le zero_le_one, sub_zero, smul_eq_mul, one_mul]
  have hloss_congr : EqOn (fun w : ℝ ↦ Coagulation.constKernel 1 1 w * Real.exp (-w))
      (fun w : ℝ ↦ Real.exp ((-1 : ℝ) * w)) (Ioi 0) := fun w _ ↦ by
    simp only [Coagulation.constKernel_apply, one_mul]; congr 1; ring
  have hloss_int : (∫ w in Ioi (0 : ℝ), Coagulation.constKernel 1 1 w * Real.exp (-w)) = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hloss_congr,
      integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (0 : ℝ)]
    norm_num
  rw [hgain_int, hloss_int]
  linarith [Real.exp_pos (-1 : ℝ)]

/-- Evaluation of $Q(1, \mathrm{e}^{-x})(1) = -\frac{1}{2}\mathrm{e}^{-1}$ used in the Section 4
coagulation discrepancy witnesses. -/
private lemma smoluchowskiOp_constKernel_exp_at_one :
    Coagulation.smoluchowskiOp (Coagulation.constKernel 1) (fun z ↦ Real.exp (-z)) 1 =
      -(1 / 2) * Real.exp (-1) := by
  rw [Coagulation.smoluchowskiOp_apply, Coagulation.gainOp_apply, Coagulation.lossOp_apply,
    Coagulation.lossRate_apply]
  have hgain_congr : EqOn (fun w : ℝ ↦ Coagulation.constKernel 1 (1 - w) w *
      Real.exp (-(1 - w)) * Real.exp (-w)) (fun _ : ℝ ↦ Real.exp (-1)) (Ioo 0 1) := fun w _ ↦ by
    simp only [Coagulation.constKernel_apply, one_mul, ← Real.exp_add]
    congr 1; ring
  have hgain_int : (∫ w in Ioo (0 : ℝ) 1,
      Coagulation.constKernel 1 (1 - w) w * Real.exp (-(1 - w)) * Real.exp (-w)) =
      Real.exp (-1) := by
    rw [setIntegral_congr_fun measurableSet_Ioo hgain_congr, setIntegral_const,
      Real.volume_real_Ioo_of_le zero_le_one, sub_zero, smul_eq_mul, one_mul]
  have hloss_congr : EqOn (fun w : ℝ ↦ Coagulation.constKernel 1 1 w * Real.exp (-w))
      (fun w : ℝ ↦ Real.exp ((-1 : ℝ) * w)) (Ioi 0) := fun w _ ↦ by
    simp only [Coagulation.constKernel_apply, one_mul]; congr 1; ring
  have hloss_int : (∫ w in Ioi (0 : ℝ), Coagulation.constKernel 1 1 w * Real.exp (-w)) = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hloss_congr,
      integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (0 : ℝ)]
    norm_num
  rw [hgain_int, hloss_int]; ring

/-- Witness for the literal outside-$v\mathcal{E}(\cdots)$ placement of $-\sum_{i=0}^n H_i$ in
`\eqref{agg_iterations}` (`files/AHPETM.tex:22`): for $K \equiv 1$, $u_0(x) = \mathrm{e}^{-x}$,
$n = 0$, $x = 1$, and $v = 1 / 2$, subtracting $H_0 = Q(1, u_0)(1)$ outside
$v \mathcal{E}[Q(1, u_0)(1)](v)$ differs from the intended Elzaki transform
$v \mathcal{E}[Q(1, u_0)(1)](v) = \mathcal{E}[v_1(1, \cdot)](v)$. -/
theorem sce_literal_outside_vE_discrepancy :
    let q : ℝ := Coagulation.smoluchowskiOp (Coagulation.constKernel 1) (fun z ↦ Real.exp (-z)) 1
    (1 / 2 : ℝ) * ElzakiTransform.elzakiTransform (fun _ : ℝ ↦ q) (1 / 2) - q ≠
      ElzakiTransform.elzakiTransform
        (sceTerm (Coagulation.constKernel 1) (fun z ↦ Real.exp (-z)) 1 1) (1 / 2) := by
  intro q
  have hv : (0 : ℝ) < 1 / 2 := by norm_num
  have hq : q = -(1 / 2) * Real.exp (-1) := smoluchowskiOp_constKernel_exp_at_one
  have hv1_eq : EqOn (sceTerm (Coagulation.constKernel 1) (fun z ↦ Real.exp (-z)) 1 1)
      (fun t : ℝ ↦ q * t) (Ioi 0) := fun t ht ↦ by
    rw [sceTerm_one_of_nonneg _ _ _ (mem_Ioi.mp ht).le, mul_comm]
  have hE_v1 : ElzakiTransform.elzakiTransform
        (sceTerm (Coagulation.constKernel 1) (fun z ↦ Real.exp (-z)) 1 1) (1 / 2) =
      (1 / 2 : ℝ) * ElzakiTransform.elzakiTransform (fun _ : ℝ ↦ q) (1 / 2) := by
    have hcongr : ElzakiTransform.elzakiTransform
          (sceTerm (Coagulation.constKernel 1) (fun z ↦ Real.exp (-z)) 1 1) (1 / 2) =
        ElzakiTransform.elzakiTransform (fun t : ℝ ↦ q * t) (1 / 2) := by
      simp only [ElzakiTransform.elzakiTransform_apply]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hv1_eq ht]
    rw [hcongr, ElzakiTransform.elzakiTransform_const_mul,
      show (fun t : ℝ ↦ t) = fun t : ℝ ↦ t ^ (1 : ℕ) from funext fun _ ↦ (pow_one _).symm,
      ElzakiTransform.elzakiTransform_pow 1 hv, ElzakiTransform.elzakiTransform_const q hv,
      smul_eq_mul]
    norm_num [Nat.factorial]; ring
  rw [hE_v1]
  intro hEq
  have hq0 : q = 0 := by linarith
  rw [hq] at hq0
  linarith [Real.exp_pos (-1 : ℝ)]

/-- Witness for the sign flip between $N[u] = -Q(K, u)$, $H_0 = N[v_0] = -Q(K, v_0)$, and
$H_n = +Q(K, \sum_{i=0}^n v_i) - \sum_{i=0}^{n-1} H_i$ ($n \ge 1$) in `files/AHPETM.tex:9,17-19`:
using $H_0 = -Q(1, u_0)$ gives the opposite sign for $v_1(1, 1)$ compared to the true iterate
$v_1(1, 1) = -\frac{1}{2}\mathrm{e}^{-1}$, and the partial sum $H_0 + (Q(1, u_0) - H_0) = Q(1, u_0)$
has the opposite sign to $N[u_0] = -Q(1, u_0)$. -/
theorem sce_literal_H_sign_flip_discrepancy :
    let q : ℝ := Coagulation.smoluchowskiOp (Coagulation.constKernel 1) (fun z ↦ Real.exp (-z)) 1
    ElzakiTransform.volterraIntegral (fun _ : ℝ ↦ -q) 1 ≠
      sceTerm (Coagulation.constKernel 1) (fun z ↦ Real.exp (-z)) 1 1 1 ∧
      (-q) + (q - (-q)) ≠ -q := by
  intro q
  have hq : q = -(1 / 2) * Real.exp (-1) := smoluchowskiOp_constKernel_exp_at_one
  have hV : ElzakiTransform.volterraIntegral (fun _ : ℝ ↦ -q) 1 = -q := by
    rw [ElzakiTransform.volterraIntegral_apply, setIntegral_const,
      Real.volume_real_Ioc_of_le zero_le_one, sub_zero, smul_eq_mul, one_mul]
  have hv1 : sceTerm (Coagulation.constKernel 1) (fun z ↦ Real.exp (-z)) 1 1 1 = q := by
    rw [sceTerm_one_of_nonneg _ _ _ zero_le_one, one_mul]
  rw [hV, hv1, hq]
  constructor <;> linarith [Real.exp_pos (-1 : ℝ)]

/-- Writing $v_n(x, t)$ instead of $v_n(y, t)$ inside $\int_x^\infty B(x, y) S(y) \cdots
\,\mathrm{d}y$ makes the breakage integrand equal to the nonzero constant
$4 x \mathrm{e}^{-2 x}$ on $(x, \infty)$ for $B(x, y) = 2 / y$, $S(y) = y / 2$, and
$v_n(x, t) = 4 x \mathrm{e}^{-2 x}$, which is not integrable on $(x, \infty)$ for any $x > 0$. -/
theorem fe_literal_vx_not_integrable {x : ℝ} (hx : 0 < x) :
    ¬ IntegrableOn (fun y : ℝ ↦ (2 / y) * (y / 2) * (4 * x * Real.exp (-2 * x))) (Ioi x) := by
  have hcongr : EqOn (fun y : ℝ ↦ (2 / y) * (y / 2) * (4 * x * Real.exp (-2 * x)))
      (fun _ : ℝ ↦ 4 * x * Real.exp (-2 * x)) (Ioi x) := fun y hy ↦ by
    dsimp only
    have hy_pos : 0 < y := hx.trans hy
    field_simp [hy_pos.ne']
  rw [integrableOn_congr_fun hcongr measurableSet_Ioi, integrableOn_const_iff]
  simp [hx.ne']

/-- Counterexample witnessing the two literal `\eqref{agg_break_iterations}` discrepancies
on Example 6.4 ($K \equiv 1$, $B(x, y) = 2 / y$, $S(x) = x / 2$, $u_0(x) = 4 x \mathrm{e}^{-2 x}$)
at $n = 0$, $x = 1$, $t = 1$: (i) writing $v_n(x, t)$ inside the $y$-integral makes the breakage
birth integrand non-integrable on $(1, \infty)$; and (ii) even with the convergent breakage term
$\mathcal{B} u_0(1) = \mathrm{e}^{-2}$, subtracting $\sum_{i=0}^n H_i$ cancels the coagulation
term, yielding $\mathrm{e}^{-2} \ne -\frac{5}{3} \mathrm{e}^{-2} = v_1(1, 1)$. -/
theorem ccfe_literal_agg_break_iterations_discrepancy :
    let K : ℝ → ℝ → ℝ := Coagulation.constKernel 1
    let B : ℝ → ℝ → ℝ := fun _ y ↦ 2 / y
    let S : ℝ → ℝ := fun x ↦ x / 2
    let u₀ : ℝ → ℝ := fun x ↦ 4 * x * Real.exp (-2 * x)
    (¬ IntegrableOn (fun y : ℝ ↦ B 1 y * S y * u₀ 1) (Ioi 1)) ∧
      (ElzakiTransform.volterraIntegral
        (fun s ↦ (Coagulation.smoluchowskiOp K u₀ 1 -
          accelHePoly (fun (w : ℝ → ℝ → ℝ) x' s' ↦ Coagulation.smoluchowskiOp K (fun y ↦ w y s') x')
            (fun _ x' _ ↦ u₀ x') 0 1 s) +
          breakageOp B S u₀ 1) 1) ≠
        ccfeTerm K B S u₀ 1 1 1 := by
  intro K B S u₀
  have hnot_int : ¬ IntegrableOn (fun y : ℝ ↦ B 1 y * S y * u₀ 1) (Ioi 1) :=
    fe_literal_vx_not_integrable zero_lt_one
  refine ⟨hnot_int, ?_⟩
  have h_gain_coag : Coagulation.gainOp K u₀ 1 = (4 / 3) * Real.exp (-2) := by
    rw [Coagulation.gainOp_apply]
    have hcongr : EqOn (fun w : ℝ ↦ K (1 - w) w * u₀ (1 - w) * u₀ w)
        (fun w : ℝ ↦ 16 * Real.exp (-2) * (w - w ^ 2)) (Ioo 0 1) := fun w _ ↦ by
      dsimp only [K, u₀, Coagulation.constKernel_apply]
      have hexp : Real.exp (-2 * (1 - w)) * Real.exp (-2 * w) = Real.exp (-2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc 1 * (4 * (1 - w) * Real.exp (-2 * (1 - w))) * (4 * w * Real.exp (-2 * w))
          = 16 * (w - w ^ 2) * (Real.exp (-2 * (1 - w)) * Real.exp (-2 * w)) := by ring
        _ = 16 * Real.exp (-2) * (w - w ^ 2) := by rw [hexp]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub (f := fun x : ℝ ↦ x) (g := fun x : ℝ ↦ x ^ 2)
        (continuous_id.intervalIntegrable _ _) ((continuous_pow 2).intervalIntegrable _ _),
      integral_id, integral_pow]
    norm_num; ring
  have h_loss_coag : Coagulation.lossOp K u₀ 1 = 4 * Real.exp (-2) := by
    rw [Coagulation.lossOp_apply, Coagulation.lossRate_apply]
    have hcongr : EqOn (fun w : ℝ ↦ K 1 w * u₀ w)
        (fun w : ℝ ↦ 4 * (w ^ 1 * Real.exp (-(2 * w)))) (Ioi 0) := fun w _ ↦ by
      dsimp only [K, u₀, Coagulation.constKernel_apply]
      have harg : -2 * w = -(2 * w) := by ring
      rw [harg]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 (by norm_num : (0 : ℝ) < 2)]
    dsimp only [u₀]; norm_num
  have h_gain_brk : breakageGainOp B S u₀ 1 = 3 * Real.exp (-2) := by
    rw [breakageGainOp_apply]
    have hcongr1 : EqOn (fun y : ℝ ↦ B 1 y * S y * u₀ y)
        (fun y : ℝ ↦ 4 * (y * Real.exp (-2 * y))) (Ioi 1) := fun y hy ↦ by
      dsimp only [B, S, u₀]
      have hy_pos : 0 < y := zero_lt_one.trans hy
      field_simp [hy_pos.ne']
    have hpre : (fun x : ℝ ↦ x + 1) ⁻¹' Ioi (1 : ℝ) = Ioi (0 : ℝ) := by
      ext t; simp
    have hshift : (∫ y in Ioi (1 : ℝ), y * Real.exp (-2 * y)) =
        ∫ t in Ioi (0 : ℝ), (t + 1) * Real.exp (-2 * (t + 1)) := by
      have hemb := (measurePreserving_add_right volume (1 : ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding
        (fun y : ℝ ↦ y * Real.exp (-2 * y)) (Ioi (1 : ℝ))
      rw [hpre] at hemb
      exact hemb.symm
    have hsplit : (fun t : ℝ ↦ (t + 1) * Real.exp (-2 * (t + 1))) =
        fun t : ℝ ↦ Real.exp (-2) * (t ^ 1 * Real.exp (-(2 * t))) +
          Real.exp (-2) * Real.exp ((-2 : ℝ) * t) := funext fun t ↦ by
      have hexp : Real.exp (-2 * (t + 1)) = Real.exp (-2) * Real.exp (-2 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have harg : -(2 * t) = -2 * t := by ring
      rw [hexp, harg]; ring
    have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-2) * (t ^ 1 * Real.exp (-(2 * t))))
        (Ioi 0) :=
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 (by norm_num : (0 : ℝ) < 2)).const_mul _
    have hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-2) * Real.exp ((-2 : ℝ) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul _
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr1, integral_const_mul, hshift, hsplit,
      integral_add hint1 hint2, integral_const_mul, integral_const_mul,
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 (by norm_num : (0 : ℝ) < 2),
      integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) (0 : ℝ)]
    norm_num; ring
  have h_loss_brk : breakageLossOp S u₀ 1 = 2 * Real.exp (-2) := by
    rw [breakageLossOp_apply]; dsimp only [S, u₀]; norm_num; ring
  have h_lhs :
      ElzakiTransform.volterraIntegral
        (fun s ↦ (Coagulation.smoluchowskiOp K u₀ 1 -
          accelHePoly (fun (w : ℝ → ℝ → ℝ) x' s' ↦ Coagulation.smoluchowskiOp K (fun y ↦ w y s') x')
            (fun _ x' _ ↦ u₀ x') 0 1 s) +
          breakageOp B S u₀ 1) 1 =
        Real.exp (-2) := by
    have hcongr : EqOn
        (fun s ↦ (Coagulation.smoluchowskiOp K u₀ 1 -
          accelHePoly (fun (w : ℝ → ℝ → ℝ) x' s' ↦ Coagulation.smoluchowskiOp K (fun y ↦ w y s') x')
            (fun _ x' _ ↦ u₀ x') 0 1 s) +
          breakageOp B S u₀ 1)
        (fun _ : ℝ ↦ Real.exp (-2)) (Ioc 0 1) := fun s _ ↦ by
      dsimp only
      rw [accelHePoly_zero, sub_self, zero_add, breakageOp_apply, h_gain_brk, h_loss_brk]; ring
    rw [ElzakiTransform.volterraIntegral_apply,
      setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const,
      Real.volume_real_Ioc_of_le zero_le_one, sub_zero, smul_eq_mul, one_mul]
  have h_rhs : ccfeTerm K B S u₀ 1 1 1 = -(5 / 3) * Real.exp (-2) := by
    rw [ccfeTerm_succ K B S u₀ 0 1 1]
    have hconst : EqOn
        (fun s ↦ accelHePoly (fun w x' s' ↦ Coagulation.smoluchowskiOp K (fun y ↦ w y s') x')
            (ccfeTerm K B S u₀) 0 1 s +
          breakageOp B S (fun y ↦ ccfeTerm K B S u₀ 0 y s) 1)
        (fun _ : ℝ ↦ -(5 / 3) * Real.exp (-2)) (Ioc 0 1) := fun s _ ↦ by
      dsimp only
      rw [accelHePoly_zero]
      have hv0 : (fun y ↦ ccfeTerm K B S u₀ 0 y s) = u₀ := funext fun y ↦ ccfeTerm_zero K B S u₀ y s
      rw [hv0, Coagulation.smoluchowskiOp_apply, breakageOp_apply, h_gain_coag, h_loss_coag,
        h_gain_brk, h_loss_brk]
      ring
    rw [ElzakiTransform.volterraIntegral_apply,
      setIntegral_congr_fun measurableSet_Ioc hconst, setIntegral_const,
      Real.volume_real_Ioc_of_le zero_le_one, sub_zero, smul_eq_mul, one_mul]
  rw [h_lhs, h_rhs]
  linarith [Real.exp_pos (-2 : ℝ)]

end LiteralFormulaWitnesses

end Papers.arxiv_2301_03215
