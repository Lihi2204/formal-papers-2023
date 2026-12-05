module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giacomo Albi and Federica Ferrarese, "Kinetic description of swarming dynamics with topological
interaction and transient leaders", arXiv:2307.12044 (2023), https://arxiv.org/abs/2307.12044.
Original paper copyright (c) 2023 Giacomo Albi and Federica Ferrarese, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_12044/README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Topological Ball Subsampling and Computational Complexity Bounds (`arXiv:2307.12044`)

Formalization of the subsampled topological ball radius approximation and $k$-NN computational
complexity bounds from Section 4.1 and Section 4.2 of Giacomo Albi and Federica Ferrarese,
*Kinetic description of swarming dynamics with topological interaction and transient leaders*
(`AF_arxiv.tex`, `arXiv:2307.12044`).

## Main declarations

- **Topological radius**: `subsampleMass`, `subsampleMass_mono`, `subsampleMass_nonneg`,
  `subsampleMass_le_one`, `subsampleMass_eq_one_of_le`, `subsampleMass_eq_empiricalMeasure`,
  `approxTopologicalRadius`, `approxTopologicalRadius_eq_sInf_empiricalMeasure`,
  `approxTopologicalRadius_set_bddBelow`, `approxTopologicalRadius_set_nonempty`,
  `approxTopologicalRadius_nonneg`, `le_subsampleMass_approxTopologicalRadius`,
  `subsampleMass_lt_of_lt_approxTopologicalRadius`, `approxTopologicalRadius_mono`,
  `witnessSubsample2D`, `approxTopologicalRadius_witnessSubsample2D`.
- **Complexity bounds**: `knnCost`, `knnCost_mono_rho`, `knnCost_mono_sample`,
  `knnCost_subsample_mono`, `knnCost_subsample_le_full`, `rpow_one_div_add_one_pow_le`,
  `knnCost_isBigO`, `knnCost_isLittleO_quadratic`, `tendsto_knnCost_div_quadratic`,
  `knnCost_isLittleO_sq_log`, `tendsto_knnCost_div_sq_log`, `knnCost_isLittleO_exhaustive`,
  `tendsto_knnCost_div_exhaustive`.

## Source correspondence (`AF_arxiv.tex`)

- Line 849: subsampled approximate topological radius.
- Lines 949–958: $k$-NN
  complexity bounds, comparison with exhaustive search $O(d N_s^2 + N_s^2 \log N_s)$, and
  subsample percentage monotonicity $N_c = 10^{-2} N_s p$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_12044

open Asymptotics Filter MeasureTheory
open scoped ENNReal Topology

/-! ### 1. Subsampled Approximate Topological Radius -/

section TopologicalRadius

/-- Empirical subsample mass $\frac{1}{N_c} \sum_{k=1}^{N_c} \chi_{B_r(x)}(x_k)$ inside the
closed Euclidean ball of radius $r$ centered at $x$. -/
noncomputable def subsampleMass {d Nc : ℕ} (sub : Fin Nc → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  ((Finset.univ.filter (fun k ↦ ‖sub k - x‖ ≤ r)).card : ℝ) / (Nc : ℝ)

/-- Unfolding lemma for `subsampleMass`. -/
lemma subsampleMass_def {d Nc : ℕ} (sub : Fin Nc → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    subsampleMass sub x r =
      ((Finset.univ.filter (fun k ↦ ‖sub k - x‖ ≤ r)).card : ℝ) / (Nc : ℝ) := by rfl

@[simp, grind =]
lemma subsampleMass_apply {d Nc : ℕ} (sub : Fin Nc → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    subsampleMass sub x r =
      ((Finset.univ.filter (fun k ↦ ‖sub k - x‖ ≤ r)).card : ℝ) / (Nc : ℝ) := by rfl

/-- Monotonicity of `subsampleMass` in the ball radius $r$. -/
theorem subsampleMass_mono {d Nc : ℕ} (sub : Fin Nc → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    subsampleMass sub x r₁ ≤ subsampleMass sub x r₂ := by
  simp only [subsampleMass_apply]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg Nc)
  exact Nat.cast_le.mpr (Finset.card_le_card fun k hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2.trans hr⟩)

/-- Nonnegativity of `subsampleMass`. -/
theorem subsampleMass_nonneg {d Nc : ℕ} (sub : Fin Nc → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    0 ≤ subsampleMass sub x r := by
  simp only [subsampleMass_apply]
  positivity

/-- Upper bound `subsampleMass sub x r ≤ 1`. -/
theorem subsampleMass_le_one {d Nc : ℕ} (sub : Fin Nc → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    subsampleMass sub x r ≤ 1 := by
  simp only [subsampleMass_apply]
  rcases Nat.eq_zero_or_pos Nc with rfl | hNc
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hNc)]
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin Nc)

/-- When $N_c > 0$ and all subsample points lie within radius $r$ of $x$, `subsampleMass`
equals `1`. -/
theorem subsampleMass_eq_one_of_le {d Nc : ℕ} (hNc : 0 < Nc)
    (sub : Fin Nc → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : ∀ k, ‖sub k - x‖ ≤ r) :
    subsampleMass sub x r = 1 := by
  simp only [subsampleMass_apply]
  have hfilter : Finset.univ.filter (fun k ↦ ‖sub k - x‖ ≤ r) = Finset.univ := by
    ext k
    simp [hr k]
  rw [hfilter, Finset.card_fin, div_self (Nat.cast_ne_zero.mpr hNc.ne')]

/-- Canonical empirical probability measure representation of `subsampleMass` on the closed
Euclidean ball `Metric.closedBall x r` via `TauCeti.Probability.empiricalMeasureOfFintype`. -/
theorem subsampleMass_eq_empiricalMeasure {d Nc : ℕ} (hNc : 0 < Nc)
    (sub : Fin Nc → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    have : Nonempty (Fin Nc) := ⟨⟨0, hNc⟩⟩
    subsampleMass sub x r =
      ((TauCeti.Probability.empiricalMeasureOfFintype sub :
        Measure (EuclideanSpace ℝ (Fin d))) (Metric.closedBall x r)).toReal := by
  have : Nonempty (Fin Nc) := ⟨⟨0, hNc⟩⟩
  change subsampleMass sub x r =
    ((TauCeti.Probability.empiricalMeasureOfFintype sub :
      Measure (EuclideanSpace ℝ (Fin d))) (Metric.closedBall x r)).toReal
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_closedBall]
  rw [Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hsum : (∑ i : Fin Nc,
      (Metric.closedBall x r).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
        (sub i)).toReal =
      ((Finset.univ.filter (fun k ↦ ‖sub k - x‖ ≤ r)).card : ℝ) := by
    rw [ENNReal.toReal_sum]
    · have hterm : ∀ k : Fin Nc,
          ((Metric.closedBall x r).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
            (sub k)).toReal = if ‖sub k - x‖ ≤ r then (1 : ℝ) else 0 := fun k ↦ by
        by_cases hk : ‖sub k - x‖ ≤ r
        · have hm : sub k ∈ Metric.closedBall x r := by simpa [Metric.mem_closedBall, dist_eq_norm]
          simp [hm, hk]
        · have hm : sub k ∉ Metric.closedBall x r := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using lt_of_not_ge hk
          simp [hm, hk]
      simp_rw [hterm, Finset.sum_boole]
    · intro k _
      by_cases hm : sub k ∈ Metric.closedBall x r <;> simp [hm]
  rw [hsum, inv_mul_eq_div, subsampleMass_apply]

/-- Approximate topological ball radius $\tilde r_*(x, t) =
\inf \{ r > 0 : \text{subsampleMass}(\mathrm{sub}, x, r) \ge \rho^* \}$. -/
noncomputable def approxTopologicalRadius {d Nc : ℕ} (sub : Fin Nc → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (ρStar : ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ρStar ≤ subsampleMass sub x r}

/-- Unfolding lemma for `approxTopologicalRadius`. -/
lemma approxTopologicalRadius_def {d Nc : ℕ} (sub : Fin Nc → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (ρStar : ℝ) :
    approxTopologicalRadius sub x ρStar =
      sInf {r : ℝ | 0 < r ∧ ρStar ≤ subsampleMass sub x r} := by rfl

/-- Characterization of `approxTopologicalRadius` directly in terms of the empirical probability
measure `TauCeti.Probability.empiricalMeasureOfFintype`. -/
theorem approxTopologicalRadius_eq_sInf_empiricalMeasure {d Nc : ℕ} (hNc : 0 < Nc)
    (sub : Fin Nc → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (ρStar : ℝ) :
    have : Nonempty (Fin Nc) := ⟨⟨0, hNc⟩⟩
    approxTopologicalRadius sub x ρStar =
      sInf {r : ℝ | 0 < r ∧ ρStar ≤
        ((TauCeti.Probability.empiricalMeasureOfFintype sub :
          Measure (EuclideanSpace ℝ (Fin d))) (Metric.closedBall x r)).toReal} := by
  have : Nonempty (Fin Nc) := ⟨⟨0, hNc⟩⟩
  change approxTopologicalRadius sub x ρStar =
    sInf {r : ℝ | 0 < r ∧ ρStar ≤
      ((TauCeti.Probability.empiricalMeasureOfFintype sub :
        Measure (EuclideanSpace ℝ (Fin d))) (Metric.closedBall x r)).toReal}
  rw [approxTopologicalRadius_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  have h := subsampleMass_eq_empiricalMeasure hNc sub x r
  dsimp only at h
  rw [h]

/-- The admissible radius set for `approxTopologicalRadius` is bounded below by `0`. -/
theorem approxTopologicalRadius_set_bddBelow {d Nc : ℕ} (sub : Fin Nc → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (ρStar : ℝ) :
    BddBelow {r : ℝ | 0 < r ∧ ρStar ≤ subsampleMass sub x r} :=
  ⟨0, fun _ hr ↦ hr.1.le⟩

/-- When $N_c > 0$ and $\rho^* \le 1$, the admissible radius set for `approxTopologicalRadius`
is nonempty. -/
theorem approxTopologicalRadius_set_nonempty {d Nc : ℕ} (hNc : 0 < Nc)
    (sub : Fin Nc → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    {ρStar : ℝ} (hρ : ρStar ≤ 1) :
    {r : ℝ | 0 < r ∧ ρStar ≤ subsampleMass sub x r}.Nonempty := by
  refine ⟨1 + ∑ k : Fin Nc, ‖sub k - x‖, ?_, ?_⟩
  · have hsum : 0 ≤ ∑ k : Fin Nc, ‖sub k - x‖ := Finset.sum_nonneg fun k _ ↦ norm_nonneg _
    linarith
  · refine hρ.trans_eq (subsampleMass_eq_one_of_le hNc sub x fun k ↦ ?_).symm
    have hle : ‖sub k - x‖ ≤ ∑ j : Fin Nc, ‖sub j - x‖ :=
      Finset.single_le_sum (f := fun j ↦ ‖sub j - x‖) (fun j _ ↦ norm_nonneg _)
        (Finset.mem_univ k)
    linarith

/-- Nonnegativity of `approxTopologicalRadius`. -/
theorem approxTopologicalRadius_nonneg {d Nc : ℕ} (sub : Fin Nc → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (ρStar : ℝ) :
    0 ≤ approxTopologicalRadius sub x ρStar := by
  rw [approxTopologicalRadius_def]
  exact Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- Right-continuous attainment: when $N_c > 0$ and $\rho^* \le 1$, the closed ball of radius
$\tilde r_*$ already captures mass at least $\rho^*$. -/
theorem le_subsampleMass_approxTopologicalRadius {d Nc : ℕ} (hNc : 0 < Nc)
    (sub : Fin Nc → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    {ρStar : ℝ} (hρ : ρStar ≤ 1) :
    ρStar ≤ subsampleMass sub x (approxTopologicalRadius sub x ρStar) := by
  let rStar := approxTopologicalRadius sub x ρStar
  let outside := Finset.univ.filter (fun k ↦ rStar < ‖sub k - x‖)
  by_cases hout : outside.Nonempty
  · let m := outside.inf' hout (fun k ↦ ‖sub k - x‖)
    have hlt : rStar < m := (Finset.lt_inf'_iff hout).2 fun k hk ↦ (Finset.mem_filter.mp hk).2
    obtain ⟨r, hr_mem, hr_lt⟩ :=
      exists_lt_of_csInf_lt (approxTopologicalRadius_set_nonempty hNc sub x hρ) hlt
    refine hr_mem.2.trans ?_
    simp only [subsampleMass_apply]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg Nc)
    refine Nat.cast_le.mpr (Finset.card_le_card fun k hk ↦ ?_)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
    have hkr : ‖sub k - x‖ ≤ r := (Finset.mem_filter.mp hk).2
    by_contra hnot
    have hk_out : k ∈ outside := Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_of_not_ge hnot⟩
    linarith [Finset.inf'_le (fun j ↦ ‖sub j - x‖) hk_out]
  · rw [Finset.not_nonempty_iff_eq_empty] at hout
    refine hρ.trans_eq (subsampleMass_eq_one_of_le hNc sub x fun k ↦ ?_).symm
    by_contra hnot
    have hk : k ∈ outside := Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_of_not_ge hnot⟩
    rw [hout] at hk
    exact Finset.notMem_empty k hk

/-- Minimality of `approxTopologicalRadius`: every positive radius strictly below $\tilde r_*$
captures mass strictly less than $\rho^*$. -/
theorem subsampleMass_lt_of_lt_approxTopologicalRadius {d Nc : ℕ}
    (sub : Fin Nc → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (ρStar : ℝ)
    {r : ℝ} (hr₀ : 0 < r) (hr : r < approxTopologicalRadius sub x ρStar) :
    subsampleMass sub x r < ρStar := by
  by_contra hge
  have hle : approxTopologicalRadius sub x ρStar ≤ r :=
    csInf_le (approxTopologicalRadius_set_bddBelow sub x ρStar) ⟨hr₀, le_of_not_gt hge⟩
  linarith

/-- Monotonicity of `approxTopologicalRadius` with respect to the target mass $\rho^*$. -/
theorem approxTopologicalRadius_mono {d Nc : ℕ} (hNc : 0 < Nc)
    (sub : Fin Nc → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ ≤ 1) :
    approxTopologicalRadius sub x ρ₁ ≤ approxTopologicalRadius sub x ρ₂ := by
  rw [approxTopologicalRadius_def, approxTopologicalRadius_def]
  exact csInf_le_csInf (approxTopologicalRadius_set_bddBelow sub x ρ₁)
    (approxTopologicalRadius_set_nonempty hNc sub x hρ₂)
    fun _ hr ↦ ⟨hr.1, hρ.trans hr.2⟩

/-- Concrete 4-point subsample in $\mathbb{R}^2$ at radii $1, 2, 3, 4$ around the origin. -/
def witnessSubsample2D : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 0]
  | 1 => !₂[0, 2]
  | 2 => !₂[-3, 0]
  | 3 => !₂[0, -4]

private lemma norm_witnessSubsample2D (k : Fin 4) :
    ‖witnessSubsample2D k‖ = (k : ℝ) + 1 := by
  fin_cases k <;> simp [witnessSubsample2D, EuclideanSpace.norm_eq, Fin.sum_univ_two] <;> norm_num

/-- Explicit evaluation of `approxTopologicalRadius` for `witnessSubsample2D` at target mass
$\rho^* = 1 / 2$ (yielding $\tilde r_* = 2$). -/
theorem approxTopologicalRadius_witnessSubsample2D :
    approxTopologicalRadius witnessSubsample2D 0 (1 / 2) = 2 := by
  refine le_antisymm ?_ ?_
  · refine csInf_le (approxTopologicalRadius_set_bddBelow _ _ _) ⟨by norm_num, ?_⟩
    have hset : Finset.univ.filter (fun k : Fin 4 ↦ ‖witnessSubsample2D k - 0‖ ≤ 2) = {0, 1} := by
      ext k
      fin_cases k <;> simp [sub_zero, norm_witnessSubsample2D] <;> norm_num
    simp only [subsampleMass_apply]
    rw [hset]
    norm_num
  · refine le_csInf (approxTopologicalRadius_set_nonempty (by norm_num) _ _ (by norm_num)) ?_
    rintro r ⟨_, hr⟩
    by_contra hlt
    have hr2 : r < 2 := lt_of_not_ge hlt
    have hsub : Finset.univ.filter (fun k : Fin 4 ↦ ‖witnessSubsample2D k - 0‖ ≤ r) ⊆ {0} := by
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      rw [sub_zero, norm_witnessSubsample2D] at hk'
      fin_cases k <;> [simp; (norm_num at hk'; linarith);
        (norm_num at hk'; linarith); (norm_num at hk'; linarith)]
    have hcard : ((Finset.univ.filter
        (fun k : Fin 4 ↦ ‖witnessSubsample2D k - 0‖ ≤ r)).card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)
    simp only [subsampleMass_apply] at hr
    linarith

end TopologicalRadius

/-! ### 2. Computational Complexity Bounds for k-NN Search -/

section Complexity

/-- Asymptotic computational cost of constructing a $k$-$d$ tree on $N$ particles and
querying $\rho^* N$ nearest neighbors in dimension $d$:
$\max\bigl(((\rho^* N)^{1/d} + 1)^d \log N,\; N \log N\bigr)$. -/
noncomputable def knnCost (d : ℕ) (ρStar N : ℝ) : ℝ :=
  max (((ρStar * N) ^ ((1 : ℝ) / d) + 1) ^ d * Real.log N) (N * Real.log N)

/-- Unfolding lemma for `knnCost`. -/
lemma knnCost_def (d : ℕ) (ρStar N : ℝ) :
    knnCost d ρStar N =
      max (((ρStar * N) ^ ((1 : ℝ) / d) + 1) ^ d * Real.log N) (N * Real.log N) := by rfl

@[simp, grind =]
lemma knnCost_apply (d : ℕ) (ρStar N : ℝ) :
    knnCost d ρStar N =
      max (((ρStar * N) ^ ((1 : ℝ) / d) + 1) ^ d * Real.log N) (N * Real.log N) := by rfl

/-- Monotonicity of `knnCost` in the topological mass $\rho^*$. -/
theorem knnCost_mono_rho {d : ℕ} (hd : 1 ≤ d) {N ρ₁ ρ₂ : ℝ}
    (hN : 1 ≤ N) (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) :
    knnCost d ρ₁ N ≤ knnCost d ρ₂ N := by
  have hd_pos : 0 < (1 : ℝ) / d := one_div_pos.mpr (Nat.cast_pos.mpr hd)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN
  have hN₀ : 0 ≤ N := zero_le_one.trans hN
  simp only [knnCost_apply]
  refine max_le_max_right _ ?_
  gcongr

/-- Monotonicity of `knnCost` in the sample size $N$: subsampling ($N_c \le N_s$) reduces the
$k$-NN search cost. -/
theorem knnCost_mono_sample {d : ℕ} (hd : 1 ≤ d) {ρStar Nc Ns : ℝ}
    (hρ : 0 ≤ ρStar) (hNc : 1 ≤ Nc) (hN : Nc ≤ Ns) :
    knnCost d ρStar Nc ≤ knnCost d ρStar Ns := by
  have hd_pos : 0 < (1 : ℝ) / d := one_div_pos.mpr (Nat.cast_pos.mpr hd)
  have hNc_pos : 0 < Nc := zero_lt_one.trans_le hNc
  have hNs_nonneg : 0 ≤ Ns := hNc_pos.le.trans hN
  have hlog_nonneg : 0 ≤ Real.log Nc := Real.log_nonneg hNc
  have hlog_le : Real.log Nc ≤ Real.log Ns := Real.log_le_log hNc_pos hN
  simp only [knnCost_apply]
  refine max_le_max ?_ (mul_le_mul hN hlog_le hlog_nonneg hNs_nonneg)
  have hpow_nonneg : 0 ≤ ((ρStar * Ns) ^ ((1 : ℝ) / d) + 1) ^ d := by positivity
  gcongr

/-- Subsample percentage monotonicity (`AF_arxiv.tex`, line 958): for $N_c(p) = (p / 100) N_s$,
increasing $0 < p_1 \le p_2$ with $(100 / p_1) \le N_s$ increases `knnCost`. -/
theorem knnCost_subsample_mono {d : ℕ} (hd : 1 ≤ d) {ρStar Ns p₁ p₂ : ℝ}
    (hρ : 0 ≤ ρStar) (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂) (hNs : 100 / p₁ ≤ Ns) :
    knnCost d ρStar ((p₁ / 100) * Ns) ≤ knnCost d ρStar ((p₂ / 100) * Ns) := by
  have hNc1 : 1 ≤ (p₁ / 100) * Ns := by
    have h1 : (p₁ / 100) * (100 / p₁) = 1 := by field_simp [hp₁.ne']
    calc (1 : ℝ) = (p₁ / 100) * (100 / p₁) := h1.symm
      _ ≤ (p₁ / 100) * Ns := mul_le_mul_of_nonneg_left hNs (by positivity)
  have hNs0 : 0 ≤ Ns := le_trans (by positivity) hNs
  have hle : (p₁ / 100) * Ns ≤ (p₂ / 100) * Ns := by gcongr
  exact knnCost_mono_sample hd hρ hNc1 hle

/-- Subsample percentage reduction (`AF_arxiv.tex`, line 958): for $0 < p \le 100$ and
$(100 / p) \le N_s$, the subsampled $k$-NN cost at $N_c = (p / 100) N_s$ does not exceed the
full-sample $k$-NN cost at $N_s$. -/
theorem knnCost_subsample_le_full {d : ℕ} (hd : 1 ≤ d) {ρStar Ns p : ℝ}
    (hρ : 0 ≤ ρStar) (hp₀ : 0 < p) (hp₁ : p ≤ 100) (hNs : 100 / p ≤ Ns) :
    knnCost d ρStar ((p / 100) * Ns) ≤ knnCost d ρStar Ns := by
  have hfull : (100 / 100 : ℝ) * Ns = Ns := by norm_num
  simpa only [hfull] using knnCost_subsample_mono hd hρ hp₀ hp₁ hNs

/-- Elementary polynomial bound $((\rho^* N)^{1/d} + 1)^d \le 2^d (\rho^* N + 1)$ for
$d \ge 1$ and $\rho^*, N \ge 0$. -/
theorem rpow_one_div_add_one_pow_le {d : ℕ} (hd : 1 ≤ d) {ρStar N : ℝ}
    (hρ : 0 ≤ ρStar) (hN : 0 ≤ N) :
    ((ρStar * N) ^ ((1 : ℝ) / d) + 1) ^ d ≤ 2 ^ d * (ρStar * N + 1) := by
  have hx : 0 ≤ ρStar * N := mul_nonneg hρ hN
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  set a := (ρStar * N) ^ ((1 : ℝ) / d)
  have ha_nonneg : 0 ≤ a := Real.rpow_nonneg hx _
  have ha_pow : a ^ d = ρStar * N := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hd_ne, Real.rpow_one]
  rcases le_total a 1 with ha | ha
  · calc (a + 1) ^ d ≤ 2 ^ d := by gcongr; linarith
      _ = 2 ^ d * 1 := (mul_one _).symm
      _ ≤ 2 ^ d * (ρStar * N + 1) := by gcongr; linarith
  · calc (a + 1) ^ d ≤ (2 * a) ^ d := by gcongr; linarith
      _ = 2 ^ d * (ρStar * N) := by rw [mul_pow, ha_pow]
      _ ≤ 2 ^ d * (ρStar * N + 1) := by gcongr; linarith

/-- The $k$-NN complexity `knnCost d ρStar` is $\mathcal{O}(N \log N)$ as $N \to \infty$. -/
theorem knnCost_isBigO {d : ℕ} (hd : 1 ≤ d) {ρStar : ℝ} (hρ : 0 ≤ ρStar) :
    knnCost d ρStar =O[atTop] fun N ↦ N * Real.log N := by
  refine IsBigO.of_bound (2 ^ d * (ρStar + 1)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
  have hN₀ : 0 ≤ N := zero_le_one.trans hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN
  have hfirst : ((ρStar * N) ^ ((1 : ℝ) / d) + 1) ^ d * Real.log N ≤
      2 ^ d * (ρStar + 1) * (N * Real.log N) := by
    calc ((ρStar * N) ^ ((1 : ℝ) / d) + 1) ^ d * Real.log N
          ≤ (2 ^ d * (ρStar * N + 1)) * Real.log N := by
            gcongr; exact rpow_one_div_add_one_pow_le hd hρ hN₀
      _ ≤ (2 ^ d * (ρStar * N + N)) * Real.log N := by gcongr
      _ = 2 ^ d * (ρStar + 1) * (N * Real.log N) := by ring
  have hcoeff : 1 ≤ 2 ^ d * (ρStar + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)
  have hsecond : N * Real.log N ≤ 2 ^ d * (ρStar + 1) * (N * Real.log N) := by
    have hprod : 0 ≤ N * Real.log N := mul_nonneg hN₀ hlog
    simpa [one_mul] using mul_le_mul_of_nonneg_right hcoeff hprod
  have hmax_nonneg : 0 ≤ knnCost d ρStar N := by
    rw [knnCost_apply]
    exact le_max_of_le_right (mul_nonneg hN₀ hlog)
  rw [Real.norm_of_nonneg hmax_nonneg, Real.norm_of_nonneg (mul_nonneg hN₀ hlog), knnCost_apply]
  exact max_le hfirst hsecond

/-- Strict asymptotic dominance over quadratic exhaustive distance computation:
`knnCost d ρStar` is $o(d N^2)$ as $N \to \infty$. -/
theorem knnCost_isLittleO_quadratic {d : ℕ} (hd : 1 ≤ d) {ρStar : ℝ} (hρ : 0 ≤ ρStar) :
    knnCost d ρStar =o[atTop] fun N ↦ (d : ℝ) * N ^ 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  have hlog : (fun N : ℝ ↦ N * Real.log N) =o[atTop] fun N : ℝ ↦ N ^ 2 := by
    have h := (isBigO_refl (fun N : ℝ ↦ N) atTop).mul_isLittleO Real.isLittleO_log_id_atTop
    simpa [sq] using h
  have hquad : (fun N : ℝ ↦ N ^ 2) =O[atTop] fun N : ℝ ↦ (d : ℝ) * N ^ 2 :=
    (isBigO_refl (fun N : ℝ ↦ N ^ 2) atTop).const_mul_right hd_ne
  exact (knnCost_isBigO hd hρ).trans_isLittleO (hlog.trans_isBigO hquad)

/-- Ratio of the $k$-NN complexity to exhaustive quadratic complexity $d N^2$ tends to `0`
as $N \to \infty$. -/
theorem tendsto_knnCost_div_quadratic {d : ℕ} (hd : 1 ≤ d) {ρStar : ℝ} (hρ : 0 ≤ ρStar) :
    Tendsto (fun N : ℝ ↦ knnCost d ρStar N / ((d : ℝ) * N ^ 2)) atTop (𝓝 0) :=
  (knnCost_isLittleO_quadratic hd hρ).tendsto_div_nhds_zero

/-- Strict asymptotic dominance over exhaustive sorting complexity (`AF_arxiv.tex`, line 950):
`knnCost d ρStar` is $o(N^2 \log N)$ as $N \to \infty$. -/
theorem knnCost_isLittleO_sq_log {d : ℕ} (hd : 1 ≤ d) {ρStar : ℝ} (hρ : 0 ≤ ρStar) :
    knnCost d ρStar =o[atTop] fun N ↦ N ^ 2 * Real.log N := by
  have hid : (fun N : ℝ ↦ N) =o[atTop] fun N : ℝ ↦ N ^ 2 := by
    refine isLittleO_iff_tendsto' ?_ |>.mpr ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN hsq
      exfalso
      exact (pow_pos hN 2).ne' hsq
    · have hcongr : (fun N : ℝ ↦ N / N ^ 2) =ᶠ[atTop] fun N : ℝ ↦ N⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
        rw [sq, div_mul_cancel_left₀ hN.ne']
      exact tendsto_inv_atTop_zero.congr' hcongr.symm
  have hlog : (fun N : ℝ ↦ N * Real.log N) =o[atTop] fun N : ℝ ↦ N ^ 2 * Real.log N :=
    hid.mul_isBigO (isBigO_refl (fun N : ℝ ↦ Real.log N) atTop)
  exact (knnCost_isBigO hd hρ).trans_isLittleO hlog

/-- Ratio of `knnCost` to sorting complexity $N^2 \log N$ tends to `0` as $N \to \infty$. -/
theorem tendsto_knnCost_div_sq_log {d : ℕ} (hd : 1 ≤ d) {ρStar : ℝ} (hρ : 0 ≤ ρStar) :
    Tendsto (fun N : ℝ ↦ knnCost d ρStar N / (N ^ 2 * Real.log N)) atTop (𝓝 0) :=
  (knnCost_isLittleO_sq_log hd hρ).tendsto_div_nhds_zero

/-- Strict asymptotic dominance over the full exhaustive search cost (`AF_arxiv.tex`, line 950):
`knnCost d ρStar` is $o(d N^2 + N^2 \log N)$ as $N \to \infty$. -/
theorem knnCost_isLittleO_exhaustive {d : ℕ} (hd : 1 ≤ d) {ρStar : ℝ} (hρ : 0 ≤ ρStar) :
    knnCost d ρStar =o[atTop] fun N ↦ (d : ℝ) * N ^ 2 + N ^ 2 * Real.log N := by
  have hO : (fun N : ℝ ↦ N ^ 2 * Real.log N) =O[atTop]
      fun N ↦ (d : ℝ) * N ^ 2 + N ^ 2 * Real.log N := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
    have hlog : 0 ≤ Real.log N := Real.log_nonneg hN
    have h1 : 0 ≤ N ^ 2 * Real.log N := mul_nonneg (sq_nonneg N) hlog
    have h2 : 0 ≤ (d : ℝ) * N ^ 2 := mul_nonneg (Nat.cast_nonneg d) (sq_nonneg N)
    rw [one_mul, Real.norm_of_nonneg h1, Real.norm_of_nonneg (add_nonneg h2 h1)]
    linarith
  exact (knnCost_isLittleO_sq_log hd hρ).trans_isBigO hO

/-- Ratio of `knnCost` to the full exhaustive search cost $d N^2 + N^2 \log N$ tends to `0` as
$N \to \infty$. -/
theorem tendsto_knnCost_div_exhaustive {d : ℕ} (hd : 1 ≤ d) {ρStar : ℝ} (hρ : 0 ≤ ρStar) :
    Tendsto (fun N : ℝ ↦ knnCost d ρStar N / ((d : ℝ) * N ^ 2 + N ^ 2 * Real.log N))
      atTop (𝓝 0) :=
  (knnCost_isLittleO_exhaustive hd hρ).tendsto_div_nhds_zero

end Complexity

end Papers.arxiv_2307_12044
