module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manfredini, Stefano Pagliarani,
   Sergio Polidoro, "Intrinsic H\"older spaces for fractional kinetic operators",
   arXiv:2309.16350, https://arxiv.org/abs/2309.16350, DOI:
   https://doi.org/10.1007/s00028-025-01062-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16350.IntrinsicHolder
public import Mathlib.Data.Pi.Interval

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Intrinsic Taylor Approximations along $Y$ and $Z_i$

Quantitative Taylor remainder bounds along $e^{\tau Y}$ (Remark 3.1) and $e^{\tau Z_w}$,
$\partial_v^\beta$ (Remark 3.2) in intrinsic Hölder spaces $C^\alpha$ under standard Lean axioms.

## Source correspondence

* `ManfrediniPagliaraniPolidoro_arxiv.tex` (`arXiv:2309.16350v1`):
  - Section 3, Remark `rem:eq:mean_value_Yn` (`\eqref{eq:mean_value_Yn_loc}`,
    `\eqref{eq:mean_value_Yn_B}`): `iterYDeriv_inIntrinsicHolder`, `iterYDeriv_seminorm_le`,
    `hasDerivAt_iterYDeriv_expY`, `exists_lagrange_remainder_Y`, `abs_sub_taylorY_le`.
  - Section 3, Remark `rem:eq:mean_value_Zn` (`\eqref{eq:mean_value_Zn_B}`): `iterZDeriv`,
    `ZDeriv_eq_sum_ZiDeriv`, `iterZiDeriv_inIntrinsicHolder`, `iterZiDeriv_seminorm_le`,
    `iterZDeriv_inIntrinsicHolder`, `iterZDeriv_seminorm_le`, `abs_sub_taylorZDir_le`,
    `abs_sub_taylorZ_le`.
-/

public section
noncomputable section

open Finset Filter Set KineticTransport.GalileanGroup
open scoped Topology

namespace Papers.arxiv_2309_16350

variable {d : ℕ}

private lemma sum_coordBasis_repr (w : VecSpace d) :
    ∑ i : Fin d, w.ofLp i • coordBasis i = w := by
  have hcb : ∀ i : Fin d, EuclideanSpace.basisFun (Fin d) ℝ i = coordBasis i := fun i ↦ by
    ext j; simp
  simpa [hcb] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w

private lemma norm_coordBasis (i : Fin d) : ‖coordBasis i‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp

/-! ### 1. Generic Flow Taylor Engine & Regime Extraction Helpers -/

private lemma flow_hasDerivAt {φ : ℝ → PhaseSpace d → PhaseSpace d}
    (hφ_add : ∀ σ τ z, φ (σ + τ) z = φ σ (φ τ z))
    {seq : ℕ → PhaseSpace d → ℝ} {n : ℕ}
    (hD : ∀ j < n, ∀ w, HasDerivAt (fun r ↦ seq j (φ r w)) (seq (j + 1) w) 0)
    {j : ℕ} (hj : j < n) (z : PhaseSpace d) (τ : ℝ) :
    HasDerivAt (fun s ↦ seq j (φ s z)) (seq (j + 1) (φ τ z)) τ := by
  have hd : HasDerivAt (fun s : ℝ ↦ s + (-τ)) 1 τ := by
    simpa using (hasDerivAt_id τ).add_const (-τ)
  have h0 : HasDerivAt (fun r ↦ seq j (φ r (φ τ z))) (seq (j + 1) (φ τ z))
      ((fun s : ℝ ↦ s + (-τ)) τ) := by
    dsimp only; rw [add_neg_cancel]; exact hD j hj (φ τ z)
  simpa [Function.comp_def, ← hφ_add, add_assoc, neg_add_cancel] using h0.comp τ hd

private lemma flow_iteratedDeriv {φ : ℝ → PhaseSpace d → PhaseSpace d}
    (hφ_add : ∀ σ τ z, φ (σ + τ) z = φ σ (φ τ z))
    {seq : ℕ → PhaseSpace d → ℝ} {n : ℕ}
    (hD : ∀ j < n, ∀ w, HasDerivAt (fun r ↦ seq j (φ r w)) (seq (j + 1) w) 0)
    {k : ℕ} (hk : k ≤ n) (z : PhaseSpace d) (s : ℝ) :
    iteratedDeriv k (fun r ↦ seq 0 (φ r z)) s = seq k (φ s z) := by
  induction k generalizing s with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun r ↦ seq 0 (φ r z)) =
      fun r ↦ seq k (φ r z) from funext fun r ↦ ih (Nat.le_of_succ_le hk) r]
    exact (flow_hasDerivAt hφ_add hD (Nat.lt_of_succ_le hk) z s).deriv

private lemma flow_contDiff_nat {φ : ℝ → PhaseSpace d → PhaseSpace d}
    (hφ_add : ∀ σ τ z, φ (σ + τ) z = φ σ (φ τ z))
    {seq : ℕ → PhaseSpace d → ℝ} {m : ℕ}
    (hD : ∀ j < m + 1, ∀ w, HasDerivAt (fun r ↦ seq j (φ r w)) (seq (j + 1) w) 0)
    (z : PhaseSpace d) : ContDiff ℝ m (fun r ↦ seq 0 (φ r z)) := by
  rw [contDiff_nat_iff_iteratedDeriv]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [show iteratedDeriv k (fun r ↦ seq 0 (φ r z)) = fun r ↦ seq k (φ r z) from
      funext fun r ↦ flow_iteratedDeriv hφ_add hD (Nat.le_succ_of_le hk) z r]
    exact continuous_iff_continuousAt.mpr fun s ↦
      (flow_hasDerivAt hφ_add hD (Nat.lt_succ_of_le hk) z s).continuousAt
  · rw [show iteratedDeriv k (fun r ↦ seq 0 (φ r z)) = fun r ↦ seq k (φ r z) from
      funext fun r ↦ flow_iteratedDeriv hφ_add hD (Nat.lt_succ_of_lt hk).le z r]
    exact fun s ↦ (flow_hasDerivAt hφ_add hD (Nat.lt_succ_of_lt hk) z s).differentiableAt

private lemma flow_lagrange_remainder {φ : ℝ → PhaseSpace d → PhaseSpace d}
    (hφ0 : ∀ z, φ 0 z = z) (hφ_add : ∀ σ τ z, φ (σ + τ) z = φ σ (φ τ z))
    {seq : ℕ → PhaseSpace d → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hD : ∀ j < n, ∀ w, HasDerivAt (fun r ↦ seq j (φ r w)) (seq (j + 1) w) 0)
    (z : PhaseSpace d) (τ : ℝ) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      seq 0 (φ τ z) - ∑ j ∈ Finset.range (n + 1), (τ ^ j / (j.factorial : ℝ)) * seq j z =
        (τ ^ n / (n.factorial : ℝ)) * (seq n (φ (δ * τ) z) - seq n z) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  by_cases hτ : τ = 0
  · subst hτ; exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      by simp [hφ0, Finset.sum_range_succ', zero_pow (Nat.succ_ne_zero m)]⟩
  · have hf : ContDiff ℝ m (fun r ↦ seq 0 (φ r z)) := flow_contDiff_nat hφ_add hD z
    have hcongr : ∀ x ∈ uIoo 0 τ,
        iteratedDerivWithin m (fun r ↦ seq 0 (φ r z)) (uIcc 0 τ) =ᶠ[𝓝 x]
          iteratedDeriv m (fun r ↦ seq 0 (φ r z)) := fun x hx ↦ by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hτ))
        hf.contDiffAt (Ioo_subset_Icc_self hy)
    have hdiff_m : DifferentiableOn ℝ
        (iteratedDerivWithin m (fun r ↦ seq 0 (φ r z)) (uIcc 0 τ)) (uIoo 0 τ) := fun x hx ↦ by
      have hdm : DifferentiableAt ℝ (iteratedDeriv m (fun r ↦ seq 0 (φ r z))) x := by
        rw [show iteratedDeriv m (fun r ↦ seq 0 (φ r z)) = fun r ↦ seq m (φ r z) from
          funext fun r ↦ flow_iteratedDeriv hφ_add hD (Nat.le_succ m) z r]
        exact (flow_hasDerivAt hφ_add hD (Nat.lt_succ_self m) z x).differentiableAt
      exact (hdm.congr_of_eventuallyEq (hcongr x hx)).differentiableWithinAt
    obtain ⟨s', hs', hrem⟩ := taylor_mean_remainder_lagrange (x₀ := 0) (x := τ) (n := m)
      (Ne.symm hτ) hf.contDiffOn hdiff_m
    have htay : taylorWithinEval (fun r ↦ seq 0 (φ r z)) m (uIcc 0 τ) 0 τ =
        ∑ j ∈ Finset.range (m + 1), (τ ^ j / (j.factorial : ℝ)) * seq j z := by
      rw [taylor_within_apply]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_m : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv (n := j)
        (uniqueDiffOn_uIcc (Ne.symm hτ)) (hf.of_le (Nat.cast_le.mpr hj_m)).contDiffAt
        left_mem_uIcc,
        flow_iteratedDeriv hφ_add hD (Nat.le_succ_of_le hj_m) z 0, hφ0, sub_zero]; ring
    have hm_rem : iteratedDerivWithin (m + 1) (fun r ↦ seq 0 (φ r z)) (uIcc 0 τ) s' =
        seq (m + 1) (φ s' z) := by
      have hs'_nhds : Set.uIcc 0 τ ∈ 𝓝 s' :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs') Ioo_subset_Icc_self
      rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds hs'_nhds,
        (hcongr s' hs').deriv_eq, ← iteratedDeriv_succ, flow_iteratedDeriv hφ_add hD le_rfl z s']
    rw [htay, hm_rem, sub_zero] at hrem
    have hδ : s' / τ ∈ Set.Ioo (0 : ℝ) 1 := by
      rcases lt_or_gt_of_ne hτ with hneg | hpos
      · rw [uIoo_of_gt hneg] at hs'
        exact ⟨div_pos_of_neg_of_neg hs'.2 hneg, (div_lt_one_of_neg hneg).mpr hs'.1⟩
      · rw [uIoo_of_lt hpos] at hs'
        exact ⟨div_pos hs'.1 hpos, (div_lt_one hpos).mpr hs'.2⟩
    refine ⟨s' / τ, hδ, ?_⟩
    rw [div_mul_cancel₀ s' hτ, Finset.sum_range_succ, ← sub_sub, hrem]
    push_cast [Nat.factorial_succ]; rw [pow_succ τ m]; ring

/-- Single-step $Y$-differentiability and regularity decrement for $\alpha > \vartheta$. -/
theorem step_Y_of_theta_lt {θ α : ℝ} (hθ : 0 < θ) (hα : θ < α) {u : PhaseSpace d → ℝ}
    (hu : InIntrinsicHolder θ α u) :
    (∀ z, HasDerivAt (fun r ↦ u (expY r z)) (YDeriv u z) 0) ∧
      InIntrinsicHolder θ (α - θ) (YDeriv u) ∧
      intrinsicHolderSeminorm θ (α - θ) (YDeriv u) ≤ intrinsicHolderSeminorm θ α u := by
  by_cases hmax : α ≤ max 1 θ
  · have hθ1 : θ < 1 := by by_contra h; rw [max_eq_right (le_of_not_gt h)] at hmax; linarith
    have hα1 : α ≤ 1 := by rwa [max_eq_left hθ1.le] at hmax
    obtain ⟨hd, hY, _⟩ := (inIntrinsicHolder_iff_mid_lt hθ hθ1 hα hα1 u).mp hu
    have hsem := intrinsicHolderSeminorm_eq_mid_lt hθ hθ1 hα hα1 u
    have h0 : 0 ≤ ∑ i : Fin d, zHolderSeminorm i α u :=
      Finset.sum_nonneg fun i _ ↦ zHolderSeminorm_nonneg i α u
    exact ⟨fun z ↦ (hd z).hasDerivAt, hY, by linarith⟩
  · have hgt : max 1 θ < α := lt_of_not_ge hmax
    obtain ⟨hd, hY, _, _⟩ := (inIntrinsicHolder_iff_gt_max hθ hgt u).mp hu
    have hsem := intrinsicHolderSeminorm_eq_gt_max hθ hgt u
    have h0 : 0 ≤ ∑ i : Fin d, intrinsicHolderSeminorm θ (α - 1) (ZiDeriv i u) :=
      Finset.sum_nonneg fun i _ ↦ intrinsicHolderSeminorm_nonneg θ (α - 1) (ZiDeriv i u)
    exact ⟨fun z ↦ (hd z).hasDerivAt, hY, by linarith⟩

/-- Single-step $Z_i$-differentiability and regularity decrement for $\alpha > 1$. -/
theorem step_Zi_of_one_lt {θ α : ℝ} (hθ : 0 < θ) (hα : 1 < α) {u : PhaseSpace d → ℝ}
    (hu : InIntrinsicHolder θ α u) :
    (∀ (i : Fin d) z, HasDerivAt (fun r ↦ u (expZ (coordBasis i) r z)) (ZiDeriv i u z) 0) ∧
      (∀ i : Fin d, InIntrinsicHolder θ (α - 1) (ZiDeriv i u)) ∧
      ∑ i : Fin d, intrinsicHolderSeminorm θ (α - 1) (ZiDeriv i u) ≤
        intrinsicHolderSeminorm θ α u := by
  by_cases hmax : α ≤ max 1 θ
  · have hθ1 : 1 < θ := by by_contra h; rw [max_eq_left (le_of_not_gt h)] at hmax; linarith
    have hαθ : α ≤ θ := by rwa [max_eq_right hθ1.le] at hmax
    obtain ⟨_, hd, hZ⟩ := (inIntrinsicHolder_iff_mid_gt hθ1 hα hαθ u).mp hu
    have hsem := intrinsicHolderSeminorm_eq_mid_gt hθ1 hα hαθ u
    have h0 : 0 ≤ yHolderSeminorm θ α u := yHolderSeminorm_nonneg θ α u
    exact ⟨fun i z ↦ (hd i z).hasDerivAt, hZ, by linarith⟩
  · have hgt : max 1 θ < α := lt_of_not_ge hmax
    obtain ⟨_, _, hd, hZ⟩ := (inIntrinsicHolder_iff_gt_max hθ hgt u).mp hu
    have hsem := intrinsicHolderSeminorm_eq_gt_max hθ hgt u
    have h0 : 0 ≤ intrinsicHolderSeminorm θ (α - θ) (YDeriv u) :=
      intrinsicHolderSeminorm_nonneg θ (α - θ) (YDeriv u)
    exact ⟨fun i z ↦ (hd i z).hasDerivAt, hZ, by linarith⟩

/-- For $0 < \alpha \le \vartheta$, every $u \in C^\alpha$ is $Y$-Hölder of exponent $\alpha$
with $\|u\|_{C_Y^\alpha} \le \|u\|_{C^\alpha}$. -/
theorem holder_base_of_le_theta {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α) (hα : α ≤ θ)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u) :
    InYHolder θ α u ∧ yHolderSeminorm θ α u ≤ intrinsicHolderSeminorm θ α u := by
  by_cases h1 : α ≤ min 1 θ
  · have hsem := intrinsicHolderSeminorm_eq_le_min hθ hα0 h1 u
    have h0 : 0 ≤ ∑ i : Fin d, zHolderSeminorm i α u :=
      Finset.sum_nonneg fun i _ ↦ zHolderSeminorm_nonneg i α u
    exact ⟨((inIntrinsicHolder_iff_le_min hθ hα0 h1 u).mp hu).1, by linarith⟩
  · have hθ1 : 1 < θ := by by_contra h; rw [min_eq_right (le_of_not_gt h)] at h1; exact h1 hα
    have hα1 : 1 < α := by have := min_eq_left hθ1.le; linarith [not_le.mp h1]
    have hsem := intrinsicHolderSeminorm_eq_mid_gt hθ1 hα1 hα u
    have h0 : 0 ≤ ∑ i : Fin d, intrinsicHolderSeminorm θ (α - 1) (ZiDeriv i u) :=
      Finset.sum_nonneg fun i _ ↦ intrinsicHolderSeminorm_nonneg θ (α - 1) (ZiDeriv i u)
    exact ⟨((inIntrinsicHolder_iff_mid_gt hθ1 hα1 hα u).mp hu).1, by linarith⟩

/-- For $0 < \alpha \le 1$, every $u \in C^\alpha$ is $Z_i$-Hölder with sum bound
$\sum_i \|u\|_{C_{Z_i}^\alpha} \le \|u\|_{C^\alpha}$. -/
theorem holder_base_of_le_one {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α) (hα : α ≤ 1)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u) :
    (∀ i : Fin d, InZHolder i α u) ∧
      ∑ i : Fin d, zHolderSeminorm i α u ≤ intrinsicHolderSeminorm θ α u := by
  by_cases h1 : α ≤ min 1 θ
  · have hsem := intrinsicHolderSeminorm_eq_le_min hθ hα0 h1 u
    have h0 : 0 ≤ yHolderSeminorm θ α u := yHolderSeminorm_nonneg θ α u
    exact ⟨((inIntrinsicHolder_iff_le_min hθ hα0 h1 u).mp hu).2, by linarith⟩
  · have hθ1 : θ < 1 := by by_contra h; rw [min_eq_left (le_of_not_gt h)] at h1; exact h1 hα
    have hαθ : θ < α := by have := min_eq_right hθ1.le; linarith [not_le.mp h1]
    have hsem := intrinsicHolderSeminorm_eq_mid_lt hθ hθ1 hαθ hα u
    have h0 : 0 ≤ intrinsicHolderSeminorm θ (α - θ) (YDeriv u) :=
      intrinsicHolderSeminorm_nonneg θ (α - θ) (YDeriv u)
    exact ⟨((inIntrinsicHolder_iff_mid_lt hθ hθ1 hαθ hα u).mp hu).2.2, by linarith⟩

/-- The identically zero function belongs to $C^\alpha$ for every $\vartheta, \alpha > 0$. -/
theorem inIntrinsicHolder_zero {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) :
    InIntrinsicHolder (d := d) θ α 0 := by
  suffices h : ∀ (k : ℕ) (a : ℝ), 0 < a → Nat.ceil (a / min 1 θ) ≤ k →
      InIntrinsicHolder (d := d) θ a 0 from h _ α hα le_rfl
  have hy0 : ∀ a, InYHolder (d := d) θ a 0 :=
    fun _ ↦ inYHolder_of_bound (C := 0) fun _ _ _ ↦ by simp
  have hz0 : ∀ i a, InZHolder (d := d) i a 0 :=
    fun _ _ ↦ inZHolder_of_bound (C := 0) fun _ _ _ ↦ by simp
  have hY0 : YDeriv (0 : PhaseSpace d → ℝ) = 0 := funext fun z ↦ YDeriv_const 0 z
  have hZ0 : ∀ i : Fin d, ZiDeriv i (0 : PhaseSpace d → ℝ) = 0 :=
    fun i ↦ funext fun z ↦ ZiDeriv_const i 0 z
  intro k; induction k with
  | zero => intro a ha hk; exact False.elim (Nat.not_lt_zero _
      (lt_of_lt_of_le (Nat.ceil_pos.mpr (div_pos ha (lt_min zero_lt_one hθ))) hk))
  | succ k ih =>
    intro a ha hk
    have hm_pos : 0 < min 1 θ := lt_min zero_lt_one hθ
    have hdec : ∀ c : ℝ, min 1 θ ≤ c → c < a → Nat.ceil ((a - c) / min 1 θ) ≤ k := by
      intro c hc hca
      have hlt : Nat.ceil ((a - c) / min 1 θ) < Nat.ceil (a / min 1 θ) := by
        by_contra hle; push Not at hle
        have h1 : 1 ≤ c / min 1 θ := (one_le_div hm_pos).mpr hc
        have hsub : (a - c) / min 1 θ ≤ a / min 1 θ - 1 := by rw [sub_div]; linarith
        have := Nat.ceil_lt_add_one (div_pos (sub_pos.mpr hca) hm_pos).le
        have := Nat.le_ceil (a / min 1 θ)
        have : (Nat.ceil (a / min 1 θ) : ℝ) ≤ (Nat.ceil ((a - c) / min 1 θ) : ℝ) :=
          Nat.cast_le.mpr hle
        linarith
      exact Nat.le_of_lt_succ (lt_of_lt_of_le hlt hk)
    by_cases h1 : a ≤ min 1 θ
    · rw [inIntrinsicHolder_iff_le_min hθ ha h1]; exact ⟨hy0 a, fun i ↦ hz0 i a⟩
    · by_cases h2 : a ≤ max 1 θ
      · by_cases hθ1 : θ < 1
        · have hθa : θ < a := by have := min_eq_right hθ1.le; linarith [not_le.mp h1]
          have ha1 : a ≤ 1 := by rwa [max_eq_left hθ1.le] at h2
          rw [inIntrinsicHolder_iff_mid_lt hθ hθ1 hθa ha1, hY0]
          exact ⟨fun _ ↦ differentiableAt_const 0,
            ih (a - θ) (sub_pos.mpr hθa) (hdec θ (min_le_right 1 θ) hθa), fun i ↦ hz0 i a⟩
        · have hθgt : 1 < θ := lt_of_le_of_ne (le_of_not_gt hθ1)
            (by rintro rfl; simp at h1 h2; linarith)
          have h1a : 1 < a := by have := min_eq_left hθgt.le; linarith [not_le.mp h1]
          have haθ : a ≤ θ := by rwa [max_eq_right hθgt.le] at h2
          rw [inIntrinsicHolder_iff_mid_gt hθgt h1a haθ]; simp only [hZ0]
          exact ⟨hy0 a, fun _ _ ↦ differentiableAt_const 0,
            fun _ ↦ ih (a - 1) (sub_pos.mpr h1a) (hdec 1 (min_le_left 1 θ) h1a)⟩
      · have hgt : max 1 θ < a := lt_of_not_ge h2
        have hθa : θ < a := lt_of_le_of_lt (le_max_right 1 θ) hgt
        have h1a : 1 < a := lt_of_le_of_lt (le_max_left 1 θ) hgt
        rw [inIntrinsicHolder_iff_gt_max hθ hgt, hY0]; simp only [hZ0]
        exact ⟨fun _ ↦ differentiableAt_const 0,
          ih (a - θ) (sub_pos.mpr hθa) (hdec θ (min_le_right 1 θ) hθa),
          fun _ _ ↦ differentiableAt_const 0,
          fun _ ↦ ih (a - 1) (sub_pos.mpr h1a) (hdec 1 (min_le_left 1 θ) h1a)⟩

/-! ### 2. Iterated Drift Derivatives and Remark 3.1 (`rem:eq:mean_value_Yn`) -/

/-- Zeroth iterated drift derivative $Y^0 u = u$. -/
theorem iterYDeriv_zero (u : PhaseSpace d → ℝ) : iterYDeriv 0 u = u :=
  funext fun z ↦ by rw [iterYDeriv_apply]; rfl

/-- Successive step identity $Y^{j+1} u = Y (Y^j u)$. -/
theorem iterYDeriv_succ (j : ℕ) (u : PhaseSpace d → ℝ) :
    iterYDeriv (j + 1) u = YDeriv (iterYDeriv j u) := by
  have hj : (YDeriv)^[j] u = iterYDeriv j u := funext fun z ↦ (iterYDeriv_apply j u z).symm
  ext z; rw [iterYDeriv_apply, Function.iterate_succ_apply', hj]

private lemma iterYDeriv_reg_and_seminorm {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ (θ * (n : ℝ) + γ) u)
    {j : ℕ} (hj : j ≤ n) :
    InIntrinsicHolder θ (θ * ((n - j : ℕ) : ℝ) + γ) (iterYDeriv j u) ∧
      intrinsicHolderSeminorm θ (θ * ((n - j : ℕ) : ℝ) + γ) (iterYDeriv j u) ≤
        intrinsicHolderSeminorm θ (θ * (n : ℝ) + γ) u := by
  induction j with
  | zero => rw [iterYDeriv_zero]; simpa using hu
  | succ j ih =>
    have hj_lt : j < n := Nat.lt_of_succ_le hj
    obtain ⟨ih_reg, ih_sem⟩ := ih hj_lt.le
    have hα : θ < θ * ((n - j : ℕ) : ℝ) + γ := by
      have hge : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj_lt
      nlinarith
    obtain ⟨_, hY_reg, hY_sem⟩ := step_Y_of_theta_lt hθ hα ih_reg
    have heq : θ * ((n - j : ℕ) : ℝ) + γ - θ = θ * ((n - (j + 1) : ℕ) : ℝ) + γ := by
      have hsub : ((n - (j + 1) : ℕ) : ℝ) = ((n - j : ℕ) : ℝ) - 1 := by
        rw [← Nat.sub_sub, Nat.cast_sub (Nat.sub_pos_of_lt hj_lt), Nat.cast_one]
      rw [hsub]; ring
    rw [iterYDeriv_succ, ← heq]; exact ⟨hY_reg, hY_sem.trans ih_sem⟩

/-- If $u \in C^{\vartheta n + \gamma}$ with $\vartheta, \gamma > 0$, then $Y^j u \in
C^{\vartheta(n-j) + \gamma}$ for every $j \le n$. -/
theorem iterYDeriv_inIntrinsicHolder {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ (θ * (n : ℝ) + γ) u)
    {j : ℕ} (hj : j ≤ n) :
    InIntrinsicHolder θ (θ * ((n - j : ℕ) : ℝ) + γ) (iterYDeriv j u) :=
  (iterYDeriv_reg_and_seminorm hθ hγ hu hj).1

/-- Seminorm bound $\|Y^j u\|_{C^{\vartheta(n-j) + \gamma}} \le \|u\|_{C^{\vartheta n + \gamma}}$
for $j \le n$. -/
theorem iterYDeriv_seminorm_le {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ (θ * (n : ℝ) + γ) u)
    {j : ℕ} (hj : j ≤ n) :
    intrinsicHolderSeminorm θ (θ * ((n - j : ℕ) : ℝ) + γ) (iterYDeriv j u) ≤
      intrinsicHolderSeminorm θ (θ * (n : ℝ) + γ) u :=
  (iterYDeriv_reg_and_seminorm hθ hγ hu hj).2

private lemma hasDerivAt_iterYDeriv_zero {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ (θ * (n : ℝ) + γ) u)
    (j : ℕ) (hj : j < n) (w : PhaseSpace d) :
    HasDerivAt (fun r ↦ iterYDeriv j u (expY r w)) (iterYDeriv (j + 1) u w) 0 := by
  have hα : θ < θ * ((n - j : ℕ) : ℝ) + γ := by
    have hge : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
    nlinarith
  rw [iterYDeriv_succ]
  exact (step_Y_of_theta_lt hθ hα (iterYDeriv_inIntrinsicHolder hθ hγ hu hj.le)).1 w

/-- For $j < n$, $\tau \mapsto Y^j u(e^{\tau Y}(z))$ is everywhere differentiable on $\mathbb{R}$
with derivative $Y^{j+1} u(e^{\tau Y}(z))$. -/
theorem hasDerivAt_iterYDeriv_expY {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ (θ * (n : ℝ) + γ) u)
    {j : ℕ} (hj : j < n) (z : PhaseSpace d) (τ : ℝ) :
    HasDerivAt (fun s ↦ iterYDeriv j u (expY s z)) (iterYDeriv (j + 1) u (expY τ z)) τ :=
  flow_hasDerivAt (seq := fun k ↦ iterYDeriv k u) expY_add
    (hasDerivAt_iterYDeriv_zero hθ hγ hu) hj z τ

/-- Remark 3.1 (`\eqref{eq:mean_value_Yn_loc}`): Lagrange mean-value remainder along $e^{\tau Y}$
for $n \ge 1$ and $u \in C^{\vartheta n + \gamma}$. -/
theorem exists_lagrange_remainder_Y {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    {n : ℕ} (hn : 1 ≤ n) {u : PhaseSpace d → ℝ}
    (hu : InIntrinsicHolder θ (θ * (n : ℝ) + γ) u) (z : PhaseSpace d) (τ : ℝ) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      u (expY τ z) -
          ∑ j ∈ Finset.range (n + 1), (τ ^ j / (j.factorial : ℝ)) * iterYDeriv j u z =
        (τ ^ n / (n.factorial : ℝ)) * (iterYDeriv n u (expY (δ * τ) z) - iterYDeriv n u z) := by
  have h := flow_lagrange_remainder (seq := fun k ↦ iterYDeriv k u) expY_zero expY_add hn
    (hasDerivAt_iterYDeriv_zero hθ hγ hu) z τ
  rwa [iterYDeriv_zero] at h

/-- Remark 3.1 (`\eqref{eq:mean_value_Yn_B}`): quantitative Taylor bound along $e^{\tau Y}$ for
$n \in \mathbb{N}$, $\gamma \in (0, \vartheta]$, and $u \in C^{\vartheta n + \gamma}$. -/
theorem abs_sub_taylorY_le {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) (hγθ : γ ≤ θ)
    (n : ℕ) {u : PhaseSpace d → ℝ}
    (hu : InIntrinsicHolder θ (θ * (n : ℝ) + γ) u) (z : PhaseSpace d) (τ : ℝ) :
    |u (expY τ z) -
        ∑ j ∈ Finset.range (n + 1), (τ ^ j / (j.factorial : ℝ)) * iterYDeriv j u z| ≤
      (1 / (n.factorial : ℝ)) * intrinsicHolderSeminorm θ (θ * (n : ℝ) + γ) u *
        |τ| ^ ((n : ℝ) + γ / θ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hu0 : InIntrinsicHolder θ γ u := by simpa using hu
    obtain ⟨hyY0, hsemY0⟩ := holder_base_of_le_theta hθ hγ hγθ hu0
    simp only [Nat.cast_zero, mul_zero, zero_add, Finset.range_one, Finset.sum_singleton,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, iterYDeriv_zero]
    exact (abs_expY_sub_le_yHolderSeminorm hθ hγ hyY0 z τ).trans
      (mul_le_mul_of_nonneg_right hsemY0 (Real.rpow_nonneg (abs_nonneg τ) _))
  · have hy_n : InIntrinsicHolder θ γ (iterYDeriv n u) := by
      simpa using iterYDeriv_inIntrinsicHolder hθ hγ hu le_rfl
    have hsem_n : intrinsicHolderSeminorm θ γ (iterYDeriv n u) ≤
        intrinsicHolderSeminorm θ (θ * (n : ℝ) + γ) u := by
      simpa using iterYDeriv_seminorm_le hθ hγ hu le_rfl
    obtain ⟨hyY, hsemY⟩ := holder_base_of_le_theta hθ hγ hγθ hy_n
    obtain ⟨δ, hδ, hrem⟩ := exists_lagrange_remainder_Y hθ hγ hn hu z τ
    rw [hrem, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have h2 : |δ * τ| ^ (γ / θ) ≤ |τ| ^ (γ / θ) := by
      rw [abs_mul, abs_of_pos hδ.1]
      exact Real.rpow_le_rpow (mul_nonneg hδ.1.le (abs_nonneg τ))
        (mul_le_of_le_one_left (abs_nonneg τ) hδ.2.le) (div_pos hγ hθ).le
    have hdiff : |iterYDeriv n u (expY (δ * τ) z) - iterYDeriv n u z| ≤
        intrinsicHolderSeminorm θ (θ * (n : ℝ) + γ) u * |τ| ^ (γ / θ) :=
      (abs_expY_sub_le_yHolderSeminorm hθ hγ hyY z (δ * τ)).trans
        (mul_le_mul (hsemY.trans hsem_n) h2 (Real.rpow_nonneg (abs_nonneg _) _)
          (intrinsicHolderSeminorm_nonneg _ _ _))
    by_cases hτ : τ = 0
    · subst hτ; have hexp_pos : 0 < (n : ℝ) + γ / θ := by
        have := div_pos hγ hθ; linarith [Nat.cast_nonneg (α := ℝ) n]
      simp [Nat.pos_iff_ne_zero.mp hn, Real.zero_rpow hexp_pos.ne']
    · have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      calc (|τ| ^ n / (n.factorial : ℝ)) *
            |iterYDeriv n u (expY (δ * τ) z) - iterYDeriv n u z|
        _ ≤ (|τ| ^ n / (n.factorial : ℝ)) *
              (intrinsicHolderSeminorm θ (θ * (n : ℝ) + γ) u * |τ| ^ (γ / θ)) :=
          mul_le_mul_of_nonneg_left hdiff (div_nonneg (pow_nonneg (abs_nonneg τ) n) hfac_pos.le)
        _ = (1 / (n.factorial : ℝ)) * intrinsicHolderSeminorm θ (θ * (n : ℝ) + γ) u *
              |τ| ^ ((n : ℝ) + γ / θ) := by
          rw [Real.rpow_add (abs_pos.mpr hτ), Real.rpow_natCast]; ring

/-! ### 3. Directional & Multi-Index Velocity Taylor Expansion — Remark 3.2 -/

/-- Iterated directional velocity derivative $Z_w^k u$. -/
def iterZDeriv (w : VecSpace d) (k : ℕ) (u : PhaseSpace d → ℝ) : PhaseSpace d → ℝ :=
  (ZDeriv w)^[k] u

theorem iterZDeriv_def (w : VecSpace d) (k : ℕ) (u : PhaseSpace d → ℝ) :
    iterZDeriv w k u = (ZDeriv w)^[k] u := by rw [iterZDeriv]

@[simp]
theorem iterZDeriv_apply (w : VecSpace d) (k : ℕ) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    iterZDeriv w k u z = (ZDeriv w)^[k] u z := by rw [iterZDeriv]

/-- Zeroth iterated directional velocity derivative $Z_w^0 u = u$. -/
theorem iterZDeriv_zero (w : VecSpace d) (u : PhaseSpace d → ℝ) : iterZDeriv w 0 u = u :=
  funext fun z ↦ by rw [iterZDeriv_apply]; rfl

private lemma iterZDeriv_succ (w : VecSpace d) (j : ℕ) (u : PhaseSpace d → ℝ) :
    iterZDeriv w (j + 1) u = ZDeriv w (iterZDeriv w j u) := by
  have hj : (ZDeriv w)^[j] u = iterZDeriv w j u := funext fun z ↦ (iterZDeriv_apply w j u z).symm
  ext z; rw [iterZDeriv_apply, Function.iterate_succ_apply', hj]

/-- For $0 < \alpha \le 1$, directional increment bound along $e^{\tau Z_w}$ in $C^\alpha$. -/
theorem abs_sub_expZ_le_of_le_one {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α) (hα : α ≤ 1)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u) (z : PhaseSpace d)
    (w : VecSpace d) (τ : ℝ) :
    |u (expZ w τ z) - u z| ≤
      (∑ i : Fin d, |w.ofLp i|) ^ α * intrinsicHolderSeminorm θ α u * |τ| ^ α := by
  obtain ⟨hzZ, hsemZ⟩ := holder_base_of_le_one hθ hα0 hα hu
  let S : ℝ := ∑ i : Fin d, |w.ofLp i|
  have hw_repr : ∑ i : Fin d, (τ * w.ofLp i) • coordBasis i = τ • w := by
    simp_rw [mul_smul, ← Finset.smul_sum, sum_coordBasis_repr]
  have htelescope : ∀ s : Finset (Fin d),
      |u ⟨z.t, z.x, z.v + ∑ i ∈ s, (τ * w.ofLp i) • coordBasis i⟩ - u z| ≤
        ∑ i ∈ s, zHolderSeminorm i α u * |τ * w.ofLp i| ^ α := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      let z' : PhaseSpace d := ⟨z.t, z.x, z.v + ∑ i ∈ s, (τ * w.ofLp i) • coordBasis i⟩
      have hpt : (⟨z.t, z.x, z.v + ∑ i ∈ insert a s, (τ * w.ofLp i) • coordBasis i⟩ :
          PhaseSpace d) = expZ (coordBasis a) (τ * w.ofLp a) z' := by
        ext <;> simp [z', Finset.sum_insert ha]; abel
      rw [hpt, Finset.sum_insert ha]
      exact (abs_sub_le _ _ _).trans
        (add_le_add (abs_expZ_sub_le_zHolderSeminorm hα0 (hzZ a) z' (τ * w.ofLp a)) ih)
  have hexp : expZ w τ z = ⟨z.t, z.x, z.v + ∑ i : Fin d, (τ * w.ofLp i) • coordBasis i⟩ := by
    ext <;> simp [hw_repr]
  rw [hexp]
  calc |u ⟨z.t, z.x, z.v + ∑ i : Fin d, (τ * w.ofLp i) • coordBasis i⟩ - u z|
    _ ≤ ∑ i : Fin d, zHolderSeminorm i α u * |τ * w.ofLp i| ^ α := htelescope Finset.univ
    _ ≤ ∑ i : Fin d, zHolderSeminorm i α u * (|τ| ^ α * S ^ α) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, Real.mul_rpow (abs_nonneg τ) (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _)
          (Finset.single_le_sum (fun j _ ↦ abs_nonneg (w.ofLp j)) (Finset.mem_univ i)) hα0.le)
        (Real.rpow_nonneg (abs_nonneg τ) _)) (zHolderSeminorm_nonneg i α u)
    _ ≤ S ^ α * intrinsicHolderSeminorm θ α u * |τ| ^ α := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right hsemZ (by positivity)).trans_eq (by ring)

private lemma continuous_sum_abs_ofLp (d : ℕ) :
    Continuous fun h : VecSpace d ↦ ∑ j : Fin d, |h.ofLp j| := by
  suffices h : ∀ s : Finset (Fin d), Continuous fun h : VecSpace d ↦ ∑ j ∈ s, |h.ofLp j| from
    h Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    rw [show (fun h : VecSpace d ↦ ∑ j ∈ insert a s, |h.ofLp j|) =
      (fun h ↦ |h.ofLp a|) + (fun h ↦ ∑ j ∈ s, |h.ofLp j|) from
        funext fun h ↦ Finset.sum_insert ha]
    exact (Continuous.abs ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _))).add ih

/-- Velocity-slice continuity ($0 < \alpha$) and Fréchet differentiability ($1 < \alpha$)
for $u \in C^\alpha$. -/
theorem vel_continuity_and_fderiv {θ : ℝ} (hθ : 0 < θ) :
    ∀ (k : ℕ) (α : ℝ) (u : PhaseSpace d → ℝ),
      0 < α → Nat.ceil α ≤ k → InIntrinsicHolder θ α u →
      (∀ t₀ x₀, Continuous fun v : VecSpace d ↦ u ⟨t₀, x₀, v⟩) ∧
      (1 < α → ∀ t₀ x₀ (v : VecSpace d),
        HasFDerivAt (fun w : VecSpace d ↦ u ⟨t₀, x₀, w⟩)
          (∑ i : Fin d,
            (ZiDeriv i u ⟨t₀, x₀, v⟩) • (EuclideanSpace.proj i : VecSpace d →L[ℝ] ℝ)) v) := by
  intro k; induction k with
  | zero => intro α u hα0 hk _; exact False.elim (Nat.not_lt_zero _
      (lt_of_lt_of_le (Nat.ceil_pos.mpr hα0) hk))
  | succ k ih =>
    intro α u hα0 hk hu
    by_cases hα1 : α ≤ 1
    · refine ⟨fun t₀ x₀ ↦ Metric.continuous_iff.mpr fun v ε hε ↦ ?_,
        fun hgt ↦ absurd hgt (not_lt.mpr hα1)⟩
      let M := intrinsicHolderSeminorm θ α u
      have hM : 0 ≤ M := intrinsicHolderSeminorm_nonneg θ α u
      let B : ℝ := (d : ℝ) + 1
      have hB : 0 < B := by positivity
      refine ⟨(ε / (B ^ α * (M + 1))) ^ (1 / α), by positivity, fun v' hv' ↦ ?_⟩
      rw [dist_eq_norm] at hv'
      have hexp : (⟨t₀, x₀, v'⟩ : PhaseSpace d) = expZ (v' - v) 1 ⟨t₀, x₀, v⟩ := by ext <;> simp
      rw [Real.dist_eq, hexp]
      have hbd := abs_sub_expZ_le_of_le_one hθ hα0 hα1 hu ⟨t₀, x₀, v⟩ (v' - v) 1
      simp only [abs_one, Real.one_rpow, mul_one] at hbd
      have hS_le : ∑ i : Fin d, |(v' - v).ofLp i| ≤ B * ‖v' - v‖ :=
        (Finset.sum_le_sum fun i _ ↦ PiLp.norm_apply_le (v' - v) i).trans
          (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg _))
      have hS_rpow : (∑ i : Fin d, |(v' - v).ofLp i|) ^ α ≤ B ^ α * ‖v' - v‖ ^ α :=
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hS_le hα0.le).trans_eq
          (Real.mul_rpow hB.le (norm_nonneg _))
      have hv_rpow : ‖v' - v‖ ^ α < ε / (B ^ α * (M + 1)) :=
        (Real.rpow_lt_rpow (norm_nonneg _) hv' hα0).trans_eq
          (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one])
      calc |u (expZ (v' - v) 1 ⟨t₀, x₀, v⟩) - u ⟨t₀, x₀, v⟩|
        _ ≤ (∑ i : Fin d, |(v' - v).ofLp i|) ^ α * M := hbd
        _ ≤ (B ^ α * ‖v' - v‖ ^ α) * (M + 1) := mul_le_mul hS_rpow (by linarith) hM (by positivity)
        _ < (B ^ α * (ε / (B ^ α * (M + 1)))) * (M + 1) := by gcongr
        _ = ε := by field_simp [(Real.rpow_pos_of_pos hB α).ne', (by linarith : M + 1 ≠ 0)]
    · have hgt : 1 < α := lt_of_not_ge hα1
      obtain ⟨hdiffZ, hZ_ih, _⟩ := step_Zi_of_one_lt hθ hgt hu
      have hk_sub : Nat.ceil (α - 1) ≤ k := by
        have hlt : Nat.ceil (α - 1) < Nat.ceil α := by
          by_contra hle; push Not at hle
          have := Nat.ceil_lt_add_one (sub_pos.mpr hgt).le; have := Nat.le_ceil α
          have : (Nat.ceil α : ℝ) ≤ (Nat.ceil (α - 1) : ℝ) := Nat.cast_le.mpr hle; linarith
        exact Nat.le_of_lt_succ (lt_of_lt_of_le hlt hk)
      have hZi_cont : ∀ i t₀ x₀, Continuous fun v : VecSpace d ↦ ZiDeriv i u ⟨t₀, x₀, v⟩ :=
        fun i t₀ x₀ ↦ (ih (α - 1) (ZiDeriv i u) (sub_pos.mpr hgt) hk_sub (hZ_ih i)).1 t₀ x₀
      have hfderiv : ∀ t₀ x₀ (v : VecSpace d),
          HasFDerivAt (fun w : VecSpace d ↦ u ⟨t₀, x₀, w⟩)
            (∑ i : Fin d,
              (ZiDeriv i u ⟨t₀, x₀, v⟩) • (EuclideanSpace.proj i : VecSpace d →L[ℝ] ℝ)) v := by
        intro t₀ x₀ v
        let g : VecSpace d → ℝ := fun w ↦ u ⟨t₀, x₀, w⟩
        have hg_dir : ∀ (i : Fin d) (w : VecSpace d) (r : ℝ),
            HasDerivAt (fun s : ℝ ↦ g (w + s • coordBasis i))
              (ZiDeriv i u ⟨t₀, x₀, w + r • coordBasis i⟩) r := by
          intro i w r
          have hd : HasDerivAt (fun s : ℝ ↦ s + (-r)) 1 r := by
            simpa using (hasDerivAt_id r).add_const (-r)
          have h0 : HasDerivAt (fun s ↦ u (expZ (coordBasis i) s ⟨t₀, x₀, w + r • coordBasis i⟩))
              (ZiDeriv i u ⟨t₀, x₀, w + r • coordBasis i⟩) ((fun s : ℝ ↦ s + (-r)) r) := by
            dsimp only; rw [add_neg_cancel]; exact hdiffZ i ⟨t₀, x₀, w + r • coordBasis i⟩
          simpa [Function.comp_def, g, expZ_def, add_assoc, ← add_smul, neg_add_cancel] using
            h0.comp r hd
        have hmvt : ∀ (s : Finset (Fin d)) (v₀ h : VecSpace d),
            ∃ pt : Fin d → VecSpace d,
              (∀ i ∈ s, ‖pt i - v₀‖ ≤ ∑ j ∈ s, |h.ofLp j|) ∧
              g (v₀ + ∑ i ∈ s, h.ofLp i • coordBasis i) - g v₀ =
                ∑ i ∈ s, h.ofLp i * ZiDeriv i u ⟨t₀, x₀, pt i⟩ := by
          intro s; induction s using Finset.induction_on with
          | empty => intro v₀ h; exact ⟨fun _ ↦ v₀, by simp, by simp⟩
          | insert a s ha ihs =>
            intro v₀ h; obtain ⟨pt', hpt', hsum'⟩ := ihs (v₀ + h.ofLp a • coordBasis a) h
            by_cases hha : h.ofLp a = 0
            · refine ⟨fun i ↦ if i = a then v₀ else pt' i, fun i hi ↦ ?_, ?_⟩
              · rcases Finset.mem_insert.mp hi with rfl | his
                · simp only [↓reduceIte, sub_self, norm_zero]
                  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
                · have hne : i ≠ a := fun hia ↦ ha (hia ▸ his)
                  simp only [hne, ↓reduceIte, hha, zero_smul, add_zero] at hpt' ⊢
                  rw [Finset.sum_insert ha]
                  exact (hpt' i his).trans (le_add_of_nonneg_left (abs_nonneg _))
              · simp only [hha, zero_smul, add_zero] at hsum'
                rw [Finset.sum_insert ha, Finset.sum_insert ha, hha, zero_smul, zero_add,
                  zero_mul, zero_add, hsum']
                refine Finset.sum_congr rfl fun i his ↦ ?_
                have hne : i ≠ a := fun hia ↦ ha (hia ▸ his); simp [hne]
            · have hslope : ∃ ra, |ra| ≤ |h.ofLp a| ∧ g (v₀ + h.ofLp a • coordBasis a) - g v₀ =
                  h.ofLp a * ZiDeriv a u ⟨t₀, x₀, v₀ + ra • coordBasis a⟩ := by
                rcases lt_or_gt_of_ne hha with hneg | hpos
                · obtain ⟨ra, hmem, heq⟩ := exists_hasDerivAt_eq_slope
                    (fun r ↦ g (v₀ + r • coordBasis a))
                    (fun r ↦ ZiDeriv a u ⟨t₀, x₀, v₀ + r • coordBasis a⟩) hneg
                    (fun r _ ↦ (hg_dir a v₀ r).continuousAt.continuousWithinAt)
                    (fun r _ ↦ hg_dir a v₀ r)
                  simp only [zero_smul, add_zero, zero_sub] at heq
                  exact ⟨ra, by rw [abs_of_neg hmem.2, abs_of_neg hneg]; linarith [hmem.1],
                    by have := (div_eq_iff (neg_ne_zero.mpr hha)).mp heq.symm; linarith⟩
                · obtain ⟨ra, hmem, heq⟩ := exists_hasDerivAt_eq_slope
                    (fun r ↦ g (v₀ + r • coordBasis a))
                    (fun r ↦ ZiDeriv a u ⟨t₀, x₀, v₀ + r • coordBasis a⟩) hpos
                    (fun r _ ↦ (hg_dir a v₀ r).continuousAt.continuousWithinAt)
                    (fun r _ ↦ hg_dir a v₀ r)
                  simp only [zero_smul, add_zero, sub_zero] at heq
                  exact ⟨ra, by rw [abs_of_pos hmem.1, abs_of_pos hpos]; exact hmem.2.le,
                    ((div_eq_iff hha).mp heq.symm).trans (mul_comm _ _)⟩
              obtain ⟨ra, hra_abs, ha_slope⟩ := hslope
              let pt : Fin d → VecSpace d :=
                fun i ↦ if i = a then v₀ + ra • coordBasis a else pt' i
              refine ⟨pt, fun i hi ↦ ?_, ?_⟩
              · rcases Finset.mem_insert.mp hi with rfl | his
                · simp only [pt, ↓reduceIte, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                    norm_coordBasis, mul_one]
                  rw [Finset.sum_insert ha]
                  exact hra_abs.trans
                    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
                · have hne : i ≠ a := fun hia ↦ ha (hia ▸ his)
                  simp only [pt, hne, ↓reduceIte]
                  rw [Finset.sum_insert ha]
                  calc ‖pt' i - v₀‖
                    _ = ‖(pt' i - (v₀ + h.ofLp a • coordBasis a)) + h.ofLp a • coordBasis a‖ := by
                      congr 1; abel
                    _ ≤ ‖pt' i - (v₀ + h.ofLp a • coordBasis a)‖ + ‖h.ofLp a • coordBasis a‖ :=
                      norm_add_le _ _
                    _ ≤ (∑ j ∈ s, |h.ofLp j|) + |h.ofLp a| := by
                      rw [norm_smul, Real.norm_eq_abs, norm_coordBasis, mul_one]
                      exact add_le_add (hpt' i his) le_rfl
                    _ = |h.ofLp a| + ∑ j ∈ s, |h.ofLp j| := add_comm _ _
              · rw [Finset.sum_insert ha, Finset.sum_insert ha, ← add_assoc]
                have hsplit :
                    g (v₀ + h.ofLp a • coordBasis a + ∑ i ∈ s, h.ofLp i • coordBasis i) - g v₀ =
                    (g (v₀ + h.ofLp a • coordBasis a + ∑ i ∈ s, h.ofLp i • coordBasis i) -
                      g (v₀ + h.ofLp a • coordBasis a)) +
                    (g (v₀ + h.ofLp a • coordBasis a) - g v₀) := by ring
                rw [hsplit, hsum', ha_slope, add_comm]; simp only [pt, ↓reduceIte]; congr 1
                refine Finset.sum_congr rfl fun i his ↦ ?_
                have hne : i ≠ a := fun hia ↦ ha (hia ▸ his); simp [hne]
        rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
        intro c hc
        have hcont_i : ∀ i : Fin d,
            ∀ᶠ h : VecSpace d in 𝓝 0,
              ∀ w : VecSpace d, ‖w - v‖ ≤ 2 * ∑ j : Fin d, |h.ofLp j| →
                |ZiDeriv i u ⟨t₀, x₀, w⟩ - ZiDeriv i u ⟨t₀, x₀, v⟩| ≤ c / ((d : ℝ) + 1) := by
          intro i
          obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp
            ((hZi_cont i t₀ x₀).continuousAt (x := v)) (c / ((d : ℝ) + 1)) (by positivity)
          have hsum_tend : Tendsto (fun h : VecSpace d ↦ 2 * ∑ j : Fin d, |h.ofLp j|)
              (𝓝 0) (𝓝 0) := by
            have h0 : (2 : ℝ) * ∑ j : Fin d, |(0 : VecSpace d).ofLp j| = 0 := by simp
            rw [← h0]
            exact (continuous_const.mul (continuous_sum_abs_ofLp d)).tendsto 0
          filter_upwards [hsum_tend (Metric.ball_mem_nhds 0 hδ)] with h hh w hw
          rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
            abs_of_nonneg (mul_nonneg zero_le_two
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))] at hh
          exact (hδ_ball (lt_of_le_of_lt hw hh)).le
        filter_upwards [eventually_all.mpr hcont_i] with h hh
        obtain ⟨pt, hpt_bd, hpt_eq⟩ := hmvt Finset.univ v h
        rw [sum_coordBasis_repr] at hpt_eq
        rw [Real.norm_eq_abs, hpt_eq]
        simp only [sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul,
          mul_comm (ZiDeriv _ u _), ← Finset.sum_sub_distrib]
        calc |∑ i : Fin d, (h.ofLp i * ZiDeriv i u ⟨t₀, x₀, pt i⟩ -
              h.ofLp i * ZiDeriv i u ⟨t₀, x₀, v⟩)|
          _ ≤ ∑ i : Fin d, ‖h‖ * (c / ((d : ℝ) + 1)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [← mul_sub, abs_mul]
            have hbd_i : ‖pt i - v‖ ≤ 2 * ∑ j : Fin d, |h.ofLp j| := by
              have hsum0 : 0 ≤ ∑ j : Fin d, |h.ofLp j| :=
                Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
              linarith [hpt_bd i (Finset.mem_univ i)]
            exact mul_le_mul (PiLp.norm_apply_le h i) (hh i (pt i) hbd_i)
              (abs_nonneg _) (norm_nonneg h)
          _ ≤ c * ‖h‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hd_le : (d : ℝ) / ((d : ℝ) + 1) ≤ 1 :=
              (div_le_one (by positivity)).mpr (by linarith)
            exact ((mul_le_mul_of_nonneg_right hd_le (by positivity)).trans_eq
              (one_mul (c * ‖h‖))).trans_eq' (by ring)
      exact ⟨fun t₀ x₀ ↦ continuous_iff_continuousAt.mpr fun v ↦
        (hfderiv t₀ x₀ v).differentiableAt.continuousAt, fun _ ↦ hfderiv⟩

private lemma hasDerivAt_ZDeriv_zero {θ α : ℝ} (hθ : 0 < θ) (hα : 1 < α)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u)
    (w : VecSpace d) (z : PhaseSpace d) :
    HasDerivAt (fun r ↦ u (expZ w r z)) (∑ i : Fin d, w.ofLp i * ZiDeriv i u z) 0 := by
  have hfd : HasFDerivAt (fun w' : VecSpace d ↦ u ⟨z.t, z.x, w'⟩)
      (∑ i : Fin d, (ZiDeriv i u z) • (EuclideanSpace.proj i : VecSpace d →L[ℝ] ℝ))
      (z.v + (0 : ℝ) • w) := by
    simpa using (vel_continuity_and_fderiv hθ (Nat.ceil α) α u
      (lt_trans zero_lt_one hα) le_rfl hu).2 hα z.t z.x z.v
  have hline : HasDerivAt (fun r : ℝ ↦ z.v + r • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z.v
  simpa [Function.comp_def, expZ_def, sum_apply, smul_apply, PiLp.proj_apply, mul_comm] using
    hfd.comp_hasDerivAt (0 : ℝ) hline

/-- Linearity of $Z_w u$ in $w \in \mathbb{R}^d$ whenever $u \in C^\alpha$ with $\alpha > 1$. -/
theorem ZDeriv_eq_sum_ZiDeriv {θ α : ℝ} (hθ : 0 < θ) (hα : 1 < α)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u)
    (w : VecSpace d) (z : PhaseSpace d) :
    ZDeriv w u z = ∑ i : Fin d, w.ofLp i * ZiDeriv i u z :=
  (hasDerivAt_ZDeriv_zero hθ hα hu w z).deriv

private lemma iterZiDeriv_reg_and_seminorm {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ ((n : ℝ) + γ) u)
    (i : Fin d) {j : ℕ} (hj : j ≤ n) :
    InIntrinsicHolder θ (((n - j : ℕ) : ℝ) + γ) ((ZiDeriv i)^[j] u) ∧
      intrinsicHolderSeminorm θ (((n - j : ℕ) : ℝ) + γ) ((ZiDeriv i)^[j] u) ≤
        intrinsicHolderSeminorm θ ((n : ℝ) + γ) u := by
  induction j with
  | zero => simpa using hu
  | succ j ih =>
    have hj_lt : j < n := Nat.lt_of_succ_le hj
    obtain ⟨ih_reg, ih_sem⟩ := ih hj_lt.le
    have hα : 1 < ((n - j : ℕ) : ℝ) + γ := by
      have hge : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj_lt
      linarith
    obtain ⟨_, hZ_reg, hZ_sum⟩ := step_Zi_of_one_lt hθ hα ih_reg
    have hstep :
        intrinsicHolderSeminorm θ (((n - j : ℕ) : ℝ) + γ - 1) (ZiDeriv i ((ZiDeriv i)^[j] u)) ≤
          intrinsicHolderSeminorm θ (((n - j : ℕ) : ℝ) + γ) ((ZiDeriv i)^[j] u) :=
      (Finset.single_le_sum
        (fun m _ ↦ intrinsicHolderSeminorm_nonneg θ (((n - j : ℕ) : ℝ) + γ - 1)
          (ZiDeriv m ((ZiDeriv i)^[j] u))) (Finset.mem_univ i)).trans hZ_sum
    have heq : ((n - j : ℕ) : ℝ) + γ - 1 = ((n - (j + 1) : ℕ) : ℝ) + γ := by
      have hsub : ((n - (j + 1) : ℕ) : ℝ) = ((n - j : ℕ) : ℝ) - 1 := by
        rw [← Nat.sub_sub, Nat.cast_sub (Nat.sub_pos_of_lt hj_lt), Nat.cast_one]
      rw [hsub]; ring
    rw [Function.iterate_succ_apply', ← heq]; exact ⟨hZ_reg i, hstep.trans ih_sem⟩

/-- Coordinate iterated velocity regularity $(Z_i)^j u \in C^{n - j + \gamma}$ for $j \le n$. -/
theorem iterZiDeriv_inIntrinsicHolder {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ ((n : ℝ) + γ) u)
    (i : Fin d) {j : ℕ} (hj : j ≤ n) :
    InIntrinsicHolder θ (((n - j : ℕ) : ℝ) + γ) ((ZiDeriv i)^[j] u) :=
  (iterZiDeriv_reg_and_seminorm hθ hγ hu i hj).1

/-- Coordinate iterated velocity seminorm bound
$\|(Z_i)^j u\|_{C^{n - j + \gamma}} \le \|u\|_{C^{n + \gamma}}$ for $j \le n$. -/
theorem iterZiDeriv_seminorm_le {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ ((n : ℝ) + γ) u)
    (i : Fin d) {j : ℕ} (hj : j ≤ n) :
    intrinsicHolderSeminorm θ (((n - j : ℕ) : ℝ) + γ) ((ZiDeriv i)^[j] u) ≤
      intrinsicHolderSeminorm θ ((n : ℝ) + γ) u :=
  (iterZiDeriv_reg_and_seminorm hθ hγ hu i hj).2

private lemma iterZDeriv_reg_and_seminorm {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ ((n : ℝ) + γ) u)
    (w : VecSpace d) {j : ℕ} (hj : j ≤ n) :
    InIntrinsicHolder θ (((n - j : ℕ) : ℝ) + γ) (iterZDeriv w j u) ∧
      intrinsicHolderSeminorm θ (((n - j : ℕ) : ℝ) + γ) (iterZDeriv w j u) ≤
        (∑ i : Fin d, |w.ofLp i|) ^ j * intrinsicHolderSeminorm θ ((n : ℝ) + γ) u := by
  induction j with
  | zero => rw [iterZDeriv_zero]; simpa using hu
  | succ j ih =>
    have hj_lt : j < n := Nat.lt_of_succ_le hj
    obtain ⟨hcur, ih_sem⟩ := ih hj_lt.le
    have hge : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj_lt
    have hα : 1 < ((n - j : ℕ) : ℝ) + γ := by linarith
    obtain ⟨_, hZ, hZsum⟩ := step_Zi_of_one_lt hθ hα hcur
    have hfun : ZDeriv w (iterZDeriv w j u) =
        ∑ i : Fin d, w.ofLp i • ZiDeriv i (iterZDeriv w j u) :=
      funext fun z ↦ by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact ZDeriv_eq_sum_ZiDeriv hθ hα hcur w z
    have hsum_le : ∀ s : Finset (Fin d),
        InIntrinsicHolder θ (((n - j : ℕ) : ℝ) + γ - 1)
          (∑ i ∈ s, w.ofLp i • ZiDeriv i (iterZDeriv w j u)) ∧
        intrinsicHolderSeminorm θ (((n - j : ℕ) : ℝ) + γ - 1)
          (∑ i ∈ s, w.ofLp i • ZiDeriv i (iterZDeriv w j u)) ≤
        (∑ i ∈ s, |w.ofLp i|) *
          intrinsicHolderSeminorm θ (((n - j : ℕ) : ℝ) + γ) (iterZDeriv w j u) := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty, zero_mul]
        have h0_ih := inIntrinsicHolder_zero (d := d) hθ
          (by linarith : 0 < ((n - j : ℕ) : ℝ) + γ - 1)
        refine ⟨h0_ih, ?_⟩
        rw [show (0 : PhaseSpace d → ℝ) = (0 : ℝ) • (0 : PhaseSpace d → ℝ) by simp,
          intrinsicHolderSeminorm_smul 0 h0_ih, abs_zero, zero_mul]
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mul]
        have ha_reg := inIntrinsicHolder_smul (w.ofLp a) (hZ a)
        refine ⟨inIntrinsicHolder_add ha_reg ihs.1, ?_⟩
        have h1 := intrinsicHolderSeminorm_add_le ha_reg ihs.1
        rw [intrinsicHolderSeminorm_smul (w.ofLp a) (hZ a)] at h1
        have h2 := (Finset.single_le_sum
          (fun m _ ↦ intrinsicHolderSeminorm_nonneg θ (((n - j : ℕ) : ℝ) + γ - 1)
            (ZiDeriv m (iterZDeriv w j u))) (Finset.mem_univ a)).trans hZsum
        nlinarith [abs_nonneg (w.ofLp a)]
    have heq : ((n - j : ℕ) : ℝ) + γ - 1 = ((n - (j + 1) : ℕ) : ℝ) + γ := by
      have hsub : ((n - (j + 1) : ℕ) : ℝ) = ((n - j : ℕ) : ℝ) - 1 := by
        rw [← Nat.sub_sub, Nat.cast_sub (Nat.sub_pos_of_lt hj_lt), Nat.cast_one]
      rw [hsub]; ring
    rw [iterZDeriv_succ, hfun, ← heq]
    refine ⟨(hsum_le Finset.univ).1, ?_⟩
    rw [pow_succ']
    exact ((hsum_le Finset.univ).2.trans
      (mul_le_mul_of_nonneg_left ih_sem (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))).trans_eq
      (by ring)

/-- Directional iterated velocity regularity $Z_w^j u \in C^{n - j + \gamma}$ for $j \le n$. -/
theorem iterZDeriv_inIntrinsicHolder {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ ((n : ℝ) + γ) u)
    (w : VecSpace d) {j : ℕ} (hj : j ≤ n) :
    InIntrinsicHolder θ (((n - j : ℕ) : ℝ) + γ) (iterZDeriv w j u) :=
  (iterZDeriv_reg_and_seminorm hθ hγ hu w hj).1

/-- Directional iterated velocity seminorm bound
$\|Z_w^j u\|_{C^{n - j + \gamma}} \le (\sum_i |w_i|)^j \|u\|_{C^{n + \gamma}}$ for $j \le n$. -/
theorem iterZDeriv_seminorm_le {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ ((n : ℝ) + γ) u)
    (w : VecSpace d) {j : ℕ} (hj : j ≤ n) :
    intrinsicHolderSeminorm θ (((n - j : ℕ) : ℝ) + γ) (iterZDeriv w j u) ≤
      (∑ i : Fin d, |w.ofLp i|) ^ j * intrinsicHolderSeminorm θ ((n : ℝ) + γ) u :=
  (iterZDeriv_reg_and_seminorm hθ hγ hu w hj).2

private lemma hasDerivAt_iterZDeriv_zero {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ ((n : ℝ) + γ) u)
    (w : VecSpace d) (j : ℕ) (hj : j < n) (z : PhaseSpace d) :
    HasDerivAt (fun r ↦ iterZDeriv w j u (expZ w r z)) (iterZDeriv w (j + 1) u z) 0 := by
  have hα : 1 < ((n - j : ℕ) : ℝ) + γ := by
    have hge : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
    linarith
  have hd := hasDerivAt_ZDeriv_zero hθ hα (iterZDeriv_inIntrinsicHolder hθ hγ hu w hj.le) w z
  rw [← ZDeriv_eq_sum_ZiDeriv hθ hα (iterZDeriv_inIntrinsicHolder hθ hγ hu w hj.le) w z,
    ← iterZDeriv_succ] at hd; exact hd

/-- Remark 3.2 (1D directional Taylor bound along $Z_w$): for $\gamma \in (0, 1]$ and
$u \in C^{n + \gamma}$,
$\left|u(e^{\tau Z_w}(z)) - \sum_{k=0}^n \frac{\tau^k}{k!} Z_w^k u(z)\right| \le
\frac{(\sum_i |w_i|)^{n+\gamma}}{n!} \|u\|_{C^{n+\gamma}} |\tau|^{n+\gamma}$. -/
theorem abs_sub_taylorZDir_le {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (n : ℕ) {u : PhaseSpace d → ℝ}
    (hu : InIntrinsicHolder θ ((n : ℝ) + γ) u)
    (z : PhaseSpace d) (w : VecSpace d) (τ : ℝ) :
    |u (expZ w τ z) -
        ∑ k ∈ Finset.range (n + 1), (τ ^ k / (k.factorial : ℝ)) * iterZDeriv w k u z| ≤
      ((∑ i : Fin d, |w.ofLp i|) ^ ((n : ℝ) + γ) / (n.factorial : ℝ)) *
        intrinsicHolderSeminorm θ ((n : ℝ) + γ) u * |τ| ^ ((n : ℝ) + γ) := by
  let S : ℝ := ∑ i : Fin d, |w.ofLp i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hng : 0 < (n : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hu0 : InIntrinsicHolder θ γ u := by simpa using hu
    simp only [Nat.cast_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul, iterZDeriv_zero]
    exact abs_sub_expZ_le_of_le_one hθ hγ hγ1 hu0 z w τ
  · have hz_n : InIntrinsicHolder θ γ (iterZDeriv w n u) := by
      simpa using iterZDeriv_inIntrinsicHolder hθ hγ hu w le_rfl
    have hsem_n : intrinsicHolderSeminorm θ γ (iterZDeriv w n u) ≤
        S ^ n * intrinsicHolderSeminorm θ ((n : ℝ) + γ) u := by
      simpa [S] using iterZDeriv_seminorm_le hθ hγ hu w le_rfl
    obtain ⟨δ, hδ, hrem⟩ :=
      flow_lagrange_remainder (seq := fun k ↦ iterZDeriv w k u) (expZ_zero w) (expZ_add w) hn
        (hasDerivAt_iterZDeriv_zero hθ hγ hu w) z τ
    rw [iterZDeriv_zero] at hrem
    rw [hrem, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have hdiff : |iterZDeriv w n u (expZ w (δ * τ) z) - iterZDeriv w n u z| ≤
        S ^ ((n : ℝ) + γ) * intrinsicHolderSeminorm θ ((n : ℝ) + γ) u * |τ| ^ γ := by
      have h1 := abs_sub_expZ_le_of_le_one hθ hγ hγ1 hz_n z w (δ * τ)
      have h2 : |δ * τ| ^ γ ≤ |τ| ^ γ := by
        rw [abs_mul, abs_of_pos hδ.1]
        exact Real.rpow_le_rpow (mul_nonneg hδ.1.le (abs_nonneg τ))
          (mul_le_of_le_one_left (abs_nonneg τ) hδ.2.le) hγ.le
      by_cases hS0 : S = 0
      · have hS_rpow : S ^ ((n : ℝ) + γ) = 0 := by rw [hS0, Real.zero_rpow hng.ne']
        have : S ^ γ = 0 := by rw [hS0, Real.zero_rpow hγ.ne']
        rw [hS_rpow, zero_mul, zero_mul]; simpa [S, this] using h1
      · have hS_pos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
        calc |iterZDeriv w n u (expZ w (δ * τ) z) - iterZDeriv w n u z|
          _ ≤ S ^ γ * intrinsicHolderSeminorm θ γ (iterZDeriv w n u) * |δ * τ| ^ γ := h1
          _ ≤ S ^ γ * (S ^ n * intrinsicHolderSeminorm θ ((n : ℝ) + γ) u) * |τ| ^ γ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsem_n (Real.rpow_nonneg hS γ)) h2
              (Real.rpow_nonneg (abs_nonneg _) _)
              (mul_nonneg (Real.rpow_nonneg hS γ)
                (mul_nonneg (pow_nonneg hS n) (intrinsicHolderSeminorm_nonneg _ _ _)))
          _ = S ^ ((n : ℝ) + γ) * intrinsicHolderSeminorm θ ((n : ℝ) + γ) u * |τ| ^ γ := by
            rw [Real.rpow_add hS_pos, Real.rpow_natCast]; ring
    by_cases hτ : τ = 0
    · subst hτ; simp [Nat.pos_iff_ne_zero.mp hn, Real.zero_rpow hng.ne']
    · have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      calc (|τ| ^ n / (n.factorial : ℝ)) *
            |iterZDeriv w n u (expZ w (δ * τ) z) - iterZDeriv w n u z|
        _ ≤ (|τ| ^ n / (n.factorial : ℝ)) *
              (S ^ ((n : ℝ) + γ) * intrinsicHolderSeminorm θ ((n : ℝ) + γ) u * |τ| ^ γ) :=
          mul_le_mul_of_nonneg_left hdiff (div_nonneg (pow_nonneg (abs_nonneg τ) n) hfac_pos.le)
        _ = (S ^ ((n : ℝ) + γ) / (n.factorial : ℝ)) *
              intrinsicHolderSeminorm θ ((n : ℝ) + γ) u * |τ| ^ ((n : ℝ) + γ) := by
          rw [Real.rpow_add (abs_pos.mpr hτ), Real.rpow_natCast]; ring

/-- Mixed coordinate velocity derivatives commute for $u \in C^\alpha$ with $\alpha > 2$. -/
theorem ZiDeriv_comm {θ α : ℝ} (hθ : 0 < θ) (hα : 2 < α)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u)
    (i j : Fin d) (z : PhaseSpace d) :
    ZiDeriv i (ZiDeriv j u) z = ZiDeriv j (ZiDeriv i u) z := by
  have h1 : 1 < α := by linarith
  obtain ⟨_, hZ_ih, _⟩ := step_Zi_of_one_lt hθ h1 hu
  have h1' : 1 < α - 1 := by linarith
  have h2' : 0 < α - 2 := by linarith
  let U : VecSpace d → ℝ := fun v ↦ u ⟨z.t, z.x, v⟩
  have hU_fd : ∀ v, HasFDerivAt U
      (∑ m : Fin d, (ZiDeriv m u ⟨z.t, z.x, v⟩) • (EuclideanSpace.proj m : VecSpace d →L[ℝ] ℝ)) v :=
    (vel_continuity_and_fderiv hθ (Nat.ceil α) α u (by linarith) le_rfl hu).2 h1 z.t z.x
  have hZi_fd : ∀ (m : Fin d) (v : VecSpace d),
      HasFDerivAt (fun w : VecSpace d ↦ ZiDeriv m u ⟨z.t, z.x, w⟩)
        (∑ l : Fin d, (ZiDeriv l (ZiDeriv m u) ⟨z.t, z.x, v⟩) •
          (EuclideanSpace.proj l : VecSpace d →L[ℝ] ℝ)) v :=
    fun m ↦ (vel_continuity_and_fderiv hθ (Nat.ceil (α - 1)) (α - 1) (ZiDeriv m u)
      (by linarith) le_rfl (hZ_ih m)).2 h1' z.t z.x
  have hZi_cont : ∀ (l m : Fin d),
      Continuous fun v : VecSpace d ↦ ZiDeriv l (ZiDeriv m u) ⟨z.t, z.x, v⟩ := fun l m ↦ by
    have hreg_lm := (step_Zi_of_one_lt hθ h1' (hZ_ih m)).2.1 l
    rw [show α - 1 - 1 = α - 2 by ring] at hreg_lm
    exact (vel_continuity_and_fderiv hθ (Nat.ceil (α - 2)) (α - 2)
      (ZiDeriv l (ZiDeriv m u)) h2' le_rfl hreg_lm).1 z.t z.x
  have hZi_c1 : ∀ m : Fin d, ContDiff ℝ 1 (fun v : VecSpace d ↦ ZiDeriv m u ⟨z.t, z.x, v⟩) := by
    intro m; rw [contDiff_one_iff_fderiv]
    refine ⟨fun v ↦ (hZi_fd m v).differentiableAt, ?_⟩
    rw [show fderiv ℝ (fun v : VecSpace d ↦ ZiDeriv m u ⟨z.t, z.x, v⟩) = fun v ↦
        ∑ l : Fin d, (ZiDeriv l (ZiDeriv m u) ⟨z.t, z.x, v⟩) •
          (EuclideanSpace.proj l : VecSpace d →L[ℝ] ℝ) from funext fun v ↦ (hZi_fd m v).fderiv]
    suffices hl : ∀ t : Finset (Fin d), Continuous fun v ↦
        ∑ l ∈ t, (ZiDeriv l (ZiDeriv m u) ⟨z.t, z.x, v⟩) •
          (EuclideanSpace.proj l : VecSpace d →L[ℝ] ℝ) from hl Finset.univ
    intro t; induction t using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert b t hb iht =>
      have hfn : (fun v : VecSpace d ↦ ∑ l ∈ insert b t,
          (ZiDeriv l (ZiDeriv m u) ⟨z.t, z.x, v⟩) •
            (EuclideanSpace.proj l : VecSpace d →L[ℝ] ℝ)) =
        (fun v ↦ (ZiDeriv b (ZiDeriv m u) ⟨z.t, z.x, v⟩) •
          (EuclideanSpace.proj b : VecSpace d →L[ℝ] ℝ)) +
        (fun v ↦ ∑ l ∈ t, (ZiDeriv l (ZiDeriv m u) ⟨z.t, z.x, v⟩) •
          (EuclideanSpace.proj l : VecSpace d →L[ℝ] ℝ)) :=
        funext fun v ↦ Finset.sum_insert hb
      rw [hfn]; exact ((hZi_cont b m).smul continuous_const).add iht
  have hU_c2 : ContDiff ℝ 2 U := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun v ↦ (hU_fd v).differentiableAt, ?_⟩
    rw [show fderiv ℝ U = fun v ↦ ∑ m : Fin d,
        (ZiDeriv m u ⟨z.t, z.x, v⟩) • (EuclideanSpace.proj m : VecSpace d →L[ℝ] ℝ) from
      funext fun v ↦ (hU_fd v).fderiv]
    exact ⟨by simp, ContDiff.sum fun m _ ↦ (hZi_c1 m).smul contDiff_const⟩
  have hsymm := ((hU_c2.contDiffAt (x := z.v)).isSymmSndFDerivAt (by simp)).eq
    (coordBasis i) (coordBasis j)
  have heval : ∀ a b : Fin d,
      fderiv ℝ (fderiv ℝ U) z.v (coordBasis a) (coordBasis b) = ZiDeriv a (ZiDeriv b u) z := by
    intro a b
    have hfU : fderiv ℝ U = ∑ m : Fin d, fun v ↦
        (ZiDeriv m u ⟨z.t, z.x, v⟩) • (EuclideanSpace.proj m : VecSpace d →L[ℝ] ℝ) := by
      ext v; simp [(hU_fd v).fderiv]
    rw [hfU, (HasFDerivAt.sum fun m _ ↦
      (hZi_fd m z.v).smul_const (EuclideanSpace.proj m : VecSpace d →L[ℝ] ℝ)).fderiv]
    simp [sum_apply, PiLp.proj_apply, coordBasis_apply, mul_comm]
  rw [← heval i j, ← heval j i, hsymm]

/-- Coordinate iterated velocity derivative commutes with another coordinate velocity
derivative for $u \in C^\delta$ with $r + 1 < \delta$. -/
theorem ZiDeriv_iter_comm {θ δ : ℝ} (hθ : 0 < θ) {r : ℕ} (hr : (r : ℝ) + 1 < δ)
    {φ : PhaseSpace d → ℝ} (hφ : InIntrinsicHolder θ δ φ) (b a : Fin d) (p : PhaseSpace d) :
    (ZiDeriv b)^[r] (ZiDeriv a φ) p = ZiDeriv a ((ZiDeriv b)^[r] φ) p := by
  induction r generalizing φ δ p with
  | zero => simp
  | succ r ihr =>
    push_cast at hr; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hcomm1 := ZiDeriv_comm hθ (by linarith [Nat.cast_nonneg (α := ℝ) r]) hφ b a p
    rw [funext (ihr (by linarith) hφ)]
    have hreg_r : InIntrinsicHolder θ (δ - (r : ℝ)) ((ZiDeriv b)^[r] φ) := by
      have hφ' : InIntrinsicHolder θ ((r : ℝ) + (δ - (r : ℝ))) φ := by convert hφ using 2; ring
      simpa using iterZiDeriv_inIntrinsicHolder hθ (by linarith) hφ' b le_rfl
    exact ZiDeriv_comm hθ (by linarith) hreg_r b a p

/-- Commutativity / index-update rule $\partial_v^\beta (Z_i u) = \partial_v^{\beta + e_i} u$. -/
theorem partialV_ZiDeriv_eq_update {θ α : ℝ} (hθ : 0 < θ)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u)
    (β : Fin d → ℕ) (hβ : (multiNorm β : ℝ) + 1 < α) (i : Fin d) (z : PhaseSpace d) :
    partialV β (ZiDeriv i u) z = partialV (Function.update β i (β i + 1)) u z := by
  simp only [partialV_apply]
  suffices hlist : ∀ (l : List (Fin d)), l.Nodup → i ∈ l → ∀ (γ : ℝ) (f : PhaseSpace d → ℝ),
      (∑ m ∈ l.toFinset, (β m : ℝ)) + 1 < γ → InIntrinsicHolder θ γ f →
      ∀ w, l.foldr (fun m g ↦ (ZiDeriv m)^[β m] g) (ZiDeriv i f) w =
        l.foldr (fun m g ↦ (ZiDeriv m)^[Function.update β i (β i + 1) m] g) f w from
    hlist (List.finRange d) (List.nodup_finRange d) (List.mem_finRange i) α u
      (by simpa [multiNorm_apply, List.toFinset_finRange] using hβ) hu z
  have hfold_upd : ∀ (l : List (Fin d)), i ∉ l → ∀ f : PhaseSpace d → ℝ,
      l.foldr (fun m g ↦ (ZiDeriv m)^[Function.update β i (β i + 1) m] g) f =
        l.foldr (fun m g ↦ (ZiDeriv m)^[β m] g) f := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons b l ih =>
      intro hnot f; have hbi : b ≠ i := fun h ↦ hnot (h ▸ List.mem_cons_self ..)
      simp only [List.foldr_cons, Function.update_of_ne hbi]
      rw [ih (fun h ↦ hnot (List.mem_cons_of_mem _ h))]
  have htail_ih : ∀ (l : List (Fin d)), l.Nodup → ∀ (γ : ℝ) (f : PhaseSpace d → ℝ),
      ∑ m ∈ l.toFinset, (β m : ℝ) < γ → InIntrinsicHolder θ γ f →
      InIntrinsicHolder θ (γ - ∑ m ∈ l.toFinset, (β m : ℝ))
        (l.foldr (fun m g ↦ (ZiDeriv m)^[β m] g) f) := by
    intro l; induction l with
    | nil => intro _ γ f _ hf; simpa using hf
    | cons c l ih =>
      intro hnd γ f hγ hf; rw [List.nodup_cons] at hnd
      have hsum_c : ∑ m ∈ (c :: l).toFinset, (β m : ℝ) =
          (β c : ℝ) + ∑ m ∈ l.toFinset, (β m : ℝ) := by
        rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1)]
      rw [hsum_c] at hγ ⊢
      have hrec := ih hnd.2 γ f (by linarith [Nat.cast_nonneg (α := ℝ) (β c)]) hf
      have hreg : InIntrinsicHolder θ ((β c : ℝ) + (γ - (β c : ℝ) - ∑ m ∈ l.toFinset, (β m : ℝ)))
          (l.foldr (fun m g ↦ (ZiDeriv m)^[β m] g) f) := by convert hrec using 2; ring
      have hiter := iterZiDeriv_inIntrinsicHolder hθ (by linarith) hreg c le_rfl
      have heq_sub : γ - ((β c : ℝ) + ∑ m ∈ l.toFinset, (β m : ℝ)) =
          γ - (β c : ℝ) - ∑ m ∈ l.toFinset, (β m : ℝ) := by ring
      rw [List.foldr_cons, heq_sub]; simpa using hiter
  have hcomm_l : ∀ (l : List (Fin d)), l.Nodup → i ∉ l → ∀ (γ : ℝ) (f : PhaseSpace d → ℝ),
      (∑ m ∈ l.toFinset, (β m : ℝ)) + 1 < γ → InIntrinsicHolder θ γ f →
      ∀ w, l.foldr (fun m g ↦ (ZiDeriv m)^[β m] g) (ZiDeriv i f) w =
        ZiDeriv i (l.foldr (fun m g ↦ (ZiDeriv m)^[β m] g) f) w := by
    intro l; induction l with
    | nil => intro _ _ _ _ _ _ _; rfl
    | cons b l ih =>
      intro hnd hnot γ f hγ hf w; rw [List.nodup_cons] at hnd
      have hbi : b ≠ i := fun h ↦ hnot (h ▸ List.mem_cons_self ..)
      have hnot' : i ∉ l := fun h ↦ hnot (List.mem_cons_of_mem _ h)
      have hsum_b : ∑ m ∈ (b :: l).toFinset, (β m : ℝ) =
          (β b : ℝ) + ∑ m ∈ l.toFinset, (β m : ℝ) := by
        rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1)]
      rw [hsum_b] at hγ; simp only [List.foldr_cons]
      rw [funext (ih hnd.2 hnot' γ f (by linarith [Nat.cast_nonneg (α := ℝ) (β b)]) hf)]
      exact ZiDeriv_iter_comm hθ (by linarith) (htail_ih l hnd.2 γ f (by linarith) hf) b i w
  intro l hnd hi; induction l with
  | nil => exact False.elim (List.not_mem_nil hi)
  | cons a l ih =>
    intro γ f hγ hf w; rw [List.nodup_cons] at hnd
    have hsum_a : ∑ m ∈ (a :: l).toFinset, (β m : ℝ) =
        (β a : ℝ) + ∑ m ∈ l.toFinset, (β m : ℝ) := by
      rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1)]
    rw [hsum_a] at hγ; simp only [List.foldr_cons]
    by_cases hai : a = i
    · subst hai; rw [hfold_upd l hnd.1 f, Function.update_self, Function.iterate_succ_apply,
        funext (hcomm_l l hnd.2 hnd.1 γ f (by linarith) hf)]
    · have hil : i ∈ l := (List.mem_cons.mp hi).resolve_left (Ne.symm hai)
      rw [Function.update_of_ne hai,
        funext (ih hnd.2 hil γ f (by linarith [Nat.cast_nonneg (α := ℝ) (β a)]) hf)]

private lemma iterZDeriv_lincomb {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {m : ℕ}
    (c₁ c₂ : ℝ) {f g : PhaseSpace d → ℝ}
    (hf : InIntrinsicHolder θ ((m : ℝ) + γ) f) (hg : InIntrinsicHolder θ ((m : ℝ) + γ) g)
    (h : VecSpace d) {r : ℕ} (hr : r ≤ m) :
    iterZDeriv h r (c₁ • f + c₂ • g) = c₁ • iterZDeriv h r f + c₂ • iterZDeriv h r g := by
  induction r with
  | zero => simp [iterZDeriv_zero]
  | succ r ih =>
    have hr_lt : r < m := Nat.lt_of_succ_le hr
    have hfr := iterZDeriv_inIntrinsicHolder hθ hγ hf h hr_lt.le
    have hgr := iterZDeriv_inIntrinsicHolder hθ hγ hg h hr_lt.le
    have hαr : 1 < (((m - r : ℕ) : ℝ) + γ) := by
      have : (1 : ℝ) ≤ ((m - r : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hr_lt
      linarith
    ext z
    rw [iterZDeriv_succ, ih hr_lt.le,
      ZDeriv_eq_sum_ZiDeriv hθ hαr (inIntrinsicHolder_add (inIntrinsicHolder_smul c₁ hfr)
        (inIntrinsicHolder_smul c₂ hgr)) h z]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, iterZDeriv_succ,
      ZDeriv_eq_sum_ZiDeriv hθ hαr hfr h z, ZDeriv_eq_sum_ZiDeriv hθ hαr hgr h z,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdf : ZiDifferentiableAt i (c₁ • iterZDeriv h r f) z :=
      ((step_Zi_of_one_lt hθ hαr hfr).1 i z).differentiableAt.const_mul c₁
    have hdg : ZiDifferentiableAt i (c₂ • iterZDeriv h r g) z :=
      ((step_Zi_of_one_lt hθ hαr hgr).1 i z).differentiableAt.const_mul c₂
    rw [ZiDeriv_add hdf hdg, ZiDeriv_smul, ZiDeriv_smul]; ring

/-- Zeroth velocity multi-index partial derivative $\partial_v^0 u = u$. -/
theorem partialV_zero_idx (u : PhaseSpace d → ℝ) : partialV 0 u = u := by
  ext z; rw [partialV_apply]
  suffices h : ∀ (l : List (Fin d)), l.foldr (fun m f ↦ (ZiDeriv m)^[0] f) u z = u z from
    h (List.finRange d)
  intro l; induction l with
  | nil => rfl
  | cons _ l ih => simp only [List.foldr_cons, Function.iterate_zero, id_eq]; exact ih

private lemma multiNorm_update_add (β : Fin d → ℕ) (i : Fin d) (v : ℕ) :
    multiNorm (Function.update β i v) + β i = multiNorm β + v := by
  simp only [multiNorm_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  have hrest : ∑ j ∈ Finset.univ.erase i, Function.update β i v j =
      ∑ j ∈ Finset.univ.erase i, β j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) v β
  rw [hrest]; omega

private lemma mem_Iic_update_sub {m k : ℕ} {γ : Fin d → ℕ} (hγ_le : γ ≤ fun _ ↦ m + 1)
    (hγ_norm : multiNorm γ = k + 1) (hkm : k ≤ m) {i : Fin d} (hγi : 1 ≤ γ i) :
    Function.update γ i (γ i - 1) ∈
      (Finset.Iic (fun _ : Fin d ↦ m)).filter (fun β ↦ multiNorm β = k) := by
  have hmn := multiNorm_update_add γ i (γ i - 1)
  refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr fun j ↦ ?_, by omega⟩
  by_cases hji : j = i
  · subst hji; rw [Function.update_self]
    have hle : γ j ≤ (fun _ : Fin d ↦ m + 1) j := hγ_le j
    dsimp only at hle ⊢; omega
  · rw [Function.update_of_ne hji]
    have hadd := Finset.add_le_sum (fun l _ ↦ Nat.zero_le (γ l))
      (Finset.mem_univ j) (Finset.mem_univ i) hji
    simp only [multiNorm_apply] at hγ_norm
    have hle_sum : γ j + γ i ≤ k + 1 := hadd.trans_eq hγ_norm
    dsimp only; omega

/-- Expansion of iterated directional velocity derivative $Z_h^k u$ into coordinate multi-index
partial derivatives $\partial_v^\beta u$. -/
theorem iterZDeriv_eq_sum_partialV {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ ((n : ℝ) + γ) u)
    (h : VecSpace d) {k : ℕ} (hk : k ≤ n) (z : PhaseSpace d) :
    iterZDeriv h k u z =
      ∑ β ∈ (Finset.Iic (fun _ : Fin d ↦ n)).filter (fun β ↦ multiNorm β = k),
        ((k.factorial : ℝ) / (multiFactorial β : ℝ)) * multiPow h β * partialV β u z := by
  induction k generalizing n u with
  | zero =>
    have hfilt : (Finset.Iic (fun _ : Fin d ↦ n)).filter (fun β ↦ multiNorm β = 0) = {0} := by
      ext β; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton, multiNorm_apply]
      exact ⟨fun hβ ↦ funext fun i ↦ Finset.sum_eq_zero_iff.mp hβ.2 i (Finset.mem_univ i),
        fun h0 ↦ by subst h0; simp⟩
    rw [hfilt, Finset.sum_singleton, iterZDeriv_zero, partialV_zero_idx]
    simp [multiFactorial_apply, multiPow_apply]
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (Nat.succ_pos k) hk))
    have hkm : k ≤ m := Nat.le_of_succ_le_succ hk
    have hα : 1 < (((m + 1 : ℕ) : ℝ) + γ) := by
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      linarith
    have hZ := (step_Zi_of_one_lt hθ hα hu).2.1
    have hZ_reg : ∀ i : Fin d, InIntrinsicHolder θ ((m : ℝ) + γ) (ZiDeriv i u) := fun i ↦ by
      have hi := hZ i; convert hi using 2; push_cast; ring
    have hcomm : iterZDeriv h (k + 1) u z = iterZDeriv h k (ZDeriv h u) z := by
      simp only [iterZDeriv_apply, Function.iterate_succ_apply]
    have hZ_fun : ZDeriv h u = ∑ i : Fin d, h.ofLp i • ZiDeriv i u :=
      funext fun p ↦ by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact ZDeriv_eq_sum_ZiDeriv hθ hα hu h p
    have h0_ih : InIntrinsicHolder θ ((m : ℝ) + γ) (0 : PhaseSpace d → ℝ) :=
      inIntrinsicHolder_zero hθ (by positivity)
    have hlin_sum : ∀ s : Finset (Fin d),
        InIntrinsicHolder θ ((m : ℝ) + γ) (∑ i ∈ s, h.ofLp i • ZiDeriv i u) ∧
        iterZDeriv h k (∑ i ∈ s, h.ofLp i • ZiDeriv i u) z =
          ∑ i ∈ s, h.ofLp i * iterZDeriv h k (ZiDeriv i u) z := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]; refine ⟨h0_ih, ?_⟩
        have h0_eq : (0 : PhaseSpace d → ℝ) = (0 : ℝ) • (0 : PhaseSpace d → ℝ) +
            (0 : ℝ) • (0 : PhaseSpace d → ℝ) := by simp
        rw [h0_eq, iterZDeriv_lincomb hθ hγ 0 0 h0_ih h0_ih h hkm]; simp
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have ha_reg := inIntrinsicHolder_smul (h.ofLp a) (hZ_reg a)
        refine ⟨inIntrinsicHolder_add ha_reg ihs.1, ?_⟩
        have h1 : (h.ofLp a • ZiDeriv a u + ∑ i ∈ s, h.ofLp i • ZiDeriv i u) =
            h.ofLp a • ZiDeriv a u + (1 : ℝ) • (∑ i ∈ s, h.ofLp i • ZiDeriv i u) := by simp
        rw [h1, iterZDeriv_lincomb hθ hγ (h.ofLp a) 1 (hZ_reg a) ihs.1 h hkm]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, ihs.2]
    rw [hcomm, hZ_fun, (hlin_sum Finset.univ).2]
    simp_rw [fun i ↦ ih (hZ_reg i) hkm]
    let S_prev := (Finset.Iic (fun _ : Fin d ↦ m)).filter (fun β ↦ multiNorm β = k)
    let S_curr := (Finset.Iic (fun _ : Fin d ↦ m + 1)).filter (fun γ ↦ multiNorm γ = k + 1)
    have hterm_eq : ∀ (i : Fin d) (β : Fin d → ℕ), β ∈ S_prev →
        h.ofLp i * (((k.factorial : ℝ) / (multiFactorial β : ℝ)) * multiPow h β *
          partialV β (ZiDeriv i u) z) =
        (((k.factorial : ℝ) * ((Function.update β i (β i + 1) i : ℕ) : ℝ)) /
            (multiFactorial (Function.update β i (β i + 1)) : ℝ)) *
          multiPow h (Function.update β i (β i + 1)) *
          partialV (Function.update β i (β i + 1)) u z := by
      intro i β hβ
      have hβ_norm : multiNorm β = k := (Finset.mem_filter.mp hβ).2
      have hβ_lt : (multiNorm β : ℝ) + 1 < ((m + 1 : ℕ) : ℝ) + γ := by
        rw [hβ_norm]
        have : (k + 1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hkm
        linarith
      rw [partialV_ZiDeriv_eq_update hθ hu β hβ_lt i z]
      have hfac : (multiFactorial (Function.update β i (β i + 1)) : ℝ) =
          ((β i + 1 : ℕ) : ℝ) * (multiFactorial β : ℝ) := by
        simp only [multiFactorial_apply]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          Function.update_self, Nat.factorial_succ, Nat.cast_mul]
        have hrest : ∏ j ∈ Finset.univ.erase i, (Function.update β i (β i + 1) j).factorial =
            ∏ j ∈ Finset.univ.erase i, (β j).factorial :=
          Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest]; push_cast; ring
      have hpow : multiPow h (Function.update β i (β i + 1)) = h.ofLp i * multiPow h β := by
        simp only [multiPow_apply]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          Function.update_self, pow_succ']
        have hrest : ∏ j ∈ Finset.univ.erase i, h.ofLp j ^ Function.update β i (β i + 1) j =
            ∏ j ∈ Finset.univ.erase i, h.ofLp j ^ β j :=
          Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest]; ring
      have hfac_ne : (multiFactorial β : ℝ) ≠ 0 := by
        rw [multiFactorial_apply]
        exact_mod_cast Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero (β j)
      have hb1_ne : ((β i + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (β i)
      rw [hfac, hpow, Function.update_self]; field_simp [hfac_ne, hb1_ne]
    simp_rw [Finset.mul_sum]
    have hinner : ∀ i : Fin d,
        ∑ β ∈ S_prev, h.ofLp i * (((k.factorial : ℝ) / (multiFactorial β : ℝ)) * multiPow h β *
            partialV β (ZiDeriv i u) z) =
        ∑ γ ∈ S_curr, (((k.factorial : ℝ) * (γ i : ℝ)) / (multiFactorial γ : ℝ)) *
            multiPow h γ * partialV γ u z := by
      intro i; symm
      refine Finset.sum_bij_ne_zero
        (fun (γ : Fin d → ℕ) (_ : γ ∈ S_curr) (_ : _ ≠ 0) ↦ Function.update γ i (γ i - 1))
        ?_ ?_ ?_ ?_
      · intro γ hγ hγ_ne
        have hγ0 : γ i ≠ 0 := fun h0 ↦ by simp [h0] at hγ_ne
        obtain ⟨hγ_le, hγ_norm⟩ := Finset.mem_filter.mp hγ
        exact mem_Iic_update_sub (Finset.mem_Iic.mp hγ_le) hγ_norm hkm
          (Nat.one_le_iff_ne_zero.mpr hγ0)
      · intro γ₁ _ h1 γ₂ _ h2 heq
        have h1_0 : γ₁ i ≠ 0 := fun h0 ↦ by simp [h0] at h1
        have h2_0 : γ₂ i ≠ 0 := fun h0 ↦ by simp [h0] at h2
        ext j; by_cases hji : j = i
        · subst hji; have := congrFun heq j; simp only [Function.update_self] at this; omega
        · simpa [Function.update_of_ne hji] using congrFun heq j
      · intro β hβ hβ_ne
        obtain ⟨hβ_le, hβ_norm⟩ := Finset.mem_filter.mp hβ; rw [Finset.mem_Iic] at hβ_le
        let γ := Function.update β i (β i + 1)
        have hmn := multiNorm_update_add β i (β i + 1)
        have hγ_mem : γ ∈ S_curr := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr fun j ↦ ?_, by dsimp [γ]; omega⟩
          have hle : β j ≤ (fun _ : Fin d ↦ m) j := hβ_le j
          dsimp only at hle ⊢
          by_cases hji : j = i
          · subst hji; simp only [γ, Function.update_self]; omega
          · simp only [γ, Function.update_of_ne hji]; omega
        refine ⟨γ, hγ_mem, fun h0 ↦ hβ_ne (hterm_eq i β hβ ▸ h0), ?_⟩
        ext j; by_cases hji : j = i
        · subst hji; simp [γ]
        · simp [γ, Function.update_of_ne hji]
      · intro γ hγ hγ_ne
        have hγ0 : γ i ≠ 0 := fun h0 ↦ by simp [h0] at hγ_ne
        obtain ⟨hγ_le, hγ_norm⟩ := Finset.mem_filter.mp hγ
        rw [hterm_eq i _ (mem_Iic_update_sub (Finset.mem_Iic.mp hγ_le) hγ_norm hkm
          (Nat.one_le_iff_ne_zero.mpr hγ0))]
        have hback : Function.update (Function.update γ i (γ i - 1)) i
            (Function.update γ i (γ i - 1) i + 1) = γ := by
          ext j; by_cases hji : j = i
          · subst hji; simp only [Function.update_self]; omega
          · simp [Function.update_of_ne hji]
        rw [hback]
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hγ_norm : multiNorm γ = k + 1 := (Finset.mem_filter.mp hγ).2
    have hsum_term : ∑ i : Fin d,
        (((k.factorial : ℝ) * (γ i : ℝ)) / (multiFactorial γ : ℝ)) * multiPow h γ *
          partialV γ u z =
        ((k.factorial : ℝ) * (∑ i : Fin d, (γ i : ℝ)) / (multiFactorial γ : ℝ)) *
          multiPow h γ * partialV γ u z := by
      have hfac_sum : ∑ i : Fin d,
          (((k.factorial : ℝ) * (γ i : ℝ)) / (multiFactorial γ : ℝ)) * multiPow h γ *
            partialV γ u z =
          (∑ i : Fin d, (γ i : ℝ)) *
            (((k.factorial : ℝ) / (multiFactorial γ : ℝ)) * multiPow h γ * partialV γ u z) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfac_sum]; ring
    have hcast_sum : (∑ i : Fin d, (γ i : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, ← multiNorm_apply, hγ_norm]
    rw [hsum_term, hcast_sum]; push_cast [Nat.factorial_succ]; ring

private lemma abs_sub_expZ_le_of_norm_le_one {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α) (hα : α ≤ 1)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u) (z : PhaseSpace d)
    {w : VecSpace d} (hw : ‖w‖ ≤ 1) (τ : ℝ) :
    |u (expZ w τ z) - u z| ≤ intrinsicHolderSeminorm θ α u * |τ| ^ α := by
  obtain ⟨hzZ, hsemZ⟩ := holder_base_of_le_one hθ hα0 hα hu
  have hw_repr : ∑ i : Fin d, (τ * w.ofLp i) • coordBasis i = τ • w := by
    simp_rw [mul_smul, ← Finset.smul_sum, sum_coordBasis_repr]
  have htelescope : ∀ s : Finset (Fin d),
      |u ⟨z.t, z.x, z.v + ∑ i ∈ s, (τ * w.ofLp i) • coordBasis i⟩ - u z| ≤
        ∑ i ∈ s, zHolderSeminorm i α u * |τ * w.ofLp i| ^ α := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      let z' : PhaseSpace d := ⟨z.t, z.x, z.v + ∑ i ∈ s, (τ * w.ofLp i) • coordBasis i⟩
      have hpt : (⟨z.t, z.x, z.v + ∑ i ∈ insert a s, (τ * w.ofLp i) • coordBasis i⟩ :
          PhaseSpace d) = expZ (coordBasis a) (τ * w.ofLp a) z' := by
        ext <;> simp [z', Finset.sum_insert ha]; abel
      rw [hpt, Finset.sum_insert ha]
      exact (abs_sub_le _ _ _).trans
        (add_le_add (abs_expZ_sub_le_zHolderSeminorm hα0 (hzZ a) z' (τ * w.ofLp a)) ih)
  have hexp : expZ w τ z = ⟨z.t, z.x, z.v + ∑ i : Fin d, (τ * w.ofLp i) • coordBasis i⟩ := by
    ext <;> simp [hw_repr]
  rw [hexp]
  calc |u ⟨z.t, z.x, z.v + ∑ i : Fin d, (τ * w.ofLp i) • coordBasis i⟩ - u z|
    _ ≤ ∑ i : Fin d, zHolderSeminorm i α u * |τ * w.ofLp i| ^ α := htelescope Finset.univ
    _ ≤ ∑ i : Fin d, zHolderSeminorm i α u * |τ| ^ α := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, Real.mul_rpow (abs_nonneg τ) (abs_nonneg _)]
      have hwi : |w.ofLp i| ^ α ≤ 1 :=
        Real.rpow_le_one (abs_nonneg _) ((PiLp.norm_apply_le w i).trans hw) hα0.le
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hwi (Real.rpow_nonneg (abs_nonneg τ) _)).trans_eq (mul_one _))
        (zHolderSeminorm_nonneg i α u)
    _ ≤ intrinsicHolderSeminorm θ α u * |τ| ^ α := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hsemZ (Real.rpow_nonneg (abs_nonneg τ) _)

private lemma iterZDeriv_seminorm_le_of_norm_le_one {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    {n : ℕ} {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ ((n : ℝ) + γ) u)
    {w : VecSpace d} (hw : ‖w‖ ≤ 1) {j : ℕ} (hj : j ≤ n) :
    intrinsicHolderSeminorm θ (((n - j : ℕ) : ℝ) + γ) (iterZDeriv w j u) ≤
      intrinsicHolderSeminorm θ ((n : ℝ) + γ) u := by
  induction j with
  | zero => rw [iterZDeriv_zero]; simp
  | succ j ih =>
    have hj_lt : j < n := Nat.lt_of_succ_le hj
    have hcur := iterZDeriv_inIntrinsicHolder hθ hγ hu w hj_lt.le
    have hge : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj_lt
    have hα : 1 < ((n - j : ℕ) : ℝ) + γ := by linarith
    obtain ⟨_, hZ, hZsum⟩ := step_Zi_of_one_lt hθ hα hcur
    have hfun : ZDeriv w (iterZDeriv w j u) =
        ∑ i : Fin d, w.ofLp i • ZiDeriv i (iterZDeriv w j u) :=
      funext fun z ↦ by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact ZDeriv_eq_sum_ZiDeriv hθ hα hcur w z
    have hsum_le : ∀ s : Finset (Fin d),
        intrinsicHolderSeminorm θ (((n - j : ℕ) : ℝ) + γ - 1)
          (∑ i ∈ s, w.ofLp i • ZiDeriv i (iterZDeriv w j u)) ≤
        ∑ i ∈ s, intrinsicHolderSeminorm θ (((n - j : ℕ) : ℝ) + γ - 1)
          (ZiDeriv i (iterZDeriv w j u)) := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        have h0_ih := inIntrinsicHolder_zero (d := d) hθ
          (by linarith : 0 < ((n - j : ℕ) : ℝ) + γ - 1)
        rw [show (0 : PhaseSpace d → ℝ) = (0 : ℝ) • (0 : PhaseSpace d → ℝ) by simp,
          intrinsicHolderSeminorm_smul 0 h0_ih, abs_zero, zero_mul]
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have ha_reg := inIntrinsicHolder_smul (w.ofLp a) (hZ a)
        have hs_reg : InIntrinsicHolder θ (((n - j : ℕ) : ℝ) + γ - 1)
            (∑ i ∈ s, w.ofLp i • ZiDeriv i (iterZDeriv w j u)) := by
          clear ha ihs
          induction s using Finset.induction_on with
          | empty =>
            simpa using inIntrinsicHolder_zero (d := d) hθ
              (by linarith : 0 < ((n - j : ℕ) : ℝ) + γ - 1)
          | insert b t hb iht =>
            rw [Finset.sum_insert hb]
            exact inIntrinsicHolder_add (inIntrinsicHolder_smul _ (hZ b)) iht
        have h1 := intrinsicHolderSeminorm_add_le ha_reg hs_reg
        rw [intrinsicHolderSeminorm_smul (w.ofLp a) (hZ a)] at h1
        have hwi : |w.ofLp a| ≤ 1 := (PiLp.norm_apply_le w a).trans hw
        have hterm := mul_le_of_le_one_left
          (intrinsicHolderSeminorm_nonneg θ (((n - j : ℕ) : ℝ) + γ - 1)
            (ZiDeriv a (iterZDeriv w j u))) hwi
        linarith
    have heq : ((n - j : ℕ) : ℝ) + γ - 1 = ((n - (j + 1) : ℕ) : ℝ) + γ := by
      have hsub : ((n - (j + 1) : ℕ) : ℝ) = ((n - j : ℕ) : ℝ) - 1 := by
        rw [← Nat.sub_sub, Nat.cast_sub (Nat.sub_pos_of_lt hj_lt), Nat.cast_one]
      rw [hsub]; ring
    rw [iterZDeriv_succ, hfun, ← heq]
    exact ((hsum_le Finset.univ).trans hZsum).trans (ih hj_lt.le)

private lemma abs_sub_taylorZDir_le_of_norm_le_one {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (n : ℕ) {u : PhaseSpace d → ℝ}
    (hu : InIntrinsicHolder θ ((n : ℝ) + γ) u)
    (z : PhaseSpace d) {w : VecSpace d} (hw : ‖w‖ ≤ 1) (τ : ℝ) :
    |u (expZ w τ z) -
        ∑ k ∈ Finset.range (n + 1), (τ ^ k / (k.factorial : ℝ)) * iterZDeriv w k u z| ≤
      (1 / (n.factorial : ℝ)) * intrinsicHolderSeminorm θ ((n : ℝ) + γ) u *
        |τ| ^ ((n : ℝ) + γ) := by
  have hng : 0 < (n : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hu0 : InIntrinsicHolder θ γ u := by simpa using hu
    simp only [Nat.cast_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul, iterZDeriv_zero]
    exact abs_sub_expZ_le_of_norm_le_one hθ hγ hγ1 hu0 z hw τ
  · have hz_n : InIntrinsicHolder θ γ (iterZDeriv w n u) := by
      simpa using iterZDeriv_inIntrinsicHolder hθ hγ hu w le_rfl
    have hsem_n : intrinsicHolderSeminorm θ γ (iterZDeriv w n u) ≤
        intrinsicHolderSeminorm θ ((n : ℝ) + γ) u := by
      simpa using iterZDeriv_seminorm_le_of_norm_le_one hθ hγ hu hw le_rfl
    obtain ⟨δ, hδ, hrem⟩ :=
      flow_lagrange_remainder (seq := fun k ↦ iterZDeriv w k u) (expZ_zero w) (expZ_add w) hn
        (hasDerivAt_iterZDeriv_zero hθ hγ hu w) z τ
    rw [iterZDeriv_zero] at hrem
    rw [hrem, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have hdiff : |iterZDeriv w n u (expZ w (δ * τ) z) - iterZDeriv w n u z| ≤
        intrinsicHolderSeminorm θ ((n : ℝ) + γ) u * |τ| ^ γ := by
      have h1 := abs_sub_expZ_le_of_norm_le_one hθ hγ hγ1 hz_n z hw (δ * τ)
      have h2 : |δ * τ| ^ γ ≤ |τ| ^ γ := by
        rw [abs_mul, abs_of_pos hδ.1]
        exact Real.rpow_le_rpow (mul_nonneg hδ.1.le (abs_nonneg τ))
          (mul_le_of_le_one_left (abs_nonneg τ) hδ.2.le) hγ.le
      exact h1.trans (mul_le_mul hsem_n h2 (Real.rpow_nonneg (abs_nonneg _) _)
        (intrinsicHolderSeminorm_nonneg _ _ _))
    by_cases hτ : τ = 0
    · subst hτ; simp [Nat.pos_iff_ne_zero.mp hn, Real.zero_rpow hng.ne']
    · have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      calc (|τ| ^ n / (n.factorial : ℝ)) *
            |iterZDeriv w n u (expZ w (δ * τ) z) - iterZDeriv w n u z|
        _ ≤ (|τ| ^ n / (n.factorial : ℝ)) *
              (intrinsicHolderSeminorm θ ((n : ℝ) + γ) u * |τ| ^ γ) :=
          mul_le_mul_of_nonneg_left hdiff (div_nonneg (pow_nonneg (abs_nonneg τ) n) hfac_pos.le)
        _ = (1 / (n.factorial : ℝ)) *
              intrinsicHolderSeminorm θ ((n : ℝ) + γ) u * |τ| ^ ((n : ℝ) + γ) := by
          rw [Real.rpow_add (abs_pos.mpr hτ), Real.rpow_natCast]; ring

/-- Remark 3.2 (`\eqref{eq:mean_value_Zn_B}`): multi-index velocity Taylor remainder bound with
uniform constant $\frac{1}{n!}$ for $n \in \mathbb{N}_0$, $\gamma \in (0, 1]$, and
$u \in C^{n + \gamma}$. -/
theorem abs_sub_taylorZ_le {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (n : ℕ) {u : PhaseSpace d → ℝ}
    (hu : InIntrinsicHolder θ ((n : ℝ) + γ) u)
    (z : PhaseSpace d) (h : VecSpace d) :
    |u ⟨z.t, z.x, z.v + h⟩ -
        ∑ β ∈ (Finset.Iic (fun _ : Fin d ↦ n)).filter (fun β ↦ multiNorm β ≤ n),
          (partialV β u z / (multiFactorial β : ℝ)) * multiPow h β| ≤
      (1 / (n.factorial : ℝ)) * intrinsicHolderSeminorm θ ((n : ℝ) + γ) u *
        ‖h‖ ^ ((n : ℝ) + γ) := by
  by_cases hh : h = 0
  · subst hh
    have h0_mem : (0 : Fin d → ℕ) ∈
        (Finset.Iic (fun _ : Fin d ↦ n)).filter (fun β ↦ multiNorm β ≤ n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (fun _ ↦ Nat.zero_le _),
        by simp [multiNorm_apply]⟩
    have hsum0 : ∑ β ∈ (Finset.Iic (fun _ : Fin d ↦ n)).filter (fun β ↦ multiNorm β ≤ n),
        (partialV β u z / (multiFactorial β : ℝ)) * multiPow (0 : VecSpace d) β = u z := by
      rw [Finset.sum_eq_single 0 (fun β _ hβ ↦ ?_) (fun h0 ↦ absurd h0_mem h0)]
      · simp [multiFactorial_apply, multiPow_apply]
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ
        have hmp : multiPow (0 : VecSpace d) β = 0 := by
          rw [multiPow_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])
        rw [hmp, mul_zero]
    have hpt0 : (⟨z.t, z.x, z.v + (0 : VecSpace d)⟩ : PhaseSpace d) = z := by ext <;> simp
    have hng : (n : ℝ) + γ ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hpt0, hsum0, sub_self, abs_zero, norm_zero, Real.zero_rpow hng, mul_zero]
  · let τ : ℝ := ‖h‖
    have hτ : 0 < τ := norm_pos_iff.mpr hh
    let w : VecSpace d := τ⁻¹ • h
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hτ, inv_mul_cancel₀ hτ.ne']
    have hw_eq : τ • w = h := smul_inv_smul₀ hτ.ne' h
    have hpt : (⟨z.t, z.x, z.v + h⟩ : PhaseSpace d) = expZ w τ z := by
      ext <;> simp [hw_eq]
    have hpoly :
        ∑ k ∈ Finset.range (n + 1), (τ ^ k / (k.factorial : ℝ)) * iterZDeriv w k u z =
          ∑ β ∈ (Finset.Iic (fun _ : Fin d ↦ n)).filter (fun β ↦ multiNorm β ≤ n),
            (partialV β u z / (multiFactorial β : ℝ)) * multiPow h β := by
      have hpart : (Finset.Iic (fun _ : Fin d ↦ n)).filter (fun β ↦ multiNorm β ≤ n) =
          (Finset.range (n + 1)).biUnion
            (fun k ↦ (Finset.Iic (fun _ : Fin d ↦ n)).filter (fun β ↦ multiNorm β = k)) := by
        ext β; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_biUnion, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨multiNorm β, Nat.lt_succ_of_le h2, ⟨h1, rfl⟩⟩,
          fun ⟨k, hk, h1, h2⟩ ↦ ⟨h1, h2 ▸ Nat.le_of_lt_succ hk⟩⟩
      rw [hpart, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [iterZDeriv_eq_sum_partialV hθ hγ hu w hkn z, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β hβ ↦ ?_
        have hβ_norm : multiNorm β = k := (Finset.mem_filter.mp hβ).2
        have hmp : multiPow h β = τ ^ k * multiPow w β := by
          rw [← hw_eq, multiPow_apply, multiPow_apply]
          simp only [PiLp.smul_apply, smul_eq_mul, mul_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← multiNorm_apply, hβ_norm]
        have hfac_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        rw [hmp]; field_simp [hfac_ne]
      · intro k₁ _ k₂ _ hne
        exact Finset.disjoint_left.mpr fun β h1 h2 ↦
          hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpt, ← hpoly]
    have hbd := abs_sub_taylorZDir_le_of_norm_le_one hθ hγ hγ1 n hu z hw_norm.le τ
    simpa only [abs_of_pos hτ] using hbd

end Papers.arxiv_2309_16350
