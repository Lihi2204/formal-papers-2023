module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alissen Peterson, Jhoana P. Romero-Leiton,
   Pablo Aguirre, Kamal R. Acharya, Bouchra Nasri, "Assessing the Impact of Mutations and
   Horizontal Gene Transfer on the AMR Control: A Mathematical Model", arXiv:2302.02280,
   https://arxiv.org/abs/2302.02280. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02280.Equilibria

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Jacobian Linearization and Local Asymptotic Stability of Equilibria

Formalization of relative Lyapunov and local asymptotic stability on invariant domains, the planar
Jacobian matrix of the dimensionless AMR system, Hurwitz trace-determinant signs, and local and
relative stability of $\mathbf{P}_0, \mathbf{P}_1$, and $\mathbf{P}^*$ under standard Lean
axioms.

## Main declarations

* **Relative stability and Jacobian linearization**: `IsLyapunovStableIn`,
  `IsLocallyAsymptoticallyStableIn`, `isLyapunovStableIn_iff_of_nhds`,
  `isLocallyAsymptoticallyStableIn_iff_of_nhds`, `amrJacobian`, `amrJacobian_eq_threshold`,
  `hasFDerivAt_amrDimlessField`, `amrJacobian_eqP0`, `amrJacobian_eqP1`, `amrJacobian_eqPStar`,
  `trace_amrJacobian_eqPStar_neg`, `det_amrJacobian_eqPStar_pos`.
* **Stability theorems and counterexample**: `not_isLyapunovStable_eqP0`,
  `isLocallyAsymptoticallyStable_eqP0_iff`,
  `isLocallyAsymptoticallyStableIn_omegaRegion_eqP0_iff`,
  `not_isLyapunovStableIn_omegaRegion_eqP0`, `theorem3_part1_omegaRegion_counterexample`,
  `isLocallyAsymptoticallyStable_eqP1`, `isLocallyAsymptoticallyStableIn_omegaRegion_eqP1`,
  `not_isLyapunovStable_eqP1`, `not_isLyapunovStableIn_omegaRegion_eqP1`,
  `isLocallyAsymptoticallyStable_eqPStar`, `isLocallyAsymptoticallyStableIn_omegaRegion_eqPStar`.

## Source correspondence

* `Main.tex` (`arXiv:2302.02280v1`):
  * Section 3.2: Jacobian matrices and local
    asymptotic stability of $\mathbf{P}_0, \mathbf{P}_1$, and $\mathbf{P}^*$.

## Formalization Notes

In Theorem 3(1) (`Main.tex`, line 411), $\mathbf{P}_0 = (0, 0)$ is stated to be LAS *in
$\Omega$* iff $R_s < 1$ and $R_r < 1$. While `isLocallyAsymptoticallyStable_eqP0_iff` confirms
this equivalence in $\mathbb{R}^2$, relative to the positively invariant simplex $\Omega$ the
boundary regime $R_s \le 1 \wedge R_r \le 1$ is also asymptotically stable
(`isLocallyAsymptoticallyStableIn_omegaRegion_eqP0_iff`), witnessed at $R_s = 2/7 < 1, R_r = 1$
by `theorem3_part1_omegaRegion_counterexample`.
-/

public section

open Filter Matrix Metric Set
open scoped Topology

namespace Papers.arxiv_2302_02280

/-! ## 3. Relative Stability Predicates -/

section RelativeStability

/-- Lyapunov stability of `x₀ ∈ Ω` relative to `Ω ⊆ ℝ × ℝ`. -/
def IsLyapunovStableIn (f : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (x₀ : ℝ × ℝ) : Prop :=
  x₀ ∈ Ω ∧ f x₀ = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → ℝ × ℝ,
    ODE.IsLocalForwardODESol f Ω (x 0) T x → ‖x 0 - x₀‖ < δ → ∀ t ∈ Icc 0 T, ‖x t - x₀‖ < ε

/-- Local asymptotic stability of `x₀ ∈ Ω` relative to `Ω ⊆ ℝ × ℝ`. -/
def IsLocallyAsymptoticallyStableIn (f : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (x₀ : ℝ × ℝ) : Prop :=
  IsLyapunovStableIn f Ω x₀ ∧ ∃ δ > 0, ∀ x : ℝ → ℝ × ℝ,
    ODE.IsGlobalForwardODESol f Ω (x 0) x → ‖x 0 - x₀‖ < δ → Tendsto x atTop (𝓝 x₀)

theorem isLyapunovStableIn_def (f : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (x₀ : ℝ × ℝ) :
    IsLyapunovStableIn f Ω x₀ = (x₀ ∈ Ω ∧ f x₀ = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0,
      ∀ x : ℝ → ℝ × ℝ, ODE.IsLocalForwardODESol f Ω (x 0) T x → ‖x 0 - x₀‖ < δ →
      ∀ t ∈ Icc 0 T, ‖x t - x₀‖ < ε) := by rfl

@[grind =] theorem isLyapunovStableIn_iff {f : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} :
    IsLyapunovStableIn f Ω x₀ ↔ x₀ ∈ Ω ∧ f x₀ = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0,
      ∀ x : ℝ → ℝ × ℝ, ODE.IsLocalForwardODESol f Ω (x 0) T x → ‖x 0 - x₀‖ < δ →
      ∀ t ∈ Icc 0 T, ‖x t - x₀‖ < ε := by rfl

theorem isLocallyAsymptoticallyStableIn_def (f : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ))
    (x₀ : ℝ × ℝ) :
    IsLocallyAsymptoticallyStableIn f Ω x₀ = (IsLyapunovStableIn f Ω x₀ ∧ ∃ δ > 0,
      ∀ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol f Ω (x 0) x → ‖x 0 - x₀‖ < δ →
      Tendsto x atTop (𝓝 x₀)) := by rfl

@[grind =] theorem isLocallyAsymptoticallyStableIn_iff {f : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    {x₀ : ℝ × ℝ} :
    IsLocallyAsymptoticallyStableIn f Ω x₀ ↔ IsLyapunovStableIn f Ω x₀ ∧ ∃ δ > 0,
      ∀ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol f Ω (x 0) x → ‖x 0 - x₀‖ < δ →
      Tendsto x atTop (𝓝 x₀) := by rfl

/-- Ambient Lyapunov stability implies relative Lyapunov stability in any `Ω` containing `x₀`. -/
theorem isLyapunovStableIn_of_isLyapunovStable {f : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    {x₀ : ℝ × ℝ} (hstab : ODE.IsLyapunovStable f x₀) (hx₀ : x₀ ∈ Ω) :
    IsLyapunovStableIn f Ω x₀ :=
  ⟨hx₀, hstab.1, fun ε hε ↦ let ⟨δ, hδ, hb⟩ := hstab.2 ε hε
    ⟨δ, hδ, fun T hT x hx h0 t ht ↦ hb T hT x (hx.mono_domain (subset_univ _)) h0 t ht⟩⟩

/-- Ambient local asymptotic stability implies relative local asymptotic stability in any `Ω`
containing `x₀`. -/
theorem isLocallyAsymptoticallyStableIn_of_isLocallyAsymptoticallyStable
    {f : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ}
    (hlas : ODE.IsLocallyAsymptoticallyStable f x₀) (hx₀ : x₀ ∈ Ω) :
    IsLocallyAsymptoticallyStableIn f Ω x₀ :=
  ⟨isLyapunovStableIn_of_isLyapunovStable hlas.1 hx₀,
    let ⟨δ, hδ, ha⟩ := hlas.2; ⟨δ, hδ, fun x hx h0 ↦ ha x (hx.mono_domain (subset_univ _)) h0⟩⟩

/-- When `Ω ∈ 𝓝 x₀`, relative Lyapunov stability in `Ω` coincides with ambient Lyapunov
stability. -/
theorem isLyapunovStableIn_iff_of_nhds {f : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ}
    (hΩ : Ω ∈ 𝓝 x₀) : IsLyapunovStableIn f Ω x₀ ↔ ODE.IsLyapunovStable f x₀ := by
  refine ⟨fun hstab ↦ ⟨hstab.2.1, fun ε hε ↦ ?_⟩,
    fun hstab ↦ isLyapunovStableIn_of_isLyapunovStable hstab (mem_of_mem_nhds hΩ)⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hΩ
  let ε' : ℝ := min ε (r / 2); have hε' : 0 < ε' := lt_min hε (half_pos hr)
  obtain ⟨δ', hδ', hb⟩ := hstab.2.2 ε' hε'
  refine ⟨min δ' (ε' / 2), lt_min hδ' (half_pos hε'), fun T hT x hx h0 t ht ↦ ?_⟩
  by_contra hge; push Not at hge
  let S : Set ℝ := {s ∈ Icc 0 T | ε' ≤ ‖x s - x₀‖}
  have hmem := (((hx.continuousOn.sub continuousOn_const).norm).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Ici).csInf_mem ⟨t, ht, (min_le_left ε (r / 2)).trans hge⟩
    ⟨0, fun _ (hs : _ ∈ S) ↦ hs.1.1⟩
  have hts_pos : 0 < sInf S := lt_of_le_of_ne hmem.1.1 fun h0z ↦ by
    have hmem_s : ε' ≤ ‖x (sInf S) - x₀‖ := hmem.2
    rw [← h0z] at hmem_s
    linarith [h0.trans_le ((min_le_right _ _).trans (half_le_self hε'.le))]
  have hlt_all : ∀ s ∈ Ico 0 (sInf S), ‖x s - x₀‖ < ε' := fun s hs ↦ by
    by_contra hnot; push Not at hnot
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨0, fun _ (hr : _ ∈ S) ↦ hr.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hnot⟩)
  have hle_ts : ‖x (sInf S) - x₀‖ ≤ ε' := by
    have hne : (𝓝[Ico 0 (sInf S)] (sInf S)).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hts_pos]; infer_instance
    exact le_of_tendsto (((hx.continuousOn (sInf S) hmem.1).sub
      continuousWithinAt_const).norm.mono fun _ (hs : _ ∈ Ico 0 (sInf S)) ↦
        ⟨hs.1, hs.2.le.trans hmem.1.2⟩)
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_all s hs).le)
  have hx_res : ODE.IsLocalForwardODESol f Ω (x 0) (sInf S) x :=
    ⟨hmem.1.1, rfl, fun s hs ↦ hball <| by
      rw [Metric.mem_ball, dist_eq_norm]
      rcases hs.2.eq_or_lt with rfl | hlt
      · exact hle_ts.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr))
      · exact (hlt_all s ⟨hs.1, hlt⟩).trans ((min_le_right _ _).trans_lt (half_lt_self hr)),
    (hx.restrict_Icc hmem.1.1 hmem.1.2).2.2.2⟩
  have hmem2 : ε' ≤ ‖x (sInf S) - x₀‖ := hmem.2
  have hb_s := hb (sInf S) hmem.1.1 x hx_res (h0.trans_le (min_le_left _ _)) (sInf S)
    ⟨hmem.1.1, le_rfl⟩
  linarith

/-- When `Ω ∈ 𝓝 x₀`, relative local asymptotic stability in `Ω` coincides with ambient local
asymptotic stability. -/
theorem isLocallyAsymptoticallyStableIn_iff_of_nhds {f : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    {x₀ : ℝ × ℝ} (hΩ : Ω ∈ 𝓝 x₀) :
    IsLocallyAsymptoticallyStableIn f Ω x₀ ↔ ODE.IsLocallyAsymptoticallyStable f x₀ := by
  refine ⟨fun ⟨hstab, δ₂, hδ₂, hattr⟩ ↦ ?_, fun h ↦
    isLocallyAsymptoticallyStableIn_of_isLocallyAsymptoticallyStable h (mem_of_mem_nhds hΩ)⟩
  have hstab_u := (isLyapunovStableIn_iff_of_nhds hΩ).mp hstab
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hΩ
  obtain ⟨δ₁, hδ₁, hglob⟩ := hstab_u.norm_lt_of_global hr
  refine ⟨hstab_u, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx h0 ↦ hattr x ⟨hx.apply_zero, fun t ht ↦
    hball (Metric.mem_ball.mpr (dist_eq_norm (x t) x₀ ▸
      hglob x hx (h0.trans_le (min_le_left _ _)) t ht)), hx.2.2⟩
    (h0.trans_le (min_le_right _ _))⟩

end RelativeStability

/-! ## 4. Jacobian Matrix and Linearization -/

section Jacobian

/-- Jacobian matrix $\mathbf{J}(p)$ of `amrDimlessField` at $p = (x, y) \in \mathbb{R}^2$. -/
def amrJacobian (betas betar alpha gamma q h1 h2 : ℝ) (p : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      if j = 0 then
        betas * (1 - 2 * p.1 - p.2) - (alpha + gamma) - (1 - h1) * q - (1 - h2) * p.2
      else -(betas + 1 - h2) * p.1
    else
      if j = 0 then (1 - h1) * q + (1 - h2 - betar) * p.2
      else betar * (1 - p.1 - 2 * p.2) + (1 - h2) * p.1 - gamma

theorem amrJacobian_def (betas betar alpha gamma q h1 h2 : ℝ) (p : ℝ × ℝ) :
    amrJacobian betas betar alpha gamma q h1 h2 p =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          if j = 0 then
            betas * (1 - 2 * p.1 - p.2) - (alpha + gamma) - (1 - h1) * q - (1 - h2) * p.2
          else -(betas + 1 - h2) * p.1
        else
          if j = 0 then (1 - h1) * q + (1 - h2 - betar) * p.2
          else betar * (1 - p.1 - 2 * p.2) + (1 - h2) * p.1 - gamma := by rfl

@[simp, grind =] theorem amrJacobian_zero_zero (betas betar alpha gamma q h1 h2 : ℝ)
    (p : ℝ × ℝ) : amrJacobian betas betar alpha gamma q h1 h2 p 0 0 =
      betas * (1 - 2 * p.1 - p.2) - (alpha + gamma) - (1 - h1) * q - (1 - h2) * p.2 := by rfl

@[simp, grind =] theorem amrJacobian_zero_one (betas betar alpha gamma q h1 h2 : ℝ)
    (p : ℝ × ℝ) :
    amrJacobian betas betar alpha gamma q h1 h2 p 0 1 = -(betas + 1 - h2) * p.1 := by rfl

@[simp, grind =] theorem amrJacobian_one_zero (betas betar alpha gamma q h1 h2 : ℝ)
    (p : ℝ × ℝ) : amrJacobian betas betar alpha gamma q h1 h2 p 1 0 =
      (1 - h1) * q + (1 - h2 - betar) * p.2 := by rfl

@[simp, grind =] theorem amrJacobian_one_one (betas betar alpha gamma q h1 h2 : ℝ)
    (p : ℝ × ℝ) : amrJacobian betas betar alpha gamma q h1 h2 p 1 1 =
      betar * (1 - p.1 - 2 * p.2) + (1 - h2) * p.1 - gamma := by rfl

private lemma denom_pos {alpha gamma q h1 : ℝ}
    (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 ≤ q) (hh1 : h1 ≤ 1) :
    0 < alpha + gamma + q * (1 - h1) :=
  lt_add_of_lt_of_nonneg (add_pos ha hg) (mul_nonneg hq (sub_nonneg.mpr hh1))

/-- Threshold representation of `amrJacobian` when $\alpha > 0, \gamma > 0, q \ge 0, h_1 \le 1$,
and $h_2 \ne 1$. -/
theorem amrJacobian_eq_threshold {betas betar alpha gamma q h1 h2 : ℝ}
    (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 ≤ q) (hh1 : h1 ≤ 1) (hh2 : h2 ≠ 1) (p : ℝ × ℝ) :
    let Rr := thresholdRr betar gamma; let Rs := thresholdRs betas alpha gamma q h1
    let hs := thresholdHs alpha gamma q h1 h2; let hr1 := thresholdHr1 gamma h1
    let hr2 := thresholdHr2 gamma h2
    amrJacobian betas betar alpha gamma q h1 h2 p =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          if j = 0 then (gamma * hr2 / hs) * (Rs - 1 - 2 * Rs * p.1 - (Rs + hs) * p.2)
          else -(gamma * hr2 / hs) * (Rs + hs) * p.1
        else
          if j = 0 then gamma * (hr1 * q + (hr2 - Rr) * p.2)
          else gamma * (Rr - 1 - (Rr - hr2) * p.1 - 2 * Rr * p.2) := by
  have hD := (denom_pos ha hg hq hh1).ne'; have h12 : 1 - h2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hh2)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [amrJacobian, thresholdRr_def, thresholdRs_def, thresholdHs_def,
      thresholdHr1_def, thresholdHr2_def] <;>
    field_simp [hg.ne', hD, h12] <;> ring

/-- Exact Fréchet derivative of `amrDimlessField` at any $p \in \mathbb{R} \times \mathbb{R}$. -/
theorem hasFDerivAt_amrDimlessField (betas betar alpha gamma q h1 h2 : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (amrDimlessField betas betar alpha gamma q h1 h2)
      (ODE.prodMatrixCLM (amrJacobian betas betar alpha gamma q h1 h2 p)) p := by
  let π₁ := ContinuousLinearMap.fst ℝ ℝ ℝ; let π₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hπ₁ : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1) π₁ p := π₁.hasFDerivAt
  have hπ₂ : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) π₂ p := π₂.hasFDerivAt
  have hlog := (hasFDerivAt_const (1 : ℝ) p).sub (hπ₁.add hπ₂)
  have hf1 : HasFDerivAt (fun x : ℝ × ℝ ↦ (amrDimlessField betas betar alpha gamma q h1 h2 x).1)
      (amrJacobian betas betar alpha gamma q h1 h2 p 0 0 • π₁ +
        amrJacobian betas betar alpha gamma q h1 h2 p 0 1 • π₂) p := by
    refine (((((hπ₁.const_mul betas).mul hlog).sub (hπ₁.const_mul (alpha + gamma))).sub
      (hπ₁.const_mul ((1 - h1) * q))).sub ((hπ₁.const_mul (1 - h2)).mul hπ₂)).congr_fderiv ?_
    ext <;> simp [π₁, π₂] <;> ring
  have hf2 : HasFDerivAt (fun x : ℝ × ℝ ↦ (amrDimlessField betas betar alpha gamma q h1 h2 x).2)
      (amrJacobian betas betar alpha gamma q h1 h2 p 1 0 • π₁ +
        amrJacobian betas betar alpha gamma q h1 h2 p 1 1 • π₂) p := by
    refine (((((hπ₂.const_mul betar).mul hlog).add (hπ₁.const_mul ((1 - h1) * q))).add
      ((hπ₁.const_mul (1 - h2)).mul hπ₂)).sub (hπ₂.const_mul gamma)).congr_fderiv ?_
    ext <;> simp [π₁, π₂] <;> ring
  simpa only [ODE.prodMatrixCLM_def] using hf1.prodMk hf2

/-- Jacobian of `amrDimlessField` at $\mathbf{P}_0 = (0, 0)$. -/
theorem amrJacobian_eqP0 {betas betar alpha gamma q h1 h2 : ℝ}
    (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 ≤ q) (hh1 : h1 ≤ 1) :
    amrJacobian betas betar alpha gamma q h1 h2 eqP0 =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          if j = 0 then (alpha + gamma + q * (1 - h1)) * (thresholdRs betas alpha gamma q h1 - 1)
          else 0
        else if j = 0 then (1 - h1) * q else gamma * (thresholdRr betar gamma - 1) := by
  have hD := (denom_pos ha hg hq hh1).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [amrJacobian, eqP0_def, thresholdRs_def, thresholdRr_def] <;>
    field_simp [hD, hg.ne']; ring

/-- Jacobian of `amrDimlessField` at $\mathbf{P}_1 = (0, (R_r - 1) / R_r)$. -/
theorem amrJacobian_eqP1 {betas betar alpha gamma q h1 h2 : ℝ}
    (hbr : 0 < betar) (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 ≤ q) (hh1 : h1 ≤ 1) :
    let Rr := thresholdRr betar gamma; let Rs := thresholdRs betas alpha gamma q h1
    let hs := thresholdHs alpha gamma q h1 h2
    amrJacobian betas betar alpha gamma q h1 h2 (eqP1 betar gamma) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          if j = 0 then (alpha + gamma + q * (1 - h1)) * (Rs - 1 - (Rs + hs) * (Rr - 1) / Rr)
          else 0
        else
          if j = 0 then (1 - h1) * q + (1 - h2 - betar) * ((Rr - 1) / Rr)
          else -gamma * (Rr - 1) := by
  have hD := (denom_pos ha hg hq hh1).ne'; have hRr := (thresholdRr_pos hbr hg).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [amrJacobian, eqP1_def, thresholdRs_def, thresholdHs_def, thresholdRr_def] <;>
    field_simp [hD, hg.ne', hRr, hbr.ne'] <;> ring

private lemma amrJacobian_eq_of_eq_zero {betas betar alpha gamma q h1 h2 : ℝ} {p : ℝ × ℝ}
    (hp1 : p.1 ≠ 0) (hp2 : p.2 ≠ 0)
    (heq : amrDimlessField betas betar alpha gamma q h1 h2 p = (0, 0)) :
    amrJacobian betas betar alpha gamma q h1 h2 p =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then if j = 0 then -betas * p.1 else -(betas + 1 - h2) * p.1
        else if j = 0 then (1 - h1) * q + (1 - h2 - betar) * p.2
          else -((1 - h1) * q * (p.1 / p.2) + betar * p.2) := by
  have hf1 := congrArg Prod.fst heq; have hf2 := congrArg Prod.snd heq
  simp only [amrDimlessField_fst, amrDimlessField_snd] at hf1 hf2
  have hfac1 : betas * (1 - (p.1 + p.2)) - (alpha + gamma) - (1 - h1) * q - (1 - h2) * p.2 = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left hp1
  ext i j; fin_cases i <;> fin_cases j <;> simp [amrJacobian]
  · linarith
  · field_simp [hp2]; linarith

/-- Threshold form of the Jacobian at $\mathbf{P}^* = (x^*, y^*)$ in Case 1. -/
theorem amrJacobian_eqPStar {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbeta : betar ≤ betas)
    (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 < q)
    (hh1₁ : h1 < 1) (hh2₁ : h2 < 1)
    (hRs : 1 < thresholdRs betas alpha gamma q h1)
    (hcond : thresholdRr betar gamma * (thresholdHs alpha gamma q h1 h2 + 1) <
      thresholdHs alpha gamma q h1 h2 + thresholdRs betas alpha gamma q h1) :
    let Rr := thresholdRr betar gamma; let Rs := thresholdRs betas alpha gamma q h1
    let hs := thresholdHs alpha gamma q h1 h2; let hr1 := thresholdHr1 gamma h1
    let hr2 := thresholdHr2 gamma h2; let p := eqPStar betas betar alpha gamma q h1 h2
    amrJacobian betas betar alpha gamma q h1 h2 p =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          if j = 0 then -(gamma * hr2 / hs) * Rs * p.1 else -(gamma * hr2 / hs) * (Rs + hs) * p.1
        else
          if j = 0 then gamma * (hr1 * q + (hr2 - Rr) * p.2)
          else -gamma * (hr1 * q * (p.1 / p.2) + Rr * p.2) := by
  obtain ⟨heq, _, hx, hy, _⟩ := eqPStar_isEquilibrium_case1 hbs hbeta ha hg hq hh1₁
    hh2₁ hRs hcond
  dsimp only; rw [amrJacobian_eq_of_eq_zero hx.ne' hy.ne' heq]
  have hD := (denom_pos ha hg hq.le hh1₁.le).ne'
  have h12 : 1 - h2 ≠ 0 := sub_ne_zero.mpr hh2₁.ne'
  rw [thresholdRr_def, thresholdRs_def, thresholdHs_def, thresholdHr1_def, thresholdHr2_def]
  ext i j; fin_cases i <;> fin_cases j <;> dsimp <;> field_simp [hg.ne', hD, h12, hy.ne']; ring

/-- Negativity of the trace of `amrJacobian` at $\mathbf{P}^*$ in Case 1. -/
theorem trace_amrJacobian_eqPStar_neg {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbr : 0 < betar) (hbeta : betar ≤ betas)
    (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 < q)
    (hh1₁ : h1 < 1) (hh2₁ : h2 < 1)
    (hRs : 1 < thresholdRs betas alpha gamma q h1)
    (hcond : thresholdRr betar gamma * (thresholdHs alpha gamma q h1 h2 + 1) <
      thresholdHs alpha gamma q h1 h2 + thresholdRs betas alpha gamma q h1) :
    (amrJacobian betas betar alpha gamma q h1 h2
      (eqPStar betas betar alpha gamma q h1 h2)).trace < 0 := by
  obtain ⟨heq, _, hx, hy, _⟩ := eqPStar_isEquilibrium_case1 hbs hbeta ha hg hq hh1₁
    hh2₁ hRs hcond
  rw [amrJacobian_eq_of_eq_zero hx.ne' hy.ne' heq, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  have : 0 ≤ (1 - h1) * q * ((eqPStar betas betar alpha gamma q h1 h2).1 /
      (eqPStar betas betar alpha gamma q h1 h2).2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hh1₁.le) hq.le) (div_nonneg hx.le hy.le)
  linarith [mul_pos hbs hx, mul_pos hbr hy]

/-- Positivity of the determinant of `amrJacobian` at $\mathbf{P}^*$ in Case 1. -/
theorem det_amrJacobian_eqPStar_pos {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbeta : betar ≤ betas)
    (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 < q)
    (hh1₁ : h1 < 1) (hh2₁ : h2 < 1)
    (hRs : 1 < thresholdRs betas alpha gamma q h1)
    (hcond : thresholdRr betar gamma * (thresholdHs alpha gamma q h1 h2 + 1) <
      thresholdHs alpha gamma q h1 h2 + thresholdRs betas alpha gamma q h1) :
    0 < (amrJacobian betas betar alpha gamma q h1 h2
      (eqPStar betas betar alpha gamma q h1 h2)).det := by
  obtain ⟨heq, _, hx, hy, _⟩ := eqPStar_isEquilibrium_case1 hbs hbeta ha hg hq hh1₁
    hh2₁ hRs hcond
  rw [amrJacobian_eq_of_eq_zero hx.ne' hy.ne' heq, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  set x := (eqPStar betas betar alpha gamma q h1 h2).1
  set y := (eqPStar betas betar alpha gamma q h1 h2).2
  have hid : (-betas * x) * -((1 - h1) * q * (x / y) + betar * y) -
      -(betas + 1 - h2) * x * ((1 - h1) * q + (1 - h2 - betar) * y) =
      x * (betas * (1 - h1) * q * (x / y) + (betas + 1 - h2) * (1 - h1) * q +
        (1 - h2) * (betas - betar + (1 - h2)) * y) := by ring
  rw [hid]
  have h1t : 0 ≤ betas * (1 - h1) * q * (x / y) := by positivity
  have h2t : 0 ≤ (betas + 1 - h2) * (1 - h1) * q :=
    mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hh1₁.le)) hq.le
  have h3t : 0 < (1 - h2) * (betas - betar + (1 - h2)) * y :=
    mul_pos (mul_pos (sub_pos.mpr hh2₁) (by linarith)) hy
  exact mul_pos hx (by linarith)

end Jacobian

/-! ## 5. Stability Theorems, Relative `omegaRegion` Criteria, and Counterexample -/

section StabilityTheorems

private lemma exists_globalSol_ball_of_isLyapunovStable_eqP0
    {betas betar alpha gamma q h1 h2 : ℝ}
    (hstab : ODE.IsLyapunovStable (amrDimlessField betas betar alpha gamma q h1 h2) eqP0) :
    ∃ δ > (0 : ℝ), ∀ p₀ : ℝ × ℝ, ‖p₀‖ < min δ (1 / 2) →
      ∃ z : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (amrDimlessField betas betar alpha gamma q h1 h2)
          (ball 0 1) p₀ z ∧ ∀ t ≥ 0, ‖z t‖ ≤ 1 / 2 := by
  obtain ⟨δ, hδ, hbound⟩ := hstab.2 (1 / 2) (by norm_num)
  have heq0 : eqP0 = 0 := eqP0_def.trans Prod.mk_zero_zero
  refine ⟨δ, hδ, fun p₀ hp₀ ↦ ?_⟩
  obtain ⟨z, hz, htrap⟩ := ODE.exists_globalForwardODESol_of_compact_trap isOpen_ball
    (locallyLipschitz_amrDimlessField betas betar alpha gamma q h1 h2).locallyLipschitzOn
    (isCompact_closedBall 0 (1 / 2)) (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))
    (mem_closedBall_zero_iff.mpr (hp₀.le.trans (min_le_right _ _)))
    fun T hT z hz t ht ↦ mem_closedBall_zero_iff.mpr (by
      have hlt := hbound T hT z ((hz.apply_zero ▸ hz).mono_domain (subset_univ _))
        (by rw [hz.apply_zero, heq0, sub_zero]; exact hp₀.trans_le (min_le_left _ _)) t ht
      rw [heq0, sub_zero] at hlt; exact hlt.le)
  exact ⟨z, hz, fun t ht ↦ mem_closedBall_zero_iff.mp (htrap t ht)⟩

private lemma strict_barrier_lt_Ici {f g f' g' : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (h0 : f 0 < g 0) (hfd : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t)
    (hgd : ∀ t ≥ 0, HasDerivWithinAt g (g' t) (Ici 0) t)
    (hcross : ∀ t ≥ 0, f t = g t → f' t < g' t) : ∀ t ≥ 0, f t < g t := fun t ht ↦ by
  by_contra hge; push Not at hge
  let S : Set ℝ := {s ∈ Icc 0 t | g s ≤ f s}
  have hS : IsClosed S := by
    have : S = Icc 0 t ∩ (fun s ↦ f s - g s) ⁻¹' Ici 0 := by ext s; simp [S, sub_nonneg]
    rw [this]
    exact ((hf.mono Icc_subset_Ici_self).sub (hg.mono Icc_subset_Ici_self)
      ).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hmem := hS.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hge⟩ ⟨0, fun _ (hs : _ ∈ S) ↦ hs.1.1⟩
  let ts := sInf S
  have hts_pos : 0 < ts := lt_of_le_of_ne hmem.1.1 fun hz ↦ by
    have : g 0 ≤ f 0 := hz ▸ hmem.2; linarith
  have hlt_left : ∀ s ∈ Ico 0 ts, f s < g s := fun s hs ↦ by
    by_contra hn; push Not at hn
    exact (not_le_of_gt hs.2) (csInf_le ⟨0, fun _ (hr : _ ∈ S) ↦ hr.1.1⟩
      ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hn⟩)
  have hne : (𝓝[Ico 0 ts] ts).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hts_pos]; infer_instance
  have hle_ts : f ts - g ts ≤ 0 := le_of_tendsto
    (((hf ts hmem.1.1).sub (hg ts hmem.1.1)).mono fun _ (hs : _ ∈ Ico 0 ts) ↦ hs.1)
    (eventually_nhdsWithin_of_forall fun s hs ↦ sub_nonpos.mpr (hlt_left s hs).le)
  have heq_ts : f ts = g ts := le_antisymm (by linarith) hmem.2
  have hd : HasDerivAt (fun s ↦ f s - g s) (f' ts - g' ts) ts :=
    ((hfd ts hmem.1.1).sub (hgd ts hmem.1.1)).hasDerivAt (Ici_mem_nhds hts_pos)
  have hnn : 0 ≤ f' ts - g' ts := ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono ts fun _ (h : _ ∈ Iio ts) ↦ ne_of_lt h)) <| by
    filter_upwards [Ioo_mem_nhdsLT hts_pos] with s hs
    rw [slope_def_field, heq_ts, sub_self, sub_zero]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hlt_left s ⟨hs.1.le, hs.2⟩).le)
      (sub_nonpos.mpr hs.2.le)
  linarith [hcross ts hmem.1.1 heq_ts]

private lemma nonneg_of_hasDerivWithinAt_ge_mul_Ici {v v' : ℝ → ℝ} {C : ℝ}
    (hv_cont : ContinuousOn v (Ici 0)) (hv0 : 0 ≤ v 0)
    (hv_deriv : ∀ t ≥ 0, HasDerivWithinAt v (v' t) (Ici t) t)
    (hle : ∀ t ≥ 0, v t ≤ 0 → C * v t ≤ v' t) : ∀ t ≥ 0, 0 ≤ v t := fun t ht ↦ by
  by_contra hlt; push Not at hlt
  let S : Set ℝ := {s ∈ Icc 0 t | 0 ≤ v s}
  have hmem := ((hv_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Ici).csSup_mem ⟨0, ⟨le_rfl, ht⟩, hv0⟩ ⟨t, fun _ (hs : _ ∈ S) ↦ hs.1.2⟩
  let t₀ := sSup S
  have ht₀_lt : t₀ < t := lt_of_le_of_ne hmem.1.2 fun heq ↦ by
    have : 0 ≤ v t := heq ▸ hmem.2; linarith
  have hv_nonpos : ∀ r ∈ Icc t₀ t, v r ≤ 0 := fun r hr ↦ by
    rcases hr.1.eq_or_lt with rfl | hgt
    · have hne : (𝓝[Ioc t₀ t] t₀).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT ht₀_lt]; infer_instance
      exact le_of_tendsto ((hv_cont t₀ hmem.1.1).mono fun _ (h : _ ∈ Ioc t₀ t) ↦
          hmem.1.1.trans h.1.le)
        (eventually_nhdsWithin_of_forall fun y (hy : y ∈ Ioc t₀ t) ↦ by
          by_contra hp; push Not at hp
          exact (not_le_of_gt hy.1) (le_csSup ⟨t, fun _ (h : _ ∈ S) ↦ h.1.2⟩
            ⟨⟨hmem.1.1.trans hy.1.le, hy.2⟩, hp.le⟩))
    · by_contra hp; push Not at hp
      exact (not_le_of_gt hgt) (le_csSup ⟨t, fun _ (h : _ ∈ S) ↦ h.1.2⟩
        ⟨⟨hmem.1.1.trans hgt.le, hr.2⟩, hp.le⟩)
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -C)
    (hv_cont.mono (Icc_subset_Ici_self.trans' (Icc_subset_Icc_left hmem.1.1))).neg
    (fun r hr ↦ (hv_deriv r (hmem.1.1.trans hr.1)).neg)
    (fun r hr ↦ by
      have h1 := hle r (hmem.1.1.trans hr.1) (hv_nonpos r (Ico_subset_Icc_self hr))
      change -v' r ≤ -(-C) * (-v r); linarith)
    ⟨ht₀_lt.le, le_rfl⟩
  have hvt₀ : (-v) t₀ = 0 :=
    neg_eq_zero.mpr (le_antisymm (hv_nonpos t₀ ⟨le_rfl, ht₀_lt.le⟩) hmem.2)
  change (-v) t ≤ (-v) t₀ * _ at hgron; rw [hvt₀, zero_mul] at hgron; change -v t ≤ 0 at hgron
  linarith

private lemma not_isLyapunovStable_eqP0_of_Rr_ge_one {betas betar alpha gamma q h1 h2 : ℝ}
    (hbr : 0 < betar) (hg : 0 < gamma) (hRr : 1 ≤ thresholdRr betar gamma) :
    ¬ ODE.IsLyapunovStable (amrDimlessField betas betar alpha gamma q h1 h2) eqP0 := by
  intro hstab
  obtain ⟨δ, hδ, hsol⟩ := exists_globalSol_ball_of_isLyapunovStable_eqP0 hstab
  let s : ℝ := min (δ / 2) (1 / 4); have hs : 0 < s := lt_min (half_pos hδ) (by norm_num)
  obtain ⟨z, hz_sol, hz_ball⟩ := hsol (0, -s) (by
    change max |(0 : ℝ)| |-s| < min δ (1 / 2)
    rw [abs_zero, abs_neg, abs_of_pos hs, max_eq_right hs.le]
    exact lt_min ((min_le_left _ _).trans_lt (half_lt_self hδ))
      ((min_le_right _ _).trans_lt (by norm_num)))
  have hz_univ := (hz_sol.apply_zero ▸ hz_sol).mono_domain (subset_univ _)
  have hx0 : ∀ t ≥ 0, (z t).1 = 0 := fun t ht ↦
    yAxis_isPositivelyInvariant betas betar alpha gamma q h1 h2 z hz_univ
      (by simp [hz_sol.apply_zero]) t ht
  let u : ℝ → ℝ := fun t ↦ -(z t).2
  have hu0 : u 0 = s := by simp [u, hz_sol.apply_zero]
  have hu_deriv : ∀ t ≥ 0, HasDerivWithinAt u
      (gamma * (thresholdRr betar gamma - 1) * u t + betar * u t ^ 2) (Ici t) t := fun t ht ↦ by
    refine (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hz_sol.hasDerivWithinAt_Ici ht)).neg).congr_deriv ?_
    change -(amrDimlessField betas betar alpha gamma q h1 h2 (z t)).2 = _
    rw [amrDimlessField_snd, hx0 t ht, thresholdRr_def]; dsimp [u]; field_simp [hg.ne']; ring
  have hanti := ODE.antitoneOn_of_hasDerivWithinAt_nonpos_below_barrier
    (V := fun t ↦ s - u t)
    (V' := fun t ↦ -(gamma * (thresholdRr betar gamma - 1) * u t + betar * u t ^ 2))
    (a := 0) (B := s / 2)
    (continuousOn_const.sub (continuous_snd.comp_continuousOn hz_sol.continuousOn).neg)
    (fun t ht ↦ ((hasDerivWithinAt_const t (Ici t) s).sub (hu_deriv t ht)).congr_deriv (by ring))
    (by linarith)
    (fun t _ hle ↦ by
      have : 0 ≤ gamma * (thresholdRr betar gamma - 1) * u t :=
        mul_nonneg (mul_nonneg hg.le (sub_nonneg.mpr hRr)) (by linarith)
      nlinarith [sq_nonneg (u t)])
  have hu_ge : ∀ t ≥ 0, s ≤ u t := fun t ht ↦ by
    have := hanti.2 le_rfl ht ht; dsimp at this; linarith
  let T : ℝ := 1 / (betar * s ^ 2); have hT : 0 ≤ T := by positivity
  have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
    (V := fun t ↦ -(u t - betar * s ^ 2 * t))
    (V' := fun t ↦
      -(gamma * (thresholdRr betar gamma - 1) * u t + betar * u t ^ 2 - betar * s ^ 2))
    ((continuous_snd.comp_continuousOn hz_sol.continuousOn).neg.sub
      (continuousOn_const.mul continuousOn_id)).neg
    (fun t ht ↦ (((hu_deriv t ht).sub
      ((hasDerivAt_id' t).const_mul (betar * s ^ 2)).hasDerivWithinAt).neg).congr_deriv (by ring))
    (fun t ht ↦ by
      have : 0 ≤ gamma * (thresholdRr betar gamma - 1) * u t :=
        mul_nonneg (mul_nonneg hg.le (sub_nonneg.mpr hRr)) (by linarith [hu_ge t ht])
      have hsq : betar * s ^ 2 ≤ betar * u t ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [hu_ge t ht, hs]) hbr.le
      linarith)
    hT
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hbound
  have huT_val : betar * s ^ 2 * T = 1 := by dsimp [T]; field_simp [hbr.ne', hs.ne']
  have hnorm_T : u T ≤ 1 / 2 := (le_abs_self _).trans
    (by simpa [u] using (le_max_right |(z T).1| |(z T).2|).trans (hz_ball T hT))
  linarith

private lemma not_isLyapunovStable_eqP0_of_Rs_ge_one {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbr : 0 < betar) (ha : 0 < alpha) (hg : 0 < gamma)
    (hq : 0 ≤ q) (hh1 : h1 ≤ 1) (hh2 : h2 ≤ 1) (hRs : 1 ≤ thresholdRs betas alpha gamma q h1) :
    ¬ ODE.IsLyapunovStable (amrDimlessField betas betar alpha gamma q h1 h2) eqP0 := by
  intro hstab
  obtain ⟨δ, hδ, hsol⟩ := exists_globalSol_ball_of_isLyapunovStable_eqP0 hstab
  let s : ℝ := min (δ / 2) (1 / 4); have hs : 0 < s := lt_min (half_pos hδ) (by norm_num)
  obtain ⟨z, hz_sol, hz_ball⟩ := hsol (-s, 0) (by
    change max |-s| |(0 : ℝ)| < min δ (1 / 2)
    rw [abs_zero, abs_neg, abs_of_pos hs, max_eq_left hs.le]
    exact lt_min ((min_le_left _ _).trans_lt (half_lt_self hδ))
      ((min_le_right _ _).trans_lt (by norm_num)))
  let u : ℝ → ℝ := fun t ↦ -(z t).1; let v : ℝ → ℝ := fun t ↦ -(z t).2
  have hu0 : u 0 = s := by simp [u, hz_sol.apply_zero]
  let g : ℝ × ℝ → ℝ := fun p ↦
    betas * (1 - (p.1 + p.2)) - (alpha + gamma) - (1 - h1) * q - (1 - h2) * p.2
  have hu_deriv : ∀ t ≥ 0, HasDerivWithinAt u (g (z t) * u t) (Ici t) t := fun t ht ↦ by
    refine (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hz_sol.hasDerivWithinAt_Ici ht)).neg).congr_deriv ?_
    change -(amrDimlessField betas betar alpha gamma q h1 h2 (z t)).1 = _
    rw [amrDimlessField_fst]; dsimp [g, u]; ring
  let C₁ : ℝ := 2 * betas + alpha + gamma + q * |1 - h1| + |1 - h2|
  have hg_bnd : ∀ t ≥ 0, -C₁ ≤ g (z t) := fun t ht ↦ by
    have hb := hz_ball t ht
    have h1n : |(z t).1| ≤ 1 / 2 := (le_max_left _ _).trans hb
    have h2n : |(z t).2| ≤ 1 / 2 := (le_max_right _ _).trans hb
    have h12 : |1 - ((z t).1 + (z t).2)| ≤ 2 := abs_le.mpr
      ⟨by linarith [(abs_le.mp h1n).2, (abs_le.mp h2n).2],
        by linarith [(abs_le.mp h1n).1, (abs_le.mp h2n).1]⟩
    have hm1 : |betas * (1 - ((z t).1 + (z t).2))| ≤ 2 * betas := by
      rw [abs_mul, abs_of_pos hbs]; nlinarith
    have hm2 : |(1 - h1) * q| ≤ q * |1 - h1| := by rw [abs_mul, abs_of_nonneg hq]; ring_nf; rfl
    have hm3 : |(1 - h2) * (z t).2| ≤ |1 - h2| := by
      rw [abs_mul]; nlinarith [abs_nonneg (1 - h2)]
    dsimp [g, C₁]; linarith [(abs_le.mp hm1).1, (abs_le.mp hm2).2, (abs_le.mp hm3).2]
  have hu_pos : ∀ t ≥ 0, 0 < u t := fun t ht ↦ by
    let W : ℝ → ℝ := fun r ↦ -(u r * Real.exp (C₁ * r))
    have hW_anti := ODE.antitoneOn_of_hasDerivWithinAt_nonpos_below_barrier (B := -s / 2)
      (V := W) (V' := fun r ↦ -(g (z r) + C₁) * u r * Real.exp (C₁ * r))
      ((continuous_fst.comp_continuousOn hz_sol.continuousOn).neg.mul
        (Continuous.comp_continuousOn Real.continuous_exp
          (continuousOn_const.mul continuousOn_id))).neg
      (fun r hr ↦ by
        have hde : HasDerivWithinAt (fun x ↦ Real.exp (C₁ * x)) (C₁ * Real.exp (C₁ * r))
            (Ici r) r := by
          simpa [mul_comm] using ((hasDerivAt_id' r).const_mul C₁).exp.hasDerivWithinAt
        exact (((hu_deriv r hr).mul hde).neg).congr_deriv (by ring))
      (by dsimp [W]; rw [hu0]; simp; linarith)
      (fun r hr hle ↦ by
        have hu_r : 0 < u r := (mul_pos_iff_of_pos_right (Real.exp_pos (C₁ * r))).mp
          (by dsimp [W] at hle; linarith)
        have hnn : 0 ≤ (g (z r) + C₁) * u r * Real.exp (C₁ * r) :=
          mul_nonneg (mul_nonneg (by linarith [hg_bnd r hr]) hu_r.le) (Real.exp_pos (C₁ * r)).le
        linarith)
    have hWt := hW_anti.1 t ht
    exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp (by dsimp [W] at hWt; linarith)
  let B : ℝ × ℝ → ℝ := fun p ↦ -(1 - h2) * (-p.1) + betar * (1 + (-p.1) + (-p.2)) - gamma
  let C₂ : ℝ := |1 - h2| + betar * 2 + gamma
  have hv_nonneg : ∀ t ≥ 0, 0 ≤ v t := nonneg_of_hasDerivWithinAt_ge_mul_Ici
    (v := v) (v' := fun t ↦ B (z t) * v t + (1 - h1) * q * u t) (C := C₂)
    (continuous_snd.comp_continuousOn hz_sol.continuousOn).neg
    (by dsimp [v]; rw [hz_sol.apply_zero]; simp)
    (fun t ht ↦ by
      refine (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hz_sol.hasDerivWithinAt_Ici ht)).neg).congr_deriv ?_
      change -(amrDimlessField betas betar alpha gamma q h1 h2 (z t)).2 = _
      rw [amrDimlessField_snd]; dsimp [u, v, B]; ring)
    (fun t ht hv_le ↦ by
      have hb := hz_ball t ht
      have h1n : |(z t).1| ≤ 1 / 2 := (le_max_left _ _).trans hb
      have h2n : |(z t).2| ≤ 1 / 2 := (le_max_right _ _).trans hb
      have hB_le : B (z t) ≤ C₂ := by
        have hm1 : -(1 - h2) * -(z t).1 ≤ |1 - h2| := by
          nlinarith [abs_le.mp h1n, neg_le_abs (1 - h2), le_abs_self (1 - h2)]
        have h1p : 1 + -(z t).1 + -(z t).2 ≤ 2 := by
          linarith [(abs_le.mp h1n).1, (abs_le.mp h2n).1]
        dsimp [B, C₂]; nlinarith [hbr.le, hg.le]
      have h1_nn : 0 ≤ (1 - h1) * q * u t :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hh1) hq) (hu_pos t ht).le
      have h2_le : C₂ * v t ≤ B (z t) * v t := mul_le_mul_of_nonpos_right hB_le hv_le
      linarith)
  have hD := denom_pos ha hg hq hh1
  have hu_alg : ∀ t ≥ 0, g (z t) * u t =
      (alpha + gamma + q * (1 - h1)) * (thresholdRs betas alpha gamma q h1 - 1) * u t +
        betas * u t ^ 2 + (betas + 1 - h2) * u t * v t := fun t _ ↦ by
    simp only [g, u, v, thresholdRs_def]; field_simp [hD.ne']; ring
  have hu_ge_d : ∀ t ≥ 0, betas * u t ^ 2 ≤ g (z t) * u t := fun t ht ↦ by
    rw [hu_alg t ht]
    have ht1 := mul_nonneg (mul_nonneg hD.le (sub_nonneg.mpr hRs)) (hu_pos t ht).le
    have ht2 := mul_nonneg
      (mul_nonneg (show 0 ≤ betas + 1 - h2 by linarith) (hu_pos t ht).le) (hv_nonneg t ht)
    linarith
  have hanti := ODE.antitoneOn_of_hasDerivWithinAt_nonpos_below_barrier (B := 1)
    (V := fun t ↦ -u t) (V' := fun t ↦ -(g (z t) * u t))
    (continuous_fst.comp_continuousOn hz_sol.continuousOn).neg.neg
    (fun t ht ↦ (hu_deriv t ht).neg) (by rw [hu0]; linarith)
    (fun t ht _ ↦ by linarith [hu_ge_d t ht, mul_nonneg hbs.le (sq_nonneg (u t))])
  have hu_ge : ∀ t ≥ 0, s ≤ u t := fun t ht ↦ by
    have := hanti.2 le_rfl ht ht; dsimp at this; linarith
  let T : ℝ := 1 / (betas * s ^ 2); have hT : 0 ≤ T := by positivity
  have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
    (V := fun t ↦ -(u t - betas * s ^ 2 * t))
    (V' := fun t ↦ -(g (z t) * u t - betas * s ^ 2))
    ((continuous_fst.comp_continuousOn hz_sol.continuousOn).neg.sub
      (continuousOn_const.mul continuousOn_id)).neg
    (fun t ht ↦ (((hu_deriv t ht).sub
      ((hasDerivAt_id' t).const_mul (betas * s ^ 2)).hasDerivWithinAt).neg).congr_deriv (by ring))
    (fun t ht ↦ by
      have : betas * s ^ 2 ≤ betas * u t ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [hu_ge t ht, hs]) hbs.le
      linarith [hu_ge_d t ht])
    hT
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hbound
  have huT_val : betas * s ^ 2 * T = 1 := by dsimp [T]; field_simp [hbs.ne', hs.ne']
  have hnorm_T : u T ≤ 1 / 2 := (le_abs_self _).trans
    (by simpa [u] using (le_max_left |(z T).1| |(z T).2|).trans (hz_ball T hT))
  linarith

/-- Ambient Lyapunov instability of $\mathbf{P}_0 = (0, 0)$ in $\mathbb{R}^2$ when $R_s \ge 1$ or
$R_r \ge 1$. -/
theorem not_isLyapunovStable_eqP0 {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbr : 0 < betar) (ha : 0 < alpha) (hg : 0 < gamma)
    (hq : 0 ≤ q) (hh1 : h1 ≤ 1) (hh2 : h2 ≤ 1)
    (hinst : 1 ≤ thresholdRs betas alpha gamma q h1 ∨ 1 ≤ thresholdRr betar gamma) :
    ¬ ODE.IsLyapunovStable (amrDimlessField betas betar alpha gamma q h1 h2) eqP0 :=
  hinst.elim (not_isLyapunovStable_eqP0_of_Rs_ge_one hbs hbr ha hg hq hh1 hh2)
    (not_isLyapunovStable_eqP0_of_Rr_ge_one hbr hg)

/-- Ambient local asymptotic stability of $\mathbf{P}_0 = (0, 0)$ in $\mathbb{R}^2$:
`ODE.IsLocallyAsymptoticallyStable (amrDimlessField ...) eqP0` iff $R_s < 1$ and $R_r < 1$. -/
theorem isLocallyAsymptoticallyStable_eqP0_iff {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbr : 0 < betar) (ha : 0 < alpha) (hg : 0 < gamma)
    (hq : 0 < q) (hh1 : h1 ∈ Icc (0 : ℝ) 1) (hh2 : h2 ∈ Icc (0 : ℝ) 1) :
    ODE.IsLocallyAsymptoticallyStable (amrDimlessField betas betar alpha gamma q h1 h2) eqP0 ↔
      thresholdRs betas alpha gamma q h1 < 1 ∧ thresholdRr betar gamma < 1 := by
  refine ⟨fun hlas ↦ ?_, fun ⟨hRs, hRr⟩ ↦ ?_⟩
  · by_contra hnot
    rcases not_and_or.mp hnot with hRs | hRr
    · exact not_isLyapunovStable_eqP0 hbs hbr ha hg hq.le hh1.2 hh2.2
        (Or.inl (not_lt.mp hRs)) hlas.isLyapunovStable
    · exact not_isLyapunovStable_eqP0 hbs hbr ha hg hq.le hh1.2 hh2.2
        (Or.inr (not_lt.mp hRr)) hlas.isLyapunovStable
  · have hD := denom_pos ha hg hq.le hh1.2
    have htr : (amrJacobian betas betar alpha gamma q h1 h2 eqP0).trace < 0 := by
      rw [amrJacobian_eqP0 ha hg hq.le hh1.2, Matrix.trace_fin_two]
      simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]; nlinarith
    have hdet : 0 < (amrJacobian betas betar alpha gamma q h1 h2 eqP0).det := by
      rw [amrJacobian_eqP0 ha hg hq.le hh1.2, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_mul, sub_zero]
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hD (sub_neg.mpr hRs))
        (mul_neg_of_pos_of_neg hg (sub_neg.mpr hRr))
    exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
      (amrDimlessField_eqP0 _ _ _ _ _ _ _) (hasFDerivAt_amrDimlessField _ _ _ _ _ _ _ eqP0)
      htr hdet

private lemma not_isLyapunovStableIn_omegaRegion_of_fst_pos_growth
    {betas betar alpha gamma q h1 h2 : ℝ} {p₁ : ℝ × ℝ}
    (ha : 0 ≤ alpha) (hg : 0 ≤ gamma) (hq : 0 ≤ q) (hh1 : h1 ≤ 1)
    (hp₁_fst : p₁.1 = 0) (hp₁_snd0 : 0 ≤ p₁.2) (hp₁_snd1 : p₁.2 < 1)
    (hg_pos : 0 < betas * (1 - (p₁.1 + p₁.2)) - (alpha + gamma) - (1 - h1) * q -
      (1 - h2) * p₁.2) :
    ¬ IsLyapunovStableIn (amrDimlessField betas betar alpha gamma q h1 h2) omegaRegion p₁ := by
  intro hstab
  let g : ℝ × ℝ → ℝ := fun p ↦
    betas * (1 - (p.1 + p.2)) - (alpha + gamma) - (1 - h1) * q - (1 - h2) * p.2
  have hg_cont : Continuous g := by fun_prop
  let c : ℝ := g p₁ / 2; have hc : 0 < c := half_pos hg_pos
  obtain ⟨ε, hε, hε_ball⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := p₁)) c hc
  obtain ⟨δ, hδ, hbound⟩ := hstab.2.2 ε hε
  let x₀ : ℝ := min (δ / 2) ((1 - p₁.2) / 2)
  have hx₀ : 0 < x₀ := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hp₁_snd1))
  let p₀ : ℝ × ℝ := (x₀, p₁.2)
  have hp₀_mem : p₀ ∈ omegaRegion := mem_omegaRegion_iff_simplex.mpr
    ⟨hx₀.le, hp₁_snd0, by dsimp [p₀]; linarith [min_le_right (δ / 2) ((1 - p₁.2) / 2)]⟩
  have hp₀_dist : ‖p₀ - p₁‖ < δ := by
    rw [show p₀ - p₁ = (x₀, 0) by ext <;> [simp [p₀, hp₁_fst]; simp [p₀]]]
    change max |x₀| |(0 : ℝ)| < δ
    rw [abs_zero, abs_of_pos hx₀, max_eq_left hx₀.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  obtain ⟨z, hz_sol, hz_mem, _⟩ := existsUnique_globalForwardODESol_omegaRegion
    (betas := betas) (betar := betar) (h2 := h2) ha hg hq hh1 hp₀_mem
  have hz_close : ∀ t ≥ 0, ‖z t - p₁‖ < ε := fun t ht ↦ hbound t ht z
    ⟨ht, rfl, fun s hs ↦ hz_mem s hs.1,
      fun s hs ↦ (hz_sol.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self⟩
    (by rwa [hz_sol.apply_zero]) t ⟨ht, le_rfl⟩
  let T : ℝ := ε / (x₀ * c) + 1; have hT : 0 ≤ T := by positivity
  have hT_bound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := -c)
    (V := fun t ↦ -(z t).1)
    (continuous_fst.comp_continuousOn hz_sol.continuousOn).neg
    (fun t ht ↦ (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hz_sol.hasDerivWithinAt_Ici ht)).neg).congr_deriv (by
      change -(amrDimlessField betas betar alpha gamma q h1 h2 (z t)).1 = -(g (z t) * (z t).1)
      rw [amrDimlessField_fst]; dsimp [g]; ring))
    (fun t ht ↦ by
      have hd := hε_ball (by simpa [dist_eq_norm] using hz_close t ht)
      rw [Real.dist_eq] at hd
      have hc_le : c ≤ g (z t) := by dsimp [c] at hd ⊢; linarith [(abs_lt.mp hd).1]
      have hmul := mul_le_mul_of_nonneg_right hc_le
        (mem_omegaRegion_iff_simplex.mp (hz_mem t ht)).1
      change -(g (z t) * (z t).1) ≤ -(-c) * (-(z t).1); linarith)
    hT
  simp only [hz_sol.apply_zero, neg_neg, sub_zero] at hT_bound
  have hxT : ε < (z T).1 := by
    have h1 : x₀ * (1 + c * T) ≤ (z T).1 :=
      (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (c * T)]) hx₀.le).trans
        (by simpa [p₀] using neg_le_neg hT_bound)
    have hmul : x₀ * c * T = ε + x₀ * c := by dsimp [T]; field_simp [hx₀.ne', hc.ne']
    nlinarith [mul_pos hx₀ hc]
  have hclose_T : (z T).1 - p₁.1 < ε :=
    (le_abs_self _).trans_lt ((le_max_left _ _).trans_lt (hz_close T hT))
  linarith

/-- Instability of $\mathbf{P}_0$ relative to `omegaRegion` when $R_s > 1$ or $R_r > 1$. -/
theorem not_isLyapunovStableIn_omegaRegion_eqP0 {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbr : 0 < betar) (ha : 0 < alpha) (hg : 0 < gamma)
    (hq : 0 ≤ q) (hh1 : h1 ≤ 1)
    (hinst : 1 < thresholdRs betas alpha gamma q h1 ∨ 1 < thresholdRr betar gamma) :
    ¬ IsLyapunovStableIn (amrDimlessField betas betar alpha gamma q h1 h2) omegaRegion eqP0 := by
  have _ := hbs
  rcases hinst with hRs | hRr
  · refine not_isLyapunovStableIn_omegaRegion_of_fst_pos_growth ha.le hg.le hq hh1
      (by rw [eqP0_def]) (by rw [eqP0_def]) (by rw [eqP0_def]; exact zero_lt_one) ?_
    have hD := denom_pos ha hg hq hh1
    have : betas * (1 - (eqP0.1 + eqP0.2)) - (alpha + gamma) - (1 - h1) * q - (1 - h2) * eqP0.2 =
        (alpha + gamma + q * (1 - h1)) * (thresholdRs betas alpha gamma q h1 - 1) := by
      simp only [eqP0_def, thresholdRs_def]; field_simp [hD.ne']; ring
    rw [this]; exact mul_pos hD (sub_pos.mpr hRs)
  · intro hstab
    let K : ℝ := (thresholdRr betar gamma - 1) / thresholdRr betar gamma
    let r : ℝ := gamma * (thresholdRr betar gamma - 1)
    have hK : 0 < K := div_pos (sub_pos.mpr hRr) (thresholdRr_pos hbr hg)
    have hr : 0 < r := mul_pos hg (sub_pos.mpr hRr)
    obtain ⟨δ, hδ, hbound⟩ := hstab.2.2 (K / 2) (half_pos hK)
    let y₀ : ℝ := min (δ / 2) (1 / 2); have hy₀ : 0 < y₀ := lt_min (half_pos hδ) (by norm_num)
    let p₀ : ℝ × ℝ := (0, y₀)
    have hp₀_mem : p₀ ∈ omegaRegion := mem_omegaRegion_iff_simplex.mpr
      ⟨le_rfl, hy₀.le, by dsimp [p₀]; linarith [min_le_right (δ / 2) (1 / 2)]⟩
    have hp₀_dist : ‖p₀ - eqP0‖ < δ := by
      rw [eqP0_def]; change max |p₀.1 - 0| |p₀.2 - 0| < δ
      rw [sub_zero, sub_zero, abs_zero, abs_of_pos hy₀, max_eq_right hy₀.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    obtain ⟨z, hz_sol, hz_mem, _⟩ := existsUnique_globalForwardODESol_omegaRegion
      (betas := betas) (betar := betar) (h2 := h2) ha.le hg.le hq hh1 hp₀_mem
    have hx0 : ∀ t ≥ 0, (z t).1 = 0 := fun t ht ↦
      yAxis_isPositivelyInvariant betas betar alpha gamma q h1 h2 z
        ((hz_sol.apply_zero ▸ hz_sol).mono_domain (subset_univ _))
        (by simp [hz_sol.apply_zero, p₀]) t ht
    have hlog := ODE.eq_logistic_of_hasDerivWithinAt (N := fun t ↦ (z t).2) hr hK
      (by simp [hz_sol.apply_zero, p₀, hy₀]) fun t ht ↦
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
          (hz_sol.hasDerivWithinAt ht)).congr_deriv (by
          change (amrDimlessField betas betar alpha gamma q h1 h2 (z t)).2 = _
          rw [amrDimlessField_snd, hx0 t ht]; dsimp [r, K, thresholdRr_def]
          field_simp [hg.ne', hbr.ne', (show betar - gamma ≠ 0 by
            have := hRr; rw [thresholdRr_def, one_lt_div hg] at this; linarith)]; ring)
    have hy_lt : ∀ t ≥ 0, (z t).2 < K / 2 := fun t ht ↦ by
      have hnorm := hbound t ht z ⟨ht, rfl, fun s hs ↦ hz_mem s hs.1,
        fun s hs ↦ (hz_sol.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self⟩
        (by rwa [hz_sol.apply_zero]) t ⟨ht, le_rfl⟩
      exact (le_abs_self _).trans_lt (by simpa [eqP0_def] using (le_max_right _ _).trans_lt hnorm)
    linarith [le_of_tendsto hlog.2.2 (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
      (hy_lt t ht).le)]

private lemma lyapunov_eqP0_dV_le {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbr : 0 < betar) (ha : 0 < alpha) (hg : 0 < gamma)
    (hq : 0 ≤ q) (hh1 : h1 ∈ Icc (0 : ℝ) 1) (hh2 : h2 ∈ Icc (0 : ℝ) 1)
    (hRs : thresholdRs betas alpha gamma q h1 ≤ 1) (hRr : thresholdRr betar gamma ≤ 1)
    {p : ℝ × ℝ} (hp : p ∈ omegaRegion) :
    let K : ℝ := 3 * (1 - h1) * q + 3 * |1 - h2 - betar|
    let A : ℝ := (K ^ 2 / (4 * betar) + 1) / betas
    let c : ℝ := min (1 / (2 * A ^ 2)) betar
    A * (amrDimlessField betas betar alpha gamma q h1 h2 p).1 +
      3 * p.2 ^ 2 * (amrDimlessField betas betar alpha gamma q h1 h2 p).2 ≤
      -c * (A * p.1 + p.2 ^ 3) ^ 2 := by
  intro K A c
  have hA : 0 < A := by positivity
  have hc : 0 < c := lt_min (by positivity) hbr
  have hD := denom_pos ha hg hq hh1.2
  obtain ⟨hx0, hy0, hsum⟩ := mem_omegaRegion_iff_simplex.mp hp
  have hy1 : p.2 ≤ 1 := by linarith
  have hf1_eq : (amrDimlessField betas betar alpha gamma q h1 h2 p).1 =
      (alpha + gamma + q * (1 - h1)) * (thresholdRs betas alpha gamma q h1 - 1) * p.1 -
        betas * p.1 ^ 2 - (betas + 1 - h2) * p.1 * p.2 := by
    have hD' : alpha + gamma + (1 - h1) * q ≠ 0 := by linarith
    simp only [amrDimlessField_fst, thresholdRs_def]; field_simp [hD.ne', hD']; ring
  have hf1_le : (amrDimlessField betas betar alpha gamma q h1 h2 p).1 ≤ -betas * p.1 ^ 2 := by
    have ht1 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hD.le
      (sub_nonpos.mpr hRs)) hx0
    have ht2 : 0 ≤ (betas + 1 - h2) * p.1 * p.2 :=
      mul_nonneg (mul_nonneg (by linarith [hbs.le, hh2.2]) hx0) hy0
    linarith [hf1_eq]
  have hAf1 : A * (amrDimlessField betas betar alpha gamma q h1 h2 p).1 ≤
      -(K ^ 2 / (4 * betar) + 1) * p.1 ^ 2 := by
    calc A * (amrDimlessField betas betar alpha gamma q h1 h2 p).1 ≤ A * (-betas * p.1 ^ 2) :=
          mul_le_mul_of_nonneg_left hf1_le hA.le
      _ = -(K ^ 2 / (4 * betar) + 1) * p.1 ^ 2 := by dsimp [A]; field_simp [hbs.ne']
  have hf2_eq : 3 * p.2 ^ 2 * (amrDimlessField betas betar alpha gamma q h1 h2 p).2 =
      3 * gamma * (thresholdRr betar gamma - 1) * p.2 ^ 3 - 3 * betar * p.2 ^ 4 +
        3 * (1 - h1) * q * p.1 * p.2 ^ 2 + 3 * (1 - h2 - betar) * p.1 * p.2 ^ 3 := by
    simp only [amrDimlessField_snd, thresholdRr_def]; field_simp [hg.ne']; ring
  have hterm1 : 3 * gamma * (thresholdRr betar gamma - 1) * p.2 ^ 3 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hg.le) (sub_nonpos.mpr hRr))
      (pow_nonneg hy0 3)
  have hcross : 3 * (1 - h1) * q * p.1 * p.2 ^ 2 + 3 * (1 - h2 - betar) * p.1 * p.2 ^ 3 ≤
      K * p.1 * p.2 ^ 2 := by
    have hp23 : p.1 * p.2 ^ 3 ≤ p.1 * p.2 ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy0 hy1 (by decide : 2 ≤ 3)) hx0
    have habs : 3 * (1 - h2 - betar) * (p.1 * p.2 ^ 3) ≤
        3 * |1 - h2 - betar| * (p.1 * p.2 ^ 2) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
        (mul_nonneg hx0 (pow_nonneg hy0 3))).trans
        (mul_le_mul_of_nonneg_left hp23 (mul_nonneg (by norm_num) (abs_nonneg _)))
    dsimp [K]; linarith
  have hyoung : K * p.1 * p.2 ^ 2 ≤ (K ^ 2 / (4 * betar)) * p.1 ^ 2 + betar * p.2 ^ 4 := by
    have h4 : 4 * betar * (K * p.1 * p.2 ^ 2) ≤ K ^ 2 * p.1 ^ 2 + 4 * betar ^ 2 * p.2 ^ 4 := by
      linarith [sq_nonneg (K * p.1 - 2 * betar * p.2 ^ 2)]
    convert div_le_div_of_nonneg_right h4 (by linarith : 0 ≤ 4 * betar) using 1 <;>
      field_simp [hbr.ne']
  have hc1 : 2 * c * A ^ 2 ≤ 1 := by
    calc 2 * c * A ^ 2 ≤ 2 * (1 / (2 * A ^ 2)) * A ^ 2 := by gcongr; exact min_le_left _ _
      _ = 1 := by field_simp [hA.ne']
  have hc2 : 2 * c ≤ 2 * betar := by linarith [min_le_right (1 / (2 * A ^ 2)) betar]
  have hy64 : p.2 ^ 6 ≤ p.2 ^ 4 := by
    have hsq1 : p.2 ^ 2 ≤ 1 := by nlinarith
    nlinarith [pow_nonneg hy0 4]
  have hVsq : (A * p.1 + p.2 ^ 3) ^ 2 ≤ 2 * (A * p.1) ^ 2 + 2 * (p.2 ^ 3) ^ 2 := by
    nlinarith [sq_nonneg (A * p.1 - p.2 ^ 3)]
  have hcV : c * (A * p.1 + p.2 ^ 3) ^ 2 ≤ p.1 ^ 2 + 2 * betar * p.2 ^ 4 := by
    calc c * (A * p.1 + p.2 ^ 3) ^ 2 ≤ c * (2 * (A * p.1) ^ 2 + 2 * (p.2 ^ 3) ^ 2) :=
          mul_le_mul_of_nonneg_left hVsq hc.le
      _ = (2 * c * A ^ 2) * p.1 ^ 2 + (2 * c) * p.2 ^ 6 := by ring
      _ ≤ 1 * p.1 ^ 2 + (2 * betar) * p.2 ^ 4 :=
          add_le_add (mul_le_mul_of_nonneg_right hc1 (sq_nonneg _))
            (mul_le_mul hc2 hy64 (pow_nonneg hy0 6) (by linarith))
      _ = p.1 ^ 2 + 2 * betar * p.2 ^ 4 := by ring
  linarith [hAf1, hf2_eq, hterm1, hcross, hyoung, hcV]

private lemma lyapunov_eqP0_omegaRegion_of_le_one {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbr : 0 < betar) (ha : 0 < alpha) (hg : 0 < gamma)
    (hq : 0 ≤ q) (hh1 : h1 ∈ Icc (0 : ℝ) 1) (hh2 : h2 ∈ Icc (0 : ℝ) 1)
    (hRs : thresholdRs betas alpha gamma q h1 ≤ 1) (hRr : thresholdRr betar gamma ≤ 1) :
    IsLocallyAsymptoticallyStableIn (amrDimlessField betas betar alpha gamma q h1 h2)
      omegaRegion eqP0 := by
  let K : ℝ := 3 * (1 - h1) * q + 3 * |1 - h2 - betar|
  let A : ℝ := (K ^ 2 / (4 * betar) + 1) / betas; have hA : 0 < A := by positivity
  let V : ℝ × ℝ → ℝ := fun p ↦ A * p.1 + p.2 ^ 3
  let dV : ℝ × ℝ → ℝ := fun p ↦ A * (amrDimlessField betas betar alpha gamma q h1 h2 p).1 +
    3 * p.2 ^ 2 * (amrDimlessField betas betar alpha gamma q h1 h2 p).2
  let c : ℝ := min (1 / (2 * A ^ 2)) betar; have hc : 0 < c := lt_min (by positivity) hbr
  have hdV_sq : ∀ p ∈ omegaRegion, dV p ≤ -c * V p ^ 2 := fun p hp ↦
    lyapunov_eqP0_dV_le hbs hbr ha hg hq hh1 hh2 hRs hRr hp
  have hV_deriv : ∀ {z : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ},
      HasDerivWithinAt z (amrDimlessField betas betar alpha gamma q h1 h2 (z t)) s t →
      HasDerivWithinAt (fun r ↦ V (z r)) (dV (z t)) s t := fun {z s t} hz ↦ by
    have ht1 : HasDerivWithinAt (fun r ↦ (z r).1)
        (amrDimlessField betas betar alpha gamma q h1 h2 (z t)).1 s t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hz
    have ht2 : HasDerivWithinAt (fun r ↦ (z r).2)
        (amrDimlessField betas betar alpha gamma q h1 h2 (z t)).2 s t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hz
    have hpow : HasDerivWithinAt (fun r ↦ (z r).2 ^ 3)
        (3 * (z t).2 ^ 2 * (amrDimlessField betas betar alpha gamma q h1 h2 (z t)).2) s t :=
      (ht2.pow 3).congr_deriv (by norm_num)
    exact ((ht1.const_mul A).add hpow).congr_deriv rfl
  have hlyap : IsLyapunovStableIn (amrDimlessField betas betar alpha gamma q h1 h2)
      omegaRegion eqP0 := by
    refine ⟨eqP0_mem_omegaRegion, amrDimlessField_eqP0 _ _ _ _ _ _ _, fun ε hε ↦ ?_⟩
    let r : ℝ := min ε 1; have hr : 0 < r := lt_min hε zero_lt_one
    let m : ℝ := min (A * (r / 2)) ((r / 2) ^ 3)
    have hm : 0 < m := lt_min (mul_pos hA (half_pos hr)) (pow_pos (half_pos hr) 3)
    let δ : ℝ := min (m / (2 * (A + 1))) (1 / 2)
    refine ⟨δ, lt_min (by positivity) (by norm_num), fun T hT z hz h0 t ht ↦ ?_⟩
    have hVt_le : V (z t) ≤ V (z 0) := by
      simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
        ((continuousOn_const.mul (continuous_fst.comp_continuousOn hz.continuousOn)).add
          ((continuous_snd.comp_continuousOn hz.continuousOn).pow 3))
        (fun s hs ↦ hV_deriv (hz.hasDerivWithinAt_Ici hs))
        (fun s hs ↦ by
          have := hdV_sq (z s) (hz.mem_domain (Ico_subset_Icc_self hs))
          have := mul_nonneg hc.le (sq_nonneg (V (z s)))
          simpa using (show dV (z s) ≤ 0 by linarith)) ht
    have hp0_mem := mem_omegaRegion_iff_simplex.mp (hz.mem_domain ⟨le_rfl, hT⟩)
    have hz0_norm : max |(z 0).1| |(z 0).2| < δ := by
      rw [eqP0_def] at h0; change max |(z 0).1 - 0| |(z 0).2 - 0| < δ at h0; simpa using h0
    have hz01 : (z 0).1 < δ := (le_abs_self _).trans_lt ((le_max_left _ _).trans_lt hz0_norm)
    have hz02 : (z 0).2 < δ := (le_abs_self _).trans_lt ((le_max_right _ _).trans_lt hz0_norm)
    have hVz0_lt : V (z 0) < m := by
      have : (z 0).2 ≤ 1 := (hz02.trans_le (min_le_right _ _)).le.trans (by norm_num)
      have hy0_cube : (z 0).2 ^ 3 ≤ (z 0).2 := by nlinarith [hp0_mem.2.1, sq_nonneg (z 0).2]
      have ht1 : V (z 0) ≤ (A + 1) * δ := by dsimp [V]; nlinarith [hp0_mem.1, hp0_mem.2.1]
      have ht2 : (A + 1) * δ ≤ m / 2 := by
        calc (A + 1) * δ ≤ (A + 1) * (m / (2 * (A + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
          _ = m / 2 := by field_simp [(by linarith : A + 1 ≠ 0)]
      linarith
    have hVt_lt : V (z t) < m := hVt_le.trans_lt hVz0_lt
    have hmem_t := mem_omegaRegion_iff_simplex.mp (hz.mem_domain ht)
    have hx_lt : (z t).1 < r / 2 := (mul_lt_mul_iff_right₀ hA).mp
      ((by dsimp [V]; linarith [pow_nonneg hmem_t.2.1 3] : A * (z t).1 ≤ V (z t)).trans_lt
        (hVt_lt.trans_le (min_le_left _ _)))
    have hy_lt : (z t).2 < r / 2 := lt_of_pow_lt_pow_left₀ 3 (half_pos hr).le
      ((by dsimp [V]; linarith [mul_nonneg hA.le hmem_t.1] : (z t).2 ^ 3 ≤ V (z t)).trans_lt
        (hVt_lt.trans_le (min_le_right _ _)))
    rw [eqP0_def]; change max |(z t).1 - 0| |(z t).2 - 0| < ε
    rw [sub_zero, sub_zero, abs_of_nonneg hmem_t.1, abs_of_nonneg hmem_t.2.1]
    exact (max_lt hx_lt hy_lt).trans_le ((half_lt_self hr).le.trans (min_le_left _ _))
  refine ⟨hlyap, 1, zero_lt_one, fun z hz _ ↦ ?_⟩
  let W : ℝ → ℝ := fun t ↦ V (z t)
  let B : ℝ → ℝ := fun t ↦ (W 0 + 1) / (1 + (c / 2) * (W 0 + 1) * t)
  have hW_cont : ContinuousOn W (Ici 0) :=
    (continuousOn_const.mul (continuous_fst.comp_continuousOn hz.continuousOn)).add
      ((continuous_snd.comp_continuousOn hz.continuousOn).pow 3)
  have hW0_nn : 0 ≤ W 0 := by
    have hmem0 := mem_omegaRegion_iff_simplex.mp (hz.mem_domain le_rfl)
    dsimp [W, V]; exact add_nonneg (mul_nonneg hA.le hmem0.1) (pow_nonneg hmem0.2.1 3)
  have hB_pos : ∀ t ≥ 0, 0 < 1 + (c / 2) * (W 0 + 1) * t := fun t ht ↦ by positivity
  have hW_lt : ∀ t ≥ 0, W t < B t := strict_barrier_lt_Ici hW_cont
    (continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun t ht ↦ (hB_pos t ht).ne')
    (by simp [B]) (fun t ht ↦ hV_deriv (hz.hasDerivWithinAt ht))
    (g' := fun t ↦ -(c / 2) * B t ^ 2)
    (fun t ht ↦ by
      have hd_den : HasDerivAt (fun x ↦ 1 + (c / 2) * (W 0 + 1) * x)
          ((c / 2) * (W 0 + 1)) t :=
        (((hasDerivAt_id' t).const_mul ((c / 2) * (W 0 + 1))).const_add 1).congr_deriv (mul_one _)
      exact (((hasDerivAt_const t (W 0 + 1)).div hd_den (hB_pos t ht).ne').congr_deriv (by
        dsimp [B]; field_simp [(hB_pos t ht).ne']; ring)).hasDerivWithinAt)
    (fun t ht heq ↦ by
      have hBts : 0 < B t := div_pos (by linarith) (hB_pos t ht)
      have hdz := hdV_sq (z t) (hz.mem_domain ht); dsimp [W] at heq; rw [heq] at hdz
      nlinarith [sq_pos_of_pos hBts])
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    change Tendsto (fun t ↦ (W 0 + 1) / (1 + (c / 2) * (W 0 + 1) * id t)) atTop (𝓝 0)
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop (by positivity)))
  have hW_lim : Tendsto W atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hB_lim
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ by
      have hmt := mem_omegaRegion_iff_simplex.mp (hz.mem_domain ht)
      dsimp [W, V]; exact add_nonneg (mul_nonneg hA.le hmt.1) (pow_nonneg hmt.2.1 3))
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hW_lt t ht).le)
  have hx_lim : Tendsto (fun t ↦ (z t).1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using hW_lim.div_const A)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
        (mem_omegaRegion_iff_simplex.mp (hz.mem_domain ht)).1)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ by
        have := (mem_omegaRegion_iff_simplex.mp (hz.mem_domain ht)).2.1
        rw [le_div_iff₀ hA, mul_comm]; dsimp [W, V]; linarith [pow_nonneg this 3])
  have hy_lim : Tendsto (fun t ↦ (z t).2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hW_lim) (ε ^ 3) (pow_pos hε 3)
    refine ⟨max N 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right N 0).trans ht
    have hmem := mem_omegaRegion_iff_simplex.mp (hz.mem_domain ht0)
    have hW_lt_eps : W t < ε ^ 3 := by
      have := hN t ((le_max_left N 0).trans ht)
      rw [Real.dist_eq, sub_zero] at this; exact (abs_lt.mp this).2
    have hy3 : (z t).2 ^ 3 < ε ^ 3 := (by dsimp [W, V]; linarith [mul_nonneg hA.le hmem.1] :
      (z t).2 ^ 3 ≤ W t).trans_lt hW_lt_eps
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hmem.2.1]
    exact lt_of_pow_lt_pow_left₀ 3 hε.le hy3
  rw [eqP0_def]; exact hx_lim.prodMk_nhds hy_lim

/-- Sharp relative asymptotic stability of $\mathbf{P}_0 = (0, 0)$ in `omegaRegion`:
`IsLocallyAsymptoticallyStableIn (amrDimlessField ...) omegaRegion eqP0` iff
$R_s \le 1$ and $R_r \le 1$. -/
theorem isLocallyAsymptoticallyStableIn_omegaRegion_eqP0_iff
    {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbr : 0 < betar) (ha : 0 < alpha) (hg : 0 < gamma)
    (hq : 0 < q) (hh1 : h1 ∈ Icc (0 : ℝ) 1) (hh2 : h2 ∈ Icc (0 : ℝ) 1) :
    IsLocallyAsymptoticallyStableIn (amrDimlessField betas betar alpha gamma q h1 h2)
        omegaRegion eqP0 ↔
      thresholdRs betas alpha gamma q h1 ≤ 1 ∧ thresholdRr betar gamma ≤ 1 := by
  refine ⟨fun hlas ↦ ?_, fun ⟨hRs, hRr⟩ ↦
    lyapunov_eqP0_omegaRegion_of_le_one hbs hbr ha hg hq.le hh1 hh2 hRs hRr⟩
  by_contra hnot; push Not at hnot
  rcases le_or_gt (thresholdRs betas alpha gamma q h1) 1 with hRs | hRs
  · exact not_isLyapunovStableIn_omegaRegion_eqP0 hbs hbr ha hg hq.le hh1.2
      (Or.inr (hnot hRs)) hlas.1
  · exact not_isLyapunovStableIn_omegaRegion_eqP0 hbs hbr ha hg hq.le hh1.2
      (Or.inl hRs) hlas.1

/-- Counterexample showing that at the boundary $R_r = 1$ with $R_s < 1$, $\mathbf{P}_0$ is
locally asymptotically stable relative to `omegaRegion` while failing ambient local asymptotic
stability on $\mathbb{R}^2$. -/
theorem theorem3_part1_omegaRegion_counterexample :
    let betaS : ℝ := 1; let betaR : ℝ := 1; let alphaBar : ℝ := 2; let Lambda : ℝ := 1
    let gammaBar : ℝ := 1; let qBar : ℝ := 1; let a : ℝ := 1; let K : ℝ := 1
    let h1 : ℝ := 1 / 2; let h2 : ℝ := 1 / 2
    let betas := dimlessBetaS betaS a K; let betar := dimlessBetaR betaR a K
    let alpha := dimlessAlpha alphaBar Lambda a K; let gamma := dimlessGamma gammaBar a K
    let q := dimlessQ qBar Lambda a K
    0 < betaS ∧ 0 < betaR ∧ betaR ≤ betaS ∧ 0 < alphaBar ∧ 0 < Lambda ∧ 0 < gammaBar ∧
      0 < qBar ∧ 0 < a ∧ 0 < K ∧ h1 ∈ Icc (0 : ℝ) 1 ∧ h2 ∈ Icc (0 : ℝ) 1 ∧
      thresholdRs betas alpha gamma q h1 < 1 ∧ thresholdRr betar gamma = 1 ∧
      IsLocallyAsymptoticallyStableIn (amrDimlessField betas betar alpha gamma q h1 h2)
        omegaRegion eqP0 ∧
      ¬ ODE.IsLocallyAsymptoticallyStable (amrDimlessField betas betar alpha gamma q h1 h2)
        eqP0 := by
  intro betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 betas betar alpha gamma q
  have hval : betas = 1 ∧ betar = 1 ∧ alpha = 2 ∧ gamma = 1 ∧ q = 1 := by
    simp only [betas, betar, alpha, gamma, q, dimlessBetaS_def, dimlessBetaR_def,
      dimlessAlpha_def, dimlessGamma_def, dimlessQ_def, betaS, betaR, alphaBar, Lambda,
      gammaBar, qBar, a, K]
    norm_num
  rcases hval with ⟨hbs, hbr, hal, hga, hq⟩
  have hRs : thresholdRs betas alpha gamma q h1 = 2 / 7 := by
    rw [hbs, hal, hga, hq]; norm_num [thresholdRs_def, h1]
  have hRr : thresholdRr betar gamma = 1 := by rw [hbr, hga]; norm_num [thresholdRr_def]
  have hh1 : h1 ∈ Icc (0 : ℝ) 1 := ⟨by norm_num [h1], by norm_num [h1]⟩
  have hh2 : h2 ∈ Icc (0 : ℝ) 1 := ⟨by norm_num [h2], by norm_num [h2]⟩
  refine ⟨by norm_num [betaS], by norm_num [betaR], by norm_num [betaS, betaR],
    by norm_num [alphaBar], by norm_num [Lambda], by norm_num [gammaBar], by norm_num [qBar],
    by norm_num [a], by norm_num [K], hh1, hh2, by rw [hRs]; norm_num, hRr, ?_, ?_⟩
  · rw [isLocallyAsymptoticallyStableIn_omegaRegion_eqP0_iff (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) hh1 hh2]
    exact ⟨by rw [hRs]; norm_num, hRr.le⟩
  · rw [isLocallyAsymptoticallyStable_eqP0_iff (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) hh1 hh2]
    intro ⟨_, hlt⟩; linarith

private lemma eqP1_jac_zero_zero_eq {betas betar alpha gamma q h1 h2 : ℝ}
    (hbr : 0 < betar) (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 ≤ q) (hh1 : h1 ≤ 1) :
    amrJacobian betas betar alpha gamma q h1 h2 (eqP1 betar gamma) 0 0 =
      (alpha + gamma + q * (1 - h1)) *
        ((thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2 -
          thresholdRr betar gamma * (1 + thresholdHs alpha gamma q h1 h2)) /
          thresholdRr betar gamma) := by
  rw [amrJacobian_eqP1 hbr ha hg hq hh1]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte]
  have hRr := (thresholdRr_pos hbr hg).ne'; field_simp [hRr]; ring

/-- Ambient local asymptotic stability of $\mathbf{P}_1$ in $\mathbb{R}^2$ when $R_r > 1$ and
$(R_s + h_s) / (1 + h_s) < R_r$. -/
theorem isLocallyAsymptoticallyStable_eqP1 {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbr : 0 < betar) (ha : 0 < alpha) (hg : 0 < gamma)
    (hq : 0 ≤ q) (hh1 : h1 ∈ Icc (0 : ℝ) 1) (hh2 : h2 ∈ Icc (0 : ℝ) 1)
    (hRr : 1 < thresholdRr betar gamma)
    (hcond : (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) /
      (1 + thresholdHs alpha gamma q h1 h2) < thresholdRr betar gamma) :
    ODE.IsLocallyAsymptoticallyStable (amrDimlessField betas betar alpha gamma q h1 h2)
      (eqP1 betar gamma) := by
  have _ := hbs
  have hD := denom_pos ha hg hq hh1.2
  have hhs := thresholdHs_nonneg ha hg hq hh1.2 hh2.2
  have hRr_pos := thresholdRr_pos hbr hg
  have h00 : amrJacobian betas betar alpha gamma q h1 h2 (eqP1 betar gamma) 0 0 < 0 := by
    rw [eqP1_jac_zero_zero_eq hbr ha hg hq hh1.2]
    have hlt := (div_lt_iff₀ (by linarith : 0 < 1 + thresholdHs alpha gamma q h1 h2)).mp hcond
    exact mul_neg_of_pos_of_neg hD (div_neg_of_neg_of_pos (by linarith) hRr_pos)
  have h11 : amrJacobian betas betar alpha gamma q h1 h2 (eqP1 betar gamma) 1 1 < 0 := by
    rw [amrJacobian_eqP1 hbr ha hg hq hh1.2]; simp only [Matrix.of_apply, Fin.isValue]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hg) (sub_pos.mpr hRr)
  have h01 : amrJacobian betas betar alpha gamma q h1 h2 (eqP1 betar gamma) 0 1 = 0 := by
    rw [amrJacobian_eqP1 hbr ha hg hq hh1.2]; simp
  refine ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (amrDimlessField_eqP1 _ _ _ _ _ hbr.ne' hg.ne')
    (hasFDerivAt_amrDimlessField _ _ _ _ _ _ _ (eqP1 betar gamma)) ?_ ?_
  · rw [Matrix.trace_fin_two]; linarith
  · rw [Matrix.det_fin_two, h01, zero_mul, sub_zero]; exact mul_pos_of_neg_of_neg h00 h11

/-- Relative local asymptotic stability of $\mathbf{P}_1$ in `omegaRegion`. -/
theorem isLocallyAsymptoticallyStableIn_omegaRegion_eqP1
    {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbr : 0 < betar) (ha : 0 < alpha) (hg : 0 < gamma)
    (hq : 0 ≤ q) (hh1 : h1 ∈ Icc (0 : ℝ) 1) (hh2 : h2 ∈ Icc (0 : ℝ) 1)
    (hRr : 1 < thresholdRr betar gamma)
    (hcond : (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) /
      (1 + thresholdHs alpha gamma q h1 h2) < thresholdRr betar gamma) :
    IsLocallyAsymptoticallyStableIn (amrDimlessField betas betar alpha gamma q h1 h2)
      omegaRegion (eqP1 betar gamma) :=
  isLocallyAsymptoticallyStableIn_of_isLocallyAsymptoticallyStable
    (isLocallyAsymptoticallyStable_eqP1 hbs hbr ha hg hq hh1 hh2 hRr hcond)
    ((eqP1_mem_omegaRegion_and_snd_pos_iff hbr hg).mpr hRr).1

/-- Ambient saddle instability of $\mathbf{P}_1$ in $\mathbb{R}^2$ when $1 < R_r < (R_s + h_s) /
(1 + h_s)$. -/
theorem not_isLyapunovStable_eqP1 {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbr : 0 < betar) (ha : 0 < alpha) (hg : 0 < gamma)
    (hq : 0 ≤ q) (hh1 : h1 ∈ Icc (0 : ℝ) 1) (hh2 : h2 ∈ Icc (0 : ℝ) 1)
    (hRr : 1 < thresholdRr betar gamma)
    (hcond : thresholdRr betar gamma <
      (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) /
        (1 + thresholdHs alpha gamma q h1 h2)) :
    ¬ ODE.IsLyapunovStable (amrDimlessField betas betar alpha gamma q h1 h2)
        (eqP1 betar gamma) := by
  have _ := hbs; have hD := denom_pos ha hg hq hh1.2
  have hhs := thresholdHs_nonneg ha hg hq hh1.2 hh2.2
  have hRr_pos := thresholdRr_pos hbr hg
  have h00 : 0 < amrJacobian betas betar alpha gamma q h1 h2 (eqP1 betar gamma) 0 0 := by
    rw [eqP1_jac_zero_zero_eq hbr ha hg hq hh1.2]
    have hlt := (lt_div_iff₀ (by linarith : 0 < 1 + thresholdHs alpha gamma q h1 h2)).mp hcond
    exact mul_pos hD (div_pos (by linarith) hRr_pos)
  have h11 : amrJacobian betas betar alpha gamma q h1 h2 (eqP1 betar gamma) 1 1 < 0 := by
    rw [amrJacobian_eqP1 hbr ha hg hq hh1.2]; simp only [Matrix.of_apply, Fin.isValue]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hg) (sub_pos.mpr hRr)
  have h01 : amrJacobian betas betar alpha gamma q h1 h2 (eqP1 betar gamma) 0 1 = 0 := by
    rw [amrJacobian_eqP1 hbr ha hg hq hh1.2]; simp
  refine ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    (amrDimlessField_eqP1 _ _ _ _ _ hbr.ne' hg.ne')
    ((contDiff_amrDimlessField betas betar alpha gamma q h1 h2).contDiffAt.of_le le_top)
    (hasFDerivAt_amrDimlessField _ _ _ _ _ _ _ (eqP1 betar gamma)) ?_
  rw [Matrix.det_fin_two, h01, zero_mul, sub_zero]; exact mul_neg_of_pos_of_neg h00 h11

/-- Relative saddle instability of $\mathbf{P}_1$ in `omegaRegion` when $1 < R_r < (R_s + h_s) /
(1 + h_s)$. -/
theorem not_isLyapunovStableIn_omegaRegion_eqP1 {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbr : 0 < betar) (ha : 0 < alpha) (hg : 0 < gamma)
    (hq : 0 ≤ q) (hh1 : h1 ∈ Icc (0 : ℝ) 1) (hh2 : h2 ∈ Icc (0 : ℝ) 1)
    (hRr : 1 < thresholdRr betar gamma)
    (hcond : thresholdRr betar gamma <
      (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) /
        (1 + thresholdHs alpha gamma q h1 h2)) :
    ¬ IsLyapunovStableIn (amrDimlessField betas betar alpha gamma q h1 h2)
      omegaRegion (eqP1 betar gamma) := by
  have _ := hbs; have hD := denom_pos ha hg hq hh1.2
  have hhs := thresholdHs_nonneg ha hg hq hh1.2 hh2.2
  have hRr_pos := thresholdRr_pos hbr hg
  have hp1_snd0 : 0 ≤ (eqP1 betar gamma).2 :=
    ((eqP1_mem_omegaRegion_and_snd_pos_iff hbr hg).mpr hRr).2.le
  have hp1_snd1 : (eqP1 betar gamma).2 < 1 := by
    rw [eqP1_snd, div_lt_one hRr_pos]; linarith
  refine not_isLyapunovStableIn_omegaRegion_of_fst_pos_growth ha.le hg.le hq hh1.2
    (eqP1_fst _ _) hp1_snd0 hp1_snd1 ?_
  have heq : betas * (1 - ((eqP1 betar gamma).1 + (eqP1 betar gamma).2)) - (alpha + gamma) -
      (1 - h1) * q - (1 - h2) * (eqP1 betar gamma).2 =
      amrJacobian betas betar alpha gamma q h1 h2 (eqP1 betar gamma) 0 0 := by
    simp only [amrJacobian_zero_zero, eqP1_fst]; ring
  rw [heq, eqP1_jac_zero_zero_eq hbr ha hg hq hh1.2]
  have hlt := (lt_div_iff₀ (by linarith : 0 < 1 + thresholdHs alpha gamma q h1 h2)).mp hcond
  exact mul_pos hD (div_pos (by linarith) hRr_pos)

/-- Ambient local asymptotic stability of $\mathbf{P}^*$ in $\mathbb{R}^2$ under Case 1 hypotheses
and $R_r < (R_s + h_s) / (h_s + 1)$. -/
theorem isLocallyAsymptoticallyStable_eqPStar {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbr : 0 < betar) (hbeta : betar ≤ betas)
    (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 < q)
    (hh1₁ : h1 < 1) (hh2₁ : h2 < 1)
    (hRs : 1 < thresholdRs betas alpha gamma q h1)
    (hRr : thresholdRr betar gamma <
      (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) /
        (thresholdHs alpha gamma q h1 h2 + 1)) :
    ODE.IsLocallyAsymptoticallyStable (amrDimlessField betas betar alpha gamma q h1 h2)
      (eqPStar betas betar alpha gamma q h1 h2) := by
  have hhs := thresholdHs_pos ha hg hq.le hh1₁.le hh2₁
  have hcond : thresholdRr betar gamma * (thresholdHs alpha gamma q h1 h2 + 1) <
      thresholdHs alpha gamma q h1 h2 + thresholdRs betas alpha gamma q h1 := by
    have := (lt_div_iff₀ (by linarith : 0 < thresholdHs alpha gamma q h1 h2 + 1)).mp hRr; linarith
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (eqPStar_isEquilibrium_case1 hbs hbeta ha hg hq hh1₁ hh2₁ hRs hcond).1
    (hasFDerivAt_amrDimlessField _ _ _ _ _ _ _ _)
    (trace_amrJacobian_eqPStar_neg hbs hbr hbeta ha hg hq hh1₁ hh2₁ hRs hcond)
    (det_amrJacobian_eqPStar_pos hbs hbeta ha hg hq hh1₁ hh2₁ hRs hcond)

/-- Relative local asymptotic stability of $\mathbf{P}^*$ in `omegaRegion`. -/
theorem isLocallyAsymptoticallyStableIn_omegaRegion_eqPStar
    {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbr : 0 < betar) (hbeta : betar ≤ betas)
    (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 < q)
    (hh1₁ : h1 < 1) (hh2₁ : h2 < 1)
    (hRs : 1 < thresholdRs betas alpha gamma q h1)
    (hRr : thresholdRr betar gamma <
      (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) /
        (thresholdHs alpha gamma q h1 h2 + 1)) :
    IsLocallyAsymptoticallyStableIn (amrDimlessField betas betar alpha gamma q h1 h2)
      omegaRegion (eqPStar betas betar alpha gamma q h1 h2) := by
  have hhs := thresholdHs_pos ha hg hq.le hh1₁.le hh2₁
  have hcond : thresholdRr betar gamma * (thresholdHs alpha gamma q h1 h2 + 1) <
      thresholdHs alpha gamma q h1 h2 + thresholdRs betas alpha gamma q h1 := by
    have := (lt_div_iff₀ (by linarith : 0 < thresholdHs alpha gamma q h1 h2 + 1)).mp hRr; linarith
  exact isLocallyAsymptoticallyStableIn_of_isLocallyAsymptoticallyStable
    (isLocallyAsymptoticallyStable_eqPStar hbs hbr hbeta ha hg hq hh1₁ hh2₁ hRs hRr)
    (eqPStar_isEquilibrium_case1 hbs hbeta ha hg hq hh1₁ hh2₁ hRs hcond).2.1

end StabilityTheorems

end Papers.arxiv_2302_02280

end
