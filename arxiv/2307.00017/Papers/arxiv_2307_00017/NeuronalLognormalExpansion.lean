module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurycy Chwiłka, Jan Karbowski, "Explicit
   mutual information for simple networks and neurons with lognormal activities",
   arXiv:2307.00017 (v2), https://arxiv.org/abs/2307.00017, DOI:
   https://doi.org/10.1103/PhysRevE.109.014117. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2307_00017.NeuronalGaussian
public import Papers.arxiv_2307_00017.NeuronalLognormal

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Information Transfer for Neurons: Weak-Correlation Lognormal Expansion (Section IV.A)

This module formalizes the weak presynaptic correlation `O(γ^2)` Taylor expansions and
compiled-source discrepancy disproofs in Section IV.A of Chwiłka and Karbowski
(`arXiv:2307.00017v2`,
Eqs. (29)–(33)):

- Wilkinson-approximated lognormal mutual information `neuronalLognormalMI`, its equivalence with
  `lognormalMutualInfo` via the Schur complement, and its independence from the log-means
  `μ_f, μ_w`.
- Weak-correlation `O(γ^2)` expansions for `wilkinsonLogVarY` (repaired Eq. (29)),
  `wilkinsonLogCovYf` (Eq. (30)), `Cov_{Yf}^T Σ_f⁻¹ Cov_{Yf}` (repaired Eq. (31)), and
  `neuronalLognormalMI` with `repairedNeuronalG` (repaired Eqs. (32)–(33)).
- Exact `γ = 0` evaluation `neuronalLognormalMI_zero_eq` and compiled-source discrepancy disproofs
  `erratum_eq29_deriv_ne`, `erratum_eq31_deriv_ne`, and `erratum_eq33_g_ne` (Erratum #4).

All proofs use standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2307_00017

/-! ### 0. Quadratic-error `O(h^2)` calculus toolkit -/

section QuadErrToolkit

private lemma const_isBigO_one (c : ℝ) :
    (fun _ : ℝ ↦ c) =O[nhds 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
  Asymptotics.IsBigO.of_bound |c| (Eventually.of_forall fun _ ↦ by simp)

private lemma isQuadErr_const (c : ℝ) :
    (fun γ : ℝ ↦ c - (c + 0 * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2) := by
  simp [Asymptotics.isBigO_zero]

private lemma isQuadErr_add {f g : ℝ → ℝ} {a₀ a₁ b₀ b₁ : ℝ}
    (hf : (fun γ ↦ f γ - (a₀ + a₁ * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2))
    (hg : (fun γ ↦ g γ - (b₀ + b₁ * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2)) :
    (fun γ ↦ (f γ + g γ) - ((a₀ + b₀) + (a₁ + b₁) * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2) := by
  have h : (fun γ ↦ (f γ + g γ) - ((a₀ + b₀) + (a₁ + b₁) * γ)) =
      fun γ ↦ (f γ - (a₀ + a₁ * γ)) + (g γ - (b₀ + b₁ * γ)) := funext fun γ ↦ by ring
  rw [h]
  exact hf.add hg

private lemma isQuadErr_sub {f g : ℝ → ℝ} {a₀ a₁ b₀ b₁ : ℝ}
    (hf : (fun γ ↦ f γ - (a₀ + a₁ * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2))
    (hg : (fun γ ↦ g γ - (b₀ + b₁ * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2)) :
    (fun γ ↦ (f γ - g γ) - ((a₀ - b₀) + (a₁ - b₁) * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2) := by
  have h : (fun γ ↦ (f γ - g γ) - ((a₀ - b₀) + (a₁ - b₁) * γ)) =
      fun γ ↦ (f γ - (a₀ + a₁ * γ)) - (g γ - (b₀ + b₁ * γ)) := funext fun γ ↦ by ring
  rw [h]
  exact hf.sub hg

private lemma isQuadErr_const_mul {f : ℝ → ℝ} {a₀ a₁ : ℝ} (c : ℝ)
    (hf : (fun γ ↦ f γ - (a₀ + a₁ * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2)) :
    (fun γ ↦ c * f γ - (c * a₀ + c * a₁ * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2) := by
  have h : (fun γ ↦ c * f γ - (c * a₀ + c * a₁ * γ)) =
      fun γ ↦ c * (f γ - (a₀ + a₁ * γ)) := funext fun γ ↦ by ring
  rw [h]
  exact hf.const_mul_left c

private lemma isQuadErr_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a₀ a₁ : ι → ℝ)
    (hf : ∀ i ∈ s, (fun γ ↦ f i γ - (a₀ i + a₁ i * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2)) :
    (fun γ ↦ (∑ i ∈ s, f i γ) - ((∑ i ∈ s, a₀ i) + (∑ i ∈ s, a₁ i) * γ)) =O[nhds 0]
      (fun γ ↦ γ ^ 2) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact isQuadErr_const 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact isQuadErr_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma id_isBigO_one : (fun γ : ℝ ↦ γ) =O[nhds 0] (fun _ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with γ hγ
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hγ
  simp [hγ.le]

private lemma isQuadErr_isBigO_one {f : ℝ → ℝ} {a₀ a₁ : ℝ}
    (hf : (fun γ ↦ f γ - (a₀ + a₁ * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2)) :
    f =O[nhds 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hpow : (fun γ : ℝ ↦ γ ^ 2) =O[nhds 0] (fun _ ↦ (1 : ℝ)) := by
    simpa [sq] using id_isBigO_one.mul id_isBigO_one
  have hlin : (fun γ : ℝ ↦ a₀ + a₁ * γ) =O[nhds 0] (fun _ ↦ (1 : ℝ)) :=
    (const_isBigO_one a₀).add (id_isBigO_one.const_mul_left a₁)
  have hsum : (fun γ ↦ (f γ - (a₀ + a₁ * γ)) + (a₀ + a₁ * γ)) =O[nhds 0] (fun _ ↦ (1 : ℝ)) :=
    (hf.trans hpow).add hlin
  simpa using hsum

private lemma isQuadErr_sub_const_isBigO_id {f : ℝ → ℝ} {a₀ a₁ : ℝ}
    (hf : (fun γ ↦ f γ - (a₀ + a₁ * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2)) :
    (fun γ ↦ f γ - a₀) =O[nhds 0] (fun γ ↦ γ) := by
  have hpow : (fun γ : ℝ ↦ γ ^ 2) =O[nhds 0] (fun γ ↦ γ) := by
    simpa [sq] using id_isBigO_one.mul (Asymptotics.isBigO_refl _ _)
  have hlin : (fun γ : ℝ ↦ a₁ * γ) =O[nhds 0] (fun γ ↦ γ) :=
    (Asymptotics.isBigO_refl _ _).const_mul_left a₁
  have heq : (fun γ ↦ f γ - a₀) = fun γ ↦ (f γ - (a₀ + a₁ * γ)) + a₁ * γ :=
    funext fun γ ↦ by ring
  rw [heq]
  exact (hf.trans hpow).add hlin

private lemma isQuadErr_tendsto {f : ℝ → ℝ} {a₀ a₁ : ℝ}
    (hf : (fun γ ↦ f γ - (a₀ + a₁ * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2)) :
    Tendsto f (nhds 0) (nhds a₀) := by
  have h0 : Tendsto (fun γ ↦ f γ - a₀) (nhds 0) (nhds 0) :=
    (isQuadErr_sub_const_isBigO_id hf).trans_tendsto tendsto_id
  simpa using h0.add_const a₀

private lemma isQuadErr_mul {f g : ℝ → ℝ} {a₀ a₁ b₀ b₁ : ℝ}
    (hf : (fun γ ↦ f γ - (a₀ + a₁ * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2))
    (hg : (fun γ ↦ g γ - (b₀ + b₁ * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2)) :
    (fun γ ↦ f γ * g γ - (a₀ * b₀ + (a₀ * b₁ + a₁ * b₀) * γ)) =O[nhds 0]
      (fun γ ↦ γ ^ 2) := by
  have hg1 : g =O[nhds 0] (fun _ ↦ (1 : ℝ)) := isQuadErr_isBigO_one hg
  have hlin1 : (fun γ : ℝ ↦ a₀ + a₁ * γ) =O[nhds 0] (fun _ ↦ (1 : ℝ)) :=
    (const_isBigO_one a₀).add (id_isBigO_one.const_mul_left a₁)
  have h1 : (fun γ ↦ (f γ - (a₀ + a₁ * γ)) * g γ) =O[nhds 0] (fun γ ↦ γ ^ 2) := by
    simpa using hf.mul hg1
  have h2 : (fun γ ↦ (a₀ + a₁ * γ) * (g γ - (b₀ + b₁ * γ))) =O[nhds 0] (fun γ ↦ γ ^ 2) := by
    simpa using hlin1.mul hg
  have h3 : (fun γ ↦ a₁ * b₁ * γ ^ 2) =O[nhds 0] (fun γ ↦ γ ^ 2) :=
    (Asymptotics.isBigO_refl _ _).const_mul_left (a₁ * b₁)
  have heq : (fun γ ↦ f γ * g γ - (a₀ * b₀ + (a₀ * b₁ + a₁ * b₀) * γ)) =
      fun γ ↦ (f γ - (a₀ + a₁ * γ)) * g γ + (a₀ + a₁ * γ) * (g γ - (b₀ + b₁ * γ)) +
        a₁ * b₁ * γ ^ 2 := funext fun γ ↦ by ring
  rw [heq]
  exact (h1.add h2).add h3

private lemma isQuadErr_inv {d : ℝ → ℝ} {d₀ d₁ : ℝ} (hd₀ : d₀ ≠ 0)
    (hd : (fun γ ↦ d γ - (d₀ + d₁ * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2)) :
    (fun γ ↦ (d γ)⁻¹ - (d₀⁻¹ + (-(d₁ / d₀ ^ 2)) * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2) := by
  have htend : Tendsto (fun γ ↦ d₀ ^ 2 * d γ) (nhds 0) (nhds (d₀ ^ 3)) := by
    have h := (isQuadErr_tendsto hd).const_mul (d₀ ^ 2)
    rwa [show d₀ ^ 2 * d₀ = d₀ ^ 3 by ring] at h
  have hden_ne : ∀ᶠ γ in nhds 0, d₀ ^ 2 * d γ ≠ 0 :=
    htend.eventually_ne (pow_ne_zero 3 hd₀)
  have hinv_bd : (fun γ ↦ (d₀ ^ 2 * d γ)⁻¹) =O[nhds 0] (fun _ ↦ (1 : ℝ)) := by
    have htinv : Tendsto (fun γ ↦ (d₀ ^ 2 * d γ)⁻¹) (nhds 0) (nhds ((d₀ ^ 3)⁻¹)) :=
      htend.inv₀ (pow_ne_zero 3 hd₀)
    exact htinv.isBigO_one ℝ
  have hrem1 : (fun γ ↦ -d₀ * (d γ - (d₀ + d₁ * γ))) =O[nhds 0] (fun γ ↦ γ ^ 2) :=
    hd.const_mul_left (-d₀)
  have hrem2 : (fun γ ↦ d₁ * γ * (d γ - d₀)) =O[nhds 0] (fun γ ↦ γ ^ 2) := by
    have hγ : (fun γ : ℝ ↦ d₁ * γ) =O[nhds 0] (fun γ ↦ γ) :=
      (Asymptotics.isBigO_refl _ _).const_mul_left d₁
    simpa [sq] using hγ.mul (isQuadErr_sub_const_isBigO_id hd)
  have hnum : (fun γ ↦ -d₀ * (d γ - (d₀ + d₁ * γ)) + d₁ * γ * (d γ - d₀)) =O[nhds 0]
      (fun γ ↦ γ ^ 2) := hrem1.add hrem2
  have hprod : (fun γ ↦ (-d₀ * (d γ - (d₀ + d₁ * γ)) + d₁ * γ * (d γ - d₀)) *
      (d₀ ^ 2 * d γ)⁻¹) =O[nhds 0] (fun γ ↦ γ ^ 2) := by
    simpa using hnum.mul hinv_bd
  refine hprod.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hden_ne] with γ hγ
  have hd_ne : d γ ≠ 0 := right_ne_zero_of_mul hγ
  field_simp [hd₀, hd_ne]
  ring

private lemma isQuadErr_div {f d : ℝ → ℝ} {a₀ a₁ d₀ d₁ : ℝ} (hd₀ : d₀ ≠ 0)
    (hf : (fun γ ↦ f γ - (a₀ + a₁ * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2))
    (hd : (fun γ ↦ d γ - (d₀ + d₁ * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2)) :
    (fun γ ↦ f γ / d γ - (a₀ / d₀ + ((a₁ * d₀ - a₀ * d₁) / d₀ ^ 2) * γ)) =O[nhds 0]
      (fun γ ↦ γ ^ 2) := by
  have hmul := isQuadErr_mul hf (isQuadErr_inv hd₀ hd)
  have hc0 : a₀ * d₀⁻¹ = a₀ / d₀ := (div_eq_mul_inv a₀ d₀).symm
  have hc1 : a₀ * -(d₁ / d₀ ^ 2) + a₁ * d₀⁻¹ = (a₁ * d₀ - a₀ * d₁) / d₀ ^ 2 := by
    field_simp [hd₀]; ring
  have heq : (fun γ ↦ f γ / d γ - (a₀ / d₀ + ((a₁ * d₀ - a₀ * d₁) / d₀ ^ 2) * γ)) =
      fun γ ↦ f γ * (d γ)⁻¹ - (a₀ * d₀⁻¹ + (a₀ * -(d₁ / d₀ ^ 2) + a₁ * d₀⁻¹) * γ) :=
    funext fun γ ↦ by rw [div_eq_mul_inv, hc0, hc1]
  rw [heq]
  exact hmul

private lemma log_one_add_sub_isBigO_sq :
    (fun y : ℝ ↦ Real.log (1 + y) - y) =O[nhds 0] (fun y ↦ y ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
  have hy_lo : (1 : ℝ) / 2 ≤ 1 + y := by linarith [(abs_lt.mp hy).1]
  have hy_pos : 0 < 1 + y := by linarith
  have hup : Real.log (1 + y) ≤ y := by linarith [Real.log_le_sub_one_of_pos hy_pos]
  have hlo_aux : Real.log ((1 + y)⁻¹) ≤ (1 + y)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hy_pos)
  rw [Real.log_inv] at hlo_aux
  have hdiff : y - Real.log (1 + y) ≤ 2 * y ^ 2 := by
    have h1 : y - Real.log (1 + y) ≤ y + ((1 + y)⁻¹ - 1) := by linarith
    have h2 : y + ((1 + y)⁻¹ - 1) = y ^ 2 / (1 + y) := by
      field_simp [hy_pos.ne']
      ring
    have h3 : y ^ 2 / (1 + y) ≤ 2 * y ^ 2 := by
      rw [div_le_iff₀ hy_pos]
      nlinarith [sq_nonneg y]
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith),
    abs_of_nonneg (sq_nonneg y)]
  exact hdiff

private lemma isQuadErr_log {v : ℝ → ℝ} {v₀ v₁ : ℝ} (hv₀ : 0 < v₀)
    (hv : (fun γ ↦ v γ - (v₀ + v₁ * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2)) :
    (fun γ ↦ Real.log (v γ) - (Real.log v₀ + (v₁ / v₀) * γ)) =O[nhds 0]
      (fun γ ↦ γ ^ 2) := by
  let h : ℝ → ℝ := fun γ ↦ (v γ - v₀) / v₀
  have hh_lim : Tendsto h (nhds 0) (nhds 0) := by
    have ht := ((isQuadErr_tendsto hv).sub_const v₀).div_const v₀
    rwa [sub_self, zero_div] at ht
  have hh_O : h =O[nhds 0] (fun γ ↦ γ) :=
    ((isQuadErr_sub_const_isBigO_id hv).const_mul_left v₀⁻¹).congr
      (fun γ ↦ by dsimp [h]; ring) (fun _ ↦ rfl)
  have hcomp : (fun γ ↦ Real.log (1 + h γ) - h γ) =O[nhds 0] (fun γ ↦ (h γ) ^ 2) :=
    log_one_add_sub_isBigO_sq.comp_tendsto hh_lim
  have hh2 : (fun γ ↦ (h γ) ^ 2) =O[nhds 0] (fun γ ↦ γ ^ 2) := by
    simpa [sq] using hh_O.mul hh_O
  have h1 : (fun γ ↦ Real.log (1 + h γ) - h γ) =O[nhds 0] (fun γ ↦ γ ^ 2) := hcomp.trans hh2
  have h2 : (fun γ ↦ h γ - (v₁ / v₀) * γ) =O[nhds 0] (fun γ ↦ γ ^ 2) := by
    have heq : (fun γ ↦ h γ - (v₁ / v₀) * γ) =
        fun γ ↦ v₀⁻¹ * (v γ - (v₀ + v₁ * γ)) := funext fun γ ↦ by
      dsimp [h]; field_simp [hv₀.ne']; ring
    rw [heq]
    exact hv.const_mul_left v₀⁻¹
  have hsum : (fun γ ↦ Real.log (1 + h γ) - (v₁ / v₀) * γ) =O[nhds 0] (fun γ ↦ γ ^ 2) := by
    have heq : (fun γ ↦ Real.log (1 + h γ) - (v₁ / v₀) * γ) =
        fun γ ↦ (Real.log (1 + h γ) - h γ) + (h γ - (v₁ / v₀) * γ) := funext fun γ ↦ by ring
    rw [heq]
    exact h1.add h2
  have hv_pos : ∀ᶠ γ in nhds 0, 0 < 1 + h γ := by
    have hlim1 : Tendsto (fun γ ↦ 1 + h γ) (nhds 0) (nhds 1) := by
      simpa using tendsto_const_nhds.add hh_lim
    exact hlim1 (Ioi_mem_nhds zero_lt_one)
  refine hsum.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hv_pos] with γ hγ
  have hv_eq : v γ = v₀ * (1 + h γ) := by dsimp [h]; field_simp [hv₀.ne']; ring
  rw [hv_eq, Real.log_mul hv₀.ne' hγ.ne']
  ring

private lemma hasDerivAt_zero_of_isQuadErr {f : ℝ → ℝ} {c₀ c₁ : ℝ}
    (hf0 : f 0 = c₀)
    (hf : (fun γ ↦ f γ - (c₀ + c₁ * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2)) :
    HasDerivAt f c₁ 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  obtain ⟨C, hC⟩ := hf.bound
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hball : ∀ᶠ γ in nhds (0 : ℝ), ‖γ‖ < ε / M := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hε hM_pos)] with γ hγ
    rwa [Metric.mem_ball, dist_zero_right] at hγ
  filter_upwards [hC, hball] with γ hγC hγ_lt
  have hnorm : ‖f (0 + γ) - f 0 - γ • c₁‖ = ‖f γ - (c₀ + c₁ * γ)‖ := by
    simp [hf0, smul_eq_mul, mul_comm, sub_sub]
  rw [hnorm]
  calc
    ‖f γ - (c₀ + c₁ * γ)‖ ≤ C * ‖γ ^ 2‖ := hγC
    _ = C * ‖γ‖ * ‖γ‖ := by rw [norm_pow, sq, mul_assoc]
    _ ≤ M * (ε / M) * ‖γ‖ := by
      refine mul_le_mul (mul_le_mul (le_max_left C 1) hγ_lt.le (norm_nonneg _) hM_pos.le)
        le_rfl (norm_nonneg _) ?_
      exact mul_nonneg hM_pos.le (div_nonneg hε.le hM_pos.le)
    _ = ε * ‖γ‖ := by field_simp [hM_pos.ne']

end QuadErrToolkit

/-! ### 1. Lognormal neuronal MI and weak presynaptic correlation expansion (Eqs. (29)–(33)) -/

section LognormalExpansion

/-- Wilkinson-approximated mutual information
`(1 / ln 4) ln (σ_Y^2 / (σ_Y^2 - Cov_{Yf}^T Σ_f⁻¹ Cov_{Yf}))`
between presynaptic firing rates `f` and postsynaptic firing rate `Y` (Eq. (32)). -/
def neuronalLognormalMI (n : ℕ) (σfSq σwSq γ : ℝ) : ℝ :=
  let vY := wilkinsonLogVarY n σfSq σwSq γ
  let cYf := wilkinsonLogCovYf n σfSq γ
  (1 / Real.log 4) * Real.log (vY / (vY - (cYfᵀ * (kmsMatrix n σfSq γ)⁻¹ * cYf) 0 0))

/-- Definitional equation for `neuronalLognormalMI`. -/
theorem neuronalLognormalMI_def (n : ℕ) (σfSq σwSq γ : ℝ) :
    neuronalLognormalMI n σfSq σwSq γ =
      (1 / Real.log 4) * Real.log
        (wilkinsonLogVarY n σfSq σwSq γ /
          (wilkinsonLogVarY n σfSq σwSq γ -
            ((wilkinsonLogCovYf n σfSq γ)ᵀ * (kmsMatrix n σfSq γ)⁻¹ *
              wilkinsonLogCovYf n σfSq γ) 0 0)) := (rfl)

/-- Equivalence of `neuronalLognormalMI` with the general Schur-complement formula
`lognormalMutualInfo` applied to the Wilkinson moment-matched covariance blocks. -/
theorem neuronalLognormalMI_eq_lognormalMutualInfo {n : ℕ} {σfSq σwSq γ : ℝ}
    (hσf : 0 < σfSq) (hγ : |γ| < 1) :
    neuronalLognormalMI n σfSq σwSq γ =
      lognormalMutualInfo (kmsMatrix n σfSq γ)
        (Matrix.of fun (_ _ : Fin 1) ↦ wilkinsonLogVarY n σfSq σwSq γ)
        (blockCovMatrix (kmsMatrix n σfSq γ) (wilkinsonLogCovYf n σfSq γ)
          (Matrix.of fun (_ _ : Fin 1) ↦ wilkinsonLogVarY n σfSq σwSq γ)) := by
  have hpd := kmsMatrix_posDef (n := n) hσf hγ
  rw [neuronalLognormalMI_def, lognormalMutualInfo_eq_schur₁ hpd]
  simp only [Matrix.det_fin_one, Matrix.sub_apply, Matrix.of_apply]

/-- Independence of `neuronalLognormalMI` from the log-means `μf` and `μw`: for any `μf, μw`,
the Wilkinson moment-matched log-variance and log-covariance depend only on `n, σfSq, σwSq, γ`. -/
theorem neuronalLognormalMI_indep_means {n : ℕ} (hn : 1 ≤ n) (μf μw σfSq σwSq γ : ℝ)
    (hf : (kmsMatrix n σfSq γ).PosSemidef) (hw : 0 ≤ σwSq) (μY : ℝ) (vY : ℝ≥0)
    (hm1 : ∫ y, y ∂TauCeti.Probability.logNormalMeasure μY vY =
      ∫ x, postsynapticRate n x ∂TauCeti.Probability.multivariateLogNormalMeasure
        (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ))
    (hm2 : ∫ y, y ^ 2 ∂TauCeti.Probability.logNormalMeasure μY vY =
      ∫ x, (postsynapticRate n x) ^ 2 ∂TauCeti.Probability.multivariateLogNormalMeasure
        (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ)) :
    (1 / Real.log 4) * Real.log
      ((vY : ℝ) / ((vY : ℝ) -
        ((wilkinsonLogCovYf n σfSq γ)ᵀ * (kmsMatrix n σfSq γ)⁻¹ *
          wilkinsonLogCovYf n σfSq γ) 0 0)) =
      neuronalLognormalMI n σfSq σwSq γ := by
  rw [wilkinsonLogVarY_moment_matching hn μf μw σfSq σwSq γ hf hw μY vY hm1 hm2,
    neuronalLognormalMI_def]

private lemma exp_mul_kms_pow_isQuadErr {n : ℕ} (hn : 2 ≤ n) (σfSq : ℝ) (i : Fin n) :
    (fun γ : ℝ ↦
        (∑ j ∈ Finset.univ.erase i,
          Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ)))) -
        (((n : ℝ) - 1) + (σfSq * kmsBoundaryFactor n i) * γ)) =O[nhds 0]
      (fun γ ↦ γ ^ 2) := by
  have hrow := sum_erase_kms_pow_isBigO hn i
  have hexp_row : (fun γ : ℝ ↦
      (∑ j ∈ Finset.univ.erase i,
        Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ)))) -
      (∑ j ∈ Finset.univ.erase i,
        (1 + σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ))))) =O[nhds 0] (fun γ ↦ γ ^ 2) := by
    have heq : (fun γ : ℝ ↦
        (∑ j ∈ Finset.univ.erase i,
          Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ)))) -
        (∑ j ∈ Finset.univ.erase i,
          (1 + σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ))))) =
        ∑ j ∈ Finset.univ.erase i, fun γ : ℝ ↦
          Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) -
            (1 + σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) := funext fun γ ↦ by
      rw [Finset.sum_apply, Finset.sum_sub_distrib]
    rw [heq]
    refine Asymptotics.IsBigO.sum fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hd_pos : 1 ≤ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
      have hne : Int.natAbs ((i : ℤ) - (j : ℤ)) ≠ 0 := by
        rw [Int.natAbs_ne_zero]
        exact sub_ne_zero.mpr fun h ↦ hij (Fin.ext (Int.ofNat.inj h))
      omega
    let d := Int.natAbs ((i : ℤ) - (j : ℤ))
    have hpow_O : (fun γ : ℝ ↦ γ ^ d) =O[nhds 0] (fun γ ↦ γ) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with γ hγ
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hγ
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow]
      have hd_eq : |γ| ^ d = |γ| * |γ| ^ (d - 1) := by
        rw [← pow_succ', show d - 1 + 1 = d by omega]
      rw [hd_eq]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hγ.le)
    have hlim_u : Tendsto (fun γ : ℝ ↦ σfSq * γ ^ d) (nhds 0) (nhds 0) :=
      (hpow_O.const_mul_left σfSq).trans_tendsto tendsto_id
    have hexp : (fun y : ℝ ↦ Real.exp y - (1 + y)) =O[nhds 0] (fun y ↦ y ^ 2) := by
      simpa [Finset.sum_range_succ, pow_zero, pow_one, Nat.factorial] using
        Real.exp_sub_sum_range_isBigO_pow 2
    have hsq_O : (fun γ : ℝ ↦ (σfSq * γ ^ d) ^ 2) =O[nhds 0] (fun γ ↦ γ ^ 2) := by
      have h1 : (fun γ : ℝ ↦ σfSq * γ ^ d) =O[nhds 0] (fun γ ↦ γ) := hpow_O.const_mul_left σfSq
      simpa [sq] using h1.mul h1
    exact (hexp.comp_tendsto hlim_u).trans hsq_O
  have hlin_row : (fun γ : ℝ ↦
      (∑ j ∈ Finset.univ.erase i,
        (1 + σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ)))) -
      (((n : ℝ) - 1) + (σfSq * kmsBoundaryFactor n i) * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2) := by
    have hcard : (∑ _j ∈ Finset.univ.erase i, (1 : ℝ)) = (n : ℝ) - 1 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hscaled := hrow.const_mul_left σfSq
    refine hscaled.congr (fun γ ↦ ?_) (fun _ ↦ rfl)
    simp only [Finset.sum_add_distrib, hcard, ← Finset.mul_sum]
    ring
  have htot : (fun γ : ℝ ↦
      (∑ j ∈ Finset.univ.erase i,
        Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ)))) -
      (((n : ℝ) - 1) + (σfSq * kmsBoundaryFactor n i) * γ)) =
      fun γ ↦
        ((∑ j ∈ Finset.univ.erase i,
            Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ)))) -
          (∑ j ∈ Finset.univ.erase i,
            (1 + σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ))))) +
        ((∑ j ∈ Finset.univ.erase i,
            (1 + σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ)))) -
          (((n : ℝ) - 1) + (σfSq * kmsBoundaryFactor n i) * γ)) := funext fun γ ↦ by ring
  rw [htot]
  exact hexp_row.add hlin_row

/-- Repaired weak-correlation expansion of the Wilkinson log-variance `σ_Y^2` (Eq. (29), with
the exact factor `1 - 1 / n` in place of `(1 - 1 / n)^2`). -/
theorem wilkinsonLogVarY_expansion {n : ℕ} (hn : 2 ≤ n) (σfSq σwSq : ℝ) :
    (fun γ : ℝ ↦
        wilkinsonLogVarY n σfSq σwSq γ -
          (Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + σwSq) - 1)) +
            (2 * γ * σfSq * (1 - 1 / (n : ℝ))) /
              ((n : ℝ) + (Real.exp (σfSq + σwSq) - 1)))) =O[nhds 0]
      (fun γ ↦ γ ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let v₀ : ℝ := 1 + (1 / (n : ℝ)) * (Real.exp (σfSq + σwSq) - 1)
  let v₁ : ℝ := (2 * σfSq * ((n : ℝ) - 1)) / (n : ℝ) ^ 2
  have hv₀_pos : 0 < v₀ := by
    dsimp only [v₀]
    have hrew : 1 + (1 / (n : ℝ)) * (Real.exp (σfSq + σwSq) - 1) =
        ((n : ℝ) - 1 + Real.exp (σfSq + σwSq)) / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    rw [hrew]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hexp : 0 < Real.exp (σfSq + σwSq) := Real.exp_pos _
    positivity
  have hsum_rows := isQuadErr_sum (Finset.univ : Finset (Fin n))
    (fun i γ ↦ ∑ j ∈ Finset.univ.erase i, Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ))))
    (fun _ ↦ (n : ℝ) - 1) (fun i ↦ σfSq * kmsBoundaryFactor n i)
    fun i _ ↦ exp_mul_kms_pow_isQuadErr hn σfSq i
  have hv_exp : (fun γ : ℝ ↦
      ((1 / (n : ℝ)) * Real.exp (σfSq + σwSq) +
        (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ)))) -
      (v₀ + v₁ * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2) := by
    have hscaled := isQuadErr_const_mul (1 / (n : ℝ) ^ 2) hsum_rows
    refine hscaled.congr (fun γ ↦ ?_) (fun _ ↦ rfl)
    dsimp only [v₀, v₁]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, sum_kmsBoundaryFactor hn]
    field_simp [hn_pos.ne']
    ring
  have hlog := isQuadErr_log hv₀_pos hv_exp
  refine hlog.congr (fun γ ↦ ?_) (fun _ ↦ rfl)
  rw [wilkinsonLogVarY_def]
  have hcoeff : v₁ / v₀ * γ =
      (2 * γ * σfSq * (1 - 1 / (n : ℝ))) / ((n : ℝ) + (Real.exp (σfSq + σwSq) - 1)) := by
    dsimp only [v₀, v₁]
    have hden_ne : (n : ℝ) + (Real.exp (σfSq + σwSq) - 1) ≠ 0 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hexp : 0 < Real.exp (σfSq + σwSq) := Real.exp_pos _
      linarith
    field_simp [hn_pos.ne', hden_ne]
  rw [hcoeff]

/-- Weak-correlation expansion of the Wilkinson log-covariance vector `(Cov_{Yf})_i` (Eq. (30)). -/
theorem wilkinsonLogCovYf_expansion {n : ℕ} (hn : 2 ≤ n) (σfSq : ℝ) (i : Fin n) :
    (fun γ : ℝ ↦
        wilkinsonLogCovYf n σfSq γ i 0 -
          (Real.log (1 + (1 / (n : ℝ)) * (Real.exp σfSq - 1)) +
            (γ * σfSq * kmsBoundaryFactor n i) /
              ((n : ℝ) + (Real.exp σfSq - 1)))) =O[nhds 0]
      (fun γ ↦ γ ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let u₀ : ℝ := 1 + (1 / (n : ℝ)) * (Real.exp σfSq - 1)
  let u₁ : ℝ := (σfSq * kmsBoundaryFactor n i) / (n : ℝ)
  have hu₀_pos : 0 < u₀ := by
    dsimp only [u₀]
    have hrew : 1 + (1 / (n : ℝ)) * (Real.exp σfSq - 1) =
        ((n : ℝ) - 1 + Real.exp σfSq) / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    rw [hrew]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hexp : 0 < Real.exp σfSq := Real.exp_pos _
    positivity
  have hu_exp : (fun γ : ℝ ↦
      ((1 / (n : ℝ)) * (Real.exp σfSq +
        ∑ j ∈ Finset.univ.erase i, Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ))))) -
      (u₀ + u₁ * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2) := by
    have hscaled := isQuadErr_const_mul (1 / (n : ℝ)) (exp_mul_kms_pow_isQuadErr hn σfSq i)
    refine hscaled.congr (fun γ ↦ ?_) (fun _ ↦ rfl)
    dsimp only [u₀, u₁]
    field_simp [hn_pos.ne']
    ring
  have hlog := isQuadErr_log hu₀_pos hu_exp
  refine hlog.congr (fun γ ↦ ?_) (fun _ ↦ rfl)
  rw [wilkinsonLogCovYf_apply]
  have hcoeff : u₁ / u₀ * γ =
      (γ * σfSq * kmsBoundaryFactor n i) / ((n : ℝ) + (Real.exp σfSq - 1)) := by
    dsimp only [u₀, u₁]
    have hden_ne : (n : ℝ) + (Real.exp σfSq - 1) ≠ 0 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hexp : 0 < Real.exp σfSq := Real.exp_pos _
      linarith
    field_simp [hn_pos.ne', hden_ne]
  rw [hcoeff]

private lemma kmsInv_entry_isQuadErr {n : ℕ} (hn : 2 ≤ n) {σfSq : ℝ} (hσ : 0 < σfSq)
    (i j : Fin n) :
    (fun γ : ℝ ↦
        (kmsMatrix n σfSq γ)⁻¹ i j -
          ((if i = j then (1 : ℝ) / σfSq else 0) +
            (if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then
              -(1 / σfSq) else 0) * γ)) =O[nhds 0]
      (fun γ ↦ γ ^ 2) := by
  let a₀ : ℝ := if i = j then 1 / σfSq else 0
  let a₁ : ℝ := if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -(1 / σfSq) else 0
  let num : ℝ → ℝ := fun γ ↦
    if i = j then
      1 + γ ^ 2 * (1 - (if (i : ℕ) = 0 then (1 : ℝ) else 0) -
        (if (i : ℕ) = n - 1 then (1 : ℝ) else 0))
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -γ else 0
  have hnum_exp : (fun γ : ℝ ↦ num γ - (σfSq * a₀ + σfSq * a₁ * γ)) =O[nhds 0]
      (fun γ ↦ γ ^ 2) := by
    by_cases hij : i = j
    · subst hij
      have hnot : ¬((i : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (i : ℕ)) := by omega
      have hpow2 : (fun γ : ℝ ↦ γ ^ 2) =O[nhds 0] (fun γ ↦ γ ^ 2) := Asymptotics.isBigO_refl _ _
      have hsc := hpow2.const_mul_left (1 - (if (i : ℕ) = 0 then (1 : ℝ) else 0) -
        (if (i : ℕ) = n - 1 then (1 : ℝ) else 0))
      refine hsc.congr (fun γ ↦ ?_) (fun _ ↦ rfl)
      dsimp only [num, a₀, a₁]
      simp only [↓reduceIte, hnot]
      field_simp [hσ.ne']
      ring
    · by_cases hadj : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)
      · have h0 : (fun γ : ℝ ↦ num γ - (σfSq * a₀ + σfSq * a₁ * γ)) = fun _ ↦ 0 :=
          funext fun γ ↦ by
            dsimp only [num, a₀, a₁]
            simp only [hij, ↓reduceIte, hadj]
            field_simp [hσ.ne']
            ring
        rw [h0]
        exact Asymptotics.isBigO_zero _ _
      · have h0 : (fun γ : ℝ ↦ num γ - (σfSq * a₀ + σfSq * a₁ * γ)) = fun _ ↦ 0 :=
          funext fun γ ↦ by
            dsimp only [num, a₀, a₁]
            simp only [hij, ↓reduceIte, hadj]
            ring
        rw [h0]
        exact Asymptotics.isBigO_zero _ _
  have hden_exp : (fun γ : ℝ ↦ σfSq * (1 - γ ^ 2) - (σfSq + 0 * γ)) =O[nhds 0]
      (fun γ ↦ γ ^ 2) := by
    have hpow2 : (fun γ : ℝ ↦ γ ^ 2) =O[nhds 0] (fun γ ↦ γ ^ 2) := Asymptotics.isBigO_refl _ _
    refine (hpow2.const_mul_left (-σfSq)).congr (fun γ ↦ ?_) (fun _ ↦ rfl)
    ring
  have hdiv := isQuadErr_div hσ.ne' hnum_exp hden_exp
  refine hdiv.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with γ hγ
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hγ
  have hγ2 : 1 - γ ^ 2 ≠ 0 := by nlinarith [abs_lt.mp hγ]
  rw [inv_kmsMatrix_eq hσ.ne' hγ2, kmsInv_apply_of_two_le hn]
  have hc0 : σfSq * a₀ / σfSq = a₀ := mul_div_cancel_left₀ a₀ hσ.ne'
  have hc1 : (σfSq * a₁ * σfSq - σfSq * a₀ * 0) / σfSq ^ 2 = a₁ := by
    field_simp [hσ.ne']; ring
  rw [hc0, hc1]
  dsimp only [num, a₀, a₁]
  simp only [Fin.ext_iff]
  by_cases hijv : (i : ℕ) = (j : ℕ)
  · simp [hijv]
  · simp only [hijv, ↓reduceIte]
    split_ifs <;> ring

private lemma sum_adj_indicator {n : ℕ} (hn : 2 ≤ n) :
    (∑ i : Fin n, ∑ j : Fin n,
      if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then (1 : ℝ) else 0) =
      2 * ((n : ℝ) - 1) := by
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then (1 : ℝ) else 0) =
        kmsBoundaryFactor n i := by
    intro i
    have heq : (∑ j : Fin n,
        if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun j : Fin n ↦
          (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)).card : ℝ) := by
      simp [Finset.sum_boole]
    rw [heq, kmsBoundaryFactor_def]
    by_cases hi0 : (i : ℕ) = 0
    · have hf : (Finset.univ.filter fun j : Fin n ↦
          (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) = {⟨1, by omega⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Fin.ext_iff]
        rw [hi0]
        omega
      rw [hf, Finset.card_singleton, Nat.cast_one,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hi0) h]
    · by_cases hil : (i : ℕ) = n - 1
      · have hf : (Finset.univ.filter fun j : Fin n ↦
            (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) = {⟨n - 2, by omega⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, Fin.ext_iff]
          have hj_lt : (j : ℕ) < n := j.isLt
          rw [hil]
          omega
        rw [hf, Finset.card_singleton, Nat.cast_one,
          ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hil) h]
      · have hi_lt : (i : ℕ) < n := i.isLt
        have hiv1 : 1 ≤ (i : ℕ) := by omega
        have hiv_lt : (i : ℕ) + 1 < n := by omega
        have hnot : ¬ ((i : ℕ) = 0 ∨ (i : ℕ) = n - 1) := not_or.mpr ⟨hi0, hil⟩
        have hne_pair : (⟨(i : ℕ) - 1, by omega⟩ : Fin n) ≠ ⟨(i : ℕ) + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        have hf : (Finset.univ.filter fun j : Fin n ↦
            (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) =
            {⟨(i : ℕ) - 1, by omega⟩, ⟨(i : ℕ) + 1, by omega⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
          have hj_lt : (j : ℕ) < n := j.isLt
          omega
        rw [hf, Finset.card_pair hne_pair, Nat.cast_two,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  simp_rw [hrow, sum_kmsBoundaryFactor hn]

/-- Repaired weak-correlation expansion of the Schur quadratic form
`Cov_{Yf}^T Σ_f⁻¹ Cov_{Yf}` (Eq. (31), with `n - 2*(n - 1)*γ` in place of `n*(1 - 2*γ)`). -/
theorem neuronalQuadForm_expansion {n : ℕ} (hn : 2 ≤ n) {σfSq : ℝ} (hσ : 0 < σfSq) :
    let Lf := Real.log (1 + (1 / (n : ℝ)) * (Real.exp σfSq - 1))
    (fun γ : ℝ ↦
        ((wilkinsonLogCovYf n σfSq γ)ᵀ * (kmsMatrix n σfSq γ)⁻¹ *
            wilkinsonLogCovYf n σfSq γ) 0 0 -
          (((n : ℝ) - 2 * ((n : ℝ) - 1) * γ) / σfSq * Lf ^ 2 +
            (4 * ((n : ℝ) - 1) * γ) / (Real.exp σfSq + (n : ℝ) - 1) * Lf)) =O[nhds 0]
      (fun γ ↦ γ ^ 2) := by
  intro Lf
  let Df : ℝ := (n : ℝ) + (Real.exp σfSq - 1)
  have hDf_eq : Df = Real.exp σfSq + (n : ℝ) - 1 := by dsimp only [Df]; ring
  let c₁ : Fin n → ℝ := fun i ↦ (σfSq * kmsBoundaryFactor n i) / Df
  let m₀ : Fin n → Fin n → ℝ := fun i j ↦ if i = j then 1 / σfSq else 0
  let m₁ : Fin n → Fin n → ℝ := fun i j ↦
    if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -(1 / σfSq) else 0
  have hcov_exp : ∀ i : Fin n,
      (fun γ : ℝ ↦ wilkinsonLogCovYf n σfSq γ i 0 - (Lf + c₁ i * γ)) =O[nhds 0]
        (fun γ ↦ γ ^ 2) := by
    intro i
    refine (wilkinsonLogCovYf_expansion hn σfSq i).congr (fun γ ↦ ?_) (fun _ ↦ rfl)
    dsimp only [Lf, c₁, Df]
    ring
  have hterm : ∀ i j : Fin n,
      (fun γ : ℝ ↦
          wilkinsonLogCovYf n σfSq γ i 0 * (kmsMatrix n σfSq γ)⁻¹ i j *
            wilkinsonLogCovYf n σfSq γ j 0 -
          (Lf * m₀ i j * Lf +
            (Lf * m₀ i j * c₁ j + (Lf * m₁ i j + c₁ i * m₀ i j) * Lf) * γ)) =O[nhds 0]
        (fun γ ↦ γ ^ 2) := by
    intro i j
    have hm : (fun γ : ℝ ↦
        (kmsMatrix n σfSq γ)⁻¹ i j - (m₀ i j + m₁ i j * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2) :=
      kmsInv_entry_isQuadErr hn hσ i j
    exact isQuadErr_mul (isQuadErr_mul (hcov_exp i) hm) (hcov_exp j)
  have hrow_sum : ∀ i : Fin n,
      (fun γ : ℝ ↦
          (∑ j : Fin n, wilkinsonLogCovYf n σfSq γ i 0 * (kmsMatrix n σfSq γ)⁻¹ i j *
            wilkinsonLogCovYf n σfSq γ j 0) -
          ((∑ j : Fin n, Lf * m₀ i j * Lf) +
            (∑ j : Fin n, (Lf * m₀ i j * c₁ j +
              (Lf * m₁ i j + c₁ i * m₀ i j) * Lf)) * γ)) =O[nhds 0]
        (fun γ ↦ γ ^ 2) := fun i ↦ isQuadErr_sum Finset.univ _ _ _ fun j _ ↦ hterm i j
  have htot_sum := isQuadErr_sum Finset.univ _ _ _ fun i _ ↦ hrow_sum i
  refine htot_sum.congr (fun γ ↦ ?_) (fun _ ↦ rfl)
  have hquad_eq : ((wilkinsonLogCovYf n σfSq γ)ᵀ * (kmsMatrix n σfSq γ)⁻¹ *
      wilkinsonLogCovYf n σfSq γ) 0 0 =
      ∑ i : Fin n, ∑ j : Fin n,
        wilkinsonLogCovYf n σfSq γ i 0 * (kmsMatrix n σfSq γ)⁻¹ i j *
          wilkinsonLogCovYf n σfSq γ j 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hquad_eq]
  have hs0 : (∑ i : Fin n, ∑ j : Fin n, Lf * m₀ i j * Lf) = (n : ℝ) / σfSq * Lf ^ 2 := by
    have h1 : ∀ i : Fin n, (∑ j : Fin n, Lf * m₀ i j * Lf) = (1 / σfSq) * Lf ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · dsimp only [m₀]; simp only [↓reduceIte]; ring
      · intro j _ hj; dsimp only [m₀]; simp [hj.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hs1_diag1 : (∑ i : Fin n, ∑ j : Fin n, Lf * m₀ i j * c₁ j) =
      (2 * ((n : ℝ) - 1) / Df) * Lf := by
    have h1 : ∀ i : Fin n, (∑ j : Fin n, Lf * m₀ i j * c₁ j) =
        (Lf / σfSq) * c₁ i := by
      intro i
      rw [Finset.sum_eq_single i]
      · dsimp only [m₀]; simp only [↓reduceIte]; ring
      · intro j _ hj; dsimp only [m₀]; simp [hj.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [h1, ← Finset.mul_sum]
    dsimp only [c₁]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, sum_kmsBoundaryFactor hn]
    have hDf_ne : Df ≠ 0 := by
      dsimp only [Df]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hexp : 0 < Real.exp σfSq := Real.exp_pos _
      linarith
    field_simp [hσ.ne', hDf_ne]
  have hs1_diag2 : (∑ i : Fin n, ∑ j : Fin n, c₁ i * m₀ i j * Lf) =
      (2 * ((n : ℝ) - 1) / Df) * Lf := by
    have h1 : ∀ i : Fin n, (∑ j : Fin n, c₁ i * m₀ i j * Lf) =
        (Lf / σfSq) * c₁ i := by
      intro i
      rw [Finset.sum_eq_single i]
      · dsimp only [m₀]; simp only [↓reduceIte]; ring
      · intro j _ hj; dsimp only [m₀]; simp [hj.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [h1, ← Finset.mul_sum]
    dsimp only [c₁]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, sum_kmsBoundaryFactor hn]
    have hDf_ne : Df ≠ 0 := by
      dsimp only [Df]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hexp : 0 < Real.exp σfSq := Real.exp_pos _
      linarith
    field_simp [hσ.ne', hDf_ne]
  have hs1_off : (∑ i : Fin n, ∑ j : Fin n, Lf * m₁ i j * Lf) =
      -(2 * ((n : ℝ) - 1) / σfSq) * Lf ^ 2 := by
    have hfac : (∑ i : Fin n, ∑ j : Fin n, Lf * m₁ i j * Lf) =
        -(1 / σfSq) * Lf ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [m₁]
      split_ifs <;> ring
    rw [hfac, sum_adj_indicator hn]
    ring
  have hsum1 : (∑ i : Fin n, ∑ j : Fin n,
      (Lf * m₀ i j * c₁ j + (Lf * m₁ i j + c₁ i * m₀ i j) * Lf)) =
      -(2 * ((n : ℝ) - 1) / σfSq) * Lf ^ 2 + (4 * ((n : ℝ) - 1) / Df) * Lf := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hs1_diag1, hs1_diag2, hs1_off]
    ring
  rw [hs0, hsum1, hDf_eq]
  ring

/-- Repaired linear-correlation sensitivity function `g(n, σ_f^2, σ_w^2)` in Eq. (33), with the
exact coefficient `-(1 - 1 / n) / σ_f^2` in place of `-1 / σ_f^2`. -/
def repairedNeuronalG (n : ℕ) (σfSq σwSq : ℝ) : ℝ :=
  let Lf := Real.log (1 + (1 / (n : ℝ)) * (Real.exp σfSq - 1))
  let Lfw := Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + σwSq) - 1))
  let Df := Real.exp σfSq + (n : ℝ) - 1
  let Dfw := Real.exp (σfSq + σwSq) + (n : ℝ) - 1
  (2 * (n : ℝ) * Lf ^ 2 *
    (((2 * (1 - 1 / (n : ℝ))) / (Df * Lf) - (1 - 1 / (n : ℝ)) / σfSq) * Lfw -
      (1 - 1 / (n : ℝ)) / Dfw)) /
    (Lfw * (Lfw - ((n : ℝ) / σfSq) * Lf ^ 2))

/-- Definitional equation for `repairedNeuronalG`. -/
theorem repairedNeuronalG_def (n : ℕ) (σfSq σwSq : ℝ) :
    repairedNeuronalG n σfSq σwSq =
      let Lf := Real.log (1 + (1 / (n : ℝ)) * (Real.exp σfSq - 1))
      let Lfw := Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + σwSq) - 1))
      let Df := Real.exp σfSq + (n : ℝ) - 1
      let Dfw := Real.exp (σfSq + σwSq) + (n : ℝ) - 1
      (2 * (n : ℝ) * Lf ^ 2 *
        (((2 * (1 - 1 / (n : ℝ))) / (Df * Lf) - (1 - 1 / (n : ℝ)) / σfSq) * Lfw -
          (1 - 1 / (n : ℝ)) / Dfw)) /
        (Lfw * (Lfw - ((n : ℝ) / σfSq) * Lf ^ 2)) := (rfl)

/-- Ratio expansion inside the logarithm of Eq. (32) for `2 ≤ n` and `0 < σfSq`. -/
theorem neuronalLognormalMI_ratio_expansion {n : ℕ} (hn : 2 ≤ n) {σfSq σwSq : ℝ}
    (hσf : 0 < σfSq)
    (hden : ((n : ℝ) / σfSq) * (Real.log (1 + (1 / (n : ℝ)) * (Real.exp σfSq - 1))) ^ 2 <
      Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + σwSq) - 1))) :
    let Lf := Real.log (1 + (1 / (n : ℝ)) * (Real.exp σfSq - 1))
    let Lfw := Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + σwSq) - 1))
    (fun γ : ℝ ↦
        wilkinsonLogVarY n σfSq σwSq γ /
            (wilkinsonLogVarY n σfSq σwSq γ -
              ((wilkinsonLogCovYf n σfSq γ)ᵀ * (kmsMatrix n σfSq γ)⁻¹ *
                wilkinsonLogCovYf n σfSq γ) 0 0) -
          (Lfw / (Lfw - ((n : ℝ) / σfSq) * Lf ^ 2)) *
            (1 + repairedNeuronalG n σfSq σwSq * γ)) =O[nhds 0]
      (fun γ ↦ γ ^ 2) := by
  intro Lf Lfw
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hLf_pos : 0 < Lf := by
    dsimp only [Lf]
    refine Real.log_pos ?_
    have hexp : 1 < Real.exp σfSq := Real.one_lt_exp_iff.mpr hσf
    have hterm : 0 < (1 / (n : ℝ)) * (Real.exp σfSq - 1) := by positivity
    linarith
  have hd₀_pos : 0 < Lfw - ((n : ℝ) / σfSq) * Lf ^ 2 := sub_pos.mpr hden
  have hLfw_pos : 0 < Lfw := by
    have hq_nonneg : 0 ≤ ((n : ℝ) / σfSq) * Lf ^ 2 := by positivity
    linarith
  let Df : ℝ := Real.exp σfSq + (n : ℝ) - 1
  let Dfw : ℝ := Real.exp (σfSq + σwSq) + (n : ℝ) - 1
  have hDf_pos : 0 < Df := by
    dsimp only [Df]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hexp : 0 < Real.exp σfSq := Real.exp_pos _
    linarith
  have hDfw_pos : 0 < Dfw := by
    dsimp only [Dfw]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hexp : 0 < Real.exp (σfSq + σwSq) := Real.exp_pos _
    linarith
  let v₁ : ℝ := (2 * σfSq * (1 - 1 / (n : ℝ))) / Dfw
  let q₀ : ℝ := ((n : ℝ) / σfSq) * Lf ^ 2
  let q₁ : ℝ := -(2 * ((n : ℝ) - 1) / σfSq) * Lf ^ 2 + (4 * ((n : ℝ) - 1) / Df) * Lf
  have hv_exp : (fun γ ↦ wilkinsonLogVarY n σfSq σwSq γ - (Lfw + v₁ * γ)) =O[nhds 0]
      (fun γ ↦ γ ^ 2) := by
    refine (wilkinsonLogVarY_expansion hn σfSq σwSq).congr (fun γ ↦ ?_) (fun _ ↦ rfl)
    dsimp only [Lfw, v₁, Dfw]
    ring
  have hq_exp : (fun γ ↦
      ((wilkinsonLogCovYf n σfSq γ)ᵀ * (kmsMatrix n σfSq γ)⁻¹ *
        wilkinsonLogCovYf n σfSq γ) 0 0 - (q₀ + q₁ * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2) := by
    refine (neuronalQuadForm_expansion hn hσf).congr (fun γ ↦ ?_) (fun _ ↦ rfl)
    dsimp only [q₀, q₁, Lf, Df]
    ring
  have hd_exp := isQuadErr_sub hv_exp hq_exp
  have hdiv := isQuadErr_div hd₀_pos.ne' hv_exp hd_exp
  refine hdiv.congr (fun γ ↦ ?_) (fun _ ↦ rfl)
  have hlin_id : ((v₁ * (Lfw - q₀) - Lfw * (v₁ - q₁)) / (Lfw - q₀) ^ 2) =
      (Lfw / (Lfw - q₀)) * repairedNeuronalG n σfSq σwSq := by
    rw [repairedNeuronalG_def]
    set a := Lf
    set b := Lfw
    change (((2 * σfSq * (1 - 1 / (n : ℝ))) / Dfw * (b - ((n : ℝ) / σfSq) * a ^ 2) -
        b * ((2 * σfSq * (1 - 1 / (n : ℝ))) / Dfw -
          (-(2 * ((n : ℝ) - 1) / σfSq) * a ^ 2 + (4 * ((n : ℝ) - 1) / Df) * a))) /
        (b - ((n : ℝ) / σfSq) * a ^ 2) ^ 2) =
      (b / (b - ((n : ℝ) / σfSq) * a ^ 2)) *
        ((2 * (n : ℝ) * a ^ 2 *
          (((2 * (1 - 1 / (n : ℝ))) / (Df * a) - (1 - 1 / (n : ℝ)) / σfSq) * b -
            (1 - 1 / (n : ℝ)) / Dfw)) /
          (b * (b - ((n : ℝ) / σfSq) * a ^ 2)))
    have ha : a ≠ 0 := hLf_pos.ne'
    have hb : b ≠ 0 := hLfw_pos.ne'
    have hd : b - ((n : ℝ) / σfSq) * a ^ 2 ≠ 0 := hd₀_pos.ne'
    field_simp [hn_pos.ne', hσf.ne', ha, hb, hd, hDf_pos.ne', hDfw_pos.ne']
    ring
  have hconst_id : Lfw / (Lfw - q₀) = Lfw / (Lfw - ((n : ℝ) / σfSq) * Lf ^ 2) := rfl
  rw [hconst_id, hlin_id]
  ring

/-- Repaired weak-correlation expansion of the lognormal neuronal mutual information
(Eqs. (32)–(33)) for `2 ≤ n` and `0 < σfSq`. -/
theorem neuronalLognormalMI_expansion {n : ℕ} (hn : 2 ≤ n) {σfSq σwSq : ℝ}
    (hσf : 0 < σfSq)
    (hden : ((n : ℝ) / σfSq) * (Real.log (1 + (1 / (n : ℝ)) * (Real.exp σfSq - 1))) ^ 2 <
      Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + σwSq) - 1))) :
    let Lf := Real.log (1 + (1 / (n : ℝ)) * (Real.exp σfSq - 1))
    let Lfw := Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + σwSq) - 1))
    (fun γ : ℝ ↦
        neuronalLognormalMI n σfSq σwSq γ -
          (1 / Real.log 4) *
            (Real.log (Lfw / (Lfw - ((n : ℝ) / σfSq) * Lf ^ 2)) +
              repairedNeuronalG n σfSq σwSq * γ)) =O[nhds 0]
      (fun γ ↦ γ ^ 2) := by
  intro Lf Lfw
  have hd₀_pos : 0 < Lfw - ((n : ℝ) / σfSq) * Lf ^ 2 := sub_pos.mpr hden
  have hLfw_pos : 0 < Lfw := by
    have hq_nonneg : 0 ≤ ((n : ℝ) / σfSq) * Lf ^ 2 := by positivity
    linarith
  let r₀ : ℝ := Lfw / (Lfw - ((n : ℝ) / σfSq) * Lf ^ 2)
  let r₁ : ℝ := r₀ * repairedNeuronalG n σfSq σwSq
  have hr₀_pos : 0 < r₀ := div_pos hLfw_pos hd₀_pos
  have hrat : (fun γ : ℝ ↦
      wilkinsonLogVarY n σfSq σwSq γ /
          (wilkinsonLogVarY n σfSq σwSq γ -
            ((wilkinsonLogCovYf n σfSq γ)ᵀ * (kmsMatrix n σfSq γ)⁻¹ *
              wilkinsonLogCovYf n σfSq γ) 0 0) -
        (r₀ + r₁ * γ)) =O[nhds 0] (fun γ ↦ γ ^ 2) := by
    refine (neuronalLognormalMI_ratio_expansion hn hσf hden).congr (fun γ ↦ ?_) (fun _ ↦ rfl)
    dsimp only [r₀, r₁, Lf, Lfw]
    ring
  have hlog := (isQuadErr_log hr₀_pos hrat).const_mul_left (1 / Real.log 4)
  refine hlog.congr (fun γ ↦ ?_) (fun _ ↦ rfl)
  rw [neuronalLognormalMI_def]
  have hr₁_div : r₁ / r₀ = repairedNeuronalG n σfSq σwSq := by
    dsimp only [r₁]
    exact mul_div_cancel_left₀ _ hr₀_pos.ne'
  rw [hr₁_div]
  dsimp only [r₀, Lf, Lfw]
  ring

/-! ### 2. Exact `γ = 0` values and compiled-source discrepancy disproofs (Erratum #4) -/

private lemma wilkinsonLogVarY_zero {n : ℕ} (hn : 1 ≤ n) (σfSq σwSq : ℝ) :
    wilkinsonLogVarY n σfSq σwSq 0 =
      Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + σwSq) - 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [wilkinsonLogVarY_def]
  have hsum0 : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      Real.exp (σfSq * (0 : ℝ) ^ Int.natAbs ((i : ℤ) - (j : ℤ)))) =
      (n : ℝ) * ((n : ℝ) - 1) := by
    have hterm : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
        Real.exp (σfSq * (0 : ℝ) ^ Int.natAbs ((i : ℤ) - (j : ℤ))) = 1 := by
      intro i j hj
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hpos : Int.natAbs ((i : ℤ) - (j : ℤ)) ≠ 0 := by
        rw [Int.natAbs_ne_zero]
        exact sub_ne_zero.mpr fun h ↦ hij (Fin.ext (Int.ofNat.inj h))
      rw [zero_pow hpos, mul_zero, Real.exp_zero]
    have hinner : ∀ i : Fin n,
        (∑ j ∈ Finset.univ.erase i,
          Real.exp (σfSq * (0 : ℝ) ^ Int.natAbs ((i : ℤ) - (j : ℤ)))) = (n : ℝ) - 1 := by
      intro i
      rw [Finset.sum_congr rfl (hterm i), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_sub hn, Nat.cast_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum0]
  congr 1; field_simp [hn_pos.ne']; ring

private lemma wilkinsonLogCovYf_zero {n : ℕ} (hn : 1 ≤ n) (σfSq : ℝ) (i : Fin n) :
    wilkinsonLogCovYf n σfSq 0 i 0 =
      Real.log (1 + (1 / (n : ℝ)) * (Real.exp σfSq - 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [wilkinsonLogCovYf_apply]
  have hs : (∑ k ∈ Finset.univ.erase i,
      Real.exp (σfSq * (0 : ℝ) ^ Int.natAbs ((i : ℤ) - (k : ℤ)))) = (n : ℝ) - 1 := by
    have hterm : ∀ k ∈ Finset.univ.erase i,
        Real.exp (σfSq * (0 : ℝ) ^ Int.natAbs ((i : ℤ) - (k : ℤ))) = 1 := by
      intro k hk
      have hik : i ≠ k := (Finset.mem_erase.mp hk).1.symm
      have hpos : Int.natAbs ((i : ℤ) - (k : ℤ)) ≠ 0 := by
        rw [Int.natAbs_ne_zero]
        exact sub_ne_zero.mpr fun h ↦ hik (Fin.ext (Int.ofNat.inj h))
      rw [zero_pow hpos, mul_zero, Real.exp_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_sub hn, Nat.cast_one]
  rw [hs]
  congr 1; field_simp [hn_pos.ne']; ring

private lemma neuronalQuadForm_zero {n : ℕ} (hn : 1 ≤ n) {σfSq : ℝ} (hσ : 0 < σfSq) :
    ((wilkinsonLogCovYf n σfSq 0)ᵀ * (kmsMatrix n σfSq 0)⁻¹ *
      wilkinsonLogCovYf n σfSq 0) 0 0 =
      ((n : ℝ) / σfSq) * (Real.log (1 + (1 / (n : ℝ)) * (Real.exp σfSq - 1))) ^ 2 := by
  let Lf := Real.log (1 + (1 / (n : ℝ)) * (Real.exp σfSq - 1))
  have hinv0 : (kmsMatrix n σfSq 0)⁻¹ = kmsInv n σfSq 0 :=
    inv_kmsMatrix_eq hσ.ne' (by norm_num)
  have hquad_eq : ((wilkinsonLogCovYf n σfSq 0)ᵀ * (kmsMatrix n σfSq 0)⁻¹ *
      wilkinsonLogCovYf n σfSq 0) 0 0 =
      ∑ i : Fin n, ∑ j : Fin n, Lf * kmsInv n σfSq 0 i j * Lf := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
      wilkinsonLogCovYf_zero hn, hinv0]
    rw [Finset.sum_comm]
  rw [hquad_eq]
  have hrow : ∀ i : Fin n, (∑ j : Fin n, Lf * kmsInv n σfSq 0 i j * Lf) =
      (1 / σfSq) * Lf ^ 2 := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [kmsInv_def]
      by_cases hn1 : n ≤ 1
      · simp [hn1]; ring
      · simp [hn1]; ring
    · intro j _ hj
      have hij : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj.symm (Fin.ext h)
      rw [kmsInv_def]
      by_cases hn1 : n ≤ 1
      · omega
      · simp [hn1, hij]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Exact closed form for uncorrelated Wilkinson lognormal mutual information (`γ = 0`) for
`1 ≤ n` and `0 < σfSq`. -/
theorem neuronalLognormalMI_zero_eq {n : ℕ} (hn : 1 ≤ n) {σfSq : ℝ} (hσf : 0 < σfSq)
    (σwSq : ℝ) :
    let Lf := Real.log (1 + (1 / (n : ℝ)) * (Real.exp σfSq - 1))
    let Lfw := Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + σwSq) - 1))
    neuronalLognormalMI n σfSq σwSq 0 =
      (1 / Real.log 4) * Real.log (Lfw / (Lfw - ((n : ℝ) / σfSq) * Lf ^ 2)) := by
  rw [neuronalLognormalMI_def, wilkinsonLogVarY_zero hn σfSq σwSq, neuronalQuadForm_zero hn hσf]

/-- Erratum #4a (Eq. (29)): for `2 ≤ n` and `0 < σfSq`, the true derivative at `γ = 0` of
`wilkinsonLogVarY n σfSq σwSq` has factor `(1 - 1 / n)` and is strictly not equal to the paper's
`(1 - 1 / n)^2` coefficient. -/
theorem erratum_eq29_deriv_ne {n : ℕ} (hn : 2 ≤ n) {σfSq : ℝ} (hσf : 0 < σfSq) (σwSq : ℝ) :
    deriv (wilkinsonLogVarY n σfSq σwSq) 0 ≠
      (2 * σfSq * (1 - 1 / (n : ℝ)) ^ 2) /
        ((n : ℝ) + (Real.exp (σfSq + σwSq) - 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hexp : (fun γ : ℝ ↦
      wilkinsonLogVarY n σfSq σwSq γ -
        (Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + σwSq) - 1)) +
          ((2 * σfSq * (1 - 1 / (n : ℝ))) /
            ((n : ℝ) + (Real.exp (σfSq + σwSq) - 1))) * γ)) =O[nhds 0]
      (fun γ ↦ γ ^ 2) := by
    refine (wilkinsonLogVarY_expansion hn σfSq σwSq).congr (fun γ ↦ ?_) (fun _ ↦ rfl)
    ring
  rw [(hasDerivAt_zero_of_isQuadErr
    (wilkinsonLogVarY_zero (by omega : 1 ≤ n) σfSq σwSq) hexp).deriv]
  have hden_ne : (n : ℝ) + (Real.exp (σfSq + σwSq) - 1) ≠ 0 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hexp_pos : 0 < Real.exp (σfSq + σwSq) := Real.exp_pos _
    linarith
  have h1n_ne : (1 : ℝ) - 1 / (n : ℝ) ≠ 0 := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : 1 / (n : ℝ) < 1 := by rw [div_lt_one hn_pos]; linarith
    linarith
  have h1n_ne1 : (1 : ℝ) - 1 / (n : ℝ) ≠ 1 := by
    have : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
    linarith
  intro heq
  have hnum := mul_right_cancel₀ hden_ne ((div_eq_div_iff hden_ne hden_ne).mp heq)
  have h2σ : 2 * σfSq ≠ 0 := by linarith
  have hsq : (1 - 1 / (n : ℝ)) * 1 = (1 - 1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) := by
    have := mul_left_cancel₀ h2σ (by linarith : (2 * σfSq) * (1 - 1 / (n : ℝ)) =
      (2 * σfSq) * (1 - 1 / (n : ℝ)) ^ 2)
    linarith [sq (1 - 1 / (n : ℝ))]
  exact h1n_ne1 (mul_left_cancel₀ h1n_ne hsq).symm

/-- Erratum #4b (Eq. (31)): for `2 ≤ n` and `0 < σfSq`, the true derivative at `γ = 0` of
`Cov_{Yf}^T Σ_f⁻¹ Cov_{Yf}` has linear coefficient `-2 * (n - 1) / σ_f^2 * L_f^2 + ...` and is
strictly not equal to the paper's `-2 * n / σ_f^2 * L_f^2 + ...` coefficient. -/
theorem erratum_eq31_deriv_ne {n : ℕ} (hn : 2 ≤ n) {σfSq : ℝ} (hσf : 0 < σfSq) :
    let Lf := Real.log (1 + (1 / (n : ℝ)) * (Real.exp σfSq - 1))
    deriv (fun γ : ℝ ↦ ((wilkinsonLogCovYf n σfSq γ)ᵀ * (kmsMatrix n σfSq γ)⁻¹ *
        wilkinsonLogCovYf n σfSq γ) 0 0) 0 ≠
      -(2 * (n : ℝ)) / σfSq * Lf ^ 2 +
        (4 * ((n : ℝ) - 1)) / (Real.exp σfSq + (n : ℝ) - 1) * Lf := by
  intro Lf
  have hLf_pos : 0 < Lf := by
    dsimp only [Lf]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    refine Real.log_pos ?_
    have hexp : 1 < Real.exp σfSq := Real.one_lt_exp_iff.mpr hσf
    have hterm : 0 < (1 / (n : ℝ)) * (Real.exp σfSq - 1) := by positivity
    linarith
  have hexp : (fun γ : ℝ ↦
      ((wilkinsonLogCovYf n σfSq γ)ᵀ * (kmsMatrix n σfSq γ)⁻¹ *
          wilkinsonLogCovYf n σfSq γ) 0 0 -
        (((n : ℝ) / σfSq) * Lf ^ 2 +
          (-(2 * ((n : ℝ) - 1)) / σfSq * Lf ^ 2 +
            (4 * ((n : ℝ) - 1)) / (Real.exp σfSq + (n : ℝ) - 1) * Lf) * γ)) =O[nhds 0]
      (fun γ ↦ γ ^ 2) := by
    refine (neuronalQuadForm_expansion hn hσf).congr (fun γ ↦ ?_) (fun _ ↦ rfl)
    dsimp only [Lf]
    ring
  rw [(hasDerivAt_zero_of_isQuadErr (neuronalQuadForm_zero (by omega : 1 ≤ n) hσf) hexp).deriv]
  intro heq
  have hLf2_pos : 0 < Lf ^ 2 := sq_pos_of_pos hLf_pos
  have hpos : 0 < (2 : ℝ) / σfSq * Lf ^ 2 := by positivity
  have hdiff : (2 : ℝ) / σfSq * Lf ^ 2 = 0 := by
    have : -(2 * ((n : ℝ) - 1)) / σfSq * Lf ^ 2 = -(2 * (n : ℝ)) / σfSq * Lf ^ 2 := by linarith
    field_simp [hσf.ne'] at this ⊢
    linarith
  linarith

/-- Erratum #4c (Eq. (33)): for `2 ≤ n`, `0 < σfSq`, and `0 ≤ σwSq` with non-vanishing Wilkinson
denominator, the repaired sensitivity `repairedNeuronalG n σfSq σwSq` differs strictly from the
paper's Eq. (33) formula (which replaces `-(1 - 1 / n) / σ_f^2` by `-1 / σ_f^2`). -/
theorem erratum_eq33_g_ne {n : ℕ} (hn : 2 ≤ n) {σfSq σwSq : ℝ} (hσf : 0 < σfSq)
    (hσw : 0 ≤ σwSq)
    (hden : ((n : ℝ) / σfSq) * (Real.log (1 + (1 / (n : ℝ)) * (Real.exp σfSq - 1))) ^ 2 ≠
      Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + σwSq) - 1))) :
    let Lf := Real.log (1 + (1 / (n : ℝ)) * (Real.exp σfSq - 1))
    let Lfw := Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + σwSq) - 1))
    let Df := Real.exp σfSq + (n : ℝ) - 1
    let Dfw := Real.exp (σfSq + σwSq) + (n : ℝ) - 1
    repairedNeuronalG n σfSq σwSq ≠
      (2 * (n : ℝ) * Lf ^ 2 *
        (((2 * (1 - 1 / (n : ℝ))) / (Df * Lf) - 1 / σfSq) * Lfw -
          (1 - 1 / (n : ℝ)) / Dfw)) /
        (Lfw * (Lfw - ((n : ℝ) / σfSq) * Lf ^ 2)) := by
  intro Lf Lfw Df Dfw
  rw [repairedNeuronalG_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hLf_pos : 0 < Lf := by
    dsimp only [Lf]
    refine Real.log_pos ?_
    have hexp : 1 < Real.exp σfSq := Real.one_lt_exp_iff.mpr hσf
    have hterm : 0 < (1 / (n : ℝ)) * (Real.exp σfSq - 1) := by positivity
    linarith
  have hLfw_pos : 0 < Lfw := by
    dsimp only [Lfw]
    refine Real.log_pos ?_
    have hexp : 1 < Real.exp (σfSq + σwSq) := Real.one_lt_exp_iff.mpr (by linarith)
    have hterm : 0 < (1 / (n : ℝ)) * (Real.exp (σfSq + σwSq) - 1) := by positivity
    linarith
  have hLfw_ne : Lfw ≠ 0 := hLfw_pos.ne'
  have hd₀_ne : Lfw - ((n : ℝ) / σfSq) * Lf ^ 2 ≠ 0 := sub_ne_zero.mpr hden.symm
  have htot_den_ne : Lfw * (Lfw - ((n : ℝ) / σfSq) * Lf ^ 2) ≠ 0 := mul_ne_zero hLfw_ne hd₀_ne
  intro heq
  have hnum := mul_right_cancel₀ htot_den_ne ((div_eq_div_iff htot_den_ne htot_den_ne).mp heq)
  have hpre_ne : 2 * (n : ℝ) * Lf ^ 2 ≠ 0 := by positivity
  have hbr := mul_left_cancel₀ hpre_ne hnum
  have hne : ((1 / (n : ℝ)) / σfSq) * Lfw ≠ 0 :=
    mul_ne_zero (div_ne_zero (one_div_ne_zero hn_pos.ne') hσf.ne') hLfw_ne
  have hdiff : ((1 / (n : ℝ)) / σfSq) * Lfw = 0 := by
    have : ((2 * (1 - 1 / (n : ℝ))) / (Df * Lf) - (1 - 1 / (n : ℝ)) / σfSq) * Lfw =
        ((2 * (1 - 1 / (n : ℝ))) / (Df * Lf) - 1 / σfSq) * Lfw := by linarith
    have : ((1 - 1 / (n : ℝ)) / σfSq) * Lfw = (1 / σfSq) * Lfw := by linarith
    field_simp [hn_pos.ne', hσf.ne'] at this ⊢
    linarith
  exact hne hdiff

end LognormalExpansion

end Papers.arxiv_2307_00017
