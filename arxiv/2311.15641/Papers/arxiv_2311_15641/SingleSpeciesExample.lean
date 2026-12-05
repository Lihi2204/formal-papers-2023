module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, "A generalized nonstandard
   finite difference method for a class of autonomous dynamical systems and its applications",
   arXiv:2311.15641 (v1), https://arxiv.org/abs/2311.15641v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15641.Stability
public import Papers.arxiv_2311_15641.Conservation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Cooke Single-Species Population Model and Numerical Benchmark Analysis

This module formalizes the general Cooke single-species population model, its concrete biological
birth-rate families, the affine-linear generalized conservation law specialization, and the
exponential-birth benchmark test problem from `arXiv:2311.15641v1`
(`Hoang-BookChapter_Finalform.tex`, Section 4, Example 4.1, lines 777–1088) on
`EuclideanSpace ℝ (Fin 1)` under standard Lean axioms:

1. **General Cooke single-species model**:
   vector field `singleSpeciesVec`, axioms `(A1)–(A3)` (`IsCookeBirthRate`), concrete birth-rate
   families `birthB1`, `birthB2`, and `birthB3`, Condition `(C1)` with `α = d`, unique positive
   carrying-capacity equilibrium `N* = B⁻¹(d)`, instability of `0`, local asymptotic stability of
   `N*`, Condition `(C2)` on `ℝ₊`, and the affine-linear `B₃` model (`singleSpeciesB3Vec`)
   satisfying `(C1)`, `(C2)`, and the generalized conservation law (`SatisfiesGCL`).
2. **Benchmark test problem (`a = d = 1`, `b = 12`)**:
   `cookeTestVec` and `cookeTestEq`, global equilibrium and stability structure, absence of direct
   and generalized conservation laws, exact thresholds `m_P = 1`, `m_S = (ln 12) / 2`, `φ_P = 1`,
   and `φ_S = 2 / ln 12`, unconditional positivity and LAS preservation of the generalized NSFD
   scheme (`m = 5/2`, `3/2`) and Mickens nonstandard Euler scheme (`τ = 5/2`, `3/2`),
   instability of the standard Euler scheme at `Δt = 1`, and instability plus spurious positive
   equilibria of the explicit trapezoidal two-stage Runge–Kutta scheme (`Δt ∈ {1, 6/5}`).

## Main declarations

* `Papers.arxiv_2311_15641.singleSpeciesVec`, `Papers.arxiv_2311_15641.IsCookeBirthRate`,
  `Papers.arxiv_2311_15641.birthB1`, `Papers.arxiv_2311_15641.birthB2`,
  `Papers.arxiv_2311_15641.birthB3`.
* `Papers.arxiv_2311_15641.isCookeBirthRate_birthB1`,
  `Papers.arxiv_2311_15641.isCookeBirthRate_birthB2`,
  `Papers.arxiv_2311_15641.isCookeBirthRate_birthB3`.
* `Papers.arxiv_2311_15641.singleSpeciesVec_satisfiesConditionC1`,
  `Papers.arxiv_2311_15641.existsUnique_pos_eq_of_isCookeBirthRate`,
  `Papers.arxiv_2311_15641.singleSpeciesVec_equilibria_and_c2On`,
  `Papers.arxiv_2311_15641.singleSpeciesB3Vec`,
  `Papers.arxiv_2311_15641.singleSpeciesB3Vec_properties`.
* `Papers.arxiv_2311_15641.cookeTestVec`, `Papers.arxiv_2311_15641.cookeTestEq`,
  `Papers.arxiv_2311_15641.cookeTestVec_global_dynamics`,
  `Papers.arxiv_2311_15641.cookeTestVec_thresholds`.
* `Papers.arxiv_2311_15641.cookeTestVec_nsfd_five_halves`,
  `Papers.arxiv_2311_15641.cookeTestVec_nsfd_three_halves`,
  `Papers.arxiv_2311_15641.cookeTestVec_nonstandardEuler_five_halves`,
  `Papers.arxiv_2311_15641.cookeTestVec_nonstandardEuler_three_halves`,
  `Papers.arxiv_2311_15641.cookeTestVec_standardEuler_unstable_one`,
  `Papers.arxiv_2311_15641.explicitTrapezoidalRK2Step`,
  `Papers.arxiv_2311_15641.cookeTestVec_rk2_pathology`.

## Source correspondence

* `Hoang-BookChapter_Finalform.tex` (`arXiv:2311.15641v1`, Example 4.1):
  - `\label{eq:5}`, `(A1)–(A3)`, `(B1)–(B3)` (lines 780–795): `singleSpeciesVec`,
    `IsCookeBirthRate`, `birthB1`, `birthB2`, `birthB3`, `isCookeBirthRate_birthB1`,
    `isCookeBirthRate_birthB2`, `isCookeBirthRate_birthB3`,
    `singleSpeciesVec_satisfiesConditionC1`, `existsUnique_pos_eq_of_isCookeBirthRate`,
    `singleSpeciesVec_equilibria_and_c2On`, `singleSpeciesB3Vec`,
    `singleSpeciesVec_birthB3_eq`, `singleSpeciesB3Vec_properties`.
  - Benchmark test problem, `\label{tabl2}`
    (lines 798–1088): `cookeTestVec`, `cookeTestEq`, `cookeTestVec_global_dynamics`,
    `cookeTestVec_no_conservation_laws`, `log_twelve_bounds`, `cookeTestVec_thresholds`,
    `cookeTestVec_nsfd_five_halves`, `cookeTestVec_nsfd_three_halves`,
    `cookeTestVec_nonstandardEuler_five_halves`, `cookeTestVec_nonstandardEuler_three_halves`,
    `cookeTestVec_standardEuler_unstable_one`, `explicitTrapezoidalRK2Step`,
    `cookeTestVec_rk2_pathology`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2311_15641

open Filter Matrix Polynomial Set Topology
open scoped ENNReal

/-! ### 1. One-Dimensional Euclidean Calculus and Spectral Helpers -/

section Fin1Helpers

private lemma toLp_fin1_eq_smul_single (x : ℝ) :
    (WithLp.toLp 2 (fun _ : Fin 1 ↦ x) : EuclideanSpace ℝ (Fin 1)) =
      x • EuclideanSpace.single 0 1 := by
  ext i; rw [Fin.eq_zero i]; simp

private lemma eq_toLp_fin1 (y : EuclideanSpace ℝ (Fin 1)) :
    y = WithLp.toLp 2 (fun _ : Fin 1 ↦ y 0) := by
  ext i; rw [Fin.eq_zero i]

private lemma hasFDerivAt_fin1_of_hasDerivAt (g : ℝ → ℝ) {c : ℝ}
    {y : EuclideanSpace ℝ (Fin 1)} (hg : HasDerivAt g c (y 0)) :
    HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 1) ↦
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ g (z 0)) : EuclideanSpace ℝ (Fin 1)))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))) y := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (z 0)) (c • p0) y := by
    simpa [Function.comp_def, p0] using hg.comp_hasFDerivAt y p0.hasFDerivAt
  have hsmul := hcomp.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hfun : (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (z 0) • EuclideanSpace.single 0 1) =
      fun z ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ g (z 0)) :=
    funext fun z ↦ (toLp_fin1_eq_smul_single (g (z 0))).symm
  have hclm : (c • p0).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [map_smul, map_one]; ext v i; rw [Fin.eq_zero i]; simp [p0, mul_comm]
  rwa [hfun, hclm] at hsmul

private lemma contDiffAt_fin1_of_contDiffAt (g : ℝ → ℝ) {n : WithTop ℕ∞}
    {y : EuclideanSpace ℝ (Fin 1)} (hg : ContDiffAt ℝ n g (y 0)) :
    ContDiffAt ℝ n
      (fun z : EuclideanSpace ℝ (Fin 1) ↦
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ g (z 0)) : EuclideanSpace ℝ (Fin 1))) y := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let incl : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ g (z 0)) : EuclideanSpace ℝ (Fin 1))) =
      fun z ↦ incl (g (p0 z)) := by
    ext z i; rw [Fin.eq_zero i]; simp [incl, p0]
  rw [heq]
  exact incl.contDiff.contDiffAt.comp y (hg.comp y p0.contDiff.contDiffAt)

private lemma contDiff_fin1_of_contDiff (g : ℝ → ℝ) {n : WithTop ℕ∞} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n
      (fun z : EuclideanSpace ℝ (Fin 1) ↦
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ g (z 0)) : EuclideanSpace ℝ (Fin 1))) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_fin1_of_contDiffAt g hg.contDiffAt

private lemma contDiffAt_one_of_top {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : E) :
    ContDiffAt ℝ 1 f x :=
  hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))

private lemma eigenvalueSet_smul_one_fin1 (c : ℝ) :
    eigenvalueSet (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = {(c : ℂ)} := by
  have hdiag : c • (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ : Fin 1 ↦ c) := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
  ext z
  rw [mem_eigenvalueSet_iff, hdiag, Matrix.charpoly_diagonal]
  simp [sub_eq_zero]

private lemma isSpectrallyHyperbolic_smul_one_fin1 {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsSpectrallyHyperbolic := by
  rw [Matrix.isSpectrallyHyperbolic_iff]
  intro z hz
  have hzc : z = (c : ℂ) := by
    simpa only [eigenvalueSet_smul_one_fin1, mem_singleton_iff] using
      (mem_eigenvalueSet_iff.mpr hz)
  rw [hzc, Complex.ofReal_re]; exact hc

end Fin1Helpers

/-! ### 2. General Cooke Single-Species Population Model -/

section GeneralSingleSpecies

/-- Right-hand side vector field `N' = B(N) N - d N` of the Cooke single-species population model
on `EuclideanSpace ℝ (Fin 1)`. -/
def singleSpeciesVec (B : ℝ → ℝ) (d : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ B (y 0) * y 0 - d * y 0)

theorem singleSpeciesVec_def (B : ℝ → ℝ) (d : ℝ) :
    singleSpeciesVec B d = fun y ↦ WithLp.toLp 2 (fun _ ↦ B (y 0) * y 0 - d * y 0) := by rfl

@[simp]
theorem singleSpeciesVec_apply (B : ℝ → ℝ) (d : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    singleSpeciesVec B d y = WithLp.toLp 2 (fun _ ↦ B (y 0) * y 0 - d * y 0) := by rfl

theorem singleSpeciesVec_apply_coord (B : ℝ → ℝ) (d : ℝ) (y : EuclideanSpace ℝ (Fin 1))
    (i : Fin 1) : singleSpeciesVec B d y i = B (y 0) * y 0 - d * y 0 := by rfl

/-- **Cooke per-capita birth rate hypotheses `(A1)–(A3)`** relative to a death rate `d > 0`:
`(A1)` `B(N) > 0` on `(0, ∞)`, `(A2)` `B` is `C¹` on `(0, ∞)` with `B'(N) < 0` on `(0, ∞)`, and
`(A3)` `lim_{N → 0⁺} B(N) > d` (finite limit `> d` or `+∞`) and `lim_{N → ∞} B(N) < d`. -/
def IsCookeBirthRate (B : ℝ → ℝ) (d : ℝ) : Prop :=
  0 < d ∧ (∀ N > 0, 0 < B N) ∧ (ContDiffOn ℝ 1 B (Ioi 0) ∧ ∀ N > 0, deriv B N < 0) ∧
    (((∃ L₀ > d, Tendsto B (𝓝[>] 0) (𝓝 L₀)) ∨ Tendsto B (𝓝[>] 0) atTop) ∧
      ∃ L_inf < d, Tendsto B atTop (𝓝 L_inf))

theorem isCookeBirthRate_def (B : ℝ → ℝ) (d : ℝ) :
    IsCookeBirthRate B d = (0 < d ∧ (∀ N > 0, 0 < B N) ∧
      (ContDiffOn ℝ 1 B (Ioi 0) ∧ ∀ N > 0, deriv B N < 0) ∧
      (((∃ L₀ > d, Tendsto B (𝓝[>] 0) (𝓝 L₀)) ∨ Tendsto B (𝓝[>] 0) atTop) ∧
        ∃ L_inf < d, Tendsto B atTop (𝓝 L_inf))) := by rfl

@[simp, grind =]
theorem isCookeBirthRate_iff {B : ℝ → ℝ} {d : ℝ} :
    IsCookeBirthRate B d ↔ 0 < d ∧ (∀ N > 0, 0 < B N) ∧
      (ContDiffOn ℝ 1 B (Ioi 0) ∧ ∀ N > 0, deriv B N < 0) ∧
      (((∃ L₀ > d, Tendsto B (𝓝[>] 0) (𝓝 L₀)) ∨ Tendsto B (𝓝[>] 0) atTop) ∧
        ∃ L_inf < d, Tendsto B atTop (𝓝 L_inf)) := by exact Iff.rfl

/-- Exponential Ricker–Nicholson–Bailey per-capita birth rate `B₁(N) = b exp(-a N)`. -/
noncomputable def birthB1 (a b N : ℝ) : ℝ := b * Real.exp (-a * N)

theorem birthB1_def (a b : ℝ) : birthB1 a b = fun N ↦ b * Real.exp (-a * N) := by rfl

@[simp, grind =]
theorem birthB1_apply (a b N : ℝ) : birthB1 a b N = b * Real.exp (-a * N) := by rfl

/-- Smoothness of `birthB1 a b` on `ℝ`. -/
theorem contDiff_birthB1 (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (birthB1 a b) := by
  rw [birthB1_def]
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- For `0 < a`, `0 < d`, and `d < b`, `birthB1 a b` satisfies `IsCookeBirthRate`. -/
theorem isCookeBirthRate_birthB1 {a b d : ℝ} (ha : 0 < a) (hd : 0 < d) (hdb : d < b) :
    IsCookeBirthRate (birthB1 a b) d := by
  have hb : 0 < b := hd.trans hdb
  have hc1 : ContDiffOn ℝ 1 (birthB1 a b) (Ioi 0) :=
    fun N _ ↦ (contDiffAt_one_of_top (contDiff_birthB1 a b) N).contDiffWithinAt
  rw [isCookeBirthRate_iff]
  refine ⟨hd, fun N _ ↦ mul_pos hb (Real.exp_pos _), ⟨hc1, fun N _ ↦ ?_⟩,
    ⟨Or.inl ⟨b, hdb, ?_⟩, 0, hd, ?_⟩⟩
  · have hd1 : HasDerivAt (birthB1 a b) (-a * b * Real.exp (-a * N)) N := by
      rw [birthB1_def]
      exact ((((hasDerivAt_id N).const_mul (-a)).exp).const_mul b).congr_deriv
        (by simp only [id_eq]; ring)
    rw [hd1.deriv]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hb) (Real.exp_pos _)
  · have hcont : ContinuousAt (birthB1 a b) 0 := (contDiff_birthB1 a b).continuous.continuousAt
    simpa [birthB1_apply] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · rw [birthB1_def]
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))).const_mul b

/-- Beverton–Holt / Maynard Smith–Slatkin per-capita birth rate `B₂(N) = p / (q + N^r)`. -/
noncomputable def birthB2 (p q r N : ℝ) : ℝ := p / (q + N ^ r)

theorem birthB2_def (p q r : ℝ) : birthB2 p q r = fun N ↦ p / (q + N ^ r) := by rfl

@[simp, grind =]
theorem birthB2_apply (p q r N : ℝ) : birthB2 p q r N = p / (q + N ^ r) := by rfl

/-- For `0 < p`, `0 < q`, `0 < r`, `0 < d`, and `q * d < p`, `birthB2 p q r` satisfies
`IsCookeBirthRate`. -/
theorem isCookeBirthRate_birthB2 {p q r d : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hd : 0 < d) (hqd : q * d < p) :
    IsCookeBirthRate (birthB2 p q r) d := by
  rw [isCookeBirthRate_iff]
  refine ⟨hd, fun N hN ↦ div_pos hp (add_pos hq (Real.rpow_pos_of_pos hN r)), ⟨?_, fun N hN ↦ ?_⟩,
    ⟨Or.inl ⟨p / q, (lt_div_iff₀ hq).mpr (by linarith), ?_⟩, 0, hd, ?_⟩⟩
  · rw [birthB2_def]
    have hrpow : ContDiffOn ℝ 1 (fun N : ℝ ↦ N ^ r) (Ioi 0) := fun N hN ↦
      (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hN)).contDiffWithinAt
    exact contDiffOn_const.div (contDiffOn_const.add hrpow)
      fun N hN ↦ (add_pos hq (Real.rpow_pos_of_pos hN r)).ne'
  · have hden : 0 < q + N ^ r := add_pos hq (Real.rpow_pos_of_pos hN r)
    have hd_rpow : HasDerivAt (fun x : ℝ ↦ q + x ^ r) (r * N ^ (r - 1)) N := by
      simpa using (Real.hasDerivAt_rpow_const (p := r) (Or.inl hN.ne')).const_add q
    have hd_div : HasDerivAt (birthB2 p q r) (-(p * (r * N ^ (r - 1))) / (q + N ^ r) ^ 2) N := by
      rw [show birthB2 p q r = fun x : ℝ ↦ p * (q + x ^ r)⁻¹ from
        funext fun x ↦ by rw [birthB2_apply, div_eq_mul_inv]]
      exact ((hd_rpow.inv hden.ne').const_mul p).congr_deriv (by ring)
    rw [hd_div.deriv]
    exact div_neg_of_neg_of_pos
      (neg_lt_zero.mpr (mul_pos hp (mul_pos hr (Real.rpow_pos_of_pos hN (r - 1)))))
      (sq_pos_of_pos hden)
  · rw [birthB2_def]
    have h0 := Real.continuousAt_rpow_const 0 r (Or.inr hr.le)
    have hden : Tendsto (fun N : ℝ ↦ q + N ^ r) (𝓝[>] 0) (𝓝 q) := by
      simpa [Real.zero_rpow hr.ne'] using
        (tendsto_const_nhds.add h0.tendsto).mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.div hden hq.ne'
  · rw [birthB2_def]
    have htop : Tendsto (fun N : ℝ ↦ q + N ^ r) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_rpow_atTop hr)
    simpa using tendsto_const_nhds.div_atTop htop

/-- Constant-immigration per-capita birth rate `B₃(N) = A / N + c`. -/
noncomputable def birthB3 (A c N : ℝ) : ℝ := A / N + c

theorem birthB3_def (A c : ℝ) : birthB3 A c = fun N ↦ A / N + c := by rfl

@[simp, grind =]
theorem birthB3_apply (A c N : ℝ) : birthB3 A c N = A / N + c := by rfl

/-- For `0 < A`, `0 < c`, and `c < d`, `birthB3 A c` satisfies `IsCookeBirthRate`. -/
theorem isCookeBirthRate_birthB3 {A c d : ℝ} (hA : 0 < A) (hc : 0 < c) (hcd : c < d) :
    IsCookeBirthRate (birthB3 A c) d := by
  rw [isCookeBirthRate_iff]
  refine ⟨hc.trans hcd, fun N hN ↦ add_pos (div_pos hA hN) hc, ⟨?_, fun N hN ↦ ?_⟩,
    ⟨Or.inr ?_, c, hcd, ?_⟩⟩
  · rw [birthB3_def]
    exact (contDiffOn_const.div contDiffOn_id fun N hN ↦ ne_of_gt hN).add contDiffOn_const
  · have hd_div : HasDerivAt (birthB3 A c) (-A / N ^ 2) N := by
      rw [show birthB3 A c = fun x : ℝ ↦ A * x⁻¹ + c from
        funext fun x ↦ by rw [birthB3_apply, div_eq_mul_inv]]
      exact (((hasDerivAt_inv hN.ne').const_mul A).add_const c).congr_deriv (by ring)
    rw [hd_div.deriv]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hA) (sq_pos_of_pos hN)
  · rw [birthB3_def]
    simpa [div_eq_mul_inv] using
      (Filter.Tendsto.const_mul_atTop hA tendsto_inv_nhdsGT_zero).atTop_add tendsto_const_nhds
  · rw [birthB3_def]
    have hzero : Tendsto (fun N : ℝ ↦ A * N⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul A
    simpa [div_eq_mul_inv] using hzero.add_const c

/-- **Condition `(C1)` for the Cooke single-species model**: whenever `B(N) ≥ 0` on `(0, ∞)`,
`singleSpeciesVec B d` satisfies `SatisfiesConditionC1` with parameter `α = d`. -/
theorem singleSpeciesVec_satisfiesConditionC1 {B : ℝ → ℝ} (d : ℝ) (hB : ∀ N > 0, 0 ≤ B N) :
    SatisfiesConditionC1 (singleSpeciesVec B d) d := by
  rw [satisfiesConditionC1_iff]
  intro y hy i
  rw [Fin.eq_zero i, singleSpeciesVec_apply_coord,
    show B (y 0) * y 0 - d * y 0 + d * y 0 = B (y 0) * y 0 by ring]
  rcases eq_or_lt_of_le (ODE.mem_nonnegOrthant_iff.mp hy 0) with h0 | hpos
  · simp [← h0]
  · exact mul_nonneg (hB (y 0) hpos) hpos.le

/-- **Existence and uniqueness of the positive carrying-capacity equilibrium `N* = B⁻¹(d)`**:
under `IsCookeBirthRate B d`, there exists a unique `N* > 0` such that `B(N*) = d`. -/
theorem existsUnique_pos_eq_of_isCookeBirthRate {B : ℝ → ℝ} {d : ℝ}
    (hB : IsCookeBirthRate B d) :
    ∃! Nstar : ℝ, 0 < Nstar ∧ B Nstar = d := by
  obtain ⟨_, _, ⟨hB_c1, hB_deriv⟩, hlim0, L_inf, hL_inf_lt, hlim_top⟩ :=
    isCookeBirthRate_iff.mp hB
  have hanti : StrictAntiOn B (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (hB_c1.differentiableOn one_ne_zero).continuousOn fun x hx ↦ ?_
    rw [interior_Ioi] at hx; exact hB_deriv x hx
  have hev0 : ∀ᶠ N in 𝓝[>] (0 : ℝ), d < B N :=
    hlim0.elim (fun ⟨L₀, hL₀_gt, hL₀⟩ ↦ hL₀.eventually (Ioi_mem_nhds hL₀_gt))
      fun htop ↦ htop.eventually (eventually_gt_atTop d)
  obtain ⟨a, ha_gt, ha_pos⟩ := ((hev0.and self_mem_nhdsWithin).frequently).exists
  obtain ⟨b, hb_ge, hb_lt⟩ :=
    ((eventually_ge_atTop (a + 1)).and (hlim_top.eventually (Iio_mem_nhds hL_inf_lt))).exists
  have hsub : Icc a b ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha_pos hx.1
  obtain ⟨Nstar, hN_mem, hBN⟩ := intermediate_value_Icc' (by linarith : a ≤ b)
    (hB_c1.continuousOn.mono hsub) ⟨hb_lt.le, ha_gt.le⟩
  exact ⟨Nstar, ⟨hsub hN_mem, hBN⟩,
    fun N ⟨hN, hEq⟩ ↦ hanti.injOn hN (hsub hN_mem) (hEq.trans hBN.symm)⟩

/-- **Equilibria, stability dichotomy, and Condition `(C2)` on `ℝ₊` for `singleSpeciesVec`**:
when `IsCookeBirthRate B d` holds and `B` is `C¹` at `0` (covering `B₁` and `C¹`-at-`0` instances
of `B₂`), `d < B(0)` holds automatically, there is a unique `N* > 0` with `B(N*) = d`, the
equilibria in `ℝ₊` are `{0, N*}`, `0` is Lyapunov unstable, `N*` is locally asymptotically stable,
and `SatisfiesConditionC2On (singleSpeciesVec B d) (ODE.nonnegOrthant (Fin 1))` holds. -/
theorem singleSpeciesVec_equilibria_and_c2On {B : ℝ → ℝ} {d : ℝ}
    (hB : IsCookeBirthRate B d) (hB0_c1 : ContDiffAt ℝ 1 B 0) :
    d < B 0 ∧ ∃! Nstar : ℝ, 0 < Nstar ∧ B Nstar = d ∧
      equilibriumSetOn (singleSpeciesVec B d) (ODE.nonnegOrthant (Fin 1)) =
        {0, WithLp.toLp 2 (fun _ ↦ Nstar)} ∧
      ¬ ODE.IsLyapunovStable (singleSpeciesVec B d) 0 ∧
      ODE.IsLocallyAsymptoticallyStable (singleSpeciesVec B d) (WithLp.toLp 2 (fun _ ↦ Nstar)) ∧
      SatisfiesConditionC2On (singleSpeciesVec B d) (ODE.nonnegOrthant (Fin 1)) := by
  obtain ⟨_, _, ⟨hB_c1_pos, hB_deriv_neg⟩, hlim0, _⟩ := isCookeBirthRate_iff.mp hB
  have h0_lim : Tendsto B (𝓝[>] 0) (𝓝 (B 0)) :=
    hB0_c1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hdB0 : d < B 0 := by
    rcases hlim0 with ⟨L₀, hL₀_gt, hL₀⟩ | htop
    · rwa [tendsto_nhds_unique h0_lim hL₀]
    · exact False.elim (not_tendsto_atTop_of_tendsto_nhds h0_lim htop)
  obtain ⟨Nstar, ⟨hN_pos, hBN⟩, huniq⟩ := existsUnique_pos_eq_of_isCookeBirthRate hB
  let ystar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ Nstar)
  have heq_set : equilibriumSetOn (singleSpeciesVec B d) (ODE.nonnegOrthant (Fin 1)) =
      {0, ystar} := by
    ext y; rw [mem_equilibriumSetOn_iff, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hy_nn, hy_eq⟩ ↦ ?_, fun hmem ↦ ?_⟩
    · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hy_eq
      simp only [singleSpeciesVec_apply, PiLp.toLp_apply, PiLp.zero_apply] at h0
      rcases mul_eq_zero.mp (show (B (y 0) - d) * y 0 = 0 by linear_combination h0) with hBd | hy0
      · have hy_pos : 0 < y 0 := lt_of_le_of_ne (ODE.mem_nonnegOrthant_iff.mp hy_nn 0)
          fun hzero ↦ by rw [← hzero] at hBd; linarith
        exact Or.inr (by rw [eq_toLp_fin1 y, huniq (y 0) ⟨hy_pos, sub_eq_zero.mp hBd⟩])
      · exact Or.inl (by rw [eq_toLp_fin1 y, hy0]; ext i; simp)
    · rcases hmem with rfl | rfl
      · exact ⟨ODE.zero_mem_nonnegOrthant (Fin 1), by ext i; simp⟩
      · exact ⟨ODE.mem_nonnegOrthant_iff.mpr fun _ ↦ hN_pos.le, by ext i; simp [ystar, hBN]⟩
  have hf0 : singleSpeciesVec B d 0 = 0 := by ext i; simp
  have hc1_at_0 : ContDiffAt ℝ 1 (singleSpeciesVec B d) 0 := by
    rw [singleSpeciesVec_def]
    exact contDiffAt_fin1_of_contDiffAt (fun N ↦ B N * N - d * N)
      (by simpa using (hB0_c1.mul contDiffAt_id).sub (contDiffAt_const.mul contDiffAt_id))
  have hfderiv_0 : HasFDerivAt (singleSpeciesVec B d)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) ((B 0 - d) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) 0 := by
    rw [singleSpeciesVec_def]
    refine hasFDerivAt_fin1_of_hasDerivAt (fun N ↦ B N * N - d * N) ?_
    rw [PiLp.zero_apply]
    have hdB : HasDerivAt B (deriv B 0) 0 := (hB0_c1.differentiableAt one_ne_zero).hasDerivAt
    exact ((hdB.mul (hasDerivAt_id 0)).sub
      ((hasDerivAt_const 0 d).mul (hasDerivAt_id 0))).congr_deriv (by simp only [id_eq]; ring)
  have hunst_0 : ¬ ODE.IsLyapunovStable (singleSpeciesVec B d) 0 :=
    continuousIndirectLyapunov_unstable hf0 hc1_at_0 hfderiv_0
      ⟨((B 0 - d : ℝ) : ℂ), by rw [eigenvalueSet_smul_one_fin1]; rfl, by simp [sub_pos.mpr hdB0]⟩
  have hhyp_0 : ODE.IsHyperbolicEquilibrium (singleSpeciesVec B d) 0 :=
    (ODE.isHyperbolicEquilibrium_euclidean_iff hf0 hfderiv_0).mpr
      (isSpectrallyHyperbolic_smul_one_fin1 (sub_pos.mpr hdB0).ne')
  have hf_ystar : singleSpeciesVec B d ystar = 0 := by ext i; simp [ystar, hBN]
  have hfderiv_ystar : HasFDerivAt (singleSpeciesVec B d) (Matrix.toEuclideanCLM (𝕜 := ℝ)
      ((deriv B Nstar * Nstar) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ystar := by
    rw [singleSpeciesVec_def]
    refine hasFDerivAt_fin1_of_hasDerivAt (fun N ↦ B N * N - d * N) ?_
    have hdB : HasDerivAt B (deriv B Nstar) Nstar :=
      ((hB_c1_pos.contDiffAt (Ioi_mem_nhds hN_pos)).differentiableAt one_ne_zero).hasDerivAt
    exact ((hdB.mul (hasDerivAt_id Nstar)).sub
      ((hasDerivAt_const Nstar d).mul (hasDerivAt_id Nstar))).congr_deriv
      (by simp only [id_eq, hBN]; ring)
  have hlam_neg : deriv B Nstar * Nstar < 0 :=
    mul_neg_of_neg_of_pos (hB_deriv_neg Nstar hN_pos) hN_pos
  have hlas_ystar : ODE.IsLocallyAsymptoticallyStable (singleSpeciesVec B d) ystar := by
    refine continuousIndirectLyapunov_las hf_ystar hfderiv_ystar fun z hz ↦ ?_
    rw [eigenvalueSet_smul_one_fin1, mem_singleton_iff] at hz
    rw [hz, Complex.ofReal_re]; exact hlam_neg
  have hhyp_ystar : ODE.IsHyperbolicEquilibrium (singleSpeciesVec B d) ystar :=
    (ODE.isHyperbolicEquilibrium_euclidean_iff hf_ystar hfderiv_ystar).mpr
      (isSpectrallyHyperbolic_smul_one_fin1 hlam_neg.ne)
  have hc2 : SatisfiesConditionC2On (singleSpeciesVec B d) (ODE.nonnegOrthant (Fin 1)) := by
    rw [satisfiesConditionC2On_iff, heq_set]
    refine ⟨(finite_singleton ystar).insert 0, fun y hy ↦ ?_⟩
    rcases mem_insert_iff.mp hy with rfl | hy'
    · exact hhyp_0
    · rw [mem_singleton_iff.mp hy']; exact hhyp_ystar
  exact ⟨hdB0, Nstar, ⟨hN_pos, hBN, heq_set, hunst_0, hlas_ystar, hc2⟩,
    fun N ⟨hN, hEq, _, _, _, _⟩ ↦ huniq N ⟨hN, hEq⟩⟩

/-- Smooth affine-linear single-species vector field `N' = A + (c - d) N` obtained from `B₃`. -/
def singleSpeciesB3Vec (A c d : ℝ) (y : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ A + (c - d) * y 0)

theorem singleSpeciesB3Vec_def (A c d : ℝ) :
    singleSpeciesB3Vec A c d = fun y ↦ WithLp.toLp 2 (fun _ ↦ A + (c - d) * y 0) := by rfl

@[simp]
theorem singleSpeciesB3Vec_apply (A c d : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    singleSpeciesB3Vec A c d y = WithLp.toLp 2 (fun _ ↦ A + (c - d) * y 0) := by rfl

theorem singleSpeciesB3Vec_apply_coord (A c d : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    singleSpeciesB3Vec A c d y i = A + (c - d) * y 0 := by rfl

/-- On `{y | y 0 ≠ 0}` (in particular on `(0, ∞)`), `singleSpeciesVec (birthB3 A c) d` agrees
identically with the affine-linear vector field `singleSpeciesB3Vec A c d`. -/
theorem singleSpeciesVec_birthB3_eq {A c d : ℝ} {y : EuclideanSpace ℝ (Fin 1)} (hy : y 0 ≠ 0) :
    singleSpeciesVec (birthB3 A c) d y = singleSpeciesB3Vec A c d y := by
  ext i
  rw [Fin.eq_zero i, singleSpeciesVec_apply_coord, singleSpeciesB3Vec_apply_coord, birthB3_apply]
  linear_combination div_mul_cancel₀ A hy

/-- Affine-linear decomposition `singleSpeciesB3Vec A c d y = A e₀ + (c - d) y` and verification
of Conditions `(C1)`, `(C2)`, and `SatisfiesGCL` for `0 < A` and `0 < c < d`. -/
theorem singleSpeciesB3Vec_properties {A c d : ℝ} (hA : 0 < A) (hc : 0 < c) (hcd : c < d) :
    let ystar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ A / (d - c))
    (∀ y : EuclideanSpace ℝ (Fin 1),
        singleSpeciesB3Vec A c d y = WithLp.toLp 2 (fun _ ↦ A) + (c - d) • y) ∧
      ContDiff ℝ (⊤ : ℕ∞) (singleSpeciesB3Vec A c d) ∧
      SatisfiesConditionC1 (singleSpeciesB3Vec A c d) d ∧
      equilibriumSet (singleSpeciesB3Vec A c d) = {ystar} ∧
      ODE.IsLocallyAsymptoticallyStable (singleSpeciesB3Vec A c d) ystar ∧
      SatisfiesConditionC2 (singleSpeciesB3Vec A c d) ∧
      SatisfiesGCL (singleSpeciesB3Vec A c d) A (d - c) := by
  intro ystar
  have hdc_pos : 0 < d - c := sub_pos.mpr hcd
  have hcd_neg : c - d < 0 := sub_neg.mpr hcd
  have haff : ∀ y : EuclideanSpace ℝ (Fin 1),
      singleSpeciesB3Vec A c d y = WithLp.toLp 2 (fun _ ↦ A) + (c - d) • y := fun y ↦ by
    ext i; rw [Fin.eq_zero i, singleSpeciesB3Vec_apply_coord]; simp
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (singleSpeciesB3Vec A c d) := by
    rw [singleSpeciesB3Vec_def]
    exact contDiff_fin1_of_contDiff _ (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hc1 : SatisfiesConditionC1 (singleSpeciesB3Vec A c d) d := by
    rw [satisfiesConditionC1_iff]; intro y hy i
    rw [Fin.eq_zero i, singleSpeciesB3Vec_apply_coord]
    nlinarith [ODE.mem_nonnegOrthant_iff.mp hy 0]
  have heq : equilibriumSet (singleSpeciesB3Vec A c d) = {ystar} := by
    ext y; rw [mem_equilibriumSet_iff, mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hy
      simp only [singleSpeciesB3Vec_apply, PiLp.toLp_apply, PiLp.zero_apply] at h0
      rw [eq_toLp_fin1 y, show y 0 = A / (d - c) by rw [eq_div_iff hdc_pos.ne']; linarith]
    · rw [hy]; ext i
      simp only [singleSpeciesB3Vec_apply, PiLp.toLp_apply, PiLp.zero_apply, ystar]
      linarith [div_mul_cancel₀ A hdc_pos.ne']
  have hf_ystar : singleSpeciesB3Vec A c d ystar = 0 :=
    mem_equilibriumSet_iff.mp (heq.symm ▸ mem_singleton ystar)
  have hfderiv : HasFDerivAt (singleSpeciesB3Vec A c d)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) ((c - d) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ystar := by
    rw [singleSpeciesB3Vec_def]
    refine hasFDerivAt_fin1_of_hasDerivAt (fun x ↦ A + (c - d) * x) ?_
    simpa using ((hasDerivAt_id (ystar 0)).const_mul (c - d)).const_add A
  have hlas : ODE.IsLocallyAsymptoticallyStable (singleSpeciesB3Vec A c d) ystar := by
    refine continuousIndirectLyapunov_las hf_ystar hfderiv fun z hz ↦ ?_
    rw [eigenvalueSet_smul_one_fin1, mem_singleton_iff] at hz
    rw [hz, Complex.ofReal_re]; exact hcd_neg
  have hc2 : SatisfiesConditionC2 (singleSpeciesB3Vec A c d) := by
    rw [satisfiesConditionC2_iff, heq]
    refine ⟨finite_singleton ystar, fun y hy ↦ ?_⟩
    rw [mem_singleton_iff.mp hy]
    exact (ODE.isHyperbolicEquilibrium_euclidean_iff hf_ystar hfderiv).mpr
      (isSpectrallyHyperbolic_smul_one_fin1 hcd_neg.ne)
  have hgcl : SatisfiesGCL (singleSpeciesB3Vec A c d) A (d - c) := by
    rw [satisfiesGCL_iff]; refine ⟨hA, hdc_pos, fun y ↦ ?_⟩
    simp only [totalPop_apply, Fin.sum_univ_one, singleSpeciesB3Vec_apply_coord]; ring
  exact ⟨haff, hsmooth, hc1, heq, hlas, hc2, hgcl⟩

end GeneralSingleSpecies

/-! ### 3. Benchmark Test Problem (`a = d = 1`, `b = 12`) -/

section BenchmarkTestProblem

/-- Benchmark single-species vector field `N' = 12 exp(-N) N - N` (`a = d = 1`, `b = 12`). -/
noncomputable def cookeTestVec : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  singleSpeciesVec (birthB1 1 12) 1

theorem cookeTestVec_def : cookeTestVec = singleSpeciesVec (birthB1 1 12) 1 := by rfl

@[simp]
theorem cookeTestVec_apply (y : EuclideanSpace ℝ (Fin 1)) :
    cookeTestVec y = WithLp.toLp 2 (fun _ ↦ 12 * Real.exp (-y 0) * y 0 - y 0) := by
  simp [cookeTestVec_def]

theorem cookeTestVec_apply_coord (y : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    cookeTestVec y i = 12 * Real.exp (-y 0) * y 0 - y 0 := by simp [cookeTestVec_def]

/-- Positive carrying-capacity equilibrium `N* = ln 12 = -ln(1/12) / 1` of `cookeTestVec`. -/
noncomputable def cookeTestEq : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ Real.log 12)

theorem cookeTestEq_def : cookeTestEq = WithLp.toLp 2 (fun _ ↦ Real.log 12) := by rfl

@[simp]
theorem cookeTestEq_apply (i : Fin 1) : cookeTestEq i = Real.log 12 := by rfl

/-- Bounds `2 < ln 12 < 5/2 < 3` on the positive equilibrium coordinate `ln 12`. -/
theorem log_twelve_bounds : 2 < Real.log 12 ∧ Real.log 12 < 5 / 2 ∧ Real.log 12 < 3 := by
  have hexp1_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp1_gt : (2718 : ℝ) / 1000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hgt2 : 2 < Real.log 12 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 12),
      show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hlt52 : Real.log 12 < 5 / 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 12)]
    refine lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le ?_
    have hsq : (Real.exp (5 / 2)) ^ 2 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    rw [hsq]
    linarith [pow_lt_pow_left₀ hexp1_gt (by positivity) (by decide : 5 ≠ 0),
      show (12 : ℝ) ^ 2 < ((2718 : ℝ) / 1000) ^ 5 by norm_num]
  exact ⟨hgt2, hlt52, hlt52.trans (by norm_num)⟩

private lemma contDiff_cookeTestVec : ContDiff ℝ (⊤ : ℕ∞) cookeTestVec := by
  rw [cookeTestVec_def, singleSpeciesVec_def]
  exact contDiff_fin1_of_contDiff _
    (((contDiff_birthB1 1 12).mul contDiff_id).sub (contDiff_const.mul contDiff_id))

private lemma hasFDerivAt_cookeTestVec_eq :
    HasFDerivAt cookeTestVec
      (Matrix.toEuclideanCLM (𝕜 := ℝ) ((-Real.log 12) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      cookeTestEq := by
  rw [funext cookeTestVec_apply]
  refine hasFDerivAt_fin1_of_hasDerivAt (fun x ↦ 12 * Real.exp (-x) * x - x) ?_
  rw [cookeTestEq_apply]
  have hexp_log : Real.exp (-Real.log 12) = (12 : ℝ)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 12)]
  have hd1 : HasDerivAt (fun x : ℝ ↦ 12 * Real.exp (-x)) (-12 * Real.exp (-Real.log 12))
      (Real.log 12) :=
    (((hasDerivAt_id (Real.log 12)).neg.exp).const_mul 12).congr_deriv
      (by simp only [Pi.neg_apply, id_eq]; ring)
  exact ((hd1.mul (hasDerivAt_id (Real.log 12))).sub (hasDerivAt_id (Real.log 12))).congr_deriv
    (by simp only [id_eq, hexp_log]; ring)

/-- **Global continuous-time dynamics of `cookeTestVec`**: `cookeTestVec` is smooth, satisfies
`SatisfiesConditionC1 cookeTestVec 1`, has global equilibrium set `{0, cookeTestEq}`, unique LAS
equilibrium `{cookeTestEq}`, global `SatisfiesConditionC2 cookeTestVec`, and
`lasSpectrum cookeTestVec = {(-(Real.log 12) : ℂ)}`. -/
theorem cookeTestVec_global_dynamics :
    ContDiff ℝ (⊤ : ℕ∞) cookeTestVec ∧ SatisfiesConditionC1 cookeTestVec 1 ∧
      equilibriumSet cookeTestVec = {0, cookeTestEq} ∧
      ¬ ODE.IsLyapunovStable cookeTestVec 0 ∧
      stableEquilibriumSet cookeTestVec = {cookeTestEq} ∧
      SatisfiesConditionC2 cookeTestVec ∧
      lasSpectrum cookeTestVec = {(-(Real.log 12) : ℂ)} := by
  have hcooke := isCookeBirthRate_birthB1 (a := 1) (b := 12) (d := 1)
    one_pos one_pos (by norm_num)
  have hc1 : SatisfiesConditionC1 cookeTestVec 1 := by
    rw [cookeTestVec_def]
    exact singleSpeciesVec_satisfiesConditionC1 1 fun N _ ↦ by rw [birthB1_apply]; positivity
  obtain ⟨_, Nstar, ⟨_, hBN, heq_on, hunst0, hlas_N, hc2_on⟩, _⟩ :=
    singleSpeciesVec_equilibria_and_c2On hcooke (contDiffAt_one_of_top (contDiff_birthB1 1 12) 0)
  rw [← cookeTestVec_def] at heq_on hunst0 hlas_N hc2_on
  have hN_eq : Nstar = Real.log 12 := by
    rw [birthB1_apply, neg_one_mul] at hBN
    have hexp : Real.exp (-Nstar) = (12 : ℝ)⁻¹ :=
      mul_left_cancel₀ (by norm_num : (12 : ℝ) ≠ 0) (by linarith)
    have hlog := congrArg Real.log hexp
    rw [Real.log_exp, Real.log_inv] at hlog; linarith
  have hystar_eq : (WithLp.toLp 2 (fun _ : Fin 1 ↦ Nstar) : EuclideanSpace ℝ (Fin 1)) =
      cookeTestEq := by rw [hN_eq, cookeTestEq_def]
  rw [hystar_eq] at heq_on hlas_N
  have heq_eq_on : equilibriumSet cookeTestVec =
      equilibriumSetOn cookeTestVec (ODE.nonnegOrthant (Fin 1)) := by
    ext y; rw [mem_equilibriumSet_iff, mem_equilibriumSetOn_iff]
    refine ⟨fun hy ↦ ⟨ODE.mem_nonnegOrthant_iff.mpr fun i ↦ ?_, hy⟩, fun h ↦ h.2⟩
    rw [Fin.eq_zero i]
    by_contra hneg; push Not at hneg
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hy
    simp only [cookeTestVec_apply_coord, PiLp.zero_apply] at h0
    have hgt1 : 1 < Real.exp (-y 0) := Real.one_lt_exp_iff.mpr (by linarith)
    nlinarith
  have heq_global : equilibriumSet cookeTestVec = {0, cookeTestEq} := heq_eq_on.trans heq_on
  have hstab_set : stableEquilibriumSet cookeTestVec = {cookeTestEq} := by
    ext y
    simp only [mem_stableEquilibriumSet_iff, ← mem_equilibriumSet_iff, heq_global, mem_insert_iff,
      mem_singleton_iff]
    refine ⟨fun ⟨hy_mem, hy_las⟩ ↦ hy_mem.elim
      (fun h0 ↦ False.elim (hunst0 (h0 ▸ hy_las.isLyapunovStable))) id,
      fun hy_eq ↦ ⟨Or.inr hy_eq, hy_eq ▸ hlas_N⟩⟩
  have hc2 : SatisfiesConditionC2 cookeTestVec := by
    rw [satisfiesConditionC2_iff, heq_eq_on]
    exact satisfiesConditionC2On_iff.mp hc2_on
  have hjac : jacobianMatrix cookeTestVec cookeTestEq =
      (-Real.log 12) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    jacobianMatrix_of_hasFDerivAt hasFDerivAt_cookeTestVec_eq
  have hspec : lasSpectrum cookeTestVec = {(-(Real.log 12) : ℂ)} := by
    ext z
    rw [mem_lasSpectrum_iff, hstab_set]
    simp only [mem_singleton_iff, exists_eq_left, hjac, eigenvalueSet_smul_one_fin1]
    exact Complex.ofReal_neg (Real.log 12) ▸ Iff.rfl
  exact ⟨contDiff_cookeTestVec, hc1, heq_global, hunst0, hstab_set, hc2, hspec⟩

/-- Absence of direct and generalized conservation laws for `cookeTestVec`. -/
theorem cookeTestVec_no_conservation_laws :
    ¬ SatisfiesDCL cookeTestVec ∧ ∀ a₁ b₁ : ℝ, ¬ SatisfiesGCL cookeTestVec a₁ b₁ := by
  refine ⟨fun hdcl ↦ ?_, fun a₁ b₁ hgcl ↦ ?_⟩
  · have h1 := satisfiesDCL_iff.mp hdcl (WithLp.toLp 2 (fun _ ↦ Real.log 6))
    simp only [totalPop_apply, Fin.sum_univ_one, cookeTestVec_apply_coord,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 6)] at h1
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 6)]
  · obtain ⟨ha₁, _, hsum⟩ := satisfiesGCL_iff.mp hgcl
    have h0 := hsum 0
    simp only [totalPop_apply, Fin.sum_univ_one, cookeTestVec_apply_coord, PiLp.zero_apply,
      mul_zero, sub_self] at h0
    linarith

/-- **Exact NSFD and nonstandard Euler thresholds for `cookeTestVec`**:
`m_P = 1`, `m_S = (ln 12) / 2`, `max(m_P, m_S) = (ln 12) / 2 ∈ (1, 3/2)`, `φ_P = 1`,
`φ_S = ENNReal.ofReal (2 / ln 12)`, and `min(φ_P, φ_S) = ENNReal.ofReal (2 / ln 12)`. -/
theorem cookeTestVec_thresholds :
    mP 1 = 1 ∧ mS cookeTestVec = Real.log 12 / 2 ∧
      max (mP 1) (mS cookeTestVec) = Real.log 12 / 2 ∧
      1 < mS cookeTestVec ∧ mS cookeTestVec < 3 / 2 ∧ phiP 1 = 1 ∧
      phiS cookeTestVec = ENNReal.ofReal (2 / Real.log 12) ∧
      min (phiP 1) (phiS cookeTestVec) = ENNReal.ofReal (2 / Real.log 12) := by
  obtain ⟨hsmooth, _, _, _, _, hc2, hspec⟩ := cookeTestVec_global_dynamics
  obtain ⟨hlog_gt2, _, hlog_lt3⟩ := log_twelve_bounds
  have hlog_pos : 0 < Real.log 12 := by linarith
  have hmP : mP 1 = 1 := by simp [mP_apply]
  have hmS : mS cookeTestVec = Real.log 12 / 2 := by
    rw [mS_def, mSOn_def, lasSpectrumOn_univ, hspec, image_singleton, csSup_singleton]
    have hnorm : ‖(-(Real.log 12) : ℂ)‖ = Real.log 12 := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog_pos]
    rw [hnorm, Complex.neg_re, Complex.ofReal_re]; field_simp
  have hphiP : phiP 1 = 1 := by
    rw [phiP_def, ite_eq_right_iff.mpr (fun h ↦ by norm_num at h), inv_one, ENNReal.ofReal_one]
  have hphiS : phiS cookeTestVec = ENNReal.ofReal (2 / Real.log 12) := by
    have hne : (lasSpectrum cookeTestVec).Nonempty := hspec ▸ singleton_nonempty _
    rw [phiS_eq_ofReal_inv_mS hc2 (fun y _ ↦ contDiffAt_one_of_top hsmooth y) hne, hmS, inv_div]
  refine ⟨hmP, hmS, by rw [hmP, hmS, max_eq_right (by linarith)], by rw [hmS]; linarith,
    by rw [hmS]; linarith, hphiP, hphiS, ?_⟩
  rw [hphiP, hphiS, ← ENNReal.ofReal_one]
  exact min_eq_right (ENNReal.ofReal_le_ofReal ((div_le_one hlog_pos).mpr hlog_gt2.le))

/-- For every `m ≥ (ln 12) / 2` and positive denominator `φ`, `nsfdStep cookeTestVec m φ`
preserves positivity and global local asymptotic stability for all `Δt > 0`. -/
theorem cookeTestVec_nsfd_dynamic_consistency {m : ℝ} {phi : ℝ → ℝ}
    (hphi : IsPositiveDenominator phi) (hm : Real.log 12 / 2 ≤ m) :
    PreservesPositivity (nsfdStep cookeTestVec m phi) ∧
      PreservesLAS cookeTestVec (nsfdStep cookeTestVec m phi) := by
  obtain ⟨hsmooth, hc1, _, _, _, hc2, _⟩ := cookeTestVec_global_dynamics
  obtain ⟨hmP, hmS, _, hmS_gt1, _, _, _, _⟩ := cookeTestVec_thresholds
  exact ⟨nsfd_preservesPositivity hc1 hphi (by linarith),
    nsfd_preservesLAS hc2 (fun y _ ↦ contDiffAt_one_of_top hsmooth y) hphi (hmS.trans_le hm)⟩

/-- **NSFD dynamic consistency at `m = 5/2`** (`m = 2.5`) for any positive denominator `φ`
(including `φ = id`), together with first-order consistency when `IsAsymptoticDenominator φ`. -/
theorem cookeTestVec_nsfd_five_halves {phi : ℝ → ℝ} (hphi : IsPositiveDenominator phi) :
    PreservesPositivity (nsfdStep cookeTestVec (5 / 2) phi) ∧
      PreservesLAS cookeTestVec (nsfdStep cookeTestVec (5 / 2) phi) ∧
      (IsAsymptoticDenominator phi → ∀ y : EuclideanSpace ℝ (Fin 1),
        Tendsto (fun dt : ℝ ↦ dt⁻¹ • (nsfdStep cookeTestVec (5 / 2) phi dt y - y))
          (𝓝[>] (0 : ℝ)) (𝓝 (cookeTestVec y))) := by
  obtain ⟨hpos, hlas⟩ := cookeTestVec_nsfd_dynamic_consistency hphi
    (m := 5 / 2) (by linarith [log_twelve_bounds.2.2])
  exact ⟨hpos, hlas, fun hasymp y ↦ nsfdStep_consistent_first_order hasymp (5 / 2) y⟩

/-- **NSFD dynamic consistency at `m = 3/2`** (`m = 1.5`) for any positive denominator `φ`
(including `φ = id`), together with first-order consistency when `IsAsymptoticDenominator φ`. -/
theorem cookeTestVec_nsfd_three_halves {phi : ℝ → ℝ} (hphi : IsPositiveDenominator phi) :
    PreservesPositivity (nsfdStep cookeTestVec (3 / 2) phi) ∧
      PreservesLAS cookeTestVec (nsfdStep cookeTestVec (3 / 2) phi) ∧
      (IsAsymptoticDenominator phi → ∀ y : EuclideanSpace ℝ (Fin 1),
        Tendsto (fun dt : ℝ ↦ dt⁻¹ • (nsfdStep cookeTestVec (3 / 2) phi dt y - y))
          (𝓝[>] (0 : ℝ)) (𝓝 (cookeTestVec y))) := by
  obtain ⟨hpos, hlas⟩ := cookeTestVec_nsfd_dynamic_consistency hphi
    (m := 3 / 2) (by linarith [log_twelve_bounds.2.2])
  exact ⟨hpos, hlas, fun hasymp y ↦ nsfdStep_consistent_first_order hasymp (3 / 2) y⟩

/-- For every `τ > (ln 12) / 2`, the Mickens nonstandard Euler scheme with `expDenominator τ` is
first-order asymptotic and preserves positivity and global LAS for all `Δt > 0`. -/
theorem cookeTestVec_nonstandardEuler_expDenominator {τ : ℝ} (hτ : Real.log 12 / 2 < τ) :
    IsAsymptoticDenominator (expDenominator τ) ∧
      PreservesPositivity (nonstandardEulerStep cookeTestVec (expDenominator τ)) ∧
      PreservesLAS cookeTestVec (nonstandardEulerStep cookeTestVec (expDenominator τ)) := by
  obtain ⟨hsmooth, hc1, _, _, _, hc2, _⟩ := cookeTestVec_global_dynamics
  obtain ⟨_, _, _, _, _, hphiP, hphiS, _⟩ := cookeTestVec_thresholds
  have hlog_gt2 : 2 < Real.log 12 := log_twelve_bounds.1
  have hlog_pos : 0 < Real.log 12 := by linarith
  obtain ⟨hasymp, hlt_inv⟩ := isAsymptoticDenominator_expDenominator (by linarith : 0 < τ)
  have hpos_den := (isAsymptoticDenominator_iff.mp hasymp).1
  have hinv_lt_phiS : τ⁻¹ < 2 / Real.log 12 := by
    simpa [inv_div] using inv_strictAnti₀ (div_pos hlog_pos two_pos) hτ
  have hinv_lt_one : τ⁻¹ < 1 := hinv_lt_phiS.trans ((div_lt_one hlog_pos).mpr hlog_gt2)
  refine ⟨hasymp, nonstandardEuler_preservesPositivity hc1 hpos_den fun dt hdt ↦ ?_,
    nonstandardEuler_preservesLAS hc2 (fun y _ ↦ contDiffAt_one_of_top hsmooth y) hpos_den
      fun dt hdt ↦ ?_⟩
  · rw [hphiP, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
    exact (hlt_inv dt hdt).trans hinv_lt_one
  · rw [hphiS, ENNReal.ofReal_lt_ofReal_iff (div_pos two_pos hlog_pos)]
    exact (hlt_inv dt hdt).trans hinv_lt_phiS

/-- **Nonstandard Euler dynamic consistency at `τ = 5/2`** (`φ(Δt) = (1 - e^{-2.5 Δt}) / 2.5`). -/
theorem cookeTestVec_nonstandardEuler_five_halves :
    IsAsymptoticDenominator (expDenominator (5 / 2)) ∧
      PreservesPositivity (nonstandardEulerStep cookeTestVec (expDenominator (5 / 2))) ∧
      PreservesLAS cookeTestVec (nonstandardEulerStep cookeTestVec (expDenominator (5 / 2))) :=
  cookeTestVec_nonstandardEuler_expDenominator (by linarith [log_twelve_bounds.2.2])

/-- **Nonstandard Euler dynamic consistency at `τ = 3/2`** (`φ(Δt) = (1 - e^{-1.5 Δt}) / 1.5`). -/
theorem cookeTestVec_nonstandardEuler_three_halves :
    IsAsymptoticDenominator (expDenominator (3 / 2)) ∧
      PreservesPositivity (nonstandardEulerStep cookeTestVec (expDenominator (3 / 2))) ∧
      PreservesLAS cookeTestVec (nonstandardEulerStep cookeTestVec (expDenominator (3 / 2))) :=
  cookeTestVec_nonstandardEuler_expDenominator (by linarith [log_twelve_bounds.2.2])

/-- **Standard Euler instability at `Δt = 1`**: `cookeTestEq` is discrete-time Lyapunov unstable
under `nonstandardEulerStep cookeTestVec id 1`, so standard Euler fails `PreservesLAS`. -/
theorem cookeTestVec_standardEuler_unstable_one :
    ¬ Dynamics.IsDiscreteLyapunovStable (nonstandardEulerStep cookeTestVec id 1) cookeTestEq ∧
      ¬ PreservesLAS cookeTestVec (nonstandardEulerStep cookeTestVec id) := by
  obtain ⟨_, _, heq_global, _, hstab, _, _⟩ := cookeTestVec_global_dynamics
  have hlog_gt2 : 2 < Real.log 12 := log_twelve_bounds.1
  have hf0 : cookeTestVec cookeTestEq = 0 := mem_equilibriumSet_iff.mp (heq_global ▸ Or.inr rfl)
  have hg0 : nonstandardEulerStep cookeTestVec id 1 cookeTestEq = cookeTestEq :=
    (nonstandardEulerStep_eq_self_iff one_ne_zero).mpr hf0
  have hgJ := hasFDerivAt_nonstandardEulerStep id 1 hasFDerivAt_cookeTestVec_eq
  have hmat : (1 : Matrix (Fin 1) (Fin 1) ℝ) +
      id (1 : ℝ) • ((-Real.log 12) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (1 - Real.log 12) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp; ring
  rw [hmat] at hgJ
  have hunst : ¬ Dynamics.IsDiscreteLyapunovStable
      (nonstandardEulerStep cookeTestVec id 1) cookeTestEq := by
    refine discreteIndirectLyapunov_unstable hg0 hgJ ⟨((1 - Real.log 12 : ℝ) : ℂ),
      by rw [eigenvalueSet_smul_one_fin1]; rfl, ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
  refine ⟨hunst, fun hpres ↦ ?_⟩
  have hlas_eq := (mem_stableEquilibriumSet_iff.mp (hstab ▸ mem_singleton cookeTestEq)).2
  exact (((preservesLAS_iff.mp hpres 1 one_pos).2 cookeTestEq (heq_global ▸ Or.inr rfl)).2.mp
    hunst) hlas_eq.isLyapunovStable

/-- Explicit trapezoidal two-stage Runge–Kutta (RK2) step
`y ↦ y + (Δt / 2) (f(y) + f(y + Δt f(y)))`. -/
noncomputable def explicitTrapezoidalRK2Step {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dt : ℝ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  y + (dt / 2) • (f y + f (y + dt • f y))

theorem explicitTrapezoidalRK2Step_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dt : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    explicitTrapezoidalRK2Step f dt y = y + (dt / 2) • (f y + f (y + dt • f y)) := by rfl

@[simp]
theorem explicitTrapezoidalRK2Step_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dt : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    explicitTrapezoidalRK2Step f dt y = y + (dt / 2) • (f y + f (y + dt • f y)) := by rfl

/-- **Pathology of the explicit trapezoidal RK2 scheme on `cookeTestVec`**:
at both `Δt = 1` and `Δt = 6/5` (`1.2`), `cookeTestEq` is discrete-time Lyapunov unstable under
`explicitTrapezoidalRK2Step cookeTestVec Δt`, and at `Δt = 1` there exists a spurious positive
fixed point `y_sp ∈ (0, ∞) \ equilibriumSet cookeTestVec`. -/
theorem cookeTestVec_rk2_pathology :
    ¬ Dynamics.IsDiscreteLyapunovStable
        (explicitTrapezoidalRK2Step cookeTestVec 1) cookeTestEq ∧
      ¬ Dynamics.IsDiscreteLyapunovStable
        (explicitTrapezoidalRK2Step cookeTestVec (6 / 5)) cookeTestEq ∧
      ∃ y_sp : EuclideanSpace ℝ (Fin 1), 0 < y_sp 0 ∧
        explicitTrapezoidalRK2Step cookeTestVec 1 y_sp = y_sp ∧
        y_sp ∉ equilibriumSet cookeTestVec := by
  obtain ⟨_, _, heq_global, _, _, _, _⟩ := cookeTestVec_global_dynamics
  obtain ⟨hlog_gt2, hlog_lt52, _⟩ := log_twelve_bounds
  have hexp1_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hf0 : cookeTestVec cookeTestEq = 0 := mem_equilibriumSet_iff.mp (heq_global ▸ Or.inr rfl)
  have hrk2_unst : ∀ dt : ℝ, (1 : ℝ) ≤ dt →
      ¬ Dynamics.IsDiscreteLyapunovStable
        (explicitTrapezoidalRK2Step cookeTestVec dt) cookeTestEq := fun dt hdt1 ↦ by
    set J : Matrix (Fin 1) (Fin 1) ℝ := (-Real.log 12) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    set L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) J
    have hfL : HasFDerivAt cookeTestVec L cookeTestEq := hasFDerivAt_cookeTestVec_eq
    have hinner := (hasFDerivAt_id cookeTestEq).add (hfL.const_smul dt)
    have hfL' : HasFDerivAt cookeTestVec L (cookeTestEq + dt • cookeTestVec cookeTestEq) := by
      rw [hf0, smul_zero, add_zero]; exact hfL
    have hrk_deriv : HasFDerivAt (explicitTrapezoidalRK2Step cookeTestVec dt)
        (ContinuousLinearMap.id ℝ _ +
          (dt / 2) • (L + L.comp (ContinuousLinearMap.id ℝ _ + dt • L))) cookeTestEq :=
      (hasFDerivAt_id cookeTestEq).add
        ((hfL.add (hfL'.comp cookeTestEq hinner)).const_smul (dt / 2))
    let μ : ℝ := 1 - dt * Real.log 12 + (dt * Real.log 12) ^ 2 / 2
    have hclm_eq : ContinuousLinearMap.id ℝ _ +
        (dt / 2) • (L + L.comp (ContinuousLinearMap.id ℝ _ + dt • L)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (μ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      have hL : L = (-Real.log 12) • ContinuousLinearMap.id ℝ _ := by
        dsimp [L, J]; rw [map_smul, map_one]; rfl
      rw [hL, map_smul, map_one]; ext v i
      simp only [one_apply_eq_self, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, μ]; ring
    rw [hclm_eq] at hrk_deriv
    have hg0 : explicitTrapezoidalRK2Step cookeTestVec dt cookeTestEq = cookeTestEq := by
      rw [explicitTrapezoidalRK2Step_apply, hf0, smul_zero, add_zero, hf0, add_zero, smul_zero,
        add_zero]
    have hμ_gt1 : 1 < μ := by dsimp [μ]; nlinarith [show 2 < dt * Real.log 12 by nlinarith]
    refine discreteIndirectLyapunov_unstable hg0 hrk_deriv ⟨(μ : ℂ),
      by rw [eigenvalueSet_smul_one_fin1]; rfl, ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hμ_gt1)]; exact hμ_gt1
  refine ⟨hrk2_unst 1 le_rfl, hrk2_unst (6 / 5) (by norm_num), ?_⟩
  let g : ℝ → ℝ := fun N ↦ 144 * Real.exp (-(N + 12 * N * Real.exp (-N))) - 1
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_tenth : 0 ≤ g (1 / 10) := by
    dsimp [g]
    have hexp_neg : Real.exp (-(1 / 10 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hexp_ge : Real.exp (-2) ≤
        Real.exp (-((1 / 10 : ℝ) + 12 * (1 / 10) * Real.exp (-(1 / 10)))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp2_lt : Real.exp 2 < 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have hexp_neg2 : (1 : ℝ) / 9 < Real.exp (-2) := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 2) hexp2_lt
    linarith
  have hg_one : g 1 ≤ 0 := by
    dsimp [g]
    have hexp_neg1 : (1 : ℝ) / 3 < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) hexp1_lt3
    have hexp_lt : Real.exp (-(1 + 12 * (1 : ℝ) * Real.exp (-1))) < Real.exp (-5) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hexp5_gt : (144 : ℝ) < Real.exp 5 := (Real.log_lt_iff_lt_exp (by norm_num)).mp
      (by rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith)
    have h144 : 144 * Real.exp (-5) < 1 := by
      rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 5), one_mul]; exact hexp5_gt
    linarith
  obtain ⟨N_sp, hN_mem, hgN⟩ := intermediate_value_Icc' (by norm_num : (1 / 10 : ℝ) ≤ 1)
    hg_cont.continuousOn ⟨hg_one, hg_tenth⟩
  let y_sp : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ N_sp)
  refine ⟨y_sp, by linarith [hN_mem.1], ?_, ?_⟩
  · ext i; rw [Fin.eq_zero i]
    simp only [explicitTrapezoidalRK2Step_apply, cookeTestVec_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, one_mul, y_sp]
    let M : ℝ := 12 * N_sp * Real.exp (-N_sp)
    rw [show N_sp + (12 * Real.exp (-N_sp) * N_sp - N_sp) = M by dsimp [M]; ring]
    have hprod : Real.exp (-N_sp) * Real.exp (-M) = Real.exp (-(N_sp + M)) := by
      rw [← Real.exp_add]; ring_nf
    have hsum : (12 * Real.exp (-N_sp) * N_sp - N_sp) + (12 * Real.exp (-M) * M - M) =
        N_sp * g N_sp := by
      calc (12 * Real.exp (-N_sp) * N_sp - N_sp) + (12 * Real.exp (-M) * M - M)
          = N_sp * (144 * (Real.exp (-N_sp) * Real.exp (-M)) - 1) := by dsimp [M]; ring
        _ = N_sp * g N_sp := by rw [hprod]
    rw [hsum, hgN, mul_zero, mul_zero, add_zero]
  · rw [heq_global, mem_insert_iff, mem_singleton_iff]
    rintro (h0 | heq)
    · have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h0
      simp only [PiLp.zero_apply, y_sp] at this; linarith [hN_mem.1]
    · have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
      simp only [cookeTestEq_apply, y_sp] at this; linarith [hN_mem.2]

end BenchmarkTestProblem

end Papers.arxiv_2311_15641
