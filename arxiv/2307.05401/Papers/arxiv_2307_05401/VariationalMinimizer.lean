module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Hyder, Quôc Anh Ngô, "On the Hang–Yang
   conjecture for GJMS equations on $${\mathbb {S}}^n$$", arXiv:2307.05401,
   https://arxiv.org/abs/2307.05401, DOI: https://doi.org/10.1007/s00208-023-02678-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrder
public import PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrderEmbedding
public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Variational Minimizer and Spectral Euler–Lagrange Equation

This module formalizes the variational functional `\eqref{eq-SS-O}` on `SphereSobolevH m n` and the
Sobolev-space existence, positivity, finiteness, and spectral Euler–Lagrange equation of a
minimizer (`\label{lem-SSexistence}`), all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2307.05401».sobolevFunctional`,
  `Papers.«arxiv-2307.05401».sobolevAdmissible`,
  `Papers.«arxiv-2307.05401».sobolevInf`.
* `Papers.«arxiv-2307.05401».sobolevFunctional_smul_pos`,
  `Papers.«arxiv-2307.05401».sobolevFunctional_ofConst`.
* `Papers.«arxiv-2307.05401».spectral_euler_lagrange_of_minimizer`,
  `Papers.«arxiv-2307.05401».exists_sobolev_minimizer`.

## Source correspondence

`main.tex` (`arXiv:2307.05401`):
* `\eqref{eq-SS-O}`: `Papers.«arxiv-2307.05401».sobolevFunctional`,
  `Papers.«arxiv-2307.05401».sobolevAdmissible`, `Papers.«arxiv-2307.05401».sobolevInf`.
* `\label{lem-SSexistence}`: `Papers.«arxiv-2307.05401».exists_sobolev_minimizer`,
  `Papers.«arxiv-2307.05401».spectral_euler_lagrange_of_minimizer`.
-/

public section

namespace Papers.arxiv_2307_05401

open ConformalGeometry MeasureTheory Metric Filter Topology Set
open scoped RealInnerProductSpace

/-! ### Variational functional, admissible cone, and infimum -/

/-- The variational functional `\eqref{eq-SS-O}` on `SphereSobolevH m n`:
`(∫_{Sⁿ} u^{1 - α} dσ_n)^{2 / (α - 1)} * (⟨u, P_n^{2m} u⟩ - ε Q_n^{2m} ‖u‖_{L²}²)`. -/
noncomputable def sobolevFunctional (m n : ℕ) (hn : 2 ≤ n) (hnm : n < 2 * m)
    (ε α : ℝ) (u : SphereSobolevH m n) : ℝ :=
  (∫ x, (toContinuous hn hnm u x) ^ (1 - α)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ^ (2 / (α - 1)) *
    (gjmsSpectralEnergy m n u - ε * gjmsSpectralWeight m n 0 * ‖u.toLp‖ ^ 2)

/-- Definitional unfolding of `sobolevFunctional`. -/
theorem sobolevFunctional_def (m n : ℕ) (hn : 2 ≤ n) (hnm : n < 2 * m)
    (ε α : ℝ) (u : SphereSobolevH m n) :
    sobolevFunctional m n hn hnm ε α u =
      (∫ x, (toContinuous hn hnm u x) ^ (1 - α)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ^ (2 / (α - 1)) *
        (gjmsSpectralEnergy m n u - ε * gjmsSpectralWeight m n 0 * ‖u.toLp‖ ^ 2) := by
  rfl

/-- The admissible cone of functions in `SphereSobolevH m n` with strictly positive continuous
representative on `Sⁿ`. -/
def sobolevAdmissible (m n : ℕ) (hn : 2 ≤ n) (hnm : n < 2 * m) : Set (SphereSobolevH m n) :=
  {u | ∀ x, 0 < toContinuous hn hnm u x}

/-- Membership characterization for `sobolevAdmissible`. -/
@[simp, grind =]
theorem mem_sobolevAdmissible_iff (m n : ℕ) (hn : 2 ≤ n) (hnm : n < 2 * m)
    {u : SphereSobolevH m n} :
    u ∈ sobolevAdmissible m n hn hnm ↔ ∀ x, 0 < toContinuous hn hnm u x := by
  rfl

/-- The variational infimum `S_ε` in `\eqref{eq-SS-O}` over `sobolevAdmissible`. -/
noncomputable def sobolevInf (m n : ℕ) (hn : 2 ≤ n) (hnm : n < 2 * m) (ε α : ℝ) : ℝ :=
  sInf (sobolevFunctional m n hn hnm ε α '' sobolevAdmissible m n hn hnm)

/-- Definitional unfolding of `sobolevInf`. -/
theorem sobolevInf_def (m n : ℕ) (hn : 2 ≤ n) (hnm : n < 2 * m) (ε α : ℝ) :
    sobolevInf m n hn hnm ε α =
      sInf (sobolevFunctional m n hn hnm ε α '' sobolevAdmissible m n hn hnm) := by
  rfl

/-! ### Helper lemmas on sphere integrals and positivity -/

private lemma sphere_nonempty (n : ℕ) :
    Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  refine ⟨⟨EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ), ?_⟩⟩
  simp

private lemma exists_pos_lower_bound_on_sphere {n : ℕ}
    (v : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)) (hv : ∀ x, 0 < v x) :
    ∃ δ > 0, ∀ x, δ ≤ v x := by
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := sphere_nonempty n
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty v.continuous.continuousOn
  exact ⟨v x₀, hv x₀, fun x ↦ hx₀ (Set.mem_univ x)⟩

private lemma integral_rpow_pos_of_pos {n : ℕ}
    (v : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)) (hv : ∀ x, 0 < v x) (p : ℝ) :
    0 < ∫ x, (v x) ^ p ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  let σ_n := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  let g : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) :=
    ⟨fun x ↦ (v x) ^ p, v.continuous.rpow_const fun x ↦ Or.inl (hv x).ne'⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_lower_bound_on_sphere g fun x ↦
    Real.rpow_pos_of_pos (hv x) p
  have hint_const : Integrable (fun _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ δ) σ_n :=
    integrable_const δ
  have hint_g : Integrable (fun x ↦ (v x) ^ p) σ_n :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, δ ∂σ_n ≤
      ∫ x, (v x) ^ p ∂σ_n :=
    integral_mono hint_const hint_g hδ
  have hconst_val : ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, δ ∂σ_n =
      TauCeti.roundSphereVolume n * δ := by
    rw [integral_const, smul_eq_mul, TauCeti.Sobolev.toSphere_real_univ_eq_roundSphereVolume]
  have hpos : 0 < TauCeti.roundSphereVolume n * δ :=
    mul_pos (TauCeti.roundSphereVolume_pos n) hδ_pos
  linarith

private lemma norm_toLp_sq_eq_integral_toContinuous_sq {m n : ℕ} (hn : 2 ≤ n) (hnm : n < 2 * m)
    (u : SphereSobolevH m n) :
    ‖u.toLp‖ ^ 2 = ∫ x, (toContinuous hn hnm u x) ^ 2
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toContinuous_ae_eq hn hnm u] with x hx
  change RCLike.re ⟪(u.toLp : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) x,
    (u.toLp : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) x⟫ =
    (toContinuous hn hnm u x) ^ 2
  rw [← hx]
  simp [sq]

private lemma tendsto_eval_of_tendsto_continuousMap {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {f : ℕ → C(X, ℝ)} {g : C(X, ℝ)} (h : Tendsto f atTop (𝓝 g)) (x : X) :
    Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  have h1 : |f k x - g x| ≤ ‖f k - g‖ := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f k - g) x
  have h2 : ‖f k - g‖ < ε := by simpa [dist_eq_norm] using hN k hk
  simpa [Real.dist_eq] using h1.trans_lt h2

/-! ### Scaling invariance and constant-function evaluation -/

/-- Positive scaling invariance of `sobolevFunctional` on `sobolevAdmissible`. -/
theorem sobolevFunctional_smul_pos {m n : ℕ} (hn : 2 ≤ n) (hnm : n < 2 * m)
    {ε α c : ℝ} (hc : 0 < c) (hα : α ≠ 1) {u : SphereSobolevH m n}
    (hu : u ∈ sobolevAdmissible m n hn hnm) :
    sobolevFunctional m n hn hnm ε α (c • u) = sobolevFunctional m n hn hnm ε α u := by
  have hu_pos : ∀ x, 0 < toContinuous hn hnm u x :=
    (mem_sobolevAdmissible_iff m n hn hnm).mp hu
  have hI_pos : 0 < ∫ x, (toContinuous hn hnm u x) ^ (1 - α)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere :=
    integral_rpow_pos_of_pos (toContinuous hn hnm u) hu_pos (1 - α)
  have hα_sub : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  have hI_smul :
      ∫ x, (toContinuous hn hnm (c • u) x) ^ (1 - α)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
        c ^ (1 - α) * ∫ x, (toContinuous hn hnm u x) ^ (1 - α)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
    have hpt : (fun x ↦ (toContinuous hn hnm (c • u) x) ^ (1 - α)) =
        fun x ↦ c ^ (1 - α) * (toContinuous hn hnm u x) ^ (1 - α) := by
      ext x
      rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul,
        Real.mul_rpow hc.le (hu_pos x).le]
    rw [hpt, integral_const_mul]
  have hc_pow : (c ^ (1 - α)) ^ (2 / (α - 1)) = (c ^ 2)⁻¹ := by
    rw [← Real.rpow_mul hc.le]
    have hexp : (1 - α) * (2 / (α - 1)) = -2 := by
      field_simp [hα_sub]
      ring
    rw [hexp, Real.rpow_neg hc.le, Real.rpow_two]
  have hnorm_smul : ‖(c • u).toLp‖ ^ 2 = c ^ 2 * ‖u.toLp‖ ^ 2 := by
    rw [SphereSobolevH.smul_toLp, norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
  rw [sobolevFunctional_def, sobolevFunctional_def, hI_smul,
    Real.mul_rpow (Real.rpow_nonneg hc.le _) hI_pos.le, hc_pow,
    gjmsSpectralEnergy_smul, hnorm_smul]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  field_simp [hc2]

/-- Evaluation of `sobolevFunctional` on a positive constant function `ofConst m n c`. -/
theorem sobolevFunctional_ofConst {m n : ℕ} (hn : 2 ≤ n) (hnm : n < 2 * m)
    {ε α c : ℝ} (hc : 0 < c) (hα : α ≠ 1) :
    sobolevFunctional m n hn hnm ε α (ofConst m n c) =
      (1 - ε) * gjmsSpectralWeight m n 0 *
        TauCeti.roundSphereVolume n ^ ((α + 1) / (α - 1)) := by
  have hα_sub : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  have hV_pos : 0 < TauCeti.roundSphereVolume n := TauCeti.roundSphereVolume_pos n
  have hI : ∫ x, (toContinuous hn hnm (ofConst m n c) x) ^ (1 - α)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      TauCeti.roundSphereVolume n * c ^ (1 - α) := by
    have hpt : (fun x ↦ (toContinuous hn hnm (ofConst m n c) x) ^ (1 - α)) =
        fun _ ↦ c ^ (1 - α) := by
      ext x
      rw [toContinuous_ofConst]
    rw [hpt, integral_const, smul_eq_mul,
      TauCeti.Sobolev.toSphere_real_univ_eq_roundSphereVolume]
  have hc_pow : (c ^ (1 - α)) ^ (2 / (α - 1)) = (c ^ 2)⁻¹ := by
    rw [← Real.rpow_mul hc.le]
    have hexp : (1 - α) * (2 / (α - 1)) = -2 := by
      field_simp [hα_sub]
      ring
    rw [hexp, Real.rpow_neg hc.le, Real.rpow_two]
  have hV_pow : TauCeti.roundSphereVolume n ^ (2 / (α - 1)) * TauCeti.roundSphereVolume n =
      TauCeti.roundSphereVolume n ^ ((α + 1) / (α - 1)) := by
    conv_lhs => arg 2; rw [← Real.rpow_one (TauCeti.roundSphereVolume n)]
    rw [← Real.rpow_add hV_pos]
    congr 1
    field_simp [hα_sub]
    ring
  rw [sobolevFunctional_def, hI,
    Real.mul_rpow hV_pos.le (Real.rpow_nonneg hc.le _), hc_pow,
    gjmsSpectralEnergy_ofConst, norm_toLp_ofConst_sq]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  calc
    TauCeti.roundSphereVolume n ^ (2 / (α - 1)) * (c ^ 2)⁻¹ *
        (gjmsSpectralWeight m n 0 * c ^ 2 * TauCeti.roundSphereVolume n -
          ε * gjmsSpectralWeight m n 0 * (c ^ 2 * TauCeti.roundSphereVolume n))
      = (1 - ε) * gjmsSpectralWeight m n 0 *
          (TauCeti.roundSphereVolume n ^ (2 / (α - 1)) * TauCeti.roundSphereVolume n) *
          ((c ^ 2)⁻¹ * c ^ 2) := by ring
    _ = (1 - ε) * gjmsSpectralWeight m n 0 *
          TauCeti.roundSphereVolume n ^ ((α + 1) / (α - 1)) := by
        rw [inv_mul_cancel₀ hc2, mul_one, hV_pow]

/-! ### Compactness and positivity extraction for negative-energy sequences -/

private lemma exists_admissible_limit_of_neg_seq {m n : ℕ}
    (hodd : Odd n) (hn : 3 ≤ n) (hm : 2 * m = n + 1)
    {ε α : ℝ} (hε0 : 0 < ε) (hα : α ≠ 1)
    (u : ℕ → SphereSobolevH m n)
    (hu_adm : ∀ k, u k ∈ sobolevAdmissible m n (by omega) (by omega))
    (hu_neg : ∀ k, sobolevFunctional m n (by omega) (by omega) ε α (u k) < 0) :
    ∃ (φ : ℕ → ℕ) (u_lim : SphereSobolevH m n) (M : ℝ),
      StrictMono φ ∧
      u_lim ∈ sobolevAdmissible m n (by omega) (by omega) ∧
      Tendsto (fun k ↦ sobolevFunctional m n (by omega) (by omega) ε α (u (φ k)))
        atTop (𝓝 M) ∧
      sobolevFunctional m n (by omega) (by omega) ε α u_lim ≤ M := by
  have hn2 : 2 ≤ n := by omega
  have hnm : n < 2 * m := by omega
  have hm1 : 1 ≤ m := by omega
  let σ_n := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  have hV_pos : 0 < TauCeti.roundSphereVolume n := TauCeti.roundSphereVolume_pos n
  have hμ0_neg : gjmsSpectralWeight m n 0 < 0 :=
    gjmsSpectralWeight_zero_neg_of_two_mul_eq_succ hodd hm
  have hnorm_pos : ∀ k, 0 < ‖toContinuous hn2 hnm (u k)‖ := by
    intro k
    obtain ⟨x₀⟩ := sphere_nonempty n
    have hx₀ : 0 < toContinuous hn2 hnm (u k) x₀ :=
      (mem_sobolevAdmissible_iff m n hn2 hnm).mp (hu_adm k) x₀
    have hle : ‖toContinuous hn2 hnm (u k) x₀‖ ≤ ‖toContinuous hn2 hnm (u k)‖ :=
      ContinuousMap.norm_coe_le_norm (toContinuous hn2 hnm (u k)) x₀
    rw [Real.norm_of_nonneg hx₀.le] at hle
    exact hx₀.trans_le hle
  -- Rescale so that `‖toContinuous hn2 hnm (w k)‖ = 1`
  let w : ℕ → SphereSobolevH m n := fun k ↦ (‖toContinuous hn2 hnm (u k)‖)⁻¹ • u k
  have hw_adm : ∀ k, w k ∈ sobolevAdmissible m n hn2 hnm := by
    intro k x
    change 0 < toContinuous hn2 hnm ((‖toContinuous hn2 hnm (u k)‖)⁻¹ • u k) x
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (hnorm_pos k))
      ((mem_sobolevAdmissible_iff m n hn2 hnm).mp (hu_adm k) x)
  have hw_func : ∀ k, sobolevFunctional m n hn2 hnm ε α (w k) =
      sobolevFunctional m n hn2 hnm ε α (u k) := fun k ↦
    sobolevFunctional_smul_pos hn2 hnm (inv_pos.mpr (hnorm_pos k)) hα (hu_adm k)
  have hw_norm_cont : ∀ k, ‖toContinuous hn2 hnm (w k)‖ = 1 := by
    intro k
    change ‖toContinuous hn2 hnm ((‖toContinuous hn2 hnm (u k)‖)⁻¹ • u k)‖ = 1
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hnorm_pos k).le),
      inv_mul_cancel₀ (hnorm_pos k).ne']
  have hw_le_one : ∀ k x, toContinuous hn2 hnm (w k) x ≤ 1 := by
    intro k x
    have hpos : 0 < toContinuous hn2 hnm (w k) x :=
      (mem_sobolevAdmissible_iff m n hn2 hnm).mp (hw_adm k) x
    have hle : ‖toContinuous hn2 hnm (w k) x‖ ≤ ‖toContinuous hn2 hnm (w k)‖ :=
      ContinuousMap.norm_coe_le_norm _ x
    rw [Real.norm_of_nonneg hpos.le, hw_norm_cont k] at hle
    exact hle
  have hw_L2_le : ∀ k, ‖(w k).toLp‖ ^ 2 ≤ TauCeti.roundSphereVolume n := by
    intro k
    rw [norm_toLp_sq_eq_integral_toContinuous_sq hn2 hnm (w k)]
    have hint1 : Integrable (fun x ↦ (toContinuous hn2 hnm (w k) x) ^ 2) σ_n :=
      ((toContinuous hn2 hnm (w k)).continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ (1 : ℝ)) σ_n :=
      integrable_const (1 : ℝ)
    have hle : ∫ x, (toContinuous hn2 hnm (w k) x) ^ 2 ∂σ_n ≤
        ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, (1 : ℝ) ∂σ_n := by
      refine integral_mono hint1 hint2 fun x ↦ ?_
      have hpos : 0 ≤ toContinuous hn2 hnm (w k) x :=
        ((mem_sobolevAdmissible_iff m n hn2 hnm).mp (hw_adm k) x).le
      nlinarith [hw_le_one k x]
    have hconst : ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, (1 : ℝ) ∂σ_n =
        TauCeti.roundSphereVolume n := by
      dsimp only [σ_n]
      rw [integral_const, smul_eq_mul, mul_one,
        TauCeti.Sobolev.toSphere_real_univ_eq_roundSphereVolume]
    exact hle.trans_eq hconst
  -- Shifted energy `E k < 0` and uniform `H^m` bound from Gårding coercivity
  let E : ℕ → ℝ := fun k ↦
    gjmsSpectralEnergy m n (w k) - ε * gjmsSpectralWeight m n 0 * ‖(w k).toLp‖ ^ 2
  have hE_neg : ∀ k, E k < 0 := by
    intro k
    have hfk : sobolevFunctional m n hn2 hnm ε α (w k) < 0 := by
      rw [hw_func k]; exact hu_neg k
    rw [sobolevFunctional_def] at hfk
    have hI_pos : 0 < (∫ x, (toContinuous hn2 hnm (w k) x) ^ (1 - α) ∂σ_n) ^ (2 / (α - 1)) :=
      Real.rpow_pos_of_pos
        (integral_rpow_pos_of_pos (toContinuous hn2 hnm (w k))
          ((mem_sobolevAdmissible_iff m n hn2 hnm).mp (hw_adm k)) (1 - α)) _
    by_contra h
    push Not at h
    exact not_le_of_gt hfk (mul_nonneg hI_pos.le h)
  have hgjms_neg : ∀ k, gjmsSpectralEnergy m n (w k) < 0 := by
    intro k
    have hshift : 0 ≤ -(ε * gjmsSpectralWeight m n 0 * ‖(w k).toLp‖ ^ 2) := by
      have : ε * gjmsSpectralWeight m n 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε0.le hμ0_neg.le
      nlinarith [sq_nonneg ‖(w k).toLp‖]
    linarith [hE_neg k]
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_nn, hgarding⟩ := garding_coercivity m n
  let M_norm : ℝ := Real.sqrt (c₂ * TauCeti.roundSphereVolume n / c₁)
  have hw_bdd : ∀ k, ‖w k‖ ≤ M_norm := by
    intro k
    have hgk := hgarding (w k)
    have hsq : ‖w k‖ ^ 2 ≤ c₂ * TauCeti.roundSphereVolume n / c₁ := by
      rw [le_div_iff₀ hc₁_pos]
      have h1 : c₁ * ‖w k‖ ^ 2 ≤ c₂ * ‖(w k).toLp‖ ^ 2 := by linarith [hgjms_neg k]
      have h2 : c₂ * ‖(w k).toLp‖ ^ 2 ≤ c₂ * TauCeti.roundSphereVolume n :=
        mul_le_mul_of_nonneg_left (hw_L2_le k) hc₂_nn
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  have hE_mem_Icc : ∀ k, E k ∈ Set.Icc (-(c₂ * TauCeti.roundSphereVolume n)) 0 := by
    intro k
    refine ⟨?_, (hE_neg k).le⟩
    have hgk := hgarding (w k)
    have h1 : -(c₂ * ‖(w k).toLp‖ ^ 2) ≤ gjmsSpectralEnergy m n (w k) := by
      nlinarith [sq_nonneg ‖w k‖]
    have h2 : -(c₂ * TauCeti.roundSphereVolume n) ≤ -(c₂ * ‖(w k).toLp‖ ^ 2) :=
      neg_le_neg (mul_le_mul_of_nonneg_left (hw_L2_le k) hc₂_nn)
    have hshift : 0 ≤ -(ε * gjmsSpectralWeight m n 0 * ‖(w k).toLp‖ ^ 2) := by
      have : ε * gjmsSpectralWeight m n 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε0.le hμ0_neg.le
      nlinarith [sq_nonneg ‖(w k).toLp‖]
    dsimp only [E]
    linarith
  -- Extract weakly convergent subsequence in `H^m(Sⁿ)` and convergent subsequence of `E`
  obtain ⟨φ₁, u_lim, hφ₁_mono, hc_tend₁, -, -⟩ := exists_weak_subseq_of_bounded w hw_bdd
  obtain ⟨L, hL_mem, φ₂, hφ₂_mono, hE_tend⟩ :=
    isCompact_Icc.tendsto_subseq fun k ↦ hE_mem_Icc (φ₁ k)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hc_tend : ∀ idx : SphereHarmonicIdx n,
      Tendsto (fun k ↦ sphereHarmonicCoeff n (w (φ k)).toLp idx) atTop
        (𝓝 (sphereHarmonicCoeff n u_lim.toLp idx)) := fun idx ↦
    (hc_tend₁ idx).comp hφ₂_mono.tendsto_atTop
  have hv_tend : Tendsto (fun k ↦ toContinuous hn2 hnm (w (φ k))) atTop
      (𝓝 (toContinuous hn2 hnm u_lim)) :=
    tendsto_toContinuous_of_weak_tendsto hn2 hnm (fun k ↦ hw_bdd (φ k)) hc_tend
  -- Weak lower semicontinuity of the shifted energy
  have hE_lim_le :
      gjmsSpectralEnergy m n u_lim - ε * gjmsSpectralWeight m n 0 * ‖u_lim.toLp‖ ^ 2 ≤ L := by
    have hE_tend' : Tendsto
        (fun k ↦ gjmsSpectralEnergy m n (w (φ k)) +
          (-(ε * gjmsSpectralWeight m n 0)) * ‖(w (φ k)).toLp‖ ^ 2)
        atTop (𝓝 L) := by
      refine hE_tend.congr fun k ↦ ?_
      dsimp only [E, φ, Function.comp_apply]
      ring
    have hlsc := gjmsSpectralEnergy_le_liminf_of_weak_tendsto hm1 hc_tend hE_tend'
    linarith
  -- Uniform limit has norm 1 and is nonnegative everywhere
  have hnorm_lim : ‖toContinuous hn2 hnm u_lim‖ = 1 := by
    have htn : Tendsto (fun k ↦ ‖toContinuous hn2 hnm (w (φ k))‖) atTop
        (𝓝 ‖toContinuous hn2 hnm u_lim‖) := hv_tend.norm
    have hconst : Tendsto (fun k ↦ ‖toContinuous hn2 hnm (w (φ k))‖) atTop (𝓝 (1 : ℝ)) := by
      simp_rw [hw_norm_cont]; exact tendsto_const_nhds
    exact tendsto_nhds_unique htn hconst
  have hv_lim_nonneg : ∀ x, 0 ≤ toContinuous hn2 hnm u_lim x := by
    intro x
    have hpt : Tendsto (fun k ↦ toContinuous hn2 hnm (w (φ k)) x) atTop
        (𝓝 (toContinuous hn2 hnm u_lim x)) :=
      tendsto_eval_of_tendsto_continuousMap hv_tend x
    exact ge_of_tendsto' hpt fun k ↦
      ((mem_sobolevAdmissible_iff m n hn2 hnm).mp (hw_adm (φ k)) x).le
  -- Hang's corollary rules out any zero of `toContinuous hn2 hnm u_lim`
  have hu_lim_adm : u_lim ∈ sobolevAdmissible m n hn2 hnm := by
    rw [mem_sobolevAdmissible_iff]
    intro x
    by_contra hnotpos
    have hx0 : toContinuous hn2 hnm u_lim x = 0 := le_antisymm (not_lt.mp hnotpos) (hv_lim_nonneg x)
    have hhang : 0 ≤ gjmsSpectralEnergy m n u_lim :=
      hang_gjmsSpectralEnergy_nonneg_of_exists_eq_zero hodd hn hm u_lim ⟨x, hx0⟩
    have hu_lim_ne : u_lim.toLp ≠ 0 := by
      intro hzero
      have hu0 : u_lim = 0 := SphereSobolevH.ext (by rw [hzero, SphereSobolevH.zero_toLp])
      rw [hu0, map_zero, norm_zero] at hnorm_lim
      norm_num at hnorm_lim
    have hL2_pos : 0 < ‖u_lim.toLp‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_lim_ne)
    have hshift_pos : 0 < -(ε * gjmsSpectralWeight m n 0 * ‖u_lim.toLp‖ ^ 2) := by
      have hprod_neg : ε * gjmsSpectralWeight m n 0 < 0 := mul_neg_of_pos_of_neg hε0 hμ0_neg
      nlinarith
    have hL_nonpos : L ≤ 0 := hL_mem.2
    linarith
  -- Dominated convergence for `∫ (toContinuous (w (φ k))) ^ (1 - α)`
  have hu_lim_pos : ∀ x, 0 < toContinuous hn2 hnm u_lim x :=
    (mem_sobolevAdmissible_iff m n hn2 hnm).mp hu_lim_adm
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_lower_bound_on_sphere (toContinuous hn2 hnm u_lim) hu_lim_pos
  have hev_close : ∀ᶠ k in atTop,
      ‖toContinuous hn2 hnm (w (φ k)) - toContinuous hn2 hnm u_lim‖ < δ / 2 :=
    (Metric.tendsto_atTop.mp hv_tend) (δ / 2) (half_pos hδ_pos) |>.elim fun N hN ↦
      Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ by simpa [dist_eq_norm] using hN k hk⟩
  let B_dom : ℝ := max 1 ((δ / 2) ^ (1 - α))
  have hI_tend : Tendsto
      (fun k ↦ ∫ x, (toContinuous hn2 hnm (w (φ k)) x) ^ (1 - α) ∂σ_n)
      atTop (𝓝 (∫ x, (toContinuous hn2 hnm u_lim x) ^ (1 - α) ∂σ_n)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B_dom) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun k ↦
        ((toContinuous hn2 hnm (w (φ k))).continuous.rpow_const fun x ↦
          Or.inl ((mem_sobolevAdmissible_iff m n hn2 hnm).mp (hw_adm (φ k)) x).ne'
        ).aestronglyMeasurable
    · refine hev_close.mono fun k hk ↦ Filter.Eventually.of_forall fun x ↦ ?_
      have hv_ge : δ / 2 ≤ toContinuous hn2 hnm (w (φ k)) x := by
        have hdiff : |toContinuous hn2 hnm (w (φ k)) x - toContinuous hn2 hnm u_lim x| ≤
            ‖toContinuous hn2 hnm (w (φ k)) - toContinuous hn2 hnm u_lim‖ := by
          simpa [Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm
              (toContinuous hn2 hnm (w (φ k)) - toContinuous hn2 hnm u_lim) x
        have hlt : |toContinuous hn2 hnm (w (φ k)) x - toContinuous hn2 hnm u_lim x| < δ / 2 :=
          hdiff.trans_lt hk
        linarith [hδ x, (abs_lt.mp hlt).1]
      have hv_le : toContinuous hn2 hnm (w (φ k)) x ≤ 1 := hw_le_one (φ k) x
      have hv_pos : 0 < toContinuous hn2 hnm (w (φ k)) x := by linarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hv_pos.le _)]
      by_cases h1α : 0 ≤ 1 - α
      · exact (Real.rpow_le_one hv_pos.le hv_le h1α).trans (le_max_left _ _)
      · have hle_rpow : (toContinuous hn2 hnm (w (φ k)) x) ^ (1 - α) ≤ (δ / 2) ^ (1 - α) :=
          Real.rpow_le_rpow_of_nonpos (half_pos hδ_pos) hv_ge (le_of_not_ge h1α)
        exact hle_rpow.trans (le_max_right _ _)
    · exact integrable_const B_dom
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      have hpt : Tendsto (fun k ↦ toContinuous hn2 hnm (w (φ k)) x) atTop
          (𝓝 (toContinuous hn2 hnm u_lim x)) :=
        tendsto_eval_of_tendsto_continuousMap hv_tend x
      exact hpt.rpow_const (Or.inl (hu_lim_pos x).ne')
  have hI_lim_pos : 0 < ∫ x, (toContinuous hn2 hnm u_lim x) ^ (1 - α) ∂σ_n :=
    integral_rpow_pos_of_pos (toContinuous hn2 hnm u_lim) hu_lim_pos (1 - α)
  have hI_rpow_tend : Tendsto
      (fun k ↦ (∫ x, (toContinuous hn2 hnm (w (φ k)) x) ^ (1 - α) ∂σ_n) ^ (2 / (α - 1)))
      atTop
      (𝓝 ((∫ x, (toContinuous hn2 hnm u_lim x) ^ (1 - α) ∂σ_n) ^ (2 / (α - 1)))) :=
    hI_tend.rpow_const (Or.inl hI_lim_pos.ne')
  let M : ℝ := (∫ x, (toContinuous hn2 hnm u_lim x) ^ (1 - α) ∂σ_n) ^ (2 / (α - 1)) * L
  have hF_tend : Tendsto (fun k ↦ sobolevFunctional m n hn2 hnm ε α (u (φ k))) atTop (𝓝 M) := by
    have hmul := hI_rpow_tend.mul hE_tend
    refine hmul.congr fun k ↦ ?_
    rw [← hw_func (φ k), sobolevFunctional_def]
    rfl
  have hF_le : sobolevFunctional m n hn2 hnm ε α u_lim ≤ M := by
    rw [sobolevFunctional_def]
    exact mul_le_mul_of_nonneg_left hE_lim_le (Real.rpow_nonneg hI_lim_pos.le _)
  exact ⟨φ, u_lim, M, hφ_mono, hu_lim_adm, hF_tend, hF_le⟩

/-! ### Spectral Euler–Lagrange equation for a minimizer -/

private noncomputable def harmonicBasisVec (m n : ℕ) (idx : SphereHarmonicIdx n) :
    SphereSobolevH m n :=
  Real.sqrt (sphereSobolevWeight m n idx.1) •
    (equivLp2 m n).symm (lp.single 2 idx (1 : ℝ))

private lemma sphereHarmonicCoeff_harmonicBasisVec (m n : ℕ) (idx j : SphereHarmonicIdx n) :
    sphereHarmonicCoeff n (harmonicBasisVec m n idx).toLp j = if j = idx then 1 else 0 := by
  dsimp only [harmonicBasisVec]
  rw [SphereSobolevH.smul_toLp, sphereHarmonicCoeff_smul, sphereHarmonicCoeff_equivLp2_symm,
    lp.single_apply]
  by_cases h : j = idx
  · subst h
    simp only [↓reduceIte, Pi.single_eq_same, mul_one]
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (sphereSobolevWeight_pos m n j.1)).ne'
  · simp [h, Pi.single_eq_of_ne]

private lemma inner_harmonicBasisVec_toLp (m n : ℕ) (idx : SphereHarmonicIdx n)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) :
    ⟪(harmonicBasisVec m n idx).toLp, f⟫ = sphereHarmonicCoeff n f idx := by
  rw [inner_eq_tsum_sphereHarmonicCoeff]
  have hterm : (fun j : SphereHarmonicIdx n ↦
      sphereHarmonicCoeff n (harmonicBasisVec m n idx).toLp j * sphereHarmonicCoeff n f j) =
      fun j ↦ if j = idx then sphereHarmonicCoeff n f idx else 0 := by
    ext j
    rw [sphereHarmonicCoeff_harmonicBasisVec]
    by_cases h : j = idx <;> simp [h]
  rw [hterm, tsum_ite_eq]

private lemma gjmsSpectralForm_harmonicBasisVec (m n : ℕ) (u : SphereSobolevH m n)
    (idx : SphereHarmonicIdx n) :
    gjmsSpectralForm m n u (harmonicBasisVec m n idx) =
      gjmsSpectralWeight m n idx.1 * sphereHarmonicCoeff n u.toLp idx := by
  rw [gjmsSpectralForm_def]
  have hterm : (fun j : SphereHarmonicIdx n ↦
      gjmsSpectralWeight m n j.1 *
        (sphereHarmonicCoeff n u.toLp j *
          sphereHarmonicCoeff n (harmonicBasisVec m n idx).toLp j)) =
      fun j ↦ if j = idx then
        gjmsSpectralWeight m n idx.1 * sphereHarmonicCoeff n u.toLp idx else 0 := by
    ext j
    rw [sphereHarmonicCoeff_harmonicBasisVec]
    by_cases h : j = idx <;> simp [h]
  rw [hterm, tsum_ite_eq]

private lemma inner_lp_continuousMap_eq_integral {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (g : Lp ℝ 2 μ) (v f : C(X, ℝ)) (hg : (v : X → ℝ) =ᵐ[μ] (g : X → ℝ)) :
    ⟪g, ContinuousMap.toLp 2 μ ℝ f⟫ = ∫ x, v x * f x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg, f.coeFn_toLp (p := 2) (𝕜 := ℝ) μ] with x hx₁ hx₂
  rw [← hx₁, hx₂]
  simp [mul_comm]

private lemma sphereHarmonicCoeff_continuousMap_eq_integral {m n : ℕ}
    (hn : 2 ≤ n) (hnm : n < 2 * m) (idx : SphereHarmonicIdx n)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)) :
    sphereHarmonicCoeff n
        (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ f)
        idx =
      ∫ x, toContinuous hn hnm (harmonicBasisVec m n idx) x * f x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  rw [← inner_harmonicBasisVec_toLp m n idx]
  exact inner_lp_continuousMap_eq_integral
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
    (harmonicBasisVec m n idx).toLp
    (toContinuous hn hnm (harmonicBasisVec m n idx)) f
    (toContinuous_ae_eq hn hnm (harmonicBasisVec m n idx))

/-- **Spectral Euler–Lagrange equation** for a minimizer of `sobolevFunctional` over
`sobolevAdmissible`: for every spherical harmonic index `idx`,
`(μ_{idx} - ε μ_0) c_{idx}(u) = (F(u) / (∫ u^{1 - α})^{(α + 1) / (α - 1)}) c_{idx}(u^{-α})`. -/
theorem spectral_euler_lagrange_of_minimizer {m n : ℕ} (hn : 2 ≤ n) (hnm : n < 2 * m)
    {ε α : ℝ} (hα : α ≠ 1) {u : SphereSobolevH m n}
    (hu : u ∈ sobolevAdmissible m n hn hnm)
    (hmin : ∀ w ∈ sobolevAdmissible m n hn hnm,
      sobolevFunctional m n hn hnm ε α u ≤ sobolevFunctional m n hn hnm ε α w)
    (idx : SphereHarmonicIdx n) :
    (gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) *
        sphereHarmonicCoeff n u.toLp idx =
      (sobolevFunctional m n hn hnm ε α u /
        (∫ x, (toContinuous hn hnm u x) ^ (1 - α)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ^
            ((α + 1) / (α - 1))) *
        sphereHarmonicCoeff n
          (ContinuousMap.toLp 2
            (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
            ⟨fun x ↦ (toContinuous hn hnm u x) ^ (-α),
              (toContinuous hn hnm u).continuous.rpow_const
                fun x ↦ Or.inl ((mem_sobolevAdmissible_iff m n hn hnm).mp hu x).ne'⟩) idx := by
  let σ_n := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  have hu_pos : ∀ x, 0 < toContinuous hn hnm u x :=
    (mem_sobolevAdmissible_iff m n hn hnm).mp hu
  let v := toContinuous hn hnm u
  let ψ : SphereSobolevH m n := harmonicBasisVec m n idx
  let φ := toContinuous hn hnm ψ
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_lower_bound_on_sphere v hu_pos
  let M_φ : ℝ := ‖φ‖ + 1
  have hM_φ_pos : 0 < M_φ := by positivity
  let r : ℝ := δ / (2 * M_φ)
  have hr_pos : 0 < r := by positivity
  have hball_pos : ∀ t ∈ Metric.ball (0 : ℝ) r, ∀ x, δ / 2 ≤ v x + t * φ x := by
    intro t ht x
    have ht_lt : |t| < r := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have hφ_le : |φ x| ≤ M_φ := by
      have h1 : |φ x| ≤ ‖φ‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm φ x
      linarith
    have hmul : |t * φ x| ≤ r * M_φ := by
      rw [abs_mul]
      exact mul_le_mul ht_lt.le hφ_le (abs_nonneg _) hr_pos.le
    have hrM : r * M_φ = δ / 2 := by
      dsimp only [r]
      field_simp [hM_φ_pos.ne']
    linarith [hδ x, (abs_le.mp (hmul.trans_eq hrM)).1]
  have hball_le : ∀ t ∈ Metric.ball (0 : ℝ) r, ∀ x, v x + t * φ x ≤ ‖v‖ + δ / 2 := by
    intro t ht x
    have ht_lt : |t| < r := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have hφ_le : |φ x| ≤ M_φ := by
      have h1 : |φ x| ≤ ‖φ‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm φ x
      linarith
    have hv_le : v x ≤ ‖v‖ := by
      have h1 : |v x| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm v x
      exact (le_abs_self _).trans h1
    have hmul : |t * φ x| ≤ δ / 2 := by
      rw [abs_mul]
      have hle := mul_le_mul ht_lt.le hφ_le (abs_nonneg _) hr_pos.le
      have hrM : r * M_φ = δ / 2 := by
        dsimp only [r]
        field_simp [hM_φ_pos.ne']
      linarith
    linarith [(abs_le.mp hmul).2]
  have htoCont_pert : ∀ t x, toContinuous hn hnm (u + t • ψ) x = v x + t * φ x := by
    intro t x
    rw [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  -- Local minimum at `t = 0`
  have hloc_min : IsLocalMin (fun t : ℝ ↦ sobolevFunctional m n hn hnm ε α (u + t • ψ)) 0 := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hr_pos) fun t ht ↦ ?_
    have hadm : u + t • ψ ∈ sobolevAdmissible m n hn hnm := by
      rw [mem_sobolevAdmissible_iff]
      intro x
      rw [htoCont_pert]
      linarith [hball_pos t ht x]
    simpa [zero_smul, add_zero] using hmin (u + t • ψ) hadm
  -- Differentiate `A(t) = ∫ (v x + t * φ x) ^ (1 - α)` at `t = 0`
  let A : ℝ → ℝ := fun t ↦ ∫ x, (v x + t * φ x) ^ (1 - α) ∂σ_n
  let v_neg_α : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) :=
    ⟨fun x ↦ (v x) ^ (-α), v.continuous.rpow_const fun x ↦ Or.inl (hu_pos x).ne'⟩
  let C_idx : ℝ := sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ v_neg_α) idx
  have hC_idx_eq : ∫ x, (1 - α) * (v x) ^ (-α) * φ x ∂σ_n = (1 - α) * C_idx := by
    have hpt : (fun x ↦ (1 - α) * (v x) ^ (-α) * φ x) =
        fun x ↦ (1 - α) * (φ x * v_neg_α x) := by
      ext x
      change (1 - α) * (v x) ^ (-α) * φ x = (1 - α) * (φ x * (v x) ^ (-α))
      ring
    rw [hpt, integral_const_mul, ← sphereHarmonicCoeff_continuousMap_eq_integral hn hnm idx v_neg_α]
  let B_deriv : ℝ := |1 - α| * max ((δ / 2) ^ (-α)) ((‖v‖ + δ / 2) ^ (-α)) * M_φ
  have hA_deriv : HasDerivAt A ((1 - α) * C_idx) 0 := by
    rw [← hC_idx_eq]
    have hv_cont : Continuous (fun x ↦ v x) := v.continuous
    have hφ_cont : Continuous (fun x ↦ φ x) := φ.continuous
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := σ_n)
      (F := fun t x ↦ (v x + t * φ x) ^ (1 - α))
      (F' := fun t x ↦ (1 - α) * (v x + t * φ x) ^ (-α) * φ x)
      (bound := fun _ ↦ B_deriv)
      (Metric.ball_mem_nhds (0 : ℝ) hr_pos)
      ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [A] using hmain.2
    · refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hr_pos) fun t ht ↦ ?_
      have hcont : Continuous (fun x ↦ (v x + t * φ x) ^ (1 - α)) :=
        Continuous.rpow_const (f := fun x ↦ v x + t * φ x)
          (hv_cont.add (continuous_const.mul hφ_cont)) fun x ↦
            Or.inl (by linarith [hball_pos t ht x])
      exact hcont.aestronglyMeasurable
    · have hcont : Continuous (fun x ↦ (v x + (0 : ℝ) * φ x) ^ (1 - α)) := by
        simpa using Continuous.rpow_const hv_cont fun x ↦ Or.inl (hu_pos x).ne'
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · have hcont : Continuous (fun x ↦ (1 - α) * (v x + (0 : ℝ) * φ x) ^ (-α) * φ x) := by
        simp only [zero_mul, add_zero]
        exact (continuous_const.mul (hv_cont.rpow_const fun x ↦ Or.inl (hu_pos x).ne')).mul hφ_cont
      exact hcont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x t ht ↦ ?_
      have hv_ge : δ / 2 ≤ v x + t * φ x := hball_pos t ht x
      have hv_le : v x + t * φ x ≤ ‖v‖ + δ / 2 := hball_le t ht x
      have hv_pos : 0 < v x + t * φ x := by linarith
      have hrpow_le : (v x + t * φ x) ^ (-α) ≤ max ((δ / 2) ^ (-α)) ((‖v‖ + δ / 2) ^ (-α)) := by
        by_cases hneg : 0 ≤ -α
        · exact (Real.rpow_le_rpow hv_pos.le hv_le hneg).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (half_pos hδ_pos) hv_ge (le_of_not_ge hneg)).trans
            (le_max_left _ _)
      have hφ_le : |φ x| ≤ M_φ := by
        have h1 : |φ x| ≤ ‖φ‖ := by
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm φ x
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hv_pos.le _)]
      have h1 : |1 - α| * (v x + t * φ x) ^ (-α) ≤
          |1 - α| * max ((δ / 2) ^ (-α)) ((‖v‖ + δ / 2) ^ (-α)) :=
        mul_le_mul_of_nonneg_left hrpow_le (abs_nonneg _)
      exact mul_le_mul h1 hφ_le (abs_nonneg _) (by positivity)
    · exact integrable_const B_deriv
    · refine Filter.Eventually.of_forall fun x t ht ↦ ?_
      have hv_pos : 0 < v x + t * φ x := by linarith [hball_pos t ht x]
      have hlin : HasDerivAt (fun s : ℝ ↦ v x + s * φ x) (φ x) t := by
        simpa using ((hasDerivAt_id t).mul_const (φ x)).const_add (v x)
      have hrpow := hlin.rpow_const (p := 1 - α) (Or.inl hv_pos.ne')
      convert hrpow using 1
      have hexp : (1 - α) - 1 = -α := by ring
      rw [hexp]
      ring
  -- Differentiate `g(t) = A(t) ^ (2 / (α - 1))` at `t = 0`
  have hA0_eq : A 0 = ∫ x, (v x) ^ (1 - α) ∂σ_n := by simp [A]
  have hA0_pos : 0 < A 0 := by
    rw [hA0_eq]
    exact integral_rpow_pos_of_pos v hu_pos (1 - α)
  have hα_sub : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  have hg_deriv : HasDerivAt (fun t ↦ (A t) ^ (2 / (α - 1)))
      (-2 * C_idx * (A 0) ^ (2 / (α - 1) - 1)) 0 := by
    have h := hA_deriv.rpow_const (p := 2 / (α - 1)) (Or.inl hA0_pos.ne')
    convert h using 1
    field_simp [hα_sub]
    ring
  -- Differentiate quadratic energy `B(t)` at `t = 0`
  let B : ℝ → ℝ := fun t ↦
    gjmsSpectralEnergy m n (u + t • ψ) - ε * gjmsSpectralWeight m n 0 * ‖(u + t • ψ).toLp‖ ^ 2
  let c_lin : ℝ :=
    2 * ((gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) *
      sphereHarmonicCoeff n u.toLp idx)
  let c_quad : ℝ := gjmsSpectralEnergy m n ψ - ε * gjmsSpectralWeight m n 0 * ‖ψ.toLp‖ ^ 2
  have hB0 : B 0 = gjmsSpectralEnergy m n u - ε * gjmsSpectralWeight m n 0 * ‖u.toLp‖ ^ 2 := by
    simp [B]
  have hB_eq : ∀ t, B t = B 0 + c_lin * t + c_quad * t ^ 2 := by
    intro t
    have hE_add : gjmsSpectralEnergy m n (u + t • ψ) =
        gjmsSpectralEnergy m n u +
          2 * t * (gjmsSpectralWeight m n idx.1 * sphereHarmonicCoeff n u.toLp idx) +
          t ^ 2 * gjmsSpectralEnergy m n ψ := by
      rw [gjmsSpectralEnergy_add, gjmsSpectralForm_smul_right, gjmsSpectralEnergy_smul,
        gjmsSpectralForm_harmonicBasisVec]
      ring
    have hL2_add : ‖(u + t • ψ).toLp‖ ^ 2 =
        ‖u.toLp‖ ^ 2 + 2 * t * sphereHarmonicCoeff n u.toLp idx + t ^ 2 * ‖ψ.toLp‖ ^ 2 := by
      rw [SphereSobolevH.add_toLp, SphereSobolevH.smul_toLp, norm_add_sq_real,
        inner_smul_right, real_inner_comm, inner_harmonicBasisVec_toLp, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hB0]
    change gjmsSpectralEnergy m n (u + t • ψ) -
        ε * gjmsSpectralWeight m n 0 * ‖(u + t • ψ).toLp‖ ^ 2 =
      gjmsSpectralEnergy m n u - ε * gjmsSpectralWeight m n 0 * ‖u.toLp‖ ^ 2 +
        c_lin * t + c_quad * t ^ 2
    rw [hE_add, hL2_add]
    dsimp only [c_lin, c_quad]
    ring
  have hB_deriv : HasDerivAt B c_lin 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ B 0 + c_lin * t) c_lin 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c_lin).const_add (B 0)
    have h2 : HasDerivAt (fun t : ℝ ↦ c_quad * t ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul c_quad
    have hpoly : HasDerivAt (fun t : ℝ ↦ B 0 + c_lin * t + c_quad * t ^ 2) c_lin 0 := by
      have h12 := HasDerivAt.add h1 h2
      rw [add_zero] at h12
      exact h12
    exact hpoly.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ hB_eq t)
  -- Product rule and stationarity `f'(0) = 0`
  have hf_eq : (fun t : ℝ ↦ sobolevFunctional m n hn hnm ε α (u + t • ψ)) =
      fun t ↦ (A t) ^ (2 / (α - 1)) * B t := by
    ext t
    rw [sobolevFunctional_def]
    simp_rw [htoCont_pert]
    rfl
  have hf_deriv : HasDerivAt (fun t : ℝ ↦ sobolevFunctional m n hn hnm ε α (u + t • ψ))
      ((-2 * C_idx * (A 0) ^ (2 / (α - 1) - 1)) * B 0 +
        (A 0) ^ (2 / (α - 1)) * c_lin) 0 := by
    rw [hf_eq]
    exact hg_deriv.mul hB_deriv
  have hzero := hloc_min.hasDerivAt_eq_zero hf_deriv
  -- Solve algebraically for `(μ_{idx} - ε μ_0) c_{idx}(u)`
  have hA0_rpow_pos : 0 < (A 0) ^ (2 / (α - 1)) := Real.rpow_pos_of_pos hA0_pos _
  have hA0_den_pos : 0 < (A 0) ^ ((α + 1) / (α - 1)) := Real.rpow_pos_of_pos hA0_pos _
  have hfunc_u : sobolevFunctional m n hn hnm ε α u = (A 0) ^ (2 / (α - 1)) * B 0 := by
    rw [sobolevFunctional_def, hA0_eq, hB0]
  have hpow_ident : (A 0) ^ (2 / (α - 1) - 1) * (A 0) ^ ((α + 1) / (α - 1)) =
      (A 0) ^ (2 / (α - 1)) * (A 0) ^ (2 / (α - 1)) := by
    rw [← Real.rpow_add hA0_pos, ← Real.rpow_add hA0_pos]
    congr 1
    field_simp [hα_sub]
    ring
  have hstep : (A 0) ^ (2 / (α - 1)) *
      ((gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) *
        sphereHarmonicCoeff n u.toLp idx) =
      (A 0) ^ (2 / (α - 1) - 1) * B 0 * C_idx := by
    dsimp only [c_lin] at hzero
    linarith
  have hstep2 : (A 0) ^ (2 / (α - 1)) *
      ((gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) *
        sphereHarmonicCoeff n u.toLp idx) * (A 0) ^ ((α + 1) / (α - 1)) =
      (A 0) ^ (2 / (α - 1)) * (sobolevFunctional m n hn hnm ε α u * C_idx) := by
    calc
      (A 0) ^ (2 / (α - 1)) *
          ((gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) *
            sphereHarmonicCoeff n u.toLp idx) * (A 0) ^ ((α + 1) / (α - 1))
        = (A 0) ^ (2 / (α - 1) - 1) * B 0 * C_idx * (A 0) ^ ((α + 1) / (α - 1)) := by
            rw [hstep]
      _ = ((A 0) ^ (2 / (α - 1) - 1) * (A 0) ^ ((α + 1) / (α - 1))) * (B 0 * C_idx) := by ring
      _ = ((A 0) ^ (2 / (α - 1)) * (A 0) ^ (2 / (α - 1))) * (B 0 * C_idx) := by rw [hpow_ident]
      _ = (A 0) ^ (2 / (α - 1)) * (sobolevFunctional m n hn hnm ε α u * C_idx) := by
            rw [hfunc_u]; ring
  have hstep3 :
      ((gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) *
        sphereHarmonicCoeff n u.toLp idx) * (A 0) ^ ((α + 1) / (α - 1)) =
      sobolevFunctional m n hn hnm ε α u * C_idx := by
    have hmul : (A 0) ^ (2 / (α - 1)) *
        (((gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) *
          sphereHarmonicCoeff n u.toLp idx) * (A 0) ^ ((α + 1) / (α - 1))) =
        (A 0) ^ (2 / (α - 1)) * (sobolevFunctional m n hn hnm ε α u * C_idx) := by
      linarith
    exact mul_left_cancel₀ hA0_rpow_pos.ne' hmul
  have hgoal_A :
      (gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) *
        sphereHarmonicCoeff n u.toLp idx =
      sobolevFunctional m n hn hnm ε α u / (A 0) ^ ((α + 1) / (α - 1)) * C_idx := by
    rw [div_mul_eq_mul_div, eq_div_iff hA0_den_pos.ne']
    exact hstep3
  rw [hA0_eq] at hgoal_A
  exact hgoal_A

/-! ### Existence, finiteness, positivity, and Euler–Lagrange equation of the minimizer -/

/-- **Existence of a positive variational minimizer** (`\label{lem-SSexistence}`): in critical odd
dimensions `2 * m = n + 1` (`n ≥ 3` odd), for `ε ∈ (0, 1)` and `α ∈ (0, 1) ∪ (1, 2n + 1]`, the
variational functional `\eqref{eq-SS-O}` is bounded below on `sobolevAdmissible`, its infimum
`sobolevInf` satisfies the negative upper bound from constant test functions, and there exists an
admissible minimizer `u ∈ sobolevAdmissible` solving the spectral Euler–Lagrange equation. -/
theorem exists_sobolev_minimizer {m n : ℕ}
    (hodd : Odd n) (hn : 3 ≤ n) (hm : 2 * m = n + 1)
    {ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioc 1 (2 * (n : ℝ) + 1)) :
    BddBelow (sobolevFunctional m n (by omega) (by omega) ε α ''
        sobolevAdmissible m n (by omega) (by omega)) ∧
      sobolevInf m n (by omega) (by omega) ε α ≤
        (1 - ε) * gjmsSpectralWeight m n 0 *
          TauCeti.roundSphereVolume n ^ ((α + 1) / (α - 1)) ∧
      ∃ (u : SphereSobolevH m n) (hu : u ∈ sobolevAdmissible m n (by omega) (by omega)),
        sobolevFunctional m n (by omega) (by omega) ε α u =
          sobolevInf m n (by omega) (by omega) ε α ∧
        ∀ idx : SphereHarmonicIdx n,
          (gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) *
              sphereHarmonicCoeff n u.toLp idx =
            (sobolevInf m n (by omega) (by omega) ε α /
              (∫ x, (toContinuous (by omega : 2 ≤ n) (by omega : n < 2 * m) u x) ^ (1 - α)
                ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ^
                  ((α + 1) / (α - 1))) *
              sphereHarmonicCoeff n
                (ContinuousMap.toLp 2
                  (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
                  ⟨fun x ↦ (toContinuous (by omega : 2 ≤ n) (by omega : n < 2 * m) u x) ^ (-α),
                    (toContinuous (by omega : 2 ≤ n) (by omega : n < 2 * m) u).continuous.rpow_const
                      fun x ↦ Or.inl
                        ((mem_sobolevAdmissible_iff m n (by omega) (by omega)).mp hu x).ne'⟩)
                idx := by
  have hn2 : 2 ≤ n := by omega
  have hnm : n < 2 * m := by omega
  have hα_ne : α ≠ 1 := by
    rcases hα with h | h
    · exact h.2.ne
    · exact h.1.ne'
  -- Step 1: Boundedness from below (`sobolevInf > -∞`)
  have hbdd : BddBelow (sobolevFunctional m n hn2 hnm ε α '' sobolevAdmissible m n hn2 hnm) := by
    by_contra hnot
    have hex : ∀ k : ℕ, ∃ u ∈ sobolevAdmissible m n hn2 hnm,
        sobolevFunctional m n hn2 hnm ε α u < -((k : ℝ) + 1) := by
      intro k
      by_contra hnone
      push Not at hnone
      apply hnot
      refine ⟨-((k : ℝ) + 1), ?_⟩
      rintro y ⟨u, hu, rfl⟩
      exact hnone u hu
    choose u hu_adm hu_lt using hex
    have hu_neg : ∀ k, sobolevFunctional m n hn2 hnm ε α (u k) < 0 := fun k ↦
      (hu_lt k).trans (by linarith [Nat.cast_nonneg (α := ℝ) k])
    obtain ⟨φ, -, M, hφ_mono, -, hF_tend, -⟩ :=
      exists_admissible_limit_of_neg_seq hodd hn hm hε0 hα_ne u hu_adm hu_neg
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hF_tend) 1 zero_lt_one
    let k : ℕ := max N (Nat.ceil |M| + 2)
    have hkN : N ≤ k := le_max_left _ _
    have hdist : |sobolevFunctional m n hn2 hnm ε α (u (φ k)) - M| < 1 := by
      simpa [Real.dist_eq] using hN k hkN
    have hk_le_φk : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ_mono.id_le k
    have hk_big : |M| + 2 ≤ (k : ℝ) := by
      have h1 : Nat.ceil |M| + 2 ≤ k := le_max_right _ _
      have h2 : (Nat.ceil |M| : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil |M|]
    have hlt := hu_lt (φ k)
    linarith [(abs_lt.mp hdist).1, neg_abs_le M]
  -- Step 2: Upper bound from constant test function `ofConst m n 1`
  have hconst_adm : ofConst m n 1 ∈ sobolevAdmissible m n hn2 hnm := by
    rw [mem_sobolevAdmissible_iff]
    intro x
    rw [toContinuous_ofConst]
    exact zero_lt_one
  have hinf_le : sobolevInf m n hn2 hnm ε α ≤
      (1 - ε) * gjmsSpectralWeight m n 0 *
        TauCeti.roundSphereVolume n ^ ((α + 1) / (α - 1)) := by
    rw [sobolevInf_def, ← sobolevFunctional_ofConst hn2 hnm zero_lt_one hα_ne]
    exact csInf_le hbdd ⟨ofConst m n 1, hconst_adm, rfl⟩
  have hinf_neg : sobolevInf m n hn2 hnm ε α < 0 := by
    have hμ0_neg : gjmsSpectralWeight m n 0 < 0 :=
      gjmsSpectralWeight_zero_neg_of_two_mul_eq_succ hodd hm
    have hV_rpow_pos : 0 < TauCeti.roundSphereVolume n ^ ((α + 1) / (α - 1)) :=
      Real.rpow_pos_of_pos (TauCeti.roundSphereVolume_pos n) _
    have hprod_neg : (1 - ε) * gjmsSpectralWeight m n 0 < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hε1) hμ0_neg
    exact hinf_le.trans_lt (mul_neg_of_neg_of_pos hprod_neg hV_rpow_pos)
  -- Step 3: Extract a minimizing sequence and apply `exists_admissible_limit_of_neg_seq`
  have hnonempty :
      (sobolevFunctional m n hn2 hnm ε α '' sobolevAdmissible m n hn2 hnm).Nonempty :=
    ⟨_, ofConst m n 1, hconst_adm, rfl⟩
  have hex_seq : ∀ k : ℕ, ∃ u ∈ sobolevAdmissible m n hn2 hnm,
      sobolevFunctional m n hn2 hnm ε α u <
        sobolevInf m n hn2 hnm ε α +
          min ((-sobolevInf m n hn2 hnm ε α) / 2) (1 / ((k : ℝ) + 1)) := by
    intro k
    have hδ_pos : 0 < min ((-sobolevInf m n hn2 hnm ε α) / 2) (1 / ((k : ℝ) + 1)) :=
      lt_min (by linarith) (by positivity)
    obtain ⟨y, ⟨u, hu, rfl⟩, hy⟩ :=
      exists_lt_of_csInf_lt hnonempty
        (show sobolevInf m n hn2 hnm ε α <
          sobolevInf m n hn2 hnm ε α +
            min ((-sobolevInf m n hn2 hnm ε α) / 2) (1 / ((k : ℝ) + 1)) by linarith)
    exact ⟨u, hu, hy⟩
  choose u hu_adm hu_lt using hex_seq
  have hu_neg : ∀ k, sobolevFunctional m n hn2 hnm ε α (u k) < 0 := by
    intro k
    have h1 := hu_lt k
    have h2 : min ((-sobolevInf m n hn2 hnm ε α) / 2) (1 / ((k : ℝ) + 1)) ≤
        (-sobolevInf m n hn2 hnm ε α) / 2 := min_le_left _ _
    linarith
  have hu_tend : Tendsto (fun k ↦ sobolevFunctional m n hn2 hnm ε α (u k))
      atTop (𝓝 (sobolevInf m n hn2 hnm ε α)) := by
    have htop : Tendsto (fun k : ℕ ↦ sobolevInf m n hn2 hnm ε α + 1 / ((k : ℝ) + 1))
        atTop (𝓝 (sobolevInf m n hn2 hnm ε α)) := by
      have h := tendsto_const_nhds (x := sobolevInf m n hn2 hnm ε α)
        |>.add tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun k ↦ csInf_le hbdd ⟨u k, hu_adm k, rfl⟩) (fun k ↦ ?_)
    have hmin_r : min ((-sobolevInf m n hn2 hnm ε α) / 2) (1 / ((k : ℝ) + 1)) ≤
        1 / ((k : ℝ) + 1) := min_le_right _ _
    linarith [hu_lt k]
  obtain ⟨φ, u_lim, M, hφ_mono, hu_lim_adm, hF_tend, hF_le⟩ :=
    exists_admissible_limit_of_neg_seq hodd hn hm hε0 hα_ne u hu_adm hu_neg
  have hM_eq : M = sobolevInf m n hn2 hnm ε α :=
    tendsto_nhds_unique hF_tend (hu_tend.comp hφ_mono.tendsto_atTop)
  have hu_lim_eq : sobolevFunctional m n hn2 hnm ε α u_lim = sobolevInf m n hn2 hnm ε α :=
    le_antisymm (hF_le.trans_eq hM_eq) (csInf_le hbdd ⟨u_lim, hu_lim_adm, rfl⟩)
  -- Step 4: Spectral Euler–Lagrange equation
  refine ⟨hbdd, hinf_le, u_lim, hu_lim_adm, hu_lim_eq, fun idx ↦ ?_⟩
  have hmin_all : ∀ w ∈ sobolevAdmissible m n hn2 hnm,
      sobolevFunctional m n hn2 hnm ε α u_lim ≤ sobolevFunctional m n hn2 hnm ε α w := by
    intro w hw
    rw [hu_lim_eq, sobolevInf_def]
    exact csInf_le hbdd ⟨w, hw, rfl⟩
  have hEL := spectral_euler_lagrange_of_minimizer hn2 hnm hα_ne hu_lim_adm hmin_all idx
  rwa [hu_lim_eq] at hEL

end Papers.arxiv_2307_05401
