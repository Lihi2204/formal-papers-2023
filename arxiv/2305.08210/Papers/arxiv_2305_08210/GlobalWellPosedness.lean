module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abdallah Alsammani, "Mathematical Analysis of Autonomous and Nonautonomous Hepatitis B Virus
Transmission Models", arXiv:2305.08210 (v1), https://arxiv.org/abs/2305.08210,
DOI: 10.1007/978-3-031-37108-0_21. Original paper copyright (c) 2023 Abdallah Alsammani,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2305_08210.LocalAndPositivity

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global Well-Posedness, A Priori Bounds, and Flow Semigroup (`arXiv:2305.08210`)

Sharp a priori upper bounds, global forward existence and uniqueness on `[t₀, ∞)`, autonomous flow
semigroup identities, disease-free equilibrium invariance, and boundary/upper-bound erratum
counterexamples for the autonomous HBV model in Abdallah Alsammani, *Mathematical Analysis of
Autonomous and Nonautonomous Hepatitis B Virus Transmission Models* (`arXiv:2305.08210v1`,
`Main.tex`), proven under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_08210.HBV.convex_comb_exp_le`: sharp exponential convex combination bound.
- `Papers.arxiv_2305_08210.HBV.isAutoSolOnIco_sum_exp_le`, `isAutoSolOnIco_sum_le`,
  `isAutoSolOnIco_z_le`, `isAutoSolOnIco_z_le_max`: sharp a priori bounds for `x + y` and `z` on
  `[t₀, t₀ + T)`.
- `Papers.arxiv_2305_08210.HBV.existsUnique_global_autoSol`, `autoSol`, `autoSol_def`,
  `autoSol_spec`, `autoSol_eq_of_isAutoSolOnIci`, `autoSol_init`: global well-posedness and
  canonical forward flow on `[t₀, ∞)`.
- `Papers.arxiv_2305_08210.HBV.autoSol_mem_nonnegOrthant`, `autoSol_pos_of_pos_init_sol`,
  `autoSol_sum_exp_le`, `autoSol_sum_le`, `autoSol_z_le`, `autoSol_z_le_max`: orthant
  invariance, positivity, and global a priori bounds along `HBV.autoSol`.
- `Papers.arxiv_2305_08210.HBV.autoSol_shift`, `autoSol_comp`, `autoSol_semigroup`,
  `autoSol_dfe`: time-shift invariance, cocycle/semigroup laws, and DFE invariance.
- `Papers.arxiv_2305_08210.HBV.counterexample_lemma1_boundary_zero`,
  `counterexample_paper_z_bound_missing_p`: explicit counterexamples to the boundary positivity
  claim in `\label{L_1}` and the omitted factor `p` in the printed `z(t)` upper bound.

## Source correspondence

- `\label{eq-bdd}` and Global Existence Theorem (Section 2.1): `HBV.existsUnique_global_autoSol`,
  `HBV.autoSol`, `HBV.autoSol_sum_le`, `HBV.autoSol_z_le`.
- `\label{L_1}` (Section 2.1): `HBV.counterexample_lemma1_boundary_zero`.

## Formalization Notes

- In `\label{L_1}` (`Main.tex`, lines 154–156), trajectories starting at `(Λ / μ₁, 0, 0)` stay on
  the disease-free boundary `y(t) = z(t) = 0` (`HBV.counterexample_lemma1_boundary_zero`).
- In Section 2.1 (`Main.tex`, lines 204–209), the printed `z(t)` bound omits the factor `p` and
  uses `+μ₃ (t - t₀)` (`HBV.counterexample_paper_z_bound_missing_p`); the sharp repaired bound is
  `HBV.autoSol_z_le`. See `README.md#formalization-notes` §1–§2.
-/

public section

namespace Papers.arxiv_2305_08210

open Filter Function Metric Real Set
open scoped NNReal Topology

namespace HBV

/-! ## 1. Sharp A Priori Upper Bounds -/

/-- Exponential convex combination bound `a * exp (-μ * Δ) + b * (1 - exp (-μ * Δ)) ≤ max a b`
for `μ > 0` and `Δ ≥ 0`. -/
theorem convex_comb_exp_le {a b μ Δ : ℝ} (hμ : 0 < μ) (hΔ : 0 ≤ Δ) :
    a * Real.exp (-μ * Δ) + b * (1 - Real.exp (-μ * Δ)) ≤ max a b := by
  have h0 : 0 ≤ Real.exp (-μ * Δ) := (Real.exp_pos _).le
  have h1 : Real.exp (-μ * Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1m : 0 ≤ 1 - Real.exp (-μ * Δ) := sub_nonneg.mpr h1
  calc
    a * Real.exp (-μ * Δ) + b * (1 - Real.exp (-μ * Δ))
      ≤ max a b * Real.exp (-μ * Δ) + max a b * (1 - Real.exp (-μ * Δ)) := by
        gcongr; exacts [le_max_left a b, le_max_right a b]
    _ = max a b := by ring

private lemma nonaut_sum_exp_le_on_Ico {P : Params} {Λ : ℝ → ℝ} {a T Λ_M : ℝ} {u : ℝ → State}
    (hu_cont : ContinuousOn u (Ico a T))
    (hu_deriv : ∀ s ∈ Ico a T, HasDerivWithinAt u (nonautField P Λ s (u s)) (Ici s) s)
    (hu_nn : ∀ s ∈ Ico a T, u s ∈ ODE.nonnegOrthant (Fin 3))
    (hΛ_le : ∀ s ∈ Ico a T, Λ s ≤ Λ_M) {t : ℝ} (ht : t ∈ Ico a T) :
    u t 0 + u t 1 ≤
      (u a 0 + u a 1) * Real.exp (-P.muStar * (t - a)) +
        (Λ_M / P.muStar) * (1 - Real.exp (-P.muStar * (t - a))) := by
  let V : ℝ → ℝ := fun s ↦ u s 0 + u s 1
  let V' : ℝ → ℝ := fun s ↦ nonautField P Λ s (u s) 0 + nonautField P Λ s (u s) 1
  have hV_cont : ContinuousOn V (Ico a T) :=
    ((EuclideanSpace.proj 0).continuous.comp_continuousOn hu_cont).add
      ((EuclideanSpace.proj 1).continuous.comp_continuousOn hu_cont)
  have hVd : ∀ s ∈ Ico a T, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    (hasDerivWithinAt_coord (hu_deriv s hs) 0).add (hasDerivWithinAt_coord (hu_deriv s hs) 1)
  have hVle : ∀ s ∈ Ico a T, V' s ≤ -P.muStar * V s + Λ_M := fun s hs ↦ by
    have hsnn := mem_nonnegOrthant_iff_coords.mp (hu_nn s hs)
    have hV'eq : V' s = Λ s - P.μ₁ * u s 0 - P.μ₂ * u s 1 := by
      dsimp only [V']; simp only [nonautField_apply_zero, nonautField_apply_one]; ring
    have hmu1 := mul_le_mul_of_nonneg_right P.muStar_le_mu₁ hsnn.1
    have hmu2 := mul_le_mul_of_nonneg_right P.muStar_le_mu₂ hsnn.2.1
    dsimp only [V]; linarith [hΛ_le s hs]
  exact ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico P.muStar_pos hV_cont hVd hVle ht

private lemma nonaut_z_le_on_Ico {P : Params} {Λ : ℝ → ℝ} {a T M : ℝ} {u : ℝ → State}
    (hu_cont : ContinuousOn u (Ico a T))
    (hu_deriv : ∀ s ∈ Ico a T, HasDerivWithinAt u (nonautField P Λ s (u s)) (Ici s) s)
    (hu_y_le : ∀ s ∈ Ico a T, u s 1 ≤ M) {t : ℝ} (ht : t ∈ Ico a T) :
    u t 2 ≤ Real.exp (-P.μ₃ * (t - a)) * u a 2 +
      P.effProd * M * ((1 - Real.exp (-P.μ₃ * (t - a))) / P.μ₃) := by
  have h2_cont : ContinuousOn (fun s ↦ u s 2) (Ico a T) :=
    (EuclideanSpace.proj 2).continuous.comp_continuousOn hu_cont
  have h2d : ∀ s ∈ Ico a T,
      HasDerivWithinAt (fun r ↦ u r 2) (nonautField P Λ s (u s) 2) (Ici s) s :=
    fun s hs ↦ hasDerivWithinAt_coord (hu_deriv s hs) 2
  have h2le : ∀ s ∈ Ico a T,
      nonautField P Λ s (u s) 2 ≤ -P.μ₃ * u s 2 + P.effProd * M := fun s hs ↦ by
    rw [nonautField_apply_two]
    linarith [mul_le_mul_of_nonneg_left (hu_y_le s hs) P.effProd_pos.le]
  exact (ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico P.hμ₃ h2_cont h2d h2le ht).trans_eq
    (by ring)

/-- Sharp exponential upper bound for `x(t) + y(t)` along any autonomous HBV solution on
`[t₀, t₀ + T)` starting in `ODE.nonnegOrthant (Fin 3)`. -/
theorem isAutoSolOnIco_sum_exp_le {P : AutoParams} {t₀ T : ℝ} {u₀ : State} {u : ℝ → State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) (hu : IsAutoSolOnIco P t₀ T u₀ u)
    {t : ℝ} (ht : t ∈ Ico t₀ (t₀ + T)) :
    u t 0 + u t 1 ≤
      (u₀ 0 + u₀ 1) * Real.exp (-P.muStar * (t - t₀)) +
        (P.Λ / P.muStar) * (1 - Real.exp (-P.muStar * (t - t₀))) := by
  have hbound := nonaut_sum_exp_le_on_Ico hu.continuousOn
    (fun s hs ↦ (hu.hasDerivWithinAt_Ici hs).congr_deriv
      (nonautField_const_eq_autoField P s (u s)).symm)
    (fun s hs ↦ (autoSol_mem_nonnegOrthant_Ico hu₀ hu s hs).1) (fun _ _ ↦ le_rfl) ht
  simpa only [hu.init] using hbound

/-- Uniform upper bound `0 ≤ x(t) + y(t) ≤ max (x₀ + y₀) (Λ / min(μ₁, μ₂))` along any
autonomous HBV solution on `[t₀, t₀ + T)` starting in `ODE.nonnegOrthant (Fin 3)`. -/
theorem isAutoSolOnIco_sum_le {P : AutoParams} {t₀ T : ℝ} {u₀ : State} {u : ℝ → State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) (hu : IsAutoSolOnIco P t₀ T u₀ u)
    {t : ℝ} (ht : t ∈ Ico t₀ (t₀ + T)) :
    0 ≤ u t 0 + u t 1 ∧ u t 0 + u t 1 ≤ max (u₀ 0 + u₀ 1) (P.Λ / P.muStar) := by
  have hnn := mem_nonnegOrthant_iff_coords.mp (autoSol_mem_nonnegOrthant_Ico hu₀ hu t ht).1
  refine ⟨add_nonneg hnn.1 hnn.2.1, (isAutoSolOnIco_sum_exp_le hu₀ hu ht).trans ?_⟩
  exact convex_comb_exp_le P.muStar_pos (sub_nonneg.mpr ht.1)

/-- Sharp repaired upper bound for `z(t)` along any autonomous HBV solution on `[t₀, t₀ + T)`
starting in `ODE.nonnegOrthant (Fin 3)`, including the viral production factor `p` and
decaying exponential `exp (-μ₃ (t - t₀))`. -/
theorem isAutoSolOnIco_z_le {P : AutoParams} {t₀ T : ℝ} {u₀ : State} {u : ℝ → State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) (hu : IsAutoSolOnIco P t₀ T u₀ u)
    {t : ℝ} (ht : t ∈ Ico t₀ (t₀ + T)) :
    0 ≤ u t 2 ∧
      u t 2 ≤ Real.exp (-P.μ₃ * (t - t₀)) * u₀ 2 +
        P.effProd * max (u₀ 0 + u₀ 1) (P.Λ / P.muStar) *
          ((1 - Real.exp (-P.μ₃ * (t - t₀))) / P.μ₃) := by
  have hnn := mem_nonnegOrthant_iff_coords.mp (autoSol_mem_nonnegOrthant_Ico hu₀ hu t ht).1
  refine ⟨hnn.2.2, ?_⟩
  have hbound := nonaut_z_le_on_Ico (M := max (u₀ 0 + u₀ 1) (P.Λ / P.muStar))
    hu.continuousOn
    (fun s hs ↦ (hu.hasDerivWithinAt_Ici hs).congr_deriv
      (nonautField_const_eq_autoField P s (u s)).symm)
    (fun s hs ↦ by
      have hsnn := mem_nonnegOrthant_iff_coords.mp (autoSol_mem_nonnegOrthant_Ico hu₀ hu s hs).1
      linarith [(isAutoSolOnIco_sum_le hu₀ hu hs).2, hsnn.1]) ht
  simpa only [hu.init] using hbound

/-- Uniform `max` bound for `z(t)` along any autonomous HBV solution on `[t₀, t₀ + T)`
starting in `ODE.nonnegOrthant (Fin 3)`. -/
theorem isAutoSolOnIco_z_le_max {P : AutoParams} {t₀ T : ℝ} {u₀ : State} {u : ℝ → State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) (hu : IsAutoSolOnIco P t₀ T u₀ u)
    {t : ℝ} (ht : t ∈ Ico t₀ (t₀ + T)) :
    u t 2 ≤ max (u₀ 2) (P.effProd * max (u₀ 0 + u₀ 1) (P.Λ / P.muStar) / P.μ₃) := by
  have h := (isAutoSolOnIco_z_le hu₀ hu ht).2
  have heq : Real.exp (-P.μ₃ * (t - t₀)) * u₀ 2 +
      P.effProd * max (u₀ 0 + u₀ 1) (P.Λ / P.muStar) *
        ((1 - Real.exp (-P.μ₃ * (t - t₀))) / P.μ₃) =
      u₀ 2 * Real.exp (-P.μ₃ * (t - t₀)) +
        (P.effProd * max (u₀ 0 + u₀ 1) (P.Λ / P.muStar) / P.μ₃) *
          (1 - Real.exp (-P.μ₃ * (t - t₀))) := by ring
  rw [heq] at h
  exact h.trans (convex_comb_exp_le P.hμ₃ (sub_nonneg.mpr ht.1))

/-! ## 2. Global Existence, Uniqueness, and Canonical Flow -/

/-- **Global existence and uniqueness for the autonomous HBV system**: for any initial time
`t₀ : ℝ` and nonnegative state `u₀ ∈ ODE.nonnegOrthant (Fin 3)`, there exists a unique global
solution `u` on `[t₀, ∞)` remaining in `ODE.nonnegOrthant (Fin 3)` and satisfying the sharp
`x + y` and `z` bounds. -/
theorem existsUnique_global_autoSol (P : AutoParams) (t₀ : ℝ) {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) :
    ∃ u : ℝ → State, IsAutoSolOnIci P t₀ u₀ u ∧
      (∀ t ∈ Ici t₀, u t ∈ ODE.nonnegOrthant (Fin 3)) ∧
      (∀ t ∈ Ici t₀, u t 0 + u t 1 ≤ max (u₀ 0 + u₀ 1) (P.Λ / P.muStar)) ∧
      (∀ t ∈ Ici t₀, u t 2 ≤ Real.exp (-P.μ₃ * (t - t₀)) * u₀ 2 +
        P.effProd * max (u₀ 0 + u₀ 1) (P.Λ / P.muStar) *
          ((1 - Real.exp (-P.μ₃ * (t - t₀))) / P.μ₃)) ∧
      ∀ v : ℝ → State, IsAutoSolOnIci P t₀ u₀ v → EqOn v u (Ici t₀) := by
  rcases exists_maximal_autoSol P t₀ u₀ with
    ⟨u, hu, huniq⟩ | ⟨T_max, hT, u, hu, _, hblow⟩
  · refine ⟨u, hu, fun t ht ↦ (autoSol_mem_nonnegOrthant_Ici hu₀ hu t ht).1,
      fun t ht ↦ (isAutoSolOnIco_sum_le hu₀ (hu.restrict_Ico (T := t - t₀ + 1)
        (by linarith [Set.mem_Ici.mp ht])) ⟨ht, by linarith [Set.mem_Ici.mp ht]⟩).2,
      fun t ht ↦ (isAutoSolOnIco_z_le hu₀ (hu.restrict_Ico (T := t - t₀ + 1)
        (by linarith [Set.mem_Ici.mp ht])) ⟨ht, by linarith [Set.mem_Ici.mp ht]⟩).2,
      huniq⟩
  · exfalso
    let M : ℝ := max (u₀ 0 + u₀ 1) (P.Λ / P.muStar)
    let B : ℝ := M + max (u₀ 2) (P.effProd * M / P.μ₃)
    have hbd : ∀ t ∈ Ico t₀ (t₀ + T_max), |u t 0| + |u t 1| + |u t 2| ≤ B := fun t ht ↦ by
      have hnn := mem_nonnegOrthant_iff_coords.mp (autoSol_mem_nonnegOrthant_Ico hu₀ hu t ht).1
      have hxy := (isAutoSolOnIco_sum_le hu₀ hu ht).2
      have hz := isAutoSolOnIco_z_le_max hu₀ hu ht
      rw [abs_of_nonneg hnn.1, abs_of_nonneg hnn.2.1, abs_of_nonneg hnn.2.2]
      dsimp only [B, M]; linarith
    have hev1 : ∀ᶠ t in nhdsWithin (t₀ + T_max) (Iio (t₀ + T_max)),
        |u t 0| + |u t 1| + |u t 2| ≤ B :=
      mem_of_superset (Ioo_mem_nhdsLT (by linarith : t₀ < t₀ + T_max)) fun t ht ↦
        hbd t ⟨ht.1.le, ht.2⟩
    have hev2 : ∀ᶠ t in nhdsWithin (t₀ + T_max) (Iio (t₀ + T_max)),
        B + 1 ≤ |u t 0| + |u t 1| + |u t 2| :=
      hblow.eventually_ge_atTop (B + 1)
    have : (nhdsWithin (t₀ + T_max) (Iio (t₀ + T_max))).NeBot := inferInstance
    obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists
    linarith

/-- Canonical global forward solution of the autonomous HBV system starting at `u₀` at time
`t₀` when `u₀ ∈ ODE.nonnegOrthant (Fin 3)` (and defaulting to `fun _ ↦ u₀` otherwise). -/
noncomputable def autoSol (P : AutoParams) (t₀ : ℝ) (u₀ : State) : ℝ → State :=
  @dite _ (u₀ ∈ ODE.nonnegOrthant (Fin 3)) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_global_autoSol P t₀ h))
    (fun _ _ ↦ u₀)

/-- Defining equality for `HBV.autoSol`. -/
theorem autoSol_def (P : AutoParams) (t₀ : ℝ) (u₀ : State) :
    autoSol P t₀ u₀ =
      @dite _ (u₀ ∈ ODE.nonnegOrthant (Fin 3)) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (existsUnique_global_autoSol P t₀ h))
        (fun _ _ ↦ u₀) := by rfl

/-- `HBV.autoSol P t₀ u₀` solves the autonomous HBV ODE on `[t₀, ∞)` whenever
`u₀ ∈ ODE.nonnegOrthant (Fin 3)`. -/
theorem autoSol_spec (P : AutoParams) (t₀ : ℝ) {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) :
    IsAutoSolOnIci P t₀ u₀ (autoSol P t₀ u₀) := by
  rw [autoSol_def, dite_eq_left hu₀]
  exact (Classical.choose_spec (existsUnique_global_autoSol P t₀ hu₀)).1

/-- Any global autonomous HBV solution starting at `u₀ ∈ ODE.nonnegOrthant (Fin 3)` coincides
with `HBV.autoSol P t₀ u₀` on `[t₀, ∞)`. -/
theorem autoSol_eq_of_isAutoSolOnIci {P : AutoParams} {t₀ : ℝ} {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) {v : ℝ → State} (hv : IsAutoSolOnIci P t₀ u₀ v) :
    EqOn v (autoSol P t₀ u₀) (Ici t₀) :=
  eqOn_Ici_of_isAutoSolOnIci hv (autoSol_spec P t₀ hu₀)

/-- Initial-value identity `autoSol P t₀ u₀ t₀ = u₀`. -/
@[simp, grind =]
theorem autoSol_init (P : AutoParams) (t₀ : ℝ) (u₀ : State) :
    autoSol P t₀ u₀ t₀ = u₀ := by
  rw [autoSol_def]
  by_cases hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)
  · rw [dite_eq_left hu₀]
    exact (Classical.choose_spec (existsUnique_global_autoSol P t₀ hu₀)).1.init
  · rw [dite_eq_right hu₀]

/-! ## 3. Positivity, Global Bounds, Semigroup Laws, and DFE Invariance -/

/-- Forward invariance of `ODE.nonnegOrthant (Fin 3)` and strict positivity of `x(t)` for `t > t₀`
along `HBV.autoSol`. -/
theorem autoSol_mem_nonnegOrthant (P : AutoParams) {t₀ : ℝ} {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) {t : ℝ} (ht : t₀ ≤ t) :
    autoSol P t₀ u₀ t ∈ ODE.nonnegOrthant (Fin 3) ∧ (t₀ < t → 0 < autoSol P t₀ u₀ t 0) :=
  autoSol_mem_nonnegOrthant_Ici hu₀ (autoSol_spec P t₀ hu₀) t ht

/-- Strict positivity of all three coordinates along `HBV.autoSol` from strictly positive initial
data. -/
theorem autoSol_pos_of_pos_init_sol (P : AutoParams) {t₀ : ℝ} {u₀ : State}
    (hu₀ : 0 < u₀ 0 ∧ 0 < u₀ 1 ∧ 0 < u₀ 2) {t : ℝ} (ht : t₀ ≤ t) :
    0 < autoSol P t₀ u₀ t 0 ∧ 0 < autoSol P t₀ u₀ t 1 ∧ 0 < autoSol P t₀ u₀ t 2 :=
  autoSol_pos_of_pos_init hu₀
    (autoSol_spec P t₀ (mem_nonnegOrthant_iff_coords.mpr ⟨hu₀.1.le, hu₀.2.1.le, hu₀.2.2.le⟩))
    t ht

/-- Sharp exponential upper bound for `x(t) + y(t)` along `HBV.autoSol`. -/
theorem autoSol_sum_exp_le (P : AutoParams) {t₀ : ℝ} {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) {t : ℝ} (ht : t₀ ≤ t) :
    autoSol P t₀ u₀ t 0 + autoSol P t₀ u₀ t 1 ≤
      (u₀ 0 + u₀ 1) * Real.exp (-P.muStar * (t - t₀)) +
        (P.Λ / P.muStar) * (1 - Real.exp (-P.muStar * (t - t₀))) :=
  isAutoSolOnIco_sum_exp_le hu₀ ((autoSol_spec P t₀ hu₀).restrict_Ico (T := t - t₀ + 1)
    (by linarith [ht])) ⟨ht, by linarith [ht]⟩

/-- Uniform upper bound `0 ≤ x(t) + y(t) ≤ max (x₀ + y₀) (Λ / min(μ₁, μ₂))` along
`HBV.autoSol`. -/
theorem autoSol_sum_le (P : AutoParams) {t₀ : ℝ} {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) {t : ℝ} (ht : t₀ ≤ t) :
    0 ≤ autoSol P t₀ u₀ t 0 + autoSol P t₀ u₀ t 1 ∧
      autoSol P t₀ u₀ t 0 + autoSol P t₀ u₀ t 1 ≤ max (u₀ 0 + u₀ 1) (P.Λ / P.muStar) :=
  isAutoSolOnIco_sum_le hu₀ ((autoSol_spec P t₀ hu₀).restrict_Ico (T := t - t₀ + 1)
    (by linarith [ht])) ⟨ht, by linarith [ht]⟩

/-- Sharp repaired upper bound for `z(t)` along `HBV.autoSol`. -/
theorem autoSol_z_le (P : AutoParams) {t₀ : ℝ} {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) {t : ℝ} (ht : t₀ ≤ t) :
    0 ≤ autoSol P t₀ u₀ t 2 ∧
      autoSol P t₀ u₀ t 2 ≤ Real.exp (-P.μ₃ * (t - t₀)) * u₀ 2 +
        P.effProd * max (u₀ 0 + u₀ 1) (P.Λ / P.muStar) *
          ((1 - Real.exp (-P.μ₃ * (t - t₀))) / P.μ₃) :=
  isAutoSolOnIco_z_le hu₀ ((autoSol_spec P t₀ hu₀).restrict_Ico (T := t - t₀ + 1)
    (by linarith [ht])) ⟨ht, by linarith [ht]⟩

/-- Uniform `max` bound for `z(t)` along `HBV.autoSol`. -/
theorem autoSol_z_le_max (P : AutoParams) {t₀ : ℝ} {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) {t : ℝ} (ht : t₀ ≤ t) :
    autoSol P t₀ u₀ t 2 ≤
      max (u₀ 2) (P.effProd * max (u₀ 0 + u₀ 1) (P.Λ / P.muStar) / P.μ₃) :=
  isAutoSolOnIco_z_le_max hu₀ ((autoSol_spec P t₀ hu₀).restrict_Ico (T := t - t₀ + 1)
    (by linarith [ht])) ⟨ht, by linarith [ht]⟩

/-- **Time-translation invariance** for `HBV.autoSol`:
`autoSol P t₀ u₀ t = autoSol P 0 u₀ (t - t₀)` for all `t ≥ t₀` when
`u₀ ∈ ODE.nonnegOrthant (Fin 3)`. -/
theorem autoSol_shift (P : AutoParams) {t₀ : ℝ} {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) {t : ℝ} (ht : t₀ ≤ t) :
    autoSol P t₀ u₀ t = autoSol P 0 u₀ (t - t₀) := by
  let v : ℝ → State := fun r ↦ autoSol P 0 u₀ (r - t₀)
  have hv : IsAutoSolOnIci P t₀ u₀ v := by
    rw [isAutoSolOnIci_iff]
    refine ⟨by simp [v], fun r hr ↦ ?_⟩
    have hmaps : MapsTo (fun s : ℝ ↦ s - t₀) (Ici t₀) (Ici 0) := fun _ hs ↦ sub_nonneg.mpr hs
    exact hasDerivWithinAt_shift_sub hmaps ((autoSol_spec P 0 hu₀).hasDerivWithinAt (hmaps hr))
  exact (autoSol_eq_of_isAutoSolOnIci hu₀ hv ht).symm

/-- **Flow cocycle law** for `HBV.autoSol`: restarting at `s ≥ t₀` from `autoSol P t₀ u₀ s`
reproduces `autoSol P t₀ u₀ t` for all `t ≥ s`. -/
theorem autoSol_comp (P : AutoParams) {t₀ s t : ℝ} {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) (hs : t₀ ≤ s) (ht : s ≤ t) :
    autoSol P s (autoSol P t₀ u₀ s) t = autoSol P t₀ u₀ t := by
  have hxs := (autoSol_mem_nonnegOrthant P hu₀ hs).1
  have hsol : IsAutoSolOnIci P s (autoSol P t₀ u₀ s) (autoSol P t₀ u₀) :=
    isAutoSolOnIci_iff.mpr
      ⟨rfl, fun r hr ↦ ((autoSol_spec P t₀ hu₀).hasDerivWithinAt (hs.trans hr)).mono
        (Ici_subset_Ici.mpr hs)⟩
  exact (autoSol_eq_of_isAutoSolOnIci hxs hsol ht).symm

/-- **Autonomous semigroup property** at initial time `0`:
`autoSol P 0 (autoSol P 0 u₀ s) t = autoSol P 0 u₀ (s + t)` for `0 ≤ s` and `0 ≤ t`. -/
theorem autoSol_semigroup (P : AutoParams) {s t : ℝ} {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    autoSol P 0 (autoSol P 0 u₀ s) t = autoSol P 0 u₀ (s + t) := by
  have hst : s ≤ s + t := by linarith
  rw [← autoSol_comp P hu₀ hs hst,
    autoSol_shift P (autoSol_mem_nonnegOrthant P hu₀ hs).1 hst, add_sub_cancel_left]

private lemma dfe_isEquilibrium (P : AutoParams) :
    autoField P (mkState (P.Λ / P.μ₁) 0 0) = 0 := by
  ext i; fin_cases i
  · change autoField P (mkState (P.Λ / P.μ₁) 0 0) 0 = 0
    rw [autoField_apply_zero, mkState_zero, mkState_one, mkState_two,
      mul_div_cancel₀ _ P.hμ₁.ne']
    ring
  · change autoField P (mkState (P.Λ / P.μ₁) 0 0) 1 = 0
    rw [autoField_apply_one, mkState_one, mkState_two]; ring
  · change autoField P (mkState (P.Λ / P.μ₁) 0 0) 2 = 0
    rw [autoField_apply_two, mkState_one, mkState_two]; ring

private lemma dfe_mem_nonnegOrthant (P : AutoParams) :
    mkState (P.Λ / P.μ₁) 0 0 ∈ ODE.nonnegOrthant (Fin 3) := by
  rw [mem_nonnegOrthant_iff_coords, mkState_zero, mkState_one, mkState_two]
  exact ⟨(div_pos P.hΛ P.hμ₁).le, le_rfl, le_rfl⟩

/-- Any trajectory of `HBV.autoSol P` starting at the disease-free equilibrium remains constant
there for all `t ≥ t₀`. -/
theorem autoSol_dfe (P : AutoParams) (t₀ : ℝ) {t : ℝ} (ht : t₀ ≤ t) :
    autoSol P t₀ (mkState (P.Λ / P.μ₁) 0 0) t = mkState (P.Λ / P.μ₁) 0 0 := by
  have hconst : IsAutoSolOnIci P t₀ (mkState (P.Λ / P.μ₁) 0 0)
      (fun _ ↦ mkState (P.Λ / P.μ₁) 0 0) :=
    isAutoSolOnIci_iff.mpr ⟨rfl, fun _ _ ↦ by
      rw [dfe_isEquilibrium]
      exact (hasDerivAt_const _ (mkState (P.Λ / P.μ₁) 0 0)).hasDerivWithinAt⟩
  exact (autoSol_eq_of_isAutoSolOnIci (dfe_mem_nonnegOrthant P) hconst ht).symm

/-! ## 4. Erratum Counterexamples -/

/-- **Counterexample to boundary strict positivity**: starting at the disease-free equilibrium
`u₀ = (Λ / μ₁, 0, 0)` in `ODE.nonnegOrthant (Fin 3)`, the unique global solution has
`y(t) = z(t) = 0` for all `t ≥ 0` and therefore fails strict positivity
`0 < x(t) ∧ 0 < y(t) ∧ 0 < z(t)`. -/
theorem counterexample_lemma1_boundary_zero :
    ∃ (P : AutoParams) (u₀ : State), u₀ ∈ ODE.nonnegOrthant (Fin 3) ∧
      ∀ t ≥ (0 : ℝ),
        ¬ (0 < autoSol P 0 u₀ t 0 ∧ 0 < autoSol P 0 u₀ t 1 ∧ 0 < autoSol P 0 u₀ t 2) ∧
        autoSol P 0 u₀ t 1 = 0 ∧ autoSol P 0 u₀ t 2 = 0 := by
  let P : AutoParams := {
    μ₁ := 1, μ₂ := 1, μ₃ := 1, β := 1, η := 1 / 2, ε := 1 / 2, p := 1, q := 1, Λ := 1
    hμ₁ := by norm_num, hμ₂ := by norm_num, hμ₃ := by norm_num, hβ := by norm_num
    hη₀ := by norm_num, hη₁ := by norm_num, hε₀ := by norm_num, hε₁ := by norm_num
    hp := by norm_num, hq := by norm_num, hΛ := by norm_num
  }
  let u₀ : State := mkState (P.Λ / P.μ₁) 0 0
  refine ⟨P, u₀, dfe_mem_nonnegOrthant P, fun t ht ↦ ?_⟩
  have hsol : autoSol P 0 u₀ t = u₀ := autoSol_dfe P 0 ht
  have hy : autoSol P 0 u₀ t 1 = 0 := by rw [hsol]; exact mkState_one _ _ _
  have hz : autoSol P 0 u₀ t 2 = 0 := by rw [hsol]; exact mkState_two _ _ _
  exact ⟨fun h ↦ by linarith [h.2.1], hy, hz⟩

/-- **Counterexample to the omitted factor `p` in the free-virus `z(t)` upper bound**: with
`Λ = μ₁ = μ₂ = μ₃ = β = q = 1`, `η = ε = 1 / 2`, `p = 10`, and
`u₀ = mkState 0 1 0 ∈ ODE.nonnegOrthant (Fin 3)`, the unique global solution `u = autoSol P 0 u₀`
strictly exceeds `exp (μ₃ * t) * z₀ + (1 - ε) * M * ((1 - exp (-μ₃ * t)) / μ₃)` for some
`t > 0`. -/
theorem counterexample_paper_z_bound_missing_p :
    ∃ (P : AutoParams) (u₀ : State), u₀ ∈ ODE.nonnegOrthant (Fin 3) ∧
      ∃ t > (0 : ℝ),
        Real.exp (P.μ₃ * t) * u₀ 2 +
          (1 - P.ε) * max (u₀ 0 + u₀ 1) (P.Λ / P.muStar) *
            ((1 - Real.exp (-P.μ₃ * t)) / P.μ₃) <
          autoSol P 0 u₀ t 2 := by
  let P : AutoParams := {
    μ₁ := 1, μ₂ := 1, μ₃ := 1, β := 1, η := 1 / 2, ε := 1 / 2, p := 10, q := 1, Λ := 1
    hμ₁ := by norm_num, hμ₂ := by norm_num, hμ₃ := by norm_num, hβ := by norm_num
    hη₀ := by norm_num, hη₁ := by norm_num, hε₀ := by norm_num, hε₁ := by norm_num
    hp := by norm_num, hq := by norm_num, hΛ := by norm_num
  }
  let u₀ : State := mkState 0 1 0
  have hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3) := by
    rw [mem_nonnegOrthant_iff_coords]
    simp only [u₀, mkState_zero, mkState_one, mkState_two]; norm_num
  refine ⟨P, u₀, hu₀, ?_⟩
  let u : ℝ → State := autoSol P 0 u₀
  let rhs : ℝ → ℝ := fun t ↦
    Real.exp (P.μ₃ * t) * u₀ 2 +
      (1 - P.ε) * max (u₀ 0 + u₀ 1) (P.Λ / P.muStar) *
        ((1 - Real.exp (-P.μ₃ * t)) / P.μ₃)
  have hM : max (u₀ 0 + u₀ 1) (P.Λ / P.muStar) = 1 := by
    have hmu : P.muStar = 1 := by rw [Params.muStar_def]; exact min_self 1
    simp only [u₀, mkState_zero, mkState_one, hmu]; norm_num [P]
  have hrhs_eq : ∀ t : ℝ, rhs t = (1 / 2 : ℝ) * (1 - Real.exp (-t)) := fun t ↦ by
    dsimp only [rhs]; rw [hM]
    have hu02 : u₀ 2 = 0 := by simp [u₀]
    rw [hu02]
    change Real.exp (1 * t) * 0 + (1 - 1 / 2) * 1 * ((1 - Real.exp (-1 * t)) / 1) = _
    ring_nf
  let g : ℝ → ℝ := fun t ↦ u t 2 - rhs t
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    rw [hrhs_eq 0, neg_zero, Real.exp_zero, sub_self, mul_zero, sub_zero]
    change autoSol P 0 u₀ 0 2 = 0
    rw [autoSol_init]; simp [u₀]
  have hu_d : HasDerivWithinAt (fun t ↦ u t 2) 5 (Ici 0) 0 := by
    have hd := (autoSol_spec P 0 hu₀).hasDerivWithinAt_coord_two (mem_Ici.mpr le_rfl)
    have hval : autoField P (u 0) 2 = 5 := by
      change autoField P (autoSol P 0 u₀ 0) 2 = 5
      rw [autoSol_init, autoField_apply_two, Params.effProd_def]
      simp only [u₀, mkState_one, mkState_two]; norm_num [P]
    exact hval ▸ hd
  have hrhs_d : HasDerivWithinAt rhs (1 / 2) (Ici 0) 0 := by
    have he : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (1 - Real.exp (-t))) (1 / 2) 0 := by
      have hexp := (hasDerivAt_id' (0 : ℝ)).neg.exp
      convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hexp).const_mul (1 / 2 : ℝ) using 1
      norm_num
    exact he.hasDerivWithinAt.congr (fun s _ ↦ hrhs_eq s) (hrhs_eq 0)
  have hg_d : HasDerivWithinAt g (5 - 1 / 2) (Ici 0) 0 := hu_d.sub hrhs_d
  have hslope : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 (5 - 1 / 2)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hg_d).mono_left
      (nhdsWithin_mono 0 fun _ (hs : 0 < _) ↦ ⟨hs.le, hs.ne'⟩)
  obtain ⟨t, hpos_slope, ht_mem⟩ :=
    ((hslope.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 5 - 1 / 2))).and
      (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hg_pos : 0 < g t := by
    rw [slope_def_field, hg0, sub_zero, sub_zero] at hpos_slope
    exact (div_pos_iff.mp hpos_slope).elim (·.1) (fun h ↦ by linarith [ht_mem.1, h.2])
  exact ⟨t, ht_mem.1, sub_pos.mp hg_pos⟩

end HBV

end Papers.arxiv_2305_08210

end
