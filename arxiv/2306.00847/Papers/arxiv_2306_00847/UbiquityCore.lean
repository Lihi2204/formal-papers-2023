module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taehyeong Kim, "On a Kurzweil type theorem
   via ubiquity", arXiv:2306.00847v2 (v1: 2023-06-01), https://arxiv.org/abs/2306.00847, DOI:
   https://doi.org/10.4064/aa230609-27-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import PaperLib.MeasureTheory.Covering.LocalDoublingDensity
public import PaperLib.MeasureTheory.Geometric.MassTransference
public import Papers.arxiv_2306_00847.Basic
public import Papers.arxiv_2306_00847.TransferenceAndWeyl
public import Papers.arxiv_2306_00847.TransferencePrinciple

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Dyadic Annulus Ubiquity and Full Torus Measure for `arXiv:2306.00847v2`

This module formalizes the dyadic annulus ball unions, local ubiquity definitions, and the full
torus Lebesgue measure criterion from Subsection 3.1 of Taehyeong Kim,
*On a Kurzweil type theorem via ubiquity* (`arXiv:2306.00847v2`):

- **Dyadic annulus unions and local ubiquity**: defines `dyadicAnnulusBallUnion`,
  `dyadicAnnulusUbiquityUnion`, local ubiquity `IsLocallyUbiquitous`, and `u`-regularity
  `IsURegular`.
- **Ahlfors regularity and full torus measure**: proves `m`-Ahlfors regularity of `torusMeasure m`
  (`isAhlforsRegularUpTo_torusMeasure`), full torus Lebesgue measure
  (`torusMeasure_torusPsiApproximableSet_eq_one_of_limSup_pos`) via Vitali covering, dyadic cube
  subdivision, and the local density criterion, and full `m`-dimensional Hausdorff measure from
  full torus measure (`hausdorffMeasure_eq_one_of_torusMeasure_eq_one`).

## Main declarations

- `dyadicAnnulusBallUnion`, `dyadicAnnulusUbiquityUnion`,
  `limsup_dyadicAnnulusBallUnion_subset_torusPsiApproximableSet`,
  `torusPsiApproximableSet_eq_limsup_dyadicAnnulusBallUnion`
- `IsLocallyUbiquitous`, `IsURegular`, `isAhlforsRegularUpTo_torusMeasure`,
  `hausdorffMeasure_eq_one_of_torusMeasure_eq_one`,
  `torusMeasure_torusPsiApproximableSet_eq_one_of_limSup_pos`

## Source correspondence

- `main.tex` (`\label{subsec3.1}`, lines 575–624):
  `dyadicAnnulusBallUnion`, `dyadicAnnulusUbiquityUnion`, `IsLocallyUbiquitous`, `IsURegular`,
  `torusMeasure_torusPsiApproximableSet_eq_one_of_limSup_pos`.

## Formalization notes

- In Subsection 3.1 (`main.tex:583-593`), the equality
  `W_A(ψ) = limsup_{i → ∞} Δ_l^u(ψ, i)` requires consecutive annuli `(l_i, u_i]` to overlap
  eventually (`l_{i+1} ≤ u_i`); in general only `limsup_{i → ∞} Δ_l^u(ψ, i) ⊆ W_A(ψ)` holds,
  which suffices for the lower bound `μH[s](W_A(ψ)) = μH[s]([0, 1]^m)`.
-/

@[expose] public section

namespace Papers.arxiv_2306_00847

open scoped ENNReal Matrix NNReal Pointwise Topology
open Filter Function MeasureTheory Set

noncomputable section

/-! ### Subsection 3.1: Local Ubiquity Definitions and Limsup Relations -/

/-- The `i`-th dyadic annulus ball union `Δ_l^u(r, i)` on `(ℝ ⧸ ℤ)ᵐ` with radii `r ‖q‖`. -/
def dyadicAnnulusBallUnion {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (r : ℝ → ℝ) (l u : ℕ → ℕ) (i : ℕ) : Set (UnitAddTorus (Fin m)) :=
  ⋃ (q : Fin n → ℤ) (_ : (l i : ℝ) < ‖q‖ ∧ ‖q‖ ≤ (u i : ℝ)),
    Metric.ball (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) (r ‖q‖)

theorem dyadicAnnulusBallUnion_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (r : ℝ → ℝ) (l u : ℕ → ℕ) (i : ℕ) :
    dyadicAnnulusBallUnion A r l u i =
      ⋃ (q : Fin n → ℤ) (_ : (l i : ℝ) < ‖q‖ ∧ ‖q‖ ≤ (u i : ℝ)),
        Metric.ball (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) (r ‖q‖) :=
  rfl

@[simp, grind =]
theorem mem_dyadicAnnulusBallUnion_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {r : ℝ → ℝ} {l u : ℕ → ℕ} {i : ℕ} {x : UnitAddTorus (Fin m)} :
    x ∈ dyadicAnnulusBallUnion A r l u i ↔
      ∃ q : Fin n → ℤ, ((l i : ℝ) < ‖q‖ ∧ ‖q‖ ≤ (u i : ℝ)) ∧
        dist (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) x < r ‖q‖ := by
  simp only [dyadicAnnulusBallUnion, mem_iUnion, exists_prop, Metric.mem_ball, dist_comm]

/-- The `i`-th ubiquitous dyadic annulus union `Δ_l^u(ρ, i)` on `(ℝ ⧸ ℤ)ᵐ` with uniform radius
`ρ (u i)`. -/
def dyadicAnnulusUbiquityUnion {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ : ℝ → ℝ) (l u : ℕ → ℕ) (i : ℕ) : Set (UnitAddTorus (Fin m)) :=
  ⋃ (q : Fin n → ℤ) (_ : (l i : ℝ) < ‖q‖ ∧ ‖q‖ ≤ (u i : ℝ)),
    Metric.ball (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) (ρ (u i))

theorem dyadicAnnulusUbiquityUnion_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ : ℝ → ℝ) (l u : ℕ → ℕ) (i : ℕ) :
    dyadicAnnulusUbiquityUnion A ρ l u i =
      ⋃ (q : Fin n → ℤ) (_ : (l i : ℝ) < ‖q‖ ∧ ‖q‖ ≤ (u i : ℝ)),
        Metric.ball (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) (ρ (u i)) :=
  rfl

@[simp, grind =]
theorem mem_dyadicAnnulusUbiquityUnion_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {ρ : ℝ → ℝ} {l u : ℕ → ℕ} {i : ℕ} {x : UnitAddTorus (Fin m)} :
    x ∈ dyadicAnnulusUbiquityUnion A ρ l u i ↔
      ∃ q : Fin n → ℤ, ((l i : ℝ) < ‖q‖ ∧ ‖q‖ ≤ (u i : ℝ)) ∧
        dist (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) x < ρ (u i) := by
  simp only [dyadicAnnulusUbiquityUnion, mem_iUnion, exists_prop, Metric.mem_ball, dist_comm]

/-- Whenever `l i → ∞`, `limsup_{i → ∞} Δ_l^u(ψ, i)` is contained in
`torusPsiApproximableSet A ψ`. -/
theorem limsup_dyadicAnnulusBallUnion_subset_torusPsiApproximableSet
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ψ : ℝ → ℝ)
    {l u : ℕ → ℕ} (hl_tend : Tendsto l atTop atTop) :
    Filter.limsup (dyadicAnnulusBallUnion A ψ l u) atTop ⊆ torusPsiApproximableSet A ψ := by
  intro x hx
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hx
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, mem_iInter, mem_iUnion,
    mem_dyadicAnnulusBallUnion_iff] at hx
  rw [torusPsiApproximableSet_def, mem_ofPred_eq]
  intro hfin
  classical
  let B : ℝ := hfin.toFinset.sup' (by
    obtain ⟨_, _, q, _, hdist⟩ := hx 0
    exact ⟨q, hfin.mem_toFinset.mpr hdist⟩) fun q ↦ ‖q‖
  obtain ⟨M, hM⟩ := exists_nat_gt B
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hl_tend.eventually (eventually_ge_atTop M))
  obtain ⟨i, hiN, q, ⟨hli, _⟩, hdist⟩ := hx N
  have hle_B : ‖q‖ ≤ B := Finset.le_sup' (fun q : Fin n → ℤ ↦ ‖q‖) (hfin.mem_toFinset.mpr hdist)
  have hM_le : (M : ℝ) ≤ (l i : ℝ) := Nat.cast_le.mpr (hN i hiN)
  linarith

/-- Whenever `l i → ∞` and consecutive annuli eventually overlap (`l (i + 1) ≤ u i`),
`torusPsiApproximableSet A ψ` coincides with `limsup_{i → ∞} Δ_l^u(ψ, i)`. -/
theorem torusPsiApproximableSet_eq_limsup_dyadicAnnulusBallUnion
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ψ : ℝ → ℝ)
    {l u : ℕ → ℕ} (hl_tend : Tendsto l atTop atTop)
    (hov : ∀ᶠ i in atTop, l (i + 1) ≤ u i) :
    torusPsiApproximableSet A ψ = Filter.limsup (dyadicAnnulusBallUnion A ψ l u) atTop := by
  refine subset_antisymm ?_
    (limsup_dyadicAnnulusBallUnion_subset_torusPsiApproximableSet A ψ hl_tend)
  intro x hx
  rw [torusPsiApproximableSet_def, mem_ofPred_eq] at hx
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, mem_iInter, mem_iUnion,
    mem_dyadicAnnulusBallUnion_iff]
  obtain ⟨I₀, hI₀⟩ := eventually_atTop.mp hov
  intro N
  let i₀ : ℕ := max N I₀
  let B_int : Finset ℤ := Finset.Icc (-((l i₀ : ℕ) : ℤ)) ((l i₀ : ℕ) : ℤ)
  let F_bad : Set (Fin n → ℤ) := ↑(Fintype.piFinset fun _ : Fin n ↦ B_int)
  have hdiff : ({q : Fin n → ℤ |
      dist (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) x < ψ ‖q‖} \ F_bad).Infinite :=
    hx.sdiff (Finset.finite_toSet _)
  obtain ⟨q, hq_dist, hq_not_bad⟩ := hdiff.nonempty
  have hq_gt : (l i₀ : ℝ) < ‖q‖ := by
    by_contra hle; push Not at hle; apply hq_not_bad
    simp only [F_bad, B_int, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro j; rw [← abs_le]
    have hj : ‖q j‖ ≤ (l i₀ : ℝ) := (norm_le_pi_norm q j).trans hle
    rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.cast_natCast] at hj
    exact_mod_cast hj
  have hex_hi : ∃ k : ℕ, ‖q‖ ≤ (l (i₀ + k) : ℝ) := by
    obtain ⟨M, hM⟩ := exists_nat_gt ‖q‖
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hl_tend.eventually (eventually_ge_atTop M))
    refine ⟨K, ?_⟩
    have h1 : (M : ℝ) ≤ (l (i₀ + K) : ℝ) := Nat.cast_le.mpr (hK (i₀ + K) (Nat.le_add_left K i₀))
    linarith
  classical
  let k_min : ℕ := Nat.find hex_hi
  have hk_spec : ‖q‖ ≤ (l (i₀ + k_min) : ℝ) := Nat.find_spec hex_hi
  have hk_ne : k_min ≠ 0 := by intro h0; rw [h0, add_zero] at hk_spec; linarith
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  have hk_lt : k < k_min := by omega
  have hnot_k : (l (i₀ + k) : ℝ) < ‖q‖ := not_le.mp (Nat.find_min hex_hi hk_lt)
  have hle_u : ‖q‖ ≤ (u (i₀ + k) : ℝ) := by
    have hov_k : (l (i₀ + k + 1) : ℝ) ≤ (u (i₀ + k) : ℝ) :=
      Nat.cast_le.mpr (hI₀ (i₀ + k) (by omega))
    have hidx : i₀ + k_min = i₀ + k + 1 := by omega
    rw [hidx] at hk_spec; exact hk_spec.trans hov_k
  exact ⟨i₀ + k, by omega, q, ⟨hnot_k, hle_u⟩, hq_dist⟩

/-- Local ubiquity of `{A q mod 1}` on `(ℝ ⧸ ℤ)ᵐ` relative to `(ρ, l, u)`. -/
def IsLocallyUbiquitous {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ : ℝ → ℝ) (l u : ℕ → ℕ) : Prop :=
  Tendsto ρ atTop (𝓝 0) ∧ (∀ i, l i < u i) ∧ Tendsto l atTop atTop ∧
    ∃ κ > 0, ∀ (x₀ : UnitAddTorus (Fin m)) {r₀ : ℝ}, 0 < r₀ →
      ∃ i₀ : ℕ, ∀ i ≥ i₀,
        κ * (torusMeasure m).real (Metric.ball x₀ r₀) ≤
          (torusMeasure m).real (Metric.ball x₀ r₀ ∩ dyadicAnnulusUbiquityUnion A ρ l u i)

theorem isLocallyUbiquitous_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ : ℝ → ℝ) (l u : ℕ → ℕ) :
    IsLocallyUbiquitous A ρ l u =
      (Tendsto ρ atTop (𝓝 0) ∧ (∀ i, l i < u i) ∧ Tendsto l atTop atTop ∧
        ∃ κ > 0, ∀ (x₀ : UnitAddTorus (Fin m)) {r₀ : ℝ}, 0 < r₀ →
          ∃ i₀ : ℕ, ∀ i ≥ i₀,
            κ * (torusMeasure m).real (Metric.ball x₀ r₀) ≤
              (torusMeasure m).real (Metric.ball x₀ r₀ ∩ dyadicAnnulusUbiquityUnion A ρ l u i)) :=
  rfl

@[simp, grind =]
theorem isLocallyUbiquitous_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {ρ : ℝ → ℝ} {l u : ℕ → ℕ} :
    IsLocallyUbiquitous A ρ l u ↔
      Tendsto ρ atTop (𝓝 0) ∧ (∀ i, l i < u i) ∧ Tendsto l atTop atTop ∧
        ∃ κ > 0, ∀ (x₀ : UnitAddTorus (Fin m)) {r₀ : ℝ}, 0 < r₀ →
          ∃ i₀ : ℕ, ∀ i ≥ i₀,
            κ * (torusMeasure m).real (Metric.ball x₀ r₀) ≤
              (torusMeasure m).real (Metric.ball x₀ r₀ ∩ dyadicAnnulusUbiquityUnion A ρ l u i) :=
  Iff.rfl

/-- Geometric decay (`u`-regularity) of `ρ` along `u`: `0 < ρ (u i)` and
`ρ (u (i + 1)) ≤ λ * ρ (u i)` for all sufficiently large `i` and some `0 < λ < 1`. -/
def IsURegular (ρ : ℝ → ℝ) (u : ℕ → ℕ) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∃ i₀ : ℕ, ∀ i ≥ i₀, 0 < ρ (u i) ∧ ρ (u (i + 1)) ≤ lam * ρ (u i)

theorem isURegular_def (ρ : ℝ → ℝ) (u : ℕ → ℕ) :
    IsURegular ρ u =
      (∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∃ i₀ : ℕ,
        ∀ i ≥ i₀, 0 < ρ (u i) ∧ ρ (u (i + 1)) ≤ lam * ρ (u i)) := rfl

@[simp, grind =]
theorem isURegular_iff {ρ : ℝ → ℝ} {u : ℕ → ℕ} :
    IsURegular ρ u ↔
      ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∃ i₀ : ℕ,
        ∀ i ≥ i₀, 0 < ρ (u i) ∧ ρ (u (i + 1)) ≤ lam * ρ (u i) := Iff.rfl

/-! ### Subsection 3.1: Ahlfors Regularity of `torusMeasure` and BDV06 Ubiquity Theorem -/

section UbiquityHelpers

theorem isAhlforsRegularUpTo_torusMeasure (m : ℕ) :
    IsAhlforsRegularUpTo (torusMeasure m) (m : ℝ) ((2 : ℝ) ^ m) ((2 : ℝ) ^ m)
      (ENNReal.ofReal (1 / 2)) Set.univ := by
  refine ⟨Nat.cast_nonneg m, by positivity, by positivity,
    ENNReal.ofReal_pos.mpr (by norm_num), fun x _ r hr hrR ↦ ?_⟩
  have hrhalf : r < 1 / 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hrR
  rw [Set.univ_inter, torusMeasure_closedBall x hr hrhalf, mul_pow, Real.rpow_natCast]
  exact ⟨le_rfl, le_rfl⟩

private lemma isLocallyDoublingOn_torusMeasure (m : ℕ) :
    IsLocallyDoublingOn (torusMeasure m) Set.univ :=
  (isAhlforsRegularUpTo_torusMeasure m).isLocallyDoublingOn (by simp)

theorem measurableSet_dyadicAnnulusBallUnion {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : ℝ → ℝ) (l u : ℕ → ℕ) (i : ℕ) :
    MeasurableSet (dyadicAnnulusBallUnion A r l u i) := by
  let box : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-((u i : ℕ) : ℤ)) ((u i : ℕ) : ℤ)
  have heq : dyadicAnnulusBallUnion A r l u i =
      ⋃ q ∈ box.filter (fun q ↦ (l i : ℝ) < ‖q‖ ∧ ‖q‖ ≤ (u i : ℝ)),
        Metric.ball (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) (r ‖q‖) := by
    ext x
    simp only [dyadicAnnulusBallUnion, mem_iUnion, exists_prop, Finset.mem_filter, box,
      Fintype.mem_piFinset, Finset.mem_Icc]
    constructor
    · rintro ⟨q, ⟨h1, h2⟩, hball⟩
      refine ⟨q, ⟨fun j ↦ ?_, h1, h2⟩, hball⟩
      rw [← abs_le]
      have hj : ‖q j‖ ≤ (u i : ℝ) := (norm_le_pi_norm q j).trans h2
      rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.cast_natCast] at hj
      exact_mod_cast hj
    · rintro ⟨q, ⟨_, h1, h2⟩, hball⟩
      exact ⟨q, ⟨h1, h2⟩, hball⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun _ _ ↦ Metric.isOpen_ball.measurableSet

private lemma torusMeasure_ball_five_mul_le {m : ℕ} (x : UnitAddTorus (Fin m))
    {r : ℝ} (hr0 : 0 < r) (hr10 : 5 * r < 1 / 2) :
    (torusMeasure m).real (Metric.ball x (5 * r)) ≤
      (5 : ℝ) ^ m * (torusMeasure m).real (Metric.ball x r) := by
  have h5r0 : 0 < 5 * r := by positivity
  have hrhalf : r < 1 / 2 := by linarith
  rw [measureReal_def, measureReal_def,
    torusMeasure_ball x h5r0 hr10, torusMeasure_ball x hr0 hrhalf,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hring : (2 * (5 * r)) ^ m = (5 : ℝ) ^ m * (2 * r) ^ m := by
    rw [show 2 * (5 * r) = 5 * (2 * r) by ring, mul_pow]
  rw [hring]

private lemma torusMeasure_eq_volume (m : ℕ) :
    torusMeasure m = (volume : Measure (UnitAddTorus (Fin m))) := by
  have hvol_eq : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  rw [torusMeasure_def]; simp_rw [← hvol_eq]; rfl

private lemma injOn_torusProjIdx_of_sub_lt_one {m : ℕ} {S : Set (Fin m → ℝ)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ j : Fin m, x j - y j < 1) :
    Set.InjOn (@torusProjIdx (Fin m)) S := by
  intro x hx y hy hxy; ext j
  have hsub : ((x j - y j : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]; exact congr_fun hxy j
  rw [AddCircle.coe_eq_zero_iff] at hsub
  obtain ⟨k, hk⟩ := hsub; rw [zsmul_eq_mul, mul_one] at hk
  have h1 : k < 1 := by exact_mod_cast (by linarith [hS x hx y hy j] : (k : ℝ) < 1)
  have h2 : -1 < k := by exact_mod_cast (by linarith [hS y hy x hx j] : (-1 : ℝ) < (k : ℝ))
  have hk0 : k = 0 := by omega
  subst hk0; simp at hk; linarith

private lemma torusMeasure_dyadicGridCube {m : ℕ} (t : ℕ) (b : Fin m → Fin (2 ^ t)) :
    (torusMeasure m) (torusProj '' dyadicGridCube t b) =
      ENNReal.ofReal (((2 : ℝ)⁻¹ ^ t) ^ m) := by
  have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have hinj_ico : Set.InjOn (@torusProjIdx (Fin m))
      (Set.pi Set.univ (fun _ : Fin m ↦ Set.Ico (0 : ℝ) 1)) :=
    injOn_torusProjIdx_of_sub_lt_one fun x hx y hy j ↦ by
      linarith [(hx j trivial).2, (hy j trivial).1]
  have hcube_eq : dyadicGridCube t b = Set.pi Set.univ (fun j : Fin m ↦
      Set.Ico (((b j : ℕ) : ℝ) / (2 : ℝ) ^ t) ((((b j : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t)) := by
    ext x; simp [dyadicGridCube_def]
  have hcube_meas : MeasurableSet (dyadicGridCube t b) := by
    rw [hcube_eq]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  rw [torusMeasure_eq_volume]
  change (volume : Measure (UnitAddTorus (Fin m))) (torusProjIdx '' dyadicGridCube t b) = _
  rw [volume_torusProjIdx_image_of_injOn hcube_meas
    (hinj_ico.mono (dyadicGridCube_subset_Ico t b)), hcube_eq, Real.volume_pi_Ico]
  have hterm : ∀ j : Fin m, ENNReal.ofReal
      ((((b j : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t - ((b j : ℕ) : ℝ) / (2 : ℝ) ^ t) =
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ t) := fun j ↦ by
    congr 1; push_cast; rw [inv_pow]; field_simp [h2t_pos.ne']; ring
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ t)]

private def dyadicCubeCenter {m : ℕ} (t : ℕ) (b : Fin m → Fin (2 ^ t)) :
    UnitAddTorus (Fin m) :=
  torusProj fun j ↦ (((b j : ℕ) : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ t

private lemma ball_dyadicCubeCenter_subset_dyadicGridCube {m : ℕ} {t : ℕ} (ht : 1 ≤ t)
    (b : Fin m → Fin (2 ^ t)) {r : ℝ} (hr : r < (2 : ℝ)⁻¹ ^ (t + 1)) :
    Metric.ball (dyadicCubeCenter t b) r ⊆ torusProj '' dyadicGridCube t b := by
  intro y hy
  let e := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin m ↦ (0 : ℝ))
  have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have h2t1_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (t + 1) := by positivity
  have h2t1_lt : (2 : ℝ)⁻¹ ^ (t + 1) < 1 / 2 := by
    rw [inv_pow]
    refine (inv_lt_comm₀ (by positivity) (by norm_num)).mpr ?_
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (t + 1) := by
      have : 2 ^ 2 ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    linarith
  have hy_dist : dist y (dyadicCubeCenter t b) < (2 : ℝ)⁻¹ ^ (t + 1) :=
    (Metric.mem_ball.mp hy).trans hr
  rw [dist_pi_lt_iff h2t1_pos] at hy_dist
  have hcoord : ∀ j : Fin m, ∃ δ : ℝ,
      (δ : UnitAddCircle) = y j - dyadicCubeCenter t b j ∧ |δ| < (2 : ℝ)⁻¹ ^ (t + 1) := by
    intro j; have hj := hy_dist j; rw [dist_eq_norm] at hj
    obtain ⟨s₀, hs₀, hs₀_eq⟩ := AddCircle.eq_coe_Ioc (y j - dyadicCubeCenter t b j)
    let δ : ℝ := if s₀ ≤ 1 / 2 then s₀ else s₀ - 1
    have hδ_coe : (δ : UnitAddCircle) = y j - dyadicCubeCenter t b j := by
      dsimp only [δ]; split_ifs with h1
      · exact hs₀_eq
      · rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero, hs₀_eq]
    refine ⟨δ, hδ_coe, ?_⟩
    have hnorm_eq : ‖(δ : UnitAddCircle)‖ = |δ| := by
      rw [UnitAddCircle.norm_eq]
      have hδ_bound : |δ| ≤ 1 / 2 := by
        dsimp only [δ]; split_ifs with h1
        · rw [abs_of_pos hs₀.1]; exact h1
        · rw [abs_of_nonpos (by linarith [hs₀.2])]; linarith [not_le.mp h1]
      have hr0 : round δ = 0 := round_eq_zero_iff.mpr
        ⟨by linarith [abs_le.mp hδ_bound], by
          have := (abs_le.mp hδ_bound).2
          by_cases hhalf : δ = 1 / 2
          · exfalso; rw [hhalf] at hδ_coe
            have hnorm12 : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
              rw [UnitAddCircle.norm_eq]; norm_num
            rw [← hδ_coe, hnorm12] at hj; linarith
          · exact lt_of_le_of_ne this hhalf⟩
      simp [hr0]
    rw [← hnorm_eq, hδ_coe]; exact hj
  choose δ hδ_eq hδ_lt using hcoord
  let z : Fin m → ℝ := fun j ↦ (((b j : ℕ) : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ t + δ j
  refine ⟨z, fun j ↦ ?_, ?_⟩
  · have hhalf_eq : (2 : ℝ)⁻¹ ^ (t + 1) = (1 / 2) * (2 : ℝ)⁻¹ ^ t := by
      rw [pow_succ', inv_pow]; ring
    have hdiv_eq : ((b j : ℕ) : ℝ) / (2 : ℝ) ^ t = ((b j : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ t := by
      rw [div_eq_mul_inv, inv_pow]
    have hdiv1_eq : (((b j : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t =
        (((b j : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ t := by
      push_cast; rw [div_eq_mul_inv, inv_pow]
    obtain ⟨h1, h2⟩ := abs_lt.mp (hδ_lt j)
    dsimp only [z]; rw [hdiv_eq, hdiv1_eq]; constructor <;> linarith
  · ext j
    simp only [torusProj_apply, z, dyadicCubeCenter, AddCircle.coe_add, hδ_eq j, add_sub_cancel]

private lemma dyadicGridCube_subdivide {m : ℕ} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (b₁ : Fin m → Fin (2 ^ t₁)) :
    ∃ F : Finset (Fin m → Fin (2 ^ t₂)),
      (⋃ b₂ ∈ F, torusProj '' dyadicGridCube t₂ b₂) = torusProj '' dyadicGridCube t₁ b₁ ∧
      (F.card : ℝ) * ((2 : ℝ)⁻¹ ^ t₂) ^ m = ((2 : ℝ)⁻¹ ^ t₁) ^ m := by
  classical
  let s' : ℕ := t₂ - t₁
  have hpow_t₂_nat : 2 ^ t₁ * 2 ^ s' = 2 ^ t₂ := by
    dsimp only [s']; rw [← pow_add, Nat.add_sub_of_le hle]
  have hpow_t₂ : (2 : ℝ) ^ t₂ = (2 : ℝ) ^ t₁ * (2 : ℝ) ^ s' := by exact_mod_cast hpow_t₂_nat.symm
  have h2s'_pos : (0 : ℝ) < (2 : ℝ) ^ s' := by positivity
  let F : Finset (Fin m → Fin (2 ^ t₂)) :=
    Fintype.piFinset fun j : Fin m ↦
      Finset.univ.filter fun r : Fin (2 ^ t₂) ↦
        (b₁ j : ℕ) * 2 ^ s' ≤ (r : ℕ) ∧ (r : ℕ) + 1 ≤ ((b₁ j : ℕ) + 1) * 2 ^ s'
  refine ⟨F, subset_antisymm (iUnion₂_subset fun b₂ hb₂ ↦ image_mono fun x hx j ↦ ?_) ?_, ?_⟩
  · have hxj := hx j
    have hbj := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hb₂ j)
    have h1R : ((b₁ j : ℕ) : ℝ) * (2 : ℝ) ^ s' ≤ ((b₂ j : ℕ) : ℝ) := by exact_mod_cast hbj.2.1
    have h2R : (((b₂ j : ℕ) + 1 : ℕ) : ℝ) ≤ (((b₁ j : ℕ) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s' := by
      exact_mod_cast hbj.2.2
    refine ⟨?_, ?_⟩
    · calc ((b₁ j : ℕ) : ℝ) / (2 : ℝ) ^ t₁
          = (((b₁ j : ℕ) : ℝ) * (2 : ℝ) ^ s') / ((2 : ℝ) ^ t₁ * (2 : ℝ) ^ s') :=
            (mul_div_mul_right _ _ h2s'_pos.ne').symm
        _ ≤ ((b₂ j : ℕ) : ℝ) / (2 : ℝ) ^ t₂ := by rw [hpow_t₂]; gcongr
        _ ≤ x j := hxj.1
    · calc x j < (((b₂ j : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t₂ := hxj.2
        _ ≤ ((((b₁ j : ℕ) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s') / ((2 : ℝ) ^ t₁ * (2 : ℝ) ^ s') := by
            rw [← hpow_t₂]; gcongr
        _ = (((b₁ j : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t₁ := mul_div_mul_right _ _ h2s'_pos.ne'
  · rintro _ ⟨x, hx, rfl⟩
    have hx_ico : x ∈ Set.pi Set.univ (fun _ : Fin m ↦ Set.Ico (0 : ℝ) 1) :=
      dyadicGridCube_subset_Ico t₁ b₁ hx
    rw [← iUnion_dyadicGridCube_eq t₂, mem_iUnion] at hx_ico
    obtain ⟨b₂, hxb₂⟩ := hx_ico
    refine mem_iUnion₂.mpr ⟨b₂, Fintype.mem_piFinset.mpr fun j ↦ ?_, x, hxb₂, rfl⟩
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have h1R : (((b₂ j : ℕ) + 1 : ℕ) : ℝ) ≤ ((b₁ j : ℕ) : ℝ) * (2 : ℝ) ^ s' := by
        exact_mod_cast (by omega : (b₂ j : ℕ) + 1 ≤ (b₁ j : ℕ) * 2 ^ s')
      have hlt_x : x j < ((b₁ j : ℕ) : ℝ) / (2 : ℝ) ^ t₁ := by
        calc x j < (((b₂ j : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t₂ := (hxb₂ j).2
          _ ≤ (((b₁ j : ℕ) : ℝ) * (2 : ℝ) ^ s') / ((2 : ℝ) ^ t₁ * (2 : ℝ) ^ s') := by
              rw [← hpow_t₂]; gcongr
          _ = ((b₁ j : ℕ) : ℝ) / (2 : ℝ) ^ t₁ := mul_div_mul_right _ _ h2s'_pos.ne'
      linarith [(hx j).1]
    · by_contra hgt; push Not at hgt
      have h1R : (((b₁ j : ℕ) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s' ≤ ((b₂ j : ℕ) : ℝ) := by
        exact_mod_cast (by omega : ((b₁ j : ℕ) + 1) * 2 ^ s' ≤ (b₂ j : ℕ))
      have hge_x : (((b₁ j : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t₁ ≤ x j := by
        calc (((b₁ j : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t₁
            = ((((b₁ j : ℕ) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s') / ((2 : ℝ) ^ t₁ * (2 : ℝ) ^ s') :=
              (mul_div_mul_right _ _ h2s'_pos.ne').symm
          _ ≤ ((b₂ j : ℕ) : ℝ) / (2 : ℝ) ^ t₂ := by rw [hpow_t₂]; gcongr
          _ ≤ x j := (hxb₂ j).1
      linarith [(hx j).2]
  · have h1d : ∀ j : Fin m,
        (Finset.univ.filter fun r : Fin (2 ^ t₂) ↦
          (b₁ j : ℕ) * 2 ^ s' ≤ (r : ℕ) ∧
            (r : ℕ) + 1 ≤ ((b₁ j : ℕ) + 1) * 2 ^ s').card = 2 ^ s' := by
      intro j
      let emb : Fin (2 ^ s') → Fin (2 ^ t₂) := fun k ↦
        ⟨(b₁ j : ℕ) * 2 ^ s' + (k : ℕ), by
          have hb_lt : (b₁ j : ℕ) + 1 ≤ 2 ^ t₁ := Nat.succ_le_of_lt (b₁ j).isLt
          have hmul : ((b₁ j : ℕ) + 1) * 2 ^ s' ≤ 2 ^ t₁ * 2 ^ s' :=
            Nat.mul_le_mul_right (2 ^ s') hb_lt
          calc (b₁ j : ℕ) * 2 ^ s' + (k : ℕ)
              < (b₁ j : ℕ) * 2 ^ s' + 2 ^ s' := Nat.add_lt_add_left k.isLt _
            _ = ((b₁ j : ℕ) + 1) * 2 ^ s' := by ring
            _ ≤ 2 ^ t₁ * 2 ^ s' := hmul
            _ = 2 ^ t₂ := hpow_t₂_nat⟩
      have hemb_inj : Function.Injective emb := fun k₁ k₂ h ↦
        Fin.ext (Nat.add_left_cancel (congr_arg Fin.val h))
      have himg_eq : Finset.univ.image emb =
          Finset.univ.filter fun r : Fin (2 ^ t₂) ↦
            (b₁ j : ℕ) * 2 ^ s' ≤ (r : ℕ) ∧ (r : ℕ) + 1 ≤ ((b₁ j : ℕ) + 1) * 2 ^ s' := by
        ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨k, rfl⟩; dsimp only [emb]
          have hk_le : (k : ℕ) + 1 ≤ 2 ^ s' := Nat.succ_le_of_lt k.isLt
          refine ⟨Nat.le_add_right _ _, ?_⟩
          calc (b₁ j : ℕ) * 2 ^ s' + (k : ℕ) + 1
              ≤ (b₁ j : ℕ) * 2 ^ s' + 2 ^ s' := by linarith
            _ = ((b₁ j : ℕ) + 1) * 2 ^ s' := by ring
        · rintro ⟨h1, h2⟩
          refine ⟨⟨(r : ℕ) - (b₁ j : ℕ) * 2 ^ s', ?_⟩, Fin.ext (by dsimp [emb]; omega)⟩
          have hsub_lt : (r : ℕ) - (b₁ j : ℕ) * 2 ^ s' + 1 ≤ 2 ^ s' := by
            have : (r : ℕ) + 1 ≤ (b₁ j : ℕ) * 2 ^ s' + 2 ^ s' := by linarith
            omega
          omega
      rw [← himg_eq, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
    have hcard_nat : F.card = (2 ^ s') ^ m := by
      dsimp only [F]; rw [Fintype.card_piFinset]; simp_rw [h1d]; simp
    rw [hcard_nat, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    congr 1; dsimp only [s']
    have hpow_r : (2 : ℝ) ^ t₂ = (2 : ℝ) ^ (t₂ - t₁) * (2 : ℝ) ^ t₁ := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [inv_pow, hpow_r, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, inv_pow]

private lemma single_step_cube_covering {m n : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) {ψ ρ : ℝ → ℝ}
    (hψ : IsNonnegDecreasingWeight ψ) {l u : ℕ → ℕ} {κ : ℝ}
    {i : ℕ} (hψ_pos : 0 < ψ (u i)) (hψ_le_ρ : ψ (u i) ≤ ρ (u i))
    {t : ℕ} (ht : 1 ≤ t) (b : Fin m → Fin (2 ^ t))
    (hρ_small : ρ (u i) < (2 : ℝ)⁻¹ ^ (t + 4))
    (hub_cube :
      κ * (torusMeasure m).real (Metric.ball (dyadicCubeCenter t b) ((2 : ℝ)⁻¹ ^ (t + 2))) ≤
        (torusMeasure m).real
          (Metric.ball (dyadicCubeCenter t b) ((2 : ℝ)⁻¹ ^ (t + 2)) ∩
            dyadicAnnulusUbiquityUnion A ρ l u i)) :
    ∃ (T : ℕ) (G : Finset (Fin m → Fin (2 ^ T))),
      t + 1 ≤ T ∧
      (torusProj '' dyadicGridCube t b \ dyadicAnnulusBallUnion A ψ l u i ⊆
        ⋃ b' ∈ G, torusProj '' dyadicGridCube T b') ∧
      ((G.card : ℝ) * ((2 : ℝ)⁻¹ ^ T) ^ m ≤
        (1 - min (1 / 2) (κ * (40 : ℝ)⁻¹ ^ m * (ψ (u i) / ρ (u i)) ^ m)) *
          ((2 : ℝ)⁻¹ ^ t) ^ m) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have h2t2_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (t + 2) := by positivity
  have h2t2_lt : (2 : ℝ)⁻¹ ^ (t + 2) < 1 / 2 := by
    rw [inv_pow]
    refine (inv_lt_comm₀ (by positivity) (by norm_num)).mpr ?_
    have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ (t + 2) := by
      have : 2 ^ 3 ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    linarith
  let c := dyadicCubeCenter t b
  let Bin : Set (UnitAddTorus (Fin m)) := Metric.ball c ((2 : ℝ)⁻¹ ^ (t + 2))
  let annFin : Finset (Fin n → ℤ) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-((u i : ℕ) : ℤ)) ((u i : ℕ) : ℤ)).filter
      (fun q ↦ (l i : ℝ) < ‖q‖ ∧ ‖q‖ ≤ (u i : ℝ) ∧
        (Metric.ball (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) (ρ (u i)) ∩ Bin).Nonempty)
  let xq : (Fin n → ℤ) → UnitAddTorus (Fin m) := fun q ↦
    torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))
  have hcov_bin : Bin ∩ dyadicAnnulusUbiquityUnion A ρ l u i ⊆
      ⋃ q ∈ annFin, Metric.ball (xq q) (ρ (u i)) := by
    intro y ⟨hyBin, hyUb⟩
    rw [mem_dyadicAnnulusUbiquityUnion_iff] at hyUb
    obtain ⟨q, ⟨hql, hqu⟩, hdist⟩ := hyUb
    refine mem_iUnion₂.mpr ⟨q, ?_, by rwa [Metric.mem_ball, dist_comm]⟩
    simp only [annFin, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun j ↦ ?_, hql, hqu, ⟨y, by rwa [Metric.mem_ball, dist_comm], hyBin⟩⟩
    rw [← abs_le]
    have hj : ‖q j‖ ≤ (u i : ℝ) := (norm_le_pi_norm q j).trans hqu
    rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.cast_natCast] at hj
    exact_mod_cast hj
  have hρ_pos : 0 < ρ (u i) := hψ_pos.trans_le hψ_le_ρ
  have hρ_le_one : ρ (u i) ≤ 1 :=
    hρ_small.le.trans (pow_le_one₀ (by positivity) (by norm_num))
  obtain ⟨F_vit, hF_sub, hF_disj, hF_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball
      annFin xq (fun _ ↦ ρ (u i)) 1 (fun _ _ ↦ hρ_le_one) 5 (by norm_num)
  let F_fin : Finset (Fin n → ℤ) := annFin.filter (· ∈ F_vit)
  have hF_fin_coe : (F_fin : Set (Fin n → ℤ)) = F_vit := by
    ext q; simp only [F_fin, Finset.coe_filter, mem_ofPred_eq, and_iff_right_iff_imp]
    exact fun hq ↦ hF_sub hq
  have h5ρ_lt : 5 * ρ (u i) < 1 / 2 := by
    have hle : (2 : ℝ)⁻¹ ^ (t + 4) ≤ (2 : ℝ)⁻¹ ^ 5 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have h25 : (2 : ℝ)⁻¹ ^ 5 = (1 / 32 : ℝ) := by norm_num
    linarith
  have hvit_sum :
      κ * (torusMeasure m).real Bin ≤
        (5 : ℝ) ^ m * ∑ q ∈ F_fin, (torusMeasure m).real (Metric.ball (xq q) (ρ (u i))) := by
    have hsub_vit : Bin ∩ dyadicAnnulusUbiquityUnion A ρ l u i ⊆
        ⋃ q ∈ F_fin, Metric.ball (xq q) (5 * ρ (u i)) := by
      intro y hy
      obtain ⟨q, hq_ann, hq_ball⟩ := mem_iUnion₂.mp (hcov_bin hy)
      obtain ⟨q', hq'_vit, hq'_cov⟩ := hF_cov q hq_ann
      have hq'_fin : q' ∈ F_fin := by rw [← Finset.mem_coe, hF_fin_coe]; exact hq'_vit
      exact mem_iUnion₂.mpr ⟨q', hq'_fin, hq'_cov hq_ball⟩
    have hm1 : (torusMeasure m) (Bin ∩ dyadicAnnulusUbiquityUnion A ρ l u i) ≤
        ∑ q ∈ F_fin, (torusMeasure m) (Metric.ball (xq q) (5 * ρ (u i))) :=
      (measure_mono hsub_vit).trans (measure_biUnion_finset_le F_fin _)
    have hm1_real : (torusMeasure m).real (Bin ∩ dyadicAnnulusUbiquityUnion A ρ l u i) ≤
        ∑ q ∈ F_fin, (torusMeasure m).real (Metric.ball (xq q) (5 * ρ (u i))) := by
      simp_rw [measureReal_def]
      rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) hm1
    calc κ * (torusMeasure m).real Bin
        ≤ (torusMeasure m).real (Bin ∩ dyadicAnnulusUbiquityUnion A ρ l u i) := hub_cube
      _ ≤ ∑ q ∈ F_fin, (torusMeasure m).real (Metric.ball (xq q) (5 * ρ (u i))) := hm1_real
      _ ≤ ∑ q ∈ F_fin, (5 : ℝ) ^ m * (torusMeasure m).real (Metric.ball (xq q) (ρ (u i))) :=
          Finset.sum_le_sum fun q _ ↦ torusMeasure_ball_five_mul_le (xq q) hρ_pos h5ρ_lt
      _ = (5 : ℝ) ^ m * ∑ q ∈ F_fin, (torusMeasure m).real (Metric.ball (xq q) (ρ (u i))) := by
          rw [Finset.mul_sum]
  obtain ⟨s_step, hs_step⟩ := pow_unbounded_of_one_lt (8 / ψ (u i)) one_lt_two
  let s : ℕ := s_step + 1
  let T : ℕ := t + s
  have h2T_pos : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
  have h2T_lt : (2 : ℝ)⁻¹ ^ T < ψ (u i) / 4 := by
    rw [inv_pow]
    refine (inv_lt_comm₀ h2T_pos (by positivity)).mpr ?_
    have hdiv : (ψ (u i) / 4)⁻¹ = 4 / ψ (u i) := inv_div _ _
    have hpow_ge : (2 : ℝ) ^ s_step ≤ (2 : ℝ) ^ T :=
      pow_le_pow_right₀ one_le_two (by omega)
    have h4_lt : 4 / ψ (u i) < 8 / ψ (u i) := div_lt_div_of_pos_right (by norm_num) hψ_pos
    linarith
  obtain ⟨fineSet, hfine_union, hfine_card⟩ := dyadicGridCube_subdivide (by omega : t ≤ T) b
  let hitSet : Finset (Fin m → Fin (2 ^ T)) :=
    fineSet.filter fun b' ↦
      torusProj '' dyadicGridCube T b' ⊆ dyadicAnnulusBallUnion A ψ l u i
  let G : Finset (Fin m → Fin (2 ^ T)) := fineSet \ hitSet
  have hdist_center : ∀ b' : Fin m → Fin (2 ^ T), ∀ y ∈ torusProj '' dyadicGridCube T b',
      dist (dyadicCubeCenter T b') y ≤ (2 : ℝ)⁻¹ ^ (T + 1) := by
    rintro b' _ ⟨z, hz, rfl⟩
    dsimp only [dyadicCubeCenter]
    rw [dist_torusProj_eq]
    refine (distIntVec_sub_le _ z).trans ?_
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j; have hzj := hz j
    have hdiv_eq : ((b' j : ℕ) : ℝ) / (2 : ℝ) ^ T = ((b' j : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ T := by
      rw [div_eq_mul_inv, inv_pow]
    have hdiv1_eq : (((b' j : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ T =
        (((b' j : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ T := by
      push_cast; rw [div_eq_mul_inv, inv_pow]
    have hhalf_eq : (2 : ℝ)⁻¹ ^ (T + 1) = (1 / 2) * (2 : ℝ)⁻¹ ^ T := by
      rw [pow_succ', inv_pow]; ring
    rw [hdiv_eq, hdiv1_eq] at hzj
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le, hhalf_eq]
    constructor <;> linarith [hzj.1, hzj.2]
  have hG_sub :
      torusProj '' dyadicGridCube t b \ dyadicAnnulusBallUnion A ψ l u i ⊆
        ⋃ b' ∈ G, torusProj '' dyadicGridCube T b' := by
    intro y ⟨hy_cube, hy_nann⟩
    rw [← hfine_union, mem_iUnion₂] at hy_cube
    obtain ⟨b', hb'_fine, hy_b'⟩ := hy_cube
    refine mem_iUnion₂.mpr ⟨b', Finset.mem_sdiff.mpr ⟨hb'_fine, fun hb'_hit ↦ hy_nann ?_⟩, hy_b'⟩
    exact (Finset.mem_filter.mp hb'_hit).2 hy_b'
  have hhit_cov :
      (⋃ q ∈ F_fin, Metric.ball (xq q) (ψ (u i) / 4)) ⊆
        ⋃ b' ∈ hitSet, torusProj '' dyadicGridCube T b' := by
    intro y hy
    obtain ⟨q, hq_fin, hy_q⟩ := mem_iUnion₂.mp hy
    have hq_vit : q ∈ F_vit := (Finset.mem_filter.mp hq_fin).2
    have hq_ann := hF_sub hq_vit
    simp only [annFin, Finset.mem_coe, Finset.mem_filter] at hq_ann
    obtain ⟨_, hql, hqu, z, hz_q, hz_Bin⟩ := hq_ann
    have hy_in_cube : y ∈ torusProj '' dyadicGridCube t b := by
      refine ball_dyadicCubeCenter_subset_dyadicGridCube ht b
        (r := (2 : ℝ)⁻¹ ^ (t + 2) + ρ (u i) + ρ (u i) + ψ (u i) / 4) ?_ ?_
      · have hhalf : (2 : ℝ)⁻¹ ^ (t + 1) = 2 * (2 : ℝ)⁻¹ ^ (t + 2) := by
          rw [pow_succ']; ring
        have hquarter : (2 : ℝ)⁻¹ ^ (t + 2) = 4 * (2 : ℝ)⁻¹ ^ (t + 4) := by
          rw [show t + 4 = (t + 2) + 2 by omega, pow_add]; norm_num; ring
        linarith
      · rw [Metric.mem_ball]
        have hd1 : dist z c < (2 : ℝ)⁻¹ ^ (t + 2) := Metric.mem_ball.mp hz_Bin
        have hd2 : dist (xq q) z < ρ (u i) := by rw [dist_comm]; exact Metric.mem_ball.mp hz_q
        have hd3 : dist y (xq q) < ψ (u i) / 4 := Metric.mem_ball.mp hy_q
        calc dist y c ≤ dist y (xq q) + dist (xq q) c := dist_triangle _ _ _
          _ ≤ dist y (xq q) + (dist (xq q) z + dist z c) := add_le_add_right (dist_triangle _ _ _) _
          _ < ψ (u i) / 4 + (ρ (u i) + (2 : ℝ)⁻¹ ^ (t + 2)) := by linarith
          _ = (2 : ℝ)⁻¹ ^ (t + 2) + ρ (u i) + ρ (u i) + ψ (u i) / 4 - ρ (u i) := by ring
          _ ≤ (2 : ℝ)⁻¹ ^ (t + 2) + ρ (u i) + ρ (u i) + ψ (u i) / 4 := by linarith
    rw [← hfine_union, mem_iUnion₂] at hy_in_cube
    obtain ⟨b', hb'_fine, hy_b'⟩ := hy_in_cube
    refine mem_iUnion₂.mpr ⟨b', ?_, hy_b'⟩
    rw [Finset.mem_filter]
    refine ⟨hb'_fine, fun w hw ↦ ?_⟩
    rw [mem_dyadicAnnulusBallUnion_iff]
    refine ⟨q, ⟨hql, hqu⟩, ?_⟩
    have hq_pos : 0 < ‖q‖ := (Nat.cast_nonneg (l i)).trans_lt hql
    have hu_pos : 0 < (u i : ℝ) := hq_pos.trans_le hqu
    have hψ_le : ψ (u i) ≤ ψ ‖q‖ := hψ.1 hq_pos hu_pos hqu
    have hd_q : dist (xq q) y < ψ (u i) / 4 := by rw [dist_comm]; exact Metric.mem_ball.mp hy_q
    have hhalf_T : 2 * (2 : ℝ)⁻¹ ^ (T + 1) = (2 : ℝ)⁻¹ ^ T := by
      rw [pow_succ', inv_pow]; ring
    calc dist (xq q) w
        ≤ dist (xq q) y + dist y w := dist_triangle _ _ _
      _ ≤ dist (xq q) y + (dist y (dyadicCubeCenter T b') + dist (dyadicCubeCenter T b') w) :=
          add_le_add_right (dist_triangle _ _ _) _
      _ < ψ (u i) / 4 + ((2 : ℝ)⁻¹ ^ (T + 1) + (2 : ℝ)⁻¹ ^ (T + 1)) := by
          have hd_y : dist y (dyadicCubeCenter T b') ≤ (2 : ℝ)⁻¹ ^ (T + 1) := by
            rw [dist_comm]; exact hdist_center b' y hy_b'
          have hd_w : dist (dyadicCubeCenter T b') w ≤ (2 : ℝ)⁻¹ ^ (T + 1) := hdist_center b' w hw
          linarith
      _ = ψ (u i) / 4 + (2 : ℝ)⁻¹ ^ T := by linarith
      _ < ψ (u i) / 4 + ψ (u i) / 4 := by linarith
      _ ≤ ψ ‖q‖ := by linarith
  have hvit_disj_small : (F_fin : Set (Fin n → ℤ)).PairwiseDisjoint
      (fun q ↦ Metric.ball (xq q) (ψ (u i) / 4)) := by
    rw [hF_fin_coe]
    intro q₁ hq₁ q₂ hq₂ hne
    exact (hF_disj hq₁ hq₂ hne).mono (Metric.ball_subset_ball (by linarith))
      (Metric.ball_subset_ball (by linarith))
  have hψ4_lt : ψ (u i) / 4 < 1 / 2 := by linarith
  have hhit_lb :
      κ * (40 : ℝ)⁻¹ ^ m * (ψ (u i) / ρ (u i)) ^ m * ((2 : ℝ)⁻¹ ^ t) ^ m ≤
        (hitSet.card : ℝ) * ((2 : ℝ)⁻¹ ^ T) ^ m := by
    have hm_sub : (torusMeasure m) (⋃ q ∈ F_fin, Metric.ball (xq q) (ψ (u i) / 4)) ≤
        ∑ b' ∈ hitSet, (torusMeasure m) (torusProj '' dyadicGridCube T b') :=
      (measure_mono hhit_cov).trans (measure_biUnion_finset_le hitSet _)
    rw [measure_biUnion_finset hvit_disj_small (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
      at hm_sub
    have hm_real : ∑ q ∈ F_fin, (torusMeasure m).real (Metric.ball (xq q) (ψ (u i) / 4)) ≤
        (hitSet.card : ℝ) * ((2 : ℝ)⁻¹ ^ T) ^ m := by
      have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) hm_sub
      rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)] at h1
      simp_rw [measureReal_def]
      simp_rw [torusMeasure_dyadicGridCube,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ ((2 : ℝ)⁻¹ ^ T) ^ m)] at h1
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      exact h1
    have hBin_vol : (torusMeasure m).real Bin = ((2 : ℝ)⁻¹ ^ (t + 1)) ^ m := by
      rw [measureReal_def, torusMeasure_ball c h2t2_pos h2t2_lt,
        ENNReal.toReal_ofReal (by positivity)]
      congr 1; rw [show t + 2 = (t + 1) + 1 by omega, pow_succ', inv_pow]; ring
    have hball_ratio : ∀ q ∈ F_fin,
        (torusMeasure m).real (Metric.ball (xq q) (ψ (u i) / 4)) =
          (4 : ℝ)⁻¹ ^ m * (ψ (u i) / ρ (u i)) ^ m *
            (torusMeasure m).real (Metric.ball (xq q) (ρ (u i))) := fun q _ ↦ by
      rw [measureReal_def, measureReal_def,
        torusMeasure_ball (xq q) (by positivity) hψ4_lt,
        torusMeasure_ball (xq q) hρ_pos (by linarith : ρ (u i) < 1 / 2),
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
        ← mul_pow, ← mul_pow]
      congr 1; field_simp [hρ_pos.ne']
    have hsum_ratio :
        ∑ q ∈ F_fin, (torusMeasure m).real (Metric.ball (xq q) (ψ (u i) / 4)) =
          (4 : ℝ)⁻¹ ^ m * (ψ (u i) / ρ (u i)) ^ m *
            ∑ q ∈ F_fin, (torusMeasure m).real (Metric.ball (xq q) (ρ (u i))) := by
      rw [Finset.sum_congr rfl hball_ratio, ← Finset.mul_sum]
    have hvit_step :
        (5 : ℝ)⁻¹ ^ m * (κ * ((2 : ℝ)⁻¹ ^ (t + 1)) ^ m) ≤
          ∑ q ∈ F_fin, (torusMeasure m).real (Metric.ball (xq q) (ρ (u i))) := by
      rw [← hBin_vol, inv_pow, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (5 : ℝ) ^ m)]
      exact hvit_sum
    have h2t1_eq : ((2 : ℝ)⁻¹ ^ (t + 1)) ^ m = (2 : ℝ)⁻¹ ^ m * ((2 : ℝ)⁻¹ ^ t) ^ m := by
      rw [pow_succ', mul_pow]
    calc κ * (40 : ℝ)⁻¹ ^ m * (ψ (u i) / ρ (u i)) ^ m * ((2 : ℝ)⁻¹ ^ t) ^ m
        = (4 : ℝ)⁻¹ ^ m * (ψ (u i) / ρ (u i)) ^ m *
            ((5 : ℝ)⁻¹ ^ m * (κ * ((2 : ℝ)⁻¹ ^ m * ((2 : ℝ)⁻¹ ^ t) ^ m))) := by
            have h40 : (40 : ℝ)⁻¹ ^ m = ((4 : ℝ)⁻¹ * (5 : ℝ)⁻¹ * (2 : ℝ)⁻¹) ^ m := by
              congr 1; norm_num
            rw [h40, mul_pow, mul_pow]; ring
      _ ≤ (4 : ℝ)⁻¹ ^ m * (ψ (u i) / ρ (u i)) ^ m *
            ∑ q ∈ F_fin, (torusMeasure m).real (Metric.ball (xq q) (ρ (u i))) :=
            mul_le_mul_of_nonneg_left (h2t1_eq ▸ hvit_step) (by positivity)
      _ = ∑ q ∈ F_fin, (torusMeasure m).real (Metric.ball (xq q) (ψ (u i) / 4)) :=
            hsum_ratio.symm
      _ ≤ (hitSet.card : ℝ) * ((2 : ℝ)⁻¹ ^ T) ^ m := hm_real
  have hG_card_R : (G.card : ℝ) + (hitSet.card : ℝ) = (fineSet.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have htot_vol :
      (G.card : ℝ) * ((2 : ℝ)⁻¹ ^ T) ^ m + (hitSet.card : ℝ) * ((2 : ℝ)⁻¹ ^ T) ^ m =
        ((2 : ℝ)⁻¹ ^ t) ^ m := by
    rw [← add_mul, hG_card_R, hfine_card]
  refine ⟨T, G, by omega, hG_sub, ?_⟩
  have hmin_le : min (1 / 2) (κ * (40 : ℝ)⁻¹ ^ m * (ψ (u i) / ρ (u i)) ^ m) ≤
      κ * (40 : ℝ)⁻¹ ^ m * (ψ (u i) / ρ (u i)) ^ m := min_le_right _ _
  have h1 : (hitSet.card : ℝ) * ((2 : ℝ)⁻¹ ^ T) ^ m ≥
      min (1 / 2) (κ * (40 : ℝ)⁻¹ ^ m * (ψ (u i) / ρ (u i)) ^ m) * ((2 : ℝ)⁻¹ ^ t) ^ m :=
    (mul_le_mul_of_nonneg_right hmin_le (by positivity)).trans hhit_lb
  nlinarith

private lemma measurableSet_dyadicGridCube_img {m : ℕ} (t : ℕ) (b : Fin m → Fin (2 ^ t)) :
    MeasurableSet (torusProj '' dyadicGridCube t b) := by
  let subCube : ℕ → Set (Fin m → ℝ) := fun k ↦
    Set.pi Set.univ fun j : Fin m ↦ Set.Icc (((b j : ℕ) : ℝ) / (2 : ℝ) ^ t)
      ((((b j : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t - 1 / ((k : ℝ) + 1))
  have hcube_union : dyadicGridCube t b = ⋃ k : ℕ, subCube k := by
    ext x
    simp only [dyadicGridCube_def, subCube, mem_ofPred_eq, mem_iUnion, mem_univ_pi, mem_Icc]
    refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ j ↦ ⟨(hk j).1, by
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith [(hk j).2]⟩⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact ⟨0, fun j ↦ j.elim0⟩
    · have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
      let gap := Finset.univ.inf' Finset.univ_nonempty fun j : Fin m ↦
        (((b j : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t - x j
      have hgap_pos : 0 < gap := (Finset.lt_inf'_iff _).mpr fun j _ ↦ sub_pos.mpr (hx j).2
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / gap)
      refine ⟨k, fun j ↦ ⟨(hx j).1, ?_⟩⟩
      have hgj : gap ≤ (((b j : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t - x j :=
        Finset.inf'_le _ (Finset.mem_univ j)
      have h1 : 1 / ((k : ℝ) + 1) ≤ gap := by
        rw [div_le_iff₀ (by positivity)]
        have hk1 : 1 < gap * ((k : ℝ) + 1) := by have := (div_lt_iff₀ hgap_pos).mp hk; nlinarith
        nlinarith [show (0 : ℝ) < (k : ℝ) + 1 by positivity]
      linarith
  rw [hcube_union, image_iUnion]
  exact MeasurableSet.iUnion fun k ↦
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image continuous_torusProjIdx |>.measurableSet

theorem torusMeasure_limsup_dyadicAnnulusBallUnion_eq_one_of_limSup_pos {m n : ℕ}
    (hm : 1 ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) {ψ ρ : ℝ → ℝ}
    (hψ : IsNonnegDecreasingWeight ψ) {l u : ℕ → ℕ}
    (hub : IsLocallyUbiquitous A ρ l u) (hreg : IsURegular ρ u)
    (hlim : ∃ c > 0, ∃ᶠ i in atTop, c ≤ (ψ (u i) / ρ (u i)) ^ m) :
    torusMeasure m (Filter.limsup (dyadicAnnulusBallUnion A ψ l u) atTop) = 1 := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨hρ_tend, hlu, hl_tend, κ, hκ, hball_ub⟩ := hub
  obtain ⟨_, _, _, I_reg, hρ_reg⟩ := hreg
  obtain ⟨c_ratio, hc_ratio, hfreq_ratio⟩ := hlim
  have hρu_tend : Tendsto (fun i ↦ ρ (u i)) atTop (𝓝 0) :=
    hρ_tend.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun i ↦ (hlu i).le) hl_tend))
  have hu_pos : ∀ i, 0 < (u i : ℝ) := fun i ↦ by
    have : 0 < u i := lt_of_le_of_lt (Nat.zero_le (l i)) (hlu i)
    exact Nat.cast_pos.mpr this
  let E_tail : ℕ → Set (UnitAddTorus (Fin m)) := fun M ↦
    ⋃ i ≥ M, dyadicAnnulusBallUnion A ψ l u i
  have hE_tail_meas : ∀ M : ℕ, MeasurableSet (E_tail M) := fun M ↦
    MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_dyadicAnnulusBallUnion A ψ l u i
  have hE_tail_one : ∀ M : ℕ, torusMeasure m (E_tail M) = 1 := by
    intro M
    by_cases hfreq_ge : ∃ᶠ i in atTop, ρ (u i) ≤ ψ (u i)
    · refine measure_eq_one_of_forall_pos_density_measureReal (by simp)
        (isLocallyDoublingOn_torusMeasure m) (hE_tail_meas M).nullMeasurableSet hκ
        fun x₀ _ ↦ ⟨1 / 4, by norm_num, fun r₀ hr₀ _ ↦ ?_⟩
      obtain ⟨i₀, hi₀⟩ := hball_ub x₀ hr₀
      obtain ⟨i, hi_le, hi_all⟩ := (hfreq_ge.and_eventually
        ((eventually_ge_atTop (max M i₀)).and (eventually_ge_atTop I_reg))).exists
      have hsub_ann : dyadicAnnulusUbiquityUnion A ρ l u i ⊆ E_tail M := by
        intro y hy
        rw [mem_dyadicAnnulusUbiquityUnion_iff] at hy
        obtain ⟨q, ⟨hql, hqu⟩, hdist⟩ := hy
        have hq_pos : 0 < ‖q‖ := (Nat.cast_nonneg (l i)).trans_lt hql
        refine mem_iUnion₂.mpr ⟨i, le_trans (le_max_left _ _) hi_all.1, ?_⟩
        rw [mem_dyadicAnnulusBallUnion_iff]
        exact ⟨q, ⟨hql, hqu⟩, hdist.trans_le (hi_le.trans (hψ.1 hq_pos (hu_pos i) hqu))⟩
      calc κ * (torusMeasure m).real (Metric.ball x₀ r₀)
          ≤ (torusMeasure m).real (Metric.ball x₀ r₀ ∩ dyadicAnnulusUbiquityUnion A ρ l u i) :=
            hi₀ i (le_trans (le_max_right _ _) hi_all.1)
        _ ≤ (torusMeasure m).real (E_tail M ∩ Metric.ball x₀ r₀) := by
            rw [inter_comm]
            exact measureReal_mono (inter_subset_inter_left _ hsub_ann)
    · rw [not_frequently] at hfreq_ge
      obtain ⟨I_lt, hI_lt⟩ := eventually_atTop.mp hfreq_ge
      let θ : ℝ := 1 - min (1 / 2) (κ * (40 : ℝ)⁻¹ ^ m * c_ratio)
      have hc₀_pos : 0 < min (1 / 2) (κ * (40 : ℝ)⁻¹ ^ m * c_ratio) :=
        lt_min (by norm_num) (by positivity)
      have hmin_half : min (1 / 2) (κ * (40 : ℝ)⁻¹ ^ m * c_ratio) ≤ 1 / 2 := min_le_left _ _
      have hθ_nn : 0 ≤ θ := by dsimp only [θ]; linarith
      have hθ_lt_one : θ < 1 := by dsimp only [θ]; linarith
      refine measure_eq_one_of_forall_pos_density_measureReal (by simp)
        (isLocallyDoublingOn_torusMeasure m) (hE_tail_meas M).nullMeasurableSet
        (by positivity : 0 < (32 : ℝ)⁻¹ ^ m) fun x₀ _ ↦ ⟨1 / 4, by norm_num, fun r₀ hr₀ hr₀4 ↦ ?_⟩
      let hex_t : ∃ k : ℕ, 4 / r₀ < (2 : ℝ) ^ k := pow_unbounded_of_one_lt (4 / r₀) one_lt_two
      let t_init : ℕ := Nat.find hex_t + 1
      have ht_init_gt : 4 / r₀ < (2 : ℝ) ^ (Nat.find hex_t) := Nat.find_spec hex_t
      have ht_init_pos : 1 ≤ t_init := Nat.le_add_left 1 _
      have h2t_init_lt : (2 : ℝ)⁻¹ ^ t_init < r₀ / 4 := by
        rw [inv_pow]
        refine (inv_lt_comm₀ (by positivity) (by positivity)).mpr ?_
        have hdiv : (r₀ / 4)⁻¹ = 4 / r₀ := inv_div _ _
        have hpow : (2 : ℝ) ^ (Nat.find hex_t) ≤ (2 : ℝ) ^ t_init :=
          pow_le_pow_right₀ one_le_two (by omega)
        linarith
      have h2t_init_ge : r₀ / 16 ≤ (2 : ℝ)⁻¹ ^ t_init := by
        rw [inv_pow]
        refine (le_inv_comm₀ (by positivity) (by positivity)).mpr ?_
        have hdiv : (r₀ / 16)⁻¹ = 16 / r₀ := inv_div _ _
        have h16 : 16 / r₀ = 4 * (4 / r₀) := by ring
        rcases Nat.eq_zero_or_pos (Nat.find hex_t) with h0 | hpos
        · dsimp only [t_init]; rw [h0]; norm_num
          have h1 : 1 < 4 / r₀ := (one_lt_div hr₀).mpr (by linarith)
          rw [h16]; linarith
        · have hnot : ¬(4 / r₀ < (2 : ℝ) ^ (Nat.find hex_t - 1)) :=
            Nat.find_min hex_t (Nat.sub_lt hpos zero_lt_one)
          push Not at hnot
          have hpow : (2 : ℝ) ^ t_init = 4 * (2 : ℝ) ^ (Nat.find hex_t - 1) := by
            have hidx : t_init = (Nat.find hex_t - 1) + 2 := by omega
            rw [hidx, pow_add]; norm_num; ring
          rw [hdiv, hpow, h16]; linarith
      let e0 := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin m ↦ (0 : ℝ))
      let y₀ : Fin m → ℝ := fun j ↦ if (e0 x₀).1 j = 1 then 0 else (e0 x₀).1 j
      have hy₀_ico : y₀ ∈ Set.pi Set.univ (fun _ : Fin m ↦ Set.Ico (0 : ℝ) 1) := by
        intro j _; have hj := (e0 x₀).2 j; simp only [zero_add, Set.mem_Ioc] at hj; dsimp only [y₀]
        split_ifs with h1
        · exact ⟨le_rfl, zero_lt_one⟩
        · exact ⟨hj.1.le, lt_of_le_of_ne hj.2 h1⟩
      have hy₀_proj : torusProj y₀ = x₀ := by
        ext j; have hk' : (((e0 x₀).1 j : ℝ) : UnitAddCircle) = x₀ j :=
          congr_fun (e0.symm_apply_apply x₀) j
        simp only [torusProj_apply, y₀]
        split_ifs with h1
        · rw [← hk', h1, AddCircle.coe_period, AddCircle.coe_zero]
        · exact hk'
      rw [← iUnion_dyadicGridCube_eq t_init, mem_iUnion] at hy₀_ico
      obtain ⟨b₀, hb₀_mem⟩ := hy₀_ico
      let Q₀ : Set (UnitAddTorus (Fin m)) := torusProj '' dyadicGridCube t_init b₀
      have hQ₀_sub_ball : Q₀ ⊆ Metric.ball x₀ r₀ := by
        rintro _ ⟨z, hz, rfl⟩
        rw [Metric.mem_ball, ← hy₀_proj, dist_torusProj_eq]
        refine (distIntVec_sub_le z y₀).trans_lt ?_
        rw [pi_norm_lt_iff hr₀]; intro j
        have hzj := hz j; have hyj := hb₀_mem j
        have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t_init := by positivity
        have hwidth : (((b₀ j : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t_init -
            ((b₀ j : ℕ) : ℝ) / (2 : ℝ) ^ t_init = (2 : ℝ)⁻¹ ^ t_init := by
          push_cast; rw [inv_pow]; field_simp [h2t_pos.ne']; ring
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [hzj.1, hzj.2, hyj.1, hyj.2]
      have hstep_K : ∀ K : ℕ,
          ∃ (T : ℕ) (G : Finset (Fin m → Fin (2 ^ T))),
            t_init ≤ T ∧
            (Q₀ \ E_tail M ⊆ ⋃ b ∈ G, torusProj '' dyadicGridCube T b) ∧
            ((G.card : ℝ) * ((2 : ℝ)⁻¹ ^ T) ^ m ≤ θ ^ K * ((2 : ℝ)⁻¹ ^ t_init) ^ m) := by
        intro K
        induction K with
        | zero =>
          refine ⟨t_init, {b₀}, le_rfl, fun y hy ↦ ?_, by simp⟩
          exact mem_iUnion₂.mpr ⟨b₀, Finset.mem_singleton_self b₀, hy.1⟩
        | succ K ih =>
          obtain ⟨t, G, ht_ge, hG_cov, hG_vol⟩ := ih
          have hstep_b : ∀ b ∈ G, ∃ (T_b : ℕ) (G_b : Finset (Fin m → Fin (2 ^ T_b))),
              t + 1 ≤ T_b ∧
              (torusProj '' dyadicGridCube t b \ E_tail M ⊆
                ⋃ b' ∈ G_b, torusProj '' dyadicGridCube T_b b') ∧
              ((G_b.card : ℝ) * ((2 : ℝ)⁻¹ ^ T_b) ^ m ≤ θ * ((2 : ℝ)⁻¹ ^ t) ^ m) := by
            intro b _
            obtain ⟨i_ub, hi_ub⟩ := hball_ub (dyadicCubeCenter t b)
              (by positivity : 0 < (2 : ℝ)⁻¹ ^ (t + 2))
            obtain ⟨i_rho, hi_rho⟩ := eventually_atTop.mp
              (hρu_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (t + 4))))
            obtain ⟨i, hi_c, hi_ge⟩ := (hfreq_ratio.and_eventually
              (eventually_ge_atTop (max M (max I_lt (max I_reg (max i_ub i_rho)))))).exists
            have hi_M : M ≤ i := le_trans (le_max_left _ _) hi_ge
            have hi_Ilt : I_lt ≤ i := le_trans (le_max_left _ _)
              (le_trans (le_max_right _ _) hi_ge)
            have hi_Ireg : I_reg ≤ i := le_trans (le_max_left _ _)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hi_ge))
            have hi_iub : i_ub ≤ i := le_trans (le_max_left _ _)
              (le_trans (le_max_right _ _)
                (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hi_ge)))
            have hi_irho : i_rho ≤ i := le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _)
                (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hi_ge)))
            have hρ_pos : 0 < ρ (u i) := (hρ_reg i hi_Ireg).1
            have hψ_lt_ρ : ψ (u i) < ρ (u i) := not_le.mp (hI_lt i hi_Ilt)
            have hψ_pos : 0 < ψ (u i) := by
              by_contra! hle
              have h0 : ψ (u i) = 0 := le_antisymm hle (hψ.2 (u i) (hu_pos i))
              rw [h0, zero_div, zero_pow (by omega : m ≠ 0)] at hi_c; linarith
            obtain ⟨T_b, G_b, hTb_ge, hGb_sub, hGb_vol⟩ :=
              single_step_cube_covering hm A hψ hψ_pos hψ_lt_ρ.le (by omega) b
                (hi_rho i hi_irho) (hi_ub i hi_iub)
            refine ⟨T_b, G_b, hTb_ge, fun y ⟨hy_cube, hy_nE⟩ ↦ ?_, ?_⟩
            · exact hGb_sub ⟨hy_cube, fun hy_i ↦ hy_nE (mem_iUnion₂.mpr ⟨i, hi_M, hy_i⟩)⟩
            · refine hGb_vol.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
              dsimp only [θ]
              have hmin : min (1 / 2) (κ * (40 : ℝ)⁻¹ ^ m * c_ratio) ≤
                  min (1 / 2) (κ * (40 : ℝ)⁻¹ ^ m * (ψ (u i) / ρ (u i)) ^ m) :=
                min_le_min_left (1 / 2) (by gcongr)
              linarith
          choose T_b G_b hTb_ge hGb_sub hGb_vol using hstep_b
          let T_next : ℕ := G.attach.sup (fun b ↦ T_b b.1 b.2) + (t + 1)
          have hTnext_ge : ∀ b (hb : b ∈ G), T_b b hb ≤ T_next := fun b hb ↦
            (Finset.le_sup (f := fun b' : {x // x ∈ G} ↦ T_b b'.1 b'.2)
              (Finset.mem_attach G ⟨b, hb⟩)).trans (Nat.le_add_right _ _)
          choose subAt hsubAt_union hsubAt_card using
            fun {t₁ t₂} (hle : t₁ ≤ t₂) (b₁ : Fin m → Fin (2 ^ t₁)) ↦
              dyadicGridCube_subdivide hle b₁
          let G_next : Finset (Fin m → Fin (2 ^ T_next)) :=
            G.attach.biUnion fun b ↦
              (G_b b.1 b.2).biUnion fun b₁ ↦ subAt (hTnext_ge b.1 b.2) b₁
          refine ⟨T_next, G_next, by dsimp only [T_next]; omega, fun y hy ↦ ?_, ?_⟩
          · obtain ⟨b, hbG, hyb⟩ := mem_iUnion₂.mp (hG_cov hy)
            obtain ⟨b₁, hb₁, hyb₁⟩ := mem_iUnion₂.mp (hGb_sub b hbG ⟨hyb, hy.2⟩)
            have hyb₁' :
                y ∈ ⋃ b₂ ∈ subAt (hTnext_ge b hbG) b₁, torusProj '' dyadicGridCube T_next b₂ := by
              rw [hsubAt_union (hTnext_ge b hbG) b₁]; exact hyb₁
            obtain ⟨b₂, hb₂, hyb₂⟩ := mem_iUnion₂.mp hyb₁'
            refine mem_iUnion₂.mpr ⟨b₂, ?_, hyb₂⟩
            simp only [G_next, Finset.mem_biUnion, Finset.mem_attach, true_and]
            exact ⟨⟨b, hbG⟩, b₁, hb₁, hb₂⟩
          · have hcard_le : (G_next.card : ℝ) ≤
                ∑ b ∈ G.attach, ∑ b₁ ∈ G_b b.1 b.2,
                  ((subAt (hTnext_ge b.1 b.2) b₁).card : ℝ) := by
              have h1 : G_next.card ≤
                  ∑ b ∈ G.attach, ∑ b₁ ∈ G_b b.1 b.2,
                    (subAt (hTnext_ge b.1 b.2) b₁).card :=
                Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
              exact_mod_cast h1
            calc (G_next.card : ℝ) * ((2 : ℝ)⁻¹ ^ T_next) ^ m
                ≤ (∑ b ∈ G.attach, ∑ b₁ ∈ G_b b.1 b.2,
                    ((subAt (hTnext_ge b.1 b.2) b₁).card : ℝ)) *
                    ((2 : ℝ)⁻¹ ^ T_next) ^ m := by gcongr
              _ = ∑ b ∈ G.attach, ∑ b₁ ∈ G_b b.1 b.2,
                    (((subAt (hTnext_ge b.1 b.2) b₁).card : ℝ) *
                      ((2 : ℝ)⁻¹ ^ T_next) ^ m) := by simp_rw [Finset.sum_mul]
              _ = ∑ b ∈ G.attach,
                    ((G_b b.1 b.2).card : ℝ) * ((2 : ℝ)⁻¹ ^ (T_b b.1 b.2)) ^ m := by
                  refine Finset.sum_congr rfl fun b _ ↦ ?_
                  simp_rw [hsubAt_card (hTnext_ge b.1 b.2)]
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ b ∈ G.attach, θ * ((2 : ℝ)⁻¹ ^ t) ^ m :=
                  Finset.sum_le_sum fun b _ ↦ hGb_vol b.1 b.2
              _ = θ * ((G.card : ℝ) * ((2 : ℝ)⁻¹ ^ t) ^ m) := by
                  rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]; ring
              _ ≤ θ * (θ ^ K * ((2 : ℝ)⁻¹ ^ t_init) ^ m) := by gcongr
              _ = θ ^ (K + 1) * ((2 : ℝ)⁻¹ ^ t_init) ^ m := by rw [pow_succ']; ring
      have hQ₀_diff_zero : (torusMeasure m).real (Q₀ \ E_tail M) = 0 := by
        have hle_K : ∀ K : ℕ, (torusMeasure m).real (Q₀ \ E_tail M) ≤
            θ ^ K * ((2 : ℝ)⁻¹ ^ t_init) ^ m := by
          intro K
          obtain ⟨T, G, _, hG_cov, hG_vol⟩ := hstep_K K
          have hm1 : (torusMeasure m) (Q₀ \ E_tail M) ≤
              ∑ b ∈ G, (torusMeasure m) (torusProj '' dyadicGridCube T b) :=
            (measure_mono hG_cov).trans (measure_biUnion_finset_le G _)
          have hm1_real : (torusMeasure m).real (Q₀ \ E_tail M) ≤
              (G.card : ℝ) * ((2 : ℝ)⁻¹ ^ T) ^ m := by
            have h1 := ENNReal.toReal_mono
              (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) hm1
            rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)] at h1
            rw [measureReal_def]; simp_rw [torusMeasure_dyadicGridCube,
              ENNReal.toReal_ofReal (by positivity : 0 ≤ ((2 : ℝ)⁻¹ ^ T) ^ m)] at h1
            rwa [Finset.sum_const, nsmul_eq_mul] at h1
          exact hm1_real.trans hG_vol
        have htend_zero : Tendsto (fun K : ℕ ↦ θ ^ K * ((2 : ℝ)⁻¹ ^ t_init) ^ m) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt_one).mul tendsto_const_nhds
        exact le_antisymm (ge_of_tendsto' htend_zero hle_K) measureReal_nonneg
      have hQ₀_meas : MeasurableSet Q₀ := measurableSet_dyadicGridCube_img t_init b₀
      have hQ₀_vol_eq : (torusMeasure m).real (E_tail M ∩ Q₀) = (torusMeasure m).real Q₀ := by
        have hpart : (torusMeasure m) Q₀ =
            (torusMeasure m) (E_tail M ∩ Q₀) + (torusMeasure m) (Q₀ \ E_tail M) := by
          rw [inter_comm]; exact (measure_inter_add_sdiff Q₀ (hE_tail_meas M)).symm
        have hpart_real : (torusMeasure m).real Q₀ =
            (torusMeasure m).real (E_tail M ∩ Q₀) + (torusMeasure m).real (Q₀ \ E_tail M) := by
          rw [measureReal_def, measureReal_def, measureReal_def, hpart,
            ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        linarith
      have hQ₀_lb : (32 : ℝ)⁻¹ ^ m * (torusMeasure m).real (Metric.ball x₀ r₀) ≤
          (torusMeasure m).real Q₀ := by
        rw [measureReal_def, measureReal_def, torusMeasure_dyadicGridCube,
          torusMeasure_ball x₀ hr₀ (by linarith),
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ m
        have h32 : (32 : ℝ)⁻¹ * (2 * r₀) = r₀ / 16 := by ring
        linarith
      exact hQ₀_lb.trans (hQ₀_vol_eq ▸ measureReal_mono (inter_subset_inter_right _ hQ₀_sub_ball))
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
  have hcompl_null : torusMeasure m (⋃ M : ℕ, (E_tail M)ᶜ) = 0 :=
    measure_iUnion_null fun M ↦ by
      rw [measure_compl (hE_tail_meas M) (measure_ne_top _ _), hE_tail_one M,
        measure_univ, tsub_self]
  have hsum := measure_add_measure_compl (MeasurableSet.iInter hE_tail_meas) (μ := torusMeasure m)
  rw [compl_iInter, hcompl_null, add_zero, measure_univ] at hsum; exact hsum

theorem hausdorffMeasure_eq_one_of_torusMeasure_eq_one {m : ℕ}
    {S : Set (UnitAddTorus (Fin m))} (hS_meas : MeasurableSet S) (hS_one : torusMeasure m S = 1) :
    μH[(m : ℝ)] S = 1 := by
  let cube : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) 1)
  have hinj_cube : Set.InjOn (@torusProjIdx (Fin m)) cube :=
    injOn_torusProjIdx_of_sub_lt_one fun x hx y hy j ↦ by
      linarith [(hx j trivial).2, (hy j trivial).1]
  have hpre_meas : MeasurableSet (torusProj ⁻¹' Sᶜ ∩ cube) :=
    (hS_meas.compl.preimage
      (Measurable.of_eval fun j ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply j))).inter
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
  have himg_sc : torusProjIdx '' (torusProj ⁻¹' Sᶜ ∩ cube) = Sᶜ := by
    let e := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin m ↦ (0 : ℝ))
    ext u; simp only [mem_image, mem_inter_iff, mem_preimage, mem_compl_iff]
    refine ⟨fun ⟨_, ⟨hu, _⟩, heq⟩ ↦ heq ▸ hu, fun hu ↦ ⟨(e u).1, ⟨?_, ?_⟩, ?_⟩⟩
    · have hp : torusProj (e u).1 = u := by ext j; exact congr_fun (e.symm_apply_apply u) j
      rwa [hp]
    · intro j _; simpa [cube] using (e u).2 j
    · ext j; exact congr_fun (e.symm_apply_apply u) j
  have hvol_sc : (volume : Measure (Fin m → ℝ)) (torusProj ⁻¹' Sᶜ ∩ cube) = 0 := by
    rw [← volume_torusProjIdx_image_of_injOn hpre_meas (hinj_cube.mono inter_subset_right),
      himg_sc, ← torusMeasure_eq_volume, measure_compl hS_meas (measure_ne_top _ _), hS_one,
      measure_univ, tsub_self]
  have hH_sc : μH[(m : ℝ)] Sᶜ = 0 := by
    have hcard : ((Fintype.card (Fin m) : ℕ) : ℝ) = (m : ℝ) := by simp
    have h1 : μH[(m : ℝ)] (torusProj ⁻¹' Sᶜ ∩ cube) = 0 := by
      rw [← hcard, MeasureTheory.hausdorffMeasure_pi_real, hvol_sc]
    rw [← himg_sc]
    exact le_antisymm
      ((lipschitzWith_torusProj.hausdorffMeasure_image_le (Nat.cast_nonneg m) _).trans
        (by simpa [Set.preimage_compl] using h1)) zero_le
  refine le_antisymm
    ((measure_mono (Set.subset_univ _)).trans_eq (hausdorffMeasure_torus_univ_eq_one m)) ?_
  calc (1 : ℝ≥0∞) = μH[(m : ℝ)] (Set.univ : Set (UnitAddTorus (Fin m))) :=
        (hausdorffMeasure_torus_univ_eq_one m).symm
    _ ≤ μH[(m : ℝ)] S + μH[(m : ℝ)] Sᶜ := by
        simpa [Set.union_compl_self] using measure_union_le S Sᶜ
    _ = μH[(m : ℝ)] S := by rw [hH_sc, add_zero]

end UbiquityHelpers

/-- Full torus measure under local ubiquity when `lim sup_{i → ∞} (ψ(u_i) / ρ(u_i))^m > 0`. -/
theorem torusMeasure_torusPsiApproximableSet_eq_one_of_limSup_pos {m n : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) {ψ ρ : ℝ → ℝ}
    (hψ : IsNonnegDecreasingWeight ψ) {l u : ℕ → ℕ}
    (hub : IsLocallyUbiquitous A ρ l u) (hreg : IsURegular ρ u)
    (hlim : ∃ c > 0, ∃ᶠ i in atTop, c ≤ (ψ (u i) / ρ (u i)) ^ m) :
    torusMeasure m (torusPsiApproximableSet A ψ) = 1 :=
  le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
    (torusMeasure_limsup_dyadicAnnulusBallUnion_eq_one_of_limSup_pos hm A hψ hub hreg hlim ▸
      measure_mono (limsup_dyadicAnnulusBallUnion_subset_torusPsiApproximableSet A ψ hub.2.2.1))

end

end Papers.arxiv_2306_00847
