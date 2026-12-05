module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ish Kumar Jain, Rohith Reddy Vennam, Raghav
   Subbaraman, Dinesh Bharadia, "mmFlexible: Flexible Directional Frequency Multiplexing for
   Multi-user mmWave Networks", arXiv:2301.10950 (v1), https://arxiv.org/abs/2301.10950v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Basic
public import Papers.arxiv_2301_10950.FrequencyGrid
public import Papers.arxiv_2301_10950.GeneralizedMultibeam
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-!
# Discrete Normal-Equation Limit Derivation of Generalized Multi-Beam Synthesis

This module formalizes the discrete linear-system derivation ($x = (A^T A)^{-1} A^T b$ on the
symmetric frequency grid $m \in \{-H, \dots, H\}$, $M = 2H$, in the limit $M \to \infty$) of the
generalized $D$-beam closed-form phase and delay expressions from Appendix A.2 (`th:generalized`)
of `arXiv:2301.10950v1`.

## Main declarations

* `Papers.arxiv_2301_10950.gridBandCutoff`: integer sub-band boundary
  $p_d = \lfloor c_d \cdot 2H \rfloor - H \in [-H, H]$ partitioning the discrete frequency grid
  into $D$ contiguous bands.
* `Papers.arxiv_2301_10950.generalizedTargetVec`: discrete wrapped target phase vector
  $b \in \mathbb{R}^{2H+1}$ assigning wrapped beam phase $\tilde{\phi}_d$ to each sub-band
  $(p_d, p_{d+1}]$.
* `Papers.arxiv_2301_10950.generalizedNormalSol`: discrete normal-equation solution
  $x = (A^T A)^{-1} A^T b \in \mathbb{R}^2$ on the same design matrix `freqGridMatrix H` as the
  two-beam case.
* `Papers.arxiv_2301_10950.tendsto_generalizedNormalSol_phase`,
  `Papers.arxiv_2301_10950.tendsto_generalizedNormalSol_delay`: proof that as $H \to \infty$,
  $x[1] \to \Phi_n = \mathrm{generalizedPhase}$ and
  $x[2] / (2\pi \Delta f_H) \to \tau_n = \mathrm{generalizedDelay}$ for $\Delta f_H = B / (2H + 1)$.

## Source correspondence

* `th:generalized` proof (`9_appendix.tex:484-542`): `gridBandCutoff`, `generalizedTargetVec`,
  `generalizedNormalSol`, `tendsto_generalizedNormalSol_phase`,
  `tendsto_generalizedNormalSol_delay`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_10950

open scoped BigOperators Matrix

/-! ### Discrete Normal-Equation `freqGridMatrix` $H \to \infty$ Limit Derivation -/

/-- Integer sub-band cutoff index $\lfloor c_d \cdot 2H \rfloor - H \in [-H, H]$ partitioning the
symmetric discrete frequency grid $m \in \{-H, \dots, H\}$ ($M = 2H$) into $D$ contiguous bands. -/
noncomputable def gridBandCutoff (α : ℕ → ℝ) (H d : ℕ) : ℤ :=
  ⌊cumBandwidth α d * (2 * (H : ℝ))⌋ - (H : ℤ)

private theorem gridBandCutoff_zero (α : ℕ → ℝ) (H : ℕ) :
    gridBandCutoff α H 0 = -(H : ℤ) := by
  simp [gridBandCutoff]

private theorem gridBandCutoff_of_sum_one {D : ℕ} {α : ℕ → ℝ} (hα_sum : cumBandwidth α D = 1)
    (H : ℕ) :
    gridBandCutoff α H D = (H : ℤ) := by
  unfold gridBandCutoff
  rw [hα_sum, one_mul]
  have hfl : ⌊(2 * (H : ℝ))⌋ = (2 * H : ℤ) := by
    exact_mod_cast Int.floor_natCast (2 * H)
  rw [hfl]
  omega

private theorem gridBandCutoff_mono {D : ℕ} {α : ℕ → ℝ} (hα : ∀ d < D, 0 ≤ α d) (H : ℕ)
    {i j : ℕ} (hij : i ≤ j) (hjD : j ≤ D) :
    gridBandCutoff α H i ≤ gridBandCutoff α H j := by
  unfold gridBandCutoff
  have hle : cumBandwidth α i * (2 * (H : ℝ)) ≤ cumBandwidth α j * (2 * (H : ℝ)) :=
    mul_le_mul_of_nonneg_right (cumBandwidth_mono hα hij hjD) (by positivity)
  exact sub_le_sub_right (Int.floor_mono hle) _

private theorem sum_Ioc_int_one {a b : ℤ} (hab : a ≤ b) :
    (∑ _m ∈ Finset.Ioc a b, (1 : ℝ)) = (b : ℝ) - (a : ℝ) := by
  rw [Finset.sum_const, Int.card_Ioc, nsmul_eq_mul, mul_one]
  have htoNat : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
  have hcast : (((b - a).toNat : ℤ) : ℝ) = ((b - a : ℤ) : ℝ) := by exact_mod_cast htoNat
  rw [Int.cast_natCast, Int.cast_sub] at hcast
  exact hcast

private theorem sum_Ioc_int_id {a b : ℤ} (hab : a ≤ b) :
    (∑ m ∈ Finset.Ioc a b, (m : ℝ)) =
      ((b : ℝ) * ((b : ℝ) + 1) - (a : ℝ) * ((a : ℝ) + 1)) / 2 := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hb : b = a + (k : ℤ) := by omega
  subst hb
  clear hab hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : a ≤ a + (k : ℤ) := by omega
    have hstep : a + ((k + 1 : ℕ) : ℤ) = (a + (k : ℤ)) + 1 := by push_cast; ring
    rw [hstep, ← Finset.insert_Ioc_right_eq_Ioc_add_one hle,
      Finset.sum_insert (by simp), ih]
    push_cast
    ring

/-- Discrete target phase vector $b \in \mathbb{R}^{2H+1}$ for the generalized $D$-beam problem on
the symmetric frequency grid $m \in \{-H, \dots, H\}$ ($M = 2H$), assigning wrapped beam phase
$\tilde{\phi}_d$ to each discrete sub-band $(p_d, p_{d+1}]$. -/
noncomputable def generalizedTargetVec (D H : ℕ) (α θ : ℕ → ℝ) (n : ℕ) :
    Fin (2 * H + 1) → ℝ :=
  fun i ↦
    if freqGridCoord H i = -(H : ℤ) then wrappedBeamPhase θ n 0
    else ∑ d ∈ Finset.range D,
      if gridBandCutoff α H d < freqGridCoord H i ∧
          freqGridCoord H i ≤ gridBandCutoff α H (d + 1)
      then wrappedBeamPhase θ n d else 0

/-- Normal-equation solution $x = (A^T A)^{-1} A^T b \in \mathbb{R}^2$ for the generalized $D$-beam
discrete system on `freqGridMatrix H` ($M = 2H$). -/
noncomputable def generalizedNormalSol (D H : ℕ) (α θ : ℕ → ℝ) (n : ℕ) : Fin 2 → ℝ :=
  ((freqGridMatrix H)ᵀ * freqGridMatrix H)⁻¹ *ᵥ
    ((freqGridMatrix H)ᵀ *ᵥ generalizedTargetVec D H α θ n)

private theorem sum_Ioc_generalizedTarget_weighted {D : ℕ} {α : ℕ → ℝ}
    (hα_nonneg : ∀ d < D, 0 ≤ α d) (hα_sum : cumBandwidth α D = 1)
    (θ : ℕ → ℝ) (n H : ℕ) (w : ℤ → ℝ) :
    (∑ m ∈ Finset.Ioc (-(H : ℤ)) (H : ℤ),
        w m * ∑ d ∈ Finset.range D,
          if gridBandCutoff α H d < m ∧ m ≤ gridBandCutoff α H (d + 1)
          then wrappedBeamPhase θ n d else 0) =
      ∑ d ∈ Finset.range D,
        wrappedBeamPhase θ n d *
          ∑ m ∈ Finset.Ioc (gridBandCutoff α H d) (gridBandCutoff α H (d + 1)), w m := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_range] at hd
  have hsub : Finset.Ioc (gridBandCutoff α H d) (gridBandCutoff α H (d + 1)) ⊆
      Finset.Ioc (-(H : ℤ)) (H : ℤ) := by
    intro m hm
    rw [Finset.mem_Ioc] at hm ⊢
    have hlo : -(H : ℤ) ≤ gridBandCutoff α H d := by
      simpa [gridBandCutoff_zero] using gridBandCutoff_mono hα_nonneg H (Nat.zero_le d) hd.le
    have hhi : gridBandCutoff α H (d + 1) ≤ (H : ℤ) := by
      simpa [gridBandCutoff_of_sum_one hα_sum H] using
        gridBandCutoff_mono hα_nonneg H hd le_rfl
    omega
  have hzero :
      (∑ m ∈ Finset.Ioc (-(H : ℤ)) (H : ℤ),
          w m * (if gridBandCutoff α H d < m ∧ m ≤ gridBandCutoff α H (d + 1)
            then wrappedBeamPhase θ n d else 0)) =
        ∑ m ∈ Finset.Ioc (gridBandCutoff α H d) (gridBandCutoff α H (d + 1)),
          w m * (if gridBandCutoff α H d < m ∧ m ≤ gridBandCutoff α H (d + 1)
            then wrappedBeamPhase θ n d else 0) := by
    symm
    refine Finset.sum_subset hsub fun m _ hm_not ↦ ?_
    rw [Finset.mem_Ioc] at hm_not
    simp [hm_not]
  rw [hzero]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Ioc] at hm
  simp [hm.1, hm.2, mul_comm]

private theorem freqGridMatrix_transpose_mulVec_generalizedTarget_zero {D : ℕ} {α : ℕ → ℝ}
    (hα_nonneg : ∀ d < D, 0 ≤ α d) (hα_sum : cumBandwidth α D = 1)
    (θ : ℕ → ℝ) (n H : ℕ) :
    ((freqGridMatrix H)ᵀ *ᵥ generalizedTargetVec D H α θ n) 0 =
      wrappedBeamPhase θ n 0 +
        ∑ d ∈ Finset.range D,
          wrappedBeamPhase θ n d *
            ((gridBandCutoff α H (d + 1) : ℝ) - (gridBandCutoff α H d : ℝ)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, freqGridMatrix_apply,
    ↓reduceIte, one_mul, generalizedTargetVec]
  rw [sum_fin_freqGridCoord H
    (fun m ↦ if m = -(H : ℤ) then wrappedBeamPhase θ n 0
      else ∑ d ∈ Finset.range D,
        if gridBandCutoff α H d < m ∧ m ≤ gridBandCutoff α H (d + 1)
        then wrappedBeamPhase θ n d else 0)]
  have hIcc : Finset.Icc (-(H : ℤ)) (H : ℤ) =
      insert (-(H : ℤ)) (Finset.Ioc (-(H : ℤ)) (H : ℤ)) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  simp only [↓reduceIte]
  congr 1
  have hcongr :
      (∑ m ∈ Finset.Ioc (-(H : ℤ)) (H : ℤ),
          if m = -(H : ℤ) then wrappedBeamPhase θ n 0
          else ∑ d ∈ Finset.range D,
            if gridBandCutoff α H d < m ∧ m ≤ gridBandCutoff α H (d + 1)
            then wrappedBeamPhase θ n d else 0) =
        ∑ m ∈ Finset.Ioc (-(H : ℤ)) (H : ℤ),
          (1 : ℝ) * ∑ d ∈ Finset.range D,
            if gridBandCutoff α H d < m ∧ m ≤ gridBandCutoff α H (d + 1)
            then wrappedBeamPhase θ n d else 0 := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Ioc] at hm
    have hne : m ≠ -(H : ℤ) := by omega
    simp [hne]
  rw [hcongr, sum_Ioc_generalizedTarget_weighted hα_nonneg hα_sum θ n H (fun _ ↦ 1)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_range] at hd
  rw [sum_Ioc_int_one (gridBandCutoff_mono hα_nonneg H (Nat.le_succ d) hd)]

private theorem freqGridMatrix_transpose_mulVec_generalizedTarget_one {D : ℕ} {α : ℕ → ℝ}
    (hα_nonneg : ∀ d < D, 0 ≤ α d) (hα_sum : cumBandwidth α D = 1)
    (θ : ℕ → ℝ) (n H : ℕ) :
    ((freqGridMatrix H)ᵀ *ᵥ generalizedTargetVec D H α θ n) 1 =
      -(H : ℝ) * wrappedBeamPhase θ n 0 +
        ∑ d ∈ Finset.range D,
          wrappedBeamPhase θ n d *
            (((gridBandCutoff α H (d + 1) : ℝ) * ((gridBandCutoff α H (d + 1) : ℝ) + 1) -
              (gridBandCutoff α H d : ℝ) * ((gridBandCutoff α H d : ℝ) + 1)) / 2) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, freqGridMatrix_apply,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, generalizedTargetVec]
  rw [sum_fin_freqGridCoord H
    (fun m ↦ (m : ℝ) * (if m = -(H : ℤ) then wrappedBeamPhase θ n 0
      else ∑ d ∈ Finset.range D,
        if gridBandCutoff α H d < m ∧ m ≤ gridBandCutoff α H (d + 1)
        then wrappedBeamPhase θ n d else 0))]
  have hIcc : Finset.Icc (-(H : ℤ)) (H : ℤ) =
      insert (-(H : ℤ)) (Finset.Ioc (-(H : ℤ)) (H : ℤ)) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  simp only [↓reduceIte]
  push_cast
  congr 1
  have hcongr :
      (∑ m ∈ Finset.Ioc (-(H : ℤ)) (H : ℤ),
          (m : ℝ) * (if m = -(H : ℤ) then wrappedBeamPhase θ n 0
            else ∑ d ∈ Finset.range D,
              if gridBandCutoff α H d < m ∧ m ≤ gridBandCutoff α H (d + 1)
              then wrappedBeamPhase θ n d else 0)) =
        ∑ m ∈ Finset.Ioc (-(H : ℤ)) (H : ℤ),
          (m : ℝ) * ∑ d ∈ Finset.range D,
            if gridBandCutoff α H d < m ∧ m ≤ gridBandCutoff α H (d + 1)
            then wrappedBeamPhase θ n d else 0 := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Ioc] at hm
    have hne : m ≠ -(H : ℤ) := by omega
    simp [hne]
  rw [hcongr, sum_Ioc_generalizedTarget_weighted hα_nonneg hα_sum θ n H (fun m ↦ (m : ℝ))]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_range] at hd
  rw [sum_Ioc_int_id (gridBandCutoff_mono hα_nonneg H (Nat.le_succ d) hd)]

private theorem tendsto_gridBandCutoff_div_twoH (α : ℕ → ℝ) (d : ℕ) :
    Filter.Tendsto (fun H : ℕ ↦ (gridBandCutoff α H d : ℝ) / (2 * (H : ℝ)))
      Filter.atTop (nhds (cumBandwidth α d - 1 / 2)) := by
  have hinv : Filter.Tendsto (fun H : ℕ ↦ (2 * (H : ℝ))⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    Filter.Tendsto.inv_tendsto_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  have hlo : Filter.Tendsto (fun H : ℕ ↦ (cumBandwidth α d - 1 / 2) - (2 * (H : ℝ))⁻¹)
      Filter.atTop (nhds (cumBandwidth α d - 1 / 2)) := by
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with H hH
    have h2H : (0 : ℝ) < 2 * (H : ℝ) := by positivity
    have hlt := Int.sub_one_lt_floor (cumBandwidth α d * (2 * (H : ℝ)))
    unfold gridBandCutoff
    push_cast
    rw [le_div_iff₀ h2H]
    have h1 : (cumBandwidth α d - 1 / 2 - (2 * (H : ℝ))⁻¹) * (2 * (H : ℝ)) =
        cumBandwidth α d * (2 * (H : ℝ)) - (H : ℝ) - 1 := by
      have h2H' : (2 * (H : ℝ)) ≠ 0 := h2H.ne'
      field_simp [h2H']
    linarith
  · filter_upwards [Filter.eventually_gt_atTop 0] with H hH
    have h2H : (0 : ℝ) < 2 * (H : ℝ) := by positivity
    have hle := Int.floor_le (cumBandwidth α d * (2 * (H : ℝ)))
    unfold gridBandCutoff
    push_cast
    rw [div_le_iff₀ h2H]
    linarith

private theorem tendsto_twoH_div_twoH_add_one :
    Filter.Tendsto (fun H : ℕ ↦ (2 * (H : ℝ)) / (2 * (H : ℝ) + 1)) Filter.atTop (nhds (1 : ℝ)) := by
  have hrew : (fun H : ℕ ↦ (2 * (H : ℝ)) / (2 * (H : ℝ) + 1)) =ᶠ[Filter.atTop]
      fun H : ℕ ↦ 1 - (2 * (H : ℝ) + 1)⁻¹ := by
    filter_upwards with H
    have h1 : (2 * (H : ℝ) + 1) ≠ 0 := by positivity
    field_simp [h1]
    ring
  rw [Filter.tendsto_congr' hrew]
  have hinv : Filter.Tendsto (fun H : ℕ ↦ (2 * (H : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    Filter.Tendsto.inv_tendsto_atTop
      (Filter.Tendsto.atTop_add
        (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
        tendsto_const_nhds)
  simpa using tendsto_const_nhds.sub hinv

private theorem tendsto_twoH_div_twoH_add_two :
    Filter.Tendsto (fun H : ℕ ↦ (2 * (H : ℝ)) / (2 * (H : ℝ) + 2)) Filter.atTop (nhds (1 : ℝ)) := by
  have hrew : (fun H : ℕ ↦ (2 * (H : ℝ)) / (2 * (H : ℝ) + 2)) =ᶠ[Filter.atTop]
      fun H : ℕ ↦ 1 - 2 * (2 * (H : ℝ) + 2)⁻¹ := by
    filter_upwards with H
    have h2 : (2 * (H : ℝ) + 2) ≠ 0 := by positivity
    field_simp [h2]
    ring
  rw [Filter.tendsto_congr' hrew]
  have hinv : Filter.Tendsto (fun H : ℕ ↦ (2 * (H : ℝ) + 2)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    Filter.Tendsto.inv_tendsto_atTop
      (Filter.Tendsto.atTop_add
        (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
        tendsto_const_nhds)
  simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)

private theorem tendsto_sum_range {D : ℕ} {f : ℕ → ℕ → ℝ} {l : ℕ → ℝ}
    (hf : ∀ d ∈ Finset.range D, Filter.Tendsto (f d) Filter.atTop (nhds (l d))) :
    Filter.Tendsto (fun H : ℕ ↦ ∑ d ∈ Finset.range D, f d H)
      Filter.atTop (nhds (∑ d ∈ Finset.range D, l d)) := by
  induction D with
  | zero =>
    simp
  | succ D ih =>
    have hprev := ih (fun d hd ↦ hf d (Finset.mem_range.mpr (Nat.lt_succ_of_lt
      (Finset.mem_range.mp hd))))
    have hlast := hf D (Finset.mem_range.mpr (Nat.lt_succ_self D))
    simpa [Finset.sum_range_succ] using hprev.add hlast

/-- Discrete normal-equation limit derivation of `generalizedPhase`: as the frequency grid
resolution $M = 2H \to \infty$, the phase component `generalizedNormalSol D H α θ n 0` of
$x = (A^T A)^{-1} A^T b$ converges to $\Phi_n = \sum_{d=1}^D \alpha_d (\phi_d + 2 k_d \pi)$. -/
theorem tendsto_generalizedNormalSol_phase {D : ℕ} {α : ℕ → ℝ}
    (hα_nonneg : ∀ d < D, 0 ≤ α d) (hα_sum : cumBandwidth α D = 1)
    (θ : ℕ → ℝ) (n : ℕ) :
    Filter.Tendsto (fun H : ℕ ↦ generalizedNormalSol D H α θ n 0)
      Filter.atTop (nhds (generalizedPhase D α θ n)) := by
  have hrew :
      (fun H : ℕ ↦ generalizedNormalSol D H α θ n 0) =ᶠ[Filter.atTop]
        fun H : ℕ ↦
          wrappedBeamPhase θ n 0 * (2 * (H : ℝ) + 1)⁻¹ +
            ∑ d ∈ Finset.range D,
              wrappedBeamPhase θ n d *
                (((gridBandCutoff α H (d + 1) : ℝ) / (2 * (H : ℝ)) -
                  (gridBandCutoff α H d : ℝ) / (2 * (H : ℝ))) *
                  ((2 * (H : ℝ)) / (2 * (H : ℝ) + 1))) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with H hH
    unfold generalizedNormalSol
    rw [freqGridMatrix_gram_inv_eq hH, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h00 : freqGridNormalInv H 0 0 = 1 / (2 * (H : ℝ) + 1) := by
      simp [freqGridNormalInv_apply]
    have h01 : freqGridNormalInv H 0 1 = 0 := by
      simp [freqGridNormalInv_apply]
    rw [h00, h01, zero_mul, add_zero,
      freqGridMatrix_transpose_mulVec_generalizedTarget_zero hα_nonneg hα_sum θ n H,
      mul_add, Finset.mul_sum]
    have hH' : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
    have h1 : (2 * (H : ℝ) + 1) ≠ 0 := by positivity
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      field_simp [hH', h1]
  rw [Filter.tendsto_congr' hrew]
  have hinv : Filter.Tendsto (fun H : ℕ ↦ (2 * (H : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    Filter.Tendsto.inv_tendsto_atTop
      (Filter.Tendsto.atTop_add
        (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
        tendsto_const_nhds)
  have hterm : ∀ d ∈ Finset.range D,
      Filter.Tendsto
        (fun H : ℕ ↦
          wrappedBeamPhase θ n d *
            (((gridBandCutoff α H (d + 1) : ℝ) / (2 * (H : ℝ)) -
              (gridBandCutoff α H d : ℝ) / (2 * (H : ℝ))) *
              ((2 * (H : ℝ)) / (2 * (H : ℝ) + 1))))
        Filter.atTop (nhds (α d * wrappedBeamPhase θ n d)) := by
    intro d _
    have hdiff := (tendsto_gridBandCutoff_div_twoH α (d + 1)).sub
      (tendsto_gridBandCutoff_div_twoH α d)
    have hmul := (tendsto_const_nhds (x := wrappedBeamPhase θ n d)).mul
      (hdiff.mul tendsto_twoH_div_twoH_add_one)
    have heq : wrappedBeamPhase θ n d *
        (((cumBandwidth α (d + 1) - 1 / 2) - (cumBandwidth α d - 1 / 2)) * 1) =
        α d * wrappedBeamPhase θ n d := by
      rw [cumBandwidth_succ]
      ring
    rwa [heq] at hmul
  have hsum := tendsto_sum_range hterm
  have hfirst : Filter.Tendsto (fun H : ℕ ↦ wrappedBeamPhase θ n 0 * (2 * (H : ℝ) + 1)⁻¹)
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := wrappedBeamPhase θ n 0)).mul hinv
  have htot := hfirst.add hsum
  simpa [generalizedPhase_def] using htot

/-- Discrete normal-equation limit derivation of `generalizedDelay`: with grid spacing
$\Delta f_H = B / (2H + 1)$ ($B \neq 0$), as $M = 2H \to \infty$ the discrete delay estimate
$x[2] / (2\pi \Delta f_H)$ from $x = (A^T A)^{-1} A^T b$ converges to
`generalizedDelay D B α θ n`. -/
theorem tendsto_generalizedNormalSol_delay {D : ℕ} {B : ℝ} (hB : B ≠ 0) {α : ℕ → ℝ}
    (hα_nonneg : ∀ d < D, 0 ≤ α d) (hα_sum : cumBandwidth α D = 1)
    (θ : ℕ → ℝ) (n : ℕ) :
    Filter.Tendsto
      (fun H : ℕ ↦
        generalizedNormalSol D H α θ n 1 / (2 * Real.pi * (B / (2 * (H : ℝ) + 1))))
      Filter.atTop (nhds (generalizedDelay D B α θ n)) := by
  have hrew :
      (fun H : ℕ ↦
        generalizedNormalSol D H α θ n 1 /
          (2 * Real.pi * (B / (2 * (H : ℝ) + 1)))) =ᶠ[Filter.atTop]
        fun H : ℕ ↦
          (3 / (Real.pi * B)) *
            ((-(wrappedBeamPhase θ n 0) * (2 * (H : ℝ) + 2)⁻¹) +
              ∑ d ∈ Finset.range D,
                wrappedBeamPhase θ n d *
                  (((gridBandCutoff α H (d + 1) : ℝ) / (2 * (H : ℝ)) *
                      ((gridBandCutoff α H (d + 1) : ℝ) / (2 * (H : ℝ)) + (2 * (H : ℝ))⁻¹) -
                    (gridBandCutoff α H d : ℝ) / (2 * (H : ℝ)) *
                      ((gridBandCutoff α H d : ℝ) / (2 * (H : ℝ)) + (2 * (H : ℝ))⁻¹)) *
                    ((2 * (H : ℝ)) / (2 * (H : ℝ) + 2)))) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with H hH
    unfold generalizedNormalSol
    rw [freqGridMatrix_gram_inv_eq hH, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h10 : freqGridNormalInv H 1 0 = 0 := by simp [freqGridNormalInv_apply]
    have h11 : freqGridNormalInv H 1 1 =
        12 / ((2 * (H : ℝ)) * (2 * (H : ℝ) + 1) * (2 * (H : ℝ) + 2)) := by
      simp [freqGridNormalInv_apply]
    rw [h10, h11, zero_mul, zero_add,
      freqGridMatrix_transpose_mulVec_generalizedTarget_one hα_nonneg hα_sum θ n H]
    have hH' : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
    have h1 : (2 * (H : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (H : ℝ) + 2) ≠ 0 := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hfactor :
        12 / (2 * (H : ℝ) * (2 * (H : ℝ) + 1) * (2 * (H : ℝ) + 2)) *
          (-(H : ℝ) * wrappedBeamPhase θ n 0 +
            ∑ d ∈ Finset.range D,
              wrappedBeamPhase θ n d *
                (((gridBandCutoff α H (d + 1) : ℝ) * ((gridBandCutoff α H (d + 1) : ℝ) + 1) -
                  (gridBandCutoff α H d : ℝ) * ((gridBandCutoff α H d : ℝ) + 1)) / 2)) /
          (2 * Real.pi * (B / (2 * (H : ℝ) + 1))) =
        (3 / (Real.pi * B)) *
          ((-(wrappedBeamPhase θ n 0) * (2 * (H : ℝ) + 2)⁻¹) +
            (2 / (2 * (H : ℝ) * (2 * (H : ℝ) + 2))) *
              ∑ d ∈ Finset.range D,
                wrappedBeamPhase θ n d *
                  (((gridBandCutoff α H (d + 1) : ℝ) * ((gridBandCutoff α H (d + 1) : ℝ) + 1) -
                    (gridBandCutoff α H d : ℝ) * ((gridBandCutoff α H d : ℝ) + 1)) / 2)) := by
      field_simp [hH', h1, h2, hpi, hB]
      ring
    rw [hfactor]
    congr 1
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    field_simp [hH', h2]
  rw [Filter.tendsto_congr' hrew, generalizedDelay_eq_sum_cumBandwidthSq_sub]
  have hinv2H : Filter.Tendsto (fun H : ℕ ↦ (2 * (H : ℝ))⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    Filter.Tendsto.inv_tendsto_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  have hinv2H2 : Filter.Tendsto (fun H : ℕ ↦ (2 * (H : ℝ) + 2)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    Filter.Tendsto.inv_tendsto_atTop
      (Filter.Tendsto.atTop_add
        (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
        tendsto_const_nhds)
  have hfirst :
      Filter.Tendsto (fun H : ℕ ↦ -(wrappedBeamPhase θ n 0) * (2 * (H : ℝ) + 2)⁻¹)
        Filter.atTop (nhds (0 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := -(wrappedBeamPhase θ n 0))).mul hinv2H2
  have hterm : ∀ d ∈ Finset.range D,
      Filter.Tendsto
        (fun H : ℕ ↦
          wrappedBeamPhase θ n d *
            (((gridBandCutoff α H (d + 1) : ℝ) / (2 * (H : ℝ)) *
                ((gridBandCutoff α H (d + 1) : ℝ) / (2 * (H : ℝ)) + (2 * (H : ℝ))⁻¹) -
              (gridBandCutoff α H d : ℝ) / (2 * (H : ℝ)) *
                ((gridBandCutoff α H d : ℝ) / (2 * (H : ℝ)) + (2 * (H : ℝ))⁻¹)) *
              ((2 * (H : ℝ)) / (2 * (H : ℝ) + 2))))
        Filter.atTop
        (nhds (wrappedBeamPhase θ n d *
          ((cumBandwidth α (d + 1) - 1 / 2) ^ 2 - (cumBandwidth α d - 1 / 2) ^ 2))) := by
    intro d _
    have hc1 := tendsto_gridBandCutoff_div_twoH α (d + 1)
    have hc0 := tendsto_gridBandCutoff_div_twoH α d
    have hsq1 := hc1.mul (hc1.add hinv2H)
    have hsq0 := hc0.mul (hc0.add hinv2H)
    have hmul := (tendsto_const_nhds (x := wrappedBeamPhase θ n d)).mul
      ((hsq1.sub hsq0).mul tendsto_twoH_div_twoH_add_two)
    have heq :
        wrappedBeamPhase θ n d *
          (((cumBandwidth α (d + 1) - 1 / 2) * ((cumBandwidth α (d + 1) - 1 / 2) + 0) -
            (cumBandwidth α d - 1 / 2) * ((cumBandwidth α d - 1 / 2) + 0)) * 1) =
          wrappedBeamPhase θ n d *
            ((cumBandwidth α (d + 1) - 1 / 2) ^ 2 - (cumBandwidth α d - 1 / 2) ^ 2) := by
      ring
    rwa [heq] at hmul
  have hsum := tendsto_sum_range hterm
  have hinner := hfirst.add hsum
  have htot := (tendsto_const_nhds (x := 3 / (Real.pi * B))).mul hinner
  simpa using htot

end Papers.arxiv_2301_10950
