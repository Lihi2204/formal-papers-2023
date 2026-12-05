module

public import Papers.arxiv_2303_17134.MainTheoremCore
public import Papers.arxiv_2303_17134.LinearFormsUbiquity

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Weighted Systems of Linear Forms (Theorem 2.7) and Khintchine–Groshev Theorem (Corollary 1.4)

This module completes the proof of the zero-one measure law for weighted systems of linear forms
(Theorem 2.7, ) and deduces the classical Khintchine–Groshev theorem for systems
of linear forms (Corollary 1.4) from Dmitry Kleinbock and Baowei Wang,
*Measure theoretic laws for limsup sets defined by rectangles* (`arXiv:2303.17134`).

## Main declarations

- Theorem 2.7 (, weighted linear forms):
  `Papers.arxiv_2303_17134.volume_linearFormsLimsupSet_eq_one`,
  `Papers.arxiv_2303_17134.volume_linearFormsLimsupSet_zero_or_one`.
- Corollary 1.4 (Khintchine–Groshev theorem):
  `Papers.arxiv_2303_17134.linearFormsLimsupSet_const_id_eq_khintchineGroshevLimsupSet`,
  `Papers.arxiv_2303_17134.volume_khintchineGroshevLimsupSet_eq_zero`,
  `Papers.arxiv_2303_17134.volume_khintchineGroshevLimsupSet_eq_one`,
  `Papers.arxiv_2303_17134.volume_khintchineGroshevLimsupSet_zero_or_one`.

## Source correspondence

- `main.tex` (`arXiv:2303.17134`):
  - Section 1, Corollary 1.4 (lines 205–214): `volume_khintchineGroshevLimsupSet_eq_zero`,
    `volume_khintchineGroshevLimsupSet_eq_one`, `volume_khintchineGroshevLimsupSet_zero_or_one`.
  - Section 2.2, Theorem 2.7 (, lines 423–462) and Section 6 (lines 1287–1309):
    `volume_linearFormsLimsupSet_eq_one`, `volume_linearFormsLimsupSet_zero_or_one`.
-/

@[expose] public section

namespace Papers.arxiv_2303_17134

open Filter MeasureTheory Metric Real Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Auxiliary Unit-Cube, Condensation, and Minkowski Helpers -/

section LinearFormsHelpers

private lemma volume_Icc_unitMatrix (d h : ℕ) :
    volume (Set.Icc (0 : Fin d → Fin h → ℝ) 1) = 1 := by
  have hIcc : Set.Icc (0 : Fin d → Fin h → ℝ) 1 =
      Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : Fin h → ℝ) 1 := by
    ext A; simp [Set.mem_Icc, Pi.le_def]
  rw [hIcc, volume_pi_pi]
  simp [Real.volume_Icc_pi]

private lemma volume_linearFormsLimsupSet_eq_one_of_frequently_ge_one {d h : ℕ}
    (hd : 1 ≤ d) (hh : 1 ≤ h) {φ : Fin d → ℕ → ℝ} {Φ : Fin h → ℕ → ℕ}
    (hφ_pos : ∀ i u, 0 < φ i u) (hφ_zero : ∀ i, Tendsto (φ i) atTop (𝓝 0))
    (hΦ_pos : ∀ k, ∀ u ≥ 1, 1 ≤ Φ k u)
    (hfreq : ∃ᶠ u in atTop, 1 ≤ (∏ i, φ i u) * (∏ k, (Φ k u : ℝ))) :
    volume (linearFormsLimsupSet φ Φ) = 1 := by
  have hφ_le1 : ∀ᶠ u in atTop, ∀ i : Fin d, φ i u ≤ 1 :=
    Filter.eventually_all.mpr fun i ↦ (hφ_zero i).eventually (ge_mem_nhds zero_lt_one)
  have hgood : ∃ᶠ u in atTop,
      1 ≤ u ∧ (∀ i : Fin d, φ i u ≤ 1) ∧ 1 ≤ (∏ i, φ i u) * (∏ k, (Φ k u : ℝ)) :=
    (hfreq.and_eventually ((eventually_ge_atTop 1).and hφ_le1)).mono fun _ h ↦
      ⟨h.2.1, h.2.2, h.1⟩
  have heq : linearFormsLimsupSet φ Φ = Set.Icc (0 : Fin d → Fin h → ℝ) 1 := by
    refine Set.Subset.antisymm (fun _ hA ↦ hA.1) fun A hA ↦
      ⟨hA, nat_set_infinite_iff.mpr fun N ↦ ?_⟩
    obtain ⟨u, huN, hu1, hφ1, hprod⟩ := Filter.frequently_atTop.mp hgood N
    obtain ⟨q, p, hq0, hlin, hq_le⟩ := exists_ne_zero_int_linear_forms_lt
      (Nat.pos_of_ne_zero (by omega)) (Nat.pos_of_ne_zero (by omega)) A
      (fun i ↦ φ i u) (fun k ↦ (Φ k u : ℝ)) (fun i ↦ hφ_pos i u) hφ1
      (fun k ↦ by exact_mod_cast hΦ_pos k u hu1) hprod
    refine ⟨u, huN, hu1, q, hq0, fun i ↦ distToInt_lt_iff.mpr ⟨p i, hlin i⟩, fun k ↦ ?_⟩
    have hk := hq_le k
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hk
    exact_mod_cast hk
  rw [heq, volume_Icc_unitMatrix]

private lemma not_summable_geom_of_not_summable_linearForms {d h : ℕ}
    {φ : Fin d → ℕ → ℝ} {Φ : Fin h → ℕ → ℕ}
    (hφ_pos : ∀ i u, 0 < φ i u) (hφ_anti : ∀ i, Antitone (φ i))
    (hΦ_mono : ∀ k, MonotoneOn (Φ k) (Set.Ici 1))
    {M : ℕ} (hM : 1 < M) {c₂ : ℝ} (hc₂ : 1 < c₂)
    (hΦ_up : ∀ᶠ n in atTop, ∀ k, (Φ k (M ^ (n + 1)) : ℝ) ≤ c₂ * (Φ k (M ^ n) : ℝ))
    (hdiv : ¬ Summable fun q : ℕ ↦
      ((q + 1 : ℕ) : ℝ)⁻¹ * (∏ i, φ i (q + 1)) * (∏ k, (Φ k (q + 1) : ℝ))) :
    ¬ Summable fun t : ℕ ↦ (∏ i, φ i (M ^ t)) * (∏ k, (Φ k (M ^ t) : ℝ)) := by
  intro hs
  apply hdiv
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hΦ_up
  let g (m : ℕ) : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹ * (∏ i, φ i (m + 1)) * (∏ k, (Φ k (m + 1) : ℝ))
  let a (t : ℕ) : ℝ := (∏ i, φ i (M ^ t)) * (∏ k, (Φ k (M ^ t) : ℝ))
  have hg_nn : ∀ m, 0 ≤ g m := fun m ↦ mul_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun i _ ↦ (hφ_pos i _).le)) (by positivity)
  have ha_nn : ∀ t, 0 ≤ a t := fun t ↦ mul_nonneg
    (Finset.prod_nonneg fun i _ ↦ (hφ_pos i _).le) (by positivity)
  have hc₂_pos : 0 < c₂ := zero_lt_one.trans hc₂
  have hM_sub_nn : (0 : ℝ) ≤ (M : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    linarith
  have hblock : ∀ t ≥ n₀, ∑ m ∈ Finset.Ico (M ^ t - 1) (M ^ (t + 1) - 1), g m ≤
      ((M : ℝ) - 1) * c₂ ^ h * a t := fun t ht ↦ by
    have hMt1 : 1 ≤ M ^ t := Nat.one_le_pow t M (by omega)
    have hMt1_pos : (0 : ℝ) < ((M ^ t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M ^ t)
    have hterm : ∀ m ∈ Finset.Ico (M ^ t - 1) (M ^ (t + 1) - 1),
        g m ≤ ((M ^ t : ℕ) : ℝ)⁻¹ * c₂ ^ h * a t := fun m hm ↦ by
      have hm_lo : M ^ t ≤ m + 1 := by
        have := (Finset.mem_Ico.mp hm).1; omega
      have hm_hi : m + 1 ≤ M ^ (t + 1) := by
        have := (Finset.mem_Ico.mp hm).2; have := Nat.one_le_pow (t + 1) M (by omega); omega
      have hinv : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ ((M ^ t : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ hMt1_pos (by exact_mod_cast hm_lo)
      have hφ_le : (∏ i, φ i (m + 1)) ≤ ∏ i, φ i (M ^ t) :=
        Finset.prod_le_prod₀ (fun i _ ↦ (hφ_pos i _).le) (fun i _ ↦ hφ_anti i hm_lo)
      have hΦ_le : (∏ k, (Φ k (m + 1) : ℝ)) ≤ c₂ ^ h * ∏ k, (Φ k (M ^ t) : ℝ) := by
        calc (∏ k, (Φ k (m + 1) : ℝ))
            ≤ ∏ k, (Φ k (M ^ (t + 1)) : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun k _ ↦
                Nat.cast_le.mpr (hΦ_mono k (Nat.succ_pos m)
                  (Nat.one_le_pow (t + 1) M (by omega)) hm_hi)
          _ ≤ ∏ k : Fin h, (c₂ * (Φ k (M ^ t) : ℝ)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun k _ ↦ hn₀ t ht k
          _ = c₂ ^ h * ∏ k, (Φ k (M ^ t) : ℝ) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc g m = ((m + 1 : ℕ) : ℝ)⁻¹ * (∏ i, φ i (m + 1)) * (∏ k, (Φ k (m + 1) : ℝ)) := rfl
        _ ≤ ((M ^ t : ℕ) : ℝ)⁻¹ * (∏ i, φ i (M ^ t)) * (c₂ ^ h * ∏ k, (Φ k (M ^ t) : ℝ)) :=
            mul_le_mul (mul_le_mul hinv hφ_le (Finset.prod_nonneg fun i _ ↦ (hφ_pos i _).le)
              (by positivity)) hΦ_le (by positivity)
              (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ (hφ_pos i _).le))
        _ = ((M ^ t : ℕ) : ℝ)⁻¹ * c₂ ^ h * a t := by dsimp only [a]; ring
    have hcard : ((Finset.Ico (M ^ t - 1) (M ^ (t + 1) - 1)).card : ℝ) =
        ((M : ℝ) - 1) * ((M ^ t : ℕ) : ℝ) := by
      rw [Nat.card_Ico]
      have hpow : M ^ (t + 1) = M * M ^ t := pow_succ' M t
      have hsub_eq : (M ^ (t + 1) - 1) - (M ^ t - 1) = (M - 1) * M ^ t := by
        rw [hpow, Nat.sub_mul, one_mul]
        have hle : M ^ t ≤ M * M ^ t := Nat.le_mul_of_pos_left _ (by omega)
        omega
      rw [hsub_eq, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    calc ∑ m ∈ Finset.Ico (M ^ t - 1) (M ^ (t + 1) - 1), g m
        ≤ ∑ _m ∈ Finset.Ico (M ^ t - 1) (M ^ (t + 1) - 1),
            (((M ^ t : ℕ) : ℝ)⁻¹ * c₂ ^ h * a t) := Finset.sum_le_sum hterm
      _ = ((M : ℝ) - 1) * ((M ^ t : ℕ) : ℝ) * (((M ^ t : ℕ) : ℝ)⁻¹ * c₂ ^ h * a t) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = ((M : ℝ) - 1) * c₂ ^ h * a t := by
          have hne : ((M ^ t : ℕ) : ℝ) ≠ 0 := hMt1_pos.ne'
          field_simp [hne]
  have htele : ∀ k : ℕ, ∑ m ∈ Finset.range (M ^ (n₀ + k) - 1), g m =
      (∑ m ∈ Finset.range (M ^ n₀ - 1), g m) +
        ∑ t ∈ Finset.Ico n₀ (n₀ + k), ∑ m ∈ Finset.Ico (M ^ t - 1) (M ^ (t + 1) - 1), g m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hle_pow : M ^ (n₀ + k) - 1 ≤ M ^ (n₀ + k + 1) - 1 :=
        Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (by omega)) 1
      have hico : Finset.Ico n₀ (n₀ + (k + 1)) = insert (n₀ + k) (Finset.Ico n₀ (n₀ + k)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp), add_comm (∑ m ∈ Finset.Ico _ _, g m),
        ← add_assoc (∑ m ∈ Finset.range (M ^ n₀ - 1), g m), ← ih, ← Nat.add_assoc,
        Finset.sum_range_add_sum_Ico g hle_pow]
  refine summable_of_sum_range_le hg_nn (c := (∑ m ∈ Finset.range (M ^ n₀ - 1), g m) +
    ((M : ℝ) - 1) * c₂ ^ h * (∑' t, a t)) fun N ↦ ?_
  have hN_le : N ≤ M ^ (n₀ + (N + 1)) - 1 := by
    have h1 : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (N + 1) ≤ M ^ (N + 1) := Nat.pow_le_pow_left (by omega) (N + 1)
    have h3 : M ^ (N + 1) ≤ M ^ (n₀ + (N + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
    omega
  calc ∑ m ∈ Finset.range N, g m
      ≤ ∑ m ∈ Finset.range (M ^ (n₀ + (N + 1)) - 1), g m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_le) fun _ _ _ ↦ hg_nn _
    _ = (∑ m ∈ Finset.range (M ^ n₀ - 1), g m) +
          ∑ t ∈ Finset.Ico n₀ (n₀ + (N + 1)),
            ∑ m ∈ Finset.Ico (M ^ t - 1) (M ^ (t + 1) - 1), g m := htele (N + 1)
    _ ≤ (∑ m ∈ Finset.range (M ^ n₀ - 1), g m) +
          ∑ t ∈ Finset.Ico n₀ (n₀ + (N + 1)), (((M : ℝ) - 1) * c₂ ^ h * a t) :=
        add_le_add le_rfl (Finset.sum_le_sum fun t ht ↦ hblock t (Finset.mem_Ico.mp ht).1)
    _ = (∑ m ∈ Finset.range (M ^ n₀ - 1), g m) +
          ((M : ℝ) - 1) * c₂ ^ h * ∑ t ∈ Finset.Ico n₀ (n₀ + (N + 1)), a t := by
        rw [← Finset.mul_sum]
    _ ≤ (∑ m ∈ Finset.range (M ^ n₀ - 1), g m) + ((M : ℝ) - 1) * c₂ ^ h * ∑' t, a t :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (hs.sum_le_tsum _ fun t _ ↦ ha_nn t) (mul_nonneg hM_sub_nn (by positivity)))

private lemma linearFormsRho_pos {d h : ℕ} (hh : 1 ≤ h)
    {φ : Fin d → ℕ → ℝ} {Φ : Fin h → ℕ → ℕ}
    (hΦ_pos : ∀ k, ∀ u ≥ 1, 1 ≤ Φ k u) (i : Fin d) (t : ℝ) :
    0 < linearFormsRho φ Φ i t := by
  let k₀ : Fin h := ⟨0, hh⟩
  let u : ℕ := max 1 ⌊t⌋₊
  have hu1 : 1 ≤ u := le_max_left 1 ⌊t⌋₊
  have hS_pos : (0 : ℝ) < ((Finset.univ.sup fun k ↦ Φ k u : ℕ) : ℝ) := by
    have : 1 ≤ Finset.univ.sup fun k ↦ Φ k u :=
      (hΦ_pos k₀ u hu1).trans (Finset.le_sup (f := fun k ↦ Φ k u) (Finset.mem_univ k₀))
    exact_mod_cast (Nat.succ_le_iff.mp this)
  have hK_pos : (0 : ℝ) < (linearFormsCutoff d h : ℝ) := by
    rw [linearFormsCutoff_def]
    exact_mod_cast (by omega : 0 < 4 * h * 3 ^ h * (4 * max 1 h) ^ d + 2)
  have hrt_pos : 0 < linearFormsRhoTilde φ Φ i u := by
    rw [linearFormsRhoTilde_def]
    by_cases hcond : 1 ≤ d ∧ (∀ j, 0 < φ j u ∧ φ j u ≤ 1) ∧
        (∏ j, φ j u ≤ (∏ k, (Φ k u : ℝ))⁻¹) ∧ (∏ k, (Φ k u : ℝ))⁻¹ ≤ 1
    · exact (waterFillVec_spec hcond.1 (fun j ↦ (hcond.2.1 j).1) (fun j ↦ (hcond.2.1 j).2)
        hcond.2.2.1 hcond.2.2.2).1 i
    · rw [waterFillVec_def, dite_eq_right_of_eq_false (eq_false hcond)]; exact zero_lt_one
  rw [linearFormsRho_def]
  exact div_pos (mul_pos hK_pos hrt_pos) hS_pos

private lemma coord_ball_subset_of_pi_ball_subset {d h : ℕ} {x : Fin d → UnitCube h}
    {δ r : ℝ} (hr : 0 < r) (hrδ : r ≤ δ)
    (hsub : Metric.ball x δ ⊆ Set.univ.pi fun _ : Fin d ↦ unitCubeInterior h) (i : Fin d) :
    Metric.ball (x i) r ⊆ unitCubeInterior h := by
  classical
  intro y hy
  have hupd : Function.update x i y ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff (hr.trans_le hrδ)]
    intro j
    by_cases hj : j = i
    · subst hj; simpa using (Metric.mem_ball.mp hy).trans_le hrδ
    · simp [hj, hr.trans_le hrδ]
  simpa using hsub hupd i (Set.mem_univ i)

private lemma measure_pi_unitCubeInterior_compl_eq_zero (d h : ℕ) :
    Measure.pi (fun _ : Fin d ↦ unitCubeSubtypeMeasure h)
      (Set.univ.pi fun _ : Fin d ↦ unitCubeInterior h)ᶜ = 0 := by
  let μ_pi := Measure.pi (fun _ : Fin d ↦ unitCubeSubtypeMeasure h)
  let U_prod : Set (Fin d → UnitCube h) := Set.univ.pi fun _ : Fin d ↦ unitCubeInterior h
  have hU_meas : MeasurableSet U_prod :=
    MeasurableSet.univ_pi fun _ ↦ (isOpen_unitCubeInterior h).measurableSet
  have hcoord : unitCubeSubtypeMeasure h (unitCubeInterior h) = 1 := by
    have hsum := measure_add_measure_compl (μ := unitCubeSubtypeMeasure h)
      (isOpen_unitCubeInterior h).measurableSet
    rw [unitCubeSubtypeMeasure_compl_interior_eq_zero, add_zero, measure_univ] at hsum
    exact hsum
  have hU_one : μ_pi U_prod = 1 := by
    dsimp only [μ_pi, U_prod]
    rw [Measure.pi_pi]
    simp [hcoord]
  rw [measure_compl hU_meas (measure_ne_top μ_pi U_prod), measure_univ, hU_one, tsub_self]

private lemma isLocallyDoublingOn_pi_unitCubeInterior (d h : ℕ) :
    IsLocallyDoublingOn (Measure.pi (fun _ : Fin d ↦ unitCubeSubtypeMeasure h))
      (Set.univ.pi fun _ : Fin d ↦ unitCubeInterior h) := by
  let μ_pi := Measure.pi (fun _ : Fin d ↦ unitCubeSubtypeMeasure h)
  let U_prod : Set (Fin d → UnitCube h) := Set.univ.pi fun _ : Fin d ↦ unitCubeInterior h
  have hU_open : IsOpen U_prod := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_unitCubeInterior h
  refine ⟨(2 : ℝ) ^ (d * h), by positivity, fun x hx ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open x hx
  refine ⟨δ / 4, by positivity, fun r hr hr_le ↦ ?_⟩
  have h2r_pos : 0 < 2 * r := mul_pos zero_lt_two hr
  have h2r_le : 2 * r ≤ δ := by linarith
  have hsub2 : ∀ i : Fin d, Metric.ball (x i) (2 * r) ⊆ unitCubeInterior h :=
    coord_ball_subset_of_pi_ball_subset h2r_pos h2r_le hδ_sub
  have hsub1 : ∀ i : Fin d, Metric.ball (x i) r ⊆ unitCubeInterior h := fun i ↦
    (Metric.ball_subset_ball (by linarith)).trans (hsub2 i)
  have hvol2 : μ_pi (Metric.ball x (2 * r)) = ENNReal.ofReal ((2 * (2 * r)) ^ (d * h)) := by
    dsimp only [μ_pi]
    rw [ball_eq_rectBall h2r_pos, measure_pi_rectBall]
    simp_rw [fun i ↦ unitCubeSubtypeMeasure_ball_eq h2r_pos (hsub2 i)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm h d]
  have hvol1 : μ_pi (Metric.ball x r) = ENNReal.ofReal ((2 * r) ^ (d * h)) := by
    dsimp only [μ_pi]
    rw [ball_eq_rectBall hr, measure_pi_rectBall]
    simp_rw [fun i ↦ unitCubeSubtypeMeasure_ball_eq hr (hsub1 i)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm h d]
  rw [hvol2, hvol1, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]

end LinearFormsHelpers

/-! ### Theorem 2.7: Weighted Systems of Linear Forms -/

section WeightedLinearFormsTheorem

/-- **Theorem 2.7, divergence half**: under `1 ≤ d`, `1 ≤ h`, positive
antitone `φ_i → 0`, monotone `Φ_k ≥ 1` with two-sided `M`-adic geometric growth (`M > 1`,
`c₁, c₂ > 1`), and divergence of `∑_{q ≥ 1} q⁻¹ (∏_i φ_i(q)) (∏_k Φ_k(q))`, the weighted
linear-forms limsup set `W(φ, Φ)` has Lebesgue measure `1`. -/
theorem volume_linearFormsLimsupSet_eq_one {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    {φ : Fin d → ℕ → ℝ} {Φ : Fin h → ℕ → ℕ}
    (hφ_pos : ∀ i u, 0 < φ i u) (hφ_anti : ∀ i, Antitone (φ i))
    (hφ_zero : ∀ i, Tendsto (φ i) atTop (𝓝 0))
    (hΦ_pos : ∀ k, ∀ u ≥ 1, 1 ≤ Φ k u) (hΦ_mono : ∀ k, MonotoneOn (Φ k) (Set.Ici 1))
    (hΦ_reg : ∃ M : ℕ, 1 < M ∧ ∃ c₁ c₂ : ℝ, 1 < c₁ ∧ 1 < c₂ ∧
      ∀ᶠ n in atTop, ∀ k,
        c₁ * (Φ k (M ^ n) : ℝ) ≤ (Φ k (M ^ (n + 1)) : ℝ) ∧
          (Φ k (M ^ (n + 1)) : ℝ) ≤ c₂ * (Φ k (M ^ n) : ℝ))
    (hdiv : ¬ Summable fun q : ℕ ↦
      ((q + 1 : ℕ) : ℝ)⁻¹ * (∏ i, φ i (q + 1)) * (∏ k, (Φ k (q + 1) : ℝ))) :
    volume (linearFormsLimsupSet φ Φ) = 1 := by
  by_cases hg2 : ∀ᶠ u in atTop, (∏ i, φ i u) * (∏ k, (Φ k u : ℝ)) ≤ 1
  · obtain ⟨M, hM, c₁, c₂, hc₁, hc₂, hreg⟩ := hΦ_reg
    have hΦ_low : ∀ᶠ n in atTop, ∀ k, c₁ * (Φ k (M ^ n) : ℝ) ≤ (Φ k (M ^ (n + 1)) : ℝ) :=
      hreg.mono fun _ hn k ↦ (hn k).1
    have hΦ_up : ∀ᶠ n in atTop, ∀ k, (Φ k (M ^ (n + 1)) : ℝ) ≤ c₂ * (Φ k (M ^ n) : ℝ) :=
      hreg.mono fun _ hn k ↦ (hn k).2
    have hΦ_top : ∀ k, Tendsto (Φ k) atTop atTop :=
      tendsto_phi_atTop_of_geom_growth hΦ_pos hΦ_mono hM hc₁ hΦ_low
    have hdiv_geom : ¬ Summable fun t : ℕ ↦ (∏ i, φ i (M ^ t)) * (∏ k, (Φ k (M ^ t) : ℝ)) :=
      not_summable_geom_of_not_summable_linearForms hφ_pos hφ_anti hΦ_mono hM hc₂ hΦ_up hdiv
    obtain ⟨hψ_anti, hψ_pos_all, hρ_zero_all, hψρ_prop, hrect_sub⟩ :=
      linearFormsPsi_and_rho_properties hd hh hφ_pos hφ_anti hΦ_pos hΦ_mono hΦ_top
    have hlam := isTupleLambdaRegular_linearFormsPsi hh hφ_pos hφ_anti hΦ_pos hM hc₁ hΦ_low
    obtain ⟨s, _hs1, hℓ_top, _hℓ_le_u, hUb⟩ :=
      isRectUbiquitous_linearForms hd hh hφ_pos hφ_zero hΦ_pos hΦ_mono hM hc₁ hΦ_low hg2
    obtain ⟨c_ub, hc_ub, hUb'⟩ := isRectUbiquitous_iff.mp hUb
    let ℓ : ℕ → ℝ := fun n ↦ ((M ^ (n - s) : ℕ) : ℝ)
    let u : ℕ → ℝ := fun n ↦ ((M ^ n : ℕ) : ℝ)
    let μ : Fin d → Measure (UnitCube h) := fun _ ↦ unitCubeSubtypeMeasure h
    let U_prod : Set (Fin d → UnitCube h) := Set.univ.pi fun _ : Fin d ↦ unitCubeInterior h
    have hMn_top : Tendsto (fun n : ℕ ↦ M ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hM
    have hφ_le1_ev : ∀ᶠ m in atTop, ∀ i : Fin d, φ i m ≤ 1 :=
      Filter.eventually_all.mpr fun i ↦ (hφ_zero i).eventually (ge_mem_nhds zero_lt_one)
    have hgood_n : ∀ᶠ n in atTop,
        (∀ i : Fin d, φ i (M ^ n) ≤ 1) ∧
          (∏ i, φ i (M ^ n)) * (∏ k, (Φ k (M ^ n) : ℝ)) ≤ 1 :=
      (hMn_top.eventually hφ_le1_ev).and (hMn_top.eventually hg2)
    have hψ_le_ρ : ∀ᶠ n in atTop, ∀ i : Fin d,
        linearFormsPsi φ Φ i (u n) ≤ linearFormsRho φ Φ i (u n) :=
      hgood_n.mono fun n ⟨hφ1, hg2n⟩ ↦
        (hψρ_prop (Nat.one_le_pow n M (by omega)) hφ1 hg2n).1
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    have hexp1 : (h : ℝ) * (1 - ((h : ℝ) - 1) / (h : ℝ)) = 1 := by
      field_simp [hh_pos.ne']; ring
    have hdiv_ratio : ¬ Summable fun n : ℕ ↦ ∏ i : Fin d,
        (linearFormsPsi φ Φ i (u n) / linearFormsRho φ Φ i (u n)) ^
          ((h : ℝ) * (1 - ((h : ℝ) - 1) / (h : ℝ))) := by
      intro hsum_r
      apply hdiv_geom
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hgood_n
      let c_fac : ℝ := ((h : ℝ) * (linearFormsCutoff d h : ℝ)) ^ (-(d : ℤ))
      have hK_pos : (0 : ℝ) < (linearFormsCutoff d h : ℝ) := by
        rw [linearFormsCutoff_def]
        exact_mod_cast (by omega : 0 < 4 * h * 3 ^ h * (4 * max 1 h) ^ d + 2)
      have hc_fac_pos : 0 < c_fac := zpow_pos (mul_pos hh_pos hK_pos) _
      rw [← summable_nat_add_iff N₀] at hsum_r ⊢
      have heq_shift : (fun n : ℕ ↦
          (∏ i, φ i (M ^ (n + N₀))) * (∏ k, (Φ k (M ^ (n + N₀)) : ℝ))) =
          fun n : ℕ ↦ c_fac⁻¹ * (∏ i : Fin d,
            (linearFormsPsi φ Φ i (u (n + N₀)) / linearFormsRho φ Φ i (u (n + N₀))) ^
              ((h : ℝ) * (1 - ((h : ℝ) - 1) / (h : ℝ)))) := by
        ext n
        obtain ⟨hφ1, hg2n⟩ := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
        have hprod_eq := (hψρ_prop (Nat.one_le_pow (n + N₀) M (by omega)) hφ1 hg2n).2
        simp_rw [hexp1, Real.rpow_one]
        rw [hprod_eq, mul_assoc, ← mul_assoc c_fac⁻¹, inv_mul_cancel₀ hc_fac_pos.ne', one_mul]
      rw [heq_shift]
      exact hsum_r.mul_left c_fac⁻¹
    obtain ⟨hC_ahl1, hAhl_raw⟩ := local_ahlfors_unitCubeSubtypeMeasure h
    obtain ⟨hκ0, hκ1, hc_sc_pos, hSc_raw⟩ := local_kappaScaling_unitCubeHyperplane hh
    obtain ⟨c_dens, hc_dens, hdens_core⟩ := exists_pos_ball_density_limsup_rectNeighborhood
      (d := d) (X := fun _ ↦ UnitCube h) (μ := μ)
      (R := linearFormsResonantSet d h) (β := linearFormsWeight Φ) (ℓ := ℓ) (u := u)
      (ρ := linearFormsRho φ Φ) (ψ := linearFormsPsi φ Φ)
      (δ := fun _ ↦ (h : ℝ)) (κ := fun _ ↦ ((h : ℝ) - 1) / (h : ℝ))
      (U := fun _ ↦ unitCubeInterior h)
      (C_ahl := (2 : ℝ) ^ h) (r_ahl := 1) (r_sc := 1) (c_ub := c_ub) (lam := c₁⁻¹)
      (zero_lt_one.trans_le hC_ahl1) zero_lt_one hc_sc_pos zero_lt_one hc_ub
      (fun _ ↦ Nat.cast_nonneg h) (fun _ ↦ hκ0) (fun _ ↦ hκ1)
      (fun _ x hx r hr hsub _ ↦ hAhl_raw x hx r hr hsub)
      (fun i α x hx r ε hε hεr hsub _ ↦ hSc_raw α.2.1 (α.1.2 i) x hx r ε hε hεr hsub)
      (fun x r hr _ ↦ hUb' x r hr)
      (fun i n ↦ linearFormsRho_pos hh hΦ_pos i (u n))
      (fun i n ↦ hψ_pos_all i (u n))
      (fun i ↦ (hρ_zero_all i).comp (tendsto_natCast_atTop_atTop.comp hMn_top))
      hψ_le_ρ (Or.inr hlam) hdiv_ratio
    let G : ℕ → Set (Fin d → UnitCube h) := fun n ↦
      ⋃ α ∈ rectStageIndex (linearFormsWeight Φ) ℓ u n,
        rectNeighborhood (linearFormsResonantSet d h α) (fun i ↦ linearFormsPsi φ Φ i (u n))
    let E : Set (Fin d → UnitCube h) := Filter.limsup G atTop
    have hE_meas : MeasurableSet E := by
      dsimp only [E, G]
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      simp only [iInf_eq_iInter, iSup_eq_iUnion]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
        (isOpen_biUnion fun α _ ↦ isOpen_rectNeighborhood _ _).measurableSet
    have : BorelSpace (Fin d → UnitCube h) := Pi.borelSpace
    have hU_open : IsOpen U_prod :=
      isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_unitCubeInterior h
    have hE_one : Measure.pi μ E = 1 := by
      refine measure_eq_one_of_forall_pos_density
        (measure_pi_unitCubeInterior_compl_eq_zero d h)
        (isLocallyDoublingOn_pi_unitCubeInterior d h)
        hE_meas.nullMeasurableSet hc_dens fun x hx ↦ ?_
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open x hx
      refine ⟨min (δ / 4) (1 / 2), lt_min (by positivity) (by norm_num), fun r hr hr_le ↦ ?_⟩
      have hr_lt1 : r < min (1 : ℝ) 1 := by
        rw [min_self]; exact (hr_le.trans (min_le_right _ _)).trans_lt (by norm_num)
      have h2r_le : 2 * r ≤ δ := by linarith [hr_le.trans (min_le_left _ _)]
      have hsub2 : ∀ i : Fin d, Metric.ball (x i) (2 * r) ⊆ unitCubeInterior h :=
        coord_ball_subset_of_pi_ball_subset (mul_pos zero_lt_two hr) h2r_le hδ_sub
      have hstep := hdens_core x r hr hr_lt1 hsub2
      rwa [limsup_inter_const, Set.inter_comm] at hstep
    have hE_sub : E ⊆ {A : Fin d → UnitCube h | (fun i ↦ (A i).1) ∈ linearFormsLimsupSet φ Φ} := by
      have h1 := limsup_rectNeighborhood_subset_rectLimsupSet_of_Ioi
        (R := linearFormsResonantSet d h) (β := linearFormsWeight Φ)
        (ψ := linearFormsPsi φ Φ) (u := u) Set.univ hℓ_top
        (fun i ↦ (hψ_anti i).antitoneOn (Set.Ioi 0))
      intro A hA
      exact hrect_sub A (h1 (by simpa only [Set.univ_inter] using hA)).1
    have hpre_one : Measure.pi μ
        {A : Fin d → UnitCube h | (fun i ↦ (A i).1) ∈ linearFormsLimsupSet φ Φ} = 1 :=
      le_antisymm (prob_le_one (μ := Measure.pi μ)) (hE_one ▸ measure_mono hE_sub)
    have hsub_icc : linearFormsLimsupSet φ Φ ⊆ Set.Icc (0 : Fin d → Fin h → ℝ) 1 :=
      fun _ hA ↦ hA.1
    rw [measure_pi_unitCubeSubtypeMeasure_preimage (measurableSet_linearFormsLimsupSet φ Φ),
      Set.inter_eq_left.mpr hsub_icc] at hpre_one
    exact hpre_one
  · have hfreq : ∃ᶠ u in atTop, 1 ≤ (∏ i, φ i u) * (∏ k, (Φ k u : ℝ)) := by
      rw [Filter.Frequently]
      intro hev
      exact hg2 (hev.mono fun u hu ↦ le_of_not_ge hu)
    exact volume_linearFormsLimsupSet_eq_one_of_frequently_ge_one hd hh hφ_pos hφ_zero hΦ_pos hfreq

/-- **Theorem 2.7, full zero-one dichotomy**: under `1 ≤ d`, `1 ≤ h`, positive
antitone `φ_i → 0`, and monotone `Φ_k ≥ 1` with two-sided `M`-adic geometric growth (`M > 1`,
`c₁, c₂ > 1`), the Lebesgue measure of `W(φ, Φ)` is `0` or `1` according to convergence or
divergence of `∑_{q ≥ 1} q⁻¹ (∏_i φ_i(q)) (∏_k Φ_k(q))`. -/
theorem volume_linearFormsLimsupSet_zero_or_one {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    {φ : Fin d → ℕ → ℝ} {Φ : Fin h → ℕ → ℕ}
    (hφ_pos : ∀ i u, 0 < φ i u) (hφ_anti : ∀ i, Antitone (φ i))
    (hφ_zero : ∀ i, Tendsto (φ i) atTop (𝓝 0))
    (hΦ_pos : ∀ k, ∀ u ≥ 1, 1 ≤ Φ k u) (hΦ_mono : ∀ k, MonotoneOn (Φ k) (Set.Ici 1))
    (hΦ_reg : ∃ M : ℕ, 1 < M ∧ ∃ c₁ c₂ : ℝ, 1 < c₁ ∧ 1 < c₂ ∧
      ∀ᶠ n in atTop, ∀ k,
        c₁ * (Φ k (M ^ n) : ℝ) ≤ (Φ k (M ^ (n + 1)) : ℝ) ∧
          (Φ k (M ^ (n + 1)) : ℝ) ≤ c₂ * (Φ k (M ^ n) : ℝ)) :
    (volume (linearFormsLimsupSet φ Φ) = 0 ↔
      Summable fun q : ℕ ↦
        ((q + 1 : ℕ) : ℝ)⁻¹ * (∏ i, φ i (q + 1)) * (∏ k, (Φ k (q + 1) : ℝ))) ∧
    (volume (linearFormsLimsupSet φ Φ) = 1 ↔
      ¬ Summable fun q : ℕ ↦
        ((q + 1 : ℕ) : ℝ)⁻¹ * (∏ i, φ i (q + 1)) * (∏ k, (Φ k (q + 1) : ℝ))) := by
  have h0 : Summable (fun q : ℕ ↦
      ((q + 1 : ℕ) : ℝ)⁻¹ * (∏ i, φ i (q + 1)) * (∏ k, (Φ k (q + 1) : ℝ))) →
      volume (linearFormsLimsupSet φ Φ) = 0 := fun hs ↦ by
    obtain ⟨M, hM, _, c₂, _, hc₂, hreg⟩ := hΦ_reg
    exact volume_linearFormsLimsupSet_eq_zero hh hφ_pos hφ_anti hΦ_pos hΦ_mono
      ⟨M, hM, c₂, hc₂, hreg.mono fun _ hn k ↦ (hn k).2⟩ hs
  have h1 : ¬ Summable (fun q : ℕ ↦
      ((q + 1 : ℕ) : ℝ)⁻¹ * (∏ i, φ i (q + 1)) * (∏ k, (Φ k (q + 1) : ℝ))) →
      volume (linearFormsLimsupSet φ Φ) = 1 :=
    volume_linearFormsLimsupSet_eq_one hd hh hφ_pos hφ_anti hφ_zero hΦ_pos hΦ_mono hΦ_reg
  refine ⟨⟨fun hv ↦ by_contra fun hns ↦ by rw [h1 hns] at hv; exact one_ne_zero hv, h0⟩,
    ⟨fun hv hs ↦ by rw [h0 hs] at hv; exact zero_ne_one hv, h1⟩⟩

end WeightedLinearFormsTheorem

/-! ### Corollary 1.4: Classical Khintchine–Groshev Theorem -/

section KhintchineGroshevTheorem

private lemma phiGenInv_id_eq {m : ℕ} (hm : 1 ≤ m) : phiGenInv id m = m := by
  rw [phiGenInv_def]
  exact le_antisymm (Nat.sInf_le ⟨hm, le_rfl⟩) (le_csInf ⟨m, hm, le_rfl⟩ fun _ hu ↦ hu.2)

/-- Identification of `linearFormsLimsupSet (fun _ ↦ ψ) (fun _ ↦ id)` with
`khintchineGroshevLimsupSet d h ψ` whenever `1 ≤ h` and `ψ` is positive, antitone, and tends to
`0`. -/
theorem linearFormsLimsupSet_const_id_eq_khintchineGroshevLimsupSet {d h : ℕ} (hh : 1 ≤ h)
    {ψ : ℕ → ℝ} (hψ_pos : ∀ q, 0 < ψ q) (hψ_anti : Antitone ψ)
    (hψ_zero : Tendsto ψ atTop (𝓝 0)) :
    linearFormsLimsupSet (fun _ : Fin d ↦ ψ) (fun _ : Fin h ↦ id) =
      khintchineGroshevLimsupSet d h ψ := by
  rw [linearFormsLimsupSet_eq_qLimsup (Φ := fun _ : Fin h ↦ id) hh
    (fun _ ↦ hψ_pos) (fun _ ↦ hψ_anti) (fun _ ↦ hψ_zero)
    (fun _ _ hu ↦ hu) (fun _ _ _ _ _ hle ↦ hle) (fun _ ↦ tendsto_id)]
  have hsup_eq : ∀ q : Fin h → ℤ, q ≠ 0 →
      (Finset.univ.sup fun k ↦ phiGenInv id (posIntAbs (q k))) =
        Finset.univ.sup fun k ↦ (q k).natAbs := fun q hq0 ↦ by
    obtain ⟨k₁, hk₁⟩ := Function.ne_iff.mp hq0
    have hsup_ge1 : 1 ≤ Finset.univ.sup fun k ↦ (q k).natAbs :=
      (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hk₁)).trans
        (Finset.le_sup (f := fun k ↦ (q k).natAbs) (Finset.mem_univ k₁))
    refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) (Finset.sup_le fun k _ ↦ ?_)
    · rw [phiGenInv_id_eq (one_le_posIntAbs (q k)), posIntAbs_def]
      exact max_le hsup_ge1 (Finset.le_sup (f := fun j ↦ (q j).natAbs) (Finset.mem_univ k))
    · exact (natAbs_le_posIntAbs (q k)).trans <| by
        rw [← phiGenInv_id_eq (one_le_posIntAbs (q k))]
        exact Finset.le_sup (f := fun j ↦ phiGenInv id (posIntAbs (q j))) (Finset.mem_univ k)
  ext A
  simp only [mem_khintchineGroshevLimsupSet_iff, Set.mem_sep_iff]
  refine and_congr_right fun _ ↦ ?_
  have hset_eq : {q : Fin h → ℤ | q ≠ 0 ∧ ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) <
      ψ (Finset.univ.sup fun k ↦ phiGenInv id (posIntAbs (q k)))} =
      {q : Fin h → ℤ | ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) <
        ψ (Finset.univ.sup fun k ↦ (q k).natAbs)} \ {(0 : Fin h → ℤ)} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hq0, hdist⟩
      exact ⟨fun i ↦ by simpa [hsup_eq q hq0] using hdist i, hq0⟩
    · rintro ⟨hdist, hq0⟩
      exact ⟨hq0, fun i ↦ by simpa [hsup_eq q hq0] using hdist i⟩
  rw [hset_eq]
  exact ⟨fun hinf ↦ hinf.mono Set.sdiff_subset, fun hinf ↦ hinf.sdiff (Set.finite_singleton 0)⟩

private lemma khintchineGroshev_series_eq_linearForms {d h : ℕ} (hh : 1 ≤ h) (ψ : ℕ → ℝ) :
    (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ)⁻¹ * (∏ _i : Fin d, ψ (q + 1)) *
        (∏ _k : Fin h, ((q + 1 : ℕ) : ℝ))) =
      fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (h - 1) * (ψ (q + 1)) ^ d := by
  ext q
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hq_ne : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpow : ((q + 1 : ℕ) : ℝ) ^ h = ((q + 1 : ℕ) : ℝ) ^ (h - 1) * ((q + 1 : ℕ) : ℝ) := by
    conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ]
  rw [hpow]
  field_simp [hq_ne]

private lemma tendsto_zero_of_summable_khintchineGroshev {d h : ℕ} (hd : 1 ≤ d) {ψ : ℕ → ℝ}
    (hψ_pos : ∀ q, 0 < ψ q)
    (hsumm : Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (h - 1) * (ψ (q + 1)) ^ d) :
    Tendsto ψ atTop (𝓝 0) := by
  have hpow_zero : Tendsto (fun q : ℕ ↦ (ψ (q + 1)) ^ d) atTop (𝓝 0) := by
    refine squeeze_zero (fun q ↦ pow_nonneg (hψ_pos _).le d) (fun q ↦ ?_)
      hsumm.tendsto_atTop_zero
    have hge1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ (h - 1) :=
      one_le_pow₀ (by exact_mod_cast (Nat.succ_pos q : 1 ≤ q + 1))
    exact le_mul_of_one_le_left (pow_nonneg (hψ_pos _).le d) hge1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hinv_pos : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (1 / (d : ℝ))) 0 :=
    Real.continuousAt_rpow_const 0 (1 / (d : ℝ)) (Or.inr hinv_pos.le)
  have hshift : Tendsto (fun q : ℕ ↦ ψ (q + 1)) atTop (𝓝 0) := by
    have hcomp := hcont.tendsto.comp hpow_zero
    rw [Real.zero_rpow hinv_pos.ne'] at hcomp
    refine hcomp.congr fun q ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_natCast (ψ (q + 1)) d, ← Real.rpow_mul (hψ_pos _).le,
      mul_one_div_cancel hd_pos.ne', Real.rpow_one]
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

private lemma not_summable_khintchineGroshev_trunc {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    {ψ : ℕ → ℝ} (hψ_anti : Antitone ψ)
    (hdiv : ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (h - 1) * (ψ (q + 1)) ^ d) :
    let ψ_tilde (q : ℕ) : ℝ := min (ψ q) (((max 1 q : ℕ) : ℝ) ^ (-(h : ℝ) / (d : ℝ)))
    ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (h - 1) * (ψ_tilde (q + 1)) ^ d := by
  intro ψ_tilde hs_tilde
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hexp_neg : -(h : ℝ) / (d : ℝ) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hh_pos) hd_pos
  by_cases hev : ∀ᶠ q in atTop, ψ q ≤ ((max 1 q : ℕ) : ℝ) ^ (-(h : ℝ) / (d : ℝ))
  · apply hdiv
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
    rw [← summable_nat_add_iff N₀] at hs_tilde ⊢
    refine hs_tilde.congr fun q ↦ ?_
    have hmin : ψ_tilde (q + N₀ + 1) = ψ (q + N₀ + 1) :=
      min_eq_left (hN₀ (q + N₀ + 1) (by omega))
    rw [hmin]
  · have hfreq : ∃ᶠ q in atTop, ((max 1 q : ℕ) : ℝ) ^ (-(h : ℝ) / (d : ℝ)) < ψ q := by
      rw [Filter.Frequently]
      intro hnot
      exact hev (hnot.mono fun q hq ↦ le_of_not_gt hq)
    let a (q : ℕ) : ℝ := ((q + 1 : ℕ) : ℝ) ^ (h - 1) * (ψ_tilde (q + 1)) ^ d
    let S (N : ℕ) : ℝ := ∑ q ∈ Finset.range N, a q
    let ε : ℝ := ((2 : ℝ) ^ h)⁻¹ / 2
    have hε_pos : 0 < ε := by positivity
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hs_tilde.hasSum.tendsto_sum_nat) ε hε_pos
    obtain ⟨Q, hQ_ge, hQ_lt⟩ := Filter.frequently_atTop.mp hfreq (max 4 (2 * N₀))
    have hQ4 : 4 ≤ Q := (le_max_left 4 (2 * N₀)).trans hQ_ge
    have hQN₀ : 2 * N₀ ≤ Q := (le_max_right 4 (2 * N₀)).trans hQ_ge
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
    have hQ_lt' : (Q : ℝ) ^ (-(h : ℝ) / (d : ℝ)) < ψ Q := by
      simpa [max_eq_right (by omega : 1 ≤ Q)] using hQ_lt
    have hdiff_lt : ∑ q ∈ Finset.Ico (Q / 2) Q, a q < ((2 : ℝ) ^ h)⁻¹ := by
      rw [Finset.sum_Ico_eq_sub _ (Nat.div_le_self Q 2)]
      have h1 := hN₀ Q (by omega)
      have h2 := hN₀ (Q / 2) (by omega)
      rw [Real.dist_eq] at h1 h2
      have h1' := (abs_lt.mp h1).2
      have h2' := (abs_lt.mp h2).1
      dsimp only [ε] at h1' h2'
      linarith
    have hterm_ge : ∀ q ∈ Finset.Ico (Q / 2) Q,
        ((2 : ℝ) ^ (h - 1))⁻¹ * (Q : ℝ)⁻¹ ≤ a q := fun q hq ↦ by
      obtain ⟨hq_lo, hq_hi⟩ := Finset.mem_Ico.mp hq
      have hq1_le : q + 1 ≤ Q := Nat.succ_le_of_lt hq_hi
      have hq1_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
      have hq1_ge : (Q : ℝ) / 2 ≤ ((q + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ zero_lt_two]
        have hnat : Q ≤ (q + 1) * 2 := by omega
        exact_mod_cast hnat
      have hψt_ge : (Q : ℝ) ^ (-(h : ℝ) / (d : ℝ)) ≤ ψ_tilde (q + 1) := by
        dsimp only [ψ_tilde]
        rw [max_eq_right (Nat.succ_pos q)]
        refine le_min (hQ_lt'.le.trans (hψ_anti hq1_le)) ?_
        exact Real.rpow_le_rpow_of_nonpos hq1_pos (by exact_mod_cast hq1_le) hexp_neg.le
      have hpow_d : ((Q : ℝ) ^ h)⁻¹ ≤ (ψ_tilde (q + 1)) ^ d := by
        have hbase : 0 ≤ (Q : ℝ) ^ (-(h : ℝ) / (d : ℝ)) := Real.rpow_nonneg hQ_pos.le _
        have h1 := pow_le_pow_left₀ hbase hψt_ge d
        have h2 : ((Q : ℝ) ^ (-(h : ℝ) / (d : ℝ))) ^ d = ((Q : ℝ) ^ h)⁻¹ := by
          rw [← Real.rpow_natCast ((Q : ℝ) ^ (-(h : ℝ) / (d : ℝ))) d,
            ← Real.rpow_mul hQ_pos.le, div_mul_cancel₀ _ hd_pos.ne',
            Real.rpow_neg hQ_pos.le, Real.rpow_natCast]
        rwa [h2] at h1
      have hpow_h : ((Q : ℝ) / 2) ^ (h - 1) ≤ ((q + 1 : ℕ) : ℝ) ^ (h - 1) :=
        pow_le_pow_left₀ (by positivity) hq1_ge (h - 1)
      have hQh_eq : (Q : ℝ) ^ h = (Q : ℝ) ^ (h - 1) * (Q : ℝ) := by
        conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ]
      calc ((2 : ℝ) ^ (h - 1))⁻¹ * (Q : ℝ)⁻¹
          = ((Q : ℝ) / 2) ^ (h - 1) * ((Q : ℝ) ^ h)⁻¹ := by
            rw [div_pow, hQh_eq]; field_simp [hQ_pos.ne']
        _ ≤ ((q + 1 : ℕ) : ℝ) ^ (h - 1) * (ψ_tilde (q + 1)) ^ d :=
            mul_le_mul hpow_h hpow_d (by positivity) (by positivity)
    have hcard_ge : (Q : ℝ) / 2 ≤ ((Finset.Ico (Q / 2) Q).card : ℝ) := by
      rw [Nat.card_Ico, div_le_iff₀ zero_lt_two]
      have hnat : Q ≤ (Q - Q / 2) * 2 := by omega
      exact_mod_cast hnat
    have hsum_ge : ((2 : ℝ) ^ h)⁻¹ ≤ ∑ q ∈ Finset.Ico (Q / 2) Q, a q := by
      have h2h : (2 : ℝ) ^ h = 2 * (2 : ℝ) ^ (h - 1) := by
        conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ']
      calc ((2 : ℝ) ^ h)⁻¹
          = ((Q : ℝ) / 2) * (((2 : ℝ) ^ (h - 1))⁻¹ * (Q : ℝ)⁻¹) := by
            rw [h2h]; field_simp [hQ_pos.ne']
        _ ≤ ((Finset.Ico (Q / 2) Q).card : ℝ) * (((2 : ℝ) ^ (h - 1))⁻¹ * (Q : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right hcard_ge (by positivity)
        _ = ∑ _q ∈ Finset.Ico (Q / 2) Q, (((2 : ℝ) ^ (h - 1))⁻¹ * (Q : ℝ)⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ Finset.Ico (Q / 2) Q, a q := Finset.sum_le_sum hterm_ge
    exact not_lt.mpr hsum_ge hdiff_lt

/-- **Corollary 1.4 (Khintchine–Groshev theorem), convergence half**: for `1 ≤ d`, `1 ≤ h`, and any
positive non-increasing `ψ : ℕ → ℝ`, if `∑_{q ≥ 1} q^{h - 1} ψ(q)^d < ∞`, then the
Khintchine–Groshev limsup set has Lebesgue measure `0`. -/
theorem volume_khintchineGroshevLimsupSet_eq_zero {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    {ψ : ℕ → ℝ} (hψ_pos : ∀ q, 0 < ψ q) (hψ_anti : Antitone ψ)
    (hsumm : Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (h - 1) * (ψ (q + 1)) ^ d) :
    volume (khintchineGroshevLimsupSet d h ψ) = 0 := by
  have hψ_zero : Tendsto ψ atTop (𝓝 0) :=
    tendsto_zero_of_summable_khintchineGroshev hd hψ_pos hsumm
  rw [← linearFormsLimsupSet_const_id_eq_khintchineGroshevLimsupSet hh hψ_pos hψ_anti hψ_zero]
  refine volume_linearFormsLimsupSet_eq_zero hh (fun _ ↦ hψ_pos) (fun _ ↦ hψ_anti)
    (fun _ _ hu ↦ hu) (fun _ _ _ _ _ hle ↦ hle)
    ⟨2, by norm_num, 2, by norm_num, Filter.Eventually.of_forall fun n _ ↦ ?_⟩ ?_
  · simp only [id_eq, pow_succ', Nat.cast_mul, Nat.cast_ofNat, le_rfl]
  · simpa only [id_eq, khintchineGroshev_series_eq_linearForms hh ψ] using hsumm

/-- **Corollary 1.4 (Khintchine–Groshev theorem), divergence half**: for `1 ≤ d`, `1 ≤ h`, and any
positive non-increasing `ψ : ℕ → ℝ` (without assuming `ψ → 0`), if
`∑_{q ≥ 1} q^{h - 1} ψ(q)^d = ∞`, then the Khintchine–Groshev limsup set has Lebesgue measure
`1`. -/
theorem volume_khintchineGroshevLimsupSet_eq_one {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    {ψ : ℕ → ℝ} (hψ_pos : ∀ q, 0 < ψ q) (hψ_anti : Antitone ψ)
    (hdiv : ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (h - 1) * (ψ (q + 1)) ^ d) :
    volume (khintchineGroshevLimsupSet d h ψ) = 1 := by
  let ψ_tilde (q : ℕ) : ℝ := min (ψ q) (((max 1 q : ℕ) : ℝ) ^ (-(h : ℝ) / (d : ℝ)))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hexp_neg : -(h : ℝ) / (d : ℝ) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hh_pos) hd_pos
  have hψt_pos : ∀ q, 0 < ψ_tilde q := fun q ↦ lt_min (hψ_pos q)
    (Real.rpow_pos_of_pos (by exact_mod_cast (le_max_left 1 q : 1 ≤ max 1 q)) _)
  have hψt_anti : Antitone ψ_tilde := fun q₁ q₂ hle ↦
    min_le_min (hψ_anti hle) (Real.rpow_le_rpow_of_nonpos
      (by exact_mod_cast (le_max_left 1 q₁ : 1 ≤ max 1 q₁))
      (by exact_mod_cast max_le_max_left 1 hle) hexp_neg.le)
  have hψt_zero : Tendsto ψ_tilde atTop (𝓝 0) := by
    have hpow_zero : Tendsto (fun q : ℕ ↦ ((max 1 q : ℕ) : ℝ) ^ (-(h : ℝ) / (d : ℝ)))
        atTop (𝓝 0) := by
      have hrew : -(h : ℝ) / (d : ℝ) = -((h : ℝ) / (d : ℝ)) := neg_div (d : ℝ) (h : ℝ)
      rw [hrew]
      exact (tendsto_rpow_neg_atTop (div_pos hh_pos hd_pos)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (le_max_right 1) tendsto_id))
    exact squeeze_zero (fun q ↦ (hψt_pos q).le) (fun q ↦ min_le_right _ _) hpow_zero
  have hdiv_tilde : ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (h - 1) * (ψ_tilde (q + 1)) ^ d :=
    not_summable_khintchineGroshev_trunc hd hh hψ_anti hdiv
  have hvol_tilde : volume (khintchineGroshevLimsupSet d h ψ_tilde) = 1 := by
    rw [← linearFormsLimsupSet_const_id_eq_khintchineGroshevLimsupSet hh hψt_pos hψt_anti hψt_zero]
    refine volume_linearFormsLimsupSet_eq_one hd hh (fun _ ↦ hψt_pos) (fun _ ↦ hψt_anti)
      (fun _ ↦ hψt_zero) (fun _ _ hu ↦ hu) (fun _ _ _ _ _ hle ↦ hle)
      ⟨2, by norm_num, 2, 2, by norm_num, by norm_num,
        Filter.Eventually.of_forall fun n _ ↦ ?_⟩ ?_
    · simp only [id_eq, pow_succ', Nat.cast_mul, Nat.cast_ofNat, le_rfl, and_self]
    · simpa only [id_eq, khintchineGroshev_series_eq_linearForms hh ψ_tilde] using hdiv_tilde
  have hsub : khintchineGroshevLimsupSet d h ψ_tilde ⊆ khintchineGroshevLimsupSet d h ψ := by
    rintro A ⟨hA_icc, hinf⟩
    refine ⟨hA_icc, hinf.mono fun q hq i ↦ (hq i).trans_le (min_le_left _ _)⟩
  have hsub_icc : khintchineGroshevLimsupSet d h ψ ⊆ Set.Icc (0 : Fin d → Fin h → ℝ) 1 :=
    fun _ hA ↦ hA.1
  exact le_antisymm
    ((measure_mono hsub_icc).trans_eq (volume_Icc_unitMatrix d h))
    (hvol_tilde ▸ measure_mono hsub)

/-- **Corollary 1.4 (Khintchine–Groshev theorem), full zero-one dichotomy**: for `1 ≤ d`, `1 ≤ h`,
and any positive non-increasing `ψ : ℕ → ℝ`, the Khintchine–Groshev limsup set has Lebesgue measure
`0` or `1` according to whether `∑_{q ≥ 1} q^{h - 1} ψ(q)^d` converges or diverges. -/
theorem volume_khintchineGroshevLimsupSet_zero_or_one {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    {ψ : ℕ → ℝ} (hψ_pos : ∀ q, 0 < ψ q) (hψ_anti : Antitone ψ) :
    (volume (khintchineGroshevLimsupSet d h ψ) = 0 ↔
      Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (h - 1) * (ψ (q + 1)) ^ d) ∧
    (volume (khintchineGroshevLimsupSet d h ψ) = 1 ↔
      ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (h - 1) * (ψ (q + 1)) ^ d) := by
  have h0 := volume_khintchineGroshevLimsupSet_eq_zero hd hh hψ_pos hψ_anti
  have h1 := volume_khintchineGroshevLimsupSet_eq_one hd hh hψ_pos hψ_anti
  refine ⟨⟨fun hv ↦ by_contra fun hns ↦ by rw [h1 hns] at hv; exact one_ne_zero hv, h0⟩,
    ⟨fun hv hs ↦ by rw [h0 hs] at hv; exact zero_ne_one hv, h1⟩⟩

end KhintchineGroshevTheorem

end Papers.arxiv_2303_17134
