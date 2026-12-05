module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiu-Yuen Cheng, Zhongzi Wang,
   "Distributions of points on non-extensible closed curves in $\R^3$ realizing maximum
   energies", arXiv:2306.10488, https://arxiv.org/abs/2306.10488, DOI:
   https://doi.org/10.1007/s10711-023-00808-9. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.10488/README.md.
-/

public import Papers.arxiv_2306_10488.LukoTheorems

import Papers.arxiv_2306_10488.Existence
import PaperLib.Geometry.Polygon.Quadrilateral

/-!
# Main Energy Maximization Theorem (`5 ≤ n`, `α ≤ 2`) and Global Small-Vertex Classifications

Formalization of Theorem 5.1 (`\label{main3}`) and the global classifications of maximum-energy
non-extensible closed curves `\mathcal{G}_n` and unit-bounded polygons for `n = 2, 3, 4` and
`n ≥ 5, α ≤ 2` from Shiu-Yuen Cheng and Zhongzi Wang, *Distributions of points on non-extensible
closed curves in $\mathbb{R}^3$ realizing maximum energies* (`arXiv:2306.10488`). All results are
proved under standard Lean axioms.

## Main declarations

* Exact step-energy formula for `unitRegularSpace n`:
  `Papers.«arxiv-2306.10488».powerEnergy_unitRegularSpace_eq`,
  `Papers.«arxiv-2306.10488».powerEnergyWithBot_unitRegularSpace_eq`.
* Main Theorem 5.1 (`\label{main3}`, `5 ≤ n`, `α ≤ 2`):
  - `Papers.«arxiv-2306.10488».thm_main3_global_polygon`,
  - `Papers.«arxiv-2306.10488».thm_main3_convex_max_iff`,
  - `Papers.«arxiv-2306.10488».thm_convex1_power_le_two`,
  - `Papers.«arxiv-2306.10488».thm_main3_curve`,
  - `Papers.«arxiv-2306.10488».thm_main3_global_polygon_of_pos`,
  - `Papers.«arxiv-2306.10488».thm_main3_curve_of_pos`.
* Global small-vertex classifications (`n = 2, 3, 4`) over `IsUnitBoundedEdges` and
  `NonExtensibleClosedCurve`:
  - `Papers.«arxiv-2306.10488».thm_global_two_polygon`,
    `Papers.«arxiv-2306.10488».thm_global_two_curve`,
  - `Papers.«arxiv-2306.10488».thm_global_three_polygon`,
    `Papers.«arxiv-2306.10488».thm_global_three_curve`,
  - `Papers.«arxiv-2306.10488».thm_global_four_lt_two_polygon`,
    `Papers.«arxiv-2306.10488».thm_global_four_lt_two_curve`,
  - `Papers.«arxiv-2306.10488».thm_global_four_two_polygon`,
    `Papers.«arxiv-2306.10488».thm_global_four_two_curve`,
  - `Papers.«arxiv-2306.10488».thm_global_four_two_lt_polygon`,
    `Papers.«arxiv-2306.10488».thm_global_four_two_lt_curve`.

## Source correspondence

* Section 1.1 (`Cheng-Wang_4.tex`, lines 185–196) & Section 4.2 (`Cheng-Wang_4.tex`, lines
  579–625): global `n = 2, 3, 4` classifications on `\mathcal{G}_n`.
* Section 5 (`Cheng-Wang_4.tex`, lines 656–778): Theorem `\label{main3}`, exact formula `(5.15)`,
  and global `E^\alpha_n` characterization on `\mathcal{G}_n` (`5 ≤ n`, `α ≤ 2`). See
  `README.md#formalization-notes` and `Papers/arxiv-2306.10488/ErrataWitnesses.lean` for
  discrepancies in `(5.15)` (dropped `n` factor) and the other Section 5 items.
-/

public section

open Filter Module Set
open scoped BigOperators Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2306_10488

/-! ### Section 1: Step-Energy Evaluation of `unitRegularSpace` and `WithBot` Helpers -/

section Helpers

private lemma sin_ratio_pos {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) :
    0 < Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpi_lt : Real.pi / n < Real.pi :=
    div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n))
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk_lt_n : (k : ℝ) < n := by exact_mod_cast (by omega : k < n)
  have hkpi_lt : k * Real.pi / n < Real.pi := by
    rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
  exact div_pos
    (Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hk_pos Real.pi_pos) hn_pos) hkpi_lt)
    (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos) hpi_lt)

private lemma dist_unitRegularSpace_step {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2)
    (i : Fin n) :
    dist (unitRegularSpace n i) (unitRegularSpace n ((finRotate n)^[k] i)) =
      Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n) := by
  have hpos := sin_ratio_pos hn hk1 hk2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpi_lt : Real.pi / n < Real.pi :=
    div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n))
  have hsin_pi : 0 < Real.sin (Real.pi / n) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos) hpi_lt
  have hsin_k : 0 < Real.sin (k * Real.pi / n) := by
    have : 0 < Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n) := hpos
    exact (div_pos_iff_of_pos_right hsin_pi).mp this
  rw [unitRegularSpace_apply, unitRegularSpace_apply, isometry_stdEmbed23.dist_eq,
    Polygon.dist_unitRegular_step hn 0 0 k i, abs_of_pos hsin_k]

private lemma stepEnergy_unitRegularSpace {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2)
    (α : ℝ) :
    stepEnergy (powerKernel α) k (unitRegularSpace n) =
      (n : ℝ) * halfPowerKernel α ((Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2) := by
  have hr_pos := sin_ratio_pos hn hk1 hk2
  have hterm : ∀ i : Fin n,
      powerKernel α (dist (unitRegularSpace n i) (unitRegularSpace n ((finRotate n)^[k] i))) =
        halfPowerKernel α ((Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2) := fun i ↦ by
    rw [dist_unitRegularSpace_step hn hk1 hk2 i]
    conv_lhs => rw [← Real.sqrt_sq hr_pos.le]
    exact (powerKernel_sqrt_eq α (sq_pos_of_pos hr_pos)).trans (halfPowerKernel_def α _).symm
  rw [stepEnergy_def, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]

private lemma stepChordConcaveSumWithBot_unitRegularSpace {n k : ℕ} (hn : 2 ≤ n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) (α : ℝ) :
    (unitRegularSpace n).stepChordConcaveSumWithBot k (halfPowerKernel α) =
      (((n : ℝ) * halfPowerKernel α
        ((Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2) : ℝ) : WithBot ℝ) := by
  have hr_pos := sin_ratio_pos hn hk1 hk2
  have hpos : ∀ i : Fin n,
      0 < dist (unitRegularSpace n i) (unitRegularSpace n ((finRotate n)^[k] i)) := fun i ↦ by
    rw [dist_unitRegularSpace_step hn hk1 hk2 i]; exact hr_pos
  rw [Polygon.stepChordConcaveSumWithBot_eq_coe_of_pos _ k _ hpos, WithBot.coe_inj]
  have hterm : ∀ i : Fin n,
      halfPowerKernel α
          (dist (unitRegularSpace n i) (unitRegularSpace n ((finRotate n)^[k] i)) ^ 2) =
        halfPowerKernel α ((Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2) := fun i ↦ by
    rw [dist_unitRegularSpace_step hn hk1 hk2 i]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Exact step-sum formula for `powerEnergy α (unitRegularSpace n)` (`2 ≤ n`). -/
theorem powerEnergy_unitRegularSpace_eq {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    powerEnergy α (unitRegularSpace n) =
      ∑ k ∈ Finset.Icc 1 (n / 2),
        stepWeight n k * (n : ℝ) *
          halfPowerKernel α ((Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2) := by
  rw [powerEnergy_def, pairEnergy_eq_sum_stepEnergy hn]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm := Finset.mem_Icc.mp hk
  rw [stepEnergy_unitRegularSpace hn hkm.1 hkm.2 α, mul_assoc]

/-- Guarded `WithBot ℝ` power energy of `unitRegularSpace n` (`2 ≤ n`) equals the finite real
value `(powerEnergy α (unitRegularSpace n) : WithBot ℝ)`. -/
theorem powerEnergyWithBot_unitRegularSpace_eq {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    powerEnergyWithBot α (unitRegularSpace n) =
      (powerEnergy α (unitRegularSpace n) : WithBot ℝ) := by
  rw [powerEnergyWithBot_def, powerEnergy_def]
  exact pairEnergyWithBot_eq_coe_of_pos (powerKernel α) fun _ _ hpq ↦
    lt_of_lt_of_le zero_lt_one (one_le_dist_unitRegularSpace hn hpq.ne)

private lemma withBot_nsmul_le_nsmul {m : ℕ} {a b : WithBot ℝ} (h : a ≤ b) :
    m • a ≤ m • b := by
  cases a with
  | bot =>
    cases m with
    | zero => simp
    | succ m => rw [succ_nsmul, WithBot.add_bot]; exact bot_le
  | coe x =>
    cases b with
    | bot => exact absurd h (not_le_of_gt (WithBot.bot_lt_coe x))
    | coe y =>
      rw [WithBot.coe_le_coe] at h
      rw [← WithBot.coe_nsmul, ← WithBot.coe_nsmul, WithBot.coe_le_coe, nsmul_eq_mul, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)

private lemma withBot_le_coe_of_nsmul_le_nsmul_coe {m : ℕ} (hm : 1 ≤ m) {a : WithBot ℝ} {r : ℝ}
    (h : m • a ≤ m • (r : WithBot ℝ)) : a ≤ (r : WithBot ℝ) := by
  cases a with
  | bot => exact bot_le
  | coe x =>
    rw [← WithBot.coe_nsmul, ← WithBot.coe_nsmul, WithBot.coe_le_coe, nsmul_eq_mul,
      nsmul_eq_mul] at h
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    exact WithBot.coe_le_coe.mpr (le_of_mul_le_mul_left h hm_pos)

private lemma withBot_eq_coe_of_nsmul_eq_nsmul_coe {m : ℕ} (hm : 1 ≤ m) {a : WithBot ℝ} {r : ℝ}
    (h : m • a = m • (r : WithBot ℝ)) : a = (r : WithBot ℝ) := by
  refine le_antisymm (withBot_le_coe_of_nsmul_le_nsmul_coe hm h.le) ?_
  cases a with
  | bot =>
    exfalso
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [succ_nsmul, WithBot.add_bot, ← WithBot.coe_nsmul] at h
    exact WithBot.bot_ne_coe h
  | coe x =>
    rw [← WithBot.coe_nsmul, ← WithBot.coe_nsmul, WithBot.coe_inj, nsmul_eq_mul,
      nsmul_eq_mul] at h
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    exact WithBot.coe_le_coe.mpr (mul_left_cancel₀ hm_pos.ne' h).ge

private lemma withBot_add_eq_coe_add_coe {u v : WithBot ℝ} {r s : ℝ}
    (hu : u ≤ (r : WithBot ℝ)) (hv : v ≤ (s : WithBot ℝ))
    (h : u + v = (r : WithBot ℝ) + (s : WithBot ℝ)) :
    u = (r : WithBot ℝ) ∧ v = (s : WithBot ℝ) := by
  cases u with
  | bot => simp [← WithBot.coe_add] at h
  | coe x =>
    cases v with
    | bot => simp [← WithBot.coe_add] at h
    | coe y =>
      rw [WithBot.coe_le_coe] at hu hv
      rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_inj] at h
      exact ⟨WithBot.coe_inj.mpr (by linarith), WithBot.coe_inj.mpr (by linarith)⟩

private lemma withBot_sum_eq_coe_imp_eq {ι : Type*} (s : Finset ι) {f : ι → WithBot ℝ}
    {g : ι → ℝ} (hle : ∀ k ∈ s, f k ≤ (g k : WithBot ℝ))
    (heq : ∑ k ∈ s, f k = ∑ k ∈ s, (g k : WithBot ℝ)) :
    ∀ k ∈ s, f k = (g k : WithBot ℝ) := by
  classical
  induction s using Finset.induction with
  | empty => intro k hk; simp at hk
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha] at heq
    have hsum_t_eq : ∑ j ∈ t, (g j : WithBot ℝ) = ((∑ j ∈ t, g j : ℝ) : WithBot ℝ) := by
      rw [WithBot.coe_sum]
    have hsum_t_le : ∑ j ∈ t, f j ≤ ((∑ j ∈ t, g j : ℝ) : WithBot ℝ) := by
      rw [WithBot.coe_sum]
      exact Finset.sum_le_sum fun j hj ↦ hle j (Finset.mem_insert_of_mem hj)
    rw [hsum_t_eq] at heq
    obtain ⟨ha_eq, ht_eq⟩ := withBot_add_eq_coe_add_coe (hle a (Finset.mem_insert_self a t))
      hsum_t_le heq
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hkt
    · exact ha_eq
    · exact ih (fun j hj ↦ hle j (Finset.mem_insert_of_mem hj)) (ht_eq.trans hsum_t_eq.symm) k hkt

private lemma evalIoiWithBot_halfPowerKernel_two {x : ℝ} (hx : 0 ≤ x) :
    Polygon.evalIoiWithBot (halfPowerKernel 2) x = (x : WithBot ℝ) := by
  have hcongr : ∀ t : ℝ, 0 ≤ t → halfPowerKernel 2 t = t := fun t ht ↦ by
    rw [halfPowerKernel_pos two_pos, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have himg : halfPowerKernel 2 '' Set.Ioi 0 = Set.Ioi 0 := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        rw [hcongr t ht.le]
        exact ht
      · intro hy
        exact ⟨y, hy, hcongr y hy.le⟩
    have hbdd : BddBelow (halfPowerKernel 2 '' Set.Ioi 0) := by
      rw [himg]; exact ⟨0, fun _ h ↦ le_of_lt h⟩
    rw [Polygon.evalIoiWithBot_of_nonpos_of_bddBelow _ le_rfl hbdd, himg, csInf_Ioi]
  · rw [Polygon.evalIoiWithBot_of_pos _ hx_pos, hcongr x hx_pos.le]

private lemma isConvexSpacePolygon_and_isUnitEdges_of_isCongruentToRegular {n : ℕ} (hn : 3 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) n} (hreg : IsCongruentToRegular poly) :
    IsConvexSpacePolygon poly ∧ IsUnitEdges poly := by
  obtain ⟨τ, hτ, rfl⟩ := isCongruentToRegular_iff.mp hreg
  exact ⟨isConvexSpacePolygon_iff.mpr
      ⟨τ, Polygon.unitRegular n 0 0, hτ, isPlanarConvexPolygon_unitRegular hn, rfl⟩,
    isUnitEdges_map_isometry hτ
      (isUnitEdges_iff.mpr (Polygon.edgeLength_unitRegular (by omega) 0 0))⟩

private lemma curve_powerEnergyWithBot_max_iff {n : ℕ} (hn : 1 ≤ n) (α : ℝ)
    (γ : NonExtensibleClosedCurve n) :
    (∀ δ : NonExtensibleClosedCurve n,
        powerEnergyWithBot α δ.toPolygon ≤ powerEnergyWithBot α γ.toPolygon) ↔
      (∀ r : Polygon (EuclideanSpace ℝ (Fin 3)) n, IsUnitBoundedEdges r →
        powerEnergyWithBot α r ≤ powerEnergyWithBot α γ.toPolygon) := by
  constructor
  · intro hmax r hr
    obtain ⟨δ, hδ, _⟩ := exists_nonExtensibleClosedCurve_toPolygon_eq hn hr
    rw [← hδ]
    exact hmax δ
  · intro hmax δ
    exact hmax δ.toPolygon δ.isUnitBoundedEdges

private lemma thm_convex1_four_power {α : ℝ} {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 4}
    (hpoly : IsUnitBoundedEdges poly)
    (hmax : ∀ r : Polygon (EuclideanSpace ℝ (Fin 3)) 4, IsUnitBoundedEdges r →
      powerEnergyWithBot α r ≤ powerEnergyWithBot α poly) :
    IsConvexSpacePolygon poly ∧ IsUnitEdges poly :=
  thm_convex1_four (strictMonoOn_powerKernel α) hpoly fun r hr ↦ by
    simpa only [← powerEnergyWithBot_def] using hmax r hr

private lemma powerEnergyWithBot_rotate_iterate {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (α : ℝ) (s : ℕ) (poly : Polygon P n) :
    powerEnergyWithBot α (Polygon.rotate^[s] poly) = powerEnergyWithBot α poly := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', powerEnergyWithBot_def, pairEnergyWithBot_rotate,
      ← powerEnergyWithBot_def, ih]

end Helpers

/-! ### Section 2: Main Energy Maximization Theorem (`5 ≤ n`, `α ≤ 2`) -/

section MainTheoremFiveGe

/-- Main theorem (`5 ≤ n`, `α ≤ 2`): every `n`-gon `poly` in `ℝ³` with unit-bounded edges has
guarded power energy at most `powerEnergyWithBot α (unitRegularSpace n)`, with equality if and
only if `poly` is congruent to `Polygon.unitRegular n 0 0`. -/
theorem thm_main3_global_polygon {n : ℕ} (hn : 5 ≤ n) {α : ℝ} (hα : α ≤ 2)
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) n} (hpoly : IsUnitBoundedEdges poly) :
    powerEnergyWithBot α poly ≤ powerEnergyWithBot α (unitRegularSpace n) ∧
      (powerEnergyWithBot α poly = powerEnergyWithBot α (unitRegularSpace n) ↔
        IsCongruentToRegular poly) := by
  let w : ℕ → ℕ := fun k ↦ if 2 * k = n then 1 else 2
  let rhsTerm : ℕ → ℝ := fun k ↦
    (w k : ℝ) *
      ((n : ℝ) * halfPowerKernel α ((Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2))
  have hdecomp_poly : (2 : ℕ) • powerEnergyWithBot α poly =
      ∑ k ∈ Finset.Icc 1 (n / 2),
        w k • poly.stepChordConcaveSumWithBot k (halfPowerKernel α) := by
    rw [powerEnergyWithBot_def, two_nsmul_pairEnergyWithBot_eq (by omega)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [stepEnergyWithBot_powerKernel_eq α k poly]
  have hdecomp_reg : (2 : ℕ) • powerEnergyWithBot α (unitRegularSpace n) =
      ∑ k ∈ Finset.Icc 1 (n / 2), ((rhsTerm k : ℝ) : WithBot ℝ) := by
    rw [powerEnergyWithBot_def, two_nsmul_pairEnergyWithBot_eq (by omega)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm := Finset.mem_Icc.mp hk
    rw [stepEnergyWithBot_powerKernel_eq α k (unitRegularSpace n),
      stepChordConcaveSumWithBot_unitRegularSpace (by omega) hkm.1 hkm.2 α,
      ← WithBot.coe_nsmul, nsmul_eq_mul]
  have hterm_le : ∀ k ∈ Finset.Icc 1 (n / 2),
      w k • poly.stepChordConcaveSumWithBot k (halfPowerKernel α) ≤
        ((rhsTerm k : ℝ) : WithBot ℝ) := fun k hk ↦ by
    have hkm := Finset.mem_Icc.mp hk
    have hstep := Polygon.stepChordConcaveSumWithBot_le (E := EuclideanSpace ℝ (Fin 3))
      (by omega : 4 ≤ n) hkm.1 hkm.2 (isUnitBoundedEdges_iff.mp hpoly)
      (monotoneOn_halfPowerKernel α) (concaveOn_halfPowerKernel hα)
    have hns := withBot_nsmul_le_nsmul (m := w k) hstep
    rw [← WithBot.coe_nsmul, nsmul_eq_mul] at hns
    exact hns
  have h2_le : (2 : ℕ) • powerEnergyWithBot α poly ≤
      (2 : ℕ) • powerEnergyWithBot α (unitRegularSpace n) := by
    rw [hdecomp_poly, hdecomp_reg]
    exact Finset.sum_le_sum hterm_le
  have hle : powerEnergyWithBot α poly ≤ powerEnergyWithBot α (unitRegularSpace n) := by
    rw [powerEnergyWithBot_unitRegularSpace_eq (by omega)] at h2_le ⊢
    exact withBot_le_coe_of_nsmul_le_nsmul_coe (by omega) h2_le
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hcongr ↦ ?_⟩⟩
  · have hsum_eq : ∑ k ∈ Finset.Icc 1 (n / 2),
        w k • poly.stepChordConcaveSumWithBot k (halfPowerKernel α) =
        ∑ k ∈ Finset.Icc 1 (n / 2), ((rhsTerm k : ℝ) : WithBot ℝ) := by
      rw [← hdecomp_poly, ← hdecomp_reg, heq]
    have h2_mem : 2 ∈ Finset.Icc 1 (n / 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hk2_eq := withBot_sum_eq_coe_imp_eq (Finset.Icc 1 (n / 2)) hterm_le hsum_eq 2 h2_mem
    have hw2_pos : 1 ≤ w 2 := by dsimp [w]; split_ifs <;> omega
    have hrhs2 : ((rhsTerm 2 : ℝ) : WithBot ℝ) =
        w 2 • (((n : ℝ) * halfPowerKernel α
          ((Real.sin ((2 : ℕ) * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2) : ℝ) : WithBot ℝ) := by
      rw [← WithBot.coe_nsmul, WithBot.coe_inj, nsmul_eq_mul]
    rw [hrhs2] at hk2_eq
    have hconc2 : poly.stepChordConcaveSumWithBot 2 (halfPowerKernel α) =
        (((n : ℝ) * halfPowerKernel α
          ((Real.sin ((2 : ℕ) * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2) : ℝ) : WithBot ℝ) :=
      withBot_eq_coe_of_nsmul_eq_nsmul_coe hw2_pos hk2_eq
    rcases lt_or_eq_of_le hα with hα_lt | rfl
    · obtain ⟨_, τ, hτ, hmap⟩ := (Polygon.stepChordConcaveSumWithBot_eq_iff
        (E := EuclideanSpace ℝ (Fin 3)) hn le_rfl (by omega) (isUnitBoundedEdges_iff.mp hpoly)
        (strictMonoOn_halfPowerKernel α) (concaveOn_halfPowerKernel hα)).mp hconc2
      exact isCongruentToRegular_iff.mpr ⟨τ, hτ, hmap⟩
    · have hsq_lhs : poly.stepChordConcaveSumWithBot 2 (halfPowerKernel 2) =
          (poly.stepChordSqSum 2 : WithBot ℝ) := by
        rw [Polygon.stepChordConcaveSumWithBot_def, Polygon.stepChordSqSum_def, WithBot.coe_sum]
        refine Finset.sum_congr rfl fun i _ ↦ evalIoiWithBot_halfPowerKernel_two (sq_nonneg _)
      have hsq_rhs :
          (n : ℝ) * halfPowerKernel 2
            ((Real.sin ((2 : ℕ) * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2) =
            (Real.sin ((2 : ℕ) * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 * n := by
        rw [halfPowerKernel_pos two_pos, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
        ring
      rw [hsq_lhs, hsq_rhs, WithBot.coe_inj] at hconc2
      obtain ⟨he1, τ, hmap⟩ := (Polygon.stepChordSqSum_eq_iff_exists_affineMap_unitRegular
        (E := EuclideanSpace ℝ (Fin 3)) (by omega) le_rfl (by omega)
        (isUnitBoundedEdges_iff.mp hpoly)).mp hconc2
      exact (lemma_luko_affine_rigidity_space hn (isUnitEdges_iff.mpr he1) hmap).2.2
  · obtain ⟨τ, hτ, rfl⟩ := isCongruentToRegular_iff.mp hcongr
    rw [unitRegularSpace_def, powerEnergyWithBot_map_isometry hτ,
      powerEnergyWithBot_map_isometry isometry_stdEmbed23]

/-- Convex-domain characterization (`5 ≤ n`, `α ≤ 2`): a unit-bounded `n`-gon maximizes
`powerEnergyWithBot α` over all convex unit-edge `n`-gons in `ℝ³` if and only if it is congruent
to `Polygon.unitRegular n 0 0`. -/
theorem thm_main3_convex_max_iff {n : ℕ} (hn : 5 ≤ n) {α : ℝ} (hα : α ≤ 2)
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) n} (hpoly : IsUnitBoundedEdges poly) :
    (∀ q : Polygon (EuclideanSpace ℝ (Fin 3)) n, IsConvexSpacePolygon q → IsUnitEdges q →
        powerEnergyWithBot α q ≤ powerEnergyWithBot α poly) ↔
      IsCongruentToRegular poly := by
  have hreg := isConvexSpacePolygon_unitRegularSpace (by omega : 3 ≤ n)
  have hmain := thm_main3_global_polygon hn hα hpoly
  refine ⟨fun hmax ↦ ?_, fun hcongr q _ hqu ↦ ?_⟩
  · exact hmain.2.mp (le_antisymm hmain.1 (hmax (unitRegularSpace n) hreg.1 hreg.2))
  · rw [hmain.2.mpr hcongr]
    exact (thm_main3_global_polygon hn hα hqu.isUnitBoundedEdges).1

/-- Exact unpermuted convexity and regularity recovery for `powerKernel α` (`5 ≤ n`, `α ≤ 2`):
every maximizer of `powerEnergyWithBot α` over unit-bounded `n`-gons in `ℝ³` is a convex space
`n`-gon with all edges of length `1` and congruent to `Polygon.unitRegular n 0 0`. -/
theorem thm_convex1_power_le_two {n : ℕ} (hn : 5 ≤ n) {α : ℝ} (hα : α ≤ 2)
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) n} (hpoly : IsUnitBoundedEdges poly)
    (hmax : ∀ q : Polygon (EuclideanSpace ℝ (Fin 3)) n, IsUnitBoundedEdges q →
      powerEnergyWithBot α q ≤ powerEnergyWithBot α poly) :
    IsConvexSpacePolygon poly ∧ IsUnitEdges poly ∧ IsCongruentToRegular poly := by
  have hreg := isConvexSpacePolygon_unitRegularSpace (by omega : 3 ≤ n)
  have hmain := thm_main3_global_polygon hn hα hpoly
  have hcongr : IsCongruentToRegular poly :=
    hmain.2.mp (le_antisymm hmain.1 (hmax (unitRegularSpace n) hreg.2.isUnitBoundedEdges))
  obtain ⟨hconv, hunit⟩ :=
    isConvexSpacePolygon_and_isUnitEdges_of_isCongruentToRegular (by omega) hcongr
  exact ⟨hconv, hunit, hcongr⟩

/-- Curve version of the main theorem (`5 ≤ n`, `α ≤ 2`): every `NonExtensibleClosedCurve n` has
power energy at most `powerEnergyWithBot α (unitRegularSpace n)`, attains equality iff its vertex
polygon is congruent to `Polygon.unitRegular n 0 0`, and every maximizer is a convex unit-edge
regular `n`-gon tracing straight line segments between consecutive vertices. -/
theorem thm_main3_curve {n : ℕ} (hn : 5 ≤ n) {α : ℝ} (hα : α ≤ 2)
    (γ : NonExtensibleClosedCurve n) :
    powerEnergyWithBot α γ.toPolygon ≤ powerEnergyWithBot α (unitRegularSpace n) ∧
      (powerEnergyWithBot α γ.toPolygon = powerEnergyWithBot α (unitRegularSpace n) ↔
        IsCongruentToRegular γ.toPolygon) ∧
      ((∀ δ : NonExtensibleClosedCurve n,
          powerEnergyWithBot α δ.toPolygon ≤ powerEnergyWithBot α γ.toPolygon) →
        IsConvexSpacePolygon γ.toPolygon ∧ IsUnitEdges γ.toPolygon ∧
          IsCongruentToRegular γ.toPolygon ∧
          ∀ (i : Fin n) {t : ℝ}, 0 ≤ t → t ≤ 1 →
            γ ((i : ℝ) + t) =
              AffineMap.lineMap (γ.toPolygon i) (γ.toPolygon (finRotate n i)) t) := by
  have hmain := thm_main3_global_polygon hn hα γ.isUnitBoundedEdges
  refine ⟨hmain.1, hmain.2, fun hmax ↦ ?_⟩
  obtain ⟨hconv, hunit, hcongr⟩ := thm_convex1_power_le_two hn hα γ.isUnitBoundedEdges
    ((curve_powerEnergyWithBot_max_iff (by omega) α γ).mp hmax)
  exact ⟨hconv, hunit, hcongr, fun i _ ht0 ht1 ↦
    thm_convex1_curve_straight_segments hunit i ht0 ht1⟩

/-- Positive-exponent real-valued polygon version of the main theorem (`5 ≤ n`, `0 < α ≤ 2`). -/
theorem thm_main3_global_polygon_of_pos {n : ℕ} (hn : 5 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) n} (hpoly : IsUnitBoundedEdges poly) :
    powerEnergy α poly ≤ powerEnergy α (unitRegularSpace n) ∧
      (powerEnergy α poly = powerEnergy α (unitRegularSpace n) ↔ IsCongruentToRegular poly) := by
  have hmain := thm_main3_global_polygon hn hα2 hpoly
  rwa [powerEnergyWithBot_eq_coe_of_pos_alpha hα0, powerEnergyWithBot_eq_coe_of_pos_alpha hα0,
    WithBot.coe_le_coe, WithBot.coe_inj] at hmain

/-- Positive-exponent real-valued curve version of the main theorem (`5 ≤ n`, `0 < α ≤ 2`). -/
theorem thm_main3_curve_of_pos {n : ℕ} (hn : 5 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (γ : NonExtensibleClosedCurve n) :
    powerEnergy α γ.toPolygon ≤ powerEnergy α (unitRegularSpace n) ∧
      (powerEnergy α γ.toPolygon = powerEnergy α (unitRegularSpace n) ↔
        IsCongruentToRegular γ.toPolygon) ∧
      ((∀ δ : NonExtensibleClosedCurve n,
          powerEnergy α δ.toPolygon ≤ powerEnergy α γ.toPolygon) →
        IsConvexSpacePolygon γ.toPolygon ∧ IsUnitEdges γ.toPolygon ∧
          IsCongruentToRegular γ.toPolygon ∧
          ∀ (i : Fin n) {t : ℝ}, 0 ≤ t → t ≤ 1 →
            γ ((i : ℝ) + t) =
              AffineMap.lineMap (γ.toPolygon i) (γ.toPolygon (finRotate n i)) t) := by
  have hmain := thm_main3_curve hn hα2 γ
  refine ⟨?_, ?_, fun hmax ↦ hmain.2.2 fun δ ↦ ?_⟩
  · simpa [powerEnergyWithBot_eq_coe_of_pos_alpha hα0] using hmain.1
  · simpa [powerEnergyWithBot_eq_coe_of_pos_alpha hα0] using hmain.2.1
  · rw [powerEnergyWithBot_eq_coe_of_pos_alpha hα0, powerEnergyWithBot_eq_coe_of_pos_alpha hα0,
      WithBot.coe_le_coe]
    exact hmax δ

end MainTheoremFiveGe

/-! ### Section 3: Global Small-Vertex Classifications (`n = 2, 3, 4`) -/

section GlobalSmallCases

/-- Global `n = 2` polygon classification for every `α : ℝ` over unit-bounded `2`-gons in `ℝ³`.
-/
theorem thm_global_two_polygon (α : ℝ) {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 2}
    (hpoly : IsUnitBoundedEdges poly) :
    powerEnergyWithBot α poly ≤ powerEnergyWithBot α (doubleStraightArcSpace 1) ∧
      (powerEnergyWithBot α poly = powerEnergyWithBot α (doubleStraightArcSpace 1) ↔
        IsCongruentToDoubleArc (m := 1) poly) ∧
      ((∀ q : Polygon (EuclideanSpace ℝ (Fin 3)) 2, IsUnitBoundedEdges q →
          powerEnergyWithBot α q ≤ powerEnergyWithBot α poly) →
        IsConvexSpacePolygon poly ∧ IsUnitEdges poly ∧ IsCongruentToDoubleArc (m := 1) poly) := by
  refine ⟨powerEnergyWithBot_two_le α hpoly, powerEnergyWithBot_two_max_iff α hpoly,
    fun hmax ↦ thm_convex1_two (strictMonoOn_powerKernel α) hpoly fun q hq ↦ by
      simpa only [← powerEnergyWithBot_def] using hmax q hq⟩

/-- Global `n = 2` non-extensible closed curve classification for every `α : ℝ`. -/
theorem thm_global_two_curve (α : ℝ) (γ : NonExtensibleClosedCurve 2) :
    powerEnergyWithBot α γ.toPolygon ≤ powerEnergyWithBot α (doubleStraightArcSpace 1) ∧
      (powerEnergyWithBot α γ.toPolygon = powerEnergyWithBot α (doubleStraightArcSpace 1) ↔
        IsCongruentToDoubleArc (m := 1) γ.toPolygon) ∧
      ((∀ δ : NonExtensibleClosedCurve 2,
          powerEnergyWithBot α δ.toPolygon ≤ powerEnergyWithBot α γ.toPolygon) →
        IsConvexSpacePolygon γ.toPolygon ∧ IsUnitEdges γ.toPolygon ∧
          IsCongruentToDoubleArc (m := 1) γ.toPolygon ∧
          ∀ (i : Fin 2) {t : ℝ}, 0 ≤ t → t ≤ 1 →
            γ ((i : ℝ) + t) =
              AffineMap.lineMap (γ.toPolygon i) (γ.toPolygon (finRotate 2 i)) t) := by
  have hg := thm_global_two_polygon α γ.isUnitBoundedEdges
  refine ⟨hg.1, hg.2.1, fun hmax ↦ ?_⟩
  obtain ⟨hconv, hunit, harc⟩ :=
    hg.2.2 ((curve_powerEnergyWithBot_max_iff (by omega) α γ).mp hmax)
  exact ⟨hconv, hunit, harc, fun i _ ht0 ht1 ↦
    thm_convex1_curve_straight_segments hunit i ht0 ht1⟩

/-- Global `n = 3` polygon classification for every `α : ℝ` over unit-bounded `3`-gons in `ℝ³`.
-/
theorem thm_global_three_polygon (α : ℝ) {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 3}
    (hpoly : IsUnitBoundedEdges poly) :
    powerEnergyWithBot α poly ≤ powerEnergyWithBot α (unitRegularSpace 3) ∧
      (powerEnergyWithBot α poly = powerEnergyWithBot α (unitRegularSpace 3) ↔
        IsCongruentToRegular poly) ∧
      ((∀ q : Polygon (EuclideanSpace ℝ (Fin 3)) 3, IsUnitBoundedEdges q →
          powerEnergyWithBot α q ≤ powerEnergyWithBot α poly) →
        IsConvexSpacePolygon poly ∧ IsUnitEdges poly ∧ IsCongruentToRegular poly) := by
  refine ⟨powerEnergyWithBot_three_le α hpoly, powerEnergyWithBot_three_max_iff α hpoly,
    fun hmax ↦ thm_convex1_three (strictMonoOn_powerKernel α) hpoly fun q hq ↦ by
      simpa only [← powerEnergyWithBot_def] using hmax q hq⟩

/-- Global `n = 3` non-extensible closed curve classification for every `α : ℝ`. -/
theorem thm_global_three_curve (α : ℝ) (γ : NonExtensibleClosedCurve 3) :
    powerEnergyWithBot α γ.toPolygon ≤ powerEnergyWithBot α (unitRegularSpace 3) ∧
      (powerEnergyWithBot α γ.toPolygon = powerEnergyWithBot α (unitRegularSpace 3) ↔
        IsCongruentToRegular γ.toPolygon) ∧
      ((∀ δ : NonExtensibleClosedCurve 3,
          powerEnergyWithBot α δ.toPolygon ≤ powerEnergyWithBot α γ.toPolygon) →
        IsConvexSpacePolygon γ.toPolygon ∧ IsUnitEdges γ.toPolygon ∧
          IsCongruentToRegular γ.toPolygon ∧
          ∀ (i : Fin 3) {t : ℝ}, 0 ≤ t → t ≤ 1 →
            γ ((i : ℝ) + t) =
              AffineMap.lineMap (γ.toPolygon i) (γ.toPolygon (finRotate 3 i)) t) := by
  have hg := thm_global_three_polygon α γ.isUnitBoundedEdges
  refine ⟨hg.1, hg.2.1, fun hmax ↦ ?_⟩
  obtain ⟨hconv, hunit, hreg⟩ :=
    hg.2.2 ((curve_powerEnergyWithBot_max_iff (by omega) α γ).mp hmax)
  exact ⟨hconv, hunit, hreg, fun i _ ht0 ht1 ↦
    thm_convex1_curve_straight_segments hunit i ht0 ht1⟩

/-- Global `n = 4` polygon classification for `α < 2` over unit-bounded `4`-gons in `ℝ³`. -/
theorem thm_global_four_lt_two_polygon {α : ℝ} (hα : α < 2)
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 4} (hpoly : IsUnitBoundedEdges poly) :
    powerEnergyWithBot α poly ≤ powerEnergyWithBot α (unitRegularSpace 4) ∧
      (powerEnergyWithBot α poly = powerEnergyWithBot α (unitRegularSpace 4) ↔
        IsCongruentToRegular poly) ∧
      ((∀ q : Polygon (EuclideanSpace ℝ (Fin 3)) 4, IsUnitBoundedEdges q →
          powerEnergyWithBot α q ≤ powerEnergyWithBot α poly) →
        IsConvexSpacePolygon poly ∧ IsUnitEdges poly ∧ IsCongruentToRegular poly) := by
  obtain ⟨m, hm_bdd, hm_max⟩ := exists_max_powerEnergyWithBot_polygon 4 α
  have hm_cu := thm_convex1_four_power hm_bdd hm_max
  have hle : powerEnergyWithBot α poly ≤ powerEnergyWithBot α (unitRegularSpace 4) :=
    (hm_max poly hpoly).trans (powerEnergyWithBot_four_le_of_lt_two hα hm_cu.1 hm_cu.2)
  have hreg_cu := isConvexSpacePolygon_unitRegularSpace (by omega : 3 ≤ 4)
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hcongr ↦ ?_⟩, fun hmax ↦ ?_⟩
  · have hp_cu := thm_convex1_four_power hpoly fun q hq ↦
      (hm_max q hq).trans
        ((powerEnergyWithBot_four_le_of_lt_two hα hm_cu.1 hm_cu.2).trans_eq heq.symm)
    exact (powerEnergyWithBot_four_eq_regular_iff_of_lt_two hα hp_cu.1 hp_cu.2).mp heq
  · obtain ⟨τ, hτ, rfl⟩ := isCongruentToRegular_iff.mp hcongr
    rw [unitRegularSpace_def, powerEnergyWithBot_map_isometry hτ,
      powerEnergyWithBot_map_isometry isometry_stdEmbed23]
  · have hp_cu := thm_convex1_four_power hpoly hmax
    have heq := le_antisymm hle (hmax (unitRegularSpace 4) hreg_cu.2.isUnitBoundedEdges)
    exact ⟨hp_cu.1, hp_cu.2,
      (powerEnergyWithBot_four_eq_regular_iff_of_lt_two hα hp_cu.1 hp_cu.2).mp heq⟩

/-- Global `n = 4` non-extensible closed curve classification for `α < 2`. -/
theorem thm_global_four_lt_two_curve {α : ℝ} (hα : α < 2) (γ : NonExtensibleClosedCurve 4) :
    powerEnergyWithBot α γ.toPolygon ≤ powerEnergyWithBot α (unitRegularSpace 4) ∧
      (powerEnergyWithBot α γ.toPolygon = powerEnergyWithBot α (unitRegularSpace 4) ↔
        IsCongruentToRegular γ.toPolygon) ∧
      ((∀ δ : NonExtensibleClosedCurve 4,
          powerEnergyWithBot α δ.toPolygon ≤ powerEnergyWithBot α γ.toPolygon) →
        IsConvexSpacePolygon γ.toPolygon ∧ IsUnitEdges γ.toPolygon ∧
          IsCongruentToRegular γ.toPolygon ∧
          ∀ (i : Fin 4) {t : ℝ}, 0 ≤ t → t ≤ 1 →
            γ ((i : ℝ) + t) =
              AffineMap.lineMap (γ.toPolygon i) (γ.toPolygon (finRotate 4 i)) t) := by
  have hg := thm_global_four_lt_two_polygon hα γ.isUnitBoundedEdges
  refine ⟨hg.1, hg.2.1, fun hmax ↦ ?_⟩
  obtain ⟨hconv, hunit, hreg⟩ :=
    hg.2.2 ((curve_powerEnergyWithBot_max_iff (by omega) α γ).mp hmax)
  exact ⟨hconv, hunit, hreg, fun i _ ht0 ht1 ↦
    thm_convex1_curve_straight_segments hunit i ht0 ht1⟩

private lemma powerEnergy_two_four_eq {P : Type*} [PseudoMetricSpace P] (poly : Polygon P 4) :
    powerEnergy 2 poly =
      (∑ i : Fin 4, poly.edgeLength i ^ 2) +
        dist (poly 0) (poly 2) ^ 2 + dist (poly 1) (poly 3) ^ 2 := by
  rw [powerEnergy_def, pairEnergy_def, Fin.sum_univ_four,
    show Finset.Ioi (0 : Fin 4) = {1, 2, 3} by decide,
    show Finset.Ioi (1 : Fin 4) = {2, 3} by decide,
    show Finset.Ioi (2 : Fin 4) = {3} by decide,
    show Finset.Ioi (3 : Fin 4) = ∅ by decide,
    Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
    Finset.sum_singleton, Finset.sum_empty, add_zero, Fin.sum_univ_four]
  simp only [powerKernel_pos 2 two_pos, Real.rpow_two, Polygon.edgeLength_def,
    show finRotate 4 0 = 1 by decide, show finRotate 4 1 = 2 by decide,
    show finRotate 4 2 = 3 by decide, show finRotate 4 3 = 0 by decide]
  rw [dist_comm (poly 3) (poly 0)]
  ring

/-- Global `n = 4`, `α = 2` polygon classification over unit-bounded `4`-gons in `ℝ³`:
`powerEnergy 2 poly ≤ 8`, with equality iff `poly` has unit edges and bisecting diagonals
(`midpoint ℝ (poly 0) (poly 2) = midpoint ℝ (poly 1) (poly 3)`), which implies
`IsConvexSpacePolygon poly ∧ IsUnitEdges poly`. -/
theorem thm_global_four_two_polygon {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 4}
    (hpoly : IsUnitBoundedEdges poly) :
    powerEnergy 2 poly ≤ 8 ∧
      (powerEnergy 2 poly = 8 ↔
        IsUnitEdges poly ∧ midpoint ℝ (poly 0) (poly 2) = midpoint ℝ (poly 1) (poly 3)) ∧
      (powerEnergy 2 poly = 8 → IsConvexSpacePolygon poly ∧ IsUnitEdges poly) := by
  have hedge_le : ∀ i : Fin 4, poly.edgeLength i ^ 2 ≤ 1 := fun i ↦ by
    have hi := isUnitBoundedEdges_iff.mp hpoly i
    have hnn := poly.edgeLength_nonneg i
    nlinarith
  have hsum_le : ∑ i : Fin 4, poly.edgeLength i ^ 2 ≤ 4 := by
    calc
      ∑ i : Fin 4, poly.edgeLength i ^ 2 ≤ ∑ _i : Fin 4, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hedge_le i
      _ = 4 := by norm_num
  have hdiag_le : dist (poly 0) (poly 2) ^ 2 + dist (poly 1) (poly 3) ^ 2 ≤
      ∑ i : Fin 4, poly.edgeLength i ^ 2 := Polygon.diag_sq_le_sum_edgeLength_sq_four poly
  have hE := powerEnergy_two_four_eq poly
  have hle8 : powerEnergy 2 poly ≤ 8 := by linarith
  have heq_iff : powerEnergy 2 poly = 8 ↔
      IsUnitEdges poly ∧ midpoint ℝ (poly 0) (poly 2) = midpoint ℝ (poly 1) (poly 3) := by
    constructor
    · intro h8
      have hsum4 : ∑ i : Fin 4, poly.edgeLength i ^ 2 = 4 := by linarith
      have hdiag_eq : ∑ i : Fin 4, poly.edgeLength i ^ 2 =
          dist (poly 0) (poly 2) ^ 2 + dist (poly 1) (poly 3) ^ 2 := by linarith
      have hunit : IsUnitEdges poly := isUnitEdges_iff.mpr fun i ↦ by
        have hsq : poly.edgeLength i ^ 2 = 1 := by
          by_contra hne
          have hlt : poly.edgeLength i ^ 2 < 1 := lt_of_le_of_ne (hedge_le i) hne
          have hsum_lt : ∑ j : Fin 4, poly.edgeLength j ^ 2 < ∑ _j : Fin 4, (1 : ℝ) :=
            Finset.sum_lt_sum (fun j _ ↦ hedge_le j) ⟨i, Finset.mem_univ i, hlt⟩
          norm_num at hsum_lt
          linarith
        exact (sq_eq_sq₀ (poly.edgeLength_nonneg i) zero_le_one).mp (by rw [hsq, one_pow])
      exact ⟨hunit, (Polygon.sum_edgeLength_sq_four_eq_diag_sq_iff poly).mp hdiag_eq⟩
    · rintro ⟨hunit, hmid⟩
      have hsum4 : ∑ i : Fin 4, poly.edgeLength i ^ 2 = 4 := by
        rw [Finset.sum_congr rfl fun i _ ↦ by rw [isUnitEdges_iff.mp hunit i, one_pow]]
        norm_num
      have hdiag_eq := (Polygon.sum_edgeLength_sq_four_eq_diag_sq_iff poly).mpr hmid
      linarith
  refine ⟨hle8, heq_iff, fun h8 ↦ ?_⟩
  refine thm_convex1_four_power (α := 2) hpoly fun q hq ↦ ?_
  rw [powerEnergyWithBot_eq_coe_of_pos_alpha two_pos,
    powerEnergyWithBot_eq_coe_of_pos_alpha two_pos, WithBot.coe_le_coe, h8]
  have hq_diag := Polygon.diag_sq_le_sum_edgeLength_sq_four q
  have hq_sum : ∑ i : Fin 4, q.edgeLength i ^ 2 ≤ 4 := by
    calc
      ∑ i : Fin 4, q.edgeLength i ^ 2 ≤ ∑ _i : Fin 4, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by
          have hi := isUnitBoundedEdges_iff.mp hq i
          have hnn := q.edgeLength_nonneg i
          nlinarith
      _ = 4 := by norm_num
  linarith [powerEnergy_two_four_eq q]

/-- Global `n = 4`, `α = 2` non-extensible closed curve classification. -/
theorem thm_global_four_two_curve (γ : NonExtensibleClosedCurve 4) :
    powerEnergy 2 γ.toPolygon ≤ 8 ∧
      (powerEnergy 2 γ.toPolygon = 8 ↔
        IsUnitEdges γ.toPolygon ∧
          midpoint ℝ (γ.toPolygon 0) (γ.toPolygon 2) =
            midpoint ℝ (γ.toPolygon 1) (γ.toPolygon 3)) ∧
      (powerEnergy 2 γ.toPolygon = 8 →
        IsConvexSpacePolygon γ.toPolygon ∧ IsUnitEdges γ.toPolygon ∧
          ∀ (i : Fin 4) {t : ℝ}, 0 ≤ t → t ≤ 1 →
            γ ((i : ℝ) + t) =
              AffineMap.lineMap (γ.toPolygon i) (γ.toPolygon (finRotate 4 i)) t) := by
  have hg := thm_global_four_two_polygon γ.isUnitBoundedEdges
  refine ⟨hg.1, hg.2.1, fun h8 ↦ ?_⟩
  obtain ⟨hconv, hunit⟩ := hg.2.2 h8
  exact ⟨hconv, hunit, fun i _ ht0 ht1 ↦ thm_convex1_curve_straight_segments hunit i ht0 ht1⟩

/-- Global `n = 4` polygon classification for `2 < α` over unit-bounded `4`-gons in `ℝ³`. -/
theorem thm_global_four_two_lt_polygon {α : ℝ} (hα : 2 < α)
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 4} (hpoly : IsUnitBoundedEdges poly) :
    powerEnergy α poly ≤ powerEnergy α (doubleStraightArcSpace 2) ∧
      (powerEnergy α poly = powerEnergy α (doubleStraightArcSpace 2) ↔
        IsCongruentToDoubleArc (m := 2) poly) ∧
      ((∀ q : Polygon (EuclideanSpace ℝ (Fin 3)) 4, IsUnitBoundedEdges q →
          powerEnergy α q ≤ powerEnergy α poly) →
        IsConvexSpacePolygon poly ∧ IsUnitEdges poly ∧ IsCongruentToDoubleArc (m := 2) poly) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨m, hm_bdd, hm_max⟩ := exists_max_powerEnergyWithBot_polygon 4 α
  have hm_cu := thm_convex1_four_power hm_bdd hm_max
  have hm_le_bot : powerEnergyWithBot α m ≤ powerEnergyWithBot α (doubleStraightArcSpace 2) :=
    powerEnergyWithBot_four_le_of_two_lt hα hm_cu.1 hm_cu.2
  have hle_bot : powerEnergyWithBot α poly ≤ powerEnergyWithBot α (doubleStraightArcSpace 2) :=
    (hm_max poly hpoly).trans hm_le_bot
  have hle : powerEnergy α poly ≤ powerEnergy α (doubleStraightArcSpace 2) := by
    rwa [powerEnergyWithBot_eq_coe_of_pos_alpha hα0, powerEnergyWithBot_eq_coe_of_pos_alpha hα0,
      WithBot.coe_le_coe] at hle_bot
  have harc_cu := isConvexSpacePolygon_doubleStraightArcSpace (m := 2) (by omega)
  refine ⟨hle, ⟨fun heq ↦ ?_, fun harc ↦ ?_⟩, fun hmax ↦ ?_⟩
  · have hmax_bot : ∀ q : Polygon (EuclideanSpace ℝ (Fin 3)) 4, IsUnitBoundedEdges q →
        powerEnergyWithBot α q ≤ powerEnergyWithBot α poly := fun q hq ↦ by
      rw [powerEnergyWithBot_eq_coe_of_pos_alpha hα0, powerEnergyWithBot_eq_coe_of_pos_alpha hα0,
        WithBot.coe_le_coe, heq]
      have hq_bot := (hm_max q hq).trans hm_le_bot
      rwa [powerEnergyWithBot_eq_coe_of_pos_alpha hα0, powerEnergyWithBot_eq_coe_of_pos_alpha hα0,
        WithBot.coe_le_coe] at hq_bot
    have hp_cu := thm_convex1_four_power hpoly hmax_bot
    exact (powerEnergy_four_eq_doubleArc_iff_of_two_lt hα hp_cu.1 hp_cu.2).mp heq
  · obtain ⟨τ, s, hτ, hrot⟩ := isCongruentToDoubleArc_iff.mp harc
    have hrot_bot : powerEnergyWithBot α (Polygon.rotate^[s] poly) =
        powerEnergyWithBot α (doubleStraightArcSpace 2) := by
      rw [hrot, doubleStraightArcSpace_def, powerEnergyWithBot_map_isometry hτ,
        powerEnergyWithBot_map_isometry isometry_stdEmbed23]
    rw [powerEnergyWithBot_rotate_iterate, powerEnergyWithBot_eq_coe_of_pos_alpha hα0,
      powerEnergyWithBot_eq_coe_of_pos_alpha hα0, WithBot.coe_inj] at hrot_bot
    exact hrot_bot
  · have hmax_bot : ∀ q : Polygon (EuclideanSpace ℝ (Fin 3)) 4, IsUnitBoundedEdges q →
        powerEnergyWithBot α q ≤ powerEnergyWithBot α poly := fun q hq ↦ by
      rw [powerEnergyWithBot_eq_coe_of_pos_alpha hα0, powerEnergyWithBot_eq_coe_of_pos_alpha hα0,
        WithBot.coe_le_coe]
      exact hmax q hq
    have hp_cu := thm_convex1_four_power hpoly hmax_bot
    have heq := le_antisymm hle (hmax (doubleStraightArcSpace 2) harc_cu.2.isUnitBoundedEdges)
    exact ⟨hp_cu.1, hp_cu.2,
      (powerEnergy_four_eq_doubleArc_iff_of_two_lt hα hp_cu.1 hp_cu.2).mp heq⟩

/-- Global `n = 4`, `2 < α` non-extensible closed curve classification. -/
theorem thm_global_four_two_lt_curve {α : ℝ} (hα : 2 < α) (γ : NonExtensibleClosedCurve 4) :
    powerEnergy α γ.toPolygon ≤ powerEnergy α (doubleStraightArcSpace 2) ∧
      (powerEnergy α γ.toPolygon = powerEnergy α (doubleStraightArcSpace 2) ↔
        IsCongruentToDoubleArc (m := 2) γ.toPolygon) ∧
      ((∀ δ : NonExtensibleClosedCurve 4,
          powerEnergy α δ.toPolygon ≤ powerEnergy α γ.toPolygon) →
        IsConvexSpacePolygon γ.toPolygon ∧ IsUnitEdges γ.toPolygon ∧
          IsCongruentToDoubleArc (m := 2) γ.toPolygon ∧
          ∀ (i : Fin 4) {t : ℝ}, 0 ≤ t → t ≤ 1 →
            γ ((i : ℝ) + t) =
              AffineMap.lineMap (γ.toPolygon i) (γ.toPolygon (finRotate 4 i)) t) := by
  have hg := thm_global_four_two_lt_polygon hα γ.isUnitBoundedEdges
  refine ⟨hg.1, hg.2.1, fun hmax ↦ ?_⟩
  obtain ⟨hconv, hunit, harc⟩ := hg.2.2 fun r hr ↦ by
    obtain ⟨δ, hδ, _⟩ := exists_nonExtensibleClosedCurve_toPolygon_eq (by omega : 1 ≤ 4) hr
    rw [← hδ]
    exact hmax δ
  exact ⟨hconv, hunit, harc, fun i _ ht0 ht1 ↦ thm_convex1_curve_straight_segments hunit i ht0 ht1⟩

end GlobalSmallCases

end Papers.arxiv_2306_10488
