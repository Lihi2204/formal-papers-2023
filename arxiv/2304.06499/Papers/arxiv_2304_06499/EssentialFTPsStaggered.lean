module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Segal, Aharon Bar-Gill, Nahum
   Shimkin, "Altitude-Loss Optimal Glides in Engine Failure Emergencies -- Accounting for Ground
   Obstacles and Wind", arXiv:2304.06499 (v1), https://arxiv.org/abs/2304.06499v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06499.EssentialFTPsWitnesses

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Staggered Two-Obstacle Theorem 3 Counterexample (`arXiv:2304.06499v1`)

Concrete staggered two-obstacle counterexample demonstrating why selecting the single obstacle with
the largest FTP count fails to characterize ALO trajectories in multi-obstacle scenes under Section
III.B (Definition 6 and Theorem 3, `thrm:TangentCountToObstacle`) of Segal, Bar-Gill, and Shimkin
(`arXiv:2304.06499v1`), proved under standard Lean axioms:

* **Staggered two-obstacle ALO counterexample (`staggeredObs_*`)**: for
  `O₁ = (100, 110) × (-40, 5)` (`staggeredObsO1`) and `O₂ = (140, 180) × (-35, 25)` between
  `P_A = (0, 0)` and `P_B = (250, 0)`, `O₁` alone has `((100, -40), (100, 5))` as an essential
  FTP pair (`staggeredObs_O1_has_two_essential_FTPs`) and in the joint terrain `O₁` produces two
  standard FTPs `(100, -40)` and `(100, 5)` while `O₂` produces only one standard FTP `(140, 25)`
  (`staggeredObs_standardFTPs`, `staggeredObs_standardFTP_subset`), yet every ALO trajectory
  bypasses above `O₂` (`staggeredObsBypassTrajectory_isALO`) and never begins with a fixed-heading
  segment to either FTP of `O₁` (`staggeredObs_no_O1_ALO`), refuting the single-obstacle
  largest-tangent-count claim of Theorem 3 (`staggeredObs_refutes_largest_tangent_count`).
-/

public section

namespace Papers.arxiv_2304_06499

open Real MeasureTheory
open scoped Topology RealInnerProductSpace

/-! ### 0. Private Zero-Wind Slope & Trajectory Splitting Helpers -/

private lemma aloManifold_zero_eq (dp : EuclideanSpace ℝ (Fin 2)) :
    cessna172Params.aloManifold 0 dp = witnessZeroWindSlope * ‖dp‖ := by
  rw [AircraftParams.aloManifold_def, witnessZeroWindSlope_def]
  have h1 : inPlaneWind 0 (groundHeading dp) = 0 := by rw [inPlaneWind_def]; simp
  have h2 : crosswind 0 (groundHeading dp) = 0 := by rw [crosswind_def]; simp
  rw [h1, h2, mul_comm]

private lemma witnessZeroWindSlope_pos : 0 < witnessZeroWindSlope := by
  rw [witnessZeroWindSlope_def]
  exact cessna172Params.glideSlope_pos (cessna172Params.vOpt_gt_minFeasibleSpeed
    (by rw [minFeasibleSpeed_def, cessna172Params_V_max]; norm_num))

private lemma witnessZeroWindSlope_le_one : witnessZeroWindSlope ≤ 1 := by
  rw [witnessZeroWindSlope_def]
  have hle := cessna172Params.glideSlope_vOpt_le (W_par := 0) (W_perp := 0)
    cessna172Params.vStall_one_le_vMax le_rfl
    (by rw [minFeasibleSpeed_def, cessna172Params_V_max]; norm_num)
  have hgs : cessna172Params.glideSlope 0 0 cessna172Params.V_max ≤ 1 := by
    rw [AircraftParams.glideSlope_def, groundSpeed_def,
      cessna172Params.sinkRate_eq_basicSinkRate (ne_of_gt cessna172Params.hV_max) 0,
      loadFactor_def, Real.cos_zero, cessna172Params_ρ, cessna172Params_S, cessna172Params_C_D0,
      cessna172Params_K, cessna172Params_m, cessna172Params_g, cessna172Params_V_max,
      show (65 : ℝ) ^ 2 - 0 ^ 2 = 65 ^ 2 by ring, Real.sqrt_sq (by norm_num)]; norm_num
  exact le_trans hle hgs

private lemma exists_gridIdx_interval {a b Δ x : ℝ} {k₀ len : ℕ} (hΔ : 0 < Δ)
    (hlen : 0 < len) (hb : b = a + (len : ℝ) * Δ) (hx1 : a ≤ x) (hx2 : x ≤ b) :
    ∃ idx : ℕ, k₀ ≤ idx ∧ idx ≤ k₀ + len - 1 ∧
      a - (k₀ : ℝ) * Δ + (idx : ℝ) * Δ ≤ x ∧
      x ≤ a - (k₀ : ℝ) * Δ + ((idx : ℝ) + 1) * Δ := by
  let f : ℕ := if x = b then len - 1 else ⌊(x - a) / Δ⌋₊
  have hf : f ≤ len - 1 ∧ (f : ℝ) * Δ ≤ x - a ∧ x - a ≤ ((f : ℝ) + 1) * Δ := by
    dsimp only [f]; split_ifs with htop
    · have hlen' : ((len - 1 : ℕ) : ℝ) = (len : ℝ) - 1 := by
        rw [Nat.cast_sub hlen, Nat.cast_one]
      refine ⟨le_rfl, ?_, ?_⟩ <;> rw [hlen'] <;> nlinarith
    · have hlt : x < b := lt_of_le_of_ne hx2 htop
      have hdiv_nn : 0 ≤ (x - a) / Δ := div_nonneg (sub_nonneg.mpr hx1) hΔ.le
      have hfl_le : (⌊(x - a) / Δ⌋₊ : ℝ) ≤ (x - a) / Δ := Nat.floor_le hdiv_nn
      have hfl_lt_r : (⌊(x - a) / Δ⌋₊ : ℝ) < len := by
        have : (x - a) / Δ < len := (div_lt_iff₀ hΔ).mpr (by linarith)
        linarith
      have hfl_lt : ⌊(x - a) / Δ⌋₊ < len := by exact_mod_cast hfl_lt_r
      have hfl_gt : (x - a) / Δ < (⌊(x - a) / Δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      exact ⟨by omega, (le_div_iff₀ hΔ).mp hfl_le, (div_lt_iff₀ hΔ).mp hfl_gt |>.le⟩
  refine ⟨k₀ + f, Nat.le_add_right _ _, by omega, ?_, ?_⟩
  · rw [Nat.cast_add, add_mul]; linarith
  · rw [Nat.cast_add, add_mul, add_mul]; linarith

private lemma interior_union_sep_boxes {x₁ x₂ y₁ y₂ x₃ x₄ y₃ y₄ sep : ℝ}
    (hx12 : x₂ < sep) (hx34 : sep < x₃) :
    interior ({Q : EuclideanSpace ℝ (Fin 2) | x₁ ≤ Q 0 ∧ Q 0 ≤ x₂ ∧ y₁ ≤ Q 1 ∧ Q 1 ≤ y₂} ∪
        {Q | x₃ ≤ Q 0 ∧ Q 0 ≤ x₄ ∧ y₃ ≤ Q 1 ∧ Q 1 ≤ y₄}) =
      {Q | x₁ < Q 0 ∧ Q 0 < x₂ ∧ y₁ < Q 1 ∧ Q 1 < y₂} ∪
      {Q | x₃ < Q 0 ∧ Q 0 < x₄ ∧ y₃ < Q 1 ∧ Q 1 < y₄} := by
  refine Set.Subset.antisymm (fun Q hQ => ?_) (by
    rw [← interior_closedBox x₁ x₂ y₁ y₂, ← interior_closedBox x₃ x₄ y₃ y₄]
    exact Set.union_subset (interior_mono Set.subset_union_left)
      (interior_mono Set.subset_union_right))
  rcases interior_subset hQ with h1 | h2
  · left; rw [← interior_closedBox x₁ x₂ y₁ y₂]
    refine interior_maximal ?_ (isOpen_interior.inter (isOpen_lt0 sep))
      ⟨hQ, by change Q 0 < sep; linarith [h1.2.1]⟩
    rintro R ⟨hR1, hR2⟩
    exact (interior_subset hR1).elim id fun r =>
      False.elim (by have : R 0 < sep := hR2; linarith [r.1])
  · right; rw [← interior_closedBox x₃ x₄ y₃ y₄]
    refine interior_maximal ?_ (isOpen_interior.inter (isOpen_gt0 sep))
      ⟨hQ, by change sep < Q 0; linarith [h2.1]⟩
    rintro R ⟨hR1, hR2⟩
    exact (interior_subset hR1).elim (fun r =>
      False.elim (by have : sep < R 0 := hR2; linarith [r.2.1])) id

private lemma fin2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext k; fin_cases k <;> [exact h0; exact h1]

private lemma freeSpace_three_seg_lower_bound {P_A P_B : EuclideanSpace ℝ (Fin 2)}
    (γ : FreeSpaceTrajectory cessna172Params 0 P_A P_B)
    {t_a t_b : ℝ} (ha : t_a ∈ Set.Icc 0 γ.t_f) (hab : t_a ≤ t_b) (hb : t_b ≤ γ.t_f) :
    witnessZeroWindSlope *
        (‖γ.pos t_a - P_A‖ + ‖γ.pos t_b - γ.pos t_a‖ + ‖P_B - γ.pos t_b‖) ≤
      γ.cost := by
  let σ₁ := γ.prefix ha
  let γ_suf := γ.suffix ha
  have htb' : t_b - t_a ∈ Set.Icc 0 γ_suf.t_f :=
    ⟨sub_nonneg.mpr hab, by rw [FreeSpaceTrajectory.suffix_t_f]; exact sub_le_sub_right hb t_a⟩
  let σ₂ := γ_suf.prefix htb'
  let σ₃ := γ_suf.suffix htb'
  have hpos_tb : γ_suf.pos (t_b - t_a) = γ.pos t_b := by
    rw [FreeSpaceTrajectory.suffix_pos, add_sub_cancel]
  have h1 : witnessZeroWindSlope * ‖γ.pos t_a - P_A‖ ≤ σ₁.cost := by
    simpa [aloManifold_zero_eq] using theorem1_freeSpace_lower_bound cessnaZeroWind_lt σ₁
  have h2_raw : witnessZeroWindSlope * ‖γ_suf.pos (t_b - t_a) - γ.pos t_a‖ ≤ σ₂.cost := by
    simpa [aloManifold_zero_eq] using theorem1_freeSpace_lower_bound cessnaZeroWind_lt σ₂
  have h2 : witnessZeroWindSlope * ‖γ.pos t_b - γ.pos t_a‖ ≤ σ₂.cost := by
    have hn : ‖γ_suf.pos (t_b - t_a) - γ.pos t_a‖ = ‖γ.pos t_b - γ.pos t_a‖ := by rw [hpos_tb]
    rw [← hn]; exact h2_raw
  have h3_raw : witnessZeroWindSlope * ‖P_B - γ_suf.pos (t_b - t_a)‖ ≤ σ₃.cost := by
    simpa [aloManifold_zero_eq] using theorem1_freeSpace_lower_bound cessnaZeroWind_lt σ₃
  have h3 : witnessZeroWindSlope * ‖P_B - γ.pos t_b‖ ≤ σ₃.cost := by
    have hn : ‖P_B - γ_suf.pos (t_b - t_a)‖ = ‖P_B - γ.pos t_b‖ := by rw [hpos_tb]
    rw [← hn]; exact h3_raw
  have hsum : γ.cost = σ₁.cost + σ₂.cost + σ₃.cost := by
    linarith [FreeSpaceTrajectory.prefix_cost γ ha, FreeSpaceTrajectory.suffix_cost γ ha,
      FreeSpaceTrajectory.prefix_cost γ_suf htb', FreeSpaceTrajectory.suffix_cost γ_suf htb']
  linarith

/-! ### 1. Multi-Obstacle Essential-Pair Counterexample (`twoObs`) -/
/-! ### 1. Staggered Two-Obstacle ALO Counterexample (`staggeredObs`) -/

/-- Starting horizontal point `P_A = (0, 0)` for the staggered two-obstacle counterexample. -/
noncomputable def staggeredObsPA : EuclideanSpace ℝ (Fin 2) := witnessPt 0 0

/-- Definitional unfolding of `staggeredObsPA`. -/
theorem staggeredObsPA_def : staggeredObsPA = witnessPt 0 0 := by rfl

/-- Target horizontal point `P_B = (250, 0)` for the staggered two-obstacle counterexample. -/
noncomputable def staggeredObsPB : EuclideanSpace ℝ (Fin 2) := witnessPt 250 0

/-- Definitional unfolding of `staggeredObsPB`. -/
theorem staggeredObsPB_def : staggeredObsPB = witnessPt 250 0 := by rfl

/-- Staggered two-obstacle union `O₁ ∪ O₂` with `O₁ = (100, 110) × (-40, 5)` and
`O₂ = (140, 180) × (-35, 25)`. -/
def staggeredObsObst : Set (EuclideanSpace ℝ (Fin 2)) :=
  {Q | 100 < Q 0 ∧ Q 0 < 110 ∧ -40 < Q 1 ∧ Q 1 < 5} ∪
  {Q | 140 < Q 0 ∧ Q 0 < 180 ∧ -35 < Q 1 ∧ Q 1 < 25}

/-- Definitional unfolding of `staggeredObsObst`. -/
theorem staggeredObsObst_def :
    staggeredObsObst =
      ({Q : EuclideanSpace ℝ (Fin 2) | 100 < Q 0 ∧ Q 0 < 110 ∧ -40 < Q 1 ∧ Q 1 < 5} ∪
       {Q | 140 < Q 0 ∧ Q 0 < 180 ∧ -35 < Q 1 ∧ Q 1 < 25}) := by rfl

/-- Free space `staggeredObsObstᶜ` of the staggered two-obstacle counterexample. -/
def staggeredObsFree : Set (EuclideanSpace ℝ (Fin 2)) := staggeredObsObstᶜ

/-- Definitional unfolding of `staggeredObsFree`. -/
theorem staggeredObsFree_def : staggeredObsFree = staggeredObsObstᶜ := by rfl

/-- `9 × 14` `DiscreteDTM` realizing `staggeredObsFree` via safe squares. -/
noncomputable def staggeredObsDTM : DiscreteDTM where
  M := 9
  N := 14
  hM := by omega
  hN := by omega
  origin := witnessPt 100 (-40)
  ΔX := 10
  ΔY := 5
  hΔX := by norm_num
  hΔY := by norm_num
  dtm m n :=
    if (m.1 = 0 ∧ n.1 ≤ 8) ∨ (5 ≤ m.1 ∧ m.1 ≤ 8 ∧ 2 ≤ n.1 ∧ n.1 ≤ 13) then 3000 else -10000

private lemma staggeredObsDTM_origin : staggeredObsDTM.origin = witnessPt 100 (-40) := by rfl
private lemma staggeredObsDTM_ΔX : staggeredObsDTM.ΔX = 10 := by rfl
private lemma staggeredObsDTM_ΔY : staggeredObsDTM.ΔY = 5 := by rfl

/-- Continuous-space DTM realizing `staggeredObsObst` above a valley floor
`-10000 - 10 * ‖P‖`. -/
noncomputable def staggeredObsContDTM (P : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  @ite _ (P ∈ staggeredObsObst) (Classical.propDecidable _) 3000 (-10000 - 10 * ‖P‖)

/-- Definitional unfolding of `staggeredObsContDTM`. -/
theorem staggeredObsContDTM_def (P : EuclideanSpace ℝ (Fin 2)) :
    staggeredObsContDTM P =
      @ite _ (P ∈ staggeredObsObst) (Classical.propDecidable _) 3000 (-10000 - 10 * ‖P‖) := by
  rfl

private lemma staggeredObsObst_mem_witnessPt {x y : ℝ} :
    witnessPt x y ∈ staggeredObsObst ↔
      (100 < x ∧ x < 110 ∧ -40 < y ∧ y < 5) ∨ (140 < x ∧ x < 180 ∧ -35 < y ∧ y < 25) := by
  rw [staggeredObsObst_def]
  simp only [Set.mem_union, Set.mem_ofPred_eq, witnessPt_zero, witnessPt_one]

private lemma staggeredObs_discreteLO_sign {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hPnorm : ‖P‖ ≤ 300) (hd : d ∈ Set.Icc (0 : ℝ) 300)
    (m : Fin staggeredObsDTM.M) (n : Fin staggeredObsDTM.N) :
    ((m.1 = 0 ∧ n.1 ≤ 8) ∨ (5 ≤ m.1 ∧ m.1 ≤ 8 ∧ 2 ≤ n.1 ∧ n.1 ≤ 13) →
      staggeredObsDTM.discreteLO cessna172Params 0 P (-2000 + d) m n < 0) ∧
    (¬ ((m.1 = 0 ∧ n.1 ≤ 8) ∨ (5 ≤ m.1 ∧ m.1 ≤ 8 ∧ 2 ≤ n.1 ∧ n.1 ≤ 13)) →
      0 ≤ staggeredObsDTM.discreteLO cessna172Params 0 P (-2000 + d) m n) := by
  have hs := discreteLO_sign_of_box staggeredObsDTM
    (by rw [staggeredObsDTM_origin, witnessPt_zero] : staggeredObsDTM.origin 0 = 100)
    (by rw [staggeredObsDTM_origin, witnessPt_one] : staggeredObsDTM.origin 1 = -40)
    staggeredObsDTM_ΔX staggeredObsDTM_ΔY
    ⟨by norm_num, by dsimp [staggeredObsDTM]; norm_num⟩
    ⟨by norm_num, by dsimp [staggeredObsDTM]; norm_num⟩ ⟨by norm_num, by norm_num⟩ hPnorm hd m n
  exact ⟨fun hp => hs.1 (ite_eq_left_iff.mpr fun h => (h hp).elim),
    fun hp => hs.2 (ite_eq_right_iff.mpr fun h => (hp h).elim)⟩

private lemma staggeredObs_isSafeCell_iff {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hPnorm : ‖P‖ ≤ 300) (hd : d ∈ Set.Icc (0 : ℝ) 300) (c : staggeredObsDTM.Cell) :
    ¬ staggeredObsDTM.IsSafeCell
        (staggeredObsDTM.discreteLO cessna172Params 0 P (-2000 + d)) c ↔
      (c.1.1.1 = 0 ∧ c.1.2.1 ≤ 8) ∨ (4 ≤ c.1.1.1 ∧ 1 ≤ c.1.2.1) := by
  have hsign := staggeredObs_discreteLO_sign hPnorm hd; rw [DiscreteDTM.isSafeCell_def]
  have hm8 : c.1.1.1 < 8 := by have : c.1.1.1 + 1 < 9 := c.2.1; omega
  have hn13 : c.1.2.1 < 13 := by have : c.1.2.1 + 1 < 14 := c.2.2; omega
  refine ⟨fun hnot => by_contra fun hsafe => hnot ⟨(hsign _ _).2 (by simp; omega),
      (hsign _ _).2 (by simp; omega), (hsign _ _).2 (by simp; omega),
      (hsign _ _).2 (by simp; omega)⟩,
    fun hbad hsafe => ?_⟩
  rcases hbad with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · linarith [(hsign c.1.1 c.1.2).1 (Or.inl ⟨hi, hj⟩), hsafe.1]
  · linarith [(hsign ⟨c.1.1.1 + 1, c.2.1⟩ ⟨c.1.2.1 + 1, c.2.2⟩).1
      (by simp only; right; omega), hsafe.2.2.2]

/-- `staggeredObsDTM` satisfies `NoCheckerboardPinch` for every discrete local obstacle matrix
generated by `discreteLO` on `[-2000, -1700]` within radius `300`. -/
theorem staggeredObs_noCheckerboardPinch {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hP : ‖P‖ ≤ 300) (hd : d ∈ Set.Icc (0 : ℝ) 300) :
    staggeredObsDTM.NoCheckerboardPinch
      (staggeredObsDTM.discreteLO cessna172Params 0 P (-2000 + d)) := by
  set L := staggeredObsDTM.discreteLO cessna172Params 0 P (-2000 + d)
  rw [DiscreteDTM.noCheckerboardPinch_def]; intro m n
  have hcell : ∀ i j : ℤ, staggeredObsDTM.cellIsUnsafe L i j ↔
      (i = 0 ∧ 0 ≤ j ∧ j ≤ 8) ∨ (4 ≤ i ∧ i ≤ 7 ∧ 1 ≤ j ∧ j ≤ 12) := fun i j => by
    rw [DiscreteDTM.cellIsUnsafe_def]; constructor
    · rintro ⟨c, rfl, rfl, huns⟩
      have : c.1.1.1 + 1 < 9 := c.2.1; have : c.1.2.1 + 1 < 14 := c.2.2
      have := (staggeredObs_isSafeCell_iff hP hd c).mp huns; omega
    · rintro hbad
      let i' : Fin staggeredObsDTM.M := ⟨i.toNat, by change i.toNat < 9; omega⟩
      let j' : Fin staggeredObsDTM.N := ⟨j.toNat, by change j.toNat < 14; omega⟩
      refine ⟨⟨(i', j'), ⟨by change i.toNat + 1 < 9; omega, by change j.toNat + 1 < 14; omega⟩⟩,
        by change (i.toNat : ℤ) = i; omega, by change (j.toNat : ℤ) = j; omega,
        (staggeredObs_isSafeCell_iff hP hd _).mpr ?_⟩
      change (i.toNat = 0 ∧ j.toNat ≤ 8) ∨ (4 ≤ i.toNat ∧ 1 ≤ j.toNat); omega
  simp only [hcell]; constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> omega

/-- For every `P` with `‖P‖ ≤ 300` and `d ∈ [0, 300]`, the safe-squares free space of
`staggeredObsDTM` equals `staggeredObsFree`. -/
theorem staggeredObs_safeSquaresFree_eq {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hPnorm : ‖P‖ ≤ 300) (hd : d ∈ Set.Icc (0 : ℝ) 300) :
    staggeredObsDTM.safeSquaresFree
        (staggeredObsDTM.discreteLO cessna172Params 0 P (-2000 + d)) =
      staggeredObsFree := by
  set L := staggeredObsDTM.discreteLO cessna172Params 0 P (-2000 + d)
  let F1 : Set (EuclideanSpace ℝ (Fin 2)) := {Q | 100 ≤ Q 0 ∧ Q 0 ≤ 110 ∧ -40 ≤ Q 1 ∧ Q 1 ≤ 5}
  let F2 : Set (EuclideanSpace ℝ (Fin 2)) := {Q | 140 ≤ Q 0 ∧ Q 0 ≤ 180 ∧ -35 ≤ Q 1 ∧ Q 1 ≤ 25}
  have hunion : staggeredObsDTM.unsafeUnion L = F1 ∪ F2 := by
    ext Q; constructor
    · rw [DiscreteDTM.mem_unsafeUnion_iff]; rintro ⟨c, huns, hQc⟩
      have hm8 : c.1.1.1 < 8 := by have : c.1.1.1 + 1 < 9 := c.2.1; omega
      have hn13 : c.1.2.1 < 13 := by have : c.1.2.1 + 1 < 14 := c.2.2; omega
      rw [DiscreteDTM.mem_cellSquare_iff, staggeredObsDTM_origin, staggeredObsDTM_ΔX,
        staggeredObsDTM_ΔY, witnessPt_zero, witnessPt_one] at hQc
      have hjnn : (0 : ℝ) ≤ c.1.2.1 := Nat.cast_nonneg c.1.2.1
      rcases (staggeredObs_isSafeCell_iff hPnorm hd c).mp huns with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · have hj' : (c.1.2.1 : ℝ) ≤ 8 := by exact_mod_cast hj
        simp only [hi, Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul] at hQc
        exact Or.inl ⟨hQc.1, by linarith [hQc.2.1], by linarith [hQc.2.2.1],
          by linarith [hQc.2.2.2]⟩
      · have hi4 : (4 : ℝ) ≤ c.1.1.1 := by exact_mod_cast hi
        have hi7 : (c.1.1.1 : ℝ) ≤ 7 := by exact_mod_cast (by omega : c.1.1.1 ≤ 7)
        have hj1 : (1 : ℝ) ≤ c.1.2.1 := by exact_mod_cast hj
        have hj12 : (c.1.2.1 : ℝ) ≤ 12 := by exact_mod_cast (by omega : c.1.2.1 ≤ 12)
        exact Or.inr ⟨by linarith [hQc.1], by linarith [hQc.2.1],
          by linarith [hQc.2.2.1], by linarith [hQc.2.2.2]⟩
    · rintro (⟨hx1, hx2, hy1, hy2⟩ | ⟨hx1, hx2, hy1, hy2⟩)
      · obtain ⟨j, _, hj, hjy1, hjy2⟩ := exists_gridIdx_interval (Δ := 5) (k₀ := 0) (len := 9)
          (by norm_num) (by omega) (by norm_num) hy1 hy2
        exact mem_unsafeUnion_of_cell_lt staggeredObsDTM (L := L) (Q := Q) (i := 0) (j := j)
          (by decide) (by change j + 1 < 14; omega)
          ((staggeredObs_isSafeCell_iff hPnorm hd _).mpr (Or.inl ⟨rfl, hj⟩))
          (by rw [staggeredObsDTM_origin, staggeredObsDTM_ΔX, staggeredObsDTM_ΔY,
                witnessPt_zero, witnessPt_one]
              norm_num at hjy1 hjy2
              exact ⟨by norm_num; linarith, by norm_num; linarith, by linarith, by linarith⟩)
      · obtain ⟨i, hi4, _, hix1, hix2⟩ := exists_gridIdx_interval (Δ := 10) (k₀ := 4) (len := 4)
          (by norm_num) (by omega) (by norm_num) hx1 hx2
        obtain ⟨j, hj1, _, hjy1, hjy2⟩ := exists_gridIdx_interval (Δ := 5) (k₀ := 1) (len := 12)
          (by norm_num) (by omega) (by norm_num) hy1 hy2
        exact mem_unsafeUnion_of_cell_lt staggeredObsDTM (L := L) (Q := Q) (i := i) (j := j)
          (by change i + 1 < 9; omega) (by change j + 1 < 14; omega)
          ((staggeredObs_isSafeCell_iff hPnorm hd _).mpr (Or.inr ⟨hi4, hj1⟩))
          (by rw [staggeredObsDTM_origin, staggeredObsDTM_ΔX, staggeredObsDTM_ΔY,
                witnessPt_zero, witnessPt_one]
              norm_num at hix1 hix2 hjy1 hjy2
              exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
  rw [DiscreteDTM.safeSquaresFree_def, DiscreteDTM.safeSquaresObst_def, hunion,
    interior_union_sep_boxes (sep := 125) (by norm_num) (by norm_num), ← staggeredObsObst_def,
    staggeredObsFree_def]

/-- `staggeredObsFree` satisfies `IsNonPinchedPolygonal`. -/
theorem staggeredObs_isNonPinchedPolygonal : IsNonPinchedPolygonal staggeredObsFree := by
  have h0 : ‖staggeredObsPA‖ ≤ 300 :=
    staggeredObsPA_def ▸ witnessPt_norm_le_300 (by norm_num) (by norm_num)
  rw [← staggeredObs_safeSquaresFree_eq h0 ⟨le_rfl, by norm_num⟩]
  exact staggeredObsDTM.safeSquares_isNonPinchedPolygonal _
    (staggeredObs_noCheckerboardPinch h0 ⟨le_rfl, by norm_num⟩)

/-- For every `P` with `‖P‖ ≤ 300` and `d ∈ [0, 300]`, the continuous free space of
`staggeredObsContDTM` equals `staggeredObsFree`. -/
theorem staggeredObs_contDTM_freeSpace_eq {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hP : ‖P‖ ≤ 300) (hd : d ∈ Set.Icc (0 : ℝ) 300) :
    cessna172Params.freeSpace 0 staggeredObsContDTM P (-2000 + d) = staggeredObsFree :=
  mkContDTM_freeSpace_eq staggeredObsObst staggeredObsContDTM staggeredObsContDTM_def hP hd

private lemma staggeredObs_freeSpace_PA :
    cessna172Params.freeSpace 0 staggeredObsContDTM staggeredObsPA (-2000) = staggeredObsFree := by
  simpa [add_zero] using staggeredObs_contDTM_freeSpace_eq
    (staggeredObsPA_def ▸ witnessPt_norm_le_300 (by norm_num) (by norm_num))
    ⟨le_rfl, by norm_num⟩

/-- Target `P_B = (250, 0)` is not directly reachable from `P_A = (0, 0)` in
`staggeredObsFree`. -/
theorem staggeredObs_not_directlyReachable :
    ¬ DirectlyReachable staggeredObsFree staggeredObsPA staggeredObsPB := by
  intro h; have hm := directlyReachable_apply h ⟨by norm_num, by norm_num⟩ (t := 21 / 50)
  rw [staggeredObsFree_def, Set.mem_compl_iff, convexCombFrom_def, staggeredObsPA_def,
    staggeredObsPB_def, linear_comb_witnessPt, staggeredObsObst_mem_witnessPt] at hm
  exact hm (Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)

private lemma not_mem_frontier_staggeredObsFree_of {Q : EuclideanSpace ℝ (Fin 2)}
    (h : Q 1 < -40 ∨ 25 < Q 1 ∨ (5 < Q 1 ∧ Q 0 < 140) ∨ (110 < Q 0 ∧ Q 0 < 140) ∨
      (110 < Q 0 ∧ Q 1 < -35)) :
    Q ∉ frontier staggeredObsFree :=
  not_mem_frontier_compl_of
    ((isOpen_lt1 (-40)).union ((isOpen_gt1 25).union
      (((isOpen_gt1 5).inter (isOpen_lt0 140)).union
        (((isOpen_gt0 110).inter (isOpen_lt0 140)).union
          ((isOpen_gt0 110).inter (isOpen_lt1 (-35)))))))
    (fun _ hR hO => by
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq] at hR
      rw [staggeredObsObst_def] at hO
      rcases hR with h1 | h2 | ⟨h3, h4⟩ | ⟨h5, h6⟩ | ⟨h7, h8⟩ <;> rcases hO with hO | hO <;>
        linarith [hO.1, hO.2.1, hO.2.2.1, hO.2.2.2])
    h

/-- The three corners `(100, -40)` and `(100, 5)` of `O₁` and `(140, 25)` of `O₂` are standard
FTPs of `staggeredObsFree` from `P_A = (0, 0)`. -/
theorem staggeredObs_standardFTPs :
    IsStandardFTP staggeredObsFree staggeredObsPA (witnessPt 100 (-40)) ∧
    IsStandardFTP staggeredObsFree staggeredObsPA (witnessPt 100 5) ∧
    IsStandardFTP staggeredObsFree staggeredObsPA (witnessPt 140 25) := by
  rw [staggeredObsFree_def]
  refine ⟨?_, ?_, ?_⟩
  · exact ray_ftp_of staggeredObsPA_def zero_lt_one (x := 100) (y := -40) (dx := 1) (dy := 1)
      (by norm_num) (by norm_num)
      (fun h => by rw [staggeredObsObst_mem_witnessPt] at h; rcases h with h | h <;> linarith)
      (fun _ _ _ => staggeredObsObst_mem_witnessPt.mpr
        (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩))
      (fun u _ _ h => by
        rw [staggeredObsObst_mem_witnessPt] at h
        rcases le_or_gt u 1 with _ | _ <;> rcases h with h | h <;> linarith)
      (fun _ ht => not_mem_frontier_staggeredObsFree_of
        (Or.inl (by rw [witnessPt_one]; linarith [ht.1])))
  · exact ray_ftp_of staggeredObsPA_def (ε := 1 / 3) (by norm_num)
      (x := 100) (y := 5) (dx := 1) (dy := -1) (by norm_num) (by norm_num)
      (fun h => by rw [staggeredObsObst_mem_witnessPt] at h; rcases h with h | h <;> linarith)
      (fun _ _ _ => staggeredObsObst_mem_witnessPt.mpr
        (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩))
      (fun u _ hu h => by
        rw [staggeredObsObst_mem_witnessPt] at h
        rcases le_or_gt u 1 with _ | _ <;> rcases h with h | h <;> linarith)
      (fun _ ht => not_mem_frontier_staggeredObsFree_of
        (Or.inr (Or.inr (Or.inl ⟨by rw [witnessPt_one]; linarith [ht.1],
          by rw [witnessPt_zero]; linarith [ht.2]⟩))))
  · exact ray_ftp_of staggeredObsPA_def zero_lt_one (x := 140) (y := 25) (dx := 1) (dy := -1)
      (by norm_num) (by norm_num)
      (fun h => by rw [staggeredObsObst_mem_witnessPt] at h; rcases h with h | h <;> linarith)
      (fun _ _ _ => staggeredObsObst_mem_witnessPt.mpr
        (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩))
      (fun u _ _ h => by
        rw [staggeredObsObst_mem_witnessPt] at h
        rcases le_or_gt u 1 with _ | _ <;> rcases h with h | h <;> linarith)
      (fun _ ht => not_mem_frontier_staggeredObsFree_of
        (Or.inr (Or.inl (by rw [witnessPt_one]; linarith [ht.1]))))

/-- Exact classification: `(100, -40)`, `(100, 5)`, and `(140, 25)` are the only standard FTPs
of `staggeredObsFree` from `P_A = (0, 0)`, so `O₁` creates 2 FTPs while `O₂` creates only 1. -/
theorem staggeredObs_standardFTP_subset {Q : EuclideanSpace ℝ (Fin 2)}
    (hFTP : IsStandardFTP staggeredObsFree staggeredObsPA Q) :
    Q = witnessPt 100 (-40) ∨ Q = witnessPt 100 5 ∨ Q = witnessPt 140 25 := by
  have hFree := staggeredObs_safeSquaresFree_eq
    (staggeredObsPA_def ▸ witnessPt_norm_le_300 (by norm_num) (by norm_num))
    ⟨le_rfl, by norm_num⟩
  rw [← hFree] at hFTP
  have hgrid := staggeredObsDTM.safeSquares_ftp_subset_grid _ staggeredObsPA Q hFTP
  rw [hFree] at hFTP
  rw [DiscreteDTM.mem_gridPointsFinset_iff] at hgrid; obtain ⟨m, n, rfl⟩ := hgrid
  rw [isStandardFTP_def] at hFTP; obtain ⟨hreach, hfr, ε, hε, hray⟩ := hFTP
  have hpt : staggeredObsDTM.gridPoint m n =
      witnessPt (100 + (m.1 : ℝ) * 10) (-40 + (n.1 : ℝ) * 5) :=
    fin2_ext
      (by rw [DiscreteDTM.gridPoint_zero, staggeredObsDTM_origin, staggeredObsDTM_ΔX,
        witnessPt_zero, witnessPt_zero])
      (by rw [DiscreteDTM.gridPoint_one, staggeredObsDTM_origin, staggeredObsDTM_ΔY,
        witnessPt_one, witnessPt_one])
  rw [hpt] at hreach hfr hray ⊢
  have hseg : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      witnessPt (r * (100 + (m.1 : ℝ) * 10)) (r * (-40 + (n.1 : ℝ) * 5)) ∉ staggeredObsObst :=
    fun r hr => by
      simpa [staggeredObsFree_def, staggeredObsPA_def, convexCombFrom_zero_witnessPt] using
        directlyReachable_apply hreach hr
  set t := 1 + min (ε / 2) (1 / 100)
  have ht : t ∈ Set.Ioo (1 : ℝ) (1 + ε) :=
    ⟨by linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 100)],
      by linarith [min_le_left (ε / 2) (1 / 100)]⟩
  have ht_lt : t ≤ 101 / 100 := by linarith [min_le_right (ε / 2) (1 / 100)]
  have hbad : witnessPt (t * (100 + (m.1 : ℝ) * 10)) (t * (-40 + (n.1 : ℝ) * 5)) ∉
      staggeredObsObst := by
    simpa [staggeredObsFree_def, convexCombFrom_one, staggeredObsPA_def,
      convexCombFrom_zero_witnessPt] using directlyReachable_apply (hray t ht).1 ⟨zero_le_one,
        le_rfl⟩
  rw [staggeredObsObst_mem_witnessPt] at hbad
  have hm9 : m.1 < 9 := m.2; have hn14 : n.1 < 14 := n.2
  rcases (by omega : m.1 = 0 ∨ m.1 = 1 ∨ (m.1 = 2 ∨ m.1 = 3) ∨ m.1 = 4 ∨ 5 ≤ m.1) with
    hm | hm | hm | hm | hm
  · simp only [hm, Nat.cast_zero, zero_mul, add_zero] at hfr hbad ⊢
    rcases (by omega : n.1 = 0 ∨ (1 ≤ n.1 ∧ n.1 ≤ 8) ∨ n.1 = 9 ∨ 10 ≤ n.1) with
      hn | ⟨h1, h8⟩ | hn | h10
    · left; simp [hn]
    · exfalso; have : (1 : ℝ) ≤ n.1 := by exact_mod_cast h1
      have : (n.1 : ℝ) ≤ 8 := by exact_mod_cast h8
      have hle0 : t * (-40 + (n.1 : ℝ) * 5) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1]) (by linarith)
      exact hbad (Or.inl ⟨by nlinarith [ht.1], by nlinarith, by nlinarith, by linarith⟩)
    · right; left; simp [hn]; norm_num
    · exfalso; apply not_mem_frontier_staggeredObsFree_of _ hfr; right; right; left
      have : (10 : ℝ) ≤ n.1 := by exact_mod_cast h10
      simp only [witnessPt_zero, witnessPt_one]; exact ⟨by linarith, by norm_num⟩
  · simp only [hm, Nat.cast_one, one_mul] at hfr hseg
    rcases (by omega : n.1 ≤ 9 ∨ 10 ≤ n.1) with hn | h10
    · exfalso; have hs := staggeredObsObst_mem_witnessPt.not.mp (hseg (21 / 22) ⟨by norm_num,
        by norm_num⟩)
      have : (n.1 : ℝ) ≤ 9 := by exact_mod_cast hn
      exact hs (Or.inl ⟨by norm_num, by norm_num,
        by nlinarith [Nat.cast_nonneg (α := ℝ) n.1], by nlinarith⟩)
    · exfalso; apply not_mem_frontier_staggeredObsFree_of _ hfr; right; right; left
      have : (10 : ℝ) ≤ n.1 := by exact_mod_cast h10
      simp only [witnessPt_zero, witnessPt_one]; exact ⟨by linarith, by norm_num⟩
  · exfalso; apply not_mem_frontier_staggeredObsFree_of _ hfr; right; right; right; left
    rcases hm with hm | hm <;> simp only [hm, Nat.cast_ofNat, witnessPt_zero] <;> norm_num
  · simp only [hm, Nat.cast_ofNat] at hfr hseg hbad ⊢
    rcases (by omega : n.1 = 0 ∨ (1 ≤ n.1 ∧ n.1 ≤ 8) ∨ (9 ≤ n.1 ∧ n.1 ≤ 12) ∨ n.1 = 13) with
      hn | ⟨h1, h8⟩ | ⟨h9, h12⟩ | hn
    · exfalso; apply not_mem_frontier_staggeredObsFree_of _ hfr; right; right; right; right
      simp only [hn, Nat.cast_zero, witnessPt_zero, witnessPt_one]; norm_num
    · exfalso; have hs := staggeredObsObst_mem_witnessPt.not.mp (hseg (3 / 4) ⟨by norm_num,
        by norm_num⟩)
      have : (1 : ℝ) ≤ n.1 := by exact_mod_cast h1
      have : (n.1 : ℝ) ≤ 8 := by exact_mod_cast h8
      exact hs (Or.inl ⟨by norm_num, by norm_num, by nlinarith, by nlinarith⟩)
    · exfalso
      have : (9 : ℝ) ≤ n.1 := by exact_mod_cast h9
      have : (n.1 : ℝ) ≤ 12 := by exact_mod_cast h12
      exact hbad (Or.inr ⟨by nlinarith [ht.1], by nlinarith, by nlinarith [ht.1], by nlinarith⟩)
    · right; right; simp [hn]; norm_num
  · exfalso
    rcases (by omega : n.1 = 0 ∨ 1 ≤ n.1) with hn | h1
    · apply not_mem_frontier_staggeredObsFree_of _ hfr; right; right; right; right
      have : (5 : ℝ) ≤ m.1 := by exact_mod_cast hm
      simp only [hn, Nat.cast_zero, witnessPt_zero, witnessPt_one]
      exact ⟨by linarith, by norm_num⟩
    · have hs := staggeredObsObst_mem_witnessPt.not.mp (hseg (39 / 40) ⟨by norm_num,
        by norm_num⟩)
      have : (5 : ℝ) ≤ m.1 := by exact_mod_cast hm
      have : (m.1 : ℝ) ≤ 8 := by exact_mod_cast (by omega : m.1 ≤ 8)
      have : (1 : ℝ) ≤ n.1 := by exact_mod_cast h1
      have : (n.1 : ℝ) ≤ 13 := by exact_mod_cast (by omega : n.1 ≤ 13)
      exact hs (Or.inr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩)

private lemma staggeredObs_bypass_reach2 {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 300) :
    DirectlyReachable
      (cessna172Params.freeSpace 0 staggeredObsContDTM (witnessPt 140 25) (-2000 + d))
      (witnessPt 140 25) (witnessPt 180 25) := by
  rw [staggeredObs_contDTM_freeSpace_eq (witnessPt_norm_le_300 (by norm_num) (by norm_num)) hd,
    staggeredObsFree_def, directlyReachable_def]
  intro t _; rw [Set.mem_compl_iff, convexCombFrom_def, linear_comb_witnessPt,
    staggeredObsObst_mem_witnessPt]
  have hy : (1 - t) * 25 + t * 25 = 25 := by ring
  rintro (h | h) <;> linarith [h.2.2.2, hy]

private lemma staggeredObs_bypass_reach3 {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 300) :
    DirectlyReachable
      (cessna172Params.freeSpace 0 staggeredObsContDTM (witnessPt 180 25) (-2000 + d))
      (witnessPt 180 25) staggeredObsPB := by
  rw [staggeredObs_contDTM_freeSpace_eq (witnessPt_norm_le_300 (by norm_num) (by norm_num)) hd,
    staggeredObsFree_def, directlyReachable_def]
  intro t ht; rw [Set.mem_compl_iff, staggeredObsPB_def, convexCombFrom_def, linear_comb_witnessPt,
    staggeredObsObst_mem_witnessPt]
  have hx : (1 - t) * 180 + t * 250 = 180 + 70 * t := by ring
  rintro (h | h) <;> linarith [ht.1, h.2.1, hx]

/-- Concrete 3-segment Cessna 172S glide `(0, 0) → (140, 25) → (180, 25) → (250, 0)` bypassing
above `O₂`. -/
noncomputable def staggeredObsBypassTrajectory :
    FeasibleTrajectory cessna172Params 0 staggeredObsContDTM staggeredObsPA (-2000)
      staggeredObsPB :=
  let γ₁ := straightFeasibleTrajectory cessnaZeroWind_lt
    (staggeredObs_freeSpace_PA ▸ staggeredObs_standardFTPs.2.2.directlyReachable)
  have hγ₁_cost : γ₁.cost = witnessZeroWindSlope * Real.sqrt 20225 := by
    dsimp [γ₁]; rw [straightFeasibleTrajectory_cost, aloManifold_zero_eq, staggeredObsPA_def,
      norm_sub_eq_sqrt, witnessPt_zero, witnessPt_one, witnessPt_zero, witnessPt_one,
      show (140 - 0 : ℝ) ^ 2 + (25 - 0) ^ 2 = 20225 by norm_num]
  have hγ₁_bd : γ₁.cost ∈ Set.Icc (0 : ℝ) 300 := by
    rw [hγ₁_cost]
    have hsqrt : Real.sqrt 20225 ≤ 143 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    exact ⟨mul_nonneg witnessZeroWindSlope_pos.le (Real.sqrt_nonneg _),
      by nlinarith [witnessZeroWindSlope_le_one, Real.sqrt_nonneg 20225]⟩
  let γ₂ := straightFeasibleTrajectory cessnaZeroWind_lt (staggeredObs_bypass_reach2 hγ₁_bd)
  have hγ₂_cost : γ₂.cost = witnessZeroWindSlope * 40 := by
    dsimp [γ₂]; rw [straightFeasibleTrajectory_cost, aloManifold_zero_eq, norm_sub_eq_sqrt]
    simp only [witnessPt_zero, witnessPt_one]
    rw [show (180 - 140 : ℝ) ^ 2 + (25 - 25) ^ 2 = 40 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hγ₁₂_bd : γ₁.cost + γ₂.cost ∈ Set.Icc (0 : ℝ) 300 := by
    have hsqrt : Real.sqrt 20225 ≤ 143 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have hc1 : γ₁.cost ≤ 143 := by
      rw [hγ₁_cost]; nlinarith [witnessZeroWindSlope_le_one, Real.sqrt_nonneg 20225]
    have hc2_nn : 0 ≤ γ₂.cost := by
      rw [hγ₂_cost]; exact mul_nonneg witnessZeroWindSlope_pos.le (by norm_num)
    have hc2 : γ₂.cost ≤ 40 := by rw [hγ₂_cost]; nlinarith [witnessZeroWindSlope_le_one]
    exact ⟨by linarith [hγ₁_bd.1], by linarith⟩
  (γ₁.append γ₂).append (straightFeasibleTrajectory cessnaZeroWind_lt
    (staggeredObs_bypass_reach3 (FeasibleTrajectory.append_cost γ₁ γ₂ ▸ hγ₁₂_bd)))

/-- Exact altitude-loss cost of `staggeredObsBypassTrajectory`. -/
theorem staggeredObsBypassTrajectory_cost :
    staggeredObsBypassTrajectory.cost =
      witnessZeroWindSlope * (Real.sqrt 20225 + 40 + Real.sqrt 5525) := by
  dsimp only [staggeredObsBypassTrajectory]
  rw [FeasibleTrajectory.append_cost]
  conv_lhs => arg 1; rw [FeasibleTrajectory.append_cost]
  conv_lhs => arg 2; rw [straightFeasibleTrajectory_cost]
  conv_lhs => arg 1; arg 2; rw [straightFeasibleTrajectory_cost]
  conv_lhs => arg 1; arg 1; rw [straightFeasibleTrajectory_cost]
  rw [aloManifold_zero_eq, aloManifold_zero_eq, aloManifold_zero_eq,
    staggeredObsPA_def, staggeredObsPB_def, norm_sub_eq_sqrt, norm_sub_eq_sqrt, norm_sub_eq_sqrt]
  simp only [witnessPt_zero, witnessPt_one]
  rw [show (140 - 0 : ℝ) ^ 2 + (25 - 0) ^ 2 = 20225 by norm_num,
    show (180 - 140 : ℝ) ^ 2 + (25 - 25) ^ 2 = 40 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    show (250 - 180 : ℝ) ^ 2 + (0 - 25) ^ 2 = 5525 by norm_num]; ring

/-- Upper bound `staggeredObsBypassTrajectory.cost ≤ 257 * witnessZeroWindSlope`. -/
theorem staggeredObsBypassTrajectory_cost_le :
    staggeredObsBypassTrajectory.cost ≤ 257 * witnessZeroWindSlope := by
  have h1 : Real.sqrt 20225 < 142.22 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2 : Real.sqrt 5525 < 74.34 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [staggeredObsBypassTrajectory_cost]; nlinarith [witnessZeroWindSlope_pos]

private lemma endpoint_le_of_Ioo {f : ℝ → ℝ} {a b c₀ d₀ M : ℝ}
    (hcont : ContinuousOn f (Set.Icc c₀ d₀)) (hc : c₀ ≤ a) (hab : a < b) (hd : b ≤ d₀)
    (hIoo : ∀ t ∈ Set.Ioo a b, M ≤ f t) : M ≤ f a ∧ M ≤ f b := by
  refine ⟨by_contra fun hlt => ?_, by_contra fun hlt => ?_⟩
  · push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := (Metric.continuousWithinAt_iff.mp
      (hcont a ⟨hc, le_trans hab.le hd⟩)) (M - f a) (by linarith)
    set s := min ((a + b) / 2) (a + δ / 2)
    have hsa : a < s := lt_min (by linarith) (by linarith)
    have hsb : s < b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hs_cc : s ∈ Set.Icc c₀ d₀ := ⟨by linarith, by linarith⟩
    have hbd := hball hs_cc (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsa)]
      have : s ≤ a + δ / 2 := min_le_right _ _; linarith)
    rw [Real.dist_eq] at hbd; linarith [(abs_lt.mp hbd).2, hIoo s ⟨hsa, hsb⟩]
  · push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := (Metric.continuousWithinAt_iff.mp
      (hcont b ⟨le_trans hc hab.le, hd⟩)) (M - f b) (by linarith)
    set s := max ((a + b) / 2) (b - δ / 2)
    have hsa : a < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hsb : s < b := max_lt (by linarith) (by linarith)
    have hs_cc : s ∈ Set.Icc c₀ d₀ := ⟨by linarith, by linarith⟩
    have hbd := hball hs_cc (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hsb)]
      have : b - δ / 2 ≤ s := le_max_right _ _; linarith)
    rw [Real.dist_eq] at hbd; linarith [(abs_lt.mp hbd).2, hIoo s ⟨hsa, hsb⟩]

private lemma y_ge_const_of_avoid_Ioo {f : ℝ → ℝ} {a b c₀ d₀ : ℝ}
    (hcont : ContinuousOn f (Set.Icc c₀ d₀)) (hc : c₀ ≤ a) (hab : a < b) (hd : b ≤ d₀)
    (havoid : ∀ t ∈ Set.Ioo a b, f t ≤ -35 ∨ 25 ≤ f t)
    (hmid : 25 ≤ f ((a + b) / 2)) : ∀ t ∈ Set.Ioo a b, 25 ≤ f t := by
  intro t ht; by_contra hlt; push Not at hlt
  have hle : f t ≤ -35 := (havoid t ht).resolve_right (by linarith)
  have hsub : Set.uIcc ((a + b) / 2) t ⊆ Set.Icc c₀ d₀ := Set.uIcc_subset_Icc
    ⟨by linarith, by linarith⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_uIcc (hcont.mono hsub)
    (by rw [Set.uIcc_of_ge (by linarith : f t ≤ f ((a + b) / 2))]
        exact ⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.uIcc (f ((a + b) / 2)) (f t))
  have hc_Ioo : c ∈ Set.Ioo a b :=
    ⟨lt_of_lt_of_le (lt_min (by linarith) ht.1) hc_mem.1,
      lt_of_le_of_lt hc_mem.2 (max_lt (by linarith) ht.2)⟩
  rcases havoid c hc_Ioo with hc_lo | hc_hi <;> linarith

private lemma firstCross_x_ge_180 {DTM : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P_A P_B : EuclideanSpace ℝ (Fin 2)}
    (γ : FeasibleTrajectory cessna172Params 0 DTM P_A (-2000) P_B)
    (hPB0 : 180 ≤ P_B 0) (t_start : ℝ) (ht_s : t_start ∈ Set.Icc 0 γ.t_f)
    (hlt_s : γ.pos t_start 0 < 180) :
    ∃ t₁ ∈ Set.Icc t_start γ.t_f,
      γ.pos t₁ 0 = 180 ∧ ∀ t ∈ Set.Ico t_start t₁, γ.pos t 0 < 180 := by
  have hcont0 : ContinuousOn (fun t => γ.pos t 0) (Set.Icc 0 γ.t_f) :=
    (coord_continuous 0).comp_continuousOn γ.toFreeSpaceTrajectory.continuousOn_pos
  let S₁ : Set ℝ := {t ∈ Set.Icc t_start γ.t_f | 180 ≤ γ.pos t 0}
  have hS₁_ne : S₁.Nonempty := ⟨γ.t_f, ⟨ht_s.2, le_rfl⟩, by rw [γ.hpos_end]; exact hPB0⟩
  have hS₁_bdd : BddBelow S₁ := ⟨t_start, fun _ ht => ht.1.1⟩; set t₁ := sInf S₁
  have hS₁_closed : IsClosed S₁ := by
    rw [show S₁ = Set.Icc t_start γ.t_f ∩ (fun t => 180 - γ.pos t 0) ⁻¹' Set.Iic 0 by
      ext; simp [S₁]]
    exact (continuousOn_const.sub (hcont0.mono (Set.Icc_subset_Icc_left ht_s.1)))
      |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have ht₁_mem : t₁ ∈ S₁ := hS₁_closed.csInf_mem hS₁_ne hS₁_bdd
  have ht₁_gt : t_start < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h => by
    have := ht₁_mem.2; rw [← h] at this; linarith
  have ht₁_lt : ∀ t ∈ Set.Ico t_start t₁, γ.pos t 0 < 180 := fun t ht => by_contra fun hge => by
    push Not at hge; linarith [csInf_le hS₁_bdd ⟨⟨ht.1, le_trans ht.2.le ht₁_mem.1.2⟩, hge⟩, ht.2]
  have ht₁_x : γ.pos t₁ 0 = 180 := le_antisymm (by_contra fun hgt => by
    push Not at hgt
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (hcont0 t₁ ⟨le_trans ht_s.1 ht₁_mem.1.1, ht₁_mem.1.2⟩ (Ioi_mem_nhds hgt))
    set s := max t_start (t₁ - δ / 2); have hs_lt : s < t₁ := max_lt ht₁_gt (by linarith)
    have hs_ball : s ∈ Metric.ball t₁ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
      have hs_ge : t₁ - δ / 2 ≤ s := le_max_right t_start (t₁ - δ / 2); linarith
    have hs_gt : 180 < γ.pos s 0 :=
      hball ⟨hs_ball, ⟨le_trans ht_s.1 (le_max_left _ _), le_trans hs_lt.le ht₁_mem.1.2⟩⟩
    linarith [ht₁_lt s ⟨le_max_left _ _, hs_lt⟩, hs_gt]) ht₁_mem.2
  exact ⟨t₁, ht₁_mem.1, ht₁_x, ht₁_lt⟩

/-- `staggeredObsBypassTrajectory` is globally ALO (`IsALOTrajectory`) over `staggeredObsContDTM`,
bypassing above `O₂` along `(0, 0) → (140, 25) → (180, 25) → (250, 0)`. -/
theorem staggeredObsBypassTrajectory_isALO : IsALOTrajectory staggeredObsBypassTrajectory := by
  rw [isALOTrajectory_def]; intro γ'
  have hfree : ∀ t ∈ Set.Icc 0 γ'.t_f, γ'.pos t ∉ staggeredObsObst := fun t ht => by
    have hmem := γ'.pos_mem_freeSpace cessnaZeroWind_lt ht
    rwa [staggeredObs_freeSpace_PA, staggeredObsFree_def, Set.mem_compl_iff] at hmem
  have hcont := γ'.toFreeSpaceTrajectory.continuousOn_pos
  have hcont0 : ContinuousOn (fun t => γ'.pos t 0) (Set.Icc 0 γ'.t_f) :=
    (coord_continuous 0).comp_continuousOn hcont
  have hcont1 : ContinuousOn (fun t => γ'.pos t 1) (Set.Icc 0 γ'.t_f) :=
    (coord_continuous 1).comp_continuousOn hcont
  have hPA0' : staggeredObsPA 0 = 0 := by rw [staggeredObsPA_def, witnessPt_zero]
  have hPA1' : staggeredObsPA 1 = 0 := by rw [staggeredObsPA_def, witnessPt_one]
  have hPB0' : staggeredObsPB 0 = 250 := by rw [staggeredObsPB_def, witnessPt_zero]
  have hPB1' : staggeredObsPB 1 = 0 := by rw [staggeredObsPB_def, witnessPt_one]
  have hPA0 : γ'.pos 0 0 < 180 := by rw [γ'.pos_zero, hPA0']; norm_num
  have hPB0 : 180 ≤ staggeredObsPB 0 := by rw [hPB0']; norm_num
  obtain ⟨t₁, ht₁, ht₁_x, ht₁_lt⟩ := firstCross_x_ge_180 γ' hPB0 0 ⟨le_rfl, γ'.ht_f⟩ hPA0
  let S₀ : Set ℝ := {t ∈ Set.Icc 0 t₁ | γ'.pos t 0 ≤ 140}
  have hS₀_ne : S₀.Nonempty := ⟨0, ⟨le_rfl, ht₁.1⟩, by rw [γ'.pos_zero, hPA0']; norm_num⟩
  have hS₀_bdd : BddAbove S₀ := ⟨t₁, fun _ ht => ht.1.2⟩; set t₀ := sSup S₀
  have hS₀_closed : IsClosed S₀ := by
    rw [show S₀ = Set.Icc 0 t₁ ∩ (fun t => γ'.pos t 0 - 140) ⁻¹' Set.Iic 0 by ext; simp [S₀]]
    exact ((hcont0.mono (Set.Icc_subset_Icc_right ht₁.2)).sub continuousOn_const)
      |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have ht₀_mem : t₀ ∈ S₀ := hS₀_closed.csSup_mem hS₀_ne hS₀_bdd
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 fun h => by
    have := ht₀_mem.2; rw [h, ht₁_x] at this; norm_num at this
  have ht₀_gt : ∀ t ∈ Set.Ioc t₀ t₁, 140 < γ'.pos t 0 := fun t ht => by_contra fun hle => by
    push Not at hle; linarith [le_csSup hS₀_bdd ⟨⟨le_trans ht₀_mem.1.1 ht.1.le, ht.2⟩, hle⟩, ht.1]
  have ht₀_x : γ'.pos t₀ 0 = 140 := le_antisymm ht₀_mem.2 (by_contra fun hlt => by
    push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (hcont0 t₀ ⟨ht₀_mem.1.1, le_trans ht₀_lt.le ht₁.2⟩ (Iio_mem_nhds hlt))
    set s := min t₁ (t₀ + δ / 2); have hs_gt : t₀ < s := lt_min ht₀_lt (by linarith)
    have hs_ball : s ∈ Metric.ball t₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
      have hs_le : s ≤ t₀ + δ / 2 := min_le_right t₁ (t₀ + δ / 2); linarith
    have hs_lt : γ'.pos s 0 < 140 :=
      hball ⟨hs_ball, ⟨le_trans ht₀_mem.1.1 hs_gt.le, le_trans (min_le_left _ _) ht₁.2⟩⟩
    linarith [ht₀_gt s ⟨hs_gt, min_le_left _ _⟩, hs_lt])
  have hIoo_side : ∀ t ∈ Set.Ioo t₀ t₁, γ'.pos t 1 ≤ -35 ∨ 25 ≤ γ'.pos t 1 := fun t ht => by
    have hnot := hfree t ⟨le_trans ht₀_mem.1.1 ht.1.le, le_trans ht.2.le ht₁.2⟩
    rw [staggeredObsObst_def, Set.mem_union] at hnot
    by_contra hmid; push Not at hmid
    exact hnot (Or.inr ⟨ht₀_gt t ⟨ht.1, ht.2.le⟩, ht₁_lt t ⟨le_trans ht₀_mem.1.1 ht.1.le, ht.2⟩,
      hmid.1, hmid.2⟩)
  have hside : (25 ≤ γ'.pos t₀ 1 ∧ 25 ≤ γ'.pos t₁ 1) ∨
      (γ'.pos t₀ 1 ≤ -35 ∧ γ'.pos t₁ 1 ≤ -35) := by
    rcases hIoo_side ((t₀ + t₁) / 2) ⟨by linarith, by linarith⟩ with hlo | hhi
    · right
      have hIoo_le := y_ge_const_of_avoid_Ioo (f := fun t => -γ'.pos t 1 - 10)
        (hcont1.neg.sub continuousOn_const) ht₀_mem.1.1 ht₀_lt ht₁.2
        (fun t ht => by rcases hIoo_side t ht with h | h <;> [right; left] <;> linarith)
        (by linarith)
      have hneg := endpoint_le_of_Ioo (f := fun t => -γ'.pos t 1) hcont1.neg
        ht₀_mem.1.1 ht₀_lt ht₁.2 (M := 35) (fun t ht => by linarith [hIoo_le t ht])
      exact ⟨by linarith [hneg.1], by linarith [hneg.2]⟩
    · left
      exact endpoint_le_of_Ioo hcont1 ht₀_mem.1.1 ht₀_lt ht₁.2
        (y_ge_const_of_avoid_Ioo hcont1 ht₀_mem.1.1 ht₀_lt ht₁.2 hIoo_side hhi)
  have hlb := freeSpace_three_seg_lower_bound γ'.toFreeSpaceTrajectory
    ⟨ht₀_mem.1.1, le_trans ht₀_lt.le ht₁.2⟩ ht₀_lt.le ht₁.2
  have hn1 : Real.sqrt 20225 ≤ ‖γ'.pos t₀ - staggeredObsPA‖ := by
    rw [norm_sub_eq_sqrt, ht₀_x, hPA0', hPA1', sub_zero, sub_zero]
    refine Real.sqrt_le_sqrt ?_
    rcases hside with ⟨hy0, _⟩ | ⟨hy0, _⟩ <;> nlinarith
  have hn2 : 40 ≤ ‖γ'.pos t₁ - γ'.pos t₀‖ := by
    rw [norm_sub_eq_sqrt, ht₁_x, ht₀_x]
    calc (40 : ℝ) = Real.sqrt (40 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt ((180 - 140) ^ 2 + (γ'.pos t₁ 1 - γ'.pos t₀ 1) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (γ'.pos t₁ 1 - γ'.pos t₀ 1)])
  have hn3 : Real.sqrt 5525 ≤ ‖staggeredObsPB - γ'.pos t₁‖ := by
    rw [norm_sub_eq_sqrt, ht₁_x, hPB0', hPB1']
    refine Real.sqrt_le_sqrt ?_
    rcases hside with ⟨_, hy1⟩ | ⟨_, hy1⟩ <;> nlinarith
  rw [staggeredObsBypassTrajectory_cost]
  nlinarith [witnessZeroWindSlope_pos]

/-- Counterexample refuting the single-obstacle largest-tangent-count claim of Theorem 3:
in `staggeredObsContDTM`, although `O₁` produces two standard FTPs `(100, -40)` and `(100, 5)`
while `O₂` produces only one standard FTP `(140, 25)`, no ALO trajectory from `P_A = (0, 0)` to
`P_B = (250, 0)` can begin with a fixed-heading segment to either FTP of `O₁`. -/
theorem staggeredObs_no_O1_ALO
    (γ : FeasibleTrajectory cessna172Params 0 staggeredObsContDTM staggeredObsPA (-2000)
      staggeredObsPB)
    (hALO : IsALOTrajectory γ) :
    ¬ HasFixedHeadingSegmentTo cessna172Params 0 γ (witnessPt 100 (-40)) ∧
    ¬ HasFixedHeadingSegmentTo cessna172Params 0 γ (witnessPt 100 5) := by
  have hcost_le : γ.cost ≤ staggeredObsBypassTrajectory.cost :=
    (isALOTrajectory_def γ).mp hALO staggeredObsBypassTrajectory
  have hPA0' : staggeredObsPA 0 = 0 := by rw [staggeredObsPA_def, witnessPt_zero]
  have hPA1' : staggeredObsPA 1 = 0 := by rw [staggeredObsPA_def, witnessPt_one]
  have hPB0' : staggeredObsPB 0 = 250 := by rw [staggeredObsPB_def, witnessPt_zero]
  have hPB1' : staggeredObsPB 1 = 0 := by rw [staggeredObsPB_def, witnessPt_one]
  refine ⟨?_, ?_⟩
  · intro hseg; rw [hasFixedHeadingSegmentTo_def] at hseg; obtain ⟨t_T, ht_T, hpos_T, _⟩ := hseg
    let σ₁ := γ.toFreeSpaceTrajectory.prefix ht_T; let σ₂ := γ.toFreeSpaceTrajectory.suffix ht_T
    have h1 := theorem1_freeSpace_lower_bound cessnaZeroWind_lt σ₁
    rw [aloManifold_zero_eq] at h1
    have h2 := theorem1_freeSpace_lower_bound cessnaZeroWind_lt σ₂
    rw [aloManifold_zero_eq] at h2
    have hcost_sum : γ.cost = σ₁.cost + σ₂.cost := by
      linarith [FreeSpaceTrajectory.prefix_cost γ.toFreeSpaceTrajectory ht_T,
        FreeSpaceTrajectory.suffix_cost γ.toFreeSpaceTrajectory ht_T]
    have hn1 : Real.sqrt 11600 = ‖γ.pos t_T - staggeredObsPA‖ := by
      rw [hpos_T, staggeredObsPA_def, norm_sub_eq_sqrt, witnessPt_zero, witnessPt_one,
        witnessPt_zero, witnessPt_one, show (100 - 0 : ℝ) ^ 2 + (-40 - 0) ^ 2 = 11600 by norm_num]
    have hn2 : Real.sqrt 24100 = ‖staggeredObsPB - γ.pos t_T‖ := by
      rw [hpos_T, staggeredObsPB_def, norm_sub_eq_sqrt, witnessPt_zero, witnessPt_one,
        witnessPt_zero, witnessPt_one, show (250 - 100 : ℝ) ^ 2 + (0 - -40) ^ 2 = 24100 by norm_num]
    have hs1 : 107.7 < Real.sqrt 11600 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hs2 : 155.2 < Real.sqrt 24100 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hb1 : Real.sqrt 20225 < 142.22 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hb2 : Real.sqrt 5525 < 74.34 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [staggeredObsBypassTrajectory_cost] at hcost_le; nlinarith [witnessZeroWindSlope_pos]
  · intro hseg; rw [hasFixedHeadingSegmentTo_def] at hseg; obtain ⟨t_T, ht_T, hpos_T, _⟩ := hseg
    obtain ⟨t₁, ht₁, ht₁_x, ht₁_lt⟩ := firstCross_x_ge_180 γ (by rw [hPB0']; norm_num) t_T ht_T
      (by rw [hpos_T, witnessPt_zero]; norm_num)
    have hside : γ.pos t₁ 1 ≤ -35 ∨ 25 ≤ γ.pos t₁ 1 := by
      by_contra hmid; push Not at hmid
      have ht₁_gt : t_T < t₁ := lt_of_le_of_ne ht₁.1 fun h => by
        have := ht₁_x; rw [← h, hpos_T, witnessPt_zero] at this; norm_num at this
      let ε := min (180 - 140 : ℝ) (min (γ.pos t₁ 1 - (-35)) (25 - γ.pos t₁ 1))
      have hε : 0 < ε := lt_min (by norm_num) (lt_min (by linarith [hmid.1]) (by linarith [hmid.2]))
      have ht₁_Icc : t₁ ∈ Set.Icc 0 γ.t_f := ⟨le_trans ht_T.1 ht₁.1, ht₁.2⟩
      obtain ⟨δ, _, hball⟩ :=
        Metric.continuousWithinAt_iff.mp (γ.toFreeSpaceTrajectory.continuousOn_pos t₁ ht₁_Icc) ε hε
      set s := max t_T (t₁ - δ / 2); have hs_lt : s < t₁ := max_lt ht₁_gt (by linarith)
      have hs_Icc : s ∈ Set.Icc 0 γ.t_f :=
        ⟨le_trans ht_T.1 (le_max_left _ _), le_trans hs_lt.le ht₁.2⟩
      have hbd := hball hs_Icc (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
        have : t₁ - δ / 2 ≤ s := le_max_right _ _; linarith)
      rw [dist_eq_norm] at hbd
      have h0_lt := abs_lt.mp (lt_of_le_of_lt
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (γ.pos s - γ.pos t₁) 0) hbd)
      have h1_lt := abs_lt.mp (lt_of_le_of_lt
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (γ.pos s - γ.pos t₁) 1) hbd)
      have hε1 : ε ≤ 180 - 140 := min_le_left _ _
      have hε2 : ε ≤ γ.pos t₁ 1 - (-35) := le_trans (min_le_right _ _) (min_le_left _ _)
      have hε3 : ε ≤ 25 - γ.pos t₁ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hs_obst : γ.pos s ∈ staggeredObsObst := by
        rw [staggeredObsObst_def]; right
        exact ⟨by linarith [h0_lt.1, ht₁_x], ht₁_lt s ⟨le_max_left _ _, hs_lt⟩,
          by linarith [h1_lt.1], by linarith [h1_lt.2]⟩
      have hs_dtm : staggeredObsContDTM (γ.pos s) = 3000 := by
        rw [staggeredObsContDTM_def]; split_ifs; rfl
      have halt_nn : 0 ≤ γ.altLossAt s := γ.toFreeSpaceTrajectory.prefix_cost hs_Icc ▸ le_trans
        (cessna172Params.aloManifold_nonneg cessnaZeroWind_lt _)
        (theorem1_freeSpace_lower_bound cessnaZeroWind_lt (γ.toFreeSpaceTrajectory.prefix hs_Icc))
      linarith [γ.hclear s hs_Icc]
    have hlb := freeSpace_three_seg_lower_bound γ.toFreeSpaceTrajectory ht_T ht₁.1 ht₁.2
    have hn1 : Real.sqrt 10025 = ‖γ.pos t_T - staggeredObsPA‖ := by
      rw [hpos_T, norm_sub_eq_sqrt, hPA0', hPA1', witnessPt_zero, witnessPt_one,
        show (100 - 0 : ℝ) ^ 2 + (5 - 0) ^ 2 = 10025 by norm_num]
    have hn2 : Real.sqrt 6800 ≤ ‖γ.pos t₁ - γ.pos t_T‖ := by
      rw [norm_sub_eq_sqrt, ht₁_x, hpos_T, witnessPt_zero, witnessPt_one]
      refine Real.sqrt_le_sqrt ?_
      rcases hside with hy | hy <;> nlinarith
    have hn3 : Real.sqrt 5525 ≤ ‖staggeredObsPB - γ.pos t₁‖ := by
      rw [norm_sub_eq_sqrt, ht₁_x, hPB0', hPB1']; refine Real.sqrt_le_sqrt ?_
      rcases hside with hy | hy <;> nlinarith
    have hs1 : 100.12 < Real.sqrt 10025 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hs2 : 82.46 < Real.sqrt 6800 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hs3 : Real.sqrt 20225 < 142.22 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [staggeredObsBypassTrajectory_cost] at hcost_le; nlinarith [witnessZeroWindSlope_pos]

/-- `staggeredObsBypassTrajectory` starts with a fixed-heading ALO segment to `(140, 25)` on
`O₂`. -/
theorem staggeredObsBypassTrajectory_hasFixedHeading_O2 :
    HasFixedHeadingSegmentTo cessna172Params 0 staggeredObsBypassTrajectory (witnessPt 140 25) := by
  have hno := staggeredObs_no_O1_ALO staggeredObsBypassTrajectory staggeredObsBypassTrajectory_isALO
  obtain ⟨P_T, hFTP, hseg⟩ := theorem2_tangentToObstacle cessnaZeroWind_lt
    (staggeredObs_freeSpace_PA.symm ▸ staggeredObs_isNonPinchedPolygonal)
    (staggeredObs_freeSpace_PA.symm ▸ staggeredObs_not_directlyReachable)
    staggeredObsBypassTrajectory staggeredObsBypassTrajectory_isALO
  rw [staggeredObs_freeSpace_PA] at hFTP
  rcases staggeredObs_standardFTP_subset hFTP with rfl | rfl | rfl
  · exact (hno.1 hseg).elim
  · exact (hno.2 hseg).elim
  · exact hseg

/-- Bundled refutation of the single-obstacle largest-tangent-count claim of Theorem 3 on
`staggeredObsContDTM`: `staggeredObsFree` is non-pinched polygonal with `P_B` not directly
reachable, has exactly three standard FTPs (`(100, -40)` and `(100, 5)` on `O₁`, and `(140, 25)` on
`O₂`), yet every ALO trajectory (witnessed by `staggeredObsBypassTrajectory`) begins with a
fixed-heading segment to `(140, 25)` on `O₂` and never to either FTP of `O₁`. -/
theorem staggeredObs_refutes_largest_tangent_count :
    let FREE := cessna172Params.freeSpace 0 staggeredObsContDTM staggeredObsPA (-2000)
    IsNonPinchedPolygonal FREE ∧ ¬ DirectlyReachable FREE staggeredObsPA staggeredObsPB ∧
    (∀ {Q}, IsStandardFTP FREE staggeredObsPA Q ↔
      Q = witnessPt 100 (-40) ∨ Q = witnessPt 100 5 ∨ Q = witnessPt 140 25) ∧
    IsALOTrajectory staggeredObsBypassTrajectory ∧
    HasFixedHeadingSegmentTo cessna172Params 0 staggeredObsBypassTrajectory (witnessPt 140 25) ∧
    ∀ γ : FeasibleTrajectory cessna172Params 0 staggeredObsContDTM staggeredObsPA (-2000)
        staggeredObsPB,
      IsALOTrajectory γ →
        HasFixedHeadingSegmentTo cessna172Params 0 γ (witnessPt 140 25) ∧
        ¬ HasFixedHeadingSegmentTo cessna172Params 0 γ (witnessPt 100 (-40)) ∧
        ¬ HasFixedHeadingSegmentTo cessna172Params 0 γ (witnessPt 100 5) := by
  rw [staggeredObs_freeSpace_PA]
  refine ⟨staggeredObs_isNonPinchedPolygonal, staggeredObs_not_directlyReachable,
    fun {Q} => ⟨staggeredObs_standardFTP_subset, ?_⟩,
    staggeredObsBypassTrajectory_isALO, staggeredObsBypassTrajectory_hasFixedHeading_O2,
    fun γ hALO => ?_⟩
  · rintro (rfl | rfl | rfl)
    · exact staggeredObs_standardFTPs.1
    · exact staggeredObs_standardFTPs.2.1
    · exact staggeredObs_standardFTPs.2.2
  · have hno := staggeredObs_no_O1_ALO γ hALO
    obtain ⟨P_T, hFTP, hseg⟩ := theorem2_tangentToObstacle cessnaZeroWind_lt
      (staggeredObs_freeSpace_PA.symm ▸ staggeredObs_isNonPinchedPolygonal)
      (staggeredObs_freeSpace_PA.symm ▸ staggeredObs_not_directlyReachable) γ hALO
    rw [staggeredObs_freeSpace_PA] at hFTP
    rcases staggeredObs_standardFTP_subset hFTP with rfl | rfl | rfl
    · exact (hno.1 hseg).elim
    · exact (hno.2 hseg).elim
    · exact ⟨hseg, hno.1, hno.2⟩

/-- First obstacle `O₁ = (100, 110) × (-40, 5)` alone from the staggered counterexample. -/
def staggeredObsO1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {Q | 100 < Q 0 ∧ Q 0 < 110 ∧ -40 < Q 1 ∧ Q 1 < 5}

/-- Definitional unfolding of `staggeredObsO1`. -/
theorem staggeredObsO1_def :
    staggeredObsO1 =
      {Q : EuclideanSpace ℝ (Fin 2) | 100 < Q 0 ∧ Q 0 < 110 ∧ -40 < Q 1 ∧ Q 1 < 5} := by rfl

private lemma staggeredObsO1_mem_witnessPt {x y : ℝ} :
    witnessPt x y ∈ staggeredObsO1 ↔ 100 < x ∧ x < 110 ∧ -40 < y ∧ y < 5 := by
  rw [staggeredObsO1_def]; simp only [Set.mem_ofPred_eq, witnessPt_zero, witnessPt_one]

private lemma not_mem_frontier_staggeredObsO1Compl_of {Q : EuclideanSpace ℝ (Fin 2)}
    (h : Q 0 < 100 ∨ 110 < Q 0 ∨ Q 1 < -40 ∨ 5 < Q 1) : Q ∉ frontier staggeredObsO1ᶜ :=
  not_mem_frontier_compl_of
    ((isOpen_lt0 100).union ((isOpen_gt0 110).union ((isOpen_lt1 (-40)).union (isOpen_gt1 5))))
    (fun _ hR hO => by
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hR; rw [staggeredObsO1_def] at hO
      rcases hR with h1 | h2 | h3 | h4 <;> linarith [hO.1, hO.2.1, hO.2.2.1, hO.2.2.2]) h

private noncomputable def staggeredO1CellDTM : DiscreteDTM where
  M := 2
  N := 2
  hM := by omega
  hN := by omega
  origin := witnessPt 100 (-40)
  ΔX := 10
  ΔY := 45
  hΔX := by norm_num
  hΔY := by norm_num
  dtm _ _ := 3000

private def staggeredO1CellL : Fin staggeredO1CellDTM.M → Fin staggeredO1CellDTM.N → ℝ :=
  fun _ _ => -1

private lemma staggeredO1Cell_safeSquaresFree_eq :
    staggeredO1CellDTM.safeSquaresFree staggeredO1CellL = staggeredObsO1ᶜ := by
  let c0 : staggeredO1CellDTM.Cell := ⟨(⟨0, by decide⟩, ⟨0, by decide⟩), ⟨by decide, by decide⟩⟩
  have hunique : ∀ c : staggeredO1CellDTM.Cell, c = c0 := fun c => Subtype.ext <| Prod.ext
    (Fin.ext (by have : c.1.1.1 + 1 < 2 := c.2.1; change c.1.1.1 = 0; omega))
    (Fin.ext (by have : c.1.2.1 + 1 < 2 := c.2.2; change c.1.2.1 = 0; omega))
  have hunsafe : ¬ staggeredO1CellDTM.IsSafeCell staggeredO1CellL c0 := by
    rw [DiscreteDTM.isSafeCell_def]; intro h; have h0 := h.1; dsimp [staggeredO1CellL] at h0
    linarith
  have hunion : staggeredO1CellDTM.unsafeUnion staggeredO1CellL =
      staggeredO1CellDTM.cellSquare c0 := by
    ext P; rw [DiscreteDTM.mem_unsafeUnion_iff]
    exact ⟨fun ⟨c, _, hPc⟩ => (hunique c) ▸ hPc, fun hP => ⟨c0, hunsafe, hP⟩⟩
  rw [DiscreteDTM.safeSquaresFree_def, DiscreteDTM.safeSquaresObst_def, hunion,
    DiscreteDTM.interior_cellSquare]
  congr 1; ext P; rw [staggeredObsO1_def]; simp only [Set.mem_ofPred_eq]
  change (witnessPt 100 (-40) 0 + ((0 : ℕ) : ℝ) * 10 < P 0 ∧
      P 0 < witnessPt 100 (-40) 0 + (((0 : ℕ) : ℝ) + 1) * 10 ∧
      witnessPt 100 (-40) 1 + ((0 : ℕ) : ℝ) * 45 < P 1 ∧
      P 1 < witnessPt 100 (-40) 1 + (((0 : ℕ) : ℝ) + 1) * 45) ↔ _
  simp only [witnessPt_zero, witnessPt_one, Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- In the staggered counterexample restricted to `O₁` alone, `(100, -40)` and `(100, 5)` are two
distinct essential FTPs forming an essential FTP pair for `P_B = (250, 0)`. -/
theorem staggeredObs_O1_has_two_essential_FTPs :
    witnessPt 100 (-40) ≠ witnessPt 100 5 ∧
    IsEssentialFTPPair staggeredObsO1ᶜ staggeredObsPA staggeredObsPB
      (witnessPt 100 (-40)) (witnessPt 100 5)
      {P | IsStandardFTP staggeredObsO1ᶜ staggeredObsPA P} := by
  have hftp : ∀ {y dy : ℝ}, (y = -40 ∧ dy = 1) ∨ (y = 5 ∧ dy = -1) →
      IsStandardFTP staggeredObsO1ᶜ staggeredObsPA (witnessPt 100 y) := fun {y dy} h =>
    ray_ftp_of staggeredObsPA_def zero_lt_one (x := 100) (y := y) (dx := 1) (dy := dy)
      (by norm_num) (by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num)
      (fun hm => by rw [staggeredObsO1_mem_witnessPt] at hm; linarith)
      (fun _ _ _ => staggeredObsO1_mem_witnessPt.mpr (by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by linarith, by linarith, by linarith,
          by linarith⟩))
      (fun u _ _ hm => by
        rw [staggeredObsO1_mem_witnessPt] at hm
        rcases le_or_gt u 1 with _ | _ <;> rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linarith)
      (fun _ ht => not_mem_frontier_staggeredObsO1Compl_of (by
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [witnessPt_one]
        · exact Or.inr (Or.inr (Or.inl (by linarith [ht.1])))
        · exact Or.inr (Or.inr (Or.inr (by linarith [ht.1])))))
  have hftp1 : IsStandardFTP staggeredObsO1ᶜ staggeredObsPA (witnessPt 100 (-40)) :=
    hftp (Or.inl ⟨rfl, rfl⟩)
  have hftp2 : IsStandardFTP staggeredObsO1ᶜ staggeredObsPA (witnessPt 100 5) :=
    hftp (Or.inr ⟨rfl, rfl⟩)
  have hsub : ∀ {Q : EuclideanSpace ℝ (Fin 2)},
      IsStandardFTP staggeredObsO1ᶜ staggeredObsPA Q →
      Q = witnessPt 100 (-40) ∨ Q = witnessPt 100 5 := by
    intro Q hQ; rw [← staggeredO1Cell_safeSquaresFree_eq] at hQ
    have hgrid := staggeredO1CellDTM.safeSquares_ftp_subset_grid
      staggeredO1CellL staggeredObsPA Q hQ
    rw [staggeredO1Cell_safeSquaresFree_eq] at hQ
    rw [DiscreteDTM.mem_gridPointsFinset_iff] at hgrid; obtain ⟨m, n, rfl⟩ := hgrid
    rw [isStandardFTP_def] at hQ; obtain ⟨hreach, _, _, _, _⟩ := hQ
    have hpt : staggeredO1CellDTM.gridPoint m n =
        witnessPt (100 + (m.1 : ℝ) * 10) (-40 + (n.1 : ℝ) * 45) := fin2_ext
      (by rw [DiscreteDTM.gridPoint_zero, show staggeredO1CellDTM.origin = witnessPt 100 (-40)
        from rfl, show staggeredO1CellDTM.ΔX = 10 from rfl, witnessPt_zero, witnessPt_zero])
      (by rw [DiscreteDTM.gridPoint_one, show staggeredO1CellDTM.origin = witnessPt 100 (-40)
        from rfl, show staggeredO1CellDTM.ΔY = 45 from rfl, witnessPt_one, witnessPt_one])
    rw [hpt] at hreach ⊢; have hm2 : m.1 < 2 := m.2; have hn2 : n.1 < 2 := n.2
    rcases (by omega : m.1 = 0 ∨ m.1 = 1) with hm | hm
    · rcases (by omega : n.1 = 0 ∨ n.1 = 1) with hn | hn
      · left; simp [hm, hn]
      · right; simp [hm, hn]; norm_num
    · exfalso; have hs := directlyReachable_apply hreach ⟨by norm_num, by norm_num⟩ (t := 105 / 110)
      rw [Set.mem_compl_iff, staggeredObsPA_def, convexCombFrom_zero_witnessPt,
        staggeredObsO1_mem_witnessPt] at hs
      simp only [hm, Nat.cast_one, one_mul] at hs
      rcases (by omega : n.1 = 0 ∨ n.1 = 1) with hn | hn <;>
        simp only [hn, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul] at hs <;>
        exact hs ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {Q | (-40 : ℝ) * Q 0 < 100 * Q 1 ∧ 100 * Q 1 < 5 * Q 0}
  have hU : IsOpen U :=
    (isOpen_lt (continuous_const.mul (coord_continuous 0))
      (continuous_const.mul (coord_continuous 1))).inter
    (isOpen_lt (continuous_const.mul (coord_continuous 1))
      (continuous_const.mul (coord_continuous 0)))
  have hclU : closure U = {Q : EuclideanSpace ℝ (Fin 2) |
      (-40 : ℝ) * Q 0 ≤ 100 * Q 1 ∧ 100 * Q 1 ≤ 5 * Q 0} := by
    refine Set.Subset.antisymm ((isClosed_le (continuous_const.mul (coord_continuous 0))
        (continuous_const.mul (coord_continuous 1))).inter
      (isClosed_le (continuous_const.mul (coord_continuous 1))
        (continuous_const.mul (coord_continuous 0))) |>.closure_subset_iff.mpr fun _ h =>
      ⟨h.1.le, h.2.le⟩) fun Q hQ => ?_
    rw [Metric.mem_closure_iff]; intro ε hε
    let m : EuclideanSpace ℝ (Fin 2) := witnessPt 1 0
    let t := min (1 / 2 : ℝ) (ε / (2 * (‖m‖ + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
    refine ⟨Q + t • m, ⟨?_, ?_⟩, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, m, witnessPt_zero, witnessPt_one]
      linarith [hQ.1]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, m, witnessPt_zero, witnessPt_one]
      linarith [hQ.2]
    · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hden : 0 < 2 * (‖m‖ + 1) := by positivity
      calc t * ‖m‖ ≤ (ε / (2 * (‖m‖ + 1))) * ‖m‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ < (ε / (2 * (‖m‖ + 1))) * (2 * (‖m‖ + 1)) :=
            mul_lt_mul_of_pos_left (by linarith [norm_nonneg m]) (div_pos hε hden)
        _ = ε := div_mul_cancel₀ ε hden.ne'
  have hfr : frontier U ∩ staggeredObsO1ᶜ ⊆
      ftpBarrier staggeredObsO1ᶜ staggeredObsPA (witnessPt 100 (-40)) ∪
      ftpBarrier staggeredObsO1ᶜ staggeredObsPA (witnessPt 100 5) := by
    rintro q ⟨hq_fr, _⟩
    have hq_cl : (-40 : ℝ) * q 0 ≤ 100 * q 1 ∧ 100 * q 1 ≤ 5 * q 0 := by
      have := hq_fr.1; rwa [hclU] at this
    have hq_not : ¬ ((-40 : ℝ) * q 0 < 100 * q 1 ∧ 100 * q 1 < 5 * q 0) := by
      have := hq_fr.2; rwa [hU.interior_eq] at this
    have hq0 : 0 ≤ q 0 := by linarith [hq_cl.1, hq_cl.2]
    have hbd_line : q 1 * 100 = q 0 * (-40) ∨ q 1 * 100 = q 0 * 5 := by
      by_cases h1 : (-40 : ℝ) * q 0 = 100 * q 1
      · left; linarith
      · right; have hlt : (-40 : ℝ) * q 0 < 100 * q 1 := lt_of_le_of_ne hq_cl.1 h1
        have : ¬ 100 * q 1 < 5 * q 0 := fun h2 => hq_not ⟨hlt, h2⟩
        linarith [hq_cl.2]
    rcases hbd_line with hlo | hhi
    · exact Or.inl (mem_ftpBarrier_of_ray staggeredObsPA_def (x := 100) (y := -40)
        (b := q 0 / 100 + 1) (by norm_num)
        (fun t ht _ s _ h => by
          rw [staggeredObsO1_mem_witnessPt] at h; rcases le_or_gt (s * t) 1 with _ | _ <;> linarith)
        (fun t ht _ => not_mem_frontier_staggeredObsO1Compl_of
          (Or.inr (Or.inr (Or.inl (by rw [witnessPt_one]; linarith)))))
        hq0 (by linarith) hlo)
    · exact Or.inr (mem_ftpBarrier_of_ray staggeredObsPA_def (x := 100) (y := 5)
        (b := q 0 / 100 + 1) (by norm_num)
        (fun t ht _ s _ h => by
          rw [staggeredObsO1_mem_witnessPt] at h; rcases le_or_gt (s * t) 1 with _ | _ <;> linarith)
        (fun t ht _ => not_mem_frontier_staggeredObsO1Compl_of
          (Or.inr (Or.inr (Or.inr (by rw [witnessPt_one]; linarith)))))
        hq0 (by linarith) hhi)
  refine ⟨witnessPt_ne_of_one (by norm_num),
    isEssentialFTPPair_of_open_frontier_subset hftp1 hftp2 hftp1.directlyReachable
      hftp2.directlyReachable hU hfr
      ⟨by simp only [U, Set.mem_ofPred_eq, staggeredObsPB_def, witnessPt_zero, witnessPt_one]
          norm_num,
       by rw [Set.mem_compl_iff, staggeredObsPB_def, staggeredObsO1_mem_witnessPt]; norm_num⟩
      fun P_k hPk h1 h2 => ?_⟩
  rcases hsub hPk with rfl | rfl
  · exact (h1 rfl).elim
  · exact (h2 rfl).elim

end Papers.arxiv_2304_06499
