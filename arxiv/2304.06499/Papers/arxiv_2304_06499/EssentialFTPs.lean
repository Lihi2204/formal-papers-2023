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

public import Papers.arxiv_2304_06499.ObstacleGeometry

import Mathlib.Topology.Connected.Clopen

/-!
# Essential Free Tangent Points and Theorem 3 (`arXiv:2304.06499v1`)

This module formalizes Section III.B Definition 6 (`def:EssentialFTP`) and Theorem 3
(`thrm:TangentCountToObstacle`) of Segal, Bar-Gill, and Shimkin (`arXiv:2304.06499v1`), proved
under standard Lean axioms:

* **Definition 6 (`def:EssentialFTP`)**: enclosed sectors (`IsEnclosedSector`), essential FTP
  pairs (`IsEssentialFTPPair`), and open-region producers
  (`isEnclosedSector_of_open_closure_subset`, `isEnclosedSector_of_open_frontier_subset`,
  `isEssentialFTPPair_of_open_closure_subset`, `isEssentialFTPPair_of_open_frontier_subset`).
* **Theorem 3 (`thrm:TangentCountToObstacle`)**: impossibility of starting with a fixed-heading
  segment to any non-essential FTP (`theorem3_nonEssential_impossible`,
  `IsFTP.theorem3_nonEssential_impossible`, `IsStandardFTP.theorem3_nonEssential_impossible`,
  `theorem3_localFreeSpace_nonEssential_impossible`), and deduction that every ALO trajectory
  (or cost-minimal `FREE`-staying trajectory) to a non-directly-reachable target must begin with
  a fixed-heading segment to one of the two essential FTPs (`theorem3_tangentCountToObstacle`,
  `theorem3_tangentCountToObstacle_of_interior_exit`, `theorem3_tangentCountToObstacle_isFTP`,
  `theorem3_localFreeSpace`).
-/

public section

namespace Papers.arxiv_2304_06499

open Real MeasureTheory
open scoped Topology

/-! ### 1. Essential FTPs (Definition 6) -/

/-- A region `C` enclosed by the two FTP barriers `ftpBarrier FREE P_A P_1` and
`ftpBarrier FREE P_A P_2` and the obstacle boundary: removing both barriers from `FREE` renders
`C` clopen in the remaining free space (Section III.B, Definition 6 `def:EssentialFTP`). -/
def IsEnclosedSector (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (P_A P_1 P_2 : EuclideanSpace ℝ (Fin 2)) (C : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  DirectlyReachable FREE P_A P_1 ∧ DirectlyReachable FREE P_A P_2 ∧
    IsClopen {x : ↑(FREE \ (ftpBarrier FREE P_A P_1 ∪ ftpBarrier FREE P_A P_2)) | x.1 ∈ C}

/-- Definitional unfolding of `IsEnclosedSector`. -/
theorem isEnclosedSector_def (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (P_A P_1 P_2 : EuclideanSpace ℝ (Fin 2)) (C : Set (EuclideanSpace ℝ (Fin 2))) :
    IsEnclosedSector FREE P_A P_1 P_2 C =
      (DirectlyReachable FREE P_A P_1 ∧ DirectlyReachable FREE P_A P_2 ∧
        IsClopen {x : ↑(FREE \ (ftpBarrier FREE P_A P_1 ∪ ftpBarrier FREE P_A P_2)) |
          x.1 ∈ C}) := by rfl

/-- An essential FTP pair `(P_1, P_2)` in `FTPs` encloses the target `P_B` inside a sector `C`
while keeping every other FTP outside `C` and outside both bounding FTP barriers
(Section III.B, Definition 6 `def:EssentialFTP`). -/
def IsEssentialFTPPair (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (P_A P_B P_1 P_2 : EuclideanSpace ℝ (Fin 2)) (FTPs : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  P_1 ∈ FTPs ∧ P_2 ∈ FTPs ∧ ∃ C, IsEnclosedSector FREE P_A P_1 P_2 C ∧ P_B ∈ C ∧
    ∀ P_k ∈ FTPs, P_k ≠ P_1 → P_k ≠ P_2 →
      P_k ∉ C ∧ P_k ∉ ftpBarrier FREE P_A P_1 ∧ P_k ∉ ftpBarrier FREE P_A P_2

/-- Definitional unfolding of `IsEssentialFTPPair`. -/
theorem isEssentialFTPPair_def (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (P_A P_B P_1 P_2 : EuclideanSpace ℝ (Fin 2)) (FTPs : Set (EuclideanSpace ℝ (Fin 2))) :
    IsEssentialFTPPair FREE P_A P_B P_1 P_2 FTPs =
      (P_1 ∈ FTPs ∧ P_2 ∈ FTPs ∧ ∃ C, IsEnclosedSector FREE P_A P_1 P_2 C ∧ P_B ∈ C ∧
        ∀ P_k ∈ FTPs, P_k ≠ P_1 → P_k ≠ P_2 →
          P_k ∉ C ∧ P_k ∉ ftpBarrier FREE P_A P_1 ∧ P_k ∉ ftpBarrier FREE P_A P_2) := by rfl

/-- Producer of `IsEnclosedSector` from an open region `U` whose relative boundary in `FREE`
(`closure (U ∩ FREE) ∩ (FREE \ U)`) is covered by
`ftpBarrier FREE P_A P_1 ∪ ftpBarrier FREE P_A P_2`. -/
theorem isEnclosedSector_of_open_closure_subset {FREE U : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A P_1 P_2 : EuclideanSpace ℝ (Fin 2)} (hreach1 : DirectlyReachable FREE P_A P_1)
    (hreach2 : DirectlyReachable FREE P_A P_2) (hU : IsOpen U)
    (hbd : closure (U ∩ FREE) ∩ (FREE \ U) ⊆
      ftpBarrier FREE P_A P_1 ∪ ftpBarrier FREE P_A P_2) :
    IsEnclosedSector FREE P_A P_1 P_2 (U ∩ FREE) := by
  rw [isEnclosedSector_def]; refine ⟨hreach1, hreach2, ⟨?_, ?_⟩⟩
  · have hEq : {x : ↑(FREE \ (ftpBarrier FREE P_A P_1 ∪ ftpBarrier FREE P_A P_2)) |
        x.1 ∈ U ∩ FREE} = Subtype.val ⁻¹' closure (U ∩ FREE) := by
      ext x; change x.1 ∈ U ∩ FREE ↔ x.1 ∈ closure (U ∩ FREE)
      refine ⟨fun hx => subset_closure hx, fun hx_cl => ?_⟩
      by_contra hnot; exact x.2.2 (hbd ⟨hx_cl, x.2.1, fun hxU => hnot ⟨hxU, x.2.1⟩⟩)
    rw [hEq]; exact isClosed_closure.preimage continuous_subtype_val
  · have hEq : {x : ↑(FREE \ (ftpBarrier FREE P_A P_1 ∪ ftpBarrier FREE P_A P_2)) |
        x.1 ∈ U ∩ FREE} = Subtype.val ⁻¹' U := by
      ext x; change x.1 ∈ U ∩ FREE ↔ x.1 ∈ U; exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.2.1⟩⟩
    rw [hEq]; exact hU.preimage continuous_subtype_val

/-- Corollary of `isEnclosedSector_of_open_closure_subset` when `frontier U ∩ FREE` is contained
in `ftpBarrier FREE P_A P_1 ∪ ftpBarrier FREE P_A P_2`. -/
theorem isEnclosedSector_of_open_frontier_subset {FREE U : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A P_1 P_2 : EuclideanSpace ℝ (Fin 2)} (hreach1 : DirectlyReachable FREE P_A P_1)
    (hreach2 : DirectlyReachable FREE P_A P_2) (hU : IsOpen U)
    (hfr : frontier U ∩ FREE ⊆ ftpBarrier FREE P_A P_1 ∪ ftpBarrier FREE P_A P_2) :
    IsEnclosedSector FREE P_A P_1 P_2 (U ∩ FREE) :=
  isEnclosedSector_of_open_closure_subset hreach1 hreach2 hU fun _ hx =>
    hfr ⟨by rw [hU.frontier_eq]; exact ⟨closure_mono Set.inter_subset_left hx.1, hx.2.2⟩, hx.2.1⟩

/-- Producer of `IsEssentialFTPPair` from an open region `U` enclosing `P_B ∈ U ∩ FREE`,
bounded in `FREE` by the two FTP barriers, and excluding remaining FTPs in `FTPs \ {P_1, P_2}`. -/
theorem isEssentialFTPPair_of_open_closure_subset {FREE U : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A P_B P_1 P_2 : EuclideanSpace ℝ (Fin 2)} {FTPs : Set (EuclideanSpace ℝ (Fin 2))}
    (hP1 : P_1 ∈ FTPs) (hP2 : P_2 ∈ FTPs) (hreach1 : DirectlyReachable FREE P_A P_1)
    (hreach2 : DirectlyReachable FREE P_A P_2) (hU : IsOpen U)
    (hbd : closure (U ∩ FREE) ∩ (FREE \ U) ⊆ ftpBarrier FREE P_A P_1 ∪ ftpBarrier FREE P_A P_2)
    (hPB : P_B ∈ U ∩ FREE) (hnoness : ∀ P_k ∈ FTPs, P_k ≠ P_1 → P_k ≠ P_2 →
      P_k ∉ U ∩ FREE ∧ P_k ∉ ftpBarrier FREE P_A P_1 ∧ P_k ∉ ftpBarrier FREE P_A P_2) :
    IsEssentialFTPPair FREE P_A P_B P_1 P_2 FTPs :=
  ⟨hP1, hP2, U ∩ FREE, isEnclosedSector_of_open_closure_subset hreach1 hreach2 hU hbd, hPB, hnoness⟩

/-- Producer of `IsEssentialFTPPair` from an open region `U` enclosing `P_B ∈ U ∩ FREE`,
whose frontier in `FREE` (`frontier U ∩ FREE`) is covered by the two FTP barriers, and excluding
remaining FTPs in `FTPs \ {P_1, P_2}`. -/
theorem isEssentialFTPPair_of_open_frontier_subset {FREE U : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A P_B P_1 P_2 : EuclideanSpace ℝ (Fin 2)} {FTPs : Set (EuclideanSpace ℝ (Fin 2))}
    (hP1 : P_1 ∈ FTPs) (hP2 : P_2 ∈ FTPs) (hreach1 : DirectlyReachable FREE P_A P_1)
    (hreach2 : DirectlyReachable FREE P_A P_2) (hU : IsOpen U)
    (hfr : frontier U ∩ FREE ⊆ ftpBarrier FREE P_A P_1 ∪ ftpBarrier FREE P_A P_2)
    (hPB : P_B ∈ U ∩ FREE) (hnoness : ∀ P_k ∈ FTPs, P_k ≠ P_1 → P_k ≠ P_2 →
      P_k ∉ U ∩ FREE ∧ P_k ∉ ftpBarrier FREE P_A P_1 ∧ P_k ∉ ftpBarrier FREE P_A P_2) :
    IsEssentialFTPPair FREE P_A P_B P_1 P_2 FTPs :=
  ⟨hP1, hP2, U ∩ FREE, isEnclosedSector_of_open_frontier_subset hreach1 hreach2 hU hfr, hPB,
    hnoness⟩

/-! ### 2. Theorem 3 (`thrm:TangentCountToObstacle`) -/

section Theorem3

variable {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)}
variable {DTM : EuclideanSpace ℝ (Fin 2) → ℝ}
variable {P_A P_B P_1 P_2 P_k : EuclideanSpace ℝ (Fin 2)} {Z_A : ℝ}
variable {FTPs : Set (EuclideanSpace ℝ (Fin 2))}

private lemma freeSpace_nonEssential_impossible_of_prefix_opt
    {FREE : Set (EuclideanSpace ℝ (Fin 2))} (hW : ‖W‖ < p.V_max)
    (γ : FreeSpaceTrajectory p W P_A P_B)
    (hγF : ∀ t ∈ Set.Icc 0 γ.t_f, γ.pos t ∈ FREE)
    (hprefix_opt : ∀ {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 γ.t_f),
      DirectlyReachable FREE P_A (γ.pos t₁) →
      (γ.prefix ht₁).cost = p.aloManifold W (γ.pos t₁ - P_A))
    (hess : IsEssentialFTPPair FREE P_A P_B P_1 P_2 FTPs)
    (hPk_mem : P_k ∈ FTPs) (hPk1 : P_k ≠ P_1) (hPk2 : P_k ≠ P_2) :
    ¬ HasFixedHeadingFreeSpaceSegmentTo p W γ P_k := by
  intro hseg; rw [hasFixedHeadingFreeSpaceSegmentTo_def] at hseg
  obtain ⟨t_k, ht_k, hpos_k, _, _, _, _⟩ := hseg
  set B := ftpBarrier FREE P_A P_1 ∪ ftpBarrier FREE P_A P_2
  obtain ⟨_, _, C, ⟨hreach1, hreach2, hclopen⟩, hPB_C, hnoness⟩ := hess
  obtain ⟨hPk_notC, hPk_notB1, hPk_notB2⟩ := hnoness P_k hPk_mem hPk1 hPk2
  have hPkA : P_k ≠ P_A := fun h =>
    hPk_notB1 (subset_ftpBarrier_segment FREE P_A P_1 (h ▸ left_mem_segment ℝ P_A P_1))
  have ht_k_pos : 0 < t_k :=
    lt_of_le_of_ne ht_k.1 fun h0 => hPkA (by rw [← hpos_k, ← h0, γ.pos_zero])
  have hcross : ∃ t_Q ∈ Set.Icc t_k γ.t_f, γ.pos t_Q ∈ B := by
    by_contra hno; push Not at hno
    let g : ↑(Set.Icc t_k γ.t_f) → ↑(FREE \ B) := fun t =>
      ⟨γ.pos t.1, hγF t.1 ⟨le_trans ht_k.1 t.2.1, t.2.2⟩, hno t.1 t.2⟩
    have hg_cont : Continuous g := Continuous.subtype_mk
      ((γ.continuousOn_pos.mono (Set.Icc_subset_Icc_left ht_k.1)).domRestrict) _
    have : ConnectedSpace ↑(Set.Icc t_k γ.t_f) := Subtype.connectedSpace (isConnected_Icc ht_k.2)
    rcases isClopen_iff.mp (hclopen.preimage hg_cont) with hEmpty | hUniv
    · have htf_in : (⟨γ.t_f, ⟨ht_k.2, le_rfl⟩⟩ : ↑(Set.Icc t_k γ.t_f)) ∈
        g ⁻¹' {x : ↑(FREE \ B) | x.1 ∈ C} := by change γ.pos γ.t_f ∈ C; rwa [γ.hpos_end]
      rw [hEmpty] at htf_in; exact htf_in
    · have htk_not : (⟨t_k, ⟨le_rfl, ht_k.2⟩⟩ : ↑(Set.Icc t_k γ.t_f)) ∉
        g ⁻¹' {x : ↑(FREE \ B) | x.1 ∈ C} := by change γ.pos t_k ∉ C; rwa [hpos_k]
      exact htk_not (hUniv ▸ Set.mem_univ _)
  obtain ⟨t_Q, ht_Q, hQ_B⟩ := hcross
  have ht_Q_mem : t_Q ∈ Set.Icc 0 γ.t_f := ⟨le_trans ht_k.1 ht_Q.1, ht_Q.2⟩
  have ht_Q_pos : 0 < t_Q := lt_of_lt_of_le ht_k_pos ht_Q.1; set Q := γ.pos t_Q
  have hreachQ : DirectlyReachable FREE P_A Q :=
    hQ_B.elim (ftpBarrier_directlyReachable hreach1) (ftpBarrier_directlyReachable hreach2)
  have hcostQ : (γ.prefix ht_Q_mem).cost = p.aloManifold W (Q - P_A) :=
    hprefix_opt ht_Q_mem hreachQ
  by_cases hQA : Q = P_A
  · rw [hQA, sub_self, p.aloManifold_zero, FreeSpaceTrajectory.prefix_cost,
      FreeSpaceTrajectory.altLossAt_def] at hcostQ
    have hsink_sub : IntervalIntegrable (fun s => p.sinkRate (γ.V s) 0) volume 0 t_Q :=
      γ.hsink_int.mono_set (by
        rw [Set.uIcc_of_le ht_Q_mem.1, Set.uIcc_of_le γ.ht_f]
        exact Set.Icc_subset_Icc_right ht_Q_mem.2)
    have hmono := intervalIntegral.integral_mono_on (le_of_lt ht_Q_pos)
      intervalIntegrable_const hsink_sub fun s hs => p.sinkRate_ge_minSink
        (lt_of_lt_of_le p.vStall_one_pos (γ.hV_mem s ⟨hs.1, le_trans hs.2 ht_Q_mem.2⟩).1)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    linarith [mul_pos ht_Q_pos (p.sinkRate_pos p.minSinkSpeed_pos 0)]
  · have hpos_lin := (theorem1_freeSpace_unique_optimal hW hQA (γ.prefix ht_Q_mem) hcostQ).2.2
    rw [FreeSpaceTrajectory.prefix_t_f, FreeSpaceTrajectory.prefix_pos] at hpos_lin
    have hPk_eq := hpos_lin t_k ⟨ht_k.1, ht_Q.1⟩; rw [hpos_k] at hPk_eq
    have hPk_segQ : P_k ∈ segment ℝ P_A Q := mem_segment_iff_convexCombFrom.mpr
      ⟨t_k / t_Q, ⟨div_nonneg ht_k.1 (le_of_lt ht_Q_pos), (div_le_one ht_Q_pos).mpr ht_Q.1⟩,
        by rw [convexCombFrom_eq_add_smul, ← hPk_eq]⟩
    exact hQ_B.elim (fun hQ1 => hPk_notB1 (mem_ftpBarrier_of_mem_segment hQ1 hPk_segQ))
      (fun hQ2 => hPk_notB2 (mem_ftpBarrier_of_mem_segment hQ2 hPk_segQ))

/-- No ALO trajectory from `(P_A, Z_A)` to `P_B` can include a fixed-heading segment to any
non-essential FTP `P_k ∈ FTPs \ {P_1, P_2}` (core of Theorem 3 `thrm:TangentCountToObstacle`). -/
theorem theorem3_nonEssential_impossible (hW : ‖W‖ < p.V_max)
    (γ : FeasibleTrajectory p W DTM P_A Z_A P_B) (hALO : IsALOTrajectory γ)
    (hess : IsEssentialFTPPair (p.freeSpace W DTM P_A Z_A) P_A P_B P_1 P_2 FTPs)
    (hPk_mem : P_k ∈ FTPs) (hPk1 : P_k ≠ P_1) (hPk2 : P_k ≠ P_2) :
    ¬ HasFixedHeadingSegmentTo p W γ P_k := by
  intro hseg
  rw [hasFixedHeadingSegmentTo_def] at hseg
  exact freeSpace_nonEssential_impossible_of_prefix_opt hW γ.toFreeSpaceTrajectory
    (fun _ ht => γ.pos_mem_freeSpace hW ht)
    (fun ht₁ hreach₁ => by
      rw [FreeSpaceTrajectory.prefix_cost, ← FeasibleTrajectory.prefix_cost γ ht₁]
      exact (theorem1_directlyReachable_alo hW hreach₁).2 (γ.prefix ht₁) (hALO.prefix_isALO ht₁))
    hess hPk_mem hPk1 hPk2
    ((hasFixedHeadingFreeSpaceSegmentTo_def p W γ.toFreeSpaceTrajectory P_k).mpr hseg)

/-- Dot-notation variant of `theorem3_nonEssential_impossible` when `P_k` is an FTP (`IsFTP`). -/
theorem IsFTP.theorem3_nonEssential_impossible {ε₂ : ℝ}
    (_hFTP : IsFTP (p.freeSpace W DTM P_A Z_A) ε₂ P_A P_k)
    (hW : ‖W‖ < p.V_max) (γ : FeasibleTrajectory p W DTM P_A Z_A P_B) (hALO : IsALOTrajectory γ)
    (hess : IsEssentialFTPPair (p.freeSpace W DTM P_A Z_A) P_A P_B P_1 P_2 FTPs)
    (hPk_mem : P_k ∈ FTPs) (hPk1 : P_k ≠ P_1) (hPk2 : P_k ≠ P_2) :
    ¬ HasFixedHeadingSegmentTo p W γ P_k :=
  Papers.arxiv_2304_06499.theorem3_nonEssential_impossible
    hW γ hALO hess hPk_mem hPk1 hPk2

/-- Dot-notation variant of `theorem3_nonEssential_impossible` when `P_k` is a standard FTP. -/
theorem IsStandardFTP.theorem3_nonEssential_impossible
    (_hFTP : IsStandardFTP (p.freeSpace W DTM P_A Z_A) P_A P_k)
    (hW : ‖W‖ < p.V_max) (γ : FeasibleTrajectory p W DTM P_A Z_A P_B) (hALO : IsALOTrajectory γ)
    (hess : IsEssentialFTPPair (p.freeSpace W DTM P_A Z_A) P_A P_B P_1 P_2 FTPs)
    (hPk_mem : P_k ∈ FTPs) (hPk1 : P_k ≠ P_1) (hPk2 : P_k ≠ P_2) :
    ¬ HasFixedHeadingSegmentTo p W γ P_k :=
  Papers.arxiv_2304_06499.theorem3_nonEssential_impossible
    hW γ hALO hess hPk_mem hPk1 hPk2

/-- Theorem 3 (`thrm:TangentCountToObstacle`): in a non-pinched polygonal free space, if `P_B` is
not directly reachable from `P_A` and `(P_1, P_2)` is an essential pair of standard FTPs, then
every ALO trajectory from `(P_A, Z_A)` to `P_B` must begin with a fixed-heading ALO glide segment
to either `P_1` or `P_2`. -/
theorem theorem3_tangentCountToObstacle (hW : ‖W‖ < p.V_max)
    (hpoly : IsNonPinchedPolygonal (p.freeSpace W DTM P_A Z_A))
    (hnotReach : ¬ DirectlyReachable (p.freeSpace W DTM P_A Z_A) P_A P_B)
    (γ : FeasibleTrajectory p W DTM P_A Z_A P_B) (hALO : IsALOTrajectory γ)
    (hess : IsEssentialFTPPair (p.freeSpace W DTM P_A Z_A) P_A P_B P_1 P_2
      {P | IsStandardFTP (p.freeSpace W DTM P_A Z_A) P_A P}) :
    HasFixedHeadingSegmentTo p W γ P_1 ∨ HasFixedHeadingSegmentTo p W γ P_2 := by
  obtain ⟨P_T, hFTP, hseg⟩ := theorem2_tangentToObstacle hW hpoly hnotReach γ hALO
  by_cases h1 : P_T = P_1
  · exact Or.inl (h1 ▸ hseg)
  · by_cases h2 : P_T = P_2
    · exact Or.inr (h2 ▸ hseg)
    · exact (theorem3_nonEssential_impossible hW γ hALO hess hFTP h1 h2 hseg).elim

/-- Unconditional Theorem 3 when `P_A ∈ interior FREE` and the ALO trajectory exits
`directlyReachableSet` at an interior point of `FREE` (removing `IsNonPinchedPolygonal`). -/
theorem theorem3_tangentCountToObstacle_of_interior_exit (hW : ‖W‖ < p.V_max)
    (hDTM : Continuous DTM) (hPA_int : P_A ∈ interior (p.freeSpace W DTM P_A Z_A))
    (γ : FeasibleTrajectory p W DTM P_A Z_A P_B) (hALO : IsALOTrajectory γ)
    (hexit : ∃ t₀ ∈ Set.Icc 0 γ.t_f,
      γ.pos t₀ ∈ interior (p.freeSpace W DTM P_A Z_A) ∧
      γ.pos t₀ ∈ directlyReachableSet (p.freeSpace W DTM P_A Z_A) P_A ∧
      γ.pos t₀ ∈ closure (potentiallyReachableSet (p.freeSpace W DTM P_A Z_A) P_A))
    (hess : IsEssentialFTPPair (p.freeSpace W DTM P_A Z_A) P_A P_B P_1 P_2
      {P | IsStandardFTP (p.freeSpace W DTM P_A Z_A) P_A P}) :
    HasFixedHeadingSegmentTo p W γ P_1 ∨ HasFixedHeadingSegmentTo p W γ P_2 := by
  obtain ⟨P_T, hFTP, hseg⟩ := theorem2_interior_exit hW hDTM hPA_int γ hALO hexit
  by_cases h1 : P_T = P_1
  · exact Or.inl (h1 ▸ hseg)
  · by_cases h2 : P_T = P_2
    · exact Or.inr (h2 ▸ hseg)
    · exact (theorem3_nonEssential_impossible hW γ hALO hess hFTP h1 h2 hseg).elim

/-- Theorem 3 (`thrm:TangentCountToObstacle`) over the full FTP set `IsFTP` at scale `ε₂`: in a
non-pinched polygonal free space, if `P_B` is not directly reachable from `P_A` and `(P_1, P_2)`
is an essential pair of FTPs at scale `ε₂`, then every ALO trajectory from `(P_A, Z_A)` to `P_B`
must begin with a fixed-heading ALO glide segment to either `P_1` or `P_2`. -/
theorem theorem3_tangentCountToObstacle_isFTP {ε₂ : ℝ} (hW : ‖W‖ < p.V_max)
    (hpoly : IsNonPinchedPolygonal (p.freeSpace W DTM P_A Z_A))
    (hnotReach : ¬ DirectlyReachable (p.freeSpace W DTM P_A Z_A) P_A P_B)
    (γ : FeasibleTrajectory p W DTM P_A Z_A P_B) (hALO : IsALOTrajectory γ)
    (hess : IsEssentialFTPPair (p.freeSpace W DTM P_A Z_A) P_A P_B P_1 P_2
      {P | IsFTP (p.freeSpace W DTM P_A Z_A) ε₂ P_A P}) :
    HasFixedHeadingSegmentTo p W γ P_1 ∨ HasFixedHeadingSegmentTo p W γ P_2 := by
  obtain ⟨P_T, hFTP, hseg⟩ := theorem2_tangentToObstacle hW hpoly hnotReach γ hALO
  by_cases h1 : P_T = P_1
  · exact Or.inl (h1 ▸ hseg)
  · by_cases h2 : P_T = P_2
    · exact Or.inr (h2 ▸ hseg)
    · exact (theorem3_nonEssential_impossible hW γ hALO hess hFTP.isFTP h1 h2 hseg).elim

/-- Local free-space version of `theorem3_nonEssential_impossible` over any fixed `FREE`: no
cost-minimal `FREE`-staying free-space trajectory from `P_A` to `P_B` can include a fixed-heading
ALO glide segment to any non-essential FTP `P_k ∈ FTPs \ {P_1, P_2}`. -/
theorem theorem3_localFreeSpace_nonEssential_impossible
    {FREE : Set (EuclideanSpace ℝ (Fin 2))} (hW : ‖W‖ < p.V_max)
    (γ : FreeSpaceTrajectory p W P_A P_B)
    (hγF : ∀ t ∈ Set.Icc 0 γ.t_f, γ.pos t ∈ FREE)
    (hmin : ∀ γ' : FreeSpaceTrajectory p W P_A P_B,
      (∀ t ∈ Set.Icc 0 γ'.t_f, γ'.pos t ∈ FREE) → γ.cost ≤ γ'.cost)
    (hess : IsEssentialFTPPair FREE P_A P_B P_1 P_2 FTPs)
    (hPk_mem : P_k ∈ FTPs) (hPk1 : P_k ≠ P_1) (hPk2 : P_k ≠ P_2) :
    ¬ HasFixedHeadingFreeSpaceSegmentTo p W γ P_k :=
  freeSpace_nonEssential_impossible_of_prefix_opt hW γ hγF (fun {t₁} ht₁ hreach₁ => by
    refine le_antisymm ?_ (theorem1_freeSpace_lower_bound hW (γ.prefix ht₁))
    let γ_str := straightGlideTrajectory hW P_A (γ.pos t₁)
    let γ' := γ_str.append (γ.suffix ht₁)
    have hγ'_F : ∀ t ∈ Set.Icc 0 γ'.t_f, γ'.pos t ∈ FREE := fun t ht => by
      rw [FreeSpaceTrajectory.append_pos]; split_ifs with hle
      · exact (directlyReachable_iff_visibleIn.mp hreach₁).segment_subset
          (straightGlideTrajectory_pos_mem_segment hW P_A (γ.pos t₁) ⟨ht.1, hle⟩)
      · push Not at hle; rw [FreeSpaceTrajectory.suffix_pos]
        have htf_eq : γ'.t_f = γ_str.t_f + (γ.t_f - t₁) := by
          dsimp [γ']; rw [FreeSpaceTrajectory.append_t_f, FreeSpaceTrajectory.suffix_t_f]
        exact hγF (t₁ + (t - γ_str.t_f)) ⟨by linarith [ht₁.1], by linarith [ht.2]⟩
    have hle := hmin γ' hγ'_F
    rw [FreeSpaceTrajectory.append_cost, straightGlideTrajectory_cost,
      FreeSpaceTrajectory.suffix_cost] at hle
    rw [FreeSpaceTrajectory.prefix_cost]; linarith) hess hPk_mem hPk1 hPk2

/-- Local free-space version of Theorem 3 (`thrm:TangentCountToObstacle`) over any fixed
non-pinched polygonal region `FREE`: if `P_B` is not directly reachable from `P_A` and `(P_1, P_2)`
is an essential pair of standard FTPs, then every cost-minimal `FREE`-staying free-space
trajectory from `P_A` to `P_B` must begin with a fixed-heading ALO glide segment to either `P_1`
or `P_2`. -/
theorem theorem3_localFreeSpace {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    (hW : ‖W‖ < p.V_max) (hpoly : IsNonPinchedPolygonal FREE)
    (hnotReach : ¬ DirectlyReachable FREE P_A P_B)
    (γ : FreeSpaceTrajectory p W P_A P_B)
    (hγF : ∀ t ∈ Set.Icc 0 γ.t_f, γ.pos t ∈ FREE)
    (hmin : ∀ γ' : FreeSpaceTrajectory p W P_A P_B,
      (∀ t ∈ Set.Icc 0 γ'.t_f, γ'.pos t ∈ FREE) → γ.cost ≤ γ'.cost)
    (hess : IsEssentialFTPPair FREE P_A P_B P_1 P_2 {P | IsStandardFTP FREE P_A P}) :
    HasFixedHeadingFreeSpaceSegmentTo p W γ P_1 ∨
      HasFixedHeadingFreeSpaceSegmentTo p W γ P_2 := by
  obtain ⟨P_T, hFTP, hseg⟩ := theorem2_localFreeSpace hW hpoly hnotReach γ hγF hmin
  by_cases h1 : P_T = P_1
  · exact Or.inl (h1 ▸ hseg)
  · by_cases h2 : P_T = P_2
    · exact Or.inr (h2 ▸ hseg)
    · exact (theorem3_localFreeSpace_nonEssential_impossible hW γ hγF hmin hess
        hFTP h1 h2 hseg).elim

end Theorem3

end Papers.arxiv_2304_06499
