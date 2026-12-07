module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Kostitsyna, Tim Ophelders, Irene
   Parada, Tom Peters, Willem Sonke, Bettina Speckmann, "Optimal In-Place Compaction of Sliding
   Cubes", arXiv:2312.15096, https://arxiv.org/abs/2312.15096. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15096.LocalReduction

import Mathlib.Tactic

/-!
# Local Z-Reduction Move Sequences and Unlocking Potential Note

Explicit valid sliding-cube move sequences for operations (a)–(d) (`main.tex:250-293`), together
with the concrete counterexample (`main.tex:573`) showing that under the paper's exact potential
$\Pi_c = w_c (c_x + 2 c_y + 4 c_z)$ unlocking a locked pillar can leave $\Pi_\C$ unchanged, and
the sharp repair showing all operations (a)–(d) strictly decrease the equivalent potential
$\tilde\Pi_c = w_c (c_x + 3 c_y + 9 c_z)$.

## Main results

* `operationA_move`, `operationB_move`, `operationC_move`, `operationD_move`: valid `≤ 3`-move
  sequences decreasing `coordSumZ` by `1` and strictly decreasing `repairedConfigPotential`.
* `counterexample_unlock_potential_unchanged`: 3-cube witness for operation (d) with unlocking
  having `configPotential C' = configPotential C` (`210 = 210`) and
  `repairedConfigPotential C' < repairedConfigPotential C` (`450 < 465`).
-/

namespace Papers.arxiv_2312_15096

public section

/-- Operation (a) (`enum:pillar_a`, `main.tex:251-253`) yields a valid single convex transition
that preserves nonnegativity and strictly decreases `coordSumZ`, `configPotential`, and
`repairedConfigPotential`. -/
theorem operationA_move {C : Finset Coord} (hval : IsValidConfig C)
    {P : Subpillar} (hPsub : IsSubpillar C P) (hPnc : IsNonCutSet C P.cubes)
    (hA : AppliesA C P) :
    ∃ C' : Finset Coord, IsMoveSeq 1 C C' ∧ IsNonneg C' ∧
      coordSumZ C' = coordSumZ C - 1 ∧
      configPotential C' < configPotential C ∧
      repairedConfigPotential C' < repairedConfigPotential C := by
  obtain ⟨P', htop, hzt_le⟩ := appliesA_iff.mp hA
  obtain ⟨hP'adj, hP'max⟩ := isTopmostAdjPillar_iff.mp htop
  obtain ⟨hP'p, hside, hov⟩ := isSideAdjPillar_iff_overlap.mp hP'adj
  have hP'le := P'.hle
  have hnn := hval.nonneg
  have hzb_le : P.zb ≤ P.zt - 2 := by omega
  let c : Coord := (P.x, P.y, P.zt)
  let a : Coord := (P.x, P.y, P.zt - 1)
  let c' : Coord := (P'.x, P'.y, P.zt - 1)
  let b : Coord := (P'.x, P'.y, P.zt)
  have hcC : c ∈ C := hPsub.subset P.top_mem_cubes
  have haC : a ∈ C := hPsub.subset (by
    rw [Subpillar.mem_cubes_iff]; dsimp only [a]; exact ⟨rfl, rfl, by omega, by omega⟩)
  have hnot_side : ∀ z : ℤ, P.zt - 1 ≤ z → z ≤ P.zt → (P'.x, P'.y, z) ∉ C := by
    intro z hz1 hz2 hm
    let Q := pillarOf C (P'.x, P'.y, z) hm
    have hQp := pillarOf_isPillar hm
    have hQmem' := (Subpillar.mem_cubes_iff Q _).mp (mem_pillarOf hm)
    dsimp only at hQmem'
    have hQadj : IsSideAdjSubpillar C P Q := isSideAdjPillar_iff_overlap.mpr
      ⟨hQp, by rw [← hQmem'.1, ← hQmem'.2.1]; exact hside, by omega⟩
    have hQle := hP'max Q hQadj hQmem'.1.symm hQmem'.2.1.symm
    omega
  have hnot_c' : c' ∉ C := hnot_side (P.zt - 1) le_rfl (by omega)
  have hnot_b : b ∉ C := hnot_side P.zt (by omega) le_rfl
  have hne_sdiff : (C \ P.cubes).Nonempty :=
    ⟨(P'.x, P'.y, P'.zt), Finset.mem_sdiff.mpr ⟨hP'p.subset P'.top_mem_cubes,
      Finset.disjoint_right.mp (sideAdj_disjoint hP'adj) P'.top_mem_cubes⟩⟩
  have herase_conn : IsConnected (C.erase c) := by
    refine isConnected_erase_of_nonCut_subpillar hPsub hPnc hne_sdiff
      (z := P.zt) P.hle le_rfl ?_ (fun h ↦ (lt_irrefl _ h).elim)
    intro _
    rw [setsAdj_iff]
    refine ⟨(P.x, P.y, P'.zt), ?_, (P'.x, P'.y, P'.zt), ?_, ?_⟩
    · rw [Subpillar.mem_cubes_iff]; dsimp only; exact ⟨rfl, rfl, by omega, by omega⟩
    · exact Finset.mem_sdiff.mpr ⟨hP'p.subset P'.top_mem_cubes,
        Finset.disjoint_right.mp (sideAdj_disjoint hP'adj) P'.top_mem_cubes⟩
    · rw [gridAdj_iff]; rw [isSide_iff] at hside; simpa using hside
  have hside' := (isSide_iff _ _ _ _).mp hside
  have hcyc : IsFourCycle c a c' b := by
    rw [isFourCycle_iff]
    refine ⟨by simp [c, c']; omega, by simp [a, b], ?_, ?_, ?_, ?_⟩
    · rw [gridAdj_iff]; dsimp [c, a]; ring_nf; norm_num
    · rw [gridAdj_iff]; dsimp [a, c']; simpa using hside'
    · rw [gridAdj_iff]; dsimp [c', b]; ring_nf; norm_num
    · rw [gridAdj_iff]; dsimp [b, c]; rw [abs_sub_comm P'.x P.x, abs_sub_comm P'.y P.y]
      simpa using hside'
  have hmove : IsMove C c c' :=
    isMove_iff.mpr ⟨Or.inr (isConvexTransition_iff.mpr ⟨hcC, hnot_c', a, b, hcyc, haC, hnot_b⟩),
      herase_conn⟩
  have hnn' : IsNonneg (applyMove C c c') := by
    rw [isNonneg_iff]; intro d hd
    rcases mem_applyMove.mp hd with rfl | ⟨_, hdC⟩
    · have hP'nn := hnn.mem (hP'p.subset P'.top_mem_cubes)
      have hPnn0 := hnn.mem hcC
      dsimp only [c'] at *; dsimp only [c] at hPnn0; omega
    · exact hnn.mem hdC
  have hz_eq : coordSumZ (applyMove C c c') = coordSumZ C - 1 := by
    have hdiff := coordSumZ_applyMove hcC hnot_c'
    have hcz : c.2.2 = P.zt := rfl
    have hc'z : c'.2.2 = P.zt - 1 := rfl
    omega
  have hPnn := hnn.mem hcC
  have hPnn_x : 0 ≤ P.x := hPnn.1
  have hPnn_y : 0 ≤ P.y := hPnn.2.1
  have hPnn_z : 0 ≤ P.zb := (hnn.mem (hPsub.subset P.bottom_mem_cubes)).2.2
  have hpot : configPotential (applyMove C c c') < configPotential C := by
    have hdiff := configPotential_applyMove hcC hnot_c'
    have hlt : cubePotential c' < cubePotential c :=
      cubePotential_drop_z_side hPnn_x hPnn_y (by omega : 1 ≤ P.zt) hside
    omega
  have hrpot : repairedConfigPotential (applyMove C c c') < repairedConfigPotential C := by
    have hdiff := repairedConfigPotential_applyMove hcC hnot_c'
    have hlt : repairedCubePotential c' + 6 ≤ repairedCubePotential c :=
      repairedCubePotential_drop_z_side hPnn_x hPnn_y (by omega : 1 ≤ P.zt) hside
    omega
  exact ⟨applyMove C c c', hmove.toSeq, hnn', hz_eq, hpot, hrpot⟩

/-- Unlocking-potential counterexample (`main.tex:573`, `enum:pillar_e`): on the 3-cube valid
nonnegative configuration `C = {(0, 0, 3), (0, 0, 4), (0, 1, 3)}`, the locked non-cut pillar
`P = ⟨0, 0, 3, 4⟩` satisfies operation (d), and executing the unlocking slide
`(0, 0, 4) → (0, 1, 4)` followed by the convex transition `(0, 0, 3) → (0, 1, 2)` is a valid
2-move sequence reducing `coordSumZ` by `1` whose result `C' = {(0, 1, 2), (0, 1, 3), (0, 1, 4)}`
has the **same** paper potential `configPotential C' = configPotential C = 210`, whereas the
repaired potential strictly decreases (`450 < 465`). -/
theorem counterexample_unlock_potential_unchanged :
    ∃ (C C₁ C' : Finset Coord) (P P' : Subpillar),
      IsValidConfig C ∧ C.card = 3 ∧ ¬ IsFinished C ∧
      IsMaxSubpillar C P ∧ IsNonCutSet C P.cubes ∧ IsLocked C P ∧
      ¬ AppliesA C P ∧ ¬ AppliesB C P ∧ ¬ AppliesC C P ∧ AppliesD C P ∧
      IsBottommostAdjSubpillar C P P' ∧ P.zb = P'.zb ∧ 0 < P.zb ∧
      IsMove C (P.x, P.y, P.zt) (P'.x, P'.y, P.zt) ∧
      C₁ = applyMove C (P.x, P.y, P.zt) (P'.x, P'.y, P.zt) ∧
      IsMove C₁ (P.x, P.y, P.zb) (P'.x, P'.y, P'.zb - 1) ∧
      C' = applyMove C₁ (P.x, P.y, P.zb) (P'.x, P'.y, P'.zb - 1) ∧
      IsMoveSeq 2 C C' ∧ IsNonneg C' ∧
      coordSumZ C' = coordSumZ C - 1 ∧
      configPotential C' = configPotential C ∧
      repairedConfigPotential C' < repairedConfigPotential C := by
  let C : Finset Coord := {(0, 0, 3), (0, 0, 4), (0, 1, 3)}
  let C₁ : Finset Coord := {(0, 0, 3), (0, 1, 4), (0, 1, 3)}
  let C' : Finset Coord := {(0, 1, 2), (0, 1, 3), (0, 1, 4)}
  let P : Subpillar := ⟨0, 0, 3, 4, by omega⟩
  let P' : Subpillar := ⟨0, 1, 3, 3, by omega⟩
  have hC_list : C = [(0, 0, 4), (0, 0, 3), (0, 1, 3)].toFinset := by decide
  have hC_conn : IsConnected C := by
    rw [hC_list]
    refine isConnected_of_list_adj (by decide) ?_
    intro i hi
    match i with
    | 0 => rw [gridAdj_iff]; dsimp; norm_num
    | 1 => rw [gridAdj_iff]; dsimp; norm_num
    | i + 2 => exfalso; simp at hi; omega
  have hC_val : IsValidConfig C :=
    isValidConfig_iff.mpr ⟨hC_conn, by decide, by rw [isNonneg_iff]; decide⟩
  have hC_card : C.card = 3 := by decide
  have hC_unfin : ¬ IsFinished C := by
    rw [isFinished_iff]; push Not
    refine ⟨(0, 0, 3), by decide, ?_⟩
    rw [isFinishedCube_iff]; push Not
    refine ⟨0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by decide⟩
  have hPcubes : P.cubes = {(0, 0, 3), (0, 0, 4)} := by
    ext ⟨x, y, z⟩
    simp only [Subpillar.mem_cubes_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, P]
    omega
  have hP'cubes : P'.cubes = {(0, 1, 3)} := by
    ext ⟨x, y, z⟩
    simp only [Subpillar.mem_cubes_iff, Finset.mem_singleton, Prod.mk.injEq, P']
    omega
  have hPp : IsMaxSubpillar C P := isPillar_iff.mpr ⟨by rw [hPcubes]; decide, by decide, by decide⟩
  have hP'p : IsMaxSubpillar C P' :=
    isPillar_iff.mpr ⟨by rw [hP'cubes]; decide, by decide, by decide⟩
  have hsdiff : C \ P.cubes = {(0, 1, 3)} := by rw [hPcubes]; decide
  have hPnc : IsNonCutSet C P.cubes := by
    rw [isNonCutSet_iff, hsdiff]
    right
    exact isConnected_singleton _
  have hPlocked : IsLocked C P := by
    rw [isLocked_iff]; intro c hc hadj
    rw [Subpillar.mem_support_iff, hPcubes]
    have hmem : c = (0, 0, 3) ∨ c = (0, 0, 4) ∨ c = (0, 1, 3) := by
      simpa [C] using hc
    rcases hmem with rfl | rfl | rfl
    · decide
    · exfalso; rw [Subpillar.head_eq] at hadj; exact gridAdj_irrefl _ hadj
    · exfalso; rw [Subpillar.head_eq, gridAdj_iff] at hadj; dsimp [P] at hadj; norm_num at hadj
  have hQ_eq : ∀ Q : Subpillar, IsSideAdjSubpillar C P Q → Q.zb = 3 ∧ Q.zt = 3 := by
    intro Q hQ
    have hQp := (isSideAdjPillar_iff.mp hQ).1
    have hbot : (Q.x, Q.y, Q.zb) ∈ C \ P.cubes := Finset.mem_sdiff.mpr
      ⟨hQp.subset Q.bottom_mem_cubes, Finset.disjoint_right.mp (sideAdj_disjoint hQ)
        Q.bottom_mem_cubes⟩
    have htop : (Q.x, Q.y, Q.zt) ∈ C \ P.cubes := Finset.mem_sdiff.mpr
      ⟨hQp.subset Q.top_mem_cubes, Finset.disjoint_right.mp (sideAdj_disjoint hQ)
        Q.top_mem_cubes⟩
    rw [hsdiff, Finset.mem_singleton] at hbot htop
    exact ⟨(congrArg (fun p : Coord ↦ p.2.2) hbot), (congrArg (fun p : Coord ↦ p.2.2) htop)⟩
  have hnotA : ¬ AppliesA C P := by
    intro hA
    obtain ⟨Q, htop, hzt⟩ := appliesA_iff.mp hA
    have := (hQ_eq Q (isTopmostAdjPillar_iff.mp htop).1).2
    dsimp [P] at hzt; omega
  have hnotB : ¬ AppliesB C P := by
    intro hB
    obtain ⟨Q, hQ, hzb, _⟩ := appliesB_iff.mp hB
    have := (hQ_eq Q hQ).1
    dsimp [P] at hzb; omega
  have hnotC : ¬ AppliesC C P := by
    intro hC
    obtain ⟨_, Q, hQ, hzb⟩ := appliesC_iff.mp hC
    have := (hQ_eq Q hQ).1
    dsimp [P] at hzb; omega
  have hP'side : IsSideAdjSubpillar C P P' := isSideAdjPillar_iff_overlap.mpr
    ⟨hP'p, by rw [isSide_iff]; dsimp [P, P']; norm_num, by dsimp [P, P']; omega⟩
  have hP'bot : IsBottommostAdjSubpillar C P P' := by
    refine isBottommostAdjPillar_iff.mpr ⟨hP'side, fun Q hQ _ _ ↦ ?_⟩
    have := (hQ_eq Q hQ).1
    dsimp [P']; omega
  have hD : AppliesD C P :=
    appliesD_iff.mpr ⟨by decide, P', hP'bot, rfl, by dsimp [P]; omega⟩
  have hm1_conn : IsConnected (C.erase (0, 0, 4)) := by
    have heq : C.erase (0, 0, 4) = [(0, 0, 3), (0, 1, 3)].toFinset := by decide
    rw [heq]
    refine isConnected_of_list_adj (by decide) ?_
    intro i hi
    match i with
    | 0 => rw [gridAdj_iff]; dsimp; norm_num
    | i + 1 => exfalso; simp at hi
  have hm1 : IsMove C (0, 0, 4) (0, 1, 4) := by
    rw [isMove_iff]
    refine ⟨Or.inl (isSlide_iff.mpr ⟨by decide, by decide, (0, 0, 3), (0, 1, 3), ?_,
      by decide, by decide⟩), hm1_conn⟩
    rw [isFourCycle_iff]
    refine ⟨by decide, by decide, by rw [gridAdj_iff]; norm_num, by rw [gridAdj_iff]; norm_num,
      by rw [gridAdj_iff]; norm_num, by rw [gridAdj_iff]; norm_num⟩
  have hC1_eq : applyMove C (0, 0, 4) (0, 1, 4) = C₁ := by
    ext c; rw [mem_applyMove]; simp only [C, C₁, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : c = (0, 0, 4)
    · subst h1; decide
    · by_cases h2 : c = (0, 1, 4)
      · subst h2; decide
      · simp [h1, h2]
  have hm2_conn : IsConnected (C₁.erase (0, 0, 3)) := by
    have heq : C₁.erase (0, 0, 3) = [(0, 1, 3), (0, 1, 4)].toFinset := by decide
    rw [heq]
    refine isConnected_of_list_adj (by decide) ?_
    intro i hi
    match i with
    | 0 => rw [gridAdj_iff]; dsimp; norm_num
    | i + 1 => exfalso; simp at hi
  have hm2 : IsMove C₁ (0, 0, 3) (0, 1, 2) := by
    rw [isMove_iff]
    refine ⟨Or.inr (isConvexTransition_iff.mpr ⟨by decide, by decide, (0, 1, 3), (0, 0, 2), ?_,
      by decide, by decide⟩), hm2_conn⟩
    rw [isFourCycle_iff]
    refine ⟨by decide, by decide, by rw [gridAdj_iff]; norm_num, by rw [gridAdj_iff]; norm_num,
      by rw [gridAdj_iff]; norm_num, by rw [gridAdj_iff]; norm_num⟩
  have hC'_eq : applyMove C₁ (0, 0, 3) (0, 1, 2) = C' := by
    ext c; rw [mem_applyMove]; simp only [C₁, C', Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : c = (0, 0, 3)
    · subst h1; decide
    · by_cases h2 : c = (0, 1, 2)
      · subst h2; decide
      · simp [h1, h2, or_comm]
  have hseq : IsMoveSeq 2 C C' :=
    IsMoveSeq.cons hm1 (hC1_eq.symm ▸ IsMoveSeq.cons hm2 (hC'_eq.symm ▸ IsMoveSeq.refl C'))
  have hC'_nn : IsNonneg C' := by rw [isNonneg_iff]; decide
  have hZ : coordSumZ C' = coordSumZ C - 1 := by
    rw [coordSumZ_eq, coordSumZ_eq]; decide
  have hpot : configPotential C' = configPotential C := by
    rw [configPotential_eq, configPotential_eq]
    dsimp only [C, C']
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [cubePotential_eq, cubeWeight_eval]; norm_num
  have hrpot : repairedConfigPotential C' < repairedConfigPotential C := by
    rw [repairedConfigPotential_eq, repairedConfigPotential_eq]
    dsimp only [C, C']
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [repairedCubePotential_eq, cubeWeight_eval]; norm_num
  exact ⟨C, C₁, C', P, P', hC_val, hC_card, hC_unfin, hPp, hPnc, hPlocked,
    hnotA, hnotB, hnotC, hD, hP'bot, rfl, by dsimp [P]; omega,
    hm1, hC1_eq.symm, hm2, hC'_eq.symm, hseq, hC'_nn, hZ, hpot, hrpot⟩

/-- Operation (b) (`enum:pillar_c`, `main.tex:265-268`), with unlocking when locked, yields a valid
move sequence of length `2` or `3` preserving nonnegativity and strictly decreasing `coordSumZ`
and `repairedConfigPotential` (provided operation (a) does not apply). -/
theorem operationB_move {C : Finset Coord} (hval : IsValidConfig C)
    {P : Subpillar} (hP : IsSubpillar C P) (hPnc : IsNonCutSet C P.cubes)
    (hnotA : ¬ AppliesA C P) (hB : AppliesB C P) :
    ∃ (m : ℕ) (C' : Finset Coord), m ≤ 3 ∧ IsMoveSeq m C C' ∧ IsNonneg C' ∧
      coordSumZ C' = coordSumZ C - 1 ∧
      repairedConfigPotential C' < repairedConfigPotential C := by
  obtain ⟨P', hP'adj, hzb_lt, hnc_cube⟩ := appliesB_iff.mp hB
  obtain ⟨hP'p, hside, hov⟩ := isSideAdjPillar_iff_overlap.mp hP'adj
  have hP'le := P'.hle
  have hnn := hval.nonneg
  have hzb_le_zt : P'.zb ≤ P.zt := by omega
  let c₁ : Coord := (P.x, P.y, P'.zb - 1)
  let c₂ : Coord := (P.x, P.y, P'.zb)
  let t₁ : Coord := (P'.x, P'.y, P'.zb - 1)
  let t₂ : Coord := (P'.x, P'.y, P'.zb)
  have hc₁C : c₁ ∈ C := hP.subset (by
    rw [Subpillar.mem_cubes_iff]; dsimp only [c₁]; exact ⟨rfl, rfl, by omega, by omega⟩)
  have hc₂C : c₂ ∈ C := hP.subset (by
    rw [Subpillar.mem_cubes_iff]; dsimp only [c₂]; exact ⟨rfl, rfl, by omega, hzb_le_zt⟩)
  have ht₂C : t₂ ∈ C := hP'p.subset P'.bottom_mem_cubes
  have ht₁notC : t₁ ∉ C := hP'p.notMem_below
  have hside' := (isSide_iff _ _ _ _).mp hside
  have herase₁_conn : IsConnected (C.erase c₁) := by
    have hne : (C.erase c₁).Nonempty := by
      refine ⟨t₂, Finset.mem_erase.mpr ⟨?_, ht₂C⟩⟩
      intro heq
      have h1 := congrArg Prod.fst heq; have h2 := congrArg (fun p : Coord ↦ p.2.1) heq
      dsimp [t₂, c₁] at h1 h2; simp [h1, h2] at hside'
    rcases isNonCutCube_iff.mp hnc_cube with hemp | hconn
    · exact (hne.ne_empty hemp).elim
    · exact hconn
  have hcyc₁ : IsFourCycle c₁ t₁ t₂ c₂ := by
    rw [isFourCycle_iff]
    refine ⟨by simp [c₁, t₂], by simp [t₁, c₂], ?_, ?_, ?_, ?_⟩
    · rw [gridAdj_iff]; dsimp [c₁, t₁]; simpa using hside'
    · rw [gridAdj_iff]; dsimp [t₁, t₂]; ring_nf; norm_num
    · rw [gridAdj_iff]; dsimp [t₂, c₂]; rw [abs_sub_comm P'.x P.x, abs_sub_comm P'.y P.y]
      simpa using hside'
    · rw [gridAdj_iff]; dsimp [c₂, c₁]; ring_nf; norm_num
  have hmove₁ : IsMove C c₁ t₁ :=
    isMove_iff.mpr ⟨Or.inl (isSlide_iff.mpr ⟨hc₁C, ht₁notC, c₂, t₂, hcyc₁, hc₂C, ht₂C⟩),
      herase₁_conn⟩
  let C₁ : Finset Coord := applyMove C c₁ t₁
  have hC₁_nn : IsNonneg C₁ := by
    rw [isNonneg_iff]; intro d hd
    rcases mem_applyMove.mp hd with rfl | ⟨_, hdC⟩
    · have hP'nn := hnn.mem ht₂C; have hPnn := hnn.mem hc₁C
      dsimp only [t₁] at *; dsimp only [t₂] at hP'nn; dsimp only [c₁] at hPnn; omega
    · exact hnn.mem hdC
  have hlow_adj : ∀ h : P.zb < P'.zb - 1,
      SetsAdj (Subpillar.mk P.x P.y P.zb (P'.zb - 2) (by omega)).cubes (C \ P.cubes) := by
    intro hlt
    let L := (Subpillar.mk P.x P.y P.zb (P'.zb - 2) (by omega)).cubes
    have hLsub : L ⊆ C.erase c₁ := by
      intro d hd; rw [Subpillar.mem_cubes_iff] at hd; dsimp only at hd
      refine Finset.mem_erase.mpr ⟨fun heq ↦ by
        have := congrArg (fun p : Coord ↦ p.2.2) heq; dsimp [c₁] at this; omega,
        hP.subset ((Subpillar.mem_cubes_iff P d).mpr ⟨hd.1, hd.2.1, hd.2.2.1, by omega⟩)⟩
    have ht₂er : t₂ ∈ C.erase c₁ := Finset.mem_erase.mpr ⟨by
      intro heq; simp only [Prod.mk.injEq, t₂, c₁] at heq; omega, ht₂C⟩
    have ht₂notL : t₂ ∉ L := by
      intro hm; rw [Subpillar.mem_cubes_iff] at hm; dsimp only [t₂] at hm; omega
    have hbotL : (P.x, P.y, P.zb) ∈ L := by
      rw [Subpillar.mem_cubes_iff]; dsimp only; exact ⟨rfl, rfl, le_rfl, by omega⟩
    obtain ⟨w⟩ := herase₁_conn.preconnected ⟨(P.x, P.y, P.zb), hLsub hbotL⟩ ⟨t₂, ht₂er⟩
    have hex : ∀ {u v : ↥(C.erase c₁)} (p : (configGraph (C.erase c₁)).Walk u v),
        u.1 ∈ L → v.1 ∉ L → SetsAdj L ((C.erase c₁) \ L) := by
      intro u v p
      induction p with
      | nil => intro hu hv; exact (hv hu).elim
      | @cons u₁ u₂ u₃ hadj _ ih =>
        intro hu₁ hv
        by_cases hu₂ : u₂.1 ∈ L
        · exact ih hu₂ hv
        · exact setsAdj_iff.mpr ⟨u₁.1, hu₁, u₂.1, Finset.mem_sdiff.mpr ⟨u₂.2, hu₂⟩,
            (configGraph_adj u₁ u₂).mp hadj⟩
    obtain ⟨u, huL, v, hv, huv⟩ := setsAdj_iff.mp (hex w hbotL ht₂notL)
    obtain ⟨hver, hvnotL⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hvc₁, hvC⟩ := Finset.mem_erase.mp hver
    have hvnotP : v ∉ P.cubes := by
      intro hvP
      rw [Subpillar.mem_cubes_iff] at huL hvP; dsimp only at huL
      rcases gridAdj_cases huv with h | h | h | h | h | h
      all_goals
        have h1 := congrArg Prod.fst h; have h2 := congrArg (fun p : Coord ↦ p.2.1) h
        have h3 := congrArg (fun p : Coord ↦ p.2.2) h; dsimp only at h1 h2 h3
        by_cases hvz : v.2.2 = P'.zb - 1
        · apply hvc₁; rcases v with ⟨vx, vy, vz⟩; dsimp only at hvP hvz
          simp only [Prod.mk.injEq, c₁]; exact ⟨hvP.1, hvP.2.1, hvz⟩
        · exact hvnotL ((Subpillar.mem_cubes_iff _ v).mpr (by
            dsimp only; exact ⟨hvP.1, hvP.2.1, hvP.2.2.1, by omega⟩))
    exact setsAdj_iff.mpr ⟨u, huL, v, Finset.mem_sdiff.mpr ⟨hvC, hvnotP⟩, huv⟩
  have hbase_conn : IsConnected ((C \ P.cubes) ∪ {t₁}) := by
    have hne : (C \ P.cubes).Nonempty :=
      ⟨t₂, Finset.mem_sdiff.mpr ⟨ht₂C, Finset.disjoint_right.mp (sideAdj_disjoint hP'adj)
        P'.bottom_mem_cubes⟩⟩
    refine isConnected_union (hPnc.connected_of_nonempty hne) (isConnected_singleton t₁) (Or.inr ?_)
    refine setsAdj_iff.mpr ⟨t₂, Finset.mem_sdiff.mpr ⟨ht₂C,
      Finset.disjoint_right.mp (sideAdj_disjoint hP'adj) P'.bottom_mem_cubes⟩,
      t₁, Finset.mem_singleton_self _, ?_⟩
    rw [gridAdj_iff]; dsimp [t₂, t₁]; ring_nf; norm_num
  have hRlo_conn : IsConnected (((C \ P.cubes) ∪ {t₁}) ∪
      (if h : P.zb < P'.zb - 1 then
        (Subpillar.mk P.x P.y P.zb (P'.zb - 2) (by omega)).cubes else ∅)) := by
    by_cases hlt : P.zb < P'.zb - 1
    · simp only [hlt, ↓reduceDIte]
      refine isConnected_union hbase_conn (isConnected_subpillar _) (Or.inr ?_)
      obtain ⟨a, ha, b, hb, hab⟩ := setsAdj_iff.mp (hlow_adj hlt)
      exact setsAdj_iff.mpr ⟨b, Finset.mem_union_left _ hb, a, ha, gridAdj_symm hab⟩
    · simp only [hlt, ↓reduceDIte, Finset.union_empty]
      exact hbase_conn
  have hPnn_c₂ := hnn.mem hc₂C
  by_cases hconn2 : IsConnected (C₁.erase c₂)
  · have hc₂C₁ : c₂ ∈ C₁ := mem_applyMove.mpr (Or.inr ⟨by simp [c₂, c₁]; omega, hc₂C⟩)
    have hc₁notC₁ : c₁ ∉ C₁ := by
      intro hm; rcases mem_applyMove.mp hm with h | ⟨h, _⟩
      · have h1 := congrArg Prod.fst h; have h2 := congrArg (fun p : Coord ↦ p.2.1) h
        dsimp [c₁, t₁] at h1 h2; simp [h1, h2] at hside'
      · exact h rfl
    have ht₂C₁ : t₂ ∈ C₁ := mem_applyMove.mpr (Or.inr ⟨by
      intro h; simp only [Prod.mk.injEq, t₂, c₁] at h; omega, ht₂C⟩)
    have ht₁C₁ : t₁ ∈ C₁ := mem_applyMove.mpr (Or.inl rfl)
    have hcyc₂ : IsFourCycle c₂ c₁ t₁ t₂ := by
      rw [isFourCycle_iff]
      refine ⟨by simp [c₂, t₁]; omega, by simp [c₁, t₂], ?_, ?_, ?_, ?_⟩
      · rw [gridAdj_iff]; dsimp [c₂, c₁]; ring_nf; norm_num
      · rw [gridAdj_iff]; dsimp [c₁, t₁]; simpa using hside'
      · rw [gridAdj_iff]; dsimp [t₁, t₂]; ring_nf; norm_num
      · rw [gridAdj_iff]; dsimp [t₂, c₂]; rw [abs_sub_comm P'.x P.x, abs_sub_comm P'.y P.y]
        simpa using hside'
    have hmove₂ : IsMove C₁ c₂ c₁ :=
      isMove_iff.mpr ⟨Or.inl (isSlide_iff.mpr ⟨hc₂C₁, hc₁notC₁, t₂, t₁, hcyc₂, ht₂C₁, ht₁C₁⟩),
        hconn2⟩
    let C₂ := applyMove C₁ c₂ c₁
    have hC₂_eq : C₂ = applyMove C c₂ t₁ := by
      ext d
      simp only [C₂, C₁, mem_applyMove]
      by_cases hdc₁ : d = c₁
      · subst hdc₁
        have hc₁c₂ : c₁ ≠ c₂ := by simp [c₁, c₂]
        have hc₁t₁ : c₁ ≠ t₁ := by
          intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg (fun p : Coord ↦ p.2.1) h
          dsimp [c₁, t₁] at h1 h2; simp [h1, h2] at hside'
        simp [hc₁c₂, hc₁t₁, hc₁C]
      · by_cases hdc₂ : d = c₂
        · subst hdc₂
          have hc₂t₁ : c₂ ≠ t₁ := by simp [c₂, t₁]; omega
          simp [hdc₁, hc₂t₁]
        · by_cases hdt₁ : d = t₁
          · subst hdt₁; simp [hdc₁, hdc₂]
          · simp [hdc₁, hdc₂, hdt₁]
    have hnn₂ : IsNonneg C₂ := by
      rw [hC₂_eq, isNonneg_iff]; intro d hd
      rcases mem_applyMove.mp hd with rfl | ⟨_, hdC⟩
      · exact hC₁_nn.mem ht₁C₁
      · exact hnn.mem hdC
    have hZ₂ : coordSumZ C₂ = coordSumZ C - 1 := by
      rw [hC₂_eq]; have hd := coordSumZ_applyMove hc₂C ht₁notC
      have hc₂z : c₂.2.2 = P'.zb := rfl
      have ht₁z : t₁.2.2 = P'.zb - 1 := rfl
      omega
    have hrpot₂ : repairedConfigPotential C₂ < repairedConfigPotential C := by
      rw [hC₂_eq]
      have hdiff := repairedConfigPotential_applyMove hc₂C ht₁notC
      have hlt : repairedCubePotential t₁ + 6 ≤ repairedCubePotential c₂ :=
        repairedCubePotential_drop_z_side hPnn_c₂.1 hPnn_c₂.2.1
          (by have := (hnn.mem hc₁C).2.2; dsimp [c₁] at this; omega) hside
      omega
    exact ⟨2, C₂, by omega, IsMoveSeq.cons hmove₁ hmove₂.toSeq, hnn₂, hZ₂, hrpot₂⟩
  · have hzt_gt : P'.zb < P.zt := by
      by_contra hle
      have heq : P'.zb = P.zt := by omega
      apply hconn2
      have heq_set : C₁.erase c₂ = ((C \ P.cubes) ∪ {t₁}) ∪
          (if h : P.zb < P'.zb - 1 then
            (Subpillar.mk P.x P.y P.zb (P'.zb - 2) (by omega)).cubes else ∅) := by
        ext d
        simp only [C₁, Finset.mem_erase, mem_applyMove, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hdc₂, rfl | ⟨hdc₁, hdC⟩⟩
          · left; right; rfl
          · by_cases hdP : d ∈ P.cubes
            · right
              rw [Subpillar.mem_cubes_iff] at hdP
              have hdz1 : d.2.2 ≠ P'.zb := fun hz ↦ hdc₂ (by
                rcases d with ⟨dx, dy, dz⟩; simp only [Prod.mk.injEq, c₂]; exact ⟨hdP.1, hdP.2.1,
                  hz⟩)
              have hdz2 : d.2.2 ≠ P'.zb - 1 := fun hz ↦ hdc₁ (by
                rcases d with ⟨dx, dy, dz⟩; simp only [Prod.mk.injEq, c₁]; exact ⟨hdP.1, hdP.2.1,
                  hz⟩)
              have hlt : P.zb < P'.zb - 1 := by omega
              simp only [hlt, ↓reduceDIte, Subpillar.mem_cubes_iff]
              exact ⟨hdP.1, hdP.2.1, hdP.2.2.1, by omega⟩
            · left; left; exact ⟨hdC, hdP⟩
        · rintro ((⟨hdC, hdP⟩ | rfl) | hlo)
          · refine ⟨fun h ↦ hdP (h ▸ (by
                rw [Subpillar.mem_cubes_iff]; dsimp only [c₂]; exact ⟨rfl, rfl, by omega,
                  hzb_le_zt⟩)),
              Or.inr ⟨fun h ↦ hdP (h ▸ (by
                rw [Subpillar.mem_cubes_iff]; dsimp only [c₁]; exact ⟨rfl, rfl, by omega,
                  by omega⟩)),
                hdC⟩⟩
          · exact ⟨by simp [t₁, c₂], Or.inl rfl⟩
          · split_ifs at hlo with hlt
            · rw [Subpillar.mem_cubes_iff] at hlo; dsimp only at hlo
              refine ⟨fun h ↦ by
                  have := congrArg (fun p : Coord ↦ p.2.2) h; dsimp [c₂] at this; omega,
                Or.inr ⟨fun h ↦ by
                    have := congrArg (fun p : Coord ↦ p.2.2) h; dsimp [c₁] at this; omega,
                  hP.subset ((Subpillar.mem_cubes_iff P d).mpr
                    ⟨hlo.1, hlo.2.1, hlo.2.2.1, by omega⟩)⟩⟩
            · simp at hlo
      rw [heq_set]; exact hRlo_conn
    have hhi_noadj : ¬ SetsAdj
        (Subpillar.mk P.x P.y (P'.zb + 1) P.zt (by omega)).cubes (C \ P.cubes) := by
      intro hadj_hi
      apply hconn2
      have heq_set : C₁.erase c₂ = (((C \ P.cubes) ∪ {t₁}) ∪
          (if h : P.zb < P'.zb - 1 then
            (Subpillar.mk P.x P.y P.zb (P'.zb - 2) (by omega)).cubes else ∅)) ∪
          (Subpillar.mk P.x P.y (P'.zb + 1) P.zt (by omega)).cubes := by
        ext d
        simp only [C₁, Finset.mem_erase, mem_applyMove, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hdc₂, rfl | ⟨hdc₁, hdC⟩⟩
          · left; left; right; rfl
          · by_cases hdP : d ∈ P.cubes
            · rw [Subpillar.mem_cubes_iff] at hdP
              have hdz1 : d.2.2 ≠ P'.zb := fun hz ↦ hdc₂ (by
                rcases d with ⟨dx, dy, dz⟩; simp only [Prod.mk.injEq, c₂]; exact ⟨hdP.1, hdP.2.1,
                  hz⟩)
              have hdz2 : d.2.2 ≠ P'.zb - 1 := fun hz ↦ hdc₁ (by
                rcases d with ⟨dx, dy, dz⟩; simp only [Prod.mk.injEq, c₁]; exact ⟨hdP.1, hdP.2.1,
                  hz⟩)
              rcases lt_or_gt_of_ne hdz1 with hlt1 | hgt1
              · left; right
                have hlt : P.zb < P'.zb - 1 := by omega
                simp only [hlt, ↓reduceDIte, Subpillar.mem_cubes_iff]
                exact ⟨hdP.1, hdP.2.1, hdP.2.2.1, by omega⟩
              · right
                rw [Subpillar.mem_cubes_iff]; dsimp only
                exact ⟨hdP.1, hdP.2.1, by omega, hdP.2.2.2⟩
            · left; left; left; exact ⟨hdC, hdP⟩
        · rintro (((⟨hdC, hdP⟩ | rfl) | hlo) | hhi)
          · refine ⟨fun h ↦ hdP (h ▸ (by
                rw [Subpillar.mem_cubes_iff]; dsimp only [c₂]; exact ⟨rfl, rfl, by omega,
                  hzb_le_zt⟩)),
              Or.inr ⟨fun h ↦ hdP (h ▸ (by
                rw [Subpillar.mem_cubes_iff]; dsimp only [c₁]; exact ⟨rfl, rfl, by omega,
                  by omega⟩)),
                hdC⟩⟩
          · exact ⟨by simp [t₁, c₂], Or.inl rfl⟩
          · split_ifs at hlo with hlt
            · rw [Subpillar.mem_cubes_iff] at hlo; dsimp only at hlo
              refine ⟨fun h ↦ by
                  have := congrArg (fun p : Coord ↦ p.2.2) h; dsimp [c₂] at this; omega,
                Or.inr ⟨fun h ↦ by
                    have := congrArg (fun p : Coord ↦ p.2.2) h; dsimp [c₁] at this; omega,
                  hP.subset ((Subpillar.mem_cubes_iff P d).mpr
                    ⟨hlo.1, hlo.2.1, hlo.2.2.1, by omega⟩)⟩⟩
            · simp at hlo
          · rw [Subpillar.mem_cubes_iff] at hhi; dsimp only at hhi
            refine ⟨fun h ↦ by
                have := congrArg (fun p : Coord ↦ p.2.2) h; dsimp [c₂] at this; omega,
              Or.inr ⟨fun h ↦ by
                  have := congrArg (fun p : Coord ↦ p.2.2) h; dsimp [c₁] at this; omega,
                hP.subset ((Subpillar.mem_cubes_iff P d).mpr ⟨hhi.1, hhi.2.1, by omega,
                  hhi.2.2.2⟩)⟩⟩
      rw [heq_set]
      refine isConnected_union hRlo_conn (isConnected_subpillar _) (Or.inr ?_)
      obtain ⟨a, ha, b, hb, hab⟩ := setsAdj_iff.mp hadj_hi
      exact setsAdj_iff.mpr ⟨b, Finset.mem_union_left _ (Finset.mem_union_left _ hb), a, ha,
        gridAdj_symm hab⟩
    obtain ⟨T, hTtop, _, _, _⟩ := exists_topmost_sideAdj_pillar hP'adj
    have hTzt_ge : P.zt - 1 ≤ T.zt := by
      by_contra hlt; exact hnotA (appliesA_iff.mpr ⟨T, hTtop, by omega⟩)
    have hTadj := (isTopmostAdjPillar_iff.mp hTtop).1
    obtain ⟨hTp, hTside, hTov⟩ := isSideAdjPillar_iff_overlap.mp hTadj
    have hTzt_le : T.zt ≤ P'.zb := by
      by_contra hgt
      have hmin_ge : P'.zb + 1 ≤ min P.zt T.zt := by omega
      let z := min P.zt T.zt
      have hzT : (T.x, T.y, z) ∈ T.cubes := by
        rw [Subpillar.mem_cubes_iff]; dsimp only [z]; exact ⟨rfl, rfl, by omega, min_le_right _ _⟩
      have hz_sdiff : (T.x, T.y, z) ∈ C \ P.cubes :=
        Finset.mem_sdiff.mpr ⟨hTp.subset hzT, Finset.disjoint_right.mp (sideAdj_disjoint hTadj) hzT⟩
      have hz_hi : (P.x, P.y, z) ∈ (Subpillar.mk P.x P.y (P'.zb + 1) P.zt (by omega)).cubes := by
        rw [Subpillar.mem_cubes_iff]; dsimp only [z]; exact ⟨rfl, rfl, hmin_ge, min_le_left _ _⟩
      have hadj_z : gridAdj (P.x, P.y, z) (T.x, T.y, z) := by
        rw [gridAdj_iff]; rw [isSide_iff] at hTside; simpa using hTside
      exact hhi_noadj (setsAdj_iff.mpr ⟨_, hz_hi, _, hz_sdiff, hadj_z⟩)
    have hzt_eq : P.zt = P'.zb + 1 := by omega
    let hd : Coord := (P.x, P.y, P.zt)
    let hd' : Coord := (P'.x, P'.y, P.zt)
    have hhd'_notC : hd' ∉ C := by
      intro hm
      have hhd'_notP : hd' ∉ P.cubes := by
        intro hp; rw [Subpillar.mem_cubes_iff] at hp; dsimp [hd'] at hp; simp [hp.1,
          hp.2.1] at hside'
      have hhd_hi : hd ∈ (Subpillar.mk P.x P.y (P'.zb + 1) P.zt (by omega)).cubes := by
        rw [Subpillar.mem_cubes_iff]; dsimp only [hd]; exact ⟨rfl, rfl, by omega, le_rfl⟩
      have hadj : gridAdj hd hd' := by rw [gridAdj_iff]; dsimp [hd, hd']; simpa using hside'
      exact hhi_noadj (setsAdj_iff.mpr ⟨hd, hhd_hi, hd', Finset.mem_sdiff.mpr ⟨hm, hhd'_notP⟩,
        hadj⟩)
    have hhd_C₁ : hd ∈ C₁ := mem_applyMove.mpr (Or.inr ⟨by simp [hd, c₁]; omega,
      hP.subset P.top_mem_cubes⟩)
    have hhd'_notC₁ : hd' ∉ C₁ := by
      intro hm; rcases mem_applyMove.mp hm with h | ⟨_, hC⟩
      · simp only [Prod.mk.injEq, hd', t₁] at h; omega
      · exact hhd'_notC hC
    have hc₂C₁ : c₂ ∈ C₁ := mem_applyMove.mpr (Or.inr ⟨by simp [c₂, c₁]; omega, hc₂C⟩)
    have ht₂C₁ : t₂ ∈ C₁ := mem_applyMove.mpr (Or.inr ⟨by
      intro h; simp only [Prod.mk.injEq, t₂, c₁] at h; omega, ht₂C⟩)
    have ht₁C₁ : t₁ ∈ C₁ := mem_applyMove.mpr (Or.inl rfl)
    let Rlo : Finset Coord := ((C \ P.cubes) ∪ {t₁}) ∪
      (if h : P.zb < P'.zb - 1 then
        (Subpillar.mk P.x P.y P.zb (P'.zb - 2) (by omega)).cubes else ∅)
    have hC₁_erase_hd_eq : C₁.erase hd = Rlo ∪ {c₂} := by
      ext d
      simp only [C₁, Rlo, Finset.mem_erase, mem_applyMove, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hdhd, rfl | ⟨hdc₁, hdC⟩⟩
        · left; left; right; rfl
        · by_cases hdP : d ∈ P.cubes
          · rw [Subpillar.mem_cubes_iff] at hdP
            have hdz_top : d.2.2 ≠ P.zt := fun hz ↦ hdhd (by
              rcases d with ⟨dx, dy, dz⟩; simp only [Prod.mk.injEq, hd]; exact ⟨hdP.1, hdP.2.1, hz⟩)
            have hdz_c1 : d.2.2 ≠ P'.zb - 1 := fun hz ↦ hdc₁ (by
              rcases d with ⟨dx, dy, dz⟩; simp only [Prod.mk.injEq, c₁]; exact ⟨hdP.1, hdP.2.1, hz⟩)
            by_cases hdz_c2 : d.2.2 = P'.zb
            · right; rcases d with ⟨dx, dy, dz⟩; simp only [Prod.mk.injEq, c₂]
              exact ⟨hdP.1, hdP.2.1, hdz_c2⟩
            · left; right
              have hlt : P.zb < P'.zb - 1 := by omega
              simp only [hlt, ↓reduceDIte, Subpillar.mem_cubes_iff]
              exact ⟨hdP.1, hdP.2.1, hdP.2.2.1, by omega⟩
          · left; left; left; exact ⟨hdC, hdP⟩
      · rintro (((⟨hdC, hdP⟩ | rfl) | hlo) | rfl)
        · refine ⟨fun h ↦ hdP (h ▸ P.top_mem_cubes),
            Or.inr ⟨fun h ↦ hdP (h ▸ (by
              rw [Subpillar.mem_cubes_iff]; dsimp only [c₁]; exact ⟨rfl, rfl, by omega, by omega⟩)),
              hdC⟩⟩
        · exact ⟨by simp [t₁, hd]; omega, Or.inl rfl⟩
        · split_ifs at hlo with hlt
          · rw [Subpillar.mem_cubes_iff] at hlo; dsimp only at hlo
            refine ⟨fun h ↦ by
                have := congrArg (fun p : Coord ↦ p.2.2) h; dsimp [hd] at this; omega,
              Or.inr ⟨fun h ↦ by
                  have := congrArg (fun p : Coord ↦ p.2.2) h; dsimp [c₁] at this; omega,
                hP.subset ((Subpillar.mem_cubes_iff P d).mpr
                  ⟨hlo.1, hlo.2.1, hlo.2.2.1, by omega⟩)⟩⟩
          · simp at hlo
        · exact ⟨by simp [c₂, hd]; omega, Or.inr ⟨by simp [c₂, c₁]; omega, hc₂C⟩⟩
    have hC₁_erase_hd_conn : IsConnected (C₁.erase hd) := by
      rw [hC₁_erase_hd_eq]
      refine isConnected_union hRlo_conn (isConnected_singleton c₂) (Or.inr ?_)
      refine setsAdj_iff.mpr ⟨t₂, Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨ht₂C, Finset.disjoint_right.mp (sideAdj_disjoint hP'adj)
          P'.bottom_mem_cubes⟩)), c₂, Finset.mem_singleton_self _, ?_⟩
      rw [gridAdj_iff]; dsimp [t₂, c₂]; rw [abs_sub_comm P'.x P.x, abs_sub_comm P'.y P.y]
      simpa using hside'
    have hcyc_unlock : IsFourCycle hd hd' t₂ c₂ := by
      rw [isFourCycle_iff]
      refine ⟨by simp [hd, t₂]; omega, by simp [hd', c₂]; omega, ?_, ?_, ?_, ?_⟩
      · rw [gridAdj_iff]; dsimp [hd, hd']; simpa using hside'
      · rw [gridAdj_iff]; dsimp [hd', t₂]; rw [hzt_eq]; ring_nf; norm_num
      · rw [gridAdj_iff]; dsimp [t₂, c₂]; rw [abs_sub_comm P'.x P.x, abs_sub_comm P'.y P.y]
        simpa using hside'
      · rw [gridAdj_iff]; dsimp [c₂, hd]; rw [hzt_eq]; ring_nf; norm_num
    have hmove_unlock : IsMove C₁ hd hd' :=
      isMove_iff.mpr ⟨Or.inl (isSlide_iff.mpr ⟨hhd_C₁, hhd'_notC₁, c₂, t₂, hcyc_unlock, hc₂C₁,
        ht₂C₁⟩), hC₁_erase_hd_conn⟩
    let C₂ := applyMove C₁ hd hd'
    have hC₂_erase_c₂_eq : C₂.erase c₂ = Rlo ∪ {hd'} := by
      ext d
      simp only [C₂, Finset.mem_erase, mem_applyMove, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hdc₂, rfl | ⟨hdhd, hdC₁⟩⟩
        · exact Or.inr rfl
        · left
          have hm : d ∈ C₁.erase hd := Finset.mem_erase.mpr ⟨hdhd, hdC₁⟩
          rw [hC₁_erase_hd_eq] at hm
          rcases Finset.mem_union.mp hm with h | h
          · exact h
          · exact (hdc₂ (Finset.mem_singleton.mp h)).elim
      · rintro (h | rfl)
        · have hm : d ∈ C₁.erase hd := by
            rw [hC₁_erase_hd_eq]; exact Finset.mem_union_left _ h
          obtain ⟨hdhd, hdC₁⟩ := Finset.mem_erase.mp hm
          have hdc₂ : d ≠ c₂ := by
            intro heq; subst heq
            rcases Finset.mem_union.mp h with h1 | hlo
            · rcases Finset.mem_union.mp h1 with h2 | h3
              · exact (Finset.mem_sdiff.mp h2).2 (by
                  rw [Subpillar.mem_cubes_iff]; dsimp only [c₂]; exact ⟨rfl, rfl, by omega,
                    hzb_le_zt⟩)
              · have := Finset.mem_singleton.mp h3; simp [c₂, t₁] at this; omega
            · split_ifs at hlo with hlt
              · rw [Subpillar.mem_cubes_iff] at hlo; dsimp [c₂] at hlo; omega
              · simp at hlo
          exact ⟨hdc₂, Or.inr ⟨hdhd, hdC₁⟩⟩
        · exact ⟨by simp [hd', c₂]; omega, Or.inl rfl⟩
    have hC₂_erase_c₂_conn : IsConnected (C₂.erase c₂) := by
      rw [hC₂_erase_c₂_eq]
      refine isConnected_union hRlo_conn (isConnected_singleton hd') (Or.inr ?_)
      refine setsAdj_iff.mpr ⟨t₂, Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨ht₂C, Finset.disjoint_right.mp (sideAdj_disjoint hP'adj)
          P'.bottom_mem_cubes⟩)), hd', Finset.mem_singleton_self _, ?_⟩
      rw [gridAdj_iff]; dsimp [t₂, hd']; rw [hzt_eq]; ring_nf; norm_num
    have hc₂C₂ : c₂ ∈ C₂ := mem_applyMove.mpr (Or.inr ⟨by simp [c₂, hd]; omega, hc₂C₁⟩)
    have hc₁notC₂ : c₁ ∉ C₂ := by
      intro hm; rcases mem_applyMove.mp hm with h | ⟨_, hC₁⟩
      · simp only [Prod.mk.injEq, c₁, hd'] at h; omega
      · rcases mem_applyMove.mp hC₁ with h | ⟨h, _⟩
        · have h1 := congrArg Prod.fst h; have h2 := congrArg (fun p : Coord ↦ p.2.1) h
          dsimp [c₁, t₁] at h1 h2; simp [h1, h2] at hside'
        · exact h rfl
    have ht₂C₂ : t₂ ∈ C₂ := mem_applyMove.mpr (Or.inr ⟨by simp [t₂, hd]; omega, ht₂C₁⟩)
    have ht₁C₂ : t₁ ∈ C₂ := mem_applyMove.mpr (Or.inr ⟨by simp [t₁, hd]; omega, ht₁C₁⟩)
    have hcyc₃ : IsFourCycle c₂ c₁ t₁ t₂ := by
      rw [isFourCycle_iff]
      refine ⟨by simp [c₂, t₁]; omega, by simp [c₁, t₂], ?_, ?_, ?_, ?_⟩
      · rw [gridAdj_iff]; dsimp [c₂, c₁]; ring_nf; norm_num
      · rw [gridAdj_iff]; dsimp [c₁, t₁]; simpa using hside'
      · rw [gridAdj_iff]; dsimp [t₁, t₂]; ring_nf; norm_num
      · rw [gridAdj_iff]; dsimp [t₂, c₂]; rw [abs_sub_comm P'.x P.x, abs_sub_comm P'.y P.y]
        simpa using hside'
    have hmove₃ : IsMove C₂ c₂ c₁ :=
      isMove_iff.mpr ⟨Or.inl (isSlide_iff.mpr ⟨hc₂C₂, hc₁notC₂, t₂, t₁, hcyc₃, ht₂C₂, ht₁C₂⟩),
        hC₂_erase_c₂_conn⟩
    let C₃ := applyMove C₂ c₂ c₁
    have hC₃_eq : C₃ = applyMove (applyMove C c₂ t₁) hd hd' := by
      ext d
      simp only [C₃, C₂, C₁, mem_applyMove]
      by_cases hd1 : d = c₁
      · subst hd1
        have h12 : c₁ ≠ c₂ := by simp [c₁, c₂]
        have h1t : c₁ ≠ t₁ := by
          intro h; have := congrArg Prod.fst h; have := congrArg (fun p : Coord ↦ p.2.1) h
          dsimp [c₁, t₁] at *; simp_all
        have h1h : c₁ ≠ hd := by simp [c₁, hd]; omega
        have h1h' : c₁ ≠ hd' := by simp [c₁, hd']; omega
        simp [h12, h1t, h1h, h1h', hc₁C]
      · by_cases hd2 : d = c₂
        · subst hd2
          have h2t : c₂ ≠ t₁ := by simp [c₂, t₁]; omega
          have h2h : c₂ ≠ hd := by simp [c₂, hd]; omega
          have h2h' : c₂ ≠ hd' := by simp [c₂, hd']; omega
          simp [hd1, h2t, h2h, h2h']
        · by_cases hdt : d = t₁
          · subst hdt
            have hth : t₁ ≠ hd := by simp [t₁, hd]; omega
            have hth' : t₁ ≠ hd' := by simp [t₁, hd']; omega
            simp [hd1, hd2, hth, hth']
          · by_cases hdh : d = hd
            · subst hdh
              have hhh' : hd ≠ hd' := by
                intro h; have := congrArg Prod.fst h; have := congrArg (fun p : Coord ↦ p.2.1) h
                dsimp [hd, hd'] at *; simp_all
              simp [hd1, hd2, hdt, hhh']
            · by_cases hdh' : d = hd'
              · subst hdh'; simp [hd1, hd2, hdt, hdh]
              · simp [hd1, hd2, hdt, hdh, hdh']
    have hnn₃ : IsNonneg C₃ := by
      rw [hC₃_eq, isNonneg_iff]; intro d hd0
      rcases mem_applyMove.mp hd0 with rfl | ⟨_, hd'0⟩
      · have hP'nn := hnn.mem ht₂C; have hPnn := hnn.mem (hP.subset P.top_mem_cubes)
        dsimp only [hd', t₂] at *; omega
      · rcases mem_applyMove.mp hd'0 with rfl | ⟨_, hdC⟩
        · exact hC₁_nn.mem ht₁C₁
        · exact hnn.mem hdC
    have hhd_mid : hd ∈ applyMove C c₂ t₁ :=
      mem_applyMove.mpr (Or.inr ⟨by simp [hd, c₂]; omega, hP.subset P.top_mem_cubes⟩)
    have hhd'_not_mid : hd' ∉ applyMove C c₂ t₁ := by
      intro hm; rcases mem_applyMove.mp hm with h | ⟨_, hC⟩
      · simp only [Prod.mk.injEq, hd', t₁] at h; omega
      · exact hhd'_notC hC
    have hZ₃ : coordSumZ C₃ = coordSumZ C - 1 := by
      rw [hC₃_eq]
      have hd1 := coordSumZ_applyMove hc₂C ht₁notC
      have hd2 := coordSumZ_applyMove hhd_mid hhd'_not_mid
      have hc₂z : c₂.2.2 = P'.zb := rfl
      have ht₁z : t₁.2.2 = P'.zb - 1 := rfl
      have hhdz : hd.2.2 = P.zt := rfl
      have hhd'z : hd'.2.2 = P.zt := rfl
      omega
    have hrpot₃ : repairedConfigPotential C₃ < repairedConfigPotential C := by
      rw [hC₃_eq]
      have hd1 := repairedConfigPotential_applyMove hc₂C ht₁notC
      have hd2 := repairedConfigPotential_applyMove hhd_mid hhd'_not_mid
      have hlt : repairedCubePotential hd' + repairedCubePotential t₁ <
          repairedCubePotential hd + repairedCubePotential c₂ :=
        repairedCubePotential_unlock_plus_drop_z hPnn_c₂.1 hPnn_c₂.2.1
          (by have := (hnn.mem hc₁C).2.2; dsimp [c₁] at this; omega)
          (by omega : P'.zb + 1 ≤ P.zt) hside
      omega
    exact ⟨3, C₃, le_rfl, IsMoveSeq.cons hmove₁ (IsMoveSeq.cons hmove_unlock hmove₃.toSeq),
      hnn₃, hZ₃, hrpot₃⟩

/-- Helper shared by operations (c) and (d): if `P` is a non-cut pillar with a side-adjacent pillar
`P'` covering `P.zb` (`P'.zb ≤ P.zb`), operation (a) does not apply, and removing the bottom cube
`b = (P.x, P.y, P.zb)` disconnects `C`, then `P` has height 2 (`P.zt = P.zb + 1`) and sliding the
head `(P.x, P.y, P.zt)` to `(P'.x, P'.y, P.zt)` unlocks `b`. -/
private theorem unlock_head_for_bottom {C : Finset Coord}
    {P P' : Subpillar} (hP : IsSubpillar C P) (hPnc : IsNonCutSet C P.cubes)
    (hnotA : ¬ AppliesA C P) (hP'adj : IsSideAdjSubpillar C P P') (hP'zb : P'.zb ≤ P.zb)
    (hcut : ¬ IsConnected (C.erase (P.x, P.y, P.zb))) :
    P.zt = P.zb + 1 ∧
      (P'.x, P'.y, P.zt) ∉ C ∧
      IsMove C (P.x, P.y, P.zt) (P'.x, P'.y, P.zt) ∧
      IsConnected ((applyMove C (P.x, P.y, P.zt) (P'.x, P'.y, P.zt)).erase (P.x, P.y, P.zb)) := by
  obtain ⟨hP'p, hside, hov⟩ := isSideAdjPillar_iff_overlap.mp hP'adj
  have hP'le := P'.hle
  have hside' := (isSide_iff _ _ _ _).mp hside
  let b : Coord := (P.x, P.y, P.zb)
  let s : Coord := (P'.x, P'.y, P.zb)
  have hbC : b ∈ C := hP.subset P.bottom_mem_cubes
  have hsP' : s ∈ P'.cubes := by
    rw [Subpillar.mem_cubes_iff]; dsimp only [s]; exact ⟨rfl, rfl, hP'zb, by omega⟩
  have hsC : s ∈ C := hP'p.subset hsP'
  have hs_sdiff : s ∈ C \ P.cubes :=
    Finset.mem_sdiff.mpr ⟨hsC, Finset.disjoint_right.mp (sideAdj_disjoint hP'adj) hsP'⟩
  have hbase_conn : IsConnected (C \ P.cubes) := hPnc.connected_of_nonempty ⟨s, hs_sdiff⟩
  have hzb_lt : P.zb < P.zt := by
    by_contra hle
    have heq : P.zb = P.zt := by omega
    apply hcut
    have hset : C.erase b = C \ P.cubes := by
      ext d
      simp only [Finset.mem_erase, Finset.mem_sdiff, Subpillar.mem_cubes_iff]
      constructor
      · rintro ⟨hdb, hdC⟩
        refine ⟨hdC, fun hdP ↦ hdb ?_⟩
        rcases d with ⟨dx, dy, dz⟩; simp only [Prod.mk.injEq, b]; dsimp only at hdP; omega
      · rintro ⟨hdC, hdP⟩
        refine ⟨fun h ↦ hdP ?_, hdC⟩
        rw [h]; dsimp only [b]; exact ⟨rfl, rfl, le_rfl, P.hle⟩
    rw [hset]; exact hbase_conn
  have hhi_noadj : ¬ SetsAdj
      (Subpillar.mk P.x P.y (P.zb + 1) P.zt (by omega)).cubes (C \ P.cubes) := by
    intro hadj
    apply hcut
    have hset : C.erase b = (C \ P.cubes) ∪
        (Subpillar.mk P.x P.y (P.zb + 1) P.zt (by omega)).cubes := by
      ext d
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Subpillar.mem_cubes_iff]
      constructor
      · rintro ⟨hdb, hdC⟩
        by_cases hdP : d.1 = P.x ∧ d.2.1 = P.y ∧ P.zb ≤ d.2.2 ∧ d.2.2 ≤ P.zt
        · right
          have hdz : d.2.2 ≠ P.zb := fun hz ↦ hdb (by
            rcases d with ⟨dx, dy, dz⟩; simp only [Prod.mk.injEq, b]; exact ⟨hdP.1, hdP.2.1, hz⟩)
          exact ⟨hdP.1, hdP.2.1, by omega, hdP.2.2.2⟩
        · exact Or.inl ⟨hdC, hdP⟩
      · rintro (⟨hdC, hdP⟩ | hhi)
        · refine ⟨fun h ↦ hdP ?_, hdC⟩
          rw [h]; dsimp only [b]; exact ⟨rfl, rfl, le_rfl, P.hle⟩
        · refine ⟨fun h ↦ by
              have := congrArg (fun p : Coord ↦ p.2.2) h; dsimp [b] at this; omega,
            hP.subset ((Subpillar.mem_cubes_iff P d).mpr ⟨hhi.1, hhi.2.1, by omega, hhi.2.2.2⟩)⟩
    rw [hset]
    refine isConnected_union hbase_conn (isConnected_subpillar _) (Or.inr ?_)
    obtain ⟨u, hu, v, hv, huv⟩ := setsAdj_iff.mp hadj
    exact setsAdj_iff.mpr ⟨v, hv, u, hu, gridAdj_symm huv⟩
  obtain ⟨T, hTtop, _, _, _⟩ := exists_topmost_sideAdj_pillar hP'adj
  have hTzt_ge : P.zt - 1 ≤ T.zt := by
    by_contra hlt; exact hnotA (appliesA_iff.mpr ⟨T, hTtop, by omega⟩)
  have hTadj := (isTopmostAdjPillar_iff.mp hTtop).1
  obtain ⟨hTp, hTside, hTov⟩ := isSideAdjPillar_iff_overlap.mp hTadj
  have hTzt_le : T.zt ≤ P.zb := by
    by_contra hgt
    let z := min P.zt T.zt
    have hzT : (T.x, T.y, z) ∈ T.cubes := by
      rw [Subpillar.mem_cubes_iff]; dsimp only [z]; exact ⟨rfl, rfl, by omega, min_le_right _ _⟩
    have hz_sdiff : (T.x, T.y, z) ∈ C \ P.cubes :=
      Finset.mem_sdiff.mpr ⟨hTp.subset hzT, Finset.disjoint_right.mp (sideAdj_disjoint hTadj) hzT⟩
    have hz_hi : (P.x, P.y, z) ∈ (Subpillar.mk P.x P.y (P.zb + 1) P.zt (by omega)).cubes := by
      rw [Subpillar.mem_cubes_iff]; dsimp only [z]; exact ⟨rfl, rfl, by omega, min_le_left _ _⟩
    have hadj_z : gridAdj (P.x, P.y, z) (T.x, T.y, z) := by
      rw [gridAdj_iff]; rw [isSide_iff] at hTside; simpa using hTside
    exact hhi_noadj (setsAdj_iff.mpr ⟨_, hz_hi, _, hz_sdiff, hadj_z⟩)
  have hzt_eq : P.zt = P.zb + 1 := by omega
  let hd : Coord := (P.x, P.y, P.zt)
  let hd' : Coord := (P'.x, P'.y, P.zt)
  have hhd'_notC : hd' ∉ C := by
    intro hm
    have hhd'_notP : hd' ∉ P.cubes := by
      intro hp; rw [Subpillar.mem_cubes_iff] at hp; dsimp [hd'] at hp
      simp [hp.1, hp.2.1] at hside'
    have hhd_hi : hd ∈ (Subpillar.mk P.x P.y (P.zb + 1) P.zt (by omega)).cubes := by
      rw [Subpillar.mem_cubes_iff]; dsimp only [hd]; exact ⟨rfl, rfl, by omega, le_rfl⟩
    have hadj : gridAdj hd hd' := by rw [gridAdj_iff]; dsimp [hd, hd']; simpa using hside'
    exact hhi_noadj (setsAdj_iff.mpr ⟨hd, hhd_hi, hd', Finset.mem_sdiff.mpr ⟨hm, hhd'_notP⟩, hadj⟩)
  have herase_hd_eq : C.erase hd = (C \ P.cubes) ∪ {b} := by
    ext d
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
      Subpillar.mem_cubes_iff]
    constructor
    · rintro ⟨hdhd, hdC⟩
      by_cases hdP : d.1 = P.x ∧ d.2.1 = P.y ∧ P.zb ≤ d.2.2 ∧ d.2.2 ≤ P.zt
      · right
        have hdz : d.2.2 ≠ P.zt := fun hz ↦ hdhd (by
          rcases d with ⟨dx, dy, dz⟩; simp only [Prod.mk.injEq, hd]; exact ⟨hdP.1, hdP.2.1, hz⟩)
        rcases d with ⟨dx, dy, dz⟩; simp only [Prod.mk.injEq, b]; dsimp only at hdP hdz; omega
      · exact Or.inl ⟨hdC, hdP⟩
    · rintro (⟨hdC, hdP⟩ | rfl)
      · exact ⟨fun h ↦ hdP (by rw [h]; dsimp only [hd]; exact ⟨rfl, rfl, P.hle, le_rfl⟩), hdC⟩
      · exact ⟨by simp [b, hd]; omega, hbC⟩
  have herase_hd_conn : IsConnected (C.erase hd) := by
    rw [herase_hd_eq]
    refine isConnected_union hbase_conn (isConnected_singleton b) (Or.inr ?_)
    refine setsAdj_iff.mpr ⟨s, hs_sdiff, b, Finset.mem_singleton_self _, ?_⟩
    rw [gridAdj_iff]; dsimp [s, b]; rw [abs_sub_comm P'.x P.x, abs_sub_comm P'.y P.y]
    simpa using hside'
  have hcyc : IsFourCycle hd hd' s b := by
    rw [isFourCycle_iff]
    refine ⟨by simp [hd, s]; omega, by simp [hd', b]; omega, ?_, ?_, ?_, ?_⟩
    · rw [gridAdj_iff]; dsimp [hd, hd']; simpa using hside'
    · rw [gridAdj_iff]; dsimp [hd', s]; rw [hzt_eq]; ring_nf; norm_num
    · rw [gridAdj_iff]; dsimp [s, b]; rw [abs_sub_comm P'.x P.x, abs_sub_comm P'.y P.y]
      simpa using hside'
    · rw [gridAdj_iff]; dsimp [b, hd]; rw [hzt_eq]; ring_nf; norm_num
  have hmove : IsMove C hd hd' :=
    isMove_iff.mpr ⟨Or.inl (isSlide_iff.mpr ⟨hP.subset P.top_mem_cubes, hhd'_notC, b, s, hcyc,
      hbC, hsC⟩), herase_hd_conn⟩
  have herase_b_eq : (applyMove C hd hd').erase b = (C \ P.cubes) ∪ {hd'} := by
    ext d
    simp only [Finset.mem_erase, mem_applyMove, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_singleton, Subpillar.mem_cubes_iff]
    constructor
    · rintro ⟨hdb, rfl | ⟨hdhd, hdC⟩⟩
      · exact Or.inr rfl
      · left; refine ⟨hdC, fun hdP ↦ ?_⟩
        have hdz1 : d.2.2 ≠ P.zb := fun hz ↦ hdb (by
          rcases d with ⟨dx, dy, dz⟩; simp only [Prod.mk.injEq, b]; exact ⟨hdP.1, hdP.2.1, hz⟩)
        have hdz2 : d.2.2 ≠ P.zt := fun hz ↦ hdhd (by
          rcases d with ⟨dx, dy, dz⟩; simp only [Prod.mk.injEq, hd]; exact ⟨hdP.1, hdP.2.1, hz⟩)
        omega
    · rintro (⟨hdC, hdP⟩ | rfl)
      · exact ⟨fun h ↦ hdP (by rw [h]; dsimp only [b]; exact ⟨rfl, rfl, le_rfl, P.hle⟩),
          Or.inr ⟨fun h ↦ hdP (by rw [h]; dsimp only [hd]; exact ⟨rfl, rfl, P.hle, le_rfl⟩), hdC⟩⟩
      · exact ⟨by simp [hd', b]; omega, Or.inl rfl⟩
  have herase_b_conn : IsConnected ((applyMove C hd hd').erase b) := by
    rw [herase_b_eq]
    refine isConnected_union hbase_conn (isConnected_singleton hd') (Or.inr ?_)
    refine setsAdj_iff.mpr ⟨s, hs_sdiff, hd', Finset.mem_singleton_self _, ?_⟩
    rw [gridAdj_iff]; dsimp [s, hd']; rw [hzt_eq]; ring_nf; norm_num
  exact ⟨hzt_eq, hhd'_notC, hmove, herase_b_conn⟩

/-- Operation (c) (`enum:pillar_d`, `main.tex:280-282`), with unlocking when locked, yields a valid
move sequence of length `1` or `2` preserving nonnegativity and strictly decreasing `coordSumZ`
and `repairedConfigPotential` (provided operation (a) does not apply). -/
theorem operationC_move {C : Finset Coord} (hval : IsValidConfig C)
    {P : Subpillar} (hP : IsSubpillar C P) (hPnc : IsNonCutSet C P.cubes)
    (hnotA : ¬ AppliesA C P) (hC : AppliesC C P) :
    ∃ (m : ℕ) (C' : Finset Coord), m ≤ 2 ∧ IsMoveSeq m C C' ∧ IsNonneg C' ∧
      coordSumZ C' = coordSumZ C - 1 ∧
      repairedConfigPotential C' < repairedConfigPotential C := by
  obtain ⟨hbelow, P', hP'adj, hP'lt⟩ := appliesC_iff.mp hC
  obtain ⟨hP'p, hside, hov⟩ := isSideAdjPillar_iff_overlap.mp hP'adj
  have hP'le := P'.hle
  have hnn := hval.nonneg
  have hside' := (isSide_iff _ _ _ _).mp hside
  let b : Coord := (P.x, P.y, P.zb)
  let b' : Coord := (P.x, P.y, P.zb - 1)
  let s₁ : Coord := (P'.x, P'.y, P.zb)
  let s₂ : Coord := (P'.x, P'.y, P.zb - 1)
  have hbC : b ∈ C := hP.subset P.bottom_mem_cubes
  have hs₁C : s₁ ∈ C := hP'p.subset (by
    rw [Subpillar.mem_cubes_iff]; dsimp only [s₁]; exact ⟨rfl, rfl, by omega, by omega⟩)
  have hs₂C : s₂ ∈ C := hP'p.subset (by
    rw [Subpillar.mem_cubes_iff]; dsimp only [s₂]; exact ⟨rfl, rfl, by omega, by omega⟩)
  have hPnn := hnn.mem hbC
  have hP'nn := hnn.mem hs₂C
  have hzb_pos : 1 ≤ P.zb := by dsimp [s₂] at hP'nn; omega
  have hcyc : IsFourCycle b b' s₂ s₁ := by
    rw [isFourCycle_iff]
    refine ⟨by simp [b, s₂]; omega, by simp [b', s₁], ?_, ?_, ?_, ?_⟩
    · rw [gridAdj_iff]; dsimp [b, b']; ring_nf; norm_num
    · rw [gridAdj_iff]; dsimp [b', s₂]; simpa using hside'
    · rw [gridAdj_iff]; dsimp [s₂, s₁]; ring_nf; norm_num
    · rw [gridAdj_iff]; dsimp [s₁, b]; rw [abs_sub_comm P'.x P.x, abs_sub_comm P'.y P.y]
      simpa using hside'
  by_cases hconn : IsConnected (C.erase b)
  · have hm : IsMove C b b' :=
      isMove_iff.mpr ⟨Or.inl (isSlide_iff.mpr ⟨hbC, hbelow, s₁, s₂, hcyc, hs₁C, hs₂C⟩), hconn⟩
    have hnn' : IsNonneg (applyMove C b b') := by
      rw [isNonneg_iff]; intro d hd
      rcases mem_applyMove.mp hd with rfl | ⟨_, hdC⟩
      · dsimp only [b'] at *; dsimp only [b] at hPnn; omega
      · exact hnn.mem hdC
    have hZ : coordSumZ (applyMove C b b') = coordSumZ C - 1 := by
      have hd : coordSumZ (applyMove C b b') + b.2.2 = coordSumZ C + b'.2.2 :=
        coordSumZ_applyMove hbC hbelow
      have hbz : b.2.2 = P.zb := rfl; have hb'z : b'.2.2 = P.zb - 1 := rfl; omega
    have hrpot : repairedConfigPotential (applyMove C b b') < repairedConfigPotential C := by
      have hd : repairedConfigPotential (applyMove C b b') + repairedCubePotential b =
          repairedConfigPotential C + repairedCubePotential b' :=
        repairedConfigPotential_applyMove hbC hbelow
      have hlt : repairedCubePotential b' < repairedCubePotential b := by
        rw [repairedCubePotential_eq, repairedCubePotential_eq]
        have hle : cubeWeight b' ≤ cubeWeight b :=
          cubeWeight_mono (by dsimp [b']; omega) (by dsimp [b, b']; omega)
            (Or.inl (by dsimp [b, b']; omega))
        have hw := (cubeWeight_bounds b').1
        dsimp [b, b'] at hPnn ⊢; nlinarith
      omega
    exact ⟨1, applyMove C b b', by omega, hm.toSeq, hnn', hZ, hrpot⟩
  · obtain ⟨hzt_eq, hhd'_notC, hmove₁, herase_b_conn⟩ :=
      unlock_head_for_bottom hP hPnc hnotA hP'adj (by omega) hconn
    let hd : Coord := (P.x, P.y, P.zt)
    let hd' : Coord := (P'.x, P'.y, P.zt)
    let C₁ := applyMove C hd hd'
    have hbC₁ : b ∈ C₁ := mem_applyMove.mpr (Or.inr ⟨by simp [b, hd]; omega, hbC⟩)
    have hb'_notC₁ : b' ∉ C₁ := by
      intro hm; rcases mem_applyMove.mp hm with h | ⟨_, hC⟩
      · simp only [Prod.mk.injEq, b', hd'] at h; omega
      · exact hbelow hC
    have hs₁C₁ : s₁ ∈ C₁ := mem_applyMove.mpr (Or.inr ⟨by simp [s₁, hd]; omega, hs₁C⟩)
    have hs₂C₁ : s₂ ∈ C₁ := mem_applyMove.mpr (Or.inr ⟨by simp [s₂, hd]; omega, hs₂C⟩)
    have hmove₂ : IsMove C₁ b b' :=
      isMove_iff.mpr ⟨Or.inl (isSlide_iff.mpr ⟨hbC₁, hb'_notC₁, s₁, s₂, hcyc, hs₁C₁, hs₂C₁⟩),
        herase_b_conn⟩
    let C₂ := applyMove C₁ b b'
    have hnn₂ : IsNonneg C₂ := by
      rw [isNonneg_iff]; intro d hd0
      rcases mem_applyMove.mp hd0 with rfl | ⟨_, hd1⟩
      · dsimp only [b'] at *; dsimp only [b] at hPnn; omega
      · rcases mem_applyMove.mp hd1 with rfl | ⟨_, hdC⟩
        · dsimp only [hd', s₂] at hP'nn ⊢; dsimp only [b] at hPnn; omega
        · exact hnn.mem hdC
    have hZ₂ : coordSumZ C₂ = coordSumZ C - 1 := by
      have hd1 := coordSumZ_applyMove (hP.subset P.top_mem_cubes) hhd'_notC
      have hd2 := coordSumZ_applyMove hbC₁ hb'_notC₁
      have hhdz : hd.2.2 = P.zt := rfl; have hhd'z : hd'.2.2 = P.zt := rfl
      have hbz : b.2.2 = P.zb := rfl; have hb'z : b'.2.2 = P.zb - 1 := rfl
      change coordSumZ C₂ + b.2.2 = coordSumZ C₁ + b'.2.2 at hd2
      change coordSumZ C₁ + hd.2.2 = coordSumZ C + hd'.2.2 at hd1
      omega
    have hrpot₂ : repairedConfigPotential C₂ < repairedConfigPotential C := by
      have hd1 := repairedConfigPotential_applyMove (hP.subset P.top_mem_cubes) hhd'_notC
      have hd2 := repairedConfigPotential_applyMove hbC₁ hb'_notC₁
      change repairedConfigPotential C₂ + repairedCubePotential b =
        repairedConfigPotential C₁ + repairedCubePotential b' at hd2
      change repairedConfigPotential C₁ + repairedCubePotential hd =
        repairedConfigPotential C + repairedCubePotential hd' at hd1
      have hxy : P'.x + 3 * P'.y ≤ P.x + 3 * P.y + 3 := by
        by_cases hx0 : P.x = P'.x
        · have h1 : |P.y - P'.y| = 1 := by simpa [hx0] using hside'
          have := (abs_le.mp (le_of_eq h1)).1; omega
        · have hx1 : 1 ≤ |P.x - P'.x| := by
            have := abs_pos.mpr (sub_ne_zero.mpr hx0); omega
          have hy0 : |P.y - P'.y| = 0 := by have := abs_nonneg (P.y - P'.y); omega
          have hyeq : P.y = P'.y := by linarith [abs_eq_zero.mp hy0]
          have h1 : |P.x - P'.x| ≤ 1 := by omega
          have := (abs_le.mp h1).1; omega
      have hlt : repairedCubePotential hd' + repairedCubePotential b' <
          repairedCubePotential hd + repairedCubePotential b := by
        rw [repairedCubePotential_eq, repairedCubePotential_eq, repairedCubePotential_eq,
          repairedCubePotential_eq]
        have hw1 : cubeWeight hd' = 5 := cubeWeight_of_one_lt_z (by dsimp [hd']; omega)
        have hw2 : cubeWeight hd = 5 := cubeWeight_of_one_lt_z (by dsimp [hd]; omega)
        have hw3 : cubeWeight b' ≤ cubeWeight b :=
          cubeWeight_mono (by dsimp [b']; omega) (by dsimp [b, b']; omega)
            (Or.inl (by dsimp [b, b']; omega))
        have hw4 : 4 ≤ cubeWeight b := by
          by_cases hz1 : P.zb = 1
          · rw [cubeWeight_of_z_eq_one (by dsimp [b]; exact hz1)]
          · rw [cubeWeight_of_one_lt_z (by dsimp [b]; omega)]; omega
        rw [hw1, hw2]
        dsimp [hd, hd', b, b'] at hPnn ⊢
        nlinarith
      omega
    exact ⟨2, C₂, le_rfl, IsMoveSeq.cons hmove₁ hmove₂.toSeq, hnn₂, hZ₂, hrpot₂⟩

/-- Operation (d) (`enum:pillar_e`, `main.tex:287-289`), with unlocking when locked, yields a valid
move sequence of length `1` or `2` preserving nonnegativity and strictly decreasing `coordSumZ`
and `repairedConfigPotential` (provided operation (a) does not apply). -/
theorem operationD_move {C : Finset Coord} (hval : IsValidConfig C)
    {P : Subpillar} (hP : IsSubpillar C P) (hPnc : IsNonCutSet C P.cubes)
    (hnotA : ¬ AppliesA C P) (hD : AppliesD C P) :
    ∃ (m : ℕ) (C' : Finset Coord), m ≤ 2 ∧ IsMoveSeq m C C' ∧ IsNonneg C' ∧
      coordSumZ C' = coordSumZ C - 1 ∧
      repairedConfigPotential C' < repairedConfigPotential C := by
  obtain ⟨hbelow, P', hP'bot, hzb_eq, hzb_pos⟩ := appliesD_iff.mp hD
  have hP'adj := (isBottommostAdjPillar_iff.mp hP'bot).1
  obtain ⟨hP'p, hside, hov⟩ := isSideAdjPillar_iff_overlap.mp hP'adj
  have hnn := hval.nonneg
  have hside' := (isSide_iff _ _ _ _).mp hside
  let b : Coord := (P.x, P.y, P.zb)
  let b' : Coord := (P'.x, P'.y, P.zb - 1)
  let s : Coord := (P'.x, P'.y, P.zb)
  let e : Coord := (P.x, P.y, P.zb - 1)
  have hbC : b ∈ C := hP.subset P.bottom_mem_cubes
  have hsC : s ∈ C := by
    have := hP'p.subset P'.bottom_mem_cubes; rwa [← hzb_eq] at this
  have hb'_notC : b' ∉ C := by
    have := hP'p.notMem_below; rwa [← hzb_eq] at this
  have hPnn := hnn.mem hbC
  have hP'nn := hnn.mem hsC
  have hcyc : IsFourCycle b s b' e := by
    rw [isFourCycle_iff]
    refine ⟨by simp [b, b']; omega, by simp [s, e]; omega, ?_, ?_, ?_, ?_⟩
    · rw [gridAdj_iff]; dsimp [b, s]; simpa using hside'
    · rw [gridAdj_iff]; dsimp [s, b']; ring_nf; norm_num
    · rw [gridAdj_iff]; dsimp [b', e]; rw [abs_sub_comm P'.x P.x, abs_sub_comm P'.y P.y]
      simpa using hside'
    · rw [gridAdj_iff]; dsimp [e, b]; ring_nf; norm_num
  by_cases hconn : IsConnected (C.erase b)
  · have hm : IsMove C b b' :=
      isMove_iff.mpr ⟨Or.inr (isConvexTransition_iff.mpr ⟨hbC, hb'_notC, s, e, hcyc, hsC, hbelow⟩),
        hconn⟩
    have hnn' : IsNonneg (applyMove C b b') := by
      rw [isNonneg_iff]; intro d hd
      rcases mem_applyMove.mp hd with rfl | ⟨_, hdC⟩
      · dsimp only [b', s] at hP'nn ⊢; omega
      · exact hnn.mem hdC
    have hZ : coordSumZ (applyMove C b b') = coordSumZ C - 1 := by
      have hd := coordSumZ_applyMove hbC hb'_notC
      have hbz : b.2.2 = P.zb := rfl; have hb'z : b'.2.2 = P.zb - 1 := rfl; omega
    have hrpot : repairedConfigPotential (applyMove C b b') < repairedConfigPotential C := by
      have hd := repairedConfigPotential_applyMove hbC hb'_notC
      have hlt : repairedCubePotential b' + 6 ≤ repairedCubePotential b :=
        repairedCubePotential_drop_z_side hPnn.1 hPnn.2.1 (by omega : 1 ≤ P.zb) hside
      omega
    exact ⟨1, applyMove C b b', by omega, hm.toSeq, hnn', hZ, hrpot⟩
  · obtain ⟨hzt_eq, hhd'_notC, hmove₁, herase_b_conn⟩ :=
      unlock_head_for_bottom hP hPnc hnotA hP'adj (by omega) hconn
    let hd : Coord := (P.x, P.y, P.zt)
    let hd' : Coord := (P'.x, P'.y, P.zt)
    let C₁ := applyMove C hd hd'
    have hbC₁ : b ∈ C₁ := mem_applyMove.mpr (Or.inr ⟨by simp [b, hd]; omega, hbC⟩)
    have hb'_notC₁ : b' ∉ C₁ := by
      intro hm; rcases mem_applyMove.mp hm with h | ⟨_, hC⟩
      · simp only [Prod.mk.injEq, b', hd'] at h; omega
      · exact hb'_notC hC
    have hsC₁ : s ∈ C₁ := mem_applyMove.mpr (Or.inr ⟨by simp [s, hd]; omega, hsC⟩)
    have he_notC₁ : e ∉ C₁ := by
      intro hm; rcases mem_applyMove.mp hm with h | ⟨_, hC⟩
      · simp only [Prod.mk.injEq, e, hd'] at h; omega
      · exact hbelow hC
    have hmove₂ : IsMove C₁ b b' :=
      isMove_iff.mpr ⟨Or.inr (isConvexTransition_iff.mpr ⟨hbC₁, hb'_notC₁, s, e, hcyc, hsC₁,
        he_notC₁⟩), herase_b_conn⟩
    let C₂ := applyMove C₁ b b'
    have hnn₂ : IsNonneg C₂ := by
      rw [isNonneg_iff]; intro d hd0
      rcases mem_applyMove.mp hd0 with rfl | ⟨_, hd1⟩
      · dsimp only [b', s] at hP'nn ⊢; omega
      · rcases mem_applyMove.mp hd1 with rfl | ⟨_, hdC⟩
        · dsimp only [hd', s] at hP'nn ⊢; omega
        · exact hnn.mem hdC
    have hZ₂ : coordSumZ C₂ = coordSumZ C - 1 := by
      have hd1 := coordSumZ_applyMove (hP.subset P.top_mem_cubes) hhd'_notC
      have hd2 := coordSumZ_applyMove hbC₁ hb'_notC₁
      have hhdz : hd.2.2 = P.zt := rfl; have hhd'z : hd'.2.2 = P.zt := rfl
      have hbz : b.2.2 = P.zb := rfl; have hb'z : b'.2.2 = P.zb - 1 := rfl
      change coordSumZ C₂ + b.2.2 = coordSumZ C₁ + b'.2.2 at hd2
      change coordSumZ C₁ + hd.2.2 = coordSumZ C + hd'.2.2 at hd1
      omega
    have hrpot₂ : repairedConfigPotential C₂ < repairedConfigPotential C := by
      have hd1 := repairedConfigPotential_applyMove (hP.subset P.top_mem_cubes) hhd'_notC
      have hd2 := repairedConfigPotential_applyMove hbC₁ hb'_notC₁
      change repairedConfigPotential C₂ + repairedCubePotential b =
        repairedConfigPotential C₁ + repairedCubePotential b' at hd2
      change repairedConfigPotential C₁ + repairedCubePotential hd =
        repairedConfigPotential C + repairedCubePotential hd' at hd1
      have hlt : repairedCubePotential hd' + repairedCubePotential b' <
          repairedCubePotential hd + repairedCubePotential b :=
        repairedCubePotential_unlock_plus_drop_z hPnn.1 hPnn.2.1 (by omega : 1 ≤ P.zb)
          (by omega : P.zb + 1 ≤ P.zt) hside
      omega
    exact ⟨2, C₂, le_rfl, IsMoveSeq.cons hmove₁ hmove₂.toSeq, hnn₂, hZ₂, hrpot₂⟩

end

end Papers.arxiv_2312_15096
