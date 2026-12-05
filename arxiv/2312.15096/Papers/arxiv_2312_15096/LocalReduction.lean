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

public import Papers.arxiv_2312_15096.GraphHelpers

import Mathlib.Tactic

/-!
# Local Z-Reduction Structural Lemmas (Lemmas 1–3 and Corollary 4)

Formalization of Lemmas 1–3, Corollary 4, and the structural consequences of having no operations
of types (a)–(f) (`main.tex:295-381`, `422`), together with cube-potential monotonicity lemmas.

## Main results

* `lemma_moves_a_d`: Lemma 1 (`lem:moves-a-d`, `main.tex:295-297`).
* `lemma_no_higher_adj_pillar`: Lemma 2 (unlabeled, `main.tex:344-346`).
* `nonCut_pillar_adj_start_zero`: summary of (a)–(e) (`main.tex:356`).
* `lemma_single_pillar_component`: Lemma 3 (`lem:single_pillar_component`, `main.tex:366-368`).
* `corollary_at_most_one_single_pillar_component`: Corollary 4 (`main.tex:379-381`).
* `all_nonCut_pillars_start_zero`: every non-cut pillar starts at `z = 0` when (a)–(f) fail.
-/

namespace Papers.arxiv_2312_15096

public section

/-! ### Helper lemmas on side-adjacent pillars -/

/-- If `P` has a side-adjacent pillar `P'`, then there exists a topmost side-adjacent pillar on
side `(P'.x, P'.y)`. -/
theorem exists_topmost_sideAdj_pillar {C : Finset Coord} {P P' : Subpillar}
    (hadj : IsSideAdjSubpillar C P P') :
    ∃ T : Subpillar, IsTopmostAdjSubpillar C P T ∧ T.x = P'.x ∧ T.y = P'.y ∧ P'.zt ≤ T.zt := by
  classical
  let S : Finset { Q : Subpillar // IsMaxSubpillar C Q } :=
    Finset.univ.filter fun Q ↦ Q.1.x = P'.x ∧ Q.1.y = P'.y ∧ IsSideAdjSubpillar C P Q.1
  have hmem :
      (⟨P', (isSideAdjPillar_iff.mp hadj).1⟩ : { Q : Subpillar // IsMaxSubpillar C Q }) ∈ S := by
    simp [S, hadj]
  obtain ⟨⟨T, hT⟩, hTS, hTmax⟩ := Finset.exists_max_image S (fun Q ↦ Q.1.zt) ⟨_, hmem⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hTS
  refine ⟨T, isTopmostAdjPillar_iff.mpr ⟨hTS.2.2, fun Q hQ hQx hQy ↦ ?_⟩, hTS.1, hTS.2.1, ?_⟩
  · have hQS :
        (⟨Q, (isSideAdjPillar_iff.mp hQ).1⟩ : { Q : Subpillar // IsMaxSubpillar C Q }) ∈ S := by
      simp [S, hQx, hQy, hTS.1, hTS.2.1, hQ]
    exact hTmax _ hQS
  · exact hTmax _ hmem

/-- If `P` has a side-adjacent pillar `P'`, then there exists a bottommost side-adjacent pillar on
side `(P'.x, P'.y)`. -/
theorem exists_bottommost_sideAdj_pillar {C : Finset Coord} {P P' : Subpillar}
    (hadj : IsSideAdjSubpillar C P P') :
    ∃ B : Subpillar, IsBottommostAdjSubpillar C P B ∧ B.x = P'.x ∧ B.y = P'.y ∧ B.zb ≤ P'.zb := by
  classical
  let S : Finset { Q : Subpillar // IsMaxSubpillar C Q } :=
    Finset.univ.filter fun Q ↦ Q.1.x = P'.x ∧ Q.1.y = P'.y ∧ IsSideAdjSubpillar C P Q.1
  have hmem :
      (⟨P', (isSideAdjPillar_iff.mp hadj).1⟩ : { Q : Subpillar // IsMaxSubpillar C Q }) ∈ S := by
    simp [S, hadj]
  obtain ⟨⟨B, hB⟩, hBS, hBmin⟩ := Finset.exists_min_image S (fun Q ↦ Q.1.zb) ⟨_, hmem⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hBS
  refine ⟨B, isBottommostAdjPillar_iff.mpr ⟨hBS.2.2, fun Q hQ hQx hQy ↦ ?_⟩, hBS.1, hBS.2.1, ?_⟩
  · have hQS :
        (⟨Q, (isSideAdjPillar_iff.mp hQ).1⟩ : { Q : Subpillar // IsMaxSubpillar C Q }) ∈ S := by
      simp [S, hQx, hQy, hBS.1, hBS.2.1, hQ]
    exact hBmin _ hQS
  · exact hBmin _ hmem

/-- Two distinct pillars on the same `(x, y)` column are separated by at least one empty cell. -/
theorem pillar_same_column_gap {C : Finset Coord} {P₁ P₂ : Subpillar}
    (h₁ : IsMaxSubpillar C P₁) (h₂ : IsMaxSubpillar C P₂) (hx : P₁.x = P₂.x) (hy : P₁.y = P₂.y)
    (hne : P₁ ≠ P₂) :
    P₁.zt + 2 ≤ P₂.zb ∨ P₂.zt + 2 ≤ P₁.zb := by
  have h₁le := P₁.hle
  have h₂le := P₂.hle
  have hdisj : Disjoint P₁.cubes P₂.cubes :=
    Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ hne (IsMaxSubpillar.eq_of_mem_inter h₁ h₂ hc₁ hc₂)
  by_cases hlt : P₁.zt < P₂.zb
  · left
    by_contra h
    have heq : P₁.zt + 1 = P₂.zb := by omega
    have hmem : (P₁.x, P₁.y, P₁.zt + 1) ∈ C := by
      have : (P₁.x, P₁.y, P₁.zt + 1) = (P₂.x, P₂.y, P₂.zb) := by
        simp only [Prod.mk.injEq]; exact ⟨hx, hy, heq⟩
      exact this ▸ h₂.subset P₂.bottom_mem_cubes
    exact h₁.notMem_above hmem
  · right
    have h2 : P₂.zt < P₁.zb := by
      by_contra hle
      let z := max P₁.zb P₂.zb
      have hz₁ : (P₁.x, P₁.y, z) ∈ P₁.cubes := by
        rw [Subpillar.mem_cubes_iff]; dsimp only [z]
        exact ⟨rfl, rfl, le_max_left _ _, by omega⟩
      have hz₂ : (P₁.x, P₁.y, z) ∈ P₂.cubes := by
        rw [Subpillar.mem_cubes_iff]; dsimp only [z]
        exact ⟨hx, hy, le_max_right _ _, by omega⟩
      exact Finset.disjoint_left.mp hdisj hz₁ hz₂
    by_contra h
    have heq : P₂.zt + 1 = P₁.zb := by omega
    have hmem : (P₂.x, P₂.y, P₂.zt + 1) ∈ C := by
      have : (P₂.x, P₂.y, P₂.zt + 1) = (P₁.x, P₁.y, P₁.zb) := by
        simp only [Prod.mk.injEq]; exact ⟨hx.symm, hy.symm, heq⟩
      exact this ▸ h₁.subset P₁.bottom_mem_cubes
    exact h₂.notMem_above hmem

/-- A side-adjacent pillar `P'` of a subpillar `P` is disjoint from `P`. -/
theorem sideAdj_disjoint {C : Finset Coord} {P P' : Subpillar}
    (hadj : IsSideAdjSubpillar C P P') : Disjoint P.cubes P'.cubes := by
  have hside := (isSideAdjPillar_iff.mp hadj).2.1
  rw [isSide_iff] at hside
  refine Finset.disjoint_left.mpr fun c hcP hcP' ↦ ?_
  rw [Subpillar.mem_cubes_iff] at hcP hcP'
  have hx : P.x = P'.x := hcP.1.symm.trans hcP'.1
  have hy : P.y = P'.y := hcP.2.1.symm.trans hcP'.2.1
  simp [hx, hy] at hside

/-- Core uniqueness helper shared by Lemma 1 and Lemma 2: if a non-cut subpillar `P` has no cube
directly beneath it and neither (b) nor (c) applies, then `P` has at most one side-adjacent pillar
on each side. -/
private theorem unique_sideAdj_of_not_B_C {C : Finset Coord} {P : Subpillar}
    (hPsub : IsSubpillar C P) (hPnc : IsNonCutSet C P.cubes)
    (hbelow : (P.x, P.y, P.zb - 1) ∉ C)
    (hnotB : ¬ AppliesB C P) (hnotC : ¬ AppliesC C P)
    {P₁ P₂ : Subpillar} (h₁ : IsSideAdjSubpillar C P P₁) (h₂ : IsSideAdjSubpillar C P P₂)
    (hx : P₁.x = P₂.x) (hy : P₁.y = P₂.y) : P₁ = P₂ := by
  have hge₁ : P.zb ≤ P₁.zb := by
    by_contra hlt
    exact hnotC (appliesC_iff.mpr ⟨hbelow, P₁, h₁, by omega⟩)
  have hge₂ : P.zb ≤ P₂.zb := by
    by_contra hlt
    exact hnotC (appliesC_iff.mpr ⟨hbelow, P₂, h₂, by omega⟩)
  by_contra hne
  have hgap := pillar_same_column_gap (isSideAdjPillar_iff.mp h₁).1
    (isSideAdjPillar_iff.mp h₂).1 hx hy hne
  have hcase : ∀ (A B : Subpillar),
      IsSideAdjSubpillar C P A → IsSideAdjSubpillar C P B →
      P.zb ≤ A.zb → A.zt + 2 ≤ B.zb → False := by
    intro A B hA hB hAzb hAB
    obtain ⟨hAp, hAside, hAov⟩ := isSideAdjPillar_iff_overlap.mp hA
    obtain ⟨hBp, hBside, hBov⟩ := isSideAdjPillar_iff_overlap.mp hB
    have hAle := A.hle
    have hBle := B.hle
    have hzb_lt : P.zb < B.zb := by omega
    have hzt_ge : B.zb ≤ P.zt := by omega
    have hne_sdiff : (C \ P.cubes).Nonempty := by
      refine ⟨(B.x, B.y, B.zb), Finset.mem_sdiff.mpr ⟨hBp.subset B.bottom_mem_cubes,
        Finset.disjoint_right.mp (sideAdj_disjoint hB) B.bottom_mem_cubes⟩⟩
    have hnc_cube : IsNonCutCube C (P.x, P.y, B.zb - 1) := by
      rw [isNonCutCube_iff]
      right
      refine isConnected_erase_of_nonCut_subpillar hPsub hPnc hne_sdiff
        (z := B.zb - 1) (by omega) (by omega) ?_ ?_
      · intro _
        rw [setsAdj_iff]
        refine ⟨(P.x, P.y, A.zb), ?_, (A.x, A.y, A.zb), ?_, ?_⟩
        · rw [Subpillar.mem_cubes_iff]; dsimp only; exact ⟨rfl, rfl, hAzb, by omega⟩
        · exact Finset.mem_sdiff.mpr ⟨hAp.subset A.bottom_mem_cubes,
            Finset.disjoint_right.mp (sideAdj_disjoint hA) A.bottom_mem_cubes⟩
        · rw [gridAdj_iff]; rw [isSide_iff] at hAside; simpa using hAside
      · intro _
        rw [setsAdj_iff]
        refine ⟨(P.x, P.y, B.zb), ?_, (B.x, B.y, B.zb), ?_, ?_⟩
        · rw [Subpillar.mem_cubes_iff]; dsimp only; exact ⟨rfl, rfl, by omega, hzt_ge⟩
        · exact Finset.mem_sdiff.mpr ⟨hBp.subset B.bottom_mem_cubes,
            Finset.disjoint_right.mp (sideAdj_disjoint hB) B.bottom_mem_cubes⟩
        · rw [gridAdj_iff]; rw [isSide_iff] at hBside; simpa using hBside
    exact hnotB (appliesB_iff.mpr ⟨B, hB, hzb_lt, hnc_cube⟩)
  rcases hgap with h12 | h21
  · exact hcase P₁ P₂ h₁ h₂ hge₁ h12
  · exact hcase P₂ P₁ h₂ h₁ hge₂ h21

/-! ### Lemma 1 (`lem:moves-a-d`, `main.tex:295-297`) -/

/-- **Lemma 1** (`lem:moves-a-d`, `main.tex:295-297`): Let $P = \langle x, y, z_b .. z_t \rangle$
be a non-cut pillar of a nonnegative configuration $\C$. If operations (a)–(d) do not apply to
$P$, then on each side $P$ has at most one adjacent pillar $P'$, and for every adjacent pillar
$P' = \langle x', y', z'_b .. z'_t \rangle$, we have $z_t \le z'_t + 1$ and either
$z_b < z'_b$ or $z_b = z'_b = 0$. -/
theorem lemma_moves_a_d {C : Finset Coord} (hnn : IsNonneg C)
    {P : Subpillar} (hP : IsMaxSubpillar C P) (hPnc : IsNonCutSet C P.cubes)
    (hno : NoLocalAtoD C P) :
    (∀ P₁ P₂ : Subpillar, IsSideAdjSubpillar C P P₁ → IsSideAdjSubpillar C P P₂ →
      P₁.x = P₂.x → P₁.y = P₂.y → P₁ = P₂) ∧
    (∀ P' : Subpillar, IsSideAdjSubpillar C P P' →
      P.zt ≤ P'.zt + 1 ∧ (P.zb < P'.zb ∨ (P.zb = 0 ∧ P'.zb = 0))) := by
  obtain ⟨hnotA, hnotB, hnotC, hnotD⟩ := noLocalAtoD_iff.mp hno
  have huniq : ∀ P₁ P₂ : Subpillar, IsSideAdjSubpillar C P P₁ → IsSideAdjSubpillar C P P₂ →
      P₁.x = P₂.x → P₁.y = P₂.y → P₁ = P₂ :=
    fun _ _ h₁ h₂ hx hy ↦ unique_sideAdj_of_not_B_C hP.isSubpillar hPnc hP.notMem_below
      hnotB hnotC h₁ h₂ hx hy
  refine ⟨huniq, fun P' hP' ↦ ?_⟩
  have htop : IsTopmostAdjSubpillar C P P' :=
    isTopmostAdjPillar_iff.mpr ⟨hP', fun Q hQ hQx hQy ↦ by rw [huniq Q P' hQ hP' hQx hQy]⟩
  have hbot : IsBottommostAdjSubpillar C P P' :=
    isBottommostAdjPillar_iff.mpr ⟨hP', fun Q hQ hQx hQy ↦ by rw [huniq Q P' hQ hP' hQx hQy]⟩
  have hzt : P.zt ≤ P'.zt + 1 := by
    by_contra h
    exact hnotA (appliesA_iff.mpr ⟨P', htop, by omega⟩)
  have hzb_le : P.zb ≤ P'.zb := by
    by_contra h
    exact hnotC (appliesC_iff.mpr ⟨hP.notMem_below, P', hP', by omega⟩)
  have hzb_nn : 0 ≤ P.zb := (hnn.mem (hP.subset P.bottom_mem_cubes)).2.2
  refine ⟨hzt, ?_⟩
  rcases lt_or_eq_of_le hzb_le with hlt | heq
  · exact Or.inl hlt
  · right
    by_cases hpos : 0 < P.zb
    · exact (hnotD (appliesD_iff.mpr ⟨hP.notMem_below, P', hbot, heq, hpos⟩)).elim
    · exact ⟨by omega, by omega⟩

/-! ### Lemma 2 (`main.tex:344-346`) and Summary (`main.tex:356`) -/

/-- **Lemma 2** (unlabeled, `main.tex:344-346`): Let $P = \langle x, y, z_b .. z_t \rangle$ be a
non-cut subpillar. If operations (a)–(e) do not apply to $P$, then $P$ has no adjacent pillar
$P' = \langle x', y', z'_b .. z'_t \rangle$ with $z'_b > z_b$. -/
theorem lemma_no_higher_adj_pillar {C : Finset Coord}
    {P : Subpillar} (hPsub : IsSubpillar C P) (hPnc : IsNonCutSet C P.cubes)
    (hno : NoLocalAtoE C P) :
    ∀ P' : Subpillar, IsSideAdjSubpillar C P P' → ¬ P.zb < P'.zb := by
  classical
  obtain ⟨hAD, hnotE⟩ := noLocalAtoE_iff.mp hno
  obtain ⟨_, hnotB, hnotC, _⟩ := noLocalAtoD_iff.mp hAD
  intro P₀ hP₀ hlt₀
  by_cases hbelow : (P.x, P.y, P.zb - 1) ∈ C
  · obtain ⟨hP₀p, hP₀side, hP₀ov⟩ := isSideAdjPillar_iff_overlap.mp hP₀
    have hP₀le := P₀.hle
    have hne_sdiff : (C \ P.cubes).Nonempty := by
      refine ⟨(P₀.x, P₀.y, P₀.zb), Finset.mem_sdiff.mpr ⟨hP₀p.subset P₀.bottom_mem_cubes,
        Finset.disjoint_right.mp (sideAdj_disjoint hP₀) P₀.bottom_mem_cubes⟩⟩
    have hnc : IsNonCutCube C (P.x, P.y, P₀.zb - 1) := by
      rw [isNonCutCube_iff]
      right
      refine isConnected_erase_of_nonCut_subpillar hPsub hPnc hne_sdiff
        (z := P₀.zb - 1) (by omega) (by omega) ?_ ?_
      · intro _
        rw [setsAdj_iff]
        refine ⟨(P.x, P.y, P.zb), ?_, (P.x, P.y, P.zb - 1), ?_, ?_⟩
        · rw [Subpillar.mem_cubes_iff]; dsimp only; exact ⟨rfl, rfl, le_rfl, by omega⟩
        · refine Finset.mem_sdiff.mpr ⟨hbelow, fun hm ↦ ?_⟩
          rw [Subpillar.mem_cubes_iff] at hm; dsimp only at hm; omega
        · rw [gridAdj_iff]; dsimp only; norm_num
      · intro _
        rw [setsAdj_iff]
        refine ⟨(P.x, P.y, P₀.zb), ?_, (P₀.x, P₀.y, P₀.zb), ?_, ?_⟩
        · rw [Subpillar.mem_cubes_iff]; dsimp only; exact ⟨rfl, rfl, by omega, by omega⟩
        · exact Finset.mem_sdiff.mpr ⟨hP₀p.subset P₀.bottom_mem_cubes,
            Finset.disjoint_right.mp (sideAdj_disjoint hP₀) P₀.bottom_mem_cubes⟩
        · rw [gridAdj_iff]; rw [isSide_iff] at hP₀side; simpa using hP₀side
    exact hnotB (appliesB_iff.mpr ⟨P₀, hP₀, hlt₀, hnc⟩)
  have huniq : ∀ x' y' : ℤ, IsSide P.x P.y x' y' →
      ∀ P₁ P₂ : Subpillar, IsSideAdjSubpillar C P P₁ → IsSideAdjSubpillar C P P₂ →
        P₁.x = x' → P₁.y = y' → P₂.x = x' → P₂.y = y' → P₁ = P₂ :=
    fun _ _ _ _ _ h₁ h₂ hx₁ hy₁ hx₂ hy₂ ↦
      unique_sideAdj_of_not_B_C hPsub hPnc hbelow hnotB hnotC h₁ h₂
        (hx₁.trans hx₂.symm) (hy₁.trans hy₂.symm)
  let Shigh : Finset { Q : Subpillar // IsMaxSubpillar C Q } :=
    Finset.univ.filter fun Q ↦ IsSideAdjSubpillar C P Q.1 ∧ P.zb < Q.1.zb
  have hmem₀ : (⟨P₀, (isSideAdjPillar_iff.mp hP₀).1⟩ : { Q : Subpillar // IsMaxSubpillar C Q }) ∈
      Shigh := by
    simp [Shigh, hP₀, hlt₀]
  obtain ⟨⟨P', hP'p⟩, hP'mem, hP'min⟩ := Finset.exists_min_image Shigh (fun Q ↦ Q.1.zb) ⟨_, hmem₀⟩
  simp only [Shigh, Finset.mem_filter, Finset.mem_univ, true_and] at hP'mem
  obtain ⟨hP'adj, hP'lt⟩ := hP'mem
  have hmin : ∀ Q : Subpillar, IsSideAdjSubpillar C P Q → P.zb < Q.zb → P'.zb ≤ Q.zb := by
    intro Q hQ hQlt
    have hQm : (⟨Q, (isSideAdjPillar_iff.mp hQ).1⟩ : { Q : Subpillar // IsMaxSubpillar C Q }) ∈
        Shigh := by
      simp [Shigh, hQ, hQlt]
    exact hP'min _ hQm
  by_cases hempty : ∃ x'' y'' : ℤ, IsSide P.x P.y x'' y'' ∧
      (x'', y'') ≠ (P'.x, P'.y) ∧ (x'', y'', P.zb) ∉ C
  · exact hnotE (appliesE_iff.mpr ⟨huniq, P', hP'adj, hP'lt, hmin, hempty⟩)
  · push Not at hempty
    obtain ⟨x'', y'', hside'', hne''⟩ : ∃ x'' y'' : ℤ,
        IsSide P.x P.y x'' y'' ∧ (x'', y'') ≠ (P'.x, P'.y) := by
      have hP'side := (isSideAdjPillar_iff.mp hP'adj).2.1
      rw [isSide_iff] at hP'side
      by_cases hx : P'.x = P.x + 1
      · refine ⟨P.x - 1, P.y, ?_, ?_⟩
        · rw [isSide_iff]; ring_nf; norm_num
        · intro heq; simp only [Prod.mk.injEq] at heq; omega
      · refine ⟨P.x + 1, P.y, ?_, ?_⟩
        · rw [isSide_iff]; ring_nf; norm_num
        · intro heq; simp only [Prod.mk.injEq] at heq; omega
    have hmem'' : (x'', y'', P.zb) ∈ C := hempty x'' y'' hside'' hne''
    obtain ⟨_, hP'side, hP'ov⟩ := isSideAdjPillar_iff_overlap.mp hP'adj
    have hP'le := P'.hle
    have hne_sdiff : (C \ P.cubes).Nonempty := by
      refine ⟨(P'.x, P'.y, P'.zb), Finset.mem_sdiff.mpr ⟨hP'p.subset P'.bottom_mem_cubes,
        Finset.disjoint_right.mp (sideAdj_disjoint hP'adj) P'.bottom_mem_cubes⟩⟩
    have hnc : IsNonCutCube C (P.x, P.y, P'.zb - 1) := by
      rw [isNonCutCube_iff]
      right
      refine isConnected_erase_of_nonCut_subpillar hPsub hPnc hne_sdiff
        (z := P'.zb - 1) (by omega) (by omega) ?_ ?_
      · intro _
        rw [setsAdj_iff]
        refine ⟨(P.x, P.y, P.zb), ?_, (x'', y'', P.zb), ?_, ?_⟩
        · rw [Subpillar.mem_cubes_iff]; dsimp only; exact ⟨rfl, rfl, le_rfl, by omega⟩
        · refine Finset.mem_sdiff.mpr ⟨hmem'', fun hm ↦ ?_⟩
          rw [Subpillar.mem_cubes_iff] at hm; dsimp only at hm
          rw [isSide_iff] at hside''; simp [hm.1, hm.2.1] at hside''
        · rw [gridAdj_iff]; rw [isSide_iff] at hside''; simpa using hside''
      · intro _
        rw [setsAdj_iff]
        refine ⟨(P.x, P.y, P'.zb), ?_, (P'.x, P'.y, P'.zb), ?_, ?_⟩
        · rw [Subpillar.mem_cubes_iff]; dsimp only; exact ⟨rfl, rfl, by omega, by omega⟩
        · exact Finset.mem_sdiff.mpr ⟨hP'p.subset P'.bottom_mem_cubes,
            Finset.disjoint_right.mp (sideAdj_disjoint hP'adj) P'.bottom_mem_cubes⟩
        · rw [gridAdj_iff]; rw [isSide_iff] at hP'side; simpa using hP'side
    exact hnotB (appliesB_iff.mpr ⟨P', hP'adj, hP'lt, hnc⟩)

/-- Summary of operations (a)–(e) (`main.tex:356`): if none of (a)–(e) apply to any non-cut
subpillar of a nonnegative configuration `C`, then any non-cut pillar `P` and any side-adjacent
pillar `P'` both start at `z = 0`. -/
theorem nonCut_pillar_adj_start_zero {C : Finset Coord} (hnn : IsNonneg C)
    (hno : ¬ AdmitsAtoE C) {P P' : Subpillar}
    (hP : IsMaxSubpillar C P) (hPnc : IsNonCutSet C P.cubes)
    (hP' : IsSideAdjSubpillar C P P') :
    P'.zb = 0 ∧ P.zb = 0 := by
  have hnoP : NoLocalAtoE C P := by
    rw [noLocalAtoE_iff, noLocalAtoD_iff]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro h; exact hno (admitsAtoE_iff.mpr ⟨P, hP.isSubpillar, hPnc, Or.inl h⟩)
    · intro h; exact hno (admitsAtoE_iff.mpr ⟨P, hP.isSubpillar, hPnc, Or.inr (Or.inl h)⟩)
    · intro h; exact hno (admitsAtoE_iff.mpr ⟨P, hP.isSubpillar, hPnc,
        Or.inr (Or.inr (Or.inl h))⟩)
    · intro h; exact hno (admitsAtoE_iff.mpr ⟨P, hP.isSubpillar, hPnc,
        Or.inr (Or.inr (Or.inr (Or.inl h)))⟩)
    · intro h; exact hno (admitsAtoE_iff.mpr ⟨P, hP.isSubpillar, hPnc,
        Or.inr (Or.inr (Or.inr (Or.inr h)))⟩)
  have h1 := (lemma_moves_a_d hnn hP hPnc (noLocalAtoE_iff.mp hnoP).1).2 P' hP'
  have h2 := lemma_no_higher_adj_pillar hP.isSubpillar hPnc hnoP P' hP'
  rcases h1.2 with hlt | ⟨hz, hz'⟩
  · exact (h2 hlt).elim
  · exact ⟨hz', hz⟩

/-! ### Potential-decrease helpers for single-cube moves -/

/-- Moving a cube from `(x, y, z)` (`z ≥ 2`) to `(x + 1, y, z - 1)` strictly decreases
`cubePotential`. -/
theorem cubePotential_drop_z_inc_x {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 2 ≤ z) :
    cubePotential (x + 1, y, z - 1) < cubePotential (x, y, z) := by
  rw [cubePotential_eq, cubePotential_eq]
  have hw1 : cubeWeight (x, y, z) = 5 := cubeWeight_of_one_lt_z (by dsimp; omega)
  rw [hw1]
  by_cases hz2 : z = 2
  · have hw2 : cubeWeight (x + 1, y, z - 1) = 4 := cubeWeight_of_z_eq_one (by dsimp; omega)
    rw [hw2]; dsimp; omega
  · have hw2 : cubeWeight (x + 1, y, z - 1) = 5 := cubeWeight_of_one_lt_z (by dsimp; omega)
    rw [hw2]; dsimp; omega

/-- Decreasing `x` by `1` at the same `(y, z)` strictly decreases `cubePotential`. -/
theorem cubePotential_dec_x {x y z : ℤ} :
    cubePotential (x - 1, y, z) < cubePotential (x, y, z) := by
  rw [cubePotential_eq, cubePotential_eq]
  have hweq : cubeWeight (x - 1, y, z) = cubeWeight (x, y, z) := cubeWeight_eq_of_yz rfl rfl
  rw [hweq]
  have hw1 := (cubeWeight_bounds (x, y, z)).1
  dsimp; nlinarith

/-- Decreasing `y` by `1` at the same `(x, z)` strictly decreases `cubePotential` on `ℕ³`. -/
theorem cubePotential_dec_y {x y z : ℤ} (hx : 0 ≤ x) (hy : 1 ≤ y) (hz : 0 ≤ z) :
    cubePotential (x, y - 1, z) < cubePotential (x, y, z) := by
  rw [cubePotential_eq, cubePotential_eq]
  have hle : cubeWeight (x, y - 1, z) ≤ cubeWeight (x, y, z) :=
    cubeWeight_mono hz le_rfl (Or.inr (by dsimp; omega))
  have hw1 := (cubeWeight_bounds (x, y - 1, z)).1
  dsimp; nlinarith

/-- Decreasing `z` and `x` each by `1` strictly decreases `cubePotential` on `ℕ³`. -/
theorem cubePotential_dec_x_dec_z {x y z : ℤ} (hx : 1 ≤ x) (hy : 0 ≤ y) (hz : 1 ≤ z) :
    cubePotential (x - 1, y, z - 1) < cubePotential (x, y, z) := by
  rw [cubePotential_eq, cubePotential_eq]
  have hle : cubeWeight (x - 1, y, z - 1) ≤ cubeWeight (x, y, z) :=
    cubeWeight_mono (by dsimp; omega) (by dsimp; omega) (Or.inl (by dsimp; omega))
  have hw1 := (cubeWeight_bounds (x - 1, y, z - 1)).1
  dsimp; nlinarith

/-- Decreasing `z` and `y` each by `1` strictly decreases `cubePotential` on `ℕ³`. -/
theorem cubePotential_dec_y_dec_z {x y z : ℤ} (hx : 0 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    cubePotential (x, y - 1, z - 1) < cubePotential (x, y, z) := by
  rw [cubePotential_eq, cubePotential_eq]
  have hle : cubeWeight (x, y - 1, z - 1) ≤ cubeWeight (x, y, z) :=
    cubeWeight_mono (by dsimp; omega) (by dsimp; omega) (Or.inl (by dsimp; omega))
  have hw1 := (cubeWeight_bounds (x, y - 1, z - 1)).1
  dsimp; nlinarith

/-- Stepping to a horizontal side `(x', y')` of `(x, y)` increases `x + a * y` by at most `a`
whenever `1 ≤ a`. -/
private lemma isSide_linear_bound {x y x' y' a : ℤ} (ha : 1 ≤ a) (hside : IsSide x y x' y') :
    x' + a * y' ≤ x + a * y + a := by
  rw [isSide_iff] at hside
  by_cases hx0 : x = x'
  · subst hx0
    have h1 : |y - y'| = 1 := by simpa using hside
    have := (abs_le.mp (le_of_eq h1)).1
    nlinarith
  · have hx1 : 1 ≤ |x - x'| := by
      have := abs_pos.mpr (sub_ne_zero.mpr hx0); omega
    have hy0 : |y - y'| = 0 := by have := abs_nonneg (y - y'); omega
    have hyeq : y = y' := by linarith [abs_eq_zero.mp hy0]
    have h1 : |x - x'| ≤ 1 := by omega
    have := (abs_le.mp h1).1
    nlinarith

/-- Moving `(x, y, z)` (`z ≥ 1`) to `(x', y', z - 1)` on a side `(x', y')` of `(x, y)` strictly
decreases `cubePotential` on `ℕ³`. -/
theorem cubePotential_drop_z_side {x y z x' y' : ℤ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 1 ≤ z) (hside : IsSide x y x' y') :
    cubePotential (x', y', z - 1) < cubePotential (x, y, z) := by
  rw [cubePotential_eq, cubePotential_eq]
  have hxy : x' + 2 * y' ≤ x + 2 * y + 2 := isSide_linear_bound (by omega) hside
  have hle : cubeWeight (x', y', z - 1) ≤ cubeWeight (x, y, z) :=
    cubeWeight_mono (by dsimp; omega) (by dsimp; omega) (Or.inl (by dsimp; omega))
  have hw1 := (cubeWeight_bounds (x', y', z - 1)).1
  dsimp; nlinarith

/-- Moving `(x, y, z)` (`z ≥ 1`) to `(x', y', z - 1)` on a side `(x', y')` of `(x, y)` decreases
`repairedCubePotential` by at least `6`. -/
theorem repairedCubePotential_drop_z_side {x y z x' y' : ℤ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 1 ≤ z) (hside : IsSide x y x' y') :
    repairedCubePotential (x', y', z - 1) + 6 ≤ repairedCubePotential (x, y, z) := by
  rw [repairedCubePotential_eq, repairedCubePotential_eq]
  have hxy : x' + 3 * y' ≤ x + 3 * y + 3 := isSide_linear_bound (by omega) hside
  have hle : cubeWeight (x', y', z - 1) ≤ cubeWeight (x, y, z) :=
    cubeWeight_mono (by dsimp; omega) (by dsimp; omega) (Or.inl (by dsimp; omega))
  have hw1 := (cubeWeight_bounds (x', y', z - 1)).1
  dsimp; nlinarith

/-- Unlocking a head `(x, y, zt)` to `(x', y', zt)` combined with moving `(x, y, z)` to
`(x', y', z - 1)` strictly reduces `repairedCubePotential`. -/
theorem repairedCubePotential_unlock_plus_drop_z {x y z x' y' zt : ℤ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 1 ≤ z) (hzt : z + 1 ≤ zt) (hside : IsSide x y x' y') :
    repairedCubePotential (x', y', zt) + repairedCubePotential (x', y', z - 1) <
      repairedCubePotential (x, y, zt) + repairedCubePotential (x, y, z) := by
  rw [repairedCubePotential_eq, repairedCubePotential_eq, repairedCubePotential_eq,
    repairedCubePotential_eq]
  have hxy : x' + 3 * y' ≤ x + 3 * y + 3 := isSide_linear_bound (by omega) hside
  have hw_zt1 : cubeWeight (x', y', zt) = 5 := cubeWeight_of_one_lt_z (by dsimp; omega)
  have hw_zt2 : cubeWeight (x, y, zt) = 5 := cubeWeight_of_one_lt_z (by dsimp; omega)
  rw [hw_zt1, hw_zt2]
  by_cases hz1 : z = 1
  · subst hz1
    rw [isSide_iff] at hside
    rw [show (1 : ℤ) - 1 = 0 by norm_num]
    have hw_z : cubeWeight (x, y, 1) = 4 := cubeWeight_of_z_eq_one rfl
    have hw_z0 : cubeWeight (x', y', 0) ≤ 3 := cubeWeight_le_three_of_z_eq_zero rfl
    have hw_z0_pos := (cubeWeight_bounds (x', y', 0)).1
    have hx' : -1 ≤ x' := by
      have h1 : |x - x'| ≤ 1 := by have := abs_nonneg (y - y'); omega
      have := (abs_le.mp h1).2; omega
    have hy' : -1 ≤ y' := by
      have h1 : |y - y'| ≤ 1 := by have := abs_nonneg (x - x'); omega
      have := (abs_le.mp h1).2; omega
    rw [hw_z]
    dsimp only
    nlinarith
  · have hw_z : cubeWeight (x, y, z) = 5 := cubeWeight_of_one_lt_z (by dsimp; omega)
    rw [hw_z]
    by_cases hz2 : z = 2
    · subst hz2
      rw [show (2 : ℤ) - 1 = 1 by norm_num]
      have hw_1 : cubeWeight (x', y', 1) = 4 := cubeWeight_of_z_eq_one rfl
      rw [hw_1]
      dsimp only; omega
    · have hw_m : cubeWeight (x', y', z - 1) = 5 := cubeWeight_of_one_lt_z (by dsimp; omega)
      rw [hw_m]
      dsimp only; omega

/-! ### Lemma 3 (`lem:single_pillar_component`, `main.tex:366-368`) and Corollary 4 -/

/-- Removing a degree-1 cube `c` whose unique neighbor in `C` is `a` preserves connectivity. -/
theorem isConnected_erase_of_unique_neighbor {C : Finset Coord} (hconn : IsConnected C)
    {c a : Coord} (haC : a ∈ C) (hne : a ≠ c)
    (huniq : ∀ w ∈ C, gridAdj c w → w = a) :
    IsConnected (C.erase c) := by
  have ha_er : a ∈ C.erase c := Finset.mem_erase.mpr ⟨hne, haC⟩
  rw [isConnected_iff]
  have : Nonempty ↥(C.erase c) := ⟨⟨a, ha_er⟩⟩
  have hto_a : ∀ u : ↥(C.erase c), (configGraph (C.erase c)).Reachable u ⟨a, ha_er⟩ := by
    intro ⟨u, hu⟩
    obtain ⟨huc, huC⟩ := Finset.mem_erase.mp hu
    obtain ⟨p⟩ := hconn.preconnected ⟨u, huC⟩ ⟨a, haC⟩
    have hstep : ∀ {x y : ↥C} (w : (configGraph C).Walk x y)
        (hx : x.1 ≠ c) (_ : y.1 = a),
        (configGraph (C.erase c)).Reachable ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩ ⟨a, ha_er⟩ := by
      intro x y w
      induction w with
      | @nil x₀ =>
        intro hx₀ hya
        exact (Subtype.ext hya : (⟨x₀.1, Finset.mem_erase.mpr ⟨hx₀, x₀.2⟩⟩ : ↥(C.erase c)) =
          ⟨a, ha_er⟩) ▸ SimpleGraph.Reachable.refl _
      | @cons x₁ x₂ x₃ hadj _ ih =>
        intro hx₁ hya
        by_cases hx₂ : x₂.1 = c
        · have hx₁a : x₁.1 = a :=
            huniq x₁.1 x₁.2 (gridAdj_symm (hx₂ ▸ (configGraph_adj x₁ x₂).mp hadj))
          exact (Subtype.ext hx₁a : (⟨x₁.1, Finset.mem_erase.mpr ⟨hx₁, x₁.2⟩⟩ : ↥(C.erase c)) =
            ⟨a, ha_er⟩) ▸ SimpleGraph.Reachable.refl _
        · have hstep' : (configGraph (C.erase c)).Adj
              ⟨x₁.1, Finset.mem_erase.mpr ⟨hx₁, x₁.2⟩⟩
              ⟨x₂.1, Finset.mem_erase.mpr ⟨hx₂, x₂.2⟩⟩ :=
            (configGraph_adj _ _).mpr ((configGraph_adj x₁ x₂).mp hadj)
          exact hstep'.reachable.trans (ih hx₂ hya)
    exact hstep p huc rfl
  exact ⟨fun u v ↦ (hto_a u).trans (hto_a v).symm⟩

/-- **Lemma 3** (`lem:single_pillar_component`, `main.tex:366-368`): If a valid nonnegative
configuration $\C$ does not admit any move of type (f) (`enum:pillar_g`), and $P =
\langle x, y, z_b .. z_t \rangle$ is a connected component of $\C_{>0}$ consisting of a single
pillar, then $P = \{(0, 0, 1)\}$ and $(0, 0, 0) \in \C$. -/
theorem lemma_single_pillar_component {C : Finset Coord} (hval : IsValidConfig C)
    (hnoF : ¬ AppliesF C) (H : HighComp C) {P : Subpillar}
    (hH : highCompCubes C H = P.cubes) :
    P.cubes = {(0, 0, 1)} ∧ (0, 0, 0) ∈ C := by
  have hconn := hval.connected
  have hcard := hval.two_le_card
  have hnn := hval.nonneg
  have hHsub_high : P.cubes ⊆ highCubes C := hH ▸ by
    rw [highCompCubes_eq_compCubes]; exact compCubes_subset H
  have hHsub : P.cubes ⊆ C := fun c hc ↦ (mem_highCubes.mp (hHsub_high hc)).1
  have hzb_pos : 1 ≤ P.zb := by
    have := (mem_highCubes.mp (hHsub_high P.bottom_mem_cubes)).2
    dsimp only at this; omega
  have hno_high_adj : ¬ SetsAdj P.cubes (highCubes C \ P.cubes) := by
    rw [← hH, highCompCubes_eq_compCubes]; exact not_setsAdj_compCubes_sdiff H
  have hx_nn : 0 ≤ P.x := (hnn.mem (hHsub P.bottom_mem_cubes)).1
  have hy_nn : 0 ≤ P.y := (hnn.mem (hHsub P.bottom_mem_cubes)).2.1
  -- Step 1: `P.zt = P.zb`.
  have hzt_eq : P.zt = P.zb := by
    by_contra hne
    have hlt : P.zb < P.zt := lt_of_le_of_ne P.hle (Ne.symm hne)
    let c : Coord := (P.x, P.y, P.zt)
    let a : Coord := (P.x, P.y, P.zt - 1)
    let c' : Coord := (P.x + 1, P.y, P.zt - 1)
    let b : Coord := (P.x + 1, P.y, P.zt)
    have hcP : c ∈ P.cubes := P.top_mem_cubes
    have haP : a ∈ P.cubes := by
      rw [Subpillar.mem_cubes_iff]; dsimp only [a]; exact ⟨rfl, rfl, by omega, by omega⟩
    have hcC : c ∈ C := hHsub hcP
    have haC : a ∈ C := hHsub haP
    have hnot_c' : c' ∉ C := by
      intro hm
      have hm_high : c' ∈ highCubes C := mem_highCubes.mpr ⟨hm, by dsimp [c']; omega⟩
      have hm_notP : c' ∉ P.cubes := by
        intro hp; rw [Subpillar.mem_cubes_iff] at hp; dsimp [c'] at hp; omega
      have hadj : gridAdj a c' := by rw [gridAdj_iff]; dsimp [a, c']; ring_nf; norm_num
      exact hno_high_adj (setsAdj_iff.mpr ⟨a, haP, c', Finset.mem_sdiff.mpr ⟨hm_high, hm_notP⟩,
        hadj⟩)
    have hnot_b : b ∉ C := by
      intro hm
      have hm_high : b ∈ highCubes C := mem_highCubes.mpr ⟨hm, by dsimp [b]; omega⟩
      have hm_notP : b ∉ P.cubes := by
        intro hp; rw [Subpillar.mem_cubes_iff] at hp; dsimp [b] at hp; omega
      have hadj : gridAdj c b := by rw [gridAdj_iff]; dsimp [c, b]; ring_nf; norm_num
      exact hno_high_adj (setsAdj_iff.mpr ⟨c, hcP, b, Finset.mem_sdiff.mpr ⟨hm_high, hm_notP⟩,
        hadj⟩)
    have huniq_nb : ∀ w ∈ C, gridAdj c w → w = a := by
      intro w hw hadj
      rcases gridAdj_cases hadj with h | h | h | h | h | h
      · rw [h] at hw; exact (hnot_b hw).elim
      · exfalso
        have hw_high : w ∈ highCubes C := mem_highCubes.mpr ⟨hw, by rw [h]; dsimp [c]; omega⟩
        have hw_notP : w ∉ P.cubes := by
          intro hp; rw [Subpillar.mem_cubes_iff] at hp; rw [h] at hp; dsimp [c] at hp; omega
        exact hno_high_adj (setsAdj_iff.mpr ⟨c, hcP, w, Finset.mem_sdiff.mpr ⟨hw_high, hw_notP⟩,
          hadj⟩)
      · exfalso
        have hw_high : w ∈ highCubes C := mem_highCubes.mpr ⟨hw, by rw [h]; dsimp [c]; omega⟩
        have hw_notP : w ∉ P.cubes := by
          intro hp; rw [Subpillar.mem_cubes_iff] at hp; rw [h] at hp; dsimp [c] at hp; omega
        exact hno_high_adj (setsAdj_iff.mpr ⟨c, hcP, w, Finset.mem_sdiff.mpr ⟨hw_high, hw_notP⟩,
          hadj⟩)
      · exfalso
        have hw_high : w ∈ highCubes C := mem_highCubes.mpr ⟨hw, by rw [h]; dsimp [c]; omega⟩
        have hw_notP : w ∉ P.cubes := by
          intro hp; rw [Subpillar.mem_cubes_iff] at hp; rw [h] at hp; dsimp [c] at hp; omega
        exact hno_high_adj (setsAdj_iff.mpr ⟨c, hcP, w, Finset.mem_sdiff.mpr ⟨hw_high, hw_notP⟩,
          hadj⟩)
      · exfalso
        have hw_high : w ∈ highCubes C := mem_highCubes.mpr ⟨hw, by rw [h]; dsimp [c]; omega⟩
        have hw_notP : w ∉ P.cubes := by
          intro hp; rw [Subpillar.mem_cubes_iff] at hp; rw [h] at hp; dsimp [c] at hp; omega
        exact hno_high_adj (setsAdj_iff.mpr ⟨c, hcP, w, Finset.mem_sdiff.mpr ⟨hw_high, hw_notP⟩,
          hadj⟩)
      · exact h
    have herase_conn : IsConnected (C.erase c) :=
      isConnected_erase_of_unique_neighbor hconn haC (by simp [a, c]) huniq_nb
    have hcyc : IsFourCycle c a c' b := by
      rw [isFourCycle_iff]
      refine ⟨by simp [c, c'], by simp [a, b], ?_, ?_, ?_, ?_⟩
      · rw [gridAdj_iff]; dsimp [c, a]; ring_nf; norm_num
      · rw [gridAdj_iff]; dsimp [a, c']; ring_nf; norm_num
      · rw [gridAdj_iff]; dsimp [c', b]; ring_nf; norm_num
      · rw [gridAdj_iff]; dsimp [b, c]; ring_nf; norm_num
    have hmove : IsMove C c c' :=
      isMove_iff.mpr ⟨Or.inr (isConvexTransition_iff.mpr ⟨hcC, hnot_c', a, b, hcyc, haC, hnot_b⟩),
        herase_conn⟩
    have hnn' : IsNonneg (applyMove C c c') := by
      rw [isNonneg_iff]; intro d hd
      rcases mem_applyMove.mp hd with rfl | ⟨_, hdC⟩
      · dsimp [c']; omega
      · exact hnn.mem hdC
    have hpot : configPotential (applyMove C c c') < configPotential C := by
      have hdiff := configPotential_applyMove hcC hnot_c'
      have hltp : cubePotential c' < cubePotential c :=
        cubePotential_drop_z_inc_x hx_nn hy_nn (by omega : 2 ≤ P.zt)
      omega
    exact hnoF (appliesF_iff.mpr (appliesFWith_iff.mpr
      ⟨c, mem_highCubes.mpr ⟨hcC, by dsimp [c]; omega⟩, c', hmove, hnn', hpot⟩))
  -- Step 2: `P.cubes = {(P.x, P.y, 1)}` and `(P.x, P.y, 0) ∈ C`.
  have hPsingle : P.cubes = {(P.x, P.y, P.zb)} := by
    ext d
    simp only [Subpillar.mem_cubes_iff, Finset.mem_singleton]
    rcases d with ⟨dx, dy, dz⟩
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, h1, h2⟩; exact ⟨rfl, rfl, by omega⟩
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, le_rfl, by omega⟩
  have hcompl_ne : (C \ P.cubes).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hCeq : C = P.cubes :=
      Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hHsub
    rw [hCeq, hPsingle, Finset.card_singleton] at hcard
    omega
  obtain ⟨q, hq⟩ := hcompl_ne
  obtain ⟨hqC, hqnotP⟩ := Finset.mem_sdiff.mp hq
  have hadj_out : SetsAdj P.cubes (C \ P.cubes) := by
    obtain ⟨w⟩ := hconn.preconnected ⟨(P.x, P.y, P.zb), hHsub P.bottom_mem_cubes⟩ ⟨q, hqC⟩
    have hex : ∀ {u v : ↥C} (p : (configGraph C).Walk u v),
        u.1 ∈ P.cubes → v.1 ∉ P.cubes → SetsAdj P.cubes (C \ P.cubes) := by
      intro u v p
      induction p with
      | nil => intro hu hv; exact (hv hu).elim
      | @cons u₁ u₂ u₃ hadj _ ih =>
        intro hu₁ hv
        by_cases hu₂ : u₂.1 ∈ P.cubes
        · exact ih hu₂ hv
        · exact setsAdj_iff.mpr ⟨u₁.1, hu₁, u₂.1, Finset.mem_sdiff.mpr ⟨u₂.2, hu₂⟩,
            (configGraph_adj u₁ u₂).mp hadj⟩
    exact hex w P.bottom_mem_cubes hqnotP
  obtain ⟨u, huP, v, hv, huv⟩ := setsAdj_iff.mp hadj_out
  obtain ⟨hvC, hvnotP⟩ := Finset.mem_sdiff.mp hv
  have hueq : u = (P.x, P.y, P.zb) := Finset.mem_singleton.mp (hPsingle ▸ huP)
  subst hueq
  have hv_z0 : v.2.2 = 0 := by
    have hvnn := (hnn.mem hvC).2.2
    by_contra hpos
    have hvhigh : v ∈ highCubes C := mem_highCubes.mpr ⟨hvC, by omega⟩
    exact hno_high_adj (setsAdj_iff.mpr
      ⟨(P.x, P.y, P.zb), huP, v, Finset.mem_sdiff.mpr ⟨hvhigh, hvnotP⟩, huv⟩)
  have hzb_eq1 : P.zb = 1 ∧ v = (P.x, P.y, 0) := by
    rcases gridAdj_cases huv with h | h | h | h | h | h
    all_goals
      rw [h] at hv_z0
      dsimp only at hv_z0
      first
      | omega
      | exact ⟨by omega, by rw [h]; simp [show P.zb - 1 = 0 by omega]⟩
  obtain ⟨hzb1, hveq⟩ := hzb_eq1
  have hbelow_mem : (P.x, P.y, 0) ∈ C := hveq ▸ hvC
  -- Step 3: `P.x = 0` and `P.y = 0`.
  let c : Coord := (P.x, P.y, 1)
  have hc_eq : c = (P.x, P.y, P.zb) := by simp [c, hzb1]
  have hcC : c ∈ C := hc_eq ▸ hHsub P.bottom_mem_cubes
  have hcP : c ∈ P.cubes := hc_eq ▸ P.bottom_mem_cubes
  have huniq_nb1 : ∀ w ∈ C, gridAdj c w → w = (P.x, P.y, 0) := by
    intro w hw hadj
    rcases gridAdj_cases hadj with h | h | h | h | h | h
    · exfalso
      have hw_high : w ∈ highCubes C := mem_highCubes.mpr ⟨hw, by rw [h]; dsimp [c]; omega⟩
      have hw_notP : w ∉ P.cubes := by
        intro hp; rw [hPsingle, Finset.mem_singleton] at hp; rw [h] at hp; simp [c, hzb1] at hp
      exact hno_high_adj (setsAdj_iff.mpr ⟨c, hcP, w, Finset.mem_sdiff.mpr ⟨hw_high, hw_notP⟩,
        hadj⟩)
    · exfalso
      have hw_high : w ∈ highCubes C := mem_highCubes.mpr ⟨hw, by rw [h]; dsimp [c]; omega⟩
      have hw_notP : w ∉ P.cubes := by
        intro hp; rw [hPsingle, Finset.mem_singleton] at hp; rw [h] at hp; simp [c, hzb1] at hp
      exact hno_high_adj (setsAdj_iff.mpr ⟨c, hcP, w, Finset.mem_sdiff.mpr ⟨hw_high, hw_notP⟩,
        hadj⟩)
    · exfalso
      have hw_high : w ∈ highCubes C := mem_highCubes.mpr ⟨hw, by rw [h]; dsimp [c]; omega⟩
      have hw_notP : w ∉ P.cubes := by
        intro hp; rw [hPsingle, Finset.mem_singleton] at hp; rw [h] at hp; simp [c, hzb1] at hp
      exact hno_high_adj (setsAdj_iff.mpr ⟨c, hcP, w, Finset.mem_sdiff.mpr ⟨hw_high, hw_notP⟩,
        hadj⟩)
    · exfalso
      have hw_high : w ∈ highCubes C := mem_highCubes.mpr ⟨hw, by rw [h]; dsimp [c]; omega⟩
      have hw_notP : w ∉ P.cubes := by
        intro hp; rw [hPsingle, Finset.mem_singleton] at hp; rw [h] at hp; simp [c, hzb1] at hp
      exact hno_high_adj (setsAdj_iff.mpr ⟨c, hcP, w, Finset.mem_sdiff.mpr ⟨hw_high, hw_notP⟩,
        hadj⟩)
    · exfalso
      have hw_high : w ∈ highCubes C := mem_highCubes.mpr ⟨hw, by rw [h]; dsimp [c]; omega⟩
      have hw_notP : w ∉ P.cubes := by
        intro hp; rw [hPsingle, Finset.mem_singleton] at hp; rw [h] at hp; simp [c, hzb1] at hp
      exact hno_high_adj (setsAdj_iff.mpr ⟨c, hcP, w, Finset.mem_sdiff.mpr ⟨hw_high, hw_notP⟩,
        hadj⟩)
    · rw [h]; simp [c]
  have herase1_conn : IsConnected (C.erase c) :=
    isConnected_erase_of_unique_neighbor hconn hbelow_mem (by simp [c]) huniq_nb1
  have hx0 : P.x = 0 := by
    by_contra hxne
    have hxpos : 1 ≤ P.x := by omega
    have hnot_left : (P.x - 1, P.y, 1) ∉ C := by
      intro hm
      have heq := huniq_nb1 _ hm (by rw [gridAdj_iff]; dsimp [c]; ring_nf; norm_num)
      simp at heq
    by_cases hbl : (P.x - 1, P.y, 0) ∈ C
    · have hcyc : IsFourCycle c (P.x - 1, P.y, 1) (P.x - 1, P.y, 0) (P.x, P.y, 0) := by
        rw [isFourCycle_iff]
        refine ⟨by simp [c], by simp, ?_, ?_, ?_, ?_⟩
        · rw [gridAdj_iff]; dsimp [c]; ring_nf; norm_num
        · rw [gridAdj_iff]; dsimp; ring_nf; norm_num
        · rw [gridAdj_iff]; dsimp; ring_nf; norm_num
        · rw [gridAdj_iff]; dsimp [c]; ring_nf; norm_num
      have hmove : IsMove C c (P.x - 1, P.y, 1) :=
        isMove_iff.mpr ⟨Or.inl (isSlide_iff.mpr
          ⟨hcC, hnot_left, (P.x, P.y, 0), (P.x - 1, P.y, 0), hcyc, hbelow_mem, hbl⟩), herase1_conn⟩
      have hnn' : IsNonneg (applyMove C c (P.x - 1, P.y, 1)) := by
        rw [isNonneg_iff]; intro d hd
        rcases mem_applyMove.mp hd with rfl | ⟨_, hdC⟩
        · dsimp; omega
        · exact hnn.mem hdC
      have hpot : configPotential (applyMove C c (P.x - 1, P.y, 1)) < configPotential C := by
        have hdiff := configPotential_applyMove hcC hnot_left
        have hltp : cubePotential (P.x - 1, P.y, 1) < cubePotential c :=
          cubePotential_dec_x (x := P.x) (y := P.y) (z := 1)
        omega
      exact hnoF (appliesF_iff.mpr (appliesFWith_iff.mpr
        ⟨c, mem_highCubes.mpr ⟨hcC, by dsimp [c]; omega⟩, (P.x - 1, P.y, 1), hmove, hnn', hpot⟩))
    · have hcyc : IsFourCycle c (P.x, P.y, 0) (P.x - 1, P.y, 0) (P.x - 1, P.y, 1) := by
        rw [isFourCycle_iff]
        refine ⟨by simp [c], by simp, ?_, ?_, ?_, ?_⟩
        · rw [gridAdj_iff]; dsimp [c]; ring_nf; norm_num
        · rw [gridAdj_iff]; dsimp; ring_nf; norm_num
        · rw [gridAdj_iff]; dsimp; ring_nf; norm_num
        · rw [gridAdj_iff]; dsimp [c]; ring_nf; norm_num
      have hmove : IsMove C c (P.x - 1, P.y, 0) :=
        isMove_iff.mpr ⟨Or.inr (isConvexTransition_iff.mpr
          ⟨hcC, hbl, (P.x, P.y, 0), (P.x - 1, P.y, 1), hcyc, hbelow_mem, hnot_left⟩),
          herase1_conn⟩
      have hnn' : IsNonneg (applyMove C c (P.x - 1, P.y, 0)) := by
        rw [isNonneg_iff]; intro d hd
        rcases mem_applyMove.mp hd with rfl | ⟨_, hdC⟩
        · dsimp; omega
        · exact hnn.mem hdC
      have hpot : configPotential (applyMove C c (P.x - 1, P.y, 0)) < configPotential C := by
        have hdiff := configPotential_applyMove hcC hbl
        have hltp : cubePotential (P.x - 1, P.y, 0) < cubePotential c := by
          simpa [c] using cubePotential_dec_x_dec_z hxpos hy_nn (le_refl (1 : ℤ))
        omega
      exact hnoF (appliesF_iff.mpr (appliesFWith_iff.mpr
        ⟨c, mem_highCubes.mpr ⟨hcC, by dsimp [c]; omega⟩, (P.x - 1, P.y, 0), hmove, hnn', hpot⟩))
  have hy0 : P.y = 0 := by
    by_contra hyne
    have hypos : 1 ≤ P.y := by omega
    have hnot_front : (P.x, P.y - 1, 1) ∉ C := by
      intro hm
      have heq := huniq_nb1 _ hm (by rw [gridAdj_iff]; dsimp [c]; ring_nf; norm_num)
      simp at heq
    by_cases hbf : (P.x, P.y - 1, 0) ∈ C
    · have hcyc : IsFourCycle c (P.x, P.y - 1, 1) (P.x, P.y - 1, 0) (P.x, P.y, 0) := by
        rw [isFourCycle_iff]
        refine ⟨by simp [c], by simp, ?_, ?_, ?_, ?_⟩
        · rw [gridAdj_iff]; dsimp [c]; ring_nf; norm_num
        · rw [gridAdj_iff]; dsimp; ring_nf; norm_num
        · rw [gridAdj_iff]; dsimp; ring_nf; norm_num
        · rw [gridAdj_iff]; dsimp [c]; ring_nf; norm_num
      have hmove : IsMove C c (P.x, P.y - 1, 1) :=
        isMove_iff.mpr ⟨Or.inl (isSlide_iff.mpr
          ⟨hcC, hnot_front, (P.x, P.y, 0), (P.x, P.y - 1, 0), hcyc, hbelow_mem, hbf⟩),
          herase1_conn⟩
      have hnn' : IsNonneg (applyMove C c (P.x, P.y - 1, 1)) := by
        rw [isNonneg_iff]; intro d hd
        rcases mem_applyMove.mp hd with rfl | ⟨_, hdC⟩
        · dsimp; omega
        · exact hnn.mem hdC
      have hpot : configPotential (applyMove C c (P.x, P.y - 1, 1)) < configPotential C := by
        have hdiff := configPotential_applyMove hcC hnot_front
        have hltp : cubePotential (P.x, P.y - 1, 1) < cubePotential c :=
          cubePotential_dec_y hx_nn hypos (by norm_num : (0 : ℤ) ≤ 1)
        omega
      exact hnoF (appliesF_iff.mpr (appliesFWith_iff.mpr
        ⟨c, mem_highCubes.mpr ⟨hcC, by dsimp [c]; omega⟩, (P.x, P.y - 1, 1), hmove, hnn', hpot⟩))
    · have hcyc : IsFourCycle c (P.x, P.y, 0) (P.x, P.y - 1, 0) (P.x, P.y - 1, 1) := by
        rw [isFourCycle_iff]
        refine ⟨by simp [c], by simp, ?_, ?_, ?_, ?_⟩
        · rw [gridAdj_iff]; dsimp [c]; ring_nf; norm_num
        · rw [gridAdj_iff]; dsimp; ring_nf; norm_num
        · rw [gridAdj_iff]; dsimp; ring_nf; norm_num
        · rw [gridAdj_iff]; dsimp [c]; ring_nf; norm_num
      have hmove : IsMove C c (P.x, P.y - 1, 0) :=
        isMove_iff.mpr ⟨Or.inr (isConvexTransition_iff.mpr
          ⟨hcC, hbf, (P.x, P.y, 0), (P.x, P.y - 1, 1), hcyc, hbelow_mem, hnot_front⟩),
          herase1_conn⟩
      have hnn' : IsNonneg (applyMove C c (P.x, P.y - 1, 0)) := by
        rw [isNonneg_iff]; intro d hd
        rcases mem_applyMove.mp hd with rfl | ⟨_, hdC⟩
        · dsimp; omega
        · exact hnn.mem hdC
      have hpot : configPotential (applyMove C c (P.x, P.y - 1, 0)) < configPotential C := by
        have hdiff := configPotential_applyMove hcC hbf
        have hltp : cubePotential (P.x, P.y - 1, 0) < cubePotential c := by
          simpa [c] using cubePotential_dec_y_dec_z hx_nn hypos (le_refl (1 : ℤ))
        omega
      exact hnoF (appliesF_iff.mpr (appliesFWith_iff.mpr
        ⟨c, mem_highCubes.mpr ⟨hcC, by dsimp [c]; omega⟩, (P.x, P.y - 1, 0), hmove, hnn', hpot⟩))
  exact ⟨by rw [hPsingle, hx0, hy0, hzb1], by simpa [hx0, hy0] using hbelow_mem⟩

/-- **Corollary 4** (unlabeled, `main.tex:379-381`): If a nontrivial valid nonnegative instance
$\C$ does not admit any move of type (f) (`enum:pillar_g`), then $\C_{>0}$ has at most one
connected component consisting of a single pillar. -/
theorem corollary_at_most_one_single_pillar_component {C : Finset Coord} (hval : IsValidConfig C)
    (hnoF : ¬ AppliesF C) {H₁ H₂ : HighComp C}
    (h₁ : ∃ P₁ : Subpillar, highCompCubes C H₁ = P₁.cubes)
    (h₂ : ∃ P₂ : Subpillar, highCompCubes C H₂ = P₂.cubes) :
    H₁ = H₂ := by
  obtain ⟨P₁, hP₁⟩ := h₁
  obtain ⟨P₂, hP₂⟩ := h₂
  have h1 := (lemma_single_pillar_component hval hnoF H₁ hP₁).1
  have h2 := (lemma_single_pillar_component hval hnoF H₂ hP₂).1
  have hm₁ : (0, 0, 1) ∈ highCompCubes C H₁ := by rw [hP₁, h1]; exact Finset.mem_singleton_self _
  have hm₂ : (0, 0, 1) ∈ highCompCubes C H₂ := by rw [hP₂, h2]; exact Finset.mem_singleton_self _
  obtain ⟨_, heq₁⟩ := mem_highCompCubes_iff.mp hm₁
  obtain ⟨_, heq₂⟩ := mem_highCompCubes_iff.mp hm₂
  exact heq₁.symm.trans heq₂

/-- If a valid nonnegative configuration admits neither (a)–(e) nor (f), then every non-cut pillar
of `C` starts at `z = 0` (`main.tex:422`). -/
theorem all_nonCut_pillars_start_zero {C : Finset Coord} (hval : IsValidConfig C)
    (hnoAE : ¬ AdmitsAtoE C) (hnoF : ¬ AppliesF C)
    {P : Subpillar} (hP : IsMaxSubpillar C P) (hPnc : IsNonCutSet C P.cubes) :
    P.zb = 0 := by
  by_cases hadj : ∃ P' : Subpillar, IsSideAdjSubpillar C P P'
  · obtain ⟨P', hP'⟩ := hadj
    exact (nonCut_pillar_adj_start_zero hval.nonneg hnoAE hP hPnc hP').2
  · have hCeq : C = P.cubes := by
      by_contra hne
      have hne_sdiff : (C \ P.cubes).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hP.subset)
      obtain ⟨q, hq⟩ := hne_sdiff
      obtain ⟨hqC, hqnotP⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨w⟩ := hval.connected.preconnected ⟨(P.x, P.y, P.zb), hP.subset P.bottom_mem_cubes⟩
        ⟨q, hqC⟩
      have hex : ∀ {u v : ↥C} (p : (configGraph C).Walk u v),
          u.1 ∈ P.cubes → v.1 ∉ P.cubes → SetsAdj P.cubes (C \ P.cubes) := by
        intro u v p
        induction p with
        | nil => intro hu hv; exact (hv hu).elim
        | @cons u₁ u₂ u₃ hstep _ ih =>
          intro hu₁ hv
          by_cases hu₂ : u₂.1 ∈ P.cubes
          · exact ih hu₂ hv
          · exact setsAdj_iff.mpr ⟨u₁.1, hu₁, u₂.1, Finset.mem_sdiff.mpr ⟨u₂.2, hu₂⟩,
              (configGraph_adj u₁ u₂).mp hstep⟩
      obtain ⟨u, huP, v, hv, huv⟩ := setsAdj_iff.mp (hex w P.bottom_mem_cubes hqnotP)
      obtain ⟨hvC, hvnotP⟩ := Finset.mem_sdiff.mp hv
      let P' := pillarOf C v hvC
      have hP'p : IsMaxSubpillar C P' := pillarOf_isPillar hvC
      have hP'ne : P ≠ P' := fun heq ↦ hvnotP (heq ▸ mem_pillarOf hvC)
      have hsets : SetsAdj P.cubes P'.cubes := setsAdj_iff.mpr ⟨u, huP, v, mem_pillarOf hvC, huv⟩
      have hside := (setsAdj_pillars_iff hP hP'p hP'ne).mp hsets |>.1
      exact hadj ⟨P', isSideAdjPillar_iff.mpr ⟨hP'p, hside, hsets⟩⟩
    have hzb_nn : 0 ≤ P.zb := (hval.nonneg.mem (hP.subset P.bottom_mem_cubes)).2.2
    by_contra hzb_ne
    have hzb_pos : 0 < P.zb := by omega
    have hhigh_eq : highCubes C = P.cubes := by
      ext c
      rw [mem_highCubes, hCeq]
      constructor
      · exact fun h ↦ h.1
      · intro hc
        have hcz := ((Subpillar.mem_cubes_iff P c).mp hc).2.2.1
        exact ⟨hc, by omega⟩
    have hc0 : (P.x, P.y, P.zb) ∈ highCubes C := hhigh_eq ▸ P.bottom_mem_cubes
    let H : HighComp C := (configGraph (highCubes C)).connectedComponentMk ⟨_, hc0⟩
    have hH : highCompCubes C H = P.cubes := by
      ext c
      rw [mem_highCompCubes_iff]
      constructor
      · rintro ⟨hc, _⟩; exact hhigh_eq ▸ hc
      · intro hc
        refine ⟨hhigh_eq ▸ hc, SimpleGraph.ConnectedComponent.eq.mpr ?_⟩
        have hconn_high : IsConnected (highCubes C) := by
          rw [hhigh_eq]; exact isConnected_subpillar P
        exact hconn_high.preconnected _ _
    have hsingle := (lemma_single_pillar_component hval hnoF H hH).1
    have hcard := hval.two_le_card
    rw [hCeq, hsingle, Finset.card_singleton] at hcard
    omega

end

end Papers.arxiv_2312_15096
