module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ákos G. Horváth, "The bridge between
   Desargues' and Pappus' theorems", arXiv:2305.08859 (v1), https://arxiv.org/abs/2305.08859v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08859.Defs

/-!
# Desargues' Theorem and Its Specializations

This module proves the implications and equivalences among Desargues' theorem and its
specializations in a projective plane, following Ákos G. Horváth, *"The bridge between Desargues'
and Pappus' theorems"* (`arXiv:2305.08859v1`), under standard Lean axioms.

## Main results

- `desarguesForward_iff_converse`: Equivalence of the forward and converse forms of Desargues'
  theorem.
- `hd_implies_ld` and `hd_iff_desarguesForward`: Homologue-Desargues implies Little-Desargues and
  is therefore equivalent to full forward Desargues.
- `wld_implies_cwld` and `wld_swap_axis`: Weak Little-Desargues implies its converse and the
  swapped-axis form.
- `ld_iff_wd`, `ld_iff_cd`, and `wd_iff_cd`: Equivalence of Little-Desargues, Weak Desargues, and
  Collapsing Desargues.
-/

public section

namespace Papers.arxiv_2305_08859

open Configuration

section BasicImplications

variable {P L : Type*} [Membership P L]

/-- Forward Desargues' theorem immediately implies the Homologue-Desargues theorem. -/
theorem desargues_implies_hd : DesarguesForward P L → HomologueDesargues P L :=
  fun hD A B C A' B' C' S X Y Z h hi _ ↦ hD A B C A' B' C' S X Y Z h hi

/-- Forward Desargues' theorem immediately implies the Little-Desargues theorem. -/
theorem desargues_implies_ld : DesarguesForward P L → LittleDesargues P L :=
  fun hD A B C A' B' C' S X Y Z h hi _ ↦ hD A B C A' B' C' S X Y Z h hi

/-- The Little-Desargues theorem immediately implies the Weak Little-Desargues theorem. -/
theorem ld_implies_wld : LittleDesargues P L → WeakLittleDesargues P L :=
  fun hLD A B C A' B' C' S X Y Z h hi hSXY _ ↦ hLD A B C A' B' C' S X Y Z h hi hSXY

/-- Transport line membership along a point equality. -/
private lemma mem_of_eq {p q : P} {l : L} (h : p = q) (hp : p ∈ l) : q ∈ l :=
  h ▸ hp

end BasicImplications

section ProjectivePlaneDesargues

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]

/-- In a perspective triangle pair, recentering from `S` to `A'` produces a third side
intersection `W = XY ∩ B'C'` whose collinearity with `B, C` implies collinearity of `X, Y, Z`. -/
private lemma recenter_inter {A B C A' B' C' S X Y Z : P}
    (h : IsPerspectiveTrianglePair L A B C A' B' C' S)
    (hi : IsSideIntersections L A B C A' B' C' X Y Z) :
    ∃ W : P, IsSideIntersections L A X Y S B' C' B C W ∧
      (CollinearTriple L B C W → CollinearTriple L X Y Z) := by
  have _ : Nontrivial P := ProjectivePlane.nontrivial_points (L := L)
  have hr := h.recenter hi
  have hxy : X ≠ Y := h.inter_ne_inter₁₂ hi
  have hne : join (L := L) hxy ≠ join (L := L) h.tri₂.ne₂₃ :=
    hr.swap₁₂.swap₂₃.side_ne_side hxy h.tri₂.ne₂₃
  refine ⟨meet hne,
    ⟨hi.x_ab.swap₂₃, h.persp.2.1.rotateRight.swap₂₃,
     hi.y_ac.swap₂₃, h.persp.2.2.rotateRight.swap₂₃,
     (collinearTriple_iff_mem_join hxy).mpr (mem_meet_left hne),
     (collinearTriple_iff_mem_join h.tri₂.ne₂₃).mpr (mem_meet_right hne)⟩,
    fun hBCW ↦ ?_⟩
  have hbc_ne : join (L := L) h.tri₁.ne₂₃ ≠ join (L := L) h.tri₂.ne₂₃ :=
    h.swap₁₂.swap₂₃.side_ne_side h.tri₁.ne₂₃ h.tri₂.ne₂₃
  have hWZ : meet (P := P) hne = Z :=
    point_eq_of_mem_mem hbc_ne
      ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mp hBCW)
      ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mp hi.z_bc)
      (mem_meet_right hne)
      ((collinearTriple_iff_mem_join h.tri₂.ne₂₃).mp hi.z_b'c')
  exact hWZ ▸ (collinearTriple_iff_mem_join hxy).mpr (mem_meet_left hne)

/-- From an axially perspective pair `(A, B, C)` and `(A', B', C')` with side intersections
`X, Y, Z`, the triangles `(A, A', Y)` and `(B, B', Z)` are perspective from `X`. -/
private lemma axial_to_perspective {A B C A' B' C' X Y Z : P}
    (h : IsAxialTrianglePair L A B C A' B' C' X Y Z) :
    IsPerspectiveTrianglePair L A A' Y B B' Z X := by
  have _ : Nontrivial P := ProjectivePlane.nontrivial_points (L := L)
  have hnot_aa'y : IsTriangle L A A' Y := by
    intro hcol
    have hY_ac : Y ∈ join (L := L) h.tri₁.ne₁₃ :=
      (collinearTriple_iff_mem_join h.tri₁.ne₁₃).mp h.inters.y_ac
    have hA'_ac : A' ∈ join (L := L) h.tri₁.ne₁₃ :=
      mem_of_collinearTriple h.y_ne_a.symm hcol.swap₂₃ (mem_join_left h.tri₁.ne₁₃) hY_ac
    have hC'_ac : C' ∈ join (L := L) h.tri₁.ne₁₃ :=
      mem_of_collinearTriple h.y_ne_a'.symm h.inters.y_a'c'.swap₂₃ hA'_ac hY_ac
    rcases h.side_ac_ne with hna' | hnc'
    · exact hna' ((collinearTriple_iff_mem_join h.tri₁.ne₁₃).mpr hA'_ac)
    · exact hnc' ((collinearTriple_iff_mem_join h.tri₁.ne₁₃).mpr hC'_ac)
  have hnot_bb'z : IsTriangle L B B' Z := by
    intro hcol
    have hZ_bc : Z ∈ join (L := L) h.tri₁.ne₂₃ :=
      (collinearTriple_iff_mem_join h.tri₁.ne₂₃).mp h.inters.z_bc
    have hB'_bc : B' ∈ join (L := L) h.tri₁.ne₂₃ :=
      mem_of_collinearTriple h.z_ne_b.symm hcol.swap₂₃ (mem_join_left h.tri₁.ne₂₃) hZ_bc
    have hC'_bc : C' ∈ join (L := L) h.tri₁.ne₂₃ :=
      mem_of_collinearTriple h.z_ne_b'.symm h.inters.z_b'c'.swap₂₃ hB'_bc hZ_bc
    rcases h.side_bc_ne with hnb' | hnc'
    · exact hnb' ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mpr hB'_bc)
    · exact hnc' ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mpr hC'_bc)
  refine
    { tri₁ := hnot_aa'y
      tri₂ := hnot_bb'z
      persp := ⟨h.inters.x_ab, h.inters.x_a'b', h.axis.rotateLeft⟩
      center_ne_a := h.x_ne_a
      center_ne_b := h.x_ne_a'
      center_ne_c := h.x_ne_y
      center_ne_a' := h.x_ne_b
      center_ne_b' := h.x_ne_b'
      center_ne_c' := h.x_ne_z
      ne_a := h.tri₁.ne₁₂
      ne_b := h.tri₂.ne₁₂
      ne_c := h.y_ne_z
      ray_ab := ?_
      ray_ac := ?_
      ray_bc := ?_ }
  · intro hcol
    have hX_ab : X ∈ join (L := L) h.tri₁.ne₁₂ :=
      (collinearTriple_iff_mem_join h.tri₁.ne₁₂).mp h.inters.x_ab
    have hA'_ab : A' ∈ join (L := L) h.tri₁.ne₁₂ :=
      mem_of_collinearTriple h.x_ne_a hcol hX_ab (mem_join_left h.tri₁.ne₁₂)
    have hB'_ab : B' ∈ join (L := L) h.tri₁.ne₁₂ :=
      mem_of_collinearTriple h.x_ne_a'.symm h.inters.x_a'b'.swap₂₃ hA'_ab hX_ab
    rcases h.side_ab_ne with hna' | hnb'
    · exact hna' ((collinearTriple_iff_mem_join h.tri₁.ne₁₂).mpr hA'_ab)
    · exact hnb' ((collinearTriple_iff_mem_join h.tri₁.ne₁₂).mpr hB'_ab)
  · intro hcol
    have hX_ab : X ∈ join (L := L) h.tri₁.ne₁₂ :=
      (collinearTriple_iff_mem_join h.tri₁.ne₁₂).mp h.inters.x_ab
    have hY_ab : Y ∈ join (L := L) h.tri₁.ne₁₂ :=
      mem_of_collinearTriple h.x_ne_a hcol hX_ab (mem_join_left h.tri₁.ne₁₂)
    have hC_ab : C ∈ join (L := L) h.tri₁.ne₁₂ :=
      mem_of_collinearTriple h.y_ne_a.symm h.inters.y_ac.swap₂₃ (mem_join_left h.tri₁.ne₁₂) hY_ab
    exact h.tri₁ ((collinearTriple_iff_mem_join h.tri₁.ne₁₂).mpr hC_ab)
  · intro hcol
    have hX_a'b' : X ∈ join (L := L) h.tri₂.ne₁₂ :=
      (collinearTriple_iff_mem_join h.tri₂.ne₁₂).mp h.inters.x_a'b'
    have hY_a'b' : Y ∈ join (L := L) h.tri₂.ne₁₂ :=
      mem_of_collinearTriple h.x_ne_a' hcol hX_a'b' (mem_join_left h.tri₂.ne₁₂)
    have hC'_a'b' : C' ∈ join (L := L) h.tri₂.ne₁₂ :=
      mem_of_collinearTriple h.y_ne_a'.symm h.inters.y_a'c'.swap₂₃
        (mem_join_left h.tri₂.ne₁₂) hY_a'b'
    exact h.tri₂ ((collinearTriple_iff_mem_join h.tri₂.ne₁₂).mpr hC'_a'b')

/-- From a perspective triangle pair `(A, B, C) ~_S (A', B', C')` with side intersections
`X, Y, Z`, the triangles `(X, B, B')` and `(Y, C, C')` form an axially perspective pair with
side intersections `A, A', S`. -/
private lemma perspective_to_axial {A B C A' B' C' S X Y Z : P}
    (h : IsPerspectiveTrianglePair L A B C A' B' C' S)
    (hi : IsSideIntersections L A B C A' B' C' X Y Z) :
    IsAxialTrianglePair L X B B' Y C C' A A' S := by
  have _ : Nontrivial P := ProjectivePlane.nontrivial_points (L := L)
  have hXB : X ≠ B := h.inter_ne_right hi.x_a'b'
  have hXB' : X ≠ B' := h.inter_ne_right' hi.x_ab
  have hYC : Y ≠ C := h.swap₂₃.inter_ne_right hi.y_a'c'
  refine
    { tri₁ := ?_
      tri₂ := ?_
      inters := ⟨hi.x_ab.swap₁₃, hi.y_ac.swap₁₃, hi.x_a'b'.swap₁₃, hi.y_a'c'.swap₁₃,
        h.persp.2.1, h.persp.2.2⟩
      axis := h.persp.1
      ne_a := h.inter_ne_inter₁₂ hi
      ne_b := h.tri₁.ne₂₃
      ne_c := h.tri₂.ne₂₃
      x_ne_y := h.ne_a
      x_ne_z := h.center_ne_a.symm
      y_ne_z := h.center_ne_a'.symm
      side_ab_ne := Or.inr ?_
      side_ac_ne := Or.inr ?_
      side_bc_ne := Or.inl ?_
      x_ne_a := (h.inter_ne_left hi.x_a'b').symm
      x_ne_b := h.tri₁.ne₁₂
      x_ne_a' := (h.swap₂₃.inter_ne_left hi.y_a'c').symm
      x_ne_b' := h.tri₁.ne₁₃
      y_ne_a := (h.inter_ne_left' hi.x_ab).symm
      y_ne_c := h.tri₂.ne₁₂
      y_ne_a' := (h.swap₂₃.inter_ne_left' hi.y_ac).symm
      y_ne_c' := h.tri₂.ne₁₃
      z_ne_b := h.center_ne_b
      z_ne_c := h.center_ne_b'
      z_ne_b' := h.center_ne_c
      z_ne_c' := h.center_ne_c' }
  · intro hcol
    have hX_bb' : X ∈ join (L := L) h.ne_b :=
      (collinearTriple_iff_mem_join h.ne_b).mp hcol.rotateLeft
    have hA_bb' : A ∈ join (L := L) h.ne_b :=
      mem_of_collinearTriple hXB hi.x_ab.swap₁₃ hX_bb' (mem_join_left h.ne_b)
    have hS_bb' : S ∈ join (L := L) h.ne_b :=
      (collinearTriple_iff_mem_join h.ne_b).mp h.persp.2.1
    exact h.ray_ab ⟨join h.ne_b, hS_bb', hA_bb', mem_join_left h.ne_b⟩
  · intro hcol
    have hY_cc' : Y ∈ join (L := L) h.ne_c :=
      (collinearTriple_iff_mem_join h.ne_c).mp hcol.rotateLeft
    have hA_cc' : A ∈ join (L := L) h.ne_c :=
      mem_of_collinearTriple hYC hi.y_ac.swap₁₃ hY_cc' (mem_join_left h.ne_c)
    have hS_cc' : S ∈ join (L := L) h.ne_c :=
      (collinearTriple_iff_mem_join h.ne_c).mp h.persp.2.2
    exact h.ray_ac ⟨join h.ne_c, hS_cc', hA_cc', mem_join_left h.ne_c⟩
  · intro hcol
    have hX_ab : X ∈ join (L := L) h.tri₁.ne₁₂ :=
      (collinearTriple_iff_mem_join h.tri₁.ne₁₂).mp hi.x_ab
    have hC_ab : C ∈ join (L := L) h.tri₁.ne₁₂ :=
      mem_of_collinearTriple hXB hcol hX_ab (mem_join_right h.tri₁.ne₁₂)
    exact h.tri₁ ((collinearTriple_iff_mem_join h.tri₁.ne₁₂).mpr hC_ab)
  · intro hcol
    have hX_a'b' : X ∈ join (L := L) h.tri₂.ne₁₂ :=
      (collinearTriple_iff_mem_join h.tri₂.ne₁₂).mp hi.x_a'b'
    have hC'_a'b' : C' ∈ join (L := L) h.tri₂.ne₁₂ :=
      mem_of_collinearTriple hXB' hcol hX_a'b' (mem_join_right h.tri₂.ne₁₂)
    exact h.tri₂ ((collinearTriple_iff_mem_join h.tri₂.ne₁₂).mpr hC'_a'b')
  · intro hcol
    have hC_bb' : C ∈ join (L := L) h.ne_b :=
      (collinearTriple_iff_mem_join h.ne_b).mp hcol
    have hS_bb' : S ∈ join (L := L) h.ne_b :=
      (collinearTriple_iff_mem_join h.ne_b).mp h.persp.2.1
    exact h.ray_bc ⟨join h.ne_b, hS_bb', mem_join_left h.ne_b, hC_bb'⟩

/-- In a projective plane, the forward and converse forms of Desargues' theorem are equivalent. -/
theorem desarguesForward_iff_converse : DesarguesForward P L ↔ DesarguesConverse P L := by
  have _ : Nontrivial P := ProjectivePlane.nontrivial_points (L := L)
  constructor
  · intro hD A B C A' B' C' X Y Z h
    have hp := axial_to_perspective h
    have hne : join (L := L) h.ne_a ≠ join (L := L) h.ne_b :=
      hp.side_ne_side h.ne_a h.ne_b
    let S : P := meet hne
    have hAA'S : CollinearTriple L A A' S :=
      (collinearTriple_iff_mem_join h.ne_a).mpr (mem_meet_left hne)
    have hBB'S : CollinearTriple L B B' S :=
      (collinearTriple_iff_mem_join h.ne_b).mpr (mem_meet_right hne)
    have hi' : IsSideIntersections L A A' Y B B' Z S C C' :=
      ⟨hAA'S, hBB'S, h.inters.y_ac.swap₂₃, h.inters.z_bc.swap₂₃,
       h.inters.y_a'c'.swap₂₃, h.inters.z_b'c'.swap₂₃⟩
    have hSCC' : CollinearTriple L S C C' := hD A A' Y B B' Z X S C C' hp hi'
    exact ⟨S, hAA'S, hBB'S, hSCC'.rotateLeft⟩
  · intro hC A B C A' B' C' S X Y Z h hi
    obtain ⟨O, hXYO, hBCO, hB'C'O⟩ := hC X B B' Y C C' A A' S (perspective_to_axial h hi)
    have hbc_ne : join (L := L) h.tri₁.ne₂₃ ≠ join (L := L) h.tri₂.ne₂₃ :=
      h.swap₁₂.swap₂₃.side_ne_side h.tri₁.ne₂₃ h.tri₂.ne₂₃
    have hOZ : O = Z :=
      point_eq_of_mem_mem hbc_ne
        ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mp hBCO)
        ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mp hi.z_bc)
        ((collinearTriple_iff_mem_join h.tri₂.ne₂₃).mp hB'C'O)
        ((collinearTriple_iff_mem_join h.tri₂.ne₂₃).mp hi.z_b'c')
    exact hOZ ▸ hXYO

/-- Homologue-Desargues implies Little-Desargues. -/
theorem hd_implies_ld : HomologueDesargues P L → LittleDesargues P L := by
  have _ : Nontrivial P := ProjectivePlane.nontrivial_points (L := L)
  intro hHD A B C A' B' C' S X Y Z h hi _
  by_cases h1 : CollinearTriple L A' B C
  · by_cases h2 : CollinearTriple L C' B A
    · by_cases h3 : CollinearTriple L B' A C
      · by_cases h4 : CollinearTriple L A B' C'
        · exfalso
          have hAB' : A ≠ B' := by
            intro rfl
            exact h.ray_ab h.persp.2.1.rotateRight.swap₂₃
          have hAC' : A ≠ C' := by
            intro rfl
            exact h.ray_ac h.persp.2.2.rotateRight.swap₂₃
          have hB'_ac : B' ∈ join (L := L) h.tri₁.ne₁₃ :=
            (collinearTriple_iff_mem_join h.tri₁.ne₁₃).mp h3.rotateLeft
          have hC'_ac : C' ∈ join (L := L) h.tri₁.ne₁₃ :=
            mem_of_collinearTriple hAB' h4 (mem_join_left h.tri₁.ne₁₃) hB'_ac
          have hC'_ab : C' ∈ join (L := L) h.tri₁.ne₁₂ :=
            (collinearTriple_iff_mem_join h.tri₁.ne₁₂).mp h2.swap₁₃
          have hne_ab_ac : join (L := L) h.tri₁.ne₁₂ ≠ join (L := L) h.tri₁.ne₁₃ := by
            intro heq
            exact h.tri₁ ((collinearTriple_iff_mem_join h.tri₁.ne₁₂).mpr
              (heq ▸ mem_join_right h.tri₁.ne₁₃))
          have hC'A : C' = A :=
            point_eq_of_mem_mem hne_ab_ac hC'_ab (mem_join_left h.tri₁.ne₁₂)
              hC'_ac (mem_join_left h.tri₁.ne₁₃)
          exact hAC' hC'A.symm
        · obtain ⟨W, hiW, hW⟩ := recenter_inter h.symm hi.symm
          exact hW (hHD A' X Y S B C A B' C' W (h.symm.recenter hi.symm) hiW h4)
      · obtain ⟨W, hiW, hW⟩ := recenter_inter h.swap₁₂ hi.swap₁₂
        exact (hW (hHD B X Z S A' C' B' A C W (h.swap₁₂.recenter hi.swap₁₂) hiW h3)).swap₂₃
    · obtain ⟨W, hiW, hW⟩ := recenter_inter h.swap₁₃ hi.swap₁₃
      exact (hW (hHD C Z Y S B' A' C' B A W (h.swap₁₃.recenter hi.swap₁₃) hiW h2)).swap₁₃
  · obtain ⟨W, hiW, hW⟩ := recenter_inter h hi
    exact hW (hHD A X Y S B' C' A' B C W (h.recenter hi) hiW h1)

/-- Homologue-Desargues is equivalent to forward Desargues' theorem. -/
theorem hd_iff_desarguesForward : HomologueDesargues P L ↔ DesarguesForward P L := by
  refine ⟨fun hHD A B C A' B' C' S X Y Z h hi ↦ ?_, desargues_implies_hd⟩
  by_cases hSXY : CollinearTriple L S X Y
  · exact hd_implies_ld hHD A B C A' B' C' S X Y Z h hi hSXY
  · exact hHD A B C A' B' C' S X Y Z h hi hSXY

/-- Weak Little-Desargues implies Converse Weak Little-Desargues. -/
theorem wld_implies_cwld : WeakLittleDesargues P L → ConverseWeakLittleDesargues P L := by
  have _ : Nontrivial P := ProjectivePlane.nontrivial_points (L := L)
  intro hWLD A B C A' B' C' S X Y Z htri₁ htri₂ hSA hSB hSC hSA' hSB' hSC'
    hAA' hBB' _ hSAA' hSBB' hray_ab hi hs hA'BC
  by_cases hSCC' : CollinearTriple L S C C'
  · exact hSCC'
  exfalso
  obtain ⟨s, hSs, hXs, hYs, hZs⟩ := hs
  have hA'C : A' ≠ C := by
    intro hEq
    subst hEq
    have hY_eq : Y = A' := by
      by_contra hYA'
      have hA_sc : A ∈ join (L := L) hSC :=
        (collinearTriple_iff_mem_join hSC).mp hSAA'.swap₂₃
      have hY_sc : Y ∈ join (L := L) hSC :=
        mem_of_collinearTriple htri₁.ne₁₃ hi.y_ac hA_sc (mem_join_right hSC)
      have hC'_sc : C' ∈ join (L := L) hSC :=
        mem_of_collinearTriple (Ne.symm hYA') hi.y_a'c'.swap₂₃ (mem_join_right hSC) hY_sc
      exact hSCC' ((collinearTriple_iff_mem_join hSC).mpr hC'_sc)
    have hs_eq : s = join (L := L) hSA' :=
      eq_join_of_mem hSA' hSs (hY_eq ▸ hYs)
    have hA_s : A ∈ s := hs_eq ▸ (collinearTriple_iff_mem_join hSA').mp hSAA'.swap₂₃
    by_cases hXA : X = A
    · have hA_a'b' : A ∈ join (L := L) htri₂.ne₁₂ :=
        (collinearTriple_iff_mem_join htri₂.ne₁₂).mp (hXA ▸ hi.x_a'b')
      have hS_a'b' : S ∈ join (L := L) htri₂.ne₁₂ :=
        mem_of_collinearTriple hAA' hSAA'.rotateLeft hA_a'b' (mem_join_left htri₂.ne₁₂)
      have hB_a'b' : B ∈ join (L := L) htri₂.ne₁₂ :=
        mem_of_collinearTriple hSB' hSBB'.swap₂₃ hS_a'b' (mem_join_right htri₂.ne₁₂)
      exact hray_ab ⟨join htri₂.ne₁₂, hS_a'b', hA_a'b', hB_a'b'⟩
    · have hB_s : B ∈ s := mem_of_collinearTriple (Ne.symm hXA) hi.x_ab.swap₂₃ hA_s hXs
      exact hray_ab ⟨s, hSs, hA_s, hB_s⟩
  have hray_ac : ¬ CollinearTriple L S A C := by
    intro hcol
    have hA'_sa : A' ∈ join (L := L) hSA :=
      (collinearTriple_iff_mem_join hSA).mp hSAA'
    have hC_sa : C ∈ join (L := L) hSA :=
      (collinearTriple_iff_mem_join hSA).mp hcol
    have hB_sa : B ∈ join (L := L) hSA :=
      mem_of_collinearTriple hA'C hA'BC.swap₂₃ hA'_sa hC_sa
    exact hray_ab ((collinearTriple_iff_mem_join hSA).mpr hB_sa)
  have hray_bc : ¬ CollinearTriple L S B C := by
    intro hcol
    have hS_bc : S ∈ join (L := L) htri₁.ne₂₃ :=
      (collinearTriple_iff_mem_join htri₁.ne₂₃).mp hcol.rotateLeft
    have hA'_bc : A' ∈ join (L := L) htri₁.ne₂₃ :=
      (collinearTriple_iff_mem_join htri₁.ne₂₃).mp hA'BC.rotateLeft
    have hA_bc : A ∈ join (L := L) htri₁.ne₂₃ :=
      mem_of_collinearTriple hSA' hSAA'.swap₂₃ hS_bc hA'_bc
    exact htri₁ ⟨join htri₁.ne₂₃, hA_bc, mem_join_left htri₁.ne₂₃, mem_join_right htri₁.ne₂₃⟩
  have hne_SC_A'C' : join (L := L) hSC ≠ join (L := L) htri₂.ne₁₃ := by
    intro heq
    exact hSCC' ((collinearTriple_iff_mem_join hSC).mpr (heq ▸ mem_join_right htri₂.ne₁₃))
  let C₁ : P := meet hne_SC_A'C'
  have hC₁_SC : C₁ ∈ join (L := L) hSC := mem_meet_left hne_SC_A'C'
  have hC₁_A'C' : C₁ ∈ join (L := L) htri₂.ne₁₃ := mem_meet_right hne_SC_A'C'
  have hC₁_ne_A' : C₁ ≠ A' := by
    intro hEq
    have hA'_sc : A' ∈ join (L := L) hSC := hEq ▸ hC₁_SC
    have hA_sc : A ∈ join (L := L) hSC :=
      mem_of_collinearTriple hSA' hSAA'.swap₂₃ (mem_join_left hSC) hA'_sc
    exact hray_ac ⟨join hSC, mem_join_left hSC, hA_sc, mem_join_right hSC⟩
  have hC₁_ne_S : C₁ ≠ S := by
    intro hEq
    have hS_a'c' : S ∈ join (L := L) htri₂.ne₁₃ := hEq ▸ hC₁_A'C'
    have hA_a'c' : A ∈ join (L := L) htri₂.ne₁₃ :=
      mem_of_collinearTriple hSA' hSAA'.swap₂₃ hS_a'c' (mem_join_left htri₂.ne₁₃)
    have hne_ac : join (L := L) htri₁.ne₁₃ ≠ join (L := L) htri₂.ne₁₃ := by
      intro heq
      have hC_a'c' : C ∈ join (L := L) htri₂.ne₁₃ := heq ▸ mem_join_right htri₁.ne₁₃
      exact hray_ac ⟨join htri₂.ne₁₃, hS_a'c', hA_a'c', hC_a'c'⟩
    have hYA : Y = A :=
      point_eq_of_mem_mem hne_ac
        ((collinearTriple_iff_mem_join htri₁.ne₁₃).mp hi.y_ac) (mem_join_left htri₁.ne₁₃)
        ((collinearTriple_iff_mem_join htri₂.ne₁₃).mp hi.y_a'c') hA_a'c'
    have hs_eq : s = join (L := L) hSA := eq_join_of_mem hSA hSs (hYA ▸ hYs)
    have hA'_s : A' ∈ s := hs_eq ▸ (collinearTriple_iff_mem_join hSA).mp hSAA'
    have hs_ne_bc : s ≠ join (L := L) htri₁.ne₂₃ := by
      intro heq
      exact htri₁ ⟨join htri₁.ne₂₃, heq ▸ (hYA ▸ hYs),
        mem_join_left htri₁.ne₂₃, mem_join_right htri₁.ne₂₃⟩
    have hZA' : Z = A' :=
      point_eq_of_mem_mem hs_ne_bc hZs hA'_s
        ((collinearTriple_iff_mem_join htri₁.ne₂₃).mp hi.z_bc)
        ((collinearTriple_iff_mem_join htri₁.ne₂₃).mp hA'BC.rotateLeft)
    exact htri₂ (hZA' ▸ hi.z_b'c').rotateRight
  have hC₁_ne_C : C₁ ≠ C := by
    intro hEq
    have hC_a'c' : C ∈ join (L := L) htri₂.ne₁₃ := hEq ▸ hC₁_A'C'
    have hA'_bc : A' ∈ join (L := L) htri₁.ne₂₃ :=
      (collinearTriple_iff_mem_join htri₁.ne₂₃).mp hA'BC.rotateLeft
    have ha'c'_eq_bc : join (L := L) htri₂.ne₁₃ = join (L := L) htri₁.ne₂₃ :=
      line_eq_of_mem_mem hA'C (mem_join_left htri₂.ne₁₃) hC_a'c'
        hA'_bc (mem_join_right htri₁.ne₂₃)
    have hne_ac_bc : join (L := L) htri₁.ne₁₃ ≠ join (L := L) htri₁.ne₂₃ := by
      intro heq
      exact htri₁ ((collinearTriple_iff_mem_join htri₁.ne₂₃).mpr
        (heq ▸ mem_join_left htri₁.ne₁₃)).rotateRight
    have hYC : Y = C :=
      point_eq_of_mem_mem hne_ac_bc
        ((collinearTriple_iff_mem_join htri₁.ne₁₃).mp hi.y_ac) (mem_join_right htri₁.ne₁₃)
        (ha'c'_eq_bc ▸ (collinearTriple_iff_mem_join htri₂.ne₁₃).mp hi.y_a'c')
        (mem_join_right htri₁.ne₂₃)
    have hne_bc_b'c' : join (L := L) htri₁.ne₂₃ ≠ join (L := L) htri₂.ne₂₃ := by
      intro heq
      have hB'_a'c' : B' ∈ join (L := L) htri₂.ne₁₃ :=
        ha'c'_eq_bc.symm ▸ heq ▸ mem_join_left htri₂.ne₂₃
      exact htri₂ ⟨join htri₂.ne₁₃, mem_join_left htri₂.ne₁₃, hB'_a'c',
        mem_join_right htri₂.ne₁₃⟩
    have hC'_bc : C' ∈ join (L := L) htri₁.ne₂₃ := ha'c'_eq_bc ▸ mem_join_right htri₂.ne₁₃
    have hZC' : Z = C' :=
      point_eq_of_mem_mem hne_bc_b'c'
        ((collinearTriple_iff_mem_join htri₁.ne₂₃).mp hi.z_bc) hC'_bc
        ((collinearTriple_iff_mem_join htri₂.ne₂₃).mp hi.z_b'c') (mem_join_right htri₂.ne₂₃)
    exact hSCC' ⟨s, hSs, hYC ▸ hYs, hZC' ▸ hZs⟩
  have htri₂₁ : IsTriangle L A' B' C₁ := by
    intro hcol
    have hB'_a'c' : B' ∈ join (L := L) htri₂.ne₁₃ :=
      mem_of_collinearTriple hC₁_ne_A'.symm hcol.swap₂₃ (mem_join_left htri₂.ne₁₃) hC₁_A'C'
    exact htri₂ ⟨join htri₂.ne₁₃, mem_join_left htri₂.ne₁₃, hB'_a'c',
      mem_join_right htri₂.ne₁₃⟩
  have hpersp₁ : IsPerspectiveTrianglePair L A B C A' B' C₁ S :=
    { tri₁ := htri₁
      tri₂ := htri₂₁
      persp := ⟨hSAA'.rotateLeft, hSBB'.rotateLeft,
        ((collinearTriple_iff_mem_join hSC).mpr hC₁_SC).rotateLeft⟩
      center_ne_a := hSA
      center_ne_b := hSB
      center_ne_c := hSC
      center_ne_a' := hSA'
      center_ne_b' := hSB'
      center_ne_c' := hC₁_ne_S.symm
      ne_a := hAA'
      ne_b := hBB'
      ne_c := hC₁_ne_C.symm
      ray_ab := hray_ab
      ray_ac := hray_ac
      ray_bc := hray_bc }
  have hne_bc_b'c₁ : join (L := L) htri₁.ne₂₃ ≠ join (L := L) htri₂₁.ne₂₃ :=
    hpersp₁.swap₁₂.swap₂₃.side_ne_side htri₁.ne₂₃ htri₂₁.ne₂₃
  let Z₁ : P := meet hne_bc_b'c₁
  have hY_a'c₁ : CollinearTriple L A' C₁ Y :=
    ⟨join htri₂.ne₁₃, mem_join_left htri₂.ne₁₃, hC₁_A'C',
      (collinearTriple_iff_mem_join htri₂.ne₁₃).mp hi.y_a'c'⟩
  have hi₁ : IsSideIntersections L A B C A' B' C₁ X Y Z₁ :=
    ⟨hi.x_ab, hi.x_a'b', hi.y_ac, hY_a'c₁,
     (collinearTriple_iff_mem_join htri₁.ne₂₃).mpr (mem_meet_left hne_bc_b'c₁),
     (collinearTriple_iff_mem_join htri₂₁.ne₂₃).mpr (mem_meet_right hne_bc_b'c₁)⟩
  have hXYZ₁ : CollinearTriple L X Y Z₁ :=
    hWLD A B C A' B' C₁ S X Y Z₁ hpersp₁ hi₁ ⟨s, hSs, hXs, hYs⟩ hA'BC
  have hZ₁_s : Z₁ ∈ s :=
    mem_of_collinearTriple (hpersp₁.inter_ne_inter₁₂ hi₁) hXYZ₁ hXs hYs
  have hs_ne_bc : s ≠ join (L := L) htri₁.ne₂₃ := by
    intro heq
    exact hray_bc ((collinearTriple_iff_mem_join htri₁.ne₂₃).mpr (heq ▸ hSs)).rotateRight
  have hZ₁Z : Z₁ = Z :=
    point_eq_of_mem_mem hs_ne_bc hZ₁_s hZs (mem_meet_left hne_bc_b'c₁)
      ((collinearTriple_iff_mem_join htri₁.ne₂₃).mp hi.z_bc)
  have hB'Z : B' ≠ Z := (hpersp₁.swap₁₂.swap₂₃.inter_ne_left' hi₁.z_bc).symm.trans_eq hZ₁Z
  have hC₁_b'z : C₁ ∈ join (L := L) hB'Z := by
    have hZ_b'c₁ : Z ∈ join (L := L) htri₂₁.ne₂₃ := hZ₁Z ▸ mem_meet_right hne_bc_b'c₁
    have hEq : join (L := L) hB'Z = join (L := L) htri₂₁.ne₂₃ :=
      line_eq_of_mem_mem hB'Z (mem_join_left hB'Z) (mem_join_right hB'Z)
        (mem_join_left htri₂₁.ne₂₃) hZ_b'c₁
    exact hEq ▸ mem_join_right htri₂₁.ne₂₃
  have hC'_b'z : C' ∈ join (L := L) hB'Z := by
    have hZ_b'c' : Z ∈ join (L := L) htri₂.ne₂₃ :=
      (collinearTriple_iff_mem_join htri₂.ne₂₃).mp hi.z_b'c'
    have hEq : join (L := L) hB'Z = join (L := L) htri₂.ne₂₃ :=
      line_eq_of_mem_mem hB'Z (mem_join_left hB'Z) (mem_join_right hB'Z)
        (mem_join_left htri₂.ne₂₃) hZ_b'c'
    exact hEq ▸ mem_join_right htri₂.ne₂₃
  have hne_b'z_a'c' : join (L := L) hB'Z ≠ join (L := L) htri₂.ne₁₃ := by
    intro heq
    exact htri₂ ⟨join htri₂.ne₁₃, mem_join_left htri₂.ne₁₃,
      heq ▸ mem_join_left hB'Z, mem_join_right htri₂.ne₁₃⟩
  have hC₁C' : C₁ = C' :=
    point_eq_of_mem_mem hne_b'z_a'c' hC₁_b'z hC'_b'z hC₁_A'C' (mem_join_right htri₂.ne₁₃)
  exact hSCC' ((collinearTriple_iff_mem_join hSC).mpr (hC₁C' ▸ hC₁_SC))

/-- Swapped-axis form of Weak Little-Desargues: collinearity of `S, X, Z` together with
collinearity of `A', B, C` also implies collinearity of `X, Y, Z`. -/
theorem wld_swap_axis (hWLD : WeakLittleDesargues P L)
    (A B C A' B' C' S X Y Z : P)
    (h : IsPerspectiveTrianglePair L A B C A' B' C' S)
    (hi : IsSideIntersections L A B C A' B' C' X Y Z)
    (hSXZ : CollinearTriple L S X Z)
    (hA'BC : CollinearTriple L A' B C) :
    CollinearTriple L X Y Z := by
  have _ : Nontrivial P := ProjectivePlane.nontrivial_points (L := L)
  have hSX : S ≠ X := (h.inter_ne_center hi.x_ab).symm
  let s : L := join hSX
  have hSs : S ∈ s := mem_join_left hSX
  have hXs : X ∈ s := mem_join_right hSX
  have hZs : Z ∈ s := (collinearTriple_iff_mem_join hSX).mp hSXZ
  have hs_ne_ac : s ≠ join (L := L) h.tri₁.ne₁₃ := by
    intro heq
    exact h.ray_ac ((collinearTriple_iff_mem_join h.tri₁.ne₁₃).mpr (heq ▸ hSs)).rotateRight
  let Y₁ : P := meet hs_ne_ac
  have hY₁_s : Y₁ ∈ s := mem_meet_left hs_ne_ac
  have hY₁_ac : Y₁ ∈ join (L := L) h.tri₁.ne₁₃ := mem_meet_right hs_ne_ac
  have hA'_not_ac : A' ∉ join (L := L) h.tri₁.ne₁₃ := by
    intro hmem
    have hS_ac : S ∈ join (L := L) h.tri₁.ne₁₃ :=
      mem_of_collinearTriple h.ne_a h.persp.1 (mem_join_left h.tri₁.ne₁₃) hmem
    exact h.ray_ac ((collinearTriple_iff_mem_join h.tri₁.ne₁₃).mpr hS_ac).rotateRight
  have hA'Y₁ : A' ≠ Y₁ := fun hEq ↦ hA'_not_ac (mem_of_eq hEq.symm hY₁_ac)
  have hne_a'y₁_sc : join (L := L) hA'Y₁ ≠ join (L := L) h.center_ne_c := by
    intro heq
    have hA'_sc : A' ∈ join (L := L) h.center_ne_c := heq ▸ mem_join_left hA'Y₁
    have hA_sc : A ∈ join (L := L) h.center_ne_c :=
      mem_of_collinearTriple h.center_ne_a' h.persp.1.rotateRight.swap₂₃
        (mem_join_left h.center_ne_c) hA'_sc
    exact h.ray_ac ⟨join h.center_ne_c, mem_join_left h.center_ne_c, hA_sc,
      mem_join_right h.center_ne_c⟩
  let C'₁ : P := meet hne_a'y₁_sc
  have hC'₁_a'y₁ : C'₁ ∈ join (L := L) hA'Y₁ := mem_meet_left hne_a'y₁_sc
  have hC'₁_sc : C'₁ ∈ join (L := L) h.center_ne_c := mem_meet_right hne_a'y₁_sc
  have hC'₁_ne_S : C'₁ ≠ S := by
    intro hEq
    have hS_a'y₁ : S ∈ join (L := L) hA'Y₁ := hEq ▸ hC'₁_a'y₁
    have hA_a'y₁ : A ∈ join (L := L) hA'Y₁ :=
      mem_of_collinearTriple h.center_ne_a' h.persp.1.rotateRight.swap₂₃
        hS_a'y₁ (mem_join_left hA'Y₁)
    have hne_a'y₁_ac : join (L := L) hA'Y₁ ≠ join (L := L) h.tri₁.ne₁₃ :=
      fun heq ↦ hA'_not_ac (heq ▸ mem_join_left hA'Y₁)
    have hY₁A : Y₁ = A :=
      point_eq_of_mem_mem hne_a'y₁_ac (mem_join_right hA'Y₁) hA_a'y₁
        hY₁_ac (mem_join_left h.tri₁.ne₁₃)
    have hA_s : A ∈ s := hY₁A ▸ hY₁_s
    have hs_ne_ab : s ≠ join (L := L) h.tri₁.ne₁₂ := by
      intro heq
      exact h.ray_ab ((collinearTriple_iff_mem_join h.tri₁.ne₁₂).mpr (heq ▸ hSs)).rotateRight
    have hXA : X = A :=
      point_eq_of_mem_mem hs_ne_ab hXs hA_s
        ((collinearTriple_iff_mem_join h.tri₁.ne₁₂).mp hi.x_ab) (mem_join_left h.tri₁.ne₁₂)
    exact h.inter_ne_left hi.x_a'b' hXA
  have hC'₁_ne_C : C'₁ ≠ C := by
    intro hEq
    have hC_a'y₁ : C ∈ join (L := L) hA'Y₁ := hEq ▸ hC'₁_a'y₁
    have hne_a'y₁_ac : join (L := L) hA'Y₁ ≠ join (L := L) h.tri₁.ne₁₃ :=
      fun heq ↦ hA'_not_ac (heq ▸ mem_join_left hA'Y₁)
    have hY₁C : Y₁ = C :=
      point_eq_of_mem_mem hne_a'y₁_ac (mem_join_right hA'Y₁) hC_a'y₁
        hY₁_ac (mem_join_right h.tri₁.ne₁₃)
    have hs_ne_bc : s ≠ join (L := L) h.tri₁.ne₂₃ := by
      intro heq
      exact h.ray_bc ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mpr (heq ▸ hSs)).rotateRight
    have hZC : Z = C :=
      point_eq_of_mem_mem hs_ne_bc hZs (hY₁C ▸ hY₁_s)
        ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mp hi.z_bc) (mem_join_right h.tri₁.ne₂₃)
    exact h.swap₁₂.swap₂₃.inter_ne_right hi.z_b'c' hZC
  have hC'₁_ne_A' : C'₁ ≠ A' := by
    intro hEq
    have hA'_sc : A' ∈ join (L := L) h.center_ne_c := mem_of_eq hEq hC'₁_sc
    have hA_sc : A ∈ join (L := L) h.center_ne_c :=
      mem_of_collinearTriple h.center_ne_a' h.persp.1.rotateRight.swap₂₃
        (mem_join_left h.center_ne_c) hA'_sc
    exact h.ray_ac ⟨join h.center_ne_c, mem_join_left h.center_ne_c, hA_sc,
      mem_join_right h.center_ne_c⟩
  have htri₂₁ : IsTriangle L A' B' C'₁ := by
    intro hcol
    have hY₁_a'b' : Y₁ ∈ join (L := L) h.tri₂.ne₁₂ := by
      have hC'₁_a'b' : C'₁ ∈ join (L := L) h.tri₂.ne₁₂ :=
        (collinearTriple_iff_mem_join h.tri₂.ne₁₂).mp hcol
      have hEq : join (L := L) hA'Y₁ = join (L := L) h.tri₂.ne₁₂ :=
        line_eq_of_mem_mem hC'₁_ne_A'.symm (mem_join_left hA'Y₁) hC'₁_a'y₁
          (mem_join_left h.tri₂.ne₁₂) hC'₁_a'b'
      exact hEq ▸ mem_join_right hA'Y₁
    have hs_ne_a'b' : s ≠ join (L := L) h.tri₂.ne₁₂ := by
      intro heq
      exact h.symm.ray_ab ((collinearTriple_iff_mem_join h.tri₂.ne₁₂).mpr (heq ▸ hSs)).rotateRight
    have hY₁X : Y₁ = X :=
      point_eq_of_mem_mem hs_ne_a'b' hY₁_s hXs hY₁_a'b'
        ((collinearTriple_iff_mem_join h.tri₂.ne₁₂).mp hi.x_a'b')
    have hne_ab_ac : join (L := L) h.tri₁.ne₁₂ ≠ join (L := L) h.tri₁.ne₁₃ := by
      intro heq
      exact h.tri₁ ((collinearTriple_iff_mem_join h.tri₁.ne₁₂).mpr
        (heq ▸ mem_join_right h.tri₁.ne₁₃))
    have hXA : X = A :=
      point_eq_of_mem_mem hne_ab_ac
        ((collinearTriple_iff_mem_join h.tri₁.ne₁₂).mp hi.x_ab) (mem_join_left h.tri₁.ne₁₂)
        (hY₁X ▸ hY₁_ac) (mem_join_left h.tri₁.ne₁₃)
    exact h.inter_ne_left hi.x_a'b' hXA
  have hpersp₁ : IsPerspectiveTrianglePair L A B C A' B' C'₁ S :=
    { tri₁ := h.tri₁
      tri₂ := htri₂₁
      persp := ⟨h.persp.1, h.persp.2.1,
        ((collinearTriple_iff_mem_join h.center_ne_c).mpr hC'₁_sc).rotateLeft⟩
      center_ne_a := h.center_ne_a
      center_ne_b := h.center_ne_b
      center_ne_c := h.center_ne_c
      center_ne_a' := h.center_ne_a'
      center_ne_b' := h.center_ne_b'
      center_ne_c' := hC'₁_ne_S.symm
      ne_a := h.ne_a
      ne_b := h.ne_b
      ne_c := hC'₁_ne_C.symm
      ray_ab := h.ray_ab
      ray_ac := h.ray_ac
      ray_bc := h.ray_bc }
  have hne_bc_b'c'₁ : join (L := L) h.tri₁.ne₂₃ ≠ join (L := L) htri₂₁.ne₂₃ :=
    hpersp₁.swap₁₂.swap₂₃.side_ne_side h.tri₁.ne₂₃ htri₂₁.ne₂₃
  let Z₁ : P := meet hne_bc_b'c'₁
  have hY₁_a'c'₁ : CollinearTriple L A' C'₁ Y₁ :=
    ⟨join hA'Y₁, mem_join_left hA'Y₁, hC'₁_a'y₁, mem_join_right hA'Y₁⟩
  have hi₁ : IsSideIntersections L A B C A' B' C'₁ X Y₁ Z₁ :=
    ⟨hi.x_ab, hi.x_a'b',
     (collinearTriple_iff_mem_join h.tri₁.ne₁₃).mpr hY₁_ac, hY₁_a'c'₁,
     (collinearTriple_iff_mem_join h.tri₁.ne₂₃).mpr (mem_meet_left hne_bc_b'c'₁),
     (collinearTriple_iff_mem_join htri₂₁.ne₂₃).mpr (mem_meet_right hne_bc_b'c'₁)⟩
  have hXY₁Z₁ : CollinearTriple L X Y₁ Z₁ :=
    hWLD A B C A' B' C'₁ S X Y₁ Z₁ hpersp₁ hi₁ ⟨s, hSs, hXs, hY₁_s⟩ hA'BC
  have hZ₁_s : Z₁ ∈ s :=
    mem_of_collinearTriple (hpersp₁.inter_ne_inter₁₂ hi₁) hXY₁Z₁ hXs hY₁_s
  have hs_ne_bc : s ≠ join (L := L) h.tri₁.ne₂₃ := by
    intro heq
    exact h.ray_bc ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mpr (heq ▸ hSs)).rotateRight
  have hZ₁Z : Z₁ = Z :=
    point_eq_of_mem_mem hs_ne_bc hZ₁_s hZs (mem_meet_left hne_bc_b'c'₁)
      ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mp hi.z_bc)
  have hB'Z : B' ≠ Z := (h.swap₁₂.swap₂₃.inter_ne_left' hi.z_bc).symm
  have hC'₁_b'c' : C'₁ ∈ join (L := L) h.tri₂.ne₂₃ := by
    have hZ_b'c'₁ : Z ∈ join (L := L) htri₂₁.ne₂₃ := hZ₁Z ▸ mem_meet_right hne_bc_b'c'₁
    have hEq : join (L := L) htri₂₁.ne₂₃ = join (L := L) h.tri₂.ne₂₃ :=
      line_eq_of_mem_mem hB'Z (mem_join_left htri₂₁.ne₂₃) hZ_b'c'₁
        (mem_join_left h.tri₂.ne₂₃) ((collinearTriple_iff_mem_join h.tri₂.ne₂₃).mp hi.z_b'c')
    exact hEq ▸ mem_join_right htri₂₁.ne₂₃
  have hne_b'c'_sc : join (L := L) h.tri₂.ne₂₃ ≠ join (L := L) h.center_ne_c := by
    intro heq
    exact h.symm.ray_bc
      (((collinearTriple_iff_mem_join h.tri₂.ne₂₃).mpr
        (heq.symm ▸ mem_join_left h.center_ne_c)).rotateRight)
  have hC'₁C' : C'₁ = C' :=
    point_eq_of_mem_mem hne_b'c'_sc hC'₁_b'c' (mem_join_right h.tri₂.ne₂₃)
      hC'₁_sc ((collinearTriple_iff_mem_join h.center_ne_c).mp h.persp.2.2.rotateRight)
  have hY₁_a'c' : Y₁ ∈ join (L := L) h.tri₂.ne₁₃ :=
    (collinearTriple_iff_mem_join h.tri₂.ne₁₃).mp (hC'₁C' ▸ hY₁_a'c'₁)
  have hne_ac_a'c' : join (L := L) h.tri₁.ne₁₃ ≠ join (L := L) h.tri₂.ne₁₃ :=
    h.swap₂₃.side_ne_side h.tri₁.ne₁₃ h.tri₂.ne₁₃
  have hY₁Y : Y₁ = Y :=
    point_eq_of_mem_mem hne_ac_a'c' hY₁_ac
      ((collinearTriple_iff_mem_join h.tri₁.ne₁₃).mp hi.y_ac)
      hY₁_a'c' ((collinearTriple_iff_mem_join h.tri₂.ne₁₃).mp hi.y_a'c')
  exact ⟨s, hXs, hY₁Y ▸ hY₁_s, hZs⟩

/-- Little-Desargues is equivalent to Weak Desargues. -/
theorem ld_iff_wd : LittleDesargues P L ↔ WeakDesargues P L := by
  constructor
  · intro hLD A B C A' B' C' S X Y Z h hi hA'BC
    obtain ⟨W, hiW, hW⟩ := recenter_inter h hi
    exact hW (hLD A X Y S B' C' A' B C W (h.recenter hi) hiW hA'BC)
  · intro hWD A B C A' B' C' S X Y Z h hi hSXY
    obtain ⟨W, hiW, hW⟩ := recenter_inter h hi
    exact hW (hWD A X Y S B' C' A' B C W (h.recenter hi) hiW hSXY)

/-- Little-Desargues is equivalent to Collapsing Desargues. -/
theorem ld_iff_cd : LittleDesargues P L ↔ CollapsingDesargues P L := by
  have _ : Nontrivial P := ProjectivePlane.nontrivial_points (L := L)
  constructor
  · intro hLD A B C A' B' C' S X Y Z h hi hAA'Z
    have hYZ : Y ≠ Z := (h.swap₁₃.inter_ne_inter₁₂ hi.swap₁₃).symm
    have hYA : Y ≠ A := h.swap₂₃.inter_ne_left hi.y_a'c'
    have hYC : Y ≠ C := h.swap₂₃.inter_ne_right hi.y_a'c'
    have hYC' : Y ≠ C' := h.swap₂₃.inter_ne_right' hi.y_ac
    have hZB : Z ≠ B := h.swap₁₂.swap₂₃.inter_ne_left hi.z_b'c'
    have hZC : Z ≠ C := h.swap₁₂.swap₂₃.inter_ne_right hi.z_b'c'
    have hZB' : Z ≠ B' := h.swap₁₂.swap₂₃.inter_ne_left' hi.z_bc
    have hZC' : Z ≠ C' := h.swap₁₂.swap₂₃.inter_ne_right' hi.z_bc
    have hne_yz_ab : join (L := L) hYZ ≠ join (L := L) h.tri₁.ne₁₂ := by
      intro heq
      have hY_ab : Y ∈ join (L := L) h.tri₁.ne₁₂ := heq ▸ mem_join_left hYZ
      have hne_ab_ac : join (L := L) h.tri₁.ne₁₂ ≠ join (L := L) h.tri₁.ne₁₃ := by
        intro hEq
        exact h.tri₁ ((collinearTriple_iff_mem_join h.tri₁.ne₁₂).mpr
          (hEq ▸ mem_join_right h.tri₁.ne₁₃))
      exact hYA (point_eq_of_mem_mem hne_ab_ac hY_ab (mem_join_left h.tri₁.ne₁₂)
        ((collinearTriple_iff_mem_join h.tri₁.ne₁₃).mp hi.y_ac) (mem_join_left h.tri₁.ne₁₃))
    let X₁ : P := meet hne_yz_ab
    have hX₁_yz : X₁ ∈ join (L := L) hYZ := mem_meet_left hne_yz_ab
    have hX₁_ab : X₁ ∈ join (L := L) h.tri₁.ne₁₂ := mem_meet_right hne_yz_ab
    have hX₁_ne_Z : X₁ ≠ Z := by
      intro hEq
      have hne_ab_bc : join (L := L) h.tri₁.ne₁₂ ≠ join (L := L) h.tri₁.ne₂₃ := by
        intro heq
        exact h.tri₁ ((collinearTriple_iff_mem_join h.tri₁.ne₁₂).mpr
          (heq ▸ mem_join_right h.tri₁.ne₂₃))
      exact hZB (point_eq_of_mem_mem hne_ab_bc (hEq ▸ hX₁_ab) (mem_join_right h.tri₁.ne₁₂)
        ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mp hi.z_bc) (mem_join_left h.tri₁.ne₂₃))
    have hX₁_ne_B : X₁ ≠ B := by
      intro hEq
      have hB_yz : B ∈ join (L := L) hYZ := hEq ▸ hX₁_yz
      have hEq_yz_bc : join (L := L) hYZ = join (L := L) h.tri₁.ne₂₃ :=
        line_eq_of_mem_mem hZB.symm hB_yz (mem_join_right hYZ)
          (mem_join_left h.tri₁.ne₂₃) ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mp hi.z_bc)
      have hne_ac_bc : join (L := L) h.tri₁.ne₁₃ ≠ join (L := L) h.tri₁.ne₂₃ := by
        intro heq
        exact h.tri₁ ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mpr
          (heq ▸ mem_join_left h.tri₁.ne₁₃)).rotateRight
      exact hYC (point_eq_of_mem_mem hne_ac_bc
        ((collinearTriple_iff_mem_join h.tri₁.ne₁₃).mp hi.y_ac) (mem_join_right h.tri₁.ne₁₃)
        (hEq_yz_bc ▸ mem_join_left hYZ) (mem_join_right h.tri₁.ne₂₃))
    have hX₁_ne_Y : X₁ ≠ Y := by
      intro hEq
      have hY_ab : Y ∈ join (L := L) h.tri₁.ne₁₂ := hEq ▸ hX₁_ab
      have hne_ab_ac : join (L := L) h.tri₁.ne₁₂ ≠ join (L := L) h.tri₁.ne₁₃ := by
        intro heq
        exact h.tri₁ ((collinearTriple_iff_mem_join h.tri₁.ne₁₂).mpr
          (heq ▸ mem_join_right h.tri₁.ne₁₃))
      exact hYA (point_eq_of_mem_mem hne_ab_ac hY_ab (mem_join_left h.tri₁.ne₁₂)
        ((collinearTriple_iff_mem_join h.tri₁.ne₁₃).mp hi.y_ac) (mem_join_left h.tri₁.ne₁₃))
    have htri₁_new : IsTriangle L X₁ B B' := by
      intro hcol
      have hB'_ab : B' ∈ join (L := L) h.tri₁.ne₁₂ :=
        mem_of_collinearTriple hX₁_ne_B hcol hX₁_ab (mem_join_right h.tri₁.ne₁₂)
      have hS_ab : S ∈ join (L := L) h.tri₁.ne₁₂ :=
        mem_of_collinearTriple h.ne_b h.persp.2.1 (mem_join_right h.tri₁.ne₁₂) hB'_ab
      exact h.ray_ab ((collinearTriple_iff_mem_join h.tri₁.ne₁₂).mpr hS_ab).rotateRight
    have htri₂_new : IsTriangle L Y C C' := by
      intro hcol
      have hC'_ac : C' ∈ join (L := L) h.tri₁.ne₁₃ :=
        mem_of_collinearTriple hYC hcol
          ((collinearTriple_iff_mem_join h.tri₁.ne₁₃).mp hi.y_ac) (mem_join_right h.tri₁.ne₁₃)
      have hS_ac : S ∈ join (L := L) h.tri₁.ne₁₃ :=
        mem_of_collinearTriple h.ne_c h.persp.2.2 (mem_join_right h.tri₁.ne₁₃) hC'_ac
      exact h.ray_ac ((collinearTriple_iff_mem_join h.tri₁.ne₁₃).mpr hS_ac).rotateRight
    have hpersp_new : IsPerspectiveTrianglePair L X₁ B B' Y C C' Z :=
      { tri₁ := htri₁_new
        tri₂ := htri₂_new
        persp := ⟨((collinearTriple_iff_mem_join hYZ).mpr hX₁_yz).rotateRight,
          hi.z_bc, hi.z_b'c'⟩
        center_ne_a := hX₁_ne_Z.symm
        center_ne_b := hZB
        center_ne_c := hZB'
        center_ne_a' := hYZ.symm
        center_ne_b' := hZC
        center_ne_c' := hZC'
        ne_a := hX₁_ne_Y
        ne_b := h.tri₁.ne₂₃
        ne_c := h.tri₂.ne₂₃
        ray_ab := fun hcol ↦ by
          have hZ_ab : Z ∈ join (L := L) h.tri₁.ne₁₂ :=
            mem_of_collinearTriple hX₁_ne_B hcol.rotateLeft hX₁_ab (mem_join_right h.tri₁.ne₁₂)
          have hne_ab_bc : join (L := L) h.tri₁.ne₁₂ ≠ join (L := L) h.tri₁.ne₂₃ := by
            intro heq
            exact h.tri₁ ((collinearTriple_iff_mem_join h.tri₁.ne₁₂).mpr
              (heq ▸ mem_join_right h.tri₁.ne₂₃))
          exact hZB (point_eq_of_mem_mem hne_ab_bc hZ_ab (mem_join_right h.tri₁.ne₁₂)
            ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mp hi.z_bc) (mem_join_left h.tri₁.ne₂₃))
        ray_ac := fun hcol ↦ by
          have hX₁_b'c' : X₁ ∈ join (L := L) h.tri₂.ne₂₃ :=
            mem_of_collinearTriple hZB' hcol.swap₂₃
              ((collinearTriple_iff_mem_join h.tri₂.ne₂₃).mp hi.z_b'c')
              (mem_join_left h.tri₂.ne₂₃)
          have hY_b'c' : Y ∈ join (L := L) h.tri₂.ne₂₃ :=
            mem_of_collinearTriple hX₁_ne_Z
              ((collinearTriple_iff_mem_join hYZ).mpr hX₁_yz).rotateRight.swap₂₃
              hX₁_b'c' ((collinearTriple_iff_mem_join h.tri₂.ne₂₃).mp hi.z_b'c')
          have hne_a'c'_b'c' : join (L := L) h.tri₂.ne₁₃ ≠ join (L := L) h.tri₂.ne₂₃ := by
            intro heq
            exact h.tri₂ ((collinearTriple_iff_mem_join h.tri₂.ne₂₃).mpr
              (heq ▸ mem_join_left h.tri₂.ne₁₃)).rotateRight
          exact hYC' (point_eq_of_mem_mem hne_a'c'_b'c'
            ((collinearTriple_iff_mem_join h.tri₂.ne₁₃).mp hi.y_a'c')
            (mem_join_right h.tri₂.ne₁₃) hY_b'c' (mem_join_right h.tri₂.ne₂₃))
        ray_bc := fun hcol ↦ by
          have hZ_bb' : Z ∈ join (L := L) h.ne_b :=
            (collinearTriple_iff_mem_join h.ne_b).mp hcol.rotateLeft
          have hne_bc_bb' : join (L := L) h.tri₁.ne₂₃ ≠ join (L := L) h.ne_b := by
            intro heq
            exact h.ray_bc ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mpr
              (heq ▸ (collinearTriple_iff_mem_join h.ne_b).mp h.persp.2.1)).rotateRight
          exact hZB (point_eq_of_mem_mem hne_bc_bb'
            ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mp hi.z_bc) (mem_join_left h.tri₁.ne₂₃)
            hZ_bb' (mem_join_left h.ne_b)) }
    have hne_x₁b'_yc' : join (L := L) htri₁_new.ne₁₃ ≠ join (L := L) htri₂_new.ne₁₃ :=
      hpersp_new.swap₂₃.side_ne_side htri₁_new.ne₁₃ htri₂_new.ne₁₃
    let W : P := meet hne_x₁b'_yc'
    have hi_new : IsSideIntersections L B X₁ B' C Y C' A S W :=
      ⟨((collinearTriple_iff_mem_join h.tri₁.ne₁₂).mpr hX₁_ab).swap₁₂.swap₂₃,
       hi.y_ac.rotateLeft, h.persp.2.1, h.persp.2.2,
       (collinearTriple_iff_mem_join htri₁_new.ne₁₃).mpr (mem_meet_left hne_x₁b'_yc'),
       (collinearTriple_iff_mem_join htri₂_new.ne₁₃).mpr (mem_meet_right hne_x₁b'_yc')⟩
    have hZAS : CollinearTriple L Z A S :=
      ⟨join h.ne_a, (collinearTriple_iff_mem_join h.ne_a).mp hAA'Z,
       mem_join_left h.ne_a, (collinearTriple_iff_mem_join h.ne_a).mp h.persp.1⟩
    have hASW : CollinearTriple L A S W :=
      hLD B X₁ B' C Y C' Z A S W hpersp_new.swap₁₂ hi_new hZAS
    have hW_aa' : W ∈ join (L := L) h.ne_a :=
      mem_of_collinearTriple h.center_ne_a.symm hASW (mem_join_left h.ne_a)
        ((collinearTriple_iff_mem_join h.ne_a).mp h.persp.1)
    have hW_a'c' : W ∈ join (L := L) h.tri₂.ne₁₃ := by
      have hEq : join (L := L) htri₂_new.ne₁₃ = join (L := L) h.tri₂.ne₁₃ :=
        line_eq_of_mem_mem hYC' (mem_join_left htri₂_new.ne₁₃) (mem_join_right htri₂_new.ne₁₃)
          ((collinearTriple_iff_mem_join h.tri₂.ne₁₃).mp hi.y_a'c') (mem_join_right h.tri₂.ne₁₃)
      exact hEq ▸ mem_meet_right hne_x₁b'_yc'
    have hne_aa'_a'c' : join (L := L) h.ne_a ≠ join (L := L) h.tri₂.ne₁₃ := by
      intro heq
      exact h.symm.ray_ac ((collinearTriple_iff_mem_join h.tri₂.ne₁₃).mpr
        (heq ▸ (collinearTriple_iff_mem_join h.ne_a).mp h.persp.1)).rotateRight
    have hWA' : W = A' :=
      point_eq_of_mem_mem hne_aa'_a'c' hW_aa' (mem_join_right h.ne_a)
        hW_a'c' (mem_join_left h.tri₂.ne₁₃)
    have hX₁_a'b' : X₁ ∈ join (L := L) h.tri₂.ne₁₂ := by
      have hA'_x₁b' : A' ∈ join (L := L) htri₁_new.ne₁₃ := hWA' ▸ mem_meet_left hne_x₁b'_yc'
      have hEq : join (L := L) htri₁_new.ne₁₃ = join (L := L) h.tri₂.ne₁₂ :=
        line_eq_of_mem_mem h.tri₂.ne₁₂ hA'_x₁b' (mem_join_right htri₁_new.ne₁₃)
          (mem_join_left h.tri₂.ne₁₂) (mem_join_right h.tri₂.ne₁₂)
      exact hEq ▸ mem_join_left htri₁_new.ne₁₃
    have hX₁X : X₁ = X :=
      point_eq_of_mem_mem (h.side_ne_side h.tri₁.ne₁₂ h.tri₂.ne₁₂)
        hX₁_ab ((collinearTriple_iff_mem_join h.tri₁.ne₁₂).mp hi.x_ab)
        hX₁_a'b' ((collinearTriple_iff_mem_join h.tri₂.ne₁₂).mp hi.x_a'b')
    exact ((collinearTriple_iff_mem_join hYZ).mpr (hX₁X ▸ hX₁_yz)).rotateRight
  · intro hCD X B B' Y C C' Z A A' S h hi hZAA'
    have hAA' : A ≠ A' := h.inter_ne_inter₁₂ hi
    have hAB : A ≠ B := h.inter_ne_right hi.x_a'b'
    have hAC : A ≠ C := h.inter_ne_right' hi.x_ab
    have hAX : A ≠ X := h.inter_ne_left hi.x_a'b'
    have hA'B' : A' ≠ B' := h.swap₂₃.inter_ne_right hi.y_a'c'
    have hA'Y : A' ≠ Y := h.swap₂₃.inter_ne_left' hi.y_ac
    have hne_aa'_bb' : join (L := L) hAA' ≠ join (L := L) h.tri₁.ne₂₃ := by
      intro heq
      exact h.ray_bc ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mpr
        (heq ▸ (collinearTriple_iff_mem_join hAA').mp hZAA'.rotateLeft)).rotateRight
    let S₁ : P := meet hne_aa'_bb'
    have hS₁_aa' : S₁ ∈ join (L := L) hAA' := mem_meet_left hne_aa'_bb'
    have hS₁_bb' : S₁ ∈ join (L := L) h.tri₁.ne₂₃ := mem_meet_right hne_aa'_bb'
    have hS₁_ne_C : S₁ ≠ C := by
      intro hEq
      have hC_bb' : C ∈ join (L := L) h.tri₁.ne₂₃ := mem_of_eq hEq hS₁_bb'
      have hZ_bb' : Z ∈ join (L := L) h.tri₁.ne₂₃ :=
        mem_of_collinearTriple h.ne_b h.persp.2.1 (mem_join_left h.tri₁.ne₂₃) hC_bb'
      exact h.ray_bc ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mpr hZ_bb').rotateRight
    have hne_s₁c_b'c' : join (L := L) hS₁_ne_C ≠ join (L := L) h.ne_c := by
      intro heq
      have hC_b'c' : C ∈ join (L := L) h.ne_c := heq ▸ mem_join_right hS₁_ne_C
      have hZ_b'c' : Z ∈ join (L := L) h.ne_c :=
        (collinearTriple_iff_mem_join h.ne_c).mp h.persp.2.2
      exact h.symm.ray_bc ⟨join h.ne_c, hZ_b'c', hC_b'c', mem_join_right h.ne_c⟩
    let C'₁ : P := meet hne_s₁c_b'c'
    have hC'₁_s₁c : C'₁ ∈ join (L := L) hS₁_ne_C := mem_meet_left hne_s₁c_b'c'
    have hC'₁_b'c' : C'₁ ∈ join (L := L) h.ne_c := mem_meet_right hne_s₁c_b'c'
    have hS₁_ne_A : S₁ ≠ A := by
      intro hEq
      have hA_bb' : A ∈ join (L := L) h.tri₁.ne₂₃ := hEq ▸ hS₁_bb'
      have hX_bb' : X ∈ join (L := L) h.tri₁.ne₂₃ :=
        mem_of_collinearTriple hAB hi.x_ab.swap₁₃ hA_bb' (mem_join_left h.tri₁.ne₂₃)
      exact h.tri₁ ⟨join h.tri₁.ne₂₃, hX_bb', mem_join_left h.tri₁.ne₂₃,
        mem_join_right h.tri₁.ne₂₃⟩
    have hS₁_ne_B : S₁ ≠ B := by
      intro hEq
      have hB_aa' : B ∈ join (L := L) hAA' := hEq ▸ hS₁_aa'
      have hZ_aa' : Z ∈ join (L := L) hAA' :=
        (collinearTriple_iff_mem_join hAA').mp hZAA'.rotateLeft
      have hX_aa' : X ∈ join (L := L) hAA' :=
        mem_of_collinearTriple hAB hi.x_ab.swap₁₃ (mem_join_left hAA') hB_aa'
      exact h.ray_ab ⟨join hAA', hZ_aa', hX_aa', hB_aa'⟩
    have hS₁_ne_A' : S₁ ≠ A' := by
      intro hEq
      have hA'_bb' : A' ∈ join (L := L) h.tri₁.ne₂₃ := hEq ▸ hS₁_bb'
      have hX_bb' : X ∈ join (L := L) h.tri₁.ne₂₃ :=
        mem_of_collinearTriple hA'B' hi.y_ac.swap₁₃ hA'_bb' (mem_join_right h.tri₁.ne₂₃)
      exact h.tri₁ ⟨join h.tri₁.ne₂₃, hX_bb', mem_join_left h.tri₁.ne₂₃,
        mem_join_right h.tri₁.ne₂₃⟩
    have hS₁_ne_B' : S₁ ≠ B' := by
      intro hEq
      have hB'_aa' : B' ∈ join (L := L) hAA' := hEq ▸ hS₁_aa'
      have hZ_aa' : Z ∈ join (L := L) hAA' :=
        (collinearTriple_iff_mem_join hAA').mp hZAA'.rotateLeft
      have hX_aa' : X ∈ join (L := L) hAA' :=
        mem_of_collinearTriple hA'B' hi.y_ac.swap₁₃ (mem_join_right hAA') hB'_aa'
      exact h.ray_ac ⟨join hAA', hZ_aa', hX_aa', hB'_aa'⟩
    have hS₁_ne_C'₁ : S₁ ≠ C'₁ := by
      intro hEq
      have hS₁_b'c' : S₁ ∈ join (L := L) h.ne_c := hEq ▸ hC'₁_b'c'
      have hne_bb'_b'c' : join (L := L) h.tri₁.ne₂₃ ≠ join (L := L) h.ne_c := by
        intro heq
        exact h.ray_bc ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mpr
          (heq ▸ (collinearTriple_iff_mem_join h.ne_c).mp h.persp.2.2)).rotateRight
      exact hS₁_ne_B' (point_eq_of_mem_mem hne_bb'_b'c' hS₁_bb' (mem_join_right h.tri₁.ne₂₃)
        hS₁_b'c' (mem_join_left h.ne_c))
    have hC_ne_C'₁ : C ≠ C'₁ := by
      intro hEq
      have hC_b'c' : C ∈ join (L := L) h.ne_c := mem_of_eq hEq.symm hC'₁_b'c'
      have hZ_b'c' : Z ∈ join (L := L) h.ne_c :=
        (collinearTriple_iff_mem_join h.ne_c).mp h.persp.2.2
      exact h.symm.ray_bc ⟨join h.ne_c, hZ_b'c', hC_b'c', mem_join_right h.ne_c⟩
    have hC'₁_ne_B' : C'₁ ≠ B' := by
      intro hEq
      have hB'_s₁c : B' ∈ join (L := L) hS₁_ne_C := hEq ▸ hC'₁_s₁c
      have hEq_lines : join (L := L) hS₁_ne_C = join (L := L) h.tri₁.ne₂₃ :=
        line_eq_of_mem_mem hS₁_ne_B' (mem_join_left hS₁_ne_C) hB'_s₁c
          hS₁_bb' (mem_join_right h.tri₁.ne₂₃)
      have hC_bb' : C ∈ join (L := L) h.tri₁.ne₂₃ := hEq_lines ▸ mem_join_right hS₁_ne_C
      have hZ_bb' : Z ∈ join (L := L) h.tri₁.ne₂₃ :=
        mem_of_collinearTriple h.ne_b h.persp.2.1 (mem_join_left h.tri₁.ne₂₃) hC_bb'
      exact h.ray_bc ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mpr hZ_bb').rotateRight
    have htri₁₁ : IsTriangle L A B C := by
      intro hcol
      have hC_xb : C ∈ join (L := L) h.tri₁.ne₁₂ :=
        mem_of_collinearTriple hAB hcol
          ((collinearTriple_iff_mem_join h.tri₁.ne₁₂).mp hi.x_ab) (mem_join_right h.tri₁.ne₁₂)
      have hZ_xb : Z ∈ join (L := L) h.tri₁.ne₁₂ :=
        mem_of_collinearTriple h.ne_b h.persp.2.1 (mem_join_right h.tri₁.ne₁₂) hC_xb
      exact h.ray_ab ((collinearTriple_iff_mem_join h.tri₁.ne₁₂).mpr hZ_xb).rotateRight
    have htri₂₁ : IsTriangle L A' B' C'₁ := by
      intro hcol
      have hA'_b'c' : A' ∈ join (L := L) h.ne_c :=
        mem_of_collinearTriple hC'₁_ne_B'.symm hcol.rotateLeft
          (mem_join_left h.ne_c) hC'₁_b'c'
      have hX_b'c' : X ∈ join (L := L) h.ne_c :=
        mem_of_collinearTriple hA'B' hi.y_ac.swap₁₃ hA'_b'c' (mem_join_left h.ne_c)
      have hZ_b'c' : Z ∈ join (L := L) h.ne_c :=
        (collinearTriple_iff_mem_join h.ne_c).mp h.persp.2.2
      exact h.ray_ac ⟨join h.ne_c, hZ_b'c', hX_b'c', mem_join_left h.ne_c⟩
    have hpersp₁ : IsPerspectiveTrianglePair L A B C A' B' C'₁ S₁ :=
      { tri₁ := htri₁₁
        tri₂ := htri₂₁
        persp := ⟨(collinearTriple_iff_mem_join hAA').mpr hS₁_aa',
          (collinearTriple_iff_mem_join h.tri₁.ne₂₃).mpr hS₁_bb',
          ((collinearTriple_iff_mem_join hS₁_ne_C).mpr hC'₁_s₁c).rotateLeft⟩
        center_ne_a := hS₁_ne_A
        center_ne_b := hS₁_ne_B
        center_ne_c := hS₁_ne_C
        center_ne_a' := hS₁_ne_A'
        center_ne_b' := hS₁_ne_B'
        center_ne_c' := hS₁_ne_C'₁
        ne_a := hAA'
        ne_b := h.tri₁.ne₂₃
        ne_c := hC_ne_C'₁
        ray_ab := fun hcol ↦ by
          have hB_aa' : B ∈ join (L := L) hAA' :=
            mem_of_collinearTriple hS₁_ne_A hcol hS₁_aa' (mem_join_left hAA')
          have hZ_aa' : Z ∈ join (L := L) hAA' :=
            (collinearTriple_iff_mem_join hAA').mp hZAA'.rotateLeft
          have hX_aa' : X ∈ join (L := L) hAA' :=
            mem_of_collinearTriple hAB hi.x_ab.swap₁₃ (mem_join_left hAA') hB_aa'
          exact h.ray_ab ⟨join hAA', hZ_aa', hX_aa', hB_aa'⟩
        ray_ac := fun hcol ↦ by
          have hC_aa' : C ∈ join (L := L) hAA' :=
            mem_of_collinearTriple hS₁_ne_A hcol hS₁_aa' (mem_join_left hAA')
          have hZ_aa' : Z ∈ join (L := L) hAA' :=
            (collinearTriple_iff_mem_join hAA').mp hZAA'.rotateLeft
          have hY_aa' : Y ∈ join (L := L) hAA' :=
            mem_of_collinearTriple hAC hi.x_a'b'.swap₁₃ (mem_join_left hAA') hC_aa'
          exact h.symm.ray_ab ⟨join hAA', hZ_aa', hY_aa', hC_aa'⟩
        ray_bc := fun hcol ↦ by
          have hC_bb' : C ∈ join (L := L) h.tri₁.ne₂₃ :=
            mem_of_collinearTriple hS₁_ne_B hcol hS₁_bb' (mem_join_left h.tri₁.ne₂₃)
          have hZ_bb' : Z ∈ join (L := L) h.tri₁.ne₂₃ :=
            mem_of_collinearTriple h.ne_b h.persp.2.1 (mem_join_left h.tri₁.ne₂₃) hC_bb'
          exact h.ray_bc ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mpr hZ_bb').rotateRight }
    have hne_ac_a'c'₁ : join (L := L) htri₁₁.ne₁₃ ≠ join (L := L) htri₂₁.ne₁₃ :=
      hpersp₁.swap₂₃.side_ne_side htri₁₁.ne₁₃ htri₂₁.ne₁₃
    let Y₁ : P := meet hne_ac_a'c'₁
    have hZ_b'c'₁ : CollinearTriple L B' C'₁ Z :=
      ⟨join h.ne_c, mem_join_left h.ne_c, hC'₁_b'c',
       (collinearTriple_iff_mem_join h.ne_c).mp h.persp.2.2⟩
    have hi₁ : IsSideIntersections L A B C A' B' C'₁ X Y₁ Z :=
      ⟨hi.x_ab.swap₁₃, hi.y_ac.swap₁₃,
       (collinearTriple_iff_mem_join htri₁₁.ne₁₃).mpr (mem_meet_left hne_ac_a'c'₁),
       (collinearTriple_iff_mem_join htri₂₁.ne₁₃).mpr (mem_meet_right hne_ac_a'c'₁),
       h.persp.2.1, hZ_b'c'₁⟩
    have hXY₁Z : CollinearTriple L X Y₁ Z :=
      hCD A B C A' B' C'₁ S₁ X Y₁ Z hpersp₁ hi₁ hZAA'.rotateLeft
    have hY_ac : Y ∈ join (L := L) htri₁₁.ne₁₃ :=
      (collinearTriple_iff_mem_join htri₁₁.ne₁₃).mp hi.x_a'b'.swap₁₃
    have hne_xz_ac : join (L := L) h.center_ne_a.symm ≠ join (L := L) htri₁₁.ne₁₃ := by
      intro heq
      have hA_xz : A ∈ join (L := L) h.center_ne_a.symm := heq ▸ mem_join_left htri₁₁.ne₁₃
      have hB_xz : B ∈ join (L := L) h.center_ne_a.symm :=
        mem_of_collinearTriple hAX.symm hi.x_ab.swap₂₃ (mem_join_left h.center_ne_a.symm) hA_xz
      exact h.ray_ab ⟨join h.center_ne_a.symm, mem_join_right h.center_ne_a.symm,
        mem_join_left h.center_ne_a.symm, hB_xz⟩
    have hY₁Y : Y₁ = Y :=
      point_eq_of_mem_mem hne_xz_ac
        ((collinearTriple_iff_mem_join h.center_ne_a.symm).mp hXY₁Z.swap₂₃)
        ((collinearTriple_iff_mem_join h.center_ne_a.symm).mp h.persp.1.swap₂₃)
        (mem_meet_left hne_ac_a'c'₁) hY_ac
    have hY_a'c'₁ : Y ∈ join (L := L) htri₂₁.ne₁₃ := hY₁Y ▸ mem_meet_right hne_ac_a'c'₁
    have hC'₁_yc' : C'₁ ∈ join (L := L) h.tri₂.ne₁₃ := by
      have hEq : join (L := L) htri₂₁.ne₁₃ = join (L := L) h.tri₂.ne₁₃ :=
        line_eq_of_mem_mem hA'Y (mem_join_left htri₂₁.ne₁₃) hY_a'c'₁
          ((collinearTriple_iff_mem_join h.tri₂.ne₁₃).mp hi.y_a'c') (mem_join_left h.tri₂.ne₁₃)
      exact hEq ▸ mem_join_right htri₂₁.ne₁₃
    have hne_yc'_b'c' : join (L := L) h.tri₂.ne₁₃ ≠ join (L := L) h.ne_c := by
      intro heq
      have hZ_yc' : Z ∈ join (L := L) h.tri₂.ne₁₃ :=
        heq ▸ (collinearTriple_iff_mem_join h.ne_c).mp h.persp.2.2
      exact h.symm.ray_ac ((collinearTriple_iff_mem_join h.tri₂.ne₁₃).mpr hZ_yc').rotateRight
    have hC'₁C' : C'₁ = C' :=
      point_eq_of_mem_mem hne_yc'_b'c' hC'₁_yc' (mem_join_right h.tri₂.ne₁₃)
        hC'₁_b'c' (mem_join_right h.ne_c)
    have hS₁_cc' : S₁ ∈ join (L := L) h.tri₂.ne₂₃ := by
      have hEq : join (L := L) hS₁_ne_C = join (L := L) h.tri₂.ne₂₃ :=
        line_eq_of_mem_mem h.tri₂.ne₂₃ (mem_join_right hS₁_ne_C) (hC'₁C' ▸ hC'₁_s₁c)
          (mem_join_left h.tri₂.ne₂₃) (mem_join_right h.tri₂.ne₂₃)
      exact hEq ▸ mem_join_left hS₁_ne_C
    have hS₁S : S₁ = S :=
      point_eq_of_mem_mem (h.swap₁₂.swap₂₃.side_ne_side h.tri₁.ne₂₃ h.tri₂.ne₂₃)
        hS₁_bb' ((collinearTriple_iff_mem_join h.tri₁.ne₂₃).mp hi.z_bc)
        hS₁_cc' ((collinearTriple_iff_mem_join h.tri₂.ne₂₃).mp hi.z_b'c')
    exact (collinearTriple_iff_mem_join hAA').mpr (hS₁S ▸ hS₁_aa')

/-- Weak Desargues is equivalent to Collapsing Desargues. -/
theorem wd_iff_cd : WeakDesargues P L ↔ CollapsingDesargues P L :=
  ld_iff_wd.symm.trans ld_iff_cd

end ProjectivePlaneDesargues

end Papers.arxiv_2305_08859
