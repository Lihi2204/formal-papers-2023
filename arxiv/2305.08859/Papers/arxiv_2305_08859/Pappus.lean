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
# Pappus Specializations and the Weak Little-Desargues Bridge

This module formalizes the Pappus-side theorems and bridges from Ákos G. Horváth, *"The bridge
between Desargues' and Pappus' theorems"* (`arXiv:2305.08859v1`), working over any projective
plane (`Configuration.ProjectivePlane`) using only standard Lean axioms.

## Main results

- `pappus_iff_pappusBrianchon`: direct synthetic equivalence on the same projective plane
  between Pappus' theorem and the Pappus–Brianchon theorem (Section 2).
- `spp_implies_pp`: the strong perspective Pappus theorem implies the perspective Pappus theorem
  (Section 4).
- `wld_implies_spp`, `spp_implies_wld`, `wld_iff_spp`: equivalence between the weak
  Little-Desargues theorem and the strong perspective Pappus theorem (Section 4).
- `wld_implies_lp`: the weak Little-Desargues theorem implies the Little-Pappus theorem
  (Section 4).
-/

public section

namespace Papers.arxiv_2305_08859

open Configuration

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]

section Helpers

private lemma not_mem_other_line {l₁ l₂ : L} {M x : P}
    (hl : l₁ ≠ l₂) (hM₁ : M ∈ l₁) (hM₂ : M ∈ l₂) (hx : x ∈ l₁) (hxM : x ≠ M) : x ∉ l₂ :=
  fun hx₂ ↦ hxM (point_eq_of_mem_mem hl hx hM₁ hx₂ hM₂)

private lemma ne_of_mem_lines {l₁ l₂ : L} {M x y : P}
    (hl : l₁ ≠ l₂) (hM₁ : M ∈ l₁) (hM₂ : M ∈ l₂) (hx : x ∈ l₁) (hxM : x ≠ M) (hy : y ∈ l₂) :
    x ≠ y :=
  fun hxy ↦ not_mem_other_line hl hM₁ hM₂ hx hxM (hxy ▸ hy)

private lemma join_ne_base₁ {l₁ l₂ : L} {M x y : P}
    (hl : l₁ ≠ l₂) (hM₁ : M ∈ l₁) (hM₂ : M ∈ l₂) (hy : y ∈ l₂) (hyM : y ≠ M) (hxy : x ≠ y) :
    join (L := L) hxy ≠ l₁ :=
  fun heq ↦ not_mem_other_line hl.symm hM₂ hM₁ hy hyM (heq ▸ mem_join_right hxy)

private lemma join_ne_base₂ {l₁ l₂ : L} {M x y : P}
    (hl : l₁ ≠ l₂) (hM₁ : M ∈ l₁) (hM₂ : M ∈ l₂) (hx : x ∈ l₁) (hxM : x ≠ M) (hxy : x ≠ y) :
    join (L := L) hxy ≠ l₂ :=
  fun heq ↦ not_mem_other_line hl hM₁ hM₂ hx hxM (heq ▸ mem_join_left hxy)

private lemma not_mem_join_inter {l₁ l₂ : L} {M x y : P}
    (hl : l₁ ≠ l₂) (hM₁ : M ∈ l₁) (hM₂ : M ∈ l₂)
    (hx : x ∈ l₁) (hxM : x ≠ M) (hy : y ∈ l₂) (hyM : y ≠ M) (hxy : x ≠ y) :
    M ∉ join (L := L) hxy :=
  fun hM ↦ join_ne_base₁ hl hM₁ hM₂ hy hyM hxy
    (line_eq_of_mem_mem hxM (mem_join_left hxy) hM hx hM₁)

private lemma join_ne_join_of_cross {l₁ l₂ : L} {M x₁ x₂ y₁ y₂ : P}
    (hl : l₁ ≠ l₂) (hM₁ : M ∈ l₁) (hM₂ : M ∈ l₂)
    (hx₁ : x₁ ∈ l₁) (hx₂ : x₂ ∈ l₁) (hx₁₂ : x₁ ≠ x₂)
    (hy₁ : y₁ ∈ l₂) (hy₁M : y₁ ≠ M) (h₁ : x₁ ≠ y₁) (h₂ : x₂ ≠ y₂) :
    join (L := L) h₁ ≠ join (L := L) h₂ :=
  fun heq ↦ join_ne_base₁ hl hM₁ hM₂ hy₁ hy₁M h₁
    (line_eq_of_mem_mem hx₁₂ (mem_join_left h₁) (heq ▸ mem_join_left h₂) hx₁ hx₂)

private lemma cross_not_mem₁ {l₁ l₂ : L} {M x₁ x₂ y₁ y₂ q : P}
    (hl : l₁ ≠ l₂) (hM₁ : M ∈ l₁) (hM₂ : M ∈ l₂)
    (hx₁ : x₁ ∈ l₁) (hx₂ : x₂ ∈ l₁) (hx₁₂ : x₁ ≠ x₂)
    (hy₁ : y₁ ∈ l₂) (hy₁M : y₁ ≠ M) (hy₂ : y₂ ∈ l₂) (hy₂M : y₂ ≠ M)
    (hq₁ : CollinearTriple L x₁ y₁ q) (hq₂ : CollinearTriple L x₂ y₂ q) : q ∉ l₁ := by
  intro hq
  have h₁ : x₁ ≠ y₁ := fun heq ↦ not_mem_other_line hl.symm hM₂ hM₁ hy₁ hy₁M (heq ▸ hx₁)
  have h₂ : x₂ ≠ y₂ := fun heq ↦ not_mem_other_line hl.symm hM₂ hM₁ hy₂ hy₂M (heq ▸ hx₂)
  have hqx₁ : q = x₁ := point_eq_of_mem_mem (join_ne_base₁ hl hM₁ hM₂ hy₁ hy₁M h₁)
    ((collinearTriple_iff_mem_join h₁).mp hq₁) (mem_join_left h₁) hq hx₁
  have hqx₂ : q = x₂ := point_eq_of_mem_mem (join_ne_base₁ hl hM₁ hM₂ hy₂ hy₂M h₂)
    ((collinearTriple_iff_mem_join h₂).mp hq₂) (mem_join_left h₂) hq hx₂
  exact hx₁₂ (hqx₁.symm.trans hqx₂)

private lemma cross_not_mem₂ {l₁ l₂ : L} {M x₁ x₂ y₁ y₂ q : P}
    (hl : l₁ ≠ l₂) (hM₁ : M ∈ l₁) (hM₂ : M ∈ l₂)
    (hx₁ : x₁ ∈ l₁) (hx₁M : x₁ ≠ M) (hx₂ : x₂ ∈ l₁) (hx₂M : x₂ ≠ M)
    (hy₁ : y₁ ∈ l₂) (hy₂ : y₂ ∈ l₂) (hy₁₂ : y₁ ≠ y₂)
    (hq₁ : CollinearTriple L x₁ y₁ q) (hq₂ : CollinearTriple L x₂ y₂ q) : q ∉ l₂ :=
  cross_not_mem₁ hl.symm hM₂ hM₁ hy₁ hy₂ hy₁₂ hx₁ hx₁M hx₂ hx₂M hq₁.swap₁₂ hq₂.swap₁₂

private lemma not_mem_other_pt {p₁ p₂ : P} {m x : L}
    (hp : p₁ ≠ p₂) (hm₁ : p₁ ∈ m) (hm₂ : p₂ ∈ m) (hx : p₁ ∈ x) (hxm : x ≠ m) : p₂ ∉ x :=
  fun hx₂ ↦ hxm (line_eq_of_mem_mem hp hx hx₂ hm₁ hm₂)

private lemma line_ne_of_mem_pts {p₁ p₂ : P} {m x y : L}
    (hp : p₁ ≠ p₂) (hm₁ : p₁ ∈ m) (hm₂ : p₂ ∈ m) (hx : p₁ ∈ x) (hxm : x ≠ m) (hy : p₂ ∈ y) :
    x ≠ y :=
  fun hxy ↦ not_mem_other_pt hp hm₁ hm₂ hx hxm (hxy ▸ hy)

private lemma meet_ne_pt₁ {p₁ p₂ : P} {m x y : L}
    (hp : p₁ ≠ p₂) (hm₁ : p₁ ∈ m) (hm₂ : p₂ ∈ m) (hy : p₂ ∈ y) (hym : y ≠ m) (hxy : x ≠ y) :
    meet (P := P) hxy ≠ p₁ :=
  fun heq ↦ not_mem_other_pt hp.symm hm₂ hm₁ hy hym (heq ▸ mem_meet_right hxy)

private lemma meet_ne_pt₂ {p₁ p₂ : P} {m x y : L}
    (hp : p₁ ≠ p₂) (hm₁ : p₁ ∈ m) (hm₂ : p₂ ∈ m) (hx : p₁ ∈ x) (hxm : x ≠ m) (hxy : x ≠ y) :
    meet (P := P) hxy ≠ p₂ :=
  fun heq ↦ not_mem_other_pt hp hm₁ hm₂ hx hxm (heq ▸ mem_meet_left hxy)

private lemma meet_ne_of_right {p₁ p₂ : P} {m x₁ x₂ y₁ y₂ : L}
    (hp : p₁ ≠ p₂) (hm₁ : p₁ ∈ m) (hm₂ : p₂ ∈ m)
    (hx₁ : p₁ ∈ x₁) (hx₁m : x₁ ≠ m)
    (hy₁ : p₂ ∈ y₁) (hy₂ : p₂ ∈ y₂) (hy₁₂ : y₁ ≠ y₂) (h₁ : x₁ ≠ y₁) (h₂ : x₂ ≠ y₂) :
    meet (P := P) h₁ ≠ meet (P := P) h₂ :=
  fun heq ↦ meet_ne_pt₂ hp hm₁ hm₂ hx₁ hx₁m h₁
    (point_eq_of_mem_mem hy₁₂ (mem_meet_right h₁) hy₁ (heq ▸ mem_meet_right h₂) hy₂)

private lemma mem_of_concurrentTriple {l₁ l₂ l₃ : L}
    (h₁₂ : l₁ ≠ l₂) (hc : ConcurrentTriple P l₁ l₂ l₃) : meet (P := P) h₁₂ ∈ l₃ :=
  let ⟨_, hq₁, hq₂, hq₃⟩ := hc
  eq_meet_of_mem h₁₂ hq₁ hq₂ ▸ hq₃

private lemma join_ne_join_of_base {l : L} {p u v : P}
    (hp : p ∉ l) (hu : u ∈ l) (hv : v ∈ l) (huv : u ≠ v) (hpu : p ≠ u) (hpv : p ≠ v) :
    join (L := L) hpu ≠ join (L := L) hpv :=
  fun heq ↦ hp (line_eq_of_mem_mem huv (mem_join_right hpu) (heq ▸ mem_join_right hpv) hu hv ▸
    mem_join_left hpu)

omit [ProjectivePlane P L] in
private lemma isPappusConfig_swap₂₃ {A B C A' B' C' : P} {l₁ l₂ : L} {M : P}
    (h : IsPappusConfig L A B C A' B' C' l₁ l₂ M) :
    IsPappusConfig L A C B A' C' B' l₁ l₂ M where
  lines_ne := h.lines_ne
  m_mem₁ := h.m_mem₁
  m_mem₂ := h.m_mem₂
  a_mem := h.a_mem
  b_mem := h.c_mem
  c_mem := h.b_mem
  a'_mem := h.a'_mem
  b'_mem := h.c'_mem
  c'_mem := h.b'_mem
  ab_ne := h.ac_ne
  ac_ne := h.ab_ne
  bc_ne := h.bc_ne.symm
  a'b'_ne := h.a'c'_ne
  a'c'_ne := h.a'b'_ne
  b'c'_ne := h.b'c'_ne.symm
  a_ne_m := h.a_ne_m
  b_ne_m := h.c_ne_m
  c_ne_m := h.b_ne_m
  a'_ne_m := h.a'_ne_m
  b'_ne_m := h.c'_ne_m
  c'_ne_m := h.b'_ne_m

end Helpers

section PappusBrianchonEquiv

private lemma pappus_implies_pappusBrianchon (hP : Pappus P L) : PappusBrianchon P L := by
  intro a b c a' b' c' p₁ p₂ m a'' b'' c'' h hj
  have haa' : a ≠ a' := line_ne_of_mem_pts h.pts_ne h.p₁_mem h.p₂_mem h.a_mem h.a_ne_m h.a'_mem
  have hab' : a ≠ b' := line_ne_of_mem_pts h.pts_ne h.p₁_mem h.p₂_mem h.a_mem h.a_ne_m h.b'_mem
  have hac' : a ≠ c' := line_ne_of_mem_pts h.pts_ne h.p₁_mem h.p₂_mem h.a_mem h.a_ne_m h.c'_mem
  have ha'b : a' ≠ b :=
    (line_ne_of_mem_pts h.pts_ne h.p₁_mem h.p₂_mem h.b_mem h.b_ne_m h.a'_mem).symm
  have ha'c : a' ≠ c :=
    (line_ne_of_mem_pts h.pts_ne h.p₁_mem h.p₂_mem h.c_mem h.c_ne_m h.a'_mem).symm
  have hbc' : b ≠ c' := line_ne_of_mem_pts h.pts_ne h.p₁_mem h.p₂_mem h.b_mem h.b_ne_m h.c'_mem
  have hb'c : b' ≠ c :=
    (line_ne_of_mem_pts h.pts_ne h.p₁_mem h.p₂_mem h.c_mem h.c_ne_m h.b'_mem).symm
  let M : P := meet haa'
  let A : P := meet hab'
  let B : P := p₁
  let C : P := meet hac'
  let A' : P := meet ha'c
  let B' : P := p₂
  let C' : P := meet ha'b
  let A'' : P := meet hbc'
  let C'' : P := meet hb'c
  have hcfg : IsPappusConfig L A B C A' B' C' a a' M :=
    { lines_ne := haa'
      m_mem₁ := mem_meet_left haa'
      m_mem₂ := mem_meet_right haa'
      a_mem := mem_meet_left hab'
      b_mem := h.a_mem
      c_mem := mem_meet_left hac'
      a'_mem := mem_meet_left ha'c
      b'_mem := h.a'_mem
      c'_mem := mem_meet_left ha'b
      ab_ne := meet_ne_pt₁ h.pts_ne h.p₁_mem h.p₂_mem h.b'_mem h.b'_ne_m hab'
      ac_ne := meet_ne_of_right h.pts_ne h.p₁_mem h.p₂_mem h.a_mem h.a_ne_m
        h.b'_mem h.c'_mem h.b'c'_ne hab' hac'
      bc_ne := (meet_ne_pt₁ h.pts_ne h.p₁_mem h.p₂_mem h.c'_mem h.c'_ne_m hac').symm
      a'b'_ne := meet_ne_pt₁ h.pts_ne.symm h.p₂_mem h.p₁_mem h.c_mem h.c_ne_m ha'c
      a'c'_ne := meet_ne_of_right h.pts_ne.symm h.p₂_mem h.p₁_mem h.a'_mem h.a'_ne_m
        h.c_mem h.b_mem h.bc_ne.symm ha'c ha'b
      b'c'_ne := (meet_ne_pt₁ h.pts_ne.symm h.p₂_mem h.p₁_mem h.b_mem h.b_ne_m ha'b).symm
      a_ne_m := meet_ne_of_right h.pts_ne h.p₁_mem h.p₂_mem h.a_mem h.a_ne_m
        h.b'_mem h.a'_mem h.a'b'_ne.symm hab' haa'
      b_ne_m := (meet_ne_pt₁ h.pts_ne h.p₁_mem h.p₂_mem h.a'_mem h.a'_ne_m haa').symm
      c_ne_m := meet_ne_of_right h.pts_ne h.p₁_mem h.p₂_mem h.a_mem h.a_ne_m
        h.c'_mem h.a'_mem h.a'c'_ne.symm hac' haa'
      a'_ne_m := by
        intro heq
        have hM_c : M ∈ c := heq ▸ mem_meet_right ha'c
        exact meet_ne_pt₁ h.pts_ne h.p₁_mem h.p₂_mem h.a'_mem h.a'_ne_m haa'
          (point_eq_of_mem_mem h.ac_ne (mem_meet_left haa') h.a_mem hM_c h.c_mem)
      b'_ne_m := (meet_ne_pt₂ h.pts_ne h.p₁_mem h.p₂_mem h.a_mem h.a_ne_m haa').symm
      c'_ne_m := by
        intro heq
        have hM_b : M ∈ b := heq ▸ mem_meet_right ha'b
        exact meet_ne_pt₁ h.pts_ne h.p₁_mem h.p₂_mem h.a'_mem h.a'_ne_m haa'
          (point_eq_of_mem_mem h.ab_ne (mem_meet_left haa') h.a_mem hM_b h.b_mem) }
  have hA_c'' : A ∈ c'' := mem_of_concurrentTriple hab' hj.c''_ab'
  have hC'_c'' : C' ∈ c'' := mem_of_concurrentTriple ha'b hj.c''_a'b
  have hC_b'' : C ∈ b'' := mem_of_concurrentTriple hac' hj.b''_ac'
  have hA'_b'' : A' ∈ b'' := mem_of_concurrentTriple ha'c hj.b''_a'c
  have hb''c'' : b'' ≠ c'' := by
    intro heq
    have hc''_a : c'' = a :=
      line_eq_of_mem_mem hcfg.ac_ne hA_c'' (heq ▸ hC_b'') hcfg.a_mem hcfg.c_mem
    have hA'_a : A' ∈ a := hc''_a ▸ heq ▸ hA'_b''
    exact hcfg.a'_ne_m (point_eq_of_mem_mem haa' hA'_a (mem_meet_left haa')
      hcfg.a'_mem (mem_meet_right haa'))
  let B'' : P := meet hb''c''
  have hcross : IsPappusCrossPoints L A B C A' B' C' A'' B'' C'' :=
    { a''_bc' := ⟨b, h.b_mem, mem_meet_right ha'b, mem_meet_left hbc'⟩
      a''_b'c := ⟨c', h.c'_mem, mem_meet_right hac', mem_meet_right hbc'⟩
      b''_ac' := ⟨c'', hA_c'', hC'_c'', mem_meet_right hb''c''⟩
      b''_a'c := ⟨b'', hA'_b'', hC_b'', mem_meet_left hb''c''⟩
      c''_ab' := ⟨b', mem_meet_right hab', h.b'_mem, mem_meet_left hb'c⟩
      c''_a'b := ⟨c, mem_meet_right ha'c, h.c_mem, mem_meet_right hb'c⟩ }
  have hcol : CollinearTriple L A'' B'' C'' := hP A B C A' B' C' a a' M A'' B'' C'' hcfg hcross
  have hA''_a'' : A'' ∈ a'' := mem_of_concurrentTriple hbc' hj.a''_bc'
  have hC''_a'' : C'' ∈ a'' := mem_of_concurrentTriple hb'c hj.a''_b'c
  have hA''C'' : A'' ≠ C'' := by
    intro heq
    have hA''_c : A'' ∈ c := heq ▸ mem_meet_right hb'c
    exact meet_ne_pt₁ h.pts_ne h.p₁_mem h.p₂_mem h.c'_mem h.c'_ne_m hbc'
      (point_eq_of_mem_mem h.bc_ne (mem_meet_left hbc') h.b_mem hA''_c h.c_mem)
  have hB''_a'' : B'' ∈ a'' := mem_of_collinearTriple hA''C'' hcol.swap₂₃ hA''_a'' hC''_a''
  exact ⟨B'', hB''_a'', mem_meet_left hb''c'', mem_meet_right hb''c''⟩

private lemma pappusBrianchon_implies_pappus (hPB : PappusBrianchon P L) : Pappus P L := by
  intro A B C A' B' C' l₁ l₂ M A'' B'' C'' h hx
  have _ : Nontrivial P := ProjectivePlane.nontrivial_points (L := L)
  by_cases hA''C'' : A'' = C''
  · exact collinearTriple_of_eq_mid hA''C''
  have hB_not₂ : B ∉ l₂ := not_mem_other_line h.lines_ne h.m_mem₁ h.m_mem₂ h.b_mem h.b_ne_m
  have hB'_not₁ : B' ∉ l₁ :=
    not_mem_other_line h.lines_ne.symm h.m_mem₂ h.m_mem₁ h.b'_mem h.b'_ne_m
  have hBB' : B ≠ B' := fun heq ↦ hB_not₂ (heq ▸ h.b'_mem)
  have hBC' : B ≠ C' := fun heq ↦ hB_not₂ (heq ▸ h.c'_mem)
  have hBA' : B ≠ A' := fun heq ↦ hB_not₂ (heq ▸ h.a'_mem)
  have hB'A : B' ≠ A := fun heq ↦ hB'_not₁ (heq ▸ h.a_mem)
  have hB'C : B' ≠ C := fun heq ↦ hB'_not₁ (heq ▸ h.c_mem)
  have hBM : B ≠ M := h.b_ne_m
  have hB'M : B' ≠ M := h.b'_ne_m
  let m : L := join hBB'
  let a : L := l₁
  let b : L := join hBC'
  let c : L := join hBA'
  let a' : L := l₂
  let b' : L := join hB'A
  let c' : L := join hB'C
  have ha_eq : a = join (L := L) hBM := eq_join_of_mem hBM h.b_mem h.m_mem₁
  have ha'_eq : a' = join (L := L) hB'M := eq_join_of_mem hB'M h.b'_mem h.m_mem₂
  have hm_eq : m = join (L := L) hBB'.symm :=
    eq_join_of_mem hBB'.symm (mem_join_right hBB') (mem_join_left hBB')
  have hdcfg : IsDualPappusConfig P a b c a' b' c' B B' m :=
    { pts_ne := hBB'
      p₁_mem := mem_join_left hBB'
      p₂_mem := mem_join_right hBB'
      a_mem := h.b_mem
      b_mem := mem_join_left hBC'
      c_mem := mem_join_left hBA'
      a'_mem := h.b'_mem
      b'_mem := mem_join_left hB'A
      c'_mem := mem_join_left hB'C
      ab_ne := ha_eq ▸ join_ne_join_of_base hB_not₂ h.m_mem₂ h.c'_mem h.c'_ne_m.symm hBM hBC'
      ac_ne := ha_eq ▸ join_ne_join_of_base hB_not₂ h.m_mem₂ h.a'_mem h.a'_ne_m.symm hBM hBA'
      bc_ne := join_ne_join_of_base hB_not₂ h.c'_mem h.a'_mem h.a'c'_ne.symm hBC' hBA'
      a'b'_ne := ha'_eq ▸ join_ne_join_of_base hB'_not₁ h.m_mem₁ h.a_mem h.a_ne_m.symm hB'M hB'A
      a'c'_ne := ha'_eq ▸ join_ne_join_of_base hB'_not₁ h.m_mem₁ h.c_mem h.c_ne_m.symm hB'M hB'C
      b'c'_ne := join_ne_join_of_base hB'_not₁ h.a_mem h.c_mem h.ac_ne hB'A hB'C
      a_ne_m := ha_eq ▸ join_ne_join_of_base hB_not₂ h.m_mem₂ h.b'_mem h.b'_ne_m.symm hBM hBB'
      b_ne_m := join_ne_join_of_base hB_not₂ h.c'_mem h.b'_mem h.b'c'_ne.symm hBC' hBB'
      c_ne_m := join_ne_join_of_base hB_not₂ h.a'_mem h.b'_mem h.a'b'_ne hBA' hBB'
      a'_ne_m := ha'_eq ▸ hm_eq ▸
        join_ne_join_of_base hB'_not₁ h.m_mem₁ h.b_mem h.b_ne_m.symm hB'M hBB'.symm
      b'_ne_m := hm_eq ▸ join_ne_join_of_base hB'_not₁ h.a_mem h.b_mem h.ab_ne hB'A hBB'.symm
      c'_ne_m :=
        hm_eq ▸ join_ne_join_of_base hB'_not₁ h.c_mem h.b_mem h.bc_ne.symm hB'C hBB'.symm }
  have hA'C : A' ≠ C :=
    (ne_of_mem_lines h.lines_ne h.m_mem₁ h.m_mem₂ h.c_mem h.c_ne_m h.a'_mem).symm
  have hAC' : A ≠ C' :=
    ne_of_mem_lines h.lines_ne h.m_mem₁ h.m_mem₂ h.a_mem h.a_ne_m h.c'_mem
  let a'' : L := join hA''C''
  let b'' : L := join hA'C
  let c'' : L := join hAC'
  have hjoin : IsDualPappusJoinLines P a b c a' b' c' a'' b'' c'' :=
    { a''_bc' := ⟨A'', (collinearTriple_iff_mem_join hBC').mp hx.a''_bc',
        (collinearTriple_iff_mem_join hB'C).mp hx.a''_b'c, mem_join_left hA''C''⟩
      a''_b'c := ⟨C'', (collinearTriple_iff_mem_join hB'A).mp hx.c''_ab'.swap₁₂,
        (collinearTriple_iff_mem_join hBA').mp hx.c''_a'b.swap₁₂, mem_join_right hA''C''⟩
      b''_ac' := ⟨C, h.c_mem, mem_join_right hB'C, mem_join_right hA'C⟩
      b''_a'c := ⟨A', h.a'_mem, mem_join_right hBA', mem_join_left hA'C⟩
      c''_ab' := ⟨A, h.a_mem, mem_join_right hB'A, mem_join_left hAC'⟩
      c''_a'b := ⟨C', h.c'_mem, mem_join_right hBC', mem_join_right hAC'⟩ }
  obtain ⟨Q, hQa'', hQb'', hQc''⟩ := hPB a b c a' b' c' B B' m a'' b'' c'' hdcfg hjoin
  have hb''c'' : b'' ≠ c'' := by
    have hCA' : C ≠ A' := hA'C.symm
    have hb''_eq : b'' = join (L := L) hCA' :=
      eq_join_of_mem hCA' (mem_join_right hA'C) (mem_join_left hA'C)
    exact hb''_eq ▸ join_ne_join_of_cross h.lines_ne h.m_mem₁ h.m_mem₂
      h.c_mem h.a_mem h.ac_ne.symm h.a'_mem h.a'_ne_m hCA' hAC'
  have hB''_b'' : B'' ∈ b'' := (collinearTriple_iff_mem_join hA'C).mp hx.b''_a'c
  have hB''_c'' : B'' ∈ c'' := (collinearTriple_iff_mem_join hAC').mp hx.b''_ac'
  have hQB'' : Q = B'' := point_eq_of_mem_mem hb''c'' hQb'' hB''_b'' hQc'' hB''_c''
  exact ⟨a'', mem_join_left hA''C'', hQB'' ▸ hQa'', mem_join_right hA''C''⟩

/-- Pappus' theorem and the Pappus–Brianchon theorem are synthetically equivalent on the same
projective plane, without assuming self-duality. -/
theorem pappus_iff_pappusBrianchon : Pappus P L ↔ PappusBrianchon P L :=
  ⟨pappus_implies_pappusBrianchon, pappusBrianchon_implies_pappus⟩

end PappusBrianchonEquiv

section PerspectivePappusAndBridge

/-- The strong perspective Pappus theorem implies the perspective Pappus theorem. -/
theorem spp_implies_pp (hsPP : StrongPerspectivePappus P L) : PerspectivePappus P L := by
  intro A B C A' B' C' l₁ l₂ M S A'' B'' C'' h hpersp hS₁ hS₂ hx
  have hcol₁ : CollinearTriple L M C'' A'' :=
    hsPP A B C A' B' C' l₁ l₂ M S A'' C'' h hpersp hS₁ hS₂
      hx.a''_bc' hx.a''_b'c hx.c''_ab' hx.c''_a'b
  have hcol₂ : CollinearTriple L M B'' A'' :=
    hsPP A C B A' C' B' l₁ l₂ M S A'' B'' (isPappusConfig_swap₂₃ h)
      ⟨hpersp.1, hpersp.2.2, hpersp.2.1⟩ hS₁ hS₂
      hx.a''_b'c.swap₁₂ hx.a''_bc'.swap₁₂ hx.b''_ac' hx.b''_a'c
  have hMA'' : M ≠ A'' := by
    intro heq
    have hBC' : B ≠ C' := ne_of_mem_lines h.lines_ne h.m_mem₁ h.m_mem₂ h.b_mem h.b_ne_m h.c'_mem
    exact not_mem_join_inter h.lines_ne h.m_mem₁ h.m_mem₂ h.b_mem h.b_ne_m h.c'_mem h.c'_ne_m hBC'
      (heq ▸ (collinearTriple_iff_mem_join hBC').mp hx.a''_bc')
  exact collinearTriple_trans_right hMA'' hcol₂.swap₂₃ hcol₁.swap₂₃

/-- The weak Little-Desargues theorem implies the strong perspective Pappus theorem. -/
theorem wld_implies_spp (hwLD : WeakLittleDesargues P L) : StrongPerspectivePappus P L := by
  intro A B C A' B' C' l₁ l₂ M S A'' C'' h hpersp hS₁ hS₂ hA''₁ hA''₂ hC''₁ hC''₂
  have _ : Nontrivial P := ProjectivePlane.nontrivial_points (L := L)
  have hC''_not₁ : C'' ∉ l₁ := cross_not_mem₁ h.lines_ne h.m_mem₁ h.m_mem₂ h.a_mem h.b_mem h.ab_ne
    h.b'_mem h.b'_ne_m h.a'_mem h.a'_ne_m hC''₁ hC''₂.swap₁₂
  have hC''_not₂ : C'' ∉ l₂ := cross_not_mem₂ h.lines_ne h.m_mem₁ h.m_mem₂
    h.a_mem h.a_ne_m h.b_mem h.b_ne_m h.b'_mem h.a'_mem h.a'b'_ne.symm hC''₁ hC''₂.swap₁₂
  have hA''_not₁ : A'' ∉ l₁ := cross_not_mem₁ h.lines_ne h.m_mem₁ h.m_mem₂ h.b_mem h.c_mem h.bc_ne
    h.c'_mem h.c'_ne_m h.b'_mem h.b'_ne_m hA''₁ hA''₂.swap₁₂
  have hA''_not₂ : A'' ∉ l₂ := cross_not_mem₂ h.lines_ne h.m_mem₁ h.m_mem₂
    h.b_mem h.b_ne_m h.c_mem h.c_ne_m h.c'_mem h.b'_mem h.b'c'_ne.symm hA''₁ hA''₂.swap₁₂
  have hB_not₂ : B ∉ l₂ := not_mem_other_line h.lines_ne h.m_mem₁ h.m_mem₂ h.b_mem h.b_ne_m
  have hB'_not₁ : B' ∉ l₁ :=
    not_mem_other_line h.lines_ne.symm h.m_mem₂ h.m_mem₁ h.b'_mem h.b'_ne_m
  have hBB' : B ≠ B' := fun heq ↦ hB_not₂ (heq ▸ h.b'_mem)
  have htri₁ : IsTriangle L S A' C' := fun hcol ↦
    hS₂ (mem_of_collinearTriple h.a'c'_ne hcol.rotateLeft h.a'_mem h.c'_mem)
  have htri₂ : IsTriangle L B' C'' A'' := by
    intro hcol
    have hB'C'' : B' ≠ C'' := fun heq ↦ hC''_not₂ (heq ▸ h.b'_mem)
    have hB'A'' : B' ≠ A'' := fun heq ↦ hA''_not₂ (heq ▸ h.b'_mem)
    have hB'A : B' ≠ A := fun heq ↦ hB'_not₁ (heq ▸ h.a_mem)
    have hB'C : B' ≠ C := fun heq ↦ hB'_not₁ (heq ▸ h.c_mem)
    have hC''_mem : C'' ∈ join (L := L) hB'A :=
      (collinearTriple_iff_mem_join hB'A).mp hC''₁.swap₁₂
    have hA''_mem : A'' ∈ join (L := L) hB'C := (collinearTriple_iff_mem_join hB'C).mp hA''₂
    have hA''_on : A'' ∈ join (L := L) hB'A :=
      mem_of_collinearTriple hB'C'' hcol (mem_join_left hB'A) hC''_mem
    have heq : join (L := L) hB'A = join (L := L) hB'C :=
      line_eq_of_mem_mem hB'A'' (mem_join_left hB'A) hA''_on (mem_join_left hB'C) hA''_mem
    exact join_ne_join_of_base hB'_not₁ h.a_mem h.c_mem h.ac_ne hB'A hB'C heq
  have hpair : IsPerspectiveTrianglePair L S A' C' B' C'' A'' B :=
    { tri₁ := htri₁
      tri₂ := htri₂
      persp := ⟨hpersp.2.1.rotateRight.swap₂₃, hC''₂.swap₂₃, hA''₁.rotateLeft⟩
      center_ne_a := fun heq ↦ hS₁ (heq ▸ h.b_mem)
      center_ne_b := fun heq ↦ hB_not₂ (heq ▸ h.a'_mem)
      center_ne_c := fun heq ↦ hB_not₂ (heq ▸ h.c'_mem)
      center_ne_a' := hBB'
      center_ne_b' := fun heq ↦ hC''_not₁ (heq ▸ h.b_mem)
      center_ne_c' := fun heq ↦ hA''_not₁ (heq ▸ h.b_mem)
      ne_a := fun heq ↦ hS₂ (heq ▸ h.b'_mem)
      ne_b := fun heq ↦ hC''_not₂ (heq ▸ h.a'_mem)
      ne_c := fun heq ↦ hA''_not₂ (heq ▸ h.c'_mem)
      ray_ab := fun hcol ↦ by
        have hBS : B ≠ S := fun heq ↦ hS₁ (heq ▸ h.b_mem)
        have hA'_on : A' ∈ join (L := L) hBB' :=
          mem_of_collinearTriple hBS hcol (mem_join_left hBB')
            ((collinearTriple_iff_mem_join hBB').mp hpersp.2.1)
        exact hB_not₂ (line_eq_of_mem_mem h.a'b'_ne hA'_on (mem_join_right hBB')
          h.a'_mem h.b'_mem ▸ mem_join_left hBB')
      ray_ac := fun hcol ↦ by
        have hBS : B ≠ S := fun heq ↦ hS₁ (heq ▸ h.b_mem)
        have hC'_on : C' ∈ join (L := L) hBB' :=
          mem_of_collinearTriple hBS hcol (mem_join_left hBB')
            ((collinearTriple_iff_mem_join hBB').mp hpersp.2.1)
        exact hB_not₂ (line_eq_of_mem_mem h.b'c'_ne (mem_join_right hBB') hC'_on
          h.b'_mem h.c'_mem ▸ mem_join_left hBB')
      ray_bc := fun hcol ↦
        hB_not₂ (mem_of_collinearTriple h.a'c'_ne hcol.rotateLeft h.a'_mem h.c'_mem) }
  have hC''A'' : C'' ≠ A'' := htri₂.ne₂₃
  have hline_ne : l₂ ≠ join (L := L) hC''A'' :=
    fun heq ↦ hC''_not₂ (heq ▸ mem_join_left hC''A'')
  let M' : P := meet hline_ne
  have hinter : IsSideIntersections L S A' C' B' C'' A'' A C M' :=
    { x_ab := hpersp.1.rotateRight.swap₂₃
      x_a'b' := hC''₁.rotateLeft
      y_ac := hpersp.2.2.rotateRight.swap₂₃
      y_a'c' := hA''₂.swap₂₃
      z_bc := ⟨l₂, h.a'_mem, h.c'_mem, mem_meet_left hline_ne⟩
      z_b'c' := ⟨join hC''A'', mem_join_left hC''A'', mem_join_right hC''A'',
        mem_meet_right hline_ne⟩ }
  have hcol_M' : CollinearTriple L A C M' :=
    hwLD S A' C' B' C'' A'' B A C M' hpair hinter
      ⟨l₁, h.b_mem, h.a_mem, h.c_mem⟩ ⟨l₂, h.b'_mem, h.a'_mem, h.c'_mem⟩
  have hM'_mem₁ : M' ∈ l₁ := mem_of_collinearTriple h.ac_ne hcol_M' h.a_mem h.c_mem
  have hM'_eq : M' = M :=
    point_eq_of_mem_mem h.lines_ne hM'_mem₁ h.m_mem₁ (mem_meet_left hline_ne) h.m_mem₂
  exact ⟨join hC''A'', hM'_eq ▸ mem_meet_right hline_ne,
    mem_join_left hC''A'', mem_join_right hC''A''⟩

/-- The strong perspective Pappus theorem implies the weak Little-Desargues theorem. -/
theorem spp_implies_wld (hsPP : StrongPerspectivePappus P L) : WeakLittleDesargues P L := by
  intro A B C A' B' C' S X Y Z h hi hSXY hA'BC
  have _ : Nontrivial P := ProjectivePlane.nontrivial_points (L := L)
  have hSX : S ≠ X := (h.inter_ne_center hi.x_ab).symm
  have hSY : S ≠ Y := (h.swap₂₃.inter_ne_center hi.y_ac).symm
  have hXY : X ≠ Y := h.inter_ne_inter₁₂ hi
  have hBC : B ≠ C := h.tri₁.ne₂₃
  have hXA : X ≠ A := h.inter_ne_left hi.x_a'b'
  have hXB : X ≠ B := h.inter_ne_right hi.x_a'b'
  have hYC : Y ≠ C := h.swap₂₃.inter_ne_right hi.y_a'c'
  let l₁ : L := join hSX
  let l₂ : L := join hBC
  have hY_mem₁ : Y ∈ l₁ := (collinearTriple_iff_mem_join hSX).mp hSXY
  have hA'_mem₂ : A' ∈ l₂ := (collinearTriple_iff_mem_join hBC).mp hA'BC.rotateLeft
  have hS_not₂ : S ∉ l₂ := fun hS ↦
    h.ray_bc ⟨l₂, hS, mem_join_left hBC, mem_join_right hBC⟩
  have hl₁₂ : l₁ ≠ l₂ := fun heq ↦ hS_not₂ (heq ▸ mem_join_left hSX)
  let M : P := meet hl₁₂
  have hX_not₂ : X ∉ l₂ := fun hX₂ ↦ by
    have hAB_ne_BC : join (L := L) h.tri₁.ne₁₂ ≠ l₂ := fun heq ↦
      h.tri₁ ⟨l₂, heq ▸ mem_join_left h.tri₁.ne₁₂, mem_join_left hBC, mem_join_right hBC⟩
    exact hXB (point_eq_of_mem_mem hAB_ne_BC
      ((collinearTriple_iff_mem_join h.tri₁.ne₁₂).mp hi.x_ab) (mem_join_right h.tri₁.ne₁₂)
      hX₂ (mem_join_left hBC))
  have hY_not₂ : Y ∉ l₂ := fun hY₂ ↦ by
    have hAC_ne_BC : join (L := L) h.tri₁.ne₁₃ ≠ l₂ := fun heq ↦
      h.tri₁ ⟨l₂, heq ▸ mem_join_left h.tri₁.ne₁₃, mem_join_left hBC, mem_join_right hBC⟩
    exact hYC (point_eq_of_mem_mem hAC_ne_BC
      ((collinearTriple_iff_mem_join h.tri₁.ne₁₃).mp hi.y_ac) (mem_join_right h.tri₁.ne₁₃)
      hY₂ (mem_join_right hBC))
  have hB_not₁ : B ∉ l₁ := fun hB₁ ↦ by
    have hA_on₁ : A ∈ l₁ :=
      mem_of_collinearTriple hXB.symm hi.x_ab.rotateLeft hB₁ (mem_join_right hSX)
    exact h.ray_ab ⟨l₁, mem_join_left hSX, hA_on₁, hB₁⟩
  have hC_not₁ : C ∉ l₁ := fun hC₁ ↦ by
    have hA_on₁ : A ∈ l₁ :=
      mem_of_collinearTriple hYC.symm hi.y_ac.rotateLeft hC₁ hY_mem₁
    exact h.ray_ac ⟨l₁, mem_join_left hSX, hA_on₁, hC₁⟩
  have hA_not₁ : A ∉ l₁ := fun hA₁ ↦ by
    have hB_on₁ : B ∈ l₁ :=
      mem_of_collinearTriple hXA.symm hi.x_ab.swap₂₃ hA₁ (mem_join_right hSX)
    exact hB_not₁ hB_on₁
  have hA'_not₁ : A' ∉ l₁ := fun hA'₁ ↦ by
    have hA_on₁ : A ∈ l₁ :=
      mem_of_collinearTriple h.center_ne_a' h.persp.1.rotateRight.swap₂₃ (mem_join_left hSX) hA'₁
    exact hA_not₁ hA_on₁
  have hA'B : A' ≠ B := fun heq ↦ h.ray_ab (heq ▸ h.persp.1.rotateRight)
  have hA'C : A' ≠ C := fun heq ↦ h.ray_ac (heq ▸ h.persp.1.rotateRight)
  have hcfg : IsPappusConfig L Y S X C A' B l₁ l₂ M :=
    { lines_ne := hl₁₂
      m_mem₁ := mem_meet_left hl₁₂
      m_mem₂ := mem_meet_right hl₁₂
      a_mem := hY_mem₁
      b_mem := mem_join_left hSX
      c_mem := mem_join_right hSX
      a'_mem := mem_join_right hBC
      b'_mem := hA'_mem₂
      c'_mem := mem_join_left hBC
      ab_ne := hSY.symm
      ac_ne := hXY.symm
      bc_ne := hSX
      a'b'_ne := hA'C.symm
      a'c'_ne := hBC.symm
      b'c'_ne := hA'B
      a_ne_m := fun heq ↦ hY_not₂ (heq ▸ mem_meet_right hl₁₂)
      b_ne_m := fun heq ↦ hS_not₂ (heq ▸ mem_meet_right hl₁₂)
      c_ne_m := fun heq ↦ hX_not₂ (heq ▸ mem_meet_right hl₁₂)
      a'_ne_m := fun heq ↦ hC_not₁ (heq ▸ mem_meet_left hl₁₂)
      b'_ne_m := fun heq ↦ hA'_not₁ (heq ▸ mem_meet_left hl₁₂)
      c'_ne_m := fun heq ↦ hB_not₁ (heq ▸ mem_meet_left hl₁₂) }
  have hA_not₂ : A ∉ l₂ := fun hA₂ ↦ h.tri₁ ⟨l₂, hA₂, mem_join_left hBC, mem_join_right hBC⟩
  have hcol_M : CollinearTriple L M C' B' :=
    hsPP Y S X C A' B l₁ l₂ M A B' C' hcfg
      ⟨hi.y_ac.rotateRight.swap₂₃, h.persp.1.rotateRight.swap₂₃, hi.x_ab.swap₁₃⟩
      hA_not₁ hA_not₂
      h.persp.2.1.rotateRight hi.x_a'b'.swap₂₃ hi.y_a'c'.rotateRight h.persp.2.2.swap₂₃
  have hside_ne : l₂ ≠ join (L := L) h.tri₂.ne₂₃ :=
    h.swap₁₂.swap₂₃.side_ne_side hBC h.tri₂.ne₂₃
  have hM_eq_Z : M = Z := point_eq_of_mem_mem hside_ne
    (mem_meet_right hl₁₂) ((collinearTriple_iff_mem_join hBC).mp hi.z_bc)
    ((collinearTriple_iff_mem_join h.tri₂.ne₂₃).mp hcol_M.rotateLeft.swap₁₂)
    ((collinearTriple_iff_mem_join h.tri₂.ne₂₃).mp hi.z_b'c')
  exact ⟨l₁, mem_join_right hSX, hY_mem₁, hM_eq_Z ▸ mem_meet_left hl₁₂⟩

/-- Equivalence of the weak Little-Desargues theorem and the strong perspective Pappus theorem. -/
theorem wld_iff_spp : WeakLittleDesargues P L ↔ StrongPerspectivePappus P L :=
  ⟨wld_implies_spp, spp_implies_wld⟩

/-- The weak Little-Desargues theorem implies the Little-Pappus theorem. -/
theorem wld_implies_lp (hwLD : WeakLittleDesargues P L) : LittlePappus P L := by
  intro A B C A' B' C' l₁ l₂ M A'' B'' C'' h hx hcol
  have hsPP : StrongPerspectivePappus P L := wld_implies_spp hwLD
  have hAA' : A ≠ A' := ne_of_mem_lines h.lines_ne h.m_mem₁ h.m_mem₂ h.a_mem h.a_ne_m h.a'_mem
  have hBB' : B ≠ B' := ne_of_mem_lines h.lines_ne h.m_mem₁ h.m_mem₂ h.b_mem h.b_ne_m h.b'_mem
  have hray_ne : join (L := L) hAA' ≠ join (L := L) hBB' :=
    join_ne_join_of_cross h.lines_ne h.m_mem₁ h.m_mem₂
      h.a_mem h.b_mem h.ab_ne h.a'_mem h.a'_ne_m hAA' hBB'
  let S : P := meet hray_ne
  have hSAA' : CollinearTriple L A A' S :=
    (collinearTriple_iff_mem_join hAA').mpr (mem_meet_left hray_ne)
  have hSBB' : CollinearTriple L B B' S :=
    (collinearTriple_iff_mem_join hBB').mpr (mem_meet_right hray_ne)
  have hS_not₁ : S ∉ l₁ := cross_not_mem₁ h.lines_ne h.m_mem₁ h.m_mem₂ h.a_mem h.b_mem h.ab_ne
    h.a'_mem h.a'_ne_m h.b'_mem h.b'_ne_m hSAA' hSBB'
  have hS_not₂ : S ∉ l₂ := cross_not_mem₂ h.lines_ne h.m_mem₁ h.m_mem₂
    h.a_mem h.a_ne_m h.b_mem h.b_ne_m h.a'_mem h.b'_mem h.a'b'_ne hSAA' hSBB'
  have hSC : S ≠ C := fun heq ↦ hS_not₁ (heq ▸ h.c_mem)
  have hSC_ne₂ : join (L := L) hSC ≠ l₂ := fun heq ↦ hS_not₂ (heq ▸ mem_join_left hSC)
  let C's : P := meet hSC_ne₂
  have hC's_mem₂ : C's ∈ l₂ := mem_meet_right hSC_ne₂
  have hC's_ne_M : C's ≠ M := fun heq ↦ by
    have hM_on : M ∈ join (L := L) hSC := heq ▸ mem_meet_left hSC_ne₂
    have hSC_eq₁ : join (L := L) hSC = l₁ :=
      line_eq_of_mem_mem h.c_ne_m (mem_join_right hSC) hM_on h.c_mem h.m_mem₁
    exact hS_not₁ (hSC_eq₁ ▸ mem_join_left hSC)
  have hC's_ne_A' : C's ≠ A' := fun heq ↦ by
    have hSA' : S ≠ A' := fun h' ↦ hS_not₂ (h' ▸ h.a'_mem)
    have hA'_on : A' ∈ join (L := L) hSC := heq ▸ mem_meet_left hSC_ne₂
    have hSC_eq : join (L := L) hSC = join (L := L) hAA' :=
      line_eq_of_mem_mem hSA' (mem_join_left hSC) hA'_on
        (mem_meet_left hray_ne) (mem_join_right hAA')
    have hC_on : C ∈ join (L := L) hAA' := hSC_eq ▸ mem_join_right hSC
    exact join_ne_base₁ h.lines_ne h.m_mem₁ h.m_mem₂ h.a'_mem h.a'_ne_m hAA'
      (line_eq_of_mem_mem h.ac_ne (mem_join_left hAA') hC_on h.a_mem h.c_mem)
  have hC's_ne_B' : C's ≠ B' := fun heq ↦ by
    have hSB' : S ≠ B' := fun h' ↦ hS_not₂ (h' ▸ h.b'_mem)
    have hB'_on : B' ∈ join (L := L) hSC := heq ▸ mem_meet_left hSC_ne₂
    have hSC_eq : join (L := L) hSC = join (L := L) hBB' :=
      line_eq_of_mem_mem hSB' (mem_join_left hSC) hB'_on
        (mem_meet_right hray_ne) (mem_join_right hBB')
    have hC_on : C ∈ join (L := L) hBB' := hSC_eq ▸ mem_join_right hSC
    exact join_ne_base₁ h.lines_ne h.m_mem₁ h.m_mem₂ h.b'_mem h.b'_ne_m hBB'
      (line_eq_of_mem_mem h.bc_ne (mem_join_left hBB') hC_on h.b_mem h.c_mem)
  have hcfg' : IsPappusConfig L A B C A' B' C's l₁ l₂ M :=
    { lines_ne := h.lines_ne
      m_mem₁ := h.m_mem₁
      m_mem₂ := h.m_mem₂
      a_mem := h.a_mem
      b_mem := h.b_mem
      c_mem := h.c_mem
      a'_mem := h.a'_mem
      b'_mem := h.b'_mem
      c'_mem := hC's_mem₂
      ab_ne := h.ab_ne
      ac_ne := h.ac_ne
      bc_ne := h.bc_ne
      a'b'_ne := h.a'b'_ne
      a'c'_ne := hC's_ne_A'.symm
      b'c'_ne := hC's_ne_B'.symm
      a_ne_m := h.a_ne_m
      b_ne_m := h.b_ne_m
      c_ne_m := h.c_ne_m
      a'_ne_m := h.a'_ne_m
      b'_ne_m := h.b'_ne_m
      c'_ne_m := hC's_ne_M }
  have hBC's : B ≠ C's := ne_of_mem_lines h.lines_ne h.m_mem₁ h.m_mem₂ h.b_mem h.b_ne_m hC's_mem₂
  have hCB' : C ≠ B' := ne_of_mem_lines h.lines_ne h.m_mem₁ h.m_mem₂ h.c_mem h.c_ne_m h.b'_mem
  have hcross_ne : join (L := L) hBC's ≠ join (L := L) hCB' :=
    join_ne_join_of_cross h.lines_ne h.m_mem₁ h.m_mem₂
      h.b_mem h.c_mem h.bc_ne hC's_mem₂ hC's_ne_M hBC's hCB'
  let A''s : P := meet hcross_ne
  have hcol_s : CollinearTriple L M C'' A''s :=
    hsPP A B C A' B' C's l₁ l₂ M S A''s C'' hcfg'
      ⟨hSAA', hSBB', ⟨join hSC, mem_join_right hSC, mem_meet_left hSC_ne₂, mem_join_left hSC⟩⟩
      hS_not₁ hS_not₂
      ((collinearTriple_iff_mem_join hBC's).mpr (mem_meet_left hcross_ne))
      ((collinearTriple_iff_mem_join hCB').mpr (mem_meet_right hcross_ne)).swap₁₂
      hx.c''_ab' hx.c''_a'b
  have hC''_not₁ : C'' ∉ l₁ := cross_not_mem₁ h.lines_ne h.m_mem₁ h.m_mem₂ h.a_mem h.b_mem h.ab_ne
    h.b'_mem h.b'_ne_m h.a'_mem h.a'_ne_m hx.c''_ab' hx.c''_a'b.swap₁₂
  have hMC'' : M ≠ C'' := fun heq ↦ hC''_not₁ (heq ▸ h.m_mem₁)
  have hMC''_ne_CB' : join (L := L) hMC'' ≠ join (L := L) hCB' := fun heq ↦
    not_mem_join_inter h.lines_ne h.m_mem₁ h.m_mem₂ h.c_mem h.c_ne_m h.b'_mem h.b'_ne_m hCB'
      (heq ▸ mem_join_left hMC'')
  have hA''s_eq : A''s = A'' := point_eq_of_mem_mem hMC''_ne_CB'
    ((collinearTriple_iff_mem_join hMC'').mp hcol_s)
    ((collinearTriple_iff_mem_join hMC'').mp hcol)
    (mem_meet_right hcross_ne)
    ((collinearTriple_iff_mem_join hCB').mp hx.a''_b'c.swap₁₂)
  have hA''_not₁ : A'' ∉ l₁ := cross_not_mem₁ h.lines_ne h.m_mem₁ h.m_mem₂ h.b_mem h.c_mem h.bc_ne
    h.c'_mem h.c'_ne_m h.b'_mem h.b'_ne_m hx.a''_bc' hx.a''_b'c.swap₁₂
  have hBA'' : B ≠ A'' := fun heq ↦ hA''_not₁ (heq ▸ h.b_mem)
  have hBC' : B ≠ C' := ne_of_mem_lines h.lines_ne h.m_mem₁ h.m_mem₂ h.b_mem h.b_ne_m h.c'_mem
  have hjoin_eq : join (L := L) hBC's = join (L := L) hBC' :=
    line_eq_of_mem_mem hBA'' (mem_join_left hBC's) (hA''s_eq ▸ mem_meet_left hcross_ne)
      (mem_join_left hBC') ((collinearTriple_iff_mem_join hBC').mp hx.a''_bc')
  have hC's_eq : C's = C' := point_eq_of_mem_mem
    (join_ne_base₂ h.lines_ne h.m_mem₁ h.m_mem₂ h.b_mem h.b_ne_m hBC')
    (hjoin_eq ▸ mem_join_right hBC's) (mem_join_right hBC') hC's_mem₂ h.c'_mem
  have hSCC' : CollinearTriple L C C' S :=
    hC's_eq ▸ ⟨join hSC, mem_join_right hSC, mem_meet_left hSC_ne₂, mem_join_left hSC⟩
  exact spp_implies_pp hsPP A B C A' B' C' l₁ l₂ M S A'' B'' C'' h
    ⟨hSAA', hSBB', hSCC'⟩ hS_not₁ hS_not₂ hx

end PerspectivePappusAndBridge

end Papers.arxiv_2305_08859
