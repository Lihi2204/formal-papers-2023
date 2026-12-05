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

public import PaperLib.Combinatorics.Configuration.Desargues

/-!
# Planes of Incidence and Configuration Statements

This module defines the synthetic incidence-plane primitives and the configuration statements
studied in Ákos G. Horváth, *"The bridge between Desargues' and Pappus' theorems"*
(`arXiv:2305.08859v1`), built on Mathlib's `Configuration.ProjectivePlane` and
`PaperLib.Combinatorics.Configuration.Desargues`.

## Main definitions

- `IsPlaneOfIncidence`: Axioms P1, P2, P3 (Section 2), proved equivalent to
  `Nonempty (Configuration.ProjectivePlane P L)`.
- `ConcurrentTriple`: concurrency of three lines (dual to `Configuration.CollinearTriple`).
- `IsPerspectiveTrianglePair`, `IsSideIntersections`, `IsAxialTrianglePair`:
  non-degenerate triangle-perspectivity and side-intersection predicates.
- `IsPappusConfig`, `IsPappusCrossPoints`, `IsDualPappusConfig`, `IsDualPappusJoinLines`:
  non-degenerate Pappus and Pappus–Brianchon configuration predicates.
- Configuration theorems: `DesarguesForward`, `DesarguesConverse`, `Desargues`,
  `LittleDesargues`, `HomologueDesargues`, `WeakLittleDesargues`,
  `ConverseWeakLittleDesargues`, `WeakDesargues`, `CollapsingDesargues`,
  `Pappus`, `PappusBrianchon`, `StrongPerspectivePappus`, `PerspectivePappus`, `LittlePappus`.
-/

@[expose] public section

namespace Papers.arxiv_2305_08859

open Configuration

section IncidenceBasics

/-- Three lines `l₁, l₂, l₃` in a configuration `(P, L)` are *concurrent* if they pass through a
common point `p : P`. -/
def ConcurrentTriple (P : Type*) {L : Type*} [Membership P L] (l₁ l₂ l₃ : L) : Prop :=
  ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃

variable {P L : Type*} [Membership P L]

/-- Definitional unfolding of `ConcurrentTriple`. -/
lemma concurrentTriple_def (l₁ l₂ l₃ : L) :
    ConcurrentTriple P l₁ l₂ l₃ = ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ := rfl

/-- Explicit characterization of `ConcurrentTriple`. -/
@[simp] lemma concurrentTriple_iff {l₁ l₂ l₃ : L} :
    ConcurrentTriple P l₁ l₂ l₃ ↔ ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ := Iff.rfl

/-- Symmetry of `ConcurrentTriple` under swapping the first two lines. -/
lemma ConcurrentTriple.swap₁₂ {l₁ l₂ l₃ : L} (h : ConcurrentTriple P l₁ l₂ l₃) :
    ConcurrentTriple P l₂ l₁ l₃ :=
  let ⟨p, h₁, h₂, h₃⟩ := h; ⟨p, h₂, h₁, h₃⟩

/-- Symmetry of `ConcurrentTriple` under swapping the last two lines. -/
lemma ConcurrentTriple.swap₂₃ {l₁ l₂ l₃ : L} (h : ConcurrentTriple P l₁ l₂ l₃) :
    ConcurrentTriple P l₁ l₃ l₂ :=
  let ⟨p, h₁, h₂, h₃⟩ := h; ⟨p, h₁, h₃, h₂⟩

end IncidenceBasics

section PlaneOfIncidence

/-- Axioms P1, P2, P3 of a *plane of incidence* (Section 2, `projectiveplane_DM.tex:126-134`):
two distinct points determine a unique line, two distinct lines determine a unique point, and
there exist four pairwise distinct points no three of which are collinear. -/
def IsPlaneOfIncidence (P L : Type*) [Membership P L] : Prop :=
  (∀ {p₁ p₂ : P}, p₁ ≠ p₂ → ∃! l : L, p₁ ∈ l ∧ p₂ ∈ l) ∧
  (∀ {l₁ l₂ : L}, l₁ ≠ l₂ → ∃! p : P, p ∈ l₁ ∧ p ∈ l₂) ∧
  (∃ a b c d : P,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    IsTriangle L a b c ∧ IsTriangle L a b d ∧ IsTriangle L a c d ∧ IsTriangle L b c d)

/-- Definitional unfolding of `IsPlaneOfIncidence`. -/
lemma isPlaneOfIncidence_def (P L : Type*) [Membership P L] :
    IsPlaneOfIncidence P L =
      ((∀ {p₁ p₂ : P}, p₁ ≠ p₂ → ∃! l : L, p₁ ∈ l ∧ p₂ ∈ l) ∧
       (∀ {l₁ l₂ : L}, l₁ ≠ l₂ → ∃! p : P, p ∈ l₁ ∧ p ∈ l₂) ∧
       (∃ a b c d : P,
         a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
         IsTriangle L a b c ∧ IsTriangle L a b d ∧ IsTriangle L a c d ∧ IsTriangle L b c d)) :=
  rfl

variable {P L : Type*} [Membership P L]

/-- Explicit characterization of `IsPlaneOfIncidence`. -/
@[simp] lemma isPlaneOfIncidence_iff :
    IsPlaneOfIncidence P L ↔
      (∀ {p₁ p₂ : P}, p₁ ≠ p₂ → ∃! l : L, p₁ ∈ l ∧ p₂ ∈ l) ∧
      (∀ {l₁ l₂ : L}, l₁ ≠ l₂ → ∃! p : P, p ∈ l₁ ∧ p ∈ l₂) ∧
      (∃ a b c d : P,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        IsTriangle L a b c ∧ IsTriangle L a b d ∧ IsTriangle L a c d ∧ IsTriangle L b c d) :=
  Iff.rfl

/-- Every `Configuration.ProjectivePlane` satisfies Axioms P1, P2, P3 (`IsPlaneOfIncidence`). -/
theorem isPlaneOfIncidence_of_projectivePlane [ProjectivePlane P L] :
    IsPlaneOfIncidence P L := by
  refine ⟨fun {p₁ p₂} h ↦ HasLines.existsUnique_line P L p₁ p₂ h,
    fun {l₁ l₂} h ↦ HasPoints.existsUnique_point P L l₁ l₂ h, ?_⟩
  have _ : Nontrivial P := ProjectivePlane.nontrivial_points (L := L)
  obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, h₁₂, h₁₃, h₂₁, h₂₂, h₂₃, h₃₁, h₃₂, h₃₃⟩ :=
    ProjectivePlane.exists_config (P := P) (L := L)
  have hl₁₂ : l₁ ≠ l₂ := fun h ↦ h₂₁ (h ▸ h₂₂)
  have hl₁₃ : l₁ ≠ l₃ := fun h ↦ h₂₁ (h ▸ h₂₃)
  have hl₂₃ : l₂ ≠ l₃ := fun h ↦ h₃₃ (h ▸ h₃₂)
  let q₁ : P := HasPoints.mkPoint hl₁₂
  let q₂ : P := HasPoints.mkPoint hl₁₃
  have hq₁ : q₁ ∈ l₁ ∧ q₁ ∈ l₂ := HasPoints.mkPoint_ax hl₁₂
  have hq₂ : q₂ ∈ l₁ ∧ q₂ ∈ l₃ := HasPoints.mkPoint_ax hl₁₃
  have hq₁_ne_p₂ : q₁ ≠ p₂ := fun h ↦ h₂₁ (h ▸ hq₁.1)
  have hq₂_ne_p₂ : q₂ ≠ p₂ := fun h ↦ h₂₁ (h ▸ hq₂.1)
  have hq₁_ne_q₂ : q₁ ≠ q₂ := fun h ↦
    hq₁_ne_p₂ ((Nondegenerate.eq_or_eq hq₁.2 h₂₂ (h ▸ hq₂.2) h₂₃).resolve_right hl₂₃)
  have hp₂_ne_p₃ : p₂ ≠ p₃ := fun h ↦ h₃₃ (h ▸ h₂₃)
  by_cases hp₁₁ : p₁ ∈ l₁
  · have ht1 : IsTriangle L p₁ p₂ p₃ := by
      rintro ⟨l, h1, h2, h3⟩
      have hl : l = l₂ := (Nondegenerate.eq_or_eq h2 h3 h₂₂ h₃₂).resolve_left hp₂_ne_p₃
      exact h₁₂ (hl ▸ h1)
    have ht2 : IsTriangle L p₁ p₂ q₂ := by
      rintro ⟨l, h1, h2, hq⟩
      have hl : l = l₃ := (Nondegenerate.eq_or_eq h2 hq h₂₃ hq₂.2).resolve_left hq₂_ne_p₂.symm
      exact h₁₃ (hl ▸ h1)
    have ht3 : IsTriangle L p₁ p₃ q₂ := by
      rintro ⟨l, h1, h3, hq⟩
      have hp₁_ne_q₂ : p₁ ≠ q₂ := fun h ↦ h₁₃ (h ▸ hq₂.2)
      have hl : l = l₁ := (Nondegenerate.eq_or_eq h1 hq hp₁₁ hq₂.1).resolve_left hp₁_ne_q₂
      exact h₃₁ (hl ▸ h3)
    have ht4 : IsTriangle L p₂ p₃ q₂ := by
      rintro ⟨l, h2, h3, hq⟩
      have hl : l = l₂ := (Nondegenerate.eq_or_eq h2 h3 h₂₂ h₃₂).resolve_left hp₂_ne_p₃
      exact hq₂_ne_p₂ ((Nondegenerate.eq_or_eq (hl ▸ hq) h₂₂ hq₂.2 h₂₃).resolve_right hl₂₃)
    exact ⟨p₁, p₂, p₃, q₂, ht1.ne₁₂, ht1.ne₁₃, ht2.ne₁₃, ht1.ne₂₃, ht2.ne₂₃, ht3.ne₂₃,
      ht1, ht2, ht3, ht4⟩
  · have ht1 : IsTriangle L p₁ p₂ q₁ := by
      rintro ⟨l, h1, h2, hq⟩
      have hl : l = l₂ := (Nondegenerate.eq_or_eq h2 hq h₂₂ hq₁.2).resolve_left hq₁_ne_p₂.symm
      exact h₁₂ (hl ▸ h1)
    have ht2 : IsTriangle L p₁ p₂ q₂ := by
      rintro ⟨l, h1, h2, hq⟩
      have hl : l = l₃ := (Nondegenerate.eq_or_eq h2 hq h₂₃ hq₂.2).resolve_left hq₂_ne_p₂.symm
      exact h₁₃ (hl ▸ h1)
    have ht3 : IsTriangle L p₁ q₁ q₂ := by
      rintro ⟨l, h1, hq1, hq2⟩
      have hl : l = l₁ := (Nondegenerate.eq_or_eq hq1 hq2 hq₁.1 hq₂.1).resolve_left hq₁_ne_q₂
      exact hp₁₁ (hl ▸ h1)
    have ht4 : IsTriangle L p₂ q₁ q₂ := by
      rintro ⟨l, h2, hq1, hq2⟩
      have hl : l = l₁ := (Nondegenerate.eq_or_eq hq1 hq2 hq₁.1 hq₂.1).resolve_left hq₁_ne_q₂
      exact h₂₁ (hl ▸ h2)
    exact ⟨p₁, p₂, q₁, q₂, ht1.ne₁₂, ht1.ne₁₃, ht2.ne₁₃, ht1.ne₂₃, ht2.ne₂₃, ht3.ne₂₃,
      ht1, ht2, ht3, ht4⟩

/-- Conversely, Axioms P1, P2, P3 (`IsPlaneOfIncidence`) yield a `Configuration.ProjectivePlane`. -/
@[instance_reducible]
noncomputable def projectivePlaneOfIsPlaneOfIncidence (h : IsPlaneOfIncidence P L) :
    ProjectivePlane P L := by
  classical
  have haux :
      Nondegenerate P L ∧
      ∃ (p₁ p₂ p₃ : P) (l₁ l₂ l₃ : L),
        p₁ ∉ l₂ ∧ p₁ ∉ l₃ ∧ p₂ ∉ l₁ ∧ p₂ ∈ l₂ ∧ p₂ ∈ l₃ ∧ p₃ ∉ l₁ ∧ p₃ ∈ l₂ ∧ p₃ ∉ l₃ := by
    rcases h with ⟨hjoin, hmeet, a, b, c, d, hab, hac, had, hbc, hbd, hcd, habc, habd, hacd, hbcd⟩
    have hnondeg : Nondegenerate P L :=
      { exists_point := fun l ↦ by
          by_contra hall
          push Not at hall
          exact habc ⟨l, hall a, hall b, hall c⟩
        exists_line := fun p ↦ by
          obtain ⟨l₁, hl₁, _⟩ := hjoin hab
          obtain ⟨l₂, hl₂, _⟩ := hjoin hcd
          by_cases hp₁ : p ∈ l₁
          · by_cases hp₂ : p ∈ l₂
            · obtain ⟨l₃, hl₃, _⟩ := hjoin hac
              by_cases hp₃ : p ∈ l₃
              · by_cases hp_a : p = a
                · subst hp_a; exact False.elim (hacd ⟨l₂, hp₂, hl₂.1, hl₂.2⟩)
                · have hl₁₃ : l₁ ≠ l₃ := fun heq ↦ habc ⟨l₁, hl₁.1, hl₁.2, heq ▸ hl₃.2⟩
                  exact False.elim (hp_a ((hmeet hl₁₃).unique ⟨hp₁, hp₃⟩ ⟨hl₁.1, hl₃.1⟩))
              · exact ⟨l₃, hp₃⟩
            · exact ⟨l₂, hp₂⟩
          · exact ⟨l₁, hp₁⟩
        eq_or_eq := fun {p₁ p₂ l₁ l₂} h11 h21 h12 h22 ↦ by
          by_cases hp : p₁ = p₂
          · exact Or.inl hp
          · exact Or.inr ((hjoin hp).unique ⟨h11, h21⟩ ⟨h12, h22⟩) }
    obtain ⟨l_ad, hl_ad, _⟩ := hjoin had
    obtain ⟨l_bc, hl_bc, _⟩ := hjoin hbc
    obtain ⟨l_bd, hl_bd, _⟩ := hjoin hbd
    refine ⟨hnondeg, a, b, c, l_ad, l_bc, l_bd, ?_, ?_, ?_, hl_bc.1, hl_bd.1, ?_, hl_bc.2, ?_⟩
    · exact fun ha ↦ habc ⟨l_bc, ha, hl_bc.1, hl_bc.2⟩
    · exact fun ha ↦ habd ⟨l_bd, ha, hl_bd.1, hl_bd.2⟩
    · exact fun hb ↦ habd ⟨l_ad, hl_ad.1, hb, hl_ad.2⟩
    · exact fun hc ↦ hacd ⟨l_ad, hl_ad.1, hc, hl_ad.2⟩
    · exact fun hc ↦ hbcd ⟨l_bd, hl_bd.1, hc, hl_bd.2⟩
  exact
    { toNondegenerate := haux.1
      mkPoint := fun hl ↦ (h.2.1 hl).choose
      mkPoint_ax := fun hl ↦ (h.2.1 hl).choose_spec.1
      mkLine := fun hp ↦ (h.1 hp).choose
      mkLine_ax := fun hp ↦ (h.1 hp).choose_spec.1
      exists_config := haux.2 }

/-- Axioms P1, P2, P3 (`IsPlaneOfIncidence`) are equivalent to `Nonempty (ProjectivePlane P L)`. -/
theorem nonempty_projectivePlane_iff_isPlaneOfIncidence :
    Nonempty (ProjectivePlane P L) ↔ IsPlaneOfIncidence P L :=
  ⟨fun ⟨_⟩ ↦ isPlaneOfIncidence_of_projectivePlane,
   fun h ↦ ⟨projectivePlaneOfIsPlaneOfIncidence h⟩⟩

end PlaneOfIncidence

section ProjectivePlaneHelpers

/-- Every projective plane has at least two distinct lines. -/
lemma nontrivial_lines (P : Type*) {L : Type*} [Membership P L] [ProjectivePlane P L] :
    Nontrivial L := by
  obtain ⟨_, _, p₃, _, l₂, l₃, _, _, _, _, _, _, h₃₂, h₃₃⟩ :=
    ProjectivePlane.exists_config (P := P) (L := L)
  exact ⟨⟨l₂, l₃, fun h ↦ h₃₃ (h ▸ h₃₂)⟩⟩

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]

/-- Unique line joining two distinct points. -/
def join {p q : P} (h : p ≠ q) : L := HasLines.mkLine h

/-- Definitional unfolding of `join`. -/
lemma join_def {p q : P} (h : p ≠ q) : join (L := L) h = HasLines.mkLine h := rfl

/-- The first endpoint lies on `join h`. -/
lemma mem_join_left {p q : P} (h : p ≠ q) : p ∈ join (L := L) h := (HasLines.mkLine_ax h).1

/-- The second endpoint lies on `join h`. -/
lemma mem_join_right {p q : P} (h : p ≠ q) : q ∈ join (L := L) h := (HasLines.mkLine_ax h).2

/-- Any line through distinct `p, q` equals `join h`. -/
lemma eq_join_of_mem {p q : P} {l : L} (h : p ≠ q) (hp : p ∈ l) (hq : q ∈ l) :
    l = join (L := L) h :=
  (Nondegenerate.eq_or_eq hp hq (mem_join_left h) (mem_join_right h)).resolve_left h

/-- Unique intersection point of two distinct lines. -/
def meet {l₁ l₂ : L} (h : l₁ ≠ l₂) : P := HasPoints.mkPoint h

/-- Definitional unfolding of `meet`. -/
lemma meet_def {l₁ l₂ : L} (h : l₁ ≠ l₂) : meet (P := P) h = HasPoints.mkPoint h := rfl

/-- `meet h` lies on the first line. -/
lemma mem_meet_left {l₁ l₂ : L} (h : l₁ ≠ l₂) : meet (P := P) h ∈ l₁ := (HasPoints.mkPoint_ax h).1

/-- `meet h` lies on the second line. -/
lemma mem_meet_right {l₁ l₂ : L} (h : l₁ ≠ l₂) : meet (P := P) h ∈ l₂ := (HasPoints.mkPoint_ax h).2

/-- Any point lying on distinct lines `l₁, l₂` equals `meet h`. -/
lemma eq_meet_of_mem {l₁ l₂ : L} {p : P} (h : l₁ ≠ l₂) (h₁ : p ∈ l₁) (h₂ : p ∈ l₂) :
    p = meet (P := P) h :=
  (Nondegenerate.eq_or_eq h₁ (mem_meet_left h) h₂ (mem_meet_right h)).resolve_right h

/-- Two lines sharing two distinct points are equal. -/
lemma line_eq_of_mem_mem {p q : P} {l₁ l₂ : L} (hpq : p ≠ q)
    (hp₁ : p ∈ l₁) (hq₁ : q ∈ l₁) (hp₂ : p ∈ l₂) (hq₂ : q ∈ l₂) : l₁ = l₂ :=
  (Nondegenerate.eq_or_eq hp₁ hq₁ hp₂ hq₂).resolve_left hpq

/-- Two points lying on two distinct lines are equal. -/
lemma point_eq_of_mem_mem {p q : P} {l₁ l₂ : L} (hl : l₁ ≠ l₂)
    (hp₁ : p ∈ l₁) (hq₁ : q ∈ l₁) (hp₂ : p ∈ l₂) (hq₂ : q ∈ l₂) : p = q :=
  (Nondegenerate.eq_or_eq hp₁ hq₁ hp₂ hq₂).resolve_right hl

/-- If `a, b, c` are collinear with `a ≠ b`, and `a, b ∈ l`, then `c ∈ l`. -/
lemma mem_of_collinearTriple {a b c : P} {l : L} (hab : a ≠ b)
    (hcol : CollinearTriple L a b c) (ha : a ∈ l) (hb : b ∈ l) : c ∈ l := by
  obtain ⟨m, hma, hmb, hmc⟩ := hcol
  have hm : m = l := line_eq_of_mem_mem hab hma hmb ha hb
  exact hm ▸ hmc

/-- Characterization of `CollinearTriple L a b c` when `a ≠ b`: `c` lies on `join hab`. -/
lemma collinearTriple_iff_mem_join {a b c : P} (hab : a ≠ b) :
    CollinearTriple L a b c ↔ c ∈ join (L := L) hab :=
  ⟨fun h ↦ mem_of_collinearTriple hab h (mem_join_left hab) (mem_join_right hab),
   fun hc ↦ ⟨join hab, mem_join_left hab, mem_join_right hab, hc⟩⟩

/-- Transitivity of collinearity through two distinct base points `a ≠ b`. -/
lemma collinearTriple_trans {a b c d : P} (hab : a ≠ b)
    (hc : CollinearTriple L a b c) (hd : CollinearTriple L a b d) :
    CollinearTriple L a c d :=
  ⟨join hab, mem_join_left hab,
    (collinearTriple_iff_mem_join hab).mp hc,
    (collinearTriple_iff_mem_join hab).mp hd⟩

/-- Transitivity of collinearity retaining the second base point `b`. -/
lemma collinearTriple_trans_right {a b c d : P} (hab : a ≠ b)
    (hc : CollinearTriple L a b c) (hd : CollinearTriple L a b d) :
    CollinearTriple L b c d :=
  collinearTriple_trans hab.symm hc.swap₁₂ hd.swap₁₂

/-- Collinearity of three points lying on the line through `a ≠ b`. -/
lemma collinearTriple_of_two {a b c d e : P} (hab : a ≠ b)
    (hc : CollinearTriple L a b c) (hd : CollinearTriple L a b d)
    (he : CollinearTriple L a b e) : CollinearTriple L c d e :=
  ⟨join hab,
    (collinearTriple_iff_mem_join hab).mp hc,
    (collinearTriple_iff_mem_join hab).mp hd,
    (collinearTriple_iff_mem_join hab).mp he⟩

/-- If `a ≠ b` and `c ≠ d` determine distinct lines, they have a unique intersection point. -/
lemma existsUnique_inter_collinear {a b c d : P} (hab : a ≠ b) (hcd : c ≠ d)
    (hne : join (L := L) hab ≠ join (L := L) hcd) :
    ∃! x : P, CollinearTriple L a b x ∧ CollinearTriple L c d x := by
  refine ⟨meet hne, ⟨(collinearTriple_iff_mem_join hab).mpr (mem_meet_left hne),
    (collinearTriple_iff_mem_join hcd).mpr (mem_meet_right hne)⟩, fun y ⟨hy₁, hy₂⟩ ↦ ?_⟩
  exact eq_meet_of_mem hne ((collinearTriple_iff_mem_join hab).mp hy₁)
    ((collinearTriple_iff_mem_join hcd).mp hy₂)

/-- Uniqueness of the intersection point of two distinct lines specified by point pairs. -/
lemma eq_of_collinear_inter {a b c d x y : P} (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ¬ CollinearTriple L a b c ∨ ¬ CollinearTriple L a b d)
    (hx₁ : CollinearTriple L a b x) (hx₂ : CollinearTriple L c d x)
    (hy₁ : CollinearTriple L a b y) (hy₂ : CollinearTriple L c d y) : x = y := by
  have hline : join (L := L) hab ≠ join (L := L) hcd := by
    intro heq
    rcases hne with hnc | hnd
    · exact hnc ((collinearTriple_iff_mem_join hab).mpr (heq ▸ mem_join_left hcd))
    · exact hnd ((collinearTriple_iff_mem_join hab).mpr (heq ▸ mem_join_right hcd))
  exact point_eq_of_mem_mem hline
    ((collinearTriple_iff_mem_join hab).mp hx₁) ((collinearTriple_iff_mem_join hab).mp hy₁)
    ((collinearTriple_iff_mem_join hcd).mp hx₂) ((collinearTriple_iff_mem_join hcd).mp hy₂)

/-- `join hab = join hcd` iff both `c` and `d` are collinear with `a` and `b`. -/
lemma join_eq_join_iff {a b c d : P} (hab : a ≠ b) (hcd : c ≠ d) :
    join (L := L) hab = join (L := L) hcd ↔
      CollinearTriple L a b c ∧ CollinearTriple L a b d := by
  constructor
  · intro heq
    exact ⟨(collinearTriple_iff_mem_join hab).mpr (heq ▸ mem_join_left hcd),
           (collinearTriple_iff_mem_join hab).mpr (heq ▸ mem_join_right hcd)⟩
  · rintro ⟨hc, hd⟩
    exact eq_join_of_mem hcd ((collinearTriple_iff_mem_join hab).mp hc)
      ((collinearTriple_iff_mem_join hab).mp hd)

end ProjectivePlaneHelpers

section DesarguesStructures

/-- Two triangles `(A, B, C)` and `(A', B', C')` are a non-degenerate *perspective triangle pair*
from center `S` if both are triangles, they are perspective from `S`, `S` is distinct from all
six vertices, corresponding vertices are distinct, and the three perspective rays `SA, SB, SC`
are pairwise distinct. -/
structure IsPerspectiveTrianglePair (L : Type*) {P : Type*} [Membership P L]
    (A B C A' B' C' S : P) : Prop where
  /-- The first triple forms a triangle. -/
  tri₁ : IsTriangle L A B C
  /-- The second triple forms a triangle. -/
  tri₂ : IsTriangle L A' B' C'
  /-- The two triangles are in perspective from `S`. -/
  persp : InPerspectiveFromPoint L A B C A' B' C' S
  /-- The center `S` differs from `A`. -/
  center_ne_a : S ≠ A
  /-- The center `S` differs from `B`. -/
  center_ne_b : S ≠ B
  /-- The center `S` differs from `C`. -/
  center_ne_c : S ≠ C
  /-- The center `S` differs from `A'`. -/
  center_ne_a' : S ≠ A'
  /-- The center `S` differs from `B'`. -/
  center_ne_b' : S ≠ B'
  /-- The center `S` differs from `C'`. -/
  center_ne_c' : S ≠ C'
  /-- `A` differs from `A'`. -/
  ne_a : A ≠ A'
  /-- `B` differs from `B'`. -/
  ne_b : B ≠ B'
  /-- `C` differs from `C'`. -/
  ne_c : C ≠ C'
  /-- The perspective rays `SA` and `SB` are distinct. -/
  ray_ab : ¬ CollinearTriple L S A B
  /-- The perspective rays `SA` and `SC` are distinct. -/
  ray_ac : ¬ CollinearTriple L S A C
  /-- The perspective rays `SB` and `SC` are distinct. -/
  ray_bc : ¬ CollinearTriple L S B C

/-- `X, Y, Z` are the corresponding side-intersections `AB ∩ A'B'`, `AC ∩ A'C'`, `BC ∩ B'C'` of
two triangles `(A, B, C)` and `(A', B', C')`. -/
structure IsSideIntersections (L : Type*) {P : Type*} [Membership P L]
    (A B C A' B' C' X Y Z : P) : Prop where
  /-- `X` lies on `AB`. -/
  x_ab : CollinearTriple L A B X
  /-- `X` lies on `A'B'`. -/
  x_a'b' : CollinearTriple L A' B' X
  /-- `Y` lies on `AC`. -/
  y_ac : CollinearTriple L A C Y
  /-- `Y` lies on `A'C'`. -/
  y_a'c' : CollinearTriple L A' C' Y
  /-- `Z` lies on `BC`. -/
  z_bc : CollinearTriple L B C Z
  /-- `Z` lies on `B'C'`. -/
  z_b'c' : CollinearTriple L B' C' Z

/-- Two triangles `(A, B, C)` and `(A', B', C')` are a non-degenerate *axially perspective pair*
with side-intersections `X = AB ∩ A'B'`, `Y = AC ∩ A'C'`, `Z = BC ∩ B'C'` on a common axis. -/
structure IsAxialTrianglePair (L : Type*) {P : Type*} [Membership P L]
    (A B C A' B' C' X Y Z : P) : Prop where
  /-- The first triple forms a triangle. -/
  tri₁ : IsTriangle L A B C
  /-- The second triple forms a triangle. -/
  tri₂ : IsTriangle L A' B' C'
  /-- `X, Y, Z` are the three side-intersection points. -/
  inters : IsSideIntersections L A B C A' B' C' X Y Z
  /-- The three side-intersection points are collinear. -/
  axis : CollinearTriple L X Y Z
  /-- `A` differs from `A'`. -/
  ne_a : A ≠ A'
  /-- `B` differs from `B'`. -/
  ne_b : B ≠ B'
  /-- `C` differs from `C'`. -/
  ne_c : C ≠ C'
  /-- `X ≠ Y`. -/
  x_ne_y : X ≠ Y
  /-- `X ≠ Z`. -/
  x_ne_z : X ≠ Z
  /-- `Y ≠ Z`. -/
  y_ne_z : Y ≠ Z
  /-- The lines `AB` and `A'B'` are distinct. -/
  side_ab_ne : ¬ CollinearTriple L A B A' ∨ ¬ CollinearTriple L A B B'
  /-- The lines `AC` and `A'C'` are distinct. -/
  side_ac_ne : ¬ CollinearTriple L A C A' ∨ ¬ CollinearTriple L A C C'
  /-- The lines `BC` and `B'C'` are distinct. -/
  side_bc_ne : ¬ CollinearTriple L B C B' ∨ ¬ CollinearTriple L B C C'
  /-- `X ≠ A`. -/
  x_ne_a : X ≠ A
  /-- `X ≠ B`. -/
  x_ne_b : X ≠ B
  /-- `X ≠ A'`. -/
  x_ne_a' : X ≠ A'
  /-- `X ≠ B'`. -/
  x_ne_b' : X ≠ B'
  /-- `Y ≠ A`. -/
  y_ne_a : Y ≠ A
  /-- `Y ≠ C`. -/
  y_ne_c : Y ≠ C
  /-- `Y ≠ A'`. -/
  y_ne_a' : Y ≠ A'
  /-- `Y ≠ C'`. -/
  y_ne_c' : Y ≠ C'
  /-- `Z ≠ B`. -/
  z_ne_b : Z ≠ B
  /-- `Z ≠ C`. -/
  z_ne_c : Z ≠ C
  /-- `Z ≠ B'`. -/
  z_ne_b' : Z ≠ B'
  /-- `Z ≠ C'`. -/
  z_ne_c' : Z ≠ C'

end DesarguesStructures

section DesarguesTheorems

variable (P L : Type*) [Membership P L]

/-- Forward direction of Desargues' theorem (`thm:desargues`, `projectiveplane_DM.tex:139-141`):
centrally perspective triangles are axially perspective. -/
def DesarguesForward : Prop :=
  ∀ A B C A' B' C' S X Y Z : P,
    IsPerspectiveTrianglePair L A B C A' B' C' S →
    IsSideIntersections L A B C A' B' C' X Y Z →
    CollinearTriple L X Y Z

/-- Converse direction of Desargues' theorem (`thm:desargues`, `projectiveplane_DM.tex:139-141`):
axially perspective triangles are centrally perspective. -/
def DesarguesConverse : Prop :=
  ∀ A B C A' B' C' X Y Z : P,
    IsAxialTrianglePair L A B C A' B' C' X Y Z →
    InPerspective L A B C A' B' C'

/-- Full Desargues' theorem (`thm:desargues`, `projectiveplane_DM.tex:139-141`). -/
def Desargues : Prop :=
  DesarguesForward P L ∧ DesarguesConverse P L

/-- Little-Desargues theorem (`thm:LD`, `projectiveplane_DM.tex:193-195`): Desargues' theorem when
the center `S` is collinear with `X = AB ∩ A'B'` and `Y = AC ∩ A'C'`. (Note the typographical
slip `$Z = AB \cap A'B'$` in line 194 of the source, which is corrected to `$Z = BC \cap B'C'$`
matching Figure `fig:littledesargues` and Theorems `thm:HD` and `thm:wLD`.) -/
def LittleDesargues : Prop :=
  ∀ A B C A' B' C' S X Y Z : P,
    IsPerspectiveTrianglePair L A B C A' B' C' S →
    IsSideIntersections L A B C A' B' C' X Y Z →
    CollinearTriple L S X Y →
    CollinearTriple L X Y Z

/-- Homologue-Desargues theorem (`thm:HD`, `projectiveplane_DM.tex:199-201`): Desargues' theorem
when the center `S` is *not* collinear with `X = AB ∩ A'B'` and `Y = AC ∩ A'C'`. -/
def HomologueDesargues : Prop :=
  ∀ A B C A' B' C' S X Y Z : P,
    IsPerspectiveTrianglePair L A B C A' B' C' S →
    IsSideIntersections L A B C A' B' C' X Y Z →
    ¬ CollinearTriple L S X Y →
    CollinearTriple L X Y Z

/-- Weak Little-Desargues theorem (`thm:wLD`, `projectiveplane_DM.tex:234-236`): Little-Desargues
with the additional incidence that `A', B, C` are collinear. -/
def WeakLittleDesargues : Prop :=
  ∀ A B C A' B' C' S X Y Z : P,
    IsPerspectiveTrianglePair L A B C A' B' C' S →
    IsSideIntersections L A B C A' B' C' X Y Z →
    CollinearTriple L S X Y →
    CollinearTriple L A' B C →
    CollinearTriple L X Y Z

/-- Converse weak Little-Desargues theorem (`thm:cwLD`, `projectiveplane_DM.tex:245-247`):
if `S = AA' ∩ BB'`, `X = AB ∩ A'B'`, `Y = AC ∩ A'C'`, `Z = BC ∩ B'C'` are collinear and
`A', B, C` are collinear, then `S, C, C'` are collinear. -/
def ConverseWeakLittleDesargues : Prop :=
  ∀ A B C A' B' C' S X Y Z : P,
    IsTriangle L A B C →
    IsTriangle L A' B' C' →
    S ≠ A → S ≠ B → S ≠ C → S ≠ A' → S ≠ B' → S ≠ C' →
    A ≠ A' → B ≠ B' → C ≠ C' →
    CollinearTriple L S A A' →
    CollinearTriple L S B B' →
    ¬ CollinearTriple L S A B →
    IsSideIntersections L A B C A' B' C' X Y Z →
    (∃ s : L, S ∈ s ∧ X ∈ s ∧ Y ∈ s ∧ Z ∈ s) →
    CollinearTriple L A' B C →
    CollinearTriple L S C C'

/-- Weak Desargues theorem (`thm:wD`, `projectiveplane_DM.tex:271-273`): Desargues' theorem when
`A', B, C` are collinear (Skornyakov's `D₁`). -/
def WeakDesargues : Prop :=
  ∀ A B C A' B' C' S X Y Z : P,
    IsPerspectiveTrianglePair L A B C A' B' C' S →
    IsSideIntersections L A B C A' B' C' X Y Z →
    CollinearTriple L A' B C →
    CollinearTriple L X Y Z

/-- Collapsing Desargues theorem (`thm:cD`, `projectiveplane_DM.tex:276-278`): Desargues' theorem
when `A, A', Z` are collinear (with `Z = BC ∩ B'C'`). -/
def CollapsingDesargues : Prop :=
  ∀ A B C A' B' C' S X Y Z : P,
    IsPerspectiveTrianglePair L A B C A' B' C' S →
    IsSideIntersections L A B C A' B' C' X Y Z →
    CollinearTriple L A A' Z →
    CollinearTriple L X Y Z

end DesarguesTheorems

section PappusStructures

/-- Non-degenerate Pappus configuration: distinct triples `A, B, C ∈ l₁` and `A', B', C' ∈ l₂` on
two distinct lines meeting at `M`, all six points distinct from `M`. -/
structure IsPappusConfig (L : Type*) {P : Type*} [Membership P L]
    (A B C A' B' C' : P) (l₁ l₂ : L) (M : P) : Prop where
  /-- The two base lines are distinct. -/
  lines_ne : l₁ ≠ l₂
  /-- `M` lies on `l₁`. -/
  m_mem₁ : M ∈ l₁
  /-- `M` lies on `l₂`. -/
  m_mem₂ : M ∈ l₂
  /-- `A` lies on `l₁`. -/
  a_mem : A ∈ l₁
  /-- `B` lies on `l₁`. -/
  b_mem : B ∈ l₁
  /-- `C` lies on `l₁`. -/
  c_mem : C ∈ l₁
  /-- `A'` lies on `l₂`. -/
  a'_mem : A' ∈ l₂
  /-- `B'` lies on `l₂`. -/
  b'_mem : B' ∈ l₂
  /-- `C'` lies on `l₂`. -/
  c'_mem : C' ∈ l₂
  /-- `A ≠ B`. -/
  ab_ne : A ≠ B
  /-- `A ≠ C`. -/
  ac_ne : A ≠ C
  /-- `B ≠ C`. -/
  bc_ne : B ≠ C
  /-- `A' ≠ B'`. -/
  a'b'_ne : A' ≠ B'
  /-- `A' ≠ C'`. -/
  a'c'_ne : A' ≠ C'
  /-- `B' ≠ C'`. -/
  b'c'_ne : B' ≠ C'
  /-- `A ≠ M`. -/
  a_ne_m : A ≠ M
  /-- `B ≠ M`. -/
  b_ne_m : B ≠ M
  /-- `C ≠ M`. -/
  c_ne_m : C ≠ M
  /-- `A' ≠ M`. -/
  a'_ne_m : A' ≠ M
  /-- `B' ≠ M`. -/
  b'_ne_m : B' ≠ M
  /-- `C' ≠ M`. -/
  c'_ne_m : C' ≠ M

/-- The three Pappus cross-intersection points `A'' = BC' ∩ B'C`, `B'' = AC' ∩ A'C`,
`C'' = AB' ∩ A'B`. -/
structure IsPappusCrossPoints (L : Type*) {P : Type*} [Membership P L]
    (A B C A' B' C' A'' B'' C'' : P) : Prop where
  /-- `A''` lies on `BC'`. -/
  a''_bc' : CollinearTriple L B C' A''
  /-- `A''` lies on `B'C`. -/
  a''_b'c : CollinearTriple L B' C A''
  /-- `B''` lies on `AC'`. -/
  b''_ac' : CollinearTriple L A C' B''
  /-- `B''` lies on `A'C`. -/
  b''_a'c : CollinearTriple L A' C B''
  /-- `C''` lies on `AB'`. -/
  c''_ab' : CollinearTriple L A B' C''
  /-- `C''` lies on `A'B`. -/
  c''_a'b : CollinearTriple L A' B C''

/-- Non-degenerate dual Pappus (Pappus–Brianchon) configuration: three distinct lines `a, b, c`
through `p₁` and three distinct lines `a', b', c'` through `p₂ ≠ p₁`, none equal to the joining
line `m = p₁p₂`. -/
structure IsDualPappusConfig (P : Type*) {L : Type*} [Membership P L]
    (a b c a' b' c' : L) (p₁ p₂ : P) (m : L) : Prop where
  /-- The two base points are distinct. -/
  pts_ne : p₁ ≠ p₂
  /-- `p₁` lies on `m`. -/
  p₁_mem : p₁ ∈ m
  /-- `p₂` lies on `m`. -/
  p₂_mem : p₂ ∈ m
  /-- `p₁` lies on `a`. -/
  a_mem : p₁ ∈ a
  /-- `p₁` lies on `b`. -/
  b_mem : p₁ ∈ b
  /-- `p₁` lies on `c`. -/
  c_mem : p₁ ∈ c
  /-- `p₂` lies on `a'`. -/
  a'_mem : p₂ ∈ a'
  /-- `p₂` lies on `b'`. -/
  b'_mem : p₂ ∈ b'
  /-- `p₂` lies on `c'`. -/
  c'_mem : p₂ ∈ c'
  /-- `a ≠ b`. -/
  ab_ne : a ≠ b
  /-- `a ≠ c`. -/
  ac_ne : a ≠ c
  /-- `b ≠ c`. -/
  bc_ne : b ≠ c
  /-- `a' ≠ b'`. -/
  a'b'_ne : a' ≠ b'
  /-- `a' ≠ c'`. -/
  a'c'_ne : a' ≠ c'
  /-- `b' ≠ c'`. -/
  b'c'_ne : b' ≠ c'
  /-- `a ≠ m`. -/
  a_ne_m : a ≠ m
  /-- `b ≠ m`. -/
  b_ne_m : b ≠ m
  /-- `c ≠ m`. -/
  c_ne_m : c ≠ m
  /-- `a' ≠ m`. -/
  a'_ne_m : a' ≠ m
  /-- `b' ≠ m`. -/
  b'_ne_m : b' ≠ m
  /-- `c' ≠ m`. -/
  c'_ne_m : c' ≠ m

/-- The three Pappus–Brianchon join lines `a'' = (b ∩ c', b' ∩ c)`,
`b'' = (a ∩ c', a' ∩ c)`, and `c'' = (a ∩ b', a' ∩ b)`. -/
structure IsDualPappusJoinLines (P : Type*) {L : Type*} [Membership P L]
    (a b c a' b' c' a'' b'' c'' : L) : Prop where
  /-- `a''` passes through `b ∩ c'`. -/
  a''_bc' : ConcurrentTriple P b c' a''
  /-- `a''` passes through `b' ∩ c`. -/
  a''_b'c : ConcurrentTriple P b' c a''
  /-- `b''` passes through `a ∩ c'`. -/
  b''_ac' : ConcurrentTriple P a c' b''
  /-- `b''` passes through `a' ∩ c`. -/
  b''_a'c : ConcurrentTriple P a' c b''
  /-- `c''` passes through `a ∩ b'`. -/
  c''_ab' : ConcurrentTriple P a b' c''
  /-- `c''` passes through `a' ∩ b`. -/
  c''_a'b : ConcurrentTriple P a' b c''

end PappusStructures

section PappusTheorems

variable (P L : Type*) [Membership P L]

/-- Pappus' theorem (`thm:pp`, `projectiveplane_DM.tex:155-157`). -/
def Pappus : Prop :=
  ∀ A B C A' B' C' : P, ∀ l₁ l₂ : L, ∀ M A'' B'' C'' : P,
    IsPappusConfig L A B C A' B' C' l₁ l₂ M →
    IsPappusCrossPoints L A B C A' B' C' A'' B'' C'' →
    CollinearTriple L A'' B'' C''

/-- Pappus–Brianchon theorem (`thm:pb`, `projectiveplane_DM.tex:167-169`). -/
def PappusBrianchon : Prop :=
  ∀ a b c a' b' c' : L, ∀ p₁ p₂ : P, ∀ m a'' b'' c'' : L,
    IsDualPappusConfig P a b c a' b' c' p₁ p₂ m →
    IsDualPappusJoinLines P a b c a' b' c' a'' b'' c'' →
    ConcurrentTriple P a'' b'' c''

/-- Strong perspective Pappus theorem (`thm:sPP`, `projectiveplane_DM.tex:299-301`):
for perspective triples `A, B, C ∈ l₁` and `A', B', C' ∈ l₂` (with `M = l₁ ∩ l₂` and center
`S ∉ l₁, l₂`), the points `M`, `C'' = AB' ∩ A'B`, and `A'' = BC' ∩ B'C` are collinear. -/
def StrongPerspectivePappus : Prop :=
  ∀ A B C A' B' C' : P, ∀ l₁ l₂ : L, ∀ M S A'' C'' : P,
    IsPappusConfig L A B C A' B' C' l₁ l₂ M →
    InPerspectiveFromPoint L A B C A' B' C' S →
    S ∉ l₁ → S ∉ l₂ →
    CollinearTriple L B C' A'' → CollinearTriple L B' C A'' →
    CollinearTriple L A B' C'' → CollinearTriple L A' B C'' →
    CollinearTriple L M C'' A''

/-- Perspective Pappus theorem (`thm:pP`, `projectiveplane_DM.tex:305-307`). -/
def PerspectivePappus : Prop :=
  ∀ A B C A' B' C' : P, ∀ l₁ l₂ : L, ∀ M S A'' B'' C'' : P,
    IsPappusConfig L A B C A' B' C' l₁ l₂ M →
    InPerspectiveFromPoint L A B C A' B' C' S →
    S ∉ l₁ → S ∉ l₂ →
    IsPappusCrossPoints L A B C A' B' C' A'' B'' C'' →
    CollinearTriple L A'' B'' C''

/-- Little-Pappus theorem (`thm:LP`, `projectiveplane_DM.tex:330-332`): if `M = l₁ ∩ l₂`,
`C'' = AB' ∩ A'B`, and `A'' = BC' ∩ B'C` are collinear, then `A''`, `B'' = AC' ∩ A'C`, and
`C''` are collinear. -/
def LittlePappus : Prop :=
  ∀ A B C A' B' C' : P, ∀ l₁ l₂ : L, ∀ M A'' B'' C'' : P,
    IsPappusConfig L A B C A' B' C' l₁ l₂ M →
    IsPappusCrossPoints L A B C A' B' C' A'' B'' C'' →
    CollinearTriple L M C'' A'' →
    CollinearTriple L A'' B'' C''

end PappusTheorems

section SymmetryAPI

variable {P L : Type*} [Membership P L]

/-- Swap vertices 1 and 2 in `IsPerspectiveTrianglePair`. -/
lemma IsPerspectiveTrianglePair.swap₁₂ {A B C A' B' C' S : P}
    (h : IsPerspectiveTrianglePair L A B C A' B' C' S) :
    IsPerspectiveTrianglePair L B A C B' A' C' S where
  tri₁ := h.tri₁.swap₁₂
  tri₂ := h.tri₂.swap₁₂
  persp := ⟨h.persp.2.1, h.persp.1, h.persp.2.2⟩
  center_ne_a := h.center_ne_b
  center_ne_b := h.center_ne_a
  center_ne_c := h.center_ne_c
  center_ne_a' := h.center_ne_b'
  center_ne_b' := h.center_ne_a'
  center_ne_c' := h.center_ne_c'
  ne_a := h.ne_b
  ne_b := h.ne_a
  ne_c := h.ne_c
  ray_ab := fun hc ↦ h.ray_ab hc.swap₂₃
  ray_ac := h.ray_bc
  ray_bc := h.ray_ac

/-- Swap vertices 2 and 3 in `IsPerspectiveTrianglePair`. -/
lemma IsPerspectiveTrianglePair.swap₂₃ {A B C A' B' C' S : P}
    (h : IsPerspectiveTrianglePair L A B C A' B' C' S) :
    IsPerspectiveTrianglePair L A C B A' C' B' S where
  tri₁ := h.tri₁.swap₂₃
  tri₂ := h.tri₂.swap₂₃
  persp := ⟨h.persp.1, h.persp.2.2, h.persp.2.1⟩
  center_ne_a := h.center_ne_a
  center_ne_b := h.center_ne_c
  center_ne_c := h.center_ne_b
  center_ne_a' := h.center_ne_a'
  center_ne_b' := h.center_ne_c'
  center_ne_c' := h.center_ne_b'
  ne_a := h.ne_a
  ne_b := h.ne_c
  ne_c := h.ne_b
  ray_ab := h.ray_ac
  ray_ac := h.ray_ab
  ray_bc := fun hc ↦ h.ray_bc hc.swap₂₃

/-- Swap vertices 1 and 3 in `IsPerspectiveTrianglePair`. -/
lemma IsPerspectiveTrianglePair.swap₁₃ {A B C A' B' C' S : P}
    (h : IsPerspectiveTrianglePair L A B C A' B' C' S) :
    IsPerspectiveTrianglePair L C B A C' B' A' S where
  tri₁ := h.tri₁.swap₁₃
  tri₂ := h.tri₂.swap₁₃
  persp := ⟨h.persp.2.2, h.persp.2.1, h.persp.1⟩
  center_ne_a := h.center_ne_c
  center_ne_b := h.center_ne_b
  center_ne_c := h.center_ne_a
  center_ne_a' := h.center_ne_c'
  center_ne_b' := h.center_ne_b'
  center_ne_c' := h.center_ne_a'
  ne_a := h.ne_c
  ne_b := h.ne_b
  ne_c := h.ne_a
  ray_ab := fun hc ↦ h.ray_bc hc.swap₂₃
  ray_ac := fun hc ↦ h.ray_ac hc.swap₂₃
  ray_bc := fun hc ↦ h.ray_ab hc.swap₂₃

/-- Swap triangles in `IsSideIntersections`. -/
lemma IsSideIntersections.symm {A B C A' B' C' X Y Z : P}
    (h : IsSideIntersections L A B C A' B' C' X Y Z) :
    IsSideIntersections L A' B' C' A B C X Y Z :=
  ⟨h.x_a'b', h.x_ab, h.y_a'c', h.y_ac, h.z_b'c', h.z_bc⟩

/-- Swap vertices 1 and 2 in `IsSideIntersections`. -/
lemma IsSideIntersections.swap₁₂ {A B C A' B' C' X Y Z : P}
    (h : IsSideIntersections L A B C A' B' C' X Y Z) :
    IsSideIntersections L B A C B' A' C' X Z Y :=
  ⟨h.x_ab.swap₁₂, h.x_a'b'.swap₁₂, h.z_bc, h.z_b'c', h.y_ac, h.y_a'c'⟩

/-- Swap vertices 2 and 3 in `IsSideIntersections`. -/
lemma IsSideIntersections.swap₂₃ {A B C A' B' C' X Y Z : P}
    (h : IsSideIntersections L A B C A' B' C' X Y Z) :
    IsSideIntersections L A C B A' C' B' Y X Z :=
  ⟨h.y_ac, h.y_a'c', h.x_ab, h.x_a'b', h.z_bc.swap₁₂, h.z_b'c'.swap₁₂⟩

/-- Swap vertices 1 and 3 in `IsSideIntersections`. -/
lemma IsSideIntersections.swap₁₃ {A B C A' B' C' X Y Z : P}
    (h : IsSideIntersections L A B C A' B' C' X Y Z) :
    IsSideIntersections L C B A C' B' A' Z Y X :=
  ⟨h.z_bc.swap₁₂, h.z_b'c'.swap₁₂, h.y_ac.swap₁₂, h.y_a'c'.swap₁₂,
    h.x_ab.swap₁₂, h.x_a'b'.swap₁₂⟩

/-- In a perspective triangle pair, `X = AB ∩ A'B'` is distinct from `S`. -/
lemma IsPerspectiveTrianglePair.inter_ne_center {A B C A' B' C' S X : P}
    (h : IsPerspectiveTrianglePair L A B C A' B' C' S)
    (hX : CollinearTriple L A B X) : X ≠ S := by
  intro rfl
  exact h.ray_ab hX.rotateRight

end SymmetryAPI

section PerspectiveAPI

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]

/-- Swap the two triangles in `IsPerspectiveTrianglePair`. -/
lemma IsPerspectiveTrianglePair.symm {A B C A' B' C' S : P}
    (h : IsPerspectiveTrianglePair L A B C A' B' C' S) :
    IsPerspectiveTrianglePair L A' B' C' A B C S where
  tri₁ := h.tri₂
  tri₂ := h.tri₁
  persp := h.persp.symm
  center_ne_a := h.center_ne_a'
  center_ne_b := h.center_ne_b'
  center_ne_c := h.center_ne_c'
  center_ne_a' := h.center_ne_a
  center_ne_b' := h.center_ne_b
  center_ne_c' := h.center_ne_c
  ne_a := h.ne_a.symm
  ne_b := h.ne_b.symm
  ne_c := h.ne_c.symm
  ray_ab := fun hcol ↦ by
    have hA : CollinearTriple L S A' A := h.persp.1.rotateRight.swap₂₃
    have hB : CollinearTriple L S B' B := h.persp.2.1.rotateRight.swap₂₃
    have hB' : B' ∈ join (L := L) h.center_ne_a' :=
      (collinearTriple_iff_mem_join h.center_ne_a').mp hcol
    have hA_mem : A ∈ join (L := L) h.center_ne_a' :=
      (collinearTriple_iff_mem_join h.center_ne_a').mp hA
    have hB_mem : B ∈ join (L := L) h.center_ne_a' :=
      mem_of_collinearTriple h.center_ne_b' hB (mem_join_left h.center_ne_a') hB'
    exact h.ray_ab ⟨join h.center_ne_a', mem_join_left h.center_ne_a', hA_mem, hB_mem⟩
  ray_ac := fun hcol ↦ by
    have hA : CollinearTriple L S A' A := h.persp.1.rotateRight.swap₂₃
    have hC : CollinearTriple L S C' C := h.persp.2.2.rotateRight.swap₂₃
    have hC' : C' ∈ join (L := L) h.center_ne_a' :=
      (collinearTriple_iff_mem_join h.center_ne_a').mp hcol
    have hA_mem : A ∈ join (L := L) h.center_ne_a' :=
      (collinearTriple_iff_mem_join h.center_ne_a').mp hA
    have hC_mem : C ∈ join (L := L) h.center_ne_a' :=
      mem_of_collinearTriple h.center_ne_c' hC (mem_join_left h.center_ne_a') hC'
    exact h.ray_ac ⟨join h.center_ne_a', mem_join_left h.center_ne_a', hA_mem, hC_mem⟩
  ray_bc := fun hcol ↦ by
    have hB : CollinearTriple L S B' B := h.persp.2.1.rotateRight.swap₂₃
    have hC : CollinearTriple L S C' C := h.persp.2.2.rotateRight.swap₂₃
    have hC' : C' ∈ join (L := L) h.center_ne_b' :=
      (collinearTriple_iff_mem_join h.center_ne_b').mp hcol
    have hB_mem : B ∈ join (L := L) h.center_ne_b' :=
      (collinearTriple_iff_mem_join h.center_ne_b').mp hB
    have hC_mem : C ∈ join (L := L) h.center_ne_b' :=
      mem_of_collinearTriple h.center_ne_c' hC (mem_join_left h.center_ne_b') hC'
    exact h.ray_bc ⟨join h.center_ne_b', mem_join_left h.center_ne_b', hB_mem, hC_mem⟩

/-- In a perspective triangle pair, `X = AB ∩ A'B'` is distinct from `A`. -/
lemma IsPerspectiveTrianglePair.inter_ne_left {A B C A' B' C' S X : P}
    (h : IsPerspectiveTrianglePair L A B C A' B' C' S)
    (hX' : CollinearTriple L A' B' X) : X ≠ A := by
  intro rfl
  have hS' := h.symm
  have hB' : B' ∈ join (L := L) h.ne_a :=
    mem_of_collinearTriple h.ne_a.symm hX'.swap₂₃ (mem_join_right h.ne_a) (mem_join_left h.ne_a)
  have hS : S ∈ join (L := L) h.ne_a :=
    (collinearTriple_iff_mem_join h.ne_a).mp h.persp.1
  exact hS'.ray_ab ⟨join h.ne_a, hS, mem_join_right h.ne_a, hB'⟩

/-- In a perspective triangle pair, `X = AB ∩ A'B'` is distinct from `B`. -/
lemma IsPerspectiveTrianglePair.inter_ne_right {A B C A' B' C' S X : P}
    (h : IsPerspectiveTrianglePair L A B C A' B' C' S)
    (hX' : CollinearTriple L A' B' X) : X ≠ B :=
  h.swap₁₂.inter_ne_left hX'.swap₁₂

/-- In a perspective triangle pair, `X = AB ∩ A'B'` is distinct from `A'`. -/
lemma IsPerspectiveTrianglePair.inter_ne_left' {A B C A' B' C' S X : P}
    (h : IsPerspectiveTrianglePair L A B C A' B' C' S)
    (hX : CollinearTriple L A B X) : X ≠ A' :=
  h.symm.inter_ne_left hX

/-- In a perspective triangle pair, `X = AB ∩ A'B'` is distinct from `B'`. -/
lemma IsPerspectiveTrianglePair.inter_ne_right' {A B C A' B' C' S X : P}
    (h : IsPerspectiveTrianglePair L A B C A' B' C' S)
    (hX : CollinearTriple L A B X) : X ≠ B' :=
  h.symm.inter_ne_right hX

/-- In a perspective triangle pair, the corresponding side lines `AB` and `A'B'` are distinct. -/
lemma IsPerspectiveTrianglePair.side_ne_side {A B C A' B' C' S : P}
    (h : IsPerspectiveTrianglePair L A B C A' B' C' S) (hab : A ≠ B) (ha'b' : A' ≠ B') :
    join (L := L) hab ≠ join (L := L) ha'b' := by
  intro heq
  have hA' : A' ∈ join (L := L) hab := heq ▸ mem_join_left ha'b'
  exact h.inter_ne_left' ⟨join hab, mem_join_left _, mem_join_right _, hA'⟩ rfl

/-- In a perspective triangle pair, the side intersections `X` and `Y` are distinct. -/
lemma IsPerspectiveTrianglePair.inter_ne_inter₁₂ {A B C A' B' C' S X Y Z : P}
    (h : IsPerspectiveTrianglePair L A B C A' B' C' S)
    (hi : IsSideIntersections L A B C A' B' C' X Y Z) : X ≠ Y := by
  have _ : Nontrivial P := ProjectivePlane.nontrivial_points (L := L)
  intro rfl
  have hXA : X = A :=
    eq_of_collinear_inter h.tri₁.ne₁₂ h.tri₁.ne₁₃ (Or.inr h.tri₁)
      hi.x_ab hi.y_ac (collinearTriple_of_eq_mid rfl) (collinearTriple_of_eq_mid rfl)
  exact h.inter_ne_left hi.x_a'b' hXA

/-- In a perspective triangle pair, `A`, `X`, `Y` form a triangle. -/
lemma IsPerspectiveTrianglePair.isTriangle_vertex_inters {A B C A' B' C' S X Y Z : P}
    (h : IsPerspectiveTrianglePair L A B C A' B' C' S)
    (hi : IsSideIntersections L A B C A' B' C' X Y Z) :
    IsTriangle L A X Y := by
  have _ : Nontrivial P := ProjectivePlane.nontrivial_points (L := L)
  intro hcol
  have hXA : X ≠ A := h.inter_ne_left hi.x_a'b'
  have hYA : Y ≠ A := h.swap₂₃.inter_ne_left hi.y_a'c'
  have hX_mem : X ∈ join (L := L) h.tri₁.ne₁₂ :=
    (collinearTriple_iff_mem_join h.tri₁.ne₁₂).mp hi.x_ab
  have hY_mem : Y ∈ join (L := L) h.tri₁.ne₁₂ :=
    mem_of_collinearTriple hXA.symm hcol (mem_join_left h.tri₁.ne₁₂) hX_mem
  have hC_mem : C ∈ join (L := L) h.tri₁.ne₁₂ :=
    mem_of_collinearTriple hYA.symm hi.y_ac.swap₂₃ (mem_join_left h.tri₁.ne₁₂) hY_mem
  exact h.tri₁ ⟨join h.tri₁.ne₁₂, mem_join_left h.tri₁.ne₁₂, mem_join_right h.tri₁.ne₁₂, hC_mem⟩

/-- In a perspective triangle pair, the re-indexed triangles `(A, X, Y)` and `(S, B', C')`
are perspective from `A'`. -/
lemma IsPerspectiveTrianglePair.recenter {A B C A' B' C' S X Y Z : P}
    (h : IsPerspectiveTrianglePair L A B C A' B' C' S)
    (hi : IsSideIntersections L A B C A' B' C' X Y Z) :
    IsPerspectiveTrianglePair L A X Y S B' C' A' := by
  have _ : Nontrivial P := ProjectivePlane.nontrivial_points (L := L)
  have hS' := h.symm
  have hXA' : X ≠ A' := h.inter_ne_left' hi.x_ab
  have hYA' : Y ≠ A' := h.swap₂₃.inter_ne_left' hi.y_ac
  have hXB' : X ≠ B' := h.inter_ne_right' hi.x_ab
  have hYC' : Y ≠ C' := h.swap₂₃.inter_ne_right' hi.y_ac
  refine
    { tri₁ := h.isTriangle_vertex_inters hi
      tri₂ := hS'.ray_bc
      persp := ⟨h.persp.1.swap₂₃, hi.x_a'b'.rotateRight.swap₂₃, hi.y_a'c'.rotateRight.swap₂₃⟩
      center_ne_a := h.ne_a.symm
      center_ne_b := hXA'.symm
      center_ne_c := hYA'.symm
      center_ne_a' := h.center_ne_a'.symm
      center_ne_b' := h.tri₂.ne₁₂
      center_ne_c' := h.tri₂.ne₁₃
      ne_a := h.center_ne_a.symm
      ne_b := hXB'
      ne_c := hYC'
      ray_ab := ?_
      ray_ac := ?_
      ray_bc := ?_ }
  · intro hcol
    have hX_mem : X ∈ join (L := L) h.ne_a :=
      (collinearTriple_iff_mem_join h.ne_a).mp hcol.swap₁₂
    have hB'_mem : B' ∈ join (L := L) h.ne_a :=
      mem_of_collinearTriple hXA'.symm hi.x_a'b'.swap₂₃ (mem_join_right h.ne_a) hX_mem
    have hS_mem : S ∈ join (L := L) h.ne_a := (collinearTriple_iff_mem_join h.ne_a).mp h.persp.1
    exact hS'.ray_ab ⟨join h.ne_a, hS_mem, mem_join_right h.ne_a, hB'_mem⟩
  · intro hcol
    have hY_mem : Y ∈ join (L := L) h.ne_a :=
      (collinearTriple_iff_mem_join h.ne_a).mp hcol.swap₁₂
    have hC'_mem : C' ∈ join (L := L) h.ne_a :=
      mem_of_collinearTriple hYA'.symm hi.y_a'c'.swap₂₃ (mem_join_right h.ne_a) hY_mem
    have hS_mem : S ∈ join (L := L) h.ne_a := (collinearTriple_iff_mem_join h.ne_a).mp h.persp.1
    exact hS'.ray_ac ⟨join h.ne_a, hS_mem, mem_join_right h.ne_a, hC'_mem⟩
  · intro hcol
    have hX_mem : X ∈ join (L := L) h.tri₂.ne₁₂ :=
      (collinearTriple_iff_mem_join h.tri₂.ne₁₂).mp hi.x_a'b'
    have hY_mem : Y ∈ join (L := L) h.tri₂.ne₁₂ :=
      mem_of_collinearTriple hXA'.symm hcol (mem_join_left h.tri₂.ne₁₂) hX_mem
    have hC'_mem : C' ∈ join (L := L) h.tri₂.ne₁₂ :=
      mem_of_collinearTriple hYA'.symm hi.y_a'c'.swap₂₃ (mem_join_left h.tri₂.ne₁₂) hY_mem
    exact h.tri₂ ⟨join h.tri₂.ne₁₂, mem_join_left h.tri₂.ne₁₂, mem_join_right h.tri₂.ne₁₂, hC'_mem⟩

/-- Every perspective triangle pair admits a triple of side-intersection points. -/
lemma IsPerspectiveTrianglePair.exists_sideIntersections {A B C A' B' C' S : P}
    (h : IsPerspectiveTrianglePair L A B C A' B' C' S) :
    ∃ X Y Z : P, IsSideIntersections L A B C A' B' C' X Y Z := by
  have _ : Nontrivial P := ProjectivePlane.nontrivial_points (L := L)
  have h1 := h.side_ne_side h.tri₁.ne₁₂ h.tri₂.ne₁₂
  have h2 := h.swap₂₃.side_ne_side h.tri₁.ne₁₃ h.tri₂.ne₁₃
  have h3 := h.swap₁₂.swap₂₃.side_ne_side h.tri₁.ne₂₃ h.tri₂.ne₂₃
  refine ⟨meet h1, meet h2, meet h3,
    (collinearTriple_iff_mem_join h.tri₁.ne₁₂).mpr (mem_meet_left h1),
    (collinearTriple_iff_mem_join h.tri₂.ne₁₂).mpr (mem_meet_right h1),
    (collinearTriple_iff_mem_join h.tri₁.ne₁₃).mpr (mem_meet_left h2),
    (collinearTriple_iff_mem_join h.tri₂.ne₁₃).mpr (mem_meet_right h2),
    (collinearTriple_iff_mem_join h.tri₁.ne₂₃).mpr (mem_meet_left h3),
    (collinearTriple_iff_mem_join h.tri₂.ne₂₃).mpr (mem_meet_right h3)⟩

end PerspectiveAPI

end Papers.arxiv_2305_08859
