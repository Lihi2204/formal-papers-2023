module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tim S. Lyon, Agata Ciabattoni, Didier Galmiche, Marianna Girlando, Dominique Larchey-Wendling,
Daniel Méry, Nicola Olivetti, and Revantha Ramanayake, "Internal and External Calculi: Ordering
the Jungle without Being Lost in Translations", arXiv:2312.03426 (published DOI
10.18778/0138-0680.2025.02), https://arxiv.org/abs/2312.03426. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/
public import Papers.arxiv_2312_03426.DisplayDefs

/-!
# Belnap's General Cut-Elimination Theorem for Display Calculi

This module formalizes Belnap's General Cut-Elimination Theorem (Section 2.6,
`main_BSL.tex:1858` of Lyon et al., `arXiv:2312.03426`):

- Hole-marked structures and sequents (`substHole`, `liftStruct`, `substHoleSeq`), hole polarity
  tracking (`HolesOnlyAt`, `SeqHolesOnlyAt`), and linear formula-free pattern matching across
  hole-marked derivations.
- Belnap's left and right parametric cut lemmas (`left_parametric_cut`, `right_parametric_cut`),
  cut admissibility (`cut_admissible`), and general cut-elimination (`general_cut_elimination`).

## Main declarations

- `Papers.arxiv_2312_03426.substHole`, `Papers.arxiv_2312_03426.liftStruct`,
  `Papers.arxiv_2312_03426.substHoleSeq`, `Papers.arxiv_2312_03426.HolesOnlyAt`,
  `Papers.arxiv_2312_03426.SeqHolesOnlyAt`.
- `Papers.arxiv_2312_03426.left_parametric_cut`,
  `Papers.arxiv_2312_03426.right_parametric_cut`,
  `Papers.arxiv_2312_03426.cut_admissible`,
  `Papers.arxiv_2312_03426.general_cut_elimination`.

## Source correspondence

- `main_BSL.tex` (§2.6, line 1858): `left_parametric_cut`, `right_parametric_cut`,
  `cut_admissible`, `general_cut_elimination`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_03426

section HoleSubstitutionAndCutElim

universe u v w

variable {F : Type u} {SV : Type v} {FV : Type w}

/-- Substitute a structure `W` for every hole `none` in a hole-marked structure `X`. -/
def substHole (W : DisplayStruct F) : DisplayStruct (Option F) → DisplayStruct F
  | .form none => W | .form (some B) => .form B | .unit => .unit
  | .star X => .star (substHole W X) | .bullet X => .bullet (substHole W X)
  | .circ X Y => .circ (substHole W X) (substHole W Y)

/-- Definitional expansion of `substHole`. -/
lemma substHole_def (W : DisplayStruct F) (X : DisplayStruct (Option F)) :
    substHole W X = match X with
      | .form none => W | .form (some B) => .form B | .unit => .unit
      | .star X' => .star (substHole W X') | .bullet X' => .bullet (substHole W X')
      | .circ X' Y' => .circ (substHole W X') (substHole W Y') := by
  cases X with | form o => cases o <;> rfl | unit | star _ | bullet _ | circ _ _ => rfl

@[simp, grind =] lemma substHole_form_none (W : DisplayStruct F) :
    substHole W (.form none) = W := by rfl
@[simp, grind =] lemma substHole_form_some (W : DisplayStruct F) (B : F) :
    substHole W (.form (some B)) = .form B := by rfl
@[simp, grind =] lemma substHole_unit (W : DisplayStruct F) : substHole W .unit = .unit := by rfl
@[simp, grind =] lemma substHole_star (W : DisplayStruct F) (X : DisplayStruct (Option F)) :
    substHole W (.star X) = .star (substHole W X) := by rfl
@[simp, grind =] lemma substHole_bullet (W : DisplayStruct F) (X : DisplayStruct (Option F)) :
    substHole W (.bullet X) = .bullet (substHole W X) := by rfl
@[simp, grind =] lemma substHole_circ (W : DisplayStruct F) (X Y : DisplayStruct (Option F)) :
    substHole W (.circ X Y) = .circ (substHole W X) (substHole W Y) := by rfl

/-- Lift a concrete structure into a hole-free `DisplayStruct (Option F)`. -/
def liftStruct : DisplayStruct F → DisplayStruct (Option F)
  | .form B => .form (some B) | .unit => .unit | .star X => .star (liftStruct X)
  | .bullet X => .bullet (liftStruct X) | .circ X Y => .circ (liftStruct X) (liftStruct Y)

/-- Definitional expansion of `liftStruct`. -/
lemma liftStruct_def (X : DisplayStruct F) :
    liftStruct X = match X with
      | .form B => .form (some B) | .unit => .unit | .star X' => .star (liftStruct X')
      | .bullet X' => .bullet (liftStruct X')
      | .circ X' Y' => .circ (liftStruct X') (liftStruct Y') := by cases X <;> rfl

@[simp, grind =] lemma liftStruct_form (B : F) : liftStruct (.form B) = .form (some B) := by rfl
@[simp, grind =] lemma liftStruct_unit : liftStruct (.unit : DisplayStruct F) = .unit := by rfl
@[simp, grind =] lemma liftStruct_star (X : DisplayStruct F) :
    liftStruct (.star X) = .star (liftStruct X) := by rfl
@[simp, grind =] lemma liftStruct_bullet (X : DisplayStruct F) :
    liftStruct (.bullet X) = .bullet (liftStruct X) := by rfl
@[simp, grind =] lemma liftStruct_circ (X Y : DisplayStruct F) :
    liftStruct (.circ X Y) = .circ (liftStruct X) (liftStruct Y) := by rfl

/-- Substituting any structure into a lifted hole-free structure recovers the original structure. -/
@[simp, grind =]
theorem substHole_liftStruct (W : DisplayStruct F) (X : DisplayStruct F) :
    substHole W (liftStruct X) = X := by
  induction X <;> simp [*]

/-- Substitute `W` for every hole in a hole-marked display sequent. -/
def substHoleSeq (W : DisplayStruct F) (S : DisplaySeq (Option F)) : DisplaySeq F :=
  ⟨substHole W S.ant, substHole W S.suc⟩

/-- Definitional expansion of `substHoleSeq`. -/
lemma substHoleSeq_def (W : DisplayStruct F) (S : DisplaySeq (Option F)) :
    substHoleSeq W S = ⟨substHole W S.ant, substHole W S.suc⟩ := by rfl

@[simp, grind =] lemma substHoleSeq_ant (W : DisplayStruct F) (S : DisplaySeq (Option F)) :
    (substHoleSeq W S).ant = substHole W S.ant := by rfl
@[simp, grind =] lemma substHoleSeq_suc (W : DisplayStruct F) (S : DisplaySeq (Option F)) :
    (substHoleSeq W S).suc = substHole W S.suc := by rfl
@[simp, grind =] lemma substHoleSeq_mk (W : DisplayStruct F) (X Y : DisplayStruct (Option F)) :
    substHoleSeq W ⟨X, Y⟩ = ⟨substHole W X, substHole W Y⟩ := by rfl

/-- Predicate stating that every hole `none` inside `X` occurs only at polarity `target`. -/
def HolesOnlyAt (target : Polarity) : Polarity → DisplayStruct (Option F) → Prop
  | cur, .form none => cur = target | _, .form (some _) => True | _, .unit => True
  | cur, .star X => HolesOnlyAt target cur.flip X | cur, .bullet X => HolesOnlyAt target cur X
  | cur, .circ X Y => HolesOnlyAt target cur X ∧ HolesOnlyAt target cur Y

/-- Definitional expansion of `HolesOnlyAt`. -/
lemma holesOnlyAt_def (target cur : Polarity) (X : DisplayStruct (Option F)) :
    HolesOnlyAt target cur X = match X with
      | .form none => cur = target | .form (some _) => True | .unit => True
      | .star X' => HolesOnlyAt target cur.flip X' | .bullet X' => HolesOnlyAt target cur X'
      | .circ X' Y' => HolesOnlyAt target cur X' ∧ HolesOnlyAt target cur Y' := by
  cases X with | form o => cases o <;> rfl | unit | star _ | bullet _ | circ _ _ => rfl

@[simp, grind =] lemma holesOnlyAt_form_none (target cur : Polarity) :
    HolesOnlyAt target cur (.form none : DisplayStruct (Option F)) = (cur = target) := by rfl
@[simp, grind =] lemma holesOnlyAt_form_some (target cur : Polarity) (B : F) :
    HolesOnlyAt target cur (.form (some B)) = True := by rfl
@[simp, grind =] lemma holesOnlyAt_unit (target cur : Polarity) :
    HolesOnlyAt target cur (.unit : DisplayStruct (Option F)) = True := by rfl
@[simp, grind =] lemma holesOnlyAt_star (target cur : Polarity) (X : DisplayStruct (Option F)) :
    HolesOnlyAt target cur (.star X) = HolesOnlyAt target cur.flip X := by rfl
@[simp, grind =] lemma holesOnlyAt_bullet (target cur : Polarity) (X : DisplayStruct (Option F)) :
    HolesOnlyAt target cur (.bullet X) = HolesOnlyAt target cur X := by rfl
@[simp, grind =] lemma holesOnlyAt_circ (target cur : Polarity) (X Y : DisplayStruct (Option F)) :
    HolesOnlyAt target cur (.circ X Y) =
      (HolesOnlyAt target cur X ∧ HolesOnlyAt target cur Y) := by rfl

/-- Every hole in a hole-marked sequent `S` occurs only at polarity `target`. -/
def SeqHolesOnlyAt (target : Polarity) (S : DisplaySeq (Option F)) : Prop :=
  HolesOnlyAt target .ant S.ant ∧ HolesOnlyAt target .suc S.suc

/-- Definitional expansion of `SeqHolesOnlyAt`. -/
lemma seqHolesOnlyAt_def (target : Polarity) (S : DisplaySeq (Option F)) :
    SeqHolesOnlyAt target S =
      (HolesOnlyAt target .ant S.ant ∧ HolesOnlyAt target .suc S.suc) := by cases S; rfl

@[grind =] lemma seqHolesOnlyAt_iff (target : Polarity) (S : DisplaySeq (Option F)) :
    SeqHolesOnlyAt target S ↔ HolesOnlyAt target .ant S.ant ∧ HolesOnlyAt target .suc S.suc :=
  Iff.rfl

/-- Lifted concrete structures contain no holes, so `HolesOnlyAt` holds at any polarity. -/
theorem holesOnlyAt_liftStruct (target cur : Polarity) (X : DisplayStruct F) :
    HolesOnlyAt target cur (liftStruct X) := by
  induction X generalizing cur with
  | form _ | unit => trivial
  | star _ ih => exact ih cur.flip
  | bullet _ ih => exact ih cur
  | circ _ _ ihX ihY => exact ⟨ihX cur, ihY cur⟩

private theorem holesOnlyAt_inst {P : StructPat SV FV} {σ : SV → DisplayStruct (Option F)}
    {τ : FV → F} {target cur : Polarity}
    (hσ : ∀ x pol, (x, pol) ∈ P.svarsWithPol cur → HolesOnlyAt target pol (σ x)) :
    HolesOnlyAt target cur (P.inst σ (fun a ↦ some (τ a))) := by
  induction P generalizing cur with
  | svar x => exact hσ x cur (List.mem_singleton_self _)
  | fvar _ | unit => trivial
  | star P ih => exact ih fun x pol hmem ↦ hσ x pol hmem
  | bullet P ih => exact ih fun x pol hmem ↦ hσ x pol hmem
  | circ P Q ihP ihQ =>
    exact ⟨ihP fun x pol hmem ↦ hσ x pol (List.mem_append_left _ hmem),
           ihQ fun x pol hmem ↦ hσ x pol (List.mem_append_right _ hmem)⟩

/-- Hole substitution commutes with structure-pattern instantiation. -/
theorem substHole_inst (W : DisplayStruct F) (P : StructPat SV FV)
    (σ : SV → DisplayStruct (Option F)) (τ : FV → F) :
    substHole W (P.inst σ (fun a ↦ some (τ a))) = P.inst (fun x ↦ substHole W (σ x)) τ := by
  induction P <;> simp [*]

/-- Hole substitution commutes with sequent-pattern instantiation. -/
theorem substHoleSeq_inst (W : DisplayStruct F) (S : SeqPat SV FV)
    (σ : SV → DisplayStruct (Option F)) (τ : FV → F) :
    substHoleSeq W (S.inst σ (fun a ↦ some (τ a))) = S.inst (fun x ↦ substHole W (σ x)) τ := by
  cases S with
  | mk ant suc => simp [substHole_inst]

/-- Matching a formula-free linear pattern `P` against a hole-marked structure `H` whose
`A`-instantiation equals `P.inst σ τ`: produces a hole-marked substitution `σH` matching `P` to
`H` and recovering `σ` upon plugging `.form A` into every hole, while preserving `HolesOnlyAt` on
all structure variables appearing in `P`. -/
private theorem match_holeStruct {P : StructPat SV FV} {σ : SV → DisplayStruct F} {τ : FV → F}
    {A : F} {H : DisplayStruct (Option F)} {target cur : Polarity}
    (hfree : P.isFormulaFree) (hnodup : P.svars.Nodup)
    (hmatch : substHole (.form A) H = P.inst σ τ)
    (hpol : HolesOnlyAt target cur H) :
    ∃ σH : SV → DisplayStruct (Option F),
      P.inst σH (fun a ↦ some (τ a)) = H ∧
      (∀ x ∈ P.svars, substHole (.form A) (σH x) = σ x) ∧
      (∀ x pol, (x, pol) ∈ P.svarsWithPol cur → HolesOnlyAt target pol (σH x)) := by
  classical
  induction P generalizing H cur with
  | svar x =>
    refine ⟨Function.update (fun y ↦ liftStruct (σ y)) x H, by simp, ?_, ?_⟩
    · intro y hy
      simp only [StructPat.svars_svar, List.mem_singleton] at hy
      subst hy
      simpa using hmatch
    · intro y pol hmem
      simp only [StructPat.svarsWithPol_svar, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      simpa using hpol
  | fvar a => simp at hfree
  | unit =>
    cases H with
    | form o => cases o <;> simp at hmatch
    | unit =>
      exact ⟨fun x ↦ liftStruct (σ x), rfl,
        fun _ h ↦ False.elim (by simp at h),
        fun _ _ h ↦ False.elim (by simp at h)⟩
    | star _ | bullet _ | circ _ _ => simp at hmatch
  | star P ih =>
    cases H with
    | form o => cases o <;> simp at hmatch
    | star H' =>
      simp only [substHole_star, StructPat.inst_star, DisplayStruct.star.injEq] at hmatch
      have hnodup' : P.svars.Nodup := by simpa only [StructPat.svars_star] using hnodup
      obtain ⟨σH, hinst, hsubst, hpol'⟩ := ih hfree hnodup' hmatch hpol
      exact ⟨σH, by simp [hinst],
        fun x hx ↦ hsubst x (by simpa only [StructPat.svars_star] using hx), hpol'⟩
    | unit | bullet _ | circ _ _ => simp at hmatch
  | bullet P ih =>
    cases H with
    | form o => cases o <;> simp at hmatch
    | bullet H' =>
      simp only [substHole_bullet, StructPat.inst_bullet, DisplayStruct.bullet.injEq] at hmatch
      obtain ⟨σH, hinst, hsubst, hpol'⟩ := ih hfree hnodup hmatch hpol
      exact ⟨σH, by simp [hinst], hsubst, hpol'⟩
    | unit | star _ | circ _ _ => simp at hmatch
  | circ P Q ihP ihQ =>
    cases H with
    | form o => cases o <;> simp at hmatch
    | circ H₁ H₂ =>
      simp only [substHole_circ, StructPat.inst_circ, DisplayStruct.circ.injEq] at hmatch
      have hfreePQ : P.isFormulaFree ∧ Q.isFormulaFree := by
        simpa [List.append_eq_nil_iff] using hfree
      have hnodupPQ : (P.svars ++ Q.svars).Nodup := by
        simpa only [StructPat.svars_circ] using hnodup
      rw [List.nodup_append] at hnodupPQ
      obtain ⟨hnodupP, hnodupQ, hdisj⟩ := hnodupPQ
      obtain ⟨σ₁, hinst₁, hsubst₁, hpol₁⟩ := ihP hfreePQ.1 hnodupP hmatch.1 hpol.1
      obtain ⟨σ₂, hinst₂, hsubst₂, hpol₂⟩ := ihQ hfreePQ.2 hnodupQ hmatch.2 hpol.2
      let σH : SV → DisplayStruct (Option F) := fun x ↦ if x ∈ P.svars then σ₁ x else σ₂ x
      have hEqP : ∀ x ∈ P.svars, σH x = σ₁ x := fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
      have hEqQ : ∀ x ∈ Q.svars, σH x = σ₂ x := fun x hx ↦
        ite_eq_right_iff.mpr fun hxP ↦ absurd rfl (hdisj x hxP x hx)
      refine ⟨σH, by
        simp only [StructPat.inst_circ, StructPat.inst_congr hEqP, StructPat.inst_congr hEqQ,
          hinst₁, hinst₂], ?_, ?_⟩
      · intro x hx
        have hx' : x ∈ P.svars ∨ x ∈ Q.svars := by
          simpa only [StructPat.svars_circ, List.mem_append] using hx
        rcases hx' with hxP | hxQ
        · rw [hEqP x hxP]; exact hsubst₁ x hxP
        · rw [hEqQ x hxQ]; exact hsubst₂ x hxQ
      · intro x pol hmem
        rcases List.mem_append.mp hmem with hmemP | hmemQ
        · have hxP : x ∈ P.svars := by
            rw [StructPat.svars_eq_map_fst P cur]
            exact List.mem_map_of_mem hmemP
          rw [hEqP x hxP]; exact hpol₁ x pol hmemP
        · have hxQ : x ∈ Q.svars := by
            rw [StructPat.svars_eq_map_fst Q cur]
            exact List.mem_map_of_mem hmemQ
          rw [hEqQ x hxQ]; exact hpol₂ x pol hmemQ
    | unit | star _ | bullet _ => simp at hmatch

/-- Matching a single pattern side `P` satisfying `(C5)` (either formula-free or `.fvar a`)
against `H` when `H` is not a principal hole matching `.fvar a` at polarity `target`: always
produces a hole-marked substitution `σH` matching `P` to `H`. -/
private theorem match_side_nonPrincipal {P : StructPat SV FV} {σ : SV → DisplayStruct F}
    {τ : FV → F} {A : F} {H : DisplayStruct (Option F)} {target cur : Polarity}
    (hc5 : P.isFormulaFree ∨ ∃ a : FV, P = .fvar a) (hnodup : P.svars.Nodup)
    (hmatch : substHole (.form A) H = P.inst σ τ)
    (hpol : HolesOnlyAt target cur H)
    (hnotPrin : ¬ (H = .form none ∧ ∃ a : FV, P = .fvar a)) :
    ∃ σH : SV → DisplayStruct (Option F),
      P.inst σH (fun a ↦ some (τ a)) = H ∧
      (∀ x ∈ P.svars, substHole (.form A) (σH x) = σ x) ∧
      (∀ x pol, (x, pol) ∈ P.svarsWithPol cur → HolesOnlyAt target pol (σH x)) := by
  rcases hc5 with hfree | ⟨a, rfl⟩
  · exact match_holeStruct hfree hnodup hmatch hpol
  · cases H with
    | form o =>
      cases o with
      | none => exact False.elim (hnotPrin ⟨rfl, a, rfl⟩)
      | some B =>
        simp only [substHole_form_some, StructPat.inst_fvar, DisplayStruct.form.injEq] at hmatch
        subst hmatch
        exact ⟨fun x ↦ liftStruct (σ x), rfl,
          fun _ h ↦ False.elim (by simp at h),
          fun _ _ h ↦ False.elim (by simp at h)⟩
    | unit | star _ | bullet _ | circ _ _ => simp at hmatch

/-- Combining antecedent and consequent hole-matchers for a rule `r` when neither side is a
principal match on a hole. -/
private theorem match_seq_nonPrincipal {r : DisplayRuleSchema F SV FV}
    {σ : SV → DisplayStruct F} {τ : FV → F} {A : F} {H : DisplaySeq (Option F)} {target : Polarity}
    (hc3 : r.conclusion.svars.Nodup)
    (hc5 : (r.conclusion.ant.isFormulaFree ∨ ∃ a : FV, r.conclusion.ant = .fvar a) ∧
           (r.conclusion.suc.isFormulaFree ∨ ∃ a : FV, r.conclusion.suc = .fvar a))
    (hmatch : substHoleSeq (.form A) H = r.conclusion.inst σ τ)
    (hpol : SeqHolesOnlyAt target H)
    (hnotAnt : ¬ (H.ant = .form none ∧ ∃ a : FV, r.conclusion.ant = .fvar a))
    (hnotSuc : ¬ (H.suc = .form none ∧ ∃ a : FV, r.conclusion.suc = .fvar a)) :
    ∃ σH : SV → DisplayStruct (Option F),
      r.conclusion.inst σH (fun a ↦ some (τ a)) = H ∧
      (∀ x, substHole (.form A) (σH x) = σ x) ∧
      (∀ x pol, (x, pol) ∈ r.conclusion.svarsWithPol → HolesOnlyAt target pol (σH x)) := by
  classical
  have hnodup : (r.conclusion.ant.svars ++ r.conclusion.suc.svars).Nodup := by
    rwa [← SeqPat.svars_eq_append]
  rw [List.nodup_append] at hnodup
  obtain ⟨hnodupA, hnodupS, hdisj⟩ := hnodup
  cases H with
  | mk Hant Hsuc =>
    simp only [substHoleSeq_mk, SeqPat.inst_def, DisplaySeq.mk.injEq] at hmatch
    obtain ⟨σA, hinstA, hsubstA, hpolA⟩ :=
      match_side_nonPrincipal hc5.1 hnodupA hmatch.1 hpol.1 hnotAnt
    obtain ⟨σS, hinstS, hsubstS, hpolS⟩ :=
      match_side_nonPrincipal hc5.2 hnodupS hmatch.2 hpol.2 hnotSuc
    let σH : SV → DisplayStruct (Option F) :=
      fun x ↦ if x ∈ r.conclusion.ant.svars then σA x
              else if x ∈ r.conclusion.suc.svars then σS x
              else liftStruct (σ x)
    have hEqA : ∀ x ∈ r.conclusion.ant.svars, σH x = σA x :=
      fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
    have hEqS : ∀ x ∈ r.conclusion.suc.svars, σH x = σS x := fun x hx ↦ by
      have hxA : x ∉ r.conclusion.ant.svars := fun h ↦ hdisj x h x hx rfl
      simp only [σH]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxA), ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
    refine ⟨σH, ?_, ?_, ?_⟩
    · simp only [SeqPat.inst_def, StructPat.inst_congr hEqA, StructPat.inst_congr hEqS,
        hinstA, hinstS]
    · intro x
      by_cases hxA : x ∈ r.conclusion.ant.svars
      · rw [hEqA x hxA]; exact hsubstA x hxA
      · by_cases hxS : x ∈ r.conclusion.suc.svars
        · rw [hEqS x hxS]; exact hsubstS x hxS
        · simp [σH, hxA, hxS]
    · intro x pol hmem
      rcases (SeqPat.mem_svarsWithPol_iff r.conclusion x pol).mp hmem with hA | hS
      · have hxA : x ∈ r.conclusion.ant.svars := by
          rw [StructPat.svars_eq_map_fst _ .ant]
          exact List.mem_map_of_mem hA
        rw [hEqA x hxA]; exact hpolA x pol hA
      · have hxS : x ∈ r.conclusion.suc.svars := by
          rw [StructPat.svars_eq_map_fst _ .suc]
          exact List.mem_map_of_mem hS
        rw [hEqS x hxS]; exact hpolS x pol hS

/-- Applying a rule schema `r` inductively across a hole-marked substitution `σH`. -/
private theorem lift_rule_step {C : DisplayCalculus F SV FV} (hB : BelnapConditions C)
    {A : F} {W : DisplayStruct F} {target : Polarity}
    {r : DisplayRuleSchema F SV FV} (hr : r ∈ C.rules)
    {σ : SV → DisplayStruct F} {τ : FV → F} (hside : r.sideCond τ)
    {H : DisplaySeq (Option F)}
    (ih : ∀ p ∈ r.premises, ∀ H' : DisplaySeq (Option F),
      SeqHolesOnlyAt target H' → substHoleSeq (.form A) H' = p.inst σ τ →
      Nonempty (CutFreeDeriv C (substHoleSeq W H')))
    (σH : SV → DisplayStruct (Option F))
    (hinst : r.conclusion.inst σH (fun a ↦ some (τ a)) = H)
    (hsub : ∀ x, substHole (.form A) (σH x) = σ x)
    (hpol : ∀ x pol, (x, pol) ∈ r.conclusion.svarsWithPol → HolesOnlyAt target pol (σH x)) :
    Nonempty (CutFreeDeriv C (substHoleSeq W H)) := by
  classical
  have hc4 := hB.c4 r hr
  have hprems : ∀ p ∈ r.premises,
      Nonempty (CutFreeDeriv C (p.inst (fun x ↦ substHole W (σH x)) τ)) := by
    intro p hp
    have hpol_p : SeqHolesOnlyAt target (p.inst σH (fun a ↦ some (τ a))) :=
      ⟨holesOnlyAt_inst fun x pol hm ↦
          hpol x pol (hc4 p hp x pol ((SeqPat.mem_svarsWithPol_iff p x pol).mpr (Or.inl hm))),
       holesOnlyAt_inst fun x pol hm ↦
          hpol x pol (hc4 p hp x pol ((SeqPat.mem_svarsWithPol_iff p x pol).mpr (Or.inr hm)))⟩
    have hm_p : substHoleSeq (.form A) (p.inst σH (fun a ↦ some (τ a))) = p.inst σ τ := by
      rw [substHoleSeq_inst]; simp [hsub]
    have hres := ih p hp (p.inst σH (fun a ↦ some (τ a))) hpol_p hm_p
    rwa [substHoleSeq_inst] at hres
  have hconcl : r.conclusion.inst (fun x ↦ substHole W (σH x)) τ = substHoleSeq W H := by
    rw [← substHoleSeq_inst, hinst]
  rw [← hconcl]
  exact ⟨.rule r hr (fun x ↦ substHole W (σH x)) τ hside
    fun p hp ↦ Classical.choice (hprems p hp)⟩

/-- Left parametric cut lemma (Belnap): given a cut-free derivation of `S[A/hole]` where all holes
in `S` are c-parts (`suc`), if every cut-free derivation of `X ⊢ A` whose last rule has `A`
right-principal can be cut against `Y` to yield `X ⊢ Y`, then `S[Y/hole]` is cut-free derivable. -/
theorem left_parametric_cut {C : DisplayCalculus F SV FV} (hB : BelnapConditions C)
    {A : F} {Y : DisplayStruct F}
    (hprin : ∀ (r : DisplayRuleSchema F SV FV), r ∈ C.rules →
      ∀ (σ : SV → DisplayStruct F) (τ : FV → F), r.sideCond τ →
      IsRightPrincipal r τ A →
      (∀ p ∈ r.premises, CutFreeDeriv C (p.inst σ τ)) →
      Nonempty (CutFreeDeriv C ⟨(r.conclusion.inst σ τ).ant, Y⟩)) :
    ∀ {S₀ : DisplaySeq F}, CutFreeDeriv C S₀ → ∀ (H : DisplaySeq (Option F)),
      SeqHolesOnlyAt .suc H → substHoleSeq (.form A) H = S₀ →
      Nonempty (CutFreeDeriv C (substHoleSeq Y H)) := by
  classical
  intro S₀ d
  induction d with
  | rule r hr σ τ hside prems ih =>
    intro H hpol hmatch
    have hnotAnt : ¬ (H.ant = .form none ∧ ∃ a : FV, r.conclusion.ant = .fvar a) := by
      rintro ⟨hHant, _⟩
      have hf : Polarity.ant = Polarity.suc := by
        have hp := hpol.1
        rw [hHant] at hp
        exact hp
      cases hf
    by_cases hprinSuc : H.suc = .form none ∧ ∃ a : FV, r.conclusion.suc = .fvar a
    · obtain ⟨hHsuc, a, ha⟩ := hprinSuc
      have hτa : τ a = A := by
        have hs := congrArg DisplaySeq.suc hmatch
        simp only [substHoleSeq_suc, hHsuc, substHole_form_none, SeqPat.inst_suc, ha,
          StructPat.inst_fvar, DisplayStruct.form.injEq] at hs
        exact hs.symm
      have hmatch' : substHoleSeq (.form A) ⟨H.ant, .form (some A)⟩ = r.conclusion.inst σ τ := by
        cases H with
        | mk Hant Hsuc =>
          subst hHsuc
          simpa using hmatch
      have hpol' : SeqHolesOnlyAt .suc ⟨H.ant, .form (some A)⟩ := ⟨hpol.1, trivial⟩
      obtain ⟨σH, hinstH, hsubH, hpolH⟩ :=
        match_seq_nonPrincipal (hB.c3 r hr) (hB.c5 r hr) hmatch' hpol' hnotAnt
          (fun ⟨h, _⟩ ↦ by cases h)
      let σY : SV → DisplayStruct F := fun x ↦ substHole Y (σH x)
      have hc4 := hB.c4 r hr
      have hpremsY : ∀ p ∈ r.premises, CutFreeDeriv C (p.inst σY τ) := by
        intro p hp
        have hpol_p : SeqHolesOnlyAt .suc (p.inst σH (fun a ↦ some (τ a))) :=
          ⟨holesOnlyAt_inst fun x pol hm ↦
              hpolH x pol (hc4 p hp x pol ((SeqPat.mem_svarsWithPol_iff p x pol).mpr (Or.inl hm))),
           holesOnlyAt_inst fun x pol hm ↦
              hpolH x pol (hc4 p hp x pol ((SeqPat.mem_svarsWithPol_iff p x pol).mpr (Or.inr hm)))⟩
        have hm_p : substHoleSeq (.form A) (p.inst σH (fun a ↦ some (τ a))) = p.inst σ τ := by
          rw [substHoleSeq_inst]; simp [hsubH]
        have hres := ih p hp (p.inst σH (fun a ↦ some (τ a))) hpol_p hm_p
        rw [substHoleSeq_inst] at hres
        exact Classical.choice hres
      cases H with
      | mk Hant Hsuc =>
        subst hHsuc
        have hAntY : (r.conclusion.inst σY τ).ant = substHole Y Hant := by
          have h1 : substHole Y (r.conclusion.ant.inst σH (fun a ↦ some (τ a))) =
              r.conclusion.ant.inst σY τ := substHole_inst Y r.conclusion.ant σH τ
          have h2 : r.conclusion.ant.inst σH (fun a ↦ some (τ a)) = Hant :=
            congrArg DisplaySeq.ant hinstH
          rw [SeqPat.inst_ant, ← h1, h2]
        have hres := hprin r hr σY τ hside ⟨a, ha, hτa⟩ hpremsY
        simpa only [substHoleSeq_mk, substHole_form_none, hAntY] using hres
    · obtain ⟨σH, hinstH, hsubH, hpolH⟩ :=
        match_seq_nonPrincipal (hB.c3 r hr) (hB.c5 r hr) hmatch hpol hnotAnt hprinSuc
      exact lift_rule_step hB hr hside ih σH hinstH hsubH hpolH

/-- Symmetric right parametric cut lemma (Belnap): given a cut-free derivation of `S[A/hole]` where
all holes in `S` are a-parts (`ant`), if every cut-free derivation of `A ⊢ Y` whose last rule has
`A` left-principal can be cut against `X` to yield `X ⊢ Y`, then `S[X/hole]` is cut-free
derivable. -/
theorem right_parametric_cut {C : DisplayCalculus F SV FV} (hB : BelnapConditions C)
    {A : F} {X : DisplayStruct F}
    (hprin : ∀ (r : DisplayRuleSchema F SV FV), r ∈ C.rules →
      ∀ (σ : SV → DisplayStruct F) (τ : FV → F), r.sideCond τ →
      IsLeftPrincipal r τ A →
      (∀ p ∈ r.premises, CutFreeDeriv C (p.inst σ τ)) →
      Nonempty (CutFreeDeriv C ⟨X, (r.conclusion.inst σ τ).suc⟩)) :
    ∀ {S₀ : DisplaySeq F}, CutFreeDeriv C S₀ → ∀ (H : DisplaySeq (Option F)),
      SeqHolesOnlyAt .ant H → substHoleSeq (.form A) H = S₀ →
      Nonempty (CutFreeDeriv C (substHoleSeq X H)) := by
  classical
  intro S₀ d
  induction d with
  | rule r hr σ τ hside prems ih =>
    intro H hpol hmatch
    have hnotSuc : ¬ (H.suc = .form none ∧ ∃ a : FV, r.conclusion.suc = .fvar a) := by
      rintro ⟨hHsuc, _⟩
      have hf : Polarity.suc = Polarity.ant := by
        have hp := hpol.2
        rw [hHsuc] at hp
        exact hp
      cases hf
    by_cases hprinAnt : H.ant = .form none ∧ ∃ a : FV, r.conclusion.ant = .fvar a
    · obtain ⟨hHant, a, ha⟩ := hprinAnt
      have hτa : τ a = A := by
        have hs := congrArg DisplaySeq.ant hmatch
        simp only [substHoleSeq_ant, hHant, substHole_form_none, SeqPat.inst_ant, ha,
          StructPat.inst_fvar, DisplayStruct.form.injEq] at hs
        exact hs.symm
      have hmatch' : substHoleSeq (.form A) ⟨.form (some A), H.suc⟩ = r.conclusion.inst σ τ := by
        cases H with
        | mk Hant Hsuc =>
          subst hHant
          simpa using hmatch
      have hpol' : SeqHolesOnlyAt .ant ⟨.form (some A), H.suc⟩ := ⟨trivial, hpol.2⟩
      obtain ⟨σH, hinstH, hsubH, hpolH⟩ :=
        match_seq_nonPrincipal (hB.c3 r hr) (hB.c5 r hr) hmatch' hpol'
          (fun ⟨h, _⟩ ↦ by cases h) hnotSuc
      let σX : SV → DisplayStruct F := fun x ↦ substHole X (σH x)
      have hc4 := hB.c4 r hr
      have hpremsX : ∀ p ∈ r.premises, CutFreeDeriv C (p.inst σX τ) := by
        intro p hp
        have hpol_p : SeqHolesOnlyAt .ant (p.inst σH (fun a ↦ some (τ a))) :=
          ⟨holesOnlyAt_inst fun x pol hm ↦
              hpolH x pol (hc4 p hp x pol ((SeqPat.mem_svarsWithPol_iff p x pol).mpr (Or.inl hm))),
           holesOnlyAt_inst fun x pol hm ↦
              hpolH x pol (hc4 p hp x pol ((SeqPat.mem_svarsWithPol_iff p x pol).mpr (Or.inr hm)))⟩
        have hm_p : substHoleSeq (.form A) (p.inst σH (fun a ↦ some (τ a))) = p.inst σ τ := by
          rw [substHoleSeq_inst]; simp [hsubH]
        have hres := ih p hp (p.inst σH (fun a ↦ some (τ a))) hpol_p hm_p
        rw [substHoleSeq_inst] at hres
        exact Classical.choice hres
      cases H with
      | mk Hant Hsuc =>
        subst hHant
        have hSucX : (r.conclusion.inst σX τ).suc = substHole X Hsuc := by
          have h1 : substHole X (r.conclusion.suc.inst σH (fun a ↦ some (τ a))) =
              r.conclusion.suc.inst σX τ := substHole_inst X r.conclusion.suc σH τ
          have h2 : r.conclusion.suc.inst σH (fun a ↦ some (τ a)) = Hsuc :=
            congrArg DisplaySeq.suc hinstH
          rw [SeqPat.inst_suc, ← h1, h2]
        have hres := hprin r hr σX τ hside ⟨a, ha, hτa⟩ hpremsX
        simpa only [substHoleSeq_mk, substHole_form_none, hSucX] using hres
    · obtain ⟨σH, hinstH, hsubH, hpolH⟩ :=
        match_seq_nonPrincipal (hB.c3 r hr) (hB.c5 r hr) hmatch hpol hprinAnt hnotSuc
      exact lift_rule_step hB hr hside ih σH hinstH hsubH hpolH

/-- Eliminate a bounded-cut derivation whose hypotheses are cut-free derivable and whose cuts are
restricted to formulas where cut-admissibility already holds. -/
private theorem elim_boundedCut {C : DisplayCalculus F SV FV} {P : F → Prop}
    {hyps : Set (DisplaySeq F)}
    (hhyps : ∀ S ∈ hyps, Nonempty (CutFreeDeriv C S))
    (hcut : ∀ B, P B → ∀ X Y, CutFreeDeriv C ⟨X, .form B⟩ → CutFreeDeriv C ⟨.form B, Y⟩ →
      Nonempty (CutFreeDeriv C ⟨X, Y⟩)) :
    ∀ {S : DisplaySeq F}, BoundedCutDeriv C P hyps S → Nonempty (CutFreeDeriv C S) := by
  classical
  intro S d
  induction d with
  | hyp hS => exact hhyps _ hS
  | rule r hr σ τ hside _ ih =>
    exact ⟨.rule r hr σ τ hside fun p hp ↦ Classical.choice (ih p hp)⟩
  | cut hA _ _ ih₁ ih₂ =>
    exact hcut _ hA _ _ (Classical.choice ih₁) (Classical.choice ih₂)

/-- **Belnap's Cut-Admissibility Theorem**: in any display calculus satisfying `(C1)`–`(C8)`,
the cut rule is admissible over cut-free derivations. -/
theorem cut_admissible {C : DisplayCalculus F SV FV} (hB : BelnapConditions C) :
    ∀ (A : F) (X Y : DisplayStruct F),
      CutFreeDeriv C ⟨X, .form A⟩ → CutFreeDeriv C ⟨.form A, Y⟩ →
      Nonempty (CutFreeDeriv C ⟨X, Y⟩) := by
  intro A
  refine C.wfProperSub.induction (C := fun A ↦ ∀ X Y : DisplayStruct F,
    CutFreeDeriv C ⟨X, .form A⟩ → CutFreeDeriv C ⟨.form A, Y⟩ →
    Nonempty (CutFreeDeriv C ⟨X, Y⟩)) A ?_
  intro A ihA X Y d₁ d₂
  have hL : Nonempty (CutFreeDeriv C (substHoleSeq Y ⟨liftStruct X, .form none⟩)) := by
    refine left_parametric_cut hB (A := A) ?_ d₁ ⟨liftStruct X, .form none⟩
      ⟨holesOnlyAt_liftStruct .suc .ant X, rfl⟩ (by simp)
    intro r₁ hr₁ σ₁ τ₁ hside₁ hprin₁ prems₁
    have hR : Nonempty (CutFreeDeriv C
        (substHoleSeq (r₁.conclusion.inst σ₁ τ₁).ant ⟨.form none, liftStruct Y⟩)) := by
      refine right_parametric_cut hB (A := A) ?_ d₂ ⟨.form none, liftStruct Y⟩
        ⟨rfl, holesOnlyAt_liftStruct .ant .suc Y⟩ (by simp)
      intro r₂ hr₂ σ₂ τ₂ hside₂ hprin₂ prems₂
      rcases hB.c8 (A := A) hr₁ hr₂ hside₁ hside₂ hprin₁ hprin₂ with hEq₁ | hEq₂ | hdred
      · rw [hEq₁]
        exact ⟨.rule r₁ hr₁ σ₁ τ₁ hside₁ prems₁⟩
      · rw [hEq₂]
        exact ⟨.rule r₂ hr₂ σ₂ τ₂ hside₂ prems₂⟩
      · obtain ⟨dred⟩ := hdred
        refine elim_boundedCut ?_ (fun B hBA ↦ ihA B hBA) dred
        intro S hS
        rcases hS with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
        · exact ⟨prems₁ p hp⟩
        · exact ⟨prems₂ p hp⟩
    simpa only [substHoleSeq_mk, substHole_form_none, substHole_liftStruct] using hR
  simpa only [substHoleSeq_mk, substHole_form_none, substHole_liftStruct] using hL

/-- **General Cut-Elimination Theorem (Belnap 1982)**: if a display calculus satisfies Belnap's
conditions `(C1)`–`(C8)`, then every derivation with cuts translates to a cut-free derivation of
the same display sequent. -/
theorem general_cut_elimination {C : DisplayCalculus F SV FV} (hB : BelnapConditions C)
    {S : DisplaySeq F} (d : CutDeriv C S) : Nonempty (CutFreeDeriv C S) :=
  elim_boundedCut (fun _ h ↦ False.elim h) (fun A _ ↦ cut_admissible hB A) d

end HoleSubstitutionAndCutElim

end Papers.arxiv_2312_03426
