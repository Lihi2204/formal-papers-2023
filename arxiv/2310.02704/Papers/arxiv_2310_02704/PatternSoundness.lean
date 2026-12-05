module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terru Stübinger, Lars Hupel, "Extending
   Isabelle/HOL's Code Generator with support for the Go programming language",
   arXiv:2310.02704, https://arxiv.org/abs/2310.02704, DOI:
   https://doi.org/10.1007/978-3-031-71177-0_1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02704.Equivalences

/-!
# Type Injectivity and Nested Pattern-Match Soundness (§4.2–§4.3)

Proves the freshness, type-translation injectivity, and full Section 4.3 nested pattern-matching
soundness theorems for the Thingol-to-Go code generator from Terru Stübinger and Lars Hupel,
*Extending Isabelle/HOL's Code Generator with support for the Go programming language*
(`arXiv:2310.02704`, `main.tex:501-575`).

## Main definitions

- `FreshBelow`: freshness invariant for `freshVar base k` identifiers.
- `TyDeclaredIn`: well-scopedness of Thingol types against declared datatypes of `P`.
- `PatWellTypedFor`: datatype-compatibility predicate between a Thingol pattern and scrutinee
  value (mirroring Go's static type guarantee for single-constructor structs and declared types).

## Main results

- `translateType_injective`: injectivity of `translateType P` on declared Thingol types.
- `translatePat_sound_match`, `translatePats_sound_match`: match-success soundness for arbitrary
  nested single- and multi-constructor patterns (`main.tex:540-575`).
- `translatePat_sound_nomatch`, `translatePats_sound_nomatch`: match-failure fallthrough
  soundness for arbitrary nested patterns (`main.tex:540-575`).
- `translateBranches_sound_match`: first-matching-branch dispatch soundness (`main.tex:535`).
- `translateBranches_exhausted_panics`: non-exhaustive pattern match aborts with
  `panic("Match failed")` (`main.tex:526-535`).
-/

namespace Papers.arxiv_2310_02704

public section

/-! ### Freshness Invariants & Monotonicity of `translatePat` -/

/-- An identifier `x` avoids all fresh variables `freshVar base k` with `k ≥ bound`. -/
@[expose]
def FreshBelow (base bound : ℕ) (x : String) : Prop :=
  ∀ k, bound ≤ k → x ≠ freshVar base k

/-- Any identifier of length `≤ base` satisfies `FreshBelow base bound` for every `bound`. -/
theorem freshBelow_of_length_le {base bound : ℕ} {x : String} (hx : x.length ≤ base) :
    FreshBelow base bound x := by
  intro k _ heq
  have hlt := base_lt_length_freshVar base k
  rw [← heq] at hlt
  omega

/-- Any `freshVar base j` with `j < bound` satisfies `FreshBelow base bound`. -/
theorem freshBelow_freshVar {base j bound : ℕ} (hj : j < bound) :
    FreshBelow base bound (freshVar base j) := by
  intro k hk heq
  have := freshVar_injective base heq
  omega

/-- Monotonicity of `FreshBelow` in `bound`. -/
theorem FreshBelow.mono {base b₁ b₂ : ℕ} {x : String} (h : FreshBelow base b₁ x) (hle : b₁ ≤ b₂) :
    FreshBelow base b₂ x :=
  fun k hk ↦ h k (Nat.le_trans hle hk)

/-- Every `freshVar base k` is non-blank (`≠ "_"`), provided `base > 0` or `k > 0`. -/
theorem freshVar_ne_blank {base k : ℕ} (h : 0 < base ∨ 0 < k) : freshVar base k ≠ "_" := by
  intro heq
  have hlen := length_freshVar base k
  have h1 : ("_").length = 1 := rfl
  rw [heq, h1] at hlen
  omega

/-- Helper: `maxNameLen l ≤ base` iff every string in `l` has length `≤ base`. -/
theorem maxNameLen_le_iff {l : List String} {base : ℕ} :
    maxNameLen l ≤ base ↔ ∀ x ∈ l, x.length ≤ base := by
  constructor
  · intro h x hx
    exact Nat.le_trans (length_le_maxNameLen hx) h
  · intro hall
    have hfold : ∀ (xs : List String) (acc : ℕ), acc ≤ base →
        (∀ x ∈ xs, x.length ≤ base) → xs.foldl (fun a s ↦ max a s.length) acc ≤ base := by
      intro xs
      induction xs with
      | nil => intro acc hacc _; exact hacc
      | cons a as ih =>
          intro acc hacc hmem
          exact ih (max acc a.length) (Nat.max_le.mpr ⟨hacc, hmem a (List.mem_cons_self ..)⟩)
            (fun z hz ↦ hmem z (List.mem_cons_of_mem _ hz))
    exact hfold l 0 (Nat.zero_le _) hall

mutual
  /-- Monotonicity of `nextIdx` in `translatePat`. -/
  theorem translatePat_nextIdx_le (P : ThingolProg) (base : ℕ) :
      ∀ (pat : ThingolPat) (nextIdx : ℕ) (scrutVar : String) (bodyCont : GoStmt),
        nextIdx ≤ (translatePat P base nextIdx scrutVar pat bodyCont).2
    | .pvar _, nextIdx, _, _ => by simp [translatePat]
    | .pcon c τs subpats, nextIdx, scrutVar, bodyCont => by
        unfold translatePat
        by_cases hs : P.isSingleCtor c = true
        · simp only [hs, ↓reduceIte]
          cases subpats with
          | nil => simp
          | cons p ps =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              have ih := translatePats_nextIdx_le P base (nextIdx + (p :: ps).length)
                ((freshVars base nextIdx (p :: ps).length).zip (p :: ps)) bodyCont
              omega
        · have hsf : P.isSingleCtor c = false := Bool.eq_false_iff.mpr hs
          simp only [hsf, Bool.false_eq_true, ↓reduceIte]
          cases subpats with
          | nil => simp
          | cons p ps =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              have ih := translatePats_nextIdx_le P base (nextIdx + 2 + (p :: ps).length)
                ((freshVars base (nextIdx + 2) (p :: ps).length).zip (p :: ps)) bodyCont
              omega
  termination_by pat => patSize pat
  decreasing_by
    all_goals
      rw [itemListSize_zip_freshVars]
      simp only [patSize]
      omega

  /-- Monotonicity of `nextIdx` in `translatePats`. -/
  theorem translatePats_nextIdx_le (P : ThingolProg) (base : ℕ) :
      ∀ (nextIdx : ℕ) (items : List (String × ThingolPat)) (bodyCont : GoStmt),
        nextIdx ≤ (translatePats P base nextIdx items bodyCont).2
    | nextIdx, [], _ => by simp [translatePats]
    | nextIdx, (sv, p) :: rest, bodyCont => by
        simp only [translatePats]
        have h1 := translatePats_nextIdx_le P base nextIdx rest bodyCont
        have h2 := translatePat_nextIdx_le P base p
          (translatePats P base nextIdx rest bodyCont).2 sv
          (translatePats P base nextIdx rest bodyCont).1
        omega
  termination_by _ items _ => itemListSize items
  decreasing_by
    · simp only [itemListSize, List.map_cons, patSize.patListSize]
      have hpos := patSize_pos p
      omega
    · simp only [itemListSize, List.map_cons, patSize.patListSize]
      omega
end

mutual
  /-- The next fresh index returned by `translatePat` is independent of `bodyCont`. -/
  theorem translatePat_nextIdx_indep (P : ThingolProg) (base : ℕ) :
      ∀ (pat : ThingolPat) (nextIdx : ℕ) (scrutVar : String) (bc₁ bc₂ : GoStmt),
        (translatePat P base nextIdx scrutVar pat bc₁).2 =
          (translatePat P base nextIdx scrutVar pat bc₂).2
    | .pvar _, _, _, _, _ => by simp [translatePat]
    | .pcon c τs subpats, nextIdx, scrutVar, bc₁, bc₂ => by
        unfold translatePat
        by_cases hs : P.isSingleCtor c = true
        · simp only [hs, ↓reduceIte]
          cases subpats with
          | nil => rfl
          | cons p ps =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              exact translatePats_nextIdx_indep P base (nextIdx + (p :: ps).length)
                ((freshVars base nextIdx (p :: ps).length).zip (p :: ps)) bc₁ bc₂
        · have hsf : P.isSingleCtor c = false := Bool.eq_false_iff.mpr hs
          simp only [hsf, Bool.false_eq_true, ↓reduceIte]
          cases subpats with
          | nil => rfl
          | cons p ps =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              exact translatePats_nextIdx_indep P base (nextIdx + 2 + (p :: ps).length)
                ((freshVars base (nextIdx + 2) (p :: ps).length).zip (p :: ps)) bc₁ bc₂
  termination_by pat => patSize pat
  decreasing_by
    all_goals
      rw [itemListSize_zip_freshVars]
      simp only [patSize]
      omega

  /-- The next fresh index returned by `translatePats` is independent of `bodyCont`. -/
  theorem translatePats_nextIdx_indep (P : ThingolProg) (base : ℕ) :
      ∀ (nextIdx : ℕ) (items : List (String × ThingolPat)) (bc₁ bc₂ : GoStmt),
        (translatePats P base nextIdx items bc₁).2 =
          (translatePats P base nextIdx items bc₂).2
    | _, [], _, _ => by simp [translatePats]
    | nextIdx, (sv, p) :: rest, bc₁, bc₂ => by
        simp only [translatePats]
        have h1 := translatePats_nextIdx_indep P base nextIdx rest bc₁ bc₂
        rw [h1]
        exact translatePat_nextIdx_indep P base p
          (translatePats P base nextIdx rest bc₂).2 sv
          (translatePats P base nextIdx rest bc₁).1
          (translatePats P base nextIdx rest bc₂).1
  termination_by _ items _ _ => itemListSize items
  decreasing_by
    · simp only [itemListSize, List.map_cons, patSize.patListSize]
      have hpos := patSize_pos p
      omega
    · simp only [itemListSize, List.map_cons, patSize.patListSize]
      omega
end

/-! ### Type Translation Injectivity -/

/-- Every datatype referenced by a Thingol type is declared in `P`. -/
inductive TyDeclaredIn (P : ThingolProg) : ThingolTy → Prop where
  /-- Type variables are always declared. -/
  | tvar (α : String) : TyDeclaredIn P (.tvar α)
  /-- Declared datatype constructor applied to declared type arguments. -/
  | tcon {κ args dt} :
      P.lookupDatatype κ = some dt →
      (∀ τ ∈ args, TyDeclaredIn P τ) →
      TyDeclaredIn P (.tcon κ args)
  /-- Function arrow of declared types. -/
  | arrow {d c} : TyDeclaredIn P d → TyDeclaredIn P c → TyDeclaredIn P (.arrow d c)

/-- Helper: two single-constructor datatypes sharing a constructor name are identical under
`WellFormedProg`. -/
private theorem datatype_names_eq_of_single_ctor {P : ThingolProg} (hwf : WellFormedProg P)
    {dt₁ dt₂ : DatatypeDecl} {cd₁ cd₂ : CtorDecl}
    (h1 : dt₁ ∈ P.datatypes) (h2 : dt₂ ∈ P.datatypes)
    (hc1 : dt₁.ctors = [cd₁]) (hc2 : dt₂.ctors = [cd₂])
    (hname : cd₁.name = cd₂.name) : dt₁ = dt₂ := by
  have hnodup := hwf.ctorNamesNodup
  by_contra hne
  rcases List.mem_iff_append.mp h1 with ⟨pre, post, hP⟩
  have h2' : dt₂ ∈ pre ++ post := by
    rw [hP] at h2
    simp only [List.mem_append, List.mem_cons] at h2 ⊢
    rcases h2 with hp | rfl | hq
    · exact Or.inl hp
    · exact absurd rfl hne
    · exact Or.inr hq
  rw [hP, List.flatMap_append, List.flatMap_cons] at hnodup
  have hc1_mem : cd₁.name ∈ dt₁.ctors.map CtorDecl.name := by simp [hc1]
  have hc2_mem : cd₁.name ∈ (pre ++ post).flatMap (fun dt ↦ dt.ctors.map CtorDecl.name) := by
    rw [List.mem_flatMap]
    exact ⟨dt₂, h2', by simp [hc2, hname]⟩
  rw [List.flatMap_append, List.mem_append] at hc2_mem
  have hdisj := List.nodup_append.mp hnodup
  rcases hc2_mem with hpre | hpost
  · exact hdisj.2.2 cd₁.name hpre cd₁.name (List.mem_append_left _ hc1_mem) rfl
  · have hdisj2 := List.nodup_append.mp hdisj.2.1
    exact hdisj2.2.2 cd₁.name hc1_mem cd₁.name hpost rfl

mutual
  /-- **Type Translation Injectivity**: Under `WellFormedProg P`, `translateType P` is injective
  on all Thingol types mentioning declared datatypes of `P`. -/
  theorem translateType_injective {P : ThingolProg} (hwf : WellFormedProg P) :
      ∀ {τ₁ τ₂ : ThingolTy},
        TyDeclaredIn P τ₁ → TyDeclaredIn P τ₂ →
        translateType P τ₁ = translateType P τ₂ → τ₁ = τ₂
    | .tvar α, .tvar β, _, _, h => by
        simp only [translateType, GoTy.tvar.injEq] at h
        rw [h]
    | .arrow d₁ c₁, .arrow d₂ c₂, .arrow hd₁ hc₁, .arrow hd₂ hc₂, h => by
        simp only [translateType, GoTy.tfunc.injEq, List.cons.injEq, and_true] at h
        rw [translateType_injective hwf hd₁ hd₂ h.1, translateType_injective hwf hc₁ hc₂ h.2]
    | .tcon κ₁ a₁, .tcon κ₂ a₂, .tcon (dt := dt₁) hdt₁ ha₁, .tcon (dt := dt₂) hdt₂ ha₂, h => by
        obtain ⟨hmem₁, hname₁⟩ := mem_of_lookupDatatype hdt₁
        obtain ⟨hmem₂, hname₂⟩ := mem_of_lookupDatatype hdt₂
        simp only [translateType, hdt₁, hdt₂] at h
        cases hct₁ : dt₁.ctors with
        | nil =>
            rw [hct₁] at h
            cases hct₂ : dt₂.ctors with
            | nil =>
                rw [hct₂] at h
                simp only [GoTy.tiface.injEq] at h
                rw [← hname₁, ← hname₂, h.1, translateTypeList_injective hwf ha₁ ha₂ h.2]
            | cons cd₂ r₂ =>
                rw [hct₂] at h
                cases r₂ with
                | nil => cases h
                | cons _ _ =>
                    simp only [GoTy.tiface.injEq] at h
                    rw [← hname₁, ← hname₂, h.1, translateTypeList_injective hwf ha₁ ha₂ h.2]
        | cons cd₁ r₁ =>
            rw [hct₁] at h
            cases r₁ with
            | nil =>
                cases hct₂ : dt₂.ctors with
                | nil => rw [hct₂] at h; cases h
                | cons cd₂ r₂ =>
                    rw [hct₂] at h
                    cases r₂ with
                    | nil =>
                        simp only [GoTy.tstruct.injEq] at h
                        have hdteq :=
                          datatype_names_eq_of_single_ctor hwf hmem₁ hmem₂ hct₁ hct₂ h.1
                        have hκ : κ₁ = κ₂ := by rw [← hname₁, ← hname₂, hdteq]
                        rw [hκ, translateTypeList_injective hwf ha₁ ha₂ h.2]
                    | cons _ _ => cases h
            | cons _ _ =>
                cases hct₂ : dt₂.ctors with
                | nil =>
                    rw [hct₂] at h
                    simp only [GoTy.tiface.injEq] at h
                    rw [← hname₁, ← hname₂, h.1, translateTypeList_injective hwf ha₁ ha₂ h.2]
                | cons cd₂ r₂ =>
                    rw [hct₂] at h
                    cases r₂ with
                    | nil => cases h
                    | cons _ _ =>
                        simp only [GoTy.tiface.injEq] at h
                        rw [← hname₁, ← hname₂, h.1, translateTypeList_injective hwf ha₁ ha₂ h.2]
    | .tvar _, .tcon _ _, _, .tcon (dt := dt) hdt _, h => by
        simp only [translateType, hdt] at h
        cases hct : dt.ctors with
        | nil => rw [hct] at h; cases h
        | cons _ r => rw [hct] at h; cases r <;> cases h
    | .tvar _, .arrow _ _, _, _, h => by cases h
    | .tcon _ _, .tvar _, .tcon (dt := dt) hdt _, _, h => by
        simp only [translateType, hdt] at h
        cases hct : dt.ctors with
        | nil => rw [hct] at h; cases h
        | cons _ r => rw [hct] at h; cases r <;> cases h
    | .tcon _ _, .arrow _ _, .tcon (dt := dt) hdt _, _, h => by
        simp only [translateType, hdt] at h
        cases hct : dt.ctors with
        | nil => rw [hct] at h; cases h
        | cons _ r => rw [hct] at h; cases r <;> cases h
    | .arrow _ _, .tvar _, _, _, h => by cases h
    | .arrow _ _, .tcon _ _, _, .tcon (dt := dt) hdt _, h => by
        simp only [translateType, hdt] at h
        cases hct : dt.ctors with
        | nil => rw [hct] at h; cases h
        | cons _ r => rw [hct] at h; cases r <;> cases h
  termination_by τ₁ => sizeOf τ₁
  decreasing_by
    all_goals
      first
      | (simp only [ThingolTy.arrow.sizeOf_spec]; omega)
      | (simp only [ThingolTy.tcon.sizeOf_spec]; omega)

  /-- List-level companion to `translateType_injective`. -/
  theorem translateTypeList_injective {P : ThingolProg} (hwf : WellFormedProg P) :
      ∀ {l₁ l₂ : List ThingolTy},
        (∀ x ∈ l₁, TyDeclaredIn P x) → (∀ y ∈ l₂, TyDeclaredIn P y) →
        translateType.translateTypeList P l₁ = translateType.translateTypeList P l₂ → l₁ = l₂
    | [], [], _, _, _ => rfl
    | [], _ :: _, _, _, h => by simp [translateType.translateTypeList] at h
    | _ :: _, [], _, _, h => by simp [translateType.translateTypeList] at h
    | x :: xs, y :: ys, hl₁, hl₂, h => by
        simp only [translateType.translateTypeList, List.cons.injEq] at h
        rw [translateType_injective hwf (hl₁ x (List.mem_cons_self ..))
              (hl₂ y (List.mem_cons_self ..)) h.1,
            translateTypeList_injective hwf
              (fun a ha ↦ hl₁ a (List.mem_cons_of_mem _ ha))
              (fun b hb ↦ hl₂ b (List.mem_cons_of_mem _ hb)) h.2]
  termination_by l₁ => sizeOf l₁
  decreasing_by
    all_goals
      simp only [List.cons.sizeOf_spec]
      omega
end

/-- Map-form corollary of `translateTypeList_injective`. -/
theorem map_translateType_injective {P : ThingolProg} (hwf : WellFormedProg P)
    {l₁ l₂ : List ThingolTy}
    (hl₁ : ∀ x ∈ l₁, TyDeclaredIn P x) (hl₂ : ∀ y ∈ l₂, TyDeclaredIn P y)
    (heq : l₁.map (translateType P) = l₂.map (translateType P)) : l₁ = l₂ := by
  rw [← translateTypeList_eq_map, ← translateTypeList_eq_map] at heq
  exact translateTypeList_injective hwf hl₁ hl₂ heq

/-! ### Environment & Pattern-Binding Helpers -/

/-- Extending `EnvRel` with a fresh variable outside `vars` preserves `EnvRel`. -/
theorem envRel_goBindVar_fresh {P : ThingolProg} {vars : List String} {ρT : ThingolEnv}
    {ρG : GoEnv} {z : String} {v : GoVal}
    (h : EnvRel P vars ρT ρG) (hz : z ∉ vars) :
    EnvRel P vars ρT (goBindVar z v ρG) := by
  intro y hy
  have hyz : y ≠ z := fun heq ↦ hz (heq ▸ hy)
  have hlk : (goBindVar z v ρG).lookup y = ρG.lookup y := by
    rw [lookup_goBindVar]
    by_cases hbl : z = "_"
    · simp [hbl]
    · simp [hbl, hyz]
  cases h y hy with
  | none hT hG => exact .none hT (hlk.trans hG)
  | some hT hG hV => exact .some hT (hlk.trans hG) hV

/-- Extending `EnvRel` with fresh variables disjoint from `vars` preserves `EnvRel`. -/
theorem envRel_goBindVars_fresh {P : ThingolProg} {vars xs : List String} {ρT : ThingolEnv}
    {ρG : GoEnv} {vs : List GoVal}
    (h : EnvRel P vars ρT ρG) (hdisj : ∀ x ∈ xs, x ∉ vars) :
    EnvRel P vars ρT (goBindVars xs vs ρG) := by
  intro y hy
  have hynot : y ∉ xs := fun hmem ↦ hdisj y hmem hy
  have hlk := lookup_goBindVars_of_notMem (vs := vs) (ρ := ρG) hynot
  cases h y hy with
  | none hT hG => exact .none hT (hlk.trans hG)
  | some hT hG hV => exact .some hT (hlk.trans hG) hV

/-- Binding a matching pair `(x, vT)` / `(x, vG)` (`x ≠ "_"`) extends `EnvRel`. -/
theorem envRel_cons_bind {P : ThingolProg} {vars : List String} {ρT : ThingolEnv} {ρG : GoEnv}
    {x : String} {vT : ThingolVal} {vG : GoVal}
    (h : EnvRel P (vars.filter (· != x)) ρT ρG)
    (hx : x ≠ "_") (hv : ValRel P vT vG) :
    EnvRel P vars ((x, vT) :: ρT) (goBindVar x vG ρG) := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx
    refine .some (by simp [List.lookup]) ?_ hv
    rw [lookup_goBindVar]; simp [hx]
  · have hbe : (y == x) = false := beq_false_of_ne hyx
    have hT : ((x, vT) :: ρT).lookup y = ρT.lookup y := by simp [List.lookup, hbe]
    have hG : (goBindVar x vG ρG).lookup y = ρG.lookup y := by
      rw [lookup_goBindVar]; simp [hx, hyx]
    have hy' : y ∈ vars.filter (· != x) := List.mem_filter.mpr ⟨hy, bne_iff_ne.mpr hyx⟩
    cases h y hy' with
    | none h1 h2 => exact .none (hT.trans h1) (hG.trans h2)
    | some h1 h2 hV => exact .some (hT.trans h1) (hG.trans h2) hV

/-- Every `ValListRel`-related entry at index `i` is `ValRel`-related. -/
theorem valListRel_getElem {P : ThingolProg} :
    ∀ {vsT : List ThingolVal} {vsG : List GoVal} (h : ValListRel P vsT vsG)
      {i : ℕ} (hi : i < vsT.length),
      ValRel P vsT[i] (vsG[i]'(by rw [← valListRel_length h]; exact hi))
  | _, _, .nil, _, hi => by simp at hi
  | _, _, .cons h1 _, 0, _ => h1
  | _, _, .cons _ h2, i + 1, hi => valListRel_getElem h2 (by simp at hi; omega)

mutual
  /-- If `matchPat p v = some σ` and `σ.lookup y = none`, then `y ∉ p.vars`. -/
  theorem notMem_vars_of_matchPat_lookup_none :
      ∀ {p : ThingolPat} {v : ThingolVal} {σ : ThingolEnv} {y : String},
        matchPat p v = some σ → σ.lookup y = none → y ∉ p.vars
    | .pvar x, _, _, y, hm, hlk => by
        simp only [matchPat, Option.some.injEq] at hm
        subst hm
        intro hmem
        simp only [ThingolPat.vars, List.mem_singleton] at hmem
        subst hmem
        simp [List.lookup] at hlk
    | .pcon c τs ps, v, σ, y, hm, hlk => by
        cases v with
        | clos _ _ _ _ _ | dictVal _ _ _ _ _ _ => simp [matchPat] at hm
        | conVal c' τs' vs =>
            simp only [matchPat] at hm
            by_cases hcond : (c == c' && τs == τs' && ps.length == vs.length) = true
            · simp only [hcond, ↓reduceIte] at hm
              exact notMem_varsList_of_matchPats_lookup_none hm hlk
            · have hf : (c == c' && τs == τs' && ps.length == vs.length) = false :=
                Bool.eq_false_iff.mpr hcond
              simp [hf] at hm
  termination_by p => patSize p
  decreasing_by
    simp only [patSize]
    omega

  /-- List-level companion: if `matchPats ps vs = some σ` and `σ.lookup y = none`, then
  `y ∉ ThingolPat.vars.varsList ps`. -/
  theorem notMem_varsList_of_matchPats_lookup_none :
      ∀ {ps : List ThingolPat} {vs : List ThingolVal} {σ : ThingolEnv} {y : String},
        matchPat.matchPats ps vs = some σ → σ.lookup y = none →
        y ∉ ThingolPat.vars.varsList ps
    | [], [], _, _, _, _ => by simp [ThingolPat.vars.varsList]
    | [], _ :: _, _, _, hm, _ => by simp [matchPat.matchPats] at hm
    | _ :: _, [], _, _, hm, _ => by simp [matchPat.matchPats] at hm
    | p :: ps, v :: vs, _, y, hm, hlk => by
        simp only [matchPat.matchPats, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
        rcases hm with ⟨b1, hm1, b2, hm2, rfl⟩
        rw [lookup_append] at hlk
        have hb2 : b2.lookup y = none := by
          cases h : b2.lookup y with
          | none => rfl
          | some _ => simp [h] at hlk
        have hb1 : b1.lookup y = none := by simpa [hb2] using hlk
        simp only [ThingolPat.vars.varsList, List.mem_append, not_or]
        exact ⟨notMem_vars_of_matchPat_lookup_none hm1 hb1,
               notMem_varsList_of_matchPats_lookup_none hm2 hb2⟩
  termination_by ps => patSize.patListSize ps
  decreasing_by
    · simp only [patSize.patListSize]; omega
    · simp only [patSize.patListSize]
      have hpos := patSize_pos p
      omega
end

/-! ### Section 4.3: Match-Success Soundness (`main.tex:540-575`) -/

mutual
  /-- **Section 4.3 Match-Success Soundness for `translatePat` (`main.tex:540-575`)**:
  Whenever `matchPat pat vT = some σ` and `ValRel P vT vG` with `ρG.lookup scrutVar = some vG`,
  there exists an extended Go environment `ρG'` agreeing with `σ` on all pattern-bound variables
  and preserving `ρG` outside `pat.vars` such that every continuation evaluation in `ρG'` lifts
  through `(translatePat P base nextIdx scrutVar pat bodyCont).1` in `ρG`. -/
  theorem translatePat_sound_match {P : ThingolProg} (hwf : WellFormedProg P)
      (base : ℕ) (hbase_pos : 0 < base) :
      ∀ (pat : ThingolPat) (nextIdx : ℕ) (scrutVar : String)
        (vT : ThingolVal) (vG : GoVal) (σ : ThingolEnv) (ρG : GoEnv),
        ValRel P vT vG →
        ρG.lookup scrutVar = some vG →
        FreshBelow base nextIdx scrutVar →
        maxNameLen pat.vars ≤ base →
        (∀ x ∈ pat.vars, x ≠ "_") →
        matchPat pat vT = some σ →
        ∃ ρG' : GoEnv,
          (∀ y, y.length ≤ base → y ∉ pat.vars → ρG'.lookup y = ρG.lookup y) ∧
          (∀ y, y.length ≤ base →
            ∀ vT', σ.lookup y = some vT' → ∃ vG', ρG'.lookup y = some vG' ∧ ValRel P vT' vG') ∧
          (∀ y, FreshBelow base nextIdx y → y ∉ pat.vars →
            (∀ k, nextIdx ≤ k → k < (translatePat P base nextIdx scrutVar pat .skip).2 →
              y ≠ freshVar base k) →
            ρG'.lookup y = ρG.lookup y) ∧
          (∀ bodyCont out,
            GoStmtEval (translateProg P) ρG' bodyCont out →
            GoStmtEval (translateProg P) ρG
              (translatePat P base nextIdx scrutVar pat bodyCont).1 out)
    | .pvar x, nextIdx, scrutVar, vT, vG, σ, ρG, hval, hscrut, _, _, hnb, hmatch => by
        simp only [matchPat, Option.some.injEq] at hmatch
        subst hmatch
        have hx_ne : x ≠ "_" := hnb x (by simp [ThingolPat.vars])
        refine ⟨goBindVar x vG ρG, ?_, ?_, ?_, ?_⟩
        · intro y _ hynot
          have hyx : y ≠ x := fun h ↦ hynot (by simp [ThingolPat.vars, h])
          rw [lookup_goBindVar]; simp [hx_ne, hyx]
        · intro y _ vT' hlk
          by_cases hyx : y = x
          · subst hyx
            simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlk
            subst hlk
            refine ⟨vG, ?_, hval⟩
            rw [lookup_goBindVar]; simp [hx_ne]
          · have hbe : (y == x) = false := beq_false_of_ne hyx
            simp [List.lookup, hbe] at hlk
        · intro y _ hynot _
          have hyx : y ≠ x := fun h ↦ hynot (by simp [ThingolPat.vars, h])
          rw [lookup_goBindVar]; simp [hx_ne, hyx]
        · intro bodyCont out hb
          simp only [translatePat]
          exact .varDecl (.var hscrut) hb
    | .pcon c τs subpats, nextIdx, scrutVar, vT, vG, σ, ρG, hval, hscrut, _,
        hlen, hnb, hmatch => by
        cases vT with
        | clos _ _ _ _ _ | dictVal _ _ _ _ _ _ => simp [matchPat] at hmatch
        | conVal c' τs' vals =>
            simp only [matchPat] at hmatch
            by_cases hcond : (c == c' && τs == τs' && subpats.length == vals.length) = true
            · simp only [hcond, ↓reduceIte] at hmatch
              rcases Bool.and_eq_true_iff.mp hcond with ⟨h12, hlen_eq⟩
              rcases Bool.and_eq_true_iff.mp h12 with ⟨hc_eq, hτ_eq⟩
              have rfl_c : c = c' := beq_iff_eq.mp hc_eq
              have rfl_τ : τs = τs' := beq_iff_eq.mp hτ_eq
              have hlen_pv : subpats.length = vals.length := beq_iff_eq.mp hlen_eq
              subst rfl_c; subst rfl_τ
              cases hval with
              | conSingle hct hsingle hvlen hvs =>
                  rename_i vgs dt cd
                  have hps : P.isSingleCtor c = true := by
                    simp [ThingolProg.isSingleCtor, hct, hsingle]
                  cases hsub : subpats with
                  | nil =>
                      rw [hsub] at hmatch hlen_pv
                      cases vals with
                      | cons _ _ => simp at hlen_pv
                      | nil =>
                          simp only [matchPat.matchPats, Option.some.injEq] at hmatch
                          subst hmatch
                          refine ⟨ρG, fun _ _ _ ↦ rfl, fun _ _ _ h ↦ by simp at h,
                            fun _ _ _ _ ↦ rfl, ?_⟩
                          intro bodyCont out hb
                          unfold translatePat
                          simp [hps, hb]
                  | cons p0 ps0 =>
                      rw [hsub] at hlen_pv hmatch hlen hnb
                      have hne_args : cd.argTys ≠ [] := by
                        intro hnil; rw [hnil] at hvlen
                        simp only [List.length_cons, List.length_nil] at hvlen hlen_pv
                        omega
                      have hdest := destructor_roundtrip hwf hct hne_args
                        (τs.map (translateType P)) vgs ((valListRel_length hvs).symm.trans hvlen)
                      rcases hdest with ⟨tps, head, dbody, hlkDest, hplen, hdEval⟩
                      let fVars := freshVars base nextIdx (p0 :: ps0).length
                      let ρ1 := goBindVars fVars vgs ρG
                      have hfnb : ∀ x ∈ fVars, x ≠ "_" := by
                        intro x hx
                        rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
                        exact freshVar_ne_blank (Or.inl hbase_pos)
                      have hflen : fVars.length = vgs.length := by
                        rw [length_freshVars, hlen_pv, valListRel_length hvs]
                      have hmap : (fVars.zip (p0 :: ps0)).map Prod.snd = p0 :: ps0 :=
                        List.map_snd_zip (by simp [fVars])
                      have hlen_zip_pv : (fVars.zip (p0 :: ps0)).length = vals.length := by
                        simpa [fVars] using hlen_pv
                      have ih := translatePats_sound_match hwf base hbase_pos
                        (nextIdx + (p0 :: ps0).length) (fVars.zip (p0 :: ps0))
                        vals _ σ ρ1 hvs hlen_zip_pv ?_ ?_ ?_ ?_ ?_ (by rw [hmap]; exact hmatch)
                      · rcases ih with ⟨ρG', hkeep, hbind, hfresh_keep, hlift⟩
                        refine ⟨ρG', ?_, hbind, ?_, ?_⟩
                        · intro y hylen hynot
                          rw [hkeep y hylen (by rw [hmap]; simpa [ThingolPat.vars] using hynot)]
                          apply lookup_goBindVars_of_notMem
                          intro hmem
                          rcases List.mem_map.mp hmem with ⟨i, _, rfl⟩
                          have hlt := base_lt_length_freshVar base (nextIdx + i)
                          omega
                        · intro y hyf hynot hyk
                          have hyf2 : FreshBelow base (nextIdx + (p0 :: ps0).length) y :=
                            hyf.mono (by omega)
                          have hynot_f : y ∉ fVars := by
                            intro hmem
                            rcases List.mem_map.mp hmem with ⟨i, _, rfl⟩
                            exact hyf (nextIdx + i) (by omega) rfl
                          have heq_end : (translatePat P base nextIdx scrutVar
                              (.pcon c τs (p0 :: ps0)) .skip).2 =
                              (translatePats P base (nextIdx + (p0 :: ps0).length)
                                (fVars.zip (p0 :: ps0)) .skip).2 := by
                            conv_lhs => unfold translatePat
                            simp [hps, fVars]
                          rw [hfresh_keep y hyf2 (by rw [hmap]; simpa [ThingolPat.vars] using hynot)
                            (fun k hk1 hk2 ↦ hyk k (by omega) (by rw [heq_end]; exact hk2))]
                          exact lookup_goBindVars_of_notMem hynot_f
                        · intro bodyCont out hb
                          conv_lhs => unfold translatePat
                          simp only [hps, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true]
                          refine .multiCallDecl hlkDest (.cons (.var hscrut) .nil)
                            (by simp [hplen]) hdEval hflen.symm ?_
                          exact hlift bodyCont out hb
                      · intro i hi
                        have hlen_zip : (fVars.zip (p0 :: ps0)).length = (p0 :: ps0).length := by
                          simp [fVars]
                        have hi' : i < fVars.length := by rw [length_freshVars]; omega
                        have hfst : (fVars.zip (p0 :: ps0))[i].1 = fVars[i] := by
                          simp [List.getElem_zip]
                        rw [hfst]
                        exact lookup_goBindVars_getElem
                          (nodup_freshVars base nextIdx _) hfnb hflen hi'
                      · intro sv hsv
                        rcases List.mem_map.mp hsv with ⟨pair, hp, rfl⟩
                        have hfmem : pair.1 ∈ fVars := (List.of_mem_zip hp).1
                        rcases List.mem_map.mp hfmem with ⟨i, hi, heq⟩
                        rw [← heq]
                        exact freshBelow_freshVar (by rw [List.mem_range] at hi; omega)
                      · rw [hmap]; exact hlen
                      · rw [hmap]; exact hnb
                      · intro x hx hmem
                        rw [hmap] at hx
                        rcases List.mem_map.mp hmem with ⟨pair, hp, rfl⟩
                        have hfmem : pair.1 ∈ fVars := (List.of_mem_zip hp).1
                        rcases List.mem_map.mp hfmem with ⟨i, _, heq⟩
                        have h1 : pair.1.length ≤ base :=
                          Nat.le_trans (length_le_maxNameLen (by simpa [ThingolPat.vars] using hx))
                            hlen
                        have h2 := base_lt_length_freshVar base (nextIdx + i)
                        rw [heq] at h2
                        omega
              | conMulti hct hmulti hvlen hvs =>
                  rename_i vgs dt cd
                  have hps : P.isSingleCtor c = false := by
                    simp [ThingolProg.isSingleCtor, hct, hmulti]
                  let q := freshVar base nextIdx
                  let m := freshVar base (nextIdx + 1)
                  have hq_ne : q ≠ "_" := freshVar_ne_blank (Or.inl hbase_pos)
                  have hm_ne : m ≠ "_" := freshVar_ne_blank (Or.inl hbase_pos)
                  have hqm_ne : q ≠ m := by
                    intro h; exact absurd (freshVar_injective base h) (by omega)
                  let ρqm := goBindVar m (.vBool true)
                    (goBindVar q (.vStruct c (τs.map (translateType P)) vgs) ρG)
                  have hm_lk : ρqm.lookup m = some (.vBool true) := by
                    rw [lookup_goBindVar]; simp [hm_ne]
                  have hq_lk :
                      ρqm.lookup q = some (.vStruct c (τs.map (translateType P)) vgs) := by
                    simp only [ρqm, lookup_goBindVar, hm_ne, hqm_ne, hq_ne, ↓reduceIte]
                  cases hsub : subpats with
                  | nil =>
                      rw [hsub] at hmatch hlen_pv
                      cases vals with
                      | cons _ _ => simp at hlen_pv
                      | nil =>
                          simp only [matchPat.matchPats, Option.some.injEq] at hmatch
                          subst hmatch
                          refine ⟨ρqm, ?_, fun _ _ _ h ↦ by simp at h, ?_, ?_⟩
                          · intro y hylen _
                            have hyq : y ≠ q := fun heq ↦ by
                              have hlt := base_lt_length_freshVar base nextIdx
                              have hqeq : y = freshVar base nextIdx := heq
                              rw [← hqeq] at hlt; omega
                            have hym : y ≠ m := fun heq ↦ by
                              have hlt := base_lt_length_freshVar base (nextIdx + 1)
                              have hmeq : y = freshVar base (nextIdx + 1) := heq
                              rw [← hmeq] at hlt; omega
                            simp only [ρqm, lookup_goBindVar, hm_ne, hym, hq_ne, hyq, ↓reduceIte]
                          · intro y hyf _ _
                            have hyq : y ≠ q := hyf nextIdx (Nat.le_refl _)
                            have hym : y ≠ m := hyf (nextIdx + 1) (by omega)
                            simp only [ρqm, lookup_goBindVar, hm_ne, hym, hq_ne, hyq, ↓reduceIte]
                          · intro bodyCont out hb
                            conv_lhs => unfold translatePat
                            simp only [hps, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
                            refine .typeAssertMatch (.var hscrut) ?_
                            cases out with
                            | ret rvs => exact .ifSeqTrueRet (.var hm_lk) hb
                            | panicked msg => exact .ifSeqTruePanic (.var hm_lk) hb
                            | fallthrough => exact .ifSeqTrueFall (.var hm_lk) hb .skip
                  | cons p0 ps0 =>
                      rw [hsub] at hlen_pv hmatch hlen hnb
                      have hne_args : cd.argTys ≠ [] := by
                        intro hnil; rw [hnil] at hvlen
                        simp only [List.length_cons, List.length_nil] at hvlen hlen_pv
                        omega
                      have hdest := destructor_roundtrip hwf hct hne_args
                        (τs.map (translateType P)) vgs ((valListRel_length hvs).symm.trans hvlen)
                      rcases hdest with ⟨tps, head, dbody, hlkDest, hplen, hdEval⟩
                      let fVars := freshVars base (nextIdx + 2) (p0 :: ps0).length
                      let ρ1 := goBindVars fVars vgs ρqm
                      have hfnb : ∀ x ∈ fVars, x ≠ "_" := by
                        intro x hx
                        rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
                        exact freshVar_ne_blank (Or.inl hbase_pos)
                      have hflen : fVars.length = vgs.length := by
                        rw [length_freshVars, hlen_pv, valListRel_length hvs]
                      have hmap : (fVars.zip (p0 :: ps0)).map Prod.snd = p0 :: ps0 :=
                        List.map_snd_zip (by simp [fVars])
                      have hlen_zip_pv : (fVars.zip (p0 :: ps0)).length = vals.length := by
                        simpa [fVars] using hlen_pv
                      have ih := translatePats_sound_match hwf base hbase_pos
                        (nextIdx + 2 + (p0 :: ps0).length) (fVars.zip (p0 :: ps0))
                        vals _ σ ρ1 hvs hlen_zip_pv ?_ ?_ ?_ ?_ ?_ (by rw [hmap]; exact hmatch)
                      · rcases ih with ⟨ρG', hkeep, hbind, hfresh_keep, hlift⟩
                        refine ⟨ρG', ?_, hbind, ?_, ?_⟩
                        · intro y hylen hynot
                          rw [hkeep y hylen (by rw [hmap]; simpa [ThingolPat.vars] using hynot)]
                          rw [lookup_goBindVars_of_notMem]
                          · have hyq : y ≠ q := fun heq ↦ by
                              have hlt := base_lt_length_freshVar base nextIdx
                              have hqeq : y = freshVar base nextIdx := heq
                              rw [← hqeq] at hlt; omega
                            have hym : y ≠ m := fun heq ↦ by
                              have hlt := base_lt_length_freshVar base (nextIdx + 1)
                              have hmeq : y = freshVar base (nextIdx + 1) := heq
                              rw [← hmeq] at hlt; omega
                            simp only [ρqm, lookup_goBindVar, hm_ne, hym, hq_ne, hyq, ↓reduceIte]
                          · intro hmem
                            rcases List.mem_map.mp hmem with ⟨i, _, rfl⟩
                            have hlt := base_lt_length_freshVar base (nextIdx + 2 + i)
                            omega
                        · intro y hyf hynot hyk
                          have hyf2 : FreshBelow base (nextIdx + 2 + (p0 :: ps0).length) y :=
                            hyf.mono (by omega)
                          have hynot_f : y ∉ fVars := by
                            intro hmem
                            rcases List.mem_map.mp hmem with ⟨i, _, rfl⟩
                            exact hyf (nextIdx + 2 + i) (by omega) rfl
                          have heq_end : (translatePat P base nextIdx scrutVar
                              (.pcon c τs (p0 :: ps0)) .skip).2 =
                              (translatePats P base (nextIdx + 2 + (p0 :: ps0).length)
                                (fVars.zip (p0 :: ps0)) .skip).2 := by
                            conv_lhs => unfold translatePat
                            simp [hps, fVars]
                          rw [hfresh_keep y hyf2 (by rw [hmap]; simpa [ThingolPat.vars] using hynot)
                            (fun k hk1 hk2 ↦ hyk k (by omega) (by rw [heq_end]; exact hk2))]
                          rw [lookup_goBindVars_of_notMem hynot_f]
                          have hyq : y ≠ q := hyf nextIdx (Nat.le_refl _)
                          have hym : y ≠ m := hyf (nextIdx + 1) (by omega)
                          simp only [ρqm, lookup_goBindVar, hm_ne, hym, hq_ne, hyq, ↓reduceIte]
                        · intro bodyCont out hb
                          conv_lhs => unfold translatePat
                          simp only [hps, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons]
                          refine .typeAssertMatch (.var hscrut) ?_
                          have hinner : GoStmtEval (translateProg P) ρqm
                              (.multiCallDecl fVars (destName c) (τs.map (translateType P))
                                [.var q] (translatePats P base (nextIdx + 2 + (p0 :: ps0).length)
                                  (fVars.zip (p0 :: ps0)) bodyCont).1) out :=
                            .multiCallDecl hlkDest (.cons (.var hq_lk) .nil)
                              (by simp [hplen]) hdEval hflen.symm (hlift bodyCont out hb)
                          cases out with
                          | ret rvs => exact .ifSeqTrueRet (.var hm_lk) hinner
                          | panicked msg => exact .ifSeqTruePanic (.var hm_lk) hinner
                          | fallthrough => exact .ifSeqTrueFall (.var hm_lk) hinner .skip
                      · intro i hi
                        have hlen_zip : (fVars.zip (p0 :: ps0)).length = (p0 :: ps0).length := by
                          simp [fVars]
                        have hi' : i < fVars.length := by rw [length_freshVars]; omega
                        have hfst : (fVars.zip (p0 :: ps0))[i].1 = fVars[i] := by
                          simp [List.getElem_zip]
                        rw [hfst]
                        exact lookup_goBindVars_getElem
                          (nodup_freshVars base (nextIdx + 2) _) hfnb hflen hi'
                      · intro sv hsv
                        rcases List.mem_map.mp hsv with ⟨pair, hp, rfl⟩
                        have hfmem : pair.1 ∈ fVars := (List.of_mem_zip hp).1
                        rcases List.mem_map.mp hfmem with ⟨i, hi, heq⟩
                        rw [← heq]
                        exact freshBelow_freshVar (by rw [List.mem_range] at hi; omega)
                      · rw [hmap]; exact hlen
                      · rw [hmap]; exact hnb
                      · intro x hx hmem
                        rw [hmap] at hx
                        rcases List.mem_map.mp hmem with ⟨pair, hp, rfl⟩
                        have hfmem : pair.1 ∈ fVars := (List.of_mem_zip hp).1
                        rcases List.mem_map.mp hfmem with ⟨i, _, heq⟩
                        have h1 : pair.1.length ≤ base :=
                          Nat.le_trans (length_le_maxNameLen (by simpa [ThingolPat.vars] using hx))
                            hlen
                        have h2 := base_lt_length_freshVar base (nextIdx + 2 + i)
                        rw [heq] at h2
                        omega
            · have hf : (c == c' && τs == τs' && subpats.length == vals.length) = false :=
                Bool.eq_false_iff.mpr hcond
              simp [hf] at hmatch
  termination_by pat => patSize pat
  decreasing_by
    all_goals
      rw [itemListSize_zip_freshVars]
      simp only [patSize, hsub]
      omega

  /-- **Section 4.3 Match-Success Soundness for `translatePats` (`main.tex:540-575`)**. -/
  theorem translatePats_sound_match {P : ThingolProg} (hwf : WellFormedProg P)
      (base : ℕ) (hbase_pos : 0 < base) :
      ∀ (nextIdx : ℕ) (items : List (String × ThingolPat))
        (vsT : List ThingolVal) (vsG : List GoVal) (σ : ThingolEnv) (ρG : GoEnv)
        (hvs : ValListRel P vsT vsG) (hlen_eq : items.length = vsT.length),
        (∀ i (hi : i < items.length),
          ρG.lookup items[i].1 =
            some (vsG[i]'(by rw [← valListRel_length hvs, ← hlen_eq]; exact hi))) →
        (∀ sv ∈ items.map Prod.fst, FreshBelow base nextIdx sv) →
        maxNameLen (ThingolPat.vars.varsList (items.map Prod.snd)) ≤ base →
        (∀ x ∈ ThingolPat.vars.varsList (items.map Prod.snd), x ≠ "_") →
        (∀ x ∈ ThingolPat.vars.varsList (items.map Prod.snd), x ∉ items.map Prod.fst) →
        matchPat.matchPats (items.map Prod.snd) vsT = some σ →
        ∃ ρG' : GoEnv,
          (∀ y, y.length ≤ base → y ∉ ThingolPat.vars.varsList (items.map Prod.snd) →
            ρG'.lookup y = ρG.lookup y) ∧
          (∀ y, y.length ≤ base →
            ∀ vT', σ.lookup y = some vT' → ∃ vG', ρG'.lookup y = some vG' ∧ ValRel P vT' vG') ∧
          (∀ y, FreshBelow base nextIdx y → y ∉ ThingolPat.vars.varsList (items.map Prod.snd) →
            (∀ k, nextIdx ≤ k → k < (translatePats P base nextIdx items .skip).2 →
              y ≠ freshVar base k) →
            ρG'.lookup y = ρG.lookup y) ∧
          (∀ bodyCont out,
            GoStmtEval (translateProg P) ρG' bodyCont out →
            GoStmtEval (translateProg P) ρG
              (translatePats P base nextIdx items bodyCont).1 out)
    | nextIdx, [], vsT, _, σ, ρG, _, hlen, _, _, _, _, _, hmatch => by
        cases vsT with
        | cons _ _ => simp at hlen
        | nil =>
            simp only [List.map_nil, matchPat.matchPats, Option.some.injEq] at hmatch
            subst hmatch
            exact ⟨ρG, fun _ _ _ ↦ rfl, fun _ _ _ h ↦ by simp at h,
              fun _ _ _ _ ↦ rfl, fun _ _ hb ↦ by simpa [translatePats] using hb⟩
    | nextIdx, (sv, p) :: rest, vsT, vsG, σ, ρG, hvs, hlen_eq, hlk, hsf, hlen_vars, hnb, hdisj,
        hmatch => by
        cases hvs with
        | nil => simp at hlen_eq
        | cons hv1 hvRest =>
            rename_i vT1 vG1 vsT1 vsG1
            simp only [List.map_cons, matchPat.matchPats, Option.bind_eq_some_iff,
              Option.map_eq_some_iff] at hmatch
            rcases hmatch with ⟨b1, hm1, b2, hm2, rfl⟩
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen_eq
            have hvars_split : ThingolPat.vars.varsList (((sv, p) :: rest).map Prod.snd) =
                p.vars ++ ThingolPat.vars.varsList (rest.map Prod.snd) := rfl
            have hmax_p : maxNameLen p.vars ≤ base :=
              maxNameLen_le_iff.mpr fun x hx ↦
                maxNameLen_le_iff.mp hlen_vars x
                  (by rw [hvars_split]; exact List.mem_append_left _ hx)
            have hmax_rest : maxNameLen (ThingolPat.vars.varsList (rest.map Prod.snd)) ≤ base :=
              maxNameLen_le_iff.mpr fun x hx ↦
                maxNameLen_le_iff.mp hlen_vars x
                  (by rw [hvars_split]; exact List.mem_append_right _ hx)
            have hnext1_ge := translatePats_nextIdx_le P base nextIdx rest .skip
            let nextIdx1 := (translatePats P base nextIdx rest .skip).2
            have hsv_lk : ρG.lookup sv = some vG1 := hlk 0 (Nat.zero_lt_succ _)
            have hsv_f : FreshBelow base nextIdx1 sv := (hsf sv (by simp)).mono hnext1_ge
            have hnb_p : ∀ x ∈ p.vars, x ≠ "_" := fun x hx ↦
              hnb x (by rw [hvars_split]; exact List.mem_append_left _ hx)
            have ih1 := translatePat_sound_match hwf base hbase_pos p nextIdx1 sv vT1 vG1 b1 ρG
              hv1 hsv_lk hsv_f hmax_p hnb_p hm1
            rcases ih1 with ⟨ρG1, hkeep1, hbind1, hfk1, hlift1⟩
            have hlk_rest : ∀ i (hi : i < rest.length),
                ρG1.lookup rest[i].1 =
                  some (vsG1[i]'(by rw [← valListRel_length hvRest, ← hlen_eq]; exact hi)) := by
              intro i hi
              have hri_mem : rest[i].1 ∈ ((sv, p) :: rest).map Prod.fst :=
                List.mem_cons_of_mem _ (List.mem_map.mpr ⟨rest[i], List.getElem_mem hi, rfl⟩)
              have hri_not_p : rest[i].1 ∉ p.vars := fun hp ↦
                hdisj rest[i].1 (by rw [hvars_split]; exact List.mem_append_left _ hp) hri_mem
              have hri_f : FreshBelow base nextIdx1 rest[i].1 := (hsf _ hri_mem).mono hnext1_ge
              rw [hfk1 rest[i].1 hri_f hri_not_p (fun k hk _ ↦ hri_f k hk)]
              exact hlk (i + 1) (Nat.succ_lt_succ hi)
            have ih2 := translatePats_sound_match hwf base hbase_pos nextIdx rest vsT1 vsG1 b2 ρG1
              hvRest hlen_eq hlk_rest
              (fun x hx ↦ hsf x (List.mem_cons_of_mem _ hx))
              hmax_rest
              (fun x hx ↦ hnb x (by rw [hvars_split]; exact List.mem_append_right _ hx))
              (fun x hx hmem ↦ hdisj x (by rw [hvars_split]; exact List.mem_append_right _ hx)
                (List.mem_cons_of_mem _ hmem))
              hm2
            rcases ih2 with ⟨ρG2, hkeep2, hbind2, hfk2, hlift2⟩
            refine ⟨ρG2, ?_, ?_, ?_, ?_⟩
            · intro y hylen hynot
              rw [hvars_split, List.mem_append, not_or] at hynot
              rw [hkeep2 y hylen hynot.2, hkeep1 y hylen hynot.1]
            · intro y hylen vT' hlk_b
              rw [lookup_append] at hlk_b
              cases hb2 : b2.lookup y with
              | some v2 =>
                  simp only [hb2, Option.some_or, Option.some.injEq] at hlk_b
                  subst hlk_b
                  exact hbind2 y hylen v2 hb2
              | none =>
                  simp only [hb2, Option.none_or] at hlk_b
                  have hynot_rest := notMem_varsList_of_matchPats_lookup_none hm2 hb2
                  rcases hbind1 y hylen vT' hlk_b with ⟨vG', hlk1, hrel1⟩
                  exact ⟨vG', (hkeep2 y hylen hynot_rest).trans hlk1, hrel1⟩
            · intro y hyf hynot hyk
              rw [hvars_split, List.mem_append, not_or] at hynot
              have hnext_eq : (translatePats P base nextIdx ((sv, p) :: rest) .skip).2 =
                  (translatePat P base nextIdx1 sv p
                    (translatePats P base nextIdx rest .skip).1).2 := by
                simp [translatePats, nextIdx1]
              have hnext_skip :
                  (translatePat P base nextIdx1 sv p
                    (translatePats P base nextIdx rest .skip).1).2 =
                  (translatePat P base nextIdx1 sv p .skip).2 :=
                translatePat_nextIdx_indep P base p nextIdx1 sv _ .skip
              rw [hfk2 y hyf hynot.2 (fun k hk1 hk2 ↦ hyk k hk1 (by
                have h2le := translatePat_nextIdx_le P base p nextIdx1 sv
                  (translatePats P base nextIdx rest .skip).1
                rw [hnext_eq]; omega))]
              exact hfk1 y (hyf.mono hnext1_ge) hynot.1 (fun k hk1 hk2 ↦ hyk k (by omega) (by
                rw [hnext_eq, hnext_skip]; exact hk2))
            · intro bodyCont out hb
              have hnext_eq_bc : (translatePats P base nextIdx rest bodyCont).2 = nextIdx1 :=
                translatePats_nextIdx_indep P base nextIdx rest bodyCont .skip
              simp only [translatePats]
              rw [hnext_eq_bc]
              exact hlift1 _ out (hlift2 bodyCont out hb)
  termination_by _ items _ _ _ _ => itemListSize items
  decreasing_by
    · simp only [itemListSize, List.map_cons, patSize.patListSize]
      omega
    · simp only [itemListSize, List.map_cons, patSize.patListSize]
      have hpos := patSize_pos p
      omega
end

/-! ### Section 4.3: Match-Failure Fallthrough & Branch Dispatch Soundness (`main.tex:526-575`) -/

/-- Datatype compatibility between a Thingol pattern `pat` and a runtime scrutinee value `v`
(capturing well-typed pattern matching in Thingol / Functional Go):
- variable patterns accept any value;
- constructor patterns `c[τs] ps` refer to a declared constructor `(dt, cd)` with declared type
  arguments `τs` and matching arity, matched against a constructor value `c'[τs'] vs` with
  declared type arguments `τs'`, where single-constructor datatypes guarantee `c' = c ∧ τs' = τs`
  (Go's static struct typing, `main.tex:440-441`) and matching constructors recursively satisfy
  `PatWellTypedFor` on subpatterns. -/
inductive PatWellTypedFor (P : ThingolProg) : ThingolPat → ThingolVal → Prop where
  /-- Variable pattern is compatible with every runtime value. -/
  | pvar (x : String) (v : ThingolVal) : PatWellTypedFor P (.pvar x) v
  /-- Constructor pattern compatible with a constructor runtime value. -/
  | pcon {c τs subpats c' τs' vals dt cd dt' cd'} :
      P.lookupCtor c = some (dt, cd) →
      P.lookupCtor c' = some (dt', cd') →
      subpats.length = cd.argTys.length →
      (∀ τ ∈ τs, TyDeclaredIn P τ) →
      (∀ τ ∈ τs', TyDeclaredIn P τ) →
      (dt.isSingleCtor = true → c' = c ∧ τs' = τs) →
      (hlen : c' = c → τs' = τs → subpats.length = vals.length) →
      (∀ (hc : c' = c) (hτ : τs' = τs) i (hi : i < subpats.length),
        PatWellTypedFor P subpats[i] (vals[i]'(hlen hc hτ ▸ hi))) →
      PatWellTypedFor P (.pcon c τs subpats) (.conVal c' τs' vals)

mutual
  /-- **Section 4.3 Match-Failure Soundness for `translatePat` (`main.tex:540-575`)**:
  Whenever `matchPat pat vT = none` on a datatype-compatible `ValRel`-related scrutinee `vT`/`vG`,
  `(translatePat P base nextIdx scrutVar pat bodyCont).1` evaluates cleanly to `.fallthrough`. -/
  theorem translatePat_sound_nomatch {P : ThingolProg} (hwf : WellFormedProg P)
      (base : ℕ) (hbase_pos : 0 < base) :
      ∀ (pat : ThingolPat) (nextIdx : ℕ) (scrutVar : String)
        (vT : ThingolVal) (vG : GoVal) (ρG : GoEnv) (bodyCont : GoStmt),
        ValRel P vT vG →
        PatWellTypedFor P pat vT →
        ρG.lookup scrutVar = some vG →
        FreshBelow base nextIdx scrutVar →
        maxNameLen pat.vars ≤ base →
        (∀ x ∈ pat.vars, x ≠ "_") →
        matchPat pat vT = none →
        GoStmtEval (translateProg P) ρG
          (translatePat P base nextIdx scrutVar pat bodyCont).1 .fallthrough
    | .pvar x, _, _, _, _, _, _, _, _, _, _, _, _, hnone => by
        simp [matchPat] at hnone
    | .pcon c τs subpats, nextIdx, scrutVar, vT, vG, ρG, bodyCont,
        hval, hwt, hscrut, _, hlen, hnb, hnone => by
        cases hwt with
        | pcon hct hct' hplen hτdecl hτ'decl hsingle_eq hlen_fn hsub_fn =>
            rename_i c' τs' vals dt cd dt' cd'
            by_cases hmatch_hd : c' = c ∧ τs' = τs
            · rcases hmatch_hd with ⟨hc_eq, hτ_eq⟩
              subst c'; subst τs'
              rw [hct] at hct'; cases hct'
              have hlen_pv : subpats.length = vals.length := hlen_fn rfl rfl
              have hsub_all : ∀ i (hi : i < subpats.length),
                  PatWellTypedFor P subpats[i] (vals[i]'(hlen_pv ▸ hi)) :=
                hsub_fn rfl rfl
              have hcond : (c == c && τs == τs && subpats.length == vals.length) = true := by
                simp [hlen_pv]
              simp only [matchPat, hcond, ↓reduceIte] at hnone
              cases hval with
              | conSingle hct1 hsingle hvlen hvs =>
                  rename_i vgs dt1 cd1
                  rw [hct] at hct1; cases hct1
                  have hps : P.isSingleCtor c = true := by
                    simp [ThingolProg.isSingleCtor, hct, hsingle]
                  cases hsub : subpats with
                  | nil =>
                      rw [hsub] at hnone hlen_pv
                      cases vals with
                      | cons _ _ => simp at hlen_pv
                      | nil => simp [matchPat.matchPats] at hnone
                  | cons p0 ps0 =>
                      have hsub_all' : ∀ i (hi : i < (p0 :: ps0).length),
                          PatWellTypedFor P (p0 :: ps0)[i]
                            (vals[i]'(by rw [← hsub] at hi; exact hlen_pv ▸ hi)) := by
                        intro i hi
                        have hi0 : i < subpats.length := by rw [hsub]; exact hi
                        have hget : (p0 :: ps0)[i] = subpats[i] := by simp [hsub]
                        rw [hget]
                        exact hsub_all i hi0
                      rw [hsub] at hlen_pv hnone hlen hnb
                      have hne_args : cd.argTys ≠ [] := by
                        intro hnil; rw [hnil] at hvlen
                        simp only [List.length_cons, List.length_nil] at hvlen hlen_pv
                        omega
                      have hdest := destructor_roundtrip hwf hct hne_args
                        (τs.map (translateType P)) vgs ((valListRel_length hvs).symm.trans hvlen)
                      rcases hdest with ⟨tps, head, dbody, hlkDest, hdplen, hdEval⟩
                      let fVars := freshVars base nextIdx (p0 :: ps0).length
                      let ρ1 := goBindVars fVars vgs ρG
                      have hfnb : ∀ x ∈ fVars, x ≠ "_" := by
                        intro x hx
                        rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
                        exact freshVar_ne_blank (Or.inl hbase_pos)
                      have hflen : fVars.length = vgs.length := by
                        rw [length_freshVars, hlen_pv, valListRel_length hvs]
                      have hmap : (fVars.zip (p0 :: ps0)).map Prod.snd = p0 :: ps0 :=
                        List.map_snd_zip (by simp [fVars])
                      have hlen_zip_pv : (fVars.zip (p0 :: ps0)).length = vals.length := by
                        simpa [fVars] using hlen_pv
                      have ih := translatePats_sound_nomatch hwf base hbase_pos
                        (nextIdx + (p0 :: ps0).length) (fVars.zip (p0 :: ps0))
                        vals _ ρ1 bodyCont hvs hlen_zip_pv ?_ ?_ ?_ ?_ ?_ ?_
                        (by rw [hmap]; exact hnone)
                      · unfold translatePat
                        simp only [hps, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true]
                        exact .multiCallDecl hlkDest (.cons (.var hscrut) .nil)
                          (by simp [hdplen]) hdEval hflen.symm ih
                      · intro i hi
                        have hi' : i < (p0 :: ps0).length := by
                          have hlen_z : (fVars.zip (p0 :: ps0)).length = (p0 :: ps0).length := by
                            simp [fVars]
                          omega
                        have hsnd : (fVars.zip (p0 :: ps0))[i].2 = (p0 :: ps0)[i] := by
                          simp [List.getElem_zip]
                        rw [hsnd]
                        exact hsub_all' i hi'
                      · intro i hi
                        have hlen_z : (fVars.zip (p0 :: ps0)).length = (p0 :: ps0).length := by
                          simp [fVars]
                        have hi' : i < fVars.length := by rw [length_freshVars]; omega
                        have hfst : (fVars.zip (p0 :: ps0))[i].1 = fVars[i] := by
                          simp [List.getElem_zip]
                        rw [hfst]
                        exact lookup_goBindVars_getElem
                          (nodup_freshVars base nextIdx _) hfnb hflen hi'
                      · intro sv hsv
                        rcases List.mem_map.mp hsv with ⟨pair, hp, rfl⟩
                        have hfmem : pair.1 ∈ fVars := (List.of_mem_zip hp).1
                        rcases List.mem_map.mp hfmem with ⟨i, hi, heq⟩
                        rw [← heq]
                        exact freshBelow_freshVar (by rw [List.mem_range] at hi; omega)
                      · rw [hmap]; exact hlen
                      · rw [hmap]; exact hnb
                      · intro x hx hmem
                        rw [hmap] at hx
                        rcases List.mem_map.mp hmem with ⟨pair, hp, rfl⟩
                        have hfmem : pair.1 ∈ fVars := (List.of_mem_zip hp).1
                        rcases List.mem_map.mp hfmem with ⟨i, _, heq⟩
                        have h1 : pair.1.length ≤ base :=
                          Nat.le_trans (length_le_maxNameLen (by simpa [ThingolPat.vars] using hx))
                            hlen
                        have h2 := base_lt_length_freshVar base (nextIdx + i)
                        rw [heq] at h2
                        omega
              | conMulti hct1 hmulti hvlen hvs =>
                  rename_i vgs dt1 cd1
                  rw [hct] at hct1; cases hct1
                  have hps : P.isSingleCtor c = false := by
                    simp [ThingolProg.isSingleCtor, hct, hmulti]
                  let q := freshVar base nextIdx
                  let m := freshVar base (nextIdx + 1)
                  have hq_ne : q ≠ "_" := freshVar_ne_blank (Or.inl hbase_pos)
                  have hm_ne : m ≠ "_" := freshVar_ne_blank (Or.inl hbase_pos)
                  have hqm_ne : q ≠ m := by
                    intro h; exact absurd (freshVar_injective base h) (by omega)
                  let ρqm := goBindVar m (.vBool true)
                    (goBindVar q (.vStruct c (τs.map (translateType P)) vgs) ρG)
                  have hm_lk : ρqm.lookup m = some (.vBool true) := by
                    rw [lookup_goBindVar]; simp [hm_ne]
                  have hq_lk :
                      ρqm.lookup q = some (.vStruct c (τs.map (translateType P)) vgs) := by
                    simp only [ρqm, lookup_goBindVar, hm_ne, hqm_ne, hq_ne, ↓reduceIte]
                  cases hsub : subpats with
                  | nil =>
                      rw [hsub] at hnone hlen_pv
                      cases vals with
                      | cons _ _ => simp at hlen_pv
                      | nil => simp [matchPat.matchPats] at hnone
                  | cons p0 ps0 =>
                      have hsub_all' : ∀ i (hi : i < (p0 :: ps0).length),
                          PatWellTypedFor P (p0 :: ps0)[i]
                            (vals[i]'(by rw [← hsub] at hi; exact hlen_pv ▸ hi)) := by
                        intro i hi
                        have hi0 : i < subpats.length := by rw [hsub]; exact hi
                        have hget : (p0 :: ps0)[i] = subpats[i] := by simp [hsub]
                        rw [hget]
                        exact hsub_all i hi0
                      rw [hsub] at hlen_pv hnone hlen hnb
                      have hne_args : cd.argTys ≠ [] := by
                        intro hnil; rw [hnil] at hvlen
                        simp only [List.length_cons, List.length_nil] at hvlen hlen_pv
                        omega
                      have hdest := destructor_roundtrip hwf hct hne_args
                        (τs.map (translateType P)) vgs ((valListRel_length hvs).symm.trans hvlen)
                      rcases hdest with ⟨tps, head, dbody, hlkDest, hdplen, hdEval⟩
                      let fVars := freshVars base (nextIdx + 2) (p0 :: ps0).length
                      let ρ1 := goBindVars fVars vgs ρqm
                      have hfnb : ∀ x ∈ fVars, x ≠ "_" := by
                        intro x hx
                        rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
                        exact freshVar_ne_blank (Or.inl hbase_pos)
                      have hflen : fVars.length = vgs.length := by
                        rw [length_freshVars, hlen_pv, valListRel_length hvs]
                      have hmap : (fVars.zip (p0 :: ps0)).map Prod.snd = p0 :: ps0 :=
                        List.map_snd_zip (by simp [fVars])
                      have hlen_zip_pv : (fVars.zip (p0 :: ps0)).length = vals.length := by
                        simpa [fVars] using hlen_pv
                      have ih := translatePats_sound_nomatch hwf base hbase_pos
                        (nextIdx + 2 + (p0 :: ps0).length) (fVars.zip (p0 :: ps0))
                        vals _ ρ1 bodyCont hvs hlen_zip_pv ?_ ?_ ?_ ?_ ?_ ?_
                        (by rw [hmap]; exact hnone)
                      · unfold translatePat
                        simp only [hps, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons]
                        refine .typeAssertMatch (.var hscrut) ?_
                        have hinner : GoStmtEval (translateProg P) ρqm
                            (.multiCallDecl fVars (destName c) (τs.map (translateType P))
                              [.var q] (translatePats P base (nextIdx + 2 + (p0 :: ps0).length)
                                (fVars.zip (p0 :: ps0)) bodyCont).1) .fallthrough :=
                          .multiCallDecl hlkDest (.cons (.var hq_lk) .nil)
                            (by simp [hdplen]) hdEval hflen.symm ih
                        exact .ifSeqTrueFall (.var hm_lk) hinner .skip
                      · intro i hi
                        have hi' : i < (p0 :: ps0).length := by
                          have hlen_z : (fVars.zip (p0 :: ps0)).length = (p0 :: ps0).length := by
                            simp [fVars]
                          omega
                        have hsnd : (fVars.zip (p0 :: ps0))[i].2 = (p0 :: ps0)[i] := by
                          simp [List.getElem_zip]
                        rw [hsnd]
                        exact hsub_all' i hi'
                      · intro i hi
                        have hlen_z : (fVars.zip (p0 :: ps0)).length = (p0 :: ps0).length := by
                          simp [fVars]
                        have hi' : i < fVars.length := by rw [length_freshVars]; omega
                        have hfst : (fVars.zip (p0 :: ps0))[i].1 = fVars[i] := by
                          simp [List.getElem_zip]
                        rw [hfst]
                        exact lookup_goBindVars_getElem
                          (nodup_freshVars base (nextIdx + 2) _) hfnb hflen hi'
                      · intro sv hsv
                        rcases List.mem_map.mp hsv with ⟨pair, hp, rfl⟩
                        have hfmem : pair.1 ∈ fVars := (List.of_mem_zip hp).1
                        rcases List.mem_map.mp hfmem with ⟨i, hi, heq⟩
                        rw [← heq]
                        exact freshBelow_freshVar (by rw [List.mem_range] at hi; omega)
                      · rw [hmap]; exact hlen
                      · rw [hmap]; exact hnb
                      · intro x hx hmem
                        rw [hmap] at hx
                        rcases List.mem_map.mp hmem with ⟨pair, hp, rfl⟩
                        have hfmem : pair.1 ∈ fVars := (List.of_mem_zip hp).1
                        rcases List.mem_map.mp hfmem with ⟨i, _, heq⟩
                        have h1 : pair.1.length ≤ base :=
                          Nat.le_trans (length_le_maxNameLen (by simpa [ThingolPat.vars] using hx))
                            hlen
                        have h2 := base_lt_length_freshVar base (nextIdx + 2 + i)
                        rw [heq] at h2
                        omega
            · -- Mismatch on constructor name or type arguments: must be multi-constructor!
              have hmulti : dt.isSingleCtor = false := by
                cases hs : dt.isSingleCtor with
                | false => rfl
                | true => exact False.elim (hmatch_hd (hsingle_eq hs))
              have hps : P.isSingleCtor c = false := by
                simp [ThingolProg.isSingleCtor, hct, hmulti]
              have hm_ne : freshVar base (nextIdx + 1) ≠ "_" :=
                freshVar_ne_blank (Or.inl hbase_pos)
              have hnot_assert : ∀ i iτ fs,
                  vG ≠ .vIface i iτ c (τs.map (translateType P)) fs := by
                intro i iτ fs hv
                cases hval with
                | conSingle => cases hv
                | conMulti =>
                    injection hv with _ _ hc_eq hτ_eq _
                    have hτeq := map_translateType_injective hwf hτ'decl hτdecl hτ_eq
                    exact hmatch_hd ⟨hc_eq, hτeq⟩
              unfold translatePat
              simp only [hps, Bool.false_eq_true, ↓reduceIte]
              cases subpats with
              | nil =>
                  refine .typeAssertFail (.var hscrut) hnot_assert ?_
                  refine .ifSeqFalse (.var ?_) .skip
                  rw [lookup_goBindVar]; simp [hm_ne]
              | cons _ _ =>
                  refine .typeAssertFail (.var hscrut) hnot_assert ?_
                  refine .ifSeqFalse (.var ?_) .skip
                  rw [lookup_goBindVar]; simp [hm_ne]
  termination_by pat => patSize pat
  decreasing_by
    all_goals
      rw [itemListSize_zip_freshVars]
      simp only [patSize, hsub]
      omega

  /-- **Section 4.3 Match-Failure Soundness for `translatePats` (`main.tex:540-575`)**. -/
  theorem translatePats_sound_nomatch {P : ThingolProg} (hwf : WellFormedProg P)
      (base : ℕ) (hbase_pos : 0 < base) :
      ∀ (nextIdx : ℕ) (items : List (String × ThingolPat))
        (vsT : List ThingolVal) (vsG : List GoVal) (ρG : GoEnv) (bodyCont : GoStmt)
        (hvs : ValListRel P vsT vsG) (hlen_eq : items.length = vsT.length),
        (∀ i (hi : i < items.length),
          PatWellTypedFor P items[i].2 (vsT[i]'(hlen_eq ▸ hi))) →
        (∀ i (hi : i < items.length),
          ρG.lookup items[i].1 =
            some (vsG[i]'(by rw [← valListRel_length hvs, ← hlen_eq]; exact hi))) →
        (∀ sv ∈ items.map Prod.fst, FreshBelow base nextIdx sv) →
        maxNameLen (ThingolPat.vars.varsList (items.map Prod.snd)) ≤ base →
        (∀ x ∈ ThingolPat.vars.varsList (items.map Prod.snd), x ≠ "_") →
        (∀ x ∈ ThingolPat.vars.varsList (items.map Prod.snd), x ∉ items.map Prod.fst) →
        matchPat.matchPats (items.map Prod.snd) vsT = none →
        GoStmtEval (translateProg P) ρG
          (translatePats P base nextIdx items bodyCont).1 .fallthrough
    | _, [], vsT, _, _, _, _, hlen, _, _, _, _, _, _, hnone => by
        cases vsT with
        | cons _ _ => simp at hlen
        | nil => simp [matchPat.matchPats] at hnone
    | nextIdx, (sv, p) :: rest, vsT, vsG, ρG, bodyCont, hvs, hlen_eq, hwt, hlk, hsf,
        hlen_vars, hnb, hdisj, hnone => by
        cases hvs with
        | nil => simp at hlen_eq
        | cons hv1 hvRest =>
            rename_i vT1 vG1 vsT1 vsG1
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen_eq
            have hvars_split : ThingolPat.vars.varsList (((sv, p) :: rest).map Prod.snd) =
                p.vars ++ ThingolPat.vars.varsList (rest.map Prod.snd) := rfl
            have hmax_p : maxNameLen p.vars ≤ base :=
              maxNameLen_le_iff.mpr fun x hx ↦
                maxNameLen_le_iff.mp hlen_vars x
                  (by rw [hvars_split]; exact List.mem_append_left _ hx)
            have hmax_rest : maxNameLen (ThingolPat.vars.varsList (rest.map Prod.snd)) ≤ base :=
              maxNameLen_le_iff.mpr fun x hx ↦
                maxNameLen_le_iff.mp hlen_vars x
                  (by rw [hvars_split]; exact List.mem_append_right _ hx)
            have hnb_p : ∀ x ∈ p.vars, x ≠ "_" := fun x hx ↦
              hnb x (by rw [hvars_split]; exact List.mem_append_left _ hx)
            have hnext1_ge := translatePats_nextIdx_le P base nextIdx rest bodyCont
            let nextIdx1 := (translatePats P base nextIdx rest bodyCont).2
            have hsv_lk : ρG.lookup sv = some vG1 := hlk 0 (Nat.zero_lt_succ _)
            have hsv_f : FreshBelow base nextIdx1 sv := (hsf sv (by simp)).mono hnext1_ge
            have hwt_p : PatWellTypedFor P p vT1 := hwt 0 (Nat.zero_lt_succ _)
            simp only [translatePats]
            cases hm1 : matchPat p vT1 with
            | none =>
                exact translatePat_sound_nomatch hwf base hbase_pos p nextIdx1 sv vT1 vG1 ρG
                  (translatePats P base nextIdx rest bodyCont).1
                  hv1 hwt_p hsv_lk hsv_f hmax_p hnb_p hm1
            | some b1 =>
                have hm2 : matchPat.matchPats (rest.map Prod.snd) vsT1 = none := by
                  simp only [List.map_cons, matchPat.matchPats, hm1, Option.bind_some,
                    Option.map_eq_none_iff] at hnone
                  exact hnone
                have ih1 := translatePat_sound_match hwf base hbase_pos p nextIdx1 sv vT1 vG1 b1 ρG
                  hv1 hsv_lk hsv_f hmax_p hnb_p hm1
                rcases ih1 with ⟨ρG1, _, _, hfk1, hlift1⟩
                have hlk_rest : ∀ i (hi : i < rest.length),
                    ρG1.lookup rest[i].1 =
                      some (vsG1[i]'(by rw [← valListRel_length hvRest, ← hlen_eq]; exact hi)) := by
                  intro i hi
                  have hri_mem : rest[i].1 ∈ ((sv, p) :: rest).map Prod.fst :=
                    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨rest[i], List.getElem_mem hi, rfl⟩)
                  have hri_not_p : rest[i].1 ∉ p.vars := fun hp ↦
                    hdisj rest[i].1 (by rw [hvars_split]; exact List.mem_append_left _ hp) hri_mem
                  have hri_f : FreshBelow base nextIdx1 rest[i].1 :=
                    (hsf _ hri_mem).mono hnext1_ge
                  rw [hfk1 rest[i].1 hri_f hri_not_p (fun k hk _ ↦ hri_f k hk)]
                  exact hlk (i + 1) (Nat.succ_lt_succ hi)
                have ih2 := translatePats_sound_nomatch hwf base hbase_pos nextIdx rest vsT1 vsG1
                  ρG1 bodyCont hvRest hlen_eq
                  (fun i hi ↦ hwt (i + 1) (Nat.succ_lt_succ hi))
                  hlk_rest
                  (fun x hx ↦ hsf x (List.mem_cons_of_mem _ hx))
                  hmax_rest
                  (fun x hx ↦ hnb x (by rw [hvars_split]; exact List.mem_append_right _ hx))
                  (fun x hx hmem ↦ hdisj x (by rw [hvars_split]; exact List.mem_append_right _ hx)
                    (List.mem_cons_of_mem _ hmem))
                  hm2
                exact hlift1 _ .fallthrough ih2
  termination_by _ items _ _ _ _ => itemListSize items
  decreasing_by
    · simp only [itemListSize, List.map_cons, patSize.patListSize]
      omega
    · simp only [itemListSize, List.map_cons, patSize.patListSize]
      have hpos := patSize_pos p
      omega
end

/-- **Section 4.3 First-Matching-Branch Dispatch Soundness (`main.tex:535`)**:
If `findMatchingBranch branches vT = some (σ, rhs)` on a `ValRel`-related scrutinee `vT`/`vG`,
then all earlier non-matching branches fall through cleanly and the matching branch runs in an
extended Go environment `ρG'` agreeing with `σ`, lifting any returning or panicking evaluation of
`translateStmt P rhs` to `translateBranches P base scrutVar branches`. -/
theorem translateBranches_sound_match {P : ThingolProg} (hwf : WellFormedProg P)
    (base : ℕ) (hbase_pos : 0 < base) (scrutVar : String)
    (hscrut_fresh : FreshBelow base 1 scrutVar)
    (vT : ThingolVal) (vG : GoVal) (ρG : GoEnv)
    (hval : ValRel P vT vG) (hscrut : ρG.lookup scrutVar = some vG) :
    ∀ (branches : List (ThingolPat × ThingolTerm)) (σ : ThingolEnv) (rhs : ThingolTerm),
      (∀ br ∈ branches, PatWellTypedFor P br.1 vT) →
      (∀ br ∈ branches, maxNameLen br.1.vars ≤ base) →
      (∀ br ∈ branches, ∀ x ∈ br.1.vars, x ≠ "_") →
      findMatchingBranch branches vT = some (σ, rhs) →
      ∃ ρG' : GoEnv,
        (∀ y, y.length ≤ base →
          ∀ vT', σ.lookup y = some vT' → ∃ vG', ρG'.lookup y = some vG' ∧ ValRel P vT' vG') ∧
        (∀ out, out ≠ .fallthrough →
          GoStmtEval (translateProg P) ρG' (translateStmt P rhs) out →
          GoStmtEval (translateProg P) ρG (translateBranches P base scrutVar branches) out)
  | [], _, _, _, _, _, hfind => by simp [findMatchingBranch] at hfind
  | (p, b) :: rest, σ, rhs, hwt, hlen, hnb, hfind => by
      simp only [findMatchingBranch] at hfind
      cases hm : matchPat p vT with
      | some σ0 =>
          simp only [hm, Option.some.injEq, Prod.mk.injEq] at hfind
          rcases hfind with ⟨rfl, rfl⟩
          have hmatch := translatePat_sound_match hwf base hbase_pos p 1 scrutVar vT vG σ0 ρG
            hval hscrut hscrut_fresh
            (hlen (p, b) (List.mem_cons_self ..))
            (hnb (p, b) (List.mem_cons_self ..)) hm
          rcases hmatch with ⟨ρG', _, hbind, _, hlift⟩
          refine ⟨ρG', hbind, fun out hne hb ↦ ?_⟩
          simp only [translateBranches]
          cases out with
          | fallthrough => exact False.elim (hne rfl)
          | ret rvs => exact .blockSeqRet (hlift (translateStmt P b) (.ret rvs) hb)
          | panicked msg => exact .blockSeqPanic (hlift (translateStmt P b) (.panicked msg) hb)
      | none =>
          simp only [hm] at hfind
          have hfall := translatePat_sound_nomatch hwf base hbase_pos p 1 scrutVar vT vG ρG
            (translateStmt P b) hval
            (hwt (p, b) (List.mem_cons_self ..))
            hscrut hscrut_fresh
            (hlen (p, b) (List.mem_cons_self ..))
            (hnb (p, b) (List.mem_cons_self ..)) hm
          have ih := translateBranches_sound_match hwf base hbase_pos scrutVar hscrut_fresh
            vT vG ρG hval hscrut rest σ rhs
            (fun br hbr ↦ hwt br (List.mem_cons_of_mem _ hbr))
            (fun br hbr ↦ hlen br (List.mem_cons_of_mem _ hbr))
            (fun br hbr ↦ hnb br (List.mem_cons_of_mem _ hbr)) hfind
          rcases ih with ⟨ρG', hbind, hlift⟩
          refine ⟨ρG', hbind, fun out hne hb ↦ ?_⟩
          simp only [translateBranches]
          exact .blockSeqFall hfall (hlift out hne hb)

/-- **Section 4.3 Non-Exhaustive Pattern-Match Panic Theorem (`main.tex:526-535`)**:
If no branch pattern matches `vT` (`findMatchingBranch branches vT = none`) on a well-typed
`ValRel`-related scrutinee `vT`/`vG`, then every branch falls through and `translateBranches`
aborts cleanly with `panic("Match failed")`. -/
theorem translateBranches_exhausted_panics {P : ThingolProg} (hwf : WellFormedProg P)
    (base : ℕ) (hbase_pos : 0 < base) (scrutVar : String)
    (hscrut_fresh : FreshBelow base 1 scrutVar)
    (vT : ThingolVal) (vG : GoVal) (ρG : GoEnv)
    (hval : ValRel P vT vG) (hscrut : ρG.lookup scrutVar = some vG) :
    ∀ branches : List (ThingolPat × ThingolTerm),
      (∀ br ∈ branches, PatWellTypedFor P br.1 vT) →
      (∀ br ∈ branches, maxNameLen br.1.vars ≤ base) →
      (∀ br ∈ branches, ∀ x ∈ br.1.vars, x ≠ "_") →
      findMatchingBranch branches vT = none →
      GoStmtEval (translateProg P) ρG (translateBranches P base scrutVar branches)
        (.panicked "Match failed")
  | [], _, _, _, _ => by
      simp only [translateBranches]
      exact .panic
  | (p, b) :: rest, hwt, hlen, hnb, hnone => by
      simp only [findMatchingBranch] at hnone
      cases hm : matchPat p vT with
      | some _ => simp [hm] at hnone
      | none =>
          simp only [hm] at hnone
          have hfall := translatePat_sound_nomatch hwf base hbase_pos p 1 scrutVar vT vG ρG
            (translateStmt P b) hval
            (hwt (p, b) (List.mem_cons_self ..))
            hscrut hscrut_fresh
            (hlen (p, b) (List.mem_cons_self ..))
            (hnb (p, b) (List.mem_cons_self ..)) hm
          have ih := translateBranches_exhausted_panics hwf base hbase_pos scrutVar hscrut_fresh
            vT vG ρG hval hscrut rest
            (fun br hbr ↦ hwt br (List.mem_cons_of_mem _ hbr))
            (fun br hbr ↦ hlen br (List.mem_cons_of_mem _ hbr))
            (fun br hbr ↦ hnb br (List.mem_cons_of_mem _ hbr)) hnone
          simp only [translateBranches]
          exact .blockSeqFall hfall ih

end

end Papers.arxiv_2310_02704
