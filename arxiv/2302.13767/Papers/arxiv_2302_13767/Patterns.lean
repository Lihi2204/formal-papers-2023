module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Du, Philip B. Zhang, "Enumerations of
   some pattern-avoiding Fishburn permutations", arXiv:2302.13767,
   https://arxiv.org/abs/2302.13767v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.Baxter
public import PaperLib.Combinatorics.PermutationPattern.FerrersWilf
public import PaperLib.Combinatorics.PermutationPattern.SchroderPatterns

/-!
# Classical Permutation Patterns and Poset Identities for `arXiv:2302.13767v1`

Canonical definitions, explicit index-inequality characterizations, direct-sum decompositions,
poset containment relations, and computable sum-indecomposability for the classical permutation
patterns studied in Yujie Du and Philip B. Zhang, *On enumeration of pattern-avoiding Fishburn
permutations* (`arXiv:2302.13767v1`, staged in `Fishburn.tex`):

- The seven classical patterns not already named in
  `PaperLib.Combinatorics.PermutationPattern`: length-4 patterns `perm2134` (`2134`) and
  `perm1324` (`1324`), and length-5 patterns `perm14253` (`14253`), `perm21354` (`21354`),
  `perm31452` (`31452`), `perm31524` (`31524`), and `perm41523` (`41523`).
- Explicit index-inequality characterizations of containment and avoidance on both `PatternPerm`
  (`perm*_le_iff`, `avoids_perm*_iff`) and `Equiv.Perm (Fin n)` (`containsPattern_perm*_iff`,
  `avoidsPattern_perm*_iff`), including `PatternPerm.perm3124`.
- Direct-sum identities (`1243 = 1 ⊕ 132`, `1324 = 1 ⊕ 213`, `1423 = 1 ⊕ 312`,
  `14253 = 1 ⊕ 3142`, `21354 = 21 ⊕ 132`, `2134 = 21 ⊕ 12`, `2143 = 21 ⊕ 21`), subpattern
  embeddings into `3124`, `4123`, `21354`, `31452`, `31524`, `41523`, and `3142`, direct-sum
  cancellation laws, and computable `IsSumIndecomposable`.

## Main declarations

- `Papers.arxiv_2302_13767.perm2134`, `Papers.arxiv_2302_13767.perm1324`,
  `Papers.arxiv_2302_13767.perm14253`, `Papers.arxiv_2302_13767.perm21354`,
  `Papers.arxiv_2302_13767.perm31452`, `Papers.arxiv_2302_13767.perm31524`,
  `Papers.arxiv_2302_13767.perm41523`: canonical `PatternPerm` constants.
- `Papers.arxiv_2302_13767.perm2134_le_iff` .. `Papers.arxiv_2302_13767.avoids_perm41523_iff`
  and `Papers.arxiv_2302_13767.containsPattern_perm2134_iff` ..
  `Papers.arxiv_2302_13767.avoidsPattern_perm41523_iff`: explicit index characterizations.
- `Papers.arxiv_2302_13767.perm1243_eq_directSum` ..
  `Papers.arxiv_2302_13767.perm231_le_perm3142`: direct-sum decompositions and poset embeddings.
- `Papers.arxiv_2302_13767.directSum_cancel_left`,
  `Papers.arxiv_2302_13767.directSum_cancel_right`,
  `Papers.arxiv_2302_13767.val_perm_directSum_zero`: `PatternPerm.directSum` algebra helpers.
- `Papers.arxiv_2302_13767.IsSumIndecomposable`,
  `Papers.arxiv_2302_13767.not_eq_directSum_of_isSumIndecomposable`,
  `Papers.arxiv_2302_13767.isSumIndecomposable_paper_patterns`: sum-indecomposable patterns.

## Source correspondence

- `Fishburn.tex` (`arXiv:2302.13767v1`):
  - Section 1 (, direct-sum definitions, ):
    classical pattern constants, direct-sum decompositions, and subpattern embeddings into `3142`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13767

open Equiv
open Equiv.Perm hiding Disjoint

section PrivatePatternHelpers

private lemma not_exists_quad {α : Type*} [LT α] {P : α → α → α → α → Prop} :
    (¬ ∃ i j k l : α, i < j ∧ j < k ∧ k < l ∧ P i j k l) ↔
      ∀ i j k l : α, i < j → j < k → k < l → ¬ P i j k l :=
  ⟨fun h i j k l hij hjk hkl hp ↦ h ⟨i, j, k, l, hij, hjk, hkl, hp⟩,
   fun h ⟨i, j, k, l, hij, hjk, hkl, hp⟩ ↦ h i j k l hij hjk hkl hp⟩

private lemma not_exists_quint {α : Type*} [LT α] {P : α → α → α → α → α → Prop} :
    (¬ ∃ i j k l m : α, i < j ∧ j < k ∧ k < l ∧ l < m ∧ P i j k l m) ↔
      ∀ i j k l m : α, i < j → j < k → k < l → l < m → ¬ P i j k l m :=
  ⟨fun h i j k l m hij hjk hkl hlm hp ↦ h ⟨i, j, k, l, m, hij, hjk, hkl, hlm, hp⟩,
   fun h ⟨i, j, k, l, m, hij, hjk, hkl, hlm, hp⟩ ↦ h i j k l m hij hjk hkl hlm hp⟩

private lemma strictMono_fin4_iff {α : Type*} [Preorder α] (f : Fin 4 → α) :
    StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 ∧ f 2 < f 3 := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma strictMono_fin5_iff {α : Type*} [Preorder α] (f : Fin 5 → α) :
    StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 ∧ f 2 < f 3 ∧ f 3 < f 4 := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private def pos4 {α : Type*} (i j k l : α) : Fin 4 → α
  | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k | ⟨3, _⟩ => l

private def pos5 {α : Type*} (i j k l m : α) : Fin 5 → α
  | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k | ⟨3, _⟩ => l | ⟨4, _⟩ => m

end PrivatePatternHelpers

section PaperPatterns

/-- The length-4 pattern `2134` (`0 ↦ 1, 1 ↦ 0, 2 ↦ 2, 3 ↦ 3`). -/
@[expose] def perm2134 : PatternPerm :=
  PatternPerm.ofList [2, 1, 3, 4] (by decide) (by decide) (by decide)

/-- The length-4 pattern `1324` (`0 ↦ 0, 1 ↦ 2, 2 ↦ 1, 3 ↦ 3`). -/
@[expose] def perm1324 : PatternPerm :=
  PatternPerm.ofList [1, 3, 2, 4] (by decide) (by decide) (by decide)

/-- The length-5 pattern `14253` (`0 ↦ 0, 1 ↦ 3, 2 ↦ 1, 3 ↦ 4, 4 ↦ 2`). -/
@[expose] def perm14253 : PatternPerm :=
  PatternPerm.ofList [1, 4, 2, 5, 3] (by decide) (by decide) (by decide)

/-- The length-5 pattern `21354` (`0 ↦ 1, 1 ↦ 0, 2 ↦ 2, 3 ↦ 4, 4 ↦ 3`). -/
@[expose] def perm21354 : PatternPerm :=
  PatternPerm.ofList [2, 1, 3, 5, 4] (by decide) (by decide) (by decide)

/-- The length-5 pattern `31452` (`0 ↦ 2, 1 ↦ 0, 2 ↦ 3, 3 ↦ 4, 4 ↦ 1`). -/
@[expose] def perm31452 : PatternPerm :=
  PatternPerm.ofList [3, 1, 4, 5, 2] (by decide) (by decide) (by decide)

/-- The length-5 pattern `31524` (`0 ↦ 2, 1 ↦ 0, 2 ↦ 4, 3 ↦ 1, 4 ↦ 3`). -/
@[expose] def perm31524 : PatternPerm :=
  PatternPerm.ofList [3, 1, 5, 2, 4] (by decide) (by decide) (by decide)

/-- The length-5 pattern `41523` (`0 ↦ 3, 1 ↦ 0, 2 ↦ 4, 3 ↦ 1, 4 ↦ 2`). -/
@[expose] def perm41523 : PatternPerm :=
  PatternPerm.ofList [4, 1, 5, 2, 3] (by decide) (by decide) (by decide)

@[simp, grind =] theorem size_perm2134 : perm2134.size = 4 := rfl
@[simp, grind =] theorem size_perm1324 : perm1324.size = 4 := rfl
@[simp, grind =] theorem size_perm14253 : perm14253.size = 5 := rfl
@[simp, grind =] theorem size_perm21354 : perm21354.size = 5 := rfl
@[simp, grind =] theorem size_perm31452 : perm31452.size = 5 := rfl
@[simp, grind =] theorem size_perm31524 : perm31524.size = 5 := rfl
@[simp, grind =] theorem size_perm41523 : perm41523.size = 5 := rfl

/-- Entry values of the pattern `perm2134`. -/
theorem val_perm_perm2134 (i : Fin 4) :
    (perm2134.perm i).val = ([1, 0, 2, 3] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm1324`. -/
theorem val_perm_perm1324 (i : Fin 4) :
    (perm1324.perm i).val = ([0, 2, 1, 3] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm14253`. -/
theorem val_perm_perm14253 (i : Fin 5) :
    (perm14253.perm i).val = ([0, 3, 1, 4, 2] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm21354`. -/
theorem val_perm_perm21354 (i : Fin 5) :
    (perm21354.perm i).val = ([1, 0, 2, 4, 3] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm31452`. -/
theorem val_perm_perm31452 (i : Fin 5) :
    (perm31452.perm i).val = ([2, 0, 3, 4, 1] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm31524`. -/
theorem val_perm_perm31524 (i : Fin 5) :
    (perm31524.perm i).val = ([2, 0, 4, 1, 3] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm41523`. -/
theorem val_perm_perm41523 (i : Fin 5) :
    (perm41523.perm i).val = ([3, 0, 4, 1, 2] : List ℕ)[i.val] := by fin_cases i <;> rfl

end PaperPatterns

section PatternPermIndexCharacterizations

private lemma isOrderIsomorphic_iff_strictMono_comp_symm {σ π : PatternPerm}
    (pos : Fin σ.size → Fin π.size) :
    IsOrderIsomorphic (fun t ↦ π.perm (pos t)) σ.perm ↔
      StrictMono (fun x : Fin σ.size ↦ π.perm (pos (σ.perm.symm x))) := by
  rw [isOrderIsomorphic_def]
  refine ⟨fun h x y hxy ↦ (h (σ.perm.symm x) (σ.perm.symm y)).mpr ?_, fun hsm a b ↦ ?_⟩
  · simpa only [Equiv.apply_symm_apply] using hxy
  · simpa only [Equiv.symm_apply_apply] using hsm.lt_iff_lt (a := σ.perm a) (b := σ.perm b)

private lemma le_iff_quad {σ π : PatternPerm} (hsz : σ.size = 4) (a b c d : Fin 4)
    (ha : (σ.perm (a.cast hsz.symm)).val = 0) (hb : (σ.perm (b.cast hsz.symm)).val = 1)
    (hc : (σ.perm (c.cast hsz.symm)).val = 2) (hd : (σ.perm (d.cast hsz.symm)).val = 3) :
    σ ≤ π ↔
      ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
        π.perm (pos4 i j k l a) < π.perm (pos4 i j k l b) ∧
        π.perm (pos4 i j k l b) < π.perm (pos4 i j k l c) ∧
        π.perm (pos4 i j k l c) < π.perm (pos4 i j k l d) := by
  cases σ with
  | mk m hm p =>
    dsimp only at hsz ha hb hc hd; subst hsz
    have ha' : p a = 0 := Fin.ext ha; have hb' : p b = 1 := Fin.ext hb
    have hc' : p c = 2 := Fin.ext hc; have hd' : p d = 3 := Fin.ext hd
    have h0 : p.symm 0 = a := (Equiv.symm_apply_eq p).mpr ha'.symm
    have h1 : p.symm 1 = b := (Equiv.symm_apply_eq p).mpr hb'.symm
    have h2 : p.symm 2 = c := (Equiv.symm_apply_eq p).mpr hc'.symm
    have h3 : p.symm 3 = d := (Equiv.symm_apply_eq p).mpr hd'.symm
    rw [PatternPerm.le_iff_nonempty_embedding]
    constructor
    · rintro ⟨f⟩
      have hpos : ∀ t : Fin 4, pos4 (f 0) (f 1) (f 2) (f 3) t = f t := fun t ↦ by
        fin_cases t <;> rfl
      refine ⟨f 0, f 1, f 2, f 3, f.strictMono (by decide : (0 : Fin 4) < 1),
        f.strictMono (by decide : (1 : Fin 4) < 2), f.strictMono (by decide : (2 : Fin 4) < 3),
        ?_, ?_, ?_⟩
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p a < p b; rw [ha', hb']; decide
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p b < p c; rw [hb', hc']; decide
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p c < p d; rw [hc', hd']; decide
    · rintro ⟨i, j, k, l, hij, hjk, hkl, hab, hbc, hcd⟩
      refine ⟨⟨OrderEmbedding.ofStrictMono (pos4 i j k l)
          ((strictMono_fin4_iff (pos4 i j k l)).mpr ⟨hij, hjk, hkl⟩),
        (isOrderIsomorphic_iff_strictMono_comp_symm (σ := ⟨4, hm, p⟩) (pos4 i j k l)).mpr ?_⟩⟩
      exact (strictMono_fin4_iff _).mpr
        ⟨by simpa [h0, h1] using hab, by simpa [h1, h2] using hbc, by simpa [h2, h3] using hcd⟩

private lemma le_iff_quint {σ π : PatternPerm} (hsz : σ.size = 5) (a b c d e : Fin 5)
    (ha : (σ.perm (a.cast hsz.symm)).val = 0) (hb : (σ.perm (b.cast hsz.symm)).val = 1)
    (hc : (σ.perm (c.cast hsz.symm)).val = 2) (hd : (σ.perm (d.cast hsz.symm)).val = 3)
    (he : (σ.perm (e.cast hsz.symm)).val = 4) :
    σ ≤ π ↔
      ∃ i j k l m : Fin π.size, i < j ∧ j < k ∧ k < l ∧ l < m ∧
        π.perm (pos5 i j k l m a) < π.perm (pos5 i j k l m b) ∧
        π.perm (pos5 i j k l m b) < π.perm (pos5 i j k l m c) ∧
        π.perm (pos5 i j k l m c) < π.perm (pos5 i j k l m d) ∧
        π.perm (pos5 i j k l m d) < π.perm (pos5 i j k l m e) := by
  cases σ with
  | mk n hn p =>
    dsimp only at hsz ha hb hc hd he; subst hsz
    have ha' : p a = 0 := Fin.ext ha; have hb' : p b = 1 := Fin.ext hb
    have hc' : p c = 2 := Fin.ext hc; have hd' : p d = 3 := Fin.ext hd
    have he' : p e = 4 := Fin.ext he
    have h0 : p.symm 0 = a := (Equiv.symm_apply_eq p).mpr ha'.symm
    have h1 : p.symm 1 = b := (Equiv.symm_apply_eq p).mpr hb'.symm
    have h2 : p.symm 2 = c := (Equiv.symm_apply_eq p).mpr hc'.symm
    have h3 : p.symm 3 = d := (Equiv.symm_apply_eq p).mpr hd'.symm
    have h4 : p.symm 4 = e := (Equiv.symm_apply_eq p).mpr he'.symm
    rw [PatternPerm.le_iff_nonempty_embedding]
    constructor
    · rintro ⟨f⟩
      have hpos : ∀ t : Fin 5, pos5 (f 0) (f 1) (f 2) (f 3) (f 4) t = f t := fun t ↦ by
        fin_cases t <;> rfl
      refine ⟨f 0, f 1, f 2, f 3, f 4, f.strictMono (by decide : (0 : Fin 5) < 1),
        f.strictMono (by decide : (1 : Fin 5) < 2), f.strictMono (by decide : (2 : Fin 5) < 3),
        f.strictMono (by decide : (3 : Fin 5) < 4), ?_, ?_, ?_, ?_⟩
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p a < p b; rw [ha', hb']; decide
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p b < p c; rw [hb', hc']; decide
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p c < p d; rw [hc', hd']; decide
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p d < p e; rw [hd', he']; decide
    · rintro ⟨i, j, k, l, m, hij, hjk, hkl, hlm, hab, hbc, hcd, hde⟩
      refine ⟨⟨OrderEmbedding.ofStrictMono (pos5 i j k l m)
          ((strictMono_fin5_iff (pos5 i j k l m)).mpr ⟨hij, hjk, hkl, hlm⟩),
        (isOrderIsomorphic_iff_strictMono_comp_symm
          (σ := ⟨5, hn, p⟩) (pos5 i j k l m)).mpr ?_⟩⟩
      exact (strictMono_fin5_iff _).mpr
        ⟨by simpa [h0, h1] using hab, by simpa [h1, h2] using hbc,
         by simpa [h2, h3] using hcd, by simpa [h3, h4] using hde⟩

/-- `2134` is contained in `π` iff there exist `i < j < k < l` with
`π(j) < π(i) < π(k) < π(l)`. -/
theorem perm2134_le_iff (π : PatternPerm) :
    perm2134 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm j < π.perm i ∧ π.perm i < π.perm k ∧ π.perm k < π.perm l :=
  le_iff_quad size_perm2134 1 0 2 3 rfl rfl rfl rfl

theorem avoids_perm2134_iff (π : PatternPerm) :
    π.Avoids perm2134 ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm j < π.perm i ∧ π.perm i < π.perm k ∧ π.perm k < π.perm l) :=
  (PatternPerm.avoids_iff.trans (perm2134_le_iff π).not).trans not_exists_quad

/-- `1324` is contained in `π` iff there exist `i < j < k < l` with
`π(i) < π(k) < π(j) < π(l)`. -/
theorem perm1324_le_iff (π : PatternPerm) :
    perm1324 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm i < π.perm k ∧ π.perm k < π.perm j ∧ π.perm j < π.perm l :=
  le_iff_quad size_perm1324 0 2 1 3 rfl rfl rfl rfl

theorem avoids_perm1324_iff (π : PatternPerm) :
    π.Avoids perm1324 ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm i < π.perm k ∧ π.perm k < π.perm j ∧ π.perm j < π.perm l) :=
  (PatternPerm.avoids_iff.trans (perm1324_le_iff π).not).trans not_exists_quad

/-- `3124` is contained in `π` iff there exist `i < j < k < l` with
`π(j) < π(k) < π(i) < π(l)`. -/
theorem perm3124_le_iff (π : PatternPerm) :
    PatternPerm.perm3124 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm j < π.perm k ∧ π.perm k < π.perm i ∧ π.perm i < π.perm l :=
  le_iff_quad PatternPerm.size_perm3124 1 2 0 3
    (PatternPerm.val_perm_perm3124 1) (PatternPerm.val_perm_perm3124 2)
    (PatternPerm.val_perm_perm3124 0) (PatternPerm.val_perm_perm3124 3)

theorem avoids_perm3124_iff (π : PatternPerm) :
    π.Avoids PatternPerm.perm3124 ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm j < π.perm k ∧ π.perm k < π.perm i ∧ π.perm i < π.perm l) :=
  (PatternPerm.avoids_iff.trans (perm3124_le_iff π).not).trans not_exists_quad

/-- `14253` is contained in `π` iff there exist `i < j < k < l < m` with
`π(i) < π(k) < π(m) < π(j) < π(l)`. -/
theorem perm14253_le_iff (π : PatternPerm) :
    perm14253 ≤ π ↔ ∃ i j k l m : Fin π.size, i < j ∧ j < k ∧ k < l ∧ l < m ∧
      π.perm i < π.perm k ∧ π.perm k < π.perm m ∧
      π.perm m < π.perm j ∧ π.perm j < π.perm l :=
  le_iff_quint size_perm14253 0 2 4 1 3 rfl rfl rfl rfl rfl

theorem avoids_perm14253_iff (π : PatternPerm) :
    π.Avoids perm14253 ↔ ∀ i j k l m : Fin π.size, i < j → j < k → k < l → l < m →
      ¬ (π.perm i < π.perm k ∧ π.perm k < π.perm m ∧
        π.perm m < π.perm j ∧ π.perm j < π.perm l) :=
  (PatternPerm.avoids_iff.trans (perm14253_le_iff π).not).trans not_exists_quint

/-- `21354` is contained in `π` iff there exist `i < j < k < l < m` with
`π(j) < π(i) < π(k) < π(m) < π(l)`. -/
theorem perm21354_le_iff (π : PatternPerm) :
    perm21354 ≤ π ↔ ∃ i j k l m : Fin π.size, i < j ∧ j < k ∧ k < l ∧ l < m ∧
      π.perm j < π.perm i ∧ π.perm i < π.perm k ∧
      π.perm k < π.perm m ∧ π.perm m < π.perm l :=
  le_iff_quint size_perm21354 1 0 2 4 3 rfl rfl rfl rfl rfl

theorem avoids_perm21354_iff (π : PatternPerm) :
    π.Avoids perm21354 ↔ ∀ i j k l m : Fin π.size, i < j → j < k → k < l → l < m →
      ¬ (π.perm j < π.perm i ∧ π.perm i < π.perm k ∧
        π.perm k < π.perm m ∧ π.perm m < π.perm l) :=
  (PatternPerm.avoids_iff.trans (perm21354_le_iff π).not).trans not_exists_quint

/-- `31452` is contained in `π` iff there exist `i < j < k < l < m` with
`π(j) < π(m) < π(i) < π(k) < π(l)`. -/
theorem perm31452_le_iff (π : PatternPerm) :
    perm31452 ≤ π ↔ ∃ i j k l m : Fin π.size, i < j ∧ j < k ∧ k < l ∧ l < m ∧
      π.perm j < π.perm m ∧ π.perm m < π.perm i ∧
      π.perm i < π.perm k ∧ π.perm k < π.perm l :=
  le_iff_quint size_perm31452 1 4 0 2 3 rfl rfl rfl rfl rfl

theorem avoids_perm31452_iff (π : PatternPerm) :
    π.Avoids perm31452 ↔ ∀ i j k l m : Fin π.size, i < j → j < k → k < l → l < m →
      ¬ (π.perm j < π.perm m ∧ π.perm m < π.perm i ∧
        π.perm i < π.perm k ∧ π.perm k < π.perm l) :=
  (PatternPerm.avoids_iff.trans (perm31452_le_iff π).not).trans not_exists_quint

/-- `31524` is contained in `π` iff there exist `i < j < k < l < m` with
`π(j) < π(l) < π(i) < π(m) < π(k)`. -/
theorem perm31524_le_iff (π : PatternPerm) :
    perm31524 ≤ π ↔ ∃ i j k l m : Fin π.size, i < j ∧ j < k ∧ k < l ∧ l < m ∧
      π.perm j < π.perm l ∧ π.perm l < π.perm i ∧
      π.perm i < π.perm m ∧ π.perm m < π.perm k :=
  le_iff_quint size_perm31524 1 3 0 4 2 rfl rfl rfl rfl rfl

theorem avoids_perm31524_iff (π : PatternPerm) :
    π.Avoids perm31524 ↔ ∀ i j k l m : Fin π.size, i < j → j < k → k < l → l < m →
      ¬ (π.perm j < π.perm l ∧ π.perm l < π.perm i ∧
        π.perm i < π.perm m ∧ π.perm m < π.perm k) :=
  (PatternPerm.avoids_iff.trans (perm31524_le_iff π).not).trans not_exists_quint

/-- `41523` is contained in `π` iff there exist `i < j < k < l < m` with
`π(j) < π(l) < π(m) < π(i) < π(k)`. -/
theorem perm41523_le_iff (π : PatternPerm) :
    perm41523 ≤ π ↔ ∃ i j k l m : Fin π.size, i < j ∧ j < k ∧ k < l ∧ l < m ∧
      π.perm j < π.perm l ∧ π.perm l < π.perm m ∧
      π.perm m < π.perm i ∧ π.perm i < π.perm k :=
  le_iff_quint size_perm41523 1 3 4 0 2 rfl rfl rfl rfl rfl

theorem avoids_perm41523_iff (π : PatternPerm) :
    π.Avoids perm41523 ↔ ∀ i j k l m : Fin π.size, i < j → j < k → k < l → l < m →
      ¬ (π.perm j < π.perm l ∧ π.perm l < π.perm m ∧
        π.perm m < π.perm i ∧ π.perm i < π.perm k) :=
  (PatternPerm.avoids_iff.trans (perm41523_le_iff π).not).trans not_exists_quint

end PatternPermIndexCharacterizations

section PermFinIndexCharacterizations

private lemma containsPattern_lift_exists {n : ℕ} {ω : Perm (Fin n)} {π : PatternPerm}
    {P : Fin n → Prop} (hpos : ∀ hn : 0 < n, π ≤ PatternPerm.ofPerm hn ω ↔ ∃ i, P i) :
    ω.ContainsPattern π ↔ ∃ i, P i := by
  by_cases hn : 0 < n
  · rw [containsPattern_iff_le_ofPerm hn, hpos hn]
  · exact ⟨fun ⟨h, _⟩ ↦ absurd h hn, fun ⟨i, _⟩ ↦ absurd ((Nat.zero_le _).trans_lt i.isLt) hn⟩

theorem containsPattern_perm2134_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm2134 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω j < ω i ∧ ω i < ω k ∧ ω k < ω l :=
  containsPattern_lift_exists fun hn ↦ perm2134_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm2134_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm2134 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω j < ω i ∧ ω i < ω k ∧ ω k < ω l) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm2134_iff ω).not.trans not_exists_quad)

theorem containsPattern_perm1324_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm1324 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω i < ω k ∧ ω k < ω j ∧ ω j < ω l :=
  containsPattern_lift_exists fun hn ↦ perm1324_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm1324_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm1324 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω i < ω k ∧ ω k < ω j ∧ ω j < ω l) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm1324_iff ω).not.trans not_exists_quad)

theorem containsPattern_perm3124_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern PatternPerm.perm3124 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω j < ω k ∧ ω k < ω i ∧ ω i < ω l :=
  containsPattern_lift_exists fun hn ↦ perm3124_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm3124_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm3124 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω j < ω k ∧ ω k < ω i ∧ ω i < ω l) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm3124_iff ω).not.trans not_exists_quad)

theorem containsPattern_perm14253_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm14253 ↔
      ∃ i j k l m : Fin n, i < j ∧ j < k ∧ k < l ∧ l < m ∧
        ω i < ω k ∧ ω k < ω m ∧ ω m < ω j ∧ ω j < ω l :=
  containsPattern_lift_exists fun hn ↦ perm14253_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm14253_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm14253 ↔
      ∀ i j k l m : Fin n, i < j → j < k → k < l → l < m →
        ¬ (ω i < ω k ∧ ω k < ω m ∧ ω m < ω j ∧ ω j < ω l) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm14253_iff ω).not.trans not_exists_quint)

theorem containsPattern_perm21354_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm21354 ↔
      ∃ i j k l m : Fin n, i < j ∧ j < k ∧ k < l ∧ l < m ∧
        ω j < ω i ∧ ω i < ω k ∧ ω k < ω m ∧ ω m < ω l :=
  containsPattern_lift_exists fun hn ↦ perm21354_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm21354_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm21354 ↔
      ∀ i j k l m : Fin n, i < j → j < k → k < l → l < m →
        ¬ (ω j < ω i ∧ ω i < ω k ∧ ω k < ω m ∧ ω m < ω l) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm21354_iff ω).not.trans not_exists_quint)

theorem containsPattern_perm31452_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm31452 ↔
      ∃ i j k l m : Fin n, i < j ∧ j < k ∧ k < l ∧ l < m ∧
        ω j < ω m ∧ ω m < ω i ∧ ω i < ω k ∧ ω k < ω l :=
  containsPattern_lift_exists fun hn ↦ perm31452_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm31452_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm31452 ↔
      ∀ i j k l m : Fin n, i < j → j < k → k < l → l < m →
        ¬ (ω j < ω m ∧ ω m < ω i ∧ ω i < ω k ∧ ω k < ω l) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm31452_iff ω).not.trans not_exists_quint)

theorem containsPattern_perm31524_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm31524 ↔
      ∃ i j k l m : Fin n, i < j ∧ j < k ∧ k < l ∧ l < m ∧
        ω j < ω l ∧ ω l < ω i ∧ ω i < ω m ∧ ω m < ω k :=
  containsPattern_lift_exists fun hn ↦ perm31524_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm31524_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm31524 ↔
      ∀ i j k l m : Fin n, i < j → j < k → k < l → l < m →
        ¬ (ω j < ω l ∧ ω l < ω i ∧ ω i < ω m ∧ ω m < ω k) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm31524_iff ω).not.trans not_exists_quint)

theorem containsPattern_perm41523_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm41523 ↔
      ∃ i j k l m : Fin n, i < j ∧ j < k ∧ k < l ∧ l < m ∧
        ω j < ω l ∧ ω l < ω m ∧ ω m < ω i ∧ ω i < ω k :=
  containsPattern_lift_exists fun hn ↦ perm41523_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm41523_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm41523 ↔
      ∀ i j k l m : Fin n, i < j → j < k → k < l → l < m →
        ¬ (ω j < ω l ∧ ω l < ω m ∧ ω m < ω i ∧ ω i < ω k) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm41523_iff ω).not.trans not_exists_quint)

end PermFinIndexCharacterizations

section DirectSumAndContainment

/-- Direct-sum decomposition `1243 = 1 ⊕ 132`. -/
theorem perm1243_eq_directSum :
    PatternPerm.perm1243 = PatternPerm.perm1.directSum PatternPerm.perm132 := by decide

/-- Direct-sum decomposition `1324 = 1 ⊕ 213`. -/
theorem perm1324_eq_directSum :
    perm1324 = PatternPerm.perm1.directSum PatternPerm.perm213 := by decide

/-- Direct-sum decomposition `1423 = 1 ⊕ 312`. -/
theorem perm1423_eq_directSum :
    PatternPerm.perm1423 = PatternPerm.perm1.directSum PatternPerm.perm312 := by decide

/-- Direct-sum decomposition `14253 = 1 ⊕ 3142`. -/
theorem perm14253_eq_directSum :
    perm14253 = PatternPerm.perm1.directSum PatternPerm.perm3142 := by decide

/-- Direct-sum decomposition `21354 = 21 ⊕ 132`. -/
theorem perm21354_eq_directSum :
    perm21354 = PatternPerm.perm21.directSum PatternPerm.perm132 := by decide

/-- Direct-sum decomposition `2134 = 21 ⊕ 12`. -/
theorem perm2134_eq_directSum :
    perm2134 = PatternPerm.perm21.directSum PatternPerm.perm12 := by decide

/-- Direct-sum decomposition `2143 = 21 ⊕ 21`. -/
theorem perm2143_eq_directSum :
    PatternPerm.perm2143 = PatternPerm.perm21.directSum PatternPerm.perm21 := by decide

/-- Containment `312 ≤ 3124`. -/
theorem perm312_le_perm3124 : PatternPerm.perm312 ≤ PatternPerm.perm3124 := by decide

/-- Containment `312 ≤ 4123`. -/
theorem perm312_le_perm4123 : PatternPerm.perm312 ≤ PatternPerm.perm4123 := by decide

/-- Containment `132 ≤ 21354`. -/
theorem perm132_le_perm21354 : PatternPerm.perm132 ≤ perm21354 := by decide

/-- Containment `231 ≤ 31452`. -/
theorem perm231_le_perm31452 : PatternPerm.perm231 ≤ perm31452 := by decide

/-- Containment `231 ≤ 31524`. -/
theorem perm231_le_perm31524 : PatternPerm.perm231 ≤ perm31524 := by decide

/-- Containment `231 ≤ 41523`. -/
theorem perm231_le_perm41523 : PatternPerm.perm231 ≤ perm41523 := by decide

/-- Containment `132 ≤ 3142`. -/
theorem perm132_le_perm3142 : PatternPerm.perm132 ≤ PatternPerm.perm3142 := by decide

/-- Containment `213 ≤ 3142`. -/
theorem perm213_le_perm3142 : PatternPerm.perm213 ≤ PatternPerm.perm3142 := by decide

/-- Containment `312 ≤ 3142`. -/
theorem perm312_le_perm3142 : PatternPerm.perm312 ≤ PatternPerm.perm3142 := by decide

/-- Containment `231 ≤ 3142`. -/
theorem perm231_le_perm3142 : PatternPerm.perm231 ≤ PatternPerm.perm3142 := by decide

/-- Left cancellation for `PatternPerm.directSum`. -/
theorem directSum_cancel_left {σ τ₁ τ₂ : PatternPerm}
    (h : σ.directSum τ₁ = σ.directSum τ₂) : τ₁ = τ₂ := by
  have hsz : τ₁.size = τ₂.size := by
    have hs := congrArg PatternPerm.size h
    simp only [PatternPerm.size_directSum] at hs; omega
  refine PatternPerm.eq_of_size_eq hsz fun j ↦ ?_
  have hval := (PatternPerm.ext_iff.mp h).2 (Fin.natAdd σ.size j)
  have hcast : (Fin.natAdd σ.size j).cast (congrArg PatternPerm.size h) =
      Fin.natAdd σ.size (j.cast hsz) := Fin.ext rfl
  rw [hcast, PatternPerm.perm_directSum_natAdd, PatternPerm.perm_directSum_natAdd] at hval
  simp only [Fin.val_natAdd] at hval; omega

/-- Right cancellation for `PatternPerm.directSum`. -/
theorem directSum_cancel_right {σ₁ σ₂ τ : PatternPerm}
    (h : σ₁.directSum τ = σ₂.directSum τ) : σ₁ = σ₂ := by
  have hsz : σ₁.size = σ₂.size := by
    have hs := congrArg PatternPerm.size h
    simp only [PatternPerm.size_directSum] at hs; omega
  refine PatternPerm.eq_of_size_eq hsz fun i ↦ ?_
  have hval := (PatternPerm.ext_iff.mp h).2 (Fin.castAdd τ.size i)
  have hcast : (Fin.castAdd τ.size i).cast (congrArg PatternPerm.size h) =
      Fin.castAdd τ.size (i.cast hsz) := Fin.ext rfl
  rw [hcast, PatternPerm.perm_directSum_castAdd, PatternPerm.perm_directSum_castAdd] at hval
  exact hval

/-- The initial entry value of a direct sum `σ ⊕ τ` equals the initial entry value of `σ`. -/
theorem val_perm_directSum_zero (σ τ : PatternPerm) :
    ((σ.directSum τ).perm ⟨0, (σ.directSum τ).size_pos⟩).val =
      (σ.perm ⟨0, σ.size_pos⟩).val := by
  rw [PatternPerm.val_perm_directSum]
  exact dite_eq_left_of_eq_true (eq_true σ.size_pos)

/-- A pattern `π` is sum-indecomposable when no nonempty proper prefix of its positions has all
values strictly smaller than all values of the complementary suffix. -/
@[expose] def IsSumIndecomposable (π : PatternPerm) : Prop :=
  ∀ r : Fin π.size, 0 < r.val → ∃ a b : Fin π.size, a < r ∧ r ≤ b ∧ π.perm b < π.perm a

/-- Definitional unfolding of `IsSumIndecomposable`. -/
theorem isSumIndecomposable_def (π : PatternPerm) :
    IsSumIndecomposable π ↔
      ∀ r : Fin π.size, 0 < r.val → ∃ a b : Fin π.size, a < r ∧ r ≤ b ∧ π.perm b < π.perm a :=
  Iff.rfl

@[simp, grind =] theorem isSumIndecomposable_iff (π : PatternPerm) :
    IsSumIndecomposable π ↔
      ∀ r : Fin π.size, 0 < r.val → ∃ a b : Fin π.size, a < r ∧ r ≤ b ∧ π.perm b < π.perm a :=
  Iff.rfl

/-- Computable `DecidablePred` instance for `IsSumIndecomposable`. -/
instance instDecidablePredIsSumIndecomposable : DecidablePred IsSumIndecomposable :=
  fun _ ↦ Fintype.decidableForallFintype

/-- A sum-indecomposable pattern cannot decompose as a direct sum of two patterns. -/
theorem not_eq_directSum_of_isSumIndecomposable {π : PatternPerm}
    (h : IsSumIndecomposable π) (π₁ π₂ : PatternPerm) : π ≠ π₁.directSum π₂ := by
  rintro rfl
  have hr_lt : π₁.size < (π₁.directSum π₂).size := by
    simp only [PatternPerm.size_directSum]; have := π₂.size_pos; omega
  obtain ⟨a, b, har, hrb, hba⟩ := h ⟨π₁.size, hr_lt⟩ π₁.size_pos
  have ha' : a.val < π₁.size := har
  have hb' : ¬ b.val < π₁.size := by have : π₁.size ≤ b.val := hrb; omega
  rw [Fin.lt_def, PatternPerm.val_perm_directSum, PatternPerm.val_perm_directSum,
    dite_eq_right_of_eq_false (eq_false hb'), dite_eq_left_of_eq_true (eq_true ha')] at hba
  have hlt := (π₁.perm ⟨a.val, ha'⟩).isLt; omega

/-- Sum-indecomposability of `321`, `312`, `3142`, `4123`, `31452`, `31524`, and `41523`. -/
theorem isSumIndecomposable_paper_patterns :
    IsSumIndecomposable PatternPerm.perm321 ∧ IsSumIndecomposable PatternPerm.perm312 ∧
      IsSumIndecomposable PatternPerm.perm3142 ∧ IsSumIndecomposable PatternPerm.perm4123 ∧
      IsSumIndecomposable perm31452 ∧ IsSumIndecomposable perm31524 ∧
      IsSumIndecomposable perm41523 := by decide

end DirectSumAndContainment

end Papers.arxiv_2302_13767
