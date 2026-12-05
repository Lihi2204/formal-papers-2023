module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hartnick, Merlin Incerti-Medici,
   "Automorphisms of self-similar trees", arXiv:2312.03334, https://arxiv.org/abs/2312.03334.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Profinite.InverseLimit
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Basic
public import Papers.arxiv_2312_03334.AdmissiblePortraits
public import Papers.arxiv_2312_03334.SemidirectTower
public import Papers.arxiv_2312_03334.TreeAutTopology

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order

/-!
# Structure of the Automorphism Group of a Self-Similar Tree

Formalization under standard Lean axioms of Section 5.4 and Introduction Section 1.4 / Theorem B
of Tobias Hartnick and Merlin
Incerti-Medici, *Automorphisms of self-similar trees* (`arXiv:2312.03334`).

## Main declarations & source correspondence

* Sec. 1.4 & 5.4: `levelSectionPortrait`, `levelSection`,
  `admissiblePermOfAut_levelSection`, `levelSection_unique`, `levelPortraitRistHom_levelSection`,
  `levelSection_obj_append_singleton`, `levelSection_obj_append_cons_append`,
  `eq_levelSection_mul_retLevel`.
* Sec. 5.4 (`\eqref{PortraitWeirdAction}`, `\eqref{iotan}`):
  `ristLevelAction`, `admissiblePermOfAut_ristLevelAction_of_le`,
  `admissiblePermOfAut_ristLevelAction_of_gt`, `portraitOfAut_ristLevelAction`,
  `ristLevelSemidirectEquiv`.
* Sec. 1.4 & 5.4 (triangular actions, $\mathrm{Sym}^{\mathcal{A}}_{\le n}$,
  $\mathrm{Sym}(\mathcal{A})$): `symLevelAct`, `symLevelAct_compat`, `DiscreteLevelSym`,
  `SymLe`, `symTowerSeq`, `SymDFA`, `ristLevelToSymLe`, `ristQuotientMulEquivSymLe`,
  `autQuotientRistMulEquivSymLe`.
* Sec. 1.4 & 5.4 (`\label{Structure}`,
  Corollary, Remark): `ristQuotientSeq`, `autContinuousMulEquivRistQuotientLimit`,
  `autContinuousMulEquivSymDFA`, `symDFAToAdmissiblePortrait`, `symDFAEquivAdmissiblePortrait`,
  `autContinuousMulEquivSymDFAOfIso`, `ristLevelContinuousMulEquivSymTower`,
  `evalAdmissiblePortrait`, `admissiblePortraitMul`, `admissiblePortraitOfAut_mul`,
  `symDFAToAdmissiblePortrait_mul`.
* Non-vacuity witness: `witness_groupStructure_twoStateDFA`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_03334

universe u v

section

variable {Q : Type u} {Alph : Type v}

/-! ### Private auxiliary helpers -/

private theorem admissiblePerm_ext {A : PartialDFA Q Alph} {q : Q}
    {π₁ π₂ : AdmissiblePerm A q} (h : ∀ a : StateLabels A q, (π₁.1 a).1 = (π₂.1 a).1) :
    π₁ = π₂ :=
  Subtype.ext (Equiv.ext fun a ↦ Subtype.ext (h a))

/-- Canonical transport isomorphism `AdmissiblePerm A q₁ ≃* AdmissiblePerm A q₂` along `q₁ = q₂`.
-/
def admissiblePermCast {A : PartialDFA Q Alph} {q₁ q₂ : Q} (hq : q₁ = q₂) :
    AdmissiblePerm A q₁ ≃* AdmissiblePerm A q₂ := by
  subst hq; exact MulEquiv.refl _

@[simp]
theorem admissiblePermCast_refl {A : PartialDFA Q Alph} {q : Q} (π : AdmissiblePerm A q) :
    admissiblePermCast (rfl : q = q) π = π := by rfl

@[simp]
theorem admissiblePermCast_apply_val {A : PartialDFA Q Alph} {q₁ q₂ : Q} (hq : q₁ = q₂)
    (π : AdmissiblePerm A q₁) (a : StateLabels A q₂) :
    ((admissiblePermCast hq π).1 a).1 = (π.1 ⟨a.1, hq.symm ▸ a.2⟩).1 := by
  subst hq; rfl

private theorem admissiblePermCast_trans_apply_val {A : PartialDFA Q Alph} {q₁ q₂ q₃ : Q}
    (h₁ : q₁ = q₂) (h₂ : q₂ = q₃) (π : AdmissiblePerm A q₁) (a : StateLabels A q₃) :
    ((admissiblePermCast h₂ (admissiblePermCast h₁ π)).1 a).1 =
      (π.1 ⟨a.1, (h₁.trans h₂).symm ▸ a.2⟩).1 := by
  subst h₁ h₂; rfl

private theorem levelSym_apply_val_congr {A : PartialDFA Q Alph} {j : ℕ} (σ : LevelSym A j)
    {u w : LevelVertex A j} (huw : u = w) {a : Alph}
    (hu : (A.step (A.stateReached u.1.1 u.1.2) a).isSome)
    (hw : (A.step (A.stateReached w.1.1 w.1.2) a).isSome) :
    ((σ u).1 ⟨a, hu⟩).1 = ((σ w).1 ⟨a, hw⟩).1 := by
  subst huw; rfl

private theorem admissiblePermOfAut_eq_one_of_mem_ristLevel_lt {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) {n : ℕ} {g : RootedAut (PathLanguageTree A)}
    (hg : g ∈ ristLevel A n) {v : PathLanguageTree A} (hv : v.1.length < n) :
    admissiblePermOfAut hA g v = 1 :=
  admissiblePerm_ext fun a ↦ by
    rw [admissiblePermOfAut_apply_val hA g v a,
      portraitOfAut_of_mem_ristLevel_lt A hg hv ((outgoingLabelsEquivStateLabels A v).symm a)]
    rfl

private theorem obj_eq_self_of_admissiblePermOfAut_eq_one {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) {n : ℕ} {g : RootedAut (PathLanguageTree A)}
    (hg : ∀ v : PathLanguageTree A, v.1.length < n → admissiblePermOfAut hA g v = 1) :
    ∀ v : PathLanguageTree A, v.1.length ≤ n → g.obj v = v := by
  intro v hv
  induction hlen : v.1.length generalizing v with
  | zero =>
    have hv_eq : v = (PathLanguageTree A).root := Subtype.ext (List.length_eq_zero_iff.mp hlen)
    rw [hv_eq]; exact g.obj_root
  | succ k ih =>
    have hne : v.1 ≠ [] := fun hnil ↦ by simp [hnil] at hlen
    let uWord := v.1.dropLast; let a := v.1.getLast hne
    have hv_decomp : v.1 = uWord ++ [a] := (List.dropLast_append_getLast hne).symm
    let u : PathLanguageTree A := ⟨uWord, A.prefix_mem_language (hv_decomp ▸ v.2)⟩
    have hu_len : u.1.length = k := by simp [u, uWord, hlen]
    have hgu : g.obj u = u := ih u (by omega) hu_len
    let x : OutgoingLabels A u := ⟨a, hv_decomp ▸ v.2⟩
    have hport : (portraitOfAut A g).atVertex u x = a := by
      rw [← admissiblePermOfAut_apply_coe hA g u x, hg u (by omega)]; rfl
    have hstep := obj_append_singleton_eq A g u x
    rw [hgu, hport] at hstep
    rw [show v = ⟨u.1 ++ [x.1], x.2⟩ from Subtype.ext hv_decomp]
    exact Subtype.ext hstep

private theorem mem_ristLevel_of_admissiblePermOfAut_eq_one {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] {n : ℕ}
    {g : RootedAut (PathLanguageTree A)}
    (hg : ∀ v : PathLanguageTree A, v.1.length < n → admissiblePermOfAut hA g v = 1) :
    g ∈ ristLevel A n :=
  (mem_ristLevel_iff A n g).mpr (obj_eq_self_of_admissiblePermOfAut_eq_one hA hg)

private theorem continuous_of_isOpen_ker {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [DiscreteTopology H]
    (f : G →* H) (hker : IsOpen (f.ker : Set G)) : Continuous f := by
  rw [continuous_discrete_rng]
  intro y
  by_cases hy : ∃ g : G, f g = y
  · obtain ⟨g, rfl⟩ := hy
    have hpre : f ⁻¹' {f g} = (fun x ↦ g⁻¹ * x) ⁻¹' (f.ker : Set G) := by
      ext x
      rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_preimage, SetLike.mem_coe,
        MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, eq_comm]
    rw [hpre]
    exact hker.preimage (continuous_const.mul continuous_id)
  · have hpre : f ⁻¹' {y} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hy ⟨x, hx⟩
    rw [hpre]; exact isOpen_empty

/-! ### 1. Canonical section `levelSection` (Remark `\label{rem:action.of.Sym.on.tree}`) -/

/-- The admissible portrait assigning `τ v` at level-`n` vertices `v` and `1` everywhere else. -/
def levelSectionPortrait (A : PartialDFA Q Alph) (n : ℕ) (τ : LevelSym A n) :
    AdmissiblePortrait A :=
  fun v ↦ if h : v.1.length = n then τ ⟨v, h⟩ else 1

private noncomputable def levelSectionAut {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) (τ : LevelSym A n) : RootedAut (PathLanguageTree A) :=
  (portraitEquivAdmissible hA).symm (levelSectionPortrait A n τ)

private theorem admissiblePermOfAut_levelSectionAut {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (n : ℕ) (τ : LevelSym A n)
    (v : PathLanguageTree A) :
    admissiblePermOfAut hA (levelSectionAut hA n τ) v =
      if h : v.1.length = n then τ ⟨v, h⟩ else 1 := by
  have h := congrFun ((portraitEquivAdmissible hA).apply_symm_apply
    (levelSectionPortrait A n τ)) v
  rw [portraitEquivAdmissible_apply, admissiblePortraitOfAut_apply] at h
  exact h

private theorem levelSectionAut_mem_ristLevel {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (n : ℕ) (τ : LevelSym A n) :
    levelSectionAut hA n τ ∈ ristLevel A n :=
  mem_ristLevel_of_admissiblePermOfAut_eq_one hA fun v hv ↦ by
    rw [admissiblePermOfAut_levelSectionAut, dite_eq_right (Nat.ne_of_lt hv)]

/-- Remark `\label{rem:action.of.Sym.on.tree}`: the canonical splitting homomorphism
`h : Sym(n) →* Rist(n)` sending `τ` to the unique automorphism whose portrait is `τ` at level `n`
and `1` at all other levels. -/
noncomputable def levelSection {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) : LevelSym A n →* ristLevel A n where
  toFun τ := ⟨levelSectionAut hA n τ, levelSectionAut_mem_ristLevel hA n τ⟩
  map_one' := Subtype.ext <| admissiblePortraitOfAut_injective hA <| funext fun v ↦ by
    rw [admissiblePortraitOfAut_apply, admissiblePortraitOfAut_apply, Subgroup.coe_one,
      admissiblePermOfAut_one]
    change admissiblePermOfAut hA (levelSectionAut hA n 1) v = 1
    rw [admissiblePermOfAut_levelSectionAut]
    split_ifs <;> rfl
  map_mul' τ₁ τ₂ := Subtype.ext <| admissiblePortraitOfAut_injective hA <| funext fun v ↦ by
    rw [admissiblePortraitOfAut_apply, admissiblePortraitOfAut_apply, Subgroup.coe_mul]
    change admissiblePermOfAut hA (levelSectionAut hA n (τ₁ * τ₂)) v =
      admissiblePermOfAut hA (levelSectionAut hA n τ₁ * levelSectionAut hA n τ₂) v
    rw [admissiblePermOfAut_levelSectionAut]
    by_cases hlt : v.1.length < n
    · rw [dite_eq_right (Nat.ne_of_lt hlt)]
      exact (admissiblePermOfAut_eq_one_of_mem_ristLevel_lt hA
        (mul_mem (levelSectionAut_mem_ristLevel hA n τ₁)
          (levelSectionAut_mem_ristLevel hA n τ₂)) hlt).symm
    · by_cases heq : v.1.length = n
      · rw [dite_eq_left heq]
        have hmul := congrFun (levelPortrait_mul_of_mem_ristLevel hA n
          (levelSectionAut hA n τ₁) (levelSectionAut_mem_ristLevel hA n τ₂)) ⟨v, heq⟩
        simp only [levelPortrait_apply, Pi.mul_apply,
          admissiblePermOfAut_levelSectionAut, heq, ↓reduceDIte] at hmul
        exact hmul.symm
      · rw [dite_eq_right heq]
        refine (admissiblePerm_ext fun a ↦ ?_).symm
        rw [admissiblePermOfAut_mul_apply_val hA (levelSectionAut hA n τ₁)
          (levelSectionAut hA n τ₂) v a]
        have hlen2 : ((levelSectionAut hA n τ₂).obj v).1.length ≠ n := by
          rw [length_aut_obj]; exact heq
        rw [admissiblePermOfAut_levelSectionAut hA n τ₁ _, dite_eq_right hlen2,
          admissiblePermOfAut_levelSectionAut hA n τ₂ v, dite_eq_right heq]
        rfl

/-- Exact portrait formula for `levelSection hA n τ` (Remark `\label{rem:action.of.Sym.on.tree}`).
-/
theorem admissiblePermOfAut_levelSection {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) (τ : LevelSym A n) (v : PathLanguageTree A) :
    admissiblePermOfAut hA (levelSection hA n τ).1 v =
      if h : v.1.length = n then τ ⟨v, h⟩ else 1 :=
  admissiblePermOfAut_levelSectionAut hA n τ v

@[simp]
theorem admissiblePermOfAut_levelSection_eq {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (n : ℕ) (τ : LevelSym A n)
    (v : LevelVertex A n) :
    admissiblePermOfAut hA (levelSection hA n τ).1 v.1 = τ v := by
  rw [admissiblePermOfAut_levelSection, dite_eq_left v.2]

theorem admissiblePermOfAut_levelSection_ne {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (n : ℕ) (τ : LevelSym A n)
    {v : PathLanguageTree A} (hv : v.1.length ≠ n) :
    admissiblePermOfAut hA (levelSection hA n τ).1 v = 1 := by
  rw [admissiblePermOfAut_levelSection, dite_eq_right hv]

/-- Uniqueness of `levelSection hA n τ` from its admissible portrait
(Remark `\label{rem:action.of.Sym.on.tree}`). -/
theorem levelSection_unique {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) (τ : LevelSym A n) {g : RootedAut (PathLanguageTree A)}
    (hg : ∀ v : PathLanguageTree A,
      admissiblePermOfAut hA g v = if h : v.1.length = n then τ ⟨v, h⟩ else 1) :
    g = (levelSection hA n τ).1 :=
  admissiblePortraitOfAut_injective hA <| funext fun v ↦ by
    rw [admissiblePortraitOfAut_apply, admissiblePortraitOfAut_apply,
      admissiblePermOfAut_levelSection]
    exact hg v

/-- `levelSection hA n` is a right inverse section to `levelPortraitRistHom hA n`. -/
theorem levelPortraitRistHom_levelSection {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) (τ : LevelSym A n) :
    levelPortraitRistHom hA n (levelSection hA n τ) = τ :=
  funext fun v ↦ by
    rw [levelPortraitRistHom_apply, levelPortrait_apply, admissiblePermOfAut_levelSection_eq]

/-- `levelSection hA n` is injective. -/
theorem levelSection_injective {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) : Function.Injective (levelSection hA n) :=
  Function.LeftInverse.injective (levelPortraitRistHom_levelSection hA n)

/-- `levelSection hA n τ` fixes every vertex of depth `≤ n`. -/
theorem levelSection_obj_of_length_le {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) (τ : LevelSym A n) {v : PathLanguageTree A} (hv : v.1.length ≤ n) :
    (levelSection hA n τ).1.obj v = v :=
  eq_of_mem_ristLevel (levelSection hA n τ).2 hv

/-- Section 1.4 explicit action on $\mathcal{L}_{n+1}$: `h(τ)(u ++ [a]) = u ++ [τ u a]` for
`u ∈ LevelVertex A n` and `a ∈ Σ(u)`. -/
theorem levelSection_obj_append_singleton {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) (τ : LevelSym A n) (u : LevelVertex A n)
    (x : OutgoingLabels A u.1) :
    ((levelSection hA n τ).1.obj ⟨u.1.1 ++ [x.1], x.2⟩).1 =
      u.1.1 ++ [((τ u).1 (outgoingLabelsEquivStateLabels A u.1 x)).1] := by
  have hstep := obj_append_singleton_eq A (levelSection hA n τ).1 u.1 x
  rw [levelSection_obj_of_length_le hA n τ (le_of_eq u.2),
    ← admissiblePermOfAut_apply_coe hA, admissiblePermOfAut_levelSection_eq] at hstep
  exact hstep

/-- Section 1.4 explicit action on $\mathcal{L}_{n+k}$ (`k ≥ 1`): `h(τ)` acts only on the
`(n+1)`-th (0-indexed `n`-th) letter, sending `u ++ (a :: t)` to `u ++ (τ u a :: t)`. -/
theorem levelSection_obj_append_cons_append {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (n : ℕ) (τ : LevelSym A n)
    (u : LevelVertex A n) (x : OutgoingLabels A u.1) (t : List Alph)
    (ht : u.1.1 ++ x.1 :: t ∈ A.language) :
    ((levelSection hA n τ).1.obj ⟨u.1.1 ++ x.1 :: t, ht⟩).1 =
      u.1.1 ++ ((τ u).1 (outgoingLabelsEquivStateLabels A u.1 x)).1 :: t := by
  induction t using List.reverseRecOn with
  | nil => simpa using levelSection_obj_append_singleton hA n τ u x
  | append_singleton t b ih =>
    have hpre : u.1.1 ++ x.1 :: t ∈ A.language :=
      A.prefix_mem_language (u := u.1.1 ++ x.1 :: t) (w := [b])
        (by simpa [List.append_assoc] using ht)
    let w : PathLanguageTree A := ⟨u.1.1 ++ x.1 :: t, hpre⟩
    let y : OutgoingLabels A w := ⟨b, by simpa [w, List.append_assoc] using ht⟩
    have hstep := obj_append_singleton_eq A (levelSection hA n τ).1 w y
    have hport : (portraitOfAut A (levelSection hA n τ).1).atVertex w y = b := by
      rw [← admissiblePermOfAut_apply_coe hA,
        admissiblePermOfAut_levelSection_ne hA n τ (by simp [w, u.2])]
      rfl
    have heq : (⟨u.1.1 ++ x.1 :: (t ++ [b]), ht⟩ : PathLanguageTree A) = ⟨w.1 ++ [y.1], y.2⟩ :=
      Subtype.ext (by simp [w, y, List.append_assoc])
    rw [heq, hstep, ih hpre, hport]
    simp [List.append_assoc]

/-- Splitting identity in `Rist(n)` (proof of Proposition `\label{Semidirect1}`): every
`g ∈ Rist(n)` factors as `g = levelSection hA n (σ_n(g)) * ret_{n+1}(g)`. -/
theorem eq_levelSection_mul_retLevel {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) (g : ristLevel A n) :
    g.1 = (levelSection hA n (levelPortraitRistHom hA n g)).1 * (retLevel hA (n + 1) g.1).1 := by
  let s := levelSection hA n (levelPortraitRistHom hA n g)
  let r := retLevel hA (n + 1) g.1
  refine admissiblePortraitOfAut_injective hA (funext fun v ↦ ?_)
  rw [admissiblePortraitOfAut_apply, admissiblePortraitOfAut_apply]
  by_cases hlt : v.1.length < n
  · have hsr : s.1 * r.1 ∈ ristLevel A n :=
      mul_mem s.2 (ristLevel_antitone A (Nat.le_succ n) r.2)
    rw [admissiblePermOfAut_eq_one_of_mem_ristLevel_lt hA g.2 hlt,
      admissiblePermOfAut_eq_one_of_mem_ristLevel_lt hA hsr hlt]
  · by_cases heq : v.1.length = n
    · refine admissiblePerm_ext fun a ↦ ?_
      rw [admissiblePermOfAut_apply_val hA (s.1 * r.1) v a,
        portraitOfAut_mul_of_mem_ristLevel_lt A s.1 r.2 (by omega),
        ← admissiblePermOfAut_apply_val hA s.1 v a]
      have hs : admissiblePermOfAut hA s.1 v = admissiblePermOfAut hA g.1 v := by
        simpa [s, levelPortraitRistHom_apply, levelPortrait_apply] using
          admissiblePermOfAut_levelSection_eq hA n (levelPortraitRistHom hA n g) ⟨v, heq⟩
      rw [hs]
    · have hge : n + 1 ≤ v.1.length := by omega
      refine admissiblePerm_ext fun a ↦ ?_
      rw [admissiblePermOfAut_mul_apply_val hA s.1 r.1 v a,
        admissiblePermOfAut_levelSection_ne hA n _ (by rw [length_aut_obj]; omega)]
      have hrp := admissiblePermOfAut_retLevel hA (n + 1) g.1 v
      rw [ite_eq_left hge] at hrp
      change ((admissiblePermOfAut hA g.1 v).1 a).1 = ((admissiblePermOfAut hA r.1 v).1 a).1
      rw [hrp]

/-- Uniqueness of the splitting `g = h(τ) * r` with `r ∈ Rist(n + 1)`. -/
theorem retLevel_eq_of_eq_levelSection_mul {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) {g : ristLevel A n} {τ : LevelSym A n} {r : ristLevel A (n + 1)}
    (h : g.1 = (levelSection hA n τ).1 * r.1) :
    levelPortraitRistHom hA n g = τ ∧ retLevel hA (n + 1) g.1 = r := by
  have hσ : levelPortraitRistHom hA n g = τ := by
    have hr0 : levelPortrait hA n r.1 = 1 :=
      funext fun v ↦ by
        rw [levelPortrait_apply]
        exact admissiblePermOfAut_eq_one_of_mem_ristLevel_lt hA r.2
          (by rw [v.2]; exact Nat.lt_succ_self n)
    rw [levelPortraitRistHom_apply, h,
      levelPortrait_mul_of_mem_ristLevel hA n (levelSection hA n τ).1
        (ristLevel_antitone A (Nat.le_succ n) r.2), hr0, mul_one,
      ← levelPortraitRistHom_apply]
    exact levelPortraitRistHom_levelSection hA n τ
  refine ⟨hσ, Subtype.ext ?_⟩
  have hsp := eq_levelSection_mul_retLevel hA n g
  rw [hσ] at hsp
  exact mul_left_cancel (hsp.symm.trans h)

/-! ### 2. Conjugation action & Proposition `\label{Semidirect1}` -/

/-- The conjugation action `Sym(n) →* MulAut (Rist(n + 1))` defined by
`τ ↦ (g ↦ h(τ) * g * h(τ)⁻¹)` (Notation `\eqref{PortraitWeirdAction}`). -/
noncomputable def ristLevelAction {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) : LevelSym A n →* MulAut (ristLevel A (n + 1)) :=
  splitConjAction (ristLevel A (n + 1)) ((ristLevel A n).subtype.comp (levelSection hA n))

@[simp]
theorem ristLevelAction_apply_val {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) (τ : LevelSym A n) (g : ristLevel A (n + 1)) :
    (ristLevelAction hA n τ g).1 =
      (levelSection hA n τ).1 * g.1 * ((levelSection hA n τ).1)⁻¹ := by rfl

/-- Equation `\eqref{PortraitWeirdAction}` (`|v| ≤ n`): `τ · g` has trivial local permutation at
all vertices of depth `≤ n`. -/
theorem admissiblePermOfAut_ristLevelAction_of_le {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (n : ℕ) (τ : LevelSym A n)
    (g : ristLevel A (n + 1)) {v : PathLanguageTree A} (hv : v.1.length ≤ n) :
    admissiblePermOfAut hA (ristLevelAction hA n τ g).1 v = 1 :=
  admissiblePermOfAut_eq_one_of_mem_ristLevel_lt hA (ristLevelAction hA n τ g).2
    (Nat.lt_succ_of_le hv)

/-- Equation `\eqref{PortraitWeirdAction}` (`|v| ≥ n + 1`): the local permutation of `τ · g` at
`v` is the transported local permutation of `g` at `h(τ)⁻¹(v)`. -/
theorem admissiblePermOfAut_ristLevelAction_of_gt {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (n : ℕ) (τ : LevelSym A n)
    (g : ristLevel A (n + 1)) {v : PathLanguageTree A} (hv : n + 1 ≤ v.1.length) :
    admissiblePermOfAut hA (ristLevelAction hA n τ g).1 v =
      admissiblePermCast
        (stateReached_aut_eq_of_isGeometricallyMinimal hA ((levelSection hA n τ).1)⁻¹ v)
        (admissiblePermOfAut hA g.1 (((levelSection hA n τ).1)⁻¹.obj v)) := by
  let h := (levelSection hA n τ).1
  have hh_inv : h⁻¹ = (levelSection hA n τ⁻¹).1 := by rw [map_inv]; rfl
  refine admissiblePerm_ext fun a ↦ ?_
  rw [ristLevelAction_apply_val, mul_assoc, admissiblePermOfAut_mul_apply_val hA h (g.1 * h⁻¹) v a,
    admissiblePermOfAut_levelSection_ne hA n τ (by rw [length_aut_obj]; omega)]
  change ((admissiblePermOfAut hA (g.1 * h⁻¹) v).1 a).1 = _
  rw [admissiblePermOfAut_mul_apply_val hA g.1 h⁻¹ v a, hh_inv,
    admissiblePermOfAut_levelSection_ne hA n τ⁻¹ (by omega)]
  simp only [Subgroup.coe_one, Equiv.Perm.coe_one, id_eq, admissiblePermCast_apply_val]

/-- Value-level form of equation `\eqref{PortraitWeirdAction}` for `|v| ≥ n + 1`. -/
theorem admissiblePermOfAut_ristLevelAction_apply_val {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (n : ℕ) (τ : LevelSym A n)
    (g : ristLevel A (n + 1)) {v : PathLanguageTree A} (hv : n + 1 ≤ v.1.length)
    (a : StateLabels A (A.stateReached v.1 v.2)) :
    ((admissiblePermOfAut hA (ristLevelAction hA n τ g).1 v).1 a).1 =
      ((admissiblePermOfAut hA g.1 (((levelSection hA n τ).1)⁻¹.obj v)).1
        ⟨a.1, (stateReached_aut_eq_of_isGeometricallyMinimal hA
          ((levelSection hA n τ).1)⁻¹ v).symm ▸ a.2⟩).1 := by
  rw [admissiblePermOfAut_ristLevelAction_of_gt hA n τ g hv, admissiblePermCast_apply_val]

/-- Portrait-level form of equation `\eqref{PortraitWeirdAction}` for all vertices `v`. -/
theorem portraitOfAut_ristLevelAction {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) (τ : LevelSym A n) (g : ristLevel A (n + 1))
    (v : PathLanguageTree A) (x : OutgoingLabels A v) :
    (portraitOfAut A (ristLevelAction hA n τ g).1).atVertex v x =
      if n + 1 ≤ v.1.length then
        (portraitOfAut A g.1).atVertex (((levelSection hA n τ).1)⁻¹.obj v)
          ((outgoingLabelsEquivStateLabels A (((levelSection hA n τ).1)⁻¹.obj v)).symm
            ⟨x.1, (stateReached_aut_eq_of_isGeometricallyMinimal hA
              ((levelSection hA n τ).1)⁻¹ v).symm ▸
                (outgoingLabelsEquivStateLabels A v x).2⟩)
      else x.1 := by
  split_ifs with hv
  · rw [← admissiblePermOfAut_apply_coe hA,
      admissiblePermOfAut_ristLevelAction_apply_val hA n τ g hv]
    exact admissiblePermOfAut_apply_val hA g.1 (((levelSection hA n τ).1)⁻¹.obj v) _
  · exact portraitOfAut_of_mem_ristLevel_lt A (ristLevelAction hA n τ g).2
      (Nat.lt_of_not_le hv) x

/-- Canonical identification of `Rist(n + 1)` as a subgroup of `Rist(n)` with `ristLevel A (n + 1)`.
-/
def ristLevelSubgroupOfEquiv (A : PartialDFA Q Alph) (n : ℕ) :
    ((ristLevel A (n + 1)).subgroupOf (ristLevel A n)) ≃* ristLevel A (n + 1) where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, ristLevel_antitone A (Nat.le_succ n) x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Proposition `\label{Semidirect1}` (`\eqref{iotan}`): canonical split semidirect product
isomorphism `ι_n : Rist(n) ≃* Sym(n) ⋉ Rist(n + 1)` sending `g ↦ (σ_n(g), ret_{n+1}(g))`. -/
noncomputable def ristLevelSemidirectEquiv {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) :
    ristLevel A n ≃*
      LeftSemidirect (LevelSym A n) (ristLevel A (n + 1)) (ristLevelAction hA n) := by
  let N := (ristLevel A (n + 1)).subgroupOf (ristLevel A n)
  let r : ristLevel A n → N := fun g ↦
    ⟨⟨(retLevel hA (n + 1) g.1).1,
        ristLevel_antitone A (Nat.le_succ n) (retLevel hA (n + 1) g.1).2⟩,
      (retLevel hA (n + 1) g.1).2⟩
  let e₁ := SplitExtensionMulEquiv N (levelPortraitRistHom hA n) (levelSection hA n) r
    (levelPortraitRistHom_levelSection hA n)
    (fun x ↦ Subtype.ext (Subtype.ext <| by
      change (retLevel hA (n + 1) x.1.1).1 = x.1.1
      exact congrArg Subtype.val (retLevel_of_mem_ristLevel hA (n + 1) ⟨x.1.1, x.2⟩)))
    (fun g ↦ Subtype.ext (eq_levelSection_mul_retLevel hA n g))
  let e₂ : LeftSemidirect (LevelSym A n) N (splitConjAction N (levelSection hA n)) ≃*
      LeftSemidirect (LevelSym A n) (ristLevel A (n + 1)) (ristLevelAction hA n) :=
    { toFun := LeftSemidirect.map (MonoidHom.id _) (ristLevelSubgroupOfEquiv A n).toMonoidHom
        (fun _ _ ↦ rfl)
      invFun := LeftSemidirect.map (MonoidHom.id _)
        (ristLevelSubgroupOfEquiv A n).symm.toMonoidHom (fun _ _ ↦ rfl)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := (LeftSemidirect.map (MonoidHom.id _)
        (ristLevelSubgroupOfEquiv A n).toMonoidHom (fun _ _ ↦ rfl)).map_mul }
  exact e₁.trans e₂

@[simp]
theorem ristLevelSemidirectEquiv_apply_fst {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) (g : ristLevel A n) :
    (ristLevelSemidirectEquiv hA n g).fst = levelPortraitRistHom hA n g := by rfl

@[simp]
theorem ristLevelSemidirectEquiv_apply_snd {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) (g : ristLevel A n) :
    (ristLevelSemidirectEquiv hA n g).snd = retLevel hA (n + 1) g.1 := by rfl

@[simp]
theorem ristLevelSemidirectEquiv_symm_apply_val {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (n : ℕ)
    (x : LeftSemidirect (LevelSym A n) (ristLevel A (n + 1)) (ristLevelAction hA n)) :
    ((ristLevelSemidirectEquiv hA n).symm x).1 = (levelSection hA n x.fst).1 * x.snd.1 := by rfl

/-! ### 3. Triangular level actions, iterated semidirect products, and `Sym(A)` -/

private noncomputable def levelSectionVertexPerm {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (i j : ℕ) (τ : LevelSym A i) :
    Equiv.Perm (LevelVertex A j) where
  toFun v := ⟨(levelSection hA i τ).1.obj v.1, (length_aut_obj A _ v.1).trans v.2⟩
  invFun v := ⟨((levelSection hA i τ).1)⁻¹.obj v.1, (length_aut_obj A _ v.1).trans v.2⟩
  left_inv v := Subtype.ext ((levelSection hA i τ).1.symm_apply_apply v.1)
  right_inv v := Subtype.ext ((levelSection hA i τ).1.apply_symm_apply v.1)

/-- The triangular automorphism action `Sym(i) →* MulAut (Sym(j))` (`i < j`) induced by the action
of `h(τ)` on level-`j` vertices (Section 1.4 & Notation `\eqref{PortraitWeirdAction}`). -/
noncomputable def symLevelAct {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (i j : ℕ) (_hij : i < j) : LevelSym A i →* MulAut (LevelSym A j) where
  toFun τ :=
    { toFun := fun σ v ↦
        admissiblePermCast
          (stateReached_aut_eq_of_isGeometricallyMinimal hA ((levelSection hA i τ).1)⁻¹ v.1)
          (σ ((levelSectionVertexPerm hA i j τ).symm v))
      invFun := fun σ v ↦
        admissiblePermCast
          (stateReached_aut_eq_of_isGeometricallyMinimal hA (levelSection hA i τ).1 v.1)
          (σ (levelSectionVertexPerm hA i j τ v))
      left_inv := fun σ ↦ funext fun v ↦ admissiblePerm_ext fun a ↦
        (admissiblePermCast_trans_apply_val _ _ _ a).trans
          (levelSym_apply_val_congr σ ((levelSectionVertexPerm hA i j τ).symm_apply_apply v) _ _)
      right_inv := fun σ ↦ funext fun v ↦ admissiblePerm_ext fun a ↦
        (admissiblePermCast_trans_apply_val _ _ _ a).trans
          (levelSym_apply_val_congr σ ((levelSectionVertexPerm hA i j τ).apply_symm_apply v) _ _)
      map_mul' := fun _ _ ↦ funext fun _ ↦ map_mul (admissiblePermCast _) _ _ }
  map_one' := MulEquiv.ext fun σ ↦ funext fun v ↦ admissiblePerm_ext fun a ↦ by
    have hv : (levelSectionVertexPerm hA i j 1).symm v = v := by
      apply Subtype.ext; change ((levelSection hA i 1).1)⁻¹.obj v.1 = v.1
      rw [map_one]; rfl
    exact (admissiblePermCast_apply_val _ _ a).trans (levelSym_apply_val_congr σ hv _ _)
  map_mul' τ₁ τ₂ := MulEquiv.ext fun σ ↦ funext fun v ↦ admissiblePerm_ext fun a ↦ by
    have hv : (levelSectionVertexPerm hA i j (τ₁ * τ₂)).symm v =
        (levelSectionVertexPerm hA i j τ₂).symm ((levelSectionVertexPerm hA i j τ₁).symm v) := by
      apply Subtype.ext
      change ((levelSection hA i (τ₁ * τ₂)).1)⁻¹.obj v.1 =
        ((levelSection hA i τ₂).1)⁻¹.obj (((levelSection hA i τ₁).1)⁻¹.obj v.1)
      simp only [map_mul, Subgroup.coe_mul, mul_inv_rev]; rfl
    exact (admissiblePermCast_apply_val _ _ a).trans
      ((levelSym_apply_val_congr σ hv _ _).trans
        (admissiblePermCast_trans_apply_val _ _ _ a).symm)

/-- Value-level evaluation of `symLevelAct hA i j hij τ σ` at a level-`j` vertex `v`. -/
theorem symLevelAct_apply_val {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] {i j : ℕ} (hij : i < j) (τ : LevelSym A i) (σ : LevelSym A j)
    (v : LevelVertex A j) (a : StateLabels A (A.stateReached v.1.1 v.1.2)) :
    ((symLevelAct hA i j hij τ σ v).1 a).1 =
      ((σ ⟨((levelSection hA i τ).1)⁻¹.obj v.1, (length_aut_obj A _ v.1).trans v.2⟩).1
        ⟨a.1, (stateReached_aut_eq_of_isGeometricallyMinimal hA
          ((levelSection hA i τ).1)⁻¹ v.1).symm ▸ a.2⟩).1 := by
  exact admissiblePermCast_apply_val _ _ a

/-- Compatibility of `symLevelAct` with conjugation by `levelSection hA i` on `Rist(i + 1)`:
for `i < j`, `σ_j(h_i(τ) g h_i(τ)⁻¹) = symLevelAct hA i j hij τ (σ_j(g))`. -/
theorem levelPortrait_conj_levelSection {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] {i j : ℕ} (hij : i < j) (τ : LevelSym A i) (g : ristLevel A (i + 1)) :
    levelPortrait hA j ((levelSection hA i τ).1 * g.1 * ((levelSection hA i τ).1)⁻¹) =
      symLevelAct hA i j hij τ (levelPortrait hA j g.1) :=
  funext fun v ↦ admissiblePerm_ext fun a ↦ by
    rw [levelPortrait_apply, ← ristLevelAction_apply_val hA i τ g,
      symLevelAct_apply_val hA hij τ _ v a]
    simpa only [levelPortrait_apply] using
      admissiblePermOfAut_ristLevelAction_apply_val hA i τ g (by rw [v.2]; exact hij) a

/-- Conjugating `levelSection hA j b` by `levelSection hA i a` (`i < j`) yields
`levelSection hA j (symLevelAct hA i j hij a b)`. -/
theorem conj_levelSection_eq_levelSection_symLevelAct {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] {i j : ℕ} (hij : i < j)
    (a : LevelSym A i) (b : LevelSym A j) :
    (levelSection hA i a).1 * (levelSection hA j b).1 * ((levelSection hA i a).1)⁻¹ =
      (levelSection hA j (symLevelAct hA i j hij a b)).1 := by
  let hb : ristLevel A (i + 1) :=
    ⟨(levelSection hA j b).1, ristLevel_antitone A hij (levelSection hA j b).2⟩
  refine levelSection_unique hA j (symLevelAct hA i j hij a b) fun v ↦ ?_
  change admissiblePermOfAut hA (ristLevelAction hA i a hb).1 v = _
  by_cases hle : v.1.length ≤ i
  · rw [admissiblePermOfAut_ristLevelAction_of_le hA i a hb hle, dite_eq_right (by omega)]
  · rw [admissiblePermOfAut_ristLevelAction_of_gt hA i a hb (by omega)]
    by_cases hv : v.1.length = j
    · rw [dite_eq_left hv]
      refine admissiblePerm_ext fun x ↦ ?_
      rw [admissiblePermCast_apply_val, symLevelAct_apply_val hA hij a b ⟨v, hv⟩ x]
      have h1 := admissiblePermOfAut_levelSection_eq hA j b
        ⟨((levelSection hA i a).1)⁻¹.obj v, (length_aut_obj A _ v).trans hv⟩
      change ((admissiblePermOfAut hA (levelSection hA j b).1 _).1 _).1 = _
      rw [h1]
    · rw [dite_eq_right hv]
      change admissiblePermCast _ (admissiblePermOfAut hA (levelSection hA j b).1 _) = 1
      rw [admissiblePermOfAut_levelSection_ne hA j b (by rw [length_aut_obj]; exact hv), map_one]

/-- Cocycle compatibility `ActionCompat` for the triangular level action `symLevelAct hA`. -/
theorem symLevelAct_compat {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] : ActionCompat (LevelSym A) (symLevelAct hA) := by
  intro i j k hij hjk a b c; funext v; refine admissiblePerm_ext fun x ↦ ?_
  have hl := (symLevelAct_apply_val hA (hij.trans hjk) a _ v x).trans
    (symLevelAct_apply_val hA hjk b c _ _)
  have hr := (symLevelAct_apply_val hA hjk (symLevelAct hA i j hij a b) _ v x).trans
    (symLevelAct_apply_val hA (hij.trans hjk) a c _ _)
  have hinv : ((levelSection hA i a).1)⁻¹ *
      ((levelSection hA j (symLevelAct hA i j hij a b)).1)⁻¹ =
      ((levelSection hA j b).1)⁻¹ * ((levelSection hA i a).1)⁻¹ := by
    rw [← conj_levelSection_eq_levelSection_symLevelAct hA hij a b]; simp [mul_inv_rev, mul_assoc]
  have hv_eq : (⟨((levelSection hA j b).1)⁻¹.obj (((levelSection hA i a).1)⁻¹.obj v.1),
      (length_aut_obj A _ _).trans ((length_aut_obj A _ _).trans v.2)⟩ : LevelVertex A k) =
      ⟨((levelSection hA i a).1)⁻¹.obj
        (((levelSection hA j (symLevelAct hA i j hij a b)).1)⁻¹.obj v.1),
      (length_aut_obj A _ _).trans ((length_aut_obj A _ _).trans v.2)⟩ := by
    apply Subtype.ext
    change (((levelSection hA j b).1)⁻¹ * ((levelSection hA i a).1)⁻¹).obj v.1 =
      (((levelSection hA i a).1)⁻¹ *
        ((levelSection hA j (symLevelAct hA i j hij a b)).1)⁻¹).obj v.1
    rw [hinv]
  exact hl.trans ((levelSym_apply_val_congr c hv_eq _ _).trans hr.symm)

/-- Paper-local discrete topological group wrapper around `LevelSym A n`. -/
@[ext]
structure DiscreteLevelSym (A : PartialDFA Q Alph) (n : ℕ) : Type v where
  /-- The underlying level-`n` admissible permutation tuple. -/
  val : LevelSym A n

namespace DiscreteLevelSym

instance instGroup (A : PartialDFA Q Alph) (n : ℕ) : Group (DiscreteLevelSym A n) where
  one := ⟨1⟩; mul x y := ⟨x.val * y.val⟩; inv x := ⟨x.val⁻¹⟩
  mul_assoc _ _ _ := DiscreteLevelSym.ext (mul_assoc _ _ _)
  one_mul _ := DiscreteLevelSym.ext (one_mul _)
  mul_one _ := DiscreteLevelSym.ext (mul_one _)
  inv_mul_cancel _ := DiscreteLevelSym.ext (inv_mul_cancel _)

@[simp] lemma one_val (A : PartialDFA Q Alph) (n : ℕ) : (1 : DiscreteLevelSym A n).val = 1 := rfl
@[simp] lemma mul_val (A : PartialDFA Q Alph) (n : ℕ) (x y : DiscreteLevelSym A n) :
    (x * y).val = x.val * y.val := rfl
@[simp] lemma inv_val (A : PartialDFA Q Alph) (n : ℕ) (x : DiscreteLevelSym A n) :
    x⁻¹.val = x.val⁻¹ := rfl

/-- Canonical group isomorphism `DiscreteLevelSym A n ≃* LevelSym A n`. -/
def mulEquiv (A : PartialDFA Q Alph) (n : ℕ) : DiscreteLevelSym A n ≃* LevelSym A n :=
  { toFun := val, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_mul' := fun _ _ ↦ rfl }

@[simp] lemma mulEquiv_apply (A : PartialDFA Q Alph) (n : ℕ) (x : DiscreteLevelSym A n) :
    mulEquiv A n x = x.val := by rfl
@[simp] lemma mulEquiv_symm_apply (A : PartialDFA Q Alph) (n : ℕ) (τ : LevelSym A n) :
    (mulEquiv A n).symm τ = ⟨τ⟩ := by rfl

instance instTopologicalSpace (A : PartialDFA Q Alph) (n : ℕ) :
    TopologicalSpace (DiscreteLevelSym A n) := ⊥
instance instDiscreteTopology (A : PartialDFA Q Alph) (n : ℕ) :
    DiscreteTopology (DiscreteLevelSym A n) := ⟨rfl⟩
instance instIsTopologicalGroup (A : PartialDFA Q Alph) (n : ℕ) :
    IsTopologicalGroup (DiscreteLevelSym A n) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology
instance instFinite (A : PartialDFA Q Alph) [Finite Alph] (n : ℕ) :
    Finite (DiscreteLevelSym A n) := by
  have : ∀ q : Q, Finite (StateLabels A q) := fun _ ↦ Subtype.finite
  have : ∀ q : Q, Finite (AdmissiblePerm A q) := fun _ ↦ Subtype.finite
  exact Finite.of_equiv (LevelSym A n) (mulEquiv A n).toEquiv.symm

end DiscreteLevelSym

/-- The triangular action `symLevelAct` transported to `DiscreteLevelSym`. -/
noncomputable def discreteSymLevelAct {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (i j : ℕ) (hij : i < j) :
    DiscreteLevelSym A i →* MulAut (DiscreteLevelSym A j) where
  toFun τ :=
    ((DiscreteLevelSym.mulEquiv A j).trans (symLevelAct hA i j hij τ.val)).trans
      (DiscreteLevelSym.mulEquiv A j).symm
  map_one' := MulEquiv.ext fun x ↦ DiscreteLevelSym.ext <| by
    change symLevelAct hA i j hij 1 x.val = x.val; simp
  map_mul' τ₁ τ₂ := MulEquiv.ext fun x ↦ DiscreteLevelSym.ext <| by
    change symLevelAct hA i j hij (τ₁.val * τ₂.val) x.val =
      symLevelAct hA i j hij τ₁.val (symLevelAct hA i j hij τ₂.val x.val)
    simp

@[simp]
theorem discreteSymLevelAct_apply_val {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] {i j : ℕ} (hij : i < j) (τ : DiscreteLevelSym A i)
    (σ : DiscreteLevelSym A j) :
    (discreteSymLevelAct hA i j hij τ σ).val = symLevelAct hA i j hij τ.val σ.val := by rfl

/-- Cocycle compatibility `ActionCompat` for `discreteSymLevelAct hA`. -/
theorem discreteSymLevelAct_compat {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] : ActionCompat (DiscreteLevelSym A) (discreteSymLevelAct hA) :=
  fun i j k hij hjk a b c ↦
    DiscreteLevelSym.ext (symLevelAct_compat hA i j k hij hjk a.val b.val c.val)

/-- The right-nested iterated semidirect product
`Sym(m) ⋉ (Sym(m + 1) ⋉ ... ⋉ Sym(m + k))` (`SymLe A hA 0 n` is `Sym^{\mathcal{A}}_{\le n}`). -/
abbrev SymLe (A : PartialDFA Q Alph) (hA : IsGeometricallyMinimal A) [Finite Alph]
    (m k : ℕ) : Type v :=
  IteratedSemidirect (DiscreteLevelSym A) (discreteSymLevelAct hA)
    (discreteSymLevelAct_compat hA) m k

instance instIsTopologicalGroupLeftSemidirectOfDiscrete {G N : Type*} [Group G] [Group N]
    {φ : G →* MulAut N} [TopologicalSpace G] [TopologicalSpace N]
    [DiscreteTopology G] [DiscreteTopology N] : IsTopologicalGroup (LeftSemidirect G N φ) :=
  { continuous_mul := continuous_of_discreteTopology
    continuous_inv := continuous_of_discreteTopology }

instance instIsTopologicalGroupSymLe (A : PartialDFA Q Alph) (hA : IsGeometricallyMinimal A)
    [Finite Alph] (m : ℕ) : ∀ k : ℕ, IsTopologicalGroup (SymLe A hA m k)
  | 0 => DiscreteLevelSym.instIsTopologicalGroup A m
  | k + 1 =>
    have : IsTopologicalGroup (SymLe A hA (m + 1) k) := instIsTopologicalGroupSymLe A hA (m + 1) k
    instIsTopologicalGroupLeftSemidirectOfDiscrete

/-- The sequential inverse group tower `(Sym(m) ⋉ ... ⋉ Sym(m + k))_{k ∈ ℕ}`. -/
noncomputable abbrev symTowerSeq {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (m : ℕ) : ProfiniteGrp.InverseGroupSeq.{v} :=
  towerSeq (DiscreteLevelSym A) (discreteSymLevelAct hA) (discreteSymLevelAct_compat hA) m

/-- Section 1.4 & 5.4: the symmetric group `Sym(A) := lim← Sym^{\mathcal{A}}_{\le n}`. -/
abbrev SymDFA {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A) [Finite Alph] : Type v :=
  (symTowerSeq hA 0).Limit

/-- Extract the `(m + r)`-th level factor (`r ≤ k`) from an element of `SymLe A hA m k`. -/
noncomputable def symLeCoord {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] : ∀ (m k r : ℕ), r ≤ k → SymLe A hA m k → DiscreteLevelSym A (m + r)
  | _, 0, 0, _, x => x
  | _, _ + 1, 0, _, x => x.fst
  | m, k + 1, r + 1, hr, x =>
    (by omega : (m + 1) + r = m + (r + 1)) ▸
      symLeCoord hA (m + 1) k r (Nat.le_of_succ_le_succ hr) x.snd

theorem symLeCoord_bond {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] : ∀ (m k r : ℕ) (hr : r ≤ k) (x : SymLe A hA m (k + 1)),
      symLeCoord hA m k r hr (bond _ _ _ m k x) =
        symLeCoord hA m (k + 1) r (Nat.le_succ_of_le hr) x
  | _, 0, 0, _, _ => rfl
  | _, _ + 1, 0, _, _ => rfl
  | m, k + 1, r + 1, hr, x => by
    change (by omega : (m + 1) + r = m + (r + 1)) ▸
      symLeCoord hA (m + 1) k r (Nat.le_of_succ_le_succ hr) (bond _ _ _ (m + 1) k x.snd) = _
    rw [symLeCoord_bond hA (m + 1) k r (Nat.le_of_succ_le_succ hr) x.snd]; rfl

/-- Two elements of `SymLe A hA m k` are equal if all of their level coordinates agree. -/
theorem symLe_ext_coord {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A) [Finite Alph] :
    ∀ (m k : ℕ) {x y : SymLe A hA m k},
      (∀ r (hr : r ≤ k), symLeCoord hA m k r hr x = symLeCoord hA m k r hr y) → x = y
  | _, 0, _, _, h => h 0 le_rfl
  | m, k + 1, _, _, h => LeftSemidirect.ext (h 0 (Nat.zero_le _)) <|
    symLe_ext_coord hA (m + 1) k fun r hr ↦ by
      have hcast : ∀ {a b : ℕ} (hab : a = b) (u v : DiscreteLevelSym A a),
          (hab ▸ u : DiscreteLevelSym A b) = hab ▸ v → u = v := fun hab _ _ huv ↦ by
        subst hab; exact huv
      exact hcast (by omega : (m + 1) + r = m + (r + 1)) _ _ (h (r + 1) (Nat.succ_le_succ hr))

/-! ### 4. Quotient homomorphisms `Rist(m) →* SymLe m k` and finite quotients -/

private structure RistToSymBundle {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (k : ℕ) where
  hom : ∀ m : ℕ, ristLevel A m →* SymLe A hA m k
  equivar : ∀ (i m : ℕ) (him : i < m) (τ : DiscreteLevelSym A i) (g : ristLevel A m),
    hom m ⟨(levelSection hA i τ.val).1 * g.1 * ((levelSection hA i τ.val).1)⁻¹,
        Subgroup.Normal.conj_mem g.1 g.2 _⟩ =
      levelAct (DiscreteLevelSym A) (discreteSymLevelAct hA)
        (discreteSymLevelAct_compat hA) i m k him τ (hom m g)

private theorem retLevel_conj_levelSection {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] {i m : ℕ} (him : i < m) (τ : LevelSym A i) (g : ristLevel A m) :
    retLevel hA (m + 1) ((levelSection hA i τ).1 * g.1 * ((levelSection hA i τ).1)⁻¹) =
      ⟨(levelSection hA i τ).1 * (retLevel hA (m + 1) g.1).1 * ((levelSection hA i τ).1)⁻¹,
        Subgroup.Normal.conj_mem _ (retLevel hA (m + 1) g.1).2 _⟩ := by
  let h := (levelSection hA i τ).1
  let g' : ristLevel A m := ⟨h * g.1 * h⁻¹, Subgroup.Normal.conj_mem g.1 g.2 h⟩
  let r' : ristLevel A (m + 1) :=
    ⟨h * (retLevel hA (m + 1) g.1).1 * h⁻¹,
      Subgroup.Normal.conj_mem _ (retLevel hA (m + 1) g.1).2 h⟩
  have hsplit : g'.1 =
      (levelSection hA m (symLevelAct hA i m him τ (levelPortraitRistHom hA m g))).1 * r'.1 := by
    rw [← conj_levelSection_eq_levelSection_symLevelAct hA him τ (levelPortraitRistHom hA m g)]
    calc h * g.1 * h⁻¹
        = h * ((levelSection hA m (levelPortraitRistHom hA m g)).1 *
            (retLevel hA (m + 1) g.1).1) * h⁻¹ := by rw [← eq_levelSection_mul_retLevel hA m g]
      _ = (h * (levelSection hA m (levelPortraitRistHom hA m g)).1 * h⁻¹) *
            (h * (retLevel hA (m + 1) g.1).1 * h⁻¹) := by simp [mul_assoc]
  exact (retLevel_eq_of_eq_levelSection_mul hA m hsplit).2

private noncomputable def buildRistToSymBundle {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] : ∀ k : ℕ, RistToSymBundle hA k
  | 0 =>
    { hom := fun m ↦ (DiscreteLevelSym.mulEquiv A m).symm.toMonoidHom.comp
        (levelPortraitRistHom hA m)
      equivar := fun i m him τ g ↦ DiscreteLevelSym.ext <| by
        change levelPortraitRistHom hA m ⟨_, _⟩ = symLevelAct hA i m him τ.val
          (levelPortraitRistHom hA m g)
        rw [levelPortraitRistHom_apply, levelPortraitRistHom_apply]
        exact levelPortrait_conj_levelSection hA him τ.val ⟨g.1, ristLevel_antitone A him g.2⟩ }
  | k + 1 =>
    let B := buildRistToSymBundle hA k
    { hom := fun m ↦
        (LeftSemidirect.map (DiscreteLevelSym.mulEquiv A m).symm.toMonoidHom (B.hom (m + 1))
          (fun τ r ↦ B.equivar m (m + 1) (Nat.lt_succ_self m) ⟨τ⟩ r)).comp
          (ristLevelSemidirectEquiv hA m).toMonoidHom
      equivar := fun i m him τ g ↦ by
        refine LeftSemidirect.ext ?_ ?_
        · refine DiscreteLevelSym.ext ?_
          change levelPortraitRistHom hA m ⟨_, _⟩ = symLevelAct hA i m him τ.val
            (levelPortraitRistHom hA m g)
          rw [levelPortraitRistHom_apply, levelPortraitRistHom_apply]
          exact levelPortrait_conj_levelSection hA him τ.val ⟨g.1, ristLevel_antitone A him g.2⟩
        · change B.hom (m + 1)
            (retLevel hA (m + 1)
              ((levelSection hA i τ.val).1 * g.1 * ((levelSection hA i τ.val).1)⁻¹)) = _
          rw [retLevel_conj_levelSection hA him τ.val g]
          exact B.equivar i (m + 1) (him.trans (Nat.lt_succ_self m)) τ
            (retLevel hA (m + 1) g.1) }

/-- Canonical surjective homomorphism `Rist(m) →* SymLe A hA m k`. -/
noncomputable def ristLevelToSymLe {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (m k : ℕ) : ristLevel A m →* SymLe A hA m k :=
  (buildRistToSymBundle hA k).hom m

@[simp]
theorem ristLevelToSymLe_zero_val {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (m : ℕ) (g : ristLevel A m) :
    (ristLevelToSymLe hA m 0 g).val = levelPortraitRistHom hA m g := by rfl

@[simp]
theorem ristLevelToSymLe_succ_fst {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (m k : ℕ) (g : ristLevel A m) :
    (ristLevelToSymLe hA m (k + 1) g).fst = ⟨levelPortraitRistHom hA m g⟩ := by rfl

@[simp]
theorem ristLevelToSymLe_succ_snd {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (m k : ℕ) (g : ristLevel A m) :
    (ristLevelToSymLe hA m (k + 1) g).snd =
      ristLevelToSymLe hA (m + 1) k (retLevel hA (m + 1) g.1) := by rfl

/-- `ristLevelToSymLe hA m k` is surjective for all `m, k : ℕ`. -/
theorem ristLevelToSymLe_surjective {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] : ∀ (m k : ℕ), Function.Surjective (ristLevelToSymLe hA m k)
  | m, 0 =>
    (DiscreteLevelSym.mulEquiv A m).symm.surjective.comp (levelPortraitRistHom_surjective hA m)
  | m, k + 1 => by
    have hmap := LeftSemidirect.surjective_map
      (φ₁ := ristLevelAction hA m)
      (φ₂ := windowAct (DiscreteLevelSym A) (discreteSymLevelAct hA)
        (discreteSymLevelAct_compat hA) m k)
      (fg := (DiscreteLevelSym.mulEquiv A m).symm.toMonoidHom)
      (fn := ristLevelToSymLe hA (m + 1) k)
      (fun τ r ↦ (buildRistToSymBundle hA k).equivar m (m + 1) (Nat.lt_succ_self m) ⟨τ⟩ r)
      (DiscreteLevelSym.mulEquiv A m).symm.surjective
      (ristLevelToSymLe_surjective hA (m + 1) k)
    exact hmap.comp (ristLevelSemidirectEquiv hA m).surjective

/-- The kernel of `ristLevelToSymLe hA m k` is `Rist(m + k + 1)` as a subgroup of `Rist(m)`. -/
theorem ker_ristLevelToSymLe {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] : ∀ (m k : ℕ),
      (ristLevelToSymLe hA m k).ker = (ristLevel A (m + k + 1)).subgroupOf (ristLevel A m)
  | m, 0 => by
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Nat.add_zero]
    rw [← mem_ker_levelPortraitRistHom_iff hA m g, MonoidHom.mem_ker]
    exact ⟨fun h ↦ congrArg DiscreteLevelSym.val h, fun h ↦ DiscreteLevelSym.ext h⟩
  | m, k + 1 => by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    have hpair : ristLevelToSymLe hA m (k + 1) g = 1 ↔
        (⟨levelPortraitRistHom hA m g⟩ : DiscreteLevelSym A m) = 1 ∧
          ristLevelToSymLe hA (m + 1) k (retLevel hA (m + 1) g.1) = 1 :=
      LeftSemidirect.ext_iff
    have hfst : (⟨levelPortraitRistHom hA m g⟩ : DiscreteLevelSym A m) = 1 ↔
        g.1 ∈ ristLevel A (m + 1) := by
      rw [← mem_ker_levelPortraitRistHom_iff hA m g, MonoidHom.mem_ker]
      exact ⟨fun h ↦ congrArg DiscreteLevelSym.val h, fun h ↦ DiscreteLevelSym.ext h⟩
    have ih := Subgroup.ext_iff.mp (ker_ristLevelToSymLe hA (m + 1) k) (retLevel hA (m + 1) g.1)
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf] at ih
    rw [hpair, hfst, ih]
    refine ⟨fun ⟨hm1, hmk⟩ ↦ ?_, fun hmk ↦ ?_⟩
    · have heq : (retLevel hA (m + 1) g.1).1 = g.1 :=
        congrArg Subtype.val (retLevel_of_mem_ristLevel hA (m + 1) ⟨g.1, hm1⟩)
      rw [heq] at hmk
      exact (by omega : m + 1 + k + 1 = m + (k + 1) + 1) ▸ hmk
    · have hm1 : g.1 ∈ ristLevel A (m + 1) := ristLevel_antitone A (by omega) hmk
      have heq : (retLevel hA (m + 1) g.1).1 = g.1 :=
        congrArg Subtype.val (retLevel_of_mem_ristLevel hA (m + 1) ⟨g.1, hm1⟩)
      exact ⟨hm1, by rw [heq]; exact (by omega : m + (k + 1) + 1 = m + 1 + k + 1) ▸ hmk⟩

/-- Compatibility of `ristLevelToSymLe` with the bonding projections `bond`. -/
theorem bond_comp_ristLevelToSymLe {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] : ∀ (m k : ℕ),
      (bond (DiscreteLevelSym A) (discreteSymLevelAct hA)
          (discreteSymLevelAct_compat hA) m k).comp (ristLevelToSymLe hA m (k + 1)) =
        ristLevelToSymLe hA m k
  | _, 0 => MonoidHom.ext fun _ ↦ rfl
  | m, k + 1 => MonoidHom.ext fun g ↦ LeftSemidirect.ext rfl <|
      DFunLike.congr_fun (bond_comp_ristLevelToSymLe hA (m + 1) k) (retLevel hA (m + 1) g.1)

/-- Each level coordinate `symLeCoord hA m k r hr (ristLevelToSymLe hA m k g)` equals the
level-`(m + r)` portrait of `g`. -/
theorem symLeCoord_ristLevelToSymLe {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] : ∀ (m k r : ℕ) (hr : r ≤ k) (g : ristLevel A m),
      (symLeCoord hA m k r hr (ristLevelToSymLe hA m k g)).val = levelPortrait hA (m + r) g.1
  | m, 0, 0, _, g => levelPortraitRistHom_apply hA m g
  | m, _ + 1, 0, _, g => levelPortraitRistHom_apply hA m g
  | m, k + 1, r + 1, hr, g => by
    have ih := symLeCoord_ristLevelToSymLe hA (m + 1) k r (Nat.le_of_succ_le_succ hr)
      (retLevel hA (m + 1) g.1)
    have hret : levelPortrait hA (m + 1 + r) (retLevel hA (m + 1) g.1).1 =
        levelPortrait hA (m + 1 + r) g.1 := funext fun v ↦ by
      simp only [levelPortrait_apply, admissiblePermOfAut_retLevel,
        show m + 1 ≤ v.1.1.length by rw [v.2]; omega, ↓reduceIte]
    have hcast : ∀ {a b : ℕ} (hab : a = b) (x : DiscreteLevelSym A a),
        x.val = levelPortrait hA a g.1 →
          ((hab ▸ x : DiscreteLevelSym A b)).val = levelPortrait hA b g.1 := by
      intro _ _ hab _ hx; subst hab; exact hx
    exact hcast (by omega : m + 1 + r = m + (r + 1)) _ (ih.trans hret)

/-- Quotient isomorphism `Rist(m) / Rist(m + k + 1) ≃* SymLe A hA m k` for every `m, k : ℕ`. -/
noncomputable def ristQuotientMulEquivSymLe {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (m k : ℕ) :
    (ristLevel A m ⧸ (ristLevel A (m + k + 1)).subgroupOf (ristLevel A m)) ≃*
      SymLe A hA m k :=
  (QuotientGroup.quotientMulEquivOfEq (ker_ristLevelToSymLe hA m k).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (ristLevelToSymLe hA m k)
      (ristLevelToSymLe_surjective hA m k))

/-- Canonical homomorphism `Aut(T_A) →* SymLe A hA 0 n`. -/
noncomputable def autToSymLe {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) : RootedAut (PathLanguageTree A) →* SymLe A hA 0 n :=
  (ristLevelToSymLe hA 0 n).comp
    { toFun := fun g ↦ ⟨g, by rw [ristLevel_zero]; trivial⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

theorem autToSymLe_surjective {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) : Function.Surjective (autToSymLe hA n) := fun x ↦ by
  obtain ⟨g, rfl⟩ := ristLevelToSymLe_surjective hA 0 n x
  exact ⟨g.1, rfl⟩

theorem ker_autToSymLe {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) : (autToSymLe hA n).ker = ristLevel A (n + 1) := by
  ext g
  have h := Subgroup.ext_iff.mp (ker_ristLevelToSymLe hA 0 n) ⟨g, by rw [ristLevel_zero]; trivial⟩
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Nat.zero_add] at h
  exact h

theorem bond_comp_autToSymLe {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) :
    (bond (DiscreteLevelSym A) (discreteSymLevelAct hA)
        (discreteSymLevelAct_compat hA) 0 n).comp (autToSymLe hA (n + 1)) =
      autToSymLe hA n :=
  MonoidHom.ext fun g ↦
    DFunLike.congr_fun (bond_comp_ristLevelToSymLe hA 0 n) ⟨g, by rw [ristLevel_zero]; trivial⟩

/-- Section 5.4: finite-level quotient isomorphism
`Aut(T_A) / Rist(n + 1) ≃* Sym^{\mathcal{A}}_{\le n}`. -/
noncomputable def autQuotientRistMulEquivSymLe {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (n : ℕ) :
    (RootedAut (PathLanguageTree A) ⧸ ristLevel A (n + 1)) ≃* SymLe A hA 0 n :=
  (QuotientGroup.quotientMulEquivOfEq (ker_autToSymLe hA n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (autToSymLe hA n) (autToSymLe_surjective hA n))

@[simp]
theorem autQuotientRistMulEquivSymLe_mk {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) (g : RootedAut (PathLanguageTree A)) :
    autQuotientRistMulEquivSymLe hA n (QuotientGroup.mk g) = autToSymLe hA n g := by rfl

/-! ### 5. Theorem `\label{Structure}`, Theorem B, and Corollary -/

/-- The inverse group sequence `(Aut(T_A) / Rist(n + 1))_{n ∈ ℕ}`. -/
abbrev ristQuotientSeq (A : PartialDFA Q Alph) : ProfiniteGrp.InverseGroupSeq.{v} where
  obj n := RootedAut (PathLanguageTree A) ⧸ ristLevel A (n + 1)
  bond n := QuotientGroup.map (ristLevel A (n + 2)) (ristLevel A (n + 1)) (MonoidHom.id _) <| by
    rw [Subgroup.comap_id]
    exact ristLevel_antitone A (Nat.le_succ (n + 1))

private theorem discreteTopology_ristQuotientSeq (A : PartialDFA Q Alph) [Finite Alph] (n : ℕ) :
    DiscreteTopology ((ristQuotientSeq A).obj n) :=
  QuotientGroup.discreteTopology (isOpen_ristLevel A (n + 1))

/-- The canonical cone homomorphism `Aut(T_A) →* lim← Aut(T_A) / Rist(n + 1)`. -/
def autToRistQuotientLimit (A : PartialDFA Q Alph) :
    RootedAut (PathLanguageTree A) →* (ristQuotientSeq A).Limit :=
  (ristQuotientSeq A).liftHom (fun n ↦ QuotientGroup.mk' (ristLevel A (n + 1))) fun _ ↦
    MonoidHom.ext fun _ ↦ rfl

@[simp]
theorem autToRistQuotientLimit_apply (A : PartialDFA Q Alph)
    (g : RootedAut (PathLanguageTree A)) (n : ℕ) :
    autToRistQuotientLimit A g n = QuotientGroup.mk g := by rfl

/-- The levelwise topological group isomorphism `lim← Aut(T_A) / Rist(n + 1) ≃ₜ* Sym(A)`. -/
noncomputable def ristQuotientLimitContinuousMulEquivSymDFA {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] :
    (ristQuotientSeq A).Limit ≃ₜ* SymDFA hA := by
  have : ∀ n, DiscreteTopology ((ristQuotientSeq A).obj n) := discreteTopology_ristQuotientSeq A
  let toFun : (ristQuotientSeq A).Limit →* SymDFA hA :=
    (symTowerSeq hA 0).liftHom
      (fun n ↦ (autQuotientRistMulEquivSymLe hA n).toMonoidHom.comp ((ristQuotientSeq A).proj n))
      fun n ↦ MonoidHom.ext fun x ↦ by
        obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (x (n + 1))
        have hxn : x n = QuotientGroup.mk g := by
          rw [← ProfiniteGrp.InverseGroupSeq.Limit.bond_proj x n, ← hg]; rfl
        change (bond _ _ _ 0 n) (autQuotientRistMulEquivSymLe hA (n + 1) (x (n + 1))) =
          autQuotientRistMulEquivSymLe hA n (x n)
        rw [← hg, hxn, autQuotientRistMulEquivSymLe_mk, autQuotientRistMulEquivSymLe_mk]
        exact DFunLike.congr_fun (bond_comp_autToSymLe hA n) g
  let invFun : SymDFA hA →* (ristQuotientSeq A).Limit :=
    (ristQuotientSeq A).liftHom
      (fun n ↦ (autQuotientRistMulEquivSymLe hA n).symm.toMonoidHom.comp
        ((symTowerSeq hA 0).proj n))
      fun n ↦ MonoidHom.ext fun y ↦ by
        obtain ⟨g, hg⟩ := autToSymLe_surjective hA (n + 1) (y (n + 1))
        have hyn : y n = autToSymLe hA n g := by
          rw [← ProfiniteGrp.InverseGroupSeq.Limit.bond_proj y n, ← hg]
          exact DFunLike.congr_fun (bond_comp_autToSymLe hA n) g
        have h1 : (autQuotientRistMulEquivSymLe hA (n + 1)).symm (y (n + 1)) =
            QuotientGroup.mk g :=
          (autQuotientRistMulEquivSymLe hA (n + 1)).injective (by simp [hg])
        have h2 : (autQuotientRistMulEquivSymLe hA n).symm (y n) = QuotientGroup.mk g :=
          (autQuotientRistMulEquivSymLe hA n).injective (by simp [hyn])
        change (ristQuotientSeq A).bond n
          ((autQuotientRistMulEquivSymLe hA (n + 1)).symm (y (n + 1))) =
          (autQuotientRistMulEquivSymLe hA n).symm (y n)
        rw [h1, h2]; rfl
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ ProfiniteGrp.InverseGroupSeq.Limit.ext fun n ↦
        (autQuotientRistMulEquivSymLe hA n).symm_apply_apply (x n)
      right_inv := fun y ↦ ProfiniteGrp.InverseGroupSeq.Limit.ext fun n ↦
        (autQuotientRistMulEquivSymLe hA n).apply_symm_apply (y n)
      map_mul' := toFun.map_mul
      continuous_toFun := ProfiniteGrp.InverseGroupSeq.continuous_liftHom
        (T := symTowerSeq hA 0) _ _ fun n ↦
        (continuous_of_discreteTopology (f := autQuotientRistMulEquivSymLe hA n)).comp
          (ProfiniteGrp.InverseGroupSeq.continuous_proj (T := ristQuotientSeq A) n)
      continuous_invFun := ProfiniteGrp.InverseGroupSeq.continuous_liftHom
        (T := ristQuotientSeq A) _ _ fun n ↦
        (continuous_of_discreteTopology (f := (autQuotientRistMulEquivSymLe hA n).symm)).comp
          (ProfiniteGrp.InverseGroupSeq.continuous_proj (T := symTowerSeq hA 0) n) }

@[simp]
theorem ristQuotientLimitContinuousMulEquivSymDFA_apply {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (x : (ristQuotientSeq A).Limit) (n : ℕ) :
    ristQuotientLimitContinuousMulEquivSymDFA hA x n =
      autQuotientRistMulEquivSymLe hA n (x n) := by rfl

private theorem symLeCoord_limit_eq {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (m : ℕ) (x : (symTowerSeq hA m).Limit) :
    ∀ {k r : ℕ} (hr : r ≤ k),
      symLeCoord hA m k r hr (x k) = symLeCoord hA m r r le_rfl (x r) := by
  intro k r hr
  induction hr with
  | refl => rfl
  | @step k hr ih =>
    rw [← ih, ← ProfiniteGrp.InverseGroupSeq.Limit.bond_proj x k]
    exact (symLeCoord_bond hA m k r hr (x (k + 1))).symm

/-- The canonical portrait extraction map `ι : Sym(A) → ∏_{v ∈ V(T_A)} Sym(q(v))`. -/
noncomputable def symDFAToAdmissiblePortrait {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (x : SymDFA hA) : AdmissiblePortrait A :=
  fun v ↦
    let n := v.1.length
    ((Nat.zero_add n ▸ symLeCoord hA 0 n n le_rfl (x n) : DiscreteLevelSym A n)).val ⟨v, rfl⟩

private theorem symDFAToAdmissiblePortrait_level {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (x : SymDFA hA) (r : ℕ) (v : LevelVertex A r) :
    ((Nat.zero_add r ▸ symLeCoord hA 0 r r le_rfl (x r) : DiscreteLevelSym A r)).val v =
      symDFAToAdmissiblePortrait hA x v.1 := by
  rcases v with ⟨v, hv⟩; subst hv; rfl

/-- `symDFAToAdmissiblePortrait hA` is injective. -/
theorem symDFAToAdmissiblePortrait_injective {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] :
    Function.Injective (symDFAToAdmissiblePortrait hA) := by
  intro x y hxy
  refine ProfiniteGrp.InverseGroupSeq.Limit.ext fun k ↦ symLe_ext_coord hA 0 k fun r hr ↦ ?_
  rw [symLeCoord_limit_eq hA 0 x hr, symLeCoord_limit_eq hA 0 y hr]
  have hcast : ∀ {a b : ℕ} (hab : a = b) (u w : DiscreteLevelSym A a),
      (hab ▸ u : DiscreteLevelSym A b) = hab ▸ w → u = w := by
    intro _ _ hab _ _ h; subst hab; exact h
  refine hcast (Nat.zero_add r) _ _ (DiscreteLevelSym.ext (funext fun v ↦ ?_))
  rw [symDFAToAdmissiblePortrait_level hA x r v, symDFAToAdmissiblePortrait_level hA y r v, hxy]

/-- The composite `Aut(T_A) → lim← Aut(T_A)/Rist(n+1) → Sym(A) → AdmissiblePortrait A` equals
`admissiblePortraitOfAut hA` (proof of Theorem `\label{Structure}`). -/
theorem symDFAToAdmissiblePortrait_comp_autToSymDFA {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (g : RootedAut (PathLanguageTree A)) :
    symDFAToAdmissiblePortrait hA
        (ristQuotientLimitContinuousMulEquivSymDFA hA (autToRistQuotientLimit A g)) =
      admissiblePortraitOfAut hA g := by
  funext v
  rw [admissiblePortraitOfAut_apply]
  let n := v.1.length
  have hc := symLeCoord_ristLevelToSymLe hA 0 n n le_rfl ⟨g, by rw [ristLevel_zero]; trivial⟩
  have hcast : ∀ {a b : ℕ} (hab : a = b) (d : DiscreteLevelSym A a) (hv : v.1.length = b),
      d.val = levelPortrait hA a g →
      ((hab ▸ d : DiscreteLevelSym A b)).val ⟨v, hv⟩ = admissiblePermOfAut hA g v := by
    intro _ _ hab d hv hd; subst hab; rw [hd, levelPortrait_apply]
  exact hcast (Nat.zero_add n) _ rfl hc

/-- `autToRistQuotientLimit A` is bijective when `A` is geometrically minimal over a finite
alphabet (proof of Theorem `\label{Structure}`). -/
theorem autToRistQuotientLimit_bijective {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] :
    Function.Bijective (autToRistQuotientLimit A) := by
  let e := ristQuotientLimitContinuousMulEquivSymDFA hA
  let f := e.toMonoidHom.comp (autToRistQuotientLimit A)
  have hcomp : symDFAToAdmissiblePortrait hA ∘ f = admissiblePortraitOfAut hA :=
    funext (symDFAToAdmissiblePortrait_comp_autToSymDFA hA)
  have hf_bij : Function.Bijective f := by
    refine ⟨Function.Injective.of_comp (f := symDFAToAdmissiblePortrait hA)
      (hcomp.symm ▸ admissiblePortraitOfAut_injective hA), fun y ↦ ?_⟩
    obtain ⟨g, hg⟩ := (portraitEquivAdmissible hA).surjective (symDFAToAdmissiblePortrait hA y)
    rw [portraitEquivAdmissible_apply] at hg
    refine ⟨g, symDFAToAdmissiblePortrait_injective hA ?_⟩
    rw [← Function.comp_apply (f := symDFAToAdmissiblePortrait hA), hcomp]
    exact hg
  have hfac : autToRistQuotientLimit A = e.symm ∘ f := funext fun g ↦ (e.symm_apply_apply _).symm
  rw [hfac]
  exact e.symm.bijective.comp hf_bij

/-- Theorem `\label{Structure}` (first isomorphism): `Aut(T_A) ≃ₜ* lim← Aut(T_A)/Rist(n + 1)` as
topological groups. -/
noncomputable def autContinuousMulEquivRistQuotientLimit {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] :
    RootedAut (PathLanguageTree A) ≃ₜ* (ristQuotientSeq A).Limit :=
  let _ : ∀ n, DiscreteTopology ((ristQuotientSeq A).obj n) := discreteTopology_ristQuotientSeq A
  let e : RootedAut (PathLanguageTree A) ≃* (ristQuotientSeq A).Limit :=
    MulEquiv.ofBijective (autToRistQuotientLimit A) (autToRistQuotientLimit_bijective hA)
  let hcont : Continuous e := ProfiniteGrp.InverseGroupSeq.continuous_liftHom
    (T := ristQuotientSeq A) (fun n ↦ QuotientGroup.mk' (ristLevel A (n + 1)))
    (fun _ ↦ MonoidHom.ext fun _ ↦ rfl) fun _ ↦ QuotientGroup.continuous_mk
  let h := hcont.homeoOfEquivCompactToT2 (f := e.toEquiv)
  { e with continuous_toFun := h.continuous_toFun, continuous_invFun := h.continuous_invFun }

@[simp]
theorem autContinuousMulEquivRistQuotientLimit_apply {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (g : RootedAut (PathLanguageTree A)) (n : ℕ) :
    autContinuousMulEquivRistQuotientLimit hA g n = QuotientGroup.mk g := by rfl

/-- Theorem `\label{Structure}` (second isomorphism) and Theorem
`\label{thmintro:automorphisms.as.selfsimilar.system}`: `Aut(T_A) ≃ₜ* Sym(A)` as topological
groups. -/
noncomputable def autContinuousMulEquivSymDFA {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] :
    RootedAut (PathLanguageTree A) ≃ₜ* SymDFA hA :=
  (autContinuousMulEquivRistQuotientLimit hA).trans
    (ristQuotientLimitContinuousMulEquivSymDFA hA)

@[simp]
theorem autContinuousMulEquivSymDFA_apply {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (g : RootedAut (PathLanguageTree A)) (n : ℕ) :
    autContinuousMulEquivSymDFA hA g n = autToSymLe hA n g := by rfl

/-- Compatibility of `autContinuousMulEquivSymDFA hA` with `admissiblePortraitOfAut hA`. -/
theorem symDFAToAdmissiblePortrait_comp_autContinuousMulEquivSymDFA {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (g : RootedAut (PathLanguageTree A)) :
    symDFAToAdmissiblePortrait hA (autContinuousMulEquivSymDFA hA g) =
      admissiblePortraitOfAut hA g := by
  have heq : autContinuousMulEquivSymDFA hA g =
      ristQuotientLimitContinuousMulEquivSymDFA hA (autToRistQuotientLimit A g) :=
    ProfiniteGrp.InverseGroupSeq.Limit.ext fun n ↦ by
      rw [autContinuousMulEquivSymDFA_apply, ristQuotientLimitContinuousMulEquivSymDFA_apply,
        autToRistQuotientLimit_apply, autQuotientRistMulEquivSymLe_mk]
  rw [heq]
  exact symDFAToAdmissiblePortrait_comp_autToSymDFA hA g

/-- The canonical bijection `Sym(A) ≃ AdmissiblePortrait A`. -/
noncomputable def symDFAEquivAdmissiblePortrait {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] : SymDFA hA ≃ AdmissiblePortrait A :=
  Equiv.ofBijective (symDFAToAdmissiblePortrait hA)
    ⟨symDFAToAdmissiblePortrait_injective hA, fun σ ↦
      ⟨autContinuousMulEquivSymDFA hA ((portraitEquivAdmissible hA).symm σ), by
        rw [symDFAToAdmissiblePortrait_comp_autContinuousMulEquivSymDFA,
          ← portraitEquivAdmissible_apply hA]
        exact (portraitEquivAdmissible hA).apply_symm_apply σ⟩⟩

@[simp]
theorem symDFAEquivAdmissiblePortrait_apply {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (x : SymDFA hA) :
    symDFAEquivAdmissiblePortrait hA x = symDFAToAdmissiblePortrait hA x := by rfl

/-- Conjugation group isomorphism `RootedAut T ≃* RootedAut (PathLanguageTree A)` induced by
`φ : T ≃rq PathLanguageTree A`. -/
def rootedAutConjMulEquiv {T : RootedGraph.{v, v}} {A : PartialDFA Q Alph}
    (φ : T ≃rq PathLanguageTree A) : RootedAut T ≃* RootedAut (PathLanguageTree A) where
  toFun g := φ.comp (g.comp φ.symm)
  invFun h := φ.symm.comp (h.comp φ)
  left_inv g := RootedIso.ext' <| by
    simp only [RootedIso.comp_toRootedHom, RootedIso.symm_toRootedHom, RootedHom.comp_assoc,
      φ.left_inv, RootedHom.comp_id]
    rw [← RootedHom.comp_assoc, φ.left_inv, RootedHom.id_comp]
  right_inv h := RootedIso.ext' <| by
    simp only [RootedIso.comp_toRootedHom, RootedIso.symm_toRootedHom, RootedHom.comp_assoc,
      φ.right_inv, RootedHom.comp_id]
    rw [← RootedHom.comp_assoc, φ.right_inv, RootedHom.id_comp]
  map_mul' g₁ g₂ := RootedIso.ext' <| by
    change (φ.toRootedHom.comp ((g₁.toRootedHom.comp g₂.toRootedHom).comp φ.invRootedHom)) =
      (φ.toRootedHom.comp (g₁.toRootedHom.comp φ.invRootedHom)).comp
        (φ.toRootedHom.comp (g₂.toRootedHom.comp φ.invRootedHom))
    simp only [RootedHom.comp_assoc]
    rw [← RootedHom.comp_assoc φ.invRootedHom φ.toRootedHom, φ.left_inv, RootedHom.id_comp]

/-- Pointwise convergence topology on `RootedAut T` for any rooted graph `T`. -/
@[instance_reducible]
def rootedAutPointwiseTopology (T : RootedGraph.{v, v}) : TopologicalSpace (RootedAut T) :=
  TopologicalSpace.induced (fun g : RootedAut T ↦ g.obj) (@Pi.topologicalSpace _ _ (fun _ ↦ ⊥))

/-- Conjugation along `φ : T ≃rq PathLanguageTree A` pulls back the pointwise convergence topology
on `RootedAut (PathLanguageTree A)` to `rootedAutPointwiseTopology T`. -/
theorem rootedAutPointwiseTopology_eq_induced {T : RootedGraph.{v, v}} {A : PartialDFA Q Alph}
    (φ : T ≃rq PathLanguageTree A) :
    rootedAutPointwiseTopology T =
      TopologicalSpace.induced (rootedAutConjMulEquiv φ) inferInstance := by
  let _ : TopologicalSpace T := ⊥
  let _ : TopologicalSpace (PathLanguageTree A) := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  have : DiscreteTopology (PathLanguageTree A) := ⟨rfl⟩
  let hEquiv : (T → T) ≃ₜ (PathLanguageTree A → PathLanguageTree A) :=
    { toFun := fun f v ↦ φ.obj (f (φ.symm.obj v))
      invFun := fun f v ↦ φ.symm.obj (f (φ.obj v))
      left_inv := fun f ↦ funext fun v ↦ by simp [φ.symm_apply_apply]
      right_inv := fun f ↦ funext fun v ↦ by simp [φ.apply_symm_apply]
      continuous_toFun := continuous_pi fun v ↦
        continuous_of_discreteTopology.comp (continuous_apply (φ.symm.obj v))
      continuous_invFun := continuous_pi fun v ↦
        continuous_of_discreteTopology.comp (continuous_apply (φ.obj v)) }
  have hcomp : (fun g : RootedAut (PathLanguageTree A) ↦ g.obj) ∘ rootedAutConjMulEquiv φ =
      hEquiv ∘ (fun g : RootedAut T ↦ g.obj) := rfl
  change TopologicalSpace.induced (fun g : RootedAut T ↦ g.obj) inferInstance =
    TopologicalSpace.induced (rootedAutConjMulEquiv φ)
      (TopologicalSpace.induced (fun g : RootedAut (PathLanguageTree A) ↦ g.obj) inferInstance)
  calc TopologicalSpace.induced (fun g : RootedAut T ↦ g.obj) inferInstance
      = TopologicalSpace.induced (fun g : RootedAut T ↦ g.obj)
          (TopologicalSpace.induced hEquiv inferInstance) :=
        congrArg (TopologicalSpace.induced _) hEquiv.isInducing.eq_induced
    _ = TopologicalSpace.induced (hEquiv ∘ fun g : RootedAut T ↦ g.obj) inferInstance :=
        induced_compose
    _ = TopologicalSpace.induced
          ((fun g : RootedAut (PathLanguageTree A) ↦ g.obj) ∘ rootedAutConjMulEquiv φ)
          inferInstance := by rw [hcomp]
    _ = TopologicalSpace.induced (rootedAutConjMulEquiv φ)
          (TopologicalSpace.induced (fun g : RootedAut (PathLanguageTree A) ↦ g.obj)
            inferInstance) := induced_compose.symm

/-- Theorem `\label{thmintro:automorphisms.as.selfsimilar.system}` for an arbitrary self-similar
tree `T` with `φ : T ≃rq PathLanguageTree A`. -/
noncomputable def autContinuousMulEquivSymDFAOfIso {T : RootedGraph.{v, v}}
    {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A) [Finite Alph]
    (φ : T ≃rq PathLanguageTree A) :
    @ContinuousMulEquiv (RootedAut T) (rootedAutPointwiseTopology T) (SymDFA hA) _ _ _ := by
  let _ : TopologicalSpace (RootedAut T) := rootedAutPointwiseTopology T
  have hconj : @ContinuousMulEquiv (RootedAut T) (rootedAutPointwiseTopology T)
      (RootedAut (PathLanguageTree A)) _ _ _ :=
    { rootedAutConjMulEquiv φ with
      continuous_toFun := by
        change @Continuous (RootedAut T) (RootedAut (PathLanguageTree A))
          (rootedAutPointwiseTopology T) _ (rootedAutConjMulEquiv φ)
        rw [rootedAutPointwiseTopology_eq_induced φ]; exact continuous_induced_dom
      continuous_invFun := by
        change @Continuous (RootedAut (PathLanguageTree A)) (RootedAut T) _
          (rootedAutPointwiseTopology T) (rootedAutConjMulEquiv φ).symm
        rw [rootedAutPointwiseTopology_eq_induced φ, continuous_induced_rng]
        have hcomp : (rootedAutConjMulEquiv φ : _ → _) ∘ (rootedAutConjMulEquiv φ).symm = id :=
          funext (rootedAutConjMulEquiv φ).apply_symm_apply
        rw [hcomp]; exact continuous_id }
  exact hconj.trans (autContinuousMulEquivSymDFA hA)

/-! #### Section 5.4 Corollary: Restriction to `Rist(n)` -/

/-- Canonical homomorphism `Rist(n) →* (symTowerSeq hA n).Limit`. -/
noncomputable def ristLevelToSymTower {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) : ristLevel A n →* (symTowerSeq hA n).Limit :=
  (symTowerSeq hA n).liftHom (ristLevelToSymLe hA n) (bond_comp_ristLevelToSymLe hA n)

@[simp]
theorem ristLevelToSymTower_apply {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) (g : ristLevel A n) (k : ℕ) :
    ristLevelToSymTower hA n g k = ristLevelToSymLe hA n k g := by rfl

private theorem symTower_portrait_eval {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n r : ℕ) (y : (symTowerSeq hA n).Limit) (v : LevelVertex A (n + r)) :
    (if _ : n ≤ v.1.1.length then
        ((show n + (v.1.1.length - n) = v.1.1.length by omega) ▸
          symLeCoord hA n (v.1.1.length - n) (v.1.1.length - n) le_rfl
            (y (v.1.1.length - n)) : DiscreteLevelSym A v.1.1.length).val ⟨v.1, rfl⟩
      else 1) = (symLeCoord hA n r r le_rfl (y r)).val v := by
  rcases v with ⟨v, hv⟩
  have haux : ∀ (L : ℕ) (hL : L = n + r) (hv' : v.1.length = L),
      (if _ : n ≤ L then
          ((show n + (L - n) = L by omega) ▸
            symLeCoord hA n (L - n) (L - n) le_rfl (y (L - n)) : DiscreteLevelSym A L).val
              ⟨v, hv'⟩
        else 1) = (symLeCoord hA n r r le_rfl (y r)).val ⟨v, hv'.trans hL⟩ := by
    intro L hL hv'; subst hL
    rw [dite_eq_left (Nat.le_add_right n r)]
    have hsub : ∀ (a : ℕ) (ha : a = r) (hl : n + a = n + r),
        ((hl ▸ symLeCoord hA n a a le_rfl (y a) : DiscreteLevelSym A (n + r))).val ⟨v, hv'⟩ =
          (symLeCoord hA n r r le_rfl (y r)).val ⟨v, hv'⟩ := by
      intro a ha _; subst ha; rfl
    exact hsub (n + r - n) (Nat.add_sub_cancel_left n r) _
  exact haux v.1.length hv rfl

private theorem ristLevelToSymTower_bijective {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (n : ℕ) :
    Function.Bijective (ristLevelToSymTower hA n) := by
  refine ⟨ProfiniteGrp.InverseGroupSeq.liftHom_injective _ _ ?_, fun y ↦ ?_⟩
  · rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    refine Subtype.ext <| (Subgroup.mem_bot (G := RootedAut (PathLanguageTree A))).mp ?_
    rw [← iInf_ristLevel_eq_bot A, Subgroup.mem_iInf]
    intro m
    by_cases hm : m ≤ n
    · exact ristLevel_antitone A hm g.2
    · have hmem := Subgroup.mem_iInf.mp hg (m - n - 1)
      rw [ker_ristLevelToSymLe hA n (m - n - 1), Subgroup.mem_subgroupOf] at hmem
      exact (by omega : n + (m - n - 1) + 1 = m) ▸ hmem
  · let σ : AdmissiblePortrait A := fun v ↦
      if _ : n ≤ v.1.length then
        ((show n + (v.1.length - n) = v.1.length by omega) ▸
          symLeCoord hA n (v.1.length - n) (v.1.length - n) le_rfl
            (y (v.1.length - n)) : DiscreteLevelSym A v.1.length).val ⟨v, rfl⟩
      else 1
    let g := (portraitEquivAdmissible hA).symm σ
    have hg_port : ∀ v : PathLanguageTree A, admissiblePermOfAut hA g v = σ v := fun v ↦ by
      have h := congrFun ((portraitEquivAdmissible hA).apply_symm_apply σ) v
      rw [portraitEquivAdmissible_apply, admissiblePortraitOfAut_apply] at h
      exact h
    have hg_mem : g ∈ ristLevel A n :=
      mem_ristLevel_of_admissiblePermOfAut_eq_one hA fun v hv ↦ by
        rw [hg_port v]; exact dite_eq_right (Nat.not_le_of_lt hv)
    refine ⟨⟨g, hg_mem⟩, ProfiniteGrp.InverseGroupSeq.Limit.ext fun k ↦
      symLe_ext_coord hA n k fun r hr ↦ ?_⟩
    rw [symLeCoord_limit_eq hA n y hr]
    refine DiscreteLevelSym.ext (funext fun v ↦ ?_)
    rw [ristLevelToSymTower_apply, symLeCoord_ristLevelToSymLe hA n k r hr ⟨g, hg_mem⟩,
      levelPortrait_apply, hg_port v.1]
    exact symTower_portrait_eval hA n r y v

/-- Section 5.4 Corollary: for every `n : ℕ`, `Rist(n) ≃ₜ* (symTowerSeq hA n).Limit` as
topological groups. -/
noncomputable def ristLevelContinuousMulEquivSymTower {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (n : ℕ) :
    ristLevel A n ≃ₜ* (symTowerSeq hA n).Limit :=
  let _ : CompactSpace (ristLevel A n) :=
    isCompact_iff_compactSpace.mp (isClosed_ristLevel A n).isCompact
  let e : ristLevel A n ≃* (symTowerSeq hA n).Limit :=
    MulEquiv.ofBijective (ristLevelToSymTower hA n) (ristLevelToSymTower_bijective hA n)
  let hcont : Continuous e :=
    ProfiniteGrp.InverseGroupSeq.continuous_liftHom (T := symTowerSeq hA n)
      (ristLevelToSymLe hA n) (bond_comp_ristLevelToSymLe hA n) fun k ↦ by
      refine continuous_of_isOpen_ker (ristLevelToSymLe hA n k) ?_
      rw [ker_ristLevelToSymLe hA n k]
      exact (isOpen_ristLevel A (n + k + 1)).preimage continuous_subtype_val
  let h := hcont.homeoOfEquivCompactToT2 (f := e.toEquiv)
  { e with continuous_toFun := h.continuous_toFun, continuous_invFun := h.continuous_invFun }

@[simp]
theorem ristLevelContinuousMulEquivSymTower_apply {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (n : ℕ) (g : ristLevel A n) (k : ℕ) :
    ristLevelContinuousMulEquivSymTower hA n g k = ristLevelToSymLe hA n k g := by rfl

/-- Compatibility of `ristLevelContinuousMulEquivSymTower hA n` with `admissiblePermOfAut`. -/
theorem symLeCoord_ristLevelContinuousMulEquivSymTower {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (n : ℕ) (g : ristLevel A n) (k : ℕ)
    (v : LevelVertex A (n + k)) :
    (symLeCoord hA n k k le_rfl (ristLevelContinuousMulEquivSymTower hA n g k)).val v =
      admissiblePermOfAut hA g.1 v.1 := by
  rw [ristLevelContinuousMulEquivSymTower_apply, symLeCoord_ristLevelToSymLe hA n k k le_rfl g,
    levelPortrait_apply]

/-! ### 6. Explicit portrait multiplication law (Section 5.4 Remark) -/

/-- Evaluation of an admissible portrait `τ : AdmissiblePortrait A` on a vertex `v`. -/
noncomputable def evalAdmissiblePortrait {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (τ : AdmissiblePortrait A) (v : PathLanguageTree A) : PathLanguageTree A :=
  ((portraitEquivAdmissible hA).symm τ).obj v

theorem evalAdmissiblePortrait_def {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (τ : AdmissiblePortrait A) (v : PathLanguageTree A) :
    evalAdmissiblePortrait hA τ v = ((portraitEquivAdmissible hA).symm τ).obj v := by rfl

/-- `evalAdmissiblePortrait hA τ v` coincides with `Portrait.evalWord`
(`\eqref{eq:definition.of.automorphism.via.portrait}`). -/
theorem evalAdmissiblePortrait_eq_evalWord {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (τ : AdmissiblePortrait A)
    (v : PathLanguageTree A) :
    (evalAdmissiblePortrait hA τ v).1 = τ.toPortrait.evalWord v.1 := by
  let g := (portraitEquivAdmissible hA).symm τ
  have h1 : admissiblePortraitOfAut hA g = τ := by
    rw [← portraitEquivAdmissible_apply hA]
    exact (portraitEquivAdmissible hA).apply_symm_apply τ
  have hg : portraitOfAut A g = τ.toPortrait := by
    rw [← admissiblePortraitOfAut_toPortrait hA g, h1]
  rw [evalAdmissiblePortrait_def, ← hg]
  exact (portraitOfAut_apply_word A g v).symm

/-- Section 5.4 Remark: explicit multiplication law `ᵥ(σ ∘ τ) = _{τ(v)}σ ∘ ᵥτ` on
`AdmissiblePortrait A`. -/
noncomputable def admissiblePortraitMul {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (σ τ : AdmissiblePortrait A) : AdmissiblePortrait A :=
  fun v ↦
    admissiblePermCast
      (stateReached_aut_eq_of_isGeometricallyMinimal hA ((portraitEquivAdmissible hA).symm τ) v)
      (σ (((portraitEquivAdmissible hA).symm τ).obj v)) * τ v

@[simp]
theorem admissiblePortraitMul_apply_val {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (σ τ : AdmissiblePortrait A) (v : PathLanguageTree A)
    (a : StateLabels A (A.stateReached v.1 v.2)) :
    ((admissiblePortraitMul hA σ τ v).1 a).1 =
      ((σ (((portraitEquivAdmissible hA).symm τ).obj v)).1
        ⟨((τ v).1 a).1, (stateReached_aut_eq_of_isGeometricallyMinimal hA
          ((portraitEquivAdmissible hA).symm τ) v).symm ▸ ((τ v).1 a).2⟩).1 := by
  change ((admissiblePermCast _ _).1 ((τ v).1 a)).1 = _
  rw [admissiblePermCast_apply_val]

/-- Section 5.4 Remark: `admissiblePortraitOfAut hA` intertwines composition in `Aut(T_A)` with
`admissiblePortraitMul hA`. -/
theorem admissiblePortraitOfAut_mul {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (g h : RootedAut (PathLanguageTree A)) :
    admissiblePortraitOfAut hA (g * h) =
      admissiblePortraitMul hA (admissiblePortraitOfAut hA g) (admissiblePortraitOfAut hA h) := by
  funext v
  refine admissiblePerm_ext fun a ↦ ?_
  rw [admissiblePortraitOfAut_apply, admissiblePermOfAut_mul_apply_val hA g h v a,
    admissiblePortraitMul_apply_val]
  have heq : (portraitEquivAdmissible hA).symm (admissiblePortraitOfAut hA h) = h := by
    rw [← portraitEquivAdmissible_apply hA]
    exact (portraitEquivAdmissible hA).symm_apply_apply h
  have hcast : ∀ {k₁ k₂ : RootedAut (PathLanguageTree A)} (hk : k₁ = k₂),
      ((admissiblePermOfAut hA g (k₁.obj v)).1
        ⟨((admissiblePermOfAut hA h v).1 a).1,
          (stateReached_aut_eq_of_isGeometricallyMinimal hA k₁ v).symm ▸
            ((admissiblePermOfAut hA h v).1 a).2⟩).1 =
      ((admissiblePermOfAut hA g (k₂.obj v)).1
        ⟨((admissiblePermOfAut hA h v).1 a).1,
          (stateReached_aut_eq_of_isGeometricallyMinimal hA k₂ v).symm ▸
            ((admissiblePermOfAut hA h v).1 a).2⟩).1 := by
    intro _ _ hk; subst hk; rfl
  simp only [admissiblePortraitOfAut_apply]
  exact (hcast heq).symm

/-- Section 5.4 Remark: under `symDFAToAdmissiblePortrait hA`, multiplication in `Sym(A)` is
`admissiblePortraitMul hA`. -/
theorem symDFAToAdmissiblePortrait_mul {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (x y : SymDFA hA) :
    symDFAToAdmissiblePortrait hA (x * y) =
      admissiblePortraitMul hA
        (symDFAToAdmissiblePortrait hA x) (symDFAToAdmissiblePortrait hA y) := by
  obtain ⟨g, rfl⟩ := (autContinuousMulEquivSymDFA hA).surjective x
  obtain ⟨h, rfl⟩ := (autContinuousMulEquivSymDFA hA).surjective y
  rw [← map_mul, symDFAToAdmissiblePortrait_comp_autContinuousMulEquivSymDFA,
    symDFAToAdmissiblePortrait_comp_autContinuousMulEquivSymDFA,
    symDFAToAdmissiblePortrait_comp_autContinuousMulEquivSymDFA]
  exact admissiblePortraitOfAut_mul hA g h

end

/-! ### 7. Concrete Non-Vacuity Witness on `twoStateDFA` -/

/-- Joint non-vacuity witness on `twoStateDFA`: instantiates `autContinuousMulEquivSymDFA`,
`ristLevelSemidirectEquiv`, and `ristLevelContinuousMulEquivSymTower` on the geometrically minimal
`twoStateDFA`, verifying nontriviality of all three isomorphisms. -/
theorem witness_groupStructure_twoStateDFA :
    let hA := isGeometricallyMinimal_twoStateDFA
    let e := autContinuousMulEquivSymDFA hA
    let e₀ := ristLevelSemidirectEquiv hA 0
    let e₁ := ristLevelContinuousMulEquivSymTower hA 1
    let g₀ : ristLevel twoStateDFA 0 := ⟨twoStateFlipAut, by rw [ristLevel_zero]; trivial⟩
    let w : PathLanguageTree twoStateDFA := ⟨[0, 0], rfl⟩
    let g₁ : ristLevel twoStateDFA 1 :=
      ⟨basicAutAt hA false twoStateSwapPerm w,
        (mem_ristLevel_iff twoStateDFA 1 _).mpr fun v hv ↦
          (mem_ristVertex_iff twoStateDFA w _).mp
            (basicAutAt_mem_ristVertex hA false twoStateSwapPerm w) v
            fun hp ↦ by have h1 := hp.length_le; change 2 ≤ v.1.length at h1; omega⟩
    e twoStateFlipAut ≠ 1 ∧ (e₀ g₀).fst ≠ 1 ∧ e₁ g₁ ≠ 1 := by
  intro hA e e₀ e₁ g₀ w g₁
  have hg₁_ne : g₁ ≠ 1 := fun h ↦
    ((basicAutAt_ne_one_iff hA false twoStateSwapPerm w).mpr
      ⟨twoStateSwapPerm_ne_one, twoStateDFA.isReachable_refl false⟩) (congrArg Subtype.val h)
  refine ⟨fun h ↦ twoStateFlipAut_ne_one (e.injective (h.trans (map_one e).symm)), fun hfst ↦
    twoStateFlipAut_mem_ristLevel_zero_and_not_one.2
      ((mem_ker_levelPortraitRistHom_iff hA 0 g₀).mp hfst),
    fun h ↦ hg₁_ne (e₁.injective (h.trans (map_one e₁).symm))⟩

end Papers.arxiv_2312_03334
