module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guram Samsonadze, Dali Zangurashvili,
   "Descent in the dual category of ternary rings", arXiv:2308.04747 (v1),
   https://arxiv.org/abs/2308.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04747.VarietyRewriting.Basic
public import Papers.arxiv_2308_04747.VarietyRewriting.Amalgamation
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono

/-!
# Strong Amalgamation and Gumm–Ursini `0`-Ideals for Rewriting Varieties

This module completes the universal-algebraic rewriting infrastructure from Section 2 of Guram
Samsonadze and Dali Zangurashvili, *Descent in the dual category of ternary rings*
(`arXiv:2308.04747v1`), under standard Lean axioms, re-exporting `VarietyRewriting.Basic` and
`VarietyRewriting.Amalgamation` and establishing: Imaoka's equivalence between indexed and binary
strong amalgamation via directed colimits of finite-subfamily amalgamated free products; strong
amalgamation for convergent rewriting varieties satisfying `(*)`, `(**)`, and `(***)`; regularity
of all monomorphisms under strong amalgamation; and Gumm–Ursini `0`-ideals, `0`-ideal-determined
varieties, and the equivalence of congruence extension and `0`-ideal extension.

## Main declarations

- `Papers.«arxiv-2308.04747».HasStrongAmalgamation`,
  `Papers.«arxiv-2308.04747».HasBinaryStrongAmalgamation`,
  `Papers.«arxiv-2308.04747».hasStrongAmalgamation_iff_binary`,
  `Papers.«arxiv-2308.04747».hasStrongAmalgamation_trsVariety`,
  `Papers.«arxiv-2308.04747».hasBinaryStrongAmalgamation_trsVariety`,
  `Papers.«arxiv-2308.04747».isRegularMono_iff_injective_of_hasBinaryStrongAmalgamation`.
- `Papers.«arxiv-2308.04747».IsZeroIdealTerm`, `Papers.«arxiv-2308.04747».IsZeroIdeal`,
  `Papers.«arxiv-2308.04747».zeroClass`, `Papers.«arxiv-2308.04747».IsZeroIdealDetermined`,
  `Papers.«arxiv-2308.04747».HasZeroIdealExtension`,
  `Papers.«arxiv-2308.04747».HasCongruenceExtension`,
  `Papers.«arxiv-2308.04747».hasCongruenceExtension_iff_hasZeroIdealExtension`.

## Source correspondence

- `main.tex`, lines 122–164, 178–192.
-/

@[expose] public section

namespace Papers.arxiv_2308_04747

open CategoryTheory CategoryTheory.Limits FirstOrder FirstOrder.Language

universe u w

/-! ### Strong Amalgamation, Imaoka's Equivalence, and Regularity of Monomorphisms -/

section StrongAmalgamation

variable {L : FirstOrder.Language.{u, 0}}

/-- Indexed strong amalgamation property for a class `K` of `L`-structures over arbitrary index
types in `Type (max u w)`. -/
def HasStrongAmalgamation (K : Set (Bundled.{max u w} L.Structure)) : Prop :=
  ∀ ⦃I : Type (max u w)⦄ ⦃B : VarietyAlg K⦄ ⦃A : I → VarietyAlg K⦄
    (m : ∀ i, B ⟶ A i), (∀ i, Function.Injective (m i)) →
    ∃ (D : VarietyAlg K) (n : ∀ i, A i ⟶ D),
      (∀ i, Function.Injective (n i)) ∧
      (∀ i j, m i ≫ n i = m j ≫ n j) ∧
      ∀ ⦃i j : I⦄, i ≠ j → ∀ (a₁ : A i) (a₂ : A j),
        n i a₁ = n j a₂ → ∃ b : B, m i b = a₁ ∧ m j b = a₂

/-- Definitional expansion of `HasStrongAmalgamation`. -/
theorem hasStrongAmalgamation_def (K : Set (Bundled.{max u w} L.Structure)) :
    HasStrongAmalgamation K =
      (∀ ⦃I : Type (max u w)⦄ ⦃B : VarietyAlg K⦄ ⦃A : I → VarietyAlg K⦄
        (m : ∀ i, B ⟶ A i), (∀ i, Function.Injective (m i)) →
        ∃ (D : VarietyAlg K) (n : ∀ i, A i ⟶ D),
          (∀ i, Function.Injective (n i)) ∧
          (∀ i j, m i ≫ n i = m j ≫ n j) ∧
          ∀ ⦃i j : I⦄, i ≠ j → ∀ (a₁ : A i) (a₂ : A j),
            n i a₁ = n j a₂ → ∃ b : B, m i b = a₁ ∧ m j b = a₂) := rfl

/-- Binary strong amalgamation property for a class `K` of `L`-structures. -/
def HasBinaryStrongAmalgamation (K : Set (Bundled.{max u w} L.Structure)) : Prop :=
  ∀ ⦃B A₁ A₂ : VarietyAlg K⦄ (m₁ : B ⟶ A₁) (m₂ : B ⟶ A₂),
    Function.Injective m₁ → Function.Injective m₂ →
    ∃ (D : VarietyAlg K) (n₁ : A₁ ⟶ D) (n₂ : A₂ ⟶ D),
      Function.Injective n₁ ∧ Function.Injective n₂ ∧ m₁ ≫ n₁ = m₂ ≫ n₂ ∧
      ∀ (a₁ : A₁) (a₂ : A₂), n₁ a₁ = n₂ a₂ → ∃ b : B, m₁ b = a₁ ∧ m₂ b = a₂

/-- Definitional expansion of `HasBinaryStrongAmalgamation`. -/
theorem hasBinaryStrongAmalgamation_def (K : Set (Bundled.{max u w} L.Structure)) :
    HasBinaryStrongAmalgamation K =
      (∀ ⦃B A₁ A₂ : VarietyAlg K⦄ (m₁ : B ⟶ A₁) (m₂ : B ⟶ A₂),
        Function.Injective m₁ → Function.Injective m₂ →
        ∃ (D : VarietyAlg K) (n₁ : A₁ ⟶ D) (n₂ : A₂ ⟶ D),
          Function.Injective n₁ ∧ Function.Injective n₂ ∧ m₁ ≫ n₁ = m₂ ≫ n₂ ∧
          ∀ (a₁ : A₁) (a₂ : A₂), n₁ a₁ = n₂ a₂ → ∃ b : B, m₁ b = a₁ ∧ m₂ b = a₂) := rfl

section StrongAmalgamationTheorems

variable [L.IsAlgebraic]

/-- Elimination of `HasStrongAmalgamation K` over an arbitrary `Small.{max u w}` index type `I`. -/
theorem HasStrongAmalgamation.elim {K : Set (Bundled.{max u w} L.Structure)} [IsVariety K]
    (hSA : HasStrongAmalgamation K) {I : Type*} [Small.{max u w} I]
    {B : VarietyAlg K} {A : I → VarietyAlg K} (m : ∀ i, B ⟶ A i)
    (hm : ∀ i, Function.Injective (m i)) :
    ∃ (D : VarietyAlg K) (n : ∀ i, A i ⟶ D),
      (∀ i, Function.Injective (n i)) ∧
      (∀ i j, m i ≫ n i = m j ≫ n j) ∧
      ∀ ⦃i j : I⦄, i ≠ j → ∀ (a₁ : A i) (a₂ : A j),
        n i a₁ = n j a₂ → ∃ b : B, m i b = a₁ ∧ m j b = a₂ := by
  let e := equivShrink.{max u w} I
  obtain ⟨D, n', hn', hcomm', hdisj'⟩ :=
    hSA (fun s : Shrink.{max u w} I ↦ m (e.symm s)) (fun s ↦ hm (e.symm s))
  have hm_eq : ∀ {k k' : I} (h : k = k'), m k ≫ eqToHom (congrArg A h) = m k' := by
    rintro k _ rfl; simp
  have heq_ap : ∀ {k k' : I} (h : k = k') (b : B) (a : A k),
      m k' b = eqToHom (congrArg A h) a → m k b = a := by
    rintro k _ rfl _ _ hb; simpa using hb
  refine ⟨D, fun i ↦ eqToHom (congrArg A (e.symm_apply_apply i).symm) ≫ n' (e i), ?_, ?_, ?_⟩
  · intro i x₁ x₂ hx
    have hx' : (eqToHom (congrArg A (e.symm_apply_apply i).symm) : A i ⟶ A (e.symm (e i))) x₁ =
        (eqToHom (congrArg A (e.symm_apply_apply i).symm) : A i ⟶ A (e.symm (e i))) x₂ :=
      hn' (e i) hx
    have hmono : Mono (eqToHom (congrArg A (e.symm_apply_apply i).symm)) := inferInstance
    exact (mono_iff_injective _).mp hmono hx'
  · intro i j
    rw [← Category.assoc, hm_eq (e.symm_apply_apply i).symm,
      ← Category.assoc, hm_eq (e.symm_apply_apply j).symm]
    exact hcomm' (e i) (e j)
  · intro i j hij a₁ a₂ hn_eq
    obtain ⟨b, hb₁, hb₂⟩ := hdisj' (e.injective.ne hij)
      (eqToHom (congrArg A (e.symm_apply_apply i).symm) a₁)
      (eqToHom (congrArg A (e.symm_apply_apply j).symm) a₂) hn_eq
    exact ⟨b, heq_ap (e.symm_apply_apply i).symm b a₁ hb₁,
      heq_ap (e.symm_apply_apply j).symm b a₂ hb₂⟩

private theorem amalgCoproj_strong_of_witness {K : Set (Bundled.{max u w} L.Structure)}
    [IsVariety K] {I : Type*} [Small.{max u w} I] [Nonempty I]
    {B : VarietyAlg K} {A : I → VarietyAlg K} {m : ∀ i, B ⟶ A i}
    {D : VarietyAlg K} {n : ∀ i, A i ⟶ D}
    (hn : ∀ i, Function.Injective (n i)) (hcomm : ∀ i j, m i ≫ n i = m j ≫ n j)
    (hdisj : ∀ ⦃i j : I⦄, i ≠ j → ∀ (a₁ : A i) (a₂ : A j),
      n i a₁ = n j a₂ → ∃ b : B, m i b = a₁ ∧ m j b = a₂) :
    (∀ i, Function.Injective (amalgCoproj m i)) ∧
      ∀ ⦃i j : I⦄, i ≠ j → ∀ (a₁ : A i) (a₂ : A j),
        amalgCoproj m i a₁ = amalgCoproj m j a₂ → ∃ b : B, m i b = a₁ ∧ m j b = a₂ := by
  refine ⟨fun i a₁ a₂ ha ↦ hn i ?_, fun i j hij a₁ a₂ ha ↦ hdisj hij a₁ a₂ ?_⟩
  · have h := congrArg (amalgDescNonempty m n hcomm) ha
    rwa [amalgDescNonempty_amalgCoproj, amalgDescNonempty_amalgCoproj] at h
  · have h := congrArg (amalgDescNonempty m n hcomm) ha
    rwa [amalgDescNonempty_amalgCoproj, amalgDescNonempty_amalgCoproj] at h

private theorem finset_strong_amalg {K : Set (Bundled.{max u w} L.Structure)} [IsVariety K]
    (hbin : HasBinaryStrongAmalgamation K) {I : Type (max u w)}
    {B : VarietyAlg K} {A : I → VarietyAlg K} {m : ∀ i, B ⟶ A i}
    (hm : ∀ i, Function.Injective (m i)) (S : Finset I) (hS : S.Nonempty) :
    have : Nonempty S := hS.to_subtype
    (∀ s : S, Function.Injective (amalgCoproj (fun s : S ↦ m s.1) s)) ∧
      ∀ ⦃s₁ s₂ : S⦄, s₁ ≠ s₂ → ∀ (a₁ : A s₁.1) (a₂ : A s₂.1),
        amalgCoproj (fun s : S ↦ m s.1) s₁ a₁ = amalgCoproj (fun s : S ↦ m s.1) s₂ a₂ →
        ∃ b : B, m s₁.1 b = a₁ ∧ m s₂.1 b = a₂ := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton i₀ =>
    have : Nonempty ({i₀} : Finset I) := ⟨⟨i₀, Finset.mem_singleton_self i₀⟩⟩
    refine amalgCoproj_strong_of_witness (D := A i₀)
      (n := fun s ↦ eqToHom (by congr 1; exact Finset.mem_singleton.mp s.2))
      (fun s ↦ ?_) (fun s₁ s₂ ↦ ?_) (fun s₁ s₂ hne ↦ ?_)
    · obtain ⟨sval, hs⟩ := s; obtain rfl := Finset.mem_singleton.mp hs
      exact Function.injective_id
    · obtain ⟨v₁, h₁⟩ := s₁; obtain ⟨v₂, h₂⟩ := s₂
      obtain rfl := Finset.mem_singleton.mp h₁; obtain rfl := Finset.mem_singleton.mp h₂; rfl
    · obtain ⟨v₁, h₁⟩ := s₁; obtain ⟨v₂, h₂⟩ := s₂
      obtain rfl := Finset.mem_singleton.mp h₁; obtain rfl := Finset.mem_singleton.mp h₂
      exact absurd rfl hne
  | cons j T hjT hTne ih =>
    have : Nonempty T := hTne.to_subtype
    have : Nonempty (T.cons j hjT) := ⟨⟨j, Finset.mem_cons_self j T⟩⟩
    let mT : ∀ s : T, B ⟶ A s.1 := fun s ↦ m s.1
    let s₀ : T := Classical.arbitrary T
    have hbT_eq : amalgBase mT = mT s₀ ≫ amalgCoproj mT s₀ := (amalgCoproj_comp mT s₀).symm
    have hbT_inj : Function.Injective (amalgBase mT) := by
      rw [hbT_eq]; exact (ih.1 s₀).comp (hm s₀.1)
    obtain ⟨D, n₁, n₂, hn₁, hn₂, hbn, hdisj₂⟩ := hbin (amalgBase mT) (m j) hbT_inj (hm j)
    let n : ∀ x : T.cons j hjT, A x.1 ⟶ D := fun x ↦
      if hxj : x.1 = j then eqToHom (by rw [hxj]) ≫ n₂
      else amalgCoproj mT ⟨x.1, (Finset.mem_cons.mp x.2).resolve_left hxj⟩ ≫ n₁
    have hn_inj : ∀ x, Function.Injective (n x) := fun x ↦ by
      dsimp only [n]; split_ifs with hxj
      · obtain ⟨xv, hx⟩ := x; dsimp only at hxj; subst hxj; simpa using hn₂
      · exact hn₁.comp (ih.1 _)
    have hn_comm : ∀ x, m x.1 ≫ n x = amalgBase mT ≫ n₁ := fun x ↦ by
      dsimp only [n]; split_ifs with hxj
      · obtain ⟨xv, hx⟩ := x; dsimp only at hxj; subst hxj; simpa using hbn.symm
      · rw [← Category.assoc]
        change (mT ⟨x.1, _⟩ ≫ amalgCoproj mT ⟨x.1, _⟩) ≫ n₁ = _
        rw [amalgCoproj_comp mT]
    refine amalgCoproj_strong_of_witness hn_inj
      (fun x y ↦ (hn_comm x).trans (hn_comm y).symm) fun x y hxy a₁ a₂ heq ↦ ?_
    dsimp only [n] at heq
    split_ifs at heq with hxj hyj hyj
    · exfalso; refine hxy (Subtype.ext (hxj.trans hyj.symm))
    · obtain ⟨xv, hx⟩ := x; dsimp only at hxj; subst hxj
      simp only [eqToHom_refl, Category.id_comp, VarietyAlg.comp_apply] at heq
      obtain ⟨b, hb₁, hb₂⟩ := hdisj₂ _ a₁ heq.symm
      let yT : T := ⟨y.1, (Finset.mem_cons.mp y.2).resolve_left hyj⟩
      have hc : amalgCoproj mT yT (m y.1 b) = amalgCoproj mT yT a₂ := by
        rw [amalgCoproj_apply_m, hb₁]
      exact ⟨b, hb₂, ih.1 yT hc⟩
    · obtain ⟨yv, hy⟩ := y; dsimp only at hyj; subst hyj
      simp only [eqToHom_refl, Category.id_comp, VarietyAlg.comp_apply] at heq
      obtain ⟨b, hb₁, hb₂⟩ := hdisj₂ _ a₂ heq
      let xT : T := ⟨x.1, (Finset.mem_cons.mp x.2).resolve_left hxj⟩
      have hc : amalgCoproj mT xT (m x.1 b) = amalgCoproj mT xT a₁ := by
        rw [amalgCoproj_apply_m, hb₁]
      exact ⟨b, ih.1 xT hc, hb₂⟩
    · simp only [VarietyAlg.comp_apply] at heq
      have hneT : (⟨x.1, (Finset.mem_cons.mp x.2).resolve_left hxj⟩ : T) ≠
          ⟨y.1, (Finset.mem_cons.mp y.2).resolve_left hyj⟩ :=
        fun h ↦ hxy (Subtype.ext (congrArg (Subtype.val : T → I) h))
      exact ih.2 hneT a₁ a₂ (hn₁ heq)

/-- **Imaoka's Equivalence**: an equational variety `K` satisfies the indexed strong amalgamation
property `HasStrongAmalgamation K` if and only if it satisfies `HasBinaryStrongAmalgamation K`. -/
theorem hasStrongAmalgamation_iff_binary {K : Set (Bundled.{max u w} L.Structure)} [IsVariety K] :
    HasStrongAmalgamation K ↔ HasBinaryStrongAmalgamation K := by
  refine ⟨fun hSA B A₁ A₂ m₁ m₂ hm₁ hm₂ ↦ ?_, fun hbin I B A m hm ↦ ?_⟩
  · obtain ⟨D, n, hn, hcomm, hdisj⟩ := hSA.elim (boolSpanMor m₁ m₂)
      fun b ↦ by cases b <;> assumption
    exact ⟨D, n false, n true, hn false, hn true, hcomm false true,
      fun a₁ a₂ h ↦ hdisj Bool.false_ne_true a₁ a₂ h⟩
  · by_cases hI : Nonempty I
    · classical
      let Idx := {S : Finset I // S.Nonempty}
      let mS : ∀ S : Idx, ∀ s : S.1, B ⟶ A s.1 := fun _ s ↦ m s.1
      let PS : Idx → VarietyAlg K := fun S ↦ amalgFreeProd (mS S)
      let tr : ∀ {S T : Idx}, S.1 ⊆ T.1 → (PS S ⟶ PS T) := fun {S T} hST ↦
        amalgDesc (mS S) (amalgBase (mS T))
          (fun s ↦ amalgCoproj (mS T) ⟨s.1, hST s.2⟩)
          fun s ↦ amalgCoproj_comp (mS T) ⟨s.1, hST s.2⟩
      have htr_id : ∀ (S : Idx) (x : PS S), tr Finset.Subset.rfl x = x := fun S x ↦ by
        have hid : tr (S := S) (T := S) Finset.Subset.rfl = 𝟙 (PS S) :=
          amalg_hom_ext (amalgBase_desc _ _ _ _)
            fun s ↦ (amalgCoproj_desc _ _ _ _ s).trans (Category.comp_id _).symm
        exact DFunLike.congr_fun hid x
      have htr_comp : ∀ {S T U : Idx} (hST : S.1 ⊆ T.1) (hTU : T.1 ⊆ U.1) (x : PS S),
          tr hTU (tr hST x) = tr (hST.trans hTU) x := fun {S T U} hST hTU x ↦ by
        have hcomp : tr hST ≫ tr hTU = tr (hST.trans hTU) := amalg_hom_ext
          (by rw [← Category.assoc, amalgBase_desc, amalgBase_desc, amalgBase_desc])
          (fun s ↦ by rw [← Category.assoc, amalgCoproj_desc, amalgCoproj_desc, amalgCoproj_desc])
        exact DFunLike.congr_fun hcomp x
      let Raw := Σ S : Idx, PS S
      let eqv : Setoid Raw :=
        { r := fun p q ↦ ∃ (U : Idx) (hSU : p.1.1 ⊆ U.1) (hTU : q.1.1 ⊆ U.1),
            tr hSU p.2 = tr hTU q.2
          iseqv :=
            { refl := fun p ↦ ⟨p.1, Finset.Subset.rfl, Finset.Subset.rfl, rfl⟩
              symm := fun ⟨U, h₁, h₂, h⟩ ↦ ⟨U, h₂, h₁, h.symm⟩
              trans := fun {p q r} ⟨U₁, hp₁, hq₁, h₁⟩ ⟨U₂, hq₂, hr₂, h₂⟩ ↦ by
                let U : Idx := ⟨U₁.1 ∪ U₂.1, U₁.2.mono Finset.subset_union_left⟩
                refine ⟨U, hp₁.trans Finset.subset_union_left,
                  hr₂.trans Finset.subset_union_right, ?_⟩
                rw [← htr_comp hp₁ Finset.subset_union_left, h₁,
                  htr_comp hq₁ Finset.subset_union_left,
                  ← htr_comp hr₂ Finset.subset_union_right, ← h₂,
                  htr_comp hq₂ Finset.subset_union_right] } }
      let Q : Type (max u w) := Quotient eqv
      obtain ⟨i₀⟩ := hI
      let baseIdx : Idx := ⟨{i₀}, Finset.singleton_nonempty i₀⟩
      let strQ : L.Structure Q :=
        { funMap := fun {n} fn qs ↦
            let reps : Fin n → Raw := fun k ↦ (qs k).out
            let U : Idx := ⟨baseIdx.1 ∪ Finset.univ.biUnion fun k ↦ (reps k).1.1,
              baseIdx.2.mono Finset.subset_union_left⟩
            have hsub : ∀ k, (reps k).1.1 ⊆ U.1 := fun k ↦
              (Finset.subset_biUnion_of_mem (fun j ↦ (reps j).1.1) (Finset.mem_univ k)).trans
                Finset.subset_union_right
            Quotient.mk eqv ⟨U, Structure.funMap fn fun k ↦ tr (hsub k) (reps k).2⟩
          RelMap := fun _ _ ↦ False }
      let _ : L.Structure Q := strQ
      let injS : ∀ S : Idx, PS S →[L] Q := fun S ↦
        { toFun := fun x ↦ Quotient.mk eqv ⟨S, x⟩
          map_fun' := fun {n} fn xs ↦ by
            symm
            let qs : Fin n → Q := fun k ↦ Quotient.mk eqv ⟨S, xs k⟩
            let reps : Fin n → Raw := fun k ↦ (qs k).out
            have hrep : ∀ k, eqv (reps k) ⟨S, xs k⟩ := fun k ↦ Quotient.mk_out (⟨S, xs k⟩ : Raw)
            choose Us h1 h2 heq_k using hrep
            let W : Idx := ⟨(baseIdx.1 ∪ S.1) ∪ (Finset.univ.biUnion fun k ↦
                (reps k).1.1 ∪ (Us k).1),
              (baseIdx.2.mono Finset.subset_union_left).mono Finset.subset_union_left⟩
            change Quotient.mk eqv ⟨_, Structure.funMap fn _⟩ =
              Quotient.mk eqv ⟨S, Structure.funMap fn xs⟩
            refine Quotient.sound
              ⟨W, ?_, Finset.subset_union_right.trans Finset.subset_union_left, ?_⟩
            · refine Finset.union_subset
                (Finset.subset_union_left.trans Finset.subset_union_left)
                (Finset.biUnion_subset.mpr fun k _ ↦
                  Finset.subset_union_left.trans
                    ((Finset.subset_biUnion_of_mem
                      (fun j ↦ (reps j).1.1 ∪ (Us j).1) (Finset.mem_univ k)).trans
                      Finset.subset_union_right))
            · rw [HomClass.map_fun (tr _), HomClass.map_fun (tr _)]
              refine congrArg (Structure.funMap fn) (funext fun k ↦ ?_)
              dsimp only [Function.comp_apply]
              have hUkW : (Us k).1 ⊆ W.1 := Finset.subset_union_right.trans
                ((Finset.subset_biUnion_of_mem
                  (fun j ↦ (reps j).1.1 ∪ (Us j).1) (Finset.mem_univ k)).trans
                  Finset.subset_union_right)
              rw [htr_comp _ _, ← htr_comp (h1 k) hUkW, heq_k k, htr_comp (h2 k) hUkW]
          map_rel' := fun r _ _ ↦ IsEmpty.elim inferInstance r }
      have hterm_inj : ∀ (S : Idx) {m_ar : ℕ} (t : L.Term (Fin m_ar)) (v : Fin m_ar → PS S),
          t.realize (injS S ∘ v) = injS S (t.realize v) := fun S _ t v ↦
        HomClass.realize_term (injS S) (t := t) (v := v)
      have hQmem : Bundled.of (c := L.Structure) Q ∈ K := by
        obtain ⟨E, hKE⟩ := IsVariety.isEquationalVariety (K := K)
        rw [hKE, L.mem_modelsFinEquations_iff]
        intro eq heq v
        choose reps hreps using fun k ↦ Quotient.exists_rep (v k)
        let U : Idx := ⟨baseIdx.1 ∪ Finset.univ.biUnion fun k ↦ (reps k).1.1,
          baseIdx.2.mono Finset.subset_union_left⟩
        have hsub : ∀ k, (reps k).1.1 ⊆ U.1 := fun k ↦
          (Finset.subset_biUnion_of_mem (fun j ↦ (reps j).1.1) (Finset.mem_univ k)).trans
            Finset.subset_union_right
        let vU : Fin eq.1 → PS U := fun k ↦ tr (hsub k) (reps k).2
        have hv_eq : v = injS U ∘ vU := funext fun k ↦ by
          rw [← hreps k]; exact Quotient.sound ⟨U, hsub k, Finset.Subset.rfl, (htr_id U _).symm⟩
        have hPU_sat : L.SatisfiesEquation (PS U) eq.2.1 eq.2.2 := by
          have hPU_mem : (PS U).toBundled ∈ L.modelsFinEquations E := hKE ▸ (PS U).mem
          exact (L.mem_modelsFinEquations_iff.mp hPU_mem) eq heq
        rw [hv_eq, hterm_inj U eq.2.1 vU, hterm_inj U eq.2.2 vU, hPU_sat vU]
      let D : VarietyAlg K := VarietyAlg.of Q hQmem
      let singIdx : I → Idx := fun i ↦ ⟨{i}, Finset.singleton_nonempty i⟩
      let n : ∀ i : I, A i ⟶ D := fun i ↦
        (injS (singIdx i)).comp (amalgCoproj (mS (singIdx i)) ⟨i, Finset.mem_singleton_self i⟩)
      have hn_eval : ∀ (i : I) (U : Idx) (hiU : (singIdx i).1 ⊆ U.1) (a : A i),
          tr hiU (amalgCoproj (mS (singIdx i)) ⟨i, Finset.mem_singleton_self i⟩ a) =
            amalgCoproj (mS U) ⟨i, hiU (Finset.mem_singleton_self i)⟩ a :=
        fun i _ _ a ↦ amalgDesc_amalgCoproj (mS (singIdx i)) _ _ _
          (⟨i, Finset.mem_singleton_self i⟩ : (singIdx i).1) a
      refine ⟨D, n, fun i a₁ a₂ ha ↦ ?_, fun i j ↦ VarietyAlg.hom_ext fun b ↦ ?_,
        fun i j hij a₁ a₂ ha ↦ ?_⟩
      · obtain ⟨U, hi₁, hi₂, heqU⟩ := Quotient.exact ha
        rw [hn_eval i U hi₁, hn_eval i U hi₂] at heqU
        exact (finset_strong_amalg hbin hm U.1 U.2).1 ⟨i, hi₁ (Finset.mem_singleton_self i)⟩ heqU
      · let U : Idx := ⟨{i, j}, ⟨i, Finset.mem_insert_self i {j}⟩⟩
        have hiU : (singIdx i).1 ⊆ U.1 :=
          Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i _)
        have hjU : (singIdx j).1 ⊆ U.1 := Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
        refine Quotient.sound ⟨U, hiU, hjU, ?_⟩
        rw [hn_eval i U hiU (m i b), hn_eval j U hjU (m j b)]
        exact (amalgCoproj_apply_m (mS U) ⟨i, hiU (Finset.mem_singleton_self i)⟩ b).trans
          (amalgCoproj_apply_m (mS U) ⟨j, hjU (Finset.mem_singleton_self j)⟩ b).symm
      · obtain ⟨U, hiU, hjU, heqU⟩ := Quotient.exact ha
        rw [hn_eval i U hiU, hn_eval j U hjU] at heqU
        have hneU : (⟨i, hiU (Finset.mem_singleton_self i)⟩ : U.1) ≠
            ⟨j, hjU (Finset.mem_singleton_self j)⟩ :=
          fun h ↦ hij (congrArg (Subtype.val : U.1 → I) h)
        exact (finset_strong_amalg hbin hm U.1 U.2).2 hneU a₁ a₂ heqU
    · have : IsEmpty I := not_nonempty_iff.mp hI
      exact ⟨B, isEmptyElim, isEmptyElim, isEmptyElim, fun ⦃i⦄ ↦ isEmptyElim i⟩

/-- **Strong Amalgamation for Convergent Rewriting Varieties**: if `TrsStep R` is confluent over `ℕ`
and `(L, R)` satisfies `(*)`, `(**)`, and `(***)`, then `trsVariety R` satisfies the strong
amalgamation property. -/
theorem hasStrongAmalgamation_trsVariety {R : Set (L.Term ℕ × L.Term ℕ)}
    (hconf : Relation.IsConfluent (TrsStep R (α := ℕ)))
    (hstar : SatisfiesCondStar R)
    (hdstar : SatisfiesCondDoubleStar (trsVariety.{u, w} R))
    (htstar : SatisfiesCondTripleStar R) :
    HasStrongAmalgamation (trsVariety.{u, w} R) := by
  intro I B A m hm
  by_cases hI : Nonempty I
  · refine ⟨amalgFreeProd m, amalgCoproj m, ?_, fun i j ↦
      (amalgCoproj_comp m i).trans (amalgCoproj_comp m j).symm, ?_⟩
    · intro i a₁ a₂ heq
      by_cases hν : Function.Injective (fun c : L.Constants ↦ (c : B))
      · have hatom : atomOf m i a₁ = atomOf m i a₂ :=
          (existsUnique_amalgNormalForm hm hconf hstar hdstar htstar (amalgCoproj m i a₁)).unique
            ⟨isNormalForm_atomOf hstar hm hν i a₁, amalgTermEval_atomOf m i a₁⟩
            ⟨isNormalForm_atomOf hstar hm hν i a₂, (amalgTermEval_atomOf m i a₂).trans heq.symm⟩
        exact atomOf_injective hm hν i hatom
      · have hneC : Nonempty L.Constants := by
          by_contra hempty; rw [not_nonempty_iff] at hempty
          exact hν fun c ↦ IsEmpty.elim hempty c
        obtain ⟨c₀⟩ := hneC
        have hsub : Subsingleton (A i) := by
          rw [← not_nontrivial_iff_subsingleton]; intro hnt
          have hinjA := hdstar ⟨c₀⟩ (A i).toBundled (A i).mem hnt
          refine hν fun c₁ c₂ hc ↦ hinjA ?_
          dsimp only at hc
          change ((c₁ : L.Constants) : A i) = ((c₂ : L.Constants) : A i)
          rw [← HomClass.map_constants (m i) c₁, ← HomClass.map_constants (m i) c₂, hc]
        exact @Subsingleton.elim (A i) hsub a₁ a₂
    · intro i j hij a₁ a₂ heq
      by_cases hν : Function.Injective (fun c : L.Constants ↦ (c : B))
      · have hatom : atomOf m i a₁ = atomOf m j a₂ :=
          (existsUnique_amalgNormalForm hm hconf hstar hdstar htstar (amalgCoproj m i a₁)).unique
            ⟨isNormalForm_atomOf hstar hm hν i a₁, amalgTermEval_atomOf m i a₁⟩
            ⟨isNormalForm_atomOf hstar hm hν j a₂, (amalgTermEval_atomOf m j a₂).trans heq.symm⟩
        exact (amalgIn_eq_amalgIn_iff_of_ne hm hij).mp ((atomOf_eq_atomOf_iff hm hν).mp hatom)
      · have hneC : Nonempty L.Constants := by
          by_contra hempty; rw [not_nonempty_iff] at hempty
          exact hν fun c ↦ IsEmpty.elim hempty c
        obtain ⟨c₀⟩ := hneC
        have hsub : ∀ k : I, Subsingleton (A k) := fun k ↦ by
          rw [← not_nontrivial_iff_subsingleton]; intro hnt
          have hinjA := hdstar ⟨c₀⟩ (A k).toBundled (A k).mem hnt
          refine hν fun c₁ c₂ hc ↦ hinjA ?_
          dsimp only at hc
          change ((c₁ : L.Constants) : A k) = ((c₂ : L.Constants) : A k)
          rw [← HomClass.map_constants (m k) c₁, ← HomClass.map_constants (m k) c₂, hc]
        exact ⟨(c₀ : B), @Subsingleton.elim (A i) (hsub i) _ _,
          @Subsingleton.elim (A j) (hsub j) _ _⟩
  · have : IsEmpty I := not_nonempty_iff.mp hI
    exact ⟨B, isEmptyElim, isEmptyElim, isEmptyElim, fun ⦃i⦄ ↦ isEmptyElim i⟩

/-- Binary strong amalgamation corollary for `trsVariety R`. -/
theorem hasBinaryStrongAmalgamation_trsVariety {R : Set (L.Term ℕ × L.Term ℕ)}
    (hconf : Relation.IsConfluent (TrsStep R (α := ℕ)))
    (hstar : SatisfiesCondStar R)
    (hdstar : SatisfiesCondDoubleStar (trsVariety.{u, w} R))
    (htstar : SatisfiesCondTripleStar R) :
    HasBinaryStrongAmalgamation (trsVariety.{u, w} R) :=
  hasStrongAmalgamation_iff_binary.mp (hasStrongAmalgamation_trsVariety hconf hstar hdstar htstar)

/-- Under binary strong amalgamation, every injective morphism in `VarietyAlg K` is a regular
monomorphism. -/
theorem isRegularMono_of_injective_of_hasBinaryStrongAmalgamation
    {K : Set (Bundled.{max u w} L.Structure)}
    (hSA : HasBinaryStrongAmalgamation K) {B A : VarietyAlg K} (f : B ⟶ A)
    (hf : Function.Injective f) : IsRegularMono f := by
  obtain ⟨D, n₁, n₂, _, _, hcond, hpull⟩ := hSA f f hf hf
  have hex : ∀ a : A, n₁ a = n₂ a → ∃ b : B, f b = a := fun a ha ↦ by
    obtain ⟨b, hb, _⟩ := hpull a a ha; exact ⟨b, hb⟩
  let pre (s : Fork n₁ n₂) (w : s.pt) : B :=
    (hex (s.ι w) (DFunLike.congr_fun s.condition w)).choose
  have hpre (s : Fork n₁ n₂) (w : s.pt) : f (pre s w) = s.ι w :=
    (hex (s.ι w) (DFunLike.congr_fun s.condition w)).choose_spec
  have hlim : IsLimit (Fork.ofι f hcond) :=
    Fork.IsLimit.mk _
      (fun s ↦
        { toFun := pre s
          map_fun' := fun fn ws ↦ hf <| by
            rw [hpre s, HomClass.map_fun s.ι, HomClass.map_fun f]
            exact congrArg (Structure.funMap fn) (funext fun k ↦ (hpre s (ws k)).symm)
          map_rel' := fun r _ _ ↦ IsEmpty.elim inferInstance r })
      (fun s ↦ VarietyAlg.hom_ext (hpre s))
      (fun s l hl ↦ VarietyAlg.hom_ext fun w ↦
        hf ((DFunLike.congr_fun hl w).trans (hpre s w).symm))
  exact ⟨⟨{ Z := D, left := n₁, right := n₂, w := hcond, isLimit := hlim }⟩⟩

/-- Under binary strong amalgamation, a morphism in `VarietyAlg K` is a regular monomorphism iff
its underlying map is injective (equivalently, iff it is a monomorphism). -/
theorem isRegularMono_iff_injective_of_hasBinaryStrongAmalgamation
    {K : Set (Bundled.{max u w} L.Structure)} [IsVariety K]
    (hSA : HasBinaryStrongAmalgamation K) {B A : VarietyAlg K} (f : B ⟶ A) :
    IsRegularMono f ↔ Function.Injective f :=
  ⟨fun _ ↦ injective_of_isRegularMono f,
    isRegularMono_of_injective_of_hasBinaryStrongAmalgamation hSA f⟩

end StrongAmalgamationTheorems

end StrongAmalgamation

/-! ### Gumm–Ursini `0`-Ideals and Congruence / `0`-Ideal Extension Properties -/

section ZeroIdeals

variable {L : FirstOrder.Language.{u, 0}}

/-- A term `p : L.Term (Fin m ⊕ Fin n)` is a Gumm–Ursini `0`-ideal term in a variety `K` relative to
distinguished constant `z : L.Constants` when every `A ∈ K` satisfies `p(x, z, …, z) = z`. -/
def IsZeroIdealTerm (K : Set (Bundled.{max u w} L.Structure)) (z : L.Constants)
    {m n : ℕ} (p : L.Term (Fin m ⊕ Fin n)) : Prop :=
  ∀ A ∈ K, ∀ x : Fin m → A, p.realize (Sum.elim x fun _ ↦ (z : A)) = (z : A)

/-- Definitional expansion of `IsZeroIdealTerm`. -/
theorem isZeroIdealTerm_def (K : Set (Bundled.{max u w} L.Structure)) (z : L.Constants)
    {m n : ℕ} (p : L.Term (Fin m ⊕ Fin n)) :
    IsZeroIdealTerm K z p =
      (∀ A ∈ K, ∀ x : Fin m → A, p.realize (Sum.elim x fun _ ↦ (z : A)) = (z : A)) := rfl

/-- Characterization of `IsZeroIdealTerm`. -/
@[simp, grind =] theorem isZeroIdealTerm_iff {K : Set (Bundled.{max u w} L.Structure)}
    {z : L.Constants} {m n : ℕ} {p : L.Term (Fin m ⊕ Fin n)} :
    IsZeroIdealTerm K z p ↔
      ∀ A ∈ K, ∀ x : Fin m → A, p.realize (Sum.elim x fun _ ↦ (z : A)) = (z : A) := Iff.rfl

/-- A subset `J : Set A` is a Gumm–Ursini `0`-ideal of `A` in `(K, z)` if `J` is closed under all
`0`-ideal terms `p(x, y)` as `x` ranges over `A` and `y` ranges over `J`. -/
def IsZeroIdeal (K : Set (Bundled.{max u w} L.Structure)) (z : L.Constants)
    {A : Type*} [L.Structure A] (J : Set A) : Prop :=
  ∀ {m n : ℕ} (p : L.Term (Fin m ⊕ Fin n)), IsZeroIdealTerm K z p →
    ∀ (x : Fin m → A) (y : Fin n → A), (∀ k, y k ∈ J) → p.realize (Sum.elim x y) ∈ J

/-- Definitional expansion of `IsZeroIdeal`. -/
theorem isZeroIdeal_def (K : Set (Bundled.{max u w} L.Structure)) (z : L.Constants)
    {A : Type*} [L.Structure A] (J : Set A) :
    IsZeroIdeal K z J =
      (∀ {m n : ℕ} (p : L.Term (Fin m ⊕ Fin n)), IsZeroIdealTerm K z p →
        ∀ (x : Fin m → A) (y : Fin n → A), (∀ k, y k ∈ J) → p.realize (Sum.elim x y) ∈ J) := rfl

/-- Characterization of `IsZeroIdeal`. -/
@[simp, grind =] theorem isZeroIdeal_iff {K : Set (Bundled.{max u w} L.Structure)}
    {z : L.Constants} {A : Type*} [L.Structure A] {J : Set A} :
    IsZeroIdeal K z J ↔
      ∀ {m n : ℕ} (p : L.Term (Fin m ⊕ Fin n)), IsZeroIdealTerm K z p →
        ∀ (x : Fin m → A) (y : Fin n → A), (∀ k, y k ∈ J) → p.realize (Sum.elim x y) ∈ J := Iff.rfl

/-- Every Gumm–Ursini `0`-ideal contains `(z : A)` (via the `0`-ideal term `z.term` with
`m = n = 0`). -/
theorem zero_mem_of_isZeroIdeal {K : Set (Bundled.{max u w} L.Structure)} {z : L.Constants}
    {A : Type*} [L.Structure A] {J : Set A} (hJ : IsZeroIdeal K z J) : (z : A) ∈ J := by
  have hz : IsZeroIdealTerm K z (z.term : L.Term (Fin 0 ⊕ Fin 0)) := fun _ _ _ ↦ by simp
  simpa using hJ (z.term : L.Term (Fin 0 ⊕ Fin 0)) hz finZeroElim finZeroElim fun k ↦ Fin.elim0 k

/-- Preimage of a `0`-ideal along an `L`-homomorphism is a `0`-ideal. -/
theorem isZeroIdeal_preimage {K : Set (Bundled.{max u w} L.Structure)} {z : L.Constants}
    {B A : Type*} [L.Structure B] [L.Structure A] (f : B →[L] A) {J : Set A}
    (hJ : IsZeroIdeal K z J) : IsZeroIdeal K z (f ⁻¹' J) := by
  intro m n p hp x y hy
  have hsum : f ∘ Sum.elim x y = Sum.elim (f ∘ x) (f ∘ y) := by
    ext s; rcases s with _ | _ <;> rfl
  change f (p.realize (Sum.elim x y)) ∈ J
  rw [← HomClass.realize_term f, hsum]
  exact hJ p hp (f ∘ x) (f ∘ y) hy

/-- The `z`-congruence class `{a : A | θ a (z : A)}` of a congruence `θ : L.Congruence A`. -/
def zeroClass (z : L.Constants) {A : Type*} [L.Structure A] (θ : L.Congruence A) : Set A :=
  {a : A | θ a (z : A)}

/-- Definitional expansion of `zeroClass`. -/
theorem zeroClass_def (z : L.Constants) {A : Type*} [L.Structure A] (θ : L.Congruence A) :
    zeroClass z θ = {a : A | θ a (z : A)} := rfl

/-- Membership characterization for `zeroClass z θ`. -/
@[simp, grind =] theorem mem_zeroClass_iff {z : L.Constants} {A : Type*} [L.Structure A]
    {θ : L.Congruence A} {a : A} : a ∈ zeroClass z θ ↔ θ a (z : A) := Iff.rfl

/-- For every `A : VarietyAlg K`, the `z`-class `zeroClass z θ` of any congruence `θ` on `A` is a
Gumm–Ursini `0`-ideal. -/
theorem isZeroIdeal_zeroClass (K : Set (Bundled.{max u w} L.Structure)) (z : L.Constants)
    (A : VarietyAlg K) (θ : L.Congruence A) : IsZeroIdeal K z (zeroClass z θ) := by
  intro m n p hp x y hy
  rw [mem_zeroClass_iff, ← θ.quotMk_eq_iff]
  have hy_eq : ∀ k, θ.quotMk (y k) = θ.quotMk (z : A) := fun k ↦ θ.quotMk_eq_iff.mpr (hy k)
  have hsum : θ.quotMk ∘ Sum.elim x y =
      θ.quotMk ∘ Sum.elim x (fun _ ↦ (z : A)) := by
    ext s; rcases s with i | k
    · rfl
    · exact hy_eq k
  rw [← HomClass.realize_term θ.quotMk, hsum, HomClass.realize_term θ.quotMk,
    hp A.toBundled A.mem x]

/-- Compatibility of `zeroClass` with `Congruence.comap` along an `L`-homomorphism. -/
@[simp] theorem zeroClass_comap (z : L.Constants) {B A : Type*} [L.Structure B] [L.Structure A]
    (f : B →[L] A) (θ : L.Congruence A) :
    zeroClass z (θ.comap f) = f ⁻¹' zeroClass z θ := by
  ext b
  simp only [mem_zeroClass_iff, Set.mem_preimage, Congruence.comap_rel, HomClass.map_constants]

/-- A variety `K` is `0`-ideal-determined relative to `z : L.Constants` (in Gumm–Ursini's sense,
i.e. `0`-regular AND every `0`-ideal is the `z`-class of a congruence) when `θ ↦ zeroClass z θ` is
a bijection between congruences on each `A : VarietyAlg K` and `0`-ideals of `A`. -/
def IsZeroIdealDetermined (K : Set (Bundled.{max u w} L.Structure)) (z : L.Constants) : Prop :=
  ∀ A : VarietyAlg K,
    (∀ θ₁ θ₂ : L.Congruence A, zeroClass z θ₁ = zeroClass z θ₂ → θ₁ = θ₂) ∧
    ∀ J : Set A, IsZeroIdeal K z J → ∃ θ : L.Congruence A, zeroClass z θ = J

/-- Definitional expansion of `IsZeroIdealDetermined`. -/
theorem isZeroIdealDetermined_def (K : Set (Bundled.{max u w} L.Structure)) (z : L.Constants) :
    IsZeroIdealDetermined K z =
      (∀ A : VarietyAlg K,
        (∀ θ₁ θ₂ : L.Congruence A, zeroClass z θ₁ = zeroClass z θ₂ → θ₁ = θ₂) ∧
        ∀ J : Set A, IsZeroIdeal K z J → ∃ θ : L.Congruence A, zeroClass z θ = J) := rfl

/-- In a `0`-ideal-determined variety, two congruences on `A : VarietyAlg K` are equal iff their
`z`-classes coincide. -/
theorem congruence_eq_iff_zeroClass_eq_of_isZeroIdealDetermined
    {K : Set (Bundled.{max u w} L.Structure)} {z : L.Constants}
    (hdet : IsZeroIdealDetermined K z) {A : VarietyAlg K} (θ₁ θ₂ : L.Congruence A) :
    θ₁ = θ₂ ↔ zeroClass z θ₁ = zeroClass z θ₂ :=
  ⟨fun h ↦ h ▸ rfl, (hdet A).1 θ₁ θ₂⟩

/-- Congruence Extension Property (CEP) for a variety `K`: every congruence on `B` extends along
every injective morphism `f : B ⟶ A` in `VarietyAlg K` to a congruence on `A`. -/
def HasCongruenceExtension (K : Set (Bundled.{max u w} L.Structure)) : Prop :=
  ∀ ⦃B A : VarietyAlg K⦄ (f : B ⟶ A), Function.Injective f →
    ∀ θB : L.Congruence B, ∃ θA : L.Congruence A, θA.comap f = θB

/-- Definitional expansion of `HasCongruenceExtension`. -/
theorem hasCongruenceExtension_def (K : Set (Bundled.{max u w} L.Structure)) :
    HasCongruenceExtension K =
      (∀ ⦃B A : VarietyAlg K⦄ (f : B ⟶ A), Function.Injective f →
        ∀ θB : L.Congruence B, ∃ θA : L.Congruence A, θA.comap f = θB) := rfl

/-- `0`-Ideal Extension Property for `(K, z)`: every `0`-ideal of `B` is the preimage `f ⁻¹' J` of
a `0`-ideal `J` of `A` along every injective morphism `f : B ⟶ A` in `VarietyAlg K`. -/
def HasZeroIdealExtension (K : Set (Bundled.{max u w} L.Structure)) (z : L.Constants) : Prop :=
  ∀ ⦃B A : VarietyAlg K⦄ (f : B ⟶ A), Function.Injective f →
    ∀ I_B : Set B, IsZeroIdeal K z I_B → ∃ I_A : Set A, IsZeroIdeal K z I_A ∧ f ⁻¹' I_A = I_B

/-- Definitional expansion of `HasZeroIdealExtension`. -/
theorem hasZeroIdealExtension_def (K : Set (Bundled.{max u w} L.Structure)) (z : L.Constants) :
    HasZeroIdealExtension K z =
      (∀ ⦃B A : VarietyAlg K⦄ (f : B ⟶ A), Function.Injective f →
        ∀ I_B : Set B, IsZeroIdeal K z I_B →
          ∃ I_A : Set A, IsZeroIdeal K z I_A ∧ f ⁻¹' I_A = I_B) := rfl

/-- In any `0`-ideal-determined variety `(K, z)`, the congruence extension property holds if and
only if the `0`-ideal extension property holds. -/
theorem hasCongruenceExtension_iff_hasZeroIdealExtension
    {K : Set (Bundled.{max u w} L.Structure)} {z : L.Constants}
    (hdet : IsZeroIdealDetermined K z) :
    HasCongruenceExtension K ↔ HasZeroIdealExtension K z := by
  refine ⟨fun hCEP B A f hf I_B hIB ↦ ?_, fun hIEP B A f hf θB ↦ ?_⟩
  · obtain ⟨θB, rfl⟩ := (hdet B).2 I_B hIB
    obtain ⟨θA, hθA⟩ := hCEP f hf θB
    refine ⟨zeroClass z θA, isZeroIdeal_zeroClass K z A θA, ?_⟩
    rw [← zeroClass_comap, hθA]
  · obtain ⟨I_A, hIA, hpre⟩ := hIEP f hf (zeroClass z θB) (isZeroIdeal_zeroClass K z B θB)
    obtain ⟨θA, rfl⟩ := (hdet A).2 I_A hIA
    refine ⟨θA, (hdet B).1 _ _ ?_⟩
    rw [zeroClass_comap, hpre]

end ZeroIdeals

end Papers.arxiv_2308_04747
