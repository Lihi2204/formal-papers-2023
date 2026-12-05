module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dexter Kozen, Alexandra Silva, "Multisets
   and Distributions", arXiv:2301.10812, https://arxiv.org/abs/2301.10812. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10812.ListDistLaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Basic

/-!
# The Parikh Map `♯ : L ⟶ M` and the Natural Transformation `⊗^M : MF ⟶ FM`

This module formalizes Section 3.2, Section 3.3 (Lemmas `lem:pi` and `lem:otimesdef`), and
Appendix A.2 (Theorem `thm:LLMM`, `main.tex:214-401, 972-1039`) of Dexter Kozen and Alexandra
Silva, *"Multisets and Distributions"* (`arXiv:2301.10812`).

## Main definitions

* `parikh`: the Parikh map `♯_X : List X → (X →₀ ℕ)` counting occurrences of each element.
* `parikhNatTrans`: the epic natural transformation `♯ : L ⟶ M`.
* `parikhMonadHom`: `♯` as a morphism of monads `L ⟶ M` (Theorem `thm:LLMM`).
* `parikhFiber x`: the permutation fiber `S(x) = { y ∈ List X | ♯_X(y) = ♯_X(x) }`.
* `permuteParikhFiber b π`: the coordinate permutation `[a₁, ..., aₙ] ↦ [a_{π(1)}, ..., a_{π(n)}]`
  on `S(b)`.
* `multisetTensorFun` and `multisetTensorNatTrans`: the unique natural transformation
  `⊗^M : M F ⟶ F M` satisfying `⊗^M ∘ ♯ F = F ♯ ∘ ⊗^L`.

## Main results

* `parikh_mu` and `parikh_eta` (Theorem `thm:LLMM`, `main.tex:976-1039`): `♯` commutes with
  monad multiplication and unit.
* `permuteParikhFiber_bijective` (Lemma `lem:pi`, `main.tex:263-282`): every fixed permutation
  `π` on `Fin b.length` induces a bijection `S(b) → S(b)`.
* `existsUnique_multisetTensorNatTrans` (Lemma `lem:otimesdef`, `main.tex:285-401`): existence
  and uniqueness of the natural transformation `⊗^M : M F ⟶ F M` making the Parikh square commute.
-/

public section

namespace Papers.arxiv_2301_10812

open CategoryTheory
open scoped NNReal

universe u

/-! ### The Parikh map `♯ : L ⟶ M` (Section 3.2) -/

/-- The Parikh map `♯_X : List X → (X →₀ ℕ)` mapping a list to the multiset of its elements
(Section 3.2, `main.tex:214-232`). -/
noncomputable def parikh {X : Type u} : List X → (X →₀ ℕ)
  | [] => 0
  | a :: l => Finsupp.single a 1 + parikh l

@[simp]
theorem parikh_nil {X : Type u} : parikh ([] : List X) = 0 := by
  rw [parikh]

theorem parikh_cons {X : Type u} (a : X) (l : List X) :
    parikh (a :: l) = Finsupp.single a 1 + parikh l := by
  rw [parikh]

@[simp]
theorem parikh_singleton {X : Type u} (a : X) : parikh [a] = Finsupp.single a 1 := by
  simp [parikh_cons]

/-- `♯_X` is a monoid homomorphism `(List X, ++, []) → (X →₀ ℕ, +, 0)` (`main.tex:227`). -/
@[simp]
theorem parikh_append {X : Type u} (l₁ l₂ : List X) :
    parikh (l₁ ++ l₂) = parikh l₁ + parikh l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih => simp [parikh_cons, ih, add_assoc]

/-- The Parikh map agrees with `Multiset.toFinsupp ∘ Multiset.ofList`. -/
theorem parikh_eq_toFinsupp {X : Type u} [DecidableEq X] (l : List X) :
    parikh l = (Multiset.ofList l).toFinsupp := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [parikh_cons, ih]
    change Finsupp.single a 1 + (Multiset.ofList l).toFinsupp =
      (a ::ₘ Multiset.ofList l).toFinsupp
    rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]

/-- `parikh l a` equals `List.count a l` (`main.tex:216`). -/
theorem parikh_apply_eq_count {X : Type u} [DecidableEq X] (l : List X) (a : X) :
    parikh l a = l.count a := by
  rw [parikh_eq_toFinsupp, Multiset.toFinsupp_apply, Multiset.coe_count]

/-- Two lists have the same Parikh image iff they are permutations of each other
(`main.tex:254`). -/
theorem parikh_eq_iff_perm {X : Type u} {l₁ l₂ : List X} :
    parikh l₁ = parikh l₂ ↔ l₁.Perm l₂ := by
  classical
  rw [parikh_eq_toFinsupp, parikh_eq_toFinsupp, Multiset.toFinsupp.injective.eq_iff,
    Multiset.coe_eq_coe]

/-- Total multiplicity of `♯_X(l)` equals the length of `l`. -/
@[simp]
theorem parikh_sum_eq_length {X : Type u} (l : List X) :
    (parikh l).sum (fun _ n ↦ n) = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [parikh_cons, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, ih, List.length_cons, add_comm]

/-- Lists with equal Parikh image have the same length. -/
theorem length_eq_of_parikh_eq {X : Type u} {l₁ l₂ : List X} (h : parikh l₁ = parikh l₂) :
    l₁.length = l₂.length := by
  rw [← parikh_sum_eq_length l₁, h, parikh_sum_eq_length l₂]

/-- The Parikh map `♯_X : List X → (X →₀ ℕ)` is surjective (`main.tex:216`). -/
theorem parikh_surjective (X : Type u) : Function.Surjective (@parikh X) := by
  classical
  intro m
  obtain ⟨l, hl⟩ := Quotient.exists_rep (Multiset.toFinsupp.symm m)
  refine ⟨l, ?_⟩
  rw [parikh_eq_toFinsupp]
  have hq : Multiset.ofList l = Multiset.toFinsupp.symm m := hl
  rw [hq, AddEquiv.apply_symm_apply]

/-- Naturality of the Parikh map: `M(h) ∘ ♯_X = ♯_Y ∘ L(h)` (`main.tex:233-244`). -/
theorem mapDomain_parikh {X Y : Type u} (h : X → Y) (l : List X) :
    (parikh l).mapDomain h = parikh (l.map h) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [parikh_cons, List.map_cons, parikh_cons, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      ih]

/-- The Parikh natural transformation `♯ : L ⟶ M` (`main.tex:233-244`). -/
noncomputable def parikhNatTrans :
    listMonad.{u}.toFunctor ⟶ multisetMonad.{u}.toFunctor where
  app X := TypeCat.ofHom parikh
  naturality X Y h := by
    apply ConcreteCategory.hom_ext
    intro l
    exact (mapDomain_parikh h l).symm

theorem parikhNatTrans_app_apply {X : Type u} (l : List X) :
    parikhNatTrans.app X l = parikh l := by
  unfold parikhNatTrans
  rfl

/-- Each component `♯_X : L X ⟶ M X` is an epimorphism in `Type u` (`main.tex:216`). -/
theorem parikhNatTrans_app_epi (X : Type u) : Epi (parikhNatTrans.{u}.app X) :=
  (CategoryTheory.epi_iff_surjective (parikhNatTrans.{u}.app X)).mpr (parikh_surjective X)

/-- `♯ : L ⟶ M` is an epimorphism in the functor category `Type u ⥤ Type u`. -/
theorem parikhNatTrans_epi : Epi parikhNatTrans.{u} := by
  have : ∀ X : Type u, Epi (parikhNatTrans.{u}.app X) := parikhNatTrans_app_epi
  exact NatTrans.epi_of_epi_app parikhNatTrans.{u}

/-! ### Theorem `thm:LLMM`: `♯ : L ⟶ M` is a monad morphism (`main.tex:976-1039`) -/

/-- Elementwise form of the left diagram in Theorem `thm:LLMM`:
`♯_X(μ^L_X(ll)) = μ^M_X(♯_{MX}(L(♯_X)(ll)))` (`main.tex:1006-1030`). -/
theorem parikh_flatten {X : Type u} (ll : List (List X)) :
    parikh ll.flatten = finsuppMul ℕ (parikh (ll.map parikh)) := by
  induction ll with
  | nil => simp
  | cons l ll ih =>
    rw [List.flatten_cons, parikh_append, ih, List.map_cons, parikh_cons, finsuppMul_add,
      finsuppMul_single, one_smul]

/-- **Theorem `thm:LLMM` (left diagram)** (`main.tex:976-991`):
`μ^L ≫ ♯ = (♯ ◫ ♯) ≫ μ^M`. -/
theorem parikh_mu :
    listMonad.{u}.μ ≫ parikhNatTrans.{u} =
      NatTrans.hcomp parikhNatTrans.{u} parikhNatTrans.{u} ≫ multisetMonad.{u}.μ := by
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro (ll : List (List X))
  simp only [NatTrans.comp_app, NatTrans.hcomp_app]
  change parikh (List.flatten ll) =
    finsuppMul ℕ (Finsupp.mapDomain (parikhNatTrans.{u}.app X) (parikh ll))
  have hfun : ⇑(ConcreteCategory.hom (parikhNatTrans.{u}.app X)) = @parikh X :=
    funext parikhNatTrans_app_apply
  rw [hfun]
  exact (parikh_flatten ll).trans (congrArg (finsuppMul ℕ) (mapDomain_parikh parikh ll).symm)

/-- **Theorem `thm:LLMM` (right diagram)** (`main.tex:993-1004`):
`η^L ≫ ♯ = η^M`. -/
theorem parikh_eta :
    listMonad.{u}.η ≫ parikhNatTrans.{u} = multisetMonad.{u}.η := by
  ext X a
  change parikh [a] = Finsupp.single a 1
  exact parikh_singleton a

/-- `♯` as a morphism of monads `(L, μ^L, η^L) ⟶ (M, μ^M, η^M)`
(`main.tex:218-222`, Theorem `thm:LLMM`). -/
noncomputable def parikhMonadHom :
    MonadHom listMonad.{u} multisetMonad.{u} where
  toNatTrans := parikhNatTrans.{u}
  app_η X := by
    apply ConcreteCategory.hom_ext
    intro a
    change parikh [a] = Finsupp.single a 1
    exact parikh_singleton a
  app_μ X := by
    apply ConcreteCategory.hom_ext
    intro ll
    change parikh (List.flatten ll) = finsuppMul ℕ (parikh (List.map parikh ll))
    exact parikh_flatten ll

/-! ### Fibers of `♯` and Lemma `lem:pi` (`main.tex:248-282`) -/

/-- The Parikh fiber `S(x) = { y ∈ List X | ♯_X(y) = ♯_X(x) }` (`main.tex:250-252`). -/
def parikhFiber {X : Type u} (x : List X) : Set (List X) :=
  { y : List X | parikh y = parikh x }

/-- `y ∈ S(x)` iff `y` is a permutation of `x` (`main.tex:254`). -/
theorem mem_parikhFiber_iff_perm {X : Type u} {x y : List X} :
    y ∈ parikhFiber x ↔ y.Perm x :=
  parikh_eq_iff_perm

/-- Every list in `S(x)` has the same length as `x`. -/
theorem length_eq_of_mem_parikhFiber {X : Type u} {x y : List X} (hy : y ∈ parikhFiber x) :
    y.length = x.length :=
  length_eq_of_parikh_eq hy

/-- Reindexing a list `a` of length `n` by a permutation `π` of `Fin n`:
`[a₁, ..., aₙ] ↦ [a_{π(1)}, ..., a_{π(n)}]` (`main.tex:267`). -/
def permuteList {X : Type u} {n : ℕ} (π : Equiv.Perm (Fin n)) (a : List X)
    (ha : a.length = n) : List X :=
  List.ofFn fun i : Fin n ↦ a.get ((π i).cast ha.symm)

@[simp]
theorem length_permuteList {X : Type u} {n : ℕ} (π : Equiv.Perm (Fin n)) (a : List X)
    (ha : a.length = n) : (permuteList π a ha).length = n := by
  simp [permuteList]

private lemma parikh_ofFn {X : Type u} :
    ∀ {n : ℕ} (f : Fin n → X), parikh (List.ofFn f) = ∑ i : Fin n, Finsupp.single (f i) 1
  | 0, _ => by simp
  | n + 1, f => by
    rw [List.ofFn_succ, parikh_cons, parikh_ofFn, Fin.sum_univ_succ]

private lemma list_eq_ofFn_get {X : Type u} {n : ℕ} (a : List X) (ha : a.length = n) :
    a = List.ofFn fun i : Fin n ↦ a.get (i.cast ha.symm) := by
  apply List.ext_getElem
  · simp [ha]
  · intro i h₁ h₂
    simp

/-- Permuting the coordinates of a list preserves its Parikh image. -/
theorem parikh_permuteList {X : Type u} {n : ℕ} (π : Equiv.Perm (Fin n)) (a : List X)
    (ha : a.length = n) : parikh (permuteList π a ha) = parikh a := by
  calc
    parikh (permuteList π a ha)
        = ∑ i : Fin n, Finsupp.single (a.get ((π i).cast ha.symm)) 1 := parikh_ofFn _
    _ = ∑ i : Fin n, Finsupp.single (a.get (i.cast ha.symm)) 1 :=
        Equiv.sum_comp π (fun i : Fin n ↦ Finsupp.single (a.get (i.cast ha.symm)) 1)
    _ = parikh (List.ofFn fun i : Fin n ↦ a.get (i.cast ha.symm)) := (parikh_ofFn _).symm
    _ = parikh a := by rw [← list_eq_ofFn_get a ha]

/-- The permutation action `S(b) → S(b)` induced by a fixed permutation `π` of `Fin b.length`
(Equation `eq:pi`, `main.tex:267`). -/
def permuteParikhFiber {X : Type u} (b : List X) (π : Equiv.Perm (Fin b.length)) :
    parikhFiber b → parikhFiber b :=
  fun y ↦
    ⟨permuteList π y.1 (length_eq_of_mem_parikhFiber y.2), by
      change parikh (permuteList π y.1 _) = parikh b
      rw [parikh_permuteList]
      exact y.2⟩

private lemma permuteList_getElem {X : Type u} {n : ℕ} (π : Equiv.Perm (Fin n)) (a : List X)
    (ha : a.length = n) (i : ℕ) (hi : i < n) :
    (permuteList π a ha)[i]'(by rw [length_permuteList]; exact hi) =
      a[(π ⟨i, hi⟩).val]'(by rw [ha]; exact (π ⟨i, hi⟩).isLt) := by
  simp [permuteList]

private lemma permuteList_comp {X : Type u} {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) (a : List X)
    (ha : a.length = n) :
    permuteList π₁ (permuteList π₂ a ha) (length_permuteList π₂ a ha) =
      permuteList (π₁.trans π₂) a ha := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    have hi : i < n := by rwa [length_permuteList] at h₁
    rw [permuteList_getElem π₁ _ _ i hi, permuteList_getElem π₂ a ha _ (π₁ ⟨i, hi⟩).isLt,
      permuteList_getElem (π₁.trans π₂) a ha i hi]
    rfl

private lemma permuteList_refl {X : Type u} {n : ℕ} (a : List X) (ha : a.length = n) :
    permuteList (Equiv.refl (Fin n)) a ha = a := by
  apply List.ext_getElem
  · simp [ha]
  · intro i h₁ _
    have hi : i < n := by rwa [length_permuteList] at h₁
    rw [permuteList_getElem (Equiv.refl (Fin n)) a ha i hi]
    rfl

/-- **Lemma `lem:pi`** (`main.tex:263-282`):
Let `S = S(b)` for `b = [b₁, ..., bₙ]`. For any fixed permutation `π` on `Fin n`, the map
`[a₁, ..., aₙ] ↦ [a_{π(1)}, ..., a_{π(n)}]` is a bijection `S → S`. -/
theorem permuteParikhFiber_bijective {X : Type u} (b : List X)
    (π : Equiv.Perm (Fin b.length)) :
    Function.Bijective (permuteParikhFiber b π) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨permuteParikhFiber b π⁻¹, ?_, ?_⟩
  · intro y
    apply Subtype.ext
    change permuteList π⁻¹ (permuteList π y.1 (length_eq_of_mem_parikhFiber y.2))
        (length_permuteList π y.1 (length_eq_of_mem_parikhFiber y.2)) = y.1
    rw [permuteList_comp, Equiv.Perm.inv_def, Equiv.symm_trans_self, permuteList_refl]
  · intro y
    apply Subtype.ext
    change permuteList π (permuteList π⁻¹ y.1 (length_eq_of_mem_parikhFiber y.2))
        (length_permuteList π⁻¹ y.1 (length_eq_of_mem_parikhFiber y.2)) = y.1
    rw [permuteList_comp, Equiv.Perm.inv_def, Equiv.self_trans_symm, permuteList_refl]

private def permCons {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 fun i ↦ (σ i).succ
  invFun := Fin.cases 0 fun i ↦ (σ⁻¹ i).succ
  left_inv i := by refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  right_inv i := by refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

private lemma exists_perm_of_list_perm {X : Type u} {y b : List X} (h : y.Perm b) :
    ∃ σ : Equiv.Perm (Fin b.length), y = permuteList σ b rfl := by
  induction h with
  | nil =>
    exact ⟨Equiv.refl _, rfl⟩
  | @cons a l₁ l₂ _ ih =>
    obtain ⟨σ, rfl⟩ := ih
    refine ⟨permCons σ, ?_⟩
    apply List.ext_getElem
    · simp [permuteList]
    · intro i h₁ h₂
      cases i with
      | zero => simp [permuteList, permCons]
      | succ j => simp [permuteList, permCons]
  | @swap x y l =>
    let s : Equiv.Perm (Fin (x :: y :: l).length) :=
      Equiv.swap ⟨0, by simp⟩ ⟨1, by simp⟩
    refine ⟨s, ?_⟩
    apply List.ext_getElem
    · simp [permuteList]
    · intro i h₁ h₂
      have hi : i < (x :: y :: l).length := by rwa [length_permuteList] at h₂
      rw [permuteList_getElem s (x :: y :: l) rfl i hi]
      match i with
      | 0 => simp [s]
      | 1 => simp [s]
      | k + 2 =>
        have hne0 : (⟨k + 2, hi⟩ : Fin (x :: y :: l).length) ≠ ⟨0, by simp⟩ :=
          Fin.ne_of_val_ne (by simp)
        have hne1 : (⟨k + 2, hi⟩ : Fin (x :: y :: l).length) ≠ ⟨1, by simp⟩ :=
          Fin.ne_of_val_ne (by simp)
        have hs : s ⟨k + 2, hi⟩ = ⟨k + 2, hi⟩ := Equiv.swap_apply_of_ne_of_ne hne0 hne1
        rw [hs]
        rfl
  | @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁ ih₂ =>
    obtain ⟨σ₂, rfl⟩ := ih₂
    obtain ⟨σ₁, rfl⟩ := ih₁
    let e : Fin (permuteList σ₂ l₃ rfl).length ≃ Fin l₃.length :=
      finCongr (length_permuteList σ₂ l₃ rfl)
    refine ⟨(e.symm.trans (σ₁.trans e)).trans σ₂, ?_⟩
    rw [← permuteList_comp _ σ₂ l₃ rfl]
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      have hi₁ : i < (permuteList σ₂ l₃ rfl).length := by rwa [length_permuteList] at h₁
      have hi₂ : i < l₃.length := by rwa [length_permuteList] at h₂
      rw [permuteList_getElem σ₁ _ rfl i hi₁,
        permuteList_getElem (e.symm.trans (σ₁.trans e)) _ (length_permuteList σ₂ l₃ rfl) i hi₂]
      rfl

/-- Explicit description of `S(b)` as the set of coordinate permutations of `b`
(`main.tex:260`). -/
theorem mem_parikhFiber_iff_exists_perm {X : Type u} (b y : List X) :
    y ∈ parikhFiber b ↔ ∃ σ : Equiv.Perm (Fin b.length), y = permuteList σ b rfl := by
  constructor
  · intro hy
    exact exists_perm_of_list_perm (mem_parikhFiber_iff_perm.mp hy)
  · rintro ⟨σ, rfl⟩
    exact parikh_permuteList σ b rfl

/-! ### Lemma `lem:otimesdef`: unique natural transformation `⊗^M : MF ⟶ FM` (`main.tex:285-401`) -/

private lemma sum_smul_add_index_aux {α β : Type u} (f₁ f₂ : α →₀ ℝ≥0) (k : α → β →₀ ℝ≥0) :
    ((f₁ + f₂).sum fun a r ↦ r • k a) =
      (f₁.sum fun a r ↦ r • k a) + (f₂.sum fun a r ↦ r • k a) :=
  Finsupp.sum_add_index' (h := fun a r ↦ r • k a)
    (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

private lemma mapDomain_sum_smul_aux {α β γ : Type u} (h : β → γ) (f : α →₀ ℝ≥0)
    (k : α → β →₀ ℝ≥0) :
    (f.sum fun a r ↦ r • k a).mapDomain h = f.sum fun a r ↦ r • (k a).mapDomain h := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ =>
    rw [sum_smul_add_index_aux, Finsupp.mapDomain_add, ih₁, ih₂, sum_smul_add_index_aux]
  | single a r =>
    simp [Finsupp.mapDomain_smul]

private lemma mapDomain_parikh_listTensor_cons {X : Type u} (f : X →₀ ℝ≥0)
    (fs : List (X →₀ ℝ≥0)) :
    (listTensor (f :: fs)).mapDomain parikh =
      f.sum fun a r ↦ r • ((listTensor fs).mapDomain parikh).mapDomain
        (Finsupp.single a 1 + ·) := by
  rw [listTensor_cons, mapDomain_sum_smul_aux]
  refine Finsupp.sum_congr fun a _ ↦ ?_
  rw [← Finsupp.mapDomain_comp]
  have hcomp : (parikh ∘ (a :: ·)) = ((Finsupp.single a 1 + ·) ∘ parikh) := by
    funext l
    exact parikh_cons a l
  rw [hcomp, Finsupp.mapDomain_comp]

/-- `F(♯_X) ∘ ⊗^L_X` is invariant under permutations of the input list
(`main.tex:316-334`). -/
theorem mapDomain_parikh_listTensor_of_perm {X : Type u} {fs₁ fs₂ : List (X →₀ ℝ≥0)}
    (h : fs₁.Perm fs₂) :
    (listTensor fs₁).mapDomain parikh = (listTensor fs₂).mapDomain parikh := by
  induction h with
  | nil => rfl
  | cons f _ ih =>
    rw [mapDomain_parikh_listTensor_cons, mapDomain_parikh_listTensor_cons, ih]
  | swap f₂ f₁ fs =>
    rw [mapDomain_parikh_listTensor_cons, mapDomain_parikh_listTensor_cons,
      mapDomain_parikh_listTensor_cons, mapDomain_parikh_listTensor_cons]
    have hexpand : ∀ (g₁ g₂ : X →₀ ℝ≥0),
        (g₁.sum fun a₁ r₁ ↦ r₁ • (g₂.sum fun a₂ r₂ ↦
          r₂ • ((listTensor fs).mapDomain parikh).mapDomain
            (Finsupp.single a₂ 1 + ·)).mapDomain (Finsupp.single a₁ 1 + ·)) =
        g₁.sum fun a₁ r₁ ↦ g₂.sum fun a₂ r₂ ↦
          (r₁ * r₂) • ((listTensor fs).mapDomain parikh).mapDomain
            (fun m ↦ Finsupp.single a₁ 1 + Finsupp.single a₂ 1 + m) := by
      intro g₁ g₂
      refine Finsupp.sum_congr fun a₁ r₁ ↦ ?_
      rw [mapDomain_sum_smul_aux]
      simp only [Finsupp.sum, Finset.smul_sum, mul_smul]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      rw [← Finsupp.mapDomain_comp]
      congr 2
      apply congrArg (fun t ↦ ((listTensor fs).mapDomain parikh).mapDomain t)
      funext m
      exact (add_assoc _ _ _).symm
    rw [hexpand f₁ f₂, hexpand f₂ f₁, Finsupp.sum_comm]
    refine Finsupp.sum_congr fun a₁ _ ↦ Finsupp.sum_congr fun a₂ _ ↦ ?_
    rw [mul_comm (f₁ a₂) (f₂ a₁)]
    congr 1
    apply congrArg (fun t ↦ ((listTensor fs).mapDomain parikh).mapDomain t)
    funext m
    rw [add_comm (Finsupp.single a₂ 1) (Finsupp.single a₁ 1)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The map `⊗^M_X : M F X → F M X` defined on `m = ♯_{FX}(fs)` by `F(♯_X)(⊗^L_X(fs))`
(Section 3.3, Lemma `lem:otimesdef`, `main.tex:310-342`). -/
noncomputable def multisetTensorFun {X : Type u} (m : (X →₀ ℝ≥0) →₀ ℕ) : (X →₀ ℕ) →₀ ℝ≥0 :=
  (listTensor (parikh_surjective (X →₀ ℝ≥0) m).choose).mapDomain parikh

/-- Defining equation of `⊗^M_X`: `⊗^M_X(♯_{FX}(fs)) = F(♯_X)(⊗^L_X(fs))`
(`main.tex:336-342`). -/
theorem multisetTensorFun_parikh {X : Type u} (fs : List (X →₀ ℝ≥0)) :
    multisetTensorFun (parikh fs) = (listTensor fs).mapDomain parikh := by
  unfold multisetTensorFun
  apply mapDomain_parikh_listTensor_of_perm
  rw [← parikh_eq_iff_perm]
  exact (parikh_surjective (X →₀ ℝ≥0) (parikh fs)).choose_spec

/-- Explicit fiber-sum formula matching `main.tex:312-314`:
`⊗^M_X(♯_{FX}([f₁, ..., fₙ]))(y) = ∑_{a ∈ supp(⊗^L(fs)), ♯_X(a) = y} ∏ i, fᵢ(aᵢ)`. -/
theorem multisetTensorFun_parikh_apply {X : Type u} [DecidableEq X] (fs : List (X →₀ ℝ≥0))
    (y : X →₀ ℕ) :
    multisetTensorFun (parikh fs) y =
      ∑ a ∈ (listTensor fs).support with parikh a = y, listTensor fs a := by
  rw [multisetTensorFun_parikh, Finsupp.mapDomain_apply, Finsupp.sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finsupp.single_apply]

/-- `⊗^M_X(♯_{FX}(fs))` vanishes on multisets `y` whose cardinality differs from `fs.length`
(`main.tex:315, 334`). -/
theorem multisetTensorFun_parikh_apply_eq_zero_of_ne {X : Type u} (fs : List (X →₀ ℝ≥0))
    (y : X →₀ ℕ) (hy : y.sum (fun _ n ↦ n) ≠ fs.length) :
    multisetTensorFun (parikh fs) y = 0 := by
  classical
  rw [multisetTensorFun_parikh_apply]
  apply Finset.sum_eq_zero
  intro a ha
  rw [Finset.mem_filter] at ha
  obtain ⟨hl, _⟩ := (mem_support_listTensor_iff fs a).mp ha.1
  have hlen : y.sum (fun _ n ↦ n) = fs.length := by
    rw [← ha.2, parikh_sum_eq_length, hl]
  exact absurd hlen hy

/-- Naturality of `multisetTensorFun` via the cubical diagram of Figure 2
(`main.tex:344-400`). -/
theorem mapDomain_multisetTensorFun {X Y : Type u} (h : X → Y) (m : (X →₀ ℝ≥0) →₀ ℕ) :
    (multisetTensorFun m).mapDomain (Finsupp.mapDomain h) =
      multisetTensorFun (m.mapDomain (Finsupp.mapDomain h)) := by
  obtain ⟨fs, rfl⟩ := parikh_surjective (X →₀ ℝ≥0) m
  calc
    (multisetTensorFun (parikh fs)).mapDomain (Finsupp.mapDomain h)
        = ((listTensor fs).mapDomain parikh).mapDomain (Finsupp.mapDomain h) := by
          rw [multisetTensorFun_parikh]
    _ = ((listTensor fs).mapDomain (List.map h)).mapDomain parikh := by
          rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
          congr 1
          funext l
          exact mapDomain_parikh h l
    _ = (listTensor (fs.map (Finsupp.mapDomain h))).mapDomain parikh := by
          rw [mapDomain_listTensor]
    _ = multisetTensorFun (parikh (fs.map (Finsupp.mapDomain h))) :=
          (multisetTensorFun_parikh _).symm
    _ = multisetTensorFun ((parikh fs).mapDomain (Finsupp.mapDomain h)) := by
          rw [mapDomain_parikh]

/-- The natural transformation `⊗^M : M F ⟶ F M` (Lemma `lem:otimesdef`). -/
noncomputable def multisetTensorNatTrans :
    nnrealFinsuppMonad.{u}.toFunctor ⋙ multisetMonad.{u}.toFunctor ⟶
      multisetMonad.{u}.toFunctor ⋙ nnrealFinsuppMonad.{u}.toFunctor where
  app X := TypeCat.ofHom multisetTensorFun
  naturality X Y h := by
    apply ConcreteCategory.hom_ext
    intro m
    exact (mapDomain_multisetTensorFun h m).symm

theorem multisetTensorNatTrans_app_apply {X : Type u} (m : (X →₀ ℝ≥0) →₀ ℕ) :
    multisetTensorNatTrans.app X m = multisetTensorFun m := by
  unfold multisetTensorNatTrans
  rfl

/-- The defining commutative square `eq:otimesdef` (`main.tex:288-303`):
`(♯ F) ≫ ⊗^M = ⊗^L ≫ (F ♯)`. -/
theorem parikh_multisetTensorNatTrans :
    Functor.whiskerLeft nnrealFinsuppMonad.{u}.toFunctor parikhNatTrans.{u} ≫
        multisetTensorNatTrans.{u} =
      listTensorNatTrans.{u} ≫
        Functor.whiskerRight parikhNatTrans.{u} nnrealFinsuppMonad.{u}.toFunctor := by
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro (fs : List (X →₀ ℝ≥0))
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  have hL : (parikhNatTrans.{u}.app (X →₀ ℝ≥0) ≫ multisetTensorNatTrans.{u}.app X) fs =
      multisetTensorFun (parikh fs) := by
    change multisetTensorNatTrans.{u}.app X (parikhNatTrans.{u}.app (X →₀ ℝ≥0) fs) = _
    rw [parikhNatTrans_app_apply, multisetTensorNatTrans_app_apply]
  have hR : (listTensorNatTrans.{u}.app X ≫
      nnrealFinsuppMonad.{u}.map (parikhNatTrans.{u}.app X)) fs =
      (listTensor fs).mapDomain parikh := by
    change (listTensorNatTrans.{u}.app X fs).mapDomain (parikhNatTrans.{u}.app X) = _
    rw [listTensorNatTrans_app_apply]
    exact congrArg (fun f ↦ (listTensor fs).mapDomain f) (funext parikhNatTrans_app_apply)
  exact hL.trans ((multisetTensorFun_parikh fs).trans hR.symm)

/-- **Lemma `lem:otimesdef`** (`main.tex:285-401`):
There is a unique natural transformation `⊗^M : M F ⟶ F M` such that
`(♯ F) ≫ ⊗^M = ⊗^L ≫ (F ♯)`. -/
theorem existsUnique_multisetTensorNatTrans :
    ∃! τ : nnrealFinsuppMonad.{u}.toFunctor ⋙ multisetMonad.{u}.toFunctor ⟶
        multisetMonad.{u}.toFunctor ⋙ nnrealFinsuppMonad.{u}.toFunctor,
      Functor.whiskerLeft nnrealFinsuppMonad.{u}.toFunctor parikhNatTrans.{u} ≫ τ =
        listTensorNatTrans.{u} ≫
          Functor.whiskerRight parikhNatTrans.{u} nnrealFinsuppMonad.{u}.toFunctor := by
  refine ⟨multisetTensorNatTrans.{u}, parikh_multisetTensorNatTrans.{u}, ?_⟩
  intro τ hτ
  have : ∀ X : Type u,
      Epi ((Functor.whiskerLeft nnrealFinsuppMonad.{u}.toFunctor parikhNatTrans.{u}).app X) :=
    fun X ↦ parikhNatTrans_app_epi (nnrealFinsuppMonad.{u}.obj X)
  have : Epi (Functor.whiskerLeft nnrealFinsuppMonad.{u}.toFunctor parikhNatTrans.{u}) :=
    NatTrans.epi_of_epi_app _
  exact (cancel_epi (Functor.whiskerLeft nnrealFinsuppMonad.{u}.toFunctor parikhNatTrans.{u})).mp
    (hτ.trans parikh_multisetTensorNatTrans.{u}.symm)

end Papers.arxiv_2301_10812
