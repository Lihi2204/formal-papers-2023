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

public import Papers.arxiv_2301_10812.Monads
import Mathlib.Algebra.BigOperators.Fin

/-!
# Distributive Law for Lists over Distributions (`⊗^L : LF ⟶ FL`)

This module formalizes Section 3.1 and Appendix A.1 (`sec:distribL`, Theorem `thm:LF`,
`main.tex:124-213, 852-970`) of Dexter Kozen and Alexandra Silva, *"Multisets and Distributions"*
(`arXiv:2301.10812`).

## Main definitions

* `listTensor`: the map `⊗^L_X : L F X → F L X` sending `[f₁, ..., fₙ]` to the product function
  `[a₁, ..., aₙ] ↦ ∏ i, fᵢ(aᵢ)` (and `0` on lists of length `≠ n`).
* `listTensorNatTrans`: the natural transformation `⊗^L : L F ⟶ F L`.
* `listDistTensor`: the specialization `⊗^L_X : L D X → D L X` to finite distributions.

## Main results

* `listTensor_apply`: closed-form formula `⊗^L_X([f₁, ..., fₙ])([a₁, ..., aₘ]) = ∏ i, fᵢ(aᵢ)`
  when `m = n` and `0` otherwise (`main.tex:128-132`).
* `mem_support_listTensor_iff`: support characterization
  `supp (⊗^L_X([f₁, ..., fₙ])) = ∏ i, supp fᵢ` (`main.tex:141`).
* `listDistributiveLaw` (Theorem `thm:LF`): `⊗^L : L F ⟶ F L` is a distributive law for
  `(L, μ^L, η^L)` over `(F, μ^F, η^F)`.
* `listDistDistributiveLaw`: specialization of `⊗^L` to a distributive law `L D ⟶ D L`
  (`main.tex:206-210`).
-/

public section

namespace Papers.arxiv_2301_10812

open CategoryTheory
open scoped NNReal

universe u

/-! ### Helper lemmas for `Finsupp.sum` with scalar multiplication -/

private lemma sum_smul_add_index {α β : Type u} (f₁ f₂ : α →₀ ℝ≥0) (k : α → β →₀ ℝ≥0) :
    ((f₁ + f₂).sum fun a r ↦ r • k a) =
      (f₁.sum fun a r ↦ r • k a) + (f₂.sum fun a r ↦ r • k a) :=
  Finsupp.sum_add_index' (h := fun a r ↦ r • k a)
    (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

private lemma sum_smul_single_index {α β : Type u} (a : α) (r : ℝ≥0) (k : α → β →₀ ℝ≥0) :
    ((Finsupp.single a r).sum fun x s ↦ s • k x) = r • k a :=
  Finsupp.sum_single_index (h := fun x s ↦ s • k x) (zero_smul _ _)

private lemma sum_smul_mapDomain_index {α β γ : Type u} (h : α → γ) (f : α →₀ ℝ≥0)
    (k : γ → β →₀ ℝ≥0) :
    ((f.mapDomain h).sum fun c r ↦ r • k c) = f.sum fun a r ↦ r • k (h a) :=
  Finsupp.sum_mapDomain_index (h := fun c r ↦ r • k c) (fun _ ↦ zero_smul _ _)
    (fun _ _ _ ↦ add_smul _ _ _)

private lemma sum_smul_smul_index {α β : Type u} (c : ℝ≥0) (f : α →₀ ℝ≥0) (k : α → β →₀ ℝ≥0) :
    ((c • f).sum fun a r ↦ r • k a) = f.sum fun a r ↦ (c * r) • k a :=
  Finsupp.sum_smul_index (h := fun a r ↦ r • k a) (fun _ ↦ zero_smul _ _)

private lemma smul_sum_smul {α β : Type u} (c : ℝ≥0) (f : α →₀ ℝ≥0) (k : α → β →₀ ℝ≥0) :
    c • (f.sum fun a r ↦ r • k a) = f.sum fun a r ↦ (c * r) • k a := by
  simp only [Finsupp.sum, Finset.smul_sum, mul_smul]

private lemma mapDomain_sum_smul {α β γ : Type u} (h : β → γ) (f : α →₀ ℝ≥0)
    (k : α → β →₀ ℝ≥0) :
    (f.sum fun a r ↦ r • k a).mapDomain h = f.sum fun a r ↦ r • (k a).mapDomain h := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ =>
    rw [sum_smul_add_index, Finsupp.mapDomain_add, ih₁, ih₂, sum_smul_add_index]
  | single a r =>
    simp [Finsupp.mapDomain_smul]

/-! ### Definition and basic properties of `⊗^L` -/

/-- The map `⊗^L_X : List (X →₀ ℝ≥0) → (List X →₀ ℝ≥0)` sending `[f₁, ..., fₙ]` to the
independent product distribution on lists of length `n` (Section 3.1, `main.tex:126-141`). -/
noncomputable def listTensor {X : Type u} : List (X →₀ ℝ≥0) → (List X →₀ ℝ≥0)
  | [] => Finsupp.single [] 1
  | f :: fs => f.sum fun a r ↦ r • (listTensor fs).mapDomain (a :: ·)

@[simp]
theorem listTensor_nil {X : Type u} :
    listTensor ([] : List (X →₀ ℝ≥0)) = Finsupp.single [] 1 := by
  rw [listTensor]

theorem listTensor_cons {X : Type u} (f : X →₀ ℝ≥0) (fs : List (X →₀ ℝ≥0)) :
    listTensor (f :: fs) = f.sum fun a r ↦ r • (listTensor fs).mapDomain (a :: ·) := by
  rw [listTensor]

private lemma mapDomain_cons_apply_nil {X : Type u} (a : X) (g : List X →₀ ℝ≥0) :
    g.mapDomain (a :: ·) [] = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨_, h⟩
  exact List.cons_ne_nil _ _ h

private lemma mapDomain_cons_apply_cons {X : Type u} [DecidableEq X] (a b : X) (bs : List X)
    (g : List X →₀ ℝ≥0) :
    g.mapDomain (a :: ·) (b :: bs) = if a = b then g bs else 0 := by
  split_ifs with hab
  · subst hab
    exact Finsupp.mapDomain_apply' Set.univ g (Set.subset_univ _)
      (fun _ _ _ _ h ↦ (List.cons.inj h).2) (Set.mem_univ bs)
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨_, h⟩
    exact hab (List.cons.inj h).1

@[simp]
theorem listTensor_cons_apply_nil {X : Type u} (f : X →₀ ℝ≥0) (fs : List (X →₀ ℝ≥0)) :
    listTensor (f :: fs) [] = 0 := by
  rw [listTensor_cons, Finsupp.sum_apply]
  simp [mapDomain_cons_apply_nil]

@[simp]
theorem listTensor_cons_apply_cons {X : Type u} (f : X →₀ ℝ≥0) (fs : List (X →₀ ℝ≥0))
    (a : X) (as : List X) :
    listTensor (f :: fs) (a :: as) = f a * listTensor fs as := by
  classical
  simp only [listTensor_cons, Finsupp.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    mapDomain_cons_apply_cons, mul_ite, mul_zero]
  rw [Finsupp.sum_ite_eq']
  split_ifs with ha
  · rfl
  · rw [Finsupp.notMem_support_iff.mp ha, zero_mul]

/-- Closed-form evaluation formula for `⊗^L_X([f₁, ..., fₙ])([a₁, ..., aₘ])`
(`main.tex:128-132`). -/
theorem listTensor_apply {X : Type u} (fs : List (X →₀ ℝ≥0)) (l : List X) :
    listTensor fs l =
      if h : l.length = fs.length then
        ∏ i : Fin fs.length, (fs.get i) (l.get (i.cast h.symm))
      else 0 := by
  induction fs generalizing l with
  | nil =>
    cases l with
    | nil => simp
    | cons a as =>
      simp only [listTensor_nil, List.length_cons, List.length_nil, Nat.add_one_ne_zero,
        ↓reduceDIte]
      exact Finsupp.single_eq_of_ne (List.cons_ne_nil a as)
  | cons f fs ih =>
    cases l with
    | nil => simp
    | cons a as =>
      rw [listTensor_cons_apply_cons, ih as]
      simp only [List.length_cons, Nat.add_right_cancel_iff]
      split_ifs with h
      · rw [Fin.prod_univ_succ]
        rfl
      · simp

/-- Support characterization: `supp (⊗^L_X([f₁, ..., fₙ])) = ∏ i, supp fᵢ` (`main.tex:141`). -/
theorem mem_support_listTensor_iff {X : Type u} (fs : List (X →₀ ℝ≥0)) (l : List X) :
    l ∈ (listTensor fs).support ↔
      ∃ h : l.length = fs.length,
        ∀ i : Fin fs.length, l.get (i.cast h.symm) ∈ (fs.get i).support := by
  rw [Finsupp.mem_support_iff, listTensor_apply]
  split_ifs with h
  · rw [Finset.prod_ne_zero_iff]
    constructor
    · intro hp
      exact ⟨h, fun i ↦ Finsupp.mem_support_iff.mpr (hp i (Finset.mem_univ i))⟩
    · rintro ⟨_, hp⟩ i _
      exact Finsupp.mem_support_iff.mp (hp i)
  · constructor
    · intro hne; exact absurd rfl hne
    · rintro ⟨hl, _⟩; exact absurd hl h

/-- The total weight of `⊗^L_X([f₁, ..., fₙ])` equals `∏ i, |fᵢ|`. -/
theorem totalWeight_listTensor {X : Type u} (fs : List (X →₀ ℝ≥0)) :
    totalWeight (listTensor fs) = (fs.map totalWeight).prod := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    rw [listTensor_cons, List.map_cons, List.prod_cons, ← ih]
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ =>
      rw [sum_smul_add_index, totalWeight_add, ih₁, ih₂, totalWeight_add, add_mul]
    | single a r => simp

/-! ### Naturality and the four distributive law axioms -/

/-- Naturality of `listTensor` (`main.tex:858-910`). -/
theorem mapDomain_listTensor {X Y : Type u} (h : X → Y) (fs : List (X →₀ ℝ≥0)) :
    (listTensor fs).mapDomain (List.map h) = listTensor (fs.map (Finsupp.mapDomain h)) := by
  induction fs with
  | nil => simp [Finsupp.mapDomain_single]
  | cons f fs ih =>
    rw [listTensor_cons, List.map_cons, listTensor_cons, mapDomain_sum_smul,
      sum_smul_mapDomain_index]
    refine Finsupp.sum_congr fun a _ ↦ ?_
    rw [← Finsupp.mapDomain_comp]
    have hcomp : (List.map h ∘ (a :: ·)) = ((h a :: ·) ∘ List.map h) := rfl
    rw [hcomp, Finsupp.mapDomain_comp, ih]

/-- Behavior of `listTensor` on list concatenation `fs ++ gs`. -/
theorem listTensor_append {X : Type u} (fs gs : List (X →₀ ℝ≥0)) :
    listTensor (fs ++ gs) =
      (listTensor fs).sum fun xs r ↦ r • (listTensor gs).mapDomain (xs ++ ·) := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    rw [List.cons_append, listTensor_cons, ih, listTensor_cons]
    have hR : (f.sum fun a r ↦ r • (listTensor fs).mapDomain (a :: ·)).sum
        (fun xs s ↦ s • (listTensor gs).mapDomain (xs ++ ·)) =
        f.sum fun a r ↦ (r • (listTensor fs).mapDomain (a :: ·)).sum
          (fun xs s ↦ s • (listTensor gs).mapDomain (xs ++ ·)) :=
      Finsupp.sum_sum_index (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)
    rw [hR]
    refine Finsupp.sum_congr fun a r ↦ ?_
    rw [mapDomain_sum_smul, smul_sum_smul, sum_smul_smul_index,
      Finsupp.sum_mapDomain_index (h := fun xs s ↦ (f a * s) • (listTensor gs).mapDomain (xs ++ ·))
        (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add, add_smul])]
    refine Finsupp.sum_congr fun xs s ↦ ?_
    rw [← Finsupp.mapDomain_comp]
    rfl

/-- Bottom-right triangle of Figure 1: `⊗^L_X([f]) = F(η^L_X)(f)` (`main.tex:914-916`). -/
theorem listTensor_singleton {X : Type u} (f : X →₀ ℝ≥0) :
    listTensor [f] = f.mapDomain (fun a ↦ [a]) := by
  rw [listTensor_cons, listTensor_nil]
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ =>
    rw [sum_smul_add_index, ih₁, ih₂, Finsupp.mapDomain_add]
  | single a r =>
    simp [Finsupp.mapDomain_single]

/-- Top-right triangle of Figure 1: `⊗^L_X(L(η^F_X)(l)) = η^F_{LX}(l)` (`main.tex:919-926`). -/
theorem listTensor_map_single {X : Type u} (l : List X) :
    listTensor (l.map fun a ↦ Finsupp.single a (1 : ℝ≥0)) = Finsupp.single l 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, listTensor_cons, ih]
    simp [Finsupp.mapDomain_single]

/-- Top-left pentagon of Figure 1: `F(μ^L_X)(⊗^L_{LX}(L(⊗^L_X)(fss))) = ⊗^L_X(μ^L_{FX}(fss))`
(`main.tex:929-943`). -/
theorem listTensor_mul_left {X : Type u} (fss : List (List (X →₀ ℝ≥0))) :
    (listTensor (fss.map listTensor)).mapDomain List.flatten = listTensor fss.flatten := by
  induction fss with
  | nil => simp [Finsupp.mapDomain_single]
  | cons fs fss ih =>
    rw [List.map_cons, listTensor_cons, List.flatten_cons, listTensor_append, mapDomain_sum_smul]
    refine Finsupp.sum_congr fun xs _ ↦ ?_
    rw [← Finsupp.mapDomain_comp]
    have hcomp : (List.flatten ∘ (xs :: ·)) = ((xs ++ ·) ∘ List.flatten) := rfl
    rw [hcomp, Finsupp.mapDomain_comp, ih]

private lemma finsuppMul_mapDomain_listTensor_cons {X : Type u} (g : X →₀ ℝ≥0)
    (h : List (X →₀ ℝ≥0) →₀ ℝ≥0) :
    finsuppMul ℝ≥0 (h.mapDomain fun gs ↦ listTensor (g :: gs)) =
      g.sum fun a s ↦ s • (finsuppMul ℝ≥0 (h.mapDomain listTensor)).mapDomain (a :: ·) := by
  induction h using Finsupp.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ =>
    rw [Finsupp.mapDomain_add, finsuppMul_add, ih₁, ih₂,
      Finsupp.mapDomain_add, finsuppMul_add]
    have hadd : (g.sum fun a s ↦ s • (finsuppMul ℝ≥0 (h₁.mapDomain listTensor) +
        finsuppMul ℝ≥0 (h₂.mapDomain listTensor)).mapDomain (a :: ·)) =
        (g.sum fun a s ↦ s • (finsuppMul ℝ≥0 (h₁.mapDomain listTensor)).mapDomain (a :: ·)) +
        (g.sum fun a s ↦ s • (finsuppMul ℝ≥0 (h₂.mapDomain listTensor)).mapDomain (a :: ·)) := by
      simp only [Finsupp.mapDomain_add, smul_add, Finsupp.sum_add]
    exact hadd.symm
  | single gs t =>
    simp only [Finsupp.mapDomain_single, finsuppMul_single, listTensor_cons,
      Finsupp.mapDomain_smul, smul_sum_smul]
    refine Finsupp.sum_congr fun a s ↦ ?_
    rw [mul_comm, mul_smul]

private lemma sum_smul_sum_smul {α β : Type u} (F : (α →₀ ℝ≥0) →₀ ℝ≥0)
    (k : α → β →₀ ℝ≥0) :
    F.sum (fun g r ↦ r • (g.sum fun a s ↦ s • k a)) =
      (finsuppMul ℝ≥0 F).sum fun a s ↦ s • k a := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F₁ F₂ ih₁ ih₂ =>
    rw [sum_smul_add_index, ih₁, ih₂, finsuppMul_add, sum_smul_add_index]
  | single g r =>
    rw [sum_smul_single_index, finsuppMul_single, sum_smul_smul_index, smul_sum_smul]

/-- Bottom-left pentagon of Figure 1: `μ^F_{LX}(F(⊗^L_X)(⊗^L_{FX}(ff))) = ⊗^L_X(L(μ^F_X)(ff))`
(`main.tex:945-969`). -/
theorem listTensor_mul_right {X : Type u} (ff : List ((X →₀ ℝ≥0) →₀ ℝ≥0)) :
    finsuppMul ℝ≥0 ((listTensor ff).mapDomain listTensor) =
      listTensor (ff.map (finsuppMul ℝ≥0)) := by
  induction ff with
  | nil => simp [Finsupp.mapDomain_single]
  | cons F ff ih =>
    rw [List.map_cons, listTensor_cons, listTensor_cons, mapDomain_sum_smul]
    have hmul : finsuppMul ℝ≥0 (F.sum fun g r ↦
        r • ((listTensor ff).mapDomain (g :: ·)).mapDomain listTensor) =
        F.sum fun g r ↦ r • finsuppMul ℝ≥0 ((listTensor ff).mapDomain (fun gs ↦
          listTensor (g :: gs))) := by
      induction F using Finsupp.induction_linear with
      | zero => simp
      | add F₁ F₂ ih₁ ih₂ =>
        rw [sum_smul_add_index, finsuppMul_add, ih₁, ih₂, sum_smul_add_index]
      | single g r =>
        rw [sum_smul_single_index, sum_smul_single_index, finsuppMul_smul,
          ← Finsupp.mapDomain_comp]
        rfl
    rw [hmul]
    have hstep : (F.sum fun g r ↦ r • finsuppMul ℝ≥0 ((listTensor ff).mapDomain (fun gs ↦
        listTensor (g :: gs)))) =
        F.sum fun g r ↦ r • (g.sum fun a s ↦
          s • (listTensor (ff.map (finsuppMul ℝ≥0))).mapDomain (a :: ·)) := by
      refine Finsupp.sum_congr fun g _ ↦ ?_
      rw [finsuppMul_mapDomain_listTensor_cons, ih]
    rw [hstep, sum_smul_sum_smul]

/-! ### Theorem `thm:LF`: `⊗^L : LF ⟶ FL` is a distributive law -/

/-- The natural transformation `⊗^L : L F ⟶ F L` (Section 3.1, Appendix A.1). -/
noncomputable def listTensorNatTrans :
    nnrealFinsuppMonad.{u}.toFunctor ⋙ listMonad.{u}.toFunctor ⟶
      listMonad.{u}.toFunctor ⋙ nnrealFinsuppMonad.{u}.toFunctor where
  app X := TypeCat.ofHom listTensor
  naturality X Y h := by
    apply ConcreteCategory.hom_ext
    intro fs
    exact (mapDomain_listTensor h fs).symm

theorem listTensorNatTrans_app_apply {X : Type u} (fs : List (X →₀ ℝ≥0)) :
    listTensorNatTrans.app X fs = listTensor fs := by
  unfold listTensorNatTrans
  rfl

/-- **Theorem `thm:LF`** (`main.tex:143-204`, proved in Appendix A.1 `main.tex:857-970`):
`⊗^L : L F ⟶ F L` is a distributive law for the list monad `(L, μ^L, η^L)` over
`(F, μ^F, η^F)`. -/
noncomputable def listDistributiveLaw :
    DistributiveLaw listMonad.{u} nnrealFinsuppMonad.{u} where
  hom := listTensorNatTrans
  mul_left X := by
    apply ConcreteCategory.hom_ext
    intro fss
    exact listTensor_mul_left fss
  unit_right X := by
    apply ConcreteCategory.hom_ext
    intro l
    exact listTensor_map_single l
  mul_right X := by
    apply ConcreteCategory.hom_ext
    intro ff
    exact listTensor_mul_right ff
  unit_left X := by
    apply ConcreteCategory.hom_ext
    intro f
    exact listTensor_singleton f

@[simp]
theorem listDistributiveLaw_hom :
    listDistributiveLaw.{u}.hom = listTensorNatTrans.{u} := by
  unfold listDistributiveLaw
  rfl

/-! ### Specialization to finite distributions `⊗^L : LD ⟶ DL` (`main.tex:206-210`) -/

/-- The restriction of `⊗^L_X` to lists of finite distributions `L D X → D L X`
(`main.tex:206-210`). -/
noncomputable def listDistTensor {X : Type u} (ds : List (FinDist X)) : FinDist (List X) where
  toFinsupp := listTensor (ds.map FinDist.toFinsupp)
  sum_eq_one := by
    rw [totalWeight_listTensor, List.map_map]
    have hones : (ds.map (totalWeight ∘ FinDist.toFinsupp)) = ds.map (fun _ ↦ (1 : ℝ≥0)) :=
      List.map_congr_left fun d _ ↦ d.sum_eq_one
    rw [hones]
    induction ds with
    | nil => rfl
    | cons _ _ _ => simp

@[simp]
theorem listDistTensor_toFinsupp {X : Type u} (ds : List (FinDist X)) :
    (listDistTensor ds).toFinsupp = listTensor (ds.map FinDist.toFinsupp) := by
  unfold listDistTensor
  rfl

/-- The natural transformation `⊗^L : L D ⟶ D L` obtained by restricting `⊗^L : L F ⟶ F L`. -/
noncomputable def listDistTensorNatTrans :
    finDistMonad.{u}.toFunctor ⋙ listMonad.{u}.toFunctor ⟶
      listMonad.{u}.toFunctor ⋙ finDistMonad.{u}.toFunctor where
  app X := TypeCat.ofHom listDistTensor
  naturality X Y h := by
    apply ConcreteCategory.hom_ext
    intro ds
    apply FinDist.ext
    let ds' : List (FinDist X) := ds
    change listTensor ((ds'.map (FinDist.map h)).map FinDist.toFinsupp) =
      (listTensor (ds'.map FinDist.toFinsupp)).mapDomain (List.map h)
    rw [mapDomain_listTensor, List.map_map, List.map_map]
    rfl

/-- Specialization of `⊗^L` to a distributive law `L D ⟶ D L` for lists over finite
distributions (`main.tex:210`). -/
noncomputable def listDistDistributiveLaw :
    DistributiveLaw listMonad.{u} finDistMonad.{u} where
  hom := listDistTensorNatTrans
  mul_left X := by
    apply ConcreteCategory.hom_ext
    intro dss
    apply FinDist.ext
    let dss' : List (List (FinDist X)) := dss
    change (listTensor ((dss'.map listDistTensor).map FinDist.toFinsupp)).mapDomain List.flatten =
      listTensor (dss'.flatten.map FinDist.toFinsupp)
    rw [List.map_map, List.map_flatten]
    have hmap : (@FinDist.toFinsupp (List X) ∘ @listDistTensor X) =
        (listTensor ∘ List.map (@FinDist.toFinsupp X)) := rfl
    rw [hmap, ← List.map_map]
    exact listTensor_mul_left (dss'.map (List.map FinDist.toFinsupp))
  unit_right X := by
    apply ConcreteCategory.hom_ext
    intro l
    apply FinDist.ext
    let l' : List X := l
    change listTensor ((l'.map FinDist.dirac).map FinDist.toFinsupp) = Finsupp.single l' 1
    rw [List.map_map]
    exact listTensor_map_single l'
  mul_right X := by
    apply ConcreteCategory.hom_ext
    intro dd
    apply FinDist.ext
    let dd' : List (FinDist (FinDist X)) := dd
    change finsuppMul ℝ≥0
        (((listTensor (dd'.map FinDist.toFinsupp)).mapDomain listDistTensor).mapDomain
          FinDist.toFinsupp) =
      listTensor ((dd'.map FinDist.join).map FinDist.toFinsupp)
    rw [← Finsupp.mapDomain_comp]
    have hcomp : (@FinDist.toFinsupp (List X) ∘ @listDistTensor X) =
        (listTensor ∘ List.map (@FinDist.toFinsupp X)) := rfl
    rw [hcomp, Finsupp.mapDomain_comp, mapDomain_listTensor, listTensor_mul_right,
      List.map_map, List.map_map, List.map_map]
    rfl
  unit_left X := by
    apply ConcreteCategory.hom_ext
    intro d
    apply FinDist.ext
    let d' : FinDist X := d
    change listTensor [d'.toFinsupp] = d'.toFinsupp.mapDomain (fun a ↦ [a])
    exact listTensor_singleton d'.toFinsupp

end Papers.arxiv_2301_10812
