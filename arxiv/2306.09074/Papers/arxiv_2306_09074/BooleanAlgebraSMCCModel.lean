module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Bayer, Aleksey Gonus, Christoph
   Benzmüller, Dana S. Scott, "Category Theory in Isabelle/HOL as a Basis for Meta-logical
   Investigation", arXiv:2306.09074 (v2), https://arxiv.org/abs/2306.09074, DOI:
   https://doi.org/10.1007/978-3-031-42753-4_5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.BooleanAlgebra.Basic
public import Papers.arxiv_2306_09074.IMLLDoubleNegation
public import Papers.arxiv_2306_09074.SetToposModel

/-!
# Section 4 Concrete Model: Boolean Algebra Poset Categories as Symmetric Monoidal Closed Categories

Constructs concrete, non-degenerate instances of the monoidal, braided, symmetric, left-closed, and
symmetric monoidal closed category hierarchy from Section 4 of Bayer, Gonus, Benzmüller, and Scott
(`arXiv:2306.09074v2`) on the one-sorted poset category `FreeMor P` of any Boolean algebra `P` (in
particular `FreeMor Bool`):
- **Monoidal, Braided, and Symmetric Monoidal Structure (`Definitions 5–7`, `paper.tex:245-276`)**:
  Instantiates `FreeMonoidalCategory (FreeMor P)`, `FreeBraidedMonoidalCategory (FreeMor P)`, and
  `FreeSymmetricMonoidalCategory (FreeMor P)` with meet `⊓` as tensor product `⊗` and `⊤` as
  monoidal unit `e`.
- **Left Closed and Symmetric Monoidal Closed Structure (`Definitions 9 & 11`, Figure 3,
  `paper.tex:302-359`)**:
  Instantiates `FreeLeftClosedMonoidal (FreeMor P)`, `FreeSMCC (FreeMor P)`, and
  `SymmetricMonClosedCat (FreeMor P)` with Heyting implication `a ⇨ c` as internal hom `A ⊸ C` and
  `posetIdMor ⊥` as `FalseM` (`⊥_m`).
- **Double Negation Natural Isomorphism in a Boolean Algebra SMCC (`paper.tex:369-381`)**:
  Proves that in `FreeMor P` for any `[BooleanAlgebra P]`, the double-negation natural
  transformation `SymmetricMonClosedCat.deltaNatTrans2` of Proposition 2 upgrades to a natural
  isomorphism (`FreeInvNatTrans`), reflecting classical double-negation elimination
  `(a ⇨ ⊥) ⇨ ⊥ = a`.

## Main declarations

- `Papers.«arxiv-2306.09074».instFreeMonoidalCategoryBooleanAlgebra`: Concrete
  `FreeMonoidalCategory` instance on `FreeMor P` for `[BooleanAlgebra P]`.
- `Papers.«arxiv-2306.09074».instFreeBraidedMonoidalCategoryBooleanAlgebra`: Concrete
  `FreeBraidedMonoidalCategory` instance on `FreeMor P`.
- `Papers.«arxiv-2306.09074».instFreeSymmetricMonoidalCategoryBooleanAlgebra`: Concrete
  `FreeSymmetricMonoidalCategory` instance on `FreeMor P`.
- `Papers.«arxiv-2306.09074».instFreeLeftClosedMonoidalBooleanAlgebra`: Concrete
  `FreeLeftClosedMonoidal` instance on `FreeMor P`.
- `Papers.«arxiv-2306.09074».instFreeSMCCBooleanAlgebra`,
  `instSymmetricMonClosedCatBooleanAlgebra`: Concrete `FreeSMCC` and `SymmetricMonClosedCat`
  instances on `FreeMor P`.
- `Papers.«arxiv-2306.09074».booleanAlgebraDeltaInvNatTrans`: Double-negation natural isomorphism
  (`FreeInvNatTrans`) in `FreeMor P` for `[BooleanAlgebra P]`.
-/

public section

namespace Papers.arxiv_2306_09074

open CategoryTheory

universe u

section BooleanAlgebraSMCC

variable {P : Type u} [BooleanAlgebra P]

/-- In a preorder category `P`, two elements of `FreeMor P` with the same domain and codomain that
both exist are equal. -/
theorem posetFreeMor_eq_of_dom_cod_eq {x y : FreeMor P}
    (hx : FreeCategory.E x) (hy : FreeCategory.E y)
    (hdom : FreeCategory.dom x = FreeCategory.dom y)
    (hcod : FreeCategory.cod x = FreeCategory.cod y) :
    x = y := by
  rcases x with _ | ⟨a₁, b₁, f⟩
  · exact (FreeMor.not_E_none hx).elim
  rcases y with _ | ⟨a₂, b₂, g⟩
  · exact (FreeMor.not_E_none hy).elim
  have ha : a₁ = a₂ :=
    congrArg (fun m => match m with | some s => s.1 | none => a₁) hdom
  cases ha
  have hb : b₁ = b₂ :=
    congrArg (fun m => match m with | some s => s.1 | none => b₁) hcod
  cases hb
  rw [Subsingleton.elim f g]

theorem posetFreeMor_eq_of_isHom {x y A B : FreeMor P}
    (hx : FreeCategory.IsHom x A B) (hy : FreeCategory.IsHom y A B) :
    x = y :=
  posetFreeMor_eq_of_dom_cod_eq hx.1 hy.1 (hx.2.1.trans hy.2.1.symm) (hx.2.2.trans hy.2.2.symm)

theorem posetFreeMor_exEq_of_isHom {x y A B : FreeMor P}
    (hx : FreeCategory.IsHom x A B) (hy : FreeCategory.IsHom y A B) :
    exEq FreeCategory.E x y :=
  ⟨posetFreeMor_eq_of_isHom hx hy, hx.1, hy.1⟩

/-- Underlying element of `P` from the domain of an element of `FreeMor P` (defaulting to `⊤` on
`none`). -/
def posetObjVal : FreeMor P → P
  | some ⟨a, _, _⟩ => a
  | none => ⊤

@[simp]
theorem posetObjVal_posetIdMor (a : P) : posetObjVal (posetIdMor a) = a := by
  rfl

@[simp]
theorem posetObjVal_posetHomMor {a b : P} (h : a ≤ b) : posetObjVal (posetHomMor h) = a := by
  rfl

theorem eq_posetIdMor_of_idEx {A : FreeMor P} (hA : FreeCategory.IdEx A) :
    A = posetIdMor (posetObjVal A) := by
  rcases A with _ | ⟨a, b, f⟩
  · exact (FreeMor.not_E_none hA.1).elim
  have hab : a = b :=
    congrArg (fun m => match m with | some s => s.2.1 | none => a) hA.2.1
  cases hab
  exact hA.2.1.symm

theorem eq_posetIdMor_of_id {A : FreeMor P} (hA : FreeCategory.Id A) :
    A = posetIdMor (posetObjVal A) :=
  eq_posetIdMor_of_idEx hA

theorem le_of_isHom_posetIdMor {f : FreeMor P} {a b : P}
    (hf : FreeCategory.IsHom f (posetIdMor a) (posetIdMor b)) :
    a ≤ b := by
  rcases f with _ | ⟨a', b', mf⟩
  · exact (FreeMor.not_E_none hf.1).elim
  have ha : a' = a :=
    congrArg (fun m => match m with | some s => s.1 | none => a) hf.2.1
  cases ha
  have hb : b' = b :=
    congrArg (fun m => match m with | some s => s.1 | none => b) hf.2.2
  cases hb
  exact leOfHom mf

/-! ### Tensor Product, Associators, Unitors, and Braiding on `FreeMor P` -/

/-- Tensor product bifunctor `x ⊗ y` on `FreeMor P` induced by meet `a ⊓ b`. -/
def posetTensor : FreeMor P → FreeMor P → FreeMor P
  | some ⟨a₁, a₂, f⟩, some ⟨b₁, b₂, g⟩ =>
      posetHomMor (inf_le_inf (leOfHom f) (leOfHom g) : a₁ ⊓ b₁ ≤ a₂ ⊓ b₂)
  | _, _ => none

@[simp]
theorem posetTensor_posetIdMor (a b : P) :
    posetTensor (posetIdMor a) (posetIdMor b) = posetIdMor (a ⊓ b) := by
  rfl

theorem idEx_posetTensor {A B : FreeMor P}
    (hA : FreeCategory.IdEx A) (hB : FreeCategory.IdEx B) :
    FreeCategory.IdEx (posetTensor A B) := by
  rw [eq_posetIdMor_of_idEx hA, eq_posetIdMor_of_idEx hB]
  exact ⟨rfl, rfl, rfl⟩

theorem isHom_posetTensor {x y A A' B B' : FreeMor P}
    (hx : FreeCategory.IsHom x A A') (hy : FreeCategory.IsHom y B B') :
    FreeCategory.IsHom (posetTensor x y) (posetTensor A B) (posetTensor A' B') := by
  rcases x with _ | ⟨ax, ax', fx⟩
  · exact (FreeMor.not_E_none hx.1).elim
  rcases y with _ | ⟨by₁, by₂, fy⟩
  · exact (FreeMor.not_E_none hy.1).elim
  cases hx.2.1
  cases hx.2.2
  cases hy.2.1
  cases hy.2.2
  exact ⟨rfl, rfl, rfl⟩

/-- Associator forward morphism `α_{A,B,C}` on `FreeMor P`. -/
def posetAssocHom (A B C : FreeMor P) : FreeMor P :=
  posetHomMor (le_of_eq (inf_assoc (posetObjVal A) (posetObjVal B) (posetObjVal C)))

/-- Associator inverse morphism `α^{-1}_{A,B,C}` on `FreeMor P`. -/
def posetAssocInv (A B C : FreeMor P) : FreeMor P :=
  posetHomMor (le_of_eq (inf_assoc (posetObjVal A) (posetObjVal B) (posetObjVal C)).symm)

theorem isHom_posetAssocHom {A B C : FreeMor P}
    (hA : FreeCategory.Id A) (hB : FreeCategory.Id B) (hC : FreeCategory.Id C) :
    FreeCategory.IsHom (posetAssocHom A B C)
      (posetTensor (posetTensor A B) C) (posetTensor A (posetTensor B C)) := by
  rw [eq_posetIdMor_of_id hA, eq_posetIdMor_of_id hB, eq_posetIdMor_of_id hC]
  exact ⟨rfl, rfl, rfl⟩

theorem isHom_posetAssocInv {A B C : FreeMor P}
    (hA : FreeCategory.Id A) (hB : FreeCategory.Id B) (hC : FreeCategory.Id C) :
    FreeCategory.IsHom (posetAssocInv A B C)
      (posetTensor A (posetTensor B C)) (posetTensor (posetTensor A B) C) := by
  rw [eq_posetIdMor_of_id hA, eq_posetIdMor_of_id hB, eq_posetIdMor_of_id hC]
  exact ⟨rfl, rfl, rfl⟩

/-- Left unitor `λ_A : ⊤ ⊓ A → A` on `FreeMor P`. -/
def posetLeftUnitor (A : FreeMor P) : FreeMor P :=
  posetHomMor (le_of_eq (top_inf_eq (posetObjVal A)))

/-- Left unitor inverse `λ^{-1}_A : A → ⊤ ⊓ A` on `FreeMor P`. -/
def posetLeftUnitorInv (A : FreeMor P) : FreeMor P :=
  posetHomMor (le_of_eq (top_inf_eq (posetObjVal A)).symm)

/-- Right unitor `ρ_A : A ⊓ ⊤ → A` on `FreeMor P`. -/
def posetRightUnitor (A : FreeMor P) : FreeMor P :=
  posetHomMor (le_of_eq (inf_top_eq (posetObjVal A)))

/-- Right unitor inverse `ρ^{-1}_A : A → A ⊓ ⊤` on `FreeMor P`. -/
def posetRightUnitorInv (A : FreeMor P) : FreeMor P :=
  posetHomMor (le_of_eq (inf_top_eq (posetObjVal A)).symm)

theorem isHom_posetLeftUnitor {A : FreeMor P} (hA : FreeCategory.Id A) :
    FreeCategory.IsHom (posetLeftUnitor A) (posetTensor (posetIdMor ⊤) A) A := by
  rw [eq_posetIdMor_of_id hA]
  exact ⟨rfl, rfl, rfl⟩

theorem isHom_posetLeftUnitorInv {A : FreeMor P} (hA : FreeCategory.Id A) :
    FreeCategory.IsHom (posetLeftUnitorInv A) A (posetTensor (posetIdMor ⊤) A) := by
  rw [eq_posetIdMor_of_id hA]
  exact ⟨rfl, rfl, rfl⟩

theorem isHom_posetRightUnitor {A : FreeMor P} (hA : FreeCategory.Id A) :
    FreeCategory.IsHom (posetRightUnitor A) (posetTensor A (posetIdMor ⊤)) A := by
  rw [eq_posetIdMor_of_id hA]
  exact ⟨rfl, rfl, rfl⟩

theorem isHom_posetRightUnitorInv {A : FreeMor P} (hA : FreeCategory.Id A) :
    FreeCategory.IsHom (posetRightUnitorInv A) A (posetTensor A (posetIdMor ⊤)) := by
  rw [eq_posetIdMor_of_id hA]
  exact ⟨rfl, rfl, rfl⟩

/-- Concrete `FreeMonoidalCategory` instance on `FreeMor P` for any `[BooleanAlgebra P]`, with
meet `⊓` as tensor product and `⊤` as monoidal unit (`paper.tex:205, 245-258`). -/
noncomputable instance instFreeMonoidalCategoryBooleanAlgebra :
    FreeMonoidalCategory (FreeMor P) where
  tensor := posetTensor
  exists_tensor_iff x y := by
    rcases x with _ | ⟨a₁, a₂, f⟩ <;> rcases y with _ | ⟨b₁, b₂, g⟩
    · exact ⟨fun h => (FreeMor.not_E_none h).elim, fun h => h.1⟩
    · exact ⟨fun h => (FreeMor.not_E_none h).elim, fun h => h.1⟩
    · exact ⟨fun h => (FreeMor.not_E_none h).elim, fun h => h.2⟩
    · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  dom_tensor {x y} hx hy := by
    rcases x with _ | ⟨a₁, a₂, f⟩
    · exact (FreeMor.not_E_none hx).elim
    rcases y with _ | ⟨b₁, b₂, g⟩
    · exact (FreeMor.not_E_none hy).elim
    rfl
  cod_tensor {x y} hx hy := by
    rcases x with _ | ⟨a₁, a₂, f⟩
    · exact (FreeMor.not_E_none hx).elim
    rcases y with _ | ⟨b₁, b₂, g⟩
    · exact (FreeMor.not_E_none hy).elim
    rfl
  tensor_comp {x₁ x₂ y₁ y₂} hx hy := by
    have hx₁ : FreeCategory.E x₁ :=
      (FreeCategory.exists_dom_iff x₁).mp ((FreeCategory.exists_comp_iff x₁ x₂).mp hx).2.1
    have hx₂ : FreeCategory.E x₂ :=
      (FreeCategory.exists_cod_iff x₂).mp ((FreeCategory.exists_comp_iff x₁ x₂).mp hx).2.2
    have hy₁ : FreeCategory.E y₁ :=
      (FreeCategory.exists_dom_iff y₁).mp ((FreeCategory.exists_comp_iff y₁ y₂).mp hy).2.1
    have hy₂ : FreeCategory.E y₂ :=
      (FreeCategory.exists_cod_iff y₂).mp ((FreeCategory.exists_comp_iff y₁ y₂).mp hy).2.2
    have hx₂Hom := FreeCategory.isHom_self_of_exists hx₂
    have hx₁Hom : FreeCategory.IsHom x₁ (FreeCategory.cod x₂) (FreeCategory.cod x₁) :=
      ⟨hx₁, ((FreeCategory.exists_comp_iff x₁ x₂).mp hx).1, rfl⟩
    have hy₂Hom := FreeCategory.isHom_self_of_exists hy₂
    have hy₁Hom : FreeCategory.IsHom y₁ (FreeCategory.cod y₂) (FreeCategory.cod y₁) :=
      ⟨hy₁, ((FreeCategory.exists_comp_iff y₁ y₂).mp hy).1, rfl⟩
    exact posetFreeMor_eq_of_isHom
      (isHom_posetTensor (hx₁Hom.comp hx₂Hom) (hy₁Hom.comp hy₂Hom))
      ((isHom_posetTensor hx₁Hom hy₁Hom).comp (isHom_posetTensor hx₂Hom hy₂Hom))
  assocHom := posetAssocHom
  assocInv := posetAssocInv
  assocHom_isHom hA hB hC := isHom_posetAssocHom hA hB hC
  assocInv_isHom hA hB hC := isHom_posetAssocInv hA hB hC
  assocInv_comp_hom hA hB hC :=
    posetFreeMor_eq_of_isHom
      ((isHom_posetAssocInv hA hB hC).comp (isHom_posetAssocHom hA hB hC))
      (idEx_posetTensor (idEx_posetTensor hA hB) hC).isHom_self
  assocHom_comp_inv hA hB hC :=
    posetFreeMor_eq_of_isHom
      ((isHom_posetAssocHom hA hB hC).comp (isHom_posetAssocInv hA hB hC))
      (idEx_posetTensor hA (idEx_posetTensor hB hC)).isHom_self
  assocHom_naturality hf hg hh :=
    posetFreeMor_eq_of_isHom
      ((isHom_posetTensor hf (isHom_posetTensor hg hh)).comp
        (isHom_posetAssocHom hf.idEx_dom hg.idEx_dom hh.idEx_dom))
      ((isHom_posetAssocHom hf.idEx_cod hg.idEx_cod hh.idEx_cod).comp
        (isHom_posetTensor (isHom_posetTensor hf hg) hh))
  unitObj := posetIdMor ⊤
  id_unitObj := ⟨rfl, rfl, rfl⟩
  leftUnitor := posetLeftUnitor
  leftUnitorInv := posetLeftUnitorInv
  rightUnitor := posetRightUnitor
  rightUnitorInv := posetRightUnitorInv
  leftUnitor_isHom hA := isHom_posetLeftUnitor hA
  leftUnitorInv_isHom hA := isHom_posetLeftUnitorInv hA
  leftUnitorInv_comp_hom hA :=
    posetFreeMor_eq_of_isHom
      ((isHom_posetLeftUnitorInv hA).comp (isHom_posetLeftUnitor hA))
      (idEx_posetTensor ⟨rfl, rfl, rfl⟩ hA).isHom_self
  leftUnitor_comp_inv hA :=
    posetFreeMor_eq_of_isHom
      ((isHom_posetLeftUnitor hA).comp (isHom_posetLeftUnitorInv hA))
      hA.isHom_self
  leftUnitor_naturality hf :=
    posetFreeMor_eq_of_isHom
      (hf.comp (isHom_posetLeftUnitor hf.idEx_dom))
      ((isHom_posetLeftUnitor hf.idEx_cod).comp (isHom_posetTensor ⟨rfl, rfl, rfl⟩ hf))
  rightUnitor_isHom hA := isHom_posetRightUnitor hA
  rightUnitorInv_isHom hA := isHom_posetRightUnitorInv hA
  rightUnitorInv_comp_hom hA :=
    posetFreeMor_eq_of_isHom
      ((isHom_posetRightUnitorInv hA).comp (isHom_posetRightUnitor hA))
      (idEx_posetTensor hA ⟨rfl, rfl, rfl⟩).isHom_self
  rightUnitor_comp_inv hA :=
    posetFreeMor_eq_of_isHom
      ((isHom_posetRightUnitor hA).comp (isHom_posetRightUnitorInv hA))
      hA.isHom_self
  rightUnitor_naturality hf :=
    posetFreeMor_eq_of_isHom
      (hf.comp (isHom_posetRightUnitor hf.idEx_dom))
      ((isHom_posetRightUnitor hf.idEx_cod).comp (isHom_posetTensor hf ⟨rfl, rfl, rfl⟩))
  triangle_identity {A B} hA hB := by
    have hUnit : FreeCategory.Id (posetIdMor (⊤ : P)) := ⟨rfl, rfl, rfl⟩
    have hL :=
      (isHom_posetTensor hA.isHom_self (isHom_posetLeftUnitor hB)).comp
        (isHom_posetAssocHom hA hUnit hB)
    have hR := isHom_posetTensor (isHom_posetRightUnitor hA) hB.isHom_self
    exact posetFreeMor_exEq_of_isHom hL hR
  pentagon_identity {A B C D} hA hB hC hD := by
    have hAB : FreeCategory.Id (posetTensor A B) := idEx_posetTensor hA hB
    have hBC : FreeCategory.Id (posetTensor B C) := idEx_posetTensor hB hC
    have hCD : FreeCategory.Id (posetTensor C D) := idEx_posetTensor hC hD
    have hL :=
      (isHom_posetTensor hA.isHom_self (isHom_posetAssocHom hB hC hD)).comp
        ((isHom_posetAssocHom hA hBC hD).comp
          (isHom_posetTensor (isHom_posetAssocHom hA hB hC) hD.isHom_self))
    have hR := (isHom_posetAssocHom hA hB hCD).comp (isHom_posetAssocHom hAB hC hD)
    exact posetFreeMor_exEq_of_isHom hL hR

/-- Braiding morphism `γ_{A,B} : A ⊓ B → B ⊓ A` on `FreeMor P`. -/
def posetBraid (A B : FreeMor P) : FreeMor P :=
  posetHomMor (le_of_eq (inf_comm (posetObjVal A) (posetObjVal B)))

theorem isHom_posetBraid {A B : FreeMor P}
    (hA : FreeCategory.Id A) (hB : FreeCategory.Id B) :
    FreeCategory.IsHom (posetBraid A B) (posetTensor A B) (posetTensor B A) := by
  rw [eq_posetIdMor_of_id hA, eq_posetIdMor_of_id hB]
  exact ⟨rfl, rfl, rfl⟩

/-- Concrete `FreeBraidedMonoidalCategory` instance on `FreeMor P` for any `[BooleanAlgebra P]`
(`paper.tex:262-271`). -/
noncomputable instance instFreeBraidedMonoidalCategoryBooleanAlgebra :
    FreeBraidedMonoidalCategory (FreeMor P) where
  braid := posetBraid
  braidInv A B := posetBraid B A
  braid_isHom hA hB := isHom_posetBraid hA hB
  braidInv_isHom hA hB := isHom_posetBraid hB hA
  braidInv_comp_braid hA hB :=
    posetFreeMor_eq_of_isHom
      ((isHom_posetBraid hB hA).comp (isHom_posetBraid hA hB))
      (idEx_posetTensor hA hB).isHom_self
  braid_comp_braidInv hA hB :=
    posetFreeMor_eq_of_isHom
      ((isHom_posetBraid hA hB).comp (isHom_posetBraid hB hA))
      (idEx_posetTensor hB hA).isHom_self
  braid_naturality {x y A A' B B'} hx hy := by
    have hA : FreeCategory.Id A := hx.idEx_dom
    have hA' : FreeCategory.Id A' := hx.idEx_cod
    have hB : FreeCategory.Id B := hy.idEx_dom
    have hB' : FreeCategory.Id B' := hy.idEx_cod
    exact posetFreeMor_eq_of_isHom
      ((isHom_posetTensor hy hx).comp (isHom_posetBraid hA hB))
      ((isHom_posetBraid hA' hB').comp (isHom_posetTensor hx hy))
  hexagon_one {A B C} hA hB hC := by
    have hBC : FreeCategory.Id (posetTensor B C) := idEx_posetTensor hB hC
    have hL :=
      (isHom_posetAssocHom hB hC hA).comp
        ((isHom_posetBraid hA hBC).comp (isHom_posetAssocHom hA hB hC))
    have hR :=
      (isHom_posetTensor hB.isHom_self (isHom_posetBraid hA hC)).comp
        ((isHom_posetAssocHom hB hA hC).comp
          (isHom_posetTensor (isHom_posetBraid hA hB) hC.isHom_self))
    exact posetFreeMor_exEq_of_isHom hL hR
  hexagon_two {A B C} hA hB hC := by
    have hAB : FreeCategory.Id (posetTensor A B) := idEx_posetTensor hA hB
    have hL :=
      (isHom_posetAssocInv hC hA hB).comp
        ((isHom_posetBraid hAB hC).comp (isHom_posetAssocInv hA hB hC))
    have hR :=
      (isHom_posetTensor (isHom_posetBraid hA hC) hB.isHom_self).comp
        ((isHom_posetAssocInv hA hC hB).comp
          (isHom_posetTensor hA.isHom_self (isHom_posetBraid hB hC)))
    exact posetFreeMor_exEq_of_isHom hL hR

/-- Concrete `FreeSymmetricMonoidalCategory` instance on `FreeMor P` for any `[BooleanAlgebra P]`
(`paper.tex:273-276`). -/
noncomputable instance instFreeSymmetricMonoidalCategoryBooleanAlgebra :
    FreeSymmetricMonoidalCategory (FreeMor P) where
  symmetry hA hB :=
    ⟨rfl, (FreeBraidedMonoidalCategory.braid_isHom hA hB).1,
      (FreeBraidedMonoidalCategory.braidInv_isHom hB hA).1⟩

/-! ### Left Closed and Symmetric Monoidal Closed Structure on `FreeMor P` -/

/-- Internal hom bifunctor `x ⊸ z` on `FreeMor P` induced by Heyting implication `a ⇨ c`. -/
def posetIhom : FreeMor P → FreeMor P → FreeMor P
  | some ⟨a', a, fx⟩, some ⟨c, c', fz⟩ =>
      posetHomMor (himp_le_himp (leOfHom fx) (leOfHom fz) : a ⇨ c ≤ a' ⇨ c')
  | _, _ => none

@[simp]
theorem posetIhom_posetIdMor (a c : P) :
    posetIhom (posetIdMor a) (posetIdMor c) = posetIdMor (a ⇨ c) := by
  rfl

theorem idEx_posetIhom {A C : FreeMor P}
    (hA : FreeCategory.IdEx A) (hC : FreeCategory.IdEx C) :
    FreeCategory.IdEx (posetIhom A C) := by
  rw [eq_posetIdMor_of_idEx hA, eq_posetIdMor_of_idEx hC]
  exact ⟨rfl, rfl, rfl⟩

theorem isHom_posetIhom {x z A A' C C' : FreeMor P}
    (hx : FreeCategory.IsHom x A' A) (hz : FreeCategory.IsHom z C C') :
    FreeCategory.IsHom (posetIhom x z) (posetIhom A C) (posetIhom A' C') := by
  rcases x with _ | ⟨ax', ax, fx⟩
  · exact (FreeMor.not_E_none hx.1).elim
  rcases z with _ | ⟨cz, cz', fz⟩
  · exact (FreeMor.not_E_none hz.1).elim
  cases hx.2.1
  cases hx.2.2
  cases hz.2.1
  cases hz.2.2
  exact ⟨rfl, rfl, rfl⟩

/-- Currying operation `Φ(A, B, f)` on `FreeMor P`. -/
noncomputable def posetPhi (A B f : FreeMor P) : FreeMor P := by
  classical
  exact
    if h : posetObjVal B ≤ posetObjVal A ⇨ posetObjVal (FreeCategory.cod f) then
      posetHomMor h
    else
      none

/-- Uncurrying operation `Ψ(A, C, g)` on `FreeMor P`. -/
noncomputable def posetPsi (A C g : FreeMor P) : FreeMor P := by
  classical
  exact
    if h : posetObjVal A ⊓ posetObjVal (FreeCategory.dom g) ≤ posetObjVal C then
      posetHomMor h
    else
      none

theorem isHom_posetPhi {A B C f : FreeMor P}
    (hf : FreeCategory.IsHom f (FreeMonoidalCategory.tensor A B) C)
    (hA : FreeCategory.IdEx A) (hB : FreeCategory.IdEx B) :
    FreeCategory.IsHom (posetPhi A B f) B (posetIhom A C) := by
  classical
  have hA_eq := eq_posetIdMor_of_idEx hA
  have hB_eq := eq_posetIdMor_of_idEx hB
  have hC_eq := eq_posetIdMor_of_idEx hf.idEx_cod
  have hdom_f :
      FreeCategory.dom f = posetIdMor (posetObjVal A ⊓ posetObjVal B) := by
    have h1 : FreeCategory.dom f = posetTensor A B := hf.2.1
    rw [hA_eq, hB_eq, posetTensor_posetIdMor] at h1
    exact h1
  have hcod_f : FreeCategory.cod f = posetIdMor (posetObjVal C) :=
    hf.2.2.trans hC_eq
  have hle_ab_c : posetObjVal A ⊓ posetObjVal B ≤ posetObjVal C :=
    le_of_isHom_posetIdMor ⟨hf.1, hdom_f, hcod_f⟩
  have hle : posetObjVal B ≤ posetObjVal A ⇨ posetObjVal (FreeCategory.cod f) := by
    rw [hf.2.2, le_himp_iff, inf_comm]
    exact hle_ab_c
  dsimp [posetPhi]
  rw [dite_eq_left_of_eq_true (eq_true hle)]
  refine ⟨rfl, hB_eq.symm, ?_⟩
  change posetIdMor (posetObjVal A ⇨ posetObjVal (FreeCategory.cod f)) = posetIhom A C
  rw [hf.2.2, hA_eq, hC_eq]
  rfl

theorem isHom_posetPsi {A B C g : FreeMor P}
    (hg : FreeCategory.IsHom g B (posetIhom A C))
    (hA : FreeCategory.IdEx A) (hB : FreeCategory.IdEx B) (hC : FreeCategory.IdEx C) :
    FreeCategory.IsHom (posetPsi A C g) (FreeMonoidalCategory.tensor A B) C := by
  classical
  have hA_eq := eq_posetIdMor_of_idEx hA
  have hB_eq := eq_posetIdMor_of_idEx hB
  have hC_eq := eq_posetIdMor_of_idEx hC
  have hdom_g : FreeCategory.dom g = posetIdMor (posetObjVal B) :=
    hg.2.1.trans hB_eq
  have hcod_g : FreeCategory.cod g = posetIdMor (posetObjVal A ⇨ posetObjVal C) := by
    have h1 : FreeCategory.cod g = posetIhom A C := hg.2.2
    rw [hA_eq, hC_eq, posetIhom_posetIdMor] at h1
    exact h1
  have hle_b_ac : posetObjVal B ≤ posetObjVal A ⇨ posetObjVal C :=
    le_of_isHom_posetIdMor ⟨hg.1, hdom_g, hcod_g⟩
  have hle : posetObjVal A ⊓ posetObjVal (FreeCategory.dom g) ≤ posetObjVal C := by
    rw [hg.2.1, inf_comm, ← le_himp_iff]
    exact hle_b_ac
  dsimp [posetPsi]
  rw [dite_eq_left_of_eq_true (eq_true hle)]
  refine ⟨rfl, ?_, hC_eq.symm⟩
  change posetIdMor (posetObjVal A ⊓ posetObjVal (FreeCategory.dom g)) = posetTensor A B
  rw [hg.2.1, hA_eq, hB_eq]
  rfl

/-- Concrete `FreeLeftClosedMonoidal` instance on `FreeMor P` for any `[BooleanAlgebra P]`, with
Heyting implication `a ⇨ c` as internal hom `A ⊸ C` (`paper.tex:302-312`). -/
noncomputable instance instFreeLeftClosedMonoidalBooleanAlgebra :
    FreeLeftClosedMonoidal (FreeMor P) where
  ihom := posetIhom
  idEx_ihom hA hC := idEx_posetIhom hA hC
  isHom_ihom hx hz := isHom_posetIhom hx hz
  ihom_comp hx₁ hx₂ hz₁ hz₂ :=
    posetFreeMor_eq_of_isHom
      (isHom_posetIhom (hx₂.comp hx₁) (hz₂.comp hz₁))
      ((isHom_posetIhom hx₁ hz₂).comp (isHom_posetIhom hx₂ hz₁))
  phi := posetPhi
  psi := posetPsi
  phi_isHom hf hA hB := isHom_posetPhi hf hA hB
  psi_isHom hg hA hB hC := isHom_posetPsi hg hA hB hC
  psi_phi hf hA hB :=
    posetFreeMor_exEq_of_isHom
      (isHom_posetPsi (isHom_posetPhi hf hA hB) hA hB hf.idEx_cod) hf
  phi_psi hg hA hB hC :=
    posetFreeMor_exEq_of_isHom
      (isHom_posetPhi (isHom_posetPsi hg hA hB hC) hA hB) hg
  phi_naturality {A B C A' B' C' f x y z} hf hA hB hx hy hz := by
    have hA' : FreeCategory.IdEx A' := hx.idEx_dom
    have hB' : FreeCategory.IdEx B' := hy.idEx_dom
    have hxy := FreeMonoidalCategory.isHom_tensor hx hy
    have hComp := hz.comp (hf.comp hxy)
    have hL : FreeCategory.IsHom (posetPhi (FreeCategory.dom x) (FreeCategory.dom y)
        (FreeCategory.comp z (FreeCategory.comp f (FreeMonoidalCategory.tensor x y))))
        B' (posetIhom A' C') := by
      rw [hx.2.1, hy.2.1]
      exact isHom_posetPhi hComp hA' hB'
    have hR : FreeCategory.IsHom
        (FreeCategory.comp (posetIhom x z) (FreeCategory.comp (posetPhi A B f) y))
        B' (posetIhom A' C') :=
      (isHom_posetIhom hx hz).comp ((isHom_posetPhi hf hA hB).comp hy)
    exact posetFreeMor_exEq_of_isHom hL hR

/-- Concrete `FreeSMCC` instance on `FreeMor P` for any `[BooleanAlgebra P]`
(Definition 11 `def:smcc`, `paper.tex:346-349`). -/
noncomputable instance instFreeSMCCBooleanAlgebra : FreeSMCC (FreeMor P) where

/-- Concrete `SymmetricMonClosedCat` instance on `FreeMor P` for any `[BooleanAlgebra P]`, with
`FalseM := posetIdMor ⊥` (Figure 3 `fig:smcc`, `paper.tex:354-359`). -/
noncomputable instance instSymmetricMonClosedCatBooleanAlgebra :
    SymmetricMonClosedCat (FreeMor P) where
  FalseM := posetIdMor ⊥
  idEx_FalseM := ⟨rfl, rfl, rfl⟩

/-- In a Boolean algebra `P`, double negation with respect to `⊥` satisfies
`(a ⇨ ⊥) ⇨ ⊥ = a`. -/
private theorem booleanAlgebra_double_himp_bot (a : P) : (a ⇨ ⊥) ⇨ ⊥ = a := by
  simp

/-- In `FreeMor P` for any `[BooleanAlgebra P]`, the double-negation endofunctor
`SymmetricMonClosedCat.doubleNegFreeFunctor` acts as the identity on every existing identity
`A`. -/
theorem booleanAlgebra_doubleNegMor_idEx {A : FreeMor P} (hA : FreeCategory.IdEx A) :
    SymmetricMonClosedCat.doubleNegMor A = A := by
  rw [eq_posetIdMor_of_idEx hA]
  change posetIhom (posetIhom (posetIdMor (posetObjVal A)) (posetIdMor ⊥)) (posetIdMor ⊥) =
    posetIdMor (posetObjVal A)
  simp

/-- Inverse natural transformation `(A ⊸ ⊥) ⊸ ⊥ ⇒ A` in `FreeMor P` for `[BooleanAlgebra P]`. -/
noncomputable def booleanAlgebraDeltaInvNatTrans2 :
    FreeNatTrans2
      (SymmetricMonClosedCat.doubleNegFreeFunctor (α := FreeMor P))
      (FreeFunctor.id (FreeMor P)) where
  app A := A
  app_isHom {A} hA := by
    change FreeCategory.IsHom A (SymmetricMonClosedCat.doubleNegFreeFunctor A) A
    rw [SymmetricMonClosedCat.doubleNegFreeFunctor_apply_of_exists hA.1,
      booleanAlgebra_doubleNegMor_idEx hA]
    exact hA.isHom_self
  naturality x := by
    by_cases hx : FreeCategory.E x
    · intro _
      have hxHom := FreeCategory.isHom_self_of_exists hx
      have hDNx :
          FreeCategory.IsHom (SymmetricMonClosedCat.doubleNegFreeFunctor x)
            (FreeCategory.dom x) (FreeCategory.cod x) := by
        rw [SymmetricMonClosedCat.doubleNegFreeFunctor_apply_of_exists hx]
        have h1 := SymmetricMonClosedCat.isHom_doubleNegMor hxHom
        rw [booleanAlgebra_doubleNegMor_idEx hxHom.idEx_dom,
          booleanAlgebra_doubleNegMor_idEx hxHom.idEx_cod] at h1
        exact h1
      have hL := hxHom.comp hDNx.idEx_dom.isHom_self
      have hR := hDNx.idEx_cod.isHom_self.comp hDNx
      exact posetFreeMor_eq_of_isHom hL hR
    · apply klEq_of_not_exists
      · intro hE
        have h1 : FreeCategory.E x :=
          (FreeCategory.exists_dom_iff x).mp ((FreeCategory.exists_comp_iff _ _).mp hE).2.1
        exact hx h1
      · intro hE
        have h2 : FreeCategory.E (SymmetricMonClosedCat.doubleNegFreeFunctor x) :=
          (FreeCategory.exists_cod_iff _).mp ((FreeCategory.exists_comp_iff _ _).mp hE).2.2
        exact hx ((SymmetricMonClosedCat.doubleNegFreeFunctor.map_exists_iff x).mp h2)

@[simp]
theorem booleanAlgebraDeltaInvNatTrans2_app (A : FreeMor P) :
    (booleanAlgebraDeltaInvNatTrans2 (P := P)).app A = A := by
  rfl

/-- In `FreeMor P` for any `[BooleanAlgebra P]`, the double-negation natural transformation
`SymmetricMonClosedCat.deltaNatTrans2` of Proposition 2 (`paper.tex:378-381`) is a natural
isomorphism (`FreeInvNatTrans`). -/
noncomputable def booleanAlgebraDeltaInvNatTrans :
    FreeInvNatTrans
      (FreeFunctor.id (FreeMor P))
      (SymmetricMonClosedCat.doubleNegFreeFunctor (α := FreeMor P)) where
  hom := SymmetricMonClosedCat.deltaNatTrans2
  inv := booleanAlgebraDeltaInvNatTrans2
  inv_comp_hom {A} hA := by
    rw [booleanAlgebraDeltaInvNatTrans2_app, SymmetricMonClosedCat.deltaNatTrans2_app]
    have hDelta : FreeCategory.IsHom (SymmetricMonClosedCat.delta A) A A := by
      have h1 := SymmetricMonClosedCat.delta_isHom hA
      rw [booleanAlgebra_doubleNegMor_idEx hA] at h1
      exact h1
    exact posetFreeMor_eq_of_isHom (hA.isHom_self.comp hDelta) hA.isHom_self
  hom_comp_inv {A} hA := by
    rw [booleanAlgebraDeltaInvNatTrans2_app, SymmetricMonClosedCat.deltaNatTrans2_app,
      SymmetricMonClosedCat.doubleNegFreeFunctor_apply_of_exists hA.1,
      booleanAlgebra_doubleNegMor_idEx hA]
    have hDelta : FreeCategory.IsHom (SymmetricMonClosedCat.delta A) A A := by
      have h1 := SymmetricMonClosedCat.delta_isHom hA
      rw [booleanAlgebra_doubleNegMor_idEx hA] at h1
      exact h1
    exact posetFreeMor_eq_of_isHom (hDelta.comp hA.isHom_self) hA.isHom_self

end BooleanAlgebraSMCC

/-! ### Concrete Counterexample Witnesses for Literal Definition 9(2) & 9(5)
(`paper.tex:307, 310`) -/

/-- **Concrete Counterexample Witness for Literal Definition 9(2) (`paper.tex:307`)**:
In the concrete left closed monoidal category `FreeMor Bool`, taking `A = posetIdMor false`,
`B = posetIdMor true`, `g = posetIdMor true`, and `C = posetHomMor (Bool.false_le true)` satisfies
the literal printed antecedent `(g : B → A ⊸ C) ∧ IdEx A ∧ IdEx B` (since
`false ⇨ false = true = false ⇨ true`, making `A ⊸ C = posetIdMor true`), yet `¬ IdEx C`, so no
morphism `u` can satisfy `u : A ⊗ B → C`. -/
theorem exists_literal_def9_2_counterexample :
    ∃ A B C g : FreeMor Bool,
      FreeCategory.IsHom g B (FreeLeftClosedMonoidal.ihom A C) ∧
      FreeCategory.IdEx A ∧ FreeCategory.IdEx B ∧
      ¬ FreeCategory.IdEx C ∧
      ∀ u : FreeMor Bool, ¬ FreeCategory.IsHom u (FreeMonoidalCategory.tensor A B) C := by
  let A : FreeMor Bool := posetIdMor false
  let B : FreeMor Bool := posetIdMor true
  let C : FreeMor Bool := posetHomMor (Bool.false_le true)
  let g : FreeMor Bool := posetIdMor true
  have hnotC : ¬ FreeCategory.IdEx C := by
    intro hC
    have h1 : (true : Bool) = false :=
      congrArg (fun m => match m with | some s => s.1 | none => false) hC.2.2
    exact Bool.noConfusion h1
  refine ⟨A, B, C, g, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, hnotC, ?_⟩
  intro u
  exact not_isHom_psi_of_not_idEx hnotC

/-- **Concrete Counterexample Witness for Literal Definition 9(5) (`paper.tex:310`)**:
In the concrete left closed monoidal category `FreeMor Bool`, taking
`A = B = C = A' = C' = posetIdMor true`, `B' = posetIdMor false`, `f = x = z = posetIdMor true`,
and `y = posetHomMor (Bool.false_le true)` satisfies all antecedents of Definition 9(5), yet the
literal printed right-hand side `(z ⊸ y) · (Φ(A, B, f) · y)` does not exist (since
`C' ⊸ B' = posetIdMor false ≠ posetIdMor true = A ⊸ C`), whereas the repaired naturality equation
with `(x ⊸ z)` holds. -/
theorem exists_literal_def9_5_counterexample :
    ∃ A B C A' B' C' f x y z : FreeMor Bool,
      FreeCategory.IsHom f (FreeMonoidalCategory.tensor A B) C ∧
      FreeCategory.IdEx A ∧ FreeCategory.IdEx B ∧
      FreeCategory.IsHom x A' A ∧ FreeCategory.IsHom y B' B ∧ FreeCategory.IsHom z C C' ∧
      ¬ FreeCategory.E
          (FreeCategory.comp
            (FreeLeftClosedMonoidal.ihom z y)
            (FreeCategory.comp (FreeLeftClosedMonoidal.phi A B f) y)) ∧
      exEq FreeCategory.E
        (FreeLeftClosedMonoidal.phi (FreeCategory.dom x) (FreeCategory.dom y)
          (FreeCategory.comp z (FreeCategory.comp f (FreeMonoidalCategory.tensor x y))))
        (FreeCategory.comp
          (FreeLeftClosedMonoidal.ihom x z)
          (FreeCategory.comp (FreeLeftClosedMonoidal.phi A B f) y)) := by
  let t : FreeMor Bool := posetIdMor true
  let bot : FreeMor Bool := posetIdMor false
  let y : FreeMor Bool := posetHomMor (Bool.false_le true)
  have hf : FreeCategory.IsHom t (FreeMonoidalCategory.tensor t t) t := ⟨rfl, rfl, rfl⟩
  have hA : FreeCategory.IdEx t := ⟨rfl, rfl, rfl⟩
  have hx : FreeCategory.IsHom t t t := ⟨rfl, rfl, rfl⟩
  have hy : FreeCategory.IsHom y bot t := ⟨rfl, rfl, rfl⟩
  have hz : FreeCategory.IsHom t t t := ⟨rfl, rfl, rfl⟩
  have hne :
      FreeLeftClosedMonoidal.ihom t bot ≠ FreeLeftClosedMonoidal.ihom t t := by
    intro hEq
    have h1 : (false : Bool) = true :=
      congrArg (fun m => match m with | some s => s.1 | none => false) hEq
    exact Bool.false_ne_true h1
  exact ⟨t, t, t, t, bot, t, t, t, y, t, hf, hA, hA, hx, hy, hz,
    not_exists_literal_def9_rhs_of_ne hf hA hA hy hz hne,
    FreeLeftClosedMonoidal.phi_naturality hf hA hA hx hy hz⟩

end Papers.arxiv_2306_09074
