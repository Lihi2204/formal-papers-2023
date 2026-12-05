module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ismael Calomino, Gustavo Pelaitay, William Zuluaga Botero,
"An alternative definition of tense operators on residuated lattices",
arXiv:2312.10876 (v1), https://arxiv.org/abs/2312.10876.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_10876.TenseVarieties

/-!
# Free Tense Algebras and Quotients of Upper Cones

This module formalizes the free algebras `FreeTenseDRL α` (`F_{tDRL}(X)`), `FreeTenseICRL α`
(`F_{tICRL}(X)`), their universal properties and functorial generator maps (`F_V(l)`), and the
quotient descriptions of `C(F_{tDRL}(1))` and `C(F_{tDRL}(2))` in Section 7 (lines 857–860,
932–1006) of Calomino, Pelaitay, and Zuluaga Botero,
*An alternative definition of tense operators on residuated lattices* (`arXiv:2312.10876v1`):

- Relativized free algebras `FreeTenseDRL α` and `FreeTenseICRL α`
  (`FirstOrder.Language.FreeAlgebra`) carrying canonical `TenseDRLAlgebra` and
  `StrongTenseICRDLAlgebra` instances, universal lifts `FreeTenseDRL.liftTenseEquiv` /
  `FreeTenseICRL.liftTenseEquiv`, and functorial generator maps `FreeTenseDRL.map` /
  `FreeTenseICRL.map` (`F_V(l)`, line 859).
- Lemma 40 (`\label{Technical lemma adjunction}`, lines 932–957): `existsUnique_hom_cone_free1`
  derived via the adjunction `C ⊣ K` (`alphaInvHom` and `betaHom`).
- Corollary 41 (`\label{coro: ampliacion}`, lines 959–964): `existsUnique_hom_cone_free2`.
- Theorem 42 (`\label{theorem C}`, lines 968–989): `coneFree1EquivQuot` and `coneFree1TenseEquiv`,
  establishing `C(F_{tDRL}(1)) ≃[tICRLLang] F_{tICRL}(2) / Cg(x * y, 0)`.
- Corollary 43 (`\label{coro: description free 2 x 2}`, lines 991–1005): `coneFree2EquivQuot` and
  `coneFree2TenseEquiv`, establishing
  `C(F_{tDRL}(2)) ≃[tICRLLang] F_{tICRL}(X_2) / (Cg(x₁¹ * x₁², 0) ⊔ Cg(x₂¹ * x₂², 0))`.

## Main declarations

- `FreeTenseDRL`, `FreeTenseICRL`, `FreeTenseDRL.liftTenseEquiv`, `FreeTenseICRL.liftTenseEquiv`,
  `FreeTenseDRL.map`, `FreeTenseICRL.map`.
- `existsUnique_hom_cone_free1` (Lemma 40), `existsUnique_hom_cone_free2` (Corollary 41).
- `coneFree1EquivQuot`, `coneFree1TenseEquiv` (Theorem 42).
- `coneFree2EquivQuot`, `coneFree2TenseEquiv` (Corollary 43).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.10876v1`), Section 7
(lines 857–860, 932–1006):

- Free algebras & functorial extensions (lines 857–860): `FreeTenseDRL`, `FreeTenseICRL`,
  `FreeTenseDRL.map`, `FreeTenseICRL.map`.
- Lemma 40 (`\label{Technical lemma adjunction}`, lines 932–957): `existsUnique_hom_cone_free1`.
- Corollary 41 (`\label{coro: ampliacion}`, lines 959–964): `existsUnique_hom_cone_free2`.
- Theorem 42 (`\label{theorem C}`, lines 968–989): `coneFree1EquivQuot`, `coneFree1TenseEquiv`.
- Corollary 43 (`\label{coro: description free 2 x 2}`, lines 991–1005): `coneFree2EquivQuot`,
  `coneFree2TenseEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2312_10876

open FirstOrder FirstOrder.Language CategoryTheory

universe u

/-! ### Free Tense DRL-Algebras and Free Tense ICRDL-Algebras -/

/-- The free tense DRL-algebra `F_{tDRL}(α)` over generator type `α : Type u`, defined as
`FirstOrder.Language.FreeAlgebra tDRLClass.{u} α`. -/
abbrev FreeTenseDRL (α : Type u) : Type u :=
  FreeAlgebra tDRLClass.{u} α

namespace FreeTenseDRL

/-- Canonical `TenseDRLAlgebra` instance on `FreeTenseDRL α`. -/
instance instTenseDRLAlgebra (α : Type u) : TenseDRLAlgebra (FreeTenseDRL α) :=
  tenseDRLAlgebraOfModels.{u, u} fun _ he ↦
    FreeAlgebra.satisfiesEquation_of_equationalCongruence α
      (mem_finEquationalTheory_iff_equationalCongruence.mp he)

lemma instStructure_eq (α : Type u) :
    instTDRLStructureOfAlgebra (FreeTenseDRL α) =
      FreeAlgebra.instStructureFreeAlgebra tDRLClass.{u} α :=
  instTDRLStructure_tenseDRLAlgebraOfModels.{u, u} _

/-- Canonical generator map `ι : α → FreeTenseDRL α`. -/
def var (α : Type u) (a : α) : FreeTenseDRL α :=
  FreeAlgebra.iot tDRLClass.{u} α a

/-- Universal lift of a valuation `v : α → B` to a `TenseDRLHom (FreeTenseDRL α) B`. -/
def liftTense {α : Type u} {B : Type u} [TenseDRLAlgebra B] (v : α → B) :
    TenseDRLHom (FreeTenseDRL α) B :=
  let _ : tDRLLang.Structure B := instTDRLStructureOfAlgebra B
  (tenseDRLHomEquivWithStr (instStructure_eq α) rfl).symm
    (FreeAlgebra.liftOfMem (mem_tDRLClass B) v)

@[simp] lemma liftTense_var {α : Type u} {B : Type u} [TenseDRLAlgebra B] (v : α → B) (a : α) :
    liftTense v (var α a) = v a := rfl

lemma hom_ext {α : Type u} {B : Type u} [TenseDRLAlgebra B]
    {φ₁ φ₂ : TenseDRLHom (FreeTenseDRL α) B}
    (h : ∀ a, φ₁ (var α a) = φ₂ (var α a)) : φ₁ = φ₂ := by
  let _ : tDRLLang.Structure B := instTDRLStructureOfAlgebra B
  let e := tenseDRLHomEquivWithStr (B := B) (instStructure_eq α) rfl
  exact e.injective (FreeAlgebra.hom_ext h)

/-- Universal property of `FreeTenseDRL α` as a bijection
`TenseDRLHom (FreeTenseDRL α) B ≃ (α → B)`. -/
def liftTenseEquiv (α : Type u) (B : Type u) [TenseDRLAlgebra B] :
    TenseDRLHom (FreeTenseDRL α) B ≃ (α → B) where
  toFun φ a := φ (var α a)
  invFun := liftTense
  left_inv _ := hom_ext fun _ ↦ rfl
  right_inv _ := rfl

/-- Functorial action `F_{tDRL}(l) : FreeTenseDRL α → FreeTenseDRL β` extending `l : α → β`. -/
def map {α β : Type u} (l : α → β) : TenseDRLHom (FreeTenseDRL α) (FreeTenseDRL β) :=
  liftTense (var β ∘ l)

@[simp] lemma map_var {α β : Type u} (l : α → β) (a : α) :
    map l (var α a) = var β (l a) := rfl

end FreeTenseDRL

/-- The free strong tense ICRDL-algebra `F_{tICRL}(α)` over generator type `α : Type u`, defined as
`FirstOrder.Language.FreeAlgebra tICRLClass.{u} α`. -/
abbrev FreeTenseICRL (α : Type u) : Type u :=
  FreeAlgebra tICRLClass.{u} α

namespace FreeTenseICRL

/-- Canonical `StrongTenseICRDLAlgebra` instance on `FreeTenseICRL α`. -/
instance instStrongTenseICRDLAlgebra (α : Type u) :
    StrongTenseICRDLAlgebra (FreeTenseICRL α) :=
  strongTenseICRDLAlgebraOfModels.{u, u} fun _ he ↦
    FreeAlgebra.satisfiesEquation_of_equationalCongruence α
      (mem_finEquationalTheory_iff_equationalCongruence.mp he)

lemma instStructure_eq (α : Type u) :
    instTICRLStructureOfAlgebra (FreeTenseICRL α) =
      FreeAlgebra.instStructureFreeAlgebra tICRLClass.{u} α :=
  instTICRLStructure_strongTenseICRDLAlgebraOfModels.{u, u} _

/-- Canonical generator map `ι : α → FreeTenseICRL α`. -/
def var (α : Type u) (a : α) : FreeTenseICRL α :=
  FreeAlgebra.iot tICRLClass.{u} α a

/-- Universal lift of a valuation `v : α → M` to a `TenseICRDLHom (FreeTenseICRL α) M`. -/
def liftTense {α : Type u} {M : Type u} [StrongTenseICRDLAlgebra M] (v : α → M) :
    TenseICRDLHom (FreeTenseICRL α) M :=
  let _ : tICRLLang.Structure M := instTICRLStructureOfAlgebra M
  (tenseICRDLHomEquivWithStr (instStructure_eq α) rfl).symm
    (FreeAlgebra.liftOfMem (mem_tICRLClass M) v)

@[simp] lemma liftTense_var {α : Type u} {M : Type u} [StrongTenseICRDLAlgebra M]
    (v : α → M) (a : α) : liftTense v (var α a) = v a := rfl

lemma hom_ext {α : Type u} {M : Type u} [StrongTenseICRDLAlgebra M]
    {φ₁ φ₂ : TenseICRDLHom (FreeTenseICRL α) M}
    (h : ∀ a, φ₁ (var α a) = φ₂ (var α a)) : φ₁ = φ₂ := by
  let _ : tICRLLang.Structure M := instTICRLStructureOfAlgebra M
  let e := tenseICRDLHomEquivWithStr (M := M) (instStructure_eq α) rfl
  exact e.injective (FreeAlgebra.hom_ext h)

/-- Universal property of `FreeTenseICRL α` as a bijection
`TenseICRDLHom (FreeTenseICRL α) M ≃ (α → M)`. -/
def liftTenseEquiv (α : Type u) (M : Type u) [StrongTenseICRDLAlgebra M] :
    TenseICRDLHom (FreeTenseICRL α) M ≃ (α → M) where
  toFun φ a := φ (var α a)
  invFun := liftTense
  left_inv _ := hom_ext fun _ ↦ rfl
  right_inv _ := rfl

/-- Functorial action `F_{tICRL}(l) : FreeTenseICRL α → FreeTenseICRL β` extending `l : α → β`. -/
def map {α β : Type u} (l : α → β) : TenseICRDLHom (FreeTenseICRL α) (FreeTenseICRL β) :=
  liftTense (var β ∘ l)

@[simp] lemma map_var {α β : Type u} (l : α → β) (a : α) :
    map l (var α a) = var β (l a) := rfl

end FreeTenseICRL

/-! ### Lemma 40, Corollary 41, Theorem 42, and Corollary 43 -/

/-- Element `x ⊔ c` in `ConeAlgebra A`. -/
def conePos {A : Type u} [TenseDRLAlgebra A] (x : A) : ConeAlgebra A :=
  ⟨x ⊔ DRLAlgebra.center, le_sup_right⟩

/-- Element `~x ⊔ c` in `ConeAlgebra A`. -/
def coneNeg {A : Type u} [TenseDRLAlgebra A] (x : A) : ConeAlgebra A :=
  ⟨DRLAlgebra.inv x ⊔ DRLAlgebra.center, le_sup_right⟩

lemma conePos_mul_coneNeg {A : Type u} [TenseDRLAlgebra A] (x : A) :
    conePos x * coneNeg x = ⊥ :=
  (betaHom A x).mul_eq_bot

/-- General `α`-indexed adjunction equivalence: for any `StrongTenseICRDLAlgebra A` and pairs
`a, b : α → A` with `a i * b i = ⊥` for all `i : α`, there is a unique
`TenseICRDLHom (ConeAlgebra (FreeTenseDRL α)) A` sending `conePos (var α i) ↦ a i` and
`coneNeg (var α i) ↦ b i`. -/
theorem existsUnique_hom_cone_free {α : Type u} {A : Type u} [StrongTenseICRDLAlgebra A]
    (a b : α → A) (hab : ∀ i, a i * b i = ⊥) :
    ∃! ψ : TenseICRDLHom (ConeAlgebra (FreeTenseDRL α)) A,
      (∀ i, ψ (conePos (FreeTenseDRL.var α i)) = a i) ∧
      (∀ i, ψ (coneNeg (FreeTenseDRL.var α i)) = b i) := by
  let ε : α → KalmanAlgebra A := fun i ↦ ⟨a i, b i, hab i⟩
  let h : TenseDRLHom (FreeTenseDRL α) (KalmanAlgebra A) := FreeTenseDRL.liftTense ε
  let ψ : TenseICRDLHom (ConeAlgebra (FreeTenseDRL α)) A :=
    TenseICRDLHom.comp (alphaInvHom A) (ConeAlgebra.map h)
  refine ⟨ψ, ⟨?_, ?_⟩, ?_⟩
  · intro i
    change (h (FreeTenseDRL.var α i ⊔ DRLAlgebra.center)).fst = a i
    rw [h.map_sup, h.map_center, FreeTenseDRL.liftTense_var]
    exact sup_bot_eq (a i)
  · intro i
    change (h (DRLAlgebra.inv (FreeTenseDRL.var α i) ⊔ DRLAlgebra.center)).fst = b i
    rw [h.map_sup, h.map_inv, h.map_center, FreeTenseDRL.liftTense_var]
    exact sup_bot_eq (b i)
  · rintro ψ' ⟨hψ1, hψ2⟩
    let ψ_star : TenseDRLHom (FreeTenseDRL α) (KalmanAlgebra A) :=
      TenseDRLHom.comp (KalmanAlgebra.map ψ') (betaHom (FreeTenseDRL α))
    have hstar_eq : ψ_star = h := by
      apply FreeTenseDRL.hom_ext
      intro i
      apply KalmanAlgebra.ext
      · exact hψ1 i
      · exact hψ2 i
    have hadj : TenseICRDLHom.comp (alphaInvHom A) (ConeAlgebra.map ψ_star) = ψ' := by
      apply TenseICRDLHom.ext
      intro u
      change (KalmanAlgebra.map ψ' (betaHom (FreeTenseDRL α) u.val)).fst = ψ' u
      change ψ' ⟨u.val ⊔ DRLAlgebra.center, le_sup_right⟩ = ψ' u
      congr 1
      exact ConeAlgebra.ext (sup_of_le_left u.center_le)
    rw [← hadj, hstar_eq]

/-- For every strong tense ICRDL-algebra `A` and `a, b : A` with `a * b = ⊥`, there exists a
unique homomorphism `ψ : ConeAlgebra (FreeTenseDRL (ULift.{u} (Fin 1))) → A` sending `z ⊔ c ↦ a`
and `~z ⊔ c ↦ b`. -/
theorem existsUnique_hom_cone_free1 {A : Type u} [StrongTenseICRDLAlgebra A]
    (a b : A) (hab : a * b = ⊥) :
    let z := FreeTenseDRL.var (ULift.{u} (Fin 1)) (ULift.up 0)
    ∃! ψ : TenseICRDLHom (ConeAlgebra (FreeTenseDRL (ULift.{u} (Fin 1)))) A,
      ψ (conePos z) = a ∧ ψ (coneNeg z) = b := by
  intro z
  obtain ⟨ψ, ⟨h1, h2⟩, huniq⟩ := existsUnique_hom_cone_free (α := ULift.{u} (Fin 1))
    (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ hab)
  refine ⟨ψ, ⟨h1 (ULift.up 0), h2 (ULift.up 0)⟩, fun ψ' ⟨h1', h2'⟩ ↦ huniq ψ' ⟨?_, ?_⟩⟩
  · rintro ⟨i⟩; fin_cases i; exact h1'
  · rintro ⟨i⟩; fin_cases i; exact h2'

/-- For every strong tense ICRDL-algebra `A` and `a₁, a₂, b₁, b₂ : A` with `a₁ * b₁ = ⊥` and
`a₂ * b₂ = ⊥`, there exists a unique homomorphism
`μ : ConeAlgebra (FreeTenseDRL (ULift.{u} (Fin 2))) → A` sending `x ⊔ c ↦ a₁`, `y ⊔ c ↦ a₂`,
`~x ⊔ c ↦ b₁`, and `~y ⊔ c ↦ b₂`. -/
theorem existsUnique_hom_cone_free2 {A : Type u} [StrongTenseICRDLAlgebra A]
    (a₁ a₂ b₁ b₂ : A) (h₁ : a₁ * b₁ = ⊥) (h₂ : a₂ * b₂ = ⊥) :
    let x := FreeTenseDRL.var (ULift.{u} (Fin 2)) (ULift.up 0)
    let y := FreeTenseDRL.var (ULift.{u} (Fin 2)) (ULift.up 1)
    ∃! μ : TenseICRDLHom (ConeAlgebra (FreeTenseDRL (ULift.{u} (Fin 2)))) A,
      μ (conePos x) = a₁ ∧ μ (conePos y) = a₂ ∧
      μ (coneNeg x) = b₁ ∧ μ (coneNeg y) = b₂ := by
  intro x y
  let aVec : ULift.{u} (Fin 2) → A := fun i ↦ if i.down = 0 then a₁ else a₂
  let bVec : ULift.{u} (Fin 2) → A := fun i ↦ if i.down = 0 then b₁ else b₂
  have hab : ∀ i, aVec i * bVec i = ⊥ := by
    rintro ⟨i⟩; fin_cases i
    · exact h₁
    · exact h₂
  obtain ⟨μ, ⟨ha, hb⟩, huniq⟩ := existsUnique_hom_cone_free aVec bVec hab
  refine ⟨μ, ⟨ha (ULift.up 0), ha (ULift.up 1), hb (ULift.up 0), hb (ULift.up 1)⟩,
    fun μ' ⟨hx1, hy1, hx2, hy2⟩ ↦ huniq μ' ⟨?_, ?_⟩⟩
  · rintro ⟨i⟩; fin_cases i
    · exact hx1
    · exact hy1
  · rintro ⟨i⟩; fin_cases i
    · exact hx2
    · exact hy2

section QuotientDescriptions

/-- Canonical homomorphism `h : FreeTenseICRL (α × Fin 2) → ConeAlgebra (FreeTenseDRL α)` sending
`(i, 0) ↦ (x_i ⊔ c)` and `(i, 1) ↦ (~x_i ⊔ c)`. -/
def freeICRLToConeHom (α : Type u) :
    TenseICRDLHom (FreeTenseICRL (α × Fin 2)) (ConeAlgebra (FreeTenseDRL α)) :=
  FreeTenseICRL.liftTense fun p ↦
    if p.2 = 0 then conePos (FreeTenseDRL.var α p.1) else coneNeg (FreeTenseDRL.var α p.1)

@[simp] lemma freeICRLToConeHom_var_zero (α : Type u) (i : α) :
    freeICRLToConeHom α (FreeTenseICRL.var (α × Fin 2) (i, 0)) =
      conePos (FreeTenseDRL.var α i) := rfl

@[simp] lemma freeICRLToConeHom_var_one (α : Type u) (i : α) :
    freeICRLToConeHom α (FreeTenseICRL.var (α × Fin 2) (i, 1)) =
      coneNeg (FreeTenseDRL.var α i) := rfl

/-- The relation congruence `θ_α := Cg({(x_i¹ * x_i², 0) | i : α})` on
`FreeTenseICRL (α × Fin 2)`. -/
def orthoCong (α : Type u) : tICRLLang.Congruence (FreeTenseICRL (α × Fin 2)) :=
  Congruence.conGenSet
    {q | ∃ i : α,
      q = (FreeTenseICRL.var (α × Fin 2) (i, 0) * FreeTenseICRL.var (α × Fin 2) (i, 1), ⊥)}

/-- General quotient isomorphism for any congruence `c` equal to `orthoCong α`:
`c.Quotient ≃[tICRLLang] ConeAlgebra (FreeTenseDRL α)`. -/
def quotEqOrthoEquivConeFree {α : Type u}
    (c : tICRLLang.Congruence (FreeTenseICRL (α × Fin 2))) (hc : c = orthoCong α) :
    let _ : tICRLLang.Structure (ConeAlgebra (FreeTenseDRL α)) :=
      instTICRLStructureOfAlgebra (ConeAlgebra (FreeTenseDRL α))
    c.Quotient ≃[tICRLLang] ConeAlgebra (FreeTenseDRL α) := by
  let _ : tICRLLang.Structure (ConeAlgebra (FreeTenseDRL α)) :=
    instTICRLStructureOfAlgebra (ConeAlgebra (FreeTenseDRL α))
  let hHom : FreeTenseICRL (α × Fin 2) →[tICRLLang] ConeAlgebra (FreeTenseDRL α) :=
    tenseICRDLHomEquivWithStr (FreeTenseICRL.instStructure_eq (α × Fin 2)) rfl
      (freeICRLToConeHom α)
  have hker : c ≤ Congruence.ker hHom := by
    rw [hc, orthoCong, Congruence.conGenSet_le_iff]
    rintro _ ⟨i, rfl⟩
    change freeICRLToConeHom α
        (FreeTenseICRL.var (α × Fin 2) (i, 0) * FreeTenseICRL.var (α × Fin 2) (i, 1)) =
      freeICRLToConeHom α ⊥
    rw [(freeICRLToConeHom α).map_mul, (freeICRLToConeHom α).map_bot,
      freeICRLToConeHom_var_zero, freeICRLToConeHom_var_one, conePos_mul_coneNeg]
  let fwd : c.Quotient →[tICRLLang] ConeAlgebra (FreeTenseDRL α) :=
    c.lift hHom hker
  let _ : StrongTenseICRDLAlgebra c.Quotient :=
    quotientStrongTenseICRDLAlgebra (FreeTenseICRL.instStructure_eq (α × Fin 2)) c
  have hstrQ : instTICRLStructureOfAlgebra c.Quotient = c.instStructureQuotient :=
    instTICRLStructure_quotientStrongTenseICRDLAlgebra
      (FreeTenseICRL.instStructure_eq (α × Fin 2)) c
  let quotTenseHom : TenseICRDLHom (FreeTenseICRL (α × Fin 2)) c.Quotient :=
    (tenseICRDLHomEquivWithStr (FreeTenseICRL.instStructure_eq (α × Fin 2)) hstrQ).symm c.quotMk
  have horthoQ : ∀ i : α,
      quotTenseHom (FreeTenseICRL.var (α × Fin 2) (i, 0)) *
      quotTenseHom (FreeTenseICRL.var (α × Fin 2) (i, 1)) = ⊥ := by
    intro i
    rw [← quotTenseHom.map_mul, ← quotTenseHom.map_bot]
    exact c.quotMk_eq_iff.mpr (hc ▸ Congruence.le_conGenSet_of_mem ⟨i, rfl⟩)
  let ε : α → KalmanAlgebra c.Quotient := fun i ↦
    ⟨quotTenseHom (FreeTenseICRL.var (α × Fin 2) (i, 0)),
     quotTenseHom (FreeTenseICRL.var (α × Fin 2) (i, 1)),
     horthoQ i⟩
  let hLift : TenseDRLHom (FreeTenseDRL α) (KalmanAlgebra c.Quotient) :=
    FreeTenseDRL.liftTense ε
  let invTense : TenseICRDLHom (ConeAlgebra (FreeTenseDRL α)) c.Quotient :=
    TenseICRDLHom.comp (alphaInvHom c.Quotient) (ConeAlgebra.map hLift)
  have hinv0 : ∀ i : α, invTense (conePos (FreeTenseDRL.var α i)) =
      quotTenseHom (FreeTenseICRL.var (α × Fin 2) (i, 0)) := by
    intro i
    change (hLift (FreeTenseDRL.var α i ⊔ DRLAlgebra.center)).fst = _
    rw [hLift.map_sup, hLift.map_center, FreeTenseDRL.liftTense_var]
    exact sup_bot_eq _
  have hinv1 : ∀ i : α, invTense (coneNeg (FreeTenseDRL.var α i)) =
      quotTenseHom (FreeTenseICRL.var (α × Fin 2) (i, 1)) := by
    intro i
    change (hLift (DRLAlgebra.inv (FreeTenseDRL.var α i) ⊔ DRLAlgebra.center)).fst = _
    rw [hLift.map_sup, hLift.map_inv, hLift.map_center, FreeTenseDRL.liftTense_var]
    exact sup_bot_eq _
  let bwd : ConeAlgebra (FreeTenseDRL α) →[tICRLLang] c.Quotient :=
    tenseICRDLHomEquivWithStr rfl hstrQ invTense
  have h_left : bwd.comp fwd = Hom.id tICRLLang c.Quotient := by
    apply Congruence.hom_ext
    rw [Hom.comp_assoc, Congruence.lift_comp_quotMk, Hom.id_comp]
    have hcomp_tense : TenseICRDLHom.comp invTense (freeICRLToConeHom α) = quotTenseHom := by
      apply FreeTenseICRL.hom_ext
      rintro ⟨i, j⟩
      fin_cases j
      · exact hinv0 i
      · exact hinv1 i
    apply Hom.ext
    intro x
    exact congr_fun (congrArg TenseICRDLHom.toFun hcomp_tense) x
  have h_right : fwd.comp bwd = Hom.id tICRLLang (ConeAlgebra (FreeTenseDRL α)) := by
    let fwdTense : TenseICRDLHom c.Quotient (ConeAlgebra (FreeTenseDRL α)) :=
      (tenseICRDLHomEquivWithStr hstrQ rfl).symm fwd
    obtain ⟨_, _, huniq⟩ := existsUnique_hom_cone_free
      (fun i ↦ conePos (FreeTenseDRL.var α i))
      (fun i ↦ coneNeg (FreeTenseDRL.var α i))
      (fun i ↦ conePos_mul_coneNeg (FreeTenseDRL.var α i))
    have h_id_eq := huniq (TenseICRDLHom.id _) ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    have h_comp_eq : TenseICRDLHom.comp fwdTense invTense = TenseICRDLHom.id _ := by
      refine (huniq (TenseICRDLHom.comp fwdTense invTense) ⟨?_, ?_⟩).trans h_id_eq.symm
      · intro i
        change fwd (invTense (conePos (FreeTenseDRL.var α i))) = conePos (FreeTenseDRL.var α i)
        rw [hinv0 i]
        exact c.lift_quotMk hHom hker _
      · intro i
        change fwd (invTense (coneNeg (FreeTenseDRL.var α i))) = coneNeg (FreeTenseDRL.var α i)
        rw [hinv1 i]
        exact c.lift_quotMk hHom hker _
    apply Hom.ext
    intro u
    exact congr_fun (congrArg TenseICRDLHom.toFun h_comp_eq) u
  exact
    { toFun := fwd
      invFun := bwd
      left_inv q := DFunLike.congr_fun h_left q
      right_inv u := DFunLike.congr_fun h_right u
      map_fun' := fwd.map_fun'
      map_rel' {_} r _ := Empty.elim r }

/-- Principal congruence `Cg(x * y, 0)` on `FreeTenseICRL (ULift (Fin 1) × Fin 2)`. -/
def thetaFree1 : tICRLLang.Congruence (FreeTenseICRL (ULift.{u} (Fin 1) × Fin 2)) :=
  Congruence.principal
    (FreeTenseICRL.var _ (ULift.up 0, 0) * FreeTenseICRL.var _ (ULift.up 0, 1)) ⊥

lemma thetaFree1_eq_orthoCong :
    thetaFree1.{u} = orthoCong (ULift.{u} (Fin 1)) := by
  rw [thetaFree1, ← Congruence.conGenSet_singleton, orthoCong]
  congr 1
  ext q
  simp only [Set.mem_singleton_iff]
  exact ⟨fun h ↦ ⟨ULift.up 0, h⟩, fun ⟨⟨i⟩, h⟩ ↦ by fin_cases i; exact h⟩

/-- First-order isomorphism `C(F_{tDRL}(1)) ≃[tICRLLang] F_{tICRL}(2) / Cg(x * y, 0)`. -/
def coneFree1EquivQuot :
    let _ : tICRLLang.Structure (ConeAlgebra (FreeTenseDRL (ULift.{u} (Fin 1)))) :=
      instTICRLStructureOfAlgebra _
    ConeAlgebra (FreeTenseDRL (ULift.{u} (Fin 1))) ≃[tICRLLang] thetaFree1.{u}.Quotient :=
  let _ : tICRLLang.Structure (ConeAlgebra (FreeTenseDRL (ULift.{u} (Fin 1)))) :=
    instTICRLStructureOfAlgebra _
  (quotEqOrthoEquivConeFree thetaFree1.{u} thetaFree1_eq_orthoCong).symm

/-- `TenseICRDLEquiv` isomorphism between `ConeAlgebra (FreeTenseDRL (ULift (Fin 1)))` and the
quotient `StrongTenseICRDLAlgebra` `thetaFree1.Quotient`. -/
def coneFree1TenseEquiv :
    let _ : StrongTenseICRDLAlgebra thetaFree1.{u}.Quotient :=
      quotientStrongTenseICRDLAlgebra (FreeTenseICRL.instStructure_eq _) thetaFree1.{u}
    TenseICRDLEquiv (ConeAlgebra (FreeTenseDRL (ULift.{u} (Fin 1)))) thetaFree1.{u}.Quotient := by
  let _ : tICRLLang.Structure (ConeAlgebra (FreeTenseDRL (ULift.{u} (Fin 1)))) :=
    instTICRLStructureOfAlgebra _
  let _ : StrongTenseICRDLAlgebra thetaFree1.{u}.Quotient :=
    quotientStrongTenseICRDLAlgebra (FreeTenseICRL.instStructure_eq _) thetaFree1.{u}
  exact TenseICRDLEquiv.ofLangEquiv rfl
    (instTICRLStructure_quotientStrongTenseICRDLAlgebra
      (FreeTenseICRL.instStructure_eq _) thetaFree1.{u})
    coneFree1EquivQuot.{u}

/-- Congruence `θ := Cg(x₁¹ * x₁², 0) ⊔ Cg(x₂¹ * x₂², 0)` on
`FreeTenseICRL (ULift (Fin 2) × Fin 2)`. -/
def thetaFree2 : tICRLLang.Congruence (FreeTenseICRL (ULift.{u} (Fin 2) × Fin 2)) :=
  Congruence.principal
      (FreeTenseICRL.var _ (ULift.up 0, 0) * FreeTenseICRL.var _ (ULift.up 0, 1)) ⊥ ⊔
    Congruence.principal
      (FreeTenseICRL.var _ (ULift.up 1, 0) * FreeTenseICRL.var _ (ULift.up 1, 1)) ⊥

lemma thetaFree2_eq_orthoCong :
    thetaFree2.{u} = orthoCong (ULift.{u} (Fin 2)) := by
  apply le_antisymm
  · rw [thetaFree2, sup_le_iff, Congruence.principal_le_iff, Congruence.principal_le_iff]
    exact ⟨Congruence.le_conGenSet_of_mem ⟨ULift.up 0, rfl⟩,
      Congruence.le_conGenSet_of_mem ⟨ULift.up 1, rfl⟩⟩
  · rw [orthoCong, Congruence.conGenSet_le_iff]
    rintro _ ⟨⟨i⟩, rfl⟩
    fin_cases i
    · exact le_sup_left (a := Congruence.principal _ _) (Congruence.self_principal _ _)
    · exact le_sup_right (b := Congruence.principal _ _) (Congruence.self_principal _ _)

/-- First-order isomorphism
`C(F_{tDRL}(2)) ≃[tICRLLang] F_{tICRL}(X_2) / (Cg(x₁¹ * x₁², 0) ⊔ Cg(x₂¹ * x₂², 0))`. -/
def coneFree2EquivQuot :
    let _ : tICRLLang.Structure (ConeAlgebra (FreeTenseDRL (ULift.{u} (Fin 2)))) :=
      instTICRLStructureOfAlgebra _
    ConeAlgebra (FreeTenseDRL (ULift.{u} (Fin 2))) ≃[tICRLLang] thetaFree2.{u}.Quotient :=
  let _ : tICRLLang.Structure (ConeAlgebra (FreeTenseDRL (ULift.{u} (Fin 2)))) :=
    instTICRLStructureOfAlgebra _
  (quotEqOrthoEquivConeFree thetaFree2.{u} thetaFree2_eq_orthoCong).symm

/-- `TenseICRDLEquiv` isomorphism between `ConeAlgebra (FreeTenseDRL (ULift (Fin 2)))` and
`thetaFree2.Quotient`. -/
def coneFree2TenseEquiv :
    let _ : StrongTenseICRDLAlgebra thetaFree2.{u}.Quotient :=
      quotientStrongTenseICRDLAlgebra (FreeTenseICRL.instStructure_eq _) thetaFree2.{u}
    TenseICRDLEquiv (ConeAlgebra (FreeTenseDRL (ULift.{u} (Fin 2)))) thetaFree2.{u}.Quotient := by
  let _ : tICRLLang.Structure (ConeAlgebra (FreeTenseDRL (ULift.{u} (Fin 2)))) :=
    instTICRLStructureOfAlgebra _
  let _ : StrongTenseICRDLAlgebra thetaFree2.{u}.Quotient :=
    quotientStrongTenseICRDLAlgebra (FreeTenseICRL.instStructure_eq _) thetaFree2.{u}
  exact TenseICRDLEquiv.ofLangEquiv rfl
    (instTICRLStructure_quotientStrongTenseICRDLAlgebra
      (FreeTenseICRL.instStructure_eq _) thetaFree2.{u})
    coneFree2EquivQuot.{u}

end QuotientDescriptions

end Papers.arxiv_2312_10876
