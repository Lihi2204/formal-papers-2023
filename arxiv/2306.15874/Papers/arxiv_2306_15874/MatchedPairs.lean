module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-song Peng, Yi Zhang, "Extending
   structures of Rota-Baxter Lie algebras", arXiv:2306.15874, https://arxiv.org/abs/2306.15874.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15874.Classification
public import TauCeti.Algebra.Lie.GeneralLinear.Borel

/-!
# Matched Pairs, Bicrossed Products, and the Factorization Problem

Formalizes Section 3.2 (`main.tex`, lines 696–728) of Xiao-song
Peng and Yi Zhang, *"Extending structures of Rota-Baxter Lie algebras"* (`arXiv:2306.15874v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): bicrossed products
(`f = 0`, `P1 = 0`), `[LS23, Proposition 3.14]`, embedding into `H2RBLie` (Problem 3.7),
and a non-abelian witness on $\mathfrak{gl}_2(\mathbb{Q})$.
-/

public section

namespace Papers.arxiv_2306_15874

/-! ### 1. Matched Pairs and Bicrossed Products -/

section BicrossedExtendingData

variable {k : Type*} [CommRing k] {g V : Type*} [AddCommGroup g] [Module k g]
  [LieRing V] [LieAlgebra k V] (tril : V →ₗ[k] g →ₗ[k] V) (trir : V →ₗ[k] g →ₗ[k] g)
  (P2 : V →ₗ[k] V)

/-- Extending datum associated to `(tril, trir)` and `P2` with `f = 0` and `P1 = 0`. -/
def bicrossedExtendingMaps : ExtendingMaps k g V where
  tril := tril; trir := trir; f := 0
  bracketV := LinearMap.mk₂' k k (fun x y : V ↦ ⁅x, y⁆) add_lie smul_lie lie_add lie_smul
  P1 := 0; P2 := P2

/-- Definitional unfolding of `bicrossedExtendingMaps`. -/
theorem bicrossedExtendingMaps_def : bicrossedExtendingMaps tril trir P2 =
    { tril := tril, trir := trir, f := 0,
      bracketV := LinearMap.mk₂' k k (fun x y : V ↦ ⁅x, y⁆) add_lie smul_lie lie_add lie_smul,
      P1 := 0, P2 := P2 } := by rfl

/-- The `tril` component of `bicrossedExtendingMaps`. -/
@[simp, grind =] theorem bicrossedExtendingMaps_tril :
    (bicrossedExtendingMaps tril trir P2).tril = tril := by rfl

/-- The `trir` component of `bicrossedExtendingMaps`. -/
@[simp, grind =] theorem bicrossedExtendingMaps_trir :
    (bicrossedExtendingMaps tril trir P2).trir = trir := by rfl

/-- The `f` component of `bicrossedExtendingMaps` vanishes. -/
@[simp, grind =] theorem bicrossedExtendingMaps_f :
    (bicrossedExtendingMaps tril trir P2).f = 0 := by rfl

/-- Evaluation of `bracketV` for `bicrossedExtendingMaps`. -/
@[simp, grind =] theorem bicrossedExtendingMaps_bracketV (x y : V) :
    (bicrossedExtendingMaps tril trir P2).bracketV x y = ⁅x, y⁆ := by rfl

/-- The `P1` component of `bicrossedExtendingMaps` vanishes. -/
@[simp, grind =] theorem bicrossedExtendingMaps_P1 :
    (bicrossedExtendingMaps tril trir P2).P1 = 0 := by rfl

/-- The `P2` component of `bicrossedExtendingMaps`. -/
@[simp, grind =] theorem bicrossedExtendingMaps_P2 :
    (bicrossedExtendingMaps tril trir P2).P2 = P2 := by rfl

end BicrossedExtendingData

section BicrossedCharacterization

variable {k : Type*} [CommRing k] {g V : Type*}
  [LieRing g] [LieAlgebra k g] [LieRing V] [LieAlgebra k V]

/-- Specialization of unified products to matched pairs (`main.tex:713`). -/
theorem isExtendingStructure_bicrossedExtendingMaps_iff {lam : k} {P_g : g →ₗ[k] g}
    (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g) (tril : V →ₗ[k] g →ₗ[k] V)
    (trir : V →ₗ[k] g →ₗ[k] g) (P2 : V →ₗ[k] V) :
    IsExtendingStructure lam P_g (bicrossedExtendingMaps tril trir P2) ↔
      LieAlgebra.IsRotaBaxterMatchedPair lam P_g P2 trir tril := by
  rw [isExtendingStructure_iff, isLieExtendingStructure_iff,
    isRotaBaxterExtendingCompatibility_iff, LieAlgebra.isRotaBaxterMatchedPair_iff,
    LieAlgebra.isMatchedPair_iff']
  constructor
  · rintro ⟨⟨_, h2, h3, h4, h5, _, _⟩, h8, h9, _, h11⟩
    refine ⟨⟨fun x y a ↦ by simpa using h5 x y a, h2, h3, h4⟩, hP_g,
      fun x y ↦ ?_, fun x a ↦ ?_, fun x a ↦ ?_⟩
    · have hxy := h11 x y
      simp only [bicrossedExtendingMaps_P2, bicrossedExtendingMaps_bracketV,
        bicrossedExtendingMaps_tril, bicrossedExtendingMaps_P1, LinearMap.zero_apply, map_zero,
        add_zero, sub_zero] at hxy
      rw [map_add, map_add, map_smul, ← sub_eq_zero, ← hxy]; abel
    · have hxa := h8 a x
      simp only [bicrossedExtendingMaps_P1, LinearMap.zero_apply, lie_zero,
        bicrossedExtendingMaps_trir, bicrossedExtendingMaps_P2, zero_sub,
        bicrossedExtendingMaps_tril, add_zero, map_zero, sub_zero, smul_zero] at hxa
      rw [map_add, map_add, map_smul, ← sub_eq_zero, ← neg_eq_zero, ← hxa]; abel
    · have hxa := h9 a x
      simp only [bicrossedExtendingMaps_tril, bicrossedExtendingMaps_P2] at hxa
      rw [map_add, map_add, map_smul, ← sub_eq_zero, ← hxa]; abel
  · rintro ⟨⟨h1, h2, h3, h4⟩, _, hP2, hlrb, hrrb⟩
    refine ⟨⟨⟨fun _ ↦ rfl, fun _ ↦ lie_self _⟩, h2, h3, h4,
      fun x y a ↦ by simpa using h1 x y a, fun _ _ _ ↦ by simp,
      fun x y z ↦ by simpa using lie_jacobi x y z⟩,
      fun a x ↦ ?_, fun a x ↦ ?_, fun _ _ ↦ by simp, fun x y ↦ ?_⟩
    · have hx := hlrb x a; simp only [map_add, map_smul] at hx; simp [hx]; abel
    · have hx := hrrb x a; simp only [map_add, map_smul] at hx; simp [hx]; abel
    · have hxy := hP2.map_lie_map x y; simp only [map_add, map_smul] at hxy; simp [hxy]; abel

end BicrossedCharacterization

section BicrossedProducts

/-- Bundled matched pair `(trir, tril)` of weighted Rota–Baxter Lie algebras `(g, P_g)` and
`(h, P_h)` of weight `lam` (`[LS23, Definition 3.12]`, `main.tex:709–713`). -/
@[ext] structure RotaBaxterMatchedPair {k : Type*} [CommRing k] {g h : Type*}
    [LieRing g] [LieAlgebra k g] [LieRing h] [LieAlgebra k h]
    (lam : k) (P_g : g →ₗ[k] g) (P_h : h →ₗ[k] h) where
  /-- Left-like mutual action `▷ : h → g → g`. -/
  trir : h →ₗ[k] g →ₗ[k] g
  /-- Right-like mutual action `◁ : h → g → h`. -/
  tril : h →ₗ[k] g →ₗ[k] h
  /-- Proof that `(P_g, P_h, trir, tril)` is a weight-`lam` Rota–Baxter Lie matched pair. -/
  isMatched : LieAlgebra.IsRotaBaxterMatchedPair lam P_g P_h trir tril

variable {k : Type*} [CommRing k] {lam : k} {g h : Type*}
  [LieRing g] [LieAlgebra k g] [LieRing h] [LieAlgebra k h] {P_g : g →ₗ[k] g} {P_h : h →ₗ[k] h}

/-- `P_g` is a weight-`lam` Rota–Baxter Lie operator for `M`. -/
theorem RotaBaxterMatchedPair.isRotaBaxter_fst (M : RotaBaxterMatchedPair lam P_g P_h) :
    LieAlgebra.IsRotaBaxterLieOperator lam P_g := M.isMatched.2.1

/-- `P_h` is a weight-`lam` Rota–Baxter Lie operator for `M`. -/
theorem RotaBaxterMatchedPair.isRotaBaxter_snd (M : RotaBaxterMatchedPair lam P_g P_h) :
    LieAlgebra.IsRotaBaxterLieOperator lam P_h := M.isMatched.2.2.1

/-- View a `RotaBaxterMatchedPair` as an `ExtendingStructure`. -/
def RotaBaxterMatchedPair.toExtendingStructure (M : RotaBaxterMatchedPair lam P_g P_h) :
    ExtendingStructure lam P_g h :=
  ⟨bicrossedExtendingMaps M.tril M.trir P_h,
    (isExtendingStructure_bicrossedExtendingMaps_iff M.isRotaBaxter_fst M.tril M.trir P_h).2
      M.isMatched⟩

/-- Definitional unfolding of `RotaBaxterMatchedPair.toExtendingStructure`. -/
theorem RotaBaxterMatchedPair.toExtendingStructure_def (M : RotaBaxterMatchedPair lam P_g P_h) :
    M.toExtendingStructure = ⟨bicrossedExtendingMaps M.tril M.trir P_h,
      (isExtendingStructure_bicrossedExtendingMaps_iff M.isRotaBaxter_fst M.tril M.trir P_h).2
        M.isMatched⟩ := by rfl

/-- Underlying extending datum of `M.toExtendingStructure`. -/
@[simp, grind =] theorem RotaBaxterMatchedPair.toExtendingStructure_val
    (M : RotaBaxterMatchedPair lam P_g P_h) :
    M.toExtendingStructure.1 = bicrossedExtendingMaps M.tril M.trir P_h := by rfl

/-- Bundled bicrossed product Rota–Baxter Lie algebra `g ⋈ h` associated to `M`. -/
abbrev BicrossedProduct (M : RotaBaxterMatchedPair lam P_g P_h) : Type _ :=
  UnifiedProduct M.toExtendingStructure

/-- Rota–Baxter operator `P(a, x) = (P_g a, P_h x)` on `BicrossedProduct M`. -/
def bicrossedOp (M : RotaBaxterMatchedPair lam P_g P_h) :
    BicrossedProduct M →ₗ[k] BicrossedProduct M := unifiedOp M.toExtendingStructure

/-- Definitional unfolding of `bicrossedOp`. -/
theorem bicrossedOp_def (M : RotaBaxterMatchedPair lam P_g P_h) :
    bicrossedOp M = unifiedOp M.toExtendingStructure := by rfl

/-- First component of `bicrossedOp M u`. -/
@[simp, grind =] theorem bicrossedOp_fst (M : RotaBaxterMatchedPair lam P_g P_h)
    (u : BicrossedProduct M) : (bicrossedOp M u).fst = P_g u.fst := by
  change P_g u.fst + 0 = P_g u.fst; exact add_zero _

/-- Second component of `bicrossedOp M u`. -/
@[simp, grind =] theorem bicrossedOp_snd (M : RotaBaxterMatchedPair lam P_g P_h)
    (u : BicrossedProduct M) : (bicrossedOp M u).snd = P_h u.snd := by rfl

/-- `bicrossedOp M` is a Rota–Baxter Lie operator of weight `lam`. -/
theorem isRotaBaxterLieOperator_bicrossedOp (M : RotaBaxterMatchedPair lam P_g P_h) :
    LieAlgebra.IsRotaBaxterLieOperator lam (bicrossedOp M) :=
  bicrossedOp_def M ▸ isRotaBaxterLieOperator_unifiedOp M.isRotaBaxter_fst M.toExtendingStructure

/-- Canonical inclusion `(g, P_g) → (BicrossedProduct M, bicrossedOp M)` sending `a ↦ (a, 0)`. -/
def bicrossedInl (M : RotaBaxterMatchedPair lam P_g P_h) :
    LieAlgebra.RotaBaxterLieHom P_g (bicrossedOp M) :=
  { toLieHom := (inlRotaBaxterHom M.toExtendingStructure).toLieHom,
    map_rb' := fun _ ↦ by ext <;> simp }

/-- Underlying map of `bicrossedInl`. -/
theorem bicrossedInl_def (M : RotaBaxterMatchedPair lam P_g P_h) :
    ⇑(bicrossedInl M) = fun a ↦ ⟨a, 0⟩ := by rfl

/-- First component of `bicrossedInl M a`. -/
@[simp, grind =] theorem bicrossedInl_fst (M : RotaBaxterMatchedPair lam P_g P_h) (a : g) :
    (bicrossedInl M a).fst = a := by rfl

/-- Second component of `bicrossedInl M a`. -/
@[simp, grind =] theorem bicrossedInl_snd (M : RotaBaxterMatchedPair lam P_g P_h) (a : g) :
    (bicrossedInl M a).snd = 0 := by rfl

/-- `bicrossedInl M` is injective. -/
theorem bicrossedInl_injective (M : RotaBaxterMatchedPair lam P_g P_h) :
    Function.Injective (bicrossedInl M) := fun _ _ h ↦ congrArg UnifiedProduct.fst h

/-- Canonical inclusion `(h, P_h) → (BicrossedProduct M, bicrossedOp M)` sending `x ↦ (0, x)`. -/
def bicrossedInr (M : RotaBaxterMatchedPair lam P_g P_h) :
    LieAlgebra.RotaBaxterLieHom P_h (bicrossedOp M) :=
  { toFun := fun x ↦ ⟨0, x⟩, map_add' := fun _ _ ↦ by ext <;> simp,
    map_smul' := fun _ _ ↦ by ext <;> simp, map_lie' := fun {_ _} ↦ by ext <;> simp,
    map_rb' := fun _ ↦ by ext <;> simp }

/-- Underlying map of `bicrossedInr`. -/
theorem bicrossedInr_def (M : RotaBaxterMatchedPair lam P_g P_h) :
    ⇑(bicrossedInr M) = fun x ↦ ⟨0, x⟩ := by rfl

/-- First component of `bicrossedInr M x`. -/
@[simp, grind =] theorem bicrossedInr_fst (M : RotaBaxterMatchedPair lam P_g P_h) (x : h) :
    (bicrossedInr M x).fst = 0 := by rfl

/-- Second component of `bicrossedInr M x`. -/
@[simp, grind =] theorem bicrossedInr_snd (M : RotaBaxterMatchedPair lam P_g P_h) (x : h) :
    (bicrossedInr M x).snd = x := by rfl

/-- `bicrossedInr M` is injective. -/
theorem bicrossedInr_injective (M : RotaBaxterMatchedPair lam P_g P_h) :
    Function.Injective (bicrossedInr M) := fun _ _ h ↦ congrArg UnifiedProduct.snd h

/-- Crossed bracket formula `[(0, x), (a, 0)] = (x ▷ a, x ◁ a)` in `BicrossedProduct M`. -/
theorem bicrossedInr_bracket_bicrossedInl (M : RotaBaxterMatchedPair lam P_g P_h)
    (x : h) (a : g) : ⁅bicrossedInr M x, bicrossedInl M a⁆ =
      bicrossedInl M (M.trir x a) + bicrossedInr M (M.tril x a) := by ext <;> simp

end BicrossedProducts

/-! ### 2. The Factorization Problem and Lang–Sheng Proposition 3.14 -/

section Factorization

section SubalgebraHelpers

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Complementary `toSubmodule`s iff `K₁.toSubmodule ⊔ K₂.toSubmodule = ⊤` and `K₁ ⊓ K₂ = ⊥`. -/
theorem isCompl_toSubmodule_iff_sup_eq_top_inf_eq_bot (K₁ K₂ : LieSubalgebra R L) :
    IsCompl K₁.toSubmodule K₂.toSubmodule ↔
      K₁.toSubmodule ⊔ K₂.toSubmodule = ⊤ ∧ K₁ ⊓ K₂ = ⊥ := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, ← LieSubalgebra.inf_toSubmodule,
    ← LieSubalgebra.bot_toSubmodule, LieSubalgebra.toSubmodule_injective.eq_iff, and_comm]

/-- Complementary `toSubmodule`s iff every element splits as `x + y` (`x ∈ K₁, y ∈ K₂`) and
`K₁ ⊓ K₂ = ⊥`. -/
theorem isCompl_toSubmodule_iff_mem_add_and_inf_eq_bot (K₁ K₂ : LieSubalgebra R L) :
    IsCompl K₁.toSubmodule K₂.toSubmodule ↔
      (∀ z : L, ∃ x ∈ K₁, ∃ y ∈ K₂, x + y = z) ∧ K₁ ⊓ K₂ = ⊥ := by
  rw [isCompl_toSubmodule_iff_sup_eq_top_inf_eq_bot, eq_top_iff]
  exact and_congr_left' ⟨fun h z ↦ Submodule.mem_sup.mp (h Submodule.mem_top),
    fun h z _ ↦ let ⟨_, hx, _, hy, hxy⟩ := h z; hxy ▸ Submodule.add_mem_sup hx hy⟩

/-- Complementary `toSubmodule`s yield `K₁ ⊔ K₂ = ⊤` and `K₁ ⊓ K₂ = ⊥`. -/
theorem sup_eq_top_and_inf_eq_bot_of_isCompl_toSubmodule (K₁ K₂ : LieSubalgebra R L)
    (h : IsCompl K₁.toSubmodule K₂.toSubmodule) : K₁ ⊔ K₂ = ⊤ ∧ K₁ ⊓ K₂ = ⊥ := by
  obtain ⟨hs, hi⟩ := (isCompl_toSubmodule_iff_sup_eq_top_inf_eq_bot K₁ K₂).1 h
  refine ⟨eq_top_iff.mpr fun z _ ↦ ?_, hi⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp (hs ▸ Submodule.mem_top : z ∈ _)
  exact (K₁ ⊔ K₂).add_mem ((le_sup_left : K₁ ≤ K₁ ⊔ K₂) hx) ((le_sup_right : K₂ ≤ K₁ ⊔ K₂) hy)

/-- Complementary underlying submodules imply `IsCompl K₁ K₂` in `LieSubalgebra R L`. -/
theorem isCompl_lieSubalgebra_of_isCompl_toSubmodule (K₁ K₂ : LieSubalgebra R L)
    (h : IsCompl K₁.toSubmodule K₂.toSubmodule) : IsCompl K₁ K₂ :=
  let ⟨hs, hi⟩ := sup_eq_top_and_inf_eq_bot_of_isCompl_toSubmodule K₁ K₂ h
  isCompl_iff.mpr ⟨disjoint_iff.mpr hi, codisjoint_iff.mpr hs⟩

end SubalgebraHelpers

section FactorizesDef

variable {k : Type*} [CommRing k] {g h E : Type*}
  [LieRing g] [LieAlgebra k g] [LieRing h] [LieAlgebra k h] [LieRing E] [LieAlgebra k E]

/-- `(E, P_E)` factorizes through `(g, P_g)` and `(h, P_h)` along `i_g, i_h`. -/
def FactorizesThrough (P_g : g →ₗ[k] g) (P_h : h →ₗ[k] h) (P_E : E →ₗ[k] E)
    (i_g : LieAlgebra.RotaBaxterLieHom P_g P_E) (i_h : LieAlgebra.RotaBaxterLieHom P_h P_E) :
    Prop := Function.Injective i_g ∧ Function.Injective i_h ∧
  IsCompl (LinearMap.range i_g.toLinearMap) (LinearMap.range i_h.toLinearMap)

/-- Definitional unfolding of `FactorizesThrough`. -/
theorem factorizesThrough_def (P_g : g →ₗ[k] g) (P_h : h →ₗ[k] h) (P_E : E →ₗ[k] E)
    (i_g : LieAlgebra.RotaBaxterLieHom P_g P_E) (i_h : LieAlgebra.RotaBaxterLieHom P_h P_E) :
    FactorizesThrough P_g P_h P_E i_g i_h = (Function.Injective i_g ∧ Function.Injective i_h ∧
      IsCompl (LinearMap.range i_g.toLinearMap) (LinearMap.range i_h.toLinearMap)) := by rfl

/-- Componentwise characterization of `FactorizesThrough`. -/
@[simp, grind =] theorem factorizesThrough_iff (P_g : g →ₗ[k] g) (P_h : h →ₗ[k] h)
    (P_E : E →ₗ[k] E) (i_g : LieAlgebra.RotaBaxterLieHom P_g P_E)
    (i_h : LieAlgebra.RotaBaxterLieHom P_h P_E) : FactorizesThrough P_g P_h P_E i_g i_h ↔
      Function.Injective i_g ∧ Function.Injective i_h ∧
        IsCompl (LinearMap.range i_g.toLinearMap) (LinearMap.range i_h.toLinearMap) := Iff.rfl

/-- Elementwise sum-and-intersection characterization of `FactorizesThrough`. -/
theorem factorizesThrough_iff_subalgebra {P_g : g →ₗ[k] g} {P_h : h →ₗ[k] h} {P_E : E →ₗ[k] E}
    (i_g : LieAlgebra.RotaBaxterLieHom P_g P_E) (i_h : LieAlgebra.RotaBaxterLieHom P_h P_E) :
    FactorizesThrough P_g P_h P_E i_g i_h ↔ Function.Injective i_g ∧ Function.Injective i_h ∧
      (∀ z : E, ∃ (a : g) (x : h), i_g a + i_h x = z) ∧ i_g.range ⊓ i_h.range = ⊥ := by
  have h1 : i_g.range.toSubmodule = LinearMap.range i_g.toLinearMap := rfl
  have h2 : i_h.range.toSubmodule = LinearMap.range i_h.toLinearMap := rfl
  rw [factorizesThrough_iff, ← h1, ← h2, isCompl_toSubmodule_iff_mem_add_and_inf_eq_bot]
  simp only [LieAlgebra.RotaBaxterLieHom.mem_range, exists_exists_eq_and]

end FactorizesDef

/-- Every bicrossed product `BicrossedProduct M` factorizes through `(g, P_g)` and `(h, P_h)`. -/
theorem bicrossedProduct_factorizesThrough {k : Type*} [CommRing k] {lam : k} {g h : Type*}
    [LieRing g] [LieAlgebra k g] [LieRing h] [LieAlgebra k h]
    {P_g : g →ₗ[k] g} {P_h : h →ₗ[k] h} (M : RotaBaxterMatchedPair lam P_g P_h) :
    FactorizesThrough P_g P_h (bicrossedOp M) (bicrossedInl M) (bicrossedInr M) := by
  rw [factorizesThrough_iff_subalgebra]
  refine ⟨bicrossedInl_injective M, bicrossedInr_injective M,
    fun u ↦ ⟨u.fst, u.snd, by ext <;> simp⟩, eq_bot_iff.mpr fun u hu ↦ ?_⟩
  obtain ⟨a, ha⟩ := (LieAlgebra.RotaBaxterLieHom.mem_range (bicrossedInl M)).1 hu.1
  obtain ⟨x, hx⟩ := (LieAlgebra.RotaBaxterLieHom.mem_range (bicrossedInr M)).1 hu.2
  exact UnifiedProduct.ext (by rw [← hx, bicrossedInr_fst, UnifiedProduct.fst_zero])
    (by rw [← ha, bicrossedInl_snd, UnifiedProduct.snd_zero])

/-- Transporting a bicrossed product along a Rota–Baxter Lie isomorphism yields a factorization
of the codomain (`[LS23, Proposition 3.14]`). -/
theorem factorizesThrough_of_bicrossedProduct_equiv {k : Type*} [CommRing k] {lam : k}
    {g h E : Type*} [LieRing g] [LieAlgebra k g] [LieRing h] [LieAlgebra k h]
    [LieRing E] [LieAlgebra k E] {P_g : g →ₗ[k] g} {P_h : h →ₗ[k] h} {P_E : E →ₗ[k] E}
    (M : RotaBaxterMatchedPair lam P_g P_h)
    (φ : LieAlgebra.RotaBaxterLieEquiv (bicrossedOp M) P_E) :
    FactorizesThrough P_g P_h P_E (φ.toRotaBaxterLieHom.comp (bicrossedInl M))
      (φ.toRotaBaxterLieHom.comp (bicrossedInr M)) := by
  rw [factorizesThrough_iff_subalgebra]
  refine ⟨φ.injective.comp (bicrossedInl_injective M),
    φ.injective.comp (bicrossedInr_injective M), fun z ↦ ?_, eq_bot_iff.mpr fun z hz ↦ ?_⟩
  · refine ⟨(φ.symm z).fst, (φ.symm z).snd, ?_⟩
    change φ (bicrossedInl M (φ.symm z).fst) + φ (bicrossedInr M (φ.symm z).snd) = z
    rw [← map_add, show bicrossedInl M (φ.symm z).fst + bicrossedInr M (φ.symm z).snd = φ.symm z
      by ext <;> simp, φ.apply_symm_apply]
  · obtain ⟨a, ha⟩ := (LieAlgebra.RotaBaxterLieHom.mem_range _).1 hz.1
    obtain ⟨x, hx⟩ := (LieAlgebra.RotaBaxterLieHom.mem_range _).1 hz.2
    have ha0 : a = 0 := congrArg UnifiedProduct.fst (φ.injective (ha.trans hx.symm))
    change z = 0; rw [← ha, ha0, map_zero]

private lemma isRotaBaxterLieOperator_of_injective_hom {k : Type*} [CommRing k] {lam : k}
    {g E : Type*} [LieRing g] [LieAlgebra k g] [LieRing E] [LieAlgebra k E]
    {P_g : g →ₗ[k] g} {P_E : E →ₗ[k] E} (hP_E : LieAlgebra.IsRotaBaxterLieOperator lam P_E)
    (i : LieAlgebra.RotaBaxterLieHom P_g P_E) (hi : Function.Injective i) :
    LieAlgebra.IsRotaBaxterLieOperator lam P_g := fun a b ↦ hi <| by
  simp only [i.map_lie, i.map_rb, map_add, map_smul]
  exact (hP_E.map_lie_map (i a) (i b)).trans (by simp only [map_add, map_smul])

/-- Converse of `bicrossedProduct_factorizesThrough` (`[LS23, Proposition 3.14]`) over any
commutative ring `k`. -/
theorem exists_bicrossedProduct_equiv_of_factorizesThrough {k : Type*} [CommRing k] {lam : k}
    {g h E : Type*} [LieRing g] [LieAlgebra k g] [LieRing h] [LieAlgebra k h]
    [LieRing E] [LieAlgebra k E] {P_g : g →ₗ[k] g} {P_h : h →ₗ[k] h} {P_E : E →ₗ[k] E}
    (hP_E : LieAlgebra.IsRotaBaxterLieOperator lam P_E)
    {i_g : LieAlgebra.RotaBaxterLieHom P_g P_E} {i_h : LieAlgebra.RotaBaxterLieHom P_h P_E}
    (hfac : FactorizesThrough P_g P_h P_E i_g i_h) :
    ∃ (M : RotaBaxterMatchedPair lam P_g P_h)
      (φ : LieAlgebra.RotaBaxterLieEquiv (bicrossedOp M) P_E),
      (∀ a : g, φ (bicrossedInl M a) = i_g a) ∧
      (∀ x : h, φ (bicrossedInr M x) = i_h x) := by
  classical
  rcases hfac with ⟨hi_g, hi_h, hcompl⟩
  have hP_g := isRotaBaxterLieOperator_of_injective_hom hP_E i_g hi_g
  let p := injComplRetract hi_g hcompl; let e_h := LinearEquiv.ofInjective i_h.toLinearMap hi_h
  let q : E →ₗ[k] h := e_h.symm.toLinearMap.comp (complProj hcompl)
  have hp_left (a : g) : p (i_g a) = a := injComplRetract_apply_left hi_g hcompl a
  have hp_right (x : h) : p (i_h x) = 0 := injComplRetract_apply_right hi_g hcompl (e_h x)
  have hq_left (a : g) : q (i_g a) = 0 :=
    (congrArg e_h.symm (complProj_apply_left hcompl ⟨_, a, rfl⟩)).trans (map_zero _)
  have hq_right (x : h) : q (i_h x) = x :=
    (congrArg e_h.symm (complProj_apply_right hcompl (e_h x))).trans (e_h.symm_apply_apply x)
  have hpq_add (z : E) : i_g (p z) + i_h (q z) = z :=
    (congrArg (fun u : LinearMap.range i_h.toLinearMap ↦ i_g (p z) + (u : E))
      (e_h.apply_symm_apply _)).trans (injComplRetract_add_complProj hi_g hcompl z)
  let e_lin : (g × h) ≃ₗ[k] E :=
    { toFun := fun u ↦ i_g u.1 + i_h u.2, invFun := fun z ↦ (p z, q z),
      left_inv := fun _ ↦ Prod.ext (by simp [hp_left, hp_right]) (by simp [hq_left, hq_right]),
      right_inv := hpq_add,
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel,
      map_smul' := fun _ _ ↦ by simp [smul_add] }
  let tril : h →ₗ[k] g →ₗ[k] h := LinearMap.mk₂' k k (fun x a ↦ q ⁅i_h x, i_g a⁆)
    (fun _ _ _ ↦ by simp [add_lie]) (fun _ _ _ ↦ by simp [smul_lie])
    (fun _ _ _ ↦ by simp [lie_add]) (fun _ _ _ ↦ by simp [lie_smul])
  let trir : h →ₗ[k] g →ₗ[k] g := LinearMap.mk₂' k k (fun x a ↦ p ⁅i_h x, i_g a⁆)
    (fun _ _ _ ↦ by simp [add_lie]) (fun _ _ _ ↦ by simp [smul_lie])
    (fun _ _ _ ↦ by simp [lie_add]) (fun _ _ _ ↦ by simp [lie_smul])
  let Ω₀ := bicrossedExtendingMaps tril trir P_h
  have he_br (u v : g × h) : e_lin (unifiedCoreBracket Ω₀ u v) = ⁅e_lin u, e_lin v⁆ := by
    change i_g (unifiedCoreBracket Ω₀ u v).1 + i_h (unifiedCoreBracket Ω₀ u v).2 =
      ⁅i_g u.1 + i_h u.2, i_g v.1 + i_h v.2⁆
    simp only [unifiedCoreBracket_fst, unifiedCoreBracket_snd, Ω₀, bicrossedExtendingMaps_trir,
      bicrossedExtendingMaps_f, bicrossedExtendingMaps_bracketV, bicrossedExtendingMaps_tril,
      LinearMap.zero_apply, add_zero, map_add, map_sub, i_g.map_lie, i_h.map_lie,
      add_lie, lie_add]
    have h1 : i_g (trir u.2 v.1) + i_h (tril u.2 v.1) = ⁅i_h u.2, i_g v.1⁆ := hpq_add _
    have h2 : i_g (trir v.2 u.1) + i_h (tril v.2 u.1) = ⁅i_h v.2, i_g u.1⁆ := hpq_add _
    rw [← lie_skew (i_g u.1) (i_h v.2), ← h1, ← h2]; abel
  have he_op (u : g × h) : e_lin (unifiedCoreOp P_g Ω₀ u) = P_E (e_lin u) := by
    change i_g (P_g u.1 + 0) + i_h (P_h u.2) = P_E (i_g u.1 + i_h u.2)
    rw [add_zero, map_add, i_g.map_rb, i_h.map_rb]
  have hExt : IsExtendingStructure lam P_g Ω₀ :=
    (isUnifiedProduct_iff_isExtendingStructure hP_g Ω₀).1
      ⟨fun _ ↦ e_lin.injective (by rw [map_zero, he_br, lie_self]),
       fun _ _ _ ↦ e_lin.injective (by simp only [map_add, he_br]; exact leibniz_lie _ _ _),
       fun _ _ ↦ e_lin.injective (by
         rw [he_br, he_op, he_op, he_op]; simp only [map_add, map_smul, he_br, he_op]
         exact (hP_E.map_lie_map _ _).trans (by simp only [map_add, map_smul]))⟩
  exact ⟨⟨trir, tril,
      (isExtendingStructure_bicrossedExtendingMaps_iff hP_g tril trir P_h).1 hExt⟩,
    { toFun := fun u ↦ e_lin (u.fst, u.snd),
      invFun := fun z ↦ ⟨(e_lin.symm z).1, (e_lin.symm z).2⟩,
      left_inv := fun _ ↦ UnifiedProduct.ext (congrArg Prod.fst (e_lin.symm_apply_apply _))
        (congrArg Prod.snd (e_lin.symm_apply_apply _)),
      right_inv := e_lin.apply_symm_apply,
      map_add' := fun u v ↦ e_lin.map_add (u.fst, u.snd) (v.fst, v.snd),
      map_smul' := fun c u ↦ e_lin.map_smul c (u.fst, u.snd),
      map_lie' := fun {u v} ↦ he_br (u.fst, u.snd) (v.fst, v.snd),
      map_rb' := fun u ↦ he_op (u.fst, u.snd) },
    fun a ↦ by change i_g a + i_h 0 = i_g a; simp,
    fun x ↦ by change i_g 0 + i_h x = i_h x; simp⟩

end Factorization

/-! ### 3. Problem 3.7 as a Special Case of `Classification.lean` -/

section MatchedPairClassification

variable {k : Type*} [CommRing k] {g h : Type*}
  [LieRing g] [LieAlgebra k g] [LieRing h] [LieAlgebra k h]

/-- Explicit equivalence criterion between matched pairs `M` and `M'` induced by `(r, v)`. -/
def MatchedPairExtendingEquiv (lam : k) (P_g : g →ₗ[k] g) (P_h : h →ₗ[k] h)
    (M M' : RotaBaxterMatchedPair lam P_g P_h) : Prop :=
  ∃ (r : h →ₗ[k] g) (v : h ≃ₗ[k] h),
    (∀ (a : g) (x : h), M'.tril (v x) a = v (M.tril x a)) ∧
    (∀ (a : g) (x : h), r (M.tril x a) = ⁅r x, a⁆ - M.trir x a + M'.trir (v x) a) ∧
    (∀ x y : h, v ⁅x, y⁆ = ⁅v x, v y⁆ + M'.tril (v x) (r y) - M'.tril (v y) (r x)) ∧
    (∀ x y : h, r ⁅x, y⁆ = ⁅r x, r y⁆ + M'.trir (v x) (r y) - M'.trir (v y) (r x)) ∧
    (∀ x : h, P_g (r x) = r (P_h x)) ∧ (∀ x : h, v (P_h x) = P_h (v x))

/-- Definitional unfolding of `MatchedPairExtendingEquiv`. -/
theorem matchedPairExtendingEquiv_def (lam : k) (P_g : g →ₗ[k] g) (P_h : h →ₗ[k] h)
    (M M' : RotaBaxterMatchedPair lam P_g P_h) :
    MatchedPairExtendingEquiv lam P_g P_h M M' =
      (∃ (r : h →ₗ[k] g) (v : h ≃ₗ[k] h),
        (∀ (a : g) (x : h), M'.tril (v x) a = v (M.tril x a)) ∧
        (∀ (a : g) (x : h), r (M.tril x a) = ⁅r x, a⁆ - M.trir x a + M'.trir (v x) a) ∧
        (∀ x y : h, v ⁅x, y⁆ = ⁅v x, v y⁆ + M'.tril (v x) (r y) - M'.tril (v y) (r x)) ∧
        (∀ x y : h, r ⁅x, y⁆ = ⁅r x, r y⁆ + M'.trir (v x) (r y) - M'.trir (v y) (r x)) ∧
        (∀ x : h, P_g (r x) = r (P_h x)) ∧ (∀ x : h, v (P_h x) = P_h (v x))) := by rfl

/-- Componentwise characterization of `MatchedPairExtendingEquiv`. -/
@[simp, grind =] theorem matchedPairExtendingEquiv_iff (lam : k) (P_g : g →ₗ[k] g)
    (P_h : h →ₗ[k] h) (M M' : RotaBaxterMatchedPair lam P_g P_h) :
    MatchedPairExtendingEquiv lam P_g P_h M M' ↔
      ∃ (r : h →ₗ[k] g) (v : h ≃ₗ[k] h),
        (∀ (a : g) (x : h), M'.tril (v x) a = v (M.tril x a)) ∧
        (∀ (a : g) (x : h), r (M.tril x a) = ⁅r x, a⁆ - M.trir x a + M'.trir (v x) a) ∧
        (∀ x y : h, v ⁅x, y⁆ = ⁅v x, v y⁆ + M'.tril (v x) (r y) - M'.tril (v y) (r x)) ∧
        (∀ x y : h, r ⁅x, y⁆ = ⁅r x, r y⁆ + M'.trir (v x) (r y) - M'.trir (v y) (r x)) ∧
        (∀ x : h, P_g (r x) = r (P_h x)) ∧ (∀ x : h, v (P_h x) = P_h (v x)) := Iff.rfl

/-- Matched pairs satisfy `MatchedPairExtendingEquiv` iff their extending structures satisfy
`ExtendingStructureEquiv` (`main.tex:726`). -/
theorem matchedPairExtendingEquiv_iff_extendingStructureEquiv {lam : k} {P_g : g →ₗ[k] g}
    {P_h : h →ₗ[k] h} (M M' : RotaBaxterMatchedPair lam P_g P_h) :
    MatchedPairExtendingEquiv lam P_g P_h M M' ↔
      ExtendingStructureEquiv lam P_g M.toExtendingStructure M'.toExtendingStructure := by
  rw [matchedPairExtendingEquiv_iff, extendingStructureEquiv_iff]
  refine exists₂_congr fun r v ↦ Iff.trans ?_
    ⟨eq_transformExtendingMaps_of_isUnifiedProductHomPair,
      fun h ↦ h ▸ isUnifiedProductHomPair_transformExtendingMaps P_g M.toExtendingStructure.1 r v⟩
  rw [isUnifiedProductHomPair_iff]
  simp only [RotaBaxterMatchedPair.toExtendingStructure_val, bicrossedExtendingMaps_tril,
    bicrossedExtendingMaps_trir, bicrossedExtendingMaps_bracketV, bicrossedExtendingMaps_f,
    bicrossedExtendingMaps_P1, bicrossedExtendingMaps_P2, LinearMap.zero_apply,
    LinearEquiv.coe_toLinearMap, add_zero, sub_zero]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_left fun _ ↦
      ⟨fun h5 x ↦ by rw [h5 x, sub_self], fun h5 x ↦ sub_eq_zero.mp (h5 x).symm⟩

/-- Matched pairs satisfy `MatchedPairExtendingEquiv` iff their bicrossed products admit a
`g`-stabilizing isomorphism (Problem 3.7). -/
theorem matchedPairExtendingEquiv_iff_exists_iso {lam : k} {P_g : g →ₗ[k] g} {P_h : h →ₗ[k] h}
    (M M' : RotaBaxterMatchedPair lam P_g P_h) :
    MatchedPairExtendingEquiv lam P_g P_h M M' ↔
      ∃ φ : LieAlgebra.RotaBaxterLieEquiv (bicrossedOp M) (bicrossedOp M'),
        Stabilizes (bicrossedInl M) (bicrossedInl M') φ :=
  (matchedPairExtendingEquiv_iff_extendingStructureEquiv M M').trans
    (extendingStructureEquiv_iff_exists_iso M.toExtendingStructure M'.toExtendingStructure)

/-- `MatchedPairExtendingEquiv lam P_g P_h` is an equivalence relation on matched pairs. -/
theorem equivalence_matchedPairExtendingEquiv (lam : k) (P_g : g →ₗ[k] g) (P_h : h →ₗ[k] h) :
    Equivalence (MatchedPairExtendingEquiv (k := k) (g := g) (h := h) lam P_g P_h) :=
  let eqv := equivalence_extendingStructureEquiv (k := k) (g := g) lam P_g h
  ⟨fun M ↦ (matchedPairExtendingEquiv_iff_extendingStructureEquiv M M).2 (eqv.refl _),
   fun he ↦ (matchedPairExtendingEquiv_iff_extendingStructureEquiv _ _).2
     (eqv.symm ((matchedPairExtendingEquiv_iff_extendingStructureEquiv _ _).1 he)),
   fun h₁ h₂ ↦ (matchedPairExtendingEquiv_iff_extendingStructureEquiv _ _).2
     (eqv.trans ((matchedPairExtendingEquiv_iff_extendingStructureEquiv _ _).1 h₁)
       ((matchedPairExtendingEquiv_iff_extendingStructureEquiv _ _).1 h₂))⟩

/-- Quotient of Rota–Baxter matched pairs modulo `g`-stabilizing bicrossed-product equivalence. -/
@[expose] def FactorizationClasses (lam : k) (P_g : g →ₗ[k] g) (P_h : h →ₗ[k] h) : Type _ :=
  Quotient (⟨MatchedPairExtendingEquiv lam P_g P_h,
    equivalence_matchedPairExtendingEquiv lam P_g P_h⟩ :
    Setoid (RotaBaxterMatchedPair lam P_g P_h))

namespace FactorizationClasses

variable {lam : k} {P_g : g →ₗ[k] g} {P_h : h →ₗ[k] h}

/-- Canonical quotient projection into `FactorizationClasses`. -/
def mk (M : RotaBaxterMatchedPair lam P_g P_h) : FactorizationClasses lam P_g P_h :=
  Quotient.mk _ M

/-- Definitional unfolding of `FactorizationClasses.mk`. -/
theorem mk_def (M : RotaBaxterMatchedPair lam P_g P_h) :
    (mk M : FactorizationClasses lam P_g P_h) = Quotient.mk _ M := by rfl

/-- Equivalent matched pairs define the same class in `FactorizationClasses`. -/
theorem sound {M M' : RotaBaxterMatchedPair lam P_g P_h}
    (he : MatchedPairExtendingEquiv lam P_g P_h M M') :
    (mk M : FactorizationClasses lam P_g P_h) = mk M' := Quotient.sound he

/-- Equality in `FactorizationClasses` implies `MatchedPairExtendingEquiv`. -/
theorem exact {M M' : RotaBaxterMatchedPair lam P_g P_h}
    (he : (mk M : FactorizationClasses lam P_g P_h) = mk M') :
    MatchedPairExtendingEquiv lam P_g P_h M M' := Quotient.exact he

/-- Equivalence characterization for equality in `FactorizationClasses`. -/
@[simp, grind =] theorem eq {M M' : RotaBaxterMatchedPair lam P_g P_h} :
    (mk M : FactorizationClasses lam P_g P_h) = mk M' ↔
      MatchedPairExtendingEquiv lam P_g P_h M M' := Quotient.eq

/-- Induction principle on `FactorizationClasses`. -/
theorem inductionOn {motive : FactorizationClasses lam P_g P_h → Prop}
    (q : FactorizationClasses lam P_g P_h) (hq : ∀ M, motive (mk M)) : motive q :=
  Quotient.inductionOn q hq

/-- Descent of an invariant map on `RotaBaxterMatchedPair` to `FactorizationClasses`. -/
def lift {α : Sort*} (f : RotaBaxterMatchedPair lam P_g P_h → α)
    (hf : ∀ M M', MatchedPairExtendingEquiv lam P_g P_h M M' → f M = f M') :
    FactorizationClasses lam P_g P_h → α := Quotient.lift f hf

/-- Definitional unfolding of `FactorizationClasses.lift`. -/
theorem lift_def {α : Sort*} (f : RotaBaxterMatchedPair lam P_g P_h → α)
    (hf : ∀ M M', MatchedPairExtendingEquiv lam P_g P_h M M' → f M = f M') :
    lift f hf = Quotient.lift f hf := by rfl

/-- Evaluation of `FactorizationClasses.lift` on `FactorizationClasses.mk M`. -/
@[simp, grind =] theorem lift_mk {α : Sort*} (f : RotaBaxterMatchedPair lam P_g P_h → α)
    (hf : ∀ M M', MatchedPairExtendingEquiv lam P_g P_h M M' → f M = f M')
    (M : RotaBaxterMatchedPair lam P_g P_h) : lift f hf (mk M) = f M := by rfl

end FactorizationClasses

/-- Injective embedding `FactorizationClasses lam P_g P_h ↪ H2RBLie lam P_g h` exhibiting
Problem 3.7 as a special case of Theorem 2.15 (`main.tex:726`). -/
def factorizationClassesToH2RBLie (lam : k) (P_g : g →ₗ[k] g) (P_h : h →ₗ[k] h) :
    FactorizationClasses lam P_g P_h ↪ H2RBLie lam P_g h where
  toFun := FactorizationClasses.lift (fun M ↦ H2RBLie.mk M.toExtendingStructure) fun M M' hM ↦
    H2RBLie.sound ((matchedPairExtendingEquiv_iff_extendingStructureEquiv M M').1 hM)
  inj' q₁ := FactorizationClasses.inductionOn
      (motive := fun q₁ ↦ ∀ q₂,
        FactorizationClasses.lift (fun M ↦ H2RBLie.mk M.toExtendingStructure)
          (fun M M' hM ↦ H2RBLie.sound
            ((matchedPairExtendingEquiv_iff_extendingStructureEquiv M M').1 hM)) q₁ =
        FactorizationClasses.lift (fun M ↦ H2RBLie.mk M.toExtendingStructure)
          (fun M M' hM ↦ H2RBLie.sound
            ((matchedPairExtendingEquiv_iff_extendingStructureEquiv M M').1 hM)) q₂ →
        q₁ = q₂)
      q₁ fun M₁ q₂ ↦ FactorizationClasses.inductionOn
      (motive := fun q₂ ↦
        FactorizationClasses.lift (fun M ↦ H2RBLie.mk M.toExtendingStructure)
          (fun M M' hM ↦ H2RBLie.sound
            ((matchedPairExtendingEquiv_iff_extendingStructureEquiv M M').1 hM))
          (FactorizationClasses.mk M₁) =
        FactorizationClasses.lift (fun M ↦ H2RBLie.mk M.toExtendingStructure)
          (fun M M' hM ↦ H2RBLie.sound
            ((matchedPairExtendingEquiv_iff_extendingStructureEquiv M M').1 hM)) q₂ →
        FactorizationClasses.mk M₁ = q₂)
      q₂ fun M₂ hq ↦ by
    rw [FactorizationClasses.lift_mk, FactorizationClasses.lift_mk] at hq
    exact FactorizationClasses.sound
      ((matchedPairExtendingEquiv_iff_extendingStructureEquiv M₁ M₂).2 (H2RBLie.exact hq))

/-- Definitional unfolding of `factorizationClassesToH2RBLie`. -/
theorem factorizationClassesToH2RBLie_def (lam : k) (P_g : g →ₗ[k] g) (P_h : h →ₗ[k] h) :
    ⇑(factorizationClassesToH2RBLie lam P_g P_h) =
      FactorizationClasses.lift (fun M ↦ H2RBLie.mk M.toExtendingStructure) fun M M' hM ↦
        H2RBLie.sound ((matchedPairExtendingEquiv_iff_extendingStructureEquiv M M').1 hM) := by
  rfl

/-- Evaluation of `factorizationClassesToH2RBLie` on a matched-pair class. -/
@[simp, grind =] theorem factorizationClassesToH2RBLie_mk (lam : k) (P_g : g →ₗ[k] g)
    (P_h : h →ₗ[k] h) (M : RotaBaxterMatchedPair lam P_g P_h) :
    factorizationClassesToH2RBLie lam P_g P_h (FactorizationClasses.mk M) =
      H2RBLie.mk M.toExtendingStructure := by rfl

/-- Characterization of the image of `factorizationClassesToH2RBLie` inside `H2RBLie`. -/
theorem mem_range_factorizationClassesToH2RBLie_iff (lam : k) (P_g : g →ₗ[k] g)
    (P_h : h →ₗ[k] h) (q : H2RBLie lam P_g h) :
    q ∈ Set.range (factorizationClassesToH2RBLie lam P_g P_h) ↔
      ∃ M : RotaBaxterMatchedPair lam P_g P_h, q = H2RBLie.mk M.toExtendingStructure :=
  ⟨fun ⟨c, hc⟩ ↦ FactorizationClasses.inductionOn c (motive := fun c ↦
      (factorizationClassesToH2RBLie lam P_g P_h c = q) →
        ∃ M, q = H2RBLie.mk M.toExtendingStructure)
      (fun M hM ↦ ⟨M, by simpa using hM.symm⟩) hc,
    fun ⟨M, hq⟩ ↦ ⟨FactorizationClasses.mk M, hq.symm⟩⟩

/-- Extending structures with `f = 0`, `P1 = 0`, `bracketV = [·, ·]_h`, and `P2 = P_h` lie in
the image of `factorizationClassesToH2RBLie`. -/
theorem mem_range_factorizationClassesToH2RBLie_of_trivial {lam : k} {P_g : g →ₗ[k] g}
    {P_h : h →ₗ[k] h} (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g)
    (Ω : ExtendingStructure lam P_g h) (hf : Ω.1.f = 0) (hP1 : Ω.1.P1 = 0)
    (hbr : ∀ x y : h, Ω.1.bracketV x y = ⁅x, y⁆) (hP2 : Ω.1.P2 = P_h) :
    H2RBLie.mk Ω ∈ Set.range (factorizationClassesToH2RBLie lam P_g P_h) := by
  have hEq : Ω.1 = bicrossedExtendingMaps Ω.1.tril Ω.1.trir P_h := by
    ext x a <;> simp [hf, hbr, hP1, hP2]
  have hM := (isExtendingStructure_bicrossedExtendingMaps_iff hP_g Ω.1.tril Ω.1.trir P_h).1
    (hEq ▸ Ω.2)
  refine ⟨FactorizationClasses.mk ⟨Ω.1.trir, Ω.1.tril, hM⟩, H2RBLie.sound ?_⟩
  rw [extendingStructureEquiv_iff]
  exact ⟨0, LinearEquiv.refl k h, by
    rw [RotaBaxterMatchedPair.toExtendingStructure_val, ← hEq]; ext x a <;> simp⟩

/-- Characterization of when a bicrossed-product isomorphism `φ` stabilizes `g` and preserves
`h`. -/
theorem bicrossedEquiv_stabilizes_and_preserves_snd_iff {lam : k} {P_g : g →ₗ[k] g}
    {P_h : h →ₗ[k] h} (M M' : RotaBaxterMatchedPair lam P_g P_h)
    (φ : LieAlgebra.RotaBaxterLieEquiv (bicrossedOp M) (bicrossedOp M')) :
    (Stabilizes (bicrossedInl M) (bicrossedInl M') φ ∧
        ∀ x : h, φ (bicrossedInr M x) ∈ (bicrossedInr M').range) ↔
      ∃ v : LieAlgebra.RotaBaxterLieEquiv P_h P_h,
        (∀ (a : g) (x : h), M'.tril (v x) a = v (M.tril x a)) ∧
        (∀ (a : g) (x : h), M'.trir (v x) a = M.trir x a) ∧
        ∀ u : BicrossedProduct M, φ u = ⟨u.fst, v u.snd⟩ := by
  constructor
  · rintro ⟨hstab, hpres⟩
    let φ₀ : LieAlgebra.RotaBaxterLieEquiv (unifiedOp M.toExtendingStructure)
        (unifiedOp M'.toExtendingStructure) := φ
    have hr0 : stabilizesFst φ₀.toRotaBaxterLieHom = 0 := LinearMap.ext fun x ↦ by
      obtain ⟨y, hy⟩ := (LieAlgebra.RotaBaxterLieHom.mem_range (bicrossedInr M')).1 (hpres x)
      rw [stabilizesFst_apply, show φ₀.toRotaBaxterLieHom ⟨0, x⟩ = bicrossedInr M' y from hy.symm,
        bicrossedInr_fst, LinearMap.zero_apply]
    let v0 := stabilizesLinearEquiv φ₀ hstab
    have hpair' : IsUnifiedProductHomPair P_g M.toExtendingStructure.1
        M'.toExtendingStructure.1 0 v0.toLinearMap :=
      stabilizesLinearEquiv_toLinearMap φ₀ hstab ▸ hr0 ▸
        isUnifiedProductHomPair_of_stabilizes φ₀.toRotaBaxterLieHom hstab
    rcases (isUnifiedProductHomPair_iff P_g M.toExtendingStructure.1 M'.toExtendingStructure.1
      0 v0.toLinearMap).1 hpair' with ⟨h1, h2, h3, _, _, h6⟩
    simp only [RotaBaxterMatchedPair.toExtendingStructure_val, bicrossedExtendingMaps_tril,
      LinearEquiv.coe_coe, LinearMap.zero_apply, zero_lie, bicrossedExtendingMaps_trir, zero_sub,
      bicrossedExtendingMaps_bracketV, map_zero, add_zero, sub_zero,
      bicrossedExtendingMaps_P2] at h1 h2 h3 h6
    let v : LieAlgebra.RotaBaxterLieEquiv P_h P_h :=
      { toFun := v0, invFun := v0.symm, left_inv := v0.symm_apply_apply,
        right_inv := v0.apply_symm_apply, map_add' := v0.map_add, map_smul' := v0.map_smul,
        map_lie' := fun {x y} ↦ h3 x y, map_rb' := h6 }
    refine ⟨v, h1, fun a x ↦ by
      change M'.trir (v0 x) a = M.trir x a; rw [← add_zero (M.trir x a), h2 a x]; abel,
      fun u ↦ ?_⟩
    have hst := stabilizes_hom_apply_eq φ₀.toRotaBaxterLieHom hstab u
    rw [hr0, LinearMap.zero_apply, add_zero] at hst
    have hfst : (φ u).fst = u.fst := congrArg UnifiedProduct.fst hst
    have hsnd : (φ u).snd = stabilizesSnd φ₀.toRotaBaxterLieHom u.snd :=
      congrArg UnifiedProduct.snd hst
    exact UnifiedProduct.ext hfst (hsnd.trans ((stabilizesSnd_apply _ _).trans
      (stabilizesLinearEquiv_apply φ₀ hstab u.snd).symm))
  · rintro ⟨v, _, _, hφ⟩
    exact ⟨fun a ↦ by rw [hφ]; ext <;> simp,
      fun x ↦ (LieAlgebra.RotaBaxterLieHom.mem_range _).2 ⟨v x, by rw [hφ]; ext <;> simp⟩⟩

/-- Existence of a bicrossed-product isomorphism stabilizing `g` and preserving `h` iff a
Rota–Baxter Lie automorphism of `(h, P_h)` intertwines `tril` and `trir`. -/
theorem exists_bicrossedEquiv_stabilizes_and_preserves_snd_iff {lam : k} {P_g : g →ₗ[k] g}
    {P_h : h →ₗ[k] h} (M M' : RotaBaxterMatchedPair lam P_g P_h) :
    (∃ φ : LieAlgebra.RotaBaxterLieEquiv (bicrossedOp M) (bicrossedOp M'),
        Stabilizes (bicrossedInl M) (bicrossedInl M') φ ∧
        ∀ x : h, φ (bicrossedInr M x) ∈ (bicrossedInr M').range) ↔
      ∃ v : LieAlgebra.RotaBaxterLieEquiv P_h P_h,
        (∀ (a : g) (x : h), M'.tril (v x) a = v (M.tril x a)) ∧
        (∀ (a : g) (x : h), M'.trir (v x) a = M.trir x a) := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ let ⟨v, hv1, hv2, _⟩ :=
    (bicrossedEquiv_stabilizes_and_preserves_snd_iff M M' φ).1 hφ; ⟨v, hv1, hv2⟩,
    fun ⟨v, hv1, hv2⟩ ↦ ?_⟩
  let vLin := v.toLieEquiv.toLinearEquiv
  have hpair : IsUnifiedProductHomPair P_g M.toExtendingStructure.1 M'.toExtendingStructure.1
      0 vLin.toLinearMap := by
    rw [isUnifiedProductHomPair_iff]
    simp only [RotaBaxterMatchedPair.toExtendingStructure_val, bicrossedExtendingMaps_tril,
      bicrossedExtendingMaps_trir, bicrossedExtendingMaps_bracketV, bicrossedExtendingMaps_f,
      bicrossedExtendingMaps_P1, bicrossedExtendingMaps_P2, LinearMap.zero_apply,
      LinearEquiv.coe_toLinearMap, zero_lie, zero_sub, map_zero, add_zero, sub_zero]
    exact ⟨hv1, fun a x ↦ by rw [show (vLin : h → h) x = v x from rfl, hv2 a x, neg_add_cancel],
      fun x y ↦ v.map_lie x y, fun _ _ ↦ trivial, fun _ ↦ trivial, fun x ↦ v.map_rb x⟩
  refine ⟨unifiedProductEquivOfPair hpair,
    fun a ↦ by change unifiedProductEquivOfPair hpair _ = _; ext <;> simp,
    fun x ↦ (LieAlgebra.RotaBaxterLieHom.mem_range _).2 ⟨v x, by
      symm; change unifiedProductEquivOfPair hpair _ = _; ext <;> simp [vLin]⟩⟩

/-- Any bicrossed-product isomorphism stabilizing both `g` and `h` forces `M = M'`. -/
theorem eq_of_bicrossedEquiv_stabilizes_both {lam : k} {P_g : g →ₗ[k] g} {P_h : h →ₗ[k] h}
    (M M' : RotaBaxterMatchedPair lam P_g P_h)
    (φ : LieAlgebra.RotaBaxterLieEquiv (bicrossedOp M) (bicrossedOp M'))
    (h1 : Stabilizes (bicrossedInl M) (bicrossedInl M') φ)
    (h2 : Stabilizes (bicrossedInr M) (bicrossedInr M') φ) : M = M' := by
  obtain ⟨v, hv1, hv2, hφ⟩ := (bicrossedEquiv_stabilizes_and_preserves_snd_iff M M' φ).1
    ⟨h1, fun x ↦ (LieAlgebra.RotaBaxterLieHom.mem_range (bicrossedInr M')).2 ⟨x, (h2 x).symm⟩⟩
  have hv_id (x : h) : v x = x := by
    simpa using congrArg UnifiedProduct.snd ((hφ ⟨0, x⟩).symm.trans (h2 x))
  ext x a
  · rw [← hv2 a x, hv_id x]
  · rw [← hv_id (M.tril x a), ← hv1 a x, hv_id x]

end MatchedPairClassification

/-! ### 4. Non-Abelian Witness on `gl₂(ℚ)` -/

section MatrixWitness

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Projection of `Matrix (Fin 2) (Fin 2) ℚ` onto `TauCeti.upperTriangular ℚ (Fin 2)` along
`TauCeti.strictLowerTriangular ℚ (Fin 2)`. -/
def gl2UpperProj : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ where
  toFun A := Matrix.of fun i j ↦ if i ≤ j then A i j else 0
  map_add' _ _ := by ext i j; by_cases hij : i ≤ j <;> simp [hij]
  map_smul' _ _ := by ext i j; by_cases hij : i ≤ j <;> simp [hij]

/-- Pointwise matrix formula for `gl2UpperProj`. -/
theorem gl2UpperProj_def :
    ⇑gl2UpperProj = fun A : Matrix (Fin 2) (Fin 2) ℚ ↦
      Matrix.of fun i j ↦ if i ≤ j then A i j else 0 := by rfl

/-- Entrywise evaluation of `gl2UpperProj`. -/
@[simp, grind =] theorem gl2UpperProj_apply (A : Matrix (Fin 2) (Fin 2) ℚ) (i j : Fin 2) :
    gl2UpperProj A i j = if i ≤ j then A i j else 0 := by rfl

/-- Every output of `gl2UpperProj` lies in `TauCeti.upperTriangular ℚ (Fin 2)`. -/
theorem gl2UpperProj_mem_upperTriangular (A : Matrix (Fin 2) (Fin 2) ℚ) :
    gl2UpperProj A ∈ TauCeti.upperTriangular ℚ (Fin 2) :=
  TauCeti.mem_upperTriangular_iff.mpr fun _ _ hij ↦ by simp [not_le.mpr hij]

/-- `A - gl2UpperProj A` lies in `TauCeti.strictLowerTriangular ℚ (Fin 2)`. -/
theorem sub_gl2UpperProj_mem_strictLowerTriangular (A : Matrix (Fin 2) (Fin 2) ℚ) :
    A - gl2UpperProj A ∈ TauCeti.strictLowerTriangular ℚ (Fin 2) :=
  TauCeti.mem_strictLowerTriangular_iff.mpr fun _ _ hij ↦ by simp [hij]

/-- `gl2UpperProj` acts as the identity on `TauCeti.upperTriangular ℚ (Fin 2)`. -/
theorem gl2UpperProj_of_mem_upperTriangular {A : Matrix (Fin 2) (Fin 2) ℚ}
    (hA : A ∈ TauCeti.upperTriangular ℚ (Fin 2)) : gl2UpperProj A = A := by
  ext i j; by_cases hij : i ≤ j
  · simp [hij]
  · simp [hij, TauCeti.mem_upperTriangular_iff.mp hA i j (lt_of_not_ge hij)]

/-- `gl2UpperProj` vanishes on `TauCeti.strictLowerTriangular ℚ (Fin 2)`. -/
theorem gl2UpperProj_of_mem_strictLowerTriangular {A : Matrix (Fin 2) (Fin 2) ℚ}
    (hA : A ∈ TauCeti.strictLowerTriangular ℚ (Fin 2)) : gl2UpperProj A = 0 := by
  ext i j; by_cases hij : i ≤ j
  · simp [hij, TauCeti.mem_strictLowerTriangular_iff.mp hA i j hij]
  · simp [hij]

/-- `gl2UpperProj` is a weight-`(-1)` Rota–Baxter Lie operator on `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem isRotaBaxterLieOperator_gl2UpperProj :
    LieAlgebra.IsRotaBaxterLieOperator (-1 : ℚ) gl2UpperProj := fun A B ↦ by
  have h : ⁅gl2UpperProj A, B⁆ + ⁅A, gl2UpperProj B⁆ + (-1 : ℚ) • ⁅A, B⁆ =
      ⁅gl2UpperProj A, gl2UpperProj B⁆ - ⁅A - gl2UpperProj A, B - gl2UpperProj B⁆ := by
    simp only [sub_lie, lie_sub, neg_smul, one_smul]; abel
  rw [h, map_sub,
    gl2UpperProj_of_mem_upperTriangular ((TauCeti.upperTriangular ℚ (Fin 2)).lie_mem
      (gl2UpperProj_mem_upperTriangular A) (gl2UpperProj_mem_upperTriangular B)),
    gl2UpperProj_of_mem_strictLowerTriangular ((TauCeti.strictLowerTriangular ℚ (Fin 2)).lie_mem
      (sub_gl2UpperProj_mem_strictLowerTriangular A)
      (sub_gl2UpperProj_mem_strictLowerTriangular B)), sub_zero]

/-- `TauCeti.upperTriangular ℚ (Fin 2)` is Rota–Baxter closed under `gl2UpperProj`. -/
theorem gl2_upperTriangular_rbClosed :
    (TauCeti.upperTriangular ℚ (Fin 2)).IsRotaBaxterClosed gl2UpperProj :=
  fun A _ ↦ gl2UpperProj_mem_upperTriangular A

/-- `TauCeti.strictLowerTriangular ℚ (Fin 2)` is Rota–Baxter closed under `gl2UpperProj`. -/
theorem gl2_strictLowerTriangular_rbClosed :
    (TauCeti.strictLowerTriangular ℚ (Fin 2)).IsRotaBaxterClosed gl2UpperProj :=
  fun A hA ↦ by rw [gl2UpperProj_of_mem_strictLowerTriangular hA]; exact zero_mem _

/-- Restricted Rota–Baxter operator of `gl2UpperProj` on `TauCeti.upperTriangular ℚ (Fin 2)`. -/
abbrev gl2UpperOp : TauCeti.upperTriangular ℚ (Fin 2) →ₗ[ℚ] TauCeti.upperTriangular ℚ (Fin 2) :=
  (TauCeti.upperTriangular ℚ (Fin 2)).rotaBaxterOp gl2UpperProj gl2_upperTriangular_rbClosed

/-- `gl2UpperOp` acts as the identity on `TauCeti.upperTriangular ℚ (Fin 2)`. -/
theorem gl2UpperOp_apply (A : TauCeti.upperTriangular ℚ (Fin 2)) :
    gl2UpperOp A = A := Subtype.ext (gl2UpperProj_of_mem_upperTriangular A.2)

/-- Restricted Rota–Baxter operator of `gl2UpperProj` on
`TauCeti.strictLowerTriangular ℚ (Fin 2)`. -/
abbrev gl2StrictLowerOp :
    TauCeti.strictLowerTriangular ℚ (Fin 2) →ₗ[ℚ] TauCeti.strictLowerTriangular ℚ (Fin 2) :=
  (TauCeti.strictLowerTriangular ℚ (Fin 2)).rotaBaxterOp
    gl2UpperProj gl2_strictLowerTriangular_rbClosed

/-- `gl2StrictLowerOp` vanishes on `TauCeti.strictLowerTriangular ℚ (Fin 2)`. -/
theorem gl2StrictLowerOp_apply (A : TauCeti.strictLowerTriangular ℚ (Fin 2)) :
    gl2StrictLowerOp A = 0 := Subtype.ext (gl2UpperProj_of_mem_strictLowerTriangular A.2)

/-- `gl₂(ℚ)` equipped with `gl2UpperProj` factorizes through `TauCeti.upperTriangular ℚ (Fin 2)`
and `TauCeti.strictLowerTriangular ℚ (Fin 2)`. -/
theorem gl2_factorizesThrough :
    FactorizesThrough gl2UpperOp gl2StrictLowerOp gl2UpperProj
      ((TauCeti.upperTriangular ℚ (Fin 2)).rotaBaxterIncl
        gl2UpperProj gl2_upperTriangular_rbClosed)
      ((TauCeti.strictLowerTriangular ℚ (Fin 2)).rotaBaxterIncl
        gl2UpperProj gl2_strictLowerTriangular_rbClosed) := by
  rw [factorizesThrough_iff_subalgebra]
  refine ⟨fun _ _ h ↦ Subtype.ext h, fun _ _ h ↦ Subtype.ext h, fun A ↦ ?_, eq_bot_iff.mpr ?_⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ :=
      TauCeti.exists_mem_strictLowerTriangular_add_mem_upperTriangular A
    exact ⟨⟨y, hy⟩, ⟨x, hx⟩, by simp [add_comm y x, hxy]⟩
  · intro A hA
    obtain ⟨a, ha⟩ := (LieAlgebra.RotaBaxterLieHom.mem_range _).1 hA.1
    obtain ⟨x, hx⟩ := (LieAlgebra.RotaBaxterLieHom.mem_range _).1 hA.2
    ext i j; by_cases hij : i ≤ j
    · rw [← hx]; exact TauCeti.mem_strictLowerTriangular_iff.mp x.2 i j hij
    · rw [← ha]; exact TauCeti.mem_upperTriangular_iff.mp a.2 i j (lt_of_not_ge hij)

/-- Weight-`(-1)` Rota–Baxter matched pair on `TauCeti.upperTriangular ℚ (Fin 2)` and
`TauCeti.strictLowerTriangular ℚ (Fin 2)` extracted from `gl2_factorizesThrough`. -/
noncomputable def gl2MatchedPair : RotaBaxterMatchedPair (-1 : ℚ) gl2UpperOp gl2StrictLowerOp :=
  (exists_bicrossedProduct_equiv_of_factorizesThrough isRotaBaxterLieOperator_gl2UpperProj
    gl2_factorizesThrough).choose

/-- Definitional unfolding of `gl2MatchedPair`. -/
theorem gl2MatchedPair_def : gl2MatchedPair =
    (exists_bicrossedProduct_equiv_of_factorizesThrough isRotaBaxterLieOperator_gl2UpperProj
      gl2_factorizesThrough).choose := by rfl

/-- Coordinated isomorphism `bicrossedOp gl2MatchedPair ≃_{RB} gl2UpperProj`. -/
noncomputable def gl2BicrossedEquiv :
    LieAlgebra.RotaBaxterLieEquiv (bicrossedOp gl2MatchedPair) gl2UpperProj :=
  gl2MatchedPair_def.symm ▸ (exists_bicrossedProduct_equiv_of_factorizesThrough
    isRotaBaxterLieOperator_gl2UpperProj gl2_factorizesThrough).choose_spec.choose

/-- Definitional unfolding of `gl2BicrossedEquiv`. -/
theorem gl2BicrossedEquiv_def : gl2BicrossedEquiv =
    gl2MatchedPair_def.symm ▸ (exists_bicrossedProduct_equiv_of_factorizesThrough
      isRotaBaxterLieOperator_gl2UpperProj gl2_factorizesThrough).choose_spec.choose := by rfl

private lemma subst_bicrossed
    {P : ∀ M : RotaBaxterMatchedPair (-1 : ℚ) gl2UpperOp gl2StrictLowerOp,
      LieAlgebra.RotaBaxterLieEquiv (bicrossedOp M) gl2UpperProj → Prop}
    {M₁ M₂ : RotaBaxterMatchedPair (-1 : ℚ) gl2UpperOp gl2StrictLowerOp} (hM : M₁ = M₂)
    (φ : LieAlgebra.RotaBaxterLieEquiv (bicrossedOp M₁) gl2UpperProj) (hφ : P M₁ φ) :
    P M₂ (hM ▸ φ) := by subst hM; exact hφ

/-- Compatibility of `gl2BicrossedEquiv` with `bicrossedInl gl2MatchedPair`. -/
@[grind =] theorem gl2BicrossedEquiv_inl (a : TauCeti.upperTriangular ℚ (Fin 2)) :
    gl2BicrossedEquiv (bicrossedInl gl2MatchedPair a) = (a : Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [gl2BicrossedEquiv_def]
  exact subst_bicrossed (P := fun M φ ↦ φ (bicrossedInl M a) = (a : Matrix (Fin 2) (Fin 2) ℚ))
    gl2MatchedPair_def.symm _ ((exists_bicrossedProduct_equiv_of_factorizesThrough
      isRotaBaxterLieOperator_gl2UpperProj gl2_factorizesThrough).choose_spec.choose_spec.1 a)

/-- Compatibility of `gl2BicrossedEquiv` with `bicrossedInr gl2MatchedPair`. -/
@[grind =] theorem gl2BicrossedEquiv_inr (x : TauCeti.strictLowerTriangular ℚ (Fin 2)) :
    gl2BicrossedEquiv (bicrossedInr gl2MatchedPair x) = (x : Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [gl2BicrossedEquiv_def]
  exact subst_bicrossed (P := fun M φ ↦ φ (bicrossedInr M x) = (x : Matrix (Fin 2) (Fin 2) ℚ))
    gl2MatchedPair_def.symm _ ((exists_bicrossedProduct_equiv_of_factorizesThrough
      isRotaBaxterLieOperator_gl2UpperProj gl2_factorizesThrough).choose_spec.choose_spec.2 x)

private lemma gl2MatchedPair_trir_add_tril (x : TauCeti.strictLowerTriangular ℚ (Fin 2))
    (a : TauCeti.upperTriangular ℚ (Fin 2)) :
    (gl2MatchedPair.trir x a : Matrix (Fin 2) (Fin 2) ℚ) +
        (gl2MatchedPair.tril x a : Matrix (Fin 2) (Fin 2) ℚ) =
      ⁅(x : Matrix (Fin 2) (Fin 2) ℚ), (a : Matrix (Fin 2) (Fin 2) ℚ)⁆ := by
  have h1 := congrArg gl2BicrossedEquiv (bicrossedInr_bracket_bicrossedInl gl2MatchedPair x a)
  rw [gl2BicrossedEquiv.map_lie, map_add, gl2BicrossedEquiv_inl, gl2BicrossedEquiv_inr,
    gl2BicrossedEquiv_inl, gl2BicrossedEquiv_inr] at h1
  exact h1.symm

/-- The left-like mutual action `gl2MatchedPair.trir` is nonzero on `gl₂(ℚ)`. -/
theorem gl2MatchedPair_trir_ne_zero : gl2MatchedPair.trir ≠ 0 := fun h0 ↦ by
  let x : TauCeti.strictLowerTriangular ℚ (Fin 2) :=
    ⟨Matrix.single 1 0 1, TauCeti.single_mem_strictLowerTriangular (by decide) 1⟩
  let a : TauCeti.upperTriangular ℚ (Fin 2) :=
    ⟨Matrix.single 0 1 1, TauCeti.single_mem_upperTriangular (by decide) 1⟩
  have hsum := congrArg (· 0 0) (gl2MatchedPair_trir_add_tril x a)
  have htril : (gl2MatchedPair.tril x a : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 0 :=
    TauCeti.mem_strictLowerTriangular_iff.mp (gl2MatchedPair.tril x a).2 0 0 le_rfl
  simp [h0, htril, x, a, LieRing.of_associative_ring_bracket] at hsum

/-- The right-like mutual action `gl2MatchedPair.tril` is nonzero on `gl₂(ℚ)`. -/
theorem gl2MatchedPair_tril_ne_zero : gl2MatchedPair.tril ≠ 0 := fun h0 ↦ by
  let x : TauCeti.strictLowerTriangular ℚ (Fin 2) :=
    ⟨Matrix.single 1 0 1, TauCeti.single_mem_strictLowerTriangular (by decide) 1⟩
  let a : TauCeti.upperTriangular ℚ (Fin 2) :=
    ⟨Matrix.single 0 0 1, TauCeti.single_mem_upperTriangular (by decide) 1⟩
  have hsum := congrArg (· 1 0) (gl2MatchedPair_trir_add_tril x a)
  have htrir : (gl2MatchedPair.trir x a : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 :=
    TauCeti.mem_upperTriangular_iff.mp (gl2MatchedPair.trir x a).2 1 0 (by decide)
  simp [h0, htrir, x, a, LieRing.of_associative_ring_bracket] at hsum

end MatrixWitness

end Papers.arxiv_2306_15874
