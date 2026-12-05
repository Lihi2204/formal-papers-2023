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

public import Papers.arxiv_2306_15874.Extensions

/-!
# Classification of Unified Products and Rota–Baxter Lie Algebra Extensions

This module formalizes Section 2.3 of Xiao-song Peng and Yi Zhang, *"Extending structures of
Rota-Baxter Lie algebras"* (`arXiv:2306.15874v1`), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). It characterizes stabilizing morphisms between
unified products, defines the equivalence $\equiv$ and cohomology $\approx$ relations on
extending structures, establishes the bijections
$H^2_{(\mathfrak{g}, P_{\mathfrak{g}})}(V, (\mathfrak{g}, P_{\mathfrak{g}})) \simeq
\mathrm{Extd}(E, (\mathfrak{g}, P_{\mathfrak{g}}))$ and
$H^2(V, (\mathfrak{g}, P_{\mathfrak{g}})) \simeq
\mathrm{Extd}'(E, (\mathfrak{g}, P_{\mathfrak{g}}))$, and witnesses the strictness of the
canonical quotient surjection on `TauCeti.LieAlgebra.AffineLine ℚ`.

## Source correspondence

* `main.tex` (Section 2, lines 536–631):
  * Lemma 2.13 (`main.tex`, lines 538–559): `IsUnifiedProductHomPair`,
    `unifiedProductHomOfPair`, `isUnifiedProductHomPair_of_stabilizes`,
    `stabilizingRotaBaxterLieHomEquivPair`, `bijective_unifiedProductHomOfPair_iff`,
    `unifiedProductEquivOfPair`, `costabilizes_unifiedProductHomOfPair_iff`.
  * Definition 2.14 (`main.tex`, lines 577–588): `transformExtendingMaps`,
    `isExtendingStructure_transformExtendingMaps`, `ExtendingStructureEquiv`,
    `extendingStructureEquiv_iff_exists_iso`.
  * Theorem 2.15 (`main.tex`, lines 592–605): `equivalence_extendingStructureEquiv`,
    `H2RBLie`, `extendingStructureOfIsCompl_extensionOfIsCompl`, `h2RBLieEquivExtd`,
    `h2RBLieEquivExtdSubmodule`.
  * Remark (`main.tex`, lines 613–631): `cohomTransformExtendingMaps`,
    `ExtendingStructureCohomologous`, `extendingStructureCohomologous_iff_exists_iso`,
    `equivalence_extendingStructureCohomologous`, `H2CohomRBLie`, `h2CohomToH2RBLie`,
    `h2CohomToH2RBLie_surjective`, `h2CohomEquivExtdPrime`,
    `affineLine_h2CohomToH2RBLie_not_injective`.
-/

public section

namespace Papers.arxiv_2306_15874

/-! ### 1. Stabilizing Morphisms Between Unified Products -/

section UnifiedProductMorphisms

variable {k : Type*} [CommRing k] {g V : Type*}
  [LieRing g] [LieAlgebra k g] [AddCommGroup V] [Module k V]

/-- Six compatibility conditions characterizing pairs `(r : V →ₗ[k] g, v : V →ₗ[k] V)` that
induce a stabilizing morphism `(a, x) ↦ (a + r x, v x)` between unified products `Ω` and `Ω'`. -/
def IsUnifiedProductHomPair (P_g : g →ₗ[k] g) (Ω Ω' : ExtendingMaps k g V)
    (r : V →ₗ[k] g) (v : V →ₗ[k] V) : Prop :=
  (∀ (a : g) (x : V), Ω'.tril (v x) a = v (Ω.tril x a)) ∧
  (∀ (a : g) (x : V), r (Ω.tril x a) = ⁅r x, a⁆ - Ω.trir x a + Ω'.trir (v x) a) ∧
  (∀ x y : V, v (Ω.bracketV x y) =
    Ω'.bracketV (v x) (v y) + Ω'.tril (v x) (r y) - Ω'.tril (v y) (r x)) ∧
  (∀ x y : V, r (Ω.bracketV x y) =
    ⁅r x, r y⁆ + Ω'.trir (v x) (r y) - Ω'.trir (v y) (r x) + Ω'.f (v x) (v y) - Ω.f x y) ∧
  (∀ x : V, Ω.P1 x = P_g (r x) + Ω'.P1 (v x) - r (Ω.P2 x)) ∧
  (∀ x : V, v (Ω.P2 x) = Ω'.P2 (v x))

/-- Definitional unfolding of `IsUnifiedProductHomPair`. -/
theorem isUnifiedProductHomPair_def (P_g : g →ₗ[k] g) (Ω Ω' : ExtendingMaps k g V)
    (r : V →ₗ[k] g) (v : V →ₗ[k] V) :
    IsUnifiedProductHomPair P_g Ω Ω' r v =
      ((∀ (a : g) (x : V), Ω'.tril (v x) a = v (Ω.tril x a)) ∧
      (∀ (a : g) (x : V), r (Ω.tril x a) = ⁅r x, a⁆ - Ω.trir x a + Ω'.trir (v x) a) ∧
      (∀ x y : V, v (Ω.bracketV x y) =
        Ω'.bracketV (v x) (v y) + Ω'.tril (v x) (r y) - Ω'.tril (v y) (r x)) ∧
      (∀ x y : V, r (Ω.bracketV x y) =
        ⁅r x, r y⁆ + Ω'.trir (v x) (r y) - Ω'.trir (v y) (r x) + Ω'.f (v x) (v y) - Ω.f x y) ∧
      (∀ x : V, Ω.P1 x = P_g (r x) + Ω'.P1 (v x) - r (Ω.P2 x)) ∧
      (∀ x : V, v (Ω.P2 x) = Ω'.P2 (v x))) := by rfl

/-- Componentwise characterization of `IsUnifiedProductHomPair`. -/
@[simp, grind =] theorem isUnifiedProductHomPair_iff (P_g : g →ₗ[k] g)
    (Ω Ω' : ExtendingMaps k g V) (r : V →ₗ[k] g) (v : V →ₗ[k] V) :
    IsUnifiedProductHomPair P_g Ω Ω' r v ↔
      (∀ (a : g) (x : V), Ω'.tril (v x) a = v (Ω.tril x a)) ∧
      (∀ (a : g) (x : V), r (Ω.tril x a) = ⁅r x, a⁆ - Ω.trir x a + Ω'.trir (v x) a) ∧
      (∀ x y : V, v (Ω.bracketV x y) =
        Ω'.bracketV (v x) (v y) + Ω'.tril (v x) (r y) - Ω'.tril (v y) (r x)) ∧
      (∀ x y : V, r (Ω.bracketV x y) =
        ⁅r x, r y⁆ + Ω'.trir (v x) (r y) - Ω'.trir (v y) (r x) + Ω'.f (v x) (v y) - Ω.f x y) ∧
      (∀ x : V, Ω.P1 x = P_g (r x) + Ω'.P1 (v x) - r (Ω.P2 x)) ∧
      (∀ x : V, v (Ω.P2 x) = Ω'.P2 (v x)) := Iff.rfl

section UnifiedHomPair

variable {lam : k} {P_g : g →ₗ[k] g} {Ω Ω' : ExtendingStructure lam P_g V}

private lemma unifiedProductHomOfPair_map_lie {r : V →ₗ[k] g} {v : V →ₗ[k] V}
    (h : IsUnifiedProductHomPair P_g Ω.1 Ω'.1 r v) (u₁ u₂ : UnifiedProduct Ω) :
    (⟨⁅u₁, u₂⁆.fst + r ⁅u₁, u₂⁆.snd, v ⁅u₁, u₂⁆.snd⟩ : UnifiedProduct Ω') =
      ⁅(⟨u₁.fst + r u₁.snd, v u₁.snd⟩ : UnifiedProduct Ω'),
        ⟨u₂.fst + r u₂.snd, v u₂.snd⟩⁆ := by
  ext
  · simp only [UnifiedProduct.fst_bracket, UnifiedProduct.snd_bracket, map_add, map_sub,
      add_lie, lie_add]
    rw [h.2.1 u₂.fst u₁.snd, h.2.1 u₁.fst u₂.snd, h.2.2.2.1 u₁.snd u₂.snd,
      ← lie_skew u₁.fst (r u₂.snd)]
    abel
  · simp only [UnifiedProduct.snd_bracket, map_add, map_sub]
    rw [h.2.2.1 u₁.snd u₂.snd, h.1 u₂.fst u₁.snd, h.1 u₁.fst u₂.snd,
      h.1 (r u₂.snd) u₁.snd, h.1 (r u₁.snd) u₂.snd]
    abel

private lemma unifiedProductHomOfPair_map_rb {r : V →ₗ[k] g} {v : V →ₗ[k] V}
    (h : IsUnifiedProductHomPair P_g Ω.1 Ω'.1 r v) (u : UnifiedProduct Ω) :
    (⟨(unifiedOp Ω u).fst + r (unifiedOp Ω u).snd, v (unifiedOp Ω u).snd⟩ :
      UnifiedProduct Ω') = unifiedOp Ω' ⟨u.fst + r u.snd, v u.snd⟩ := by
  ext
  · simp only [unifiedOp_fst, unifiedOp_snd, map_add]; rw [h.2.2.2.2.1 u.snd]; abel
  · exact h.2.2.2.2.2 u.snd

/-- The Rota–Baxter Lie morphism `(a, x) ↦ (a + r x, v x)` between unified products. -/
def unifiedProductHomOfPair {r : V →ₗ[k] g} {v : V →ₗ[k] V}
    (h : IsUnifiedProductHomPair P_g Ω.1 Ω'.1 r v) :
    LieAlgebra.RotaBaxterLieHom (unifiedOp Ω) (unifiedOp Ω') where
  toFun u := ⟨u.fst + r u.snd, v u.snd⟩
  map_add' u₁ u₂ := by ext <;> simp [map_add]; abel
  map_smul' c u := by ext <;> simp [map_smul, smul_add]
  map_lie' {u₁ u₂} := unifiedProductHomOfPair_map_lie h u₁ u₂
  map_rb' u := unifiedProductHomOfPair_map_rb h u

/-- Underlying map formula for `unifiedProductHomOfPair`. -/
theorem unifiedProductHomOfPair_def {r : V →ₗ[k] g} {v : V →ₗ[k] V}
    (h : IsUnifiedProductHomPair P_g Ω.1 Ω'.1 r v) :
    ⇑(unifiedProductHomOfPair h) = fun u ↦ ⟨u.fst + r u.snd, v u.snd⟩ := by rfl

/-- First component of `unifiedProductHomOfPair h u`. -/
@[simp, grind =] theorem unifiedProductHomOfPair_fst {r : V →ₗ[k] g} {v : V →ₗ[k] V}
    (h : IsUnifiedProductHomPair P_g Ω.1 Ω'.1 r v) (u : UnifiedProduct Ω) :
    (unifiedProductHomOfPair h u).fst = u.fst + r u.snd := by rfl

/-- Second component of `unifiedProductHomOfPair h u`. -/
@[simp, grind =] theorem unifiedProductHomOfPair_snd {r : V →ₗ[k] g} {v : V →ₗ[k] V}
    (h : IsUnifiedProductHomPair P_g Ω.1 Ω'.1 r v) (u : UnifiedProduct Ω) :
    (unifiedProductHomOfPair h u).snd = v u.snd := by rfl

/-- Evaluation of `unifiedProductHomOfPair h` on `inlRotaBaxterHom Ω`. -/
@[simp, grind =] theorem unifiedProductHomOfPair_inl {r : V →ₗ[k] g} {v : V →ₗ[k] V}
    (h : IsUnifiedProductHomPair P_g Ω.1 Ω'.1 r v) (a : g) :
    unifiedProductHomOfPair h (inlRotaBaxterHom Ω a) = inlRotaBaxterHom Ω' a := by
  ext <;> simp

/-- `unifiedProductHomOfPair h` stabilizes $\mathfrak{g}$. -/
theorem unifiedProductHomOfPair_stabilizes {r : V →ₗ[k] g} {v : V →ₗ[k] V}
    (h : IsUnifiedProductHomPair P_g Ω.1 Ω'.1 r v) :
    Stabilizes (inlRotaBaxterHom Ω) (inlRotaBaxterHom Ω') (unifiedProductHomOfPair h) :=
  unifiedProductHomOfPair_inl h

/-- The linear map `r : V →ₗ[k] g` extracted from `ψ` via `r x = (ψ ⟨0, x⟩).fst`. -/
def stabilizesFst (ψ : LieAlgebra.RotaBaxterLieHom (unifiedOp Ω) (unifiedOp Ω')) :
    V →ₗ[k] g where
  toFun x := (ψ ⟨0, x⟩).fst
  map_add' x y := by
    rw [show (⟨0, x + y⟩ : UnifiedProduct Ω) = ⟨0, x⟩ + ⟨0, y⟩ by ext <;> simp, map_add]; rfl
  map_smul' c x := by
    rw [show (⟨0, c • x⟩ : UnifiedProduct Ω) = c • ⟨0, x⟩ by ext <;> simp, map_smul]; rfl

/-- Underlying function of `stabilizesFst`. -/
theorem stabilizesFst_def (ψ : LieAlgebra.RotaBaxterLieHom (unifiedOp Ω) (unifiedOp Ω')) :
    ⇑(stabilizesFst ψ) = fun x ↦ (ψ ⟨0, x⟩).fst := by rfl

/-- Pointwise evaluation of `stabilizesFst`. -/
@[simp, grind =] theorem stabilizesFst_apply
    (ψ : LieAlgebra.RotaBaxterLieHom (unifiedOp Ω) (unifiedOp Ω')) (x : V) :
    stabilizesFst ψ x = (ψ ⟨0, x⟩).fst := by rfl

/-- The linear map `v : V →ₗ[k] V` extracted from `ψ` via `v x = (ψ ⟨0, x⟩).snd`. -/
def stabilizesSnd (ψ : LieAlgebra.RotaBaxterLieHom (unifiedOp Ω) (unifiedOp Ω')) :
    V →ₗ[k] V where
  toFun x := (ψ ⟨0, x⟩).snd
  map_add' x y := by
    rw [show (⟨0, x + y⟩ : UnifiedProduct Ω) = ⟨0, x⟩ + ⟨0, y⟩ by ext <;> simp, map_add]; rfl
  map_smul' c x := by
    rw [show (⟨0, c • x⟩ : UnifiedProduct Ω) = c • ⟨0, x⟩ by ext <;> simp, map_smul]; rfl

/-- Underlying function of `stabilizesSnd`. -/
theorem stabilizesSnd_def (ψ : LieAlgebra.RotaBaxterLieHom (unifiedOp Ω) (unifiedOp Ω')) :
    ⇑(stabilizesSnd ψ) = fun x ↦ (ψ ⟨0, x⟩).snd := by rfl

/-- Pointwise evaluation of `stabilizesSnd`. -/
@[simp, grind =] theorem stabilizesSnd_apply
    (ψ : LieAlgebra.RotaBaxterLieHom (unifiedOp Ω) (unifiedOp Ω')) (x : V) :
    stabilizesSnd ψ x = (ψ ⟨0, x⟩).snd := by rfl

/-- Any stabilizing morphism `ψ` acts as `⟨u.fst + stabilizesFst ψ u.snd, stabilizesSnd ψ
u.snd⟩`. -/
theorem stabilizes_hom_apply_eq (ψ : LieAlgebra.RotaBaxterLieHom (unifiedOp Ω) (unifiedOp Ω'))
    (hψ : Stabilizes (inlRotaBaxterHom Ω) (inlRotaBaxterHom Ω') ψ) (u : UnifiedProduct Ω) :
    ψ u = ⟨u.fst + stabilizesFst ψ u.snd, stabilizesSnd ψ u.snd⟩ := by
  have hu : u = inlRotaBaxterHom Ω u.fst + ⟨0, u.snd⟩ := by ext <;> simp
  conv_lhs => rw [hu]
  rw [map_add, hψ u.fst]
  ext <;> simp

/-- Converse of `unifiedProductHomOfPair`: `(stabilizesFst ψ, stabilizesSnd ψ)` satisfies
`IsUnifiedProductHomPair` whenever `ψ` stabilizes $\mathfrak{g}$. -/
theorem isUnifiedProductHomPair_of_stabilizes
    (ψ : LieAlgebra.RotaBaxterLieHom (unifiedOp Ω) (unifiedOp Ω'))
    (hψ : Stabilizes (inlRotaBaxterHom Ω) (inlRotaBaxterHom Ω') ψ) :
    IsUnifiedProductHomPair P_g Ω.1 Ω'.1 (stabilizesFst ψ) (stabilizesSnd ψ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a x
    have hlie := congrArg UnifiedProduct.snd (ψ.map_lie (⟨0, x⟩ : UnifiedProduct Ω) ⟨a, 0⟩)
    simp only [stabilizes_hom_apply_eq ψ hψ, UnifiedProduct.snd_bracket, map_zero,
      LinearMap.zero_apply, zero_add, add_zero, sub_zero] at hlie
    exact hlie.symm
  · intro a x
    have hlie := congrArg UnifiedProduct.fst (ψ.map_lie (⟨0, x⟩ : UnifiedProduct Ω) ⟨a, 0⟩)
    simp only [stabilizes_hom_apply_eq ψ hψ, UnifiedProduct.fst_bracket,
      UnifiedProduct.snd_bracket, map_zero, LinearMap.zero_apply, zero_lie,
      add_zero, sub_zero, zero_add] at hlie
    rw [eq_sub_of_add_eq' hlie]; abel
  · intro x y
    have hlie := congrArg UnifiedProduct.snd (ψ.map_lie (⟨0, x⟩ : UnifiedProduct Ω) ⟨0, y⟩)
    simp only [stabilizes_hom_apply_eq ψ hψ, UnifiedProduct.snd_bracket, map_zero,
      zero_add, add_zero, sub_zero] at hlie
    exact hlie
  · intro x y
    have hlie := congrArg UnifiedProduct.fst (ψ.map_lie (⟨0, x⟩ : UnifiedProduct Ω) ⟨0, y⟩)
    simp only [stabilizes_hom_apply_eq ψ hψ, UnifiedProduct.fst_bracket,
      UnifiedProduct.snd_bracket, zero_lie, map_zero, zero_add, add_zero, sub_zero] at hlie
    rw [← hlie]; abel
  · intro x
    have hrb := congrArg UnifiedProduct.fst (ψ.map_rb (⟨0, x⟩ : UnifiedProduct Ω))
    simp only [stabilizes_hom_apply_eq ψ hψ, unifiedOp_fst, unifiedOp_snd, map_zero,
      zero_add] at hrb
    rw [← hrb]; abel
  · intro x
    have hrb := congrArg UnifiedProduct.snd (ψ.map_rb (⟨0, x⟩ : UnifiedProduct Ω))
    simp only [stabilizes_hom_apply_eq ψ hψ, unifiedOp_snd] at hrb
    exact hrb

/-- Explicit bijection (Lemma 2.13) between stabilizing morphisms
`unifiedOp Ω → unifiedOp Ω'` and pairs `(r, v)` satisfying `IsUnifiedProductHomPair`. -/
def stabilizingRotaBaxterLieHomEquivPair (Ω Ω' : ExtendingStructure lam P_g V) :
    { ψ : LieAlgebra.RotaBaxterLieHom (unifiedOp Ω) (unifiedOp Ω') //
        Stabilizes (inlRotaBaxterHom Ω) (inlRotaBaxterHom Ω') ψ } ≃
      { p : (V →ₗ[k] g) × (V →ₗ[k] V) // IsUnifiedProductHomPair P_g Ω.1 Ω'.1 p.1 p.2 } where
  toFun ψ := ⟨(stabilizesFst ψ.1, stabilizesSnd ψ.1),
    isUnifiedProductHomPair_of_stabilizes ψ.1 ψ.2⟩
  invFun p := ⟨unifiedProductHomOfPair p.2, unifiedProductHomOfPair_stabilizes p.2⟩
  left_inv ψ := by
    apply Subtype.ext; ext u
    · exact congrArg UnifiedProduct.fst (stabilizes_hom_apply_eq ψ.1 ψ.2 u).symm
    · exact congrArg UnifiedProduct.snd (stabilizes_hom_apply_eq ψ.1 ψ.2 u).symm
  right_inv p := by apply Subtype.ext; ext x <;> simp

/-- Underlying pair extracted by `stabilizingRotaBaxterLieHomEquivPair`. -/
theorem stabilizingRotaBaxterLieHomEquivPair_def
    (ψ : { ψ : LieAlgebra.RotaBaxterLieHom (unifiedOp Ω) (unifiedOp Ω') //
      Stabilizes (inlRotaBaxterHom Ω) (inlRotaBaxterHom Ω') ψ }) :
    (stabilizingRotaBaxterLieHomEquivPair Ω Ω' ψ).1 =
      (stabilizesFst ψ.1, stabilizesSnd ψ.1) := by rfl

/-- First linear map extracted by `stabilizingRotaBaxterLieHomEquivPair`. -/
@[simp, grind =] theorem stabilizingRotaBaxterLieHomEquivPair_apply_fst
    (ψ : { ψ : LieAlgebra.RotaBaxterLieHom (unifiedOp Ω) (unifiedOp Ω') //
      Stabilizes (inlRotaBaxterHom Ω) (inlRotaBaxterHom Ω') ψ }) :
    (stabilizingRotaBaxterLieHomEquivPair Ω Ω' ψ).1.1 = stabilizesFst ψ.1 := by rfl

/-- Second linear map extracted by `stabilizingRotaBaxterLieHomEquivPair`. -/
@[simp, grind =] theorem stabilizingRotaBaxterLieHomEquivPair_apply_snd
    (ψ : { ψ : LieAlgebra.RotaBaxterLieHom (unifiedOp Ω) (unifiedOp Ω') //
      Stabilizes (inlRotaBaxterHom Ω) (inlRotaBaxterHom Ω') ψ }) :
    (stabilizingRotaBaxterLieHomEquivPair Ω Ω' ψ).1.2 = stabilizesSnd ψ.1 := by rfl

/-- Inverse evaluation of `stabilizingRotaBaxterLieHomEquivPair`. -/
@[simp, grind =] theorem stabilizingRotaBaxterLieHomEquivPair_symm_apply
    (p : { p : (V →ₗ[k] g) × (V →ₗ[k] V) // IsUnifiedProductHomPair P_g Ω.1 Ω'.1 p.1 p.2 }) :
    ((stabilizingRotaBaxterLieHomEquivPair Ω Ω').symm p).1 =
      unifiedProductHomOfPair p.2 := by rfl

/-- `unifiedProductHomOfPair h` is bijective if and only if `v : V →ₗ[k] V` is bijective. -/
theorem bijective_unifiedProductHomOfPair_iff {r : V →ₗ[k] g} {v : V →ₗ[k] V}
    (h : IsUnifiedProductHomPair P_g Ω.1 Ω'.1 r v) :
    Function.Bijective (unifiedProductHomOfPair h) ↔ Function.Bijective v := by
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
    · have h0 : unifiedProductHomOfPair h ⟨-r x₁, x₁⟩ =
          unifiedProductHomOfPair h ⟨-r x₂, x₂⟩ := by ext <;> simp [hx]
      exact congrArg UnifiedProduct.snd (hinj h0)
    · obtain ⟨u, hu⟩ := hsurj ⟨0, y⟩; exact ⟨u.snd, congrArg UnifiedProduct.snd hu⟩
  · rintro ⟨vinj, vsurj⟩
    refine ⟨fun u₁ u₂ hu ↦ ?_, fun w ↦ ?_⟩
    · have hsnd : u₁.snd = u₂.snd := vinj (congrArg UnifiedProduct.snd hu)
      have h0 := congrArg UnifiedProduct.fst hu
      simp only [unifiedProductHomOfPair_fst, hsnd] at h0
      exact UnifiedProduct.ext (add_right_cancel h0) hsnd
    · obtain ⟨x, hx⟩ := vsurj w.snd
      exact ⟨⟨w.fst - r x, x⟩, by ext <;> simp [hx]⟩

/-- Constructive isomorphism `(a, x) ↦ (a + r x, v x)` when `v : V ≃ₗ[k] V`. -/
def unifiedProductEquivOfPair {r : V →ₗ[k] g} {v : V ≃ₗ[k] V}
    (h : IsUnifiedProductHomPair P_g Ω.1 Ω'.1 r v.toLinearMap) :
    LieAlgebra.RotaBaxterLieEquiv (unifiedOp Ω) (unifiedOp Ω') where
  toFun := unifiedProductHomOfPair h
  invFun w := ⟨w.fst - r (v.symm w.snd), v.symm w.snd⟩
  left_inv u := by ext <;> simp
  right_inv w := by ext <;> simp
  map_add' := (unifiedProductHomOfPair h).map_add'
  map_smul' := (unifiedProductHomOfPair h).map_smul'
  map_lie' := (unifiedProductHomOfPair h).map_lie'
  map_rb' := (unifiedProductHomOfPair h).map_rb'

/-- Underlying map formula for `unifiedProductEquivOfPair`. -/
theorem unifiedProductEquivOfPair_def {r : V →ₗ[k] g} {v : V ≃ₗ[k] V}
    (h : IsUnifiedProductHomPair P_g Ω.1 Ω'.1 r v.toLinearMap) :
    ⇑(unifiedProductEquivOfPair h) = fun u ↦ ⟨u.fst + r u.snd, v u.snd⟩ := by rfl

/-- First component of `unifiedProductEquivOfPair h u`. -/
@[simp, grind =] theorem unifiedProductEquivOfPair_fst {r : V →ₗ[k] g} {v : V ≃ₗ[k] V}
    (h : IsUnifiedProductHomPair P_g Ω.1 Ω'.1 r v.toLinearMap) (u : UnifiedProduct Ω) :
    (unifiedProductEquivOfPair h u).fst = u.fst + r u.snd := by rfl

/-- Second component of `unifiedProductEquivOfPair h u`. -/
@[simp, grind =] theorem unifiedProductEquivOfPair_snd {r : V →ₗ[k] g} {v : V ≃ₗ[k] V}
    (h : IsUnifiedProductHomPair P_g Ω.1 Ω'.1 r v.toLinearMap) (u : UnifiedProduct Ω) :
    (unifiedProductEquivOfPair h u).snd = v u.snd := by rfl

/-- First component of `(unifiedProductEquivOfPair h).symm w`. -/
@[simp, grind =] theorem unifiedProductEquivOfPair_symm_fst {r : V →ₗ[k] g} {v : V ≃ₗ[k] V}
    (h : IsUnifiedProductHomPair P_g Ω.1 Ω'.1 r v.toLinearMap) (w : UnifiedProduct Ω') :
    ((unifiedProductEquivOfPair h).symm w).fst = w.fst - r (v.symm w.snd) := by rfl

/-- Second component of `(unifiedProductEquivOfPair h).symm w`. -/
@[simp, grind =] theorem unifiedProductEquivOfPair_symm_snd {r : V →ₗ[k] g} {v : V ≃ₗ[k] V}
    (h : IsUnifiedProductHomPair P_g Ω.1 Ω'.1 r v.toLinearMap) (w : UnifiedProduct Ω') :
    ((unifiedProductEquivOfPair h).symm w).snd = v.symm w.snd := by rfl

/-- Evaluation of `unifiedProductEquivOfPair h` on `inlRotaBaxterHom Ω`. -/
@[simp, grind =] theorem unifiedProductEquivOfPair_inl {r : V →ₗ[k] g} {v : V ≃ₗ[k] V}
    (h : IsUnifiedProductHomPair P_g Ω.1 Ω'.1 r v.toLinearMap) (a : g) :
    unifiedProductEquivOfPair h (inlRotaBaxterHom Ω a) = inlRotaBaxterHom Ω' a := by
  ext <;> simp

/-- `unifiedProductEquivOfPair h` stabilizes $\mathfrak{g}$. -/
theorem unifiedProductEquivOfPair_stabilizes {r : V →ₗ[k] g} {v : V ≃ₗ[k] V}
    (h : IsUnifiedProductHomPair P_g Ω.1 Ω'.1 r v.toLinearMap) :
    Stabilizes (inlRotaBaxterHom Ω) (inlRotaBaxterHom Ω') (unifiedProductEquivOfPair h) :=
  unifiedProductEquivOfPair_inl h

private lemma stabilizes_symm_of_equiv
    (φ : LieAlgebra.RotaBaxterLieEquiv (unifiedOp Ω) (unifiedOp Ω'))
    (hφ : Stabilizes (inlRotaBaxterHom Ω) (inlRotaBaxterHom Ω') φ) :
    Stabilizes (inlRotaBaxterHom Ω') (inlRotaBaxterHom Ω) φ.symm := fun a ↦ by
  rw [← hφ a, φ.symm_apply_apply]

/-- Linear automorphism `V ≃ₗ[k] V` extracted from a stabilizing isomorphism `φ`. -/
def stabilizesLinearEquiv (φ : LieAlgebra.RotaBaxterLieEquiv (unifiedOp Ω) (unifiedOp Ω'))
    (hφ : Stabilizes (inlRotaBaxterHom Ω) (inlRotaBaxterHom Ω') φ) : V ≃ₗ[k] V where
  toLinearMap := stabilizesSnd φ.toRotaBaxterLieHom
  invFun := stabilizesSnd φ.symm.toRotaBaxterLieHom
  left_inv x := by
    have h1 := congrArg UnifiedProduct.snd (φ.symm_apply_apply ⟨0, x⟩)
    change (φ.symm.toRotaBaxterLieHom (φ.toRotaBaxterLieHom ⟨0, x⟩)).snd = x at h1
    rw [stabilizes_hom_apply_eq φ.toRotaBaxterLieHom hφ,
      stabilizes_hom_apply_eq φ.symm.toRotaBaxterLieHom (stabilizes_symm_of_equiv φ hφ)] at h1
    simpa using h1
  right_inv y := by
    have h1 := congrArg UnifiedProduct.snd (φ.apply_symm_apply ⟨0, y⟩)
    change (φ.toRotaBaxterLieHom (φ.symm.toRotaBaxterLieHom ⟨0, y⟩)).snd = y at h1
    rw [stabilizes_hom_apply_eq φ.symm.toRotaBaxterLieHom (stabilizes_symm_of_equiv φ hφ),
      stabilizes_hom_apply_eq φ.toRotaBaxterLieHom hφ] at h1
    simpa using h1

/-- Underlying linear map characterization of `stabilizesLinearEquiv`. -/
theorem stabilizesLinearEquiv_def
    (φ : LieAlgebra.RotaBaxterLieEquiv (unifiedOp Ω) (unifiedOp Ω'))
    (hφ : Stabilizes (inlRotaBaxterHom Ω) (inlRotaBaxterHom Ω') φ) :
    (stabilizesLinearEquiv φ hφ).toLinearMap = stabilizesSnd φ.toRotaBaxterLieHom := by rfl

/-- Underlying linear map of `stabilizesLinearEquiv φ hφ`. -/
@[simp, grind =] theorem stabilizesLinearEquiv_toLinearMap
    (φ : LieAlgebra.RotaBaxterLieEquiv (unifiedOp Ω) (unifiedOp Ω'))
    (hφ : Stabilizes (inlRotaBaxterHom Ω) (inlRotaBaxterHom Ω') φ) :
    (stabilizesLinearEquiv φ hφ).toLinearMap = stabilizesSnd φ.toRotaBaxterLieHom := by rfl

/-- Pointwise evaluation of `stabilizesLinearEquiv φ hφ`. -/
@[simp, grind =] theorem stabilizesLinearEquiv_apply
    (φ : LieAlgebra.RotaBaxterLieEquiv (unifiedOp Ω) (unifiedOp Ω'))
    (hφ : Stabilizes (inlRotaBaxterHom Ω) (inlRotaBaxterHom Ω') φ) (x : V) :
    stabilizesLinearEquiv φ hφ x = (φ ⟨0, x⟩).snd := by rfl

/-- Pointwise evaluation of `(stabilizesLinearEquiv φ hφ).symm`. -/
@[simp, grind =] theorem stabilizesLinearEquiv_symm_apply
    (φ : LieAlgebra.RotaBaxterLieEquiv (unifiedOp Ω) (unifiedOp Ω'))
    (hφ : Stabilizes (inlRotaBaxterHom Ω) (inlRotaBaxterHom Ω') φ) (y : V) :
    (stabilizesLinearEquiv φ hφ).symm y = (φ.symm ⟨0, y⟩).snd := by rfl

/-- `unifiedProductHomOfPair h` co-stabilizes `V` if and only if `v = LinearMap.id`. -/
theorem costabilizes_unifiedProductHomOfPair_iff {r : V →ₗ[k] g} {v : V →ₗ[k] V}
    (h : IsUnifiedProductHomPair P_g Ω.1 Ω'.1 r v) :
    Costabilizes (sndLinearMap Ω) (sndLinearMap Ω') (unifiedProductHomOfPair h) ↔
      v = LinearMap.id :=
  ⟨fun hc ↦ LinearMap.ext fun x ↦ hc ⟨0, x⟩, fun h0 u ↦ by simp [h0]⟩

end UnifiedHomPair

end UnifiedProductMorphisms

/-! ### 2. Equivalence of Rota–Baxter Lie Extending Structures -/

section ExtendingStructureEquivalence

variable {k : Type*} [CommRing k] {g V : Type*}
  [LieRing g] [LieAlgebra k g] [AddCommGroup V] [Module k V]

/-- Transport of an extending datum `Ω : ExtendingMaps k g V` by `r : V →ₗ[k] g` and
`v : V ≃ₗ[k] V` (Definition 2.14). -/
def transformExtendingMaps (P_g : g →ₗ[k] g) (Ω : ExtendingMaps k g V)
    (r : V →ₗ[k] g) (v : V ≃ₗ[k] V) : ExtendingMaps k g V where
  tril :=
    { toFun := fun x ↦
        { toFun := fun a ↦ v (Ω.tril (v.symm x) a)
          map_add' := fun a b ↦ by simp only [map_add]
          map_smul' := fun c a ↦ by simp only [map_smul, RingHom.id_apply] }
      map_add' := fun x y ↦ LinearMap.ext fun a ↦ by simp
      map_smul' := fun c x ↦ LinearMap.ext fun a ↦ by simp }
  trir :=
    { toFun := fun x ↦
        { toFun := fun a ↦ r (Ω.tril (v.symm x) a) + Ω.trir (v.symm x) a + ⁅a, r (v.symm x)⁆
          map_add' := fun a b ↦ by simp only [map_add, add_lie]; abel
          map_smul' := fun c a ↦ by simp only [map_smul, smul_lie, RingHom.id_apply, smul_add] }
      map_add' := fun x y ↦ LinearMap.ext fun a ↦ by simp [lie_add]; abel
      map_smul' := fun c x ↦ LinearMap.ext fun a ↦ by simp [lie_smul, smul_add] }
  f :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            Ω.f (v.symm x) (v.symm y) + r (Ω.bracketV (v.symm x) (v.symm y)) +
              ⁅r (v.symm x), r (v.symm y)⁆ - r (Ω.tril (v.symm x) (r (v.symm y))) -
              Ω.trir (v.symm x) (r (v.symm y)) + r (Ω.tril (v.symm y) (r (v.symm x))) +
              Ω.trir (v.symm y) (r (v.symm x))
          map_add' := fun y z ↦ by simp only [map_add, lie_add, LinearMap.add_apply]; abel
          map_smul' := fun c y ↦ by
            simp only [map_smul, lie_smul, LinearMap.smul_apply, RingHom.id_apply, smul_add,
              smul_sub] }
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ by simp [add_lie]; abel
      map_smul' := fun c x ↦ LinearMap.ext fun z ↦ by simp [smul_lie, smul_add, smul_sub] }
  bracketV :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            v (Ω.bracketV (v.symm x) (v.symm y)) -
              v (Ω.tril (v.symm x) (r (v.symm y))) + v (Ω.tril (v.symm y) (r (v.symm x)))
          map_add' := fun y z ↦ by simp only [map_add, LinearMap.add_apply]; abel
          map_smul' := fun c y ↦ by
            simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_add, smul_sub] }
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ by simp; abel
      map_smul' := fun c x ↦ LinearMap.ext fun z ↦ by simp [smul_add, smul_sub] }
  P1 :=
    { toFun := fun x ↦ Ω.P1 (v.symm x) - P_g (r (v.symm x)) + r (Ω.P2 (v.symm x))
      map_add' := fun x y ↦ by simp only [map_add]; abel
      map_smul' := fun c x ↦ by simp only [map_smul, RingHom.id_apply, smul_add, smul_sub] }
  P2 :=
    { toFun := fun x ↦ v (Ω.P2 (v.symm x))
      map_add' := fun x y ↦ by simp only [map_add]
      map_smul' := fun c x ↦ by simp only [map_smul, RingHom.id_apply] }

/-- Evaluation of `(transformExtendingMaps P_g Ω r v).tril`. -/
@[simp, grind =] theorem transformExtendingMaps_tril (P_g : g →ₗ[k] g)
    (Ω : ExtendingMaps k g V) (r : V →ₗ[k] g) (v : V ≃ₗ[k] V) (x : V) (a : g) :
    (transformExtendingMaps P_g Ω r v).tril x a = v (Ω.tril (v.symm x) a) := by rfl

/-- Evaluation of `(transformExtendingMaps P_g Ω r v).trir`. -/
@[simp, grind =] theorem transformExtendingMaps_trir (P_g : g →ₗ[k] g)
    (Ω : ExtendingMaps k g V) (r : V →ₗ[k] g) (v : V ≃ₗ[k] V) (x : V) (a : g) :
    (transformExtendingMaps P_g Ω r v).trir x a =
      r (Ω.tril (v.symm x) a) + Ω.trir (v.symm x) a + ⁅a, r (v.symm x)⁆ := by rfl

/-- Evaluation of `(transformExtendingMaps P_g Ω r v).f`. -/
@[simp, grind =] theorem transformExtendingMaps_f (P_g : g →ₗ[k] g)
    (Ω : ExtendingMaps k g V) (r : V →ₗ[k] g) (v : V ≃ₗ[k] V) (x y : V) :
    (transformExtendingMaps P_g Ω r v).f x y =
      Ω.f (v.symm x) (v.symm y) + r (Ω.bracketV (v.symm x) (v.symm y)) +
        ⁅r (v.symm x), r (v.symm y)⁆ - r (Ω.tril (v.symm x) (r (v.symm y))) -
        Ω.trir (v.symm x) (r (v.symm y)) + r (Ω.tril (v.symm y) (r (v.symm x))) +
        Ω.trir (v.symm y) (r (v.symm x)) := by rfl

/-- Evaluation of `(transformExtendingMaps P_g Ω r v).bracketV`. -/
@[simp, grind =] theorem transformExtendingMaps_bracketV (P_g : g →ₗ[k] g)
    (Ω : ExtendingMaps k g V) (r : V →ₗ[k] g) (v : V ≃ₗ[k] V) (x y : V) :
    (transformExtendingMaps P_g Ω r v).bracketV x y =
      v (Ω.bracketV (v.symm x) (v.symm y)) -
        v (Ω.tril (v.symm x) (r (v.symm y))) + v (Ω.tril (v.symm y) (r (v.symm x))) := by rfl

/-- Evaluation of `(transformExtendingMaps P_g Ω r v).P1`. -/
@[simp, grind =] theorem transformExtendingMaps_P1 (P_g : g →ₗ[k] g)
    (Ω : ExtendingMaps k g V) (r : V →ₗ[k] g) (v : V ≃ₗ[k] V) (x : V) :
    (transformExtendingMaps P_g Ω r v).P1 x =
      Ω.P1 (v.symm x) - P_g (r (v.symm x)) + r (Ω.P2 (v.symm x)) := by rfl

/-- Evaluation of `(transformExtendingMaps P_g Ω r v).P2`. -/
@[simp, grind =] theorem transformExtendingMaps_P2 (P_g : g →ₗ[k] g)
    (Ω : ExtendingMaps k g V) (r : V →ₗ[k] g) (v : V ≃ₗ[k] V) (x : V) :
    (transformExtendingMaps P_g Ω r v).P2 x = v (Ω.P2 (v.symm x)) := by rfl

/-- Any `(r, v)` with `v : V ≃ₗ[k] V` satisfies `IsUnifiedProductHomPair` between `Ω` and
`transformExtendingMaps P_g Ω r v`. -/
theorem isUnifiedProductHomPair_transformExtendingMaps (P_g : g →ₗ[k] g)
    (Ω : ExtendingMaps k g V) (r : V →ₗ[k] g) (v : V ≃ₗ[k] V) :
    IsUnifiedProductHomPair P_g Ω (transformExtendingMaps P_g Ω r v) r v.toLinearMap := by
  refine ⟨fun a x ↦ by simp, fun a x ↦ ?_, fun x y ↦ by simp; abel, fun x y ↦ ?_,
    fun x ↦ by simp; abel, fun x ↦ by simp⟩
  · simp only [LinearEquiv.coe_toLinearMap, transformExtendingMaps_trir,
      LinearEquiv.symm_apply_apply]
    rw [← lie_skew (r x) a]; abel
  · simp only [LinearEquiv.coe_toLinearMap, transformExtendingMaps_trir,
      LinearEquiv.symm_apply_apply, transformExtendingMaps_f]
    rw [← lie_skew (r x) (r y)]; abel

/-- Any `IsUnifiedProductHomPair` with invertible `v : V ≃ₗ[k] V` uniquely determines `Ω'`. -/
theorem eq_transformExtendingMaps_of_isUnifiedProductHomPair {P_g : g →ₗ[k] g}
    {Ω Ω' : ExtendingMaps k g V} {r : V →ₗ[k] g} {v : V ≃ₗ[k] V}
    (h : IsUnifiedProductHomPair P_g Ω Ω' r v.toLinearMap) :
    Ω' = transformExtendingMaps P_g Ω r v := by
  ext x a
  · simpa using h.1 a (v.symm x)
  · have h2 := h.2.1 a (v.symm x)
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h2
    simp only [transformExtendingMaps_trir]
    have h2' : Ω'.trir x a =
        r (Ω.tril (v.symm x) a) + Ω.trir (v.symm x) a - ⁅r (v.symm x), a⁆ := by
      rw [h2]; abel
    rw [h2', ← lie_skew a (r (v.symm x))]; abel
  · have h4 := h.2.2.2.1 (v.symm x) (v.symm a)
    have h2xy := h.2.1 (r (v.symm a)) (v.symm x)
    have h2yx := h.2.1 (r (v.symm x)) (v.symm a)
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h4 h2xy h2yx
    simp only [transformExtendingMaps_f]
    have h4' : Ω'.f x a = r (Ω.bracketV (v.symm x) (v.symm a)) + Ω.f (v.symm x) (v.symm a) -
        ⁅r (v.symm x), r (v.symm a)⁆ - Ω'.trir x (r (v.symm a)) + Ω'.trir a (r (v.symm x)) := by
      rw [h4]; abel
    have hx : Ω'.trir x (r (v.symm a)) = r (Ω.tril (v.symm x) (r (v.symm a))) -
        ⁅r (v.symm x), r (v.symm a)⁆ + Ω.trir (v.symm x) (r (v.symm a)) := by
      rw [h2xy]; abel
    have hy : Ω'.trir a (r (v.symm x)) = r (Ω.tril (v.symm a) (r (v.symm x))) -
        ⁅r (v.symm a), r (v.symm x)⁆ + Ω.trir (v.symm a) (r (v.symm x)) := by
      rw [h2yx]; abel
    rw [h4', hx, hy, ← lie_skew (r (v.symm x)) (r (v.symm a))]; abel
  · have h3 := h.2.2.1 (v.symm x) (v.symm a)
    have h1xy := h.1 (r (v.symm a)) (v.symm x)
    have h1yx := h.1 (r (v.symm x)) (v.symm a)
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h3 h1xy h1yx
    simp only [transformExtendingMaps_bracketV, ← h1xy, ← h1yx]
    rw [h3]; abel
  · have h5 := h.2.2.2.2.1 (v.symm x)
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h5
    simp only [transformExtendingMaps_P1]; rw [h5]; abel
  · simpa using (h.2.2.2.2.2 (v.symm x)).symm

private def pairProdEquiv (r : V →ₗ[k] g) (v : V ≃ₗ[k] V) : (g × V) ≃ₗ[k] (g × V) where
  toFun u := (u.1 + r u.2, v u.2)
  invFun w := (w.1 - r (v.symm w.2), v.symm w.2)
  left_inv u := by ext <;> simp
  right_inv w := by ext <;> simp
  map_add' u₁ u₂ := by ext <;> simp [map_add]; abel
  map_smul' c u := by ext <;> simp [map_smul, smul_add]

private lemma pairProdEquiv_bracket (P_g : g →ₗ[k] g) (Ω : ExtendingMaps k g V)
    (r : V →ₗ[k] g) (v : V ≃ₗ[k] V) (u₁ u₂ : g × V) :
    pairProdEquiv r v (unifiedCoreBracket Ω u₁ u₂) =
      unifiedCoreBracket (transformExtendingMaps P_g Ω r v)
        (pairProdEquiv r v u₁) (pairProdEquiv r v u₂) := by
  have h := isUnifiedProductHomPair_transformExtendingMaps P_g Ω r v
  have hv : ∀ x : V, (v.toLinearMap : V → V) x = v x := fun _ ↦ rfl
  ext
  · simp only [pairProdEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      unifiedCoreBracket_fst, unifiedCoreBracket_snd, map_add, map_sub, add_lie, lie_add]
    rw [h.2.1 u₂.1 u₁.2, h.2.1 u₁.1 u₂.2, h.2.2.2.1 u₁.2 u₂.2, ← lie_skew u₁.1 (r u₂.2)]
    simp only [hv]; abel
  · simp only [pairProdEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      unifiedCoreBracket_snd, map_add, map_sub, ← hv]
    rw [h.2.2.1 u₁.2 u₂.2, h.1 u₂.1 u₁.2, h.1 u₁.1 u₂.2,
      h.1 (r u₂.2) u₁.2, h.1 (r u₁.2) u₂.2]
    abel

private lemma pairProdEquiv_op (P_g : g →ₗ[k] g) (Ω : ExtendingMaps k g V)
    (r : V →ₗ[k] g) (v : V ≃ₗ[k] V) (u : g × V) :
    pairProdEquiv r v (unifiedCoreOp P_g Ω u) =
      unifiedCoreOp P_g (transformExtendingMaps P_g Ω r v) (pairProdEquiv r v u) := by
  have h := isUnifiedProductHomPair_transformExtendingMaps P_g Ω r v
  have hv : ∀ x : V, (v.toLinearMap : V → V) x = v x := fun _ ↦ rfl
  ext
  · simp only [pairProdEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      unifiedCoreOp_fst, unifiedCoreOp_snd, map_add]
    rw [h.2.2.2.2.1 u.2]; simp only [hv]; abel
  · exact h.2.2.2.2.2 u.2

/-- Transporting an extending structure `Ω` by `(r, v)` yields an extending structure whenever
`P_g` is a Rota–Baxter Lie operator of weight $\lambda$. -/
theorem isExtendingStructure_transformExtendingMaps {lam : k} {P_g : g →ₗ[k] g}
    (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g) {Ω : ExtendingMaps k g V}
    (hΩ : IsExtendingStructure lam P_g Ω) (r : V →ₗ[k] g) (v : V ≃ₗ[k] V) :
    IsExtendingStructure lam P_g (transformExtendingMaps P_g Ω r v) := by
  let e := pairProdEquiv r v
  have hup := (isUnifiedProduct_iff_isExtendingStructure hP_g Ω).2 hΩ
  refine (isUnifiedProduct_iff_isExtendingStructure hP_g
    (transformExtendingMaps P_g Ω r v)).1 ⟨?_, ?_, ?_⟩
  · intro u
    rw [← e.apply_symm_apply u, show e (e.symm u) = pairProdEquiv r v (e.symm u) from rfl,
      ← pairProdEquiv_bracket P_g Ω r v, hup.1 (e.symm u), map_zero]
  · intro u w z
    rw [← e.apply_symm_apply u, ← e.apply_symm_apply w, ← e.apply_symm_apply z]
    simp only [show ∀ t, e t = pairProdEquiv r v t from fun _ ↦ rfl,
      ← pairProdEquiv_bracket P_g Ω r v, ← (pairProdEquiv r v).map_add]
    exact congrArg (pairProdEquiv r v) (hup.2.1 (e.symm u) (e.symm w) (e.symm z))
  · intro u w
    rw [← e.apply_symm_apply u, ← e.apply_symm_apply w]
    simp only [show ∀ t, e t = pairProdEquiv r v t from fun _ ↦ rfl,
      ← pairProdEquiv_op P_g Ω r v, ← pairProdEquiv_bracket P_g Ω r v,
      ← (pairProdEquiv r v).map_smul, ← (pairProdEquiv r v).map_add]
    exact congrArg (pairProdEquiv r v) (hup.2.2 (e.symm u) (e.symm w))

/-- Equivalence $\equiv$ of Rota–Baxter Lie extending structures
(Definition 2.14). -/
def ExtendingStructureEquiv (lam : k) (P_g : g →ₗ[k] g)
    (Ω Ω' : ExtendingStructure lam P_g V) : Prop :=
  ∃ (r : V →ₗ[k] g) (v : V ≃ₗ[k] V), Ω'.1 = transformExtendingMaps P_g Ω.1 r v

/-- Definitional unfolding of `ExtendingStructureEquiv`. -/
theorem extendingStructureEquiv_def (lam : k) (P_g : g →ₗ[k] g)
    (Ω Ω' : ExtendingStructure lam P_g V) :
    ExtendingStructureEquiv lam P_g Ω Ω' =
      (∃ (r : V →ₗ[k] g) (v : V ≃ₗ[k] V), Ω'.1 = transformExtendingMaps P_g Ω.1 r v) := by rfl

/-- Characterization of `ExtendingStructureEquiv`. -/
@[simp, grind =] theorem extendingStructureEquiv_iff (lam : k) (P_g : g →ₗ[k] g)
    (Ω Ω' : ExtendingStructure lam P_g V) :
    ExtendingStructureEquiv lam P_g Ω Ω' ↔
      ∃ (r : V →ₗ[k] g) (v : V ≃ₗ[k] V), Ω'.1 = transformExtendingMaps P_g Ω.1 r v := Iff.rfl

/-- Two extending structures are equivalent if and only if there exists a stabilizing isomorphism
between their unified products. -/
theorem extendingStructureEquiv_iff_exists_iso {lam : k} {P_g : g →ₗ[k] g}
    (Ω Ω' : ExtendingStructure lam P_g V) :
    ExtendingStructureEquiv lam P_g Ω Ω' ↔
      ∃ φ : LieAlgebra.RotaBaxterLieEquiv (unifiedOp Ω) (unifiedOp Ω'),
        Stabilizes (inlRotaBaxterHom Ω) (inlRotaBaxterHom Ω') φ := by
  constructor
  · rintro ⟨r, v, hΩ'⟩
    have hpair : IsUnifiedProductHomPair P_g Ω.1 Ω'.1 r v.toLinearMap := by
      rw [hΩ']; exact isUnifiedProductHomPair_transformExtendingMaps P_g Ω.1 r v
    exact ⟨unifiedProductEquivOfPair hpair, unifiedProductEquivOfPair_stabilizes hpair⟩
  · rintro ⟨φ, hφ⟩
    have hpair := isUnifiedProductHomPair_of_stabilizes φ.toRotaBaxterLieHom hφ
    exact ⟨stabilizesFst φ.toRotaBaxterLieHom, stabilizesLinearEquiv φ hφ,
      eq_transformExtendingMaps_of_isUnifiedProductHomPair hpair⟩

end ExtendingStructureEquivalence

/-! ### 3. Classification Theorem for Extensions -/

section ClassificationTheorem

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- `ExtendingStructureEquiv lam P_g` is an equivalence relation on `ExtendingStructure lam P_g V`
(Theorem 2.15(a)). -/
theorem equivalence_extendingStructureEquiv (lam : k) (P_g : g →ₗ[k] g) (V : Type*)
    [AddCommGroup V] [Module k V] :
    Equivalence (ExtendingStructureEquiv (k := k) (g := g) (V := V) lam P_g) := by
  refine ⟨fun Ω ↦ ?_, fun {Ω Ω'} h ↦ ?_, fun {Ω₁ Ω₂ Ω₃} h₁ h₂ ↦ ?_⟩
  · exact (extendingStructureEquiv_iff_exists_iso Ω Ω).2
      ⟨LieAlgebra.RotaBaxterLieEquiv.refl (unifiedOp Ω), fun _ ↦ rfl⟩
  · obtain ⟨φ, hφ⟩ := (extendingStructureEquiv_iff_exists_iso Ω Ω').1 h
    exact (extendingStructureEquiv_iff_exists_iso Ω' Ω).2
      ⟨φ.symm, fun a ↦ by rw [← hφ a, φ.symm_apply_apply]⟩
  · obtain ⟨φ₁, hφ₁⟩ := (extendingStructureEquiv_iff_exists_iso Ω₁ Ω₂).1 h₁
    obtain ⟨φ₂, hφ₂⟩ := (extendingStructureEquiv_iff_exists_iso Ω₂ Ω₃).1 h₂
    exact (extendingStructureEquiv_iff_exists_iso Ω₁ Ω₃).2
      ⟨φ₁.trans φ₂, fun a ↦ by simp [hφ₁ a, hφ₂ a]⟩

/-- The non-abelian classification object
$H^2_{(\mathfrak{g}, P_{\mathfrak{g}})}(V, (\mathfrak{g}, P_{\mathfrak{g}}))$, defined as the
quotient of all Rota–Baxter Lie extending structures by `ExtendingStructureEquiv`. -/
@[expose]
def H2RBLie (lam : k) (P_g : g →ₗ[k] g) (V : Type*)
    [AddCommGroup V] [Module k V] : Type _ :=
  Quotient (⟨ExtendingStructureEquiv lam P_g, equivalence_extendingStructureEquiv lam P_g V⟩ :
    Setoid (ExtendingStructure lam P_g V))

namespace H2RBLie

variable {lam : k} {P_g : g →ₗ[k] g} {V : Type*} [AddCommGroup V] [Module k V]

/-- Canonical quotient projection `ExtendingStructure lam P_g V → H2RBLie lam P_g V`. -/
def mk (Ω : ExtendingStructure lam P_g V) : H2RBLie lam P_g V := Quotient.mk _ Ω

/-- Definitional unfolding of `H2RBLie.mk`. -/
theorem mk_def (Ω : ExtendingStructure lam P_g V) :
    (mk Ω : H2RBLie lam P_g V) = Quotient.mk _ Ω := by rfl

/-- Two equivalent extending structures represent the same class in `H2RBLie`. -/
theorem sound {Ω Ω' : ExtendingStructure lam P_g V} (h : ExtendingStructureEquiv lam P_g Ω Ω') :
    (mk Ω : H2RBLie lam P_g V) = mk Ω' := Quotient.sound h

/-- Equality of classes in `H2RBLie` implies `ExtendingStructureEquiv`. -/
theorem exact {Ω Ω' : ExtendingStructure lam P_g V} (h : (mk Ω : H2RBLie lam P_g V) = mk Ω') :
    ExtendingStructureEquiv lam P_g Ω Ω' := Quotient.exact h

/-- Equivalence characterization for equality in `H2RBLie`. -/
@[simp, grind =] theorem eq {Ω Ω' : ExtendingStructure lam P_g V} :
    (mk Ω : H2RBLie lam P_g V) = mk Ω' ↔ ExtendingStructureEquiv lam P_g Ω Ω' := Quotient.eq

/-- Induction principle on `H2RBLie`. -/
theorem inductionOn {motive : H2RBLie lam P_g V → Prop} (q : H2RBLie lam P_g V)
    (h : ∀ Ω, motive (mk Ω)) : motive q := Quotient.inductionOn q h

/-- Descent of an invariant map on `ExtendingStructure lam P_g V` to `H2RBLie lam P_g V`. -/
def lift {α : Sort*} (f : ExtendingStructure lam P_g V → α)
    (hf : ∀ Ω Ω', ExtendingStructureEquiv lam P_g Ω Ω' → f Ω = f Ω') :
    H2RBLie lam P_g V → α := Quotient.lift f hf

/-- Definitional unfolding of `H2RBLie.lift`. -/
theorem lift_def {α : Sort*} (f : ExtendingStructure lam P_g V → α)
    (hf : ∀ Ω Ω', ExtendingStructureEquiv lam P_g Ω Ω' → f Ω = f Ω') :
    lift f hf = Quotient.lift f hf := by rfl

/-- Evaluation of `H2RBLie.lift` on `H2RBLie.mk Ω`. -/
@[simp, grind =] theorem lift_mk {α : Sort*} (f : ExtendingStructure lam P_g V → α)
    (hf : ∀ Ω Ω', ExtendingStructureEquiv lam P_g Ω Ω' → f Ω = f Ω')
    (Ω : ExtendingStructure lam P_g V) : lift f hf (mk Ω) = f Ω := by rfl

/-- Surjectivity of `H2RBLie.mk`. -/
theorem mk_surjective :
    Function.Surjective (mk (k := k) (g := g) (lam := lam) (P_g := P_g) (V := V)) :=
  fun q ↦ Quotient.inductionOn q fun Ω ↦ ⟨Ω, rfl⟩

end H2RBLie

section IsComplBijection

variable {lam : k} {P_g : g →ₗ[k] g} (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g)
  {E : Type*} [AddCommGroup E] [Module k E]
  {i_g : g →ₗ[k] E} (hi : Function.Injective i_g)
  {V : Submodule k E} (hGV : IsCompl (LinearMap.range i_g) V)

/-- Extracting the extending structure from `extensionOfIsCompl hP_g hi hGV Ω` recovers `Ω`. -/
@[simp] theorem extendingStructureOfIsCompl_extensionOfIsCompl
    (Ω : ExtendingStructure lam P_g V) :
    extendingStructureOfIsCompl hP_g hi hGV (extensionOfIsCompl hP_g hi hGV Ω) = Ω := by
  let e := isComplLinearEquiv hi hGV
  have hia : ∀ a : g, e.symm (i_g a) = (a, 0) := fun a ↦ by
    have ha : i_g a = e (a, 0) := by change i_g a = isComplLinearEquiv hi hGV (a, 0); simp
    rw [ha, e.symm_apply_apply]
  have hx : ∀ x : V, e.symm (x : E) = (0, x) := fun x ↦ by
    have hx0 : (x : E) = e (0, x) := by change (x : E) = isComplLinearEquiv hi hGV (0, x); simp
    rw [hx0, e.symm_apply_apply]
  have hfst : ∀ u : g × V, injComplRetract hi hGV (e u) = u.1 := fun u ↦
    congrArg Prod.fst (e.symm_apply_apply u)
  have hsnd : ∀ u : g × V, complProj hGV (e u) = u.2 := fun u ↦
    congrArg Prod.snd (e.symm_apply_apply u)
  apply Subtype.ext; ext x a
  · change (complProj hGV (e (unifiedCoreBracket Ω.1 (e.symm (x : E)) (e.symm (i_g a)))) : E) =
      (Ω.1.tril x a : E); rw [hsnd, hx x, hia a]; simp
  · change injComplRetract hi hGV (e (unifiedCoreBracket Ω.1 (e.symm (x : E)) (e.symm (i_g a)))) =
      Ω.1.trir x a; rw [hfst, hx x, hia a]; simp
  · change injComplRetract hi hGV (e (unifiedCoreBracket Ω.1 (e.symm (x : E)) (e.symm (a : E)))) =
      Ω.1.f x a; rw [hfst, hx x, hx a]; simp
  · change (complProj hGV (e (unifiedCoreBracket Ω.1 (e.symm (x : E)) (e.symm (a : E)))) : E) =
      (Ω.1.bracketV x a : E); rw [hsnd, hx x, hx a]; simp
  · change injComplRetract hi hGV (e (unifiedCoreOp P_g Ω.1 (e.symm (x : E)))) = Ω.1.P1 x
    rw [hfst, hx x]; simp
  · change (complProj hGV (e (unifiedCoreOp P_g Ω.1 (e.symm (x : E)))) : E) = (Ω.1.P2 x : E)
    rw [hsnd, hx x]; simp

/-- `unifiedProductEquivExtensionOfIsCompl` stabilizes $\mathfrak{g}$ along `i_g`. -/
theorem unifiedProductEquivExtensionOfIsCompl_stabilizes
    (Ω : ExtendingStructure lam P_g V) (a : g) :
    (unifiedProductEquivExtensionOfIsCompl hP_g hi hGV Ω (inlRotaBaxterHom Ω a)).toCarrier =
      i_g a := by simp

/-- `extensionOfIsCompl` preserves and reflects equivalence. -/
theorem extensionEquiv_extensionOfIsCompl_iff (Ω Ω' : ExtendingStructure lam P_g V) :
    ExtensionEquiv (extensionOfIsCompl hP_g hi hGV Ω) (extensionOfIsCompl hP_g hi hGV Ω') ↔
      ExtendingStructureEquiv lam P_g Ω Ω' := by
  let eΩ := unifiedProductEquivExtensionOfIsCompl hP_g hi hGV Ω
  let eΩ' := unifiedProductEquivExtensionOfIsCompl hP_g hi hGV Ω'
  rw [extendingStructureEquiv_iff_exists_iso]
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨eΩ.trans (ψ.trans eΩ'.symm), fun a ↦ ?_⟩
    have ha : eΩ (inlRotaBaxterHom Ω a) = ⟨i_g a⟩ :=
      RotaBaxterLieOn.Space.toCarrier_injective
        (unifiedProductEquivExtensionOfIsCompl_stabilizes hP_g hi hGV Ω a)
    have h2 : eΩ' (inlRotaBaxterHom Ω' a) = ⟨i_g a⟩ :=
      RotaBaxterLieOn.Space.toCarrier_injective
        (unifiedProductEquivExtensionOfIsCompl_stabilizes hP_g hi hGV Ω' a)
    have h1 : ψ (eΩ (inlRotaBaxterHom Ω a)) = ⟨i_g a⟩ := by
      rw [ha]; exact RotaBaxterLieOn.Space.toCarrier_injective (hψ a)
    change eΩ'.symm (ψ (eΩ (inlRotaBaxterHom Ω a))) = inlRotaBaxterHom Ω' a
    rw [h1, ← h2, eΩ'.symm_apply_apply]
  · rintro ⟨φ, hφ⟩
    refine ⟨eΩ.symm.trans (φ.trans eΩ'), fun a ↦ ?_⟩
    have ha : eΩ.symm ⟨i_g a⟩ = inlRotaBaxterHom Ω a := by
      have h1 : (⟨i_g a⟩ : (extensionOfIsCompl hP_g hi hGV Ω).1.Space) =
          eΩ (inlRotaBaxterHom Ω a) :=
        RotaBaxterLieOn.Space.toCarrier_injective
          (unifiedProductEquivExtensionOfIsCompl_stabilizes hP_g hi hGV Ω a).symm
      rw [h1, eΩ.symm_apply_apply]
    change (eΩ' (φ (eΩ.symm ⟨i_g a⟩))).toCarrier = i_g a
    rw [ha, hφ a, unifiedProductEquivExtensionOfIsCompl_stabilizes]

/-- `extendingStructureOfIsCompl` preserves and reflects equivalence. -/
theorem extendingStructureEquiv_extendingStructureOfIsCompl_iff
    (S₁ S₂ : SubalgebraExtension lam (LieAlgebraOps.ofInstances k g) P_g i_g) :
    ExtendingStructureEquiv lam P_g (extendingStructureOfIsCompl hP_g hi hGV S₁)
        (extendingStructureOfIsCompl hP_g hi hGV S₂) ↔ ExtensionEquiv S₁ S₂ := by
  have h := extensionEquiv_extensionOfIsCompl_iff hP_g hi hGV
    (extendingStructureOfIsCompl hP_g hi hGV S₁) (extendingStructureOfIsCompl hP_g hi hGV S₂)
  simpa [extensionOfIsCompl_extendingStructureOfIsCompl] using h.symm

/-- Explicit classification bijection `H2RBLie lam P_g V ≃ Extd lam ... P_g i_g`
(Theorem 2.15(b)). -/
noncomputable def h2RBLieEquivExtd :
    H2RBLie lam P_g V ≃ Extd lam (LieAlgebraOps.ofInstances k g) P_g i_g where
  toFun := H2RBLie.lift (fun Ω ↦ Quotient.mk _ (extensionOfIsCompl hP_g hi hGV Ω))
    fun Ω Ω' h ↦ Quotient.sound ((extensionEquiv_extensionOfIsCompl_iff hP_g hi hGV Ω Ω').2 h)
  invFun := Quotient.lift (fun S ↦ H2RBLie.mk (extendingStructureOfIsCompl hP_g hi hGV S))
    fun S₁ S₂ h ↦ H2RBLie.sound
      ((extendingStructureEquiv_extendingStructureOfIsCompl_iff hP_g hi hGV S₁ S₂).2 h)
  left_inv q := Quotient.inductionOn q fun Ω ↦ by
    change H2RBLie.mk
        (extendingStructureOfIsCompl hP_g hi hGV (extensionOfIsCompl hP_g hi hGV Ω)) =
      H2RBLie.mk Ω
    rw [extendingStructureOfIsCompl_extensionOfIsCompl]
  right_inv q := Quotient.inductionOn q fun S ↦ by
    change Quotient.mk _
        (extensionOfIsCompl hP_g hi hGV (extendingStructureOfIsCompl hP_g hi hGV S)) =
      Quotient.mk _ S
    rw [extensionOfIsCompl_extendingStructureOfIsCompl]

/-- Definitional characterization of `h2RBLieEquivExtd`. -/
theorem h2RBLieEquivExtd_def :
    ⇑(h2RBLieEquivExtd hP_g hi hGV) =
      H2RBLie.lift (fun Ω ↦ Quotient.mk _ (extensionOfIsCompl hP_g hi hGV Ω))
        fun Ω Ω' h ↦ Quotient.sound
          ((extensionEquiv_extensionOfIsCompl_iff hP_g hi hGV Ω Ω').2 h) := by rfl

/-- Evaluation of `h2RBLieEquivExtd` on `H2RBLie.mk Ω`. -/
@[simp, grind =] theorem h2RBLieEquivExtd_mk (Ω : ExtendingStructure lam P_g V) :
    h2RBLieEquivExtd hP_g hi hGV (H2RBLie.mk Ω) =
      Quotient.mk _ (extensionOfIsCompl hP_g hi hGV Ω) := by rfl

/-- Evaluation of `(h2RBLieEquivExtd ...).symm` on a class in `Extd`. -/
@[simp, grind =] theorem h2RBLieEquivExtd_symm_mk
    (S : SubalgebraExtension lam (LieAlgebraOps.ofInstances k g) P_g i_g) :
    (h2RBLieEquivExtd hP_g hi hGV).symm (Quotient.mk _ S) =
      H2RBLie.mk (extendingStructureOfIsCompl hP_g hi hGV S) := by rfl

end IsComplBijection

end ClassificationTheorem

/-! ### 4. Cohomology Equivalence and `H²(V, (g, P_g))` -/

section CohomTransform

variable {k : Type*} [CommRing k] {g V : Type*}
  [LieRing g] [LieAlgebra k g] [AddCommGroup V] [Module k V]

/-- Cohomologous deformation of `Ω` by `r : V →ₗ[k] g` (Remark after Theorem 2.15). -/
def cohomTransformExtendingMaps (P_g : g →ₗ[k] g) (Ω : ExtendingMaps k g V)
    (r : V →ₗ[k] g) : ExtendingMaps k g V where
  tril := Ω.tril
  trir :=
    { toFun := fun x ↦
        { toFun := fun a ↦ Ω.trir x a + r (Ω.tril x a) - ⁅r x, a⁆
          map_add' := fun a b ↦ by simp only [map_add, lie_add]; abel
          map_smul' := fun c a ↦ by
            simp only [map_smul, lie_smul, RingHom.id_apply, smul_add, smul_sub] }
      map_add' := fun x y ↦ LinearMap.ext fun a ↦ by simp [add_lie]; abel
      map_smul' := fun c x ↦ LinearMap.ext fun a ↦ by simp [smul_lie, smul_add, smul_sub] }
  f :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            Ω.f x y + r (Ω.bracketV x y) + ⁅r x, r y⁆ + Ω.trir y (r x) - Ω.trir x (r y) +
              r (Ω.tril y (r x)) - r (Ω.tril x (r y))
          map_add' := fun y z ↦ by simp only [map_add, lie_add, LinearMap.add_apply]; abel
          map_smul' := fun c y ↦ by
            simp only [map_smul, lie_smul, LinearMap.smul_apply, RingHom.id_apply, smul_add,
              smul_sub] }
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ by simp [add_lie]; abel
      map_smul' := fun c x ↦ LinearMap.ext fun z ↦ by simp [smul_lie, smul_add, smul_sub] }
  bracketV :=
    { toFun := fun x ↦
        { toFun := fun y ↦ Ω.bracketV x y - Ω.tril x (r y) + Ω.tril y (r x)
          map_add' := fun y z ↦ by simp only [map_add, LinearMap.add_apply]; abel
          map_smul' := fun c y ↦ by
            simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_add, smul_sub] }
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ by simp; abel
      map_smul' := fun c x ↦ LinearMap.ext fun z ↦ by simp [smul_add, smul_sub] }
  P1 :=
    { toFun := fun x ↦ Ω.P1 x - P_g (r x) + r (Ω.P2 x)
      map_add' := fun x y ↦ by simp only [map_add]; abel
      map_smul' := fun c x ↦ by simp only [map_smul, RingHom.id_apply, smul_add, smul_sub] }
  P2 := Ω.P2

/-- Evaluation of `(cohomTransformExtendingMaps P_g Ω r).tril`. -/
@[simp, grind =] theorem cohomTransformExtendingMaps_tril (P_g : g →ₗ[k] g)
    (Ω : ExtendingMaps k g V) (r : V →ₗ[k] g) :
    (cohomTransformExtendingMaps P_g Ω r).tril = Ω.tril := by rfl

/-- Evaluation of `(cohomTransformExtendingMaps P_g Ω r).trir`. -/
@[simp, grind =] theorem cohomTransformExtendingMaps_trir (P_g : g →ₗ[k] g)
    (Ω : ExtendingMaps k g V) (r : V →ₗ[k] g) (x : V) (a : g) :
    (cohomTransformExtendingMaps P_g Ω r).trir x a = Ω.trir x a + r (Ω.tril x a) - ⁅r x, a⁆ := by
  rfl

/-- Evaluation of `(cohomTransformExtendingMaps P_g Ω r).f`. -/
@[simp, grind =] theorem cohomTransformExtendingMaps_f (P_g : g →ₗ[k] g)
    (Ω : ExtendingMaps k g V) (r : V →ₗ[k] g) (x y : V) :
    (cohomTransformExtendingMaps P_g Ω r).f x y =
      Ω.f x y + r (Ω.bracketV x y) + ⁅r x, r y⁆ + Ω.trir y (r x) - Ω.trir x (r y) +
        r (Ω.tril y (r x)) - r (Ω.tril x (r y)) := by rfl

/-- Evaluation of `(cohomTransformExtendingMaps P_g Ω r).bracketV`. -/
@[simp, grind =] theorem cohomTransformExtendingMaps_bracketV (P_g : g →ₗ[k] g)
    (Ω : ExtendingMaps k g V) (r : V →ₗ[k] g) (x y : V) :
    (cohomTransformExtendingMaps P_g Ω r).bracketV x y =
      Ω.bracketV x y - Ω.tril x (r y) + Ω.tril y (r x) := by rfl

/-- Evaluation of `(cohomTransformExtendingMaps P_g Ω r).P1`. -/
@[simp, grind =] theorem cohomTransformExtendingMaps_P1 (P_g : g →ₗ[k] g)
    (Ω : ExtendingMaps k g V) (r : V →ₗ[k] g) (x : V) :
    (cohomTransformExtendingMaps P_g Ω r).P1 x = Ω.P1 x - P_g (r x) + r (Ω.P2 x) := by rfl

/-- Evaluation of `(cohomTransformExtendingMaps P_g Ω r).P2`. -/
@[simp, grind =] theorem cohomTransformExtendingMaps_P2 (P_g : g →ₗ[k] g)
    (Ω : ExtendingMaps k g V) (r : V →ₗ[k] g) :
    (cohomTransformExtendingMaps P_g Ω r).P2 = Ω.P2 := by rfl

/-- `cohomTransformExtendingMaps` coincides with `transformExtendingMaps` at
`LinearEquiv.refl`. -/
theorem cohomTransformExtendingMaps_eq_transformExtendingMaps (P_g : g →ₗ[k] g)
    (Ω : ExtendingMaps k g V) (r : V →ₗ[k] g) :
    cohomTransformExtendingMaps P_g Ω r =
      transformExtendingMaps P_g Ω r (LinearEquiv.refl k V) := by
  ext x a
  · simp
  · simp only [cohomTransformExtendingMaps_trir, transformExtendingMaps_trir,
      LinearEquiv.refl_symm, LinearEquiv.refl_apply]
    rw [← lie_skew (r x) a]; abel
  · simp; abel
  · simp
  · simp
  · simp

/-- Cohomologous deformation preserves `IsExtendingStructure` when `P_g` is Rota–Baxter. -/
theorem isExtendingStructure_cohomTransformExtendingMaps {lam : k} {P_g : g →ₗ[k] g}
    (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g) {Ω : ExtendingMaps k g V}
    (hΩ : IsExtendingStructure lam P_g Ω) (r : V →ₗ[k] g) :
    IsExtendingStructure lam P_g (cohomTransformExtendingMaps P_g Ω r) := by
  rw [cohomTransformExtendingMaps_eq_transformExtendingMaps]
  exact isExtendingStructure_transformExtendingMaps hP_g hΩ r (LinearEquiv.refl k V)

/-- Cohomology relation $\approx$ on Rota–Baxter Lie extending structures. -/
def ExtendingStructureCohomologous (lam : k) (P_g : g →ₗ[k] g)
    (Ω Ω' : ExtendingStructure lam P_g V) : Prop :=
  ∃ r : V →ₗ[k] g, Ω'.1 = cohomTransformExtendingMaps P_g Ω.1 r

/-- Definitional unfolding of `ExtendingStructureCohomologous`. -/
theorem extendingStructureCohomologous_def (lam : k) (P_g : g →ₗ[k] g)
    (Ω Ω' : ExtendingStructure lam P_g V) :
    ExtendingStructureCohomologous lam P_g Ω Ω' =
      (∃ r : V →ₗ[k] g, Ω'.1 = cohomTransformExtendingMaps P_g Ω.1 r) := by rfl

/-- Characterization of `ExtendingStructureCohomologous`. -/
@[simp, grind =] theorem extendingStructureCohomologous_iff (lam : k) (P_g : g →ₗ[k] g)
    (Ω Ω' : ExtendingStructure lam P_g V) :
    ExtendingStructureCohomologous lam P_g Ω Ω' ↔
      ∃ r : V →ₗ[k] g, Ω'.1 = cohomTransformExtendingMaps P_g Ω.1 r := Iff.rfl

/-- Two extending structures are cohomologous iff there is an isomorphism between their unified
products stabilizing $\mathfrak{g}$ and co-stabilizing `V`. -/
theorem extendingStructureCohomologous_iff_exists_iso {lam : k} {P_g : g →ₗ[k] g}
    (Ω Ω' : ExtendingStructure lam P_g V) :
    ExtendingStructureCohomologous lam P_g Ω Ω' ↔
      ∃ φ : LieAlgebra.RotaBaxterLieEquiv (unifiedOp Ω) (unifiedOp Ω'),
        Stabilizes (inlRotaBaxterHom Ω) (inlRotaBaxterHom Ω') φ ∧
        Costabilizes (sndLinearMap Ω) (sndLinearMap Ω') φ := by
  constructor
  · rintro ⟨r, hΩ'⟩
    have hΩ'' : Ω'.1 = transformExtendingMaps P_g Ω.1 r (LinearEquiv.refl k V) := by
      rwa [← cohomTransformExtendingMaps_eq_transformExtendingMaps]
    have hpair : IsUnifiedProductHomPair P_g Ω.1 Ω'.1 r
        (LinearEquiv.refl k V).toLinearMap := by
      rw [hΩ'']
      exact isUnifiedProductHomPair_transformExtendingMaps P_g Ω.1 r (LinearEquiv.refl k V)
    exact ⟨unifiedProductEquivOfPair hpair, unifiedProductEquivOfPair_stabilizes hpair,
      fun u ↦ by simp⟩
  · rintro ⟨φ, hstab, hcostab⟩
    have hpair := isUnifiedProductHomPair_of_stabilizes φ.toRotaBaxterLieHom hstab
    have hv : stabilizesSnd φ.toRotaBaxterLieHom = (LinearEquiv.refl k V).toLinearMap :=
      LinearMap.ext fun x ↦ hcostab ⟨0, x⟩
    refine ⟨stabilizesFst φ.toRotaBaxterLieHom, ?_⟩
    rw [cohomTransformExtendingMaps_eq_transformExtendingMaps]
    rw [hv] at hpair
    exact eq_transformExtendingMaps_of_isUnifiedProductHomPair hpair

/-- Cohomologous extending structures are equivalent. -/
theorem ExtendingStructureCohomologous.extendingStructureEquiv {lam : k} {P_g : g →ₗ[k] g}
    {Ω Ω' : ExtendingStructure lam P_g V}
    (h : ExtendingStructureCohomologous lam P_g Ω Ω') :
    ExtendingStructureEquiv lam P_g Ω Ω' :=
  let ⟨r, hr⟩ := h
  ⟨r, LinearEquiv.refl k V,
    hr.trans (cohomTransformExtendingMaps_eq_transformExtendingMaps P_g Ω.1 r)⟩

end CohomTransform

section CohomologyQuotient

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- `ExtendingStructureCohomologous lam P_g` is an equivalence relation. -/
theorem equivalence_extendingStructureCohomologous (lam : k) (P_g : g →ₗ[k] g) (V : Type*)
    [AddCommGroup V] [Module k V] :
    Equivalence (ExtendingStructureCohomologous (k := k) (g := g) (V := V) lam P_g) := by
  refine ⟨fun Ω ↦ ?_, fun {Ω Ω'} h ↦ ?_, fun {Ω₁ Ω₂ Ω₃} h₁ h₂ ↦ ?_⟩
  · exact (extendingStructureCohomologous_iff_exists_iso Ω Ω).2
      ⟨LieAlgebra.RotaBaxterLieEquiv.refl (unifiedOp Ω), fun _ ↦ rfl, fun _ ↦ rfl⟩
  · obtain ⟨φ, hs, hc⟩ := (extendingStructureCohomologous_iff_exists_iso Ω Ω').1 h
    refine (extendingStructureCohomologous_iff_exists_iso Ω' Ω).2
      ⟨φ.symm, fun a ↦ by rw [← hs a, φ.symm_apply_apply], fun w ↦ ?_⟩
    simpa using (hc (φ.symm w)).symm
  · obtain ⟨φ₁, hs₁, hc₁⟩ := (extendingStructureCohomologous_iff_exists_iso Ω₁ Ω₂).1 h₁
    obtain ⟨φ₂, hs₂, hc₂⟩ := (extendingStructureCohomologous_iff_exists_iso Ω₂ Ω₃).1 h₂
    exact (extendingStructureCohomologous_iff_exists_iso Ω₁ Ω₃).2
      ⟨φ₁.trans φ₂, fun a ↦ by simp [hs₁ a, hs₂ a], fun u ↦ by simp [hc₂ (φ₁ u), hc₁ u]⟩

/-- The cohomology quotient $H^2(V, (\mathfrak{g}, P_{\mathfrak{g}}))$ of Rota–Baxter Lie
extending structures modulo `ExtendingStructureCohomologous`. -/
@[expose]
def H2CohomRBLie (lam : k) (P_g : g →ₗ[k] g) (V : Type*)
    [AddCommGroup V] [Module k V] : Type _ :=
  Quotient (⟨ExtendingStructureCohomologous lam P_g,
    equivalence_extendingStructureCohomologous lam P_g V⟩ :
    Setoid (ExtendingStructure lam P_g V))

namespace H2CohomRBLie

variable {lam : k} {P_g : g →ₗ[k] g} {V : Type*} [AddCommGroup V] [Module k V]

/-- Canonical quotient projection `ExtendingStructure lam P_g V → H2CohomRBLie lam P_g V`. -/
def mk (Ω : ExtendingStructure lam P_g V) : H2CohomRBLie lam P_g V := Quotient.mk _ Ω

/-- Definitional unfolding of `H2CohomRBLie.mk`. -/
theorem mk_def (Ω : ExtendingStructure lam P_g V) :
    (mk Ω : H2CohomRBLie lam P_g V) = Quotient.mk _ Ω := by rfl

/-- Two cohomologous extending structures represent the same class in `H2CohomRBLie`. -/
theorem sound {Ω Ω' : ExtendingStructure lam P_g V}
    (h : ExtendingStructureCohomologous lam P_g Ω Ω') :
    (mk Ω : H2CohomRBLie lam P_g V) = mk Ω' := Quotient.sound h

/-- Equality of classes in `H2CohomRBLie` implies `ExtendingStructureCohomologous`. -/
theorem exact {Ω Ω' : ExtendingStructure lam P_g V}
    (h : (mk Ω : H2CohomRBLie lam P_g V) = mk Ω') :
    ExtendingStructureCohomologous lam P_g Ω Ω' := Quotient.exact h

/-- Equivalence characterization for equality in `H2CohomRBLie`. -/
@[simp, grind =] theorem eq {Ω Ω' : ExtendingStructure lam P_g V} :
    (mk Ω : H2CohomRBLie lam P_g V) = mk Ω' ↔
      ExtendingStructureCohomologous lam P_g Ω Ω' := Quotient.eq

/-- Induction principle on `H2CohomRBLie`. -/
theorem inductionOn {motive : H2CohomRBLie lam P_g V → Prop}
    (q : H2CohomRBLie lam P_g V) (h : ∀ Ω, motive (mk Ω)) : motive q :=
  Quotient.inductionOn q h

/-- Descent of a cohomology-invariant map on `ExtendingStructure lam P_g V` to `H2CohomRBLie`. -/
def lift {α : Sort*} (f : ExtendingStructure lam P_g V → α)
    (hf : ∀ Ω Ω', ExtendingStructureCohomologous lam P_g Ω Ω' → f Ω = f Ω') :
    H2CohomRBLie lam P_g V → α := Quotient.lift f hf

/-- Definitional unfolding of `H2CohomRBLie.lift`. -/
theorem lift_def {α : Sort*} (f : ExtendingStructure lam P_g V → α)
    (hf : ∀ Ω Ω', ExtendingStructureCohomologous lam P_g Ω Ω' → f Ω = f Ω') :
    lift f hf = Quotient.lift f hf := by rfl

/-- Evaluation of `H2CohomRBLie.lift` on `H2CohomRBLie.mk Ω`. -/
@[simp, grind =] theorem lift_mk {α : Sort*} (f : ExtendingStructure lam P_g V → α)
    (hf : ∀ Ω Ω', ExtendingStructureCohomologous lam P_g Ω Ω' → f Ω = f Ω')
    (Ω : ExtendingStructure lam P_g V) : lift f hf (mk Ω) = f Ω := by rfl

/-- Surjectivity of `H2CohomRBLie.mk`. -/
theorem mk_surjective :
    Function.Surjective (mk (k := k) (g := g) (lam := lam) (P_g := P_g) (V := V)) :=
  fun q ↦ Quotient.inductionOn q fun Ω ↦ ⟨Ω, rfl⟩

end H2CohomRBLie

/-- Canonical projection $H^2(V, (\mathfrak{g}, P_{\mathfrak{g}})) \to
H^2_{(\mathfrak{g}, P_{\mathfrak{g}})}(V, (\mathfrak{g}, P_{\mathfrak{g}}))$. -/
def h2CohomToH2RBLie (lam : k) (P_g : g →ₗ[k] g) (V : Type*) [AddCommGroup V] [Module k V] :
    H2CohomRBLie lam P_g V → H2RBLie lam P_g V :=
  H2CohomRBLie.lift H2RBLie.mk fun _ _ h ↦ H2RBLie.sound h.extendingStructureEquiv

/-- Definitional unfolding of `h2CohomToH2RBLie`. -/
theorem h2CohomToH2RBLie_def (lam : k) (P_g : g →ₗ[k] g) (V : Type*)
    [AddCommGroup V] [Module k V] :
    h2CohomToH2RBLie lam P_g V =
      H2CohomRBLie.lift H2RBLie.mk fun _ _ h ↦ H2RBLie.sound h.extendingStructureEquiv := by rfl

/-- Action of `h2CohomToH2RBLie` on `H2CohomRBLie.mk Ω`. -/
@[simp, grind =] theorem h2CohomToH2RBLie_mk (lam : k) (P_g : g →ₗ[k] g) (V : Type*)
    [AddCommGroup V] [Module k V] (Ω : ExtendingStructure lam P_g V) :
    h2CohomToH2RBLie lam P_g V (H2CohomRBLie.mk Ω) = H2RBLie.mk Ω := by rfl

/-- The canonical projection `h2CohomToH2RBLie` is surjective. -/
theorem h2CohomToH2RBLie_surjective (lam : k) (P_g : g →ₗ[k] g) (V : Type*)
    [AddCommGroup V] [Module k V] :
    Function.Surjective (h2CohomToH2RBLie lam P_g V) :=
  fun q ↦ Quotient.inductionOn q fun Ω ↦ ⟨H2CohomRBLie.mk Ω, rfl⟩

end CohomologyQuotient

section SubmoduleClassification

variable {k : Type*} [CommRing k] {E : Type*} [AddCommGroup E] [Module k E]
  {lam : k} {g : Submodule k E} {L_g : LieAlgebraOps k g} {P_g : g →ₗ[k] g}
  (hP_g : IsRotaBaxterLieOps lam L_g P_g)

/-- Canonical inclusion of `R_g.Space` into the ambient module `E` for `g : Submodule k E`. -/
def spaceIncl : (⟨L_g, P_g, hP_g⟩ : RotaBaxterLieOn k lam g).Space →ₗ[k] E where
  toFun a := a.toCarrier.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `spaceIncl hP_g`. -/
@[simp, grind =] theorem spaceIncl_apply
    (a : (⟨L_g, P_g, hP_g⟩ : RotaBaxterLieOn k lam g).Space) :
    spaceIncl hP_g a = a.toCarrier.1 := by rfl

/-- `spaceIncl hP_g` is injective. -/
theorem spaceIncl_injective : Function.Injective (spaceIncl hP_g) :=
  Subtype.val_injective.comp RotaBaxterLieOn.Space.toCarrier_injective

/-- Range of `spaceIncl hP_g` equals `g`. -/
@[simp] theorem range_spaceIncl : LinearMap.range (spaceIncl hP_g) = g := by
  ext x
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.toCarrier.2, fun hx ↦ ⟨⟨⟨x, hx⟩⟩, rfl⟩⟩

/-- Transport a `SubalgebraExtension` along `g.subtype` to one along `spaceIncl hP_g`. -/
def subExtToSpaceExt (S : SubalgebraExtension lam L_g P_g g.subtype) :
    SubalgebraExtension lam (LieAlgebraOps.ofInstances k
      (⟨L_g, P_g, hP_g⟩ : RotaBaxterLieOn k lam g).Space)
      (RotaBaxterLieOn.Space.op ⟨L_g, P_g, hP_g⟩) (spaceIncl hP_g) :=
  ⟨S.1, fun a b ↦ S.2.1 a.toCarrier b.toCarrier, fun a ↦ S.2.2 a.toCarrier⟩

/-- Underlying `RotaBaxterLieOn` of `subExtToSpaceExt hP_g S`. -/
@[simp, grind =] theorem subExtToSpaceExt_val (S : SubalgebraExtension lam L_g P_g g.subtype) :
    (subExtToSpaceExt hP_g S).1 = S.1 := by rfl

/-- Transport a `SubalgebraExtension` along `spaceIncl hP_g` back to one along `g.subtype`. -/
def spaceExtToSubExt
    (S : SubalgebraExtension lam (LieAlgebraOps.ofInstances k
      (⟨L_g, P_g, hP_g⟩ : RotaBaxterLieOn k lam g).Space)
      (RotaBaxterLieOn.Space.op ⟨L_g, P_g, hP_g⟩) (spaceIncl hP_g)) :
    SubalgebraExtension lam L_g P_g g.subtype :=
  ⟨S.1, fun a b ↦ S.2.1 ⟨a⟩ ⟨b⟩, fun a ↦ S.2.2 ⟨a⟩⟩

/-- Underlying `RotaBaxterLieOn` of `spaceExtToSubExt hP_g S`. -/
@[simp, grind =] theorem spaceExtToSubExt_val
    (S : SubalgebraExtension lam (LieAlgebraOps.ofInstances k
      (⟨L_g, P_g, hP_g⟩ : RotaBaxterLieOn k lam g).Space)
      (RotaBaxterLieOn.Space.op ⟨L_g, P_g, hP_g⟩) (spaceIncl hP_g)) :
    (spaceExtToSubExt hP_g S).1 = S.1 := by rfl

private lemma spaceExtToSubExt_subExtToSpaceExt (S : SubalgebraExtension lam L_g P_g g.subtype) :
    spaceExtToSubExt hP_g (subExtToSpaceExt hP_g S) = S := Subtype.ext rfl

private lemma subExtToSpaceExt_spaceExtToSubExt
    (S : SubalgebraExtension lam (LieAlgebraOps.ofInstances k
      (⟨L_g, P_g, hP_g⟩ : RotaBaxterLieOn k lam g).Space)
      (RotaBaxterLieOn.Space.op ⟨L_g, P_g, hP_g⟩) (spaceIncl hP_g)) :
    subExtToSpaceExt hP_g (spaceExtToSubExt hP_g S) = S := Subtype.ext rfl

private lemma extensionEquiv_spaceExt_iff
    (S₁ S₂ : SubalgebraExtension lam L_g P_g g.subtype) :
    ExtensionEquiv (subExtToSpaceExt hP_g S₁) (subExtToSpaceExt hP_g S₂) ↔
      ExtensionEquiv S₁ S₂ :=
  ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, fun a ↦ hφ ⟨a⟩⟩, fun ⟨φ, hφ⟩ ↦ ⟨φ, fun a ↦ hφ a.toCarrier⟩⟩

private lemma extensionCohomologous_spaceExtToSubExt {V : Submodule k E} (hGV : IsCompl g V)
    (S₁ S₂ : SubalgebraExtension lam (LieAlgebraOps.ofInstances k
      (⟨L_g, P_g, hP_g⟩ : RotaBaxterLieOn k lam g).Space)
      (RotaBaxterLieOn.Space.op ⟨L_g, P_g, hP_g⟩) (spaceIncl hP_g)) :
    ExtensionCohomologous hGV (spaceExtToSubExt hP_g S₁) (spaceExtToSubExt hP_g S₂) ↔
      ∃ φ : LieAlgebra.RotaBaxterLieEquiv (RotaBaxterLieOn.Space.op S₁.1)
          (RotaBaxterLieOn.Space.op S₂.1),
        (∀ a : (⟨L_g, P_g, hP_g⟩ : RotaBaxterLieOn k lam g).Space,
          (φ ⟨spaceIncl hP_g a⟩).toCarrier = spaceIncl hP_g a) ∧
        (∀ x : E, complProj hGV (φ ⟨x⟩).toCarrier = complProj hGV x) :=
  ⟨fun ⟨φ, hs, hc⟩ ↦ ⟨φ, fun a ↦ hs a.toCarrier, hc⟩,
   fun ⟨φ, hs, hc⟩ ↦ ⟨φ, fun a ↦ hs ⟨a⟩, hc⟩⟩

private lemma unifiedProductEquiv_spaceCostabilizes {V : Submodule k E} (hGV : IsCompl g V)
    (Ω : ExtendingStructure lam (RotaBaxterLieOn.Space.op ⟨L_g, P_g, hP_g⟩) V)
    (u : UnifiedProduct Ω) :
    complProj hGV (unifiedProductEquivExtensionOfIsCompl
      (RotaBaxterLieOn.Space.isRotaBaxterLieOperator ⟨L_g, P_g, hP_g⟩)
      (spaceIncl_injective hP_g) ((range_spaceIncl hP_g).symm ▸ hGV) Ω u).toCarrier =
      sndLinearMap Ω u := by
  rw [unifiedProductEquivExtensionOfIsCompl_toCarrier]
  change complProj hGV ((u.fst.toCarrier : E) + (u.snd : E)) = u.snd
  rw [map_add, complProj_apply_left, complProj_apply_right, zero_add]

/-- `Submodule` specialization of `h2RBLieEquivExtd` for `g V : Submodule k E` with
`hGV : IsCompl g V` and unbundled Rota–Baxter Lie structure `(L_g, P_g)` on `g`. -/
noncomputable def h2RBLieEquivExtdSubmodule {V : Submodule k E} (hGV : IsCompl g V) :
    H2RBLie lam (RotaBaxterLieOn.Space.op ⟨L_g, P_g, hP_g⟩) V ≃ Extd lam L_g P_g g.subtype :=
  (h2RBLieEquivExtd (RotaBaxterLieOn.Space.isRotaBaxterLieOperator ⟨L_g, P_g, hP_g⟩)
      (spaceIncl_injective hP_g) ((range_spaceIncl hP_g).symm ▸ hGV)).trans
    { toFun := Quotient.lift (fun S ↦ Quotient.mk _ (spaceExtToSubExt hP_g S))
        fun S₁ S₂ h ↦ Quotient.sound ((extensionEquiv_spaceExt_iff hP_g
          (spaceExtToSubExt hP_g S₁) (spaceExtToSubExt hP_g S₂)).1 h)
      invFun := Quotient.lift (fun S ↦ Quotient.mk _ (subExtToSpaceExt hP_g S))
        fun S₁ S₂ h ↦ Quotient.sound ((extensionEquiv_spaceExt_iff hP_g S₁ S₂).2 h)
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }

/-- Evaluation of `h2RBLieEquivExtdSubmodule` on `H2RBLie.mk Ω`. -/
@[simp, grind =] theorem h2RBLieEquivExtdSubmodule_mk {V : Submodule k E} (hGV : IsCompl g V)
    (Ω : ExtendingStructure lam (RotaBaxterLieOn.Space.op ⟨L_g, P_g, hP_g⟩) V) :
    h2RBLieEquivExtdSubmodule hP_g hGV (H2RBLie.mk Ω) =
      Quotient.mk _ (spaceExtToSubExt hP_g (extensionOfIsCompl
        (RotaBaxterLieOn.Space.isRotaBaxterLieOperator ⟨L_g, P_g, hP_g⟩)
        (spaceIncl_injective hP_g) ((range_spaceIncl hP_g).symm ▸ hGV) Ω)) := by rfl

/-- Evaluation of `(h2RBLieEquivExtdSubmodule hP_g hGV).symm` on a class in `Extd`. -/
@[simp, grind =] theorem h2RBLieEquivExtdSubmodule_symm_mk {V : Submodule k E}
    (hGV : IsCompl g V) (S : SubalgebraExtension lam L_g P_g g.subtype) :
    (h2RBLieEquivExtdSubmodule hP_g hGV).symm (Quotient.mk _ S) =
      H2RBLie.mk (extendingStructureOfIsCompl
        (RotaBaxterLieOn.Space.isRotaBaxterLieOperator ⟨L_g, P_g, hP_g⟩)
        (spaceIncl_injective hP_g) ((range_spaceIncl hP_g).symm ▸ hGV)
        (subExtToSpaceExt hP_g S)) := by rfl

private lemma cohom_extensionOfIsCompl_iff {V : Submodule k E} (hGV : IsCompl g V)
    (Ω Ω' : ExtendingStructure lam (RotaBaxterLieOn.Space.op ⟨L_g, P_g, hP_g⟩) V) :
    ExtensionCohomologous hGV
        (spaceExtToSubExt hP_g (extensionOfIsCompl
          (RotaBaxterLieOn.Space.isRotaBaxterLieOperator ⟨L_g, P_g, hP_g⟩)
          (spaceIncl_injective hP_g) ((range_spaceIncl hP_g).symm ▸ hGV) Ω))
        (spaceExtToSubExt hP_g (extensionOfIsCompl
          (RotaBaxterLieOn.Space.isRotaBaxterLieOperator ⟨L_g, P_g, hP_g⟩)
          (spaceIncl_injective hP_g) ((range_spaceIncl hP_g).symm ▸ hGV) Ω')) ↔
      ExtendingStructureCohomologous lam (RotaBaxterLieOn.Space.op ⟨L_g, P_g, hP_g⟩) Ω Ω' := by
  let hrb := RotaBaxterLieOn.Space.isRotaBaxterLieOperator ⟨L_g, P_g, hP_g⟩
  let hi := spaceIncl_injective hP_g; let hGV' := (range_spaceIncl hP_g).symm ▸ hGV
  let eΩ := unifiedProductEquivExtensionOfIsCompl hrb hi hGV' Ω
  let eΩ' := unifiedProductEquivExtensionOfIsCompl hrb hi hGV' Ω'
  have hst : ∀ (Ξ : ExtendingStructure lam (RotaBaxterLieOn.Space.op ⟨L_g, P_g, hP_g⟩) V) a,
      unifiedProductEquivExtensionOfIsCompl hrb hi hGV' Ξ (inlRotaBaxterHom Ξ a) =
        ⟨spaceIncl hP_g a⟩ := fun Ξ a ↦ RotaBaxterLieOn.Space.toCarrier_injective
    (unifiedProductEquivExtensionOfIsCompl_stabilizes hrb hi hGV' Ξ a)
  rw [extensionCohomologous_spaceExtToSubExt, extendingStructureCohomologous_iff_exists_iso]
  constructor
  · rintro ⟨ψ, hs, hc⟩
    refine ⟨eΩ.trans (ψ.trans eΩ'.symm), fun a ↦ ?_, fun u ↦ ?_⟩
    · have h1 : ψ (eΩ (inlRotaBaxterHom Ω a)) = ⟨spaceIncl hP_g a⟩ := by
        rw [hst Ω a]; exact RotaBaxterLieOn.Space.toCarrier_injective (hs a)
      change eΩ'.symm (ψ (eΩ (inlRotaBaxterHom Ω a))) = inlRotaBaxterHom Ω' a
      rw [h1, ← hst Ω' a, eΩ'.symm_apply_apply]
    · let w := eΩ'.symm (ψ (eΩ u))
      change sndLinearMap Ω' w = sndLinearMap Ω u
      rw [← unifiedProductEquiv_spaceCostabilizes hP_g hGV Ω' w, eΩ'.apply_symm_apply (ψ (eΩ u)),
        hc, unifiedProductEquiv_spaceCostabilizes hP_g hGV Ω u]
  · rintro ⟨φ, hs, hc⟩
    refine ⟨eΩ.symm.trans (φ.trans eΩ'), fun a ↦ ?_, fun x ↦ ?_⟩
    · have ha : eΩ.symm ⟨spaceIncl hP_g a⟩ = inlRotaBaxterHom Ω a := by
        rw [← hst Ω a, eΩ.symm_apply_apply]
      change (eΩ' (φ (eΩ.symm ⟨spaceIncl hP_g a⟩))).toCarrier = spaceIncl hP_g a
      rw [ha, hs a, unifiedProductEquivExtensionOfIsCompl_stabilizes]
    · let u := eΩ.symm ⟨x⟩
      change complProj hGV (eΩ' (φ u)).toCarrier = complProj hGV x
      rw [unifiedProductEquiv_spaceCostabilizes hP_g hGV Ω' (φ u), hc u,
        ← unifiedProductEquiv_spaceCostabilizes hP_g hGV Ω u, eΩ.apply_symm_apply ⟨x⟩]

/-- Explicit classification bijection between `H2CohomRBLie` and `ExtdPrime lam L_g P_g hGV`. -/
noncomputable def h2CohomEquivExtdPrime {V : Submodule k E} (hGV : IsCompl g V) :
    H2CohomRBLie lam (RotaBaxterLieOn.Space.op ⟨L_g, P_g, hP_g⟩) V ≃
      ExtdPrime lam L_g P_g hGV where
  toFun := H2CohomRBLie.lift
    (fun Ω ↦ Quotient.mk _ (spaceExtToSubExt hP_g (extensionOfIsCompl
      (RotaBaxterLieOn.Space.isRotaBaxterLieOperator ⟨L_g, P_g, hP_g⟩)
      (spaceIncl_injective hP_g) ((range_spaceIncl hP_g).symm ▸ hGV) Ω)))
    fun Ω Ω' h ↦ Quotient.sound ((cohom_extensionOfIsCompl_iff hP_g hGV Ω Ω').2 h)
  invFun := Quotient.lift
    (fun S ↦ H2CohomRBLie.mk (extendingStructureOfIsCompl
      (RotaBaxterLieOn.Space.isRotaBaxterLieOperator ⟨L_g, P_g, hP_g⟩)
      (spaceIncl_injective hP_g) ((range_spaceIncl hP_g).symm ▸ hGV)
      (subExtToSpaceExt hP_g S)))
    fun S₁ S₂ h ↦ H2CohomRBLie.sound <| by
      let hrb := RotaBaxterLieOn.Space.isRotaBaxterLieOperator ⟨L_g, P_g, hP_g⟩
      let hi := spaceIncl_injective hP_g; let hGV' := (range_spaceIncl hP_g).symm ▸ hGV
      have h0 := (cohom_extensionOfIsCompl_iff hP_g hGV
        (extendingStructureOfIsCompl hrb hi hGV' (subExtToSpaceExt hP_g S₁))
        (extendingStructureOfIsCompl hrb hi hGV' (subExtToSpaceExt hP_g S₂))).1
      simp only [extensionOfIsCompl_extendingStructureOfIsCompl,
        spaceExtToSubExt_subExtToSpaceExt] at h0
      exact h0 h
  left_inv q := Quotient.inductionOn q fun Ω ↦ by
    change H2CohomRBLie.mk (extendingStructureOfIsCompl _ (spaceIncl_injective hP_g) _
        (subExtToSpaceExt hP_g (spaceExtToSubExt hP_g (extensionOfIsCompl _ _ _ Ω)))) =
      H2CohomRBLie.mk Ω
    rw [subExtToSpaceExt_spaceExtToSubExt, extendingStructureOfIsCompl_extensionOfIsCompl]
  right_inv q := Quotient.inductionOn q fun S ↦ by
    change Quotient.mk _ (spaceExtToSubExt hP_g (extensionOfIsCompl _ (spaceIncl_injective hP_g) _
        (extendingStructureOfIsCompl _ _ _ (subExtToSpaceExt hP_g S)))) = Quotient.mk _ S
    rw [extensionOfIsCompl_extendingStructureOfIsCompl, spaceExtToSubExt_subExtToSpaceExt]

/-- Evaluation of `h2CohomEquivExtdPrime` on `H2CohomRBLie.mk Ω`. -/
@[simp, grind =] theorem h2CohomEquivExtdPrime_mk {V : Submodule k E} (hGV : IsCompl g V)
    (Ω : ExtendingStructure lam (RotaBaxterLieOn.Space.op ⟨L_g, P_g, hP_g⟩) V) :
    h2CohomEquivExtdPrime hP_g hGV (H2CohomRBLie.mk Ω) =
      Quotient.mk _ (spaceExtToSubExt hP_g (extensionOfIsCompl
        (RotaBaxterLieOn.Space.isRotaBaxterLieOperator ⟨L_g, P_g, hP_g⟩)
        (spaceIncl_injective hP_g) ((range_spaceIncl hP_g).symm ▸ hGV) Ω)) := by rfl

/-- Evaluation of `(h2CohomEquivExtdPrime hP_g hGV).symm` on a class in `ExtdPrime`. -/
@[simp, grind =] theorem h2CohomEquivExtdPrime_symm_mk {V : Submodule k E} (hGV : IsCompl g V)
    (S : SubalgebraExtension lam L_g P_g g.subtype) :
    (h2CohomEquivExtdPrime hP_g hGV).symm (Quotient.mk _ S) =
      H2CohomRBLie.mk (extendingStructureOfIsCompl
        (RotaBaxterLieOn.Space.isRotaBaxterLieOperator ⟨L_g, P_g, hP_g⟩)
        (spaceIncl_injective hP_g) ((range_spaceIncl hP_g).symm ▸ hGV)
        (subExtToSpaceExt hP_g S)) := by rfl

/-- Compatibility square between `h2CohomToH2RBLie`, `h2CohomEquivExtdPrime`, `extdPrimeToExtd`,
and `h2RBLieEquivExtdSubmodule`. -/
theorem h2RBLieEquivExtdSubmodule_h2CohomToH2RBLie {V : Submodule k E} (hGV : IsCompl g V)
    (q : H2CohomRBLie lam (RotaBaxterLieOn.Space.op ⟨L_g, P_g, hP_g⟩) V) :
    h2RBLieEquivExtdSubmodule hP_g hGV (h2CohomToH2RBLie lam _ V q) =
      extdPrimeToExtd lam L_g P_g hGV (h2CohomEquivExtdPrime hP_g hGV q) :=
  Quotient.inductionOn q fun _ ↦ rfl

end SubmoduleClassification

/-! ### 5. Separation Witness on `TauCeti.LieAlgebra.AffineLine ℚ` -/

section SeparationWitness

open TauCeti.LieAlgebra

/-- Scaling automorphism `x ↦ (2 : ℚ) • x` on `affineLineDilationSubmodule`. -/
def affineLineScaledEquiv : affineLineDilationSubmodule ≃ₗ[ℚ] affineLineDilationSubmodule where
  toFun x := (2 : ℚ) • x
  invFun x := (1 / 2 : ℚ) • x
  left_inv x := by dsimp only; rw [smul_smul]; norm_num
  right_inv x := by dsimp only; rw [smul_smul]; norm_num
  map_add' x y := smul_add (2 : ℚ) x y
  map_smul' c x := by rw [smul_comm, RingHom.id_apply]

/-- Underlying function of `affineLineScaledEquiv`. -/
theorem affineLineScaledEquiv_def :
    ⇑affineLineScaledEquiv = fun x : affineLineDilationSubmodule ↦ (2 : ℚ) • x := by rfl

/-- Pointwise evaluation of `affineLineScaledEquiv`. -/
@[simp, grind =] theorem affineLineScaledEquiv_apply (x : affineLineDilationSubmodule) :
    affineLineScaledEquiv x = (2 : ℚ) • x := by rfl

/-- Pointwise evaluation of `affineLineScaledEquiv.symm`. -/
@[simp, grind =] theorem affineLineScaledEquiv_symm_apply (x : affineLineDilationSubmodule) :
    affineLineScaledEquiv.symm x = (1 / 2 : ℚ) • x := by rfl

/-- Weight-`(-1)` extending structure obtained from `affineLineExtendingStructure` via
`r = 0` and `affineLineScaledEquiv`. -/
noncomputable def affineLineScaledExtendingStructure :
    ExtendingStructure (-1 : ℚ)
      (affineLineTranslationSubalgebra.rotaBaxterOp (AffineLine.projOp ℚ)
        affineLineTranslationSubalgebra_isRotaBaxterClosed)
      affineLineDilationSubmodule :=
  ⟨transformExtendingMaps
      (affineLineTranslationSubalgebra.rotaBaxterOp (AffineLine.projOp ℚ)
        affineLineTranslationSubalgebra_isRotaBaxterClosed)
      affineLineExtendingStructure.1 0 affineLineScaledEquiv,
    isExtendingStructure_transformExtendingMaps
      (LieSubalgebra.isRotaBaxterLieOperator_rotaBaxterOp
        (AffineLine.isRotaBaxterLieOperator_projOp ℚ)
        affineLineTranslationSubalgebra affineLineTranslationSubalgebra_isRotaBaxterClosed)
      affineLineExtendingStructure.2 0 affineLineScaledEquiv⟩

/-- Underlying extending datum of `affineLineScaledExtendingStructure`. -/
@[simp, grind =] theorem affineLineScaledExtendingStructure_val :
    affineLineScaledExtendingStructure.1 =
      transformExtendingMaps
        (affineLineTranslationSubalgebra.rotaBaxterOp (AffineLine.projOp ℚ)
          affineLineTranslationSubalgebra_isRotaBaxterClosed)
        affineLineExtendingStructure.1 0 affineLineScaledEquiv := by rfl

/-- `affineLineScaledExtendingStructure` is equivalent (`≡`) to `affineLineExtendingStructure`. -/
theorem affineLineScaledExtendingStructure_equiv :
    ExtendingStructureEquiv (-1 : ℚ)
      (affineLineTranslationSubalgebra.rotaBaxterOp (AffineLine.projOp ℚ)
        affineLineTranslationSubalgebra_isRotaBaxterClosed)
      affineLineExtendingStructure affineLineScaledExtendingStructure :=
  ⟨0, affineLineScaledEquiv, rfl⟩

/-- `affineLineScaledExtendingStructure` is NOT cohomologous (`≈`) to
`affineLineExtendingStructure`. -/
theorem affineLineScaledExtendingStructure_not_cohomologous :
    ¬ ExtendingStructureCohomologous (-1 : ℚ)
      (affineLineTranslationSubalgebra.rotaBaxterOp (AffineLine.projOp ℚ)
        affineLineTranslationSubalgebra_isRotaBaxterClosed)
      affineLineExtendingStructure affineLineScaledExtendingStructure := by
  intro ⟨r, hr⟩
  have ht_mem : AffineLine.translation ℚ ∈ affineLineTranslationSubalgebra := by
    change AffineLine.translation ℚ ∈ AffineLine.translationIdeal ℚ
    rw [AffineLine.mem_translationIdeal, AffineLine.fst_translation]
  let a : affineLineTranslationSubalgebra := ⟨AffineLine.translation ℚ, ht_mem⟩
  let x : affineLineDilationSubmodule := ⟨AffineLine.dilation ℚ, Submodule.subset_span rfl⟩
  have htrir := LinearMap.congr_fun (LinearMap.congr_fun (congrArg ExtendingMaps.trir hr) x) a
  have htril_zero : affineLineExtendingStructure.1.tril x a = 0 := by
    change complProj affineLineIsCompl (⁅AffineLine.dilation ℚ, AffineLine.translation ℚ⁆) = 0
    rw [AffineLine.lie_dilation_translation]
    exact complProj_apply_left affineLineIsCompl
      ⟨AffineLine.translation ℚ, LinearMap.mem_range.mpr ⟨a, rfl⟩⟩
  have htrir_val : affineLineExtendingStructure.1.trir x a = a := by
    change injComplRetract (fun _ _ h ↦ Subtype.ext h) affineLineIsCompl
      (⁅AffineLine.dilation ℚ, AffineLine.translation ℚ⁆) = a
    rw [AffineLine.lie_dilation_translation]
    exact injComplRetract_apply_left (fun _ _ h ↦ Subtype.ext h) affineLineIsCompl a
  have hlie_zero : ⁅r x, a⁆ = 0 := by
    apply Subtype.ext
    have hr_mem : (r x : AffineLine ℚ) ∈ AffineLine.translationIdeal ℚ := (r x).2
    rw [AffineLine.mem_translationIdeal] at hr_mem
    ext <;> simp [a, hr_mem]
  simp only [affineLineScaledExtendingStructure_val, transformExtendingMaps_trir,
    cohomTransformExtendingMaps_trir, LinearMap.zero_apply, add_zero, zero_add,
    affineLineScaledEquiv_symm_apply, map_smul, LinearMap.smul_apply, smul_zero,
    htril_zero, map_zero, htrir_val, hlie_zero, sub_zero] at htrir
  have h2 := congrArg (fun z : affineLineTranslationSubalgebra ↦ (z : AffineLine ℚ).2) htrir
  simp [a] at h2

/-- The canonical surjection `h2CohomToH2RBLie` is not injective on
`affineLineTranslationSubalgebra` and `affineLineDilationSubmodule`. -/
theorem affineLine_h2CohomToH2RBLie_not_injective :
    ¬ Function.Injective (h2CohomToH2RBLie (-1 : ℚ)
      (affineLineTranslationSubalgebra.rotaBaxterOp (AffineLine.projOp ℚ)
        affineLineTranslationSubalgebra_isRotaBaxterClosed)
      affineLineDilationSubmodule) := by
  intro hinj
  let P_g := affineLineTranslationSubalgebra.rotaBaxterOp (AffineLine.projOp ℚ)
    affineLineTranslationSubalgebra_isRotaBaxterClosed
  have h_eq : h2CohomToH2RBLie (-1 : ℚ) P_g affineLineDilationSubmodule
        (H2CohomRBLie.mk affineLineExtendingStructure) =
      h2CohomToH2RBLie (-1 : ℚ) P_g affineLineDilationSubmodule
        (H2CohomRBLie.mk affineLineScaledExtendingStructure) :=
    H2RBLie.sound affineLineScaledExtendingStructure_equiv
  exact affineLineScaledExtendingStructure_not_cohomologous (H2CohomRBLie.exact (hinj h_eq))

end SeparationWitness

end Papers.arxiv_2306_15874
