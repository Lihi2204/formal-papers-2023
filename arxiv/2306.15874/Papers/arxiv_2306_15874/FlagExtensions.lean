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
public import PaperLib.LinearAlgebra.Dimension.CorankOne

/-!
# Flag Extending Structures and Extended Derivations of Rota–Baxter Lie Algebras

Formalization of Section 4 (*Flag extending structures*, `main.tex`,
lines 729–803) of Xiao-song Peng and Yi Zhang, *"Extending structures of Rota-Baxter Lie algebras"*
(`arXiv:2306.15874v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence (`main.tex`, lines 729–803)

* Flags (`741–749`): `HasCodimOneIn`, `hasCodimOneIn_iff_isCorankOne_inclusion`,
  `IsFlagExtendingStructure`, `isFlagExtendingStructure_of_hasCodimOneIn`,
  `isFlagExtendingStructure_trans`, `isFlagExtendingStructure_unifiedProduct_of_basis`.
* Derivations & Prop (`753–787`): `IsTwistedDerivation`, `IsExtendedDerivation`,
  `ExtendedDerivation`, `extendingMapsOfExtendedDerivation`,
  `isExtendingStructure_of_isExtendedDerivation_iff`, `extendingStructureEquivExtendedDerivation`,
  `extendingStructureEquivExtendedDerivationOfFinrankOne`, `FlagOneStepUnifiedProduct`.
* Classification (`789–803`): `ExtendedDerivationEquiv`, `equivalence_extendedDerivationEquiv`,
  `ExDerQuotient`, `extendingStructureEquiv_of_basis_iff_extendedDerivationEquiv`,
  `exists_stabilizing_iso_flagOneStepUnifiedProduct_iff`, `h2RBLieEquivExDerQuotient`,
  `extdEquivH2RBLie`, `extdEquivExDerQuotient`, `extdEquivExDerQuotientOfFinrankOne`,
  `extdEquivExDerQuotientOfHasCodimOneIn`, `extdEquivExDerQuotientOfIsCorankOne`.
* Witnesses (`AffineLine ℚ`): `affineLineWitnessExDer`,
  `affineLineWitness_threeDim_flag_extension`, `affineLine_isFlagExtendingStructure`.
-/

public section

namespace Papers.arxiv_2306_15874

/-! ### 1. Codimension-One Submodules and Flag Extending Structures -/

section FlagExtendingStructures

section CodimOne
variable {k E : Type*} [Ring k] [AddCommGroup E] [Module k E]

/-- `A` has codimension $1$ inside `B`, i.e. $A \le B$ and $\dim_k(B / A) = 1$. -/
def HasCodimOneIn (A B : Submodule k E) : Prop :=
  A ≤ B ∧ Module.finrank k (B ⧸ A.comap B.subtype) = 1
/-- Definitional unfolding of `HasCodimOneIn`. -/
theorem hasCodimOneIn_def (A B : Submodule k E) :
    HasCodimOneIn A B = (A ≤ B ∧ Module.finrank k (B ⧸ A.comap B.subtype) = 1) := by rfl
/-- Componentwise characterization of `HasCodimOneIn`. -/
@[simp, grind =] theorem hasCodimOneIn_iff (A B : Submodule k E) :
    HasCodimOneIn A B ↔ A ≤ B ∧ Module.finrank k (B ⧸ A.comap B.subtype) = 1 := Iff.rfl

/-- `HasCodimOneIn A ⊤` holds if and only if $\dim_k(E / A) = 1$. -/
theorem hasCodimOneIn_top_iff (A : Submodule k E) :
    HasCodimOneIn A (⊤ : Submodule k E) ↔ Module.finrank k (E ⧸ A) = 1 := by
  have hmap : (A.comap (⊤ : Submodule k E).subtype).map
      (Submodule.topEquiv : (⊤ : Submodule k E) ≃ₗ[k] E).toLinearMap = A := by ext x; simp
  rw [hasCodimOneIn_iff, (Submodule.Quotient.equiv _ A Submodule.topEquiv hmap).finrank_eq]
  exact and_iff_right le_top

/-- An injective $k$-linear map preserves `HasCodimOneIn` on submodule images. -/
theorem hasCodimOneIn_map_of_injective {E' : Type*} [AddCommGroup E'] [Module k E']
    {f : E →ₗ[k] E'} (hf : Function.Injective f) {A B : Submodule k E}
    (hAB : HasCodimOneIn A B) : HasCodimOneIn (A.map f) (B.map f) := by
  refine ⟨Submodule.map_mono hAB.1, ?_⟩
  let e : B ≃ₗ[k] B.map f := Submodule.equivMapOfInjective f hf B
  have hmap : (A.comap B.subtype).map e.toLinearMap = (A.map f).comap (B.map f).subtype := by
    ext ⟨y, hy⟩; simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe]
    exact ⟨fun ⟨_, h, e'⟩ ↦ ⟨_, h, congrArg Subtype.val e'⟩,
      fun ⟨x, hx, e'⟩ ↦ ⟨⟨x, hAB.1 hx⟩, hx, Subtype.ext e'⟩⟩
  rw [← (Submodule.Quotient.equiv _ _ e hmap).finrank_eq]; exact hAB.2

/-- A linear equivalence preserves and reflects `HasCodimOneIn`. -/
@[grind =] theorem hasCodimOneIn_map_equiv_iff {E' : Type*} [AddCommGroup E'] [Module k E']
    (e : E ≃ₗ[k] E') (A B : Submodule k E) :
    HasCodimOneIn (A.map e.toLinearMap) (B.map e.toLinearMap) ↔ HasCodimOneIn A B := by
  refine ⟨fun h ↦ ?_, hasCodimOneIn_map_of_injective e.injective⟩
  have hmap (C : Submodule k E) : (C.map e.toLinearMap).map e.symm.toLinearMap = C := by ext x; simp
  simpa only [hmap] using hasCodimOneIn_map_of_injective e.symm.injective h

end CodimOne

section CodimOneDivisionRing
variable {k : Type*} [DivisionRing k]

/-- Universe-polymorphic corank-one predicate for a linear map `i : g →ₗ[k] E` over a division
ring `k`: `Module.finrank k (E ⧸ LinearMap.range i) = 1`. -/
@[expose]
def IsCorankOne {g E : Type*} [AddCommGroup g] [Module k g] [AddCommGroup E] [Module k E]
    (i : g →ₗ[k] E) : Prop :=
  Module.finrank k (E ⧸ LinearMap.range i) = 1

private lemma isCorankOne_iff {g E : Type*} [AddCommGroup g] [Module k g]
    [AddCommGroup E] [Module k E] (i : g →ₗ[k] E) :
    IsCorankOne i ↔ Module.finrank k (E ⧸ LinearMap.range i) = 1 := Iff.rfl

private lemma isCorankOne_equiv_comp_iff {g E E' : Type*} [AddCommGroup g] [Module k g]
    [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E']
    (e : E ≃ₗ[k] E') (i : g →ₗ[k] E) :
    IsCorankOne (e.toLinearMap.comp i) ↔ IsCorankOne i := by
  have hmap : (LinearMap.range i).map e.toLinearMap =
      LinearMap.range (e.toLinearMap.comp i) :=
    (LinearMap.range_comp i e.toLinearMap).symm
  have heq := (Submodule.Quotient.equiv (LinearMap.range i)
    (LinearMap.range (e.toLinearMap.comp i)) e hmap).finrank_eq
  simp only [isCorankOne_iff]
  rw [← heq]

variable {E : Type*} [AddCommGroup E] [Module k E]

/-- Over a division ring `k` (without `[FiniteDimensional]`), `HasCodimOneIn A B` for `A ≤ B`
coincides with `IsCorankOne (Submodule.inclusion hAB)`. -/
theorem hasCodimOneIn_iff_isCorankOne_inclusion {A B : Submodule k E} (hAB : A ≤ B) :
    HasCodimOneIn A B ↔ IsCorankOne (Submodule.inclusion hAB) := by
  have hrange : LinearMap.range (Submodule.inclusion hAB) = A.comap B.subtype := by
    ext ⟨x, hx⟩; simp only [LinearMap.mem_range, Submodule.inclusion_apply, Subtype.ext_iff,
      Submodule.mem_comap, Submodule.coe_subtype]
    exact ⟨fun ⟨⟨_, hy⟩, hyx⟩ ↦ hyx ▸ hy, fun hxA ↦ ⟨⟨x, hxA⟩, rfl⟩⟩
  rw [hasCodimOneIn_iff, isCorankOne_iff, hrange]; exact and_iff_right hAB

/-- Over a division ring `k`, `HasCodimOneIn A ⊤` holds iff `A.subtype` has corank one. -/
theorem hasCodimOneIn_top_iff_isCorankOne_subtype (A : Submodule k E) :
    HasCodimOneIn A (⊤ : Submodule k E) ↔ IsCorankOne A.subtype := by
  have hsub : A.subtype = (Submodule.topEquiv : (⊤ : Submodule k E) ≃ₗ[k] E).toLinearMap.comp
      (Submodule.inclusion (le_top : A ≤ ⊤)) := by ext x; rfl
  rw [hsub, isCorankOne_equiv_comp_iff, ← hasCodimOneIn_iff_isCorankOne_inclusion]

/-- Over a division ring `k`, `HasCodimOneIn (LinearMap.range i) ⊤` iff `IsCorankOne i`. -/
theorem hasCodimOneIn_range_top_iff_isCorankOne {g : Type*} [AddCommGroup g] [Module k g]
    (i : g →ₗ[k] E) : HasCodimOneIn (LinearMap.range i) (⊤ : Submodule k E) ↔ IsCorankOne i := by
  rw [hasCodimOneIn_top_iff, isCorankOne_iff]

end CodimOneDivisionRing

section FlagDefAndComposition
variable {k E : Type*} [CommRing k] [LieRing E] [LieAlgebra k E]

/-- `(E, P_E)` is a *flag extending structure* of a Rota–Baxter closed Lie subalgebra `K`
(`main.tex:741–747`) if there is a chain `K = F 0 ⊆ ⋯ ⊆ F m = ⊤` of codimension-1 steps. -/
def IsFlagExtendingStructure (P_E : E →ₗ[k] E) (K : LieSubalgebra k E)
    (_hK : K.IsRotaBaxterClosed P_E) : Prop :=
  ∃ (m : ℕ) (F : Fin (m + 1) → LieSubalgebra k E), F 0 = K ∧ F (Fin.last m) = ⊤ ∧
    (∀ i, (F i).IsRotaBaxterClosed P_E) ∧
    (∀ i : Fin m, HasCodimOneIn (F i.castSucc).toSubmodule (F i.succ).toSubmodule)
/-- Definitional unfolding of `IsFlagExtendingStructure`. -/
theorem isFlagExtendingStructure_def (P_E : E →ₗ[k] E) (K : LieSubalgebra k E)
    (hK : K.IsRotaBaxterClosed P_E) : IsFlagExtendingStructure P_E K hK =
      (∃ (m : ℕ) (F : Fin (m + 1) → LieSubalgebra k E), F 0 = K ∧ F (Fin.last m) = ⊤ ∧
        (∀ i, (F i).IsRotaBaxterClosed P_E) ∧
        (∀ i : Fin m, HasCodimOneIn (F i.castSucc).toSubmodule (F i.succ).toSubmodule)) := by rfl
/-- Characterization of `IsFlagExtendingStructure`. -/
@[simp, grind =] theorem isFlagExtendingStructure_iff (P_E : E →ₗ[k] E)
    (K : LieSubalgebra k E) (hK : K.IsRotaBaxterClosed P_E) : IsFlagExtendingStructure P_E K hK ↔
      ∃ (m : ℕ) (F : Fin (m + 1) → LieSubalgebra k E), F 0 = K ∧ F (Fin.last m) = ⊤ ∧
        (∀ i, (F i).IsRotaBaxterClosed P_E) ∧
        (∀ i : Fin m, HasCodimOneIn (F i.castSucc).toSubmodule (F i.succ).toSubmodule) := Iff.rfl

/-- Every Rota–Baxter Lie algebra is trivially a $0$-step flag extending structure of `⊤`. -/
theorem isFlagExtendingStructure_top (P_E : E →ₗ[k] E) :
    IsFlagExtendingStructure P_E (⊤ : LieSubalgebra k E) (fun _ _ ↦ trivial) :=
  ⟨0, fun _ ↦ ⊤, rfl, rfl, fun _ _ _ ↦ trivial, Fin.elim0⟩

/-- One-step codimension-1 flag extension lemma (`main.tex:749`). -/
theorem isFlagExtendingStructure_of_hasCodimOneIn {P_E : E →ₗ[k] E} {K : LieSubalgebra k E}
    (hK : K.IsRotaBaxterClosed P_E) (hcodim : HasCodimOneIn K.toSubmodule (⊤ : Submodule k E)) :
    IsFlagExtendingStructure P_E K hK :=
  ⟨1, ![K, ⊤], rfl, rfl, fun i ↦ by fin_cases i; exacts [hK, fun _ _ ↦ trivial],
    fun i ↦ by fin_cases i; exact hcodim⟩

/-- Prepending a codimension-1 step `K₁ ⊂ K₂` to a flag extending structure from `K₂` to `E`. -/
theorem isFlagExtendingStructure_of_hasCodimOneIn_step {P_E : E →ₗ[k] E}
    {K₁ K₂ : LieSubalgebra k E} (hK₁ : K₁.IsRotaBaxterClosed P_E)
    (hK₂ : K₂.IsRotaBaxterClosed P_E) (h12 : HasCodimOneIn K₁.toSubmodule K₂.toSubmodule)
    (hflag : IsFlagExtendingStructure P_E K₂ hK₂) : IsFlagExtendingStructure P_E K₁ hK₁ := by
  obtain ⟨m, F, hF0, hFlast, hFrb, hFcod⟩ := hflag
  refine ⟨m + 1, Fin.cases K₁ F, rfl, by simpa [← Fin.succ_last] using hFlast,
    Fin.cases hK₁ hFrb, fun i ↦ Fin.cases ?_ hFcod i⟩
  simpa only [Fin.castSucc_zero, Fin.cases_zero, Fin.cases_succ, hF0] using h12

private lemma isFlagExtendingStructure_of_chain_to {P_E : E →ₗ[k] E}
    {K₂ : LieSubalgebra k E} (hK₂ : K₂.IsRotaBaxterClosed P_E)
    (hflag : IsFlagExtendingStructure P_E K₂ hK₂) :
    ∀ (m : ℕ) (L : LieSubalgebra k E) (hL : L.IsRotaBaxterClosed P_E)
      (F : Fin (m + 1) → LieSubalgebra k E), F 0 = L → F (Fin.last m) = K₂ →
      (∀ i, (F i).IsRotaBaxterClosed P_E) →
      (∀ i : Fin m, HasCodimOneIn (F i.castSucc).toSubmodule (F i.succ).toSubmodule) →
      IsFlagExtendingStructure P_E L hL
  | 0, _, _, _, h0, hlast, _, _ => (h0.symm.trans hlast) ▸ hflag
  | m + 1, _, hL, F, h0, hlast, hrb, hcod =>
    isFlagExtendingStructure_of_hasCodimOneIn_step hL (hrb (Fin.succ 0)) (h0 ▸ hcod 0) <|
      isFlagExtendingStructure_of_chain_to hK₂ hflag m (F (Fin.succ 0)) (hrb (Fin.succ 0))
        (fun i ↦ F i.succ) rfl (by simpa [Fin.succ_last] using hlast)
        (fun i ↦ hrb i.succ) (fun i ↦ hcod i.succ)

/-- Recursive composition of flag extending structures (`main.tex:749`). -/
theorem isFlagExtendingStructure_trans {P_E : E →ₗ[k] E} {K₁ K₂ : LieSubalgebra k E}
    (h12 : K₁ ≤ K₂) (hK₁ : K₁.IsRotaBaxterClosed P_E) (hK₂ : K₂.IsRotaBaxterClosed P_E)
    (h1 : IsFlagExtendingStructure (K₂.rotaBaxterOp P_E hK₂) (K₁.comap K₂.incl)
      (fun _ hx ↦ hK₁ hx))
    (h2 : IsFlagExtendingStructure P_E K₂ hK₂) : IsFlagExtendingStructure P_E K₁ hK₁ := by
  obtain ⟨m, F, hF0, hFlast, hFrb, hFcod⟩ := h1
  refine isFlagExtendingStructure_of_chain_to hK₂ h2 m K₁ hK₁ (fun i ↦ (F i).map K₂.incl)
    ?_ ?_ (fun i x hx ↦ ?_)
    (fun i ↦ hasCodimOneIn_map_of_injective Subtype.val_injective (hFcod i))
  · rw [hF0]; ext x; simp only [LieSubalgebra.mem_map, LieSubalgebra.mem_comap]
    exact ⟨fun ⟨_, hy, e'⟩ ↦ e' ▸ hy, fun hx ↦ ⟨⟨x, h12 hx⟩, hx, rfl⟩⟩
  · rw [hFlast]; ext x; simp only [LieSubalgebra.mem_map, LieSubalgebra.mem_top, true_and]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  · obtain ⟨y, hy, rfl⟩ := (LieSubalgebra.mem_map _ _ _).1 hx
    exact (LieSubalgebra.mem_map _ _ _).2 ⟨K₂.rotaBaxterOp P_E hK₂ y, hFrb i hy, rfl⟩

/-- Transfer of `IsFlagExtendingStructure` along a Rota–Baxter Lie algebra equivalence. -/
theorem isFlagExtendingStructure_map_equiv {E' : Type*} [LieRing E'] [LieAlgebra k E']
    {P_E : E →ₗ[k] E} {P_E' : E' →ₗ[k] E'} (φ : LieAlgebra.RotaBaxterLieEquiv P_E P_E')
    {K : LieSubalgebra k E} {hK : K.IsRotaBaxterClosed P_E}
    (hK' : (K.map (φ : E →ₗ⁅k⁆ E')).IsRotaBaxterClosed P_E')
    (hflag : IsFlagExtendingStructure P_E K hK) :
    IsFlagExtendingStructure P_E' (K.map (φ : E →ₗ⁅k⁆ E')) hK' := by
  obtain ⟨m, F, hF0, hFlast, hFrb, hFcod⟩ := hflag
  refine ⟨m, fun i ↦ (F i).map (φ : E →ₗ⁅k⁆ E'), by dsimp; rw [hF0], ?_, fun i x hx ↦ ?_,
    fun i ↦ hasCodimOneIn_map_of_injective φ.injective (hFcod i)⟩
  · dsimp; rw [hFlast]; ext y
    exact ⟨fun _ ↦ trivial, fun _ ↦ (LieSubalgebra.mem_map _ _ _).2 ⟨φ.symm y, trivial, by simp⟩⟩
  · obtain ⟨y, hy, rfl⟩ := (LieSubalgebra.mem_map _ _ _).1 hx
    exact (LieSubalgebra.mem_map _ _ _).2 ⟨P_E y, hFrb i hy, φ.map_rb y⟩

end FlagDefAndComposition

section OneDimUnifiedProductFlag
variable {k : Type*} [CommRing k] {g V : Type*}
  [LieRing g] [LieAlgebra k g] [AddCommGroup V] [Module k V] {lam : k} {P_g : g →ₗ[k] g}

/-- The quotient of `UnifiedProduct Ω` by `(inlRotaBaxterHom Ω).range` is equivalent to `V`. -/
noncomputable def unifiedProductQuotRangeEquiv (Ω : ExtendingStructure lam P_g V) :
    (UnifiedProduct Ω ⧸ (inlRotaBaxterHom Ω).range.toSubmodule) ≃ₗ[k] V where
  toLinearMap := (inlRotaBaxterHom Ω).range.toSubmodule.liftQ (sndLinearMap Ω)
    (by rintro _ ⟨a, rfl⟩; rfl)
  invFun y := Submodule.Quotient.mk ⟨0, y⟩
  left_inv q := Submodule.Quotient.induction_on _ q fun u ↦ (Submodule.Quotient.eq _).mpr <| by
    simp only [LieSubalgebra.mem_toSubmodule, LieAlgebra.RotaBaxterLieHom.mem_range]
    exact ⟨-u.fst, UnifiedProduct.ext (by simp) (by simp [sndLinearMap_apply])⟩
  right_inv _ := rfl
/-- Definitional unfolding of `unifiedProductQuotRangeEquiv`. -/
theorem unifiedProductQuotRangeEquiv_def (Ω : ExtendingStructure lam P_g V) :
    ⇑(unifiedProductQuotRangeEquiv Ω) = (inlRotaBaxterHom Ω).range.toSubmodule.liftQ
      (sndLinearMap Ω) (by rintro _ ⟨a, rfl⟩; rfl) := by rfl
/-- Evaluation of `unifiedProductQuotRangeEquiv Ω` on a quotient class. -/
@[simp, grind =] theorem unifiedProductQuotRangeEquiv_mk (Ω : ExtendingStructure lam P_g V)
    (u : UnifiedProduct Ω) : unifiedProductQuotRangeEquiv Ω (Submodule.Quotient.mk u) = u.snd :=
  by rfl

/-- If $\dim_k V = 1$, `(inlRotaBaxterHom Ω).range` has codimension $1$ in `UnifiedProduct Ω`. -/
theorem hasCodimOneIn_range_inlRotaBaxterHom_of_finrank (Ω : ExtendingStructure lam P_g V)
    (hV : Module.finrank k V = 1) :
    HasCodimOneIn (inlRotaBaxterHom Ω).range.toSubmodule (⊤ : Submodule k (UnifiedProduct Ω)) := by
  rw [hasCodimOneIn_top_iff, (unifiedProductQuotRangeEquiv Ω).finrank_eq]; exact hV

/-- If $\dim_k V = 1$, `(UnifiedProduct Ω, unifiedOp Ω)` is a 1-step flag extending structure. -/
theorem isFlagExtendingStructure_unifiedProduct_of_finrank (Ω : ExtendingStructure lam P_g V)
    (hV : Module.finrank k V = 1) :
    IsFlagExtendingStructure (unifiedOp Ω) (inlRotaBaxterHom Ω).range
      (inlRotaBaxterHom Ω).range_isRotaBaxterClosed :=
  isFlagExtendingStructure_of_hasCodimOneIn (inlRotaBaxterHom Ω).range_isRotaBaxterClosed
    (hasCodimOneIn_range_inlRotaBaxterHom_of_finrank Ω hV)

/-- Over `[StrongRankCondition k]`, a singleton basis `b : Module.Basis Unit k V` gives a 1-step
flag extending structure. -/
theorem isFlagExtendingStructure_unifiedProduct_of_basis [StrongRankCondition k]
    (b : Module.Basis Unit k V) (Ω : ExtendingStructure lam P_g V) :
    IsFlagExtendingStructure (unifiedOp Ω) (inlRotaBaxterHom Ω).range
      (inlRotaBaxterHom Ω).range_isRotaBaxterClosed :=
  isFlagExtendingStructure_unifiedProduct_of_finrank Ω (by simp [Module.finrank_eq_card_basis b])

end OneDimUnifiedProductFlag
end FlagExtendingStructures

/-! ### 2. Twisted Derivations and Extended Derivations -/

section ExtendedDerivations
variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- *Twisted derivation* of $\mathfrak{g}$ (`main.tex:753–759`, Equations (5)–(6)). -/
def IsTwistedDerivation (eps : g →ₗ[k] k) (D : g →ₗ[k] g) : Prop :=
  (∀ a b : g, eps ⁅a, b⁆ = 0) ∧
  (∀ a b : g, D ⁅a, b⁆ = ⁅D a, b⁆ + ⁅a, D b⁆ + eps a • D b - eps b • D a)
/-- Definitional unfolding of `IsTwistedDerivation`. -/
theorem isTwistedDerivation_def (eps : g →ₗ[k] k) (D : g →ₗ[k] g) :
    IsTwistedDerivation eps D = ((∀ a b : g, eps ⁅a, b⁆ = 0) ∧
      (∀ a b : g, D ⁅a, b⁆ = ⁅D a, b⁆ + ⁅a, D b⁆ + eps a • D b - eps b • D a)) := by rfl
/-- Componentwise characterization of `IsTwistedDerivation`. -/
@[simp, grind =] theorem isTwistedDerivation_iff (eps : g →ₗ[k] k) (D : g →ₗ[k] g) :
    IsTwistedDerivation eps D ↔ (∀ a b : g, eps ⁅a, b⁆ = 0) ∧
      (∀ a b : g, D ⁅a, b⁆ = ⁅D a, b⁆ + ⁅a, D b⁆ + eps a • D b - eps b • D a) := Iff.rfl

/-- Compatibility predicate for an *extended derivation* $(\varepsilon, D, g_0, k_0)$ of
$(\mathfrak{g}, P_{\mathfrak{g}})$ at weight $\lambda$ (`main.tex:761–770`). -/
def IsExtendedDerivation (lam : k) (P_g : g →ₗ[k] g) (eps : g →ₗ[k] k)
    (D : g →ₗ[k] g) (g₀ : g) (k₀ : k) : Prop :=
  IsTwistedDerivation eps D ∧
  (∀ a : g, ⁅P_g a, g₀⁆ - k₀ • D (P_g a) + P_g (D (P_g a)) + eps (P_g a) • g₀ -
    P_g ⁅a, g₀⁆ + P_g (k₀ • D a) + k₀ • eps a • g₀ + lam • P_g (D a) + lam • eps a • g₀ = 0) ∧
  (∀ a : g, k₀ ^ 2 * eps a + lam * k₀ * eps a = 0)
/-- Definitional unfolding of `IsExtendedDerivation`. -/
theorem isExtendedDerivation_def (lam : k) (P_g : g →ₗ[k] g) (eps : g →ₗ[k] k)
    (D : g →ₗ[k] g) (g₀ : g) (k₀ : k) : IsExtendedDerivation lam P_g eps D g₀ k₀ =
      (IsTwistedDerivation eps D ∧
        (∀ a : g, ⁅P_g a, g₀⁆ - k₀ • D (P_g a) + P_g (D (P_g a)) + eps (P_g a) • g₀ -
          P_g ⁅a, g₀⁆ + P_g (k₀ • D a) + k₀ • eps a • g₀ + lam • P_g (D a) +
          lam • eps a • g₀ = 0) ∧ (∀ a : g, k₀ ^ 2 * eps a + lam * k₀ * eps a = 0)) := by rfl
/-- Componentwise characterization of `IsExtendedDerivation`. -/
@[simp, grind =] theorem isExtendedDerivation_iff (lam : k) (P_g : g →ₗ[k] g)
    (eps : g →ₗ[k] k) (D : g →ₗ[k] g) (g₀ : g) (k₀ : k) :
    IsExtendedDerivation lam P_g eps D g₀ k₀ ↔ IsTwistedDerivation eps D ∧
      (∀ a : g, ⁅P_g a, g₀⁆ - k₀ • D (P_g a) + P_g (D (P_g a)) + eps (P_g a) • g₀ -
        P_g ⁅a, g₀⁆ + P_g (k₀ • D a) + k₀ • eps a • g₀ + lam • P_g (D a) +
        lam • eps a • g₀ = 0) ∧ (∀ a : g, k₀ ^ 2 * eps a + lam * k₀ * eps a = 0) := Iff.rfl

/-- An *extended derivation* $(\varepsilon, D, g_0, k_0) \in \mathrm{ExDer}(\mathfrak{g},
P_{\mathfrak{g}})$ at weight $\lambda$ (`main.tex:761–771`). -/
@[ext] structure ExtendedDerivation (lam : k) (P_g : g →ₗ[k] g) where
  /-- Linear functional $\varepsilon : \mathfrak{g} \to_k k$. -/ eps : g →ₗ[k] k
  /-- Twisted derivation component $D : \mathfrak{g} \to_k \mathfrak{g}$. -/ D : g →ₗ[k] g
  /-- Element $g_0 \in \mathfrak{g}$ determining $P_1(x) = g_0$. -/ g₀ : g
  /-- Scalar $k_0 \in k$ determining $P_2(x) = k_0 x$. -/ k₀ : k
  /-- Proof that `(eps, D, g₀, k₀)` satisfies `(d1)–(d4)`. -/
  isExtended : IsExtendedDerivation lam P_g eps D g₀ k₀

end ExtendedDerivations

/-! ### 3. Parameterization of 1-Dimensional Extending Structures -/

section OneDimParameterization
variable {k : Type*} [CommRing k] {g V : Type*}
  [LieRing g] [LieAlgebra k g] [AddCommGroup V] [Module k V]

private lemma basis_unit_repr_smul (b : Module.Basis Unit k V) (x : V) :
    b.coord () x • b () = x := by simpa [Module.Basis.coord_apply] using b.sum_repr x

private lemma basis_unit_ext {M : Type*} [AddCommMonoid M] [Module k M]
    (b : Module.Basis Unit k V) {f₁ f₂ : V →ₗ[k] M} (h : f₁ (b ()) = f₂ (b ())) : f₁ = f₂ :=
  b.ext fun _ ↦ h

private lemma basis_unit_smul_comm (b : Module.Basis Unit k V) (c : k) (u v : V) :
    b.coord () u • (c • v) = b.coord () v • (c • u) := by
  conv_lhs => rw [← basis_unit_repr_smul b v]
  conv_rhs => rw [← basis_unit_repr_smul b u]
  simp only [smul_smul]; congr 1; ring

section MapsDef
variable (b : Module.Basis Unit k V) (eps : g →ₗ[k] k) (D : g →ₗ[k] g) (g₀ : g) (k₀ : k)

/-- Construct `ExtendingMaps k g V` on 1-dimensional `(V, b)` from `(eps, D, g₀, k₀)`. -/
noncomputable def extendingMapsOfExtendedDerivation : ExtendingMaps k g V where
  tril := { toFun := fun x ↦ eps.smulRight x
            map_add' := fun x y ↦ LinearMap.ext fun a ↦ smul_add (eps a) x y
            map_smul' := fun c x ↦ LinearMap.ext fun a ↦ smul_comm (eps a) c x }
  trir := (b.coord ()).smulRight D; f := 0; bracketV := 0
  P1 := (b.coord ()).smulRight g₀; P2 := k₀ • LinearMap.id
/-- Definitional unfolding of `extendingMapsOfExtendedDerivation`. -/
theorem extendingMapsOfExtendedDerivation_def :
    extendingMapsOfExtendedDerivation b eps D g₀ k₀ =
      { tril := { toFun := fun x ↦ eps.smulRight x
                  map_add' := fun x y ↦ LinearMap.ext fun a ↦ smul_add (eps a) x y
                  map_smul' := fun c x ↦ LinearMap.ext fun a ↦ smul_comm (eps a) c x }
        trir := (b.coord ()).smulRight D, f := 0, bracketV := 0
        P1 := (b.coord ()).smulRight g₀, P2 := k₀ • LinearMap.id } := by rfl
/-- Evaluation of `(extendingMapsOfExtendedDerivation b eps D g₀ k₀).tril`. -/
@[simp, grind =] theorem extendingMapsOfExtendedDerivation_tril (x : V) (a : g) :
    (extendingMapsOfExtendedDerivation b eps D g₀ k₀).tril x a = eps a • x := by rfl
/-- Evaluation of `(extendingMapsOfExtendedDerivation b eps D g₀ k₀).trir`. -/
@[simp, grind =] theorem extendingMapsOfExtendedDerivation_trir (x : V) (a : g) :
    (extendingMapsOfExtendedDerivation b eps D g₀ k₀).trir x a = b.coord () x • D a := by rfl
/-- Zero cocycle `f` of `extendingMapsOfExtendedDerivation`. -/
@[simp, grind =] theorem extendingMapsOfExtendedDerivation_f :
    (extendingMapsOfExtendedDerivation b eps D g₀ k₀).f = 0 := by rfl
/-- Zero bracket `bracketV` of `extendingMapsOfExtendedDerivation`. -/
@[simp, grind =] theorem extendingMapsOfExtendedDerivation_bracketV :
    (extendingMapsOfExtendedDerivation b eps D g₀ k₀).bracketV = 0 := by rfl
/-- Evaluation of `(extendingMapsOfExtendedDerivation b eps D g₀ k₀).P1`. -/
@[simp, grind =] theorem extendingMapsOfExtendedDerivation_P1 (x : V) :
    (extendingMapsOfExtendedDerivation b eps D g₀ k₀).P1 x = b.coord () x • g₀ := by rfl
/-- Evaluation of `(extendingMapsOfExtendedDerivation b eps D g₀ k₀).P2`. -/
@[simp, grind =] theorem extendingMapsOfExtendedDerivation_P2 (x : V) :
    (extendingMapsOfExtendedDerivation b eps D g₀ k₀).P2 x = k₀ • x := by rfl

end MapsDef

private lemma extendingMaps_eq_of_isExtendingStructure {lam : k} {P_g : g →ₗ[k] g}
    (b : Module.Basis Unit k V) {Ω : ExtendingMaps k g V} (hΩ : IsExtendingStructure lam P_g Ω) :
    Ω = extendingMapsOfExtendedDerivation b ((b.coord ()).comp (Ω.tril (b ())))
      (Ω.trir (b ())) (Ω.P1 (b ())) (b.coord () (Ω.P2 (b ()))) := by
  apply ExtendingMaps.ext
  · exact basis_unit_ext b (LinearMap.ext fun a ↦ by
      simpa using (basis_unit_repr_smul b (Ω.tril (b ()) a)).symm)
  · exact basis_unit_ext b (LinearMap.ext fun _ ↦ by simp)
  · exact basis_unit_ext b (basis_unit_ext b (by simp [hΩ.cond1.1 (b ())]))
  · exact basis_unit_ext b (basis_unit_ext b (by simp [hΩ.cond1.2 (b ())]))
  · exact basis_unit_ext b (by simp)
  · exact basis_unit_ext b (by simpa using (basis_unit_repr_smul b (Ω.P2 (b ()))).symm)

/-- `extendingMapsOfExtendedDerivation` yields a Rota–Baxter Lie extending structure iff
`(eps, D, g₀, k₀)` is an extended derivation (`main.tex:773–787`). -/
theorem isExtendingStructure_of_isExtendedDerivation_iff (lam : k) (P_g : g →ₗ[k] g)
    (b : Module.Basis Unit k V) (eps : g →ₗ[k] k) (D : g →ₗ[k] g) (g₀ : g) (k₀ : k) :
    IsExtendingStructure lam P_g (extendingMapsOfExtendedDerivation b eps D g₀ k₀) ↔
      IsExtendedDerivation lam P_g eps D g₀ k₀ := by
  constructor
  · intro h; refine ⟨⟨fun a c ↦ ?_, fun a c ↦ ?_⟩, fun a ↦ ?_, fun a ↦ ?_⟩
    · simpa [Module.Basis.coord_apply, mul_comm (eps c) (eps a)] using
        congrArg (b.coord ()) (h.cond2 (b ()) a c)
    · simpa [Module.Basis.coord_apply] using h.cond3 (b ()) a c
    · simpa [Module.Basis.coord_apply] using h.cond8 a (b ())
    · have h9 := congrArg (b.coord ()) (h.cond9 a (b ()))
      simp only [extendingMapsOfExtendedDerivation_tril, extendingMapsOfExtendedDerivation_P2,
        LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_eq_same, mul_one, map_zero] at h9
      rw [show k₀ ^ 2 * eps a + lam * k₀ * eps a = -(k₀ * eps (P_g a) - eps (P_g a) * k₀ -
        k₀ * (eps a * k₀) - lam * (eps a * k₀)) by ring, h9, neg_zero]
  · rintro ⟨⟨hd1, hd2⟩, hd3, hd4⟩
    refine ⟨⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, fun x a c ↦ ?_, fun x a c ↦ ?_, fun x y a ↦ ?_,
      fun x y a ↦ ?_, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩,
      fun a y ↦ ?_, fun a y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · simp [hd1 a c, smul_smul, mul_comm (eps c) (eps a)]
    · simp [hd2 a c, smul_add, smul_sub, lie_smul, smul_lie, smul_smul, mul_comm ((b.repr x) ())]
    · simp only [extendingMapsOfExtendedDerivation_bracketV, LinearMap.zero_apply, map_zero,
        extendingMapsOfExtendedDerivation_tril, map_smul, smul_zero, add_zero,
        extendingMapsOfExtendedDerivation_trir, basis_unit_smul_comm b (eps (D a)) y x,
        zero_add, sub_self]
    · simp [Module.Basis.coord_apply, smul_smul, mul_comm ((b.repr y) ())]
    · have hy := congrArg (fun z : g ↦ b.coord () y • z) (hd3 a)
      simp only [smul_zero, smul_add, smul_sub, map_smul, smul_smul, mul_comm (b.coord () y) k₀,
        mul_comm (b.coord () y) lam, mul_comm (b.coord () y) (eps (P_g a))] at hy
      rw [show b.coord () y * (k₀ * eps a) = k₀ * eps a * b.coord () y by ring,
        show b.coord () y * (lam * eps a) = lam * (eps a * b.coord () y) by ring] at hy
      simpa [smul_lie, lie_smul, smul_smul] using hy
    · simp only [extendingMapsOfExtendedDerivation_tril, extendingMapsOfExtendedDerivation_P2,
        smul_smul, ← sub_smul]
      rw [show eps (P_g a) * k₀ - k₀ * eps (P_g a) - k₀ * (eps a * k₀) - lam * (k₀ * eps a) =
        -(k₀ ^ 2 * eps a + lam * k₀ * eps a) by ring, hd4 a, neg_zero, zero_smul]
    · simp only [extendingMapsOfExtendedDerivation_P1, extendingMapsOfExtendedDerivation_trir,
        extendingMapsOfExtendedDerivation_P2, extendingMapsOfExtendedDerivation_f,
        extendingMapsOfExtendedDerivation_bracketV, extendingMapsOfExtendedDerivation_tril,
        LinearMap.zero_apply, map_zero, add_zero, sub_zero, LinearMap.smul_apply, map_smul,
        lie_smul, smul_lie, lie_self, smul_zero, smul_smul]
      rw [show b.coord () y * (k₀ * b.coord () x) = b.coord () x * (k₀ * b.coord () y) by ring,
        mul_comm (b.coord () x) (b.coord () y),
        show b.coord () x * eps g₀ * b.coord () y = b.coord () y * eps g₀ * b.coord () x by ring]
      abel
    · simp [smul_comm (eps g₀) k₀ y, smul_comm (eps g₀) k₀ x]

section BijectionAndProduct
variable {lam : k} {P_g : g →ₗ[k] g} (b : Module.Basis Unit k V)

/-- Bundled extending structure associated to an extended derivation (`main.tex:774–779`). -/
noncomputable def extendingStructureOfExtendedDerivation (e : ExtendedDerivation lam P_g) :
    ExtendingStructure lam P_g V :=
  ⟨extendingMapsOfExtendedDerivation b e.eps e.D e.g₀ e.k₀,
    (isExtendingStructure_of_isExtendedDerivation_iff lam P_g b e.eps e.D e.g₀ e.k₀).2
      e.isExtended⟩
/-- Definitional unfolding of `extendingStructureOfExtendedDerivation`. -/
theorem extendingStructureOfExtendedDerivation_def (e : ExtendedDerivation lam P_g) :
    (extendingStructureOfExtendedDerivation b e).1 =
      extendingMapsOfExtendedDerivation b e.eps e.D e.g₀ e.k₀ := by rfl

/-- Extract an `ExtendedDerivation` from an `ExtendingStructure` over `(V, b)`. -/
noncomputable def extendedDerivationOfExtendingStructure (Ω : ExtendingStructure lam P_g V) :
    ExtendedDerivation lam P_g where
  eps := (b.coord ()).comp (Ω.1.tril (b ()))
  D := Ω.1.trir (b ()); g₀ := Ω.1.P1 (b ()); k₀ := b.coord () (Ω.1.P2 (b ()))
  isExtended := by
    rw [← isExtendingStructure_of_isExtendedDerivation_iff lam P_g b,
      ← extendingMaps_eq_of_isExtendingStructure b Ω.2]; exact Ω.2
/-- Definitional unfolding of `extendedDerivationOfExtendingStructure`. -/
theorem extendedDerivationOfExtendingStructure_def (Ω : ExtendingStructure lam P_g V) :
    (extendedDerivationOfExtendingStructure b Ω).eps = (b.coord ()).comp (Ω.1.tril (b ())) ∧
      (extendedDerivationOfExtendingStructure b Ω).D = Ω.1.trir (b ()) ∧
      (extendedDerivationOfExtendingStructure b Ω).g₀ = Ω.1.P1 (b ()) ∧
      (extendedDerivationOfExtendingStructure b Ω).k₀ = b.coord () (Ω.1.P2 (b ())) :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- Evaluation of `(extendedDerivationOfExtendingStructure b Ω).eps`. -/
@[simp, grind =] theorem extendedDerivationOfExtendingStructure_eps_apply
    (Ω : ExtendingStructure lam P_g V) (a : g) :
    (extendedDerivationOfExtendingStructure b Ω).eps a = b.coord () (Ω.1.tril (b ()) a) := by rfl
/-- Evaluation of `(extendedDerivationOfExtendingStructure b Ω).D`. -/
@[simp, grind =] theorem extendedDerivationOfExtendingStructure_D_apply
    (Ω : ExtendingStructure lam P_g V) (a : g) :
    (extendedDerivationOfExtendingStructure b Ω).D a = Ω.1.trir (b ()) a := by rfl
/-- Evaluation of `(extendedDerivationOfExtendingStructure b Ω).g₀`. -/
@[simp, grind =] theorem extendedDerivationOfExtendingStructure_g₀
    (Ω : ExtendingStructure lam P_g V) :
    (extendedDerivationOfExtendingStructure b Ω).g₀ = Ω.1.P1 (b ()) := by rfl
/-- Evaluation of `(extendedDerivationOfExtendingStructure b Ω).k₀`. -/
@[simp, grind =] theorem extendedDerivationOfExtendingStructure_k₀
    (Ω : ExtendingStructure lam P_g V) :
    (extendedDerivationOfExtendingStructure b Ω).k₀ = b.coord () (Ω.1.P2 (b ())) := by rfl

/-- Explicit bijection `ExtendingStructure lam P_g V ≃ ExtendedDerivation lam P_g` for
`b : Module.Basis Unit k V` (`main.tex:773–779`). -/
noncomputable def extendingStructureEquivExtendedDerivation :
    ExtendingStructure lam P_g V ≃ ExtendedDerivation lam P_g where
  toFun := extendedDerivationOfExtendingStructure b
  invFun := extendingStructureOfExtendedDerivation b
  left_inv Ω := Subtype.ext (extendingMaps_eq_of_isExtendingStructure b Ω.2).symm
  right_inv e := by ext a <;> simp [extendingStructureOfExtendedDerivation_def]
/-- Definitional unfolding of `extendingStructureEquivExtendedDerivation`. -/
theorem extendingStructureEquivExtendedDerivation_def :
    ⇑(extendingStructureEquivExtendedDerivation (lam := lam) (P_g := P_g) b) =
      extendedDerivationOfExtendingStructure b := by rfl
/-- Pointwise evaluation of `extendingStructureEquivExtendedDerivation`. -/
@[simp, grind =] theorem extendingStructureEquivExtendedDerivation_apply
    (Ω : ExtendingStructure lam P_g V) :
    extendingStructureEquivExtendedDerivation b Ω = extendedDerivationOfExtendingStructure b Ω :=
  by rfl
/-- Inverse evaluation of `extendingStructureEquivExtendedDerivation`. -/
@[simp, grind =] theorem extendingStructureEquivExtendedDerivation_symm_apply
    (e : ExtendedDerivation lam P_g) :
    (extendingStructureEquivExtendedDerivation b).symm e =
      extendingStructureOfExtendedDerivation b e := by rfl

/-- One-step unified product $\mathfrak{g} \natural_{(\varepsilon, D, g_0, k_0)} V$
(`main.tex:778`). -/
abbrev FlagOneStepUnifiedProduct (e : ExtendedDerivation lam P_g) : Type _ :=
  UnifiedProduct (extendingStructureOfExtendedDerivation b e)

/-- The Rota–Baxter Lie operator on `FlagOneStepUnifiedProduct b e`. -/
noncomputable def flagOneStepUnifiedOp (e : ExtendedDerivation lam P_g) :
    FlagOneStepUnifiedProduct b e →ₗ[k] FlagOneStepUnifiedProduct b e :=
  unifiedOp (extendingStructureOfExtendedDerivation b e)
/-- Definitional unfolding of `flagOneStepUnifiedOp`. -/
theorem flagOneStepUnifiedOp_def (e : ExtendedDerivation lam P_g) :
    flagOneStepUnifiedOp b e = unifiedOp (extendingStructureOfExtendedDerivation b e) := by rfl
/-- First component of `flagOneStepUnifiedOp b e u`. -/
@[simp, grind =] theorem flagOneStepUnifiedOp_fst (e : ExtendedDerivation lam P_g)
    (u : FlagOneStepUnifiedProduct b e) :
    (flagOneStepUnifiedOp b e u).fst = P_g u.fst + b.coord () u.snd • e.g₀ := by rfl
/-- Second component of `flagOneStepUnifiedOp b e u`. -/
@[simp, grind =] theorem flagOneStepUnifiedOp_snd (e : ExtendedDerivation lam P_g)
    (u : FlagOneStepUnifiedProduct b e) :
    (flagOneStepUnifiedOp b e u).snd = e.k₀ • u.snd := by rfl

/-- The canonical copy of $\mathfrak{g}$ inside `FlagOneStepUnifiedProduct b e` is closed under
`flagOneStepUnifiedOp b e`. -/
theorem flagOneStepUnifiedOp_range_isRotaBaxterClosed (e : ExtendedDerivation lam P_g) :
    (inlRotaBaxterHom (extendingStructureOfExtendedDerivation b e)).range.IsRotaBaxterClosed
      (flagOneStepUnifiedOp b e) := by
  rw [flagOneStepUnifiedOp_def]
  exact (inlRotaBaxterHom (extendingStructureOfExtendedDerivation b e)).range_isRotaBaxterClosed

/-- `flagOneStepUnifiedOp b e` is a Rota–Baxter Lie operator of weight $\lambda$. -/
theorem isRotaBaxterLieOperator_flagOneStepUnifiedOp
    (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g) (e : ExtendedDerivation lam P_g) :
    LieAlgebra.IsRotaBaxterLieOperator lam (flagOneStepUnifiedOp b e) :=
  isRotaBaxterLieOperator_unifiedOp hP_g (extendingStructureOfExtendedDerivation b e)

/-- Over `[StrongRankCondition k]`, `(FlagOneStepUnifiedProduct b e, flagOneStepUnifiedOp b e)`
is a 1-step flag extending structure of the canonical copy of $\mathfrak{g}$. -/
theorem isFlagExtendingStructure_flagOneStepUnifiedProduct [StrongRankCondition k]
    (e : ExtendedDerivation lam P_g) :
    IsFlagExtendingStructure (flagOneStepUnifiedOp b e)
      (inlRotaBaxterHom (extendingStructureOfExtendedDerivation b e)).range
      (flagOneStepUnifiedOp_range_isRotaBaxterClosed b e) := by
  obtain ⟨m, F, h0, hlast, hrb, hcod⟩ :=
    isFlagExtendingStructure_unifiedProduct_of_basis b (extendingStructureOfExtendedDerivation b e)
  exact ⟨m, F, h0, hlast, fun i ↦ flagOneStepUnifiedOp_def b e ▸ hrb i, hcod⟩

end BijectionAndProduct

section FinrankOneBijection
variable {K : Type*} [Field K] {h W : Type*} [LieRing h] [LieAlgebra K h]
  [AddCommGroup W] [Module K W]

/-- `Module.finrank K W = 1` version of `extendingStructureEquivExtendedDerivation` over `K`
(without `[FiniteDimensional]`), deriving a singleton basis via `Module.basisUnique Unit`. -/
noncomputable def extendingStructureEquivExtendedDerivationOfFinrankOne
    {lam : K} {P_h : h →ₗ[K] h} (hW : Module.finrank K W = 1) :
    ExtendingStructure lam P_h W ≃ ExtendedDerivation lam P_h :=
  extendingStructureEquivExtendedDerivation (Module.basisUnique Unit hW)
/-- Definitional unfolding of `extendingStructureEquivExtendedDerivationOfFinrankOne`. -/
theorem extendingStructureEquivExtendedDerivationOfFinrankOne_def
    {lam : K} {P_h : h →ₗ[K] h} (hW : Module.finrank K W = 1) :
    extendingStructureEquivExtendedDerivationOfFinrankOne (P_h := P_h) (lam := lam) hW =
      extendingStructureEquivExtendedDerivation (Module.basisUnique Unit hW) := by rfl

end FinrankOneBijection
end OneDimParameterization

/-! ### 4. Equivalence of Extended Derivations and Flag Classification Theorem -/

section FlagClassification

section EquivalenceRelation
variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- Equivalence relation $\equiv$ on `ExtendedDerivation lam P_g` (`main.tex:789–795`,
Equations (9)–(10)). -/
def ExtendedDerivationEquiv (lam : k) (P_g : g →ₗ[k] g)
    (e e' : ExtendedDerivation lam P_g) : Prop :=
  e.eps = e'.eps ∧ e.k₀ = e'.k₀ ∧ ∃ (g₁ : g) (k₁ : k), k₁ ≠ 0 ∧
    (∀ a : g, e.D a = k₁ • e'.D a + ⁅g₁, a⁆ - e.eps a • g₁) ∧
    e.g₀ = P_g g₁ + k₁ • e'.g₀ - e.k₀ • g₁
/-- Definitional unfolding of `ExtendedDerivationEquiv`. -/
theorem extendedDerivationEquiv_def (lam : k) (P_g : g →ₗ[k] g)
    (e e' : ExtendedDerivation lam P_g) : ExtendedDerivationEquiv lam P_g e e' =
      (e.eps = e'.eps ∧ e.k₀ = e'.k₀ ∧ ∃ (g₁ : g) (k₁ : k), k₁ ≠ 0 ∧
        (∀ a : g, e.D a = k₁ • e'.D a + ⁅g₁, a⁆ - e.eps a • g₁) ∧
        e.g₀ = P_g g₁ + k₁ • e'.g₀ - e.k₀ • g₁) := by rfl
/-- Componentwise characterization of `ExtendedDerivationEquiv`. -/
@[simp, grind =] theorem extendedDerivationEquiv_iff (lam : k) (P_g : g →ₗ[k] g)
    (e e' : ExtendedDerivation lam P_g) : ExtendedDerivationEquiv lam P_g e e' ↔
      e.eps = e'.eps ∧ e.k₀ = e'.k₀ ∧ ∃ (g₁ : g) (k₁ : k), k₁ ≠ 0 ∧
        (∀ a : g, e.D a = k₁ • e'.D a + ⁅g₁, a⁆ - e.eps a • g₁) ∧
        e.g₀ = P_g g₁ + k₁ • e'.g₀ - e.k₀ • g₁ := Iff.rfl

end EquivalenceRelation

section FieldQuotientAndTheorem
variable {k : Type*} [Field k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- Over a field `k`, `ExtendedDerivationEquiv lam P_g` is an equivalence relation
(`main.tex:798`). -/
theorem equivalence_extendedDerivationEquiv (lam : k) (P_g : g →ₗ[k] g) :
    Equivalence (ExtendedDerivationEquiv (k := k) (g := g) lam P_g) := by
  refine ⟨fun e ↦ ⟨rfl, rfl, 0, 1, one_ne_zero, fun _ ↦ by simp, by simp⟩, ?_, ?_⟩
  · rintro e e' ⟨heps, hk₀, g₁, k₁, hk₁, hD, hg₀⟩
    refine ⟨heps.symm, hk₀.symm, -(k₁⁻¹ • g₁), k₁⁻¹, inv_ne_zero hk₁, fun a ↦ ?_, ?_⟩
    · have h1 := congrArg (k₁⁻¹ • ·) (hD a)
      simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hk₁, one_smul] at h1
      rw [show e'.D a = k₁⁻¹ • e.D a - k₁⁻¹ • ⁅g₁, a⁆ + (k₁⁻¹ * e.eps a) • g₁ by rw [h1]; abel,
        ← heps]; simp [neg_lie, smul_lie, smul_neg, smul_smul, mul_comm k₁⁻¹]; abel
    · have h1 := congrArg (k₁⁻¹ • ·) hg₀
      simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hk₁, one_smul] at h1
      rw [show e'.g₀ = k₁⁻¹ • e.g₀ - k₁⁻¹ • P_g g₁ + (k₁⁻¹ * e.k₀) • g₁ by rw [h1]; abel,
        ← hk₀]; simp [smul_neg, smul_smul, mul_comm k₁⁻¹]; abel
  · rintro e₁ e₂ e₃ ⟨heps₁, hk₀₁, g₁, k₁, hk₁, hD₁, hg₀₁⟩
      ⟨heps₂, hk₀₂, g₂, k₂, hk₂, hD₂, hg₀₂⟩
    refine ⟨heps₁.trans heps₂, hk₀₁.trans hk₀₂, g₁ + k₁ • g₂, k₁ * k₂, mul_ne_zero hk₁ hk₂,
      fun a ↦ ?_, ?_⟩
    · rw [hD₁ a, hD₂ a, ← heps₁]
      simp [smul_add, smul_sub, add_lie, smul_lie, smul_smul, mul_comm k₁ (e₁.eps a)]; abel
    · rw [hg₀₁, hg₀₂, ← hk₀₁]; simp [smul_add, smul_sub, smul_smul, mul_comm k₁ e₁.k₀]; abel

/-- Setoid of extended derivations under `ExtendedDerivationEquiv`. -/
abbrev ExDerSetoid (lam : k) (P_g : g →ₗ[k] g) : Setoid (ExtendedDerivation lam P_g) :=
  ⟨ExtendedDerivationEquiv lam P_g, equivalence_extendedDerivationEquiv lam P_g⟩

/-- Quotient $\mathrm{ExDer}(\mathfrak{g}, P_{\mathfrak{g}}) / {\equiv}$ (`main.tex:798`). -/
abbrev ExDerQuotient (lam : k) (P_g : g →ₗ[k] g) : Type _ := Quotient (ExDerSetoid lam P_g)

namespace ExDerQuotient
variable {lam : k} {P_g : g →ₗ[k] g}

/-- Canonical quotient projection `ExtendedDerivation lam P_g → ExDerQuotient lam P_g`. -/
def mk (e : ExtendedDerivation lam P_g) : ExDerQuotient lam P_g :=
  Quotient.mk (ExDerSetoid lam P_g) e
/-- Definitional unfolding of `ExDerQuotient.mk`. -/
theorem mk_def (e : ExtendedDerivation lam P_g) :
    (mk e : ExDerQuotient lam P_g) = Quotient.mk (ExDerSetoid lam P_g) e := by rfl
/-- Equivalent extended derivations represent the same class in `ExDerQuotient`. -/
theorem sound {e e' : ExtendedDerivation lam P_g} (h : ExtendedDerivationEquiv lam P_g e e') :
    (mk e : ExDerQuotient lam P_g) = mk e' := Quotient.sound h
/-- Equality of classes in `ExDerQuotient` implies `ExtendedDerivationEquiv`. -/
theorem exact {e e' : ExtendedDerivation lam P_g} (h : (mk e : ExDerQuotient lam P_g) = mk e') :
    ExtendedDerivationEquiv lam P_g e e' := Quotient.exact h
/-- Equivalence characterization for equality in `ExDerQuotient`. -/
@[simp, grind =] theorem eq {e e' : ExtendedDerivation lam P_g} :
    (mk e : ExDerQuotient lam P_g) = mk e' ↔ ExtendedDerivationEquiv lam P_g e e' := Quotient.eq
/-- Induction principle on `ExDerQuotient`. -/
theorem inductionOn {motive : ExDerQuotient lam P_g → Prop}
    (q : ExDerQuotient lam P_g) (h : ∀ e, motive (mk e)) : motive q := Quotient.inductionOn q h

section Lift
variable {α : Sort*} (f : ExtendedDerivation lam P_g → α)
  (hf : ∀ e e', ExtendedDerivationEquiv lam P_g e e' → f e = f e')

/-- Descent of an equivalence-invariant map on `ExtendedDerivation lam P_g` to `ExDerQuotient`. -/
def lift : ExDerQuotient lam P_g → α := Quotient.lift f hf
/-- Definitional unfolding of `ExDerQuotient.lift`. -/
theorem lift_def : lift f hf = Quotient.lift f hf := by rfl
/-- Evaluation of `ExDerQuotient.lift` on `ExDerQuotient.mk e`. -/
@[simp, grind =] theorem lift_mk (e : ExtendedDerivation lam P_g) : lift f hf (mk e) = f e := by rfl

end Lift

/-- Surjectivity of `ExDerQuotient.mk`. -/
theorem mk_surjective : Function.Surjective (mk (k := k) (g := g) (lam := lam) (P_g := P_g)) :=
  fun q ↦ Quotient.inductionOn q fun e ↦ ⟨e, rfl⟩

end ExDerQuotient

/-- Equivalence of 1-dimensional extending structures coincides with `ExtendedDerivationEquiv`
(`main.tex:802–803`). -/
theorem extendingStructureEquiv_of_basis_iff_extendedDerivationEquiv
    {V : Type*} [AddCommGroup V] [Module k V] {lam : k} {P_g : g →ₗ[k] g}
    (b : Module.Basis Unit k V) (e e' : ExtendedDerivation lam P_g) :
    ExtendingStructureEquiv lam P_g (extendingStructureOfExtendedDerivation b e)
        (extendingStructureOfExtendedDerivation b e') ↔
      ExtendedDerivationEquiv lam P_g e e' := by
  rw [extendingStructureEquiv_iff]; constructor
  · rintro ⟨r, v, hΩ'⟩
    let g₁ := r (b ()); let k₁ := b.coord () (v (b ())); let c := b.coord () (v.symm (b ()))
    have hv_b : k₁ • b () = v (b ()) := basis_unit_repr_smul b (v (b ()))
    have hvs_b : c • b () = v.symm (b ()) := basis_unit_repr_smul b (v.symm (b ()))
    have hck : c * k₁ = 1 := by
      have h1 := v.apply_symm_apply (b ()); rw [← hvs_b, map_smul, ← hv_b, smul_smul] at h1
      simpa [Module.Basis.coord_apply] using congrArg (b.coord ()) h1
    have hk₁ : k₁ ≠ 0 := right_ne_zero_of_mul_eq_one hck
    have hkc : k₁ * c = 1 := mul_comm c k₁ ▸ hck
    have heps : e.eps = e'.eps := LinearMap.ext fun a ↦ by
      have ha : e'.eps a = c * (e.eps a * k₁) := by
        simpa [extendingStructureOfExtendedDerivation_def, ← hvs_b, ← hv_b,
          Module.Basis.coord_apply] using congrArg (b.coord ()) (LinearMap.congr_fun
            (LinearMap.congr_fun (congrArg ExtendingMaps.tril hΩ') (b ())) a)
      rw [ha, ← mul_assoc, mul_comm c, mul_assoc, hck, mul_one]
    have hk₀ : e.k₀ = e'.k₀ := by
      have hk : e'.k₀ = c * (e.k₀ * k₁) := by
        simpa [extendingStructureOfExtendedDerivation_def, ← hvs_b, ← hv_b,
          Module.Basis.coord_apply] using congrArg (b.coord ())
            (LinearMap.congr_fun (congrArg ExtendingMaps.P2 hΩ') (b ()))
      rw [hk, ← mul_assoc, mul_comm c, mul_assoc, hck, mul_one]
    refine ⟨heps, hk₀, g₁, k₁, hk₁, fun a ↦ ?_, ?_⟩
    · have ha := congrArg (k₁ • ·) (LinearMap.congr_fun (LinearMap.congr_fun
        (congrArg ExtendingMaps.trir hΩ') (b ())) a)
      simp only [extendingStructureOfExtendedDerivation_def, extendingMapsOfExtendedDerivation_trir,
        extendingMapsOfExtendedDerivation_tril, transformExtendingMaps_trir, LinearMap.smul_apply,
        ← hvs_b, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        one_smul, smul_add, lie_smul, smul_smul, show r (b ()) = g₁ from rfl] at ha
      rw [← mul_assoc k₁ c (e.eps a), hkc, one_mul] at ha
      simp only [one_smul] at ha; rw [ha, ← lie_skew a g₁]; abel
    · have hP1 := congrArg (k₁ • ·) (LinearMap.congr_fun (congrArg ExtendingMaps.P1 hΩ') (b ()))
      simp only [extendingStructureOfExtendedDerivation_def, extendingMapsOfExtendedDerivation_P1,
        extendingMapsOfExtendedDerivation_P2, transformExtendingMaps_P1, ← hvs_b, map_smul,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul,
        smul_add, smul_sub, smul_smul, ← mul_assoc k₁ c e.k₀, hkc, one_mul,
        show r (b ()) = g₁ from rfl] at hP1
      rw [hP1]; abel
  · rintro ⟨heps, hk₀, g₁, k₁, hk₁, hD, hg₀⟩
    let v : V ≃ₗ[k] V :=
      { toFun := (k₁ • ·), invFun := (k₁⁻¹ • ·), map_add' := smul_add k₁,
        left_inv := fun _ ↦ by simp [smul_smul, hk₁],
        right_inv := fun _ ↦ by simp [smul_smul, hk₁],
        map_smul' := fun _ _ ↦ by rw [smul_comm, RingHom.id_apply] }
    have hv (x : V) : v x = k₁ • x := rfl; have hvs (x : V) : v.symm x = k₁⁻¹ • x := rfl
    refine ⟨(b.coord ()).smulRight g₁, v, ?_⟩; apply ExtendingMaps.ext
    · exact basis_unit_ext b (LinearMap.ext fun a ↦ by
        simp [extendingStructureOfExtendedDerivation_def, hv, hvs, smul_smul, heps,
          mul_inv_cancel_left₀ hk₁])
    · refine basis_unit_ext b (LinearMap.ext fun a ↦ ?_)
      have hDa : e'.D a = k₁⁻¹ • e.D a - k₁⁻¹ • ⁅g₁, a⁆ + (k₁⁻¹ * e.eps a) • g₁ := by
        have h := congrArg (k₁⁻¹ • ·) (hD a)
        simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hk₁, one_smul] at h; rw [h]; abel
      have hskew : k₁⁻¹ • ⁅a, g₁⁆ = -(k₁⁻¹ • ⁅g₁, a⁆) := by rw [← lie_skew a g₁, smul_neg]
      simp [extendingStructureOfExtendedDerivation_def, hvs, hDa, lie_smul, smul_smul,
        mul_comm k₁⁻¹ (e.eps a), hskew]; abel
    · exact basis_unit_ext b (basis_unit_ext b (by
        simp [extendingStructureOfExtendedDerivation_def]; abel))
    · exact basis_unit_ext b (basis_unit_ext b
        (by simp [extendingStructureOfExtendedDerivation_def]))
    · refine basis_unit_ext b ?_
      have hg0a : e'.g₀ = k₁⁻¹ • e.g₀ - k₁⁻¹ • P_g g₁ + (k₁⁻¹ * e.k₀) • g₁ := by
        have h := congrArg (k₁⁻¹ • ·) hg₀
        simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hk₁, one_smul] at h; rw [h]; abel
      simp [extendingStructureOfExtendedDerivation_def, hvs, hg0a, hk₀, smul_smul,
        mul_comm k₁⁻¹ e'.k₀]
    · exact basis_unit_ext b (by simp [extendingStructureOfExtendedDerivation_def, hv, hvs,
        smul_smul, hk₀, mul_inv_cancel_left₀ hk₁])

/-- `extendedDerivationOfExtendingStructure b` preserves and reflects equivalence. -/
theorem extendedDerivationEquiv_extendedDerivationOfExtendingStructure_iff
    {V : Type*} [AddCommGroup V] [Module k V] {lam : k} {P_g : g →ₗ[k] g}
    (b : Module.Basis Unit k V) (Ω Ω' : ExtendingStructure lam P_g V) :
    ExtendedDerivationEquiv lam P_g (extendedDerivationOfExtendingStructure b Ω)
        (extendedDerivationOfExtendingStructure b Ω') ↔
      ExtendingStructureEquiv lam P_g Ω Ω' := by
  have hL (Ξ : ExtendingStructure lam P_g V) :
      extendingStructureOfExtendedDerivation b (extendedDerivationOfExtendingStructure b Ξ) = Ξ :=
    (extendingStructureEquivExtendedDerivation b).left_inv Ξ
  simpa only [hL Ω, hL Ω'] using (extendingStructureEquiv_of_basis_iff_extendedDerivationEquiv b
    (extendedDerivationOfExtendingStructure b Ω)
    (extendedDerivationOfExtendingStructure b Ω')).symm

/-- Two 1-step unified products `FlagOneStepUnifiedProduct b e` and `FlagOneStepUnifiedProduct b e'`
are isomorphic via a Rota–Baxter Lie equivalence stabilizing $\mathfrak{g}$ iff `e ≡ e'`
(`main.tex:802–803`). -/
theorem exists_stabilizing_iso_flagOneStepUnifiedProduct_iff
    {V : Type*} [AddCommGroup V] [Module k V] {lam : k} {P_g : g →ₗ[k] g}
    (b : Module.Basis Unit k V) (e e' : ExtendedDerivation lam P_g) :
    (∃ φ : LieAlgebra.RotaBaxterLieEquiv (flagOneStepUnifiedOp b e)
        (flagOneStepUnifiedOp b e'),
        Stabilizes (inlRotaBaxterHom (extendingStructureOfExtendedDerivation b e))
          (inlRotaBaxterHom (extendingStructureOfExtendedDerivation b e')) φ) ↔
      ExtendedDerivationEquiv lam P_g e e' :=
  (extendingStructureEquiv_iff_exists_iso (extendingStructureOfExtendedDerivation b e)
    (extendingStructureOfExtendedDerivation b e')).symm.trans
    (extendingStructureEquiv_of_basis_iff_extendedDerivationEquiv b e e')

section H2Iso
variable {V : Type*} [AddCommGroup V] [Module k V] {lam : k} {P_g : g →ₗ[k] g}

/-- Explicit classification bijection `H2RBLie lam P_g V ≃ ExDerQuotient lam P_g` for any
basis `b : Module.Basis Unit k V` (`main.tex:798`). -/
noncomputable def h2RBLieEquivExDerQuotient (b : Module.Basis Unit k V) :
    H2RBLie lam P_g V ≃ ExDerQuotient lam P_g where
  toFun := H2RBLie.lift (fun Ω ↦ ExDerQuotient.mk (extendedDerivationOfExtendingStructure b Ω))
    fun Ω Ω' h ↦ ExDerQuotient.sound
      ((extendedDerivationEquiv_extendedDerivationOfExtendingStructure_iff b Ω Ω').2 h)
  invFun := ExDerQuotient.lift (fun e ↦ H2RBLie.mk (extendingStructureOfExtendedDerivation b e))
    fun e e' h ↦ H2RBLie.sound
      ((extendingStructureEquiv_of_basis_iff_extendedDerivationEquiv b e e').2 h)
  left_inv q := H2RBLie.inductionOn
      (motive := fun q ↦ ExDerQuotient.lift
        (fun e ↦ H2RBLie.mk (extendingStructureOfExtendedDerivation b e)) _
        (H2RBLie.lift (fun Ω ↦ ExDerQuotient.mk (extendedDerivationOfExtendingStructure b Ω))
          _ q) = q)
      q fun Ω ↦ by
    rw [H2RBLie.lift_mk, ExDerQuotient.lift_mk]
    exact congrArg H2RBLie.mk ((extendingStructureEquivExtendedDerivation b).left_inv Ω)
  right_inv q := ExDerQuotient.inductionOn
      (motive := fun q ↦ H2RBLie.lift
        (fun Ω ↦ ExDerQuotient.mk (extendedDerivationOfExtendingStructure b Ω)) _
        (ExDerQuotient.lift (fun e ↦ H2RBLie.mk (extendingStructureOfExtendedDerivation b e))
          _ q) = q)
      q fun e ↦ by
    rw [ExDerQuotient.lift_mk, H2RBLie.lift_mk]
    exact congrArg ExDerQuotient.mk ((extendingStructureEquivExtendedDerivation b).right_inv e)
/-- Definitional unfolding of `h2RBLieEquivExDerQuotient`. -/
theorem h2RBLieEquivExDerQuotient_def (b : Module.Basis Unit k V) :
    ⇑(h2RBLieEquivExDerQuotient (lam := lam) (P_g := P_g) b) =
      H2RBLie.lift (fun Ω ↦ ExDerQuotient.mk (extendedDerivationOfExtendingStructure b Ω))
        fun Ω Ω' h ↦ ExDerQuotient.sound
          ((extendedDerivationEquiv_extendedDerivationOfExtendingStructure_iff b Ω Ω').2 h) :=
  by rfl
/-- Evaluation of `h2RBLieEquivExDerQuotient` on `H2RBLie.mk Ω`. -/
@[simp, grind =] theorem h2RBLieEquivExDerQuotient_mk (b : Module.Basis Unit k V)
    (Ω : ExtendingStructure lam P_g V) : h2RBLieEquivExDerQuotient b (H2RBLie.mk Ω) =
      ExDerQuotient.mk (extendedDerivationOfExtendingStructure b Ω) := by
  rw [h2RBLieEquivExDerQuotient_def, H2RBLie.lift_mk]
/-- Evaluation of `(h2RBLieEquivExDerQuotient b).symm` on `ExDerQuotient.mk e`. -/
@[simp, grind =] theorem h2RBLieEquivExDerQuotient_symm_mk (b : Module.Basis Unit k V)
    (e : ExtendedDerivation lam P_g) : (h2RBLieEquivExDerQuotient b).symm (ExDerQuotient.mk e) =
      H2RBLie.mk (extendingStructureOfExtendedDerivation b e) := by rfl

/-- `Module.finrank k V = 1` version of `h2RBLieEquivExDerQuotient` (`[Field k]`). -/
noncomputable def h2RBLieEquivExDerQuotientOfFinrankOne (hV : Module.finrank k V = 1) :
    H2RBLie lam P_g V ≃ ExDerQuotient lam P_g :=
  h2RBLieEquivExDerQuotient (Module.basisUnique Unit hV)
/-- Definitional unfolding of `h2RBLieEquivExDerQuotientOfFinrankOne`. -/
theorem h2RBLieEquivExDerQuotientOfFinrankOne_def (hV : Module.finrank k V = 1) :
    h2RBLieEquivExDerQuotientOfFinrankOne (lam := lam) (P_g := P_g) hV =
      h2RBLieEquivExDerQuotient (Module.basisUnique Unit hV) := by rfl

end H2Iso

/-- A complement `V` to `LinearMap.range i_g` has `Module.finrank k V = 1` when the quotient
has dimension `1`. -/
private lemma finrank_eq_one_of_isCompl {E : Type*} [AddCommGroup E] [Module k E]
    {i_g : g →ₗ[k] E} {V : Submodule k E} (hGV : IsCompl (LinearMap.range i_g) V)
    (hfr : Module.finrank k (E ⧸ LinearMap.range i_g) = 1) : Module.finrank k V = 1 := by
  rw [← ((LinearMap.range i_g).quotientEquivOfIsCompl V hGV).finrank_eq]; exact hfr

section MainTheorem
variable {lam : k} {P_g : g →ₗ[k] g} (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g)
  {E : Type*} [AddCommGroup E] [Module k E] {i_g : g →ₗ[k] E} (hi : Function.Injective i_g)

section WithCompl
variable {V : Submodule k E} (hGV : IsCompl (LinearMap.range i_g) V)

/-- Classification bijection `Extd lam ... P_g i_g ≃ H2RBLie lam P_g V` (`main.tex:798`). -/
noncomputable def extdEquivH2RBLie :
    Extd lam (LieAlgebraOps.ofInstances k g) P_g i_g ≃ H2RBLie lam P_g V :=
  (h2RBLieEquivExtd hP_g hi hGV).symm
/-- Definitional unfolding of `extdEquivH2RBLie`. -/
theorem extdEquivH2RBLie_def :
    extdEquivH2RBLie hP_g hi hGV = (h2RBLieEquivExtd hP_g hi hGV).symm := by rfl
/-- Evaluation of `extdEquivH2RBLie` on a class in `Extd`. -/
@[simp, grind =] theorem extdEquivH2RBLie_mk
    (S : SubalgebraExtension lam (LieAlgebraOps.ofInstances k g) P_g i_g) :
    extdEquivH2RBLie hP_g hi hGV (Quotient.mk _ S) =
      H2RBLie.mk (extendingStructureOfIsCompl hP_g hi hGV S) := by
  rw [extdEquivH2RBLie_def, h2RBLieEquivExtd_symm_mk]
/-- Evaluation of `(extdEquivH2RBLie ...).symm` on `H2RBLie.mk Ω`. -/
@[simp, grind =] theorem extdEquivH2RBLie_symm_mk (Ω : ExtendingStructure lam P_g V) :
    (extdEquivH2RBLie hP_g hi hGV).symm (H2RBLie.mk Ω) =
      Quotient.mk _ (extensionOfIsCompl hP_g hi hGV Ω) := by
  rw [extdEquivH2RBLie_def, Equiv.symm_symm, h2RBLieEquivExtd_mk]

section WithBasis
variable (b : Module.Basis Unit k V)

/-- Classification theorem for 1-step flag extensions (`main.tex:797–799`) given complement `V`
and singleton basis `b : Module.Basis Unit k V`. -/
noncomputable def extdEquivExDerQuotient :
    Extd lam (LieAlgebraOps.ofInstances k g) P_g i_g ≃ ExDerQuotient lam P_g :=
  (extdEquivH2RBLie hP_g hi hGV).trans (h2RBLieEquivExDerQuotient b)
/-- Definitional unfolding of `extdEquivExDerQuotient`. -/
theorem extdEquivExDerQuotient_def : extdEquivExDerQuotient hP_g hi hGV b =
    (extdEquivH2RBLie hP_g hi hGV).trans (h2RBLieEquivExDerQuotient b) := by rfl
/-- Evaluation of `extdEquivExDerQuotient` on a class in `Extd`. -/
@[simp, grind =] theorem extdEquivExDerQuotient_mk
    (S : SubalgebraExtension lam (LieAlgebraOps.ofInstances k g) P_g i_g) :
    extdEquivExDerQuotient hP_g hi hGV b (Quotient.mk _ S) = ExDerQuotient.mk
      (extendedDerivationOfExtendingStructure b (extendingStructureOfIsCompl hP_g hi hGV S)) :=
  (congrArg (h2RBLieEquivExDerQuotient b) (extdEquivH2RBLie_mk hP_g hi hGV S)).trans
    (h2RBLieEquivExDerQuotient_mk b _)
/-- Evaluation of `(extdEquivExDerQuotient ...).symm` on `ExDerQuotient.mk e`. -/
@[simp, grind =] theorem extdEquivExDerQuotient_symm_mk (e : ExtendedDerivation lam P_g) :
    (extdEquivExDerQuotient hP_g hi hGV b).symm (ExDerQuotient.mk e) = Quotient.mk _
      (extensionOfIsCompl hP_g hi hGV (extendingStructureOfExtendedDerivation b e)) := by
  rw [extdEquivExDerQuotient_def, Equiv.symm_trans_apply, h2RBLieEquivExDerQuotient_symm_mk,
    extdEquivH2RBLie_symm_mk]

end WithBasis
end WithCompl

/-- Classification bijection `Extd ... ≃ ExDerQuotient lam P_g` from
`Module.finrank k (E ⧸ LinearMap.range i_g) = 1` (without `[FiniteDimensional]`). -/
noncomputable def extdEquivExDerQuotientOfFinrankOne
    (hfr : Module.finrank k (E ⧸ LinearMap.range i_g) = 1) :
    Extd lam (LieAlgebraOps.ofInstances k g) P_g i_g ≃ ExDerQuotient lam P_g :=
  let hc := Submodule.exists_isCompl (LinearMap.range i_g)
  extdEquivExDerQuotient hP_g hi hc.choose_spec
    (Module.basisUnique Unit
      (by rw [← ((LinearMap.range i_g).quotientEquivOfIsCompl _ hc.choose_spec).finrank_eq]
          exact hfr))
/-- Definitional unfolding of `extdEquivExDerQuotientOfFinrankOne`. -/
theorem extdEquivExDerQuotientOfFinrankOne_def
    (hfr : Module.finrank k (E ⧸ LinearMap.range i_g) = 1) :
    extdEquivExDerQuotientOfFinrankOne hP_g hi hfr =
      extdEquivExDerQuotient hP_g hi (Submodule.exists_isCompl (LinearMap.range i_g)).choose_spec
        (Module.basisUnique Unit
          (by rw [← ((LinearMap.range i_g).quotientEquivOfIsCompl _
                (Submodule.exists_isCompl (LinearMap.range i_g)).choose_spec).finrank_eq]
              exact hfr)) := by rfl

/-- Classification bijection `Extd ... ≃ ExDerQuotient lam P_g` from
`HasCodimOneIn (LinearMap.range i_g) ⊤` (without `[FiniteDimensional]`). -/
noncomputable def extdEquivExDerQuotientOfHasCodimOneIn
    (hcodim : HasCodimOneIn (LinearMap.range i_g) (⊤ : Submodule k E)) :
    Extd lam (LieAlgebraOps.ofInstances k g) P_g i_g ≃ ExDerQuotient lam P_g :=
  extdEquivExDerQuotientOfFinrankOne hP_g hi ((hasCodimOneIn_top_iff _).1 hcodim)
/-- Definitional unfolding of `extdEquivExDerQuotientOfHasCodimOneIn`. -/
theorem extdEquivExDerQuotientOfHasCodimOneIn_def
    (hcodim : HasCodimOneIn (LinearMap.range i_g) (⊤ : Submodule k E)) :
    extdEquivExDerQuotientOfHasCodimOneIn hP_g hi hcodim =
      extdEquivExDerQuotientOfFinrankOne hP_g hi ((hasCodimOneIn_top_iff _).1 hcodim) := by rfl

/-- Classification bijection `Extd ... ≃ ExDerQuotient lam P_g` from `IsCorankOne i_g`. -/
noncomputable def extdEquivExDerQuotientOfIsCorankOne (hcorank : IsCorankOne i_g) :
    Extd lam (LieAlgebraOps.ofInstances k g) P_g i_g ≃ ExDerQuotient lam P_g :=
  extdEquivExDerQuotientOfFinrankOne hP_g hi hcorank
/-- Definitional unfolding of `extdEquivExDerQuotientOfIsCorankOne`. -/
theorem extdEquivExDerQuotientOfIsCorankOne_def (hcorank : IsCorankOne i_g) :
    extdEquivExDerQuotientOfIsCorankOne hP_g hi hcorank =
      extdEquivExDerQuotientOfFinrankOne hP_g hi hcorank := by rfl

/-- Existential complement form of the codimension-1 classification theorem (`main.tex:797–799`)
without `[FiniteDimensional]`. -/
theorem exists_isCompl_flagClassification_of_hasCodimOneIn
    (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g) (hi : Function.Injective i_g)
    (hcodim : HasCodimOneIn (LinearMap.range i_g) (⊤ : Submodule k E)) :
    ∃ V : Submodule k E, IsCompl (LinearMap.range i_g) V ∧ Module.finrank k V = 1 ∧
      Nonempty (Extd lam (LieAlgebraOps.ofInstances k g) P_g i_g ≃ H2RBLie lam P_g V) ∧
      Nonempty (H2RBLie lam P_g V ≃ ExDerQuotient lam P_g) := by
  obtain ⟨V, hGV⟩ := Submodule.exists_isCompl (LinearMap.range i_g)
  have hV := finrank_eq_one_of_isCompl hGV ((hasCodimOneIn_top_iff _).1 hcodim)
  exact ⟨V, hGV, hV, ⟨extdEquivH2RBLie hP_g hi hGV⟩, ⟨h2RBLieEquivExDerQuotientOfFinrankOne hV⟩⟩

end MainTheorem
end FieldQuotientAndTheorem
end FlagClassification

/-! ### 5. Non-Abelian Flag Extension Witnesses on `TauCeti.LieAlgebra.AffineLine ℚ` -/

section NonAbelianWitnesses
open TauCeti.LieAlgebra

/-- Linear functional `eps (a, b) = a` on `AffineLine ℚ`. -/
def affineLineWitnessEps : AffineLine ℚ →ₗ[ℚ] ℚ where
  toFun u := u.1; map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Definitional unfolding of `affineLineWitnessEps`. -/
theorem affineLineWitnessEps_def : ⇑affineLineWitnessEps = fun u ↦ u.1 := by rfl
/-- Evaluation of `affineLineWitnessEps`. -/
@[simp, grind =] theorem affineLineWitnessEps_apply (u : AffineLine ℚ) :
    affineLineWitnessEps u = u.1 := by rfl

/-- Twisted derivation `D (a, b) = (0, 2 * a)` on `AffineLine ℚ`. -/
def affineLineWitnessD : AffineLine ℚ →ₗ[ℚ] AffineLine ℚ where
  toFun u := (0, 2 * u.1)
  map_add' u v := AffineLine.ext (by simp) (by simp [mul_add])
  map_smul' c u := AffineLine.ext (by simp) (by simp [mul_left_comm])
/-- Definitional unfolding of `affineLineWitnessD`. -/
theorem affineLineWitnessD_def : ⇑affineLineWitnessD = fun u ↦ (0, 2 * u.1) := by rfl
/-- Evaluation of `affineLineWitnessD`. -/
@[simp, grind =] theorem affineLineWitnessD_apply (u : AffineLine ℚ) :
    affineLineWitnessD u = (0, 2 * u.1) := by rfl

/-- `(affineLineWitnessEps, affineLineWitnessD, AffineLine.translation ℚ, 1)` is an extended
derivation of `(AffineLine ℚ, AffineLine.projOp ℚ)` at weight `-1`. -/
theorem affineLineWitness_isExtendedDerivation :
    IsExtendedDerivation (-1 : ℚ) (AffineLine.projOp ℚ) affineLineWitnessEps
      affineLineWitnessD (AffineLine.translation ℚ) (1 : ℚ) := by
  refine ⟨⟨fun a b ↦ by simp [AffineLine.fst_lie], fun a b ↦ ?_⟩, fun a ↦ ?_, fun _ ↦ by simp⟩
  · apply AffineLine.ext <;> simp [AffineLine.snd_lie, AffineLine.fst_lie]; ring
  · apply AffineLine.ext <;> simp [AffineLine.projOp_apply, AffineLine.snd_lie,
      AffineLine.fst_translation, AffineLine.snd_translation]; ring

/-- Nontrivial extended derivation witnessing a 3-dimensional flag extension of
`(AffineLine ℚ, AffineLine.projOp ℚ)`. -/
def affineLineWitnessExDer : ExtendedDerivation (-1 : ℚ) (AffineLine.projOp ℚ) where
  eps := affineLineWitnessEps; D := affineLineWitnessD
  g₀ := AffineLine.translation ℚ; k₀ := 1; isExtended := affineLineWitness_isExtendedDerivation
/-- Definitional unfolding of `affineLineWitnessExDer`. -/
theorem affineLineWitnessExDer_def :
    affineLineWitnessExDer = ExtendedDerivation.mk affineLineWitnessEps affineLineWitnessD
      (AffineLine.translation ℚ) 1 affineLineWitness_isExtendedDerivation := by rfl

/-- Every component `(eps, D, g₀, k₀)` of `affineLineWitnessExDer` is nonzero. -/
theorem affineLineWitnessExDer_components_ne_zero :
    affineLineWitnessExDer.eps ≠ 0 ∧ affineLineWitnessExDer.D ≠ 0 ∧
      affineLineWitnessExDer.g₀ ≠ 0 ∧ affineLineWitnessExDer.k₀ ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, AffineLine.translation_ne_zero ℚ, one_ne_zero⟩
  · simpa [affineLineWitnessExDer] using LinearMap.congr_fun h (AffineLine.dilation ℚ)
  · simpa [affineLineWitnessExDer] using
      congrArg Prod.snd (LinearMap.congr_fun h (AffineLine.dilation ℚ))

private noncomputable def affineLineThreeDimCarrier :
    FlagOneStepUnifiedProduct (Module.Basis.singleton Unit ℚ) affineLineWitnessExDer ≃ₗ[ℚ]
      (AffineLine ℚ × ℚ) where
  toFun u := (u.fst, u.snd); invFun w := ⟨w.1, w.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- The 1-step unified product `FlagOneStepUnifiedProduct` of `affineLineWitnessExDer` over `ℚ`
is a 3-dimensional, non-abelian Rota–Baxter Lie algebra of weight `-1` extending `AffineLine ℚ`
as a codimension-1 Rota–Baxter closed Lie subalgebra. -/
theorem affineLineWitness_threeDim_flag_extension :
    let b := Module.Basis.singleton Unit ℚ
    let Ω := extendingStructureOfExtendedDerivation b affineLineWitnessExDer
    let E := FlagOneStepUnifiedProduct b affineLineWitnessExDer
    let P_E := flagOneStepUnifiedOp b affineLineWitnessExDer
    Module.finrank ℚ E = 3 ∧ (∃ u v : E, ⁅u, v⁆ ≠ 0) ∧
      LieAlgebra.IsRotaBaxterLieOperator (-1 : ℚ) P_E ∧
      HasCodimOneIn (inlRotaBaxterHom Ω).range.toSubmodule (⊤ : Submodule ℚ E) ∧
      IsFlagExtendingStructure P_E (inlRotaBaxterHom Ω).range
        (flagOneStepUnifiedOp_range_isRotaBaxterClosed b affineLineWitnessExDer) := by
  dsimp only; let b := Module.Basis.singleton Unit ℚ
  let Ω := extendingStructureOfExtendedDerivation b affineLineWitnessExDer
  refine ⟨?_, ⟨⟨AffineLine.dilation ℚ, 0⟩, ⟨AffineLine.translation ℚ, 0⟩, fun h ↦ ?_⟩,
    isRotaBaxterLieOperator_flagOneStepUnifiedOp b
      (AffineLine.isRotaBaxterLieOperator_projOp ℚ) affineLineWitnessExDer,
    hasCodimOneIn_range_inlRotaBaxterHom_of_finrank Ω (Module.finrank_self ℚ),
    isFlagExtendingStructure_flagOneStepUnifiedProduct b affineLineWitnessExDer⟩
  · rw [affineLineThreeDimCarrier.finrank_eq, Module.finrank_prod, Module.finrank_prod]; simp
  · simpa [UnifiedProduct.fst_bracket] using congrArg (fun z : UnifiedProduct Ω ↦ z.fst.2) h

/-- `AffineLine ℚ` itself (with `AffineLine.projOp ℚ`) is a 1-step flag extending structure of
the 1-dimensional translation subalgebra `affineLineTranslationSubalgebra`. -/
theorem affineLine_isFlagExtendingStructure :
    HasCodimOneIn affineLineTranslationSubalgebra.toSubmodule (⊤ : Submodule ℚ (AffineLine ℚ)) ∧
      IsFlagExtendingStructure (AffineLine.projOp ℚ) affineLineTranslationSubalgebra
        affineLineTranslationSubalgebra_isRotaBaxterClosed := by
  have hcompl : IsCompl affineLineTranslationSubalgebra.toSubmodule affineLineDilationSubmodule :=
    by simpa only [Submodule.range_subtype] using affineLineIsCompl
  have hq : Module.finrank ℚ ((AffineLine ℚ) ⧸ affineLineTranslationSubalgebra.toSubmodule) = 1 :=
    by rw [(affineLineTranslationSubalgebra.toSubmodule.quotientEquivOfIsCompl
      affineLineDilationSubmodule hcompl).finrank_eq]
       exact finrank_span_singleton fun h ↦ by simpa using congrArg Prod.fst h
  have hcodim := (hasCodimOneIn_top_iff affineLineTranslationSubalgebra.toSubmodule).2 hq
  exact ⟨hcodim, isFlagExtendingStructure_of_hasCodimOneIn
    affineLineTranslationSubalgebra_isRotaBaxterClosed hcodim⟩

end NonAbelianWitnesses

end Papers.arxiv_2306_15874
