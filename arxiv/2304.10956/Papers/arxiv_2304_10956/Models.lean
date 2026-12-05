module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lingyuan Ye, "Ultraposet, Distributive Lattice,
and Coherent Locale", arXiv:2304.10956 (v1), https://arxiv.org/abs/2304.10956v1. Original paper
copyright (c) 2023 Lingyuan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2304_10956/README.md. -/

public import Mathlib.Order.Category.PartOrd
public import Mathlib.Order.UpperLower.Basic
public import Papers.arxiv_2304_10956.Categories
public import Papers.arxiv_2304_10956.Constructions

/-!
# Presheaf Ultraposets, Propositional Models, and Points of Coherent Locales

This module formalizes Section 4 of Lingyuan Ye, *Ultraposet, Distributive Lattice, and Coherent
Locale* (`arXiv:2304.10956v1`), constructing $[-, \mathbf{2}] : \mathbf{Pos}^{\mathrm{op}} \to
\mathbf{UltPos}$, $\mathrm{Mod} : \mathbf{DL}^{\mathrm{op}} \to \mathbf{UltPos}$ via the
propositional Łoś ultraproduct theorem, and $\mathrm{pt} : \mathbf{CLoc} \to \mathbf{UltLPos}$ on
coherent locales, proved under standard Lean axioms.

## Main declarations

- `presheafTwo_ultraprod_eq_top_iff`, `presheafTwo_ultraprod_eq_bot_iff`,
  `orderHomTwoOrderIsoLowerSetDual`, `presheafPrimC`, `presheafPrimD`,
  `presheafPullbackUltrafunctor`, `presheafTwoFunctor`: coordinatewise ultraproducts on
  $[P, \mathbf{2}]$, primitive closed subsets $C_p, D_p$, and functoriality of $[-, \mathbf{2}]$.
- `propModelSet`, `twoPosetUltraprodBoundedLatticeHom`, `isUltraClosed_propModelSet`,
  `propModelClosedSet`, `instUltraposetBoundedLatticeHomTwo`, `propModelUltraposetIso`,
  `modMap`, `modFunctor`: propositional Łoś theorem on $\mathrm{Mod}(D) \subseteq [D, \mathbf{2}]$
  and functoriality of $\mathrm{Mod} : \mathbf{DL}^{\mathrm{op}} \to \mathbf{UltPos}$.
- `instPartialOrderFrameHom`, `frameHom_le_def`, `localePtOrderIsoFrameHomTwo`,
  `coherentFrameHomTwoOrderIsoCompactMod`, `instUltraposetFrameHomTwo`, `ptIdealUltraposetIso`,
  `ptMap`, `ptFunctor`, `idlFunctorPtIsoMod`: ultraposet structure on points $\mathrm{pt}(L)$ of
  coherent locales, left ultrafunctoriality of $\mathrm{pt}$, and $\mathrm{Idl} \mathbin{\fatsemi}
  \mathrm{pt} \cong \mathrm{Mod} \mathbin{\fatsemi} U$.

## Source correspondence

- `ultrposet.tex` (`arXiv:2304.10956v1`), Section 4:
  - `\label{lem:primclosed}` (lines 482–504): `presheafTwo_ultraprod_eq_top_iff`,
    `presheafTwo_ultraprod_eq_bot_iff`, `orderHomTwoOrderIsoLowerSetDual`, `presheafPrimC`,
    `presheafPrimD`, `isLowerSet_presheafPrimC`, `isUltraClosed_presheafPrimC`,
    `isUpperSet_presheafPrimD`, `isUltraClosed_presheafPrimD`, `presheafEvalUltrafunctor`.
  - `\label{lem:prprimitive}`, `\label{thm:posultra}` (lines 506–544): `presheafPullback`,
    `preimage_presheafPullback_presheafPrimC`, `preimage_presheafPullback_presheafPrimD`,
    `presheafPullbackUltrafunctor`, `presheafTwoFunctor`.
  - `\label{thm:los}`, `\label{thm:modelultra}` (lines 560–596): `propModelSet`,
    `twoPosetUltraprodBoundedLatticeHom`, `isUltraClosed_propModelSet`, `propModelClosedSet`,
    `instUltraposetBoundedLatticeHomTwo`, `modInclusionUltrafunctor`, `propModelUltraposetIso`,
    `modMap`, `modFunctor`.
  - `\label{thm:pointlultra}`, `\label{rem:betaloc}` (lines 598–626): `instPartialOrderFrameHom`,
    `frameHom_le_def`, `localePtOrderIsoFrameHomTwo`, `coherentFrameHomTwoOrderIsoCompactMod`,
    `instUltraposetFrameHomTwo`, `coherentFrameHomTwoUltraposetIsoCompactMod`,
    `ptIdealUltraposetIso`, `ptMap`, `ptFunctor`, `idlFunctorPtIsoMod`,
    `ptCoherentUltraposetIsoClosedSet`.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory Opposite

namespace Papers.arxiv_2304_10956

universe u

/-! ### Presheaf ultraposets $[P, \mathbf{2}]$ and primitive subsets -/

section PresheafTwo

/-- In $[P, \mathbf{2}]$, $\langle f, \mu \rangle(p) = \top$ iff
$\{s \mid f(s)(p) = \top\} \in \mu$. -/
theorem presheafTwo_ultraprod_eq_top_iff {P S : Type u} [Preorder P]
    (f : S → (P →o TwoPoset.{u})) (μ : Ultrafilter S) (p : P) :
    Ultraposet.ultraprod f μ p = ⊤ ↔ {s : S | f s p = ⊤} ∈ μ := by
  rw [orderHom_ultraprod_apply, TwoPoset.ultraprod_eq_top_iff]; rfl

/-- In $[P, \mathbf{2}]$, $\langle f, \mu \rangle(p) = \bot$ iff
$\{s \mid f(s)(p) = \bot\} \in \mu$. -/
theorem presheafTwo_ultraprod_eq_bot_iff {P S : Type u} [Preorder P]
    (f : S → (P →o TwoPoset.{u})) (μ : Ultrafilter S) (p : P) :
    Ultraposet.ultraprod f μ p = ⊥ ↔ {s : S | f s p = ⊥} ∈ μ := by
  rw [orderHom_ultraprod_apply, TwoPoset.ultraprod_eq_bot_iff]; rfl

/-- Contravariant order isomorphism identifying $[P, \mathbf{2}]$ (`P →o TwoPoset.{u}`) under the
pointwise order with downward-closed subsets of $P$ ordered by reverse inclusion $\supseteq$,
sending $x$ to $x^{-1}(\{\bot\})$. -/
noncomputable def orderHomTwoOrderIsoLowerSetDual (P : Type*) [Preorder P] :
    (P →o TwoPoset.{u}) ≃o (LowerSet P)ᵒᵈ where
  toFun x := OrderDual.toDual
    ⟨x ⁻¹' {⊥}, fun _ _ hqp hp ↦ TwoPoset.le_bot_iff.mp ((x.monotone hqp).trans_eq hp)⟩
  invFun I :=
    { toFun := fun p ↦
        let _ : Decidable (p ∈ OrderDual.ofDual I) := Classical.propDecidable _
        if p ∈ OrderDual.ofDual I then ⊥ else ⊤
      monotone' := fun p q hpq ↦ by
        classical
        change (if p ∈ OrderDual.ofDual I then (⊥ : TwoPoset.{u}) else ⊤) ≤
          if q ∈ OrderDual.ofDual I then ⊥ else ⊤
        by_cases hp : p ∈ OrderDual.ofDual I <;> by_cases hq : q ∈ OrderDual.ofDual I
        · simp [hp, hq]
        · simp [hp, hq]
        · exact absurd ((OrderDual.ofDual I).lower hpq hq) hp
        · simp [hp, hq] }
  left_inv x := OrderHom.ext _ _ <| funext fun p ↦ by
    classical
    change (if p ∈ (⟨x ⁻¹' {⊥}, _⟩ : LowerSet P) then (⊥ : TwoPoset.{u}) else ⊤) = x p
    split_ifs with hp
    · exact hp.symm
    · exact (TwoPoset.ne_bot_iff.mp hp).symm
  right_inv I := OrderDual.toDual.injective <| LowerSet.ext <| Set.ext fun p ↦ by
    classical
    change (if p ∈ OrderDual.ofDual I then (⊥ : TwoPoset.{u}) else ⊤) = ⊥ ↔ p ∈ OrderDual.ofDual I
    by_cases hp : p ∈ OrderDual.ofDual I <;> simp [hp]
  map_rel_iff' {x y} := by
    change (⟨y ⁻¹' {⊥}, _⟩ : LowerSet P) ≤ ⟨x ⁻¹' {⊥}, _⟩ ↔ x ≤ y
    simp only [← LowerSet.coe_subset_coe, Set.subset_def, OrderHom.le_def,
      TwoPoset.le_iff_eq_bot_imp]; rfl
@[simp, grind =] theorem coe_ofDual_orderHomTwoOrderIsoLowerSetDual_apply {P : Type*} [Preorder P]
    (x : P →o TwoPoset.{u}) :
    ((OrderDual.ofDual (orderHomTwoOrderIsoLowerSetDual.{u} P x) : LowerSet P) : Set P) =
      x ⁻¹' {⊥} := rfl
@[simp, grind =] theorem mem_ofDual_orderHomTwoOrderIsoLowerSetDual_iff {P : Type*} [Preorder P]
    (x : P →o TwoPoset.{u}) (p : P) :
    p ∈ OrderDual.ofDual (orderHomTwoOrderIsoLowerSetDual.{u} P x) ↔ x p = ⊥ := Iff.rfl
@[simp, grind =] theorem orderHomTwoOrderIsoLowerSetDual_symm_apply_eq_bot_iff {P : Type*}
    [Preorder P] (I : (LowerSet P)ᵒᵈ) (p : P) :
    (orderHomTwoOrderIsoLowerSetDual.{u} P).symm I p = ⊥ ↔ p ∈ OrderDual.ofDual I := by
  classical
  change (if p ∈ OrderDual.ofDual I then (⊥ : TwoPoset.{u}) else ⊤) = ⊥ ↔ p ∈ OrderDual.ofDual I
  by_cases hp : p ∈ OrderDual.ofDual I <;> simp [hp]
@[simp, grind =] theorem orderHomTwoOrderIsoLowerSetDual_symm_apply_eq_top_iff {P : Type*}
    [Preorder P] (I : (LowerSet P)ᵒᵈ) (p : P) :
    (orderHomTwoOrderIsoLowerSetDual.{u} P).symm I p = ⊤ ↔ p ∉ OrderDual.ofDual I := by
  rw [← TwoPoset.ne_bot_iff, ne_eq, orderHomTwoOrderIsoLowerSetDual_symm_apply_eq_bot_iff]

section PrimitiveSubsets
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- Primitive downward-closed subset $C_p := \{x \in [P, \mathbf{2}] \mid x(p) = \bot\}$. -/
def presheafPrimC (p : P) : Set (P →o TwoPoset.{u}) := {x | x p = ⊥}
theorem presheafPrimC_def (p : P) : presheafPrimC p = {x : P →o TwoPoset.{u} | x p = ⊥} := rfl
/-- Primitive upward-closed subset $D_p := \{x \in [P, \mathbf{2}] \mid x(p) = \top\}$. -/
def presheafPrimD (p : P) : Set (P →o TwoPoset.{u}) := {x | x p = ⊤}
theorem presheafPrimD_def (p : P) : presheafPrimD p = {x : P →o TwoPoset.{u} | x p = ⊤} := rfl
@[simp, grind =] theorem mem_presheafPrimC_iff {p : P} {x : P →o TwoPoset.{u}} :
    x ∈ presheafPrimC p ↔ x p = ⊥ := Iff.rfl
@[simp, grind =] theorem mem_presheafPrimD_iff {p : P} {x : P →o TwoPoset.{u}} :
    x ∈ presheafPrimD p ↔ x p = ⊤ := Iff.rfl

/-- The primitive subset $D_p$ is the complement of $C_p$ in $[P, \mathbf{2}]$. -/
theorem presheafPrimD_eq_compl (p : P) : presheafPrimD (P := P) p = (presheafPrimC p)ᶜ := by
  ext x
  rw [mem_presheafPrimD_iff, Set.mem_compl_iff, mem_presheafPrimC_iff, TwoPoset.eq_top_iff_ne_bot]
/-- The primitive subset $C_p$ is the complement of $D_p$ in $[P, \mathbf{2}]$. -/
theorem presheafPrimC_eq_compl (p : P) : presheafPrimC (P := P) p = (presheafPrimD p)ᶜ := by
  ext x
  rw [mem_presheafPrimC_iff, Set.mem_compl_iff, mem_presheafPrimD_iff, TwoPoset.eq_bot_iff_ne_top]

/-- Ultraproduct characterization via $C_p$:
$\langle f, \mu \rangle(p) = \bot \iff f^{-1}(C_p) \in \mu$. -/
theorem presheafTwo_ultraprod_eq_bot_iff_preimage_presheafPrimC {S : Type u}
    (f : S → (P →o TwoPoset.{u})) (μ : Ultrafilter S) (p : P) :
    Ultraposet.ultraprod f μ p = ⊥ ↔ f ⁻¹' presheafPrimC p ∈ μ :=
  presheafTwo_ultraprod_eq_bot_iff f μ p
/-- Ultraproduct characterization via $D_p$:
$\langle f, \mu \rangle(p) = \top \iff f^{-1}(D_p) \in \mu$. -/
theorem presheafTwo_ultraprod_eq_top_iff_preimage_presheafPrimD {S : Type u}
    (f : S → (P →o TwoPoset.{u})) (μ : Ultrafilter S) (p : P) :
    Ultraposet.ultraprod f μ p = ⊤ ↔ f ⁻¹' presheafPrimD p ∈ μ :=
  presheafTwo_ultraprod_eq_top_iff f μ p
/-- Complementary ultraproduct characterization via $D_p$: $\langle f, \mu \rangle(p) = \bot \iff
f^{-1}(D_p) \notin \mu$. -/
theorem presheafTwo_ultraprod_eq_bot_iff_notMem_preimage_presheafPrimD {S : Type u}
    (f : S → (P →o TwoPoset.{u})) (μ : Ultrafilter S) (p : P) :
    Ultraposet.ultraprod f μ p = ⊥ ↔ f ⁻¹' presheafPrimD p ∉ μ := by
  rw [presheafTwo_ultraprod_eq_bot_iff_preimage_presheafPrimC, presheafPrimC_eq_compl,
    Set.preimage_compl, Ultrafilter.compl_mem_iff_notMem]

/-- For every $p \in P$, $C_p \subseteq [P, \mathbf{2}]$ is downward closed. -/
theorem isLowerSet_presheafPrimC (p : P) : IsLowerSet (presheafPrimC p) :=
  fun _ _ hxy hx ↦ TwoPoset.le_bot_iff.mp ((hxy p).trans_eq hx)
/-- For every $p \in P$, $C_p \subseteq [P, \mathbf{2}]$ is closed under ultraproducts. -/
theorem isUltraClosed_presheafPrimC (p : P) : IsUltraClosed (presheafPrimC p) :=
  fun {_} f μ hpre ↦ (presheafTwo_ultraprod_eq_bot_iff_preimage_presheafPrimC f μ p).mpr hpre
/-- For every $p \in P$, $D_p \subseteq [P, \mathbf{2}]$ is upward closed. -/
theorem isUpperSet_presheafPrimD (p : P) : IsUpperSet (presheafPrimD p) := by
  rw [presheafPrimD_eq_compl]; exact (isLowerSet_presheafPrimC p).compl
/-- For every $p \in P$, $D_p \subseteq [P, \mathbf{2}]$ is closed under ultraproducts. -/
theorem isUltraClosed_presheafPrimD (p : P) : IsUltraClosed (presheafPrimD p) :=
  fun {_} f μ hpre ↦ (presheafTwo_ultraprod_eq_top_iff_preimage_presheafPrimD f μ p).mpr hpre

/-- Evaluation at $p \in P$ as a strict ultrafunctor $[P, \mathbf{2}] \to \mathbf{2}$. -/
noncomputable def presheafEvalUltrafunctor (p : P) :
    Ultrafunctor (P →o TwoPoset.{u}) TwoPoset.{u} where
  toFun x := x p; monotone' _ _ h := h p; map_ultraprod' _ _ := rfl
theorem presheafEvalUltrafunctor_def (p : P) :
    (presheafEvalUltrafunctor p : (P →o TwoPoset.{u}) → TwoPoset.{u}) = fun x ↦ x p := rfl
@[simp, grind =] theorem presheafEvalUltrafunctor_apply (p : P) (x : P →o TwoPoset.{u}) :
    presheafEvalUltrafunctor p x = x p := rfl

/-- Precomposition monotone map $\sigma^* : [Q, \mathbf{2}] \to [P, \mathbf{2}]$ induced by
$\sigma : P \to Q$. -/
noncomputable def presheafPullback (σ : P →o Q) :
    (Q →o TwoPoset.{u}) →o (P →o TwoPoset.{u}) where
  toFun x := x.comp σ; monotone' _ _ h p := h (σ p)
theorem presheafPullback_def (σ : P →o Q) (x : Q →o TwoPoset.{u}) :
    presheafPullback σ x = x.comp σ := rfl
@[simp, grind =] theorem presheafPullback_apply (σ : P →o Q) (x : Q →o TwoPoset.{u}) (p : P) :
    presheafPullback σ x p = x (σ p) := rfl

/-- Preimage under $\sigma^*$ preserves primitive lower subsets:
$(\sigma^*)^{-1}(C_p) = C_{\sigma(p)}$. -/
theorem preimage_presheafPullback_presheafPrimC (σ : P →o Q) (p : P) :
    presheafPullback σ ⁻¹' presheafPrimC p = presheafPrimC (σ p) := by ext x; simp
/-- Preimage under $\sigma^*$ preserves primitive upper subsets:
$(\sigma^*)^{-1}(D_p) = D_{\sigma(p)}$. -/
theorem preimage_presheafPullback_presheafPrimD (σ : P →o Q) (p : P) :
    presheafPullback σ ⁻¹' presheafPrimD p = presheafPrimD (σ p) := by
  rw [presheafPrimD_eq_compl, Set.preimage_compl, preimage_presheafPullback_presheafPrimC,
    ← presheafPrimD_eq_compl]

/-- Precomposition with $\sigma : P \to Q$ defines a strict ultrafunctor
$\sigma^* : [Q, \mathbf{2}] \to [P, \mathbf{2}]$. -/
noncomputable def presheafPullbackUltrafunctor (σ : P →o Q) :
    Ultrafunctor (Q →o TwoPoset.{u}) (P →o TwoPoset.{u}) where
  toOrderHom := presheafPullback σ
  map_ultraprod' f μ := OrderHom.ext _ _ <| funext fun p ↦ by
    rw [TwoPoset.eq_iff_eq_bot_iff, presheafPullback_apply,
      presheafTwo_ultraprod_eq_bot_iff_preimage_presheafPrimC,
      presheafTwo_ultraprod_eq_bot_iff_preimage_presheafPrimC, Set.preimage_comp,
      preimage_presheafPullback_presheafPrimC]
theorem presheafPullbackUltrafunctor_def (σ : P →o Q) (x : Q →o TwoPoset.{u}) :
    presheafPullbackUltrafunctor σ x = x.comp σ := rfl
@[simp, grind =] theorem presheafPullbackUltrafunctor_apply (σ : P →o Q)
    (x : Q →o TwoPoset.{u}) (p : P) : presheafPullbackUltrafunctor σ x p = x (σ p) := rfl
@[simp] theorem presheafPullbackUltrafunctor_id :
    presheafPullbackUltrafunctor (OrderHom.id : P →o P) = Ultrafunctor.id (P →o TwoPoset.{u}) :=
  rfl
@[simp] theorem presheafPullbackUltrafunctor_comp {R : Type u} [PartialOrder R]
    (τ : Q →o R) (σ : P →o Q) :
    presheafPullbackUltrafunctor (τ.comp σ) =
      (presheafPullbackUltrafunctor σ).comp (presheafPullbackUltrafunctor τ) := rfl
end PrimitiveSubsets

/-- Contravariant presheaf ultraposet functor $[-, \mathbf{2}] : \mathbf{Pos}^{\mathrm{op}} \to
\mathbf{UltPos}$. -/
noncomputable def presheafTwoFunctor : PartOrd.{u}ᵒᵖ ⥤ UltPos.{u} where
  obj P := UltPos.of (P.unop →o TwoPoset.{u})
  map f := ⟨presheafPullbackUltrafunctor f.unop.hom⟩
  map_id _ := rfl; map_comp _ _ := rfl
@[simp, grind =] theorem presheafTwoFunctor_obj (P : PartOrd.{u}ᵒᵖ) :
    presheafTwoFunctor.obj P = UltPos.of (P.unop →o TwoPoset.{u}) := rfl
@[simp, grind =] theorem presheafTwoFunctor_map_hom {P Q : PartOrd.{u}ᵒᵖ} (f : P ⟶ Q) :
    (presheafTwoFunctor.map f).hom = presheafPullbackUltrafunctor f.unop.hom := rfl
@[grind =] theorem presheafTwoFunctor_map_apply {P Q : PartOrd.{u}ᵒᵖ} (f : P ⟶ Q)
    (x : P.unop →o TwoPoset.{u}) : presheafTwoFunctor.map f x = x.comp f.unop.hom := rfl

/-- `presheafTwoFunctor` preserves and reflects the pointwise order on monotone maps. -/
@[simp, grind =] theorem presheafTwoFunctor_map_le_iff {P Q : PartOrd.{u}ᵒᵖ} {f g : P ⟶ Q} :
    presheafTwoFunctor.map f ≤ presheafTwoFunctor.map g ↔ f.unop.hom ≤ g.unop.hom := by
  classical
  refine ⟨fun h q ↦ ?_, fun h (x : P.unop →o TwoPoset.{u}) q ↦ x.monotone (h q)⟩
  by_contra hnot
  let x : P.unop →o TwoPoset.{u} :=
    { toFun := fun p ↦ if p ≤ g.unop q then ⊥ else ⊤
      monotone' := fun p₁ p₂ hp ↦ by
        by_cases h₁ : p₁ ≤ g.unop q <;> by_cases h₂ : p₂ ≤ g.unop q
        · simp [h₁, h₂]
        · simp [h₁, h₂]
        · exact absurd (hp.trans h₂) h₁
        · simp [h₁, h₂] }
  have hle : x (f.unop q) ≤ x (g.unop q) := h x q
  have hf : x (f.unop q) = ⊤ := ite_eq_right_iff.mpr fun hle' ↦ (hnot hle').elim
  have hg : x (g.unop q) = ⊥ := ite_eq_left_iff.mpr fun hnot' ↦ (hnot' le_rfl).elim
  exact top_ne_bot (TwoPoset.le_bot_iff.mp (hg ▸ hf ▸ hle))

end PresheafTwo

/-! ### Propositional models $\mathrm{Mod}(D)$ and Łoś's ultraproduct theorem -/

section PropositionalModels

/-- Subset $\mathrm{Mod}(D) \subseteq [D, \mathbf{2}]$ of propositional models (bounded
distributive lattice morphisms $D \to \mathbf{2}$) inside `D →o TwoPoset.{u}`. -/
noncomputable def propModelSet (D : Type u) [DistribLattice D] [BoundedOrder D] :
    Set (D →o TwoPoset.{u}) :=
  Set.range (fun x : BoundedLatticeHom D TwoPoset.{u} ↦ OrderHom.ofClass x)
theorem propModelSet_def (D : Type u) [DistribLattice D] [BoundedOrder D] :
    propModelSet D =
      Set.range (fun x : BoundedLatticeHom D TwoPoset.{u} ↦ OrderHom.ofClass x) := rfl

/-- Characterization of $\mathrm{Mod}(D)$ inside $[D, \mathbf{2}]$ by preservation of bounds,
joins, and meets. -/
theorem mem_propModelSet_iff {D : Type u} [DistribLattice D] [BoundedOrder D]
    {x : D →o TwoPoset.{u}} :
    x ∈ propModelSet D ↔ x ⊤ = ⊤ ∧ x ⊥ = ⊥ ∧ (∀ p q, x (p ⊔ q) = x p ⊔ x q) ∧
      (∀ p q, x (p ⊓ q) = x p ⊓ x q) :=
  ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ ⟨map_top φ, map_bot φ, map_sup φ, map_inf φ⟩,
    fun ⟨htop, hbot, hsup, hinf⟩ ↦ ⟨⟨⟨⟨x, hsup⟩, hinf⟩, htop, hbot⟩, rfl⟩⟩

/-- Prime-ideal characterization of membership in $\mathrm{Mod}(D) \subseteq [D, \mathbf{2}]$. -/
theorem mem_propModelSet_iff_isPrime_ideal {D : Type u} [DistribLattice D] [BoundedOrder D]
    {x : D →o TwoPoset.{u}} :
    x ∈ propModelSet D ↔ ∃ I : Order.Ideal D, I.IsPrime ∧ (I : Set D) = x ⁻¹' {⊥} := by
  rw [← TwoPoset.exists_boundedLatticeHom_eq_iff_isPrime_ideal]
  exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, congrArg DFunLike.coe hφ⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨φ, DFunLike.coe_injective hφ⟩⟩

private lemma twoPoset_eq_iff_eq_top_iff {a b : TwoPoset.{u}} : a = b ↔ (a = ⊤ ↔ b = ⊤) := by
  rcases TwoPoset.eq_bot_or_eq_top a with rfl | rfl <;>
    rcases TwoPoset.eq_bot_or_eq_top b with rfl | rfl <;> simp

private lemma twoPoset_inf_eq_top_iff {a b : TwoPoset.{u}} : a ⊓ b = ⊤ ↔ a = ⊤ ∧ b = ⊤ := by
  rcases TwoPoset.eq_bot_or_eq_top a with rfl | rfl <;>
    rcases TwoPoset.eq_bot_or_eq_top b with rfl | rfl <;> simp

private lemma twoPoset_ultraprod_sup {S : Type u} (μ : Ultrafilter S) (x y : S → TwoPoset.{u}) :
    Ultraposet.ultraprod (x ⊔ y) μ = Ultraposet.ultraprod x μ ⊔ Ultraposet.ultraprod y μ := by
  have hpre : (x ⊔ y) ⁻¹' {(⊤ : TwoPoset.{u})} = x ⁻¹' {⊤} ∪ y ⁻¹' {⊤} := Set.ext fun s ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Pi.sup_apply, Set.mem_union,
      TwoPoset.sup_eq_top_iff]
  have hbot : ∀ a b : TwoPoset.{u}, a ⊔ b = ⊥ ↔ a = ⊥ ∧ b = ⊥ := fun a b ↦ by
    rcases TwoPoset.eq_bot_or_eq_top a with rfl | rfl <;>
      rcases TwoPoset.eq_bot_or_eq_top b with rfl | rfl <;> simp
  rw [TwoPoset.eq_iff_eq_bot_iff, hbot, TwoPoset.eq_bot_iff_ne_top, TwoPoset.eq_bot_iff_ne_top,
    TwoPoset.eq_bot_iff_ne_top, ne_eq, ne_eq, ne_eq, TwoPoset.ultraprod_eq_top_iff,
    TwoPoset.ultraprod_eq_top_iff, TwoPoset.ultraprod_eq_top_iff, hpre,
    Ultrafilter.union_mem_iff, not_or]

private lemma twoPoset_ultraprod_inf {S : Type u} (μ : Ultrafilter S) (x y : S → TwoPoset.{u}) :
    Ultraposet.ultraprod (x ⊓ y) μ = Ultraposet.ultraprod x μ ⊓ Ultraposet.ultraprod y μ := by
  have hpre : (x ⊓ y) ⁻¹' {(⊤ : TwoPoset.{u})} = x ⁻¹' {⊤} ∩ y ⁻¹' {⊤} := Set.ext fun s ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Pi.inf_apply, Set.mem_inter_iff,
      twoPoset_inf_eq_top_iff]
  rw [twoPoset_eq_iff_eq_top_iff, twoPoset_inf_eq_top_iff, TwoPoset.ultraprod_eq_top_iff, hpre,
    ← Ultrafilter.mem_coe, Filter.inter_mem_iff, Ultrafilter.mem_coe, Ultrafilter.mem_coe,
    ← TwoPoset.ultraprod_eq_top_iff, ← TwoPoset.ultraprod_eq_top_iff]

/-- Ultraproduct evaluation $\langle -, \mu \rangle : \mathbf{2}^S \to \mathbf{2}$ along
$\mu \in \beta S$ is a bounded distributive lattice homomorphism. -/
noncomputable def twoPosetUltraprodBoundedLatticeHom {S : Type u} (μ : Ultrafilter S) :
    BoundedLatticeHom (S → TwoPoset.{u}) TwoPoset.{u} where
  toFun f := Ultraposet.ultraprod f μ
  map_sup' x y := by exact twoPoset_ultraprod_sup μ x y
  map_inf' x y := by exact twoPoset_ultraprod_inf μ x y
  map_top' := by rw [TwoPoset.ultraprod_eq_top_iff]; exact Filter.univ_mem' fun _ ↦ rfl
  map_bot' := by rw [TwoPoset.ultraprod_eq_bot_iff]; exact Filter.univ_mem' fun _ ↦ rfl
theorem twoPosetUltraprodBoundedLatticeHom_def {S : Type u} (μ : Ultrafilter S)
    (f : S → TwoPoset.{u}) :
    twoPosetUltraprodBoundedLatticeHom μ f = Ultraposet.ultraprod f μ := rfl
@[simp, grind =] theorem twoPosetUltraprodBoundedLatticeHom_apply {S : Type u}
    (μ : Ultrafilter S) (f : S → TwoPoset.{u}) :
    twoPosetUltraprodBoundedLatticeHom μ f = Ultraposet.ultraprod f μ := rfl

private def evalFlipBoundedLatticeHom {D S : Type u} [DistribLattice D] [BoundedOrder D]
    (f : S → BoundedLatticeHom D TwoPoset.{u}) : BoundedLatticeHom D (S → TwoPoset.{u}) where
  toFun p s := f s p
  map_sup' p q := funext fun s ↦ map_sup (f s) p q
  map_inf' p q := funext fun s ↦ map_inf (f s) p q
  map_top' := funext fun s ↦ map_top (f s)
  map_bot' := funext fun s ↦ map_bot (f s)

/-- Łoś ultraproduct theorem for propositional logic: $\mathrm{Mod}(D)$ is a closed subposet of
$[D, \mathbf{2}]$. -/
theorem isUltraClosed_propModelSet (D : Type u) [DistribLattice D] [BoundedOrder D] :
    IsUltraClosed (propModelSet D) := by
  rw [isUltraClosed_iff_forall_mem]; intro S f hf μ; choose x hx using hf
  refine ⟨(twoPosetUltraprodBoundedLatticeHom μ).comp (evalFlipBoundedLatticeHom x),
    OrderHom.ext _ _ <| funext fun p ↦ ?_⟩
  have hxp : (fun s ↦ x s p) = fun s ↦ f s p :=
    funext fun s ↦ congrArg (fun g : D →o TwoPoset.{u} ↦ g p) (hx s)
  change Ultraposet.ultraprod (fun s ↦ x s p) μ = Ultraposet.ultraprod (fun s ↦ f s p) μ
  rw [hxp]

/-- Bundled closed subposet $\mathrm{Mod}(D) \in \mathrm{Cl}([D, \mathbf{2}])$. -/
noncomputable def propModelClosedSet (D : Type u) [DistribLattice D] [BoundedOrder D] :
    UltraClosedSet (D →o TwoPoset.{u}) := ⟨propModelSet D, isUltraClosed_propModelSet D⟩
theorem propModelClosedSet_def (D : Type u) [DistribLattice D] [BoundedOrder D] :
    propModelClosedSet D = ⟨propModelSet D, isUltraClosed_propModelSet D⟩ := rfl
@[simp, grind =] theorem coe_propModelClosedSet (D : Type u) [DistribLattice D]
    [BoundedOrder D] : (propModelClosedSet D : Set (D →o TwoPoset.{u})) = propModelSet D := rfl
@[simp, grind =] theorem mem_propModelClosedSet_iff {D : Type u} [DistribLattice D]
    [BoundedOrder D] {x : D →o TwoPoset.{u}} :
    x ∈ propModelClosedSet D ↔ x ∈ propModelSet D := Iff.rfl

/-- Pointwise ultraposet structure on propositional models `BoundedLatticeHom D TwoPoset.{u}`. -/
noncomputable instance instUltraposetBoundedLatticeHomTwo {D : Type u} [DistribLattice D]
    [BoundedOrder D] : Ultraposet (BoundedLatticeHom D TwoPoset.{u}) where
  ultraprod f μ := (twoPosetUltraprodBoundedLatticeHom μ).comp
    { toFun := fun p s ↦ f s p, map_sup' := fun p q ↦ funext fun s ↦ map_sup (f s) p q,
      map_inf' := fun p q ↦ funext fun s ↦ map_inf (f s) p q,
      map_top' := funext fun s ↦ map_top (f s), map_bot' := funext fun s ↦ map_bot (f s) }
  ultraprod_mono hfg μ := boundedLatticeHom_le_def.mpr fun p ↦
    Ultraposet.ultraprod_mono (fun s ↦ boundedLatticeHom_le_def.mp (hfg s) p) μ
  ultraprod_pure f s := BoundedLatticeHom.ext fun p ↦
    Ultraposet.ultraprod_pure (fun x ↦ f x p) s
  ultraprod_kleisliPair_le f μ ν := boundedLatticeHom_le_def.mpr fun p ↦
    Ultraposet.ultraprod_kleisliPair_le (fun s ↦ f s p) μ ν
  ultraprod_map_of_injective {_ _} f {_} hi ν := BoundedLatticeHom.ext fun p ↦
    Ultraposet.ultraprod_map_of_injective (fun s ↦ f s p) hi ν
@[simp, grind =] theorem boundedLatticeHomTwo_ultraprod_apply {D S : Type u} [DistribLattice D]
    [BoundedOrder D] (f : S → BoundedLatticeHom D TwoPoset.{u}) (μ : Ultrafilter S) (p : D) :
    Ultraposet.ultraprod f μ p = Ultraposet.ultraprod (fun s ↦ f s p) μ := rfl
/-- In $\mathrm{Mod}(D)$, $\langle f, \mu \rangle(p) = \bot \iff \{s \mid f(s)(p) = \bot\} \in
\mu$. -/
theorem boundedLatticeHomTwo_ultraprod_eq_bot_iff {D S : Type u} [DistribLattice D]
    [BoundedOrder D] (f : S → BoundedLatticeHom D TwoPoset.{u}) (μ : Ultrafilter S) (p : D) :
    Ultraposet.ultraprod f μ p = ⊥ ↔ {s : S | f s p = ⊥} ∈ μ := by
  rw [boundedLatticeHomTwo_ultraprod_apply, TwoPoset.ultraprod_eq_bot_iff]; rfl
/-- In $\mathrm{Mod}(D)$, $\langle f, \mu \rangle(p) = \top \iff \{s \mid f(s)(p) = \top\} \in
\mu$. -/
theorem boundedLatticeHomTwo_ultraprod_eq_top_iff {D S : Type u} [DistribLattice D]
    [BoundedOrder D] (f : S → BoundedLatticeHom D TwoPoset.{u}) (μ : Ultrafilter S) (p : D) :
    Ultraposet.ultraprod f μ p = ⊤ ↔ {s : S | f s p = ⊤} ∈ μ := by
  rw [boundedLatticeHomTwo_ultraprod_apply, TwoPoset.ultraprod_eq_top_iff]; rfl
/-- Canonical forgetful inclusion $\mathrm{Mod}(D) \hookrightarrow [D, \mathbf{2}]$ as a strict
ultrafunctor. -/
noncomputable def modInclusionUltrafunctor (D : Type u) [DistribLattice D] [BoundedOrder D] :
    Ultrafunctor (BoundedLatticeHom D TwoPoset.{u}) (D →o TwoPoset.{u}) where
  toFun x := OrderHom.ofClass x; monotone' _ _ h := h
  map_ultraprod' _ _ := OrderHom.ext _ _ (funext fun _ ↦ rfl)
@[simp, grind =] theorem modInclusionUltrafunctor_apply {D : Type u} [DistribLattice D]
    [BoundedOrder D] (x : BoundedLatticeHom D TwoPoset.{u}) :
    modInclusionUltrafunctor D x = OrderHom.ofClass x := rfl
/-- Canonical ultraposet isomorphism identifying `BoundedLatticeHom D TwoPoset.{u}` with the
closed subposet `propModelClosedSet D` inside `[D, 2]`. -/
noncomputable def propModelUltraposetIso (D : Type u) [DistribLattice D] [BoundedOrder D] :
    UltraposetIso (BoundedLatticeHom D TwoPoset.{u}) (propModelClosedSet D) :=
  UltraposetIso.ofBijectiveOrderEmbedding
    { toFun := fun x ↦ ⟨OrderHom.ofClass x, ⟨x, rfl⟩⟩, monotone' := fun _ _ h ↦ h,
      map_ultraprod' := fun _ _ ↦ Subtype.ext (OrderHom.ext _ _ (funext fun _ ↦ rfl)) }
    ⟨fun _ _ h ↦ DFunLike.coe_injective (congrArg (fun y : propModelClosedSet D ↦ ⇑y.1) h),
      fun ⟨_, ⟨x, hx⟩⟩ ↦ ⟨x, Subtype.ext hx⟩⟩ fun _ _ ↦ Iff.rfl
@[simp, grind =] theorem coe_propModelUltraposetIso_apply {D : Type u} [DistribLattice D]
    [BoundedOrder D] (x : BoundedLatticeHom D TwoPoset.{u}) :
    ((propModelUltraposetIso D x : propModelClosedSet D) : D →o TwoPoset.{u}) =
      OrderHom.ofClass x := rfl

/-- Precomposition ultrafunctor $\mathrm{Mod}(\sigma) : \mathrm{Mod}(D) \to \mathrm{Mod}(C)$
induced by $\sigma : C \to D$. -/
noncomputable def modMap {C D : Type u} [DistribLattice C] [BoundedOrder C] [DistribLattice D]
    [BoundedOrder D] (σ : BoundedLatticeHom C D) :
    Ultrafunctor (BoundedLatticeHom D TwoPoset.{u}) (BoundedLatticeHom C TwoPoset.{u}) where
  toFun x := x.comp σ
  monotone' _ _ h := boundedLatticeHom_le_def.mpr fun c ↦ boundedLatticeHom_le_def.mp h (σ c)
  map_ultraprod' _ _ := BoundedLatticeHom.ext fun _ ↦ rfl
theorem modMap_def {C D : Type u} [DistribLattice C] [BoundedOrder C] [DistribLattice D]
    [BoundedOrder D] (σ : BoundedLatticeHom C D) (x : BoundedLatticeHom D TwoPoset.{u}) :
    modMap σ x = x.comp σ := rfl
@[simp, grind =] theorem modMap_apply {C D : Type u} [DistribLattice C] [BoundedOrder C]
    [DistribLattice D] [BoundedOrder D] (σ : BoundedLatticeHom C D)
    (x : BoundedLatticeHom D TwoPoset.{u}) (c : C) : modMap σ x c = x (σ c) := rfl

/-- Precomposition $\sigma^* : [D, \mathbf{2}] \to [C, \mathbf{2}]$ maps $\mathrm{Mod}(D)$ into
$\mathrm{Mod}(C)$. -/
theorem presheafPullbackUltrafunctor_mapsTo_propModelClosedSet {C D : Type u} [DistribLattice C]
    [BoundedOrder C] [DistribLattice D] [BoundedOrder D] (σ : BoundedLatticeHom C D)
    {x : D →o TwoPoset.{u}} (hx : x ∈ propModelClosedSet D) :
    presheafPullbackUltrafunctor (OrderHom.ofClass σ) x ∈ propModelClosedSet C := by
  rcases hx with ⟨φ, rfl⟩; exact ⟨φ.comp σ, OrderHom.ext _ _ (funext fun _ ↦ rfl)⟩

/-- Contravariant propositional model functor $\mathrm{Mod} : \mathbf{DL}^{\mathrm{op}} \to
\mathbf{UltPos}$. -/
noncomputable def modFunctor : BddDistLat.{u}ᵒᵖ ⥤ UltPos.{u} where
  obj D := UltPos.of (BoundedLatticeHom D.unop TwoPoset.{u})
  map f := ⟨modMap f.unop.hom⟩; map_id _ := rfl; map_comp _ _ := rfl
@[simp, grind =] theorem modFunctor_obj (D : BddDistLat.{u}ᵒᵖ) :
    modFunctor.obj D = UltPos.of (BoundedLatticeHom D.unop TwoPoset.{u}) := rfl
@[simp, grind =] theorem modFunctor_map_hom {C D : BddDistLat.{u}ᵒᵖ} (f : C ⟶ D) :
    (modFunctor.map f).hom = modMap f.unop.hom := rfl
@[grind =] theorem modFunctor_map_apply {C D : BddDistLat.{u}ᵒᵖ} (f : C ⟶ D)
    (x : BoundedLatticeHom C.unop TwoPoset.{u}) : modFunctor.map f x = x.comp f.unop.hom := rfl

/-- `modFunctor` preserves and reflects the pointwise order on bounded distributive lattice
morphisms, via prime-ideal completeness of propositional logic. -/
@[simp, grind =] theorem modFunctor_map_le_iff {C D : BddDistLat.{u}ᵒᵖ} {f g : C ⟶ D} :
    modFunctor.map f ≤ modFunctor.map g ↔ f.unop ≤ g.unop := by
  refine ⟨fun h d ↦ ?_, fun h (x : BoundedLatticeHom C.unop TwoPoset.{u}) ↦
    boundedLatticeHom_le_def.mpr fun d ↦ OrderHomClass.mono x (h d)⟩
  by_contra hnot
  obtain ⟨J, hJ, hgd, hfd⟩ := exists_isPrime_ideal_mem_notMem_of_not_le hnot
  let x : BoundedLatticeHom C.unop TwoPoset.{u} := @toBoundedLatticeHomTwo C.unop _ _ J hJ
  have hle : x (f.unop d) ≤ x (g.unop d) := boundedLatticeHom_le_def.mp (h x) d
  have hf : x (f.unop d) = ⊤ :=
    (@toBoundedLatticeHomTwo_apply_eq_top_iff C.unop _ _ J hJ (f.unop d)).mpr hfd
  have hg : x (g.unop d) = ⊥ :=
    (@toBoundedLatticeHomTwo_apply_eq_bot_iff C.unop _ _ J hJ (g.unop d)).mpr hgd
  exact top_ne_bot (TwoPoset.le_bot_iff.mp (hg ▸ hf ▸ hle))

end PropositionalModels

/-! ### Points of coherent locales $\mathrm{pt}(L)$ -/

section CoherentLocalePoints

/-- Pointwise partial order on `FrameHom A B` coinciding with `FrameHom.instPartialOrder`. -/
abbrev instPartialOrderFrameHom {A B : Type*} [CompleteLattice A] [CompleteLattice B] :
    PartialOrder (FrameHom A B) := inferInstance
@[scoped simp, scoped grind =] theorem frameHom_coe_le_coe {A B : Type*} [CompleteLattice A]
    [CompleteLattice B] {f g : FrameHom A B} : (f : A → B) ≤ g ↔ f ≤ g := Iff.rfl
@[scoped simp, scoped grind =] theorem frameHom_coe_lt_coe {A B : Type*} [CompleteLattice A]
    [CompleteLattice B] {f g : FrameHom A B} : (f : A → B) < g ↔ f < g := Iff.rfl
/-- Pointwise characterization of `≤` on `FrameHom A B`. -/
theorem frameHom_le_def {A B : Type*} [CompleteLattice A] [CompleteLattice B]
    {f g : FrameHom A B} : f ≤ g ↔ ∀ a, f a ≤ g a := Iff.rfl

/-- Canonical order isomorphism identifying `Locale.PT A` with `FrameHom A TwoPoset.{u}`. -/
noncomputable def localePtOrderIsoFrameHomTwo (A : Type*) [Order.Frame A] :
    Locale.PT A ≃o FrameHom A TwoPoset.{u} where
  toFun ξ :=
    { toFun := fun u ↦
        let _ : Decidable (ξ u) := Classical.propDecidable (ξ u)
        if ξ u then ⊤ else ⊥
      map_inf' := fun a b ↦ by
        classical
        have hinf : ξ (a ⊓ b) ↔ ξ a ∧ ξ b := by rw [map_inf]; rfl
        change (if ξ (a ⊓ b) then (⊤ : TwoPoset.{u}) else ⊥) =
          (if ξ a then ⊤ else ⊥) ⊓ (if ξ b then ⊤ else ⊥)
        rw [hinf]; by_cases ha : ξ a <;> by_cases hb : ξ b <;> simp [ha, hb]
      map_top' := by
        classical
        have h : ξ ⊤ := (map_top ξ).symm ▸ trivial
        change (if ξ ⊤ then (⊤ : TwoPoset.{u}) else ⊥) = ⊤; simp [h]
      map_sSup' := fun S ↦ by
        classical
        change (if ξ (sSup S) then (⊤ : TwoPoset.{u}) else ⊥) =
          sSup ((fun u ↦ if ξ u then ⊤ else ⊥) '' S)
        rw [twoPoset_eq_iff_eq_top_iff, TwoPoset.sSup_eq_top_iff, Set.mem_image]
        by_cases h : ξ (sSup S)
        · simp only [h, ↓reduceIte, true_iff]; rw [map_sSup, sSup_Prop_eq] at h
          simp only [Set.mem_image, exists_exists_and_eq_and] at h
          obtain ⟨u, huS, hξu⟩ := h; exact ⟨u, huS, by simp [hξu]⟩
        · simp only [h, ↓reduceIte, bot_ne_top, false_iff, not_exists, not_and]
          intro u huS htop; have hξu : ξ u := by by_contra hnu; simp [hnu] at htop
          exact h (OrderHomClass.mono ξ (le_sSup huS) hξu) }
  invFun x :=
    { toFun := fun u ↦ x u = ⊤
      map_inf' := fun a b ↦ propext <| by
        change x (a ⊓ b) = ⊤ ↔ x a = ⊤ ∧ x b = ⊤; rw [map_inf, twoPoset_inf_eq_top_iff]
      map_top' := eq_true (map_top x)
      map_sSup' := fun S ↦ propext <| by
        rw [map_sSup, TwoPoset.sSup_eq_top_iff, sSup_Prop_eq]
        simp only [Set.mem_image, exists_exists_and_eq_and] }
  left_inv ξ := FrameHom.ext fun u ↦ propext <| by
    classical
    change (if ξ u then (⊤ : TwoPoset.{u}) else ⊥) = ⊤ ↔ ξ u
    by_cases h : ξ u <;> simp [h]
  right_inv x := FrameHom.ext fun u ↦ by
    dsimp only [FrameHom.coe_mk, InfTopHom.coe_mk, InfHom.coe_mk]
    split_ifs with ht
    · exact ht.symm
    · exact (TwoPoset.ne_top_iff.mp ht).symm
  map_rel_iff' {ξ₁ ξ₂} := ⟨fun h u hξ₁ ↦ by
      classical
      have hle : (if ξ₁ u then (⊤ : TwoPoset.{u}) else ⊥) ≤ if ξ₂ u then ⊤ else ⊥ := h u
      by_cases hξ₂ : ξ₂ u
      · exact hξ₂
      · simp [hξ₁, hξ₂] at hle,
    fun h u ↦ by
      classical
      change (if ξ₁ u then (⊤ : TwoPoset.{u}) else ⊥) ≤ if ξ₂ u then ⊤ else ⊥
      by_cases hξ₁ : ξ₁ u
      · have hξ₂ : ξ₂ u := h u hξ₁; simp [hξ₁, hξ₂]
      · simp [hξ₁]⟩
@[simp, grind =] theorem localePtOrderIsoFrameHomTwo_apply_eq_top_iff {A : Type*} [Order.Frame A]
    (ξ : Locale.PT A) (u : A) : localePtOrderIsoFrameHomTwo.{u} A ξ u = ⊤ ↔ ξ u := by
  classical
  change (if ξ u then (⊤ : TwoPoset.{u}) else ⊥) = ⊤ ↔ ξ u
  by_cases h : ξ u <;> simp [h]
@[simp, grind =] theorem localePtOrderIsoFrameHomTwo_apply_eq_bot_iff {A : Type*} [Order.Frame A]
    (ξ : Locale.PT A) (u : A) : localePtOrderIsoFrameHomTwo.{u} A ξ u = ⊥ ↔ ¬ ξ u := by
  rw [TwoPoset.eq_bot_iff_ne_top, ne_eq, localePtOrderIsoFrameHomTwo_apply_eq_top_iff]
@[simp, grind =] theorem localePtOrderIsoFrameHomTwo_symm_apply {A : Type*} [Order.Frame A]
    (x : FrameHom A TwoPoset.{u}) (u : A) :
    (localePtOrderIsoFrameHomTwo.{u} A).symm x u ↔ x u = ⊤ := Iff.rfl
private lemma iSup₂_twoPoset_eq_top_iff {ι : Sort*} {p : ι → Prop} {g : ι → TwoPoset.{u}} :
    (⨆ (i : ι) (_ : p i), g i) = ⊤ ↔ ∃ i : ι, p i ∧ g i = ⊤ := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hpi, hgi⟩ ↦
    top_unique (hgi.ge.trans (le_iSup₂ (f := fun (i : ι) (_ : p i) ↦ g i) i hpi))⟩
  by_contra! hnot
  exact top_ne_bot (h ▸ TwoPoset.le_bot_iff.mp
    (iSup₂_le fun i hpi ↦ (TwoPoset.ne_top_iff.mp (hnot i hpi)).le))
private lemma idealMod_map_inf {D : Type u} [DistribLattice D] [BoundedOrder D]
    (m : BoundedLatticeHom D TwoPoset.{u}) (I J : Order.Ideal D) :
    (⨆ p ∈ I ⊓ J, m p) = (⨆ p ∈ I, m p) ⊓ (⨆ p ∈ J, m p) := by
  rw [twoPoset_eq_iff_eq_top_iff, twoPoset_inf_eq_top_iff, iSup₂_twoPoset_eq_top_iff,
    iSup₂_twoPoset_eq_top_iff, iSup₂_twoPoset_eq_top_iff]
  refine ⟨fun ⟨p, ⟨hpI, hpJ⟩, hmp⟩ ↦ ⟨⟨p, hpI, hmp⟩, ⟨p, hpJ, hmp⟩⟩,
    fun ⟨⟨p, hpI, hmp⟩, ⟨q, hqJ, hmq⟩⟩ ↦
      ⟨p ⊓ q, ⟨I.lower inf_le_left hpI, J.lower inf_le_right hqJ⟩,
        by rw [map_inf, hmp, hmq, top_inf_eq]⟩⟩
private lemma idealMod_map_top {D : Type u} [DistribLattice D] [BoundedOrder D]
    (m : BoundedLatticeHom D TwoPoset.{u}) : (⨆ p ∈ (⊤ : Order.Ideal D), m p) = ⊤ :=
  top_unique <| (map_top m).ge.trans <|
    le_iSup₂ (f := fun (p : D) (_ : p ∈ (⊤ : Order.Ideal D)) ↦ m p) ⊤ trivial
private lemma idealMod_map_sSup {D : Type u} [DistribLattice D] [BoundedOrder D]
    (m : BoundedLatticeHom D TwoPoset.{u}) (S : Set (Order.Ideal D)) :
    (⨆ p ∈ sSup S, m p) = sSup ((fun I : Order.Ideal D ↦ ⨆ p ∈ I, m p) '' S) := by
  let mProp : BoundedLatticeHom D Prop :=
    { toFun := fun p ↦ m p = ⊤,
      map_sup' := fun a b ↦ propext <| by
        change m (a ⊔ b) = ⊤ ↔ m a = ⊤ ∨ m b = ⊤; rw [map_sup, TwoPoset.sup_eq_top_iff],
      map_inf' := fun a b ↦ propext <| by
        change m (a ⊓ b) = ⊤ ↔ m a = ⊤ ∧ m b = ⊤; rw [map_inf, twoPoset_inf_eq_top_iff],
      map_top' := eq_true (map_top m), map_bot' := eq_false (map_bot m ▸ bot_ne_top) }
  let ξ : Locale.PT (Order.Ideal D) := (idealPtOrderIsoModProp D).symm mProp
  have hξ : ∀ I : Order.Ideal D, (⨆ p ∈ I, m p) = ⊤ ↔ ξ I := fun _ ↦ iSup₂_twoPoset_eq_top_iff
  rw [twoPoset_eq_iff_eq_top_iff, hξ (sSup S), map_sSup, sSup_Prop_eq, TwoPoset.sSup_eq_top_iff]
  simp only [Set.mem_image, exists_exists_and_eq_and, hξ]
private lemma compactMod_map_inf {L : Type u} [Order.Frame L] [Order.IsCoherentFrame L]
    (m : BoundedLatticeHom (Order.CompactElements L) TwoPoset.{u}) (a b : L) :
    (⨆ (k : Order.CompactElements L) (_ : (k : L) ≤ a ⊓ b), m k) =
      (⨆ (k : Order.CompactElements L) (_ : (k : L) ≤ a), m k) ⊓
        (⨆ (k : Order.CompactElements L) (_ : (k : L) ≤ b), m k) := by
  rw [twoPoset_eq_iff_eq_top_iff, twoPoset_inf_eq_top_iff, iSup₂_twoPoset_eq_top_iff,
    iSup₂_twoPoset_eq_top_iff, iSup₂_twoPoset_eq_top_iff]
  refine ⟨fun ⟨k, hkab, hmk⟩ ↦ ⟨⟨k, hkab.trans inf_le_left, hmk⟩,
    ⟨k, hkab.trans inf_le_right, hmk⟩⟩, fun ⟨⟨k₁, hk₁, hm₁⟩, ⟨k₂, hk₂, hm₂⟩⟩ ↦ ?_⟩
  exact ⟨k₁ ⊓ k₂, (Order.CompactElements.coe_inf k₁ k₂).symm ▸ inf_le_inf hk₁ hk₂,
    by rw [map_inf, hm₁, hm₂, top_inf_eq]⟩
private lemma compactMod_map_top {L : Type u} [Order.Frame L] [Order.IsCoherentFrame L]
    (m : BoundedLatticeHom (Order.CompactElements L) TwoPoset.{u}) :
    (⨆ (k : Order.CompactElements L) (_ : (k : L) ≤ ⊤), m k) = ⊤ :=
  top_unique <| (map_top m).ge.trans <|
    le_iSup₂ (f := fun (k : Order.CompactElements L) (_ : (k : L) ≤ ⊤) ↦ m k) ⊤ le_top
private lemma compactMod_map_sSup {L : Type u} [Order.Frame L] [Order.IsCoherentFrame L]
    (m : BoundedLatticeHom (Order.CompactElements L) TwoPoset.{u}) (S : Set L) :
    (⨆ (k : Order.CompactElements L) (_ : (k : L) ≤ sSup S), m k) =
      sSup ((fun u ↦ ⨆ (k : Order.CompactElements L) (_ : (k : L) ≤ u), m k) '' S) := by
  let e : FrameHom L (Order.Ideal (Order.CompactElements L)) :=
    Order.CoherentFrame.orderIsoIdealCompact L
  have h1 := idealMod_map_sSup m (e '' S)
  rwa [← map_sSup e S, Set.image_image] at h1

/-- Canonical order isomorphism identifying points `FrameHom L TwoPoset.{u}` of a coherent frame
`L` with models `BoundedLatticeHom (Order.CompactElements L) TwoPoset.{u}` of its compact
elements. -/
noncomputable def coherentFrameHomTwoOrderIsoCompactMod (L : Type u) [Order.Frame L]
    [Order.IsCoherentFrame L] :
    FrameHom L TwoPoset.{u} ≃o BoundedLatticeHom (Order.CompactElements L) TwoPoset.{u} where
  toFun x :=
    { toFun := fun k ↦ x (k : L),
      map_sup' := fun a b ↦ by rw [Order.CompactElements.coe_sup, map_sup],
      map_inf' := fun a b ↦ by rw [Order.CompactElements.coe_inf, map_inf],
      map_top' := by rw [Order.CompactElements.coe_top, map_top],
      map_bot' := by rw [Order.CompactElements.coe_bot, map_bot] }
  invFun m :=
    { toFun := fun u ↦ ⨆ (k : Order.CompactElements L) (_ : (k : L) ≤ u), m k,
      map_inf' := by exact compactMod_map_inf m, map_top' := by exact compactMod_map_top m,
      map_sSup' := by exact compactMod_map_sSup m }
  left_inv x := FrameHom.ext fun u ↦ by
    change (⨆ (k : Order.CompactElements L) (_ : (k : L) ≤ u), x (k : L)) = x u
    have hu : (⨆ (k : Order.CompactElements L) (_ : (k : L) ≤ u), (k : L)) = u :=
      (Order.CoherentFrame.orderIsoIdealCompact L).left_inv u
    conv_rhs => rw [← hu]
    rw [map_iSup₂]
  right_inv m := BoundedLatticeHom.ext fun k ↦
    le_antisymm (iSup₂_le fun _ hck ↦ OrderHomClass.mono m hck)
      (le_iSup₂ (f := fun (c : Order.CompactElements L) (_ : (c : L) ≤ (k : L)) ↦ m c) k le_rfl)
  map_rel_iff' {x y} := by
    refine ⟨fun h u ↦ ?_, fun h k ↦ h (k : L)⟩
    have hu : (⨆ (k : Order.CompactElements L) (_ : (k : L) ≤ u), (k : L)) = u :=
      (Order.CoherentFrame.orderIsoIdealCompact L).left_inv u
    rw [← hu, map_iSup₂, map_iSup₂]; exact iSup₂_mono fun k _ ↦ boundedLatticeHom_le_def.mp h k
@[simp, grind =] theorem coherentFrameHomTwoOrderIsoCompactMod_apply (L : Type u) [Order.Frame L]
    [Order.IsCoherentFrame L] (x : FrameHom L TwoPoset.{u}) (k : Order.CompactElements L) :
    coherentFrameHomTwoOrderIsoCompactMod L x k = x (k : L) := rfl
@[simp, grind =] theorem coherentFrameHomTwoOrderIsoCompactMod_symm_apply (L : Type u)
    [Order.Frame L] [Order.IsCoherentFrame L]
    (m : BoundedLatticeHom (Order.CompactElements L) TwoPoset.{u}) (u : L) :
    (coherentFrameHomTwoOrderIsoCompactMod L).symm m u =
      ⨆ (k : Order.CompactElements L) (_ : (k : L) ≤ u), m k := rfl

/-- Ultraposet structure on points `FrameHom L TwoPoset.{u}` of a coherent frame `L`, transported
along `coherentFrameHomTwoOrderIsoCompactMod L`. -/
noncomputable instance instUltraposetFrameHomTwo {L : Type u} [Order.Frame L]
    [Order.IsCoherentFrame L] : Ultraposet (FrameHom L TwoPoset.{u}) where
  ultraprod f μ := (coherentFrameHomTwoOrderIsoCompactMod L).symm
    (Ultraposet.ultraprod (coherentFrameHomTwoOrderIsoCompactMod L ∘ f) μ)
  ultraprod_mono hfg μ := (coherentFrameHomTwoOrderIsoCompactMod L).symm.monotone
    (Ultraposet.ultraprod_mono
      (fun s ↦ (coherentFrameHomTwoOrderIsoCompactMod L).monotone (hfg s)) μ)
  ultraprod_pure f s := by
    rw [Ultraposet.ultraprod_pure]
    exact (coherentFrameHomTwoOrderIsoCompactMod L).symm_apply_apply (f s)
  ultraprod_kleisliPair_le f μ ν := by
    refine ((coherentFrameHomTwoOrderIsoCompactMod L).symm.monotone
      (Ultraposet.ultraprod_kleisliPair_le
        (coherentFrameHomTwoOrderIsoCompactMod L ∘ f) μ ν)).trans_eq ?_
    simp only [Function.comp_def, OrderIso.apply_symm_apply]
  ultraprod_map_of_injective {_ _} f {_} hi ν := by
    rw [Ultraposet.ultraprod_map_of_injective
      (coherentFrameHomTwoOrderIsoCompactMod L ∘ f) hi ν]; rfl
/-- Evaluation of the ultraproduct of points of a coherent frame `L` at `u : L`. -/
theorem frameHomTwo_ultraprod_apply {L S : Type u} [Order.Frame L] [Order.IsCoherentFrame L]
    (f : S → FrameHom L TwoPoset.{u}) (μ : Ultrafilter S) (u : L) :
    (Ultraposet.ultraprod f μ) u = ⨆ (k : Order.CompactElements L) (_ : (k : L) ≤ u),
      Ultraposet.ultraprod (fun s ↦ f s (k : L)) μ := rfl
/-- On any compact open `c : L`, the ultraproduct of points evaluates pointwise:
$\langle f, \mu \rangle(c) = \langle s \mapsto f(s)(c), \mu \rangle$. -/
@[simp, grind =] theorem frameHomTwo_ultraprod_apply_of_isCompactElement {L S : Type u}
    [Order.Frame L] [Order.IsCoherentFrame L] (f : S → FrameHom L TwoPoset.{u})
    (μ : Ultrafilter S) {c : L} (hc : IsCompactElement c) :
    (Ultraposet.ultraprod f μ) c = Ultraposet.ultraprod (fun s ↦ f s c) μ := by
  rw [frameHomTwo_ultraprod_apply]
  refine le_antisymm
    (iSup₂_le fun k hkc ↦ Ultraposet.ultraprod_mono (fun s ↦ OrderHomClass.mono (f s) hkc) μ) ?_
  exact le_iSup₂ (f := fun (k : Order.CompactElements L) (_ : (k : L) ≤ c) ↦
    Ultraposet.ultraprod (fun s ↦ f s (k : L)) μ) (.ofIsCompactElement c hc) le_rfl

/-- Canonical ultraposet isomorphism between `FrameHom L TwoPoset.{u}` and
`BoundedLatticeHom (Order.CompactElements L) TwoPoset.{u}` for a coherent frame `L`. -/
noncomputable def coherentFrameHomTwoUltraposetIsoCompactMod (L : Type u) [Order.Frame L]
    [Order.IsCoherentFrame L] :
    UltraposetIso (FrameHom L TwoPoset.{u})
      (BoundedLatticeHom (Order.CompactElements L) TwoPoset.{u}) where
  toOrderIso := coherentFrameHomTwoOrderIsoCompactMod L
  map_ultraprod' _ _ := (coherentFrameHomTwoOrderIsoCompactMod L).apply_symm_apply _
@[simp, grind =] theorem coherentFrameHomTwoUltraposetIsoCompactMod_apply (L : Type u)
    [Order.Frame L] [Order.IsCoherentFrame L] (x : FrameHom L TwoPoset.{u})
    (k : Order.CompactElements L) :
    coherentFrameHomTwoUltraposetIsoCompactMod L x k = x (k : L) := rfl
/-- The ultraposet of points of every coherent locale is isomorphic to a closed subposet of a
presheaf ultraposet $[D, \mathbf{2}]$. -/
noncomputable def ptCoherentUltraposetIsoClosedSet (L : Type u) [Order.Frame L]
    [Order.IsCoherentFrame L] :
    UltraposetIso (FrameHom L TwoPoset.{u}) (propModelClosedSet (Order.CompactElements L)) :=
  (coherentFrameHomTwoUltraposetIsoCompactMod L).trans
    (propModelUltraposetIso (Order.CompactElements L))

private lemma ideal_eq_biSup_principal {D : Type u} [SemilatticeSup D] [OrderBot D]
    (I : Order.Ideal D) : I = ⨆ p ∈ I, Order.Ideal.principal p :=
  le_antisymm
    (fun _ hp ↦ Order.Ideal.mem_of_mem_of_le Order.Ideal.mem_principal_self
      (le_biSup (fun q ↦ Order.Ideal.principal q) hp))
    (iSup₂_le fun _ hp ↦ Order.Ideal.principal_le_iff.mpr hp)
private lemma ideal_principal_sup {D : Type u} [SemilatticeSup D] [OrderBot D] (p q : D) :
    Order.Ideal.principal (p ⊔ q) = Order.Ideal.principal p ⊔ Order.Ideal.principal q :=
  le_antisymm
    (Order.Ideal.principal_le_iff.mpr <| Order.Ideal.sup_mem
      (Order.Ideal.mem_of_mem_of_le Order.Ideal.mem_principal_self le_sup_left)
      (Order.Ideal.mem_of_mem_of_le Order.Ideal.mem_principal_self le_sup_right))
    (sup_le (Order.Ideal.principal_le_iff.mpr (Order.Ideal.mem_principal.mpr le_sup_left))
      (Order.Ideal.principal_le_iff.mpr (Order.Ideal.mem_principal.mpr le_sup_right)))

/-- Canonical ultraposet isomorphism $\mathrm{pt}(\mathrm{Idl}(D)) \cong \mathrm{Mod}(D)$ sending
$x : \mathrm{Idl}(D) \to \mathbf{2}$ to $p \mapsto x(\downarrow p)$ and $m : D \to \mathbf{2}$ to
$I \mapsto \bigvee_{p \in I} m(p)$. -/
noncomputable def ptIdealUltraposetIso (D : Type u) [DistribLattice D] [BoundedOrder D] :
    UltraposetIso (FrameHom (Order.Ideal D) TwoPoset.{u})
      (BoundedLatticeHom D TwoPoset.{u}) where
  toOrderIso :=
    { toFun := fun x ↦
        { toFun := fun p ↦ x (Order.Ideal.principal p),
          map_sup' := fun p q ↦ by
            have hpq : Order.Ideal.principal (p ⊔ q) =
                Order.Ideal.principal p ⊔ Order.Ideal.principal q := by
              exact ideal_principal_sup p q
            rw [hpq, map_sup],
          map_inf' := fun p q ↦ by
            have hpq : Order.Ideal.principal (p ⊓ q) =
                Order.Ideal.principal p ⊓ Order.Ideal.principal q :=
              SetLike.ext fun _ ↦ le_inf_iff
            rw [hpq, map_inf],
          map_top' := by rw [Order.Ideal.principal_top, map_top],
          map_bot' := by rw [Order.Ideal.principal_bot, map_bot] },
      invFun := fun m ↦
        { toFun := fun I ↦ ⨆ p ∈ I, m p, map_inf' := by exact idealMod_map_inf m,
          map_top' := by exact idealMod_map_top m, map_sSup' := by exact idealMod_map_sSup m },
      left_inv := fun x ↦ FrameHom.ext fun I ↦ by
        change (⨆ p ∈ I, x (Order.Ideal.principal p)) = x I
        have hI : I = ⨆ p ∈ I, Order.Ideal.principal p := by exact ideal_eq_biSup_principal I
        conv_rhs => rw [hI]
        rw [map_iSup₂],
      right_inv := fun m ↦ BoundedLatticeHom.ext fun p ↦ by
        change (⨆ q ∈ Order.Ideal.principal p, m q) = m p; simp only [Order.Ideal.mem_principal]
        exact le_antisymm (iSup₂_le fun q hqp ↦ OrderHomClass.mono m hqp)
          (le_iSup₂ (f := fun (q : D) (_ : q ≤ p) ↦ m q) p le_rfl),
      map_rel_iff' := fun {x y} ↦ by
        refine ⟨fun h I ↦ ?_, fun h ↦ boundedLatticeHom_le_def.mpr fun p ↦
          h (Order.Ideal.principal p)⟩
        have hI : I = ⨆ p ∈ I, Order.Ideal.principal p := by exact ideal_eq_biSup_principal I
        rw [hI, map_iSup₂, map_iSup₂]
        exact iSup₂_mono fun p _ ↦ boundedLatticeHom_le_def.mp h p }
  map_ultraprod' f μ := BoundedLatticeHom.ext fun p ↦
    frameHomTwo_ultraprod_apply_of_isCompactElement f μ (Order.Ideal.isCompactElement_principal p)
@[simp, grind =] theorem ptIdealUltraposetIso_apply {D : Type u} [DistribLattice D]
    [BoundedOrder D] (x : FrameHom (Order.Ideal D) TwoPoset.{u}) (p : D) :
    ptIdealUltraposetIso D x p = x (Order.Ideal.principal p) := rfl
@[simp, grind =] theorem ptIdealUltraposetIso_symm_apply {D : Type u} [DistribLattice D]
    [BoundedOrder D] (m : BoundedLatticeHom D TwoPoset.{u}) (I : Order.Ideal D) :
    (ptIdealUltraposetIso D).symm m I = ⨆ p ∈ I, m p := rfl

/-- Pushforward of coherent-locale points along an inverse-image frame homomorphism
$g : L_2 \to L_1$ defines a left ultrafunctor $\mathrm{pt}(g) : \mathrm{pt}(L_1) \to
\mathrm{pt}(L_2)$. -/
noncomputable def ptMap {L₁ L₂ : Type u} [Order.Frame L₁] [Order.IsCoherentFrame L₁]
    [Order.Frame L₂] [Order.IsCoherentFrame L₂] (g : FrameHom L₂ L₁) :
    LeftUltrafunctor (FrameHom L₁ TwoPoset.{u}) (FrameHom L₂ TwoPoset.{u}) where
  toFun x := x.comp g; monotone' _ _ h u := h (g u)
  map_ultraprod_le' {S} f μ := by
    rw [← (coherentFrameHomTwoOrderIsoCompactMod L₂).map_rel_iff]
    refine boundedLatticeHom_le_def.mpr fun k ↦ ?_
    change (Ultraposet.ultraprod f μ) (g (k : L₂)) ≤
      (Ultraposet.ultraprod (fun s ↦ (f s).comp g) μ) (k : L₂)
    have hlhs : (Ultraposet.ultraprod f μ) (g (k : L₂)) =
        ⨆ (c : Order.CompactElements L₁) (_ : (c : L₁) ≤ g (k : L₂)),
          ⨆ A ∈ (μ : Filter S), ⨅ s ∈ A, f s (c : L₁) := by
      rw [frameHomTwo_ultraprod_apply]; rfl
    have hg : g (k : L₂) = ⨆ (c : Order.CompactElements L₁) (_ : (c : L₁) ≤ g (k : L₂)),
        (c : L₁) := ((Order.CoherentFrame.orderIsoIdealCompact L₁).left_inv (g (k : L₂))).symm
    have hrhs : (Ultraposet.ultraprod (fun s ↦ (f s).comp g) μ) (k : L₂) =
        ⨆ A ∈ (μ : Filter S), ⨅ s ∈ A,
          ⨆ (c : Order.CompactElements L₁) (_ : (c : L₁) ≤ g (k : L₂)), f s (c : L₁) := by
      rw [frameHomTwo_ultraprod_apply_of_isCompactElement _ μ k.isCompactElement,
        TwoPoset.ultraprod_eq_canonical]
      refine iSup_congr fun A ↦ iSup_congr fun _ ↦ iInf_congr fun s ↦ iInf_congr fun _ ↦ ?_
      change f s (g (k : L₂)) = _; conv_lhs => rw [hg]
      rw [map_iSup₂]
    rw [hlhs, hrhs]
    exact iSup₂_le fun c hc ↦ iSup₂_mono fun A _ ↦ iInf₂_mono fun s _ ↦
      le_iSup₂ (f := fun (c' : Order.CompactElements L₁) (_ : (c' : L₁) ≤ g (k : L₂)) ↦
        f s (c' : L₁)) c hc
theorem ptMap_def {L₁ L₂ : Type u} [Order.Frame L₁] [Order.IsCoherentFrame L₁]
    [Order.Frame L₂] [Order.IsCoherentFrame L₂] (g : FrameHom L₂ L₁)
    (x : FrameHom L₁ TwoPoset.{u}) : ptMap g x = x.comp g := rfl
@[simp, grind =] theorem ptMap_apply {L₁ L₂ : Type u} [Order.Frame L₁] [Order.IsCoherentFrame L₁]
    [Order.Frame L₂] [Order.IsCoherentFrame L₂] (g : FrameHom L₂ L₁)
    (x : FrameHom L₁ TwoPoset.{u}) (u : L₂) : ptMap g x u = x (g u) := rfl

/-- Covariant point functor $\mathrm{pt} : \mathbf{CLoc} \to \mathbf{UltLPos}$ on coherent
locales. -/
noncomputable def ptFunctor : CoherentLocale.{u} ⥤ UltLPos.{u} where
  obj L := UltLPos.of (FrameHom L TwoPoset.{u})
  map f := ⟨ptMap f.unopHom⟩; map_id _ := rfl; map_comp _ _ := rfl
@[simp, grind =] theorem ptFunctor_obj (L : CoherentLocale.{u}) :
    ptFunctor.obj L = UltLPos.of (FrameHom L TwoPoset.{u}) := rfl
@[simp, grind =] theorem ptFunctor_map_hom {L₁ L₂ : CoherentLocale.{u}} (f : L₁ ⟶ L₂) :
    (ptFunctor.map f).hom = ptMap f.unopHom := rfl
@[grind =] theorem ptFunctor_map_apply {L₁ L₂ : CoherentLocale.{u}} (f : L₁ ⟶ L₂)
    (x : FrameHom L₁ TwoPoset.{u}) : ptFunctor.map f x = x.comp f.unopHom := rfl

/-- `ptFunctor` preserves and reflects the specialization order on coherent locale morphisms. -/
@[simp, grind =] theorem ptFunctor_map_le_iff {L₁ L₂ : CoherentLocale.{u}} {f g : L₁ ⟶ L₂} :
    ptFunctor.map f ≤ ptFunctor.map g ↔ f ≤ g := by
  refine ⟨fun h u ↦ ?_, fun h (x : FrameHom L₁ TwoPoset.{u}) u ↦ OrderHomClass.mono x (h u)⟩
  rw [← (Order.CoherentFrame.orderIsoIdealCompact L₁).map_rel_iff]; intro c hc; by_contra hcnot
  have hmem : c ∉ ((Order.CoherentFrame.orderIsoIdealCompact L₁ (g.unopHom u) :
      Order.Ideal (Order.CompactElements L₁)) : Set (Order.CompactElements L₁)) := hcnot
  rw [coe_eq_biInter_isPrime, Set.mem_iInter₂] at hmem; push Not at hmem
  obtain ⟨J, ⟨hJprime, hgJ⟩, hcJ⟩ := hmem
  let m : BoundedLatticeHom (Order.CompactElements L₁) TwoPoset.{u} :=
    @toBoundedLatticeHomTwo (Order.CompactElements L₁) _ _ J hJprime
  let x : FrameHom L₁ TwoPoset.{u} := (coherentFrameHomTwoOrderIsoCompactMod L₁).symm m
  have hle : x (f.unopHom u) ≤ x (g.unopHom u) := h x u
  have hmc : m c = ⊤ :=
    (@toBoundedLatticeHomTwo_apply_eq_top_iff (Order.CompactElements L₁) _ _ J hJprime c).mpr hcJ
  have hf : x (f.unopHom u) = ⊤ := top_unique <| hmc.ge.trans (le_iSup₂
    (f := fun (k : Order.CompactElements L₁) (_ : (k : L₁) ≤ f.unopHom u) ↦ m k)
    c (Order.CoherentFrame.mem_orderIsoIdealCompact_iff.mp hc))
  have hg : x (g.unopHom u) ≤ ⊥ := iSup₂_le fun k hk ↦ by
    have hkJ : k ∈ J := hgJ (Order.CoherentFrame.mem_orderIsoIdealCompact_iff.mpr hk)
    exact ((@toBoundedLatticeHomTwo_apply_eq_bot_iff (Order.CompactElements L₁) _ _ J hJprime
      k).mpr hkJ).le
  exact top_ne_bot (TwoPoset.le_bot_iff.mp ((hf ▸ hle).trans hg))

/-- Natural isomorphism $\mathrm{Idl} \mathbin{\fatsemi} \mathrm{pt} \cong
\mathrm{Mod} \mathbin{\fatsemi} U$ across $\mathbf{DL}^{\mathrm{op}} \to \mathbf{UltLPos}$. -/
noncomputable def idlFunctorPtIsoMod :
    idlFunctor.{u} ⋙ ptFunctor.{u} ≅ modFunctor.{u} ⋙ ultPosToUltLPos.{u} :=
  NatIso.ofComponents
    (fun D ↦ UltLPos.isoOfUltraposetIso (ptIdealUltraposetIso D.unop))
    (fun {C D} f ↦ UltLPos.ext fun (x : FrameHom (Order.Ideal C.unop) TwoPoset.{u}) ↦ by
      change ptIdealUltraposetIso D.unop (x.comp (idealMapFrameHom f.unop.hom)) =
        (ptIdealUltraposetIso C.unop x).comp f.unop.hom
      ext d
      simp only [BoundedLatticeHom.comp_apply, ptIdealUltraposetIso_apply,
        FrameHom.comp_apply, idealMapFrameHom_principal])
@[grind =] theorem idlFunctorPtIsoMod_hom_app_apply (D : BddDistLat.{u}ᵒᵖ)
    (x : FrameHom (Order.Ideal D.unop) TwoPoset.{u}) :
    idlFunctorPtIsoMod.hom.app D x = ptIdealUltraposetIso D.unop x := rfl
@[grind =] theorem idlFunctorPtIsoMod_inv_app_apply (D : BddDistLat.{u}ᵒᵖ)
    (m : BoundedLatticeHom D.unop TwoPoset.{u}) :
    idlFunctorPtIsoMod.inv.app D m = (ptIdealUltraposetIso D.unop).symm m := rfl

end CoherentLocalePoints

end Papers.arxiv_2304_10956
