module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takahiro Yamada, "Wright's Strict
   Finitistic Logic in the Classical Metatheory: The Propositional Case", arXiv:2301.12070 (v1),
   https://arxiv.org/abs/2301.12070, DOI: https://doi.org/10.1007/s10992-022-09698-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.Kripke
public import Papers.arxiv_2301_12070.KripkeSemantics

import PaperLib.Logic.Intuitionistic.Disjunction
import PaperLib.Logic.Intuitionistic.TreeUnravel

/-!
# Generation Structures $\mathcal{G}$, Intuitionistic Transformation $\mathcal{J}$,
  and $\mathrm{IPC}$ Completeness

Formalization of the second part of Section 2.5 of Yamada (2023): finite strict finitistic models
realized over an ambient node universe (`EmbeddedSFModel`), the generation partial order,
generation structures $\mathcal{G}$ (`GStructure`), generation forcing $\Vvdash_G$
(`GStructure.ForcesGen`), persistence and prevalence in generation, intuitionistic
finite-verification models $\mathcal{J}$ (`JModel`), the bidirectional $G \leftrightarrow J$
transformations (`GStructure.toJModel`, `JModel.toGStructure`), completeness of generation validity
for $\mathrm{IPC}$, and concrete two-generation and non-shared-root witnesses.

## Main declarations

- `Papers.arxiv_2301_12070.EmbeddedSFModel`,
  `Papers.arxiv_2301_12070.EmbeddedSFModel.instPartialOrder`,
  `Papers.arxiv_2301_12070.EmbeddedSFModel.toSFModel`,
  `Papers.arxiv_2301_12070.EmbeddedSFModel.Forces`,
  `Papers.arxiv_2301_12070.EmbeddedSFModel.forces_toSFModel_iff`: finite strict finitistic
  models over a shared node universe under the generation partial order, with their `SFModel`
  realization.
- `Papers.arxiv_2301_12070.GStructure`,
  `Papers.arxiv_2301_12070.GStructure.HasSharedRoot`,
  `Papers.arxiv_2301_12070.GStructure.ForcesGen`,
  `Papers.arxiv_2301_12070.GStructure.ForcesGen.mono`,
  `Papers.arxiv_2301_12070.GStructure.Valid`,
  `Papers.arxiv_2301_12070.GStructure.prevalent_forcesGen`,
  `Papers.arxiv_2301_12070.GStructure.forcesGen_root_imp_iff_exists`: generation structures,
  generation forcing, persistence, prevalence in generation, and implication assertibility.
- `Papers.arxiv_2301_12070.GStructure.twoGen`,
  `Papers.arxiv_2301_12070.GStructure.twoGen_not_mono_prevalent`,
  `Papers.arxiv_2301_12070.GStructure.nonSharedRoot`,
  `Papers.arxiv_2301_12070.GStructure.exists_forcesGen_root_not_valid`: concrete non-degenerate
  2-generation model separating generation validity from single-generation `SFModel` validity
  (and illustrating non-persistence of single-generation prevalence), and a non-shared-root
  witness.
- `Papers.arxiv_2301_12070.JModel`, `Papers.arxiv_2301_12070.GStructure.toJModel`,
  `Papers.arxiv_2301_12070.GStructure.forces_toJModel_iff`,
  `Papers.arxiv_2301_12070.JModel.toEmbeddedSFModel`,
  `Papers.arxiv_2301_12070.JModel.toGStructure`,
  `Papers.arxiv_2301_12070.JModel.forces_toGStructure_iff`: intuitionistic models with finite
  verification and the $G \leftrightarrow J$ correspondences.
- `Papers.arxiv_2301_12070.forall_gStructure_valid_iff_forall_toJModel_valid`,
  `Papers.arxiv_2301_12070.forall_toJModel_valid_iff_intProvable`,
  `Papers.arxiv_2301_12070.forall_gStructure_valid_iff_intProvable`,
  `Papers.arxiv_2301_12070.gStructure_valid_tfae`,
  `Papers.arxiv_2301_12070.forall_jModel_valid_iff_intProvable`: equivalence of universal
  validity across generation structures with $\mathrm{IPC}$ provability.

## Source correspondence

- `SF_Prop_26Dec2022.tex`:
  - Generation order, $\mathcal{G}$, and $\Vvdash_G$ persistence: `EmbeddedSFModel`,
    `EmbeddedSFModel.instPartialOrder`, `GStructure`, `GStructure.ForcesGen`,
    `GStructure.ForcesGen.mono`, `GStructure.Valid`.
  - Prevalence in generation: `GStructure.prevalent_forcesGen`.
  - `\label{corollary: Assertibility of implication in g-structure is validity}`:
    `GStructure.forcesGen_root_imp_iff_exists`, `GStructure.forcesGen_globalRoot_imp_iff_exists`,
    `GStructure.HasSharedRoot.forcesGen_root_imp_iff`.
  - $\mathcal{J}$ and `\label{proposition: G to J transformation}`: `JModel`,
    `GStructure.toJModel`, `GStructure.forces_toJModel_iff`.
  - `\label{proposition: J to G transformation}`: `JModel.toEmbeddedSFModel`,
    `JModel.toGStructure`, `JModel.forces_toGStructure_iff`.
  - `\label{proposition: Validity in G is IPC}`:
    `forall_gStructure_valid_iff_forall_toJModel_valid`,
    `forall_toJModel_valid_iff_intProvable`, `forall_gStructure_valid_iff_intProvable`,
    `gStructure_valid_tfae`, `forall_jModel_valid_iff_intProvable`.

## Formalization Notes

1. In Section 2.5, the generation order
   $W_1 \preceq W_2$ does not require $W_1$ and $W_2$ to share the same root node ($W_2$ may
   adjoin a new world strictly below $W_1$'s root). Consequently,
   $\Vvdash_G^V A \iff R_G, r_G \Vvdash_G A$ fails in general
   (`GStructure.exists_forcesGen_root_not_valid`);
   unconditionally one only has $\Vvdash_G^V A \iff \forall W \in \mathcal{U},\, W, r_W \Vvdash_G A$
   (`GStructure.valid_iff_forall_root_forces`), while global-root validity equivalence holds under
   `GStructure.HasSharedRoot` (`GStructure.HasSharedRoot.valid_iff_root_forces`). Both the $G \to J$
   correspondence (`GStructure.forces_toJModel_iff`, taking witness $r_W$) and the $\mathrm{IPC}$
   completeness theorem (`forall_gStructure_valid_iff_intProvable`) hold unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2301_12070

/-! ### Finite Strict Finitistic Models in an Ambient Universe and Generation Order -/

/-- A finite strict finitistic Kripke model realized over an ambient node universe `U : Type`.
The order relation `le` is required to hold only on `nodes` (`le_mem`) so equality of models does
not depend on values outside `nodes`. -/
structure EmbeddedSFModel (U : Type) : Type where
  /-- Finite set of worlds $K_W \subseteq U$. -/
  nodes : Finset U
  /-- Partial order $\le_W$ restricted to `nodes`. -/
  le : U → U → Prop
  /-- Ordering holds only between elements of `nodes`. -/
  le_mem : ∀ ⦃x y : U⦄, le x y → x ∈ nodes ∧ y ∈ nodes
  /-- Root node $r_W \in K_W$. -/
  root : U
  /-- The root belongs to `nodes`. -/
  root_mem : root ∈ nodes
  /-- Reflexivity of `le` on `nodes`. -/
  le_refl : ∀ x ∈ nodes, le x x
  /-- Transitivity of `le`. -/
  le_trans : ∀ ⦃x y z : U⦄, le x y → le y z → le x z
  /-- Antisymmetry of `le`. -/
  le_antisymm : ∀ ⦃x y : U⦄, le x y → le y x → x = y
  /-- Every node lies above `root`. -/
  root_le : ∀ x ∈ nodes, le root x
  /-- Frame tree-like property: any two nodes sharing an upper bound are comparable. -/
  tree_like : ∀ ⦃x x' y : U⦄, le x y → le x' y → le x x' ∨ le x' x
  /-- Propositional valuation $v_W : \mathbb{N} \to \mathcal{P}(K_W)$. -/
  val : ℕ → Finset U
  /-- Valuations are supported in `nodes`. -/
  val_subset : ∀ p : ℕ, val p ⊆ nodes
  /-- Persistence of `val` along `le`. -/
  val_mono : ∀ ⦃p : ℕ⦄ ⦃x y : U⦄, le x y → x ∈ val p → y ∈ val p
  /-- Finite verification condition: each node verifies at most finitely many variables. -/
  finite_verif : ∀ x ∈ nodes, {p : ℕ | x ∈ val p}.Finite
  /-- Atomic prevalence: any verified variable is eventually verified above every node. -/
  atomic_prevalent :
    ∀ p : ℕ, (∃ x ∈ nodes, x ∈ val p) → ∀ l ∈ nodes, ∃ l' ∈ nodes, le l l' ∧ l' ∈ val p

namespace EmbeddedSFModel

section Basic
variable {U : Type}

/-- Extensionality for `EmbeddedSFModel U`. -/
@[ext] theorem ext {W₁ W₂ : EmbeddedSFModel U}
    (hnodes : W₁.nodes = W₂.nodes)
    (hle : ∀ x y : U, W₁.le x y ↔ W₂.le x y)
    (hroot : W₁.root = W₂.root)
    (hval : ∀ p : ℕ, W₁.val p = W₂.val p) : W₁ = W₂ := by
  have hle_eq : W₁.le = W₂.le := funext fun x ↦ funext fun y ↦ propext (hle x y)
  have hval_eq : W₁.val = W₂.val := funext hval
  cases W₁
  cases W₂
  simp only at hnodes hle_eq hroot hval_eq
  subst hnodes hle_eq hroot hval_eq
  rfl

/-- Generation partial order on `EmbeddedSFModel U`: $W_1 \preceq W_2$ iff $K_{W_1} \subseteq
K_{W_2}$, the induced orders agree on $K_{W_1}$, and $v_{W_1}(p) \subseteq v_{W_2}(p)$ for all
variables $p$. -/
instance instPartialOrder (U : Type) : PartialOrder (EmbeddedSFModel U) where
  le W₁ W₂ :=
    W₁.nodes ⊆ W₂.nodes ∧
      (∀ x ∈ W₁.nodes, ∀ y ∈ W₁.nodes, W₁.le x y ↔ W₂.le x y) ∧
      (∀ p : ℕ, W₁.val p ⊆ W₂.val p)
  le_refl W := ⟨Finset.Subset.rfl, fun _ _ _ _ ↦ Iff.rfl, fun _ ↦ Finset.Subset.rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ :=
    ⟨h₁₂.1.trans h₂₃.1,
     fun x hx y hy ↦ (h₁₂.2.1 x hx y hy).trans (h₂₃.2.1 x (h₁₂.1 hx) y (h₁₂.1 hy)),
     fun p ↦ (h₁₂.2.2 p).trans (h₂₃.2.2 p)⟩
  le_antisymm W₁ W₂ h₁₂ h₂₁ := by
    have hnodes : W₁.nodes = W₂.nodes := Finset.Subset.antisymm h₁₂.1 h₂₁.1
    have hle : ∀ x y : U, W₁.le x y ↔ W₂.le x y := fun x y ↦
      ⟨fun h ↦ let ⟨hx, hy⟩ := W₁.le_mem h; (h₁₂.2.1 x hx y hy).mp h,
       fun h ↦ let ⟨hx, hy⟩ := W₂.le_mem h; (h₁₂.2.1 x (h₂₁.1 hx) y (h₂₁.1 hy)).mpr h⟩
    have hroot : W₁.root = W₂.root := by
      have h12 : W₁.le W₁.root W₂.root := W₁.root_le W₂.root (h₂₁.1 W₂.root_mem)
      have h21 : W₁.le W₂.root W₁.root :=
        (hle W₂.root W₁.root).mpr (W₂.root_le W₁.root (h₁₂.1 W₁.root_mem))
      exact W₁.le_antisymm h12 h21
    have hval : ∀ p : ℕ, W₁.val p = W₂.val p :=
      fun p ↦ Finset.Subset.antisymm (h₁₂.2.2 p) (h₂₁.2.2 p)
    exact ext hnodes hle hroot hval

/-- Definitional unfolding of the generation order on `EmbeddedSFModel U`. -/
lemma le_def (W₁ W₂ : EmbeddedSFModel U) :
    (W₁ ≤ W₂) =
      (W₁.nodes ⊆ W₂.nodes ∧
        (∀ x ∈ W₁.nodes, ∀ y ∈ W₁.nodes, W₁.le x y ↔ W₂.le x y) ∧
        (∀ p : ℕ, W₁.val p ⊆ W₂.val p)) := rfl

/-- Characterization of the generation order on `EmbeddedSFModel U`. -/
theorem le_iff {W₁ W₂ : EmbeddedSFModel U} :
    W₁ ≤ W₂ ↔
      W₁.nodes ⊆ W₂.nodes ∧
        (∀ x ∈ W₁.nodes, ∀ y ∈ W₁.nodes, W₁.le x y ↔ W₂.le x y) ∧
        (∀ p : ℕ, W₁.val p ⊆ W₂.val p) := Iff.rfl

/-- Partial order induced on the node subtype `W.nodes` by `W.le`. -/
@[instance_reducible] def nodePartialOrder (W : EmbeddedSFModel U) : PartialOrder W.nodes where
  le x y := W.le x.1 y.1
  le_refl x := W.le_refl x.1 x.2
  le_trans _ _ _ h₁ h₂ := W.le_trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := Subtype.ext (W.le_antisymm h₁ h₂)

/-- Realize `W : EmbeddedSFModel U` as an abstract strict finitistic model `SFModel`. -/
def toSFModel (W : EmbeddedSFModel U) : SFModel :=
  let _ : PartialOrder W.nodes := W.nodePartialOrder
  { carrier := W.nodes
    partialOrder := W.nodePartialOrder
    root := ⟨W.root, W.root_mem⟩
    root_le := fun x ↦ W.root_le x.1 x.2
    tree_like := fun _ _ _ h₁ h₂ ↦ W.tree_like h₁ h₂
    finite_branching := fun _ ↦ Set.toFinite _
    branch_countable := fun B _ ↦ B.to_countable
    val := fun p ↦ ⟨{x : W.nodes | x.1 ∈ W.val p}, fun _ _ hle hx ↦ W.val_mono hle hx⟩
    finite_verif := fun x ↦ W.finite_verif x.1 x.2
    atomic_prevalent := fun p ⟨x, hx⟩ l ↦
      let ⟨l', hl', hle, hmem⟩ := W.atomic_prevalent p ⟨x.1, x.2, hx⟩ l.1 l.2
      ⟨⟨l', hl'⟩, hle, hmem⟩ }

@[simp, grind =] lemma toSFModel_carrier (W : EmbeddedSFModel U) :
    W.toSFModel.carrier = W.nodes := rfl

@[simp, grind =] lemma toSFModel_root (W : EmbeddedSFModel U) :
    W.toSFModel.root = (⟨W.root, W.root_mem⟩ : W.nodes) := rfl

@[simp, grind =] lemma mem_toSFModel_val_iff (W : EmbeddedSFModel U) (p : ℕ)
    (k : W.toSFModel.carrier) :
    k ∈ W.toSFModel.val p ↔ k.1 ∈ W.val p := Iff.rfl

/-- Strict finitistic forcing relation $k \models_W A$ directly on `W : EmbeddedSFModel U`. -/
def Forces (W : EmbeddedSFModel U) (k : U) : SFForm → Prop
  | .var p => k ∈ W.val p
  | .bot => False
  | .and A B => W.Forces k A ∧ W.Forces k B
  | .or A B => W.Forces k A ∨ W.Forces k B
  | .imp A B =>
    ∀ k' ∈ W.nodes, W.le k k' → W.Forces k' A →
      ∃ k'' ∈ W.nodes, W.le k' k'' ∧ W.Forces k'' B

/-- Definitional unfolding of `EmbeddedSFModel.Forces`. -/
lemma forces_def (W : EmbeddedSFModel U) (k : U) (A : SFForm) :
    W.Forces k A = match A with
      | .var p => k ∈ W.val p
      | .bot => False
      | .and B C => W.Forces k B ∧ W.Forces k C
      | .or B C => W.Forces k B ∨ W.Forces k C
      | .imp B C =>
        ∀ k' ∈ W.nodes, W.le k k' → W.Forces k' B →
          ∃ k'' ∈ W.nodes, W.le k' k'' ∧ W.Forces k'' C := by
  cases A <;> rfl

@[simp, grind =] lemma forces_var (W : EmbeddedSFModel U) (k : U) (p : ℕ) :
    W.Forces k (.var p) ↔ k ∈ W.val p := Iff.rfl

@[simp, grind =] lemma forces_bot (W : EmbeddedSFModel U) (k : U) :
    W.Forces k .bot ↔ False := Iff.rfl

@[simp, grind =] lemma forces_and (W : EmbeddedSFModel U) (k : U) (A B : SFForm) :
    W.Forces k (A.and B) ↔ W.Forces k A ∧ W.Forces k B := Iff.rfl

@[simp, grind =] lemma forces_or (W : EmbeddedSFModel U) (k : U) (A B : SFForm) :
    W.Forces k (A.or B) ↔ W.Forces k A ∨ W.Forces k B := Iff.rfl

@[simp, grind =] lemma forces_imp (W : EmbeddedSFModel U) (k : U) (A B : SFForm) :
    W.Forces k (A.imp B) ↔
      ∀ k' ∈ W.nodes, W.le k k' → W.Forces k' A →
        ∃ k'' ∈ W.nodes, W.le k' k'' ∧ W.Forces k'' B :=
  Iff.rfl

/-- Syntactic verum `⊤` is forced at every node of `W : EmbeddedSFModel U`. -/
@[simp] theorem forces_top (W : EmbeddedSFModel U) (k : U) : W.Forces k .top := by
  simp [IntFormula.top_def]

/-- Persistence of `EmbeddedSFModel.Forces` along `W.le k k'`. -/
theorem Forces.mono {W : EmbeddedSFModel U} {k k' : U} {A : SFForm}
    (h : W.Forces k A) (hle : W.le k k') : W.Forces k' A := by
  induction A with
  | var p => exact W.val_mono hle h
  | bot => simp at h
  | and _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | or _ _ ihA ihB => exact h.elim (Or.inl ∘ ihA) (Or.inr ∘ ihB)
  | imp A B => exact fun l hl hkl hA ↦ h l hl (W.le_trans hle hkl) hA

/-- Forcing on `W.toSFModel` coincides with `W.Forces`. -/
theorem forces_toSFModel_iff (W : EmbeddedSFModel U) (k : W.toSFModel.carrier) (A : SFForm) :
    W.toSFModel.Forces k A ↔ W.Forces k.1 A := by
  induction A generalizing k with
  | var p => rw [SFModel.forces_var, mem_toSFModel_val_iff, forces_var]
  | bot => rw [SFModel.forces_bot, forces_bot]
  | and A B ihA ihB => rw [SFModel.forces_and, forces_and]; exact and_congr (ihA k) (ihB k)
  | or A B ihA ihB => rw [SFModel.forces_or, forces_or]; exact or_congr (ihA k) (ihB k)
  | imp A B ihA ihB =>
    rw [SFModel.forces_imp, forces_imp]
    refine ⟨fun h k' hk' hle hAk' ↦ ?_, fun h k' hle hAk' ↦ ?_⟩
    · obtain ⟨k'', hk'', hBk''⟩ :=
        h ⟨k', hk'⟩ hle ((ihA ⟨k', hk'⟩).mpr hAk')
      exact ⟨k''.1, k''.2, hk'', (ihB k'').mp hBk''⟩
    · obtain ⟨k'', hk'', hlek'', hBk''⟩ :=
        h k'.1 k'.2 hle ((ihA k').mp hAk')
      exact ⟨⟨k'', hk''⟩, hlek'', (ihB ⟨k'', hk''⟩).mpr hBk''⟩

/-- Validity $\models_W^V A$ in `W : EmbeddedSFModel U`. -/
def Valid (W : EmbeddedSFModel U) (A : SFForm) : Prop := ∀ k ∈ W.nodes, W.Forces k A

/-- Definitional unfolding of `EmbeddedSFModel.Valid`. -/
lemma valid_def (W : EmbeddedSFModel U) (A : SFForm) :
    W.Valid A = ∀ k ∈ W.nodes, W.Forces k A := rfl

lemma valid_iff {W : EmbeddedSFModel U} {A : SFForm} :
    W.Valid A ↔ ∀ k ∈ W.nodes, W.Forces k A := Iff.rfl

/-- Validity in `W.toSFModel` coincides with `W.Valid`. -/
theorem valid_toSFModel_iff (W : EmbeddedSFModel U) (A : SFForm) :
    W.toSFModel.Valid A ↔ W.Valid A := by
  rw [SFModel.valid_iff, valid_iff]
  refine ⟨fun h k hk ↦ (W.forces_toSFModel_iff ⟨k, hk⟩ A).mp (h ⟨k, hk⟩), fun h k ↦ ?_⟩
  exact (W.forces_toSFModel_iff k A).mpr (h k.1 k.2)

/-- Assertibility $\models_W^A A$ in `W : EmbeddedSFModel U`. -/
def Assertible (W : EmbeddedSFModel U) (A : SFForm) : Prop := ∃ k ∈ W.nodes, W.Forces k A

/-- Definitional unfolding of `EmbeddedSFModel.Assertible`. -/
lemma assertible_def (W : EmbeddedSFModel U) (A : SFForm) :
    W.Assertible A = ∃ k ∈ W.nodes, W.Forces k A := rfl

lemma assertible_iff {W : EmbeddedSFModel U} {A : SFForm} :
    W.Assertible A ↔ ∃ k ∈ W.nodes, W.Forces k A := Iff.rfl

/-- Assertibility in `W.toSFModel` coincides with `W.Assertible`. -/
theorem assertible_toSFModel_iff (W : EmbeddedSFModel U) (A : SFForm) :
    W.toSFModel.Assertible A ↔ W.Assertible A := by
  rw [SFModel.assertible_iff, assertible_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, k.2, (W.forces_toSFModel_iff k A).mp hk⟩, fun ⟨k, hk, hAk⟩ ↦ ?_⟩
  exact ⟨⟨k, hk⟩, (W.forces_toSFModel_iff ⟨k, hk⟩ A).mpr hAk⟩

end Basic

end EmbeddedSFModel

/-! ### Generation Structures $\mathcal{G}$ and Generation Forcing $\Vvdash_G$ -/

/-- A generation structure (`g-structure`) $G = \langle \mathcal{U}, \preceq \rangle \in
\mathcal{G}$: an at most countable rooted tree-like poset of finite strict finitistic models over
a shared node universe ordered by the generation order. -/
structure GStructure : Type 1 where
  /-- Ambient universe carrying all generation node sets. -/
  «universe» : Type
  /-- At most countable collection $\mathcal{U}$ of finite strict finitistic models. -/
  models : Set (EmbeddedSFModel «universe»)
  /-- Countability of the collection $\mathcal{U}$. -/
  countable : models.Countable
  /-- Root generation $R_G \in \mathcal{U}$. -/
  root : EmbeddedSFModel «universe»
  /-- The root generation belongs to `models`. -/
  root_mem : root ∈ models
  /-- Every generation in `models` extends `root`. -/
  root_le : ∀ W ∈ models, root ≤ W
  /-- The generation poset `(models, ≤)` is a forest poset. -/
  tree_like : Order.IsForestPoset models

namespace GStructure

/-- Predicate stating that every generation in `G.models` has the same root node as `G.root`. -/
def HasSharedRoot (G : GStructure) : Prop := ∀ W ∈ G.models, W.root = G.root.root

/-- Definitional unfolding of `GStructure.HasSharedRoot`. -/
lemma hasSharedRoot_def (G : GStructure) :
    G.HasSharedRoot = ∀ W ∈ G.models, W.root = G.root.root := rfl

lemma hasSharedRoot_iff {G : GStructure} :
    G.HasSharedRoot ↔ ∀ W ∈ G.models, W.root = G.root.root := Iff.rfl

/-- Generation forcing relation $W, k \Vvdash_G A$ on a generation structure `G : GStructure`. -/
def ForcesGen (G : GStructure) (W : EmbeddedSFModel G.«universe») (k : G.«universe») :
    SFForm → Prop
  | .var p => k ∈ W.val p
  | .bot => False
  | .and A B => G.ForcesGen W k A ∧ G.ForcesGen W k B
  | .or A B => G.ForcesGen W k A ∨ G.ForcesGen W k B
  | .imp A B =>
    ∀ W' ∈ G.models, W ≤ W' → ∀ k' ∈ W'.nodes, W'.le k k' →
      G.ForcesGen W' k' A → ∃ k'' ∈ W'.nodes, W'.le k' k'' ∧ G.ForcesGen W' k'' B

/-- Definitional unfolding of `GStructure.ForcesGen`. -/
lemma forcesGen_def (G : GStructure) (W : EmbeddedSFModel G.«universe») (k : G.«universe»)
    (A : SFForm) :
    G.ForcesGen W k A = match A with
      | .var p => k ∈ W.val p
      | .bot => False
      | .and B C => G.ForcesGen W k B ∧ G.ForcesGen W k C
      | .or B C => G.ForcesGen W k B ∨ G.ForcesGen W k C
      | .imp B C =>
        ∀ W' ∈ G.models, W ≤ W' → ∀ k' ∈ W'.nodes, W'.le k k' →
          G.ForcesGen W' k' B → ∃ k'' ∈ W'.nodes, W'.le k' k'' ∧ G.ForcesGen W' k'' C := by
  cases A <;> rfl

@[simp, grind =] lemma forcesGen_var (G : GStructure) (W : EmbeddedSFModel G.«universe»)
    (k : G.«universe») (p : ℕ) :
    G.ForcesGen W k (.var p) ↔ k ∈ W.val p := Iff.rfl

@[simp, grind =] lemma forcesGen_bot (G : GStructure) (W : EmbeddedSFModel G.«universe»)
    (k : G.«universe») :
    G.ForcesGen W k .bot ↔ False := Iff.rfl

@[simp, grind =] lemma forcesGen_and (G : GStructure) (W : EmbeddedSFModel G.«universe»)
    (k : G.«universe») (A B : SFForm) :
    G.ForcesGen W k (A.and B) ↔ G.ForcesGen W k A ∧ G.ForcesGen W k B := Iff.rfl

@[simp, grind =] lemma forcesGen_or (G : GStructure) (W : EmbeddedSFModel G.«universe»)
    (k : G.«universe») (A B : SFForm) :
    G.ForcesGen W k (A.or B) ↔ G.ForcesGen W k A ∨ G.ForcesGen W k B := Iff.rfl

@[simp, grind =] lemma forcesGen_imp (G : GStructure) (W : EmbeddedSFModel G.«universe»)
    (k : G.«universe») (A B : SFForm) :
    G.ForcesGen W k (A.imp B) ↔
      ∀ W' ∈ G.models, W ≤ W' → ∀ k' ∈ W'.nodes, W'.le k k' →
        G.ForcesGen W' k' A → ∃ k'' ∈ W'.nodes, W'.le k' k'' ∧ G.ForcesGen W' k'' B :=
  Iff.rfl

/-- Syntactic verum `⊤` is generation-forced at every `(W, k)`. -/
@[simp] theorem forcesGen_top (G : GStructure) (W : EmbeddedSFModel G.«universe»)
    (k : G.«universe») :
    G.ForcesGen W k .top := by
  simp [IntFormula.top_def]

/-- Characterization of negation under generation forcing: $W, k \Vvdash_G \neg A$ iff no
later generation `W' ≥ W` and node `k' ≥ k` in `W'` forces `A`. -/
theorem forcesGen_neg_iff (G : GStructure) (W : EmbeddedSFModel G.«universe») (k : G.«universe»)
    (A : SFForm) :
    G.ForcesGen W k A.neg ↔
      ∀ W' ∈ G.models, W ≤ W' → ∀ k' ∈ W'.nodes, W'.le k k' → ¬ G.ForcesGen W' k' A := by
  simp [IntFormula.neg_def]

/-- Persistence of `GStructure.ForcesGen` simultaneously in the generation `W ≤ W'` and along
`W'.le k k'`. -/
theorem ForcesGen.mono {G : GStructure} {W W' : EmbeddedSFModel G.«universe»}
    {k k' : G.«universe»} {A : SFForm} (h : G.ForcesGen W k A) (hW : W ≤ W') (hk : W'.le k k') :
    G.ForcesGen W' k' A := by
  induction A with
  | var p => exact W'.val_mono hk (hW.2.2 p h)
  | bot => simp at h
  | and _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | or _ _ ihA ihB => exact h.elim (Or.inl ∘ ihA) (Or.inr ∘ ihB)
  | imp B C =>
    intro W'' hW'' hW'W'' m hm hm' hBm
    have hk_mem : k ∈ W'.nodes := (W'.le_mem hk).1
    have hk'_mem : k' ∈ W'.nodes := (W'.le_mem hk).2
    have hkk'_W'' : W''.le k k' := (hW'W''.2.1 k hk_mem k' hk'_mem).mp hk
    exact h W'' hW'' (hW.trans hW'W'') m hm (W''.le_trans hkk'_W'' hm') hBm

/-- Atomic generation persistence: if $k \in v_W(p)$, then $k' \in v_{W'}(p)$ for all
$W \le W'$ and $k' \in K_{W'}$ with $k \le_{W'} k'$. -/
theorem ForcesGen.var_mono {G : GStructure} {W W' : EmbeddedSFModel G.«universe»}
    {k k' : G.«universe»} {p : ℕ} (h : G.ForcesGen W k (.var p)) (hW : W ≤ W')
    (hk : W'.le k k') : G.ForcesGen W' k' (.var p) :=
  h.mono hW hk

/-- Persistence of `GStructure.ForcesGen` within a fixed generation `W` along `W.le k k'`. -/
theorem ForcesGen.mono_node {G : GStructure} {W : EmbeddedSFModel G.«universe»}
    {k k' : G.«universe»} {A : SFForm} (h : G.ForcesGen W k A) (hk : W.le k k') :
    G.ForcesGen W k' A :=
  h.mono le_rfl hk

/-- Persistence of `GStructure.ForcesGen` along a generation extension `W ≤ W'` at a node
`k ∈ W.nodes`. -/
theorem ForcesGen.mono_gen {G : GStructure} {W W' : EmbeddedSFModel G.«universe»}
    {k : G.«universe»} {A : SFForm} (h : G.ForcesGen W k A) (hW : W ≤ W') (hk : k ∈ W.nodes) :
    G.ForcesGen W' k A :=
  h.mono hW ((hW.2.1 k hk k hk).mp (W.le_refl k hk))

/-- Global validity $\Vvdash_G^V A$ in a generation structure `G`: every pair `(W, k)` with
`W ∈ G.models` and `k ∈ W.nodes` forces `A`. -/
def Valid (G : GStructure) (A : SFForm) : Prop :=
  ∀ W ∈ G.models, ∀ k ∈ W.nodes, G.ForcesGen W k A

/-- Definitional unfolding of `GStructure.Valid`. -/
lemma valid_def (G : GStructure) (A : SFForm) :
    G.Valid A = ∀ W ∈ G.models, ∀ k ∈ W.nodes, G.ForcesGen W k A := rfl

lemma valid_iff {G : GStructure} {A : SFForm} :
    G.Valid A ↔ ∀ W ∈ G.models, ∀ k ∈ W.nodes, G.ForcesGen W k A := Iff.rfl

/-- Unconditional root characterization of `GStructure.Valid`: `A` is valid in `G` iff every
generation `W ∈ G.models` forces `A` at its own root `W.root`. -/
theorem valid_iff_forall_root_forces (G : GStructure) {A : SFForm} :
    G.Valid A ↔ ∀ W ∈ G.models, G.ForcesGen W W.root A :=
  ⟨fun h W hW ↦ h W hW W.root W.root_mem, fun h W hW k hk ↦ (h W hW).mono_node (W.root_le k hk)⟩

/-- Under `GStructure.HasSharedRoot`, validity in `G` reduces to forcing at `(G.root, G.root.root)`.
-/
theorem HasSharedRoot.valid_iff_root_forces {G : GStructure} (hr : G.HasSharedRoot)
    {A : SFForm} :
    G.Valid A ↔ G.ForcesGen G.root G.root.root A :=
  ⟨fun h ↦ h G.root G.root_mem G.root.root G.root.root_mem,
   fun h W hW k hk ↦ h.mono (G.root_le W hW) (hr W hW ▸ W.root_le k hk)⟩

/-- Prevalence in generation: if some node `k ∈ W.nodes` in `W` generation-forces `A`,
then above every node `l ∈ W.nodes` there is a node `l' ∈ W.nodes` generation-forcing `A`. -/
theorem prevalent_forcesGen (G : GStructure) {W : EmbeddedSFModel G.«universe»}
    {k : G.«universe»} (hk : k ∈ W.nodes) {A : SFForm} (h : G.ForcesGen W k A) :
    ∀ l ∈ W.nodes, ∃ l' ∈ W.nodes, W.le l l' ∧ G.ForcesGen W l' A := by
  induction A generalizing W k with
  | var p => exact W.atomic_prevalent p ⟨k, hk, h⟩
  | bot => exact False.elim h
  | and B C ihB ihC =>
    intro l hl
    obtain ⟨l₁, hl₁, hll₁, hBl₁⟩ := ihB hk h.1 l hl
    obtain ⟨l₂, hl₂, hl₁l₂, hCl₂⟩ := ihC hk h.2 l₁ hl₁
    exact ⟨l₂, hl₂, W.le_trans hll₁ hl₁l₂, hBl₁.mono_node hl₁l₂, hCl₂⟩
  | or B C ihB ihC =>
    intro l hl
    rcases h with hB | hC
    · obtain ⟨l', hl', hll', hBl'⟩ := ihB hk hB l hl
      exact ⟨l', hl', hll', Or.inl hBl'⟩
    · obtain ⟨l', hl', hll', hCl'⟩ := ihC hk hC l hl
      exact ⟨l', hl', hll', Or.inr hCl'⟩
  | imp B C ihB ihC =>
    intro l hl
    refine ⟨l, hl, W.le_refl l hl, fun W' hW' hWW' m hm _ hBm ↦ ?_⟩
    obtain ⟨m₁, hm₁, hkm₁, hBm₁⟩ := ihB hm hBm k (hWW'.1 hk)
    obtain ⟨m₂, hm₂, _, hCm₂⟩ := h W' hW' hWW' m₁ hm₁ hkm₁ hBm₁
    exact ihC hm₂ hCm₂ m hm

/-- Assertibility of an implication anywhere in a generation `W` yields forcing of that implication
at any node `l` in `W`. -/
theorem forcesGen_imp_of_mem {G : GStructure} {W : EmbeddedSFModel G.«universe»}
    {k l : G.«universe»} (hk : k ∈ W.nodes) {A B : SFForm}
    (h : G.ForcesGen W k (A.imp B)) : G.ForcesGen W l (A.imp B) := by
  intro W' hW' hWW' m hm _ hAm
  obtain ⟨m₁, hm₁, hkm₁, hAm₁⟩ := G.prevalent_forcesGen hm hAm k (hWW'.1 hk)
  obtain ⟨m₂, hm₂, _, hBm₂⟩ := h W' hW' hWW' m₁ hm₁ hkm₁ hAm₁
  exact G.prevalent_forcesGen hm₂ hBm₂ m hm

/-- Implication assertibility in a generation `W` is equivalent to forcing at `W.root`. -/
theorem forcesGen_root_imp_iff_exists (G : GStructure) (W : EmbeddedSFModel G.«universe»)
    (A B : SFForm) :
    G.ForcesGen W W.root (A.imp B) ↔ ∃ k ∈ W.nodes, G.ForcesGen W k (A.imp B) :=
  ⟨fun h ↦ ⟨W.root, W.root_mem, h⟩,
   fun ⟨_, hk, h⟩ ↦ G.forcesGen_imp_of_mem hk h⟩

/-- Implication assertibility in a generation `W ∈ G.models` is equivalent to forcing at the global
root node `G.root.root` (which belongs to `W.nodes` since `G.root ≤ W`). -/
theorem forcesGen_globalRoot_imp_iff_exists (G : GStructure) {W : EmbeddedSFModel G.«universe»}
    (hW : W ∈ G.models) (A B : SFForm) :
    G.ForcesGen W G.root.root (A.imp B) ↔ ∃ k ∈ W.nodes, G.ForcesGen W k (A.imp B) :=
  ⟨fun h ↦ ⟨G.root.root, (G.root_le W hW).1 G.root.root_mem, h⟩,
   fun ⟨_, hk, h⟩ ↦ G.forcesGen_imp_of_mem hk h⟩

/-- Under `GStructure.HasSharedRoot`, implication assertibility in `W ∈ G.models` is equivalent to
forcing at `G.root.root`. -/
theorem HasSharedRoot.forcesGen_root_imp_iff {G : GStructure} (hr : G.HasSharedRoot)
    {W : EmbeddedSFModel G.«universe»} (hW : W ∈ G.models) (A B : SFForm) :
    G.ForcesGen W G.root.root (A.imp B) ↔ ∃ k ∈ W.nodes, G.ForcesGen W k (A.imp B) :=
  hr W hW ▸ G.forcesGen_root_imp_iff_exists W A B

end GStructure

/-! ### Intuitionistic Models $\mathcal{J}$ and $G \leftrightarrow J$ Transformations -/

/-- An intuitionistic rooted tree-like Kripke model satisfying the finite verification condition
($\mathcal{J}$). -/
structure JModel : Type 1 where
  /-- Underlying set of worlds $U^*$. -/
  carrier : Type
  /-- Partial order $\le$ on worlds. -/
  [partialOrder : PartialOrder carrier]
  /-- Root node $R \in U^*$. -/
  root : carrier
  /-- Every world lies above `root`. -/
  root_le : ∀ u : carrier, root ≤ u
  /-- Frame tree-like property: any two worlds sharing an upper bound are comparable. -/
  tree_like : Order.IsForestPoset carrier
  /-- Persistent propositional valuation $v^* : \mathbb{N} \to \mathcal{U}(U^*)$. -/
  val : ℕ → UpperSet carrier
  /-- Finite verification condition: each world verifies at most finitely many variables. -/
  finite_verif : ∀ u : carrier, {p : ℕ | u ∈ val p}.Finite

/-- Partial order instance on the carrier of a `JModel`. -/
instance (I : JModel) : PartialOrder I.carrier := I.partialOrder

namespace GStructure

/-- Intuitionistic model $I_G \in \mathcal{J}$ induced by a generation structure `G : GStructure`,
with worlds `G.models` and valuation $W \in v(p) \iff \exists k \in K_W,\, W, k \Vvdash_G p$. -/
def toJModel (G : GStructure) : JModel where
  carrier := G.models
  partialOrder := inferInstance
  root := ⟨G.root, G.root_mem⟩
  root_le W := G.root_le W.1 W.2
  tree_like := G.tree_like
  val p :=
    ⟨{W : G.models | ∃ k ∈ W.1.nodes, G.ForcesGen W.1 k (.var p)},
     fun _ _ hle ⟨k, hk, hkp⟩ ↦ ⟨k, hle.1 hk, hle.2.2 p hkp⟩⟩
  finite_verif W := by
    have hsub :
        {p : ℕ | W ∈ ({W : G.models | ∃ k ∈ W.1.nodes, G.ForcesGen W.1 k (.var p)} :
          Set G.models)} ⊆
          ⋃ k ∈ (W.1.nodes : Set G.«universe»), {p : ℕ | k ∈ W.1.val p} := by
      rintro p ⟨k, hk, hkp⟩
      exact Set.mem_biUnion hk hkp
    exact (W.1.nodes.finite_toSet.biUnion fun k hk ↦ W.1.finite_verif k hk).subset hsub

@[simp, grind =] lemma toJModel_carrier (G : GStructure) :
    G.toJModel.carrier = ↥G.models := rfl

@[simp, grind =] lemma toJModel_root (G : GStructure) :
    G.toJModel.root = ⟨G.root, G.root_mem⟩ := rfl

@[simp, grind =] lemma mem_toJModel_val_iff (G : GStructure) (p : ℕ) (W : G.models) :
    W ∈ G.toJModel.val p ↔ ∃ k ∈ W.1.nodes, k ∈ W.1.val p := Iff.rfl

/-- $G$-to-$J$ forcing correspondence: intuitionistic forcing of `A` at `W` in `G.toJModel` is
equivalent to generation forcing of `A` at some node `k ∈ W.1.nodes` in `G`. -/
theorem forces_toJModel_iff (G : GStructure) (W : G.toJModel.carrier) (A : SFForm) :
    IntFormula.Forces G.toJModel.val W A ↔ ∃ k ∈ W.1.nodes, G.ForcesGen W.1 k A := by
  induction A generalizing W with
  | var p => rfl
  | bot => exact ⟨False.elim, fun ⟨_, _, h⟩ ↦ h⟩
  | and B C ihB ihC =>
    rw [IntFormula.forces_and, ihB W, ihC W]
    refine ⟨fun ⟨⟨k, hk, hBk⟩, ⟨l, hl, hCl⟩⟩ ↦ ?_,
      fun ⟨k, hk, hBk, hCk⟩ ↦ ⟨⟨k, hk, hBk⟩, ⟨k, hk, hCk⟩⟩⟩
    obtain ⟨k', hk', hkk', hCk'⟩ := G.prevalent_forcesGen hl hCl k hk
    exact ⟨k', hk', hBk.mono_node hkk', hCk'⟩
  | or B C ihB ihC =>
    rw [IntFormula.forces_or, ihB W, ihC W]
    exact ⟨fun h ↦ h.elim (fun ⟨k, hk, hB⟩ ↦ ⟨k, hk, Or.inl hB⟩)
        (fun ⟨k, hk, hC⟩ ↦ ⟨k, hk, Or.inr hC⟩),
      fun ⟨k, hk, h⟩ ↦ h.elim (fun hB ↦ Or.inl ⟨k, hk, hB⟩) (fun hC ↦ Or.inr ⟨k, hk, hC⟩)⟩
  | imp B C ihB ihC =>
    rw [IntFormula.forces_imp]
    refine ⟨fun h ↦ ⟨W.1.root, W.1.root_mem, fun W' hW' hWW' k' hk' _ hBk' ↦ ?_⟩,
      fun ⟨k, hk, h⟩ W' hWW' hBW' ↦ ?_⟩
    · let W'_sub : G.toJModel.carrier := ⟨W', hW'⟩
      have hBC : IntFormula.Forces G.toJModel.val W'_sub C :=
        h hWW' ((ihB W'_sub).mpr ⟨k', hk', hBk'⟩)
      obtain ⟨l, hl, hCl⟩ := (ihC W'_sub).mp hBC
      exact G.prevalent_forcesGen hl hCl k' hk'
    · obtain ⟨l, hl, hBl⟩ := (ihB W').mp hBW'
      obtain ⟨k', hk', hkk', hBk'⟩ := G.prevalent_forcesGen hl hBl k (hWW'.1 hk)
      obtain ⟨k'', hk'', _, hCk''⟩ := h W'.1 W'.2 hWW' k' hk' hkk' hBk'
      exact (ihC W').mpr ⟨k'', hk'', hCk''⟩

/-- Validity in the induced intuitionistic model `G.toJModel` reduces to forcing at its root
`G.toJModel.root`. -/
theorem valid_toJModel_iff_root_forces (G : GStructure) (A : SFForm) :
    IntFormula.ValidInKripke G.toJModel.val A ↔
      IntFormula.Forces G.toJModel.val G.toJModel.root A :=
  ⟨fun h ↦ h G.toJModel.root, fun h W ↦ h.mono (G.toJModel.root_le W)⟩

end GStructure

namespace JModel

/-- Finite strict finitistic model $W_u \in \mathcal{W}_{\mathrm{fin}}$ induced by a principal
down-set `Set.Iic u` of `I : JModel` whenever `Set.Iic u` is finite. -/
noncomputable def toEmbeddedSFModel (I : JModel) (u : I.carrier) (hu : (Set.Iic u).Finite) :
    EmbeddedSFModel I.carrier := by
  classical
  exact
    { nodes := hu.toFinset
      le := fun x y ↦ x ≤ u ∧ y ≤ u ∧ x ≤ y
      le_mem := fun _ _ h ↦ ⟨hu.mem_toFinset.mpr h.1, hu.mem_toFinset.mpr h.2.1⟩
      root := I.root
      root_mem := hu.mem_toFinset.mpr (I.root_le u)
      le_refl := fun _ hx ↦ ⟨hu.mem_toFinset.mp hx, hu.mem_toFinset.mp hx, le_rfl⟩
      le_trans := fun _ _ _ h₁ h₂ ↦ ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩
      le_antisymm := fun _ _ h₁ h₂ ↦ le_antisymm h₁.2.2 h₂.2.2
      root_le := fun x hx ↦ ⟨I.root_le u, hu.mem_toFinset.mp hx, I.root_le x⟩
      tree_like := fun _ _ _ h₁ h₂ ↦
        (I.tree_like h₁.2.2 h₂.2.2).imp (fun h ↦ ⟨h₁.1, h₂.1, h⟩) (fun h ↦ ⟨h₂.1, h₁.1, h⟩)
      val := fun p ↦ hu.toFinset.filter (· ∈ I.val p)
      val_subset := fun _ ↦ Finset.filter_subset _ _
      val_mono := fun p _ y hle hx ↦ by
        rw [Finset.mem_filter, hu.mem_toFinset] at hx ⊢
        exact ⟨hle.2.1, (I.val p).upper hle.2.2 hx.2⟩
      finite_verif := fun x _ ↦
        (I.finite_verif x).subset fun p hp ↦ (Finset.mem_filter.mp hp).2
      atomic_prevalent := fun p ⟨x, _, hxp⟩ l hl ↦ by
        rw [Finset.mem_filter, hu.mem_toFinset] at hxp
        rw [hu.mem_toFinset] at hl
        exact ⟨u, hu.mem_toFinset.mpr le_rfl, ⟨hl, le_rfl, hl⟩,
          Finset.mem_filter.mpr ⟨hu.mem_toFinset.mpr le_rfl, (I.val p).upper hxp.1 hxp.2⟩⟩ }

@[simp, grind =] lemma mem_toEmbeddedSFModel_nodes_iff (I : JModel) (u : I.carrier)
    (hu : (Set.Iic u).Finite) (x : I.carrier) :
    x ∈ (I.toEmbeddedSFModel u hu).nodes ↔ x ≤ u := by
  classical
  simp [toEmbeddedSFModel]

@[simp, grind =] lemma toEmbeddedSFModel_le_iff (I : JModel) (u : I.carrier)
    (hu : (Set.Iic u).Finite) (x y : I.carrier) :
    (I.toEmbeddedSFModel u hu).le x y ↔ x ≤ u ∧ y ≤ u ∧ x ≤ y := by
  classical
  rfl

@[simp, grind =] lemma toEmbeddedSFModel_root (I : JModel) (u : I.carrier)
    (hu : (Set.Iic u).Finite) :
    (I.toEmbeddedSFModel u hu).root = I.root := by
  classical
  rfl

@[simp, grind =] lemma mem_toEmbeddedSFModel_val_iff (I : JModel) (u : I.carrier)
    (hu : (Set.Iic u).Finite) (p : ℕ) (x : I.carrier) :
    x ∈ (I.toEmbeddedSFModel u hu).val p ↔ x ≤ u ∧ x ∈ I.val p := by
  classical
  simp [toEmbeddedSFModel]

/-- Comparison of induced models `I.toEmbeddedSFModel u` in the generation order agrees with the
ambient order `u₁ ≤ u₂` in `I`. -/
@[simp, grind =] theorem toEmbeddedSFModel_le_iff_le (I : JModel)
    (hIic : ∀ u : I.carrier, (Set.Iic u).Finite) (u₁ u₂ : I.carrier) :
    I.toEmbeddedSFModel u₁ (hIic u₁) ≤ I.toEmbeddedSFModel u₂ (hIic u₂) ↔ u₁ ≤ u₂ := by
  rw [EmbeddedSFModel.le_iff]
  refine ⟨fun h ↦ ?_, fun hle ↦ ?_⟩
  · exact (mem_toEmbeddedSFModel_nodes_iff I u₂ (hIic u₂) u₁).mp
      (h.1 ((mem_toEmbeddedSFModel_nodes_iff I u₁ (hIic u₁) u₁).mpr le_rfl))
  · refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_, fun p x hx ↦ ?_⟩
    · rw [mem_toEmbeddedSFModel_nodes_iff] at hx ⊢
      exact hx.trans hle
    · rw [mem_toEmbeddedSFModel_nodes_iff] at hx hy
      simp only [toEmbeddedSFModel_le_iff, hx, hy, hx.trans hle, hy.trans hle, true_and]
    · rw [mem_toEmbeddedSFModel_val_iff] at hx ⊢
      exact ⟨hx.1.trans hle, hx.2⟩

/-- The map `u ↦ I.toEmbeddedSFModel u (hIic u)` is injective on `I.carrier`. -/
theorem toEmbeddedSFModel_injective (I : JModel) (hIic : ∀ u : I.carrier, (Set.Iic u).Finite) :
    Function.Injective (fun u : I.carrier ↦ I.toEmbeddedSFModel u (hIic u)) := fun u₁ u₂ h ↦
  le_antisymm ((toEmbeddedSFModel_le_iff_le I hIic u₁ u₂).mp h.le)
    ((toEmbeddedSFModel_le_iff_le I hIic u₂ u₁).mp h.symm.le)

/-- Generation structure $G_I \in \mathcal{G}$ induced by a countable intuitionistic model
`I : JModel` with finite principal down-sets. -/
noncomputable def toGStructure (I : JModel) [Countable I.carrier]
    (hIic : ∀ u : I.carrier, (Set.Iic u).Finite) : GStructure where
  «universe» := I.carrier
  models := Set.range fun u : I.carrier ↦ I.toEmbeddedSFModel u (hIic u)
  countable := Set.countable_range _
  root := I.toEmbeddedSFModel I.root (hIic I.root)
  root_mem := ⟨I.root, rfl⟩
  root_le := by
    rintro W ⟨u, rfl⟩
    exact (toEmbeddedSFModel_le_iff_le I hIic I.root u).mpr (I.root_le u)
  tree_like := by
    rintro ⟨_, u₁, rfl⟩ ⟨_, u₂, rfl⟩ ⟨_, u₃, rfl⟩ h₁₃ h₂₃
    have hu₁₃ : u₁ ≤ u₃ := (toEmbeddedSFModel_le_iff_le I hIic u₁ u₃).mp h₁₃
    have hu₂₃ : u₂ ≤ u₃ := (toEmbeddedSFModel_le_iff_le I hIic u₂ u₃).mp h₂₃
    exact (I.tree_like hu₁₃ hu₂₃).imp
      (toEmbeddedSFModel_le_iff_le I hIic u₁ u₂).mpr
      (toEmbeddedSFModel_le_iff_le I hIic u₂ u₁).mpr

/-- Every generation structure `I.toGStructure hIic` induced from a `JModel` satisfies
`GStructure.HasSharedRoot`. -/
theorem toGStructure_hasSharedRoot (I : JModel) [Countable I.carrier]
    (hIic : ∀ u : I.carrier, (Set.Iic u).Finite) : (I.toGStructure hIic).HasSharedRoot := by
  rintro W ⟨u, rfl⟩
  simp [toGStructure]

/-- $J$-to-$G$ forcing correspondence: intuitionistic forcing of `A` at `u` in `I : JModel` is
equivalent to generation forcing of `A` at `(I.toEmbeddedSFModel u (hIic u), u)` in
`I.toGStructure hIic`. -/
theorem forces_toGStructure_iff (I : JModel) [Countable I.carrier]
    (hIic : ∀ u : I.carrier, (Set.Iic u).Finite) (u : I.carrier) (A : SFForm) :
    IntFormula.Forces I.val u A ↔
      (I.toGStructure hIic).ForcesGen (I.toEmbeddedSFModel u (hIic u)) u A := by
  induction A generalizing u with
  | var p =>
    rw [IntFormula.forces_var]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact (mem_toEmbeddedSFModel_val_iff I u (hIic u) p u).mpr ⟨le_rfl, h⟩
    · exact ((mem_toEmbeddedSFModel_val_iff I u (hIic u) p u).mp h).2
  | bot => rfl
  | and B C ihB ihC => exact and_congr (ihB u) (ihC u)
  | or B C ihB ihC => exact or_congr (ihB u) (ihC u)
  | imp B C ihB ihC =>
    rw [IntFormula.forces_imp]
    refine ⟨fun h W' hW' hWW' k' hk' _ hBk' ↦ ?_, fun h u' huu' hBu' ↦ ?_⟩
    · rcases hW' with ⟨u', rfl⟩
      have huu' : u ≤ u' := (toEmbeddedSFModel_le_iff_le I hIic u u').mp hWW'
      let k'c : I.carrier := k'
      have hk'u' : k'c ≤ u' := (mem_toEmbeddedSFModel_nodes_iff I u' (hIic u') k'c).mp hk'
      have hBu' : (I.toGStructure hIic).ForcesGen (I.toEmbeddedSFModel u' (hIic u')) u' B :=
        hBk'.mono_node ⟨hk'u', le_rfl, hk'u'⟩
      have hCu' : (I.toGStructure hIic).ForcesGen (I.toEmbeddedSFModel u' (hIic u')) u' C :=
        (ihC u').mp (h huu' ((ihB u').mpr hBu'))
      exact ⟨u', (mem_toEmbeddedSFModel_nodes_iff I u' (hIic u') u').mpr le_rfl,
        ⟨hk'u', le_rfl, hk'u'⟩, hCu'⟩
    · have huu'_mod : I.toEmbeddedSFModel u (hIic u) ≤ I.toEmbeddedSFModel u' (hIic u') :=
        (toEmbeddedSFModel_le_iff_le I hIic u u').mpr huu'
      obtain ⟨k'', hk'', hk''_le, hCk''⟩ :=
        h (I.toEmbeddedSFModel u' (hIic u')) ⟨u', rfl⟩ huu'_mod u'
          ((mem_toEmbeddedSFModel_nodes_iff I u' (hIic u') u').mpr le_rfl)
          ⟨huu', le_rfl, huu'⟩ ((ihB u').mp hBu')
      let k''c : I.carrier := k''
      have hk''_le' : k''c ≤ u' :=
        (mem_toEmbeddedSFModel_nodes_iff I u' (hIic u') k''c).mp hk''
      have hu'_le : u' ≤ k''c :=
        ((toEmbeddedSFModel_le_iff I u' (hIic u') u' k''c).mp hk''_le).2.2
      have hk''_eq : k'' = u' := @le_antisymm I.carrier I.partialOrder k'' u' hk''_le' hu'_le
      exact (ihC u').mpr (hk''_eq ▸ hCk'')

end JModel

/-! ### Equivalence of Generation Validity with $\mathrm{IPC}$ -/

private theorem valid_of_intProvable :
    ∀ {A : SFForm}, IntProvable (∅ : Set SFForm) A → ∀ G : GStructure, G.Valid A
  | .var p, h, _ => by
    exfalso
    have hvalid := h.kripkeValidOn (fun _ : ℕ ↦ (⊤ : UpperSet Unit)) ()
    rw [IntFormula.forces_var] at hvalid
    exact UpperSet.notMem_top (a := ()) hvalid
  | .bot, h, _ => absurd h IntProvable.not_intProvable_empty_bot
  | .and B C, h, G => by
    have hB := valid_of_intProvable (IntProvable.mp (IntProvable.axC1 B C) h) G
    have hC := valid_of_intProvable (IntProvable.mp (IntProvable.axC2 B C) h) G
    intro W hW k hk
    exact (G.forcesGen_and W k B C).mpr ⟨hB W hW k hk, hC W hW k hk⟩
  | .or B C, h, G => by
    rcases IntProvable.empty_or_iff.mp h with hB | hC
    · exact fun W hW k hk ↦
        (G.forcesGen_or W k B C).mpr (Or.inl (valid_of_intProvable hB G W hW k hk))
    · exact fun W hW k hk ↦
        (G.forcesGen_or W k B C).mpr (Or.inr (valid_of_intProvable hC G W hW k hk))
  | .imp B C, h, G => by
    intro W hW k hk
    have hJ : IntFormula.Forces G.toJModel.val ⟨W, hW⟩ (B.imp C) :=
      h.kripkeValidOn G.toJModel.val ⟨W, hW⟩
    obtain ⟨k₀, hk₀, hBC⟩ := (G.forces_toJModel_iff ⟨W, hW⟩ (B.imp C)).mp hJ
    exact (G.forcesGen_imp_of_mem hk₀ hBC).mono_node (W.root_le k hk)

private theorem forall_toJModel_valid_of_forall_valid {A : SFForm}
    (h : ∀ G : GStructure, G.Valid A) :
    ∀ G : GStructure, IntFormula.ValidInKripke G.toJModel.val A := fun G W ↦
  (G.forces_toJModel_iff W A).mpr ⟨W.1.root, W.1.root_mem, h G W.1 W.2 W.1.root W.1.root_mem⟩

private theorem intProvable_of_forall_toJModel_valid {A : SFForm}
    (h : ∀ G : GStructure, IntFormula.ValidInKripke G.toJModel.val A) :
    IntProvable (∅ : Set SFForm) A := by
  classical
  by_contra hnot
  obtain ⟨W, hPO, hBot, hFin, hFor, V, hnw⟩ :=
    IntProvable.exists_finite_forest_poset_kripke_countermodel_of_not_intProvable hnot
  let V' : ℕ → UpperSet W := fun p ↦ if p ∈ varFinset A then V p else ⊤
  have hfin : ∀ u : W, {p : ℕ | u ∈ V' p}.Finite := fun u ↦
    (varFinset A).finite_toSet.subset fun p hp ↦ by
      by_contra hnotp
      have hp' : p ∉ varFinset A := fun hmem ↦ hnotp (Finset.mem_coe.mpr hmem)
      simp only [V', hp', ↓reduceIte, Set.mem_ofPred_eq] at hp
      exact UpperSet.notMem_top (a := u) hp
  let I : JModel :=
    { carrier := W
      partialOrder := hPO
      root := (⊥ : W)
      root_le := fun _ ↦ bot_le
      tree_like := hFor
      val := V'
      finite_verif := hfin }
  have hCnt : Countable I.carrier := Finite.to_countable
  let hIic : ∀ u : I.carrier, (Set.Iic u).Finite := fun _ ↦ Set.toFinite _
  let G := @JModel.toGStructure I hCnt hIic
  have hvalid :
      IntFormula.Forces G.toJModel.val ⟨I.toEmbeddedSFModel (⊥ : W) (hIic ⊥), ⟨⊥, rfl⟩⟩ A :=
    h G ⟨I.toEmbeddedSFModel (⊥ : W) (hIic ⊥), ⟨⊥, rfl⟩⟩
  obtain ⟨k, hk, hFk⟩ := (G.forces_toJModel_iff _ A).mp hvalid
  let kw : W := k
  have hk' : kw ∈ (I.toEmbeddedSFModel (⊥ : W) (hIic ⊥)).nodes := hk
  have hk_le : kw ≤ (⊥ : W) :=
    (JModel.mem_toEmbeddedSFModel_nodes_iff I (⊥ : W) (hIic ⊥) kw).mp hk'
  have hFbot : G.ForcesGen (I.toEmbeddedSFModel (⊥ : W) (hIic ⊥)) (⊥ : W) A :=
    hFk.mono_node ⟨hk_le, le_rfl, hk_le⟩
  have hV' : IntFormula.Forces V' (⊥ : W) A :=
    (@JModel.forces_toGStructure_iff I hCnt hIic ⊥ A).mpr hFbot
  have hcongr : IntFormula.Forces V' (⊥ : W) A ↔ IntFormula.Forces V (⊥ : W) A :=
    IntFormula.forces_congr fun p hp ↦ by simp [V', hp]
  exact hnw (hcongr.mp hV')

/-- Equivalence between validity across all generation structures and intuitionistic validity across
their induced `JModel`s. -/
theorem forall_gStructure_valid_iff_forall_toJModel_valid (A : SFForm) :
    (∀ G : GStructure, G.Valid A) ↔
      (∀ G : GStructure, IntFormula.ValidInKripke G.toJModel.val A) :=
  ⟨forall_toJModel_valid_of_forall_valid,
   fun h ↦ valid_of_intProvable (intProvable_of_forall_toJModel_valid h)⟩

/-- Soundness and completeness of `GStructure.toJModel` validity with respect to $\mathrm{IPC}$
provability from `∅`. -/
theorem forall_toJModel_valid_iff_intProvable (A : SFForm) :
    (∀ G : GStructure, IntFormula.ValidInKripke G.toJModel.val A) ↔
      IntProvable (∅ : Set SFForm) A :=
  ⟨intProvable_of_forall_toJModel_valid, fun h G ↦ h.kripkeValidOn G.toJModel.val⟩

/-- Soundness and completeness of validity across all generation structures $\mathcal{G}$ with
respect to $\mathrm{IPC}$ provability from `∅`. -/
theorem forall_gStructure_valid_iff_intProvable (A : SFForm) :
    (∀ G : GStructure, G.Valid A) ↔ IntProvable (∅ : Set SFForm) A :=
  (forall_gStructure_valid_iff_forall_toJModel_valid A).trans
    (forall_toJModel_valid_iff_intProvable A)

/-- Three-way equivalence (`List.TFAE`) for generation validity, induced-$\mathcal{J}$ validity,
and $\mathrm{IPC}$ provability from `∅`. -/
theorem gStructure_valid_tfae (A : SFForm) :
    [∀ G : GStructure, G.Valid A,
      ∀ G : GStructure, IntFormula.ValidInKripke G.toJModel.val A,
      IntProvable (∅ : Set SFForm) A].TFAE := by
  tfae_have 1 → 2 := forall_toJModel_valid_of_forall_valid
  tfae_have 2 → 3 := intProvable_of_forall_toJModel_valid
  tfae_have 3 → 1 := valid_of_intProvable
  tfae_finish

/-- Soundness and completeness of validity across all intuitionistic finite-verification models
$\mathcal{J}$ with respect to $\mathrm{IPC}$ provability from `∅`. -/
theorem forall_jModel_valid_iff_intProvable (A : SFForm) :
    (∀ I : JModel, IntFormula.ValidInKripke I.val A) ↔ IntProvable (∅ : Set SFForm) A :=
  ⟨fun h ↦ (forall_toJModel_valid_iff_intProvable A).mp fun G ↦ h G.toJModel,
   fun h I ↦ h.kripkeValidOn I.val⟩

/-! ### Concrete Two-Generation and Non-Shared-Root Witnesses -/

namespace GStructure

/-- Initial generation `twoGenInit` on `{0}` with empty atomic valuation. -/
def twoGenInit : EmbeddedSFModel ℕ where
  nodes := {0}
  le := fun x y ↦ x = 0 ∧ y = 0
  le_mem := fun _ _ h ↦ ⟨Finset.mem_singleton.mpr h.1, Finset.mem_singleton.mpr h.2⟩
  root := 0
  root_mem := Finset.mem_singleton_self 0
  le_refl := fun _ hx ↦ ⟨Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hx⟩
  le_trans := fun _ _ _ h₁ h₂ ↦ ⟨h₁.1, h₂.2⟩
  le_antisymm := fun _ _ h₁ h₂ ↦ h₁.1.trans h₂.1.symm
  root_le := fun _ hx ↦ ⟨rfl, Finset.mem_singleton.mp hx⟩
  tree_like := fun _ _ _ h₁ h₂ ↦ Or.inl ⟨h₁.1, h₂.1⟩
  val := fun _ ↦ ∅
  val_subset := fun _ ↦ Finset.empty_subset _
  val_mono := fun _ _ _ _ hx ↦ (Finset.notMem_empty _ hx).elim
  finite_verif := fun _ _ ↦ by simp
  atomic_prevalent := fun _ ⟨_, _, hx⟩ _ _ ↦ (Finset.notMem_empty _ hx).elim

/-- Extended generation `twoGenExt` on `{0 < 1}` verifying variable `0` at `1` (`val 0 = {1}`). -/
def twoGenExt : EmbeddedSFModel ℕ where
  nodes := {0, 1}
  le := fun x y ↦ x ∈ ({0, 1} : Finset ℕ) ∧ y ∈ ({0, 1} : Finset ℕ) ∧ x ≤ y
  le_mem := fun _ _ h ↦ ⟨h.1, h.2.1⟩
  root := 0
  root_mem := Finset.mem_insert_self 0 {1}
  le_refl := fun _ hx ↦ ⟨hx, hx, le_rfl⟩
  le_trans := fun _ _ _ h₁ h₂ ↦ ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩
  le_antisymm := fun _ _ h₁ h₂ ↦ le_antisymm h₁.2.2 h₂.2.2
  root_le := fun _ hx ↦ ⟨Finset.mem_insert_self 0 {1}, hx, Nat.zero_le _⟩
  tree_like := fun _ _ _ h₁ h₂ ↦
    (le_total _ _).imp (fun h ↦ ⟨h₁.1, h₂.1, h⟩) (fun h ↦ ⟨h₂.1, h₁.1, h⟩)
  val := fun p ↦ if p = 0 then {1} else ∅
  val_subset := fun p ↦ by
    by_cases hp : p = 0 <;> simp [hp, Finset.subset_insert]
  val_mono := fun p x y hle hx ↦ by
    by_cases hp : p = 0
    · simp only [hp, ↓reduceIte, Finset.mem_singleton] at hx ⊢
      rcases Finset.mem_insert.mp hle.2.1 with hy | hy
      · exfalso; omega
      · exact Finset.mem_singleton.mp hy
    · simp [hp] at hx
  finite_verif := fun x _ ↦
    (Set.finite_singleton 0).subset fun p hp ↦ by
      by_cases hp0 : p = 0
      · exact hp0
      · simp [hp0] at hp
  atomic_prevalent := fun p ⟨x, _, hxp⟩ l hl ↦ by
    by_cases hp : p = 0
    · refine ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1), ?_, ?_⟩
      · refine ⟨hl, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1), ?_⟩
        rcases Finset.mem_insert.mp hl with rfl | hl'
        · omega
        · rw [Finset.mem_singleton.mp hl']
      · simp [hp]
    · simp [hp] at hxp

/-- Strict generation increase `twoGenInit < twoGenExt`. -/
theorem twoGenInit_lt_twoGenExt : twoGenInit < twoGenExt := by
  refine lt_of_le_of_ne ?_ ?_
  · rw [EmbeddedSFModel.le_iff]
    refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self 0 {1}),
      fun x hx y hy ↦ ?_, fun _ ↦ Finset.empty_subset _⟩
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    simp [twoGenInit, twoGenExt]
  · intro heq
    have h1 : (1 : ℕ) ∈ twoGenInit.nodes :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)
    simp [twoGenInit] at h1

/-- Concrete non-degenerate 2-generation witness `twoGen : GStructure` with shared root `0` and
two distinct generations `twoGenInit < twoGenExt`. -/
def twoGen : GStructure where
  «universe» := ℕ
  models := {twoGenInit, twoGenExt}
  countable := Set.to_countable _
  root := twoGenInit
  root_mem := Set.mem_insert twoGenInit {twoGenExt}
  root_le := by
    intro W hW
    rcases Set.mem_insert_iff.mp hW with rfl | hW'
    · exact le_rfl
    · rw [Set.mem_singleton_iff.mp hW']
      exact twoGenInit_lt_twoGenExt.le
  tree_like := by
    refine Order.isForestPoset_iff.mpr ?_
    rintro ⟨W₁, h₁⟩ ⟨W₂, h₂⟩ _ _ _
    rcases Set.mem_insert_iff.mp h₁ with rfl | h₁' <;>
      rcases Set.mem_insert_iff.mp h₂ with rfl | h₂'
    · exact Or.inl le_rfl
    · rw [Set.mem_singleton_iff] at h₂'; subst h₂'
      exact Or.inl twoGenInit_lt_twoGenExt.le
    · rw [Set.mem_singleton_iff] at h₁'; subst h₁'
      exact Or.inr twoGenInit_lt_twoGenExt.le
    · rw [Set.mem_singleton_iff] at h₁' h₂'; subst h₁' h₂'
      exact Or.inl le_rfl

/-- `twoGen` satisfies the shared-root condition `GStructure.HasSharedRoot`. -/
theorem twoGen_hasSharedRoot : twoGen.HasSharedRoot := by
  intro W hW
  rcases hW with rfl | hW'
  · rfl
  · cases hW'; rfl

/-- In `twoGenInit`, `¬ p₀` is valid. -/
theorem twoGenInit_toSFModel_valid_neg_var_zero :
    twoGenInit.toSFModel.Valid ((IntFormula.var 0).neg) := by
  rw [SFModel.valid_neg_iff_not_assertible, EmbeddedSFModel.assertible_toSFModel_iff]
  rintro ⟨k, _, hk⟩
  simp [twoGenInit] at hk

/-- In `twoGenExt`, `p₀` is assertible (verified at node `1`). -/
theorem twoGenExt_toSFModel_assertible_var_zero :
    twoGenExt.toSFModel.Assertible (.var 0) := by
  rw [EmbeddedSFModel.assertible_toSFModel_iff]
  exact ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1), by simp [twoGenExt]⟩

/-- In `twoGenExt`, `p₀` is not valid (unverified at root `0`). -/
theorem twoGenExt_toSFModel_not_valid_var_zero :
    ¬ twoGenExt.toSFModel.Valid (.var 0) := by
  rw [EmbeddedSFModel.valid_toSFModel_iff]
  intro hv
  have hr := hv 0 (Finset.mem_insert_self 0 {1})
  simp [twoGenExt] at hr

/-- Non-persistence of single-generation prevalence in a generation structure:
`twoGenInit ≤ twoGenExt` with `twoGenInit.toSFModel.Prevalent (.var 0).neg` and
`¬ twoGenExt.toSFModel.Prevalent (.var 0).neg`
(in fact `twoGenExt.toSFModel.Prevalent (.var 0)`). -/
theorem twoGen_not_mono_prevalent :
    twoGenInit ≤ twoGenExt ∧
      twoGenInit.toSFModel.Prevalent ((IntFormula.var 0).neg) ∧
      ¬ twoGenExt.toSFModel.Prevalent ((IntFormula.var 0).neg) ∧
      twoGenExt.toSFModel.Prevalent (.var 0) := by
  refine ⟨twoGenInit_lt_twoGenExt.le, ?_, ?_, ?_⟩
  · exact SFModel.prevalent_of_assertible twoGenInit_toSFModel_valid_neg_var_zero.assertible
  · exact fun h ↦ (SFModel.assertible_neg_iff_not_assertible.mp h.assertible)
      twoGenExt_toSFModel_assertible_var_zero
  · exact SFModel.prevalent_of_assertible twoGenExt_toSFModel_assertible_var_zero

/-- Peirce's law holds in every generation of `twoGen` individually as an `SFModel`, yet fails
under generation forcing `twoGen.ForcesGen`, separating generation semantics from `SFModel`. -/
theorem twoGen_not_forcesGen_peirce :
    let peirce : SFForm := (((IntFormula.var 0).imp (.var 1)).imp (.var 0)).imp (.var 0)
    twoGenInit.toSFModel.Valid peirce ∧ twoGenExt.toSFModel.Valid peirce ∧
      ¬ twoGen.ForcesGen twoGenInit (0 : ℕ) peirce := by
  refine ⟨SFModel.valid_peirce _ _ _, SFModel.valid_peirce _ _ _, fun h ↦ ?_⟩
  have h1 : twoGen.ForcesGen twoGenInit (0 : ℕ)
      (((IntFormula.var 0).imp (.var 1)).imp (.var 0)) := by
    intro W' hW' _ k' hk' _ h01
    have hW'_le : W' ≤ twoGenExt := by
      rcases hW' with rfl | hW''
      · exact twoGenInit_lt_twoGenExt.le
      · cases hW''; exact le_rfl
    let k'n : ℕ := k'
    have hk'₁ : k'n ∈ twoGenExt.nodes := hW'_le.1 hk'
    have h1_mem : (1 : ℕ) ∈ twoGenExt.nodes :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)
    have hle1 : twoGenExt.le k'n (1 : ℕ) := by
      refine ⟨hk'₁, h1_mem, ?_⟩
      rcases Finset.mem_insert.mp hk'₁ with h0 | h1
      · omega
      · rw [Finset.mem_singleton.mp h1]
    obtain ⟨k'', _, _, hk''⟩ := h01 twoGenExt (Set.mem_insert_of_mem _ rfl)
      hW'_le (1 : ℕ) h1_mem hle1
      ((twoGen.forcesGen_var twoGenExt (1 : ℕ) 0).mpr
        (by change (1 : ℕ) ∈ twoGenExt.val 0; simp [twoGenExt]))
    let k''n : ℕ := k''
    have hk''1 : k''n ∈ twoGenExt.val 1 := hk''
    simp [twoGenExt] at hk''1
  obtain ⟨k'', _, _, hk''0⟩ :=
    h twoGenInit (Set.mem_insert twoGenInit {twoGenExt}) le_rfl (0 : ℕ)
      (Finset.mem_singleton_self (0 : ℕ)) ⟨rfl, rfl⟩ h1
  let k''n : ℕ := k''
  have hk''0' : k''n ∈ twoGenInit.val 0 := hk''0
  simp [twoGenInit] at hk''0'

/-- Excluded middle for `var 0` fails under generation forcing in `twoGen`. -/
theorem twoGen_not_forcesGen_em :
    ¬ twoGen.ForcesGen twoGenInit (0 : ℕ) ((IntFormula.var 0).or (IntFormula.var 0).neg) := by
  rintro (h0 | hneg)
  · have h0' : (0 : ℕ) ∈ twoGenInit.val 0 := h0
    simp [twoGenInit] at h0'
  · have h1_mem : (1 : ℕ) ∈ twoGenExt.nodes :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)
    obtain ⟨k'', _, _, hbot⟩ := hneg twoGenExt (Set.mem_insert_of_mem _ rfl)
      twoGenInit_lt_twoGenExt.le (1 : ℕ) h1_mem
      ⟨Finset.mem_insert_self 0 {1}, h1_mem, Nat.zero_le 1⟩
      ((twoGen.forcesGen_var twoGenExt (1 : ℕ) 0).mpr
        (by change (1 : ℕ) ∈ twoGenExt.val 0; simp [twoGenExt]))
    exact hbot

/-- Concrete non-shared-root initial generation `{1}` with `val 0 = {1}`. -/
def nonSharedRootInit : EmbeddedSFModel ℕ where
  nodes := {1}
  le := fun x y ↦ x = 1 ∧ y = 1
  le_mem := fun _ _ h ↦ ⟨Finset.mem_singleton.mpr h.1, Finset.mem_singleton.mpr h.2⟩
  root := 1
  root_mem := Finset.mem_singleton_self 1
  le_refl := fun _ hx ↦ ⟨Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hx⟩
  le_trans := fun _ _ _ h₁ h₂ ↦ ⟨h₁.1, h₂.2⟩
  le_antisymm := fun _ _ h₁ h₂ ↦ h₁.1.trans h₂.1.symm
  root_le := fun _ hx ↦ ⟨rfl, Finset.mem_singleton.mp hx⟩
  tree_like := fun _ _ _ h₁ h₂ ↦ Or.inl ⟨h₁.1, h₂.1⟩
  val := fun p ↦ if p = 0 then {1} else ∅
  val_subset := fun p ↦ by
    by_cases hp : p = 0 <;> simp [hp]
  val_mono := fun p x y hle hx ↦ by
    by_cases hp : p = 0
    · simp [hp, hle.2]
    · simp [hp] at hx
  finite_verif := fun x _ ↦
    (Set.finite_singleton 0).subset fun p hp ↦ by
      by_cases hp0 : p = 0
      · exact hp0
      · simp [hp0] at hp
  atomic_prevalent := fun p ⟨x, _, hxp⟩ l hl ↦ by
    by_cases hp : p = 0
    · refine ⟨1, Finset.mem_singleton_self 1, ⟨Finset.mem_singleton.mp hl, rfl⟩, ?_⟩
      simp [hp]
    · simp [hp] at hxp

/-- `nonSharedRootInit` lies below `twoGenExt` under the generation order. -/
lemma nonSharedRootInit_le_twoGenExt : nonSharedRootInit ≤ twoGenExt := by
  rw [EmbeddedSFModel.le_iff]
  refine ⟨?_, fun x hx y hy ↦ ?_, fun p ↦ ?_⟩
  · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))
  · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    simp [nonSharedRootInit, twoGenExt]
  · by_cases hp : p = 0 <;> simp [nonSharedRootInit, twoGenExt, hp]

/-- Concrete `GStructure` witnessing that the generation order permits a later generation to adjoin
a new root strictly below `G.root.root`. -/
def nonSharedRoot : GStructure where
  «universe» := ℕ
  models := {nonSharedRootInit, twoGenExt}
  countable := Set.to_countable _
  root := nonSharedRootInit
  root_mem := Set.mem_insert nonSharedRootInit {twoGenExt}
  root_le := by
    intro W hW
    rcases Set.mem_insert_iff.mp hW with rfl | hW'
    · exact le_rfl
    · rw [Set.mem_singleton_iff.mp hW']
      exact nonSharedRootInit_le_twoGenExt
  tree_like := by
    refine Order.isForestPoset_iff.mpr ?_
    rintro ⟨W₁, h₁⟩ ⟨W₂, h₂⟩ _ _ _
    rcases Set.mem_insert_iff.mp h₁ with rfl | h₁' <;>
      rcases Set.mem_insert_iff.mp h₂ with rfl | h₂'
    · exact Or.inl le_rfl
    · rw [Set.mem_singleton_iff] at h₂'; subst h₂'
      exact Or.inl nonSharedRootInit_le_twoGenExt
    · rw [Set.mem_singleton_iff] at h₁'; subst h₁'
      exact Or.inr nonSharedRootInit_le_twoGenExt
    · rw [Set.mem_singleton_iff] at h₁' h₂'; subst h₁' h₂'
      exact Or.inl le_rfl

/-- `nonSharedRoot` fails `GStructure.HasSharedRoot`. -/
theorem nonSharedRoot_not_hasSharedRoot : ¬ nonSharedRoot.HasSharedRoot := by
  intro h
  have h1 := h twoGenExt (Set.mem_insert_of_mem _ rfl)
  change (0 : ℕ) = 1 at h1
  omega

/-- Sharpness witness for `GStructure.HasSharedRoot.valid_iff_root_forces`: without shared roots,
forcing at `(G.root, G.root.root)` does not imply `G.Valid`. -/
theorem exists_forcesGen_root_not_valid :
    ∃ (G : GStructure) (A : SFForm), G.ForcesGen G.root G.root.root A ∧ ¬ G.Valid A := by
  refine ⟨nonSharedRoot, .var 0, ?_, fun hv ↦ ?_⟩
  · change (1 : ℕ) ∈ nonSharedRootInit.val 0
    simp [nonSharedRootInit]
  · have h0 : (0 : ℕ) ∈ twoGenExt.val 0 :=
      hv twoGenExt (Set.mem_insert_of_mem _ rfl) (0 : ℕ)
        (Finset.mem_insert_self (0 : ℕ) ({1} : Finset ℕ))
    simp [twoGenExt] at h0

end GStructure

namespace JModel

/-- Concrete non-degenerate 2-world `JModel` induced by `GStructure.twoGen`. -/
def twoNode : JModel := GStructure.twoGen.toJModel

/-- `twoNode` has two distinct worlds (`twoGenInit ≠ twoGenExt`). -/
theorem twoNode_nontrivial : Nontrivial twoNode.carrier :=
  ⟨⟨⟨GStructure.twoGenInit, Set.mem_insert _ _⟩,
    ⟨GStructure.twoGenExt, Set.mem_insert_of_mem _ rfl⟩,
    fun h ↦ GStructure.twoGenInit_lt_twoGenExt.ne (congrArg Subtype.val h)⟩⟩

end JModel

end Papers.arxiv_2301_12070
