module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, "Domain Theory in Constructive
   and Predicative Univalent Foundations", arXiv:2301.12405 (v8),
   https://arxiv.org/abs/2301.12405v8. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12405.LogicAndResizing
public import Papers.arxiv_2301_12405.BasicDcpo
public import Mathlib.Order.GaloisConnection.Defs

/-!
# Basic Domain Theory: Bilimits of Directed Complete Posets

Chapter 3, Section 3.6 (`basic-domain-theory.tex`, lines 1533–2292) of Tom de Jong,
*Domain Theory in Constructive and Predicative Univalent Foundations* (`arXiv:2301.12405v8`),
formalized under standard Lean axioms.

## Main declarations

- `IsDeflation`, `EpPair`, `EpPair.id`, `EpPair.comp`, `EpPair.isScottRetract`,
  `EpPair.galoisConnection`: deflations and Scott continuous embedding-projection pairs.
- `IsDirectedPreorder`, `EpDiagram`, `natChainEp`, `EpDiagram.ofNatChain`: directed preorders,
  compatible diagrams of `v`-dcpos with embedding-projection pairs, and sequential `ℕ`-chains.
- `DcpoBilimit`, `piInfty`, `kappaAux`, `isConstantMap_kappaAux`, `rhoMap`, `rhoScottHom`,
  `epsInftyFun`, `epsInfty`, `epPairInfty`: the bilimit `D_∞`, its pointwise `v`-dcpo structure,
  Kraus–Escardó–Coquand–Altenkirch truncation factorization for `ρ_{i,j}`, and `(ε_{i,∞}, π_{i,∞})`.
- `bilimitLimitDesc`, `bilimit_is_limit`, `dirSup_epsInfty_eval`, `dirSup_epsInfty_comp_piInfty`,
  `bilimitColimitDesc`, `bilimit_is_colimit`, `locallySmallOrderData_bilimit`,
  `isLocallySmallOrder_bilimit`: limit-colimit coincidence across arbitrary target universes and
  preservation of local `v`-smallness.

## Source correspondence

- §3.6 (Deflation, Embedding-projection pair) → `IsDeflation`, `EpPair`,
  `IsDirectedPreorder`, `EpDiagram`, `EpDiagram.ofNatChain`
- §3.6 (`def:D-infty`, `bilimit-universe-parameters`, `pi-infty`, `pi-infty-is-continuous`) →
  `DcpoBilimit`, `instIsVdcpoDcpoBilimit`,
  `DcpoBilimit.dirSup_apply`, `piInfty`, `isVdcpoContinuous_piInfty`
- §3.6 (`def:kappa`, `kappa-is-constant`, `rho-eq`, `epsilon-infty`, `rho-is-continuous`,
  `epsilon-infty-is-continuous`) → `kappaAux`,
  `isConstantMap_kappaAux`, `kappaAux_factors_through_trunc`, `rhoMap`, `rhoMap_eq_of_le`,
  `isVdcpoContinuous_rhoMap`, `rhoScottHom`, `epsInftyFun`, `isVdcpoContinuous_epsInftyFun`,
  `epsInfty`
- §3.6 (`epsilon-pi-infty-ep-pair`, `epsilon-pi-infty-commutes`) → `piInfty_epsInfty`,
  `epsInfty_piInfty_le`, `epPairInfty`, `proj_comp_piInfty`, `epsInfty_comp_emb`
- §3.6 (`limit`, `fs-are-cone`, `f-infty`) → `bilimitLimitDesc`,
  `piInfty_comp_bilimitLimitDesc`, `bilimit_is_limit`
- §3.6 (`epsilon-infty-fam-monotone`, `sigma-sup-of-epsilon-pis`, `epsilon-pi-sup`) →
  `epsInfty_eval_mono`, `isDirectedFamily_epsInfty_eval`,
  `dirSup_epsInfty_eval`, `isDirectedFamily_epsInfty_comp_piInfty`, `dirSup_epsInfty_comp_piInfty`
- §3.6 (`colimit`, `gs-are-cocone`, `g-infty`, `locally-small-bilimit`) →
  `isDirectedFamily_coconeEval`, `bilimitColimitDesc`,
  `bilimitColimitDesc_comp_epsInfty`, `bilimit_is_colimit`, `locallySmallOrderData_bilimit`,
  `isLocallySmallOrder_bilimit`

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2301_12405

/-! ## Deflations and embedding-projection pairs -/

/-- An endofunction `f : D → D` on a preordered type `D` is a deflation if `f x ≤ x` for all `x`. -/
def IsDeflation.{u} {D : Type u} [Preorder D] (f : D → D) : Prop := ∀ x : D, f x ≤ x
theorem isDeflation_def.{u} {D : Type u} [Preorder D] (f : D → D) :
    IsDeflation f = ∀ x : D, f x ≤ x := rfl
@[simp] theorem isDeflation_iff.{u} {D : Type u} [Preorder D] {f : D → D} :
    IsDeflation f ↔ ∀ x : D, f x ≤ x := Iff.rfl
/-- The identity map on any preordered type is a deflation. -/
theorem IsDeflation.id.{u} {D : Type u} [Preorder D] : IsDeflation (id : D → D) := fun _ ↦ le_rfl
/-- Composition of two deflations on a preordered type is a deflation. -/
theorem IsDeflation.comp.{u} {D : Type u} [Preorder D] {f g : D → D} (hg : IsDeflation g)
    (hf : IsDeflation f) : IsDeflation (g ∘ f) := fun x ↦ (hg (f x)).trans (hf x)

/-- An embedding-projection pair from a `v`-dcpo `D` to a `v`-dcpo `E`, consisting of `v`-Scott
continuous maps `emb : D → E` and `proj : E → D` with `proj ∘ emb = id` and `emb ∘ proj ≤ id`. -/
structure EpPair.{v, u₁, u₂} (D : Type u₁) (E : Type u₂)
    [PartialOrder D] [PartialOrder E] [IsVdcpo.{v} D] [IsVdcpo.{v} E] where
  /-- Scott continuous embedding `D → E`. -/
  emb : VScottHom.{v} D E
  /-- Scott continuous projection `E → D`. -/
  proj : VScottHom.{v} E D
  /-- `emb` is a section of `proj`: `proj (emb x) = x` for every `x : D`. -/
  proj_emb : ∀ x : D, proj (emb x) = x
  /-- `emb ∘ proj` is a deflation on `E`: `emb (proj y) ≤ y` for every `y : E`. -/
  emb_proj_le : ∀ y : E, emb (proj y) ≤ y

/-- Identity embedding-projection pair on a `v`-dcpo `D`. -/
def EpPair.id.{v, u} (D : Type u) [PartialOrder D] [IsVdcpo.{v} D] : EpPair.{v} D D :=
  ⟨VScottHom.id, VScottHom.id, fun _ ↦ rfl, fun _ ↦ le_rfl⟩

section EpPairAPI
universe v u₁ u₂ u₃ u₄
variable {D : Type u₁} {E : Type u₂} {F : Type u₃} {G : Type u₄}
  [PartialOrder D] [PartialOrder E] [PartialOrder F] [PartialOrder G]
  [IsVdcpo.{v} D] [IsVdcpo.{v} E] [IsVdcpo.{v} F] [IsVdcpo.{v} G]

/-- Two embedding-projection pairs are equal iff both underlying maps agree pointwise. -/
@[ext] theorem EpPair.ext {e₁ e₂ : EpPair.{v} D E} (he : ∀ x : D, e₁.emb x = e₂.emb x)
    (hp : ∀ y : E, e₁.proj y = e₂.proj y) : e₁ = e₂ := by
  have he' := VScottHom.ext he; have hp' := VScottHom.ext hp
  cases e₁; cases e₂; cases he'; cases hp'; rfl
@[simp] theorem EpPair.id_emb : (EpPair.id D : EpPair.{v} D D).emb = VScottHom.id := rfl
@[simp] theorem EpPair.id_proj : (EpPair.id D : EpPair.{v} D D).proj = VScottHom.id := rfl
@[simp] theorem EpPair.proj_emb_apply (ep : EpPair.{v} D E) (x : D) : ep.proj (ep.emb x) = x :=
  ep.proj_emb x
@[simp] theorem EpPair.proj_comp_emb (ep : EpPair.{v} D E) : ep.proj.comp ep.emb = VScottHom.id :=
  VScottHom.ext ep.proj_emb
/-- The composite `ep.emb ∘ ep.proj` is a deflation on `E`. -/
theorem EpPair.isDeflation_emb_comp_proj (ep : EpPair.{v} D E) : IsDeflation (ep.emb ∘ ep.proj) :=
  ep.emb_proj_le
/-- Bundled inequality `ep.emb.comp ep.proj ≤ VScottHom.id` in the exponential `E^E`. -/
theorem EpPair.emb_comp_proj_le_id (ep : EpPair.{v} D E) : ep.emb.comp ep.proj ≤ VScottHom.id :=
  ep.emb_proj_le
/-- Underlying `VScottRetract.{v} D E` induced by an embedding-projection pair. -/
def EpPair.isScottRetract (ep : EpPair.{v} D E) : VScottRetract.{v} D E :=
  ⟨ep.emb, ep.proj, ep.proj_emb⟩
/-- Underlying type-level `SectionRetract D E` induced by an embedding-projection pair. -/
def EpPair.toSectionRetract (ep : EpPair.{v} D E) : SectionRetract D E :=
  ep.isScottRetract.toSectionRetract
/-- Galois adjunction characterization `ep.emb x ≤ y ↔ x ≤ ep.proj y` of an e-p pair. -/
theorem EpPair.emb_le_iff_le_proj (ep : EpPair.{v} D E) {x : D} {y : E} :
    ep.emb x ≤ y ↔ x ≤ ep.proj y :=
  ⟨fun h ↦ by simpa using ep.proj.monotone h, fun h ↦ (ep.emb.monotone h).trans (ep.emb_proj_le y)⟩
/-- Every embedding-projection pair forms a Galois connection `ep.emb ⊣ ep.proj`. -/
theorem EpPair.galoisConnection (ep : EpPair.{v} D E) : GaloisConnection ep.emb ep.proj :=
  fun _ _ ↦ ep.emb_le_iff_le_proj
/-- The embedding of an e-p pair reflects and preserves the partial order. -/
@[simp] theorem EpPair.emb_le_iff (ep : EpPair.{v} D E) {x y : D} : ep.emb x ≤ ep.emb y ↔ x ≤ y :=
  ep.isScottRetract.sec_le_sec_iff
/-- The embedding of an e-p pair is injective. -/
theorem EpPair.emb_injective (ep : EpPair.{v} D E) : Function.Injective ep.emb :=
  ep.isScottRetract.sec_injective
/-- The embedding of an e-p pair is a HoTT embedding (`IsEmbeddingMap`). -/
theorem EpPair.isEmbeddingMap_emb (ep : EpPair.{v} D E) : IsEmbeddingMap ep.emb :=
  ep.toSectionRetract.isEmbeddingMap_sec (poset_isHSet E)
/-- The projection of an e-p pair is a surjection (`IsSurjection`). -/
theorem EpPair.isSurjection_proj (ep : EpPair.{v} D E) : IsSurjection ep.proj :=
  isSurjection_iff_surjective.mpr fun x ↦ ⟨ep.emb x, ep.proj_emb x⟩
/-- The embedding of an e-p pair uniquely determines its projection by Galois adjunction. -/
theorem EpPair.ext_of_emb_eq {e₁ e₂ : EpPair.{v} D E} (he : ∀ x : D, e₁.emb x = e₂.emb x) :
    e₁ = e₂ :=
  EpPair.ext he fun y ↦ le_antisymm
    (e₂.emb_le_iff_le_proj.mp (he (e₁.proj y) ▸ e₁.emb_proj_le y))
    (e₁.emb_le_iff_le_proj.mp ((he (e₂.proj y)).symm ▸ e₂.emb_proj_le y))
/-- The projection of an e-p pair uniquely determines its embedding by Galois adjunction. -/
theorem EpPair.ext_of_proj_eq {e₁ e₂ : EpPair.{v} D E} (hp : ∀ y : E, e₁.proj y = e₂.proj y) :
    e₁ = e₂ :=
  EpPair.ext (fun x ↦ le_antisymm
    (e₁.emb_le_iff_le_proj.mpr (hp (e₂.emb x) ▸ (e₂.proj_emb x).ge))
    (e₂.emb_le_iff_le_proj.mpr ((hp (e₁.emb x)).symm ▸ (e₁.proj_emb x).ge))) hp
/-- Between pointed `v`-dcpos, the embedding of any e-p pair preserves `⊥`. -/
@[simp] theorem EpPair.emb_bot [OrderBot D] [OrderBot E] (ep : EpPair.{v} D E) : ep.emb ⊥ = ⊥ :=
  le_antisymm (ep.emb_le_iff_le_proj.mpr bot_le) bot_le
/-- Between pointed `v`-dcpos, the embedding of any e-p pair is strict. -/
theorem EpPair.isStrictMap_emb [OrderBot D] [OrderBot E] (ep : EpPair.{v} D E) :
    IsStrictMap ep.emb := ep.emb_bot
/-- Composition of embedding-projection pairs (`D → E` followed by `E → F`). -/
def EpPair.comp (ep₂ : EpPair.{v} E F) (ep₁ : EpPair.{v} D E) : EpPair.{v} D F :=
  ⟨ep₂.emb.comp ep₁.emb, ep₁.proj.comp ep₂.proj, fun _ ↦ by simp,
   fun z ↦ (ep₂.emb.monotone (ep₁.emb_proj_le (ep₂.proj z))).trans (ep₂.emb_proj_le z)⟩
/-- Diagrammatic composition of embedding-projection pairs (`ep₁.trans ep₂ = ep₂.comp ep₁`). -/
def EpPair.trans (ep₁ : EpPair.{v} D E) (ep₂ : EpPair.{v} E F) : EpPair.{v} D F := ep₂.comp ep₁
@[simp] theorem EpPair.comp_emb (ep₂ : EpPair.{v} E F) (ep₁ : EpPair.{v} D E) :
    (ep₂.comp ep₁).emb = ep₂.emb.comp ep₁.emb := rfl
@[simp] theorem EpPair.comp_proj (ep₂ : EpPair.{v} E F) (ep₁ : EpPair.{v} D E) :
    (ep₂.comp ep₁).proj = ep₁.proj.comp ep₂.proj := rfl
@[simp] theorem EpPair.comp_id (ep : EpPair.{v} D E) : ep.comp (EpPair.id D) = ep := by ext <;> rfl
@[simp] theorem EpPair.id_comp (ep : EpPair.{v} D E) : (EpPair.id E).comp ep = ep := by ext <;> rfl
theorem EpPair.comp_assoc (ep₃ : EpPair.{v} F G) (ep₂ : EpPair.{v} E F) (ep₁ : EpPair.{v} D E) :
    (ep₃.comp ep₂).comp ep₁ = ep₃.comp (ep₂.comp ep₁) := by ext <;> rfl
/-- Promote any `VdcpoIso` to an embedding-projection pair. -/
def VdcpoIso.toEpPair (e : VdcpoIso.{v} D E) : EpPair.{v} D E :=
  ⟨e.toHom, e.invHom, e.left_inv, fun y ↦ (e.right_inv y).le⟩
/-- Canonical embedding-projection pair `D → D × E` sending `x ↦ (x, ⊥)` and `(x, y) ↦ x`. -/
def EpPair.fstProdBot [OrderBot E] : EpPair.{v} D (D × E) :=
  ⟨VScottHom.prodMk VScottHom.id (VScottHom.const ⊥), VScottHom.fst, fun _ ↦ rfl,
   fun _ ↦ ⟨le_rfl, bot_le⟩⟩
@[simp] theorem EpPair.fstProdBot_emb_apply [OrderBot E] (x : D) :
    (EpPair.fstProdBot : EpPair.{v} D (D × E)).emb x = (x, ⊥) := rfl
@[simp] theorem EpPair.fstProdBot_proj_apply [OrderBot E] (p : D × E) :
    (EpPair.fstProdBot : EpPair.{v} D (D × E)).proj p = p.1 := rfl
end EpPairAPI

/-! ## Directed preorders, diagrams of dcpos with e-p pairs, and sequential chains -/

/-- A preordered index type `I` is directed if `id : I → I` is a directed family. -/
def IsDirectedPreorder.{v} (I : Type v) [Preorder I] : Prop := IsDirectedFamily (id : I → I)
theorem isDirectedPreorder_def.{v} (I : Type v) [Preorder I] :
    IsDirectedPreorder I = IsDirectedFamily (id : I → I) := rfl
theorem isDirectedPreorder_iff.{v} {I : Type v} [Preorder I] :
    IsDirectedPreorder I ↔ Nonempty I ∧ ∀ i j : I, ∃ k : I, i ≤ k ∧ j ≤ k := Iff.rfl
theorem IsDirectedPreorder.nonempty.{v} {I : Type v} [Preorder I] (hI : IsDirectedPreorder I) :
    Nonempty I := hI.1
theorem IsDirectedPreorder.semidirected.{v} {I : Type v} [Preorder I] (hI : IsDirectedPreorder I) :
    IsSemidirected (id : I → I) := hI.2
theorem IsDirectedPreorder.exists_ge.{v} {I : Type v} [Preorder I] (hI : IsDirectedPreorder I)
    (i j : I) : ∃ k : I, i ≤ k ∧ j ≤ k := hI.2 i j
theorem IsDirectedPreorder.comp_monotone.{v, u} {I : Type v} [Preorder I] {P : Type u} [Preorder P]
    (hI : IsDirectedPreorder I) {f : I → P} (hf : Monotone f) : IsDirectedFamily f :=
  IsDirectedFamily.comp_monotone hI hf
/-- `(ℕ, ≤)` is a directed preorder. -/
theorem isDirectedPreorder_nat : IsDirectedPreorder ℕ :=
  ⟨⟨0⟩, fun m n ↦ ⟨max m n, Nat.le_max_left m n, Nat.le_max_right m n⟩⟩
/-- `PUnit` is a directed preorder. -/
theorem isDirectedPreorder_punit.{v} : IsDirectedPreorder PUnit.{v + 1} :=
  ⟨⟨PUnit.unit⟩, fun _ _ ↦ ⟨PUnit.unit, le_rfl, le_rfl⟩⟩
/-- Every nonempty join-semilattice is a directed preorder. -/
theorem isDirectedPreorder_of_semilatticeSup.{v} (I : Type v) [SemilatticeSup I] [Nonempty I] :
    IsDirectedPreorder I := ⟨‹Nonempty I›, fun i j ↦ ⟨i ⊔ j, le_sup_left, le_sup_right⟩⟩

/-- An `(I, ≤)`-indexed diagram of `v`-dcpos equipped with compatible embedding-projection pairs. -/
structure EpDiagram.{v, u} (I : Type v) [Preorder I] (D : I → Type u)
    [∀ i, PartialOrder (D i)] [∀ i, IsVdcpo.{v} (D i)] where
  /-- Embedding-projection pair `(ε_{i,j}, π_{i,j})` from `D i` to `D j` whenever `i ≤ j`. -/
  ep : ∀ {i j : I}, i ≤ j → EpPair.{v} (D i) (D j)
  /-- Identity compatibility: `ε_{i,i} = id` and `π_{i,i} = id`. -/
  ep_refl : ∀ (i : I) (x : D i), (ep (le_refl i)).emb x = x ∧ (ep (le_refl i)).proj x = x
  /-- Functoriality of embeddings: `ε_{i,k} = ε_{j,k} ∘ ε_{i,j}` for `i ≤ j ≤ k`. -/
  emb_comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : D i),
    (ep (hij.trans hjk)).emb x = (ep hjk).emb ((ep hij).emb x)
  /-- Contravariant functoriality of projections: `π_{i,k} = π_{i,j} ∘ π_{j,k}` for `i ≤ j ≤ k`. -/
  proj_comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (y : D k),
    (ep (hij.trans hjk)).proj y = (ep hij).proj ((ep hjk).proj y)

/-- Constant diagram of `v`-dcpos over `I` with carrier `E` and identity e-p pairs. -/
def EpDiagram.const.{v, u} (I : Type v) [Preorder I] (E : Type u) [PartialOrder E] [IsVdcpo.{v} E] :
    EpDiagram.{v, u} I (fun _ ↦ E) :=
  ⟨fun _ ↦ EpPair.id E, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

section EpDiagramAPI
universe v u
variable {I : Type v} [Preorder I] {D : I → Type u}
  [∀ i, PartialOrder (D i)] [∀ i, IsVdcpo.{v} (D i)]

theorem EpDiagram.emb_refl (diag : EpDiagram.{v, u} I D) (i : I) (h : i ≤ i) (x : D i) :
    (diag.ep h).emb x = x := (diag.ep_refl i x).1
theorem EpDiagram.proj_refl (diag : EpDiagram.{v, u} I D) (i : I) (h : i ≤ i) (x : D i) :
    (diag.ep h).proj x = x := (diag.ep_refl i x).2
@[simp] theorem EpDiagram.ep_self (diag : EpDiagram.{v, u} I D) (i : I) (h : i ≤ i) :
    diag.ep h = EpPair.id (D i) := EpPair.ext (diag.emb_refl i h) (diag.proj_refl i h)
theorem EpDiagram.ep_comp (diag : EpDiagram.{v, u} I D) {i j k : I} (hij : i ≤ j) (hjk : j ≤ k)
    (hik : i ≤ k) : diag.ep hik = (diag.ep hjk).comp (diag.ep hij) :=
  EpPair.ext (diag.emb_comp hij hjk) (diag.proj_comp hij hjk)
/-- Construct an `EpDiagram` from `emb` compatibility, deducing `proj` identities via adjunction. -/
def EpDiagram.mkOfEmb (ep : ∀ {i j : I}, i ≤ j → EpPair.{v} (D i) (D j))
    (emb_refl : ∀ (i : I) (x : D i), (ep (le_refl i)).emb x = x)
    (emb_comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : D i),
      (ep (hij.trans hjk)).emb x = (ep hjk).emb ((ep hij).emb x)) : EpDiagram.{v, u} I D :=
  ⟨ep, fun i x ↦ ⟨emb_refl i x, congrArg (fun e : EpPair.{v} (D i) (D i) ↦ e.proj x)
      (EpPair.ext_of_emb_eq (emb_refl i) : ep (le_refl i) = EpPair.id (D i))⟩,
   emb_comp, fun hij hjk y ↦ congrArg (fun e : EpPair.{v} (D _) (D _) ↦ e.proj y)
      (EpPair.ext_of_emb_eq (emb_comp hij hjk) : ep (hij.trans hjk) = (ep hjk).comp (ep hij))⟩
end EpDiagramAPI

section NatChainDiagram
universe v u
variable {D : ℕ → Type u} [∀ n, PartialOrder (D n)] [∀ n, IsVdcpo.{v} (D n)]
  (epSucc : ∀ n : ℕ, EpPair.{v} (D n) (D (n + 1)))

/-- Finite composite `(ε_{n,m}, π_{n,m})` of step e-p pairs `epSucc k : D k → D (k + 1)`. -/
def natChainEp (n : ℕ) : ∀ (m : ℕ), n ≤ m → EpPair.{v} (D n) (D m)
  | m, h => if hEq : n = m then hEq ▸ EpPair.id (D n) else match m with
    | 0 => False.elim (hEq (Nat.eq_zero_of_le_zero h))
    | m' + 1 => (epSucc m').comp
        (natChainEp n m' (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hEq)))
@[simp] theorem natChainEp_self (n : ℕ) (h : n ≤ n) : natChainEp epSucc n n h = EpPair.id (D n) :=
  by unfold natChainEp; simp
theorem natChainEp_succ_right {n m : ℕ} (h : n ≤ m) (h' : n ≤ m + 1 := Nat.le_succ_of_le h) :
    natChainEp epSucc n (m + 1) h' = (epSucc m).comp (natChainEp epSucc n m h) := by
  conv_lhs => unfold natChainEp
  exact dite_eq_right_of_eq_false (eq_false (Nat.ne_of_lt (Nat.lt_succ_of_le h)))
@[simp] theorem natChainEp_succ (n : ℕ) (h : n ≤ n + 1 := Nat.le_succ n) :
    natChainEp epSucc n (n + 1) h = epSucc n := by
  rw [natChainEp_succ_right epSucc (le_refl n) h, natChainEp_self, EpPair.comp_id]
theorem natChainEp_comp {i j : ℕ} (hij : i ≤ j) : ∀ {k : ℕ} (hjk : j ≤ k) (hik : i ≤ k),
    natChainEp epSucc i k hik = (natChainEp epSucc j k hjk).comp (natChainEp epSucc i j hij)
  | k, hjk, hik => by
    by_cases hEq : j = k
    · subst hEq; simp
    · cases k with
      | zero => exact False.elim (hEq (Nat.eq_zero_of_le_zero hjk))
      | succ k' =>
        have hjk' : j ≤ k' := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hjk hEq)
        rw [natChainEp_succ_right epSucc (hij.trans hjk') hik,
            natChainEp_succ_right epSucc hjk' hjk,
            natChainEp_comp hij hjk' (hij.trans hjk'), EpPair.comp_assoc]
theorem natChainEp_succ_left {n m : ℕ} (h : n + 1 ≤ m) (h' : n ≤ m := (Nat.le_succ n).trans h) :
    natChainEp epSucc n m h' = (natChainEp epSucc (n + 1) m h).comp (epSucc n) := by
  rw [natChainEp_comp epSucc (Nat.le_succ n) h h', natChainEp_succ]
end NatChainDiagram

/-- Construct a sequential `ℕ`-indexed `EpDiagram` of `0`-dcpos from step embedding-projection
pairs `epSucc : ∀ n : ℕ, EpPair.{0} (D n) (D (n + 1))`. -/
def EpDiagram.ofNatChain.{u} {D : ℕ → Type u} [∀ n, PartialOrder (D n)] [∀ n, IsVdcpo.{0} (D n)]
    (epSucc : ∀ n : ℕ, EpPair.{0} (D n) (D (n + 1))) : EpDiagram.{0, u} ℕ D where
  ep {_ _} hij := natChainEp epSucc _ _ hij
  ep_refl _ _ := by simp
  emb_comp hij hjk _ := by rw [natChainEp_comp epSucc hij hjk (hij.trans hjk)]; rfl
  proj_comp hij hjk _ := by rw [natChainEp_comp epSucc hij hjk (hij.trans hjk)]; rfl

section OfNatChainAPI
universe u
variable {D : ℕ → Type u} [∀ n, PartialOrder (D n)] [∀ n, IsVdcpo.{0} (D n)]
  (epSucc : ∀ n : ℕ, EpPair.{0} (D n) (D (n + 1)))

@[simp] theorem EpDiagram.ofNatChain_ep_succ (n : ℕ) (h : n ≤ n + 1 := Nat.le_succ n) :
    (EpDiagram.ofNatChain epSucc).ep h = epSucc n := natChainEp_succ epSucc n h
theorem EpDiagram.ofNatChain_ep_succ_right {n m : ℕ} (h : n ≤ m)
    (h' : n ≤ m + 1 := Nat.le_succ_of_le h) :
    (EpDiagram.ofNatChain epSucc).ep h' = (epSucc m).comp ((EpDiagram.ofNatChain epSucc).ep h) :=
  natChainEp_succ_right epSucc h h'
theorem EpDiagram.ofNatChain_ep_succ_left {n m : ℕ} (h : n + 1 ≤ m)
    (h' : n ≤ m := (Nat.le_succ n).trans h) :
    (EpDiagram.ofNatChain epSucc).ep h' = ((EpDiagram.ofNatChain epSucc).ep h).comp (epSucc n) :=
  natChainEp_succ_left epSucc h h'
/-- Strictness of single-step projections `(epSucc n).proj` lifts to all `n ≤ m`. -/
theorem EpDiagram.isStrictMap_ofNatChain_proj [∀ n, OrderBot (D n)]
    (hstrict : ∀ n : ℕ, IsStrictMap (epSucc n).proj) {n m : ℕ} (h : n ≤ m) :
    IsStrictMap ((EpDiagram.ofNatChain epSucc).ep h).proj := by
  induction m with
  | zero => cases Nat.eq_zero_of_le_zero h; exact isStrictMap_id
  | succ m' ih =>
    by_cases hEq : n = m' + 1
    · subst hEq; simp
    · have hle : n ≤ m' := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hEq)
      rw [EpDiagram.ofNatChain_ep_succ_right epSucc hle h]; exact (ih hle).comp (hstrict m')
/-- Single-step cone compatibility `(epSucc n).proj ∘ f (n + 1) = f n` lifts to all `n ≤ m`. -/
theorem EpDiagram.ofNatChain_cone_of_succ.{u'} {E : Type u'} [PartialOrder E] [IsVdcpo.{0} E]
    (f : ∀ n : ℕ, VScottHom.{0} E (D n))
    (hf : ∀ n : ℕ, (epSucc n).proj.comp (f (n + 1)) = f n) ⦃n m : ℕ⦄ (h : n ≤ m) :
    ((EpDiagram.ofNatChain epSucc).ep h).proj.comp (f m) = f n := by
  induction m with
  | zero => cases Nat.eq_zero_of_le_zero h; simp
  | succ m' ih =>
    by_cases hEq : n = m' + 1
    · subst hEq; simp
    · have hle : n ≤ m' := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hEq)
      rw [EpDiagram.ofNatChain_ep_succ_right epSucc hle h, EpPair.comp_proj, VScottHom.comp_assoc,
          hf m', ih hle]
/-- Single-step cocone compatibility `g (n + 1) ∘ (epSucc n).emb = g n` lifts to all `n ≤ m`. -/
theorem EpDiagram.ofNatChain_cocone_of_succ.{u'} {E : Type u'} [PartialOrder E] [IsVdcpo.{0} E]
    (g : ∀ n : ℕ, VScottHom.{0} (D n) E)
    (hg : ∀ n : ℕ, (g (n + 1)).comp (epSucc n).emb = g n) ⦃n m : ℕ⦄ (h : n ≤ m) :
    (g m).comp ((EpDiagram.ofNatChain epSucc).ep h).emb = g n := by
  induction m with
  | zero => cases Nat.eq_zero_of_le_zero h; simp
  | succ m' ih =>
    by_cases hEq : n = m' + 1
    · subst hEq; simp
    · have hle : n ≤ m' := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hEq)
      rw [EpDiagram.ofNatChain_ep_succ_right epSucc hle h, EpPair.comp_emb,
          ← VScottHom.comp_assoc, hg m', ih hle]
end OfNatChainAPI

/-! ## The bilimit `DcpoBilimit`, projections `piInfty`, and embeddings `epsInfty` -/

/-- The bilimit carrier `D_∞` of an embedding-projection diagram `diag`, consisting of compatible
dependent sections `σ : ∀ i : I, D i` satisfying `π_{i,j}(σ j) = σ i` whenever `i ≤ j`. -/
def DcpoBilimit.{v, u} {I : Type v} [Preorder I] {D : I → Type u}
    [∀ i, PartialOrder (D i)] [∀ i, IsVdcpo.{v} (D i)]
    (diag : EpDiagram.{v, u} I D) : Type (max v u) :=
  { σ : ∀ i : I, D i // ∀ ⦃i j : I⦄ (hij : i ≤ j), (diag.ep hij).proj (σ j) = σ i }

section BilimitCore
universe v u
variable {I : Type v} [Preorder I] {D : I → Type u}
  [∀ i, PartialOrder (D i)] [∀ i, IsVdcpo.{v} (D i)]

/-- Construct an element of `DcpoBilimit diag` from a compatible dependent family `σ`. -/
def DcpoBilimit.mk {diag : EpDiagram.{v, u} I D} (σ : ∀ i : I, D i)
    (hσ : ∀ ⦃i j : I⦄ (hij : i ≤ j), (diag.ep hij).proj (σ j) = σ i) : DcpoBilimit diag := ⟨σ, hσ⟩
instance instDFunLikeDcpoBilimit (diag : EpDiagram.{v, u} I D) : DFunLike (DcpoBilimit diag) I D :=
  ⟨Subtype.val, Subtype.val_injective⟩
@[ext] theorem DcpoBilimit.ext {diag : EpDiagram.{v, u} I D} {σ τ : DcpoBilimit diag}
    (h : ∀ i : I, σ i = τ i) : σ = τ := DFunLike.ext σ τ h
@[simp] theorem DcpoBilimit.mk_apply {diag : EpDiagram.{v, u} I D} (σ : ∀ i : I, D i)
    (hσ : ∀ ⦃i j : I⦄ (hij : i ≤ j), (diag.ep hij).proj (σ j) = σ i) (i : I) :
    DcpoBilimit.mk σ hσ i = σ i := rfl
@[simp] theorem DcpoBilimit.coe_mk {diag : EpDiagram.{v, u} I D} (σ : ∀ i : I, D i)
    (hσ : ∀ ⦃i j : I⦄ (hij : i ≤ j), (diag.ep hij).proj (σ j) = σ i) :
    ⇑(DcpoBilimit.mk σ hσ) = σ := rfl
/-- Defining projection-compatibility equation `π_{i,j}(σ j) = σ i` of `σ : DcpoBilimit diag`. -/
theorem DcpoBilimit.proj_apply {diag : EpDiagram.{v, u} I D} (σ : DcpoBilimit diag)
    {i j : I} (hij : i ≤ j) : (diag.ep hij).proj (σ j) = σ i := σ.2 hij
/-- `DcpoBilimit diag` embeds into `∀ i : I, D i` via `Subtype.val`. -/
theorem isEmbeddingMap_dcpoBilimit_val (diag : EpDiagram.{v, u} I D) :
    IsEmbeddingMap (Subtype.val : DcpoBilimit diag → ∀ i : I, D i) := isEmbeddingMap_subtype_val
/-- Pointwise partial order on `DcpoBilimit diag`. -/
instance instPartialOrderDcpoBilimit (diag : EpDiagram.{v, u} I D) :
    PartialOrder (DcpoBilimit diag) where
  le σ τ := ∀ i : I, σ i ≤ τ i
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ i := (h₁ i).trans (h₂ i)
  le_antisymm _ _ h₁ h₂ := DcpoBilimit.ext fun i ↦ le_antisymm (h₁ i) (h₂ i)
@[simp] theorem DcpoBilimit.le_def {diag : EpDiagram.{v, u} I D} {σ τ : DcpoBilimit diag} :
    σ ≤ τ ↔ ∀ i : I, σ i ≤ τ i := Iff.rfl
/-- Evaluation at `i : I` preserves directedness of families in `DcpoBilimit diag`. -/
theorem DcpoBilimit.isDirectedFamily_eval {diag : EpDiagram.{v, u} I D} {A : Type v}
    (α : A → DcpoBilimit diag) (hα : IsDirectedFamily α) (i : I) :
    IsDirectedFamily (fun a : A ↦ α a i) :=
  ⟨hα.nonempty, fun a₁ a₂ ↦ let ⟨a₃, h₁, h₂⟩ := hα.semidirected a₁ a₂; ⟨a₃, h₁ i, h₂ i⟩⟩
/-- Pointwise directed supremum in `DcpoBilimit diag`. -/
noncomputable def bilimitDirSup {diag : EpDiagram.{v, u} I D} {A : Type v}
    (α : A → DcpoBilimit diag) (hα : IsDirectedFamily α) : DcpoBilimit diag :=
  DcpoBilimit.mk (fun i ↦ dirSup (fun a ↦ α a i) (DcpoBilimit.isDirectedFamily_eval α hα i))
    fun ⦃i j⦄ hij ↦ by
      rw [(diag.ep hij).proj.map_dirSup]; refine IsSupFamily.dirSup_eq _ ?_
      have hcomp : (diag.ep hij).proj ∘ (fun a ↦ α a j) = fun a ↦ α a i :=
        funext fun a ↦ (α a).proj_apply hij
      rw [hcomp]; exact isSupFamily_dirSup _ (DcpoBilimit.isDirectedFamily_eval α hα i)
private theorem isSupFamily_bilimitDirSup {diag : EpDiagram.{v, u} I D} {A : Type v}
    (α : A → DcpoBilimit diag) (hα : IsDirectedFamily α) : IsSupFamily α (bilimitDirSup α hα) :=
  ⟨fun a i ↦ le_dirSup (fun b ↦ α b i) (DcpoBilimit.isDirectedFamily_eval α hα i) a,
   fun _ hτ i ↦ dirSup_le _ (DcpoBilimit.isDirectedFamily_eval α hα i) fun a ↦ hτ a i⟩
/-- `DcpoBilimit diag` is `v`-directed complete with suprema computed pointwise. -/
instance instIsVdcpoDcpoBilimit (diag : EpDiagram.{v, u} I D) :
    IsVdcpo.{v, max v u} (DcpoBilimit diag) :=
  ⟨fun α hα ↦ ⟨bilimitDirSup α hα, isSupFamily_bilimitDirSup α hα⟩⟩
@[simp] theorem DcpoBilimit.dirSup_apply {diag : EpDiagram.{v, u} I D} {A : Type v}
    (α : A → DcpoBilimit diag) (hα : IsDirectedFamily α) (i : I) :
    (dirSup α hα) i = dirSup (fun a ↦ α a i) (DcpoBilimit.isDirectedFamily_eval α hα i) :=
  congrArg (· i) (IsSupFamily.dirSup_eq hα (isSupFamily_bilimitDirSup α hα))
@[simp] theorem DcpoBilimit.natChainSup_apply {diag : EpDiagram.{v, u} I D}
    (c : ℕ → DcpoBilimit diag) (hc : Monotone c) (i : I) :
    (natChainSup.{v} c hc) i = natChainSup.{v} (fun n ↦ c n i) (fun _ _ hmn ↦ hc hmn i) := by
  change (dirSup (liftNatChain.{v} c) (isDirectedFamily_liftNatChain hc)) i = _
  rw [DcpoBilimit.dirSup_apply]; rfl
/-- Pointed `OrderBot` structure on `DcpoBilimit diag` when all projections are strict. -/
@[instance_reducible] def DcpoBilimit.orderBotOfStrict (diag : EpDiagram.{v, u} I D)
    [∀ i, OrderBot (D i)] (hstrict : ∀ ⦃i j : I⦄ (hij : i ≤ j), IsStrictMap (diag.ep hij).proj) :
    OrderBot (DcpoBilimit diag) :=
  { bot := DcpoBilimit.mk (fun _ ↦ ⊥) fun ⦃_ _⦄ hij ↦ hstrict hij, bot_le := fun _ _ ↦ bot_le }
/-- Component evaluation `σ ↦ σ i` on `DcpoBilimit diag` is `v`-Scott continuous. -/
theorem isVdcpoContinuous_piInfty (diag : EpDiagram.{v, u} I D) (i : I) :
    IsVdcpoContinuous.{v} (fun σ : DcpoBilimit diag ↦ σ i) := by
  have hm : Monotone (fun σ : DcpoBilimit diag ↦ σ i) := fun _ _ h ↦ h i
  rw [isVdcpoContinuous_of_monotone_iff.{v} hm]; intro _ α hα
  exact (DcpoBilimit.dirSup_apply α hα i).le
/-- Canonical `v`-Scott continuous projection `π_{i,∞} : DcpoBilimit diag → D i`. -/
def piInfty (diag : EpDiagram.{v, u} I D) (i : I) : VScottHom.{v} (DcpoBilimit diag) (D i) :=
  ⟨fun σ ↦ σ i, isVdcpoContinuous_piInfty diag i⟩
@[simp] theorem piInfty_apply (diag : EpDiagram.{v, u} I D) (i : I) (σ : DcpoBilimit diag) :
    piInfty diag i σ = σ i := rfl

/-! ### Auxiliary constant map `kappaAux`, truncation factorization `rhoMap`, and `epsInfty` -/

/-- Auxiliary map `κ_{i,j}^x : { k : I // i ≤ k ∧ j ≤ k } → D j` (`k ↦ π_{j,k}(ε_{i,k}(x))`). -/
def kappaAux (diag : EpDiagram.{v, u} I D) (i j : I) (x : D i)
    (w : { k : I // i ≤ k ∧ j ≤ k }) : D j := (diag.ep w.2.2).proj ((diag.ep w.2.1).emb x)
@[simp] theorem kappaAux_apply (diag : EpDiagram.{v, u} I D) (i j : I) (x : D i)
    (w : { k : I // i ≤ k ∧ j ≤ k }) :
    kappaAux diag i j x w = (diag.ep w.2.2).proj ((diag.ep w.2.1).emb x) := rfl
/-- When `I` is semidirected, `kappaAux diag i j x` is weakly constant (`IsConstantMap`). -/
theorem isConstantMap_kappaAux (diag : EpDiagram.{v, u} I D)
    (hsemi : IsSemidirected (id : I → I)) (i j : I) (x : D i) :
    IsConstantMap (kappaAux diag i j x) := by
  rintro ⟨k₁, hik₁, hjk₁⟩ ⟨k₂, hik₂, hjk₂⟩; obtain ⟨k, hk₁k, hk₂k⟩ := hsemi k₁ k₂
  have step : ∀ {k₀ : I} (hik₀ : i ≤ k₀) (hjk₀ : j ≤ k₀) (hk₀k : k₀ ≤ k),
      (diag.ep hjk₀).proj ((diag.ep hik₀).emb x) =
        (diag.ep (hjk₀.trans hk₀k)).proj ((diag.ep (hik₀.trans hk₀k)).emb x) := fun hik₀ hjk₀ hk₀k ↦
    by rw [← (diag.ep hk₀k).proj_emb_apply ((diag.ep hik₀).emb x),
           ← diag.emb_comp hik₀ hk₀k, ← diag.proj_comp hjk₀ hk₀k]
  exact (step hik₁ hjk₁ hk₁k).trans (step hik₂ hjk₂ hk₂k).symm
/-- Unique factorization of `kappaAux diag i j x` through `Trunc { k : I // i ≤ k ∧ j ≤ k }`. -/
theorem kappaAux_factors_through_trunc (diag : EpDiagram.{v, u} I D)
    (hsemi : IsSemidirected (id : I → I)) (i j : I) (x : D i) :
    ∃! g : Trunc { k : I // i ≤ k ∧ j ≤ k } → D j,
      ∀ w, g (Trunc.mk w) = kappaAux diag i j x w :=
  constant_map_to_set_factors_through_trunc (kappaAux diag i j x) (poset_isHSet (D j))
    (isConstantMap_kappaAux diag hsemi i j x)
/-- Computable factorization `Trunc { k : I // i ≤ k ∧ j ≤ k } → D j` via `factorThroughTrunc`. -/
def kappaFactorTrunc (diag : EpDiagram.{v, u} I D) (hsemi : IsSemidirected (id : I → I))
    (i j : I) (x : D i) : Trunc { k : I // i ≤ k ∧ j ≤ k } → D j :=
  factorThroughTrunc (kappaAux diag i j x) (isConstantMap_kappaAux diag hsemi i j x)
/-- Auxiliary transition map `ρ_{i,j} : D i → D j` induced via `factorThroughTrunc`. -/
noncomputable def rhoMap (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    (i j : I) (x : D i) : D j :=
  kappaFactorTrunc diag hI.semidirected i j x
    (Classical.choice (nonempty_trunc_iff.mpr (let ⟨k, hk⟩ := hI.exists_ge i j; ⟨⟨k, hk⟩⟩)))
/-- Defining computation rule `ρ_{i,j}(x) = π_{j,k}(ε_{i,k}(x))` whenever `i ≤ k` and `j ≤ k`. -/
theorem rhoMap_eq_of_le {diag : EpDiagram.{v, u} I D} {hI : IsDirectedPreorder I}
    {i j k : I} (hik : i ≤ k) (hjk : j ≤ k) (x : D i) :
    rhoMap diag hI i j x = (diag.ep hjk).proj ((diag.ep hik).emb x) := by
  let t : Trunc { k' : I // i ≤ k' ∧ j ≤ k' } :=
    Classical.choice (nonempty_trunc_iff.mpr (let ⟨k', hk'⟩ := hI.exists_ge i j; ⟨⟨k', hk'⟩⟩))
  change kappaFactorTrunc diag hI.semidirected i j x t = _
  rw [Subsingleton.elim t (Trunc.mk ⟨k, hik, hjk⟩)]; rfl
theorem rhoMap_of_le {diag : EpDiagram.{v, u} I D} {hI : IsDirectedPreorder I}
    {i j : I} (hij : i ≤ j) (x : D i) : rhoMap diag hI i j x = (diag.ep hij).emb x := by
  rw [rhoMap_eq_of_le hij (le_refl j) x, diag.proj_refl]
theorem rhoMap_of_ge {diag : EpDiagram.{v, u} I D} {hI : IsDirectedPreorder I}
    {i j : I} (hji : j ≤ i) (x : D i) : rhoMap diag hI i j x = (diag.ep hji).proj x := by
  rw [rhoMap_eq_of_le (le_refl i) hji x, diag.emb_refl]

section DirectedBilimit
variable (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)

@[simp] theorem rhoMap_self (i : I) (x : D i) : rhoMap diag hI i i x = x := by
  rw [rhoMap_eq_of_le (le_refl i) (le_refl i) x, diag.emb_refl, diag.proj_refl]
/-- Underlying function `ε_{i,∞} : D i → DcpoBilimit diag` sending `x` to `j ↦ ρ_{i,j}(x)`. -/
noncomputable def epsInftyFun (i : I) (x : D i) : DcpoBilimit diag :=
  DcpoBilimit.mk (fun j ↦ rhoMap diag hI i j x) fun ⦃_ j₂⦄ hj₁₂ ↦ by
    obtain ⟨k, hik, hj₂k⟩ := hI.exists_ge i j₂
    rw [rhoMap_eq_of_le hik hj₂k, ← diag.proj_comp hj₁₂ hj₂k,
        ← rhoMap_eq_of_le hik (hj₁₂.trans hj₂k)]
/-- `rhoMap diag hI i j : D i → D j` is `v`-Scott continuous for all `i, j : I`. -/
theorem isVdcpoContinuous_rhoMap (i j : I) : IsVdcpoContinuous.{v} (rhoMap diag hI i j) := by
  obtain ⟨k, hik, hjk⟩ := hI.exists_ge i j
  have heq : rhoMap diag hI i j = ⇑((diag.ep hjk).proj.comp (diag.ep hik).emb) :=
    funext (rhoMap_eq_of_le hik hjk)
  rw [heq]; intro _ α hα; exact ((diag.ep hjk).proj.comp (diag.ep hik).emb).continuous α hα
/-- Bundled `v`-Scott continuous transition map `ρ_{i,j} : VScottHom.{v} (D i) (D j)`. -/
noncomputable def rhoScottHom (i j : I) : VScottHom.{v} (D i) (D j) :=
  ⟨rhoMap diag hI i j, isVdcpoContinuous_rhoMap diag hI i j⟩
@[simp] theorem rhoScottHom_apply (i j : I) (x : D i) :
    rhoScottHom diag hI i j x = rhoMap diag hI i j x := rfl
/-- `epsInftyFun diag hI i : D i → DcpoBilimit diag` is `v`-Scott continuous for every `i : I`. -/
theorem isVdcpoContinuous_epsInftyFun (i : I) : IsVdcpoContinuous.{v} (epsInftyFun diag hI i) := by
  have hm : Monotone (epsInftyFun diag hI i) :=
    fun _ _ hxy j ↦ (rhoScottHom diag hI i j).monotone hxy
  rw [isVdcpoContinuous_of_monotone_iff.{v} hm]; intro _ α hα j; rw [DcpoBilimit.dirSup_apply]
  change rhoScottHom diag hI i j (dirSup α hα) ≤ _
  rw [(rhoScottHom diag hI i j).map_dirSup α hα]; exact dirSup_mono _ _ fun _ ↦ le_rfl
/-- Canonical `v`-Scott continuous embedding `ε_{i,∞} : VScottHom.{v} (D i) (DcpoBilimit diag)`. -/
noncomputable def epsInfty (i : I) : VScottHom.{v} (D i) (DcpoBilimit diag) :=
  ⟨epsInftyFun diag hI i, isVdcpoContinuous_epsInftyFun diag hI i⟩
@[simp] theorem epsInfty_apply (i : I) (x : D i) (j : I) :
    epsInfty diag hI i x j = rhoMap diag hI i j x := rfl
theorem epsInfty_apply_self (i : I) (x : D i) : epsInfty diag hI i x i = x :=
  rhoMap_self diag hI i x
/-- `ε_{i,∞}` is a section of `π_{i,∞}` (`π_{i,∞}(ε_{i,∞}(x)) = x`). -/
theorem piInfty_epsInfty (i : I) (x : D i) : piInfty diag i (epsInfty diag hI i x) = x :=
  rhoMap_self diag hI i x
/-- `ε_{i,∞} ∘ π_{i,∞}` is a deflation on `DcpoBilimit diag`. -/
theorem epsInfty_piInfty_le (i : I) (σ : DcpoBilimit diag) :
    epsInfty diag hI i (piInfty diag i σ) ≤ σ := fun j ↦ by
  obtain ⟨k, hik, hjk⟩ := hI.exists_ge i j
  rw [epsInfty_apply, piInfty_apply, rhoMap_eq_of_le hik hjk, ← σ.proj_apply hik,
      ← σ.proj_apply hjk]
  exact (diag.ep hjk).proj.monotone ((diag.ep hik).emb_proj_le (σ k))
/-- Canonical embedding-projection pair `(ε_{i,∞}, π_{i,∞})` from `D i` to `DcpoBilimit diag`. -/
noncomputable def epPairInfty (i : I) : EpPair.{v} (D i) (DcpoBilimit diag) :=
  ⟨epsInfty diag hI i, piInfty diag i, piInfty_epsInfty diag hI i, epsInfty_piInfty_le diag hI i⟩
@[simp] theorem epPairInfty_emb (i : I) : (epPairInfty diag hI i).emb = epsInfty diag hI i := rfl
@[simp] theorem epPairInfty_proj (i : I) : (epPairInfty diag hI i).proj = piInfty diag i := rfl
theorem epsInfty_injective (i : I) : Function.Injective (epsInfty diag hI i) :=
  (epPairInfty diag hI i).emb_injective
theorem epsInfty_le_iff (i : I) {x y : D i} :
    epsInfty diag hI i x ≤ epsInfty diag hI i y ↔ x ≤ y := (epPairInfty diag hI i).emb_le_iff
theorem epsInfty_le_iff_le_piInfty (i : I) {x : D i} {σ : DcpoBilimit diag} :
    epsInfty diag hI i x ≤ σ ↔ x ≤ σ i := (epPairInfty diag hI i).emb_le_iff_le_proj
/-- Embedding commutativity `ε_{j,∞} ∘ ε_{i,j} = ε_{i,∞}` for `i ≤ j`. -/
theorem epsInfty_comp_emb {i j : I} (hij : i ≤ j) :
    (epsInfty diag hI j).comp (diag.ep hij).emb = epsInfty diag hI i :=
  VScottHom.ext fun _ ↦ DcpoBilimit.ext fun j' ↦ by
    obtain ⟨k, hjk, hj'k⟩ := hI.exists_ge j j'
    simp only [VScottHom.comp_apply, epsInfty_apply]
    rw [rhoMap_eq_of_le hjk hj'k, ← diag.emb_comp hij hjk, ← rhoMap_eq_of_le (hij.trans hjk) hj'k]
@[simp] theorem epsInfty_emb_apply {i j : I} (hij : i ≤ j) (x : D i) :
    epsInfty diag hI j ((diag.ep hij).emb x) = epsInfty diag hI i x :=
  DFunLike.congr_fun (epsInfty_comp_emb diag hI hij) x
end DirectedBilimit

/-- Projection commutativity `π_{i,j} ∘ π_{j,∞} = π_{i,∞}` for `i ≤ j`. -/
theorem proj_comp_piInfty (diag : EpDiagram.{v, u} I D) {i j : I} (hij : i ≤ j) :
    (diag.ep hij).proj.comp (piInfty diag j) = piInfty diag i :=
  VScottHom.ext fun σ ↦ σ.proj_apply hij
theorem proj_piInfty_apply (diag : EpDiagram.{v, u} I D) {i j : I} (hij : i ≤ j)
    (σ : DcpoBilimit diag) : (diag.ep hij).proj (piInfty diag j σ) = piInfty diag i σ :=
  σ.proj_apply hij
/-- Bundled e-p pair commutativity `(epPairInfty j).comp (diag.ep hij) = epPairInfty i`. -/
theorem epPairInfty_comp_ep (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    {i j : I} (hij : i ≤ j) : (epPairInfty diag hI j).comp (diag.ep hij) = epPairInfty diag hI i :=
  EpPair.ext (epsInfty_emb_apply diag hI hij) (proj_piInfty_apply diag hij)
end BilimitCore

/-! ## Universal properties (limit and colimit), limit-colimit coincidence, and local smallness -/

section LimitAndColimit
universe v u u'
variable {I : Type v} [Preorder I] {D : I → Type u}
  [∀ i, PartialOrder (D i)] [∀ i, IsVdcpo.{v} (D i)]
  {E : Type u'} [PartialOrder E] [IsVdcpo.{v} E]
  (diag : EpDiagram.{v, u} I D)

/-- Mediating cone morphism `f_∞ : E → DcpoBilimit diag` sending `y : E` to `i ↦ f i y`. -/
def bilimitLimitDesc (f : ∀ i : I, VScottHom.{v} E (D i))
    (hf : ∀ ⦃i j : I⦄ (hij : i ≤ j), (diag.ep hij).proj.comp (f j) = f i) :
    VScottHom.{v} E (DcpoBilimit diag) where
  toFun y := DcpoBilimit.mk (fun i ↦ f i y) fun ⦃_ _⦄ hij ↦ DFunLike.congr_fun (hf hij) y
  continuous' := by
    have hm : Monotone (fun y : E ↦
        DcpoBilimit.mk (fun i ↦ f i y) fun ⦃_ _⦄ hij ↦ DFunLike.congr_fun (hf hij) y) :=
      fun _ _ hy i ↦ (f i).monotone hy
    rw [isVdcpoContinuous_of_monotone_iff.{v} hm]; intro _ α hα i; rw [DcpoBilimit.dirSup_apply]
    change f i (dirSup α hα) ≤ _; rw [(f i).map_dirSup α hα]; exact dirSup_mono _ _ fun _ ↦ le_rfl
@[simp] theorem bilimitLimitDesc_apply (f : ∀ i : I, VScottHom.{v} E (D i))
    (hf : ∀ ⦃i j : I⦄ (hij : i ≤ j), (diag.ep hij).proj.comp (f j) = f i) (y : E) (i : I) :
    bilimitLimitDesc diag f hf y i = f i y := rfl
@[simp] theorem piInfty_comp_bilimitLimitDesc (f : ∀ i : I, VScottHom.{v} E (D i))
    (hf : ∀ ⦃i j : I⦄ (hij : i ≤ j), (diag.ep hij).proj.comp (f j) = f i) (i : I) :
    (piInfty diag i).comp (bilimitLimitDesc diag f hf) = f i := by ext; rfl
/-- Limit universal property of `(DcpoBilimit diag, piInfty diag)` for `E : Type u'`. -/
theorem bilimit_is_limit (f : ∀ i : I, VScottHom.{v} E (D i))
    (hf : ∀ ⦃i j : I⦄ (hij : i ≤ j), (diag.ep hij).proj.comp (f j) = f i) :
    ∃! fInf : VScottHom.{v} E (DcpoBilimit diag), ∀ i : I, (piInfty diag i).comp fInf = f i :=
  ⟨bilimitLimitDesc diag f hf, piInfty_comp_bilimitLimitDesc diag f hf,
   fun _ hk ↦ VScottHom.ext fun y ↦ DcpoBilimit.ext fun i ↦ DFunLike.congr_fun (hk i) y⟩

section ColimitPart
variable (hI : IsDirectedPreorder I)

/-- Monotonicity `i ≤ j → ε_{i,∞}(σ i) ≤ ε_{j,∞}(σ j)` for every `σ : DcpoBilimit diag`. -/
theorem epsInfty_eval_mono (σ : DcpoBilimit diag) {i j : I} (hij : i ≤ j) :
    epsInfty diag hI i (σ i) ≤ epsInfty diag hI j (σ j) := fun k ↦ by
  obtain ⟨m, hjm, hkm⟩ := hI.exists_ge j k; simp only [epsInfty_apply]
  rw [rhoMap_eq_of_le (hij.trans hjm) hkm, rhoMap_eq_of_le hjm hkm, ← σ.proj_apply hij,
      diag.emb_comp hij hjm]
  exact (diag.ep hkm).proj.monotone ((diag.ep hjm).emb.monotone ((diag.ep hij).emb_proj_le (σ j)))
theorem monotone_epsInfty_eval (σ : DcpoBilimit diag) :
    Monotone (fun i : I ↦ epsInfty diag hI i (σ i)) :=
  fun _ _ hij ↦ epsInfty_eval_mono diag hI σ hij
/-- For every `σ : DcpoBilimit diag`, the family `i ↦ ε_{i,∞}(σ i)` is directed. -/
theorem isDirectedFamily_epsInfty_eval (σ : DcpoBilimit diag) :
    IsDirectedFamily (fun i : I ↦ epsInfty diag hI i (σ i)) :=
  hI.comp_monotone (monotone_epsInfty_eval diag hI σ)
/-- Every `σ : DcpoBilimit diag` is the least upper bound of `i ↦ ε_{i,∞}(σ i)`. -/
theorem isSupFamily_epsInfty_eval (σ : DcpoBilimit diag) :
    IsSupFamily (fun i : I ↦ epsInfty diag hI i (σ i)) σ :=
  ⟨fun i ↦ epsInfty_piInfty_le diag hI i σ, fun _ hτ j ↦ by simpa using hτ j j⟩
/-- Every `σ : DcpoBilimit diag` equals the directed supremum `⨆_{i : I} ε_{i,∞}(σ i)`. -/
theorem dirSup_epsInfty_eval (σ : DcpoBilimit diag) :
    dirSup (fun i : I ↦ epsInfty diag hI i (σ i)) (isDirectedFamily_epsInfty_eval diag hI σ) = σ :=
  IsSupFamily.dirSup_eq (isDirectedFamily_epsInfty_eval diag hI σ)
    (isSupFamily_epsInfty_eval diag hI σ)
/-- The family `i ↦ ε_{i,∞} ∘ π_{i,∞}` is monotone in the exponential `D_∞^{D_∞}`. -/
theorem monotone_epsInfty_comp_piInfty :
    Monotone (fun i : I ↦ (epsInfty diag hI i).comp (piInfty diag i)) :=
  fun _ _ hij σ ↦ epsInfty_eval_mono diag hI σ hij
/-- The family `i ↦ ε_{i,∞} ∘ π_{i,∞}` is directed in the exponential `D_∞^{D_∞}`. -/
theorem isDirectedFamily_epsInfty_comp_piInfty :
    IsDirectedFamily (fun i : I ↦ (epsInfty diag hI i).comp (piInfty diag i)) :=
  hI.comp_monotone (monotone_epsInfty_comp_piInfty diag hI)
/-- `VScottHom.id` is the supremum of `i ↦ ε_{i,∞} ∘ π_{i,∞}` in `D_∞^{D_∞}`. -/
theorem isSupFamily_epsInfty_comp_piInfty :
    IsSupFamily (fun i : I ↦ (epsInfty diag hI i).comp (piInfty diag i)) VScottHom.id :=
  ⟨fun i σ ↦ epsInfty_piInfty_le diag hI i σ,
   fun f hf σ ↦ (isSupFamily_epsInfty_eval diag hI σ).2 (f σ) fun i ↦ hf i σ⟩
/-- The directed supremum of the deflations `ε_{i,∞} ∘ π_{i,∞}` in `D_∞^{D_∞}` is `VScottHom.id`. -/
theorem dirSup_epsInfty_comp_piInfty :
    dirSup (fun i : I ↦ (epsInfty diag hI i).comp (piInfty diag i))
      (isDirectedFamily_epsInfty_comp_piInfty diag hI) = VScottHom.id :=
  IsSupFamily.dirSup_eq (isDirectedFamily_epsInfty_comp_piInfty diag hI)
    (isSupFamily_epsInfty_comp_piInfty diag hI)
end ColimitPart

/-- Given a cocone `g : ∀ i, VScottHom.{v} (D i) E`, `i ↦ g i (σ i)` is monotone in `i`. -/
theorem coconeEval_mono (g : ∀ i : I, VScottHom.{v} (D i) E)
    (hg : ∀ ⦃i j : I⦄ (hij : i ≤ j), (g j).comp (diag.ep hij).emb = g i)
    (σ : DcpoBilimit diag) : Monotone (fun i : I ↦ g i (σ i)) := fun i j hij ↦
  calc g i (σ i) = g i ((diag.ep hij).proj (σ j)) := by rw [σ.proj_apply hij]
    _ = g j ((diag.ep hij).emb ((diag.ep hij).proj (σ j))) :=
          DFunLike.congr_fun (hg hij).symm ((diag.ep hij).proj (σ j))
    _ ≤ g j (σ j) := (g j).monotone ((diag.ep hij).emb_proj_le (σ j))
/-- Given a cocone `g` over a directed `I`, `i ↦ g i (σ i)` is directed in `E`. -/
theorem isDirectedFamily_coconeEval (hI : IsDirectedPreorder I)
    (g : ∀ i : I, VScottHom.{v} (D i) E)
    (hg : ∀ ⦃i j : I⦄ (hij : i ≤ j), (g j).comp (diag.ep hij).emb = g i)
    (σ : DcpoBilimit diag) : IsDirectedFamily (fun i : I ↦ g i (σ i)) :=
  hI.comp_monotone (coconeEval_mono diag g hg σ)
/-- Underlying function `σ ↦ ⨆_{i : I} g_i(σ_i)` of the mediating colimit morphism. -/
noncomputable def bilimitColimitDescFun (hI : IsDirectedPreorder I)
    (g : ∀ i : I, VScottHom.{v} (D i) E)
    (hg : ∀ ⦃i j : I⦄ (hij : i ≤ j), (g j).comp (diag.ep hij).emb = g i)
    (σ : DcpoBilimit diag) : E :=
  dirSup (fun i : I ↦ g i (σ i)) (isDirectedFamily_coconeEval diag hI g hg σ)
/-- `bilimitColimitDescFun` is `v`-Scott continuous. -/
theorem isVdcpoContinuous_bilimitColimitDescFun (hI : IsDirectedPreorder I)
    (g : ∀ i : I, VScottHom.{v} (D i) E)
    (hg : ∀ ⦃i j : I⦄ (hij : i ≤ j), (g j).comp (diag.ep hij).emb = g i) :
    IsVdcpoContinuous.{v} (bilimitColimitDescFun diag hI g hg) := by
  have hm : Monotone (bilimitColimitDescFun diag hI g hg) :=
    fun _ _ hστ ↦ dirSup_mono _ _ fun i ↦ (g i).monotone (hστ i)
  rw [isVdcpoContinuous_of_monotone_iff.{v} hm]; intro _ α hα; refine dirSup_le _ _ fun i ↦ ?_
  rw [DcpoBilimit.dirSup_apply α hα i, (g i).map_dirSup]
  exact dirSup_le _ _ fun a ↦
    (le_dirSup (fun j : I ↦ g j (α a j)) (isDirectedFamily_coconeEval diag hI g hg (α a)) i).trans
      (le_dirSup (bilimitColimitDescFun diag hI g hg ∘ α) (hα.comp_monotone hm) a)
/-- Mediating cocone morphism `g_∞ : VScottHom.{v} (DcpoBilimit diag) E`. -/
noncomputable def bilimitColimitDesc (hI : IsDirectedPreorder I)
    (g : ∀ i : I, VScottHom.{v} (D i) E)
    (hg : ∀ ⦃i j : I⦄ (hij : i ≤ j), (g j).comp (diag.ep hij).emb = g i) :
    VScottHom.{v} (DcpoBilimit diag) E :=
  ⟨bilimitColimitDescFun diag hI g hg, isVdcpoContinuous_bilimitColimitDescFun diag hI g hg⟩
@[simp] theorem bilimitColimitDesc_apply (hI : IsDirectedPreorder I)
    (g : ∀ i : I, VScottHom.{v} (D i) E)
    (hg : ∀ ⦃i j : I⦄ (hij : i ≤ j), (g j).comp (diag.ep hij).emb = g i) (σ : DcpoBilimit diag) :
    bilimitColimitDesc diag hI g hg σ =
      dirSup (fun i : I ↦ g i (σ i)) (isDirectedFamily_coconeEval diag hI g hg σ) := rfl
theorem bilimitColimitDesc_epsInfty_apply (hI : IsDirectedPreorder I)
    (g : ∀ i : I, VScottHom.{v} (D i) E)
    (hg : ∀ ⦃i j : I⦄ (hij : i ≤ j), (g j).comp (diag.ep hij).emb = g i) (i : I) (x : D i) :
    bilimitColimitDesc diag hI g hg (epsInfty diag hI i x) = g i x := by
  rw [bilimitColimitDesc_apply]; refine le_antisymm (dirSup_le _ _ fun j ↦ ?_) ?_
  · obtain ⟨k, hik, hjk⟩ := hI.exists_ge i j
    calc g j (epsInfty diag hI i x j)
      _ = g j ((diag.ep hjk).proj ((diag.ep hik).emb x)) := by
            rw [epsInfty_apply, rhoMap_eq_of_le hik hjk]
      _ = g k ((diag.ep hjk).emb ((diag.ep hjk).proj ((diag.ep hik).emb x))) :=
            DFunLike.congr_fun (hg hjk).symm ((diag.ep hjk).proj ((diag.ep hik).emb x))
      _ ≤ g k ((diag.ep hik).emb x) := (g k).monotone ((diag.ep hjk).emb_proj_le _)
      _ = g i x := DFunLike.congr_fun (hg hik) x
  · simpa using le_dirSup (fun j : I ↦ g j (epsInfty diag hI i x j))
      (isDirectedFamily_coconeEval diag hI g hg (epsInfty diag hI i x)) i
@[simp] theorem bilimitColimitDesc_comp_epsInfty (hI : IsDirectedPreorder I)
    (g : ∀ i : I, VScottHom.{v} (D i) E)
    (hg : ∀ ⦃i j : I⦄ (hij : i ≤ j), (g j).comp (diag.ep hij).emb = g i) (i : I) :
    (bilimitColimitDesc diag hI g hg).comp (epsInfty diag hI i) = g i :=
  VScottHom.ext (bilimitColimitDesc_epsInfty_apply diag hI g hg i)
/-- Colimit universal property of `(DcpoBilimit diag, epsInfty diag hI)` for any `E : Type u'`. -/
theorem bilimit_is_colimit (hI : IsDirectedPreorder I) (g : ∀ i : I, VScottHom.{v} (D i) E)
    (hg : ∀ ⦃i j : I⦄ (hij : i ≤ j), (g j).comp (diag.ep hij).emb = g i) :
    ∃! gInf : VScottHom.{v} (DcpoBilimit diag) E,
      ∀ i : I, gInf.comp (epsInfty diag hI i) = g i := by
  refine ⟨bilimitColimitDesc diag hI g hg, bilimitColimitDesc_comp_epsInfty diag hI g hg,
    fun k hk ↦ VScottHom.ext fun σ ↦ ?_⟩
  conv_lhs => rw [← dirSup_epsInfty_eval diag hI σ]
  rw [k.map_dirSup]; refine IsSupFamily.dirSup_eq _ ?_
  have hfun : (k ∘ fun i : I ↦ epsInfty diag hI i (σ i)) = fun i : I ↦ g i (σ i) :=
    funext fun i ↦ DFunLike.congr_fun (hk i) (σ i)
  rw [hfun]; exact isSupFamily_dirSup _ (isDirectedFamily_coconeEval diag hI g hg σ)

/-- Constructive data-level preservation of local `v`-smallness under `DcpoBilimit`. -/
def locallySmallOrderData_bilimit (hD : ∀ i : I, LocallySmallOrderData.{v, u} (D i)) :
    LocallySmallOrderData.{v, max v u} (DcpoBilimit diag) :=
  fun σ τ ↦ ⟨∀ i : I, (hD i (σ i) (τ i)).1, ⟨fun f ↦ ⟨fun i ↦ ((hD i (σ i) (τ i)).2 (f i)).down⟩,
    fun h i ↦ (hD i (σ i) (τ i)).2.symm ⟨h.down i⟩,
    fun f ↦ funext fun i ↦ (hD i (σ i) (τ i)).2.symm_apply_apply (f i), fun _ ↦ rfl⟩⟩
/-- If every `v`-dcpo `D i` (`i : I`) is locally `v`-small, then so is `DcpoBilimit diag`. -/
theorem isLocallySmallOrder_bilimit (hD : ∀ i : I, IsLocallySmallOrder.{v, u} (D i)) :
    IsLocallySmallOrder.{v, max v u} (DcpoBilimit diag) :=
  (nonempty_locallySmallOrderData_iff (DcpoBilimit diag)).mp ⟨locallySmallOrderData_bilimit diag
    fun i ↦ Classical.choice ((nonempty_locallySmallOrderData_iff (D i)).mpr (hD i))⟩
end LimitAndColimit

/-! ## Non-degenerate instantiations -/

/-- Over any directed preorder `I`, `DcpoBilimit (EpDiagram.const I E)` is isomorphic to `E`. -/
noncomputable def constBilimitIso.{v, u} (I : Type v) [Preorder I] (hI : IsDirectedPreorder I)
    (E : Type u) [PartialOrder E] [IsVdcpo.{v} E] :
    VdcpoIso.{v} (DcpoBilimit (EpDiagram.const I E)) E :=
  let i₀ : I := Classical.choice hI.nonempty
  { toHom := piInfty (EpDiagram.const I E) i₀
    invHom := bilimitLimitDesc (EpDiagram.const I E) (fun _ ↦ VScottHom.id) (fun _ _ _ ↦ rfl)
    left_inv := fun σ ↦ DcpoBilimit.ext fun i ↦
      let ⟨_, hi₀k, hik⟩ := hI.exists_ge i₀ i; (σ.proj_apply hi₀k).symm.trans (σ.proj_apply hik)
    right_inv := fun _ ↦ rfl }

/-- Concrete `ℕ`-indexed chain `(OmegaProdChain n)_{n : ℕ}` with non-surjective step embeddings. -/
def OmegaProdChain.{v} : ℕ → Type (v + 1) | 0 => Omega.{v} | n + 1 => OmegaProdChain n × Omega.{v}
instance instPartialOrderOmegaProdChain.{v} : ∀ n : ℕ, PartialOrder (OmegaProdChain.{v} n)
  | 0 => inferInstanceAs (PartialOrder Omega.{v})
  | n + 1 => @Prod.instPartialOrder _ _ (instPartialOrderOmegaProdChain n) inferInstance
instance instOrderBotOmegaProdChain.{v} : ∀ n : ℕ, OrderBot (OmegaProdChain.{v} n)
  | 0 => inferInstanceAs (OrderBot Omega.{v})
  | n + 1 => @Prod.instOrderBot _ _ (instPartialOrderOmegaProdChain n).toLE inferInstance
      (instOrderBotOmegaProdChain n) inferInstance
instance instIsVdcpoOmegaProdChain.{v} : ∀ n : ℕ, IsVdcpo.{v, v + 1} (OmegaProdChain.{v} n)
  | 0 => inferInstanceAs (IsVdcpo.{v, v + 1} Omega.{v})
  | n + 1 => @instIsVdcpoProd.{v} (OmegaProdChain n) Omega.{v}
      (instPartialOrderOmegaProdChain n) inferInstance (instIsVdcpoOmegaProdChain n) inferInstance
/-- Step embedding-projection pair `OmegaProdChain n → OmegaProdChain (n + 1)` at `v = 0`. -/
def omegaProdChainStep (n : ℕ) : EpPair.{0} (OmegaProdChain.{0} n) (OmegaProdChain.{0} (n + 1)) :=
  EpPair.fstProdBot
/-- Sequential diagram `EpDiagram.{0, 1} ℕ OmegaProdChain` witnessing non-triviality. -/
def omegaProdChainDiagram : EpDiagram.{0, 1} ℕ OmegaProdChain.{0} :=
  EpDiagram.ofNatChain omegaProdChainStep
theorem not_surjective_omegaProdChainStep_emb (n : ℕ) :
    ¬ Function.Surjective (omegaProdChainStep n).emb := fun h ↦
  let ⟨_, hx⟩ := h ((⊥ : OmegaProdChain.{0} n), (⊤ : Omega.{0}))
  Omega.bot_ne_top (congrArg Prod.snd hx)
instance instNontrivialOmegaProdChainBilimit : Nontrivial (DcpoBilimit omegaProdChainDiagram) :=
  ⟨⟨epsInfty omegaProdChainDiagram isDirectedPreorder_nat 0 (⊥ : Omega.{0}),
    epsInfty omegaProdChainDiagram isDirectedPreorder_nat 0 (⊤ : Omega.{0}),
    fun h ↦ Omega.bot_ne_top (epsInfty_injective omegaProdChainDiagram isDirectedPreorder_nat 0 h)⟩⟩

end Papers.arxiv_2301_12405
