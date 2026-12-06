module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amitayu Banerjee, Zalán Molnár, Alexa
   Gopaulsingh, "Distinguishing colorings, proper colorings, and covering properties without the
   Axiom of Choice", arXiv:2309.06116, https://arxiv.org/abs/2309.06116, DOI:
   https://doi.org/10.26493/1855-3974.3233.185. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.SimpleGraph.DiamCritical
public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import PaperLib.SetTheory.FineStructureDeterminacy.InnerModelCardinals.Basic
public import PaperLib.SetTheory.InnerModel.Basic
public import PaperLib.SetTheory.InnerModel.LevyReflection
public import PaperLib.SetTheory.IteratedProperForcing.ModelWellOrder
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Graph

/-!
# Section 2: Basics — ZF Set, Cardinal, Graph, Coloring, and Choice Definitions

Foundational definitions and model-absoluteness bridges from Section 2 of Amitayu Banerjee, Zalán
Molnár, and Alexa Gopaulsingh, *"Distinguishing colorings, proper colorings, and covering
properties without the Axiom of Choice"* (`arXiv:2309.06116`), proved under standard Lean axioms.
-/

public section
universe u

namespace Papers.arxiv_2309_06116

section GraphHelpers

variable {V : Type*}

/-- `D` is an inclusion-minimal dominating set of `G`. -/
@[expose] def IsMinimalDominatingSet (G : SimpleGraph V) (D : Set V) : Prop :=
  G.IsDominatingSet D ∧ ∀ T : Set V, G.IsDominatingSet T → T ⊆ D → T = D

theorem isMinimalDominatingSet_def (G : SimpleGraph V) (D : Set V) :
    IsMinimalDominatingSet G D =
      (G.IsDominatingSet D ∧ ∀ T : Set V, G.IsDominatingSet T → T ⊆ D → T = D) := rfl

theorem IsVertexCover.isMinimalDominatingSet_compl {G : SimpleGraph V} {D : Set V}
    (hvc : G.IsVertexCover Dᶜ) (hdom : G.IsDominatingSet D) :
    IsMinimalDominatingSet G D := by
  refine ⟨hdom, fun T hT hTD ↦ Set.Subset.antisymm hTD fun x hxD ↦ ?_⟩
  by_contra hxT
  obtain ⟨y, hyT, hadj⟩ := hT x hxT
  exact (hvc hadj).elim (· hxD) (· (hTD hyT))

/-- `F` is an edge cover of `G`. -/
@[expose] def IsEdgeCover (G : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  F ⊆ G.edgeSet ∧ ∀ v : V, ∃ e ∈ F, v ∈ e

theorem isEdgeCover_iff (G : SimpleGraph V) (F : Set (Sym2 V)) :
    IsEdgeCover G F ↔ F ⊆ G.edgeSet ∧ ∀ v : V, ∃ e ∈ F, v ∈ e := Iff.rfl

theorem IsEdgeCover.mono {G : SimpleGraph V} {F₁ F₂ : Set (Sym2 V)}
    (hF₁ : IsEdgeCover G F₁) (hsub : F₁ ⊆ F₂) (hE : F₂ ⊆ G.edgeSet) :
    IsEdgeCover G F₂ :=
  ⟨hE, fun v ↦ let ⟨e, he, hve⟩ := hF₁.2 v; ⟨e, hsub he, hve⟩⟩

/-- `G` has no isolated vertices. -/
@[expose] def HasNoIsolatedVertices (G : SimpleGraph V) : Prop :=
  ∀ v : V, (G.neighborSet v).Nonempty

theorem hasNoIsolatedVertices_iff_neighborSet_nonempty {G : SimpleGraph V} :
    HasNoIsolatedVertices G ↔ ∀ v : V, (G.neighborSet v).Nonempty := Iff.rfl

theorem hasNoIsolatedVertices_of_connected_nontrivial [Nontrivial V] {G : SimpleGraph V}
    (hc : G.Connected) : HasNoIsolatedVertices G := fun v ↦ by
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := hc v w
  cases p with
  | nil => exact absurd rfl hvw.symm
  | cons hadj _ => exact ⟨_, hadj⟩

/-- `G` has an isolated edge (a connected component isomorphic to `K₂`). -/
@[expose] def HasIsolatedEdge (G : SimpleGraph V) : Prop :=
  ∃ u v : V, G.Adj u v ∧ G.neighborSet u = {v} ∧ G.neighborSet v = {u}

theorem hasIsolatedEdge_iff {G : SimpleGraph V} :
    HasIsolatedEdge G ↔
      ∃ u v : V, G.Adj u v ∧ G.neighborSet u = {v} ∧ G.neighborSet v = {u} := Iff.rfl

end GraphHelpers

variable {M : ZFClass.{u}} {V E C D F X Y Z f φ κ μ m x a b : ZFSet.{u}} {k : ℕ}

/-! ### 1. Cardinal Comparison and Equipotence in `M` -/

/-- Set `X` has cardinality at most that of `Y` inside `M` ($X \preceq Y$ in `M`). -/
def CardLE (M : ZFClass.{u}) (X Y : ZFSet.{u}) : Prop := ∃ f ∈ M, ZFSet.IsZFInjection X Y f
theorem cardLE_def (M) (X Y) : CardLE M X Y = (∃ f ∈ M, ZFSet.IsZFInjection X Y f) := by rfl
@[grind =] theorem cardLE_iff : CardLE M X Y ↔ ∃ f ∈ M, ZFSet.IsZFInjection X Y f := by rfl

/-- Sets `X` and `Y` are equipotent inside `M` ($X \sim Y$ in `M`). -/
def Equipotent (M : ZFClass.{u}) (X Y : ZFSet.{u}) : Prop := ∃ f ∈ M, ZFSet.IsZFBijection X Y f
theorem equipotent_def (M) (X Y) :
    Equipotent M X Y = (∃ f ∈ M, ZFSet.IsZFBijection X Y f) := by rfl
@[grind =] theorem equipotent_iff :
    Equipotent M X Y ↔ ∃ f ∈ M, ZFSet.IsZFBijection X Y f := by rfl

/-- Strict cardinal inequality $X \prec Y$ inside `M`. -/
def CardLT (M : ZFClass.{u}) (X Y : ZFSet.{u}) : Prop := CardLE M X Y ∧ ¬ Equipotent M X Y
theorem cardLT_def (M) (X Y) : CardLT M X Y = (CardLE M X Y ∧ ¬ Equipotent M X Y) := by rfl
@[grind =] theorem cardLT_iff : CardLT M X Y ↔ CardLE M X Y ∧ ¬ Equipotent M X Y := by rfl

theorem Equipotent.cardLE (h : Equipotent M X Y) : CardLE M X Y :=
  let ⟨f, hfM, hf⟩ := h; ⟨f, hfM, hf.isZFInjection⟩

theorem Equipotent.refl (hM : M.IsZFModel) (hX : X ∈ M) : Equipotent M X X :=
  ⟨ZFClass.zfId X, hM.zfId_mem hX, ZFClass.zfId_isZFBijection X⟩

theorem Equipotent.symm (hM : M.IsZFModel) (hX : X ∈ M) (hY : Y ∈ M) (h : Equipotent M X Y) :
    Equipotent M Y X :=
  let ⟨f, hfM, hf⟩ := h
  ⟨ZFClass.zfInv Y X f, hM.zfInv_mem hX hY hfM, ZFClass.zfInv_isZFBijection hf⟩

theorem Equipotent.trans (hM : M.IsZFModel) (hX : X ∈ M) (hY : Y ∈ M) (hZ : Z ∈ M)
    (h₁ : Equipotent M X Y) (h₂ : Equipotent M Y Z) : Equipotent M X Z :=
  let ⟨f, hfM, hf⟩ := h₁; let ⟨g, hgM, hg⟩ := h₂
  ⟨ZFClass.zfComp X Z f g, hM.zfComp_mem hX hY hZ hfM hgM hf.1.1,
    ZFClass.zfComp_isZFBijection hf hg⟩

theorem CardLE.refl (hM : M.IsZFModel) (hX : X ∈ M) : CardLE M X X :=
  (Equipotent.refl hM hX).cardLE

theorem CardLE.trans (hM : M.IsZFModel) (hX : X ∈ M) (hY : Y ∈ M) (hZ : Z ∈ M)
    (h₁ : CardLE M X Y) (h₂ : CardLE M Y Z) : CardLE M X Z :=
  let ⟨f, hfM, hf⟩ := h₁; let ⟨g, hgM, hg⟩ := h₂
  ⟨ZFClass.zfComp X Z f g, hM.zfComp_mem hX hY hZ hfM hgM hf.1.1,
    ZFClass.zfComp_isZFInjection hf hg⟩

/-! ### 2. Scott Cardinals in `M` -/

/-- Least von Neumann rank among elements of `M` equipotent to `X` in `M`. -/
noncomputable def leastEquipotentRank (M : ZFClass.{u}) (X : ZFSet.{u}) : Ordinal.{u} :=
  sInf {α : Ordinal.{u} | ∃ Y ∈ M, Equipotent M Y X ∧ Y.rank = α}
theorem leastEquipotentRank_def (M : ZFClass.{u}) (X : ZFSet.{u}) :
    leastEquipotentRank M X = sInf {α | ∃ Y ∈ M, Equipotent M Y X ∧ Y.rank = α} := by rfl

theorem equipotentRankSet_nonempty (hM : M.IsZFModel) (hX : X ∈ M) :
    {α : Ordinal.{u} | ∃ Y ∈ M, Equipotent M Y X ∧ Y.rank = α}.Nonempty :=
  ⟨X.rank, X, hX, Equipotent.refl hM hX, rfl⟩

/-- Scott's trick cardinal $|X|_M$: the set of all `Y ∈ M` equipotent to `X` of minimal rank. -/
noncomputable def scottCard (M : ZFClass.{u}) (X : ZFSet.{u}) : ZFSet.{u} :=
  (ZFClass.rankSlice M (leastEquipotentRank M X + 1)).sep (fun Y ↦ Equipotent M Y X)
theorem scottCard_def (M : ZFClass.{u}) (X : ZFSet.{u}) : scottCard M X =
    (ZFClass.rankSlice M (leastEquipotentRank M X + 1)).sep (fun Y ↦ Equipotent M Y X) := by rfl
@[simp, grind =] theorem mem_scottCard_iff_rankSlice : Y ∈ scottCard M X ↔
    (Y ∈ ZFSet.vonNeumann (leastEquipotentRank M X + 1) ∧ Y ∈ M) ∧ Equipotent M Y X := by
  rw [scottCard_def, ZFSet.mem_sep, ZFClass.mem_rankSlice_iff]

theorem mem_scottCard_iff (hM : M.IsZFModel) (hX : X ∈ M) : Y ∈ scottCard M X ↔
    Y ∈ M ∧ Equipotent M Y X ∧ ∀ Z ∈ M, Equipotent M Z X → Y.rank ≤ Z.rank := by
  obtain ⟨W, hWM, hWX, hWrank⟩ := csInf_mem (equipotentRankSet_nonempty hM hX)
  rw [mem_scottCard_iff_rankSlice, ZFSet.mem_vonNeumann, Order.lt_add_one_iff]
  refine ⟨fun ⟨⟨hle, hYM⟩, hYX⟩ ↦ ⟨hYM, hYX, fun Z hZM hZX ↦
      hle.trans (csInf_le' ⟨Z, hZM, hZX, rfl⟩)⟩, fun ⟨hYM, hYX, hmin⟩ ↦ ⟨⟨?_, hYM⟩, hYX⟩⟩
  rw [← leastEquipotentRank_def] at hWrank; exact hWrank ▸ hmin W hWM hWX

theorem scottCard_nonempty (hM : M.IsZFModel) (hX : X ∈ M) : (scottCard M X).Nonempty := by
  obtain ⟨Y, hYM, hYX, hYrank⟩ := csInf_mem (equipotentRankSet_nonempty hM hX)
  exact ⟨Y, (mem_scottCard_iff hM hX).mpr ⟨hYM, hYX, fun Z hZM hZX ↦
    hYrank ▸ csInf_le' ⟨Z, hZM, hZX, rfl⟩⟩⟩

theorem scottCard_eq_iff_equipotent (hM : M.IsZFModel) (hX : X ∈ M) (hY : Y ∈ M) :
    scottCard M X = scottCard M Y ↔ Equipotent M X Y := by
  refine ⟨fun heq ↦ ?_, fun hXY ↦ ?_⟩
  · obtain ⟨Z, hZ⟩ := scottCard_nonempty hM hX
    have hZ₁ := (mem_scottCard_iff hM hX).mp hZ
    have hZ₂ := (mem_scottCard_iff hM hY).mp (heq ▸ hZ)
    exact (hZ₁.2.1.symm hM hZ₁.1 hX).trans hM hX hZ₁.1 hY hZ₂.2.1
  · ext Z; rw [mem_scottCard_iff hM hX, mem_scottCard_iff hM hY]
    have hiff : ∀ W ∈ M, Equipotent M W X ↔ Equipotent M W Y := fun W hWM ↦
      ⟨fun hWX ↦ hWX.trans hM hWM hX hY hXY,
       fun hWY ↦ hWY.trans hM hWM hY hX (hXY.symm hM hX hY)⟩
    exact and_congr_right fun hZM ↦ ⟨fun ⟨hZX, hmin⟩ ↦ ⟨(hiff Z hZM).mp hZX,
        fun W hWM hWY ↦ hmin W hWM ((hiff W hWM).mpr hWY)⟩,
      fun ⟨hZY, hmin⟩ ↦ ⟨(hiff Z hZM).mpr hZY, fun W hWM hWX ↦ hmin W hWM ((hiff W hWM).mp hWX)⟩⟩

/-- Predicate that `m` is a Scott cardinal $|X|_M$ for some `X ∈ M`. -/
def IsZFCardinal (M : ZFClass.{u}) (m : ZFSet.{u}) : Prop := ∃ X ∈ M, m = scottCard M X
theorem isZFCardinal_def (M) (m) : IsZFCardinal M m = (∃ X ∈ M, m = scottCard M X) := by rfl
@[grind =] theorem isZFCardinal_iff :
    IsZFCardinal M m ↔ ∃ X ∈ M, m = scottCard M X := by rfl

/-- Ordering $\kappa \le \mu$ on Scott cardinals in `M`. -/
def CardinalLE (M : ZFClass.{u}) (κ μ : ZFSet.{u}) : Prop :=
  ∃ X ∈ M, ∃ Y ∈ M, κ = scottCard M X ∧ μ = scottCard M Y ∧ CardLE M X Y
theorem cardinalLE_def (M) (κ μ) : CardinalLE M κ μ =
    (∃ X ∈ M, ∃ Y ∈ M, κ = scottCard M X ∧ μ = scottCard M Y ∧ CardLE M X Y) := by rfl
@[grind =] theorem cardinalLE_iff : CardinalLE M κ μ ↔
    ∃ X ∈ M, ∃ Y ∈ M, κ = scottCard M X ∧ μ = scottCard M Y ∧ CardLE M X Y := by rfl

theorem cardinalLE_scottCard_iff (hM : M.IsZFModel) (hX : X ∈ M) (hY : Y ∈ M) :
    CardinalLE M (scottCard M X) (scottCard M Y) ↔ CardLE M X Y := by
  refine ⟨fun ⟨X', hX', Y', hY', heqX, heqY, hle⟩ ↦ ?_, fun h ↦ ⟨X, hX, Y, hY, rfl, rfl, h⟩⟩
  have hXX' := (scottCard_eq_iff_equipotent hM hX hX').mp heqX
  have hY'Y := (scottCard_eq_iff_equipotent hM hY' hY).mp heqY.symm
  exact (hXX'.cardLE.trans hM hX hX' hY' hle).trans hM hX hY' hY hY'Y.cardLE

/-! ### 3. Graphs in `M` Bridged to `SimpleGraph ↥V` -/

/-- Pair `(V, E)` is a ZFC simple graph ($E \subseteq [V]^2$). -/
def IsZFGraph (V E : ZFSet.{u}) : Prop := ∀ e ∈ E, ∃ u ∈ V, ∃ v ∈ V, u ≠ v ∧ e = ({u, v} : ZFSet)
theorem isZFGraph_def (V E) :
    IsZFGraph V E = (∀ e ∈ E, ∃ u ∈ V, ∃ v ∈ V, u ≠ v ∧ e = ({u, v} : ZFSet.{u})) := by rfl
@[grind =] theorem isZFGraph_iff :
    IsZFGraph V E ↔ ∀ e ∈ E, ∃ u ∈ V, ∃ v ∈ V, u ≠ v ∧ e = ({u, v} : ZFSet.{u}) := by rfl

private lemma upair_comm_zf (a b : ZFSet.{u}) : ({a, b} : ZFSet.{u}) = {b, a} := by
  ext z; simp [or_comm]
private lemma upair_eq_iff_zf {a b c d : ZFSet.{u}} :
    ({a, b} : ZFSet.{u}) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ rfl) (fun ⟨rfl, rfl⟩ ↦ upair_comm_zf _ _)⟩
  have ha : a = c ∨ a = d := by simpa using ZFSet.ext_iff.mp h a
  have hb : b = c ∨ b = d := by simpa using ZFSet.ext_iff.mp h b
  have hc : c = a ∨ c = b := by simpa using (ZFSet.ext_iff.mp h c).symm
  have hd : d = a ∨ d = b := by simpa using (ZFSet.ext_iff.mp h d).symm
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rcases hd with rfl | rfl <;> simp
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · rcases hc with rfl | rfl <;> simp
private lemma singleton_notMem_of_isZFGraph (hG : IsZFGraph V E) (x : ZFSet.{u}) :
    ({x, x} : ZFSet.{u}) ∉ E := fun hx ↦ by
  obtain ⟨u, _, v, _, hne, heq⟩ := hG {x, x} hx
  rcases upair_eq_iff_zf.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl

/-- Canonical `SimpleGraph` on `↥V` induced by edge set `E : ZFSet.{u}`. -/
def zfSimpleGraph (V E : ZFSet.{u}) : SimpleGraph ↥V where
  Adj x y := x ≠ y ∧ ({x.1, y.1} : ZFSet.{u}) ∈ E
  symm := ⟨fun x y h ↦
    ⟨h.1.symm, (by ext z; simp [or_comm] : ({y.1, x.1} : ZFSet.{u}) = {x.1, y.1}) ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
theorem zfSimpleGraph_def (V E : ZFSet.{u}) : zfSimpleGraph V E =
    { Adj := fun x y : ↥V ↦ x ≠ y ∧ ({x.1, y.1} : ZFSet.{u}) ∈ E
      symm := ⟨fun x y h ↦
        ⟨h.1.symm, (by ext z; simp [or_comm] : ({y.1, x.1} : ZFSet.{u}) = {x.1, y.1}) ▸ h.2⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl
@[simp, grind =] theorem zfSimpleGraph_adj {x y : ↥V} :
    (zfSimpleGraph V E).Adj x y ↔ x ≠ y ∧ ({x.1, y.1} : ZFSet.{u}) ∈ E := by rfl

/-- Subset of `↥V` cut out by `D : ZFSet.{u}`. -/
def toVertexSubset (V D : ZFSet.{u}) : Set ↥V := {x : ↥V | x.1 ∈ D}
theorem toVertexSubset_def (V D : ZFSet.{u}) : toVertexSubset V D = {x : ↥V | x.1 ∈ D} := by rfl
@[simp, grind =] theorem mem_toVertexSubset {x : ↥V} : x ∈ toVertexSubset V D ↔ x.1 ∈ D := by rfl

private lemma toVertexSubset_inj_of_subset {D₁ D₂ : ZFSet.{u}} (h₁ : D₁ ⊆ V) (h₂ : D₂ ⊆ V)
    (heq : toVertexSubset V D₁ = toVertexSubset V D₂) : D₁ = D₂ := by
  ext z; exact ⟨fun hz ↦ (Set.ext_iff.mp heq ⟨z, h₁ hz⟩).mp hz,
    fun hz ↦ (Set.ext_iff.mp heq ⟨z, h₂ hz⟩).mpr hz⟩

/-- Set of unordered vertex pairs in `Sym2 ↥V` cut out by `F : ZFSet.{u}`. -/
def toEdgeSym2Set (V F : ZFSet.{u}) : Set (Sym2 ↥V) :=
  {s : Sym2 ↥V | ∃ x y : ↥V, x ≠ y ∧ s = s(x, y) ∧ ({x.1, y.1} : ZFSet.{u}) ∈ F}
theorem toEdgeSym2Set_def (V F : ZFSet.{u}) : toEdgeSym2Set V F =
    {s : Sym2 ↥V | ∃ x y : ↥V, x ≠ y ∧ s = s(x, y) ∧ ({x.1, y.1} : ZFSet.{u}) ∈ F} := by rfl
@[simp, grind =] theorem mem_toEdgeSym2Set {s : Sym2 ↥V} : s ∈ toEdgeSym2Set V F ↔
    ∃ x y : ↥V, x ≠ y ∧ s = s(x, y) ∧ ({x.1, y.1} : ZFSet.{u}) ∈ F := by rfl

theorem mk_mem_toEdgeSym2Set_iff {x y : ↥V} :
    s(x, y) ∈ toEdgeSym2Set V F ↔ x ≠ y ∧ ({x.1, y.1} : ZFSet.{u}) ∈ F := by
  refine ⟨fun ⟨a, b, hne, hs, hF⟩ ↦ ?_, fun ⟨hne, hF⟩ ↦ ⟨x, y, hne, rfl, hF⟩⟩
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hne, hF⟩
  · exact ⟨hne.symm, upair_comm_zf _ _ ▸ hF⟩

private def sym2ToZFSet {V : ZFSet.{u}} : Sym2 ↥V → ZFSet.{u} :=
  Sym2.lift ⟨fun x y ↦ ({x.1, y.1} : ZFSet.{u}), fun x y ↦ upair_comm_zf x.1 y.1⟩
private lemma sym2ToZFSet_inj_of_not_isDiag {s₁ s₂ : Sym2 ↥V}
    (h₁ : ¬ s₁.IsDiag) (heq : sym2ToZFSet s₁ = sym2ToZFSet s₂) : s₁ = s₂ := by
  induction s₁ using Sym2.ind with | _ x₁ y₁ =>
  induction s₂ using Sym2.ind with | _ x₂ y₂ =>
  rcases upair_eq_iff_zf.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩)
private lemma subset_of_toEdgeSym2Set_subset {F₁ F₂ : ZFSet.{u}} (hG : IsZFGraph V E)
    (h₁ : F₁ ⊆ E) (hsub : toEdgeSym2Set V F₁ ⊆ toEdgeSym2Set V F₂) : F₁ ⊆ F₂ := fun e he ↦ by
  obtain ⟨u, huV, v, hvV, hne, rfl⟩ := hG e (h₁ he)
  have hm : s((⟨u, huV⟩ : ↥V), ⟨v, hvV⟩) ∈ toEdgeSym2Set V F₁ :=
    mk_mem_toEdgeSym2Set_iff.mpr ⟨fun h ↦ hne (congrArg Subtype.val h), he⟩
  exact (mk_mem_toEdgeSym2Set_iff.mp (hsub hm)).2
private lemma toEdgeSym2Set_inj_of_subset {F₁ F₂ : ZFSet.{u}} (hG : IsZFGraph V E)
    (h₁ : F₁ ⊆ E) (h₂ : F₂ ⊆ E) (heq : toEdgeSym2Set V F₁ = toEdgeSym2Set V F₂) : F₁ = F₂ := by
  ext z; exact ⟨fun hz ↦ subset_of_toEdgeSym2Set_subset hG h₁ heq.le hz,
    fun hz ↦ subset_of_toEdgeSym2Set_subset hG h₂ heq.ge hz⟩

/-- Canonical bijection `(zfSimpleGraph V E).edgeSet ≃ ↥E` for `IsZFGraph V E`. -/
noncomputable def zfEdgeEquiv (hG : IsZFGraph V E) : (zfSimpleGraph V E).edgeSet ≃ ↥E :=
  Equiv.ofBijective (fun e : (zfSimpleGraph V E).edgeSet ↦
    (⟨Sym2.lift ⟨fun x y : ↥V ↦ ({x.1, y.1} : ZFSet.{u}), fun _ _ ↦ by ext z; simp [or_comm]⟩ e.1,
      by rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ x y => exact hs.2⟩ : ↥E))
    ⟨fun e₁ e₂ h ↦ Subtype.ext (sym2ToZFSet_inj_of_not_isDiag
        ((zfSimpleGraph V E).not_isDiag_of_mem_edgeSet e₁.2) (congrArg Subtype.val h)),
      fun ⟨e, he⟩ ↦ let ⟨u, hu, v, hv, hne, heq⟩ := hG e he
        ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), fun h ↦ hne (congrArg Subtype.val h), heq ▸ he⟩,
          Subtype.ext heq.symm⟩⟩
theorem zfEdgeEquiv_def (hG : IsZFGraph V E) (e : (zfSimpleGraph V E).edgeSet) :
    (zfEdgeEquiv hG e).1 = Sym2.lift ⟨fun x y : ↥V ↦ ({x.1, y.1} : ZFSet.{u}),
      fun _ _ ↦ by ext z; simp [or_comm]⟩ e.1 := by rfl
@[simp, grind =] theorem zfEdgeEquiv_apply_mk (hG : IsZFGraph V E) (x y : ↥V)
    (hadj : s(x, y) ∈ (zfSimpleGraph V E).edgeSet) : zfEdgeEquiv hG ⟨s(x, y), hadj⟩ =
      ⟨({x.1, y.1} : ZFSet.{u}), by rw [SimpleGraph.mem_edgeSet] at hadj; exact hadj.2⟩ := by rfl

/-- Local finiteness of `(V, E)`: every vertex in `↥V` has finite neighborhood. -/
def IsZFLocallyFinite (V E : ZFSet.{u}) : Prop :=
  ∀ v : ↥V, ((zfSimpleGraph V E).neighborSet v).Finite
theorem isZFLocallyFinite_def (V E) :
    IsZFLocallyFinite V E = ∀ v : ↥V, ((zfSimpleGraph V E).neighborSet v).Finite := by rfl
@[grind =] theorem isZFLocallyFinite_iff :
    IsZFLocallyFinite V E ↔ ∀ v : ↥V, ((zfSimpleGraph V E).neighborSet v).Finite := by rfl

/-- Degree of a vertex `v : ↥V` in `zfSimpleGraph V E`. -/
noncomputable def zfDegree (V E : ZFSet.{u}) (v : ↥V) : ℕ :=
  ((zfSimpleGraph V E).neighborSet v).ncard
theorem zfDegree_def (V E : ZFSet.{u}) :
    zfDegree V E = fun v : ↥V ↦ ((zfSimpleGraph V E).neighborSet v).ncard := by rfl
@[simp, grind =] theorem zfDegree_apply (V E : ZFSet.{u}) (v : ↥V) :
    zfDegree V E v = ((zfSimpleGraph V E).neighborSet v).ncard := by rfl

/-- Minimum degree $\delta(G)$ of `(V, E)`. -/
noncomputable def zfMinDegree (V E : ZFSet.{u}) : ℕ := sInf (Set.range (zfDegree V E))
theorem zfMinDegree_def (V E : ZFSet.{u}) :
    zfMinDegree V E = sInf (Set.range (zfDegree V E)) := by rfl

theorem le_zfMinDegree_iff [Nonempty ↥V] :
    k ≤ zfMinDegree V E ↔ ∀ v : ↥V, k ≤ zfDegree V E v := by
  rw [zfMinDegree_def, le_csInf_iff (OrderBot.bddBelow _) (Set.range_nonempty _)]
  exact ⟨fun h v ↦ h _ ⟨v, rfl⟩, fun h _ ⟨v, hv⟩ ↦ hv ▸ h v⟩

theorem le_zfMinDegree_iff_encard [Nonempty ↥V] (hlf : IsZFLocallyFinite V E) :
    k ≤ zfMinDegree V E ↔ ∀ v : ↥V, (k : ℕ∞) ≤ ((zfSimpleGraph V E).neighborSet v).encard := by
  rw [le_zfMinDegree_iff]
  exact forall_congr' fun v ↦ by rw [← (hlf v).cast_ncard_eq, zfDegree_apply, Nat.cast_le]

/-- Connectedness of `(V, E)` via `(zfSimpleGraph V E).Connected`. -/
def IsZFConnected (V E : ZFSet.{u}) : Prop := (zfSimpleGraph V E).Connected
theorem isZFConnected_def (V E) : IsZFConnected V E = (zfSimpleGraph V E).Connected := by rfl
@[simp, grind =] theorem isZFConnected_iff :
    IsZFConnected V E ↔ (zfSimpleGraph V E).Connected := by rfl

private lemma reachable_of_inj_seq : ∀ {n : ℕ} (x : Fin (n + 1) → ↥V), Function.Injective x →
    (∀ i : Fin n, ({(x i.castSucc).1, (x i.succ).1} : ZFSet.{u}) ∈ E) →
    (zfSimpleGraph V E).Reachable (x 0) (x (Fin.last n))
  | 0, _, _, _ => by simp [Fin.last]
  | n + 1, x, hinj, hadj =>
      (reachable_of_inj_seq (fun j : Fin (n + 1) ↦ x j.castSucc)
        (fun _ _ h ↦ Fin.castSucc_inj.mp (hinj h))
        (fun j : Fin n ↦ by simpa [Fin.castSucc_succ] using hadj j.castSucc)).trans
        (SimpleGraph.Adj.reachable ⟨fun h ↦ Fin.castSucc_ne_last (Fin.last n) (hinj h),
          by simpa [Fin.succ_last] using hadj (Fin.last n)⟩)

theorem isZFConnected_iff_exists_inj_path :
    IsZFConnected V E ↔ Nonempty ↥V ∧ ∀ u v : ↥V, ∃ (n : ℕ) (x : Fin (n + 1) → ↥V),
      Function.Injective x ∧ x 0 = u ∧ x (Fin.last n) = v ∧
      ∀ i : Fin n, ({(x i.castSucc).1, (x i.succ).1} : ZFSet.{u}) ∈ E := by
  classical
  rw [isZFConnected_iff, SimpleGraph.connected_iff]
  refine ⟨fun ⟨hpre, hne⟩ ↦ ⟨hne, fun u v ↦ ?_⟩, fun ⟨hne, hpath⟩ ↦ ⟨fun u v ↦ ?_, hne⟩⟩
  · obtain ⟨w⟩ := hpre u v; let p := w.toPath
    refine ⟨p.1.length, fun i ↦ p.1.getVert i.1, fun i j hij ↦ ?_,
      p.1.getVert_zero, p.1.getVert_length, fun i ↦ (p.1.adj_getVert_succ i.2).2⟩
    dsimp only at hij
    have hi : i.1 < p.1.support.length := p.1.length_support.symm ▸ i.2
    have hj : j.1 < p.1.support.length := p.1.length_support.symm ▸ j.2
    rw [p.1.getVert_eq_support_getElem (Nat.le_of_lt_succ i.2),
      p.1.getVert_eq_support_getElem (Nat.le_of_lt_succ j.2)] at hij
    exact Fin.ext (congrArg (Fin.val : Fin p.1.support.length → ℕ)
      (List.nodup_iff_injective_get.mp p.2.support_nodup (a₁ := ⟨i.1, hi⟩) (a₂ := ⟨j.1, hj⟩) hij))
  · obtain ⟨n, x, hinj, h0, hlast, hadj⟩ := hpath u v
    exact h0 ▸ hlast ▸ reachable_of_inj_seq x hinj hadj

/-- Infinitude of the vertex set `V` (`Infinite ↥V`). -/
def IsZFInfinite (V : ZFSet.{u}) : Prop := Infinite ↥V
theorem isZFInfinite_def (V) : IsZFInfinite V = Infinite ↥V := by rfl
@[simp, grind =] theorem isZFInfinite_iff : IsZFInfinite V ↔ Infinite ↥V := by rfl

/-- Completeness of `(V, E)` (`zfSimpleGraph V E = ⊤`). -/
def IsZFComplete (V E : ZFSet.{u}) : Prop := zfSimpleGraph V E = ⊤
theorem isZFComplete_def (V E) : IsZFComplete V E = (zfSimpleGraph V E = ⊤) := by rfl
@[simp, grind =] theorem isZFComplete_iff : IsZFComplete V E ↔ zfSimpleGraph V E = ⊤ := by rfl

/-- Bipartiteness of `(V, E)` inside `M` via disjoint independent parts `V₀, V₁ ∈ M`. -/
def IsZFBipartite (M : ZFClass.{u}) (V E : ZFSet.{u}) : Prop :=
  ∃ V₀ ∈ M, ∃ V₁ ∈ M, V₀ ∪ V₁ = V ∧ V₀ ∩ V₁ = ∅ ∧
    (zfSimpleGraph V E).IsIndepSet (toVertexSubset V V₀) ∧
    (zfSimpleGraph V E).IsIndepSet (toVertexSubset V V₁)
theorem isZFBipartite_def (M) (V E) : IsZFBipartite M V E =
    (∃ V₀ ∈ M, ∃ V₁ ∈ M, V₀ ∪ V₁ = V ∧ V₀ ∩ V₁ = ∅ ∧
      (zfSimpleGraph V E).IsIndepSet (toVertexSubset V V₀) ∧
      (zfSimpleGraph V E).IsIndepSet (toVertexSubset V V₁)) := by rfl
@[grind =] theorem isZFBipartite_iff : IsZFBipartite M V E ↔
    ∃ V₀ ∈ M, ∃ V₁ ∈ M, V₀ ∪ V₁ = V ∧ V₀ ∩ V₁ = ∅ ∧
      (zfSimpleGraph V E).IsIndepSet (toVertexSubset V V₀) ∧
      (zfSimpleGraph V E).IsIndepSet (toVertexSubset V V₁) := by rfl

theorem IsZFBipartite.isBipartite (h : IsZFBipartite M V E) :
    (zfSimpleGraph V E).IsBipartite := by
  classical
  obtain ⟨V₀, _, V₁, _, hunion, _, hind₀, hind₁⟩ := h
  refine ⟨⟨fun x : ↥V ↦ if x.1 ∈ V₀ then (0 : Fin 2) else 1, fun {u v} hadj hcol ↦ ?_⟩⟩
  by_cases hu : u.1 ∈ V₀ <;> by_cases hv : v.1 ∈ V₀ <;> simp only [hu, hv, ↓reduceIte] at hcol
  · exact hind₀ hu hv hadj.1 hadj
  · nomatch hcol
  · nomatch hcol
  · exact hind₁ ((ZFSet.mem_union.mp (hunion.symm ▸ u.2)).resolve_left hu)
      ((ZFSet.mem_union.mp (hunion.symm ▸ v.2)).resolve_left hv) hadj.1 hadj

/-! ### 4. Dominating Sets, Independent Sets, Vertex Covers, Matchings, and Edge Covers -/

/-- `D ∈ M` is a dominating set of `(V, E)` in `M`. -/
def IsZFDominatingSet (M : ZFClass.{u}) (V E D : ZFSet.{u}) : Prop :=
  D ∈ M ∧ D ⊆ V ∧ (zfSimpleGraph V E).IsDominatingSet (toVertexSubset V D)
theorem isZFDominatingSet_def (M) (V E D) : IsZFDominatingSet M V E D =
    (D ∈ M ∧ D ⊆ V ∧ (zfSimpleGraph V E).IsDominatingSet (toVertexSubset V D)) := by rfl
@[grind =] theorem isZFDominatingSet_iff : IsZFDominatingSet M V E D ↔
    D ∈ M ∧ D ⊆ V ∧ (zfSimpleGraph V E).IsDominatingSet (toVertexSubset V D) := by rfl

/-- `D` is an inclusion-minimal dominating set of `(V, E)` inside `M`. -/
def IsZFMinimalDominatingSet (M : ZFClass.{u}) (V E D : ZFSet.{u}) : Prop :=
  IsZFDominatingSet M V E D ∧ ∀ D', IsZFDominatingSet M V E D' → D' ⊆ D → D' = D
theorem isZFMinimalDominatingSet_def (M) (V E D) : IsZFMinimalDominatingSet M V E D =
    (IsZFDominatingSet M V E D ∧ ∀ D', IsZFDominatingSet M V E D' → D' ⊆ D → D' = D) := by rfl
@[grind =] theorem isZFMinimalDominatingSet_iff : IsZFMinimalDominatingSet M V E D ↔
    IsZFDominatingSet M V E D ∧ ∀ D', IsZFDominatingSet M V E D' → D' ⊆ D → D' = D := by rfl

theorem isZFMinimalDominatingSet_iff_isMinimalDominatingSet
    (htr : M.IsTransitiveClass) (hrud : M.IsRudimentaryClosed) :
    IsZFMinimalDominatingSet M V E D ↔
      D ∈ M ∧ D ⊆ V ∧ IsMinimalDominatingSet (zfSimpleGraph V E) (toVertexSubset V D) := by
  rw [isZFMinimalDominatingSet_iff, isMinimalDominatingSet_def]
  refine ⟨fun ⟨⟨hDM, hDV, hdom⟩, hmin⟩ ↦ ⟨hDM, hDV, hdom, fun T hT hTD ↦ ?_⟩,
    fun ⟨hDM, hDV, hdom, hmin⟩ ↦ ⟨⟨hDM, hDV, hdom⟩, fun D' ⟨_, hD'V, hD'dom⟩ hsub ↦
      toVertexSubset_inj_of_subset hD'V hDV (hmin _ hD'dom fun _ hx ↦ hsub hx)⟩⟩
  by_contra hne
  obtain ⟨x, hxD, hxT⟩ : ∃ x : ↥V, x ∈ toVertexSubset V D ∧ x ∉ T := by
    by_contra! hall; exact hne (Set.Subset.antisymm hTD hall)
  have hD'M : D \ {x.1} ∈ M := hrud.sdiff_mem hDM (hrud.singleton_mem (htr.mem_of_mem hDM hxD))
  have hsubT : T ⊆ toVertexSubset V (D \ {x.1}) := fun y hy ↦ ZFSet.mem_sdiff.mpr
    ⟨hTD hy, fun hyx ↦ hxT (Subtype.ext (ZFSet.mem_singleton.mp hyx).symm ▸ hy)⟩
  have heq := hmin (D \ {x.1}) ⟨hD'M, fun z hz ↦ hDV (ZFSet.mem_sdiff.mp hz).1, hT.mono hsubT⟩
    (fun z hz ↦ (ZFSet.mem_sdiff.mp hz).1)
  exact (ZFSet.mem_sdiff.mp (heq.symm ▸ hxD)).2 (ZFSet.mem_singleton.mpr rfl)

/-- `(V, E)` admits a minimal dominating set in `M`. -/
def HasMinimalDominatingSet (M : ZFClass.{u}) (V E : ZFSet.{u}) : Prop :=
  ∃ D, IsZFMinimalDominatingSet M V E D
theorem hasMinimalDominatingSet_def (M) (V E) :
    HasMinimalDominatingSet M V E = ∃ D, IsZFMinimalDominatingSet M V E D := by rfl
@[grind =] theorem hasMinimalDominatingSet_iff :
    HasMinimalDominatingSet M V E ↔ ∃ D, IsZFMinimalDominatingSet M V E D := by rfl

/-- `D ∈ M` is an independent vertex set of `(V, E)`. -/
def IsZFIndepSet (M : ZFClass.{u}) (V E D : ZFSet.{u}) : Prop :=
  D ∈ M ∧ D ⊆ V ∧ (zfSimpleGraph V E).IsIndepSet (toVertexSubset V D)
theorem isZFIndepSet_def (M) (V E D) : IsZFIndepSet M V E D =
    (D ∈ M ∧ D ⊆ V ∧ (zfSimpleGraph V E).IsIndepSet (toVertexSubset V D)) := by rfl
@[grind =] theorem isZFIndepSet_iff : IsZFIndepSet M V E D ↔
    D ∈ M ∧ D ⊆ V ∧ (zfSimpleGraph V E).IsIndepSet (toVertexSubset V D) := by rfl

/-- `D ∈ M` is a dependent vertex set of `(V, E)`. -/
def IsZFDependentSet (M : ZFClass.{u}) (V E D : ZFSet.{u}) : Prop :=
  D ∈ M ∧ D ⊆ V ∧ ¬ (zfSimpleGraph V E).IsIndepSet (toVertexSubset V D)
theorem isZFDependentSet_def (M) (V E D) : IsZFDependentSet M V E D =
    (D ∈ M ∧ D ⊆ V ∧ ¬ (zfSimpleGraph V E).IsIndepSet (toVertexSubset V D)) := by rfl
@[grind =] theorem isZFDependentSet_iff : IsZFDependentSet M V E D ↔
    D ∈ M ∧ D ⊆ V ∧ ¬ (zfSimpleGraph V E).IsIndepSet (toVertexSubset V D) := by rfl

/-- `D` is an inclusion-maximal independent set of `(V, E)` inside `M`. -/
def IsZFMaximalIndepSet (M : ZFClass.{u}) (V E D : ZFSet.{u}) : Prop :=
  IsZFIndepSet M V E D ∧ ∀ D', IsZFIndepSet M V E D' → D ⊆ D' → D = D'
theorem isZFMaximalIndepSet_def (M) (V E D) : IsZFMaximalIndepSet M V E D =
    (IsZFIndepSet M V E D ∧ ∀ D', IsZFIndepSet M V E D' → D ⊆ D' → D = D') := by rfl
@[grind =] theorem isZFMaximalIndepSet_iff : IsZFMaximalIndepSet M V E D ↔
    IsZFIndepSet M V E D ∧ ∀ D', IsZFIndepSet M V E D' → D ⊆ D' → D = D' := by rfl

theorem isZFMaximalIndepSet_iff_maximal (htr : M.IsTransitiveClass)
    (hrud : M.IsRudimentaryClosed) (hVM : V ∈ M) : IsZFMaximalIndepSet M V E D ↔
      D ∈ M ∧ D ⊆ V ∧ Maximal (zfSimpleGraph V E).IsIndepSet (toVertexSubset V D) := by
  rw [isZFMaximalIndepSet_iff, maximal_iff]
  refine ⟨fun ⟨⟨hDM, hDV, hind⟩, hmax⟩ ↦ ⟨hDM, hDV, hind, fun T hT hDT ↦
      Set.Subset.antisymm hDT fun x hxT ↦ ?_⟩,
    fun ⟨hDM, hDV, hind, hmax⟩ ↦ ⟨⟨hDM, hDV, hind⟩, fun D' ⟨_, hD'V, hD'ind⟩ hsub ↦
      toVertexSubset_inj_of_subset hDV hD'V (hmax hD'ind fun _ hx ↦ hsub hx)⟩⟩
  by_contra hxD
  have hD'M : insert x.1 D ∈ M := hrud.insert_mem (htr.mem_of_mem hVM x.2) hDM
  have hD'V : insert x.1 D ⊆ V := fun z hz ↦
    (ZFSet.mem_insert_iff.mp hz).elim (fun h ↦ h ▸ x.2) (fun h ↦ hDV h)
  have hsubT : toVertexSubset V (insert x.1 D) ⊆ T := fun y hy ↦
    (ZFSet.mem_insert_iff.mp hy).elim (fun h ↦ Subtype.ext h ▸ hxT) (fun h ↦ hDT h)
  have heq := hmax (insert x.1 D) ⟨hD'M, hD'V, hT.mono hsubT⟩
    (fun _ hz ↦ ZFSet.mem_insert_of_mem _ hz)
  exact hxD (heq.symm ▸ ZFSet.mem_insert x.1 D)

/-- `D ∈ M` is a vertex cover of `(V, E)`. -/
def IsZFVertexCover (M : ZFClass.{u}) (V E D : ZFSet.{u}) : Prop :=
  D ∈ M ∧ D ⊆ V ∧ (zfSimpleGraph V E).IsVertexCover (toVertexSubset V D)
theorem isZFVertexCover_def (M) (V E D) : IsZFVertexCover M V E D =
    (D ∈ M ∧ D ⊆ V ∧ (zfSimpleGraph V E).IsVertexCover (toVertexSubset V D)) := by rfl
@[grind =] theorem isZFVertexCover_iff : IsZFVertexCover M V E D ↔
    D ∈ M ∧ D ⊆ V ∧ (zfSimpleGraph V E).IsVertexCover (toVertexSubset V D) := by rfl

/-- `D` is an inclusion-minimal vertex cover of `(V, E)` inside `M`. -/
def IsZFMinimalVertexCover (M : ZFClass.{u}) (V E D : ZFSet.{u}) : Prop :=
  IsZFVertexCover M V E D ∧ ∀ D', IsZFVertexCover M V E D' → D' ⊆ D → D' = D
theorem isZFMinimalVertexCover_def (M) (V E D) : IsZFMinimalVertexCover M V E D =
    (IsZFVertexCover M V E D ∧ ∀ D', IsZFVertexCover M V E D' → D' ⊆ D → D' = D) := by rfl
@[grind =] theorem isZFMinimalVertexCover_iff : IsZFMinimalVertexCover M V E D ↔
    IsZFVertexCover M V E D ∧ ∀ D', IsZFVertexCover M V E D' → D' ⊆ D → D' = D := by rfl

theorem isZFMinimalVertexCover_iff_isMinimalVertexCover
    (htr : M.IsTransitiveClass) (hrud : M.IsRudimentaryClosed) :
    IsZFMinimalVertexCover M V E D ↔
      D ∈ M ∧ D ⊆ V ∧ (zfSimpleGraph V E).IsMinimalVertexCover (toVertexSubset V D) := by
  rw [isZFMinimalVertexCover_iff, SimpleGraph.isMinimalVertexCover_iff]
  refine ⟨fun ⟨⟨hDM, hDV, hvc⟩, hmin⟩ ↦ ⟨hDM, hDV, hvc, fun T hT hTD x hxD ↦ ?_⟩,
    fun ⟨hDM, hDV, hvc, hmin⟩ ↦ ⟨⟨hDM, hDV, hvc⟩, fun D' ⟨_, hD'V, hD'vc⟩ hsub ↦
      toVertexSubset_inj_of_subset hD'V hDV
        (Set.Subset.antisymm (fun _ hx ↦ hsub hx) (hmin hD'vc fun _ hx ↦ hsub hx))⟩⟩
  by_contra hxT
  have hD'M : D \ {x.1} ∈ M := hrud.sdiff_mem hDM (hrud.singleton_mem (htr.mem_of_mem hDM hxD))
  have hsubT : T ⊆ toVertexSubset V (D \ {x.1}) := fun y hy ↦ ZFSet.mem_sdiff.mpr
    ⟨hTD hy, fun hyx ↦ hxT (Subtype.ext (ZFSet.mem_singleton.mp hyx).symm ▸ hy)⟩
  have hvc' : (zfSimpleGraph V E).IsVertexCover (toVertexSubset V (D \ {x.1})) :=
    fun _ _ hadj ↦ (hT hadj).imp (fun h ↦ hsubT h) (fun h ↦ hsubT h)
  have heq := hmin (D \ {x.1}) ⟨hD'M, fun z hz ↦ hDV (ZFSet.mem_sdiff.mp hz).1, hvc'⟩
    (fun z hz ↦ (ZFSet.mem_sdiff.mp hz).1)
  exact (ZFSet.mem_sdiff.mp (heq.symm ▸ hxD)).2 (ZFSet.mem_singleton.mpr rfl)

/-- `(V, E)` admits a minimal vertex cover in `M`. -/
def HasMinimalVertexCover (M : ZFClass.{u}) (V E : ZFSet.{u}) : Prop :=
  ∃ D, IsZFMinimalVertexCover M V E D
theorem hasMinimalVertexCover_def (M) (V E) :
    HasMinimalVertexCover M V E = ∃ D, IsZFMinimalVertexCover M V E D := by rfl
@[grind =] theorem hasMinimalVertexCover_iff :
    HasMinimalVertexCover M V E ↔ ∃ D, IsZFMinimalVertexCover M V E D := by rfl

/-- `F ∈ M` is a matching in `(V, E)`. -/
def IsZFMatching (M : ZFClass.{u}) (V E F : ZFSet.{u}) : Prop :=
  F ∈ M ∧ F ⊆ E ∧ (zfSimpleGraph V E).IsMatchingSet (toEdgeSym2Set V F)
theorem isZFMatching_def (M) (V E F) : IsZFMatching M V E F =
    (F ∈ M ∧ F ⊆ E ∧ (zfSimpleGraph V E).IsMatchingSet (toEdgeSym2Set V F)) := by rfl
@[grind =] theorem isZFMatching_iff : IsZFMatching M V E F ↔
    F ∈ M ∧ F ⊆ E ∧ (zfSimpleGraph V E).IsMatchingSet (toEdgeSym2Set V F) := by rfl

/-- `F` is an inclusion-maximal matching of `(V, E)` inside `M`. -/
def IsZFMaximalMatching (M : ZFClass.{u}) (V E F : ZFSet.{u}) : Prop :=
  IsZFMatching M V E F ∧ ∀ F', IsZFMatching M V E F' → F ⊆ F' → F = F'
theorem isZFMaximalMatching_def (M) (V E F) : IsZFMaximalMatching M V E F =
    (IsZFMatching M V E F ∧ ∀ F', IsZFMatching M V E F' → F ⊆ F' → F = F') := by rfl
@[grind =] theorem isZFMaximalMatching_iff : IsZFMaximalMatching M V E F ↔
    IsZFMatching M V E F ∧ ∀ F', IsZFMatching M V E F' → F ⊆ F' → F = F' := by rfl

theorem isZFMaximalMatching_iff_isMaximalMatchingSet (htr : M.IsTransitiveClass)
    (hrud : M.IsRudimentaryClosed) (hG : IsZFGraph V E) (hEM : E ∈ M) :
    IsZFMaximalMatching M V E F ↔
      F ∈ M ∧ F ⊆ E ∧ (zfSimpleGraph V E).IsMaximalMatchingSet (toEdgeSym2Set V F) := by
  rw [isZFMaximalMatching_iff, SimpleGraph.isMaximalMatchingSet_def, maximal_iff]
  have hmono : ∀ {A B : ZFSet.{u}}, A ⊆ B → toEdgeSym2Set V A ⊆ toEdgeSym2Set V B :=
    fun hAB _ ⟨x, y, hne, hs, h⟩ ↦ ⟨x, y, hne, hs, hAB h⟩
  refine ⟨fun ⟨⟨hFM, hFE, hmat⟩, hmax⟩ ↦ ⟨hFM, hFE, hmat, fun N hN hFN ↦
      Set.Subset.antisymm hFN fun s hsN ↦ ?_⟩,
    fun ⟨hFM, hFE, hmat, hmax⟩ ↦ ⟨⟨hFM, hFE, hmat⟩, fun F' ⟨_, hF'E, hF'mat⟩ hsub ↦
      toEdgeSym2Set_inj_of_subset hG hFE hF'E (hmax hF'mat (hmono hsub))⟩⟩
  by_contra hsF
  have hsE : s ∈ (zfSimpleGraph V E).edgeSet := hN.1 hsN
  induction s using Sym2.ind with | _ x y =>
  have hxy : x ≠ y ∧ ({x.1, y.1} : ZFSet.{u}) ∈ E := hsE
  have hF'M : insert ({x.1, y.1} : ZFSet.{u}) F ∈ M :=
    hrud.insert_mem (htr.mem_of_mem hEM hxy.2) hFM
  have hF'E : insert ({x.1, y.1} : ZFSet.{u}) F ⊆ E := fun z hz ↦
    (ZFSet.mem_insert_iff.mp hz).elim (fun h ↦ h ▸ hxy.2) (fun h ↦ hFE h)
  have hsubN : toEdgeSym2Set V (insert ({x.1, y.1} : ZFSet.{u}) F) ⊆ N := by
    rintro t ⟨a, b, hne, rfl, hab⟩
    rcases ZFSet.mem_insert_iff.mp hab with heq | habF
    · exact sym2ToZFSet_inj_of_not_isDiag (s₁ := s(a, b)) (s₂ := s(x, y))
        (by rw [Sym2.mk_isDiag_iff]; exact hne) heq ▸ hsN
    · exact hFN ⟨a, b, hne, rfl, habF⟩
  have heq := hmax (insert ({x.1, y.1} : ZFSet.{u}) F) ⟨hF'M, hF'E, hN.mono hsubN⟩
    (fun _ hz ↦ ZFSet.mem_insert_of_mem _ hz)
  exact hsF ⟨x, y, hxy.1, rfl, heq.symm ▸ ZFSet.mem_insert _ _⟩

/-- `(V, E)` admits a maximal matching in `M`. -/
def HasMaximalMatching (M : ZFClass.{u}) (V E : ZFSet.{u}) : Prop :=
  ∃ F, IsZFMaximalMatching M V E F
theorem hasMaximalMatching_def (M) (V E) :
    HasMaximalMatching M V E = ∃ F, IsZFMaximalMatching M V E F := by rfl
@[grind =] theorem hasMaximalMatching_iff :
    HasMaximalMatching M V E ↔ ∃ F, IsZFMaximalMatching M V E F := by rfl

/-- `F ∈ M` is an edge cover of `(V, E)`. -/
def IsZFEdgeCover (M : ZFClass.{u}) (V E F : ZFSet.{u}) : Prop :=
  F ∈ M ∧ F ⊆ E ∧ IsEdgeCover (zfSimpleGraph V E) (toEdgeSym2Set V F)
theorem isZFEdgeCover_def (M) (V E F) : IsZFEdgeCover M V E F =
    (F ∈ M ∧ F ⊆ E ∧ IsEdgeCover (zfSimpleGraph V E) (toEdgeSym2Set V F)) := by rfl
@[grind =] theorem isZFEdgeCover_iff : IsZFEdgeCover M V E F ↔
    F ∈ M ∧ F ⊆ E ∧ IsEdgeCover (zfSimpleGraph V E) (toEdgeSym2Set V F) := by rfl

/-- `F` is an inclusion-minimal edge cover of `(V, E)` inside `M`. -/
def IsZFMinimalEdgeCover (M : ZFClass.{u}) (V E F : ZFSet.{u}) : Prop :=
  IsZFEdgeCover M V E F ∧ ∀ F', IsZFEdgeCover M V E F' → F' ⊆ F → F' = F
theorem isZFMinimalEdgeCover_def (M) (V E F) : IsZFMinimalEdgeCover M V E F =
    (IsZFEdgeCover M V E F ∧ ∀ F', IsZFEdgeCover M V E F' → F' ⊆ F → F' = F) := by rfl
@[grind =] theorem isZFMinimalEdgeCover_iff : IsZFMinimalEdgeCover M V E F ↔
    IsZFEdgeCover M V E F ∧ ∀ F', IsZFEdgeCover M V E F' → F' ⊆ F → F' = F := by rfl

theorem isZFMinimalEdgeCover_iff_minimal (htr : M.IsTransitiveClass)
    (hrud : M.IsRudimentaryClosed) (hG : IsZFGraph V E) : IsZFMinimalEdgeCover M V E F ↔
      F ∈ M ∧ F ⊆ E ∧ Minimal (IsEdgeCover (zfSimpleGraph V E)) (toEdgeSym2Set V F) := by
  rw [isZFMinimalEdgeCover_iff, minimal_iff]
  have hmono : ∀ {A B : ZFSet.{u}}, A ⊆ B → toEdgeSym2Set V A ⊆ toEdgeSym2Set V B :=
    fun hAB _ ⟨x, y, hne, hs, h⟩ ↦ ⟨x, y, hne, hs, hAB h⟩
  refine ⟨fun ⟨⟨hFM, hFE, hec⟩, hmin⟩ ↦ ⟨hFM, hFE, hec, fun N hN hNF ↦
      Set.Subset.antisymm (fun s hsF ↦ ?_) hNF⟩,
    fun ⟨hFM, hFE, hec, hmin⟩ ↦ ⟨⟨hFM, hFE, hec⟩, fun F' ⟨_, hF'E, hF'ec⟩ hsub ↦
      toEdgeSym2Set_inj_of_subset hG hF'E hFE (hmin hF'ec (hmono hsub)).symm⟩⟩
  by_contra hsN; obtain ⟨x, y, _, rfl, hxyF⟩ := hsF
  have hF'M : F \ {{x.1, y.1}} ∈ M :=
    hrud.sdiff_mem hFM (hrud.singleton_mem (htr.mem_of_mem hFM hxyF))
  have hF'E : F \ {{x.1, y.1}} ⊆ E := fun z hz ↦ hFE (ZFSet.mem_sdiff.mp hz).1
  have hsubN : N ⊆ toEdgeSym2Set V (F \ {{x.1, y.1}}) := fun t htN ↦ by
    obtain ⟨a, b, hab, rfl, habF⟩ := hNF htN
    refine ⟨a, b, hab, rfl, ZFSet.mem_sdiff.mpr ⟨habF, fun heq ↦ hsN ?_⟩⟩
    exact sym2ToZFSet_inj_of_not_isDiag (s₁ := s(a, b)) (s₂ := s(x, y))
      (by rw [Sym2.mk_isDiag_iff]; exact hab) (ZFSet.mem_singleton.mp heq) ▸ htN
  have hsubEdge : toEdgeSym2Set V (F \ {{x.1, y.1}}) ⊆ (zfSimpleGraph V E).edgeSet :=
    fun _ ⟨_, _, hab, hs, habF'⟩ ↦ hs ▸ ⟨hab, hF'E habF'⟩
  have heq := hmin (F \ {{x.1, y.1}}) ⟨hF'M, hF'E, hN.mono hsubN hsubEdge⟩
    (fun z hz ↦ (ZFSet.mem_sdiff.mp hz).1)
  exact (ZFSet.mem_sdiff.mp (heq.symm ▸ hxyF)).2 (ZFSet.mem_singleton.mpr rfl)

/-- `(V, E)` admits a minimal edge cover in `M`. -/
def HasMinimalEdgeCover (M : ZFClass.{u}) (V E : ZFSet.{u}) : Prop :=
  ∃ F, IsZFMinimalEdgeCover M V E F
theorem hasMinimalEdgeCover_def (M) (V E) :
    HasMinimalEdgeCover M V E = ∃ F, IsZFMinimalEdgeCover M V E F := by rfl
@[grind =] theorem hasMinimalEdgeCover_iff :
    HasMinimalEdgeCover M V E ↔ ∃ F, IsZFMinimalEdgeCover M V E F := by rfl

/-! ### 5. Colorings, Automorphisms, Distinguishing Colorings, Rays, and Well-Orderability -/

/-- Type-level function `↥A → ↥B` induced by a ZFC function `ZFSet.IsFunc A B f`. -/
noncomputable def zfFuncToMap {A B f : ZFSet.{u}} (hf : ZFSet.IsFunc A B f) (x : ↥A) : ↥B :=
  ⟨Classical.choose (hf.2 x.1 x.2),
    (ZFSet.pair_mem_prod.mp (hf.1 (Classical.choose_spec (hf.2 x.1 x.2)).1)).2⟩
theorem zfFuncToMap_def {A B f : ZFSet.{u}} (hf : ZFSet.IsFunc A B f) :
    zfFuncToMap hf = fun x : ↥A ↦ ⟨Classical.choose (hf.2 x.1 x.2),
      (ZFSet.pair_mem_prod.mp (hf.1 (Classical.choose_spec (hf.2 x.1 x.2)).1)).2⟩ := by rfl
@[simp] theorem pair_zfFuncToMap_mem {A B f : ZFSet.{u}} (hf : ZFSet.IsFunc A B f) (x : ↥A) :
    ZFSet.pair x.1 (zfFuncToMap hf x).1 ∈ f := (Classical.choose_spec (hf.2 x.1 x.2)).1

theorem zfFuncToMap_eq_iff {A B f : ZFSet.{u}} (hf : ZFSet.IsFunc A B f) (x : ↥A) (y : ↥B) :
    zfFuncToMap hf x = y ↔ ZFSet.pair x.1 y.1 ∈ f :=
  ⟨fun h ↦ h ▸ pair_zfFuncToMap_mem hf x,
    fun h ↦ Subtype.ext ((hf.2 x.1 x.2).unique (pair_zfFuncToMap_mem hf x) h)⟩

/-- ZFC function graph `ZFSet.{u}` induced by a Lean function `g : ↥A → ↥B`. -/
noncomputable def mapToZFFunc {A B : ZFSet.{u}} (g : ↥A → ↥B) : ZFSet.{u} :=
  ZFSet.iUnion fun x : ↥A ↦ {ZFSet.pair x.1 (g x).1}
theorem mapToZFFunc_def {A B : ZFSet.{u}} (g : ↥A → ↥B) :
    mapToZFFunc g = ZFSet.iUnion fun x : ↥A ↦ {ZFSet.pair x.1 (g x).1} := by rfl
@[simp, grind =] theorem mem_mapToZFFunc {A B : ZFSet.{u}} {g : ↥A → ↥B} {p : ZFSet.{u}} :
    p ∈ mapToZFFunc g ↔ ∃ x : ↥A, p = ZFSet.pair x.1 (g x).1 := by simp [mapToZFFunc_def]

theorem isFunc_mapToZFFunc {A B : ZFSet.{u}} (g : ↥A → ↥B) :
    ZFSet.IsFunc A B (mapToZFFunc g) := by
  refine ⟨fun p hp ↦ ?_, fun a ha ↦ ⟨(g ⟨a, ha⟩).1, mem_mapToZFFunc.mpr ⟨⟨a, ha⟩, rfl⟩, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := mem_mapToZFFunc.mp hp; exact ZFSet.pair_mem_prod.mpr ⟨x.2, (g x).2⟩
  · intro y hy; obtain ⟨x, hx⟩ := mem_mapToZFFunc.mp hy
    obtain ⟨hax, hyx⟩ := ZFSet.pair_injective hx
    exact hyx.trans (congrArg (fun z : ↥A ↦ (g z).1) (Subtype.ext hax.symm))

@[simp] theorem mapToZFFunc_zfFuncToMap {A B f : ZFSet.{u}} (hf : ZFSet.IsFunc A B f) :
    mapToZFFunc (zfFuncToMap hf) = f := by
  ext p; rw [mem_mapToZFFunc]
  refine ⟨fun ⟨x, hp⟩ ↦ hp ▸ pair_zfFuncToMap_mem hf x, fun hp ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hf.1 hp)
  exact ⟨⟨a, ha⟩, congrArg (ZFSet.pair a)
    (congrArg Subtype.val ((zfFuncToMap_eq_iff hf ⟨a, ha⟩ ⟨b, hb⟩).mpr hp)).symm⟩

private lemma exists_least_cardinal_iff (hM : M.IsZFModel) {P : ZFSet.{u} → Prop} :
    (∃ κ, IsZFCardinal M κ ∧ (∃ C ∈ M, scottCard M C = κ ∧ P C) ∧
      ∀ μ, IsZFCardinal M μ → (∃ C ∈ M, scottCard M C = μ ∧ P C) → CardinalLE M κ μ) ↔
      ∃ C ∈ M, P C ∧ ∀ C' ∈ M, P C' → CardLE M C C' := by
  refine ⟨fun ⟨_, _, ⟨C, hCM, heqC, hC⟩, hmin⟩ ↦ ⟨C, hCM, hC, fun C' hC'M hC' ↦ ?_⟩,
    fun ⟨C, hCM, hC, hmin⟩ ↦ ⟨scottCard M C, ⟨C, hCM, rfl⟩, ⟨C, hCM, rfl, hC⟩, ?_⟩⟩
  · subst heqC; exact (cardinalLE_scottCard_iff hM hCM hC'M).mp
      (hmin (scottCard M C') ⟨C', hC'M, rfl⟩ ⟨C', hC'M, rfl, hC'⟩)
  · rintro _ _ ⟨C', hC'M, rfl, hC'⟩
    exact (cardinalLE_scottCard_iff hM hCM hC'M).mpr (hmin C' hC'M hC')

/-- `f ∈ M` is a proper vertex coloring of `(V, E)` with color set `C ∈ M`. -/
def IsZFProperVertexColoring (M : ZFClass.{u}) (V E C f : ZFSet.{u}) : Prop :=
  C ∈ M ∧ f ∈ M ∧ ZFSet.IsFunc V C f ∧
    ∀ u ∈ V, ∀ v ∈ V, ({u, v} : ZFSet.{u}) ∈ E → ∀ c, ZFSet.pair u c ∈ f → ¬ ZFSet.pair v c ∈ f
theorem isZFProperVertexColoring_def (M) (V E C f) : IsZFProperVertexColoring M V E C f =
    (C ∈ M ∧ f ∈ M ∧ ZFSet.IsFunc V C f ∧ ∀ u ∈ V, ∀ v ∈ V, ({u, v} : ZFSet.{u}) ∈ E →
      ∀ c, ZFSet.pair u c ∈ f → ¬ ZFSet.pair v c ∈ f) := by rfl
@[grind =] theorem isZFProperVertexColoring_iff : IsZFProperVertexColoring M V E C f ↔
    C ∈ M ∧ f ∈ M ∧ ZFSet.IsFunc V C f ∧ ∀ u ∈ V, ∀ v ∈ V, ({u, v} : ZFSet.{u}) ∈ E →
      ∀ c, ZFSet.pair u c ∈ f → ¬ ZFSet.pair v c ∈ f := by rfl

theorem isZFProperVertexColoring_iff_exists_coloring (hG : IsZFGraph V E) :
    IsZFProperVertexColoring M V E C f ↔
      C ∈ M ∧ f ∈ M ∧ ∃ col : (zfSimpleGraph V E).Coloring ↥C, f = mapToZFFunc col := by
  refine ⟨fun ⟨hCM, hfM, hf, hprop⟩ ↦ ⟨hCM, hfM,
      ⟨zfFuncToMap hf, fun {x y} hadj heq ↦ hprop x.1 x.2 y.1 y.2 hadj.2 (zfFuncToMap hf x).1
        (pair_zfFuncToMap_mem hf x) (heq ▸ pair_zfFuncToMap_mem hf y)⟩,
      (mapToZFFunc_zfFuncToMap hf).symm⟩, fun ⟨hCM, hfM, col, heq⟩ ↦ ?_⟩
  subst heq; refine ⟨hCM, hfM, isFunc_mapToZFFunc col, fun u _ v _ he c huc hvc ↦ ?_⟩
  obtain ⟨x, hx⟩ := mem_mapToZFFunc.mp huc; obtain ⟨y, hy⟩ := mem_mapToZFFunc.mp hvc
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hx; obtain ⟨rfl, hcol⟩ := ZFSet.pair_injective hy
  exact col.valid
    ⟨fun h : x = y ↦ singleton_notMem_of_isZFGraph hG x.1 (by rw [← h] at he; exact he), he⟩
    (Subtype.ext hcol)

/-- `(V, E)` is properly vertex-colorable with color set `C` in `M`. -/
def IsZFProperVertexColorable (M : ZFClass.{u}) (V E C : ZFSet.{u}) : Prop :=
  ∃ f, IsZFProperVertexColoring M V E C f
theorem isZFProperVertexColorable_def (M) (V E C) :
    IsZFProperVertexColorable M V E C = ∃ f, IsZFProperVertexColoring M V E C f := by rfl
@[grind =] theorem isZFProperVertexColorable_iff :
    IsZFProperVertexColorable M V E C ↔ ∃ f, IsZFProperVertexColoring M V E C f := by rfl

/-- `(V, E)` is $\kappa$-proper vertex colorable in `M`. -/
def IsCardProperVertexColorable (M : ZFClass.{u}) (V E κ : ZFSet.{u}) : Prop :=
  ∃ C ∈ M, scottCard M C = κ ∧ IsZFProperVertexColorable M V E C
theorem isCardProperVertexColorable_def (M) (V E κ) : IsCardProperVertexColorable M V E κ =
    (∃ C ∈ M, scottCard M C = κ ∧ IsZFProperVertexColorable M V E C) := by rfl
@[grind =] theorem isCardProperVertexColorable_iff : IsCardProperVertexColorable M V E κ ↔
    ∃ C ∈ M, scottCard M C = κ ∧ IsZFProperVertexColorable M V E C := by rfl

/-- `κ` is the chromatic number of `(V, E)` in `M`. -/
def IsChromaticNumber (M : ZFClass.{u}) (V E κ : ZFSet.{u}) : Prop :=
  IsZFCardinal M κ ∧ IsCardProperVertexColorable M V E κ ∧
    ∀ μ, IsZFCardinal M μ → IsCardProperVertexColorable M V E μ → CardinalLE M κ μ
theorem isChromaticNumber_def (M) (V E κ) : IsChromaticNumber M V E κ =
    (IsZFCardinal M κ ∧ IsCardProperVertexColorable M V E κ ∧
      ∀ μ, IsZFCardinal M μ → IsCardProperVertexColorable M V E μ → CardinalLE M κ μ) := by rfl
@[grind =] theorem isChromaticNumber_iff : IsChromaticNumber M V E κ ↔
    IsZFCardinal M κ ∧ IsCardProperVertexColorable M V E κ ∧
      ∀ μ, IsZFCardinal M μ → IsCardProperVertexColorable M V E μ → CardinalLE M κ μ := by rfl

/-- `(V, E)` has a chromatic number in `M`. -/
def HasChromaticNumber (M : ZFClass.{u}) (V E : ZFSet.{u}) : Prop :=
  ∃ κ, IsChromaticNumber M V E κ
theorem hasChromaticNumber_def (M) (V E) :
    HasChromaticNumber M V E = ∃ κ, IsChromaticNumber M V E κ := by rfl
@[grind =] theorem hasChromaticNumber_iff :
    HasChromaticNumber M V E ↔ ∃ κ, IsChromaticNumber M V E κ := by rfl
theorem hasChromaticNumber_iff_of_isZFModel (hM : M.IsZFModel) :
    HasChromaticNumber M V E ↔ ∃ C ∈ M, IsZFProperVertexColorable M V E C ∧
      ∀ C' ∈ M, IsZFProperVertexColorable M V E C' → CardLE M C C' :=
  hasChromaticNumber_iff.trans (exists_least_cardinal_iff hM)

/-- `f ∈ M` is a proper edge coloring of `(V, E)` with color set `C ∈ M`. -/
def IsZFProperEdgeColoring (M : ZFClass.{u}) (V E C f : ZFSet.{u}) : Prop :=
  C ∈ M ∧ f ∈ M ∧ ZFSet.IsFunc E C f ∧ ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
    (∃ v ∈ V, v ∈ e₁ ∧ v ∈ e₂) → ∀ c, ZFSet.pair e₁ c ∈ f → ¬ ZFSet.pair e₂ c ∈ f
theorem isZFProperEdgeColoring_def (M) (V E C f) : IsZFProperEdgeColoring M V E C f =
    (C ∈ M ∧ f ∈ M ∧ ZFSet.IsFunc E C f ∧ ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      (∃ v ∈ V, v ∈ e₁ ∧ v ∈ e₂) → ∀ c, ZFSet.pair e₁ c ∈ f → ¬ ZFSet.pair e₂ c ∈ f) := by rfl
@[grind =] theorem isZFProperEdgeColoring_iff : IsZFProperEdgeColoring M V E C f ↔
    C ∈ M ∧ f ∈ M ∧ ZFSet.IsFunc E C f ∧ ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      (∃ v ∈ V, v ∈ e₁ ∧ v ∈ e₂) → ∀ c, ZFSet.pair e₁ c ∈ f → ¬ ZFSet.pair e₂ c ∈ f := by rfl

private lemma mem_symm_zfEdgeEquiv (hG : IsZFGraph V E) (x : ↥E) (w : ↥V)
    (hw : w.1 ∈ x.1) : w ∈ ((zfEdgeEquiv hG).symm x).1 := by
  have hx := congrArg Subtype.val ((zfEdgeEquiv hG).apply_symm_apply x)
  rcases hs : (zfEdgeEquiv hG).symm x with ⟨q, hq⟩; induction q using Sym2.ind with | _ a b =>
  rw [hs] at hx; rw [← hx] at hw
  exact (ZFSet.mem_insert_iff.mp hw).elim (fun h ↦ Sym2.mem_iff.mpr (Or.inl (Subtype.ext h)))
    (fun h ↦ Sym2.mem_iff.mpr (Or.inr (Subtype.ext (ZFSet.mem_singleton.mp h))))

theorem isZFProperEdgeColoring_iff_exists_isProperEdgeColoring (hG : IsZFGraph V E) :
    IsZFProperEdgeColoring M V E C f ↔ C ∈ M ∧ f ∈ M ∧
      ∃ c : (zfSimpleGraph V E).EdgeLabeling ↥C, (zfSimpleGraph V E).IsProperEdgeColoring c ∧
        f = mapToZFFunc (fun e : ↥E ↦ c ((zfEdgeEquiv hG).symm e)) := by
  refine ⟨fun ⟨hCM, hfM, hf, hprop⟩ ↦ ⟨hCM, hfM, zfFuncToMap hf ∘ zfEdgeEquiv hG, ?_, ?_⟩,
    fun ⟨hCM, hfM, c, hc, heq⟩ ↦ ?_⟩
  · intro s₁ s₂ hadj heq; dsimp only [Function.comp_apply] at heq
    obtain ⟨hsne, v, hv₁, hv₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
    have hmem : ∀ s : (zfSimpleGraph V E).edgeSet, v ∈ s.1 → v.1 ∈ (zfEdgeEquiv hG s).1 := by
      rintro ⟨s, hs⟩ hv; induction s using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
    have hp₂ := pair_zfFuncToMap_mem hf (zfEdgeEquiv hG s₂); rw [← heq] at hp₂
    exact hprop _ (zfEdgeEquiv hG s₁).2 _ (zfEdgeEquiv hG s₂).2
      (fun h ↦ hsne ((zfEdgeEquiv hG).injective (Subtype.ext h)))
      ⟨v.1, v.2, hmem s₁ hv₁, hmem s₂ hv₂⟩ _ (pair_zfFuncToMap_mem hf _) hp₂
  · conv_lhs => rw [← mapToZFFunc_zfFuncToMap hf]
    congr 1; ext e; simp
  · subst heq
    refine ⟨hCM, hfM, isFunc_mapToZFFunc _, fun e₁ _ e₂ _ hne ⟨w, hwV, hw₁, hw₂⟩ _ h₁ h₂ ↦ ?_⟩
    obtain ⟨x₁, hx₁⟩ := mem_mapToZFFunc.mp h₁; obtain ⟨x₂, hx₂⟩ := mem_mapToZFFunc.mp h₂
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hx₁; obtain ⟨rfl, hcol⟩ := ZFSet.pair_injective hx₂
    exact hc (SimpleGraph.lineGraph_adj_iff_exists.mpr
      ⟨fun h ↦ hne (congrArg Subtype.val ((zfEdgeEquiv hG).symm.injective.eq_iff.mp h)),
        ⟨w, hwV⟩, mem_symm_zfEdgeEquiv hG x₁ ⟨w, hwV⟩ hw₁,
        mem_symm_zfEdgeEquiv hG x₂ ⟨w, hwV⟩ hw₂⟩) (Subtype.ext hcol)

/-- `(V, E)` is properly edge-colorable with color set `C` in `M`. -/
def IsZFProperEdgeColorable (M : ZFClass.{u}) (V E C : ZFSet.{u}) : Prop :=
  ∃ f, IsZFProperEdgeColoring M V E C f
theorem isZFProperEdgeColorable_def (M) (V E C) :
    IsZFProperEdgeColorable M V E C = ∃ f, IsZFProperEdgeColoring M V E C f := by rfl
@[grind =] theorem isZFProperEdgeColorable_iff :
    IsZFProperEdgeColorable M V E C ↔ ∃ f, IsZFProperEdgeColoring M V E C f := by rfl

/-- `(V, E)` is $\kappa$-proper edge colorable in `M`. -/
def IsCardProperEdgeColorable (M : ZFClass.{u}) (V E κ : ZFSet.{u}) : Prop :=
  ∃ C ∈ M, scottCard M C = κ ∧ IsZFProperEdgeColorable M V E C
theorem isCardProperEdgeColorable_def (M) (V E κ) : IsCardProperEdgeColorable M V E κ =
    (∃ C ∈ M, scottCard M C = κ ∧ IsZFProperEdgeColorable M V E C) := by rfl
@[grind =] theorem isCardProperEdgeColorable_iff : IsCardProperEdgeColorable M V E κ ↔
    ∃ C ∈ M, scottCard M C = κ ∧ IsZFProperEdgeColorable M V E C := by rfl

/-- `κ` is the chromatic index of `(V, E)` in `M`. -/
def IsChromaticIndex (M : ZFClass.{u}) (V E κ : ZFSet.{u}) : Prop :=
  IsZFCardinal M κ ∧ IsCardProperEdgeColorable M V E κ ∧
    ∀ μ, IsZFCardinal M μ → IsCardProperEdgeColorable M V E μ → CardinalLE M κ μ
theorem isChromaticIndex_def (M) (V E κ) : IsChromaticIndex M V E κ =
    (IsZFCardinal M κ ∧ IsCardProperEdgeColorable M V E κ ∧
      ∀ μ, IsZFCardinal M μ → IsCardProperEdgeColorable M V E μ → CardinalLE M κ μ) := by rfl
@[grind =] theorem isChromaticIndex_iff : IsChromaticIndex M V E κ ↔
    IsZFCardinal M κ ∧ IsCardProperEdgeColorable M V E κ ∧
      ∀ μ, IsZFCardinal M μ → IsCardProperEdgeColorable M V E μ → CardinalLE M κ μ := by rfl

/-- `(V, E)` has a chromatic index in `M`. -/
def HasChromaticIndex (M : ZFClass.{u}) (V E : ZFSet.{u}) : Prop := ∃ κ, IsChromaticIndex M V E κ
theorem hasChromaticIndex_def (M) (V E) :
    HasChromaticIndex M V E = ∃ κ, IsChromaticIndex M V E κ := by rfl
@[grind =] theorem hasChromaticIndex_iff :
    HasChromaticIndex M V E ↔ ∃ κ, IsChromaticIndex M V E κ := by rfl
theorem hasChromaticIndex_iff_of_isZFModel (hM : M.IsZFModel) :
    HasChromaticIndex M V E ↔ ∃ C ∈ M, IsZFProperEdgeColorable M V E C ∧
      ∀ C' ∈ M, IsZFProperEdgeColorable M V E C' → CardLE M C C' :=
  hasChromaticIndex_iff.trans (exists_least_cardinal_iff hM)

/-- `f ∈ M` is a `C`-irreducible proper vertex coloring of `(V, E)`. -/
def IsZFIrreducibleColoring (M : ZFClass.{u}) (V E C f : ZFSet.{u}) : Prop :=
  IsZFProperVertexColoring M V E C f ∧
    ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → ∃ u ∈ V, ∃ v ∈ V, ({u, v} : ZFSet.{u}) ∈ E ∧
      (ZFSet.pair u c₁ ∈ f ∨ ZFSet.pair u c₂ ∈ f) ∧ (ZFSet.pair v c₁ ∈ f ∨ ZFSet.pair v c₂ ∈ f)
theorem isZFIrreducibleColoring_def (M) (V E C f) : IsZFIrreducibleColoring M V E C f =
    (IsZFProperVertexColoring M V E C f ∧ ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → ∃ u ∈ V, ∃ v ∈ V,
      ({u, v} : ZFSet.{u}) ∈ E ∧ (ZFSet.pair u c₁ ∈ f ∨ ZFSet.pair u c₂ ∈ f) ∧
        (ZFSet.pair v c₁ ∈ f ∨ ZFSet.pair v c₂ ∈ f)) := by rfl
@[grind =] theorem isZFIrreducibleColoring_iff : IsZFIrreducibleColoring M V E C f ↔
    IsZFProperVertexColoring M V E C f ∧ ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → ∃ u ∈ V, ∃ v ∈ V,
      ({u, v} : ZFSet.{u}) ∈ E ∧ (ZFSet.pair u c₁ ∈ f ∨ ZFSet.pair u c₂ ∈ f) ∧
        (ZFSet.pair v c₁ ∈ f ∨ ZFSet.pair v c₂ ∈ f) := by rfl

/-- `(V, E)` admits an irreducible proper vertex coloring in `M`. -/
def HasIrreducibleProperColoring (M : ZFClass.{u}) (V E : ZFSet.{u}) : Prop :=
  ∃ C f, IsZFIrreducibleColoring M V E C f
theorem hasIrreducibleProperColoring_def (M) (V E) :
    HasIrreducibleProperColoring M V E = ∃ C f, IsZFIrreducibleColoring M V E C f := by rfl
@[grind =] theorem hasIrreducibleProperColoring_iff :
    HasIrreducibleProperColoring M V E ↔ ∃ C f, IsZFIrreducibleColoring M V E C f := by rfl

/-- `φ ∈ M` is a graph automorphism of `(V, E)` in `M`. -/
def IsZFAutomorphism (M : ZFClass.{u}) (V E φ : ZFSet.{u}) : Prop :=
  φ ∈ M ∧ ZFSet.IsZFBijection V V φ ∧ ∀ u ∈ V, ∀ v ∈ V, ∀ u' ∈ V, ∀ v' ∈ V,
    ZFSet.pair u u' ∈ φ → ZFSet.pair v v' ∈ φ →
      (({u, v} : ZFSet.{u}) ∈ E ↔ ({u', v'} : ZFSet.{u}) ∈ E)
theorem isZFAutomorphism_def (M) (V E φ) : IsZFAutomorphism M V E φ =
    (φ ∈ M ∧ ZFSet.IsZFBijection V V φ ∧ ∀ u ∈ V, ∀ v ∈ V, ∀ u' ∈ V, ∀ v' ∈ V,
      ZFSet.pair u u' ∈ φ → ZFSet.pair v v' ∈ φ →
        (({u, v} : ZFSet.{u}) ∈ E ↔ ({u', v'} : ZFSet.{u}) ∈ E)) := by rfl
@[grind =] theorem isZFAutomorphism_iff : IsZFAutomorphism M V E φ ↔
    φ ∈ M ∧ ZFSet.IsZFBijection V V φ ∧ ∀ u ∈ V, ∀ v ∈ V, ∀ u' ∈ V, ∀ v' ∈ V,
      ZFSet.pair u u' ∈ φ → ZFSet.pair v v' ∈ φ →
        (({u, v} : ZFSet.{u}) ∈ E ↔ ({u', v'} : ZFSet.{u}) ∈ E) := by rfl

theorem isZFAutomorphism_iff_exists_iso (hG : IsZFGraph V E) : IsZFAutomorphism M V E φ ↔
    φ ∈ M ∧ ∃ e : zfSimpleGraph V E ≃g zfSimpleGraph V E, φ = mapToZFFunc e.toEquiv := by
  refine ⟨fun ⟨hφM, hbij, hadj⟩ ↦ ?_, fun ⟨hφM, e, heq⟩ ↦ ?_⟩
  · let g := zfFuncToMap hbij.1
    have hbijMap : Function.Bijective g :=
      ⟨fun x₁ x₂ h ↦ Subtype.ext (hbij.2.1 x₁.1 x₁.2 x₂.1 x₂.2 (g x₁).1
          (pair_zfFuncToMap_mem hbij.1 x₁) (by rw [h]; exact pair_zfFuncToMap_mem hbij.1 x₂)),
        fun y ↦ let ⟨a, ha, hay⟩ := hbij.2.2 y.1 y.2
          ⟨⟨a, ha⟩, (zfFuncToMap_eq_iff hbij.1 ⟨a, ha⟩ y).mpr hay⟩⟩
    let eqv : ↥V ≃ ↥V := Equiv.ofBijective g hbijMap
    refine ⟨hφM, ⟨eqv, fun {x y} ↦ ?_⟩, (mapToZFFunc_zfFuncToMap hbij.1).symm⟩
    simp only [zfSimpleGraph_adj, show ⇑eqv = g from rfl]
    exact ⟨fun ⟨hne, hE⟩ ↦ ⟨fun h ↦ hne (congrArg eqv h),
        (hadj x.1 x.2 y.1 y.2 (g x).1 (g x).2 (g y).1 (g y).2
          (pair_zfFuncToMap_mem hbij.1 x) (pair_zfFuncToMap_mem hbij.1 y)).mpr hE⟩,
      fun ⟨hne, hE⟩ ↦ ⟨fun h ↦ hne (hbijMap.1 h),
        (hadj x.1 x.2 y.1 y.2 (g x).1 (g x).2 (g y).1 (g y).2
          (pair_zfFuncToMap_mem hbij.1 x) (pair_zfFuncToMap_mem hbij.1 y)).mp hE⟩⟩
  · subst heq
    refine ⟨hφM, ⟨isFunc_mapToZFFunc e.toEquiv, fun a₁ _ a₂ _ b h₁ h₂ ↦ ?_, fun b hb ↦
        ⟨(e.symm ⟨b, hb⟩).1, (e.symm ⟨b, hb⟩).2, mem_mapToZFFunc.mpr ⟨e.symm ⟨b, hb⟩, by simp⟩⟩⟩,
      fun u _ v _ u' _ v' _ huu' hvv' ↦ ?_⟩
    · obtain ⟨x₁, hx₁⟩ := mem_mapToZFFunc.mp h₁; obtain ⟨x₂, hx₂⟩ := mem_mapToZFFunc.mp h₂
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hx₁
      obtain ⟨rfl, hbEq⟩ := ZFSet.pair_injective hx₂
      exact congrArg Subtype.val (e.injective (Subtype.ext hbEq))
    · obtain ⟨x, hx⟩ := mem_mapToZFFunc.mp huu'; obtain ⟨y, hy⟩ := mem_mapToZFFunc.mp hvv'
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hx; obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hy
      by_cases hxy : x = y
      · subst hxy; exact iff_of_false (singleton_notMem_of_isZFGraph hG _)
          (singleton_notMem_of_isZFGraph hG _)
      · exact ⟨fun hE ↦ (e.map_adj_iff.mpr ⟨hxy, hE⟩).2,
          fun hE ↦ (e.map_adj_iff.mp ⟨fun h ↦ hxy (e.injective h), hE⟩).2⟩

/-- Automorphism orbit of a vertex `a` in `(V, E)` inside `M`. -/
def zfAutOrbit (M : ZFClass.{u}) (V E a : ZFSet.{u}) : Set ZFSet.{u} :=
  {b : ZFSet.{u} | b ∈ V ∧ ∃ φ, IsZFAutomorphism M V E φ ∧ ZFSet.pair a b ∈ φ}
theorem zfAutOrbit_def (M : ZFClass.{u}) (V E a : ZFSet.{u}) : zfAutOrbit M V E a =
    {b : ZFSet.{u} | b ∈ V ∧ ∃ φ, IsZFAutomorphism M V E φ ∧ ZFSet.pair a b ∈ φ} := by rfl
@[simp, grind =] theorem mem_zfAutOrbit :
    b ∈ zfAutOrbit M V E a ↔ b ∈ V ∧ ∃ φ, IsZFAutomorphism M V E φ ∧ ZFSet.pair a b ∈ φ := by rfl

/-- `f ∈ M` is a distinguishing vertex coloring of `(V, E)` with color set `C ∈ M`. -/
def IsZFDistinguishingVertexColoring (M : ZFClass.{u}) (V E C f : ZFSet.{u}) : Prop :=
  C ∈ M ∧ f ∈ M ∧ ZFSet.IsFunc V C f ∧ ∀ φ, IsZFAutomorphism M V E φ →
    (∀ u ∈ V, ∀ v ∈ V, ZFSet.pair u v ∈ φ → ∀ c, ZFSet.pair u c ∈ f → ZFSet.pair v c ∈ f) →
    φ = ZFClass.zfId V
theorem isZFDistinguishingVertexColoring_def (M) (V E C f) :
    IsZFDistinguishingVertexColoring M V E C f = (C ∈ M ∧ f ∈ M ∧ ZFSet.IsFunc V C f ∧
      ∀ φ, IsZFAutomorphism M V E φ →
        (∀ u ∈ V, ∀ v ∈ V, ZFSet.pair u v ∈ φ → ∀ c, ZFSet.pair u c ∈ f → ZFSet.pair v c ∈ f) →
        φ = ZFClass.zfId V) := by rfl
@[grind =] theorem isZFDistinguishingVertexColoring_iff :
    IsZFDistinguishingVertexColoring M V E C f ↔ C ∈ M ∧ f ∈ M ∧ ZFSet.IsFunc V C f ∧
      ∀ φ, IsZFAutomorphism M V E φ →
        (∀ u ∈ V, ∀ v ∈ V, ZFSet.pair u v ∈ φ → ∀ c, ZFSet.pair u c ∈ f → ZFSet.pair v c ∈ f) →
        φ = ZFClass.zfId V := by rfl

/-- `(V, E)` is distinguishingly vertex-colorable with color set `C` in `M`. -/
def IsZFDistinguishingVertexColorable (M : ZFClass.{u}) (V E C : ZFSet.{u}) : Prop :=
  ∃ f, IsZFDistinguishingVertexColoring M V E C f
theorem isZFDistinguishingVertexColorable_def (M) (V E C) :
    IsZFDistinguishingVertexColorable M V E C =
      ∃ f, IsZFDistinguishingVertexColoring M V E C f := by rfl
@[grind =] theorem isZFDistinguishingVertexColorable_iff :
    IsZFDistinguishingVertexColorable M V E C ↔
      ∃ f, IsZFDistinguishingVertexColoring M V E C f := by rfl

/-- `(V, E)` is $\kappa$-distinguishing vertex colorable in `M`. -/
def IsCardDistinguishingVertexColorable (M : ZFClass.{u}) (V E κ : ZFSet.{u}) : Prop :=
  ∃ C ∈ M, scottCard M C = κ ∧ IsZFDistinguishingVertexColorable M V E C
theorem isCardDistinguishingVertexColorable_def (M) (V E κ) :
    IsCardDistinguishingVertexColorable M V E κ =
      (∃ C ∈ M, scottCard M C = κ ∧ IsZFDistinguishingVertexColorable M V E C) := by rfl
@[grind =] theorem isCardDistinguishingVertexColorable_iff :
    IsCardDistinguishingVertexColorable M V E κ ↔
      ∃ C ∈ M, scottCard M C = κ ∧ IsZFDistinguishingVertexColorable M V E C := by rfl

/-- `κ` is the distinguishing number of `(V, E)` in `M`. -/
def IsDistinguishingNumber (M : ZFClass.{u}) (V E κ : ZFSet.{u}) : Prop :=
  IsZFCardinal M κ ∧ IsCardDistinguishingVertexColorable M V E κ ∧
    ∀ μ, IsZFCardinal M μ → IsCardDistinguishingVertexColorable M V E μ → CardinalLE M κ μ
theorem isDistinguishingNumber_def (M) (V E κ) : IsDistinguishingNumber M V E κ =
    (IsZFCardinal M κ ∧ IsCardDistinguishingVertexColorable M V E κ ∧ ∀ μ, IsZFCardinal M μ →
      IsCardDistinguishingVertexColorable M V E μ → CardinalLE M κ μ) := by rfl
@[grind =] theorem isDistinguishingNumber_iff : IsDistinguishingNumber M V E κ ↔
    IsZFCardinal M κ ∧ IsCardDistinguishingVertexColorable M V E κ ∧ ∀ μ, IsZFCardinal M μ →
      IsCardDistinguishingVertexColorable M V E μ → CardinalLE M κ μ := by rfl

/-- `(V, E)` has a distinguishing number in `M`. -/
def HasDistinguishingNumber (M : ZFClass.{u}) (V E : ZFSet.{u}) : Prop :=
  ∃ κ, IsDistinguishingNumber M V E κ
theorem hasDistinguishingNumber_def (M) (V E) :
    HasDistinguishingNumber M V E = ∃ κ, IsDistinguishingNumber M V E κ := by rfl
@[grind =] theorem hasDistinguishingNumber_iff :
    HasDistinguishingNumber M V E ↔ ∃ κ, IsDistinguishingNumber M V E κ := by rfl
theorem hasDistinguishingNumber_iff_of_isZFModel (hM : M.IsZFModel) :
    HasDistinguishingNumber M V E ↔ ∃ C ∈ M, IsZFDistinguishingVertexColorable M V E C ∧
      ∀ C' ∈ M, IsZFDistinguishingVertexColorable M V E C' → CardLE M C C' :=
  hasDistinguishingNumber_iff.trans (exists_least_cardinal_iff hM)

/-- `f ∈ M` is a distinguishing edge coloring of `(V, E)` with color set `C ∈ M`. -/
def IsZFDistinguishingEdgeColoring (M : ZFClass.{u}) (V E C f : ZFSet.{u}) : Prop :=
  C ∈ M ∧ f ∈ M ∧ ZFSet.IsFunc E C f ∧ ∀ φ, IsZFAutomorphism M V E φ →
    (∀ u ∈ V, ∀ v ∈ V, ∀ u' ∈ V, ∀ v' ∈ V, ({u, v} : ZFSet.{u}) ∈ E →
      ZFSet.pair u u' ∈ φ → ZFSet.pair v v' ∈ φ →
      ∀ c, ZFSet.pair ({u, v} : ZFSet.{u}) c ∈ f → ZFSet.pair ({u', v'} : ZFSet.{u}) c ∈ f) →
    φ = ZFClass.zfId V
theorem isZFDistinguishingEdgeColoring_def (M) (V E C f) :
    IsZFDistinguishingEdgeColoring M V E C f = (C ∈ M ∧ f ∈ M ∧ ZFSet.IsFunc E C f ∧
      ∀ φ, IsZFAutomorphism M V E φ →
        (∀ u ∈ V, ∀ v ∈ V, ∀ u' ∈ V, ∀ v' ∈ V, ({u, v} : ZFSet.{u}) ∈ E →
          ZFSet.pair u u' ∈ φ → ZFSet.pair v v' ∈ φ →
          ∀ c, ZFSet.pair ({u, v} : ZFSet.{u}) c ∈ f → ZFSet.pair ({u', v'} : ZFSet.{u}) c ∈ f) →
        φ = ZFClass.zfId V) := by rfl
@[grind =] theorem isZFDistinguishingEdgeColoring_iff :
    IsZFDistinguishingEdgeColoring M V E C f ↔ C ∈ M ∧ f ∈ M ∧ ZFSet.IsFunc E C f ∧
      ∀ φ, IsZFAutomorphism M V E φ →
        (∀ u ∈ V, ∀ v ∈ V, ∀ u' ∈ V, ∀ v' ∈ V, ({u, v} : ZFSet.{u}) ∈ E →
          ZFSet.pair u u' ∈ φ → ZFSet.pair v v' ∈ φ →
          ∀ c, ZFSet.pair ({u, v} : ZFSet.{u}) c ∈ f → ZFSet.pair ({u', v'} : ZFSet.{u}) c ∈ f) →
        φ = ZFClass.zfId V := by rfl

/-- `(V, E)` is distinguishingly edge-colorable with color set `C` in `M`. -/
def IsZFDistinguishingEdgeColorable (M : ZFClass.{u}) (V E C : ZFSet.{u}) : Prop :=
  ∃ f, IsZFDistinguishingEdgeColoring M V E C f
theorem isZFDistinguishingEdgeColorable_def (M) (V E C) :
    IsZFDistinguishingEdgeColorable M V E C =
      ∃ f, IsZFDistinguishingEdgeColoring M V E C f := by rfl
@[grind =] theorem isZFDistinguishingEdgeColorable_iff :
    IsZFDistinguishingEdgeColorable M V E C ↔
      ∃ f, IsZFDistinguishingEdgeColoring M V E C f := by rfl

/-- `(V, E)` is $\kappa$-distinguishing edge colorable in `M`. -/
def IsCardDistinguishingEdgeColorable (M : ZFClass.{u}) (V E κ : ZFSet.{u}) : Prop :=
  ∃ C ∈ M, scottCard M C = κ ∧ IsZFDistinguishingEdgeColorable M V E C
theorem isCardDistinguishingEdgeColorable_def (M) (V E κ) :
    IsCardDistinguishingEdgeColorable M V E κ =
      (∃ C ∈ M, scottCard M C = κ ∧ IsZFDistinguishingEdgeColorable M V E C) := by rfl
@[grind =] theorem isCardDistinguishingEdgeColorable_iff :
    IsCardDistinguishingEdgeColorable M V E κ ↔
      ∃ C ∈ M, scottCard M C = κ ∧ IsZFDistinguishingEdgeColorable M V E C := by rfl

/-- `κ` is the distinguishing index of `(V, E)` in `M`. -/
def IsDistinguishingIndex (M : ZFClass.{u}) (V E κ : ZFSet.{u}) : Prop :=
  IsZFCardinal M κ ∧ IsCardDistinguishingEdgeColorable M V E κ ∧
    ∀ μ, IsZFCardinal M μ → IsCardDistinguishingEdgeColorable M V E μ → CardinalLE M κ μ
theorem isDistinguishingIndex_def (M) (V E κ) : IsDistinguishingIndex M V E κ =
    (IsZFCardinal M κ ∧ IsCardDistinguishingEdgeColorable M V E κ ∧ ∀ μ, IsZFCardinal M μ →
      IsCardDistinguishingEdgeColorable M V E μ → CardinalLE M κ μ) := by rfl
@[grind =] theorem isDistinguishingIndex_iff : IsDistinguishingIndex M V E κ ↔
    IsZFCardinal M κ ∧ IsCardDistinguishingEdgeColorable M V E κ ∧ ∀ μ, IsZFCardinal M μ →
      IsCardDistinguishingEdgeColorable M V E μ → CardinalLE M κ μ := by rfl

/-- `(V, E)` has a distinguishing index in `M`. -/
def HasDistinguishingIndex (M : ZFClass.{u}) (V E : ZFSet.{u}) : Prop :=
  ∃ κ, IsDistinguishingIndex M V E κ
theorem hasDistinguishingIndex_def (M) (V E) :
    HasDistinguishingIndex M V E = ∃ κ, IsDistinguishingIndex M V E κ := by rfl
@[grind =] theorem hasDistinguishingIndex_iff :
    HasDistinguishingIndex M V E ↔ ∃ κ, IsDistinguishingIndex M V E κ := by rfl
theorem hasDistinguishingIndex_iff_of_isZFModel (hM : M.IsZFModel) :
    HasDistinguishingIndex M V E ↔ ∃ C ∈ M, IsZFDistinguishingEdgeColorable M V E C ∧
      ∀ C' ∈ M, IsZFDistinguishingEdgeColorable M V E C' → CardLE M C C' :=
  hasDistinguishingIndex_iff.trans (exists_least_cardinal_iff hM)

private lemma mem_omega_iff_natCast :
    x ∈ ZFSet.omega.{u} ↔ ∃ n : ℕ, x = (n : Ordinal.{u}).toZFSet := by
  rw [ZFSet.omega_eq_toZFSet_omega0, Ordinal.mem_toZFSet_iff]
  refine ⟨fun ⟨β, hβ, hEq⟩ ↦ ?_, fun ⟨n, hEq⟩ ↦ ⟨n, Ordinal.lt_omega0.mpr ⟨n, rfl⟩, hEq.symm⟩⟩
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ; exact ⟨n, hEq.symm⟩

private lemma natCast_toZFSet_inj {m n : ℕ}
    (h : (m : Ordinal.{u}).toZFSet = (n : Ordinal.{u}).toZFSet) : m = n :=
  Nat.cast_injective (Ordinal.toZFSet_injective h)

/-- `(V, E)` contains a ray belonging to `M`. -/
def HasZFRay (M : ZFClass.{u}) (V E : ZFSet.{u}) : Prop :=
  ∃ r : ℕ → ↥V, (zfSimpleGraph V E).IsRay r ∧
    (ZFSet.iUnion fun n : ℕ ↦ {ZFSet.pair (n : Ordinal.{u}).toZFSet (r n).1}) ∈ M
theorem hasZFRay_def (M) (V E) : HasZFRay M V E = (∃ r : ℕ → ↥V, (zfSimpleGraph V E).IsRay r ∧
    (ZFSet.iUnion fun n : ℕ ↦ {ZFSet.pair (n : Ordinal.{u}).toZFSet (r n).1}) ∈ M) := by rfl
@[grind =] theorem hasZFRay_iff : HasZFRay M V E ↔
    ∃ r : ℕ → ↥V, (zfSimpleGraph V E).IsRay r ∧
      (ZFSet.iUnion fun n : ℕ ↦ {ZFSet.pair (n : Ordinal.{u}).toZFSet (r n).1}) ∈ M := by rfl

theorem hasZFRay_iff_exists_zfInjection :
    HasZFRay M V E ↔ ∃ f ∈ M, ZFSet.IsZFInjection ZFSet.omega V f ∧
      ∀ n : ℕ, ∀ u v, ZFSet.pair (n : Ordinal.{u}).toZFSet u ∈ f →
        ZFSet.pair ((n + 1 : ℕ) : Ordinal.{u}).toZFSet v ∈ f → ({u, v} : ZFSet.{u}) ∈ E := by
  refine ⟨fun ⟨r, hr, hfM⟩ ↦ ?_, fun ⟨f, hfM, hinj, hadj⟩ ↦ ?_⟩
  · rw [SimpleGraph.isRay_iff] at hr
    let f := ZFSet.iUnion fun n : ℕ ↦ {ZFSet.pair (n : Ordinal.{u}).toZFSet (r n).1}
    have hmem : ∀ {p}, p ∈ f ↔ ∃ n : ℕ, p = ZFSet.pair (n : Ordinal.{u}).toZFSet (r n).1 := by
      intro p; simp [f]
    refine ⟨f, hfM, ⟨⟨fun p hp ↦ ?_, fun z hz ↦ ?_⟩, fun a₁ _ a₂ _ b h₁ h₂ ↦ ?_⟩,
      fun n u v hu hv ↦ ?_⟩
    · obtain ⟨n, rfl⟩ := hmem.mp hp
      exact ZFSet.pair_mem_prod.mpr ⟨mem_omega_iff_natCast.mpr ⟨n, rfl⟩, (r n).2⟩
    · obtain ⟨n, rfl⟩ := mem_omega_iff_natCast.mp hz
      refine ⟨(r n).1, hmem.mpr ⟨n, rfl⟩, fun w hw ↦ ?_⟩
      obtain ⟨m, hm⟩ := hmem.mp hw; obtain ⟨hnm, hwr⟩ := ZFSet.pair_injective hm
      exact hwr.trans (congrArg (fun k ↦ (r k).1) (natCast_toZFSet_inj hnm.symm))
    · obtain ⟨m₁, hm₁⟩ := hmem.mp h₁; obtain ⟨m₂, hm₂⟩ := hmem.mp h₂
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hm₁
      obtain ⟨rfl, hrEq⟩ := ZFSet.pair_injective hm₂
      exact congrArg (fun k : ℕ ↦ (k : Ordinal.{u}).toZFSet) (hr.1 (Subtype.ext hrEq))
    · obtain ⟨m₁, hm₁⟩ := hmem.mp hu; obtain ⟨m₂, hm₂⟩ := hmem.mp hv
      obtain ⟨hn₁, rfl⟩ := ZFSet.pair_injective hm₁; obtain ⟨hn₂, rfl⟩ := ZFSet.pair_injective hm₂
      rw [← natCast_toZFSet_inj hn₁, ← natCast_toZFSet_inj hn₂]; exact (hr.2 n).2
  · let ωEl : ℕ → ↥ZFSet.omega.{u} := fun n ↦ ⟨(n : Ordinal.{u}).toZFSet,
      mem_omega_iff_natCast.mpr ⟨n, rfl⟩⟩
    let r : ℕ → ↥V := fun n ↦ zfFuncToMap hinj.1 (ωEl n)
    have hray : (zfSimpleGraph V E).IsRay r := by
      rw [SimpleGraph.isRay_iff]
      refine ⟨fun m n hmn ↦ natCast_toZFSet_inj (hinj.2 _ (ωEl m).2 _ (ωEl n).2 (r m).1
          (pair_zfFuncToMap_mem hinj.1 (ωEl m))
          (by rw [hmn]; exact pair_zfFuncToMap_mem hinj.1 (ωEl n))),
        fun n ↦ ⟨fun h ↦ Nat.succ_ne_self n (natCast_toZFSet_inj (hinj.2 _ (ωEl (n + 1)).2
          _ (ωEl n).2 (r n).1 (by rw [h]; exact pair_zfFuncToMap_mem hinj.1 (ωEl (n + 1)))
          (pair_zfFuncToMap_mem hinj.1 (ωEl n)))),
          hadj n (r n).1 (r (n + 1)).1 (pair_zfFuncToMap_mem hinj.1 (ωEl n))
            (pair_zfFuncToMap_mem hinj.1 (ωEl (n + 1)))⟩⟩
    have hfEq :
        (ZFSet.iUnion fun n : ℕ ↦ {ZFSet.pair (n : Ordinal.{u}).toZFSet (r n).1}) = f := by
      ext p; simp only [ZFSet.mem_iUnion, ZFSet.mem_singleton]
      refine ⟨fun ⟨n, hp⟩ ↦ hp ▸ pair_zfFuncToMap_mem hinj.1 (ωEl n), fun hp ↦ ?_⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hinj.1.1 hp)
      obtain ⟨n, rfl⟩ := mem_omega_iff_natCast.mp ha
      exact ⟨n, congrArg (ZFSet.pair _)
        (congrArg Subtype.val ((zfFuncToMap_eq_iff hinj.1 (ωEl n) ⟨b, hb⟩).mpr hp)).symm⟩
    exact ⟨r, hray, hfEq.symm ▸ hfM⟩

/-- `(V, E)` is rayless inside `M`. -/
def IsZFRayless (M : ZFClass.{u}) (V E : ZFSet.{u}) : Prop := ¬ HasZFRay M V E
theorem isZFRayless_def (M) (V E) : IsZFRayless M V E = ¬ HasZFRay M V E := by rfl
@[simp, grind =] theorem isZFRayless_iff : IsZFRayless M V E ↔ ¬ HasZFRay M V E := by rfl

theorem isZFRayless_of_isRayless (h : (zfSimpleGraph V E).IsRayless) : IsZFRayless M V E :=
  fun ⟨r, hr, _⟩ ↦ ((SimpleGraph.isRayless_iff _).mp h) ⟨r, hr⟩

/-- König's infinity choice principle in `M`: every infinite locally finite connected graph in `M`
contains a ray in `M`. -/
def SatisfiesKonigRayChoice (M : ZFClass.{u}) : Prop :=
  ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
    IsZFConnected V E → HasZFRay M V E
theorem satisfiesKonigRayChoice_def (M) : SatisfiesKonigRayChoice M =
    (∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
      IsZFConnected V E → HasZFRay M V E) := by rfl
@[grind =] theorem satisfiesKonigRayChoice_iff : SatisfiesKonigRayChoice M ↔
    ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
      IsZFConnected V E → HasZFRay M V E := by rfl

/-- Set `X` is well-orderable inside `M` if `X` is equipotent in `M` to an ordinal in `M`. -/
def IsZFWellOrderable (M : ZFClass.{u}) (X : ZFSet.{u}) : Prop :=
  ∃ α : Ordinal.{u}, α.toZFSet ∈ M ∧ Equipotent M α.toZFSet X
theorem isZFWellOrderable_def (M) (X) : IsZFWellOrderable M X =
    (∃ α : Ordinal.{u}, α.toZFSet ∈ M ∧ Equipotent M α.toZFSet X) := by rfl
@[grind =] theorem isZFWellOrderable_iff :
    IsZFWellOrderable M X ↔ ∃ α : Ordinal.{u}, α.toZFSet ∈ M ∧ Equipotent M α.toZFSet X := by rfl

theorem isZFWellOrderable_iff_exists_wellOrder (hM : M.IsZFModel) (hX : X ∈ M) :
    IsZFWellOrderable M X ↔ ∃ R ∈ M, IsWellOrder ↥X (fun a b ↦ ZFSet.pair a.1 b.1 ∈ R) := by
  refine ⟨fun ⟨α, hαM, f, hfM, hf⟩ ↦ ?_, fun ⟨R, hRM, hwo⟩ ↦ ?_⟩
  · let htr := hM.isTransitiveClass
    let R := (X.prod X).sep fun p ↦ ∃ a b ξ η,
      p = ZFSet.pair a b ∧ ZFSet.pair ξ a ∈ f ∧ ZFSet.pair η b ∈ f ∧ ξ ∈ η
    have hRM : R ∈ M := (ZFClass.IsClassDefinable.congr (fun xs ↦
        ⟨fun ⟨a, b, ξ, η, hp, hξa, hηb, hξη⟩ ↦
          let h1 := ZFSet.pair_mem_prod.mp (hf.1.1 hξa)
          let h2 := ZFSet.pair_mem_prod.mp (hf.1.1 hηb)
          ⟨⟨a, htr.mem_of_mem hX h1.2⟩, ⟨b, htr.mem_of_mem hX h2.2⟩,
            ⟨ξ, htr.mem_of_mem hαM h1.1⟩, ⟨η, htr.mem_of_mem hαM h2.1⟩, ⟨⟨hp, hξa⟩, hηb, hξη⟩⟩,
         fun ⟨a, b, ξ, η, ⟨⟨hp, hξa⟩, hηb, hξη⟩⟩ ↦ ⟨a.1, b.1, ξ.1, η.1, hp, hξa, hηb, hξη⟩⟩) <|
      ZFClass.IsClassDefinable.ex (ZFClass.IsClassDefinable.ex (ZFClass.IsClassDefinable.ex
        (ZFClass.IsClassDefinable.ex
          ((((ZFClass.isClassDefinable_isPair htr).relabel ![3, 2, 4]).and
            (ZFClass.isClassDefinable_pairMem_const htr ⟨f, hfM⟩ 1 3)).and
            ((ZFClass.isClassDefinable_pairMem_const htr ⟨f, hfM⟩ 0 2).and
              (ZFClass.IsClassDefinable.of_mem 1 0))))))).sep_mem htr
      hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hX hX)
    let ginv := ZFClass.zfInv_isZFBijection hf
    let g : ↥X → ↥(α.toZFSet) := zfFuncToMap ginv.1
    have hginj : Function.Injective g := fun x₁ x₂ h ↦ Subtype.ext
      (ginv.2.1 x₁.1 x₁.2 x₂.1 x₂.2 (g x₁).1 (pair_zfFuncToMap_mem ginv.1 x₁)
        (by rw [h]; exact pair_zfFuncToMap_mem ginv.1 x₂))
    have hgf : ∀ x : ↥X, ZFSet.pair (g x).1 x.1 ∈ f := fun x ↦ by
      obtain ⟨_, _, _, hp, hfx⟩ := ZFClass.mem_zfInv_iff.mp (pair_zfFuncToMap_mem ginv.1 x)
      obtain ⟨hxEq, hgEq⟩ := ZFSet.pair_injective hp; exact hxEq ▸ hgEq ▸ hfx
    have hRiff : (fun a b : ↥X ↦ ZFSet.pair a.1 b.1 ∈ R) =
        Function.onFun (Subrel (· ∈ ·) (· ∈ α.toZFSet)) g := by
      ext a b; simp only [R, ZFSet.mem_sep, Subrel, Function.onFun]
      refine ⟨fun ⟨_, _, _, ξ, η, hp, hξa, hηb, hξη⟩ ↦ ?_, fun h ↦
        ⟨ZFSet.pair_mem_prod.mpr ⟨a.2, b.2⟩, a.1, b.1, (g a).1, (g b).1, rfl, hgf a, hgf b, h⟩⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
      have hξ := hf.2.1 ξ (ZFSet.pair_mem_prod.mp (hf.1.1 hξa)).1 (g a).1 (g a).2 a.1 hξa (hgf a)
      have hη := hf.2.1 η (ZFSet.pair_mem_prod.mp (hf.1.1 hηb)).1 (g b).1 (g b).2 b.1 hηb (hgf b)
      change (g a).1 ∈ (g b).1; rw [← hξ, ← hη]; exact hξη
    have : IsWellOrder ↥(α.toZFSet) (Subrel (· ∈ ·) (· ∈ α.toZFSet)) :=
      (ZFSet.isOrdinal_toZFSet α).isWellOrder
    exact ⟨R, hRM, hRiff ▸ hginj.isWellOrder _⟩
  · obtain ⟨ξ, hξM, f, hfM, hrel⟩ := hM.exists_ord_relIso hX hRM hwo
    exact ⟨ξ, hξM, f, hfM, hrel.isZFBijection⟩

/-! ### 6. Dedekind-Finiteness, Choice Principles, and First-Order Graph Isomorphism Invariance -/

/-- Set `X` is Dedekind-finite inside `M` ($\omega \not\preceq X$ in `M`). -/
def IsZFDedekindFinite (M : ZFClass.{u}) (X : ZFSet.{u}) : Prop := ¬ CardLE M ZFSet.omega X
theorem isZFDedekindFinite_def (M) (X) :
    IsZFDedekindFinite M X = ¬ CardLE M ZFSet.omega X := by rfl
@[simp, grind =] theorem isZFDedekindFinite_iff :
    IsZFDedekindFinite M X ↔ ¬ CardLE M ZFSet.omega X := by rfl

/-- Family `x` admits a choice function inside `M`. -/
def HasChoiceFunc (M : ZFClass.{u}) (x : ZFSet.{u}) : Prop :=
  ∃ c ∈ M, ZFSet.IsFunc x (ZFSet.sUnion x) c ∧ ∀ a ∈ x, ∀ y, ZFSet.pair a y ∈ c → y ∈ a
theorem hasChoiceFunc_def (M) (x) : HasChoiceFunc M x =
    (∃ c ∈ M, ZFSet.IsFunc x (ZFSet.sUnion x) c ∧ ∀ a ∈ x, ∀ y, ZFSet.pair a y ∈ c → y ∈ a) := by
  rfl
@[grind =] theorem hasChoiceFunc_iff : HasChoiceFunc M x ↔
    ∃ c ∈ M, ZFSet.IsFunc x (ZFSet.sUnion x) c ∧ ∀ a ∈ x, ∀ y, ZFSet.pair a y ∈ c → y ∈ a := by
  rfl

theorem satisfiesChoice_iff_forall_hasChoiceFunc :
    M.SatisfiesChoice ↔ ∀ x ∈ M, (∅ : ZFSet.{u}) ∉ x → HasChoiceFunc M x :=
  ZFClass.satisfiesChoice_iff

/-- Family `x` admits a partial choice function inside `M`. -/
def HasPartialChoiceFunc (M : ZFClass.{u}) (x : ZFSet.{u}) : Prop :=
  ∃ y ∈ M, y ⊆ x ∧ Infinite ↥y ∧ HasChoiceFunc M y
theorem hasPartialChoiceFunc_def (M) (x) :
    HasPartialChoiceFunc M x = (∃ y ∈ M, y ⊆ x ∧ Infinite ↥y ∧ HasChoiceFunc M y) := by rfl
@[grind =] theorem hasPartialChoiceFunc_iff :
    HasPartialChoiceFunc M x ↔ ∃ y ∈ M, y ⊆ x ∧ Infinite ↥y ∧ HasChoiceFunc M y := by rfl

/-- $\mathsf{AC}_2$ in `M`: every family in `M` of 2-element sets admits a choice function. -/
def SatisfiesAC2 (M : ZFClass.{u}) : Prop :=
  ∀ x ∈ M, (∀ a ∈ x, ∃ u v : ZFSet.{u}, u ≠ v ∧ a = {u, v}) → HasChoiceFunc M x
theorem satisfiesAC2_def (M) : SatisfiesAC2 M =
    (∀ x ∈ M, (∀ a ∈ x, ∃ u v : ZFSet.{u}, u ≠ v ∧ a = {u, v}) → HasChoiceFunc M x) := by rfl
@[grind =] theorem satisfiesAC2_iff : SatisfiesAC2 M ↔
    ∀ x ∈ M, (∀ a ∈ x, ∃ u v : ZFSet.{u}, u ≠ v ∧ a = {u, v}) → HasChoiceFunc M x := by rfl

/-- $\mathsf{AC}_{\mathrm{fin}}$ in `M`: every family of nonempty finite sets has choice. -/
def SatisfiesACFin (M : ZFClass.{u}) : Prop :=
  ∀ x ∈ M, (∅ : ZFSet.{u}) ∉ x → (∀ a ∈ x, Finite ↥a) → HasChoiceFunc M x
theorem satisfiesACFin_def (M) : SatisfiesACFin M =
    (∀ x ∈ M, (∅ : ZFSet.{u}) ∉ x → (∀ a ∈ x, Finite ↥a) → HasChoiceFunc M x) := by rfl
@[grind =] theorem satisfiesACFin_iff : SatisfiesACFin M ↔
    ∀ x ∈ M, (∅ : ZFSet.{u}) ∉ x → (∀ a ∈ x, Finite ↥a) → HasChoiceFunc M x := by rfl

/-- $\mathsf{AC}_{\mathrm{fin}}^\omega$ in `M`: countable families of nonempty finite sets. -/
def SatisfiesCountableACFin (M : ZFClass.{u}) : Prop :=
  ∀ x ∈ M, Equipotent M ZFSet.omega x → (∅ : ZFSet.{u}) ∉ x →
    (∀ a ∈ x, Finite ↥a) → HasChoiceFunc M x
theorem satisfiesCountableACFin_def (M) : SatisfiesCountableACFin M =
    (∀ x ∈ M, Equipotent M ZFSet.omega x → (∅ : ZFSet.{u}) ∉ x →
      (∀ a ∈ x, Finite ↥a) → HasChoiceFunc M x) := by rfl
@[grind =] theorem satisfiesCountableACFin_iff : SatisfiesCountableACFin M ↔
    ∀ x ∈ M, Equipotent M ZFSet.omega x → (∅ : ZFSet.{u}) ∉ x →
      (∀ a ∈ x, Finite ↥a) → HasChoiceFunc M x := by rfl

/-- $\mathsf{PAC}_{\mathrm{fin}}^\omega$ in `M`: partial choice on countable finite families. -/
def SatisfiesPartialCountableACFin (M : ZFClass.{u}) : Prop :=
  ∀ x ∈ M, Equipotent M ZFSet.omega x → (∅ : ZFSet.{u}) ∉ x →
    (∀ a ∈ x, Finite ↥a) → HasPartialChoiceFunc M x
theorem satisfiesPartialCountableACFin_def (M) : SatisfiesPartialCountableACFin M =
    (∀ x ∈ M, Equipotent M ZFSet.omega x → (∅ : ZFSet.{u}) ∉ x →
      (∀ a ∈ x, Finite ↥a) → HasPartialChoiceFunc M x) := by rfl
@[grind =] theorem satisfiesPartialCountableACFin_iff :
    SatisfiesPartialCountableACFin M ↔ ∀ x ∈ M, Equipotent M ZFSet.omega x →
      (∅ : ZFSet.{u}) ∉ x → (∀ a ∈ x, Finite ↥a) → HasPartialChoiceFunc M x := by rfl

/-- $\mathsf{AC}_{k \times \mathrm{fin}}^\omega$ in `M` for `k : ℕ`. -/
def SatisfiesCountableACKMulFin (M : ZFClass.{u}) (k : ℕ) : Prop :=
  ∀ x ∈ M, Equipotent M ZFSet.omega x → (∅ : ZFSet.{u}) ∉ x →
    (∀ a ∈ x, Finite ↥a ∧ k ∣ Nat.card ↥a) → HasChoiceFunc M x
theorem satisfiesCountableACKMulFin_def (M) (k) : SatisfiesCountableACKMulFin M k =
    (∀ x ∈ M, Equipotent M ZFSet.omega x → (∅ : ZFSet.{u}) ∉ x →
      (∀ a ∈ x, Finite ↥a ∧ k ∣ Nat.card ↥a) → HasChoiceFunc M x) := by rfl
@[grind =] theorem satisfiesCountableACKMulFin_iff :
    SatisfiesCountableACKMulFin M k ↔ ∀ x ∈ M, Equipotent M ZFSet.omega x →
      (∅ : ZFSet.{u}) ∉ x → (∀ a ∈ x, Finite ↥a ∧ k ∣ Nat.card ↥a) → HasChoiceFunc M x := by rfl

/-- $\mathsf{PAC}_{k \times \mathrm{fin}}^\omega$ in `M` for `k : ℕ`. -/
def SatisfiesPartialCountableACKMulFin (M : ZFClass.{u}) (k : ℕ) : Prop :=
  ∀ x ∈ M, Equipotent M ZFSet.omega x → (∅ : ZFSet.{u}) ∉ x →
    (∀ a ∈ x, Finite ↥a ∧ k ∣ Nat.card ↥a) → HasPartialChoiceFunc M x
theorem satisfiesPartialCountableACKMulFin_def (M) (k) : SatisfiesPartialCountableACKMulFin M k =
    (∀ x ∈ M, Equipotent M ZFSet.omega x → (∅ : ZFSet.{u}) ∉ x →
      (∀ a ∈ x, Finite ↥a ∧ k ∣ Nat.card ↥a) → HasPartialChoiceFunc M x) := by rfl
@[grind =] theorem satisfiesPartialCountableACKMulFin_iff :
    SatisfiesPartialCountableACKMulFin M k ↔ ∀ x ∈ M, Equipotent M ZFSet.omega x →
      (∅ : ZFSet.{u}) ∉ x → (∀ a ∈ x, Finite ↥a ∧ k ∣ Nat.card ↥a) →
      HasPartialChoiceFunc M x := by rfl

/-- First-order `Language.graph`-structure equivalence induced by `j : G₁ ≃g G₂`. -/
def graphIsoToLanguageEquiv {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (j : G₁ ≃g G₂) :
    @FirstOrder.Language.Equiv FirstOrder.Language.graph V₁ V₂ G₁.structure G₂.structure :=
  @FirstOrder.Language.Equiv.mk FirstOrder.Language.graph V₁ V₂ G₁.structure G₂.structure
    j.toEquiv (fun f _ ↦ isEmptyElim f) (fun {_} r _ ↦ by cases r; exact j.map_adj_iff)
theorem graphIsoToLanguageEquiv_def {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (j : G₁ ≃g G₂) : graphIsoToLanguageEquiv j =
      @FirstOrder.Language.Equiv.mk FirstOrder.Language.graph V₁ V₂ G₁.structure G₂.structure
        j.toEquiv (fun f _ ↦ isEmptyElim f) (fun {_} r _ ↦ by cases r; exact j.map_adj_iff) := by
  rfl
@[simp, grind =] theorem graphIsoToLanguageEquiv_toEquiv {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (j : G₁ ≃g G₂) :
    @FirstOrder.Language.Equiv.toEquiv FirstOrder.Language.graph V₁ V₂ G₁.structure G₂.structure
      (graphIsoToLanguageEquiv j) = j.toEquiv := by rfl

theorem realize_graph_formula_iff_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (j : G₁ ≃g G₂) {r : ℕ}
    (φ : FirstOrder.Language.graph.Formula (Fin r)) (a : Fin r → V₁) :
    @FirstOrder.Language.Formula.Realize FirstOrder.Language.graph V₁ G₁.structure (Fin r) φ a ↔
      @FirstOrder.Language.Formula.Realize FirstOrder.Language.graph V₂ G₂.structure (Fin r) φ
        (j ∘ a) := by
  let _ := G₁.structure; let _ := G₂.structure
  exact (FirstOrder.Language.StrongHomClass.realize_formula (graphIsoToLanguageEquiv j) φ).symm

attribute [nolint defsWithUnderscore]
  IsMinimalDominatingSet IsEdgeCover HasNoIsolatedVertices HasIsolatedEdge
  CardLE Equipotent CardLT leastEquipotentRank scottCard IsZFCardinal CardinalLE
  IsZFGraph zfSimpleGraph toVertexSubset toEdgeSym2Set zfEdgeEquiv
  IsZFLocallyFinite zfDegree zfMinDegree IsZFConnected
  IsZFInfinite IsZFComplete IsZFBipartite
  IsZFDominatingSet IsZFMinimalDominatingSet HasMinimalDominatingSet
  IsZFIndepSet IsZFDependentSet IsZFMaximalIndepSet
  IsZFVertexCover IsZFMinimalVertexCover HasMinimalVertexCover
  IsZFMatching IsZFMaximalMatching HasMaximalMatching
  IsZFEdgeCover IsZFMinimalEdgeCover HasMinimalEdgeCover
  zfFuncToMap mapToZFFunc
  IsZFProperVertexColoring IsZFProperVertexColorable IsCardProperVertexColorable
  IsChromaticNumber HasChromaticNumber
  IsZFProperEdgeColoring IsZFProperEdgeColorable IsCardProperEdgeColorable
  IsChromaticIndex HasChromaticIndex
  IsZFIrreducibleColoring HasIrreducibleProperColoring
  IsZFAutomorphism zfAutOrbit
  IsZFDistinguishingVertexColoring IsZFDistinguishingVertexColorable
  IsCardDistinguishingVertexColorable IsDistinguishingNumber HasDistinguishingNumber
  IsZFDistinguishingEdgeColoring IsZFDistinguishingEdgeColorable
  IsCardDistinguishingEdgeColorable IsDistinguishingIndex HasDistinguishingIndex
  HasZFRay IsZFRayless SatisfiesKonigRayChoice
  IsZFWellOrderable IsZFDedekindFinite HasChoiceFunc HasPartialChoiceFunc
  SatisfiesAC2 SatisfiesACFin SatisfiesCountableACFin SatisfiesPartialCountableACFin
  SatisfiesCountableACKMulFin SatisfiesPartialCountableACKMulFin
  graphIsoToLanguageEquiv

end Papers.arxiv_2309_06116
