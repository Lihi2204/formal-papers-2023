module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Christiana, Huizheng Guo, Jozef H.
   Przytycki, "Using Fibonacci Numbers and Chebyshev Polynomials to Express Fox Coloring Groups
   and Alexander-Burau-Fox Modules of Diagrams of Wheel Graphs", arXiv:2310.19979v2,
   https://arxiv.org/abs/2310.19979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Simple
public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
public import PaperLib.KnotTheory.Alternating.TaitGraphSpanningTreeDet.CheckerboardTaitGraph
public import Papers.arxiv_2310_19979.WheelBraidCrossings
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Graph.Simple

/-!
# General Tait Diagrams of Plane Graphs and Wheel Tait Graph Correspondence

Formalizes Definition 1.1 of `ArXiv-Cheb-Fib.tex` (`arXiv:2310.19979v2`) in full generality:
for any finite ribbon graph (combinatorial map) `M : PaperLib.RibbonGraph` (in particular, any
planar map `M.IsPlanar`), we construct its Tait alternating link diagram `taitDiagram M` by
replacing each edge of `M` with a crossing and connecting half-edges along the cyclic vertex
rotations (`M.rot`). We prove that `taitDiagram M` is alternating, identify its black and white
checkerboard faces with `M.Vertex` and `M.Face`, and construct a multigraph isomorphism between
its black checkerboard Tait multigraph `blackTaitMultigraph` and the underlying multigraph of `M`.

We then specialize to the wheel braid closure `wheelDiagram n = (wheelBraidWord n).closure`,
proving that `(wheelDiagram n).toPDCode` is alternating and planar for all `n : ℕ`, and for
`3 ≤ n` that the underlying simple graph of its black checkerboard Tait multigraph is
graph-isomorphic (`≃g`) to `SimpleGraph.wheelGraph n`.

## Main definitions

- `Papers.arxiv_2310_19979.ribbonGraphEdgeMultigraph`: the multigraph on `M.Vertex` with edges
  `M.Edge` associated to a finite ribbon graph `M : PaperLib.RibbonGraph`.
- `Papers.arxiv_2310_19979.taitDiagram`: the general Tait alternating PD-code `D(M)` associated
  to any finite ribbon graph `M : PaperLib.RibbonGraph` (Definition 1.1).
- `Papers.arxiv_2310_19979.taitDiagramFaceEquiv`,
  `Papers.arxiv_2310_19979.taitDiagramBlackFaceEquiv`,
  `Papers.arxiv_2310_19979.taitDiagramWhiteFaceEquiv`: identifications of the faces and
  checkerboard faces of `taitDiagram M` with `M.Vertex` and `M.Face`.
- `Papers.arxiv_2310_19979.taitDiagramBlackMultigraphIso`: multigraph isomorphism between
  `blackTaitMultigraph (taitDiagram M) _` and `ribbonGraphEdgeMultigraph M`.
- `Papers.arxiv_2310_19979.blackTaitSimpleGraphWheelDiagramIso`: for `3 ≤ n`, simple graph
  isomorphism `(blackTaitMultigraph (wheelDiagram n).toPDCode _).toSimpleGraph ≃g
  SimpleGraph.wheelGraph n`.
-/

public section

namespace Papers.arxiv_2310_19979

open KnotTheory.AlternatingKauffmanAlex PaperLib TauCeti TauCeti.BraidGroup TauCeti.PDCode
open scoped Graph

/-! ### 1. General Tait Diagrams of Finite Ribbon Graphs (Definition 1.1) -/

section GeneralTaitDiagram

universe u

/-- The unordered vertex endpoints of an edge of a finite ribbon graph `M`. -/
noncomputable def ribbonGraphEdgeEnds (M : RibbonGraph.{u}) (e : M.Edge) : Sym2 M.Vertex :=
  Quotient.lift (fun d : M.D ↦ s(M.vertexOf d, M.vertexOf (M.edgeRev d)))
    (fun _ _ h ↦ by
      rcases M.edgeOf_eq_edgeOf_iff.mp (Quotient.sound h) with rfl | rfl
      · rfl
      · rw [M.edgeRev_apply_apply]; exact Sym2.eq_swap) e

theorem ribbonGraphEdgeEnds_edgeOf (M : RibbonGraph.{u}) (d : M.D) :
    ribbonGraphEdgeEnds M (M.edgeOf d) = s(M.vertexOf d, M.vertexOf (M.edgeRev d)) := by rfl

/-- The underlying multigraph of a finite ribbon graph `M` on `M.Vertex` with edge type
`M.Edge`. -/
noncomputable def ribbonGraphEdgeMultigraph (M : RibbonGraph.{u}) : Graph M.Vertex M.Edge :=
  mkGraphOfSym2 (ribbonGraphEdgeEnds M)

private noncomputable def taitSlotMap (M : RibbonGraph.{u}) (e : M.Edge) :
    Fin 4 → M.D × Bool
  | 0 => (M.edgeRev e.out, false)
  | 1 => (e.out, true)
  | 2 => (e.out, false)
  | 3 => (M.edgeRev e.out, true)

private noncomputable def taitSlotInv (M : RibbonGraph.{u}) (x : M.D × Bool) :
    M.Edge × Fin 4 :=
  let e := M.edgeOf x.1
  if x.1 = e.out then (e, if x.2 then 1 else 2) else (e, if x.2 then 3 else 0)

private noncomputable def taitEdgeSlotEquiv (M : RibbonGraph.{u}) :
    M.Edge × Fin 4 ≃ M.D × Bool where
  toFun p := taitSlotMap M p.1 p.2
  invFun := taitSlotInv M
  left_inv := by
    rintro ⟨e, s⟩
    have hout : M.edgeOf e.out = e := e.out_eq
    have hne : M.edgeRev e.out ≠ e.out := M.edgeRev_ne e.out
    fin_cases s <;> simp [taitSlotMap, taitSlotInv, hout, hne]
  right_inv := by
    rintro ⟨d, b⟩
    let e := M.edgeOf d
    have he : M.edgeOf e.out = e := e.out_eq
    have he_rev : M.edgeOf (M.edgeRev e.out) = e := by
      have : M.edgeOf (M.edgeRev e.out) = M.edgeOf e.out :=
        M.edgeOf_eq_edgeOf_iff.mpr (Or.inr rfl)
      exact this.trans he
    have h := M.edgeOf_eq_edgeOf_iff.mp e.out_eq
    rcases h with h1 | h1
    · have hd : d = e.out := h1.symm
      rw [hd]
      cases b <;> simp [taitSlotInv, taitSlotMap, he]
    · have hne : M.edgeRev e.out ≠ e.out := M.edgeRev_ne _
      have hd : d = M.edgeRev e.out := by
        have h1' := congrArg M.edgeRev h1
        rw [M.edgeRev_apply_apply] at h1'
        exact h1'.symm
      rw [hd]
      cases b <;> simp [taitSlotInv, taitSlotMap, he_rev, hne]

/-- Canonical bijection between the `4 * M.edgeCount` half-edge positions of `taitDiagram M`
and the signed darts `M.D × Bool` of the ribbon graph `M`. -/
noncomputable def taitHalfEdgeEquiv (M : RibbonGraph.{u}) :
    Fin (4 * M.edgeCount) ≃ M.D × Bool :=
  ((crossingSlotEquiv M.edgeCount).symm.trans
    (Equiv.prodCongr (Fintype.equivFin M.Edge).symm (Equiv.refl (Fin 4)))).trans
    (taitEdgeSlotEquiv M)

private lemma taitHalfEdgeEquiv_crossingSlotEquiv (M : RibbonGraph.{u})
    (i : Fin M.edgeCount) (s : Fin 4) :
    taitHalfEdgeEquiv M (crossingSlotEquiv M.edgeCount (i, s)) =
      taitSlotMap M ((Fintype.equivFin M.Edge).symm i) s := by
  simp [taitHalfEdgeEquiv, taitEdgeSlotEquiv]
  rfl

private lemma taitDartPair_involutive (M : RibbonGraph.{u}) :
    Function.Involutive (fun x : M.D × Bool ↦
      if x.2 then (M.rot⁻¹ x.1, false) else (M.rot x.1, true)) := by
  rintro ⟨d, b⟩
  cases b <;> simp

private lemma taitDartPair_ne (M : RibbonGraph.{u}) :
    ∀ x : M.D × Bool,
      (if x.2 then (M.rot⁻¹ x.1, false) else (M.rot x.1, true)) ≠ x := by
  rintro ⟨d, b⟩
  cases b <;> simp

/-- The fixed-point-free arc matching on signed darts `M.D × Bool` connecting consecutive
darts around each vertex according to `M.rot`. -/
def taitDartMatching (M : RibbonGraph.{u}) : PerfectMatching (M.D × Bool) :=
  PerfectMatching.ofInvolutive (taitDartPair_involutive M) (taitDartPair_ne M)

@[simp]
lemma taitDartMatching_apply (M : RibbonGraph.{u}) (d : M.D) (b : Bool) :
    (taitDartMatching M).val (d, b) =
      if b then (M.rot⁻¹ d, false) else (M.rot d, true) := by
  cases b <;> simp [taitDartMatching]

/-- The **Tait alternating link diagram** `D(G)` associated to a finite ribbon graph
`M : PaperLib.RibbonGraph` (Definition 1.1 of `ArXiv-Cheb-Fib.tex`). Each edge of `M` gives one
crossing and the loose half-edge endpoints are joined cyclically around each vertex of `M`. -/
noncomputable def taitDiagram (M : RibbonGraph.{u}) : PDCode M.edgeCount where
  halfEdge := 1
  edgePair := PerfectMatching.congr (taitHalfEdgeEquiv M).symm (taitDartMatching M)
  crossinglessComponentCount := 0
  overPair _ := true

theorem taitDiagram_crossing (M : RibbonGraph.{u}) (i : Fin M.edgeCount) (s : Fin 4) :
    (taitDiagram M).crossing i s = crossingSlotEquiv M.edgeCount (i, s) := by
  simp [taitDiagram, PDCode.crossing_apply]

@[simp]
theorem taitDiagram_isOver (M : RibbonGraph.{u}) (i : Fin M.edgeCount) (s : Fin 4) :
    (taitDiagram M).isOver i s = decide (s = 1 ∨ s = 3) := by
  simp [PDCode.isOver_def, taitDiagram]

private lemma halfEdgeIsOver_taitDiagram (M : RibbonGraph.{u})
    (h : Fin (4 * M.edgeCount)) :
    (taitDiagram M).halfEdgeIsOver h = (taitHalfEdgeEquiv M h).2 := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv M.edgeCount).surjective h
  have h1 : (taitDiagram M).halfEdgeIsOver ((taitDiagram M).crossing i s) =
      (taitDiagram M).isOver i s := halfEdgeIsOver_crossing _ _ _
  rw [taitDiagram_crossing] at h1
  rw [h1, taitDiagram_isOver, taitHalfEdgeEquiv_crossingSlotEquiv]
  fin_cases s <;> rfl

/-- For every finite ribbon graph `M`, the Tait diagram `taitDiagram M` is alternating. -/
theorem isAlternating_taitDiagram (M : RibbonGraph.{u}) :
    (taitDiagram M).IsAlternating := by
  rw [isAlternating_iff]
  intro h
  rw [halfEdgeIsOver_taitDiagram, halfEdgeIsOver_taitDiagram]
  have hep : (taitDiagram M).edgePair =
      PerfectMatching.congr (taitHalfEdgeEquiv M).symm (taitDartMatching M) := rfl
  rw [hep, PerfectMatching.congr_val_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rcases hq : taitHalfEdgeEquiv M h with ⟨d, b⟩
  cases b <;> simp

private lemma taitHalfEdgeEquiv_crossingRotation (M : RibbonGraph.{u}) (x : M.D × Bool) :
    taitHalfEdgeEquiv M
      ((taitDiagram M).crossingRotation ((taitHalfEdgeEquiv M).symm x)) =
      if x.2 then (x.1, false) else (M.edgeRev x.1, true) := by
  obtain ⟨⟨i, s⟩, hs⟩ := (crossingSlotEquiv M.edgeCount).surjective
    ((taitHalfEdgeEquiv M).symm x)
  have hx : x = taitHalfEdgeEquiv M (crossingSlotEquiv M.edgeCount (i, s)) := by
    rw [hs, (taitHalfEdgeEquiv M).apply_symm_apply]
  have hrot : (taitDiagram M).crossingRotation (crossingSlotEquiv M.edgeCount (i, s)) =
      crossingSlotEquiv M.edgeCount (i, finRotate 4 s) := by
    have hfr : finRotate 4 s = s + 1 := by fin_cases s <;> rfl
    have hhe : (taitDiagram M).halfEdge = 1 := rfl
    have h1 := (taitDiagram M).crossingRotation_crossing i s
    rw [hhe, Equiv.Perm.coe_one, id_eq, ← hfr] at h1
    simpa only [taitDiagram_crossing] using h1
  rw [hx, (taitHalfEdgeEquiv M).symm_apply_apply, hrot,
    taitHalfEdgeEquiv_crossingSlotEquiv, taitHalfEdgeEquiv_crossingSlotEquiv]
  have hslot : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
  rcases hslot with rfl | rfl | rfl | rfl
  · simp [taitSlotMap, show finRotate 4 0 = 1 from rfl, M.edgeRev_apply_apply]
  · simp [taitSlotMap, show finRotate 4 1 = 2 from rfl]
  · simp [taitSlotMap, show finRotate 4 2 = 3 from rfl]
  · simp [taitSlotMap, show finRotate 4 3 = 0 from rfl]

private lemma taitHalfEdgeEquiv_facePerm (M : RibbonGraph.{u}) (x : M.D × Bool) :
    taitHalfEdgeEquiv M ((taitDiagram M).facePerm ((taitHalfEdgeEquiv M).symm x)) =
      if x.2 then (M.rot x.1, true) else (M.facePerm x.1, false) := by
  rw [PDCode.facePerm_apply]
  have hep : (taitDiagram M).edgePair =
      PerfectMatching.congr (taitHalfEdgeEquiv M).symm (taitDartMatching M) := rfl
  rw [hep, PerfectMatching.congr_val_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    taitHalfEdgeEquiv_crossingRotation]
  rcases x with ⟨d, b⟩
  cases b <;> simp [M.facePerm_eq_rot_inv_mul_edgeRev]

private lemma facePerm_taitDiagram_sameCycle_iff (M : RibbonGraph.{u})
    (h₁ h₂ : Fin (4 * M.edgeCount)) :
    (taitDiagram M).facePerm.SameCycle h₁ h₂ ↔
      (taitHalfEdgeEquiv M h₁).2 = (taitHalfEdgeEquiv M h₂).2 ∧
        if (taitHalfEdgeEquiv M h₁).2 then
          M.rot.SameCycle (taitHalfEdgeEquiv M h₁).1 (taitHalfEdgeEquiv M h₂).1
        else
          M.facePerm.SameCycle (taitHalfEdgeEquiv M h₁).1 (taitHalfEdgeEquiv M h₂).1 := by
  let τ : Equiv.Perm (M.D × Bool) := (taitHalfEdgeEquiv M).permCongr (taitDiagram M).facePerm
  have hτ : ∀ x : M.D × Bool,
      τ x = if x.2 then (M.rot x.1, true) else (M.facePerm x.1, false) :=
    fun x ↦ taitHalfEdgeEquiv_facePerm M x
  have hnat : ∀ (m : ℕ) (d : M.D) (b : Bool),
      (τ ^ m) (d, b) = if b then ((M.rot ^ m) d, true) else ((M.facePerm ^ m) d, false) := by
    intro m
    induction m with
    | zero => intro d b; cases b <;> simp
    | succ m ih =>
      intro d b
      rw [pow_succ', Equiv.Perm.mul_apply, ih d b]
      cases b <;> simp [hτ, pow_succ', Equiv.Perm.mul_apply]
  have hpow : ∀ (k : ℤ) (d : M.D) (b : Bool),
      (τ ^ k) (d, b) = if b then ((M.rot ^ k) d, true) else ((M.facePerm ^ k) d, false) := by
    intro k d b
    rcases k with m | m
    · exact hnat m d b
    · rw [zpow_negSucc]
      apply (τ ^ (m + 1)).injective
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, hnat]
        rw [zpow_negSucc]
        rw [← Equiv.Perm.mul_apply]
        simp [show (M.facePerm ^ (m + 1)) * (M.facePerm ^ (m + 1))⁻¹ = 1 from mul_inv_cancel _]
      · simp only [↓reduceIte, hnat]
        rw [zpow_negSucc]
        have hmul : (M.rot ^ (m + 1)) * (M.rot ^ (m + 1))⁻¹ = 1 := mul_inv_cancel _
        rw [← Equiv.Perm.mul_apply]
        simp [hmul]
  rw [← Equiv.Perm.sameCycle_permCongr (taitDiagram M).facePerm (taitHalfEdgeEquiv M)]
  change τ.SameCycle (taitHalfEdgeEquiv M h₁) (taitHalfEdgeEquiv M h₂) ↔ _
  rcases hx₁ : taitHalfEdgeEquiv M h₁ with ⟨d₁, b₁⟩
  rcases hx₂ : taitHalfEdgeEquiv M h₂ with ⟨d₂, b₂⟩
  simp only [Equiv.Perm.SameCycle]
  constructor
  · rintro ⟨k, hk⟩
    rw [hpow] at hk
    cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true] at hk
      exact ⟨rfl, k, hk⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_false] at hk
    · simp only [↓reduceIte, Prod.mk.injEq] at hk
      cases hk.2
    · simp only [↓reduceIte, Prod.mk.injEq, and_true] at hk
      exact ⟨rfl, k, hk⟩
  · intro ⟨hb, hcy⟩
    cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcy
      obtain ⟨k, hk⟩ := hcy
      exact ⟨k, by rw [hpow]; simp [hk]⟩
    · simp at hb
    · simp at hb
    · simp only [↓reduceIte] at hcy
      obtain ⟨k, hk⟩ := hcy
      exact ⟨k, by rw [hpow]; simp [hk]⟩

/-- The faces of `taitDiagram M` biject canonically with `M.Vertex ⊕ M.Face`. -/
noncomputable def taitDiagramFaceEquiv (M : RibbonGraph.{u}) :
    (taitDiagram M).Face ≃ M.Vertex ⊕ M.Face where
  toFun := (taitDiagram M).faceLift
    (fun h ↦ let x := taitHalfEdgeEquiv M h
      if x.2 then Sum.inl (M.vertexOf x.1) else Sum.inr (M.faceOf x.1))
    (fun h₁ h₂ hcy ↦ by
      rcases (facePerm_taitDiagram_sameCycle_iff M h₁ h₂).mp hcy with ⟨hb, hcy'⟩
      dsimp only
      rw [← hb]
      cases h1 : (taitHalfEdgeEquiv M h₁).2
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at hcy' ⊢
        exact M.faceOf_eq_faceOf_iff.mpr hcy'
      · simp only [h1, ↓reduceIte, Sum.inl.injEq] at hcy' ⊢
        exact M.vertexOf_eq_vertexOf_iff.mpr hcy')
  invFun
    | .inl v => Quotient.lift (fun d ↦ (taitDiagram M).face ((taitHalfEdgeEquiv M).symm (d, true)))
        (fun d₁ d₂ h ↦ by
          rw [PDCode.face_eq_face_iff, facePerm_taitDiagram_sameCycle_iff]
          simp [M.vertexOf_eq_vertexOf_iff.mp (Quotient.sound h)]) v
    | .inr f => Quotient.lift (fun d ↦ (taitDiagram M).face ((taitHalfEdgeEquiv M).symm (d, false)))
        (fun d₁ d₂ h ↦ by
          rw [PDCode.face_eq_face_iff, facePerm_taitDiagram_sameCycle_iff]
          simp [M.faceOf_eq_faceOf_iff.mp (Quotient.sound h)]) f
  left_inv c := by
    obtain ⟨h, rfl⟩ := (taitDiagram M).face_surjective c
    rw [faceLift_face]
    rcases hx : taitHalfEdgeEquiv M h with ⟨d, b⟩
    have hh : (taitHalfEdgeEquiv M).symm (d, b) = h :=
      (taitHalfEdgeEquiv M).symm_apply_eq.mpr hx.symm
    cases b <;> simp [RibbonGraph.faceOf_def, RibbonGraph.vertexOf_def, hh]
  right_inv
    | .inl v => by
      obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
      change (taitDiagram M).faceLift _ _
        ((taitDiagram M).face ((taitHalfEdgeEquiv M).symm (d, true))) = Sum.inl (M.vertexOf d)
      rw [faceLift_face]
      simp
    | .inr f => by
      obtain ⟨d, rfl⟩ := M.faceOf_surjective f
      change (taitDiagram M).faceLift _ _
        ((taitDiagram M).face ((taitHalfEdgeEquiv M).symm (d, false))) = Sum.inr (M.faceOf d)
      rw [faceLift_face]
      simp

@[simp]
theorem taitDiagramFaceEquiv_face (M : RibbonGraph.{u}) (h : Fin (4 * M.edgeCount)) :
    taitDiagramFaceEquiv M ((taitDiagram M).face h) =
      if (taitHalfEdgeEquiv M h).2 then Sum.inl (M.vertexOf (taitHalfEdgeEquiv M h).1)
      else Sum.inr (M.faceOf (taitHalfEdgeEquiv M h).1) :=
  faceLift_face _ _ _ h

@[simp]
theorem taitDiagramFaceEquiv_symm_inl (M : RibbonGraph.{u}) (d : M.D) :
    (taitDiagramFaceEquiv M).symm (Sum.inl (M.vertexOf d)) =
      (taitDiagram M).face ((taitHalfEdgeEquiv M).symm (d, true)) := by rfl

@[simp]
theorem taitDiagramFaceEquiv_symm_inr (M : RibbonGraph.{u}) (d : M.D) :
    (taitDiagramFaceEquiv M).symm (Sum.inr (M.faceOf d)) =
      (taitDiagram M).face ((taitHalfEdgeEquiv M).symm (d, false)) := by rfl

private lemma faceIsOver_taitDiagram_iff (M : RibbonGraph.{u}) (c : (taitDiagram M).Face) :
    faceIsOver (taitDiagram M) (isAlternating_taitDiagram M) c = true ↔
      (taitDiagramFaceEquiv M c).isLeft := by
  obtain ⟨h, rfl⟩ := (taitDiagram M).face_surjective c
  rw [faceIsOver_face, halfEdgeIsOver_taitDiagram, taitDiagramFaceEquiv_face]
  cases (taitHalfEdgeEquiv M h).2 <;> simp

private def sumInlVal {α β : Type*} : ∀ x : α ⊕ β, x.isLeft = true → α
  | .inl a, _ => a
  | .inr _, h => False.elim (by cases h)

private def sumInrVal {α β : Type*} : ∀ x : α ⊕ β, x.isLeft = false → β
  | .inr b, _ => b
  | .inl _, h => False.elim (by cases h)

private lemma sum_inl_sumInlVal {α β : Type*} (x : α ⊕ β) (hx : x.isLeft = true) :
    Sum.inl (sumInlVal x hx) = x := by
  cases x with
  | inl a => rfl
  | inr b => cases hx

private lemma sum_inr_sumInrVal {α β : Type*} (x : α ⊕ β) (hx : x.isLeft = false) :
    Sum.inr (sumInrVal x hx) = x := by
  cases x with
  | inl a => cases hx
  | inr b => rfl

private lemma sumInlVal_eq_of_eq_inl {α β : Type*} {x : α ⊕ β} {v : α}
    (hx : x.isLeft = true) (h : x = Sum.inl v) : sumInlVal x hx = v := by
  subst h; rfl

private lemma sumInrVal_eq_of_eq_inr {α β : Type*} {x : α ⊕ β} {f : β}
    (hx : x.isLeft = false) (h : x = Sum.inr f) : sumInrVal x hx = f := by
  subst h; rfl

/-- The black checkerboard faces of `taitDiagram M` biject canonically with the vertices
`M.Vertex` of the ribbon graph `M`. -/
noncomputable def taitDiagramBlackFaceEquiv (M : RibbonGraph.{u}) :
    BlackFace (taitDiagram M) (isAlternating_taitDiagram M) ≃ M.Vertex where
  toFun u := sumInlVal (taitDiagramFaceEquiv M u.1) ((faceIsOver_taitDiagram_iff M u.1).mp u.2)
  invFun v := ⟨(taitDiagramFaceEquiv M).symm (Sum.inl v), by
    rw [faceIsOver_taitDiagram_iff, (taitDiagramFaceEquiv M).apply_symm_apply]
    rfl⟩
  left_inv u := by
    ext
    dsimp only
    rw [sum_inl_sumInlVal, (taitDiagramFaceEquiv M).symm_apply_apply]
  right_inv v := by
    dsimp only
    exact sumInlVal_eq_of_eq_inl _ ((taitDiagramFaceEquiv M).apply_symm_apply (Sum.inl v))

@[simp]
theorem taitDiagramBlackFaceEquiv_face (M : RibbonGraph.{u}) (d : M.D)
    (hb : faceIsOver (taitDiagram M) (isAlternating_taitDiagram M)
      ((taitDiagram M).face ((taitHalfEdgeEquiv M).symm (d, true))) = true) :
    taitDiagramBlackFaceEquiv M ⟨_, hb⟩ = M.vertexOf d := by
  change sumInlVal (taitDiagramFaceEquiv M
      ((taitDiagram M).face ((taitHalfEdgeEquiv M).symm (d, true)))) _ = M.vertexOf d
  exact sumInlVal_eq_of_eq_inl _ (by rw [taitDiagramFaceEquiv_face]; simp)

/-- The white checkerboard faces of `taitDiagram M` biject canonically with the faces
`M.Face` of the ribbon graph `M`. -/
noncomputable def taitDiagramWhiteFaceEquiv (M : RibbonGraph.{u}) :
    WhiteFace (taitDiagram M) (isAlternating_taitDiagram M) ≃ M.Face where
  toFun u := sumInrVal (taitDiagramFaceEquiv M u.1) (by
    have hu := faceIsOver_taitDiagram_iff M u.1
    cases hc : (taitDiagramFaceEquiv M u.1).isLeft
    · rfl
    · rw [u.2] at hu; simp [hc] at hu)
  invFun f := ⟨(taitDiagramFaceEquiv M).symm (Sum.inr f), by
    cases hc : faceIsOver (taitDiagram M) (isAlternating_taitDiagram M)
        ((taitDiagramFaceEquiv M).symm (Sum.inr f))
    · rfl
    · have hl := (faceIsOver_taitDiagram_iff M _).mp hc
      simp at hl⟩
  left_inv u := by
    ext
    dsimp only
    rw [sum_inr_sumInrVal, (taitDiagramFaceEquiv M).symm_apply_apply]
  right_inv f := by
    dsimp only
    exact sumInrVal_eq_of_eq_inr _ ((taitDiagramFaceEquiv M).apply_symm_apply (Sum.inr f))

/-- The black checkerboard Tait multigraph of `taitDiagram M` is isomorphic as a multigraph to
the underlying multigraph `ribbonGraphEdgeMultigraph M` of `M`. -/
noncomputable def taitDiagramBlackMultigraphIso (M : RibbonGraph.{u}) :
    Graph.Iso (blackTaitMultigraph (taitDiagram M) (isAlternating_taitDiagram M))
      (ribbonGraphEdgeMultigraph M) where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨taitDiagramBlackFaceEquiv M x.1, by simp [ribbonGraphEdgeMultigraph]⟩
      invFun := fun y ↦ ⟨(taitDiagramBlackFaceEquiv M).symm y.1, by simp⟩
      left_inv := fun x ↦ Subtype.ext ((taitDiagramBlackFaceEquiv M).symm_apply_apply _)
      right_inv := fun y ↦ Subtype.ext ((taitDiagramBlackFaceEquiv M).apply_symm_apply _) }
  edgeEquiv :=
    { toFun := fun e ↦ ⟨(Fintype.equivFin M.Edge).symm e.1, by simp [ribbonGraphEdgeMultigraph]⟩
      invFun := fun f ↦
        ⟨Fintype.equivFin M.Edge f.1, (blackTaitMultigraph_edgeSet _ _).symm ▸ Set.mem_univ _⟩
      left_inv := fun e ↦ Subtype.ext ((Fintype.equivFin M.Edge).apply_symm_apply _)
      right_inv := fun f ↦ Subtype.ext ((Fintype.equivFin M.Edge).symm_apply_apply _) }
  map_isLink_iff := by
    intro e x y
    let i : Fin M.edgeCount := e.1
    let u : BlackFace (taitDiagram M) (isAlternating_taitDiagram M) := x.1
    let v : BlackFace (taitDiagram M) (isAlternating_taitDiagram M) := y.1
    let e' : M.Edge := (Fintype.equivFin M.Edge).symm i
    have he1' : (taitDiagram M).crossing i 1 =
        (taitHalfEdgeEquiv M).symm (e'.out, true) := by
      apply (taitHalfEdgeEquiv M).injective
      rw [(taitHalfEdgeEquiv M).apply_symm_apply, taitDiagram_crossing,
        taitHalfEdgeEquiv_crossingSlotEquiv]
      rfl
    have he3' : (taitDiagram M).crossing i 3 =
        (taitHalfEdgeEquiv M).symm (M.edgeRev e'.out, true) := by
      apply (taitHalfEdgeEquiv M).injective
      rw [(taitHalfEdgeEquiv M).apply_symm_apply, taitDiagram_crossing,
        taitHalfEdgeEquiv_crossingSlotEquiv]
      rfl
    have h1 : (taitDiagram M).face ((taitDiagram M).crossing i 1) =
        (taitDiagram M).face ((taitHalfEdgeEquiv M).symm (e'.out, true)) :=
      congrArg (taitDiagram M).face he1'
    have h3 : (taitDiagram M).face ((taitDiagram M).crossing i 3) =
        (taitDiagram M).face ((taitHalfEdgeEquiv M).symm (M.edgeRev e'.out, true)) :=
      congrArg (taitDiagram M).face he3'
    have hs1 : (taitDiagram M).halfEdgeIsOver ((taitDiagram M).crossing i 1) = true := by
      rw [halfEdgeIsOver_crossing, taitDiagram_isOver]; decide
    have hs3 : (taitDiagram M).halfEdgeIsOver ((taitDiagram M).crossing i 3) = true := by
      rw [halfEdgeIsOver_crossing, taitDiagram_isOver]; decide
    have hfo1 : faceIsOver (taitDiagram M) (isAlternating_taitDiagram M)
        ((taitDiagram M).face ((taitDiagram M).crossing i 1)) = true := by
      rw [faceIsOver_face]; exact hs1
    have hfo3 : faceIsOver (taitDiagram M) (isAlternating_taitDiagram M)
        ((taitDiagram M).face ((taitDiagram M).crossing i 3)) = true := by
      rw [faceIsOver_face]; exact hs3
    have he1 : taitDiagramBlackFaceEquiv M
        ⟨(taitDiagram M).face ((taitDiagram M).crossing i 1), hfo1⟩ = M.vertexOf e'.out := by
      have hb : faceIsOver (taitDiagram M) (isAlternating_taitDiagram M)
          ((taitDiagram M).face ((taitHalfEdgeEquiv M).symm (e'.out, true))) = true := by
        rw [← h1]; exact hfo1
      have hsub : (⟨(taitDiagram M).face ((taitDiagram M).crossing i 1), hfo1⟩ :
          BlackFace (taitDiagram M) (isAlternating_taitDiagram M)) = ⟨_, hb⟩ :=
        Subtype.ext h1
      rw [hsub, taitDiagramBlackFaceEquiv_face]
    have he3 : taitDiagramBlackFaceEquiv M
        ⟨(taitDiagram M).face ((taitDiagram M).crossing i 3), hfo3⟩ =
        M.vertexOf (M.edgeRev e'.out) := by
      have hb : faceIsOver (taitDiagram M) (isAlternating_taitDiagram M)
          ((taitDiagram M).face ((taitHalfEdgeEquiv M).symm (M.edgeRev e'.out, true))) = true := by
        rw [← h3]; exact hfo3
      have hsub : (⟨(taitDiagram M).face ((taitDiagram M).crossing i 3), hfo3⟩ :
          BlackFace (taitDiagram M) (isAlternating_taitDiagram M)) = ⟨_, hb⟩ :=
        Subtype.ext h3
      rw [hsub, taitDiagramBlackFaceEquiv_face]
    have hover : (taitDiagram M).overPair i = true := rfl
    have hmap : Sym2.map (taitDiagramBlackFaceEquiv M)
        (blackCrossingFaces (taitDiagram M) (isAlternating_taitDiagram M) i) =
        ribbonGraphEdgeEnds M e' := by
      rw [blackCrossingFaces_def]
      simp only [hover, ↓reduceIte, Sym2.map_mk]
      have hf1 : ∀ pf, taitDiagramBlackFaceEquiv M
          ⟨(taitDiagram M).face ((taitDiagram M).crossing i 1), pf⟩ = M.vertexOf e'.out :=
        fun pf ↦ he1
      have hf3 : ∀ pf, taitDiagramBlackFaceEquiv M
          ⟨(taitDiagram M).face ((taitDiagram M).crossing i 3), pf⟩ =
          M.vertexOf (M.edgeRev e'.out) :=
        fun pf ↦ he3
      have heout : M.edgeOf e'.out = e' := e'.out_eq
      rw [hf1, hf3, ← ribbonGraphEdgeEnds_edgeOf M e'.out, heout]
    change (ribbonGraphEdgeMultigraph M).IsLink e'
        (taitDiagramBlackFaceEquiv M u) (taitDiagramBlackFaceEquiv M v) ↔
      (blackTaitMultigraph (taitDiagram M) (isAlternating_taitDiagram M)).IsLink i u v
    rw [ribbonGraphEdgeMultigraph, mkGraphOfSym2_isLink_iff, blackTaitMultigraph_isLink_iff, ← hmap,
      ← Sym2.map_mk, (Sym2.map.injective (taitDiagramBlackFaceEquiv M).injective).eq_iff]

/-- The underlying simple graph of the black checkerboard Tait multigraph of `taitDiagram M` is
isomorphic to the underlying simple graph of `ribbonGraphEdgeMultigraph M`. -/
noncomputable def taitDiagramBlackSimpleGraphIso (M : RibbonGraph.{u}) :
    (blackTaitMultigraph (taitDiagram M) (isAlternating_taitDiagram M)).toSimpleGraph ≃g
      (ribbonGraphEdgeMultigraph M).toSimpleGraph :=
  (taitDiagramBlackMultigraphIso M).toSimpleGraphIso

/-- The face count of `taitDiagram M` equals `M.vertexCount + M.faceCount`. -/
theorem faceCount_taitDiagram (M : RibbonGraph.{u}) :
    (taitDiagram M).faceCount = M.vertexCount + M.faceCount := by
  rw [← card_face_eq_faceCount, Fintype.card_congr (taitDiagramFaceEquiv M), Fintype.card_sum,
    M.vertexCount_def, M.faceCount_def]

end GeneralTaitDiagram

/-! ### 2. Alternation, Planarity, and Tait Graph of `wheelDiagram n` -/

section WheelTaitGraph

private def evenCross {n : ℕ} (k : Fin n) : Fin (wheelBraidWord n).length :=
  ⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩

private def oddCross {n : ℕ} (k : Fin n) : Fin (wheelBraidWord n).length :=
  ⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩

private lemma wheelBraidWord_getElem_evenCross {n : ℕ} (k : Fin n) :
    (wheelBraidWord n)[(evenCross k).1] = ((0 : Fin 2), (1 : ℤˣ)) :=
  wheelBraidWord_getElem_even (n := n) (k := k.1) k.2

private lemma wheelBraidWord_getElem_oddCross {n : ℕ} (k : Fin n) :
    (wheelBraidWord n)[(oddCross k).1] = ((1 : Fin 2), (-1 : ℤˣ)) :=
  wheelBraidWord_getElem_odd (n := n) (k := k.1) k.2

private lemma wheelBraidWord_overPair_even {n : ℕ} (k : Fin n) :
    (wheelDiagram n).toPDCode.overPair (evenCross k) = true := by
  change (wheelBraidWord n).closure.overPair _ = true
  rw [BraidWord.overPair_closure]
  change decide ((wheelBraidWord n)[(evenCross k).1].2 = 1) = true
  rw [wheelBraidWord_getElem_evenCross k]
  rfl

private lemma wheelBraidWord_overPair_odd {n : ℕ} (k : Fin n) :
    (wheelDiagram n).toPDCode.overPair (oddCross k) = false := by
  change (wheelBraidWord n).closure.overPair _ = false
  rw [BraidWord.overPair_closure]
  change decide ((wheelBraidWord n)[(oddCross k).1].2 = 1) = false
  rw [wheelBraidWord_getElem_oddCross k]
  decide

private lemma wheelDiagram_isOver_even {n : ℕ} (k : Fin n) (s : Fin 4) :
    (wheelDiagram n).toPDCode.isOver (evenCross k) s = decide (s = 1 ∨ s = 3) := by
  rw [PDCode.isOver_def, wheelBraidWord_overPair_even k]
  fin_cases s <;> rfl

private lemma wheelDiagram_isOver_odd {n : ℕ} (k : Fin n) (s : Fin 4) :
    (wheelDiagram n).toPDCode.isOver (oddCross k) s = decide (s = 0 ∨ s = 2) := by
  rw [PDCode.isOver_def, wheelBraidWord_overPair_odd k]
  fin_cases s <;> rfl

private lemma fin_add_one_val {n : ℕ} [NeZero n] (k : Fin n) :
    (k + 1).1 = if k.1 + 1 = n then 0 else k.1 + 1 := by
  rcases n with _ | _ | m
  · exact k.elim0
  · have hk : k.1 = 0 := by omega
    simp
  · have hk : k.1 < m + 2 := k.isLt
    have h1 : (1 : Fin (m + 2)).1 = 1 := Fin.val_one' _
    rw [Fin.val_add, h1]
    split_ifs with heq
    · rw [heq, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)

private lemma fin_sub_one_val {n : ℕ} [NeZero n] (k : Fin n) :
    (k - 1).1 = if k.1 = 0 then n - 1 else k.1 - 1 := by
  have hk : k.1 < n := k.isLt
  by_cases h0 : k.1 = 0
  · simp only [h0, ↓reduceIte]
    rcases n with _ | _ | m
    · exact k.elim0
    · have : k = 0 := Fin.ext h0; subst this; simp
    · have : k = 0 := Fin.ext h0; subst this; simp
  · simp only [h0, ↓reduceIte]
    rcases n with _ | _ | m
    · exact k.elim0
    · omega
    · rw [Fin.val_sub, Fin.val_one']
      rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1 + 1)]
      have hsub : m + 1 + 1 - 1 + k.1 = (k.1 - 1) + (m + 1 + 1) := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma evenCross_add_one {n : ℕ} [NeZero n] (k : Fin n) :
    evenCross (k + 1) =
      if h : k.1 + 1 = n then ⟨0, by rw [length_wheelBraidWord]; omega⟩
      else ⟨2 * (k.1 + 1), by rw [length_wheelBraidWord]; omega⟩ := by
  ext
  simp only [evenCross, fin_add_one_val]
  split_ifs <;> simp

private lemma evenCross_sub_one {n : ℕ} [NeZero n] (k : Fin n) :
    evenCross (k - 1) =
      if h : k.1 = 0 then ⟨2 * (n - 1), by rw [length_wheelBraidWord]; omega⟩
      else ⟨2 * (k.1 - 1), by rw [length_wheelBraidWord]; omega⟩ := by
  ext
  simp only [evenCross, fin_sub_one_val]
  split_ifs <;> simp

private lemma oddCross_add_one {n : ℕ} [NeZero n] (k : Fin n) :
    oddCross (k + 1) =
      if h : k.1 + 1 = n then ⟨1, by rw [length_wheelBraidWord]; omega⟩
      else ⟨2 * (k.1 + 1) + 1, by rw [length_wheelBraidWord]; omega⟩ := by
  ext
  simp only [oddCross, fin_add_one_val]
  split_ifs <;> simp

private lemma oddCross_sub_one {n : ℕ} [NeZero n] (k : Fin n) :
    oddCross (k - 1) =
      if h : k.1 = 0 then ⟨2 * (n - 1) + 1, by rw [length_wheelBraidWord]; omega⟩
      else ⟨2 * (k.1 - 1) + 1, by rw [length_wheelBraidWord]; omega⟩ := by
  ext
  simp only [oddCross, fin_sub_one_val]
  split_ifs <;> simp

private lemma wheel_edgePair_even_0 {n : ℕ} [NeZero n] (k : Fin n) :
    (wheelDiagram n).toPDCode.edgePair.val
        (crossingSlotEquiv _ (evenCross k, 0)) =
      crossingSlotEquiv _ (oddCross (k - 1), 2) := by
  change (wheelBraidWord n).closure.edgePair.val _ = _
  rw [BraidWord.edgePair_closure_crossingSlotEquiv_zero]
  have hw := wheelBraidWord_getElem_evenCross k
  have hstrand : (wheelBraidWord n)[(evenCross k).1].1 = (0 : Fin 2) := congrArg Prod.fst hw
  have hp : strandSucc (wheelBraidWord n)[(evenCross k).1].1 = 1 := by
    rw [hstrand]; exact Fin.ext (by simp [val_strandSucc])
  have hnext : ((wheelBraidWord n).nextCrossing
      (strandSucc (wheelBraidWord n)[(evenCross k).1].1)).symm (evenCross k) =
      oddCross (k - 1) := by
    rw [hp]
    have hns := nextCrossing_symm_wheelBraidWord_one (n := n) (j := 2 * k.1) (by omega)
    have hns' : ((wheelBraidWord n).nextCrossing 1).symm (evenCross k) = _ := hns
    rw [hns', oddCross_sub_one]
    split_ifs <;> (ext; simp; omega)
  rw [hnext]
  have hwk := wheelBraidWord_getElem_oddCross (k - 1)
  have h1 : @strand 3 (1 : Fin 2) = 1 := Fin.ext (by simp [val_strand])
  have hp2 : (1 : Fin 3) = strand (wheelBraidWord n)[(oddCross (k - 1)).1].1 := by
    rw [← h1]; exact congrArg (fun x : Fin 2 × ℤˣ ↦ @strand 3 x.1) hwk.symm
  rw [hp, hp2, (wheelBraidWord n).outgoingSlot_strand (oddCross (k - 1))]

private lemma wheel_edgePair_even_1 {n : ℕ} (k : Fin n) :
    (wheelDiagram n).toPDCode.edgePair.val
        (crossingSlotEquiv _ (evenCross k, 1)) =
      crossingSlotEquiv _ (oddCross k, 3) := by
  change (wheelBraidWord n).closure.edgePair.val _ = _
  rw [BraidWord.edgePair_closure_crossingSlotEquiv_one]
  have hw := wheelBraidWord_getElem_evenCross k
  have hstrand : (wheelBraidWord n)[(evenCross k).1].1 = (0 : Fin 2) := congrArg Prod.fst hw
  have hp : strandSucc (wheelBraidWord n)[(evenCross k).1].1 = 1 := by
    rw [hstrand]; exact Fin.ext (by simp [val_strandSucc])
  have hnext : (wheelBraidWord n).nextCrossing
      (strandSucc (wheelBraidWord n)[(evenCross k).1].1) (evenCross k) = oddCross k := by
    rw [hp]
    have hn1 := nextCrossing_wheelBraidWord_one (n := n) (j := 2 * k.1) (by omega)
    have hn1' : (wheelBraidWord n).nextCrossing 1 (evenCross k) = _ := hn1
    rw [hn1']
    split_ifs
    · exfalso; omega
    · rfl
  rw [hnext]
  have hwk := wheelBraidWord_getElem_oddCross k
  have h1 : @strand 3 (1 : Fin 2) = 1 := Fin.ext (by simp [val_strand])
  have hp2 : (1 : Fin 3) = strand (wheelBraidWord n)[(oddCross k).1].1 := by
    rw [← h1]; exact congrArg (fun x : Fin 2 × ℤˣ ↦ @strand 3 x.1) hwk.symm
  rw [hp, hp2, (wheelBraidWord n).incomingSlot_strand (oddCross k)]

private lemma wheel_edgePair_even_2 {n : ℕ} [NeZero n] (k : Fin n) :
    (wheelDiagram n).toPDCode.edgePair.val
        (crossingSlotEquiv _ (evenCross k, 2)) =
      crossingSlotEquiv _ (evenCross (k + 1), 3) := by
  change (wheelBraidWord n).closure.edgePair.val _ = _
  rw [BraidWord.edgePair_closure_crossingSlotEquiv_two]
  have hw := wheelBraidWord_getElem_evenCross k
  have hstrand : (wheelBraidWord n)[(evenCross k).1].1 = (0 : Fin 2) := congrArg Prod.fst hw
  have hp : strand (wheelBraidWord n)[(evenCross k).1].1 = 0 := by
    rw [hstrand]; exact Fin.ext (by simp [val_strand])
  have hnext : (wheelBraidWord n).nextCrossing
      (strand (wheelBraidWord n)[(evenCross k).1].1) (evenCross k) = evenCross (k + 1) := by
    rw [hp]
    have hn0 := nextCrossing_wheelBraidWord_zero (n := n) (k := k.1) k.2
    have hn0' : (wheelBraidWord n).nextCrossing 0 (evenCross k) = _ := hn0
    rw [hn0', evenCross_add_one]
  rw [hnext]
  have hwk := wheelBraidWord_getElem_evenCross (k + 1)
  have h0 : @strand 3 (0 : Fin 2) = 0 := Fin.ext (by simp [val_strand])
  have hp2 : (0 : Fin 3) = strand (wheelBraidWord n)[(evenCross (k + 1)).1].1 := by
    rw [← h0]; exact congrArg (fun x : Fin 2 × ℤˣ ↦ @strand 3 x.1) hwk.symm
  rw [hp, hp2, (wheelBraidWord n).incomingSlot_strand (evenCross (k + 1))]

private lemma wheel_edgePair_even_3 {n : ℕ} [NeZero n] (k : Fin n) :
    (wheelDiagram n).toPDCode.edgePair.val
        (crossingSlotEquiv _ (evenCross k, 3)) =
      crossingSlotEquiv _ (evenCross (k - 1), 2) := by
  change (wheelBraidWord n).closure.edgePair.val _ = _
  rw [BraidWord.edgePair_closure_crossingSlotEquiv_three]
  have hw := wheelBraidWord_getElem_evenCross k
  have hstrand : (wheelBraidWord n)[(evenCross k).1].1 = (0 : Fin 2) := congrArg Prod.fst hw
  have hp : strand (wheelBraidWord n)[(evenCross k).1].1 = 0 := by
    rw [hstrand]; exact Fin.ext (by simp [val_strand])
  have hnext : ((wheelBraidWord n).nextCrossing
      (strand (wheelBraidWord n)[(evenCross k).1].1)).symm (evenCross k) = evenCross (k - 1) := by
    rw [hp]
    have hns := nextCrossing_symm_wheelBraidWord_zero (n := n) (k := k.1) k.2
    have hns' : ((wheelBraidWord n).nextCrossing 0).symm (evenCross k) = _ := hns
    rw [hns', evenCross_sub_one]
  rw [hnext]
  have hwk := wheelBraidWord_getElem_evenCross (k - 1)
  have h0 : @strand 3 (0 : Fin 2) = 0 := Fin.ext (by simp [val_strand])
  have hp2 : (0 : Fin 3) = strand (wheelBraidWord n)[(evenCross (k - 1)).1].1 := by
    rw [← h0]; exact congrArg (fun x : Fin 2 × ℤˣ ↦ @strand 3 x.1) hwk.symm
  rw [hp, hp2, (wheelBraidWord n).outgoingSlot_strand (evenCross (k - 1))]

private lemma wheel_edgePair_odd_0 {n : ℕ} [NeZero n] (k : Fin n) :
    (wheelDiagram n).toPDCode.edgePair.val
        (crossingSlotEquiv _ (oddCross k, 0)) =
      crossingSlotEquiv _ (oddCross (k - 1), 1) := by
  change (wheelBraidWord n).closure.edgePair.val _ = _
  rw [BraidWord.edgePair_closure_crossingSlotEquiv_zero]
  have hw := wheelBraidWord_getElem_oddCross k
  have hstrand : (wheelBraidWord n)[(oddCross k).1].1 = (1 : Fin 2) := congrArg Prod.fst hw
  have hp : strandSucc (wheelBraidWord n)[(oddCross k).1].1 = 2 := by
    rw [hstrand]; exact Fin.ext (by simp [val_strandSucc])
  have hnext : ((wheelBraidWord n).nextCrossing
      (strandSucc (wheelBraidWord n)[(oddCross k).1].1)).symm (oddCross k) =
      oddCross (k - 1) := by
    rw [hp]
    have hns := nextCrossing_symm_wheelBraidWord_two (n := n) (k := k.1) k.2
    have hns' : ((wheelBraidWord n).nextCrossing 2).symm (oddCross k) = _ := hns
    rw [hns', oddCross_sub_one]
  rw [hnext]
  have hwk := wheelBraidWord_getElem_oddCross (k - 1)
  have h2 : @strandSucc 3 (1 : Fin 2) = 2 := Fin.ext (by simp [val_strandSucc])
  have hp2 : (2 : Fin 3) = strandSucc (wheelBraidWord n)[(oddCross (k - 1)).1].1 := by
    rw [← h2]; exact congrArg (fun x : Fin 2 × ℤˣ ↦ @strandSucc 3 x.1) hwk.symm
  rw [hp, hp2, (wheelBraidWord n).outgoingSlot_strandSucc (oddCross (k - 1))]

private lemma wheel_edgePair_odd_1 {n : ℕ} [NeZero n] (k : Fin n) :
    (wheelDiagram n).toPDCode.edgePair.val
        (crossingSlotEquiv _ (oddCross k, 1)) =
      crossingSlotEquiv _ (oddCross (k + 1), 0) := by
  change (wheelBraidWord n).closure.edgePair.val _ = _
  rw [BraidWord.edgePair_closure_crossingSlotEquiv_one]
  have hw := wheelBraidWord_getElem_oddCross k
  have hstrand : (wheelBraidWord n)[(oddCross k).1].1 = (1 : Fin 2) := congrArg Prod.fst hw
  have hp : strandSucc (wheelBraidWord n)[(oddCross k).1].1 = 2 := by
    rw [hstrand]; exact Fin.ext (by simp [val_strandSucc])
  have hnext : (wheelBraidWord n).nextCrossing
      (strandSucc (wheelBraidWord n)[(oddCross k).1].1) (oddCross k) =
      oddCross (k + 1) := by
    rw [hp]
    have hn2 := nextCrossing_wheelBraidWord_two (n := n) (k := k.1) k.2
    have hn2' : (wheelBraidWord n).nextCrossing 2 (oddCross k) = _ := hn2
    rw [hn2', oddCross_add_one]
  rw [hnext]
  have hwk := wheelBraidWord_getElem_oddCross (k + 1)
  have h2 : @strandSucc 3 (1 : Fin 2) = 2 := Fin.ext (by simp [val_strandSucc])
  have hp2 : (2 : Fin 3) = strandSucc (wheelBraidWord n)[(oddCross (k + 1)).1].1 := by
    rw [← h2]; exact congrArg (fun x : Fin 2 × ℤˣ ↦ @strandSucc 3 x.1) hwk.symm
  rw [hp, hp2, (wheelBraidWord n).incomingSlot_strandSucc (oddCross (k + 1))]

private lemma wheel_edgePair_odd_2 {n : ℕ} [NeZero n] (k : Fin n) :
    (wheelDiagram n).toPDCode.edgePair.val
        (crossingSlotEquiv _ (oddCross k, 2)) =
      crossingSlotEquiv _ (evenCross (k + 1), 0) := by
  change (wheelBraidWord n).closure.edgePair.val _ = _
  rw [BraidWord.edgePair_closure_crossingSlotEquiv_two]
  have hw := wheelBraidWord_getElem_oddCross k
  have hstrand : (wheelBraidWord n)[(oddCross k).1].1 = (1 : Fin 2) := congrArg Prod.fst hw
  have hp : strand (wheelBraidWord n)[(oddCross k).1].1 = 1 := by
    rw [hstrand]; exact Fin.ext (by simp [val_strand])
  have hnext : (wheelBraidWord n).nextCrossing
      (strand (wheelBraidWord n)[(oddCross k).1].1) (oddCross k) =
      evenCross (k + 1) := by
    rw [hp]
    have hn1 := nextCrossing_wheelBraidWord_one (n := n) (j := 2 * k.1 + 1) (by omega)
    have hn1' : (wheelBraidWord n).nextCrossing 1 (oddCross k) = _ := hn1
    rw [hn1', evenCross_add_one]
    by_cases hkn : k.1 + 1 = n
    · rw [dite_eq_left_of_eq_true (eq_true (by omega : 2 * k.1 + 1 + 1 = 2 * n)),
        dite_eq_left_of_eq_true (eq_true hkn)]
    · rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬ 2 * k.1 + 1 + 1 = 2 * n)),
        dite_eq_right_of_eq_false (eq_false hkn)]
      ext; simp; omega
  rw [hnext]
  have hwk := wheelBraidWord_getElem_evenCross (k + 1)
  have hss0 : @strandSucc 3 (0 : Fin 2) = 1 := Fin.ext (by simp [val_strandSucc])
  have hp2 : (1 : Fin 3) = strandSucc (wheelBraidWord n)[(evenCross (k + 1)).1].1 := by
    rw [← hss0]; exact congrArg (fun x : Fin 2 × ℤˣ ↦ @strandSucc 3 x.1) hwk.symm
  rw [hp, hp2, (wheelBraidWord n).incomingSlot_strandSucc (evenCross (k + 1))]

private lemma wheel_edgePair_odd_3 {n : ℕ} (k : Fin n) :
    (wheelDiagram n).toPDCode.edgePair.val
        (crossingSlotEquiv _ (oddCross k, 3)) =
      crossingSlotEquiv _ (evenCross k, 1) := by
  change (wheelBraidWord n).closure.edgePair.val _ = _
  rw [BraidWord.edgePair_closure_crossingSlotEquiv_three]
  have hw := wheelBraidWord_getElem_oddCross k
  have hstrand : (wheelBraidWord n)[(oddCross k).1].1 = (1 : Fin 2) := congrArg Prod.fst hw
  have hp : strand (wheelBraidWord n)[(oddCross k).1].1 = 1 := by
    rw [hstrand]; exact Fin.ext (by simp [val_strand])
  have hnext : ((wheelBraidWord n).nextCrossing
      (strand (wheelBraidWord n)[(oddCross k).1].1)).symm (oddCross k) = evenCross k := by
    rw [hp]
    have hns := nextCrossing_symm_wheelBraidWord_one (n := n) (j := 2 * k.1 + 1) (by omega)
    have hns' : ((wheelBraidWord n).nextCrossing 1).symm (oddCross k) = _ := hns
    rw [hns', dite_eq_right_of_eq_false (eq_false (by omega : ¬ 2 * k.1 + 1 = 0))]
    ext; simp [evenCross]
  rw [hnext]
  have hwk := wheelBraidWord_getElem_evenCross k
  have hss0 : @strandSucc 3 (0 : Fin 2) = 1 := Fin.ext (by simp [val_strandSucc])
  have hp2 : (1 : Fin 3) = strandSucc (wheelBraidWord n)[(evenCross k).1].1 := by
    rw [← hss0]; exact congrArg (fun x : Fin 2 × ℤˣ ↦ @strandSucc 3 x.1) hwk.symm
  rw [hp, hp2, (wheelBraidWord n).outgoingSlot_strandSucc (evenCross k)]

private lemma halfEdgeIsOver_crossingSlotEquiv_wheel {n : ℕ}
    (i : Fin (wheelBraidWord n).length) (s : Fin 4) :
    (wheelDiagram n).toPDCode.halfEdgeIsOver (crossingSlotEquiv _ (i, s)) =
      (wheelDiagram n).toPDCode.isOver i s := by
  have hc : (wheelDiagram n).toPDCode.crossing i s = crossingSlotEquiv _ (i, s) := by
    change (wheelBraidWord n).closure.crossing i s = _
    exact (wheelBraidWord n).crossing_closure i s
  rw [← hc, halfEdgeIsOver_crossing]

/-- For every `n : ℕ`, `wheelDiagram n` is an alternating link diagram. -/
theorem isAlternating_wheelDiagram (n : ℕ) :
    (wheelDiagram n).toPDCode.IsAlternating := by
  rw [isAlternating_iff]
  intro h
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv (wheelBraidWord n).length).surjective h
  have hlen := length_wheelBraidWord n
  have hi : i.1 < 2 * n := by rw [← hlen]; exact i.isLt
  have : NeZero n := ⟨by omega⟩
  have hslot : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
  rcases Nat.even_or_odd' i.1 with ⟨k, hk | hk⟩
  · have hkn : k < n := by omega
    have hi' : i = evenCross ⟨k, hkn⟩ := Fin.ext hk
    rw [hi']
    rcases hslot with rfl | rfl | rfl | rfl
    · rw [wheel_edgePair_even_0, halfEdgeIsOver_crossingSlotEquiv_wheel,
        halfEdgeIsOver_crossingSlotEquiv_wheel, wheelDiagram_isOver_odd, wheelDiagram_isOver_even]
      decide
    · rw [wheel_edgePair_even_1, halfEdgeIsOver_crossingSlotEquiv_wheel,
        halfEdgeIsOver_crossingSlotEquiv_wheel, wheelDiagram_isOver_odd, wheelDiagram_isOver_even]
      decide
    · rw [wheel_edgePair_even_2, halfEdgeIsOver_crossingSlotEquiv_wheel,
        halfEdgeIsOver_crossingSlotEquiv_wheel, wheelDiagram_isOver_even, wheelDiagram_isOver_even]
      decide
    · rw [wheel_edgePair_even_3, halfEdgeIsOver_crossingSlotEquiv_wheel,
        halfEdgeIsOver_crossingSlotEquiv_wheel, wheelDiagram_isOver_even, wheelDiagram_isOver_even]
      decide
  · have hkn : k < n := by omega
    have hi' : i = oddCross ⟨k, hkn⟩ := Fin.ext hk
    rw [hi']
    rcases hslot with rfl | rfl | rfl | rfl
    · rw [wheel_edgePair_odd_0, halfEdgeIsOver_crossingSlotEquiv_wheel,
        halfEdgeIsOver_crossingSlotEquiv_wheel, wheelDiagram_isOver_odd, wheelDiagram_isOver_odd]
      decide
    · rw [wheel_edgePair_odd_1, halfEdgeIsOver_crossingSlotEquiv_wheel,
        halfEdgeIsOver_crossingSlotEquiv_wheel, wheelDiagram_isOver_odd, wheelDiagram_isOver_odd]
      decide
    · rw [wheel_edgePair_odd_2, halfEdgeIsOver_crossingSlotEquiv_wheel,
        halfEdgeIsOver_crossingSlotEquiv_wheel, wheelDiagram_isOver_even, wheelDiagram_isOver_odd]
      decide
    · rw [wheel_edgePair_odd_3, halfEdgeIsOver_crossingSlotEquiv_wheel,
        halfEdgeIsOver_crossingSlotEquiv_wheel, wheelDiagram_isOver_even, wheelDiagram_isOver_odd]
      decide

private noncomputable def wheelFaceTag (n : ℕ)
    (h : Fin (4 * (wheelBraidWord n).length)) : Bool × Option (Fin n) :=
  let p := (crossingSlotEquiv _).symm h
  have hn0 : 0 < n := by have := length_wheelBraidWord n; have := p.1.isLt; omega
  let k : Fin n := ⟨p.1.1 / 2, by have := length_wheelBraidWord n; have := p.1.isLt; omega⟩
  let kPrev : Fin n := ⟨(k.1 + n - 1) % n, Nat.mod_lt _ hn0⟩
  let kNext : Fin n := ⟨(k.1 + 1) % n, Nat.mod_lt _ hn0⟩
  if p.1.1 % 2 = 0 then
    match p.2 with
    | 0 => (false, some k)
    | 1 => (true, some k)
    | 2 => (false, none)
    | 3 => (true, some kPrev)
  else
    match p.2 with
    | 0 => (true, none)
    | 1 => (false, some kNext)
    | 2 => (true, some k)
    | 3 => (false, some k)

private lemma wheelFaceTag_even {n : ℕ} [NeZero n] (k : Fin n) (s : Fin 4) :
    wheelFaceTag n (crossingSlotEquiv _ (evenCross k, s)) =
      match s with
      | 0 => (false, some k)
      | 1 => (true, some k)
      | 2 => (false, none)
      | 3 => (true, some (k - 1)) := by
  have hk2 : (evenCross k).1 / 2 = k.1 := by simp [evenCross]
  have hmod : (evenCross k).1 % 2 = 0 := by simp [evenCross]
  simp only [wheelFaceTag, Equiv.symm_apply_apply, hmod, ↓reduceIte]
  simp_rw [hk2]
  have hkeq : (⟨k.1, k.isLt⟩ : Fin n) = k := Fin.eta k k.isLt
  have hprev : (⟨(k.1 + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = k - 1 := by
    refine eq_sub_of_add_eq (Fin.ext ?_)
    simp only [Fin.val_add, Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod]
    have hn1 : 1 ≤ n := NeZero.pos n
    rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  fin_cases s <;> simp [hkeq, hprev]

private lemma wheelFaceTag_odd {n : ℕ} [NeZero n] (k : Fin n) (s : Fin 4) :
    wheelFaceTag n (crossingSlotEquiv _ (oddCross k, s)) =
      match s with
      | 0 => (true, none)
      | 1 => (false, some (k + 1))
      | 2 => (true, some k)
      | 3 => (false, some k) := by
  have hk2 : (oddCross k).1 / 2 = k.1 := by simp [oddCross]; omega
  have hmod : (oddCross k).1 % 2 ≠ 0 := by simp [oddCross]
  simp only [wheelFaceTag, Equiv.symm_apply_apply, hmod, ↓reduceIte]
  simp_rw [hk2]
  have hkeq : (⟨k.1, k.isLt⟩ : Fin n) = k := Fin.eta k k.isLt
  have hnext : (⟨(k.1 + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = k + 1 := by
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  fin_cases s <;> simp [hkeq, hnext]

private lemma wheel_crossingRotation {n : ℕ} (i : Fin (wheelBraidWord n).length) (s : Fin 4) :
    (wheelDiagram n).toPDCode.crossingRotation (crossingSlotEquiv _ (i, s)) =
      crossingSlotEquiv _ (i, finRotate 4 s) := by
  have hc : (wheelDiagram n).toPDCode.crossing i s = crossingSlotEquiv _ (i, s) := by
    change (wheelBraidWord n).closure.crossing i s = _
    exact (wheelBraidWord n).crossing_closure i s
  have hc' : (wheelDiagram n).toPDCode.crossing i (finRotate 4 s) =
      crossingSlotEquiv _ (i, finRotate 4 s) := by
    change (wheelBraidWord n).closure.crossing i (finRotate 4 s) = _
    exact (wheelBraidWord n).crossing_closure i (finRotate 4 s)
  have hhe : (wheelDiagram n).toPDCode.halfEdge = 1 := (wheelBraidWord n).halfEdge_closure
  have hfr : finRotate 4 s = s + 1 := by fin_cases s <;> rfl
  have hrot := (wheelDiagram n).toPDCode.crossingRotation_crossing i s
  rw [hhe, Equiv.Perm.coe_one, id_eq, ← hfr] at hrot
  simpa only [hc, hc'] using hrot

private lemma wheelFaceTag_facePerm {n : ℕ} (h : Fin (4 * (wheelBraidWord n).length)) :
    wheelFaceTag n ((wheelDiagram n).toPDCode.facePerm h) = wheelFaceTag n h := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv _).surjective h
  have hlen := length_wheelBraidWord n
  have hi : i.1 < 2 * n := by rw [← hlen]; exact i.isLt
  have : NeZero n := ⟨by omega⟩
  have hslot : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
  rw [PDCode.facePerm_apply, wheel_crossingRotation]
  rcases Nat.even_or_odd' i.1 with ⟨k, hk | hk⟩
  · have hkn : k < n := by omega
    have hi' : i = evenCross ⟨k, hkn⟩ := Fin.ext hk
    rw [hi']
    rcases hslot with rfl | rfl | rfl | rfl
    · rw [show finRotate 4 0 = 1 from rfl, wheel_edgePair_even_1,
        wheelFaceTag_odd, wheelFaceTag_even]
    · rw [show finRotate 4 1 = 2 from rfl, wheel_edgePair_even_2,
        wheelFaceTag_even, wheelFaceTag_even]
      simp [add_sub_cancel_right]
    · rw [show finRotate 4 2 = 3 from rfl, wheel_edgePair_even_3,
        wheelFaceTag_even, wheelFaceTag_even]
    · rw [show finRotate 4 3 = 0 from rfl, wheel_edgePair_even_0,
        wheelFaceTag_odd, wheelFaceTag_even]
  · have hkn : k < n := by omega
    have hi' : i = oddCross ⟨k, hkn⟩ := Fin.ext hk
    rw [hi']
    rcases hslot with rfl | rfl | rfl | rfl
    · rw [show finRotate 4 0 = 1 from rfl, wheel_edgePair_odd_1,
        wheelFaceTag_odd, wheelFaceTag_odd]
    · rw [show finRotate 4 1 = 2 from rfl, wheel_edgePair_odd_2,
        wheelFaceTag_even, wheelFaceTag_odd]
    · rw [show finRotate 4 2 = 3 from rfl, wheel_edgePair_odd_3,
        wheelFaceTag_even, wheelFaceTag_odd]
    · rw [show finRotate 4 3 = 0 from rfl, wheel_edgePair_odd_0,
        wheelFaceTag_odd, wheelFaceTag_odd]
      simp [sub_add_cancel]

private lemma wheelFaceTag_fst {n : ℕ} (h : Fin (4 * (wheelBraidWord n).length)) :
    (wheelFaceTag n h).1 = (wheelDiagram n).toPDCode.halfEdgeIsOver h := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv _).surjective h
  have hlen := length_wheelBraidWord n
  have hi : i.1 < 2 * n := by rw [← hlen]; exact i.isLt
  have : NeZero n := ⟨by omega⟩
  have hslot : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
  rw [halfEdgeIsOver_crossingSlotEquiv_wheel]
  rcases Nat.even_or_odd' i.1 with ⟨k, hk | hk⟩
  · have hi' : i = evenCross ⟨k, by omega⟩ := Fin.ext hk
    rw [hi', wheelFaceTag_even, wheelDiagram_isOver_even]
    rcases hslot with rfl | rfl | rfl | rfl <;> rfl
  · have hi' : i = oddCross ⟨k, by omega⟩ := Fin.ext hk
    rw [hi', wheelFaceTag_odd, wheelDiagram_isOver_odd]
    rcases hslot with rfl | rfl | rfl | rfl <;> rfl

private lemma wheel_face_even_0 {n : ℕ} (k : Fin n) :
    (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (evenCross k, 0)) =
      (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (oddCross k, 3)) := by
  rw [← PDCode.face_facePerm, PDCode.facePerm_apply, wheel_crossingRotation]
  rw [show finRotate 4 0 = 1 from rfl, wheel_edgePair_even_1]

private lemma wheel_face_even_1 {n : ℕ} [NeZero n] (k : Fin n) :
    (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (evenCross k, 1)) =
      (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (evenCross (k + 1), 3)) := by
  rw [← PDCode.face_facePerm, PDCode.facePerm_apply, wheel_crossingRotation]
  rw [show finRotate 4 1 = 2 from rfl, wheel_edgePair_even_2]

private lemma wheel_face_odd_2 {n : ℕ} (k : Fin n) :
    (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (oddCross k, 2)) =
      (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (evenCross k, 1)) := by
  rw [← PDCode.face_facePerm, PDCode.facePerm_apply, wheel_crossingRotation]
  rw [show finRotate 4 2 = 3 from rfl, wheel_edgePair_odd_3]

private lemma wheel_face_odd_1 {n : ℕ} [NeZero n] (k : Fin n) :
    (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (oddCross k, 1)) =
      (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (evenCross (k + 1), 0)) := by
  rw [← PDCode.face_facePerm, PDCode.facePerm_apply, wheel_crossingRotation]
  rw [show finRotate 4 1 = 2 from rfl, wheel_edgePair_odd_2]

private lemma wheel_face_odd_0_step {n : ℕ} [NeZero n] (k : Fin n) :
    (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (oddCross k, 0)) =
      (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (oddCross (k + 1), 0)) := by
  rw [← PDCode.face_facePerm, PDCode.facePerm_apply, wheel_crossingRotation]
  rw [show finRotate 4 0 = 1 from rfl, wheel_edgePair_odd_1]

private lemma wheel_face_even_2_step {n : ℕ} [NeZero n] (k : Fin n) :
    (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (evenCross k, 2)) =
      (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (evenCross (k - 1), 2)) := by
  rw [← PDCode.face_facePerm, PDCode.facePerm_apply, wheel_crossingRotation]
  rw [show finRotate 4 2 = 3 from rfl, wheel_edgePair_even_3]

private lemma wheel_face_odd_0_const {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (oddCross k, 0)) =
      (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (oddCross ⟨0, hn⟩, 0)) := by
  have : NeZero n := ⟨by omega⟩
  have hrec : ∀ m (hm : m < n),
      (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (oddCross ⟨m, hm⟩, 0)) =
        (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (oddCross ⟨0, hn⟩, 0)) := by
    intro m
    induction m with
    | zero => intro hm; rfl
    | succ m ih =>
      intro hm
      have h1 : ⟨m + 1, hm⟩ = (⟨m, by omega⟩ : Fin n) + 1 := by
        ext; simp [fin_add_one_val]; omega
      rw [h1, ← wheel_face_odd_0_step, ih (by omega)]
  exact hrec k.1 k.2

private lemma wheel_face_even_2_const {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (evenCross k, 2)) =
      (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (evenCross ⟨0, hn⟩, 2)) := by
  have : NeZero n := ⟨by omega⟩
  have hrec : ∀ m (hm : m < n),
      (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (evenCross ⟨m, hm⟩, 2)) =
        (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (evenCross ⟨0, hn⟩, 2)) := by
    intro m
    induction m with
    | zero => intro hm; rfl
    | succ m ih =>
      intro hm
      have h1 : (⟨m + 1, hm⟩ : Fin n) - 1 = ⟨m, by omega⟩ := by
        ext; simp [fin_sub_one_val]
      rw [wheel_face_even_2_step, h1, ih (by omega)]
  exact hrec k.1 k.2

private noncomputable def wheelFaceRep {n : ℕ} (hn : 1 ≤ n) :
    Bool × Option (Fin n) → (wheelDiagram n).toPDCode.Face
  | (true, none) => (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (oddCross ⟨0, hn⟩, 0))
  | (true, some k) => (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (evenCross k, 1))
  | (false, none) => (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (evenCross ⟨0, hn⟩, 2))
  | (false, some k) => (wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (evenCross k, 0))

private noncomputable def wheelFaceEquiv {n : ℕ} (hn : 1 ≤ n) :
    (wheelDiagram n).toPDCode.Face ≃ Bool × Option (Fin n) where
  toFun := (wheelDiagram n).toPDCode.faceLift (wheelFaceTag n) fun _ _ hcy ↦ by
    rcases hcy with ⟨m, rfl⟩
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, wheelFaceTag_facePerm]; exact ih
    | pred m ih =>
      have hstep : ∀ x, wheelFaceTag n ((wheelDiagram n).toPDCode.facePerm⁻¹ x) =
          wheelFaceTag n x := fun x ↦ by
        conv_rhs => rw [← (wheelDiagram n).toPDCode.facePerm.apply_symm_apply x]
        exact (wheelFaceTag_facePerm ((wheelDiagram n).toPDCode.facePerm⁻¹ x)).symm
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hstep]; exact ih
  invFun := wheelFaceRep hn
  left_inv c := by
    have : NeZero n := ⟨by omega⟩
    obtain ⟨h, rfl⟩ := (wheelDiagram n).toPDCode.face_surjective c
    rw [faceLift_face]
    obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv _).surjective h
    have hlen := length_wheelBraidWord n
    have hi : i.1 < 2 * n := by rw [← hlen]; exact i.isLt
    have hslot : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
    rcases Nat.even_or_odd' i.1 with ⟨k, hk | hk⟩
    · have hi' : i = evenCross ⟨k, by omega⟩ := Fin.ext hk
      rw [hi', wheelFaceTag_even]
      rcases hslot with rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · exact (wheel_face_even_2_const hn _).symm
      · simp only [wheelFaceRep]
        have hstep := wheel_face_even_1 (⟨k, by omega⟩ - 1 : Fin n)
        simpa [sub_add_cancel] using hstep
    · have hi' : i = oddCross ⟨k, by omega⟩ := Fin.ext hk
      rw [hi', wheelFaceTag_odd]
      rcases hslot with rfl | rfl | rfl | rfl
      · exact (wheel_face_odd_0_const hn _).symm
      · exact (wheel_face_odd_1 _).symm
      · exact (wheel_face_odd_2 _).symm
      · exact wheel_face_even_0 _
  right_inv x := by
    have : NeZero n := ⟨by omega⟩
    rcases x with ⟨b, o⟩
    cases b <;> cases o
    · dsimp only [wheelFaceRep]
      exact (faceLift_face _ _ _ _).trans (wheelFaceTag_even _ _)
    · dsimp only [wheelFaceRep]
      exact (faceLift_face _ _ _ _).trans (wheelFaceTag_even _ _)
    · dsimp only [wheelFaceRep]
      exact (faceLift_face _ _ _ _).trans (wheelFaceTag_odd _ _)
    · dsimp only [wheelFaceRep]
      exact (faceLift_face _ _ _ _).trans (wheelFaceTag_even _ _)

/-- The number of faces of the wheel braid closure `wheelDiagram n` (`1 ≤ n`) is `2 * n + 2`. -/
theorem faceCount_wheelDiagram {n : ℕ} (hn : 1 ≤ n) :
    (wheelDiagram n).toPDCode.faceCount = 2 * n + 2 := by
  rw [← card_face_eq_faceCount, Fintype.card_congr (wheelFaceEquiv hn), Fintype.card_prod,
    Fintype.card_bool, Fintype.card_option, Fintype.card_fin]
  omega

/-- For `1 ≤ n`, the underlying `4`-valent graph of `wheelDiagram n` is connected. -/
theorem isConnected_wheelDiagram {n : ℕ} (hn : 1 ≤ n) :
    (wheelDiagram n).toPDCode.toPermutationTriple.IsConnected := by
  have : NeZero n := ⟨by omega⟩
  let D := (wheelDiagram n).toPDCode
  let G : Subgroup (Equiv.Perm (Fin (4 * (wheelBraidWord n).length))) :=
    D.toPermutationTriple.monodromyGroup
  let h0 : Fin (4 * (wheelBraidWord n).length) :=
    crossingSlotEquiv (wheelBraidWord n).length (evenCross ⟨0, hn⟩, 0)
  have horb_trans : ∀ {a b c : Fin (4 * (wheelBraidWord n).length)},
      c ∈ MulAction.orbit G b → b ∈ MulAction.orbit G a → c ∈ MulAction.orbit G a := by
    rintro a b c ⟨g2, rfl⟩ ⟨g1, rfl⟩
    exact ⟨g2 * g1, mul_smul g2 g1 a⟩
  have horb_symm : ∀ {a b : Fin (4 * (wheelBraidWord n).length)},
      b ∈ MulAction.orbit G a → a ∈ MulAction.orbit G b := by
    rintro a b ⟨g, rfl⟩
    exact ⟨g⁻¹, inv_smul_smul g a⟩
  have horb_rot : ∀ i (s : Fin 4),
      crossingSlotEquiv (wheelBraidWord n).length (i, s) ∈
        MulAction.orbit G (crossingSlotEquiv (wheelBraidWord n).length (i, 0)) := by
    intro i s
    have hstep : ∀ s₀ : Fin 4,
        crossingSlotEquiv (wheelBraidWord n).length (i, finRotate 4 s₀) ∈
          MulAction.orbit G (crossingSlotEquiv (wheelBraidWord n).length (i, s₀)) := fun s₀ ↦ by
      rw [← wheel_crossingRotation]
      exact ⟨⟨D.crossingRotation, D.crossingRotation_mem_monodromyGroup⟩, rfl⟩
    have hslot : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
    rcases hslot with rfl | rfl | rfl | rfl
    · exact MulAction.mem_orbit_self _
    · exact hstep 0
    · exact horb_trans (hstep 1) (hstep 0)
    · exact horb_trans (hstep 2) (horb_trans (hstep 1) (hstep 0))
  have horb_ep : ∀ {a b : Fin (4 * (wheelBraidWord n).length)},
      D.edgePair.val a = b → b ∈ MulAction.orbit G a := by
    intro a b hab
    rw [← hab]
    exact ⟨⟨D.edgePair.val, D.edgePair_mem_monodromyGroup⟩, rfl⟩
  have heven : ∀ m (hm : m < n),
      crossingSlotEquiv (wheelBraidWord n).length (evenCross ⟨m, hm⟩, 0) ∈
        MulAction.orbit G h0 := by
    intro m
    induction m with
    | zero => intro hm; exact MulAction.mem_orbit_self _
    | succ m ih =>
      intro hm
      let k : Fin n := ⟨m, by omega⟩
      have hk1 : (⟨m + 1, hm⟩ : Fin n) = k + 1 := by
        ext; simp [fin_add_one_val, k]; omega
      have h_e1 := horb_rot (evenCross k) 1
      have h_o3 := horb_ep (wheel_edgePair_even_1 k)
      have h_o0 := horb_symm (horb_rot (oddCross k) 3)
      have h_o2 := horb_rot (oddCross k) 2
      have h_e0 := horb_ep (wheel_edgePair_odd_2 k)
      rw [hk1]
      exact horb_trans h_e0
        (horb_trans h_o2 (horb_trans h_o0 (horb_trans h_o3 (horb_trans h_e1 (ih (by omega))))))
  have hall : ∀ h : Fin (4 * (wheelBraidWord n).length), h ∈ MulAction.orbit G h0 := by
    intro h
    obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv (wheelBraidWord n).length).surjective h
    have hlen := length_wheelBraidWord n
    have hi : i.1 < 2 * n := by rw [← hlen]; exact i.isLt
    rcases Nat.even_or_odd' i.1 with ⟨k, hk | hk⟩
    · have hi' : i = evenCross ⟨k, by omega⟩ := Fin.ext hk
      rw [hi']
      exact horb_trans (horb_rot _ s) (heven k (by omega))
    · have hkn : k < n := by omega
      have hi' : i = oddCross ⟨k, hkn⟩ := Fin.ext hk
      rw [hi']
      have h_o3 := horb_ep (wheel_edgePair_even_1 ⟨k, hkn⟩)
      have h_e1 := horb_rot (evenCross ⟨k, hkn⟩) 1
      have h_o0 := horb_symm (horb_rot (oddCross ⟨k, hkn⟩) 3)
      exact horb_trans (horb_rot _ s)
        (horb_trans h_o0 (horb_trans h_o3 (horb_trans h_e1 (heven k hkn))))
  rw [PermutationTriple.isConnected_iff]
  refine ⟨by rw [length_wheelBraidWord]; omega, ⟨fun a b ↦ ?_⟩⟩
  obtain ⟨ga, rfl⟩ := MulAction.mem_orbit_iff.mp (hall a)
  obtain ⟨gb, hgb⟩ := MulAction.mem_orbit_iff.mp (hall b)
  refine ⟨gb * ga⁻¹, ?_⟩
  rw [mul_smul, inv_smul_smul, hgb]

/-- For all `n : ℕ`, the wheel braid closure `wheelDiagram n` is a planar link diagram. -/
theorem isPlanar_wheelDiagram (n : ℕ) : (wheelDiagram n).toPDCode.IsPlanar := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [← PDCode.isPlanar_relabel (wheelDiagram 0).toPDCode
      (finCongr (by simp)) (finCongr (length_wheelBraidWord 0))]
    exact PDCode.isPlanar_of_zero _
  · rw [isPlanar_iff_faceCount_eq_of_isConnected (isConnected_wheelDiagram hn),
      faceCount_wheelDiagram hn, length_wheelBraidWord]

private lemma faceIsOver_wheelFaceEquiv_iff {n : ℕ} (hn : 1 ≤ n)
    (c : (wheelDiagram n).toPDCode.Face) :
    faceIsOver (wheelDiagram n).toPDCode (isAlternating_wheelDiagram n) c = true ↔
      (wheelFaceEquiv hn c).1 = true := by
  obtain ⟨h, rfl⟩ := (wheelDiagram n).toPDCode.face_surjective c
  rw [faceIsOver_face, ← wheelFaceTag_fst]
  have h1 : wheelFaceEquiv hn ((wheelDiagram n).toPDCode.face h) = wheelFaceTag n h :=
    faceLift_face _ _ _ h
  rw [h1]

/-- For `1 ≤ n`, the black checkerboard faces of `wheelDiagram n` biject canonically with
`Option (Fin n)` (`none` for the hub face, `some k` for the `n` rim faces). -/
noncomputable def wheelBlackFaceEquiv {n : ℕ} (hn : 1 ≤ n) :
    BlackFace (wheelDiagram n).toPDCode (isAlternating_wheelDiagram n) ≃ Option (Fin n) where
  toFun u := (wheelFaceEquiv hn u.1).2
  invFun o := ⟨(wheelFaceEquiv hn).symm (true, o), by
    rw [faceIsOver_wheelFaceEquiv_iff hn, (wheelFaceEquiv hn).apply_symm_apply]⟩
  left_inv u := by
    ext
    dsimp only
    have h1 : (wheelFaceEquiv hn u.1).1 = true :=
      (faceIsOver_wheelFaceEquiv_iff hn u.1).mp u.2
    have hpair : (true, (wheelFaceEquiv hn u.1).2) = wheelFaceEquiv hn u.1 := by
      ext <;> simp [h1]
    rw [hpair, (wheelFaceEquiv hn).symm_apply_apply]
  right_inv o := by
    simp

private lemma wheelBlackFaceEquiv_symm_blackCrossingFaces_even {n : ℕ} [NeZero n]
    (hn : 1 ≤ n) (k : Fin n) :
    Sym2.map (wheelBlackFaceEquiv hn)
        (blackCrossingFaces (wheelDiagram n).toPDCode (isAlternating_wheelDiagram n)
          (evenCross k)) =
      s(some k, some (k - 1)) := by
  have hover : (wheelDiagram n).toPDCode.overPair (evenCross k) = true :=
    wheelBraidWord_overPair_even k
  have hc1 : (wheelDiagram n).toPDCode.crossing (evenCross k) 1 =
      crossingSlotEquiv _ (evenCross k, 1) := by
    change (wheelBraidWord n).closure.crossing _ _ = _
    exact (wheelBraidWord n).crossing_closure (evenCross k) 1
  have hc3 : (wheelDiagram n).toPDCode.crossing (evenCross k) 3 =
      crossingSlotEquiv _ (evenCross k, 3) := by
    change (wheelBraidWord n).closure.crossing _ _ = _
    exact (wheelBraidWord n).crossing_closure (evenCross k) 3
  rw [blackCrossingFaces_def]
  simp only [hover, ↓reduceIte, Sym2.map_mk]
  change s((wheelFaceEquiv hn ((wheelDiagram n).toPDCode.face
      ((wheelDiagram n).toPDCode.crossing (evenCross k) 1))).2,
    (wheelFaceEquiv hn ((wheelDiagram n).toPDCode.face
      ((wheelDiagram n).toPDCode.crossing (evenCross k) 3))).2) = _
  rw [hc1, hc3]
  have h1 : wheelFaceEquiv hn
      ((wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (evenCross k, 1))) =
      wheelFaceTag n (crossingSlotEquiv _ (evenCross k, 1)) := faceLift_face _ _ _ _
  have h3 : wheelFaceEquiv hn
      ((wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (evenCross k, 3))) =
      wheelFaceTag n (crossingSlotEquiv _ (evenCross k, 3)) := faceLift_face _ _ _ _
  rw [h1, h3, wheelFaceTag_even, wheelFaceTag_even]

private lemma wheelBlackFaceEquiv_symm_blackCrossingFaces_odd {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    Sym2.map (wheelBlackFaceEquiv hn)
        (blackCrossingFaces (wheelDiagram n).toPDCode (isAlternating_wheelDiagram n)
          (oddCross k)) =
      s(none, some k) := by
  have : NeZero n := ⟨by omega⟩
  have hover : (wheelDiagram n).toPDCode.overPair (oddCross k) = false :=
    wheelBraidWord_overPair_odd k
  have hc0 : (wheelDiagram n).toPDCode.crossing (oddCross k) 0 =
      crossingSlotEquiv _ (oddCross k, 0) := by
    change (wheelBraidWord n).closure.crossing _ _ = _
    exact (wheelBraidWord n).crossing_closure (oddCross k) 0
  have hc2 : (wheelDiagram n).toPDCode.crossing (oddCross k) 2 =
      crossingSlotEquiv _ (oddCross k, 2) := by
    change (wheelBraidWord n).closure.crossing _ _ = _
    exact (wheelBraidWord n).crossing_closure (oddCross k) 2
  rw [blackCrossingFaces_def]
  simp only [hover, Bool.false_eq_true, ↓reduceIte, Sym2.map_mk]
  change s((wheelFaceEquiv hn ((wheelDiagram n).toPDCode.face
      ((wheelDiagram n).toPDCode.crossing (oddCross k) 0))).2,
    (wheelFaceEquiv hn ((wheelDiagram n).toPDCode.face
      ((wheelDiagram n).toPDCode.crossing (oddCross k) 2))).2) = _
  rw [hc0, hc2]
  have h0 : wheelFaceEquiv hn
      ((wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (oddCross k, 0))) =
      wheelFaceTag n (crossingSlotEquiv _ (oddCross k, 0)) := faceLift_face _ _ _ _
  have h2 : wheelFaceEquiv hn
      ((wheelDiagram n).toPDCode.face (crossingSlotEquiv _ (oddCross k, 2))) =
      wheelFaceTag n (crossingSlotEquiv _ (oddCross k, 2)) := faceLift_face _ _ _ _
  rw [h0, h2, wheelFaceTag_odd, wheelFaceTag_odd]

private lemma cycleGraph_adj_iff_of_three_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i j : Fin n) :
    (SimpleGraph.cycleGraph n).Adj i j ↔ i - j = 1 ∨ j - i = 1 := by
  rcases n with _ | _ | m
  · omega
  · omega
  · convert SimpleGraph.cycleGraph_adj

/-- For `3 ≤ n`, the underlying simple graph of the black checkerboard Tait multigraph of
`wheelDiagram n` is graph-isomorphic to the wheel graph `SimpleGraph.wheelGraph n`. -/
noncomputable def blackTaitSimpleGraphWheelDiagramIso {n : ℕ} (hn : 3 ≤ n) :
    (blackTaitMultigraph (wheelDiagram n).toPDCode
      (isAlternating_wheelDiagram n)).toSimpleGraph ≃g SimpleGraph.wheelGraph n where
  toEquiv :=
    { toFun := fun u ↦ wheelBlackFaceEquiv (by omega) u.1
      invFun := fun o ↦ ⟨(wheelBlackFaceEquiv (by omega)).symm o, by simp⟩
      left_inv := fun u ↦ Subtype.ext ((wheelBlackFaceEquiv (by omega)).symm_apply_apply _)
      right_inv := fun o ↦ (wheelBlackFaceEquiv (by omega)).apply_symm_apply _ }
  map_rel_iff' := by
    have : NeZero n := ⟨by omega⟩
    let D := (wheelDiagram n).toPDCode
    let hAlt := isAlternating_wheelDiagram n
    let G := blackTaitMultigraph D hAlt
    let e := wheelBlackFaceEquiv (n := n) (by omega)
    intro u v
    change (SimpleGraph.wheelGraph n).Adj (e u.1) (e v.1) ↔ G.toSimpleGraph.Adj u v
    have htoSimple : ∀ a b : V(G), G.toSimpleGraph.Adj a b ↔
        a.1 ≠ b.1 ∧ ∃ c : Fin (wheelBraidWord n).length,
          blackCrossingFaces D hAlt c = s(a.1, b.1) := fun a b ↦ by
      rw [Graph.toSimpleGraph_adj]
      constructor
      · rintro ⟨hne, c, hc⟩
        refine ⟨fun heq ↦ hne (Subtype.ext heq), c, ?_⟩
        exact (blackTaitMultigraph_isLink_iff D hAlt c a.1 b.1).mp hc
      · rintro ⟨hne, c, hc⟩
        refine ⟨fun heq ↦ hne (congrArg Subtype.val heq), c, ?_⟩
        exact (blackTaitMultigraph_isLink_iff D hAlt c a.1 b.1).mpr hc
    rw [htoSimple]
    have hmap_eq : ∀ (c : Fin (wheelBraidWord n).length) (x y : BlackFace D hAlt),
        blackCrossingFaces D hAlt c = s(x, y) ↔
          Sym2.map e (blackCrossingFaces D hAlt c) = s(e x, e y) := fun c x y ↦ by
      rw [← Sym2.map_mk]
      exact (Sym2.map.injective e.injective).eq_iff.symm
    cases hu : e u.1 with
    | none =>
      cases hv : e v.1 with
      | none =>
        simp only [SimpleGraph.wheelGraph_adj_none_none, false_iff, not_and]
        intro hne
        exact absurd (e.injective (hu.trans hv.symm)) hne
      | some j =>
        simp only [SimpleGraph.wheelGraph_adj_none_some, true_iff]
        refine ⟨(fun heq ↦ by have := congrArg e heq; rw [hu, hv] at this; cases this),
          oddCross j, (hmap_eq _ _ _).mpr ?_⟩
        rw [hu, hv, wheelBlackFaceEquiv_symm_blackCrossingFaces_odd (by omega) j]
    | some i =>
      cases hv : e v.1 with
      | none =>
        simp only [SimpleGraph.wheelGraph_adj_some_none, true_iff]
        refine ⟨(fun heq ↦ by have := congrArg e heq; rw [hu, hv] at this; cases this),
          oddCross i, (hmap_eq _ _ _).mpr ?_⟩
        rw [hu, hv, wheelBlackFaceEquiv_symm_blackCrossingFaces_odd (by omega) i, Sym2.eq_swap]
      | some j =>
        rw [SimpleGraph.wheelGraph_adj_some_some, cycleGraph_adj_iff_of_three_le hn]
        have h1ne0 : (1 : Fin n) ≠ 0 := by
          intro h1
          have hv1 : (1 : Fin n).1 = 0 := congrArg Fin.val h1
          rw [Fin.val_one' _] at hv1
          have := Nat.mod_eq_of_lt (by omega : 1 < n)
          omega
        constructor
        · rintro (hij | hji)
          · have hne : u.1 ≠ v.1 := fun heq ↦ by
              have hsame : i = j := Option.some.inj (hu.symm.trans ((congrArg e heq).trans hv))
              rw [hsame, sub_self] at hij
              exact h1ne0 hij.symm
            refine ⟨hne, evenCross i, (hmap_eq _ _ _).mpr ?_⟩
            rw [hu, hv, wheelBlackFaceEquiv_symm_blackCrossingFaces_even (by omega) i]
            have hj : i - 1 = j := by rw [← hij]; abel
            rw [hj]
          · have hne : u.1 ≠ v.1 := fun heq ↦ by
              have hsame : i = j := Option.some.inj (hu.symm.trans ((congrArg e heq).trans hv))
              rw [hsame, sub_self] at hji
              exact h1ne0 hji.symm
            refine ⟨hne, evenCross j, (hmap_eq _ _ _).mpr ?_⟩
            rw [hu, hv, wheelBlackFaceEquiv_symm_blackCrossingFaces_even (by omega) j]
            have hi : j - 1 = i := by rw [← hji]; abel
            rw [hi, Sym2.eq_swap]
        · rintro ⟨_, c, hc⟩
          rw [hmap_eq, hu, hv] at hc
          have hlen := length_wheelBraidWord n
          have hc_lt : c.1 < 2 * n := by rw [← hlen]; exact c.isLt
          rcases Nat.even_or_odd' c.1 with ⟨k, hk | hk⟩
          · have hc' : c = evenCross ⟨k, by omega⟩ := Fin.ext hk
            rw [hc', wheelBlackFaceEquiv_symm_blackCrossingFaces_even (by omega)] at hc
            rcases Sym2.eq_iff.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left
              have hk' : ⟨k, by omega⟩ = i := Option.some.inj h1
              have hkm : ⟨k, by omega⟩ - 1 = j := Option.some.inj h2
              rw [← hk', ← hkm]; abel
            · right
              have hk' : ⟨k, by omega⟩ = j := Option.some.inj h1
              have hkm : ⟨k, by omega⟩ - 1 = i := Option.some.inj h2
              rw [← hk', ← hkm]; abel
          · have hc' : c = oddCross ⟨k, by omega⟩ := Fin.ext hk
            rw [hc', wheelBlackFaceEquiv_symm_blackCrossingFaces_odd (by omega)] at hc
            rcases Sym2.eq_iff.mp hc with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1


end WheelTaitGraph

end Papers.arxiv_2310_19979
