module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eben Blaisdell, Max I. Kanovich, Stepan L.
   Kuznetsov, Elaine Pimentel, Andre Scedrov, "Explorations in Subexponential non-associative
   non-commutative Linear Logic (extended version)", arXiv:2307.03059 (v2),
   https://arxiv.org/abs/2307.03059v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03059.ClassicalSystem

/-!
# Cut Elimination for $\mathsf{CacLL}_\Sigma$

Syntactic cut elimination for classical non-associative non-commutative subexponential linear logic
($\mathsf{CacLL}_\Sigma$) from Section 2.2 and Appendix B of Eben Blaisdell, Max I. Kanovich,
Stepan L. Kuznetsov, Elaine Pimentel, and Andre Scedrov, *"Explorations in Subexponential
non-associative non-commutative Linear Logic (extended version)"* (`arXiv:2307.03059v2`). Proven
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `Papers.arxiv_2307_03059.MultiHoleCtx`, `MultiHoleCtx.fill`, `MultiHoleCtx.fillStruct`:
  multi-hole tree contexts used to state and prove promotion multicut (`mix`) elimination.
- `Papers.arxiv_2307_03059.prom_multicut`: promotion multicut admissibility under single-cut
  admissibility for the promoted formula.
- `Papers.arxiv_2307_03059.CacLLCutFree.cut_admissible`,
  `Papers.arxiv_2307_03059.CacLLCutFree.cut_node`: single-`cut` admissibility in
  $\mathsf{CacLL}_\Sigma \setminus \{\mathsf{cut}\}$.
- `Papers.arxiv_2307_03059.CacLL.toCutFree`, `Papers.arxiv_2307_03059.cacll_cut_elimination`:
  equivalence of $\mathsf{CacLL}_\Sigma$ and $\mathsf{CacLL}_\Sigma \setminus \{\mathsf{cut}\}$.

## Source correspondence
- Section 2.2 (Cut Elimination, `mix` rule and nested complexity/depth induction): `MultiHoleCtx`,
  `prom_multicut`, `CacLLCutFree.cut_admissible`, `cacll_cut_elimination`.
- Appendix B (`app:cut`, Proof of Theorem 2.1): `CacLLCutFree.cut_admissible`, `CacLL.toCutFree`,
  `cacll_cut_elimination`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2307_03059

/-! ### Multi-Hole Contexts -/

/-- Multi-hole binary tree context marking zero or more leaf occurrences `.hole` to be substituted
simultaneously during promotion multicut elimination. -/
inductive MultiHoleCtx (α : Type*) : Type _
  | hole | leaf (a : α) | node (l r : MultiHoleCtx α)
  deriving DecidableEq, Repr

namespace MultiHoleCtx
variable {α : Type*}

/-- Substitute a non-empty tree `t` into every `.hole` of `M`. -/
def fill : MultiHoleCtx α → BinTree α → BinTree α
  | hole, t => t | leaf a, _ => .leaf a | node l r, t => .node (l.fill t) (r.fill t)
/-- Substitute a possibly empty structure `s` into every `.hole` of `M`, erasing empty units. -/
def fillStruct : MultiHoleCtx α → Struct α → Struct α
  | hole, s => s | leaf a, _ => some (.leaf a)
  | node l r, s => Struct.merge (l.fillStruct s) (r.fillStruct s)
/-- Whether `M` contains at least one `.hole`. -/
def hasHole : MultiHoleCtx α → Bool
  | hole => true | leaf _ => false | node l r => l.hasHole || r.hasHole

@[simp] theorem fill_hole (t : BinTree α) : (hole : MultiHoleCtx α).fill t = t := by rfl
@[simp] theorem fill_leaf (a : α) (t : BinTree α) : (leaf a).fill t = .leaf a := by rfl
@[simp] theorem fill_node (l r : MultiHoleCtx α) (t : BinTree α) :
    (node l r).fill t = .node (l.fill t) (r.fill t) := by rfl
@[simp] theorem fillStruct_hole (s : Struct α) : (hole : MultiHoleCtx α).fillStruct s = s := by rfl
@[simp] theorem fillStruct_leaf (a : α) (s : Struct α) :
    (leaf a).fillStruct s = some (.leaf a) := by rfl
@[simp] theorem fillStruct_node (l r : MultiHoleCtx α) (s : Struct α) :
    (node l r).fillStruct s = Struct.merge (l.fillStruct s) (r.fillStruct s) := by rfl
@[simp] theorem hasHole_hole : (hole : MultiHoleCtx α).hasHole = true := by rfl
@[simp] theorem hasHole_leaf (a : α) : (leaf a).hasHole = false := by rfl
@[simp] theorem hasHole_node (l r : MultiHoleCtx α) :
    (node l r).hasHole = (l.hasHole || r.hasHole) := by rfl
@[simp] theorem fillStruct_some (M : MultiHoleCtx α) (t : BinTree α) :
    M.fillStruct (some t) = some (M.fill t) := by induction M <;> simp [*]

private def ofTree : BinTree α → MultiHoleCtx α
  | .leaf a => .leaf a | .node l r => .node (ofTree l) (ofTree r)
@[simp] private theorem ofTree_fill (t u : BinTree α) : (ofTree t).fill u = t := by
  induction t <;> simp [ofTree, *]
@[simp] private theorem ofTree_fillStruct (t : BinTree α) (s : Struct α) :
    (ofTree t).fillStruct s = some t := by induction t <;> simp [ofTree, *]
private theorem fillStruct_of_hasHole_eq_false {M : MultiHoleCtx α} (h : M.hasHole = false)
    (s : Struct α) (u : BinTree α) : M.fillStruct s = some (M.fill u) := by
  induction M with
  | hole => cases h | leaf _ => rfl
  | node l r ihl ihr =>
    have hl : l.hasHole = false := by cases hlk : l.hasHole <;> simp_all
    have hr : r.hasHole = false := by cases hrk : r.hasHole <;> simp_all
    simp [ihl hl, ihr hr]
private theorem mem_leaves_fill_of_hasHole {M : MultiHoleCtx α} (h : M.hasHole = true) (a : α) :
    a ∈ (M.fill (.leaf a)).leaves := by
  induction M with
  | hole => simp | leaf _ => cases h
  | node l r ihl ihr =>
    simp only [hasHole_node, Bool.or_eq_true] at h
    simpa only [fill_node, BinTree.leaves_node, List.mem_append] using h.imp ihl ihr
private theorem fill_eq_leaf_iff {M : MultiHoleCtx α} {g b : α} :
    M.fill (.leaf g) = .leaf b ↔ (M = .hole ∧ g = b) ∨ M = .leaf b := by cases M <;> simp [eq_comm]
end MultiHoleCtx

/-! ### Top-Level Structural Equivalence Helpers -/

section StructHelpers
variable {α : Type*}
private theorem structEquiv_mergeLeft_mergeRight (t : BinTree α) (s : Struct α) :
    StructEquiv (Struct.mergeLeft t s) (Struct.mergeRight s t) := by
  cases s with | none => simpa using StructEquiv.refl t | some u => simpa using StructEquiv.exch u t
private theorem structEquivOpt_merge_comm (s₁ s₂ : Struct α) :
    StructEquivOpt (Struct.merge s₁ s₂) (Struct.merge s₂ s₁) := by
  cases s₁ <;> cases s₂ <;> first
    | (simp; done) | simpa using StructEquiv.refl _ | simpa using StructEquiv.exch _ _
private theorem structEquivOpt_merge_assoc1 (s₁ s₂ s₃ : Struct α) :
    StructEquivOpt (Struct.merge s₁ (Struct.merge s₂ s₃))
      (Struct.merge (Struct.merge s₁ s₂) s₃) := by
  cases s₁ <;> cases s₂ <;> cases s₃ <;> first
    | (simp; done) | simpa using StructEquiv.refl _ | simpa using StructEquiv.assoc1 _ _ _
private theorem structEquiv_designateRight_fillStruct_none (acc : BinTree α) (c : Ctx α) :
    StructEquiv (designateRight acc c) (Struct.mergeLeft acc (c.fillStruct none)) := by
  induction c generalizing acc with
  | hole => simpa using StructEquiv.refl acc
  | right Δ c ih =>
    rw [designateRight_right, Ctx.fillStruct_right]; have h := ih (.node acc Δ)
    cases hc : c.fillStruct none with
    | none => simpa [hc] using h
    | some u => rw [hc, Struct.mergeLeft_some] at h; simpa [hc] using h.trans (.assoc2 acc Δ u)
  | left c Ψ ih =>
    rw [designateRight_left, Ctx.fillStruct_left]; have h := ih (.node Ψ acc)
    cases hc : c.fillStruct none with
    | none => rw [hc, Struct.mergeLeft_none] at h; simpa [hc] using h.trans (.exch acc Ψ)
    | some u =>
      rw [hc, Struct.mergeLeft_some] at h
      simpa [hc] using h.trans ((StructEquiv.assoc2 Ψ acc u).trans
        ((StructEquiv.exch (.node acc u) Ψ).trans (.assoc2 acc u Ψ)))
private theorem structEquivOpt_designate_fillStruct_none (Θ : Ctx α) :
    StructEquivOpt (designate Θ) (Θ.fillStruct none) := by
  cases Θ with
  | hole => simp
  | right Γ c =>
    rw [designate_right_eq, Ctx.fillStruct_right]
    have h := structEquiv_designateRight_fillStruct_none Γ c
    cases hc : c.fillStruct none <;> simpa [hc] using h
  | left c Δ =>
    rw [designate_left_eq, Ctx.fillStruct_left]
    have h := structEquiv_designateRight_fillStruct_none Δ c
    cases hc : c.fillStruct none with
    | none => simpa [hc] using h
    | some u => rw [hc, Struct.mergeLeft_some] at h; simpa [hc] using h.trans (.exch u Δ)
private theorem structEquivOpt_rev {s₁ s₂ : Struct α} (h : StructEquivOpt s₁ s₂) :
    StructEquivOpt (Struct.rev s₁) (Struct.rev s₂) := by
  cases s₁ <;> cases s₂
  · simp
  · exact False.elim (StructEquivOpt.none_some _ h)
  · exact False.elim (StructEquivOpt.some_none _ h)
  · simp only [StructEquivOpt.some_some_iff, Struct.rev_some] at h ⊢; exact h.rev
private theorem structEquivOpt_designateRev_fillStruct_none (Θ : Ctx α) :
    StructEquivOpt (designateRev Θ) (Θ.fillStruct none) := by
  have h := structEquivOpt_rev (structEquivOpt_designate_fillStruct_none Θ.rev)
  have hrev : Struct.rev (Θ.rev.fillStruct none) = Θ.fillStruct none := by
    conv_lhs => rw [← Struct.rev_none]; rw [Ctx.rev_fillStruct, Struct.rev_rev]
  rwa [designate_rev_eq, Struct.rev_rev, hrev] at h
private theorem structEquivOpt_merge_designate (Θ : Ctx α) (Δ : Struct α) :
    StructEquivOpt (Struct.merge (designate Θ) Δ) (Θ.fillStruct Δ) := by
  cases Δ with
  | none => simpa using structEquivOpt_designate_fillStruct_none Θ
  | some D => simpa [← Struct.some_mergeRight] using designate_correct Θ D
private theorem structEquivOpt_merge_designateRev (Γ : Struct α) (Θ : Ctx α) :
    StructEquivOpt (Struct.merge Γ (designateRev Θ)) (Θ.fillStruct Γ) := by
  cases Γ with
  | none => simpa using structEquivOpt_designateRev_fillStruct_none Θ
  | some G => simpa [← Struct.some_mergeLeft] using designateRev_correct Θ G
end StructHelpers

/-! ### Non-Emptiness Guards via Consistency of $\mathsf{CacLL}_\Sigma$ -/

section NonEmptinessGuard
variable {I At : Type*} [Preorder I] {sig : SDML I}
private theorem cacll_cut_bot_ctx {Θ : Ctx (ClassForm I At)} {B : ClassForm I At}
    (hB : CacLL sig (.node (.leaf .bot) (.leaf B)))
    (hR : CacLL sig (Θ.fill (.leaf B.neg))) : CacLL sig (Θ.fill (.leaf .bot)) :=
  let hR' := hR.of_structEquiv (designateRev_correct Θ (.leaf B.neg)).symm
  (CacLL.cut (Struct.some_mergeLeft (.leaf .bot) (designateRev Θ)).symm
    (by simpa using hB) hR').of_structEquiv (designateRev_correct Θ (.leaf .bot))
private theorem cacll_replace_holes_bot {M : MultiHoleCtx (ClassForm I At)}
    {Θ : Ctx (ClassForm I At)} {B : ClassForm I At} (hEmpty : M.fillStruct none = none)
    (hB : CacLL sig (.node (.leaf .bot) (.leaf B)))
    (hR : CacLL sig (Θ.fill (M.fill (.leaf B.neg)))) :
    CacLL sig (Θ.fill (M.fill (.leaf .bot))) := by
  induction M generalizing Θ with
  | hole => exact cacll_cut_bot_ctx hB hR | leaf _ => simp at hEmpty
  | node l r ihl ihr =>
    simp only [MultiHoleCtx.fillStruct_node, Struct.merge_eq_none_iff] at hEmpty
    have h1 := ihl hEmpty.1 (Θ := Θ.comp (.left .hole (r.fill (.leaf B.neg)))) (by simpa using hR)
    simpa using ihr hEmpty.2 (Θ := Θ.comp (.right (l.fill (.leaf .bot)) .hole)) (by simpa using h1)
private theorem cacll_elim_bot_tree {M : MultiHoleCtx (ClassForm I At)}
    {R : BinTree (ClassForm I At)} (hEmpty : M.fillStruct none = none)
    (h : CacLL sig (.node (M.fill (.leaf .bot)) R)) : CacLL sig R := by
  induction M generalizing R with
  | hole =>
    exact .cut (Γ := none) (Δ := some R) (A := .one) (by simp)
      (by simpa using CacLL.one (sig := sig)) (by simpa using h)
  | leaf _ => simp at hEmpty
  | node l r ihl ihr =>
    simp only [MultiHoleCtx.fillStruct_node, Struct.merge_eq_none_iff] at hEmpty
    exact ihr hEmpty.2 (ihl hEmpty.1 (.assoc2 h))
private theorem not_cacll_all_bot {M : MultiHoleCtx (ClassForm I At)}
    (hEmpty : M.fillStruct none = none) (h : CacLL sig (M.fill (.leaf .bot))) : False := by
  induction M with
  | hole => exact not_cacll_bot sig h | leaf _ => simp at hEmpty
  | node l r _ ihr =>
    simp only [MultiHoleCtx.fillStruct_node, Struct.merge_eq_none_iff] at hEmpty
    exact ihr hEmpty.2 (cacll_elim_bot_tree hEmpty.1 h)
private theorem not_cacllCutFree_leaf_and_neg {A : ClassForm I At}
    (h₁ : CacLLCutFree sig (.leaf A)) (h₂ : CacLLCutFree sig (.leaf A.neg)) : False := by
  have hBotA : CacLL sig (.node (.leaf .bot) (.leaf A)) := by
    simpa using CacLL.bot (Θ := .left .hole (.leaf A))
      (by simp only [Ctx.fillStruct_left, Ctx.fillStruct_hole, Struct.merge_none_left]) h₁.toCacLL
  exact not_cacll_bot sig
    (by simpa using cacll_cut_bot_ctx (Θ := .hole) hBotA (by simpa using h₂.toCacLL))
private theorem exists_fillStruct_of_prom {Γ' : Struct (ClassForm I At)} {A : ClassForm I At}
    {i : I} {M : MultiHoleCtx (ClassForm I At)}
    (hPremL : CacLLCutFree sig (Struct.mergeRight Γ' (.leaf A)))
    (hPremR : CacLLCutFree sig (M.fill (.leaf (.quest i A.neg)))) :
    ∃ Ξ, M.fillStruct Γ' = some Ξ := by
  cases Γ' with
  | some G₀ => exact ⟨M.fill G₀, M.fillStruct_some G₀⟩
  | none =>
    cases hM : M.fillStruct none with
    | some Ξ => exact ⟨Ξ, rfl⟩
    | none =>
      rw [Struct.mergeRight_none] at hPremL
      have hBang : CacLL sig (.leaf (.bang i A)) := by
        simpa using CacLL.prom (Γ := none) (Γ' := none) (i := i) (F := A)
          upsetClassicalStruct_none (by simpa using hPremL.toCacLL)
      have hBotBang : CacLL sig (.node (.leaf .bot) (.leaf (.bang i A))) := by
        simpa using CacLL.bot (Θ := .left .hole (.leaf (.bang i A)))
          (by simp only [Ctx.fillStruct_left, Ctx.fillStruct_hole, Struct.merge_none_left]) hBang
      have hBot := cacll_replace_holes_bot (Θ := .hole) (B := .bang i A) hM hBotBang
        (by simpa using hPremR.toCacLL)
      exact False.elim (not_cacll_all_bot hM (by simpa using hBot))
end NonEmptinessGuard

/-! ### Lifting Structural Steps, Contexts, Upsets, and Contractions Through `MultiHoleCtx` -/

section MultiHoleLifting

variable {α : Type*}

private theorem MultiHoleCtx.fill_eq_node_iff {M : MultiHoleCtx α} {g : α} {t₁ t₂ : BinTree α} :
    M.fill (.leaf g) = .node t₁ t₂ ↔ ∃ m₁ m₂ : MultiHoleCtx α,
      M = .node m₁ m₂ ∧ m₁.fill (.leaf g) = t₁ ∧ m₂.fill (.leaf g) = t₂ := by
  cases M with
  | hole | leaf _ => simp
  | node m₁ m₂ =>
    simp only [MultiHoleCtx.fill_node, BinTree.node.injEq, MultiHoleCtx.node.injEq]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨m₁, m₂, ⟨rfl, rfl⟩, h₁, h₂⟩, fun ⟨_, _, ⟨rfl, rfl⟩, h₁, h₂⟩ => ⟨h₁, h₂⟩⟩
private theorem lift_structStep_multiHole_aux (M : MultiHoleCtx α) {g : α} {t u : BinTree α}
    (ht : M.fill (.leaf g) = t) (hs : StructStep t u) :
    ∃ M' : MultiHoleCtx α,
      u = M'.fill (.leaf g) ∧ ∀ s, StructEquivOpt (M.fillStruct s) (M'.fillStruct s) := by
  cases hs with
  | exch _ _ =>
    obtain ⟨m₁, m₂, rfl, rfl, rfl⟩ := MultiHoleCtx.fill_eq_node_iff.mp ht
    exact ⟨.node m₂ m₁, rfl, fun s => structEquivOpt_merge_comm (m₁.fillStruct s) (m₂.fillStruct s)⟩
  | assoc1 _ _ _ =>
    obtain ⟨m₁, mr, rfl, rfl, hmr⟩ := MultiHoleCtx.fill_eq_node_iff.mp ht
    obtain ⟨m₂, m₃, rfl, rfl, rfl⟩ := MultiHoleCtx.fill_eq_node_iff.mp hmr
    exact ⟨.node (.node m₁ m₂) m₃, rfl, fun s =>
      structEquivOpt_merge_assoc1 (m₁.fillStruct s) (m₂.fillStruct s) (m₃.fillStruct s)⟩
  | assoc2 _ _ _ =>
    obtain ⟨ml, m₃, rfl, hml, rfl⟩ := MultiHoleCtx.fill_eq_node_iff.mp ht
    obtain ⟨m₁, m₂, rfl, rfl, rfl⟩ := MultiHoleCtx.fill_eq_node_iff.mp hml
    exact ⟨.node m₁ (.node m₂ m₃), rfl, fun s =>
      (structEquivOpt_merge_assoc1 (m₁.fillStruct s) (m₂.fillStruct s) (m₃.fillStruct s)).symm⟩
private theorem lift_structEquiv_multiHole {M : MultiHoleCtx α} {g : α} {R₀ : BinTree α}
    (hEq : StructEquiv R₀ (M.fill (.leaf g))) :
    ∃ M₀ : MultiHoleCtx α,
      R₀ = M₀.fill (.leaf g) ∧ ∀ s, StructEquivOpt (M.fillStruct s) (M₀.fillStruct s) := by
  have hrt := (structEquiv_iff_reflTransGen_step _ _).mp hEq.symm; clear hEq
  induction hrt with
  | refl => exact ⟨M, rfl, fun s => StructEquivOpt.refl (M.fillStruct s)⟩
  | tail _ hstep ih =>
    obtain ⟨Mm, rfl, hMm⟩ := ih; obtain ⟨M', rfl, hM'⟩ := lift_structStep_multiHole_aux Mm rfl hstep
    exact ⟨M', rfl, fun s => (hMm s).trans (hM' s)⟩
private inductive MultiCtx1 (α : Type*) : Type _
  | focus | left (c : MultiCtx1 α) (r : MultiHoleCtx α)
  | right (l : MultiHoleCtx α) (c : MultiCtx1 α)
namespace MultiCtx1
private def toMulti : MultiCtx1 α → MultiHoleCtx α → MultiHoleCtx α
  | focus, inner => inner | left c r, inner => .node (c.toMulti inner) r
  | right l c, inner => .node l (c.toMulti inner)
private def evalCtx : MultiCtx1 α → Struct α → Ctx α
  | focus, _ => .hole
  | left c r, s => match r.fillStruct s with | none => c.evalCtx s | some t => .left (c.evalCtx s) t
  | right l c, s =>
    match l.fillStruct s with | none => c.evalCtx s | some t => .right t (c.evalCtx s)
private theorem toMulti_fillStruct (C : MultiCtx1 α) (inner : MultiHoleCtx α) (s : Struct α) :
    (C.toMulti inner).fillStruct s = (C.evalCtx s).fillStruct (inner.fillStruct s) := by
  induction C with
  | focus => simp [toMulti, evalCtx]
  | left c r ih =>
    simp only [toMulti, MultiHoleCtx.fillStruct_node, ih, evalCtx]; cases r.fillStruct s <;> simp
  | right l c ih =>
    simp only [toMulti, MultiHoleCtx.fillStruct_node, ih, evalCtx]; cases l.fillStruct s <;> simp
private theorem toMulti_fill (C : MultiCtx1 α) (inner : MultiHoleCtx α) (t : BinTree α) :
    (C.toMulti inner).fill t = (C.evalCtx (some t)).fill (inner.fill t) := by
  simpa using C.toMulti_fillStruct inner (some t)
private theorem decomp_ctx {Θ : Ctx α} {P : BinTree α} {M₀ : MultiHoleCtx α} {g : α}
    (h : Θ.fill P = M₀.fill (.leaf g)) :
    ∃ C : MultiCtx1 α, ∃ M_P : MultiHoleCtx α,
      M₀ = C.toMulti M_P ∧ P = M_P.fill (.leaf g) ∧ C.evalCtx (some (.leaf g)) = Θ := by
  induction Θ generalizing M₀ with
  | hole => exact ⟨.focus, M₀, rfl, by simpa using h, rfl⟩
  | left c r ih =>
    rw [Ctx.fill_left] at h; obtain ⟨a, b, rfl, hl, hr⟩ := MultiHoleCtx.fill_eq_node_iff.mp h.symm
    obtain ⟨C, M_P, rfl, hP, hC⟩ := ih hl.symm
    exact ⟨.left C b, M_P, rfl, hP, by simp [evalCtx, hC, hr]⟩
  | right l c ih =>
    rw [Ctx.fill_right] at h; obtain ⟨a, b, rfl, hl, hr⟩ := MultiHoleCtx.fill_eq_node_iff.mp h.symm
    obtain ⟨C, M_P, rfl, hP, hC⟩ := ih hr.symm
    exact ⟨.right a C, M_P, rfl, hP, by simp [evalCtx, hC, hl]⟩
private theorem dropFocus_spec {C : MultiCtx1 α} (hC : C ≠ .focus) :
    ∃ M_rem : MultiHoleCtx α, ∀ s : Struct α,
      M_rem.fillStruct s = (C.evalCtx s).fillStruct none := by
  induction C with
  | focus => exact absurd rfl hC
  | left c r ih =>
    by_cases hc : c = .focus
    · subst hc; refine ⟨r, fun s => ?_⟩; simp only [evalCtx]
      cases r.fillStruct s <;> simp only [Ctx.fillStruct_hole, Ctx.fillStruct_left,
        Struct.merge_none_left]
    · obtain ⟨mc, ihc⟩ := ih hc; refine ⟨.node mc r, fun s => ?_⟩
      simp only [evalCtx, MultiHoleCtx.fillStruct_node, ihc s]
      cases r.fillStruct s <;> simp only [Ctx.fillStruct_left, Struct.merge_none_right]
  | right l c ih =>
    by_cases hc : c = .focus
    · subst hc; refine ⟨l, fun s => ?_⟩; simp only [evalCtx]
      cases l.fillStruct s <;> simp only [Ctx.fillStruct_hole, Ctx.fillStruct_right,
        Struct.merge_none_right]
    · obtain ⟨mc, ihc⟩ := ih hc; refine ⟨.node l mc, fun s => ?_⟩
      simp only [evalCtx, MultiHoleCtx.fillStruct_node, ihc s]
      cases l.fillStruct s <;> simp only [Ctx.fillStruct_right, Struct.merge_none_left]
end MultiCtx1

private def optFill (om : Option (MultiHoleCtx α)) (t : BinTree α) : Struct α :=
  om.map (fun m => m.fill t)
private def optFillStruct (om : Option (MultiHoleCtx α)) (s : Struct α) : Struct α :=
  om.bind (fun m => m.fillStruct s)
private def optMerge : Option (MultiHoleCtx α) → Option (MultiHoleCtx α) → Option (MultiHoleCtx α)
  | none, om₂ => om₂ | some m₁, none => some m₁ | some m₁, some m₂ => some (.node m₁ m₂)
private def withRight (om : Option (MultiHoleCtx α)) (P : α) : MultiHoleCtx α :=
  match om with | none => .leaf P | some m => .node m (.leaf P)
@[simp] private theorem optFillStruct_some (om : Option (MultiHoleCtx α)) (t : BinTree α) :
    optFillStruct om (some t) = optFill om t := by cases om <;> simp [optFillStruct, optFill]
@[simp] private theorem optMerge_fillStruct (om₁ om₂ : Option (MultiHoleCtx α)) (s : Struct α) :
    optFillStruct (optMerge om₁ om₂) s =
      Struct.merge (optFillStruct om₁ s) (optFillStruct om₂ s) := by
  cases om₁ <;> cases om₂ <;> simp [optMerge, optFillStruct]
@[simp] private theorem withRight_fill (om : Option (MultiHoleCtx α)) (P : α) (t : BinTree α) :
    (withRight om P).fill t = Struct.mergeRight (optFill om t) (.leaf P) := by
  cases om <;> simp [withRight, optFill]
@[simp] private theorem withRight_fillStruct (om : Option (MultiHoleCtx α)) (P : α) (s : Struct α) :
    (withRight om P).fillStruct s = some (Struct.mergeRight (optFillStruct om s) (.leaf P)) := by
  cases om <;> simp [withRight, optFillStruct]
private theorem decomp_mergeRight_leaf {M₀ : MultiHoleCtx α} {g P : α} {S : Struct α}
    (hP : g ≠ P) (hEq : M₀.fill (.leaf g) = Struct.mergeRight S (.leaf P)) :
    ∃ om : Option (MultiHoleCtx α), M₀ = withRight om P ∧ optFill om (.leaf g) = S := by
  cases S with
  | none =>
    rw [Struct.mergeRight_none] at hEq
    rcases MultiHoleCtx.fill_eq_leaf_iff.mp hEq with ⟨_, hgp⟩ | rfl
    · exact absurd hgp hP
    · exact ⟨none, rfl, rfl⟩
  | some tS =>
    rw [Struct.mergeRight_some] at hEq
    obtain ⟨m₁, m₂, rfl, hm₁, hm₂⟩ := MultiHoleCtx.fill_eq_node_iff.mp hEq
    rcases MultiHoleCtx.fill_eq_leaf_iff.mp hm₂ with ⟨_, hgp⟩ | rfl
    · exact absurd hgp hP
    · exact ⟨some m₁, rfl, congrArg some hm₁⟩
private theorem split_optMulti {om : Option (MultiHoleCtx α)} {g : α} {S₁ S₂ : Struct α}
    (hEq : optFill om (.leaf g) = Struct.merge S₁ S₂) :
    ∃ om₁ om₂ : Option (MultiHoleCtx α), optFill om₁ (.leaf g) = S₁ ∧
      optFill om₂ (.leaf g) = S₂ ∧ ∀ s : Struct α, optFillStruct om s =
        Struct.merge (optFillStruct om₁ s) (optFillStruct om₂ s) := by
  cases S₁ with
  | none =>
    exact ⟨none, om, rfl, by simpa using hEq, fun _ => by simp [optFillStruct]⟩
  | some t₁ =>
    cases S₂ with
    | none =>
      exact ⟨om, none, by simpa using hEq, rfl, fun _ => by simp [optFillStruct]⟩
    | some t₂ =>
      rw [Struct.merge_some_some] at hEq; cases om with
      | none => simp [optFill] at hEq
      | some m =>
        simp only [optFill, Option.map_some, Option.some.injEq] at hEq
        obtain ⟨m₁, m₂, rfl, rfl, rfl⟩ := MultiHoleCtx.fill_eq_node_iff.mp hEq
        exact ⟨some m₁, some m₂, rfl, rfl, fun _ => by simp [optFillStruct]⟩

private def ContractCtx.ofTree : BinTree α → ContractCtx α
  | .leaf a => .leaf a | .node l r => .node (ofTree l) (ofTree r)
@[simp] private theorem ContractCtx.ofTree_hasKeep (t : BinTree α) :
    (ContractCtx.ofTree t).hasKeep = false := by induction t <;> simp [ContractCtx.ofTree, *]
@[simp] private theorem ContractCtx.ofTree_plugKeep (t Δ : BinTree α) :
    (ContractCtx.ofTree t).plugKeep Δ = some t := by induction t <;> simp [ContractCtx.ofTree, *]
@[simp] private theorem ContractCtx.ofTree_plugBothTree (t Δ : BinTree α) :
    (ContractCtx.ofTree t).plugBothTree Δ = t := by induction t <;> simp [ContractCtx.ofTree, *]

private inductive KMulti (α : Type*) : Type _
  | keep (m : MultiHoleCtx α) | drop | fixed (m : MultiHoleCtx α) | node (l r : KMulti α)
private def KMulti.hasKeep : KMulti α → Bool
  | .keep _ => true | .drop | .fixed _ => false | .node l r => l.hasKeep || r.hasKeep
private def KMulti.keepStruct : KMulti α → Struct α → Struct α
  | .keep m, s | .fixed m, s => m.fillStruct s | .drop, _ => none
  | .node l r, s => Struct.merge (l.keepStruct s) (r.keepStruct s)
private def KMulti.bothMulti (mΔ : MultiHoleCtx α) : KMulti α → MultiHoleCtx α
  | .keep m | .fixed m => m | .drop => mΔ | .node l r => .node (l.bothMulti mΔ) (r.bothMulti mΔ)
private def KMulti.keepValid (g : α) (Δ : BinTree α) : KMulti α → Prop
  | .keep m => m.fill (.leaf g) = Δ | .drop | .fixed _ => True
  | .node l r => l.keepValid g Δ ∧ r.keepValid g Δ
private def KMulti.demote : KMulti α → KMulti α
  | .keep m | .fixed m => .fixed m | .drop => .drop | .node l r => .node l.demote r.demote
private def KMulti.pickFirst : (km : KMulti α) → km.hasKeep = true → MultiHoleCtx α × KMulti α
  | .keep m, _ => (m, .keep m)
  | .drop, h | .fixed _, h => Bool.noConfusion h
  | .node l r, h =>
    if hl : l.hasKeep = true then let p := l.pickFirst hl; (p.1, .node p.2 r.demote)
    else
      have hr : r.hasKeep = true := by
        cases hlk : l.hasKeep <;> cases hrk : r.hasKeep <;> simp_all [KMulti.hasKeep]
      let p := r.pickFirst hr; (p.1, .node l.demote p.2)
private def KMulti.evalContract (s : Struct α) : KMulti α → Option (ContractCtx α)
  | .keep _ => some .keep | .drop => some .drop
  | .fixed m => Option.map ContractCtx.ofTree (m.fillStruct s)
  | .node l r =>
    match l.evalContract s, r.evalContract s with
    | none, rk => rk | some lk, none => some lk | some lk, some rk => some (.node lk rk)
private theorem lift_plugKeep_kMulti (K : ContractCtx α) {Δ : BinTree α} {g : α}
    {om : Option (MultiHoleCtx α)} (hEq : K.plugKeep Δ = optFill om (.leaf g)) :
    ∃ km : KMulti α, km.hasKeep = K.hasKeep ∧ km.keepValid g Δ ∧
      (∀ mΔ : MultiHoleCtx α, mΔ.fill (.leaf g) = Δ →
        (km.bothMulti mΔ).fill (.leaf g) = K.plugBothTree Δ) ∧
      ∀ s : Struct α, km.keepStruct s = optFillStruct om s := by
  induction K generalizing om with
  | keep =>
    cases om <;> simp only [ContractCtx.plugKeep_keep, optFill, Option.map_none, Option.map_some,
      Option.some.injEq, reduceCtorEq] at hEq
    exact ⟨.keep _, by simp [KMulti.hasKeep], hEq.symm,
      fun _ _ => by simpa [KMulti.bothMulti] using hEq.symm, fun _ => rfl⟩
  | drop =>
    cases om <;> simp only [ContractCtx.plugKeep_drop, optFill, Option.map_none, Option.map_some,
      reduceCtorEq] at hEq
    exact ⟨.drop, by simp [KMulti.hasKeep], trivial,
      fun _ hm => by simpa [KMulti.bothMulti] using hm, fun _ => rfl⟩
  | leaf _ =>
    cases om <;> simp only [ContractCtx.plugKeep_leaf, optFill, Option.map_none, Option.map_some,
      Option.some.injEq, reduceCtorEq] at hEq
    exact ⟨.fixed _, by simp [KMulti.hasKeep], trivial,
      fun _ _ => by simpa [KMulti.bothMulti] using hEq.symm, fun _ => rfl⟩
  | node l r ihl ihr =>
    rw [ContractCtx.plugKeep_node] at hEq
    obtain ⟨om₁, om₂, h₁, h₂, hm⟩ := split_optMulti hEq.symm
    obtain ⟨km₁, hk₁, hv₁, hb₁, hs₁⟩ := ihl h₁.symm; obtain ⟨km₂, hk₂, hv₂, hb₂, hs₂⟩ := ihr h₂.symm
    exact ⟨.node km₁ km₂, by simp [KMulti.hasKeep, hk₁, hk₂], ⟨hv₁, hv₂⟩,
      fun mΔ hmΔ => by simp [KMulti.bothMulti, hb₁ mΔ hmΔ, hb₂ mΔ hmΔ],
      fun s => by simp [KMulti.keepStruct, hs₁ s, hs₂ s, hm s]⟩
@[simp] private theorem demote_bothMulti (km : KMulti α) (mΔ : MultiHoleCtx α) :
    km.demote.bothMulti mΔ = km.bothMulti mΔ := by
  induction km <;> simp [KMulti.demote, KMulti.bothMulti, *]
@[simp] private theorem demote_keepStruct (km : KMulti α) (s : Struct α) :
    km.demote.keepStruct s = km.keepStruct s := by
  induction km <;> simp [KMulti.demote, KMulti.keepStruct, *]
private def KMulti.keepEq (mΔ : MultiHoleCtx α) : KMulti α → Prop
  | .keep m => m = mΔ | .drop | .fixed _ => True | .node l r => l.keepEq mΔ ∧ r.keepEq mΔ
private theorem demote_keepEq (km : KMulti α) (mΔ : MultiHoleCtx α) :
    km.demote.keepEq mΔ := by induction km <;> simp [KMulti.demote, KMulti.keepEq, *]
private theorem pickFirst_props (km : KMulti α) (hk : km.hasKeep = true) {g : α} {Δ : BinTree α}
    (hv : km.keepValid g Δ) :
    let p := km.pickFirst hk
    p.1.fill (.leaf g) = Δ ∧ p.2.hasKeep = true ∧ p.2.keepEq p.1 ∧
      p.2.bothMulti p.1 = km.bothMulti p.1 ∧ ∀ s, p.2.keepStruct s = km.keepStruct s := by
  induction km with
  | keep m => exact ⟨hv, rfl, rfl, rfl, fun _ => rfl⟩
  | drop | fixed _ => exact Bool.noConfusion hk
  | node l r ihl ihr =>
    by_cases hl : l.hasKeep = true
    · obtain ⟨h1, h2, h3, h4, h5⟩ := ihl hl hv.1
      dsimp only; simp only [KMulti.pickFirst, dite_eq_left hl, KMulti.hasKeep, KMulti.keepEq,
        KMulti.bothMulti, KMulti.keepStruct, demote_bothMulti, demote_keepStruct]
      exact ⟨h1, by simp [h2], ⟨h3, demote_keepEq _ _⟩, by rw [h4], fun s => by rw [h5 s]⟩
    · have hr : r.hasKeep = true := by
        cases hlk : l.hasKeep <;> cases hrk : r.hasKeep <;> simp_all [KMulti.hasKeep]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ihr hr hv.2
      dsimp only; simp only [KMulti.pickFirst, dite_eq_right hl, KMulti.hasKeep, KMulti.keepEq,
        KMulti.bothMulti, KMulti.keepStruct, demote_bothMulti, demote_keepStruct]
      exact ⟨h1, by simp [h2], ⟨demote_keepEq _ _, h3⟩, by rw [h4], fun s => by rw [h5 s]⟩
private theorem kMulti_both_eq_keep_of_none (km : KMulti α) {mΔ : MultiHoleCtx α} {s : Struct α}
    (hnone : mΔ.fillStruct s = none) : (km.bothMulti mΔ).fillStruct s = km.keepStruct s := by
  induction km with
  | keep _ | fixed _ => rfl | drop => exact hnone
  | node l r ihl ihr => simp [KMulti.bothMulti, KMulti.keepStruct, ihl, ihr]
private theorem kMulti_evalContract_spec (km : KMulti α) {mΔ : MultiHoleCtx α}
    (heq : km.keepEq mΔ) {s : Struct α} {Δ' : BinTree α} (hs : mΔ.fillStruct s = some Δ') :
    match km.evalContract s with
    | none => km.hasKeep = false ∧ km.keepStruct s = none ∧ (km.bothMulti mΔ).fillStruct s = none
    | some K' => K'.hasKeep = km.hasKeep ∧ K'.plugKeep Δ' = km.keepStruct s ∧
        some (K'.plugBothTree Δ') = (km.bothMulti mΔ).fillStruct s := by
  induction km with
  | keep m =>
    cases heq; simp [KMulti.evalContract, KMulti.hasKeep, KMulti.keepStruct, KMulti.bothMulti, hs]
  | drop => simp [KMulti.evalContract, KMulti.hasKeep, KMulti.keepStruct, KMulti.bothMulti, hs]
  | fixed m =>
    simp only [KMulti.evalContract, KMulti.hasKeep, KMulti.keepStruct, KMulti.bothMulti]
    cases m.fillStruct s <;> simp
  | node l r ihl ihr =>
    have ihl' := ihl heq.1; have ihr' := ihr heq.2
    simp only [KMulti.evalContract, KMulti.hasKeep, KMulti.keepStruct, KMulti.bothMulti,
      MultiHoleCtx.fillStruct_node]
    cases hl : l.evalContract s <;> cases hr : r.evalContract s <;>
      rw [hl] at ihl' <;> rw [hr] at ihr'
    · simp [ihl'.1, ihl'.2.1, ihl'.2.2, ihr'.1, ihr'.2.1, ihr'.2.2]
    · simp [ihl'.1, ihl'.2.1, ihl'.2.2, ihr'.1, ihr'.2.1, ← ihr'.2.2]
    · simp [ihl'.1, ihl'.2.1, ← ihl'.2.2, ihr'.1, ihr'.2.1, ihr'.2.2]
    · simp [ihl'.1, ihl'.2.1, ← ihl'.2.2, ihr'.1, ihr'.2.1, ← ihr'.2.2]
private theorem questC_multiHole_data {K : ContractCtx α} (hKeep : K.hasKeep = true)
    {Δ : BinTree α} {g : α} {M₀ : MultiHoleCtx α}
    (hPlug : K.plugKeep Δ = some (M₀.fill (.leaf g))) :
    ∃ M_Δ M_both : MultiHoleCtx α,
      M_Δ.fill (.leaf g) = Δ ∧ M_both.fill (.leaf g) = K.plugBothTree Δ ∧
      (∀ s : Struct α, M_Δ.fillStruct s = none → M_both.fillStruct s = M₀.fillStruct s) ∧
      (∀ s : Struct α, ∀ Δ' : BinTree α, M_Δ.fillStruct s = some Δ' →
        ∃ K' : ContractCtx α, K'.hasKeep = true ∧
          K'.plugKeep Δ' = M₀.fillStruct s ∧ some (K'.plugBothTree Δ') = M_both.fillStruct s) := by
  obtain ⟨km, hkmKeep, hv, hboth, hkeep⟩ := lift_plugKeep_kMulti K (om := some M₀) hPlug
  rw [hKeep] at hkmKeep
  obtain ⟨hMΔ, hknKeep, hkeq, hknBoth, hknKeepS⟩ := pickFirst_props km hkmKeep hv
  let p := km.pickFirst hkmKeep
  refine ⟨p.1, p.2.bothMulti p.1, hMΔ,
    (congrArg (fun m => m.fill (.leaf g)) hknBoth).trans (hboth p.1 hMΔ),
    fun s hnone => (kMulti_both_eq_keep_of_none p.2 hnone).trans ((hknKeepS s).trans (hkeep s)),
    fun s Δ' hsome => ?_⟩
  have hspec := kMulti_evalContract_spec p.2 hkeq hsome
  cases hev : p.2.evalContract s with
  | none => rw [hev, hknKeep] at hspec; exact Bool.noConfusion hspec.1
  | some K' =>
    rw [hev] at hspec
    exact ⟨K', hspec.1.trans hknKeep, hspec.2.1.trans ((hknKeepS s).trans (hkeep s)), hspec.2.2⟩
end MultiHoleLifting

/-! ### Subexponential Predicates, Upsets, and Promotion Multicut -/

section PromMulticut

variable {I At : Type*} [Preorder I] {sig : SDML I}

private theorem allQuestAx_mem_of_hasHole {M : MultiHoleCtx (ClassForm I At)} {i : I}
    {F : ClassForm I At} {ax : SubexpAxiom} (hH : M.hasHole = true)
    (hQ : AllQuestAx sig ax (M.fill (.leaf (.quest i F)))) : ax ∈ sig.f i := by
  obtain ⟨k, F', hEq, hax⟩ := (AllQuestAx.iff_forall_mem_leaves _).mp hQ _
    (M.mem_leaves_fill_of_hasHole hH (.quest i F))
  cases hEq; exact hax
private theorem allQuestAxStruct_fillStruct {M : MultiHoleCtx (ClassForm I At)}
    {g : ClassForm I At} {ax : SubexpAxiom} {s : Struct (ClassForm I At)}
    (hM : AllQuestAx sig ax (M.fill (.leaf g))) (hs : AllQuestAxStruct sig ax s) :
    AllQuestAxStruct sig ax (M.fillStruct s) := by
  induction M with
  | hole => exact hs | leaf _ => simpa using hM
  | node l r ihl ihr =>
    rw [MultiHoleCtx.fill_node, AllQuestAx.node_iff] at hM; simp [ihl hM.1, ihr hM.2]
private theorem allQuestAxStruct_of_idem {Γ' : Struct (ClassForm I At)} {i : I}
    (hIdem : upsetClassicalStruct sig i Γ' = some Γ') {M : MultiHoleCtx (ClassForm I At)}
    {F : ClassForm I At} {ax : SubexpAxiom}
    (hQ : AllQuestAx sig ax (M.fill (.leaf (.quest i F)))) :
    AllQuestAxStruct sig ax (M.fillStruct Γ') := by
  cases hH : M.hasHole with
  | false => rw [M.fillStruct_of_hasHole_eq_false hH Γ' (.leaf (.quest i F))]; simpa using hQ
  | true =>
    have hax := allQuestAx_mem_of_hasHole hH hQ; refine allQuestAxStruct_fillStruct hQ ?_
    cases Γ' with
    | none => simp
    | some _ => rw [upsetClassicalStruct_some] at hIdem; exact .of_upsetClassical hax hIdem
private theorem weaken_multiHole_tree {W₀ : BinTree (ClassForm I At)}
    (hW : AllQuestAx sig .W W₀) (M : MultiHoleCtx (ClassForm I At)) :
    ∀ {Θ : Ctx (ClassForm I At)} {T₀ : BinTree (ClassForm I At)},
      Θ.fillStruct (M.fillStruct none) = some T₀ →
      CacLLCutFree sig T₀ → CacLLCutFree sig (Θ.fill (M.fill W₀)) := by
  induction M with
  | hole => intro _ _ hΘ hT₀; exact .questW hW hΘ hT₀
  | leaf _ =>
    intro _ _ hΘ hT₀; simp only [MultiHoleCtx.fillStruct_leaf, Ctx.fillStruct_some,
      Option.some.injEq] at hΘ; exact hΘ ▸ hT₀
  | node l r ihl ihr =>
    intro Θ T₀ hΘ hT₀; simp only [MultiHoleCtx.fillStruct_node] at hΘ
    cases hr : r.fillStruct none with
    | none =>
      rw [hr, Struct.merge_none_right] at hΘ
      simpa using ihr (Θ := Θ.comp (.right (l.fill W₀) .hole)) (T₀ := Θ.fill (l.fill W₀))
        (by simp only [hr, Ctx.fillStruct_comp, Ctx.fillStruct_right, Ctx.fillStruct_hole,
          Struct.merge_none_right, Ctx.fillStruct_some]) (ihl hΘ hT₀)
    | some t₂ =>
      have h1 : CacLLCutFree sig ((Θ.comp (.left .hole t₂)).fill (l.fill W₀)) :=
        ihl (T₀ := T₀) (by cases hl : l.fillStruct none <;>
          simpa only [hl, hr, Ctx.fillStruct_comp, Ctx.fillStruct_left, Ctx.fillStruct_hole,
            Struct.merge_none_left, Struct.merge_some_some, Ctx.fillStruct_some,
            Ctx.fill_comp, Ctx.fill_left, Ctx.fill_hole] using hΘ) hT₀
      simpa using ihr (Θ := Θ.comp (.right (l.fill W₀) .hole))
        (T₀ := Θ.fill (.node (l.fill W₀) t₂)) (by simp [hr]) (by simpa using h1)
private theorem weaken_multiHole_struct {S_w : Struct (ClassForm I At)}
    (hW : AllQuestAxStruct sig .W S_w) {M : MultiHoleCtx (ClassForm I At)}
    {T₀ T₁ : BinTree (ClassForm I At)} (h₀ : M.fillStruct none = some T₀)
    (h₁ : M.fillStruct S_w = some T₁) (h : CacLLCutFree sig T₀) : CacLLCutFree sig T₁ := by
  cases S_w with
  | none => rw [h₀] at h₁; exact Option.some.inj h₁ ▸ h
  | some W₀ =>
    rw [AllQuestAxStruct.some_iff] at hW
    simp only [MultiHoleCtx.fillStruct_some, Option.some.injEq] at h₁
    exact h₁ ▸ (by simpa using weaken_multiHole_tree hW M (Θ := .hole) (by simpa using h₀) h)
private theorem upset_hole_defined_of_hasHole {m : MultiHoleCtx (ClassForm I At)}
    {j : I} {g : ClassForm I At} {Δ₀' : Struct (ClassForm I At)}
    (hm : m.hasHole = true) (hup : upsetClassical sig j (m.fill (.leaf g)) = some Δ₀') :
    ∃ ug, upsetClassical sig j (.leaf g) = some ug := by
  induction m generalizing Δ₀' with
  | hole => exact ⟨Δ₀', hup⟩ | leaf _ => cases hm
  | node l r ihl ihr =>
    rw [MultiHoleCtx.fill_node, upsetClassical_node] at hup
    cases hl : upsetClassical sig j (l.fill (.leaf g))
    · simp [hl] at hup
    · cases hr : upsetClassical sig j (r.fill (.leaf g))
      · simp [hl, hr] at hup
      · exact (Bool.or_eq_true_iff.mp hm).elim (fun hml => ihl hml hl) (fun hmr => ihr hmr hr)
private theorem lift_upset_multi (m : MultiHoleCtx (ClassForm I At)) {j : I}
    {g : ClassForm I At} {Δ₀' ug : Struct (ClassForm I At)}
    (hup : upsetClassical sig j (m.fill (.leaf g)) = some Δ₀')
    (hug : upsetClassical sig j (.leaf g) = some ug) :
    ∃ om' : Option (MultiHoleCtx (ClassForm I At)), optFillStruct om' ug = Δ₀' ∧
      ∀ s s_j : Struct (ClassForm I At), upsetClassicalStruct sig j s = some s_j →
        upsetClassicalStruct sig j (m.fillStruct s) = some (optFillStruct om' s_j) := by
  induction m generalizing Δ₀' with
  | hole =>
    simp only [MultiHoleCtx.fill_hole] at hup; rw [hug] at hup; injection hup with hEq; subst hEq
    exact ⟨some .hole, by simp [optFillStruct], fun _ _ hs => by simpa [optFillStruct] using hs⟩
  | leaf G =>
    simp only [MultiHoleCtx.fill_leaf] at hup
    obtain ⟨k, F, rfl, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := (upsetClassical_leaf_eq_some_iff G Δ₀').mp hup
    · exact ⟨some (.leaf (.quest k F)), by simp [optFillStruct],
        fun _ _ _ => by simpa [optFillStruct] using hup⟩
    · exact ⟨none, by simp [optFillStruct], fun _ _ _ => by simpa [optFillStruct] using hup⟩
  | node l r ihl ihr =>
    rw [MultiHoleCtx.fill_node, upsetClassical_node] at hup
    cases hl : upsetClassical sig j (l.fill (.leaf g)) with
    | none => simp [hl] at hup
    | some s₁ =>
      cases hr : upsetClassical sig j (r.fill (.leaf g)) with
      | none => simp [hl, hr] at hup
      | some s₂ =>
        have hΔ : Struct.merge s₁ s₂ = Δ₀' := by simpa [hl, hr, Option.map₂] using hup
        subst hΔ; obtain ⟨om₁, h₁, hs₁⟩ := ihl hl; obtain ⟨om₂, h₂, hs₂⟩ := ihr hr
        exact ⟨optMerge om₁ om₂, by simp [h₁, h₂],
          fun s s_j hs => by simp [MultiHoleCtx.fillStruct_node, hs₁ s s_j hs, hs₂ s s_j hs]⟩
private theorem upsetClassicalStruct_of_idem_of_le {Γ' : Struct (ClassForm I At)} {i j : I}
    (hIdem : upsetClassicalStruct sig i Γ' = some Γ') (hji : j ≤ i) :
    upsetClassicalStruct sig j Γ' = some Γ' := by
  cases Γ' with
  | none => simp
  | some G₀ =>
    rw [upsetClassicalStruct_some] at hIdem ⊢
    exact upsetClassical_of_forall_mem_leaves fun G hG =>
      let ⟨k, F, hEq, hik⟩ := AllQuestAx.of_mem_upsetClassical hIdem (by simpa using hG)
      ⟨k, F, hEq, le_trans hji hik⟩
private theorem exists_upsetClassicalStruct_of_idem_of_mem_W {Γ' : Struct (ClassForm I At)}
    {i : I} (hIdem : upsetClassicalStruct sig i Γ' = some Γ') (hWi : SubexpAxiom.W ∈ sig.f i)
    (j : I) : ∃ Γ_j : Struct (ClassForm I At),
      upsetClassicalStruct sig j Γ' = some Γ_j ∧ AllQuestAxStruct sig .W Γ_j := by
  cases Γ' with
  | none => exact ⟨none, by simp, by simp⟩
  | some G₀ =>
    rw [upsetClassicalStruct_some] at hIdem ⊢
    have hleaves : ∀ G ∈ G₀.leaves, ∃ k F, G = .quest k F ∧ SubexpAxiom.W ∈ sig.f k := fun G hG =>
      let ⟨k, F, hEq, hik⟩ := AllQuestAx.of_mem_upsetClassical hIdem (by simpa using hG)
      ⟨k, F, hEq, sig.mono hik hWi⟩
    clear hIdem hWi; induction G₀ with
    | leaf G =>
      obtain ⟨k, F, rfl, hWk⟩ := hleaves G (by simp)
      by_cases hjk : j ≤ k
      · exact ⟨some (.leaf (.quest k F)), upsetClassical_leaf_quest_of_le F hjk, by simpa using hWk⟩
      · exact ⟨none, upsetClassical_leaf_quest_of_not_le_of_mem F hjk hWk, by simp⟩
    | node l r ihl ihr =>
      obtain ⟨s₁, hs₁, hW₁⟩ := ihl (fun G hG => hleaves G (by simp [hG]))
      obtain ⟨s₂, hs₂, hW₂⟩ := ihr (fun G hG => hleaves G (by simp [hG]))
      exact ⟨Struct.merge s₁ s₂, by simp [hs₁, hs₂], by simp [hW₁, hW₂]⟩
private theorem merge_assoc1_cutFree {s₁ s₂ s₃ sG : Struct (ClassForm I At)}
    {Ξ₀ : BinTree (ClassForm I At)} (haxG : AllQuestAxStruct sig .A1 sG)
    (h₀ : Struct.merge (Struct.merge s₁ (Struct.merge s₂ s₃)) sG = some Ξ₀)
    (hCF : ∀ Ξ', Struct.merge (Struct.merge (Struct.merge s₁ s₂) s₃) sG = some Ξ' →
      CacLLCutFree sig Ξ') : CacLLCutFree sig Ξ₀ := by
  cases s₁ <;> cases s₂ <;> cases s₃ <;> cases sG
  all_goals simp only [Struct.merge_none_left, Struct.merge_none_right, Struct.merge_some_some,
    Option.some.injEq] at h₀ hCF
  · cases h₀
  all_goals subst h₀
  all_goals first
    | exact hCF _ rfl | exact .assoc2 (hCF _ rfl)
    | (rw [AllQuestAxStruct.some_iff] at haxG; exact .questA1 haxG (hCF _ rfl))
private theorem merge_assoc2_cutFree {s₁ s₂ s₃ sG : Struct (ClassForm I At)}
    {Ξ₀ : BinTree (ClassForm I At)} (haxG : AllQuestAxStruct sig .A2 sG)
    (h₀ : Struct.merge (Struct.merge (Struct.merge s₁ s₂) s₃) sG = some Ξ₀)
    (hCF : ∀ Ξ', Struct.merge (Struct.merge s₁ (Struct.merge s₂ s₃)) sG = some Ξ' →
      CacLLCutFree sig Ξ') : CacLLCutFree sig Ξ₀ := by
  cases s₁ <;> cases s₂ <;> cases s₃ <;> cases sG
  all_goals simp only [Struct.merge_none_left, Struct.merge_none_right, Struct.merge_some_some,
    Option.some.injEq] at h₀ hCF
  · cases h₀
  all_goals subst h₀
  all_goals first
    | exact hCF _ rfl | exact .assoc1 (hCF _ rfl)
    | (rw [AllQuestAxStruct.some_iff] at haxG; exact .questA2 haxG (hCF _ rfl))
private theorem merge_exch_cutFree {s₁ s₂ sG : Struct (ClassForm I At)}
    {Ξ₀ : BinTree (ClassForm I At)} (haxG : AllQuestAxStruct sig .E sG)
    (h₀ : Struct.merge (Struct.merge s₁ s₂) sG = some Ξ₀)
    (hCF : ∀ Ξ', Struct.merge (Struct.merge s₂ s₁) sG = some Ξ' →
      CacLLCutFree sig Ξ') : CacLLCutFree sig Ξ₀ := by
  cases s₁ <;> cases s₂ <;> cases sG
  all_goals simp only [Struct.merge_none_left, Struct.merge_none_right, Struct.merge_some_some,
    Option.some.injEq] at h₀ hCF
  · cases h₀
  all_goals subst h₀
  all_goals first
    | exact hCF _ rfl | exact .exch (hCF _ rfl)
    | (rw [AllQuestAxStruct.some_iff] at haxG; exact .questE haxG (hCF _ rfl))
private theorem prom_multicut_prom_step {A B : ClassForm I At} {i j : I}
    {Γ' Δ₀ Δ₀' : Struct (ClassForm I At)} {n₂ : ℕ} {M₀ : MultiHoleCtx (ClassForm I At)}
    {Ξ₀ : BinTree (ClassForm I At)} (hIdem : upsetClassicalStruct sig i Γ' = some Γ')
    (ih' : ∀ {M' : MultiHoleCtx (ClassForm I At)} {Ξ' : BinTree (ClassForm I At)},
      CacLLDepth sig n₂ (M'.fill (.leaf (.quest i A.neg))) →
      M'.fillStruct Γ' = some Ξ' → CacLLCutFree sig Ξ')
    (hR₀ : M₀.fill (.leaf (.quest i A.neg)) = Struct.mergeRight Δ₀ (.leaf (.bang j B)))
    (hM₀Ξ : M₀.fillStruct Γ' = some Ξ₀) (hup : upsetClassicalStruct sig j Δ₀ = some Δ₀')
    (hp : CacLLDepth sig n₂ (Struct.mergeRight Δ₀' (.leaf B))) : CacLLCutFree sig Ξ₀ := by
  obtain ⟨om, rfl, hom⟩ := decomp_mergeRight_leaf (by simp) hR₀
  simp only [withRight_fillStruct, Option.some.injEq] at hM₀Ξ; subst hM₀Ξ
  cases om with
  | none => subst hom; simp only [optFillStruct, Option.bind_none]; exact .prom hup hp.toCutFree
  | some m =>
    simp only [optFill, Option.map_some] at hom; subst hom
    simp only [optFillStruct, Option.bind_some]
    cases hmH : m.hasHole with
    | false =>
      rw [m.fillStruct_of_hasHole_eq_false hmH Γ' (.leaf (.quest i A.neg))]
      exact .prom hup hp.toCutFree
    | true =>
      rw [upsetClassicalStruct_some] at hup
      obtain ⟨ug, hug⟩ := upset_hole_defined_of_hasHole hmH hup
      obtain ⟨om', hom', hup'⟩ := lift_upset_multi m hup hug
      obtain ⟨_, _, hEq, ⟨hji, rfl⟩ | ⟨_, hW, rfl⟩⟩ := (upsetClassical_leaf_eq_some_iff _ _).mp hug
      · cases hEq; rw [optFillStruct_some] at hom'
        exact .prom (hup' Γ' Γ' (upsetClassicalStruct_of_idem_of_le hIdem hji))
          (ih' (M' := withRight om' B) (by simpa [hom'] using hp) (by simp))
      · cases hEq
        obtain ⟨Γ_j, hjΓ, hWj⟩ := exists_upsetClassicalStruct_of_idem_of_mem_W hIdem hW j
        exact .prom (hup' Γ' Γ_j hjΓ) (weaken_multiHole_struct hWj (M := withRight om' B)
          (T₁ := Struct.mergeRight (optFillStruct om' Γ_j) (.leaf B))
          (by simp [hom']) (by simp) hp.toCutFree)
private theorem decomp_fixed_leaf {α : Type*} {M₀ : MultiHoleCtx α} {g P : α} {Θ : Ctx α}
    {s : Struct α} {Ξ₀ : BinTree α} (hne : g ≠ P)
    (hR₀ : M₀.fill (.leaf g) = Θ.fill (.leaf P)) (hM₀Ξ : M₀.fillStruct s = some Ξ₀) :
    ∃ C : MultiCtx1 α, Ξ₀ = (C.evalCtx s).fill (.leaf P) ∧ C.evalCtx (some (.leaf g)) = Θ ∧
      ∀ t : BinTree α, (C.toMulti (MultiHoleCtx.ofTree t)).fill (.leaf g) = Θ.fill t ∧
        (C.toMulti (MultiHoleCtx.ofTree t)).fillStruct s = some ((C.evalCtx s).fill t) := by
  obtain ⟨C, M_P, rfl, hP, hCe⟩ := MultiCtx1.decomp_ctx hR₀.symm
  rcases MultiHoleCtx.fill_eq_leaf_iff.mp hP.symm with ⟨_, hEq⟩ | rfl
  · exact absurd hEq hne
  · simp only [MultiCtx1.toMulti_fillStruct, MultiHoleCtx.fillStruct_leaf,
      Ctx.fillStruct_some, Option.some.injEq] at hM₀Ξ
    exact ⟨C, hM₀Ξ.symm, hCe, fun t =>
      ⟨by simp [MultiCtx1.toMulti_fill, hCe], by simp [MultiCtx1.toMulti_fillStruct]⟩⟩
private theorem decomp_erase_prem {A : ClassForm I At} {i : I} {Γ' : Struct (ClassForm I At)}
    {n₂ : ℕ} {C : MultiCtx1 (ClassForm I At)} {Θ : Ctx (ClassForm I At)}
    {Γ₀' : BinTree (ClassForm I At)} (hPremL : CacLLCutFree sig (Struct.mergeRight Γ' (.leaf A)))
    (ih' : ∀ {M' : MultiHoleCtx (ClassForm I At)} {Ξ' : BinTree (ClassForm I At)},
      CacLLDepth sig n₂ (M'.fill (.leaf (.quest i A.neg))) →
      M'.fillStruct Γ' = some Ξ' → CacLLCutFree sig Ξ')
    (hCe : C.evalCtx (some (.leaf (.quest i A.neg))) = Θ)
    (hΘ : Θ.fillStruct none = some Γ₀') (hp : CacLLDepth sig n₂ Γ₀') :
    ∃ Ξ' : BinTree (ClassForm I At),
      (C.evalCtx Γ').fillStruct none = some Ξ' ∧ CacLLCutFree sig Ξ' := by
  have hCne : C ≠ .focus := by rintro rfl; simp [← hCe, MultiCtx1.evalCtx] at hΘ
  obtain ⟨M_rem, hrem⟩ := MultiCtx1.dropFocus_spec hCne
  have hremFill : M_rem.fill (.leaf (.quest i A.neg)) = Γ₀' := by
    have h := hrem (some (.leaf (.quest i A.neg)))
    rw [MultiHoleCtx.fillStruct_some, hCe, hΘ] at h; exact Option.some.inj h
  obtain ⟨Ξ', hΞ'⟩ := exists_fillStruct_of_prom hPremL (hremFill ▸ hp.toCutFree)
  exact ⟨Ξ', (hrem Γ').symm.trans hΞ', ih' (hremFill.symm ▸ hp) hΞ'⟩
private theorem prom_multicut_depth {A : ClassForm I At}
    (hCutA : ∀ {P Q : Struct (ClassForm I At)} {R : BinTree (ClassForm I At)},
      Struct.merge P Q = some R → CacLLCutFree sig (Struct.mergeRight P (.leaf A)) →
      CacLLCutFree sig (Struct.mergeLeft (.leaf A.neg) Q) → CacLLCutFree sig R)
    {i : I} {Γ' : Struct (ClassForm I At)} (hIdem : upsetClassicalStruct sig i Γ' = some Γ')
    (hPremL : CacLLCutFree sig (Struct.mergeRight Γ' (.leaf A))) :
    ∀ (d₂ : ℕ) {M : MultiHoleCtx (ClassForm I At)} {Ξ : BinTree (ClassForm I At)},
      CacLLDepth sig d₂ (M.fill (.leaf (.quest i A.neg))) →
      M.fillStruct Γ' = some Ξ → CacLLCutFree sig Ξ := by
  intro d₂; induction d₂ using Nat.strong_induction_on with
  | ind d₂ ih =>
    intro M Ξ hd₂ hMΞ; cases d₂ with
    | zero => exact False.elim (CacLLDepth.zero _ hd₂)
    | succ n₂ =>
      obtain ⟨R₀, hEq, hRule⟩ := (CacLLDepth.succ_iff n₂ _).mp hd₂
      obtain ⟨M₀, rfl, hM₀Eq⟩ := lift_structEquiv_multiHole hEq
      have hEqOpt := hM₀Eq Γ'; rw [hMΞ] at hEqOpt
      cases hM₀Ξ : M₀.fillStruct Γ' with
      | none => rw [hM₀Ξ] at hEqOpt; exact False.elim (StructEquivOpt.some_none Ξ hEqOpt)
      | some Ξ₀ =>
        rw [hM₀Ξ, StructEquivOpt.some_some_iff] at hEqOpt
        suffices hΞ₀ : CacLLCutFree sig Ξ₀ from hΞ₀.of_structEquiv hEqOpt.symm
        clear hEq hM₀Eq hMΞ hEqOpt M Ξ hd₂
        have ih' : ∀ {M' : MultiHoleCtx (ClassForm I At)} {Ξ' : BinTree (ClassForm I At)},
            CacLLDepth sig n₂ (M'.fill (.leaf (.quest i A.neg))) →
            M'.fillStruct Γ' = some Ξ' → CacLLCutFree sig Ξ' :=
          fun hd hfs => ih n₂ (Nat.lt_succ_self n₂) hd hfs
        generalize hR₀ : M₀.fill (.leaf (.quest i A.neg)) = R₀ at hRule
        cases hRule with
        | init B =>
          obtain ⟨m₁, m₂, rfl, hm₁, hm₂⟩ := MultiHoleCtx.fill_eq_node_iff.mp hR₀
          rcases MultiHoleCtx.fill_eq_leaf_iff.mp hm₁ with ⟨rfl, rfl⟩ | rfl <;>
            rcases MultiHoleCtx.fill_eq_leaf_iff.mp hm₂ with ⟨rfl, hEq⟩ | rfl
          · simp at hEq
          · simp only [MultiHoleCtx.fillStruct_node, MultiHoleCtx.fillStruct_hole,
              MultiHoleCtx.fillStruct_leaf, ClassForm.neg_quest, ClassForm.neg_neg,
              ← Struct.some_mergeRight, Option.some.injEq] at hM₀Ξ
            exact hM₀Ξ ▸ .prom hIdem hPremL
          · have hB : B = .bang i A := by simpa using (congrArg ClassForm.neg hEq).symm
            subst hB; simp only [MultiHoleCtx.fillStruct_node, MultiHoleCtx.fillStruct_leaf,
              MultiHoleCtx.fillStruct_hole, ← Struct.some_mergeLeft, Option.some.injEq] at hM₀Ξ
            exact hM₀Ξ ▸ (CacLLCutFree.prom hIdem hPremL).of_structEquiv
              (structEquiv_mergeLeft_mergeRight _ _).symm
          · simp only [MultiHoleCtx.fillStruct_node, MultiHoleCtx.fillStruct_leaf,
              Struct.merge_some_some, Option.some.injEq] at hM₀Ξ; exact hM₀Ξ ▸ .init B
        | one =>
          rcases MultiHoleCtx.fill_eq_leaf_iff.mp hR₀ with ⟨_, h⟩ | rfl
          · cases h
          · simp only [MultiHoleCtx.fillStruct_leaf, Option.some.injEq] at hM₀Ξ; exact hM₀Ξ ▸ .one
        | top _ =>
          obtain ⟨C, rfl, _, _⟩ := decomp_fixed_leaf (by simp) hR₀ hM₀Ξ; exact .top (C.evalCtx Γ')
        | bot hΘ hp =>
          obtain ⟨C, rfl, hCe, _⟩ := decomp_fixed_leaf (by simp) hR₀ hM₀Ξ
          obtain ⟨Ξ', hΞ', hCF'⟩ := decomp_erase_prem hPremL ih' hCe hΘ hp; exact .bot hΞ' hCF'
        | parr _ F G hp =>
          obtain ⟨C, rfl, _, hQ⟩ := decomp_fixed_leaf (by simp) hR₀ hM₀Ξ
          exact .parr _ F G (ih' ((hQ (.node (.leaf F) (.leaf G))).1.symm ▸ hp) (hQ _).2)
        | tensor _ _ F G hp₁ hp₂ =>
          obtain ⟨om, rfl, hom⟩ := decomp_mergeRight_leaf (by simp) hR₀
          obtain ⟨om₁, om₂, h₁, h₂, hm⟩ := split_optMulti hom
          simp only [withRight_fillStruct, hm Γ', Option.some.injEq] at hM₀Ξ
          exact hM₀Ξ ▸ .tensor _ _ F G
            (ih' (M' := withRight om₁ G) (by simpa [h₁] using hp₁) (by simp))
            (ih' (M' := withRight om₂ F) (by simpa [h₂] using hp₂) (by simp))
        | oplus1 _ F₁ F₂ hp =>
          obtain ⟨C, rfl, _, hQ⟩ := decomp_fixed_leaf (by simp) hR₀ hM₀Ξ
          exact .oplus1 _ F₁ F₂ (ih' ((hQ (.leaf F₁)).1.symm ▸ hp) (hQ _).2)
        | oplus2 _ F₁ F₂ hp =>
          obtain ⟨C, rfl, _, hQ⟩ := decomp_fixed_leaf (by simp) hR₀ hM₀Ξ
          exact .oplus2 _ F₁ F₂ (ih' ((hQ (.leaf F₂)).1.symm ▸ hp) (hQ _).2)
        | amp _ F₁ F₂ hp₁ hp₂ =>
          obtain ⟨C, rfl, _, hQ⟩ := decomp_fixed_leaf (by simp) hR₀ hM₀Ξ
          exact .amp _ F₁ F₂ (ih' ((hQ (.leaf F₁)).1.symm ▸ hp₁) (hQ _).2)
            (ih' ((hQ (.leaf F₂)).1.symm ▸ hp₂) (hQ _).2)
        | prom hup hp => exact prom_multicut_prom_step hIdem ih' hR₀ hM₀Ξ hup hp
        | der _ k F hp =>
          obtain ⟨C, M_P, rfl, hP, hCe⟩ := MultiCtx1.decomp_ctx hR₀.symm
          rcases MultiHoleCtx.fill_eq_leaf_iff.mp hP.symm with ⟨rfl, hEq⟩ | rfl
          · cases hEq
            have hDer' : CacLLCutFree sig ((C.evalCtx Γ').fill (.leaf A.neg)) :=
              ih' (M' := C.toMulti (.leaf A.neg)) (by simpa [MultiCtx1.toMulti_fill, hCe] using hp)
                (by simp [MultiCtx1.toMulti_fillStruct])
            rw [MultiCtx1.toMulti_fillStruct, MultiHoleCtx.fillStruct_hole] at hM₀Ξ
            have hEqM := structEquivOpt_merge_designateRev Γ' (C.evalCtx Γ'); rw [hM₀Ξ] at hEqM
            cases hm : Struct.merge Γ' (designateRev (C.evalCtx Γ')) with
            | none => rw [hm] at hEqM; exact False.elim (StructEquivOpt.none_some _ hEqM)
            | some R' =>
              rw [hm, StructEquivOpt.some_some_iff] at hEqM
              exact (hCutA hm hPremL
                (hDer'.of_structEquiv (designateRev_correct _ _).symm)).of_structEquiv hEqM
          · simp only [MultiCtx1.toMulti_fillStruct, MultiHoleCtx.fillStruct_leaf,
              Ctx.fillStruct_some, Option.some.injEq] at hM₀Ξ
            exact hM₀Ξ ▸ .der (C.evalCtx Γ') k F (ih' (M' := C.toMulti (.leaf F))
              (by simpa [MultiCtx1.toMulti_fill, hCe] using hp)
              (by simp [MultiCtx1.toMulti_fillStruct]))
        | questA1 hax hp =>
          obtain ⟨ml, mG, rfl, hml, rfl⟩ := MultiHoleCtx.fill_eq_node_iff.mp hR₀
          obtain ⟨m₁, m₂₃, rfl, rfl, hm₂₃⟩ := MultiHoleCtx.fill_eq_node_iff.mp hml
          obtain ⟨m₂, m₃, rfl, rfl, rfl⟩ := MultiHoleCtx.fill_eq_node_iff.mp hm₂₃
          simp only [MultiHoleCtx.fillStruct_node] at hM₀Ξ
          exact merge_assoc1_cutFree (allQuestAxStruct_of_idem hIdem hax) hM₀Ξ fun _ hΞ' =>
            ih' (M' := .node (.node (.node m₁ m₂) m₃) mG) (by simpa using hp) (by simpa using hΞ')
        | questA2 hax hp =>
          obtain ⟨ml, mG, rfl, hml, rfl⟩ := MultiHoleCtx.fill_eq_node_iff.mp hR₀
          obtain ⟨m₁₂, m₃, rfl, hm₁₂, rfl⟩ := MultiHoleCtx.fill_eq_node_iff.mp hml
          obtain ⟨m₁, m₂, rfl, rfl, rfl⟩ := MultiHoleCtx.fill_eq_node_iff.mp hm₁₂
          simp only [MultiHoleCtx.fillStruct_node] at hM₀Ξ
          exact merge_assoc2_cutFree (allQuestAxStruct_of_idem hIdem hax) hM₀Ξ fun _ hΞ' =>
            ih' (M' := .node (.node m₁ (.node m₂ m₃)) mG) (by simpa using hp) (by simpa using hΞ')
        | questE hax hp =>
          obtain ⟨ml, mG, rfl, hml, rfl⟩ := MultiHoleCtx.fill_eq_node_iff.mp hR₀
          obtain ⟨m₁, m₂, rfl, rfl, rfl⟩ := MultiHoleCtx.fill_eq_node_iff.mp hml
          simp only [MultiHoleCtx.fillStruct_node] at hM₀Ξ
          exact merge_exch_cutFree (allQuestAxStruct_of_idem hIdem hax) hM₀Ξ fun _ hΞ' =>
            ih' (M' := .node (.node m₂ m₁) mG) (by simpa using hp) (by simpa using hΞ')
        | questW hax hΘ hp =>
          obtain ⟨C, M_Δ, rfl, rfl, hCe⟩ := MultiCtx1.decomp_ctx hR₀.symm
          obtain ⟨Ξ', hΞ', hCF'⟩ := decomp_erase_prem hPremL ih' hCe hΘ hp
          have haxΔ := allQuestAxStruct_of_idem hIdem hax
          rw [MultiCtx1.toMulti_fillStruct] at hM₀Ξ
          cases hMΔ : M_Δ.fillStruct Γ' with
          | none => rw [hMΔ, hΞ'] at hM₀Ξ; exact Option.some.inj hM₀Ξ ▸ hCF'
          | some Δ' =>
            rw [hMΔ, Ctx.fillStruct_some, Option.some.injEq] at hM₀Ξ
            rw [hMΔ, AllQuestAxStruct.some_iff] at haxΔ; exact hM₀Ξ ▸ .questW haxΔ hΞ' hCF'
        | questC hKeep hax hPlug hp =>
          rw [← hR₀] at hPlug
          obtain ⟨M_Δ, M_both, rfl, hBothFill, hNone, hSome⟩ := questC_multiHole_data hKeep hPlug
          have haxΔ := allQuestAxStruct_of_idem hIdem hax
          cases hMΔ : M_Δ.fillStruct Γ' with
          | none => exact ih' (hBothFill.symm ▸ hp) ((hNone Γ' hMΔ).trans hM₀Ξ)
          | some Δ' =>
            obtain ⟨K', hK'Keep, hK'Plug, hK'Both⟩ := hSome Γ' Δ' hMΔ
            rw [hMΔ, AllQuestAxStruct.some_iff] at haxΔ
            exact .questC hK'Keep haxΔ (hK'Plug.trans hM₀Ξ) (ih' (hBothFill.symm ▸ hp) hK'Both.symm)

/-- Promotion multicut (`mix`) admissibility: assuming single-cut admissibility for `A`, if
`Γ'` is invariant under `upsetClassicalStruct sig i`, `(Γ', A)` is cut-free derivable, and
`M{?^i A⊥}` is cut-free derivable, then substituting `Γ'` into all holes of `M` yields a non-empty
cut-free derivable sequent `Ξ`. -/
theorem prom_multicut {A : ClassForm I At}
    (hCutA : ∀ {P Q : Struct (ClassForm I At)} {R : BinTree (ClassForm I At)},
      Struct.merge P Q = some R → CacLLCutFree sig (Struct.mergeRight P (.leaf A)) →
      CacLLCutFree sig (Struct.mergeLeft (.leaf A.neg) Q) → CacLLCutFree sig R)
    {i : I} {Γ' : Struct (ClassForm I At)} (hIdem : upsetClassicalStruct sig i Γ' = some Γ')
    (hPremL : CacLLCutFree sig (Struct.mergeRight Γ' (.leaf A)))
    {M : MultiHoleCtx (ClassForm I At)}
    (hPremR : CacLLCutFree sig (M.fill (.leaf (.quest i A.neg)))) :
    ∃ Ξ : BinTree (ClassForm I At), M.fillStruct Γ' = some Ξ ∧ CacLLCutFree sig Ξ := by
  obtain ⟨Ξ, hΞ⟩ := exists_fillStruct_of_prom hPremL hPremR
  obtain ⟨d₂, hd₂⟩ := hPremR.exists_depth
  exact ⟨Ξ, hΞ, prom_multicut_depth hCutA hIdem hPremL d₂ hd₂ hΞ⟩

end PromMulticut

/-! ### Single-Cut Admissibility and Syntactic Cut Elimination -/

section SingleCut

variable {I At : Type*} [Preorder I] {sig : SDML I}

private theorem Ctx.fill_eq_leaf_iff {α : Type*} {c : Ctx α} {a b : α} :
    c.fill (.leaf a) = .leaf b ↔ c = .hole ∧ a = b := by cases c <;> simp
private theorem Ctx.fill_eq_node_iff {α : Type*} {c : Ctx α} {a : α} {t₁ t₂ : BinTree α} :
    c.fill (.leaf a) = .node t₁ t₂ ↔ (∃ c₁, c = .left c₁ t₂ ∧ c₁.fill (.leaf a) = t₁) ∨
      (∃ c₂, c = .right t₁ c₂ ∧ c₂.fill (.leaf a) = t₂) := by
  cases c with
  | hole => simp
  | left c₁ r =>
    simp only [Ctx.fill_left, BinTree.node.injEq, Ctx.left.injEq, reduceCtorEq, false_and,
      exists_false, or_false]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨c₁, ⟨rfl, h₂⟩, h₁⟩, fun ⟨_, ⟨rfl, h₂⟩, h₁⟩ => ⟨h₁, h₂⟩⟩
  | right l c₂ =>
    simp only [Ctx.fill_right, BinTree.node.injEq, Ctx.right.injEq, reduceCtorEq, false_and,
      exists_false, false_or]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨c₂, ⟨h₁, rfl⟩, h₂⟩, fun ⟨_, ⟨h₁, rfl⟩, h₂⟩ => ⟨h₁, h₂⟩⟩
private theorem lift_structStep_ctx_aux {α : Type*} (c : Ctx α) {a : α} {t u : BinTree α}
    (ht : c.fill (.leaf a) = t) (hs : StructStep t u) :
    ∃ c' : Ctx α, u = c'.fill (.leaf a) ∧ CtxEquiv c c' := by
  cases hs with
  | exch Γ Δ =>
    rcases Ctx.fill_eq_node_iff.mp ht with ⟨c₁, rfl, rfl⟩ | ⟨c₂, rfl, rfl⟩
    · exact ⟨.right Γ c₁, by simp, .exch_left c₁ Γ⟩
    · exact ⟨.left c₂ Δ, by simp, .symm (.exch_left c₂ Δ)⟩
  | assoc1 Γ Δ Ψ =>
    rcases Ctx.fill_eq_node_iff.mp ht with ⟨c₁, rfl, rfl⟩ | ⟨c', rfl, hc'⟩
    · exact ⟨.left (.left c₁ Δ) Ψ, by simp, .assoc_left c₁ Δ Ψ⟩
    · rcases Ctx.fill_eq_node_iff.mp hc' with ⟨c₂, rfl, rfl⟩ | ⟨c₂, rfl, rfl⟩
      · exact ⟨.left (.right Γ c₂) Ψ, by simp, .assoc_mid Γ c₂ Ψ⟩
      · exact ⟨.right (.node Γ Δ) c₂, by simp, .assoc_right Γ Δ c₂⟩
  | assoc2 Γ Δ Ψ =>
    rcases Ctx.fill_eq_node_iff.mp ht with ⟨c', rfl, hc'⟩ | ⟨c₂, rfl, rfl⟩
    · rcases Ctx.fill_eq_node_iff.mp hc' with ⟨c₁, rfl, rfl⟩ | ⟨c₁, rfl, rfl⟩
      · exact ⟨.left c₁ (.node Δ Ψ), by simp, .symm (.assoc_left c₁ Δ Ψ)⟩
      · exact ⟨.right Γ (.left c₁ Ψ), by simp, .symm (.assoc_mid Γ c₁ Ψ)⟩
    · exact ⟨.right Γ (.right Δ c₂), by simp, .symm (.assoc_right Γ Δ c₂)⟩
private theorem lift_structEquiv_mergeRight {α : Type*} {Γ : Struct α} {a : α} {L₀ : BinTree α}
    (hEq : StructEquiv L₀ (Struct.mergeRight Γ (.leaf a))) :
    ∃ Θ_L : Ctx α, L₀ = Θ_L.fill (.leaf a) ∧ designate Θ_L = Γ := by
  let c₀ : Ctx α := Γ.elim .hole fun G => .right G .hole
  have hc₀ : c₀.fill (.leaf a) = Struct.mergeRight Γ (.leaf a) := by cases Γ <;> simp [c₀]
  have hd₀ : designate c₀ = Γ := by cases Γ <;> simp [c₀]
  have hrt := (structEquiv_iff_reflTransGen_step _ _).mp (hc₀ ▸ hEq.symm); clear hEq hc₀
  have haux : ∃ Θ_L : Ctx α, L₀ = Θ_L.fill (.leaf a) ∧ CtxEquiv c₀ Θ_L := by
    induction hrt with
    | refl => exact ⟨c₀, rfl, .refl c₀⟩
    | tail _ hs ih =>
      obtain ⟨cm, rfl, hcm⟩ := ih; obtain ⟨c', rfl, hc'⟩ := lift_structStep_ctx_aux cm rfl hs
      exact ⟨c', rfl, hcm.trans hc'⟩
  obtain ⟨Θ_L, hL₀, hce⟩ := haux
  exact ⟨Θ_L, hL₀, (designate_eq_of_ctxEquiv hce).symm.trans hd₀⟩
private def Ctx2.compOuter {α : Type*} (o : Ctx α) : Ctx2 α → Ctx2 α
  | .leftRight outer c₁ c₂ => .leftRight (o.comp outer) c₁ c₂
  | .rightLeft outer c₂ c₁ => .rightLeft (o.comp outer) c₂ c₁
@[simp] private theorem Ctx2.compOuter_fill1 {α : Type*} (o : Ctx α) (x : Ctx2 α) (t : BinTree α) :
    (x.compOuter o).fill1 t = o.comp (x.fill1 t) := by
  cases x <;> simp [Ctx2.compOuter, Ctx.comp_assoc]
@[simp] private theorem Ctx2.compOuter_fill2 {α : Type*} (o : Ctx α) (x : Ctx2 α) (u : BinTree α) :
    (x.compOuter o).fill2 u = o.comp (x.fill2 u) := by
  cases x <;> simp [Ctx2.compOuter, Ctx.comp_assoc]
private theorem ctx2_fill1_fillStruct {α : Type*} (x : Ctx2 α) (t : BinTree α) (s : Struct α) :
    (x.fill1 t).fillStruct s = some ((x.fill2Struct s).fill t) := by
  cases s with | none => exact x.fillStruct_none_fill1 t | some _ => simp [Ctx2.fill1_fill2]
private theorem ctx2_fill1Struct_none_fillStruct {α : Type*} (x : Ctx2 α) (s : Struct α) :
    (x.fill1Struct none).fillStruct s = (x.fill2Struct s).fillStruct none := by
  cases s with
  | some _ => simp
  | none =>
    cases x with
    | leftRight outer c₁ c₂ | rightLeft outer c₂ c₁ =>
      cases h₁ : c₁.fillStruct none <;> cases h₂ : c₂.fillStruct none <;>
        simp only [Ctx2.fill1Struct_leftRight, Ctx2.fill2Struct_leftRight,
          Ctx2.fill1Struct_rightLeft, Ctx2.fill2Struct_rightLeft, Ctx.fillStruct_comp,
          Ctx.fillStruct_left, Ctx.fillStruct_right, Ctx.fillStruct_some, h₁, h₂,
          Struct.merge_none_left, Struct.merge_none_right, Struct.merge_some_some]
private theorem decomp_two_ctx {α : Type*} {Θ₁ Θ₂ : Ctx α} {P : BinTree α} {a : α}
    (h : Θ₁.fill P = Θ₂.fill (.leaf a)) :
    (∃ c_P : Ctx α, P = c_P.fill (.leaf a) ∧ Θ₂ = Θ₁.comp c_P) ∨
      (∃ x : Ctx2 α, x.fill1 P = Θ₂ ∧ x.fill2 (.leaf a) = Θ₁) := by
  induction Θ₁ generalizing Θ₂ with
  | hole => exact Or.inl ⟨Θ₂, by simpa using h, by simp⟩
  | left c₁ r₁ ih =>
    rw [Ctx.fill_left] at h
    rcases Ctx.fill_eq_node_iff.mp h.symm with ⟨c₂, rfl, hc⟩ | ⟨c₂, rfl, rfl⟩
    · rcases ih hc.symm with ⟨c_P, hP, rfl⟩ | ⟨x, rfl, rfl⟩
      · exact Or.inl ⟨c_P, hP, by simp⟩
      · exact Or.inr ⟨x.compOuter (.left .hole r₁), by simp, by simp⟩
    · exact Or.inr ⟨.leftRight .hole c₁ c₂, by simp, by simp⟩
  | right l₁ c₁ ih =>
    rw [Ctx.fill_right] at h
    rcases Ctx.fill_eq_node_iff.mp h.symm with ⟨c₂, rfl, rfl⟩ | ⟨c₂, rfl, hc⟩
    · exact Or.inr ⟨.rightLeft .hole c₂ c₁, by simp, by simp⟩
    · rcases ih hc.symm with ⟨c_P, hP, rfl⟩ | ⟨x, rfl, rfl⟩
      · exact Or.inl ⟨c_P, hP, by simp⟩
      · exact Or.inr ⟨x.compOuter (.right l₁ .hole), by simp, by simp⟩
private theorem decomp_leaf_ctx {α : Type*} {Θ₁ Θ₂ : Ctx α} {p a : α} {s : Struct α}
    {Ξ₀ : BinTree α} (h : Θ₁.fill (.leaf p) = Θ₂.fill (.leaf a)) (hs : Θ₂.fillStruct s = some Ξ₀) :
    (p = a ∧ Θ₂ = Θ₁) ∨ ∃ x : Ctx2 α, x.fill1 (.leaf p) = Θ₂ ∧ x.fill2 (.leaf a) = Θ₁ ∧
      Ξ₀ = (x.fill2Struct s).fill (.leaf p) := by
  rcases decomp_two_ctx h with ⟨c_P, hP, rfl⟩ | ⟨x, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Ctx.fill_eq_leaf_iff.mp hP.symm; exact Or.inl ⟨rfl, by simp⟩
  · rw [ctx2_fill1_fillStruct, Option.some.injEq] at hs; exact Or.inr ⟨x, rfl, rfl, hs.symm⟩
private theorem decomp_mergeRight_ctx {α : Type*} {Θ_L : Ctx α} {a p : α} {S Γ : Struct α}
    (hDes : designate Θ_L = Γ) (hEq : Θ_L.fill (.leaf a) = Struct.mergeRight S (.leaf p)) :
    (a = p ∧ S = Γ) ∨ ∃ c : Ctx α, Θ_L = .left c (.leaf p) ∧ S = some (c.fill (.leaf a)) := by
  cases S with
  | none =>
    rw [Struct.mergeRight_none] at hEq; obtain ⟨rfl, rfl⟩ := Ctx.fill_eq_leaf_iff.mp hEq
    simp only [designate_hole] at hDes; exact Or.inl ⟨rfl, hDes⟩
  | some tS =>
    rw [Struct.mergeRight_some] at hEq
    rcases Ctx.fill_eq_node_iff.mp hEq with ⟨c, rfl, rfl⟩ | ⟨c, rfl, hc⟩
    · exact Or.inr ⟨c, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Ctx.fill_eq_leaf_iff.mp hc
      simp only [designate_right_hole] at hDes; exact Or.inl ⟨rfl, hDes⟩
private theorem mem_leaves_ctx_fill {α : Type*} (c : Ctx α) (a : α) :
    a ∈ (c.fill (.leaf a)).leaves := by induction c <;> simp [*]
private theorem not_mem_leaves_of_allQuestAx {A : ClassForm I At} {ax : SubexpAxiom}
    {T : BinTree (ClassForm I At)} (hNotQuest : ∀ i F, A ≠ .quest i F)
    (hax : AllQuestAx sig ax T) : A ∉ T.leaves := fun hmem =>
  let ⟨i, F, hEq, _⟩ := (AllQuestAx.iff_forall_mem_leaves T).mp hax A hmem; hNotQuest i F hEq
private theorem not_mem_leaves_of_upsetClassical {A : ClassForm I At} {j : I}
    {T : BinTree (ClassForm I At)} {s : Struct (ClassForm I At)}
    (hNotQuest : ∀ i F, A ≠ .quest i F) (hup : upsetClassical sig j T = some s) :
    A ∉ T.leaves := by
  induction T generalizing s with
  | leaf G =>
    simp only [BinTree.leaves_leaf, List.mem_singleton]; rintro rfl
    obtain ⟨i, F, hEq, _⟩ := (upsetClassical_leaf_eq_some_iff A s).mp hup; exact hNotQuest i F hEq
  | node l r ihl ihr =>
    rw [upsetClassical_node] at hup
    cases hl : upsetClassical sig j l <;> cases hr : upsetClassical sig j r <;>
      simp_all [Option.map₂]
private theorem decomp_left_quest {A : ClassForm I At} {ax : SubexpAxiom}
    {Θ_L : Ctx (ClassForm I At)} {L_sub G_q : BinTree (ClassForm I At)}
    (hNotQuest : ∀ i F, A ≠ .quest i F) (hax : AllQuestAx sig ax G_q)
    (hEq : Θ_L.fill (.leaf A) = .node L_sub G_q) :
    ∃ c : Ctx (ClassForm I At), Θ_L = .left c G_q ∧ c.fill (.leaf A) = L_sub := by
  rcases Ctx.fill_eq_node_iff.mp hEq with ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩
  · exact ⟨c, rfl, hc⟩
  · exact absurd (hc ▸ mem_leaves_ctx_fill c A) (not_mem_leaves_of_allQuestAx hNotQuest hax)
private def PrincipalCase (sig : SDML I) (n : ℕ) (Γ : Struct (ClassForm I At)) :
    ClassForm I At → Prop
  | .one => Γ = none | .top => True | .bot => ∃ Γ₀, Γ = some Γ₀ ∧ CacLLDepth sig n Γ₀
  | .parr F G => CacLLDepth sig n (Struct.mergeRight Γ (.node (.leaf F) (.leaf G)))
  | .tensor F G => ∃ Γ₁ Δ₁, Struct.merge Γ₁ Δ₁ = Γ ∧
      CacLLDepth sig n (Struct.mergeRight Γ₁ (.leaf G)) ∧
      CacLLDepth sig n (Struct.mergeRight Δ₁ (.leaf F))
  | .oplus F₁ F₂ => CacLLDepth sig n (Struct.mergeRight Γ (.leaf F₁)) ∨
      CacLLDepth sig n (Struct.mergeRight Γ (.leaf F₂))
  | .amp F₁ F₂ => CacLLDepth sig n (Struct.mergeRight Γ (.leaf F₁)) ∧
      CacLLDepth sig n (Struct.mergeRight Γ (.leaf F₂))
  | .bang i F => ∃ Γ', upsetClassicalStruct sig i Γ = some Γ' ∧
      CacLLDepth sig n (Struct.mergeRight Γ' (.leaf F))
  | _ => False
private theorem disjoint_erase_cutFree {A : ClassForm I At} {n₁ d₂ : ℕ}
    {Δ : Struct (ClassForm I At)} {x : Ctx2 (ClassForm I At)} {Γ₁' : BinTree (ClassForm I At)}
    (hΘ₁ : (x.fill2 (.leaf A)).fillStruct none = some Γ₁') (hp : CacLLDepth sig n₁ Γ₁')
    (hd₂ : CacLLDepth sig d₂ (Struct.mergeRight Δ (.leaf A.neg)))
    (ih_ctx : ∀ {Θ' : Ctx (ClassForm I At)} {Ξ' : BinTree (ClassForm I At)},
      CacLLDepth sig n₁ (Θ'.fill (.leaf A)) → Θ'.fillStruct Δ = some Ξ' → CacLLCutFree sig Ξ') :
    ∃ Ξ' : BinTree (ClassForm I At),
      (x.fill2Struct Δ).fillStruct none = some Ξ' ∧ CacLLCutFree sig Ξ' := by
  rw [Ctx2.fillStruct_none_fill2, Option.some.injEq] at hΘ₁; subst hΘ₁
  cases hE : (x.fill1Struct none).fillStruct Δ with
  | some Ξ' => exact ⟨Ξ', (ctx2_fill1Struct_none_fillStruct x Δ).symm.trans hE, ih_ctx hp hE⟩
  | none =>
    rw [Ctx.fillStruct_eq_none_iff] at hE; rcases hE with ⟨hx, rfl⟩
    rw [hx, Ctx.fill_hole] at hp; rw [Struct.mergeRight_none] at hd₂
    exact False.elim (not_cacllCutFree_leaf_and_neg hp.toCutFree hd₂.toCutFree)
private theorem commute_tensor_left {A F G : ClassForm I At} {n₁ : ℕ}
    {Γ₁ Δ₁ Δ : Struct (ClassForm I At)} {c : Ctx (ClassForm I At)}
    (hm₁₂ : Struct.merge Γ₁ Δ₁ = some (c.fill (.leaf A)))
    (hp₁ : CacLLDepth sig n₁ (Struct.mergeRight Γ₁ (.leaf G)))
    (hp₂ : CacLLDepth sig n₁ (Struct.mergeRight Δ₁ (.leaf F)))
    (ih_ctx : ∀ {Θ' : Ctx (ClassForm I At)} {Ξ' : BinTree (ClassForm I At)},
      CacLLDepth sig n₁ (Θ'.fill (.leaf A)) → Θ'.fillStruct Δ = some Ξ' → CacLLCutFree sig Ξ') :
    CacLLCutFree sig (Struct.mergeRight (c.fillStruct Δ) (.leaf (.tensor F G))) := by
  cases Γ₁ with
  | none =>
    cases Δ₁ <;> simp only [Struct.merge_none_left, Option.some.injEq, reduceCtorEq] at hm₁₂
    subst hm₁₂; simpa using CacLLCutFree.tensor none (c.fillStruct Δ) F G hp₁.toCutFree
      (ih_ctx (Θ' := .left c (.leaf F)) (by simpa using hp₂) (by simp))
  | some G₁ =>
    cases Δ₁ with
    | none =>
      simp only [Struct.merge_none_right, Option.some.injEq] at hm₁₂; subst hm₁₂
      simpa using CacLLCutFree.tensor (c.fillStruct Δ) none F G
        (ih_ctx (Θ' := .left c (.leaf G)) (by simpa using hp₁) (by simp)) hp₂.toCutFree
    | some D₁ =>
      simp only [Struct.merge_some_some, Option.some.injEq] at hm₁₂
      rcases Ctx.fill_eq_node_iff.mp hm₁₂.symm with ⟨c₁, rfl, rfl⟩ | ⟨c₂, rfl, rfl⟩
      · simpa using CacLLCutFree.tensor (c₁.fillStruct Δ) (some D₁) F G
          (ih_ctx (Θ' := .left c₁ (.leaf G)) (by simpa using hp₁) (by simp)) hp₂.toCutFree
      · simpa using CacLLCutFree.tensor (some G₁) (c₂.fillStruct Δ) F G hp₁.toCutFree
          (ih_ctx (Θ' := .left c₂ (.leaf F)) (by simpa using hp₂) (by simp))
private theorem commute_or_principal {A : ClassForm I At} {d₁ d₂ : ℕ}
    {Γ Δ : Struct (ClassForm I At)} {Ξ : BinTree (ClassForm I At)}
    (hNotQuest : ∀ i F, A ≠ .quest i F) (hm : Struct.merge Γ Δ = some Ξ)
    (hd₁ : CacLLDepth sig d₁ (Struct.mergeRight Γ (.leaf A)))
    (hd₂ : CacLLDepth sig d₂ (Struct.mergeRight Δ (.leaf A.neg)))
    (ihL : ∀ {n₁ : ℕ}, n₁ < d₁ → ∀ {Γ₁ : Struct (ClassForm I At)} {Ξ₁ : BinTree (ClassForm I At)},
      Struct.merge Γ₁ Δ = some Ξ₁ → CacLLDepth sig n₁ (Struct.mergeRight Γ₁ (.leaf A)) →
      CacLLCutFree sig Ξ₁) :
    CacLLCutFree sig Ξ ∨ ∃ n₁, n₁ < d₁ ∧ PrincipalCase sig n₁ Γ A := by
  cases d₁ with
  | zero => exact False.elim (CacLLDepth.zero _ hd₁)
  | succ n₁ =>
    obtain ⟨L₀, hEq, hRule⟩ := (CacLLDepth.succ_iff n₁ _).mp hd₁
    obtain ⟨Θ_L, hL₀, hDes⟩ := lift_structEquiv_mergeRight hEq
    have hEqOpt := structEquivOpt_merge_designate Θ_L Δ; rw [hDes, hm] at hEqOpt
    cases hΘΔ : Θ_L.fillStruct Δ with
    | none => rw [hΘΔ] at hEqOpt; exact False.elim (StructEquivOpt.some_none _ hEqOpt)
    | some Ξ₀ =>
      rw [hΘΔ, StructEquivOpt.some_some_iff] at hEqOpt
      have ih_ctx : ∀ {Θ' : Ctx (ClassForm I At)} {Ξ' : BinTree (ClassForm I At)},
          CacLLDepth sig n₁ (Θ'.fill (.leaf A)) → Θ'.fillStruct Δ = some Ξ' →
          CacLLCutFree sig Ξ' := fun {Θ' Ξ'} hp hΞ' => by
        have hEqM := structEquivOpt_merge_designate Θ' Δ; rw [hΞ'] at hEqM
        cases hm' : Struct.merge (designate Θ') Δ with
        | none => rw [hm'] at hEqM; exact False.elim (StructEquivOpt.none_some _ hEqM)
        | some R' =>
          rw [hm', StructEquivOpt.some_some_iff] at hEqM
          exact (ihL (Nat.lt_succ_self n₁) hm'
            (hp.of_structEquiv (designate_correct Θ' (.leaf A)).symm)).of_structEquiv hEqM
      suffices hRes : CacLLCutFree sig Ξ₀ ∨ PrincipalCase sig n₁ Γ A from
        hRes.imp (fun h => h.of_structEquiv hEqOpt.symm) (fun h => ⟨n₁, Nat.lt_succ_self n₁, h⟩)
      replace hL₀ := hL₀.symm
      cases hRule with
      | init B =>
        rcases Ctx.fill_eq_node_iff.mp hL₀ with ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩
        · obtain ⟨rfl, rfl⟩ := Ctx.fill_eq_leaf_iff.mp hc
          simp only [Ctx.fillStruct_left, Ctx.fillStruct_hole, ← Struct.some_mergeRight,
            Option.some.injEq] at hΘΔ; exact Or.inl (hΘΔ ▸ hd₂.toCutFree)
        · obtain ⟨rfl, hAB⟩ := Ctx.fill_eq_leaf_iff.mp hc
          have hB : B = A.neg := by simpa using congrArg ClassForm.neg hAB.symm
          subst hB; simp only [Ctx.fillStruct_right, Ctx.fillStruct_hole, ← Struct.some_mergeLeft,
            Option.some.injEq] at hΘΔ
          exact Or.inl (hΘΔ ▸ hd₂.toCutFree.of_structEquiv
            (structEquiv_mergeLeft_mergeRight _ _).symm)
      | one =>
        obtain ⟨rfl, rfl⟩ := Ctx.fill_eq_leaf_iff.mp hL₀
        exact Or.inr (by simpa [PrincipalCase] using hDes.symm)
      | top _ =>
        rcases decomp_leaf_ctx hL₀.symm hΘΔ with ⟨rfl, _⟩ | ⟨_, _, _, rfl⟩
        · exact Or.inr trivial
        · exact Or.inl (.top _)
      | bot hΘ₁ hp =>
        rcases decomp_leaf_ctx hL₀.symm hΘΔ with ⟨rfl, rfl⟩ | ⟨x, _, rfl, rfl⟩
        · have hEqΓ := structEquivOpt_designate_fillStruct_none Θ_L; rw [hDes, hΘ₁] at hEqΓ
          cases Γ with
          | none => exact False.elim (StructEquivOpt.none_some _ hEqΓ)
          | some Γ₀ =>
            rw [StructEquivOpt.some_some_iff] at hEqΓ
            exact Or.inr ⟨Γ₀, rfl, hp.of_structEquiv hEqΓ.symm⟩
        · obtain ⟨Ξ', hΞ', hCF'⟩ := disjoint_erase_cutFree hΘ₁ hp hd₂ ih_ctx
          exact Or.inl (.bot hΞ' hCF')
      | parr _ F G hp =>
        rcases decomp_leaf_ctx hL₀.symm hΘΔ with ⟨rfl, rfl⟩ | ⟨x, _, rfl, rfl⟩
        · exact Or.inr (hDes ▸ hp.of_structEquiv (designate_correct Θ_L _).symm)
        · exact Or.inl (.parr _ F G (ih_ctx (by simpa [Ctx2.fill1_fill2] using hp)
            (ctx2_fill1_fillStruct x _ Δ)))
      | tensor Γ₁ Δ₁ F G hp₁ hp₂ =>
        rcases decomp_mergeRight_ctx hDes hL₀ with ⟨rfl, hEqS⟩ | ⟨c, rfl, hm₁₂⟩
        · exact Or.inr ⟨Γ₁, Δ₁, hEqS, hp₁, hp₂⟩
        · simp only [Ctx.fillStruct_left, ← Struct.some_mergeRight, Option.some.injEq] at hΘΔ
          exact Or.inl (hΘΔ ▸ commute_tensor_left hm₁₂ hp₁ hp₂ ih_ctx)
      | oplus1 _ F₁ F₂ hp =>
        rcases decomp_leaf_ctx hL₀.symm hΘΔ with ⟨rfl, rfl⟩ | ⟨x, _, rfl, rfl⟩
        · exact Or.inr (Or.inl (hDes ▸ hp.of_structEquiv (designate_correct Θ_L _).symm))
        · exact Or.inl (.oplus1 _ F₁ F₂ (ih_ctx (by simpa [Ctx2.fill1_fill2] using hp)
            (ctx2_fill1_fillStruct x _ Δ)))
      | oplus2 _ F₁ F₂ hp =>
        rcases decomp_leaf_ctx hL₀.symm hΘΔ with ⟨rfl, rfl⟩ | ⟨x, _, rfl, rfl⟩
        · exact Or.inr (Or.inr (hDes ▸ hp.of_structEquiv (designate_correct Θ_L _).symm))
        · exact Or.inl (.oplus2 _ F₁ F₂ (ih_ctx (by simpa [Ctx2.fill1_fill2] using hp)
            (ctx2_fill1_fillStruct x _ Δ)))
      | amp _ F₁ F₂ hp₁ hp₂ =>
        rcases decomp_leaf_ctx hL₀.symm hΘΔ with ⟨rfl, rfl⟩ | ⟨x, _, rfl, rfl⟩
        · exact Or.inr ⟨hDes ▸ hp₁.of_structEquiv (designate_correct Θ_L _).symm,
            hDes ▸ hp₂.of_structEquiv (designate_correct Θ_L _).symm⟩
        · exact Or.inl (.amp _ F₁ F₂
            (ih_ctx (by simpa [Ctx2.fill1_fill2] using hp₁) (ctx2_fill1_fillStruct x _ Δ))
            (ih_ctx (by simpa [Ctx2.fill1_fill2] using hp₂) (ctx2_fill1_fillStruct x _ Δ)))
      | @prom _ Γ₀' j B hup hp =>
        rcases decomp_mergeRight_ctx hDes hL₀ with ⟨rfl, rfl⟩ | ⟨c, rfl, rfl⟩
        · exact Or.inr ⟨Γ₀', hup, hp⟩
        · rw [upsetClassicalStruct_some] at hup
          exact absurd (mem_leaves_ctx_fill c A) (not_mem_leaves_of_upsetClassical hNotQuest hup)
      | der _ k F hp =>
        rcases decomp_leaf_ctx hL₀.symm hΘΔ with ⟨rfl, _⟩ | ⟨x, _, rfl, rfl⟩
        · exact absurd rfl (hNotQuest k F)
        · exact Or.inl (.der _ k F (ih_ctx (by simpa [Ctx2.fill1_fill2] using hp)
            (ctx2_fill1_fillStruct x _ Δ)))
      | @questA1 Δ₁ Δ₂ Δ₃ G_q hax hp =>
        obtain ⟨c, rfl, hc⟩ := decomp_left_quest hNotQuest hax hL₀
        have haxS := (AllQuestAxStruct.some_iff G_q).mpr hax
        rcases Ctx.fill_eq_node_iff.mp hc with ⟨c₁, rfl, rfl⟩ | ⟨c', rfl, hc'⟩
        · exact Or.inl (merge_assoc1_cutFree haxS (by simpa [← Struct.merge_some_some] using hΘΔ)
            fun _ hΞ' => ih_ctx (Θ' := .left (.left (.left c₁ Δ₂) Δ₃) G_q) (by simpa using hp)
              (by simpa [← Struct.merge_some_some] using hΞ'))
        · rcases Ctx.fill_eq_node_iff.mp hc' with ⟨c₂, rfl, rfl⟩ | ⟨c₃, rfl, rfl⟩
          · exact Or.inl (merge_assoc1_cutFree haxS (by simpa [← Struct.merge_some_some] using hΘΔ)
              fun _ hΞ' => ih_ctx (Θ' := .left (.left (.right Δ₁ c₂) Δ₃) G_q) (by simpa using hp)
                (by simpa [← Struct.merge_some_some] using hΞ'))
          · exact Or.inl (merge_assoc1_cutFree haxS (by simpa [← Struct.merge_some_some] using hΘΔ)
              fun _ hΞ' => ih_ctx (Θ' := .left (.right (.node Δ₁ Δ₂) c₃) G_q) (by simpa using hp)
                (by simpa [← Struct.merge_some_some] using hΞ'))
      | @questA2 Δ₁ Δ₂ Δ₃ G_q hax hp =>
        obtain ⟨c, rfl, hc⟩ := decomp_left_quest hNotQuest hax hL₀
        have haxS := (AllQuestAxStruct.some_iff G_q).mpr hax
        rcases Ctx.fill_eq_node_iff.mp hc with ⟨c', rfl, hc'⟩ | ⟨c₃, rfl, rfl⟩
        · rcases Ctx.fill_eq_node_iff.mp hc' with ⟨c₁, rfl, rfl⟩ | ⟨c₂, rfl, rfl⟩
          · exact Or.inl (merge_assoc2_cutFree haxS (by simpa [← Struct.merge_some_some] using hΘΔ)
              fun _ hΞ' => ih_ctx (Θ' := .left (.left c₁ (.node Δ₂ Δ₃)) G_q) (by simpa using hp)
                (by simpa [← Struct.merge_some_some] using hΞ'))
          · exact Or.inl (merge_assoc2_cutFree haxS (by simpa [← Struct.merge_some_some] using hΘΔ)
              fun _ hΞ' => ih_ctx (Θ' := .left (.right Δ₁ (.left c₂ Δ₃)) G_q) (by simpa using hp)
                (by simpa [← Struct.merge_some_some] using hΞ'))
        · exact Or.inl (merge_assoc2_cutFree haxS (by simpa [← Struct.merge_some_some] using hΘΔ)
            fun _ hΞ' => ih_ctx (Θ' := .left (.right Δ₁ (.right Δ₂ c₃)) G_q) (by simpa using hp)
              (by simpa [← Struct.merge_some_some] using hΞ'))
      | @questE Δ₁ Δ₂ G_q hax hp =>
        obtain ⟨c, rfl, hc⟩ := decomp_left_quest hNotQuest hax hL₀
        have haxS := (AllQuestAxStruct.some_iff G_q).mpr hax
        rcases Ctx.fill_eq_node_iff.mp hc with ⟨c₁, rfl, rfl⟩ | ⟨c₂, rfl, rfl⟩
        · exact Or.inl (merge_exch_cutFree haxS (by simpa [← Struct.merge_some_some] using hΘΔ)
            fun _ hΞ' => ih_ctx (Θ' := .left (.right Δ₂ c₁) G_q) (by simpa using hp)
              (by simpa [← Struct.merge_some_some] using hΞ'))
        · exact Or.inl (merge_exch_cutFree haxS (by simpa [← Struct.merge_some_some] using hΘΔ)
            fun _ hΞ' => ih_ctx (Θ' := .left (.left c₂ Δ₁) G_q) (by simpa using hp)
              (by simpa [← Struct.merge_some_some] using hΞ'))
      | @questW _ _ _ hax hΘ₁ hp =>
        rcases decomp_two_ctx hL₀.symm with ⟨c_P, hP, _⟩ | ⟨x, rfl, rfl⟩
        · exact absurd (hP ▸ mem_leaves_ctx_fill c_P A) (not_mem_leaves_of_allQuestAx hNotQuest hax)
        · rw [ctx2_fill1_fillStruct, Option.some.injEq] at hΘΔ
          obtain ⟨Ξ', hΞ', hCF'⟩ := disjoint_erase_cutFree hΘ₁ hp hd₂ ih_ctx
          exact Or.inl (hΘΔ ▸ .questW hax hΞ' hCF')
      | @questC K D _ hKeep hax hPlug hp =>
        have hNotMem := not_mem_leaves_of_allQuestAx hNotQuest hax
        obtain ⟨S, hSk, hSpk, hSpb⟩ := ContractStarCtx.extract_of_not_mem hNotMem (hL₀.symm ▸ hPlug)
        obtain ⟨K', hSdes, hK'k⟩ := ContractStarCtx.designate_hasKeep (hSk.trans hKeep)
        have hK'pk : K'.plugKeep D = Γ := by
          have h := ContractStarCtx.designate_plugKeep S D; rwa [hSpk, hDes, hSdes, eq_comm] at h
        have hp' : CacLLDepth sig n₁ (Struct.mergeRight (some (K'.plugBothTree D)) (.leaf A)) := by
          have hBothDes : designate (S.plugBoth D) = some (K'.plugBothTree D) := by
            rw [ContractStarCtx.designate_plugBoth, hSdes]; rfl
          have hc := designate_correct (S.plugBoth D) (.leaf A); rw [hBothDes, hSpb] at hc
          exact hp.of_structEquiv hc.symm
        suffices hΞ : CacLLCutFree sig Ξ from Or.inl (hΞ.of_structEquiv hEqOpt)
        obtain ⟨G₀, hG₀⟩ := ContractCtx.exists_plugKeep_of_hasKeep hK'k D
        rw [hG₀] at hK'pk; subst hK'pk
        cases Δ with
        | none =>
          simp only [Struct.merge_none_right, Option.some.injEq] at hm; subst hm
          exact .questC hK'k hax hG₀ (ihL (Nat.lt_succ_self n₁) (by simp) hp')
        | some Δ₀ =>
          simp only [Struct.merge_some_some, Option.some.injEq] at hm; subst hm
          exact .questC (K := .node K' (.ofTree Δ₀)) (by simp [hK'k]) hax (by simp [hG₀])
            (by simpa using ihL (Nat.lt_succ_self n₁) (Struct.merge_some_some _ Δ₀) hp')
private def isPosForm : ClassForm I At → Bool
  | .atom _ | .coatom _ | .zero | .one | .oplus _ _ | .parr _ _ | .bang _ _ => true
  | .top | .bot | .amp _ _ | .tensor _ _ | .quest _ _ => false
private theorem structEquiv_parr_step1 {α : Type*} (Γ : Struct α) (F G : α) :
    StructEquiv (Struct.mergeRight Γ (.node (.leaf F) (.leaf G)))
      (.node (Struct.mergeLeft (.leaf G) Γ) (.leaf F)) := by
  cases Γ with
  | none => simpa using StructEquiv.exch (.leaf G) (.leaf F)
  | some G₀ =>
    simpa using (StructEquiv.exch (.node (.leaf F) (.leaf G)) G₀).trans
      ((StructEquiv.assoc2 (.leaf F) (.leaf G) G₀).trans
        (StructEquiv.exch (.node (.leaf G) G₀) (.leaf F)))
private theorem structEquiv_parr_step2 {α : Type*} (Γ Δ₁ : Struct α) (G : α) :
    StructEquiv (Struct.mergeLeft (Struct.mergeLeft (.leaf G) Γ) Δ₁)
      (Struct.mergeRight (Struct.merge Γ Δ₁) (.leaf G)) := by
  cases Γ <;> cases Δ₁ <;> first
    | simpa using StructEquiv.refl (.leaf G) | simpa using StructEquiv.exch _ (.leaf G)
    | simpa using (StructEquiv.assoc2 (.leaf G) _ _).trans (StructEquiv.exch _ (.leaf G))
private theorem exists_merge_comm {α : Type*} {s₁ s₂ : Struct α} {Ξ : BinTree α}
    (hm : Struct.merge s₁ s₂ = some Ξ) :
    ∃ Ξ', Struct.merge s₂ s₁ = some Ξ' ∧ StructEquiv Ξ Ξ' := by
  have h := structEquivOpt_merge_comm s₁ s₂; rw [hm] at h
  cases hm' : Struct.merge s₂ s₁ with
  | none => rw [hm'] at h; exact False.elim (StructEquivOpt.some_none _ h)
  | some Ξ' => rw [hm', StructEquivOpt.some_some_iff] at h; exact ⟨Ξ', rfl, h⟩
private theorem cut_admissible_aux :
    ∀ (sz : ℕ) {A : ClassForm I At}, A.size = sz →
      ∀ {Γ Δ : Struct (ClassForm I At)} {Ξ : BinTree (ClassForm I At)},
        Struct.merge Γ Δ = some Ξ → CacLLCutFree sig (Struct.mergeRight Γ (.leaf A)) →
        CacLLCutFree sig (Struct.mergeRight Δ (.leaf A.neg)) → CacLLCutFree sig Ξ := by
  intro sz; induction sz using Nat.strong_induction_on with
  | ind sz ihSize =>
    have ihSub : ∀ {B : ClassForm I At}, B.size < sz →
        ∀ {P Q : Struct (ClassForm I At)} {R : BinTree (ClassForm I At)},
          Struct.merge P Q = some R → CacLLCutFree sig (Struct.mergeRight P (.leaf B)) →
          CacLLCutFree sig (Struct.mergeRight Q (.leaf B.neg)) → CacLLCutFree sig R :=
      fun {B} hlt {_ _ _} hm hL hR => ihSize B.size hlt rfl hm hL hR
    have hDepth : ∀ (d : ℕ) {A : ClassForm I At}, A.size = sz → ∀ {d₁ d₂ : ℕ}, d₁ + d₂ = d →
        ∀ {Γ Δ : Struct (ClassForm I At)} {Ξ : BinTree (ClassForm I At)},
          Struct.merge Γ Δ = some Ξ → CacLLDepth sig d₁ (Struct.mergeRight Γ (.leaf A)) →
          CacLLDepth sig d₂ (Struct.mergeRight Δ (.leaf A.neg)) → CacLLCutFree sig Ξ := by
      intro d; induction d using Nat.strong_induction_on with
      | ind d ihD =>
        have core : ∀ {A : ClassForm I At}, isPosForm A = true → A.size = sz →
            ∀ {d₁ d₂ : ℕ}, d₁ + d₂ = d →
            ∀ {Γ Δ : Struct (ClassForm I At)} {Ξ : BinTree (ClassForm I At)},
              Struct.merge Γ Δ = some Ξ → CacLLDepth sig d₁ (Struct.mergeRight Γ (.leaf A)) →
              CacLLDepth sig d₂ (Struct.mergeRight Δ (.leaf A.neg)) → CacLLCutFree sig Ξ := by
          intro A hPos hAsz d₁ d₂ hd Γ Δ Ξ hm hd₁ hd₂
          have hNotQuest : ∀ i F, A ≠ .quest i F := by rintro i F rfl; simp [isPosForm] at hPos
          rcases commute_or_principal hNotQuest hm hd₁ hd₂
              (fun {m} hlt {_ _} hm₁ hp₁ => ihD (m + d₂) (by omega) hAsz rfl hm₁ hp₁ hd₂) with
            hCF | ⟨n₁, _, hPrinL⟩
          · exact hCF
          · have commR : ∀ (hNQ : ∀ i F, A.neg ≠ .quest i F),
                CacLLCutFree sig Ξ ∨ ∃ n₂, n₂ < d₂ ∧ PrincipalCase sig n₂ Δ A.neg := fun hNQ => by
              obtain ⟨Ξ_s, hm_s, hEq_s⟩ := exists_merge_comm hm
              refine (commute_or_principal hNQ hm_s hd₂ (by simpa using hd₁)
                fun {m} hlt {_ _} hm₂ hp₂ => ?_).imp_left (fun h => h.of_structEquiv hEq_s.symm)
              obtain ⟨Ξ₁, hm₁, hEq₁⟩ := exists_merge_comm hm₂
              exact (ihD (d₁ + m) (by omega) hAsz rfl hm₁ hd₁ hp₂).of_structEquiv hEq₁.symm
            cases A with
            | atom _ | coatom _ | zero => nomatch hPrinL
            | top | bot | amp _ _ | tensor _ _ | quest _ _ => simp [isPosForm] at hPos
            | bang i F =>
              obtain ⟨Γ', hup, hpL⟩ := hPrinL
              have hFlt : F.size < sz := by simp [ClassForm.size_bang] at hAsz; omega
              let M_Δ := Δ.elim MultiHoleCtx.hole fun D₀ => .node (.ofTree D₀) .hole
              have hFill : M_Δ.fill (.leaf (.quest i F.neg)) =
                  Struct.mergeRight Δ (.leaf (ClassForm.bang i F).neg) := by cases Δ <;> simp [M_Δ]
              have hFS : M_Δ.fillStruct Γ' = Struct.merge Δ Γ' := by cases Δ <;> simp [M_Δ]
              obtain ⟨Ξ_s, hMΞ, hCF_s⟩ := prom_multicut
                (fun hm' hL' hR' => ihSub hFlt hm' hL'
                  (hR'.of_structEquiv (structEquiv_mergeLeft_mergeRight _ _)))
                (upsetClassicalStruct_idem hup) hpL.toCutFree (hFill ▸ hd₂.toCutFree)
              rw [hFS] at hMΞ; obtain ⟨Ξ', hm', hEq'⟩ := exists_merge_comm hMΞ
              exact (hCF_s.of_structEquiv hEq').weaken_merge_of_upsetClassicalStruct hup hm' hm
            | one =>
              rcases commR (by simp) with hCF | ⟨_, _, hPrinR⟩
              · exact hCF
              · subst hPrinL; rw [ClassForm.neg_one] at hPrinR; obtain ⟨Δ₀, rfl, hpR⟩ := hPrinR
                rw [Struct.merge_none_left] at hm; exact Option.some.inj hm ▸ hpR.toCutFree
            | oplus F₁ F₂ =>
              rcases commR (by simp) with hCF | ⟨_, _, hPrinR⟩
              · exact hCF
              · rw [ClassForm.neg_oplus] at hPrinR; obtain ⟨hpR₁, hpR₂⟩ := hPrinR
                simp only [ClassForm.size_oplus] at hAsz
                exact hPrinL.elim (fun hpL₁ => ihSub (by omega) hm hpL₁.toCutFree hpR₁.toCutFree)
                  (fun hpL₂ => ihSub (by omega) hm hpL₂.toCutFree hpR₂.toCutFree)
            | parr F G =>
              rcases commR (by simp) with hCF | ⟨_, _, hPrinR⟩
              · exact hCF
              · rw [ClassForm.neg_parr] at hPrinR; obtain ⟨Δ₁, Δ₂, rfl, hpRF, hpRG⟩ := hPrinR
                simp only [ClassForm.size_parr] at hAsz
                have hStep1 := hPrinL.toCutFree.of_structEquiv (structEquiv_parr_step1 Γ F G)
                have hCutF := ihSub (B := F) (by omega) (Struct.some_mergeLeft _ _).symm
                  ((Struct.mergeRight_some _ _).symm ▸ hStep1) hpRF.toCutFree
                have hStep2 := hCutF.of_structEquiv (structEquiv_parr_step2 Γ Δ₁ G)
                have hAssoc := structEquivOpt_merge_assoc1 Γ Δ₁ Δ₂; rw [hm] at hAssoc
                cases hm' : Struct.merge (Struct.merge Γ Δ₁) Δ₂ with
                | none => rw [hm'] at hAssoc; exact False.elim (StructEquivOpt.some_none _ hAssoc)
                | some Ξ' =>
                  rw [hm', StructEquivOpt.some_some_iff] at hAssoc
                  exact (ihSub (B := G) (by omega) hm' hStep2 hpRG.toCutFree).of_structEquiv
                    hAssoc.symm
        intro A hAsz d₁ d₂ hd Γ Δ Ξ hm hd₁ hd₂
        cases hPos : isPosForm A with
        | true => exact core hPos hAsz hd hm hd₁ hd₂
        | false =>
          have hPosNeg : isPosForm A.neg = true := by cases A <;> simp_all [isPosForm]
          obtain ⟨Ξ_s, hm_s, hEq_s⟩ := exists_merge_comm hm
          exact (core hPosNeg (by simpa using hAsz) (by omega : d₂ + d₁ = d) hm_s hd₂
            (by simpa using hd₁)).of_structEquiv hEq_s.symm
    intro A hAsz Γ Δ Ξ hm hL hR
    obtain ⟨d₁, hd₁⟩ := hL.exists_depth; obtain ⟨d₂, hd₂⟩ := hR.exists_depth
    exact hDepth (d₁ + d₂) hAsz rfl hm hd₁ hd₂

/-- Admissibility of the `cut` rule in the cut-free system
$\mathsf{CacLL}_\Sigma \setminus \{\mathsf{cut}\}$. -/
theorem CacLLCutFree.cut_admissible {Γ Δ : Struct (ClassForm I At)}
    {Ξ : BinTree (ClassForm I At)} {A : ClassForm I At} (hm : Struct.merge Γ Δ = some Ξ)
    (hL : CacLLCutFree sig (Struct.mergeRight Γ (.leaf A)))
    (hR : CacLLCutFree sig (Struct.mergeLeft (.leaf A.neg) Δ)) : CacLLCutFree sig Ξ :=
  cut_admissible_aux A.size rfl hm hL
    (hR.of_structEquiv (structEquiv_mergeLeft_mergeRight (.leaf A.neg) Δ))

/-- Non-empty binary-tree specialization of `CacLLCutFree.cut_admissible`. -/
theorem CacLLCutFree.cut_node {Γ Δ : BinTree (ClassForm I At)} {A : ClassForm I At}
    (hL : CacLLCutFree sig (.node Γ (.leaf A))) (hR : CacLLCutFree sig (.node (.leaf A.neg) Δ)) :
    CacLLCutFree sig (.node Γ Δ) :=
  CacLLCutFree.cut_admissible (Γ := some Γ) (Δ := some Δ) (by simp)
    (by simpa using hL) (by simpa using hR)

/-- Every derivation in $\mathsf{CacLL}_\Sigma$ translates to a cut-free derivation in
$\mathsf{CacLL}_\Sigma \setminus \{\mathsf{cut}\}$. -/
theorem CacLL.toCutFree {Γ : BinTree (ClassForm I At)} (h : CacLL sig Γ) : CacLLCutFree sig Γ := by
  induction h with
  | init A => exact .init A | one => exact .one | top Θ => exact .top Θ
  | bot hΘ _ ih => exact .bot hΘ ih | parr Θ F G _ ih => exact .parr Θ F G ih
  | tensor Γ Δ F G _ _ ih₁ ih₂ => exact .tensor Γ Δ F G ih₁ ih₂
  | oplus1 Θ F₁ F₂ _ ih => exact .oplus1 Θ F₁ F₂ ih
  | oplus2 Θ F₁ F₂ _ ih => exact .oplus2 Θ F₁ F₂ ih
  | amp Θ F₁ F₂ _ _ ih₁ ih₂ => exact .amp Θ F₁ F₂ ih₁ ih₂
  | exch _ ih => exact .exch ih | assoc1 _ ih => exact .assoc1 ih | assoc2 _ ih => exact .assoc2 ih
  | cut hm _ _ ih₁ ih₂ => exact CacLLCutFree.cut_admissible hm ih₁ ih₂
  | prom hup _ ih => exact .prom hup ih | der Θ i F _ ih => exact .der Θ i F ih
  | questA1 hax _ ih => exact .questA1 hax ih | questA2 hax _ ih => exact .questA2 hax ih
  | questE hax _ ih => exact .questE hax ih | questW hax hΘ _ ih => exact .questW hax hΘ ih
  | questC hkeep hax hplug _ ih => exact .questC hkeep hax hplug ih

/-- Syntactic cut elimination for $\mathsf{CacLL}_\Sigma$: a structured sequent `Γ` is derivable in
$\mathsf{CacLL}_\Sigma$ if and only if it is derivable in
$\mathsf{CacLL}_\Sigma \setminus \{\mathsf{cut}\}$. -/
theorem cacll_cut_elimination {Γ : BinTree (ClassForm I At)} :
    CacLL sig Γ ↔ CacLLCutFree sig Γ :=
  ⟨CacLL.toCutFree, CacLLCutFree.toCacLL⟩

end SingleCut

end Papers.arxiv_2307_03059
