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

public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.GaloisConnection.Defs
public import Papers.arxiv_2301_12405.BasicDcpo
public import Papers.arxiv_2301_12405.Bilimits
public import Papers.arxiv_2301_12405.Lifting
public import Papers.arxiv_2301_12405.QuotientsAndWTypes

/-!
# Continuous, Pseudocontinuous, and Algebraic Directed Complete Posets

Chapter 4, Sections 4.1–4.6 (`mainmatter/continuous-and-algebraic.tex`, lines 1–1090) of
Tom de Jong, *Domain Theory in Constructive and Predicative Univalent Foundations*
(`arXiv:2301.12405v8`), formalized under standard Lean axioms.

## Source correspondence

- §4.2 (`def:way-below`, `way-below-properties`, `least-element-is-compact`,
  `compact-elements-in-Omega`, `compact-elements-in-lifting`, `binary-join-is-compact`) →
  `VWayBelow`, `VWayBelowData`, `VWayBelow.le`,
  `VWayBelow.mono`, `VWayBelow.trans_le`, `le_trans_vWayBelow`, `VWayBelow.antisymm`,
  `VWayBelow.trans`, `vWayBelow_self_iff_wayBelow`, `IsVCompact`,
  `isVCompact_self_iff_isCompactElement`, `isVCompact_bot`, `isVCompact_omega_iff`,
  `isVCompact_lifting_iff`, `vWayBelow_of_isLUB_pair`, `isVCompact_of_isLUB_pair`, `IsVCompact.sup`
- §4.2 (`def:total-space`, `Kuratowski-finite-subsets-induction`, `def:list-to-powerset`,
  `Kuratowski-finite-iff-list`, `compact-elements-in-powerset`,
  `continuous-retraction-way-below-criterion`, `embedding-preserves-and-reflects-way-below`) →
  `SubsetTotalSpace`, `IsKuratowskiFinite`,
  `IsKuratowskiFiniteSubset`, `kuratowskiFiniteSubset_induction`, `listToPowerset`,
  `isKuratowskiFiniteSubset_iff_exists_list`, `isVCompact_powerset_iff`,
  `VScottRetract.vWayBelow_ret`, `EpPair.vWayBelow_emb_iff`, `EpPair.isVCompact_emb_iff`
- §4.3 (`ind-completion-is-directed-complete`, `approximate-adjunct-coincidence`,
  `left-adjoint-characterization`, `left-adjoint-monotone`) → `VInd`,
  `VInd.sigmaSup`, `VInd.isSupFamily_sigmaSup`, `vIndSup`, `ApproximatesFamily`,
  `IsLeftAdjunctInd`, `approximatesFamily_iff_isLeftAdjunctInd`, `galoisConnection_vIndSup_iff`,
  `leftAdjoint_vIndSup_monotone`, `leftAdjoint_vIndSup_reflects`
- §§4.4–4.6 (`structural-continuity-in-terms-of-ladj`,
  `structurally-continuous-below-characterization`, `nullary-interpolation`,
  `unary-interpolation`, `binary-interpolation`, `continuity-closed-under-continuous-retracts`,
  `cont-loc-small-iff-way-below-small`, `pseudocontinuous-choice-issues`,
  `spec-compact-family-notation`) → `StructurallyContinuous`,
  `structurallyContinuousEquivLeftAdjoint`, `IsContinuousVdcpo`,
  `isContinuousVdcpo_self_iff_isContinuousPreorder`,
  `StructurallyContinuous.exists_vWayBelow_between`,
  `StructurallyContinuous.exists_vWayBelow_binary`, `StructurallyContinuous.ofScottRetract`,
  `IsContinuousVdcpo.isLocallySmallOrder_iff_vWayBelow_small`, `IsPseudocontinuous`, `vIndSupQuot`,
  `isPseudocontinuous_iff_exists_leftAdjoint`, `StructurallyAlgebraic`, `IsAlgebraicVdcpo`,
  `isAlgebraicVdcpo_self_iff_isAlgebraicPreorder`

## Formalization Notes: None.
-/

@[expose] public section
namespace Papers.arxiv_2301_12405

/-! ## The way-below relation and compactness -/

/-- `x` is way below `y` in a `v`-dcpo `D` if every `Type v` directed family `α` with
`y ≤ dirSup α hα` admits `i` with `x ≤ α i`. -/
def VWayBelow.{v, u} {D : Type u} [PartialOrder D] [IsVdcpo.{v} D] (x y : D) : Prop :=
  ∀ ⦃I : Type v⦄ (α : I → D) (hα : IsDirectedFamily α), y ≤ dirSup α hα → ∃ i : I, x ≤ α i
/-- Subsingleton data-level witness type for `VWayBelow.{v, u} x y` using `Trunc`. -/
def VWayBelowData.{v, u} {D : Type u} [PartialOrder D] [IsVdcpo.{v} D] (x y : D) :
    Type (max (v + 1) u) :=
  ∀ ⦃I : Type v⦄ (α : I → D) (hα : IsDirectedFamily α), y ≤ dirSup α hα → Trunc { i : I // x ≤ α i }
/-- An element `x` of a `v`-dcpo `D` is `v`-compact if it is way below itself. -/
def IsVCompact.{v, u} {D : Type u} [PartialOrder D] [IsVdcpo.{v} D] (x : D) : Prop :=
  VWayBelow.{v, u} x x

section WayBelowAPI
universe v u u₂
variable {D : Type u} {E : Type u₂} [PartialOrder D] [PartialOrder E]
  [IsVdcpo.{v} D] [IsVdcpo.{v} E]
theorem vWayBelow_iff {x y : D} : VWayBelow.{v, u} x y ↔
    ∀ ⦃I : Type v⦄ (α : I → D) (hα : IsDirectedFamily α), y ≤ dirSup α hα → ∃ i : I, x ≤ α i := .rfl
instance instSubsingletonVWayBelowData (x y : D) : Subsingleton (VWayBelowData.{v, u} x y) :=
  ⟨fun d₁ d₂ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
    Subsingleton.elim (d₁ _ _ _) (d₂ _ _ _)⟩
/-- Equivalence between `VWayBelow` and the `Trunc`-valued existence formulation. -/
theorem vWayBelow_iff_trunc {x y : D} : VWayBelow.{v, u} x y ↔
    ∀ ⦃I : Type v⦄ (α : I → D) (hα : IsDirectedFamily α),
      y ≤ dirSup α hα → Nonempty (Trunc { i : I // x ≤ α i }) :=
  ⟨fun h _ α hα hy ↦ let ⟨i, hi⟩ := h α hα hy; ⟨Trunc.mk ⟨i, hi⟩⟩,
   fun h _ α hα hy ↦ let ⟨⟨i, hi⟩⟩ := nonempty_trunc_iff.mp (h α hα hy); ⟨i, hi⟩⟩
theorem nonempty_vWayBelowData_iff {x y : D} :
    Nonempty (VWayBelowData.{v, u} x y) ↔ VWayBelow.{v, u} x y :=
  ⟨fun ⟨d⟩ _ α hα hy ↦ let ⟨⟨i, hi⟩⟩ := nonempty_trunc_iff.mp ⟨d α hα hy⟩; ⟨i, hi⟩,
   fun h ↦ ⟨fun _ α hα hy ↦ Trunc.mk (Classical.indefiniteDescription _ (h α hα hy))⟩⟩
/-- If `x` is way below `y`, then `x ≤ y`, proved via the singleton family `PUnit → D` at `y`. -/
theorem VWayBelow.le {x y : D} (h : VWayBelow.{v} x y) : x ≤ y :=
  (h (fun _ : PUnit.{v + 1} ↦ y) (isDirectedFamily_punit y) (by rw [dirSup_const])).choose_spec
/-- Monotonicity of `VWayBelow`: `x' ≤ x`, `VWayBelow x y`, and `y ≤ y'` imply `VWayBelow x' y'`. -/
theorem VWayBelow.mono {x' x y y' : D} (hx : x' ≤ x) (hxy : VWayBelow.{v} x y) (hy : y ≤ y') :
    VWayBelow.{v} x' y' := fun _ α hα hy' ↦
  let ⟨i, hi⟩ := hxy α hα (hy.trans hy'); ⟨i, hx.trans hi⟩
theorem VWayBelow.trans_le {x y y' : D} (hxy : VWayBelow.{v} x y) (hy : y ≤ y') :
    VWayBelow.{v} x y' := hxy.mono le_rfl hy
theorem le_trans_vWayBelow {x' x y : D} (hx : x' ≤ x) (hxy : VWayBelow.{v} x y) :
    VWayBelow.{v} x' y := hxy.mono hx le_rfl
/-- Antisymmetry of `VWayBelow`: `VWayBelow x y` and `VWayBelow y x` imply `x = y`. -/
theorem VWayBelow.antisymm {x y : D} (hxy : VWayBelow.{v} x y) (hyx : VWayBelow.{v} y x) :
    x = y := le_antisymm hxy.le hyx.le
theorem VWayBelow.trans {x y z : D} (hxy : VWayBelow.{v} x y) (hyz : VWayBelow.{v} y z) :
    VWayBelow.{v} x z := hxy.trans_le hyz.le
theorem isVCompact_iff {x : D} : IsVCompact.{v, u} x ↔ VWayBelow.{v, u} x x := Iff.rfl
theorem IsVCompact.vWayBelow_of_le {x y : D} (hx : IsVCompact.{v} x) (hxy : x ≤ y) :
    VWayBelow.{v} x y := hx.trans_le hxy
theorem IsVCompact.vWayBelow_iff_le {x y : D} (hx : IsVCompact.{v} x) :
    VWayBelow.{v} x y ↔ x ≤ y := ⟨VWayBelow.le, hx.vWayBelow_of_le⟩
theorem vWayBelow_bot_left [OrderBot D] (x : D) : VWayBelow.{v} (⊥ : D) x :=
  fun _ _ hα _ ↦ let ⟨i⟩ := hα.nonempty; ⟨i, bot_le⟩
/-- The least element `⊥` of a pointed `v`-dcpo is always `v`-compact. -/
@[simp] theorem isVCompact_bot [OrderBot D] : IsVCompact.{v} (⊥ : D) := vWayBelow_bot_left ⊥
/-- If `x₁` and `x₂` are way below `z`, any least upper bound `x` of `{x₁, x₂}` is way below `z`. -/
theorem vWayBelow_of_isLUB_pair {x₁ x₂ x z : D} (hx : IsLUB {x₁, x₂} x)
    (h₁ : VWayBelow.{v} x₁ z) (h₂ : VWayBelow.{v} x₂ z) : VWayBelow.{v} x z := by
  intro _ α hα hz; obtain ⟨i, hi⟩ := h₁ α hα hz; obtain ⟨j, hj⟩ := h₂ α hα hz
  obtain ⟨k, hik, hjk⟩ := hα.semidirected i j; refine ⟨k, hx.2 ?_⟩
  rintro w (rfl | rfl); exacts [hi.trans hik, hj.trans hjk]
/-- Existing binary joins of `v`-compact elements in a `v`-dcpo are `v`-compact. -/
theorem isVCompact_of_isLUB_pair {x y z : D} (hz : IsLUB {x, y} z)
    (hx : IsVCompact.{v} x) (hy : IsVCompact.{v} y) : IsVCompact.{v} z :=
  vWayBelow_of_isLUB_pair hz (hx.vWayBelow_of_le (hz.1 (Set.mem_insert x {y})))
    (hy.vWayBelow_of_le (hz.1 (Set.mem_insert_of_mem x (Set.mem_singleton y))))
/-- If `s : D → E` is `v`-Scott continuous and `r : E → D` is a monotone retraction (`r ∘ s = id`),
then `VWayBelow y (s x)` implies `VWayBelow (r y) x`. -/
theorem vWayBelow_ret_of_vWayBelow_sec {s : D → E} {r : E → D} (hs : IsVdcpoContinuous.{v} s)
    (hr : Monotone r) (hrs : ∀ d : D, r (s d) = d) {x : D} {y : E}
    (hy : VWayBelow.{v} y (s x)) : VWayBelow.{v} (r y) x := by
  intro _ α hα hx; have hm := IsVdcpoContinuous.monotone hs
  obtain ⟨i, hi⟩ := hy (s ∘ α) (hα.comp_monotone hm)
    (IsSupFamily.dirSup_eq (hα.comp_monotone hm) (hs α hα) ▸ hm hx)
  exact ⟨i, (hr hi).trans (hrs (α i)).le⟩
/-- Along `sr : VScottRetract D E`, `VWayBelow y (sr.sec x)` implies `VWayBelow (sr.ret y) x`. -/
theorem VScottRetract.vWayBelow_ret (sr : VScottRetract.{v} D E) {x : D} {y : E}
    (h : VWayBelow.{v} y (sr.sec x)) : VWayBelow.{v} (sr.ret y) x :=
  vWayBelow_ret_of_vWayBelow_sec sr.sec.continuous sr.ret.monotone sr.ret_sec h
/-- The embedding of an embedding-projection pair preserves and reflects `VWayBelow`. -/
theorem EpPair.vWayBelow_emb_iff (ep : EpPair.{v} D E) {x y : D} :
    VWayBelow.{v} (ep.emb x) (ep.emb y) ↔ VWayBelow.{v} x y := by
  refine ⟨fun h ↦ ep.proj_emb x ▸ ep.isScottRetract.vWayBelow_ret h, fun hxy _ α hα hy ↦ ?_⟩
  have hp : y ≤ dirSup (ep.proj ∘ α) (hα.comp_monotone ep.proj.monotone) := by
    rw [← ep.proj.map_dirSup α hα, ← ep.proj_emb y]; exact ep.proj.monotone hy
  obtain ⟨i, hi⟩ := hxy (ep.proj ∘ α) (hα.comp_monotone ep.proj.monotone) hp
  exact ⟨i, (ep.emb.monotone hi).trans (ep.emb_proj_le (α i))⟩
/-- The embedding of an embedding-projection pair preserves and reflects `v`-compactness. -/
theorem EpPair.isVCompact_emb_iff (ep : EpPair.{v} D E) {x : D} :
    IsVCompact.{v} (ep.emb x) ↔ IsVCompact.{v} x := ep.vWayBelow_emb_iff
end WayBelowAPI

/-- In a join-semilattice `v`-dcpo, `x₁ ⊔ x₂` is way below `z` when `x₁` and `x₂` are. -/
theorem VWayBelow.sup_left.{v, u} {D : Type u} [SemilatticeSup D] [IsVdcpo.{v} D] {x₁ x₂ z : D}
    (h₁ : VWayBelow.{v} x₁ z) (h₂ : VWayBelow.{v} x₂ z) : VWayBelow.{v} (x₁ ⊔ x₂) z :=
  vWayBelow_of_isLUB_pair isLUB_pair h₁ h₂
/-- Binary joins of `v`-compact elements in a join-semilattice `v`-dcpo are `v`-compact. -/
theorem IsVCompact.sup.{v, u} {D : Type u} [SemilatticeSup D] [IsVdcpo.{v} D] {x y : D}
    (hx : IsVCompact.{v} x) (hy : IsVCompact.{v} y) : IsVCompact.{v} (x ⊔ y) :=
  isVCompact_of_isLUB_pair isLUB_pair hx hy
/-- At `v = u`, `VWayBelow.{u, u}` coincides with `Order.WayBelow`. -/
theorem vWayBelow_self_iff_wayBelow.{u} {D : Type u} [PartialOrder D] [IsVdcpo.{u} D] {x y : D} :
    VWayBelow.{u, u} x y ↔ Order.WayBelow x y := by
  rw [Order.wayBelow_iff]; refine ⟨fun h S u hne hdir hlub hyu ↦ ?_, fun h I α hα hy ↦ ?_⟩
  · have hα : IsDirectedFamily (Subtype.val : { d : D // d ∈ S } → D) := by
      rw [isDirectedFamily_iff_directedOn_range, Subtype.range_coe]; exact ⟨hne, hdir⟩
    have hsup := IsSupFamily.dirSup_eq hα (by rwa [isSupFamily_iff_isLUB_range, Subtype.range_coe])
    obtain ⟨⟨d, hd⟩, hxd⟩ := h _ hα (hsup ▸ hyu); exact ⟨d, hd, hxd⟩
  · obtain ⟨hne, hdir⟩ := isDirectedFamily_iff_directedOn_range.mp hα
    obtain ⟨_, ⟨i, rfl⟩, hxi⟩ :=
      h (dirSup α hα) hne hdir (isSupFamily_iff_isLUB_range.mp (isSupFamily_dirSup α hα)) hy
    exact ⟨i, hxi⟩
/-- At `v = u`, `IsVCompact.{u, u}` coincides with Mathlib's `IsCompactElement`. -/
theorem isVCompact_self_iff_isCompactElement.{u} {D : Type u} [PartialOrder D] [IsVdcpo.{u} D]
    {x : D} : IsVCompact.{u, u} x ↔ IsCompactElement x := by
  rw [isVCompact_iff, vWayBelow_self_iff_wayBelow, Order.wayBelow_self_iff_isCompactElement]

/-! ## Compact elements in `Omega` and `Lifting` -/

section OmegaAndLiftingCompact
universe v u
variable {X : Type u}
theorem isVCompact_omega_top : IsVCompact.{v} (⊤ : Omega.{v}) := fun _ α hα htop ↦ by
  rw [IsSupFamily.dirSup_eq hα (isSupFamily_omegaSup α)] at htop
  obtain ⟨i, hi⟩ := Omega.le_iff.mp htop Omega.hold_top; exact ⟨i, Omega.le_iff.mpr fun _ ↦ hi⟩
/-- Constructive extraction of `DecidableType P.El` from `VWayBelowData P P` on `Omega.{v}`. -/
def decidableType_of_vWayBelowData_omega {P : Omega.{v}}
    (hd : VWayBelowData.{v} P P) : DecidableType P.El :=
  let α := hatFamily (fun _ : P.El ↦ (⊤ : Omega.{v}))
  have hα := isDirectedFamily_hatFamily (isSemidirected_of_subsingleton _)
  have hPle : P ≤ dirSup α hα := Omega.le_iff.mpr fun hP ↦
    Omega.le_iff.mp (le_dirSup α hα (Sum.inl ⟨⟨hP⟩⟩)) Omega.hold_top
  truncRecSubsingleton (fun
    | ⟨Sum.inl p, _⟩ => Sum.inl p
    | ⟨Sum.inr _, hbot⟩ => Sum.inr fun p ↦
        False.elim (Omega.not_hold_bot (Omega.le_iff.mp hbot p.down.down))) (hd α hα hPle)
/-- An element `P : Omega.{v}` is `v`-compact if and only if `P.El` is decidable. -/
theorem isVCompact_omega_iff {P : Omega.{v}} :
    IsVCompact.{v} P ↔ Nonempty (DecidableType P.El) := by
  refine ⟨fun hP ↦ ⟨decidableType_of_vWayBelowData_omega
      (Classical.choice (nonempty_vWayBelowData_iff.mpr hP))⟩, ?_⟩; rintro ⟨p | np⟩
  · exact (Omega.ext ⟨fun _ ↦ Omega.hold_top, fun _ ↦ p.down.down⟩ : P = ⊤) ▸ isVCompact_omega_top
  · exact (Omega.ext ⟨fun h ↦ PEmpty.elim (np ⟨⟨h⟩⟩), False.elim⟩ : P = ⊥) ▸ isVCompact_bot
/-- The `v`-compact elements of `Omega.{v}` are precisely `⊥` and `⊤`. -/
theorem isVCompact_omega_iff_eq_bot_or_top {P : Omega.{v}} :
    IsVCompact.{v} P ↔ P = ⊥ ∨ P = ⊤ := by
  rw [isVCompact_omega_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨p | np⟩; exacts [Or.inr (Omega.ext ⟨fun _ ↦ Omega.hold_top, fun _ ↦ p.down.down⟩),
      Or.inl (Omega.ext ⟨fun h ↦ PEmpty.elim (np ⟨⟨h⟩⟩), False.elim⟩)]
  · rintro (rfl | rfl); exacts [⟨Sum.inr fun p ↦ False.elim (Omega.not_hold_bot.{v} p.down.down)⟩,
      ⟨Sum.inl Lifting.topEl.{v}⟩]
theorem isVCompact_lifting_bot : IsVCompact.{v} (⊥ : Lifting.{v, u} X) := isVCompact_bot
/-- Every total element `Lifting.eta x : Lifting.{v, u} X` is `v`-compact. -/
theorem isVCompact_lifting_eta (x : X) : IsVCompact.{v} (Lifting.eta.{v, u} x) := by
  intro _ α hα hx; have hsup : dirSup α hα = Lifting.eta x := Lifting.eta_le_iff.mp hx
  obtain ⟨i, hi⟩ :=
    (Lifting.hold_isDefined_dirSup α hα).mp (hsup.symm ▸ Lifting.hold_isDefined_eta x)
  exact ⟨i, Lifting.eta_le_iff.mpr ((Lifting.dirSup_eq_of_isDefined α hα hi).symm.trans hsup)⟩
/-- Constructive extraction of `DecidableType l.isDefined.El` from `VWayBelowData l l`. -/
def decidableType_of_vWayBelowData_lifting {l : Lifting.{v, u} X}
    (hd : VWayBelowData.{v} l l) : DecidableType l.isDefined.El :=
  let β : l.isDefined.El → Lifting.{v, u} X := fun p ↦ Lifting.eta (l.liftValue p)
  have hα := isDirectedFamily_hatFamily (isSemidirected_of_subsingleton β)
  truncRecSubsingleton (fun
    | ⟨Sum.inl p, _⟩ => Sum.inl p
    | ⟨Sum.inr _, hbot⟩ => Sum.inr fun p ↦
        False.elim (Lifting.not_hold_isDefined_bot (Lifting.le_iff.mp hbot p ▸ p.down.down)))
    (hd (hatFamily β) hα (Lifting.eq_subsingletonSup_eta l).le)
/-- A partial element `l : Lifting.{v, u} X` is `v`-compact iff `l.isDefined.El` is decidable. -/
theorem isVCompact_lifting_iff {l : Lifting.{v, u} X} :
    IsVCompact.{v} l ↔ Nonempty (DecidableType l.isDefined.El) := by
  refine ⟨fun hl ↦ ⟨decidableType_of_vWayBelowData_lifting
      (Classical.choice (nonempty_vWayBelowData_iff.mpr hl))⟩, ?_⟩; rintro ⟨p | np⟩
  · exact Lifting.eq_eta_of_el l p ▸ isVCompact_lifting_eta (l.liftValue p)
  · exact (Lifting.eq_bot_iff.mpr fun h ↦ PEmpty.elim (np ⟨⟨h⟩⟩)) ▸ isVCompact_lifting_bot
/-- The `v`-compact elements of `Lifting.{v, u} X` are precisely `⊥` and `Lifting.eta x`. -/
theorem isVCompact_lifting_iff_eq_bot_or_eta {l : Lifting.{v, u} X} :
    IsVCompact.{v} l ↔ l = ⊥ ∨ ∃ x : X, l = Lifting.eta x := by
  rw [isVCompact_lifting_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨p | np⟩; exacts [Or.inr ⟨l.liftValue p, Lifting.eq_eta_of_el l p⟩,
      Or.inl (Lifting.eq_bot_iff.mpr fun h ↦ PEmpty.elim (np ⟨⟨h⟩⟩))]
  · rintro (rfl | ⟨_, rfl⟩)
    exacts [⟨Sum.inr fun p ↦ False.elim (Lifting.not_hold_isDefined_bot p.down.down)⟩,
      ⟨Sum.inl Lifting.topEl.{v}⟩]
end OmegaAndLiftingCompact

/-! ## Kuratowski finite subsets and compact elements in `Powerset` -/

/-- `Powerset.{t, u} X` is a `t`-dcpo with pointwise union suprema. -/
instance instIsVdcpoPowerset.{t, u} {X : Type u} : IsVdcpo.{t, max u (t + 1)} (Powerset.{t, u} X) :=
  ⟨fun α _ ↦ ⟨powersetSup α, isSupFamily_powersetSup α⟩⟩
/-- Total space `Σ x : X, (A x).El` of a `t`-valued subset `A : Powerset.{t, u} X`. -/
def SubsetTotalSpace.{t, u} {X : Type u} (A : Powerset.{t, u} X) : Type (max u t) := Σ x, (A x).El
@[ext] theorem SubsetTotalSpace.ext.{t, u} {X : Type u} {A : Powerset.{t, u} X}
    {w₁ w₂ : SubsetTotalSpace A} (h : w₁.1 = w₂.1) : w₁ = w₂ := by
  rcases w₁ with ⟨x₁, p₁⟩; rcases w₂ with ⟨_, p₂⟩; cases h
  exact congrArg (Sigma.mk x₁) (Subsingleton.elim p₁ p₂)
/-- A type `X` is Kuratowski finite if it admits a surjection from `Fin n` for some `n : ℕ`. -/
def IsKuratowskiFinite.{u} (X : Type u) : Prop := ∃ (n : ℕ) (f : Fin n → X), Function.Surjective f
/-- `Trunc (Σ n : ℕ, SurjectionType (Fin n) X)` witness type for Kuratowski finiteness of `X`. -/
def KuratowskiFiniteData.{u} (X : Type u) : Type u := Trunc (Σ n : ℕ, SurjectionType (Fin n) X)
instance instSubsingletonKuratowskiFiniteData.{u} (X : Type u) :
    Subsingleton (KuratowskiFiniteData X) := inferInstanceAs (Subsingleton (Trunc _))
theorem nonempty_kuratowskiFiniteData_iff.{u} {X : Type u} :
    Nonempty (KuratowskiFiniteData X) ↔ IsKuratowskiFinite X :=
  nonempty_trunc_iff.trans ⟨fun ⟨⟨n, f, hf⟩⟩ ↦ ⟨n, f, isSurjection_iff_surjective.mp hf⟩,
    fun ⟨n, f, hf⟩ ↦ ⟨⟨n, f, isSurjection_iff_surjective.mpr hf⟩⟩⟩
/-- A subset `A : Powerset.{t, u} X` is Kuratowski finite if `SubsetTotalSpace A` is. -/
def IsKuratowskiFiniteSubset.{t, u} {X : Type u} (A : Powerset.{t, u} X) : Prop :=
  IsKuratowskiFinite (SubsetTotalSpace A)
/-- Canonical map `β : List X → Powerset.{u, u} X` sending `l` to `x ↦ Omega.mkProp (x ∈ l)`. -/
def listToPowerset.{u} {X : Type u} (l : List X) : Powerset.{u, u} X :=
  fun x ↦ Omega.mkProp.{u} (x ∈ l)

section KuratowskiAndPowerset
universe t u
variable {X : Type u}
theorem isKuratowskiFiniteSubset_empty :
    IsKuratowskiFiniteSubset (emptyPowerset : Powerset.{t, u} X) :=
  ⟨0, Fin.elim0, fun ⟨x, hx⟩ ↦ False.elim (not_hold_emptyPowerset x hx.down.down)⟩
theorem isKuratowskiFiniteSubset_bot : IsKuratowskiFiniteSubset (⊥ : Powerset.{t, u} X) :=
  isKuratowskiFiniteSubset_empty
theorem isKuratowskiFiniteSubset_singleton (x : X) :
    IsKuratowskiFiniteSubset (singletonPowerset x : Powerset.{t, u} X) :=
  ⟨1, fun _ ↦ ⟨x, ⟨⟨(hold_singletonPowerset x x).mpr rfl⟩⟩⟩, fun ⟨y, hy⟩ ↦
    ⟨⟨0, Nat.zero_lt_one⟩, SubsetTotalSpace.ext ((hold_singletonPowerset x y).mp hy.down.down)⟩⟩
/-- Kuratowski finite subsets are closed under binary union `unionPowerset`. -/
theorem IsKuratowskiFiniteSubset.union {A B : Powerset.{t, u} X}
    (hA : IsKuratowskiFiniteSubset A) (hB : IsKuratowskiFiniteSubset B) :
    IsKuratowskiFiniteSubset (unionPowerset A B) := by
  obtain ⟨n, σ, hσ⟩ := hA; obtain ⟨m, τ, hτ⟩ := hB
  let sX : Fin n → X := fun i ↦ (σ i).1; let tX : Fin m → X := fun j ↦ (τ j).1
  let patchVal : Fin (n + m) → X := fun i ↦
    if h : i.1 < n then sX ⟨i.1, h⟩
    else tX ⟨i.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.2⟩
  have hmem : ∀ i : Fin (n + m), (unionPowerset A B (patchVal i)).Hold := fun i ↦ by
    dsimp only [patchVal]; split_ifs with h
    exacts [(hold_unionPowerset A B _).mpr (Or.inl (σ ⟨i.1, h⟩).2.down.down),
            (hold_unionPowerset A B _).mpr (Or.inr (τ ⟨i.1 - n, _⟩).2.down.down)]
  refine ⟨n + m, fun i ↦ ⟨patchVal i, ⟨⟨hmem i⟩⟩⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  rcases (hold_unionPowerset A B x).mp hx.down.down with hAx | hBx
  · obtain ⟨i, hi⟩ := hσ ⟨x, ⟨⟨hAx⟩⟩⟩
    refine ⟨⟨i.1, Nat.lt_add_right m i.2⟩, SubsetTotalSpace.ext ?_⟩
    change patchVal ⟨i.1, Nat.lt_add_right m i.2⟩ = x; dsimp only [patchVal]
    split_ifs with h; exacts [congrArg Sigma.fst hi, False.elim (h i.2)]
  · obtain ⟨j, hj⟩ := hτ ⟨x, ⟨⟨hBx⟩⟩⟩
    have hlt : ¬ n + j.1 < n := Nat.not_lt.mpr (Nat.le_add_right n j.1)
    refine ⟨⟨n + j.1, Nat.add_lt_add_left j.2 n⟩, SubsetTotalSpace.ext ?_⟩
    change patchVal ⟨n + j.1, Nat.add_lt_add_left j.2 n⟩ = x; dsimp only [patchVal]; split_ifs
    have hj_eq : (⟨n + j.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt)
        (Nat.add_lt_add_left j.2 n)⟩ : Fin m) = j := Fin.ext (Nat.add_sub_cancel_left n j.1)
    exact (congrArg tX hj_eq).trans (congrArg Sigma.fst hj)
private def finEnumPowerset : ∀ {n : ℕ}, (Fin n → X) → Powerset.{t, u} X
  | 0, _ => emptyPowerset
  | _ + 1, f => unionPowerset (singletonPowerset (f 0)) (finEnumPowerset fun i ↦ f i.succ)
private theorem hold_finEnumPowerset : ∀ {n : ℕ} (f : Fin n → X) (x : X),
    (finEnumPowerset.{t, u} f x).Hold ↔ ∃ i : Fin n, f i = x
  | 0, _, _ => ⟨fun h ↦ False.elim (not_hold_emptyPowerset _ h), fun ⟨i, _⟩ ↦ Fin.elim0 i⟩
  | _ + 1, f, x => by
    rw [finEnumPowerset, hold_unionPowerset, hold_singletonPowerset, hold_finEnumPowerset]
    exact ⟨fun | Or.inl h0 => ⟨0, h0⟩ | Or.inr ⟨i, hi⟩ => ⟨i.succ, hi⟩,
      fun ⟨i, hi⟩ ↦ Fin.cases (fun h0 ↦ Or.inl h0) (fun j hj ↦ Or.inr ⟨j, hj⟩) i hi⟩
/-- Induction principle for Kuratowski finite subsets across empty, singleton, and binary unions. -/
theorem kuratowskiFiniteSubset_induction {Q : Powerset.{t, u} X → Prop}
    (hempty : Q emptyPowerset) (hsingle : ∀ x : X, Q (singletonPowerset x))
    (hunion : ∀ {A B : Powerset.{t, u} X}, Q A → Q B → Q (unionPowerset A B))
    {A : Powerset.{t, u} X} (hA : IsKuratowskiFiniteSubset A) : Q A := by
  obtain ⟨n, σ, hσ⟩ := hA; let f : Fin n → X := fun i ↦ (σ i).1
  have hQ : ∀ {m : ℕ} (g : Fin m → X), Q (finEnumPowerset g) := fun {m} ↦ by
    induction m with
    | zero => exact fun _ ↦ hempty
    | succ _ ih => exact fun g ↦ hunion (hsingle (g 0)) (ih fun i ↦ g i.succ)
  have hAeq : A = finEnumPowerset f := Powerset.ext fun x ↦ by
    rw [hold_finEnumPowerset]
    exact ⟨fun hx ↦ let ⟨i, hi⟩ := hσ ⟨x, ⟨⟨hx⟩⟩⟩; ⟨i, congrArg Sigma.fst hi⟩,
      fun ⟨i, hi⟩ ↦ hi ▸ (σ i).2.down.down⟩
  exact hAeq ▸ hQ f
@[simp] theorem hold_listToPowerset (l : List X) (x : X) : (listToPowerset l x).Hold ↔ x ∈ l := .rfl
theorem listToPowerset_nil : (listToPowerset ([] : List X) : Powerset.{u, u} X) = emptyPowerset :=
  Powerset.ext fun _ ↦ by simp
theorem listToPowerset_cons (x : X) (l : List X) :
    listToPowerset (x :: l) = unionPowerset (singletonPowerset x) (listToPowerset l) :=
  Powerset.ext fun _ ↦ by simp [eq_comm]
theorem listToPowerset_append (l₁ l₂ : List X) :
    listToPowerset (l₁ ++ l₂) = unionPowerset (listToPowerset l₁) (listToPowerset l₂) :=
  Powerset.ext fun _ ↦ by simp
theorem isKuratowskiFiniteSubset_listToPowerset (l : List X) :
    IsKuratowskiFiniteSubset (listToPowerset l) := by
  induction l with
  | nil => rw [listToPowerset_nil]; exact isKuratowskiFiniteSubset_empty
  | cons x l ih => rw [listToPowerset_cons]; exact (isKuratowskiFiniteSubset_singleton x).union ih
/-- `A : Powerset.{u, u} X` is Kuratowski finite iff it lies in the image of `listToPowerset`. -/
theorem isKuratowskiFiniteSubset_iff_exists_list {A : Powerset.{u, u} X} :
    IsKuratowskiFiniteSubset A ↔ ∃ l : List X, A = listToPowerset l :=
  ⟨kuratowskiFiniteSubset_induction (Q := fun B ↦ ∃ l : List X, B = listToPowerset l)
    ⟨[], listToPowerset_nil.symm⟩ (fun x ↦ ⟨[x], Powerset.ext fun _ ↦ by simp [eq_comm]⟩)
    (fun ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ ↦ ⟨l₁ ++ l₂, h₁ ▸ h₂ ▸ (listToPowerset_append l₁ l₂).symm⟩),
   fun ⟨l, hl⟩ ↦ hl ▸ isKuratowskiFiniteSubset_listToPowerset l⟩
theorem isLUB_unionPowerset {A B : Powerset.{t, u} X} : IsLUB {A, B} (unionPowerset A B) :=
  ⟨by rintro C (rfl | rfl) x hx; exacts [(hold_unionPowerset C B x).mpr (Or.inl hx),
      (hold_unionPowerset A C x).mpr (Or.inr hx)],
   fun _ hC x hx ↦ match (hold_unionPowerset A B x).mp hx with
    | Or.inl hAx => hC (Set.mem_insert A {B}) x hAx
    | Or.inr hBx => hC (Set.mem_insert_of_mem A (Set.mem_singleton B)) x hBx⟩
theorem isVCompact_singletonPowerset (x : X) :
    IsVCompact.{t} (singletonPowerset x : Powerset.{t, u} X) := by
  intro _ α hα hx; rw [IsSupFamily.dirSup_eq hα (isSupFamily_powersetSup α)] at hx
  obtain ⟨i, hi⟩ := (hold_powersetSup α x).mp
    (Powerset.le_iff.mp hx x ((hold_singletonPowerset x x).mpr rfl))
  exact ⟨i, Powerset.le_iff.mpr fun y hy ↦ (hold_singletonPowerset x y).mp hy ▸ hi⟩
theorem isVCompact_unionPowerset {A B : Powerset.{t, u} X}
    (hA : IsVCompact.{t} A) (hB : IsVCompact.{t} B) : IsVCompact.{t} (unionPowerset A B) :=
  isVCompact_of_isLUB_pair isLUB_unionPowerset hA hB
theorem IsKuratowskiFiniteSubset.isVCompact {A : Powerset.{t, u} X}
    (hA : IsKuratowskiFiniteSubset A) : IsVCompact.{t} A :=
  kuratowskiFiniteSubset_induction (show IsVCompact.{t} (⊥ : Powerset.{t, u} X) from isVCompact_bot)
    isVCompact_singletonPowerset (fun h₁ h₂ ↦ isVCompact_unionPowerset h₁ h₂) hA
/-- Canonical `Type u`-indexed family of list-enumerated subsets contained in `A`. -/
def listApproxPowerset (A : Powerset.{u, u} X)
    (w : { l : List X // listToPowerset l ≤ A }) : Powerset.{u, u} X := listToPowerset w.1
theorem isDirectedFamily_listApproxPowerset (A : Powerset.{u, u} X) :
    IsDirectedFamily (listApproxPowerset A) :=
  ⟨⟨⟨[], Powerset.le_iff.mpr fun _ h ↦ False.elim (List.not_mem_nil h)⟩⟩,
   fun ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ ↦ ⟨⟨l₁ ++ l₂, listToPowerset_append l₁ l₂ ▸
      isLUB_unionPowerset.2 fun _ hC ↦ by rcases hC with rfl | rfl <;> assumption⟩,
    Powerset.le_iff.mpr fun _ hx ↦ List.mem_append_left l₂ hx,
    Powerset.le_iff.mpr fun _ hx ↦ List.mem_append_right l₁ hx⟩⟩
theorem isSupFamily_listApproxPowerset (A : Powerset.{u, u} X) :
    IsSupFamily (listApproxPowerset A) A :=
  ⟨fun w ↦ w.2, fun _ hB ↦ Powerset.le_iff.mpr fun x hx ↦
    Powerset.le_iff.mp (hB ⟨[x], Powerset.le_iff.mpr fun _ hy ↦ List.mem_singleton.mp hy ▸ hx⟩) x
      (List.mem_singleton_self x)⟩
/-- Family of all Kuratowski finite `⊆`-approximants of `A : Powerset.{u, u} X`. -/
def kuratowskiApproxPowerset (A : Powerset.{u, u} X)
    (w : { B : Powerset.{u, u} X // IsKuratowskiFiniteSubset B ∧ B ≤ A }) : Powerset.{u, u} X := w.1
theorem isDirectedFamily_kuratowskiApproxPowerset (A : Powerset.{u, u} X) :
    IsDirectedFamily (kuratowskiApproxPowerset A) :=
  ⟨⟨⟨emptyPowerset, isKuratowskiFiniteSubset_empty, bot_le⟩⟩, fun ⟨B₁, hB₁, h₁⟩ ⟨B₂, hB₂, h₂⟩ ↦
    ⟨⟨unionPowerset B₁ B₂, hB₁.union hB₂,
      isLUB_unionPowerset.2 fun _ hC ↦ by rcases hC with rfl | rfl <;> assumption⟩,
     isLUB_unionPowerset.1 (Set.mem_insert B₁ {B₂}),
     isLUB_unionPowerset.1 (Set.mem_insert_of_mem B₁ (Set.mem_singleton B₂))⟩⟩
/-- Every `A : Powerset.{u, u} X` is the supremum of its Kuratowski finite `⊆`-approximants. -/
theorem isSupFamily_kuratowskiApproxPowerset (A : Powerset.{u, u} X) :
    IsSupFamily (kuratowskiApproxPowerset A) A :=
  ⟨fun w ↦ w.2.2, fun _ hC ↦ Powerset.le_iff.mpr fun x hx ↦
    Powerset.le_iff.mp (hC ⟨singletonPowerset x, isKuratowskiFiniteSubset_singleton x,
      Powerset.le_iff.mpr fun y hy ↦ (hold_singletonPowerset x y).mp hy ▸ hx⟩) x
      ((hold_singletonPowerset x x).mpr rfl)⟩
/-- The `u`-compact elements of `Powerset.{u, u} X` are precisely the Kuratowski finite subsets. -/
theorem isVCompact_powerset_iff {A : Powerset.{u, u} X} :
    IsVCompact.{u} A ↔ IsKuratowskiFiniteSubset A := by
  refine ⟨fun hA ↦ ?_, IsKuratowskiFiniteSubset.isVCompact⟩
  have hsup := IsSupFamily.dirSup_eq (isDirectedFamily_listApproxPowerset A)
    (isSupFamily_listApproxPowerset A)
  obtain ⟨⟨l, hl⟩, hAl⟩ := hA (listApproxPowerset A) (isDirectedFamily_listApproxPowerset A) hsup.ge
  exact isKuratowskiFiniteSubset_iff_exists_list.mpr ⟨l, le_antisymm hAl hl⟩
end KuratowskiAndPowerset

/-! ## The `v`-ind-completion -/

/-- The `v`-ind-completion of a preordered type `X`, consisting of `Type v` directed families. -/
structure VInd.{v, u} (X : Type u) [Preorder X] : Type (max (v + 1) u) where
  /-- Index type in `Type v` of the directed family. -/
  Idx : Type v
  /-- Underlying indexed family `Idx → X`. -/
  fam : Idx → X
  /-- Proof that `fam` is a directed family in `X`. -/
  directed : IsDirectedFamily fam
/-- Cofinality preorder on `VInd.{v, u} X`: `α ≤ β` iff `∀ i, ∃ j, α.fam i ≤ β.fam j`. -/
instance instPreorderVInd.{v, u} {X : Type u} [Preorder X] : Preorder (VInd.{v, u} X) where
  le α β := ∀ i : α.Idx, ∃ j : β.Idx, α.fam i ≤ β.fam j
  le_refl _ i := ⟨i, le_rfl⟩
  le_trans _ _ _ h₁ h₂ i := let ⟨j, hij⟩ := h₁ i; let ⟨k, hjk⟩ := h₂ j; ⟨k, hij.trans hjk⟩

section VIndPreorder
universe v u
variable {X : Type u} [Preorder X]
@[simp] theorem VInd.le_iff {α β : VInd.{v, u} X} :
    α ≤ β ↔ ∀ i : α.Idx, ∃ j : β.Idx, α.fam i ≤ β.fam j := Iff.rfl
/-- Singleton directed family `PUnit.{v + 1} → X` constantly equal to `x`. -/
def VInd.singleton (x : X) : VInd.{v, u} X := ⟨PUnit.{v + 1}, fun _ ↦ x, isDirectedFamily_punit x⟩
/-- Dependent-sum flattening `Σ i : I, (α i).Idx → X` of a `v`-directed family in `VInd X`. -/
def VInd.sigmaSup {I : Type v} (α : I → VInd.{v, u} X)
    (hα : IsDirectedFamily α) : VInd.{v, u} X where
  Idx := Σ i : I, (α i).Idx
  fam w := (α w.1).fam w.2
  directed := ⟨let ⟨i₀⟩ := hα.nonempty; let ⟨j₀⟩ := (α i₀).directed.nonempty; ⟨⟨i₀, j₀⟩⟩,
    fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ let ⟨i, hi₁, hi₂⟩ := hα.semidirected i₁ i₂
      let ⟨j₁', hj₁'⟩ := hi₁ j₁; let ⟨j₂', hj₂'⟩ := hi₂ j₂
      let ⟨j, hk₁, hk₂⟩ := (α i).directed.semidirected j₁' j₂'
      ⟨⟨i, j⟩, hj₁'.trans hk₁, hj₂'.trans hk₂⟩⟩
theorem VInd.isSupFamily_sigmaSup {I : Type v} (α : I → VInd.{v, u} X)
    (hα : IsDirectedFamily α) : IsSupFamily α (VInd.sigmaSup α hα) :=
  ⟨fun i j ↦ ⟨⟨i, j⟩, le_rfl⟩, fun _ hβ ⟨i, j⟩ ↦ hβ i j⟩
/-- The `v`-ind-completion `VInd.{v, u} X` of any preorder `X` is `v`-directed complete. -/
theorem VInd.exists_sup_of_directed {I : Type v} (α : I → VInd.{v, u} X)
    (hα : IsDirectedFamily α) : ∃ γ : VInd.{v, u} X, IsSupFamily α γ :=
  ⟨VInd.sigmaSup α hα, VInd.isSupFamily_sigmaSup α hα⟩
end VIndPreorder

/-- Monotone directed-supremum map `⨆ : VInd.{v, u} D →o D` on a `v`-dcpo `D`. -/
noncomputable def vIndSup.{v, u} {D : Type u} [PartialOrder D] [IsVdcpo.{v} D] :
    VInd.{v, u} D →o D :=
  ⟨fun α ↦ dirSup α.fam α.directed, fun α β h ↦ dirSup_le α.fam α.directed fun i ↦
    let ⟨j, hij⟩ := h i; hij.trans (le_dirSup β.fam β.directed j)⟩
/-- `α : VInd.{v, u} D` approximates `x : D` if each `α.fam i` is way below `x` and `⨆ α = x`. -/
def ApproximatesFamily.{v, u} {D : Type u} [PartialOrder D] [IsVdcpo.{v} D]
    (α : VInd.{v, u} D) (x : D) : Prop :=
  (∀ i : α.Idx, VWayBelow.{v, u} (α.fam i) x) ∧ IsSupFamily α.fam x
/-- `α : VInd.{v, u} D` is left adjunct to `x : D` if `∀ β, α ≤ β ↔ x ≤ vIndSup β`. -/
def IsLeftAdjunctInd.{v, u} {D : Type u} [PartialOrder D] [IsVdcpo.{v} D]
    (α : VInd.{v, u} D) (x : D) : Prop := ∀ β : VInd.{v, u} D, α ≤ β ↔ x ≤ vIndSup β

section VIndDcpo
universe v u
variable {D : Type u} [PartialOrder D] [IsVdcpo.{v} D]
theorem vIndSup_apply (α : VInd.{v, u} D) : vIndSup α = dirSup α.fam α.directed := rfl
@[simp] theorem vIndSup_singleton (x : D) : vIndSup (VInd.singleton.{v} x) = x :=
  dirSup_const x (isDirectedFamily_punit x)
theorem ApproximatesFamily.vWayBelow {α : VInd.{v, u} D} {x : D}
    (h : ApproximatesFamily α x) (i : α.Idx) : VWayBelow.{v} (α.fam i) x := h.1 i
theorem ApproximatesFamily.isSupFamily {α : VInd.{v, u} D} {x : D}
    (h : ApproximatesFamily α x) : IsSupFamily α.fam x := h.2
theorem ApproximatesFamily.vIndSup_eq {α : VInd.{v, u} D} {x : D}
    (h : ApproximatesFamily α x) : vIndSup α = x := IsSupFamily.dirSup_eq α.directed h.2
/-- A directed family `α` approximates `x` if and only if it is left adjunct to `x`. -/
theorem approximatesFamily_iff_isLeftAdjunctInd {α : VInd.{v, u} D} {x : D} :
    ApproximatesFamily α x ↔ IsLeftAdjunctInd α x := by
  refine ⟨fun h β ↦ ⟨fun hαβ ↦ h.vIndSup_eq ▸ vIndSup.monotone hαβ,
    fun hx i ↦ h.vWayBelow i β.fam β.directed hx⟩,
    fun hadj ↦ ⟨fun i _ γ hγ hx ↦ (hadj ⟨_, γ, hγ⟩).mpr hx i, ?_⟩⟩
  have hα_le := (hadj (VInd.singleton.{v} x)).mpr (by rw [vIndSup_singleton])
  exact (dirSup_eq_iff α.fam α.directed).mp
    (le_antisymm (dirSup_le α.fam α.directed fun i ↦ (hα_le i).choose_spec) ((hadj α).mp le_rfl))
/-- `L : D → VInd.{v, u} D` satisfies `GaloisConnection L vIndSup` iff `L x` approximates `x`. -/
theorem galoisConnection_vIndSup_iff {L : D → VInd.{v, u} D} :
    GaloisConnection L vIndSup ↔ ∀ x : D, ApproximatesFamily (L x) x :=
  forall_congr' fun _ ↦ approximatesFamily_iff_isLeftAdjunctInd.symm
theorem leftAdjoint_vIndSup_le_iff {L : D → VInd.{v, u} D}
    (hL : GaloisConnection L vIndSup) {x y : D} : L x ≤ L y ↔ x ≤ y :=
  (hL x (L y)).trans (by rw [(galoisConnection_vIndSup_iff.mp hL y).vIndSup_eq])
theorem leftAdjoint_vIndSup_monotone {L : D → VInd.{v, u} D}
    (hL : GaloisConnection L vIndSup) : Monotone L :=
  fun _ _ h ↦ (leftAdjoint_vIndSup_le_iff hL).mpr h
theorem leftAdjoint_vIndSup_reflects {L : D → VInd.{v, u} D}
    (hL : GaloisConnection L vIndSup) {x y : D} (h : L x ≤ L y) : x ≤ y :=
  (leftAdjoint_vIndSup_le_iff hL).mp h
end VIndDcpo

/-! ## Structurally continuous and continuous `v`-dcpos -/

/-- Structural continuity equipment on a `v`-dcpo `D`, giving an approximating family per `x`. -/
structure StructurallyContinuous.{v, u} (D : Type u) [PartialOrder D] [IsVdcpo.{v} D] :
    Type (max (v + 1) u) where
  /-- Specified approximating `v`-directed family for each element of `D`. -/
  approx : D → VInd.{v, u} D
  /-- Proof that `approx x` approximates `x` for every `x : D`. -/
  isApprox : ∀ x : D, ApproximatesFamily (approx x) x
/-- A `v`-dcpo `D` is continuous if `Trunc (StructurallyContinuous.{v, u} D)` is inhabited. -/
def IsContinuousVdcpo.{v, u} (D : Type u) [PartialOrder D] [IsVdcpo.{v} D] : Prop :=
  Nonempty (Trunc (StructurallyContinuous.{v, u} D))
/-- Equivalence between `StructurallyContinuous D` and specified left adjoints to `vIndSup`. -/
def structurallyContinuousEquivLeftAdjoint.{v, u} (D : Type u) [PartialOrder D] [IsVdcpo.{v} D] :
    StructurallyContinuous.{v, u} D ≃ { L : D →o VInd.{v, u} D // GaloisConnection L vIndSup } :=
  ⟨fun sc ↦ let hgc := galoisConnection_vIndSup_iff.mpr sc.isApprox
      ⟨⟨sc.approx, leftAdjoint_vIndSup_monotone hgc⟩, hgc⟩,
   fun w ↦ ⟨w.1, galoisConnection_vIndSup_iff.mp w.2⟩,
   fun sc ↦ by cases sc; rfl, fun _ ↦ Subtype.ext (OrderHom.ext _ _ rfl)⟩

section ContinuousAPI
universe v u u₂
variable {D : Type u} {E : Type u₂} [PartialOrder D] [PartialOrder E]
  [IsVdcpo.{v} D] [IsVdcpo.{v} E]
@[ext] theorem StructurallyContinuous.ext {sc₁ sc₂ : StructurallyContinuous.{v, u} D}
    (h : ∀ x : D, sc₁.approx x = sc₂.approx x) : sc₁ = sc₂ := by
  have heq := funext h; cases sc₁; cases sc₂; cases heq; rfl
theorem StructurallyContinuous.vWayBelow (sc : StructurallyContinuous.{v, u} D) (x : D)
    (i : (sc.approx x).Idx) : VWayBelow.{v} ((sc.approx x).fam i) x := (sc.isApprox x).vWayBelow i
theorem StructurallyContinuous.isSupFamily (sc : StructurallyContinuous.{v, u} D) (x : D) :
    IsSupFamily (sc.approx x).fam x := (sc.isApprox x).isSupFamily
@[simp] theorem StructurallyContinuous.dirSup_approx (sc : StructurallyContinuous.{v, u} D)
    (x : D) : dirSup (sc.approx x).fam (sc.approx x).directed = x := (sc.isApprox x).vIndSup_eq
@[simp] theorem StructurallyContinuous.vIndSup_approx (sc : StructurallyContinuous.{v, u} D)
    (x : D) : vIndSup (sc.approx x) = x := (sc.isApprox x).vIndSup_eq
theorem isContinuousVdcpo_iff_nonempty :
    IsContinuousVdcpo.{v, u} D ↔ Nonempty (StructurallyContinuous.{v, u} D) := nonempty_trunc_iff
theorem StructurallyContinuous.isContinuousVdcpo (sc : StructurallyContinuous.{v, u} D) :
    IsContinuousVdcpo.{v, u} D := ⟨Trunc.mk sc⟩
/-- Continuity of a `v`-dcpo `D` is equivalent to an unspecified left adjoint to `vIndSup`. -/
theorem isContinuousVdcpo_iff_exists_leftAdjoint :
    IsContinuousVdcpo.{v, u} D ↔ ∃ L : D →o VInd.{v, u} D, GaloisConnection L vIndSup := by
  rw [isContinuousVdcpo_iff_nonempty, (structurallyContinuousEquivLeftAdjoint D).nonempty_congr]
  exact ⟨fun ⟨⟨L, hL⟩⟩ ↦ ⟨L, hL⟩, fun ⟨L, hL⟩ ↦ ⟨⟨L, hL⟩⟩⟩
theorem StructurallyContinuous.le_iff_forall_approx_le (sc : StructurallyContinuous.{v, u} D)
    {x y : D} : x ≤ y ↔ ∀ i : (sc.approx x).Idx, (sc.approx x).fam i ≤ y :=
  ⟨fun hxy i ↦ ((sc.isSupFamily x).1 i).trans hxy, fun h ↦ (sc.isSupFamily x).2 y h⟩
theorem StructurallyContinuous.le_iff_forall_approx_vWayBelow
    (sc : StructurallyContinuous.{v, u} D) {x y : D} :
    x ≤ y ↔ ∀ i : (sc.approx x).Idx, VWayBelow.{v} ((sc.approx x).fam i) y :=
  ⟨fun hxy i ↦ (sc.vWayBelow x i).trans_le hxy,
   fun h ↦ sc.le_iff_forall_approx_le.mpr fun i ↦ (h i).le⟩
/-- In a structurally continuous `v`-dcpo, `x ≤ y` iff `∀ z, VWayBelow z x → VWayBelow z y`. -/
theorem StructurallyContinuous.le_iff_forall_vWayBelow (sc : StructurallyContinuous.{v, u} D)
    {x y : D} : x ≤ y ↔ ∀ z : D, VWayBelow.{v} z x → VWayBelow.{v} z y :=
  ⟨fun hxy _ hzx ↦ hzx.trans_le hxy,
   fun h ↦ sc.le_iff_forall_approx_vWayBelow.mpr fun i ↦ h _ (sc.vWayBelow x i)⟩
theorem IsContinuousVdcpo.le_iff_forall_vWayBelow (hc : IsContinuousVdcpo.{v, u} D) {x y : D} :
    x ≤ y ↔ ∀ z : D, VWayBelow.{v} z x → VWayBelow.{v} z y :=
  let ⟨sc⟩ := isContinuousVdcpo_iff_nonempty.mp hc; sc.le_iff_forall_vWayBelow
/-- `VWayBelow x y` iff `x` lies below some approximant `(sc.approx y).fam i`. -/
theorem StructurallyContinuous.vWayBelow_iff_exists_le_approx
    (sc : StructurallyContinuous.{v, u} D) {x y : D} :
    VWayBelow.{v} x y ↔ ∃ i : (sc.approx y).Idx, x ≤ (sc.approx y).fam i :=
  ⟨fun hxy ↦ hxy (sc.approx y).fam (sc.approx y).directed (sc.dirSup_approx y).ge,
   fun ⟨i, hi⟩ ↦ le_trans_vWayBelow hi (sc.vWayBelow y i)⟩
/-- Nullary interpolation on a structurally continuous `v`-dcpo. -/
theorem StructurallyContinuous.exists_vWayBelow (sc : StructurallyContinuous.{v, u} D) (x : D) :
    ∃ y : D, VWayBelow.{v} y x :=
  let ⟨i⟩ := (sc.approx x).directed.nonempty; ⟨(sc.approx x).fam i, sc.vWayBelow x i⟩
theorem IsContinuousVdcpo.exists_vWayBelow (hc : IsContinuousVdcpo.{v, u} D) (x : D) :
    ∃ y : D, VWayBelow.{v} y x :=
  let ⟨sc⟩ := isContinuousVdcpo_iff_nonempty.mp hc; sc.exists_vWayBelow x
/-- Unary interpolation on a structurally continuous `v`-dcpo via `VInd.sigmaSup` in `VInd D`. -/
theorem StructurallyContinuous.exists_vWayBelow_between (sc : StructurallyContinuous.{v, u} D)
    {x y : D} (hxy : VWayBelow.{v} x y) : ∃ z : D, VWayBelow.{v} x z ∧ VWayBelow.{v} z y := by
  let β : (sc.approx y).Idx → VInd.{v, u} D := fun i ↦ sc.approx ((sc.approx y).fam i)
  have hβ : IsDirectedFamily β := ⟨(sc.approx y).directed.nonempty, fun i₁ i₂ ↦
    let ⟨i, hi₁, hi₂⟩ := (sc.approx y).directed.semidirected i₁ i₂
    ⟨i, fun j₁ ↦ sc.vWayBelow_iff_exists_le_approx.mp
        ((sc.vWayBelow ((sc.approx y).fam i₁) j₁).trans_le hi₁),
      fun j₂ ↦ sc.vWayBelow_iff_exists_le_approx.mp
        ((sc.vWayBelow ((sc.approx y).fam i₂) j₂).trans_le hi₂)⟩⟩
  let γ : VInd.{v, u} D := VInd.sigmaSup β hβ
  obtain ⟨⟨i, j⟩, hxij⟩ := hxy γ.fam γ.directed (sc.le_iff_forall_approx_le.mpr fun i ↦
    sc.le_iff_forall_approx_le.mpr fun j ↦ le_dirSup γ.fam γ.directed ⟨i, j⟩)
  exact ⟨(sc.approx y).fam i, le_trans_vWayBelow hxij (sc.vWayBelow ((sc.approx y).fam i) j),
    sc.vWayBelow y i⟩
theorem IsContinuousVdcpo.exists_vWayBelow_between (hc : IsContinuousVdcpo.{v, u} D)
    {x y : D} (hxy : VWayBelow.{v} x y) : ∃ z : D, VWayBelow.{v} x z ∧ VWayBelow.{v} z y :=
  let ⟨sc⟩ := isContinuousVdcpo_iff_nonempty.mp hc; sc.exists_vWayBelow_between hxy
/-- Binary interpolation on a structurally continuous `v`-dcpo. -/
theorem StructurallyContinuous.exists_vWayBelow_binary (sc : StructurallyContinuous.{v, u} D)
    {x₁ x₂ z : D} (h₁ : VWayBelow.{v} x₁ z) (h₂ : VWayBelow.{v} x₂ z) :
    ∃ y : D, VWayBelow.{v} x₁ y ∧ VWayBelow.{v} x₂ y ∧ VWayBelow.{v} y z := by
  obtain ⟨d₁, hx₁d₁, hd₁z⟩ := sc.exists_vWayBelow_between h₁
  obtain ⟨d₂, hx₂d₂, hd₂z⟩ := sc.exists_vWayBelow_between h₂
  obtain ⟨i₁, hi₁⟩ := sc.vWayBelow_iff_exists_le_approx.mp hd₁z
  obtain ⟨i₂, hi₂⟩ := sc.vWayBelow_iff_exists_le_approx.mp hd₂z
  obtain ⟨i, h₁i, h₂i⟩ := (sc.approx z).directed.semidirected i₁ i₂
  exact ⟨(sc.approx z).fam i, hx₁d₁.trans_le (hi₁.trans h₁i), hx₂d₂.trans_le (hi₂.trans h₂i),
    sc.vWayBelow z i⟩
theorem IsContinuousVdcpo.exists_vWayBelow_binary (hc : IsContinuousVdcpo.{v, u} D)
    {x₁ x₂ z : D} (h₁ : VWayBelow.{v} x₁ z) (h₂ : VWayBelow.{v} x₂ z) :
    ∃ y : D, VWayBelow.{v} x₁ y ∧ VWayBelow.{v} x₂ y ∧ VWayBelow.{v} y z :=
  let ⟨sc⟩ := isContinuousVdcpo_iff_nonempty.mp hc; sc.exists_vWayBelow_binary h₁ h₂
/-- Structural continuity transfers along any Scott continuous retract `VScottRetract.{v} D E`. -/
def StructurallyContinuous.ofScottRetract (sr : VScottRetract.{v} D E)
    (scE : StructurallyContinuous.{v, u₂} E) : StructurallyContinuous.{v, u} D where
  approx x := let α := scE.approx (sr.sec x)
    ⟨α.Idx, sr.ret ∘ α.fam, α.directed.comp_monotone sr.ret.monotone⟩
  isApprox x := ⟨fun i ↦ sr.vWayBelow_ret (scE.vWayBelow (sr.sec x) i), by
    have hcont := sr.ret.continuous (scE.approx (sr.sec x)).fam (scE.approx (sr.sec x)).directed
    rwa [scE.dirSup_approx (sr.sec x), sr.ret_sec x] at hcont⟩
/-- Continuity transfers along any Scott continuous retract `VScottRetract.{v} D E`. -/
theorem IsContinuousVdcpo.ofScottRetract (sr : VScottRetract.{v} D E)
    (hE : IsContinuousVdcpo.{v, u₂} E) : IsContinuousVdcpo.{v, u} D :=
  let ⟨t⟩ := hE; ⟨Trunc.map (StructurallyContinuous.ofScottRetract sr) t⟩
/-- Constructive `LocallySmallOrderData.{v} D` from `v`-smallness data for `VWayBelow`. -/
def StructurallyContinuous.locallySmallOrderData_of_vWayBelow
    (sc : StructurallyContinuous.{v, u} D)
    (hw : ∀ a b : D, Σ T : Type v, T ≃ PLift (VWayBelow.{v} a b)) :
    LocallySmallOrderData.{v, u} D := fun x y ↦
  have _ : ∀ i : (sc.approx x).Idx, Subsingleton (hw ((sc.approx x).fam i) y).1 :=
    fun i ↦ (hw ((sc.approx x).fam i) y).2.injective.subsingleton
  ⟨∀ i : (sc.approx x).Idx, (hw ((sc.approx x).fam i) y).1,
   ⟨fun φ ↦ ⟨sc.le_iff_forall_approx_vWayBelow.mpr fun i ↦ ((hw _ y).2 (φ i)).down⟩,
    fun h i ↦ (hw _ y).2.symm ⟨sc.le_iff_forall_approx_vWayBelow.mp h.down i⟩,
    fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩
theorem StructurallyContinuous.isLocallySmallOrder_iff_vWayBelow_small
    (sc : StructurallyContinuous.{v, u} D) :
    IsLocallySmallOrder.{v, u} D ↔ ∀ x y : D, Small.{v} (PLift (VWayBelow.{v} x y)) := by
  refine ⟨fun hls x y ↦ ?_, fun hwb ↦ (nonempty_locallySmallOrderData_iff D).mp
    ⟨sc.locallySmallOrderData_of_vWayBelow fun a b ↦
      let _ := hwb a b; ⟨Shrink (PLift (VWayBelow.{v} a b)), (equivShrink _).symm⟩⟩⟩
  obtain ⟨hd⟩ := (nonempty_locallySmallOrderData_iff D).mpr hls
  refine nonempty_smallTypeData_iff_small.mp ⟨⟨Trunc (Σ i : (sc.approx y).Idx,
      (hd x ((sc.approx y).fam i)).1),
    ⟨truncRecSubsingleton fun ⟨i, r⟩ ↦
        ⟨sc.vWayBelow_iff_exists_le_approx.mpr ⟨i, ((hd x _).2 r).down⟩⟩,
      fun h ↦ Classical.choice <| nonempty_trunc_iff.mpr <|
        let ⟨i, hi⟩ := sc.vWayBelow_iff_exists_le_approx.mp h.down; ⟨⟨i, (hd x _).2.symm ⟨hi⟩⟩⟩,
      fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩⟩
/-- On a continuous `v`-dcpo, `D` is locally `v`-small iff `VWayBelow.{v}` has `v`-small values. -/
theorem IsContinuousVdcpo.isLocallySmallOrder_iff_vWayBelow_small
    (hc : IsContinuousVdcpo.{v, u} D) :
    IsLocallySmallOrder.{v, u} D ↔ ∀ x y : D, Small.{v} (PLift (VWayBelow.{v} x y)) :=
  let ⟨sc⟩ := isContinuousVdcpo_iff_nonempty.mp hc; sc.isLocallySmallOrder_iff_vWayBelow_small
end ContinuousAPI

/-- At `v = u`, `IsContinuousVdcpo.{u, u} D` coincides with `Order.IsContinuousPreorder D`. -/
theorem isContinuousVdcpo_self_iff_isContinuousPreorder.{u} (D : Type u) [PartialOrder D]
    [IsVdcpo.{u} D] : IsContinuousVdcpo.{u, u} D ↔ Order.IsContinuousPreorder D := by
  rw [Order.isContinuousPreorder_iff]; refine ⟨fun hc ↦ ?_, fun ⟨hne, hdir, hlub⟩ ↦ ?_⟩
  · obtain ⟨sc⟩ := isContinuousVdcpo_iff_nonempty.mp hc
    refine ⟨fun a ↦ let ⟨y, hya⟩ := sc.exists_vWayBelow a; ⟨y, vWayBelow_self_iff_wayBelow.mp hya⟩,
      fun a x₁ hx₁ x₂ hx₂ ↦ ?_, fun a ↦ ⟨fun _ hx ↦ hx.le_of_preorder, fun b hb ↦
        (sc.isSupFamily a).2 b fun i ↦ hb (vWayBelow_self_iff_wayBelow.mp (sc.vWayBelow a i))⟩⟩
    obtain ⟨y, hx₁y, hx₂y, hya⟩ := sc.exists_vWayBelow_binary
      (vWayBelow_self_iff_wayBelow.mpr hx₁) (vWayBelow_self_iff_wayBelow.mpr hx₂)
    exact ⟨y, vWayBelow_self_iff_wayBelow.mp hya, hx₁y.le, hx₂y.le⟩
  · refine StructurallyContinuous.isContinuousVdcpo ⟨fun a ↦ ⟨{ x : D // Order.WayBelow x a },
      Subtype.val, by rw [isDirectedFamily_iff_directedOn_range, Subtype.range_coe_subtype]; exact
        ⟨hne a, hdir a⟩⟩, fun a ↦ ⟨fun w ↦ vWayBelow_self_iff_wayBelow.mpr w.2, by
      rw [isSupFamily_iff_isLUB_range, Subtype.range_coe_subtype]; exact hlub a⟩⟩

/-! ## Pseudocontinuity and the poset reflection of `VInd` -/

/-- A `v`-dcpo `D` is pseudocontinuous if every `x : D` has an unspecified approximating family. -/
def IsPseudocontinuous.{v, u} (D : Type u) [PartialOrder D] [IsVdcpo.{v} D] : Prop :=
  ∀ x : D, Nonempty (Trunc { α : VInd.{v, u} D // ApproximatesFamily α x })
/-- Monotone supremum map `⨆_≈` on the poset reflection `Antisymmetrization (VInd D) (· ≤ ·)`. -/
noncomputable def vIndSupQuot.{v, u} {D : Type u} [PartialOrder D] [IsVdcpo.{v} D] :
    Antisymmetrization (VInd.{v, u} D) (· ≤ ·) →o D :=
  ⟨Quotient.lift vIndSup fun _ _ h ↦ le_antisymm (vIndSup.monotone h.1) (vIndSup.monotone h.2),
   fun a b ↦ Quotient.inductionOn₂' a b fun _ _ h ↦ vIndSup.monotone h⟩

section PseudocontinuousAPI
universe v u
variable {D : Type u} [PartialOrder D] [IsVdcpo.{v} D]
theorem isPseudocontinuous_iff_forall_exists :
    IsPseudocontinuous.{v, u} D ↔ ∀ x : D, ∃ α : VInd.{v, u} D, ApproximatesFamily α x :=
  forall_congr' fun _ ↦ nonempty_trunc_iff.trans ⟨fun ⟨⟨α, hα⟩⟩ ↦ ⟨α, hα⟩, fun ⟨α, hα⟩ ↦ ⟨⟨α, hα⟩⟩⟩
/-- Every continuous `v`-dcpo is pseudocontinuous (proved constructively via `Trunc.map`). -/
theorem IsContinuousVdcpo.isPseudocontinuous (hc : IsContinuousVdcpo.{v, u} D) :
    IsPseudocontinuous.{v, u} D :=
  let ⟨t⟩ := hc; fun x ↦ ⟨Trunc.map (fun sc ↦ ⟨sc.approx x, sc.isApprox x⟩) t⟩
theorem StructurallyContinuous.isPseudocontinuous (sc : StructurallyContinuous.{v, u} D) :
    IsPseudocontinuous.{v, u} D := sc.isContinuousVdcpo.isPseudocontinuous
@[simp] theorem vIndSupQuot_toAntisymmetrization (α : VInd.{v, u} D) :
    vIndSupQuot (toAntisymmetrization (· ≤ ·) α) = vIndSup α := rfl
theorem vIndSupQuot_unique (g : Antisymmetrization (VInd.{v, u} D) (· ≤ ·) →o D)
    (hg : ∀ α : VInd.{v, u} D, g (toAntisymmetrization (· ≤ ·) α) = vIndSup α) :
    g = vIndSupQuot := OrderHom.ext _ _ (funext (Quotient.ind hg))
instance instSubsingletonLeftAdjointVIndSupQuot :
    Subsingleton { L : D →o Antisymmetrization (VInd.{v, u} D) (· ≤ ·) //
      GaloisConnection L vIndSupQuot } :=
  ⟨fun ⟨L₁, h₁⟩ ⟨L₂, h₂⟩ ↦ Subtype.ext <| OrderHom.ext _ _ <| funext fun x ↦
    le_antisymm ((h₁ x (L₂ x)).mpr ((h₂ x (L₂ x)).mp le_rfl))
      ((h₂ x (L₁ x)).mpr ((h₁ x (L₁ x)).mp le_rfl))⟩
/-- Canonical map sending an approximating family of `x` to its class in `Antisymmetrization`. -/
def approxToQuotMap (x : D) (w : { α : VInd.{v, u} D // ApproximatesFamily α x }) :
    Antisymmetrization (VInd.{v, u} D) (· ≤ ·) := toAntisymmetrization (· ≤ ·) w.1
theorem isConstantMap_approxToQuotMap (x : D) : IsConstantMap (approxToQuotMap.{v} x) :=
  fun w₁ w₂ ↦ (toAntisymmetrization_eq (· ≤ ·) w₁.1 w₂.1).mpr
    ⟨(approximatesFamily_iff_isLeftAdjunctInd.mp w₁.2 w₂.1).mpr w₂.2.vIndSup_eq.ge,
     (approximatesFamily_iff_isLeftAdjunctInd.mp w₂.2 w₁.1).mpr w₁.2.vIndSup_eq.ge⟩
/-- Factorization of `approxToQuotMap x` through `Trunc` via `factorThroughTrunc`. -/
def approxFactorQuot (x : D) : Trunc { α : VInd.{v, u} D // ApproximatesFamily α x } →
    Antisymmetrization (VInd.{v, u} D) (· ≤ ·) :=
  factorThroughTrunc (approxToQuotMap x) (isConstantMap_approxToQuotMap x)
@[simp] theorem approxFactorQuot_mk (x : D) (w : { α : VInd.{v, u} D // ApproximatesFamily α x }) :
    approxFactorQuot x (Trunc.mk w) = toAntisymmetrization (· ≤ ·) w.1 := rfl
variable (D) in
/-- Constructive equivalence between `∀ x : D, Trunc { α : VInd D // ApproximatesFamily α x }` and
specified left adjoints to `vIndSupQuot`, proved via `factorThroughTrunc` and quotient induction. -/
def pseudocontinuousDataEquivLeftAdjoint :
    (∀ x : D, Trunc { α : VInd.{v, u} D // ApproximatesFamily α x }) ≃
      { L : D →o Antisymmetrization (VInd.{v, u} D) (· ≤ ·) //
        GaloisConnection L vIndSupQuot } where
  toFun d :=
    let Lfun : D → Antisymmetrization (VInd.{v, u} D) (· ≤ ·) := fun x ↦ approxFactorQuot x (d x)
    have hgc : GaloisConnection Lfun vIndSupQuot := fun x q ↦
      Trunc.ind (β := fun _ ↦ Lfun x ≤ q ↔ x ≤ vIndSupQuot q) (fun w ↦ by
        rw [show Lfun x = toAntisymmetrization (· ≤ ·) w.1 from
          congrArg (approxFactorQuot x) (Subsingleton.elim (d x) (Trunc.mk w))]
        refine Quotient.inductionOn' q fun β ↦ ?_
        change toAntisymmetrization (· ≤ ·) w.1 ≤ toAntisymmetrization (· ≤ ·) β ↔
          x ≤ vIndSupQuot (toAntisymmetrization (· ≤ ·) β)
        rw [toAntisymmetrization_le_toAntisymmetrization_iff, vIndSupQuot_toAntisymmetrization]
        exact approximatesFamily_iff_isLeftAdjunctInd.mp w.2 β) (d x)
    ⟨⟨Lfun, hgc.monotone_l⟩, hgc⟩
  invFun w x :=
    Quotient.recOnSubsingleton (motive := fun q ↦
        (q = w.1 x) → Trunc { α : VInd.{v, u} D // ApproximatesFamily α x }) (w.1 x)
      (fun α hα ↦ Trunc.mk ⟨α, approximatesFamily_iff_isLeftAdjunctInd.mpr fun β ↦ by
        change toAntisymmetrization (· ≤ ·) α = w.1 x at hα
        rw [← toAntisymmetrization_le_toAntisymmetrization_iff (α := VInd.{v, u} D), hα]
        exact w.2 x (toAntisymmetrization (· ≤ ·) β)⟩) rfl
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
/-- A `v`-dcpo `D` is pseudocontinuous if and only if `vIndSupQuot` admits a left adjoint. -/
theorem isPseudocontinuous_iff_exists_leftAdjoint :
    IsPseudocontinuous.{v, u} D ↔
      ∃ L : D →o Antisymmetrization (VInd.{v, u} D) (· ≤ ·), GaloisConnection L vIndSupQuot := by
  have hdata : IsPseudocontinuous.{v, u} D ↔
      Nonempty (∀ x : D, Trunc { α : VInd.{v, u} D // ApproximatesFamily α x }) :=
    ⟨fun h ↦ ⟨fun x ↦ Classical.choice (h x)⟩, fun ⟨d⟩ x ↦ ⟨d x⟩⟩
  rw [hdata, (pseudocontinuousDataEquivLeftAdjoint D).nonempty_congr]
  exact ⟨fun ⟨⟨L, hL⟩⟩ ↦ ⟨L, hL⟩, fun ⟨L, hL⟩ ↦ ⟨⟨L, hL⟩⟩⟩
end PseudocontinuousAPI

/-! ## Structurally algebraic and algebraic `v`-dcpos -/

/-- Structural algebraicity equipment on `D`, giving a `v`-compact directed family per `x`. -/
structure StructurallyAlgebraic.{v, u} (D : Type u) [PartialOrder D] [IsVdcpo.{v} D] :
    Type (max (v + 1) u) where
  /-- Specified compact `v`-directed family for each element of `D`. -/
  approx : D → VInd.{v, u} D
  /-- Every element in `approx x` is `v`-compact. -/
  isCompact : ∀ (x : D) (i : (approx x).Idx), IsVCompact.{v, u} ((approx x).fam i)
  /-- For every `x : D`, `approx x` has supremum `x`. -/
  isSup : ∀ x : D, IsSupFamily (approx x).fam x
/-- A `v`-dcpo `D` is algebraic if `Trunc (StructurallyAlgebraic.{v, u} D)` is inhabited. -/
def IsAlgebraicVdcpo.{v, u} (D : Type u) [PartialOrder D] [IsVdcpo.{v} D] : Prop :=
  Nonempty (Trunc (StructurallyAlgebraic.{v, u} D))

section AlgebraicAPI
universe v u
variable {D : Type u} [PartialOrder D] [IsVdcpo.{v} D]
@[ext] theorem StructurallyAlgebraic.ext {sa₁ sa₂ : StructurallyAlgebraic.{v, u} D}
    (h : ∀ x : D, sa₁.approx x = sa₂.approx x) : sa₁ = sa₂ := by
  have heq := funext h; cases sa₁; cases sa₂; cases heq; rfl
@[simp] theorem StructurallyAlgebraic.dirSup_approx (sa : StructurallyAlgebraic.{v, u} D)
    (x : D) : dirSup (sa.approx x).fam (sa.approx x).directed = x :=
  IsSupFamily.dirSup_eq (sa.approx x).directed (sa.isSup x)
@[simp] theorem StructurallyAlgebraic.vIndSup_approx (sa : StructurallyAlgebraic.{v, u} D)
    (x : D) : vIndSup (sa.approx x) = x := sa.dirSup_approx x
theorem isAlgebraicVdcpo_iff_nonempty :
    IsAlgebraicVdcpo.{v, u} D ↔ Nonempty (StructurallyAlgebraic.{v, u} D) := nonempty_trunc_iff
theorem StructurallyAlgebraic.isAlgebraicVdcpo (sa : StructurallyAlgebraic.{v, u} D) :
    IsAlgebraicVdcpo.{v, u} D := ⟨Trunc.mk sa⟩
/-- Every structurally algebraic `v`-dcpo is structurally continuous. -/
def StructurallyAlgebraic.toStructurallyContinuous (sa : StructurallyAlgebraic.{v, u} D) :
    StructurallyContinuous.{v, u} D :=
  ⟨sa.approx, fun x ↦ ⟨fun i ↦ (sa.isCompact x i).vWayBelow_of_le ((sa.isSup x).1 i), sa.isSup x⟩⟩
/-- Every algebraic `v`-dcpo is continuous (proved constructively via `Trunc.map`). -/
theorem IsAlgebraicVdcpo.isContinuousVdcpo (ha : IsAlgebraicVdcpo.{v, u} D) :
    IsContinuousVdcpo.{v, u} D :=
  let ⟨t⟩ := ha; ⟨Trunc.map StructurallyAlgebraic.toStructurallyContinuous t⟩
end AlgebraicAPI

/-- At `v = u`, `IsAlgebraicVdcpo.{u, u} D` coincides with `Order.IsAlgebraicPreorder D`. -/
theorem isAlgebraicVdcpo_self_iff_isAlgebraicPreorder.{u} (D : Type u) [PartialOrder D]
    [IsVdcpo.{u} D] : IsAlgebraicVdcpo.{u, u} D ↔ Order.IsAlgebraicPreorder D := by
  rw [Order.isAlgebraicPreorder_iff_compact_le]
  refine ⟨fun ha ↦ ?_, fun ⟨hne, hdir, hlub⟩ ↦ ?_⟩
  · obtain ⟨sa⟩ := isAlgebraicVdcpo_iff_nonempty.mp ha
    refine ⟨fun a ↦ let ⟨i₀⟩ := (sa.approx a).directed.nonempty
        ⟨(sa.approx a).fam i₀, isVCompact_self_iff_isCompactElement.mp (sa.isCompact a i₀),
          (sa.isSup a).1 i₀⟩, fun a x₁ hx₁ x₂ hx₂ ↦ ?_,
      fun a ↦ ⟨fun _ hx ↦ hx.2, fun b hb ↦ (sa.isSup a).2 b fun i ↦
        hb ⟨isVCompact_self_iff_isCompactElement.mp (sa.isCompact a i), (sa.isSup a).1 i⟩⟩⟩
    obtain ⟨i₁, hi₁⟩ := (isVCompact_self_iff_isCompactElement.mpr hx₁.1)
      (sa.approx a).fam (sa.approx a).directed (hx₁.2.trans (sa.dirSup_approx a).ge)
    obtain ⟨i₂, hi₂⟩ := (isVCompact_self_iff_isCompactElement.mpr hx₂.1)
      (sa.approx a).fam (sa.approx a).directed (hx₂.2.trans (sa.dirSup_approx a).ge)
    obtain ⟨k, h₁k, h₂k⟩ := (sa.approx a).directed.semidirected i₁ i₂
    exact ⟨(sa.approx a).fam k,
      ⟨isVCompact_self_iff_isCompactElement.mp (sa.isCompact a k), (sa.isSup a).1 k⟩,
      hi₁.trans h₁k, hi₂.trans h₂k⟩
  · refine StructurallyAlgebraic.isAlgebraicVdcpo ⟨fun a ↦
      ⟨{ x : D // IsCompactElement x ∧ x ≤ a }, Subtype.val, by
        rw [isDirectedFamily_iff_directedOn_range, Subtype.range_coe_subtype]
        exact ⟨hne a, hdir a⟩⟩,
      fun _ w ↦ isVCompact_self_iff_isCompactElement.mpr w.2.1, fun a ↦ by
        rw [isSupFamily_iff_isLUB_range, Subtype.range_coe_subtype]; exact hlub a⟩

end Papers.arxiv_2301_12405
