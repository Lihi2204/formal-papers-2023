module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Wieser, "Multiple-inheritance hazards
   in dependently-typed algebraic hierarchies", arXiv:2306.00617,
   https://arxiv.org/abs/2306.00617. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Papers.arxiv_2306_00617.RecordCalculus

import Cslib.Foundations.Relation.Termination
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Compiled Inheritance Coercions and Diamond Coherence Theorems

Compiled forgetful coercions (`extractField`, `projAlongPref`, `coerce`, `evalPath`) and general
coherence theorems for flat, nested, `flat_hack`, root-targeted, and $\eta$-reduced structure
inheritance, adapted from Eric Wieser, *"Multiple-inheritance hazards in dependently-typed
algebraic hierarchies"* (`arXiv:2306.00617`, §§2–4).

## Main definitions

* `RecordLayout.extractField`: Primitive field extraction along preferred-parent chains.
* `RecordLayout.projAlongPref`: Iterated preferred-parent projection chain.
* `RecordLayout.coerce`, `RecordLayout.evalEdge`, `RecordLayout.evalPath`: Compiled forgetful
  coercions matching Listing 2a (flat) and Listing 2b (nested).
* `RecordLayout.IotaCoherent`: All paths between the same classes are $\iota$-convertible without
  structure $\eta$-reduction.
* `flatHackDAG`, `flatHackLayout`: The `flat_hack` star-tree construction (§4.2, Fig. 3a).

## Main results

* `RecordLayout.evalPath_flat_iotaEqv`: Flat inheritance is unconditionally $\iota$-coherent (§2.1).
* `RecordLayout.evalPath_root_iotaEqv`: Paths targeting the root of a spanning tree are always
  $\iota$-coherent without $\eta$ (§4.4).
* `RecordLayout.iotaCoherent_iff_subtreeConvex`: Exact characterization of $\iota$-coherence
  without structure $\eta$-reduction.
* `RecordLayout.evalPath_iotaEtaEqv`: Kernel structure $\eta$-reduction makes every nested layout
  on every inheritance DAG $\iota\eta$-coherent (§4.1).
* `flatHack_iotaCoherent`: Prepending `flat_hack` makes all paths $\iota$-coherent without $\eta$
  (§4.2, Fig. 3a).
* `exists_subtreeConvex_spanningTree`: Every finite single-sink DAG admits an $\iota$-coherent
  spanning in-arborescence.
-/

public section

namespace Papers.arxiv_2306_00617

universe u v w

namespace RecordLayout

section ExtractField

variable {V : Type u} {F : Type v} {X : Type w} [DecidableEq F]
variable {H : InheritanceDAG V F}

/-- Extract primitive field `f ∈ H.fields u` from term `t` of class `u` by descending along
preferred parent projections until reaching the class storing `f` as an extra field. -/
@[expose]
def extractField (L : RecordLayout H) (u : V) (f : F) (hf : f ∈ H.fields u)
    (t : RecordTerm V F X) : RecordTerm V F X :=
  H.acyclic.fix (C := fun u ↦ f ∈ H.fields u → RecordTerm V F X → RecordTerm V F X)
    (fun u ih _ t ↦
      match hp : L.prefParent u with
      | none => .projField u f t
      | some p =>
        if hfp : f ∈ H.fields p then
          ih p (L.prefParent_edge hp) hfp (.projParent u t)
        else
          .projField u f t)
    u hf t

/-- Unfolding equation for `extractField` when `u` has no preferred parent. -/
theorem extractField_of_none (L : RecordLayout H) {u : V} (hp : L.prefParent u = none)
    {f : F} (hf : f ∈ H.fields u) (t : RecordTerm V F X) :
    L.extractField u f hf t = .projField u f t := by
  unfold extractField
  rw [WellFounded.fix_eq]
  split
  · rfl
  · rename_i p hp'; rw [hp] at hp'; cases hp'

/-- Unfolding equation for `extractField` when `f` lies in `u`'s preferred parent `p`. -/
theorem extractField_of_some_mem (L : RecordLayout H) {u p : V} (hp : L.prefParent u = some p)
    {f : F} (hf : f ∈ H.fields u) (hfp : f ∈ H.fields p) (t : RecordTerm V F X) :
    L.extractField u f hf t = L.extractField p f hfp (.projParent u t) := by
  unfold extractField
  rw [WellFounded.fix_eq]
  split
  · rename_i hnone; rw [hp] at hnone; cases hnone
  · rename_i p' hp'
    rw [hp] at hp'
    cases Option.some.inj hp'
    simp [hfp]

/-- Unfolding equation for `extractField` when `f` is stored locally as an extra field of `u`. -/
theorem extractField_of_some_not_mem (L : RecordLayout H) {u p : V} (hp : L.prefParent u = some p)
    {f : F} (hf : f ∈ H.fields u) (hfp : f ∉ H.fields p) (t : RecordTerm V F X) :
    L.extractField u f hf t = .projField u f t := by
  unfold extractField
  rw [WellFounded.fix_eq]
  split
  · rfl
  · rename_i p' hp'
    rw [hp] at hp'
    cases Option.some.inj hp'
    simp [hfp]

/-- `IotaRed` congruence for `extractField`. -/
theorem iotaRed_extractField (L : RecordLayout H) (u : V) (f : F) (hf : f ∈ H.fields u)
    {t t' : RecordTerm V F X} (h : IotaRed t t') :
    IotaRed (L.extractField u f hf t) (L.extractField u f hf t') := by
  refine H.acyclic.induction (C := fun u ↦ ∀ (hf : f ∈ H.fields u) {t t' : RecordTerm V F X},
    IotaRed t t' → IotaRed (L.extractField u f hf t) (L.extractField u f hf t')) u ?_ hf h
  intro u ih hfu t t' htt'
  cases hp : L.prefParent u with
  | none =>
    rw [L.extractField_of_none hp, L.extractField_of_none hp]
    exact iotaRed_projField htt'
  | some p =>
    by_cases hfp : f ∈ H.fields p
    · rw [L.extractField_of_some_mem hp hfu hfp, L.extractField_of_some_mem hp hfu hfp]
      exact ih p (L.prefParent_edge hp) hfp (iotaRed_projParent htt')
    · rw [L.extractField_of_some_not_mem hp hfu hfp, L.extractField_of_some_not_mem hp hfu hfp]
      exact iotaRed_projField htt'

/-- `IotaEtaEqv` congruence for `extractField`. -/
theorem iotaEtaEqv_extractField (L : RecordLayout H) (u : V) (f : F) (hf : f ∈ H.fields u)
    {t t' : RecordTerm V F X} (h : IotaEtaEqv L t t') :
    IotaEtaEqv L (L.extractField u f hf t) (L.extractField u f hf t') := by
  refine H.acyclic.induction (C := fun u ↦ ∀ (hf : f ∈ H.fields u) {t t' : RecordTerm V F X},
    IotaEtaEqv L t t' → IotaEtaEqv L (L.extractField u f hf t) (L.extractField u f hf t')) u ?_ hf h
  intro u ih hfu t t' htt'
  cases hp : L.prefParent u with
  | none =>
    rw [L.extractField_of_none hp, L.extractField_of_none hp]
    exact iotaEtaEqv_projField htt'
  | some p =>
    by_cases hfp : f ∈ H.fields p
    · rw [L.extractField_of_some_mem hp hfu hfp, L.extractField_of_some_mem hp hfu hfp]
      exact ih p (L.prefParent_edge hp) hfp (iotaEtaEqv_projParent htt')
    · rw [L.extractField_of_some_not_mem hp hfu hfp, L.extractField_of_some_not_mem hp hfu hfp]
      exact iotaEtaEqv_projField htt'

private theorem iotaRed_mk_pmap {v : V} {pOpt : Option (RecordTerm V F X)} {l : List F}
    {f₁ f₂ : (g : F) → g ∈ l → RecordTerm V F X}
    (h : ∀ (g : F) (hg : g ∈ l), IotaRed (f₁ g hg) (f₂ g hg)) :
    IotaRed
      (.mk v pOpt (l.pmap (fun g hg ↦ (g, f₁ g hg)) (fun _ hg ↦ hg)))
      (.mk v pOpt (l.pmap (fun g hg ↦ (g, f₂ g hg)) (fun _ hg ↦ hg))) := by
  refine iotaRed_mkExtras ?_
  rw [List.forall₂_iff_get]
  refine ⟨by simp, fun i hi₁ hi₂ ↦ ?_⟩
  simp only [List.get_eq_getElem, List.getElem_pmap]
  exact ⟨trivial, h _ (List.getElem_mem _)⟩

end ExtractField

section ProjAlongPref

variable {V : Type u} {F : Type v} {X : Type w} [DecidableEq V]
variable {H : InheritanceDAG V F}

/-- Iterated preferred-parent projection from `u` to `v` along `L.PrefReachable u v`. -/
@[expose]
def projAlongPref (L : RecordLayout H) (u v : V) (huv : L.PrefReachable u v)
    (t : RecordTerm V F X) : RecordTerm V F X :=
  H.acyclic.fix (C := fun u ↦ L.PrefReachable u v → RecordTerm V F X → RecordTerm V F X)
    (fun u ih huv t ↦
      if h : u = v then
        t
      else
        match hp : L.prefParent u with
        | none =>
          False.elim (by
            rcases L.prefReachable_of_ne huv h with ⟨p, hpu, _⟩
            rw [hp] at hpu
            cases hpu)
        | some p =>
          have hpv : L.PrefReachable p v := by
            rcases L.prefReachable_of_ne huv h with ⟨p', hp', hp'v⟩
            rw [hp] at hp'
            cases Option.some.inj hp'
            exact hp'v
          ih p (L.prefParent_edge hp) hpv (.projParent u t))
    u huv t

@[simp]
theorem projAlongPref_refl (L : RecordLayout H) (u : V) (h : L.PrefReachable u u)
    (t : RecordTerm V F X) : L.projAlongPref u u h t = t := by
  unfold projAlongPref
  rw [WellFounded.fix_eq]
  simp

theorem projAlongPref_step_left (L : RecordLayout H) {u p v : V}
    (hp : L.prefParent u = some p) (hpv : L.PrefReachable p v)
    (huv : L.PrefReachable u v) (t : RecordTerm V F X) :
    L.projAlongPref u v huv t = L.projAlongPref p v hpv (.projParent u t) := by
  have hne : u ≠ v := by
    rintro rfl
    have he : H.edge u p := L.prefParent_edge hp
    have hr : H.Reachable p u := L.reachable_of_prefReachable hpv
    exact H.not_transGen_self u (Relation.TransGen.head' he hr)
  unfold projAlongPref
  rw [WellFounded.fix_eq]
  simp only [hne, ↓reduceDIte]
  split
  · rename_i hnone; rw [hp] at hnone; cases hnone
  · rename_i p' hp'
    rw [hp] at hp'
    cases Option.some.inj hp'
    rfl

theorem projAlongPref_step_right (L : RecordLayout H) {u v w : V}
    (huv : L.PrefReachable u v) (hvw : L.prefParent v = some w)
    (huw : L.PrefReachable u w) (t : RecordTerm V F X) :
    L.projAlongPref u w huw t = .projParent v (L.projAlongPref u v huv t) := by
  refine H.acyclic.induction (C := fun u ↦ ∀ (huv : L.PrefReachable u v)
    (huw : L.PrefReachable u w) (t : RecordTerm V F X),
    L.projAlongPref u w huw t = .projParent v (L.projAlongPref u v huv t)) u ?_ huv huw t
  intro u ih huv huw t
  by_cases h : u = v
  · subst h
    rw [L.projAlongPref_refl, L.projAlongPref_step_left hvw L.prefReachable_rfl,
      L.projAlongPref_refl]
  · rcases L.prefReachable_of_ne huv h with ⟨p, hp, hpv⟩
    have hpw : L.PrefReachable p w := Relation.ReflTransGen.tail hpv hvw
    rw [L.projAlongPref_step_left hp hpw huw, L.projAlongPref_step_left hp hpv huv]
    exact ih p (L.prefParent_edge hp) hpv hpw (.projParent u t)

/-- Composition of preferred-parent projection chains. -/
theorem projAlongPref_comp (L : RecordLayout H) {u v w : V}
    (huv : L.PrefReachable u v) (hvw : L.PrefReachable v w)
    (huw : L.PrefReachable u w) (t : RecordTerm V F X) :
    L.projAlongPref v w hvw (L.projAlongPref u v huv t) = L.projAlongPref u w huw t := by
  induction hvw with
  | refl => rw [L.projAlongPref_refl]
  | @tail b c hvb hbc ih =>
    have hub : L.PrefReachable u b := huv.trans hvb
    rw [L.projAlongPref_step_right hvb hbc (hvb.tail hbc),
      L.projAlongPref_step_right hub hbc huw, ih hub]

end ProjAlongPref

section Coercion

variable {V : Type u} {F : Type v} {X : Type w} [DecidableEq V] [DecidableEq F]
variable {H : InheritanceDAG V F}

/-- `IotaRed` congruence for `projAlongPref`. -/
theorem iotaRed_projAlongPref (L : RecordLayout H) {u v : V} (huv : L.PrefReachable u v)
    {t t' : RecordTerm V F X} (h : IotaRed t t') :
    IotaRed (L.projAlongPref u v huv t) (L.projAlongPref u v huv t') := by
  induction huv with
  | refl => simpa using h
  | @tail b c hub hbc ih =>
    rw [L.projAlongPref_step_right hub hbc (hub.tail hbc),
      L.projAlongPref_step_right hub hbc (hub.tail hbc)]
    exact iotaRed_projParent ih

/-- Extracting a field `f ∈ H.fields v` from `projAlongPref u v t` is identical to extracting `f`
directly from `t` at `u`. -/
theorem extractField_projAlongPref (L : RecordLayout H) {u v : V}
    (huv : L.PrefReachable u v) {f : F} (hfv : f ∈ H.fields v) (t : RecordTerm V F X) :
    L.extractField v f hfv (L.projAlongPref u v huv t) =
      L.extractField u f (H.fields_reachable (L.reachable_of_prefReachable huv) hfv) t := by
  refine H.acyclic.induction (C := fun u ↦ ∀ (huv : L.PrefReachable u v) (t : RecordTerm V F X),
    L.extractField v f hfv (L.projAlongPref u v huv t) =
      L.extractField u f (H.fields_reachable (L.reachable_of_prefReachable huv) hfv) t)
    u ?_ huv t
  intro u ih huv t
  by_cases h : u = v
  · subst h; rw [L.projAlongPref_refl]
  · rcases L.prefReachable_of_ne huv h with ⟨p, hp, hpv⟩
    have hfp : f ∈ H.fields p := H.fields_reachable (L.reachable_of_prefReachable hpv) hfv
    rw [L.projAlongPref_step_left hp hpv huv,
      L.extractField_of_some_mem hp (H.fields_reachable (L.reachable_of_prefReachable huv) hfv) hfp]
    exact ih p (L.prefParent_edge hp) hpv (.projParent u t)

/-- Extracting an extra field of `v` from `u` along `u →_T* v` yields `.projField v f` of the
preferred projection chain. -/
theorem extractField_eq_projField_projAlongPref (L : RecordLayout H) {u v : V}
    (huv : L.PrefReachable u v) {f : F} (hf : f ∈ L.extraFields v) (t : RecordTerm V F X) :
    L.extractField u f
        (H.fields_reachable (L.reachable_of_prefReachable huv) (L.mem_fields_of_mem_extraFields hf))
        t =
      .projField v f (L.projAlongPref u v huv t) := by
  rw [← L.extractField_projAlongPref huv (L.mem_fields_of_mem_extraFields hf) t]
  cases hp : L.prefParent v with
  | none => exact L.extractField_of_none hp _ _
  | some q =>
    have hnot : f ∉ H.fields q := ((L.mem_extraFields_of_some hp).mp hf).2
    exact L.extractField_of_some_not_mem hp _ hnot _

/-- A preferred projection chain applied to a free variable is always $\iota$-normal and never
has a `.mk` head. -/
theorem normal_projAlongPref_var (L : RecordLayout H) {u v : V}
    (huv : L.PrefReachable u v) (x : X) :
    Relation.Normal IotaStep (L.projAlongPref u v huv (.var x u)) ∧
      ∀ v' p' es', L.projAlongPref u v huv (.var x u) ≠ .mk v' p' es' := by
  induction huv with
  | refl =>
    rw [L.projAlongPref_refl]
    refine ⟨?_, fun _ _ _ h ↦ nomatch h⟩
    rintro ⟨y, hy⟩
    cases hy
  | @tail b c hub hbc ih =>
    rw [L.projAlongPref_step_right hub hbc (hub.tail hbc)]
    rcases ih with ⟨hnorm, hnotmk⟩
    refine ⟨?_, fun _ _ _ h ↦ nomatch h⟩
    rintro ⟨y, hy⟩
    generalize hs : L.projAlongPref u b hub (.var x u) = s at hy hnorm hnotmk
    cases hy with
    | projParentMk => exact hnotmk _ _ _ rfl
    | projParentCong hinner => exact hnorm ⟨_, hinner⟩

/-- Compiled canonical coercion `coerce L u v huv t` from class `u` to ancestor class `v`:
- if `v` lies on `u`'s preferred chain (`L.PrefReachable u v`), emits a pure projection chain
  `projAlongPref`;
- otherwise, emits a constructor `.mk v` recursively building `v`'s preferred parent and copying
  `v`'s extra fields from `t`.

On Listing 2a (`flat`) and Listing 2b (`nested`), this matches the paper's encodings verbatim. -/
@[expose]
def coerce (L : RecordLayout H) (u v : V) (huv : H.Reachable u v)
    (t : RecordTerm V F X) : RecordTerm V F X :=
  H.acyclic.fix (C := fun v ↦ H.Reachable u v → RecordTerm V F X)
    (fun v ih huv ↦
      match L.decPrefReachable u v with
      | isTrue hpref => L.projAlongPref u v hpref t
      | isFalse _ =>
        let parentOpt : Option (RecordTerm V F X) :=
          match hq : L.prefParent v with
          | none => none
          | some q => some (ih q (L.prefParent_edge hq)
              (huv.trans (H.reachable_of_edge (L.prefParent_edge hq))))
        let extras : List (F × RecordTerm V F X) :=
          (L.extraFields v).pmap
            (fun f hf ↦ (f, L.extractField u f
              (H.fields_reachable huv (L.mem_fields_of_mem_extraFields hf)) t))
            (fun _ hf ↦ hf)
        .mk v parentOpt extras)
    v huv

/-- When `v` lies on `u`'s preferred chain, `coerce` reduces to `projAlongPref`. -/
theorem coerce_of_prefReachable (L : RecordLayout H) {u v : V} (huv : H.Reachable u v)
    (hpref : L.PrefReachable u v) (t : RecordTerm V F X) :
    L.coerce u v huv t = L.projAlongPref u v hpref t := by
  unfold coerce
  rw [WellFounded.fix_eq]
  split
  · rfl
  · rename_i hnp _; exact (hnp hpref).elim

/-- When `¬ L.PrefReachable u v` and `L.prefParent v = none`, `coerce` emits `.mk v none ...`. -/
theorem coerce_of_not_prefReachable_none (L : RecordLayout H) {u v : V} (huv : H.Reachable u v)
    (hnp : ¬ L.PrefReachable u v) (hq : L.prefParent v = none) (t : RecordTerm V F X) :
    L.coerce u v huv t =
      .mk v none
        ((L.extraFields v).pmap
          (fun f hf ↦ (f, L.extractField u f
            (H.fields_reachable huv (L.mem_fields_of_mem_extraFields hf)) t))
          (fun _ hf ↦ hf)) := by
  unfold coerce
  rw [WellFounded.fix_eq]
  split
  · rename_i hp _; exact (hnp hp).elim
  · dsimp only
    split
    · rfl
    · rename_i q hq'; rw [hq] at hq'; cases hq'

/-- When `¬ L.PrefReachable u v` and `L.prefParent v = some q`, `coerce` emits
`.mk v (some (L.coerce u q ...)) ...`. -/
theorem coerce_of_not_prefReachable_some (L : RecordLayout H) {u v q : V} (huv : H.Reachable u v)
    (hnp : ¬ L.PrefReachable u v) (hq : L.prefParent v = some q) (t : RecordTerm V F X) :
    L.coerce u v huv t =
      .mk v (some (L.coerce u q (huv.trans (H.reachable_of_edge (L.prefParent_edge hq))) t))
        ((L.extraFields v).pmap
          (fun f hf ↦ (f, L.extractField u f
            (H.fields_reachable huv (L.mem_fields_of_mem_extraFields hf)) t))
          (fun _ hf ↦ hf)) := by
  unfold coerce
  rw [WellFounded.fix_eq]
  split
  · rename_i hp _; exact (hnp hp).elim
  · dsimp only
    split
    · rename_i hnone; rw [hq] at hnone; cases hnone
    · rename_i q' hq'
      rw [hq] at hq'
      cases Option.some.inj hq'
      rfl

/-- `IotaRed` congruence for `coerce`. -/
theorem iotaRed_coerce (L : RecordLayout H) {u v : V} (huv : H.Reachable u v)
    {t t' : RecordTerm V F X} (htt' : IotaRed t t') :
    IotaRed (L.coerce u v huv t) (L.coerce u v huv t') := by
  refine H.acyclic.induction (C := fun v ↦ ∀ (huv : H.Reachable u v),
    IotaRed (L.coerce u v huv t) (L.coerce u v huv t')) v ?_ huv
  intro v ih huv
  by_cases hp : L.PrefReachable u v
  · rw [L.coerce_of_prefReachable huv hp, L.coerce_of_prefReachable huv hp]
    exact L.iotaRed_projAlongPref hp htt'
  · cases hq : L.prefParent v with
    | none =>
      rw [L.coerce_of_not_prefReachable_none huv hp hq,
        L.coerce_of_not_prefReachable_none huv hp hq]
      exact iotaRed_mk_pmap fun _ _ ↦ L.iotaRed_extractField u _ _ htt'
    | some q =>
      rw [L.coerce_of_not_prefReachable_some huv hp hq,
        L.coerce_of_not_prefReachable_some huv hp hq]
      have hpar := ih q (L.prefParent_edge hq)
        (huv.trans (H.reachable_of_edge (L.prefParent_edge hq)))
      exact (iotaRed_mkParent hpar).trans
        (iotaRed_mk_pmap fun _ _ ↦ L.iotaRed_extractField u _ _ htt')

/-- Compile and evaluate a single direct inheritance edge `e : H.edge u v` on term `t`. -/
@[expose]
def evalEdge (L : RecordLayout H) {u v : V} (e : H.edge u v)
    (t : RecordTerm V F X) : RecordTerm V F X :=
  L.coerce u v (H.reachable_of_edge e) t

/-- Compile and evaluate a directed inheritance path by composing edge coercions. -/
@[expose]
def evalPath (L : RecordLayout H) {u : V} : {v : V} → DAGPath H u v →
    RecordTerm V F X → RecordTerm V F X
  | _, .nil, t => t
  | _, .cons p e, t => L.evalEdge e (L.evalPath p t)

@[simp]
theorem evalPath_nil (L : RecordLayout H) {u : V} (t : RecordTerm V F X) :
    L.evalPath (DAGPath.nil (H := H) (u := u)) t = t := rfl

@[simp]
theorem evalPath_cons (L : RecordLayout H) {u v w : V} (p : DAGPath H u v)
    (e : H.edge v w) (t : RecordTerm V F X) :
    L.evalPath (p.cons e) t = L.evalEdge e (L.evalPath p t) := rfl

/-- Evaluating a single-edge path applies `coerce` along that edge. -/
theorem evalPath_single (L : RecordLayout H) {u v : V} (e : H.edge u v)
    (t : RecordTerm V F X) :
    L.evalPath (DAGPath.single e) t = L.coerce u v (H.reachable_of_edge e) t := rfl

/-- Evaluating an extended path `p.cons e` applies `coerce` along `e` to `evalPath p t`. -/
theorem evalPath_cons_coerce (L : RecordLayout H) {u v w : V} (p : DAGPath H u v)
    (e : H.edge v w) (t : RecordTerm V F X) :
    L.evalPath (p.cons e) t = L.coerce v w (H.reachable_of_edge e) (L.evalPath p t) := rfl

theorem evalPath_comp (L : RecordLayout H) {u v w : V} (p : DAGPath H u v)
    (q : DAGPath H v w) (t : RecordTerm V F X) :
    L.evalPath (p.comp q) t = L.evalPath q (L.evalPath p t) := by
  induction q with
  | nil => rfl
  | cons q e ih => simp [ih]

/-! ### Core $\iota$-reduction lemmas for `extractField`, `projAlongPref`, and `coerce` -/

/-- Extracting any field `f ∈ H.fields w` from `coerce L u w t` $\iota$-reduces directly to
extracting `f` from `t` at `u` (holds unconditionally for every layout `L`). -/
theorem extractField_coerce_iotaRed (L : RecordLayout H) {u w : V}
    (huw : H.Reachable u w) {f : F} (hfw : f ∈ H.fields w) (t : RecordTerm V F X) :
    IotaRed (L.extractField w f hfw (L.coerce u w huw t))
      (L.extractField u f (H.fields_reachable huw hfw) t) := by
  refine H.acyclic.induction (C := fun w ↦ ∀ (huw : H.Reachable u w) (hfw : f ∈ H.fields w),
    IotaRed (L.extractField w f hfw (L.coerce u w huw t))
      (L.extractField u f (H.fields_reachable huw hfw) t)) w ?_ huw hfw
  intro w ih huw hfw
  by_cases hpref : L.PrefReachable u w
  · rw [L.coerce_of_prefReachable huw hpref, L.extractField_projAlongPref hpref hfw t]
    exact .refl
  · cases hp : L.prefParent w with
    | none =>
      rw [L.coerce_of_not_prefReachable_none huw hpref hp, L.extractField_of_none hp hfw]
      have hmem : f ∈ L.extraFields w := by rw [L.extraFields_of_none hp]; exact hfw
      have hl := lookupField_pmap (L.extraFields w) (fun _ h ↦ h)
        (fun g hg ↦ L.extractField u g
          (H.fields_reachable huw (L.mem_fields_of_mem_extraFields hg)) t) hmem
      exact Relation.ReflTransGen.single (.projFieldMk hl)
    | some p =>
      rw [L.coerce_of_not_prefReachable_some huw hpref hp]
      by_cases hfp : f ∈ H.fields p
      · rw [L.extractField_of_some_mem hp hfw hfp]
        refine (L.iotaRed_extractField p f hfp (Relation.ReflTransGen.single .projParentMk)).trans
          (ih p (L.prefParent_edge hp)
            (huw.trans (H.reachable_of_edge (L.prefParent_edge hp))) hfp)
      · rw [L.extractField_of_some_not_mem hp hfw hfp]
        have hmem : f ∈ L.extraFields w := (L.mem_extraFields_of_some hp).mpr ⟨hfw, hfp⟩
        have hl := lookupField_pmap (L.extraFields w) (fun _ h ↦ h)
          (fun g hg ↦ L.extractField u g
            (H.fields_reachable huw (L.mem_fields_of_mem_extraFields hg)) t) hmem
        exact Relation.ReflTransGen.single (.projFieldMk hl)

/-- Projecting `coerce L u w t` along any preferred chain `w →_T* v` $\iota$-reduces to
`coerce L u v t` (holds unconditionally for every layout `L`). -/
theorem projAlongPref_coerce_iotaRed (L : RecordLayout H) {u w v : V}
    (huw : H.Reachable u w) (hwv : L.PrefReachable w v) (t : RecordTerm V F X) :
    IotaRed (L.projAlongPref w v hwv (L.coerce u w huw t))
      (L.coerce u v (huw.trans (L.reachable_of_prefReachable hwv)) t) := by
  refine H.acyclic.induction (C := fun w ↦ ∀ (huw : H.Reachable u w) (hwv : L.PrefReachable w v),
    IotaRed (L.projAlongPref w v hwv (L.coerce u w huw t))
      (L.coerce u v (huw.trans (L.reachable_of_prefReachable hwv)) t)) w ?_ huw hwv
  intro w ih huw hwv
  by_cases heq : w = v
  · subst heq; rw [L.projAlongPref_refl]; exact .refl
  · rcases L.prefReachable_of_ne hwv heq with ⟨p, hp, hpv⟩
    rw [L.projAlongPref_step_left hp hpv hwv]
    by_cases hpref : L.PrefReachable u w
    · have hup : L.PrefReachable u p := Relation.ReflTransGen.tail hpref hp
      have huv : L.PrefReachable u v := hup.trans hpv
      rw [L.coerce_of_prefReachable huw hpref, L.coerce_of_prefReachable _ huv,
        ← L.projAlongPref_step_right hpref hp hup, L.projAlongPref_comp hup hpv huv]
      exact .refl
    · rw [L.coerce_of_not_prefReachable_some huw hpref hp]
      refine (L.iotaRed_projAlongPref hpv (Relation.ReflTransGen.single .projParentMk)).trans
        (ih p (L.prefParent_edge hp)
          (huw.trans (H.reachable_of_edge (L.prefParent_edge hp))) hpv)

/-- Under `SubtreeConvex L`, composing two compiled coercions $\iota$-reduces to the single
compiled coercion (for any input term `t`). -/
theorem coerce_coerce_iotaRed_of_subtreeConvex (L : RecordLayout H) (hconv : L.SubtreeConvex)
    {u w v : V} (huw : H.Reachable u w) (hwv : H.Reachable w v) (t : RecordTerm V F X) :
    IotaRed (L.coerce w v hwv (L.coerce u w huw t))
      (L.coerce u v (huw.trans hwv) t) := by
  refine H.acyclic.induction (C := fun v ↦ ∀ (hwv : H.Reachable w v),
    IotaRed (L.coerce w v hwv (L.coerce u w huw t))
      (L.coerce u v (huw.trans hwv) t)) v ?_ hwv
  intro v ih hwv
  by_cases hpwv : L.PrefReachable w v
  · rw [L.coerce_of_prefReachable hwv hpwv]
    exact L.projAlongPref_coerce_iotaRed huw hpwv t
  · have hnpuv : ¬ L.PrefReachable u v := fun hpuv ↦ hpwv (hconv u w v huw hwv hpuv)
    cases hq : L.prefParent v with
    | none =>
      rw [L.coerce_of_not_prefReachable_none hwv hpwv hq,
        L.coerce_of_not_prefReachable_none (huw.trans hwv) hnpuv hq]
      exact iotaRed_mk_pmap fun _ _ ↦ L.extractField_coerce_iotaRed huw _ t
    | some q =>
      rw [L.coerce_of_not_prefReachable_some hwv hpwv hq,
        L.coerce_of_not_prefReachable_some (huw.trans hwv) hnpuv hq]
      have hpar := ih q (L.prefParent_edge hq)
        (hwv.trans (H.reachable_of_edge (L.prefParent_edge hq)))
      exact (iotaRed_mkParent hpar).trans
        (iotaRed_mk_pmap fun _ _ ↦ L.extractField_coerce_iotaRed huw _ t)

/-- Under `SubtreeConvex L`, evaluating ANY path `p : DAGPath H u v` $\iota$-reduces to the
path-independent canonical coercion `L.coerce u v`. -/
theorem evalPath_iotaRed_coerce_of_subtreeConvex (L : RecordLayout H) (hconv : L.SubtreeConvex)
    {u v : V} (p : DAGPath H u v) (t : RecordTerm V F X) :
    IotaRed (L.evalPath p t) (L.coerce u v p.toReflTransGen t) := by
  induction p with
  | nil =>
    rw [evalPath_nil, L.coerce_of_prefReachable H.reachable_rfl L.prefReachable_rfl,
      L.projAlongPref_refl]
    exact .refl
  | @cons w v q e ih =>
    rw [evalPath_cons]
    have h1 := L.iotaRed_coerce (H.reachable_of_edge e) ih
    have h2 := L.coerce_coerce_iotaRed_of_subtreeConvex hconv q.toReflTransGen
      (H.reachable_of_edge e) t
    exact h1.trans h2

/-- Under `SubtreeConvex L`, any two paths between the same endpoints are $\iota$-convertible
without structure $\eta$-reduction (for any input term `t`). -/
theorem evalPath_iotaEqv_of_subtreeConvex (L : RecordLayout H) (hconv : L.SubtreeConvex)
    {u v : V} (p q : DAGPath H u v) (t : RecordTerm V F X) :
    IotaEqv (L.evalPath p t) (L.evalPath q t) := by
  have hp := iotaEqv_of_iotaRed (L.evalPath_iotaRed_coerce_of_subtreeConvex hconv p t)
  have hq := iotaEqv_of_iotaRed (L.evalPath_iotaRed_coerce_of_subtreeConvex hconv q t)
  exact hp.trans _ _ _ hq.symm

/-- **Flat $\iota$-Coherence Theorem (§§2.1, 3.2)**: Under flat inheritance (`RecordLayout.flat H`),
every two directed paths between the same classes are $\iota$-convertible without structure
$\eta$-reduction. -/
theorem evalPath_flat_iotaEqv {u v : V} (p q : DAGPath H u v) (t : RecordTerm V F X) :
    IotaEqv ((RecordLayout.flat H).evalPath p t) ((RecordLayout.flat H).evalPath q t) :=
  (RecordLayout.flat H).evalPath_iotaEqv_of_subtreeConvex subtreeConvex_flat p q t

/-- **Root-Targeted $\iota$-Coherence Theorem (§4.4)**: If `r` is the root of a spanning tree
`L`, then every path `p : DAGPath H u r` $\iota$-reduces to the unique preferred projection
chain `projAlongPref u r`, so all paths targeting `r` are unconditionally $\iota$-convertible
without $\eta$. -/
theorem evalPath_root_iotaRed (L : RecordLayout H) {r : V} (hspan : L.IsSpanningTree r)
    {u : V} (p : DAGPath H u r) (t : RecordTerm V F X) :
    IotaRed (L.evalPath p t) (L.projAlongPref u r (hspan.2 u) t) := by
  suffices ∀ {w : V} (q : DAGPath H u w),
      IotaRed (L.projAlongPref w r (hspan.2 w) (L.evalPath q t))
        (L.projAlongPref u r (hspan.2 u) t) by
    simpa [L.projAlongPref_refl] using this p
  intro w q
  induction q with
  | nil => exact .refl
  | @cons a b q e ih =>
    rw [evalPath_cons]
    have h1 : IotaRed (L.projAlongPref b r (hspan.2 b) (L.coerce a b (H.reachable_of_edge e)
        (L.evalPath q t)))
        (L.coerce a r ((H.reachable_of_edge e).trans (L.reachable_of_prefReachable (hspan.2 b)))
          (L.evalPath q t)) :=
      L.projAlongPref_coerce_iotaRed (H.reachable_of_edge e) (hspan.2 b) (L.evalPath q t)
    rw [L.coerce_of_prefReachable _ (hspan.2 a)] at h1
    exact h1.trans ih

/-- Corollary (§4.4): Any two paths targeting the root `r` of a spanning tree are
$\iota$-convertible without structure $\eta$-reduction. -/
theorem evalPath_root_iotaEqv (L : RecordLayout H) {r : V} (hspan : L.IsSpanningTree r)
    {u : V} (p q : DAGPath H u r) (t : RecordTerm V F X) :
    IotaEqv (L.evalPath p t) (L.evalPath q t) := by
  have hp := iotaEqv_of_iotaRed (L.evalPath_root_iotaRed hspan p t)
  have hq := iotaEqv_of_iotaRed (L.evalPath_root_iotaRed hspan q t)
  exact hp.trans _ _ _ hq.symm

/-! ### Necessity of `SubtreeConvex`: Exact Characterization of $\iota$-Coherence -/

/-- A layout `L` is $\iota$-coherent if every two inheritance paths between the same classes
yield $\iota$-convertible terms on a free instance variable (without structure $\eta$). -/
@[expose]
def IotaCoherent (L : RecordLayout H) : Prop :=
  ∀ (u v : V) (p q : DAGPath H u v),
    IotaEqv (L.evalPath p (.var () u)) (L.evalPath q (.var () u))

private theorem projAlongPref_evalPath_reduces_to_mk (L : RecordLayout H) {u w z : V}
    (p_uw : DAGPath H u w) (hnp : ¬ L.PrefReachable w z) {a : V}
    (q : DAGPath H w a) (haz : L.PrefReachable a z) (x : X) :
    ∃ p' es', IotaRed (L.projAlongPref a z haz (L.evalPath (p_uw.comp q) (.var x u)))
      (.mk z p' es') := by
  induction q with
  | nil => exact (hnp haz).elim
  | @cons c a q e ih =>
    rw [DAGPath.comp_cons, evalPath_cons]
    have h1 := L.projAlongPref_coerce_iotaRed (H.reachable_of_edge e) haz
      (L.evalPath (p_uw.comp q) (.var x u))
    by_cases hcz : L.PrefReachable c z
    · rw [L.coerce_of_prefReachable _ hcz] at h1
      rcases ih hcz with ⟨p', es', h2⟩
      exact ⟨p', es', h1.trans h2⟩
    · cases hq : L.prefParent z with
      | none =>
        rw [L.coerce_of_not_prefReachable_none _ hcz hq] at h1
        exact ⟨_, _, h1⟩
      | some z' =>
        rw [L.coerce_of_not_prefReachable_some _ hcz hq] at h1
        exact ⟨_, _, h1⟩

private theorem prefPath_evalPath_eq (L : RecordLayout H) {u v : V}
    (huv : L.PrefReachable u v) :
    ∃ p : DAGPath H u v, ∀ (t : RecordTerm V F X),
      L.evalPath p t = L.projAlongPref u v huv t := by
  induction huv with
  | refl =>
    exact ⟨.nil, fun t ↦ by rw [evalPath_nil, L.projAlongPref_refl]⟩
  | @tail b c hub hbc ih =>
    rcases ih with ⟨p, hp⟩
    refine ⟨p.cons (L.prefParent_edge hbc), fun t ↦ ?_⟩
    rw [evalPath_cons, hp t, evalEdge,
      L.coerce_of_prefReachable (H.reachable_of_edge (L.prefParent_edge hbc))
        (Relation.ReflTransGen.single hbc),
      L.projAlongPref_step_right hub hbc (hub.tail hbc),
      L.projAlongPref_step_left hbc L.prefReachable_rfl,
      L.projAlongPref_refl]

/-- **Exact Characterization of $\iota$-Coherence**: A record layout `L` is $\iota$-coherent
without structure $\eta$-reduction if and only if every preferred subtree is order-convex in `H`. -/
theorem iotaCoherent_iff_subtreeConvex (L : RecordLayout H) :
    L.IotaCoherent ↔ L.SubtreeConvex := by
  constructor
  · intro hcoh u w z huw hwz huz
    by_contra hnp
    rcases L.prefPath_evalPath_eq huz with ⟨p₁, hp₁⟩
    rcases H.exists_path_of_reachable huw with ⟨p_uw⟩
    rcases H.exists_path_of_reachable hwz with ⟨p_wz⟩
    have hred_mk : ∃ p' es',
        IotaRed (L.evalPath (p_uw.comp p_wz) (.var () u)) (.mk z p' es') := by
      simpa [L.projAlongPref_refl] using
        L.projAlongPref_evalPath_reduces_to_mk p_uw hnp p_wz L.prefReachable_rfl ()
    rcases hred_mk with ⟨p', es', hmk⟩
    rcases L.normal_projAlongPref_var huz () with ⟨hnorm, hnotmk⟩
    rw [← hp₁ (.var () u)] at hnorm hnotmk
    exact not_iotaEqv_of_normal_not_mk hnorm hnotmk hmk (hcoh u z p₁ (p_uw.comp p_wz))
  · intro hconv u v p q
    exact L.evalPath_iotaEqv_of_subtreeConvex hconv p q (.var () u)

end Coercion

/-! ### Universal $\iota\eta$-Coherence under Kernel Structure $\eta$-Reduction (§4.1) -/

section CanonicalExpand

variable {V : Type u} {F : Type v} {X : Type w} [DecidableEq F]
variable {H : InheritanceDAG V F}

/-- Fully $\eta$-expanded canonical term of class `v` built from term `t` of class `u`. -/
@[expose]
def canonicalExpand (L : RecordLayout H) (u v : V) (huv : H.Reachable u v)
    (t : RecordTerm V F X) : RecordTerm V F X :=
  H.acyclic.fix (C := fun v ↦ H.Reachable u v → RecordTerm V F X)
    (fun v ih huv ↦
      let parentOpt : Option (RecordTerm V F X) :=
        match hq : L.prefParent v with
        | none => none
        | some q => some (ih q (L.prefParent_edge hq)
            (huv.trans (H.reachable_of_edge (L.prefParent_edge hq))))
      let extras : List (F × RecordTerm V F X) :=
        (L.extraFields v).pmap
          (fun f hf ↦ (f, L.extractField u f
            (H.fields_reachable huv (L.mem_fields_of_mem_extraFields hf)) t))
          (fun _ hf ↦ hf)
      .mk v parentOpt extras)
    v huv

private theorem canonicalExpand_of_none (L : RecordLayout H) (u v : V) (huv : H.Reachable u v)
    (hq : L.prefParent v = none) (t : RecordTerm V F X) :
    L.canonicalExpand u v huv t =
      .mk v none
        ((L.extraFields v).pmap
          (fun f hf ↦ (f, L.extractField u f
            (H.fields_reachable huv (L.mem_fields_of_mem_extraFields hf)) t))
          (fun _ hf ↦ hf)) := by
  unfold canonicalExpand
  rw [WellFounded.fix_eq]
  dsimp only
  split
  · rfl
  · rename_i q hq'; rw [hq] at hq'; cases hq'

private theorem canonicalExpand_of_some (L : RecordLayout H) (u v q : V) (huv : H.Reachable u v)
    (hq : L.prefParent v = some q) (t : RecordTerm V F X) :
    L.canonicalExpand u v huv t =
      .mk v (some (L.canonicalExpand u q
          (huv.trans (H.reachable_of_edge (L.prefParent_edge hq))) t))
        ((L.extraFields v).pmap
          (fun f hf ↦ (f, L.extractField u f
            (H.fields_reachable huv (L.mem_fields_of_mem_extraFields hf)) t))
          (fun _ hf ↦ hf)) := by
  unfold canonicalExpand
  rw [WellFounded.fix_eq]
  dsimp only
  split
  · rename_i hnone; rw [hq] at hnone; cases hnone
  · rename_i q' hq'
    rw [hq] at hq'
    cases Option.some.inj hq'
    rfl

private theorem iotaEtaEqv_canonicalExpand (L : RecordLayout H) (u v : V)
    (huv : H.Reachable u v) {t t' : RecordTerm V F X} (htt' : IotaEtaEqv L t t') :
    IotaEtaEqv L (L.canonicalExpand u v huv t) (L.canonicalExpand u v huv t') := by
  refine H.acyclic.induction (C := fun v ↦ ∀ (huv : H.Reachable u v),
    IotaEtaEqv L (L.canonicalExpand u v huv t) (L.canonicalExpand u v huv t')) v ?_ huv
  intro v ih huv
  have hextra : ∀ (pOpt : Option (RecordTerm V F X)),
      IotaEtaEqv L
        (.mk v pOpt ((L.extraFields v).pmap
          (fun f hf ↦ (f, L.extractField u f
            (H.fields_reachable huv (L.mem_fields_of_mem_extraFields hf)) t))
          (fun _ hf ↦ hf)))
        (.mk v pOpt ((L.extraFields v).pmap
          (fun f hf ↦ (f, L.extractField u f
            (H.fields_reachable huv (L.mem_fields_of_mem_extraFields hf)) t'))
          (fun _ hf ↦ hf))) := by
    intro pOpt
    refine iotaEtaEqv_mkExtras ?_
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun i hi₁ hi₂ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_pmap]
    exact ⟨trivial, L.iotaEtaEqv_extractField u _ _ htt'⟩
  cases hq : L.prefParent v with
  | none =>
    rw [L.canonicalExpand_of_none u v huv hq t, L.canonicalExpand_of_none u v huv hq t']
    exact hextra none
  | some q =>
    rw [L.canonicalExpand_of_some u v q huv hq t, L.canonicalExpand_of_some u v q huv hq t']
    have hpar := ih q (L.prefParent_edge hq)
      (huv.trans (H.reachable_of_edge (L.prefParent_edge hq)))
    exact .trans _ _ _ (iotaEtaEqv_mkParent hpar) (hextra _)

private theorem extractField_canonicalExpand_iotaRed (L : RecordLayout H) {u w : V}
    (huw : H.Reachable u w) {f : F} (hfw : f ∈ H.fields w) (t : RecordTerm V F X) :
    IotaRed (L.extractField w f hfw (L.canonicalExpand u w huw t))
      (L.extractField u f (H.fields_reachable huw hfw) t) := by
  refine H.acyclic.induction (C := fun w ↦ ∀ (huw : H.Reachable u w) (hfw : f ∈ H.fields w),
    IotaRed (L.extractField w f hfw (L.canonicalExpand u w huw t))
      (L.extractField u f (H.fields_reachable huw hfw) t)) w ?_ huw hfw
  intro w ih huw hfw
  cases hp : L.prefParent w with
  | none =>
    rw [L.canonicalExpand_of_none u w huw hp t, L.extractField_of_none hp hfw]
    have hmem : f ∈ L.extraFields w := by rw [L.extraFields_of_none hp]; exact hfw
    have hl := lookupField_pmap (L.extraFields w) (fun _ h ↦ h)
      (fun g hg ↦ L.extractField u g
        (H.fields_reachable huw (L.mem_fields_of_mem_extraFields hg)) t) hmem
    exact Relation.ReflTransGen.single (.projFieldMk hl)
  | some p =>
    rw [L.canonicalExpand_of_some u w p huw hp t]
    by_cases hfp : f ∈ H.fields p
    · rw [L.extractField_of_some_mem hp hfw hfp]
      refine (L.iotaRed_extractField p f hfp (Relation.ReflTransGen.single .projParentMk)).trans
        (ih p (L.prefParent_edge hp)
          (huw.trans (H.reachable_of_edge (L.prefParent_edge hp))) hfp)
    · rw [L.extractField_of_some_not_mem hp hfw hfp]
      have hmem : f ∈ L.extraFields w := (L.mem_extraFields_of_some hp).mpr ⟨hfw, hfp⟩
      have hl := lookupField_pmap (L.extraFields w) (fun _ h ↦ h)
        (fun g hg ↦ L.extractField u g
          (H.fields_reachable huw (L.mem_fields_of_mem_extraFields hg)) t) hmem
      exact Relation.ReflTransGen.single (.projFieldMk hl)

private theorem canonicalExpand_comp_iotaRed (L : RecordLayout H) {u w v : V}
    (huw : H.Reachable u w) (hwv : H.Reachable w v) (t : RecordTerm V F X) :
    IotaRed (L.canonicalExpand w v hwv (L.canonicalExpand u w huw t))
      (L.canonicalExpand u v (huw.trans hwv) t) := by
  refine H.acyclic.induction (C := fun v ↦ ∀ (hwv : H.Reachable w v),
    IotaRed (L.canonicalExpand w v hwv (L.canonicalExpand u w huw t))
      (L.canonicalExpand u v (huw.trans hwv) t)) v ?_ hwv
  intro v ih hwv
  cases hq : L.prefParent v with
  | none =>
    rw [L.canonicalExpand_of_none w v hwv hq, L.canonicalExpand_of_none u v (huw.trans hwv) hq]
    exact iotaRed_mk_pmap fun _ _ ↦ L.extractField_canonicalExpand_iotaRed huw _ t
  | some q =>
    rw [L.canonicalExpand_of_some w v q hwv hq, L.canonicalExpand_of_some u v q (huw.trans hwv) hq]
    have hpar := ih q (L.prefParent_edge hq)
      (hwv.trans (H.reachable_of_edge (L.prefParent_edge hq)))
    exact (iotaRed_mkParent hpar).trans
      (iotaRed_mk_pmap fun _ _ ↦ L.extractField_canonicalExpand_iotaRed huw _ t)

private theorem coerce_iotaEtaEqv_canonicalExpand [DecidableEq V] (L : RecordLayout H) {u v : V}
    (huv : H.Reachable u v) (t : RecordTerm V F X) :
    IotaEtaEqv L (L.coerce u v huv t) (L.canonicalExpand u v huv t) := by
  refine H.acyclic.induction (C := fun v ↦ ∀ (huv : H.Reachable u v),
    IotaEtaEqv L (L.coerce u v huv t) (L.canonicalExpand u v huv t)) v ?_ huv
  intro v ih huv
  by_cases hpref : L.PrefReachable u v
  · rw [L.coerce_of_prefReachable huv hpref]
    set s := L.projAlongPref u v hpref t with hs_def
    have heta : IotaEtaEqv L s (L.etaExpand v s) :=
      Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr (EtaStep.eta v s)))
    have hextra_eq :
        ((L.extraFields v).map fun f ↦ (f, RecordTerm.projField v f s)) =
        ((L.extraFields v).pmap
          (fun f hf ↦ (f, L.extractField u f
            (H.fields_reachable huv (L.mem_fields_of_mem_extraFields hf)) t))
          (fun _ hf ↦ hf)) := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_map, List.getElem_pmap, Prod.mk.injEq, true_and]
      exact (L.extractField_eq_projField_projAlongPref hpref (List.getElem_mem _) t).symm
    cases hq : L.prefParent v with
    | none =>
      rw [L.canonicalExpand_of_none u v huv hq t]
      rw [L.etaExpand_of_none hq s, hextra_eq] at heta
      exact heta
    | some q =>
      rw [L.canonicalExpand_of_some u v q huv hq t]
      rw [L.etaExpand_of_some hq s, hextra_eq] at heta
      have huq_pref : L.PrefReachable u q := Relation.ReflTransGen.tail hpref hq
      have huq_reach : H.Reachable u q := huv.trans (H.reachable_of_edge (L.prefParent_edge hq))
      have hproj_eq : RecordTerm.projParent v s = L.coerce u q huq_reach t := by
        rw [L.coerce_of_prefReachable huq_reach huq_pref,
          L.projAlongPref_step_right hpref hq huq_pref, hs_def]
      rw [hproj_eq] at heta
      have hpar := ih q (L.prefParent_edge hq) huq_reach
      exact .trans _ _ _ heta (iotaEtaEqv_mkParent hpar)
  · cases hq : L.prefParent v with
    | none =>
      rw [L.coerce_of_not_prefReachable_none huv hpref hq,
        L.canonicalExpand_of_none u v huv hq t]
      exact .refl _
    | some q =>
      rw [L.coerce_of_not_prefReachable_some huv hpref hq,
        L.canonicalExpand_of_some u v q huv hq t]
      have hpar := ih q (L.prefParent_edge hq)
        (huv.trans (H.reachable_of_edge (L.prefParent_edge hq)))
      exact iotaEtaEqv_mkParent hpar

/-- Every path evaluation under any layout `L` is $\iota\eta$-equivalent to the path-independent
`canonicalExpand`. -/
theorem evalPath_iotaEtaEqv_canonicalExpand [DecidableEq V] (L : RecordLayout H) {u v : V}
    (p : DAGPath H u v) (t : RecordTerm V F X) :
    IotaEtaEqv L (L.evalPath p t) (L.canonicalExpand u v p.toReflTransGen t) := by
  induction p with
  | nil =>
    have h0 := L.coerce_iotaEtaEqv_canonicalExpand (u := u) (v := u) H.reachable_rfl t
    rw [L.coerce_of_prefReachable H.reachable_rfl L.prefReachable_rfl, L.projAlongPref_refl] at h0
    exact h0
  | @cons w v q e ih =>
    rw [evalPath_cons, evalEdge]
    have h1 := L.coerce_iotaEtaEqv_canonicalExpand (H.reachable_of_edge e) (L.evalPath q t)
    have h2 := L.iotaEtaEqv_canonicalExpand w v (H.reachable_of_edge e) ih
    have h3 := iotaEtaEqv_of_iotaRed (L := L)
      (L.canonicalExpand_comp_iotaRed q.toReflTransGen (H.reachable_of_edge e) t)
    exact .trans _ _ _ (.trans _ _ _ h1 h2) h3

/-- **Universal $\iota\eta$-Coherence Theorem (§4.1)**: With kernel structure $\eta$-reduction,
any two inheritance paths between the same classes are $\iota\eta$-convertible for EVERY
inheritance DAG `H` and EVERY nested layout `L`. -/
theorem evalPath_iotaEtaEqv [DecidableEq V] (L : RecordLayout H) {u v : V} (p q : DAGPath H u v)
    (t : RecordTerm V F X) :
    IotaEtaEqv L (L.evalPath p t) (L.evalPath q t) := by
  have hp := L.evalPath_iotaEtaEqv_canonicalExpand p t
  have hq := L.evalPath_iotaEtaEqv_canonicalExpand q t
  exact .trans _ _ _ hp (.symm _ _ hq)

end CanonicalExpand

end RecordLayout

/-! ### The `flat_hack` mitigation (§4.2, Fig. 3a) -/

/-- Adjoining an empty root class `none` (`flat_hack`, §4.2) below every class `some v` of `H`. -/
@[expose]
def flatHackDAG {V : Type u} {F : Type v} (H : InheritanceDAG V F) :
    InheritanceDAG (Option V) F where
  edge a b :=
    match a, b with
    | some u, some v => H.edge u v
    | some _, none => True
    | none, _ => False
  acyclic := by
    refine ⟨fun x ↦ ?_⟩
    cases x with
    | none =>
      refine Acc.intro none fun y hy ↦ ?_
      cases y <;> cases hy
    | some u =>
      refine H.acyclic.induction (C := fun u ↦ Acc (fun a b ↦ match b, a with
        | some u, some v => H.edge u v
        | some _, none => True
        | none, _ => False) (some u)) u ?_
      intro u ih
      refine Acc.intro (some u) fun y hy ↦ ?_
      cases y with
      | none =>
        refine Acc.intro none fun z hz ↦ ?_
        cases z <;> cases hz
      | some v => exact ih v hy
  fields a :=
    match a with
    | none => []
    | some u => H.fields u
  fields_nodup a := by
    cases a with
    | none => exact List.nodup_nil
    | some u => exact H.fields_nodup u
  fields_mono := by
    intro a b hab f hf
    cases a with
    | none => cases hab
    | some u =>
      cases b with
      | none => cases hf
      | some v => exact H.fields_mono hab f hf

/-- The star spanning tree rooted at `flat_hack` (`none`): every original class `some u` has
`none` as its unique preferred parent, forcing all original edges to be non-preferred (§4.2). -/
@[expose]
def flatHackLayout {V : Type u} {F : Type v} (H : InheritanceDAG V F) :
    RecordLayout (flatHackDAG H) where
  prefParent a :=
    match a with
    | none => none
    | some _ => some none
  prefParent_edge := by
    intro a p hp
    cases a with
    | none => cases hp
    | some u =>
      cases Option.some.inj hp
      trivial

/-- In `flatHackLayout H`, preferred reachability holds iff `a = b` or `b = none`. -/
theorem flatHackLayout_prefReachable_iff {V : Type u} {F : Type v} (H : InheritanceDAG V F)
    {a b : Option V} :
    (flatHackLayout H).PrefReachable a b ↔ a = b ∨ b = none := by
  constructor
  · intro h
    rcases (flatHackLayout H).prefReachable_iff.mp h with rfl | ⟨p, hp, hpb⟩
    · exact Or.inl rfl
    · cases a with
      | none => cases hp
      | some u =>
        cases Option.some.inj hp
        rcases (flatHackLayout H).prefReachable_iff.mp hpb with rfl | ⟨q, hq, _⟩
        · exact Or.inr rfl
        · cases hq
  · rintro (rfl | rfl)
    · exact (flatHackLayout H).prefReachable_rfl
    · cases a with
      | none => exact (flatHackLayout H).prefReachable_rfl
      | some u => exact Relation.ReflTransGen.single rfl

/-- **`flat_hack` $\iota$-Coherence Theorem (§4.2, Fig. 3a)**: The star layout rooted at
`flat_hack` is always `SubtreeConvex`, hence unconditionally $\iota$-coherent without $\eta$. -/
theorem flatHack_subtreeConvex {V : Type u} {F : Type v} (H : InheritanceDAG V F) :
    (flatHackLayout H).SubtreeConvex := by
  intro a b c hab hbc hac
  rw [flatHackLayout_prefReachable_iff] at hac ⊢
  rcases hac with rfl | rfl
  · exact Or.inl ((flatHackDAG H).eq_of_reachable_of_reachable hab hbc).symm
  · exact Or.inr rfl

/-- Corollary (§4.2): All paths in `flatHackDAG H` under `flatHackLayout H` are $\iota$-coherent
without structure $\eta$-reduction. -/
theorem flatHack_iotaCoherent {V : Type u} {F : Type v} [DecidableEq V] [DecidableEq F]
    (H : InheritanceDAG V F) : (flatHackLayout H).IotaCoherent :=
  (flatHackLayout H).iotaCoherent_iff_subtreeConvex.mpr (flatHack_subtreeConvex H)

/-! ### Existence of $\iota$-coherent spanning trees on every finite single-sink DAG -/

private theorem exists_subtreeConvex_on_downwardClosed {V : Type u} {F : Type v} :
    ∀ (n : ℕ) (H : InheritanceDAG V F) (s : Finset V) (r : V), s.card ≤ n → r ∈ s →
      (∀ u ∈ s, ∀ v, H.edge u v → v ∈ s) →
      (∀ u ∈ s, H.Reachable u r) →
      ∃ p : V → Option V,
        (∀ u ∈ s, ∀ q, p u = some q → H.edge u q ∧ q ∈ s) ∧
        p r = none ∧
        (∀ u ∈ s, Relation.ReflTransGen (fun x y ↦ p x = some y) u r) ∧
        (∀ u ∈ s, ∀ w ∈ s, ∀ z ∈ s,
          H.Reachable u w → H.Reachable w z →
          Relation.ReflTransGen (fun x y ↦ p x = some y) u z →
          Relation.ReflTransGen (fun x y ↦ p x = some y) w z) := by
  intro n
  induction n with
  | zero =>
    intro H s r hcard hr _ _
    have hpos : 0 < s.card := Finset.card_pos.mpr ⟨r, hr⟩
    omega
  | succ n ih =>
    intro H s r hcard hr hdown hreach
    classical
    by_cases hne : (s.erase r).Nonempty
    · let a : V := H.acyclic.min (s.erase r : Set V) hne
      have ha_mem_erase : a ∈ s.erase r := H.acyclic.min_mem (s.erase r : Set V) hne
      have ha_ne_r : a ≠ r := (Finset.mem_erase.mp ha_mem_erase).1
      have ha_s : a ∈ s := (Finset.mem_erase.mp ha_mem_erase).2
      have ha_edge_r : H.edge a r := by
        rcases Relation.ReflTransGen.cases_head (hreach a ha_s) with h_eq | ⟨b, hab, _⟩
        · exact (ha_ne_r h_eq).elim
        · have hb_s : b ∈ s := hdown a ha_s b hab
          by_cases hbr_eq : b = r
          · subst hbr_eq; exact hab
          · have hb_erase : b ∈ (s.erase r : Set V) := Finset.mem_erase.mpr ⟨hbr_eq, hb_s⟩
            exact (H.acyclic.not_lt_min (s.erase r : Set V) hb_erase hab).elim
      let sA : Finset V := s.filter fun v ↦ H.Reachable v a
      let sB : Finset V := s.filter fun v ↦ ¬ H.Reachable v a
      have hr_not_sA : r ∉ sA := by
        intro hmem
        have hra : H.Reachable r a := (Finset.mem_filter.mp hmem).2
        exact ha_ne_r (H.eq_of_reachable_of_reachable (H.reachable_of_edge ha_edge_r) hra)
      have ha_sA : a ∈ sA := Finset.mem_filter.mpr ⟨ha_s, H.reachable_rfl⟩
      have hr_sB : r ∈ sB := Finset.mem_filter.mpr ⟨hr, fun hra ↦ hr_not_sA
        (Finset.mem_filter.mpr ⟨hr, hra⟩)⟩
      have hsA_le : sA.card ≤ n := by
        have hlt : sA.card < s.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset _ s, fun heq ↦ hr_not_sA (heq ▸ hr)⟩)
        omega
      have hsB_le : sB.card ≤ n := by
        have hlt : sB.card < s.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset _ s, fun heq ↦ by
              have : a ∈ sB := heq ▸ ha_s
              exact (Finset.mem_filter.mp this).2 H.reachable_rfl⟩)
        omega
      have hsB_down : ∀ u ∈ sB, ∀ v, H.edge u v → v ∈ sB := by
        intro u hu v huv
        have hu_s := (Finset.mem_filter.mp hu).1
        have hu_na := (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr ⟨hdown u hu_s v huv,
          fun hva ↦ hu_na ((H.reachable_of_edge huv).trans hva)⟩
      let HA : InheritanceDAG V F :=
        { edge := fun u v ↦ H.edge u v ∧ v ∈ sA
          acyclic := H.acyclic.of_le (fun _ _ h ↦ h.1)
          fields := H.fields
          fields_nodup := H.fields_nodup
          fields_mono := fun h ↦ H.fields_mono h.1 }
      have hreach_in_HA : ∀ {u z : V}, u ∈ sA → z ∈ sA → H.Reachable u z → HA.Reachable u z := by
        intro u z hu hz huz
        refine Relation.ReflTransGen.head_induction_on huz ?_ ?_ hu
        · intro _; exact Relation.ReflTransGen.refl
        · intro x y hxy hyz ih_r hx
          have hxs : x ∈ s := (Finset.mem_filter.mp hx).1
          have hys : y ∈ s := hdown x hxs y hxy
          have hza : H.Reachable z a := (Finset.mem_filter.mp hz).2
          have hyA : y ∈ sA := Finset.mem_filter.mpr ⟨hys, hyz.trans hza⟩
          exact Relation.ReflTransGen.head ⟨hxy, hyA⟩ (ih_r hyA)
      rcases ih HA sA a hsA_le ha_sA (fun _ _ _ h ↦ h.2)
          (fun u hu ↦ hreach_in_HA hu ha_sA (Finset.mem_filter.mp hu).2) with
        ⟨pA, hpA_edge, hpA_a, hpA_reach, hpA_conv⟩
      rcases ih H sB r hsB_le hr_sB hsB_down (fun u hu ↦ hreach u (Finset.mem_filter.mp hu).1) with
        ⟨pB, hpB_edge, hpB_r, hpB_reach, hpB_conv⟩
      let p : V → Option V := fun v ↦
        if v = a then some r else if v ∈ sA then pA v else pB v
      have hp_r : p r = none := by
        simp [p, ha_ne_r.symm, hr_not_sA, hpB_r]
      have hp_of_sB : ∀ {u : V}, u ∈ sB → p u = pB u := by
        intro u hu
        have hu_na : ¬ H.Reachable u a := (Finset.mem_filter.mp hu).2
        have hu_ne_a : u ≠ a := fun h ↦ hu_na (h ▸ H.reachable_rfl)
        have hu_not_sA : u ∉ sA := fun h ↦ hu_na (Finset.mem_filter.mp h).2
        simp [p, hu_ne_a, hu_not_sA]
      have hpA_to_p : ∀ {u v : V}, u ∈ sA →
          Relation.ReflTransGen (fun x y ↦ pA x = some y) u v →
          Relation.ReflTransGen (fun x y ↦ p x = some y) u v := by
        intro u v hu h
        refine Relation.ReflTransGen.head_induction_on h (fun _ ↦ .refl) ?_ hu
        intro x y hxy _ ih_r hx
        have hx_ne_a : x ≠ a := by
          rintro rfl; rw [hpA_a] at hxy; cases hxy
        have hpx : p x = some y := by simp [p, hx_ne_a, hx, hxy]
        exact Relation.ReflTransGen.head hpx (ih_r (hpA_edge x hx y hxy).2)
      have hpB_to_p : ∀ {u v : V}, u ∈ sB →
          Relation.ReflTransGen (fun x y ↦ pB x = some y) u v →
          Relation.ReflTransGen (fun x y ↦ p x = some y) u v := by
        intro u v hu h
        refine Relation.ReflTransGen.head_induction_on h (fun _ ↦ .refl) ?_ hu
        intro x y hxy _ ih_r hx
        have hpx : p x = some y := by rw [hp_of_sB hx]; exact hxy
        exact Relation.ReflTransGen.head hpx (ih_r (hpB_edge x hx y hxy).2)
      have hp_sB_closed : ∀ {u v : V}, u ∈ sB →
          Relation.ReflTransGen (fun x y ↦ p x = some y) u v →
          v ∈ sB ∧ Relation.ReflTransGen (fun x y ↦ pB x = some y) u v := by
        intro u v hu h
        refine Relation.ReflTransGen.head_induction_on h (fun hx ↦ ⟨hx, .refl⟩) ?_ hu
        intro x y hxy _ ih_r hx
        rw [hp_of_sB hx] at hxy
        have hyB : y ∈ sB := (hpB_edge x hx y hxy).2
        rcases ih_r hyB with ⟨hvB, hyz⟩
        exact ⟨hvB, Relation.ReflTransGen.head hxy hyz⟩
      have hp_from_sA : ∀ {u v : V}, u ∈ sA →
          Relation.ReflTransGen (fun x y ↦ p x = some y) u v →
          (v ∈ sA ∧ Relation.ReflTransGen (fun x y ↦ pA x = some y) u v) ∨ v = r := by
        intro u v hu h
        refine Relation.ReflTransGen.head_induction_on h (fun hx ↦ Or.inl ⟨hx, .refl⟩) ?_ hu
        intro x y hxy hyv ih_r hx
        by_cases hxa : x = a
        · subst hxa
          have hyr : y = r := by simp [p] at hxy; exact hxy.symm
          subst hyr
          rcases Relation.ReflTransGen.cases_head hyv with rfl | ⟨z, hrz, _⟩
          · exact Or.inr rfl
          · rw [hp_r] at hrz; cases hrz
        · have hxyA : pA x = some y := by simpa [p, hxa, hx] using hxy
          have hyA : y ∈ sA := (hpA_edge x hx y hxyA).2
          rcases ih_r hyA with ⟨hvA, hyvA⟩ | hvr
          · exact Or.inl ⟨hvA, Relation.ReflTransGen.head hxyA hyvA⟩
          · exact Or.inr hvr
      refine ⟨p, ?_, hp_r, ?_, ?_⟩
      · intro u hu q hq
        by_cases hua : u = a
        · subst hua
          have hqr : q = r := by simp [p] at hq; exact hq.symm
          subst hqr
          exact ⟨ha_edge_r, hr⟩
        · by_cases huA : u ∈ sA
          · have hqA : pA u = some q := by simpa [p, hua, huA] using hq
            have ⟨he, hqs⟩ := hpA_edge u huA q hqA
            exact ⟨he.1, (Finset.mem_filter.mp hqs).1⟩
          · have huB : u ∈ sB := Finset.mem_filter.mpr
              ⟨hu, fun h ↦ huA (Finset.mem_filter.mpr ⟨hu, h⟩)⟩
            rw [hp_of_sB huB] at hq
            have ⟨he, hqs⟩ := hpB_edge u huB q hq
            exact ⟨he, (Finset.mem_filter.mp hqs).1⟩
      · intro u hu
        by_cases huA : u ∈ sA
        · have h1 := hpA_to_p huA (hpA_reach u huA)
          have h2 : p a = some r := by simp [p]
          exact Relation.ReflTransGen.tail h1 h2
        · have huB : u ∈ sB := Finset.mem_filter.mpr
            ⟨hu, fun h ↦ huA (Finset.mem_filter.mpr ⟨hu, h⟩)⟩
          exact hpB_to_p huB (hpB_reach u huB)
      · intro u hu w hw z hz huw hwz huz
        by_cases hzr : z = r
        · subst hzr
          by_cases hwA : w ∈ sA
          · exact Relation.ReflTransGen.tail (hpA_to_p hwA (hpA_reach w hwA)) (by simp [p])
          · have hwB : w ∈ sB := Finset.mem_filter.mpr
              ⟨hw, fun h ↦ hwA (Finset.mem_filter.mpr ⟨hw, h⟩)⟩
            exact hpB_to_p hwB (hpB_reach w hwB)
        · by_cases hzA : z ∈ sA
          · have hza : H.Reachable z a := (Finset.mem_filter.mp hzA).2
            have hwA : w ∈ sA := Finset.mem_filter.mpr ⟨hw, hwz.trans hza⟩
            have huA : u ∈ sA := Finset.mem_filter.mpr ⟨hu, huw.trans (hwz.trans hza)⟩
            rcases hp_from_sA huA huz with ⟨_, huzA⟩ | h_eq
            · exact hpA_to_p hwA (hpA_conv u huA w hwA z hzA
                (hreach_in_HA huA hwA huw) (hreach_in_HA hwA hzA hwz) huzA)
            · exact (hzr h_eq).elim
          · have hzB : z ∈ sB := Finset.mem_filter.mpr
              ⟨hz, fun h ↦ hzA (Finset.mem_filter.mpr ⟨hz, h⟩)⟩
            have huB : u ∈ sB := by
              by_contra hu_notB
              have huA : u ∈ sA := Finset.mem_filter.mpr
                ⟨hu, by
                  by_contra hna
                  exact hu_notB (Finset.mem_filter.mpr ⟨hu, hna⟩)⟩
              rcases hp_from_sA huA huz with ⟨hzA', _⟩ | h_eq
              · exact hzA hzA'
              · exact hzr h_eq
            have hwB : w ∈ sB := by
              have hu_na : ¬ H.Reachable u a := (Finset.mem_filter.mp huB).2
              exact Finset.mem_filter.mpr ⟨hw, fun hwa ↦ hu_na (huw.trans hwa)⟩
            have huzB := (hp_sB_closed huB huz).2
            exact hpB_to_p hwB (hpB_conv u huB w hwB z hzB huw hwz huzB)
    · refine ⟨fun _ ↦ none, (fun _ _ _ h ↦ by cases h), rfl, ?_, ?_⟩
      · intro u hu
        have hur : u = r := by
          by_contra hne'
          exact hne ⟨u, Finset.mem_erase.mpr ⟨hne', hu⟩⟩
        subst hur; exact .refl
      · intro u hu w hw z hz _ _ _
        have hwr : w = r := by
          by_contra hne'
          exact hne ⟨w, Finset.mem_erase.mpr ⟨hne', hw⟩⟩
        have hzr : z = r := by
          by_contra hne'
          exact hne ⟨z, Finset.mem_erase.mpr ⟨hne', hz⟩⟩
        subst hwr; subst hzr; exact .refl

/-- **Existence of $\iota$-Coherent Spanning Trees**: Every finite single-sink inheritance DAG
admits a spanning in-arborescence rooted at its sink that is `SubtreeConvex`, hence
$\iota$-coherent without structure $\eta$-reduction. -/
theorem exists_subtreeConvex_spanningTree {V : Type u} {F : Type v}
    [Finite V] [DecidableEq V] [DecidableEq F] (H : InheritanceDAG V F) (r : V)
    (hroot : ∀ u : V, H.Reachable u r) :
    ∃ L : RecordLayout H, L.IsSpanningTree r ∧ L.SubtreeConvex ∧ L.IotaCoherent := by
  let _ : Fintype V := Fintype.ofFinite V
  rcases exists_subtreeConvex_on_downwardClosed (Fintype.card V) H Finset.univ r le_rfl
      (Finset.mem_univ r) (fun _ _ v _ ↦ Finset.mem_univ v) (fun u _ ↦ hroot u) with
    ⟨p, hp_edge, hp_r, hp_reach, hp_conv⟩
  let L : RecordLayout H :=
    { prefParent := p
      prefParent_edge := fun {u q} hq ↦ (hp_edge u (Finset.mem_univ u) q hq).1 }
  have hconv : L.SubtreeConvex :=
    fun u w z huw hwz huz ↦
      hp_conv u (Finset.mem_univ u) w (Finset.mem_univ w) z (Finset.mem_univ z) huw hwz huz
  exact ⟨L, ⟨hp_r, fun u ↦ hp_reach u (Finset.mem_univ u)⟩, hconv,
    L.iotaCoherent_iff_subtreeConvex.mpr hconv⟩

end Papers.arxiv_2306_00617
