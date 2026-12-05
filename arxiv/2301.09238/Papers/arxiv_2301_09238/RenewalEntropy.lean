module

/- Source paper attribution (adapted work):
   Adapted from: Daniel Gonçalves, Danilo Royer, and Felipe Augusto Tasca,
   "Entropy of local homeomorphisms with applications to infinite alphabet shift spaces",
   arXiv:2301.09238 (published in Int. Math. Res. Not., 2023,
   https://doi.org/10.1093/imrn/rnad205), https://arxiv.org/abs/2301.09238.
   Copyright (c) 2023 Daniel Gonçalves, Danilo Royer, and Felipe Augusto Tasca,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Dynamics.Topological.DeaconuRenault.Shift
public import Papers.arxiv_2301_09238.CoverEntropy

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Topological Entropy of the Renewal Shift Ultragraph

This module formalizes Section 7.4 of `arXiv:2301.09238`: the Renewal shift modeled as a countable
ultragraph `Papers.arxiv_2301_09238.renewalUltragraph` with vertices `ℕ` (`k` representing
$v_{k+1}$) and edges `Option ℕ` (`none` representing $e$ with $s(e) = v_1$,
$r(e) = \{v_i : i \ge 1\}$ and `some i` representing $f_{i+1}$ with $s(f_{i+1}) = v_{i+2}$,
$r(f_{i+1}) = \{v_{i+1}\}$), its RFUM structure, compactness of its shift space, its finite clopen
cover family $\alpha^m$, the exact dynamical partition count $N(\alpha^m_n, X_n) = 2^n |\alpha^m|$,
vanishing diameter along any simple-ultrapath enumeration, and the resulting topological entropy
$h(\sigma) = \log 2$.

## Main declarations

* `Papers.arxiv_2301_09238.renewalUltragraph`,
  `Papers.arxiv_2301_09238.renewalUltragraph_hasNoSinks`,
  `Papers.arxiv_2301_09238.renewalUltragraph_isMinInfEmitter_iff`,
  `Papers.arxiv_2301_09238.renewalUltragraph_satisfiesRFUM`: the Renewal shift ultragraph, unique
  minimal infinite emitter `Set.univ`, and Condition (RFUM).
* `Papers.arxiv_2301_09238.renewalShiftMap`,
  `Papers.arxiv_2301_09238.compactSpace_renewalShiftPoint`,
  `Papers.arxiv_2301_09238.renewalShiftMap_dom_ne_univ`: the Renewal shift Deaconu–Renault
  system, compactness of its shift space, and non-completeness of its open shift domain
  (`renewalZeroPoint ∉ dom`).
* `Papers.arxiv_2301_09238.renewalEdgeFinset`, `Papers.arxiv_2301_09238.renewalCover`,
  `Papers.arxiv_2301_09238.renewalCover_isOpenCover`,
  `Papers.arxiv_2301_09238.renewalCover_pairwiseDisjoint`,
  `Papers.arxiv_2301_09238.renewalCover_finite`, `Papers.arxiv_2301_09238.renewalCoverCard_pos`:
  the finite clopen partition $\alpha^m$ of the Renewal shift space for $m \ge 1$.
* `Papers.arxiv_2301_09238.renewal_subcoverMincard_dynCover`,
  `Papers.arxiv_2301_09238.renewal_coverEntropyRel`: the exact dynamical subcover cardinality
  $N(\alpha^m_n, X_n) = 2^n |\alpha^m|$ and relative cover entropy
  $h(\alpha^m, \sigma, X) = \log 2$.
* `Papers.arxiv_2301_09238.renewal_tendsto_coverDiam`,
  `Papers.arxiv_2301_09238.renewal_topologicalCompactEntropy_univ`,
  `Papers.arxiv_2301_09238.renewal_topologicalEntropy`: vanishing cover diameter for any
  simple-ultrapath enumeration and exact topological entropy $h(\sigma) = h(\sigma, X) = \log 2$.

## Source correspondence

Section 7.4 (*The entropy of the Renewal shift*) of `arXiv:2301.09238`:

* Renewal ultragraph $\mathcal{G}$, vertices $\{v_i\}_{i \ge 1}$ (`ℕ`, $v_{k+1} \leftrightarrow k$)
  and edges $\{e, f_i : i \ge 1\}$ (`Option ℕ` via $e \leftrightarrow \mathtt{none}$,
  $f_{i+1} \leftrightarrow \mathtt{some}\, i$): `Papers.arxiv_2301_09238.renewalUltragraph`,
  `Papers.arxiv_2301_09238.renewalUltragraph_hasNoSinks`,
  `Papers.arxiv_2301_09238.renewalUltragraph_satisfiesRFUM`.
* Compactness of $(X, d)$: `Papers.arxiv_2301_09238.compactSpace_renewalShiftPoint`.
* Edge set $F = \{e, f_1, \dots, f_m\}$, path sets $Q, R$, and clopen cover $\alpha^m$:
  `Papers.arxiv_2301_09238.renewalEdgeFinset`, `Papers.arxiv_2301_09238.renewalCover`,
  `Papers.arxiv_2301_09238.renewalCover_isOpenCover`,
  `Papers.arxiv_2301_09238.renewalCover_pairwiseDisjoint`.
* Exact subcover count $N(\alpha^m_n, X_n) = 2^n |\alpha^m|$ and
  $h(\alpha^m, \sigma, X) = \log 2$: `Papers.arxiv_2301_09238.renewal_subcoverMincard_dynCover`,
  `Papers.arxiv_2301_09238.renewal_coverEntropyRel`.
* Vanishing diameter $\lim_{m \to \infty} \mathrm{diam}(\alpha^m) = 0$ and topological entropy
  $h(\sigma, X) = h(\sigma) = \log 2$: `Papers.arxiv_2301_09238.renewal_tendsto_coverDiam`,
  `Papers.arxiv_2301_09238.renewal_topologicalCompactEntropy_univ`,
  `Papers.arxiv_2301_09238.renewal_topologicalEntropy`.

## Formalization Notes

* In Section 7.4 of `arXiv:2301.09238`, the displayed identity
  $D_{(r(e), r(e)), F} = \bigcup_{i = m + 1}^\infty D_{f_i}$ omits the length-$0$ finite boundary
  point $(r(e), r(e)) \in D_{(r(e), r(e)), F}$, and consequently
  $\sigma^{-1}(D_{(r(e), r(e)), F}) = \left(\bigcup_{i = m + 2}^\infty D_{f_i}\right) \cup D_{e, F}$
  equals $(D_{(r(e), r(e)), F \cup \{f_{m+1}\}} \setminus \{(r(e), r(e))\}) \cup D_{e, F}$ rather
  than containing $(r(e), r(e)) \notin \mathrm{Dom}(\sigma)$. Because every dynamical subset
  $X_n = \mathrm{Dom}(\sigma^n)$ ($n \ge 1$) excludes $(r(e), r(e))$, the exact partition count
  $N(\alpha^m_n, X_n) = 2^n |\alpha^m|$ and the resulting entropy $h(\sigma) = \log 2$ remain
  unchanged.
-/

@[expose] public section

open ENNReal Filter Set TopologicalSpace Topology

namespace Papers.arxiv_2301_09238

open Dynamics PaperLib.Dynamics PaperLib.Dynamics.DeaconuRenaultMap

/-! ### 1. The Renewal Shift Ultragraph and Shift Space -/

section RenewalUltragraph

/-- The Renewal shift ultragraph $\mathcal{G}$ on vertices `ℕ` (`k` representing $v_{k+1}$) and
edges `Option ℕ` (`none` representing $e$ with $s(e) = v_1$, $r(e) = \{v_i : i \ge 1\}$;
`some i` representing $f_{i+1}$ with $s(f_{i+1}) = v_{i+2}$, $r(f_{i+1}) = \{v_{i+1}\}$). -/
def renewalUltragraph : Ultragraph ℕ (Option ℕ) where
  source | none => 0 | some i => i + 1
  range | none => Set.univ | some i => {i}
  range_nonempty | none => ⟨0, trivial⟩ | some i => ⟨i, rfl⟩

@[simp, grind =] theorem renewalUltragraph_source_none : renewalUltragraph.source none = 0 := rfl
@[simp, grind =] theorem renewalUltragraph_source_some (i : ℕ) :
    renewalUltragraph.source (some i) = i + 1 := rfl
@[simp, grind =] theorem renewalUltragraph_range_none :
    renewalUltragraph.range none = Set.univ := rfl
@[simp, grind =] theorem renewalUltragraph_range_some (i : ℕ) :
    renewalUltragraph.range (some i) = {i} := rfl

/-- The source map of `renewalUltragraph` is injective: each vertex emits a unique edge. -/
theorem renewalUltragraph_source_injective : Function.Injective renewalUltragraph.source := by
  intro a b hab
  cases a with
  | none => cases b with | none => rfl | some j => exact absurd hab (Nat.zero_ne_add_one j)
  | some i => cases b with
    | none => exact absurd hab.symm (Nat.zero_ne_add_one i)
    | some j => exact congrArg some (Nat.succ.inj hab)

/-- The unique edge emitted by vertex `v` in `renewalUltragraph`. -/
def renewalOutEdge : ℕ → Option ℕ | 0 => none | k + 1 => some k

@[simp, grind =] theorem renewalUltragraph_source_outEdge (v : ℕ) :
    renewalUltragraph.source (renewalOutEdge v) = v := by cases v <;> rfl

/-- `renewalUltragraph` has no sinks: every vertex emits a unique edge. -/
theorem renewalUltragraph_hasNoSinks : renewalUltragraph.HasNoSinks := fun v ↦
  ⟨renewalOutEdge v, by simp⟩

/-- Every singleton vertex emits a single edge in `renewalUltragraph`. -/
theorem renewalUltragraph_emitted_singleton (v : ℕ) :
    renewalUltragraph.emitted {v} = {renewalOutEdge v} := by
  ext a; simp only [Ultragraph.mem_emitted, mem_singleton_iff]
  exact ⟨fun h ↦ renewalUltragraph_source_injective (by simpa using h), fun h ↦ by simp [h]⟩

/-- Every element of `𝒢⁰` in `renewalUltragraph` is either finite or `Set.univ`. -/
theorem renewalUltragraph_memSetAlg_finite_or_univ {A : Set ℕ}
    (hA : renewalUltragraph.MemSetAlg A) : A.Finite ∨ A = Set.univ := by
  induction hA with
  | singleton v => exact Or.inl (Set.finite_singleton v)
  | range a => cases a with | none => exact Or.inr rfl | some i => exact Or.inl (finite_singleton i)
  | union _ _ ih₁ ih₂ =>
    rcases ih₁ with h₁ | rfl
    · rcases ih₂ with h₂ | rfl
      · exact Or.inl (h₁.union h₂)
      · exact Or.inr (union_univ _)
    · exact Or.inr (univ_union _)
  | inter _ _ _ ih₁ ih₂ =>
    rcases ih₁ with h₁ | rfl
    · exact Or.inl (h₁.subset inter_subset_left)
    · rcases ih₂ with h₂ | rfl
      · exact Or.inl (h₂.subset inter_subset_right)
      · exact Or.inr (univ_inter _)

/-- `Set.univ` is a minimal infinite emitter of `renewalUltragraph`. -/
theorem renewalUltragraph_isMinInfEmitter_univ : renewalUltragraph.IsMinInfEmitter Set.univ := by
  refine ⟨⟨.range none, ?_⟩, fun B hB _ ↦
    (renewalUltragraph_memSetAlg_finite_or_univ hB.1).resolve_left fun hfin ↦
      hB.2 (hfin.preimage renewalUltragraph_source_injective.injOn)⟩
  rw [show renewalUltragraph.emitted Set.univ = Set.univ by ext a; simp]; exact Set.infinite_univ

/-- `Set.univ` is the unique minimal infinite emitter of `renewalUltragraph`. -/
@[simp] theorem renewalUltragraph_isMinInfEmitter_iff {A : Set ℕ} :
    renewalUltragraph.IsMinInfEmitter A ↔ A = Set.univ :=
  ⟨fun hA ↦ (renewalUltragraph_memSetAlg_finite_or_univ hA.1.1).resolve_left fun hfin ↦
      hA.1.2 (hfin.preimage renewalUltragraph_source_injective.injOn),
    fun h ↦ h ▸ renewalUltragraph_isMinInfEmitter_univ⟩

/-- `renewalUltragraph` satisfies Condition (RFUM). -/
theorem renewalUltragraph_satisfiesRFUM : renewalUltragraph.SatisfiesRFUM := fun a ↦ by
  cases a with
  | none =>
    exact ⟨∅, {Set.univ}, by simp,
      fun _ hM ↦ Finset.mem_singleton.mp hM ▸ renewalUltragraph_isMinInfEmitter_univ, by simp⟩
  | some i =>
    refine ⟨{i}, ∅, fun v hv ↦ ?_, by simp, by simp⟩
    rw [Finset.mem_singleton.mp hv, renewalUltragraph_emitted_singleton]
    exact Set.finite_singleton _

/-- The Deaconu–Renault shift system `(X, σ)` of the Renewal shift ultragraph. -/
def renewalShiftMap : DeaconuRenaultMap renewalUltragraph.ShiftPoint :=
  renewalUltragraph.shiftMap renewalUltragraph_hasNoSinks renewalUltragraph_satisfiesRFUM

/-- The unique length-`0` boundary point `(r(e), r(e))` of the Renewal shift space. -/
def renewalZeroPoint : renewalUltragraph.ShiftPoint :=
  .finZero Set.univ renewalUltragraph_isMinInfEmitter_univ

@[simp, grind =] theorem renewalZeroPoint_length : renewalZeroPoint.length = 0 := rfl

/-- The whole Renewal shift space equals the cylinder `D_{(r(e), r(e))}`. -/
theorem renewal_cylinder_zero_univ :
    renewalUltragraph.cylinder (.zero (renewalUltragraph.range none) (.range none)) = Set.univ := by
  ext x; cases x <;> simp

/-- The Renewal shift space is compact. -/
scoped instance compactSpace_renewalShiftPoint : CompactSpace renewalUltragraph.ShiftPoint where
  isCompact_univ := renewal_cylinder_zero_univ ▸
    renewalUltragraph.isCompact_cylinder renewalUltragraph_hasNoSinks
      renewalUltragraph_satisfiesRFUM (.zero (renewalUltragraph.range none) (.range none))

/-- The open shift domain `renewalShiftMap.dom` is the complement of `{renewalZeroPoint}`. -/
theorem renewalShiftMap_dom_eq_compl_zero : renewalShiftMap.dom = {renewalZeroPoint}ᶜ := by
  ext x
  simp only [renewalShiftMap, Ultragraph.shiftMap_dom, Ultragraph.mem_shiftDom_iff, mem_compl_iff,
    mem_singleton_iff]
  cases x with
  | inf _ => simp [renewalZeroPoint]
  | finZero A hA =>
    rcases renewalUltragraph_isMinInfEmitter_iff.mp hA with rfl; simp [renewalZeroPoint]
  | finPos α hne _ _ _ _ =>
    simp [renewalZeroPoint, Nat.succ_le_of_lt (List.length_pos_of_ne_nil hne)]

/-- The shift domain of the Renewal shift is a proper subset of the shift space. -/
theorem renewalShiftMap_dom_ne_univ : renewalShiftMap.dom ≠ Set.univ := fun h ↦
  (renewalShiftMap_dom_eq_compl_zero ▸ (h.symm ▸ mem_univ renewalZeroPoint)) rfl

/-- The two incoming edges whose range contains vertex `v` are `none` and `some v`. -/
theorem renewalUltragraph_mem_range_iff {a : Option ℕ} {v : ℕ} :
    v ∈ renewalUltragraph.range a ↔ a = none ∨ a = some v := by cases a <;> simp [eq_comm]

/-- Any positive-length finite boundary point in `renewalUltragraph` ends in `none` ($e$). -/
theorem renewal_finPos_getLast_eq_none {α : List (Option ℕ)} {hne : α ≠ []}
    {A : Set ℕ} (hA : renewalUltragraph.IsMinInfEmitter A)
    (hsub : A ⊆ renewalUltragraph.pathRange α hne) : α.getLast hne = none := by
  rcases renewalUltragraph_isMinInfEmitter_iff.mp hA with rfl
  rw [Ultragraph.pathRange_def] at hsub
  cases hlast : α.getLast hne with
  | none => rfl
  | some i => rw [hlast] at hsub; exact absurd (hsub (mem_univ (i + 1))) (by simp)

/-- A point `x` has `x.edgeAt? 0 = none` iff `x = renewalZeroPoint`. -/
theorem renewal_edgeAt?_zero_eq_none_iff {x : renewalUltragraph.ShiftPoint} :
    x.edgeAt? 0 = none ↔ x = renewalZeroPoint := by
  cases x with
  | inf _ => simp [renewalZeroPoint]
  | finZero A hA =>
    rcases renewalUltragraph_isMinInfEmitter_iff.mp hA with rfl; simp [renewalZeroPoint]
  | finPos α hne _ _ _ _ =>
    simp [renewalZeroPoint, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hne)]

private lemma renewal_source_mem_range_of_edgeAt? {x : renewalUltragraph.ShiftPoint} {k : ℕ}
    {a b : Option ℕ} (ha : x.edgeAt? k = some a) (hb : x.edgeAt? (k + 1) = some b) :
    renewalUltragraph.source b ∈ renewalUltragraph.range a := by
  have hlt := Ultragraph.ShiftPoint.edgeAt?_eq_some_lt_length hb
  have hle : ((k + 2 : ℕ) : ℕ∞) ≤ x.length := by
    cases hxl : x.length with
    | top => exact le_top
    | coe n =>
      rw [hxl, ENat.natCast_lt_natCast] at hlt
      exact ENat.natCast_le_natCast.mpr (by omega)
  have hlen : (x.prefixList (k + 2)).length = k + 2 := Ultragraph.ShiftPoint.prefixList_length hle
  have hstep := Ultragraph.ShiftPoint.prefixList_isPath x (k + 2) k (by omega)
  have hg1 := x.prefixList_getElem? (i := k) (n := k + 2) (by omega)
  have hg2 := x.prefixList_getElem? (i := k + 1) (n := k + 2) (by omega)
  rw [List.getElem?_eq_getElem (by omega), ha, Option.some.injEq] at hg1
  rw [List.getElem?_eq_getElem (by omega), hb, Option.some.injEq] at hg2
  rwa [hg1, hg2] at hstep

/-- Canonical infinite path starting at vertex `v`, descending to `0` and looping on `none`. -/
def renewalInfPathAtVert (v : ℕ) : renewalUltragraph.InfPath where
  val n := renewalOutEdge (v - n)
  property n := by
    rw [renewalUltragraph_source_outEdge]
    cases hv : v - n with
    | zero =>
      have hv1 : v - (n + 1) = 0 := by omega
      simp [hv, hv1, renewalOutEdge]
    | succ k =>
      have hv1 : v - (n + 1) = k := by omega
      simp [hv, hv1, renewalOutEdge]

@[simp] theorem renewalInfPathAtVert_zero (v : ℕ) :
    (renewalInfPathAtVert v).1 0 = renewalOutEdge v := by simp [renewalInfPathAtVert]

/-- Construct an infinite path in `renewalUltragraph` starting at edge `a`. -/
def renewalInfPathFrom (a : Option ℕ) : renewalUltragraph.InfPath :=
  renewalInfPathAtVert (renewalUltragraph.source a)

@[simp] theorem renewalInfPathFrom_zero (a : Option ℕ) : (renewalInfPathFrom a).1 0 = a :=
  renewalUltragraph_source_injective (by simp [renewalInfPathFrom])

/-- Construct an infinite path in `renewalUltragraph` starting with any nonempty finite path `β`. -/
def renewalInfPathWithPrefix (β : List (Option ℕ)) (hne : β ≠ [])
    (hpath : renewalUltragraph.IsPath β) : renewalUltragraph.InfPath :=
  let v₀ : ℕ := match β.getLast hne with | none => 0 | some j => j
  ⟨fun n ↦ if hn : n < β.length then β[n] else (renewalInfPathAtVert v₀).1 (n - β.length),
    fun n ↦ by
      dsimp only
      by_cases hn1 : n + 1 < β.length
      · rw [dite_eq_left hn1, dite_eq_left (Nat.lt_of_succ_lt hn1)]; exact hpath n hn1
      · by_cases hn : n < β.length
        · rw [dite_eq_right hn1, dite_eq_left hn, show n + 1 - β.length = 0 by omega,
            renewalInfPathAtVert_zero, renewalUltragraph_source_outEdge]
          have hlast : β[n]'hn = β.getLast hne := by rw [List.getLast_eq_getElem]; congr 1; omega
          rw [hlast]; cases hgl : β.getLast hne <;> simp [v₀, hgl]
        · rw [dite_eq_right hn1, dite_eq_right hn,
            show n + 1 - β.length = n - β.length + 1 by omega]
          exact (renewalInfPathAtVert v₀).2 (n - β.length)⟩

theorem renewalInfPathWithPrefix_prefixList (β : List (Option ℕ)) (hne : β ≠ [])
    (hpath : renewalUltragraph.IsPath β) :
    (Ultragraph.ShiftPoint.inf (renewalInfPathWithPrefix β hne hpath)).prefixList β.length = β :=
  List.ext_getElem (by simp) fun _ _ hi₂ ↦ by
    simp only [Ultragraph.ShiftPoint.prefixList_inf, List.getElem_ofFn, renewalInfPathWithPrefix]
    exact dite_eq_left hi₂

end RenewalUltragraph

/-! ### 2. The Open Cover Family `α^m` of the Renewal Shift -/

section RenewalCover

/-- The finite edge set $F_m = \{e, f_1, \dots, f_m\}$ (`none` and `some 0, ..., some (m - 1)`). -/
def renewalEdgeFinset (m : ℕ) : Finset (Option ℕ) := insert none ((Finset.range m).image some)

@[simp, grind =] theorem mem_renewalEdgeFinset_iff {m : ℕ} {a : Option ℕ} :
    a ∈ renewalEdgeFinset m ↔ a = none ∨ ∃ i < m, a = some i := by
  simp only [renewalEdgeFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
  exact or_congr_right ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h.symm⟩⟩

theorem none_mem_renewalEdgeFinset (m : ℕ) : none ∈ renewalEdgeFinset m := by
  simp [renewalEdgeFinset]
theorem some_mem_renewalEdgeFinset_iff {m i : ℕ} :
    some i ∈ renewalEdgeFinset m ↔ i < m := by simp

/-- Nonempty paths $\beta$ with edges in $F_m$, last edge $e$, and $|\beta| < m$. -/
def renewalPathQ (m : ℕ) : Set (List (Option ℕ)) :=
  {β | ∃ (hne : β ≠ []), renewalUltragraph.IsPath β ∧ (∀ a ∈ β, a ∈ renewalEdgeFinset m) ∧
    β.getLast hne = none ∧ β.length < m}

/-- Paths $\gamma$ with edges in $F_m$ and $|\gamma| = m$. -/
def renewalPathR (m : ℕ) : Set (List (Option ℕ)) :=
  {γ | renewalUltragraph.IsPath γ ∧ (∀ a ∈ γ, a ∈ renewalEdgeFinset m) ∧ γ.length = m}

/-- Punctured cylinder $D_{(r(e), r(e)), F_m}$ at the length-`0` boundary point. -/
def renewalZeroPiece (m : ℕ) : Set renewalUltragraph.ShiftPoint :=
  renewalUltragraph.puncturedCylinder renewalZeroPoint (by simp [renewalZeroPoint])
    (renewalEdgeFinset m)

/-- Punctured cylinder $D_{\beta, F_m}$ for $\beta \in Q_m$. -/
def renewalQPiece (m : ℕ) (β : List (Option ℕ)) (hβ : β ∈ renewalPathQ m) :
    Set renewalUltragraph.ShiftPoint :=
  renewalUltragraph.puncturedCylinder
    (.finPos β hβ.1 hβ.2.1 Set.univ renewalUltragraph_isMinInfEmitter_univ
      (by rw [Ultragraph.pathRange_def, hβ.2.2.2.1, renewalUltragraph_range_none]))
    (by simp) (renewalEdgeFinset m)

/-- Cylinder $D_\gamma$ for $\gamma \in R_m$ ($m \ge 1$). -/
def renewalRPiece (m : ℕ) (hm : 1 ≤ m) (γ : List (Option ℕ)) (hγ : γ ∈ renewalPathR m) :
    Set renewalUltragraph.ShiftPoint :=
  have hne : γ ≠ [] := fun h ↦ by have := hγ.2.2; simp [h] at this; omega
  renewalUltragraph.cylinder
    (.pos γ hne hγ.1 (renewalUltragraph.range (γ.getLast hne)) (.range _)
      (by rw [Ultragraph.pathRange_def]))

theorem mem_renewalZeroPiece_iff {m : ℕ} {x : renewalUltragraph.ShiftPoint} :
    x ∈ renewalZeroPiece m ↔ x = renewalZeroPoint ∨ ∃ i ≥ m, x.edgeAt? 0 = some (some i) := by
  simp only [renewalZeroPiece, renewalZeroPoint, Ultragraph.mem_puncturedCylinder_finZero,
    Ultragraph.mem_emitted, Set.mem_sdiff, mem_univ, true_and, Finset.mem_coe]
  refine or_congr_right ⟨?_, fun ⟨i, hi, hedge⟩ ↦
    ⟨some i, by rw [some_mem_renewalEdgeFinset_iff]; omega, hedge⟩⟩
  rintro ⟨none | i, ha, hedge⟩
  · exact absurd (none_mem_renewalEdgeFinset m) ha
  · rw [some_mem_renewalEdgeFinset_iff, not_lt] at ha; exact ⟨i, ha, hedge⟩

theorem mem_renewalQPiece_iff {m : ℕ} {β : List (Option ℕ)} {hβ : β ∈ renewalPathQ m}
    {x : renewalUltragraph.ShiftPoint} :
    x ∈ renewalQPiece m β hβ ↔
      x = .finPos β hβ.1 hβ.2.1 Set.univ renewalUltragraph_isMinInfEmitter_univ
        (by rw [Ultragraph.pathRange_def, hβ.2.2.2.1, renewalUltragraph_range_none]) ∨
      (x.prefixList β.length = β ∧ ∃ i ≥ m, x.edgeAt? β.length = some (some i)) := by
  rw [renewalQPiece, Ultragraph.mem_puncturedCylinder_iff]
  simp only [Ultragraph.ShiftPoint.toUltrapath_finPos, Ultragraph.Ultrapath.length_pos,
    Ultragraph.Ultrapath.edges_pos, Ultragraph.Ultrapath.range_pos, Set.mem_sdiff,
    Ultragraph.mem_emitted, mem_univ, true_and, Finset.mem_coe]
  refine or_congr_right (and_congr_right fun _ ↦ ⟨?_, fun ⟨i, hi, hedge⟩ ↦
    ⟨some i, by rw [some_mem_renewalEdgeFinset_iff]; omega, hedge⟩⟩)
  rintro ⟨none | i, ha, hedge⟩
  · exact absurd (none_mem_renewalEdgeFinset m) ha
  · rw [some_mem_renewalEdgeFinset_iff, not_lt] at ha; exact ⟨i, ha, hedge⟩

theorem mem_renewalRPiece_iff {m : ℕ} {hm : 1 ≤ m} {γ : List (Option ℕ)}
    {hγ : γ ∈ renewalPathR m} {x : renewalUltragraph.ShiftPoint} :
    x ∈ renewalRPiece m hm γ hγ ↔ x.prefixList m = γ := by
  have hne : γ ≠ [] := fun h ↦ by have := hγ.2.2; simp [h] at this; omega
  have hlen : γ.length = m := hγ.2.2
  let pR : renewalUltragraph.Ultrapath := .pos γ hne hγ.1 (renewalUltragraph.range (γ.getLast hne))
    (.range _) (by rw [Ultragraph.pathRange_def])
  change x ∈ renewalUltragraph.cylinder pR ↔ x.prefixList m = γ
  refine ⟨fun hx ↦ ?_, fun hpre ↦ ?_⟩
  · have hpre := (renewalUltragraph.mem_cylinder_length_le hx).2
    simpa only [pR, Ultragraph.Ultrapath.length_pos, Ultragraph.Ultrapath.edges_pos, hlen]
      using hpre
  · rw [renewalUltragraph.mem_cylinder_iff]
    simp only [pR, Ultragraph.Ultrapath.length_pos, Ultragraph.Ultrapath.edges_pos,
      Ultragraph.Ultrapath.range_pos, hlen]
    have hlen_pre : (x.prefixList m).length = m := hpre ▸ hlen
    by_cases hlt : (m : ℕ∞) < x.length
    · obtain ⟨e, he⟩ := Ultragraph.ShiftPoint.exists_edgeAt?_of_lt_length hlt
      refine Or.inr ⟨hpre, e, ?_, he⟩
      have hlast : x.edgeAt? (m - 1) = some (γ.getLast hne) := by
        rw [List.getLast_eq_getElem]
        have hg := x.prefixList_getElem? (i := m - 1) (n := m) (by omega)
        rw [hpre, List.getElem?_eq_getElem (by omega)] at hg
        exact hg.symm.trans (congrArg some (by congr 1; omega))
      exact renewal_source_mem_range_of_edgeAt? hlast
        (show x.edgeAt? (m - 1 + 1) = some e by rwa [Nat.sub_add_cancel hm])
    · cases x with
      | inf _ => exact absurd (ENat.natCast_lt_top m) hlt
      | finZero _ _ => simp at hlen_pre; omega
      | finPos α _ _ _ _ hsubα =>
        have hαle : α.length ≤ m := ENat.natCast_le_natCast.mp (le_of_not_gt hlt)
        have hαγ : α = γ := by simpa [List.take_of_length_le hαle] using hpre
        exact Or.inl ⟨by simp, hαγ, by simpa [Ultragraph.pathRange_def, hαγ] using hsubα⟩

/-- The finite clopen partition cover of the Renewal shift space parameterized by `m ≥ 1`. -/
def renewalCover (m : ℕ) (hm : 1 ≤ m) : Set (Set renewalUltragraph.ShiftPoint) :=
  {renewalZeroPiece m} ∪
    {U | ∃ (β : List (Option ℕ)) (hβ : β ∈ renewalPathQ m), U = renewalQPiece m β hβ} ∪
    {U | ∃ (γ : List (Option ℕ)) (hγ : γ ∈ renewalPathR m), U = renewalRPiece m hm γ hγ}

/-- Every element of `renewalCover m hm` is open. -/
theorem renewalCover_isOpen {m : ℕ} (hm : 1 ≤ m) {A : Set renewalUltragraph.ShiftPoint}
    (hA : A ∈ renewalCover m hm) : IsOpen A := by
  rcases hA with (rfl | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
  · exact renewalUltragraph.isOpen_puncturedCylinder _ _ _
  · exact renewalUltragraph.isOpen_puncturedCylinder _ _ _
  · rw [renewalRPiece]; exact renewalUltragraph.isOpen_cylinder _

/-- Every element of `renewalCover m hm` is nonempty. -/
theorem renewalCover_nonempty_mem {m : ℕ} (hm : 1 ≤ m) {A : Set renewalUltragraph.ShiftPoint}
    (hA : A ∈ renewalCover m hm) : A.Nonempty := by
  rcases hA with (rfl | ⟨_, _, rfl⟩) | ⟨γ, hγ, rfl⟩
  · exact ⟨renewalZeroPoint, mem_renewalZeroPiece_iff.mpr (Or.inl rfl)⟩
  · exact ⟨_, mem_renewalQPiece_iff.mpr (Or.inl rfl)⟩
  · have hne : γ ≠ [] := fun h ↦ by have := hγ.2.2; simp [h] at this; omega
    refine ⟨.inf (renewalInfPathWithPrefix γ hne hγ.1), mem_renewalRPiece_iff.mpr ?_⟩
    simpa [hγ.2.2] using renewalInfPathWithPrefix_prefixList γ hne hγ.1

/-- `renewalCover m hm` is an open cover of the whole Renewal shift space. -/
theorem renewalCover_isOpenCover {m : ℕ} (hm : 1 ≤ m) :
    IsOpenCover Set.univ (renewalCover m hm) := by
  refine ⟨fun _ hA ↦ renewalCover_isOpen hm hA, fun x _ ↦ ?_⟩
  by_cases hbad : ∃ k < m, ∀ a ∈ renewalEdgeFinset m, x.edgeAt? k ≠ some a
  · classical
    set k : ℕ := Nat.find hbad
    have hk_lt : k < m := (Nat.find_spec hbad).1
    have hk_bad : ∀ a ∈ renewalEdgeFinset m, x.edgeAt? k ≠ some a := (Nat.find_spec hbad).2
    have hlt_good : ∀ j < k, ∃ a ∈ renewalEdgeFinset m, x.edgeAt? j = some a := fun j hj ↦ by
      by_contra hno; push Not at hno; exact Nat.find_min hbad hj ⟨lt_trans hj hk_lt, hno⟩
    have hk_le : (k : ℕ∞) ≤ x.length := by
      rcases k.eq_zero_or_pos with h0 | hkpos
      · simp [h0]
      · obtain ⟨a, _, ha⟩ := hlt_good (k - 1) (by omega)
        have hlt := Ultragraph.ShiftPoint.edgeAt?_eq_some_lt_length ha
        cases hxl : x.length with
        | top => exact le_top
        | coe n =>
          rw [hxl, ENat.natCast_lt_natCast] at hlt
          exact ENat.natCast_le_natCast.mpr (by omega)
    have hpre_len : (x.prefixList k).length = k := Ultragraph.ShiftPoint.prefixList_length hk_le
    have hpre_edges : ∀ a ∈ x.prefixList k, a ∈ renewalEdgeFinset m := fun a ha ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      have hjk : j < k := hpre_len ▸ hj
      obtain ⟨b, hbF, hbj⟩ := hlt_good j hjk
      have hg := x.prefixList_getElem? hjk
      rw [List.getElem?_eq_getElem hj, hbj, Option.some.injEq] at hg; exact hg ▸ hbF
    rcases k.eq_zero_or_pos with hk0 | hkpos
    · refine mem_sUnion.mpr ⟨renewalZeroPiece m, Or.inl (Or.inl rfl),
        mem_renewalZeroPiece_iff.mpr ?_⟩
      rw [hk0] at hk_bad
      cases hedge : x.edgeAt? 0 with
      | none => exact Or.inl (renewal_edgeAt?_zero_eq_none_iff.mp hedge)
      | some a => cases a with
        | none => exact absurd hedge (hk_bad none (none_mem_renewalEdgeFinset m))
        | some i =>
          exact Or.inr ⟨i, not_lt.mp fun hlt ↦
            hk_bad (some i) (some_mem_renewalEdgeFinset_iff.mpr hlt) hedge, rfl⟩
    · let β : List (Option ℕ) := x.prefixList k
      have hne : β ≠ [] := fun h ↦ by
        rw [show x.prefixList k = [] from h] at hpre_len; simp at hpre_len; omega
      have hlast_edge : x.edgeAt? (k - 1) = some (β.getLast hne) := by
        rw [List.getLast_eq_getElem]
        have hg := x.prefixList_getElem? (i := k - 1) (n := k) (by omega)
        rw [List.getElem?_eq_getElem (by rw [hpre_len]; omega)] at hg
        exact hg.symm.trans (congrArg some (by simp [β, hpre_len]))
      have hpath : renewalUltragraph.IsPath β := Ultragraph.ShiftPoint.prefixList_isPath x k
      cases hxk : x.edgeAt? k with
      | none =>
        have hlast : β.getLast hne = none := by
          cases x with
          | inf _ => simp at hxk
          | finZero _ _ => simp at hpre_len; omega
          | finPos α hneα _ A hA hsubα =>
            have hαle : α.length ≤ k := by simpa [Ultragraph.ShiftPoint.edgeAt?_finPos] using hxk
            have hβα : β = α := by
              simp [β, le_antisymm hαle (ENat.natCast_le_natCast.mp hk_le)]
            have hlast_α := renewal_finPos_getLast_eq_none hA hsubα
            rw [List.getLast_eq_getElem] at hlast_α ⊢; simpa [hβα] using hlast_α
        have hβQ : β ∈ renewalPathQ m := ⟨hne, hpath, hpre_edges, hlast, hpre_len.symm ▸ hk_lt⟩
        refine mem_sUnion.mpr ⟨renewalQPiece m β hβQ, Or.inl (Or.inr ⟨β, hβQ, rfl⟩),
          mem_renewalQPiece_iff.mpr (Or.inl ?_)⟩
        cases x with
        | inf _ => simp at hxk
        | finZero _ _ => simp at hpre_len; omega
        | finPos α _ _ A hA _ =>
          have hαle : α.length ≤ k := by simpa [Ultragraph.ShiftPoint.edgeAt?_finPos] using hxk
          simp only [Ultragraph.ShiftPoint.finPos.injEq]
          exact ⟨by simp [β, le_antisymm hαle (ENat.natCast_le_natCast.mp hk_le)],
            renewalUltragraph_isMinInfEmitter_iff.mp hA⟩
      | some a => cases a with
        | none => exact absurd hxk (hk_bad none (none_mem_renewalEdgeFinset m))
        | some i =>
          have hi : m ≤ i := not_lt.mp fun hlt ↦
            hk_bad (some i) (some_mem_renewalEdgeFinset_iff.mpr hlt) hxk
          have hsrc := renewal_source_mem_range_of_edgeAt? hlast_edge
            (show x.edgeAt? (k - 1 + 1) = some (some i) by rwa [Nat.sub_add_cancel hkpos])
          rw [renewalUltragraph_source_some, renewalUltragraph_mem_range_iff] at hsrc
          have hlast : β.getLast hne = none := hsrc.resolve_right fun hsome ↦ by
            have hmemF := hpre_edges _ (List.getLast_mem hne)
            rw [hsome, some_mem_renewalEdgeFinset_iff] at hmemF; omega
          have hβQ : β ∈ renewalPathQ m := ⟨hne, hpath, hpre_edges, hlast, hpre_len.symm ▸ hk_lt⟩
          refine mem_sUnion.mpr ⟨renewalQPiece m β hβQ, Or.inl (Or.inr ⟨β, hβQ, rfl⟩),
            mem_renewalQPiece_iff.mpr (Or.inr ⟨by rw [hpre_len], i, hi, ?_⟩)⟩
          rwa [hpre_len]
  · push Not at hbad
    have hm_le : (m : ℕ∞) ≤ x.length := by
      obtain ⟨a, _, ha⟩ := hbad (m - 1) (by omega)
      have hlt := Ultragraph.ShiftPoint.edgeAt?_eq_some_lt_length ha
      cases hxl : x.length with
      | top => exact le_top
      | coe n =>
        rw [hxl, ENat.natCast_lt_natCast] at hlt
        exact ENat.natCast_le_natCast.mpr (by omega)
    let γ : List (Option ℕ) := x.prefixList m
    have hγ_len : γ.length = m := Ultragraph.ShiftPoint.prefixList_length hm_le
    have hγ_edges : ∀ a ∈ γ, a ∈ renewalEdgeFinset m := fun a ha ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      have hjm : j < m := hγ_len ▸ hj
      obtain ⟨b, hbF, hbj⟩ := hbad j hjm
      have hg := x.prefixList_getElem? hjm
      rw [List.getElem?_eq_getElem hj, hbj, Option.some.injEq] at hg; exact hg ▸ hbF
    have hγR : γ ∈ renewalPathR m :=
      ⟨Ultragraph.ShiftPoint.prefixList_isPath x m, hγ_edges, hγ_len⟩
    exact mem_sUnion.mpr ⟨renewalRPiece m hm γ hγR, Or.inr ⟨γ, hγR, rfl⟩,
      mem_renewalRPiece_iff.mpr rfl⟩

private lemma renewalQPiece_edgeAt? {m : ℕ} {β : List (Option ℕ)} {hβ : β ∈ renewalPathQ m}
    {x : renewalUltragraph.ShiftPoint} (hx : x ∈ renewalQPiece m β hβ) :
    (∀ j (hj : j < β.length), x.edgeAt? j = some β[j]) ∧
      (∀ a ∈ renewalEdgeFinset m, x.edgeAt? β.length ≠ some a) := by
  rcases mem_renewalQPiece_iff.mp hx with rfl | ⟨hpre, i, hi, hedge⟩
  · exact ⟨fun j hj ↦ by simp [List.getElem?_eq_getElem hj], fun _ _ h ↦ by simp at h⟩
  · refine ⟨fun j hj ↦ ?_, fun a ha h ↦ ?_⟩
    · rw [← x.prefixList_getElem? hj, hpre, List.getElem?_eq_getElem hj]
    · rw [Option.some.inj (h.symm.trans hedge), some_mem_renewalEdgeFinset_iff] at ha; omega

private lemma renewalRPiece_edgeAt? {m : ℕ} {hm : 1 ≤ m} {γ : List (Option ℕ)}
    {hγ : γ ∈ renewalPathR m} {x : renewalUltragraph.ShiftPoint}
    (hx : x ∈ renewalRPiece m hm γ hγ) {j : ℕ} (hj : j < m) :
    x.edgeAt? j = some (γ[j]'(hγ.2.2.symm ▸ hj)) := by
  rw [← x.prefixList_getElem? hj, mem_renewalRPiece_iff.mp hx,
    List.getElem?_eq_getElem (hγ.2.2.symm ▸ hj)]

/-- The members of `renewalCover m hm` are pairwise disjoint. -/
theorem renewalCover_pairwiseDisjoint {m : ℕ} (hm : 1 ≤ m) :
    (renewalCover m hm).PairwiseDisjoint id := by
  intro A hA B hB hne; rw [Function.onFun, Set.disjoint_left]; intro x hxA hxB
  have hzero_bad : ∀ y ∈ renewalZeroPiece m, ∀ a ∈ renewalEdgeFinset m, y.edgeAt? 0 ≠ some a := by
    intro y hy a ha heq
    rcases mem_renewalZeroPiece_iff.mp hy with rfl | ⟨i, hi, hedge⟩
    · simp [renewalZeroPoint] at heq
    · rw [Option.some.inj (heq.symm.trans hedge), some_mem_renewalEdgeFinset_iff] at ha; omega
  have hdisj_ZQ : ∀ (β : List (Option ℕ)) (hβ : β ∈ renewalPathQ m),
      x ∈ renewalZeroPiece m → x ∈ renewalQPiece m β hβ → False := fun β hβ hZ hQ ↦
    let hpos := List.length_pos_of_ne_nil hβ.1
    hzero_bad x hZ β[0] (hβ.2.2.1 _ (List.getElem_mem hpos)) ((renewalQPiece_edgeAt? hQ).1 0 hpos)
  have hdisj_ZR : ∀ (γ : List (Option ℕ)) (hγ : γ ∈ renewalPathR m),
      x ∈ renewalZeroPiece m → x ∈ renewalRPiece m hm γ hγ → False := fun γ hγ hZ hR ↦
    hzero_bad x hZ (γ[0]'(hγ.2.2.symm ▸ hm)) (hγ.2.1 _ (List.getElem_mem _))
      (renewalRPiece_edgeAt? hR hm)
  have hdisj_QR : ∀ (β : List (Option ℕ)) (hβ : β ∈ renewalPathQ m)
      (γ : List (Option ℕ)) (hγ : γ ∈ renewalPathR m),
      x ∈ renewalQPiece m β hβ → x ∈ renewalRPiece m hm γ hγ → False := fun β hβ γ hγ hQ hR ↦
    (renewalQPiece_edgeAt? hQ).2 (γ[β.length]'(hγ.2.2.symm ▸ hβ.2.2.2.2))
      (hγ.2.1 _ (List.getElem_mem _)) (renewalRPiece_edgeAt? hR hβ.2.2.2.2)
  rcases hA with (rfl | ⟨β₁, hβ₁, rfl⟩) | ⟨γ₁, hγ₁, rfl⟩ <;>
    rcases hB with (rfl | ⟨β₂, hβ₂, rfl⟩) | ⟨γ₂, hγ₂, rfl⟩
  · exact hne rfl
  · exact hdisj_ZQ β₂ hβ₂ hxA hxB
  · exact hdisj_ZR γ₂ hγ₂ hxA hxB
  · exact hdisj_ZQ β₁ hβ₁ hxB hxA
  · have hlen_eq : β₁.length = β₂.length := by
      rcases lt_trichotomy β₁.length β₂.length with hlt | heq | hgt
      · exact absurd ((renewalQPiece_edgeAt? hxB).1 β₁.length hlt)
          ((renewalQPiece_edgeAt? hxA).2 _ (hβ₂.2.2.1 _ (List.getElem_mem hlt)))
      · exact heq
      · exact absurd ((renewalQPiece_edgeAt? hxA).1 β₂.length hgt)
          ((renewalQPiece_edgeAt? hxB).2 _ (hβ₁.2.2.1 _ (List.getElem_mem hgt)))
    have hβeq : β₁ = β₂ := List.ext_getElem hlen_eq fun j hj₁ hj₂ ↦ Option.some.inj
      (((renewalQPiece_edgeAt? hxA).1 j hj₁).symm.trans ((renewalQPiece_edgeAt? hxB).1 j hj₂))
    subst hβeq; exact hne rfl
  · exact hdisj_QR β₁ hβ₁ γ₂ hγ₂ hxA hxB
  · exact hdisj_ZR γ₁ hγ₁ hxB hxA
  · exact hdisj_QR β₂ hβ₂ γ₁ hγ₁ hxB hxA
  · have hγeq := (mem_renewalRPiece_iff.mp hxA).symm.trans (mem_renewalRPiece_iff.mp hxB)
    subst hγeq; exact hne rfl

/-- `renewalCover m hm` is a finite collection of sets. -/
theorem renewalCover_finite {m : ℕ} (hm : 1 ≤ m) : (renewalCover m hm).Finite := by
  have hlen_fin : ∀ k : ℕ,
      {l : List (Option ℕ) | l.length = k ∧ ∀ a ∈ l, a ∈ renewalEdgeFinset m}.Finite := fun k ↦
    Set.finite_coe_iff.mp <| Finite.of_injective (fun l : {l : List (Option ℕ) //
        l.length = k ∧ ∀ a ∈ l, a ∈ renewalEdgeFinset m} ↦
        fun i : Fin k ↦ (⟨l.1[i.1]'(l.2.1.symm ▸ i.2), l.2.2 _ (List.getElem_mem _)⟩ :
          {a // a ∈ renewalEdgeFinset m})) fun ⟨l₁, hl₁, _⟩ ⟨l₂, hl₂, _⟩ h ↦
      Subtype.ext (List.ext_getElem (hl₁.trans hl₂.symm) fun j hj₁ _ ↦
        congrArg Subtype.val (congrFun h ⟨j, hl₁ ▸ hj₁⟩))
  have hR_fin : (renewalPathR m).Finite := (hlen_fin m).subset fun _ hγ ↦ ⟨hγ.2.2, hγ.2.1⟩
  have hQ_fin : (renewalPathQ m).Finite :=
    ((Set.finite_lt_nat m).biUnion fun k _ ↦ hlen_fin k).subset fun _ hβ ↦
      mem_biUnion hβ.2.2.2.2 ⟨rfl, hβ.2.2.1⟩
  refine ((Set.finite_singleton _).union ?_).union ?_
  · have : Finite {β // β ∈ renewalPathQ m} := hQ_fin.to_subtype
    exact (Set.finite_range fun β : {β // β ∈ renewalPathQ m} ↦ renewalQPiece m β.1 β.2).subset
      (by rintro _ ⟨β, hβ, rfl⟩; exact ⟨⟨β, hβ⟩, rfl⟩)
  · have : Finite {γ // γ ∈ renewalPathR m} := hR_fin.to_subtype
    exact (Set.finite_range fun γ : {γ // γ ∈ renewalPathR m} ↦ renewalRPiece m hm γ.1 γ.2).subset
      (by rintro _ ⟨γ, hγ, rfl⟩; exact ⟨⟨γ, hγ⟩, rfl⟩)

/-- The cardinality of `renewalCover m hm` as a finite set. -/
noncomputable def renewalCoverCard (m : ℕ) (hm : 1 ≤ m) : ℕ :=
  (renewalCover_finite hm).toFinset.card

theorem renewalCoverCard_pos {m : ℕ} (hm : 1 ≤ m) : 0 < renewalCoverCard m hm :=
  Finset.card_pos.mpr ⟨renewalZeroPiece m,
    (renewalCover_finite hm).mem_toFinset.mpr (Or.inl (Or.inl rfl))⟩

end RenewalCover

/-! ### 3. Dynamical Partition Splitting and Exact Subcover Cardinality -/

section DynamicalCount

private def prepSet (a : Option ℕ) (P : Set renewalUltragraph.ShiftPoint) :
    Set renewalUltragraph.ShiftPoint :=
  {x | x.edgeAt? 0 = some a ∧ renewalUltragraph.shiftFun x ∈ P}

private lemma mem_iterPreimage_one_iff {P : Set renewalUltragraph.ShiftPoint}
    {x : renewalUltragraph.ShiftPoint} :
    x ∈ renewalShiftMap.iterPreimage 1 P ↔ ∃ a : Option ℕ, x ∈ prepSet a P := by
  rw [DeaconuRenaultMap.iterPreimage_one, renewalShiftMap, Ultragraph.shiftMap_dom,
    Ultragraph.shiftMap_toFun, mem_inter_iff, mem_preimage, Ultragraph.shiftDom_eq_iUnion_ofEdge,
    mem_iUnion]
  simp only [Ultragraph.mem_cylinder_ofEdge_iff, prepSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨a, ha⟩, hP⟩ ↦ ⟨a, ha, hP⟩, fun ⟨a, ha, hP⟩ ↦ ⟨⟨a, ha⟩, hP⟩⟩

private lemma consShift_mem_prepSet {a : Option ℕ} {P : Set renewalUltragraph.ShiftPoint}
    {y : renewalUltragraph.ShiftPoint} (hyP : y ∈ P)
    (hyR : y ∈ renewalUltragraph.cylinder (.zero (renewalUltragraph.range a) (.range a))) :
    renewalUltragraph.consShift a y ∈ prepSet a P := by
  refine ⟨?_, ?_⟩
  · cases y with
    | inf _ => rw [renewalUltragraph.consShift_inf hyR]; rfl
    | finZero _ _ => rw [renewalUltragraph.consShift_finZero hyR]; rfl
    | finPos _ _ _ _ _ _ => rw [renewalUltragraph.consShift_finPos hyR]; rfl
  · cases y with
    | inf γ =>
      rw [renewalUltragraph.consShift_inf hyR, Ultragraph.shiftFun_inf]
      simpa [show renewalUltragraph.infPathShift (renewalUltragraph.infPathCons a γ hyR) = γ from
        Subtype.ext (funext fun _ ↦ rfl)] using hyP
    | finZero _ _ =>
      rw [renewalUltragraph.consShift_finZero hyR, Ultragraph.shiftFun_finPos_singleton]; exact hyP
    | finPos α hne _ _ _ _ =>
      cases α with | nil => exact absurd rfl hne | cons _ _ =>
        rw [renewalUltragraph.consShift_finPos hyR]; exact hyP

private lemma shiftFun_mem_range_of_edgeAt?_zero {a : Option ℕ} {x : renewalUltragraph.ShiftPoint}
    (hx : x.edgeAt? 0 = some a) :
    renewalUltragraph.shiftFun x ∈
      renewalUltragraph.cylinder (.zero (renewalUltragraph.range a) (.range a)) := by
  cases x with
  | inf γ => simp only [Ultragraph.ShiftPoint.edgeAt?_inf, Option.some.injEq] at hx
             simpa [hx] using γ.2 0
  | finZero _ _ => simp at hx
  | finPos α hne hpath A _ hsub =>
    cases α with
    | nil => exact absurd rfl hne
    | cons e t =>
      simp only [Ultragraph.ShiftPoint.edgeAt?_finPos, List.getElem?_cons_zero,
        Option.some.injEq] at hx
      subst hx
      cases t with
      | nil => simpa using hsub
      | cons _ _ => simpa [Ultragraph.pathSource_def] using hpath 0 (by simp)

private lemma prefixList_succ_of_shiftFun {x : renewalUltragraph.ShiftPoint} {a : Option ℕ}
    {n : ℕ} {l : List (Option ℕ)} (ha : x.edgeAt? 0 = some a)
    (hlen_sh : (n : ℕ∞) ≤ (renewalUltragraph.shiftFun x).length)
    (hsh : (renewalUltragraph.shiftFun x).prefixList n = l) :
    x.prefixList (n + 1) = a :: l := by
  have hlen_x : ((n + 1 : ℕ) : ℕ∞) ≤ x.length := by
    rw [Ultragraph.length_shiftFun] at hlen_sh
    cases hxl : x.length with
    | top => exact le_top
    | coe k =>
      have h0 := Ultragraph.ShiftPoint.edgeAt?_eq_some_lt_length ha
      rw [hxl, ENat.natCast_lt_natCast] at h0
      rw [hxl] at hlen_sh
      have hnk : n ≤ k - 1 := by exact_mod_cast hlen_sh
      exact ENat.natCast_le_natCast.mpr (by omega)
  have hpre_len := Ultragraph.ShiftPoint.prefixList_length hlen_x
  have hl_len : l.length = n := hsh ▸ Ultragraph.ShiftPoint.prefixList_length hlen_sh
  refine List.ext_getElem (by simp [hpre_len, hl_len]) fun j hj₁ hj₂ ↦ ?_
  cases j with
  | zero =>
    have hg := x.prefixList_getElem? (i := 0) (n := n + 1) (Nat.zero_lt_succ n)
    rw [List.getElem?_eq_getElem hj₁, ha] at hg; exact Option.some.inj hg
  | succ j' =>
    have hj'n : j' < n := by rw [List.length_cons, hl_len] at hj₂; omega
    have hg := x.prefixList_getElem? (i := j' + 1) (n := n + 1) (Nat.succ_lt_succ hj'n)
    have hgs := (renewalUltragraph.shiftFun x).prefixList_getElem? (i := j') (n := n) hj'n
    rw [List.getElem?_eq_getElem hj₁] at hg
    rw [hsh, List.getElem?_eq_getElem (hl_len.symm ▸ hj'n), Ultragraph.edgeAt?_shiftFun] at hgs
    exact Option.some.inj (hg.trans hgs.symm)

private lemma shiftFun_edgeAt?_zero_of_some {x : renewalUltragraph.ShiftPoint} {j : ℕ}
    (hj : 1 ≤ j) (ha : x.edgeAt? 0 = some (some j)) :
    (renewalUltragraph.shiftFun x).edgeAt? 0 = some (some (j - 1)) := by
  have hrange := shiftFun_mem_range_of_edgeAt?_zero ha
  cases hy : renewalUltragraph.shiftFun x with
  | inf γ =>
    rw [hy] at hrange
    have hEq := renewalUltragraph_source_injective
      ((show renewalUltragraph.source (γ.1 0) = j from hrange).trans
        (renewalUltragraph_source_outEdge j).symm)
    cases j with | zero => omega | succ j' => simpa [renewalOutEdge] using hEq
  | finZero A hA =>
    rw [hy] at hrange
    have hsub : A ⊆ {j} := hrange
    rw [renewalUltragraph_isMinInfEmitter_iff.mp hA] at hsub
    exact absurd (hsub (mem_univ (j + 1))) (by simp)
  | finPos α hne _ _ _ _ =>
    rw [hy] at hrange
    cases α with
    | nil => exact absurd rfl hne
    | cons e _ =>
      have hEq := renewalUltragraph_source_injective
        ((show renewalUltragraph.source e = j from hrange).trans
          (renewalUltragraph_source_outEdge j).symm)
      cases j with | zero => omega | succ j' => simpa [renewalOutEdge] using hEq

private lemma source_mem_range_of_shiftFun_edgeAt?_zero {x : renewalUltragraph.ShiftPoint}
    {a b : Option ℕ} (ha : x.edgeAt? 0 = some a)
    (hb : (renewalUltragraph.shiftFun x).edgeAt? 0 = some b) :
    renewalUltragraph.source b ∈ renewalUltragraph.range a :=
  renewal_source_mem_range_of_edgeAt? ha (by rwa [← Ultragraph.edgeAt?_shiftFun])

private inductive RenewalAtom (m : ℕ) (hm : 1 ≤ m) :
    Set renewalUltragraph.ShiftPoint → Prop where
  | zeroRoot : RenewalAtom m hm (renewalZeroPiece m)
  | tail (k : ℕ) (hk : m ≤ k) : RenewalAtom m hm {x | ∃ i ≥ k, x.edgeAt? 0 = some (some i)}
  | fixedHead (P : Set renewalUltragraph.ShiftPoint) (v : ℕ) :
      P.Nonempty → (∀ x ∈ P, x.edgeAt? 0 = some (renewalOutEdge v)) →
      (∃ A ∈ renewalCover m hm, prepSet none P ⊆ A) →
      (∃ B ∈ renewalCover m hm, prepSet (some v) P ⊆ B) → RenewalAtom m hm P

private lemma prepSet_subset_mem_renewalCover {m : ℕ} (hm : 1 ≤ m) (a : Option ℕ)
    {A : Set renewalUltragraph.ShiftPoint} (hA : A ∈ renewalCover m hm) :
    ∃ B ∈ renewalCover m hm, prepSet a A ⊆ B := by
  by_cases haF : a ∈ renewalEdgeFinset m
  · rcases hA with (rfl | ⟨β, hβ, rfl⟩) | ⟨γ, hγ, rfl⟩
    · cases a with
      | none =>
        by_cases hm1 : m = 1
        · subst hm1
          have hγ : [none] ∈ renewalPathR 1 :=
            ⟨renewalUltragraph.isPath_singleton none, by simp, rfl⟩
          exact ⟨renewalRPiece 1 le_rfl [none] hγ, Or.inr ⟨[none], hγ, rfl⟩, fun x hx ↦
            mem_renewalRPiece_iff.mpr (prefixList_succ_of_shiftFun hx.1 zero_le
              (Ultragraph.ShiftPoint.prefixList_zero _))⟩
        · have hβ : [none] ∈ renewalPathQ m :=
            ⟨List.cons_ne_nil _ _, renewalUltragraph.isPath_singleton none,
              by simp, rfl, by simp; omega⟩
          refine ⟨renewalQPiece m [none] hβ, Or.inl (Or.inr ⟨[none], hβ, rfl⟩), fun x hx ↦ ?_⟩
          rw [mem_renewalQPiece_iff]
          rcases mem_renewalZeroPiece_iff.mp hx.2 with hzero | ⟨i, hi, hedge⟩
          · left
            cases x with
            | inf _ => simp [renewalZeroPoint] at hzero
            | finZero _ _ => have := hx.1; simp at this
            | finPos α hne _ B hB _ =>
              cases α with
              | nil => exact absurd rfl hne
              | cons e t =>
                rcases Option.some.inj (by simpa using hx.1) with rfl
                cases t with
                | nil => rcases renewalUltragraph_isMinInfEmitter_iff.mp hB with rfl; rfl
                | cons _ _ => simp [renewalZeroPoint] at hzero
          · exact Or.inr ⟨prefixList_succ_of_shiftFun hx.1 zero_le
              (Ultragraph.ShiftPoint.prefixList_zero _), i, hi,
              by simpa [Ultragraph.edgeAt?_shiftFun] using hedge⟩
      | some j =>
        refine ⟨renewalZeroPiece m, Or.inl (Or.inl rfl), fun x hx ↦ False.elim ?_⟩
        have hj : j < m := some_mem_renewalEdgeFinset_iff.mp haF
        rcases mem_renewalZeroPiece_iff.mp hx.2 with hzero | ⟨i, hi, hedge⟩
        · have hrange := shiftFun_mem_range_of_edgeAt?_zero hx.1
          rw [hzero] at hrange; exact absurd (hrange (mem_univ (j + 1))) (by simp)
        · have hsrc := source_mem_range_of_shiftFun_edgeAt?_zero hx.1 hedge
          simp only [renewalUltragraph_source_some, renewalUltragraph_range_some,
            mem_singleton_iff] at hsrc; omega
    · by_cases hcompat : renewalUltragraph.source (β.head hβ.1) ∈ renewalUltragraph.range a
      · have hpath' : renewalUltragraph.IsPath (a :: β) :=
          renewalUltragraph.isPath_cons.mpr ⟨hβ.2.1, fun _ ↦ hcompat⟩
        have hedges' : ∀ e ∈ a :: β, e ∈ renewalEdgeFinset m := fun e he ↦
          (List.mem_cons.mp he).elim (· ▸ haF) (hβ.2.2.1 e)
        have hlast' : (a :: β).getLast (List.cons_ne_nil _ _) = none := by
          rw [List.getLast_cons hβ.1]; exact hβ.2.2.2.1
        by_cases hlt : (a :: β).length < m
        · have hQ' : a :: β ∈ renewalPathQ m := ⟨List.cons_ne_nil _ _, hpath', hedges', hlast', hlt⟩
          refine ⟨renewalQPiece m (a :: β) hQ', Or.inl (Or.inr ⟨a :: β, hQ', rfl⟩), fun x hx ↦ ?_⟩
          rw [mem_renewalQPiece_iff]
          rcases mem_renewalQPiece_iff.mp hx.2 with hfin | ⟨hpre, i, hi, hedge⟩
          · left
            cases x with
            | inf _ => simp at hfin
            | finZero _ _ => have := hx.1; simp at this
            | finPos α hneα _ _ _ _ =>
              cases α with
              | nil => exact absurd rfl hneα
              | cons e t =>
                rcases Option.some.inj (by simpa using hx.1) with rfl
                cases t with
                | nil => simp at hfin
                | cons _ _ =>
                  simp only [Ultragraph.shiftFun_finPos_cons_cons,
                    Ultragraph.ShiftPoint.finPos.injEq] at hfin
                  rcases hfin with ⟨rfl, rfl⟩; rfl
          · exact Or.inr ⟨prefixList_succ_of_shiftFun hx.1
              (le_of_lt (Ultragraph.ShiftPoint.edgeAt?_eq_some_lt_length hedge)) hpre, i, hi,
              by simpa [List.length_cons, Ultragraph.edgeAt?_shiftFun] using hedge⟩
        · have heq_m : (a :: β).length = m := by have := hβ.2.2.2.2; simp at hlt ⊢; omega
          have hR' : a :: β ∈ renewalPathR m := ⟨hpath', hedges', heq_m⟩
          refine ⟨renewalRPiece m hm (a :: β) hR', Or.inr ⟨a :: β, hR', rfl⟩, fun x hx ↦ ?_⟩
          rw [mem_renewalRPiece_iff, ← heq_m]
          rcases mem_renewalQPiece_iff.mp hx.2 with hfin | ⟨hpre, _, _, hedge⟩
          · exact prefixList_succ_of_shiftFun hx.1 (by rw [hfin]; simp) (by rw [hfin]; simp)
          · exact prefixList_succ_of_shiftFun hx.1
              (le_of_lt (Ultragraph.ShiftPoint.edgeAt?_eq_some_lt_length hedge)) hpre
      · refine ⟨renewalZeroPiece m, Or.inl (Or.inl rfl), fun x hx ↦ False.elim ?_⟩
        have h0 := (renewalQPiece_edgeAt? hx.2).1 0 (List.length_pos_of_ne_nil hβ.1)
        rw [← List.head_eq_getElem_zero hβ.1] at h0
        exact hcompat (source_mem_range_of_shiftFun_edgeAt?_zero hx.1 h0)
    · have hneγ : γ ≠ [] := fun h ↦ by have := hγ.2.2; simp [h] at this; omega
      by_cases hcompat : renewalUltragraph.source (γ.head hneγ) ∈ renewalUltragraph.range a
      · let γ' : List (Option ℕ) := (a :: γ).take m
        have hR' : γ' ∈ renewalPathR m :=
          ⟨(renewalUltragraph.isPath_cons.mpr ⟨hγ.1, fun _ ↦ hcompat⟩).take m,
           fun e he ↦ (List.mem_cons.mp (List.mem_of_mem_take he)).elim (· ▸ haF) (hγ.2.1 e),
           by simp [γ', hγ.2.2]⟩
        refine ⟨renewalRPiece m hm γ' hR', Or.inr ⟨γ', hR', rfl⟩, fun x hx ↦ ?_⟩
        rw [mem_renewalRPiece_iff]
        have hlt := Ultragraph.ShiftPoint.edgeAt?_eq_some_lt_length
          (renewalRPiece_edgeAt? hx.2 (by omega : m - 1 < m))
        have hle_sh : (m : ℕ∞) ≤ (renewalUltragraph.shiftFun x).length := by
          cases hyl : (renewalUltragraph.shiftFun x).length with
          | top => exact le_top
          | coe k =>
            rw [hyl, ENat.natCast_lt_natCast] at hlt
            exact ENat.natCast_le_natCast.mpr (by omega)
        rw [← x.prefixList_take (Nat.le_succ m),
          prefixList_succ_of_shiftFun hx.1 hle_sh (mem_renewalRPiece_iff.mp hx.2)]
      · refine ⟨renewalZeroPiece m, Or.inl (Or.inl rfl), fun x hx ↦ False.elim ?_⟩
        have h0 := renewalRPiece_edgeAt? hx.2 hm
        rw [← List.head_eq_getElem_zero hneγ] at h0
        exact hcompat (source_mem_range_of_shiftFun_edgeAt?_zero hx.1 h0)
  · refine ⟨renewalZeroPiece m, Or.inl (Or.inl rfl), fun x hx ↦ ?_⟩
    cases a with
    | none => exact absurd (none_mem_renewalEdgeFinset m) haF
    | some i =>
      rw [some_mem_renewalEdgeFinset_iff, not_lt] at haF
      exact mem_renewalZeroPiece_iff.mpr (Or.inr ⟨i, haF, hx.1⟩)

private lemma renewalCover_mem_atom {m : ℕ} (hm : 1 ≤ m) {A : Set renewalUltragraph.ShiftPoint}
    (hA : A ∈ renewalCover m hm) : RenewalAtom m hm A := by
  rcases hA with (rfl | ⟨β, hβ, rfl⟩) | ⟨γ, hγ, rfl⟩
  · exact .zeroRoot
  · have hpos : 0 < β.length := List.length_pos_of_ne_nil hβ.1
    let v : ℕ := renewalUltragraph.source β[0]
    have hv_out : renewalOutEdge v = β[0] :=
      renewalUltragraph_source_injective (renewalUltragraph_source_outEdge v)
    exact .fixedHead (renewalQPiece m β hβ) v
      (renewalCover_nonempty_mem hm (Or.inl (Or.inr ⟨β, hβ, rfl⟩)))
      (fun _ hx ↦ hv_out.symm ▸ (renewalQPiece_edgeAt? hx).1 0 hpos)
      (prepSet_subset_mem_renewalCover hm none (Or.inl (Or.inr ⟨β, hβ, rfl⟩)))
      (prepSet_subset_mem_renewalCover hm (some v) (Or.inl (Or.inr ⟨β, hβ, rfl⟩)))
  · let v : ℕ := renewalUltragraph.source (γ[0]'(hγ.2.2.symm ▸ hm))
    have hv_out : renewalOutEdge v = γ[0]'(hγ.2.2.symm ▸ hm) :=
      renewalUltragraph_source_injective (renewalUltragraph_source_outEdge v)
    exact .fixedHead (renewalRPiece m hm γ hγ) v
      (renewalCover_nonempty_mem hm (Or.inr ⟨γ, hγ, rfl⟩))
      (fun _ hx ↦ hv_out.symm ▸ renewalRPiece_edgeAt? hx hm)
      (prepSet_subset_mem_renewalCover hm none (Or.inr ⟨γ, hγ, rfl⟩))
      (prepSet_subset_mem_renewalCover hm (some v) (Or.inr ⟨γ, hγ, rfl⟩))

private lemma ne_of_mem_renewalCover_of_edgeAt?_zero_ne {m : ℕ} (hm : 1 ≤ m)
    {A B : Set renewalUltragraph.ShiftPoint} (hA : A ∈ renewalCover m hm)
    {x y : renewalUltragraph.ShiftPoint}
    (hx : x ∈ A) (hy : y ∈ B) (hx0 : x.edgeAt? 0 = some none)
    {i : ℕ} (hy0 : y.edgeAt? 0 = some (some i)) : A ≠ B := by
  rintro rfl
  rcases hA with (rfl | ⟨β, hβ, rfl⟩) | ⟨γ, hγ, rfl⟩
  · rcases mem_renewalZeroPiece_iff.mp hx with rfl | ⟨_, _, hxj⟩
    · simp [renewalZeroPoint] at hx0
    · rw [hx0] at hxj; simp at hxj
  · have hpos : 0 < β.length := List.length_pos_of_ne_nil hβ.1
    exact absurd ((hx0.symm.trans ((renewalQPiece_edgeAt? hx).1 0 hpos)).trans
      (hy0.symm.trans ((renewalQPiece_edgeAt? hy).1 0 hpos)).symm) (by simp)
  · exact absurd ((hx0.symm.trans (renewalRPiece_edgeAt? hx hm)).trans
      (hy0.symm.trans (renewalRPiece_edgeAt? hy hm)).symm) (by simp)

private lemma mem_cylinder_zero_range_none_univ (y : renewalUltragraph.ShiftPoint) :
    y ∈ renewalUltragraph.cylinder (.zero (renewalUltragraph.range none) (.range none)) := by
  rw [renewal_cylinder_zero_univ]; trivial

private lemma renewalAtom_split {m : ℕ} (hm : 1 ≤ m) {P : Set renewalUltragraph.ShiftPoint}
    (hP : RenewalAtom m hm P) :
    ∃ (P₁ P₂ A₁ A₂ : Set renewalUltragraph.ShiftPoint),
      RenewalAtom m hm P₁ ∧ RenewalAtom m hm P₂ ∧
      A₁ ∈ renewalCover m hm ∧ A₂ ∈ renewalCover m hm ∧ A₁ ≠ A₂ ∧
      P₁ ⊆ A₁ ∧ P₂ ⊆ A₂ ∧
      renewalShiftMap.iterPreimage 1 P = P₁ ∪ P₂ := by
  cases hP with
  | zeroRoot =>
    let P₁ : Set renewalUltragraph.ShiftPoint := {x | ∃ i ≥ m + 1, x.edgeAt? 0 = some (some i)}
    let P₂ : Set renewalUltragraph.ShiftPoint := prepSet none (renewalZeroPiece m)
    obtain ⟨B, hB, hP₂B⟩ := prepSet_subset_mem_renewalCover hm none (Or.inl (Or.inl rfl))
    have hP₂_ne : P₂.Nonempty :=
      ⟨renewalUltragraph.consShift none renewalZeroPoint,
        consShift_mem_prepSet (mem_renewalZeroPiece_iff.mpr (Or.inl rfl))
          (mem_cylinder_zero_range_none_univ _)⟩
    have hP₂_atom : RenewalAtom m hm P₂ := .fixedHead P₂ 0 hP₂_ne (fun _ hx ↦ hx.1)
      (let ⟨C, hC, hBC⟩ := prepSet_subset_mem_renewalCover hm none hB
       ⟨C, hC, fun _ hx ↦ hBC ⟨hx.1, hP₂B hx.2⟩⟩)
      (let ⟨C, hC, hBC⟩ := prepSet_subset_mem_renewalCover hm (some 0) hB
       ⟨C, hC, fun _ hx ↦ hBC ⟨hx.1, hP₂B hx.2⟩⟩)
    have hP₁_sub : P₁ ⊆ renewalZeroPiece m := fun _ ⟨i, hi, hedge⟩ ↦
      mem_renewalZeroPiece_iff.mpr (Or.inr ⟨i, by omega, hedge⟩)
    have hne_AB : renewalZeroPiece m ≠ B := by
      obtain ⟨x₂, hx₂⟩ := hP₂_ne
      let x₁ : renewalUltragraph.ShiftPoint := .inf (renewalInfPathFrom (some (m + 1)))
      have hx₁0 : x₁.edgeAt? 0 = some (some (m + 1)) := by simp [x₁, renewalInfPathFrom_zero]
      exact (ne_of_mem_renewalCover_of_edgeAt?_zero_ne hm hB
        (hP₂B hx₂) (hP₁_sub ⟨m + 1, le_rfl, hx₁0⟩) hx₂.1 hx₁0).symm
    refine ⟨P₁, P₂, renewalZeroPiece m, B, .tail (m + 1) (Nat.le_succ m), hP₂_atom,
      Or.inl (Or.inl rfl), hB, hne_AB, hP₁_sub, hP₂B, ?_⟩
    ext x; rw [mem_iterPreimage_one_iff, mem_union]; refine ⟨?_, ?_⟩
    · rintro ⟨none | j, ha, hsh⟩
      · exact Or.inr ⟨ha, hsh⟩
      · rcases mem_renewalZeroPiece_iff.mp hsh with hzero | ⟨i, hi, hedge⟩
        · have hrange := shiftFun_mem_range_of_edgeAt?_zero ha
          rw [hzero] at hrange; exact absurd (hrange (mem_univ (j + 1))) (by simp)
        · have hsrc := source_mem_range_of_shiftFun_edgeAt?_zero ha hedge
          simp only [renewalUltragraph_source_some, renewalUltragraph_range_some,
            mem_singleton_iff] at hsrc
          exact Or.inl ⟨j, by omega, ha⟩
    · rintro (⟨j, hj, ha⟩ | h2)
      · exact ⟨some j, ha, mem_renewalZeroPiece_iff.mpr
          (Or.inr ⟨j - 1, by omega, shiftFun_edgeAt?_zero_of_some (by omega) ha⟩)⟩
      · exact ⟨none, h2⟩
  | tail k hk =>
    let P : Set renewalUltragraph.ShiftPoint := {x | ∃ i ≥ k, x.edgeAt? 0 = some (some i)}
    let P₁ : Set renewalUltragraph.ShiftPoint := {x | ∃ i ≥ k + 1, x.edgeAt? 0 = some (some i)}
    let P₂ : Set renewalUltragraph.ShiftPoint := prepSet none P
    have hP_sub : P ⊆ renewalZeroPiece m := fun _ ⟨i, hi, hedge⟩ ↦
      mem_renewalZeroPiece_iff.mpr (Or.inr ⟨i, hk.trans hi, hedge⟩)
    obtain ⟨B, hB, hZ_B⟩ := prepSet_subset_mem_renewalCover hm none (Or.inl (Or.inl rfl))
    have hP₂B : P₂ ⊆ B := fun _ hx ↦ hZ_B ⟨hx.1, hP_sub hx.2⟩
    have hP₂_ne : P₂.Nonempty :=
      ⟨renewalUltragraph.consShift none (.inf (renewalInfPathFrom (some k))),
        consShift_mem_prepSet ⟨k, le_rfl, by simp⟩ (mem_cylinder_zero_range_none_univ _)⟩
    have hP₂_atom : RenewalAtom m hm P₂ := .fixedHead P₂ 0 hP₂_ne (fun _ hx ↦ hx.1)
      (let ⟨C, hC, hBC⟩ := prepSet_subset_mem_renewalCover hm none hB
       ⟨C, hC, fun _ hx ↦ hBC ⟨hx.1, hP₂B hx.2⟩⟩)
      (let ⟨C, hC, hBC⟩ := prepSet_subset_mem_renewalCover hm (some 0) hB
       ⟨C, hC, fun _ hx ↦ hBC ⟨hx.1, hP₂B hx.2⟩⟩)
    have hP₁_sub : P₁ ⊆ renewalZeroPiece m := fun _ ⟨i, hi, hedge⟩ ↦
      mem_renewalZeroPiece_iff.mpr (Or.inr ⟨i, by omega, hedge⟩)
    have hne_AB : renewalZeroPiece m ≠ B := by
      obtain ⟨x₂, hx₂⟩ := hP₂_ne
      let x₁ : renewalUltragraph.ShiftPoint := .inf (renewalInfPathFrom (some (k + 1)))
      have hx₁0 : x₁.edgeAt? 0 = some (some (k + 1)) := by simp [x₁, renewalInfPathFrom_zero]
      exact (ne_of_mem_renewalCover_of_edgeAt?_zero_ne hm hB
        (hP₂B hx₂) (hP₁_sub ⟨k + 1, le_rfl, hx₁0⟩) hx₂.1 hx₁0).symm
    refine ⟨P₁, P₂, renewalZeroPiece m, B, .tail (k + 1) (by omega), hP₂_atom,
      Or.inl (Or.inl rfl), hB, hne_AB, hP₁_sub, hP₂B, ?_⟩
    ext x; rw [mem_iterPreimage_one_iff, mem_union]; refine ⟨?_, ?_⟩
    · rintro ⟨none | j, ha, hsh⟩
      · exact Or.inr ⟨ha, hsh⟩
      · obtain ⟨i, hi, hedge⟩ := hsh
        have hsrc := source_mem_range_of_shiftFun_edgeAt?_zero ha hedge
        simp only [renewalUltragraph_source_some, renewalUltragraph_range_some,
          mem_singleton_iff] at hsrc
        exact Or.inl ⟨j, by omega, ha⟩
    · rintro (⟨j, hj, ha⟩ | h2)
      · exact ⟨some j, ha, ⟨j - 1, by omega, shiftFun_edgeAt?_zero_of_some (by omega) ha⟩⟩
      · exact ⟨none, h2⟩
  | fixedHead P v hPne hPhead hA_ex hB_ex =>
    obtain ⟨A, hA, hPA⟩ := hA_ex; obtain ⟨B, hB, hPB⟩ := hB_ex; obtain ⟨y₀, hy₀⟩ := hPne
    let P₁ : Set renewalUltragraph.ShiftPoint := prepSet none P
    let P₂ : Set renewalUltragraph.ShiftPoint := prepSet (some v) P
    have hP₁_ne : P₁.Nonempty :=
      ⟨renewalUltragraph.consShift none y₀,
        consShift_mem_prepSet hy₀ (mem_cylinder_zero_range_none_univ _)⟩
    have hy₀_v : y₀ ∈ renewalUltragraph.cylinder
        (.zero (renewalUltragraph.range (some v)) (.range (some v))) := by
      have h0 := hPhead y₀ hy₀
      cases y₀ with
      | inf _ => simp only [Ultragraph.ShiftPoint.edgeAt?_inf, Option.some.injEq] at h0; simp [h0]
      | finZero _ _ => simp at h0
      | finPos α hne _ _ _ _ =>
        cases α with | nil => exact absurd rfl hne | cons _ _ =>
          simp only [Ultragraph.ShiftPoint.edgeAt?_finPos, List.getElem?_cons_zero,
            Option.some.injEq] at h0; simp [h0]
    have hP₂_ne : P₂.Nonempty :=
      ⟨renewalUltragraph.consShift (some v) y₀, consShift_mem_prepSet hy₀ hy₀_v⟩
    have hP₁_atom : RenewalAtom m hm P₁ := .fixedHead P₁ 0 hP₁_ne (fun _ hx ↦ hx.1)
      (let ⟨C, hC, hAC⟩ := prepSet_subset_mem_renewalCover hm none hA
       ⟨C, hC, fun _ hx ↦ hAC ⟨hx.1, hPA hx.2⟩⟩)
      (let ⟨C, hC, hAC⟩ := prepSet_subset_mem_renewalCover hm (some 0) hA
       ⟨C, hC, fun _ hx ↦ hAC ⟨hx.1, hPA hx.2⟩⟩)
    have hP₂_atom : RenewalAtom m hm P₂ := .fixedHead P₂ (v + 1) hP₂_ne (fun _ hx ↦ hx.1)
      (let ⟨C, hC, hBC⟩ := prepSet_subset_mem_renewalCover hm none hB
       ⟨C, hC, fun _ hx ↦ hBC ⟨hx.1, hPB hx.2⟩⟩)
      (let ⟨C, hC, hBC⟩ := prepSet_subset_mem_renewalCover hm (some (v + 1)) hB
       ⟨C, hC, fun _ hx ↦ hBC ⟨hx.1, hPB hx.2⟩⟩)
    have hne_AB : A ≠ B := by
      obtain ⟨x₁, hx₁⟩ := hP₁_ne; obtain ⟨x₂, hx₂⟩ := hP₂_ne
      exact ne_of_mem_renewalCover_of_edgeAt?_zero_ne hm hA (hPA hx₁) (hPB hx₂) hx₁.1 hx₂.1
    refine ⟨P₁, P₂, A, B, hP₁_atom, hP₂_atom, hA, hB, hne_AB, hPA, hPB, ?_⟩
    ext x; rw [mem_iterPreimage_one_iff, mem_union]
    refine ⟨?_, fun h ↦ h.elim (fun h1 ↦ ⟨none, h1⟩) fun h2 ↦ ⟨some v, h2⟩⟩
    rintro ⟨a, ha, hsh⟩
    have hv_mem : v ∈ renewalUltragraph.range a := by
      have hsrc := source_mem_range_of_shiftFun_edgeAt?_zero ha (hPhead _ hsh)
      rwa [renewalUltragraph_source_outEdge] at hsrc
    rcases renewalUltragraph_mem_range_iff.mp hv_mem with rfl | rfl
    · exact Or.inl ⟨ha, hsh⟩
    · exact Or.inr ⟨ha, hsh⟩

private lemma renewalAtom_nonempty {m : ℕ} {hm : 1 ≤ m} {P : Set renewalUltragraph.ShiftPoint}
    (hP : RenewalAtom m hm P) : P.Nonempty := by
  cases hP with
  | zeroRoot => exact ⟨renewalZeroPoint, mem_renewalZeroPiece_iff.mpr (Or.inl rfl)⟩
  | tail k _ => exact ⟨.inf (renewalInfPathFrom (some k)), k, le_rfl, by simp⟩
  | fixedHead _ _ hne _ _ _ => exact hne

private lemma inter_iterPreimage_one_mem_dynCover {X : Type*} [TopologicalSpace X]
    (S : DeaconuRenaultMap X) {α : Set (Set X)} {n : ℕ} {A P : Set X}
    (hA : A ∈ α) (hP : P ∈ DR.dynCover S α n) :
    A ∩ S.iterPreimage 1 P ∈ DR.dynCover S α (n + 1) := by
  obtain ⟨B, hB, rfl⟩ := (DR.mem_dynCover_iff S).mp hP
  refine (DR.mem_dynCover_iff S).mpr ⟨Fin.cons A B,
    Fin.cases (by simpa using hA) (fun j ↦ by simpa using hB j), ?_⟩
  ext x; simp only [mem_inter_iff, DeaconuRenaultMap.mem_iterPreimage, mem_iInter]
  refine ⟨fun ⟨hxA, hxdom, hsh⟩ k ↦ Fin.cases (by simpa using hxA) (fun j ↦ ?_) k, fun hx ↦
    ⟨by simpa using hx 0, S.iterDom_mono_le le_rfl (hx ⟨1, by omega⟩).1, fun j ↦ ?_⟩⟩
  · have hmem : x ∈ S.iterPreimage 1 (S.iterPreimage (j : ℕ) (B j)) := ⟨hxdom, hsh j⟩
    rw [← S.iterPreimage_add (j : ℕ) 1 (B j)] at hmem; simpa using hmem
  · have hmem : x ∈ S.iterPreimage 1 (S.iterPreimage (j : ℕ) (B j)) := by
      rw [← S.iterPreimage_add (j : ℕ) 1 (B j)]; simpa using hx j.succ
    exact hmem.2

private lemma exists_renewal_dynPartition {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∃ calP : Finset (Set renewalUltragraph.ShiftPoint),
      calP.card = 2 ^ n * renewalCoverCard m hm ∧
      (calP : Set (Set renewalUltragraph.ShiftPoint)) ⊆
        DR.dynCover renewalShiftMap (renewalCover m hm) n ∧
      (∀ P ∈ calP, RenewalAtom m hm P) ∧
      (calP : Set (Set renewalUltragraph.ShiftPoint)).PairwiseDisjoint id ∧
      DR.dynSubset renewalShiftMap Set.univ n = ⋃ P ∈ calP, P := by
  classical
  induction n with
  | zero =>
    refine ⟨(renewalCover_finite hm).toFinset, by simp [renewalCoverCard],
      fun _ hP ↦ (renewalCover_finite hm).mem_toFinset.mp hP,
      fun _ hP ↦ renewalCover_mem_atom hm ((renewalCover_finite hm).mem_toFinset.mp hP),
      fun _ hA _ hB hne ↦ renewalCover_pairwiseDisjoint hm
        ((renewalCover_finite hm).mem_toFinset.mp hA)
        ((renewalCover_finite hm).mem_toFinset.mp hB) hne, ?_⟩
    ext x; simp only [DR.dynSubset_zero, mem_univ, mem_iUnion, exists_prop,
      Set.Finite.mem_toFinset, true_iff]
    exact mem_sUnion.mp ((renewalCover_isOpenCover hm).2 (mem_univ x))
  | succ n ih =>
    obtain ⟨calP, hcard, hsub, hatom, hdisj, hcov⟩ := ih
    choose P₁ P₂ A₁ A₂ hA₁_atom hA₂_atom hA₁_mem hA₂_mem hA_ne hP₁_sub hP₂_sub hsplit
      using fun P (hP : P ∈ calP) ↦ renewalAtom_split hm (hatom P hP)
    let f₁ : {P // P ∈ calP} → Set renewalUltragraph.ShiftPoint := fun P ↦ P₁ P.1 P.2
    let f₂ : {P // P ∈ calP} → Set renewalUltragraph.ShiftPoint := fun P ↦ P₂ P.1 P.2
    let Q₁ : Finset (Set renewalUltragraph.ShiftPoint) := calP.attach.image f₁
    let Q₂ : Finset (Set renewalUltragraph.ShiftPoint) := calP.attach.image f₂
    have hP₁_eq : ∀ P : {P // P ∈ calP},
        f₁ P = A₁ P.1 P.2 ∩ renewalShiftMap.iterPreimage 1 P.1 := fun P ↦ by
      rw [hsplit P.1 P.2, inter_union_distrib_left, inter_eq_right.mpr (hP₁_sub P.1 P.2)]
      have hdisjA : Disjoint (A₁ P.1 P.2) (A₂ P.1 P.2) :=
        renewalCover_pairwiseDisjoint hm (hA₁_mem P.1 P.2) (hA₂_mem P.1 P.2) (hA_ne P.1 P.2)
      rw [Set.disjoint_iff_inter_eq_empty.mp (hdisjA.mono_right (hP₂_sub P.1 P.2)), union_empty]
    have hP₂_eq : ∀ P : {P // P ∈ calP},
        f₂ P = A₂ P.1 P.2 ∩ renewalShiftMap.iterPreimage 1 P.1 := fun P ↦ by
      rw [hsplit P.1 P.2, inter_union_distrib_left, inter_eq_right.mpr (hP₂_sub P.1 P.2)]
      have hdisjA : Disjoint (A₂ P.1 P.2) (A₁ P.1 P.2) :=
        renewalCover_pairwiseDisjoint hm (hA₂_mem P.1 P.2) (hA₁_mem P.1 P.2) (hA_ne P.1 P.2).symm
      rw [Set.disjoint_iff_inter_eq_empty.mp (hdisjA.mono_right (hP₁_sub P.1 P.2)), empty_union]
    have hsub_pre : ∀ P : {P // P ∈ calP},
        f₁ P ⊆ renewalShiftMap.iterPreimage 1 P.1 ∧ f₂ P ⊆ renewalShiftMap.iterPreimage 1 P.1 :=
      fun P ↦ ⟨by rw [hP₁_eq P]; exact inter_subset_right,
        by rw [hP₂_eq P]; exact inter_subset_right⟩
    have hdisj_same : ∀ P : {P // P ∈ calP}, Disjoint (f₁ P) (f₂ P) := fun P ↦
      (renewalCover_pairwiseDisjoint hm (hA₁_mem P.1 P.2) (hA₂_mem P.1 P.2) (hA_ne P.1 P.2)).mono
        (hP₁_sub P.1 P.2) (hP₂_sub P.1 P.2)
    have hdisj_diff : ∀ {P R : {P // P ∈ calP}}, P ≠ R →
        Disjoint (renewalShiftMap.iterPreimage 1 P.1) (renewalShiftMap.iterPreimage 1 R.1) := by
      intro P R hPR
      have hd : Disjoint P.1 R.1 := hdisj P.2 R.2 fun h ↦ hPR (Subtype.ext h)
      rw [Set.disjoint_left] at hd ⊢; exact fun _ hxP hxR ↦ hd hxP.2 hxR.2
    have hf₁_inj : Function.Injective f₁ := fun P R heq ↦ by
      by_contra hPR; obtain ⟨x, hx⟩ := renewalAtom_nonempty (hA₁_atom P.1 P.2)
      exact Set.disjoint_left.mp (hdisj_diff hPR) ((hsub_pre P).1 hx) ((hsub_pre R).1 (heq ▸ hx))
    have hf₂_inj : Function.Injective f₂ := fun P R heq ↦ by
      by_contra hPR; obtain ⟨x, hx⟩ := renewalAtom_nonempty (hA₂_atom P.1 P.2)
      exact Set.disjoint_left.mp (hdisj_diff hPR) ((hsub_pre P).2 hx) ((hsub_pre R).2 (heq ▸ hx))
    have hQ_disj : Disjoint Q₁ Q₂ := by
      rw [Finset.disjoint_left]; intro S hS₁ hS₂
      obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hS₁; obtain ⟨R, _, heq⟩ := Finset.mem_image.mp hS₂
      obtain ⟨x, hx⟩ := renewalAtom_nonempty (hA₁_atom P.1 P.2)
      by_cases hPR : P = R
      · subst hPR; exact Set.disjoint_left.mp (hdisj_same P) hx (heq ▸ hx)
      · exact Set.disjoint_left.mp (hdisj_diff hPR) ((hsub_pre P).1 hx) ((hsub_pre R).2 (heq ▸ hx))
    refine ⟨Q₁ ∪ Q₂, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hQ_disj, Finset.card_image_of_injective _ hf₁_inj,
        Finset.card_image_of_injective _ hf₂_inj, Finset.card_attach, hcard]; ring
    · intro S hS
      rcases Finset.mem_union.mp hS with hS | hS
      · obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hS; rw [hP₁_eq P]
        exact inter_iterPreimage_one_mem_dynCover renewalShiftMap (hA₁_mem P.1 P.2) (hsub P.2)
      · obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hS; rw [hP₂_eq P]
        exact inter_iterPreimage_one_mem_dynCover renewalShiftMap (hA₂_mem P.1 P.2) (hsub P.2)
    · intro S hS
      rcases Finset.mem_union.mp hS with hS | hS
      · obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hS; exact hA₁_atom P.1 P.2
      · obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hS; exact hA₂_atom P.1 P.2
    · intro S hS T hT hne
      rcases Finset.mem_union.mp hS with hS | hS <;> rcases Finset.mem_union.mp hT with hT | hT
      · obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hS; obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp hT
        exact (hdisj_diff fun h ↦ hne (congrArg f₁ h)).mono (hsub_pre P).1 (hsub_pre R).1
      · obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hS; obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp hT
        by_cases hPR : P = R
        · subst hPR; exact hdisj_same P
        · exact (hdisj_diff hPR).mono (hsub_pre P).1 (hsub_pre R).2
      · obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hS; obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp hT
        by_cases hPR : P = R
        · subst hPR; exact (hdisj_same P).symm
        · exact (hdisj_diff hPR).mono (hsub_pre P).2 (hsub_pre R).1
      · obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hS; obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp hT
        exact (hdisj_diff fun h ↦ hne (congrArg f₂ h)).mono (hsub_pre P).2 (hsub_pre R).2
    · have hdyn : DR.dynSubset renewalShiftMap Set.univ (n + 1) =
          renewalShiftMap.iterPreimage 1 (DR.dynSubset renewalShiftMap Set.univ n) := by
        rw [← DR.dynSubset_inter_iterPreimage_one renewalShiftMap Set.univ n,
          DeaconuRenaultMap.iterPreimage_univ, univ_inter,
          ← renewalShiftMap.iterPreimage_univ 1, DR.dynSubset_iterPreimage renewalShiftMap]
      rw [hdyn, hcov]; ext x
      simp only [DeaconuRenaultMap.mem_iterPreimage, mem_iUnion, exists_prop, Finset.mem_union,
        Q₁, Q₂, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      refine ⟨fun ⟨hxdom, P, hP, hxP⟩ ↦ ?_, fun ⟨_, hS, hxS⟩ ↦ ?_⟩
      · have hmem : x ∈ renewalShiftMap.iterPreimage 1 P := ⟨hxdom, hxP⟩
        rw [hsplit P hP] at hmem
        exact hmem.elim (fun h1 ↦ ⟨f₁ ⟨P, hP⟩, Or.inl ⟨P, hP, rfl⟩, h1⟩)
          fun h2 ↦ ⟨f₂ ⟨P, hP⟩, Or.inr ⟨P, hP, rfl⟩, h2⟩
      · rcases hS with ⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩
        · have hx1 := (hsub_pre ⟨P, hP⟩).1 hxS; exact ⟨hx1.1, P, hP, hx1.2⟩
        · have hx1 := (hsub_pre ⟨P, hP⟩).2 hxS; exact ⟨hx1.1, P, hP, hx1.2⟩

private lemma renewal_dynCover_pairwiseDisjoint {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (DR.dynCover renewalShiftMap (renewalCover m hm) n).PairwiseDisjoint id := by
  intro E hE F hF hne; rw [Function.onFun, Set.disjoint_left]; intro x hxE hxF
  obtain ⟨A, hA, rfl⟩ := (DR.mem_dynCover_iff renewalShiftMap).mp hE
  obtain ⟨B, hB, rfl⟩ := (DR.mem_dynCover_iff renewalShiftMap).mp hF
  have hAB : A = B := funext fun k ↦ by
    by_contra hABk
    exact Set.disjoint_left.mp (renewalCover_pairwiseDisjoint hm (hA k) (hB k) hABk)
      (mem_iInter.mp hxE k).2 (mem_iInter.mp hxF k).2
  exact hne (by rw [hAB])

/-- Exact minimal subcover cardinality for the Renewal shift cover $\alpha^m$:
$N(\alpha^m_n, X_n) = 2^n \cdot |\alpha^m|$ for all $m \ge 1$ and $n \in \mathbb{N}$. -/
theorem renewal_subcoverMincard_dynCover {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    subcoverMincard (DR.dynSubset renewalShiftMap Set.univ n)
        (DR.dynCover renewalShiftMap (renewalCover m hm) n) =
      ((2 ^ n * renewalCoverCard m hm : ℕ) : ℕ∞) := by
  obtain ⟨calP, hcard, hsub, hatom, _, hcov⟩ := exists_renewal_dynPartition hm n
  refine le_antisymm (hcard ▸ subcoverMincard_le_card hsub (le_of_eq hcov)) ?_
  refine le_iInf fun G ↦ le_iInf fun hGC ↦ le_iInf fun hGcov ↦ ?_
  rw [← hcard]
  refine ENat.natCast_le_natCast.mpr (Finset.card_le_card fun P hP ↦ ?_)
  obtain ⟨x, hxP⟩ := renewalAtom_nonempty (hatom P hP)
  obtain ⟨E, hEG, hxE⟩ := mem_iUnion₂.mp (hGcov (hcov.symm ▸ mem_biUnion hP hxP))
  have hEP : E = P := by
    by_contra hne
    exact Set.disjoint_left.mp
      (renewal_dynCover_pairwiseDisjoint hm n (hGC hEG) (hsub hP) hne) hxE hxP
  exact hEP ▸ hEG

/-- Exact relative cover entropy of $\alpha^m$ on the Renewal shift space:
$h(\alpha^m, \sigma, X) = \log 2$ for every $m \ge 1$. -/
theorem renewal_coverEntropyRel {m : ℕ} (hm : 1 ≤ m) :
    DR.coverEntropyRel renewalShiftMap (renewalCover m hm) Set.univ =
      ENNReal.ofReal (Real.log 2) := by
  refine DR.coverEntropyRel_eq_lim renewalShiftMap ?_
  have hMpos : (0 : ℝ) < (renewalCoverCard m hm : ℝ) := Nat.cast_pos.mpr (renewalCoverCard_pos hm)
  have hdiv : Tendsto (fun n : ℕ ↦ Real.log (renewalCoverCard m hm : ℝ) / (n : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hreal : Tendsto (fun n : ℕ ↦
      Real.log (2 : ℝ) + Real.log (renewalCoverCard m hm : ℝ) / (n : ℝ))
      atTop (𝓝 (Real.log 2)) := by simpa using tendsto_const_nhds.add hdiv
  refine (ENNReal.tendsto_ofReal hreal).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [coverEntropyH_of_finite (renewal_subcoverMincard_dynCover hm n),
    ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_div_of_pos hn_pos]
  congr 1
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul h2pos.ne' hMpos.ne',
    Real.log_pow, add_div, mul_div_cancel_left₀ _ hn_pos.ne']

end DynamicalCount

/-! ### 4. Vanishing Cover Diameter and Topological Entropy of the Renewal Shift -/

section TopologicalEntropyComputation

private lemma renewal_simple_ultrapath_no_sep {q : renewalUltragraph.Ultrapath} (hq : q.IsSimple)
    {m : ℕ} (hm : 1 ≤ m) (hlen : q.length < m)
    (hedges : ∀ i, some i ∈ q.edges → i < m) (hrng : ∀ v : ℕ, q.range = {v} → v < m)
    {A : Set renewalUltragraph.ShiftPoint} (hA : A ∈ renewalCover m hm)
    {x y : renewalUltragraph.ShiftPoint} (hx : x ∈ A) (hy : y ∈ A) :
    x ∈ renewalUltragraph.cylinder q ↔ y ∈ renewalUltragraph.cylinder q := by
  have hq_edges_F : ∀ a ∈ q.edges, a ∈ renewalEdgeFinset m := fun a ha ↦ by
    cases a with
    | none => exact none_mem_renewalEdgeFinset m
    | some i => exact some_mem_renewalEdgeFinset_iff.mpr (hedges i ha)
  have hq_range_cases : q.range = Set.univ ∨ ∃ v < m, q.range = {v} :=
    hq.elim (fun ⟨v, hv⟩ ↦ Or.inr ⟨v, hrng v hv, hv⟩)
      fun hmin ↦ Or.inl (renewalUltragraph_isMinInfEmitter_iff.mp hmin)
  have hmem_zero : ∀ z ∈ renewalZeroPiece m,
      (z ∈ renewalUltragraph.cylinder q ↔ q.length = 0 ∧ q.range = Set.univ) := fun z hz ↦ by
    refine ⟨fun hzq ↦ ?_, fun ⟨hq0, hqu⟩ ↦ ?_⟩
    · have hq0 : q.length = 0 := by
        by_contra hne0
        have hpos : 0 < q.length := Nat.pos_of_ne_zero hne0
        have hpre := (renewalUltragraph.mem_cylinder_length_le hzq).2
        have h0 := z.prefixList_getElem? hpos
        rw [hpre, List.getElem?_eq_getElem (by rwa [q.edges_length])] at h0
        have hq0F := hq_edges_F _ (List.getElem_mem (by rwa [q.edges_length] : 0 < q.edges.length))
        rcases mem_renewalZeroPiece_iff.mp hz with rfl | ⟨i, hi, hedge⟩
        · simp [renewalZeroPoint] at h0
        · rw [Option.some.inj (h0.trans hedge), some_mem_renewalEdgeFinset_iff] at hq0F; omega
      refine ⟨hq0, hq_range_cases.resolve_right ?_⟩
      rintro ⟨v, hv, hqv⟩
      cases q with
      | pos _ hne _ _ _ _ => simp [hne] at hq0
      | zero _ _ =>
        simp only [Ultragraph.Ultrapath.range_zero] at hqv; subst hqv
        rcases mem_renewalZeroPiece_iff.mp hz with rfl | ⟨i, hi, hedge⟩
        · exact absurd (hzq (mem_univ (v + 1))) (by simp)
        · cases z with
          | inf γ =>
            simp only [Ultragraph.ShiftPoint.edgeAt?_inf, Option.some.injEq] at hedge
            have hsrc : renewalUltragraph.source (γ.1 0) = v := hzq
            rw [hedge, renewalUltragraph_source_some] at hsrc; omega
          | finZero _ _ => simp at hedge
          | finPos α hne _ _ _ _ =>
            cases α with | nil => exact absurd rfl hne | cons e _ =>
              simp only [Ultragraph.ShiftPoint.edgeAt?_finPos, List.getElem?_cons_zero,
                Option.some.injEq] at hedge
              have hsrc : renewalUltragraph.source e = v := hzq
              rw [hedge, renewalUltragraph_source_some] at hsrc; omega
    · cases q with
      | pos _ hne _ _ _ _ => simp [hne] at hq0
      | zero _ _ => simp only [Ultragraph.Ultrapath.range_zero] at hqu; subst hqu; cases z <;> simp
  rcases hA with (rfl | ⟨β, hβ, rfl⟩) | ⟨γ, hγ, rfl⟩
  · rw [hmem_zero x hx, hmem_zero y hy]
  · have hmem_Q : ∀ z ∈ renewalQPiece m β hβ,
        (z ∈ renewalUltragraph.cylinder q ↔
          (∃ hlt : q.length < β.length, β.take q.length = q.edges ∧
            renewalUltragraph.source (β[q.length]'hlt) ∈ q.range) ∨
          (q.length = β.length ∧ q.edges = β ∧ q.range = Set.univ)) := fun z hz ↦ by
      have hz_ed := renewalQPiece_edgeAt? hz
      refine ⟨fun hzq ↦ ?_, ?_⟩
      · rcases lt_trichotomy q.length β.length with hlt | heq | hgt
        · left; refine ⟨hlt, ?_, ?_⟩
          · have hpre := (renewalUltragraph.mem_cylinder_length_le hzq).2
            refine List.ext_getElem (by simp [Nat.min_eq_left (le_of_lt hlt)]) fun j hj₁ hj₂ ↦ ?_
            have hjq : j < q.length := by rwa [q.edges_length] at hj₂
            have h1 := z.prefixList_getElem? hjq
            rw [hpre, List.getElem?_eq_getElem hj₂, hz_ed.1 j (lt_trans hjq hlt),
              Option.some.injEq] at h1
            simpa [List.getElem_take] using h1.symm
          · rcases renewalUltragraph.mem_cylinder_iff.mp hzq with ⟨hfin, hed, _⟩ | ⟨_, e, he, hg⟩
            · have hlen_z : z.length = (q.length : ℕ∞) := by
                rw [← z.toUltrapath_length hfin, ← q.edges_length,
                  ← (z.toUltrapath hfin).edges_length, hed]
              have hlt' := Ultragraph.ShiftPoint.edgeAt?_eq_some_lt_length (hz_ed.1 q.length hlt)
              rw [hlen_z] at hlt'; exact absurd hlt' (lt_irrefl _)
            · exact (Option.some.inj (hg.symm.trans (hz_ed.1 q.length hlt))) ▸ he
        · right
          have hed_eq : q.edges = β := by
            have hpre := (renewalUltragraph.mem_cylinder_length_le hzq).2
            refine List.ext_getElem (by rw [q.edges_length, heq]) fun j hj₁ hj₂ ↦ ?_
            have hjq : j < q.length := q.edges_length ▸ hj₁
            have h1 := z.prefixList_getElem? hjq
            rw [hpre, List.getElem?_eq_getElem hj₁, hz_ed.1 j hj₂, Option.some.injEq] at h1
            exact h1
          refine ⟨heq, hed_eq, hq_range_cases.resolve_right ?_⟩
          rintro ⟨v, hv, hqv⟩
          rcases renewalUltragraph.mem_cylinder_iff.mp hzq with ⟨hfin, _, hr⟩ | ⟨_, e, he, hg⟩
          · rw [renewalUltragraph_isMinInfEmitter_iff.mp (z.toUltrapath_range_isMinInfEmitter hfin),
              hqv] at hr
            exact absurd (hr (mem_univ (v + 1))) (by simp)
          · rw [heq] at hg
            rcases mem_renewalQPiece_iff.mp hz with rfl | ⟨_, i, hi, hedge⟩
            · simp at hg
            · have hsrc : renewalUltragraph.source e ∈ q.range := he
              rw [Option.some.inj (hg.symm.trans hedge), hqv] at hsrc; simp at hsrc; omega
        · have hpre := (renewalUltragraph.mem_cylinder_length_le hzq).2
          have h1 := z.prefixList_getElem? hgt
          rw [hpre, List.getElem?_eq_getElem (by rwa [q.edges_length])] at h1
          exact absurd h1.symm (hz_ed.2 _ (hq_edges_F _ (List.getElem_mem _)))
      · rintro (⟨hlt, htake, hsrc⟩ | ⟨heq, hed, hqu⟩)
        · refine renewalUltragraph.mem_cylinder_iff.mpr (Or.inr ⟨?_, β[q.length]'hlt, hsrc,
            hz_ed.1 q.length hlt⟩)
          have hle_z := le_of_lt (Ultragraph.ShiftPoint.edgeAt?_eq_some_lt_length
            (hz_ed.1 q.length hlt))
          refine List.ext_getElem (by rw [Ultragraph.ShiftPoint.prefixList_length hle_z,
            q.edges_length]) fun j hj₁ hj₂ ↦ ?_
          have hjq : j < q.length := q.edges_length ▸ hj₂
          have h1 := z.prefixList_getElem? hjq
          rw [List.getElem?_eq_getElem hj₁, hz_ed.1 j (lt_trans hjq hlt)] at h1
          have h2 := congrArg (fun l ↦ l[j]?) htake
          rw [List.getElem?_take_of_lt hjq, List.getElem?_eq_getElem (lt_trans hjq hlt),
            List.getElem?_eq_getElem hj₂] at h2
          exact (Option.some.inj h1).trans (Option.some.inj h2)
        · rcases mem_renewalQPiece_iff.mp hz with rfl | ⟨hpre, i, _, hedge⟩
          · exact renewalUltragraph.mem_cylinder_iff.mpr (Or.inl ⟨by simp, by simp [hed],
              by simp [hqu]⟩)
          · exact renewalUltragraph.mem_cylinder_iff.mpr (Or.inr
              ⟨by rw [heq, hed]; exact hpre, some i, by simp [hqu], by rw [heq]; exact hedge⟩)
    rw [hmem_Q x hx, hmem_Q y hy]
  · have hmem_R : ∀ z ∈ renewalRPiece m hm γ hγ,
        (z ∈ renewalUltragraph.cylinder q ↔
          γ.take q.length = q.edges ∧
            renewalUltragraph.source (γ[q.length]'(hγ.2.2.symm ▸ hlen)) ∈ q.range) := fun z hz ↦ by
      have hpre_m : z.prefixList m = γ := mem_renewalRPiece_iff.mp hz
      refine ⟨fun hzq ↦ ⟨by rw [← hpre_m, z.prefixList_take (le_of_lt hlen),
          (renewalUltragraph.mem_cylinder_length_le hzq).2], ?_⟩, fun ⟨htake, hsrc⟩ ↦ ?_⟩
      · rcases renewalUltragraph.mem_cylinder_iff.mp hzq with ⟨hfin, hed, _⟩ | ⟨_, e, he, hg⟩
        · have hlen_z : z.length = (q.length : ℕ∞) := by
            rw [← z.toUltrapath_length hfin, ← q.edges_length,
              ← (z.toUltrapath hfin).edges_length, hed]
          have hlt' := Ultragraph.ShiftPoint.edgeAt?_eq_some_lt_length
            (renewalRPiece_edgeAt? hz hlen)
          rw [hlen_z] at hlt'; exact absurd hlt' (lt_irrefl _)
        · exact (Option.some.inj (hg.symm.trans (renewalRPiece_edgeAt? hz hlen))) ▸ he
      · exact renewalUltragraph.mem_cylinder_iff.mpr (Or.inr
          ⟨by rw [← z.prefixList_take (le_of_lt hlen), hpre_m, htake], _, hsrc,
            renewalRPiece_edgeAt? hz hlen⟩)
    rw [hmem_R x hx, hmem_R y hy]

private def listEdgeBound : List (Option ℕ) → ℕ
  | [] => 0
  | none :: t => listEdgeBound t
  | some i :: t => max (i + 1) (listEdgeBound t)

private lemma lt_listEdgeBound_of_mem {l : List (Option ℕ)} {i : ℕ} (hi : some i ∈ l) :
    i < listEdgeBound l := by
  induction l with
  | nil => simp at hi
  | cons a t ih =>
    rcases List.mem_cons.mp hi with rfl | ht
    · exact lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _)
    · cases a with | none => exact ih ht | some _ => exact lt_of_lt_of_le (ih ht) (le_max_right _ _)

/-- For any enumeration `p : ℕ → renewalUltragraph.Ultrapath` of simple ultrapaths covering all
simple ultrapaths, the cover diameters `coverDiam (renewalCover (m + 1) _)` converge to `0` under
the induced ultrametric `renewalUltragraph.ultragraphMetricSpace`. -/
theorem renewal_tendsto_coverDiam (p : ℕ → renewalUltragraph.Ultrapath)
    (hp_simp : ∀ i, (p i).IsSimple)
    (hp_cov : ∀ q : renewalUltragraph.Ultrapath, q.IsSimple → q ∈ Set.range p) :
    let _ : MetricSpace renewalUltragraph.ShiftPoint :=
      renewalUltragraph.ultragraphMetricSpace p hp_cov
        renewalUltragraph_hasNoSinks renewalUltragraph_satisfiesRFUM
    Tendsto (fun m : ℕ ↦ coverDiam (renewalCover (m + 1) (Nat.succ_pos m))) atTop (𝓝 0) := by
  let _ : MetricSpace renewalUltragraph.ShiftPoint :=
    renewalUltragraph.ultragraphMetricSpace p hp_cov
      renewalUltragraph_hasNoSinks renewalUltragraph_satisfiesRFUM
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨r, hr_pos, hr_lt⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hne
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hne, (ENNReal.ofReal_toReal hne).le⟩
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hr_pos (by norm_num : (1 / 2 : ℝ) < 1)
  let vertBound (q : renewalUltragraph.Ultrapath) : ℕ :=
    let _ := Classical.propDecidable
    if h : ∃ v : ℕ, q.range = {v} then Classical.choose h + 1 else 0
  have hvertBound : ∀ (q : renewalUltragraph.Ultrapath) (v : ℕ),
      q.range = {v} → v < vertBound q := fun q v hv ↦ by
    let _ := Classical.propDecidable
    change v < if h : ∃ w : ℕ, q.range = {w} then Classical.choose h + 1 else 0
    have hex : ∃ w : ℕ, q.range = {w} := ⟨v, hv⟩
    rw [dite_eq_left hex]
    exact Set.singleton_eq_singleton_iff.mp ((Classical.choose_spec hex).symm.trans hv) ▸
      Nat.lt_succ_self v
  let M : ℕ := (Finset.range (K + 1)).sup fun j ↦
    max ((p j).length + 1) (max (listEdgeBound (p j).edges) (vertBound (p j)))
  refine ⟨M, fun m hm ↦ coverDiam_le_iff.mpr fun A hA ↦
    le_trans (Metric.ediam_le_of_forall_dist_le (C := (1 / 2 : ℝ) ^ K) fun x hx y hy ↦ ?_)
      (le_trans (ENNReal.ofReal_le_ofReal hK.le) hr_lt)⟩
  have hlt_dist : dist x y < (1 / 2 : ℝ) ^ (K + 1) := by
    rw [Ultragraph.ultragraphMetricSpace_dist, renewalUltragraph.ultrapathDist_lt_iff]
    intro j hj
    have hleM : max ((p j).length + 1) (max (listEdgeBound (p j).edges) (vertBound (p j))) ≤ M :=
      Finset.le_sup (f := fun j ↦
        max ((p j).length + 1) (max (listEdgeBound (p j).edges) (vertBound (p j))))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact renewal_simple_ultrapath_no_sep (hp_simp j) (Nat.succ_pos m)
      (by have := le_trans (le_max_left _ _) hleM; omega)
      (fun i hi ↦ by
        have := lt_listEdgeBound_of_mem hi
        have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hleM; omega)
      (fun v hv ↦ by
        have := hvertBound (p j) v hv
        have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hleM; omega)
      hA hx hy
  exact hlt_dist.le.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ K))

/-- The compact-set topological entropy of the whole Renewal shift space equals `log 2`:
$h(\sigma, X) = \log 2$. -/
theorem renewal_topologicalCompactEntropy_univ :
    DR.topologicalCompactEntropy renewalShiftMap Set.univ = ENNReal.ofReal (Real.log 2) := by
  obtain ⟨p, hp_simp, hp_uniq⟩ :=
    renewalUltragraph.exists_bijective_simple_ultrapath renewalUltragraph_hasNoSinks
  have hp_cov : ∀ q : renewalUltragraph.Ultrapath, q.IsSimple → q ∈ Set.range p := fun q hq ↦
    let ⟨i, hi, _⟩ := hp_uniq q hq; ⟨i, hi⟩
  let _ : MetricSpace renewalUltragraph.ShiftPoint :=
    renewalUltragraph.ultragraphMetricSpace p hp_cov
      renewalUltragraph_hasNoSinks renewalUltragraph_satisfiesRFUM
  have htend := DR.tendsto_coverEntropyRel_of_coverDiam_tendsto_zero renewalShiftMap
    isCompact_univ (fun m ↦ renewalCover_isOpenCover (Nat.succ_pos m))
    (renewal_tendsto_coverDiam p hp_simp hp_cov)
  have hconst : (fun m : ℕ ↦ DR.coverEntropyRel renewalShiftMap
      (renewalCover (m + 1) (Nat.succ_pos m)) Set.univ) =
      fun _ ↦ ENNReal.ofReal (Real.log 2) :=
    funext fun m ↦ renewal_coverEntropyRel (Nat.succ_pos m)
  rw [hconst] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- The topological entropy of the Renewal shift Deaconu–Renault system equals `log 2`:
$h(\sigma) = \log 2$. -/
theorem renewal_topologicalEntropy :
    DR.topologicalEntropy renewalShiftMap = ENNReal.ofReal (Real.log 2) := by
  rw [← renewal_topologicalCompactEntropy_univ, DR.topologicalEntropy_def]
  exact le_antisymm
    (iSup₂_le fun _ hK ↦ DR.topologicalCompactEntropy_mono renewalShiftMap hK (subset_univ _))
    (le_iSup₂_of_le Set.univ isCompact_univ le_rfl)

end TopologicalEntropyComputation

end Papers.arxiv_2301_09238
