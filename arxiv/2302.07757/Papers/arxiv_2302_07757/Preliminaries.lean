module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Robin Simoens, Sjanne
   Zeijlemaker, "On the diameter and zero forcing number of some graph classes in the Johnson,
   Grassmann and Hamming association scheme", arXiv:2302.07757,
   https://arxiv.org/abs/2302.07757. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import Papers.arxiv_2302_07757.Defs

import PaperLib.Combinatorics.SetFamily.SkewBollobas.Basic
import PaperLib.LinearAlgebra.FiniteDimensional.GeneralPositionMap
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Preliminary Lemmas on Zero Forcing, Grundy Domination, and Skew Bollobás Systems

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
background lemmas from Sections 2 and 4 of `arXiv:2302.07757` (*On the diameter and zero forcing
number of some graph classes in the Johnson, Grassmann and Hamming association scheme*):

1. **Grundy and Z-Grundy bounds on zero forcing**: `grundy_bounds_zeroForcingNumber`
   ($|V| - \gamma_{\mathrm{gr}}(G) \le Z(G)$ and $Z(G) = |V| - \gamma_{\mathrm{gr}}^Z(G)$ for any
   finite simple graph `G`).
2. **Füredi's skew Bollobás inequality for subspaces**: `skew_bollobas_submodule`
   ($m \le \binom{r + s - 2t}{r - t}$ for $r$- and $s$-dimensional subspaces $U_i, W_i$ over any
   field `F` satisfying $t \le r$, $t \le s$, $\dim(U_i \cap W_i) \le t$, and
   $\dim(U_i \cap W_j) \ge t + 1$ for $i < j$).
3. **Füredi's skew Bollobás inequality for finite sets**: `skew_bollobas_finset`
   ($m \le \binom{r + s - 2t}{r - t}$ for $r$- and $s$-element subsets $X_i, Y_i$ satisfying
   $t \le r$, $t \le s$, $|X_i \cap Y_i| \le t$, and $|X_i \cap Y_j| \ge t + 1$ for $i < j$).
4. **Shared zero forcing and connectivity helpers**: `isForcingSeq_map_of_forall_zeroForces`,
   `isForcingSeq_append`, `connected_of_isZeroForcingSet_of_induce_connected`, and
   `two_le_ncard_of_isZeroForcingSet_of_deg_ge_two`.

Note: Lemma  ($M^{\mathbb{F}}(G) \le Z(G)$) is formalized upstream in
`PaperLib.Combinatorics.LeakyForcing.NullityBound` as
`SimpleGraph.maxNullity_le_zeroForcingNumber`.

## Main declarations

- `Papers.arxiv_2302_07757.grundy_bounds_zeroForcingNumber`
- `Papers.arxiv_2302_07757.skew_bollobas_submodule`
- `Papers.arxiv_2302_07757.skew_bollobas_submodule_errata_m_one`
- `Papers.arxiv_2302_07757.skew_bollobas_finset`
- `Papers.arxiv_2302_07757.skew_bollobas_finset_errata_m_one`
- `Papers.arxiv_2302_07757.isForcingSeq_map_of_forall_zeroForces`
- `Papers.arxiv_2302_07757.isForcingSeq_append`
- `Papers.arxiv_2302_07757.connected_of_isZeroForcingSet_of_induce_connected`
- `Papers.arxiv_2302_07757.two_le_ncard_of_isZeroForcingSet_of_deg_ge_two`

## Source correspondence

- `main.tex`:
  - Section 2, Lemma  (lines 310–313): formalized upstream as
    `SimpleGraph.maxNullity_le_zeroForcingNumber`
    (`PaperLib.Combinatorics.LeakyForcing.NullityBound`).
  - Section 2, Lemma  (lines 323–329): `grundy_bounds_zeroForcingNumber`.
  - Section 4, Lemma  (lines 485–493): `skew_bollobas_finset`.
  - Section 4, Lemma  (lines 591–599): `skew_bollobas_submodule`.

## Formalization Notes

- In Lemmas  and , `main.tex` omits the
  nonnegativity condition $t \le \min(r, s)$ needed in the $m = 1$ boundary case: for $m = 1$,
  $r = 2$, $s = 0$, $t = 1$, the hypotheses hold vacuously on off-diagonal pairs while
  $\binom{r + s - 2t}{r - t} = \binom{0}{1} = 0 < 1 = m$ (`skew_bollobas_submodule_errata_m_one`,
  `skew_bollobas_finset_errata_m_one`). Explicit `t ≤ r` and `t ≤ s` hypotheses are included.
- In Lemma , `main.tex` assumes `G` has no isolated vertices, whereas both the
  Grundy lower bound and the Z-Grundy identity hold for arbitrary finite simple graphs
  (`grundy_bounds_zeroForcingNumber`).
-/

public section

namespace Papers.arxiv_2302_07757

open SimpleGraph

/-! ### 1. Shared Zero Forcing Sequence and Connectivity Helpers -/

section ForcingAndConnectivity

/-- A nodup list `L` whose elements are each simultaneously zero-forced from `B` by `w v` yields
a valid forcing sequence `L.map (fun v ↦ (w v, v))` starting from `B`. -/
lemma isForcingSeq_map_of_forall_zeroForces
    {V : Type*} {G : SimpleGraph V} {B : Set V} {L : List V} (hnodup : L.Nodup)
    (w : V → V) (hforce : ∀ v ∈ L, G.ZeroForces B (w v) v) :
    G.IsForcingSeq B (L.map fun v ↦ (w v, v)) := by
  rw [G.isForcingSeq_iff]
  intro i
  have hi : i.1 < L.length := by simpa using i.2
  have hBsub : B ⊆ forcingPrefix B (L.map fun v ↦ (w v, v)) i.1 := fun x hx ↦
    (mem_forcingPrefix B _ i.1 x).mpr (Or.inl hx)
  obtain ⟨hwB, hvB, hadj, huniq⟩ := (G.zeroForces_iff B (w L[i.1]) L[i.1]).mp
    (hforce L[i.1] (List.getElem_mem hi))
  have hpair : (L.map fun v ↦ (w v, v))[i] = (w L[i.1], L[i.1]) := by
    simp [Fin.getElem_fin]
  rw [hpair, G.zeroForces_iff]
  refine ⟨hBsub hwB, fun hvP ↦ ?_, hadj, fun u hadj_u huP ↦
    huniq u hadj_u fun huB ↦ huP (hBsub huB)⟩
  rcases (mem_forcingPrefix B _ i.1 L[i.1]).mp hvP with hvB' | hvTake
  · exact hvB hvB'
  · rw [List.map_take, List.map_map] at hvTake
    have hcomp : (Prod.snd ∘ fun v : V ↦ (w v, v)) = id := rfl
    rw [hcomp, List.map_id] at hvTake
    obtain ⟨j, hj, hj_eq⟩ := List.mem_take_iff_getElem.mp hvTake
    have hj_lt : j < i.1 := (lt_min_iff.mp hj).1
    have hj_len : j < L.length := Nat.lt_trans hj_lt hi
    have hji := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨j, hj_len⟩) (a₂ := ⟨i.1, hi⟩) hj_eq
    exact Nat.ne_of_lt hj_lt (congrArg Fin.val hji)

/-- Concatenation of two consecutive forcing sequences `L₁` (from `B`) and `L₂` (from the forced
set after `L₁`) is a forcing sequence from `B`. -/
lemma isForcingSeq_append {V : Type*} {G : SimpleGraph V} {B : Set V}
    {L₁ L₂ : List (V × V)} (h₁ : G.IsForcingSeq B L₁)
    (h₂ : G.IsForcingSeq (B ∪ {v | v ∈ L₁.map Prod.snd}) L₂) :
    G.IsForcingSeq B (L₁ ++ L₂) := by
  rw [G.isForcingSeq_iff] at h₁ h₂ ⊢
  intro i
  by_cases hi : i.1 < L₁.length
  · rw [show forcingPrefix B (L₁ ++ L₂) i.1 = forcingPrefix B L₁ i.1 by
      simp [forcingPrefix_def, List.take_append_of_le_length hi.le]]
    simpa [Fin.getElem_fin, List.getElem_append_left hi] using h₁ ⟨i.1, hi⟩
  · have hlen : i.1 < L₁.length + L₂.length := List.length_append ▸ i.2
    have hle : L₁.length ≤ i.1 := Nat.le_of_not_lt hi
    rw [show forcingPrefix B (L₁ ++ L₂) i.1 =
        forcingPrefix (B ∪ {v | v ∈ L₁.map Prod.snd}) L₂ (i.1 - L₁.length) by
      ext v
      simp only [mem_forcingPrefix, List.take_append, List.take_of_length_le hle,
        List.map_append, List.mem_append, Set.mem_union, Set.mem_ofPred_eq]
      tauto]
    simpa [Fin.getElem_fin, List.getElem_append_right hle] using h₂ ⟨i.1 - L₁.length, by omega⟩

/-- If `B` is a nonempty zero forcing set of a finite graph `G` and `G.induce B` is connected,
then `G` itself is connected. -/
lemma connected_of_isZeroForcingSet_of_induce_connected
    {V : Type*} [Finite V] {G : SimpleGraph V} {B : Set V}
    (hne : B.Nonempty) (hB : G.IsZeroForcingSet B) (hconn : (G.induce B).Connected) :
    G.Connected := by
  obtain ⟨b₀, hb₀⟩ := hne
  have : Nonempty V := ⟨b₀⟩
  obtain ⟨L, hL, _, _, huniv, _⟩ := G.exists_isForcingSeq_of_isZeroForcingSet hB
  have hreach_pref : ∀ k : ℕ, ∀ v ∈ forcingPrefix B L k, G.Reachable b₀ v := by
    intro k
    induction k with
    | zero =>
      intro v hv
      rw [forcingPrefix_zero] at hv
      exact (hconn ⟨b₀, hb₀⟩ ⟨v, hv⟩).map (SimpleGraph.Embedding.induce B).toHom
    | succ k ih =>
      intro v hv
      by_cases hlt : k < L.length
      · rw [mem_forcingPrefix, List.take_succ_eq_append_getElem hlt, List.map_append,
          List.map_singleton, List.mem_append, List.mem_singleton] at hv
        rcases hv with hvB | hvTake | rfl
        · exact ih v ((mem_forcingPrefix B L k v).mpr (Or.inl hvB))
        · exact ih v ((mem_forcingPrefix B L k v).mpr (Or.inr hvTake))
        · have hf := (G.isForcingSeq_iff B L).mp hL ⟨k, hlt⟩
          rw [G.zeroForces_iff] at hf
          exact (ih L[k].1 hf.1).trans (Adj.reachable hf.2.2.1)
      · rw [forcingPrefix_of_length_le B L (Nat.le_succ_of_le (Nat.le_of_not_lt hlt))] at hv
        rw [← forcingPrefix_of_length_le B L (Nat.le_of_not_lt hlt)] at hv
        exact ih v hv
  refine ⟨fun u v ↦ ?_⟩
  have hbu : G.Reachable b₀ u := by
    refine hreach_pref L.length u ?_
    rw [forcingPrefix_of_length_le B L le_rfl, huniv]
    exact Set.mem_univ u
  have hbv : G.Reachable b₀ v := by
    refine hreach_pref L.length v ?_
    rw [forcingPrefix_of_length_le B L le_rfl, huniv]
    exact Set.mem_univ v
  exact hbu.symm.trans hbv

/-- In any finite nonempty simple graph `G` where every vertex has degree at least `2`, every
zero forcing set `B` has cardinality at least `2`. -/
lemma two_le_ncard_of_isZeroForcingSet_of_deg_ge_two
    {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hdeg : ∀ v : V, ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂)
    (B : Set V) (hB : G.IsZeroForcingSet B) : 2 ≤ B.ncard := by
  by_contra hlt
  have hle : B.ncard ≤ 1 := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · have hBempty : B = ∅ := (Set.ncard_eq_zero (Set.toFinite B)).mp h0
    rw [hBempty, G.isZeroForcingSet_empty_iff] at hB
    exact (not_isEmpty_of_nonempty V) hB
  · obtain ⟨v, hvB⟩ := Set.ncard_eq_one.mp h1
    subst hvB
    obtain ⟨w₁, w₂, hne, hadj₁, hadj₂⟩ := hdeg v
    have hstep : G.zeroForcingStep ({v} : Set V) = {v} := by
      ext x
      rw [G.mem_zeroForcingStep, Set.mem_singleton_iff]
      refine ⟨fun hx ↦ hx.elim id ?_, Or.inl⟩
      rintro ⟨u, hu⟩
      rw [G.zeroForces_iff, Set.mem_singleton_iff] at hu
      obtain ⟨hu_eq, _, _, huniq⟩ := hu
      rw [hu_eq] at huniq
      have hw₁v : w₁ ≠ v := (G.ne_of_adj hadj₁).symm
      have hw₂v : w₂ ≠ v := (G.ne_of_adj hadj₂).symm
      exact False.elim (hne ((huniq w₁ hadj₁ hw₁v).trans (huniq w₂ hadj₂ hw₂v).symm))
    have hiter : ∀ m : ℕ, (G.zeroForcingStep)^[m] ({v} : Set V) = {v} := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, hstep]
    have hcl : G.zeroForcingClosure ({v} : Set V) = {v} := by
      ext x
      simp [G.mem_zeroForcingClosure, hiter]
    rw [G.isZeroForcingSet_iff, hcl] at hB
    have hmem : w₁ ∈ ({v} : Set V) := hB.symm ▸ Set.mem_univ w₁
    exact (G.ne_of_adj hadj₁).symm (Set.mem_singleton_iff.mp hmem)

end ForcingAndConnectivity

/-! ### 2. Grundy and Z-Grundy Bounds on Zero Forcing Number -/

section GrundyBounds

private lemma isGrundySeq_of_isZGrundySeq {V : Type*} {G : SimpleGraph V} {S : List V}
    (hS : G.IsZGrundySeq S) : G.IsGrundySeq S := by
  intro i
  obtain ⟨v, hv⟩ := hS i
  obtain ⟨hadj, hprev⟩ := (G.mem_zGrundyFootprint_iff S i v).mp hv
  refine ⟨v, (G.mem_grundyFootprint_iff S i v).mpr
    ⟨(G.mem_closedNeighborSet S[i] v).mpr (Or.inr hadj), fun j hj hmem ↦ ?_⟩⟩
  rcases (G.mem_closedNeighborSet S[j] v).mp hmem with rfl | hadj_j
  · exact (hprev j hj).1 rfl
  · exact (hprev j hj).2 hadj_j

private lemma zGrundyDominationNumber_le_grundyDominationNumber {V : Type*} [Finite V]
    (G : SimpleGraph V) : G.zGrundyDominationNumber ≤ G.grundyDominationNumber := by
  obtain ⟨S, hS, hlen⟩ := G.exists_isZGrundySeq_length_eq
  rw [← hlen]
  exact (isGrundySeq_of_isZGrundySeq hS).length_le_grundyDominationNumber

/-- **Lemma `lem:grundy`** (generalized to arbitrary finite simple graphs, without requiring the
graph to have no isolated vertices): for any finite simple graph `G`,
$|V| - \gamma_{\mathrm{gr}}(G) \le Z(G)$ and $Z(G) = |V| - \gamma_{\mathrm{gr}}^Z(G)$. -/
theorem grundy_bounds_zeroForcingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card V - G.grundyDominationNumber ≤ G.zeroForcingNumber ∧
      G.zeroForcingNumber = Fintype.card V - G.zGrundyDominationNumber := by
  have hdual : G.zGrundyDominationNumber + G.zeroForcingNumber = Fintype.card V :=
    G.zGrundyDominationNumber_add_zeroForcingNumber_eq_card
  have hle : G.zGrundyDominationNumber ≤ G.grundyDominationNumber :=
    zGrundyDominationNumber_le_grundyDominationNumber G
  exact ⟨by omega, by omega⟩

end GrundyBounds

/-! ### 3. Füredi's Skew Bollobás Theorem for Subspaces and Finite Sets -/

section SkewBollobasFuredi

private lemma linearIndependent_map_ringHom_finFun
    {F K : Type*} [Field F] [Field K] (σ : F →+* K) {d N : ℕ}
    {v : Fin d → Fin N → F} (hv : LinearIndependent F v) :
    LinearIndependent K (fun j k ↦ σ (v j k)) := by
  have hneF : exteriorPower.ιMulti F d v ≠ 0 := (exteriorPower.ιMulti_ne_zero_iff v).2 hv
  let bF := (Pi.basisFun F (Fin N)).exteriorPower d
  let bK := (Pi.basisFun K (Fin N)).exteriorPower d
  have hreprF : bF.repr (exteriorPower.ιMulti F d v) ≠ 0 :=
    fun h0 ↦ hneF (bF.repr.injective (by simpa using h0))
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.1 hreprF
  rw [Finsupp.zero_apply, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti] at hs
  simp only [Module.Basis.coord_apply, Pi.basisFun_repr] at hs
  have hsK : bK.repr (exteriorPower.ιMulti K d (fun j k ↦ σ (v j k))) s ≠ 0 := by
    rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
    simp only [Module.Basis.coord_apply, Pi.basisFun_repr]
    have hmat :
        (Matrix.of fun i j : Fin d ↦ σ (v i (Set.powersetCard.ofFinEmbEquiv.symm s j))) =
          σ.mapMatrix (Matrix.of fun i j : Fin d ↦
            v i (Set.powersetCard.ofFinEmbEquiv.symm s j)) := by
      ext i j
      simp
    rw [hmat, ← σ.map_det]
    exact (map_ne_zero σ).2 hs
  have hneK : exteriorPower.ιMulti K d (fun j k ↦ σ (v j k)) ≠ 0 :=
    fun h0 ↦ hsK (by simp [h0])
  exact (exteriorPower.ιMulti_ne_zero_iff _).1 hneK

private def baseChangeFinFun {F K : Type*} [Field F] [Field K] (σ : F →+* K) {N : ℕ}
    (X : Submodule F (Fin N → F)) : Submodule K (Fin N → K) :=
  Submodule.span K ((fun x k ↦ σ (x k)) '' (X : Set (Fin N → F)))

private lemma finrank_baseChangeFinFun
    {F K : Type*} [Field F] [Field K] (σ : F →+* K) {N : ℕ}
    (X : Submodule F (Fin N → F)) :
    Module.finrank K (baseChangeFinFun σ X) = Module.finrank F X := by
  let d := Module.finrank F X
  let b : Module.Basis (Fin d) F X := Module.finBasis F X
  let v : Fin d → Fin N → F := fun r ↦ (b r : Fin N → F)
  let vK : Fin d → Fin N → K := fun r k ↦ σ (v r k)
  have hv_li : LinearIndependent F v :=
    b.linearIndependent.map' X.subtype (Submodule.ker_subtype _)
  have hvK_li : LinearIndependent K vK := linearIndependent_map_ringHom_finFun σ hv_li
  have hspan_eq : baseChangeFinFun σ X = Submodule.span K (Set.range vK) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hxX, rfl⟩
      dsimp only
      let xX : X := ⟨x, hxX⟩
      have hsum : x = ∑ r : Fin d, b.repr xX r • v r := by
        have hrepr := congrArg X.subtype (b.sum_repr xX).symm
        rw [map_sum] at hrepr
        exact hrepr
      have heq : (fun k ↦ σ (x k)) = ∑ r : Fin d, σ (b.repr xX r) • vK r := by
        ext k
        have hk := congrFun hsum k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
        simpa [vK, map_sum, map_mul] using congrArg σ hk
      rw [heq]
      exact Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨r, rfl⟩
      exact Submodule.subset_span ⟨v r, (b r).2, rfl⟩
  rw [hspan_eq, finrank_span_eq_card hvK_li, Fintype.card_fin]

private lemma baseChangeFinFun_sup
    {F K : Type*} [Field F] [Field K] (σ : F →+* K) {N : ℕ}
    (X Y : Submodule F (Fin N → F)) :
    baseChangeFinFun σ (X ⊔ Y) = baseChangeFinFun σ X ⊔ baseChangeFinFun σ Y := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    have heq : (fun k ↦ σ ((x + y) k)) = (fun k ↦ σ (x k)) + (fun k ↦ σ (y k)) := by
      ext k
      simp [map_add]
    rw [heq]
    exact Submodule.add_mem_sup
      (Submodule.subset_span ⟨x, hx, rfl⟩) (Submodule.subset_span ⟨y, hy, rfl⟩)
  · refine sup_le (Submodule.span_mono ?_) (Submodule.span_mono ?_)
    · exact Set.image_mono (SetLike.coe_subset_coe.mpr le_sup_left)
    · exact Set.image_mono (SetLike.coe_subset_coe.mpr le_sup_right)

private lemma finrank_inf_baseChangeFinFun
    {F K : Type*} [Field F] [Field K] (σ : F →+* K) {N : ℕ}
    (X Y : Submodule F (Fin N → F)) :
    Module.finrank K ↥(baseChangeFinFun σ X ⊓ baseChangeFinFun σ Y) =
      Module.finrank F ↥(X ⊓ Y) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (baseChangeFinFun σ X) (baseChangeFinFun σ Y)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq X Y
  rw [← baseChangeFinFun_sup, finrank_baseChangeFinFun, finrank_baseChangeFinFun,
    finrank_baseChangeFinFun] at h1
  omega

private lemma skew_bollobas_submodule_of_le_of_infinite
    {K : Type*} [Field K] [Infinite K] {r s t m N : ℕ}
    (htr : t ≤ r) (hts : t ≤ s)
    {U W : Fin m → Submodule K (Fin N → K)}
    (hU : ∀ i, Module.finrank K (U i) = r)
    (hW : ∀ i, Module.finrank K (W i) = s)
    (hdiag : ∀ i, Module.finrank K ↥(U i ⊓ W i) ≤ t)
    (hoff : ∀ i j : Fin m, i < j → t + 1 ≤ Module.finrank K ↥(U i ⊓ W j)) :
    m ≤ (r + s - 2 * t).choose (r - t) := by
  let V' := (Fin N → K) × (Fin t → K)
  let inl : (Fin N → K) →ₗ[K] V' := LinearMap.inl K (Fin N → K) (Fin t → K)
  let U' : Fin m → Submodule K V' := fun i ↦ (U i).map inl
  let W' : Fin m → Submodule K V' := fun i ↦ (W i).map inl
  have hdimU' : ∀ i, Module.finrank K (U' i) = r := fun i ↦ by
    rw [((U i).equivMapOfInjective inl LinearMap.inl_injective).symm.finrank_eq, hU i]
  have hdimW' : ∀ i, Module.finrank K (W' i) = s := fun i ↦ by
    rw [((W i).equivMapOfInjective inl LinearMap.inl_injective).symm.finrank_eq, hW i]
  have hinf_eq : ∀ i j,
      Module.finrank K ↥(U' i ⊓ W' j) = Module.finrank K ↥(U i ⊓ W j) := fun i j ↦ by
    rw [← Submodule.map_inf inl LinearMap.inl_injective,
      ((U i ⊓ W j).equivMapOfInjective inl LinearMap.inl_injective).symm.finrank_eq]
  let fam : (Fin m ⊕ Fin m ⊕ (Fin m × Fin m)) → Submodule K V' := fun idx ↦
    match idx with
    | Sum.inl i => U' i
    | Sum.inr (Sum.inl i) => W' i
    | Sum.inr (Sum.inr p) => U' p.1 ⊓ W' p.2
  obtain ⟨φ, hφ⟩ := LinearMap.exists_inGeneralPosition_of_infinite (W := Fin t → K) fam
  have hT : Module.finrank K (Fin t → K) = t := Module.finrank_fin_fun K
  have hker_dim : ∀ idx,
      Module.finrank K ↥(fam idx ⊓ LinearMap.ker φ) =
        Module.finrank K (fam idx) - min (Module.finrank K (fam idx)) t := by
    intro idx
    let ψ : fam idx →ₗ[K] (Fin t → K) := φ.comp (fam idx).subtype
    have hrange : LinearMap.range ψ = (fam idx).map φ := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have hker : Module.finrank K (LinearMap.ker ψ) =
        Module.finrank K ↥(fam idx ⊓ LinearMap.ker φ) := by
      rw [LinearMap.ker_comp, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hgp := hφ.apply_finrank idx
    rw [hrange, hker, hgp, hT] at hrn
    omega
  let A : Fin m → Submodule K V' := fun i ↦ U' i ⊓ LinearMap.ker φ
  let B : Fin m → Submodule K V' := fun i ↦ W' i ⊓ LinearMap.ker φ
  have hdimA : ∀ i, Module.finrank K (A i) = r - t := fun i ↦ by
    have hi := hker_dim (Sum.inl i)
    dsimp [fam] at hi
    rw [hi, hdimU' i]
    omega
  have hdimB : ∀ i, Module.finrank K (B i) = s - t := fun i ↦ by
    have hi := hker_dim (Sum.inr (Sum.inl i))
    dsimp [fam] at hi
    rw [hi, hdimW' i]
    omega
  have hdimAB : ∀ i j,
      Module.finrank K ↥(A i ⊓ B j) =
        Module.finrank K ↥(U i ⊓ W j) - min (Module.finrank K ↥(U i ⊓ W j)) t := by
    intro i j
    have hij := hker_dim (Sum.inr (Sum.inr (i, j)))
    dsimp [fam] at hij
    have hassoc : A i ⊓ B j = (U' i ⊓ W' j) ⊓ LinearMap.ker φ := by
      simp only [A, B]
      ac_rfl
    rw [hassoc, hij, hinf_eq i j]
  have hskew : Submodule.IsSkewBollobasSystem A B := by
    rw [Submodule.isSkewBollobasSystem_iff_finrank]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hd := hdiag i
      rw [hdimAB i i]
      omega
    · have ho := hoff i j hij
      rw [hdimAB i j]
      omega
  have hbound := Submodule.card_le_choose_add_of_isSkewBollobasSystem
    hskew (fun i ↦ (hdimA i).le) (fun i ↦ (hdimB i).le)
  have hadd_eq : (r - t) + (s - t) = r + s - 2 * t := by omega
  rwa [hadd_eq] at hbound

/-- **Lemma `lem:bollobassubspace`** (Füredi 1984): over any field `F` and any `F`-vector space
`V`, if $U_1, \dots, U_m$ are $r$-dimensional subspaces and $W_1, \dots, W_m$ are $s$-dimensional
subspaces with $t \le r$ and $t \le s$ such that $\dim(U_i \cap W_i) \le t$ for all $i$ and
$\dim(U_i \cap W_j) \ge t + 1$ for all $i < j$, then $m \le \binom{r + s - 2t}{r - t}$. -/
theorem skew_bollobas_submodule {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {r s t m : ℕ} (htr : t ≤ r) (hts : t ≤ s) {U W : Fin m → Submodule F V}
    [∀ i, FiniteDimensional F (U i)] [∀ i, FiniteDimensional F (W i)]
    (hU : ∀ i, Module.finrank F (U i) = r)
    (hW : ∀ i, Module.finrank F (W i) = s)
    (hdiag : ∀ i, Module.finrank F ↥(U i ⊓ W i) ≤ t)
    (hoff : ∀ i j : Fin m, i < j → t + 1 ≤ Module.finrank F ↥(U i ⊓ W j)) :
    m ≤ (r + s - 2 * t).choose (r - t) := by
  let Amb : Submodule F V := ⨆ i : Fin m, (U i ⊔ W i)
  have hUAmb : ∀ i, U i ≤ Amb := fun i ↦ le_sup_left.trans (le_iSup (fun j ↦ U j ⊔ W j) i)
  have hWAmb : ∀ i, W i ≤ Amb := fun i ↦ le_sup_right.trans (le_iSup (fun j ↦ U j ⊔ W j) i)
  let N := Module.finrank F Amb
  let eAmb : Amb ≃ₗ[F] (Fin N → F) := (Module.finBasis F Amb).equivFun
  let U₁ : Fin m → Submodule F (Fin N → F) :=
    fun i ↦ ((U i).comap Amb.subtype).map eAmb.toLinearMap
  let W₁ : Fin m → Submodule F (Fin N → F) :=
    fun i ↦ ((W i).comap Amb.subtype).map eAmb.toLinearMap
  have hmapU : ∀ i, ((U i).comap Amb.subtype).map Amb.subtype = U i :=
    fun i ↦ Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact hUAmb i)
  have hmapW : ∀ i, ((W i).comap Amb.subtype).map Amb.subtype = W i :=
    fun i ↦ Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact hWAmb i)
  have hdimU₁ : ∀ i, Module.finrank F (U₁ i) = r := fun i ↦ by
    rw [LinearEquiv.finrank_map_eq, ← Submodule.finrank_map_subtype_eq, hmapU i, hU i]
  have hdimW₁ : ∀ i, Module.finrank F (W₁ i) = s := fun i ↦ by
    rw [LinearEquiv.finrank_map_eq, ← Submodule.finrank_map_subtype_eq, hmapW i, hW i]
  have hinf₁ : ∀ i j,
      Module.finrank F ↥(U₁ i ⊓ W₁ j) = Module.finrank F ↥(U i ⊓ W j) := fun i j ↦ by
    have hcomp : U₁ i ⊓ W₁ j = (((U i ⊓ W j).comap Amb.subtype).map eAmb.toLinearMap) := by
      rw [Submodule.comap_inf, Submodule.map_inf eAmb.toLinearMap eAmb.injective]
    have hsub : (((U i ⊓ W j).comap Amb.subtype).map Amb.subtype) = U i ⊓ W j :=
      Submodule.map_comap_eq_self
        (by rw [Submodule.range_subtype]; exact inf_le_left.trans (hUAmb i))
    rw [hcomp, LinearEquiv.finrank_map_eq, ← Submodule.finrank_map_subtype_eq, hsub]
  let K := AlgebraicClosure F
  let σ : F →+* K := algebraMap F K
  refine skew_bollobas_submodule_of_le_of_infinite htr hts
    (fun i ↦ (finrank_baseChangeFinFun σ (U₁ i)).trans (hdimU₁ i))
    (fun i ↦ (finrank_baseChangeFinFun σ (W₁ i)).trans (hdimW₁ i))
    (fun i ↦ ?_)
    (fun i j hij ↦ ?_)
  · rw [finrank_inf_baseChangeFinFun, hinf₁ i i]
    exact hdiag i
  · rw [finrank_inf_baseChangeFinFun, hinf₁ i j]
    exact hoff i j hij

/-- **Erratum note for `lem:bollobassubspace` and `lem:bollobas`**: when `t > s` with `r > t` and
`m = 1` (e.g. `r = 2, s = 0, t = 1`), the literal inequality `m ≤ (r + s - 2 * t).choose (r - t)`
in `ℕ` (or with `0.choose 1 = 0`) fails (`1 ≤ 0`), so Füredi's bound requires `t ≤ r` and `t ≤ s`
(which always hold in the paper's applications of `lem:bollobassubspace` and `lem:bollobas` to
intersecting families). -/
theorem skew_bollobas_submodule_errata_m_one :
    let U : Fin 1 → Submodule ℚ (Fin 2 → ℚ) := fun _ ↦ ⊤
    let W : Fin 1 → Submodule ℚ (Fin 2 → ℚ) := fun _ ↦ ⊥
    (∀ i, Module.finrank ℚ (U i) = 2) ∧ (∀ i, Module.finrank ℚ (W i) = 0) ∧
      (∀ i, Module.finrank ℚ ↥(U i ⊓ W i) ≤ 1) ∧
      (∀ i j : Fin 1, i < j → 1 + 1 ≤ Module.finrank ℚ ↥(U i ⊓ W j)) ∧
      ¬ (1 ≤ (2 + 0 - 2 * 1).choose (2 - 1)) := by
  refine ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ ?_, fun i j hij ↦ by omega, by decide⟩
  rw [inf_bot_eq, finrank_bot]
  omega

/-- **Lemma `lem:bollobas`** (Füredi 1984, Theorem 1 and Remark 3.2): if $X_1, \dots, X_m$ are
$r$-element sets and $Y_1, \dots, Y_m$ are $s$-element sets with $t \le r$ and $t \le s$ such that
$|X_i \cap Y_i| \le t$ for all $i$ and $|X_i \cap Y_j| \ge t + 1$ for all $i < j$, then
$m \le \binom{r + s - 2t}{r - t}$. -/
theorem skew_bollobas_finset {α : Type*} [DecidableEq α] {r s t m : ℕ}
    (htr : t ≤ r) (hts : t ≤ s) {X Y : Fin m → Finset α}
    (hX : ∀ i, (X i).card = r)
    (hY : ∀ i, (Y i).card = s)
    (hdiag : ∀ i, (X i ∩ Y i).card ≤ t)
    (hoff : ∀ i j : Fin m, i < j → t + 1 ≤ (X i ∩ Y j).card) :
    m ≤ (r + s - 2 * t).choose (r - t) := by
  let S : Finset α := Finset.univ.biUnion fun i ↦ X i ∪ Y i
  have hXS : ∀ i, X i ⊆ S := fun i ↦
    Finset.subset_union_left.trans
      (Finset.subset_biUnion_of_mem (fun j ↦ X j ∪ Y j) (Finset.mem_univ i))
  have hYS : ∀ i, Y i ⊆ S := fun i ↦
    Finset.subset_union_right.trans
      (Finset.subset_biUnion_of_mem (fun j ↦ X j ∪ Y j) (Finset.mem_univ i))
  let X' : Fin m → Finset S := fun i ↦ (X i).subtype (· ∈ S)
  let Y' : Fin m → Finset S := fun i ↦ (Y i).subtype (· ∈ S)
  have hcardX' : ∀ i, (X' i).card = r := fun i ↦ by
    rw [Finset.card_subtype, Finset.filter_true_of_mem (fun x hx ↦ hXS i hx), hX i]
  have hcardY' : ∀ i, (Y' i).card = s := fun i ↦ by
    rw [Finset.card_subtype, Finset.filter_true_of_mem (fun x hx ↦ hYS i hx), hY i]
  have hcardInter' : ∀ i j, (X' i ∩ Y' j).card = (X i ∩ Y j).card := fun i j ↦ by
    have hsub : X' i ∩ Y' j = (X i ∩ Y j).subtype (· ∈ S) := by
      ext a
      simp [X', Y']
    rw [hsub, Finset.card_subtype,
      Finset.filter_true_of_mem (fun x hx ↦ hXS i (Finset.mem_of_mem_inter_left hx))]
  let e : (S →₀ ℚ) ≃ₗ[ℚ] (S → ℚ) := Finsupp.linearEquivFunOnFinite ℚ ℚ S
  let U : Fin m → Submodule ℚ (S → ℚ) :=
    fun i ↦ (Finsupp.supported ℚ ℚ (X' i : Set S)).map e.toLinearMap
  let W : Fin m → Submodule ℚ (S → ℚ) :=
    fun i ↦ (Finsupp.supported ℚ ℚ (Y' i : Set S)).map e.toLinearMap
  have hinf_finrank : ∀ i j, Module.finrank ℚ ↥(U i ⊓ W j) = (X i ∩ Y j).card := by
    intro i j
    have hsupp : U i ⊓ W j =
        (Finsupp.supported ℚ ℚ ((X' i ∩ Y' j : Finset S) : Set S)).map e.toLinearMap := by
      rw [← Submodule.map_inf e.toLinearMap e.injective, Finset.coe_inter, Finsupp.supported_inter]
    rw [hsupp, LinearEquiv.finrank_map_eq, Finsupp.finrank_supported_finset, hcardInter' i j]
  refine skew_bollobas_submodule (U := U) (W := W) htr hts
    (fun i ↦ by rw [LinearEquiv.finrank_map_eq, Finsupp.finrank_supported_finset, hcardX' i])
    (fun i ↦ by rw [LinearEquiv.finrank_map_eq, Finsupp.finrank_supported_finset, hcardY' i])
    (fun i ↦ ?_)
    (fun i j hij ↦ ?_)
  · rw [hinf_finrank i i]
    exact hdiag i
  · rw [hinf_finrank i j]
    exact hoff i j hij

/-- **Erratum note for `lem:bollobas`**: set-theoretic counterexample at `m = 1`, `r = 2`,
`s = 0`, `t = 1` (`X 0 = {0, 1}`, `Y 0 = ∅`), showing that `t ≤ r` and `t ≤ s` are necessary for
`m ≤ (r + s - 2 * t).choose (r - t)`. -/
theorem skew_bollobas_finset_errata_m_one :
    let X : Fin 1 → Finset (Fin 2) := fun _ ↦ Finset.univ
    let Y : Fin 1 → Finset (Fin 2) := fun _ ↦ ∅
    (∀ i, (X i).card = 2) ∧ (∀ i, (Y i).card = 0) ∧
      (∀ i, (X i ∩ Y i).card ≤ 1) ∧
      (∀ i j : Fin 1, i < j → 1 + 1 ≤ (X i ∩ Y j).card) ∧
      ¬ (1 ≤ (2 + 0 - 2 * 1).choose (2 - 1)) := by
  refine ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp,
    fun i j hij ↦ by omega, by decide⟩

end SkewBollobasFuredi

end Papers.arxiv_2302_07757
