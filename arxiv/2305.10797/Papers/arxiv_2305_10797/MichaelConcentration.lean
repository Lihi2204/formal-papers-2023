module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jozef Chaber, Roman Pol, "A remark on
   Fremlin-Miller theorem concerning the Menger property and Michael concentrated sets",
   arXiv:2305.10797v1, https://arxiv.org/abs/2305.10797v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.SelectionPrinciples.BaireCardinals
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable

import TauCeti.Topology.MetricSpace.Perfect
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.Baire.Lemmas

/-!
# Michael Concentrated Sets in Polish Spaces under $\mathfrak{b} = \mathfrak{d}$

Formalizes coordinate-merging operations `mergeCoords`, $G_\delta$-projection sets
`gdeltaProj` ($G(S)$), $G_\delta$-fiber sets `gdeltaFiber` ($G(u, j)$), a continuum lower bound
on the complement of a $\sigma$-compact set inside a dense $G_\delta$ subset of a Polish space
without any compact set with nonempty interior, and the transfinite construction of a Michael
concentrated set $M = Q \cup B$ in a Polish space without any compact set with nonempty interior
under $\mathfrak{b} = \mathfrak{d}$.

## Main declarations

- `Papers.arxiv_2305_10797.mergeCoords`: merges coordinates on `S : Finset (Fin m)` and its
  complement into `Fin m → X`.
- `Papers.arxiv_2305_10797.gdeltaProj`: the $G_\delta$ projection $G(S)$ of $G \subseteq X^m$
  along $Q^{\{1,\dots,m\} \setminus S}$.
- `Papers.arxiv_2305_10797.gdeltaFiber`: the $G_\delta$ fiber $G(u, j)$ for $u \in G(S)$ and
  $j \notin S$.
- `Papers.arxiv_2305_10797.isGδ_gdeltaProj`, `Papers.arxiv_2305_10797.subset_gdeltaProj`:
  $G(S)$ is $G_\delta$ and contains $Q^S$.
- `Papers.arxiv_2305_10797.isGδ_gdeltaFiber`, `Papers.arxiv_2305_10797.subset_gdeltaFiber`:
  $G(u, j)$ is $G_\delta$ and contains $Q$.
- `Papers.arxiv_2305_10797.continuum_le_mk_diff_isSigmaCompact_of_dense_isGδ`: in a nonempty
  Polish space where every compact set has empty interior, $|G \setminus F| \ge \mathfrak{c}$ for
  every dense $G_\delta$ set $G$ and $\sigma$-compact set $F$.
- `Papers.arxiv_2305_10797.exists_michael_concentrated_set`: transfinite construction under
  $\mathfrak{b} = \mathfrak{d}$ of $B = \{x_\alpha : \alpha < \mathfrak{d}\}$ disjoint from $Q$,
  not contained in any $F_\alpha$, such that $M = Q \cup B$ has the concentration property.

## Source correspondence

- `main.tex` (`arXiv:2305.10797v1`), lines 124--135 and 142--183.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_10797

open Filter Set Topology

/-! ### Coordinate merging and $G_\delta$ projections and fibers -/

section GDeltaProjections

/-- Merge `u : S → X` on `S : Finset (Fin m)` and `v : {i : Fin m // i ∉ S} → X` on `Sᶜ` into a
point of `Fin m → X`. -/
def mergeCoords {X : Type*} {m : ℕ} (S : Finset (Fin m)) (u : S → X)
    (v : {i : Fin m // i ∉ S} → X) : Fin m → X :=
  fun i ↦ if hi : i ∈ S then u ⟨i, hi⟩ else v ⟨i, hi⟩

/-- Definitional unfolding of `mergeCoords`. -/
theorem mergeCoords_def {X : Type*} {m : ℕ} (S : Finset (Fin m)) (u : S → X)
    (v : {i : Fin m // i ∉ S} → X) :
    mergeCoords S u v = fun i ↦ if hi : i ∈ S then u ⟨i, hi⟩ else v ⟨i, hi⟩ := by
  unfold mergeCoords
  rfl

/-- Evaluation of `mergeCoords` at an index `i ∈ S`. -/
@[simp]
theorem mergeCoords_apply_mem {X : Type*} {m : ℕ} (S : Finset (Fin m)) (u : S → X)
    (v : {i : Fin m // i ∉ S} → X) {i : Fin m} (hi : i ∈ S) :
    mergeCoords S u v i = u ⟨i, hi⟩ := by
  unfold mergeCoords
  split_ifs
  rfl

/-- Evaluation of `mergeCoords` at an index `i ∉ S`. -/
@[simp]
theorem mergeCoords_apply_notMem {X : Type*} {m : ℕ} (S : Finset (Fin m)) (u : S → X)
    (v : {i : Fin m // i ∉ S} → X) {i : Fin m} (hi : i ∉ S) :
    mergeCoords S u v i = v ⟨i, hi⟩ := by
  unfold mergeCoords
  split_ifs
  rfl

private theorem continuous_mergeCoords_left {X : Type*} [TopologicalSpace X] {m : ℕ}
    (S : Finset (Fin m)) (v : {i : Fin m // i ∉ S} → X) :
    Continuous (fun u : S → X ↦ mergeCoords S u v) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i ∈ S
  · simp only [mergeCoords_apply_mem S _ v hi]
    exact continuous_apply (⟨i, hi⟩ : S)
  · simp only [mergeCoords_apply_notMem S _ v hi]
    exact continuous_const

/-- The $G_\delta$ projection $G(S) = \{u \in X^S : \forall v \in Q^{S^c},\ (u, v) \in G\}$. -/
def gdeltaProj {X : Type*} {m : ℕ} (Q : Set X) (G : Set (Fin m → X)) (S : Finset (Fin m)) :
    Set (S → X) :=
  {u : S → X | ∀ v : {i : Fin m // i ∉ S} → Q, mergeCoords S u (fun i ↦ (v i).1) ∈ G}

/-- Definitional unfolding of `gdeltaProj`. -/
theorem gdeltaProj_def {X : Type*} {m : ℕ} (Q : Set X) (G : Set (Fin m → X)) (S : Finset (Fin m)) :
    gdeltaProj Q G S =
      {u : S → X | ∀ v : {i : Fin m // i ∉ S} → Q, mergeCoords S u (fun i ↦ (v i).1) ∈ G} := by
  unfold gdeltaProj
  rfl

/-- Membership characterization for `gdeltaProj`. -/
@[simp]
theorem mem_gdeltaProj_iff {X : Type*} {m : ℕ} (Q : Set X) (G : Set (Fin m → X))
    (S : Finset (Fin m)) (u : S → X) :
    u ∈ gdeltaProj Q G S ↔
      ∀ v : {i : Fin m // i ∉ S} → Q, mergeCoords S u (fun i ↦ (v i).1) ∈ G := by
  unfold gdeltaProj
  rfl

/-- The $G_\delta$ fiber $G(u, j) = \{x \in X : (u, x) \in G(S \cup \{j\})\}$ for $j \notin S$. -/
def gdeltaFiber {X : Type*} {m : ℕ} (Q : Set X) (G : Set (Fin m → X)) {S : Finset (Fin m)}
    (u : S → X) (j : Fin m) : Set X :=
  {x : X |
    (fun k : ↥(insert j S) ↦
      if hk : k.1 = j then x
      else u ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left hk⟩) ∈ gdeltaProj Q G (insert j S)}

/-- Definitional unfolding of `gdeltaFiber`. -/
theorem gdeltaFiber_def {X : Type*} {m : ℕ} (Q : Set X) (G : Set (Fin m → X))
    {S : Finset (Fin m)} (u : S → X) (j : Fin m) :
    gdeltaFiber Q G u j =
      {x : X |
        (fun k : ↥(insert j S) ↦
          if hk : k.1 = j then x
          else u ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left hk⟩) ∈
            gdeltaProj Q G (insert j S)} := by
  unfold gdeltaFiber
  rfl

/-- Membership characterization for `gdeltaFiber`. -/
@[simp]
theorem mem_gdeltaFiber_iff {X : Type*} {m : ℕ} (Q : Set X) (G : Set (Fin m → X))
    {S : Finset (Fin m)} (u : S → X) (j : Fin m) (x : X) :
    x ∈ gdeltaFiber Q G u j ↔
      (fun k : ↥(insert j S) ↦
        if hk : k.1 = j then x
        else u ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left hk⟩) ∈
          gdeltaProj Q G (insert j S) := by
  unfold gdeltaFiber
  rfl

/-- When `Q` is countable and `G` is $G_\delta$, the projection `gdeltaProj Q G S` is $G_\delta$. -/
theorem isGδ_gdeltaProj {X : Type*} [TopologicalSpace X] {m : ℕ} {Q : Set X} {G : Set (Fin m → X)}
    (hQ : Q.Countable) (hG : IsGδ G) (S : Finset (Fin m)) :
    IsGδ (gdeltaProj Q G S) := by
  have : Countable Q := hQ.to_subtype
  have heq : gdeltaProj Q G S =
      ⋂ v : {i : Fin m // i ∉ S} → Q,
        (fun u : S → X ↦ mergeCoords S u (fun i ↦ (v i).1)) ⁻¹' G := by
    ext u
    simp
  rw [heq]
  exact IsGδ.iInter fun v ↦ hG.preimage (continuous_mergeCoords_left S fun i ↦ (v i).1)

/-- If $Q^m \subseteq G$, then $Q^S \subseteq G(S)$. -/
theorem subset_gdeltaProj {X : Type*} {m : ℕ} {Q : Set X} {G : Set (Fin m → X)}
    (hsub : {w : Fin m → X | ∀ i, w i ∈ Q} ⊆ G) (S : Finset (Fin m)) :
    {u : S → X | ∀ i, u i ∈ Q} ⊆ gdeltaProj Q G S := by
  intro u hu v
  refine hsub fun i ↦ ?_
  by_cases hi : i ∈ S
  · rw [mergeCoords_apply_mem S u _ hi]
    exact hu ⟨i, hi⟩
  · rw [mergeCoords_apply_notMem S u _ hi]
    exact (v ⟨i, hi⟩).2

/-- When `Q` is countable and `G` is $G_\delta$, the fiber `gdeltaFiber Q G u j` is
$G_\delta$. -/
theorem isGδ_gdeltaFiber {X : Type*} [TopologicalSpace X] {m : ℕ} {Q : Set X} {G : Set (Fin m → X)}
    (hQ : Q.Countable) (hG : IsGδ G) {S : Finset (Fin m)} (u : S → X) (j : Fin m) :
    IsGδ (gdeltaFiber Q G u j) := by
  let φ : X → (↥(insert j S) → X) := fun x k ↦
    if hk : k.1 = j then x else u ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left hk⟩
  have hφ : Continuous φ := by
    refine continuous_pi fun k ↦ ?_
    by_cases hk : k.1 = j
    · simp only [φ, hk, ↓reduceDIte]
      exact continuous_id
    · simp only [φ, hk, ↓reduceDIte]
      exact continuous_const
  have hpre : gdeltaFiber Q G u j = φ ⁻¹' gdeltaProj Q G (insert j S) := by
    ext x
    simp [φ]
  rw [hpre]
  exact (isGδ_gdeltaProj hQ hG (insert j S)).preimage hφ

/-- If $u \in G(S)$ and $j \notin S$, then $Q \subseteq G(u, j)$. -/
theorem subset_gdeltaFiber {X : Type*} {m : ℕ} {Q : Set X} {G : Set (Fin m → X)}
    {S : Finset (Fin m)} {u : S → X} (hu : u ∈ gdeltaProj Q G S) {j : Fin m} (hj : j ∉ S) :
    Q ⊆ gdeltaFiber Q G u j := by
  classical
  intro x hx
  rw [mem_gdeltaFiber_iff, mem_gdeltaProj_iff]
  intro v'
  let v : {i : Fin m // i ∉ S} → Q := fun i ↦
    if hi : i.1 = j then ⟨x, hx⟩
    else v' ⟨i.1, fun hmem ↦ (Finset.mem_insert.mp hmem).elim hi i.2⟩
  have hmerge :
      mergeCoords (insert j S)
        (fun k : ↥(insert j S) ↦
          if hk : k.1 = j then x
          else u ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left hk⟩)
        (fun i ↦ (v' i).1) =
      mergeCoords S u (fun i ↦ (v i).1) := by
    funext i
    by_cases hij : i = j
    · subst hij
      have hins : i ∈ insert i S := Finset.mem_insert_self i S
      rw [mergeCoords_apply_mem (insert i S) _ _ hins, mergeCoords_apply_notMem S _ _ hj]
      simp [v]
    · by_cases hiS : i ∈ S
      · have hins : i ∈ insert j S := Finset.mem_insert_of_mem hiS
        rw [mergeCoords_apply_mem (insert j S) _ _ hins, mergeCoords_apply_mem S _ _ hiS]
        simp [hij]
      · have hnins : i ∉ insert j S := fun hmem ↦ (Finset.mem_insert.mp hmem).elim hij hiS
        rw [mergeCoords_apply_notMem (insert j S) _ _ hnins,
          mergeCoords_apply_notMem S _ _ hiS]
        simp [v, hij]
  rw [hmerge]
  exact hu v

end GDeltaProjections

/-! ### Continuum lower bound on $G \setminus F$ in Polish spaces -/

section ContinuumLowerBound

/-- In a nonempty Polish space where every compact set has empty interior, the difference `G \ F`
of a dense $G_\delta$ set `G` and a $\sigma$-compact set `F` has cardinality at least
$\mathfrak{c}$. -/
theorem continuum_le_mk_diff_isSigmaCompact_of_dense_isGδ {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [Nonempty X] (hno_int : ∀ K : Set X, IsCompact K → interior K = ∅)
    {G F : Set X} (hG : IsGδ G) (hGd : Dense G) (hF : IsSigmaCompact F) :
    Cardinal.continuum ≤ Cardinal.mk ↥(G \ F) := by
  have : SigmaCompactSpace F := isSigmaCompact_iff_sigmaCompactSpace.mp hF
  obtain ⟨K₀, hK₀_comp, hK₀_cov⟩ := SigmaCompactSpace.exists_compact_covering (X := F)
  let K : ℕ → Set X := fun n ↦ Subtype.val '' K₀ n
  have hK_comp : ∀ n, IsCompact (K n) := fun n ↦ (hK₀_comp n).image continuous_subtype_val
  have hK_closed : ∀ n, IsClosed (K n) := fun n ↦ (hK_comp n).isClosed
  have hK_dense : ∀ n, Dense (K n)ᶜ := fun n ↦
    (isClosed_isNowhereDense_iff_compl.mp
      ⟨hK_closed n, (hK_closed n).isNowhereDense_iff.mpr (hno_int (K n) (hK_comp n))⟩).2
  have hF_eq : F = ⋃ n, K n := by
    ext x
    simp only [K, mem_iUnion, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · intro hxF
      have hx_univ : (⟨x, hxF⟩ : F) ∈ ⋃ n, K₀ n := by rw [hK₀_cov]; trivial
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx_univ
      exact ⟨n, hxF, hn⟩
    · rintro ⟨n, hxF, _⟩
      exact hxF
  have hGF_eq : G \ F = G ∩ ⋂ n, (K n)ᶜ := by
    rw [hF_eq, Set.sdiff_eq, compl_iUnion]
  have hcompl_Gδ : IsGδ (⋂ n, (K n)ᶜ) :=
    IsGδ.iInter_of_isOpen fun n ↦ (hK_closed n).isOpen_compl
  have hcompl_dense : Dense (⋂ n, (K n)ᶜ) :=
    dense_iInter_of_isOpen (fun n ↦ (hK_closed n).isOpen_compl) hK_dense
  have hGF_Gδ : IsGδ (G \ F) := by
    rw [hGF_eq]
    exact hG.inter hcompl_Gδ
  have hGF_dense : Dense (G \ F) := by
    rw [hGF_eq]
    exact hGd.inter_of_Gδ hG hcompl_Gδ hcompl_dense
  have : Nonempty ↥(G \ F) := hGF_dense.nonempty.to_subtype
  have : PolishSpace ↥(G \ F) := hGF_Gδ.polishSpace
  have hperf : Perfect (univ : Set ↥(G \ F)) := by
    refine ⟨isClosed_univ, preperfect_iff_nhds.mpr fun y _ U hU ↦ ?_⟩
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU
    obtain ⟨W, hW_nhds, hW_sub⟩ := hU
    obtain ⟨V, hV_sub, hV_open, hyV⟩ := mem_nhds_iff.mp hW_nhds
    have hV_ne : (V \ {y.1}).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hV_eq : V = {y.1} := Subset.antisymm hempty (singleton_subset_iff.mpr hyV)
      have hint_eq : interior ({y.1} : Set X) = {y.1} := (hV_eq ▸ hV_open).interior_eq
      have hint_empty := hno_int {y.1} isCompact_singleton
      rw [hint_eq] at hint_empty
      exact singleton_ne_empty y.1 hint_empty
    obtain ⟨z, hzV_ne, hzGF⟩ :=
      hGF_dense.inter_open_nonempty (V \ {y.1}) (hV_open.sdiff isClosed_singleton) hV_ne
    refine ⟨⟨z, hzGF⟩, ⟨hW_sub (hV_sub hzV_ne.1), mem_univ _⟩, ?_⟩
    intro h_eq
    exact hzV_ne.2 (congrArg Subtype.val h_eq)
  have hle := hperf.continuum_le_mk univ_nonempty
  rwa [Cardinal.mk_univ] at hle

end ContinuumLowerBound

/-! ### Transfinite construction of a Michael concentrated set under
$\mathfrak{b} = \mathfrak{d}$ -/

section MichaelConcentrated

private theorem mk_Iio_toType_lt (α : Cardinal.dominatingNumber.ord.ToType) :
    Cardinal.mk {β : Cardinal.dominatingNumber.ord.ToType // β < α} <
      Cardinal.dominatingNumber := by
  open scoped Ordinal in
  let θ := Cardinal.dominatingNumber.ord
  have hord : (Cardinal.mk θ.ToType).ord = typeLT θ.ToType := by
    rw [Cardinal.mk_ord_toType, Ordinal.type_toType]
  have hlt := Cardinal.mk_Iio_lt α hord
  rwa [Cardinal.mk_ord_toType] at hlt

private theorem mk_Iic_toType_lt (α : Cardinal.dominatingNumber.ord.ToType) :
    Cardinal.mk {β : Cardinal.dominatingNumber.ord.ToType // β ≤ α} <
      Cardinal.dominatingNumber := by
  have hsub : {β : Cardinal.dominatingNumber.ord.ToType // β ≤ α} ≃
      Option {β : Cardinal.dominatingNumber.ord.ToType // β < α} :=
    { toFun := fun β ↦ if h : β.1 = α then none else some ⟨β.1, lt_of_le_of_ne β.2 h⟩
      invFun := fun o ↦ match o with
        | none => ⟨α, le_rfl⟩
        | some β => ⟨β.1, le_of_lt β.2⟩
      left_inv := fun β ↦ by
        by_cases h : β.1 = α
        · simp only [h, ↓reduceDIte]
          exact Subtype.ext h.symm
        · simp [h]
      right_inv := fun o ↦ by
        cases o with
        | none => simp
        | some β => simp [ne_of_lt β.2] }
  have h_aleph0_lt_d : Cardinal.aleph0 < Cardinal.dominatingNumber :=
    Cardinal.aleph0_lt_boundingNumber.trans_le Cardinal.boundingNumber_le_dominatingNumber
  rw [Cardinal.mk_congr hsub, Cardinal.mk_option]
  exact Cardinal.add_lt_of_lt (le_of_lt h_aleph0_lt_d) (mk_Iio_toType_lt α)
    (Cardinal.one_lt_aleph0.trans h_aleph0_lt_d)

private theorem power_nat_le_of_aleph0_le {κ : Cardinal.{0}} (hκ : Cardinal.aleph0 ≤ κ) (n : ℕ) :
    κ ^ n ≤ κ := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_trans (le_of_lt Cardinal.one_lt_aleph0) hκ
  | succ n ih =>
    rw [pow_succ]
    calc κ ^ n * κ ≤ κ * κ := mul_le_mul' ih le_rfl
      _ = κ := Cardinal.mul_eq_self hκ

private def stageFibers {X : Type*} {θ : Ordinal.{0}}
    (Q : Set X) (mSeq : θ.ToType → ℕ) (GSeq : (ξ : θ.ToType) → Set (Fin (mSeq ξ) → X))
    (α : θ.ToType) (prev : ∀ β : θ.ToType, β < α → X) : Set (Set X) :=
  {U : Set X |
    ∃ (ξ : θ.ToType) (_ : ξ < α) (S : Finset (Fin (mSeq ξ))) (j : Fin (mSeq ξ)) (_hj : j ∉ S)
      (u : S → X),
      u ∈ gdeltaProj Q (GSeq ξ) S ∧
      (∀ i : S, ∃ (η : θ.ToType) (hη : η < α), ξ < η ∧ u i = prev η hη) ∧
      U = gdeltaFiber Q (GSeq ξ) u j}

universe u

private theorem mk_stageFibers_lt {X : Type u} (Q : Set X)
    (mSeq : Cardinal.dominatingNumber.ord.ToType → ℕ)
    (GSeq : (ξ : Cardinal.dominatingNumber.ord.ToType) → Set (Fin (mSeq ξ) → X))
    (α : Cardinal.dominatingNumber.ord.ToType)
    (prev : ∀ β : Cardinal.dominatingNumber.ord.ToType, β < α → X) :
    Cardinal.mk.{u} (stageFibers Q mSeq GSeq α prev) <
      Cardinal.lift.{u} Cardinal.dominatingNumber := by
  classical
  let θ := Cardinal.dominatingNumber.ord
  let Iα := {β : θ.ToType // β < α}
  let ι := Σ (ξ : Iα), Σ (S : Finset (Fin (mSeq ξ.1))),
    Σ (_ : {j : Fin (mSeq ξ.1) // j ∉ S}), (S → Iα)
  let Φ : ι → Set X := fun ⟨ξ, S, j, f⟩ ↦
    gdeltaFiber Q (GSeq ξ.1) (fun i ↦ prev (f i).1 (f i).2) j.1
  have hsub : stageFibers Q mSeq GSeq α prev ⊆ range Φ := by
    rintro U ⟨ξ, hξ, S, j, hj, u, _, hu_prev, rfl⟩
    choose η hη _ hu_eq using hu_prev
    refine ⟨⟨⟨ξ, hξ⟩, S, ⟨j, hj⟩, fun i ↦ ⟨η i, hη i⟩⟩, ?_⟩
    have hu_fun : (fun i : S ↦ prev (η i) (hη i)) = u := funext fun i ↦ (hu_eq i).symm
    simp only [Φ, hu_fun]
  have h_aleph0_lt_d : Cardinal.aleph0 < Cardinal.dominatingNumber :=
    Cardinal.aleph0_lt_boundingNumber.trans_le Cardinal.boundingNumber_le_dominatingNumber
  let κ : Cardinal.{0} := max (Cardinal.mk Iα) Cardinal.aleph0
  have hκ_lt : κ < Cardinal.dominatingNumber :=
    max_lt (mk_Iio_toType_lt α) h_aleph0_lt_d
  have hκ_inf : Cardinal.aleph0 ≤ κ := le_max_right _ _
  have hIα_le : Cardinal.mk Iα ≤ κ := le_max_left _ _
  have hfib_le : ∀ ξ : Iα,
      Cardinal.mk (Σ (S : Finset (Fin (mSeq ξ.1))),
        Σ (_ : {j : Fin (mSeq ξ.1) // j ∉ S}), (S → Iα)) ≤ κ := by
    intro ξ
    rw [Cardinal.mk_sigma]
    have hterm : ∀ S : Finset (Fin (mSeq ξ.1)),
        Cardinal.mk (Σ (_ : {j : Fin (mSeq ξ.1) // j ∉ S}), (S → Iα)) ≤ κ := by
      intro S
      rw [Cardinal.mk_sigma, Cardinal.sum_const]
      simp only [Cardinal.lift_id]
      have hpow : Cardinal.mk (S → Iα) ≤ κ := by
        rw [Cardinal.mk_pi]
        calc Cardinal.prod (fun _ : S ↦ Cardinal.mk Iα)
            ≤ Cardinal.prod (fun _ : S ↦ κ) := Cardinal.prod_le_prod _ _ fun _ ↦ hIα_le
          _ = κ ^ (Fintype.card S) := by
            rw [Cardinal.prod_const, Cardinal.mk_fintype]
            simp only [Cardinal.lift_id, Cardinal.power_natCast]
          _ ≤ κ := power_nat_le_of_aleph0_le hκ_inf (Fintype.card S)
      have hj_le : Cardinal.mk {j : Fin (mSeq ξ.1) // j ∉ S} ≤ κ :=
        le_trans (le_of_lt (Cardinal.lt_aleph0_iff_finite.mpr inferInstance)) hκ_inf
      calc Cardinal.mk {j : Fin (mSeq ξ.1) // j ∉ S} * Cardinal.mk (S → Iα)
          ≤ κ * κ := mul_le_mul' hj_le hpow
        _ = κ := Cardinal.mul_eq_self hκ_inf
    have hS_le : Cardinal.mk (Finset (Fin (mSeq ξ.1))) ≤ κ :=
      le_trans (le_of_lt (Cardinal.lt_aleph0_iff_finite.mpr inferInstance)) hκ_inf
    calc Cardinal.sum (fun S : Finset (Fin (mSeq ξ.1)) ↦
          Cardinal.mk (Σ (_ : {j : Fin (mSeq ξ.1) // j ∉ S}), (S → Iα)))
        ≤ Cardinal.sum (fun _ : Finset (Fin (mSeq ξ.1)) ↦ κ) := Cardinal.sum_le_sum _ _ hterm
      _ = Cardinal.mk (Finset (Fin (mSeq ξ.1))) * κ := by
        rw [Cardinal.sum_const]
        simp only [Cardinal.lift_id]
      _ ≤ κ * κ := mul_le_mul' hS_le le_rfl
      _ = κ := Cardinal.mul_eq_self hκ_inf
  have hι_le : Cardinal.mk ι ≤ κ := by
    rw [Cardinal.mk_sigma]
    calc Cardinal.sum (fun ξ : Iα ↦
          Cardinal.mk (Σ (S : Finset (Fin (mSeq ξ.1))),
            Σ (_ : {j : Fin (mSeq ξ.1) // j ∉ S}), (S → Iα)))
        ≤ Cardinal.sum (fun _ : Iα ↦ κ) := Cardinal.sum_le_sum _ _ hfib_le
      _ = Cardinal.mk Iα * κ := by
        rw [Cardinal.sum_const]
        simp only [Cardinal.lift_id]
      _ ≤ κ * κ := mul_le_mul' hIα_le le_rfl
      _ = κ := Cardinal.mul_eq_self hκ_inf
  have hrange_le : Cardinal.mk.{u} (range Φ) ≤ Cardinal.lift.{u} (Cardinal.mk ι) := by
    have h := Cardinal.mk_range_le_lift (f := Φ)
    simpa only [Cardinal.lift_uzero] using h
  calc Cardinal.mk.{u} (stageFibers Q mSeq GSeq α prev)
      ≤ Cardinal.mk.{u} (range Φ) := Cardinal.mk_le_mk_of_subset hsub
    _ ≤ Cardinal.lift.{u} (Cardinal.mk ι) := hrange_le
    _ ≤ Cardinal.lift.{u} κ := Cardinal.lift_le.mpr hι_le
    _ < Cardinal.lift.{u} Cardinal.dominatingNumber := Cardinal.lift_lt.mpr hκ_lt

private theorem exists_stage_point {X : Type u} [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    (hno_int : ∀ K : Set X, IsCompact K → interior K = ∅)
    {Q : Set X} (hQ_cnt : Q.Countable) (hQ_dense : Dense Q)
    (_hbd : Cardinal.boundingNumber = Cardinal.dominatingNumber)
    (FSeq : Cardinal.dominatingNumber.ord.ToType → Set X) (hF : ∀ α, IsSigmaCompact (FSeq α))
    (mSeq : Cardinal.dominatingNumber.ord.ToType → ℕ)
    (GSeq : (ξ : Cardinal.dominatingNumber.ord.ToType) → Set (Fin (mSeq ξ) → X))
    (hG_prop : ∀ ξ, IsGδ (GSeq ξ) ∧ {w : Fin (mSeq ξ) → X | ∀ i, w i ∈ Q} ⊆ GSeq ξ)
    (hG_univ : ∀ (m : ℕ) (_hm1 : 1 ≤ m) (ℋ : Set (Set (Fin m → X))),
      (∀ U ∈ ℋ, IsGδ U ∧ {w | ∀ i, w i ∈ Q} ⊆ U) →
      Cardinal.mk ℋ < Cardinal.lift.{u} Cardinal.dominatingNumber →
      ∃ (ξ : Cardinal.dominatingNumber.ord.ToType) (hm : mSeq ξ = m),
        (fun w : Fin m → X ↦ fun i : Fin (mSeq ξ) ↦ w (Fin.cast hm i)) ⁻¹' GSeq ξ ⊆ ⋂₀ ℋ)
    (α : Cardinal.dominatingNumber.ord.ToType)
    (prev : ∀ β : Cardinal.dominatingNumber.ord.ToType, β < α → X) :
    ∃ y : X, y ∉ Q ∧ y ∉ FSeq α ∧
      (∀ (β : Cardinal.dominatingNumber.ord.ToType) (hβα : β < α), prev β hβα ≠ y) ∧
      ∀ U ∈ stageFibers Q mSeq GSeq α prev, y ∈ U := by
  let θ := Cardinal.dominatingNumber.ord
  let ℋ₀ := stageFibers Q mSeq GSeq α prev
  let toPi1 : X → (Fin 1 → X) := fun x _ ↦ x
  let fromPi1 : (Fin 1 → X) → X := fun w ↦ w 0
  let ℋ : Set (Set (Fin 1 → X)) := (fun U : Set X ↦ fromPi1 ⁻¹' U) '' ℋ₀
  have hℋ_prop : ∀ V ∈ ℋ, IsGδ V ∧ {w : Fin 1 → X | ∀ i, w i ∈ Q} ⊆ V := by
    rintro _ ⟨U, ⟨ξ, _, S, j, hj, u, hu_proj, _, rfl⟩, rfl⟩
    refine ⟨(isGδ_gdeltaFiber hQ_cnt (hG_prop ξ).1 u j).preimage (continuous_apply 0), ?_⟩
    intro w hw
    exact subset_gdeltaFiber hu_proj hj (hw 0)
  have hℋ_mk : Cardinal.mk ℋ < Cardinal.lift.{u} Cardinal.dominatingNumber :=
    Cardinal.mk_image_le.trans_lt (mk_stageFibers_lt Q mSeq GSeq α prev)
  obtain ⟨ξ₀, hm₀, hξ₀_sub⟩ := hG_univ 1 le_rfl ℋ hℋ_prop hℋ_mk
  let Gα : Set X := (fun x : X ↦ fun _ : Fin (mSeq ξ₀) ↦ x) ⁻¹' GSeq ξ₀
  have hGα_Gδ : IsGδ Gα :=
    (hG_prop ξ₀).1.preimage (continuous_pi fun _ ↦ continuous_id)
  have hQ_Gα : Q ⊆ Gα := fun q hq ↦ (hG_prop ξ₀).2 fun _ ↦ hq
  have hGα_dense : Dense Gα := hQ_dense.mono hQ_Gα
  have hGα_sub : Gα ⊆ ⋂₀ ℋ₀ := by
    intro y hy U hU
    have hw_mem : toPi1 y ∈ (fun w : Fin 1 → X ↦ fun i : Fin (mSeq ξ₀) ↦ w (Fin.cast hm₀ i)) ⁻¹'
        GSeq ξ₀ := hy
    have hw_sInter : toPi1 y ∈ ⋂₀ ℋ := hξ₀_sub hw_mem
    exact hw_sInter (fromPi1 ⁻¹' U) ⟨U, hU, rfl⟩
  have hQ_sigma : IsSigmaCompact Q := by
    rw [← Set.biUnion_of_singleton Q]
    exact isSigmaCompact_biUnion hQ_cnt fun _ _ ↦ isCompact_singleton.isSigmaCompact
  have hFQ_sigma : IsSigmaCompact (FSeq α ∪ Q) := by
    let B : Bool → Set X := fun b ↦ bif b then FSeq α else Q
    have hU : FSeq α ∪ Q = ⋃ b, B b := by
      ext z
      simp [B, Bool.exists_bool, or_comm]
    rw [hU]
    exact isSigmaCompact_iUnion B fun b ↦ by cases b <;> simp [B, hF α, hQ_sigma]
  have hcont_le : Cardinal.continuum ≤ Cardinal.mk ↥(Gα \ (FSeq α ∪ Q)) :=
    continuum_le_mk_diff_isSigmaCompact_of_dense_isGδ hno_int hGα_Gδ hGα_dense hFQ_sigma
  let prevSet : Set X := Set.range (fun β : {β : θ.ToType // β < α} ↦ prev β.1 β.2)
  have hprev_range :
      Cardinal.mk prevSet ≤ Cardinal.lift.{u} (Cardinal.mk {β : θ.ToType // β < α}) := by
    have h := Cardinal.mk_range_le_lift (f := fun β : {β : θ.ToType // β < α} ↦ prev β.1 β.2)
    simpa only [Cardinal.lift_uzero] using h
  have hprev_lt : Cardinal.mk prevSet < Cardinal.continuum := by
    calc Cardinal.mk prevSet
        ≤ Cardinal.lift.{u} (Cardinal.mk {β : θ.ToType // β < α}) := hprev_range
      _ < Cardinal.lift.{u} Cardinal.dominatingNumber :=
        Cardinal.lift_lt.mpr (mk_Iio_toType_lt α)
      _ ≤ Cardinal.lift.{u} Cardinal.continuum :=
        Cardinal.lift_le.mpr Cardinal.dominatingNumber_le_continuum
      _ = Cardinal.continuum := Cardinal.lift_continuum
  have hnot_sub : ¬ (Gα \ (FSeq α ∪ Q)) ⊆ prevSet := by
    intro hsub
    exact not_lt_of_ge hcont_le ((Cardinal.mk_le_mk_of_subset hsub).trans_lt hprev_lt)
  obtain ⟨y, hy_diff, hy_nprev⟩ := Set.not_subset.mp hnot_sub
  refine ⟨y, fun hyQ ↦ hy_diff.2 (Or.inr hyQ), fun hyF ↦ hy_diff.2 (Or.inl hyF), ?_, ?_⟩
  · intro β hβα h_eq
    exact hy_nprev ⟨⟨β, hβα⟩, h_eq⟩
  · intro U hU
    exact hGα_sub hy_diff.1 U hU

private theorem gdeltaProj_congr {X : Type*} {m : ℕ} {Q : Set X} {G : Set (Fin m → X)}
    {S₁ S₂ : Finset (Fin m)} (hS : S₁ = S₂) {w₁ : S₁ → X} {w₂ : S₂ → X}
    (hw : ∀ i : S₁, w₁ i = w₂ ⟨i.1, hS ▸ i.2⟩) :
    w₁ ∈ gdeltaProj Q G S₁ ↔ w₂ ∈ gdeltaProj Q G S₂ := by
  subst hS
  have heq : w₁ = w₂ := funext fun i ↦ hw i
  rw [heq]

private theorem mem_gdeltaProj_of_stage {X : Type u}
    {mSeq : Cardinal.dominatingNumber.ord.ToType → ℕ}
    {Q : Set X} {GSeq : (ξ : Cardinal.dominatingNumber.ord.ToType) → Set (Fin (mSeq ξ) → X)}
    (hQ_sub : ∀ ξ, {w : Fin (mSeq ξ) → X | ∀ i, w i ∈ Q} ⊆ GSeq ξ)
    {x : Cardinal.dominatingNumber.ord.ToType → X}
    (hx_fiber : ∀ (α : Cardinal.dominatingNumber.ord.ToType) (U : Set X),
      U ∈ stageFibers Q mSeq GSeq α (fun β _ ↦ x β) → x α ∈ U) :
    ∀ (α ξ : Cardinal.dominatingNumber.ord.ToType), ξ < α →
      ∀ (S : Finset (Fin (mSeq ξ))) (w : S → X),
        Function.Injective w →
        (∀ i : S, ∃ η : Cardinal.dominatingNumber.ord.ToType, ξ < η ∧ η ≤ α ∧ w i = x η) →
        w ∈ gdeltaProj Q (GSeq ξ) S := by
  intro α
  refine WellFounded.induction wellFounded_lt α
    (C := fun α ↦ ∀ (ξ : Cardinal.dominatingNumber.ord.ToType), ξ < α →
      ∀ (S : Finset (Fin (mSeq ξ))) (w : S → X),
        Function.Injective w →
        (∀ i : S, ∃ η : Cardinal.dominatingNumber.ord.ToType, ξ < η ∧ η ≤ α ∧ w i = x η) →
        w ∈ gdeltaProj Q (GSeq ξ) S)
    fun α ih ↦ ?_
  intro ξ hξα S w hwinj hw_stage
  by_cases hlt_all : ∀ i : S, ∃ η : Cardinal.dominatingNumber.ord.ToType,
      ξ < η ∧ η < α ∧ w i = x η
  · rcases S.eq_empty_or_nonempty with rfl | hSne
    · refine subset_gdeltaProj (hQ_sub ξ) ∅ fun i ↦ ?_
      exact False.elim (Finset.notMem_empty i.1 i.2)
    · choose η hξη hηα hw_eq using hlt_all
      let T : Finset Cardinal.dominatingNumber.ord.ToType := S.attach.image η
      have hT_ne : T.Nonempty := by
        obtain ⟨i₀, hi₀⟩ := hSne
        exact ⟨η ⟨i₀, hi₀⟩, Finset.mem_image.mpr ⟨⟨i₀, hi₀⟩, Finset.mem_attach _ _, rfl⟩⟩
      let β := T.max' hT_ne
      have hβ_lt : β < α := by
        obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp (Finset.max'_mem T hT_ne)
        change T.max' hT_ne < α
        rw [← hi_eq]
        exact hηα i
      have hξβ : ξ < β := by
        obtain ⟨i₀, hi₀⟩ := hSne
        have hmem : η ⟨i₀, hi₀⟩ ∈ T :=
          Finset.mem_image.mpr ⟨⟨i₀, hi₀⟩, Finset.mem_attach _ _, rfl⟩
        exact lt_of_lt_of_le (hξη ⟨i₀, hi₀⟩) (Finset.le_max' T _ hmem)
      refine ih β hβ_lt ξ hξβ S w hwinj fun i ↦ ?_
      have hmem : η i ∈ T := Finset.mem_image.mpr ⟨i, Finset.mem_attach _ _, rfl⟩
      exact ⟨η i, hξη i, Finset.le_max' T _ hmem, hw_eq i⟩
  · push Not at hlt_all
    obtain ⟨i₀, hi₀⟩ := hlt_all
    obtain ⟨η₀, hξη₀, hη₀_le, hw_i₀⟩ := hw_stage i₀
    have hη₀_eq : η₀ = α := le_antisymm hη₀_le (le_of_not_gt fun hlt ↦ hi₀ η₀ hξη₀ hlt hw_i₀)
    have hw_i₀_α : w i₀ = x α := by rw [hw_i₀, hη₀_eq]
    let j : Fin (mSeq ξ) := i₀.1
    let S' : Finset (Fin (mSeq ξ)) := S.erase j
    have hjS' : j ∉ S' := Finset.notMem_erase j S
    let u : S' → X := fun k ↦ w ⟨k.1, Finset.mem_of_mem_erase k.2⟩
    have hu_inj : Function.Injective u := by
      intro k₁ k₂ h_eq
      have hval : (⟨k₁.1, Finset.mem_of_mem_erase k₁.2⟩ : S) =
          ⟨k₂.1, Finset.mem_of_mem_erase k₂.2⟩ := hwinj h_eq
      exact Subtype.ext (congrArg (Subtype.val : S → Fin (mSeq ξ)) hval)
    have hu_lt : ∀ k : S', ∃ η : Cardinal.dominatingNumber.ord.ToType,
        ξ < η ∧ η < α ∧ u k = x η := by
      intro k
      obtain ⟨η, hξη, hη_le, hw_k⟩ := hw_stage ⟨k.1, Finset.mem_of_mem_erase k.2⟩
      refine ⟨η, hξη, lt_of_le_of_ne hη_le fun hη_eq ↦ ?_, hw_k⟩
      have h_eq : w ⟨k.1, Finset.mem_of_mem_erase k.2⟩ = w i₀ := by
        rw [hw_k, hη_eq, hw_i₀_α]
      exact (Finset.ne_of_mem_erase k.2) (congrArg Subtype.val (hwinj h_eq))
    have hu_proj : u ∈ gdeltaProj Q (GSeq ξ) S' := by
      rcases S'.eq_empty_or_nonempty with hS'_empty | hS'_ne
      · refine subset_gdeltaProj (hQ_sub ξ) S' fun k ↦ ?_
        have hk_empty : k.1 ∈ (∅ : Finset (Fin (mSeq ξ))) := hS'_empty ▸ k.2
        exact False.elim (Finset.notMem_empty k.1 hk_empty)
      · choose η hξη hηα hu_eq using hu_lt
        let T : Finset Cardinal.dominatingNumber.ord.ToType := S'.attach.image η
        have hT_ne : T.Nonempty := by
          obtain ⟨k₀, hk₀⟩ := hS'_ne
          exact ⟨η ⟨k₀, hk₀⟩, Finset.mem_image.mpr ⟨⟨k₀, hk₀⟩, Finset.mem_attach _ _, rfl⟩⟩
        let β := T.max' hT_ne
        have hβ_lt : β < α := by
          obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.mp (Finset.max'_mem T hT_ne)
          change T.max' hT_ne < α
          rw [← hk_eq]
          exact hηα k
        have hξβ : ξ < β := by
          obtain ⟨k₀, hk₀⟩ := hS'_ne
          have hmem : η ⟨k₀, hk₀⟩ ∈ T :=
            Finset.mem_image.mpr ⟨⟨k₀, hk₀⟩, Finset.mem_attach _ _, rfl⟩
          exact lt_of_lt_of_le (hξη ⟨k₀, hk₀⟩) (Finset.le_max' T _ hmem)
        refine ih β hβ_lt ξ hξβ S' u hu_inj fun k ↦ ?_
        have hmem : η k ∈ T := Finset.mem_image.mpr ⟨k, Finset.mem_attach _ _, rfl⟩
        exact ⟨η k, hξη k, Finset.le_max' T _ hmem, hu_eq k⟩
    have hfiber_mem : gdeltaFiber Q (GSeq ξ) u j ∈
        stageFibers Q mSeq GSeq α (fun β _ ↦ x β) := by
      refine ⟨ξ, hξα, S', j, hjS', u, hu_proj, fun k ↦ ?_, rfl⟩
      obtain ⟨η, hξη, hηα, hu_eq⟩ := hu_lt k
      exact ⟨η, hηα, hξη, hu_eq⟩
    have hxα_mem : x α ∈ gdeltaFiber Q (GSeq ξ) u j := hx_fiber α _ hfiber_mem
    rw [mem_gdeltaFiber_iff] at hxα_mem
    have hins_eq : insert j S' = S := Finset.insert_erase i₀.2
    refine (gdeltaProj_congr hins_eq fun k ↦ ?_).mp hxα_mem
    by_cases hk : k.1 = j
    · simp only [hk, ↓reduceDIte]
      have hj_i₀ : (⟨j, i₀.2⟩ : S) = i₀ := Subtype.ext rfl
      rw [hj_i₀, hw_i₀_α]
    · simp only [hk, ↓reduceDIte, u]

/-- Under $\mathfrak{b} = \mathfrak{d}$, in any nonempty Polish space `X` where every compact set
has empty interior and `Q` is countable dense, there exists a $\mathfrak{d}$-indexed injective
family `x : Cardinal.dominatingNumber.ord.ToType → X` outside `Q` avoiding each $\sigma$-compact set
`FSeq α` such that $B = \mathrm{range}(x)$ is disjoint from `Q`, not contained in any `FSeq α`, and
$M = Q \cup B$ has the Michael concentration property for every finite power $M^m$ ($m \ge 0$). -/
theorem exists_michael_concentrated_set {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [Nonempty X]
    (hno_int : ∀ K : Set X, IsCompact K → interior K = ∅)
    {Q : Set X} (hQ_cnt : Q.Countable) (hQ_dense : Dense Q)
    (hbd : Cardinal.boundingNumber = Cardinal.dominatingNumber)
    (FSeq : Cardinal.dominatingNumber.ord.ToType → Set X) (hF : ∀ α, IsSigmaCompact (FSeq α))
    (mSeq : Cardinal.dominatingNumber.ord.ToType → ℕ)
    (GSeq : (ξ : Cardinal.dominatingNumber.ord.ToType) → Set (Fin (mSeq ξ) → X))
    (hG_prop : ∀ ξ, IsGδ (GSeq ξ) ∧ {w : Fin (mSeq ξ) → X | ∀ i, w i ∈ Q} ⊆ GSeq ξ)
    (hG_univ : ∀ (m : ℕ) (_hm1 : 1 ≤ m) (ℋ : Set (Set (Fin m → X))),
      (∀ U ∈ ℋ, IsGδ U ∧ {w | ∀ i, w i ∈ Q} ⊆ U) →
      Cardinal.mk ℋ < Cardinal.lift.{u} Cardinal.dominatingNumber →
      ∃ (ξ : Cardinal.dominatingNumber.ord.ToType) (hm : mSeq ξ = m),
        (fun w : Fin m → X ↦ fun i : Fin (mSeq ξ) ↦ w (Fin.cast hm i)) ⁻¹' GSeq ξ ⊆ ⋂₀ ℋ) :
    ∃ x : Cardinal.dominatingNumber.ord.ToType → X,
      Function.Injective x ∧
      (∀ α, x α ∉ Q) ∧
      (∀ α, x α ∉ FSeq α) ∧
      (∀ (α ξ : Cardinal.dominatingNumber.ord.ToType), ξ < α →
        ∀ (S : Finset (Fin (mSeq ξ))) (w : S → X),
          Function.Injective w →
          (∀ i : S, ∃ η : Cardinal.dominatingNumber.ord.ToType, ξ < η ∧ η ≤ α ∧ w i = x η) →
          w ∈ gdeltaProj Q (GSeq ξ) S) ∧
      let B := Set.range x
      let M := Q ∪ B
      Disjoint Q B ∧
      (∀ α, ¬ B ⊆ FSeq α) ∧
      ∀ (m : ℕ) (ℋ : Set (Set (Fin m → X))),
        (∀ U ∈ ℋ, IsGδ U ∧ {w | ∀ i, w i ∈ Q} ⊆ U) →
        Cardinal.mk ℋ < Cardinal.lift.{u} Cardinal.dominatingNumber →
        ∃ (ι : Type) (P : ι → Set (Fin m → X)),
          Cardinal.mk ι < Cardinal.dominatingNumber ∧
          (Set.pi univ fun _ : Fin m ↦ M) \ ⋂₀ ℋ ⊆ ⋃ i, P i ∧
          ∀ i : ι, ∃ (k : Fin m) (c : M), P i = {w : Fin m → X | w k = c.1} := by
  classical
  let θ := Cardinal.dominatingNumber.ord
  have hstep := exists_stage_point hno_int hQ_cnt hQ_dense hbd FSeq hF mSeq GSeq hG_prop hG_univ
  let x : θ.ToType → X :=
    WellFounded.fix wellFounded_lt fun α prev ↦ Classical.choose (hstep α prev)
  have hx_spec : ∀ α : θ.ToType,
      x α ∉ Q ∧ x α ∉ FSeq α ∧
      (∀ (β : θ.ToType) (hβα : β < α), x β ≠ x α) ∧
      ∀ U ∈ stageFibers Q mSeq GSeq α (fun β _ ↦ x β), x α ∈ U := by
    intro α
    have hfix : x α = Classical.choose (hstep α fun β _ ↦ x β) :=
      WellFounded.fix_eq wellFounded_lt _ α
    rw [hfix]
    exact Classical.choose_spec (hstep α fun β _ ↦ x β)
  have hx_inj : Function.Injective x := by
    intro α β h_eq
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exact False.elim ((hx_spec β).2.2.1 α hlt h_eq)
    · rfl
    · exact False.elim ((hx_spec α).2.2.1 β hgt h_eq.symm)
  have hx_notQ : ∀ α, x α ∉ Q := fun α ↦ (hx_spec α).1
  have hx_notF : ∀ α, x α ∉ FSeq α := fun α ↦ (hx_spec α).2.1
  have hx_proj := mem_gdeltaProj_of_stage (fun ξ ↦ (hG_prop ξ).2)
    fun α U hU ↦ (hx_spec α).2.2.2 U hU
  refine ⟨x, hx_inj, hx_notQ, hx_notF, hx_proj, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr ?_
    rintro _ hq ⟨α, rfl⟩
    exact hx_notQ α hq
  · intro α hsub
    exact hx_notF α (hsub ⟨α, rfl⟩)
  · intro m ℋ hℋ_prop hℋ_mk
    let B : Set X := Set.range x
    let M : Set X := Q ∪ B
    have h_aleph0_lt_d : Cardinal.aleph0 < Cardinal.dominatingNumber :=
      hbd ▸ Cardinal.aleph0_lt_boundingNumber
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · refine ⟨Empty, Empty.elim, ?_, ?_, fun i ↦ Empty.elim i⟩
      · exact (Cardinal.lt_aleph0_iff_finite.mpr inferInstance).trans h_aleph0_lt_d
      · intro w ⟨_, hw_not_sInter⟩
        exfalso
        exact hw_not_sInter fun U hU ↦ (hℋ_prop U hU).2 fun i ↦ i.elim0
    · let Idx := Σ (r : {r : ℕ // 1 ≤ r ∧ r ≤ m}), {π : Fin m → Fin r.1 // Function.Surjective π}
      have hFinIdx : Finite Idx := by
        refine Finite.of_injective
          (fun σ : Idx ↦ ((⟨σ.1.1, Nat.lt_succ_of_le σ.1.2.2⟩ : Fin (m + 1)),
            fun k : Fin m ↦ (⟨(σ.2.1 k).1,
              Nat.lt_succ_of_le (le_trans (σ.2.1 k).2.le σ.1.2.2)⟩ : Fin (m + 1)))) ?_
        rintro ⟨⟨r₁, hr₁⟩, ⟨π₁, hπ₁⟩⟩ ⟨⟨r₂, hr₂⟩, ⟨π₂, hπ₂⟩⟩ h
        have hr : r₁ = r₂ := congrArg Fin.val (Prod.mk.inj h).1
        subst hr
        have hπ : π₁ = π₂ := funext fun k ↦
          Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) (congrFun (Prod.mk.inj h).2 k))
        subst hπ
        rfl
      let instFintypeIdx : Fintype Idx := @Fintype.ofFinite Idx hFinIdx
      let univIdx : Finset Idx := @Finset.univ Idx instFintypeIdx
      have hIdx_ne : Nonempty Idx :=
        ⟨⟨⟨m, ⟨hm_pos, le_rfl⟩⟩, ⟨id, Function.surjective_id⟩⟩⟩
      let pullback (σ : Idx) (U : Set (Fin m → X)) : Set (Fin σ.1.1 → X) :=
        (fun y : Fin σ.1.1 → X ↦ fun k : Fin m ↦ y (σ.2.1 k)) ⁻¹' U
      let ℋσ (σ : Idx) : Set (Set (Fin σ.1.1 → X)) := pullback σ '' ℋ
      have hσ_ex : ∀ σ : Idx, ∃ (ξ : θ.ToType) (hm : mSeq ξ = σ.1.1),
          (fun y : Fin σ.1.1 → X ↦ fun i : Fin (mSeq ξ) ↦ y (Fin.cast hm i)) ⁻¹' GSeq ξ ⊆
            ⋂₀ ℋσ σ :=
        fun σ ↦ hG_univ σ.1.1 σ.1.2.1 (ℋσ σ)
          (by
            rintro _ ⟨U, hU, rfl⟩
            exact ⟨(hℋ_prop U hU).1.preimage (continuous_pi fun k ↦ continuous_apply (σ.2.1 k)),
              fun y hy ↦ (hℋ_prop U hU).2 fun k ↦ hy (σ.2.1 k)⟩)
          (Cardinal.mk_image_le.trans_lt hℋ_mk)
      choose ξσ hmσ hξσ_sub using hσ_ex
      let Tξ : Finset θ.ToType := univIdx.image ξσ
      have hTξ_ne : Tξ.Nonempty := by
        obtain ⟨σ₀⟩ := hIdx_ne
        exact ⟨ξσ σ₀, Finset.mem_image_of_mem _ (@Finset.mem_univ Idx instFintypeIdx σ₀)⟩
      let ξStar : θ.ToType := Tξ.max' hTξ_ne
      have hξσ_le : ∀ σ : Idx, ξσ σ ≤ ξStar := fun σ ↦
        Finset.le_max' Tξ _ (Finset.mem_image_of_mem _ (@Finset.mem_univ Idx instFintypeIdx σ))
      let ι : Type := Fin m × {η : θ.ToType // η ≤ ξStar}
      let P : ι → Set (Fin m → X) := fun ⟨k, η⟩ ↦ {w : Fin m → X | w k = x η.1}
      have hι_mk : Cardinal.mk ι < Cardinal.dominatingNumber := by
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.mul_lt_of_lt (le_of_lt h_aleph0_lt_d)
          ((Cardinal.lt_aleph0_iff_finite.mpr inferInstance).trans h_aleph0_lt_d)
          (mk_Iic_toType_lt ξStar)
      refine ⟨ι, P, hι_mk, ?_, ?_⟩
      · intro w ⟨hwM, hw_not_sInter⟩
        by_cases h_le_ξStar : ∃ (k : Fin m) (η : θ.ToType), η ≤ ξStar ∧ w k = x η
        · obtain ⟨k, η, hη_le, hwk⟩ := h_le_ξStar
          exact mem_iUnion.mpr ⟨⟨k, ⟨η, hη_le⟩⟩, hwk⟩
        · push Not at h_le_ξStar
          exfalso
          let wM : Fin m → M := fun k ↦ ⟨w k, hwM k trivial⟩
          let R : Finset M := Finset.univ.image wM
          have hR_ne : R.Nonempty := by
            let k₀ : Fin m := ⟨0, hm_pos⟩
            exact ⟨wM k₀, Finset.mem_image_of_mem _ (Finset.mem_univ k₀)⟩
          let r : ℕ := R.card
          have hr1 : 1 ≤ r := Finset.one_le_card.mpr hR_ne
          have hrm : r ≤ m := by
            calc R.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
              _ = m := Finset.card_fin m
          let e : R ≃ Fin r := R.equivFin
          let π : Fin m → Fin r := fun k ↦
            e ⟨wM k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
          have hπ_surj : Function.Surjective π := by
            intro a
            obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (e.symm a).2
            refine ⟨k, ?_⟩
            have hsub : (⟨wM k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩ : R) = e.symm a :=
              Subtype.ext hk
            simp only [π, hsub, Equiv.apply_symm_apply]
          let y : Fin r → X := fun a ↦ (e.symm a).1.1
          have hy_inj : Function.Injective y := by
            intro a b hab
            exact e.symm.injective (Subtype.ext (Subtype.ext hab))
          have hyM : ∀ a : Fin r, y a ∈ M := fun a ↦ (e.symm a).1.2
          have hyπ : ∀ k : Fin m, y (π k) = w k := by
            intro k
            simp only [y, π, Equiv.symm_apply_apply]
            rfl
          let σ : Idx := ⟨⟨r, ⟨hr1, hrm⟩⟩, ⟨π, hπ_surj⟩⟩
          have hy_not_G :
              (fun i : Fin (mSeq (ξσ σ)) ↦ y (Fin.cast (hmσ σ) i)) ∉ GSeq (ξσ σ) := by
            intro hyG
            have hy_sInter : y ∈ ⋂₀ ℋσ σ := hξσ_sub σ hyG
            apply hw_not_sInter
            intro U hU
            have hyU : y ∈ pullback σ U := hy_sInter (pullback σ U) ⟨U, hU, rfl⟩
            have hw_eq_yπ : w = fun k : Fin m ↦ y (σ.2.1 k) := funext fun k ↦ (hyπ k).symm
            rw [hw_eq_yπ]
            exact hyU
          let S : Finset (Fin r) := Finset.univ.filter (fun a ↦ y a ∉ Q)
          have hS_ex : ∀ a : S, ∃ η : θ.ToType, ξσ σ < η ∧ y a = x η := by
            intro a
            have ha_notQ : y a.1 ∉ Q := (Finset.mem_filter.mp a.2).2
            obtain ⟨η, hη⟩ := (hyM a.1).resolve_left ha_notQ
            obtain ⟨k, hk⟩ := hπ_surj a.1
            have hwk : w k = x η := by rw [← hyπ k, hk, hη]
            have hgt : ξStar < η := lt_of_not_ge fun hle ↦ h_le_ξStar k η hle hwk
            exact ⟨η, lt_of_le_of_lt (hξσ_le σ) hgt, hη.symm⟩
          let castEmb : Fin r ↪ Fin (mSeq (ξσ σ)) :=
            ⟨Fin.cast (hmσ σ).symm, fun a b h ↦ by
              have hval : (Fin.cast (hmσ σ).symm a).val = (Fin.cast (hmσ σ).symm b).val :=
                congrArg Fin.val h
              exact Fin.ext hval⟩
          let S' : Finset (Fin (mSeq (ξσ σ))) := S.map castEmb
          have hS'_ne : S'.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hS_empty : S = ∅ := by
              ext a
              simp only [Finset.notMem_empty, iff_false]
              intro haS
              have hmem : castEmb a ∈ S' := Finset.mem_map.mpr ⟨a, haS, rfl⟩
              rw [hempty] at hmem
              exact Finset.notMem_empty _ hmem
            have hallQ : ∀ i : Fin (mSeq (ξσ σ)), y (Fin.cast (hmσ σ) i) ∈ Q := by
              intro i
              by_contra hnotQ
              have hmemS : Fin.cast (hmσ σ) i ∈ S :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotQ⟩
              rw [hS_empty] at hmemS
              exact Finset.notMem_empty _ hmemS
            exact hy_not_G ((hG_prop (ξσ σ)).2 hallQ)
          let u' : S' → X := fun i ↦ y (Fin.cast (hmσ σ) i.1)
          have hu'_inj : Function.Injective u' := by
            intro i₁ i₂ h_eq
            have hcast_eq : Fin.cast (hmσ σ) i₁.1 = Fin.cast (hmσ σ) i₂.1 := hy_inj h_eq
            have hval : (Fin.cast (hmσ σ) i₁.1).val = (Fin.cast (hmσ σ) i₂.1).val :=
              congrArg Fin.val hcast_eq
            exact Subtype.ext (Fin.ext hval)
          have hu'_ex : ∀ i : S', ∃ η : θ.ToType, ξσ σ < η ∧ u' i = x η := by
            intro i
            obtain ⟨a, haS, ha_eq⟩ := Finset.mem_map.mp i.2
            obtain ⟨η, hξη, hya⟩ := hS_ex ⟨a, haS⟩
            refine ⟨η, hξη, ?_⟩
            have hval : (Fin.cast (hmσ σ) i.1).val = a.val := by
              have hv : (castEmb a).val = i.1.val := congrArg Fin.val ha_eq
              exact hv.symm
            have hcast : Fin.cast (hmσ σ) i.1 = a := Fin.ext hval
            simp only [u', hcast, hya]
          choose η' hξση' hu'_eq using hu'_ex
          let T : Finset θ.ToType := S'.attach.image η'
          have hT_ne : T.Nonempty := by
            obtain ⟨i₀, hi₀⟩ := hS'_ne
            exact ⟨η' ⟨i₀, hi₀⟩, Finset.mem_image.mpr ⟨⟨i₀, hi₀⟩, Finset.mem_attach _ _, rfl⟩⟩
          let α := T.max' hT_ne
          have hξσα : ξσ σ < α := by
            obtain ⟨i₀, hi₀⟩ := hS'_ne
            have hmem : η' ⟨i₀, hi₀⟩ ∈ T :=
              Finset.mem_image.mpr ⟨⟨i₀, hi₀⟩, Finset.mem_attach _ _, rfl⟩
            exact lt_of_lt_of_le (hξση' ⟨i₀, hi₀⟩) (Finset.le_max' T _ hmem)
          have hu'_proj : u' ∈ gdeltaProj Q (GSeq (ξσ σ)) S' := by
            refine hx_proj α (ξσ σ) hξσα S' u' hu'_inj fun i ↦ ?_
            have hmem : η' i ∈ T := Finset.mem_image.mpr ⟨i, Finset.mem_attach _ _, rfl⟩
            exact ⟨η' i, hξση' i, Finset.le_max' T _ hmem, hu'_eq i⟩
          let v' : {i : Fin (mSeq (ξσ σ)) // i ∉ S'} → Q := fun i ↦
            ⟨y (Fin.cast (hmσ σ) i.1), by
              by_contra hnotQ
              have hmemS : Fin.cast (hmσ σ) i.1 ∈ S :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotQ⟩
              have hmemS' : i.1 ∈ S' :=
                Finset.mem_map.mpr ⟨Fin.cast (hmσ σ) i.1, hmemS, Fin.ext rfl⟩
              exact i.2 hmemS'⟩
          have hmerge_eq : mergeCoords S' u' (fun i ↦ (v' i).1) =
              fun i : Fin (mSeq (ξσ σ)) ↦ y (Fin.cast (hmσ σ) i) := by
            funext i
            by_cases hi : i ∈ S'
            · rw [mergeCoords_apply_mem S' u' _ hi]
            · rw [mergeCoords_apply_notMem S' u' _ hi]
          have hmemG := hu'_proj v'
          rw [hmerge_eq] at hmemG
          exact hy_not_G hmemG
      · rintro ⟨k, η⟩
        exact ⟨k, ⟨x η.1, Or.inr ⟨η.1, rfl⟩⟩, rfl⟩

end MichaelConcentrated

end Papers.arxiv_2305_10797
