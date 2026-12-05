module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gonzalo Contreras-Aso, Cristian Pérez-Corral, and Miguel Romance, "Uplifting edges in higher order
networks: spectral centralities for non-uniform hypergraphs", arXiv:2310.20335,
https://arxiv.org/abs/2310.20335 (published in AIMS Mathematics, DOI 10.3934/math.20241539).
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import PaperLib.LinearAlgebra.NonnegativeTensor.ZEigenvalue

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.Positivity

/-!
# The Uplift Operation, Uplifted Tensor, and Strong Connectedness

Formalizes the analytical uplift framework of Section 3
(`analytical.tex`) of Contreras-Aso, Pérez-Corral, and Romance
(*Uplifting edges in higher order networks: spectral centralities for non-uniform hypergraphs*,
`arXiv:2310.20335`):

* **Uplifted Hypergraph (`Hypergraph.upliftEdge`, `Hypergraph.upliftEdges`,
  `Hypergraph.upliftSupport`)**: given a hypergraph `H` on `V` and target order `m`, adjoins the
  auxiliary vertex `none : Option V` (denoted `★`) with multiplicity `m - #e` to each hyperedge
  `e ∈ H.edgeFinset` (of size `≤ m`), forming a multiset `m`-uniform hypergraph on `Option V`.
* **Uplifted Tensor (`Hypergraph.upliftWeight`, `Hypergraph.upliftedTensor`)**: assigns to every
  multi-index `t : Fin m → Option V` the combinatorial uplift weight (`1` if `t` permutes an
  `m`-edge of `H`, `m⋆ * (m - m⋆)! / m!` if `t` permutes an uplifted hyperedge with `m⋆` copies of
  `★`, and `0` otherwise), together with symmetry, entrywise nonnegativity, and verification of the
  Figure 1 example weights (`1` and `1/3`).
* **Strong Connectedness and Weak Irreducibility (`Hypergraph.isConnected_upliftSupport`,
  `Hypergraph.isWeaklyIrreducible_upliftedTensor`,
  `Hypergraph.isIrreducible_collapseMatrix_upliftedTensor`)**: proves Lemma 3.4
  (`\label{lem:uplifted-connected}`) that uplifting a strongly connected hypergraph `H` with
  maximum hyperedge size `M < m` (and more generally whenever `H` contains at least one nonempty
  edge of size `< m`, including the non-uniform `m = M` case) produces a strongly connected
  uplifted hypergraph and a weakly irreducible uplifted tensor.

## Main declarations

* `Hypergraph.upliftEdge`, `Hypergraph.card_upliftEdge`, `Hypergraph.upliftEdges`,
  `Hypergraph.upliftSupport`: multiset uplifted hyperedges and underlying set hypergraph on
  `Option V`.
* `Hypergraph.upliftWeight`, `Hypergraph.upliftWeight_pos`, `Hypergraph.upliftedTensor`,
  `Hypergraph.isSymmetric_upliftedTensor`, `Hypergraph.isNonneg_upliftedTensor`,
  `Hypergraph.upliftedTensor_eq_upliftWeight`: combinatorial uplift weights and symmetric
  nonnegative order-`m` uplifted tensor.
* `Hypergraph.isConnected_upliftSupport_of_exists_lt`, `Hypergraph.isConnected_upliftSupport`,
  `Hypergraph.isWeaklyIrreducible_upliftedTensor_of_exists_lt`,
  `Hypergraph.isWeaklyIrreducible_upliftedTensor`,
  `Hypergraph.isIrreducible_collapseMatrix_upliftedTensor`: strong connectedness and weak
  irreducibility of the uplifted hypergraph and tensor.
* `Hypergraph.figOneHypergraph`, `Hypergraph.upliftedTensor_figOne_triple`,
  `Hypergraph.upliftedTensor_figOne_pair`, `Hypergraph.upliftedTensor_figOne_pair'`: concrete
  Figure 1 verification (`T(1,2,3) = 1`, `T(2,4,★) = 1/3`, `T(3,5,★) = 1/3`).

## Source correspondence

* `analytical.tex` (Section 3):
  - Definition 3.1 (eq. `III.1`, Uplifted hypergraph at order `m`) & Remark 3.2 ->
    `Hypergraph.upliftEdge`, `Hypergraph.card_upliftEdge`, `Hypergraph.count_none_upliftEdge`,
    `Hypergraph.count_some_upliftEdge`, `Hypergraph.upliftEdges`, `Hypergraph.upliftSupport`;
  - Definition 3.3 (`\label{def:uplift-tensor}`, eq. `III.2` / `\label{eq:star-tensor}`) ->
    `Hypergraph.upliftWeight`, `Hypergraph.upliftWeight_pos`, `Hypergraph.upliftedTensor`,
    `Hypergraph.isSymmetric_upliftedTensor`, `Hypergraph.isNonneg_upliftedTensor`,
    `Hypergraph.upliftedTensor_eq_upliftWeight`;
  - Figure 1 (`\label{fig:uplift}`, eq. `III.3`) -> `Hypergraph.figOneHypergraph`,
    `Hypergraph.upliftedTensor_figOne_triple`, `Hypergraph.upliftedTensor_figOne_pair`,
    `Hypergraph.upliftedTensor_figOne_pair'`;
  - Lemma 3.4 (`\label{lem:uplifted-connected}`) ->
    `Hypergraph.isConnected_upliftSupport_of_exists_lt`, `Hypergraph.isConnected_upliftSupport`,
    `Hypergraph.isWeaklyIrreducible_upliftedTensor_of_exists_lt`,
    `Hypergraph.isWeaklyIrreducible_upliftedTensor`,
    `Hypergraph.isIrreducible_collapseMatrix_upliftedTensor`.
-/

@[expose] public section

namespace Papers.arxiv_2310_20335

open scoped BigOperators Finset

namespace Hypergraph

open _root_.Hypergraph

section UpliftDefs

variable {V : Type*}

/-- The multiset hyperedge on `Option V` obtained by uplifting a finite edge `e : Finset V` to
order `m`: it consists of `some '' e` together with `m - #e` copies of the auxiliary vertex
`none` (`★`). -/
def upliftEdge (m : ℕ) (e : Finset V) : Multiset (Option V) :=
  (e.map ⟨Option.some, Option.some_injective V⟩).val + Multiset.replicate (m - #e) none

/-- Definitional unfolding of `Hypergraph.upliftEdge`. -/
theorem upliftEdge_def (m : ℕ) (e : Finset V) :
    upliftEdge m e =
      (e.map ⟨Option.some, Option.some_injective V⟩).val + Multiset.replicate (m - #e) none := rfl

/-- When `#e ≤ m`, the uplifted multiset hyperedge `upliftEdge m e` has cardinality `m`. -/
theorem card_upliftEdge {m : ℕ} {e : Finset V} (he : #e ≤ m) :
    (upliftEdge m e).card = m := by
  rw [upliftEdge_def, Multiset.card_add, Multiset.card_replicate]
  change #(e.map ⟨Option.some, Option.some_injective V⟩) + (m - #e) = m
  rw [Finset.card_map]
  omega

/-- Multiplicity of `none` (`★`) in `upliftEdge m e` equals `m - #e`. -/
@[simp, grind =]
theorem count_none_upliftEdge [DecidableEq V] (m : ℕ) (e : Finset V) :
    Multiset.count (none : Option V) (upliftEdge m e) = m - #e := by
  rw [upliftEdge_def, Multiset.count_add, Multiset.count_replicate_self]
  have h0 : Multiset.count (none : Option V)
      (e.map ⟨Option.some, Option.some_injective V⟩).val = 0 := by
    rw [Multiset.count_eq_zero]
    intro hmem
    have hmem' : (none : Option V) ∈ e.map ⟨Option.some, Option.some_injective V⟩ := hmem
    rcases Finset.mem_map.mp hmem' with ⟨v, _, h⟩
    exact Option.some_ne_none v h
  rw [h0, zero_add]

/-- Multiplicity of `some v` in `upliftEdge m e` is `1` if `v ∈ e` and `0` otherwise. -/
@[simp, grind =]
theorem count_some_upliftEdge [DecidableEq V] (m : ℕ) (e : Finset V) (v : V) :
    Multiset.count (some v) (upliftEdge m e) = if v ∈ e then 1 else 0 := by
  rw [upliftEdge_def, Multiset.count_add, Multiset.count_replicate,
    ite_eq_right (Option.some_ne_none v).symm, add_zero]
  have hnd : (e.map ⟨Option.some, Option.some_injective V⟩).val.Nodup :=
    (e.map ⟨Option.some, Option.some_injective V⟩).nodup
  rw [Multiset.count_eq_of_nodup hnd]
  change (if some v ∈ e.map ⟨Option.some, Option.some_injective V⟩ then 1 else 0) =
    if v ∈ e then 1 else 0
  simp

/-- The finite family of uplifted multiset hyperedges of `H` at order `m`. -/
noncomputable def upliftEdges [Fintype V] (m : ℕ) (H : Hypergraph V) :
    Finset (Multiset (Option V)) := by
  classical
  exact H.edgeFinset.image (upliftEdge m)

/-- Definitional unfolding of `Hypergraph.upliftEdges`. -/
theorem upliftEdges_def [Fintype V] (m : ℕ) (H : Hypergraph V) :
    upliftEdges m H = by classical exact H.edgeFinset.image (upliftEdge m) := rfl

/-- Membership characterization of `H.upliftEdges m`. -/
@[simp, grind =]
theorem mem_upliftEdges [Fintype V] {m : ℕ} {H : Hypergraph V} {s : Multiset (Option V)} :
    s ∈ upliftEdges m H ↔ ∃ e ∈ H.edgeFinset, upliftEdge m e = s := by
  classical
  simp [upliftEdges_def]

/-- The underlying set-hypergraph on `Option V` of the uplift of `H` at order `m`: each edge
`e ∈ H.edgeFinset` induces `{x | x ∈ upliftEdge m e}` (`some '' e` when `m ≤ #e` and
`insert none (some '' e)` when `#e < m`), with vertex set `Set.univ : Set (Option V)`. -/
noncomputable def upliftSupport [Fintype V] (m : ℕ) (H : Hypergraph V) : Hypergraph (Option V) where
  vertexSet := Set.univ
  edgeSet := {s : Set (Option V) | ∃ e ∈ H.edgeFinset, s = {x | x ∈ upliftEdge m e}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- The vertex set of `H.upliftSupport m` is `Set.univ`. -/
theorem upliftSupport_vertexSet [Fintype V] (m : ℕ) (H : Hypergraph V) :
    V(upliftSupport m H) = Set.univ := rfl

@[simp, grind =]
theorem mem_upliftSupport_edgeSet [Fintype V] {m : ℕ} {H : Hypergraph V} {s : Set (Option V)} :
    s ∈ E(upliftSupport m H) ↔ ∃ e ∈ H.edgeFinset, s = {x | x ∈ upliftEdge m e} := Iff.rfl

/-- The combinatorial weight factor for an order-`m` uplifted hyperedge containing `mStar` copies
of the auxiliary vertex: `1` when `mStar = 0`, and `mStar * (m - mStar)! / m!` when `mStar ≠ 0`. -/
noncomputable def upliftWeight (m mStar : ℕ) : ℝ :=
  if mStar = 0 then 1 else (mStar : ℝ) * ((m - mStar).factorial : ℝ) / (m.factorial : ℝ)

/-- Definitional unfolding of `Hypergraph.upliftWeight`. -/
theorem upliftWeight_def (m mStar : ℕ) :
    upliftWeight m mStar =
      if mStar = 0 then 1 else (mStar : ℝ) * ((m - mStar).factorial : ℝ) / (m.factorial : ℝ) :=
  rfl

@[simp]
theorem upliftWeight_zero (m : ℕ) : upliftWeight m 0 = 1 := by simp [upliftWeight_def]

/-- For every `m` and `mStar`, `upliftWeight m mStar` is strictly positive. -/
theorem upliftWeight_pos (m mStar : ℕ) : 0 < upliftWeight m mStar := by
  rw [upliftWeight_def]
  split_ifs with h
  · exact zero_lt_one
  · have hpos : (0 : ℝ) < (mStar : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hf1 : (0 : ℝ) < ((m - mStar).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hf2 : (0 : ℝ) < (m.factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity

/-- The tuple multiset `Multiset.ofList (List.ofFn t)` associated to `t : Fin m → α`. -/
def tupleMultiset {m : ℕ} {α : Type*} (t : Fin m → α) : Multiset α :=
  (Finset.univ : Finset (Fin m)).val.map t

/-- Definitional unfolding of `Hypergraph.tupleMultiset`. -/
theorem tupleMultiset_def {m : ℕ} {α : Type*} (t : Fin m → α) :
    tupleMultiset t = (Finset.univ : Finset (Fin m)).val.map t := rfl

/-- `tupleMultiset` is invariant under permutations of `Fin m`. -/
theorem tupleMultiset_comp_perm {m : ℕ} {α : Type*} (σ : Equiv.Perm (Fin m)) (t : Fin m → α) :
    tupleMultiset (t ∘ σ) = tupleMultiset t := by
  rw [tupleMultiset_def, tupleMultiset_def, ← Multiset.map_map]
  congr 1
  have hbij : (Finset.univ : Finset (Fin m)).map σ.toEmbedding = Finset.univ := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, Equiv.toEmbedding_apply, true_and, iff_true]
    exact ⟨σ.symm j, by simp⟩
  exact congrArg Finset.val hbij

/-- Membership in `tupleMultiset t` coincides with membership in `Set.range t`. -/
@[simp, grind =]
theorem mem_tupleMultiset_iff {m : ℕ} {α : Type*} {t : Fin m → α} {x : α} :
    x ∈ tupleMultiset t ↔ x ∈ Set.range t := by
  simp [tupleMultiset_def]

/-- Cardinality of `tupleMultiset t` is `m`. -/
@[simp, grind =]
theorem card_tupleMultiset {m : ℕ} {α : Type*} (t : Fin m → α) :
    (tupleMultiset t).card = m := by
  simp [tupleMultiset_def]

/-- Multiplicity of `x` in `tupleMultiset t` equals `#(Finset.univ.filter fun j ↦ t j = x)`. -/
theorem count_tupleMultiset {m : ℕ} {α : Type*} [DecidableEq α] (t : Fin m → α) (x : α) :
    Multiset.count x (tupleMultiset t) = #(Finset.univ.filter fun j : Fin m ↦ t j = x) := by
  rw [tupleMultiset_def, Multiset.count_map]
  change (Multiset.filter (fun j : Fin m ↦ x = t j) (Finset.univ : Finset (Fin m)).val).card = _
  have heq : (Finset.univ.filter fun j : Fin m ↦ x = t j) =
      (Finset.univ.filter fun j : Fin m ↦ t j = x) := by
    ext j; simp [eq_comm]
  exact congrArg Finset.card heq

/-- The uplifted order-`m` tensor of a hypergraph `H` on `Option V`: on `t : Fin m → Option V`,
if `tupleMultiset t ∈ H.upliftEdges m` then its entry equals
`upliftWeight m (Multiset.count none (tupleMultiset t))`, and `0` otherwise. -/
noncomputable def upliftedTensor [Fintype V] (m : ℕ) (H : Hypergraph V) :
    Hypermatrix m (Option V) ℝ :=
  fun t ↦ by
    classical
    exact if tupleMultiset t ∈ upliftEdges m H then
      upliftWeight m (Multiset.count (none : Option V) (tupleMultiset t))
    else 0

/-- Definitional unfolding of `Hypergraph.upliftedTensor`. -/
theorem upliftedTensor_def [Fintype V] (m : ℕ) (H : Hypergraph V) :
    upliftedTensor m H = fun t ↦ by
      classical
      exact if tupleMultiset t ∈ upliftEdges m H then
        upliftWeight m (Multiset.count (none : Option V) (tupleMultiset t))
      else 0 := rfl

@[simp, grind =]
theorem upliftedTensor_apply [Fintype V] (m : ℕ) (H : Hypergraph V) (t : Fin m → Option V) :
    upliftedTensor m H t = by
      classical
      exact if tupleMultiset t ∈ upliftEdges m H then
        upliftWeight m (Multiset.count (none : Option V) (tupleMultiset t))
      else 0 := rfl

/-- `H.upliftedTensor m` is symmetric under all index permutations. -/
theorem isSymmetric_upliftedTensor [Fintype V] (m : ℕ) (H : Hypergraph V) :
    (upliftedTensor m H).IsSymmetric := by
  intro σ t
  classical
  simp only [upliftedTensor_apply, tupleMultiset_comp_perm]

/-- `H.upliftedTensor m` is entrywise nonnegative. -/
theorem isNonneg_upliftedTensor [Fintype V] (m : ℕ) (H : Hypergraph V) :
    (upliftedTensor m H).IsNonneg := fun t ↦ by
  classical
  rw [upliftedTensor_apply]
  split_ifs
  · exact (upliftWeight_pos _ _).le
  · exact le_rfl

/-- Evaluation of `H.upliftedTensor m` on a tuple `t` whose multiset is `upliftEdge m e` for some
hyperedge `e ∈ H.edgeFinset`: the entry is `upliftWeight m (m - #e)`. -/
theorem upliftedTensor_eq_upliftWeight [Fintype V] {m : ℕ} {H : Hypergraph V}
    {e : Finset V} (he : e ∈ H.edgeFinset) {t : Fin m → Option V}
    (ht : tupleMultiset t = upliftEdge m e) :
    upliftedTensor m H t = upliftWeight m (m - #e) := by
  classical
  rw [upliftedTensor_apply, ite_eq_left (mem_upliftEdges.mpr ⟨e, he, ht.symm⟩), ht,
    count_none_upliftEdge]

end UpliftDefs

/-! ### Section 2: Strong Connectedness and Weak Irreducibility -/

section TupleFromMultiset

variable {V : Type*}

/-- Every hyperedge `e` with `#e ≤ m` admits a tuple `t : Fin m → Option V` whose multiset is
`upliftEdge m e`, with any chosen element `x ∈ upliftEdge m e` in slot `0` and any distinct element
`y ∈ upliftEdge m e` in slot `1` (implying `2 ≤ m`). -/
theorem exists_tuple_tupleMultiset_eq_upliftEdge {m : ℕ} {e : Finset V} (he : #e ≤ m)
    {x y : Option V} (hx : x ∈ upliftEdge m e) (hy : y ∈ upliftEdge m e) (hxy : x ≠ y) :
    ∃ (hm : 2 ≤ m) (t : Fin m → Option V),
      tupleMultiset t = upliftEdge m e ∧ t ⟨0, by omega⟩ = x ∧ t ⟨1, by omega⟩ = y := by
  classical
  have hcard : (upliftEdge m e).card = m := card_upliftEdge he
  have hy_erase : y ∈ (upliftEdge m e).erase x :=
    (Multiset.mem_erase_of_ne hxy.symm).mpr hy
  set rest := ((upliftEdge m e).erase x).erase y
  have hrest_eq : x ::ₘ y ::ₘ rest = upliftEdge m e := by
    dsimp only [rest]
    rw [Multiset.cons_erase hy_erase, Multiset.cons_erase hx]
  have hm2 : 2 ≤ m := by
    have hc := congrArg Multiset.card hrest_eq
    simp only [Multiset.card_cons, hcard] at hc
    omega
  have hrest_card : rest.card = m - 2 := by
    have hc := congrArg Multiset.card hrest_eq
    simp only [Multiset.card_cons, hcard] at hc
    omega
  obtain ⟨L, hL⟩ := Quotient.exists_rep rest
  have hL_coe : (L : Multiset (Option V)) = rest := hL
  have hL_len : L.length = m - 2 := by
    have hc := congrArg Multiset.card hL_coe
    simpa [hrest_card] using hc
  let t : Fin m → Option V := fun j ↦
    if _h0 : j.val = 0 then x
    else if _h1 : j.val = 1 then y
    else L[j.val - 2]'(by omega)
  refine ⟨hm2, t, ?_, by simp [t], by simp [t]⟩
  have hlist : List.map t (List.finRange m) = x :: y :: L := by
    apply List.ext_getElem
    · simp [hL_len]; omega
    · intro n hn1 hn2
      simp only [List.getElem_map, List.getElem_finRange]
      match n with
      | 0 => simp [t]
      | 1 => simp [t]
      | n' + 2 => simp [t]
  have huniv : (Finset.univ : Finset (Fin m)).val = (List.finRange m : Multiset (Fin m)) := by
    ext j
    rw [Multiset.count_eq_of_nodup (Finset.univ : Finset (Fin m)).nodup,
      Multiset.coe_count, List.count_eq_one_of_mem (List.nodup_finRange m) (List.mem_finRange j)]
    simp
  rw [tupleMultiset_def, huniv, Multiset.map_coe, hlist]
  change x ::ₘ y ::ₘ (L : Multiset (Option V)) = upliftEdge m e
  rwa [hL_coe]

end TupleFromMultiset

section Connectivity

variable {V : Type*} [Fintype V]

/-- **General strong connectedness of the uplifted hypergraph**: if `H` is strongly connected on
`V(H) = Set.univ` and there exists at least one nonempty hyperedge `e ∈ H.edgeFinset` with
`#e < m`, then `H.upliftSupport m` is strongly connected. -/
theorem isConnected_upliftSupport_of_exists_lt {m : ℕ} {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hConn : H.IsConnected)
    (hlt : ∃ e ∈ H.edgeFinset, e.Nonempty ∧ #e < m) :
    (upliftSupport m H).IsConnected := by
  classical
  rw [isConnected_iff_forall_cut (upliftSupport_vertexSet m H)]
  intro I ⟨u, huI⟩ hIuniv
  obtain ⟨e₀, he₀, ⟨v₀, hv₀⟩, he₀_lt⟩ := hlt
  have hnone_mem : (none : Option V) ∈ upliftEdge m e₀ := by
    rw [← Multiset.count_pos, count_none_upliftEdge]; omega
  have hv₀_mem : some v₀ ∈ upliftEdge m e₀ := by
    rw [← Multiset.count_pos, count_some_upliftEdge, ite_eq_left hv₀]; exact Nat.one_pos
  by_cases hcross0 : (none ∈ I ∧ some v₀ ∉ I) ∨ (some v₀ ∈ I ∧ none ∉ I)
  · rcases hcross0 with ⟨hnI, hvI⟩ | ⟨hvI, hnI⟩
    · exact ⟨{x | x ∈ upliftEdge m e₀}, mem_upliftSupport_edgeSet.mpr ⟨e₀, he₀, rfl⟩,
        ⟨none, hnone_mem, hnI⟩, ⟨some v₀, hv₀_mem, hvI⟩⟩
    · exact ⟨{x | x ∈ upliftEdge m e₀}, mem_upliftSupport_edgeSet.mpr ⟨e₀, he₀, rfl⟩,
        ⟨some v₀, hv₀_mem, hvI⟩, ⟨none, hnone_mem, hnI⟩⟩
  · have hsame : none ∈ I ↔ some v₀ ∈ I := by tauto
    let IV : Set V := {v : V | some v ∈ I}
    have hIV_ne : IV.Nonempty := by
      cases u with
      | none => exact ⟨v₀, hsame.mp huI⟩
      | some v => exact ⟨v, huI⟩
    have hIV_univ : IV ≠ Set.univ := by
      intro hall
      apply hIuniv
      ext w
      simp only [Set.mem_univ, iff_true]
      cases w with
      | some v => exact (hall ▸ Set.mem_univ v : v ∈ IV)
      | none => exact hsame.mpr (hall ▸ Set.mem_univ v₀ : v₀ ∈ IV)
    have hV_nonempty : Nonempty V := ⟨v₀⟩
    obtain ⟨e, heE, ⟨x, hxe, hxI⟩, ⟨y, hye, hyI⟩⟩ :=
      (H.isConnected_iff_forall_cut hV).mp hConn IV hIV_ne hIV_univ
    set ef : Finset V := (Set.toFinite e).toFinset
    have hef : ef ∈ H.edgeFinset := by
      rw [mem_edgeFinset]; simpa [ef] using heE
    have hxe' : x ∈ ef := by simpa [ef] using hxe
    have hye' : y ∈ ef := by simpa [ef] using hye
    have hx_mem : some x ∈ upliftEdge m ef := by
      rw [← Multiset.count_pos, count_some_upliftEdge, ite_eq_left hxe']; exact Nat.one_pos
    have hy_mem : some y ∈ upliftEdge m ef := by
      rw [← Multiset.count_pos, count_some_upliftEdge, ite_eq_left hye']; exact Nat.one_pos
    exact ⟨{z | z ∈ upliftEdge m ef}, mem_upliftSupport_edgeSet.mpr ⟨ef, hef, rfl⟩,
      ⟨some x, hx_mem, hxI⟩, ⟨some y, hy_mem, hyI⟩⟩

/-- **Strong connectedness of the uplifted hypergraph**: if `H` is strongly connected on a
nontrivial finite vertex type `V` (`V(H) = Set.univ`) with maximum hyperedge rank `H.maxRank < m`,
then the uplifted hypergraph `H.upliftSupport m` is strongly connected. -/
theorem isConnected_upliftSupport [Nontrivial V] {m : ℕ} {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hConn : H.IsConnected) (hm : H.maxRank < m) :
    (upliftSupport m H).IsConnected := by
  have hE_fin : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  have hcut := (H.isConnected_iff_forall_cut hV).mp hConn {v₀} ⟨v₀, rfl⟩ (fun huniv ↦ by
    have : v₁ ∈ ({v₀} : Set V) := huniv ▸ Set.mem_univ v₁
    exact hne this.symm)
  obtain ⟨e, heE, ⟨x, hxe, _⟩, _⟩ := hcut
  set ef : Finset V := (Set.toFinite e).toFinset
  have hef : ef ∈ H.edgeFinset := by rw [mem_edgeFinset]; simpa [ef] using heE
  have hlt : #ef < m := by
    have hleM := H.le_maxRank_of_mem hE_fin (mem_edgeFinset.mp hef)
    rw [Set.ncard_coe_finset] at hleM
    omega
  exact isConnected_upliftSupport_of_exists_lt hV hConn
    ⟨ef, hef, ⟨x, by simpa [ef] using hxe⟩, hlt⟩

/-- Weak irreducibility of `H.upliftedTensor m` whenever `H` is strongly connected, all edges have
size `≤ m`, and at least one nonempty edge has size `< m`. -/
theorem isWeaklyIrreducible_upliftedTensor_of_exists_lt {m : ℕ} {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hConn : H.IsConnected)
    (hle : ∀ e ∈ H.edgeFinset, #e ≤ m)
    (hlt : ∃ e ∈ H.edgeFinset, e.Nonempty ∧ #e < m) :
    (upliftedTensor m H).IsWeaklyIrreducible := by
  have hConnUp := isConnected_upliftSupport_of_exists_lt hV hConn hlt
  intro I hIne hIuniv
  obtain ⟨s, hsE, ⟨x, hxs, hxI⟩, ⟨y, hys, hyI⟩⟩ :=
    ((upliftSupport m H).isConnected_iff_forall_cut (upliftSupport_vertexSet m H)).mp
      hConnUp I hIne hIuniv
  obtain ⟨e, he, rfl⟩ := mem_upliftSupport_edgeSet.mp hsE
  have hxy : x ≠ y := fun heq ↦ hyI (heq ▸ hxI)
  obtain ⟨hm2, t, ht_ms, ht0, ht1⟩ :=
    exists_tuple_tupleMultiset_eq_upliftEdge (hle e he) hxs hys hxy
  have hpos : 0 < upliftedTensor m H t := by
    rw [upliftedTensor_eq_upliftWeight he ht_ms]
    exact upliftWeight_pos m (m - #e)
  exact ⟨t, hpos, ⟨by omega, ht0.symm ▸ hxI⟩, ⟨1, by omega⟩, ht1.symm ▸ hyI⟩

/-- If `H` is strongly connected on a nontrivial finite vertex type `V` (`V(H) = Set.univ`) with
`H.maxRank < m`, then `H.upliftedTensor m` is weakly irreducible. -/
theorem isWeaklyIrreducible_upliftedTensor [Nontrivial V] {m : ℕ} {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hConn : H.IsConnected) (hm : H.maxRank < m) :
    (upliftedTensor m H).IsWeaklyIrreducible := by
  have hE_fin : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))
  have hle : ∀ e ∈ H.edgeFinset, #e ≤ m := fun e he ↦ by
    have hleM := H.le_maxRank_of_mem hE_fin (mem_edgeFinset.mp he)
    rw [Set.ncard_coe_finset] at hleM
    omega
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  obtain ⟨e, heE, ⟨x, hxe, _⟩, _⟩ := (H.isConnected_iff_forall_cut hV).mp hConn {v₀} ⟨v₀, rfl⟩
    (fun huniv ↦ hne (huniv ▸ Set.mem_univ v₁ : v₁ ∈ ({v₀} : Set V)).symm)
  set ef : Finset V := (Set.toFinite e).toFinset
  have hef : ef ∈ H.edgeFinset := by rw [mem_edgeFinset]; simpa [ef] using heE
  have hlt : #ef < m := by
    have hleM := H.le_maxRank_of_mem hE_fin (mem_edgeFinset.mp hef)
    rw [Set.ncard_coe_finset] at hleM
    omega
  exact isWeaklyIrreducible_upliftedTensor_of_exists_lt hV hConn hle
    ⟨ef, hef, ⟨x, by simpa [ef] using hxe⟩, hlt⟩

/-- If `H` is strongly connected on a nontrivial finite vertex type `V` (`V(H) = Set.univ`) with
`H.maxRank < k + 2`, then the mode-collapsed matrix
`Hypermatrix.collapseMatrix (H.upliftedTensor (k + 2))` is irreducible. -/
theorem isIrreducible_collapseMatrix_upliftedTensor [Nontrivial V] {k : ℕ} {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hConn : H.IsConnected) (hm : H.maxRank < k + 2) :
    (Hypermatrix.collapseMatrix (upliftedTensor (k + 2) H)).IsIrreducible :=
  (Hypermatrix.isWeaklyIrreducible_iff_collapseMatrix
    (isSymmetric_upliftedTensor (k + 2) H) (isNonneg_upliftedTensor (k + 2) H)).mp
    (isWeaklyIrreducible_upliftedTensor hV hConn hm)

end Connectivity

/-! ### Section 3: Order-3 Uplift Example on Five Vertices -/

section FigureOneExample

/-- The five-vertex non-uniform hypergraph on `Fin 5` with vertex set `Set.univ` and hyperedges
`{0, 1, 2}`, `{1, 3}`, and `{2, 4}`. -/
def figOneHypergraph : Hypergraph (Fin 5) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {1, 3}, {2, 4}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- In the order-3 uplift of `figOneHypergraph`, the triple `{0, 1, 2}` has weight `1`. -/
theorem upliftedTensor_figOne_triple :
    upliftedTensor 3 figOneHypergraph ![some 0, some 1, some 2] = 1 := by
  have he : ({0, 1, 2} : Finset (Fin 5)) ∈ figOneHypergraph.edgeFinset := by
    rw [mem_edgeFinset]
    change (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) ∈ ({{0, 1, 2}, {1, 3}, {2, 4}} : Set _)
    left
    simp
  have ht : tupleMultiset (![some 0, some 1, some 2] : Fin 3 → Option (Fin 5)) =
      upliftEdge 3 ({0, 1, 2} : Finset (Fin 5)) := by
    decide
  rw [upliftedTensor_eq_upliftWeight he ht]
  norm_num [upliftWeight_def]

/-- In the order-3 uplift of `figOneHypergraph`, the uplifted pair `{1, 3, ★}` has weight `1/3`. -/
theorem upliftedTensor_figOne_pair :
    upliftedTensor 3 figOneHypergraph ![some 1, some 3, none] = 1 / 3 := by
  have he : ({1, 3} : Finset (Fin 5)) ∈ figOneHypergraph.edgeFinset := by
    rw [mem_edgeFinset]
    change (({1, 3} : Finset (Fin 5)) : Set (Fin 5)) ∈ ({{0, 1, 2}, {1, 3}, {2, 4}} : Set _)
    right; left
    simp
  have ht : tupleMultiset (![some 1, some 3, none] : Fin 3 → Option (Fin 5)) =
      upliftEdge 3 ({1, 3} : Finset (Fin 5)) := by
    decide
  rw [upliftedTensor_eq_upliftWeight he ht]
  norm_num [upliftWeight_def]

/-- In the order-3 uplift of `figOneHypergraph`, the uplifted pair `{2, 4, ★}` has weight `1/3`. -/
theorem upliftedTensor_figOne_pair' :
    upliftedTensor 3 figOneHypergraph ![some 2, some 4, none] = 1 / 3 := by
  have he : ({2, 4} : Finset (Fin 5)) ∈ figOneHypergraph.edgeFinset := by
    rw [mem_edgeFinset]
    change (({2, 4} : Finset (Fin 5)) : Set (Fin 5)) ∈ ({{0, 1, 2}, {1, 3}, {2, 4}} : Set _)
    right; right
    simp
  have ht : tupleMultiset (![some 2, some 4, none] : Fin 3 → Option (Fin 5)) =
      upliftEdge 3 ({2, 4} : Finset (Fin 5)) := by
    decide
  rw [upliftedTensor_eq_upliftWeight he ht]
  norm_num [upliftWeight_def]

end FigureOneExample

end Hypergraph

end Papers.arxiv_2310_20335
