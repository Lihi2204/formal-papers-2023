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

public import Papers.arxiv_2310_20335.Preliminaries
public import Papers.arxiv_2310_20335.Uplift

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.Positivity

/-!
# Multi-Uplift and $\mathcal{Z}$-Eigenvector Correspondence, Existence, and Uniqueness

Formalizes Section 5 (`ZEC-uplift.tex`) of Contreras-Aso,
Pérez-Corral, and Romance (*Uplifting edges in higher order networks: spectral centralities for
non-uniform hypergraphs*, `arXiv:2310.20335`); worked analytical examples and counterexamples live
in `Papers.arxiv_2310_20335.ZECExamples`:

* **Multi-Uplifted Hypergraph & Pairwise Tensor**: defines the multi-uplift of an $M$-uniform
  `Hypergraph V` to order `M + ∑ k, p k` on `V ⊕ S` (`Hypergraph.multiUpliftEdge`,
  `Hypergraph.multiUpliftEdges`, `Hypergraph.multiUpliftSupport`), bridges `2`-edges `{u, v}`
  (`u ≠ v`) to `SimpleGraph.multiUpliftEdge` (`Hypergraph.multiUpliftEdge_pair`), and defines the
  `(l + 2)`-uniform symmetric nonnegative tensor `SimpleGraph.multiUpliftTensor`.
* **Exact Contraction Identities**: via tuple-fiber counting
  (`SimpleGraph.card_tuples_with_tupleMultiset_eq_real`), proves
  `(T̃ c̃^{l+1})_{inl i} = w * Ω * (∏ k, c̃_{inr k}^{p k}) * (A *ᵥ c)_i` and
  `(T̃ c̃^{l+1})_{inr k} = w * ((p k) / 2) * Ω * (c ⬝ᵥ (A *ᵥ c)) * c̃_{inr k}^{p k - 1} *
  ∏_{r ≠ k} c̃_{inr r}^{p r}`, plus the `4`-uniform `![1, 1]` specialization (`Ω = 6`, repairing
  `C(3, 2) = 3` and `4 λ / (c_★ c_×)` in eqs. `(V.2)`–`(V.3)`).
* **Correspondence, Existence & Uniqueness (Repaired)**: proves bidirectional correspondence for
  nonzero-eigenvalue and strictly positive $\mathcal{Z}$-eigenpairs, the repaired auxiliary
  quadratic-form law `λ c̃_{inr k}^2 = (p_k / 2) * (c ⬝ᵥ (A *ᵥ c))` (eq. `(V.9)`), and existence
  and uniqueness of strictly positive `Z₂`- and `Z₁`-eigenvectors when `G` is connected.

## Main declarations

* `SimpleGraph.card_tuples_with_tupleMultiset_eq_real`, `SimpleGraph.multiUpliftAuxMultiset`,
  `SimpleGraph.multiUpliftEdge`, `Hypergraph.multiUpliftEdge`, `Hypergraph.card_multiUpliftEdge`,
  `Hypergraph.multiUpliftEdge_pair`, `Hypergraph.multiUpliftEdges`, `Hypergraph.multiUpliftSupport`.
* `SimpleGraph.omegaFactor`, `SimpleGraph.multiUpliftTensor`,
  `SimpleGraph.isSymmetric_multiUpliftTensor`, `SimpleGraph.isNonneg_multiUpliftTensor`,
  `SimpleGraph.contract_multiUpliftTensor_inl`, `SimpleGraph.contract_multiUpliftTensor_inr`,
  `SimpleGraph.contract_fourUniform_twoAux`.
* `SimpleGraph.zEigenpair_multiUpliftTensor_iff_of_ne_zero`,
  `SimpleGraph.mul_sq_aux_eq_half_quadForm_of_isZEigenpair`,
  `SimpleGraph.pos_zEigenpair_multiUpliftTensor_iff`,
  `SimpleGraph.existsUnique_pos_z2Eigenpair_multiUpliftTensor`,
  `SimpleGraph.existsUnique_pos_z1Eigenpair_multiUpliftTensor`.

## Source correspondence

* `ZEC-uplift.tex`:
  - Definition 5.1 (Multi-Uplifted hypergraph, lines 7–15, eq. `(V.1)`) ->
    `Hypergraph.multiUpliftEdge`, `Hypergraph.card_multiUpliftEdge`,
    `Hypergraph.multiUpliftEdges`, `Hypergraph.multiUpliftSupport`,
    `Hypergraph.multiUpliftEdge_pair`, `SimpleGraph.multiUpliftAuxMultiset`,
    `SimpleGraph.multiUpliftEdge`, `SimpleGraph.multiUpliftTensor`;
  - Introductory `4`-uniform `2`-auxiliary-node uplift (lines 20–29, eqs. `(V.2)`–`(V.3)`) ->
    `SimpleGraph.contract_fourUniform_twoAux`;
  - Theorem 5.2 (`\label{thm:Zcorrespondence}`, lines 36–88, eqs. `(V.4)`–`(V.9)`) ->
    `SimpleGraph.omegaFactor`, `SimpleGraph.contract_multiUpliftTensor_inl`,
    `SimpleGraph.contract_multiUpliftTensor_inr`,
    `SimpleGraph.zEigenpair_multiUpliftTensor_iff_of_ne_zero`,
    `SimpleGraph.mul_sq_aux_eq_half_quadForm_of_isZEigenpair`,
    `SimpleGraph.pos_zEigenpair_multiUpliftTensor_iff`;
  - Remark 5.3 (lines 90–94) & Corollaries 5.5–5.6 (lines 169–180) ->
    `SimpleGraph.existsUnique_pos_z2Eigenpair_multiUpliftTensor`,
    `SimpleGraph.existsUnique_pos_z1Eigenpair_multiUpliftTensor`
    (Example 5.4, lines 114–161, eqs. `(V.10)`–`(V.15)`, lives in `ZECExamples`).
-/

@[expose] public section

namespace Papers.arxiv_2310_20335

open scoped BigOperators Finset Matrix

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### Section 1: Fiber cardinality of `tupleMultiset` via `Equiv.Perm` -/

section FiberCounting

private lemma card_tuples_with_tupleMultiset_eq {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (M : Multiset α) (hM : M.card = n) :
    #(Finset.univ.filter fun t : Fin n → α ↦ Hypergraph.tupleMultiset t = M) *
        ∏ x : α, (Multiset.count x M).factorial = n.factorial := by
  classical
  obtain ⟨L, hL⟩ := Quotient.exists_rep M
  have hL_coe : (L : Multiset α) = M := hL
  have hL_len : L.length = n := by simpa [hM] using congrArg Multiset.card hL_coe
  let t₀ : Fin n → α := fun j ↦ L[j.val]'(by omega)
  have ht₀_ms : Hypergraph.tupleMultiset t₀ = M := by
    have hlist : List.map t₀ (List.finRange n) = L :=
      List.ext_getElem (by simp [hL_len]) fun _ _ _ ↦ by simp [t₀]
    have huniv : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := by
      ext j
      rw [Multiset.count_eq_of_nodup (Finset.univ : Finset (Fin n)).nodup, Multiset.coe_count,
        List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange j)]
      simp
    rw [Hypergraph.tupleMultiset_def, huniv, Multiset.map_coe, hlist, hL_coe]
  let S : Finset (Fin n → α) :=
    Finset.univ.filter fun t : Fin n → α ↦ Hypergraph.tupleMultiset t = M
  have hfiber_card (t : Fin n → α) (ht : t ∈ S) :
      #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ t₀ ∘ σ = t) =
        ∏ x : α, (Multiset.count x M).factorial := by
    have ht_ms : Hypergraph.tupleMultiset t = M := (Finset.mem_filter.mp ht).2
    let fib (f : Fin n → α) (x : α) := {j : Fin n // f j = x}
    have hcard_fib (x : α) : Fintype.card (fib t x) = Multiset.count x M := by
      rw [Fintype.card_subtype, ← Hypergraph.count_tupleMultiset t x, ht_ms]
    have hcard_fib0 (x : α) : Fintype.card (fib t₀ x) = Fintype.card (fib t x) := by
      rw [Fintype.card_subtype, ← Hypergraph.count_tupleMultiset t₀ x, ht₀_ms, hcard_fib x]
    let e_total :
        {σ : Equiv.Perm (Fin n) // t₀ ∘ σ = t} ≃ ∀ x : α, fib t x ≃ fib t₀ x :=
      { toFun := fun ⟨σ, hσ⟩ x ↦
          { toFun := fun ⟨j, hj⟩ ↦ ⟨σ j, (congrFun hσ j).trans hj⟩
            invFun := fun ⟨k, hk⟩ ↦ ⟨σ.symm k, by
              have h1 := congrFun hσ (σ.symm k)
              simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
              exact h1.symm.trans hk⟩
            left_inv := fun ⟨j, _⟩ ↦ Subtype.ext (σ.symm_apply_apply j)
            right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (σ.apply_symm_apply k) }
        invFun := fun φ ↦
          ⟨(Equiv.sigmaFiberEquiv t).symm.trans
              ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv t₀)),
           funext fun j ↦ (φ (t j) ⟨j, rfl⟩).2⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
        right_inv := fun φ ↦ funext fun x ↦ Equiv.ext fun ⟨_, hj⟩ ↦ by subst hj; rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e_total, Fintype.card_pi]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    let eq_x : fib t x ≃ fib t₀ x := Fintype.equivOfCardEq (hcard_fib0 x).symm
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eq_x.symm), Fintype.card_perm,
      hcard_fib x]
  have hmaps (σ : Equiv.Perm (Fin n)) : t₀ ∘ σ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Hypergraph.tupleMultiset_comp_perm σ t₀).trans ht₀_ms⟩
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) ↦ t₀ ∘ σ)
    (s := Finset.univ) (t := S) fun σ _ ↦ hmaps σ
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Finset.sum_congr rfl hfiber_card,
    Finset.sum_const, smul_eq_mul] at hsum
  exact hsum.symm

/-- For a finite decidable type `α` and a multiset `M : Multiset α` of cardinality `n`, the number
of tuples `t : Fin n → α` with `Hypergraph.tupleMultiset t = M` equals
`(n! : ℝ) / ∏ x : α, ((Multiset.count x M)! : ℝ)`. -/
theorem card_tuples_with_tupleMultiset_eq_real {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (M : Multiset α) (hM : M.card = n) :
    (#(Finset.univ.filter fun t : Fin n → α ↦ Hypergraph.tupleMultiset t = M) : ℝ) =
      (n.factorial : ℝ) / ∏ x : α, ((Multiset.count x M).factorial : ℝ) := by
  have hprod_ne : (∏ x : α, ((Multiset.count x M).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff hprod_ne]
  exact_mod_cast card_tuples_with_tupleMultiset_eq M hM

end FiberCounting

/-! ### Section 2: Multi-Uplifted Hypergraphs, Pairwise Tensors, and Contraction Identities -/

section MultiUpliftEdges

variable {V S : Type*}

/-- The multiset of auxiliary vertices `∑ k : S, Multiset.replicate (p k) (Sum.inr k)` adjoined to
every hyperedge in a multi-uplift with multiplicity profile `p : S → ℕ`. -/
def multiUpliftAuxMultiset [Fintype S] (p : S → ℕ) : Multiset (V ⊕ S) :=
  ∑ k : S, Multiset.replicate (p k) (Sum.inr k)

/-- Definitional unfolding of `SimpleGraph.multiUpliftAuxMultiset`. -/
theorem multiUpliftAuxMultiset_def [Fintype S] (p : S → ℕ) :
    (multiUpliftAuxMultiset (V := V) p) = ∑ k : S, Multiset.replicate (p k) (Sum.inr k) := rfl

@[simp] theorem card_multiUpliftAuxMultiset [Fintype S] (p : S → ℕ) :
    (multiUpliftAuxMultiset (V := V) p).card = ∑ k : S, p k := by simp [multiUpliftAuxMultiset_def]

@[simp] theorem count_inl_multiUpliftAuxMultiset [Fintype S] [DecidableEq V] [DecidableEq S]
    (p : S → ℕ) (v : V) :
    Multiset.count (Sum.inl v : V ⊕ S) (multiUpliftAuxMultiset p) = 0 := by
  rw [multiUpliftAuxMultiset_def, Multiset.count_sum']
  exact Finset.sum_eq_zero fun k _ ↦ by rw [Multiset.count_replicate, ite_eq_right (by simp)]

@[simp] theorem count_inr_multiUpliftAuxMultiset [Fintype S] [DecidableEq V] [DecidableEq S]
    (p : S → ℕ) (k : S) :
    Multiset.count (Sum.inr k : V ⊕ S) (multiUpliftAuxMultiset p) = p k := by
  rw [multiUpliftAuxMultiset_def, Multiset.count_sum', Finset.sum_eq_single k]
  · simp
  · intro r _ hrk; rw [Multiset.count_replicate, ite_eq_right (fun h ↦ hrk (Sum.inr.inj h))]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- The multi-uplifted hyperedge multiset `Sum.inl u ::ₘ Sum.inl v ::ₘ multiUpliftAuxMultiset p`
associated to a pair of vertices `u, v : V` and auxiliary multiplicities `p : S → ℕ`. -/
def multiUpliftEdge [Fintype S] (p : S → ℕ) (u v : V) : Multiset (V ⊕ S) :=
  Sum.inl u ::ₘ Sum.inl v ::ₘ multiUpliftAuxMultiset p

/-- Definitional unfolding of `SimpleGraph.multiUpliftEdge`. -/
theorem multiUpliftEdge_def [Fintype S] (p : S → ℕ) (u v : V) :
    multiUpliftEdge p u v = Sum.inl u ::ₘ Sum.inl v ::ₘ multiUpliftAuxMultiset p := rfl

/-- `SimpleGraph.multiUpliftEdge p u v` is symmetric in `u` and `v`. -/
theorem multiUpliftEdge_comm [Fintype S] (p : S → ℕ) (u v : V) :
    multiUpliftEdge p u v = multiUpliftEdge p v u := by
  rw [multiUpliftEdge_def, multiUpliftEdge_def, Multiset.cons_swap]

@[simp] theorem card_multiUpliftEdge [Fintype S] (p : S → ℕ) (u v : V) :
    (multiUpliftEdge p u v).card = (∑ k : S, p k) + 2 := by
  rw [multiUpliftEdge_def, Multiset.card_cons, Multiset.card_cons, card_multiUpliftAuxMultiset]

end MultiUpliftEdges

end SimpleGraph

namespace Hypergraph

open _root_.Hypergraph

section MultiUpliftHypergraph

variable {V S : Type*}

/-- The multiset hyperedge on `V ⊕ S` obtained by multi-uplifting a finite hyperedge
`e : Finset V` with auxiliary vertex multiplicities `p : S → ℕ`: it consists of `Sum.inl '' e`
together with `p k` copies of each auxiliary vertex `Sum.inr k`. -/
def multiUpliftEdge [Fintype S] (p : S → ℕ) (e : Finset V) : Multiset (V ⊕ S) :=
  (e.map ⟨Sum.inl, Sum.inl_injective⟩).val + SimpleGraph.multiUpliftAuxMultiset p

/-- Definitional unfolding of `Hypergraph.multiUpliftEdge`. -/
theorem multiUpliftEdge_def [Fintype S] (p : S → ℕ) (e : Finset V) :
    multiUpliftEdge p e =
      (e.map ⟨Sum.inl, Sum.inl_injective⟩).val + SimpleGraph.multiUpliftAuxMultiset p := rfl

/-- When `#e = M`, the multi-uplifted multiset hyperedge `multiUpliftEdge p e` has cardinality
`M + ∑ k : S, p k`. -/
theorem card_multiUpliftEdge [Fintype S] (p : S → ℕ) {e : Finset V} {M : ℕ} (he : #e = M) :
    (multiUpliftEdge p e).card = M + ∑ k : S, p k := by
  rw [multiUpliftEdge_def, Multiset.card_add, SimpleGraph.card_multiUpliftAuxMultiset]
  change #(e.map ⟨Sum.inl, Sum.inl_injective⟩) + ∑ k : S, p k = M + ∑ k : S, p k
  rw [Finset.card_map, he]

/-- For a pair `{u, v}` of distinct vertices `u ≠ v`, the hypergraph multi-uplift edge
`Hypergraph.multiUpliftEdge p {u, v}` coincides with the pairwise graph multi-uplift edge
`SimpleGraph.multiUpliftEdge p u v`. -/
theorem multiUpliftEdge_pair [DecidableEq V] [Fintype S] (p : S → ℕ) {u v : V} (huv : u ≠ v) :
    Hypergraph.multiUpliftEdge p ({u, v} : Finset V) = SimpleGraph.multiUpliftEdge p u v := by
  have hnotMem : u ∉ ({v} : Finset V) := by simp [huv]
  rw [multiUpliftEdge_def, SimpleGraph.multiUpliftEdge_def, Finset.map_val,
    Finset.insert_val_of_notMem hnotMem, Finset.singleton_val, Multiset.map_cons,
    Multiset.map_singleton, Function.Embedding.coeFn_mk, Multiset.cons_add, Multiset.singleton_add]

/-- The finite family of multi-uplifted multiset hyperedges of a hypergraph `H` on a finite vertex
type `V` with auxiliary vertex multiplicities `p : S → ℕ`. -/
noncomputable def multiUpliftEdges [Fintype V] [Fintype S] (p : S → ℕ) (H : Hypergraph V) :
    Finset (Multiset (V ⊕ S)) := by classical exact H.edgeFinset.image (multiUpliftEdge p)

/-- Definitional unfolding of `Hypergraph.multiUpliftEdges`. -/
theorem multiUpliftEdges_def [Fintype V] [Fintype S] (p : S → ℕ) (H : Hypergraph V) :
    multiUpliftEdges p H = by classical exact H.edgeFinset.image (multiUpliftEdge p) := rfl

@[simp, grind =]
theorem mem_multiUpliftEdges [Fintype V] [Fintype S] {p : S → ℕ} {H : Hypergraph V}
    {s : Multiset (V ⊕ S)} :
    s ∈ multiUpliftEdges p H ↔ ∃ e ∈ H.edgeFinset, multiUpliftEdge p e = s := by
  classical simp [multiUpliftEdges_def]

/-- The underlying set-hypergraph on `V ⊕ S` of the multi-uplift of `H` with auxiliary vertex
multiplicities `p : S → ℕ`, having vertex set `Set.univ` and edge supports
`{x | x ∈ multiUpliftEdge p e}` for `e ∈ H.edgeFinset`. -/
noncomputable def multiUpliftSupport [Fintype V] [Fintype S] (p : S → ℕ) (H : Hypergraph V) :
    Hypergraph (V ⊕ S) where
  vertexSet := Set.univ
  edgeSet := {s : Set (V ⊕ S) | ∃ e ∈ H.edgeFinset, s = {x | x ∈ multiUpliftEdge p e}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

@[simp, grind =]
theorem multiUpliftSupport_vertexSet [Fintype V] [Fintype S] (p : S → ℕ) (H : Hypergraph V) :
    V(multiUpliftSupport p H) = Set.univ := rfl

@[simp, grind =]
theorem mem_multiUpliftSupport_edgeSet [Fintype V] [Fintype S] {p : S → ℕ} {H : Hypergraph V}
    {s : Set (V ⊕ S)} :
    s ∈ E(multiUpliftSupport p H) ↔
      ∃ e ∈ H.edgeFinset, s = {x | x ∈ multiUpliftEdge p e} := Iff.rfl

end MultiUpliftHypergraph

end Hypergraph

namespace SimpleGraph

open _root_.SimpleGraph

section MultiUpliftContraction

variable {V S : Type*}

/-- The multinomial symmetry factor `Ω(p) = (l + 1)! / ∏ k : S, (p k)!` associated to auxiliary
multiplicities `p : S → ℕ`, where `l = ∑ k : S, p k`. -/
noncomputable def omegaFactor [Fintype S] (p : S → ℕ) : ℝ :=
  (((∑ k : S, p k) + 1).factorial : ℝ) / ∏ k : S, ((p k).factorial : ℝ)

/-- Definitional unfolding of `SimpleGraph.omegaFactor`. -/
theorem omegaFactor_def [Fintype S] (p : S → ℕ) :
    omegaFactor p = (((∑ k : S, p k) + 1).factorial : ℝ) / ∏ k : S, ((p k).factorial : ℝ) := rfl

/-- `omegaFactor p` is strictly positive for every multiplicity function `p : S → ℕ`. -/
theorem omegaFactor_pos [Fintype S] (p : S → ℕ) : 0 < omegaFactor p :=
  div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- The `(l + 2)`-uniform symmetric adjacency tensor of the multi-uplift of a simple graph `G` with
auxiliary multiplicities `p : S → ℕ` (`l = ∑ k, p k`) and uniform edge weight `w : ℝ`: its entry
at `t` equals `w` if `Hypergraph.tupleMultiset t = multiUpliftEdge p u v` for some adjacent pair
`G.Adj u v`, and `0` otherwise. -/
noncomputable def multiUpliftTensor [Fintype S] (G : SimpleGraph V) (p : S → ℕ) (w : ℝ) :
    Hypermatrix ((∑ k : S, p k) + 2) (V ⊕ S) ℝ :=
  fun t ↦ by
    classical
    exact if ∃ u v : V, G.Adj u v ∧ Hypergraph.tupleMultiset t = multiUpliftEdge p u v then w
      else 0

/-- Definitional unfolding of `SimpleGraph.multiUpliftTensor`. -/
theorem multiUpliftTensor_def [Fintype S] (G : SimpleGraph V) (p : S → ℕ) (w : ℝ) :
    multiUpliftTensor G p w = fun t ↦ by
      classical
      exact if ∃ u v : V, G.Adj u v ∧ Hypergraph.tupleMultiset t = multiUpliftEdge p u v then w
        else 0 := rfl

/-- `multiUpliftTensor G p w` is symmetric under all index permutations. -/
theorem isSymmetric_multiUpliftTensor [Fintype S] (G : SimpleGraph V) (p : S → ℕ) (w : ℝ) :
    (multiUpliftTensor G p w).IsSymmetric := fun _ _ ↦ by
  classical simp only [multiUpliftTensor_def, Hypergraph.tupleMultiset_comp_perm]

/-- If `0 ≤ w`, then `multiUpliftTensor G p w` is entrywise nonnegative. -/
theorem isNonneg_multiUpliftTensor [Fintype S] (G : SimpleGraph V) (p : S → ℕ) {w : ℝ}
    (hw : 0 ≤ w) : (multiUpliftTensor G p w).IsNonneg := fun _ ↦ by
  classical dsimp only [multiUpliftTensor_def]; split_ifs; exacts [hw, le_rfl]

private lemma tupleMultiset_cons {n : ℕ} {α : Type*} (a : α) (t : Fin n → α) :
    Hypergraph.tupleMultiset (Fin.cons a t) = a ::ₘ Hypergraph.tupleMultiset t := by
  classical
  ext x
  rw [Hypergraph.count_tupleMultiset, Multiset.count_cons, Hypergraph.count_tupleMultiset]
  have hsplit :
      (Finset.univ.filter fun j : Fin (n + 1) ↦ (Fin.cons a t : Fin (n + 1) → α) j = x) =
        (if a = x then {0} else ∅) ∪
          ((Finset.univ.filter fun j : Fin n ↦ t j = x).map ⟨Fin.succ, Fin.succ_injective n⟩) := by
    ext j
    exact Fin.cases (by by_cases hax : a = x <;> simp [hax])
      (fun _ ↦ by by_cases hax : a = x <;> simp [hax]) j
  have hdisj : Disjoint (if a = x then ({0} : Finset (Fin (n + 1))) else ∅)
      ((Finset.univ.filter fun j : Fin n ↦ t j = x).map ⟨Fin.succ, Fin.succ_injective n⟩) := by
    by_cases hax : a = x
    · simp only [hax, ↓reduceIte, Finset.disjoint_singleton_left, Finset.mem_map,
        Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      rintro ⟨k, -, hk⟩; exact Fin.succ_ne_zero k hk
    · simp [hax]
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  by_cases hax : a = x
  · subst hax; simp [add_comm]
  · simp [hax, Ne.symm hax]

private lemma prod_of_tupleMultiset_eq {n : ℕ} {α : Type*} (c : α → ℝ)
    {t : Fin n → α} {M : Multiset α} (hM : Hypergraph.tupleMultiset t = M) :
    (∏ j : Fin n, c (t j)) = (M.map c).prod := by
  rw [← hM, Hypergraph.tupleMultiset_def, Multiset.map_map]; rfl

private lemma prod_map_multiUpliftAuxMultiset [Fintype S] (p : S → ℕ) (c : V ⊕ S → ℝ) :
    ((multiUpliftAuxMultiset p).map c).prod = ∏ k : S, c (Sum.inr k) ^ p k := by
  rw [multiUpliftAuxMultiset_def]
  have hmap (s : Finset S) :
      ((∑ k ∈ s, Multiset.replicate (p k) (Sum.inr k : V ⊕ S)).map c).prod =
        ∏ k ∈ s, c (Sum.inr k) ^ p k := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
        Multiset.prod_replicate, ih, Finset.prod_insert ha]
  exact hmap Finset.univ

private lemma multiUpliftEdge_eq_iff [Fintype S] {p : S → ℕ} {u₁ v₁ u₂ v₂ : V} :
    multiUpliftEdge p u₁ v₁ = multiUpliftEdge p u₂ v₂ ↔
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  classical
  have haux (u v : V) :
      multiUpliftEdge p u v = ({Sum.inl u, Sum.inl v} : Multiset (V ⊕ S)) +
        multiUpliftAuxMultiset p := by
    rw [multiUpliftEdge_def, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  rw [haux, haux, Multiset.add_left_inj, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
    Multiset.cons_eq_cons]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨-, cs, h1, h2⟩)
    · exact Or.inl ⟨Sum.inl.inj h1, Sum.inl.inj (Multiset.singleton_inj.mp h2)⟩
    · rcases (Multiset.singleton_eq_cons_iff cs).mp h1 with ⟨hu, rfl⟩
      rcases (Multiset.singleton_eq_cons_iff 0).mp h2 with ⟨hv, -⟩
      exact Or.inr ⟨Sum.inl.inj hv.symm, Sum.inl.inj hu⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · by_cases h : u₁ = v₁
      · subst h; exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨by simp [h], 0, by simp, by simp⟩

/-- Contraction of `G.multiUpliftTensor p w` against `c : V ⊕ S → ℝ` at an original vertex
`Sum.inl i`:
`contract (G.multiUpliftTensor p w) c (Sum.inl i) = w * omegaFactor p *
(∏ k : S, c (Sum.inr k) ^ p k) * (G.adjMatrix ℝ *ᵥ (c ∘ Sum.inl)) i`. -/
theorem contract_multiUpliftTensor_inl [Fintype V] [Fintype S] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : S → ℕ) (w : ℝ) (c : V ⊕ S → ℝ) (i : V) :
    Hypermatrix.contract (multiUpliftTensor G p w) c (Sum.inl i) =
      w * omegaFactor p * (∏ k : S, c (Sum.inr k) ^ p k) *
        (G.adjMatrix ℝ *ᵥ (c ∘ Sum.inl)) i := by
  classical
  set l : ℕ := ∑ k : S, p k
  rw [Hypermatrix.contract_apply_succ]
  have hcond (t : Fin (l + 1) → V ⊕ S) :
      (∃ u v : V, G.Adj u v ∧
          Hypergraph.tupleMultiset (Fin.cons (Sum.inl i) t) = multiUpliftEdge p u v) ↔
        ∃ j : V, G.Adj i j ∧
          Hypergraph.tupleMultiset t = Sum.inl j ::ₘ multiUpliftAuxMultiset p := by
    rw [tupleMultiset_cons]
    constructor
    · rintro ⟨u, v, huv, heq⟩
      have hmem : (Sum.inl i : V ⊕ S) ∈ multiUpliftEdge p u v := heq ▸ Multiset.mem_cons_self _ _
      rw [multiUpliftEdge_def] at hmem
      rcases Multiset.mem_cons.mp hmem with h1 | h1
      · cases h1; rw [multiUpliftEdge_def, Multiset.cons_inj_right] at heq; exact ⟨v, huv, heq⟩
      · rcases Multiset.mem_cons.mp h1 with h2 | h2
        · cases h2
          rw [multiUpliftEdge_def, Multiset.cons_swap, Multiset.cons_inj_right] at heq
          exact ⟨u, huv.symm, heq⟩
        · exact absurd (Multiset.count_pos.mpr h2) (by simp)
    · rintro ⟨j, hij, heq⟩; exact ⟨i, j, hij, by rw [multiUpliftEdge_def, heq]⟩
  let fib (j : V) : Finset (Fin (l + 1) → V ⊕ S) :=
    Finset.univ.filter fun t ↦
      Hypergraph.tupleMultiset t = Sum.inl j ::ₘ multiUpliftAuxMultiset p
  have hdisj : Set.PairwiseDisjoint (Finset.univ.filter fun j : V ↦ G.Adj i j : Set V) fib := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht₁ ht₂
    have heq : (Sum.inl j₁ ::ₘ multiUpliftAuxMultiset p : Multiset (V ⊕ S)) =
        Sum.inl j₂ ::ₘ multiUpliftAuxMultiset p :=
      (Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2
    rw [← Multiset.singleton_add, ← Multiset.singleton_add, Multiset.add_left_inj,
      Multiset.singleton_inj] at heq
    exact hne (Sum.inl.inj heq)
  have hsupp :
      (∑ t : Fin (l + 1) → V ⊕ S,
          multiUpliftTensor G p w (Fin.cons (Sum.inl i) t) * ∏ r : Fin (l + 1), c (t r)) =
        ∑ t ∈ (Finset.univ.filter fun j : V ↦ G.Adj i j).biUnion fib,
          w * ∏ r : Fin (l + 1), c (t r) := by
    simp only [multiUpliftTensor_def, ite_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fib, hcond]
  rw [hsupp, Finset.sum_biUnion hdisj]
  have hfib_sum (j : V) :
      ∑ t ∈ fib j, w * ∏ r : Fin (l + 1), c (t r) =
        w * omegaFactor p * (∏ k : S, c (Sum.inr k) ^ p k) * c (Sum.inl j) := by
    have hterm : ∀ t ∈ fib j,
        w * ∏ r : Fin (l + 1), c (t r) =
          w * (c (Sum.inl j) * ∏ k : S, c (Sum.inr k) ^ p k) := fun t ht ↦ by
      rw [prod_of_tupleMultiset_eq c (Finset.mem_filter.mp ht).2, Multiset.map_cons,
        Multiset.prod_cons, prod_map_multiUpliftAuxMultiset]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard_M : (Sum.inl j ::ₘ multiUpliftAuxMultiset p : Multiset (V ⊕ S)).card = l + 1 := by
      simp [l]
    have hfib_card : (#(fib j) : ℝ) = omegaFactor p := by
      dsimp only [fib]
      rw [card_tuples_with_tupleMultiset_eq_real _ hcard_M, omegaFactor_def,
        Fintype.prod_sum_type]
      have hVprod : ∏ v : V,
          ((Multiset.count (Sum.inl v : V ⊕ S)
            (Sum.inl j ::ₘ multiUpliftAuxMultiset p)).factorial : ℝ) = 1 :=
        Finset.prod_eq_one fun v _ ↦ by by_cases hvj : v = j <;> simp [hvj]
      have hSprod : ∏ k : S,
          ((Multiset.count (Sum.inr k : V ⊕ S)
            (Sum.inl j ::ₘ multiUpliftAuxMultiset p)).factorial : ℝ) =
            ∏ k : S, ((p k).factorial : ℝ) :=
        Finset.prod_congr rfl fun _ _ ↦ by simp
      rw [hVprod, one_mul, hSprod]
    rw [hfib_card]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ hfib_sum j, ← Finset.mul_sum]
  congr 1
  rw [Matrix.mulVec, dotProduct, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ ↦ by
    by_cases hij : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, hij]

/-- Contraction of `G.multiUpliftTensor p w` against `c : V ⊕ S → ℝ` at an auxiliary vertex
`Sum.inr k` with positive multiplicity `1 ≤ p k`:
`contract (G.multiUpliftTensor p w) c (Sum.inr k) = w * ((p k : ℝ) / 2) * omegaFactor p *
((c ∘ Sum.inl) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (c ∘ Sum.inl))) *
(c (Sum.inr k) ^ (p k - 1) * ∏ r ∈ Finset.univ.erase k, c (Sum.inr r) ^ p r)`. -/
theorem contract_multiUpliftTensor_inr [Fintype V] [Fintype S] [DecidableEq S]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : S → ℕ) (w : ℝ) (c : V ⊕ S → ℝ)
    {k : S} (hpk : 1 ≤ p k) :
    Hypermatrix.contract (multiUpliftTensor G p w) c (Sum.inr k) =
      w * ((p k : ℝ) / 2) * omegaFactor p *
        ((c ∘ Sum.inl) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (c ∘ Sum.inl))) *
        (c (Sum.inr k) ^ (p k - 1) * ∏ r ∈ Finset.univ.erase k, c (Sum.inr r) ^ p r) := by
  classical
  set l : ℕ := ∑ r : S, p r
  let p' : S → ℕ := fun r ↦ if r = k then p k - 1 else p r
  have hp'_aux :
      Sum.inr k ::ₘ multiUpliftAuxMultiset (V := V) p' = multiUpliftAuxMultiset (V := V) p := by
    ext x; rcases x with v | r
    · simp
    · by_cases hrk : r = k
      · subst hrk
        rw [Multiset.count_cons_self, count_inr_multiUpliftAuxMultiset,
          count_inr_multiUpliftAuxMultiset]; simp only [p', ↓reduceIte]; omega
      · rw [Multiset.count_cons_of_ne (by simp [hrk]), count_inr_multiUpliftAuxMultiset,
          count_inr_multiUpliftAuxMultiset]; simp [p', hrk]
  have hp'_sum : ∑ r : S, p' r = l - 1 := by
    have hc := congrArg Multiset.card hp'_aux
    simp only [Multiset.card_cons, card_multiUpliftAuxMultiset] at hc; omega
  have hp'_prod :
      ∏ r : S, c (Sum.inr r) ^ p' r =
        c (Sum.inr k) ^ (p k - 1) * ∏ r ∈ Finset.univ.erase k, c (Sum.inr r) ^ p r := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [p', ↓reduceIte]; congr 1
    exact Finset.prod_congr rfl fun r hr ↦ by rw [ite_eq_right (Finset.mem_erase.mp hr).1]
  have hp'_fact :
      (p k : ℝ) * ∏ r : S, ((p' r).factorial : ℝ) = ∏ r : S, ((p r).factorial : ℝ) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ ((p' r).factorial : ℝ)) (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ (fun r ↦ ((p r).factorial : ℝ)) (Finset.mem_univ k),
      ← mul_assoc]
    have hfk : (p k : ℝ) * ((p' k).factorial : ℝ) = ((p k).factorial : ℝ) := by
      simp only [p', ↓reduceIte]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpk
      rw [hm, Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
    rw [hfk]; congr 1
    exact Finset.prod_congr rfl fun r hr ↦ by
      simp only [p', ite_eq_right (Finset.mem_erase.mp hr).1]
  rw [Hypermatrix.contract_apply_succ]
  have hcond (t : Fin (l + 1) → V ⊕ S) :
      (∃ u v : V, G.Adj u v ∧
          Hypergraph.tupleMultiset (Fin.cons (Sum.inr k) t) = multiUpliftEdge p u v) ↔
        ∃ u v : V, G.Adj u v ∧ Hypergraph.tupleMultiset t = multiUpliftEdge p' u v := by
    rw [tupleMultiset_cons]
    have hedge_eq (u v : V) :
        multiUpliftEdge p u v = Sum.inr k ::ₘ multiUpliftEdge p' u v := by
      rw [multiUpliftEdge_def, multiUpliftEdge_def, ← hp'_aux,
        Multiset.cons_swap (Sum.inl v) (Sum.inr k), Multiset.cons_swap (Sum.inl u) (Sum.inr k)]
    constructor <;> rintro ⟨u, v, huv, heq⟩ <;> refine ⟨u, v, huv, ?_⟩
    · rw [hedge_eq] at heq; exact (Multiset.cons_inj_right _).mp heq
    · rw [hedge_eq, heq]
  let edgeSym : Finset (Sym2 V) := G.edgeFinset
  let fib (e : Sym2 V) : Finset (Fin (l + 1) → V ⊕ S) :=
    Finset.univ.filter fun t ↦
      ∃ u v : V, s(u, v) = e ∧ Hypergraph.tupleMultiset t = multiUpliftEdge p' u v
  have hdisj : Set.PairwiseDisjoint (edgeSym : Set (Sym2 V)) fib := by
    intro e₁ _ e₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht₁ ht₂
    rcases (Finset.mem_filter.mp ht₁).2 with ⟨u₁, v₁, rfl, h1⟩
    rcases (Finset.mem_filter.mp ht₂).2 with ⟨u₂, v₂, rfl, h2⟩
    rcases multiUpliftEdge_eq_iff.mp (h1.symm.trans h2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact hne Sym2.eq_swap
  have hsupp :
      (∑ t : Fin (l + 1) → V ⊕ S,
          multiUpliftTensor G p w (Fin.cons (Sum.inr k) t) * ∏ r : Fin (l + 1), c (t r)) =
        ∑ t ∈ edgeSym.biUnion fib, w * ∏ r : Fin (l + 1), c (t r) := by
    simp only [multiUpliftTensor_def, ite_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, edgeSym, fib,
      hcond, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨u, v, huv, heq⟩; exact ⟨s(u, v), huv, u, v, rfl, heq⟩
    · rintro ⟨_, he, u, v, rfl, heq⟩; exact ⟨u, v, he, heq⟩
  rw [hsupp, Finset.sum_biUnion hdisj]
  have hfib_edge (u v : V) (huv : G.Adj u v) :
      ∑ t ∈ fib s(u, v), w * ∏ r : Fin (l + 1), c (t r) =
        w * (p k : ℝ) * omegaFactor p * (c (Sum.inl u) * c (Sum.inl v)) *
          (∏ r : S, c (Sum.inr r) ^ p' r) := by
    have hfib_eq : fib s(u, v) =
        Finset.univ.filter fun t : Fin (l + 1) → V ⊕ S ↦
          Hypergraph.tupleMultiset t = multiUpliftEdge p' u v := by
      ext t; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u', v', heq, ht⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ht
        · rwa [multiUpliftEdge_comm]
      · exact fun ht ↦ ⟨u, v, rfl, ht⟩
    rw [hfib_eq]
    have hterm : ∀ t ∈ Finset.univ.filter (fun t : Fin (l + 1) → V ⊕ S ↦
        Hypergraph.tupleMultiset t = multiUpliftEdge p' u v),
        w * ∏ r : Fin (l + 1), c (t r) =
          w * (c (Sum.inl u) * c (Sum.inl v) * ∏ r : S, c (Sum.inr r) ^ p' r) := fun t ht ↦ by
      rw [prod_of_tupleMultiset_eq c (Finset.mem_filter.mp ht).2, multiUpliftEdge_def,
        Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
        prod_map_multiUpliftAuxMultiset]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard_M : (multiUpliftEdge (V := V) p' u v).card = l + 1 := by
      rw [card_multiUpliftEdge, hp'_sum]
      have hl1 : 1 ≤ l := hpk.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ k))
      omega
    have hfib_card :
        (#(Finset.univ.filter fun t : Fin (l + 1) → V ⊕ S ↦
            Hypergraph.tupleMultiset t = multiUpliftEdge p' u v) : ℝ) =
          (p k : ℝ) * omegaFactor p := by
      rw [card_tuples_with_tupleMultiset_eq_real _ hcard_M, omegaFactor_def,
        Fintype.prod_sum_type]
      have hne_uv : u ≠ v := huv.ne
      have hVprod : ∏ x : V,
          ((Multiset.count (Sum.inl x : V ⊕ S) (multiUpliftEdge p' u v)).factorial : ℝ) = 1 :=
        Finset.prod_eq_one fun x _ ↦ by
          by_cases hxu : x = u <;> by_cases hxv : x = v <;>
            simp [multiUpliftEdge_def, hxu, hxv, hne_uv, Ne.symm hne_uv]
      have hSprod : ∏ r : S,
          ((Multiset.count (Sum.inr r : V ⊕ S) (multiUpliftEdge p' u v)).factorial : ℝ) =
            ∏ r : S, ((p' r).factorial : ℝ) :=
        Finset.prod_congr rfl fun r _ ↦ by
          rw [multiUpliftEdge_def, Multiset.count_cons_of_ne (by simp),
            Multiset.count_cons_of_ne (by simp), count_inr_multiUpliftAuxMultiset]
      have hden1 : (∏ r : S, ((p' r).factorial : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hVprod, one_mul, hSprod, ← hp'_fact, show ∑ r : S, p r = l from rfl]; field_simp
    rw [hfib_card]; ring
  have hquad :
      (2 : ℝ) * ∑ e ∈ edgeSym,
          Sym2.lift ⟨fun u v ↦ c (Sum.inl u) * c (Sum.inl v), fun _ _ ↦ mul_comm _ _⟩ e =
        (c ∘ Sum.inl) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (c ∘ Sum.inl)) := by
    have hsum_adj :
        (c ∘ Sum.inl) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (c ∘ Sum.inl)) =
          ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun q ↦ G.Adj q.1 q.2),
            c (Sum.inl p.1) * c (Sum.inl p.2) := by
      simp only [dotProduct, Matrix.mulVec, Function.comp_apply, Finset.mul_sum,
        Fintype.sum_prod_type, Finset.sum_filter]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        by_cases huv : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply, huv]
    rw [hsum_adj]
    let toSym : V × V → Sym2 V := fun q ↦ s(q.1, q.2)
    have hmaps : ∀ q ∈ (Finset.univ : Finset (V × V)).filter (fun q ↦ G.Adj q.1 q.2),
        toSym q ∈ edgeSym := fun _ hq ↦ SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hq).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have hne : (u, v) ≠ (v, u) := fun h ↦ huv.ne (Prod.mk.inj h).1
      have hfib_uv :
          ((Finset.univ : Finset (V × V)).filter (fun q ↦ G.Adj q.1 q.2)).filter
            (fun q ↦ toSym q = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, toSym, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts
          [huv, huv.symm], h⟩⟩
      rw [hfib_uv, Finset.sum_pair hne]; simp [Sym2.lift_mk]; ring
  have hsum_edges :
      ∑ e ∈ edgeSym, ∑ t ∈ fib e, w * ∏ r : Fin (l + 1), c (t r) =
        w * (p k : ℝ) * omegaFactor p * (∏ r : S, c (Sum.inr r) ^ p' r) *
          ∑ e ∈ edgeSym,
            Sym2.lift ⟨fun u v ↦ c (Sum.inl u) * c (Sum.inl v), fun _ _ ↦ mul_comm _ _⟩ e := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v => rw [hfib_edge u v (SimpleGraph.mem_edgeFinset.mp he), Sym2.lift_mk]; ring
  rw [hsum_edges, ← hp'_prod, ← hquad]; ring

end MultiUpliftContraction

/-! ### Section 3: $\mathcal{Z}$-Eigenvector Correspondence, Existence, and Uniqueness -/

section ZCorrespondence

variable {V S : Type*} [Fintype V] [Fintype S]

/-- For a finite simple graph `G`, positive auxiliary multiplicities `∀ k, 1 ≤ p k`, positive edge
weight `0 < w`, nonzero scalar `lamTil ≠ 0`, and vector `cTil : V ⊕ S → ℝ`, `(lamTil, cTil)` is an
unnormalized $\mathcal{Z}$-eigenpair of `G.multiUpliftTensor p w` if and only if every
`cTil (Sum.inr k) ≠ 0`, `cTil ∘ Sum.inl ≠ 0`, and there exists `lam ≠ 0` such that
`lamTil = w * lam * omegaFactor p * ∏ k, cTil (Sum.inr k) ^ p k`,
`G.adjMatrix ℝ *ᵥ (cTil ∘ Sum.inl) = lam • (cTil ∘ Sum.inl)`, and
`cTil (Sum.inr k) ^ 2 = ((p k : ℝ) / 2) * ((cTil ∘ Sum.inl) ⬝ᵥ (cTil ∘ Sum.inl))` for all `k`. -/
theorem zEigenpair_multiUpliftTensor_iff_of_ne_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : S → ℕ} (hp : ∀ k, 1 ≤ p k) {w : ℝ} (hw : 0 < w) {lamTil : ℝ} (hlamTil : lamTil ≠ 0)
    (cTil : V ⊕ S → ℝ) :
    (multiUpliftTensor G p w).IsZEigenpair lamTil cTil ↔
      (∀ k : S, cTil (Sum.inr k) ≠ 0) ∧
      (cTil ∘ Sum.inl ≠ 0) ∧
      ∃ lam : ℝ,
        lam ≠ 0 ∧
        lamTil = w * lam * omegaFactor p * ∏ k : S, cTil (Sum.inr k) ^ p k ∧
        G.adjMatrix ℝ *ᵥ (cTil ∘ Sum.inl) = lam • (cTil ∘ Sum.inl) ∧
        ∀ k : S,
          cTil (Sum.inr k) ^ 2 = ((p k : ℝ) / 2) * ((cTil ∘ Sum.inl) ⬝ᵥ (cTil ∘ Sum.inl)) := by
  classical
  have hΩ : 0 < omegaFactor p := omegaFactor_pos p
  have hprod_split (k : S) :
      cTil (Sum.inr k) * (cTil (Sum.inr k) ^ (p k - 1) *
        ∏ r ∈ Finset.univ.erase k, cTil (Sum.inr r) ^ p r) =
        ∏ r : S, cTil (Sum.inr r) ^ p r := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (hp k)]
    exact Finset.mul_prod_erase Finset.univ (fun r ↦ cTil (Sum.inr r) ^ p r) (Finset.mem_univ k)
  constructor
  · rintro ⟨hcTil_ne, heq⟩
    have hcTil_zero_of_cV0 (h0 : cTil ∘ Sum.inl = 0) : False := by
      apply hcTil_ne; funext x; cases x with
      | inl i => exact congrFun h0 i
      | inr r =>
        have hr := congrFun heq (Sum.inr r)
        rw [contract_multiUpliftTensor_inr G p w cTil (hp r), h0] at hr
        simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, zero_mul, Pi.smul_apply,
          smul_eq_mul] at hr
        exact (mul_eq_zero.mp hr.symm).resolve_left hlamTil
    have hcS_ne : ∀ k : S, cTil (Sum.inr k) ≠ 0 := fun k hk0 ↦ by
      have hprod0 : ∏ r : S, cTil (Sum.inr r) ^ p r = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk0, zero_pow (by have := hp k; omega)])
      refine hcTil_zero_of_cV0 (funext fun i ↦ ?_)
      have hi := congrFun heq (Sum.inl i)
      rw [contract_multiUpliftTensor_inl, hprod0] at hi
      simp only [mul_zero, zero_mul, Pi.smul_apply, smul_eq_mul] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_left hlamTil
    have hprod_ne : (∏ r : S, cTil (Sum.inr r) ^ p r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (hcS_ne r)
    set P : ℝ := w * omegaFactor p * ∏ r : S, cTil (Sum.inr r) ^ p r
    have hP_ne : P ≠ 0 := mul_ne_zero (mul_ne_zero hw.ne' hΩ.ne') hprod_ne
    set lam : ℝ := lamTil / P
    have hlam_ne : lam ≠ 0 := div_ne_zero hlamTil hP_ne
    have hlamTil_eq : lamTil = w * lam * omegaFactor p * ∏ r : S, cTil (Sum.inr r) ^ p r := by
      rw [(div_mul_cancel₀ lamTil hP_ne).symm]; dsimp only [P]; ring
    have heigV : G.adjMatrix ℝ *ᵥ (cTil ∘ Sum.inl) = lam • (cTil ∘ Sum.inl) := by
      funext i
      have hi := congrFun heq (Sum.inl i)
      rw [contract_multiUpliftTensor_inl] at hi
      simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hi ⊢
      refine mul_left_cancel₀ hP_ne ?_
      rw [hi, hlamTil_eq]; dsimp only [P]; ring
    refine ⟨hcS_ne, hcTil_zero_of_cV0, lam, hlam_ne, hlamTil_eq, heigV, fun k ↦ ?_⟩
    have hk := congrFun heq (Sum.inr k)
    rw [contract_multiUpliftTensor_inr G p w cTil (hp k), heigV, dotProduct_smul, smul_eq_mul] at hk
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    have hmul := congrArg (fun z ↦ cTil (Sum.inr k) * z) hk
    have hlhs :
        cTil (Sum.inr k) * (w * ((p k : ℝ) / 2) * omegaFactor p *
          (lam * ((cTil ∘ Sum.inl) ⬝ᵥ (cTil ∘ Sum.inl))) *
          (cTil (Sum.inr k) ^ (p k - 1) * ∏ r ∈ Finset.univ.erase k, cTil (Sum.inr r) ^ p r)) =
          P * lam * (((p k : ℝ) / 2) * ((cTil ∘ Sum.inl) ⬝ᵥ (cTil ∘ Sum.inl))) := by
      dsimp only [P]; rw [← hprod_split k]; ring
    have hrhs : cTil (Sum.inr k) * (lamTil * cTil (Sum.inr k)) =
        P * lam * (cTil (Sum.inr k) ^ 2) := by rw [hlamTil_eq]; dsimp only [P]; ring
    rw [hlhs, hrhs] at hmul
    exact (mul_left_cancel₀ (mul_ne_zero hP_ne hlam_ne) hmul).symm
  · rintro ⟨-, hcV_ne, lam, -, hlamTil_eq, heigV, hsq⟩
    refine ⟨fun h0 ↦ hcV_ne (funext fun i ↦ congrFun h0 (Sum.inl i)), funext fun x ↦ ?_⟩
    cases x with
    | inl i =>
      rw [contract_multiUpliftTensor_inl, heigV]
      simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, hlamTil_eq]; ring
    | inr k =>
      rw [contract_multiUpliftTensor_inr G p w cTil (hp k), heigV, dotProduct_smul, smul_eq_mul]
      simp only [Pi.smul_apply, smul_eq_mul, hlamTil_eq, ← hprod_split k]
      have hsqk : ((p k : ℝ) / 2) * ((cTil ∘ Sum.inl) ⬝ᵥ (cTil ∘ Sum.inl)) =
          cTil (Sum.inr k) ^ 2 := (hsq k).symm
      linear_combination w * lam * omegaFactor p *
        (cTil (Sum.inr k) ^ (p k - 1) * ∏ r ∈ Finset.univ.erase k, cTil (Sum.inr r) ^ p r) * hsqk

/-- For any nonzero-eigenvalue $\mathcal{Z}$-eigenpair `(lamTil, cTil)` of
`G.multiUpliftTensor p w` with `∀ k, 1 ≤ p k` and `0 < w`, setting
`lam := lamTil / (w * omegaFactor p * ∏ r, cTil (Sum.inr r) ^ p r)`, every auxiliary coordinate
`k : S` satisfies `lam * cTil (Sum.inr k) ^ 2 = ((p k : ℝ) / 2) *
((cTil ∘ Sum.inl) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (cTil ∘ Sum.inl)))`. -/
theorem mul_sq_aux_eq_half_quadForm_of_isZEigenpair {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : S → ℕ} (hp : ∀ k, 1 ≤ p k) {w : ℝ} (hw : 0 < w) {lamTil : ℝ} (hlamTil : lamTil ≠ 0)
    {cTil : V ⊕ S → ℝ} (hz : (multiUpliftTensor G p w).IsZEigenpair lamTil cTil) (k : S) :
    let lam : ℝ := lamTil / (w * omegaFactor p * ∏ r : S, cTil (Sum.inr r) ^ p r)
    lam * cTil (Sum.inr k) ^ 2 =
      ((p k : ℝ) / 2) * ((cTil ∘ Sum.inl) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (cTil ∘ Sum.inl))) := by
  obtain ⟨hcS_ne, -, lam', -, hlamTil_eq, heigV, hsq⟩ :=
    (zEigenpair_multiUpliftTensor_iff_of_ne_zero G hp hw hlamTil cTil).mp hz
  set P : ℝ := w * omegaFactor p * ∏ r : S, cTil (Sum.inr r) ^ p r
  have hP_ne : P ≠ 0 := mul_ne_zero (mul_ne_zero hw.ne' (omegaFactor_pos p).ne')
    (Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (hcS_ne r))
  have hlam_eq : lamTil / P = lam' := by
    rw [div_eq_iff hP_ne, hlamTil_eq]; dsimp only [P]; ring
  dsimp only
  change (lamTil / P) * cTil (Sum.inr k) ^ 2 = _
  rw [hlam_eq, hsq k, heigV, dotProduct_smul, smul_eq_mul]; ring

/-- When a finite simple graph `G` has at least one edge, `∀ k, 1 ≤ p k`, and `0 < w`, a strictly
positive vector `cTil ∈ Hypermatrix.posOrthant (V ⊕ S)` forms an unnormalized
$\mathcal{Z}$-eigenpair `(lamTil, cTil)` of `G.multiUpliftTensor p w` if and only if there exists
`0 < lam` such that `G.adjMatrix ℝ *ᵥ (cTil ∘ Sum.inl) = lam • (cTil ∘ Sum.inl)`,
`cTil (Sum.inr k) = Real.sqrt (((p k : ℝ) / 2) * ((cTil ∘ Sum.inl) ⬝ᵥ (cTil ∘ Sum.inl)))` for all
`k : S`, and `lamTil = w * lam * omegaFactor p * ∏ k, cTil (Sum.inr k) ^ p k`. -/
theorem pos_zEigenpair_multiUpliftTensor_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hEdge : ∃ u v : V, G.Adj u v) {p : S → ℕ} (hp : ∀ k, 1 ≤ p k) {w : ℝ} (hw : 0 < w)
    {cTil : V ⊕ S → ℝ} (hpos : cTil ∈ Hypermatrix.posOrthant (V ⊕ S)) (lamTil : ℝ) :
    (multiUpliftTensor G p w).IsZEigenpair lamTil cTil ↔
      ∃ lam : ℝ,
        0 < lam ∧
        lamTil = w * lam * omegaFactor p * ∏ k : S, cTil (Sum.inr k) ^ p k ∧
        G.adjMatrix ℝ *ᵥ (cTil ∘ Sum.inl) = lam • (cTil ∘ Sum.inl) ∧
        ∀ k : S,
          cTil (Sum.inr k) =
            Real.sqrt (((p k : ℝ) / 2) * ((cTil ∘ Sum.inl) ⬝ᵥ (cTil ∘ Sum.inl))) := by
  have hΩ : 0 < omegaFactor p := omegaFactor_pos p
  have hprod_pos : 0 < ∏ k : S, cTil (Sum.inr k) ^ p k :=
    Finset.prod_pos fun k _ ↦ pow_pos (hpos (Sum.inr k)) _
  constructor
  · intro hz
    obtain ⟨u₀, v₀, huv₀⟩ := hEdge
    have hAu₀ : 0 < (G.adjMatrix ℝ *ᵥ (cTil ∘ Sum.inl)) u₀ := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨v₀, Finset.mem_univ v₀, ?_⟩
      · have hnn : 0 ≤ G.adjMatrix ℝ u₀ j := by
          simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
        exact mul_nonneg hnn (hpos (Sum.inl j)).le
      · simp only [SimpleGraph.adjMatrix_apply, huv₀, ↓reduceIte, Function.comp_apply, one_mul]
        exact hpos (Sum.inl v₀)
    have hlamTil_pos : 0 < lamTil := by
      have hu₀ := congrFun hz.2 (Sum.inl u₀)
      rw [contract_multiUpliftTensor_inl] at hu₀
      simp only [Pi.smul_apply, smul_eq_mul] at hu₀
      exact pos_of_mul_pos_left (hu₀ ▸ mul_pos (mul_pos (mul_pos hw hΩ) hprod_pos) hAu₀)
        (hpos (Sum.inl u₀)).le
    obtain ⟨-, -, lam, -, hlamTil_eq, heigV, hsq⟩ :=
      (zEigenpair_multiUpliftTensor_iff_of_ne_zero G hp hw hlamTil_pos.ne' cTil).mp hz
    have hlam_pos : 0 < lam := by
      have h1 : 0 < w * lam * omegaFactor p * ∏ k : S, cTil (Sum.inr k) ^ p k :=
        hlamTil_eq ▸ hlamTil_pos
      exact pos_of_mul_pos_left (by linarith :
        0 < lam * (w * omegaFactor p * ∏ k : S, cTil (Sum.inr k) ^ p k))
        (mul_pos (mul_pos hw hΩ) hprod_pos).le
    exact ⟨lam, hlam_pos, hlamTil_eq, heigV, fun k ↦ by
      rw [← hsq k, Real.sqrt_sq (hpos (Sum.inr k)).le]⟩
  · rintro ⟨lam, hlam_pos, hlamTil_eq, heigV, hsqrt⟩
    have hlamTil_pos : 0 < lamTil := by
      rw [hlamTil_eq]; exact mul_pos (mul_pos (mul_pos hw hlam_pos) hΩ) hprod_pos
    rw [zEigenpair_multiUpliftTensor_iff_of_ne_zero G hp hw hlamTil_pos.ne' cTil]
    obtain ⟨u₀, -, -⟩ := hEdge
    refine ⟨fun k ↦ (hpos (Sum.inr k)).ne', fun h0 ↦ (hpos (Sum.inl u₀)).ne' (congrFun h0 u₀),
      lam, hlam_pos.ne', hlamTil_eq, heigV, fun k ↦ ?_⟩
    have hdot_nn : 0 ≤ (cTil ∘ Sum.inl) ⬝ᵥ (cTil ∘ Sum.inl) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    rw [hsqrt k, Real.sq_sqrt (mul_nonneg (by positivity) hdot_nn)]

/-- If a simple graph `G` is connected on a nontrivial finite vertex type `V`, `p : S → ℕ`
satisfies `∀ k, 1 ≤ p k`, and `0 < w`, then `G.multiUpliftTensor p w` admits a unique strictly
positive `Z₂`-eigenvector `cTil`, given in terms of `u := Matrix.perronVec (G.adjMatrix ℝ)` and
`l := ∑ k, p k` by `cTil (Sum.inl v) = Real.sqrt (2 / (l + 2)) * u v` and
`cTil (Sum.inr k) = Real.sqrt (p k / (l + 2))`. -/
theorem existsUnique_pos_z2Eigenpair_multiUpliftTensor [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {p : S → ℕ} (hp : ∀ k, 1 ≤ p k) {w : ℝ} (hw : 0 < w) :
    ∃! cTil : V ⊕ S → ℝ,
      cTil ∈ Hypermatrix.posOrthant (V ⊕ S) ∧
        ∃ lamTil : ℝ, (multiUpliftTensor G p w).IsZ2Eigenpair lamTil cTil := by
  classical
  set l : ℕ := ∑ k : S, p k
  set m : ℝ := (l : ℝ) + 2
  have hm_pos : 0 < m := by positivity
  have hIrr : (G.adjMatrix ℝ).IsIrreducible := hG.isIrreducible_adjMatrix
  have hEdge : ∃ u v : V, G.Adj u v := by
    obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
    obtain ⟨w_walk⟩ := hG v₀ v₁
    cases w_walk with
    | nil => exact absurd rfl hne
    | cons hadj _ => exact ⟨_, _, hadj⟩
  set u : V → ℝ := Matrix.perronVec (G.adjMatrix ℝ)
  have hu_pos : ∀ i, 0 < u i := Matrix.perronVec_pos hIrr
  have hu_norm : u ⬝ᵥ u = 1 := Matrix.perronVec_dotProduct_self hIrr
  have hu_eig : G.adjMatrix ℝ *ᵥ u = Matrix.perronRoot (G.adjMatrix ℝ) • u :=
    Matrix.mulVec_perronVec hIrr
  have hρ_pos : 0 < Matrix.perronRoot (G.adjMatrix ℝ) :=
    Matrix.perronRoot_pos_of_isIrreducible hIrr
  let c0 : V ⊕ S → ℝ
    | Sum.inl v => Real.sqrt (2 / m) * u v
    | Sum.inr k => Real.sqrt ((p k : ℝ) / m)
  have hc0_pos : c0 ∈ Hypermatrix.posOrthant (V ⊕ S) := fun x ↦ by
    cases x with
    | inl v => exact mul_pos (Real.sqrt_pos.mpr (div_pos two_pos hm_pos)) (hu_pos v)
    | inr k => exact Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (hp k)) hm_pos)
  have hc0_V : c0 ∘ Sum.inl = Real.sqrt (2 / m) • u := funext fun _ ↦ rfl
  have hc0_dotV : (c0 ∘ Sum.inl) ⬝ᵥ (c0 ∘ Sum.inl) = 2 / m := by
    rw [hc0_V, smul_dotProduct, dotProduct_smul, hu_norm, smul_eq_mul, smul_eq_mul, mul_one,
      Real.mul_self_sqrt (div_nonneg zero_le_two hm_pos.le)]
  have hc0_norm : c0 ⬝ᵥ c0 = 1 := by
    rw [dotProduct, Fintype.sum_sum_type]
    have hS : ∑ k : S, c0 (Sum.inr k) * c0 (Sum.inr k) = (l : ℝ) / m := by
      have hterm (k : S) : c0 (Sum.inr k) * c0 (Sum.inr k) = (p k : ℝ) / m :=
        Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg _) hm_pos.le)
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_div]; simp [l]
    rw [show (∑ v : V, c0 (Sum.inl v) * c0 (Sum.inl v)) = 2 / m from hc0_dotV, hS, ← add_div,
      add_comm (2 : ℝ) (l : ℝ), div_self hm_pos.ne']
  set lam0 : ℝ :=
    w * Matrix.perronRoot (G.adjMatrix ℝ) * omegaFactor p * ∏ k : S, c0 (Sum.inr k) ^ p k
  have hc0_z2 : (multiUpliftTensor G p w).IsZ2Eigenpair lam0 c0 :=
    ⟨hc0_norm, ((pos_zEigenpair_multiUpliftTensor_iff G hEdge hp hw hc0_pos lam0).mpr
      ⟨Matrix.perronRoot (G.adjMatrix ℝ), hρ_pos, rfl,
        by rw [hc0_V, Matrix.mulVec_smul, hu_eig, smul_comm], fun k ↦ by
          rw [hc0_dotV]; change Real.sqrt ((p k : ℝ) / m) = Real.sqrt ((p k : ℝ) / 2 * (2 / m))
          congr 1; ring⟩).2⟩
  refine ⟨c0, ⟨hc0_pos, lam0, hc0_z2⟩, ?_⟩
  rintro cTil ⟨hcTil_pos, lamTil, hz2⟩
  obtain ⟨lam, -, -, heigV, hsqrt⟩ :=
    (pos_zEigenpair_multiUpliftTensor_iff G hEdge hp hw hcTil_pos lamTil).mp hz2.isZEigenpair
  have hcV_ne : cTil ∘ Sum.inl ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nontrivial V›.to_nonempty
    exact fun h ↦ (hcTil_pos (Sum.inl v₀)).ne' (congrFun h v₀)
  obtain ⟨α, hα_pos, hα_eq⟩ :=
    hIrr.exists_pos_eq_smul_of_mulVec_eq_smul hu_pos hu_eig
      (fun i ↦ (hcTil_pos (Sum.inl i)).le) hcV_ne heigV
  have hα_comp : cTil ∘ Sum.inl = α • u := hα_eq
  have hdotV : (cTil ∘ Sum.inl) ⬝ᵥ (cTil ∘ Sum.inl) = α ^ 2 := by
    rw [hα_comp, smul_dotProduct, dotProduct_smul, hu_norm, smul_eq_mul, smul_eq_mul, mul_one, sq]
  have hS_sq (k : S) : cTil (Sum.inr k) * cTil (Sum.inr k) = ((p k : ℝ) / 2) * α ^ 2 := by
    rw [hsqrt k, hdotV, Real.mul_self_sqrt (by positivity)]
  have hnorm1 : α ^ 2 * (m / 2) = 1 := by
    have h1 := hz2.1
    rw [dotProduct, Fintype.sum_sum_type] at h1
    have hVsum : ∑ v : V, cTil (Sum.inl v) * cTil (Sum.inl v) = α ^ 2 := hdotV
    have hSsum : ∑ k : S, cTil (Sum.inr k) * cTil (Sum.inr k) = ((l : ℝ) / 2) * α ^ 2 := by
      rw [Finset.sum_congr rfl fun k _ ↦ hS_sq k, ← Finset.sum_mul, ← Finset.sum_div]; simp [l]
    rw [hVsum, hSsum] at h1; dsimp only [m]; linarith
  have hα_sq : α ^ 2 = 2 / m := by rw [eq_div_iff hm_pos.ne']; linarith
  have hα_val : α = Real.sqrt (2 / m) := by rw [← Real.sqrt_sq hα_pos.le, hα_sq]
  funext x
  cases x with
  | inl v =>
    simpa [c0, hα_val, Function.comp_apply, Pi.smul_apply, smul_eq_mul] using congrFun hα_eq v
  | inr k =>
    rw [hsqrt k, hdotV, hα_sq]
    change Real.sqrt ((p k : ℝ) / 2 * (2 / m)) = Real.sqrt ((p k : ℝ) / m)
    congr 1; ring

/-- If a simple graph `G` is connected on a nontrivial finite vertex type `V`, `p : S → ℕ`
satisfies `∀ k, 1 ≤ p k`, and `0 < w`, then `G.multiUpliftTensor p w` admits a unique strictly
positive `Z₁`-eigenvector. -/
theorem existsUnique_pos_z1Eigenpair_multiUpliftTensor [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {p : S → ℕ} (hp : ∀ k, 1 ≤ p k) {w : ℝ} (hw : 0 < w) :
    ∃! cTil : V ⊕ S → ℝ,
      cTil ∈ Hypermatrix.posOrthant (V ⊕ S) ∧
        ∃ lamTil : ℝ, (multiUpliftTensor G p w).IsZ1Eigenpair lamTil cTil := by
  obtain ⟨c2, ⟨hc2_pos, lam2, hz2⟩, huniq2⟩ :=
    existsUnique_pos_z2Eigenpair_multiUpliftTensor hG hp hw
  have hS1_pos : 0 < ∑ x : V ⊕ S, c2 x :=
    Finset.sum_pos (fun x _ ↦ hc2_pos x) Finset.univ_nonempty
  set α : ℝ := (∑ x : V ⊕ S, c2 x)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr hS1_pos
  set c1 : V ⊕ S → ℝ := α • c2
  have hc1_pos : c1 ∈ Hypermatrix.posOrthant (V ⊕ S) := fun x ↦ mul_pos hα_pos (hc2_pos x)
  have hc1_l1 : ∑ x : V ⊕ S, |c1 x| = 1 := by
    rw [Finset.sum_congr rfl fun x _ ↦ abs_of_pos (hc1_pos x)]
    simp only [c1, α, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hS1_pos.ne']
  have hsmul := hz2.isZEigenpair.smul (by omega : 2 ≤ (∑ k : S, p k) + 2) hα_pos.ne'
  refine ⟨c1, ⟨hc1_pos, _, hc1_l1, hsmul.2⟩, ?_⟩
  rintro cTil ⟨hcTil_pos, lamTil, hz1⟩
  have hdot_pos : 0 < cTil ⬝ᵥ cTil :=
    Finset.sum_pos (fun x _ ↦ mul_pos (hcTil_pos x) (hcTil_pos x)) Finset.univ_nonempty
  set β : ℝ := (Real.sqrt (cTil ⬝ᵥ cTil))⁻¹
  have hβ_pos : 0 < β := inv_pos.mpr (Real.sqrt_pos.mpr hdot_pos)
  have hnorm_scaled : (β • cTil) ⬝ᵥ (β • cTil) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsq := Real.mul_self_sqrt hdot_pos.le
    have hne : Real.sqrt (cTil ⬝ᵥ cTil) ≠ 0 := (Real.sqrt_pos.mpr hdot_pos).ne'
    dsimp only [β]; field_simp; linarith [hsq]
  have hscaled_z := hz1.isZEigenpair.smul (by omega : 2 ≤ (∑ k : S, p k) + 2) hβ_pos.ne'
  have hβ_eq_c2 : β • cTil = c2 :=
    huniq2 (β • cTil) ⟨fun x ↦ mul_pos hβ_pos (hcTil_pos x), _, hnorm_scaled, hscaled_z.2⟩
  have hcTil_eq : cTil = β⁻¹ • c2 := by
    rw [← hβ_eq_c2, smul_smul, inv_mul_cancel₀ hβ_pos.ne', one_smul]
  have hsum1 : ∑ x : V ⊕ S, cTil x = 1 := by simpa [fun x ↦ abs_of_pos (hcTil_pos x)] using hz1.1
  rw [hcTil_eq] at hsum1
  have hβinv_eq : β⁻¹ = α := eq_inv_of_mul_eq_one_left
    (by simpa [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] using hsum1)
  rw [hcTil_eq, hβinv_eq]

/-- For the `4`-uniform multi-uplift of a finite simple graph `G` by two distinct auxiliary
vertices with multiplicities `![1, 1]` and uniform edge weight `1 / 12`, contracting against
`c : V ⊕ Fin 2 → ℝ` at an original vertex `Sum.inl i` yields
`(1 / 2) * c (Sum.inr 0) * c (Sum.inr 1) * (G.adjMatrix ℝ *ᵥ (c ∘ Sum.inl)) i`. -/
theorem contract_fourUniform_twoAux (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V ⊕ Fin 2 → ℝ) (i : V) :
    Hypermatrix.contract (multiUpliftTensor G (![1, 1] : Fin 2 → ℕ) (1 / 12 : ℝ)) c (Sum.inl i) =
      (1 / 2 : ℝ) * c (Sum.inr 0) * c (Sum.inr 1) * (G.adjMatrix ℝ *ᵥ (c ∘ Sum.inl)) i := by
  rw [contract_multiUpliftTensor_inl]
  have hΩ : omegaFactor (![1, 1] : Fin 2 → ℕ) = 6 := by
    rw [omegaFactor_def]
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hprod : ∏ k : Fin 2, c (Sum.inr k) ^ (![1, 1] : Fin 2 → ℕ) k =
      c (Sum.inr 0) * c (Sum.inr 1) := by simp [Fin.prod_univ_two]
  rw [hΩ, hprod]; ring

end ZCorrespondence

end SimpleGraph

end Papers.arxiv_2310_20335
