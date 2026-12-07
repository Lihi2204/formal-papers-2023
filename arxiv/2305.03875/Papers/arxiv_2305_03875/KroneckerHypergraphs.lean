module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Pickard, Can Chen, Cooper Stansbury,
   Amit Surana, Anthony M. Bloch, Indika Rajapakse, "Kronecker Product of Tensors and
   Hypergraphs: Structure and Dynamics", arXiv:2305.03875v4, https://arxiv.org/abs/2305.03875,
   DOI: https://doi.org/10.1137/23m1592547. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.KroneckerProduct
public import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius
public import Papers.arxiv_2305_03875.TensorPreliminaries
import Mathlib.Data.Nat.Factorial.Cast

/-!
# Kronecker Hypergraph Structure, Eigenvector Centrality, and Clique Expansions

Formalization of Section 3.1.1 and Section 3.2 (`main.tex`,
lines 595–769) of Pickard, Chen, Stansbury, Surana, Bloch, and Rajapakse,
*Kronecker Product of Tensors and Hypergraphs: Structure and Dynamics* (`arXiv:2305.03875v4`), on
`Hypergraph V`, `Hypergraph.kroneckerProd`, and `Hypermatrix k V ℝ`.

## Main declarations

- **Structure, centrality & co-occurrence (Section 3.1.1, Defs 3.1–3.3 & Eq. 3.1)**:
  `contract_adjTensor_one_eq`, `isRegularOfDegree_iff_contract_adjTensor_one`,
  `IsHEigenvectorCentrality`, `IsHEigenvectorCentrality.eq_spectralRadius`,
  `isHEigenvectorCentrality_one_of_isRegularOfDegree`, `IsZEigenvectorCentrality`,
  `isZEigenvectorCentrality_uniform_of_isRegularOfDegree`, `pairCodegree`,
  `pairCodegree_pos_iff_primalGraph_adj`, `contractPair_adjTensor_one`,
  `sum_adjTensor_last_modes`, `primalGraph_adj_iff_contractPair_adjTensor_pos`.
- **Unweighted `k ≥ 3` Kronecker hypergraph counterexamples (`main.tex:604, 609–614, 690–744`)**:
  `not_exists_hypergraph_adjTensor_eq_kronecker_singleEdgeCube_three`,
  `not_exists_isUniform_adjTensor_eq_kronecker_singleEdgeCube_three`,
  `singleEdgeCube_three_kroneckerProd_degree_counterexample`,
  `adjTensor_kroneckerProd_eq_kronecker_iff`.
- **Kronecker hypergraph properties (Section 3.2, Def. 3.5 & Props 3.3–3.7)**:
  `kroneckerProd_vertexSet_and_edgeSet_iff`, `mem_kroneckerProd_edgeFinset_iff_range`,
  `card_edgeFinset_kroneckerProd`, `adjTensor_kroneckerProd_eq`, `nonempty_iso_kroneckerProd_comm`,
  `degree_kroneckerProd_eq`, `isRegularOfDegree_kroneckerProd`,
  `contract_adjTensor_kroneckerProd_one`, `contract_kronecker_adjTensor_one`,
  `IsHEigenvectorCentrality.kroneckerProd`, `IsZEigenvectorCentrality.kroneckerProd`,
  `primalGraph_kroneckerProd_eq`, `contractPair_adjTensor_kroneckerProd_one`,
  `pairCodegree_kroneckerProd_of_ne`, `pairCodegree_kroneckerProd`,
  `signlessLapTensor_kroneckerProd_of_le_two`, `contract_degTensor_kroneckerProd_kroneckerVec`,
  `contract_lapTensor_kroneckerProd_one`, `signlessLapSpectralRadius_kroneckerProd`.
-/

public section

open Hypermatrix Hypergraph
open scoped Finset

namespace Papers.arxiv_2305_03875

/-! ### Section 1: Hypergraph structure, eigenvector centrality, and clique co-occurrence -/

section StructureAndCentrality
variable {V : Type*} [Fintype V]

/-- Vectorized all-ones contraction identity (`main.tex:618–621`, Eq. `(3.1)`): contracting
`H.adjTensor k` with `1` yields `fun v ↦ (H.degree v : ℝ)` (`1 ≤ k`). -/
theorem contract_adjTensor_one_eq {k : ℕ} (hk : 1 ≤ k) {H : Hypergraph V} (hU : H.IsUniform k) :
    Hypermatrix.contract (H.adjTensor k) (1 : V → ℝ) = fun v ↦ (H.degree v : ℝ) :=
  funext fun v ↦ H.contract_adjTensor_one hk hU v
/-- Bundled structural verification for `H.adjTensor k` (`1 ≤ k`, Def. 3.1 & Eq. `(3.1)`). -/
theorem adjTensor_isSymmetric_and_isNonneg_and_contract_one {k : ℕ} (hk : 1 ≤ k)
    {H : Hypergraph V} (hU : H.IsUniform k) :
    (H.adjTensor k).IsSymmetric ∧ (H.adjTensor k).IsNonneg ∧
      Hypermatrix.contract (H.adjTensor k) (fun _ ↦ 1) = fun v ↦ (H.degree v : ℝ) :=
  ⟨H.isSymmetric_adjTensor k, H.isNonneg_adjTensor k, contract_adjTensor_one_eq hk hU⟩
/-- Tensor characterization of `d`-regularity for `k`-uniform `H` (`1 ≤ k`, `V(H) = Set.univ`). -/
theorem isRegularOfDegree_iff_contract_adjTensor_one {k : ℕ} (hk : 1 ≤ k)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k) (d : ℕ) :
    H.IsRegularOfDegree d ↔
      Hypermatrix.contract (H.adjTensor k) (1 : V → ℝ) = fun _ ↦ (d : ℝ) := by
  rw [H.isRegularOfDegree_iff_of_vertexSet_eq_univ hV d, contract_adjTensor_one_eq hk hU,
    funext_iff]
  exact forall_congr' fun _ ↦ (Nat.cast_inj (R := ℝ)).symm
/-- Tensor characterization of regularity for `k`-uniform `H` (`1 ≤ k`, `V(H) = Set.univ`). -/
theorem isRegular_iff_exists_contract_adjTensor_one {k : ℕ} (hk : 1 ≤ k)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k) :
    H.IsRegular ↔
      ∃ d : ℕ, Hypermatrix.contract (H.adjTensor k) (1 : V → ℝ) = fun _ ↦ (d : ℝ) := by
  rw [isRegular_iff]
  exact exists_congr fun d ↦ isRegularOfDegree_iff_contract_adjTensor_one hk hV hU d

/-- `c : V → ℝ` is an *H-eigenvector centrality vector* of `H` at order `k` (`main.tex:623–626`,
Def. 3.2) if `c > 0` entrywise and `(lam, c)` is an H-eigenpair of `H.adjTensor k`. -/
def IsHEigenvectorCentrality (H : Hypergraph V) (k : ℕ) (lam : ℝ) (c : V → ℝ) : Prop :=
  (∀ v : V, 0 < c v) ∧ (H.adjTensor k).IsEigenvector lam c
theorem isHEigenvectorCentrality_def (H : Hypergraph V) (k : ℕ) (lam : ℝ) (c : V → ℝ) :
    IsHEigenvectorCentrality H k lam c =
      ((∀ v : V, 0 < c v) ∧ (H.adjTensor k).IsEigenvector lam c) := by rfl
@[simp, grind =] theorem isHEigenvectorCentrality_iff (H : Hypergraph V) (k : ℕ) (lam : ℝ)
    (c : V → ℝ) : IsHEigenvectorCentrality H k lam c ↔
      (∀ v : V, 0 < c v) ∧ (H.adjTensor k).IsEigenvector lam c := by rfl
/-- Positive scalar multiples of an H-eigenvector centrality vector (`1 ≤ k`) preserve `lam`. -/
theorem IsHEigenvectorCentrality.smul_pos {k : ℕ} (hk : 1 ≤ k) {H : Hypergraph V}
    {lam a : ℝ} (ha : 0 < a) {c : V → ℝ} (hc : IsHEigenvectorCentrality H k lam c) :
    IsHEigenvectorCentrality H k lam (a • c) :=
  ⟨fun v ↦ mul_pos ha (hc.1 v), hc.2.smul hk ha.ne'⟩
/-- Every H-eigenvector centrality vector (`2 ≤ k`, `[Nonempty V]`) has `lam = spectralRadius`. -/
theorem IsHEigenvectorCentrality.eq_spectralRadius [Nonempty V] {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} {lam : ℝ} {c : V → ℝ} (hc : IsHEigenvectorCentrality H k lam c) :
    lam = H.spectralRadius k :=
  spectralRadius_def k H ▸ Hypermatrix.eq_spectralRadius_of_isEigenvector_of_mem_posOrthant hk
    (H.isSymmetric_adjTensor k) (H.isNonneg_adjTensor k) hc.1 hc.2
/-- On nonempty `V` with `V(H) = Set.univ`, `1` is an H-eigenvector centrality vector of any
`d`-regular `k`-uniform hypergraph (`1 ≤ k`) with eigenvalue `(d : ℝ)`. -/
theorem isHEigenvectorCentrality_one_of_isRegularOfDegree [Nonempty V] {k d : ℕ} (hk : 1 ≤ k)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k)
    (hd : H.IsRegularOfDegree d) : IsHEigenvectorCentrality H k (d : ℝ) (1 : V → ℝ) := by
  refine ⟨fun _ ↦ zero_lt_one, fun h0 ↦ ?_, ?_⟩
  · obtain ⟨v₀⟩ := ‹Nonempty V›; simpa using congrFun h0 v₀
  · rw [(isRegularOfDegree_iff_contract_adjTensor_one hk hV hU d).mp hd]; funext _; simp

/-- `c : V → ℝ` is a *Z-eigenvector centrality vector* of `H` at order `k` (`main.tex:623–626`,
Def. 3.2) if `c > 0` entrywise and `(lam, c)` is a Z-eigenpair of `H.adjTensor k`. -/
def IsZEigenvectorCentrality (H : Hypergraph V) (k : ℕ) (lam : ℝ) (c : V → ℝ) : Prop :=
  (∀ v : V, 0 < c v) ∧ IsZEigenpair (H.adjTensor k) lam c
theorem isZEigenvectorCentrality_def (H : Hypergraph V) (k : ℕ) (lam : ℝ) (c : V → ℝ) :
    IsZEigenvectorCentrality H k lam c =
      ((∀ v : V, 0 < c v) ∧ IsZEigenpair (H.adjTensor k) lam c) := by rfl
@[simp, grind =] theorem isZEigenvectorCentrality_iff (H : Hypergraph V) (k : ℕ) (lam : ℝ)
    (c : V → ℝ) : IsZEigenvectorCentrality H k lam c ↔
      (∀ v : V, 0 < c v) ∧ IsZEigenpair (H.adjTensor k) lam c := by rfl
/-- On nonempty `V` with `V(H) = Set.univ`, `fun _ ↦ 1 / √|V|` is a Z-eigenvector centrality vector
of any `d`-regular `k`-uniform hypergraph (`2 ≤ k`) with eigenvalue `(d : ℝ) / (√|V|) ^ (k - 2)`. -/
theorem isZEigenvectorCentrality_uniform_of_isRegularOfDegree [Nonempty V] {k d : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k)
    (hd : H.IsRegularOfDegree d) :
    IsZEigenvectorCentrality H k ((d : ℝ) / Real.sqrt (Fintype.card V) ^ (k - 2))
      (fun _ : V ↦ 1 / Real.sqrt (Fintype.card V)) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  refine ⟨fun _ ↦ one_div_pos.mpr hsqrt_pos, (isZEigenpair_iff _ _ _).mpr ⟨?_, ?_⟩⟩
  · simp only [one_div, inv_pow, Real.sq_sqrt hn_pos.le, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]; exact mul_inv_cancel₀ hn_pos.ne'
  · have hu_smul : (fun _ : V ↦ 1 / Real.sqrt n) = (1 / Real.sqrt n) • (1 : V → ℝ) :=
      funext fun _ ↦ by simp
    rw [hu_smul, Hypermatrix.contract_smul_right (by omega),
      (isRegularOfDegree_iff_contract_adjTensor_one (by omega) hV hU d).mp hd]
    funext _; simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ, one_div_pow]; field_simp [hsqrt_pos.ne']
end StructureAndCentrality

section PairCodegreeAndCliqueContraction

private def vertexLink {V : Type*} (H : Hypergraph V) (u : V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {f : Set V | u ∉ f ∧ insert u f ∈ E(H)}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _
private theorem isUniform_vertexLink {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hU : H.IsUniform (r + 2)) (u : V) : (vertexLink H u).IsUniform (r + 1) := by
  rintro f ⟨hu, hins⟩
  have hfin : f.Finite := (hU.finite_of_mem hins).subset (Set.subset_insert u f)
  have hcard := hU.ncard_eq hins
  rw [Set.ncard_insert_of_notMem hu hfin] at hcard; exact ⟨hfin, by omega⟩
private theorem range_cons_mem_iff_vertexLink {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hU : H.IsUniform (r + 2)) (u : V) (t : Fin (r + 1) → V) :
    Set.range (Fin.cons u t) ∈ E(H) ↔ Set.range t ∈ E(vertexLink H u) := by
  rw [Fin.range_cons]
  refine ⟨fun hE ↦ ⟨fun hu ↦ ?_, hE⟩, fun hL ↦ hL.2⟩
  have hcard : (Set.range t).ncard = r + 2 := by
    simpa [Set.insert_eq_of_mem hu] using hU.ncard_eq hE
  have hle : (Set.range t).ncard ≤ r + 1 := by
    rw [← Set.image_univ]; exact (Set.ncard_image_le (Set.toFinite Set.univ)).trans (by simp)
  omega

variable {V : Type*} [Fintype V]

/-- Hyperedge co-occurrence (pair codegree) count `#{e ∈ H.edgeFinset | u ∈ e ∧ v ∈ e}`
(`main.tex:635`). -/
noncomputable def pairCodegree (H : Hypergraph V) (u v : V) : ℕ := by
  classical exact #{e ∈ H.edgeFinset | u ∈ e ∧ v ∈ e}
theorem pairCodegree_def (H : Hypergraph V) (u v : V) :
    pairCodegree H u v = by classical exact #{e ∈ H.edgeFinset | u ∈ e ∧ v ∈ e} := by rfl
/-- Explicit `Finset.filter` expression for `pairCodegree H u v` under `[DecidableEq V]`. -/
theorem pairCodegree_eq_card_filter [DecidableEq V] (H : Hypergraph V) (u v : V) :
    pairCodegree H u v = #{e ∈ H.edgeFinset | u ∈ e ∧ v ∈ e} := by
  classical rw [pairCodegree_def]; congr 1; apply Finset.filter_congr_decidable
/-- Symmetry of `pairCodegree`. -/
theorem pairCodegree_comm (H : Hypergraph V) (u v : V) :
    pairCodegree H u v = pairCodegree H v u := by classical simp only [pairCodegree_def, and_comm]
/-- On the diagonal `u = v`, `pairCodegree H u u` equals `H.degree u`. -/
@[simp, grind =] theorem pairCodegree_self (H : Hypergraph V) (u : V) :
    pairCodegree H u u = H.degree u := by
  classical rw [pairCodegree_def, ← H.card_incEdgeFinset u]; congr 1; ext e; simp
/-- Off-diagonal positivity of `pairCodegree H u v` characterizes adjacency in `H.primalGraph`
(`main.tex:630–635`, Def. 3.3). -/
@[simp] theorem pairCodegree_pos_iff_primalGraph_adj {H : Hypergraph V} {u v : V} (huv : u ≠ v) :
    0 < pairCodegree H u v ↔ H.primalGraph.Adj u v := by
  classical
  rw [pairCodegree_def, Finset.card_pos, primalGraph_adj, and_iff_right huv]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨e, he, hu, hv⟩ ↦ ?_⟩
  · rcases Finset.mem_filter.mp hs with ⟨hsE, hu, hv⟩
    exact ⟨(s : Set V), mem_edgeFinset.mp hsE, hu, hv⟩
  · exact ⟨(Set.toFinite e).toFinset, Finset.mem_filter.mpr
      ⟨mem_edgeFinset.mpr (by simpa using he), by simpa using hu, by simpa using hv⟩⟩
/-- For `u ≠ v`, `pairCodegree H u v = 0` iff `¬ H.primalGraph.Adj u v`. -/
theorem pairCodegree_eq_zero_iff_not_primalGraph_adj {H : Hypergraph V} {u v : V} (huv : u ≠ v) :
    pairCodegree H u v = 0 ↔ ¬ H.primalGraph.Adj u v := by
  rw [← pairCodegree_pos_iff_primalGraph_adj huv]; omega

private theorem contractPair_adjTensor_eq_vertexLink_degree {r : ℕ} {H : Hypergraph V}
    (hU : H.IsUniform (r + 2)) (u v : V) :
    contractPair (H.adjTensor (r + 2)) (1 : V → ℝ) u v =
      ((vertexLink H u).degree v : ℝ) / ((r + 1 : ℕ) : ℝ) := by
  classical
  have hr_ne : ((r.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hterm (m : Fin r → V) :
      H.adjTensor (r + 2) (Fin.cons u (Fin.cons v m)) * ∏ j : Fin r, (1 : V → ℝ) (m j) =
        (1 / ((r + 1 : ℕ) : ℝ)) *
          ((vertexLink H u).adjTensor (r + 1) (Fin.cons v m) * ∏ j : Fin r, (1 : V → ℝ) (m j)) := by
    simp only [adjTensor_apply, range_cons_mem_iff_vertexLink hU u (Fin.cons v m),
      show r + 2 - 1 = r + 1 by omega, Nat.add_sub_cancel, Pi.one_apply, Finset.prod_const_one,
      mul_one]
    split_ifs
    · simp only [Nat.factorial_succ, Nat.cast_mul]; field_simp [hr_ne]
    · ring
  rw [contractPair_apply_add_two, Finset.sum_congr rfl fun m _ ↦ hterm m,
    ← Finset.mul_sum, ← Hypermatrix.contract_apply_succ,
    (vertexLink H u).contract_adjTensor_one (Nat.succ_pos r) (isUniform_vertexLink hU u) v,
    one_div_mul_eq_div]
/-- Diagonal vanishing of `contractPair (H.adjTensor k) 1 u u` for `k`-uniform `H` (`2 ≤ k`). -/
theorem contractPair_adjTensor_one_diag {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hU : H.IsUniform k) (u : V) :
    contractPair (H.adjTensor k) (1 : V → ℝ) u u = 0 := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [contractPair_adjTensor_eq_vertexLink_degree hU u u]
  have hdeg0 : (vertexLink H u).degree u = 0 := by
    rw [← (vertexLink H u).card_incEdgeFinset u]
    suffices (vertexLink H u).incEdgeFinset u = ∅ by simp [this]
    ext s; simp only [mem_incEdgeFinset, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hu, -⟩, hus⟩; exact hu hus
  simp [hdeg0]
/-- Off-diagonal `(k - 2)`-mode all-ones contraction formula (`2 ≤ k`, `u ≠ v`, `main.tex:762`). -/
theorem contractPair_adjTensor_one_of_ne {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hU : H.IsUniform k) {u v : V} (huv : u ≠ v) :
    contractPair (H.adjTensor k) (1 : V → ℝ) u v =
      (pairCodegree H u v : ℝ) / ((k - 1 : ℕ) : ℝ) := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [contractPair_adjTensor_eq_vertexLink_degree hU u v, show r + 2 - 1 = r + 1 by omega]
  suffices (vertexLink H u).degree v = pairCodegree H u v by rw [this]
  rw [← (vertexLink H u).card_incEdgeFinset v, pairCodegree_eq_card_filter H u v]
  refine Finset.card_bij (fun s _ ↦ insert u s)
    (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_) (fun e he ↦ ?_)
  · rcases mem_incEdgeFinset.mp hs with ⟨⟨_, hins⟩, hvs⟩
    exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (by simpa using hins),
      Finset.mem_insert_self u s, Finset.mem_insert_of_mem hvs⟩
  · have hu₁ : u ∉ s₁ := (mem_incEdgeFinset.mp hs₁).1.1
    have hu₂ : u ∉ s₂ := (mem_incEdgeFinset.mp hs₂).1.1
    simpa [Finset.erase_insert hu₁, Finset.erase_insert hu₂] using
      congrArg (fun t : Finset V ↦ t.erase u) heq
  · rcases Finset.mem_filter.mp he with ⟨heE, hue, hve⟩
    refine ⟨e.erase u, mem_incEdgeFinset.mpr ⟨⟨by simp, ?_⟩,
      Finset.mem_erase.mpr ⟨huv.symm, hve⟩⟩, Finset.insert_erase hue⟩
    simpa [Finset.coe_erase, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hue] using
      mem_edgeFinset.mp heE
/-- Complete `(k - 2)`-mode all-ones contraction identity for `H.adjTensor k` (`2 ≤ k`). -/
theorem contractPair_adjTensor_one [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hU : H.IsUniform k) (u v : V) :
    contractPair (H.adjTensor k) (1 : V → ℝ) u v =
      if u = v then 0 else (pairCodegree H u v : ℝ) / ((k - 1 : ℕ) : ℝ) := by
  by_cases huv : u = v
  · subst huv; simp [contractPair_adjTensor_one_diag hk hU]
  · simp [huv, contractPair_adjTensor_one_of_ne hk hU huv]
/-- Explicit sum over the last `k - 2` modes of `H.adjTensor k` at `(u, v)` (`2 ≤ k`). -/
theorem sum_adjTensor_last_modes [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hU : H.IsUniform k) (u v : V) :
    (∑ m : Fin (k - 2) → V,
      H.adjTensor k (fun j ↦ Hypermatrix.consIdx u (Hypermatrix.consIdx v m)
        (Fin.cast (Nat.sub_add_cancel hk).symm j))) =
      if u = v then 0 else (pairCodegree H u v : ℝ) / ((k - 1 : ℕ) : ℝ) := by
  rw [← contractPair_one_apply_of_two_le hk, contractPair_adjTensor_one hk hU]
/-- Support characterization of `H.primalGraph` via `contractPair (H.adjTensor k) 1` (`2 ≤ k`). -/
theorem primalGraph_adj_iff_contractPair_adjTensor_pos {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hU : H.IsUniform k) (u v : V) :
    H.primalGraph.Adj u v ↔ 0 < contractPair (H.adjTensor k) (1 : V → ℝ) u v := by
  classical
  rw [contractPair_adjTensor_one hk hU]
  by_cases huv : u = v
  · subst huv; simp
  · have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [huv, ↓reduceIte, div_pos_iff_of_pos_right hk1, Nat.cast_pos,
      pairCodegree_pos_iff_primalGraph_adj huv]
end PairCodegreeAndCliqueContraction

/-! ### Section 2: Unweighted `k ≥ 3` Kronecker hypergraph counterexamples -/

section KroneckerCounterexamples

/-- **Impossibility counterexample (`k = 3`, `Fin 3 × Fin 3`, `main.tex:690–696`)**: no unweighted
hypergraph `H` satisfies `H.adjTensor 3 = A(singleEdgeCube 3) ⊗ A(singleEdgeCube 3)`. -/
theorem not_exists_hypergraph_adjTensor_eq_kronecker_singleEdgeCube_three :
    ¬ ∃ H : Hypergraph (Fin 3 × Fin 3),
      H.adjTensor 3 = Hypermatrix.kronecker ((singleEdgeCube 3).adjTensor 3)
        ((singleEdgeCube 3).adjTensor 3) := by
  rintro ⟨H, heq⟩
  let m : Fin 3 → Fin 3 × Fin 3 := fun i ↦ (i, i)
  have hm := congrFun heq m
  have hr : Set.range (Prod.fst ∘ m) = Set.univ := by
    ext x; exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ⟨x, rfl⟩⟩
  have hs : Set.range (Prod.snd ∘ m) = Set.univ := hr
  simp only [adjTensor_apply, Hypermatrix.kronecker_apply, hr, hs,
    mem_singleEdgeCube_edgeSet_iff, Nat.reduceLeDiff, true_and, ↓reduceIte] at hm
  by_cases hmem : Set.range m ∈ E(H) <;> norm_num [hmem, Nat.factorial] at hm
/-- **Uniform impossibility counterexample (`k = 3`, `Fin 3 × Fin 3`)**: no unweighted `3`-uniform
`H` satisfies `H.adjTensor 3 = A(singleEdgeCube 3) ⊗ A(singleEdgeCube 3)`. -/
theorem not_exists_isUniform_adjTensor_eq_kronecker_singleEdgeCube_three :
    ¬ ∃ H : Hypergraph (Fin 3 × Fin 3), H.IsUniform 3 ∧
      H.adjTensor 3 = Hypermatrix.kronecker ((singleEdgeCube 3).adjTensor 3)
        ((singleEdgeCube 3).adjTensor 3) :=
  fun ⟨H, _, heq⟩ ↦ not_exists_hypergraph_adjTensor_eq_kronecker_singleEdgeCube_three ⟨H, heq⟩
/-- **Degree & regularity counterexample (`k = 3`, `Fin 3`, `main.tex:733–744`)**:
`singleEdgeCube 3` is `3`-uniform and `1`-regular, yet its unweighted Kronecker square has degree
`2 ≠ 1 * 1` at every vertex and is `2`-regular (`¬ IsRegularOfDegree 1`). -/
theorem singleEdgeCube_three_kroneckerProd_degree_counterexample :
    (singleEdgeCube 3).IsUniform 3 ∧ (singleEdgeCube 3).IsRegularOfDegree 1 ∧
      (∀ p : Fin 3 × Fin 3,
        ((singleEdgeCube 3).kroneckerProd (singleEdgeCube 3)).degree p = 2 ∧
          ((singleEdgeCube 3).kroneckerProd (singleEdgeCube 3)).degree p ≠
            (singleEdgeCube 3).degree p.1 * (singleEdgeCube 3).degree p.2) ∧
      ((singleEdgeCube 3).kroneckerProd (singleEdgeCube 3)).IsRegularOfDegree 2 ∧
      ¬ ((singleEdgeCube 3).kroneckerProd (singleEdgeCube 3)).IsRegularOfDegree 1 := by
  have hReg1 := isRegularOfDegree_singleEdgeCube (k := 3) (by decide)
  have hReg2 := singleEdgeCube_three_kroneckerProd_isRegularOfDegree_two
  refine ⟨isUniform_singleEdgeCube 3, hReg1, fun ⟨u, v⟩ ↦ ?_, hReg2,
    by simpa using not_singleEdgeCube_three_kroneckerProd_isRegularOfDegree_one⟩
  have hdeg2 := hReg2 (u, v) (by simp)
  exact ⟨hdeg2, by rw [hdeg2, hReg1 u (by simp), hReg1 v (by simp)]; decide⟩
end KroneckerCounterexamples

/-! ### Section 3: Kronecker hypergraph structure (Def. 3.5 & Properties 3.3–3.7) -/

section KroneckerHypergraphProperties
variable {V₁ V₂ : Type*}

/-- **Property 3.3 (Node and hyperedge sets of Kronecker hypergraphs)** (`main.tex:702–713`). -/
theorem kroneckerProd_vertexSet_and_edgeSet_iff {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} {k : ℕ}
    (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k) :
    V(H₁.kroneckerProd H₂) = V(H₁) ×ˢ V(H₂) ∧
      ∀ f : Set (V₁ × V₂), f ∈ E(H₁.kroneckerProd H₂) ↔
        ∃ (u : Fin k → V₁) (v : Fin k → V₂),
          Set.range u ∈ E(H₁) ∧ Set.range v ∈ E(H₂) ∧
            f = Set.range (fun i : Fin k ↦ (u i, v i)) :=
  ⟨kroneckerProd_vertexSet H₁ H₂, fun _ ↦ h₁.mem_kroneckerProd_edgeSet_iff_range h₂⟩
/-- Finite `k`-tuple hyperedge characterization of `(H₁.kroneckerProd H₂).edgeFinset`. -/
theorem mem_kroneckerProd_edgeFinset_iff_range [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} {k : ℕ}
    (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k) {f : Finset (V₁ × V₂)} :
    f ∈ (H₁.kroneckerProd H₂).edgeFinset ↔
      ∃ (u : Fin k → V₁) (v : Fin k → V₂),
        Finset.univ.image u ∈ H₁.edgeFinset ∧ Finset.univ.image v ∈ H₂.edgeFinset ∧
          f = Finset.univ.image (fun i : Fin k ↦ (u i, v i)) := by
  rw [mem_edgeFinset, h₁.mem_kroneckerProd_edgeSet_iff_range h₂]
  refine ⟨fun ⟨u, v, hu, hv, hf⟩ ↦ ⟨u, v, ?_, ?_, ?_⟩,
    fun ⟨u, v, hu, hv, hf⟩ ↦ ⟨u, v, ?_, ?_, ?_⟩⟩
  · rw [mem_edgeFinset]; simpa [Finset.coe_image] using hu
  · rw [mem_edgeFinset]; simpa [Finset.coe_image] using hv
  · apply Finset.coe_injective; simpa [Finset.coe_image] using hf
  · rw [mem_edgeFinset] at hu; simpa [Finset.coe_image] using hu
  · rw [mem_edgeFinset] at hv; simpa [Finset.coe_image] using hv
  · subst hf; simp [Finset.coe_image]
/-- Finite edge-finset cardinality `#E(H₁ ⊗ H₂) = #E(H₁) * #E(H₂) * k!` (`main.tex:718`). -/
theorem card_edgeFinset_kroneckerProd [Fintype V₁] [Fintype V₂]
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} {k : ℕ}
    (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k) :
    #(H₁.kroneckerProd H₂).edgeFinset = #H₁.edgeFinset * #H₂.edgeFinset * k.factorial := by
  rw [card_edgeFinset, card_edgeFinset, card_edgeFinset, h₁.kroneckerProd_size h₂]
/-- **Repaired Definition 3.5 (`main.tex:690–696`)**: `A(H₁ ⊗ H₂) = (k - 1)! • (A(H₁) ⊗ A(H₂))`. -/
theorem adjTensor_kroneckerProd_eq {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} {k : ℕ}
    (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k) :
    (H₁.kroneckerProd H₂).adjTensor k =
      ((k - 1).factorial : ℝ) • Hypermatrix.kronecker (H₁.adjTensor k) (H₂.adjTensor k) :=
  h₁.adjTensor_kroneckerProd h₂
/-- For `k ≤ 2`, the unweighted Kronecker hypergraph satisfies `A(H₁ ⊗ H₂) = A(H₁) ⊗ A(H₂)`. -/
theorem adjTensor_kroneckerProd_of_le_two_eq {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} {k : ℕ}
    (hk : k ≤ 2) (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k) :
    (H₁.kroneckerProd H₂).adjTensor k =
      Hypermatrix.kronecker (H₁.adjTensor k) (H₂.adjTensor k) :=
  h₁.adjTensor_kroneckerProd_of_le_two hk h₂
/-- **Exact dichotomy for unscaled adjacency tensors**: for nonempty `k`-uniform `H₁, H₂`,
`(H₁.kroneckerProd H₂).adjTensor k = kronecker (H₁.adjTensor k) (H₂.adjTensor k)` iff `k ≤ 2`. -/
theorem adjTensor_kroneckerProd_eq_kronecker_iff {H₁ : Hypergraph V₁}
    {H₂ : Hypergraph V₂} {k : ℕ} (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k)
    (he₁ : E(H₁).Nonempty) (he₂ : E(H₂).Nonempty) :
    (H₁.kroneckerProd H₂).adjTensor k =
      Hypermatrix.kronecker (H₁.adjTensor k) (H₂.adjTensor k) ↔ k ≤ 2 := by
  refine ⟨fun heq ↦ ?_, fun hk ↦ h₁.adjTensor_kroneckerProd_of_le_two hk h₂⟩
  classical
  obtain ⟨e₁, hmem₁⟩ := he₁; obtain ⟨e₂, hmem₂⟩ := he₂
  let _ : Fintype e₁ := (h₁.finite_of_mem hmem₁).fintype
  let _ : Fintype e₂ := (h₂.finite_of_mem hmem₂).fintype
  let α : Fin k ≃ e₁ := (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, h₁.ncard_eq hmem₁])).symm
  let β : Fin k ≃ e₂ := (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, h₂.ncard_eq hmem₂])).symm
  let m : Fin k → V₁ × V₂ := fun i ↦ ((α i : V₁), (β i : V₂))
  have hr₁ : Set.range (Prod.fst ∘ m) = e₁ := by
    ext x; simp only [Set.mem_range, Function.comp_apply, m]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (α i).2, fun hx ↦ ⟨α.symm ⟨x, hx⟩, by simp⟩⟩
  have hr₂ : Set.range (Prod.snd ∘ m) = e₂ := by
    ext y; simp only [Set.mem_range, Function.comp_apply, m]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (β i).2, fun hy ↦ ⟨β.symm ⟨y, hy⟩, by simp⟩⟩
  have hm := congrFun (heq.symm.trans (h₁.adjTensor_kroneckerProd h₂)) m
  simp only [Hypermatrix.kronecker_apply, Pi.smul_apply, smul_eq_mul, adjTensor_apply,
    hr₁, hr₂, hmem₁, hmem₂, ↓reduceIte] at hm
  have hfact_ne : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod_ne : (1 / ((k - 1).factorial : ℝ)) * (1 / ((k - 1).factorial : ℝ)) ≠ 0 :=
    mul_ne_zero (one_div_ne_zero hfact_ne) (one_div_ne_zero hfact_ne)
  have hone : ((k - 1).factorial : ℝ) = 1 := mul_right_cancel₀ hprod_ne (by linarith)
  have hle : k - 1 ≤ 1 :=
    Nat.factorial_eq_one.mp (Nat.cast_injective (R := ℝ) (by simpa using hone))
  omega
/-- **Property 3.4 (Commutativity isomorphism)** (`main.tex:722–729`). -/
theorem nonempty_iso_kroneckerProd_comm (H₁ : Hypergraph V₁) (H₂ : Hypergraph V₂) :
    Nonempty ((H₁.kroneckerProd H₂).Iso (H₂.kroneckerProd H₁)) := ⟨kroneckerProdComm H₁ H₂⟩
/-- **Repaired Property 3.5 (Vertex degree of `H₁.kroneckerProd H₂`)** (`main.tex:733–744`). -/
theorem degree_kroneckerProd_eq {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} {k : ℕ}
    (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k) (u : V₁) (v : V₂) :
    (H₁.kroneckerProd H₂).degree (u, v) = (k - 1).factorial * H₁.degree u * H₂.degree v :=
  h₁.kroneckerProd_degree h₂ u v
/-- **Repaired Property 3.5 (Regularity of `H₁.kroneckerProd H₂`)** (`main.tex:733–744`). -/
theorem isRegularOfDegree_kroneckerProd {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} {k r s : ℕ}
    (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k)
    (hr : H₁.IsRegularOfDegree r) (hs : H₂.IsRegularOfDegree s) :
    (H₁.kroneckerProd H₂).IsRegularOfDegree ((k - 1).factorial * r * s) :=
  hr.kroneckerProd h₁ h₂ hs
/-- **Property 3.7 (Clique expansion of Kronecker hypergraphs)** (`main.tex:755–766`). -/
theorem primalGraph_kroneckerProd_eq {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} {k : ℕ}
    (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k) :
    (H₁.kroneckerProd H₂).primalGraph = H₁.primalGraph.tensorProd H₂.primalGraph :=
  h₁.primalGraph_kroneckerProd h₂

section FiniteKronecker
variable [Fintype V₁] [Fintype V₂]

/-- All-ones contraction of `(H₁.kroneckerProd H₂).adjTensor k` (`1 ≤ k`). -/
theorem contract_adjTensor_kroneckerProd_one {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    {k : ℕ} (hk : 1 ≤ k) (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k) :
    Hypermatrix.contract ((H₁.kroneckerProd H₂).adjTensor k) (1 : V₁ × V₂ → ℝ) =
      ((k - 1).factorial : ℝ) •
        Hypermatrix.kroneckerVec (fun u ↦ (H₁.degree u : ℝ)) (fun v ↦ (H₂.degree v : ℝ)) := by
  rw [contract_adjTensor_one_eq hk h₁.kroneckerProd]; funext ⟨u, v⟩
  simp [h₁.kroneckerProd_degree h₂ u v, mul_assoc]
/-- **Unscaled tensor degree contraction identity** (`main.tex:740–742`, `1 ≤ k`). -/
theorem contract_kronecker_adjTensor_one {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    {k : ℕ} (hk : 1 ≤ k) (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k) :
    Hypermatrix.contract (Hypermatrix.kronecker (H₁.adjTensor k) (H₂.adjTensor k))
        (1 : V₁ × V₂ → ℝ) =
      Hypermatrix.kroneckerVec (fun u ↦ (H₁.degree u : ℝ)) (fun v ↦ (H₂.degree v : ℝ)) := by
  rw [← kroneckerVec_one_one, Hypermatrix.contract_kronecker,
    contract_adjTensor_one_eq hk h₁, contract_adjTensor_one_eq hk h₂]
/-- For `r`-regular `H₁` and `s`-regular `H₂` (`1 ≤ k`, `V = Set.univ`), `A(H₁) ⊗ A(H₂)` has
constant all-ones contraction `r * s`. -/
theorem contract_kronecker_adjTensor_one_of_isRegularOfDegree {H₁ : Hypergraph V₁}
    {H₂ : Hypergraph V₂} {k r s : ℕ} (hk : 1 ≤ k)
    (hV₁ : V(H₁) = Set.univ) (hV₂ : V(H₂) = Set.univ)
    (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k)
    (hr : H₁.IsRegularOfDegree r) (hs : H₂.IsRegularOfDegree s) :
    Hypermatrix.contract (Hypermatrix.kronecker (H₁.adjTensor k) (H₂.adjTensor k))
        (1 : V₁ × V₂ → ℝ) = fun _ ↦ ((r * s : ℕ) : ℝ) := by
  rw [contract_kronecker_adjTensor_one hk h₁ h₂]; funext ⟨u, v⟩
  rw [Hypermatrix.kroneckerVec_apply, hr u (by simp [hV₁]), hs v (by simp [hV₂]), Nat.cast_mul]
/-- **Property 3.6 (H-eigenvector centrality of `H₁.kroneckerProd H₂`)** (`main.tex:746–753`). -/
theorem IsHEigenvectorCentrality.kroneckerProd {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    {k : ℕ} (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k)
    {lam₁ lam₂ : ℝ} {c₁ : V₁ → ℝ} {c₂ : V₂ → ℝ}
    (hc₁ : IsHEigenvectorCentrality H₁ k lam₁ c₁)
    (hc₂ : IsHEigenvectorCentrality H₂ k lam₂ c₂) :
    IsHEigenvectorCentrality (H₁.kroneckerProd H₂) k
      (((k - 1).factorial : ℝ) * lam₁ * lam₂) (Hypermatrix.kroneckerVec c₁ c₂) :=
  ⟨Hypermatrix.kroneckerVec_mem_posOrthant hc₁.1 hc₂.1, by
    rw [mul_assoc]; exact h₁.isEigenvector_adjTensor_kroneckerProd h₂ hc₁.2 hc₂.2⟩
/-- Unscaled `k ≤ 2` H-eigenvector centrality of `H₁.kroneckerProd H₂`. -/
theorem IsHEigenvectorCentrality.kroneckerProd_of_le_two {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    {k : ℕ} (hk : k ≤ 2) (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k)
    {lam₁ lam₂ : ℝ} {c₁ : V₁ → ℝ} {c₂ : V₂ → ℝ}
    (hc₁ : IsHEigenvectorCentrality H₁ k lam₁ c₁)
    (hc₂ : IsHEigenvectorCentrality H₂ k lam₂ c₂) :
    IsHEigenvectorCentrality (H₁.kroneckerProd H₂) k (lam₁ * lam₂)
      (Hypermatrix.kroneckerVec c₁ c₂) := by
  simpa [Nat.factorial_eq_one.mpr (show k - 1 ≤ 1 by omega)] using hc₁.kroneckerProd h₁ h₂ hc₂
/-- **H-eigenvector centrality for the unscaled tensor Kronecker product `A(H₁) ⊗ A(H₂)`**. -/
theorem IsHEigenvectorCentrality.kronecker_adjTensor {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    {k : ℕ} {lam₁ lam₂ : ℝ} {c₁ : V₁ → ℝ} {c₂ : V₂ → ℝ}
    (hc₁ : IsHEigenvectorCentrality H₁ k lam₁ c₁)
    (hc₂ : IsHEigenvectorCentrality H₂ k lam₂ c₂) :
    (∀ p : V₁ × V₂, 0 < Hypermatrix.kroneckerVec c₁ c₂ p) ∧
      (Hypermatrix.kronecker (H₁.adjTensor k) (H₂.adjTensor k)).IsEigenvector
        (lam₁ * lam₂) (Hypermatrix.kroneckerVec c₁ c₂) :=
  ⟨Hypermatrix.kroneckerVec_mem_posOrthant hc₁.1 hc₂.1, hc₁.2.kronecker hc₂.2⟩
/-- **Property 3.6 (Z-eigenvector centrality of `H₁.kroneckerProd H₂`)** (`main.tex:746–753`). -/
theorem IsZEigenvectorCentrality.kroneckerProd {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    {k : ℕ} (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k)
    {lam₁ lam₂ : ℝ} {c₁ : V₁ → ℝ} {c₂ : V₂ → ℝ}
    (hc₁ : IsZEigenvectorCentrality H₁ k lam₁ c₁)
    (hc₂ : IsZEigenvectorCentrality H₂ k lam₂ c₂) :
    IsZEigenvectorCentrality (H₁.kroneckerProd H₂) k
      (((k - 1).factorial : ℝ) * lam₁ * lam₂) (Hypermatrix.kroneckerVec c₁ c₂) := by
  refine ⟨Hypermatrix.kroneckerVec_mem_posOrthant hc₁.1 hc₂.1, ?_⟩
  rw [h₁.adjTensor_kroneckerProd h₂, mul_assoc]; exact (hc₁.2.kronecker hc₂.2).smul_left _
/-- Unscaled `k ≤ 2` Z-eigenvector centrality of `H₁.kroneckerProd H₂`. -/
theorem IsZEigenvectorCentrality.kroneckerProd_of_le_two {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    {k : ℕ} (hk : k ≤ 2) (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k)
    {lam₁ lam₂ : ℝ} {c₁ : V₁ → ℝ} {c₂ : V₂ → ℝ}
    (hc₁ : IsZEigenvectorCentrality H₁ k lam₁ c₁)
    (hc₂ : IsZEigenvectorCentrality H₂ k lam₂ c₂) :
    IsZEigenvectorCentrality (H₁.kroneckerProd H₂) k (lam₁ * lam₂)
      (Hypermatrix.kroneckerVec c₁ c₂) := by
  simpa [Nat.factorial_eq_one.mpr (show k - 1 ≤ 1 by omega)] using hc₁.kroneckerProd h₁ h₂ hc₂
/-- **Z-eigenvector centrality for the unscaled tensor Kronecker product `A(H₁) ⊗ A(H₂)`**. -/
theorem IsZEigenvectorCentrality.kronecker_adjTensor {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    {k : ℕ} {lam₁ lam₂ : ℝ} {c₁ : V₁ → ℝ} {c₂ : V₂ → ℝ}
    (hc₁ : IsZEigenvectorCentrality H₁ k lam₁ c₁)
    (hc₂ : IsZEigenvectorCentrality H₂ k lam₂ c₂) :
    (∀ p : V₁ × V₂, 0 < Hypermatrix.kroneckerVec c₁ c₂ p) ∧
      IsZEigenpair (Hypermatrix.kronecker (H₁.adjTensor k) (H₂.adjTensor k))
        (lam₁ * lam₂) (Hypermatrix.kroneckerVec c₁ c₂) :=
  ⟨Hypermatrix.kroneckerVec_mem_posOrthant hc₁.1 hc₂.1, hc₁.2.kronecker hc₂.2⟩
/-- Unscaled `(k - 2)`-mode all-ones contraction identity for `A(H₁) ⊗ A(H₂)` (`main.tex:762`). -/
theorem contractPair_kronecker_adjTensor_one (H₁ : Hypergraph V₁) (H₂ : Hypergraph V₂)
    (k : ℕ) (p q : V₁ × V₂) :
    contractPair (Hypermatrix.kronecker (H₁.adjTensor k) (H₂.adjTensor k))
        (1 : V₁ × V₂ → ℝ) p q =
      contractPair (H₁.adjTensor k) (1 : V₁ → ℝ) p.1 q.1 *
        contractPair (H₂.adjTensor k) (1 : V₂ → ℝ) p.2 q.2 := by
  rw [← kroneckerVec_one_one, contractPair_kronecker]
/-- Scaled `(k - 2)`-mode all-ones contraction identity for `H₁.kroneckerProd H₂`. -/
theorem contractPair_adjTensor_kroneckerProd_one {H₁ : Hypergraph V₁}
    {H₂ : Hypergraph V₂} {k : ℕ} (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k) (p q : V₁ × V₂) :
    contractPair ((H₁.kroneckerProd H₂).adjTensor k) (1 : V₁ × V₂ → ℝ) p q =
      ((k - 1).factorial : ℝ) *
        (contractPair (H₁.adjTensor k) (1 : V₁ → ℝ) p.1 q.1 *
          contractPair (H₂.adjTensor k) (1 : V₂ → ℝ) p.2 q.2) := by
  rw [h₁.adjTensor_kroneckerProd h₂, contractPair_smul_left, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, contractPair_kronecker_adjTensor_one]
/-- Distinct pairs `p ≠ q` sharing a coordinate have zero `pairCodegree` in `H₁ ⊗ H₂` (`2 ≤ k`). -/
theorem pairCodegree_kroneckerProd_eq_zero_of_fst_eq_or_snd_eq
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} {k : ℕ} (hk : 2 ≤ k)
    (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k) {p q : V₁ × V₂} (hpq : p ≠ q)
    (hcoord : p.1 = q.1 ∨ p.2 = q.2) :
    pairCodegree (H₁.kroneckerProd H₂) p q = 0 := by
  have hId := contractPair_adjTensor_kroneckerProd_one h₁ h₂ p q
  rw [contractPair_adjTensor_one_of_ne hk h₁.kroneckerProd hpq] at hId
  have hk1 : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases hcoord with h1 | h2
  · rw [h1, contractPair_adjTensor_one_diag hk h₁, zero_mul, mul_zero] at hId
    exact Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp hId).resolve_right hk1)
  · rw [h2, contractPair_adjTensor_one_diag hk h₂, mul_zero, mul_zero] at hId
    exact Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp hId).resolve_right hk1)
/-- **Off-diagonal pair codegree of `H₁.kroneckerProd H₂` (`2 ≤ k`, `p.1 ≠ q.1`, `p.2 ≠ q.2`)**. -/
theorem pairCodegree_kroneckerProd_of_ne {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    {k : ℕ} (hk : 2 ≤ k) (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k) {p q : V₁ × V₂}
    (hp₁ : p.1 ≠ q.1) (hp₂ : p.2 ≠ q.2) :
    pairCodegree (H₁.kroneckerProd H₂) p q =
      (k - 2).factorial * pairCodegree H₁ p.1 q.1 * pairCodegree H₂ p.2 q.2 := by
  have hpq : p ≠ q := fun h ↦ hp₁ (congrArg Prod.fst h)
  have hId := contractPair_adjTensor_kroneckerProd_one h₁ h₂ p q
  rw [contractPair_adjTensor_one_of_ne hk h₁.kroneckerProd hpq,
    contractPair_adjTensor_one_of_ne hk h₁ hp₁,
    contractPair_adjTensor_one_of_ne hk h₂ hp₂] at hId
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega] at hId ⊢
  have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  have hcast : ((pairCodegree (H₁.kroneckerProd H₂) p q : ℕ) : ℝ) =
      ((r.factorial * pairCodegree H₁ p.1 q.1 * pairCodegree H₂ p.2 q.2 : ℕ) : ℝ) := by
    rw [Nat.factorial_succ] at hId; push_cast at hId ⊢; field_simp [hr1_ne] at hId; linarith
  exact Nat.cast_injective hcast
/-- Complete piecewise `pairCodegree` formula for `H₁.kroneckerProd H₂` (`2 ≤ k`). -/
theorem pairCodegree_kroneckerProd [DecidableEq V₁] [DecidableEq V₂]
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} {k : ℕ} (hk : 2 ≤ k)
    (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k) (p q : V₁ × V₂) :
    pairCodegree (H₁.kroneckerProd H₂) p q =
      if p = q then (k - 1).factorial * H₁.degree p.1 * H₂.degree p.2
      else if p.1 = q.1 ∨ p.2 = q.2 then 0
      else (k - 2).factorial * pairCodegree H₁ p.1 q.1 * pairCodegree H₂ p.2 q.2 := by
  by_cases hpq : p = q
  · subst hpq; simp [pairCodegree_self, h₁.kroneckerProd_degree h₂ p.1 p.2]
  · simp only [hpq, ↓reduceIte]
    by_cases hcoord : p.1 = q.1 ∨ p.2 = q.2
    · simp [hcoord, pairCodegree_kroneckerProd_eq_zero_of_fst_eq_or_snd_eq hk h₁ h₂ hpq hcoord]
    · push Not at hcoord
      simp [hcoord.1, hcoord.2, pairCodegree_kroneckerProd_of_ne hk h₁ h₂ hcoord.1 hcoord.2]
end FiniteKronecker

section AdditionalSpectralTensors

/-- Unscaled signless Laplacian Kronecker formula for `k ≤ 2` (`main.tex:768`). -/
theorem signlessLapTensor_kroneckerProd_of_le_two {H₁ : Hypergraph V₁}
    {H₂ : Hypergraph V₂} {k : ℕ} (hk : k ≤ 2) (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k) :
    (H₁.kroneckerProd H₂).signlessLapTensor k =
      Hypermatrix.kronecker (H₁.degTensor k) (H₂.degTensor k) +
        Hypermatrix.kronecker (H₁.adjTensor k) (H₂.adjTensor k) := by
  rw [h₁.signlessLapTensor_kroneckerProd h₂,
    Nat.factorial_eq_one.mpr (show k - 1 ≤ 1 by omega), Nat.cast_one, one_smul]
/-- Contraction of `(H₁.kroneckerProd H₂).degTensor k` against `kroneckerVec x y`. -/
theorem contract_degTensor_kroneckerProd_kroneckerVec [Fintype V₁] [Fintype V₂]
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} {k : ℕ}
    (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k) (x : V₁ → ℝ) (y : V₂ → ℝ) :
    Hypermatrix.contract ((H₁.kroneckerProd H₂).degTensor k) (Hypermatrix.kroneckerVec x y) =
      ((k - 1).factorial : ℝ) • Hypermatrix.kroneckerVec
        (Hypermatrix.contract (H₁.degTensor k) x) (Hypermatrix.contract (H₂.degTensor k) y) := by
  rw [h₁.degTensor_kroneckerProd h₂, Hypermatrix.contract_smul_left, Hypermatrix.contract_kronecker]
/-- All-ones nullspace of Qi's Laplacian contraction `contract (H.lapTensor k) 1 = 0` (`1 ≤ k`). -/
theorem contract_lapTensor_one [Fintype V₁] {H : Hypergraph V₁} {k : ℕ} (hk : 1 ≤ k)
    (hU : H.IsUniform k) : Hypermatrix.contract (H.lapTensor k) (1 : V₁ → ℝ) = 0 := by
  funext v; rw [H.contract_lapTensor_apply hk hU (1 : V₁ → ℝ) v]; simp [H.card_incEdgeFinset v]
/-- All-ones nullspace of Qi's Laplacian tensor of `H₁.kroneckerProd H₂` (`1 ≤ k`). -/
theorem contract_lapTensor_kroneckerProd_one [Fintype V₁] [Fintype V₂]
    {H₁ : Hypergraph V₁} (H₂ : Hypergraph V₂) {k : ℕ} (hk : 1 ≤ k) (h₁ : H₁.IsUniform k) :
    Hypermatrix.contract ((H₁.kroneckerProd H₂).lapTensor k) (1 : V₁ × V₂ → ℝ) = 0 :=
  contract_lapTensor_one hk h₁.kroneckerProd
/-- Signless Laplacian spectral radius of regular Kronecker hypergraphs (`1 ≤ k`). -/
theorem signlessLapSpectralRadius_kroneckerProd [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} {k d₁ d₂ : ℕ}
    (hk : 1 ≤ k) (hV₁ : V(H₁) = Set.univ) (hV₂ : V(H₂) = Set.univ)
    (h₁ : H₁.IsUniform k) (h₂ : H₂.IsUniform k)
    (hd₁ : H₁.IsRegularOfDegree d₁) (hd₂ : H₂.IsRegularOfDegree d₂) :
    (H₁.kroneckerProd H₂).signlessLapSpectralRadius k =
      (((k - 1).factorial : ℝ) / 2) *
        H₁.signlessLapSpectralRadius k * H₂.signlessLapSpectralRadius k := by
  have hV₁₂ : V(H₁.kroneckerProd H₂) = Set.univ := by simp [hV₁, hV₂]
  rw [(hd₁.kroneckerProd h₁ h₂ hd₂).signlessLapSpectralRadius_eq hk hV₁₂ h₁.kroneckerProd,
    hd₁.signlessLapSpectralRadius_eq hk hV₁ h₁,
    hd₂.signlessLapSpectralRadius_eq hk hV₂ h₂]
  push_cast; ring
end AdditionalSpectralTensors
end KroneckerHypergraphProperties

/-! ### Section 4: Nontrivial positive and negative witnesses on `Fin 3` and `Fin 3 × Fin 3` -/

section CentralityAndCodegreeWitnesses

/-- Positive `[Nontrivial]` witness for `IsZEigenpair` on `Fin 3`. -/
theorem exists_isZEigenpair_fin_three :
    ∃ (A : Hypermatrix 3 (Fin 3) ℝ) (lam : ℝ) (x : Fin 3 → ℝ), IsZEigenpair A lam x := by
  refine ⟨unitTensor 3 (Fin 3), 1, ![1, 0, 0],
    (isZEigenpair_iff _ _ _).mpr ⟨by simp [Fin.sum_univ_three], ?_⟩⟩
  funext i; rw [contract_unitTensor_apply (by decide)]; fin_cases i <;> simp
/-- Negative `[Nontrivial]` witness for `IsZEigenpair` on `Fin 3`. -/
theorem exists_not_isZEigenpair_fin_three :
    ∃ (A : Hypermatrix 3 (Fin 3) ℝ) (lam : ℝ) (x : Fin 3 → ℝ), ¬ IsZEigenpair A lam x := by
  refine ⟨unitTensor 3 (Fin 3), 2, ![1, 0, 0], fun h ↦ ?_⟩
  have h0 := congrFun ((isZEigenpair_iff _ _ _).mp h).2 0
  rw [contract_unitTensor_apply (by decide)] at h0; norm_num at h0
/-- `1` on `Fin 3` is an H-eigenvector centrality vector of `singleEdgeCube 3` (`lam = 1`). -/
theorem singleEdgeCube_three_isHEigenvectorCentrality_one :
    IsHEigenvectorCentrality (singleEdgeCube 3) 3 1 (1 : Fin 3 → ℝ) := by
  simpa using isHEigenvectorCentrality_one_of_isRegularOfDegree (by decide)
    (singleEdgeCube_vertexSet 3) (isUniform_singleEdgeCube 3)
    (isRegularOfDegree_singleEdgeCube (k := 3) (by decide))
/-- `1` on `Fin 3 × Fin 3` is an H-eigenvector centrality vector of the Kronecker square of
`singleEdgeCube 3` (`lam = 2`). -/
theorem singleEdgeCube_three_kroneckerProd_isHEigenvectorCentrality_one :
    IsHEigenvectorCentrality ((singleEdgeCube 3).kroneckerProd (singleEdgeCube 3)) 3 2
      (1 : Fin 3 × Fin 3 → ℝ) := by
  simpa [Nat.factorial] using singleEdgeCube_three_isHEigenvectorCentrality_one.kroneckerProd
    (isUniform_singleEdgeCube 3) (isUniform_singleEdgeCube 3)
    singleEdgeCube_three_isHEigenvectorCentrality_one
/-- `fun _ ↦ 1 / √3` is a Z-eigenvector centrality vector of `singleEdgeCube 3` (`lam = 1 / √3`). -/
theorem singleEdgeCube_three_isZEigenvectorCentrality :
    IsZEigenvectorCentrality (singleEdgeCube 3) 3 (1 / Real.sqrt 3)
      (fun _ : Fin 3 ↦ 1 / Real.sqrt 3) := by
  simpa using isZEigenvectorCentrality_uniform_of_isRegularOfDegree (by decide)
    (singleEdgeCube_vertexSet 3) (isUniform_singleEdgeCube 3)
    (isRegularOfDegree_singleEdgeCube (k := 3) (by decide))
/-- Kronecker square of `fun _ ↦ 1 / √3` is a Z-eigenvector centrality vector of
`(singleEdgeCube 3).kroneckerProd (singleEdgeCube 3)` with eigenvalue `2 / 3`. -/
theorem singleEdgeCube_three_kroneckerProd_isZEigenvectorCentrality :
    IsZEigenvectorCentrality ((singleEdgeCube 3).kroneckerProd (singleEdgeCube 3)) 3 (2 / 3)
      (Hypermatrix.kroneckerVec (fun _ : Fin 3 ↦ 1 / Real.sqrt 3)
        (fun _ : Fin 3 ↦ 1 / Real.sqrt 3)) := by
  have h := singleEdgeCube_three_isZEigenvectorCentrality.kroneckerProd
    (isUniform_singleEdgeCube 3) (isUniform_singleEdgeCube 3)
    singleEdgeCube_three_isZEigenvectorCentrality
  have hlam : ((3 - 1).factorial : ℝ) * (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = 2 / 3 := by
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    simp only [show (3 - 1).factorial = 2 by decide, Nat.cast_ofNat]
    rw [show (2 : ℝ) * (1 / Real.sqrt 3) * (1 / Real.sqrt 3) =
      2 / (Real.sqrt 3 * Real.sqrt 3) by ring, hsq]
  rwa [hlam] at h

private theorem contract_singleEdgeCube_three (x : Fin 3 → ℝ) :
    Hypermatrix.contract ((singleEdgeCube 3).adjTensor 3) x 0 = x 1 * x 2 ∧
      Hypermatrix.contract ((singleEdgeCube 3).adjTensor 3) x 1 = x 0 * x 2 := by
  have hinc (i : Fin 3) : (singleEdgeCube 3).incEdgeFinset i = {Finset.univ} := by
    ext s
    simp only [mem_incEdgeFinset, mem_singleEdgeCube_edgeSet_iff, Nat.reduceLeDiff, true_and,
      Finset.coe_eq_univ, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Finset.mem_univ i⟩⟩
  refine ⟨?_, ?_⟩
  · rw [(singleEdgeCube 3).contract_adjTensor_apply (by decide) (isUniform_singleEdgeCube 3),
      hinc 0, Finset.sum_singleton]
    refine (?_ : _ = ∏ v ∈ ({1, 2} : Finset (Fin 3)), x v).trans (Finset.prod_pair (by decide))
    congr 1; ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; fin_cases j <;> decide
  · rw [(singleEdgeCube 3).contract_adjTensor_apply (by decide) (isUniform_singleEdgeCube 3),
      hinc 1, Finset.sum_singleton]
    refine (?_ : _ = ∏ v ∈ ({0, 2} : Finset (Fin 3)), x v).trans (Finset.prod_pair (by decide))
    congr 1; ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; fin_cases j <;> decide
/-- Negative witness for `IsHEigenvectorCentrality` on `singleEdgeCube 3`. -/
theorem not_singleEdgeCube_three_isHEigenvectorCentrality_nonuniform (lam : ℝ) :
    ¬ IsHEigenvectorCentrality (singleEdgeCube 3) 3 lam ![1, 2, 1] := by
  intro hc
  obtain ⟨hc0, hc1⟩ := contract_singleEdgeCube_three ![1, 2, 1]
  have h0 := hc0.symm.trans (congrFun hc.2.2 0)
  have h1 := hc1.symm.trans (congrFun hc.2.2 1)
  simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  norm_num at h0 h1; linarith
/-- Negative witness for `IsZEigenvectorCentrality` on `singleEdgeCube 3`. -/
theorem not_singleEdgeCube_three_isZEigenvectorCentrality_nonuniform (lam : ℝ) :
    ¬ IsZEigenvectorCentrality (singleEdgeCube 3) 3 lam
      ![1 / Real.sqrt 6, 2 / Real.sqrt 6, 1 / Real.sqrt 6] := by
  intro hc
  let x : Fin 3 → ℝ := ![1 / Real.sqrt 6, 2 / Real.sqrt 6, 1 / Real.sqrt 6]
  obtain ⟨hc0, hc1⟩ := contract_singleEdgeCube_three x
  have hcZ := (isZEigenpair_iff _ _ _).mp hc.2
  have h0 : x 1 * x 2 = lam * x 0 := hc0.symm.trans (congrFun hcZ.2 0)
  have h1 : x 0 * x 2 = lam * x 1 := hc1.symm.trans (congrFun hcZ.2 1)
  have hsq6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hx0 : x 1 * x 2 = 2 / 6 := by
    dsimp [x]; rw [show (2 / Real.sqrt 6) * (1 / Real.sqrt 6) =
      2 / (Real.sqrt 6 * Real.sqrt 6) by ring, hsq6]
  have hx1 : x 0 * x 2 = 1 / 6 := by
    dsimp [x]; rw [show (1 / Real.sqrt 6) * (1 / Real.sqrt 6) =
      1 / (Real.sqrt 6 * Real.sqrt 6) by ring, hsq6]
  rw [hx0] at h0; rw [hx1] at h1; dsimp [x] at h0 h1
  have hcomb : (2 : ℝ) * (2 / 6) - 1 / 6 =
      2 * (lam * (1 / Real.sqrt 6)) - lam * (2 / Real.sqrt 6) := by rw [h0, h1]
  rw [show 2 * (lam * (1 / Real.sqrt 6)) - lam * (2 / Real.sqrt 6) = 0 by ring] at hcomb
  norm_num at hcomb
/-- Bundled `[Nontrivial]` positive and negative witnesses for `IsHEigenvectorCentrality`. -/
theorem exists_isHEigenvectorCentrality_and_not :
    (∃ (H : Hypergraph (Fin 3)) (lam : ℝ) (c : Fin 3 → ℝ),
      H.IsUniform 3 ∧ IsHEigenvectorCentrality H 3 lam c) ∧
    (∃ (H : Hypergraph (Fin 3)) (c : Fin 3 → ℝ),
      H.IsUniform 3 ∧ (∀ v, 0 < c v) ∧ ∀ lam, ¬ IsHEigenvectorCentrality H 3 lam c) :=
  ⟨⟨singleEdgeCube 3, 1, 1, isUniform_singleEdgeCube 3,
      singleEdgeCube_three_isHEigenvectorCentrality_one⟩,
   ⟨singleEdgeCube 3, ![1, 2, 1], isUniform_singleEdgeCube 3,
      fun v ↦ by fin_cases v <;> norm_num,
      not_singleEdgeCube_three_isHEigenvectorCentrality_nonuniform⟩⟩
/-- Bundled `[Nontrivial]` positive and negative witnesses for `IsZEigenvectorCentrality`. -/
theorem exists_isZEigenvectorCentrality_and_not :
    (∃ (H : Hypergraph (Fin 3)) (lam : ℝ) (c : Fin 3 → ℝ),
      H.IsUniform 3 ∧ IsZEigenvectorCentrality H 3 lam c) ∧
    (∃ (H : Hypergraph (Fin 3)) (c : Fin 3 → ℝ),
      H.IsUniform 3 ∧ (∀ v, 0 < c v) ∧ ∀ lam, ¬ IsZEigenvectorCentrality H 3 lam c) :=
  ⟨⟨singleEdgeCube 3, 1 / Real.sqrt 3, fun _ ↦ 1 / Real.sqrt 3,
      isUniform_singleEdgeCube 3, singleEdgeCube_three_isZEigenvectorCentrality⟩,
   ⟨singleEdgeCube 3, ![1 / Real.sqrt 6, 2 / Real.sqrt 6, 1 / Real.sqrt 6],
      isUniform_singleEdgeCube 3,
      fun v ↦ by
        have h6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
        fin_cases v <;> dsimp <;> positivity,
      not_singleEdgeCube_three_isZEigenvectorCentrality_nonuniform⟩⟩
/-- Concrete off-diagonal `pairCodegree` values on the Kronecker square of `singleEdgeCube 3`. -/
theorem singleEdgeCube_three_kroneckerProd_pairCodegree_examples :
    pairCodegree ((singleEdgeCube 3).kroneckerProd (singleEdgeCube 3)) (0, 0) (1, 1) = 1 ∧
      pairCodegree ((singleEdgeCube 3).kroneckerProd (singleEdgeCube 3)) (0, 0) (0, 1) = 0 := by
  have hU := isUniform_singleEdgeCube 3
  have h01 : pairCodegree (singleEdgeCube 3) 0 1 = 1 := by
    have hedg : (singleEdgeCube 3).edgeFinset = {Finset.univ} := by ext s; simp
    rw [pairCodegree_eq_card_filter, hedg]; decide
  refine ⟨?_, pairCodegree_kroneckerProd_eq_zero_of_fst_eq_or_snd_eq (by decide) hU hU
    (by decide) (Or.inl rfl)⟩
  rw [pairCodegree_kroneckerProd_of_ne (by decide) hU hU (by decide) (by decide), h01]; decide
end CentralityAndCodegreeWitnesses

end Papers.arxiv_2305_03875
