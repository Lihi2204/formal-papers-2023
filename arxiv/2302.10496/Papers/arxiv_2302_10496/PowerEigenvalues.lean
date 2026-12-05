module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lixiang Chen, Edwin R. van Dam, Changjiang
   Bu, "Spectra of power hypergraphs and signed graphs via parity-closed walks",
   arXiv:2302.10496 (v1), https://arxiv.org/abs/2302.10496v1, DOI:
   https://doi.org/10.1016/j.jcta.2024.105909. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10496.Defs
public import Papers.arxiv_2302_10496.PowerDefs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Eigenvalues and Spectral Radius of `k`-Power Hypergraphs

This module establishes the explicit contraction formulas, the signed-subgraph eigenvalue
characterization, and the spectral radius identity for the `k`-power hypergraph `G^{(k)}` of a
simple graph `G`, using standard Lean axioms:

1. **Contraction formulas**: `contract_powerAdjTensorC_inl`, `contract_powerAdjTensorC_inr`,
   `contract_powerAdjTensor_inl`, and `contract_powerAdjTensor_inr`.
2. **Eigenvalue characterization via signed subgraphs**:
   `isEigenvalue_powerAdjTensorC_three_iff` (for `k = 3`, induced signed subgraphs) and
   `isEigenvalue_powerAdjTensorC_of_four_le_iff` (for `k ≥ 4`, all signed subgraphs).
3. **Squared-eigenvalue containment and power spectral radius**:
   `pow_mem_signedSubgraphSqEigenvalues_of_isEigenvalue`,
   `powerSpectralRadius_pow_eq_adjSpectralRadius_sq`, and
   `powerSpectralRadius_pos_of_connected_nontrivial`.
-/

@[expose] public section

namespace Papers.arxiv_2302_10496

open scoped Finset Matrix Polynomial

/-! ### 1. Contraction Formulas on `G^{(k)}` -/

private theorem injective_of_range_eq_finset {W : Type*} {r : ℕ} {t : Finset W} (ht : #t = r)
    {m : Fin r → W} (hm : Set.range m = (t : Set W)) : Function.Injective m := by
  let f : Fin r → t := fun j ↦ ⟨m j, Finset.mem_coe.mp (hm ▸ Set.mem_range_self j)⟩
  have hsurj : Function.Surjective f := fun ⟨w, hw⟩ ↦ by
    obtain ⟨j, hj⟩ := hm.symm ▸ Finset.mem_coe.mpr hw
    exact ⟨j, Subtype.ext hj⟩
  have hinj : Function.Injective f :=
    ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, by simp [ht]⟩).1
  exact fun _ _ h ↦ hinj (Subtype.ext h)

private theorem range_cons_eq_iff {W : Type*} [DecidableEq W] {r : ℕ} {e : Finset W}
    (he : #e = r + 1) {i : W} (hi : i ∈ e) (m : Fin r → W) :
    Set.range (Fin.cons i m : Fin (r + 1) → W) = (e : Set W) ↔
      Set.range m = ((e.erase i : Finset W) : Set W) := by
  constructor
  · intro h
    have hinj := injective_of_range_eq_finset he h
    ext w
    simp only [Set.mem_range, Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨?_, fun heq ↦ Fin.succ_ne_zero j (hinj (by simpa using heq))⟩
      have hmem : m j ∈ Set.range (Fin.cons i m : Fin (r + 1) → W) := ⟨j.succ, by simp⟩
      exact Finset.mem_coe.mp (h ▸ hmem)
    · rintro ⟨hw, hne⟩
      obtain ⟨j, hj⟩ := h.symm ▸ Finset.mem_coe.mpr hw
      refine j.cases (fun h0 ↦ (hne (by simpa using h0.symm)).elim) (fun j' hj' ↦ ⟨j', ?_⟩) hj
      simpa using hj'
  · intro h
    ext w
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨j, rfl⟩
      refine j.cases (by simpa using hi) (fun j' ↦ ?_)
      have hm : m j' ∈ ((e.erase i : Finset W) : Set W) := h ▸ Set.mem_range_self j'
      exact Finset.erase_subset i e (Finset.mem_coe.mp hm)
    · intro hw
      by_cases hwi : w = i
      · exact ⟨0, by simp [hwi]⟩
      · have hwe : w ∈ ((e.erase i : Finset W) : Set W) :=
          Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwi, hw⟩)
        obtain ⟨j, hj⟩ := h.symm ▸ hwe
        exact ⟨j.succ, by simpa using hj⟩

private theorem card_tuples_range_eq {W : Type*} [Fintype W] {r : ℕ} (t : Finset W)
    (ht : #t = r) :
    #(Finset.univ.filter fun m : Fin r → W ↦ Set.range m = (t : Set W)) = r.factorial := by
  classical
  have heq : #(Finset.univ.filter fun m : Fin r → W ↦ Set.range m = (t : Set W)) =
      Fintype.card (Fin r ≃ t) := by
    refine Finset.card_bij
      (fun (m : Fin r → W) hm ↦ Equiv.ofBijective
        (fun j : Fin r ↦ (⟨m j, Finset.mem_coe.mp
          ((Finset.mem_filter.mp hm).2 ▸ Set.mem_range_self j)⟩ : t))
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun _ _ h ↦ injective_of_range_eq_finset ht (Finset.mem_filter.mp hm).2
            (congrArg Subtype.val h), by simp [ht]⟩))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ funext fun j ↦ congrArg Subtype.val (Equiv.congr_fun h j))
      (fun e _ ↦ ⟨fun j ↦ (e j : W), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        ext v; simp only [Set.mem_range, Finset.mem_coe]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hv ↦ ⟨e.symm ⟨v, hv⟩, by simp⟩⟩⟩,
        by ext j; rfl⟩)
  rw [heq, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [ht])), Fintype.card_fin]

private theorem prod_comp_of_range_eq_finset {W R : Type*} [CommMonoid R] {r : ℕ} {t : Finset W}
    (ht : #t = r) {m : Fin r → W} (hm : Set.range m = (t : Set W)) (x : W → R) :
    ∏ j : Fin r, x (m j) = ∏ v ∈ t, x v :=
  Finset.prod_bij (fun j _ ↦ m j) (fun j _ ↦ Finset.mem_coe.mp (hm ▸ Set.mem_range_self j))
    (fun _ _ _ _ h ↦ injective_of_range_eq_finset ht hm h)
    (fun v hv ↦ by
      obtain ⟨j, hj⟩ := hm.symm ▸ Finset.mem_coe.mpr hv; exact ⟨j, Finset.mem_univ _, hj⟩)
    (fun _ _ ↦ rfl)

private theorem contract_toComplex_adjTensor_apply {W : Type*} [Fintype W] [DecidableEq W] {r : ℕ}
    (hr : 1 ≤ r) {H : Hypergraph W} (hU : H.IsUniform r) (x : W → ℂ) (i : W) :
    Hypermatrix.contract (Hypermatrix.toComplex (H.adjTensor r)) x i =
      ∑ e ∈ H.incEdgeFinset i, ∏ v ∈ e.erase i, x v := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Hypermatrix.contract_apply_succ]
  have hfact_ne : ((m.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  let c : ℂ := 1 / (m.factorial : ℂ)
  have hterm : ∀ t : Fin m → W,
      Hypermatrix.toComplex (H.adjTensor (m + 1)) (Fin.cons i t) * ∏ j : Fin m, x (t j) =
        ∑ e ∈ H.incEdgeFinset i,
          if Set.range (Fin.cons i t : Fin (m + 1) → W) = (e : Set W) then
            c * ∏ j : Fin m, x (t j)
          else 0 := fun t ↦ by
    rw [Hypermatrix.toComplex_apply, Hypergraph.adjTensor_apply, Nat.add_sub_cancel]
    by_cases hE : Set.range (Fin.cons i t : Fin (m + 1) → W) ∈ H.edgeSet
    · let e₀ : Finset W := (Set.toFinite (Set.range (Fin.cons i t : Fin (m + 1) → W))).toFinset
      have he₀_coe : (e₀ : Set W) = Set.range (Fin.cons i t : Fin (m + 1) → W) :=
        Set.Finite.coe_toFinset _
      have he₀_mem : e₀ ∈ H.incEdgeFinset i :=
        Hypergraph.mem_incEdgeFinset.mpr
          ⟨he₀_coe.symm ▸ hE, Finset.mem_coe.mp (he₀_coe ▸ ⟨0, by simp⟩)⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hE).elim), Finset.sum_eq_single e₀]
      · simp [he₀_coe, c]
      · exact fun e _ hne ↦ ite_eq_right_iff.mpr fun heq ↦
          (hne (Finset.coe_injective (heq.symm.trans he₀_coe.symm))).elim
      · exact fun hnot ↦ (hnot he₀_mem).elim
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hE h).elim)]
      simp only [Complex.ofReal_zero, zero_mul]
      exact (Finset.sum_eq_zero fun e he ↦ by
        split_ifs with heq
        · exact (hE (heq.symm ▸ (Hypergraph.mem_incEdgeFinset.mp he).1)).elim
        · rfl).symm
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hie : i ∈ e := (Hypergraph.mem_incEdgeFinset.mp he).2
  have hcard_e : #e = m + 1 :=
    hU.card_eq_of_mem_edgeFinset
      (Hypergraph.mem_edgeFinset.mpr (Hypergraph.mem_incEdgeFinset.mp he).1)
  have hcard_erase : #(e.erase i) = m := by
    rw [Finset.card_erase_of_mem hie, hcard_e, Nat.add_sub_cancel]
  simp_rw [range_cons_eq_iff hcard_e hie]
  rw [← Finset.sum_filter,
    Finset.sum_congr rfl fun t ht ↦ by
      rw [prod_comp_of_range_eq_finset hcard_erase (Finset.mem_filter.mp ht).2 x],
    Finset.sum_const, card_tuples_range_eq (e.erase i) hcard_erase, nsmul_eq_mul, ← mul_assoc]
  simp only [c, mul_one_div_cancel hfact_ne, one_mul]

private theorem powerHyperedgeFinset_eq_insert_union {V : Type*} (G : SimpleGraph V) (k : ℕ)
    [DecidableEq (PowerVert G k)] (e : G.edgeSet) {u v : V} (he : e.1 = s(u, v)) :
    powerHyperedgeFinset G k e =
      insert (Sum.inl u) (insert (Sum.inl v)
        (Finset.univ.image fun j : Fin (k - 2) ↦ (Sum.inr (e, j) : PowerVert G k))) := by
  ext w
  simp only [mem_powerHyperedgeFinset_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
    true_and]
  cases w with
  | inl y =>
    simp [mem_powerHyperedge_inl_iff, he, Sym2.mem_iff]
  | inr p =>
    rcases p with ⟨e', j⟩
    simp only [mem_powerHyperedge_inr_iff, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq, false_or]
    constructor
    · rintro rfl
      exact ⟨j, rfl, rfl⟩
    · rintro ⟨_, rfl, _⟩
      rfl

private theorem prod_erase_inl_powerHyperedgeFinset {V R : Type*} [CommMonoid R]
    (G : SimpleGraph V) (k : ℕ) [DecidableEq (PowerVert G k)] (e : G.edgeSet) {u v : V}
    (he : e.1 = s(u, v)) (x : PowerVert G k → R) :
    ∏ w ∈ (powerHyperedgeFinset G k e).erase (Sum.inl u), x w =
      x (Sum.inl v) * ∏ j : Fin (k - 2), x (Sum.inr (e, j)) := by
  have huv : u ≠ v := G.ne_of_adj (G.mem_edgeSet.mp (he ▸ e.2))
  let S : Finset (PowerVert G k) :=
    Finset.univ.image fun j : Fin (k - 2) ↦ (Sum.inr (e, j) : PowerVert G k)
  have hvS : Sum.inl v ∉ S := by simp [S]
  have herase : (powerHyperedgeFinset G k e).erase (Sum.inl u) = insert (Sum.inl v) S := by
    rw [powerHyperedgeFinset_eq_insert_union G k e he, Finset.erase_insert]
    simp [huv]
  rw [herase, Finset.prod_insert hvS]
  congr 1
  rw [Finset.prod_image]
  intro a _ b _ hab
  simpa using hab

private theorem prod_erase_inr_powerHyperedgeFinset {V R : Type*} [CommMonoid R]
    (G : SimpleGraph V) (k : ℕ) [DecidableEq (PowerVert G k)] (e : G.edgeSet) {u v : V}
    (he : e.1 = s(u, v)) (j : Fin (k - 2)) (x : PowerVert G k → R) :
    ∏ w ∈ (powerHyperedgeFinset G k e).erase (Sum.inr (e, j)), x w =
      x (Sum.inl u) * x (Sum.inl v) * ∏ t ∈ Finset.univ.erase j, x (Sum.inr (e, t)) := by
  have huv : u ≠ v := G.ne_of_adj (G.mem_edgeSet.mp (he ▸ e.2))
  let S : Finset (PowerVert G k) :=
    (Finset.univ.erase j).image fun t : Fin (k - 2) ↦ (Sum.inr (e, t) : PowerVert G k)
  have herase : (powerHyperedgeFinset G k e).erase (Sum.inr (e, j)) =
      insert (Sum.inl u) (insert (Sum.inl v) S) := by
    ext w
    rw [Finset.mem_erase, powerHyperedgeFinset_eq_insert_union G k e he]
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, S,
      Finset.mem_erase]
    cases w with
    | inl y => simp
    | inr p =>
      rcases p with ⟨e', t⟩
      simp only [ne_eq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, false_or]
      constructor
      · rintro ⟨hne, t', rfl, rfl⟩
        exact ⟨t', ⟨fun h ↦ hne ⟨rfl, h⟩, trivial⟩, rfl, rfl⟩
      · rintro ⟨t', ⟨htne, _⟩, rfl, rfl⟩
        exact ⟨fun ⟨_, h⟩ ↦ htne h, t', rfl, rfl⟩
  have hu_not : Sum.inl u ∉ insert (Sum.inl v) S := by simp [huv, S]
  have hv_not : Sum.inl v ∉ S := by simp [S]
  rw [herase, Finset.prod_insert hu_not, Finset.prod_insert hv_not, mul_assoc]
  congr 2
  rw [Finset.prod_image]
  intro a _ b _ hab
  simpa using hab

private theorem incEdgeFinset_powerHypergraph_inr {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (e : G.edgeSet) (j : Fin (k - 2)) :
    (powerHypergraph G k).incEdgeFinset (Sum.inr (e, j)) = {powerHyperedgeFinset G k e} := by
  ext s
  rw [Hypergraph.mem_incEdgeFinset, Finset.mem_singleton, mem_edgeSet_powerHypergraph_iff]
  constructor
  · rintro ⟨⟨e', he'⟩, hmem⟩
    have hin : Sum.inr (e, j) ∈ powerHyperedge G k e' := he' ▸ Finset.mem_coe.mpr hmem
    have hee' : e' = e := mem_powerHyperedge_unique_of_inr hin
    subst hee'
    exact Finset.coe_injective (by rw [coe_powerHyperedgeFinset, he'])
  · rintro rfl
    exact ⟨⟨e, (coe_powerHyperedgeFinset G k e).symm⟩,
      (mem_powerHyperedgeFinset_iff G k e _).mpr ((mem_powerHyperedge_inr_iff G k e _).mpr rfl)⟩

/-- Complex contraction formula of `powerAdjTensorC G k` (`2 ≤ k`) at an original vertex `u`. -/
theorem contract_powerAdjTensorC_inl {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (x : PowerVert G k → ℂ) (u : V) :
    Hypermatrix.contract (powerAdjTensorC G k) x (Sum.inl u) =
      ∑ v : V, if h : G.Adj u v then
        x (Sum.inl v) *
          ∏ j : Fin (k - 2), x (Sum.inr (⟨s(u, v), G.mem_edgeSet.mpr h⟩, j))
      else 0 := by
  classical
  rw [powerAdjTensorC_def, powerAdjTensor_def,
    contract_toComplex_adjTensor_apply (by omega : 1 ≤ k) (isUniform_powerHypergraph G hk)]
  symm
  have hfilt : (∑ v : V, if h : G.Adj u v then
        x (Sum.inl v) * ∏ j : Fin (k - 2), x (Sum.inr (⟨s(u, v), G.mem_edgeSet.mpr h⟩, j))
      else 0) =
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ G.Adj u v), if h : G.Adj u v then
        x (Sum.inl v) * ∏ j : Fin (k - 2), x (Sum.inr (⟨s(u, v), G.mem_edgeSet.mpr h⟩, j))
      else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ ?_
    have hnot : ¬ G.Adj u v := fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [hnot]
  rw [hfilt]
  refine Finset.sum_bij
    (fun v hv ↦ powerHyperedgeFinset G k ⟨s(u, v), G.mem_edgeSet.mpr (Finset.mem_filter.mp hv).2⟩)
    (fun v hv ↦ by
      rw [Hypergraph.mem_incEdgeFinset, mem_edgeSet_powerHypergraph_iff]
      exact ⟨⟨⟨s(u, v), G.mem_edgeSet.mpr (Finset.mem_filter.mp hv).2⟩,
        (coe_powerHyperedgeFinset G k _).symm⟩,
        (mem_powerHyperedgeFinset_iff G k _ _).mpr
          ((mem_powerHyperedge_inl_iff G k _ u).mpr (Sym2.mem_mk_left u v))⟩)
    (fun v₁ hv₁ v₂ hv₂ heq ↦ by
      have hset : powerHyperedge G k ⟨s(u, v₁), G.mem_edgeSet.mpr (Finset.mem_filter.mp hv₁).2⟩ =
          powerHyperedge G k ⟨s(u, v₂), G.mem_edgeSet.mpr (Finset.mem_filter.mp hv₂).2⟩ := by
        have := congrArg (fun s : Finset (PowerVert G k) ↦ (s : Set (PowerVert G k))) heq
        simpa only [coe_powerHyperedgeFinset] using this
      have he : (⟨s(u, v₁), G.mem_edgeSet.mpr (Finset.mem_filter.mp hv₁).2⟩ : G.edgeSet) =
          ⟨s(u, v₂), G.mem_edgeSet.mpr (Finset.mem_filter.mp hv₂).2⟩ :=
        powerHyperedge_injective G k hset
      have hsym : s(u, v₁) = s(u, v₂) := congrArg Subtype.val he
      have hv12 : v₁ ∈ s(u, v₂) := hsym ▸ Sym2.mem_mk_right u v₁
      rcases Sym2.mem_iff.mp hv12 with rfl | h
      · exact ((G.ne_of_adj (Finset.mem_filter.mp hv₁).2) rfl).elim
      · exact h)
    (fun s hs ↦ by
      have hs' := Hypergraph.mem_incEdgeFinset.mp hs
      rcases (mem_edgeSet_powerHypergraph_iff G k _).mp hs'.1 with ⟨⟨e₀, he₀⟩, he⟩
      have hu : u ∈ e₀ :=
        (mem_powerHyperedge_inl_iff G k ⟨e₀, he₀⟩ u).mp (he.symm ▸ Finset.mem_coe.mpr hs'.2)
      induction e₀ using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.mem_edgeSet.mp he₀⟩, ?_⟩
          exact Finset.coe_injective (by rw [coe_powerHyperedgeFinset]; exact he)
        · refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_edgeSet.mp he₀).symm⟩, ?_⟩
          refine Finset.coe_injective ?_
          rw [coe_powerHyperedgeFinset, ← he]
          exact congrArg (powerHyperedge G k) (Subtype.ext Sym2.eq_swap))
    (fun v hv ↦ by
      have huv : G.Adj u v := (Finset.mem_filter.mp hv).2
      simp only [huv, ↓reduceDIte]
      exact (prod_erase_inl_powerHyperedgeFinset G k ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ rfl x).symm)

/-- Complex contraction formula of `powerAdjTensorC G k` (`2 ≤ k`) at a cored vertex `(e, j)`. -/
theorem contract_powerAdjTensorC_inr {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : 2 ≤ k) (x : PowerVert G k → ℂ) (e : G.edgeSet) {u v : V} (he : e.1 = s(u, v))
    (j : Fin (k - 2)) :
    Hypermatrix.contract (powerAdjTensorC G k) x (Sum.inr (e, j)) =
      x (Sum.inl u) * x (Sum.inl v) * ∏ t ∈ Finset.univ.erase j, x (Sum.inr (e, t)) := by
  classical
  rw [powerAdjTensorC_def, powerAdjTensor_def,
    contract_toComplex_adjTensor_apply (by omega : 1 ≤ k) (isUniform_powerHypergraph G hk),
    incEdgeFinset_powerHypergraph_inr, Finset.sum_singleton,
    prod_erase_inr_powerHyperedgeFinset G k e he j x]

/-- Real contraction formula of `powerAdjTensor G k` (`2 ≤ k`) at an original vertex `u`. -/
theorem contract_powerAdjTensor_inl {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (x : PowerVert G k → ℝ) (u : V) :
    Hypermatrix.contract (powerAdjTensor G k) x (Sum.inl u) =
      ∑ v : V, if h : G.Adj u v then
        x (Sum.inl v) *
          ∏ j : Fin (k - 2), x (Sum.inr (⟨s(u, v), G.mem_edgeSet.mpr h⟩, j))
      else 0 := by
  apply Complex.ofReal_injective
  have h := contract_powerAdjTensorC_inl G hk (fun w ↦ (x w : ℂ)) u
  rw [powerAdjTensorC_def, Hypermatrix.contract_toComplex] at h
  rw [h]
  push_cast
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp

/-- Real contraction formula of `powerAdjTensor G k` (`2 ≤ k`) at a cored vertex `(e, j)`. -/
theorem contract_powerAdjTensor_inr {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : 2 ≤ k) (x : PowerVert G k → ℝ) (e : G.edgeSet) {u v : V} (he : e.1 = s(u, v))
    (j : Fin (k - 2)) :
    Hypermatrix.contract (powerAdjTensor G k) x (Sum.inr (e, j)) =
      x (Sum.inl u) * x (Sum.inl v) * ∏ t ∈ Finset.univ.erase j, x (Sum.inr (e, t)) := by
  apply Complex.ofReal_injective
  have h := contract_powerAdjTensorC_inr G hk (fun w ↦ (x w : ℂ)) e he j
  rw [powerAdjTensorC_def, Hypermatrix.contract_toComplex] at h
  rw [h]
  push_cast
  rfl

/-! ### 2. Signed-Subgraph Characterization of Eigenvalues of `G^{(k)}` -/

private theorem isRoot_signedCharpoly_iff {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (π : EdgeSign H) (σ : ℂ) :
    (signedCharpoly ℂ H π).IsRoot σ ↔
      ∃ z : W → ℂ, z ≠ 0 ∧ (signedAdjMatrix ℂ H π).mulVec z = σ • z := by
  rw [Polynomial.IsRoot.def, signedCharpoly_def, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]
  constructor
  · intro h
    funext i
    simpa [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using congrFun h i
  · intro h
    funext i
    simpa [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using congrFun h i

private theorem isEigenvalue_powerAdjTensorC_zero {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k) :
    (powerAdjTensorC G k).IsEigenvalue 0 := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨fun w ↦ if w = Sum.inl v₀ then (1 : ℂ) else 0, ?_, ?_⟩
  · intro h0
    have := congrFun h0 (Sum.inl v₀)
    simp at this
  · funext w
    simp only [Pi.smul_apply, smul_eq_mul, zero_mul]
    cases w with
    | inl u =>
      rw [contract_powerAdjTensorC_inl G (by omega : 2 ≤ k)]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases h : G.Adj u v
      · simp only [h, ↓reduceDIte]
        have hprod : ∏ j : Fin (k - 2),
            (if (Sum.inr (⟨s(u, v), G.mem_edgeSet.mpr h⟩, j) : PowerVert G k) = Sum.inl v₀
              then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin (k - 2))) (by simp)
        rw [hprod, mul_zero]
      · simp only [h, ↓reduceDIte]
    | inr p =>
      rcases p with ⟨e, j⟩
      rcases e with ⟨e₀, he₀⟩
      induction e₀ using Sym2.ind with
      | _ u v =>
        rw [contract_powerAdjTensorC_inr G (by omega : 2 ≤ k) _ ⟨s(u, v), he₀⟩ rfl j]
        have huv : u ≠ v := G.ne_of_adj (G.mem_edgeSet.mp he₀)
        by_cases hu : u = v₀
        · have hv : v ≠ v₀ := fun hv ↦ huv (hu.trans hv.symm)
          simp [hu, hv]
        · simp [hu]

private theorem exists_signed_induced_root_zero {V : Type*} [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) :
    ∃ (H : G.Subgraph) (_ : Fintype H.verts) (_ : H.verts.Nonempty) (_ : H.IsInduced)
      (π : EdgeSign H.coe), (signedCharpoly ℂ H.coe π).IsRoot 0 := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let H : G.Subgraph := (⊤ : G.Subgraph).induce {v₀}
  let _ : Fintype H.verts := (Set.finite_singleton v₀).fintype
  have hHne : H.verts.Nonempty := ⟨v₀, Set.mem_singleton v₀⟩
  have hHind : H.IsInduced := fun _ hu _ hv huv ↦ ⟨hu, hv, huv⟩
  refine ⟨H, inferInstance, hHne, hHind, posSign H.coe,
    (isRoot_signedCharpoly_iff H.coe (posSign H.coe) 0).mpr ?_⟩
  refine ⟨fun _ ↦ 1, ?_, ?_⟩
  · intro h0
    have := congrFun h0 ⟨v₀, Set.mem_singleton v₀⟩
    simp at this
  · funext u
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, zero_mul]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hnot : ¬ H.coe.Adj u v := by
      intro hadj
      have hu : u.1 = v₀ := Set.mem_singleton_iff.mp u.2
      have hv : v.1 = v₀ := Set.mem_singleton_iff.mp v.2
      have hadjG : G.Adj u.1 v.1 := H.adj_sub hadj
      rw [hu, hv] at hadjG
      exact G.loopless.irrefl v₀ hadjG
    simp [signedAdjMatrix_apply_of_not_adj ℂ H.coe (posSign H.coe) hnot]

private theorem exists_signed_subgraph_of_isEigenvalue_ne_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k) {μ : ℂ} (hμ : μ ≠ 0)
    (heig : (powerAdjTensorC G k).IsEigenvalue μ) :
    ∃ (H : G.Subgraph) (_ : Fintype H.verts) (_ : H.verts.Nonempty) (_ : k = 3 → H.IsInduced)
      (π : EdgeSign H.coe) (σ : ℂ),
      (signedCharpoly ℂ H.coe π).IsRoot σ ∧ σ ^ 2 = μ ^ k := by
  classical
  rcases heig with ⟨x, hx0, hxeq⟩
  let S : Set V := { u : V | x (Sum.inl u) ≠ 0 }
  have hSne : S.Nonempty := by
    by_contra hS
    rw [Set.not_nonempty_iff_eq_empty] at hS
    have hxl : ∀ u : V, x (Sum.inl u) = 0 := fun u ↦ by
      by_contra hu
      have : u ∈ S := hu
      rw [hS] at this
      exact this
    apply hx0
    funext w
    cases w with
    | inl u => exact hxl u
    | inr p =>
      rcases p with ⟨⟨e₀, he₀⟩, j⟩
      induction e₀ using Sym2.ind with
      | _ u v =>
        have hrow := congrFun hxeq (Sum.inr (⟨s(u, v), he₀⟩, j))
        rw [contract_powerAdjTensorC_inr G (by omega : 2 ≤ k) x ⟨s(u, v), he₀⟩ rfl j,
          hxl u, zero_mul, zero_mul] at hrow
        simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] at hrow
        have hpow : x (Sum.inr (⟨s(u, v), he₀⟩, j)) ^ (k - 1) = 0 :=
          (mul_eq_zero.mp hrow.symm).resolve_left hμ
        exact eq_zero_of_pow_eq_zero hpow
  let P : G.edgeSet → ℂ := fun e ↦ ∏ j : Fin (k - 2), x (Sum.inr (e, j))
  have hP_sq : ∀ (e : G.edgeSet) {u v : V}, e.1 = s(u, v) → P e ≠ 0 →
      μ ^ (k - 2) * (P e) ^ 2 = (x (Sum.inl u) * x (Sum.inl v)) ^ (k - 2) := by
    intro e u v he hPe
    have hcoord : ∀ j : Fin (k - 2),
        μ * x (Sum.inr (e, j)) ^ k = x (Sum.inl u) * x (Sum.inl v) * P e := by
      intro j
      have hrow := congrFun hxeq (Sum.inr (e, j))
      rw [contract_powerAdjTensorC_inr G (by omega : 2 ≤ k) x e he j] at hrow
      simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] at hrow
      have hk1 : k = (k - 1) + 1 := by omega
      have hpow : x (Sum.inr (e, j)) ^ k =
          x (Sum.inr (e, j)) ^ (k - 1) * x (Sum.inr (e, j)) := by
        rw [← pow_succ, ← hk1]
      calc
        μ * x (Sum.inr (e, j)) ^ k
            = x (Sum.inr (e, j)) * (μ * x (Sum.inr (e, j)) ^ (k - 1)) := by
                rw [hpow]
                ring
        _ = x (Sum.inr (e, j)) * (x (Sum.inl u) * x (Sum.inl v) *
              ∏ t ∈ Finset.univ.erase j, x (Sum.inr (e, t))) := by
                rw [← hrow]
        _ = x (Sum.inl u) * x (Sum.inl v) *
              (x (Sum.inr (e, j)) * ∏ t ∈ Finset.univ.erase j, x (Sum.inr (e, t))) := by ring
        _ = x (Sum.inl u) * x (Sum.inl v) * P e := by
              rw [Finset.mul_prod_erase Finset.univ (fun t ↦ x (Sum.inr (e, t)))
                (Finset.mem_univ j)]
    have hprod : ∏ j : Fin (k - 2), (μ * x (Sum.inr (e, j)) ^ k) =
        ∏ _j : Fin (k - 2), (x (Sum.inl u) * x (Sum.inl v) * P e) :=
      Finset.prod_congr rfl fun j _ ↦ hcoord j
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow] at hprod
    have hsplit : (P e) ^ k = (P e) ^ 2 * (P e) ^ (k - 2) := by
      rw [← pow_add]
      congr 1
      omega
    rw [show (∏ j : Fin (k - 2), x (Sum.inr (e, j))) = P e from rfl, hsplit, ← mul_assoc] at hprod
    exact mul_right_cancel₀ (pow_ne_zero (k - 2) hPe) hprod
  let H : G.Subgraph :=
    { verts := S
      Adj := fun u v ↦ ∃ h : G.Adj u v, u ∈ S ∧ v ∈ S ∧ P ⟨s(u, v), G.mem_edgeSet.mpr h⟩ ≠ 0
      adj_sub := fun ⟨h, _⟩ ↦ h
      edge_vert := fun ⟨_, hu, _⟩ ↦ hu
      symm := ⟨fun u v ⟨h, hu, hv, hP⟩ ↦ ⟨h.symm, hv, hu, by
        have heq : (⟨s(v, u), G.mem_edgeSet.mpr h.symm⟩ : G.edgeSet) =
            ⟨s(u, v), G.mem_edgeSet.mpr h⟩ := Subtype.ext Sym2.eq_swap
        rwa [heq]⟩⟩ }
  have hHind : k = 3 → H.IsInduced := by
    rintro rfl u hu v hv huv
    refine ⟨huv, hu, hv, ?_⟩
    let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
    have hrow := congrFun hxeq (Sum.inr (e, (⟨0, by omega⟩ : Fin 1)))
    rw [contract_powerAdjTensorC_inr G (by omega : 2 ≤ 3) x e rfl ⟨0, by omega⟩] at hrow
    simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] at hrow
    have herase : Finset.univ.erase (⟨0, by omega⟩ : Fin 1) = ∅ := by decide
    rw [herase, Finset.prod_empty, mul_one] at hrow
    have hPe : P e = x (Sum.inr (e, (⟨0, by omega⟩ : Fin 1))) := by
      simp [P]
    rw [hPe]
    intro h0
    rw [h0, zero_pow (by omega), mul_zero] at hrow
    exact mul_ne_zero hu hv hrow
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq μ (by norm_num : 0 < 2)
  have hη0 : η ≠ 0 := fun h0 ↦ hμ (by rw [← hη, h0]; norm_num)
  have hr_ex : ∀ u : H.verts, ∃ r : ℂ, r ^ 2 = x (Sum.inl u.1) := fun u ↦
    IsAlgClosed.exists_pow_nat_eq (x (Sum.inl u.1)) (by norm_num : 0 < 2)
  let r : H.verts → ℂ := fun u ↦ (hr_ex u).choose
  have hr_sq : ∀ u : H.verts, (r u) ^ 2 = x (Sum.inl u.1) := fun u ↦ (hr_ex u).choose_spec
  have hr_ne : ∀ u : H.verts, r u ≠ 0 := fun u h0 ↦ u.2 (by rw [← hr_sq u, h0]; norm_num)
  let qFun : H.coe.edgeSet → ℂ := fun e ↦
    η ^ (k - 2) * P ⟨Sym2.map Subtype.val e.1, by
      rcases e with ⟨e₀, he₀⟩
      induction e₀ using Sym2.ind with
      | _ u v => exact G.mem_edgeSet.mpr (H.adj_sub (H.coe.mem_edgeSet.mp he₀))⟩ /
      (Sym2.lift ⟨fun u v ↦ r u * r v, fun u v ↦ mul_comm (r u) (r v)⟩ e.1) ^ (k - 2)
  have hq_sq : ∀ e : H.coe.edgeSet, (qFun e) ^ 2 = 1 := by
    rintro ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ u v =>
      have hadj : H.Adj u.1 v.1 := H.coe.mem_edgeSet.mp he₀
      rcases hadj with ⟨hG, _, _, hPne⟩
      let eG : G.edgeSet := ⟨s(u.1, v.1), G.mem_edgeSet.mpr hG⟩
      have hnum : (η ^ (k - 2) * P eG) ^ 2 = ((r u * r v) ^ (k - 2)) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm (k - 2) 2, pow_mul, hη,
          hP_sq eG rfl hPne, ← hr_sq u, ← hr_sq v]
        ring
      have hden : (r u * r v) ^ (k - 2) ≠ 0 := pow_ne_zero _ (mul_ne_zero (hr_ne u) (hr_ne v))
      have hq : qFun ⟨s(u, v), he₀⟩ = η ^ (k - 2) * P eG / (r u * r v) ^ (k - 2) := rfl
      rw [hq, div_pow, hnum, div_self (pow_ne_zero 2 hden)]
  let π : EdgeSign H.coe := fun e ↦ if qFun e = 1 then 1 else -1
  have hπ_eq : ∀ e : H.coe.edgeSet, ((π e : ℤ) : ℂ) = qFun e := fun e ↦ by
    rcases sq_eq_one_iff.mp (hq_sq e) with h1 | hneg1
    · simp [π, h1]
    · have hne : qFun e ≠ 1 := by rw [hneg1]; norm_num
      have hπe : π e = -1 := ite_eq_right_iff.mpr fun h ↦ (hne h).elim
      rw [hπe, hneg1]
      norm_num
  let z : H.verts → ℂ := fun u ↦ (r u) ^ k
  let σ : ℂ := η ^ k
  refine ⟨H, inferInstance, hSne, hHind, π, σ,
    (isRoot_signedCharpoly_iff H.coe π σ).mpr ⟨z, ?_, ?_⟩, ?_⟩
  · intro hz0
    obtain ⟨u₀, hu₀⟩ := hSne
    have := congrFun hz0 ⟨u₀, hu₀⟩
    exact pow_ne_zero k (hr_ne ⟨u₀, hu₀⟩) this
  · funext u
    have hrow := congrFun hxeq (Sum.inl u.1)
    rw [contract_powerAdjTensorC_inl G (by omega : 2 ≤ k) x u.1] at hrow
    simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] at hrow
    have hmul : ((signedAdjMatrix ℂ H.coe π).mulVec z u) * (r u) ^ (k - 2) =
        (σ * z u) * (r u) ^ (k - 2) := by
      have hLHS : ((signedAdjMatrix ℂ H.coe π).mulVec z u) * (r u) ^ (k - 2) =
          η ^ (k - 2) * ∑ v : V, if h : G.Adj u.1 v then
            x (Sum.inl v) * P ⟨s(u.1, v), G.mem_edgeSet.mpr h⟩ else 0 := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        have hsub : ∑ v : V, η ^ (k - 2) * (if h : G.Adj u.1 v then
              x (Sum.inl v) * P ⟨s(u.1, v), G.mem_edgeSet.mpr h⟩ else 0) =
            ∑ v : H.verts, η ^ (k - 2) * (if h : G.Adj u.1 v.1 then
              x (Sum.inl v.1) * P ⟨s(u.1, v.1), G.mem_edgeSet.mpr h⟩ else 0) := by
          have h1 : ∑ v : V, η ^ (k - 2) * (if h : G.Adj u.1 v then
                x (Sum.inl v) * P ⟨s(u.1, v), G.mem_edgeSet.mpr h⟩ else 0) =
              ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ∈ H.verts),
                η ^ (k - 2) * (if h : G.Adj u.1 v then
                  x (Sum.inl v) * P ⟨s(u.1, v), G.mem_edgeSet.mpr h⟩ else 0) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ ?_
            have hv' : x (Sum.inl v) = 0 := by
              by_contra hne
              exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            split_ifs <;> simp [hv']
          rw [h1]
          symm
          refine Finset.sum_bij (fun v _ ↦ v.1)
            (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩)
            (fun _ _ _ _ heq ↦ Subtype.ext heq)
            (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hsub]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hH : H.coe.Adj u v
        · have hG : G.Adj u.1 v.1 := H.adj_sub hH
          simp only [hG, ↓reduceDIte]
          rw [signedAdjMatrix_apply_of_adj ℂ H.coe π hH,
            hπ_eq ⟨s(u, v), H.coe.mem_edgeSet.mpr hH⟩]
          have hq : qFun ⟨s(u, v), H.coe.mem_edgeSet.mpr hH⟩ =
              η ^ (k - 2) * P ⟨s(u.1, v.1), G.mem_edgeSet.mpr hG⟩ / (r u * r v) ^ (k - 2) := rfl
          rw [hq, ← hr_sq v]
          have hden : (r u * r v) ^ (k - 2) ≠ 0 :=
            pow_ne_zero _ (mul_ne_zero (hr_ne u) (hr_ne v))
          have hsplit : (r v) ^ k = (r v) ^ 2 * (r v) ^ (k - 2) := by
            rw [← pow_add]; congr 1; omega
          simp only [z, hsplit, mul_pow]
          field_simp [hr_ne u, hr_ne v]
        · rw [signedAdjMatrix_apply_of_not_adj ℂ H.coe π hH, zero_mul, zero_mul]
          split_ifs with hG
          · have hP0 : P ⟨s(u.1, v.1), G.mem_edgeSet.mpr hG⟩ = 0 := by
              by_contra hPne
              exact hH ⟨hG, u.2, v.2, hPne⟩
            rw [hP0, mul_zero, mul_zero]
          · rw [mul_zero]
      rw [hLHS, hrow, ← hr_sq u]
      have hk_e1 : η ^ (k - 2) * μ = σ := by
        simp only [σ, ← hη, ← pow_add]
        congr 1
        omega
      have hk_e2 : ((r u) ^ 2) ^ (k - 1) = z u * (r u) ^ (k - 2) := by
        simp only [z, ← pow_mul, ← pow_add]
        congr 1
        omega
      calc
        η ^ (k - 2) * (μ * ((r u) ^ 2) ^ (k - 1))
            = (η ^ (k - 2) * μ) * ((r u) ^ 2) ^ (k - 1) := by ring
        _ = (σ * z u) * (r u) ^ (k - 2) := by rw [hk_e1, hk_e2]; ring
    exact mul_right_cancel₀ (pow_ne_zero (k - 2) (hr_ne u)) hmul
  · dsimp only [σ]
    rw [← pow_mul, mul_comm k 2, pow_mul, hη]

private theorem isEigenvalue_powerAdjTensorC_of_signed_subgraph_ne_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k) {μ : ℂ} (hμ : μ ≠ 0)
    (H : G.Subgraph) [Fintype H.verts] (hInd : k = 3 → H.IsInduced) (π : EdgeSign H.coe) (σ : ℂ)
    (hroot : (signedCharpoly ℂ H.coe π).IsRoot σ) (hσ : σ ^ 2 = μ ^ k) :
    (powerAdjTensorC G k).IsEigenvalue μ := by
  classical
  obtain ⟨z, hz0, hzeq⟩ := (isRoot_signedCharpoly_iff H.coe π σ).mp hroot
  let S : Set V := { u : V | ∃ hu : u ∈ H.verts, z ⟨u, hu⟩ ≠ 0 }
  let H' : G.Subgraph := H.induce S
  have hSsub : S ⊆ H.verts := fun _ hu ↦ hu.1
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    apply hz0
    funext u
    by_contra hu
    have : u.1 ∈ S := ⟨u.2, hu⟩
    rw [hne] at this
    exact this
  have hInd' : k = 3 → H'.IsInduced := fun hk3 _ hu _ hv huv ↦
    ⟨hu, hv, hInd hk3 (hSsub hu) (hSsub hv) huv⟩
  let z' : H'.verts → ℂ := fun u ↦ z ⟨u.1, u.2.1⟩
  have hz'_ne : ∀ u : H'.verts, z' u ≠ 0 := fun u ↦ u.2.2
  let incl : H'.verts → H.verts := fun u ↦ ⟨u.1, u.2.1⟩
  let π' : EdgeSign H'.coe := fun e ↦ π ⟨Sym2.map incl e.1, by
    rcases e with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ u v =>
      exact H.coe.mem_edgeSet.mpr (H'.coe.mem_edgeSet.mp he₀).2.2⟩
  have hzeq' : (signedAdjMatrix ℂ H'.coe π').mulVec z' = σ • z' := by
    funext u
    have hrow := congrFun hzeq (incl u)
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hrow ⊢
    rw [← hrow]
    have hsub : ∑ v : H.verts, signedAdjMatrix ℂ H.coe π (incl u) v * z v =
        ∑ v : H'.verts, signedAdjMatrix ℂ H.coe π (incl u) (incl v) * z (incl v) := by
      let T : Finset H.verts := Finset.univ.filter fun v : H.verts ↦ z v ≠ 0
      have h1 : ∑ v : H.verts, signedAdjMatrix ℂ H.coe π (incl u) v * z v =
          ∑ v ∈ T, signedAdjMatrix ℂ H.coe π (incl u) v * z v := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ ?_
        have hzv : z v = 0 := by
          by_contra hne
          exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [hzv, mul_zero]
      rw [h1]
      symm
      refine Finset.sum_bij (fun v _ ↦ incl v)
        (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2.2⟩)
        (fun v₁ _ v₂ _ heq ↦ Subtype.ext (congrArg (Subtype.val : H.verts → V) heq))
        (fun v hv ↦ ⟨⟨v.1, v.2, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsub]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hH' : H'.coe.Adj u v
    · have hH : H.coe.Adj (incl u) (incl v) := hH'.2.2
      rw [signedAdjMatrix_apply_of_adj ℂ H'.coe π' hH',
        signedAdjMatrix_apply_of_adj ℂ H.coe π hH]
      rfl
    · have hH : ¬ H.coe.Adj (incl u) (incl v) := fun hadj ↦ hH' ⟨u.2, v.2, hadj⟩
      rw [signedAdjMatrix_apply_of_not_adj ℂ H'.coe π' hH',
        signedAdjMatrix_apply_of_not_adj ℂ H.coe π hH]
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq μ (by norm_num : 0 < 2)
  have hη0 : η ≠ 0 := fun h0 ↦ hμ (by rw [← hη, h0]; norm_num)
  have hση_sq : (σ / η ^ k) ^ 2 = 1 := by
    rw [div_pow, hσ, ← pow_mul, mul_comm k 2, pow_mul, hη, div_self (pow_ne_zero k hμ)]
  let ε : ℤˣ := if σ = η ^ k then 1 else -1
  have hσ_eq : σ = ((ε : ℤ) : ℂ) * η ^ k := by
    rcases sq_eq_one_iff.mp hση_sq with h1 | hneg1
    · have h1' : σ = η ^ k := (div_eq_one_iff_eq (pow_ne_zero k hη0)).mp h1
      simp [ε, h1']
    · have hneg1' : σ = -(η ^ k) := (div_eq_iff (pow_ne_zero k hη0)).mp hneg1 |> fun h ↦ by
        simpa using h
      have hne : σ ≠ η ^ k := by
        intro heq
        have : η ^ k = 0 := by
          have := heq.symm.trans hneg1'
          linear_combination (1 / 2 : ℂ) * this
        exact pow_ne_zero k hη0 this
      have hε : ε = -1 := ite_eq_right_iff.mpr fun h ↦ (hne h).elim
      simp [hε, hneg1']
  have hr_ex : ∀ u : H'.verts, ∃ r : ℂ, r ^ k = z' u := fun u ↦
    IsAlgClosed.exists_pow_nat_eq (z' u) (by omega : 0 < k)
  let r : H'.verts → ℂ := fun u ↦ (hr_ex u).choose
  have hr_pow : ∀ u : H'.verts, (r u) ^ k = z' u := fun u ↦ (hr_ex u).choose_spec
  have hr_ne : ∀ u : H'.verts, r u ≠ 0 := fun u h0 ↦
    hz'_ne u (by rw [← hr_pow u, h0, zero_pow (by omega)])
  let rExt : V → ℂ := fun u ↦ if hu : u ∈ H'.verts then r ⟨u, hu⟩ else 0
  let pairR : Sym2 V → ℂ :=
    Sym2.lift ⟨fun u v ↦ rExt u * rExt v, fun u v ↦ mul_comm (rExt u) (rExt v)⟩
  let signExt : Sym2 V → ℤˣ := Sym2.lift ⟨fun u v ↦
      if h : ∃ (hu : u ∈ H'.verts) (hv : v ∈ H'.verts), H'.coe.Adj ⟨u, hu⟩ ⟨v, hv⟩ then
        π' ⟨s(⟨u, h.1⟩, ⟨v, h.2.1⟩), H'.coe.mem_edgeSet.mpr h.2.2⟩
      else 1,
    fun u v ↦ by
      dsimp only
      by_cases h : ∃ (hu : u ∈ H'.verts) (hv : v ∈ H'.verts), H'.coe.Adj ⟨u, hu⟩ ⟨v, hv⟩
      · have h' : ∃ (hv : v ∈ H'.verts) (hu : u ∈ H'.verts), H'.coe.Adj ⟨v, hv⟩ ⟨u, hu⟩ :=
          ⟨h.2.1, h.1, h.2.2.symm⟩
        simp only [h, h', ↓reduceDIte]
        exact congrArg π' (Subtype.ext Sym2.eq_swap)
      · have h' : ¬ ∃ (hv : v ∈ H'.verts) (hu : u ∈ H'.verts), H'.coe.Adj ⟨v, hv⟩ ⟨u, hu⟩ := by
          rintro ⟨hv, hu, hadj⟩
          exact h ⟨hu, hv, hadj.symm⟩
        simp only [h, h', ↓reduceDIte]⟩
  let ζ : Fin (k - 2) → ℂ := fun j ↦
    Complex.exp (Complex.I * Real.pi * (if j.1 = 0 then (3 : ℂ) else 1) / (k : ℂ))
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζ_prod : ∏ j : Fin (k - 2), ζ j = -1 := by
    simp only [ζ, ← Complex.exp_sum]
    have hsum_coeff : ∑ j : Fin (k - 2), (if j.1 = 0 then (3 : ℂ) else 1) = (k : ℂ) := by
      let j0 : Fin (k - 2) := ⟨0, by omega⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
      have herase : ∑ j ∈ Finset.univ.erase j0, (if j.1 = 0 then (3 : ℂ) else 1) =
          ∑ _j ∈ Finset.univ.erase j0, (1 : ℂ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
        simp [hne]
      rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j0),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      simp only [j0, ↓reduceIte]
      have hnat : (k - 2 - 1 : ℕ) + 3 = k := by omega
      have hcast : ((k - 2 - 1 : ℕ) : ℂ) + 3 = (k : ℂ) := by exact_mod_cast hnat
      linear_combination hcast
    have hexp : ∑ j : Fin (k - 2),
        Complex.I * ↑Real.pi * (if j.1 = 0 then (3 : ℂ) else 1) / (k : ℂ) =
        ↑Real.pi * Complex.I := by
      simp_rw [div_eq_mul_inv, mul_right_comm _ _ (k : ℂ)⁻¹]
      rw [← Finset.mul_sum, hsum_coeff]
      field_simp [hkC]
    rw [hexp, Complex.exp_pi_mul_I]
  have hζ_pow : ∀ j : Fin (k - 2), (ζ j) ^ k = -1 := fun j ↦ by
    simp only [ζ, ← Complex.exp_nat_mul]
    split_ifs with h0
    · have hexp : (k : ℂ) * (Complex.I * ↑Real.pi * 3 / (k : ℂ)) =
          (3 : ℕ) * (↑Real.pi * Complex.I) := by
        field_simp [hkC]
        ring
      rw [hexp, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      norm_num
    · have hexp : (k : ℂ) * (Complex.I * ↑Real.pi * 1 / (k : ℂ)) = ↑Real.pi * Complex.I := by
        field_simp [hkC]
      rw [hexp, Complex.exp_pi_mul_I]
  have hζ_erase : ∀ j : Fin (k - 2),
      (ζ j) ^ (k - 1) = ∏ t ∈ Finset.univ.erase j, ζ t := fun j ↦ by
    have hmul : ζ j * (ζ j) ^ (k - 1) = ζ j * ∏ t ∈ Finset.univ.erase j, ζ t := by
      rw [Finset.mul_prod_erase Finset.univ ζ (Finset.mem_univ j), hζ_prod, ← pow_succ',
        Nat.sub_add_cancel (by omega : 1 ≤ k), hζ_pow j]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hmul
  let α : Sym2 V → Fin (k - 2) → ℂ := fun e j ↦ if ε * signExt e = 1 then 1 else ζ j
  have hα_prod : ∀ e : Sym2 V, ∏ j : Fin (k - 2), α e j = ((ε * signExt e : ℤˣ) : ℤ) := fun e ↦ by
    rcases Int.units_eq_one_or (ε * signExt e) with h1 | hneg1
    · simp [α, h1]
    · simp [α, hneg1, hζ_prod]
  have hα_erase : ∀ (e : Sym2 V) (j : Fin (k - 2)),
      (α e j) ^ (k - 1) = ∏ t ∈ Finset.univ.erase j, α e t := fun e j ↦ by
    by_cases h1 : ε * signExt e = 1
    · simp [α, h1]
    · simp [α, h1, hζ_erase j]
  let x : PowerVert G k → ℂ := fun w ↦
    match w with
    | Sum.inl u => (rExt u) ^ 2
    | Sum.inr (e, j) => if e.1 ∈ H'.edgeSet then α e.1 j * (pairR e.1 / η) else 0
  refine ⟨x, ?_, ?_⟩
  · intro hx0
    obtain ⟨u₀, hu₀⟩ := hSne
    have hu₀' : u₀ ∈ H'.verts := hu₀
    have := congrFun hx0 (Sum.inl u₀)
    have hval : x (Sum.inl u₀) = (r ⟨u₀, hu₀'⟩) ^ 2 := by
      simp [x, rExt, hu₀']
    rw [hval] at this
    exact pow_ne_zero 2 (hr_ne ⟨u₀, hu₀'⟩) this
  · funext w
    simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply]
    cases w with
    | inl u =>
      rw [contract_powerAdjTensorC_inl G (by omega : 2 ≤ k) x u]
      by_cases hu : u ∈ H'.verts
      · let u' : H'.verts := ⟨u, hu⟩
        have hsum : ∑ v : V, (if h : G.Adj u v then
              x (Sum.inl v) *
                ∏ j : Fin (k - 2), x (Sum.inr (⟨s(u, v), G.mem_edgeSet.mpr h⟩, j))
            else 0) =
            ((ε : ℤ) : ℂ) * (r u' / η) ^ (k - 2) *
              ((signedAdjMatrix ℂ H'.coe π').mulVec z' u') := by
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          have hsub : ∑ v : V, (if h : G.Adj u v then
                x (Sum.inl v) *
                  ∏ j : Fin (k - 2), x (Sum.inr (⟨s(u, v), G.mem_edgeSet.mpr h⟩, j))
              else 0) =
              ∑ v : H'.verts, (if h : G.Adj u v.1 then
                x (Sum.inl v.1) *
                  ∏ j : Fin (k - 2), x (Sum.inr (⟨s(u, v.1), G.mem_edgeSet.mpr h⟩, j))
              else 0) := by
            have h1 : ∑ v : V, (if h : G.Adj u v then
                  x (Sum.inl v) *
                    ∏ j : Fin (k - 2), x (Sum.inr (⟨s(u, v), G.mem_edgeSet.mpr h⟩, j))
                else 0) =
                ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ∈ H'.verts), (if h : G.Adj u v then
                  x (Sum.inl v) *
                    ∏ j : Fin (k - 2), x (Sum.inr (⟨s(u, v), G.mem_edgeSet.mpr h⟩, j))
                else 0) := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ ?_
              have hv' : v ∉ H'.verts := fun hmem ↦
                hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
              split_ifs <;> simp [x, rExt, hv']
            rw [h1]
            symm
            refine Finset.sum_bij (fun v _ ↦ v.1)
              (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩)
              (fun _ _ _ _ heq ↦ Subtype.ext heq)
              (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [hsub]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hH' : H'.coe.Adj u' v
          · have hG : G.Adj u v.1 := H'.adj_sub hH'
            have hmemE : s(u, v.1) ∈ H'.edgeSet := H'.mem_edgeSet.mpr hH'
            simp only [hG, ↓reduceDIte]
            rw [signedAdjMatrix_apply_of_adj ℂ H'.coe π' hH']
            have hsign : signExt s(u, v.1) = π' ⟨s(u', v), H'.coe.mem_edgeSet.mpr hH'⟩ := by
              change (if h : ∃ (hu' : u ∈ H'.verts) (hv' : v.1 ∈ H'.verts),
                  H'.coe.Adj ⟨u, hu'⟩ ⟨v.1, hv'⟩ then
                π' ⟨s(⟨u, h.1⟩, ⟨v.1, h.2.1⟩), H'.coe.mem_edgeSet.mpr h.2.2⟩ else 1) = _
              have hex : ∃ (hu' : u ∈ H'.verts) (hv' : v.1 ∈ H'.verts),
                  H'.coe.Adj ⟨u, hu'⟩ ⟨v.1, hv'⟩ := ⟨hu, v.2, hH'⟩
              simp only [hex, ↓reduceDIte]
              rfl
            have hpair : pairR s(u, v.1) = r u' * r v := by simp [pairR, rExt, hu, v.2, u']
            have hprod : ∏ j : Fin (k - 2),
                x (Sum.inr (⟨s(u, v.1), G.mem_edgeSet.mpr hG⟩, j)) =
                ((ε : ℤ) : ℂ) * ((π' ⟨s(u', v), H'.coe.mem_edgeSet.mpr hH'⟩ : ℤ) : ℂ) *
                  (r u' * r v / η) ^ (k - 2) := by
              simp only [x, hmemE, ↓reduceIte, Finset.prod_mul_distrib, Finset.prod_const,
                Finset.card_univ, Fintype.card_fin, hα_prod, hsign, hpair]
              push_cast
              rfl
            rw [hprod, ← hr_pow v]
            have hxv : x (Sum.inl v.1) = (r v) ^ 2 := by simp [x, rExt, v.2]
            rw [hxv]
            have hrv : (r v) ^ 2 * (r v) ^ (k - 2) = (r v) ^ k := by
              rw [← pow_add]; congr 1; omega
            rw [div_pow, mul_pow, div_pow]
            calc
              (r v) ^ 2 * (((ε : ℤ) : ℂ) * ((π' ⟨s(u', v), H'.coe.mem_edgeSet.mpr hH'⟩ : ℤ) : ℂ) *
                  ((r u') ^ (k - 2) * (r v) ^ (k - 2) / η ^ (k - 2)))
                  = ((ε : ℤ) : ℂ) * ((r u') ^ (k - 2) / η ^ (k - 2)) *
                      (((π' ⟨s(u', v), H'.coe.mem_edgeSet.mpr hH'⟩ : ℤ) : ℂ) *
                        ((r v) ^ 2 * (r v) ^ (k - 2))) := by ring
              _ = ((ε : ℤ) : ℂ) * ((r u') ^ (k - 2) / η ^ (k - 2)) *
                    (((π' ⟨s(u', v), H'.coe.mem_edgeSet.mpr hH'⟩ : ℤ) : ℂ) * (r v) ^ k) := by
                  rw [hrv]
          · rw [signedAdjMatrix_apply_of_not_adj ℂ H'.coe π' hH', zero_mul, mul_zero]
            split_ifs with hG
            · have hnotE : s(u, v.1) ∉ H'.edgeSet := fun hm ↦ hH' (H'.mem_edgeSet.mp hm)
              have hprod : ∏ j : Fin (k - 2),
                  x (Sum.inr (⟨s(u, v.1), G.mem_edgeSet.mpr hG⟩, j)) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin (k - 2)))
                  (by simp [x, hnotE])
              rw [hprod, mul_zero]
            · rfl
        rw [hsum, hzeq', Pi.smul_apply, smul_eq_mul, hσ_eq, ← hr_pow u']
        have hxu : x (Sum.inl u) = (r u') ^ 2 := by simp [x, rExt, hu, u']
        rw [hxu]
        have hηpow : η ^ k = η ^ 2 * η ^ (k - 2) := by rw [← pow_add]; congr 1; omega
        have hrpow : (r u') ^ (k - 2) * (r u') ^ k = ((r u') ^ 2) ^ (k - 1) := by
          rw [← pow_add, ← pow_mul]; congr 1; omega
        have hε2 : ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) = 1 := units_int_cast_mul_self ε
        rw [div_pow, hηpow, hη]
        have hηk2 : η ^ (k - 2) ≠ 0 := pow_ne_zero _ hη0
        calc
          ((ε : ℤ) : ℂ) * ((r u') ^ (k - 2) / η ^ (k - 2)) *
              (((ε : ℤ) : ℂ) * (μ * η ^ (k - 2)) * (r u') ^ k)
              = (((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ)) * μ *
                  ((r u') ^ (k - 2) * (r u') ^ k) * (η ^ (k - 2) / η ^ (k - 2)) := by ring
          _ = μ * ((r u') ^ 2) ^ (k - 1) := by rw [hε2, hrpow, div_self hηk2]; ring
      · have hxu : x (Sum.inl u) = 0 := by simp [x, rExt, hu]
        rw [hxu, zero_pow (by omega), mul_zero]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        split_ifs with hG
        · have hnotE : s(u, v) ∉ H'.edgeSet := fun hm ↦ hu (H'.edge_vert (H'.mem_edgeSet.mp hm))
          have hprod : ∏ j : Fin (k - 2),
              x (Sum.inr (⟨s(u, v), G.mem_edgeSet.mpr hG⟩, j)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin (k - 2)))
              (by simp [x, hnotE])
          rw [hprod, mul_zero]
        · rfl
    | inr p =>
      rcases p with ⟨⟨e₀, he₀⟩, j⟩
      induction e₀ using Sym2.ind with
      | _ u v =>
        rw [contract_powerAdjTensorC_inr G (by omega : 2 ≤ k) x ⟨s(u, v), he₀⟩ rfl j]
        by_cases hmemE : s(u, v) ∈ H'.edgeSet
        · have hpair : pairR s(u, v) = rExt u * rExt v := rfl
          have hxu : x (Sum.inl u) = (rExt u) ^ 2 := rfl
          have hxv : x (Sum.inl v) = (rExt v) ^ 2 := rfl
          have hxj : ∀ t : Fin (k - 2),
              x (Sum.inr (⟨s(u, v), he₀⟩, t)) = α s(u, v) t * (rExt u * rExt v / η) := fun t ↦ by
            simp [x, hmemE, hpair]
          simp_rw [hxj]
          rw [hxu, hxv, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
            ← hα_erase s(u, v) j, mul_pow]
          have hpow : (rExt u * rExt v) ^ 2 * (rExt u * rExt v / η) ^ (k - 2 - 1) =
              μ * (rExt u * rExt v / η) ^ (k - 1) := by
            have hksub : k - 1 = 2 + (k - 2 - 1) := by omega
            rw [hksub, pow_add, ← hη]
            simp only [div_pow]
            field_simp [hη0]
          calc
            (rExt u) ^ 2 * (rExt v) ^ 2 *
                ((α s(u, v) j) ^ (k - 1) * (rExt u * rExt v / η) ^ (k - 2 - 1))
                = (α s(u, v) j) ^ (k - 1) *
                    ((rExt u * rExt v) ^ 2 * (rExt u * rExt v / η) ^ (k - 2 - 1)) := by ring
            _ = μ * ((α s(u, v) j) ^ (k - 1) * (rExt u * rExt v / η) ^ (k - 1)) := by
                rw [hpow]; ring
        · have hxj : ∀ t : Fin (k - 2), x (Sum.inr (⟨s(u, v), he₀⟩, t)) = 0 := fun t ↦ by
            simp [x, hmemE]
          rw [hxj j, zero_pow (by omega), mul_zero]
          by_cases hk3 : k = 3
          · subst hk3
            have hG : G.Adj u v := G.mem_edgeSet.mp he₀
            have hnotboth : ¬ (u ∈ H'.verts ∧ v ∈ H'.verts) := fun ⟨hu, hv⟩ ↦
              hmemE (H'.mem_edgeSet.mpr (hInd' rfl hu hv hG))
            by_cases hu : u ∈ H'.verts
            · have hv : v ∉ H'.verts := fun hv ↦ hnotboth ⟨hu, hv⟩
              simp [x, rExt, hv]
            · simp [x, rExt, hu]
          · have hex : ∃ t : Fin (k - 2), t ∈ Finset.univ.erase j := by
              by_cases hj0 : j.1 = 0
              · refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
                intro heq
                have hval : (1 : ℕ) = j.1 := congrArg Fin.val heq
                omega
              · refine ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
                intro heq
                have hval : (0 : ℕ) = j.1 := congrArg Fin.val heq
                omega
            obtain ⟨t, ht⟩ := hex
            have hprod : ∏ s ∈ Finset.univ.erase j, x (Sum.inr (⟨s(u, v), he₀⟩, s)) = 0 :=
              Finset.prod_eq_zero ht (hxj t)
            rw [hprod, mul_zero]

/-- Characterization of all complex eigenvalues of the `3`-power hypergraph `G^{(3)}` in terms of
eigenvalues of signed induced subgraphs of `G` (Chen–Bu–Zhou). -/
theorem isEigenvalue_powerAdjTensorC_three_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) (μ : ℂ) :
    (powerAdjTensorC G 3).IsEigenvalue μ ↔
      ∃ (H : G.Subgraph) (_ : Fintype H.verts) (_ : H.verts.Nonempty) (_ : H.IsInduced)
        (π : EdgeSign H.coe) (σ : ℂ),
        (signedCharpoly ℂ H.coe π).IsRoot σ ∧ σ ^ 2 = μ ^ 3 := by
  by_cases hμ : μ = 0
  · subst hμ
    constructor
    · intro _
      obtain ⟨H, instH, hHne, hHind, π, hroot⟩ := exists_signed_induced_root_zero G
      exact ⟨H, instH, hHne, hHind, π, 0, hroot, by norm_num⟩
    · intro _
      exact isEigenvalue_powerAdjTensorC_zero G (by omega)
  · constructor
    · intro heig
      obtain ⟨H, instH, hHne, hHind, π, σ, hroot, hσ⟩ :=
        exists_signed_subgraph_of_isEigenvalue_ne_zero G (by omega : 3 ≤ 3) hμ heig
      exact ⟨H, instH, hHne, hHind rfl, π, σ, hroot, hσ⟩
    · rintro ⟨H, _, _, hHind, π, σ, hroot, hσ⟩
      exact isEigenvalue_powerAdjTensorC_of_signed_subgraph_ne_zero G (by omega : 3 ≤ 3) hμ
        H (fun _ ↦ hHind) π σ hroot hσ

/-- Characterization of all complex eigenvalues of the `k`-power hypergraph `G^{(k)}` (`4 ≤ k`) in
terms of eigenvalues of signed subgraphs of `G` (Chen–Bu–Zhou). -/
theorem isEigenvalue_powerAdjTensorC_of_four_le_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) {k : ℕ} (hk : 4 ≤ k) (μ : ℂ) :
    (powerAdjTensorC G k).IsEigenvalue μ ↔
      ∃ (H : G.Subgraph) (_ : Fintype H.verts) (_ : H.verts.Nonempty) (π : EdgeSign H.coe)
        (σ : ℂ), (signedCharpoly ℂ H.coe π).IsRoot σ ∧ σ ^ 2 = μ ^ k := by
  by_cases hμ : μ = 0
  · subst hμ
    constructor
    · intro _
      obtain ⟨H, instH, hHne, _, π, hroot⟩ := exists_signed_induced_root_zero G
      refine ⟨H, instH, hHne, π, 0, hroot, ?_⟩
      rw [zero_pow (by norm_num), zero_pow (by omega)]
    · intro _
      exact isEigenvalue_powerAdjTensorC_zero G (by omega)
  · constructor
    · intro heig
      obtain ⟨H, instH, hHne, _, π, σ, hroot, hσ⟩ :=
        exists_signed_subgraph_of_isEigenvalue_ne_zero G (by omega : 3 ≤ k) hμ heig
      exact ⟨H, instH, hHne, π, σ, hroot, hσ⟩
    · rintro ⟨H, _, _, π, σ, hroot, hσ⟩
      exact isEigenvalue_powerAdjTensorC_of_signed_subgraph_ne_zero G (by omega : 3 ≤ k) hμ
        H (fun hk3 ↦ by omega) π σ hroot hσ

/-! ### 3. Squared-Eigenvalue Containment and Power Spectral Radius Identity -/

/-- Every nonzero complex eigenvalue `μ` of `G^{(k)}` (`3 ≤ k`) satisfies `μ^k ∈ Σ` for the set
`Σ = signedSubgraphSqEigenvalues G` of squares of nonzero signed-subgraph eigenvalues. -/
theorem pow_mem_signedSubgraphSqEigenvalues_of_isEigenvalue {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k) {μ : ℂ}
    (hμ0 : μ ≠ 0) (hμ : (powerAdjTensorC G k).IsEigenvalue μ) :
    ∃ s ∈ signedSubgraphSqEigenvalues G, μ ^ k = (s : ℂ) := by
  obtain ⟨H, instH, _, _, π, σ, hroot, hσ⟩ :=
    exists_signed_subgraph_of_isEigenvalue_ne_zero G hk hμ0 hμ
  have hchar : signedCharpoly ℂ H.coe π =
      ∏ i : Fin (Fintype.card H.verts),
        (Polynomial.X - Polynomial.C (signedAdjEigenvalues H.coe π i : ℂ)) := by
    rw [← signedCharpoly_map Complex.ofRealHom H.coe π, signedCharpoly_real_eq_prod,
      Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  rw [Polynomial.IsRoot.def, hchar, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨i, -, hi⟩ := hroot
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  have hne : signedAdjEigenvalues H.coe π i ≠ 0 := by
    intro h0
    have hσ0 : σ = 0 := by rw [hi, h0]; simp
    have hμk : μ ^ k = 0 := by rw [← hσ, hσ0]; norm_num
    exact pow_ne_zero k hμ0 hμk
  refine ⟨(signedAdjEigenvalues H.coe π i) ^ 2,
    (mem_signedSubgraphSqEigenvalues_iff G _).mpr ⟨H, instH, π, i, hne, rfl⟩, ?_⟩
  rw [← hσ, hi]
  push_cast
  rfl

/-- For a connected graph `G` and `3 ≤ k`, the spectral radius of the `k`-power hypergraph
satisfies `ρ(G^{(k)})^k = ρ(G)^2`. -/
theorem powerSpectralRadius_pow_eq_adjSpectralRadius_sq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {k : ℕ} (hk : 3 ≤ k) :
    (powerSpectralRadius G k) ^ k = (G.adjSpectralRadius) ^ 2 := by
  by_cases hnt : Nontrivial V
  · obtain ⟨v, hv_pos, -, hveig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
    set ρ : ℝ := G.adjSpectralRadius
    have hρ_pos : 0 < ρ := by
      obtain ⟨u, w, huw⟩ := exists_pair_ne V
      obtain ⟨p⟩ := hG.preconnected u w
      cases p with
      | nil => exact (huw rfl).elim
      | @cons _ u' _ huu' _ =>
        have hrow := congrFun hveig u
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
        have hterm : 0 < G.adjMatrix ℝ u u' * v u' := by
          simp [huu', hv_pos u']
        have hsum_pos : 0 < ∑ y : V, G.adjMatrix ℝ u y * v y := by
          refine lt_of_lt_of_le hterm
            (Finset.single_le_sum (f := fun y ↦ G.adjMatrix ℝ u y * v y)
              (fun y _ ↦ ?_) (Finset.mem_univ u'))
          by_cases h : G.Adj u y
          · simp [h, (hv_pos y).le]
          · simp [h]
        rw [hrow] at hsum_pos
        exact pos_of_mul_pos_left hsum_pos (hv_pos u).le
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    let pairV : Sym2 V → ℝ :=
      Sym2.lift ⟨fun u w ↦ v u * v w, fun u w ↦ mul_comm (v u) (v w)⟩
    have hpairV_pos : ∀ e : Sym2 V, 0 < pairV e := fun e ↦ by
      induction e using Sym2.ind with
      | _ u w => exact mul_pos (hv_pos u) (hv_pos w)
    let x : PowerVert G k → ℝ := fun w ↦
      match w with
      | Sum.inl u => (v u) ^ ((2 : ℝ) / (k : ℝ))
      | Sum.inr (e, _) => (pairV e.1 / ρ) ^ ((1 : ℝ) / (k : ℝ))
    have hx_pos : x ∈ Hypermatrix.posOrthant (PowerVert G k) := by
      intro w
      cases w with
      | inl u => exact Real.rpow_pos_of_pos (hv_pos u) _
      | inr p => exact Real.rpow_pos_of_pos (div_pos (hpairV_pos p.1.1) hρ_pos) _
    have hx_ne : x ≠ 0 := by
      obtain ⟨u₀⟩ := hG.nonempty
      intro h0
      exact (hx_pos (Sum.inl u₀)).ne' (congrFun h0 (Sum.inl u₀))
    let μ : ℝ := ρ ^ ((2 : ℝ) / (k : ℝ))
    have heig : (powerAdjTensor G k).IsEigenvector μ x := by
      refine ⟨hx_ne, funext fun w ↦ ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply]
      cases w with
      | inl u =>
        rw [contract_powerAdjTensor_inl G (by omega : 2 ≤ k) x u]
        have hterm : ∀ y : V, (if h : G.Adj u y then
              x (Sum.inl y) *
                ∏ j : Fin (k - 2), x (Sum.inr (⟨s(u, y), G.mem_edgeSet.mpr h⟩, j))
            else 0) =
            ((v u) ^ (((k - 2 : ℕ) : ℝ) / (k : ℝ)) / ρ ^ (((k - 2 : ℕ) : ℝ) / (k : ℝ))) *
              (G.adjMatrix ℝ u y * v y) := fun y ↦ by
          by_cases h : G.Adj u y
          · simp only [h, ↓reduceDIte, x, pairV, Sym2.lift_mk, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin, SimpleGraph.adjMatrix_apply, ↓reduceIte, one_mul]
            rw [← Real.rpow_natCast _ (k - 2),
              ← Real.rpow_mul (div_pos (mul_pos (hv_pos u) (hv_pos y)) hρ_pos).le,
              one_div_mul_eq_div,
              Real.div_rpow (mul_pos (hv_pos u) (hv_pos y)).le hρ_pos.le,
              Real.mul_rpow (hv_pos u).le (hv_pos y).le]
            have hvy : (v y) ^ ((2 : ℝ) / (k : ℝ)) *
                (v y) ^ (((k - 2 : ℕ) : ℝ) / (k : ℝ)) = v y := by
              rw [← Real.rpow_add (hv_pos y)]
              have hexp : (2 : ℝ) / (k : ℝ) + ((k - 2 : ℕ) : ℝ) / (k : ℝ) = 1 := by
                have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
                  rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
                rw [hk2]
                field_simp [hk_ne]
                ring
              rw [hexp, Real.rpow_one]
            calc
              (v y) ^ ((2 : ℝ) / (k : ℝ)) *
                  ((v u) ^ (((k - 2 : ℕ) : ℝ) / (k : ℝ)) *
                    (v y) ^ (((k - 2 : ℕ) : ℝ) / (k : ℝ)) /
                    ρ ^ (((k - 2 : ℕ) : ℝ) / (k : ℝ)))
                  = ((v u) ^ (((k - 2 : ℕ) : ℝ) / (k : ℝ)) /
                      ρ ^ (((k - 2 : ℕ) : ℝ) / (k : ℝ))) *
                      ((v y) ^ ((2 : ℝ) / (k : ℝ)) * (v y) ^ (((k - 2 : ℕ) : ℝ) / (k : ℝ))) := by
                      ring
              _ = ((v u) ^ (((k - 2 : ℕ) : ℝ) / (k : ℝ)) /
                    ρ ^ (((k - 2 : ℕ) : ℝ) / (k : ℝ))) * v y := by rw [hvy]
          · simp [h]
        simp_rw [hterm]
        rw [← Finset.mul_sum]
        have hrow : ∑ y : V, G.adjMatrix ℝ u y * v y = ρ * v u := by
          simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hveig u
        rw [hrow]
        have hρ_id : ρ / ρ ^ (((k - 2 : ℕ) : ℝ) / (k : ℝ)) = μ := by
          conv_lhs => arg 1; rw [← Real.rpow_one ρ]
          rw [← Real.rpow_sub hρ_pos]
          congr 1
          have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
          rw [hk2]
          field_simp [hk_ne]
          ring
        have hvu_id :
            (v u) ^ (((k - 2 : ℕ) : ℝ) / (k : ℝ)) * v u = (x (Sum.inl u)) ^ (k - 1) := by
          simp only [x]
          conv_lhs => arg 2; rw [← Real.rpow_one (v u)]
          rw [← Real.rpow_add (hv_pos u), ← Real.rpow_natCast _ (k - 1),
            ← Real.rpow_mul (hv_pos u).le]
          congr 1
          have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
          have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
          rw [hk2, hk1]
          field_simp [hk_ne]
          ring
        calc
          ((v u) ^ (((k - 2 : ℕ) : ℝ) / (k : ℝ)) / ρ ^ (((k - 2 : ℕ) : ℝ) / (k : ℝ))) *
              (ρ * v u)
              = (ρ / ρ ^ (((k - 2 : ℕ) : ℝ) / (k : ℝ))) *
                  ((v u) ^ (((k - 2 : ℕ) : ℝ) / (k : ℝ)) * v u) := by ring
          _ = μ * (x (Sum.inl u)) ^ (k - 1) := by rw [hρ_id, hvu_id]
      | inr p =>
        rcases p with ⟨⟨e₀, he₀⟩, j⟩
        induction e₀ using Sym2.ind with
        | _ u y =>
          rw [contract_powerAdjTensor_inr G (by omega : 2 ≤ k) x ⟨s(u, y), he₀⟩ rfl j]
          simp only [x, pairV, Sym2.lift_mk, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          have huv_pos : 0 < v u * v y := mul_pos (hv_pos u) (hv_pos y)
          have hq_pos : 0 < v u * v y / ρ := div_pos huv_pos hρ_pos
          rw [← Real.mul_rpow (hv_pos u).le (hv_pos y).le,
            ← Real.rpow_natCast _ (k - 2 - 1), ← Real.rpow_mul hq_pos.le,
            ← Real.rpow_natCast _ (k - 1), ← Real.rpow_mul hq_pos.le]
          have hvu_split : (v u * v y) ^ ((2 : ℝ) / (k : ℝ)) =
              μ * (v u * v y / ρ) ^ ((2 : ℝ) / (k : ℝ)) := by
            rw [Real.div_rpow huv_pos.le hρ_pos.le]
            simp only [μ]
            field_simp [(Real.rpow_pos_of_pos hρ_pos _).ne']
          rw [hvu_split, mul_assoc, ← Real.rpow_add hq_pos]
          congr 2
          have hk3 : ((k - 2 - 1 : ℕ) : ℝ) = (k : ℝ) - 3 := by
            have h1 : k - 2 - 1 = k - 3 := by omega
            rw [h1, Nat.cast_sub hk]; norm_num
          have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
          rw [hk3, hk1]
          field_simp [hk_ne]
          ring
    have : Nonempty (PowerVert G k) := ⟨Sum.inl (Classical.arbitrary V)⟩
    have hrad : μ = powerSpectralRadius G k := by
      rw [powerSpectralRadius_eq_hypermatrix_spectralRadius]
      exact Hypermatrix.eq_spectralRadius_of_isEigenvector_of_mem_posOrthant (by omega : 2 ≤ k)
        (isSymmetric_powerAdjTensor G k) (isNonneg_powerAdjTensor G k) hx_pos heig
    rw [← hrad]
    simp only [μ]
    rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hρ_pos.le, div_mul_cancel₀ _ hk_ne,
      Real.rpow_two]
  · have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    have hGbot : G = ⊥ := by
      ext u v
      simp [Subsingleton.elim u v]
    have hρ0 : G.adjSpectralRadius = 0 := by
      subst hGbot
      exact SimpleGraph.adjSpectralRadius_bot
    have hA0 : powerAdjTensor G k = 0 := by
      classical
      ext m
      rw [powerAdjTensor_def, Hypergraph.adjTensor_apply, Pi.zero_apply]
      have hnot : Set.range m ∉ (powerHypergraph G k).edgeSet := by
        rw [mem_edgeSet_powerHypergraph_iff]
        rintro ⟨⟨e₀, he₀⟩, -⟩
        induction e₀ using Sym2.ind with
        | _ u v => exact G.ne_of_adj (G.mem_edgeSet.mp he₀) (Subsingleton.elim u v)
      simp only [hnot, ↓reduceIte]
    have hP0 : powerSpectralRadius G k = 0 := by
      have : Nonempty V := hG.nonempty
      have : Nonempty (PowerVert G k) := ⟨Sum.inl (Classical.arbitrary V)⟩
      rw [powerSpectralRadius_eq_hypermatrix_spectralRadius,
        Hypermatrix.spectralRadius_eq_eval_principalEigenvector (by omega : 2 ≤ k)
          (isSymmetric_powerAdjTensor G k) (isNonneg_powerAdjTensor G k), hA0,
        Hypermatrix.eval_def]
      simp
    rw [hP0, hρ0, zero_pow (by omega), zero_pow (by norm_num)]

/-- For a connected graph `G` on a nontrivial finite vertex set and `3 ≤ k`, the spectral radius
of `G^{(k)}` is strictly positive. -/
theorem powerSpectralRadius_pos_of_connected_nontrivial {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {k : ℕ} (hk : 3 ≤ k) :
    0 < powerSpectralRadius G k := by
  have : Nontrivial (PowerVert G k) := by
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    exact ⟨Sum.inl u, Sum.inl v, fun h ↦ huv (Sum.inl.inj h)⟩
  rw [powerSpectralRadius_eq_hypermatrix_spectralRadius]
  exact Hypermatrix.spectralRadius_pos_of_isWeaklyIrreducible (by omega : 2 ≤ k)
    (isSymmetric_powerAdjTensor G k) (isNonneg_powerAdjTensor G k)
    (isWeaklyIrreducible_powerAdjTensor_of_connected (by omega : 2 ≤ k) hG)

end Papers.arxiv_2302_10496
