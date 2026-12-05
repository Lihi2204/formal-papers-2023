module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: DARÍO GARCÍA, MELISSA ROBLES,
   "PSEUDOFINITENESS AND MEASURABILITY OF THE EVERYWHERE INFINITE FOREST", arXiv:2309.00991,
   https://arxiv.org/abs/2309.00991, DOI: https://doi.org/10.1017/jsl.2025.10172. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00991.Defs
public import Papers.arxiv_2309_00991.StabilityRanks
public import Papers.arxiv_2309_00991.SteinerInvariants
public import Papers.arxiv_2309_00991.MorleyRank
public import Papers.arxiv_2309_00991.ForestUltraproducts
public import Papers.arxiv_2309_00991.PseudofiniteCountingNVar
public import Papers.arxiv_2309_00991.OneVarDimension

import Mathlib.Data.Set.Card
import Papers.arxiv_2309_00991.AcyclicGraphs
import Papers.arxiv_2309_00991.DefinableCounting

/-!
# Tuple-Rank Sandwich and Exact-Regime Bounds for Counting Polynomials (`arXiv:2309.00991v1`, §6)

Inductive tuple-rank bounds relating `exactTupleRank` of realizations in a forest ultraproduct
`IsForestUltraproduct H d U` to the lexicographic leading pair-degree `leadingPairDeg p` of the
nonstandard counting polynomial `p ∈ ℤ[t₁, t₂]`.

## Main declarations

* `exactTupleRank_sandwich_dist`: general-`k` upper bound
  `exactTupleRank G (Set.range a) x ≤ pairDegToOrdinal (leadingPairDeg p)` for every realization
  and lower bound `ω * (leadingPairDeg p).1 ≤ exactTupleRank G (Set.range a) x` for a witness
  `x`, alongside `0 < leadingCoeffLex p`.
* `exists_exactTupleRank_ge_pairDeg_of_fst_eq_zero`: attains
  `pairDegToOrdinal (leadingPairDeg p) ≤ exactTupleRank G (Set.range a) x` whenever
  `(leadingPairDeg p).1 = 0`.
* `exists_exactTupleRank_ge_pairDeg_of_distinct_nonConnComponents`: attains
  `pairDegToOrdinal (leadingPairDeg p) ≤ exactTupleRank G (Set.range a) x` whenever distinct
  coordinates outside `connClosure G (Set.range a)` lie in pairwise disconnected components.

## Source correspondence

* `main.tex` (`arXiv:2309.00991v1`): §6 (`L1268–1288`),
  inductive rank vs. polynomial pair-degree comparison for Theorem 6.2.

## Formalization notes

* Supports the repaired arbitrary-arity formulation of Theorem 6.2 (`main.tex` `L1256–1288`),
  isolating the exact tuple-rank sandwich vs. the exact-equality subcases.
-/

public section

namespace Papers.arxiv_2309_00991

open FirstOrder FirstOrder.Language SimpleGraph Set Filter Ordinal Cardinal
open scoped Cardinal Ordinal

universe uV

/-! ## Section 1: Saturation, Rank Bounds, and `Fin.snoc` Invariant Laws -/

private lemma exists_cast_rep_tuple_dim {V : ℕ → Type uV} (U : Ultrafilter ℕ) {m : ℕ}
    (a : Fin m → (U : Filter ℕ).Product V) :
    ∃ a_rep : Fin m → ∀ k, V k, a = fun r ↦ (a_rep r : (U : Filter ℕ).Product V) :=
  ⟨fun r ↦ Quotient.out (a r), funext fun r ↦ (Quotient.out_eq (a r)).symm⟩

private lemma isTypeSaturated_dist_dim {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) :
    let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
      distStructure (ultraproductGraph H U)
    distLang.IsTypeSaturated ((U : Filter ℕ).Product V) ℵ₁ := by
  let _ : ∀ k, Nonempty (V k) := (isForestUltraproduct_iff.mp hF).1
  let _ : ∀ k, distLang.Structure (V k) := fun k ↦ distStructure (H k)
  have hsat := isTypeSaturated_ultraproduct_distLang_aleph1_of_cofinite V U
    (isForestUltraproduct_iff.mp hF).2.2.1
  exact hF.model_T_infty_dist.1 ▸ hsat

private lemma connClosure_mono_dim {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hAB : A ⊆ B) : connClosure G A ⊆ connClosure G B := fun _ hx ↦
  let ⟨a, ha, h⟩ := mem_connClosure_iff.mp hx
  mem_connClosure_iff.mpr ⟨a, hAB ha, h⟩

private lemma connClosure_of_edist_lt_top_dim {V : Type*} {G : SimpleGraph V} {A : Set V}
    {x y : V} (hxy : G.edist x y < ⊤) (hy : y ∈ connClosure G A) : x ∈ connClosure G A :=
  let ⟨a, ha, hya⟩ := mem_connClosure_iff.mp hy
  mem_connClosure_iff.mpr
    ⟨a, ha, lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr ⟨hxy, hya⟩)⟩

private lemma edist_eq_top_of_not_connClosure_dim {V : Type*} {G : SimpleGraph V} {A : Set V}
    {x y : V} (hx : x ∉ connClosure G A) (hy : y ∈ connClosure G A) : G.edist x y = ⊤ :=
  eq_top_iff.mpr (not_lt.mp fun hlt ↦ hx (connClosure_of_edist_lt_top_dim hlt hy))

private lemma edistToSet_convClosure_lt_top_iff_dim {V : Type*} (G : SimpleGraph V) (A : Set V)
    (b : V) : G.edistToSet b (convClosure G A) < ⊤ ↔ b ∈ connClosure G A := by
  classical
  refine ⟨fun hlt ↦ ?_, fun hb ↦ by
    let ⟨a, ha, hba⟩ := mem_connClosure_iff.mp hb
    exact (G.edistToSet_le_of_mem (subset_convClosure G A ha)).trans_lt hba⟩
  by_contra hb_not
  have htop : ∀ c ∈ convClosure G A, G.edist b c = ⊤ := fun c hc ↦ by
    obtain ⟨a₁, ha₁, _, _, hcp⟩ := mem_convClosure_iff.mp hc
    obtain ⟨p, _, hpc⟩ := mem_pathSet_iff.mp hcp
    have hca₁ : G.edist c a₁ < ⊤ := by
      rw [SimpleGraph.edist_comm]
      exact lt_of_le_of_lt (p.takeUntil c hpc).edist_le (ENat.natCast_lt_top _)
    exact eq_top_iff.mpr (not_lt.mp fun hbc ↦
      hb_not (connClosure_of_edist_lt_top_dim hbc (mem_connClosure_iff.mpr ⟨a₁, ha₁, hca₁⟩)))
  exact hlt.ne (eq_top_iff.mpr (G.le_edistToSet_iff.mpr fun c hc ↦ (htop c hc).ge))

private lemma edistToSet_convClosure_eq_top_iff_dim {V : Type*} (G : SimpleGraph V) (A : Set V)
    (b : V) : G.edistToSet b (convClosure G A) = ⊤ ↔ b ∉ connClosure G A := by
  rw [← not_iff_not, not_not, ← ne_eq, ← lt_top_iff_ne_top]
  exact edistToSet_convClosure_lt_top_iff_dim G A b

private lemma mul_omega_add_nat_lt_dim {m₁ k₁ m₂ : ℕ} (hm : m₁ < m₂) :
    ω * (m₁ : Ordinal.{0}) + (k₁ : Ordinal.{0}) < ω * (m₂ : Ordinal.{0}) := by
  have h1 : ω * (m₁ : Ordinal.{0}) + (k₁ : Ordinal.{0}) <
      ω * ((m₁ + 1 : ℕ) : Ordinal.{0}) := by
    rw [Nat.cast_add_one, mul_add_one]; exact add_lt_add_right (Ordinal.natCast_lt_omega0 _) _
  exact h1.trans_le (mul_le_mul_right (Nat.cast_le.mpr hm) ω)

private lemma le_nonConnComponentCount_of_le_exactTupleRank {V : Type*} {G : SimpleGraph V}
    {A : Set V} {n m₀ : ℕ} {b : Fin n → V}
    (hle : ω * (m₀ : Ordinal.{0}) ≤ exactTupleRank G A b) :
    m₀ ≤ nonConnComponentCount G A b := by
  rw [exactTupleRank_def] at hle
  by_contra hlt
  exact absurd (mul_omega_add_nat_lt_dim (lt_of_not_ge hlt)) (not_lt_of_ge hle)

private lemma mem_connClosure_of_exactTupleRank_lt_omega {V : Type*} {G : SimpleGraph V}
    {A : Set V} {n : ℕ} {b : Fin n → V} (hlt : exactTupleRank G A b < ω) :
    ∀ i : Fin n, b i ∈ connClosure G A := by
  let _ := Classical.propDecidable
  rw [exactTupleRank_def] at hlt
  have hm0 : nonConnComponentCount G A b = 0 := by
    by_contra hm_ne
    have hm1 : (1 : Ordinal.{0}) ≤ (nonConnComponentCount G A b : Ordinal.{0}) := by
      exact_mod_cast Nat.pos_of_ne_zero hm_ne
    have hge : ω ≤ ω * (nonConnComponentCount G A b : Ordinal.{0}) +
        (connSteinerRank G A b : Ordinal.{0}) := by
      calc ω = ω * (1 : Ordinal.{0}) := (mul_one ω).symm
        _ ≤ ω * (nonConnComponentCount G A b : Ordinal.{0}) :=
          mul_le_mul_right hm1 ω
        _ ≤ _ := le_self_add
    exact absurd hlt (not_lt_of_ge hge)
  simp only [nonConnComponentCount_def, Finset.card_eq_zero, Finset.image_eq_empty,
    Finset.filter_eq_empty_iff, Finset.mem_univ, not_not, forall_true_left] at hm0
  exact hm0

private lemma range_snoc_dim {V : Type*} {n : ℕ} (b : Fin n → V) (c : V) :
    Set.range (Fin.snoc b c) = insert c (Set.range b) := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ Fin.lastCases (fun h ↦ Or.inl (by rw [Fin.snoc_last] at h; exact h.symm))
      (fun i₀ h ↦ Or.inr ⟨i₀, by rwa [Fin.snoc_castSucc] at h⟩) i hi,
    fun h ↦ h.elim (fun h ↦ ⟨Fin.last n, by rw [Fin.snoc_last, h]⟩)
      fun ⟨i, h⟩ ↦ ⟨Fin.castSucc i, by rw [Fin.snoc_castSucc, h]⟩⟩

private lemma nonConnComponentCount_snoc_ge {V : Type*} (G : SimpleGraph V) (A : Set V) {n : ℕ}
    (b : Fin n → V) (c : V) :
    nonConnComponentCount G A b ≤ nonConnComponentCount G A (Fin.snoc b c) := by
  let _ := Classical.propDecidable
  let bc : Fin (n + 1) → V := Fin.snoc b c
  let cl_b := fun i : Fin n ↦ Finset.univ.filter fun j : Fin n ↦ G.edist (b i) (b j) < ⊤
  let cl_bc := fun i : Fin (n + 1) ↦
    Finset.univ.filter fun j : Fin (n + 1) ↦ G.edist (bc i) (bc j) < ⊤
  let res : Finset (Fin (n + 1)) → Finset (Fin n) :=
    fun s ↦ Finset.univ.filter fun j : Fin n ↦ j.castSucc ∈ s
  have hres : ∀ i : Fin n, res (cl_bc i.castSucc) = cl_b i := fun i ↦ by
    ext j
    simp only [res, cl_bc, cl_b, Finset.mem_filter, Finset.mem_univ, true_and, bc,
      Fin.snoc_castSucc]
  have hsub :
      ((Finset.univ.filter fun i : Fin n ↦ b i ∉ connClosure G A).image cl_b) ⊆
      ((Finset.univ.filter fun i : Fin (n + 1) ↦ bc i ∉ connClosure G A).image cl_bc).image
        res := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, hi, rfl⟩
    have hi_bc : i.castSucc ∈ Finset.univ.filter fun k : Fin (n + 1) ↦ bc k ∉ connClosure G A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [bc] using (Finset.mem_filter.mp hi).2⟩
    exact Finset.mem_image.mpr ⟨cl_bc i.castSucc, Finset.mem_image_of_mem _ hi_bc, hres i⟩
  rw [nonConnComponentCount_def, nonConnComponentCount_def]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma card_image_snoc_cast_eq_dim {V : Type*} (G : SimpleGraph V) (A : Set V) {n : ℕ}
    (b : Fin n → V) (c : V) (hlast : ∀ i : Fin n, b i ∉ connClosure G A → G.edist (b i) c = ⊤) :
    let _ := Classical.propDecidable
    let bc : Fin (n + 1) → V := Fin.snoc b c
    let cl_b := fun i : Fin n ↦ Finset.univ.filter fun j : Fin n ↦ G.edist (b i) (b j) < ⊤
    let cl_bc := fun i : Fin (n + 1) ↦
      Finset.univ.filter fun j : Fin (n + 1) ↦ G.edist (bc i) (bc j) < ⊤
    ((Finset.univ.filter fun i : Fin n ↦ b i ∉ connClosure G A).image
        (fun i ↦ cl_bc i.castSucc)) =
      ((Finset.univ.filter fun i : Fin n ↦ b i ∉ connClosure G A).image cl_b).image
        (Finset.image Fin.castSucc) ∧
    Function.Injective (Finset.image (Fin.castSucc : Fin n → Fin (n + 1))) := by
  let _ := Classical.propDecidable; let bc : Fin (n + 1) → V := Fin.snoc b c
  have hcl : ∀ i : Fin n, b i ∉ connClosure G A →
      (Finset.univ.filter fun j : Fin (n + 1) ↦ G.edist (bc i.castSucc) (bc j) < ⊤) =
      Finset.image Fin.castSucc (Finset.univ.filter fun j : Fin n ↦ G.edist (b i) (b j) < ⊤) := by
    intro i hi; ext j; induction j using Fin.lastCases with
    | last =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bc, Fin.snoc_castSucc,
        Fin.snoc_last, Finset.mem_image, hlast i hi, lt_self_iff_false, false_iff]
      rintro ⟨k, -, hk⟩
      exact (Fin.castSucc_lt_last k).ne hk
    | cast j₀ =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bc, Fin.snoc_castSucc,
        Finset.mem_image]
      exact ⟨fun hlt ↦ ⟨j₀, hlt, rfl⟩, fun ⟨k, hk, hkj⟩ ↦ Fin.castSucc_injective _ hkj ▸ hk⟩
  refine ⟨?_, fun _ _ h ↦ Finset.ext fun x ↦ ?_⟩
  · ext s; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, heq⟩ ↦ ⟨_, ⟨i, hi, rfl⟩, (hcl i hi).symm.trans heq⟩,
      fun ⟨_, ⟨i, hi, ht⟩, heq⟩ ↦ ⟨i, hi, (hcl i hi).trans (ht ▸ heq)⟩⟩
  · exact ⟨fun hx ↦ let ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem _ hx)
        Fin.castSucc_injective _ hyx ▸ hy,
      fun hx ↦ let ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_image_of_mem _ hx)
        Fin.castSucc_injective _ hyx ▸ hy⟩

private lemma exactTupleRank_snoc_of_mem_connClosure_dim {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {A : Set V} (hA : A.Finite) {n : ℕ} (b : Fin n → V) {c : V}
    (hc : c ∈ connClosure G A) :
    exactTupleRank G A (Fin.snoc b c) =
      Ordinal.nadd (exactTupleRank G A b) (ordinalDist G c (A ∪ Set.range b)) := by
  let _ := Classical.propDecidable; let bc : Fin (n + 1) → V := Fin.snoc b c
  have hlast : ∀ i : Fin n, b i ∉ connClosure G A → G.edist (b i) c = ⊤ := fun i hi ↦
    edist_eq_top_of_not_connClosure_dim hi hc
  obtain ⟨himg_eq, hinj⟩ := card_image_snoc_cast_eq_dim G A b c hlast
  have hm : nonConnComponentCount G A bc = nonConnComponentCount G A b := by
    rw [nonConnComponentCount_def, nonConnComponentCount_def]; dsimp only
    have himg : (Finset.univ.filter fun i : Fin (n + 1) ↦ bc i ∉ connClosure G A).image
          (fun i ↦ Finset.univ.filter fun j : Fin (n + 1) ↦ G.edist (bc i) (bc j) < ⊤) =
        (Finset.univ.filter fun i : Fin n ↦ b i ∉ connClosure G A).image
          (fun i ↦ Finset.univ.filter fun j : Fin (n + 1) ↦
            G.edist (bc i.castSucc) (bc j) < ⊤) := by
      ext s; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, fun ⟨i₀, hi₀, heq⟩ ↦ ⟨i₀.castSucc, by simpa [bc] using hi₀, heq⟩⟩
      rintro ⟨i, hi, rfl⟩; induction i using Fin.lastCases with
      | last => exact absurd hc (by simpa [bc] using hi)
      | cast i₀ => exact ⟨i₀, by simpa [bc] using hi, rfl⟩
    rw [himg, himg_eq, Finset.card_image_of_injective _ hinj]
  let S := A ∪ (Set.range b ∩ connClosure G A)
  have hS_fin : S.Finite := hA.union ((Set.finite_range b).inter_of_left _)
  have hset_snoc : A ∪ (Set.range bc ∩ connClosure G A) = insert c S := by
    rw [show Set.range bc = insert c (Set.range b) from range_snoc_dim b c]
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_insert_iff, S]
    exact ⟨fun h ↦ h.elim (fun hxA ↦ Or.inr (Or.inl hxA)) fun ⟨hx, hxc⟩ ↦
        hx.elim (fun rfl ↦ Or.inl rfl) fun hxb ↦ Or.inr (Or.inr ⟨hxb, hxc⟩),
      fun h ↦ h.elim (fun hxc ↦ Or.inr ⟨Or.inl hxc, hxc ▸ hc⟩) fun h' ↦
        h'.elim Or.inl fun ⟨hxb, hxc⟩ ↦ Or.inr ⟨Or.inr hxb, hxc⟩⟩
  have hltS : G.edistToSet c (convClosure G S) < ⊤ :=
    let ⟨a, ha, hca⟩ := mem_connClosure_iff.mp hc
    (G.edistToSet_le_of_mem (subset_convClosure G S (Or.inl ha))).trans_lt hca
  have hdist_eq : G.edistToSet c (convClosure G S) =
      G.edistToSet c (convClosure G (A ∪ Set.range b)) := by
    refine le_antisymm ?_ (G.le_edistToSet_iff.mpr fun x hx ↦ G.edistToSet_le_of_mem
      (convClosure_mono (Set.union_subset_union_right A Set.inter_subset_left) hx))
    rw [G.le_edistToSet_iff]; intro x hx
    by_cases hxc : G.edist c x < ⊤
    · have hx_conn : x ∈ connClosure G A :=
        connClosure_of_edist_lt_top_dim (by rwa [SimpleGraph.edist_comm]) hc
      exact G.edistToSet_le_of_mem (convClosure_inter_connClosure A (Set.range b) ▸ ⟨hx, hx_conn⟩)
    · exact hltS.le.trans (not_lt.mp hxc)
  have hk : connSteinerRank G A bc =
      connSteinerRank G A b + (G.edistToSet c (convClosure G (A ∪ Set.range b))).toNat := by
    rw [connSteinerRank_def, connSteinerRank_def, hset_snoc,
      ncard_sdiff_split (convClosure_mono Set.subset_union_left)
        (convClosure_mono (Set.subset_insert c S)) (finite_convClosure hG (hS_fin.insert c)),
      ncard_convClosure_insert_sdiff hG S hltS, hdist_eq]
  rw [exactTupleRank_def, exactTupleRank_def, hm, hk,
    ordinalDist_of_coe (ENat.natCast_toNat (hdist_eq ▸ hltS).ne).symm,
    Nat.cast_add, ← add_assoc, Ordinal.nadd_natCast]

private lemma exactTupleRank_snoc_of_edist_eq_top_dim {V : Type*} {G : SimpleGraph V}
    {A : Set V} {n : ℕ} (b : Fin n → V) {c : V}
    (hc : c ∉ connClosure G A) (hed : ∀ i : Fin n, G.edist c (b i) = ⊤) :
    exactTupleRank G A (Fin.snoc b c) = Ordinal.nadd (exactTupleRank G A b) ω ∧
      ordinalDist G c (A ∪ Set.range b) = ω := by
  let _ := Classical.propDecidable; let bc : Fin (n + 1) → V := Fin.snoc b c
  have hlast : ∀ i : Fin n, b i ∉ connClosure G A → G.edist (b i) c = ⊤ := fun i _ ↦ by
    rw [SimpleGraph.edist_comm]; exact hed i
  obtain ⟨himg_eq, hinj⟩ := card_image_snoc_cast_eq_dim G A b c hlast
  have hm : nonConnComponentCount G A bc = nonConnComponentCount G A b + 1 := by
    rw [nonConnComponentCount_def, nonConnComponentCount_def]; dsimp only
    have hcl_last : (Finset.univ.filter fun j : Fin (n + 1) ↦
        G.edist (bc (Fin.last n)) (bc j) < ⊤) = {Fin.last n} := by
      ext j; induction j using Fin.lastCases with
      | last => simp [SimpleGraph.edist_self]
      | cast j₀ =>
        simp [bc, Fin.snoc_last, Fin.snoc_castSucc, hed j₀, (Fin.castSucc_lt_last j₀).ne]
    have himg : (Finset.univ.filter fun i : Fin (n + 1) ↦ bc i ∉ connClosure G A).image
          (fun i ↦ Finset.univ.filter fun j : Fin (n + 1) ↦ G.edist (bc i) (bc j) < ⊤) =
        insert {Fin.last n} ((Finset.univ.filter fun i : Fin n ↦ b i ∉ connClosure G A).image
          (fun i ↦ Finset.univ.filter fun j : Fin (n + 1) ↦
            G.edist (bc i.castSucc) (bc j) < ⊤)) := by
      ext s; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨?_, fun h ↦ h.elim (fun h ↦ ⟨Fin.last n, by simpa [bc] using hc, h ▸ hcl_last⟩)
        fun ⟨i₀, hi₀, heq⟩ ↦ ⟨i₀.castSucc, by simpa [bc] using hi₀, heq⟩⟩
      rintro ⟨i, hi, rfl⟩; induction i using Fin.lastCases with
      | last => exact Or.inl hcl_last
      | cast i₀ => exact Or.inr ⟨i₀, by simpa [bc] using hi, rfl⟩
    rw [himg, Finset.card_insert_of_notMem (by
      rw [himg_eq]; simp only [Finset.mem_image, not_exists, not_and]; rintro t - ht
      rcases Finset.mem_image.mp (ht.symm ▸ Finset.mem_singleton_self _) with ⟨k, -, hk⟩
      exact (Fin.castSucc_lt_last k).ne hk), himg_eq, Finset.card_image_of_injective _ hinj]
  have hset : Set.range bc ∩ connClosure G A = Set.range b ∩ connClosure G A := by
    rw [show Set.range bc = insert c (Set.range b) from range_snoc_dim b c]
    ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff]
    exact ⟨fun ⟨hx, hxc⟩ ↦ ⟨hx.elim (fun heq ↦ absurd (heq ▸ hxc) hc) id, hxc⟩,
      fun ⟨hx, hxc⟩ ↦ ⟨Or.inr hx, hxc⟩⟩
  have hk : connSteinerRank G A bc = connSteinerRank G A b := by
    rw [connSteinerRank_def, connSteinerRank_def, hset]
  have hc_not : c ∉ connClosure G (A ∪ Set.range b) := fun hmem ↦ by
    obtain ⟨x, hxA | ⟨i, rfl⟩, hcx⟩ := mem_connClosure_iff.mp hmem
    · exact hc (mem_connClosure_iff.mpr ⟨x, hxA, hcx⟩)
    · exact absurd (hed i ▸ hcx) (lt_irrefl _)
  refine ⟨?_, ordinalDist_of_top ((edistToSet_convClosure_eq_top_iff_dim G _ c).mpr hc_not)⟩
  rw [exactTupleRank_def, exactTupleRank_def, hm, hk]
  have hmul : Ordinal.nadd (ω * (nonConnComponentCount G A b : Ordinal.{0})) ω =
      ω * ((nonConnComponentCount G A b + 1 : ℕ) : Ordinal.{0}) := by
    simpa [Ordinal.opow_one] using
      Ordinal.nadd_omega0_opow_mul_natCast (1 : Ordinal.{0}) (nonConnComponentCount G A b) 1
  rw [← hmul, ← Ordinal.nadd_natCast, Ordinal.nadd_right_comm, Ordinal.nadd_natCast]

private lemma exactTupleRank_snoc_of_edist_lt_top {V : Type*} (G : SimpleGraph V) (A : Set V)
    {n : ℕ} (b : Fin n → V) {c : V} (hc : c ∉ connClosure G A) {j₀ : Fin n}
    (hj₀ : G.edist c (b j₀) < ⊤) :
    exactTupleRank G A (Fin.snoc b c) ≤ exactTupleRank G A b := by
  let _ := Classical.propDecidable
  let bc : Fin (n + 1) → V := Fin.snoc b c
  let cl_b := fun i : Fin n ↦ Finset.univ.filter fun j : Fin n ↦ G.edist (b i) (b j) < ⊤
  let cl_bc := fun i : Fin (n + 1) ↦
    Finset.univ.filter fun j : Fin (n + 1) ↦ G.edist (bc i) (bc j) < ⊤
  let extendCl : Finset (Fin n) → Finset (Fin (n + 1)) := fun s ↦
    if j₀ ∈ s then insert (Fin.last n) (s.image Fin.castSucc) else s.image Fin.castSucc
  have hbj₀ : b j₀ ∉ connClosure G A := fun hmem ↦
    hc (connClosure_of_edist_lt_top_dim hj₀ hmem)
  have hbi_iff : ∀ i : Fin n, G.edist (b i) c < ⊤ ↔ G.edist (b i) (b j₀) < ⊤ := fun i ↦
    ⟨fun h ↦ lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr ⟨h, hj₀⟩),
      fun h ↦ lt_of_le_of_lt G.edist_triangle
        (ENat.add_lt_top.mpr ⟨h, by rwa [SimpleGraph.edist_comm]⟩)⟩
  have hcl_cast : ∀ i : Fin n, cl_bc i.castSucc = extendCl (cl_b i) := fun i ↦ by
    ext k
    induction k using Fin.lastCases with
    | last =>
      simp only [cl_bc, extendCl, Finset.mem_filter, Finset.mem_univ, true_and, bc,
        Fin.snoc_castSucc, Fin.snoc_last]
      split_ifs with hj
      · simp only [Finset.mem_insert, true_or, iff_true]
        dsimp only [cl_b] at hj
        exact (hbi_iff i).mpr (Finset.mem_filter.mp hj).2
      · simp only [Finset.mem_image]
        dsimp only [cl_b] at hj
        exact ⟨fun hic ↦
            False.elim (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, (hbi_iff i).mp hic⟩)),
          fun ⟨k₀, _, h⟩ ↦ absurd h (Fin.castSucc_lt_last k₀).ne⟩
    | cast k₀ =>
      simp only [cl_bc, extendCl, Finset.mem_filter, Finset.mem_univ, true_and, bc,
        Fin.snoc_castSucc]
      split_ifs with hj
      · simp only [Finset.mem_insert, (Fin.castSucc_lt_last k₀).ne, false_or, Finset.mem_image]
        exact ⟨fun h ↦ ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩,
          fun ⟨t, ht, htk⟩ ↦ Fin.castSucc_injective _ htk ▸ (Finset.mem_filter.mp ht).2⟩
      · simp only [Finset.mem_image]
        exact ⟨fun h ↦ ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩,
          fun ⟨t, ht, htk⟩ ↦ Fin.castSucc_injective _ htk ▸ (Finset.mem_filter.mp ht).2⟩
  have hcl_last : cl_bc (Fin.last n) = cl_bc j₀.castSucc := by
    ext k
    simp only [cl_bc, Finset.mem_filter, Finset.mem_univ, true_and, bc, Fin.snoc_last,
      Fin.snoc_castSucc]
    exact ⟨fun h ↦ lt_of_le_of_lt G.edist_triangle
        (ENat.add_lt_top.mpr ⟨by rwa [SimpleGraph.edist_comm], h⟩),
      fun h ↦ lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr ⟨hj₀, h⟩)⟩
  have hsub :
      ((Finset.univ.filter fun i : Fin (n + 1) ↦ bc i ∉ connClosure G A).image cl_bc) ⊆
      ((Finset.univ.filter fun i : Fin n ↦ b i ∉ connClosure G A).image cl_b).image
        extendCl := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, hi, rfl⟩
    induction i using Fin.lastCases with
    | last =>
      exact Finset.mem_image.mpr ⟨cl_b j₀,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj₀⟩),
        (hcl_last.trans (hcl_cast j₀)).symm⟩
    | cast i₀ =>
      have hi₀ : i₀ ∈ Finset.univ.filter fun i : Fin n ↦ b i ∉ connClosure G A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [bc] using (Finset.mem_filter.mp hi).2⟩
      exact Finset.mem_image.mpr ⟨cl_b i₀, Finset.mem_image_of_mem _ hi₀, (hcl_cast i₀).symm⟩
  have hm : nonConnComponentCount G A bc ≤ nonConnComponentCount G A b := by
    rw [nonConnComponentCount_def, nonConnComponentCount_def]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hset : Set.range bc ∩ connClosure G A = Set.range b ∩ connClosure G A := by
    rw [show Set.range bc = insert c (Set.range b) from range_snoc_dim b c]
    ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff]
    exact ⟨fun ⟨hx, hxc⟩ ↦ ⟨hx.elim (fun heq ↦ absurd (heq ▸ hxc) hc) id, hxc⟩,
      fun ⟨hx, hxc⟩ ↦ ⟨Or.inr hx, hxc⟩⟩
  have hk : connSteinerRank G A bc = connSteinerRank G A b := by
    rw [connSteinerRank_def, connSteinerRank_def, hset]
  rw [exactTupleRank_def, exactTupleRank_def, hk]
  exact add_le_add (mul_le_mul_right (Nat.cast_le.mpr hm) ω) le_rfl

private lemma exactTupleRank_snoc_le {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {A : Set V} (hA : A.Finite) {n : ℕ} (b : Fin n → V) (c : V) :
    exactTupleRank G A (Fin.snoc b c) ≤
      Ordinal.nadd (exactTupleRank G A b) (ordinalDist G c (A ∪ Set.range b)) := by
  by_cases hc : c ∈ connClosure G A
  · exact (exactTupleRank_snoc_of_mem_connClosure_dim hG hA b hc).le
  · by_cases hed : ∀ i : Fin n, G.edist c (b i) = ⊤
    · obtain ⟨h1, h2⟩ := exactTupleRank_snoc_of_edist_eq_top_dim b hc hed
      rw [h1, h2]
    · push Not at hed
      obtain ⟨j₀, hj₀⟩ := hed
      have hj₀_lt : G.edist c (b j₀) < ⊤ := lt_top_iff_ne_top.mpr hj₀
      exact (exactTupleRank_snoc_of_edist_lt_top G A b hc hj₀_lt).trans (Ordinal.le_nadd_right _ _)

/-! ## Section 2: General-$k$ Inductive Counting vs. Rank Bounds (`distLang`) -/

private lemma range_sumElim_finSumFinEquiv_symm {M : Type*} {n m : ℕ}
    (y : Fin n → M) (a : Fin m → M) :
    Set.range (Sum.elim y a ∘ finSumFinEquiv.symm) = Set.range a ∪ Set.range y := by
  ext z
  simp only [Set.mem_range, Set.mem_union, Function.comp_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, rfl⟩
    rcases finSumFinEquiv.symm t with j | i
    · exact Or.inr ⟨j, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨finSumFinEquiv (Sum.inr i), by simp⟩
    · exact ⟨finSumFinEquiv (Sum.inl j), by simp⟩

private lemma snoc_init_last {M : Type*} {n : ℕ} (x : Fin (n + 1) → M) :
    Fin.snoc (x ∘ Fin.castSucc) (x (Fin.last n)) = x := by
  ext i
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simp

private lemma ordinalDist_le_of_realize_oneVar_dist {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {m : ℕ}
    (φ : distLang.Formula (Fin 1 ⊕ Fin m)) (b : Fin m → (U : Filter ℕ).Product V)
    {q : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardDist H U φ b = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) q)
    {c : (U : Filter ℕ).Product V}
    (hc : (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
      distStructure (ultraproductGraph H U); (φ.instParam b).Realize ![c])) :
    ordinalDist (ultraproductGraph H U) c (Set.range b) ≤ pairDegToOrdinal (leadingPairDeg q) := by
  let M := (U : Filter ℕ).Product V
  let G := ultraproductGraph H U
  let _ : distLang.Structure M := distStructure G
  let _ : Nonempty M := (hF.infinite).nonempty
  obtain ⟨-, hrk⟩ := hasOrdMorleyRankIn_oneVar_of_isForestUltraproduct_dist hF φ b hp ⟨![c], hc⟩
  have hSat := isTypeSaturated_dist_dim hF
  let A : Set M := Set.range b
  have hA : A.Finite := Set.finite_range b
  have hA_card : #A < ℵ₁ := by
    have : Finite ↥A := hA.to_subtype
    exact (Cardinal.lt_aleph0_of_finite ↥A).trans (by simp)
  let φA : distLang[[A]].Formula (Fin 1) := ((distLang.lhomWithConstants A).onFormula φ).subst
    (Sum.elim Term.var fun j ↦ (distLang.con ⟨b j, Set.mem_range_self j⟩).term)
  have hcongr : ∀ z : Fin 1 → M, (φ.instParam b).Realize z ↔ φA.toAmbient.Realize z := fun z ↦ by
    rw [Formula.realize_toAmbient]
    refine Iff.symm ?_
    dsimp only [φA]
    rw [Formula.Realize, BoundedFormula.realize_subst, Formula.realize_instParam,
      ← Formula.Realize, LHom.realize_onFormula]
    exact Eq.to_iff <| congrArg φ.Realize (by ext (u | v) <;> simp)
  have hrk_not : ¬ (φA.toAmbient).OrdMorleyRankGeIn M
      (pairDegToOrdinal (leadingPairDeg q) + 1) := by
    rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
      ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff] at hrk
    intro hsucc
    exact hrk.2 ((Formula.OrdMorleyRankGeIn.congr hcongr).mpr hsucc)
  have hc_type := hasSURank_and_hasTypeOrdMorleyRank_oneVar_T_infty_dist G rfl
    hF.model_T_infty_dist.2 hSat Cardinal.aleph0_lt_aleph_one.le hA c
  by_contra hlt
  have hsucc : pairDegToOrdinal (leadingPairDeg q) + 1 ≤ ordinalDist G c A :=
    Order.add_one_le_of_lt (lt_of_not_ge hlt)
  have hc_ge : (φA.toAmbient).OrdMorleyRankGeIn M (pairDegToOrdinal (leadingPairDeg q) + 1) :=
    (ordMorleyRankGeIn_iff_exists_type hSat Cardinal.aleph0_lt_aleph_one.le hA_card φA _).mpr
      ⟨![c], (Formula.realize_toAmbient φA).mp ((hcongr ![c]).mp hc),
        (hasTypeOrdMorleyRank_iff.mp hc_type.2).1.anti_left hsucc⟩
  exact hrk_not hc_ge

private lemma exists_generic_oneVar_ordinalDist_eq {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {m : ℕ}
    (φ : distLang.Formula (Fin 1 ⊕ Fin m)) (b : Fin m → (U : Filter ℕ).Product V)
    {q : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardDist H U φ b = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) q)
    (hne : ∃ z : Fin 1 → (U : Filter ℕ).Product V,
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U); (φ.instParam b).Realize z)) :
    let M := (U : Filter ℕ).Product V
    let G := ultraproductGraph H U
    let _ : distLang.Structure M := distStructure G
    ∃ c : M, (φ.instParam b).Realize ![c] ∧
      ordinalDist G c (Set.range b) = pairDegToOrdinal (leadingPairDeg q) := by
  let M := (U : Filter ℕ).Product V
  let G := ultraproductGraph H U
  let _ : distLang.Structure M := distStructure G
  let _ : Nonempty M := (hF.infinite).nonempty
  obtain ⟨-, cVec, hc_real, -, hc_rm⟩ := exists_generic_oneVar_of_isForestUltraproduct_dist hF φ b
    (Set.finite_range b) Set.Subset.rfl hp hne
  have hbm : cVec = ![cVec 0] := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
  have hSat := isTypeSaturated_dist_dim hF
  have hboth := hasSURank_and_hasTypeOrdMorleyRank_oneVar_T_infty_dist G rfl
    hF.model_T_infty_dist.2 hSat Cardinal.aleph0_lt_aleph_one.le (Set.finite_range b) (cVec 0)
  rw [← hbm] at hboth
  have heq : ordinalDist G (cVec 0) (Set.range b) = pairDegToOrdinal (leadingPairDeg q) :=
    le_antisymm
      (not_lt.mp fun hlt ↦ (hasTypeOrdMorleyRank_iff.mp hc_rm).2
        ((hasTypeOrdMorleyRank_iff.mp hboth.2).1.anti_left (Order.add_one_le_of_lt hlt)))
      (not_lt.mp fun hlt ↦ (hasTypeOrdMorleyRank_iff.mp hboth.2).2
        ((hasTypeOrdMorleyRank_iff.mp hc_rm).1.anti_left (Order.add_one_le_of_lt hlt)))
  exact ⟨cVec 0, hbm ▸ hc_real, heq⟩

private lemma k_zero_poly_eq_one_dist {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {m : ℕ}
    (φ : distLang.Formula (Fin 0 ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hne : ∃ x : Fin 0 → (U : Filter ℕ).Product V,
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U); (φ.instParam a).Realize x)) :
    p = 1 := by
  classical
  obtain ⟨a_rep, ha_rep⟩ := exists_cast_rep_tuple_dim U a
  let _ : ∀ k, Nonempty (V k) := (isForestUltraproduct_iff.mp hF).1
  let _ : ∀ k, distLang.Structure (V k) := fun k ↦ distStructure (H k)
  let M := (U : Filter ℕ).Product V
  let φ₀ : distLang.Formula (Fin m) := φ.relabel (Sum.elim Fin.elim0 id)
  have hcomp_M : Sum.elim (Fin.elim0 : Fin 0 → M) a = a ∘ Sum.elim Fin.elim0 id := by
    ext (i | j)
    · exact Fin.elim0 i
    · rfl
  have hφ₀_M : @Formula.Realize distLang M
      (@Ultraproduct.structure ℕ V U distLang (fun k ↦ distStructure (H k))) (Fin m) φ₀
      (fun r ↦ (a_rep r : M)) := by
    obtain ⟨x, hx⟩ := hne
    rw [hF.model_T_infty_dist.1] at hx
    rw [Formula.realize_instParam, Subsingleton.elim x Fin.elim0, hcomp_M] at hx
    rw [← ha_rep]
    exact Formula.realize_relabel.mpr hx
  have hev := (Ultraproduct.realize_formula_cast (M := V) (u := U) φ₀ a_rep).mp hφ₀_M
  refine evalNonstdPoly_injective hF ?_
  rw [← hp, ha_rep, nonstdCardDist_cast,
    show (1 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C 1 from (map_one _).symm,
    evalNonstdPoly_C, show ((1 : ℤ) : Filter.Germ (U : Filter ℕ) ℤ) =
      toFilterGerm (U : Filter ℕ) (fun _ ↦ (1 : ℤ)) from rfl,
    toFilterGerm_eq_iff]
  refine hev.mono fun k hk ↦ ?_
  have hcomp_k : ∀ x : Fin 0 → V k,
      Sum.elim x (fun r ↦ a_rep r k) = (fun r ↦ a_rep r k) ∘ Sum.elim Fin.elim0 id := fun x ↦ by
    ext (i | j)
    · exact Fin.elim0 i
    · rfl
  have hset : {x : Fin 0 → V k | φ.Realize (Sum.elim x (fun r ↦ a_rep r k))} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hcomp_k x]
    exact Formula.realize_relabel.mp hk
  dsimp only
  rw [fiberCard_def, hset, Nat.card_congr (Equiv.Set.univ _), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.cast_one]

private lemma succ_partition_step_props_dist {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {n m r : ℕ}
    (φ : distLang.Formula (Fin (n + 1) ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    (q : Fin r → MvPolynomial (Fin 2) ℤ) (χ : Fin r → distLang.Formula (Fin (n + m)))
    (pY pZ : Fin r → MvPolynomial (Fin 2) ℤ)
    (hiff_M : ∀ (b : Fin (n + m) → (U : Filter ℕ).Product V) (i : Fin r),
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U); (χ i).Realize b) ↔
        nonstdCardDist H U (φ.relabel (succSplitVarEquiv n m)) b =
          evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (q i))
    (hpY : ∀ i : Fin r,
      nonstdCardDist H U ((χ i).relabel finSumFinEquiv.symm) a =
        evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (pY i))
    (hpZ_mul : ∀ i : Fin r, pZ i = q i * pY i)
    {i : Fin r}
    (hex : ∃ x : Fin (n + 1) → (U : Filter ℕ).Product V,
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U)
      ((φ ⊓ (((χ i).relabel finSumFinEquiv.symm).relabel
        (Sum.map Fin.castSucc id))).instParam a).Realize x)) :
    0 < leadingCoeffLex (q i) ∧ 0 < leadingCoeffLex (pY i) ∧ 0 < leadingCoeffLex (pZ i) ∧
      leadingPairDeg (pZ i) =
        ((leadingPairDeg (pY i)).1 + (leadingPairDeg (q i)).1,
         (leadingPairDeg (pY i)).2 + (leadingPairDeg (q i)).2) ∧
      pairDegToOrdinal (leadingPairDeg (pZ i)) =
        Ordinal.nadd (pairDegToOrdinal (leadingPairDeg (pY i)))
          (pairDegToOrdinal (leadingPairDeg (q i))) := by
  let M := (U : Filter ℕ).Product V
  let G := ultraproductGraph H U
  let _ : distLang.Structure M := distStructure G
  let φ₁ : distLang.Formula (Fin 1 ⊕ Fin (n + m)) := φ.relabel (succSplitVarEquiv n m)
  let θ : distLang.Formula (Fin n ⊕ Fin m) := (χ i).relabel finSumFinEquiv.symm
  obtain ⟨x, hx⟩ := hex
  have hcomp : Sum.elim x a ∘ Sum.map Fin.castSucc id = Sum.elim (x ∘ Fin.castSucc) a := by
    ext (j | s) <;> rfl
  rw [Formula.realize_instParam, Formula.realize_inf, Formula.realize_relabel, hcomp] at hx
  let y : Fin n → M := x ∘ Fin.castSucc
  let c : M := x (Fin.last n)
  let b : Fin (n + m) → M := Sum.elim y a ∘ finSumFinEquiv.symm
  have hχ_real : (χ i).Realize b := by
    simpa only [θ, Formula.realize_relabel] using hx.2
  have hq_b := (hiff_M b i).mp hχ_real
  have hc_real : φ₁.Realize (Sum.elim ![c] b) := by
    dsimp only [φ₁]
    rw [Formula.realize_relabel, sumElim_comp_succSplitVarEquiv]
    change φ.Realize (Sum.elim (Fin.snoc y (![c] 0)) a)
    rw [show (![c] : Fin 1 → M) 0 = c from rfl, snoc_init_last]
    exact hx.1
  obtain ⟨hq_ne, hq_pos⟩ := leadingCoeffLex_pos_of_nonempty_fiber_dist hF φ₁ b hq_b ⟨![c], hc_real⟩
  obtain ⟨hpY_ne, hpY_pos⟩ := leadingCoeffLex_pos_of_nonempty_fiber_dist hF θ a (hpY i) ⟨y, hx.2⟩
  obtain ⟨-, hmul_deg, hmul_lc⟩ := leadingPairDeg_mul hpY_ne hq_ne
  have hpZ_eq : pZ i = pY i * q i := (hpZ_mul i).trans (mul_comm _ _)
  have hpZ_pos : 0 < leadingCoeffLex (pZ i) := by
    rw [hpZ_eq, hmul_lc]
    exact mul_pos hpY_pos hq_pos
  have hpZ_deg : leadingPairDeg (pZ i) =
      ((leadingPairDeg (pY i)).1 + (leadingPairDeg (q i)).1,
       (leadingPairDeg (pY i)).2 + (leadingPairDeg (q i)).2) := by
    rw [hpZ_eq, hmul_deg]
  refine ⟨hq_pos, hpY_pos, hpZ_pos, hpZ_deg, ?_⟩
  rw [hpZ_deg]
  exact pairDegToOrdinal_add _ _ _ _

private lemma succ_partition_data_dist {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {n m : ℕ}
    (φ : distLang.Formula (Fin (n + 1) ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hne : ∃ x : Fin (n + 1) → (U : Filter ℕ).Product V,
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U); (φ.instParam a).Realize x)) :
    let M := (U : Filter ℕ).Product V
    let _ : distLang.Structure M := distStructure (ultraproductGraph H U)
    ∃ (r : ℕ) (q : Fin r → MvPolynomial (Fin 2) ℤ) (χ : Fin r → distLang.Formula (Fin (n + m)))
      (pY pZ : Fin r → MvPolynomial (Fin 2) ℤ) (I_ne : Finset (Fin r)),
      (∀ b : Fin (n + m) → M, ∃! i : Fin r, (χ i).Realize b) ∧
      (∀ (b : Fin (n + m) → M) (i : Fin r),
        (χ i).Realize b ↔
          nonstdCardDist H U (φ.relabel (succSplitVarEquiv n m)) b =
            evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (q i)) ∧
      (∀ i : Fin r,
        nonstdCardDist H U ((χ i).relabel finSumFinEquiv.symm) a =
          evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (pY i)) ∧
      (∀ i : Fin r,
        nonstdCardDist H U
          (φ ⊓ (((χ i).relabel finSumFinEquiv.symm).relabel (Sum.map Fin.castSucc id))) a =
          evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (pZ i)) ∧
      (∀ i : Fin r, i ∈ I_ne ↔
        ∃ x : Fin (n + 1) → M,
          ((φ ⊓ (((χ i).relabel finSumFinEquiv.symm).relabel
            (Sum.map Fin.castSucc id))).instParam a).Realize x) ∧
      I_ne.Nonempty ∧
      (∀ i ∈ I_ne,
        0 < leadingCoeffLex (q i) ∧ 0 < leadingCoeffLex (pY i) ∧ 0 < leadingCoeffLex (pZ i) ∧
        leadingPairDeg (pZ i) =
          ((leadingPairDeg (pY i)).1 + (leadingPairDeg (q i)).1,
           (leadingPairDeg (pY i)).2 + (leadingPairDeg (q i)).2) ∧
        pairDegToOrdinal (leadingPairDeg (pZ i)) =
          Ordinal.nadd (pairDegToOrdinal (leadingPairDeg (pY i)))
            (pairDegToOrdinal (leadingPairDeg (q i)))) ∧
      (∀ i ∈ I_ne, ∃ y : Fin n → M,
        (((χ i).relabel finSumFinEquiv.symm).instParam a).Realize y) ∧
      (∀ i ∈ I_ne, ∀ y : Fin n → M,
        (((χ i).relabel finSumFinEquiv.symm).instParam a).Realize y →
        ∃ c : M, ((φ.relabel (succSplitVarEquiv n m)).instParam
          (Sum.elim y a ∘ finSumFinEquiv.symm)).Realize ![c]) ∧
      0 < leadingCoeffLex p ∧
      ∃ i₀ ∈ I_ne,
        leadingPairDeg p = leadingPairDeg (pZ i₀) ∧
        pairDegToOrdinal (leadingPairDeg p) = pairDegToOrdinal (leadingPairDeg (pZ i₀)) ∧
        (∀ i ∈ I_ne, pairDegToOrdinal (leadingPairDeg (pZ i)) ≤
          pairDegToOrdinal (leadingPairDeg p)) := by
  classical
  let M := (U : Filter ℕ).Product V
  let G := ultraproductGraph H U
  let _ : distLang.Structure M := distStructure G
  let φ₁ : distLang.Formula (Fin 1 ⊕ Fin (n + m)) := φ.relabel (succSplitVarEquiv n m)
  obtain ⟨r, q, χ, _, hpart_χ⟩ := exists_partition_polynomials_oneVar_distLang φ₁
  obtain ⟨hpart_M, hiff_M⟩ := hpart_χ hF
  let θ : Fin r → distLang.Formula (Fin n ⊕ Fin m) := fun i ↦ (χ i).relabel finSumFinEquiv.symm
  let ζ : Fin r → distLang.Formula (Fin (n + 1) ⊕ Fin m) :=
    fun i ↦ φ ⊓ (θ i).relabel (Sum.map Fin.castSucc id)
  choose pY hpY using fun i : Fin r ↦ nonstdCardDist_eq_evalNonstdPoly hF (θ i) a
  choose pZ hpZ using fun i : Fin r ↦ nonstdCardDist_eq_evalNonstdPoly hF (ζ i) a
  obtain ⟨hpZ_mul, hp_sum⟩ := nonstdCardDist_succ_eq_sum_partition hF φ a q χ hpart_M hiff_M
    hp pY hpY pZ hpZ
  let I_ne : Finset (Fin r) := Finset.univ.filter fun i ↦
    ∃ x : Fin (n + 1) → M, ((ζ i).instParam a).Realize x
  have hI_mem : ∀ i : Fin r, i ∈ I_ne ↔ ∃ x : Fin (n + 1) → M, ((ζ i).instParam a).Realize x :=
    fun i ↦ by simp [I_ne]
  have hI_ne : I_ne.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    let b := Sum.elim (x ∘ Fin.castSucc) a ∘ finSumFinEquiv.symm
    obtain ⟨i₀, hi₀, -⟩ := hpart_M b
    refine ⟨i₀, (hI_mem i₀).mpr ⟨x, ?_⟩⟩
    rw [Formula.realize_instParam, Formula.realize_inf, Formula.realize_relabel,
      Formula.realize_relabel]
    have hcomp : Sum.elim x a ∘ Sum.map Fin.castSucc id ∘ finSumFinEquiv.symm = b := by
      ext t; simp only [Function.comp_apply, b]
      rcases finSumFinEquiv.symm t with j | s <;> rfl
    exact ⟨(Formula.realize_instParam φ a).mp hx, hcomp ▸ hi₀⟩
  have hrel_ζ : ∀ (i : Fin r) (x : Fin (n + 1) → M),
      ((ζ i).instParam a).Realize x ↔
      (φ.instParam a).Realize x ∧ ((θ i).instParam a).Realize (x ∘ Fin.castSucc) := fun i x ↦ by
    simp only [ζ, θ, Formula.realize_instParam, Formula.realize_inf, Formula.realize_relabel]
    refine and_congr Iff.rfl ?_
    have hcomp : Sum.elim x a ∘ Sum.map Fin.castSucc id = Sum.elim (x ∘ Fin.castSucc) a := by
      ext (j | s) <;> rfl
    rw [hcomp]
  have hI_props : ∀ i ∈ I_ne,
      0 < leadingCoeffLex (q i) ∧ 0 < leadingCoeffLex (pY i) ∧ 0 < leadingCoeffLex (pZ i) ∧
      leadingPairDeg (pZ i) =
        ((leadingPairDeg (pY i)).1 + (leadingPairDeg (q i)).1,
         (leadingPairDeg (pY i)).2 + (leadingPairDeg (q i)).2) ∧
      pairDegToOrdinal (leadingPairDeg (pZ i)) =
        Ordinal.nadd (pairDegToOrdinal (leadingPairDeg (pY i)))
          (pairDegToOrdinal (leadingPairDeg (q i))) := fun i hi ↦
    succ_partition_step_props_dist hF φ a q χ pY pZ hiff_M hpY hpZ_mul ((hI_mem i).mp hi)
  have hpZ_zero : ∀ i : Fin r, i ∉ I_ne → pZ i = 0 := fun i hi ↦ by
    apply evalNonstdPoly_eq_zero_of_empty_fiber_dist hF (ζ i) a (hpZ i)
    rintro ⟨x, hx⟩
    exact hi ((hI_mem i).mpr ⟨x, (Formula.realize_instParam (ζ i) a).mpr hx⟩)
  have hp_eq_sum : p = ∑ i ∈ I_ne, pZ i := by
    rw [hp_sum]
    exact (Finset.sum_subset (Finset.subset_univ I_ne) fun i _ hi ↦ hpZ_zero i hi).symm
  obtain ⟨hp_pos, hp_deg⟩ := leadingPairDeg_sum_of_leadingCoeffLex_pos I_ne hI_ne pZ
    fun i hi ↦ (hI_props i hi).2.2.1
  rw [← hp_eq_sum] at hp_pos hp_deg
  have hord_sup : pairDegToOrdinal (leadingPairDeg p) =
      I_ne.sup' hI_ne (fun i ↦ pairDegToOrdinal (leadingPairDeg (pZ i))) := by
    rw [show leadingPairDeg p = ofLex (toLex (leadingPairDeg p)) from rfl, hp_deg,
      ← pairDegToOrdinal_sup' I_ne hI_ne fun i ↦ leadingPairDeg (pZ i)]
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hI_ne fun i ↦ toLex (leadingPairDeg (pZ i))
  have hi₀_deg : leadingPairDeg p = leadingPairDeg (pZ i₀) :=
    toLex.injective (hp_deg.trans hi₀_eq)
  refine ⟨r, q, χ, pY, pZ, I_ne, hpart_M, hiff_M, hpY, hpZ, hI_mem, hI_ne, hI_props, ?_, ?_,
    hp_pos, i₀, hi₀, hi₀_deg, congrArg pairDegToOrdinal hi₀_deg, fun i hi ↦ ?_⟩
  · intro i hi
    obtain ⟨x, hx⟩ := (hI_mem i).mp hi
    exact ⟨x ∘ Fin.castSucc, ((hrel_ζ i x).mp hx).2⟩
  · intro i hi y hy
    let b : Fin (n + m) → M := Sum.elim y a ∘ finSumFinEquiv.symm
    have hχ_real : (χ i).Realize b := by
      simpa only [θ, Formula.realize_instParam, Formula.realize_relabel] using hy
    have hqb := (hiff_M b i).mp hχ_real
    have hq_pos := (hI_props i hi).1
    have hq_ne : q i ≠ 0 := fun h0 ↦ by rw [h0, leadingCoeffLex_zero] at hq_pos; exact hq_pos.false
    by_contra hnone
    have hq0 : q i = 0 := evalNonstdPoly_eq_zero_of_empty_fiber_dist hF φ₁ b hqb fun ⟨c, hc⟩ ↦
      hnone ⟨c 0, (Formula.realize_instParam φ₁ b).mpr <| by
        simpa only [show (![c 0] : Fin 1 → M) = c from funext fun z ↦ by
          rw [Subsingleton.elim z 0]; rfl] using hc⟩
    exact hq_ne hq0
  · rw [hord_sup]
    exact Finset.le_sup' (fun j ↦ pairDegToOrdinal (leadingPairDeg (pZ j))) hi

private lemma exactTupleRank_sandwich_step_ub {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {n m r : ℕ}
    (φ : distLang.Formula (Fin (n + 1) ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {p : MvPolynomial (Fin 2) ℤ} (q : Fin r → MvPolynomial (Fin 2) ℤ)
    (χ : Fin r → distLang.Formula (Fin (n + m))) (pY pZ : Fin r → MvPolynomial (Fin 2) ℤ)
    (I_ne : Finset (Fin r))
    (hpart_M : ∀ b : Fin (n + m) → (U : Filter ℕ).Product V, ∃! i : Fin r,
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U); (χ i).Realize b))
    (hiff_M : ∀ (b : Fin (n + m) → (U : Filter ℕ).Product V) (i : Fin r),
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U); (χ i).Realize b) ↔
        nonstdCardDist H U (φ.relabel (succSplitVarEquiv n m)) b =
          evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (q i))
    (hI_mem : ∀ i : Fin r, i ∈ I_ne ↔
      ∃ x : Fin (n + 1) → (U : Filter ℕ).Product V,
        (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
          distStructure (ultraproductGraph H U)
        ((φ ⊓ (((χ i).relabel finSumFinEquiv.symm).relabel
          (Sum.map Fin.castSucc id))).instParam a).Realize x))
    (hI_props : ∀ i ∈ I_ne,
      pairDegToOrdinal (leadingPairDeg (pZ i)) =
        Ordinal.nadd (pairDegToOrdinal (leadingPairDeg (pY i)))
          (pairDegToOrdinal (leadingPairDeg (q i))))
    (hZ_le : ∀ i ∈ I_ne, pairDegToOrdinal (leadingPairDeg (pZ i)) ≤
      pairDegToOrdinal (leadingPairDeg p))
    (ih : ∀ (i : Fin r),
      (∃ y : Fin n → (U : Filter ℕ).Product V,
        (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
          distStructure (ultraproductGraph H U)
        (((χ i).relabel finSumFinEquiv.symm).instParam a).Realize y)) →
      ∀ y : Fin n → (U : Filter ℕ).Product V,
        (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
          distStructure (ultraproductGraph H U)
        (((χ i).relabel finSumFinEquiv.symm).instParam a).Realize y) →
        exactTupleRank (ultraproductGraph H U) (Set.range a) y ≤
          pairDegToOrdinal (leadingPairDeg (pY i)))
    (x : Fin (n + 1) → (U : Filter ℕ).Product V)
    (hx : (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
      distStructure (ultraproductGraph H U); (φ.instParam a).Realize x)) :
    exactTupleRank (ultraproductGraph H U) (Set.range a) x ≤
      pairDegToOrdinal (leadingPairDeg p) := by
  let M := (U : Filter ℕ).Product V
  let G := ultraproductGraph H U
  let _ : distLang.Structure M := distStructure G
  have hG : G.IsAcyclic := hF.isAcyclic
  let y : Fin n → M := x ∘ Fin.castSucc
  let c : M := x (Fin.last n)
  let b : Fin (n + m) → M := Sum.elim y a ∘ finSumFinEquiv.symm
  obtain ⟨i, hi_χ, -⟩ := hpart_M b
  have hcomp_ζ : Sum.elim x a ∘ Sum.map Fin.castSucc id ∘ finSumFinEquiv.symm = b := by
    ext t; simp only [Function.comp_apply, b]
    rcases finSumFinEquiv.symm t with j | s <;> rfl
  have hx_ζ : ((φ ⊓ (((χ i).relabel finSumFinEquiv.symm).relabel
      (Sum.map Fin.castSucc id))).instParam a).Realize x := by
    rw [Formula.realize_instParam, Formula.realize_inf, Formula.realize_relabel,
      Formula.realize_relabel]
    exact ⟨(Formula.realize_instParam φ a).mp hx, hcomp_ζ ▸ hi_χ⟩
  have hi_I : i ∈ I_ne := (hI_mem i).mpr ⟨x, hx_ζ⟩
  have hcomp_θ : Sum.elim y a ∘ finSumFinEquiv.symm = b := rfl
  have hy_θ : (((χ i).relabel finSumFinEquiv.symm).instParam a).Realize y := by
    rw [Formula.realize_instParam, Formula.realize_relabel]
    exact hcomp_θ ▸ hi_χ
  have hY_ub := ih i ⟨y, hy_θ⟩ y hy_θ
  have hc_real : ((φ.relabel (succSplitVarEquiv n m)).instParam b).Realize ![c] := by
    rw [Formula.realize_instParam, Formula.realize_relabel, sumElim_comp_succSplitVarEquiv]
    change φ.Realize (Sum.elim (Fin.snoc y (![c] 0)) a)
    rw [show (![c] : Fin 1 → M) 0 = c from rfl, snoc_init_last]
    exact (Formula.realize_instParam φ a).mp hx
  have hc_ub := ordinalDist_le_of_realize_oneVar_dist hF (φ.relabel (succSplitVarEquiv n m)) b
    ((hiff_M b i).mp hi_χ) hc_real
  dsimp only [b] at hc_ub
  rw [range_sumElim_finSumFinEquiv_symm y a] at hc_ub
  calc exactTupleRank G (Set.range a) x
      = exactTupleRank G (Set.range a) (Fin.snoc y c) := by rw [snoc_init_last]
    _ ≤ Ordinal.nadd (exactTupleRank G (Set.range a) y)
          (ordinalDist G c (Set.range a ∪ Set.range y)) :=
        exactTupleRank_snoc_le hG (Set.finite_range a) y c
    _ ≤ Ordinal.nadd (pairDegToOrdinal (leadingPairDeg (pY i)))
          (pairDegToOrdinal (leadingPairDeg (q i))) :=
        Ordinal.nadd_le_nadd hY_ub hc_ub
    _ = pairDegToOrdinal (leadingPairDeg (pZ i)) := (hI_props i hi_I).symm
    _ ≤ pairDegToOrdinal (leadingPairDeg p) := hZ_le i hi_I

private lemma exists_generic_oneVar_snoc_realize {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {n m r : ℕ}
    (φ : distLang.Formula (Fin (n + 1) ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    (q : Fin r → MvPolynomial (Fin 2) ℤ) (χ : Fin r → distLang.Formula (Fin (n + m))) (i₀ : Fin r)
    (hiff_M : ∀ (b : Fin (n + m) → (U : Filter ℕ).Product V) (i : Fin r),
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U); (χ i).Realize b) ↔
        nonstdCardDist H U (φ.relabel (succSplitVarEquiv n m)) b =
          evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (q i))
    (y : Fin n → (U : Filter ℕ).Product V)
    (hy_real : (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
      distStructure (ultraproductGraph H U);
      (((χ i₀).relabel finSumFinEquiv.symm).instParam a).Realize y))
    (c_ex : (U : Filter ℕ).Product V)
    (hc_ex : (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
      distStructure (ultraproductGraph H U);
      ((φ.relabel (succSplitVarEquiv n m)).instParam
        (Sum.elim y a ∘ finSumFinEquiv.symm)).Realize ![c_ex])) :
    ∃ c : (U : Filter ℕ).Product V,
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U);
        (φ.instParam a).Realize (Fin.snoc y c)) ∧
      ordinalDist (ultraproductGraph H U) c (Set.range a ∪ Set.range y) =
        pairDegToOrdinal (leadingPairDeg (q i₀)) := by
  let M := (U : Filter ℕ).Product V
  let G := ultraproductGraph H U
  let _ : distLang.Structure M := distStructure G
  let b : Fin (n + m) → M := Sum.elim y a ∘ finSumFinEquiv.symm
  have hχ_b : (χ i₀).Realize b := by
    simpa only [Formula.realize_instParam, Formula.realize_relabel] using hy_real
  obtain ⟨c, hc_real, hc_dist⟩ := exists_generic_oneVar_ordinalDist_eq hF
    (φ.relabel (succSplitVarEquiv n m)) b ((hiff_M b i₀).mp hχ_b) ⟨![c_ex], hc_ex⟩
  dsimp only [b] at hc_dist
  rw [range_sumElim_finSumFinEquiv_symm y a] at hc_dist
  have hx_real : (φ.instParam a).Realize (Fin.snoc y c) := by
    rw [Formula.realize_instParam]
    rw [Formula.realize_instParam, Formula.realize_relabel,
      sumElim_comp_succSplitVarEquiv] at hc_real
    change φ.Realize (Sum.elim (Fin.snoc y (![c] 0)) a) at hc_real
    rwa [show (![c] : Fin 1 → M) 0 = c from rfl] at hc_real
  exact ⟨c, hx_real, hc_dist⟩

private lemma exactTupleRank_sandwich_step_lb {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {n m r : ℕ}
    (φ : distLang.Formula (Fin (n + 1) ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {p : MvPolynomial (Fin 2) ℤ} (q : Fin r → MvPolynomial (Fin 2) ℤ)
    (χ : Fin r → distLang.Formula (Fin (n + m))) (pY pZ : Fin r → MvPolynomial (Fin 2) ℤ)
    (i₀ : Fin r)
    (hiff_M : ∀ (b : Fin (n + m) → (U : Filter ℕ).Product V) (i : Fin r),
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U); (χ i).Realize b) ↔
        nonstdCardDist H U (φ.relabel (succSplitVarEquiv n m)) b =
          evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (q i))
    (hdeg_sum : (leadingPairDeg (pZ i₀)) =
      ((leadingPairDeg (pY i₀)).1 + (leadingPairDeg (q i₀)).1,
       (leadingPairDeg (pY i₀)).2 + (leadingPairDeg (q i₀)).2))
    (hi₀_deg : leadingPairDeg p = leadingPairDeg (pZ i₀))
    (y : Fin n → (U : Filter ℕ).Product V)
    (hy_real : (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
      distStructure (ultraproductGraph H U);
      (((χ i₀).relabel finSumFinEquiv.symm).instParam a).Realize y))
    (hy_rank : ω * ((leadingPairDeg (pY i₀)).1 : Ordinal.{0}) ≤
      exactTupleRank (ultraproductGraph H U) (Set.range a) y)
    (c_ex : (U : Filter ℕ).Product V)
    (hc_ex : (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
      distStructure (ultraproductGraph H U);
      ((φ.relabel (succSplitVarEquiv n m)).instParam
        (Sum.elim y a ∘ finSumFinEquiv.symm)).Realize ![c_ex])) :
    ∃ x : Fin (n + 1) → (U : Filter ℕ).Product V,
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U); (φ.instParam a).Realize x) ∧
      ω * ((leadingPairDeg p).1 : Ordinal.{0}) ≤
        exactTupleRank (ultraproductGraph H U) (Set.range a) x := by
  let M := (U : Filter ℕ).Product V
  let G := ultraproductGraph H U
  let _ : distLang.Structure M := distStructure G
  obtain ⟨c, hx_real, hc_dist⟩ :=
    exists_generic_oneVar_snoc_realize hF φ a q χ i₀ hiff_M y hy_real c_ex hc_ex
  let x : Fin (n + 1) → M := Fin.snoc y c
  have hm_y : (leadingPairDeg (pY i₀)).1 ≤ nonConnComponentCount G (Set.range a) y :=
    le_nonConnComponentCount_of_le_exactTupleRank hy_rank
  have hm_x : (leadingPairDeg p).1 ≤ nonConnComponentCount G (Set.range a) x := by
    rw [hi₀_deg, hdeg_sum]
    by_cases hq0 : (leadingPairDeg (q i₀)).1 = 0
    · rw [hq0, add_zero]
      exact hm_y.trans (nonConnComponentCount_snoc_ge G (Set.range a) y c)
    · have hle_ω : pairDegToOrdinal (leadingPairDeg (q i₀)) ≤ ω := by
        rw [← hc_dist]
        by_cases htop : G.edistToSet c (convClosure G (Set.range a ∪ Set.range y)) = ⊤
        · rw [ordinalDist_of_top htop]
        · obtain ⟨d_c, hd_c⟩ := ENat.ne_top_iff_exists.mp htop
          rw [ordinalDist_of_coe hd_c.symm]
          exact (Ordinal.natCast_lt_omega0 d_c).le
      have hq1 : (leadingPairDeg (q i₀)).1 = 1 := by
        have hlt2 : (leadingPairDeg (q i₀)).1 < 2 := by
          by_contra hge2
          have hge_ω2 : ω * (2 : Ordinal.{0}) ≤ pairDegToOrdinal (leadingPairDeg (q i₀)) := by
            rw [pairDegToOrdinal_eq_add]
            exact (mul_le_mul_right (by exact_mod_cast (not_lt.mp hge2 : 2 ≤ _)) ω).trans
              le_self_add
          have hlt_ω : ω < ω * (2 : Ordinal.{0}) := by simp
          exact absurd (hlt_ω.trans_le (hge_ω2.trans hle_ω)) (lt_irrefl _)
        omega
      have hdist_ω : ordinalDist G c (Set.range a ∪ Set.range y) = ω := by
        have hle' : ω + ((leadingPairDeg (q i₀)).2 : Ordinal.{0}) ≤ ω := by
          simpa [pairDegToOrdinal_eq_add, hq1] using hle_ω
        rw [hc_dist, pairDegToOrdinal_eq_add, hq1, Nat.cast_one, mul_one]
        exact le_antisymm hle' le_self_add
      have hc_not_b : c ∉ connClosure G (Set.range a ∪ Set.range y) := by
        rw [← edistToSet_convClosure_eq_top_iff_dim]
        by_contra hne_top
        obtain ⟨d_c, hd_c⟩ := ENat.ne_top_iff_exists.mp hne_top
        rw [ordinalDist_of_coe hd_c.symm] at hdist_ω
        exact (Ordinal.natCast_lt_omega0 d_c).ne hdist_ω
      have hc_not_a : c ∉ connClosure G (Set.range a) := fun hmem ↦
        hc_not_b (connClosure_mono_dim Set.subset_union_left hmem)
      have hced : ∀ j : Fin n, G.edist c (y j) = ⊤ := fun j ↦
        eq_top_iff.mpr (not_lt.mp fun hlt ↦ hc_not_b
          (mem_connClosure_iff.mpr ⟨y j, Or.inr ⟨j, rfl⟩, hlt⟩))
      have hex_top := (exactTupleRank_snoc_of_edist_eq_top_dim y hc_not_a hced).1
      have hmul : Ordinal.nadd (ω * (nonConnComponentCount G (Set.range a) y : Ordinal.{0})) ω =
          ω * ((nonConnComponentCount G (Set.range a) y + 1 : ℕ) : Ordinal.{0}) := by
        simpa [Ordinal.opow_one] using
          Ordinal.nadd_omega0_opow_mul_natCast (1 : Ordinal.{0})
            (nonConnComponentCount G (Set.range a) y) 1
      have hrank_x : exactTupleRank G (Set.range a) x =
          ω * ((nonConnComponentCount G (Set.range a) y + 1 : ℕ) : Ordinal.{0}) +
            (connSteinerRank G (Set.range a) y : Ordinal.{0}) := by
        rw [show x = Fin.snoc y c from rfl, hex_top, exactTupleRank_def,
          ← Ordinal.nadd_natCast, Ordinal.nadd_right_comm, Ordinal.nadd_natCast, hmul]
      have hle_x : nonConnComponentCount G (Set.range a) y + 1 ≤
          nonConnComponentCount G (Set.range a) x := by
        apply le_nonConnComponentCount_of_le_exactTupleRank
        rw [hrank_x]
        exact le_self_add
      have hge_x : nonConnComponentCount G (Set.range a) x ≤
          nonConnComponentCount G (Set.range a) y + 1 := by
        by_contra hgt
        have hlt' : nonConnComponentCount G (Set.range a) y + 1 <
            nonConnComponentCount G (Set.range a) x := lt_of_not_ge hgt
        have hord_lt : exactTupleRank G (Set.range a) x <
            ω * (nonConnComponentCount G (Set.range a) x : Ordinal.{0}) := by
          rw [hrank_x]
          exact mul_omega_add_nat_lt_dim hlt'
        have hle_exact : ω * (nonConnComponentCount G (Set.range a) x : Ordinal.{0}) ≤
            exactTupleRank G (Set.range a) x := by
          rw [exactTupleRank_def]; exact le_self_add
        exact absurd hord_lt (not_lt_of_ge hle_exact)
      rw [hq1, le_antisymm hge_x hle_x]
      exact Nat.add_le_add_right hm_y 1
  refine ⟨x, hx_real, ?_⟩
  rw [exactTupleRank_def]
  exact (mul_le_mul_right (Nat.cast_le.mpr hm_x) ω).trans le_self_add

private lemma exactTupleRank_zero_base_sec6 {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {m : ℕ}
    (φ : distLang.Formula (Fin 0 ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hne : ∃ x : Fin 0 → (U : Filter ℕ).Product V,
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U); (φ.instParam a).Realize x)) :
    0 < leadingCoeffLex p ∧ leadingPairDeg p = (0, 0) ∧
      pairDegToOrdinal (leadingPairDeg p) = 0 := by
  have hp1 : p = 1 := k_zero_poly_eq_one_dist hF φ a hp hne
  subst hp1
  have h1 := leadingPairDeg_C (c := 1) one_ne_zero
  rw [show (MvPolynomial.C (1 : ℤ) : MvPolynomial (Fin 2) ℤ) = 1 from map_one _] at h1
  refine ⟨h1.2.symm ▸ by decide, h1.1, ?_⟩
  rw [h1.1, pairDegToOrdinal_eq_add, Nat.cast_zero, mul_zero, zero_add]

/-- **Inductive tuple-rank sandwich (`distLang`)**: in any forest ultraproduct
`IsForestUltraproduct H d U`, every nonempty `k`-variable `distLang`-formula `φ(x̄; a)` with
counting polynomial `p` satisfies `0 < leadingCoeffLex p`, upper-bounds `exactTupleRank` of every
realization by `pairDegToOrdinal (leadingPairDeg p)`, and admits a realization with
`ω * (leadingPairDeg p).1 ≤ exactTupleRank`. -/
theorem exactTupleRank_sandwich_dist {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) :
    ∀ (k m : ℕ) (φ : distLang.Formula (Fin k ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
      (p : MvPolynomial (Fin 2) ℤ),
      nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p →
      (∃ x : Fin k → (U : Filter ℕ).Product V,
        (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
          distStructure (ultraproductGraph H U); (φ.instParam a).Realize x)) →
      0 < leadingCoeffLex p ∧
        (∀ x : Fin k → (U : Filter ℕ).Product V,
          (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
            distStructure (ultraproductGraph H U); (φ.instParam a).Realize x) →
          exactTupleRank (ultraproductGraph H U) (Set.range a) x ≤
            pairDegToOrdinal (leadingPairDeg p)) ∧
        (∃ x : Fin k → (U : Filter ℕ).Product V,
          (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
            distStructure (ultraproductGraph H U); (φ.instParam a).Realize x) ∧
          ω * ((leadingPairDeg p).1 : Ordinal.{0}) ≤
            exactTupleRank (ultraproductGraph H U) (Set.range a) x)
  | 0, m, φ, a, p, hp, hne => by
    obtain ⟨hlc, hdeg, hord⟩ := exactTupleRank_zero_base_sec6 hF φ a hp hne
    obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨hlc, fun x _ ↦ by rw [exactTupleRank_zero, hord],
      ⟨x₀, hx₀, by rw [hdeg, Nat.cast_zero, mul_zero, exactTupleRank_zero]⟩⟩
  | n + 1, m, φ, a, p, hp, hne => by
    obtain ⟨r, q, χ, pY, pZ, I_ne, hpart_M, hiff_M, hpY, -, hI_mem, -, hI_props, hI_neY, hI_ext,
      hp_pos, i₀, hi₀, hi₀_deg, -, hZ_le⟩ := succ_partition_data_dist hF φ a hp hne
    refine ⟨hp_pos, exactTupleRank_sandwich_step_ub hF φ a q χ pY pZ I_ne hpart_M hiff_M
        hI_mem (fun i hi ↦ (hI_props i hi).2.2.2.2) hZ_le
        (fun i hiY ↦ (exactTupleRank_sandwich_dist hF n m
          ((χ i).relabel finSumFinEquiv.symm) a (pY i) (hpY i) hiY).2.1), ?_⟩
    obtain ⟨y_ex, hy_ex⟩ := hI_neY i₀ hi₀
    obtain ⟨-, -, y, hy_real, hy_rank⟩ :=
      exactTupleRank_sandwich_dist hF n m ((χ i₀).relabel finSumFinEquiv.symm) a (pY i₀)
        (hpY i₀) ⟨y_ex, hy_ex⟩
    obtain ⟨c_ex, hc_ex⟩ := hI_ext i₀ hi₀ y hy_real
    exact exactTupleRank_sandwich_step_lb hF φ a q χ pY pZ i₀ hiff_M
      (hI_props i₀ hi₀).2.2.2.1 hi₀_deg y hy_real hy_rank c_ex hc_ex

/-- **Finite-rank lower realization bound (`distLang`)**: whenever `(leadingPairDeg p).1 = 0`,
a nonempty `k`-variable `distLang`-definable set admits a realization whose `exactTupleRank`
is at least `pairDegToOrdinal (leadingPairDeg p)`. -/
theorem exists_exactTupleRank_ge_pairDeg_of_fst_eq_zero {V : ℕ → Type uV}
    [∀ k, Fintype (V k)] {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj]
    {d : ℕ → ℕ} {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) :
    ∀ (k m : ℕ) (φ : distLang.Formula (Fin k ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
      (p : MvPolynomial (Fin 2) ℤ),
      nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p →
      (∃ x : Fin k → (U : Filter ℕ).Product V,
        (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
          distStructure (ultraproductGraph H U); (φ.instParam a).Realize x)) →
      (leadingPairDeg p).1 = 0 →
      ∃ x : Fin k → (U : Filter ℕ).Product V,
        (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
          distStructure (ultraproductGraph H U); (φ.instParam a).Realize x) ∧
        pairDegToOrdinal (leadingPairDeg p) ≤
          exactTupleRank (ultraproductGraph H U) (Set.range a) x
  | 0, m, φ, a, p, hp, hne, _ => by
    obtain ⟨-, -, hord⟩ := exactTupleRank_zero_base_sec6 hF φ a hp hne
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨x₀, hx₀, by rw [hord, exactTupleRank_zero]⟩
  | n + 1, m, φ, a, p, hp, hne, hm0 => by
    let M := (U : Filter ℕ).Product V
    let G := ultraproductGraph H U
    let _ : distLang.Structure M := distStructure G
    have hG : G.IsAcyclic := hF.isAcyclic
    obtain ⟨r, q, χ, pY, pZ, I_ne, -, hiff_M, hpY, -, -, -, hI_props, hI_neY, hI_ext, -,
      i₀, hi₀, hi₀_deg, hi₀_ord, -⟩ := succ_partition_data_dist hF φ a hp hne
    have hm_sum : (leadingPairDeg (pY i₀)).1 + (leadingPairDeg (q i₀)).1 = 0 := by
      rw [← hm0, hi₀_deg, (hI_props i₀ hi₀).2.2.2.1]
    have hmY0 : (leadingPairDeg (pY i₀)).1 = 0 := by omega
    have hmq0 : (leadingPairDeg (q i₀)).1 = 0 := by omega
    obtain ⟨y_ex, hy_ex⟩ := hI_neY i₀ hi₀
    obtain ⟨y, hy_real, hy_ge⟩ := exists_exactTupleRank_ge_pairDeg_of_fst_eq_zero hF n m
      ((χ i₀).relabel finSumFinEquiv.symm) a (pY i₀) (hpY i₀) ⟨y_ex, hy_ex⟩ hmY0
    have hy_ub : exactTupleRank G (Set.range a) y ≤ pairDegToOrdinal (leadingPairDeg (pY i₀)) :=
      (exactTupleRank_sandwich_dist hF n m ((χ i₀).relabel finSumFinEquiv.symm) a (pY i₀)
        (hpY i₀) ⟨y_ex, hy_ex⟩).2.1 y hy_real
    have hy_lt_ω : exactTupleRank G (Set.range a) y < ω :=
      hy_ub.trans_lt (by
        rw [pairDegToOrdinal_eq_add, hmY0, Nat.cast_zero, mul_zero, zero_add]
        exact Ordinal.natCast_lt_omega0 _)
    have hy_conn : ∀ j : Fin n, y j ∈ connClosure G (Set.range a) :=
      mem_connClosure_of_exactTupleRank_lt_omega hy_lt_ω
    obtain ⟨c_ex, hc_ex⟩ := hI_ext i₀ hi₀ y hy_real
    obtain ⟨c, hx_real, hc_dist⟩ :=
      exists_generic_oneVar_snoc_realize hF φ a q χ i₀ hiff_M y hy_real c_ex hc_ex
    have hc_dist_lt : ordinalDist G c (Set.range a ∪ Set.range y) < ω := by
      rw [hc_dist, pairDegToOrdinal_eq_add, hmq0, Nat.cast_zero, mul_zero, zero_add]
      exact Ordinal.natCast_lt_omega0 _
    have hc_conn_b : c ∈ connClosure G (Set.range a ∪ Set.range y) := by
      rw [← edistToSet_convClosure_lt_top_iff_dim]
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [ordinalDist_of_top htop] at hc_dist_lt
      exact (lt_irrefl ω) hc_dist_lt
    have hc_conn_a : c ∈ connClosure G (Set.range a) := by
      obtain ⟨z, hzA | ⟨j, rfl⟩, hcz⟩ := mem_connClosure_iff.mp hc_conn_b
      · exact mem_connClosure_iff.mpr ⟨z, hzA, hcz⟩
      · exact connClosure_of_edist_lt_top_dim hcz (hy_conn j)
    let x : Fin (n + 1) → M := Fin.snoc y c
    refine ⟨x, hx_real, ?_⟩
    rw [hi₀_ord, (hI_props i₀ hi₀).2.2.2.2,
      exactTupleRank_snoc_of_mem_connClosure_dim hG (Set.finite_range a) y hc_conn_a, hc_dist]
    exact Ordinal.nadd_le_nadd hy_ge le_rfl

/-- **Disconnected non-base components lower realization bound (`distLang`)**: whenever
distinct coordinates of every realization outside `connClosure G (Set.range a)` lie in pairwise
disconnected components, a realization attains
`pairDegToOrdinal (leadingPairDeg p) ≤ exactTupleRank G (Set.range a) x`. -/
theorem exists_exactTupleRank_ge_pairDeg_of_distinct_nonConnComponents {V : ℕ → Type uV}
    [∀ k, Fintype (V k)] {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj]
    {d : ℕ → ℕ} {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) :
    ∀ (k m : ℕ) (φ : distLang.Formula (Fin k ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
      (p : MvPolynomial (Fin 2) ℤ),
      nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p →
      (∃ x : Fin k → (U : Filter ℕ).Product V,
        (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
          distStructure (ultraproductGraph H U); (φ.instParam a).Realize x)) →
      (∀ x : Fin k → (U : Filter ℕ).Product V,
        (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
          distStructure (ultraproductGraph H U); (φ.instParam a).Realize x) →
        ∀ i j : Fin k, i ≠ j →
          x i ∉ connClosure (ultraproductGraph H U) (Set.range a) →
          x j ∉ connClosure (ultraproductGraph H U) (Set.range a) →
          (ultraproductGraph H U).edist (x i) (x j) = ⊤) →
      ∃ x : Fin k → (U : Filter ℕ).Product V,
        (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
          distStructure (ultraproductGraph H U); (φ.instParam a).Realize x) ∧
        pairDegToOrdinal (leadingPairDeg p) ≤
          exactTupleRank (ultraproductGraph H U) (Set.range a) x
  | 0, m, φ, a, p, hp, hne, _ => by
    obtain ⟨-, -, hord⟩ := exactTupleRank_zero_base_sec6 hF φ a hp hne
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨x₀, hx₀, by rw [hord, exactTupleRank_zero]⟩
  | n + 1, m, φ, a, p, hp, hne, hdist => by
    let M := (U : Filter ℕ).Product V
    let G := ultraproductGraph H U
    let _ : distLang.Structure M := distStructure G
    have hG : G.IsAcyclic := hF.isAcyclic
    obtain ⟨r, q, χ, pY, pZ, I_ne, -, hiff_M, hpY, -, -, -, hI_props, hI_neY, hI_ext, -,
      i₀, hi₀, -, hi₀_ord, -⟩ := succ_partition_data_dist hF φ a hp hne
    have hdist_y : ∀ y : Fin n → M,
        (((χ i₀).relabel finSumFinEquiv.symm).instParam a).Realize y →
        ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ →
          y j₁ ∉ connClosure G (Set.range a) → y j₂ ∉ connClosure G (Set.range a) →
          G.edist (y j₁) (y j₂) = ⊤ := fun y hy_real j₁ j₂ hij h₁ h₂ ↦ by
      obtain ⟨c_y, hc_y⟩ := hI_ext i₀ hi₀ y hy_real
      have hx_y : (φ.instParam a).Realize (Fin.snoc y c_y) := by
        rw [Formula.realize_instParam]
        rw [Formula.realize_instParam, Formula.realize_relabel,
          sumElim_comp_succSplitVarEquiv] at hc_y
        change φ.Realize (Sum.elim (Fin.snoc y (![c_y] 0)) a) at hc_y
        rwa [show (![c_y] : Fin 1 → M) 0 = c_y from rfl] at hc_y
      simpa [G] using hdist (Fin.snoc y c_y) hx_y j₁.castSucc j₂.castSucc
        (fun h ↦ hij (Fin.castSucc_injective _ h))
        (by simpa [G] using h₁) (by simpa [G] using h₂)
    obtain ⟨y_ex, hy_ex⟩ := hI_neY i₀ hi₀
    obtain ⟨y, hy_real, hy_ge⟩ := exists_exactTupleRank_ge_pairDeg_of_distinct_nonConnComponents
      hF n m ((χ i₀).relabel finSumFinEquiv.symm) a (pY i₀) (hpY i₀) ⟨y_ex, hy_ex⟩ hdist_y
    obtain ⟨c_ex, hc_ex⟩ := hI_ext i₀ hi₀ y hy_real
    obtain ⟨c, hx_real, hc_dist⟩ :=
      exists_generic_oneVar_snoc_realize hF φ a q χ i₀ hiff_M y hy_real c_ex hc_ex
    let x : Fin (n + 1) → M := Fin.snoc y c
    have hstep : exactTupleRank G (Set.range a) x =
        Ordinal.nadd (exactTupleRank G (Set.range a) y)
          (ordinalDist G c (Set.range a ∪ Set.range y)) := by
      by_cases hc : c ∈ connClosure G (Set.range a)
      · exact exactTupleRank_snoc_of_mem_connClosure_dim hG (Set.finite_range a) y hc
      · have hed : ∀ j : Fin n, G.edist c (y j) = ⊤ := fun j ↦ by
          by_cases hyj : y j ∈ connClosure G (Set.range a)
          · exact edist_eq_top_of_not_connClosure_dim hc hyj
          · simpa [G, x] using hdist x hx_real (Fin.last n) j.castSucc
              (Fin.castSucc_lt_last j).ne.symm (by simpa [x] using hc) (by simpa [x] using hyj)
        obtain ⟨h1, h2⟩ := exactTupleRank_snoc_of_edist_eq_top_dim y hc hed
        rw [h1, h2]
    refine ⟨x, hx_real, ?_⟩
    rw [hi₀_ord, (hI_props i₀ hi₀).2.2.2.2, hstep, hc_dist]
    exact Ordinal.nadd_le_nadd hy_ge le_rfl

end Papers.arxiv_2309_00991
