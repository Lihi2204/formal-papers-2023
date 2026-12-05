module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronnie Pavlov, "Minimal zero entropy
   subshifts can be unrestricted along any sparse set", arXiv:2308.08013,
   https://arxiv.org/abs/2308.08013, DOI: https://doi.org/10.1017/etds.2024.42. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LatticeDensity.IntervalBanachDensity
public import PaperLib.Dynamics.TopologicalEntropy.SarnakDisjointness

/-!
# Hahn–Katznelson Block-Concatenation Subshifts Unrestricted Along Sparse Sets

This module formalizes Ronnie Pavlov's Hahn–Katznelson block-concatenation construction
(`psarnakv4.tex`) showing that for any finite nonempty discrete
alphabet `A` and any sparse subset of `ℤ` (or `ℕ`) of upper Banach density `0`, there exists a
minimal zero-topological-entropy two-sided subshift `X : SymbolicDynamics.FullShift.Subshift A ℤ`
whose configurations realize every prescribed assignment along `S`.

Internally, `S : Set ℤ` is augmented to `insert 0 S`, preserving zero upper Banach density while
guaranteeing that `0` belongs to every centered origin block `[-r_k, r_k]` across the inductive
scale hierarchy `m_k = 2 r_k + 1`. Consequently, the construction applies uniformly to all sets of
zero upper Banach density, including empty and finite sets.

## Main declarations

- `Papers.arxiv_2308_08013.pavlovSubshift`: bundled two-sided subshift over `ℤ` constructed by
  intersecting multi-scale Hahn–Katznelson block-concatenation subshifts with the language subshift
  of factors of distinguished words.
- `Papers.arxiv_2308_08013.exists_mem_pavlovSubshift_eq_on`,
  `Papers.arxiv_2308_08013.nonempty_pavlovSubshift`: realization of arbitrary prescribed
  configurations along `S` inside `pavlovSubshift hS`.
- `Papers.arxiv_2308_08013.isMinimalSubset_pavlovSubshift`,
  `Papers.arxiv_2308_08013.isMinimal_subshiftShiftHomeomorph_pavlovSubshift`: forward-shift and
  two-sided minimality of `pavlovSubshift hS`.
- `Papers.arxiv_2308_08013.coverEntropy_pavlovSubshift`,
  `Papers.arxiv_2308_08013.coverEntropy_subshiftShiftHomeomorph_pavlovSubshift`,
  `Papers.arxiv_2308_08013.tendsto_log_biComplexity_div_pavlovSubshift`: vanishing Bowen–Dinaburg
  topological entropy and subexponential factor-complexity asymptotics of `pavlovSubshift hS`.
- `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_subshift_unrestricted_int`,
  `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_subshift_unrestricted_on`,
  `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_subshift_unrestricted_seq`: existence of
  minimal zero-entropy two-sided subshifts achieving arbitrary restrictions along
  zero-Banach-density subsets of `ℤ`, subsets of `ℕ`, and injective sequences in `ℕ`.

## Source correspondence

From `psarnakv4.tex`:
- Section 3 (lines 150–215): Hahn–Katznelson multi-scale block-concatenation
  hierarchy, `Papers.arxiv_2308_08013.pavlovSubshift`,
  `Papers.arxiv_2308_08013.exists_mem_pavlovSubshift_eq_on`,
  `Papers.arxiv_2308_08013.nonempty_pavlovSubshift`,
  `Papers.arxiv_2308_08013.isMinimalSubset_pavlovSubshift`,
  `Papers.arxiv_2308_08013.isMinimal_subshiftShiftHomeomorph_pavlovSubshift`,
  `Papers.arxiv_2308_08013.coverEntropy_pavlovSubshift`,
  `Papers.arxiv_2308_08013.coverEntropy_subshiftShiftHomeomorph_pavlovSubshift`, and
  `Papers.arxiv_2308_08013.tendsto_log_biComplexity_div_pavlovSubshift`.
- Section 1, Theorem 5 (lines 109–112):
  `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_subshift_unrestricted_int`,
  `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_subshift_unrestricted_on`, and
  `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_subshift_unrestricted_seq`.
-/

public section

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

namespace Papers.arxiv_2308_08013

/-! ### 1. Origin-Augmented Sparse Sets of Zero Upper Banach Density -/

private def augSet (S : Set ℤ) : Set ℤ := insert (0 : ℤ) S

private lemma intIntervalCount_insert_le (S : Set ℤ) (x a : ℤ) (n : ℕ) :
    Dynamics.intIntervalCount (insert x S) a n ≤ Dynamics.intIntervalCount S a n + 1 := by
  have hsub : insert x S ∩ Set.Ico a (a + (n : ℤ)) ⊆ (S ∩ Set.Ico a (a + (n : ℤ))) ∪ {x} := by
    rintro z ⟨hz_ins, hz_ico⟩
    rcases Set.mem_insert_iff.mp hz_ins with rfl | hzS
    · exact Or.inr rfl
    · exact Or.inl ⟨hzS, hz_ico⟩
  have hfin : ((S ∩ Set.Ico a (a + (n : ℤ))) ∪ {x}).Finite :=
    ((Set.finite_Ico a (a + (n : ℤ))).subset Set.inter_subset_right).union (Set.finite_singleton x)
  calc Dynamics.intIntervalCount (insert x S) a n
      = (insert x S ∩ Set.Ico a (a + (n : ℤ))).ncard :=
        Dynamics.intIntervalCount_eq_ncard _ a n
    _ ≤ ((S ∩ Set.Ico a (a + (n : ℤ))) ∪ {x}).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ (S ∩ Set.Ico a (a + (n : ℤ))).ncard + ({x} : Set ℤ).ncard := Set.ncard_union_le _ _
    _ = Dynamics.intIntervalCount S a n + 1 := by
        rw [← Dynamics.intIntervalCount_eq_ncard, Set.ncard_singleton]

private lemma upperBanachDensityInt_augSet {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) :
    Dynamics.upperBanachDensityInt (augSet S) = 0 := by
  rw [Dynamics.upperBanachDensityInt_eq_zero_iff] at hS ⊢
  intro ε hε
  have h1 := hS (ε / 2) (half_pos hε)
  have h2 : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) < ε / 2 :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds (half_pos hε))
  refine (h1.and h2).mono fun n ⟨hnS, hn1⟩ a ↦ ?_
  have hle : (Dynamics.intIntervalCount (augSet S) a n : ℝ) ≤
      (Dynamics.intIntervalCount S a n : ℝ) + 1 := by
    exact_mod_cast intIntervalCount_insert_le S 0 a n
  calc (Dynamics.intIntervalCount (augSet S) a n : ℝ) / (n : ℝ)
      ≤ ((Dynamics.intIntervalCount S a n : ℝ) + 1) / (n : ℝ) :=
        div_le_div_of_nonneg_right hle (Nat.cast_nonneg n)
    _ = (Dynamics.intIntervalCount S a n : ℝ) / (n : ℝ) + 1 / (n : ℝ) := add_div _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hnS a) hn1
    _ = ε := add_halves ε

/-! ### 2. Finite Block Concatenation, Partial-Assignment Filling, and Word Counting -/

private def concatBlocks {A : Type*} {L m : ℕ} (W : Fin L → Fin m → A) : Fin (L * m) → A :=
  fun j ↦ W (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

@[simp]
private lemma concatBlocks_finProdFinEquiv {A : Type*} {L m : ℕ}
    (W : Fin L → Fin m → A) (t : Fin L) (s : Fin m) :
    concatBlocks W (finProdFinEquiv (t, s)) = W t s := by
  simp [concatBlocks]

private lemma ofFn_isInfix_ofFn_concatBlocks {A : Type*} {L m : ℕ}
    (W : Fin L → Fin m → A) (t : Fin L) :
    List.ofFn (W t) <:+: List.ofFn (concatBlocks W) := by
  have hbound : t.1 * m + m ≤ L * m := by
    calc t.1 * m + m = (t.1 + 1) * m := (Nat.succ_mul t.1 m).symm
      _ ≤ L * m := Nat.mul_le_mul_right m t.2
  have heq : List.ofFn (W t) = ((List.ofFn (concatBlocks W)).drop (t.1 * m)).take m := by
    refine List.ext_getElem (by simp; omega) fun k hk₁ hk₂ ↦ ?_
    rw [List.length_ofFn] at hk₁
    rw [List.getElem_ofFn, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    have hfin : (⟨t.1 * m + k, by omega⟩ : Fin (L * m)) = finProdFinEquiv (t, ⟨k, hk₁⟩) := by
      ext; simp [finProdFinEquiv]; ring
    rw [hfin, concatBlocks_finProdFinEquiv]
  rw [heq]
  exact (List.take_prefix m _).isInfix.trans (List.drop_suffix (t.1 * m) _).isInfix

private def nextBlockTupleSet {A : Type*} {m : ℕ} (Wset : Set (Fin m → A))
    (w : Fin m → A) (B : ℕ) : Set (Fin (3 * B) → Fin m → A) :=
  {W | (∀ t : Fin (3 * B), W t ∈ Wset) ∧ (∀ u ∈ Wset, ∃ t : Fin (3 * B), W t = u) ∧
    B ≤ {t : Fin (3 * B) | W t = w}.ncard}

private def nextBlockSet {A : Type*} {m : ℕ} (Wset : Set (Fin m → A))
    (w : Fin m → A) (B : ℕ) : Set (Fin ((3 * B) * m) → A) :=
  concatBlocks '' nextBlockTupleSet Wset w B

private lemma exists_extension_mem_nextBlockTupleSet {A : Type*} [Finite A] {m B : ℕ}
    {Wset : Set (Fin m → A)} {w : Fin m → A} (hw : w ∈ Wset) (hcard : Wset.ncard < B)
    (P : Fin (3 * B) → Option (Fin m → A))
    (hP_mem : ∀ (t : Fin (3 * B)) (v : Fin m → A), P t = some v → v ∈ Wset)
    (hP_occ : {t : Fin (3 * B) | (P t).isSome}.ncard < B) :
    ∃ W ∈ nextBlockTupleSet Wset w B,
      ∀ (t : Fin (3 * B)) (v : Fin m → A), P t = some v → W t = v := by
  classical
  let Occ : Set (Fin (3 * B)) := {t | (P t).isSome}
  let Free : Set (Fin (3 * B)) := Occᶜ
  have hsum : Occ.ncard + Free.ncard = 3 * B := by
    have h := Set.ncard_add_ncard_compl Occ
    rwa [Nat.card_fin] at h
  have hFree_ge : B ≤ Free.ncard := by
    have : Occ.ncard < B := hP_occ
    omega
  obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Set.exists_subset_card_eq hFree_ge
  let S₂ : Set (Fin (3 * B)) := Free \ S₁
  have hS₂_card : Wset.ncard ≤ S₂.ncard := by
    have hdiff : S₂.ncard = Free.ncard - S₁.ncard :=
      Set.ncard_sdiff hS₁_sub (Set.toFinite S₁)
    have : Occ.ncard < B := hP_occ
    omega
  let eW : Wset ≃ Fin Wset.ncard :=
    (Finite.equivFin Wset).trans (Equiv.cast (congrArg Fin (Nat.card_coe_set_eq Wset)))
  let eS : S₂ ≃ Fin S₂.ncard :=
    (Finite.equivFin S₂).trans (Equiv.cast (congrArg Fin (Nat.card_coe_set_eq S₂)))
  let fill : S₂ → Fin m → A := fun x ↦
    if h : (eS x).1 < Wset.ncard then (eW.symm ⟨(eS x).1, h⟩).1 else w
  let W : Fin (3 * B) → Fin m → A := fun t ↦
    if hPt : (P t).isSome then (P t).get hPt
    else if t ∈ S₁ then w
    else if ht₂ : t ∈ S₂ then fill ⟨t, ht₂⟩
    else w
  have hW_ext : ∀ (t : Fin (3 * B)) (v : Fin m → A), P t = some v → W t = v := fun t v htv ↦ by
    have hsome : (P t).isSome := by simp [htv]
    dsimp only [W]
    rw [dite_eq_left hsome]
    exact Option.get_of_eq_some hsome htv
  refine ⟨W, ⟨?_, ?_, ?_⟩, hW_ext⟩
  · intro t; dsimp only [W]
    split_ifs with hPt ht₁ ht₂
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hPt
      rw [Option.get_of_eq_some hPt hv]
      exact hP_mem t v hv
    · exact hw
    · dsimp only [fill]; split_ifs with hlt
      · exact (eW.symm ⟨(eS ⟨t, ht₂⟩).1, hlt⟩).2
      · exact hw
    · exact hw
  · intro u hu
    let idx : Fin Wset.ncard := eW ⟨u, hu⟩
    let x : S₂ := eS.symm ⟨idx.1, lt_of_lt_of_le idx.2 hS₂_card⟩
    have hx_not_some : ¬ (P x.1).isSome := by
      have hx_mem : x.1 ∈ Free := x.2.1
      simpa [Free, Occ] using hx_mem
    refine ⟨x.1, ?_⟩
    dsimp only [W]
    rw [dite_eq_right hx_not_some, ite_eq_right_iff.mpr fun h ↦ (x.2.2 h).elim, dite_eq_left x.2]
    dsimp only [fill]
    have heSx : (eS x).1 = idx.1 := by simp [x]
    rw [dite_eq_left (heSx ▸ idx.2)]
    have hfin_eq : (⟨(eS x).1, heSx ▸ idx.2⟩ : Fin Wset.ncard) = idx := Fin.ext heSx
    rw [hfin_eq]; simp [idx]
  · have hsub_w : S₁ ⊆ {t : Fin (3 * B) | W t = w} := fun t ht₁ ↦ by
      have ht_not_some : ¬ (P t).isSome := by
        have ht_mem : t ∈ Free := hS₁_sub ht₁
        simpa [Free, Occ] using ht_mem
      change W t = w
      dsimp only [W]
      rw [dite_eq_right ht_not_some, ite_eq_left ht₁]
    calc B = S₁.ncard := hS₁_card.symm
      _ ≤ {t : Fin (3 * B) | W t = w}.ncard := Set.ncard_le_ncard hsub_w (Set.toFinite _)

private lemma nonempty_nextBlockSet {A : Type*} [Finite A] {m B : ℕ}
    {Wset : Set (Fin m → A)} {w : Fin m → A} (hw : w ∈ Wset) (hcard : Wset.ncard < B) :
    (nextBlockSet Wset w B).Nonempty := by
  have h0 : {t : Fin (3 * B) | ((fun _ ↦ none : Fin (3 * B) → Option (Fin m → A)) t).isSome}.ncard
      < B := by
    simp only [Option.isSome_none, Bool.false_eq_true, Set.ofPred_false, Set.ncard_empty]
    omega
  obtain ⟨W, hW, _⟩ := exists_extension_mem_nextBlockTupleSet hw hcard (fun _ ↦ none)
    (fun _ _ h ↦ by cases h) h0
  exact ⟨concatBlocks W, W, hW, rfl⟩

private lemma ncard_nextBlockSet_le {A : Type*} [Finite A] {m B : ℕ}
    {Wset : Set (Fin m → A)} {w : Fin m → A} (hw : w ∈ Wset) :
    (nextBlockSet Wset w B).ncard ≤ 2 ^ (3 * B) * Wset.ncard ^ (2 * B) := by
  classical
  have hF : Fintype A := Fintype.ofFinite A
  have hW_fin : Fintype Wset := Fintype.ofFinite Wset
  let Carrier := Finset (Fin (3 * B)) × (Fin (2 * B) → Wset)
  let diffSet : (Fin (3 * B) → Fin m → A) → Finset (Fin (3 * B)) :=
    fun W ↦ Finset.univ.filter (fun t ↦ W t ≠ w)
  have hdiff_le : ∀ {W}, W ∈ nextBlockTupleSet Wset w B → (diffSet W).card ≤ 2 * B := by
    intro W hW
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (3 * B))))
      (p := fun t ↦ W t = w)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    have heq_card : (Finset.univ.filter (fun t : Fin (3 * B) ↦ W t = w)).card =
        {t : Fin (3 * B) | W t = w}.ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext t; simp
    have hdiff_eq : (diffSet W).card =
        (Finset.univ.filter (fun t : Fin (3 * B) ↦ ¬ (W t = w))).card := by
      rfl
    have hge := hW.2.2
    omega
  let encode : nextBlockTupleSet Wset w B → Carrier := fun W ↦
    let D := diffSet W.1
    (D, fun j ↦
      if hj : j.1 < D.card then ⟨W.1 (D.equivFin.symm ⟨j.1, hj⟩).1, W.2.1 _⟩ else ⟨w, hw⟩)
  have henc_inj : Function.Injective encode := by
    intro W₁ W₂ hEq
    have hD : diffSet W₁.1 = diffSet W₂.1 := congrArg Prod.fst hEq
    have hf : (encode W₁).2 = (encode W₂).2 := congrArg Prod.snd hEq
    apply Subtype.ext; funext t
    by_cases ht₁ : t ∈ diffSet W₁.1
    · have ht₂ : t ∈ diffSet W₂.1 := hD ▸ ht₁
      let idx₁ : Fin (diffSet W₁.1).card := (diffSet W₁.1).equivFin ⟨t, ht₁⟩
      have hcard_lt : idx₁.1 < 2 * B := lt_of_lt_of_le idx₁.2 (hdiff_le W₁.2)
      let j : Fin (2 * B) := ⟨idx₁.1, hcard_lt⟩
      have hj_eq := congrArg Subtype.val (congrFun hf j)
      have hj₁ : j.1 < (diffSet W₁.1).card := idx₁.2
      have hj₂ : j.1 < (diffSet W₂.1).card := hD ▸ hj₁
      dsimp only [encode] at hj_eq
      rw [dite_eq_left hj₁, dite_eq_left hj₂] at hj_eq
      have hsymm₁ : ((diffSet W₁.1).equivFin.symm ⟨j.1, hj₁⟩).1 = t :=
        congrArg Subtype.val ((diffSet W₁.1).equivFin.symm_apply_apply ⟨t, ht₁⟩)
      have hcongr : ∀ {D₁ D₂ : Finset (Fin (3 * B))} (h : D₁ = D₂)
          {h₁ : j.1 < D₁.card} {h₂ : j.1 < D₂.card},
          (D₁.equivFin.symm ⟨j.1, h₁⟩).1 = (D₂.equivFin.symm ⟨j.1, h₂⟩).1 := by
        rintro D₁ D₂ rfl h₁ h₂; rfl
      rw [← hcongr hD (h₁ := hj₁) (h₂ := hj₂), hsymm₁] at hj_eq
      exact hj_eq
    · have ht₂ : t ∉ diffSet W₂.1 := hD ▸ ht₁
      have hw₁ : W₁.1 t = w := by simpa [diffSet] using ht₁
      have hw₂ : W₂.1 t = w := by simpa [diffSet] using ht₂
      exact hw₁.trans hw₂.symm
  have htuple_le : (nextBlockTupleSet Wset w B).ncard ≤ 2 ^ (3 * B) * Wset.ncard ^ (2 * B) := by
    rw [← Nat.card_coe_set_eq]
    have hcard_le : Nat.card (nextBlockTupleSet Wset w B) ≤ Nat.card Carrier :=
      Nat.card_le_card_of_injective encode henc_inj
    have hCarrier : Nat.card Carrier = 2 ^ (3 * B) * Wset.ncard ^ (2 * B) := by
      dsimp only [Carrier]
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hcard_le.trans_eq hCarrier
  exact (Set.ncard_image_le (Set.toFinite _)).trans htuple_le

/-! ### 3. Multi-Scale Block-Concatenation Subshifts -/

private def alignedBlockSet {A : Type*} {m : ℕ} (Wset : Set (Fin m → A)) : Set (ℤ → A) :=
  {z : ℤ → A | ∀ i : ℤ, (fun s : Fin m ↦ z (i * (m : ℤ) + (s.1 : ℤ))) ∈ Wset}

private lemma isClosed_alignedBlockSet {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {m : ℕ} (Wset : Set (Fin m → A)) : IsClosed (alignedBlockSet Wset) := by
  have heq : alignedBlockSet Wset =
      ⋂ i : ℤ, (fun z : ℤ → A ↦ fun s : Fin m ↦ z (i * (m : ℤ) + (s.1 : ℤ))) ⁻¹' Wset := by
    ext z; simp [alignedBlockSet]
  rw [heq]
  exact isClosed_iInter fun i ↦
    (isClosed_discrete Wset).preimage (continuous_pi fun s ↦ continuous_apply _)

private lemma shift_mul_mem_alignedBlockSet {A : Type*} {m : ℕ} {Wset : Set (Fin m → A)}
    {z : ℤ → A} (hz : z ∈ alignedBlockSet Wset) (q : ℤ) :
    shift (q * (m : ℤ)) z ∈ alignedBlockSet Wset := by
  intro i
  have hfun : (fun s : Fin m ↦ (shift (q * (m : ℤ)) z) (i * (m : ℤ) + (s.1 : ℤ))) =
      fun s : Fin m ↦ z ((q + i) * (m : ℤ) + (s.1 : ℤ)) := by
    funext s; rw [shift_apply]; congr 1; ring
  rw [hfun]; exact hz (q + i)

private lemma iUnion_shift_alignedBlockSet_eq {A : Type*} {m : ℕ} (hm : 0 < m)
    (Wset : Set (Fin m → A)) :
    (⋃ g : ℤ, shift g '' alignedBlockSet Wset) =
      ⋃ r : Fin m, (shift (-(r.1 : ℤ))) ⁻¹' alignedBlockSet Wset := by
  ext x; simp only [mem_iUnion, mem_preimage]
  constructor
  · rintro ⟨g, z, hz, rfl⟩
    have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
    let remZ : ℤ := g % (m : ℤ)
    have hrem_nn : 0 ≤ remZ := Int.emod_nonneg g hmZ.ne'
    have hrem_lt : remZ < (m : ℤ) := Int.emod_lt_of_pos g hmZ
    let r : Fin m := ⟨remZ.toNat, by omega⟩
    have hr_cast : (r.1 : ℤ) = remZ := Int.toNat_of_nonneg hrem_nn
    let q : ℤ := g / (m : ℤ)
    have hg_eq : g = q * (m : ℤ) + (r.1 : ℤ) := by
      rw [hr_cast]
      have hdiv := Int.mul_ediv_add_emod g (m : ℤ)
      linarith
    refine ⟨r, ?_⟩
    rw [hg_eq, shift_add, ← shift_add, add_neg_cancel, shift_zero]
    exact shift_mul_mem_alignedBlockSet hz q
  · rintro ⟨r, hr⟩
    refine ⟨(r.1 : ℤ), shift (-(r.1 : ℤ)) x, hr, ?_⟩
    rw [← shift_add, neg_add_cancel, shift_zero]

private def blockConcatSubshift {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {m : ℕ} (hm : 0 < m) (Wset : Set (Fin m → A)) : Subshift A ℤ where
  carrier := ⋃ g : ℤ, shift g '' alignedBlockSet Wset
  isClosed := by
    rw [iUnion_shift_alignedBlockSet_eq hm Wset]
    exact isClosed_iUnion_of_finite fun r : Fin m ↦
      (isClosed_alignedBlockSet Wset).preimage (continuous_shift _)
  mapsTo g := mapsTo_shift_iUnion_orbit (alignedBlockSet Wset) g

private lemma mem_blockConcatSubshift_iff {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {m : ℕ} {hm : 0 < m} {Wset : Set (Fin m → A)} {x : ℤ → A} :
    x ∈ blockConcatSubshift hm Wset ↔ ∃ g : ℤ, ∃ z ∈ alignedBlockSet Wset, shift g z = x := by
  change x ∈ (⋃ g : ℤ, shift g '' alignedBlockSet Wset) ↔ _; simp

private lemma mem_blockConcatSubshift_iff_fin {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {m : ℕ} {hm : 0 < m} {Wset : Set (Fin m → A)} {x : ℤ → A} :
    x ∈ blockConcatSubshift hm Wset ↔
      ∃ r : Fin m, shift (-(r.1 : ℤ)) x ∈ alignedBlockSet Wset := by
  change x ∈ (⋃ g : ℤ, shift g '' alignedBlockSet Wset) ↔ _
  rw [iUnion_shift_alignedBlockSet_eq hm Wset]; simp

private lemma biComplexity_le_of_le_blockConcatSubshift {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {m : ℕ} (hm : 0 < m) {Wset : Set (Fin m → A)}
    {X : Subshift A ℤ} (hX : X ≤ blockConcatSubshift hm Wset) :
    X.biComplexity m ≤ m * Wset.ncard ^ 2 := by
  let S : Set (Fin m × ((Fin m → A) × (Fin m → A))) :=
    (Set.univ : Set (Fin m)) ×ˢ (Wset ×ˢ Wset)
  let sliceMap : Fin m × ((Fin m → A) × (Fin m → A)) → List A :=
    fun p ↦ ((List.ofFn p.2.1 ++ List.ofFn p.2.2).drop p.1.1).take m
  have hsub : X.biLanguageOfLength m ⊆ sliceMap '' S := by
    intro u hu
    obtain ⟨x, hxX, rfl⟩ := Subshift.mem_biLanguageOfLength_iff_zero.mp hu
    obtain ⟨r, hr⟩ := mem_blockConcatSubshift_iff_fin.mp (hX hxX)
    let z : ℤ → A := shift (-(r.1 : ℤ)) x
    have hz_x : ∀ t : ℤ, x t = z ((r.1 : ℤ) + t) := fun t ↦ by
      dsimp only [z]; rw [shift_apply, neg_add_cancel_left]
    let w₀ : Fin m → A := fun s ↦ z (0 * (m : ℤ) + (s.1 : ℤ))
    let w₁ : Fin m → A := fun s ↦ z (1 * (m : ℤ) + (s.1 : ℤ))
    refine ⟨(r, (w₀, w₁)), ⟨trivial, hr 0, hr 1⟩, ?_⟩
    have hr_bound : r.1 < m := r.2
    refine List.ext_getElem (by simp [sliceMap]; omega) fun k hk₁ hk₂ ↦ ?_
    rw [InfiniteWord.length_biSlice] at hk₂
    dsimp only [sliceMap]
    rw [List.getElem_take, List.getElem_drop, InfiniteWord.getElem_biSlice, zero_add, hz_x,
      List.getElem_append]
    simp only [List.length_ofFn]
    split_ifs with hlt
    · rw [List.getElem_ofFn]; dsimp only [w₀]; congr 1; omega
    · rw [List.getElem_ofFn]; dsimp only [w₁]; congr 1; omega
  have hS_fin : S.Finite := Set.toFinite S
  rw [Subshift.biComplexity_def]
  calc (X.biLanguageOfLength m).ncard
      ≤ (sliceMap '' S).ncard := Set.ncard_le_ncard hsub (hS_fin.image sliceMap)
    _ ≤ S.ncard := Set.ncard_image_le hS_fin
    _ = m * Wset.ncard ^ 2 := by
        dsimp only [S]
        rw [Set.ncard_prod, Set.ncard_prod, Set.ncard_univ, Nat.card_fin, sq]

/-! ### 4. Inductive Pavlov Hierarchy and Bundled Subshift Definition -/

private lemma exists_pavlov_step_param {A : Type*} {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k m : ℕ) (hm_odd : Odd m)
    (Wset : Set (Fin m → A)) :
    ∃ q : ℕ,
      let B := 2 * q + 1
      let m' := (3 * B) * m
      Wset.ncard < B ∧
      12 * Real.log 2 * (4 / 3 : ℝ) ^ (k + 1) < (m' : ℝ) ∧
      ∀ a : ℤ, Dynamics.intIntervalCount (augSet S) a m' < B := by
  have hm_pos : 0 < m := Odd.pos hm_odd
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hev := (Dynamics.upperBanachDensityInt_eq_zero_iff.mp (upperBanachDensityInt_augSet hS))
    (1 / (3 * (m : ℝ))) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (12 * Real.log 2 * (4 / 3 : ℝ) ^ (k + 1))
  let q : ℕ := Wset.ncard + N₀ + N₁ + 1
  refine ⟨q, ?_, ?_, ?_⟩
  · omega
  · have hN₁_le : N₁ ≤ 3 * (2 * q + 1) * m :=
      (by omega : N₁ ≤ 3 * (2 * q + 1)).trans (Nat.le_mul_of_pos_right _ hm_pos)
    exact hN₁.trans_le (Nat.cast_le.mpr hN₁_le)
  · intro a
    let B : ℕ := 2 * q + 1
    let m' : ℕ := (3 * B) * m
    have hm'_ge : N₀ ≤ m' := (by omega : N₀ ≤ 3 * B).trans (Nat.le_mul_of_pos_right _ hm_pos)
    have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr (by positivity)
    have hlt_real : (Dynamics.intIntervalCount (augSet S) a m' : ℝ) < (B : ℝ) := by
      have hmul := (div_lt_iff₀ hm'_pos).mp (hN₀ m' hm'_ge a)
      have hrhs : 1 / (3 * (m : ℝ)) * (m' : ℝ) = (B : ℝ) := by
        dsimp only [m']; push_cast; field_simp
      linarith
    exact Nat.cast_lt.mp hlt_real

private noncomputable def pavlovStepData {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) :
    ∀ _ : ℕ, Σ (m : ℕ), {p : Set (Fin m → A) × (Fin m → A) // Odd m ∧ p.2 ∈ p.1}
  | 0 => ⟨1, ⟨(Set.univ, fun _ ↦ Classical.arbitrary A), odd_one, trivial⟩⟩
  | k + 1 =>
    let prev := pavlovStepData hS k
    let q := Classical.choose (exists_pavlov_step_param hS k prev.1 prev.2.2.1 prev.2.1.1)
    let hq := Classical.choose_spec (exists_pavlov_step_param hS k prev.1 prev.2.2.1 prev.2.1.1)
    let B := 2 * q + 1
    let Wset' := nextBlockSet prev.2.1.1 prev.2.1.2 B
    have hne : Wset'.Nonempty := nonempty_nextBlockSet prev.2.2.2 hq.1
    have hodd' : Odd ((3 * B) * prev.1) := (Nat.odd_iff.mpr (by omega)).mul prev.2.2.1
    ⟨(3 * B) * prev.1, ⟨(Wset', hne.some), hodd', hne.some_mem⟩⟩

private noncomputable def pavlovLen {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) : ℕ :=
  (pavlovStepData (A := A) hS k).1

private noncomputable def pavlovWordSet {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) :
    Set (Fin (pavlovLen (A := A) hS k) → A) :=
  (pavlovStepData (A := A) hS k).2.1.1

private noncomputable def pavlovDistWord {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) :
    Fin (pavlovLen (A := A) hS k) → A :=
  (pavlovStepData (A := A) hS k).2.1.2

private noncomputable def pavlovStepParam {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) : ℕ :=
  Classical.choose (exists_pavlov_step_param hS k (pavlovLen (A := A) hS k)
    (pavlovStepData (A := A) hS k).2.2.1 (pavlovWordSet (A := A) hS k))

private noncomputable def pavlovBlockMult {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) : ℕ :=
  2 * pavlovStepParam (A := A) hS k + 1

private lemma pavlovLen_zero {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) : pavlovLen (A := A) hS 0 = 1 := rfl

private lemma pavlovWordSet_zero {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) : pavlovWordSet (A := A) hS 0 = Set.univ := rfl

private lemma pavlovLen_succ {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) :
    pavlovLen (A := A) hS (k + 1) =
      (3 * pavlovBlockMult (A := A) hS k) * pavlovLen (A := A) hS k := rfl

private lemma pavlovWordSet_succ {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) :
    pavlovWordSet (A := A) hS (k + 1) =
      nextBlockSet (pavlovWordSet (A := A) hS k) (pavlovDistWord (A := A) hS k)
        (pavlovBlockMult (A := A) hS k) := rfl

private lemma pavlovLen_odd {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) :
    Odd (pavlovLen (A := A) hS k) :=
  (pavlovStepData (A := A) hS k).2.2.1

private lemma pavlovLen_pos {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) :
    0 < pavlovLen (A := A) hS k :=
  Odd.pos (pavlovLen_odd hS k)

private lemma pavlovDistWord_mem {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) :
    pavlovDistWord (A := A) hS k ∈ pavlovWordSet (A := A) hS k :=
  (pavlovStepData (A := A) hS k).2.2.2

private lemma pavlovBlockMult_spec {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) :
    (pavlovWordSet (A := A) hS k).ncard < pavlovBlockMult (A := A) hS k ∧
    12 * Real.log 2 * (4 / 3 : ℝ) ^ (k + 1) < (pavlovLen (A := A) hS (k + 1) : ℝ) ∧
    ∀ a : ℤ, Dynamics.intIntervalCount (augSet S) a (pavlovLen (A := A) hS (k + 1)) <
      pavlovBlockMult (A := A) hS k :=
  Classical.choose_spec (exists_pavlov_step_param hS k (pavlovLen (A := A) hS k)
    (pavlovStepData (A := A) hS k).2.2.1 (pavlovWordSet (A := A) hS k))

private lemma one_le_ncard_pavlovWordSet {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) :
    1 ≤ (pavlovWordSet (A := A) hS k).ncard :=
  (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, pavlovDistWord_mem hS k⟩

private lemma strictMono_pavlovLen {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) :
    StrictMono (pavlovLen (A := A) hS) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [pavlovLen_succ]
    have h1 := one_le_ncard_pavlovWordSet (A := A) hS k
    have h2 := (pavlovBlockMult_spec (A := A) hS k).1
    have hm := pavlovLen_pos (A := A) hS k
    have hmul : 2 * pavlovLen (A := A) hS k ≤ (3 * pavlovBlockMult (A := A) hS k) *
        pavlovLen (A := A) hS k :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- The Hahn–Katznelson block-concatenation two-sided subshift over a finite discrete nonempty
alphabet `A` associated with a subset `S : Set ℤ` of zero upper Banach density, defined as the
intersection across all scales `k : ℕ` of the shifts of bi-infinite concatenations of level-`k`
admissible blocks together with the subshift of configurations whose finite slices all appear as
factors of the distinguished words. -/
noncomputable def pavlovSubshift {A : Type*} [UniformSpace A] [DiscreteUniformity A]
    [Finite A] [Nonempty A] {S : Set ℤ} (hS : Dynamics.upperBanachDensityInt S = 0) :
    Subshift A ℤ :=
  (⨅ k : ℕ, blockConcatSubshift (pavlovLen_pos (A := A) hS k) (pavlovWordSet (A := A) hS k)) ⊓
    Subshift.ofBiFactors {u : List A | ∃ r : ℕ, u <:+: List.ofFn (pavlovDistWord (A := A) hS r)}

private lemma mem_iInf_subshift_iff {A : Type*} [TopologicalSpace A] {ι : Type*}
    {Y : ι → Subshift A ℤ} {x : ℤ → A} :
    x ∈ (⨅ i : ι, Y i) ↔ ∀ i : ι, x ∈ Y i := by
  have h1 : ∀ Z : Subshift A ℤ, x ∈ Z ↔ Subshift.hull ({x} : Set (ℤ → A)) ≤ Z := fun Z ↦ by
    rw [Subshift.hull_le_iff, Set.singleton_subset_iff, SetLike.mem_coe]
  rw [h1, le_iInf_iff]
  exact forall_congr' fun i ↦ (h1 (Y i)).symm

private lemma mem_pavlovSubshift_iff {A : Type*} [UniformSpace A] [DiscreteUniformity A]
    [Finite A] [Nonempty A] {S : Set ℤ} {hS : Dynamics.upperBanachDensityInt S = 0} {x : ℤ → A} :
    x ∈ pavlovSubshift (A := A) hS ↔
      (∀ k : ℕ,
        x ∈ blockConcatSubshift (pavlovLen_pos (A := A) hS k) (pavlovWordSet (A := A) hS k)) ∧
      x ∈ Subshift.ofBiFactors
        {u : List A | ∃ r : ℕ, u <:+: List.ofFn (pavlovDistWord (A := A) hS r)} := by
  unfold pavlovSubshift
  rw [Subshift.mem_inf, mem_iInf_subshift_iff]

private lemma pavlovSubshift_le_level {A : Type*} [UniformSpace A] [DiscreteUniformity A]
    [Finite A] [Nonempty A] {S : Set ℤ} (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) :
    pavlovSubshift (A := A) hS ≤
      blockConcatSubshift (pavlovLen_pos (A := A) hS k) (pavlovWordSet (A := A) hS k) := by
  unfold pavlovSubshift
  exact LE.le.trans inf_le_left (iInf_le (fun k ↦
    blockConcatSubshift (pavlovLen_pos (A := A) hS k) (pavlovWordSet (A := A) hS k)) k)

/-! ### 5. Centered Block Refinement and Arbitrary Restriction Realization -/

private noncomputable def pavlovRad {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) : ℕ :=
  pavlovLen (A := A) hS k / 2

private lemma two_mul_pavlovRad_add_one {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) :
    2 * pavlovRad (A := A) hS k + 1 = pavlovLen (A := A) hS k := by
  obtain ⟨r, hr⟩ := pavlovLen_odd (A := A) hS k
  dsimp only [pavlovRad]
  omega

private noncomputable def pavlovHalfMult {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) : ℕ :=
  3 * pavlovStepParam (A := A) hS k + 1

private lemma pavlovRad_succ {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) :
    pavlovRad (A := A) hS (k + 1) =
      pavlovHalfMult (A := A) hS k * pavlovLen (A := A) hS k + pavlovRad (A := A) hS k := by
  have h1 := two_mul_pavlovRad_add_one (A := A) hS (k + 1)
  have h2 := two_mul_pavlovRad_add_one (A := A) hS k
  have h3 : 2 * pavlovHalfMult (A := A) hS k + 1 = 3 * pavlovBlockMult (A := A) hS k := by
    dsimp only [pavlovHalfMult, pavlovBlockMult]; ring
  rw [pavlovLen_succ, ← h3] at h1
  have hexp : (2 * pavlovHalfMult (A := A) hS k + 1) * pavlovLen (A := A) hS k =
      2 * (pavlovHalfMult (A := A) hS k * pavlovLen (A := A) hS k +
        pavlovRad (A := A) hS k) + 1 := by
    calc (2 * pavlovHalfMult (A := A) hS k + 1) * pavlovLen (A := A) hS k
        = 2 * (pavlovHalfMult (A := A) hS k * pavlovLen (A := A) hS k) +
            pavlovLen (A := A) hS k := by ring
      _ = 2 * (pavlovHalfMult (A := A) hS k * pavlovLen (A := A) hS k) +
            (2 * pavlovRad (A := A) hS k + 1) := by rw [h2]
      _ = _ := by ring
  omega

private lemma le_pavlovRad {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) :
    k ≤ pavlovRad (A := A) hS k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [pavlovRad_succ]
    have hc : 1 ≤ pavlovHalfMult (A := A) hS k := by dsimp only [pavlovHalfMult]; omega
    have hcm := Nat.mul_pos hc (pavlovLen_pos (A := A) hS k)
    omega

private noncomputable def leftEnd {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) (i : ℤ) : ℤ :=
  i * (pavlovLen (A := A) hS k : ℤ) - (pavlovRad (A := A) hS k : ℤ)

private noncomputable def blockInterval {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) (i : ℤ) : Set ℤ :=
  Set.Ico (leftEnd (A := A) hS k i) (leftEnd (A := A) hS k i + (pavlovLen (A := A) hS k : ℤ))

private noncomputable def subIdx {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) (i : ℤ)
    (t : Fin (3 * pavlovBlockMult (A := A) hS k)) : ℤ :=
  i * ((3 * pavlovBlockMult (A := A) hS k : ℕ) : ℤ) + (t.1 : ℤ) -
    (pavlovHalfMult (A := A) hS k : ℤ)

private lemma leftEnd_subIdx_add {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) (i : ℤ)
    (t : Fin (3 * pavlovBlockMult (A := A) hS k)) (s : Fin (pavlovLen (A := A) hS k)) :
    leftEnd (A := A) hS k (subIdx (A := A) hS k i t) + (s.1 : ℤ) =
      leftEnd (A := A) hS (k + 1) i + ((finProdFinEquiv (t, s)).1 : ℤ) := by
  dsimp only [leftEnd, subIdx, finProdFinEquiv, Equiv.coe_fn_mk]
  rw [pavlovLen_succ, pavlovRad_succ]
  push_cast
  ring

private lemma leftEnd_subIdx {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) (i : ℤ)
    (t : Fin (3 * pavlovBlockMult (A := A) hS k)) :
    leftEnd (A := A) hS k (subIdx (A := A) hS k i t) =
      leftEnd (A := A) hS (k + 1) i + (t.1 : ℤ) * (pavlovLen (A := A) hS k : ℤ) := by
  have h0 := leftEnd_subIdx_add (A := A) hS k i t ⟨0, pavlovLen_pos (A := A) hS k⟩
  simpa [finProdFinEquiv, mul_comm] using h0

private lemma blockInterval_subIdx_subset {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) (i : ℤ)
    (t : Fin (3 * pavlovBlockMult (A := A) hS k)) :
    blockInterval (A := A) hS k (subIdx (A := A) hS k i t) ⊆
      blockInterval (A := A) hS (k + 1) i := by
  intro z hz
  rw [blockInterval, Set.mem_Ico, leftEnd_subIdx] at hz
  rw [blockInterval, Set.mem_Ico, pavlovLen_succ]
  have hm_nn : (0 : ℤ) ≤ (pavlovLen (A := A) hS k : ℤ) := Nat.cast_nonneg _
  have ht_nn : (0 : ℤ) ≤ (t.1 : ℤ) * (pavlovLen (A := A) hS k : ℤ) :=
    mul_nonneg (Nat.cast_nonneg _) hm_nn
  have ht_ub : ((t.1 : ℤ) + 1) * (pavlovLen (A := A) hS k : ℤ) ≤
      ((3 * pavlovBlockMult (A := A) hS k : ℕ) : ℤ) * (pavlovLen (A := A) hS k : ℤ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast t.2) hm_nn
  push_cast at ht_ub ⊢
  exact ⟨by linarith, by linarith⟩

private lemma exists_subIdx_eq {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) (j : ℤ) :
    ∃ (i : ℤ) (t : Fin (3 * pavlovBlockMult (A := A) hS k)),
      subIdx (A := A) hS k i t = j := by
  let L : ℕ := 3 * pavlovBlockMult (A := A) hS k
  have h1 := one_le_ncard_pavlovWordSet (A := A) hS k
  have h2 := (pavlovBlockMult_spec (A := A) hS k).1
  have hL_pos : 0 < L := by dsimp only [L]; omega
  have hLZ_pos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr hL_pos
  let num : ℤ := j + (pavlovHalfMult (A := A) hS k : ℤ)
  let rem : ℤ := num % (L : ℤ)
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg num hLZ_pos.ne'
  have hrem_lt : rem < (L : ℤ) := Int.emod_lt_of_pos num hLZ_pos
  let t : Fin L := ⟨rem.toNat, by omega⟩
  have ht_cast : (t.1 : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
  refine ⟨num / (L : ℤ), t, ?_⟩
  dsimp only [subIdx]
  change (num / (L : ℤ)) * (L : ℤ) + (t.1 : ℤ) - (pavlovHalfMult (A := A) hS k : ℤ) = j
  rw [ht_cast]
  have hdiv := Int.mul_ediv_add_emod num (L : ℤ)
  dsimp only [rem, num] at hdiv ⊢
  linarith

private lemma ncard_occupied_subblocks_lt {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) (i : ℤ) :
    {t : Fin (3 * pavlovBlockMult (A := A) hS k) |
      (augSet S ∩ blockInterval (A := A) hS k (subIdx (A := A) hS k i t)).Nonempty}.ncard <
      pavlovBlockMult (A := A) hS k := by
  classical
  let Occ : Set (Fin (3 * pavlovBlockMult (A := A) hS k)) :=
    {t | (augSet S ∩ blockInterval (A := A) hS k (subIdx (A := A) hS k i t)).Nonempty}
  let Target : Set ℤ := augSet S ∩ blockInterval (A := A) hS (k + 1) i
  let pick : Fin (3 * pavlovBlockMult (A := A) hS k) → ℤ := fun t ↦
    if ht : t ∈ Occ then ht.some else 0
  have hmaps : Set.MapsTo pick Occ Target := fun t ht ↦ by
    dsimp only [pick]; rw [dite_eq_left ht]
    exact ⟨ht.some_mem.1, blockInterval_subIdx_subset (A := A) hS k i t ht.some_mem.2⟩
  have hinj : Set.InjOn pick Occ := by
    intro t₁ ht₁ t₂ ht₂ heq
    dsimp only [pick] at heq; rw [dite_eq_left ht₁, dite_eq_left ht₂] at heq
    have hm₁ : ht₁.some ∈ blockInterval (A := A) hS k (subIdx (A := A) hS k i t₁) :=
      ht₁.some_mem.2
    have hm₂ : ht₂.some ∈ blockInterval (A := A) hS k (subIdx (A := A) hS k i t₂) :=
      ht₂.some_mem.2
    rw [heq] at hm₁
    change ht₂.some ∈ Set.Ico (leftEnd (A := A) hS k (subIdx (A := A) hS k i t₁))
      (leftEnd (A := A) hS k (subIdx (A := A) hS k i t₁) + (pavlovLen (A := A) hS k : ℤ)) at hm₁
    change ht₂.some ∈ Set.Ico (leftEnd (A := A) hS k (subIdx (A := A) hS k i t₂))
      (leftEnd (A := A) hS k (subIdx (A := A) hS k i t₂) + (pavlovLen (A := A) hS k : ℤ)) at hm₂
    rw [Set.mem_Ico, leftEnd_subIdx] at hm₁ hm₂
    rcases lt_trichotomy t₁.1 t₂.1 with hlt | heqv | hgt
    · have : ((t₁.1 : ℤ) + 1) * (pavlovLen (A := A) hS k : ℤ) ≤
          (t₂.1 : ℤ) * (pavlovLen (A := A) hS k : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg _)
      linarith
    · exact Fin.ext heqv
    · have : ((t₂.1 : ℤ) + 1) * (pavlovLen (A := A) hS k : ℤ) ≤
          (t₁.1 : ℤ) * (pavlovLen (A := A) hS k : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg _)
      linarith
  have hle : Occ.ncard ≤ Target.ncard :=
    Set.ncard_le_ncard_of_injOn pick hmaps hinj ((Set.finite_Ico _ _).subset Set.inter_subset_right)
  have hTarget_eq : Target.ncard =
      Dynamics.intIntervalCount (augSet S) (leftEnd (A := A) hS (k + 1) i)
        (pavlovLen (A := A) hS (k + 1)) :=
    (Dynamics.intIntervalCount_eq_ncard _ _ _).symm
  exact (hle.trans_eq hTarget_eq).trans_lt ((pavlovBlockMult_spec (A := A) hS k).2.2 _)

private noncomputable def blockCoordIdx {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) (z : ℤ) : ℤ :=
  (z + (pavlovRad (A := A) hS k : ℤ)) / (pavlovLen (A := A) hS k : ℤ)

private noncomputable def blockCoordRem {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) (z : ℤ) :
    Fin (pavlovLen (A := A) hS k) :=
  have hmZ : (0 : ℤ) < (pavlovLen (A := A) hS k : ℤ) :=
    Nat.cast_pos.mpr (pavlovLen_pos (A := A) hS k)
  ⟨((z + (pavlovRad (A := A) hS k : ℤ)) % (pavlovLen (A := A) hS k : ℤ)).toNat, by
    have hnn := Int.emod_nonneg (z + (pavlovRad (A := A) hS k : ℤ)) hmZ.ne'
    have hlt := Int.emod_lt_of_pos (z + (pavlovRad (A := A) hS k : ℤ)) hmZ
    omega⟩

private lemma leftEnd_blockCoordIdx_add_rem {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) (z : ℤ) :
    leftEnd (A := A) hS k (blockCoordIdx (A := A) hS k z) +
      ((blockCoordRem (A := A) hS k z).1 : ℤ) = z := by
  have hmZ : (0 : ℤ) < (pavlovLen (A := A) hS k : ℤ) :=
    Nat.cast_pos.mpr (pavlovLen_pos (A := A) hS k)
  have hnn := Int.emod_nonneg (z + (pavlovRad (A := A) hS k : ℤ)) hmZ.ne'
  have hrem : ((blockCoordRem (A := A) hS k z).1 : ℤ) =
      (z + (pavlovRad (A := A) hS k : ℤ)) % (pavlovLen (A := A) hS k : ℤ) :=
    Int.toNat_of_nonneg hnn
  dsimp only [leftEnd, blockCoordIdx]
  rw [hrem]
  have hdiv := Int.mul_ediv_add_emod
    (z + (pavlovRad (A := A) hS k : ℤ)) (pavlovLen (A := A) hS k : ℤ)
  linarith

private lemma blockCoord_unique {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) (i : ℤ)
    (s : Fin (pavlovLen (A := A) hS k)) :
    blockCoordIdx (A := A) hS k (leftEnd (A := A) hS k i + (s.1 : ℤ)) = i ∧
      blockCoordRem (A := A) hS k (leftEnd (A := A) hS k i + (s.1 : ℤ)) = s := by
  let z : ℤ := leftEnd (A := A) hS k i + (s.1 : ℤ)
  have hz : z + (pavlovRad (A := A) hS k : ℤ) =
      (s.1 : ℤ) + i * (pavlovLen (A := A) hS k : ℤ) := by dsimp only [z, leftEnd]; ring
  have hmZ : (0 : ℤ) < (pavlovLen (A := A) hS k : ℤ) :=
    Nat.cast_pos.mpr (pavlovLen_pos (A := A) hS k)
  have hs_nn : (0 : ℤ) ≤ (s.1 : ℤ) := Nat.cast_nonneg s.1
  have hs_lt : (s.1 : ℤ) < (pavlovLen (A := A) hS k : ℤ) := Nat.cast_lt.mpr s.2
  have hdiv : (z + (pavlovRad (A := A) hS k : ℤ)) / (pavlovLen (A := A) hS k : ℤ) = i := by
    rw [hz, mul_comm i, Int.add_mul_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt hs_nn hs_lt,
      zero_add]
  have hmod : (z + (pavlovRad (A := A) hS k : ℤ)) % (pavlovLen (A := A) hS k : ℤ) = (s.1 : ℤ) := by
    rw [hz, mul_comm i, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hs_nn hs_lt]
  refine ⟨hdiv, Fin.ext ?_⟩
  change ((z + (pavlovRad (A := A) hS k : ℤ)) % (pavlovLen (A := A) hS k : ℤ)).toNat = s.1
  rw [hmod, Int.toNat_natCast]

private noncomputable def blockAssignData {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (u : ℤ → A) :
    ∀ k : ℕ, {f : ℤ → Option (Fin (pavlovLen (A := A) hS k) → A) //
      (∀ i : ℤ, (f i).isSome ↔ (augSet S ∩ blockInterval (A := A) hS k i).Nonempty) ∧
      (∀ (i : ℤ) (w : Fin (pavlovLen (A := A) hS k) → A),
        f i = some w → w ∈ pavlovWordSet (A := A) hS k)}
  | 0 => by
    classical
    refine ⟨fun i ↦ if i ∈ augSet S then some (fun _ ↦ u i) else none, ⟨?_, ?_⟩⟩
    · intro i
      have hrad0 : pavlovRad (A := A) hS 0 = 0 := by
        have := two_mul_pavlovRad_add_one (A := A) hS 0; rw [pavlovLen_zero] at this; omega
      have hint : blockInterval (A := A) hS 0 i = {i} := by
        ext z
        simp only [blockInterval, leftEnd, pavlovLen_zero, hrad0, Nat.cast_one, Nat.cast_zero,
          mul_one, sub_zero, Set.mem_Ico, Set.mem_singleton_iff]
        omega
      rw [hint]; dsimp only
      split_ifs with hi <;> simp [hi]
    · intro _ _ _; rw [pavlovWordSet_zero]; trivial
  | k + 1 => by
    classical
    let prev := blockAssignData hS u k
    let P : ℤ → Fin (3 * pavlovBlockMult (A := A) hS k) →
        Option (Fin (pavlovLen (A := A) hS k) → A) :=
      fun i t ↦ prev.1 (subIdx (A := A) hS k i t)
    have hP_mem : ∀ i t v, P i t = some v → v ∈ pavlovWordSet (A := A) hS k :=
      fun i t v htv ↦ prev.2.2 _ v htv
    have hP_occ : ∀ i, {t | (P i t).isSome}.ncard < pavlovBlockMult (A := A) hS k := fun i ↦ by
      have hset : {t | (P i t).isSome} =
          {t | (augSet S ∩ blockInterval (A := A) hS k (subIdx (A := A) hS k i t)).Nonempty} := by
        ext t; exact prev.2.1 (subIdx (A := A) hS k i t)
      rw [hset]; exact ncard_occupied_subblocks_lt (A := A) hS k i
    let fNext : ℤ → Option (Fin (pavlovLen (A := A) hS (k + 1)) → A) := fun i ↦
      if (augSet S ∩ blockInterval (A := A) hS (k + 1) i).Nonempty then
        some (concatBlocks (Classical.choose (exists_extension_mem_nextBlockTupleSet
          (pavlovDistWord_mem (A := A) hS k) (pavlovBlockMult_spec (A := A) hS k).1
          (P i) (hP_mem i) (hP_occ i))))
      else none
    refine ⟨fNext, ⟨?_, ?_⟩⟩
    · intro i; dsimp only [fNext]
      split_ifs with hocc
      · exact iff_of_true rfl hocc
      · exact iff_of_false (by simp) hocc
    · intro i w hw; dsimp only [fNext] at hw
      split_ifs at hw with hocc
      have hspec := Classical.choose_spec (exists_extension_mem_nextBlockTupleSet
        (pavlovDistWord_mem (A := A) hS k) (pavlovBlockMult_spec (A := A) hS k).1
        (P i) (hP_mem i) (hP_occ i))
      have hw' : concatBlocks (Classical.choose (exists_extension_mem_nextBlockTupleSet
          (pavlovDistWord_mem (A := A) hS k) (pavlovBlockMult_spec (A := A) hS k).1
          (P i) (hP_mem i) (hP_occ i))) = w := Option.some.inj hw
      change w ∈ nextBlockSet (pavlovWordSet (A := A) hS k) (pavlovDistWord (A := A) hS k)
        (pavlovBlockMult (A := A) hS k)
      exact hw' ▸ ⟨_, hspec.1, rfl⟩

private noncomputable def blockAssign {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (u : ℤ → A) (k : ℕ) :
    ℤ → Option (Fin (pavlovLen (A := A) hS k) → A) :=
  (blockAssignData hS u k).1

private lemma blockAssign_isSome_iff {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (u : ℤ → A) (k : ℕ) (i : ℤ) :
    (blockAssign hS u k i).isSome ↔ (augSet S ∩ blockInterval (A := A) hS k i).Nonempty :=
  (blockAssignData hS u k).2.1 i

private lemma blockAssign_mem_pavlovWordSet {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (u : ℤ → A) {k : ℕ} {i : ℤ}
    {w : Fin (pavlovLen (A := A) hS k) → A} (hw : blockAssign hS u k i = some w) :
    w ∈ pavlovWordSet (A := A) hS k :=
  (blockAssignData hS u k).2.2 i w hw

private lemma blockAssign_succ_extends {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (u : ℤ → A) (k : ℕ) (i : ℤ)
    (t : Fin (3 * pavlovBlockMult (A := A) hS k))
    {v : Fin (pavlovLen (A := A) hS k) → A}
    (hv : blockAssign hS u k (subIdx (A := A) hS k i t) = some v) :
    ∃ W : Fin (pavlovLen (A := A) hS (k + 1)) → A,
      blockAssign hS u (k + 1) i = some W ∧
        ∀ s : Fin (pavlovLen (A := A) hS k), W (finProdFinEquiv (t, s)) = v s := by
  classical
  have hsub_occ : (augSet S ∩ blockInterval (A := A) hS k (subIdx (A := A) hS k i t)).Nonempty :=
    (blockAssign_isSome_iff hS u k _).mp (by simp [hv])
  have hocc : (augSet S ∩ blockInterval (A := A) hS (k + 1) i).Nonempty :=
    ⟨hsub_occ.some, hsub_occ.some_mem.1,
      blockInterval_subIdx_subset (A := A) hS k i t hsub_occ.some_mem.2⟩
  let prev := blockAssignData hS u k
  let P : Fin (3 * pavlovBlockMult (A := A) hS k) →
      Option (Fin (pavlovLen (A := A) hS k) → A) :=
    fun t' ↦ prev.1 (subIdx (A := A) hS k i t')
  have hP_mem : ∀ t' v', P t' = some v' → v' ∈ pavlovWordSet (A := A) hS k :=
    fun t' v' htv ↦ prev.2.2 _ v' htv
  have hP_occ : {t' | (P t').isSome}.ncard < pavlovBlockMult (A := A) hS k := by
    have hset : {t' | (P t').isSome} =
        {t' | (augSet S ∩ blockInterval (A := A) hS k (subIdx (A := A) hS k i t')).Nonempty} := by
      ext t'; exact prev.2.1 (subIdx (A := A) hS k i t')
    rw [hset]; exact ncard_occupied_subblocks_lt (A := A) hS k i
  let hex := exists_extension_mem_nextBlockTupleSet (pavlovDistWord_mem (A := A) hS k)
    (pavlovBlockMult_spec (A := A) hS k).1 P hP_mem hP_occ
  have hdef : blockAssign hS u (k + 1) i = some (concatBlocks (Classical.choose hex)) := by
    change (blockAssignData hS u (k + 1)).1 i = _
    dsimp only [blockAssignData]
    exact ite_eq_left hocc
  refine ⟨concatBlocks (Classical.choose hex), hdef, fun s ↦ ?_⟩
  change concatBlocks (Classical.choose hex) (finProdFinEquiv (t, s)) = v s
  rw [concatBlocks_finProdFinEquiv]
  exact congrFun ((Classical.choose_spec hex).2 t v hv) s

private noncomputable def xPart {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (u : ℤ → A) (k : ℕ) (z : ℤ) : Option A :=
  (blockAssign hS u k (blockCoordIdx (A := A) hS k z)).map
    (fun w ↦ w (blockCoordRem (A := A) hS k z))

private lemma xPart_leftEnd_add {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (u : ℤ → A) (k : ℕ) (i : ℤ)
    (s : Fin (pavlovLen (A := A) hS k)) :
    xPart hS u k (leftEnd (A := A) hS k i + (s.1 : ℤ)) =
      (blockAssign hS u k i).map (fun w ↦ w s) := by
  obtain ⟨hidx, hrem⟩ := blockCoord_unique (A := A) hS k i s
  dsimp only [xPart]; rw [hidx, hrem]

private lemma xPart_succ_of_eq_some {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (u : ℤ → A) {k : ℕ} {z : ℤ} {a : A}
    (hz : xPart hS u k z = some a) :
    xPart hS u (k + 1) z = some a := by
  let j : ℤ := blockCoordIdx (A := A) hS k z
  let s : Fin (pavlovLen (A := A) hS k) := blockCoordRem (A := A) hS k z
  have hz_eq := leftEnd_blockCoordIdx_add_rem (A := A) hS k z
  obtain ⟨v, hv, rfl⟩ : ∃ v, blockAssign hS u k j = some v ∧ v s = a := by
    simpa [xPart, j, s] using hz
  obtain ⟨i, t, hit⟩ := exists_subIdx_eq (A := A) hS k j
  rw [← hit] at hv
  obtain ⟨W, hW, hWs⟩ := blockAssign_succ_extends hS u k i t hv
  have hz_eq' : leftEnd (A := A) hS (k + 1) i + ((finProdFinEquiv (t, s)).1 : ℤ) = z := by
    rw [← hz_eq]
    change _ = leftEnd (A := A) hS k j + (s.1 : ℤ)
    rw [← hit, leftEnd_subIdx_add]
  have hxp := xPart_leftEnd_add hS u (k + 1) i (finProdFinEquiv (t, s))
  calc xPart hS u (k + 1) z
      = xPart hS u (k + 1) (leftEnd (A := A) hS (k + 1) i + ((finProdFinEquiv (t, s)).1 : ℤ)) :=
        congrArg (xPart hS u (k + 1)) hz_eq'.symm
    _ = (blockAssign hS u (k + 1) i).map (fun w ↦ w (finProdFinEquiv (t, s))) := hxp
    _ = some (v s) := by rw [hW, Option.map_some, hWs s]

private lemma xPart_mono {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (u : ℤ → A) {k K : ℕ} (hkK : k ≤ K)
    {z : ℤ} {a : A} (hz : xPart hS u k z = some a) :
    xPart hS u K z = some a := by
  induction K, hkK using Nat.le_induction with
  | base => exact hz
  | succ m _ ih => exact xPart_succ_of_eq_some hS u ih

private def TiledAt {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) (y : ℤ → Option A) : Prop :=
  ∀ i : ℤ,
    (∀ s : Fin (pavlovLen (A := A) hS k), y (leftEnd (A := A) hS k i + (s.1 : ℤ)) = none) ∨
    ∃ w ∈ pavlovWordSet (A := A) hS k,
      ∀ s : Fin (pavlovLen (A := A) hS k), y (leftEnd (A := A) hS k i + (s.1 : ℤ)) = some (w s)

private lemma tiledAt_self {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (u : ℤ → A) (k : ℕ) :
    TiledAt (A := A) hS k (xPart hS u k) := by
  intro i
  cases h : blockAssign hS u k i with
  | none => exact Or.inl fun s ↦ by rw [xPart_leftEnd_add, h]; rfl
  | some w =>
    exact Or.inr ⟨w, blockAssign_mem_pavlovWordSet hS u h, fun s ↦ by
      rw [xPart_leftEnd_add, h]; rfl⟩

private lemma tiledAt_of_succ {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) {k : ℕ} {y : ℤ → Option A}
    (hy : TiledAt (A := A) hS (k + 1) y) :
    TiledAt (A := A) hS k y := by
  intro j
  obtain ⟨i, t, rfl⟩ := exists_subIdx_eq (A := A) hS k j
  rcases hy i with hnone | ⟨V, hV, hVs⟩
  · refine Or.inl fun s ↦ ?_
    rw [leftEnd_subIdx_add]; exact hnone (finProdFinEquiv (t, s))
  · rw [pavlovWordSet_succ] at hV
    rcases hV with ⟨W, hW, rfl⟩
    refine Or.inr ⟨W t, hW.1 t, fun s ↦ ?_⟩
    have hVts := hVs (finProdFinEquiv (t, s))
    have hle := leftEnd_subIdx_add (A := A) hS k i t s
    have hVts' : y (leftEnd (A := A) hS k (subIdx (A := A) hS k i t) + (s.1 : ℤ)) =
        some (concatBlocks W (finProdFinEquiv (t, s))) :=
      (congrArg y hle).trans hVts
    exact hVts'.trans (congrArg some (concatBlocks_finProdFinEquiv W t s))

private lemma tiledAt_of_le {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (u : ℤ → A) {k K : ℕ} (hkK : k ≤ K) :
    TiledAt (A := A) hS k (xPart hS u K) := by
  have hrec : ∀ d : ℕ, TiledAt (A := A) hS (K - d) (xPart hS u K) := fun d ↦ by
    induction d with
    | zero => exact tiledAt_self hS u K
    | succ d ih =>
      by_cases hd : d < K
      · have hsub : K - d = (K - (d + 1)) + 1 := by omega
        rw [hsub] at ih
        exact tiledAt_of_succ hS ih
      · have hzero : K - (d + 1) = 0 := by omega
        have hzero' : K - d = 0 := by omega
        rwa [hzero, ← hzero']
  have heq : K - (K - k) = k := by omega
  exact heq ▸ hrec (K - k)

private lemma xPart_isSome_of_abs_le {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (u : ℤ → A) {k : ℕ} {z : ℤ}
    (hz : z.natAbs ≤ pavlovRad (A := A) hS k) :
    (xPart hS u k z).isSome := by
  have hlen := two_mul_pavlovRad_add_one (A := A) hS k
  let idxNat : ℕ := (z + (pavlovRad (A := A) hS k : ℤ)).toNat
  have hlt : idxNat < pavlovLen (A := A) hS k := by omega
  let s : Fin (pavlovLen (A := A) hS k) := ⟨idxNat, hlt⟩
  have hzeq : z = leftEnd (A := A) hS k 0 + (s.1 : ℤ) := by
    dsimp only [leftEnd, s, idxNat]; omega
  rw [hzeq, xPart_leftEnd_add, Option.isSome_map, blockAssign_isSome_iff]
  refine ⟨0, Set.mem_insert 0 S, ?_⟩
  rw [blockInterval, Set.mem_Ico, leftEnd]
  exact ⟨by omega, by omega⟩

private lemma xPart_natAbs_isSome {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (u : ℤ → A) (z : ℤ) :
    (xPart hS u z.natAbs z).isSome :=
  xPart_isSome_of_abs_le hS u (le_pavlovRad (A := A) hS z.natAbs)

private noncomputable def limitConfig {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (u : ℤ → A) (z : ℤ) : A :=
  (xPart hS u z.natAbs z).get (xPart_natAbs_isSome hS u z)

private lemma limitConfig_eq_of_xPart_eq_some {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (u : ℤ → A) {k : ℕ} {z : ℤ} {a : A}
    (hz : xPart hS u k z = some a) :
    limitConfig hS u z = a := by
  let K : ℕ := max k z.natAbs
  have h1 : xPart hS u K z = some a := xPart_mono hS u (le_max_left k z.natAbs) hz
  have hget : xPart hS u z.natAbs z = some (limitConfig hS u z) :=
    (Option.some_get (xPart_natAbs_isSome hS u z)).symm
  have h2 : xPart hS u K z = some (limitConfig hS u z) :=
    xPart_mono hS u (le_max_right k z.natAbs) hget
  exact Option.some.inj (h2.symm.trans h1)

private lemma limitConfig_slice_mem_pavlovWordSet {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (u : ℤ → A) (k : ℕ) (i : ℤ) :
    (fun s : Fin (pavlovLen (A := A) hS k) ↦
      limitConfig hS u (leftEnd (A := A) hS k i + (s.1 : ℤ))) ∈ pavlovWordSet (A := A) hS k := by
  let z₀ : ℤ := leftEnd (A := A) hS k i
  let K : ℕ := max k z₀.natAbs
  have hs0 : (xPart hS u K (z₀ + ((⟨0, pavlovLen_pos (A := A) hS k⟩ :
      Fin (pavlovLen (A := A) hS k)).1 : ℤ))).isSome := by
    simp only [Nat.cast_zero, add_zero]
    exact xPart_isSome_of_abs_le hS u
      ((le_max_right k z₀.natAbs).trans (le_pavlovRad (A := A) hS K))
  rcases tiledAt_of_le hS u (le_max_left k z₀.natAbs : k ≤ K) i with hnone | ⟨w, hw, hws⟩
  · exfalso
    have hn := hnone ⟨0, pavlovLen_pos (A := A) hS k⟩
    change xPart hS u K (z₀ + _) = none at hn
    rw [hn] at hs0
    cases hs0
  · have hfun : (fun s : Fin (pavlovLen (A := A) hS k) ↦
        limitConfig hS u (leftEnd (A := A) hS k i + (s.1 : ℤ))) = w := funext fun s ↦
      limitConfig_eq_of_xPart_eq_some hS u (hws s)
    rwa [hfun]

/-- Every prescribed configuration `u : ℤ → A` can be realized along `S` by a configuration in
`pavlovSubshift hS`. -/
theorem exists_mem_pavlovSubshift_eq_on {A : Type*} [UniformSpace A] [DiscreteUniformity A]
    [Finite A] [Nonempty A] {S : Set ℤ} (hS : Dynamics.upperBanachDensityInt S = 0)
    (u : ℤ → A) :
    ∃ x ∈ pavlovSubshift (A := A) hS, ∀ s ∈ S, x s = u s := by
  refine ⟨limitConfig hS u, mem_pavlovSubshift_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro k
    rw [mem_blockConcatSubshift_iff]
    refine ⟨(pavlovRad (A := A) hS k : ℤ),
      shift (-(pavlovRad (A := A) hS k : ℤ)) (limitConfig hS u), ?_, ?_⟩
    · intro i
      have hfun : (fun s : Fin (pavlovLen (A := A) hS k) ↦
          (shift (-(pavlovRad (A := A) hS k : ℤ)) (limitConfig hS u))
            (i * (pavlovLen (A := A) hS k : ℤ) + (s.1 : ℤ))) =
          fun s : Fin (pavlovLen (A := A) hS k) ↦
            limitConfig hS u (leftEnd (A := A) hS k i + (s.1 : ℤ)) := by
        funext s; rw [shift_apply]; dsimp only [leftEnd]; congr 1; ring
      rw [hfun]; exact limitConfig_slice_mem_pavlovWordSet hS u k i
    · rw [← shift_add, neg_add_cancel, shift_zero]
  · rw [Subshift.mem_ofBiFactors_iff]
    intro a n
    let k : ℕ := a.natAbs + n
    have hrad := le_pavlovRad (A := A) hS k
    have hlen := two_mul_pavlovRad_add_one (A := A) hS k
    have hle : leftEnd (A := A) hS k 0 ≤ a := by dsimp only [leftEnd]; omega
    have hge : a + (n : ℤ) ≤ leftEnd (A := A) hS k 0 + (pavlovLen (A := A) hS k : ℤ) := by
      dsimp only [leftEnd]; omega
    let d : ℕ := (a - leftEnd (A := A) hS k 0).toNat
    let rem : ℕ := pavlovLen (A := A) hS k - (d + n)
    have hd : leftEnd (A := A) hS k 0 + (d : ℤ) = a := by omega
    have hinfix₁ : InfiniteWord.biSlice (limitConfig hS u) a n <:+:
        InfiniteWord.biSlice (limitConfig hS u) (leftEnd (A := A) hS k 0)
          (pavlovLen (A := A) hS k) := by
      refine ⟨InfiniteWord.biSlice (limitConfig hS u) (leftEnd (A := A) hS k 0) d,
        InfiniteWord.biSlice (limitConfig hS u) (a + (n : ℤ)) rem, ?_⟩
      conv_rhs => rw [show pavlovLen (A := A) hS k = d + n + rem by omega]
      rw [InfiniteWord.biSlice_add, InfiniteWord.biSlice_add, hd, Nat.cast_add, ← add_assoc, hd]
    let v : Fin (pavlovLen (A := A) hS k) → A :=
      fun s ↦ limitConfig hS u (leftEnd (A := A) hS k 0 + (s.1 : ℤ))
    have hv_slice : InfiniteWord.biSlice (limitConfig hS u) (leftEnd (A := A) hS k 0)
        (pavlovLen (A := A) hS k) = List.ofFn v :=
      InfiniteWord.biSlice_def _ _ _
    have hw_mem : pavlovDistWord (A := A) hS (k + 1) ∈ pavlovWordSet (A := A) hS (k + 1) :=
      pavlovDistWord_mem (A := A) hS (k + 1)
    rw [pavlovWordSet_succ] at hw_mem
    obtain ⟨W, hW, hW_eq⟩ := hw_mem
    obtain ⟨t, ht⟩ := hW.2.1 v (limitConfig_slice_mem_pavlovWordSet hS u k 0)
    have hinfix₂ : List.ofFn v <:+: List.ofFn (pavlovDistWord (A := A) hS (k + 1)) := by
      rw [← hW_eq, ← ht]; exact ofFn_isInfix_ofFn_concatBlocks W t
    rw [hv_slice] at hinfix₁
    exact ⟨k + 1, hinfix₁.trans hinfix₂⟩
  · intro s hs
    apply limitConfig_eq_of_xPart_eq_some hS u (k := 0)
    have hrad0 : pavlovRad (A := A) hS 0 = 0 := by
      have := two_mul_pavlovRad_add_one (A := A) hS 0; rw [pavlovLen_zero] at this; omega
    let s₀ : Fin (pavlovLen (A := A) hS 0) := ⟨0, pavlovLen_pos (A := A) hS 0⟩
    have hs_eq : s = leftEnd (A := A) hS 0 s + (s₀.1 : ℤ) := by
      dsimp only [leftEnd, s₀]; rw [pavlovLen_zero, hrad0]; simp
    rw [hs_eq, xPart_leftEnd_add]
    have hba0 : blockAssign hS u 0 s = some (fun _ ↦ u s) := by
      classical
      change (if s ∈ augSet S then some (fun _ ↦ u s) else none) = some (fun _ ↦ u s)
      exact ite_eq_left (Set.subset_insert 0 S hs)
    rw [hba0]; simp only [Option.map_some]; rw [← hs_eq]

/-- For every subset `S : Set ℤ` of zero upper Banach density over a finite discrete nonempty
alphabet `A`, the carrier of `pavlovSubshift hS` is nonempty. -/
theorem nonempty_pavlovSubshift {A : Type*} [UniformSpace A] [DiscreteUniformity A]
    [Finite A] [Nonempty A] {S : Set ℤ} (hS : Dynamics.upperBanachDensityInt S = 0) :
    (pavlovSubshift (A := A) hS : Set (ℤ → A)).Nonempty := by
  obtain ⟨x, hx, _⟩ := exists_mem_pavlovSubshift_eq_on (A := A) hS (fun _ ↦ Classical.arbitrary A)
  exact ⟨x, hx⟩

/-! ### 6. Minimality and Zero Topological Entropy of `pavlovSubshift` -/

/-- Over a finite discrete nonempty alphabet `A`, `Set.univ` is a minimal subset under the unit
restricted shift on `pavlovSubshift hS`. -/
theorem isMinimalSubset_pavlovSubshift {A : Type*} [UniformSpace A] [DiscreteUniformity A]
    [Finite A] [Nonempty A] {S : Set ℤ} (hS : Dynamics.upperBanachDensityInt S = 0) :
    Dynamics.IsMinimalSubset ((pavlovSubshift (A := A) hS).restrictShift 1) Set.univ := by
  rw [Subshift.isMinimalSubset_restrictShift_iff_biLanguage_eq]
  refine ⟨nonempty_pavlovSubshift (A := A) hS, fun x hx ↦ Subset.antisymm
    (fun u hu ↦ ⟨x, hx, hu⟩) fun u hu ↦ ?_⟩
  obtain ⟨y, hy, i, hyu⟩ := Subshift.mem_biLanguage_iff.mp hu
  have hlen_u : u.length = (InfiniteWord.biSlice y i u.length).length := by rw [hyu]
  have hy_lang := (mem_pavlovSubshift_iff.mp hy).2
  rw [Subshift.mem_ofBiFactors_iff] at hy_lang
  obtain ⟨k, hk_infix⟩ := hy_lang i u.length
  rw [hyu] at hk_infix
  have hx_lev := (mem_pavlovSubshift_iff.mp hx).1 (k + 1)
  rw [mem_blockConcatSubshift_iff] at hx_lev
  obtain ⟨g, z, hz, hzx⟩ := hx_lev
  let V : Fin (pavlovLen (A := A) hS (k + 1)) → A :=
    fun s ↦ z (0 * (pavlovLen (A := A) hS (k + 1) : ℤ) + (s.1 : ℤ))
  have hV : V ∈ pavlovWordSet (A := A) hS (k + 1) := hz 0
  rw [pavlovWordSet_succ] at hV
  obtain ⟨W, hW, hWV⟩ := hV
  obtain ⟨t, ht⟩ := hW.2.1 (pavlovDistWord (A := A) hS k) (pavlovDistWord_mem (A := A) hS k)
  have hinfix_w : List.ofFn (pavlovDistWord (A := A) hS k) <:+: List.ofFn V := by
    rw [← hWV, ← ht]; exact ofFn_isInfix_ofFn_concatBlocks W t
  have hslice_V : List.ofFn V =
      InfiniteWord.biSlice x (-g) (pavlovLen (A := A) hS (k + 1)) := by
    rw [InfiniteWord.biSlice_def]; congr 1; funext s
    rw [← hzx, shift_apply]; dsimp only [V]; congr 1; ring
  obtain ⟨p, q, hpq⟩ := hk_infix.trans (hslice_V ▸ hinfix_w)
  have hlen : p.length + u.length + q.length = pavlovLen (A := A) hS (k + 1) := by
    have h := congrArg List.length hpq
    simp only [List.length_append, InfiniteWord.length_biSlice] at h
    exact h
  have hdrop := congrArg (List.drop p.length) hpq
  rw [List.append_assoc, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append,
    InfiniteWord.biSlice_drop] at hdrop
  have htake := congrArg (List.take u.length) hdrop
  rw [List.take_append_of_le_length le_rfl, List.take_length, InfiniteWord.biSlice_take,
    Nat.min_eq_left (by omega)] at htake
  rw [InfiniteWord.mem_biLanguage_iff]
  exact ⟨-g + (p.length : ℤ), htake.symm⟩

/-- Over a finite discrete nonempty alphabet `A`, the unit shift homeomorphism
`Dynamics.subshiftShiftHomeomorph (pavlovSubshift hS)` is minimal. -/
theorem isMinimal_subshiftShiftHomeomorph_pavlovSubshift {A : Type*} [UniformSpace A]
    [DiscreteUniformity A] [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) :
    (Dynamics.subshiftShiftHomeomorph (pavlovSubshift (A := A) hS)).IsMinimal := by
  have hmin := isMinimalSubset_pavlovSubshift (A := A) hS
  rw [← Dynamics.subshiftShiftHomeomorph_def] at hmin
  exact ((Dynamics.isMinimalSubset_univ_iff_nonempty_and_isMinimal
    (Dynamics.subshiftShiftHomeomorph (pavlovSubshift (A := A) hS))).mp hmin).2

private lemma log_ncard_pavlovWordSet_succ_div_le {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) :
    Real.log ((pavlovWordSet (A := A) hS (k + 1)).ncard : ℝ) /
        (pavlovLen (A := A) hS (k + 1) : ℝ) ≤
      Real.log 2 / (pavlovLen (A := A) hS k : ℝ) +
        (2 / 3 : ℝ) * (Real.log ((pavlovWordSet (A := A) hS k).ncard : ℝ) /
          (pavlovLen (A := A) hS k : ℝ)) := by
  let B := pavlovBlockMult (A := A) hS k
  let mk := pavlovLen (A := A) hS k
  let ck := (pavlovWordSet (A := A) hS k).ncard
  let ck1 := (pavlovWordSet (A := A) hS (k + 1)).ncard
  have h1 := one_le_ncard_pavlovWordSet (A := A) hS k
  have h2 := (pavlovBlockMult_spec (A := A) hS k).1
  have hB_pos : 0 < B := by dsimp only [B]; omega
  have hmk_pos : 0 < mk := pavlovLen_pos (A := A) hS k
  have hck_pos : (0 : ℝ) < (ck : ℝ) := Nat.cast_pos.mpr h1
  have hck1_pos : (0 : ℝ) < (ck1 : ℝ) :=
    Nat.cast_pos.mpr (one_le_ncard_pavlovWordSet (A := A) hS (k + 1))
  have hncard : ck1 ≤ 2 ^ (3 * B) * ck ^ (2 * B) := by
    dsimp only [ck1, ck, B]; rw [pavlovWordSet_succ]
    exact ncard_nextBlockSet_le (pavlovDistWord_mem (A := A) hS k)
  have hlog : Real.log (ck1 : ℝ) ≤
      (3 * B : ℕ) * Real.log 2 + (2 * B : ℕ) * Real.log (ck : ℝ) := by
    have hle_real : (ck1 : ℝ) ≤ (2 : ℝ) ^ (3 * B) * (ck : ℝ) ^ (2 * B) := by exact_mod_cast hncard
    calc Real.log (ck1 : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (3 * B) * (ck : ℝ) ^ (2 * B)) :=
          Real.log_le_log hck1_pos hle_real
      _ = Real.log ((2 : ℝ) ^ (3 * B)) + Real.log ((ck : ℝ) ^ (2 * B)) :=
          Real.log_mul (by positivity) (by positivity)
      _ = (3 * B : ℕ) * Real.log 2 + (2 * B : ℕ) * Real.log (ck : ℝ) := by
          rw [Real.log_pow, Real.log_pow]
  have hm_succ : (pavlovLen (A := A) hS (k + 1) : ℝ) = 3 * (B : ℝ) * (mk : ℝ) := by
    rw [pavlovLen_succ]; dsimp only [B, mk]; push_cast; ring
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
  have hmk_ne : (mk : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmk_pos.ne'
  calc Real.log (ck1 : ℝ) / (pavlovLen (A := A) hS (k + 1) : ℝ)
      ≤ ((3 * B : ℕ) * Real.log 2 + (2 * B : ℕ) * Real.log (ck : ℝ)) /
          (3 * (B : ℝ) * (mk : ℝ)) := by
        rw [hm_succ]; exact div_le_div_of_nonneg_right hlog (by positivity)
    _ = Real.log 2 / (mk : ℝ) + (2 / 3 : ℝ) * (Real.log (ck : ℝ) / (mk : ℝ)) := by
        push_cast; field_simp

private lemma log_ncard_pavlovWordSet_div_le {A : Type*} [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) (k : ℕ) :
    Real.log ((pavlovWordSet (A := A) hS k).ncard : ℝ) / (pavlovLen (A := A) hS k : ℝ) ≤
      (Real.log (Nat.card A : ℝ) + 12 * Real.log 2 + 1) * (3 / 4 : ℝ) ^ k := by
  let C : ℝ := Real.log (Nat.card A : ℝ) + 12 * Real.log 2 + 1
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcardA : 1 ≤ Nat.card A := Nat.card_pos
  have hlogA_nn : 0 ≤ Real.log (Nat.card A : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hcardA)
  have hC_ge_one : 1 ≤ C := by dsimp only [C]; linarith
  have h0_eq : (pavlovWordSet (A := A) hS 0).ncard = Nat.card A := by
    rw [pavlovWordSet_zero, Set.ncard_univ]
    have : Fintype A := Fintype.ofFinite A
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      pavlovLen_zero, pow_one]
  induction k with
  | zero =>
    rw [h0_eq, pavlovLen_zero, Nat.cast_one, div_one, pow_zero, mul_one]
    change Real.log (Nat.card A : ℝ) ≤ Real.log (Nat.card A : ℝ) + 12 * Real.log 2 + 1
    linarith
  | succ k ih =>
    have hstep := log_ncard_pavlovWordSet_succ_div_le (A := A) hS k
    rcases k with _ | k'
    · rw [h0_eq, pavlovLen_zero, Nat.cast_one, div_one, div_one] at hstep
      rw [pow_one]
      change Real.log ((pavlovWordSet (A := A) hS 1).ncard : ℝ) /
          (pavlovLen (A := A) hS 1 : ℝ) ≤
        (Real.log (Nat.card A : ℝ) + 12 * Real.log 2 + 1) * (3 / 4 : ℝ)
      linarith
    · have hm_gt := (pavlovBlockMult_spec (A := A) hS k').2.1
      have hterm1 : Real.log 2 / (pavlovLen (A := A) hS (k' + 1) : ℝ) ≤
          (1 / 12 : ℝ) * (3 / 4 : ℝ) ^ (k' + 1) := by
        rcases eq_or_lt_of_le hlog2_nn with hlog2_zero | hlog2_pos
        · rw [← hlog2_zero, zero_div]; positivity
        · have h1 : Real.log 2 / (pavlovLen (A := A) hS (k' + 1) : ℝ) ≤
              Real.log 2 / (12 * Real.log 2 * (4 / 3 : ℝ) ^ (k' + 1)) :=
            div_le_div_of_nonneg_left hlog2_pos.le (by positivity) hm_gt.le
          have hinv : ((4 / 3 : ℝ) ^ (k' + 1))⁻¹ = (3 / 4 : ℝ) ^ (k' + 1) := by
            rw [← inv_pow]; norm_num
          have hne : Real.log 2 ≠ 0 := hlog2_pos.ne'
          calc Real.log 2 / (pavlovLen (A := A) hS (k' + 1) : ℝ)
              ≤ Real.log 2 / (12 * Real.log 2 * (4 / 3 : ℝ) ^ (k' + 1)) := h1
            _ = (1 / 12 : ℝ) * ((4 / 3 : ℝ) ^ (k' + 1))⁻¹ := by field_simp
            _ = (1 / 12 : ℝ) * (3 / 4 : ℝ) ^ (k' + 1) := by rw [hinv]
      have hpow34_nn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (k' + 1) := by positivity
      calc Real.log ((pavlovWordSet (A := A) hS (k' + 2)).ncard : ℝ) /
              (pavlovLen (A := A) hS (k' + 2) : ℝ)
          ≤ Real.log 2 / (pavlovLen (A := A) hS (k' + 1) : ℝ) +
              (2 / 3 : ℝ) * (Real.log ((pavlovWordSet (A := A) hS (k' + 1)).ncard : ℝ) /
                (pavlovLen (A := A) hS (k' + 1) : ℝ)) := hstep
        _ ≤ (1 / 12 : ℝ) * (3 / 4 : ℝ) ^ (k' + 1) +
              (2 / 3 : ℝ) * (C * (3 / 4 : ℝ) ^ (k' + 1)) :=
            add_le_add hterm1 (mul_le_mul_of_nonneg_left ih (by norm_num))
        _ ≤ (1 / 12 : ℝ) * C * (3 / 4 : ℝ) ^ (k' + 1) +
              (2 / 3 : ℝ) * (C * (3 / 4 : ℝ) ^ (k' + 1)) := by nlinarith
        _ = C * (3 / 4 : ℝ) ^ (k' + 2) := by rw [pow_succ]; ring

private lemma tendsto_log_nat_div_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hsqrt_inv : Tendsto (fun n : ℕ ↦ 2 * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦
        ⟨Nat.ceil (max b 0 ^ 2), fun n hn ↦ by
          have hb0 : 0 ≤ max b 0 := le_max_right b 0
          have hle : max b 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
          calc b ≤ max b 0 := le_max_left b 0
            _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq hb0).symm
            _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hle⟩
    have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt_top
    simpa only [mul_zero] using hinv.const_mul (2 : ℝ)
  refine squeeze_zero' ((eventually_ge_atTop 1).mono fun n hn ↦
      div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn)) (Nat.cast_nonneg n))
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) hsqrt_inv
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_sq : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hsq_pos
    have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      conv_lhs => rw [← hsq]
      rw [Real.log_pow]
      norm_num
    linarith
  calc Real.log (n : ℝ) / (n : ℝ)
      ≤ (2 * Real.sqrt (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hlog_sq hn_pos.le
    _ = (2 * Real.sqrt (n : ℝ)) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
        rw [Real.mul_self_sqrt hn_pos.le]
    _ = 2 * (Real.sqrt (n : ℝ))⁻¹ := by field_simp [hsq_pos.ne']

/-- Over a finite discrete nonempty alphabet `A`, the Bowen–Dinaburg topological entropy of the
two-sided shift `Dynamics.twoSidedShift A` on `pavlovSubshift hS` equals `0`. -/
theorem coverEntropy_pavlovSubshift {A : Type*} [UniformSpace A] [DiscreteUniformity A]
    [Finite A] [Nonempty A] {S : Set ℤ} (hS : Dynamics.upperBanachDensityInt S = 0) :
    Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift A)
      (pavlovSubshift (A := A) hS : Set (ℤ → A)) = 0 := by
  have hne := nonempty_pavlovSubshift (A := A) hS
  have hm_atTop : Tendsto (pavlovLen (A := A) hS) atTop atTop :=
    (strictMono_pavlovLen (A := A) hS).tendsto_atTop
  let C : ℝ := Real.log (Nat.card A : ℝ) + 12 * Real.log 2 + 1
  have hupper : Tendsto
      (fun k : ℕ ↦ Real.log (pavlovLen (A := A) hS k : ℝ) / (pavlovLen (A := A) hS k : ℝ) +
        2 * (C * (3 / 4 : ℝ) ^ k)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun k : ℕ ↦
        Real.log (pavlovLen (A := A) hS k : ℝ) / (pavlovLen (A := A) hS k : ℝ))
        atTop (𝓝 0) :=
      tendsto_log_nat_div_atTop.comp hm_atTop
    have ht2 : Tendsto (fun k : ℕ ↦ 2 * (C * (3 / 4 : ℝ) ^ k)) atTop (𝓝 0) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ))
        (by norm_num) (by norm_num)
      simpa only [mul_zero] using (hp.const_mul C).const_mul 2
    simpa only [add_zero] using ht1.add ht2
  have hsubseq : Tendsto
      (fun k : ℕ ↦ Real.log ((pavlovSubshift (A := A) hS).biComplexity
        (pavlovLen (A := A) hS k) : ℝ) / (pavlovLen (A := A) hS k : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) hupper
    · have hp_pos := (pavlovSubshift (A := A) hS).biComplexity_pos hne (pavlovLen (A := A) hS k)
      exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp_pos)) (Nat.cast_nonneg _)
    · have hp_pos := (pavlovSubshift (A := A) hS).biComplexity_pos hne (pavlovLen (A := A) hS k)
      have hp_le := biComplexity_le_of_le_blockConcatSubshift (pavlovLen_pos (A := A) hS k)
        (pavlovSubshift_le_level (A := A) hS k)
      have hm_pos : (0 : ℝ) < (pavlovLen (A := A) hS k : ℝ) :=
        Nat.cast_pos.mpr (pavlovLen_pos (A := A) hS k)
      have hck_pos : (0 : ℝ) < ((pavlovWordSet (A := A) hS k).ncard : ℝ) :=
        Nat.cast_pos.mpr (one_le_ncard_pavlovWordSet (A := A) hS k)
      have hlog_le : Real.log ((pavlovSubshift (A := A) hS).biComplexity
          (pavlovLen (A := A) hS k) : ℝ) ≤
          Real.log (pavlovLen (A := A) hS k : ℝ) +
            2 * Real.log ((pavlovWordSet (A := A) hS k).ncard : ℝ) := by
        have hcast : ((pavlovSubshift (A := A) hS).biComplexity (pavlovLen (A := A) hS k) : ℝ) ≤
            (pavlovLen (A := A) hS k : ℝ) * ((pavlovWordSet (A := A) hS k).ncard : ℝ) ^ 2 := by
          exact_mod_cast hp_le
        calc Real.log ((pavlovSubshift (A := A) hS).biComplexity (pavlovLen (A := A) hS k) : ℝ)
            ≤ Real.log ((pavlovLen (A := A) hS k : ℝ) *
                ((pavlovWordSet (A := A) hS k).ncard : ℝ) ^ 2) :=
              Real.log_le_log (Nat.cast_pos.mpr hp_pos) hcast
          _ = Real.log (pavlovLen (A := A) hS k : ℝ) +
                Real.log (((pavlovWordSet (A := A) hS k).ncard : ℝ) ^ 2) :=
              Real.log_mul hm_pos.ne' (by positivity)
          _ = Real.log (pavlovLen (A := A) hS k : ℝ) +
                2 * Real.log ((pavlovWordSet (A := A) hS k).ncard : ℝ) := by
              rw [Real.log_pow]; norm_num
      calc Real.log ((pavlovSubshift (A := A) hS).biComplexity (pavlovLen (A := A) hS k) : ℝ) /
              (pavlovLen (A := A) hS k : ℝ)
          ≤ (Real.log (pavlovLen (A := A) hS k : ℝ) +
              2 * Real.log ((pavlovWordSet (A := A) hS k).ncard : ℝ)) /
              (pavlovLen (A := A) hS k : ℝ) :=
            div_le_div_of_nonneg_right hlog_le hm_pos.le
        _ = Real.log (pavlovLen (A := A) hS k : ℝ) / (pavlovLen (A := A) hS k : ℝ) +
              2 * (Real.log ((pavlovWordSet (A := A) hS k).ncard : ℝ) /
                (pavlovLen (A := A) hS k : ℝ)) := by
            rw [add_div, mul_div_assoc]
        _ ≤ Real.log (pavlovLen (A := A) hS k : ℝ) / (pavlovLen (A := A) hS k : ℝ) +
              2 * (C * (3 / 4 : ℝ) ^ k) :=
            add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (log_ncard_pavlovWordSet_div_le (A := A) hS k)
                (by norm_num))
  exact Dynamics.coverEntropy_twoSidedShift_subshift_eq_zero_of_subseq hne hm_atTop hsubseq

/-- Over a finite discrete nonempty alphabet `A`, the Bowen–Dinaburg topological entropy of the
restricted shift homeomorphism `Dynamics.subshiftShiftHomeomorph (pavlovSubshift hS)` on
`Set.univ` with respect to `Dynamics.subshiftMetricSpace (pavlovSubshift hS)` equals `0`. -/
theorem coverEntropy_subshiftShiftHomeomorph_pavlovSubshift {A : Type*} [UniformSpace A]
    [DiscreteUniformity A] [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) :
    @Dynamics.coverEntropy (pavlovSubshift (A := A) hS)
      (Dynamics.subshiftMetricSpace (pavlovSubshift (A := A) hS)).toUniformSpace
      ⇑(Dynamics.subshiftShiftHomeomorph (pavlovSubshift (A := A) hS)) Set.univ = 0 := by
  rw [Dynamics.coverEntropy_subshiftShiftHomeomorph, coverEntropy_pavlovSubshift]

/-- Over a finite discrete nonempty alphabet `A`, the normalized logarithmic factor complexity
`Real.log ((pavlovSubshift hS).biComplexity n : ℝ) / (n : ℝ)` converges to `0` as `n → ∞`. -/
theorem tendsto_log_biComplexity_div_pavlovSubshift {A : Type*} [UniformSpace A]
    [DiscreteUniformity A] [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) :
    Tendsto
      (fun n : ℕ ↦ Real.log ((pavlovSubshift (A := A) hS).biComplexity n : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  let X := pavlovSubshift (A := A) hS
  have hne : (X : Set (ℤ → A)).Nonempty := nonempty_pavlovSubshift (A := A) hS
  have himg := Dynamics.twoSidedShift_image_subshift X
  have hmaps : MapsTo ⇑(Dynamics.twoSidedShift A) (X : Set (ℤ → A)) (X : Set (ℤ → A)) :=
    fun z hz ↦ himg ▸ mem_image_of_mem _ hz
  have hsInf_coe := (Dynamics.coverEntropy_twoSidedShift_eq_sInf hne himg).symm.trans
    (coverEntropy_pavlovSubshift (A := A) hS)
  have hsInf_zero :
      sInf ((fun n : ℕ ↦ Dynamics.twoSidedLogWordSeq (X : Set (ℤ → A)) n / (n : ℝ)) ''
        Set.Ici 1) = 0 :=
    EReal.coe_eq_zero.mp hsInf_coe
  have htend := Dynamics.tendsto_twoSidedLogWordSeq_div hne hmaps
  rw [hsInf_zero] at htend
  refine htend.congr fun n ↦ ?_
  rw [Dynamics.twoSidedLogWordSeq_apply, Dynamics.ncard_twoSidedWordSet_subshift]

/-! ### 7. Main Existence Theorems Along Sparse Sets and Sequences -/

/-- For every finite discrete nonempty alphabet `A` and every subset `S : Set ℤ` with
`Dynamics.upperBanachDensityInt S = 0`, there exists a two-sided subshift `X : Subshift A ℤ` that
is minimal, has zero topological entropy, and realizes every configuration `u : ℤ → A` upon
restriction to `S`. -/
theorem exists_minimal_zeroEntropy_subshift_unrestricted_int {A : Type*} [UniformSpace A]
    [DiscreteUniformity A] [Finite A] [Nonempty A] {S : Set ℤ}
    (hS : Dynamics.upperBanachDensityInt S = 0) :
    ∃ X : Subshift A ℤ,
      (Dynamics.subshiftShiftHomeomorph X).IsMinimal ∧
      Dynamics.IsMinimalSubset (X.restrictShift 1) Set.univ ∧
      Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift A) (X : Set (ℤ → A)) = 0 ∧
      ∀ u : ℤ → A, ∃ x ∈ X, ∀ s ∈ S, x s = u s :=
  ⟨pavlovSubshift (A := A) hS,
    isMinimal_subshiftShiftHomeomorph_pavlovSubshift (A := A) hS,
    isMinimalSubset_pavlovSubshift (A := A) hS,
    coverEntropy_pavlovSubshift (A := A) hS,
    exists_mem_pavlovSubshift_eq_on (A := A) hS⟩

/-- For every finite discrete nonempty alphabet `A` and every subset `S : Set ℕ` with
`Dynamics.upperBanachDensityNat S = 0`, there exists a two-sided subshift `X : Subshift A ℤ` that
is minimal, has zero topological entropy, and realizes every sequence `u : ℕ → A` upon restriction
to `S` embedded in `ℤ`. -/
theorem exists_minimal_zeroEntropy_subshift_unrestricted_on {A : Type*} [UniformSpace A]
    [DiscreteUniformity A] [Finite A] [Nonempty A] {S : Set ℕ}
    (hS : Dynamics.upperBanachDensityNat S = 0) :
    ∃ X : Subshift A ℤ,
      (Dynamics.subshiftShiftHomeomorph X).IsMinimal ∧
      Dynamics.IsMinimalSubset (X.restrictShift 1) Set.univ ∧
      Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift A) (X : Set (ℤ → A)) = 0 ∧
      ∀ u : ℕ → A, ∃ x ∈ X, ∀ s ∈ S, x (s : ℤ) = u s := by
  have hS_int : Dynamics.upperBanachDensityInt ((Nat.cast : ℕ → ℤ) '' S) = 0 := by
    rw [Dynamics.upperBanachDensityInt_natCast_image, hS]
  obtain ⟨X, hmin₁, hmin₂, hent, hunr⟩ :=
    exists_minimal_zeroEntropy_subshift_unrestricted_int (A := A) hS_int
  refine ⟨X, hmin₁, hmin₂, hent, fun u ↦ ?_⟩
  obtain ⟨x, hxX, hx_eq⟩ := hunr (fun z : ℤ ↦ u z.natAbs)
  refine ⟨x, hxX, fun s hs ↦ ?_⟩
  simpa only [Int.natAbs_natCast] using hx_eq (s : ℤ) ⟨s, hs, rfl⟩

/-- For every finite discrete nonempty alphabet `A` and every injective sequence `s : ℕ → ℕ` whose
range has upper Banach density `0`, there exists a two-sided subshift `X : Subshift A ℤ` that is
minimal, has zero topological entropy, and realizes every sequence `u : ℕ → A` along `n ↦ s n`. -/
theorem exists_minimal_zeroEntropy_subshift_unrestricted_seq {A : Type*} [UniformSpace A]
    [DiscreteUniformity A] [Finite A] [Nonempty A] {s : ℕ → ℕ} (hs_inj : Function.Injective s)
    (hs_dens : Dynamics.upperBanachDensityNat (Set.range s) = 0) :
    ∃ X : Subshift A ℤ,
      (Dynamics.subshiftShiftHomeomorph X).IsMinimal ∧
      Dynamics.IsMinimalSubset (X.restrictShift 1) Set.univ ∧
      Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift A) (X : Set (ℤ → A)) = 0 ∧
      ∀ u : ℕ → A, ∃ x ∈ X, ∀ n : ℕ, x (s n : ℤ) = u n := by
  classical
  obtain ⟨X, hmin₁, hmin₂, hent, hunr⟩ :=
    exists_minimal_zeroEntropy_subshift_unrestricted_on (A := A) hs_dens
  refine ⟨X, hmin₁, hmin₂, hent, fun u ↦ ?_⟩
  let v : ℕ → A := fun m ↦
    if hm : m ∈ Set.range s then u (Classical.choose hm) else Classical.arbitrary A
  obtain ⟨x, hxX, hx_eq⟩ := hunr v
  refine ⟨x, hxX, fun n ↦ ?_⟩
  have hmem : s n ∈ Set.range s := ⟨n, rfl⟩
  rw [hx_eq (s n) hmem]
  dsimp only [v]
  rw [dite_eq_left hmem]
  exact congrArg u (hs_inj (Classical.choose_spec hmem))

end Papers.arxiv_2308_08013
