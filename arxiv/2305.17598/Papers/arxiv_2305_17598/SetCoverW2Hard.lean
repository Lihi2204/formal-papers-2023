module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Crane, Brian Lavallee, Blair D.
   Sullivan, Nate Veldt, "Overlapping and Robust Edge-Colored Clustering in Hypergraphs",
   arXiv:2305.17598, https://arxiv.org/abs/2305.17598. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.Complexity.Problems.SetCover
import Papers.arxiv_2305_17598.SetCoverW2HardCore
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Certificate
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Kleene
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Circuit.Weft
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique.Bracket
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique.Graph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD

/-!
# Unconditional `W[2]`-hardness of `SetCover`

This module proves unconditionally under standard Lean axioms that `Cslib.Complexity.SetCover`
parameterized by the target cover size `k` is `W[2]`-hard (`SetCover_w2Hard`), by establishing
correctness of the polynomial-time fpt-reduction `W2SetCover.wcs2ToSetCover` from weighted
satisfiability of weft-2, depth-`d` circuits (`WCS 2 d`) to `SetCover`.

## Main results

* `Papers.arxiv_2305_17598.WCS_two_fptReducible_SetCover`: for every depth `d`, `WCS 2 d`
  fpt-reduces to `Cslib.Complexity.SetCover`.
* `Papers.arxiv_2305_17598.SetCover_w2Hard`: `Cslib.Complexity.SetCover` is `W[2]`-hard with
  respect to the cover-size parameter `Prod.snd`.
-/

public section

namespace Papers.arxiv_2305_17598

open Cslib Cslib.Circuits Cslib.Circuits.Boolean.Unbounded
open Cslib.Complexity Cslib.Complexity.WCS.ToClique
open W2SetCover

section Correctness

private theorem exists_strictMonoOn_enum' (T : Finset ℕ) :
    ∃ u : ℕ → ℕ, StrictMonoOn u (Set.Iio T.card) ∧
      ∀ s, s ∈ T ↔ ∃ i < T.card, u i = s := by
  classical
  let e := T.orderEmbOfFin rfl
  refine ⟨fun j ↦ if h : j < T.card then e ⟨j, h⟩ else 0, ?_, fun s ↦ ?_⟩
  · intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    simp only [hi, hj, dite_true]
    exact e.strictMono (Fin.mk_lt_mk.2 hij)
  · constructor
    · intro hs
      obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin T rfl ▸ hs : s ∈ Set.range e)
      exact ⟨i.1, i.2, by simp only [i.2, dite_true, Fin.eta]; exact hi⟩
    · rintro ⟨i, hi, rfl⟩
      simp only [hi, dite_true]
      exact Finset.orderEmbOfFin_mem T rfl _

private def selected' (n kk : ℕ) (u : ℕ → ℕ) : BitString n :=
  fun i ↦ decide (∃ j < kk, u j = i.1)

private theorem weight_selected' {n kk : ℕ} {u : ℕ → ℕ} (hu : StrictMonoOn u (Set.Iio kk))
    (hun : ∀ j < kk, u j < n) : BitString.weight (selected' n kk u) = kk := by
  classical
  have himg : (Finset.univ.filter fun i : Fin n ↦ selected' n kk u i = true).map
      Fin.valEmbedding = (Finset.range kk).image u := by
    ext s
    simp only [selected', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_image, Finset.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨i, ⟨j, hj, hji⟩, rfl⟩; exact ⟨j, hj, hji⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨u j, hun j hj⟩, ⟨j, hj, rfl⟩, rfl⟩
  have hinj : Set.InjOn u ↑(Finset.range kk) := Finset.coe_range kk ▸ hu.injOn
  rw [BitString.weight, ← Finset.card_map Fin.valEmbedding, himg,
    Finset.card_image_of_injOn hinj, Finset.card_range]

private theorem exists_eq_selected' {n k : ℕ} (x : BitString n) (hk : BitString.weight x = k) :
    ∃ u : ℕ → ℕ, StrictMonoOn u (Set.Iio k) ∧ (∀ j < k, u j < n) ∧ x = selected' n k u := by
  classical
  set T : Finset ℕ := (Finset.univ.filter fun i : Fin n ↦ x i = true).map Fin.valEmbedding
  have hmemT : ∀ s, s ∈ T ↔ ∃ h : s < n, x ⟨s, h⟩ = true := by
    intro s
    simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    refine ⟨fun ⟨i, hi, his⟩ ↦ ⟨his ▸ i.2, ?_⟩, fun ⟨h, hs⟩ ↦ ⟨⟨s, h⟩, hs, rfl⟩⟩
    have hi' : (⟨s, his ▸ i.2⟩ : Fin n) = i := Fin.ext his.symm
    rwa [hi']
  have hTcard : T.card = k := by
    rw [Finset.card_map, ← hk]; rfl
  obtain ⟨u, hu, hTu⟩ := exists_strictMonoOn_enum' T
  rw [hTcard] at hu hTu
  refine ⟨u, hu, fun j hj ↦ ((hmemT (u j)).1 ((hTu (u j)).2 ⟨j, hj, rfl⟩)).1, ?_⟩
  funext i
  simp only [selected', ← hTu, hmemT, Fin.eta, exists_prop_of_true i.2]
  cases x i <;> rfl

private theorem getD_ofFn_selected' {n kk : ℕ} (u : ℕ → ℕ) {s : ℕ} (hs : s < n) :
    (List.ofFn (selected' n kk u)).getD s false = decide (∃ j < kk, u j = s) := by
  rw [List.getD_eq_getElem _ _ (by rwa [List.length_ofFn]), List.getElem_ofFn]
  rfl

private theorem mem_zipIdx_iff {α : Type*} {l : List α} {a : α} {idx : ℕ} :
    (a, idx) ∈ l.zipIdx ↔ ∃ h : idx < l.length, l[idx]'h = a := by
  constructor
  · intro hm
    rw [List.mem_iff_getElem] at hm
    obtain ⟨i, hi, heq⟩ := hm
    simp only [List.length_zipIdx] at hi
    simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at heq
    exact ⟨heq.2 ▸ hi, heq.2 ▸ heq.1⟩
  · rintro ⟨h, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨idx, by simpa using h, by simp⟩

private theorem tag0_ne_tag1 (a b : ℕ) : tag0 a ≠ tag1 b := by unfold tag0 tag1; omega
private theorem tag0_ne_tag2 (a b : ℕ) : tag0 a ≠ tag2 b := by unfold tag0 tag2; omega
private theorem tag0_ne_tag3 (a b : ℕ) : tag0 a ≠ tag3 b := by unfold tag0 tag3; omega
private theorem tag1_ne_tag2 (a b : ℕ) : tag1 a ≠ tag2 b := by unfold tag1 tag2; omega
private theorem tag1_ne_tag3 (a b : ℕ) : tag1 a ≠ tag3 b := by unfold tag1 tag3; omega
private theorem tag2_ne_tag3 (a b : ℕ) : tag2 a ≠ tag3 b := by unfold tag2 tag3; omega

private theorem tag0_inj {a b : ℕ} (h : tag0 a = tag0 b) : a = b := by unfold tag0 at h; omega
private theorem tag1_inj {a b : ℕ} (h : tag1 a = tag1 b) : a = b := by unfold tag1 at h; omega
private theorem tag2_inj {a b : ℕ} (h : tag2 a = tag2 b) : a = b := by unfold tag2 at h; omega
private theorem tag3_inj {a b : ℕ} (h : tag3 a = tag3 b) : a = b := by unfold tag3 at h; omega

private theorem mem_certSet_tag0 {d n : ℕ} {gates : List (Op × List ℕ)} {cl₁ : List (ℕ × Bool)}
    {m : ℕ} : tag0 m ∈ certSet d n gates cl₁ ↔ m = 0 := by
  simp only [certSet, List.mem_append, List.mem_singleton, List.mem_map]
  constructor
  · rintro (h | ⟨p, -, hp⟩)
    · exact tag0_inj h
    · exact (tag0_ne_tag3 m p.2 hp.symm).elim
  · rintro rfl; exact Or.inl rfl

private theorem not_mem_certSet_tag1 {d n : ℕ} {gates : List (Op × List ℕ)}
    {cl₁ : List (ℕ × Bool)} (m : ℕ) : tag1 m ∉ certSet d n gates cl₁ := by
  simp only [certSet, List.mem_append, List.mem_singleton, List.mem_map, not_or, not_exists,
    not_and]
  exact ⟨(tag0_ne_tag1 0 m).symm, fun p _ hp ↦ tag1_ne_tag3 m p.2 hp.symm⟩

private theorem not_mem_certSet_tag2 {d n : ℕ} {gates : List (Op × List ℕ)}
    {cl₁ : List (ℕ × Bool)} (m : ℕ) : tag2 m ∉ certSet d n gates cl₁ := by
  simp only [certSet, List.mem_append, List.mem_singleton, List.mem_map, not_or, not_exists,
    not_and]
  exact ⟨(tag0_ne_tag2 0 m).symm, fun p _ hp ↦ tag2_ne_tag3 m p.2 hp.symm⟩

private theorem mem_certSet_tag3 {d n : ℕ} {gates : List (Op × List ℕ)} {cl₁ : List (ℕ × Bool)}
    {idx : ℕ} {cl₂ : List (ℕ × Bool)}
    (hidx : (cl₂, idx) ∈ (smallCerts d n gates).zipIdx) :
    tag3 idx ∈ certSet d n gates cl₁ ↔ needsRefute n gates cl₁ cl₂ = false := by
  simp only [certSet, List.mem_append, List.mem_singleton, List.mem_map, List.mem_filter]
  constructor
  · rintro (h | ⟨⟨cl', idx'⟩, ⟨hmem, hnr⟩, htag⟩)
    · exact (tag0_ne_tag3 0 idx h.symm).elim
    · have hidx_eq : idx' = idx := tag3_inj htag
      subst hidx_eq
      obtain ⟨_, heq1⟩ := mem_zipIdx_iff.1 hidx
      obtain ⟨_, heq2⟩ := mem_zipIdx_iff.1 hmem
      have hcl : cl' = cl₂ := heq2.symm.trans heq1
      subst hcl
      simpa using hnr
  · intro hnr
    exact Or.inr ⟨(cl₂, idx), ⟨hidx, by simp [hnr]⟩, rfl⟩

private theorem mem_bracketSet_tag0 {d n kk : ℕ} {gates : List (Op × List ℕ)}
    {P : List (ℕ × ℕ)} {m : ℕ} :
    tag0 m ∈ bracketSet d n kk gates P ↔
      ∃ idx, m = idx + 1 ∧ (P.map Prod.fst, idx) ∈ (indexLists d kk).zipIdx := by
  simp only [bracketSet, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (((⟨⟨I, idx⟩, ⟨hmem, hI⟩, htag⟩ | ⟨p, -, htag⟩) | ⟨t, -, htag⟩) | ⟨p, -, htag⟩)
    · exact ⟨idx, (tag0_inj htag).symm, hI ▸ hmem⟩
    · exact (tag0_ne_tag1 m _ htag.symm).elim
    · exact (tag0_ne_tag2 m _ htag.symm).elim
    · exact (tag0_ne_tag3 m _ htag.symm).elim
  · rintro ⟨idx, rfl, hmem⟩
    exact Or.inl (Or.inl (Or.inl ⟨(P.map Prod.fst, idx), ⟨hmem, rfl⟩, rfl⟩))

private theorem mem_bracketSet_tag1 {d n kk : ℕ} {gates : List (Op × List ℕ)}
    {P : List (ℕ × ℕ)} {j s : ℕ} (hj : j + 1 < kk) (hs : s < n) :
    tag1 (szudzik j s) ∈ bracketSet d n kk gates P ↔ bracketCoversMono P (j, s) = true := by
  simp only [bracketSet, List.mem_append, List.mem_map, List.mem_filter]
  constructor
  · rintro (((⟨p, -, htag⟩ | ⟨⟨j', s'⟩, ⟨_, hcov⟩, htag⟩) | ⟨t, -, htag⟩) | ⟨p, -, htag⟩)
    · exact (tag0_ne_tag1 _ _ htag).elim
    · obtain ⟨rfl, rfl⟩ := szudzik_injective (tag1_inj htag)
      exact hcov
    · exact (tag1_ne_tag2 _ _ htag.symm).elim
    · exact (tag1_ne_tag3 _ _ htag.symm).elim
  · intro hcov
    have hmem : (j, s) ∈ monoPairs n kk := by
      simp only [monoPairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
      exact ⟨j, by omega, s, hs, rfl, rfl⟩
    exact Or.inl (Or.inl (Or.inr ⟨(j, s), ⟨hmem, hcov⟩, rfl⟩))

private theorem mem_bracketSet_tag2 {d n kk : ℕ} {gates : List (Op × List ℕ)}
    {P : List (ℕ × ℕ)} {I : List ℕ} {idx j s : ℕ}
    (hI : (I, idx) ∈ (indexLists d kk).zipIdx) (hj : j ∈ I) (hs : s < n) :
    tag2 (szudzik idx (szudzik j s)) ∈ bracketSet d n kk gates P ↔
      bracketCoversAgree P ((I, idx), (j, s)) = true := by
  simp only [bracketSet, List.mem_append, List.mem_map, List.mem_filter]
  constructor
  · rintro (((⟨p, -, htag⟩ | ⟨p, -, htag⟩) | ⟨⟨⟨I', idx'⟩, ⟨j', s'⟩⟩, ⟨hmem, hcov⟩, htag⟩) |
      ⟨p, -, htag⟩)
    · exact (tag0_ne_tag2 _ _ htag).elim
    · exact (tag1_ne_tag2 _ _ htag).elim
    · obtain ⟨hidx_eq, hjs⟩ := szudzik_injective (tag2_inj htag)
      obtain ⟨hj_eq, hs_eq⟩ := szudzik_injective hjs
      subst hidx_eq; subst hj_eq; subst hs_eq
      simp only [agreeTuples, List.mem_flatMap, List.mem_map] at hmem
      obtain ⟨⟨I'', idx''⟩, hI'', _, _, _, _, heq_t⟩ := hmem
      have hIeq : I'' = I' := congrArg (fun z ↦ z.1.1) heq_t
      have hidx'' : idx'' = idx' := congrArg (fun z ↦ z.1.2) heq_t
      subst hIeq; subst hidx''
      obtain ⟨_, heq1⟩ := mem_zipIdx_iff.1 hI
      obtain ⟨_, heq2⟩ := mem_zipIdx_iff.1 hI''
      have hII : I'' = I := heq2.symm.trans heq1
      subst hII
      exact hcov
    · exact (tag2_ne_tag3 _ _ htag.symm).elim
  · intro hcov
    have hmem : ((I, idx), (j, s)) ∈ agreeTuples d n kk := by
      simp only [agreeTuples, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨(I, idx), hI, j, hj, s, hs, rfl⟩
    exact Or.inl (Or.inr ⟨((I, idx), (j, s)), ⟨hmem, hcov⟩, rfl⟩)

private theorem mem_bracketSet_tag3 {d n kk : ℕ} {gates : List (Op × List ℕ)}
    {P : List (ℕ × ℕ)} {idx : ℕ} {cl₂ : List (ℕ × Bool)}
    (hidx : (cl₂, idx) ∈ (smallCerts d n gates).zipIdx) :
    tag3 idx ∈ bracketSet d n kk gates P ↔ refutes n kk gates cl₂ P = true := by
  simp only [bracketSet, List.mem_append, List.mem_map, List.mem_filter]
  constructor
  · rintro (((⟨p, -, htag⟩ | ⟨p, -, htag⟩) | ⟨t, -, htag⟩) | ⟨⟨cl', idx'⟩, ⟨hmem, href⟩, htag⟩)
    · exact (tag0_ne_tag3 _ _ htag).elim
    · exact (tag1_ne_tag3 _ _ htag).elim
    · exact (tag2_ne_tag3 _ _ htag).elim
    · have hidx_eq : idx' = idx := tag3_inj htag
      subst hidx_eq
      obtain ⟨_, heq1⟩ := mem_zipIdx_iff.1 hidx
      obtain ⟨_, heq2⟩ := mem_zipIdx_iff.1 hmem
      have hcl : cl' = cl₂ := heq2.symm.trans heq1
      subst hcl
      exact href
  · intro href
    exact Or.inr ⟨(cl₂, idx), ⟨hidx, href⟩, rfl⟩

/-- Forward direction of `wcs2ToSetCover_mem_iff` for `k ≤ n`. -/
private theorem wcs2ToSetCover_forward {d n k o : ℕ} {gates : List (Op × List ℕ)}
    (hcode : Program.IsCodeFrom signature n 0 gates) (ho_lt : o < n + gates.length)
    (hweft : (evalCode (depthInterpretation (largeGateCost signature)) 0 (List.replicate n 0)
      gates).getD o 0 ≤ 2)
    (hdepth : (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
      gates).getD o 0 ≤ d)
    {bs : BitString n} (hweight : BitString.weight bs = k)
    (heval : (evalCode interpretation false (List.ofFn bs) gates).getD o false = true) :
    let S : SetSystem :=
      { ground := scGround d n k gates
        sets := (topCerts d n gates o).map (certSet d n gates) ++
          (selfConsistentBrackets d n k).map (bracketSet d n k gates) }
    ∃ C : Finset (Fin S.sets.length), S.IsCover C ∧ C.card ≤ 1 + (indexLists d k).length := by
  intro S
  set T := topCerts d n gates o
  set B := selfConsistentBrackets d n k
  set Ilist := indexLists d k
  set Scerts := smallCerts d n gates
  have hSsets_len : S.sets.length = T.length + B.length := by simp [S, T, B]
  obtain ⟨u, hu_mono, hu_lt, rfl⟩ := exists_eq_selected' bs hweight
  obtain ⟨cl₁, hcl₁_len, hcl₁_corr, hcl₁_chk, hcl₁_fin⟩ :=
    exists_topClaims hcode List.length_ofFn ho_lt hweft hdepth
  have hcl₁_T : cl₁ ∈ T := by
    simp only [T, topCerts, List.mem_filter, List.mem_listsUpTo, mem_claimUniverse]
    refine ⟨⟨hcl₁_len.trans (Nat.pow_le_pow_right (by decide) hdepth),
      fun p hp ↦ (hcl₁_corr p hp).1⟩, ?_⟩
    simp only [topClaimsValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨(WeftOne.getD_kleeneEval_overrideGates_eq hcode List.length_ofFn
        (fun p hp ↦ (hcl₁_corr p hp).2)
        (hcl₁_fin cl₁ (.refl _) fun p hp ↦ (hcl₁_corr p hp).2)).trans (congrArg some heval),
      fun e he ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hcl₁_chk e he
    exact ⟨⟨h1, h2⟩, h3⟩
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := List.getElem_of_mem hcl₁_T
  have hP_B : ∀ I ∈ Ilist, I.map (fun j ↦ (j, u j)) ∈ B := by
    intro I hI
    obtain ⟨hI_len, hI_lt⟩ := mem_indexLists.1 hI
    simp only [B, selfConsistentBrackets, List.mem_filter, mem_brackets]
    refine ⟨⟨by simpa using hI_len, fun p hp ↦ ?_⟩, consistent_iff.2 fun p hp q hq ↦ ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
      exact ⟨hI_lt j hj, hu_lt j (hI_lt j hj)⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
      rw [pairOk_iff]
      exact ⟨(hu_mono.injOn.eq_iff (hI_lt a ha) (hI_lt b hb)).symm,
        (hu_mono.lt_iff_lt (Set.mem_Iio.2 (hI_lt a ha)) (Set.mem_Iio.2 (hI_lt b hb))).symm⟩
  choose! idxB hidxB_lt hidxB_eq using fun I (hI : I ∈ Ilist) ↦ List.getElem_of_mem (hP_B I hI)
  classical
  let idxCert : Fin S.sets.length := ⟨i₀, by omega⟩
  let idxBr : Ilist.toFinset → Fin S.sets.length := fun I ↦
    ⟨T.length + idxB I.1, by have := hidxB_lt I.1 (List.mem_toFinset.1 I.2); omega⟩
  let C : Finset (Fin S.sets.length) := insert idxCert (Finset.univ.image idxBr)
  have hCert_mem : S.sets[idxCert] = certSet d n gates cl₁ := by
    change (T.map (certSet d n gates) ++ B.map (bracketSet d n k gates))[i₀]'(by
      simp; omega) = certSet d n gates cl₁
    rw [List.getElem_append_left (by simp [hi₀])]
    simp [hi₀_eq]
  have hBr_mem : ∀ I (hI : I ∈ Ilist),
      ∃ i ∈ C, S.sets[i] = bracketSet d n k gates (I.map fun j ↦ (j, u j)) := by
    intro I hI
    refine ⟨idxBr ⟨I, List.mem_toFinset.2 hI⟩,
      Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨I, List.mem_toFinset.2 hI⟩,
        Finset.mem_univ _, rfl⟩), ?_⟩
    have hltB := hidxB_lt I hI
    change (T.map (certSet d n gates) ++ B.map (bracketSet d n k gates))[T.length + idxB I]'(by
      simp; omega) = _
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem_map, hidxB_eq I hI]
  refine ⟨C, ?_, ?_⟩
  · intro g hg
    simp only [S, scGround, List.mem_append, List.mem_singleton, List.mem_map] at hg
    rcases hg with (((rfl | ⟨⟨I, idx⟩, hIidx, rfl⟩) | ⟨⟨j, s⟩, hjs, rfl⟩) |
      ⟨⟨⟨I, idx⟩, ⟨j, s⟩⟩, ht, rfl⟩) | ⟨⟨cl₂, idx⟩, hcl₂, rfl⟩
    · exact ⟨idxCert, Finset.mem_insert_self _ _, hCert_mem ▸ mem_certSet_tag0.2 rfl⟩
    · have hI : I ∈ Ilist := by
        obtain ⟨h1, rfl⟩ := mem_zipIdx_iff.1 hIidx; exact List.getElem_mem h1
      obtain ⟨i, hiC, hiEq⟩ := hBr_mem I hI
      refine ⟨i, hiC, hiEq ▸ mem_bracketSet_tag0.2 ⟨idx, rfl, ?_⟩⟩
      have hfst : (I.map fun j ↦ (j, u j)).map Prod.fst = I :=
        List.map_map.trans (List.map_id I)
      rwa [hfst]
    · simp only [monoPairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at hjs
      obtain ⟨j', hj', s', hs', rfl, rfl⟩ := hjs
      by_cases hus : u j' = s'
      · have hI : [j' + 1] ∈ Ilist :=
          mem_indexLists.2 ⟨by simpa using Nat.one_le_two_pow,
            by simp only [List.mem_singleton, forall_eq]; omega⟩
        obtain ⟨i, hiC, hiEq⟩ := hBr_mem [j' + 1] hI
        refine ⟨i, hiC, hiEq ▸ (mem_bracketSet_tag1 (by omega) hs').2 ?_⟩
        have hlt_u : s' < u (j' + 1) := hus ▸ hu_mono (Set.mem_Iio.2 (by omega))
          (Set.mem_Iio.2 (by omega)) (Nat.lt_succ_self j')
        simp [bracketCoversMono, hlt_u]
      · have hI : [j'] ∈ Ilist :=
          mem_indexLists.2 ⟨by simpa using Nat.one_le_two_pow,
            by simp only [List.mem_singleton, forall_eq]; omega⟩
        obtain ⟨i, hiC, hiEq⟩ := hBr_mem [j'] hI
        refine ⟨i, hiC, hiEq ▸ (mem_bracketSet_tag1 (by omega) hs').2 ?_⟩
        simp [bracketCoversMono, hus]
    · simp only [agreeTuples, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at ht
      obtain ⟨⟨I', idx'⟩, hI', j', hj', s', hs', ⟨rfl, rfl⟩, rfl, rfl⟩ := ht
      have hI_mem : I ∈ Ilist := by
        obtain ⟨h1, rfl⟩ := mem_zipIdx_iff.1 hI'; exact List.getElem_mem h1
      have hj_lt : j' < k := (mem_indexLists.1 hI_mem).2 j' hj'
      by_cases hus : u j' = s'
      · obtain ⟨i, hiC, hiEq⟩ := hBr_mem I hI_mem
        refine ⟨i, hiC, hiEq ▸ (mem_bracketSet_tag2 hI' hj' hs').2 ?_⟩
        have hfst : (I.map fun j ↦ (j, u j)).map Prod.fst = I :=
          List.map_map.trans (List.map_id I)
        have hmemP : (j', s') ∈ I.map fun j ↦ (j, u j) :=
          List.mem_map.2 ⟨j', hj', by simp [hus]⟩
        simp [bracketCoversAgree, hfst, hmemP]
      · have hIs : [j'] ∈ Ilist :=
          mem_indexLists.2 ⟨by simpa using Nat.one_le_two_pow,
            by simp only [List.mem_singleton, forall_eq]; exact hj_lt⟩
        obtain ⟨i, hiC, hiEq⟩ := hBr_mem [j'] hIs
        refine ⟨i, hiC, hiEq ▸ (mem_bracketSet_tag2 hI' hj' hs').2 ?_⟩
        simp [bracketCoversAgree, hus]
    · by_cases hnr : needsRefute n gates cl₁ cl₂ = false
      · exact ⟨idxCert, Finset.mem_insert_self _ _, hCert_mem ▸ (mem_certSet_tag3 hcl₂).2 hnr⟩
      · have hnr' : needsRefute n gates cl₁ cl₂ = true := by
          revert hnr; cases needsRefute n gates cl₁ cl₂ <;> decide
        simp only [needsRefute, List.any_eq_true, beq_iff_eq] at hnr'
        obtain ⟨e, he, hke⟩ := hnr'
        have he_val : (evalCode interpretation false (List.ofFn (selected' n k u))
            gates).getD e.1 false = e.2 :=
          WeftOne.checks_correct hcode List.length_ofFn (fun p hp ↦ (hcl₁_corr p hp).2) e he
        have hex_bad : ∃ e' ∈ cl₂.flatMap (WeftOne.claimChecks n gates),
            (evalCode interpretation false (List.ofFn (selected' n k u)) gates).getD e'.1 false
              ≠ e'.2 := by
          by_contra! hall
          have hbad := eval_of_override_eq hcode hke List.length_ofFn hall
          rw [he_val] at hbad
          cases e.2 <;> simp at hbad
        obtain ⟨e', he', he'_ne⟩ := hex_bad
        have hcl₂_mem : cl₂ ∈ Scerts := by
          obtain ⟨h1, rfl⟩ := mem_zipIdx_iff.1 hcl₂; exact List.getElem_mem h1
        have hsd : (WeftOne.smallDepths d n gates).getD e'.1 (d + 1) ≤ d := by
          simp only [Scerts, smallCerts, smallCertValid, List.mem_filter, List.all_eq_true,
            decide_eq_true_eq] at hcl₂_mem
          exact hcl₂_mem.2 e' he'
        obtain ⟨Sd, hSd_card, hSd_lt, hSd_det⟩ := WeftOne.exists_determining hcode hsd le_rfl
        obtain ⟨J, hJ_card, hJ_lt, hJ_know⟩ := exists_cover hu_mono Sd
        let I : List ℕ := J.toList
        have hI_mem : I ∈ Ilist := by
          refine mem_indexLists.2 ⟨?_, fun j hj ↦ hJ_lt j (Finset.mem_toList.1 hj)⟩
          have : I.length = J.card := Finset.length_toList J
          have : 2 * Sd.card ≤ 2 ^ (d + 1) := by
            rw [pow_succ']; exact Nat.mul_le_mul_left 2 hSd_card
          omega
        obtain ⟨i, hiC, hiEq⟩ := hBr_mem I hI_mem
        refine ⟨i, hiC, hiEq ▸ (mem_bracketSet_tag3 hcl₂).2 ?_⟩
        set P := I.map fun j ↦ (j, u j)
        have hP_corr : ∀ p ∈ P, p.1 < k ∧ p.2 = u p.1 := by
          intro p hp
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
          exact ⟨hJ_lt j (Finset.mem_toList.1 hj), rfl⟩
        have hP_cover : ∀ j ∈ J, (j, u j) ∈ P := fun j hj ↦
          List.mem_map.2 ⟨j, Finset.mem_toList.2 hj, rfl⟩
        have hagree : ∀ s ∈ Sd, (knowList n k P).getD s none =
            some ((List.ofFn (selected' n k u)).getD s false) := by
          intro s hs
          rw [getD_knowList P (hSd_lt s hs)]
          obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hJ_know P hP_cover s hs)
          rw [hb, know_sound hu_mono hP_corr hb, getD_ofFn_selected' u (hSd_lt s hs)]
        have hdet := hSd_det (List.ofFn (selected' n k u)) (knowList n k P)
          List.length_ofFn (length_knowList n k P) hagree
        have he'_neg : (evalCode interpretation false (List.ofFn (selected' n k u))
            gates).getD e'.1 false = !e'.2 := by
          revert he'_ne
          cases (evalCode interpretation false (List.ofFn (selected' n k u)) gates).getD e'.1 false
            <;> cases e'.2 <;> decide
        simp only [refutes, List.any_eq_true, beq_iff_eq]
        exact ⟨e', he', hdet.trans (congrArg some he'_neg)⟩
  · calc C.card ≤ (Finset.univ.image idxBr).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset Ilist.toFinset).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
      _ = Ilist.toFinset.card + 1 := by rw [Finset.card_univ, Fintype.card_coe]
      _ ≤ Ilist.length + 1 := Nat.add_le_add_right (List.toFinset_card_le Ilist) 1
      _ = 1 + Ilist.length := Nat.add_comm _ _

/-- Backward direction of `wcs2ToSetCover_mem_iff` for `k ≤ n`. -/
private theorem wcs2ToSetCover_backward {d n k o : ℕ} {gates : List (Op × List ℕ)}
    (hcode : Program.IsCodeFrom signature n 0 gates)
    (C : Finset (Fin ({ ground := scGround d n k gates
                        sets := (topCerts d n gates o).map (certSet d n gates) ++
                          (selfConsistentBrackets d n k).map (bracketSet d n k gates) } :
      SetSystem).sets.length))
    (hcov : ({ ground := scGround d n k gates
               sets := (topCerts d n gates o).map (certSet d n gates) ++
                 (selfConsistentBrackets d n k).map (bracketSet d n k gates) } :
      SetSystem).IsCover C) (hCcard : C.card ≤ 1 + (indexLists d k).length) :
    ∃ bs : BitString n, BitString.weight bs = k ∧
      (evalCode interpretation false (List.ofFn bs) gates).getD o false = true := by
  let T := topCerts d n gates o
  let B := selfConsistentBrackets d n k
  let Ilist := indexLists d k
  let Scerts := smallCerts d n gates
  let S : SetSystem :=
    { ground := scGround d n k gates
      sets := T.map (certSet d n gates) ++ B.map (bracketSet d n k gates) }
  have hSsets_len : S.sets.length = T.length + B.length := by simp [S, T, B]
  have h0_mem : tag0 0 ∈ S.ground := by simp [S, scGround]
  obtain ⟨i₀, hi₀C, hi₀_cov⟩ := hcov (tag0 0) h0_mem
  have hi₀_lt : i₀.1 < T.length := by
    by_contra hge
    have hi₀_bound : i₀.1 < T.length + B.length := by
      have := i₀.isLt; rwa [← hSsets_len]
    have hltB : i₀.1 - T.length < B.length := by omega
    have hget : S.sets[i₀] = bracketSet d n k gates B[i₀.1 - T.length] := by
      change (T.map (certSet d n gates) ++ B.map (bracketSet d n k gates))[i₀.1]'(by
        simp; omega) = _
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.getElem_map]
    rw [hget, mem_bracketSet_tag0] at hi₀_cov
    obtain ⟨idx, h0, -⟩ := hi₀_cov
    omega
  let cl₁ := T[i₀.1]'hi₀_lt
  have hi₀_eq : S.sets[i₀] = certSet d n gates cl₁ := by
    change (T.map (certSet d n gates) ++ B.map (bracketSet d n k gates))[i₀.1]'(by
      simp; omega) = _
    rw [List.getElem_append_left (by simp; omega)]
    simp [cl₁]
  have hslot_cov : ∀ idx (hidx : idx < Ilist.length),
      ∃ i ∈ C, ∃ (hge : T.length ≤ i.1) (hlt : i.1 - T.length < B.length),
        (B[i.1 - T.length]'hlt).map Prod.fst = Ilist[idx]'hidx := by
    intro idx hidx
    have hg : tag0 (idx + 1) ∈ S.ground := by
      simp only [S, scGround, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(Ilist[idx]'hidx, idx),
        mem_zipIdx_iff.2 ⟨hidx, rfl⟩, rfl⟩)))
    obtain ⟨i, hiC, hi_cov⟩ := hcov (tag0 (idx + 1)) hg
    by_cases hltT : i.1 < T.length
    · have hget : S.sets[i] = certSet d n gates T[i.1] := by
        change (T.map (certSet d n gates) ++ B.map (bracketSet d n k gates))[i.1]'(by
          simp; omega) = _
        rw [List.getElem_append_left (by simp; omega)]
        simp
      rw [hget, mem_certSet_tag0] at hi_cov
      omega
    · have hge : T.length ≤ i.1 := Nat.le_of_not_lt hltT
      have hi_bound : i.1 < T.length + B.length := by
        have := i.isLt; rwa [← hSsets_len]
      have hltB : i.1 - T.length < B.length := by omega
      have hget : S.sets[i] = bracketSet d n k gates B[i.1 - T.length] := by
        change (T.map (certSet d n gates) ++ B.map (bracketSet d n k gates))[i.1]'(by
          simp; omega) = _
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.getElem_map]
      rw [hget, mem_bracketSet_tag0] at hi_cov
      obtain ⟨idx', hidx_eq, hmem⟩ := hi_cov
      have : idx' = idx := by omega
      subst this
      obtain ⟨_, hIeq⟩ := mem_zipIdx_iff.1 hmem
      exact ⟨i, hiC, hge, hltB, hIeq.symm⟩
  choose! pickI hpickI_C hpickI_ge hpickI_lt hpickI_fst using hslot_cov
  classical
  let picked : Finset (Fin S.sets.length) :=
    insert i₀ (Finset.univ.image fun idx : Fin Ilist.length ↦ pickI idx.1 idx.2)
  have hpicked_sub : picked ⊆ C := by
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi'
    · exact hi₀C
    · obtain ⟨idx, -, rfl⟩ := Finset.mem_image.1 hi'
      exact hpickI_C idx.1 idx.2
  have hpickI_inj : Function.Injective (fun idx : Fin Ilist.length ↦ pickI idx.1 idx.2) := by
    intro a b hab
    have h1 := hpickI_fst a.1 a.2
    have h2 := hpickI_fst b.1 b.2
    have hfst_eq : Ilist[a.1]'a.2 = Ilist[b.1]'b.2 := by
      rw [← h1, ← h2]
      congr 1; simp [hab]
    exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_indexLists d k)).1 hfst_eq)
  have hi₀_not_mem : i₀ ∉ Finset.univ.image (fun idx : Fin Ilist.length ↦ pickI idx.1 idx.2) := by
    intro hm
    obtain ⟨idx, -, heq⟩ := Finset.mem_image.1 hm
    have := hpickI_ge idx.1 idx.2
    rw [heq] at this
    omega
  have hpicked_card : picked.card = 1 + Ilist.length := by
    rw [Finset.card_insert_of_notMem hi₀_not_mem, Finset.card_image_of_injective _ hpickI_inj,
      Finset.card_univ, Fintype.card_fin, Nat.add_comm]
  have hC_eq : C = picked :=
    (Finset.eq_of_subset_of_card_le hpicked_sub (by dsimp only [Ilist] at hpicked_card; omega)).symm
  let P_of : ∀ idx, idx < Ilist.length → List (ℕ × ℕ) :=
    fun idx hidx ↦ B[(pickI idx hidx).1 - T.length]'(hpickI_lt idx hidx)
  have hpickI_set : ∀ idx (hidx : idx < Ilist.length),
      S.sets[pickI idx hidx] = bracketSet d n k gates (P_of idx hidx) := by
    intro idx hidx
    have hge := hpickI_ge idx hidx
    have hbound : (pickI idx hidx).1 < T.length + B.length := by
      have := (pickI idx hidx).isLt; rwa [← hSsets_len]
    change (T.map (certSet d n gates) ++ B.map (bracketSet d n k gates))[(pickI idx hidx).1]'(by
      simp; omega) = _
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_map, List.getElem_map, P_of]
  have hP_of_cons : ∀ idx (hidx : idx < Ilist.length),
      consistent (P_of idx hidx) (P_of idx hidx) = true := fun idx hidx ↦
    (List.mem_filter.1 (List.getElem_mem _ : P_of idx hidx ∈ B)).2
  have hP_of_br : ∀ idx (hidx : idx < Ilist.length), P_of idx hidx ∈ brackets d n k :=
    fun idx hidx ↦ (List.mem_filter.1 (List.getElem_mem _ : P_of idx hidx ∈ B)).1
  have hsing_idx : ∀ j, j < k → ∃ idx, ∃ h : idx < Ilist.length, Ilist[idx]'h = [j] := by
    intro j hj
    have hmem : [j] ∈ Ilist :=
      mem_indexLists.2 ⟨by simpa using Nat.one_le_two_pow,
        by simp only [List.mem_singleton, forall_eq]; exact hj⟩
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
    exact ⟨idx, hidx, heq⟩
  choose! singIdx hsingIdx_lt hsingIdx_eq using hsing_idx
  have hsing_pair : ∀ j (hj : j < k),
      ∃ s < n, P_of (singIdx j) (hsingIdx_lt j hj) = [(j, s)] := by
    intro j hj
    have hfst : (P_of (singIdx j) (hsingIdx_lt j hj)).map Prod.fst = [j] :=
      (hpickI_fst (singIdx j) (hsingIdx_lt j hj)).trans (hsingIdx_eq j hj)
    cases hP : P_of (singIdx j) (hsingIdx_lt j hj) with
    | nil => simp [hP] at hfst
    | cons p rest =>
      rw [hP] at hfst
      simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at hfst
      obtain ⟨hp1, rfl⟩ := hfst
      have hbr := (mem_brackets.1 (hP_of_br (singIdx j) (hsingIdx_lt j hj))).2 p
        (by rw [hP]; exact List.mem_cons_self ..)
      exact ⟨p.2, hbr.2, by rw [← hp1]⟩
  choose! u hu_lt hu_eq using hsing_pair
  have hC_br_cases : ∀ i ∈ C, i = i₀ ∨ ∃ idx, ∃ h : idx < Ilist.length, i = pickI idx h := by
    intro i hi
    rw [hC_eq] at hi
    rcases Finset.mem_insert.1 hi with rfl | hi'
    · exact Or.inl rfl
    · obtain ⟨idx, -, rfl⟩ := Finset.mem_image.1 hi'
      exact Or.inr ⟨idx.1, idx.2, rfl⟩
  have hu_step : ∀ j, j + 1 < k → u j < u (j + 1) := by
    intro j hj
    set s := u j
    have hs_lt : s < n := hu_lt j (by omega)
    have hg : tag1 (szudzik j s) ∈ S.ground := by
      simp only [S, scGround, List.mem_append, List.mem_map]
      refine Or.inl (Or.inl (Or.inr ⟨(j, s), ?_, rfl⟩))
      simp only [monoPairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
      exact ⟨j, by omega, s, hs_lt, rfl, rfl⟩
    obtain ⟨i, hiC, hi_cov⟩ := hcov _ hg
    rcases hC_br_cases i hiC with rfl | ⟨idx, hidx, rfl⟩
    · rw [hi₀_eq] at hi_cov; exact (not_mem_certSet_tag1 _ hi_cov).elim
    · rw [hpickI_set idx hidx, mem_bracketSet_tag1 hj hs_lt] at hi_cov
      simp only [bracketCoversMono, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true] at hi_cov
      rcases hi_cov with ⟨hfst, hne⟩ | ⟨hfst, ⟨p, hp, hltp⟩⟩
      · have hIeq : Ilist[idx]'hidx = [j] := (hpickI_fst idx hidx).symm.trans hfst
        have hidx_eq : idx = singIdx j :=
          (List.Nodup.getElem_inj_iff (nodup_indexLists d k)).1
            (hIeq.trans (hsingIdx_eq j (by omega)).symm)
        subst hidx_eq
        exact (hne (hu_eq j (by omega))).elim
      · have hIeq : Ilist[idx]'hidx = [j + 1] := (hpickI_fst idx hidx).symm.trans hfst
        have hidx_eq : idx = singIdx (j + 1) :=
          (List.Nodup.getElem_inj_iff (nodup_indexLists d k)).1
            (hIeq.trans (hsingIdx_eq (j + 1) hj).symm)
        subst hidx_eq
        rw [hu_eq (j + 1) hj, List.mem_singleton] at hp
        subst hp
        exact hltp
  have hu_mono : StrictMonoOn u (Set.Iio k) := by
    intro a ha b hb hab
    simp only [Set.mem_Iio] at ha hb
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hab
    induction m with
    | zero => exact hu_step a hb
    | succ m ih => exact (ih (by omega) (by omega)).trans (hu_step (a + m + 1) hb)
  have hP_of_agree : ∀ idx (hidx : idx < Ilist.length) p, p ∈ P_of idx hidx →
      p.1 < k ∧ p.2 = u p.1 := by
    intro idx hidx p hp
    have hp_lt : p.1 < k := ((mem_brackets.1 (hP_of_br idx hidx)).2 p hp).1
    refine ⟨hp_lt, ?_⟩
    have hj_in_I : p.1 ∈ Ilist[idx]'hidx := by
      rw [← hpickI_fst idx hidx]
      exact List.mem_map.2 ⟨p, hp, rfl⟩
    set s := u p.1
    have hs_lt : s < n := hu_lt p.1 hp_lt
    have hIzip : (Ilist[idx]'hidx, idx) ∈ Ilist.zipIdx := mem_zipIdx_iff.2 ⟨hidx, rfl⟩
    have hg : tag2 (szudzik idx (szudzik p.1 s)) ∈ S.ground := by
      simp only [S, scGround, List.mem_append, List.mem_map]
      refine Or.inl (Or.inr ⟨((Ilist[idx]'hidx, idx), (p.1, s)), ?_, rfl⟩)
      simp only [agreeTuples, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨(Ilist[idx]'hidx, idx), hIzip, p.1, hj_in_I, s, hs_lt, rfl⟩
    obtain ⟨i, hiC, hi_cov⟩ := hcov _ hg
    rcases hC_br_cases i hiC with rfl | ⟨idx', hidx', rfl⟩
    · rw [hi₀_eq] at hi_cov; exact (not_mem_certSet_tag2 _ hi_cov).elim
    · rw [hpickI_set idx' hidx', mem_bracketSet_tag2 hIzip hj_in_I hs_lt] at hi_cov
      simp only [bracketCoversAgree, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not] at hi_cov
      rcases hi_cov with ⟨hfst, hne⟩ | ⟨hfst, hmemP⟩
      · have hIeq : Ilist[idx']'hidx' = [p.1] := (hpickI_fst idx' hidx').symm.trans hfst
        have hidx_eq : idx' = singIdx p.1 :=
          (List.Nodup.getElem_inj_iff (nodup_indexLists d k)).1
            (hIeq.trans (hsingIdx_eq p.1 hp_lt).symm)
        subst hidx_eq
        exact (hne (hu_eq p.1 hp_lt)).elim
      · have hIeq : Ilist[idx']'hidx' = Ilist[idx]'hidx :=
          (hpickI_fst idx' hidx').symm.trans hfst
        have hidx_eq : idx' = idx := (List.Nodup.getElem_inj_iff (nodup_indexLists d k)).1 hIeq
        subst hidx_eq
        have hok := consistent_iff.1 (hP_of_cons idx' hidx') p hp (p.1, s) hmemP
        exact ((pairOk_iff p (p.1, s)).1 hok).1.1 rfl
  let bs : BitString n := selected' n k u
  refine ⟨bs, weight_selected' hu_mono hu_lt, ?_⟩
  have hcl₁_T : cl₁ ∈ T := List.getElem_mem hi₀_lt
  have hcl₁_valid : topClaimsValid d n gates o cl₁ = true := (List.mem_filter.1 hcl₁_T).2
  simp only [topClaimsValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcl₁_valid
  refine eval_of_override_eq hcode hcl₁_valid.1 List.length_ofFn fun e he ↦ ?_
  by_contra hne
  have he_neg : (evalCode interpretation false (List.ofFn bs) gates).getD e.1 false = !e.2 := by
    revert hne
    cases (evalCode interpretation false (List.ofFn bs) gates).getD e.1 false <;>
      cases e.2 <;> decide
  obtain ⟨⟨he_lt, he_cw⟩, he_cd⟩ := hcl₁_valid.2 e he
  have he_w1 : (evalCode (depthInterpretation (largeGateCost signature)) 0
      (List.replicate n 0) gates).getD e.1 0 ≤ 1 := by
    rw [getD_cappedWefts_eq_min hcode he_lt] at he_cw; omega
  have he_dp : (evalCode (depthInterpretation (σ := signature) 1) 0
      (List.replicate n 0) gates).getD e.1 0 ≤ d := by
    rw [getD_cappedDepths_eq_min hcode he_lt] at he_cd; omega
  obtain ⟨cl₂, hcl₂_len, hcl₂_corr, hcl₂_sd, hcl₂_fin⟩ :=
    WeftOne.exists_claims hcode List.length_ofFn he_lt he_w1 he_dp
  have hcl₂_mem : cl₂ ∈ Scerts := by
    simp only [Scerts, smallCerts, smallCertValid, List.mem_filter, List.mem_listsUpTo,
      mem_claimUniverse, List.all_eq_true, decide_eq_true_eq]
    exact ⟨⟨hcl₂_len.trans (Nat.pow_le_pow_right (by decide) he_dp),
      fun p hp ↦ (hcl₂_corr p hp).1⟩, hcl₂_sd⟩
  obtain ⟨idx₂, hidx₂, hidx₂_eq⟩ := List.getElem_of_mem hcl₂_mem
  have hcl₂_zip : (cl₂, idx₂) ∈ Scerts.zipIdx := mem_zipIdx_iff.2 ⟨hidx₂, hidx₂_eq⟩
  have hg : tag3 idx₂ ∈ S.ground := by
    simp only [S, scGround, List.mem_append, List.mem_map]
    exact Or.inr ⟨(cl₂, idx₂), hcl₂_zip, rfl⟩
  obtain ⟨i, hiC, hi_cov⟩ := hcov _ hg
  rcases hC_br_cases i hiC with rfl | ⟨idx, hidx, rfl⟩
  · rw [hi₀_eq, mem_certSet_tag3 hcl₂_zip] at hi_cov
    have hke₂ := (WeftOne.getD_kleeneEval_overrideGates_eq hcode List.length_ofFn
      (fun p hp ↦ (hcl₂_corr p hp).2)
      (hcl₂_fin cl₂ (.refl _) fun p hp ↦ (hcl₂_corr p hp).2)).trans (congrArg some he_neg)
    have hnr : needsRefute n gates cl₁ cl₂ = true := by
      simp only [needsRefute, List.any_eq_true, beq_iff_eq]
      exact ⟨e, he, hke₂⟩
    rw [hnr] at hi_cov
    cases hi_cov
  · rw [hpickI_set idx hidx, mem_bracketSet_tag3 hcl₂_zip] at hi_cov
    have happrox : List.Forall₂ Approx (knowList n k (P_of idx hidx)) (List.ofFn bs) := by
      refine forall₂_knowList List.length_ofFn fun s hs b hb ↦ ?_
      rw [know_sound hu_mono (hP_of_agree idx hidx) hb, getD_ofFn_selected' u hs]
    have href_false := refutes_eq_false hcode happrox
      (WeftOne.checks_correct hcode List.length_ofFn fun p hp ↦ (hcl₂_corr p hp).2)
    rw [href_false] at hi_cov
    cases hi_cov

/-- Correctness of `wcs2ToSetCover d`. -/
private theorem wcs2ToSetCover_mem_iff (d : ℕ) (x : WCSInstance 2 d) :
    x ∈ WCS 2 d ↔ wcs2ToSetCover d x ∈ SetCover := by
  set n := x.circuit.toCircuit.1
  set c := x.circuit.toCircuit.2
  set gates := c.code.1
  set o := (c.outputs 0).toNat
  set k := x.weight
  have ho_eq : c.code.2.getD 0 0 = o := by simp [c, o, Circuit.code]
  have hcode : Program.IsCodeFrom signature n 0 gates := c.isCodeFrom_code
  have ho_lt : o < n + gates.length := c.toNat_outputs_lt 0
  have hweft : (evalCode (depthInterpretation (largeGateCost signature)) 0 (List.replicate n 0)
      gates).getD o 0 ≤ 2 := by
    have := c.weft_le_iff.1 x.circuit.weft_le 0
    simpa only [n, c, gates, o, Circuit.getD_evalCode_depthInterpretation] using this
  have hdepth : (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
      gates).getD o 0 ≤ d := by
    have := (c.wireDepthsWith_outputs_le_depthWith 1 0).trans
      (c.depthWith_one.trans_le x.circuit.depth_le)
    simpa only [n, c, gates, o, Circuit.getD_evalCode_depthInterpretation] using this
  have hred_eq : wcs2ToSetCover d x = (scSystem d n gates o k, scBound d n k) := by
    simp only [wcs2ToSetCover, n, c, gates, k, ho_eq]
  rw [hred_eq, mem_SetCover_iff]
  by_cases hkn : n < k
  · have hsys : scSystem d n gates o k = { ground := [0], sets := [] } := by
      simp [scSystem, hkn]
    have hbd : scBound d n k = 0 := by simp [scBound, hkn]
    rw [hsys, hbd]
    constructor
    · rintro ⟨bs, hw, -⟩
      have := BitString.weight_le_length bs
      omega
    · rintro ⟨C, hcov, -⟩
      obtain ⟨i, -, -⟩ := hcov 0 (List.mem_singleton_self 0)
      exact Fin.elim0 i
  · have hkn_le : k ≤ n := Nat.le_of_not_lt hkn
    have hkk : min (n + 1) k = k := Nat.min_eq_right (by omega)
    let S : SetSystem :=
      { ground := scGround d n k gates
        sets := (topCerts d n gates o).map (certSet d n gates) ++
          (selfConsistentBrackets d n k).map (bracketSet d n k gates) }
    have hsys : scSystem d n gates o k = S := by
      simp [scSystem, hkn, hkk, S]
    have hbd : scBound d n k = 1 + (indexLists d k).length := by
      simp [scBound, hkn, hkk]
    rw [hsys, hbd]
    constructor
    · rintro ⟨bs, hw, heval⟩
      rw [c.eval_eq_getD interpretation false] at heval
      exact wcs2ToSetCover_forward hcode ho_lt hweft hdepth hw heval
    · rintro ⟨C, hcov, hCcard⟩
      obtain ⟨bs, hw, heval⟩ := wcs2ToSetCover_backward hcode C hcov hCcard
      exact ⟨bs, hw, by rwa [c.eval_eq_getD interpretation false]⟩

/-- **FPT reduction from `WCS 2 d` to `SetCover`**: for every fixed depth `d`, weighted
satisfiability of weft-2, depth-`d` Boolean circuits fpt-reduces to `Cslib.Complexity.SetCover`
parameterized by the target cover size. -/
theorem WCS_two_fptReducible_SetCover (d : ℕ) :
    FPTReducible (encWCS 2 d) encSetCover WCSInstance.weight Prod.snd (WCS 2 d) SetCover :=
  FPTReducible.of_computableInPolyTime (computableInPolyTime_wcs2ToSetCover d)
    (h := fun k ↦ (k + 1) ^ 2 ^ (d + 1) + 1)
    (fun x ↦ scBound_le d x.circuit.toCircuit.1 x.weight)
    (wcs2ToSetCover_mem_iff d)

/-- **`SetCover` is `W[2]`-hard**: every problem in `W[2]` fpt-reduces to
`Cslib.Complexity.SetCover` parameterized by the target cover size `k`. -/
theorem SetCover_w2Hard : WHard 2 encSetCover Prod.snd SetCover :=
  wHard_iff.2 WCS_two_fptReducible_SetCover

end Correctness

end Papers.arxiv_2305_17598
