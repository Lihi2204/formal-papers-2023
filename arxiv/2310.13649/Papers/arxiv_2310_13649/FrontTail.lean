module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miklos Bona, "Long increasing subsequences
   and non-algebraicity", arXiv:2310.13649v2, https://arxiv.org/abs/2310.13649v2, DOI:
   https://doi.org/10.46298/dmtcs.12539. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13649.Defs

import Mathlib.Data.Finset.Sort

/-!
# Entry Rank and Front-Tail Inequality for `Av(A_{k,k})`

Formalization of the rank definition and front-tail decomposition (`\label{firstchain}` and its
generalization to `k ≥ 3`) in Section 3 of Miklos Bona's paper *Long increasing subsequences and
non-algebraicity* (`arXiv:2310.13649`, `DMTCS` vol. 26:1, doi `10.46298/dmtcs.12539`).

## Main declarations

- `Papers.«arxiv-2310.13649».entryRank`, `Papers.«arxiv-2310.13649».entryRank_def`,
  `Papers.«arxiv-2310.13649».one_le_entryRank`,
  `Papers.«arxiv-2310.13649».entryRank_le_val_add_one`:
  length of the longest increasing subsequence ending at a given position.
- `Papers.«arxiv-2310.13649».firstchain_general`:
  two-sided front-tail inequality for `avCount (patternA k hk) n` for all `k ≥ 3` and
  `k - 2 ≤ n`.
- `Papers.«arxiv-2310.13649».firstchain`:
  Lemma `\label{firstchain}` specialized to `k = 5` and `3 ≤ n`.

## Source correspondence

Compiled source: `finallongtail_qed_right_aligned.tex`:
- Section 3.1 (lines 169-194): `entryRank`, `firstchain`.
- Section 3.2 (line 269): `firstchain_general`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2310_13649

/-- The identity permutation `1` avoids `patternA k hk` for every `k ≥ 2` and `n : ℕ`. -/
theorem one_mem_avoidsSet_patternA {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (1 : Equiv.Perm (Fin n)) ∈ avoidsSet n (patternA k hk : Set PatternPerm) := by
  rw [patternA_def, avoidsSet_appendLastBelowSet_iff]
  intro e _ j hj i
  simp only [Equiv.Perm.one_apply]
  exact (e.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))).trans_lt hj

/-- `1 ≤ avCount (patternA k hk) n` for every `k ≥ 2` and `n : ℕ`. -/
theorem one_le_avCount_patternA {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    1 ≤ avCount (patternA k hk) n := by
  rw [avCount_def, Finset.one_le_card]
  exact ⟨1, one_mem_avoidsSet_patternA hk n⟩

/-- `Fin.revPerm` avoids `PatternPerm.increasingPerm k hk` for every `k ≥ 2` and `n : ℕ`. -/
theorem revPerm_mem_avoidsFinset_increasingPerm {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin n)) ∈
      Equiv.Perm.avoidsFinset n (PatternPerm.increasingPerm k (by omega)) := by
  rw [Equiv.Perm.mem_avoidsFinset, Equiv.Perm.avoidsPattern_iff,
    Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  rintro ⟨e, hiso⟩
  have hlt : Fin.revPerm (e ⟨0, by simp; omega⟩) < Fin.revPerm (e ⟨1, by simp; omega⟩) :=
    (hiso ⟨0, by simp; omega⟩ ⟨1, by simp; omega⟩).mpr (by
      simp only [PatternPerm.perm_increasingPerm, Equiv.Perm.one_apply, Fin.lt_def]
      exact Nat.zero_lt_one)
  have he01 : e ⟨0, by simp; omega⟩ < e ⟨1, by simp; omega⟩ :=
    e.strictMono (Fin.lt_def.mpr Nat.zero_lt_one)
  exact hlt.not_gt (Fin.rev_lt_rev.mpr he01)

/-- At least one permutation of length `n` avoids `12...k` for every `k ≥ 2`. -/
private theorem one_le_card_avoidsFinset_increasingPerm {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    1 ≤ (Equiv.Perm.avoidsFinset n (PatternPerm.increasingPerm k (by omega))).card :=
  Finset.one_le_card.mpr ⟨Fin.revPerm, revPerm_mem_avoidsFinset_increasingPerm hk n⟩

/-- A map `f : Fin (increasingPerm a ha).size → α` is order-isomorphic to `12...a` iff it is
strictly monotone. -/
theorem isOrderIsomorphic_increasingPerm_iff {a : ℕ} (ha : 0 < a) {α : Type*}
    [LinearOrder α] (f : Fin (PatternPerm.increasingPerm a ha).size → α) :
    IsOrderIsomorphic f (PatternPerm.increasingPerm a ha).perm ↔ StrictMono f := by
  rw [isOrderIsomorphic_def]
  refine ⟨fun h i j hij ↦ (h i j).mpr ?_, fun hsm i j ↦ ?_⟩
  · simp only [PatternPerm.perm_increasingPerm, Equiv.Perm.one_apply]
    exact Fin.lt_def.mpr hij
  · simp only [PatternPerm.perm_increasingPerm, Equiv.Perm.one_apply]
    exact hsm.lt_iff_lt

/-- The rank of entry `ω h` in a permutation `ω : Equiv.Perm (Fin n)`: the length of a longest
strictly increasing subsequence of `ω` ending at position `h`. -/
def entryRank {n : ℕ} (ω : Equiv.Perm (Fin n)) (h : Fin n) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin n) ↦
    h ∈ S ∧ (∀ x ∈ S, x ≤ h) ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → ω x < ω y).sup Finset.card

/-- Definitional unfolding of `entryRank`. -/
theorem entryRank_def {n : ℕ} (ω : Equiv.Perm (Fin n)) (h : Fin n) :
    entryRank ω h = (Finset.univ.filter fun S : Finset (Fin n) ↦
      h ∈ S ∧ (∀ x ∈ S, x ≤ h) ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → ω x < ω y).sup Finset.card := by
  rfl

private theorem mem_rankFilter_singleton {n : ℕ} (ω : Equiv.Perm (Fin n)) (h : Fin n) :
    ({h} : Finset (Fin n)) ∈ Finset.univ.filter fun S : Finset (Fin n) ↦
      h ∈ S ∧ (∀ x ∈ S, x ≤ h) ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → ω x < ω y := by
  simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
  exact ⟨fun _ hx ↦ hx ▸ le_rfl, fun _ hx _ hy hlt ↦ absurd (hx.trans hy.symm) hlt.ne⟩

/-- Every entry in a permutation has `entryRank ω h ≥ 1`. -/
theorem one_le_entryRank {n : ℕ} (ω : Equiv.Perm (Fin n)) (h : Fin n) : 1 ≤ entryRank ω h := by
  have hle := Finset.le_sup (f := Finset.card) (mem_rankFilter_singleton ω h)
  simpa [entryRank_def] using hle

/-- The rank of `ω h` is at most `h.val + 1`. -/
theorem entryRank_le_val_add_one {n : ℕ} (ω : Equiv.Perm (Fin n)) (h : Fin n) :
    entryRank ω h ≤ h.val + 1 := by
  rw [entryRank_def]
  refine Finset.sup_le fun S hS ↦ ?_
  have hle : ∀ x ∈ S, x ≤ h := (Finset.mem_filter.mp hS).2.2.1
  have himg : S.image Fin.val ⊆ Finset.range (h.val + 1) := by
    intro a ha
    rw [Finset.mem_image] at ha
    rcases ha with ⟨x, hxS, rfl⟩
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Fin.le_def.mp (hle x hxS))
  calc S.card = (S.image Fin.val).card :=
        (Finset.card_image_of_injective S Fin.val_injective).symm
    _ ≤ (Finset.range (h.val + 1)).card := Finset.card_le_card himg
    _ = h.val + 1 := Finset.card_range _

private theorem le_entryRank_of_inc {n m : ℕ} (ω : Equiv.Perm (Fin n)) {h : Fin n}
    (hm : 1 ≤ m) (e : Fin m ↪o Fin n) (he_last : e ⟨m - 1, by omega⟩ = h)
    (he_sm : StrictMono (fun i ↦ ω (e i))) : m ≤ entryRank ω h := by
  let S : Finset (Fin n) := Finset.univ.image e
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]
  have hS_mem : S ∈ Finset.univ.filter fun T : Finset (Fin n) ↦
      h ∈ T ∧ (∀ x ∈ T, x ≤ h) ∧ ∀ x ∈ T, ∀ y ∈ T, x < y → ω x < ω y := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Finset.mem_image.mpr ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, he_last⟩, ?_, ?_⟩
    · intro x hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      rw [← he_last]
      exact e.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt r.isLt))
    · intro x hx y hy hab
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
      exact he_sm (e.lt_iff_lt.mp hab)
  have hsup := Finset.le_sup (f := Finset.card) hS_mem
  simpa [entryRank_def, hS_card] using hsup

private theorem exists_inc_of_le_entryRank {n : ℕ} (ω : Equiv.Perm (Fin n)) (h : Fin n)
    {m : ℕ} (hm : 1 ≤ m) (hle : m ≤ entryRank ω h) :
    ∃ e : Fin m ↪o Fin n, e ⟨m - 1, by omega⟩ = h ∧ StrictMono (fun i ↦ ω (e i)) := by
  let F := Finset.univ.filter fun S : Finset (Fin n) ↦
    h ∈ S ∧ (∀ x ∈ S, x ≤ h) ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → ω x < ω y
  have hFne : F.Nonempty := ⟨{h}, mem_rankFilter_singleton ω h⟩
  obtain ⟨S, hSF, hScard⟩ := Finset.exists_mem_eq_sup F hFne Finset.card
  have hS := (Finset.mem_filter.mp hSF).2
  have hmS : m ≤ S.card := by
    rw [entryRank_def] at hle
    exact hle.trans_eq hScard
  have hS_pos : 0 < S.card := Finset.Nonempty.card_pos ⟨h, hS.1⟩
  let g : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
  have hg_mem : ∀ j : Fin S.card, g j ∈ S := fun j ↦ Finset.orderEmbOfFin_mem S rfl j
  have hglast : g ⟨S.card - 1, Nat.sub_lt hS_pos one_pos⟩ = h := by
    have hh : h ∈ Set.range g := (Finset.range_orderEmbOfFin S rfl).symm ▸ hS.1
    obtain ⟨j, hj⟩ := hh
    rcases eq_or_lt_of_le (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt) :
        j ≤ ⟨S.card - 1, Nat.sub_lt hS_pos one_pos⟩) with heq | hlt
    · exact (congrArg g heq).symm.trans hj
    · have hlt_g : h < g ⟨S.card - 1, Nat.sub_lt hS_pos one_pos⟩ := hj ▸ g.strictMono hlt
      exact absurd (hS.2.1 _ (hg_mem ⟨S.card - 1, Nat.sub_lt hS_pos one_pos⟩)) hlt_g.not_ge
  let idx : Fin m → Fin S.card := fun i ↦ ⟨S.card - m + i.val, by omega⟩
  have hidx_sm : StrictMono idx := fun i j hij ↦ Fin.lt_def.mpr (by
    change S.card - m + i.val < S.card - m + j.val
    have : i.val < j.val := hij
    omega)
  let e : Fin m ↪o Fin n := (OrderEmbedding.ofStrictMono idx hidx_sm).trans g
  refine ⟨e, ?_, fun i j hij ↦ hS.2.2 _ (hg_mem _) _ (hg_mem _) (e.strictMono hij)⟩
  have hid : idx ⟨m - 1, by omega⟩ = ⟨S.card - 1, Nat.sub_lt hS_pos one_pos⟩ := Fin.ext (by
    change S.card - m + (m - 1) = S.card - 1
    omega)
  change g (idx ⟨m - 1, by omega⟩) = h
  rw [hid, hglast]

private theorem entryRank_lt_of_lt {n : ℕ} (ω : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) (hω : ω i < ω j) : entryRank ω i + 1 ≤ entryRank ω j := by
  let F := Finset.univ.filter fun S : Finset (Fin n) ↦
    i ∈ S ∧ (∀ x ∈ S, x ≤ i) ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → ω x < ω y
  have hFne : F.Nonempty := ⟨{i}, mem_rankFilter_singleton ω i⟩
  obtain ⟨S, hSF, hScard⟩ := Finset.exists_mem_eq_sup F hFne Finset.card
  have hS := (Finset.mem_filter.mp hSF).2
  have hj_nmem : j ∉ S := fun hjS ↦ (hS.2.1 j hjS).not_gt hij
  have hS' : insert j S ∈ Finset.univ.filter fun T : Finset (Fin n) ↦
      j ∈ T ∧ (∀ x ∈ T, x ≤ j) ∧ ∀ x ∈ T, ∀ y ∈ T, x < y → ω x < ω y := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Finset.mem_insert_self j S, fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact le_rfl
      · exact (hS.2.1 x hxS).trans hij.le
    · rcases Finset.mem_insert.mp hx with rfl | hxS <;>
        rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact absurd hxy (lt_irrefl _)
      · exact absurd ((hS.2.1 y hyS).trans hij.le) (not_le_of_gt hxy)
      · rcases eq_or_lt_of_le (hS.2.1 x hxS) with rfl | hxi
        · exact hω
        · exact (hS.2.2 x hxS i hS.1 hxi).trans hω
      · exact hS.2.2 x hxS y hyS hxy
  have hle_sup := Finset.le_sup (f := Finset.card) hS'
  rw [Finset.card_insert_of_notMem hj_nmem, ← entryRank_def] at hle_sup
  simpa [entryRank_def, F, hScard] using hle_sup

private theorem lt_and_entryRank_of_avoidsPatternA {k n : ℕ} (hk : 3 ≤ k)
    {ω : Equiv.Perm (Fin n)}
    (hω : ω ∈ avoidsSet n (patternA k (by omega) : Set PatternPerm))
    {i j : Fin n} (hi : k - 1 ≤ entryRank ω i) (hij : i < j) :
    ω i < ω j ∧ k - 1 ≤ entryRank ω j := by
  let q := PatternPerm.increasingPerm (k - 1) (by omega)
  have hq_sz : q.size = k - 1 := PatternPerm.size_increasingPerm (k - 1) (by omega)
  obtain ⟨e, he_last, he_sm⟩ := exists_inc_of_le_entryRank ω i (by omega) hi
  let e' : Fin q.size ↪o Fin n := (Fin.castOrderIso hq_sz).toOrderEmbedding.trans e
  rw [patternA_def, avoidsSet_appendLastBelowSet_iff] at hω
  have he_iso : IsOrderIsomorphic (fun r ↦ ω (e' r)) q.perm :=
    (isOrderIsomorphic_increasingPerm_iff (by omega) (fun r ↦ ω (e' r))).mpr
      fun _ _ hab ↦ he_sm ((Fin.castOrderIso hq_sz).strictMono hab)
  have he_eq : e' ⟨q.size - 1, Nat.sub_lt q.size_pos one_pos⟩ = i := by
    change e ⟨q.size - 1, by rw [hq_sz]; exact Nat.sub_lt (by omega) one_pos⟩ = i
    rw [show (⟨q.size - 1, _⟩ : Fin (k - 1)) = ⟨k - 1 - 1, by omega⟩ from
      Fin.ext (by dsimp; omega)]
    exact he_last
  have hlt := hω e' he_iso j (he_eq.symm ▸ hij) ⟨q.size - 1, Nat.sub_lt q.size_pos one_pos⟩
  rw [he_eq] at hlt
  have hrank : entryRank ω i + 1 ≤ entryRank ω j := entryRank_lt_of_lt ω hij hlt
  exact ⟨hlt, by omega⟩

private noncomputable def assembleFrontTail {i n : ℕ} (hin : i ≤ n)
    (T : Finset (Fin n)) (hT : T.card = n - i) (front : Equiv.Perm (Fin i)) :
    Equiv.Perm (Fin n) :=
  let hTc : Tᶜ.card = i := by rw [Finset.card_compl, Fintype.card_fin]; omega
  let f : Fin n → Fin n := fun x ↦
    if hx : x.val < i then Tᶜ.orderEmbOfFin hTc (front ⟨x.val, hx⟩)
    else T.orderEmbOfFin hT ⟨x.val - i, by omega⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x.val < i <;> by_cases hy : y.val < i
    · dsimp only [f] at hxy
      rw [dite_eq_left hx, dite_eq_left hy] at hxy
      exact Fin.ext (by
        simpa [Fin.ext_iff] using front.injective ((Tᶜ.orderEmbOfFin hTc).injective hxy))
    · have hmem1 : f x ∈ Tᶜ := by
        dsimp only [f]; rw [dite_eq_left hx]; exact Finset.orderEmbOfFin_mem _ _ _
      have hmem2 : f y ∈ T := by
        dsimp only [f]; rw [dite_eq_right hy]; exact Finset.orderEmbOfFin_mem _ _ _
      rw [hxy] at hmem1
      exact absurd hmem2 (Finset.mem_compl.mp hmem1)
    · have hmem1 : f x ∈ T := by
        dsimp only [f]; rw [dite_eq_right hx]; exact Finset.orderEmbOfFin_mem _ _ _
      have hmem2 : f y ∈ Tᶜ := by
        dsimp only [f]; rw [dite_eq_left hy]; exact Finset.orderEmbOfFin_mem _ _ _
      rw [← hxy] at hmem2
      exact absurd hmem1 (Finset.mem_compl.mp hmem2)
    · dsimp only [f] at hxy
      rw [dite_eq_right hx, dite_eq_right hy] at hxy
      have hval := congrArg Fin.val ((T.orderEmbOfFin hT).injective hxy)
      dsimp at hval
      exact Fin.ext (by omega)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)

private theorem assembleFrontTail_lt {i n : ℕ} (hin : i ≤ n)
    (T : Finset (Fin n)) (hT : T.card = n - i) (front : Equiv.Perm (Fin i))
    {x : Fin n} (hx : x.val < i) :
    assembleFrontTail hin T hT front x =
      Tᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]; omega)
        (front ⟨x.val, hx⟩) := by
  change (if h : x.val < i then _ else _) = _
  rw [dite_eq_left hx]

private theorem assembleFrontTail_ge {i n : ℕ} (hin : i ≤ n)
    (T : Finset (Fin n)) (hT : T.card = n - i) (front : Equiv.Perm (Fin i))
    {x : Fin n} (hx : i ≤ x.val) :
    assembleFrontTail hin T hT front x =
      T.orderEmbOfFin hT ⟨x.val - i, by omega⟩ := by
  change (if h : x.val < i then _ else _) = _
  rw [dite_eq_right (not_lt.mpr hx)]

private theorem assembleFrontTail_mem_avoidsSet {k i n : ℕ} (hk : 3 ≤ k)
    (hin : i ≤ n) (T : Finset (Fin n)) (hT : T.card = n - i)
    {front : Equiv.Perm (Fin i)}
    (hfront : front ∈ Equiv.Perm.avoidsFinset i (PatternPerm.increasingPerm (k - 1) (by omega))) :
    assembleFrontTail hin T hT front ∈
      avoidsSet n (patternA k (by omega) : Set PatternPerm) := by
  rw [patternA_def, avoidsSet_appendLastBelowSet_iff]
  let q := PatternPerm.increasingPerm (k - 1) (by omega)
  intro e he_iso j hj r
  set ω := assembleFrontTail hin T hT front
  have hsm_e : StrictMono (fun t ↦ ω (e t)) :=
    (isOrderIsomorphic_increasingPerm_iff (by omega) (fun t ↦ ω (e t))).mp he_iso
  let lastIdx : Fin q.size := ⟨q.size - 1, Nat.sub_lt q.size_pos one_pos⟩
  have hlast_ge : i ≤ (e lastIdx).val := by
    by_contra hlt_i
    rw [not_le] at hlt_i
    let e' : Fin q.size ↪o Fin i :=
      OrderEmbedding.ofStrictMono
        (fun t ↦ ⟨(e t).val, lt_of_le_of_lt
          (Fin.le_def.mp (e.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt t.isLt)))) hlt_i⟩)
        fun a b hab ↦ Fin.lt_def.mpr (Fin.lt_def.mp (e.strictMono hab))
    have hfront_cont : front.ContainsPattern q := by
      rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
      refine ⟨e', (isOrderIsomorphic_increasingPerm_iff (by omega) _).mpr fun a b hab ↦ ?_⟩
      have hlt_ω : ω (e a) < ω (e b) := hsm_e hab
      rw [assembleFrontTail_lt hin T hT front (e' a).isLt,
        assembleFrontTail_lt hin T hT front (e' b).isLt] at hlt_ω
      exact ((Tᶜ.orderEmbOfFin _).lt_iff_lt).mp hlt_ω
    exact absurd hfront_cont ((Equiv.Perm.avoidsPattern_iff _ _).mp
      (Equiv.Perm.mem_avoidsFinset.mp hfront))
  have hj_ge : i ≤ j.val := le_trans hlast_ge (Nat.le_of_lt (Fin.lt_def.mp hj))
  have hlt_tail : ω (e lastIdx) < ω j := by
    rw [assembleFrontTail_ge hin T hT front hlast_ge, assembleFrontTail_ge hin T hT front hj_ge]
    refine (T.orderEmbOfFin hT).strictMono (Fin.lt_def.mpr ?_)
    have hej : (e lastIdx).val < j.val := Fin.lt_def.mp hj
    dsimp; omega
  have hr_le : ω (e r) ≤ ω (e lastIdx) :=
    hsm_e.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt r.isLt))
  exact lt_of_le_of_lt hr_le hlt_tail

private theorem assembleFrontTail_inj {i n : ℕ} (hin : i ≤ n)
    {T₁ T₂ : Finset (Fin n)} {hT₁ : T₁.card = n - i} {hT₂ : T₂.card = n - i}
    {front₁ front₂ : Equiv.Perm (Fin i)}
    (heq : assembleFrontTail hin T₁ hT₁ front₁ = assembleFrontTail hin T₂ hT₂ front₂) :
    T₁ = T₂ ∧ front₁ = front₂ := by
  have himg : ∀ (T : Finset (Fin n)) (hT : T.card = n - i) (front : Equiv.Perm (Fin i)),
      Finset.univ.image (fun t : Fin (n - i) ↦
        assembleFrontTail hin T hT front ⟨i + t.val, by omega⟩) = T := by
    intro T hT front
    have hfun : (fun t : Fin (n - i) ↦
        assembleFrontTail hin T hT front ⟨i + t.val, by omega⟩) = T.orderEmbOfFin hT := by
      ext t
      rw [assembleFrontTail_ge hin T hT front (by dsimp; omega)]
      exact congrArg (fun x : Fin (n - i) ↦ (T.orderEmbOfFin hT x).val) (Fin.ext (by dsimp; omega))
    rw [hfun, Finset.image_orderEmbOfFin_univ]
  have hT_eq : T₁ = T₂ := by
    have h1 := himg T₁ hT₁ front₁
    have h2 := himg T₂ hT₂ front₂
    rw [heq] at h1
    exact h1.symm.trans h2
  subst hT_eq
  refine ⟨rfl, Equiv.ext fun x ↦ ?_⟩
  have hx := congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ ⟨x.val, by omega⟩) heq
  rw [assembleFrontTail_lt hin T₁ hT₁ front₁ x.isLt,
    assembleFrontTail_lt hin T₁ hT₂ front₂ x.isLt] at hx
  exact (T₁ᶜ.orderEmbOfFin _).injective hx

private theorem exists_assembleFrontTail_of_mem_avoids {k n : ℕ} (hk : 3 ≤ k) (hn : k - 2 ≤ n)
    {ω : Equiv.Perm (Fin n)}
    (hω : ω ∈ avoidsSet n (patternA k (by omega) : Set PatternPerm)) :
    ∃ (i : ℕ) (hi : i ∈ Finset.Icc (k - 2) n) (T : Finset (Fin n)) (hT : T.card = n - i)
      (front : Equiv.Perm (Fin i)),
      front ∈ Equiv.Perm.avoidsFinset i (PatternPerm.increasingPerm (k - 1) (by omega)) ∧
      assembleFrontTail (Finset.mem_Icc.mp hi).2 T hT front = ω := by
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ k - 1 ≤ entryRank ω j)
  let i : ℕ := if hS : S.Nonempty then (S.min' hS).val else n
  have hi_mem : i ∈ Finset.Icc (k - 2) n := by
    rw [Finset.mem_Icc]
    by_cases hS : S.Nonempty
    · have hj₀ : S.min' hS ∈ S := Finset.min'_mem S hS
      have hrank : k - 1 ≤ entryRank ω (S.min' hS) := (Finset.mem_filter.mp hj₀).2
      have hle := entryRank_le_val_add_one ω (S.min' hS)
      have hi_eq : i = (S.min' hS).val := by simp [i, hS]
      rw [hi_eq]
      exact ⟨by omega, (S.min' hS).isLt.le⟩
    · have hi_eq : i = n := by simp [i, hS]
      rw [hi_eq]; exact ⟨hn, le_rfl⟩
  have hin : i ≤ n := (Finset.mem_Icc.mp hi_mem).2
  have hfront_rank : ∀ x : Fin n, x.val < i → entryRank ω x < k - 1 := by
    intro x hx
    by_contra hge; rw [not_lt] at hge
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hge⟩
    have hS : S.Nonempty := ⟨x, hxS⟩
    have hi_eq : i = (S.min' hS).val := by simp [i, hS]
    have hmin_le : S.min' hS ≤ x := Finset.min'_le S x hxS
    rw [hi_eq] at hx
    exact (Fin.le_def.mp hmin_le).not_gt hx
  have htail_sm : ∀ x y : Fin n, i ≤ x.val → x < y → ω x < ω y := by
    intro x y hix hxy
    by_cases hS : S.Nonempty
    · have hi_eq : i = (S.min' hS).val := by simp [i, hS]
      have hj₀ : k - 1 ≤ entryRank ω (S.min' hS) :=
        (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      have hle_j₀ : S.min' hS ≤ x := Fin.le_def.mpr (hi_eq ▸ hix)
      have hrank_x : k - 1 ≤ entryRank ω x := by
        rcases eq_or_lt_of_le hle_j₀ with rfl | hlt
        · exact hj₀
        · exact (lt_and_entryRank_of_avoidsPatternA hk hω hj₀ hlt).2
      exact (lt_and_entryRank_of_avoidsPatternA hk hω hrank_x hxy).1
    · have hi_eq : i = n := by simp [i, hS]
      omega
  let tailFun : Fin (n - i) → Fin n := fun t ↦ ω ⟨i + t.val, by omega⟩
  have htail_inj : Function.Injective tailFun := fun a b hab ↦ Fin.ext (by
    have h1 := congrArg Fin.val (ω.injective hab); dsimp at h1; omega)
  let T : Finset (Fin n) := Finset.univ.image tailFun
  have hT : T.card = n - i := by rw [Finset.card_image_of_injective _ htail_inj, Finset.card_fin]
  have hTc : Tᶜ.card = i := by rw [Finset.card_compl, Fintype.card_fin]; omega
  have hfront_mem : ∀ x : Fin i, ω ⟨x.val, by omega⟩ ∈ Tᶜ := by
    intro x; rw [Finset.mem_compl, Finset.mem_image]
    rintro ⟨t, _, ht⟩
    have h1 := congrArg Fin.val (ω.injective ht); dsimp at h1; omega
  let φ : Fin i → ↥(Tᶜ) := fun x ↦ ⟨ω ⟨x.val, by omega⟩, hfront_mem x⟩
  have hφ_bij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab ↦ Fin.ext ?_, by rw [Fintype.card_fin, Fintype.card_coe, hTc]⟩
    have h1 := congrArg Fin.val (ω.injective (congrArg Subtype.val hab))
    dsimp at h1; exact h1
  let front : Equiv.Perm (Fin i) :=
    (Equiv.ofBijective φ hφ_bij).trans (Tᶜ.orderIsoOfFin hTc).toEquiv.symm
  have hfront_avoids :
      front ∈ Equiv.Perm.avoidsFinset i (PatternPerm.increasingPerm (k - 1) (by omega)) := by
    rw [Equiv.Perm.mem_avoidsFinset, Equiv.Perm.avoidsPattern_iff,
      Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
    let q := PatternPerm.increasingPerm (k - 1) (by omega)
    have hq_sz : q.size = k - 1 := PatternPerm.size_increasingPerm (k - 1) (by omega)
    rintro ⟨e, he_iso⟩
    have hsm_front : StrictMono (fun r ↦ front (e r)) :=
      (isOrderIsomorphic_increasingPerm_iff (by omega) _).mp he_iso
    let e' : Fin (k - 1) ↪o Fin i := (Fin.castOrderIso hq_sz.symm).toOrderEmbedding.trans e
    let eω : Fin (k - 1) ↪o Fin n :=
      OrderEmbedding.ofStrictMono (fun r ↦ ⟨(e' r).val, (e' r).isLt.trans_le hin⟩)
        fun a b hab ↦ Fin.lt_def.mpr (Fin.lt_def.mp (e'.strictMono hab))
    have hsm_ω : StrictMono (fun r ↦ ω (eω r)) := fun a b hab ↦ by
      have h1 : (Tᶜ.orderIsoOfFin hTc) (front (e' a)) < (Tᶜ.orderIsoOfFin hTc) (front (e' b)) :=
        (Tᶜ.orderIsoOfFin hTc).strictMono
          (hsm_front ((Fin.castOrderIso hq_sz.symm).strictMono hab))
      change ((Tᶜ.orderIsoOfFin hTc).toEquiv (front (e' a))).1 <
        ((Tᶜ.orderIsoOfFin hTc).toEquiv (front (e' b))).1 at h1
      simp only [front, Equiv.coe_trans, Function.comp_apply, Equiv.ofBijective_apply,
        Equiv.apply_symm_apply, φ] at h1
      exact h1
    let last_r : Fin (k - 1) := ⟨k - 2, by omega⟩
    have hrank_le : k - 1 ≤ entryRank ω (eω last_r) :=
      le_entryRank_of_inc ω (by omega) eω rfl hsm_ω
    have hrank_lt := hfront_rank (eω last_r) (e' last_r).isLt
    omega
  refine ⟨i, hi_mem, T, hT, front, hfront_avoids, Equiv.ext fun x ↦ ?_⟩
  by_cases hx : x.val < i
  · rw [assembleFrontTail_lt hin T hT front hx, ← Finset.coe_orderIsoOfFin_apply]
    change ((Tᶜ.orderIsoOfFin hTc).toEquiv (front ⟨x.val, hx⟩)).1 = ω x
    simp only [front, Equiv.coe_trans, Function.comp_apply, Equiv.ofBijective_apply,
      Equiv.apply_symm_apply, φ]
  · have hix : i ≤ x.val := not_lt.mp hx
    rw [assembleFrontTail_ge hin T hT front hix]
    let tailEmb : Fin (n - i) ↪o Fin n :=
      OrderEmbedding.ofStrictMono tailFun fun a b hab ↦ by
        refine htail_sm ⟨i + a.val, by omega⟩ ⟨i + b.val, by omega⟩ (by dsimp; omega) ?_
        exact Fin.lt_def.mpr (by dsimp; have : a.val < b.val := hab; omega)
    rw [← Finset.orderEmbOfFin_unique' hT (f := tailEmb)
      (fun a ↦ Finset.mem_image_of_mem tailFun (Finset.mem_univ a))]
    exact congrArg ω (Fin.ext (by dsimp [tailEmb, tailFun]; omega))

/-- **Generalized Lemma (`\label{firstchain}`)** (`k ≥ 3`, `k - 2 ≤ n`):
`(1 / (k - 1)) * ∑_{i=k-2}^n f_{i,k-1} * choose n (n - i) ≤ |Av_n(A_{k,k})| ≤ ∑_{i=k-2}^n ...`. -/
theorem firstchain_general {k n : ℕ} (hk : 3 ≤ k) (hn : k - 2 ≤ n) :
    (1 / ((k : ℝ) - 1)) *
        ∑ i ∈ Finset.Icc (k - 2) n,
          ((Equiv.Perm.avoidsFinset i
            (PatternPerm.increasingPerm (k - 1) (by omega))).card : ℝ) *
            (n.choose (n - i) : ℝ) ≤
      (avCount (patternA k (by omega)) n : ℝ) ∧
    (avCount (patternA k (by omega)) n : ℝ) ≤
      ∑ i ∈ Finset.Icc (k - 2) n,
        ((Equiv.Perm.avoidsFinset i
          (PatternPerm.increasingPerm (k - 1) (by omega))).card : ℝ) *
          (n.choose (n - i) : ℝ) := by
  let pat := PatternPerm.increasingPerm (k - 1) (by omega)
  have hpat_sz : pat.size = k - 1 := PatternPerm.size_increasingPerm (k - 1) (by omega)
  let Dom := Σ i : Finset.Icc (k - 2) n,
    {T : Finset (Fin n) // T.card = n - i.1} × Equiv.Perm.avoidsFinset i.1 pat
  let Ψ : Dom → avoidsSet n (patternA k (by omega) : Set PatternPerm) := fun d ↦
    ⟨assembleFrontTail (Finset.mem_Icc.mp d.1.2).2 d.2.1.1 d.2.1.2 d.2.2.1,
      assembleFrontTail_mem_avoidsSet hk (Finset.mem_Icc.mp d.1.2).2
        d.2.1.1 d.2.1.2 d.2.2.2⟩
  have hΨ_surj : Function.Surjective Ψ := by
    rintro ⟨ω, hω⟩
    obtain ⟨i, hi, T, hT, front, hfront, heq⟩ :=
      exists_assembleFrontTail_of_mem_avoids hk hn hω
    exact ⟨⟨⟨i, hi⟩, ⟨⟨T, hT⟩, ⟨front, hfront⟩⟩⟩, Subtype.ext heq⟩
  have hcard_dom : Fintype.card Dom =
      ∑ i ∈ Finset.Icc (k - 2) n,
        (Equiv.Perm.avoidsFinset i pat).card * n.choose (n - i) := by
    rw [Fintype.card_sigma, ← Finset.sum_coe_sort (Finset.Icc (k - 2) n)
      (fun i ↦ (Equiv.Perm.avoidsFinset i pat).card * n.choose (n - i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.card_prod, Fintype.card_coe, mul_comm]; congr 1
    let eT : {T : Finset (Fin n) // T.card = n - i.1} ≃
        Finset.powersetCard (n - i.1) (Finset.univ : Finset (Fin n)) :=
      { toFun := fun T ↦ ⟨T.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.2⟩⟩
        invFun := fun T ↦ ⟨T.1, (Finset.mem_powersetCard.mp T.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eT, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  have hupper_nat : avCount (patternA k (by omega)) n ≤ Fintype.card Dom := by
    rw [avCount_def, ← Fintype.card_coe]
    exact Fintype.card_le_of_surjective Ψ hΨ_surj
  have hfiber_le :
      ∀ ω : avoidsSet n (patternA k (by omega) : Set PatternPerm),
        (Finset.univ.filter fun d : Dom ↦ Ψ d = ω).card ≤ k - 1 := by
    intro ω
    let fib := Finset.univ.filter fun d : Dom ↦ Ψ d = ω
    let idxSet : Finset ℕ := fib.image fun d ↦ d.1.1
    have hfib_le_idx : fib.card ≤ idxSet.card := by
      refine Finset.card_le_card_of_injOn (fun d ↦ d.1.1)
        (fun d hd ↦ Finset.mem_image_of_mem _ hd) fun d₁ hd₁ d₂ hd₂ heq ↦ ?_
      have h1 : Ψ d₁ = Ψ d₂ :=
        ((Finset.mem_filter.mp hd₁).2).trans ((Finset.mem_filter.mp hd₂).2).symm
      have hperm := congrArg Subtype.val h1
      rcases d₁ with ⟨⟨i₁, hi₁⟩, ⟨⟨T₁, hT₁⟩, ⟨f₁, hf₁⟩⟩⟩
      rcases d₂ with ⟨⟨i₂, hi₂⟩, ⟨⟨T₂, hT₂⟩, ⟨f₂, hf₂⟩⟩⟩
      dsimp at heq; subst heq
      obtain ⟨rfl, rfl⟩ := assembleFrontTail_inj (Finset.mem_Icc.mp hi₁).2 hperm
      rfl
    by_cases hne : idxSet.Nonempty
    · let i₀ := idxSet.min' hne
      obtain ⟨d₀, hd₀, hi₀⟩ := Finset.mem_image.mp (Finset.min'_mem idxSet hne)
      have hω₀ :
          assembleFrontTail (Finset.mem_Icc.mp d₀.1.2).2 d₀.2.1.1 d₀.2.1.2 d₀.2.2.1 = ω.1 :=
        congrArg Subtype.val (Finset.mem_filter.mp hd₀).2
      have htail₀ : ∀ x y : Fin n, i₀ ≤ x.val → x < y → ω.1 x < ω.1 y := by
        intro x y hix hxy
        rw [← hω₀, assembleFrontTail_ge (Finset.mem_Icc.mp d₀.1.2).2 _ _ _ (hi₀.symm ▸ hix),
          assembleFrontTail_ge (Finset.mem_Icc.mp d₀.1.2).2 _ _ _
            (le_trans (hi₀.symm ▸ hix) (Nat.le_of_lt (Fin.lt_def.mp hxy)))]
        refine (d₀.2.1.1.orderEmbOfFin d₀.2.1.2).strictMono (Fin.lt_def.mpr ?_)
        have : x.val < y.val := hxy
        dsimp; omega
      have hsub : idxSet ⊆ Finset.Ico i₀ (i₀ + (k - 1)) := by
        intro i hi
        rw [Finset.mem_Ico]
        refine ⟨Finset.min'_le idxSet i hi, ?_⟩
        by_contra hge; rw [not_lt] at hge
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hi
        have hωd :
            assembleFrontTail (Finset.mem_Icc.mp d.1.2).2 d.2.1.1 d.2.1.2 d.2.2.1 = ω.1 :=
          congrArg Subtype.val (Finset.mem_filter.mp hd).2
        have hd_ge : i₀ + (k - 1) ≤ d.1.1 := hge
        have hd_le_n : d.1.1 ≤ n := (Finset.mem_Icc.mp d.1.2).2
        let e : Fin pat.size ↪o Fin d.1.1 :=
          OrderEmbedding.ofStrictMono
            (fun r ↦ ⟨i₀ + r.val,
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left (lt_of_lt_of_eq r.isLt hpat_sz) i₀) hd_ge⟩)
            fun a b hab ↦ Fin.lt_def.mpr (by dsimp; have : a.val < b.val := hab; omega)
        have hcont : d.2.2.1.ContainsPattern pat := by
          rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
          refine ⟨e, ?_⟩
          rw [isOrderIsomorphic_def]
          intro a b
          have hlt_ω : ∀ u v : Fin pat.size, u < v → d.2.2.1 (e u) < d.2.2.1 (e v) := by
            intro u v huv
            have hlt : ω.1 ⟨i₀ + u.val, (e u).isLt.trans_le hd_le_n⟩ <
                ω.1 ⟨i₀ + v.val, (e v).isLt.trans_le hd_le_n⟩ := by
              refine htail₀ _ _ (by dsimp; omega) (Fin.lt_def.mpr ?_)
              dsimp; have : u.val < v.val := huv; omega
            rw [← hωd, assembleFrontTail_lt hd_le_n _ _ _ (e u).isLt,
              assembleFrontTail_lt hd_le_n _ _ _ (e v).isLt] at hlt
            exact ((d.2.1.1ᶜ.orderEmbOfFin _).lt_iff_lt).mp hlt
          have h1 : d.2.2.1 (e a) < d.2.2.1 (e b) ↔ (a : ℕ) < (b : ℕ) :=
            ((StrictMono.lt_iff_lt (fun u v huv ↦ hlt_ω u v huv)).trans Fin.lt_def)
          have h2 : pat.perm a < pat.perm b ↔ (a : ℕ) < (b : ℕ) := by
            simp only [pat, PatternPerm.perm_increasingPerm, Equiv.Perm.one_apply]
            exact Fin.lt_def
          exact h1.trans h2.symm
        exact absurd hcont ((Equiv.Perm.avoidsPattern_iff _ _).mp
          (Equiv.Perm.mem_avoidsFinset.mp d.2.2.2))
      exact hfib_le_idx.trans ((Finset.card_le_card hsub).trans (by simp))
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.image_eq_empty] at hne
      have hfib0 : fib = ∅ := hne
      change fib.card ≤ k - 1
      rw [hfib0, Finset.card_empty]
      exact Nat.zero_le _
  have hlower_nat : Fintype.card Dom ≤ (k - 1) * avCount (patternA k (by omega)) n := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := Ψ)
      (fun _ _ ↦ Finset.mem_univ _)]
    calc ∑ ω : avoidsSet n (patternA k (by omega) : Set PatternPerm),
            (Finset.univ.filter fun d : Dom ↦ Ψ d = ω).card
        ≤ ∑ _ω : avoidsSet n (patternA k (by omega) : Set PatternPerm), (k - 1) :=
          Finset.sum_le_sum fun ω _ ↦ hfiber_le ω
      _ = (avCount (patternA k (by omega)) n) * (k - 1) := by simp [avCount_def]
      _ = (k - 1) * avCount (patternA k (by omega)) n := mul_comm _ _
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hcard_cast : (Fintype.card Dom : ℝ) = ∑ i ∈ Finset.Icc (k - 2) n,
      ((Equiv.Perm.avoidsFinset i pat).card : ℝ) * (n.choose (n - i) : ℝ) := by
    rw [hcard_dom]; push_cast; rfl
  constructor
  · have h1 : (Fintype.card Dom : ℝ) ≤
        ((k : ℝ) - 1) * (avCount (patternA k (by omega)) n : ℝ) := by
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [← hcast]
      exact_mod_cast hlower_nat
    rw [← hcard_cast, one_div]
    calc ((k : ℝ) - 1)⁻¹ * (Fintype.card Dom : ℝ)
        ≤ ((k : ℝ) - 1)⁻¹ * (((k : ℝ) - 1) * (avCount (patternA k (by omega)) n : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hk1_pos.le)
      _ = (avCount (patternA k (by omega)) n : ℝ) := inv_mul_cancel_left₀ hk1_pos.ne' _
  · rw [← hcard_cast]
    exact_mod_cast hupper_nat

/-- **Lemma (`\label{firstchain}`)** (`n ≥ 3`):
`1/4 * ∑_{i=3}^n |Av_i(1234)| * choose n (n - i) ≤ |Av_n(A_{5,5})| ≤ ∑_{i=3}^n ...`. -/
theorem firstchain {n : ℕ} (hn : 3 ≤ n) :
    (1 / 4 : ℝ) *
        ∑ i ∈ Finset.Icc 3 n,
          ((Equiv.Perm.avoidsFinset i (PatternPerm.increasingPerm 4 (by decide))).card : ℝ) *
            (n.choose (n - i) : ℝ) ≤
      (avCount (patternA 5 (by decide)) n : ℝ) ∧
    (avCount (patternA 5 (by decide)) n : ℝ) ≤
      ∑ i ∈ Finset.Icc 3 n,
        ((Equiv.Perm.avoidsFinset i (PatternPerm.increasingPerm 4 (by decide))).card : ℝ) *
          (n.choose (n - i) : ℝ) := by
  simpa [show (5 : ℝ) - 1 = 4 by norm_num] using
    firstchain_general (k := 5) (n := n) (by decide) hn

end Papers.arxiv_2310_13649
