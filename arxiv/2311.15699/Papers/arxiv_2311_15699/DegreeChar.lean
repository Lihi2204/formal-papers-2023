module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas M. Chen,
"On the Structure of Permutation Invariant Parking", arXiv:2311.15699,
https://arxiv.org/abs/2311.15699. Original paper copyright (c) 2023 Douglas M. Chen,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2311_15699.Defs

/-!
# Degree, Characteristic, Closure, and Embedding of Invariant Parking Assortments

Section 3 of Douglas M. Chen, *"On the Structure of Permutation Invariant Parking"*
(`arXiv:2311.15699`): the sequential swap algorithm, closure of permutation-invariant parking
assortments under replacing entries with `1`, the exact image of
`Papers.arxiv_2311_15699.parkingDegree`, the prefix embedding `η` into extended car-length vectors,
one-step and multi-step prefix bounds for `Papers.arxiv_2311_15699.parkingChar`, and the
counterexample family `(1, 3, 2, 2, z_1, …, z_k)` to the converse of the necessary condition for
minimal invariance.

## Main declarations

* `Papers.arxiv_2311_15699.exists_perm_swapAlgo`: sequential swap algorithm producing a permutation
  `σ` with minimum first entry, non-decreasing entries on `{i | a i < a 0}`, fixed entries outside
  `{i | a i < a 0} ∪ {0}`, and suffix-minimum property at strictly increased indices.
* `Papers.arxiv_2311_15699.isInvariantParkingAssortment_update_one`: replacing any entry of an
  invariant parking assortment with `1` preserves permutation invariance.
* `Papers.arxiv_2311_15699.isInvariantParkingAssortment_onesAppend_tupleRemove`: removing any entry
  `w i` from `(1^{n - (d + 1)}, w)` and prepending an additional `1` preserves permutation
  invariance.
* `Papers.arxiv_2311_15699.exists_mem_invariantParkingAssortments_parkingDegree_eq_of_le`,
  `Papers.arxiv_2311_15699.image_parkingDegree_invariantParkingAssortments`: the image of
  `Papers.arxiv_2311_15699.parkingDegree` on
  `Papers.arxiv_2311_15699.invariantParkingAssortments y` is
  `Finset.Iic (Papers.arxiv_2311_15699.parkingChar y)`.
* `Papers.arxiv_2311_15699.isInvariantParkingAssortment_cons_one`,
  `Papers.arxiv_2311_15699.nondecInvariantParkingEmbedding`,
  `Papers.arxiv_2311_15699.nondecInvariantParkingEmbedding_def`,
  `Papers.arxiv_2311_15699.nondecInvariantParkingEmbedding_apply_coe`: prepending `1` preserves
  permutation invariance under `Fin.snoc y yLast` and defines an embedding
  `nondecInvariantParkingAssortments y ↪ nondecInvariantParkingAssortments (Fin.snoc y yLast)`.
* `Papers.arxiv_2311_15699.parkingChar_snoc_mem_pair`,
  `Papers.arxiv_2311_15699.parkingChar_tuplePrefix_bounds`: one-step dichotomy
  `χ(y, yLast) ∈ {χ(y), χ(y) + 1}` and iterated prefix bounds
  `χ(y|_k) ≤ χ(y) ≤ χ(y|_k) + (n - k)`.
* `Papers.arxiv_2311_15699.example_1322_not_isMinimallyInvariant`,
  `Papers.arxiv_2311_15699.singleNonOnePref_mem_invariantParkingAssortments_append_1322`,
  `Papers.arxiv_2311_15699.not_isMinimallyInvariant_append_1322`: counterexample `(1, 3, 2, 2)` and
  its arbitrary positive extensions to the converse of the necessary condition for minimal
  invariance.

## Source correspondence

* Section 1 (`\label{section: introduction}`): `\label{mainthm: degchar}` parts
  `\label{mainthm: degchar closure}`, `\label{mainthm: degchar image}`,
  `\label{mainthm: degchar embedding}`, `\label{mainthm: degchar prefix}` and iterated prefix bound.
* Section 3 (`\label{section: deg and char}`): `\label{lemma: swapalgo}` (and internal claims
  `\label{claim: indexnestsd}`, `\label{claim: indexemptyequiv}`), proofs of parts (a)–(d) of
  `\label{mainthm: degchar}`, and the remark on `y = (1, 3, 2, 2)` and its extensions.
-/

public section

namespace Papers.arxiv_2311_15699

private lemma eq_last_or_eq_castSucc {k : ℕ} (i : Fin (k + 1)) :
    i = Fin.last k ∨ ∃ i₀ : Fin k, i = i₀.castSucc :=
  Fin.lastCases (Or.inl rfl) (fun i₀ ↦ Or.inr ⟨i₀, rfl⟩) i

/-! ### Sequential swap algorithm -/

/-- Sequential swap algorithm: for any `a : Fin n → ℕ` with `0 < n`, there exists a permutation
`σ : Equiv.Perm (Fin n)` such that:
1. `a (σ 0)` is the minimum entry of `a ∘ σ`;
2. `a i ≤ a (σ i)` whenever `a i < a 0`;
3. `a (σ i) = a i` whenever `¬ a i < a 0` and `i ≠ 0`;
4. `a (σ i)` is minimal among `{a (σ j) | i ≤ j}` whenever `a i < a 0` and `a i < a (σ i)`. -/
theorem exists_perm_swapAlgo {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ j : Fin n, a (σ ⟨0, hn⟩) ≤ a (σ j)) ∧
      (∀ i : Fin n, a i < a ⟨0, hn⟩ → a i ≤ a (σ i)) ∧
      (∀ i : Fin n, ¬ a i < a ⟨0, hn⟩ → i ≠ ⟨0, hn⟩ → a (σ i) = a i) ∧
      (∀ i : Fin n, a i < a ⟨0, hn⟩ → a i < a (σ i) → ∀ j : Fin n, i ≤ j → a (σ i) ≤ a (σ j)) := by
  let z : Fin n := ⟨0, hn⟩
  suffices h : ∀ (k : ℕ) (a : Fin n → ℕ),
      (Finset.univ.filter fun i : Fin n ↦ a i < a z).card = k →
      ∃ σ : Equiv.Perm (Fin n),
        (∀ j : Fin n, a (σ z) ≤ a (σ j)) ∧
        (∀ i : Fin n, a i < a z → a i ≤ a (σ i)) ∧
        (∀ i : Fin n, ¬ a i < a z → i ≠ z → a (σ i) = a i) ∧
        (∀ i : Fin n, a i < a z → a i < a (σ i) → ∀ j : Fin n, i ≤ j → a (σ i) ≤ a (σ j)) from
    h _ a rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a hcard
    set S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a i < a z
    by_cases hS : S.Nonempty
    · set j₀ : Fin n := S.max' hS
      have hj₀_mem : j₀ ∈ S := Finset.max'_mem S hS
      have haj₀ : a j₀ < a z := (Finset.mem_filter.mp hj₀_mem).2
      have hj₀_ne : j₀ ≠ z := fun h ↦ lt_irrefl (a z) (h ▸ haj₀)
      have hge_after : ∀ r : Fin n, j₀ < r → a z ≤ a r := fun r hr ↦ by
        by_contra hlt
        exact not_le_of_gt hr (Finset.le_max' S r
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩))
      set a' : Fin n → ℕ := a ∘ Equiv.swap z j₀
      set S' : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a' i < a' z
      have ha'z : a' z = a j₀ := by simp [a']
      have ha'j₀ : a' j₀ = a z := by simp [a']
      have ha'_other : ∀ i : Fin n, i ≠ z → i ≠ j₀ → a' i = a i := fun i hiz hij₀ ↦ by
        simp [a', Equiv.swap_apply_of_ne_of_ne hiz hij₀]
      have hS'_sub : S' ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
        · have hi' : a' i < a j₀ := ha'z ▸ (Finset.mem_filter.mp hi).2
          have hiz : i ≠ z := fun h ↦ lt_irrefl (a j₀) (by rwa [h, ha'z] at hi')
          have hij₀ : i ≠ j₀ := fun h ↦ not_lt_of_gt haj₀ (by rwa [h, ha'j₀] at hi')
          rw [ha'_other i hiz hij₀] at hi'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.trans haj₀⟩
        · have hj₀_in : j₀ ∈ S' := heq ▸ hj₀_mem
          have hlt := (Finset.mem_filter.mp hj₀_in).2
          rw [ha'j₀, ha'z] at hlt
          exact lt_asymm haj₀ hlt
      have hcard_lt : S'.card < k := hcard ▸ Finset.card_lt_card hS'_sub
      obtain ⟨σ', hmin', hle', hfix', hsuf'⟩ := ih S'.card hcard_lt a' rfl
      refine ⟨Equiv.swap z j₀ * σ', ?_, ?_, ?_, ?_⟩
      · intro r
        simpa [a', Equiv.Perm.mul_apply] using hmin' r
      · intro i hi
        change a i ≤ a' (σ' i)
        by_cases hij₀ : i = j₀
        · subst hij₀
          have hnot : ¬ a' j₀ < a' z := by rw [ha'j₀, ha'z]; exact not_lt.mpr haj₀.le
          rw [hfix' j₀ hnot hj₀_ne, ha'j₀]
          exact haj₀.le
        · have hiz : i ≠ z := fun h ↦ lt_irrefl (a z) (h ▸ hi)
          rw [← ha'_other i hiz hij₀]
          by_cases hi' : a' i < a' z
          · exact hle' i hi'
          · exact (hfix' i hi' hiz).ge
      · intro i hnot hiz
        change a' (σ' i) = a i
        have hij₀ : i ≠ j₀ := fun h ↦ hnot (h ▸ haj₀)
        have hnot' : ¬ a' i < a' z := by
          rw [ha'_other i hiz hij₀, ha'z]
          exact fun hlt ↦ hnot (hlt.trans haj₀)
        rw [hfix' i hnot' hiz, ha'_other i hiz hij₀]
      · intro i hi hinc r hir
        change a' (σ' i) ≤ a' (σ' r)
        have hiz : i ≠ z := fun h ↦ lt_irrefl (a z) (h ▸ hi)
        by_cases hij₀ : i = j₀
        · subst hij₀
          have hnot_j₀ : ¬ a' j₀ < a' z := by rw [ha'j₀, ha'z]; exact not_lt.mpr haj₀.le
          rw [hfix' j₀ hnot_j₀ hj₀_ne, ha'j₀]
          rcases eq_or_lt_of_le hir with rfl | hlt
          · rw [hfix' j₀ hnot_j₀ hj₀_ne, ha'j₀]
          · have hrz : r ≠ z := by
              intro h
              have hv := congrArg Fin.val h; dsimp [z] at hv
              have : j₀.1 < r.1 := hlt; omega
            have hrj₀ : r ≠ j₀ := ne_of_gt hlt
            have har : a z ≤ a r := hge_after r hlt
            have hnot_r : ¬ a' r < a' z := by
              rw [ha'_other r hrz hrj₀, ha'z]; exact not_lt.mpr (haj₀.le.trans har)
            rw [hfix' r hnot_r hrz, ha'_other r hrz hrj₀]
            exact har
        · have hi_lt' : a' i < a' z := by
            by_contra hnot'
            have heq := hfix' i hnot' hiz
            rw [ha'_other i hiz hij₀] at heq
            exact lt_irrefl (a i) (heq ▸ hinc)
          have hinc' : a' i < a' (σ' i) := by rwa [ha'_other i hiz hij₀]
          exact hsuf' i hi_lt' hinc' r hir
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨1, fun j ↦ ?_, fun i hi ↦ ?_, fun _ _ _ ↦ rfl, fun i hi hinc ↦ ?_⟩
      · by_contra hlt
        have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩
        rw [hS] at hj; exact Finset.notMem_empty j hj
      · exact le_rfl
      · exact absurd hinc (lt_irrefl _)

/-! ### Closure under replacing entries by `1` -/

private lemma isParkingAssortment_update_of_le_suffix_iter {n : ℕ} {y q : Fin n → ℕ}
    (hy : ∀ j, 0 < y j) {q' : Fin n → ℕ} (hq' : IsParkingAssortment y q')
    (hle : ∀ i : Fin n, q i ≤ q' i) (h1 : ∀ i : Fin n, 1 ≤ q i)
    (hsuf : ∀ i : Fin n, q i < q' i → ∀ j : Fin n, i ≤ j → q' i ≤ q' j) :
    IsParkingAssortment y q := by
  suffices h : ∀ k : ℕ, k ≤ n →
      IsParkingAssortment y (fun i : Fin n ↦ if i.1 < k then q i else q' i) by
    have heq : (fun i : Fin n ↦ if i.1 < n then q i else q' i) = q := by
      ext i; simp [i.2]
    rw [← heq]; exact h n le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    simpa using hq'
  | succ k ih =>
    intro hkn
    have hklt : k < n := Nat.lt_of_succ_le hkn
    let prev : Fin n → ℕ := fun i ↦ if i.1 < k then q i else q' i
    have hprev : IsParkingAssortment y prev := ih (Nat.le_of_succ_le hkn)
    let ik : Fin n := ⟨k, hklt⟩
    have hstep : (fun i : Fin n ↦ if i.1 < k + 1 then q i else q' i) =
        Function.update prev ik (q ik) := by
      ext i
      by_cases hi : i = ik
      · subst hi; simp [ik]
      · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
        simp only [Function.update_of_ne hi, prev]
        by_cases hlt : i.1 < k
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have hnot : ¬ i.1 < k + 1 := by omega
          simp [hlt, hnot]
    rw [hstep]
    by_cases heq : q ik = q' ik
    · have hupd : Function.update prev ik (q ik) = prev := by
        ext i; by_cases hi : i = ik
        · subst hi; simp [prev, ik, heq]
        · simp [Function.update_of_ne hi]
      rwa [hupd]
    · have hlt : q ik < q' ik := lt_of_le_of_ne (hle ik) heq
      have hprev_ik : prev ik = q' ik := by simp [prev, ik]
      refine isParkingAssortment_update_of_le_suffix hy hprev (fun j hj ↦ ?_) (h1 ik)
        (hprev_ik ▸ hle ik)
      have hj_ge : ¬ j.1 < k := by
        have : k ≤ j.1 := hj
        omega
      simp only [prev, hj_ge, ↓reduceIte, hprev_ik]
      exact hsuf ik hlt j hj

private lemma isParkingAssortment_of_swapAlgo_suffix {m : ℕ} {y x p : Fin (m + 1) → ℕ}
    (hy : ∀ i, 0 < y i) (hx : IsInvariantParkingAssortment y x)
    (hp1 : ∀ i, 1 ≤ p i) {k : Fin (m + 1)} (hpk1 : p k = 1) (hk_lt_last : k < Fin.last m)
    (τ : Equiv.Perm (Fin (m + 1)))
    (hagree : ∀ j : Fin (m + 1), j ≠ k → j ≠ Fin.last m → x (τ j) = p j)
    (hple : p (Fin.last m) ≤ x (τ (Fin.last m))) :
    IsParkingAssortment y p := by
  let d : ℕ := m + 1 - k.1
  have hd_pos : 0 < d := by omega
  let idx : Fin d → Fin (m + 1) := fun t ↦ ⟨k.1 + t.1, by omega⟩
  have hidx_inj : Function.Injective idx := fun t₁ t₂ h ↦ by
    have hv := congrArg Fin.val h; dsimp [idx] at hv; exact Fin.ext (by omega)
  have hidx0 : idx ⟨0, hd_pos⟩ = k := Fin.ext (by simp [idx])
  let q : Fin d → ℕ := fun t ↦ x (τ (idx t))
  obtain ⟨ρ, hmin, hle, hfix, hsuf⟩ := exists_perm_swapAlgo hd_pos q
  let ρFun : Fin (m + 1) → Fin (m + 1) := fun j ↦
    if h : k.1 ≤ j.1 then idx (ρ ⟨j.1 - k.1, by omega⟩) else j
  have hρFun_inj : Function.Injective ρFun := by
    intro a b hab
    by_cases ha : k.1 ≤ a.1 <;> by_cases hb : k.1 ≤ b.1
    · simp only [ρFun, ha, hb, ↓reduceDIte] at hab
      have hv := congrArg Fin.val (ρ.injective (hidx_inj hab)); dsimp at hv
      exact Fin.ext (by omega)
    · simp only [ρFun, ha, hb, ↓reduceDIte] at hab
      have hv := congrArg Fin.val hab; dsimp [idx] at hv; omega
    · simp only [ρFun, ha, hb, ↓reduceDIte] at hab
      have hv := congrArg Fin.val hab; dsimp [idx] at hv; omega
    · simp only [ρFun, ha, hb, ↓reduceDIte] at hab; exact hab
  let ρFull : Equiv.Perm (Fin (m + 1)) :=
    Equiv.ofBijective ρFun (Finite.injective_iff_bijective.mp hρFun_inj)
  have hρFull_lt : ∀ j : Fin (m + 1), j.1 < k.1 → ρFull j = j := fun j hj ↦ by
    change ρFun j = j; have hnot : ¬ k.1 ≤ j.1 := not_le.mpr hj
    simp only [ρFun, hnot, ↓reduceDIte]
  have hρFull_ge : ∀ (t : Fin d), ρFull (idx t) = idx (ρ t) := fun t ↦ by
    change ρFun (idx t) = idx (ρ t)
    have hge : k.1 ≤ (idx t).1 := by dsimp [idx]; omega
    simp only [ρFun, hge, ↓reduceDIte]
    congr 1; apply congrArg ρ; exact Fin.ext (by dsimp [idx]; omega)
  let τρ : Equiv.Perm (Fin (m + 1)) := τ * ρFull
  let x' : Fin (m + 1) → ℕ := x ∘ τρ
  have hx' : IsParkingAssortment y x' := isInvariantParkingAssortment_iff.mp hx τρ
  let x1 : Fin (m + 1) → ℕ := Function.update x' k 1
  have hx1 : IsParkingAssortment y x1 := by
    refine isParkingAssortment_update_of_le_suffix hy hx' (fun j hj ↦ ?_) le_rfl (hx'.one_le k)
    have hjk : k.1 ≤ j.1 := hj
    let tj : Fin d := ⟨j.1 - k.1, by omega⟩
    have hj_eq : j = idx tj := Fin.ext (by dsimp [idx, tj]; omega)
    rw [hj_eq, ← hidx0]
    simpa [x', τρ, q, Equiv.Perm.mul_apply, hρFull_ge] using hmin tj
  let x2 : Fin (m + 1) → ℕ := Function.update p (Fin.last m) (x (τ (Fin.last m)))
  have hx1_at : ∀ (j : Fin (m + 1)), j ≠ k → ∀ (tj : Fin d),
      j = idx tj → x1 j = q (ρ tj) := fun j hjeq tj hj_eq ↦ by
    rw [show x1 j = x' j from Function.update_of_ne hjeq 1 x', hj_eq]
    simp only [x', Function.comp_apply, τρ, Equiv.Perm.mul_apply, hρFull_ge, q]
  have hx2_at : ∀ (j : Fin (m + 1)), j ≠ k → ∀ (tj : Fin d),
      j = idx tj → x2 j = q tj := fun j hjeq tj hj_eq ↦ by
    by_cases hjl : j = Fin.last m
    · subst hjl; simp [x2, q, ← hj_eq]
    · simp [x2, Function.update_of_ne hjl, q, ← hj_eq, hagree j hjeq hjl]
  have hx2 : IsParkingAssortment y x2 := by
    refine isParkingAssortment_update_of_le_suffix_iter hy hx1 ?_ ?_ ?_
    · intro j
      by_cases hjk : j.1 < k.1
      · have hne_k : j ≠ k := Fin.ne_of_lt (Fin.lt_def.mpr hjk)
        have hne_last : j ≠ Fin.last m :=
          Fin.ne_of_lt (lt_trans (Fin.lt_def.mpr hjk) hk_lt_last)
        simp only [x2, x1, Function.update_of_ne hne_last, Function.update_of_ne hne_k,
          x', Function.comp_apply, τρ, Equiv.Perm.mul_apply, hρFull_lt j hjk,
          hagree j hne_k hne_last, le_rfl]
      · by_cases hjeq : j = k
        · subst hjeq; simp [x2, x1, Function.update_of_ne (ne_of_lt hk_lt_last), hpk1]
        · let tj : Fin d := ⟨j.1 - k.1, by omega⟩
          have hj_eq : j = idx tj := Fin.ext (by dsimp [idx, tj]; omega)
          have htj_ne0 : tj ≠ ⟨0, hd_pos⟩ := fun h ↦ hjeq (by rw [hj_eq, h, hidx0])
          rw [hx1_at j hjeq tj hj_eq, hx2_at j hjeq tj hj_eq]
          by_cases hlt : q tj < q ⟨0, hd_pos⟩
          · exact hle tj hlt
          · exact (hfix tj hlt htj_ne0).ge
    · intro j
      by_cases hjl : j = Fin.last m
      · subst hjl; simp only [x2, Function.update_self]; exact hx.isParkingAssortment.one_le _
      · simp [x2, Function.update_of_ne hjl, hp1 j]
    · intro j hlt r hjr
      have hjk_gt : k.1 < j.1 := by
        by_contra hle_jk
        rcases lt_or_eq_of_le (not_lt.mp hle_jk) with hlt_jk | heq_jk
        · have hne_k : j ≠ k := Fin.ne_of_lt (Fin.lt_def.mpr hlt_jk)
          have hne_last : j ≠ Fin.last m :=
            Fin.ne_of_lt (lt_trans (Fin.lt_def.mpr hlt_jk) hk_lt_last)
          simp only [x2, x1, Function.update_of_ne hne_last, Function.update_of_ne hne_k,
            x', Function.comp_apply, τρ, Equiv.Perm.mul_apply, hρFull_lt j hlt_jk,
            hagree j hne_k hne_last] at hlt
          exact lt_irrefl _ hlt
        · have hjeq : j = k := Fin.ext heq_jk
          subst hjeq
          simp [x2, x1, Function.update_of_ne (ne_of_lt hk_lt_last), hpk1] at hlt
      have hjeq : j ≠ k := Fin.ne_of_gt (Fin.lt_def.mpr hjk_gt)
      have hreq : r ≠ k := Fin.ne_of_gt (lt_of_lt_of_le (Fin.lt_def.mpr hjk_gt) hjr)
      let tj : Fin d := ⟨j.1 - k.1, by omega⟩
      let tr : Fin d := ⟨r.1 - k.1, by omega⟩
      have hj_eq : j = idx tj := Fin.ext (by dsimp [idx, tj]; omega)
      have hr_eq : r = idx tr := Fin.ext (by dsimp [idx, tr]; omega)
      have htj_ne0 : tj ≠ ⟨0, hd_pos⟩ := fun h ↦ hjeq (by rw [hj_eq, h, hidx0])
      rw [hx1_at j hjeq tj hj_eq, hx2_at j hjeq tj hj_eq] at hlt
      rw [hx1_at j hjeq tj hj_eq, hx1_at r hreq tr hr_eq]
      have hqtj_lt : q tj < q ⟨0, hd_pos⟩ := by
        by_contra hnot; exact lt_irrefl _ ((hfix tj hnot htj_ne0) ▸ hlt)
      have hle_t : tj ≤ tr := by
        change j.1 - k.1 ≤ r.1 - k.1; have : j.1 ≤ r.1 := hjr; omega
      exact hsuf tj hqtj_lt hlt tr hle_t
  have hfin : Function.update x2 (Fin.last m) (p (Fin.last m)) = p := by
    ext j; by_cases hj : j = Fin.last m
    · subst hj; simp
    · simp [x2, Function.update_of_ne hj]
  rw [← hfin]
  refine isParkingAssortment_update_of_le_suffix hy hx2 (fun j hj ↦ ?_) (hp1 (Fin.last m)) ?_
  · rw [le_antisymm (Fin.le_last j) hj]
  · simpa [x2] using hple

/-- Replacing any entry of a permutation-invariant parking assortment with `1` preserves
permutation invariance. -/
theorem isInvariantParkingAssortment_update_one {n : ℕ} {y x : Fin n → ℕ}
    (hy : ∀ i, 0 < y i) (hx : IsInvariantParkingAssortment y x) (r : Fin n) :
    IsInvariantParkingAssortment y (Function.update x r 1) := by
  rw [isInvariantParkingAssortment_iff]
  intro σ
  cases n with
  | zero =>
    have heq : Function.update x r 1 ∘ σ = x ∘ (1 : Equiv.Perm (Fin 0)) := by ext i; exact i.elim0
    rw [heq]
    exact isInvariantParkingAssortment_iff.mp hx 1
  | succ m =>
    set p : Fin (m + 1) → ℕ := Function.update x r 1 ∘ σ
    let last : Fin (m + 1) := Fin.last m
    have hp1 : ∀ i : Fin (m + 1), 1 ≤ p i := fun i ↦ by
      by_cases h : σ i = r
      · simp [p, h]
      · simp only [p, Function.comp_apply, Function.update_of_ne h]
        exact hx.isParkingAssortment.one_le (σ i)
    by_cases hplast : p last = 1
    · let τ : Equiv.Perm (Fin (m + 1)) := σ * Equiv.swap (σ.symm r) last
      have hupd : Function.update (x ∘ τ) last 1 = p := by
        ext i
        by_cases hi : i = last
        · subst hi; simp [hplast]
        · simp only [Function.update_of_ne hi, Function.comp_apply, τ, Equiv.Perm.mul_apply]
          by_cases hir : i = σ.symm r
          · subst hir
            simp only [Equiv.swap_apply_left]
            have hne : σ last ≠ r := fun h ↦ hi (σ.injective (by simp [h]))
            have hxl : x (σ last) = 1 := by
              simpa [p, Function.update_of_ne hne] using hplast
            simp [p, hxl]
          · simp only [Equiv.swap_apply_of_ne_of_ne hir hi]
            have hne : σ i ≠ r := fun h ↦ hir (σ.injective (by simp [h]))
            simp [p, Function.update_of_ne hne]
      rw [← hupd]
      refine isParkingAssortment_update_of_le_suffix hy (isInvariantParkingAssortment_iff.mp hx τ)
        (fun j hj ↦ ?_) le_rfl ((isInvariantParkingAssortment_iff.mp hx τ).one_le last)
      rw [le_antisymm (Fin.le_last j) hj]
    · have hσlast_ne : σ last ≠ r := fun h ↦ hplast (by simp [p, h])
      have hplast_eq : p last = x (σ last) := by simp [p, Function.update_of_ne hσlast_ne]
      set S1 : Finset (Fin (m + 1)) := Finset.univ.filter fun j : Fin (m + 1) ↦ p j = 1
      have hS1_ne : S1.Nonempty := ⟨σ.symm r, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [p]⟩⟩
      set k : Fin (m + 1) := S1.max' hS1_ne
      have hpk1 : p k = 1 := (Finset.mem_filter.mp (Finset.max'_mem S1 hS1_ne)).2
      have hk_lt_last : k < last := lt_of_le_of_ne (Fin.le_last k) (fun h ↦ hplast (h ▸ hpk1))
      let τ₀ : Equiv.Perm (Fin (m + 1)) := σ * Equiv.swap (σ.symm r) k
      have hτ₀_k : x (τ₀ k) = x r := by simp [τ₀]
      have hτ₀_last : x (τ₀ last) = p last := by
        have hne1 : last ≠ σ.symm r := fun h ↦ hσlast_ne (by simp [h])
        have hne2 : last ≠ k := ne_of_gt hk_lt_last
        simp [τ₀, Equiv.swap_apply_of_ne_of_ne hne1 hne2, hplast_eq]
      have hτ₀_other : ∀ j : Fin (m + 1), j ≠ k → j ≠ last → x (τ₀ j) = p j := by
        intro j hjk _
        by_cases hjr : j = σ.symm r
        · subst hjr
          have hne_k_r : σ k ≠ r := fun h ↦ hjk (σ.injective (by simp [h]))
          have hxk1 : x (σ k) = 1 := by simpa [p, Function.update_of_ne hne_k_r] using hpk1
          simp [τ₀, p, hxk1]
        · have hne_j_r : σ j ≠ r := fun h ↦ hjr (σ.injective (by simp [h]))
          simp [τ₀, Equiv.swap_apply_of_ne_of_ne hjr hjk, p, Function.update_of_ne hne_j_r]
      rcases le_or_gt (p last) (x r) with hle_v | hlt_v
      · let τ₁ : Equiv.Perm (Fin (m + 1)) := τ₀ * Equiv.swap k last
        refine isParkingAssortment_of_swapAlgo_suffix hy hx hp1 hpk1 hk_lt_last τ₁
          (fun j hjk hjl ↦ ?_) ?_
        · simp [τ₁, last, Equiv.swap_apply_of_ne_of_ne hjk hjl, hτ₀_other j hjk hjl]
        · simpa [τ₁, last, hτ₀_k] using hle_v
      · exact isParkingAssortment_of_swapAlgo_suffix hy hx hp1 hpk1 hk_lt_last τ₀
          hτ₀_other hτ₀_last.ge

/-- Deletion-and-prepend closure: if `(1^{n - (d + 1)}, w)` is a permutation-invariant parking
assortment for positive car lengths `y`, then replacing `w i` by `1` to form
`(1^{n - d}, tupleRemove i w)` preserves permutation invariance. -/
theorem isInvariantParkingAssortment_onesAppend_tupleRemove {n d : ℕ} {y : Fin n → ℕ}
    {w : Fin (d + 1) → ℕ} (hy : ∀ j, 0 < y j) (hd : d + 1 ≤ n)
    (hx : IsInvariantParkingAssortment y (onesAppend (n - (d + 1)) w ∘ Fin.cast (by omega)))
    (i : Fin (d + 1)) :
    IsInvariantParkingAssortment y
      (onesAppend (n - d) (tupleRemove i w) ∘ Fin.cast (by omega)) := by
  let m₁ : ℕ := n - (d + 1)
  let m₂ : ℕ := n - d
  have hm₁ : m₁ + (d + 1) = n := by omega
  have hm₂ : m₂ + d = n := by omega
  let r : Fin n := Fin.cast hm₁ (Fin.natAdd m₁ i)
  have hupd : IsInvariantParkingAssortment y
      (Function.update (onesAppend m₁ w ∘ Fin.cast hm₁.symm) r 1) :=
    isInvariantParkingAssortment_update_one hy hx r
  have hnat_inj : ∀ a b : Fin (d + 1), Fin.natAdd m₁ a = Fin.natAdd m₁ b → a = b := fun a b h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.val_natAdd] at hv; exact Fin.ext (by omega)
  let f : Fin n → Fin n := fun t ↦
    if h1 : t.1 < m₁ then ⟨t.1, t.2⟩
    else if h2 : t.1 = m₁ then r
    else
      let j : Fin d := ⟨t.1 - m₂, by omega⟩
      Fin.cast hm₁ (Fin.natAdd m₁ (i.succAbove j))
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha1 : a.1 < m₁ <;> by_cases hb1 : b.1 < m₁
    · simp only [f, ha1, hb1, ↓reduceDIte] at hab; exact hab
    · simp only [f, ha1, hb1, ↓reduceDIte] at hab
      split_ifs at hab with hb2
      · have hv := congrArg Fin.val hab; dsimp [r] at hv; omega
      · have hv := congrArg Fin.val hab; dsimp at hv; omega
    · simp only [f, ha1, hb1, ↓reduceDIte] at hab
      split_ifs at hab with ha2
      · have hv := congrArg Fin.val hab; dsimp [r] at hv; omega
      · have hv := congrArg Fin.val hab; dsimp at hv; omega
    · simp only [f, ha1, hb1, ↓reduceDIte] at hab
      by_cases ha2 : a.1 = m₁ <;> by_cases hb2 : b.1 = m₁
      · exact Fin.ext (ha2.trans hb2.symm)
      · simp only [ha2, hb2, ↓reduceDIte] at hab
        have hnat : Fin.natAdd m₁ i = Fin.natAdd m₁ (i.succAbove ⟨b.1 - m₂, by omega⟩) :=
          (Fin.cast_inj hm₁).mp hab
        exact absurd (hnat_inj _ _ hnat).symm (Fin.succAbove_ne i _)
      · simp only [ha2, hb2, ↓reduceDIte] at hab
        have hnat : Fin.natAdd m₁ (i.succAbove ⟨a.1 - m₂, by omega⟩) = Fin.natAdd m₁ i :=
          (Fin.cast_inj hm₁).mp hab
        exact absurd (hnat_inj _ _ hnat) (Fin.succAbove_ne i _)
      · simp only [ha2, hb2, ↓reduceDIte] at hab
        have hnat : Fin.natAdd m₁ (i.succAbove ⟨a.1 - m₂, by omega⟩) =
            Fin.natAdd m₁ (i.succAbove ⟨b.1 - m₂, by omega⟩) :=
          (Fin.cast_inj hm₁).mp hab
        have hjeq := Fin.succAbove_right_injective (hnat_inj _ _ hnat)
        have hv := congrArg Fin.val hjeq; dsimp at hv
        exact Fin.ext (by omega)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have heq : (onesAppend m₂ (tupleRemove i w) ∘ Fin.cast hm₂.symm) =
      Function.update (onesAppend m₁ w ∘ Fin.cast hm₁.symm) r 1 ∘ σ := by
    ext t
    change onesAppend m₂ (tupleRemove i w) (Fin.cast hm₂.symm t) =
      Function.update (onesAppend m₁ w ∘ Fin.cast hm₁.symm) r 1 (f t)
    by_cases h1 : t.1 < m₁
    · have hne : f t ≠ r := by
        simp only [f, h1, ↓reduceDIte]
        intro h; have hv := congrArg Fin.val h; dsimp [r] at hv; omega
      have h1' : (Fin.cast hm₂.symm t).1 < m₂ := by simp; omega
      have h1'' : (Fin.cast hm₁.symm (f t)).1 < m₁ := by simp [f, h1]
      rw [Function.update_of_ne hne, onesAppend_apply_lt m₂ _ h1', Function.comp_apply,
        onesAppend_apply_lt m₁ _ h1'']
    · by_cases h2 : t.1 = m₁
      · have hft : f t = r := by simp [f, h2]
        have h2' : (Fin.cast hm₂.symm t).1 < m₂ := by simp; omega
        rw [hft, Function.update_self, onesAppend_apply_lt m₂ _ h2']
      · have hft : f t = Fin.cast hm₁ (Fin.natAdd m₁ (i.succAbove ⟨t.1 - m₂, by omega⟩)) := by
          simp [f, h1, h2]
        have hne : f t ≠ r := by
          rw [hft]; intro h
          exact Fin.succAbove_ne i _ (hnat_inj _ _ ((Fin.cast_inj hm₁).mp h))
        have hge : m₂ ≤ (Fin.cast hm₂.symm t).1 := by simp; omega
        have hcast_eq : Fin.cast hm₁.symm (f t) =
            Fin.natAdd m₁ (i.succAbove ⟨t.1 - m₂, by omega⟩) := by
          rw [hft]; exact Fin.ext rfl
        rw [Function.update_of_ne hne, Function.comp_apply, hcast_eq,
          onesAppend_right, onesAppend_apply_ge m₂ _ hge, tupleRemove_apply]
        rfl
  rw [heq]
  exact (isInvariantParkingAssortment_comp_equiv y _ σ).mpr hupd

/-! ### Image of the degree function -/

/-- For positive car lengths `y`, every `d ≤ parkingChar y` is attained as `parkingDegree x` for
some `x ∈ invariantParkingAssortments y`. -/
theorem exists_mem_invariantParkingAssortments_parkingDegree_eq_of_le {n : ℕ} {y : Fin n → ℕ}
    (hy : ∀ i, 0 < y i) {d : ℕ} (hd : d ≤ parkingChar y) :
    ∃ x ∈ invariantParkingAssortments y, parkingDegree x = d := by
  suffices hstep : ∀ (x : Fin n → ℕ), IsInvariantParkingAssortment y x →
      ∀ k ≤ parkingDegree x, ∃ z ∈ invariantParkingAssortments y, parkingDegree z = k by
    obtain ⟨x₀, hx₀_mem, hx₀_deg⟩ := exists_mem_invariantParkingAssortments_parkingDegree_eq hy
    exact hstep x₀ (mem_invariantParkingAssortments.mp hx₀_mem) d (hx₀_deg ▸ hd)
  intro x hx k hk
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  induction m generalizing x with
  | zero => exact ⟨x, mem_invariantParkingAssortments.mpr hx, by omega⟩
  | succ m ih =>
    have hpos : 0 < parkingDegree x := by omega
    rw [parkingDegree_def, Finset.card_pos] at hpos
    obtain ⟨r, hr⟩ := hpos
    have hupd : IsInvariantParkingAssortment y (Function.update x r 1) :=
      isInvariantParkingAssortment_update_one hy hx r
    have hdeg : parkingDegree (Function.update x r 1) = parkingDegree x - 1 := by
      rw [parkingDegree_def, parkingDegree_def]
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ Function.update x r 1 i ≠ 1) =
          (Finset.univ.filter fun i : Fin n ↦ x i ≠ 1).erase r := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hi : i = r
        · subst hi; simp
        · simp [hi]
      rw [hfilt, Finset.card_erase_of_mem hr]
    exact ih (Function.update x r 1) hupd (by omega) (by omega)

/-- The image of `Combinatorics.parkingDegree` on `Combinatorics.invariantParkingAssortments y` is
`Finset.Iic (Combinatorics.parkingChar y)` for every positive car-length vector `y`. -/
theorem image_parkingDegree_invariantParkingAssortments {n : ℕ} {y : Fin n → ℕ}
    (hy : ∀ i, 0 < y i) :
    (invariantParkingAssortments y).image parkingDegree = Finset.Iic (parkingChar y) := by
  ext d
  simp only [Finset.mem_image, Finset.mem_Iic]
  refine ⟨?_, exists_mem_invariantParkingAssortments_parkingDegree_eq_of_le hy⟩
  rintro ⟨x, hx, rfl⟩
  exact parkingDegree_le_parkingChar (mem_invariantParkingAssortments.mp hx)

/-! ### Prefix extension and embedding `η` -/

/-- Prepending `1` to an invariant parking assortment for positive car lengths `y` yields an
invariant parking assortment for `Fin.snoc y yLast` (for any `0 < yLast`). -/
theorem isInvariantParkingAssortment_cons_one {n : ℕ} {y x : Fin n → ℕ} {yLast : ℕ}
    (hy : ∀ i, 0 < y i) (hyLast : 0 < yLast) (hx : IsInvariantParkingAssortment y x) :
    IsInvariantParkingAssortment (Fin.snoc y yLast) (Fin.cons 1 x) := by
  rw [isInvariantParkingAssortment_iff]
  intro σ
  set p : Fin (n + 1) → ℕ := Fin.cons 1 x ∘ σ
  have hp_snoc : p = @Fin.snoc n (fun _ ↦ ℕ) (Fin.init p) (p (Fin.last n)) :=
    (Fin.snoc_init_self p).symm
  rw [hp_snoc]
  have hx_le_sum : ∀ j : Fin n, x j ≤ 1 + ∑ i : Fin n, y i := fun j ↦
    (hx.isParkingAssortment.le_sum j).trans (Nat.le_add_left _ 1)
  have h1_le_p : ∀ i : Fin (n + 1), 1 ≤ p i := fun i ↦ by
    cases h : σ i using Fin.cases with
    | zero => simp [p, h]
    | succ j => simp only [p, Function.comp_apply, h, Fin.cons_succ]
                exact hx.isParkingAssortment.one_le j
  cases hlast : σ (Fin.last n) using Fin.cases with
  | zero =>
    -- `p (Fin.last n) = 1`, and `Fin.init p` is a permutation of `x`.
    have hplast : p (Fin.last n) = 1 := by simp [p, hlast]
    have hsucc : ∀ j : Fin n, ∃ j' : Fin n, σ j.castSucc = j'.succ := fun j ↦ by
      cases hs : σ j.castSucc using Fin.cases with
      | zero =>
        exact absurd (σ.injective (hs.trans hlast.symm)) (Fin.castSucc_ne_last j)
      | succ j' => exact ⟨j', rfl⟩
    let τFun : Fin n → Fin n := fun j ↦ (hsucc j).choose
    have hτ_spec : ∀ j : Fin n, σ j.castSucc = (τFun j).succ := fun j ↦ (hsucc j).choose_spec
    have hτ_inj : Function.Injective τFun := fun a b hab ↦ by
      have h1 : σ a.castSucc = σ b.castSucc := by rw [hτ_spec a, hτ_spec b, hab]
      exact Fin.castSucc_injective n (σ.injective h1)
    let τ : Equiv.Perm (Fin n) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
    have hinit : Fin.init p = x ∘ τ := by
      ext j
      change (@Fin.cons n (fun _ ↦ ℕ) 1 x) (σ j.castSucc) = x (τFun j)
      rw [hτ_spec j, Fin.cons_succ]
    rw [isParkingAssortment_snoc_iff hy hyLast
      (hinit ▸ isInvariantParkingAssortment_iff.mp hx τ) (h1_le_p _), hplast]
    exact Nat.le_add_right 1 _
  | succ r =>
    -- `p (Fin.last n) = x r`, and `Fin.init p` is a permutation of `Function.update x r 1`.
    have hplast : p (Fin.last n) = x r := by simp [p, hlast]
    let τFun : Fin n → Fin n := fun j ↦
      Fin.cases r id (σ j.castSucc)
    have hτ_inj : Function.Injective τFun := by
      intro a b hab
      cases ha : σ a.castSucc using Fin.cases with
      | zero =>
        cases hb : σ b.castSucc using Fin.cases with
        | zero => exact Fin.castSucc_injective n (σ.injective (ha.trans hb.symm))
        | succ b' =>
          simp only [τFun, ha, hb, Fin.cases_zero, Fin.cases_succ, id_eq] at hab
          exact absurd (σ.injective (hb.trans (hab ▸ hlast.symm))) (Fin.castSucc_ne_last b)
      | succ a' =>
        cases hb : σ b.castSucc using Fin.cases with
        | zero =>
          simp only [τFun, ha, hb, Fin.cases_zero, Fin.cases_succ, id_eq] at hab
          exact absurd (σ.injective (ha.trans (hab.symm ▸ hlast.symm))) (Fin.castSucc_ne_last a)
        | succ b' =>
          simp only [τFun, ha, hb, Fin.cases_succ, id_eq] at hab
          exact Fin.castSucc_injective n (σ.injective (by rw [ha, hb, hab]))
    let τ : Equiv.Perm (Fin n) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
    have hinit : Fin.init p = Function.update x r 1 ∘ τ := by
      ext j
      change (@Fin.cons n (fun _ ↦ ℕ) 1 x) (σ j.castSucc) =
        Function.update x r 1 (Fin.cases r id (σ j.castSucc))
      cases hs : σ j.castSucc using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cases_zero, Function.update_self]
      | succ j' =>
        have hj'_ne : j' ≠ r := fun h ↦
          Fin.castSucc_ne_last j (σ.injective (hs.trans (h ▸ hlast.symm)))
        simp only [Fin.cons_succ, Fin.cases_succ, id_eq, Function.update_of_ne hj'_ne]
    have hinv_upd : IsInvariantParkingAssortment y (Function.update x r 1) :=
      isInvariantParkingAssortment_update_one hy hx r
    rw [isParkingAssortment_snoc_iff hy hyLast
      (hinit ▸ isInvariantParkingAssortment_iff.mp hinv_upd τ) (h1_le_p _), hplast]
    exact hx_le_sum r

/-- Bundled embedding `η : PA^{inv,↑}_n(y) ↪ PA^{inv,↑}_{n+1}(Fin.snoc y yLast)` sending `x` to
`Fin.cons 1 x`. -/
@[expose]
def nondecInvariantParkingEmbedding {n : ℕ} {y : Fin n → ℕ} {yLast : ℕ}
    (hy : ∀ i, 0 < y i) (hyLast : 0 < yLast) :
    nondecInvariantParkingAssortments y ↪ nondecInvariantParkingAssortments (Fin.snoc y yLast) where
  toFun x :=
    ⟨Fin.cons 1 x.1, mem_nondecInvariantParkingAssortments.mpr
      ⟨isInvariantParkingAssortment_cons_one hy hyLast
        (mem_nondecInvariantParkingAssortments.mp x.2).1,
        by
          have hx := mem_nondecInvariantParkingAssortments.mp x.2
          intro a b hab
          cases a using Fin.cases with
          | zero =>
            cases b using Fin.cases with
            | zero => exact le_rfl
            | succ b' => exact hx.1.isParkingAssortment.one_le b'
          | succ a' =>
            cases b using Fin.cases with
            | zero => exact absurd hab (not_le_of_gt (Fin.succ_pos a'))
            | succ b' => exact hx.2 (Fin.succ_le_succ_iff.mp hab)⟩⟩
  inj' x₁ x₂ h := by
    apply Subtype.ext
    ext i
    have hval := congrArg (fun z : nondecInvariantParkingAssortments (Fin.snoc y yLast) ↦
      z.1 i.succ) h
    simpa using hval

theorem nondecInvariantParkingEmbedding_def {n : ℕ} {y : Fin n → ℕ} {yLast : ℕ}
    (hy : ∀ i, 0 < y i) (hyLast : 0 < yLast) (x : nondecInvariantParkingAssortments y) :
    (nondecInvariantParkingEmbedding hy hyLast x : Fin (n + 1) → ℕ) = Fin.cons 1 x.1 := by rfl

@[simp, grind =]
theorem nondecInvariantParkingEmbedding_apply_coe {n : ℕ} {y : Fin n → ℕ} {yLast : ℕ}
    (hy : ∀ i, 0 < y i) (hyLast : 0 < yLast) (x : nondecInvariantParkingAssortments y)
    (i : Fin (n + 1)) :
    (nondecInvariantParkingEmbedding hy hyLast x : Fin (n + 1) → ℕ) i =
      (@Fin.cons n (fun _ ↦ ℕ) 1 x.1) i := by rfl

/-! ### Prefix characteristic bounds -/

private lemma parkingDegree_cons_one {n : ℕ} (x : Fin n → ℕ) :
    parkingDegree (Fin.cons 1 x) = parkingDegree x := by
  rw [parkingDegree_def, parkingDegree_def]
  refine Finset.card_bij (fun i hi ↦ i.pred fun h0 ↦ ?_)
    (fun i hi ↦ ?_) (fun a ha b hb hab ↦ ?_) (fun j hj ↦ ?_)
  · have := (Finset.mem_filter.mp hi).2
    rw [h0, Fin.cons_zero] at this
    exact this rfl
  · have hi' := (Finset.mem_filter.mp hi).2
    have hne : i ≠ 0 := fun h0 ↦ by rw [h0, Fin.cons_zero] at hi'; exact hi' rfl
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsucc : (@Fin.cons n (fun _ ↦ ℕ) 1 x) (i.pred hne).succ = x (i.pred hne) :=
      @Fin.cons_succ n (fun _ ↦ ℕ) 1 x (i.pred hne)
    rw [Fin.succ_pred] at hsucc
    rwa [← hsucc]
  · have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hna : a ≠ 0 := fun h0 ↦ by rw [h0, Fin.cons_zero] at ha'; exact ha' rfl
    have hnb : b ≠ 0 := fun h0 ↦ by rw [h0, Fin.cons_zero] at hb'; exact hb' rfl
    rw [← Fin.succ_pred a hna, ← Fin.succ_pred b hnb, hab]
  · refine ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.mp hj).2⟩, Fin.pred_succ j⟩

/-- One-step characteristic dichotomy: appending a positive car length `yLast` to a positive
car-length vector `y` either leaves `Combinatorics.parkingChar` unchanged or increases it by `1`. -/
theorem parkingChar_snoc_mem_pair {n : ℕ} {y : Fin n → ℕ} {yLast : ℕ}
    (hy : ∀ i, 0 < y i) (hyLast : 0 < yLast) :
    parkingChar (Fin.snoc y yLast) = parkingChar y ∨
      parkingChar (Fin.snoc y yLast) = parkingChar y + 1 := by
  have hyP : ∀ i : Fin (n + 1), 0 < (@Fin.snoc n (fun _ ↦ ℕ) y yLast) i := fun i ↦ by
    rcases eq_last_or_eq_castSucc i with rfl | ⟨j, rfl⟩
    · simpa using hyLast
    · simpa using hy j
  have hupper : parkingChar (Fin.snoc y yLast) - 1 ≤ parkingChar y := by
    have h := parkingChar_sub_one_le_parkingChar_init hyP
    rwa [Fin.init_snoc] at h
  obtain ⟨x, hx_mem, hx_deg⟩ := exists_mem_invariantParkingAssortments_parkingDegree_eq hy
  have hlower : parkingChar y ≤ parkingChar (Fin.snoc y yLast) := by
    rw [← hx_deg, ← parkingDegree_cons_one x]
    exact parkingDegree_le_parkingChar
      (isInvariantParkingAssortment_cons_one hy hyLast (mem_invariantParkingAssortments.mp hx_mem))
  omega

/-- Iterated prefix bounds: for any positive car-length vector `y : Fin n → ℕ` and any prefix
length `k ≤ n`, `parkingChar (tuplePrefix hkn y) ≤ parkingChar y` and
`parkingChar y ≤ parkingChar (tuplePrefix hkn y) + (n - k)`. -/
theorem parkingChar_tuplePrefix_bounds {k n : ℕ} {y : Fin n → ℕ}
    (hkn : k ≤ n) (hy : ∀ i, 0 < y i) :
    parkingChar (tuplePrefix hkn y) ≤ parkingChar y ∧
      parkingChar y ≤ parkingChar (tuplePrefix hkn y) + (n - k) := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    have hy_init : ∀ i : Fin m, 0 < Fin.init y i := fun i ↦ hy i.castSucc
    have hy_last : 0 < y (Fin.last m) := hy (Fin.last m)
    have hstep := parkingChar_snoc_mem_pair hy_init hy_last
    rw [Fin.snoc_init_self] at hstep
    have hpref_eq : tuplePrefix (Nat.le_succ_of_le hkm) y = tuplePrefix hkm (Fin.init y) := by
      ext i; simp [tuplePrefix_apply, Fin.init]
    rw [hpref_eq]
    obtain ⟨hl, hu⟩ := ih hy_init
    omega

/-! ### Counterexample to the converse of the necessary condition for minimal invariance -/

/-- Counterexample `y = (1, 3, 2, 2)` showing the converse of the necessary condition for minimal
invariance fails: `y 0 < min (y 1) (min (y 2) (y 3))` and `y 1 ≠ ∑ j ≠ 1, y j`, yet
`![1, 1, 1, 4]` is an invariant parking assortment for `![1, 3, 2, 2]`, so `![1, 3, 2, 2]` is not
minimally invariant. -/
theorem example_1322_not_isMinimallyInvariant :
    (![1, 3, 2, 2] : Fin 4 → ℕ) 0 <
      min ((![1, 3, 2, 2] : Fin 4 → ℕ) 1)
        (min ((![1, 3, 2, 2] : Fin 4 → ℕ) 2) ((![1, 3, 2, 2] : Fin 4 → ℕ) 3)) ∧
    (![1, 3, 2, 2] : Fin 4 → ℕ) 1 ≠
      ∑ j ∈ Finset.univ.erase (1 : Fin 4), (![1, 3, 2, 2] : Fin 4 → ℕ) j ∧
    IsInvariantParkingAssortment ![1, 3, 2, 2] ![1, 1, 1, 4] ∧
    ¬ IsMinimallyInvariant ![1, 3, 2, 2] := by
  have hinv : IsInvariantParkingAssortment ![1, 3, 2, 2] ![1, 1, 1, 4] := by decide
  refine ⟨by decide, by decide, hinv, fun hmin ↦ ?_⟩
  rw [isMinimallyInvariant_iff] at hmin
  have hmem : (![1, 1, 1, 4] : Fin 4 → ℕ) ∈ invariantParkingAssortments ![1, 3, 2, 2] :=
    mem_invariantParkingAssortments.mpr hinv
  rw [hmin, Finset.mem_singleton] at hmem
  have hval := congrFun hmem 3
  simp at hval

/-- For any extension `Fin.append ![1, 3, 2, 2] z` by a positive tuple `z : Fin k → ℕ`, the tuple
`(1^{k + 3}, 4)` (i.e. `singleNonOnePref (4 + k) 4`) belongs to
`invariantParkingAssortments (Fin.append ![1, 3, 2, 2] z)`. -/
theorem singleNonOnePref_mem_invariantParkingAssortments_append_1322 {k : ℕ} {z : Fin k → ℕ}
    (hz : ∀ i, 0 < z i) :
    singleNonOnePref (4 + k) 4 ∈ invariantParkingAssortments (Fin.append ![1, 3, 2, 2] z) := by
  rw [mem_invariantParkingAssortments]
  induction k with
  | zero =>
    have hy_eq : Fin.append (![1, 3, 2, 2] : Fin 4 → ℕ) z = ![1, 3, 2, 2] := by
      ext i; fin_cases i <;> rfl
    have hx_eq : singleNonOnePref (4 + 0) 4 = ![1, 1, 1, 4] := by
      ext i; fin_cases i <;> simp [singleNonOnePref_apply]
    rw [hy_eq, hx_eq]
    exact example_1322_not_isMinimallyInvariant.2.2.1
  | succ k ih =>
    have hy_pos : ∀ i : Fin (4 + k), 0 < Fin.append (![1, 3, 2, 2] : Fin 4 → ℕ) (Fin.init z) i := by
      intro i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · simp only [Fin.append_left]; fin_cases a <;> decide
      · simp only [Fin.append_right]; exact hz b.castSucc
    have hstep := isInvariantParkingAssortment_cons_one hy_pos (hz (Fin.last k))
      (ih fun i ↦ hz i.castSucc)
    have hy_snoc : Fin.snoc (Fin.append (![1, 3, 2, 2] : Fin 4 → ℕ) (Fin.init z)) (z (Fin.last k)) =
        Fin.append (![1, 3, 2, 2] : Fin 4 → ℕ) z := by
      ext i
      rcases eq_last_or_eq_castSucc i with rfl | ⟨j, rfl⟩
      · rw [Fin.snoc_last]
        have hlast : (Fin.last (4 + k) : Fin (4 + (k + 1))) = Fin.natAdd 4 (Fin.last k) :=
          Fin.ext (by simp)
        change z (Fin.last k) = Fin.append (![1, 3, 2, 2] : Fin 4 → ℕ) z (Fin.last (4 + k))
        rw [hlast, Fin.append_right]
      · rw [Fin.snoc_castSucc]
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
        · have h1 : (Fin.castAdd k a).castSucc = Fin.castAdd (k + 1) a := Fin.ext rfl
          rw [h1, Fin.append_left, Fin.append_left]
        · have h1 : (Fin.natAdd 4 b).castSucc = Fin.natAdd 4 b.castSucc := Fin.ext rfl
          rw [h1, Fin.append_right, Fin.append_right]; rfl
    have hx_perm : singleNonOnePref (4 + (k + 1)) 4 =
        Fin.cons 1 (singleNonOnePref (4 + k) 4) := by
      ext i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, singleNonOnePref_apply, Fin.val_zero, zero_add]
        have hne : 1 ≠ 4 + (k + 1) := by omega
        simp [hne]
      | succ j =>
        simp only [Fin.cons_succ, singleNonOnePref_apply, Fin.val_succ]
        have hiff : j.1 + 1 + 1 = 4 + (k + 1) ↔ j.1 + 1 = 4 + k := by omega
        simp [hiff]
    rw [hy_snoc, ← hx_perm] at hstep
    exact hstep

/-- Every positive extension `Fin.append ![1, 3, 2, 2] z` of `(1, 3, 2, 2)` fails to be minimally
invariant. -/
theorem not_isMinimallyInvariant_append_1322 {k : ℕ} {z : Fin k → ℕ} (hz : ∀ i, 0 < z i) :
    ¬ IsMinimallyInvariant (Fin.append ![1, 3, 2, 2] z) := by
  intro hmin
  rw [isMinimallyInvariant_iff] at hmin
  have hmem := singleNonOnePref_mem_invariantParkingAssortments_append_1322 hz
  rw [hmin, Finset.mem_singleton] at hmem
  have hval := congrFun hmem ⟨3 + k, by omega⟩
  simp only [singleNonOnePref_apply] at hval
  have heq : 3 + k + 1 = 4 + k := by omega
  simp [heq] at hval

end Papers.arxiv_2311_15699
