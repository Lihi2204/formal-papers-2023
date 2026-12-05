module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Bhaskar Ray Chaudhury,
   Jugal Garg, Kurt Mehlhorn, Ruta Mehta, "Fair and Efficient Allocation of Indivisible Chores
   with Surplus", arXiv:2305.04788, https://arxiv.org/abs/2305.04788. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04788.Defs
public import Papers.arxiv_2305_04788.Phase1
public import Papers.arxiv_2305_04788.Phase2
import Papers.arxiv_2305_04788.Preliminaries
import Papers.arxiv_2305_04788.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Theorem 1: EF1 and fPO Allocation of Chores with at most `n - 1` Surplus

This module combines `Acyclic` (Lemma 1), `Phase1` (Observations 1–2, Lemma 2), `Phase2`
(Observations 3–6), and `Preliminaries` (Propositions 1–2 and exact CEEI existence) to prove
Theorem 1 (`\label{existence}`, `main.tex:184-186, 440-449`) and the tightness remark
(`main.tex:450`) of Akrami, Chaudhury, Garg, Mehlhorn, and Mehta (`arXiv:2305.04788`).

## Main results

- `Papers.arxiv_2305_04788.exists_surplusAlloc_of_cover`: turns any covering bundle family `Y`
  into a `SurplusAllocation n m` with `surplus = surplusCount Y` preserving bundle payments.
- `Papers.arxiv_2305_04788.fairAndEfficient_of_approxCEEI`: Algorithm 1 rounding theorem turning
  any `(1 - ε)`-CEEI (`ε ≤ 1 / (5 * n * m)`) for positive additive disutilities into an `EF1` and
  `fPO` allocation with at most `n - 1` surplus chores.
- `Papers.arxiv_2305_04788.exists_ef1_fpo_with_surplus`: Theorem 1,
  proved unconditionally under standard Lean axioms for all `n ≥ 1`, `m`, and additive nonnegative
  disutilities (handling zero-disutility chores directly).
- `Papers.arxiv_2305_04788.surplus_bound_tight_single_chore`: tightness remark (`main.tex:450`)
  showing that `m = 1` chore with unit disutilities produces exactly `n - 1` surplus copies.
-/

namespace Papers.arxiv_2305_04788

open Cslib.GameTheory.FairDivision.Indivisible

public section

/-! ### Converting a complete bundle cover into a `SurplusAllocation` -/

/-- Converts a covering family of subsets `Y : Fin n → Finset (Fin m)` into a
`SurplusAllocation n m` whose `surplus = surplusCount Y` and whose expanded bundle of agent `i`
maps bijectively via `copyOf` onto `Y i` (preserving all payments and single-chore removals). -/
theorem exists_surplusAlloc_of_cover {n m : ℕ} (Y : Fin n → Finset (Fin m))
    (hcov : ∀ c : Fin m, ∃ i : Fin n, c ∈ Y i) :
    ∃ S : SurplusAllocation n m,
      S.surplus = surplusCount Y ∧
      (∀ (i : Fin n) (c' : Fin (m + S.surplus)),
        c' ∈ S.alloc.bundle i → S.copyOf c' ∈ Y i) ∧
      (∀ (i : Fin n) (p : Fin m → ℝ),
        bundlePayment (fun c' ↦ p (S.copyOf c')) (S.alloc.bundle i) = bundlePayment p (Y i)) ∧
      (∀ (i : Fin n) (p : Fin m → ℝ) (c : Fin m), c ∈ Y i →
        ∃ c' ∈ S.alloc.bundle i,
          bundlePayment (fun x ↦ p (S.copyOf x)) ((S.alloc.bundle i).erase c') =
            bundlePayment p ((Y i).erase c)) := by
  classical
  let firstOwner : Fin m → Fin n := fun c ↦ Classical.choose (hcov c)
  have hfirst_mem : ∀ c : Fin m, c ∈ Y (firstOwner c) := fun c ↦ Classical.choose_spec (hcov c)
  let extras : Finset (Fin n × Fin m) :=
    Finset.univ.filter fun ic ↦ ic.2 ∈ Y ic.1 ∧ ic.1 ≠ firstOwner ic.2
  have hextras_card : extras.card = surplusCount Y := by
    let allPairs : Finset (Fin n × Fin m) := Finset.univ.filter fun ic ↦ ic.2 ∈ Y ic.1
    let origPairs : Finset (Fin n × Fin m) := Finset.univ.image fun c : Fin m ↦ (firstOwner c, c)
    have hdisj : Disjoint origPairs extras := by
      rw [Finset.disjoint_left]
      intro ic h1 h2
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h1
      exact (Finset.mem_filter.mp h2).2.2 rfl
    have hunion : origPairs ∪ extras = allPairs := by
      ext ⟨i, c⟩
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, origPairs, extras, allPairs]
      constructor
      · rintro (⟨c', hEq⟩ | ⟨hmem, _⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact hfirst_mem c'
        · exact hmem
      · intro hmem
        by_cases hfo : i = firstOwner c
        · left; exact ⟨c, by simp [hfo]⟩
        · right; exact ⟨hmem, hfo⟩
    have hcard_all : allPairs.card = ∑ i : Fin n, (Y i).card := by
      have hbi : allPairs = Finset.univ.biUnion fun i : Fin n ↦
          (Y i).map ⟨fun c ↦ (i, c), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
        ext ⟨i, c⟩
        simp only [allPairs, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_map]
        exact ⟨fun h ↦ ⟨i, c, h, rfl⟩, fun ⟨j, c', hc', heq⟩ ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact hc'⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.card_map _
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ic h1 h2
        simp only [Finset.mem_map] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1
        obtain ⟨_, _, hEq⟩ := h2
        exact hij (Prod.mk.inj hEq).1.symm
    have hcard_orig : origPairs.card = m := by
      rw [Finset.card_image_of_injective _ fun c₁ c₂ h ↦ (Prod.mk.inj h).2]
      simp
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcard_all, hcard_orig] at htot
    rw [surplusCount_of_complete hcov]
    omega
  let eEquiv : Fin extras.card ≃ extras :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe extras)).symm
  let copyOf : Fin (m + extras.card) → Fin m := fun x ↦
    if h : x.val < m then ⟨x.val, h⟩
    else (eEquiv ⟨x.val - m, by omega⟩).1.2
  let ownerOf : Fin (m + extras.card) → Fin n := fun x ↦
    if h : x.val < m then firstOwner ⟨x.val, h⟩
    else (eEquiv ⟨x.val - m, by omega⟩).1.1
  let S : SurplusAllocation n m :=
    { surplus := extras.card
      copyOf := copyOf
      copyOf_orig := fun c ↦ by simp [copyOf, c.isLt]
      alloc := BundleAllocation.ofAssignment ownerOf
      isComplete := BundleAllocation.isComplete_ofAssignment ownerOf }
  have hmem_map : ∀ (i : Fin n) (x : Fin (m + S.surplus)),
      x ∈ S.alloc.bundle i → S.copyOf x ∈ Y i := by
    intro i x hx
    have hx' : ownerOf x = i := BundleAllocation.mem_ofAssignment.mp hx
    dsimp only [S, copyOf, ownerOf] at hx' ⊢
    split_ifs at hx' ⊢ with h
    · rw [← hx']; exact hfirst_mem ⟨x.val, h⟩
    · have hmem_ex := (eEquiv ⟨x.val - m, by omega⟩).2
      rw [← hx']
      exact (Finset.mem_filter.mp hmem_ex).2.1
  have hinj_on : ∀ (i : Fin n) (x₁ : Fin (m + S.surplus)), x₁ ∈ S.alloc.bundle i →
      ∀ (x₂ : Fin (m + S.surplus)), x₂ ∈ S.alloc.bundle i →
      S.copyOf x₁ = S.copyOf x₂ → x₁ = x₂ := by
    intro i x₁ hx₁ x₂ hx₂ heq
    have hx₁' : ownerOf x₁ = i := BundleAllocation.mem_ofAssignment.mp hx₁
    have hx₂' : ownerOf x₂ = i := BundleAllocation.mem_ofAssignment.mp hx₂
    dsimp only [S, copyOf, ownerOf] at hx₁' hx₂' heq
    split_ifs at hx₁' hx₂' heq with h1 h2
    · exact Fin.ext (congrArg (Fin.val (n := m)) heq)
    · exfalso
      have hne := (Finset.mem_filter.mp (eEquiv ⟨x₂.val - m, by omega⟩).2).2.2
      rw [← heq, hx₂'] at hne
      exact hne hx₁'.symm
    · exfalso
      have hne := (Finset.mem_filter.mp (eEquiv ⟨x₁.val - m, by omega⟩).2).2.2
      rw [heq, hx₁'] at hne
      exact hne hx₂'.symm
    · have hprod : (eEquiv ⟨x₁.val - m, by omega⟩).1 = (eEquiv ⟨x₂.val - m, by omega⟩).1 :=
        Prod.ext (hx₁'.trans hx₂'.symm) heq
      have hsub : eEquiv ⟨x₁.val - m, by omega⟩ = eEquiv ⟨x₂.val - m, by omega⟩ :=
        Subtype.ext hprod
      have hidx : x₁.val - m = x₂.val - m :=
        congrArg (Fin.val (n := extras.card)) (eEquiv.injective hsub)
      exact Fin.ext (by omega)
  have hsurj_on : ∀ (i : Fin n) (c : Fin m), c ∈ Y i →
      ∃ x, ∃ _ : x ∈ S.alloc.bundle i, S.copyOf x = c := by
    intro i c hc
    by_cases hfo : i = firstOwner c
    · refine ⟨Fin.castAdd S.surplus c, ?_, S.copyOf_orig c⟩
      rw [BundleAllocation.mem_ofAssignment]
      dsimp only [ownerOf]
      split_ifs with h
      · exact hfo.symm
      · exact absurd c.isLt h
    · have hmem_ex : (i, c) ∈ extras := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hfo⟩
      let idx : Fin extras.card := eEquiv.symm ⟨(i, c), hmem_ex⟩
      let x : Fin (m + S.surplus) := ⟨m + idx.val, by change m + idx.val < m + extras.card; omega⟩
      have hx_not_lt : ¬ x.val < m := by simp [x]
      have hx_sub : x.val - m < extras.card := by dsimp only [x]; omega
      have hx_eq : eEquiv ⟨x.val - m, hx_sub⟩ = ⟨(i, c), hmem_ex⟩ := by
        have h1 : (⟨x.val - m, hx_sub⟩ : Fin extras.card) = idx :=
          Fin.ext (by dsimp only [x]; omega)
        rw [h1, Equiv.apply_symm_apply]
      refine ⟨x, ?_, ?_⟩
      · rw [BundleAllocation.mem_ofAssignment]
        dsimp only [ownerOf]
        split_ifs with h
        · exact absurd h hx_not_lt
        · rw [hx_eq]
      · dsimp only [S, copyOf]
        split_ifs with h
        · exact absurd h hx_not_lt
        · rw [hx_eq]
  have hpay_eq : ∀ (i : Fin n) (p : Fin m → ℝ),
      bundlePayment (fun c' ↦ p (S.copyOf c')) (S.alloc.bundle i) = bundlePayment p (Y i) := by
    intro i p
    exact Finset.sum_bij (fun x _ ↦ S.copyOf x) (fun x hx ↦ hmem_map i x hx)
      (fun x₁ hx₁ x₂ hx₂ h ↦ hinj_on i x₁ hx₁ x₂ hx₂ h)
      (fun c hc ↦ hsurj_on i c hc) (fun _ _ ↦ rfl)
  refine ⟨S, hextras_card, hmem_map, hpay_eq, ?_⟩
  intro i p c hc
  obtain ⟨c', hc'_mem, hc'_copy⟩ := hsurj_on i c hc
  refine ⟨c', hc'_mem, ?_⟩
  have h1 := bundlePayment_erase_add (fun x ↦ p (S.copyOf x)) hc'_mem
  have h2 := bundlePayment_erase_add p hc
  rw [hpay_eq i p, hc'_copy] at h1
  linarith

/-! ### Algorithm 1 rounding theorem and Theorem 1 -/

/-- Algorithm 1 (`\label{existence-alg}`, `main.tex:316-364, 440-449`) rounding theorem: given
any `(1 - ε)`-CEEI `⟨x, p⟩` with `ε ≤ 1 / (5 * n * m)` for a positive additive chore instance,
running `makeAcyclic` followed by `phase1` and `phase2` produces a `SurplusAllocation` with
`surplus ≤ n - 1` that is both `EF1` and `fPO`. -/
theorem fairAndEfficient_of_approxCEEI {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {d : AdditiveValuation n m ℝ} {ε : ℝ} {x : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (hpos : ∀ i c, 0 < d.weight i c) (hε : ε ≤ surplusEps n m)
    (hceei : IsApproxCEEI hm d ε x p) :
    ∃ S : SurplusAllocation n m,
      S.surplus ≤ n - 1 ∧
      IsChoreEF1 (S.expandedValuation d) S.alloc ∧
      IsChoreFPO (S.expandedValuation d) (integralToFractional S.alloc) := by
  obtain ⟨hceei_a, hacyc⟩ := makeAcyclic_isApproxCEEI hm hceei
  let x₀ := makeAcyclic p hceei.price_pos x hceei.isFractional
  have hmaster := phase2_master_spec hn hm hε hceei_a hacyc
  let hcov_p1 := phase1_choreNeighbors_nonempty hn hm hε hceei_a
  let Y := phase2 hm p ε hcov_p1 (phase1 p ε x₀).Y
  obtain ⟨S, hS_surp, hS_mem, hS_pay, hS_erase⟩ := exists_surplusAlloc_of_cover Y hmaster.2.1
  have hm' : 0 < m + S.surplus := Nat.add_pos_left hm S.surplus
  let p' : Fin (m + S.surplus) → ℝ := fun c' ↦ p (S.copyOf c')
  let d' := S.expandedValuation d
  have hp'_pos : ∀ c', 0 < p' c' := fun c' ↦ hceei_a.price_pos (S.copyOf c')
  have hmpb_eq : ∀ i : Fin n, mpb hm' d' p' i = mpb hm d p i := by
    intro i
    apply mpb_eq_of_le_of_exists hm' d' p' i
    · intro c'
      rw [painPerBuck_expandedValuation S d p i c']
      exact mpb_le hm d p i (S.copyOf c')
    · obtain ⟨c, hc_mem, _⟩ := hmaster.2.2.2.2 i
      have hc_sEnd : 0 < (phase1 p ε x₀).y i c := mem_agentNeighbors.mp (hmaster.1 i hc_mem)
      have hc_x₀ : 0 < x₀ i c := (phase1_spec hn hm hε hceei_a).1.support_sub i c hc_sEnd
      have hmpb_c := hceei_a.mpb_only i c hc_x₀
      refine ⟨Fin.castAdd S.surplus c, ?_⟩
      rw [painPerBuck_expandedValuation S d p i, S.copyOf_orig c]
      exact hmpb_c
  have hε_lt : ε < 1 := lt_of_le_of_lt (hε.trans (surplusEps_le_one_fifth hn hm)) (by norm_num)
  have hinc_pos : ∀ i : Fin n, 0 < bundlePayment p' (S.alloc.bundle i) := by
    intro i
    rw [hS_pay i p]
    linarith [hmaster.2.2.2.1 i]
  let F' : ChoreFisherMarket n (m + S.surplus) :=
    { disutility := d'
      liability := fun i ↦ bundlePayment p' (S.alloc.bundle i)
      liability_pos := hinc_pos }
  have heq' : IsFisherEquilibrium hm' F' (integralToFractional S.alloc) p' := by
    refine ⟨hp'_pos, isFractionalAllocation_integralToFractional S.isComplete,
      fun i ↦ income_integralToFractional p' S.alloc i, ?_⟩
    intro i c' hc'_pos
    have hc'_mem : c' ∈ S.alloc.bundle i := integralToFractional_pos_iff.mp hc'_pos
    have hc_Y : S.copyOf c' ∈ Y i := hS_mem i c' hc'_mem
    have hc_sEnd : 0 < (phase1 p ε x₀).y i (S.copyOf c') :=
      mem_agentNeighbors.mp (hmaster.1 i hc_Y)
    have hc_x₀ : 0 < x₀ i (S.copyOf c') :=
      (phase1_spec hn hm hε hceei_a).1.support_sub i (S.copyOf c') hc_sEnd
    have hmpb_c := hceei_a.mpb_only i (S.copyOf c') hc_x₀
    change painPerBuck d' p' i c' = mpb hm' d' p' i
    rw [hmpb_eq i, painPerBuck_expandedValuation S d p i c']
    exact hmpb_c
  have hpef1 : IsPEF1 p' S.alloc := by
    intro i j
    right
    obtain ⟨c, hc_mem, hc_le⟩ := hmaster.2.2.2.2 i
    obtain ⟨c', hc'_mem, hc'_pay⟩ := hS_erase i p c hc_mem
    refine ⟨c', hc'_mem, ?_⟩
    rw [hc'_pay, hS_pay j p]
    exact hc_le.trans (hmaster.2.2.2.1 j)
  refine ⟨S, by rw [hS_surp]; exact hmaster.2.2.1,
    isChoreEF1_of_isPEF1_of_fisherEquilibrium hm' hpef1 heq',
    fisherEquilibrium_isChoreFPO_of_pos hm' heq' (fun i c' ↦ hpos i (S.copyOf c'))⟩

/-- Theorem 1 (`main.tex:184-186, 440-449`): for any `n ≥ 1` agents,
`m` indivisible chores, and additive nonnegative disutilities `d`, there exists a
`SurplusAllocation` with at most `n - 1` surplus copied chores that is both `EF1` and `fPO`,
proved unconditionally under standard Lean axioms. -/
theorem exists_ef1_fpo_with_surplus {n m : ℕ} (hn : 0 < n) (d : AdditiveValuation n m ℝ) :
    ∃ S : SurplusAllocation n m,
      S.surplus ≤ n - 1 ∧
      IsChoreEF1 (S.expandedValuation d) S.alloc ∧
      IsChoreFPO (S.expandedValuation d) (integralToFractional S.alloc) := by
  classical
  let Mpos : Finset (Fin m) := Finset.univ.filter fun c ↦ ∀ i : Fin n, 0 < d.weight i c
  by_cases hMpos : Mpos.Nonempty
  · let mPos := Mpos.card
    have hmPos : 0 < mPos := hMpos.card_pos
    let ePos : Fin mPos ≃ Mpos := (Fintype.equivFinOfCardEq (Fintype.card_coe Mpos)).symm
    let dPos : AdditiveValuation n mPos ℝ :=
      { weight := fun i r ↦ d.weight i (ePos r).1
        weight_nonneg := fun i r ↦ d.weight_nonneg i (ePos r).1 }
    have hdPos : ∀ i r, 0 < dPos.weight i r := fun i r ↦
      (Finset.mem_filter.mp (ePos r).2).2 i
    obtain ⟨x, p, heq⟩ := exists_ceei_of_pos hn hmPos dPos hdPos
    have hε0 : 0 ≤ surplusEps n mPos := (surplusEps_pos hn hmPos).le
    have hε1 : surplusEps n mPos ≤ 1 := (surplusEps_le_one_fifth hn hmPos).trans (by norm_num)
    have hceei : IsApproxCEEI hmPos dPos (surplusEps n mPos) x p :=
      heq.isApproxCEEI hmPos (fun _ ↦ rfl) hε0 hε1
    obtain ⟨Spos, hsurp_le, hEF1_pos, hFPO_pos⟩ :=
      fairAndEfficient_of_approxCEEI hn hmPos hdPos le_rfl hceei
    have hzero_ex : ∀ c : Fin m, c ∉ Mpos → ∃ i : Fin n, d.weight i c = 0 := by
      intro c hc
      simp only [Mpos, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hc
      obtain ⟨i, hi⟩ := hc
      exact ⟨i, le_antisymm (not_lt.mp hi) (d.weight_nonneg i c)⟩
    let k := Spos.surplus
    let copyOf : Fin (m + k) → Fin m := fun x ↦
      if h : x.val < m then ⟨x.val, h⟩
      else (ePos (Spos.copyOf ⟨mPos + (x.val - m), by omega⟩)).1
    let ownerPos : Fin (mPos + k) → Fin n := fun r ↦
      Classical.choose (Spos.isComplete r)
    have hownerPos_mem : ∀ r, r ∈ Spos.alloc.bundle (ownerPos r) :=
      fun r ↦ Classical.choose_spec (Spos.isComplete r)
    have hownerPos_eq : ∀ i r, r ∈ Spos.alloc.bundle i ↔ ownerPos r = i := by
      intro i r
      exact ⟨fun h ↦ Spos.alloc.eq_of_mem_bundle (hownerPos_mem r) h,
        fun h ↦ h ▸ hownerPos_mem r⟩
    let ownerOf : Fin (m + k) → Fin n := fun x ↦
      if h : x.val < m then
        if hM : (⟨x.val, h⟩ : Fin m) ∈ Mpos then
          ownerPos (Fin.castAdd k (ePos.symm ⟨⟨x.val, h⟩, hM⟩))
        else Classical.choose (hzero_ex ⟨x.val, h⟩ hM)
      else ownerPos ⟨mPos + (x.val - m), by omega⟩
    let S : SurplusAllocation n m :=
      { surplus := k
        copyOf := copyOf
        copyOf_orig := fun c ↦ by simp [copyOf, c.isLt]
        alloc := BundleAllocation.ofAssignment ownerOf
        isComplete := BundleAllocation.isComplete_ofAssignment ownerOf }
    let emb : Fin (mPos + k) ↪ Fin (m + k) :=
      { toFun := fun r ↦
          if h : r.val < mPos then Fin.castAdd k (ePos ⟨r.val, h⟩).1
          else ⟨m + (r.val - mPos), by omega⟩
        inj' := by
          intro r₁ r₂ hEq
          dsimp only at hEq
          by_cases h1 : r₁.val < mPos <;> by_cases h2 : r₂.val < mPos
          · simp only [dite_eq_left h1, dite_eq_left h2] at hEq
            have hv := Fin.ext_iff.mp hEq
            have h1' : (ePos ⟨r₁.val, h1⟩).1 = (ePos ⟨r₂.val, h2⟩).1 := Fin.ext hv
            have h2' := ePos.injective (Subtype.ext h1')
            exact Fin.ext (congrArg (Fin.val (n := mPos)) h2')
          · simp only [dite_eq_left h1, dite_eq_right h2] at hEq
            have hv := Fin.ext_iff.mp hEq
            have := (ePos ⟨r₁.val, h1⟩).1.isLt
            simp at hv; omega
          · simp only [dite_eq_right h1, dite_eq_left h2] at hEq
            have hv := Fin.ext_iff.mp hEq
            have := (ePos ⟨r₂.val, h2⟩).1.isLt
            simp at hv; omega
          · simp only [dite_eq_right h1, dite_eq_right h2] at hEq
            have hv := Fin.ext_iff.mp hEq
            simp at hv; exact Fin.ext (by omega) }
    have hemb_apply : ∀ r : Fin (mPos + k),
        emb r = if h : r.val < mPos then Fin.castAdd k (ePos ⟨r.val, h⟩).1
          else ⟨m + (r.val - mPos), by omega⟩ := fun _ ↦ rfl
    have hemb_copy : ∀ r : Fin (mPos + k), S.copyOf (emb r) = (ePos (Spos.copyOf r)).1 := by
      intro r
      rw [hemb_apply]
      by_cases h1 : r.val < mPos
      · rw [dite_eq_left h1, S.copyOf_orig]
        have hcopy : Spos.copyOf r = ⟨r.val, h1⟩ :=
          (congrArg Spos.copyOf (Fin.ext rfl : r = Fin.castAdd k ⟨r.val, h1⟩)).trans
            (Spos.copyOf_orig ⟨r.val, h1⟩)
        rw [hcopy]
      · rw [dite_eq_right h1]
        have hnot : ¬ (⟨m + (r.val - mPos), by omega⟩ : Fin (m + k)).val < m := by
          dsimp only; omega
        dsimp only [S, copyOf]
        rw [dite_eq_right hnot]
        congr 3
        exact Fin.ext (by dsimp only; omega)
    have hemb_owner : ∀ r : Fin (mPos + k), ownerOf (emb r) = ownerPos r := by
      intro r
      rw [hemb_apply]
      by_cases h1 : r.val < mPos
      · rw [dite_eq_left h1]
        have hlt : (Fin.castAdd k (ePos ⟨r.val, h1⟩).1).val < m := (ePos ⟨r.val, h1⟩).1.isLt
        have hM : (⟨(Fin.castAdd k (ePos ⟨r.val, h1⟩).1).val, hlt⟩ : Fin m) ∈ Mpos :=
          (ePos ⟨r.val, h1⟩).2
        dsimp only [ownerOf]
        rw [dite_eq_left hlt, dite_eq_left hM]
        congr 1
        refine Fin.ext ?_
        simp [Fin.val_castAdd]
      · rw [dite_eq_right h1]
        have hnot : ¬ (⟨m + (r.val - mPos), by omega⟩ : Fin (m + k)).val < m := by
          dsimp only; omega
        dsimp only [ownerOf]
        rw [dite_eq_right hnot]
        congr 1
        exact Fin.ext (by dsimp only; omega)
    have hnot_emb_zero : ∀ x : Fin (m + k), (∀ r, emb r ≠ x) →
        d.weight (ownerOf x) (S.copyOf x) = 0 := by
      intro x hnot
      by_cases hx : x.val < m
      · by_cases hM : (⟨x.val, hx⟩ : Fin m) ∈ Mpos
        · exfalso
          let r : Fin (mPos + k) := Fin.castAdd k (ePos.symm ⟨⟨x.val, hx⟩, hM⟩)
          apply hnot r
          refine Fin.ext ?_
          have hr_lt : r.val < mPos := (ePos.symm ⟨⟨x.val, hx⟩, hM⟩).isLt
          rw [hemb_apply, dite_eq_left hr_lt, Fin.val_castAdd]
          have hEq : ePos ⟨r.val, hr_lt⟩ = ⟨⟨x.val, hx⟩, hM⟩ := ePos.apply_symm_apply _
          exact congrArg (fun z : Mpos ↦ z.1.val) hEq
        · have hown : ownerOf x = Classical.choose (hzero_ex ⟨x.val, hx⟩ hM) := by
            dsimp only [ownerOf]
            rw [dite_eq_left hx, dite_eq_right hM]
          have hcop : S.copyOf x = ⟨x.val, hx⟩ := by
            dsimp only [S, copyOf]
            rw [dite_eq_left hx]
          rw [hown, hcop]
          exact Classical.choose_spec (hzero_ex ⟨x.val, hx⟩ hM)
      · exfalso
        let r : Fin (mPos + k) := ⟨mPos + (x.val - m), by omega⟩
        apply hnot r
        refine Fin.ext ?_
        have hr_nlt : ¬ r.val < mPos := by dsimp only [r]; omega
        rw [hemb_apply, dite_eq_right hr_nlt]
        dsimp only [r]; omega
    have hbundle_sub : ∀ i : Fin n, (Spos.alloc.bundle i).map emb ⊆ S.alloc.bundle i := by
      intro i x hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hx
      simp only [S, BundleAllocation.mem_ofAssignment, hemb_owner r]
      exact (hownerPos_eq i r).mp hr
    have hbundle_val_self : ∀ i : Fin n,
        (S.expandedValuation d).bundleVal i (S.alloc.bundle i) =
          (Spos.expandedValuation dPos).bundleVal i (Spos.alloc.bundle i) := by
      intro i
      rw [AdditiveValuation.bundleVal, ← Finset.sum_subset (hbundle_sub i)]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [S.expandedValuation_weight, Spos.expandedValuation_weight, hemb_copy r]
      · intro x hx hx_not
        have hown : ownerOf x = i := BundleAllocation.mem_ofAssignment.mp hx
        have hnot : ∀ r, emb r ≠ x := by
          intro r heq
          apply hx_not
          refine Finset.mem_map.mpr ⟨r, ?_, heq⟩
          rw [hownerPos_eq i r, ← hemb_owner r, heq]
          exact hown
        rw [S.expandedValuation_weight, ← hown]
        exact hnot_emb_zero x hnot
    have hbundle_val_ge : ∀ i j : Fin n,
        (Spos.expandedValuation dPos).bundleVal i (Spos.alloc.bundle j) ≤
          (S.expandedValuation d).bundleVal i (S.alloc.bundle j) := by
      intro i j
      calc
        (Spos.expandedValuation dPos).bundleVal i (Spos.alloc.bundle j)
            = ∑ x ∈ (Spos.alloc.bundle j).map emb, (S.expandedValuation d).weight i x := by
              rw [Finset.sum_map]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [S.expandedValuation_weight, Spos.expandedValuation_weight, hemb_copy r]
        _ ≤ (S.expandedValuation d).bundleVal i (S.alloc.bundle j) :=
              Finset.sum_le_sum_of_subset_of_nonneg (hbundle_sub j)
                fun x _ _ ↦ (S.expandedValuation d).weight_nonneg i x
    refine ⟨S, hsurp_le, ?_, ?_⟩
    · intro i j
      rcases hEF1_pos i j with hle | ⟨r, hr, hle⟩
      · left
        rw [hbundle_val_self i]
        exact hle.trans (hbundle_val_ge i j)
      · right
        have hmem_emb : emb r ∈ S.alloc.bundle i :=
          hbundle_sub i (Finset.mem_map.mpr ⟨r, hr, rfl⟩)
        refine ⟨emb r, hmem_emb, ?_⟩
        have h1 : (S.expandedValuation d).bundleVal i ((S.alloc.bundle i).erase (emb r)) +
            (S.expandedValuation d).weight i (emb r) =
            (S.expandedValuation d).bundleVal i (S.alloc.bundle i) := by
          rw [← Finset.sdiff_singleton_eq_erase]
          exact (S.expandedValuation d).bundleVal_sdiff_singleton_add hmem_emb
        have h2 : (Spos.expandedValuation dPos).bundleVal i ((Spos.alloc.bundle i).erase r) +
            (Spos.expandedValuation dPos).weight i r =
            (Spos.expandedValuation dPos).bundleVal i (Spos.alloc.bundle i) := by
          rw [← Finset.sdiff_singleton_eq_erase]
          exact (Spos.expandedValuation dPos).bundleVal_sdiff_singleton_add hr
        have hw : (S.expandedValuation d).weight i (emb r) =
            (Spos.expandedValuation dPos).weight i r := by
          rw [S.expandedValuation_weight, Spos.expandedValuation_weight, hemb_copy r]
        linarith [hbundle_val_self i, hbundle_val_ge i j]
    · refine ⟨isFractionalAllocation_integralToFractional S.isComplete, ?_⟩
      rintro ⟨y, hy, hle, j, hlt⟩
      apply hFPO_pos.2
      let yPos : Fin n → Fin (mPos + k) → ℝ := fun i r ↦ y i (emb r)
      have hyPos : IsFractionalAllocation yPos :=
        ⟨fun i r ↦ hy.nonneg i (emb r), fun r ↦ hy.clears (emb r)⟩
      have hdis_le : ∀ i : Fin n,
          fracDisutility (Spos.expandedValuation dPos) yPos i ≤
            fracDisutility (S.expandedValuation d) y i := by
        intro i
        calc
          fracDisutility (Spos.expandedValuation dPos) yPos i
              = ∑ x ∈ (Finset.univ : Finset (Fin (mPos + k))).map emb,
                  y i x * (S.expandedValuation d).weight i x := by
                rw [Finset.sum_map]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [S.expandedValuation_weight, Spos.expandedValuation_weight, hemb_copy r]
          _ ≤ fracDisutility (S.expandedValuation d) y i :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦
                  mul_nonneg (hy.nonneg i x) ((S.expandedValuation d).weight_nonneg i x)
      refine ⟨yPos, hyPos, fun i ↦ ?_, j, ?_⟩
      · have h1 := hle i
        rw [fracDisutility_integralToFractional, hbundle_val_self i,
          ← fracDisutility_integralToFractional] at h1
        exact (hdis_le i).trans h1
      · have h1 := hlt
        rw [fracDisutility_integralToFractional, hbundle_val_self j,
          ← fracDisutility_integralToFractional] at h1
        exact lt_of_le_of_lt (hdis_le j) h1
  · have hzero : ∀ c : Fin m, ∃ i : Fin n, d.weight i c = 0 := by
      intro c
      have hc_not : c ∉ Mpos := fun hc ↦ hMpos ⟨c, hc⟩
      simp only [Mpos, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hc_not
      obtain ⟨i, hi⟩ := hc_not
      exact ⟨i, le_antisymm (not_lt.mp hi) (d.weight_nonneg i c)⟩
    let owner : Fin m → Fin n := fun c ↦ Classical.choose (hzero c)
    let S : SurplusAllocation n m :=
      { surplus := 0
        copyOf := fun c ↦ c
        copyOf_orig := fun _ ↦ rfl
        alloc := BundleAllocation.ofAssignment owner
        isComplete := BundleAllocation.isComplete_ofAssignment owner }
    have hval0 : ∀ i : Fin n, (S.expandedValuation d).bundleVal i (S.alloc.bundle i) = 0 := by
      intro i
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      have hown : owner c = i := BundleAllocation.mem_ofAssignment.mp hc
      rw [S.expandedValuation_weight, ← hown]
      exact Classical.choose_spec (hzero c)
    refine ⟨S, Nat.zero_le _, ?_, ?_⟩
    · intro i j
      left
      rw [hval0 i]
      exact Finset.sum_nonneg fun c _ ↦ (S.expandedValuation d).weight_nonneg i c
    · refine ⟨isFractionalAllocation_integralToFractional S.isComplete, ?_⟩
      rintro ⟨y, hy, _, j, hlt⟩
      rw [fracDisutility_integralToFractional, hval0 j] at hlt
      have hnn : 0 ≤ fracDisutility (S.expandedValuation d) y j :=
        Finset.sum_nonneg fun c _ ↦
          mul_nonneg (hy.nonneg j c) ((S.expandedValuation d).weight_nonneg j c)
      linarith

/-! ### Tightness remark (`main.tex:450`): `n - 1` surplus is tight for Algorithm 1 -/

private lemma cycle_getVert_inj {V : Type*} {G : SimpleGraph V} {v : V} {q : G.Walk v v}
    (hq : q.IsCycle) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁' : k₁ ≤ q.length)
    (hk₂ : 1 ≤ k₂) (hk₂' : k₂ ≤ q.length) (heq : q.getVert k₁ = q.getVert k₂) : k₁ = k₂ := by
  have hnd : q.support.tail.Nodup := hq.support_nodup
  have hlen_t : q.support.tail.length = q.length := by
    simp [SimpleGraph.Walk.length_support]
  have h1 : q.support.tail[k₁ - 1]'(by omega) = q.getVert k₁ := by
    rw [List.getElem_tail, q.getVert_eq_support_getElem (by omega)]
    congr 1; omega
  have h2 : q.support.tail[k₂ - 1]'(by omega) = q.getVert k₂ := by
    rw [List.getElem_tail, q.getVert_eq_support_getElem (by omega)]
    congr 1; omega
  have hidx := (List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨k₁ - 1, by omega⟩) (a₂ := ⟨k₂ - 1, by omega⟩) (by simpa [h1, h2] using heq)
  have := Fin.mk.inj hidx
  omega

/-- Remark (`main.tex:450`): for `n ≥ 1` agents and `m = 1` chore with disutility `1` for every
agent, any `(1 - ε)`-CEEI with `ε = 1 / (5 * n)` gives every agent a positive fraction of the
chore, and Algorithm 1 copies the chore `n - 1` times (allocating one copy to every agent). -/
theorem surplus_bound_tight_single_chore {n : ℕ} (hn : 0 < n) :
    let d : AdditiveValuation n 1 ℝ := ⟨fun _ _ ↦ 1, fun _ _ ↦ zero_le_one⟩
    ∀ {x : Fin n → Fin 1 → ℝ} {p : Fin 1 → ℝ}
      (hceei : IsApproxCEEI (by decide : 0 < 1) d (surplusEps n 1) x p),
      (∀ i : Fin n, 0 < x i 0) ∧
      surplusCount (phase2 (by decide : 0 < 1) p (surplusEps n 1)
        (phase1_choreNeighbors_nonempty hn (by decide) le_rfl hceei)
        (phase1 p (surplusEps n 1) x).Y) = n - 1 := by
  classical
  intro d x p hceei
  have hm : 0 < 1 := by decide
  have hε_lt : surplusEps n 1 < 1 :=
    lt_of_le_of_lt (surplusEps_le_one_fifth hn hm) (by norm_num)
  have hpos_all : ∀ i : Fin n, 0 < x i 0 := by
    intro i
    have hge := hceei.income_ge i
    have hinc : income p x i = x i 0 * p 0 := income_fin_one p x i
    have hpos_prod : 0 < x i 0 * p 0 := by linarith
    exact pos_of_mul_pos_left hpos_prod (hceei.price_pos 0).le
  have hacyc : (paymentGraph x).IsAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
    intro v q hq
    have hlen3 : 3 ≤ q.length := hq.three_le_length
    have h0_eq_L : q.getVert 0 = q.getVert q.length := by
      rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
    have h02_ne : q.getVert 0 ≠ q.getVert 2 := fun h ↦ by
      rw [h0_eq_L] at h
      have := cycle_getVert_inj hq (by omega) (by omega) (by omega) (by omega) h
      omega
    have ha01 := q.adj_getVert_succ (i := 0) (by omega)
    have ha12 := q.adj_getVert_succ (i := 1) (by omega)
    cases h0 : q.getVert 0 with
    | inr c0 =>
      cases h1 : q.getVert 1 with
      | inr c1 => rw [h0, h1] at ha01; exact not_paymentGraph_adj_inr_inr x c0 c1 ha01
      | inl i1 =>
        cases h2 : q.getVert 2 with
        | inl i2 => rw [h1, h2] at ha12; exact not_paymentGraph_adj_inl_inl x i1 i2 ha12
        | inr c2 =>
          rw [h0, h2] at h02_ne
          exact h02_ne (congrArg Sum.inr (Subsingleton.elim c0 c2))
    | inl i0 =>
      cases h1 : q.getVert 1 with
      | inl i1 => rw [h0, h1] at ha01; exact not_paymentGraph_adj_inl_inl x i0 i1 ha01
      | inr c1 =>
        have hlen4 : 4 ≤ q.length := by
          by_contra hlt
          have hL3 : q.length = 3 := by omega
          have ha23 := q.adj_getVert_succ (i := 2) (by omega)
          have h30 : q.getVert 3 = q.getVert 0 := by
            calc
              q.getVert 3 = q.getVert q.length := congrArg q.getVert hL3.symm
              _ = q.getVert 0 := by
                rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
          rw [h30, h0] at ha23
          cases h2 : q.getVert 2 with
          | inl i2 => rw [h2] at ha23; exact not_paymentGraph_adj_inl_inl x i2 i0 ha23
          | inr c2 => rw [h1, h2] at ha12; exact not_paymentGraph_adj_inr_inr x c1 c2 ha12
        have ha23 := q.adj_getVert_succ (i := 2) (by omega)
        cases h2 : q.getVert 2 with
        | inr c2 => rw [h1, h2] at ha12; exact not_paymentGraph_adj_inr_inr x c1 c2 ha12
        | inl i2 =>
          cases h3 : q.getVert 3 with
          | inl i3 => rw [h2, h3] at ha23; exact not_paymentGraph_adj_inl_inl x i2 i3 ha23
          | inr c3 =>
            have h13 : q.getVert 1 = q.getVert 3 := by
              rw [h1, h3]; exact congrArg Sum.inr (Subsingleton.elim c1 c3)
            have := cycle_getVert_inj hq (by omega) (by omega) (by omega) (by omega) h13
            omega
  refine ⟨hpos_all, ?_⟩
  let hcov := phase1_choreNeighbors_nonempty hn hm le_rfl hceei
  let Y := phase2 hm p (surplusEps n 1) hcov (phase1 p (surplusEps n 1) x).Y
  have hall_mem : ∀ i : Fin n, Y i = {0} := by
    intro i
    have hge := phase2_payment_ge hn hm le_rfl hceei hacyc i
    have hne : (Y i).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : bundlePayment p (Y i) = 0 := by rw [hempty, bundlePayment_empty]
      linarith
    ext c
    have hc0 : c = 0 := Subsingleton.elim c 0
    subst hc0
    obtain ⟨c', hc'⟩ := hne
    have : c' = 0 := Subsingleton.elim c' 0
    subst this
    simpa using hc'
  have hcovY : ∀ c : Fin 1, ∃ i : Fin n, c ∈ Y i := fun c ↦
    ⟨⟨0, hn⟩, by rw [hall_mem]; exact Finset.mem_singleton.mpr (Subsingleton.elim c 0)⟩
  change surplusCount Y = n - 1
  rw [surplusCount_of_complete hcovY]
  simp [hall_mem]

end

end Papers.arxiv_2305_04788
