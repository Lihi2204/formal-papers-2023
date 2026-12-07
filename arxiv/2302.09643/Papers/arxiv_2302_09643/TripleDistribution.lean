module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rick Durrett, "Triple birthday matches in
   the Senate: Lies, damned lies and chatGPT", arXiv:2302.09643 (v1),
   https://arxiv.org/abs/2302.09643. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09643.Defs
import Papers.arxiv_2302_09643.TripleBonferroni
import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# McKinney's Occupancy Formula and Exact Triple Birthday Distribution

This module formalizes Section 2.3 ("The number of triple birthdays") of Rick Durrett,
*Triple birthday matches in the Senate: Lies, damned lies and chatGPT* (`arXiv:2302.09643v1`),
under standard Lean axioms on `uniformOn (Set.univ : Set (Fin n → Fin M))` and
`uniformOn (Set.univ : Set (Fin n → Fin d))`.

## Main declarations

- `Papers.«arxiv-2302.09643».extendMultiplicityProfile`,
  `Papers.«arxiv-2302.09643».boundedMultiplicityProfiles`: extension of a restricted multiplicity
  profile `c : Finset.Ico 1 r → ℕ` by `0` outside `Finset.Ico 1 r`, and the finite set of bounded
  profiles summing to `n`.
- `Papers.«arxiv-2302.09643».prob_occupancyProfile_eq_mckinney`: McKinney's (1966) exact
  multiplicity-profile probability formula `P_n(n_1, ..., n_{r-1})` for `1 ≤ r` and `0 < M`.
- `Papers.«arxiv-2302.09643».prob_no_r_match_eq_sum_mckinney`,
  `Papers.«arxiv-2302.09643».prob_exists_r_match_eq_one_sub_sum_mckinney`: summation of McKinney's
  profile probabilities over all partitions of `n` into parts `< r` yielding `ℙ(G_r^c)`, and the
  complement identity `ℙ(G_r) = 1 - ℙ(G_r^c)`.
- `Papers.«arxiv-2302.09643».exactTripleProb_eq_zero_of_lt`,
  `Papers.«arxiv-2302.09643».exactTripleProb_pos_iff`,
  `Papers.«arxiv-2302.09643».exactTripleProb_eq_zero_iff`,
  `Papers.«arxiv-2302.09643».exactTripleProb_eq_tripleIncExcTerm_mul_zero`: exact positivity and
  vanishing characterization (`(n, d) = (3k, k)` or `3k ≤ n`, `k < d`,
  `(n, d) ≠ (3k + 3, k + 1)`), and Durrett's exact decomposition
  `τ_k(n, d) = q_k(n, d) * τ_0(n - 3k, d - k)`.
- `Papers.«arxiv-2302.09643».exactTripleProb_one_eq`,
  `Papers.«arxiv-2302.09643».exactTripleProb_two_eq`,
  `Papers.«arxiv-2302.09643».exactTripleProb_three_eq`,
  `Papers.«arxiv-2302.09643».exactTripleProb_four_eq`,
  `Papers.«arxiv-2302.09643».exactTripleProb_senate_recurrence_table_formulas`,
  `Papers.«arxiv-2302.09643».exactTripleProb_bonferroni_bracket`: explicit closed-form
  specializations for `k = 1, 2, 3, 4`, Senate (`n = 100, d = 365`) recurrence formulas for
  `k = 1..5`, and Bonferroni bracketing of `τ_k(n, d)`.
- `Papers.«arxiv-2302.09643».sum_exactTripleProb_eq_one`: total probability identity
  `∑_{k=0}^{⌊n/3⌋} τ_k(n, d) = 1`.

## Source correspondence

- `SenateBD.tex` (`arXiv:2302.09643v1`, Section 2.3, lines 305–371):
  - Equation (6) (lines 307–316): `prob_occupancyProfile_eq_mckinney`.
  - Display formulas for `P(G_r^c)` and `P(G_r)` (lines 319–331): `extendMultiplicityProfile`,
    `boundedMultiplicityProfiles`, `prob_no_r_match_eq_sum_mckinney`,
    `prob_exists_r_match_eq_one_sub_sum_mckinney`.
  - Support, recursive, and explicit formulas for `τ_k(n, d)` and Senate table (lines 335–370):
    `exactTripleProb_eq_zero_of_lt`, `exactTripleProb_pos_iff`, `exactTripleProb_eq_zero_iff`,
    `exactTripleProb_eq_tripleIncExcTerm_mul_zero`, `exactTripleProb_one_eq`,
    `exactTripleProb_two_eq`, `exactTripleProb_three_eq`, `exactTripleProb_four_eq`,
    `exactTripleProb_senate_recurrence_table_formulas`, `exactTripleProb_bonferroni_bracket`,
    `sum_exactTripleProb_eq_one`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Function

namespace Papers.arxiv_2302_09643

/-! ### Fiber Cardinalities and Fiberwise Equivalences -/

section Helpers

private def fiberCard {ι κ : Type*} [Fintype ι] [DecidableEq κ] (f : ι → κ) (b : κ) : ℕ :=
  (Finset.univ.filter fun i : ι ↦ f i = b).card

private theorem fiberCard_eq_ncard {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (f : ι → κ) (b : κ) :
    fiberCard f b = {i : ι | f i = b}.ncard := by
  have hset : {i : ι | f i = b} = ((Finset.univ.filter fun i : ι ↦ f i = b) : Set ι) := by
    ext i; simp
  rw [fiberCard, hset, Set.ncard_coe_finset]

private theorem exactMatchCount_eq_card_fiberCard {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (r : ℕ) (f : ι → κ) :
    exactMatchCount r f = (Finset.univ.filter fun b : κ ↦ fiberCard f b = r).card := by
  rw [exactMatchCount_eq_filter_card]; rfl

private theorem card_subtype_eq_fiberCard {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (f : ι → κ) (b : κ) :
    Fintype.card {i : ι // f i = b} = fiberCard f b := by
  rw [fiberCard, ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp)

private theorem sum_fiberCard_eq_card {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (f : ι → κ) :
    ∑ b : κ, fiberCard f b = Fintype.card ι := by
  classical
  have hdisj :
      ((Finset.univ : Finset κ) : Set κ).PairwiseDisjoint
        (fun b : κ ↦ Finset.univ.filter fun i : ι ↦ f i = b) :=
    fun b₁ _ b₂ _ hne ↦ Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
  have huniv :
      (Finset.univ.biUnion fun b : κ ↦ Finset.univ.filter fun i : ι ↦ f i = b) = Finset.univ := by
    ext i; simp
  simp only [fiberCard]
  rw [← Finset.card_biUnion hdisj, huniv, Finset.card_univ]

private theorem apply_eq_of_eq {ι α β : Type*} {p : α → ι} {q : β → ι}
    (τ : ∀ u : ι, {a : α // p a = u} ≃ {b : β // q b = u})
    {u v : ι} (huv : u = v) (x : {a : α // p a = u}) :
    (τ u x).1 = (τ v ⟨x.1, x.2.trans huv⟩).1 := by
  subst huv; rfl

private theorem symm_apply_eq_of_eq {ι α β : Type*} {p : α → ι} {q : β → ι}
    (τ : ∀ u : ι, {a : α // p a = u} ≃ {b : β // q b = u})
    {u v : ι} (huv : u = v) (y : {b : β // q b = u}) :
    ((τ u).symm y).1 = ((τ v).symm ⟨y.1, y.2.trans huv⟩).1 := by
  subst huv; rfl

private def fiberwiseEquiv {ι α β : Type*} (p : α → ι) (q : β → ι) :
    {σ : α ≃ β // ∀ a : α, q (σ a) = p a} ≃
      (∀ u : ι, {a : α // p a = u} ≃ {b : β // q b = u}) where
  toFun σ u :=
    { toFun := fun x ↦ ⟨σ.1 x.1, (σ.2 x.1).trans x.2⟩
      invFun := fun y ↦ ⟨σ.1.symm y.1, by
        have h := σ.2 (σ.1.symm y.1)
        rw [σ.1.apply_symm_apply, y.2] at h
        exact h.symm⟩
      left_inv := fun x ↦ Subtype.ext (σ.1.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (σ.1.apply_symm_apply y.1) }
  invFun τ :=
    ⟨{ toFun := fun a ↦ (τ (p a) ⟨a, rfl⟩).1
       invFun := fun b ↦ ((τ (q b)).symm ⟨b, rfl⟩).1
       left_inv := fun a ↦ by
         dsimp only
         have h := (τ (p a) ⟨a, rfl⟩).2
         rw [symm_apply_eq_of_eq τ h ⟨(τ (p a) ⟨a, rfl⟩).1, rfl⟩]
         exact congrArg Subtype.val ((τ (p a)).symm_apply_apply ⟨a, rfl⟩)
       right_inv := fun b ↦ by
         dsimp only
         have h := ((τ (q b)).symm ⟨b, rfl⟩).2
         rw [apply_eq_of_eq τ h ⟨((τ (q b)).symm ⟨b, rfl⟩).1, rfl⟩]
         exact congrArg Subtype.val ((τ (q b)).apply_symm_apply ⟨b, rfl⟩) },
     fun a ↦ (τ (p a) ⟨a, rfl⟩).2⟩
  left_inv σ := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  right_inv τ := by
    funext u; ext x
    dsimp only
    exact apply_eq_of_eq τ x.2 ⟨x.1, rfl⟩

private theorem card_fiberwiseEquiv {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Fintype β] (p : α → ι) (q : β → ι)
    [Fintype {σ : α ≃ β // ∀ a : α, q (σ a) = p a}]
    (hcard : ∀ u : ι, fiberCard p u = fiberCard q u) :
    Fintype.card {σ : α ≃ β // ∀ a : α, q (σ a) = p a} =
      ∏ u : ι, (fiberCard p u).factorial := by
  classical
  rw [Fintype.card_congr (fiberwiseEquiv p q), Fintype.card_pi]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  have heq : Fintype.card {a : α // p a = u} = Fintype.card {b : β // q b = u} := by
    rw [card_subtype_eq_fiberCard, card_subtype_eq_fiberCard, hcard u]
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq heq).symm),
    Fintype.card_perm, card_subtype_eq_fiberCard]

end Helpers

/-! ### McKinney's Occupancy-Profile Formula (Equation (6)) -/

section McKinney

private abbrev SlotDom (r : ℕ) (c : ℕ → ℕ) :=
  Σ i : Finset.Ico 1 r, Fin (c i.1) × Fin i.1

private abbrev SlotCod (r : ℕ) (c : ℕ → ℕ) :=
  Σ i : Finset.Ico 1 r, Fin (c i.1)

private theorem slotDom_ext {r : ℕ} {c : ℕ → ℕ} {x y : SlotDom r c}
    (h1 : x.1 = y.1) (h2 : x.2.1.val = y.2.1.val) (h3 : x.2.2.val = y.2.2.val) :
    x = y := by
  rcases x with ⟨i, m, t⟩
  rcases y with ⟨i', m', t'⟩
  dsimp only at h1 h2 h3
  subst h1
  cases Fin.ext h2
  cases Fin.ext h3
  rfl

private theorem slotCod_ext {r : ℕ} {c : ℕ → ℕ} {x y : SlotCod r c}
    (h1 : x.1 = y.1) (h2 : x.2.val = y.2.val) :
    x = y := by
  rcases x with ⟨i, m⟩
  rcases y with ⟨i', m'⟩
  dsimp only at h1 h2
  subst h1
  cases Fin.ext h2
  rfl

private theorem card_slotDom {n r : ℕ} {c : ℕ → ℕ}
    (hc_sum : ∑ i ∈ Finset.Ico 1 r, i * c i = n) :
    Fintype.card (SlotDom r c) = n := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [Finset.sum_coe_sort (Finset.Ico 1 r) (fun i ↦ c i * i)]
  simpa only [mul_comm] using hc_sum

private theorem card_slotCod (r : ℕ) (c : ℕ → ℕ) :
    Fintype.card (SlotCod r c) = ∑ i ∈ Finset.Ico 1 r, c i := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_coe_sort (Finset.Ico 1 r) c

private theorem fiberCard_slot_eq {n r : ℕ} {c : ℕ → ℕ}
    (eDom : Fin n ≃ SlotDom r c) (eCod : SlotCod r c ≃ Fin (∑ i ∈ Finset.Ico 1 r, c i))
    (u : Fin (∑ i ∈ Finset.Ico 1 r, c i)) :
    fiberCard (fun j : Fin n ↦ eCod ⟨(eDom j).1, (eDom j).2.1⟩) u = (eCod.symm u).1.1 := by
  rw [← card_subtype_eq_fiberCard]
  let e : {j : Fin n // eCod ⟨(eDom j).1, (eDom j).2.1⟩ = u} ≃ Fin (eCod.symm u).1.1 :=
    { toFun := fun j ↦
        have hq : (⟨(eDom j.1).1, (eDom j.1).2.1⟩ : SlotCod r c) = eCod.symm u :=
          eCod.injective (j.2.trans (eCod.apply_symm_apply u).symm)
        have hi : (eDom j.1).1.1 = (eCod.symm u).1.1 := congrArg (fun q : SlotCod r c ↦ q.1.1) hq
        Fin.cast hi (eDom j.1).2.2
      invFun := fun t ↦
        ⟨eDom.symm ⟨(eCod.symm u).1, (eCod.symm u).2, t⟩, by
          rw [Equiv.apply_symm_apply]
          exact eCod.apply_symm_apply u⟩
      left_inv := fun j ↦ by
        apply Subtype.ext; apply eDom.injective; rw [Equiv.apply_symm_apply]
        have hq : (⟨(eDom j.1).1, (eDom j.1).2.1⟩ : SlotCod r c) = eCod.symm u :=
          eCod.injective (j.2.trans (eCod.apply_symm_apply u).symm)
        have hi : (eDom j.1).1.1 = (eCod.symm u).1.1 := congrArg (fun q : SlotCod r c ↦ q.1.1) hq
        have h2 : (eCod.symm u).2.val = (eDom j.1).2.1.val := by
          rcases h1 : eCod.symm u with ⟨i', m'⟩
          rcases h2' : eDom j.1 with ⟨i, m, t⟩
          rw [h1, h2'] at hq; cases hq; rfl
        exact slotDom_ext (congrArg Sigma.fst hq).symm h2 (Fin.val_cast hi (eDom j.1).2.2)
      right_inv := fun t ↦ by
        ext
        simp only [Fin.val_cast]
        rw [Equiv.apply_symm_apply] }
  rw [Fintype.card_congr e, Fintype.card_fin]

private def mkSuppEquiv {n M K : ℕ} (slot : Fin n → Fin K)
    (hslot_pos : ∀ u : Fin K, 1 ≤ fiberCard slot u)
    (f : Fin n → Fin M) (b : Fin K ↪ Fin M)
    (hfib_eq : ∀ u : Fin K, fiberCard f (b u) = fiberCard slot u)
    (hsurj : ∀ y : Fin M, 0 < fiberCard f y → ∃ u : Fin K, b u = y) :
    Fin K ≃ {y : Fin M // 0 < fiberCard f y} where
  toFun u := ⟨b u, by rw [hfib_eq u]; exact hslot_pos u⟩
  invFun y := Classical.choose (hsurj y.1 y.2)
  left_inv u :=
    b.injective (Classical.choose_spec (hsurj (b u) (by rw [hfib_eq u]; exact hslot_pos u)))
  right_inv y := Subtype.ext (Classical.choose_spec (hsurj y.1 y.2))

private lemma fiberCard_pos_self {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (f : ι → κ) (j : ι) : 0 < fiberCard f (f j) :=
  Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩

private def mckinneyFiberEquiv {n M K : ℕ} (slot : Fin n → Fin K)
    (hslot_pos : ∀ u : Fin K, 1 ≤ fiberCard slot u)
    (f : Fin n → Fin M) :
    {p : Equiv.Perm (Fin n) × (Fin K ↪ Fin M) //
      (fun j ↦ p.2 (slot (p.1 j))) = f} ≃
    Σ b : {b₀ : Fin K ≃ {y : Fin M // 0 < fiberCard f y} //
        ∀ u : Fin K, fiberCard f (b₀ u).1 = fiberCard slot u},
      {σ : Equiv.Perm (Fin n) //
        ∀ j : Fin n, slot (σ j) = b.1.symm ⟨f j, fiberCard_pos_self f j⟩} where
  toFun p :=
    have hfib_eq : ∀ u : Fin K, fiberCard f (p.1.2 u) = fiberCard slot u := by
      intro u
      rw [← card_subtype_eq_fiberCard, ← card_subtype_eq_fiberCard]
      refine Fintype.card_congr
        { toFun := fun j ↦ ⟨p.1.1 j.1, p.1.2.injective ((congrFun p.2 j.1).trans j.2)⟩
          invFun := fun x ↦ ⟨p.1.1.symm x.1, by
            have h := congrFun p.2 (p.1.1.symm x.1)
            rw [p.1.1.apply_symm_apply, x.2] at h
            exact h.symm⟩
          left_inv := fun j ↦ Subtype.ext (p.1.1.symm_apply_apply j.1)
          right_inv := fun x ↦ Subtype.ext (p.1.1.apply_symm_apply x.1) }
    have hsurj : ∀ y : Fin M, 0 < fiberCard f y → ∃ u : Fin K, p.1.2 u = y := by
      intro y hy
      rw [fiberCard, Finset.card_pos] at hy
      obtain ⟨j, hj⟩ := hy
      exact ⟨slot (p.1.1 j), (congrFun p.2 j).trans (Finset.mem_filter.mp hj).2⟩
    let b₀ : Fin K ≃ {y : Fin M // 0 < fiberCard f y} :=
      mkSuppEquiv slot hslot_pos f p.1.2 hfib_eq hsurj
    ⟨⟨b₀, hfib_eq⟩, ⟨p.1.1, fun j ↦ by
      apply b₀.injective
      apply Subtype.ext
      rw [b₀.apply_symm_apply]
      exact congrFun p.2 j⟩⟩
  invFun q :=
    ⟨⟨q.2.1, ⟨fun u ↦ (q.1.1 u).1, fun u₁ u₂ hEq ↦ q.1.1.injective (Subtype.ext hEq)⟩⟩,
     funext fun j ↦ by
       dsimp only [Function.Embedding.coeFn_mk]
       rw [q.2.2 j]
       exact congrArg Subtype.val (q.1.1.apply_symm_apply _)⟩
  left_inv p := by
    apply Subtype.ext; ext j <;> rfl
  right_inv q := by
    rcases q with ⟨⟨b₀, hb₀⟩, ⟨σ, hσ⟩⟩
    have hb_eq :
        mkSuppEquiv slot hslot_pos f
          ⟨fun u ↦ (b₀ u).1, fun u₁ u₂ hEq ↦ b₀.injective (Subtype.ext hEq)⟩
          hb₀
          (fun y hy ↦ by
            rw [fiberCard, Finset.card_pos] at hy
            obtain ⟨j, hj⟩ := hy
            refine ⟨slot (σ j), ?_⟩
            rw [hσ j]
            exact (congrArg Subtype.val (b₀.apply_symm_apply _)).trans
              (Finset.mem_filter.mp hj).2) = b₀ := by
      ext u; rfl
    refine Sigma.ext (Subtype.ext hb_eq) ?_
    refine (Subtype.heq_iff_coe_eq (fun _ ↦ ?_)).mpr rfl
    dsimp only
    rw [hb_eq]

/-- McKinney's (1966) exact occupancy-profile formula (Equation `(6)` in `SenateBD.tex`):
for `1 ≤ r`, `0 < M`, and a multiplicity profile `c : ℕ → ℕ` with `∑_{i=1}^{r-1} i c_i = n`,
the probability under `uniformOn Set.univ` on `Fin n → Fin M` that every multiplicity
`1 ≤ i < r` occurs `c i` times and no value occurs `r` or more times equals
`mckinneyProfileProb n M r c`. -/
theorem prob_occupancyProfile_eq_mckinney {n M r : ℕ} (hr : 1 ≤ r) (hM : 0 < M)
    (c : ℕ → ℕ) (hc_sum : ∑ i ∈ Finset.Ico 1 r, i * c i = n) :
    (uniformOn (Set.univ : Set (Fin n → Fin M))).real
        {f | (∀ i ∈ Finset.Ico 1 r, exactMatchCount i f = c i) ∧
          ∀ b : Fin M, {j : Fin n | f j = b}.ncard < r} =
      mckinneyProfileProb n M r c := by
  classical
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  set K : ℕ := ∑ i ∈ Finset.Ico 1 r, c i
  let eDom : Fin n ≃ SlotDom r c := (Fintype.equivFinOfCardEq (card_slotDom hc_sum)).symm
  let eCod : SlotCod r c ≃ Fin K := Fintype.equivFinOfCardEq (card_slotCod r c)
  let slot : Fin n → Fin K := fun j ↦ eCod ⟨(eDom j).1, (eDom j).2.1⟩
  have hslot_card : ∀ u : Fin K, fiberCard slot u = (eCod.symm u).1.1 :=
    fiberCard_slot_eq eDom eCod
  have hslot_pos : ∀ u : Fin K, 1 ≤ fiberCard slot u := fun u ↦ by
    rw [hslot_card u]; exact (Finset.mem_Ico.mp (eCod.symm u).1.2).1
  have hslot_lt : ∀ u : Fin K, fiberCard slot u < r := fun u ↦ by
    rw [hslot_card u]; exact (Finset.mem_Ico.mp (eCod.symm u).1.2).2
  have hslot_prof : ∀ i ∈ Finset.Ico 1 r, fiberCard (fiberCard slot) i = c i := by
    intro i hi
    rw [← card_subtype_eq_fiberCard]
    let e : {u : Fin K // fiberCard slot u = i} ≃ Fin (c i) :=
      { toFun := fun u ↦
          have hi_eq : c (eCod.symm u.1).1.1 = c i :=
            congrArg c ((hslot_card u.1).symm.trans u.2)
          Fin.cast hi_eq (eCod.symm u.1).2
        invFun := fun m ↦
          ⟨eCod ⟨⟨i, hi⟩, m⟩, by rw [hslot_card, Equiv.symm_apply_apply]⟩
        left_inv := fun u ↦ by
          apply Subtype.ext; apply eCod.symm.injective
          have hi_eq : (eCod.symm u.1).1 = ⟨i, hi⟩ :=
            Subtype.ext ((hslot_card u.1).symm.trans u.2)
          have hi_val : c (eCod.symm u.1).1.1 = c i :=
            congrArg c ((hslot_card u.1).symm.trans u.2)
          rw [Equiv.symm_apply_apply]
          exact slotCod_ext hi_eq.symm (Fin.val_cast hi_val (eCod.symm u.1).2)
        right_inv := fun m ↦ by
          ext
          simp only [Fin.val_cast]
          rw [Equiv.symm_apply_apply] }
    rw [Fintype.card_congr e, Fintype.card_fin]
  let decE : DecidablePred (fun f : Fin n → Fin M ↦
      (∀ i ∈ Finset.Ico 1 r, exactMatchCount i f = c i) ∧
        ∀ b : Fin M, {j : Fin n | f j = b}.ncard < r) := Classical.decPred _
  let E : Finset (Fin n → Fin M) := @Finset.filter _ _ decE Finset.univ
  let Ω_ord : Finset (Equiv.Perm (Fin n) × (Fin K ↪ Fin M)) := Finset.univ
  let Φ : Equiv.Perm (Fin n) × (Fin K ↪ Fin M) → (Fin n → Fin M) :=
    fun p j ↦ p.2 (slot (p.1 j))
  have hmaps : ∀ p ∈ Ω_ord, Φ p ∈ E := by
    intro p _
    have hfib_p : ∀ y : Fin M,
        fiberCard (Φ p) y =
          if hy : ∃ u : Fin K, p.2 u = y then fiberCard slot (Classical.choose hy) else 0 := by
      intro y
      split_ifs with hy
      · obtain ⟨u₀, hu₀⟩ := hy
        have hu_eq : Classical.choose (⟨u₀, hu₀⟩ : ∃ u, p.2 u = y) = u₀ :=
          p.2.injective ((Classical.choose_spec (⟨u₀, hu₀⟩ : ∃ u, p.2 u = y)).trans hu₀.symm)
        rw [hu_eq, ← card_subtype_eq_fiberCard, ← card_subtype_eq_fiberCard]
        exact Fintype.card_congr
          { toFun := fun j ↦ ⟨p.1 j.1, p.2.injective (j.2.trans hu₀.symm)⟩
            invFun := fun x ↦ ⟨p.1.symm x.1, by simp [Φ, x.2, hu₀]⟩
            left_inv := fun j ↦ Subtype.ext (p.1.symm_apply_apply j.1)
            right_inv := fun x ↦ Subtype.ext (p.1.apply_symm_apply x.1) }
      · rw [fiberCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ hEq
        exact hy ⟨slot (p.1 j), hEq⟩
    refine (@Finset.mem_filter _ _ decE _ _).mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_, fun y ↦ ?_⟩
    · rw [exactMatchCount_eq_card_fiberCard, ← hslot_prof i hi, fiberCard]
      have hex : ∀ y ∈ Finset.univ.filter (fun y : Fin M ↦ fiberCard (Φ p) y = i),
          ∃ u : Fin K, p.2 u = y := by
        intro y hy
        by_contra hno
        have h0 := hfib_p y; rw [dite_eq_right hno] at h0
        have h1 := (Finset.mem_filter.mp hy).2
        have hi1 := (Finset.mem_Ico.mp hi).1
        omega
      refine Finset.card_bij (fun y hy ↦ Classical.choose (hex y hy))
        (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h0 := hfib_p y; rw [dite_eq_left (hex y hy)] at h0
          exact h0.symm.trans (Finset.mem_filter.mp hy).2⟩)
        (fun y₁ hy₁ y₂ hy₂ hEq ↦ (Classical.choose_spec (hex y₁ hy₁)).symm.trans
          ((congrArg p.2 hEq).trans (Classical.choose_spec (hex y₂ hy₂))))
        (fun u hu ↦ ⟨p.2 u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hfib_p (p.2 u), dite_eq_left ⟨u, rfl⟩]
          have hu' : Classical.choose (⟨u, rfl⟩ : ∃ u', p.2 u' = p.2 u) = u :=
            p.2.injective (Classical.choose_spec (⟨u, rfl⟩ : ∃ u', p.2 u' = p.2 u))
          rw [hu', (Finset.mem_filter.mp hu).2]⟩,
          p.2.injective (Classical.choose_spec (p := fun u' ↦ p.2 u' = p.2 u) ⟨u, rfl⟩)⟩)
    · rw [← fiberCard_eq_ncard, hfib_p y]
      split_ifs with hy
      · exact hslot_lt _
      · omega
  have hfiber : ∀ f ∈ E,
      (Ω_ord.filter fun p ↦ Φ p = f).card =
        ∏ i ∈ Finset.Ico 1 r, (c i).factorial * i.factorial ^ (c i) := by
    intro f hf
    obtain ⟨hf_cnt, hf_lt⟩ := ((@Finset.mem_filter _ _ decE _ _).mp hf).2
    have hf_lt' : ∀ y : Fin M, fiberCard f y < r := fun y ↦ by
      rw [fiberCard_eq_ncard]; exact hf_lt y
    have hcard_sub :
        (Ω_ord.filter fun p ↦ Φ p = f).card =
          Fintype.card {p : Equiv.Perm (Fin n) × (Fin K ↪ Fin M) // Φ p = f} := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
          invFun := fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, p.2⟩⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
    rw [hcard_sub, Fintype.card_congr (mckinneyFiberEquiv slot hslot_pos f), Fintype.card_sigma]
    have hsupp_prof : ∀ i ∈ Finset.Ico 1 r,
        fiberCard (fun y : {y : Fin M // 0 < fiberCard f y} ↦ fiberCard f y.1) i = c i := by
      intro i hi
      rw [← hf_cnt i hi, exactMatchCount_eq_card_fiberCard, fiberCard]
      refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
      · intro y hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
      · intro y₁ _ y₂ _ hEq; exact Subtype.ext hEq
      · intro y hy
        have hfy : fiberCard f y = i := (Finset.mem_filter.mp hy).2
        have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        refine ⟨⟨y, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfy⟩, rfl⟩
    have hb_card :
        Fintype.card {b₀ : Fin K ≃ {y : Fin M // 0 < fiberCard f y} //
          ∀ u : Fin K, fiberCard f (b₀ u).1 = fiberCard slot u} =
          ∏ i ∈ Finset.Ico 1 r, (c i).factorial := by
      let p_slot : Fin K → Finset.Ico 1 r := fun u ↦
        ⟨fiberCard slot u, Finset.mem_Ico.mpr ⟨hslot_pos u, hslot_lt u⟩⟩
      let q_supp : {y : Fin M // 0 < fiberCard f y} → Finset.Ico 1 r := fun y ↦
        ⟨fiberCard f y.1, Finset.mem_Ico.mpr ⟨y.2, hf_lt' y.1⟩⟩
      have heq_sub :
          {b₀ : Fin K ≃ {y : Fin M // 0 < fiberCard f y} //
            ∀ u : Fin K, fiberCard f (b₀ u).1 = fiberCard slot u} ≃
          {b₀ : Fin K ≃ {y : Fin M // 0 < fiberCard f y} //
            ∀ u : Fin K, q_supp (b₀ u) = p_slot u} :=
        Equiv.subtypeEquivRight fun _ ↦
          ⟨fun h u ↦ Subtype.ext (h u), fun h u ↦ congrArg Subtype.val (h u)⟩
      have hp_slot_eq : ∀ i : Finset.Ico 1 r, fiberCard p_slot i =
        fiberCard (fiberCard slot) i.1 := by
        intro i
        rw [← card_subtype_eq_fiberCard, ← card_subtype_eq_fiberCard]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun u ↦
          ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩)
      have hcard_pq : ∀ i : Finset.Ico 1 r, fiberCard p_slot i = fiberCard q_supp i := by
        intro i
        have h2 : fiberCard q_supp i =
            fiberCard (fun y : {y : Fin M // 0 < fiberCard f y} ↦ fiberCard f y.1) i.1 := by
          rw [← card_subtype_eq_fiberCard, ← card_subtype_eq_fiberCard]
          exact Fintype.card_congr (Equiv.subtypeEquivRight fun y ↦
            ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩)
        rw [hp_slot_eq i, h2, hslot_prof i.1 i.2, hsupp_prof i.1 i.2]
      rw [Fintype.card_congr heq_sub, card_fiberwiseEquiv p_slot q_supp hcard_pq]
      have hterm : ∀ i : Finset.Ico 1 r, (fiberCard p_slot i).factorial = (c i.1).factorial :=
        fun i ↦ by rw [hp_slot_eq i, hslot_prof i.1 i.2]
      simp_rw [hterm]
      exact Finset.prod_coe_sort (Finset.Ico 1 r) (fun i ↦ (c i).factorial)
    have hσ_card : ∀ b : {b₀ : Fin K ≃ {y : Fin M // 0 < fiberCard f y} //
        ∀ u : Fin K, fiberCard f (b₀ u).1 = fiberCard slot u},
        Fintype.card {σ : Equiv.Perm (Fin n) //
          ∀ j : Fin n, slot (σ j) = b.1.symm ⟨f j, fiberCard_pos_self f j⟩} =
          ∏ i ∈ Finset.Ico 1 r, i.factorial ^ (c i) := by
      intro b
      let p_f : Fin n → Fin K := fun j ↦ b.1.symm ⟨f j, fiberCard_pos_self f j⟩
      have hp_card : ∀ u : Fin K, fiberCard p_f u = fiberCard slot u := by
        intro u
        rw [← b.2 u, ← card_subtype_eq_fiberCard, ← card_subtype_eq_fiberCard]
        exact Fintype.card_congr
          { toFun := fun j ↦ ⟨j.1, by
              have h1 := congrArg (fun v : Fin K ↦ (b.1 v).1) j.2
              have h2 := congrArg Subtype.val (b.1.apply_symm_apply ⟨f j.1,
                fiberCard_pos_self f j.1⟩)
              exact h2.symm.trans h1⟩
            invFun := fun j ↦ ⟨j.1, by
              apply b.1.injective; apply Subtype.ext
              rw [b.1.apply_symm_apply]; exact j.2⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext rfl }
      rw [card_fiberwiseEquiv p_f slot hp_card]
      simp_rw [hp_card, hslot_card]
      rw [Fintype.prod_equiv eCod.symm (fun x : Fin K ↦ (eCod.symm x).1.1.factorial)
        (fun q : SlotCod r c ↦ q.1.1.factorial) (fun _ ↦ rfl), Fintype.prod_sigma]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact Finset.prod_coe_sort (Finset.Ico 1 r) (fun i ↦ i.factorial ^ (c i))
    simp_rw [hσ_card, Finset.sum_const, Finset.card_univ, hb_card, smul_eq_mul,
      Finset.prod_mul_distrib]
  have hcount : Ω_ord.card =
      E.card * ∏ i ∈ Finset.Ico 1 r, (c i).factorial * i.factorial ^ (c i) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber,
      Finset.sum_const, smul_eq_mul]
  have hΩ_card : Ω_ord.card = n.factorial * M.descFactorial K := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  have hE_set :
      {f : Fin n → Fin M | (∀ i ∈ Finset.Ico 1 r, exactMatchCount i f = c i) ∧
        ∀ b : Fin M, {j : Fin n | f j = b}.ncard < r} = (E : Set (Fin n → Fin M)) := by
    ext f
    exact ⟨fun h ↦ Finset.mem_coe.mpr
        ((@Finset.mem_filter _ _ decE _ _).mpr ⟨Finset.mem_univ f, h⟩),
      fun h ↦ ((@Finset.mem_filter _ _ decE _ _).mp (Finset.mem_coe.mp h)).2⟩
  rw [hE_set, Finset.uniformOn_univ_real_finset E, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, mckinneyProfileProb_def]
  have hcountR : (n.factorial : ℝ) * (M.descFactorial K : ℝ) =
      (E.card : ℝ) *
        ∏ i ∈ Finset.Ico 1 r, ((c i).factorial : ℝ) * ((i.factorial : ℝ) ^ (c i)) := by
    have h := hΩ_card.symm.trans hcount
    exact_mod_cast h
  have hden1 :
      (∏ i ∈ Finset.Ico 1 r, ((c i).factorial : ℝ) * ((i.factorial : ℝ) ^ (c i))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    have h1 : ((c i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    have h2 : ((i.factorial : ℝ) ^ (c i)) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
    exact mul_ne_zero h1 h2
  have hden2 : ((M : ℝ) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hM.ne')
  push_cast
  field_simp [hden1, hden2]
  linear_combination hcountR.symm

/-- Extension of a restricted multiplicity profile `c : Finset.Ico 1 r → ℕ` by `0` outside
`Finset.Ico 1 r`. -/
@[expose] def extendMultiplicityProfile (r : ℕ) (c : Finset.Ico 1 r → ℕ) (i : ℕ) : ℕ :=
  if hi : i ∈ Finset.Ico 1 r then c ⟨i, hi⟩ else 0

theorem extendMultiplicityProfile_def (r : ℕ) (c : Finset.Ico 1 r → ℕ) :
    extendMultiplicityProfile r c =
      fun i ↦ if hi : i ∈ Finset.Ico 1 r then c ⟨i, hi⟩ else 0 :=
  rfl

@[simp, grind =]
theorem extendMultiplicityProfile_apply_of_mem {r : ℕ} (c : Finset.Ico 1 r → ℕ)
    {i : ℕ} (hi : i ∈ Finset.Ico 1 r) :
    extendMultiplicityProfile r c i = c ⟨i, hi⟩ :=
  dite_eq_left hi

@[simp, grind =]
theorem extendMultiplicityProfile_apply_of_notMem {r : ℕ} (c : Finset.Ico 1 r → ℕ)
    {i : ℕ} (hi : i ∉ Finset.Ico 1 r) :
    extendMultiplicityProfile r c i = 0 :=
  dite_eq_right hi

/-- Finite set of bounded multiplicity profiles `c : Finset.Ico 1 r → ℕ` satisfying
`∑ i : Finset.Ico 1 r, i.1 * c i = n`. -/
@[expose] def boundedMultiplicityProfiles (n r : ℕ) : Finset (Finset.Ico 1 r → ℕ) :=
  ((Finset.univ : Finset (Finset.Ico 1 r → Fin (n + 1))).image
      (fun c i ↦ (c i).1)).filter
    (fun c ↦ ∑ i : Finset.Ico 1 r, i.1 * c i = n)

theorem boundedMultiplicityProfiles_def (n r : ℕ) :
    boundedMultiplicityProfiles n r =
      ((Finset.univ : Finset (Finset.Ico 1 r → Fin (n + 1))).image
          (fun c i ↦ (c i).1)).filter
        (fun c ↦ ∑ i : Finset.Ico 1 r, i.1 * c i = n) :=
  rfl

@[simp, grind =]
theorem mem_boundedMultiplicityProfiles_iff {n r : ℕ} {c : Finset.Ico 1 r → ℕ} :
    c ∈ boundedMultiplicityProfiles n r ↔
      (∀ i : Finset.Ico 1 r, c i ≤ n) ∧ ∑ i : Finset.Ico 1 r, i.1 * c i = n := by
  simp only [boundedMultiplicityProfiles_def, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨c', hc'⟩, hsum⟩ ↦ ⟨fun i ↦ ?_, hsum⟩, fun ⟨hle, hsum⟩ ↦ ⟨?_, hsum⟩⟩
  · rw [← hc']; exact Nat.lt_succ_iff.mp (c' i).2
  · refine ⟨fun i ↦ ⟨c i, Nat.lt_succ_of_le (hle i)⟩, rfl⟩

/-- Summation of McKinney's occupancy-profile probabilities over all multiplicity profiles of `n`
into parts `< r` equals the probability `ℙ(G_r^c)` that no birthday occurs `r` or more times. -/
theorem prob_no_r_match_eq_sum_mckinney {n M r : ℕ} (hr : 1 ≤ r) (hM : 0 < M) :
    ∑ c ∈ boundedMultiplicityProfiles n r,
        mckinneyProfileProb n M r (extendMultiplicityProfile r c) =
      (uniformOn (Set.univ : Set (Fin n → Fin M))).real
        {f | ∀ b : Fin M, {j : Fin n | f j = b}.ncard < r} := by
  classical
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let G : Finset (Fin n → Fin M) :=
    Finset.univ.filter fun f : Fin n → Fin M ↦ ∀ b : Fin M, {j : Fin n | f j = b}.ncard < r
  let prof : (Fin n → Fin M) → (Finset.Ico 1 r → ℕ) :=
    fun f i ↦ exactMatchCount i.1 f
  have hmaps : ∀ f ∈ G, prof f ∈ boundedMultiplicityProfiles n r := by
    intro f hf
    have hf_lt : ∀ b : Fin M, fiberCard f b < r := fun b ↦ by
      rw [fiberCard_eq_ncard]; exact (Finset.mem_filter.mp hf).2 b
    have hsum : ∑ i : Finset.Ico 1 r, i.1 * prof f i = n := by
      have hpart :
          ∑ b : Fin M, fiberCard f b =
            ∑ i ∈ Finset.Ico 1 r,
              ∑ b ∈ Finset.univ.filter (fun b : Fin M ↦ fiberCard f b = i), fiberCard f b := by
        have hdisj :
            ((Finset.Ico 1 r : Finset ℕ) : Set ℕ).PairwiseDisjoint
              (fun i : ℕ ↦ Finset.univ.filter fun b : Fin M ↦ fiberCard f b = i) :=
          fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦
            hne ((Finset.mem_filter.mp hb₁).2.symm.trans (Finset.mem_filter.mp hb₂).2)
        rw [← Finset.sum_biUnion hdisj]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb_not ↦ ?_
        by_contra hb_ne
        apply hb_not
        refine Finset.mem_biUnion.mpr ⟨fiberCard f b, ?_,
          Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩⟩
        exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hb_ne, hf_lt b⟩
      calc
        ∑ i : Finset.Ico 1 r, i.1 * prof f i
          = ∑ i ∈ Finset.Ico 1 r, i * exactMatchCount i f :=
              Finset.sum_coe_sort (Finset.Ico 1 r) (fun i ↦ i * exactMatchCount i f)
        _ = ∑ i ∈ Finset.Ico 1 r,
              ∑ b ∈ Finset.univ.filter (fun b : Fin M ↦ fiberCard f b = i), fiberCard f b := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [exactMatchCount_eq_card_fiberCard,
              Finset.sum_congr rfl (fun b hb ↦ (Finset.mem_filter.mp hb).2),
              Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ b : Fin M, fiberCard f b := hpart.symm
        _ = n := by rw [sum_fiberCard_eq_card, Fintype.card_fin]
    rw [mem_boundedMultiplicityProfiles_iff]
    refine ⟨fun i ↦ ?_, hsum⟩
    have hi1 : 1 ≤ i.1 := (Finset.mem_Ico.mp i.2).1
    exact (Nat.le_mul_of_pos_left _ (by omega)).trans
      ((Finset.single_le_sum (f := fun j : Finset.Ico 1 r ↦ j.1 * prof f j)
        (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum)
  have hG_set :
      {f : Fin n → Fin M | ∀ b : Fin M, {j : Fin n | f j = b}.ncard < r} =
        (G : Set (Fin n → Fin M)) := by
    ext f; simp [G]
  rw [hG_set, Finset.uniformOn_univ_real_finset G, Finset.card_eq_sum_card_fiberwise hmaps,
    Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  obtain ⟨_, hsum_c⟩ := mem_boundedMultiplicityProfiles_iff.mp hc
  have hsum_ext : ∑ i ∈ Finset.Ico 1 r, i * extendMultiplicityProfile r c i = n := by
    rw [← Finset.sum_coe_sort (Finset.Ico 1 r)
      (fun i ↦ i * extendMultiplicityProfile r c i)]
    simpa [extendMultiplicityProfile_apply_of_mem] using hsum_c
  have hfib_eq :
      (G.filter fun f ↦ prof f = c) =
        Finset.univ.filter fun f : Fin n → Fin M ↦
          (∀ i ∈ Finset.Ico 1 r, exactMatchCount i f = extendMultiplicityProfile r c i) ∧
            ∀ b : Fin M, {j : Fin n | f j = b}.ncard < r := by
    ext f
    simp only [G, prof, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hlt, hprof⟩ ↦ ⟨fun i hi ↦ ?_, hlt⟩, fun ⟨hext, hlt⟩ ↦ ⟨hlt, ?_⟩⟩
    · rw [extendMultiplicityProfile_apply_of_mem c hi]
      exact congrFun hprof ⟨i, hi⟩
    · funext ⟨i, hi⟩
      exact (hext i hi).trans (extendMultiplicityProfile_apply_of_mem c hi)
  have hfib_prob :
      ((G.filter fun f ↦ prof f = c).card : ℝ) / (Fintype.card (Fin n → Fin M) : ℝ) =
        (uniformOn (Set.univ : Set (Fin n → Fin M))).real
          {f | (∀ i ∈ Finset.Ico 1 r,
              exactMatchCount i f = extendMultiplicityProfile r c i) ∧
            ∀ b : Fin M, {j : Fin n | f j = b}.ncard < r} := by
    rw [← Finset.uniformOn_univ_real_finset (G.filter fun f ↦ prof f = c), hfib_eq]
    congr 1; ext f; simp
  rw [hfib_prob]
  exact (prob_occupancyProfile_eq_mckinney hr hM (extendMultiplicityProfile r c) hsum_ext).symm

/-- Complement identity for McKinney's `r`-fold birthday problem (`SenateBD.tex`, lines 319–324):
for `1 ≤ r` and `0 < M`, the probability `ℙ(G_r)` that at least one birthday occurs `r` or more
times among `n` people with `M` possible birthdays equals
`1 - ∑ c ∈ boundedMultiplicityProfiles n r,`
`mckinneyProfileProb n M r (extendMultiplicityProfile r c)`. -/
theorem prob_exists_r_match_eq_one_sub_sum_mckinney {n M r : ℕ} (hr : 1 ≤ r) (hM : 0 < M) :
    (uniformOn (Set.univ : Set (Fin n → Fin M))).real
        {f | ∃ b : Fin M, r ≤ {j : Fin n | f j = b}.ncard} =
      1 - ∑ c ∈ boundedMultiplicityProfiles n r,
        mckinneyProfileProb n M r (extendMultiplicityProfile r c) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hcompl : {f : Fin n → Fin M | ∃ b : Fin M, r ≤ {j : Fin n | f j = b}.ncard} =
      {f : Fin n → Fin M | ∀ b : Fin M, {j : Fin n | f j = b}.ncard < r}ᶜ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, not_lt]
  rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
    prob_no_r_match_eq_sum_mckinney hr hM]

end McKinney

/-! ### Exact Distribution of the Number of Triple Birthdays `τ_k(n, d)` -/

section TripleDistribution

private theorem three_mul_exactMatchCount_le {n d : ℕ} (f : Fin n → Fin d) :
    3 * exactMatchCount 3 f ≤ n := by
  classical
  rw [exactMatchCount_eq_card_fiberCard]
  let B₃ := Finset.univ.filter fun b : Fin d ↦ fiberCard f b = 3
  calc
    3 * B₃.card = ∑ _b ∈ B₃, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ b ∈ B₃, fiberCard f b :=
        Finset.sum_congr rfl fun b hb ↦ ((Finset.mem_filter.mp hb).2).symm
    _ ≤ ∑ b : Fin d, fiberCard f b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B₃) (fun _ _ _ ↦ Nat.zero_le _)
    _ = n := by rw [sum_fiberCard_eq_card, Fintype.card_fin]

/-- If `n < 3 * k` or `d < k`, there cannot be `k` triple birthdays among `n` people with `d`
possible birthdays, so `τ_k(n, d) = 0`. -/
theorem exactTripleProb_eq_zero_of_lt {n d k : ℕ} (h : n < 3 * k ∨ d < k) :
    exactTripleProb n d k = 0 := by
  classical
  have hempty : {f : Fin n → Fin d | exactMatchCount 3 f = k} = ∅ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hcnt
    have h1 := three_mul_exactMatchCount_le f
    have h2 : exactMatchCount 3 f ≤ d := by
      rw [exactMatchCount_eq_card_fiberCard]
      calc (Finset.univ.filter fun b : Fin d ↦ fiberCard f b = 3).card
          ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ _
        _ = d := Fintype.card_fin d
    omega
  rw [exactTripleProb_def, hempty, measureReal_empty]

private theorem exactTripleProb_zero_zero_zero : exactTripleProb 0 0 0 = 1 := by
  classical
  let E₀ : Finset (Fin 0 → Fin 0) :=
    Finset.univ.filter fun g : Fin 0 → Fin 0 ↦ exactMatchCount 3 g = 0
  have hE₀_set :
      {g : Fin 0 → Fin 0 | exactMatchCount 3 g = 0} = (E₀ : Set (Fin 0 → Fin 0)) := by
    ext g
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, E₀, Finset.mem_filter, Finset.mem_univ, true_and]
  have hE₀_one : E₀.card = 1 := by
    have huniv : E₀ = Finset.univ := by
      ext g
      simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and,
        exactMatchCount_eq_card_fiberCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact iff_true_intro fun y _ ↦ Fin.elim0 y
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
  rw [exactTripleProb_def, hE₀_set, Finset.uniformOn_univ_real_finset E₀, hE₀_one,
    Fintype.card_fun, Fintype.card_fin, pow_zero]
  simp

private lemma exactMatchCount_three_of_fiberCard_iff {n d k : ℕ} (hkd : k ≤ d)
    {f : Fin n → Fin d} (hfib : ∀ b : Fin d, fiberCard f b = 3 ↔ b.1 < k) :
    exactMatchCount 3 f = k := by
  classical
  rw [exactMatchCount_eq_card_fiberCard, ← Finset.card_range k]
  refine Finset.card_bij (fun b _ ↦ b.1)
    (fun b hb ↦ Finset.mem_range.mpr ((hfib b).mp (Finset.mem_filter.mp hb).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hkd⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfib _).mpr (Finset.mem_range.mp hm)⟩, rfl⟩)

private lemma card_filter_fin_eq {n m : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (φ : Fin m → Fin n) (hinj : Function.Injective φ)
    (hiff : ∀ i : Fin n, P i ↔ ∃ t : Fin m, φ t = i) :
    (Finset.univ.filter P).card = m := by
  have h : Finset.univ.filter P = Finset.univ.image φ := by
    ext i; simp [hiff]
  rw [h, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Exact positivity characterization for `τ_k(n, d)`: `0 < exactTripleProb n d k` if and only
if either `(n, d) = (3 * k, k)` or `3 * k ≤ n`, `k < d`, and `(n, d) ≠ (3 * k + 3, k + 1)`. -/
theorem exactTripleProb_pos_iff {n d k : ℕ} :
    0 < exactTripleProb n d k ↔
      (n = 3 * k ∧ d = k) ∨ (3 * k ≤ n ∧ k < d ∧ ¬ (n = 3 * k + 3 ∧ d = k + 1)) := by
  classical
  constructor
  · intro hpos
    have hne : {f : Fin n → Fin d | exactMatchCount 3 f = k}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [exactTripleProb_def, hempty, measureReal_empty] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨f, hf⟩ := hne
    have hk3 : 3 * k ≤ n := by rw [← hf]; exact three_mul_exactMatchCount_le f
    let B₃ : Finset (Fin d) := Finset.univ.filter fun b : Fin d ↦ fiberCard f b = 3
    have hB₃ : B₃.card = k := by rw [← hf, exactMatchCount_eq_card_fiberCard]
    have hkd : k ≤ d := by
      rw [← hB₃]; exact (Finset.card_le_univ B₃).trans_eq (Fintype.card_fin d)
    have hsumB₃ : ∑ b ∈ B₃, fiberCard f b = 3 * k := by
      rw [Finset.sum_congr rfl (fun b hb ↦ (Finset.mem_filter.mp hb).2),
        Finset.sum_const, hB₃, smul_eq_mul, mul_comm]
    rcases eq_or_lt_of_le hkd with rfl | hdk
    · refine Or.inl ⟨?_, rfl⟩
      have huniv : B₃ = Finset.univ :=
        Finset.eq_univ_of_card B₃ (by rw [hB₃, Fintype.card_fin])
      calc
        n = ∑ b : Fin k, fiberCard f b :=
          ((sum_fiberCard_eq_card f).trans (Fintype.card_fin n)).symm
        _ = ∑ b ∈ B₃, fiberCard f b := by rw [huniv]
        _ = 3 * k := hsumB₃
    · refine Or.inr ⟨hk3, hdk, ?_⟩
      rintro ⟨rfl, rfl⟩
      let R : Finset (Fin (k + 1)) := Finset.univ \ B₃
      have hR_card : R.card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hB₃]
        omega
      obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.mp hR_card
      have hb₀_not : b₀ ∉ B₃ :=
        (Finset.mem_sdiff.mp (hb₀ ▸ Finset.mem_singleton_self b₀)).2
      have hsplit :
          (∑ b : Fin (k + 1), fiberCard f b) =
            (∑ b ∈ B₃, fiberCard f b) + ∑ b ∈ R, fiberCard f b := by
        rw [← Finset.sum_union disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      have hsum_all : ∑ b : Fin (k + 1), fiberCard f b = 3 * k + 3 :=
        (sum_fiberCard_eq_card f).trans (Fintype.card_fin (3 * k + 3))
      rw [hsum_all, hsumB₃, hb₀, Finset.sum_singleton] at hsplit
      exact hb₀_not (Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, by omega⟩)
  · intro h
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · obtain ⟨rfl, rfl⟩ : n = 0 ∧ k = 0 := by omega
      rw [exactTripleProb_zero_zero_zero]
      exact zero_lt_one
    have hk3 : 3 * k ≤ n := by omega
    have hkd : k ≤ d := by omega
    let f : Fin n → Fin d := fun i ↦
      if hi : i.1 < 3 * k then
        ⟨i.1 / 3, lt_of_lt_of_le
          ((Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr (by omega)) hkd⟩
      else if hk1 : n = 3 * k + 3 ∧ i.1 ≠ 3 * k ∧ k + 1 < d then ⟨k + 1, hk1.2.2⟩
      else if hk : k < d then ⟨k, hk⟩
      else ⟨0, hd_pos⟩
    have hf : exactMatchCount 3 f = k := by
      refine exactMatchCount_three_of_fiberCard_iff hkd fun b ↦ ?_
      have hzero : (∀ i : Fin n, f i ≠ b) → fiberCard f b ≠ 3 := fun hempty ↦ by
        rw [fiberCard, Finset.filter_eq_empty_iff.mpr (fun i _ ↦ hempty i), Finset.card_empty]
        decide
      by_cases hb : b.1 < k
      · suffices hcard : fiberCard f b = 3 from iff_of_true hcard hb
        have htr : (Finset.univ.filter fun i : Fin n ↦ f i = b) =
            {⟨3 * b.1, by omega⟩, ⟨3 * b.1 + 1, by omega⟩, ⟨3 * b.1 + 2, by omega⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, f]
          split_ifs <;> simp only [Fin.ext_iff] <;> omega
        rw [fiberCard, htr, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
          Finset.card_pair (by simp [Fin.ext_iff])]
      · suffices hcard : fiberCard f b ≠ 3 from iff_of_false hcard hb
        by_cases hn_eq : n = 3 * k
        · exact hzero fun i hi ↦ by
            dsimp only [f] at hi
            split_ifs at hi <;> simp only [Fin.ext_iff] at hi <;> omega
        · have hdk : k < d := by omega
          by_cases hn3 : n = 3 * k + 3
          · have hdk1 : k + 1 < d := by omega
            by_cases hbk : b.1 = k
            · have hsg : (Finset.univ.filter fun i : Fin n ↦ f i = b) = {⟨3 * k, by omega⟩} := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f]
                split_ifs <;> simp only [Fin.ext_iff] <;> omega
              rw [fiberCard, hsg, Finset.card_singleton]; decide
            · by_cases hbk1 : b.1 = k + 1
              · have hpr : (Finset.univ.filter fun i : Fin n ↦ f i = b) =
                    {⟨3 * k + 1, by omega⟩, ⟨3 * k + 2, by omega⟩} := by
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Finset.mem_singleton, f]
                  split_ifs <;> simp only [Fin.ext_iff] <;> omega
                rw [fiberCard, hpr, Finset.card_pair (by simp [Fin.ext_iff])]; decide
              · exact hzero fun i hi ↦ by
                  dsimp only [f] at hi
                  split_ifs at hi <;> simp only [Fin.ext_iff] at hi <;> omega
          · by_cases hbk : b.1 = k
            · suffices hm : fiberCard f b = n - 3 * k by omega
              refine card_filter_fin_eq _
                (fun t : Fin (n - 3 * k) ↦ ⟨3 * k + t.1, by omega⟩)
                (fun t₁ t₂ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
                fun i ↦ ⟨fun hi ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
              · have hik : 3 * k ≤ i.1 := by
                  dsimp only [f] at hi
                  split_ifs at hi <;> simp only [Fin.ext_iff] at hi <;> omega
                exact ⟨⟨i.1 - 3 * k, by omega⟩,
                  Fin.ext (by change 3 * k + (i.1 - 3 * k) = i.1; omega)⟩
              · subst ht
                have hlt : ¬ (3 * k + t.1 < 3 * k) := by omega
                simp [f, hlt, hn3, hdk, Fin.ext_iff, hbk]
            · exact hzero fun i hi ↦ by
                dsimp only [f] at hi
                split_ifs at hi <;> simp only [Fin.ext_iff] at hi <;> omega
    let _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    let E : Finset (Fin n → Fin d) :=
      Finset.univ.filter fun g : Fin n → Fin d ↦ exactMatchCount 3 g = k
    have hE_set : {g : Fin n → Fin d | exactMatchCount 3 g = k} = (E : Set (Fin n → Fin d)) := by
      ext g; simp [E]
    have hE_pos : 0 < E.card :=
      Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩⟩
    rw [exactTripleProb_def, hE_set, Finset.uniformOn_univ_real_finset E]
    exact div_pos (Nat.cast_pos.mpr hE_pos) (Nat.cast_pos.mpr Fintype.card_pos)

/-- Exact vanishing characterization for `τ_k(n, d)`: `exactTripleProb n d k = 0` if and only
if neither `(n, d) = (3 * k, k)` nor `3 * k ≤ n`, `k < d`, and `(n, d) ≠ (3 * k + 3, k + 1)`
holds. -/
theorem exactTripleProb_eq_zero_iff {n d k : ℕ} :
    exactTripleProb n d k = 0 ↔
      ¬ ((n = 3 * k ∧ d = k) ∨ (3 * k ≤ n ∧ k < d ∧ ¬ (n = 3 * k + 3 ∧ d = k + 1))) := by
  rw [← exactTripleProb_pos_iff, not_lt]
  have hnn : 0 ≤ exactTripleProb n d k := by
    rw [exactTripleProb_def]
    exact measureReal_nonneg
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h hnn⟩

private def disjointTripleFamilies (n k : ℕ) : Finset (Finset (Finset (Fin n))) :=
  Finset.univ.filter fun 𝒜 : Finset (Finset (Fin n)) ↦
    𝒜.card = k ∧ (∀ S ∈ 𝒜, S.card = 3) ∧
      ∀ S₁ ∈ 𝒜, ∀ S₂ ∈ 𝒜, S₁ ≠ S₂ → Disjoint S₁ S₂

private theorem card_biUnion_disjointTripleFamily {n k : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ∈ disjointTripleFamilies n k) :
    (𝒜.biUnion id).card = 3 * k := by
  simp only [disjointTripleFamilies, Finset.mem_filter, Finset.mem_univ, true_and] at h𝒜
  obtain ⟨hcard, h3, hdisj⟩ := h𝒜
  change (𝒜.biUnion fun S ↦ S).card = 3 * k
  rw [Finset.card_biUnion (fun S₁ hS₁ S₂ hS₂ hne ↦ hdisj S₁ hS₁ S₂ hS₂ hne),
    Finset.sum_congr rfl (fun S hS ↦ h3 S hS), Finset.sum_const, hcard, smul_eq_mul, mul_comm]

private def exactTripleSet {n d : ℕ} (f : Fin n → Fin d) :
    Finset (Finset (Fin n)) :=
  @Finset.filter _ (fun S : Finset (Fin n) ↦ S.card = 3 ∧ f ∈ exactSubsetMatchEvent S)
    (Classical.decPred _) Finset.univ

private theorem mem_exactTripleSet_iff {n d : ℕ} (f : Fin n → Fin d) (S : Finset (Fin n)) :
    S ∈ exactTripleSet f ↔ S.card = 3 ∧ f ∈ exactSubsetMatchEvent S := by
  rw [exactTripleSet, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ S, h⟩⟩

private theorem card_exactTripleSet {n d : ℕ} (f : Fin n → Fin d) :
    (exactTripleSet f).card = exactMatchCount 3 f := by
  classical
  have hcast := exactMatchCount_cast_eq_sum_subsetIndicator (by decide : 1 ≤ 3) f
  have hsum :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = 3),
        Set.indicator (exactSubsetMatchEvent S) (fun _ ↦ (1 : ℝ)) f) =
        ((exactTripleSet f).card : ℝ) := by
    rw [exactTripleSet, Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hS : f ∈ exactSubsetMatchEvent S <;> simp [hS]
  exact Nat.cast_injective (hcast.trans hsum).symm

private theorem exists_unique_block_of_mem_biUnion_family {n k : ℕ}
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : 𝒜 ∈ disjointTripleFamilies n k)
    {i : Fin n} (hi : i ∈ 𝒜.biUnion id) :
    ∃! S : Finset (Fin n), S ∈ 𝒜 ∧ i ∈ S := by
  simp only [disjointTripleFamilies, Finset.mem_filter, Finset.mem_univ, true_and] at h𝒜
  obtain ⟨_, _, hdisj⟩ := h𝒜
  obtain ⟨S, hS, hiS⟩ := Finset.mem_biUnion.mp hi
  refine ⟨S, ⟨hS, hiS⟩, fun S' ⟨hS', hiS'⟩ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj S' hS' S hS hne) hiS' hiS

private def tripleSplitE𝒜 {n k : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ∈ disjointTripleFamilies n k) : Fin k ≃ ↥𝒜 :=
  (Fintype.equivFinOfCardEq (by
    simp only [disjointTripleFamilies, Finset.mem_filter, Finset.mem_univ, true_and] at h𝒜
    rw [Fintype.card_coe]; exact h𝒜.1)).symm

private def tripleSplitEDom {n k : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ∈ disjointTripleFamilies n k) :
    Fin (n - 3 * k) ≃ {i : Fin n // i ∉ 𝒜.biUnion id} :=
  (Fintype.equivFinOfCardEq (by
    classical
    rw [Fintype.card_subtype_compl, Fintype.card_coe, card_biUnion_disjointTripleFamily h𝒜,
      Fintype.card_fin])).symm

private def tripleSplitECod {d k : ℕ} (b : Fin k ↪ Fin d) :
    Fin (d - k) ≃ {y : Fin d // y ∉ Finset.univ.image b} :=
  (Fintype.equivFinOfCardEq (by
    classical
    rw [Fintype.card_subtype_compl, Fintype.card_coe,
      Finset.card_image_of_injective _ b.injective, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin])).symm

private def tripleSplitChooseEl {n k : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ∈ disjointTripleFamilies n k) (m : Fin k) :
    {i : Fin n // i ∈ (tripleSplitE𝒜 h𝒜 m).1} :=
  ⟨Classical.choose (Finset.card_pos.mp (by
      have h𝒜' := h𝒜
      simp only [disjointTripleFamilies, Finset.mem_filter, Finset.mem_univ, true_and] at h𝒜'
      rw [h𝒜'.2.1 (tripleSplitE𝒜 h𝒜 m).1 (tripleSplitE𝒜 h𝒜 m).2]; omega)),
    Classical.choose_spec (Finset.card_pos.mp (by
      have h𝒜' := h𝒜
      simp only [disjointTripleFamilies, Finset.mem_filter, Finset.mem_univ, true_and] at h𝒜'
      rw [h𝒜'.2.1 (tripleSplitE𝒜 h𝒜 m).1 (tripleSplitE𝒜 h𝒜 m).2]; omega))⟩

private def tripleSplitBlock {n k : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ∈ disjointTripleFamilies n k) {i : Fin n} (hi : i ∈ 𝒜.biUnion id) :
    {S : ↥𝒜 // i ∈ S.1} :=
  ⟨⟨Classical.choose (exists_unique_block_of_mem_biUnion_family h𝒜 hi).exists,
      (Classical.choose_spec (exists_unique_block_of_mem_biUnion_family h𝒜 hi).exists).1⟩,
    (Classical.choose_spec (exists_unique_block_of_mem_biUnion_family h𝒜 hi).exists).2⟩

private theorem tripleSplitBlock_eq {n k : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ∈ disjointTripleFamilies n k) {i : Fin n} (hi : i ∈ 𝒜.biUnion id)
    {S : Finset (Fin n)} (hS : S ∈ 𝒜) (hiS : i ∈ S) :
    (tripleSplitBlock h𝒜 hi).1 = ⟨S, hS⟩ :=
  Subtype.ext ((exists_unique_block_of_mem_biUnion_family h𝒜 hi).unique
    (Classical.choose_spec (exists_unique_block_of_mem_biUnion_family h𝒜 hi).exists)
    ⟨hS, hiS⟩)

private lemma fiberCard_eq_three_of_iff {n d : ℕ} (f : Fin n → Fin d) (b₀ : Fin d)
    (S : Finset (Fin n)) (hS : S.card = 3) (hiff : ∀ i : Fin n, f i = b₀ ↔ i ∈ S) :
    fiberCard f b₀ = 3 := by
  rw [← card_subtype_eq_fiberCard, ← hS, ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight hiff)

private lemma fiberCard_split_eq {n d k : ℕ} {U : Finset (Fin n)} {V : Finset (Fin d)}
    (eDom : Fin (n - 3 * k) ≃ {i : Fin n // i ∉ U})
    (eCod : Fin (d - k) ≃ {y : Fin d // y ∉ V})
    (f : Fin n → Fin d) (g : Fin (n - 3 * k) → Fin (d - k))
    (hfg : ∀ t : Fin (n - 3 * k), (eCod (g t)).1 = f (eDom t).1)
    (hU : ∀ i : Fin n, i ∈ U → f i ∈ V) (y : Fin (d - k)) :
    fiberCard g y = fiberCard f (eCod y).1 := by
  classical
  rw [← card_subtype_eq_fiberCard, ← card_subtype_eq_fiberCard]
  refine Fintype.card_congr
    { toFun := fun t ↦ ⟨(eDom t.1).1, by rw [← hfg t.1, t.2]⟩
      invFun := fun i ↦
        have hi_not : i.1 ∉ U := fun hiU ↦ (eCod y).2 (i.2 ▸ hU i.1 hiU)
        ⟨eDom.symm ⟨i.1, hi_not⟩, by
          apply eCod.injective; apply Subtype.ext
          rw [hfg, eDom.apply_symm_apply]; exact i.2⟩
      left_inv := fun t ↦ by
        apply Subtype.ext
        have hdom : (⟨(eDom t.1).1, _⟩ : {i : Fin n // i ∉ U}) = eDom t.1 := Subtype.ext rfl
        dsimp only; rw [hdom, eDom.symm_apply_apply]
      right_inv := fun i ↦ Subtype.ext (by simp) }

private def tripleSplitToFun {n d k : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ∈ disjointTripleFamilies n k)
    (f : {f : Fin n → Fin d //
      (∀ S ∈ 𝒜, f ∈ exactSubsetMatchEvent S) ∧ exactMatchCount 3 f = k}) :
    (Fin k ↪ Fin d) × {g : Fin (n - 3 * k) → Fin (d - k) // exactMatchCount 3 g = 0} := by
  classical
  have h𝒜' := h𝒜
  simp only [disjointTripleFamilies, Finset.mem_filter, Finset.mem_univ, true_and] at h𝒜'
  obtain ⟨_, h𝒜3, h𝒜_disj⟩ := h𝒜'
  let e𝒜 := tripleSplitE𝒜 h𝒜
  let eDom := tripleSplitEDom h𝒜
  let chooseEl := tripleSplitChooseEl h𝒜
  have hb_spec : ∀ m : Fin k, ∀ i : Fin n, f.1 i = f.1 (chooseEl m).1 ↔ i ∈ (e𝒜 m).1 := by
    intro m
    obtain ⟨b₀, hb₀⟩ := mem_exactSubsetMatchEvent_iff.mp (f.2.1 (e𝒜 m).1 (e𝒜 m).2)
    have hfm : f.1 (chooseEl m).1 = b₀ := (hb₀ _).mpr (chooseEl m).2
    intro i; rw [hfm]; exact hb₀ i
  have hb_inj : Function.Injective (fun m : Fin k ↦ f.1 (chooseEl m).1) := by
    intro m₁ m₂ hEq
    by_contra hne
    have hmem : (chooseEl m₁).1 ∈ (e𝒜 m₂).1 := (hb_spec m₂ _).mp hEq
    have hSne : (e𝒜 m₁).1 ≠ (e𝒜 m₂).1 := fun hS ↦
      hne (e𝒜.injective (Subtype.ext hS))
    exact Finset.disjoint_left.mp (h𝒜_disj (e𝒜 m₁).1 (e𝒜 m₁).2 (e𝒜 m₂).1 (e𝒜 m₂).2 hSne)
      (chooseEl m₁).2 hmem
  let b : Fin k ↪ Fin d := ⟨fun m ↦ f.1 (chooseEl m).1, hb_inj⟩
  have hnot_img : ∀ x : {i : Fin n // i ∉ 𝒜.biUnion id},
      f.1 x.1 ∉ Finset.univ.image b := by
    intro x hmem
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hmem
    apply x.2
    exact Finset.mem_biUnion.mpr ⟨(e𝒜 m).1, (e𝒜 m).2, (hb_spec m x.1).mp hm.symm⟩
  let g : Fin (n - 3 * k) → Fin (d - k) :=
    fun t ↦ (tripleSplitECod b).symm ⟨f.1 (eDom t).1, hnot_img (eDom t)⟩
  have hg_zero : exactMatchCount 3 g = 0 := by
    rw [exactMatchCount_eq_card_fiberCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ hfib3
    let c : Fin d := (tripleSplitECod b y).1
    have hc_not : c ∉ Finset.univ.image b := (tripleSplitECod b y).2
    have hfib_fc : fiberCard f.1 c = 3 := by
      have hfg : ∀ t : Fin (n - 3 * k), ((tripleSplitECod b) (g t)).1 = f.1 (eDom t).1 := fun t ↦
        congrArg Subtype.val ((tripleSplitECod b).apply_symm_apply _)
      have hU : ∀ i : Fin n, i ∈ 𝒜.biUnion id → f.1 i ∈ Finset.univ.image b := by
        intro i hi
        obtain ⟨S, hS, hiS⟩ := Finset.mem_biUnion.mp hi
        exact Finset.mem_image.mpr ⟨e𝒜.symm ⟨S, hS⟩, Finset.mem_univ _,
          ((hb_spec (e𝒜.symm ⟨S, hS⟩) i).mpr (by simpa using hiS)).symm⟩
      exact (fiberCard_split_eq eDom (tripleSplitECod b) f.1 g hfg hU y).symm.trans hfib3
    let B₃ := Finset.univ.filter fun c' : Fin d ↦ fiberCard f.1 c' = 3
    have hsub : insert c (Finset.univ.image b) ⊆ B₃ := by
      intro c' hc'
      simp only [B₃, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_insert.mp hc' with rfl | hc_img
      · exact hfib_fc
      · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hc_img
        exact fiberCard_eq_three_of_iff f.1 (b m) (e𝒜 m).1 (h𝒜3 (e𝒜 m).1 (e𝒜 m).2) (hb_spec m)
    have hcard_le : (insert c (Finset.univ.image b)).card ≤ B₃.card :=
      Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hc_not,
      Finset.card_image_of_injective _ b.injective, Finset.card_univ, Fintype.card_fin]
      at hcard_le
    have hB₃_eq : B₃.card = k := by
      rw [← exactMatchCount_eq_card_fiberCard]; exact f.2.2
    omega
  exact ⟨b, ⟨g, hg_zero⟩⟩

private theorem tripleSplitToFun_snd_apply {n d k : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ∈ disjointTripleFamilies n k)
    (f : {f : Fin n → Fin d //
      (∀ S ∈ 𝒜, f ∈ exactSubsetMatchEvent S) ∧ exactMatchCount 3 f = k})
    (t : Fin (n - 3 * k)) :
    ∃ hnot, (tripleSplitToFun h𝒜 f).2.1 t =
      (tripleSplitECod (tripleSplitToFun h𝒜 f).1).symm
        ⟨f.1 (tripleSplitEDom h𝒜 t).1, hnot⟩ :=
  ⟨_, rfl⟩

private def tripleSplitRawMap {n d k : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ∈ disjointTripleFamilies n k)
    (b : Fin k ↪ Fin d) (g : Fin (n - 3 * k) → Fin (d - k)) (i : Fin n) : Fin d :=
  if hi : i ∈ 𝒜.biUnion id then
    b ((tripleSplitE𝒜 h𝒜).symm (tripleSplitBlock h𝒜 hi).1)
  else
    (tripleSplitECod b (g ((tripleSplitEDom h𝒜).symm ⟨i, hi⟩))).1

private def tripleSplitInvFun {n d k : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ∈ disjointTripleFamilies n k)
    (q : (Fin k ↪ Fin d) × {g : Fin (n - 3 * k) → Fin (d - k) // exactMatchCount 3 g = 0}) :
    {f : Fin n → Fin d //
      (∀ S ∈ 𝒜, f ∈ exactSubsetMatchEvent S) ∧ exactMatchCount 3 f = k} := by
  classical
  rcases q with ⟨b, g⟩
  have h𝒜' := h𝒜
  simp only [disjointTripleFamilies, Finset.mem_filter, Finset.mem_univ, true_and] at h𝒜'
  obtain ⟨_, h𝒜3, _⟩ := h𝒜'
  let e𝒜 := tripleSplitE𝒜 h𝒜
  let eDom := tripleSplitEDom h𝒜
  let eCod := tripleSplitECod b
  let f : Fin n → Fin d := tripleSplitRawMap h𝒜 b g.1
  have hf_iff : ∀ m : Fin k, ∀ i : Fin n, f i = b m ↔ i ∈ (e𝒜 m).1 := by
    intro m i
    dsimp only [f, tripleSplitRawMap]
    by_cases hi : i ∈ 𝒜.biUnion id
    · rw [dite_eq_left hi, b.injective.eq_iff, Equiv.symm_apply_eq]
      refine ⟨fun hEq ↦ ?_, fun hiS ↦ tripleSplitBlock_eq h𝒜 hi (e𝒜 m).2 hiS⟩
      rw [← hEq]
      exact (tripleSplitBlock h𝒜 hi).2
    · rw [dite_eq_right hi]
      have hiS : i ∉ (e𝒜 m).1 := fun hiS ↦
        hi (Finset.mem_biUnion.mpr ⟨(e𝒜 m).1, (e𝒜 m).2, hiS⟩)
      have hne : (eCod (g.1 (eDom.symm ⟨i, hi⟩))).1 ≠ b m := by
        intro hEq
        apply (eCod (g.1 (eDom.symm ⟨i, hi⟩))).2
        exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hEq.symm⟩
      exact ⟨fun hEq ↦ absurd hEq hne, fun hiS' ↦ absurd hiS' hiS⟩
  have hf_sub : ∀ S ∈ 𝒜, f ∈ exactSubsetMatchEvent S := by
    intro S hS
    rw [mem_exactSubsetMatchEvent_iff]
    exact ⟨b (e𝒜.symm ⟨S, hS⟩), fun i ↦ by simpa [e𝒜] using hf_iff (e𝒜.symm ⟨S, hS⟩) i⟩
  have hf_cnt : exactMatchCount 3 f = k := by
    rw [exactMatchCount_eq_card_fiberCard]
    have hfilt : (Finset.univ.filter fun c : Fin d ↦ fiberCard f c = 3) =
        Finset.univ.image b := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hc3 ↦ ?_, ?_⟩
      · by_contra hc_not
        have hc_not' : c ∉ Finset.univ.image b := by
          simpa [Finset.mem_image] using hc_not
        let y : Fin (d - k) := eCod.symm ⟨c, hc_not'⟩
        have hfg : ∀ t : Fin (n - 3 * k), (eCod (g.1 t)).1 = f (eDom t).1 := by
          intro t
          have hdom :
              (⟨(eDom t).1, (eDom t).2⟩ : {i : Fin n // i ∉ 𝒜.biUnion id}) = eDom t :=
            Subtype.ext rfl
          dsimp only [f, tripleSplitRawMap]
          rw [dite_eq_right (eDom t).2, hdom, eDom.symm_apply_apply]
        have hU : ∀ i : Fin n, i ∈ 𝒜.biUnion id → f i ∈ Finset.univ.image b := by
          intro i hi
          obtain ⟨S, hS, hiS⟩ := Finset.mem_biUnion.mp hi
          exact Finset.mem_image.mpr ⟨e𝒜.symm ⟨S, hS⟩, Finset.mem_univ _,
            ((hf_iff (e𝒜.symm ⟨S, hS⟩) i).mpr (by simpa using hiS)).symm⟩
        have hc_eq : (eCod y).1 = c := congrArg Subtype.val (eCod.apply_symm_apply ⟨c, hc_not'⟩)
        have hfib_gy : fiberCard g.1 y = 3 :=
          (fiberCard_split_eq eDom eCod f g.1 hfg hU y).trans (hc_eq ▸ hc3)
        have hg0 := g.2
        rw [exactMatchCount_eq_card_fiberCard, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff] at hg0
        exact hg0 (Finset.mem_univ y) hfib_gy
      · rintro ⟨m, _, rfl⟩
        exact fiberCard_eq_three_of_iff f (b m) (e𝒜 m).1 (h𝒜3 (e𝒜 m).1 (e𝒜 m).2) (hf_iff m)
    rw [hfilt, Finset.card_image_of_injective _ b.injective, Finset.card_univ, Fintype.card_fin]
  exact ⟨f, hf_sub, hf_cnt⟩

private def tripleSplitEquiv {n d k : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ∈ disjointTripleFamilies n k) :
    {f : Fin n → Fin d // (∀ S ∈ 𝒜, f ∈ exactSubsetMatchEvent S) ∧ exactMatchCount 3 f = k} ≃
      (Fin k ↪ Fin d) × {g : Fin (n - 3 * k) → Fin (d - k) // exactMatchCount 3 g = 0} where
  toFun := tripleSplitToFun h𝒜
  invFun := tripleSplitInvFun h𝒜
  left_inv f := by
    apply Subtype.ext; funext i
    change tripleSplitRawMap h𝒜 (tripleSplitToFun h𝒜 f).1 (tripleSplitToFun h𝒜 f).2.1 i = f.1 i
    dsimp only [tripleSplitRawMap]
    by_cases hi : i ∈ 𝒜.biUnion id
    · rw [dite_eq_left hi]
      let m := (tripleSplitE𝒜 h𝒜).symm (tripleSplitBlock h𝒜 hi).1
      obtain ⟨b₀, hb₀⟩ := mem_exactSubsetMatchEvent_iff.mp (f.2.1 (tripleSplitE𝒜 h𝒜 m).1
        (tripleSplitE𝒜 h𝒜 m).2)
      have him : i ∈ (tripleSplitE𝒜 h𝒜 m).1 := by
        simpa [m] using (tripleSplitBlock h𝒜 hi).2
      exact ((hb₀ _).mpr (tripleSplitChooseEl h𝒜 m).2).trans ((hb₀ i).mpr him).symm
    · obtain ⟨_, hsnd⟩ := tripleSplitToFun_snd_apply h𝒜 f ((tripleSplitEDom h𝒜).symm ⟨i, hi⟩)
      rw [dite_eq_right hi, hsnd]
      exact (congrArg Subtype.val ((tripleSplitECod _).apply_symm_apply _)).trans
        (congrArg (fun x : {i : Fin n // i ∉ 𝒜.biUnion id} ↦ f.1 x.1)
          ((tripleSplitEDom h𝒜).apply_symm_apply ⟨i, hi⟩))
  right_inv q := by
    rcases q with ⟨b, g⟩
    have hb_eq : (tripleSplitToFun h𝒜 (tripleSplitInvFun h𝒜 ⟨b, g⟩)).1 = b := by
      refine Function.Embedding.ext fun m ↦ ?_
      change tripleSplitRawMap h𝒜 b g.1 (tripleSplitChooseEl h𝒜 m).1 = b m
      have hi : (tripleSplitChooseEl h𝒜 m).1 ∈ 𝒜.biUnion id :=
        Finset.mem_biUnion.mpr ⟨(tripleSplitE𝒜 h𝒜 m).1, (tripleSplitE𝒜 h𝒜 m).2,
          (tripleSplitChooseEl h𝒜 m).2⟩
      dsimp only [tripleSplitRawMap]
      rw [dite_eq_left hi,
        tripleSplitBlock_eq h𝒜 hi (tripleSplitE𝒜 h𝒜 m).2 (tripleSplitChooseEl h𝒜 m).2,
        Equiv.symm_apply_apply]
    refine Prod.ext hb_eq ?_
    apply Subtype.ext; funext t
    obtain ⟨_, hsnd⟩ := tripleSplitToFun_snd_apply h𝒜 (tripleSplitInvFun h𝒜 ⟨b, g⟩) t
    rw [hsnd]
    have hnot : (tripleSplitEDom h𝒜 t).1 ∉ 𝒜.biUnion id := (tripleSplitEDom h𝒜 t).2
    have hdom :
        (⟨(tripleSplitEDom h𝒜 t).1, hnot⟩ : {i : Fin n // i ∉ 𝒜.biUnion id}) =
          tripleSplitEDom h𝒜 t := Subtype.ext rfl
    have hraw :
        (tripleSplitInvFun h𝒜 ⟨b, g⟩).1 (tripleSplitEDom h𝒜 t).1 =
          (tripleSplitECod b (g.1 t)).1 := by
      change tripleSplitRawMap h𝒜 b g.1 (tripleSplitEDom h𝒜 t).1 = _
      dsimp only [tripleSplitRawMap]
      rw [dite_eq_right hnot, hdom, Equiv.symm_apply_apply]
    let b' := (tripleSplitToFun h𝒜 (tripleSplitInvFun h𝒜 ⟨b, g⟩)).1
    apply (tripleSplitECod b').injective; apply Subtype.ext
    rw [(tripleSplitECod b').apply_symm_apply]
    change (tripleSplitInvFun h𝒜 ⟨b, g⟩).1 (tripleSplitEDom h𝒜 t).1 = (tripleSplitECod b' (g.1 t)).1
    rw [hraw, show b' = b from hb_eq]

/-- Durrett's exact decomposition of the triple-birthday distribution: for `3 * k ≤ n` and `k < d`
(as well as the boundary case `n = 3 * k` and `d = k`),
`τ_k(n, d) = q_k(n, d) * τ_0(n - 3k, d - k)`. -/
theorem exactTripleProb_eq_tripleIncExcTerm_mul_zero {n d k : ℕ}
    (h : (3 * k ≤ n ∧ k < d) ∨ (n = 3 * k ∧ d = k)) :
    exactTripleProb n d k =
      tripleIncExcTerm n d k * exactTripleProb (n - 3 * k) (d - k) 0 := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Nat.mul_zero, Nat.sub_zero, tripleIncExcTerm_def, Nat.factorial_zero,
      Nat.cast_one, one_div_one, one_mul, Finset.range_zero, Finset.prod_empty,
      Nat.descFactorial_zero, mul_one]
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp
      · have h0 : exactTripleProb n 0 0 = 0 := by
          rw [exactTripleProb_def]
          have hempty : (Set.univ : Set (Fin n → Fin 0)) = ∅ := by
            ext f; exact (f ⟨0, hn_pos⟩).elim0
          simp [hempty]
        rw [h0, mul_zero]
    · have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      rw [div_self (pow_ne_zero n hd0), one_mul]
  have hd_pos : 0 < d := by omega
  let _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  let E : Finset (Fin n → Fin d) :=
    Finset.univ.filter fun f : Fin n → Fin d ↦ exactMatchCount 3 f = k
  let E₀ : Finset (Fin (n - 3 * k) → Fin (d - k)) :=
    Finset.univ.filter fun g : Fin (n - 3 * k) → Fin (d - k) ↦ exactMatchCount 3 g = 0
  have hmaps : ∀ f ∈ E, exactTripleSet f ∈ disjointTripleFamilies n k := by
    intro f hf
    have hcnt : exactMatchCount 3 f = k := (Finset.mem_filter.mp hf).2
    simp only [disjointTripleFamilies, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(card_exactTripleSet f).trans hcnt,
      fun S hS ↦ ((mem_exactTripleSet_iff f S).mp hS).1,
      fun S₁ hS₁ S₂ hS₂ hne ↦ disjoint_of_mem_exactSubsetMatchEvent hne
        ((mem_exactTripleSet_iff f S₁).mp hS₁).2 ((mem_exactTripleSet_iff f S₂).mp hS₂).2⟩
  have hfiber : ∀ 𝒜 ∈ disjointTripleFamilies n k,
      (E.filter fun f ↦ exactTripleSet f = 𝒜).card = d.descFactorial k * E₀.card := by
    intro 𝒜 h𝒜
    have h𝒜' := h𝒜
    simp only [disjointTripleFamilies, Finset.mem_filter, Finset.mem_univ, true_and] at h𝒜'
    obtain ⟨h𝒜_card, h𝒜3, _⟩ := h𝒜'
    have hfilt_eq :
        (E.filter fun f ↦ exactTripleSet f = 𝒜).card =
          Fintype.card {f : Fin n → Fin d //
            (∀ S ∈ 𝒜, f ∈ exactSubsetMatchEvent S) ∧ exactMatchCount 3 f = k} := by
      rw [Fintype.card_subtype]
      congr 1; ext f
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hcnt, heq⟩ ↦ ⟨fun S hS ↦ ((mem_exactTripleSet_iff f S).mp (heq ▸ hS)).2, hcnt⟩,
        fun ⟨hsub, hcnt⟩ ↦ ⟨hcnt, (Finset.eq_of_subset_of_card_le
          (fun S hS ↦ (mem_exactTripleSet_iff f S).mpr ⟨h𝒜3 S hS, hsub S hS⟩)
          (by rw [card_exactTripleSet, hcnt, h𝒜_card])).symm⟩⟩
    rw [hfilt_eq, Fintype.card_congr (tripleSplitEquiv h𝒜), Fintype.card_prod,
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype]
  have hE_set : {f : Fin n → Fin d | exactMatchCount 3 f = k} = (E : Set (Fin n → Fin d)) := by
    ext f; simp [E]
  rw [exactTripleProb_def, hE_set, Finset.uniformOn_univ_real_finset E, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Finset.card_eq_sum_card_fiberwise hmaps,
    Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, Nat.cast_mul, Nat.cast_mul]
  rw [show ((disjointTripleFamilies n k).card : ℝ) =
      (1 / (k.factorial : ℝ)) * ∏ j ∈ Finset.range k, ((n - 3 * j).choose 3 : ℝ) from
    card_pairwiseDisjoint_triples, tripleIncExcTerm_def]
  rcases h with ⟨_, hkd_lt⟩ | ⟨rfl, rfl⟩
  · have hdk_pos : 0 < d - k := by omega
    let _ : Nonempty (Fin (d - k)) := ⟨⟨0, hdk_pos⟩⟩
    have hE₀_set :
        {g : Fin (n - 3 * k) → Fin (d - k) | exactMatchCount 3 g = 0} =
          (E₀ : Set (Fin (n - 3 * k) → Fin (d - k))) := by ext g; simp [E₀]
    rw [exactTripleProb_def, hE₀_set, Finset.uniformOn_univ_real_finset E₀, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    have hdk0 : ((d - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdk_pos.ne'
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    push_cast
    field_simp [pow_ne_zero (n - 3 * k) hdk0, pow_ne_zero n hd0]
  · simp only [Nat.sub_self, Nat.cast_zero, pow_zero, mul_one, Nat.cast_pow]
    have huniv : E₀ = Finset.univ := by
      ext g
      simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and,
        exactMatchCount_eq_card_fiberCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact iff_true_intro fun y _ ↦ (Fin.cast (Nat.sub_self d) y).elim0
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Nat.sub_self (3 * d), pow_zero, exactTripleProb_zero_zero_zero]
    ring

/-- Explicit closed form for `τ_1(n, d)` (`SenateBD.tex`, lines 339–340):
`τ_1(n, d) = C(n, 3) * (1 / d^2) * ((d - 1) / d)^{n - 3} * τ_0(n - 3, d - 1)`. -/
theorem exactTripleProb_one_eq {n d : ℕ} (hn : 3 ≤ n) (hd : 1 < d ∨ (n = 3 ∧ d = 1)) :
    exactTripleProb n d 1 =
      (n.choose 3 : ℝ) * (1 / (d : ℝ) ^ 2) *
        (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ^ (n - 3) * exactTripleProb (n - 3) (d - 1) 0 := by
  have h1 : (3 * 1 ≤ n ∧ 1 < d) ∨ (n = 3 * 1 ∧ d = 1) := by omega
  rw [exactTripleProb_eq_tripleIncExcTerm_mul_zero h1]
  simp only [Nat.mul_one, tripleIncExcTerm_def, Nat.factorial_one, Nat.cast_one, one_div_one,
    one_mul, Finset.range_one, Finset.prod_singleton, Nat.mul_zero, Nat.sub_zero,
    Nat.descFactorial_one]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (d : ℝ) ^ n = (d : ℝ) ^ 3 * (d : ℝ) ^ (n - 3) := by
    rw [← pow_add]; congr 1; omega
  rw [div_pow, hpow]
  field_simp [hd0, pow_ne_zero (n - 3) hd0]

/-- Explicit closed form for `τ_2(n, d)` (`SenateBD.tex`, lines 344–349):
`τ_2(n, d) = (1 / 2!) * C(n, 3) * C(n - 3, 3) * (P_{d, 2} * (d - 2)^{n - 6} / d^n) *
τ_0(n - 6, d - 2)`. -/
theorem exactTripleProb_two_eq {n d : ℕ} (hn : 6 ≤ n) (hd : 2 < d ∨ (n = 6 ∧ d = 2)) :
    exactTripleProb n d 2 =
      (1 / ((2).factorial : ℝ)) * (n.choose 3 : ℝ) * ((n - 3).choose 3 : ℝ) *
        (((d.descFactorial 2 : ℝ) * ((d - 2 : ℕ) : ℝ) ^ (n - 6)) / (d : ℝ) ^ n) *
        exactTripleProb (n - 6) (d - 2) 0 := by
  have h2 : (3 * 2 ≤ n ∧ 2 < d) ∨ (n = 3 * 2 ∧ d = 2) := by omega
  rw [exactTripleProb_eq_tripleIncExcTerm_mul_zero h2, tripleIncExcTerm_def]
  have hprod : ∏ j ∈ Finset.range 2, ((n - 3 * j).choose 3 : ℝ) =
      (n.choose 3 : ℝ) * ((n - 3).choose 3 : ℝ) := by
    simp [Finset.prod_range_succ]
  rw [hprod]
  ring

/-- Explicit closed form for `τ_3(n, d)` (`SenateBD.tex`, lines 352–353):
`τ_3(n, d) = (1 / 3!) * C(n, 3) * C(n - 3, 3) * C(n - 6, 3) *
(P_{d, 3} * (d - 3)^{n - 9} / d^n) * τ_0(n - 9, d - 3)`. -/
theorem exactTripleProb_three_eq {n d : ℕ} (hn : 9 ≤ n) (hd : 3 < d ∨ (n = 9 ∧ d = 3)) :
    exactTripleProb n d 3 =
      (1 / ((3).factorial : ℝ)) * (n.choose 3 : ℝ) * ((n - 3).choose 3 : ℝ) *
        ((n - 6).choose 3 : ℝ) *
        (((d.descFactorial 3 : ℝ) * ((d - 3 : ℕ) : ℝ) ^ (n - 9)) / (d : ℝ) ^ n) *
        exactTripleProb (n - 9) (d - 3) 0 := by
  have h3 : (3 * 3 ≤ n ∧ 3 < d) ∨ (n = 3 * 3 ∧ d = 3) := by omega
  rw [exactTripleProb_eq_tripleIncExcTerm_mul_zero h3, tripleIncExcTerm_def]
  have hprod : ∏ j ∈ Finset.range 3, ((n - 3 * j).choose 3 : ℝ) =
      (n.choose 3 : ℝ) * ((n - 3).choose 3 : ℝ) * ((n - 6).choose 3 : ℝ) := by
    simp [Finset.prod_range_succ, mul_assoc]
  rw [hprod]
  ring

/-- Explicit closed form for `τ_4(n, d)` (`SenateBD.tex`, lines 354–355):
`τ_4(n, d) = (1 / 4!) * (∏_{j=0}^3 C(n - 3j, 3)) * (P_{d, 4} * (d - 4)^{n - 12} / d^n) *
τ_0(n - 12, d - 4)`. -/
theorem exactTripleProb_four_eq {n d : ℕ} (hn : 12 ≤ n) (hd : 4 < d ∨ (n = 12 ∧ d = 4)) :
    exactTripleProb n d 4 =
      (1 / ((4).factorial : ℝ)) * (∏ j ∈ Finset.range 4, ((n - 3 * j).choose 3 : ℝ)) *
        (((d.descFactorial 4 : ℝ) * ((d - 4 : ℕ) : ℝ) ^ (n - 12)) / (d : ℝ) ^ n) *
        exactTripleProb (n - 12) (d - 4) 0 := by
  have h4 : (3 * 4 ≤ n ∧ 4 < d) ∨ (n = 3 * 4 ∧ d = 4) := by omega
  rw [exactTripleProb_eq_tripleIncExcTerm_mul_zero h4, tripleIncExcTerm_def]

/-- Explicit Senate (`n = 100, d = 365`) recurrence formulas (`SenateBD.tex`, lines 339–356 and
table lines 360–370) expressing `τ_k(100, 365) = q_k(100, 365) * τ_0(100 - 3k, 365 - k)` for
`k = 1, 2, 3, 4, 5`. -/
theorem exactTripleProb_senate_recurrence_table_formulas :
    exactTripleProb 100 365 1 = tripleIncExcTerm 100 365 1 * exactTripleProb 97 364 0 ∧
    exactTripleProb 100 365 2 = tripleIncExcTerm 100 365 2 * exactTripleProb 94 363 0 ∧
    exactTripleProb 100 365 3 = tripleIncExcTerm 100 365 3 * exactTripleProb 91 362 0 ∧
    exactTripleProb 100 365 4 = tripleIncExcTerm 100 365 4 * exactTripleProb 88 361 0 ∧
    exactTripleProb 100 365 5 = tripleIncExcTerm 100 365 5 * exactTripleProb 85 360 0 :=
  ⟨exactTripleProb_eq_tripleIncExcTerm_mul_zero (Or.inl ⟨by decide, by decide⟩),
   exactTripleProb_eq_tripleIncExcTerm_mul_zero (Or.inl ⟨by decide, by decide⟩),
   exactTripleProb_eq_tripleIncExcTerm_mul_zero (Or.inl ⟨by decide, by decide⟩),
   exactTripleProb_eq_tripleIncExcTerm_mul_zero (Or.inl ⟨by decide, by decide⟩),
   exactTripleProb_eq_tripleIncExcTerm_mul_zero (Or.inl ⟨by decide, by decide⟩)⟩

/-- Bonferroni bracketing for `τ_k(n, d)` (`SenateBD.tex`, lines 358–360): for `3 * k ≤ n`,
`k < d`, and `1 ≤ m`,
`q_k(n, d) * (1 - u_m(n - 3k, d - k)) ≤ τ_k(n, d) ≤ q_k(n, d) * (1 - v_m(n - 3k, d - k))`. -/
theorem exactTripleProb_bonferroni_bracket {n d k m : ℕ}
    (hk3 : 3 * k ≤ n) (hkd : k < d) (hm : 1 ≤ m) :
    tripleIncExcTerm n d k * (1 - bonferroniUpper (n - 3 * k) (d - k) m) ≤
        exactTripleProb n d k ∧
      exactTripleProb n d k ≤
        tripleIncExcTerm n d k * (1 - bonferroniLower (n - 3 * k) (d - k) m) := by
  have hdk : 0 < d - k := Nat.sub_pos_of_lt hkd
  have hq : 0 ≤ tripleIncExcTerm n d k := by
    rw [tripleIncExcTerm_def]
    positivity
  have hlow := bonferroniLower_le_prob_pos_exactMatchCount_three (n := n - 3 * k) hdk m
  have hupp := prob_pos_exactMatchCount_three_le_bonferroniUpper (n := n - 3 * k) hdk hm
  rw [exactTripleProb_eq_tripleIncExcTerm_mul_zero (Or.inl ⟨hk3, hkd⟩),
    exactTripleProb_zero_eq_one_sub_prob_pos hdk]
  exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_left hupp 1) hq,
    mul_le_mul_of_nonneg_left (sub_le_sub_left hlow 1) hq⟩

/-- Total probability identity for the number of triple birthdays: for `0 < d`,
`∑_{k=0}^{⌊n/3⌋} τ_k(n, d) = 1`. -/
theorem sum_exactTripleProb_eq_one {n d : ℕ} (hd : 0 < d) :
    ∑ k ∈ Finset.range (n / 3 + 1), exactTripleProb n d k = 1 := by
  classical
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hmaps : ∀ f ∈ (Finset.univ : Finset (Fin n → Fin d)),
      exactMatchCount 3 f ∈ Finset.range (n / 3 + 1) := fun f _ ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by decide : 0 < 3), mul_comm]
    exact three_mul_exactMatchCount_le f
  have hsum :
      ∑ k ∈ Finset.range (n / 3 + 1), exactTripleProb n d k =
        (uniformOn (Set.univ : Set (Fin n → Fin d))).real
          ((Finset.univ : Finset (Fin n → Fin d)) : Set (Fin n → Fin d)) := by
    rw [Finset.uniformOn_univ_real_finset, Finset.card_eq_sum_card_fiberwise hmaps,
      Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hset :
        {f : Fin n → Fin d | exactMatchCount 3 f = k} =
          (((Finset.univ : Finset (Fin n → Fin d)).filter
            fun f ↦ exactMatchCount 3 f = k) : Set (Fin n → Fin d)) := by ext f; simp
    rw [exactTripleProb_def, hset, Finset.uniformOn_univ_real_finset]
  rw [hsum, Finset.uniformOn_univ_real_finset, Finset.card_univ]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end TripleDistribution

end Papers.arxiv_2302_09643
