module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Tight Bounds on List-Decodable and List-Recoverable Zero-Rate Codes", arXiv:2309.01800 (v1),
   https://arxiv.org/abs/2309.01800. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01800.Defs
public import Papers.arxiv_2309_01800.SimplexDefs
public import Papers.arxiv_2309_01800.ListDecAbundance
public import Papers.arxiv_2309_01800.ListRecRadius

/-!
# Coordinate Projections and Random-Like Tuple Abundance for List-Recovery

Weighted average `ℓ`-radius type formula, coordinate-projection `ℓ`-radius preservation, and the
random-like tuple abundance dichotomy for `arXiv:2309.01800v1`
(`list-rec.tex`):

- `avgRadLR_eq_one_sub_sum_tupleType`: weighted average `ℓ`-radius via `tupleType` and
  `maxOmegaLR`.
- `radCodeLR_projection_subcode`: an `ℓ`-radius bound on `projCode A C`
  yields `C' ⊆ C` with `|C'| ≥ |C| / Nat.choose q ℓ` and preserved `ℓ`-radius.
- `exists_randomLike_or_biased_subcode_lr`: dichotomy between a biased
  subcode of size `≥ s` and `M^L - O(M^(L-1))` random-like injective `L`-tuples.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2309_01800

/-! ### 1. Type-Grouped Weighted Average `ℓ`-Radius Formula -/

section AvgRadTupleType

private lemma sum_maxOmegaLR_eq_sum_tupleType {q n L : ℕ} (ℓ : ℕ)
    (ω : Fin L → ℝ) (c : Fin L → Fin n → Fin q) :
    (n : ℝ)⁻¹ * ∑ j : Fin n, maxOmegaLR ℓ ω (fun i ↦ c i j) =
      ∑ u : Fin L → Fin q, tupleType c u * maxOmegaLR ℓ ω u := by
  classical
  have hpt : ∀ j : Fin n, maxOmegaLR ℓ ω (fun i ↦ c i j) =
      ∑ u : Fin L → Fin q, if (fun i ↦ c i j) = u then maxOmegaLR ℓ ω u else 0 := fun j ↦ by simp
  have hsplit : ∑ j : Fin n, maxOmegaLR ℓ ω (fun i ↦ c i j) = ∑ u : Fin L → Fin q,
      ((univ.filter fun j : Fin n ↦ (fun i ↦ c i j) = u).card : ℝ) * maxOmegaLR ℓ ω u := by
    simp_rw [hpt]; rw [sum_comm]
    exact sum_congr rfl fun u _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [hsplit, mul_sum]; exact sum_congr rfl fun u _ ↦ by rw [tupleType_def, mul_assoc]

/-- Type-grouped expression for the weighted average `ℓ`-radius in terms of `tupleType` and
`maxOmegaLR` (`list-rec.tex`). -/
theorem avgRadLR_eq_one_sub_sum_tupleType {q n ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ ≤ q)
    (hn : 0 < n) {ω : Fin L → ℝ} (hω : ω ∈ Optimization.piStdSimplex (Fin L))
    (c : Fin L → Fin n → Fin q) :
    avgRadLR ω (phiLRVec ℓ ∘ c) = 1 - ∑ u : Fin L → Fin q, tupleType c u * maxOmegaLR ℓ ω u := by
  rw [avgRadLR_eq_sum_sub_maxOmegaLR hℓ hℓq hn hω c, sum_maxOmegaLR_eq_sum_tupleType ℓ ω c]

end AvgRadTupleType

/-! ### 2. Coordinate Projections and `ℓ`-Radius Preservation -/

section ProjectionLemma

private lemma nonempty_lSet {q ℓ : ℕ} (hℓq : ℓ ≤ q) : Nonempty (LSet q ℓ) :=
  let ⟨A, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin q))) (by simpa using hℓq)
  ⟨⟨A, hA.2⟩⟩

private lemma card_lSet (q ℓ : ℕ) : Fintype.card (LSet q ℓ) = Nat.choose q ℓ := by
  classical
  let e : LSet q ℓ ≃ ↥((univ : Finset (Fin q)).powersetCard ℓ) :=
    ⟨fun T ↦ ⟨T.1, mem_powersetCard.mpr ⟨subset_univ _, T.2⟩⟩,
     fun T ↦ ⟨T.1, (mem_powersetCard.mp T.2).2⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]

private lemma card_powersetCard_filter_mem {α : Type*} [DecidableEq α]
    (E : Finset α) {k : ℕ} (hk : 1 ≤ k) {y : α} (hy : y ∈ E) :
    ((E.powersetCard k).filter fun A ↦ y ∈ A).card = Nat.choose (E.card - 1) (k - 1) := by
  rw [← card_erase_of_mem hy, ← card_powersetCard]
  refine card_bij (fun A _ ↦ A.erase y) (fun A hA ↦ ?_) (fun A₁ hA₁ A₂ hA₂ hab ↦ by
      rw [← insert_erase (mem_filter.mp hA₁).2, ← insert_erase (mem_filter.mp hA₂).2, hab])
    fun B hB ↦ ?_
  · have hAE := mem_powersetCard.mp (mem_filter.mp hA).1
    exact mem_powersetCard.mpr
      ⟨erase_subset_erase y hAE.1, by rw [card_erase_of_mem (mem_filter.mp hA).2, hAE.2]⟩
  · have hBE := mem_powersetCard.mp hB
    have hyB : y ∉ B := fun h ↦ notMem_erase y E (hBE.1 h)
    refine ⟨insert y B, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr
      ⟨hy, hBE.1.trans (erase_subset y E)⟩, by rw [card_insert_of_notMem hyB, hBE.2]; omega⟩,
      mem_insert_self y B⟩, erase_insert hyB⟩

private lemma card_lSet_contains {q ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : Fin q) :
    (univ.filter fun T : LSet q ℓ ↦ x ∈ T.1).card = Nat.choose (q - 1) (ℓ - 1) := by
  classical
  have hbij : (univ.filter fun T : LSet q ℓ ↦ x ∈ T.1).card =
      (((univ : Finset (Fin q)).powersetCard ℓ).filter fun A ↦ x ∈ A).card :=
    card_bij (fun T _ ↦ T.1)
      (fun T hT ↦ mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, T.2⟩,
        (mem_filter.mp hT).2⟩) (fun _ _ _ _ h ↦ Subtype.ext h) fun A hA ↦
      ⟨⟨A, (mem_powersetCard.mp (mem_filter.mp hA).1).2⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hA).2⟩, rfl⟩
  rw [hbij, card_powersetCard_filter_mem univ hℓ (mem_univ x), card_univ, Fintype.card_fin]

private lemma mul_choose_eq {n k : ℕ} (hk : k ≤ n) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  calc (n + 1) * Nat.choose n k = Nat.choose n k * (k + 1 + (n - k)) := by
          rw [show k + 1 + (n - k) = n + 1 by omega, mul_comm]
    _ = Nat.choose n k * (k + 1) + Nat.choose n (k + 1) * (k + 1) := by
          rw [mul_add, Nat.choose_succ_right_eq n k]
    _ = (k + 1) * Nat.choose (n + 1) (k + 1) := by
          rw [← add_mul, ← Nat.choose_succ_succ n k, mul_comm]

private lemma card_filter_proj_mem {q n : ℕ} (A : Finset (Fin n)) (c : Fin n → Fin q)
    (S : Finset (Fin q)) :
    (univ.filter fun k : Fin A.card ↦ c ((A.orderIsoOfFin rfl) k).1 ∈ S).card =
      (A.filter fun j ↦ c j ∈ S).card := by
  let e := A.orderIsoOfFin rfl
  refine card_bij (fun k _ ↦ (e k).1) (fun k hk ↦ mem_filter.mpr
    ⟨(e k).2, (mem_filter.mp hk).2⟩) (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) fun j hj ↦ ?_
  have hjA := (mem_filter.mp hj).1
  have hv : (e (e.symm ⟨j, hjA⟩)).1 = j := congrArg Subtype.val (e.apply_symm_apply _)
  refine ⟨e.symm ⟨j, hjA⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, hv⟩
  rw [show (e (e.symm ⟨j, hjA⟩)).1 = j from hv]; exact (mem_filter.mp hj).2

private lemma distLR_proj_extend {q n ℓ : ℕ} (A : Finset (Fin n)) (c : Fin n → Fin q)
    (y : Fin A.card → LSet q ℓ) (T₀ : LSet q ℓ) :
    let e := A.orderIsoOfFin rfl
    let Z : Fin n → LSet q ℓ := fun j ↦ if hj : j ∈ A then y (e.symm ⟨j, hj⟩) else T₀
    distLR c Z = distLR (fun k ↦ c (e k).1) y + (Aᶜ.filter fun j ↦ c j ∉ T₀.1).card := by
  classical
  intro e Z
  have hp := (univ.filter fun j ↦ c j ∉ (Z j).1).card_filter_add_card_filter_not (· ∈ A)
  have h1 : (univ.filter fun j ↦ c j ∉ (Z j).1).filter (· ∈ A) =
      A.filter fun j ↦ c j ∉ (Z j).1 := by ext j; simp [and_comm]
  have h2 : (univ.filter fun j ↦ c j ∉ (Z j).1).filter (· ∉ A) =
      Aᶜ.filter fun j ↦ c j ∉ T₀.1 := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_compl]
    exact ⟨fun ⟨hZ, hjA⟩ ↦ ⟨hjA, by rwa [show Z j = T₀ by simp [Z, hjA]] at hZ⟩,
      fun ⟨hjA, hT⟩ ↦ ⟨by rwa [show Z j = T₀ by simp [Z, hjA]], hjA⟩⟩
  have hA : (A.filter fun j ↦ c j ∉ (Z j).1).card = distLR (fun k ↦ c (e k).1) y := by
    rw [distLR_def]
    refine card_bij (fun j hj ↦ e.symm ⟨j, (mem_filter.mp hj).1⟩) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (e.symm.injective h)) fun k hk ↦ ?_
    · have hjA := (mem_filter.mp hj).1; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [show (e (e.symm ⟨j, hjA⟩)).1 = j from congrArg Subtype.val (e.apply_symm_apply _),
        ← show Z j = y (e.symm ⟨j, hjA⟩) by simp [Z, hjA]]; exact (mem_filter.mp hj).2
    · have hs : e.symm ⟨(e k).1, (e k).2⟩ = k := by
        rw [show (⟨(e k).1, (e k).2⟩ : ↥A) = e k from Subtype.ext rfl, e.symm_apply_apply]
      refine ⟨(e k).1, mem_filter.mpr ⟨(e k).2, ?_⟩, hs⟩
      rw [show Z (e k).1 = y k by simp [Z, (e k).2, hs]]; exact (mem_filter.mp hk).2
  rw [distLR_def, ← hp, h1, h2, hA]

private lemma exists_best_lSet_card_notMem {q n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ ≤ q)
    (B : Finset (Fin n)) (c : Fin n → Fin q) :
    ∃ T : LSet q ℓ, ((B.filter fun j ↦ c j ∉ T.1).card : ℝ) ≤
      (1 - (ℓ : ℝ) / (q : ℝ)) * (B.card : ℝ) := by
  classical
  let _ : Nonempty (LSet q ℓ) := nonempty_lSet hℓq
  let cnt : LSet q ℓ → ℕ := fun T ↦ (B.filter fun j ↦ c j ∈ T.1).card
  obtain ⟨T₀, _, hT₀⟩ := exists_max_image (univ : Finset (LSet q ℓ)) cnt univ_nonempty
  have hsum : ∑ T : LSet q ℓ, cnt T = B.card * Nat.choose (q - 1) (ℓ - 1) := by
    simp only [cnt, card_filter]
    rw [sum_comm, sum_congr rfl fun j _ ↦
      (card_filter _ _).symm.trans (card_lSet_contains hℓ (c j)), sum_const, smul_eq_mul]
  have hle_mul : B.card * Nat.choose (q - 1) (ℓ - 1) ≤ Nat.choose q ℓ * cnt T₀ :=
    hsum ▸ (sum_le_sum fun T _ ↦ hT₀ T (mem_univ T)).trans_eq
      (by rw [sum_const, card_univ, card_lSet, smul_eq_mul])
  have hchoose_eq : q * Nat.choose (q - 1) (ℓ - 1) = ℓ * Nat.choose q ℓ := by
    have h := mul_choose_eq (n := q - 1) (k := ℓ - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.sub_add_cancel hℓ] at h
  have hmul_choose : ℓ * B.card * Nat.choose q ℓ ≤ q * cnt T₀ * Nat.choose q ℓ :=
    calc ℓ * B.card * Nat.choose q ℓ = B.card * (ℓ * Nat.choose q ℓ) := by ring
      _ = B.card * (q * Nat.choose (q - 1) (ℓ - 1)) := by rw [← hchoose_eq]
      _ ≤ q * cnt T₀ * Nat.choose q ℓ := by nlinarith [hle_mul]
  have hℓ_le := Nat.le_of_mul_le_mul_right hmul_choose (Nat.choose_pos hℓq)
  have hpart : cnt T₀ + (B.filter fun j ↦ c j ∉ T₀.1).card = B.card := by
    simpa [cnt] using B.card_filter_add_card_filter_not (fun j ↦ c j ∈ T₀.1)
  have hnat : q * (B.filter fun j ↦ c j ∉ T₀.1).card + ℓ * B.card ≤ q * B.card := by
    nlinarith [hℓ_le, hpart]
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hcast : (q : ℝ) * ((B.filter fun j ↦ c j ∉ T₀.1).card : ℝ) + (ℓ : ℝ) * (B.card : ℝ) ≤
      (q : ℝ) * (B.card : ℝ) := by exact_mod_cast hnat
  have hdiv : ((B.filter fun j ↦ c j ∉ T₀.1).card : ℝ) ≤
      ((q : ℝ) - (ℓ : ℝ)) * (B.card : ℝ) / (q : ℝ) := (le_div_iff₀ hqpos).mpr (by linarith)
  exact ⟨T₀, hdiv.trans_eq (by field_simp [hqpos.ne'])⟩

private lemma pigeonhole_finset_fiber {α β : Type*} [Fintype α] [DecidableEq α] {s : ℕ}
    (hpos : 0 < Fintype.card α) (hs : 1 ≤ s) (C : Finset β) (f : β → α)
    (hC : Fintype.card α * s ≤ C.card) : ∃ a : α, s ≤ (C.filter fun c ↦ f c = a).card := by
  by_contra! hlt
  have hsum := card_eq_sum_card_fiberwise (f := f) (s := C) (t := univ) fun _ _ ↦ mem_univ _
  have hle : ∑ a : α, (C.filter fun c ↦ f c = a).card ≤ Fintype.card α * (s - 1) :=
    (sum_le_sum fun a _ ↦ Nat.le_sub_one_of_lt (hlt a)).trans_eq (by simp [sum_const, smul_eq_mul])
  have hq1 := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hs Nat.zero_lt_one) hpos; omega

/-- **Coordinate projection preserves `ℓ`-radius** (`list-rec.tex`):
if a code `C ⊆ [q]^n` of size at least `Nat.choose q ℓ * s` projects onto `A ⊆ [n]` with
`ℓ`-radius at most `1 - ℓ/q - ε`, then some subcode `C' ⊆ C` of size at least `s` has `ℓ`-radius
at most `1 - ℓ/q - (|A| / n) * ε`. -/
theorem radCodeLR_projection_subcode {q n ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ ≤ q) (hn : 0 < n)
    (A : Finset (Fin n)) {C : Finset (Fin n → Fin q)}
    (hC : Nat.choose q ℓ * s ≤ C.card) {ε : ℝ}
    (hrad : radCodeLR (projCode A C) ℓ ≤ 1 - (ℓ : ℝ) / (q : ℝ) - ε) :
    ∃ C' ⊆ C, s ≤ C'.card ∧
      radCodeLR C' ℓ ≤ 1 - (ℓ : ℝ) / (q : ℝ) - (A.card : ℝ) / (n : ℝ) * ε := by
  classical
  have hqpos : 0 < q := lt_of_lt_of_le hℓ hℓq
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hqreal : (0 : ℝ) < q := Nat.cast_pos.mpr hqpos
  have hnonneg : 0 ≤ 1 - (ℓ : ℝ) / (q : ℝ) - (A.card : ℝ) / (n : ℝ) * ε := by
    have hAn : (A.card : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnpos).mpr
      (by exact_mod_cast (by simpa using card_le_univ A : A.card ≤ n))
    by_cases hε : 0 ≤ ε
    · linarith [radCodeLR_nonneg (projCode A C) (ℓ := ℓ),
        show (A.card : ℝ) / (n : ℝ) * ε ≤ ε by nlinarith]
    · have hmul := mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Nat.cast_nonneg A.card) hnpos.le)
        (le_of_not_ge hε)
      linarith [(div_le_one hqreal).mpr (Nat.cast_le.mpr hℓq)]
  let _ : Nonempty (LSet q ℓ) := nonempty_lSet hℓq
  by_cases hs : s = 0
  · subst hs; exact ⟨∅, empty_subset C, le_rfl, radCodeLR_le_of_center hn hnonneg
      (fun _ ↦ Classical.arbitrary (LSet q ℓ)) fun _ hc ↦ (notMem_empty _ hc).elim⟩
  · have hmaj : ∀ c : Fin n → Fin q, ∃ T : LSet q ℓ, ((Aᶜ.filter fun j ↦ c j ∉ T.1).card : ℝ) ≤
        (1 - (ℓ : ℝ) / (q : ℝ)) * (Aᶜ.card : ℝ) := fun c ↦ exists_best_lSet_card_notMem hℓ hℓq Aᶜ c
    let lam : (Fin n → Fin q) → LSet q ℓ := fun c ↦ Classical.choose (hmaj c)
    have hlam_spec : ∀ c, ((Aᶜ.filter fun j ↦ c j ∉ (lam c).1).card : ℝ) ≤
        (1 - (ℓ : ℝ) / (q : ℝ)) * (Aᶜ.card : ℝ) := fun c ↦ Classical.choose_spec (hmaj c)
    have hcard_lset : Fintype.card (LSet q ℓ) = Nat.choose q ℓ := card_lSet q ℓ
    obtain ⟨T₀, hT₀⟩ := pigeonhole_finset_fiber (hcard_lset.symm ▸ Nat.choose_pos hℓq)
      (Nat.pos_of_ne_zero hs) C lam (hcard_lset.symm ▸ hC)
    refine ⟨C.filter fun c ↦ lam c = T₀, filter_subset _ _, hT₀, ?_⟩
    obtain ⟨y, hy⟩ := exists_radCodeLR_center hℓq (projCode A C); let e := A.orderIsoOfFin rfl
    refine radCodeLR_le_of_center hn hnonneg
      (fun j ↦ if hj : j ∈ A then y (e.symm ⟨j, hj⟩) else T₀) fun c' hc' ↦ ?_
    obtain ⟨hc'C, hlam_eq⟩ := mem_filter.mp hc'
    have hAc_bound : ((Aᶜ.filter fun j ↦ c' j ∉ T₀.1).card : ℝ) ≤
        (1 - (ℓ : ℝ) / (q : ℝ)) * ((n : ℝ) - (A.card : ℝ)) := by
      have hb := hlam_spec c'
      rwa [hlam_eq, show (Aᶜ.card : ℝ) = (n : ℝ) - (A.card : ℝ) by
        rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ A)]] at hb
    have hA_bound : ((distLR (fun k ↦ c' (e k).1) y : ℕ) : ℝ) ≤
        (A.card : ℝ) * (1 - (ℓ : ℝ) / (q : ℝ) - ε) := by
      by_cases hA0 : A.card = 0
      · have : IsEmpty (Fin A.card) := by rw [hA0]; infer_instance
        simp [hA0, distLR_def]
      · have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0)
        exact ((div_le_iff₀ hApos).mp
          ((hy _ (mem_projCode.mpr ⟨c', hc'C, rfl⟩)).trans hrad)).trans_eq (mul_comm _ _)
    have hcast : (distLR c' (fun j ↦ if hj : j ∈ A then y (e.symm ⟨j, hj⟩) else T₀) : ℝ) =
        (distLR (fun k ↦ c' (e k).1) y : ℝ) + ((Aᶜ.filter fun j ↦ c' j ∉ T₀.1).card : ℝ) := by
      exact_mod_cast distLR_proj_extend A c' y T₀
    rw [div_le_iff₀ hnpos, hcast]
    refine (add_le_add hA_bound hAc_bound).trans_eq ?_
    field_simp [hnpos.ne', hqreal.ne']; ring

end ProjectionLemma

/-! ### 3. Frequency Lemma, Analytic Bounds, and Single-Block Counting -/

section AbundanceHelpers

private lemma sum_powersetCard_erase_eq {q k : ℕ} (hq : 2 ≤ q) (hkq : k ≤ q - 1)
    (f : Fin q → ℝ) (x : Fin q) (hsum : ∑ y : Fin q, f y = 1) :
    ((q : ℝ) - 1) * ∑ A ∈ (univ.erase x).powersetCard k, ∑ y ∈ A, f y =
      (k : ℝ) * (Nat.choose (q - 1) k : ℝ) * (1 - f x) := by
  classical
  let E : Finset (Fin q) := univ.erase x; have hE_card : E.card = q - 1 := by simp [E]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hsum_E : ∑ y ∈ E, f y = 1 - f x := by linarith [add_sum_erase univ f (mem_univ x)]
    have hdouble : ∑ A ∈ E.powersetCard k, ∑ y ∈ A, f y =
        (Nat.choose (q - 2) (k - 1) : ℝ) * (1 - f x) := by
      have hite : ∀ A ∈ E.powersetCard k, ∑ y ∈ A, f y = ∑ y ∈ E, if y ∈ A then f y else 0 :=
        fun A hA ↦ by rw [← sum_filter]; congr 1; ext y; simp [(mem_powersetCard.mp hA).1]
      rw [sum_congr rfl hite, sum_comm, sum_congr rfl fun y hy ↦ by
        rw [← sum_filter, sum_const, nsmul_eq_mul, card_powersetCard_filter_mem E hk1 hy,
          show E.card - 1 = q - 2 by omega], ← mul_sum, hsum_E]
    have hc : ((q : ℝ) - 1) * (Nat.choose (q - 2) (k - 1) : ℝ) =
        (k : ℝ) * (Nat.choose (q - 1) k : ℝ) := by
      have h := mul_choose_eq (n := q - 2) (k := k - 1) (by omega)
      rw [show q - 2 + 1 = q - 1 by omega, show k - 1 + 1 = k by omega] at h
      simpa [Nat.cast_sub (by omega : 1 ≤ q)] using
        (by exact_mod_cast h : ((q - 1 : ℕ) : ℝ) * (Nat.choose (q - 2) (k - 1) : ℝ) = _)
    rw [hdouble, ← mul_assoc, hc]

private lemma subset_sum_bounds {q ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q)
    (f : Fin q → ℝ) (hsum : ∑ x : Fin q, f x = 1) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (hA : ∀ A : LSet q ℓ, ∑ x ∈ A.1, f x ≤ (ℓ : ℝ) / (q : ℝ) + δ₀) (x : Fin q) :
    (q : ℝ)⁻¹ - (q : ℝ) * δ₀ ≤ f x ∧ f x ≤ (q : ℝ)⁻¹ + (q : ℝ) * δ₀ := by
  classical
  have hq2 : 2 ≤ q := by omega
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hqr : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq2
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq_inv : (q : ℝ) * (q : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hqpos.ne'
  let E : Finset (Fin q) := univ.erase x; have hE_card : E.card = q - 1 := by simp [E]
  have hmul_clear : ∀ lhs : ℝ, lhs ≤ ((q : ℝ) - 1) * ((ℓ : ℝ) / (q : ℝ) + δ₀) →
      (q : ℝ) * lhs ≤ ((q : ℝ) - 1) * ((ℓ : ℝ) + (q : ℝ) * δ₀) := fun lhs h ↦ by
    have hq_le := mul_le_mul_of_nonneg_left h hqpos.le
    have hrhs : (q : ℝ) * (((q : ℝ) - 1) * ((ℓ : ℝ) / (q : ℝ) + δ₀)) =
        ((q : ℝ) - 1) * ((ℓ : ℝ) + (q : ℝ) * δ₀) := by field_simp [hqpos.ne']
    linarith
  have hmul_c : ∀ c : ℝ, 1 ≤ c →
      ((q : ℝ) - 1) * (q : ℝ) * δ₀ ≤ c * (q : ℝ) * (q : ℝ) * δ₀ := fun c hc ↦
    mul_le_mul_of_nonneg_right
      ((by nlinarith : ((q : ℝ) - 1) * (q : ℝ) ≤ (q : ℝ) * (q : ℝ)).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hqpos.le hc) hqpos.le)) hδ₀
  refine ⟨?_, ?_⟩
  · have hsum_le1 : ∑ A ∈ E.powersetCard ℓ, ∑ y ∈ A, f y ≤
        (Nat.choose (q - 1) ℓ : ℝ) * ((ℓ : ℝ) / (q : ℝ) + δ₀) :=
      (sum_le_sum fun A hAm ↦ hA ⟨A, (mem_powersetCard.mp hAm).2⟩).trans_eq
        (by rw [sum_const, nsmul_eq_mul, card_powersetCard, hE_card])
    have h1 := mul_le_mul_of_nonneg_left hsum_le1 hq1_pos.le
    rw [sum_powersetCard_erase_eq hq2 (by omega) f x hsum] at h1
    have hmul_q := hmul_clear _ (le_of_mul_le_mul_right (by linarith :
      (ℓ : ℝ) * (1 - f x) * (Nat.choose (q - 1) ℓ : ℝ) ≤
        ((q : ℝ) - 1) * ((ℓ : ℝ) / (q : ℝ) + δ₀) * (Nat.choose (q - 1) ℓ : ℝ))
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega : ℓ ≤ q - 1))))
    have hstep1 := hmul_c (ℓ : ℝ) (Nat.one_le_cast.mpr hℓ)
    have hid1 : (ℓ : ℝ) * (q : ℝ) * ((q : ℝ)⁻¹ - (q : ℝ) * δ₀) =
        (ℓ : ℝ) - (ℓ : ℝ) * (q : ℝ) * (q : ℝ) * δ₀ := by
      rw [mul_sub, mul_assoc (ℓ : ℝ), hq_inv, mul_one]; ring
    exact le_of_mul_le_mul_left (by linarith) (mul_pos hℓpos hqpos)
  · let S₂ := E.powersetCard (ℓ - 1)
    have hS₂_card : S₂.card = Nat.choose (q - 1) (ℓ - 1) := by rw [card_powersetCard, hE_card]
    have hsum_le2 : (S₂.card : ℝ) * f x + ∑ B ∈ S₂, ∑ y ∈ B, f y ≤
        (S₂.card : ℝ) * ((ℓ : ℝ) / (q : ℝ) + δ₀) := by
      have hpt : ∀ B ∈ S₂, f x + ∑ y ∈ B, f y ≤ (ℓ : ℝ) / (q : ℝ) + δ₀ := fun B hBm ↦ by
        have hBE := mem_powersetCard.mp hBm
        have hxB : x ∉ B := fun hx ↦ notMem_erase x univ (hBE.1 hx)
        simpa [sum_insert hxB] using hA ⟨insert x B, by
          rw [card_insert_of_notMem hxB, hBE.2, Nat.sub_add_cancel hℓ]⟩
      simpa [sum_add_distrib, sum_const, nsmul_eq_mul, mul_add] using sum_le_sum hpt
    have h1 := mul_le_mul_of_nonneg_left hsum_le2 hq1_pos.le
    rw [mul_add, sum_powersetCard_erase_eq hq2 (by omega) f x hsum, hS₂_card,
      Nat.cast_sub hℓ, Nat.cast_one] at h1
    have hmul_q := hmul_clear _ (le_of_mul_le_mul_right (by linarith :
      (((q : ℝ) - 1) * f x + ((ℓ : ℝ) - 1) * (1 - f x)) * (Nat.choose (q - 1) (ℓ - 1) : ℝ) ≤
        ((q : ℝ) - 1) * ((ℓ : ℝ) / (q : ℝ) + δ₀) * (Nat.choose (q - 1) (ℓ - 1) : ℝ))
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega : ℓ - 1 ≤ q - 1))))
    have hqℓ_pos : (0 : ℝ) < (q : ℝ) - (ℓ : ℝ) := by
      linarith [show (ℓ : ℝ) + 1 ≤ q by exact_mod_cast hℓq]
    have hstep := hmul_c ((q : ℝ) - (ℓ : ℝ)) (by
      linarith [show (ℓ : ℝ) + 1 ≤ q by exact_mod_cast hℓq])
    have hid2 : ((q : ℝ) - (ℓ : ℝ)) * (q : ℝ) * ((q : ℝ)⁻¹ + (q : ℝ) * δ₀) =
        ((q : ℝ) - (ℓ : ℝ)) + ((q : ℝ) - (ℓ : ℝ)) * (q : ℝ) * (q : ℝ) * δ₀ := by
      rw [mul_add, mul_assoc ((q : ℝ) - (ℓ : ℝ)), hq_inv, mul_one]; ring
    exact le_of_mul_le_mul_left (by linarith) (mul_pos hqℓ_pos hqpos)

private lemma block_symbol_bounds_of_lSet_upper {q n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q)
    (B : Finset (Fin n)) (hB : 0 < B.card) (c : Fin n → Fin q) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (hupper : ∀ T : LSet q ℓ,
      ((B.filter fun j ↦ c j ∈ T.1).card : ℝ) ≤ ((ℓ : ℝ) / (q : ℝ) + δ₀) * (B.card : ℝ))
    (x : Fin q) :
    ((q : ℝ)⁻¹ - (q : ℝ) * δ₀) * (B.card : ℝ) ≤ ((B.filter fun j ↦ c j = x).card : ℝ) ∧
      ((B.filter fun j ↦ c j = x).card : ℝ) ≤ ((q : ℝ)⁻¹ + (q : ℝ) * δ₀) * (B.card : ℝ) := by
  have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB
  let f : Fin q → ℝ := fun a ↦ ((B.filter fun j ↦ c j = a).card : ℝ) / (B.card : ℝ)
  have hsum : ∑ a : Fin q, f a = 1 := by
    have hs : ∑ a : Fin q, ((B.filter fun j ↦ c j = a).card : ℝ) = (B.card : ℝ) := by
      exact_mod_cast (card_eq_sum_card_fiberwise (f := c) (s := B) (t := univ)
        fun _ _ ↦ mem_univ _).symm
    dsimp only [f]; rw [← sum_div, hs, div_self hBpos.ne']
  have hT_sum : ∀ T : LSet q ℓ, ∑ a ∈ T.1, f a ≤ (ℓ : ℝ) / (q : ℝ) + δ₀ := fun T ↦ by
    have hsr : ∑ a ∈ T.1, ((B.filter fun j ↦ c j = a).card : ℝ) =
        ((B.filter fun j ↦ c j ∈ T.1).card : ℝ) := by
      exact_mod_cast ((card_eq_sum_card_fiberwise (f := c) (s := B.filter fun j ↦ c j ∈ T.1)
        (t := T.1) fun _ hj ↦ (mem_filter.mp hj).2).trans
        (sum_congr rfl fun a ha ↦ congrArg card (by
          ext j; simp only [mem_filter]
          exact ⟨fun ⟨⟨hjB, _⟩, hja⟩ ↦ ⟨hjB, hja⟩,
            fun ⟨hjB, hja⟩ ↦ ⟨⟨hjB, hja ▸ ha⟩, hja⟩⟩))).symm
    dsimp only [f]; rw [← sum_div, hsr, div_le_iff₀ hBpos]; exact hupper T
  have hb := subset_sum_bounds hℓ hℓq f hsum hδ₀ hT_sum x
  exact ⟨by simpa [f, div_mul_cancel₀ _ hBpos.ne'] using mul_le_mul_of_nonneg_right hb.1 hBpos.le,
    by simpa [f, div_mul_cancel₀ _ hBpos.ne'] using mul_le_mul_of_nonneg_right hb.2 hBpos.le⟩

private lemma exists_delta0_bounds_lr (q L : ℕ) (hq : 2 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ (q : ℝ) * δ₀ ≤ 1 / (2 * (q : ℝ)) ∧
      ((q : ℝ)⁻¹ + (q : ℝ) * δ₀) ^ L - (q : ℝ)⁻¹ ^ L ≤ ε ∧
      (q : ℝ)⁻¹ ^ L - ((q : ℝ)⁻¹ - (q : ℝ) * δ₀) ^ L ≤ ε := by
  have hqr : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; have hqpos : (0 : ℝ) < q := by linarith
  let g₁ : ℝ → ℝ := fun x ↦ ((q : ℝ)⁻¹ + (q : ℝ) * x) ^ L - (q : ℝ)⁻¹ ^ L
  let g₂ : ℝ → ℝ := fun x ↦ (q : ℝ)⁻¹ ^ L - ((q : ℝ)⁻¹ - (q : ℝ) * x) ^ L
  obtain ⟨r₁, hr₁, hb1⟩ := Metric.tendsto_nhds_nhds.mp
    (by simpa [g₁] using (by dsimp [g₁]; fun_prop : ContinuousAt g₁ 0).tendsto) ε hε
  obtain ⟨r₂, hr₂, hb2⟩ := Metric.tendsto_nhds_nhds.mp
    (by simpa [g₂] using (by dsimp [g₂]; fun_prop : ContinuousAt g₂ 0).tendsto) ε hε
  let δ₀ : ℝ := min (1 / (2 * (q : ℝ) ^ 2)) (min (r₁ / 2) (r₂ / 2))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (lt_min (half_pos hr₁) (half_pos hr₂))
  refine ⟨δ₀, hδ₀_pos,
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hqpos.le).trans_eq (by field_simp [hqpos.ne']),
    (le_abs_self _).trans (by simpa [Real.dist_eq] using (hb1 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀_pos]
      exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁)))).le),
    (le_abs_self _).trans (by simpa [Real.dist_eq] using (hb2 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀_pos]
      exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₂)))).le)⟩

private lemma pow_sub_le_mul_pow (M K : ℝ) (hK : 0 ≤ K) (hKM : K ≤ M) :
    ∀ {L : ℕ}, 1 ≤ L → M ^ L - (L : ℝ) * K * M ^ (L - 1) ≤ (M - K) ^ L := by
  intro L hL; have hM : 0 ≤ M := hK.trans hKM
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hmul := pow_succ (M - K) k ▸ mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hKM)
      have hpow : M ^ (k - 1) * M = M ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
      have hid : (M ^ k - (k : ℝ) * K * M ^ (k - 1)) * (M - K) =
          M ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * K * M ^ k + (k : ℝ) * K ^ 2 * M ^ (k - 1) := by
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        calc (M ^ k - (k : ℝ) * K * M ^ (k - 1)) * (M - K)
            = M ^ k * M - K * M ^ k - (k : ℝ) * K * (M ^ (k - 1) * M) +
                (k : ℝ) * K ^ 2 * M ^ (k - 1) := by ring
          _ = _ := by rw [hpow]; ring
      rw [Nat.add_sub_cancel]
      linarith [show (0 : ℝ) ≤ (k : ℝ) * K ^ 2 * M ^ (k - 1) by positivity]

private lemma abs_avgRadLR_sub_fLR_le {q n ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ ≤ q) (hn : 0 < n)
    (t : Fin L → Fin n → Fin q) {ε : ℝ} (hε : 0 ≤ ε)
    (ht : ∀ u : Fin L → Fin q, |tupleType t u - (q : ℝ)⁻¹ ^ L| ≤ ε)
    {ω : Fin L → ℝ} (hω : ω ∈ Optimization.piStdSimplex (Fin L)) :
    |avgRadLR ω (phiLRVec ℓ ∘ t) - fLR ℓ (uniformDist q) ω| ≤ (q : ℝ) ^ L * ε := by
  obtain ⟨A₀⟩ := nonempty_lSet hℓq; let _ : Nonempty (LSet q ℓ) := ⟨A₀⟩
  have hω_prob := Optimization.mem_piStdSimplex_iff.mp hω
  have hprod : ∀ u : Fin L → Fin q, (∏ i : Fin L, uniformDist q (u i)) = (q : ℝ)⁻¹ ^ L := fun u ↦ by
    simp only [uniformDist_apply, prod_const, card_univ, Fintype.card_fin]
  have hdiff : avgRadLR ω (phiLRVec ℓ ∘ t) - fLR ℓ (uniformDist q) ω =
      ∑ u : Fin L → Fin q, ((q : ℝ)⁻¹ ^ L - tupleType t u) * maxOmegaLR ℓ ω u := by
    rw [avgRadLR_eq_one_sub_sum_tupleType hℓ hℓq hn hω t, fLR_def]; simp_rw [hprod]
    have hsplit : (1 - ∑ u : Fin L → Fin q, tupleType t u * maxOmegaLR ℓ ω u) -
        (1 - ∑ u : Fin L → Fin q, (q : ℝ)⁻¹ ^ L * maxOmegaLR ℓ ω u) =
        ∑ u : Fin L → Fin q,
          ((q : ℝ)⁻¹ ^ L * maxOmegaLR ℓ ω u - tupleType t u * maxOmegaLR ℓ ω u) := by
      rw [sum_sub_distrib]; ring
    rw [hsplit]; exact sum_congr rfl fun u _ ↦ by ring
  have hmax : ∀ u : Fin L → Fin q, 0 ≤ maxOmegaLR ℓ ω u ∧ maxOmegaLR ℓ ω u ≤ 1 := fun u ↦ by
    rw [maxOmegaLR_def]; simp only [hℓq, ↓reduceDIte]
    refine ⟨le_trans (sum_nonneg fun i _ ↦ by split_ifs <;> [exact hω_prob.nonneg i; exact le_rfl])
      (le_sup' (fun A : LSet q ℓ ↦ ∑ i : Fin L, if u i ∈ A.1 then ω i else 0) (mem_univ A₀)),
      sup'_le _ _ fun A _ ↦ (sum_le_sum fun i _ ↦ by
        split_ifs <;> [exact le_rfl; exact hω_prob.nonneg i]).trans_eq hω_prob.sum_eq_one⟩
  rw [hdiff]
  calc |∑ u, ((q : ℝ)⁻¹ ^ L - tupleType t u) * maxOmegaLR ℓ ω u|
      ≤ ∑ u, |((q : ℝ)⁻¹ ^ L - tupleType t u) * maxOmegaLR ℓ ω u| := abs_sum_le_sum_abs _ _
    _ = ∑ u, |tupleType t u - (q : ℝ)⁻¹ ^ L| * maxOmegaLR ℓ ω u :=
        sum_congr rfl fun u _ ↦ by rw [abs_mul, abs_sub_comm, abs_of_nonneg (hmax u).1]
    _ ≤ ∑ _u : Fin L → Fin q, ε * 1 :=
        sum_le_sum fun u _ ↦ mul_le_mul (ht u) (hmax u).2 (hmax u).1 hε
    _ = (q : ℝ) ^ L * ε := by simp [sum_const, nsmul_eq_mul]

private def blockSet {q n k : ℕ} (v : Fin k → Fin q) (t : Fin k → Fin n → Fin q) :
    Finset (Fin n) := univ.filter fun j : Fin n ↦ (fun i : Fin k ↦ t i j) = v

private lemma blockSet_snoc {q n k : ℕ} (v' : Fin (k + 1) → Fin q)
    (t : Fin k → Fin n → Fin q) (c : Fin n → Fin q) :
    blockSet v' (Fin.snoc t c) =
      (blockSet (v' ∘ Fin.castSucc) t).filter fun j ↦ c j = v' (Fin.last k) := by
  ext j
  simp only [blockSet, mem_filter, mem_univ, true_and, funext_iff, Fin.forall_fin_succ',
    Fin.snoc_castSucc, Fin.snoc_last]; rfl

private lemma card_bad_block_lt_lr {q n ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q) (hn : 0 < n)
    {C : Finset (Fin n → Fin q)} {δ₀ μ δ : ℝ} (hδ₀ : 0 < δ₀)
    (hδ₀_le : δ₀ ≤ 1 - (ℓ : ℝ) / (q : ℝ)) (hμ : 0 < μ) (hδ : δ = μ * δ₀)
    (hno : ¬ ∃ C' ⊆ C, s ≤ C'.card ∧ radCodeLR C' ℓ ≤ 1 - (ℓ : ℝ) / (q : ℝ) - δ)
    {A : Finset (Fin n)} (hA : μ * (n : ℝ) ≤ (A.card : ℝ)) (T : LSet q ℓ) :
    (C.filter fun c ↦
      ((ℓ : ℝ) / (q : ℝ) + δ₀) * (A.card : ℝ) < ((A.filter fun j ↦ c j ∈ T.1).card : ℝ)).card <
      Nat.choose q ℓ * s := by
  classical
  let Bad := C.filter fun c ↦
    ((ℓ : ℝ) / (q : ℝ) + δ₀) * (A.card : ℝ) < ((A.filter fun j ↦ c j ∈ T.1).card : ℝ)
  change Bad.card < Nat.choose q ℓ * s; by_contra! hge
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hApos : (0 : ℝ) < A.card := lt_of_lt_of_le (mul_pos hμ hnpos) hA
  have hproj_rad : radCodeLR (projCode A Bad) ℓ ≤ 1 - (ℓ : ℝ) / (q : ℝ) - δ₀ := by
    refine radCodeLR_le_of_center (Nat.cast_pos.mp hApos) (sub_nonneg.mpr hδ₀_le) (fun _ ↦ T)
      fun w hw ↦ ?_
    obtain ⟨c, hcBad, hcw⟩ := mem_projCode.mp hw; have hc_lt := (mem_filter.mp hcBad).2
    have hmatch : (univ.filter fun k : Fin A.card ↦ w k ∈ T.1).card =
        (A.filter fun j ↦ c j ∈ T.1).card := hcw ▸ card_filter_proj_mem A c T.1
    have hpart : distLR w (fun _ ↦ T) + (A.filter fun j ↦ c j ∈ T.1).card = A.card := by
      rw [← hmatch, distLR_def, add_comm]
      simpa using (univ : Finset (Fin A.card)).card_filter_add_card_filter_not (fun k ↦ w k ∈ T.1)
    have hcast : (distLR w (fun _ ↦ T) : ℝ) + ((A.filter fun j ↦ c j ∈ T.1).card : ℝ) =
        (A.card : ℝ) := by exact_mod_cast hpart
    rw [div_le_iff₀ hApos]; linarith
  obtain ⟨C', hC'Bad, hC's, hC'rad⟩ := radCodeLR_projection_subcode hℓ hℓq.le hn A hge hproj_rad
  have hδ_le := hδ ▸ mul_le_mul_of_nonneg_right ((le_div_iff₀ hnpos).mpr hA) hδ₀.le
  exact hno ⟨C', hC'Bad.trans (filter_subset _ _), hC's, hC'rad.trans (by linarith)⟩

private lemma card_bad_all_le_lr {q n ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q) (hn : 0 < n)
    {C : Finset (Fin n → Fin q)} {δ₀ μ δ : ℝ} (hδ₀ : 0 < δ₀)
    (hδ₀_le : δ₀ ≤ 1 - (ℓ : ℝ) / (q : ℝ)) (hμ : 0 < μ) (hδ : δ = μ * δ₀)
    (hno : ¬ ∃ C' ⊆ C, s ≤ C'.card ∧ radCodeLR C' ℓ ≤ 1 - (ℓ : ℝ) / (q : ℝ) - δ)
    {A : Finset (Fin n)} (hA : μ * (n : ℝ) ≤ (A.card : ℝ)) :
    (C.filter fun c ↦ ¬ ∀ T : LSet q ℓ, ((A.filter fun j ↦ c j ∈ T.1).card : ℝ) ≤
        ((ℓ : ℝ) / (q : ℝ) + δ₀) * (A.card : ℝ)).card ≤ (Nat.choose q ℓ) ^ 2 * s := by
  classical
  let BadT : LSet q ℓ → Finset (Fin n → Fin q) := fun T ↦ C.filter fun c ↦
    ((ℓ : ℝ) / (q : ℝ) + δ₀) * (A.card : ℝ) < ((A.filter fun j ↦ c j ∈ T.1).card : ℝ)
  have hsub : C.filter (fun c ↦ ¬ ∀ T : LSet q ℓ, ((A.filter fun j ↦ c j ∈ T.1).card : ℝ) ≤
      ((ℓ : ℝ) / (q : ℝ) + δ₀) * (A.card : ℝ)) ⊆ univ.biUnion BadT := by
    intro c hc; obtain ⟨hcC, hcnot⟩ := mem_filter.mp hc; push Not at hcnot
    obtain ⟨T, hT⟩ := hcnot; exact mem_biUnion.mpr ⟨T, mem_univ T, mem_filter.mpr ⟨hcC, hT⟩⟩
  calc (C.filter _).card ≤ (univ.biUnion BadT).card := card_le_card hsub
    _ ≤ ∑ T : LSet q ℓ, (BadT T).card := card_biUnion_le
    _ ≤ ∑ _T : LSet q ℓ, Nat.choose q ℓ * s :=
        sum_le_sum fun T _ ↦ (card_bad_block_lt_lr hℓ hℓq hn hδ₀ hδ₀_le hμ hδ hno hA T).le
    _ = (Nat.choose q ℓ) ^ 2 * s := by
        rw [sum_const, card_univ, card_lSet, smul_eq_mul, sq, mul_assoc]

end AbundanceHelpers

/-! ### 4. Random-Like Tuple Abundance Dichotomy -/

section AbundanceTheorem

private noncomputable def goodPrefixes {q n : ℕ} (δ₀ : ℝ) (C : Finset (Fin n → Fin q)) (k : ℕ) :
    Finset (Fin k → Fin n → Fin q) := by
  classical
  exact univ.filter fun t : Fin k → Fin n → Fin q ↦ Function.Injective t ∧ (∀ i, t i ∈ C) ∧
    ∀ v : Fin k → Fin q, ((q : ℝ)⁻¹ - (q : ℝ) * δ₀) ^ k * (n : ℝ) ≤ ((blockSet v t).card : ℝ) ∧
      ((blockSet v t).card : ℝ) ≤ ((q : ℝ)⁻¹ + (q : ℝ) * δ₀) ^ k * (n : ℝ)

private lemma mem_goodPrefixes {q n k : ℕ} {δ₀ : ℝ} {C : Finset (Fin n → Fin q)}
    {t : Fin k → Fin n → Fin q} :
    t ∈ goodPrefixes δ₀ C k ↔ Function.Injective t ∧ (∀ i, t i ∈ C) ∧ ∀ v : Fin k → Fin q,
      ((q : ℝ)⁻¹ - (q : ℝ) * δ₀) ^ k * (n : ℝ) ≤ ((blockSet v t).card : ℝ) ∧
        ((blockSet v t).card : ℝ) ≤ ((q : ℝ)⁻¹ + (q : ℝ) * δ₀) ^ k * (n : ℝ) := by
  classical simp [goodPrefixes]

private lemma card_goodPrefixes_ge {q n ℓ L s : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q) (hn : 0 < n)
    {C : Finset (Fin n → Fin q)} {δ₀ μ δ : ℝ} (hδ₀ : 0 < δ₀)
    (hlow_pos : 0 < (q : ℝ)⁻¹ - (q : ℝ) * δ₀) (hlow_le1 : (q : ℝ)⁻¹ - (q : ℝ) * δ₀ ≤ 1)
    (hδ₀_le : δ₀ ≤ 1 - (ℓ : ℝ) / (q : ℝ)) (hμ_def : μ = ((q : ℝ)⁻¹ - (q : ℝ) * δ₀) ^ L)
    (hδ : δ = μ * δ₀)
    (hno : ¬ ∃ C' ⊆ C, s ≤ C'.card ∧ radCodeLR C' ℓ ≤ 1 - (ℓ : ℝ) / (q : ℝ) - δ) :
    ∀ {k : ℕ}, k ≤ L →
      (C.card - (L + q ^ L * (Nat.choose q ℓ) ^ 2 * s)) ^ k ≤ (goodPrefixes δ₀ C k).card := by
  classical
  have hμ : 0 < μ := hμ_def ▸ pow_pos hlow_pos L
  intro k hkL; induction k with
  | zero =>
      rw [pow_zero]; refine card_pos.mpr ⟨Fin.elim0, mem_goodPrefixes.mpr
        ⟨fun a _ _ ↦ Fin.elim0 a, fun i ↦ Fin.elim0 i, fun v ↦ ?_⟩⟩
      have hb : blockSet v (Fin.elim0 : Fin 0 → Fin n → Fin q) = univ := by
        ext j; simp [blockSet, funext_iff]
      simp [hb]
  | succ k ih =>
      have hk : k ≤ L := Nat.le_of_succ_le hkL
      let K : ℕ := L + q ^ L * (Nat.choose q ℓ) ^ 2 * s
      let badImg : (Fin k → Fin n → Fin q) → Finset (Fin n → Fin q) := fun t ↦ univ.image t
      let badBlk : (Fin k → Fin n → Fin q) → Finset (Fin n → Fin q) :=
        fun t ↦ univ.biUnion fun v : Fin k → Fin q ↦ C.filter fun c ↦
          ¬ ∀ T : LSet q ℓ, (((blockSet v t).filter fun j ↦ c j ∈ T.1).card : ℝ) ≤
            ((ℓ : ℝ) / (q : ℝ) + δ₀) * ((blockSet v t).card : ℝ)
      let goodExt : (Fin k → Fin n → Fin q) → Finset (Fin n → Fin q) :=
        fun t ↦ C \ (badImg t ∪ badBlk t)
      have hgoodExt_card : ∀ t ∈ goodPrefixes δ₀ C k, C.card - K ≤ (goodExt t).card := by
        intro t ht; have ht_blk := (mem_goodPrefixes.mp ht).2.2
        have hbadImg_le : (badImg t).card ≤ L := card_image_le.trans (by simp [hk])
        have hbadBlk_le : (badBlk t).card ≤ q ^ L * (Nat.choose q ℓ) ^ 2 * s := by
          refine card_biUnion_le.trans ((sum_le_sum fun v _ ↦ card_bad_all_le_lr hℓ hℓq hn hδ₀
            hδ₀_le hμ hδ hno ((mul_le_mul_of_nonneg_right (hμ_def ▸ pow_le_pow_of_le_one
              hlow_pos.le hlow_le1 hk) (Nat.cast_nonneg n)).trans (ht_blk v).1)).trans ?_)
          simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
            ← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hk))
        have hbad_le := (card_union_le _ _).trans (Nat.add_le_add hbadImg_le hbadBlk_le)
        have hsub : C ⊆ goodExt t ∪ (badImg t ∪ badBlk t) := fun x hx ↦ by
          by_cases hxB : x ∈ badImg t ∪ badBlk t <;> simp [goodExt, hx, hxB]
        have hsdiff := (card_le_card hsub).trans (card_union_le _ _); omega
      let S := (goodPrefixes δ₀ C k).sigma goodExt
      have hmap : ∀ p ∈ S, Fin.snoc p.1 p.2 ∈ goodPrefixes δ₀ C (k + 1) := by
        intro p hp; obtain ⟨ht, hc⟩ := mem_sigma.mp hp
        obtain ⟨ht_inj, ht_mem, ht_blk⟩ := mem_goodPrefixes.mp ht
        have hcC : p.2 ∈ C := (mem_sdiff.mp hc).1; have hc_not := (mem_sdiff.mp hc).2
        have hne : ∀ j, p.1 j ≠ p.2 := fun j hj ↦
          hc_not (mem_union_left _ (mem_image.mpr ⟨j, mem_univ _, hj⟩))
        refine mem_goodPrefixes.mpr ⟨fun i₁ i₂ ↦ ?_,
          fun i ↦ Fin.lastCases (by simpa using hcC) (fun j ↦ by simpa using ht_mem j) i,
          fun v' ↦ ?_⟩
        · revert i₁ i₂
          refine Fin.lastCases
            (Fin.lastCases (fun _ ↦ rfl) fun j₂ h ↦ absurd (by simpa using h.symm) (hne j₂))
            (fun j₁ ↦ Fin.lastCases (fun h ↦ absurd (by simpa using h) (hne j₁))
              fun j₂ h ↦ congrArg Fin.castSucc (ht_inj (by simpa using h)))
        · let v : Fin k → Fin q := v' ∘ Fin.castSucc
          have hupper : ∀ T : LSet q ℓ, (((blockSet v p.1).filter fun j ↦ p.2 j ∈ T.1).card : ℝ) ≤
              ((ℓ : ℝ) / (q : ℝ) + δ₀) * ((blockSet v p.1).card : ℝ) := by
            by_contra hnot; exact hc_not (mem_union_right _ (mem_biUnion.mpr
              ⟨v, mem_univ _, mem_filter.mpr ⟨hcC, hnot⟩⟩))
          have hprev := ht_blk v; have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          have hB_pos : 0 < (blockSet v p.1).card := Nat.cast_pos.mp (lt_of_lt_of_le
            (mul_pos hμ hnpos) ((mul_le_mul_of_nonneg_right
              (hμ_def ▸ pow_le_pow_of_le_one hlow_pos.le hlow_le1 hk) hnpos.le).trans hprev.1))
          have hsym := block_symbol_bounds_of_lSet_upper hℓ hℓq (blockSet v p.1) hB_pos p.2
            hδ₀.le hupper (v' (Fin.last k))
          rw [blockSet_snoc v' p.1 p.2, pow_succ', mul_assoc, pow_succ', mul_assoc]
          exact ⟨(mul_le_mul_of_nonneg_left hprev.1 hlow_pos.le).trans hsym.1,
            hsym.2.trans (mul_le_mul_of_nonneg_left hprev.2 (by positivity))⟩
      have hinj : Set.InjOn (fun p : Σ _ : Fin k → Fin n → Fin q, Fin n → Fin q ↦
          (Fin.snoc p.1 p.2 : Fin (k + 1) → Fin n → Fin q)) (S : Set _) := by
        intro ⟨t₁, c₁⟩ _ ⟨t₂, c₂⟩ _ h12
        obtain rfl : t₁ = t₂ := funext fun i ↦ by simpa using congrFun h12 (Fin.castSucc i)
        obtain rfl : c₁ = c₂ := by simpa using congrFun h12 (Fin.last k)
        rfl
      have hS_ge : (C.card - K) ^ (k + 1) ≤ S.card := by
        rw [pow_succ, card_sigma]
        exact (Nat.mul_le_mul_right _ (ih hk)).trans
          (by simpa [sum_const, smul_eq_mul] using sum_le_sum hgoodExt_card)
      exact hS_ge.trans (card_le_card_of_injOn _ hmap hinj)

/-- **Random-like tuple abundance dichotomy for list-recovery** (`list-rec.tex`): for fixed
`1 ≤ ℓ < q`, `L ≥ 1`, and `ε > 0`, there exists `δ > 0` such that any sufficiently large code
`C ⊆ [q]^n` either contains a subcode `C'` of size at least `s` with `ℓ`-radius at most
`1 - ℓ/q - δ`, or contains at least `|C|^L - cConst * |C|^(L-1)` injective `L`-tuples whose
empirical type is within `ε` of uniform and whose weighted average `ℓ`-radius is within `q^L * ε`
of `fLR ℓ (uniformDist q) ω` for all simplex weights `ω`. -/
theorem exists_randomLike_or_biased_subcode_lr (q ℓ L : ℕ) (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℕ, ∃ (M₀ : ℕ) (cConst : ℝ), 0 ≤ cConst ∧
        ∀ (n : ℕ) (C : Finset (Fin n → Fin q)), M₀ ≤ C.card →
          (∃ C' ⊆ C, s ≤ C'.card ∧ radCodeLR C' ℓ ≤ 1 - (ℓ : ℝ) / (q : ℝ) - δ) ∨
          (∃ T : Finset (Fin L → Fin n → Fin q),
            (∀ t ∈ T, Function.Injective t ∧ ∀ i : Fin L, t i ∈ C) ∧
            ((C.card : ℝ) ^ L - cConst * (C.card : ℝ) ^ (L - 1) ≤ (T.card : ℝ)) ∧
            ∀ t ∈ T, (∀ u : Fin L → Fin q, |tupleType t u - (q : ℝ)⁻¹ ^ L| ≤ ε) ∧
              ∀ ω ∈ Optimization.piStdSimplex (Fin L),
                |avgRadLR ω (phiLRVec ℓ ∘ t) - fLR ℓ (uniformDist q) ω| ≤ (q : ℝ) ^ L * ε) := by
  classical
  have hq2 : 2 ≤ q := by omega
  have hqr : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq2
  obtain ⟨δ₀, hδ₀_pos, hδ₀_bound, hε_up, hε_low⟩ := exists_delta0_bounds_lr q L hq2 hε
  let μ : ℝ := ((q : ℝ)⁻¹ - (q : ℝ) * δ₀) ^ L; let δ : ℝ := μ * δ₀
  have hlow_ge : 1 / (2 * (q : ℝ)) ≤ (q : ℝ)⁻¹ - (q : ℝ) * δ₀ := by
    have hqne : (q : ℝ) ≠ 0 := by positivity
    rw [← one_div]
    linarith [show 1 / (q : ℝ) - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) by field_simp [hqne]; ring]
  have hlow_pos : 0 < (q : ℝ)⁻¹ - (q : ℝ) * δ₀ := lt_of_lt_of_le (by positivity) hlow_ge
  have hlow_le1 : (q : ℝ)⁻¹ - (q : ℝ) * δ₀ ≤ 1 := by
    have hqinv : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hnn : 0 ≤ (q : ℝ) * δ₀ := mul_nonneg (by positivity) hδ₀_pos.le; linarith
  have hδ₀_le_rad : δ₀ ≤ 1 - (ℓ : ℝ) / (q : ℝ) := by
    have hqpos : (0 : ℝ) < q := by positivity
    have h1 := le_mul_of_one_le_left hδ₀_pos.le (by linarith : (1 : ℝ) ≤ q)
    have h2 : 1 / (2 * (q : ℝ)) ≤ 1 / (q : ℝ) := one_div_le_one_div_of_le hqpos (by linarith)
    have hℓ1 : (ℓ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hℓq
    linarith [show 1 / (q : ℝ) ≤ 1 - (ℓ : ℝ) / (q : ℝ) by
      rw [le_sub_iff_add_le, ← add_div, div_le_one hqpos]; linarith]
  refine ⟨δ, mul_pos (pow_pos hlow_pos L) hδ₀_pos, fun s ↦ ?_⟩
  let K : ℕ := L + q ^ L * (Nat.choose q ℓ) ^ 2 * s; let M₀ : ℕ := max 2 (max s K)
  refine ⟨M₀, (L : ℝ) * (K : ℝ), by positivity, fun n C hC_card ↦ ?_⟩
  have hMK : K ≤ M₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hn : 0 < n := by
    by_contra! hn0; have hn_eq : n = 0 := Nat.le_zero.mp hn0; subst hn_eq
    have hM2 : 2 ≤ M₀ := le_max_left _ _
    have hcard_le1 : C.card ≤ 1 := (card_le_univ C).trans (by simp); omega
  by_cases hcase1 : ∃ C' ⊆ C, s ≤ C'.card ∧ radCodeLR C' ℓ ≤ 1 - (ℓ : ℝ) / (q : ℝ) - δ
  · exact Or.inl hcase1
  · right; let T := goodPrefixes δ₀ C L
    refine ⟨T, fun t ht ↦ let hm := mem_goodPrefixes.mp ht; ⟨hm.1, hm.2.1⟩, ?_, ?_⟩
    · have hKC : K ≤ C.card := hMK.trans hC_card
      have hT_real : ((C.card - K : ℕ) : ℝ) ^ L ≤ (T.card : ℝ) := by
        exact_mod_cast card_goodPrefixes_ge hℓ hℓq hn hδ₀_pos hlow_pos hlow_le1 hδ₀_le_rad
          rfl rfl hcase1 le_rfl
      rw [Nat.cast_sub hKC] at hT_real
      exact (pow_sub_le_mul_pow (C.card : ℝ) (K : ℝ) (Nat.cast_nonneg K)
        (Nat.cast_le.mpr hKC) hL).trans hT_real
    · intro t ht
      have htyp : ∀ u : Fin L → Fin q, |tupleType t u - (q : ℝ)⁻¹ ^ L| ≤ ε := fun u ↦ by
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hblk := (mem_goodPrefixes.mp ht).2.2 u
        rw [show tupleType t u = ((blockSet u t).card : ℝ) / (n : ℝ) by
          rw [tupleType_def, div_eq_inv_mul]; rfl]
        exact abs_sub_le_iff.mpr ⟨by linarith [(div_le_iff₀ hnpos).mpr hblk.2],
          by linarith [(le_div_iff₀ hnpos).mpr hblk.1]⟩
      exact ⟨htyp, fun ω hω ↦ abs_avgRadLR_sub_fLR_le hℓ hℓq.le hn t hε.le htyp hω⟩

end AbundanceTheorem

end Papers.arxiv_2309_01800
