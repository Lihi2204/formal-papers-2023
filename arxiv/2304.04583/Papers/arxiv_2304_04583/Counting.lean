module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, "Ranking and Unranking
   k-subsequence universal words", arXiv:2304.04583 (v1), https://arxiv.org/abs/2304.04583.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04583.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Counting Arches and $k$-Subsequence Universal Words

Formalization of Section 3 (`\label{sec:counting}`, lines 209–358) of Duncan Adamson,
*"Ranking and Unranking k-subsequence universal words"* (`arXiv:2304.04583v1`), on top of
`Papers.«arxiv-2304.04583».Defs`.

## Main declarations

- `Papers.«arxiv-2304.04583».card_universalWords_zero`:
  exact count $|\mathcal{U}(n, 0, \sigma)| = \sigma^n$.
- `Papers.«arxiv-2304.04583».card_not_oneUniversal_int`,
  `Papers.«arxiv-2304.04583».card_not_oneUniversal`:
  inclusion-exclusion count $|\Sigma^n \setminus \mathcal{U}(n, 1, \sigma)| =
  \sum_{i=1}^{\sigma} (-1)^{i+1} \binom{\sigma}{i} (\sigma - i)^n$
  (repaired `\label{lem:0_universal}`).
- `Papers.«arxiv-2304.04583».card_universalWords_one_int`,
  `Papers.«arxiv-2304.04583».card_universalWords_one`:
  exact count $|\mathcal{U}(n, 1, \sigma)| = \sigma^n - \sum_{i=1}^{\sigma} (-1)^{i+1}
  \binom{\sigma}{i} (\sigma - i)^n$ (`\label{col:1_universal}`).
- `Papers.«arxiv-2304.04583».card_archesOfLength`:
  exact count $\sigma(\sigma - 1)^{n - 1} - \sum_{i=2}^{\sigma} (-1)^i i \binom{\sigma}{i}
  (\sigma - i)^{n - 1}$ of length-$n$ arches (`\label{col:arches}`).
- `Papers.«arxiv-2304.04583».suffixSet`,
  `Papers.«arxiv-2304.04583».countSuffixesFromPrefix`,
  `Papers.«arxiv-2304.04583».card_suffixSet_eq_countSuffixesFromPrefix`:
  prefix-conditioned suffix set $\mathcal{S}(v)$ and proof that $|\mathcal{S}(v)|$ equals the
  repaired suffix counter (`\label{lem:suffixToCountSuffix}`).
- `Papers.«arxiv-2304.04583».card_universalWords_eq_countSuffixes_zero`,
  `Papers.«arxiv-2304.04583».card_universalWords_eq_sigma_mul`:
  specialization at $v = \varepsilon$ yielding $|\mathcal{U}(n, k, \sigma)|$
  (`\label{thm:counting}`).
-/

public section

namespace Papers.arxiv_2304_04583

/-! ### 1. Counting $0$-Universal, Non-$1$-Universal, and $1$-Universal Words -/

/-- Every word in $\Sigma^n$ is `0`-subsequence universal, so
`|\mathcal{U}(n, 0, \sigma)| = \sigma^n`. -/
theorem card_universalWords_zero (n σ : ℕ) : (universalWords n 0 σ).card = σ ^ n := by
  have heq : universalWords n 0 σ = wordsOfLength n σ := by
    ext w; simp only [mem_universalWords_iff, isSigmaUniversal_zero_iff, mem_wordsOfLength_iff]
  rw [heq, card_wordsOfLength]

private noncomputable def wordsAvoiding (n σ : ℕ) (S : Finset ℕ) : Finset (List ℕ) := by
  classical exact (wordsOfLength n σ).filter fun w ↦ ∀ a ∈ S, a ∉ w

private lemma mem_wordsAvoiding_iff {n σ : ℕ} {S : Finset ℕ} {w : List ℕ} :
    w ∈ wordsAvoiding n σ S ↔ w.length = n ∧ IsWordOver σ w ∧ ∀ a ∈ S, a ∉ w := by
  classical simp only [wordsAvoiding, Finset.mem_filter, mem_wordsOfLength_iff, and_assoc]

private lemma card_wordsAvoiding {n σ : ℕ} {S : Finset ℕ} (hS : S ⊆ sigmaAlphabet σ) :
    (wordsAvoiding n σ S).card = (σ - S.card) ^ n := by
  induction n with
  | zero =>
    have heq : wordsAvoiding 0 σ S = {[]} := by
      ext w; simp only [mem_wordsAvoiding_iff, List.length_eq_zero_iff, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ isWordOver_nil σ, fun _ _ ha ↦ by simp [h] at ha⟩⟩
    simp [heq]
  | succ n ih =>
    have heq : wordsAvoiding (n + 1) σ S =
        (sigmaAlphabet σ \ S).biUnion fun a ↦ (wordsAvoiding n σ S).image (a :: ·) := by
      ext w
      simp only [mem_wordsAvoiding_iff, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨hlen, hw, havoid⟩
        cases w with
        | nil => simp at hlen
        | cons a u =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen; rw [isWordOver_cons] at hw
          refine ⟨a, ⟨mem_sigmaAlphabet_iff.mpr hw.1, fun h ↦ havoid a h (List.mem_cons_self ..)⟩,
            u, ⟨hlen, hw.2, fun b hb hbu ↦ havoid b hb (List.mem_cons_of_mem _ hbu)⟩, rfl⟩
      · rintro ⟨a, ⟨haσ, haS⟩, u, ⟨hlen, hu, havoid⟩, rfl⟩
        refine ⟨by simp [hlen], isWordOver_cons.mpr ⟨mem_sigmaAlphabet_iff.mp haσ, hu⟩, ?_⟩
        intro b hbS hb
        rcases List.mem_cons.mp hb with rfl | hbu
        · exact haS hbS
        · exact havoid b hbS hbu
    rw [heq, Finset.card_biUnion]
    · simp [Finset.card_image_of_injective _ List.cons_injective, Finset.card_sdiff_of_subset hS,
        ih, pow_succ']
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨_, _, h⟩
      exact hab (List.cons.inj h).1.symm

private def altAvoidSum (n M t : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 t, (-1 : ℤ) ^ (i + 1) * (Nat.choose t i : ℤ) * ((M - i : ℕ) : ℤ) ^ n

private lemma Icc_one_succ_eq (t : ℕ) :
    Finset.Icc 1 (t + 1) = insert 1 ((Finset.Icc 1 t).image (· + 1)) := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨hi1, hit⟩
    rcases eq_or_lt_of_le hi1 with rfl | _
    · exact Or.inl rfl
    · exact Or.inr ⟨i - 1, ⟨by omega, by omega⟩, by omega⟩
  · rintro (rfl | ⟨j, ⟨_, _⟩, rfl⟩) <;> exact ⟨by omega, by omega⟩

private lemma altAvoidSum_succ (n M t : ℕ) :
    altAvoidSum n M (t + 1) =
      ((M - 1 : ℕ) : ℤ) ^ n + altAvoidSum n M t - altAvoidSum n (M - 1) t := by
  unfold altAvoidSum
  rw [Icc_one_succ_eq t, Finset.sum_insert (by simp),
    Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab)]
  have hterm1 : (-1 : ℤ) ^ (1 + 1) * (Nat.choose (t + 1) 1 : ℤ) * ((M - 1 : ℕ) : ℤ) ^ n =
      ((M - 1 : ℕ) : ℤ) ^ n + (t : ℤ) * ((M - 1 : ℕ) : ℤ) ^ n := by
    have hch : (Nat.choose (t + 1) 1 : ℤ) = (t : ℤ) + 1 := by simp [Nat.choose_one_right]
    rw [hch]; norm_num; ring
  have hstep : ∀ j ∈ Finset.Icc 1 t,
      (-1 : ℤ) ^ ((j + 1) + 1) * (Nat.choose (t + 1) (j + 1) : ℤ) * ((M - (j + 1) : ℕ) : ℤ) ^ n =
        (-1 : ℤ) ^ ((j + 1) + 1) * (Nat.choose t (j + 1) : ℤ) * ((M - (j + 1) : ℕ) : ℤ) ^ n -
          (-1 : ℤ) ^ (j + 1) * (Nat.choose t j : ℤ) * (((M - 1) - j : ℕ) : ℤ) ^ n := by
    intro j _
    have hch : (Nat.choose (t + 1) (j + 1) : ℤ) =
        (Nat.choose t (j + 1) : ℤ) + (Nat.choose t j : ℤ) := by
      exact_mod_cast (by rw [Nat.choose_succ_succ, Nat.add_comm] :
        Nat.choose (t + 1) (j + 1) = Nat.choose t (j + 1) + Nat.choose t j)
    have hpow : (-1 : ℤ) ^ ((j + 1) + 1) = -((-1 : ℤ) ^ (j + 1)) := by rw [pow_succ]; ring
    rw [hch, (by omega : M - (j + 1) = (M - 1) - j), hpow]; ring
  rw [hterm1, Finset.sum_congr rfl hstep, Finset.sum_sub_distrib]
  have hshift : (t : ℤ) * ((M - 1 : ℕ) : ℤ) ^ n +
      ∑ j ∈ Finset.Icc 1 t,
        (-1 : ℤ) ^ ((j + 1) + 1) * (Nat.choose t (j + 1) : ℤ) * ((M - (j + 1) : ℕ) : ℤ) ^ n =
      ∑ i ∈ Finset.Icc 1 t, (-1 : ℤ) ^ (i + 1) * (Nat.choose t i : ℤ) * ((M - i : ℕ) : ℤ) ^ n := by
    cases t with
    | zero => simp
    | succ t' =>
      have hIcc2 : Finset.Icc 1 (t' + 1) = insert (t' + 1) (Finset.Icc 1 t') := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      conv_lhs => rw [hIcc2, Finset.sum_insert (by simp), Nat.choose_eq_zero_of_lt (by omega)]
      conv_rhs =>
        rw [Icc_one_succ_eq t', Finset.sum_insert (by simp),
          Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab)]
      simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero,
        zero_mul, zero_add, Nat.succ_eq_add_one]
      norm_num
  rw [← add_sub_assoc, add_assoc, hshift]

private lemma card_biUnion_wordsAvoiding (n σ : ℕ) :
    ∀ (T B : Finset ℕ), Disjoint B T → B ∪ T ⊆ sigmaAlphabet σ →
      (((T.biUnion fun a ↦ wordsAvoiding n σ (insert a B)).card : ℤ)) =
        altAvoidSum n (σ - B.card) T.card := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro B _ _; simp [altAvoidSum]
  | @insert x T hx ih =>
    intro B hdisj hsub
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hx, altAvoidSum_succ]
    set A := wordsAvoiding n σ (insert x B)
    set U := T.biUnion fun a ↦ wordsAvoiding n σ (insert a B)
    have hcast : ((A ∪ U).card : ℤ) = (A.card : ℤ) + (U.card : ℤ) - ((A ∩ U).card : ℤ) := by
      have hz : (((A ∪ U).card + (A ∩ U).card : ℕ) : ℤ) = (((A.card + U.card : ℕ) : ℤ)) :=
        congrArg Nat.cast (Finset.card_union_add_card_inter A U)
      push_cast at hz; omega
    have hxB : x ∉ B := (Finset.disjoint_left.mp hdisj.symm) (Finset.mem_insert_self x T)
    have hxB_sub : insert x B ⊆ sigmaAlphabet σ := by
      intro y hy; apply hsub; simp only [Finset.mem_union, Finset.mem_insert] at hy ⊢; tauto
    have hsub_eq : σ - (B.card + 1) = (σ - B.card) - 1 := by omega
    have hA : (A.card : ℤ) = (((σ - B.card) - 1 : ℕ) : ℤ) ^ n := by
      simp only [A, card_wordsAvoiding hxB_sub, Finset.card_insert_of_notMem hxB, hsub_eq]
      push_cast; rfl
    have hdisj' : Disjoint B T := hdisj.mono_right (Finset.subset_insert x T)
    have hsub' : B ∪ T ⊆ sigmaAlphabet σ :=
      (Finset.union_subset_union_right (Finset.subset_insert x T)).trans hsub
    have hinter_eq : A ∩ U = T.biUnion fun a ↦ wordsAvoiding n σ (insert a (insert x B)) := by
      ext w
      simp only [A, U, Finset.mem_inter, Finset.mem_biUnion, mem_wordsAvoiding_iff,
        Finset.mem_insert]
      refine ⟨fun ⟨⟨hlen, hw, hx_av⟩, ⟨a, haT, _, _, ha_av⟩⟩ ↦ ⟨a, haT, hlen, hw, ?_⟩,
        fun ⟨a, haT, hlen, hw, h⟩ ↦ ⟨⟨hlen, hw, fun b hb ↦ h b (Or.inr hb)⟩,
          ⟨a, haT, hlen, hw, fun b hb ↦ h b (hb.elim Or.inl (fun hbB ↦ Or.inr (Or.inr hbB)))⟩⟩⟩
      rintro b (rfl | rfl | hbB)
      · exact ha_av b (Or.inl rfl)
      · exact hx_av b (Or.inl rfl)
      · exact hx_av b (Or.inr hbB)
    have hsub_xB : insert x B ∪ T ⊆ sigmaAlphabet σ := by
      intro y hy; apply hsub; simp only [Finset.mem_union, Finset.mem_insert] at hy ⊢; tauto
    rw [hcast, hinter_eq, ih (insert x B) (Finset.disjoint_insert_left.mpr ⟨hx, hdisj'⟩) hsub_xB,
      Finset.card_insert_of_notMem hxB, hsub_eq, hA, ih B hdisj' hsub']

/-- Exact integer-valued inclusion-exclusion count of length-`n` words over `{1, ..., σ}` that are
*not* `1`-subsequence universal (`\label{lem:0_universal}`). -/
theorem card_not_oneUniversal_int (n σ : ℕ) :
    (((wordsOfLength n σ \ universalWords n 1 σ).card : ℤ)) =
      ∑ i ∈ Finset.Icc 1 σ,
        (-1 : ℤ) ^ (i + 1) * (Nat.choose σ i : ℤ) * ((σ - i : ℕ) : ℤ) ^ n := by
  have heq : wordsOfLength n σ \ universalWords n 1 σ =
      (sigmaAlphabet σ).biUnion fun a ↦ wordsAvoiding n σ (insert a ∅) := by
    ext w
    simp only [Finset.mem_sdiff, mem_wordsOfLength_iff, mem_universalWords_iff,
      isSigmaUniversal_one_iff, Finset.mem_biUnion, mem_wordsAvoiding_iff, Finset.mem_insert,
      Finset.notMem_empty, or_false]
    constructor
    · rintro ⟨⟨hlen, hw⟩, hnot⟩
      have hex : ∃ a ∈ sigmaAlphabet σ, a ∉ w := by
        by_contra hall; push Not at hall; exact hnot ⟨hlen, hw, hall⟩
      rcases hex with ⟨a, ha, haw⟩
      exact ⟨a, ha, hlen, hw, fun b hb ↦ hb ▸ haw⟩
    · rintro ⟨a, ha, hlen, hw, haw⟩
      exact ⟨⟨hlen, hw⟩, fun ⟨_, _, hall⟩ ↦ haw a rfl (hall a ha)⟩
  rw [heq, card_biUnion_wordsAvoiding n σ (sigmaAlphabet σ) ∅ (Finset.disjoint_empty_left _)
    (by simp)]
  simp [altAvoidSum]

/-- Natural-number inclusion-exclusion count of length-`n` words over `{1, ..., σ}` that are not
`1`-subsequence universal (`\label{lem:0_universal}`). -/
theorem card_not_oneUniversal (n σ : ℕ) :
    (wordsOfLength n σ \ universalWords n 1 σ).card =
      (∑ i ∈ Finset.Icc 1 σ,
        (-1 : ℤ) ^ (i + 1) * (Nat.choose σ i : ℤ) * ((σ - i : ℕ) : ℤ) ^ n).toNat := by
  have hz := card_not_oneUniversal_int n σ; omega

/-- Exact integer-valued count of `1`-subsequence universal words of length `n` over
`{1, ..., σ}` (`\label{col:1_universal}`). -/
theorem card_universalWords_one_int (n σ : ℕ) :
    ((universalWords n 1 σ).card : ℤ) =
      (σ : ℤ) ^ n -
        ∑ i ∈ Finset.Icc 1 σ,
          (-1 : ℤ) ^ (i + 1) * (Nat.choose σ i : ℤ) * ((σ - i : ℕ) : ℤ) ^ n := by
  have hsub : universalWords n 1 σ ⊆ wordsOfLength n σ := by
    intro w hw; rw [mem_universalWords_iff] at hw; rw [mem_wordsOfLength_iff]; exact ⟨hw.1, hw.2.1⟩
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  rw [card_wordsOfLength] at hsum
  have hz : (((wordsOfLength n σ \ universalWords n 1 σ).card +
      (universalWords n 1 σ).card : ℕ) : ℤ) = ((σ ^ n : ℕ) : ℤ) := congrArg Nat.cast hsum
  push_cast at hz; rw [card_not_oneUniversal_int] at hz; omega

/-- Natural-number count of `1`-subsequence universal words of length `n` over `{1, ..., σ}`
(`\label{col:1_universal}`). -/
theorem card_universalWords_one (n σ : ℕ) :
    (universalWords n 1 σ).card =
      ((σ : ℤ) ^ n -
        ∑ i ∈ Finset.Icc 1 σ,
          (-1 : ℤ) ^ (i + 1) * (Nat.choose σ i : ℤ) * ((σ - i : ℕ) : ℤ) ^ n).toNat := by
  have hz := card_universalWords_one_int n σ; omega

/-! ### 2. Counting Arches of Length `n` (`\label{col:arches}`) -/

private lemma isSigmaArch_elim {σ : ℕ} (hσ : 1 ≤ σ) {w : List ℕ} (hw : IsWordOver σ w)
    (ha : IsSigmaArch σ w) :
    IsSigmaUniversal 1 σ w ∧ ∀ u : List ℕ, List.StrictPrefix u w → ¬ IsSigmaUniversal 1 σ u := by
  have hfac : sigmaArchFactorisation σ hσ w hw = ([w], []) := by
    refine sigmaArchFactorisation_unique hσ hw (by simp) (by simp [ha]) (isWordOver_nil σ) ?_
    intro h1
    have h1in := (isSigmaUniversal_one_iff.mp h1).2 1 (mem_sigmaAlphabet_iff.mpr ⟨le_refl 1, hσ⟩)
    simp at h1in
  refine ⟨by rw [isSigmaUniversal_iff_archCount_ge hσ hw, hfac]; simp, ?_⟩
  rintro u ⟨⟨t, ht⟩, hne⟩ hu1
  have ht_over : IsWordOver σ t := (isWordOver_append.mp (ht ▸ hw)).2
  have h1_u : 1 ≤ (sigmaArchFactorisation σ hσ u hu1.1).1.length :=
    (isSigmaUniversal_iff_archCount_ge hσ hu1.1).mp hu1
  obtain ⟨hcat_u, harch_u, _⟩ := sigmaArchFactorisation_spec hσ hu1.1
  cases har : (sigmaArchFactorisation σ hσ u hu1.1).1 with
  | nil => simp [har] at h1_u
  | cons a₀ rest =>
    have ha₀ : IsSigmaArch σ a₀ := harch_u a₀ (by simp [har])
    rw [har, List.flatten_cons, List.append_assoc] at hcat_u
    set tail := rest.flatten ++ (sigmaArchFactorisation σ hσ u hu1.1).2 ++ t
    have htail_over : IsWordOver σ tail :=
      isWordOver_append.mpr ⟨(isWordOver_append.mp (hcat_u ▸ hu1.1)).2, ht_over⟩
    have hcat_w : a₀ ++ tail = w := by
      simp only [tail, ← List.append_assoc, hcat_u]; exact ht
    have hfac_w : sigmaArchFactorisation σ hσ w hw =
        (a₀ :: (sigmaArchFactorisation σ hσ tail htail_over).1,
          (sigmaArchFactorisation σ hσ tail htail_over).2) := by
      obtain ⟨hcat_t, harch_t, hnot_t⟩ := sigmaArchFactorisation_spec hσ htail_over
      refine sigmaArchFactorisation_unique hσ hw (by simp [hcat_t, hcat_w])
        (fun b hb ↦ (List.mem_cons.mp hb).elim (· ▸ ha₀) (harch_t b))
        (isWordOver_append.mp (hcat_t ▸ htail_over)).2 hnot_t
    rw [hfac] at hfac_w
    have hcat_t := (sigmaArchFactorisation_spec hσ htail_over).1
    rw [(List.cons.inj (Prod.mk.inj hfac_w).1).2.symm, (Prod.mk.inj hfac_w).2.symm] at hcat_t
    have htail_nil : tail = [] := by simpa using hcat_t.symm
    have ht_nil : t = [] := (List.append_eq_nil_iff.mp htail_nil).2
    exact hne (by simpa [ht_nil] using ht)

private lemma isSigmaArch_of_snoc_mem {σ : ℕ} (hσ : 1 ≤ σ) {p : List ℕ} {a : ℕ}
    (hp : IsWordOver σ p) (ha : a ∈ sigmaAlphabet σ) (hanot : a ∉ p)
    (hall : ∀ b ∈ sigmaAlphabet σ, b ∈ p ++ [a]) :
    IsSigmaArch σ (p ++ [a]) := by
  have hpa : IsWordOver σ (p ++ [a]) := isWordOver_append.mpr ⟨hp, by simpa using ha⟩
  have h1 : 1 ≤ (sigmaArchFactorisation σ hσ (p ++ [a]) hpa).1.length :=
    (isSigmaUniversal_iff_archCount_ge hσ hpa).mp (isSigmaUniversal_one_iff.mpr ⟨hpa, hall⟩)
  obtain ⟨hcat, harch, _⟩ := sigmaArchFactorisation_spec hσ hpa
  cases har : (sigmaArchFactorisation σ hσ (p ++ [a]) hpa).1 with
  | nil => simp [har] at h1
  | cons b rest =>
    have hb : IsSigmaArch σ b := harch b (by simp [har])
    rw [har, List.flatten_cons, List.append_assoc] at hcat
    have hb_over : IsWordOver σ b := (isWordOver_append.mp (hcat ▸ hpa)).1
    have hab : a ∈ b := (isSigmaUniversal_one_iff.mp (isSigmaArch_elim hσ hb_over hb).1).2 a ha
    set suf := rest.flatten ++ (sigmaArchFactorisation σ hσ (p ++ [a]) hpa).2
    have hsuf_nil : suf = [] := by
      cases hs : suf with
      | nil => rfl
      | cons c cs =>
        have hcat' : b ++ (c :: cs) = p ++ [a] := hs ▸ hcat
        have hlen_eq : (b ++ (c :: cs)).length = (p ++ [a]).length := congrArg List.length hcat'
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen_eq
        have hb_pref : b <+: p := by
          have htake := congrArg (List.take b.length) hcat'
          rw [List.take_left, List.take_append_of_le_length (by omega)] at htake
          have hdrop := List.take_append_drop b.length p
          rw [← htake] at hdrop; exact ⟨p.drop b.length, hdrop⟩
        exact absurd (hb_pref.mem hab) hanot
    have hb_eq : b = p ++ [a] := by simpa [suf, hsuf_nil] using hcat
    rwa [← hb_eq]

private def insSymbol (a x : ℕ) : ℕ := if x < a then x else x + 1
private def delSymbol (a y : ℕ) : ℕ := if y < a then y else y - 1

private lemma insSymbol_injective (a : ℕ) : Function.Injective (insSymbol a) := by
  intro x y h; simp only [insSymbol] at h; split_ifs at h <;> omega

private lemma insSymbol_ne (a x : ℕ) : insSymbol a x ≠ a := by
  simp only [insSymbol]; split_ifs <;> omega

private lemma insSymbol_mem_sigmaAlphabet {σ a x : ℕ} (ha : a ∈ sigmaAlphabet σ)
    (hx : x ∈ sigmaAlphabet (σ - 1)) : insSymbol a x ∈ sigmaAlphabet σ := by
  simp only [mem_sigmaAlphabet_iff, insSymbol] at ha hx ⊢; split_ifs <;> omega

private lemma delSymbol_mem_sigmaAlphabet {σ a y : ℕ} (ha : a ∈ sigmaAlphabet σ)
    (hy : y ∈ sigmaAlphabet σ) (hya : y ≠ a) : delSymbol a y ∈ sigmaAlphabet (σ - 1) := by
  simp only [mem_sigmaAlphabet_iff, delSymbol] at ha hy ⊢; split_ifs <;> omega

private lemma insSymbol_delSymbol {a y : ℕ} (hya : y ≠ a) : insSymbol a (delSymbol a y) = y := by
  simp only [insSymbol, delSymbol]; split_ifs <;> omega

private lemma card_archesOfLength_filter_eq_sigma_mul {n σ : ℕ} (hn : 1 ≤ n) (hσ : 1 ≤ σ) :
    ((archesOfLength n σ).filter (IsWordOver σ)).card =
      σ * (universalWords (n - 1) 1 (σ - 1)).card := by
  conv_rhs => lhs; rw [← card_sigmaAlphabet σ]
  rw [← Finset.card_product]; symm
  refine Finset.card_bij (fun p _ ↦ p.2.map (insSymbol p.1) ++ [p.1]) ?_ ?_ ?_
  · rintro ⟨a, q⟩ hp
    simp only [Finset.mem_product, mem_universalWords_iff, isSigmaUniversal_one_iff] at hp
    rcases hp with ⟨ha, hlen, hq, hall⟩
    have hq_over : IsWordOver σ (q.map (insSymbol a)) := by
      intro y hy; rcases List.mem_map.mp hy with ⟨x, hxq, rfl⟩
      exact insSymbol_mem_sigmaAlphabet ha (hq x hxq)
    rw [Finset.mem_filter, mem_archesOfLength_iff]
    refine ⟨⟨by simp [hlen]; omega, isSigmaArch_of_snoc_mem hσ hq_over ha ?_ ?_⟩,
      isWordOver_append.mpr ⟨hq_over, by simpa using ha⟩⟩
    · intro hmem; rcases List.mem_map.mp hmem with ⟨x, _, hx⟩; exact insSymbol_ne a x hx
    · intro b hb; rw [List.mem_append, List.mem_singleton]
      by_cases hba : b = a
      · exact Or.inr hba
      · exact Or.inl (List.mem_map.mpr ⟨delSymbol a b,
          hall (delSymbol a b) (delSymbol_mem_sigmaAlphabet ha hb hba), insSymbol_delSymbol hba⟩)
  · rintro ⟨a₁, q₁⟩ _ ⟨a₂, q₂⟩ _ heq
    have hlen_eq : (q₁.map (insSymbol a₁)).length = (q₂.map (insSymbol a₂)).length := by
      have h := congrArg List.length heq; simp only [List.length_append, List.length_singleton] at h
      omega
    rcases List.append_inj heq hlen_eq with ⟨hmap, hlast⟩
    have ha : a₁ = a₂ := (List.cons.inj hlast).1; subst ha
    exact Prod.ext rfl (List.map_injective_iff.mpr (insSymbol_injective a₁) hmap)
  · intro w hw
    rw [Finset.mem_filter, mem_archesOfLength_iff] at hw
    rcases hw with ⟨⟨hlen, harch⟩, hw_over⟩
    obtain ⟨hu1, hmin⟩ := isSigmaArch_elim hσ hw_over harch
    have hwne : w ≠ [] := by intro hnil; simp [hnil] at hlen; omega
    have hw_snoc : w.dropLast ++ [w.getLast hwne] = w := List.dropLast_append_getLast hwne
    set a := w.getLast hwne
    set p := w.dropLast
    have ha : a ∈ sigmaAlphabet σ := hw_over a (by rw [← hw_snoc]; simp)
    have hp_over : IsWordOver σ p := (isWordOver_append.mp (hw_snoc ▸ hw_over)).1
    have hp_ne : p ≠ w := by
      intro hpw; have h := congrArg List.length hw_snoc
      rw [hpw, List.length_append, List.length_singleton] at h; omega
    have hanot : a ∉ p := by
      intro hap; apply hmin p ⟨⟨[a], hw_snoc⟩, hp_ne⟩
      rw [isSigmaUniversal_one_iff]
      refine ⟨hp_over, fun b hb ↦ ?_⟩
      rcases List.mem_append.mp (hw_snoc ▸ (isSigmaUniversal_one_iff.mp hu1).2 b hb) with hbp | hba
      · exact hbp
      · exact (List.mem_singleton.mp hba) ▸ hap
    refine ⟨(a, p.map (delSymbol a)), ?_, ?_⟩
    · simp only [Finset.mem_product, mem_universalWords_iff, isSigmaUniversal_one_iff]
      refine ⟨ha, ?_, ?_, ?_⟩
      · have h := congrArg List.length hw_snoc
        simp only [List.length_append, List.length_singleton] at h; simp; omega
      · intro x hx; rcases List.mem_map.mp hx with ⟨y, hyp, rfl⟩
        exact delSymbol_mem_sigmaAlphabet ha (hp_over y hyp) (fun hya ↦ hanot (hya ▸ hyp))
      · intro x hx; rw [List.mem_map]
        have hins_in : insSymbol a x ∈ p ++ [a] := by
          rw [hw_snoc]; exact (isSigmaUniversal_one_iff.mp hu1).2 (insSymbol a x)
            (insSymbol_mem_sigmaAlphabet ha hx)
        rcases List.mem_append.mp hins_in with hinsp | hinsa
        · exact ⟨insSymbol a x, hinsp, by simp only [delSymbol, insSymbol]; split_ifs <;> omega⟩
        · rw [List.mem_singleton] at hinsa; exact absurd hinsa (insSymbol_ne a x)
    · have hmap_back : (p.map (delSymbol a)).map (insSymbol a) = p := by
        rw [List.map_map]; conv_rhs => rw [← List.map_id p]
        exact List.map_congr_left fun y hyp ↦ insSymbol_delSymbol (fun hya ↦ hanot (hya ▸ hyp))
      simp [hmap_back, hw_snoc]

/-- Exact integer-valued count of length-`n` arches over `{1, ..., σ}` (`\label{col:arches}`). -/
theorem card_archesOfLength (n σ : ℕ) (hn : 1 ≤ n) (hσ : 1 ≤ σ) :
    ((archesOfLength n σ).card : ℤ) =
      (σ : ℤ) * ((σ - 1 : ℕ) : ℤ) ^ (n - 1) -
        ∑ i ∈ Finset.Icc 2 σ,
          (-1 : ℤ) ^ i * (i : ℤ) * (Nat.choose σ i : ℤ) * ((σ - i : ℕ) : ℤ) ^ (n - 1) := by
  have hfilt : (archesOfLength n σ).filter (IsWordOver σ) = archesOfLength n σ := by
    ext w; simp only [Finset.mem_filter, mem_archesOfLength_iff, and_iff_left_iff_imp]
    exact fun h ↦ h.2.isWordOver
  have hz : ((archesOfLength n σ).card : ℤ) =
      (σ : ℤ) * ((universalWords (n - 1) 1 (σ - 1)).card : ℤ) := by
    rw [← hfilt]; exact_mod_cast card_archesOfLength_filter_eq_sigma_mul hn hσ
  rw [hz, card_universalWords_one_int (n - 1) (σ - 1), mul_sub, Finset.mul_sum]
  congr 1
  have hIcc : Finset.Icc 2 σ = (Finset.Icc 1 (σ - 1)).image (· + 1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_image]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨i - 1, ⟨by omega, by omega⟩, by omega⟩,
      fun ⟨j, ⟨_, _⟩, hj⟩ ↦ hj ▸ ⟨by omega, by omega⟩⟩
  rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj
  have hchoose : (σ : ℤ) * (Nat.choose (σ - 1) j : ℤ) =
      ((j + 1 : ℕ) : ℤ) * (Nat.choose σ (j + 1) : ℤ) := by
    have hnat : σ * Nat.choose (σ - 1) j = (j + 1) * Nat.choose σ (j + 1) := by
      have h := Nat.add_one_mul_choose_eq (σ - 1) j
      rwa [(by omega : σ - 1 + 1 = σ), Nat.mul_comm _ (j + 1)] at h
    exact_mod_cast hnat
  rw [(by omega : σ - 1 - j = σ - (j + 1))]
  calc
    (σ : ℤ) * ((-1 : ℤ) ^ (j + 1) * (Nat.choose (σ - 1) j : ℤ) *
        ((σ - (j + 1) : ℕ) : ℤ) ^ (n - 1)) =
      (-1 : ℤ) ^ (j + 1) * ((σ : ℤ) * (Nat.choose (σ - 1) j : ℤ)) *
        ((σ - (j + 1) : ℕ) : ℤ) ^ (n - 1) := by ring
    _ = (-1 : ℤ) ^ (j + 1) * ((j + 1 : ℕ) : ℤ) * (Nat.choose σ (j + 1) : ℤ) *
        ((σ - (j + 1) : ℕ) : ℤ) ^ (n - 1) := by rw [hchoose]; ring

/-! ### 3. Repaired Suffix-Counting DP and `thm:counting` (`\label{sec:counting}`) -/

/-- The set $\mathcal{S}(v)$ of suffixes $u \in \Sigma^{n - |v|}$ such that $v u$ is
`k`-subsequence universal (Section 3.2, line 279). -/
noncomputable def suffixSet (n k σ : ℕ) (v : List ℕ) : Finset (List ℕ) := by
  classical
  exact (wordsOfLength (n - v.length) σ).filter fun u ↦ IsSigmaUniversal k σ (v ++ u)

private def reqLen (σ k ℓ q vlen : ℕ) : ℕ :=
  vlen + (σ - q) + σ * (k - ℓ - 1)

private lemma reqLen_snoc_same (σ k ℓ q vlen : ℕ) :
    reqLen σ k ℓ q (vlen + 1) = reqLen σ k ℓ q vlen + 1 := by
  simp [reqLen]; omega

private lemma reqLen_snoc_inc {σ q : ℕ} (hq : q + 1 ≤ σ) (k ℓ vlen : ℕ) :
    reqLen σ k ℓ (q + 1) (vlen + 1) = reqLen σ k ℓ q vlen := by
  simp [reqLen]; omega

private lemma reqLen_snoc_arch {σ q k ℓ : ℕ} (hq : q + 1 = σ) (hk : ℓ + 1 < k) (vlen : ℕ) :
    reqLen σ k (ℓ + 1) 0 (vlen + 1) = reqLen σ k ℓ q vlen := by
  simp only [reqLen]
  have hk_sub : k - ℓ - 1 = (k - (ℓ + 1) - 1) + 1 := by omega
  have hmul : σ + σ * (k - (ℓ + 1) - 1) = σ * (k - ℓ - 1) := by
    rw [hk_sub, Nat.mul_add, Nat.mul_one]; omega
  omega

/-- Closed-form DP evaluation of $|\mathcal{S}(v)|$ from the greedy arch factorisation of `v`
(`\label{lem:suffixToCountSuffix}`). -/
def countSuffixesFromPrefix (n k σ : ℕ) (hσ : 1 ≤ σ) (v : List ℕ) (hv : IsWordOver σ v) : ℕ :=
  if n < v.length then 0
  else
    let (arches, v') := sigmaArchFactorisation σ hσ v hv
    let ℓ := arches.length
    let q := v'.toFinset.card
    if k ≤ ℓ then countSuffixesDP σ q (n - v.length) 0
    else if n < reqLen σ k ℓ q v.length then 0
    else countSuffixesDP σ q (n - reqLen σ k ℓ q v.length) (k - ℓ)

private lemma countSuffixesFromPrefix_of_k_le {n k σ : ℕ} (hσ : 1 ≤ σ) {v : List ℕ}
    (hv : IsWordOver σ v) (hlen : v.length ≤ n)
    (hk : k ≤ (sigmaArchFactorisation σ hσ v hv).1.length) :
    countSuffixesFromPrefix n k σ hσ v hv = σ ^ (n - v.length) := by
  simp [countSuffixesFromPrefix, Nat.not_lt_of_ge hlen, hk]

private lemma countSuffixesFromPrefix_of_lt_k {n k σ : ℕ} (hσ : 1 ≤ σ) {v : List ℕ}
    (hv : IsWordOver σ v) (hlen : v.length ≤ n)
    (hk : ¬ k ≤ (sigmaArchFactorisation σ hσ v hv).1.length) :
    let ℓ := (sigmaArchFactorisation σ hσ v hv).1.length
    let q := (sigmaArchFactorisation σ hσ v hv).2.toFinset.card
    countSuffixesFromPrefix n k σ hσ v hv =
      if n < reqLen σ k ℓ q v.length then 0
      else countSuffixesDP σ q (n - reqLen σ k ℓ q v.length) (k - ℓ) := by
  simp [countSuffixesFromPrefix, Nat.not_lt_of_ge hlen, hk]

private lemma rem_toFinset_subset_and_lt {σ : ℕ} (hσ : 1 ≤ σ) {v : List ℕ} (hv : IsWordOver σ v) :
    (sigmaArchFactorisation σ hσ v hv).2.toFinset ⊆ sigmaAlphabet σ ∧
      (sigmaArchFactorisation σ hσ v hv).2.toFinset.card < σ := by
  obtain ⟨hcat, _, hnot⟩ := sigmaArchFactorisation_spec hσ hv
  set v' := (sigmaArchFactorisation σ hσ v hv).2
  have hv'_over : IsWordOver σ v' := (isWordOver_append.mp (hcat ▸ hv)).2
  have hsub : v'.toFinset ⊆ sigmaAlphabet σ := fun a ha ↦ hv'_over a (List.mem_toFinset.mp ha)
  refine ⟨hsub, ?_⟩
  have hle : v'.toFinset.card ≤ σ := by simpa [card_sigmaAlphabet] using Finset.card_le_card hsub
  rcases eq_or_lt_of_le hle with heq | hlt
  · exfalso
    have heq_set : v'.toFinset = sigmaAlphabet σ :=
      Finset.eq_of_subset_of_card_le hsub (by simp [heq])
    apply hnot; rw [isSigmaUniversal_one_iff]
    refine ⟨hv'_over, fun a ha ↦ ?_⟩
    rw [← heq_set, List.mem_toFinset] at ha; exact ha
  · exact hlt

private lemma toFinset_singleton_eq (x : ℕ) : [x].toFinset = {x} := by ext y; simp

private lemma sigmaArchFactorisation_snoc_mem {σ : ℕ} (hσ : 1 ≤ σ) {v : List ℕ}
    (hv : IsWordOver σ v) {x : ℕ} (hx : x ∈ sigmaAlphabet σ)
    (hmem : x ∈ (sigmaArchFactorisation σ hσ v hv).2.toFinset) :
    sigmaArchFactorisation σ hσ (v ++ [x]) (isWordOver_append.mpr ⟨hv, by simpa using hx⟩) =
      ((sigmaArchFactorisation σ hσ v hv).1, (sigmaArchFactorisation σ hσ v hv).2 ++ [x]) := by
  obtain ⟨hcat, harch, hnot⟩ := sigmaArchFactorisation_spec hσ hv
  set v' := (sigmaArchFactorisation σ hσ v hv).2
  have hv'_over : IsWordOver σ v' := (isWordOver_append.mp (hcat ▸ hv)).2
  refine sigmaArchFactorisation_unique hσ _ (by rw [← List.append_assoc, hcat]) harch
    (isWordOver_append.mpr ⟨hv'_over, by simpa using hx⟩) fun h1 ↦ ?_
  apply hnot; rw [isSigmaUniversal_one_iff] at h1 ⊢
  refine ⟨hv'_over, fun b hb ↦ ?_⟩
  rcases List.mem_append.mp (h1.2 b hb) with hbv' | hbx
  · exact hbv'
  · exact (List.mem_singleton.mp hbx) ▸ List.mem_toFinset.mp hmem

private lemma sigmaArchFactorisation_snoc_notMem_lt {σ : ℕ} (hσ : 1 ≤ σ) {v : List ℕ}
    (hv : IsWordOver σ v) {x : ℕ} (hx : x ∈ sigmaAlphabet σ)
    (hmem : x ∉ (sigmaArchFactorisation σ hσ v hv).2.toFinset)
    (hlt : (sigmaArchFactorisation σ hσ v hv).2.toFinset.card + 1 < σ) :
    sigmaArchFactorisation σ hσ (v ++ [x]) (isWordOver_append.mpr ⟨hv, by simpa using hx⟩) =
      ((sigmaArchFactorisation σ hσ v hv).1, (sigmaArchFactorisation σ hσ v hv).2 ++ [x]) := by
  obtain ⟨hcat, harch, _⟩ := sigmaArchFactorisation_spec hσ hv
  set v' := (sigmaArchFactorisation σ hσ v hv).2
  have hv'_over : IsWordOver σ v' := (isWordOver_append.mp (hcat ▸ hv)).2
  refine sigmaArchFactorisation_unique hσ _ (by rw [← List.append_assoc, hcat]) harch
    (isWordOver_append.mpr ⟨hv'_over, by simpa using hx⟩) fun h1 ↦ ?_
  have hsub_all : sigmaAlphabet σ ⊆ (v' ++ [x]).toFinset := fun b hb ↦
    List.mem_toFinset.mpr ((isSigmaUniversal_one_iff.mp h1).2 b hb)
  have hcard_le := Finset.card_le_card hsub_all
  rw [card_sigmaAlphabet, List.toFinset_append, toFinset_singleton_eq, Finset.union_singleton,
    Finset.card_insert_of_notMem hmem] at hcard_le
  omega

private lemma sigmaArchFactorisation_snoc_notMem_eq {σ : ℕ} (hσ : 1 ≤ σ) {v : List ℕ}
    (hv : IsWordOver σ v) {x : ℕ} (hx : x ∈ sigmaAlphabet σ)
    (hmem : x ∉ (sigmaArchFactorisation σ hσ v hv).2.toFinset)
    (heq : (sigmaArchFactorisation σ hσ v hv).2.toFinset.card + 1 = σ) :
    sigmaArchFactorisation σ hσ (v ++ [x]) (isWordOver_append.mpr ⟨hv, by simpa using hx⟩) =
      ((sigmaArchFactorisation σ hσ v hv).1 ++ [(sigmaArchFactorisation σ hσ v hv).2 ++ [x]],
        []) := by
  obtain ⟨hcat, harch, _⟩ := sigmaArchFactorisation_spec hσ hv
  set v' := (sigmaArchFactorisation σ hσ v hv).2
  have hv'_over : IsWordOver σ v' := (isWordOver_append.mp (hcat ▸ hv)).2
  have hv'x_over : IsWordOver σ (v' ++ [x]) := isWordOver_append.mpr ⟨hv'_over, by simpa using hx⟩
  have harch_v'x : IsSigmaArch σ (v' ++ [x]) := by
    refine isSigmaArch_of_snoc_mem hσ hv'_over hx (fun h ↦ hmem (List.mem_toFinset.mpr h)) ?_
    have hsub' : (v' ++ [x]).toFinset ⊆ sigmaAlphabet σ := fun b hb ↦
      hv'x_over b (List.mem_toFinset.mp hb)
    have hcard' : (v' ++ [x]).toFinset.card = (sigmaAlphabet σ).card := by
      rw [List.toFinset_append, toFinset_singleton_eq, Finset.union_singleton,
        Finset.card_insert_of_notMem hmem, card_sigmaAlphabet, heq]
    have heq' := Finset.eq_of_subset_of_card_le hsub' (by omega)
    intro b hb; rw [← heq', List.mem_toFinset] at hb; exact hb
  refine sigmaArchFactorisation_unique hσ _
    (by
      rw [List.flatten_append, List.flatten_singleton, List.append_nil, ← List.append_assoc, hcat])
    (fun a ha ↦ by
      rcases List.mem_append.mp ha with ha1 | ha2
      · exact harch a ha1
      · exact (List.mem_singleton.mp ha2) ▸ harch_v'x)
    (isWordOver_nil σ) fun h1 ↦ ?_
  have h1in := (isSigmaUniversal_one_iff.mp h1).2 1 (mem_sigmaAlphabet_iff.mpr ⟨le_refl 1, hσ⟩)
  simp at h1in

private lemma countSuffixesFromPrefix_snoc_of_k_le {n k σ : ℕ} (hσ : 1 ≤ σ) {v : List ℕ}
    (hv : IsWordOver σ v) (hlen : v.length + 1 ≤ n)
    (hk : k ≤ (sigmaArchFactorisation σ hσ v hv).1.length) {x : ℕ} (hx : x ∈ sigmaAlphabet σ) :
    countSuffixesFromPrefix n k σ hσ (v ++ [x])
      (isWordOver_append.mpr ⟨hv, by simpa using hx⟩) = σ ^ (n - (v.length + 1)) := by
  obtain ⟨_, hq_lt⟩ := rem_toFinset_subset_and_lt hσ hv
  have hvx : IsWordOver σ (v ++ [x]) := isWordOver_append.mpr ⟨hv, by simpa using hx⟩
  have hk_x : k ≤ (sigmaArchFactorisation σ hσ (v ++ [x]) hvx).1.length := by
    by_cases hmem : x ∈ (sigmaArchFactorisation σ hσ v hv).2.toFinset
    · rw [sigmaArchFactorisation_snoc_mem hσ hv hx hmem]; exact hk
    · by_cases hlt : (sigmaArchFactorisation σ hσ v hv).2.toFinset.card + 1 < σ
      · rw [sigmaArchFactorisation_snoc_notMem_lt hσ hv hx hmem hlt]; exact hk
      · rw [sigmaArchFactorisation_snoc_notMem_eq hσ hv hx hmem (by omega)]
        simp [Nat.le_add_right_of_le hk]
  rw [countSuffixesFromPrefix_of_k_le hσ hvx (by simp [hlen]) hk_x]; simp

private lemma countSuffixesFromPrefix_snoc_mem {n k σ : ℕ} (hσ : 1 ≤ σ) {v : List ℕ}
    (hv : IsWordOver σ v) (hlen : v.length + 1 ≤ n)
    (hk : ¬ k ≤ (sigmaArchFactorisation σ hσ v hv).1.length)
    {x : ℕ} (hx : x ∈ sigmaAlphabet σ)
    (hmem : x ∈ (sigmaArchFactorisation σ hσ v hv).2.toFinset) :
    let ℓ := (sigmaArchFactorisation σ hσ v hv).1.length
    let q := (sigmaArchFactorisation σ hσ v hv).2.toFinset.card
    let req := reqLen σ k ℓ q v.length
    countSuffixesFromPrefix n k σ hσ (v ++ [x])
      (isWordOver_append.mpr ⟨hv, by simpa using hx⟩) =
      if n < req + 1 then 0 else countSuffixesDP σ q (n - (req + 1)) (k - ℓ) := by
  dsimp only
  have hvx : IsWordOver σ (v ++ [x]) := isWordOver_append.mpr ⟨hv, by simpa using hx⟩
  have hfac := sigmaArchFactorisation_snoc_mem hσ hv hx hmem
  have hk_x : ¬ k ≤ (sigmaArchFactorisation σ hσ (v ++ [x]) hvx).1.length := by simp [hfac, hk]
  rw [countSuffixesFromPrefix_of_lt_k hσ hvx (by simp [hlen]) hk_x]
  have hfin : ((sigmaArchFactorisation σ hσ v hv).2 ++ [x]).toFinset =
      (sigmaArchFactorisation σ hσ v hv).2.toFinset := by
    ext y; simp only [List.mem_toFinset, List.mem_append, List.mem_singleton]
    exact ⟨fun h ↦ h.elim id (fun hy ↦ hy ▸ List.mem_toFinset.mp hmem), Or.inl⟩
  simp only [hfac, List.length_append, List.length_singleton, hfin, reqLen_snoc_same]

private lemma countSuffixesFromPrefix_snoc_notMem {n k σ : ℕ} (hσ : 1 ≤ σ) {v : List ℕ}
    (hv : IsWordOver σ v) (hlen : v.length + 1 ≤ n)
    (hk : ¬ k ≤ (sigmaArchFactorisation σ hσ v hv).1.length)
    {x : ℕ} (hx : x ∈ sigmaAlphabet σ)
    (hmem : x ∉ (sigmaArchFactorisation σ hσ v hv).2.toFinset) :
    let ℓ := (sigmaArchFactorisation σ hσ v hv).1.length
    let q := (sigmaArchFactorisation σ hσ v hv).2.toFinset.card
    let req := reqLen σ k ℓ q v.length
    countSuffixesFromPrefix n k σ hσ (v ++ [x])
      (isWordOver_append.mpr ⟨hv, by simpa using hx⟩) =
      if n < req then 0 else countSuffixesDP σ (q + 1) (n - req) (k - ℓ) := by
  dsimp only
  obtain ⟨_, hq_lt⟩ := rem_toFinset_subset_and_lt hσ hv
  set ℓ := (sigmaArchFactorisation σ hσ v hv).1.length
  set q := (sigmaArchFactorisation σ hσ v hv).2.toFinset.card
  set req := reqLen σ k ℓ q v.length
  have hvx : IsWordOver σ (v ++ [x]) := isWordOver_append.mpr ⟨hv, by simpa using hx⟩
  by_cases hlt : q + 1 < σ
  · have hfac := sigmaArchFactorisation_snoc_notMem_lt hσ hv hx hmem hlt
    have hk_x : ¬ k ≤ (sigmaArchFactorisation σ hσ (v ++ [x]) hvx).1.length := by
      rw [hfac]; exact hk
    rw [countSuffixesFromPrefix_of_lt_k hσ hvx (by simp [hlen]) hk_x]
    have hfin : ((sigmaArchFactorisation σ hσ v hv).2 ++ [x]).toFinset.card = q + 1 := by
      rw [List.toFinset_append, toFinset_singleton_eq, Finset.union_singleton,
        Finset.card_insert_of_notMem hmem]
    simp only [hfac, List.length_append, List.length_singleton, hfin]
    rw [reqLen_snoc_inc (by omega)]
  · have hq1_eq : q + 1 = σ := by omega
    have hfac := sigmaArchFactorisation_snoc_notMem_eq hσ hv hx hmem hq1_eq
    have hc_eq : k - ℓ = (k - ℓ - 1) + 1 := by omega
    by_cases hk1 : k ≤ ℓ + 1
    · have hk_x : k ≤ (sigmaArchFactorisation σ hσ (v ++ [x]) hvx).1.length := by
        rw [hfac]; simpa using hk1
      rw [countSuffixesFromPrefix_of_k_le hσ hvx (by simp [hlen]) hk_x]
      have hc1 : k - ℓ = 1 := by omega
      have hreq_eq : req = v.length + 1 := by simp [req, reqLen, hc1]; omega
      rw [hreq_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), hq1_eq, hc1]
      simp only [List.length_append, List.length_singleton]
      cases hm : n - (v.length + 1) with
      | zero => simp
      | succ m => rw [countSuffixesDP_sigma]; simp
    · have hk_x : ¬ k ≤ (sigmaArchFactorisation σ hσ (v ++ [x]) hvx).1.length := by
        rw [hfac]; simpa using hk1
      rw [countSuffixesFromPrefix_of_lt_k hσ hvx (by simp [hlen]) hk_x]
      simp only [hfac, List.length_append, List.length_singleton, List.toFinset_nil,
        Finset.card_empty]
      change (if n < reqLen σ k (ℓ + 1) 0 (v.length + 1) then 0
        else countSuffixesDP σ 0 (n - reqLen σ k (ℓ + 1) 0 (v.length + 1)) (k - (ℓ + 1))) =
        if n < req then 0 else countSuffixesDP σ (q + 1) (n - req) (k - ℓ)
      rw [hq1_eq, reqLen_snoc_arch hq1_eq (by omega), (by omega : k - (ℓ + 1) = k - ℓ - 1)]
      change (if n < req then 0 else countSuffixesDP σ 0 (n - req) (k - ℓ - 1)) =
        if n < req then 0 else countSuffixesDP σ σ (n - req) (k - ℓ)
      by_cases hn_req : n < req
      · simp [hn_req]
      · simp only [hn_req, ↓reduceIte]
        cases hm : n - req with
        | zero =>
          have hc2_eq : k - ℓ - 1 = (k - ℓ - 2) + 1 := by omega
          conv_lhs => rw [hc2_eq, countSuffixesDP_zero_middle]
          conv_rhs => rw [hc_eq, countSuffixesDP_zero_middle]
          simp only [Nat.sub_self, Nat.sub_zero, Nat.factorial_zero, Nat.one_mul]
          conv_rhs => rw [hc2_eq, pow_succ']
        | succ m => conv_rhs => rw [hc_eq]; rw [countSuffixesDP_sigma]

/-- Exact formula for $|\mathcal{S}(v)|$ (`\label{lem:suffixToCountSuffix}`). -/
theorem card_suffixSet_eq_countSuffixesFromPrefix (n k σ : ℕ) (hσ : 1 ≤ σ) :
    ∀ (remLen : ℕ) (v : List ℕ) (hv : IsWordOver σ v),
      v.length + remLen = n →
      (suffixSet n k σ v).card = countSuffixesFromPrefix n k σ hσ v hv := by
  intro remLen
  induction remLen with
  | zero =>
    intro v hv hlen
    have hsub : n - v.length = 0 := by omega
    classical
    have hsuf : suffixSet n k σ v = if IsSigmaUniversal k σ v then {[]} else ∅ := by
      ext u
      simp only [suffixSet, hsub, Finset.mem_filter, mem_wordsOfLength_iff, List.length_eq_zero_iff]
      split_ifs with hu
      · simp only [Finset.mem_singleton]
        exact ⟨fun ⟨⟨rfl, _⟩, _⟩ ↦ rfl, fun h ↦ ⟨⟨h, by simp [h]⟩, by simpa [h] using hu⟩⟩
      · simp only [Finset.notMem_empty, iff_false]
        rintro ⟨⟨rfl, _⟩, hvu⟩; exact hu (by simpa using hvu)
    have hcard_if : (if IsSigmaUniversal k σ v then ({[]} : Finset (List ℕ)) else ∅).card =
        if IsSigmaUniversal k σ v then 1 else 0 := by split_ifs <;> simp
    rw [hsuf, hcard_if, isSigmaUniversal_iff_archCount_ge hσ hv]
    obtain ⟨_, hq_lt⟩ := rem_toFinset_subset_and_lt hσ hv
    by_cases hk : k ≤ (sigmaArchFactorisation σ hσ v hv).1.length
    · rw [countSuffixesFromPrefix_of_k_le hσ hv (by omega) hk]; simp [hk, hsub]
    · rw [countSuffixesFromPrefix_of_lt_k hσ hv (by omega) hk]
      have hlt_req : n < reqLen σ k (sigmaArchFactorisation σ hσ v hv).1.length
          (sigmaArchFactorisation σ hσ v hv).2.toFinset.card v.length := by
        simp only [reqLen]; omega
      simp [hk, hlt_req]
  | succ remLen ih =>
    intro v hv hlen
    have hrem : n - v.length = remLen + 1 := by omega
    have hpart : suffixSet n k σ v =
        (sigmaAlphabet σ).biUnion fun x ↦ (suffixSet n k σ (v ++ [x])).image (x :: ·) := by
      classical
      ext u
      simp only [suffixSet, Finset.mem_filter, mem_wordsOfLength_iff, Finset.mem_biUnion,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨hu_len, hu_over⟩, huniv⟩
        cases u with
        | nil => simp at hu_len; omega
        | cons x u' =>
          rw [isWordOver_cons] at hu_over
          have hu'_len : u'.length = n - (v ++ [x]).length := by
            simp only [List.length_cons, List.length_append, List.length_nil] at hu_len ⊢; omega
          refine ⟨x, mem_sigmaAlphabet_iff.mpr hu_over.1, u', ⟨⟨hu'_len, hu_over.2⟩, ?_⟩, rfl⟩
          simpa [List.append_assoc] using huniv
      · rintro ⟨x, hx, u', ⟨⟨hu'_len, hu'_over⟩, huniv⟩, rfl⟩
        have hu_len : (x :: u').length = n - v.length := by
          simp only [List.length_cons, List.length_append, List.length_nil] at hu'_len ⊢; omega
        refine ⟨⟨hu_len, isWordOver_cons.mpr ⟨mem_sigmaAlphabet_iff.mp hx, hu'_over⟩⟩, ?_⟩
        simpa [List.append_assoc] using huniv
    have hcard_sum : (suffixSet n k σ v).card =
        ∑ x ∈ sigmaAlphabet σ, (suffixSet n k σ (v ++ [x])).card := by
      rw [hpart, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_image_of_injective _ List.cons_injective
      · intro x _ y _ hxy
        rw [Function.onFun, Finset.disjoint_left]
        intro u hu₁ hu₂
        rcases Finset.mem_image.mp hu₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hu₂ with ⟨_, _, h⟩
        exact hxy (List.cons.inj h).1.symm
    let f : ℕ → ℕ := fun x ↦
      if hx : x ∈ sigmaAlphabet σ then
        countSuffixesFromPrefix n k σ hσ (v ++ [x])
          (isWordOver_append.mpr ⟨hv, by simpa using hx⟩)
      else 0
    have hih_sum : ∑ x ∈ sigmaAlphabet σ, (suffixSet n k σ (v ++ [x])).card =
        ∑ x ∈ sigmaAlphabet σ, f x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp only [f, hx, ↓reduceDIte]
      exact ih (v ++ [x]) (isWordOver_append.mpr ⟨hv, by simpa using hx⟩) (by simp; omega)
    rw [hcard_sum, hih_sum]
    obtain ⟨hsub_rem, hq_lt⟩ := rem_toFinset_subset_and_lt hσ hv
    set arches := (sigmaArchFactorisation σ hσ v hv).1
    set v' := (sigmaArchFactorisation σ hσ v hv).2
    set ℓ := arches.length
    set q := v'.toFinset.card
    by_cases hk : k ≤ ℓ
    · rw [countSuffixesFromPrefix_of_k_le hσ hv (by omega) hk, hrem]
      have hall_x : ∀ x ∈ sigmaAlphabet σ, f x = σ ^ remLen := by
        intro x hx; simp only [f, hx, ↓reduceDIte]
        have heq := countSuffixesFromPrefix_snoc_of_k_le (n := n) hσ hv (by omega) hk hx
        rwa [(by omega : n - (v.length + 1) = remLen)] at heq
      rw [Finset.sum_congr rfl hall_x, Finset.sum_const, card_sigmaAlphabet, nsmul_eq_mul,
        Nat.cast_id, pow_succ']
    · rw [countSuffixesFromPrefix_of_lt_k hσ hv (by omega) hk,
        ← Finset.sum_filter_add_sum_filter_not (sigmaAlphabet σ) (fun x ↦ x ∈ v'.toFinset) f]
      have hcard_in : ((sigmaAlphabet σ).filter (· ∈ v'.toFinset)).card = q := by
        have heq : (sigmaAlphabet σ).filter (· ∈ v'.toFinset) = v'.toFinset := by
          ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx ↦ hsub_rem hx
        rw [heq]
      have hcard_out : ((sigmaAlphabet σ).filter (· ∉ v'.toFinset)).card = σ - q := by
        have heq : (sigmaAlphabet σ).filter (· ∉ v'.toFinset) = sigmaAlphabet σ \ v'.toFinset := by
          ext x; simp [Finset.mem_sdiff]
        rw [heq, Finset.card_sdiff_of_subset hsub_rem, card_sigmaAlphabet]
      set req := reqLen σ k ℓ q v.length
      have hin_congr : ∀ x ∈ (sigmaAlphabet σ).filter (· ∈ v'.toFinset),
          f x = if n < req + 1 then 0 else countSuffixesDP σ q (n - (req + 1)) (k - ℓ) := by
        intro x hx; simp only [Finset.mem_filter] at hx; simp only [f, hx.1, ↓reduceDIte]
        exact countSuffixesFromPrefix_snoc_mem (n := n) hσ hv (by omega) hk hx.1 hx.2
      have hout_congr : ∀ x ∈ (sigmaAlphabet σ).filter (· ∉ v'.toFinset),
          f x = if n < req then 0 else countSuffixesDP σ (q + 1) (n - req) (k - ℓ) := by
        intro x hx; simp only [Finset.mem_filter] at hx; simp only [f, hx.1, ↓reduceDIte]
        exact countSuffixesFromPrefix_snoc_notMem (n := n) hσ hv (by omega) hk hx.1 hx.2
      rw [Finset.sum_congr rfl hin_congr, Finset.sum_congr rfl hout_congr,
        Finset.sum_const, Finset.sum_const, hcard_in, hcard_out, nsmul_eq_mul, nsmul_eq_mul]
      simp only [Nat.cast_id]
      have hc_eq : k - ℓ = (k - ℓ - 1) + 1 := by omega
      by_cases hn_req : n < req
      · simp [hn_req, (by omega : n < req + 1)]
      · simp only [hn_req, ↓reduceIte]
        by_cases hn_eq : n = req
        · simp only [hn_eq, Nat.sub_self, (by omega : req < req + 1), ↓reduceIte, mul_zero,
            zero_add]
          rw [hc_eq, countSuffixesDP_zero_middle, countSuffixesDP_zero_middle, ← mul_assoc,
            (by omega : σ - q = (σ - (q + 1)) + 1), Nat.factorial_succ]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            (by omega : n - req = (n - (req + 1)) + 1), hc_eq, countSuffixesDP_step hq_lt,
            add_comm]

/-- Specialization of `card_suffixSet_eq_countSuffixesFromPrefix` at the empty prefix `v = []`
(`\label{thm:counting}`): `|\mathcal{U}(n, k, \sigma)| = \mathrm{CS}(0, n - k\sigma, k)`. -/
theorem card_universalWords_eq_countSuffixes_zero (n k σ : ℕ) (hσ : 1 ≤ σ) (hk : k * σ ≤ n) :
    (universalWords n k σ).card = countSuffixesDP σ 0 (n - k * σ) k := by
  have huniv : universalWords n k σ = suffixSet n k σ [] := by
    ext u
    simp only [mem_universalWords_iff, suffixSet, Finset.mem_filter, mem_wordsOfLength_iff,
      List.length_nil, Nat.sub_zero, List.nil_append]
    exact ⟨fun ⟨hlen, hu⟩ ↦ ⟨⟨hlen, hu.1⟩, hu⟩, fun ⟨⟨hlen, _⟩, hu⟩ ↦ ⟨hlen, hu⟩⟩
  rw [huniv, card_suffixSet_eq_countSuffixesFromPrefix n k σ hσ n [] (isWordOver_nil σ) (by simp)]
  have hfac : sigmaArchFactorisation σ hσ [] (isWordOver_nil σ) = ([], []) := by
    refine sigmaArchFactorisation_unique hσ (isWordOver_nil σ) rfl (by simp) (isWordOver_nil σ) ?_
    intro h1
    have h1in := (isSigmaUniversal_one_iff.mp h1).2 1 (mem_sigmaAlphabet_iff.mpr ⟨le_refl 1, hσ⟩)
    simp at h1in
  unfold countSuffixesFromPrefix
  simp only [List.length_nil, not_lt_of_ge (Nat.zero_le n), ↓reduceIte, hfac, List.toFinset_nil,
    Finset.card_empty, Nat.sub_zero]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hreq : reqLen σ k 0 0 0 = k * σ := by
      simp only [reqLen, Nat.zero_add, Nat.sub_zero]
      calc
        σ + σ * (k - 1) = σ * (1 + (k - 1)) := by ring
        _ = σ * k := by congr 1; omega
        _ = k * σ := Nat.mul_comm σ k
    rw [hreq]
    simp [hk0, Nat.not_lt_of_ge hk]

/-- Factored form of `card_universalWords_eq_countSuffixes_zero` for `1 ≤ k`
(`\label{thm:counting}`, line 352):
`|\mathcal{U}(n, k, \sigma)| = \sigma \cdot \mathrm{CS}(1, n - k\sigma, k)`. -/
theorem card_universalWords_eq_sigma_mul (n k σ : ℕ) (hσ : 1 ≤ σ) (hk1 : 1 ≤ k)
    (hk : k * σ ≤ n) :
    (universalWords n k σ).card = σ * countSuffixesDP σ 1 (n - k * σ) k := by
  rw [card_universalWords_eq_countSuffixes_zero n k σ hσ hk]
  have hk_eq : k = (k - 1) + 1 := by omega
  have hfac_σ : σ.factorial = σ * (σ - 1).factorial := by
    calc
      σ.factorial = ((σ - 1) + 1).factorial := by congr 1; omega
      _ = ((σ - 1) + 1) * (σ - 1).factorial := Nat.factorial_succ _
      _ = σ * (σ - 1).factorial := by congr 1; omega
  cases hm : n - k * σ with
  | zero =>
    rw [hk_eq, countSuffixesDP_zero_middle, countSuffixesDP_zero_middle, Nat.sub_zero, hfac_σ,
      mul_assoc]
  | succ m =>
    rw [hk_eq, countSuffixesDP_zero_left hσ]

end Papers.arxiv_2304_04583
