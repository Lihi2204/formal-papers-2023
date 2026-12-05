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

public import Papers.arxiv_2304_04583.Counting

/-!
# Errata Counterexamples and Repaired Statements for arXiv:2304.04583v1

Concrete, compiling counterexamples on canonical carriers together with the exact repaired
statements for every mathematical discrepancy in
`main_DAC.tex` (`arXiv:2304.04583v1`):

1. **Zero-subsequence universal word count (`\label{lem:0_universal}`, lines 242–259)**:
   The alternating binomial sum counts words of universality index `0`
   ($\Sigma^n \setminus \mathcal{U}(n, 1, \sigma)$) rather than
   $\mathcal{U}(n, 0, \sigma) = \Sigma^n$ (which has cardinality $\sigma^n$).
2. **Suffix-counting recurrence $\mathrm{CS}(q, m, c)$ and free-symbol parameter
   (`\label{lem:suffixToCountSuffix}`, lines 303–335 & 352)**:
   Ordering `m = 0` before `c = 0` yields $(\sigma - q)!(\sigma!)^{0-1} = (\sigma - q)!/\sigma!$,
   which is neither `1` (the empty-suffix count $\sigma^0$) nor `0` (claimed in line 326) whenever
   `q > 0` (e.g. `(σ, q, m, c) = (3, 1, 0, 0)` gives `2!/3! = 1/3`); transitioning at `q = σ` to
   `σ * CS(1, m, c - 1)` instead of `CS(0, m, c - 1)` overcounts boundary suffixes; and
   `m = n - (|v| + σ(k - ℓ - 1))` omits the `σ - q` symbols needed to finish the active arch.
3. **Ranking branch formula $|\mathcal{R}(i)|$ and rank base (lines 406–417)**:
   The cases `x ∈ l[i]` and `x ∉ l[i]` are swapped, the proof at lines 426 & 429 drops `+ 1` from
   `k + 1 - ℓ` relative to the 1-based `ℓ` convention of lines 376 & 400–409, `m[i]` reflects the
   suffix of `w` rather than `w[1, i] x`, and line 416 sums to `0`-based ranks whereas Section 5
   uses `1`-based ranks.
4. **Unranking strict-inequality stopping condition (lines 443–444)**:
   Scanning for cumulative prefix count strictly greater than `i` and returning `x - 1` fails to
   terminate when `i = |\mathcal{U}(n, k, \sigma)|` and underflows at `x = 1` when `i = 1`.
-/

public section

namespace Papers.arxiv_2304_04583

/-! ### 1. Exact Finite-Set Characterization of Small Witness Collections -/

/-- The finite set $\mathcal{S}(v)$ of length-`(n - v.length)` suffixes `u` over `{1, ..., σ}`
such that `v ++ u` is `k`-subsequence universal. -/
noncomputable def validSuffixes (n k σ : ℕ) (v : List ℕ) : Finset (List ℕ) := by
  classical
  exact (wordsOfLength (n - v.length) σ).filter (fun u ↦ IsSigmaUniversal k σ (v ++ u))

/-- Membership characterization for `validSuffixes n k σ v`. -/
@[simp]
theorem mem_validSuffixes_iff {n k σ : ℕ} {v u : List ℕ} :
    u ∈ validSuffixes n k σ v ↔
      u.length = n - v.length ∧ IsWordOver σ u ∧ IsSigmaUniversal k σ (v ++ u) := by
  classical
  simp only [validSuffixes, Finset.mem_filter, mem_wordsOfLength_iff, and_assoc]

private theorem card_validSuffixes_eq_prefixCount {n k σ : ℕ} {v : List ℕ} (hlen : v.length ≤ n) :
    (validSuffixes n k σ v).card = (universalWords n k σ).prefixCount v := by
  rw [Finset.prefixCount_def]
  refine Finset.card_bij (fun u _ ↦ v ++ u) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_) (fun w hw ↦ ?_)
  · obtain ⟨hu_len, _, hvu⟩ := mem_validSuffixes_iff.mp hu
    refine Finset.mem_filter.mpr ⟨mem_universalWords_iff.mpr ⟨?_, hvu⟩, List.prefix_append v u⟩
    simp only [List.length_append, hu_len]
    omega
  · exact List.append_cancel_left h
  · obtain ⟨hw_mem, ⟨u, rfl⟩⟩ := Finset.mem_filter.mp hw
    obtain ⟨hw_len, hvu⟩ := mem_universalWords_iff.mp hw_mem
    refine ⟨u, mem_validSuffixes_iff.mpr ⟨?_, (isWordOver_append.mp hvu.1).2, hvu⟩, rfl⟩
    simp only [List.length_append] at hw_len
    omega

private lemma wordsOfLength_zero (σ : ℕ) : wordsOfLength 0 σ = {[]} := by
  ext w
  simp only [mem_wordsOfLength_iff, Finset.mem_singleton, List.length_eq_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ isWordOver_nil σ⟩⟩

private lemma wordsOfLength_succ_two (n : ℕ) :
    wordsOfLength (n + 1) 2 =
      (wordsOfLength n 2).image (1 :: ·) ∪ (wordsOfLength n 2).image (2 :: ·) := by
  ext w
  simp only [mem_wordsOfLength_iff, Finset.mem_union, Finset.mem_image]
  cases w with
  | nil => simp
  | cons a u =>
    simp only [List.length_cons, Nat.succ.injEq, isWordOver_cons, List.cons.injEq,
      exists_eq_right_right]
    cases a with
    | zero => simp
    | succ a' =>
      cases a' with
      | zero => simp
      | succ a'' =>
        cases a'' with
        | zero => simp
        | succ _ => simp

private lemma wordsOfLength_1_2 : wordsOfLength 1 2 = {[1], [2]} := by
  rw [wordsOfLength_succ_two, wordsOfLength_zero]
  decide

private lemma wordsOfLength_2_2 :
    wordsOfLength 2 2 = {[1, 1], [1, 2], [2, 1], [2, 2]} := by
  rw [wordsOfLength_succ_two, wordsOfLength_1_2]
  decide

private lemma wordsOfLength_3_2 :
    wordsOfLength 3 2 =
      {[1, 1, 1], [1, 1, 2], [1, 2, 1], [1, 2, 2],
       [2, 1, 1], [2, 1, 2], [2, 2, 1], [2, 2, 2]} := by
  rw [wordsOfLength_succ_two, wordsOfLength_2_2]
  decide

private lemma wordsOfLength_4_2 :
    wordsOfLength 4 2 =
      {[1, 1, 1, 1], [1, 1, 1, 2], [1, 1, 2, 1], [1, 1, 2, 2],
       [1, 2, 1, 1], [1, 2, 1, 2], [1, 2, 2, 1], [1, 2, 2, 2],
       [2, 1, 1, 1], [2, 1, 1, 2], [2, 1, 2, 1], [2, 1, 2, 2],
       [2, 2, 1, 1], [2, 2, 1, 2], [2, 2, 2, 1], [2, 2, 2, 2]} := by
  rw [wordsOfLength_succ_two, wordsOfLength_3_2]
  decide

private lemma wordsOfLength_5_2 :
    wordsOfLength 5 2 =
      {[1, 1, 1, 1, 1], [1, 1, 1, 1, 2], [1, 1, 1, 2, 1], [1, 1, 1, 2, 2],
       [1, 1, 2, 1, 1], [1, 1, 2, 1, 2], [1, 1, 2, 2, 1], [1, 1, 2, 2, 2],
       [1, 2, 1, 1, 1], [1, 2, 1, 1, 2], [1, 2, 1, 2, 1], [1, 2, 1, 2, 2],
       [1, 2, 2, 1, 1], [1, 2, 2, 1, 2], [1, 2, 2, 2, 1], [1, 2, 2, 2, 2],
       [2, 1, 1, 1, 1], [2, 1, 1, 1, 2], [2, 1, 1, 2, 1], [2, 1, 1, 2, 2],
       [2, 1, 2, 1, 1], [2, 1, 2, 1, 2], [2, 1, 2, 2, 1], [2, 1, 2, 2, 2],
       [2, 2, 1, 1, 1], [2, 2, 1, 1, 2], [2, 2, 1, 2, 1], [2, 2, 1, 2, 2],
       [2, 2, 2, 1, 1], [2, 2, 2, 1, 2], [2, 2, 2, 2, 1], [2, 2, 2, 2, 2]} := by
  rw [wordsOfLength_succ_two, wordsOfLength_4_2]
  decide

private def isUniv22Bool (w : List ℕ) : Bool :=
  [[1, 1], [1, 2], [2, 1], [2, 2]].all fun v ↦ decide (List.Sublist v w)

private lemma isSigmaUniversal_two_two_iff_bool {w : List ℕ} (hw : IsWordOver 2 w) :
    IsSigmaUniversal 2 2 w ↔ isUniv22Bool w = true := by
  simp only [isSigmaUniversal_def, hw, true_and, isUniv22Bool, List.all_eq_true,
    decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  · intro h
    exact ⟨h [1, 1] rfl (by decide), h [1, 2] rfl (by decide),
      h [2, 1] rfl (by decide), h [2, 2] rfl (by decide)⟩
  · rintro ⟨h11, h12, h21, h22⟩ v hv hvσ
    have hmem : v ∈ wordsOfLength 2 2 := mem_wordsOfLength_iff.mpr ⟨hv, hvσ⟩
    rw [wordsOfLength_2_2] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> assumption

private lemma universalWords_1_1_2 : universalWords 1 1 2 = ∅ := by
  ext w
  simp only [mem_universalWords_iff, Finset.notMem_empty, iff_false, not_and]
  intro hlen hu1
  have hge := hu1.length_ge
  omega

private lemma universalWords_2_1_2 : universalWords 2 1 2 = {[1, 2], [2, 1]} := by
  ext w
  simp only [mem_universalWords_iff, isSigmaUniversal_one_iff]
  constructor
  · rintro ⟨hlen, hover, hall⟩
    have hmem : w ∈ wordsOfLength 2 2 := mem_wordsOfLength_iff.mpr ⟨hlen, hover⟩
    rw [wordsOfLength_2_2] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact absurd (hall 2 (by decide)) (by decide)
    · simp
    · simp
    · exact absurd (hall 1 (by decide)) (by decide)
  · intro hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> refine ⟨rfl, by decide, by decide⟩

private lemma universalWords_3_1_2 :
    universalWords 3 1 2 =
      {[1, 1, 2], [1, 2, 1], [1, 2, 2], [2, 1, 1], [2, 1, 2], [2, 2, 1]} := by
  ext w
  simp only [mem_universalWords_iff, isSigmaUniversal_one_iff]
  constructor
  · rintro ⟨hlen, hover, hall⟩
    have hmem : w ∈ wordsOfLength 3 2 := mem_wordsOfLength_iff.mpr ⟨hlen, hover⟩
    rw [wordsOfLength_3_2] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (hall 2 (by decide)) (by decide)
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · exact absurd (hall 1 (by decide)) (by decide)
  · intro hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨rfl, by decide, by decide⟩

private lemma universalWords_5_2_2 :
    universalWords 5 2 2 =
      {[1, 1, 2, 1, 2], [1, 1, 2, 2, 1], [1, 2, 1, 1, 2], [1, 2, 1, 2, 1],
       [1, 2, 1, 2, 2], [1, 2, 2, 1, 1], [1, 2, 2, 1, 2], [1, 2, 2, 2, 1],
       [2, 1, 1, 1, 2], [2, 1, 1, 2, 1], [2, 1, 1, 2, 2], [2, 1, 2, 1, 1],
       [2, 1, 2, 1, 2], [2, 1, 2, 2, 1], [2, 2, 1, 1, 2], [2, 2, 1, 2, 1]} := by
  ext w
  simp only [mem_universalWords_iff]
  constructor
  · rintro ⟨hlen, hu2⟩
    have hmem : w ∈ wordsOfLength 5 2 := mem_wordsOfLength_iff.mpr ⟨hlen, hu2.1⟩
    rw [wordsOfLength_5_2] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (simp; done)
      | exact absurd ((isSigmaUniversal_two_two_iff_bool hu2.1).mp hu2) (by
          unfold isUniv22Bool
          decide)
  · intro hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨rfl, (isSigmaUniversal_two_two_iff_bool (by decide)).mpr (by decide)⟩

/-! ### 2. Discrepancy 1: Zero-Subsequence Universal Word Count (`\label{lem:0_universal}`) -/

/-- The alternating inclusion-exclusion sum stated in `\label{lem:0_universal}` for the number of
length-`n` `0`-subsequence universal words over `{1, ..., σ}`. -/
@[expose] def paperLem0Formula (n σ : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 σ, (-1 : ℤ) ^ (i + 1) * (Nat.choose σ i : ℤ) * ((σ - i : ℕ) : ℤ) ^ n

/-- Definitional unfolding of `paperLem0Formula`. -/
theorem paperLem0Formula_def (n σ : ℕ) :
    paperLem0Formula n σ =
      ∑ i ∈ Finset.Icc 1 σ,
        (-1 : ℤ) ^ (i + 1) * (Nat.choose σ i : ℤ) * ((σ - i : ℕ) : ℤ) ^ n :=
  rfl

/-- Every word of length `n` over `{1, ..., σ}` is `0`-subsequence universal, so
`universalWords n 0 σ = wordsOfLength n σ`. -/
theorem universalWords_zero_eq_wordsOfLength (n σ : ℕ) :
    universalWords n 0 σ = wordsOfLength n σ := by
  ext w
  simp only [mem_universalWords_iff, isSigmaUniversal_zero_iff, mem_wordsOfLength_iff]

/-- Counterexample to `\label{lem:0_universal}`: at `n = 2, σ = 2`, all `4` words in `{1, 2}^2`
are `0`-subsequence universal whereas `paperLem0Formula 2 2 = 2`; at `n = 0, σ = 1`, both equal `1`
only accidentally because `0 ^ 0 = 1`; and at `(n, σ) = (1, 2)` and `(3, 2)`, the formula stays
equal to `2` instead of `2 ^ 1 = 2` and `2 ^ 3 = 8`. -/
theorem erratum1_lem0_counterexample :
    (universalWords 2 0 2).card = 4 ∧ paperLem0Formula 2 2 = 2 ∧
      (universalWords 2 0 2).card ≠ 2 ∧
      (universalWords 0 0 1).card = 1 ∧ paperLem0Formula 0 1 = 1 ∧
      (universalWords 1 0 2).card = 2 ∧ paperLem0Formula 1 2 = 2 ∧
      (universalWords 3 0 2).card = 8 ∧ paperLem0Formula 3 2 = 2 := by
  refine ⟨?_, by decide, ?_, ?_, by decide, ?_, by decide, ?_, by decide⟩
  · simp [card_universalWords_zero]
  · simp [card_universalWords_zero]
  · simp [card_universalWords_zero]
  · simp [card_universalWords_zero]
  · simp [card_universalWords_zero]

/-- Repaired statement for `\label{lem:0_universal}`: `(universalWords n 0 σ).card = σ ^ n` for
all `n, σ`, while `paperLem0Formula n σ` counts words of universality index `0`
(`wordsOfLength n σ \ universalWords n 1 σ`), verified on `(2, 2)`, `(0, 1)`, `(1, 2)`, and
`(3, 2)`. -/
theorem erratum1_lem0_repaired :
    (∀ n σ : ℕ, (universalWords n 0 σ).card = σ ^ n) ∧
      (((wordsOfLength 2 2) \ (universalWords 2 1 2)).card : ℤ) = paperLem0Formula 2 2 ∧
      (((wordsOfLength 0 1) \ (universalWords 0 1 1)).card : ℤ) = paperLem0Formula 0 1 ∧
      (((wordsOfLength 1 2) \ (universalWords 1 1 2)).card : ℤ) = paperLem0Formula 1 2 ∧
      (((wordsOfLength 3 2) \ (universalWords 3 1 2)).card : ℤ) = paperLem0Formula 3 2 := by
  refine ⟨card_universalWords_zero, ?_, ?_, ?_, ?_⟩
  · rw [wordsOfLength_2_2, universalWords_2_1_2]
    decide
  · have hu0 : universalWords 0 1 1 = ∅ := by
      ext w
      simp only [mem_universalWords_iff, isSigmaUniversal_one_iff, Finset.notMem_empty,
        iff_false, not_and]
      intro hlen _ hall
      have h1 := hall 1 (by decide)
      cases w <;> simp at hlen h1
    rw [hu0, wordsOfLength_zero]
    decide
  · rw [wordsOfLength_1_2, universalWords_1_1_2]
    decide
  · rw [wordsOfLength_3_2, universalWords_3_1_2]
    decide

/-! ### 3. Discrepancy 2: Suffix-Counting Recurrence $\mathrm{CS}(q, m, c)$ and Free-Symbol Count -/

/-- Literal implementation of the paper's recurrence $\mathrm{CS}(q, m, c)$ (lines 304–309),
placing `m = 0` before `c = 0` and transitioning at `q = σ` to `σ * paperCS σ 1 m (c - 1)`. -/
@[expose] def paperCS (σ : ℕ) : ℕ → ℕ → ℕ → ℕ
  | q, 0, c => (σ - q).factorial * (σ.factorial) ^ (c - 1)
  | _, m + 1, 0 => σ ^ (m + 1)
  | q, m + 1, c + 1 =>
    if q = σ then σ * paperCS σ 1 (m + 1) c
    else if q < σ then
      (σ - q) * paperCS σ (q + 1) (m + 1) (c + 1) + q * paperCS σ q m (c + 1)
    else 0
termination_by q m c => (c, m, σ - q)

/-- Definitional unfolding of `paperCS` at `m = 0`. -/
theorem paperCS_zero_middle (σ q c : ℕ) :
    paperCS σ q 0 c = (σ - q).factorial * (σ.factorial) ^ (c - 1) := by
  rw [paperCS]

private lemma paperCS_zero_right (σ q m : ℕ) :
    paperCS σ q (m + 1) 0 = σ ^ (m + 1) := by
  rw [paperCS]

private lemma paperCS_step (σ q m c : ℕ) :
    paperCS σ q (m + 1) (c + 1) =
      if q = σ then σ * paperCS σ 1 (m + 1) c
      else if q < σ then
        (σ - q) * paperCS σ (q + 1) (m + 1) (c + 1) + q * paperCS σ q m (c + 1)
      else 0 := by
  rw [paperCS]

/-- The paper's free-symbol formula `m = n - (|v| + σ * (k - ℓ - 1))` from
`\label{lem:suffixToCountSuffix}`. -/
@[expose] def paperSuffixFreeCount (n k σ vLen ℓ : ℕ) : ℕ :=
  n - (vLen + σ * (k - ℓ - 1))

/-- Definitional unfolding of `paperSuffixFreeCount`. -/
theorem paperSuffixFreeCount_def (n k σ vLen ℓ : ℕ) :
    paperSuffixFreeCount n k σ vLen ℓ = n - (vLen + σ * (k - ℓ - 1)) :=
  rfl

/-- Repaired free-symbol count `m = n - (|v| + (σ - q) + σ * (k - ℓ - 1))` accounting for the
`σ - q` symbols required to finish the active incomplete arch. -/
@[expose] def repairedSuffixFreeCount (n k σ vLen ℓ q : ℕ) : ℕ :=
  n - (vLen + (σ - q) + σ * (k - ℓ - 1))

/-- Definitional unfolding of `repairedSuffixFreeCount`. -/
theorem repairedSuffixFreeCount_def (n k σ vLen ℓ q : ℕ) :
    repairedSuffixFreeCount n k σ vLen ℓ q = n - (vLen + (σ - q) + σ * (k - ℓ - 1)) :=
  rfl

/-- Base-case overlap counterexample at `(σ, q, m, c) = (3, 1, 0, 0)` (for prefix `v = [1]` in
`n = 1, k = 0, σ = 3`): the `m = 0` formula `(σ - q)! * (σ!)^(c - 1) = (3 - 1)! / 3! = 2 / 6 = 1/3`
satisfies `(3 - 1).factorial ≠ 1 * 3.factorial` and `(3 - 1).factorial ≠ 0`, disagreeing with both
the `c = 0` branch `σ ^ 0 = 1 = countSuffixesDP 3 1 0 0 = (validSuffixes 1 0 3 [1]).card` and
line 326's claim that both branches return `0`. -/
theorem erratum2_cs_overlap_counterexample :
    (3 - 1).factorial = 2 ∧ (3 : ℕ).factorial = 6 ∧
      (3 - 1).factorial ≠ 0 ∧ (3 - 1).factorial ≠ (3 : ℕ).factorial ∧
      countSuffixesDP 3 1 0 0 = 1 ∧ (validSuffixes 1 0 3 [1]).card = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by simp, ?_⟩
  rw [card_validSuffixes_eq_prefixCount (by simp), universalWords_zero_eq_wordsOfLength,
    Finset.prefixCount_def]
  have hfilt : (wordsOfLength 1 3).filter ([1] <+: ·) = {[1]} := by
    ext w
    simp only [Finset.mem_filter, mem_wordsOfLength_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hlen, _⟩, t, ht⟩
      cases t with
      | nil => simpa using ht.symm
      | cons _ _ => rw [← ht] at hlen; simp at hlen
    · rintro rfl
      exact ⟨⟨rfl, by decide⟩, List.prefix_refl _⟩
  rw [hfilt]
  decide

/-- Boundary-transition counterexample at `(n, k, σ) = (3, 1, 2)`: for prefix `v = [1]`
(`q = 1, m = 1, c = 1`), `paperCS 2 1 1 1 = 5` (via `paperCS 2 2 1 1 = 4` instead of
`countSuffixesDP 2 0 1 0 = 2`), whereas `(validSuffixes 3 1 2 [1]).card = 3` and
`countSuffixesDP 2 1 1 1 = 3`; for `v = []`, `2 * paperCS 2 1 1 1 = 10 ≠ 6`, whereas
`2 * countSuffixesDP 2 1 1 1 = 6 = (universalWords 3 1 2).card`. -/
theorem erratum2_cs_boundary_counterexample :
    (validSuffixes 3 1 2 [1]).card = 3 ∧ countSuffixesDP 2 1 1 1 = 3 ∧
      paperCS 2 1 1 1 = 5 ∧ paperCS 2 2 1 1 = 4 ∧ countSuffixesDP 2 0 1 0 = 2 ∧
      2 * paperCS 2 1 1 1 = 10 ∧ (universalWords 3 1 2).card = 6 ∧
      2 * paperCS 2 1 1 1 ≠ (universalWords 3 1 2).card ∧ 2 * countSuffixesDP 2 1 1 1 = 6 := by
  have hpcs2 : paperCS 2 2 1 1 = 4 := by
    rw [paperCS_step]
    simp [paperCS_zero_right]
  have hpcs1 : paperCS 2 1 1 1 = 5 := by
    rw [paperCS_step]
    simp [paperCS_zero_middle, hpcs2]
  have hcs1 : countSuffixesDP 2 1 1 1 = 3 := by
    simp [countSuffixesDP_step]
  refine ⟨?_, hcs1, hpcs1, hpcs2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_validSuffixes_eq_prefixCount (by simp), universalWords_3_1_2]
    decide
  · simp
  · omega
  · rw [universalWords_3_1_2]
    decide
  · rw [universalWords_3_1_2, hpcs1]
    decide
  · omega

/-- Free-symbol parameter counterexample at `(n, k, σ) = (2, 1, 2)` and `v = [1]`:
`paperSuffixFreeCount 2 1 2 1 0 = 1` omits `σ - q = 1` and yields `countSuffixesDP 2 1 1 1 = 3`,
whereas `repairedSuffixFreeCount 2 1 2 1 0 1 = 0` yields `countSuffixesDP 2 1 0 1 = 1`, matching
`(validSuffixes 2 1 2 [1]).card = 1`. -/
theorem erratum2_suffix_m_counterexample :
    paperSuffixFreeCount 2 1 2 1 0 = 1 ∧ countSuffixesDP 2 1 1 1 = 3 ∧
      repairedSuffixFreeCount 2 1 2 1 0 1 = 0 ∧ countSuffixesDP 2 1 0 1 = 1 ∧
      (validSuffixes 2 1 2 [1]).card = 1 := by
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · simp [countSuffixesDP_step]
  · simp
  · rw [card_validSuffixes_eq_prefixCount (by simp), universalWords_2_1_2]
    decide

/-! ### 4. Discrepancy 3: Ranking Branch Formula $|\mathcal{R}(i)|$ and Rank Base -/

/-- Branch term from lines 408–409 evaluated with `countSuffixesDP` (`x ∈ l[i]` selects
`CS(Δ + 1, m, k + 1 - ℓ)`, while `x ∉ l[i]` selects `CS(Δ, m - 1, k + 1 - ℓ)`). -/
@[expose] def paperRankBranchTerm (σ Δ m k ℓ : ℕ) (inSeen : Bool) : ℕ :=
  if inSeen then
    countSuffixesDP σ (Δ + 1) m (k + 1 - ℓ)
  else
    countSuffixesDP σ Δ (m - 1) (k + 1 - ℓ)

/-- Definitional unfolding of `paperRankBranchTerm`. -/
theorem paperRankBranchTerm_def (σ Δ m k ℓ : ℕ) (inSeen : Bool) :
    paperRankBranchTerm σ Δ m k ℓ inSeen =
      if inSeen then
        countSuffixesDP σ (Δ + 1) m (k + 1 - ℓ)
      else
        countSuffixesDP σ Δ (m - 1) (k + 1 - ℓ) :=
  rfl

/-- Branch term from lines 408–409 evaluated with the raw `paperCS` recurrence. -/
@[expose] def paperRawRankBranchTerm (σ Δ m k ℓ : ℕ) (inSeen : Bool) : ℕ :=
  if inSeen then
    paperCS σ (Δ + 1) m (k + 1 - ℓ)
  else
    paperCS σ Δ (m - 1) (k + 1 - ℓ)

/-- Definitional unfolding of `paperRawRankBranchTerm`. -/
theorem paperRawRankBranchTerm_def (σ Δ m k ℓ : ℕ) (inSeen : Bool) :
    paperRawRankBranchTerm σ Δ m k ℓ inSeen =
      if inSeen then
        paperCS σ (Δ + 1) m (k + 1 - ℓ)
      else
        paperCS σ Δ (m - 1) (k + 1 - ℓ) :=
  rfl

/-- Counterexample to the ranking summand formula (lines 406–411) on `(n, k, σ) = (5, 2, 2)` and
`w = [1, 2, 1, 2, 2] ∈ universalWords 5 2 2` at `i = 3`, `x = 1 < 2`: prefix `[1, 2, 1]` has one
complete arch `[1, 2]` and incomplete second arch `[1]` (`Δ = 1`, `1 ∈ l[3]`, `m[3] = 1`), so the
paper's 1-based arch index (`A_2 = 3 ≤ i < 5 = A_3`, line 400) is `ℓ = 2` (`k + 1 - ℓ = 1`). The
paper's `x ∈ l[3]` branch evaluates to `2` with `countSuffixesDP` (and `4` with `paperCS`), whereas
the true completion count is `(validSuffixes 5 2 2 [1, 2, 1, 1]).card = 1 = countSuffixesDP 2 1 0 1`
(which instead matches the swapped `x ∉ l[3]` branch `paperRankBranchTerm 2 1 1 2 2 false = 1`). -/
theorem erratum3_ranking_branch_counterexample :
    [1, 2, 1, 2, 2] ∈ universalWords 5 2 2 ∧
      sigmaArchFactorisation 2 (by omega) [1, 2, 1] (by decide) = ([[1, 2]], [1]) ∧
      paperRankBranchTerm 2 1 1 2 2 true = 2 ∧
      paperRawRankBranchTerm 2 1 1 2 2 true = 4 ∧
      paperRankBranchTerm 2 1 1 2 2 false = 1 ∧
      paperRawRankBranchTerm 2 1 1 2 2 false = 1 ∧
      (validSuffixes 5 2 2 [1, 2, 1, 1]).card = 1 ∧
      countSuffixesDP 2 1 0 1 = 1 := by
  have hpcs_true : paperRawRankBranchTerm 2 1 1 2 2 true = 4 := by
    rw [paperRawRankBranchTerm_def]
    simp only [↓reduceIte]
    rw [paperCS_step]
    simp [paperCS_zero_right]
  have hpcs_false : paperRawRankBranchTerm 2 1 1 2 2 false = 1 := by
    rw [paperRawRankBranchTerm_def]
    simp [paperCS_zero_middle]
  refine ⟨?_, ?_, ?_, hpcs_true, ?_, hpcs_false, ?_, by simp⟩
  · rw [universalWords_5_2_2]
    decide
  · have harch12 : IsSigmaArch 2 [1, 2] := by
      rw [isSigmaArch_iff_toSigmaWord (by decide)]
      refine ⟨(isSigmaUniversal_iff_toSigmaWord (by decide)).mp
        (isSigmaUniversal_one_iff.mpr ⟨by decide, by decide⟩), fun u hsp hu1 ↦ ?_⟩
      have hlt := hsp.length_lt
      have hge := hu1.length_ge
      simp [length_toSigmaWord] at hlt hge
      omega
    change sigmaArchFactorisation 2 (by omega) ([[1, 2]].flatten ++ [1]) (by decide) =
      ([[1, 2]], [1])
    rw [sigmaArchFactorisation_unique (by omega) (by decide) (arches := [[1, 2]]) (rem := [1]) rfl
      (fun a ha ↦ ?_) (by decide) (fun h1 ↦ ?_)]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      exact harch12
    · have hm := (isSigmaUniversal_one_iff.mp h1).2 2 (by decide)
      simp at hm
  · simp [paperRankBranchTerm]
  · simp [paperRankBranchTerm]
  · rw [card_validSuffixes_eq_prefixCount (by decide), universalWords_5_2_2]
    decide

/-- Counterexample to the `0`-based vs `1`-based rank convention (line 416 vs lines 454 & 470) in
`universalWords 5 2 2`: on the lexicographically smallest word `[1, 1, 2, 1, 2]`, the sum
`∑_{i ∈ [0, n - 1]} |\mathcal{R}(i)|` equals `0` whereas the `1`-based rank `.rankElem` is `1`
(and similarly `3` vs `4` on `[1, 2, 1, 2, 1]`). -/
theorem erratum3_rank_index_shift_counterexample :
    [1, 1, 2, 1, 2] ∈ universalWords 5 2 2 ∧
      (universalWords 5 2 2).rankElem [1, 1, 2, 1, 2] = 1 ∧
      List.lexRankByCount (universalWords 5 2 2).prefixCount [1, 1, 2, 1, 2] - 1 = 0 ∧
      [1, 2, 1, 2, 1] ∈ universalWords 5 2 2 ∧
      (universalWords 5 2 2).rankElem [1, 2, 1, 2, 1] = 4 ∧
      List.lexRankByCount (universalWords 5 2 2).prefixCount [1, 2, 1, 2, 1] - 1 = 3 := by
  rw [universalWords_5_2_2]
  decide

/-! ### 5. Discrepancy 4: Unranking Strict-Inequality Stopping Condition -/

/-- Single-position letter scan implementing lines 442–444: increments `x` while `acc + count ≤ i`
and returns `some (pref ++ [x - 1], acc)` once `i < acc + count`, returning `none` if the alphabet
`{1, ..., σ}` is exhausted without strictly exceeding `i`. -/
@[expose] def paperUnrankProseScan (count : List ℕ → ℕ) (i : ℕ) (pref : List ℕ) :
    ℕ → ℕ → ℕ → Option (List ℕ × ℕ)
  | 0, _, _ => none
  | rem + 1, x, acc =>
    let acc' := acc + count (pref ++ [x])
    if i < acc' then some (pref ++ [x - 1], acc)
    else paperUnrankProseScan count i pref rem (x + 1) acc'

/-- Definitional unfolding of `paperUnrankProseScan`. -/
theorem paperUnrankProseScan_def (count : List ℕ → ℕ) (i : ℕ) (pref : List ℕ)
    (rem x acc : ℕ) :
    paperUnrankProseScan count i pref rem x acc =
      match rem with
      | 0 => none
      | rem' + 1 =>
        let acc' := acc + count (pref ++ [x])
        if i < acc' then some (pref ++ [x - 1], acc)
        else paperUnrankProseScan count i pref rem' (x + 1) acc' := by
  cases rem <;> rfl

/-- Counterexample to the unranking prose loop (lines 443–444) on `(n, k, σ) = (2, 1, 2)`
(`universalWords 2 1 2 = {[1, 2], [2, 1]}`, size `2`) at `i = 2`: the cumulative count reaches `1`
at `x = 1` and `2` at `x = 2`, never strictly exceeding `i = 2`, so `paperUnrankProseScan` returns
`none`, whereas the repaired rule (`i ≤ acc`, returning `x`, via `List.lexUnrankFixedLen` and
`Finset.unrankElem`) selects `x = 2` and outputs `[2, 1] ∈ universalWords 2 1 2`. -/
theorem erratum4_unranking_prose_counterexample :
    (universalWords 2 1 2).card = 2 ∧
      paperUnrankProseScan (universalWords 2 1 2).prefixCount 2 [] 2 1 0 = none ∧
      List.lexUnrankScan (universalWords 2 1 2).prefixCount 2 [] 1 1 0 = ([2], 1) ∧
      List.lexUnrankFixedLen (universalWords 2 1 2).prefixCount 2 2 2 = [2, 1] ∧
      (universalWords 2 1 2).unrankElem 2 (by decide) (by rw [universalWords_2_1_2]; decide) =
        [2, 1] ∧
      [2, 1] ∈ universalWords 2 1 2 := by
  simp only [universalWords_2_1_2]
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
  have hr : ({[1, 2], [2, 1]} : Finset (List ℕ)).rankElem [2, 1] = 2 := by decide
  have hu := ({[1, 2], [2, 1]} : Finset (List ℕ)).unrankElem_rankElem
    (by decide : [2, 1] ∈ ({[1, 2], [2, 1]} : Finset (List ℕ)))
  simpa only [hr] using hu

end Papers.arxiv_2304_04583
