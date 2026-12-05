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

public import Papers.arxiv_2304_04583.WordRAM

/-!
# Prefix-Conditioned Suffix Counts and Linear-Time Arch Algorithms

Exact DP state-based prefix counts $|\mathcal{U}(n, k, \sigma) \cap p\Sigma^*|$, 1-based
lexicographic rank and unrank characterizations, and $O(n)$-step Word-RAM programs for arch
factorisation (`\label{thm:arch}`) and distinct-symbol prefix tables (`\label{lem:alph_counting}`,
`\label{obs:alph_and_arches}`) in Duncan Adamson,
*"Ranking and Unranking k-subsequence universal words"* (`arXiv:2304.04583v1`).

## Main declarations

- `Papers.«arxiv-2304.04583».suffixCountByState`,
  `Papers.«arxiv-2304.04583».countSuffixesDP_le_pow`,
  `Papers.«arxiv-2304.04583».prefixCount_universalWords_eq`,
  `Papers.«arxiv-2304.04583».card_universalWords_eq`,
  `Papers.«arxiv-2304.04583».rankElem_universalWords_eq`,
  `Papers.«arxiv-2304.04583».unrankElem_universalWords_eq`:
  closed-form prefix counts, cardinality of $\mathcal{U}(n, k, \sigma)$, and exact 1-based
  lexicographic rank and unrank characterizations.
- `Papers.«arxiv-2304.04583».archFactorisationProgram`,
  `Papers.«arxiv-2304.04583».archFactorisation_wordRAM`,
  `Papers.«arxiv-2304.04583».archPrefixDeltaProgram`,
  `Papers.«arxiv-2304.04583».archPrefixDelta_wordRAM`,
  `Papers.«arxiv-2304.04583».prefixDeltaProgram`,
  `Papers.«arxiv-2304.04583».prefixDelta_wordRAM`:
  $O(n)$-step Word-RAM programs for `\label{thm:arch}`, `\label{obs:alph_and_arches}`, and
  `\label{lem:alph_counting}`.

## Source correspondence

- `main_DAC.tex` (`arXiv:2304.04583v1`):
  - Section 2 (`\label{sec:prelims}`, lines 179–198, `\label{thm:arch}`,
    `\label{lem:alph_counting}`, `\label{obs:alph_and_arches}`):
    `archFactorisation_wordRAM`, `prefixDelta_wordRAM`, `archPrefixDelta_wordRAM`.
  - Section 3 (`\label{sec:counting}`, line 357, `\label{thm:counting}`):
    `card_universalWords_eq`.
  - Sections 4–5 (`\label{sec:ranking}`, `\label{sec:unranking}`):
    `rankElem_universalWords_eq`, `unrankElem_universalWords_eq`.
-/

public section

namespace Papers.arxiv_2304_04583

open PaperLib.Computability

/-! ### 1. State-Based Prefix Counts, Rank, and Unrank Characterizations -/

/-- Closed-form DP lookup for the number of length-`n` `k`-subsequence universal completions of a
prefix of length `pos` with `ℓ` completed arches and `q` active distinct symbols. -/
@[expose] def suffixCountByState (n k σ pos ℓ q : ℕ) : ℕ :=
  if k ≤ ℓ then countSuffixesDP σ q (n - pos) 0
  else
    let req := pos + (σ - q) + σ * (k - ℓ - 1)
    if n < req then 0
    else countSuffixesDP σ q (n - req) (k - ℓ)

/-- Definitional unfolding of `suffixCountByState`. -/
theorem suffixCountByState_def (n k σ pos ℓ q : ℕ) :
    suffixCountByState n k σ pos ℓ q =
      if k ≤ ℓ then countSuffixesDP σ q (n - pos) 0
      else
        let req := pos + (σ - q) + σ * (k - ℓ - 1)
        if n < req then 0
        else countSuffixesDP σ q (n - req) (k - ℓ) :=
  rfl

private lemma factorial_le_pow_of_le {d σ : ℕ} (hd : d ≤ σ) : d.factorial ≤ σ ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.factorial_succ, pow_succ']; exact Nat.mul_le_mul hd (ih (by omega))

private lemma countSuffixesDP_succ_le_pow {σ : ℕ} (hσ : 1 ≤ σ) :
    ∀ (c m q : ℕ), q ≤ σ → countSuffixesDP σ q m (c + 1) ≤ σ ^ (m + (σ - q) + c * σ)
  | c, 0, q, hq => by
    rw [countSuffixesDP_zero_middle, Nat.zero_add]
    calc (σ - q).factorial * (σ.factorial) ^ c
        ≤ σ ^ (σ - q) * (σ ^ σ) ^ c := Nat.mul_le_mul
          (factorial_le_pow_of_le (by omega))
          (Nat.pow_le_pow_left (factorial_le_pow_of_le le_rfl) c)
      _ = σ ^ (σ - q + c * σ) := by rw [← pow_mul, ← pow_add, Nat.mul_comm σ c]
  | 0, m + 1, q, hq => by
    have hdown : ∀ (d q : ℕ), q ≤ σ → σ - q = d →
        countSuffixesDP σ q (m + 1) 1 ≤ σ ^ (m + 1 + (σ - q) + 0 * σ) := by
      intro d; induction d with
      | zero =>
        intro q hq hd; have hq_eq : q = σ := by omega
        subst hq_eq; rw [countSuffixesDP_sigma, countSuffixesDP_zero_right]
        simp
      | succ d ih =>
        intro q hq hd; rw [countSuffixesDP_step (by omega)]
        have h1 : countSuffixesDP σ (q + 1) (m + 1) 1 ≤ σ ^ (m + 1 + (σ - (q + 1)) + 0 * σ) :=
          ih (q + 1) (by omega) (by omega)
        have h2 : countSuffixesDP σ q m 1 ≤ σ ^ (m + (σ - q) + 0 * σ) :=
          countSuffixesDP_succ_le_pow hσ 0 m q hq
        have hexp : m + 1 + (σ - (q + 1)) + 0 * σ = m + (σ - q) + 0 * σ := by omega
        rw [hexp] at h1
        calc (σ - q) * countSuffixesDP σ (q + 1) (m + 1) 1 + q * countSuffixesDP σ q m 1
            ≤ (σ - q) * σ ^ (m + (σ - q) + 0 * σ) + q * σ ^ (m + (σ - q) + 0 * σ) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
          _ = σ * σ ^ (m + (σ - q) + 0 * σ) := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hq]
          _ = σ ^ (m + 1 + (σ - q) + 0 * σ) := by
              rw [← pow_succ', show m + (σ - q) + 0 * σ + 1 = m + 1 + (σ - q) + 0 * σ by omega]
    exact hdown (σ - q) q hq rfl
  | c + 1, m + 1, q, hq => by
    have hdown : ∀ (d q : ℕ), q ≤ σ → σ - q = d →
        countSuffixesDP σ q (m + 1) (c + 2) ≤ σ ^ (m + 1 + (σ - q) + (c + 1) * σ) := by
      intro d; induction d with
      | zero =>
        intro q hq hd; have hq_eq : q = σ := by omega
        subst hq_eq; rw [countSuffixesDP_sigma]
        have h0 := countSuffixesDP_succ_le_pow hσ c (m + 1) 0 (Nat.zero_le _)
        have hexp : m + 1 + (q - 0) + c * q = m + 1 + (q - q) + (c + 1) * q := by
          rw [Nat.sub_self, Nat.sub_zero, Nat.succ_mul]; omega
        rwa [hexp] at h0
      | succ d ih =>
        intro q hq hd; rw [countSuffixesDP_step (by omega)]
        have h1 := ih (q + 1) (by omega) (by omega)
        have h2 := countSuffixesDP_succ_le_pow hσ (c + 1) m q hq
        have hexp : m + 1 + (σ - (q + 1)) + (c + 1) * σ = m + (σ - q) + (c + 1) * σ := by omega
        rw [hexp] at h1
        calc (σ - q) * countSuffixesDP σ (q + 1) (m + 1) (c + 2) +
              q * countSuffixesDP σ q m (c + 2)
            ≤ (σ - q) * σ ^ (m + (σ - q) + (c + 1) * σ) +
                q * σ ^ (m + (σ - q) + (c + 1) * σ) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
          _ = σ * σ ^ (m + (σ - q) + (c + 1) * σ) := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hq]
          _ = σ ^ (m + 1 + (σ - q) + (c + 1) * σ) := by
              rw [← pow_succ',
                show m + (σ - q) + (c + 1) * σ + 1 = m + 1 + (σ - q) + (c + 1) * σ by omega]
    exact hdown (σ - q) q hq rfl

/-- Upper bound `countSuffixesDP σ q m c ≤ σ ^ (m + c * σ)` for `1 ≤ σ` and `q ≤ σ`. -/
theorem countSuffixesDP_le_pow {σ : ℕ} (hσ : 1 ≤ σ) :
    ∀ (c m q : ℕ), q ≤ σ → countSuffixesDP σ q m c ≤ σ ^ (m + c * σ)
  | 0, m, q, _ => by simp
  | c + 1, m, q, hq =>
    (countSuffixesDP_succ_le_pow hσ c m q hq).trans
      (Nat.pow_le_pow_right hσ (by rw [Nat.succ_mul]; omega))

private lemma suffixCountByState_step {n k σ pos ℓ q : ℕ} (hσ : 1 ≤ σ) (hlt : pos < n)
    (hq_lt : q < σ) :
    suffixCountByState n k σ pos ℓ q =
      q * suffixCountByState n k σ (pos + 1) ℓ q +
        (σ - q) * (if q + 1 = σ then suffixCountByState n k σ (pos + 1) (ℓ + 1) 0
                   else suffixCountByState n k σ (pos + 1) ℓ (q + 1)) := by
  dsimp only [suffixCountByState]
  by_cases hk : k ≤ ℓ
  · have hk1 : k ≤ ℓ + 1 := by omega
    simp only [hk, hk1, ↓reduceIte, countSuffixesDP_zero_right]
    obtain ⟨m, hm⟩ : ∃ m, n - pos = m + 1 := ⟨n - pos - 1, by omega⟩
    rw [hm, (by omega : n - (pos + 1) = m), pow_succ']; split_ifs <;>
      · rw [← Nat.add_mul, Nat.add_sub_of_le (by omega : q ≤ σ), Nat.mul_comm]
  · simp only [hk, ↓reduceIte]
    set req := pos + (σ - q) + σ * (k - ℓ - 1)
    have hreq_same : pos + 1 + (σ - q) + σ * (k - ℓ - 1) = req + 1 := by simp [req]; omega
    have hreq_inc : pos + 1 + (σ - (q + 1)) + σ * (k - ℓ - 1) = req := by simp [req]; omega
    by_cases hq1 : q + 1 = σ
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq1 h)]
      by_cases hk1 : k ≤ ℓ + 1
      · have hc1 : k - ℓ = 1 := by omega
        have hreq_eq : req = pos + 1 := by simp [req, hc1]; omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), hreq_same, hreq_eq, hc1]
        simp only [countSuffixesDP_zero_right]
        by_cases hlt1 : n < pos + 1 + 1
        · have hn_eq : n = pos + 1 := by omega
          subst hn_eq; simp [countSuffixesDP_zero_middle, ← hq1]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt1)]
          obtain ⟨m, hm⟩ : ∃ m, n - (pos + 1) = m + 1 := ⟨n - (pos + 1) - 1, by omega⟩
          rw [hm, (by omega : n - (pos + 1 + 1) = m), countSuffixesDP_step hq_lt, hq1,
            countSuffixesDP_sigma, countSuffixesDP_zero_right, Nat.add_comm,
            (by omega : σ - q = 1), Nat.one_mul]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1)]
        have hreq_arch : pos + 1 + (σ - 0) + σ * (k - (ℓ + 1) - 1) = req := by
          simp only [req]
          have hm : σ + σ * (k - (ℓ + 1) - 1) = σ * (k - ℓ - 1) := by
            rw [show k - ℓ - 1 = (k - (ℓ + 1) - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]; omega
          omega
        rw [hreq_same, hreq_arch, (by omega : k - (ℓ + 1) = k - ℓ - 1)]
        by_cases hn_req : n < req
        · simp [hn_req, (by omega : n < req + 1)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn_req),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hn_req)]
          by_cases hn_eq : n = req
          · subst hn_eq; simp only [lt_add_iff_pos_right, Nat.zero_lt_one, ↓reduceIte,
              Nat.mul_zero, Nat.zero_add, Nat.sub_self]
            have hc_eq : k - ℓ = (k - ℓ - 1) + 1 := by omega
            have hc2_eq : k - ℓ - 1 = (k - ℓ - 2) + 1 := by omega
            have hsq : σ - q = 1 := by omega
            have h_lhs : countSuffixesDP σ q 0 (k - ℓ) = σ.factorial ^ (k - ℓ - 1) := by
              rw [hc_eq, countSuffixesDP_zero_middle, hsq, Nat.factorial_one, Nat.one_mul,
                Nat.add_sub_cancel]
            have h_rhs : countSuffixesDP σ 0 0 (k - ℓ - 1) = σ.factorial ^ (k - ℓ - 1) := by
              rw [hc2_eq, countSuffixesDP_zero_middle, Nat.sub_zero, ← pow_succ', ← hc2_eq]
            rw [h_lhs, h_rhs, hsq, Nat.one_mul]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
            obtain ⟨m, hm⟩ : ∃ m, n - req = m + 1 := ⟨n - req - 1, by omega⟩
            rw [hm, (by omega : n - (req + 1) = m), (by omega : k - ℓ = (k - ℓ - 1) + 1),
              (by omega : k - ℓ - 1 + 1 - 1 = k - ℓ - 1),
              countSuffixesDP_step (by omega), hq1, countSuffixesDP_sigma, Nat.add_comm]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq1), hreq_same, hreq_inc]
      by_cases hn_req : n < req
      · simp [hn_req, (by omega : n < req + 1)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn_req),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn_req)]
        by_cases hn_eq : n = req
        · subst hn_eq; simp only [lt_add_iff_pos_right, Nat.zero_lt_one, ↓reduceIte,
            Nat.mul_zero, Nat.zero_add, Nat.sub_self]
          have hc_eq : k - ℓ = (k - ℓ - 1) + 1 := by omega
          rw [hc_eq, countSuffixesDP_zero_middle, countSuffixesDP_zero_middle,
            (by omega : σ - q = (σ - (q + 1)) + 1), Nat.factorial_succ, Nat.mul_assoc]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
          obtain ⟨m, hm⟩ : ∃ m, n - req = m + 1 := ⟨n - req - 1, by omega⟩
          rw [hm, (by omega : n - (req + 1) = m), (by omega : k - ℓ = (k - ℓ - 1) + 1),
            countSuffixesDP_step (by omega), Nat.add_comm]

/-- Exact prefix count in $\mathcal{U}(n, k, \sigma)$ for every prefix `p` of length `≤ n`
over `{1, ..., σ}` (`1 ≤ σ`). -/
theorem prefixCount_universalWords_eq {n k σ : ℕ} (hσ : 1 ≤ σ) :
    ∀ (remLen : ℕ) {p : List ℕ}, p.length + remLen = n → IsWordOver σ p →
      (universalWords n k σ).prefixCount p =
        suffixCountByState n k σ p.length (archScan σ p).1 (archScan σ p).2.card
  | 0, p, hlen, hp => by
    classical
    have hfilt : (universalWords n k σ).filter (p <+: ·) =
        if IsSigmaUniversal k σ p then {p} else ∅ := by
      ext w; simp only [Finset.mem_filter, mem_universalWords_iff]
      split_ifs with hu
      · simp only [Finset.mem_singleton]
        exact ⟨fun ⟨⟨wlen, _⟩, hpfx⟩ ↦ (List.IsPrefix.eq_of_length hpfx (by omega)).symm,
          fun h ↦ ⟨⟨by rw [h]; omega, h ▸ hu⟩, h ▸ List.prefix_refl p⟩⟩
      · simp only [Finset.notMem_empty, iff_false]
        rintro ⟨⟨wlen, hwu⟩, hpfx⟩; exact hu ((List.IsPrefix.eq_of_length hpfx (by omega)) ▸ hwu)
    have hcard_if : (if IsSigmaUniversal k σ p then ({p} : Finset (List ℕ)) else ∅).card =
        if IsSigmaUniversal k σ p then 1 else 0 := by split_ifs <;> simp
    rw [Finset.prefixCount_def, hfilt, hcard_if, isSigmaUniversal_iff_archCount_ge hσ hp,
      show (sigmaArchFactorisation σ hσ p hp).1.length = (archScan σ p).1 by
        rw [archScan_eq_sigmaArchFactorisation hσ hp]]
    have hq_lt := archScan_card_lt hσ hp
    dsimp only [suffixCountByState]
    by_cases hk : k ≤ (archScan σ p).1
    · simp [hk, show n - p.length = 0 by omega]
    · have hlt_req : n < p.length + (σ - (archScan σ p).2.card) + σ * (k - (archScan σ p).1 - 1) :=
        by omega
      simp [hk, hlt_req]
  | remLen + 1, p, hlen, hp => by
    classical
    have hrem_pos : p.length < n := by omega
    have hpart : (universalWords n k σ).filter (p <+: ·) =
        (sigmaAlphabet σ).biUnion fun a ↦ (universalWords n k σ).filter ((p ++ [a]) <+: ·) := by
      ext w; simp only [Finset.mem_filter, mem_universalWords_iff, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨wlen, hwu⟩, u, rfl⟩
        cases u with
        | nil => rw [List.append_nil] at wlen; omega
        | cons a u' => refine ⟨a, hwu.1 a (by simp), ⟨⟨wlen, hwu⟩, u', by simp⟩⟩
      · rintro ⟨a, _, ⟨⟨wlen, hwu⟩, u', rfl⟩⟩; exact ⟨⟨wlen, hwu⟩, a :: u', by simp⟩
    have hdisj : ∀ a ∈ sigmaAlphabet σ, ∀ b ∈ sigmaAlphabet σ, a ≠ b →
        Disjoint ((universalWords n k σ).filter ((p ++ [a]) <+: ·))
          ((universalWords n k σ).filter ((p ++ [b]) <+: ·)) := by
      intro a _ b _ hab; rw [Finset.disjoint_left]; intro w hw₁ hw₂
      rcases (Finset.mem_filter.mp hw₁).2 with ⟨u₁, rfl⟩
      rcases (Finset.mem_filter.mp hw₂).2 with ⟨u₂, h2⟩
      simp only [List.append_assoc, List.singleton_append] at h2
      exact hab (List.cons.inj (List.append_cancel_left h2)).1.symm
    rw [Finset.prefixCount_def, hpart, Finset.card_biUnion hdisj]
    set g : ℕ → ℕ := fun a ↦ if ha : a ∈ sigmaAlphabet σ then
      suffixCountByState n k σ (p.length + 1)
        (archScan σ (p ++ [a])).1 (archScan σ (p ++ [a])).2.card else 0
    have hih : ∑ a ∈ sigmaAlphabet σ, ((universalWords n k σ).filter ((p ++ [a]) <+: ·)).card =
        ∑ a ∈ sigmaAlphabet σ, g a := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp only [g, dite_eq_left ha]
      have hpa : IsWordOver σ (p ++ [a]) := isWordOver_append.mpr ⟨hp, by simpa using ha⟩
      simpa [Finset.prefixCount_def] using
        prefixCount_universalWords_eq hσ remLen (p := p ++ [a]) (by simp; omega) hpa
    have hsub : (archScan σ p).2 ⊆ sigmaAlphabet σ := by
      rw [archScan_eq_sigmaArchFactorisation hσ hp]
      obtain ⟨hcat, _, _⟩ := sigmaArchFactorisation_spec hσ hp
      have hrem_over := (isWordOver_append.mp (hcat ▸ hp)).2
      exact fun x hx ↦ hrem_over x (List.mem_toFinset.mp hx)
    rw [hih, ← Finset.sum_sdiff hsub]
    have h_in_sum : ∑ a ∈ (archScan σ p).2, g a =
        (archScan σ p).2.card *
          suffixCountByState n k σ (p.length + 1) (archScan σ p).1 (archScan σ p).2.card := by
      have hcongr : ∀ a ∈ (archScan σ p).2, g a =
          suffixCountByState n k σ (p.length + 1) (archScan σ p).1 (archScan σ p).2.card := by
        intro a ha; simp only [g, dite_eq_left (hsub ha), archScan_append_singleton, archStep_def]
        rw [Finset.insert_eq_of_mem ha, ite_eq_right_iff.mpr (fun h ↦ absurd h
          (Nat.ne_of_lt (archScan_card_lt hσ hp)))]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
    have h_out_sum : ∑ a ∈ sigmaAlphabet σ \ (archScan σ p).2, g a =
        (σ - (archScan σ p).2.card) *
          (if (archScan σ p).2.card + 1 = σ then
            suffixCountByState n k σ (p.length + 1) ((archScan σ p).1 + 1) 0
          else
            suffixCountByState n k σ (p.length + 1) (archScan σ p).1
              ((archScan σ p).2.card + 1)) := by
      have hcongr : ∀ a ∈ sigmaAlphabet σ \ (archScan σ p).2, g a =
          (if (archScan σ p).2.card + 1 = σ then
            suffixCountByState n k σ (p.length + 1) ((archScan σ p).1 + 1) 0
          else
            suffixCountByState n k σ (p.length + 1) (archScan σ p).1
              ((archScan σ p).2.card + 1)) := by
        intro a ha; obtain ⟨haσ, hanot⟩ := Finset.mem_sdiff.mp ha
        simp only [g, dite_eq_left haσ, archScan_append_singleton]
        rw [archStep_def]; dsimp only
        simp only [Finset.card_insert_of_notMem hanot]
        split_ifs
        · dsimp only; rfl
        · dsimp only; rw [Finset.card_insert_of_notMem hanot]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_sdiff_of_subset hsub,
        card_sigmaAlphabet, smul_eq_mul]
    rw [h_in_sum, h_out_sum, suffixCountByState_step hσ hrem_pos (archScan_card_lt hσ hp),
      Nat.add_comm]

/-- Exact cardinality of $\mathcal{U}(n, k, \sigma)$ in terms of `countSuffixesDP` (`1 ≤ σ`). -/
theorem card_universalWords_eq {n k σ : ℕ} (hσ : 1 ≤ σ) :
    (universalWords n k σ).card =
      if n < k * σ then 0 else countSuffixesDP σ 0 (n - k * σ) k := by
  by_cases hlt : n < k * σ
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro w hw; obtain ⟨hlen, hu⟩ := mem_universalWords_iff.mp hw
    have := hu.length_ge; omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
    exact card_universalWords_eq_countSuffixes_zero n k σ hσ (by omega)

/-- Cardinality of $\mathcal{U}(n, k, \sigma)$ is at most $\sigma^n$. -/
theorem card_universalWords_le_pow (n k σ : ℕ) : (universalWords n k σ).card ≤ σ ^ n :=
  (Finset.card_le_card fun _ hw ↦ mem_wordsOfLength_iff.mpr
    ⟨(mem_universalWords_iff.mp hw).1, (mem_universalWords_iff.mp hw).2.1⟩).trans_eq
    (card_wordsOfLength n σ)

private lemma prefixCount_eq_ite_suffixCount {n k σ : ℕ} (hσ : 1 ≤ σ) {p : List ℕ}
    (hplen : p.length ≤ n) :
    (if IsWordOver σ p then
      suffixCountByState n k σ p.length (archScan σ p).1 (archScan σ p).2.card
     else 0) = (universalWords n k σ).prefixCount p := by
  split_ifs with hp
  · exact (prefixCount_universalWords_eq hσ (n - p.length) (by omega) hp).symm
  · symm; rw [Finset.prefixCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu hpfx; apply hp; intro a ha
    exact (mem_universalWords_iff.mp hu).2.1 a (hpfx.mem ha)

/-- Exact 1-based lexicographic rank formula for `w ∈ universalWords n k σ` (`1 ≤ σ`). -/
theorem rankElem_universalWords_eq {n k σ : ℕ} (hσ : 1 ≤ σ) {w : List ℕ}
    (hw : w ∈ universalWords n k σ) :
    List.lexRankByCount
        (fun p ↦ if IsWordOver σ p then
          suffixCountByState n k σ p.length (archScan σ p).1 (archScan σ p).2.card else 0) w =
      (universalWords n k σ).rankElem w :=
  List.lexRankByCount_eq_rankElem (universalWords n k σ)
    (fun u hu v hv hpfx ↦ List.IsPrefix.eq_of_length hpfx
      (by rw [(mem_universalWords_iff.mp hu).1, (mem_universalWords_iff.mp hv).1]))
    (fun _ hu a ha ↦ (mem_sigmaAlphabet_iff.mp ((mem_universalWords_iff.mp hu).2.1 a ha)).1)
    hw
    (fun p _ hplen _ ↦ prefixCount_eq_ite_suffixCount hσ
      (by rw [(mem_universalWords_iff.mp hw).1] at hplen; exact hplen))

/-- Exact 1-based lexicographic unranking formula for `universalWords n k σ` (`1 ≤ σ`). -/
theorem unrankElem_universalWords_eq {n k σ i : ℕ} (hσ : 1 ≤ σ)
    (hi : 1 ≤ i) (hle : i ≤ (universalWords n k σ).card) :
    List.lexUnrankFixedLen
        (fun p ↦ suffixCountByState n k σ p.length (archScan σ p).1 (archScan σ p).2.card)
        σ n i =
      (universalWords n k σ).unrankElem i hi hle :=
  List.lexUnrankFixedLen_eq_unrankElem (universalWords n k σ)
    (fun _ hu ↦ ⟨(mem_universalWords_iff.mp hu).1,
      fun a ha ↦ mem_sigmaAlphabet_iff.mp ((mem_universalWords_iff.mp hu).2.1 a ha)⟩)
    hi hle
    (fun p _ hplen hp ↦ (prefixCount_universalWords_eq hσ (n - p.length) (by omega)
      (fun a ha ↦ mem_sigmaAlphabet_iff.mpr (hp a ha))).symm)

/-! ### 2. Linear-Time Arch Factorisation & Distinct-Symbol Algorithms -/

/-- Word-RAM program computing the arch factorisation $Arch(w)$ (`\label{thm:arch}`) and
within-arch distinct-symbol counts $\Delta(w, A_\ell, i)$ (`\label{obs:alph_and_arches}`).
Input: `[n, σ] ++ w`; arch count at `mem[2 + n]`, arch-end markers (`= σ`) and within-arch
distinct-symbol counts at `mem[2 + n + σ + i]`. -/
def archFactorisationProgram : WordRAM.Program :=
  (Stmt.seq
    (.block [.loadConst 6 0, .loadInd 0 6, .loadConst 6 1, .loadInd 2 6,
      .loadConst 4 1, .loadConst 17 0, .loadConst 18 0, .loadConst 19 0,
      .loadConst 15 2, .add 16 15 0, .add 11 16 2])
    (.seq
      (.whileLt 17 0
        (.seq (.block [.add 22 15 17, .loadInd 22 22])
          (.seq (archStepStmt 22)
            (.seq
              (.ifLt 19 4
                (.block [.add 6 11 4, .add 6 6 17, .storeInd 6 2])
                (.block [.add 6 11 4, .add 6 6 17, .storeInd 6 19]))
              (.block [.add 17 17 4])))))
      (.block [.loadConst 6 2, .add 6 6 0, .storeInd 6 18]))).toProgram 23

/-- Word-RAM program computing within-arch distinct-symbol counts $\Delta(w, A_\ell, i)$ for every
arch $\ell$ and every $i \in [A_\ell, A_{\ell+1}-1]$ (`\label{obs:alph_and_arches}`).
Input: `[n, σ] ++ w`; outputs at `mem[2 + n + σ + i]`. -/
def archPrefixDeltaProgram : WordRAM.Program := archFactorisationProgram

private lemma archScan_toFinset_eq_drop {σ : ℕ} {w : List ℕ} :
    ∀ (d a0 : ℕ), a0 + d ≤ w.length → (archScan σ (w.take a0)).2 = ∅ →
      (∀ t, a0 < t → t ≤ a0 + d → (archScan σ (w.take t)).2 ≠ ∅) →
      (archScan σ (w.take (a0 + d))).2 = ((w.drop a0).take d).toFinset
  | 0, a0, _, hemp, _ => by simp [hemp]
  | d + 1, a0, hle, hemp, hne => by
    have ih := archScan_toFinset_eq_drop d a0 (by omega) hemp (fun t ht1 ht2 ↦ hne t ht1 (by omega))
    have hne_end := hne (a0 + d + 1) (by omega) (by omega)
    have hts : w.take (a0 + d + 1) = w.take (a0 + d) ++ [w[a0 + d]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    have hdt : (w.drop a0).take (d + 1) = (w.drop a0).take d ++ [w[a0 + d]'(by omega)] := by
      have h := List.take_succ_eq_append_getElem (l := w.drop a0) (i := d) (by simp; omega)
      rw [List.getElem_drop] at h; exact h
    rw [hts, archScan_append_singleton] at hne_end
    rw [← Nat.add_assoc, hts, archScan_append_singleton]
    rw [archStep_def] at hne_end ⊢; dsimp only at hne_end ⊢; split_ifs at hne_end ⊢
    · exact absurd rfl hne_end
    · rw [hdt, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
        ih, Finset.union_comm]; rfl

private lemma archDelta_eq_deltaCount {σ : ℕ} {w : List ℕ}
    {a0 j : ℕ} (ha0 : a0 < j) (hj : j ≤ w.length)
    (hemp : (archScan σ (w.take a0)).2 = ∅)
    (hne : ∀ t, a0 < t → t < j → (archScan σ (w.take t)).2 ≠ ∅) :
    deltaCount w (a0 + 1) j =
      if (archScan σ (w.take j)).2 = ∅ then σ else (archScan σ (w.take j)).2.card := by
  obtain ⟨d, rfl⟩ : ∃ d, j = a0 + d + 1 := ⟨j - a0 - 1, by omega⟩
  have hprev := archScan_toFinset_eq_drop (σ := σ) d a0 (by omega) hemp
    (fun t ht1 ht2 ↦ hne t ht1 (by omega))
  have hts : w.take (a0 + d + 1) = w.take (a0 + d) ++ [w[a0 + d]'(by omega)] :=
    List.take_succ_eq_append_getElem (by omega)
  have hdt : (w.drop a0).take (d + 1) =
      (w.drop a0).take d ++ [w[a0 + d]'(by omega)] := by
    have h := List.take_succ_eq_append_getElem (l := w.drop a0) (i := d) (by simp; omega)
    rw [List.getElem_drop] at h; exact h
  rw [deltaCount_def, (by omega : a0 + d + 1 + 1 - (a0 + 1) = d + 1),
    (by omega : a0 + 1 - 1 = a0), hts, archScan_append_singleton,
    hdt, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.union_comm,
    archStep_def]
  dsimp only
  by_cases hfull : (insert w[a0 + d] (archScan σ (w.take (a0 + d))).2).card = σ
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfull h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rw [hprev] at hfull; exact hfull
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfull), hprev]
    have hne_ins := Finset.insert_ne_empty w[a0 + d] ((w.drop a0).take d).toFinset
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_ins)]; simp

private theorem archScanDelta_outputsWithin {n σ : ℕ} (hσ : 1 ≤ σ) {w : List ℕ}
    (hw_len : w.length = n) (hw : IsWordOver σ w) :
    ∃ outMem : ℕ → ℕ,
      archFactorisationProgram.OutputsWithin (max (2 * n + σ + 64) (wordSizeBound n σ))
        ([n, σ] ++ w) (22 * n + 16) outMem ∧
      outMem (2 + n) = (sigmaArchFactorisation σ hσ w hw).1.length ∧
      ∀ j, 1 ≤ j → j ≤ n → outMem (2 + n + σ + j) =
        if (archScan σ (w.take j)).2 = ∅ then σ else (archScan σ (w.take j)).2.card := by
  let P := archFactorisationProgram
  have hR : P.numRegs = 23 := rfl
  have hW_big : 2 * n + σ + 64 ≤ max (2 * n + σ + 64) (wordSizeBound n σ) := le_max_left _ _
  have hW_nσ : n + σ + 4 ≤ max (2 * n + σ + 64) (wordSizeBound n σ) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  generalize max (2 * n + σ + 64) (wordSizeBound n σ) = W at hW_big hW_nσ ⊢
  let Inv (v : ℕ) (regs mem : ℕ → ℕ) : Prop :=
    ∃ idx ≤ n, n - idx = v ∧
      regs 0 = n ∧ regs 2 = σ ∧ regs 4 = 1 ∧ regs 11 = 2 + n + σ ∧
      regs 15 = 2 ∧ regs 16 = 2 + n ∧ regs 17 = idx ∧
      regs 18 = (archScan σ (w.take idx)).1 ∧ regs 19 = (archScan σ (w.take idx)).2.card ∧
      (∀ (i : ℕ) (hi : i < n), mem (2 + i) = w[i]'(by rw [hw_len]; exact hi)) ∧
      (∀ b ∈ sigmaAlphabet σ, mem (2 + n + b) = regs 18 + 1 ↔ b ∈ (archScan σ (w.take idx)).2) ∧
      (∀ b ∈ sigmaAlphabet σ, mem (2 + n + b) ≤ regs 18 + 1) ∧
      (∀ j, 1 ≤ j → j ≤ idx → mem (2 + n + σ + j) =
        if (archScan σ (w.take j)).2 = ∅ then σ else (archScan σ (w.take j)).2.card)
  have hstep_body : ∀ v (st : WordRAM.State), Inv (v + 1) st.regs st.mem →
      st.regs 17 < st.regs 0 ∧
      ∃ st', Executes W P
        (.seq (.block [.add 22 15 17, .loadInd 22 22])
          (.seq (archStepStmt 22)
            (.seq
              (.ifLt 19 4
                (.block [.add 6 11 4, .add 6 6 17, .storeInd 6 2])
                (.block [.add 6 11 4, .add 6 6 17, .storeInd 6 19]))
              (.block [.add 17 17 4]))))
        20 { st with pc := st.pc + 2 } st' ∧ Inv v st'.regs st'.mem := by
    rintro v st ⟨idx, hidx, hv, hr0, hr2, hr4, hr11, hr15, hr16, hr17, hr18, hr19,
      hmw', hseen, hseen_le, hout⟩
    refine ⟨by omega, ?_⟩
    have h18_le : st.regs 18 ≤ idx := hr18 ▸ (archScan_fst_le_length σ _).trans (by simp)
    have htake_succ : w.take (idx + 1) = w.take idx ++ [w[idx]'(by rw [hw_len]; omega)] :=
      List.take_succ_eq_append_getElem (by rw [hw_len]; omega)
    have hwi := hmw' idx (by omega)
    have ha_mem : w[idx]'(by rw [hw_len]; omega) ∈ sigmaAlphabet σ :=
      hw _ (List.getElem_mem (by rw [hw_len]; omega))
    have ha_bounds := mem_sigmaAlphabet_iff.mp ha_mem
    let stL := execState [.add 22 15 17, .loadInd 22 22] { st with pc := st.pc + 2 }
    have hload : Executes W P (.block [.add 22 15 17, .loadInd 22 22]) 2
        { st with pc := st.pc + 2 } stL :=
      executes_block_of_guard _ _ (by
        simp only [execGuard_nil, execGuard_cons, stepGuard_def, stepState_def,
          Function.update_self, hR, hr15, hr17, hwi, and_true]
        repeat' constructor <;> omega)
    have hrL22 : stL.regs 22 = w[idx]'(by rw [hw_len]; omega) := by
      simp [stL, hr15, hr17, hwi]
    have hrL_other : ∀ r, r ≠ 22 → stL.regs r = st.regs r := fun r h22 ↦ by
      simp [stL, h22]
    obtain ⟨stA, hup, hrA_other, hrA18, hrA19, hseenA, hseenA_le, hmA_pres⟩ :=
      executes_archStep (W := W) (P := P) (by decide) hσ (lastBase := 2 + n) (by decide : 22 < 23)
        (by decide) (fun x hx ↦ hw x (List.mem_of_mem_take hx)) (by omega) stL
        (by rw [hrL_other 2 (by decide), hr2]) (by rw [hrL_other 4 (by decide), hr4])
        (by rw [hrL_other 16 (by decide), hr16])
        (by rw [hrL_other 18 (by decide), hr18]) (by rw [hrL_other 19 (by decide), hr19])
        (by rw [hrL_other 18 (by decide)]; omega)
        (by rw [hrL22]; exact ha_mem)
        (fun b hb ↦ by rw [hrL_other 18 (by decide)]; exact hseen b hb)
        (fun b hb ↦ by rw [hrL_other 18 (by decide)]; exact hseen_le b hb)
    rw [hrL22, ← htake_succ] at hrA18 hrA19 hseenA
    have hA_keep : ∀ r, r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 18 ∧ r ≠ 19 ∧ r ≠ 22 →
        stA.regs r = st.regs r := fun r h ↦
      (hrA_other r ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩).trans
        (hrL_other r h.2.2.2.2.2)
    have hcard_le : (archScan σ (w.take (idx + 1))).2.card ≤ σ :=
      (archScan_card_lt hσ (fun x hx ↦ hw x (List.mem_of_mem_take hx))).le
    obtain ⟨stB, hif, hrB_other, hmB⟩ : ∃ stB, Executes W P
        (.ifLt 19 4 (.block [.add 6 11 4, .add 6 6 17, .storeInd 6 2])
          (.block [.add 6 11 4, .add 6 6 17, .storeInd 6 19]))
        5 stA stB ∧ (∀ r, r ≠ 6 → stB.regs r = stA.regs r) ∧
        stB.mem = Function.update stA.mem (2 + n + σ + (idx + 1))
          (if (archScan σ (w.take (idx + 1))).2 = ∅ then σ
           else (archScan σ (w.take (idx + 1))).2.card) := by
      have hA2 := hA_keep 2 (by decide); have hA4 := hA_keep 4 (by decide)
      have hA11 := hA_keep 11 (by decide); have hA17 := hA_keep 17 (by decide)
      by_cases hzero : (archScan σ (w.take (idx + 1))).2 = ∅
      · refine ⟨_, (executes_ifLt_true (by decide) (by decide)
          (by rw [hrA19, hzero, hA4, hr4]; simp)
          (executes_block_of_guard _ _ (by
            simp only [execGuard_nil, execGuard_cons, stepGuard_def, stepState_def,
              Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
              not_false_eq_true, hR, hA11, hA4, hA17, hA2, hr11, hr4, hr17, hr2, and_true]
            repeat' constructor <;> omega))).mono_steps (by decide),
          fun r hr6 ↦ by simp [hr6], ?_⟩
        simp only [execState_nil, execState_cons, stepState_def, Function.update_self,
          Function.update_of_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true, hA11, hA4, hA17, hA2,
          hr11, hr4, hr17, hr2, hzero, ↓reduceIte, Nat.add_assoc]
        rw [show 2 + (n + (σ + (1 + idx))) = 2 + (n + (σ + (idx + 1))) by omega]
      · have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hzero)
        refine ⟨_, executes_ifLt_false (by decide) (by decide)
          (by rw [hrA19, hA4, hr4]; omega)
          (executes_block_of_guard _ _ (by
            simp only [execGuard_nil, execGuard_cons, stepGuard_def, stepState_def,
              Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
              not_false_eq_true, hR, hA11, hA4, hA17, hrA19, hr11, hr4, hr17, and_true]
            repeat' constructor <;> omega)),
          fun r hr6 ↦ by simp [hr6], ?_⟩
        simp only [execState_nil, execState_cons, stepState_def, Function.update_self,
          Function.update_of_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true, hA11, hA4, hA17,
          hrA19, hr11, hr4, hr17, hzero, ↓reduceIte, Nat.add_assoc]
        rw [show 2 + (n + (σ + (1 + idx))) = 2 + (n + (σ + (idx + 1))) by omega]
    have hrB4 : stB.regs 4 = 1 :=
      (hrB_other 4 (by decide)).trans ((hA_keep 4 (by decide)).trans hr4)
    have hrB17 : stB.regs 17 = idx :=
      (hrB_other 17 (by decide)).trans ((hA_keep 17 (by decide)).trans hr17)
    have hrB18 : stB.regs 18 = (archScan σ (w.take (idx + 1))).1 :=
      (hrB_other 18 (by decide)).trans hrA18
    have hrB19 : stB.regs 19 = (archScan σ (w.take (idx + 1))).2.card :=
      (hrB_other 19 (by decide)).trans hrA19
    have hinc : Executes W P (.block [.add 17 17 4]) 1 stB (execState [.add 17 17 4] stB) :=
      executes_block_of_guard _ _ (by
        simp only [execGuard_nil, execGuard_cons, stepGuard_def, hR, hrB17, hrB4, and_true]
        repeat' constructor <;> omega)
    refine ⟨_, Executes.mono_steps (k₁ := 2 + (11 + (5 + 1)))
      (executes_seq hload (executes_seq hup (executes_seq hif hinc)))
      (by omega), ⟨idx + 1, by omega, by omega, ?_⟩⟩
    have htail_other : ∀ r, r ≠ 17 →
        (execState [.add 17 17 4] stB).regs r = stB.regs r := fun r hr ↦ by simp [hr]
    have htail_17 : (execState [.add 17 17 4] stB).regs 17 = idx + 1 := by simp [hrB17, hrB4]
    have htail_mem : (execState [.add 17 17 4] stB).mem = stB.mem := rfl
    refine ⟨(htail_other 0 (by decide)).trans ((hrB_other 0 (by decide)).trans
        ((hA_keep 0 (by decide)).trans hr0)),
      (htail_other 2 (by decide)).trans ((hrB_other 2 (by decide)).trans
        ((hA_keep 2 (by decide)).trans hr2)),
      (htail_other 4 (by decide)).trans hrB4,
      (htail_other 11 (by decide)).trans ((hrB_other 11 (by decide)).trans
        ((hA_keep 11 (by decide)).trans hr11)),
      (htail_other 15 (by decide)).trans ((hrB_other 15 (by decide)).trans
        ((hA_keep 15 (by decide)).trans hr15)),
      (htail_other 16 (by decide)).trans ((hrB_other 16 (by decide)).trans
        ((hA_keep 16 (by decide)).trans hr16)),
      htail_17,
      (htail_other 18 (by decide)).trans hrB18,
      (htail_other 19 (by decide)).trans hrB19,
      fun i hi ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, fun j hj1 hjn ↦ ?_⟩
    · rw [htail_mem, hmB, Function.update_of_ne (by omega)]
      exact (hmA_pres (2 + i) (Or.inl (by omega))).trans (hmw' i hi)
    · rw [htail_mem, hmB,
        Function.update_of_ne (by obtain ⟨_, _⟩ := mem_sigmaAlphabet_iff.mp hb; omega),
        (htail_other 18 (by decide)).trans (hrB_other 18 (by decide))]
      exact hseenA b hb
    · rw [htail_mem, hmB,
        Function.update_of_ne (by obtain ⟨_, _⟩ := mem_sigmaAlphabet_iff.mp hb; omega),
        (htail_other 18 (by decide)).trans (hrB_other 18 (by decide))]
      exact hseenA_le b hb
    · rw [htail_mem, hmB]
      by_cases heq : j = idx + 1
      · subst heq; simp [Function.update_self]
      · rw [Function.update_of_ne (by omega), hmA_pres (2 + n + σ + j) (Or.inr (by omega))]
        exact hout j hj1 (by omega)
  let initIs : List WordRAM.Instr :=
    [.loadConst 6 0, .loadInd 0 6, .loadConst 6 1, .loadInd 2 6,
     .loadConst 4 1, .loadConst 17 0, .loadConst 18 0, .loadConst 19 0,
     .loadConst 15 2, .add 16 15 0, .add 11 16 2]
  have hlen_in : ([n, σ] ++ w).length = n + 2 := by simp [hw_len]
  have hm0 : (WordRAM.initState ([n, σ] ++ w)).mem 0 = n :=
    WordRAM.initState_mem_of_lt (by omega)
  have hm1 : (WordRAM.initState ([n, σ] ++ w)).mem 1 = σ :=
    WordRAM.initState_mem_of_lt (by omega)
  have hmem_zero : ∀ b ∈ sigmaAlphabet σ,
      (WordRAM.initState ([n, σ] ++ w)).mem (2 + n + b) = 0 := fun b hb ↦
    WordRAM.initState_mem_of_le
      (by rw [hlen_in]; have := (mem_sigmaAlphabet_iff.mp hb).1; omega)
  have hinit : ∃ st₁, Executes W P (.block initIs) 11
      (WordRAM.initState ([n, σ] ++ w)) st₁ ∧ Inv n st₁.regs st₁.mem := by
    refine ⟨execState initIs _, executes_block_of_guard initIs _ (by
      dsimp only [initIs]
      simp only [execGuard_nil, execGuard_cons, stepGuard_def, stepState_def,
        Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, hR, hm0, hm1, and_true]
      repeat' constructor <;> omega), ⟨0, Nat.zero_le n, rfl, ?_⟩⟩
    dsimp only [initIs]
    simp only [execState_nil, execState_cons, stepState_def, Function.update_self,
      Function.update_of_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true, List.take_zero,
      archScan_nil, Finset.card_empty, Finset.notMem_empty, hm0, hm1]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      fun i hi ↦ initState_word_mem hw_len hi,
      fun b hb ↦ by rw [hmem_zero b hb]; simp, fun b hb ↦ by rw [hmem_zero b hb]; simp,
      fun j hj1 hj0 ↦ by omega⟩
  obtain ⟨st₁, hrun₁, hinv₁⟩ := hinit
  obtain ⟨st₂, hinv₂, hrun₂⟩ := executes_whileLt (by decide) (by decide) Inv
    (fun regs mem ⟨idx, hidx, hv, hr0, _, _, _, _, _, hr17, _⟩ ↦ by omega) hstep_body n st₁ hinv₁
  rcases hinv₂ with ⟨idx₂, hidx₂, hv₂, hr0₂, _, _, _, _, _, _, hr18₂, _, _, _, _, hout₂⟩
  have htake_all : w.take idx₂ = w := by rw [(by omega : idx₂ = w.length), List.take_length]
  have h18_lt : (archScan σ (w.take idx₂)).1 < W := by
    have h := archScan_fst_le_length σ (w.take idx₂); rw [htake_all] at h ⊢; rw [hw_len] at h; omega
  let st₃ := execState [.loadConst 6 2, .add 6 6 0, .storeInd 6 18] st₂
  have hrun₃ : Executes W P (.block [.loadConst 6 2, .add 6 6 0, .storeInd 6 18]) 3 st₂ st₃ :=
    executes_block_of_guard _ _ (by
      simp only [execGuard_nil, execGuard_cons, stepGuard_def, stepState_def,
        Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, hR, hr0₂, hr18₂, and_true]
      repeat' constructor <;> omega)
  have hm3 : st₃.mem = Function.update st₂.mem (2 + n) (st₂.regs 18) := by
    simp [st₃, hr0₂]
  refine ⟨st₃.mem, (toProgram_outputsWithin (wordInput_lt_W hw (by omega) (by omega))
    (by simp [hw_len]; omega) (by simp; omega)
    (executes_seq hrun₁ (executes_seq hrun₂ hrun₃))).mono_steps (by omega), ?_, ?_⟩
  · simp [hm3, hr18₂, htake_all, archScan_eq_sigmaArchFactorisation hσ hw]
  · intro j hj1 hjn
    rw [hm3, Function.update_of_ne (by omega)]
    exact hout₂ j hj1 (by omega)

/-- **Theorem (`\label{thm:arch}`):** `archFactorisationProgram` computes the arch factorisation
$Arch(w)$ in `22 * n + 16` ($O(n)$) Word-RAM steps, outputting the arch count
`(sigmaArchFactorisation σ hσ w hw).1.length` at `mem[2 + n]` and arch-completion boundary markers
`mem[2 + n + σ + j] = σ ↔ (archScan σ (w.take j)).2 = ∅` for all `1 ≤ j ≤ n`. -/
theorem archFactorisation_wordRAM {n σ : ℕ} (hσ : 1 ≤ σ) {w : List ℕ}
    (hw_len : w.length = n) (hw : IsWordOver σ w) :
    ∃ outMem : ℕ → ℕ,
      archFactorisationProgram.OutputsWithin (max (2 * n + σ + 64) (wordSizeBound n σ))
        ([n, σ] ++ w) (22 * n + 16) outMem ∧
      outMem (2 + n) = (sigmaArchFactorisation σ hσ w hw).1.length ∧
      ∀ j, 1 ≤ j → j ≤ n →
        (outMem (2 + n + σ + j) = σ ↔ (archScan σ (w.take j)).2 = ∅) := by
  obtain ⟨m, hm, h1, hraw⟩ := archScanDelta_outputsWithin hσ hw_len hw
  refine ⟨m, hm, h1, fun j hj1 hjn ↦ ?_⟩
  rw [hraw j hj1 hjn]
  have hlt_σ : (archScan σ (w.take j)).2.card < σ :=
    archScan_card_lt hσ (fun x hx ↦ hw x (List.mem_of_mem_take hx))
  split_ifs with hemp
  · exact ⟨fun _ ↦ hemp, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (Nat.ne_of_lt hlt_σ), fun h ↦ absurd h hemp⟩

/-- **Observation (`\label{obs:alph_and_arches}`):** `archPrefixDeltaProgram` computes
$\Delta(w, A_\ell, i)$ for every arch $\ell$ and $i \in [A_\ell, A_{\ell+1}-1]$ in
`22 * n + 16` ($O(n)$) Word-RAM steps. -/
theorem archPrefixDelta_wordRAM {n σ : ℕ} (hσ : 1 ≤ σ) {w : List ℕ}
    (hw_len : w.length = n) (hw : IsWordOver σ w) :
    ∃ outMem : ℕ → ℕ,
      archPrefixDeltaProgram.OutputsWithin (max (2 * n + σ + 64) (wordSizeBound n σ))
        ([n, σ] ++ w) (22 * n + 16) outMem ∧
      ∀ (a0 j : ℕ), a0 < j → j ≤ n → (archScan σ (w.take a0)).2 = ∅ →
        (∀ t, a0 < t → t < j → (archScan σ (w.take t)).2 ≠ ∅) →
        outMem (2 + n + σ + j) = deltaCount w (a0 + 1) j := by
  obtain ⟨m, hm, _, hraw⟩ := archScanDelta_outputsWithin hσ hw_len hw
  refine ⟨m, hm, fun a0 j ha0 hjn hemp hne ↦ ?_⟩
  rw [hraw j (by omega) hjn, archDelta_eq_deltaCount ha0 (hw_len ▸ hjn) hemp hne]

/-- Word-RAM program computing `deltaCount w 1 j` for every `1 ≤ j ≤ n`
(`\label{lem:alph_counting}`). Input: `[n, σ] ++ w`; outputs at `mem[2 + n + σ + j]`. -/
def prefixDeltaProgram : WordRAM.Program :=
  (Stmt.seq
    (.block [.loadConst 6 0, .loadInd 0 6, .loadConst 6 1, .loadInd 1 6,
      .loadConst 2 0, .loadConst 3 0, .loadConst 5 1, .loadConst 8 1,
      .loadConst 9 2, .add 9 9 0, .loadConst 10 2, .add 1 9 1])
    (.whileLt 2 0
      (.seq (.block [.loadConst 6 2, .add 6 6 2, .loadInd 7 6, .add 6 9 7, .loadInd 7 6])
        (.seq (.ifLt 7 5 (.block [.storeInd 6 5, .add 3 3 8]) (.block []))
          (.block [.add 6 1 8, .add 6 6 2, .storeInd 6 3, .add 2 2 8]))))).toProgram 11

/-- **Lemma (`\label{lem:alph_counting}`):** `prefixDeltaProgram` computes `deltaCount w 1 j` for
all `1 ≤ j ≤ n` in `14 * n + 14` ($O(n)$) Word-RAM steps. -/
theorem prefixDelta_wordRAM {n σ : ℕ} (hσ : 1 ≤ σ) {w : List ℕ}
    (hw_len : w.length = n) (hw : IsWordOver σ w) :
    ∃ outMem : ℕ → ℕ,
      prefixDeltaProgram.OutputsWithin (max (2 * n + σ + 64) (wordSizeBound n σ)) ([n, σ] ++ w)
        (14 * n + 14) outMem ∧
      ∀ j, 1 ≤ j → j ≤ n → outMem (2 + n + σ + j) = deltaCount w 1 j := by
  let P := prefixDeltaProgram
  have hR : P.numRegs = 11 := rfl
  have hW_big : 2 * n + σ + 64 ≤ max (2 * n + σ + 64) (wordSizeBound n σ) := le_max_left _ _
  have hW_nσ : n + σ + 4 ≤ max (2 * n + σ + 64) (wordSizeBound n σ) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  generalize max (2 * n + σ + 64) (wordSizeBound n σ) = W at hW_big hW_nσ ⊢
  let Inv (v : ℕ) (regs mem : ℕ → ℕ) : Prop :=
    ∃ idx ≤ n, n - idx = v ∧
      regs 0 = n ∧ regs 1 = 2 + n + σ ∧ regs 2 = idx ∧ regs 5 = 1 ∧ regs 8 = 1 ∧ regs 9 = 2 + n ∧
      regs 3 = (w.take idx).toFinset.card ∧
      (∀ (i : ℕ) (hi : i < n), mem (2 + i) = w[i]'(by rw [hw_len]; exact hi)) ∧
      (∀ a ∈ sigmaAlphabet σ, mem (2 + n + a) = 1 ↔ a ∈ (w.take idx).toFinset) ∧
      (∀ a ∈ sigmaAlphabet σ, mem (2 + n + a) ≤ 1) ∧
      (∀ j, 1 ≤ j → j ≤ idx → mem (2 + n + σ + j) = deltaCount w 1 j)
  have hstep_body : ∀ v (st : WordRAM.State), Inv (v + 1) st.regs st.mem →
      st.regs 2 < st.regs 0 ∧
      ∃ st', Executes W P
        (.seq (.block [.loadConst 6 2, .add 6 6 2, .loadInd 7 6, .add 6 9 7, .loadInd 7 6])
          (.seq (.ifLt 7 5 (.block [.storeInd 6 5, .add 3 3 8]) (.block []))
            (.block [.add 6 1 8, .add 6 6 2, .storeInd 6 3, .add 2 2 8])))
        12 { st with pc := st.pc + 2 } st' ∧ Inv v st'.regs st'.mem := by
    rintro v st ⟨idx, hidx, hv, hr0, hr1, hr2, hr5, hr8, hr9, hr3, hmw', hseen, hseen_le, hout⟩
    refine ⟨by omega, ?_⟩
    have ha_mem : w[idx]'(by rw [hw_len]; omega) ∈ sigmaAlphabet σ :=
      hw _ (List.getElem_mem (by rw [hw_len]; omega))
    obtain ⟨ha1, haσ⟩ := mem_sigmaAlphabet_iff.mp ha_mem
    have htake_succ : w.take (idx + 1) = w.take idx ++ [w[idx]'(by rw [hw_len]; omega)] :=
      List.take_succ_eq_append_getElem (by rw [hw_len]; omega)
    have hcard_le : (w.take idx).toFinset.card ≤ σ :=
      (Finset.card_le_card fun x hx ↦ hw x (List.mem_of_mem_take (List.mem_toFinset.mp hx)))
        |>.trans_eq (card_sigmaAlphabet σ)
    have hwi := hmw' idx (by omega); have hm_le := hseen_le _ ha_mem
    let stA := execState [.loadConst 6 2, .add 6 6 2, .loadInd 7 6, .add 6 9 7, .loadInd 7 6]
      { st with pc := st.pc + 2 }
    have hpre_exec : Executes W P
        (.block [.loadConst 6 2, .add 6 6 2, .loadInd 7 6, .add 6 9 7, .loadInd 7 6]) 5
        { st with pc := st.pc + 2 } stA :=
      executes_block_of_guard _ _ (by
        simp only [execGuard_nil, execGuard_cons, stepGuard_def, stepState_def,
          Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
          not_false_eq_true, hR, hr2, hr9, hwi, and_true]
        repeat' constructor <;> omega)
    have hrA7 : stA.regs 7 = st.mem (2 + n + w[idx]'(by rw [hw_len]; omega)) := by
      simp [stA, hr2, hr9, hwi]
    have hrA6 : stA.regs 6 = 2 + n + w[idx]'(by rw [hw_len]; omega) := by
      simp [stA, hr2, hr9, hwi]
    have hrA_other : ∀ r, r ≠ 6 ∧ r ≠ 7 → stA.regs r = st.regs r := fun r h ↦ by
      simp [stA, h.1, h.2]
    have hrAmem : stA.mem = st.mem := rfl
    clear_value stA
    obtain ⟨stB, hif, hrB_other, hrB3, hmB⟩ : ∃ stB, Executes W P
        (.ifLt 7 5 (.block [.storeInd 6 5, .add 3 3 8]) (.block [])) 3 stA stB ∧
        (∀ r, r ≠ 3 ∧ r ≠ 6 ∧ r ≠ 7 → stB.regs r = st.regs r) ∧
        stB.regs 3 = (w.take (idx + 1)).toFinset.card ∧
        stB.mem = Function.update st.mem (2 + n + w[idx]'(by rw [hw_len]; omega)) 1 := by
      by_cases h_in : w[idx]'(by rw [hw_len]; omega) ∈ (w.take idx).toFinset
      · have hmem_eq := (hseen _ ha_mem).mpr h_in
        have hto : (w.take (idx + 1)).toFinset = (w.take idx).toFinset := by
          rw [htake_succ, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            Finset.union_eq_left.mpr (Finset.insert_subset_iff.mpr ⟨h_in, Finset.empty_subset _⟩)]
        refine ⟨_, (executes_ifLt_false (by decide) (by decide)
          (by rw [hrA7, hmem_eq, hrA_other 5 (by decide), hr5])
          (executes_block_nil _ _ _)).mono_steps (by omega),
          fun r h ↦ hrA_other r h.2, by simp [hto, hrA_other 3 (by decide), hr3], ?_⟩
        ext addr; simp only [hrAmem, Function.update]; split_ifs with heq
        · simp [heq, hmem_eq]
        · rfl
      · have hmem_zero : st.mem (2 + n + w[idx]'(by rw [hw_len]; omega)) = 0 := by
          have := hseen_le _ ha_mem; have : st.mem (2 + n + w[idx]'(by rw [hw_len]; omega)) ≠ 1 :=
            fun h ↦ h_in ((hseen _ ha_mem).mp h); omega
        have hto : (w.take (idx + 1)).toFinset =
            insert (w[idx]'(by rw [hw_len]; omega)) (w.take idx).toFinset := by
          rw [htake_succ, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            Finset.union_comm]; rfl
        refine ⟨_, executes_ifLt_true (by decide) (by decide)
          (by rw [hrA7, hmem_zero, hrA_other 5 (by decide), hr5]; omega)
          (executes_block_of_guard _ _ (by
            simp only [execGuard_nil, execGuard_cons, stepGuard_def, stepState_def, hR, hrA6,
              hr5, hr3, hr8, hrA_other 5 (by decide), hrA_other 3 (by decide),
              hrA_other 8 (by decide), and_true]
            repeat' constructor <;> omega)),
          fun r h ↦ by
            simp only [execState_nil, execState_cons, stepState_def, Function.update_of_ne h.1]
            exact hrA_other r h.2,
          by simp [hto, Finset.card_insert_of_notMem h_in,
            hrA_other 3 (by decide), hr3, hrA_other 8 (by decide), hr8],
          by simp [hrAmem, hrA6, hr5, hrA_other 5 (by decide)]⟩
    have hcard'_le : stB.regs 3 ≤ σ :=
      hrB3 ▸ (Finset.card_le_card fun x hx ↦ hw x (List.mem_of_mem_take (List.mem_toFinset.mp hx)))
        |>.trans_eq (card_sigmaAlphabet σ)
    let tailIs : List WordRAM.Instr :=
      [.add 6 1 8, .add 6 6 2, .storeInd 6 3, .add 2 2 8]
    have htail : Executes W P (.block tailIs) 4 stB (execState tailIs stB) :=
      executes_block_of_guard tailIs stB (by
        dsimp only [tailIs]
        simp only [execGuard_nil, execGuard_cons, stepGuard_def, stepState_def,
          Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
          not_false_eq_true, hR, hrB_other 1 (by decide), hrB_other 2 (by decide),
          hrB_other 8 (by decide), hrB3, hr1, hr2, hr8, and_true]
        repeat' constructor <;> omega)
    refine ⟨_, Executes.mono_steps (k₁ := 5 + (3 + 4))
      (executes_seq hpre_exec (executes_seq hif htail))
      (by omega), ⟨idx + 1, by omega, by omega, ?_⟩⟩
    have hto_ins : (w.take (idx + 1)).toFinset =
        insert (w[idx]'(by rw [hw_len]; omega)) (w.take idx).toFinset := by
      rw [htake_succ, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
        Finset.union_comm]; rfl
    dsimp only [tailIs]
    simp only [execState_nil, execState_cons, stepState_def, Function.update_self,
      Function.update_of_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
      hrB_other 0 (by decide), hrB_other 1 (by decide), hrB_other 2 (by decide),
      hrB_other 5 (by decide), hrB_other 8 (by decide), hrB_other 9 (by decide),
      hr0, hr1, hr2, hr5, hr8, hr9, hmB, hto_ins]
    refine ⟨trivial, trivial, trivial, trivial, trivial, trivial,
      by rw [← hto_ins]; exact hrB3,
      fun i hi ↦ by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hmw' i hi,
      fun a ha ↦ ?_, fun a ha ↦ ?_, fun j hj1 hjn ↦ ?_⟩
    · obtain ⟨ha1', haσ'⟩ := mem_sigmaAlphabet_iff.mp ha
      rw [Function.update_of_ne (by omega)]
      by_cases heq : a = w[idx]'(by rw [hw_len]; omega)
      · rw [heq]; simp [Function.update_self]
      · rw [Function.update_of_ne (by omega), hseen a ha]
        exact ⟨Finset.mem_insert_of_mem, fun h ↦ (Finset.mem_insert.mp h).resolve_left heq⟩
    · obtain ⟨ha1', haσ'⟩ := mem_sigmaAlphabet_iff.mp ha
      rw [Function.update_of_ne (by omega)]
      by_cases heq : a = w[idx]'(by rw [hw_len]; omega)
      · rw [heq]; simp [Function.update_self]
      · rw [Function.update_of_ne (by omega)]; exact hseen_le a ha
    · by_cases heq : j = idx + 1
      · rw [heq, show 2 + n + σ + 1 + idx = 2 + n + σ + (idx + 1) by omega,
          Function.update_self, hrB3]
        simp only [deltaCount_def, (by omega : idx + 1 + 1 - 1 = idx + 1)]
        by_cases hmem : w[idx]'(by rw [hw_len]; omega) ∈ (w.take idx).toFinset <;> simp
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hout j hj1 (by omega)
  let initIs : List WordRAM.Instr :=
    [.loadConst 6 0, .loadInd 0 6, .loadConst 6 1, .loadInd 1 6,
     .loadConst 2 0, .loadConst 3 0, .loadConst 5 1, .loadConst 8 1,
     .loadConst 9 2, .add 9 9 0, .loadConst 10 2, .add 1 9 1]
  have hlen_in : ([n, σ] ++ w).length = n + 2 := by simp [hw_len]
  have hm0 : (WordRAM.initState ([n, σ] ++ w)).mem 0 = n :=
    WordRAM.initState_mem_of_lt (by omega)
  have hm1 : (WordRAM.initState ([n, σ] ++ w)).mem 1 = σ :=
    WordRAM.initState_mem_of_lt (by omega)
  have hmem_zero : ∀ a ∈ sigmaAlphabet σ,
      (WordRAM.initState ([n, σ] ++ w)).mem (2 + n + a) = 0 := fun a hb ↦
    WordRAM.initState_mem_of_le
      (by rw [hlen_in]; have := (mem_sigmaAlphabet_iff.mp hb).1; omega)
  have hinit : ∃ st₁, Executes W P (.block initIs) 12
      (WordRAM.initState ([n, σ] ++ w)) st₁ ∧ Inv n st₁.regs st₁.mem := by
    refine ⟨execState initIs _, executes_block_of_guard initIs _ (by
      dsimp only [initIs]
      simp only [execGuard_nil, execGuard_cons, stepGuard_def, stepState_def,
        Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, hR, hm0, hm1, and_true]
      repeat' constructor <;> omega), ⟨0, Nat.zero_le n, rfl, ?_⟩⟩
    dsimp only [initIs]
    simp only [execState_nil, execState_cons, stepState_def, Function.update_self,
      Function.update_of_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true, List.take_zero,
      List.toFinset_nil, Finset.card_empty, Finset.notMem_empty, hm0, hm1]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      fun i hi ↦ initState_word_mem hw_len hi, fun a ha ↦ by rw [hmem_zero a ha]; simp,
      fun a ha ↦ by rw [hmem_zero a ha]; simp, fun j hj1 hj0 ↦ by omega⟩
  obtain ⟨st₁, hrun₁, hinv₁⟩ := hinit
  obtain ⟨st₂, hinv₂, hrun₂⟩ := executes_whileLt (by decide) (by decide) Inv
    (fun regs mem ⟨idx, hidx, hv, hr0, _, hr2, _⟩ ↦ by omega) hstep_body n st₁ hinv₁
  rcases hinv₂ with ⟨idx₂, hidx₂, hv₂, _, _, _, _, _, _, _, _, _, _, hout₂⟩
  exact ⟨st₂.mem, (toProgram_outputsWithin (wordInput_lt_W hw (by omega) (by omega))
    (by simp [hw_len]; omega) (by simp; omega)
    (executes_seq hrun₁ hrun₂)).mono_steps (by omega), fun j hj1 hjn ↦ hout₂ j hj1 (by omega)⟩

end Papers.arxiv_2304_04583
