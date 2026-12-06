module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "On the
   Largest Prime factor of the k-generalized Lucas numbers", arXiv:2311.13047,
   https://arxiv.org/abs/2311.13047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13047.Defs
public import Papers.arxiv_2311_13047.SmallKCore

import Mathlib.Tactic

/-!
# Batched 5D LLL Certificate Soundness for Consecutive $k$-Intervals

This module provides a list-based consecutive-interval verifier `checkFiveDBatch` over
`SmallKCore.FiveDCert` and proves its soundness theorem `smallK_range_le_620_of_batch`,
eliminating $n > 620$ uniformly across contiguous ranges of $k$.

## Main declarations

- `Papers.arxiv_2311_13047.checkFiveDBatchAux`,
  `Papers.arxiv_2311_13047.checkFiveDBatch`: computable consecutive-range 5D LLL verifier.
- `Papers.arxiv_2311_13047.smallK_range_le_620_of_batch`: soundness theorem yielding
  $n \le 620$ for every $k \in [k_{\mathrm{lo}}, k_{\mathrm{hi}}]$.
-/

public section

namespace Papers.arxiv_2311_13047

/-- Auxiliary verifier checking consecutive `k` labels and `checkFiveDCert` along a certificate
list starting at `idx`. -/
@[expose] def checkFiveDBatchAux (idx : ℕ) : List FiveDCert → Bool
  | [] => true
  | c :: cs => decide (c.k = idx) && checkFiveDCert c && checkFiveDBatchAux (idx + 1) cs

/-- Computable verifier checking that `certs` covers every integer `k ∈ [kLo, kHi]` consecutively
and passes `checkFiveDCert` on every entry. -/
@[expose] def checkFiveDBatch (kLo kHi : ℕ) (certs : List FiveDCert) : Bool :=
  decide (certs.length = kHi + 1 - kLo) && decide (kLo ≤ kHi) && checkFiveDBatchAux kLo certs

private lemma checkFiveDBatchAux_mem {idx : ℕ} {certs : List FiveDCert}
    (h : checkFiveDBatchAux idx certs = true) {k : ℕ} (hk_lo : idx ≤ k)
    (hk_hi : k < idx + certs.length) :
    ∃ c : FiveDCert, c.k = k ∧ checkFiveDCert c = true := by
  induction certs generalizing idx with
  | nil => simp at hk_hi; omega
  | cons c cs ih =>
    simp only [checkFiveDBatchAux, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hck, hcert⟩, htail⟩
    rcases eq_or_lt_of_le hk_lo with rfl | hgt
    · exact ⟨c, hck, hcert⟩
    · simp only [List.length_cons] at hk_hi
      exact ih htail (by omega) (by omega)

/-- Soundness theorem for a verified consecutive batch of 5D LLL certificates covering
`kLo ≤ k ≤ kHi`: any solution `(k, n)` with `k + 1 ≤ n`, `P(L_n^{(k)}) ≤ 7`, and
`n < 8.5e20 * k^7 * (log k)^3` satisfies `n ≤ 620`. -/
theorem smallK_range_le_620_of_batch (kLo kHi : ℕ) (certs : List FiveDCert)
    (hbatch : checkFiveDBatch kLo kHi certs = true)
    {k n : ℕ} (hk_lo : kLo ≤ k) (hk_hi : k ≤ kHi) (hn : k + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3) : n ≤ 620 := by
  simp only [checkFiveDBatch, Bool.and_eq_true, decide_eq_true_eq] at hbatch
  rcases hbatch with ⟨⟨hlen, _hle⟩, haux⟩
  have hk_lt : k < kLo + certs.length := by omega
  obtain ⟨c, hck, hc⟩ := checkFiveDBatchAux_mem haux hk_lo hk_lt
  subst hck
  exact smallK_le_620_of_fiveDCert c hc hn hp hn_ub

end Papers.arxiv_2311_13047
