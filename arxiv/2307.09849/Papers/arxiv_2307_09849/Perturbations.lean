module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatemeh Zamiri, Ali Ghaffari, Marjan
   Sheibani, "New additive results on *-DMP elements in Banach algebras", arXiv:2307.09849 (v1),
   https://arxiv.org/abs/2307.09849. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09849.PeirceTriangular

import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Orthogonal and Commuting Perturbations of `⋆`-DMP and EP Elements

This module establishes the existential power-sum upper-triangular Peirce and block-matrix `⋆`-DMP
criteria together with the orthogonal and commuting additive perturbation characterizations for
`⋆`-DMP and EP elements from Sections 2 and 3 of Fatemeh Zamiri, Ali Ghaffari, and Marjan
Sheibani, *New additive results on \*-DMP elements in Banach algebras* (`arXiv:2307.09849v1`),
generalized to arbitrary unital `StarRing`s, plus concrete complex matrix non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2307_09849.peirce_upper_pow_sums_eq_zero_of_isStarDMP`,
  `Papers.arxiv_2307_09849.isStarDMP_peirce_upper_exists_pow_sum_iff`,
  `Papers.arxiv_2307_09849.isStarDMP_peirce_upper_corner_exists_pow_sum_iff`,
  `Papers.arxiv_2307_09849.isStarDMP_fromBlocks_upper_exists_pow_sum_iff`,
  `Papers.arxiv_2307_09849.isStarDMP_upperTriangular_fin2_exists_pow_sum_iff`: existential
  power-sum
  `⋆`-DMP characterizations for Peirce triangles, corners, and block/`2 × 2` matrices.
- `Papers.arxiv_2307_09849.isStarDMP_mul_of_comm`,
  `Papers.arxiv_2307_09849.isStarDMP_add_iff_one_add_drazinInverse_mul`,
  `Papers.arxiv_2307_09849.isStarDMP_add_iff_of_comm_perturb`,
  `Papers.arxiv_2307_09849.isStarDMP_add_iff_mul_drazinInverse_of_comm`: commuting product closure
  and
  commuting/spectral-commuting additive `⋆`-DMP perturbation characterizations.
- `Papers.arxiv_2307_09849.drazinSpectralIdempotent_mul_add_pow_of_orth`,
  `Papers.arxiv_2307_09849.isStarDMP_add_iff_of_orth_perturb`,
  `Papers.arxiv_2307_09849.isEP_add_iff_of_orth_perturb`,
  `Papers.arxiv_2307_09849.isEP_add_iff_of_orth_perturb_commutator`: spectral-orthogonal power
  splitting and
  repaired `⋆`-DMP and EP additive perturbation equivalences.
- `Papers.arxiv_2307_09849.comm_perturb_nonvacuity_witness`,
  `Papers.arxiv_2307_09849.orth_perturb_ep_nonvacuity_witness`: concrete `3 × 3` and `2 × 2`
  complex matrix
  non-vacuity witnesses with `[a a^D, b] ≠ 0`.

## Source correspondence

- Section 2 (`main.tex`, lines 95–221): `peirce_upper_pow_sums_eq_zero_of_isStarDMP`,
  `isStarDMP_peirce_upper_exists_pow_sum_iff`, `isStarDMP_peirce_upper_corner_exists_pow_sum_iff`,
  `isStarDMP_fromBlocks_upper_exists_pow_sum_iff`,
  `isStarDMP_upperTriangular_fin2_exists_pow_sum_iff`.
- Section 2 (`main.tex`, lines 225–310): `drazinSpectralIdempotent_mul_add_pow_of_orth`,
  `isStarDMP_add_iff_of_orth_perturb`, `isEP_add_iff_of_orth_perturb`,
  `isEP_add_iff_of_orth_perturb_commutator`.
- Section 3 (`main.tex`, lines 312–430): `isStarDMP_mul_of_comm`,
  `isStarDMP_add_iff_one_add_drazinInverse_mul`, `isStarDMP_add_iff_of_comm_perturb`,
  `isStarDMP_add_iff_mul_drazinInverse_of_comm`.

## Formalization Notes

1. **Existential power-sum criteria (`main.tex`, lines 102, 109)**: printed sums use `d^i` and `a^i`
   whereas the proof (`main.tex`, lines 135, 138) derives `d^{i - 1}` and `a^{i - 1}`, and general
   rings require Drazin invertibility of at least one diagonal block; repaired in
   `isStarDMP_peirce_upper_exists_pow_sum_iff` and its corner/matrix specializations.
2. **Additive perturbation sums (`main.tex`, lines 230–231, 297–298, 357–358, 392)**: alongside the
   `i` versus `i - 1` shift (where `a^0 + b^0 = 2 ≠ 1`), line 392 writes `(a_4 + b_4)^k =
   a^\pi (a^k + b^k)` under `a^\pi a b = a^\pi b a`, omitting binomial cross-terms when `a^\pi a b
   ≠ 0` (`comm_perturb_nonvacuity_witness`). Replacing `a^k + b^k` with `(a + b)^k` (while keeping
   `drazinSpectralIdempotent_mul_add_pow_of_orth` for `k ≥ 1` in the orthogonal case) repairs all
   three statements uniformly.
3. **Redundant `⋆`-hypotheses (`main.tex`, lines 225, 316, 318, 352, 420)**: `a^\pi a^* b = 0`,
   `a^* b = b a^*`, and `a^\pi a^* b = a^\pi b a^*` follow automatically and are omitted.
-/

@[expose] public section

namespace Papers.arxiv_2307_09849

section PeircePowSumHelpers

variable {A : Type*} [Ring A]

private lemma eq_zero_of_drazinInverse_mul_and_spectral_mul {a y : A}
    (h1 : drazinInverse a * y = 0) (h2 : drazinSpectralIdempotent a * y = 0) : y = 0 := by
  calc y = a * (drazinInverse a * y) + drazinSpectralIdempotent a * y := by
        rw [drazinSpectralIdempotent_def, sub_mul, one_mul, mul_assoc, add_sub_cancel]
    _ = 0 := by rw [h1, h2, mul_zero, add_zero]

private lemma eq_zero_of_mul_drazinInverse_and_mul_spectral {y d : A}
    (h1 : y * drazinInverse d = 0) (h2 : y * drazinSpectralIdempotent d = 0) : y = 0 := by
  calc y = (y * drazinInverse d) * d + y * drazinSpectralIdempotent d := by
        rw [drazinSpectralIdempotent_def, mul_sub, mul_one, mul_assoc,
          (commute_drazinInverse d).symm.eq, add_sub_cancel]
    _ = 0 := by rw [h1, h2, zero_mul, add_zero]

private lemma peirce_upper_pow_sum_identities (a b d : A) (m : ℕ) :
    (∑ i ∈ Finset.Icc 1 m, a ^ (m - i) * b * d ^ (i - 1) * drazinSpectralIdempotent d) =
      (∑ i ∈ Finset.Icc 1 m, a ^ (i - 1) * b * d ^ (m - i)) * drazinSpectralIdempotent d ∧
    (∑ i ∈ Finset.Icc 1 m, a ^ (i - 1) * drazinSpectralIdempotent a * b * d ^ (m - i)) =
      drazinSpectralIdempotent a * (∑ i ∈ Finset.Icc 1 m, a ^ (i - 1) * b * d ^ (m - i)) := by
  refine ⟨by rw [peirce_upper_offDiag_sum_symm a b d m, Finset.sum_mul], ?_⟩
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc (drazinSpectralIdempotent a), ← mul_assoc (drazinSpectralIdempotent a),
    ((commute_drazinSpectralIdempotent a).pow_left (i - 1)).symm.eq]

private lemma peirce_proj_abs {p q : A} (x : A) (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) : p * (p * x * q) = p * x * q ∧ (p * x * q) * q = p * x * q :=
  ⟨by rw [← mul_assoc, ← mul_assoc, hp.eq], by rw [mul_assoc, hq.eq]⟩

private lemma peirce_upper_pow_blocks {p x : A} (hp : IsIdempotentElem p)
    (hxp : (1 - p) * x * p = 0) {m : ℕ} (hm : 1 ≤ m) :
    (1 - p) * x ^ m * p = 0 ∧ p * x ^ m * p = (p * x * p) ^ m ∧
      p * x ^ m * (1 - p) = (∑ i ∈ Finset.Icc 1 m,
        (p * x * p) ^ (i - 1) * (p * x * (1 - p)) * ((1 - p) * x * (1 - p)) ^ (m - i)) ∧
      (1 - p) * x ^ m * (1 - p) = ((1 - p) * x * (1 - p)) ^ m := by
  set a := p * x * p; set b := p * x * (1 - p); set d := (1 - p) * x * (1 - p)
  set bm := ∑ i ∈ Finset.Icc 1 m, a ^ (i - 1) * b * d ^ (m - i); have hq := hp.one_sub
  obtain ⟨hpa, hap⟩ : p * a = a ∧ a * p = a := peirce_proj_abs x hp hp
  obtain ⟨hpb, hbq⟩ : p * b = b ∧ b * (1 - p) = b := peirce_proj_abs x hp hq
  obtain ⟨hqd, hdq⟩ : (1 - p) * d = d ∧ d * (1 - p) = d := peirce_proj_abs x hq hq
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  have hp_am : p * a ^ (t + 1) = a ^ (t + 1) := by rw [pow_succ', ← mul_assoc p a, hpa, ← pow_succ']
  have ham_p : a ^ (t + 1) * p = a ^ (t + 1) := by
    rw [pow_succ, mul_assoc (a ^ t) a p, hap, ← pow_succ]
  have hq_dm : (1 - p) * d ^ (t + 1) = d ^ (t + 1) := by
    rw [pow_succ', ← mul_assoc (1 - p) d, hqd, ← pow_succ']
  have hdm_q : d ^ (t + 1) * (1 - p) = d ^ (t + 1) := by
    rw [pow_succ, mul_assoc (d ^ t) d (1 - p), hdq, ← pow_succ]
  have hp_bm : p * bm = bm := by
    simp only [bm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_ne (i - 1) 0 with hi0 | hi0
    · rw [hi0, pow_zero, one_mul, ← mul_assoc p b, hpb]
    · obtain ⟨r, hr⟩ : ∃ r, i - 1 = r + 1 := ⟨i - 2, by omega⟩
      rw [hr, pow_succ' a r, ← mul_assoc p, ← mul_assoc p, ← mul_assoc p a, hpa]
  have hbm_q : bm * (1 - p) = bm := by
    simp only [bm, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_ne (t + 1 - i) 0 with hi0 | hi0
    · rw [hi0, pow_zero, mul_one, mul_assoc _ b (1 - p), hbq]
    · obtain ⟨r, hr⟩ : ∃ r, t + 1 - i = r + 1 := ⟨t - i, by omega⟩
      rw [hr, pow_succ d r, mul_assoc _ (d ^ r * d) (1 - p), mul_assoc (d ^ r) d (1 - p), hdq]
  have hq_am : (1 - p) * a ^ (t + 1) = 0 := by
    rw [← hp_am, ← mul_assoc, hp.one_sub_mul_self, zero_mul]
  have ham_q : a ^ (t + 1) * (1 - p) = 0 := by
    rw [← ham_p, mul_assoc, hp.mul_one_sub_self, mul_zero]
  have hp_dm : p * d ^ (t + 1) = 0 := by rw [← hq_dm, ← mul_assoc, hp.mul_one_sub_self, zero_mul]
  have hdm_p : d ^ (t + 1) * p = 0 := by rw [← hdm_q, mul_assoc, hp.one_sub_mul_self, mul_zero]
  have hq_bm : (1 - p) * bm = 0 := by rw [← hp_bm, ← mul_assoc, hp.one_sub_mul_self, zero_mul]
  have hbm_p : bm * p = 0 := by rw [← hbm_q, mul_assoc, hp.one_sub_mul_self, mul_zero]
  have hpow := peirce_upper_pow hp hxp (Nat.succ_pos t)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hpow, mul_add, mul_add, add_mul, add_mul]
  · rw [hq_am, hq_bm, zero_mul, add_zero, mul_assoc (1 - p) _ p, hdm_p, mul_zero, add_zero]
  · rw [hp_am, ham_p, hp_bm, hbm_p, hp_dm, zero_mul, add_zero, add_zero]
  · rw [hp_am, ham_q, hp_bm, hbm_q, hp_dm, zero_mul, zero_add, add_zero]
  · rw [hq_am, hq_bm, zero_mul, hq_dm, hdm_q, zero_add, zero_add]

private lemma peirce_upper_pow_sum_terms_eq {p x : A} (hp : IsIdempotentElem p)
    (hxp : (1 - p) * x * p = 0) (hc_inv : IsDrazinInvertible (p * x * p))
    (hd_inv : IsDrazinInvertible ((1 - p) * x * (1 - p))) :
    drazinSpectralIdempotent (p * x * p) * (p * x * (1 - p)) =
        drazinSpectralIdempotent x * (p * x * (1 - p)) ∧
      (∀ k₁ k₂ : ℕ, (p * x * p) ^ k₁ * (p * x * (1 - p)) * ((1 - p) * x * (1 - p)) ^ k₂ *
          drazinSpectralIdempotent ((1 - p) * x * (1 - p)) =
        x ^ k₁ * (p * x * (1 - p)) * x ^ k₂ *
          ((1 - p) * drazinSpectralIdempotent ((1 - p) * x * (1 - p)))) ∧
      (∀ k₁ k₂ : ℕ, (p * x * p) ^ k₁ * drazinSpectralIdempotent (p * x * p) * (p * x * (1 - p)) *
          ((1 - p) * x * (1 - p)) ^ k₂ =
        x ^ k₁ * drazinSpectralIdempotent x * (p * x * (1 - p)) * x ^ k₂) := by
  set c := p * x * p; set b₂ := p * x * (1 - p); set d := (1 - p) * x * (1 - p)
  have hq := hp.one_sub; obtain ⟨hpc, hcp⟩ : p * c = c ∧ c * p = c := peirce_proj_abs x hp hp
  obtain ⟨hpb, hbq⟩ : p * b₂ = b₂ ∧ b₂ * (1 - p) = b₂ := peirce_proj_abs x hp hq
  obtain ⟨hqd, hdq⟩ : (1 - p) * d = d ∧ d * (1 - p) = d := peirce_proj_abs x hq hq
  have hxp_eq : x * p = c := by
    calc x * p = (p + (1 - p)) * x * p := by rw [add_sub_cancel, one_mul]
      _ = c := by rw [add_mul, add_mul, hxp, add_zero]
  have hqx_eq : (1 - p) * x = d := by
    calc (1 - p) * x = (1 - p) * x * (p + (1 - p)) := by rw [add_sub_cancel, mul_one]
      _ = d := by rw [mul_add, hxp, zero_add]
  have hxk_p : ∀ k : ℕ, x ^ k * p = c ^ k * p := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc x ^ (k + 1) * p = x ^ k * (p * c) := by rw [pow_succ, mul_assoc, hxp_eq, hpc]
        _ = (c ^ k * p) * c := by rw [← mul_assoc, ih]
        _ = c ^ (k + 1) * p := by rw [mul_assoc, hpc, ← pow_succ, pow_succ, mul_assoc, hcp]
  have hq_xk : ∀ k : ℕ, (1 - p) * x ^ k = (1 - p) * d ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc (1 - p) * x ^ (k + 1) = (d * (1 - p)) * x ^ k := by
            rw [pow_succ', ← mul_assoc, hqx_eq, hdq]
        _ = d * ((1 - p) * d ^ k) := by rw [mul_assoc, ih]
        _ = (1 - p) * d ^ (k + 1) := by
            rw [← mul_assoc, hdq, ← pow_succ', pow_succ', ← mul_assoc, hqd]
  have hcomm_pow : ∀ {e z : A}, e * z = z → z * e = z → ∀ k : ℕ, e * z ^ k = z ^ k * e
    | _, _, _, _, 0 => by simp
    | e, z, hez, hze, k' + 1 => by
      rw [pow_succ' z k', ← mul_assoc e z, hez, ← pow_succ' z k', pow_succ z k',
        mul_assoc (z ^ k') z e, hze, ← pow_succ z k']
  have hp_ck_comm := hcomm_pow hpc hcp; have hq_dk_comm := hcomm_pow hqd hdq
  obtain ⟨h11, _, h21, _, _, _⟩ := peirce_upper_drazin_props_of_diag hp hxp hc_inv hd_inv
  have hdx_p : drazinInverse x * p = drazinInverse c := by
    calc drazinInverse x * p = (p + (1 - p)) * drazinInverse x * p := by
          rw [add_sub_cancel, one_mul]
      _ = drazinInverse c := by rw [add_mul, add_mul, h11, h21, add_zero]
  obtain ⟨hp_dc, hdc_p⟩ : p * drazinInverse c = drazinInverse c ∧
      drazinInverse c * p = drazinInverse c := h11 ▸ peirce_proj_abs (drazinInverse x) hp hp
  have hspec_p : drazinSpectralIdempotent c * p = drazinSpectralIdempotent x * p := by
    rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, sub_mul, sub_mul, one_mul,
      mul_assoc x (drazinInverse x) p, hdx_p, ← hp_dc, ← mul_assoc x p, hxp_eq, hp_dc,
      mul_assoc c (drazinInverse c) p, hdc_p]
  have hspec_b : drazinSpectralIdempotent c * b₂ = drazinSpectralIdempotent x * b₂ := by
    rw [← hpb, ← mul_assoc, hspec_p, mul_assoc]
  refine ⟨hspec_b, fun k₁ k₂ ↦ ?_, fun k₁ k₂ ↦ ?_⟩
  · have hleft : c ^ k₁ * b₂ = x ^ k₁ * b₂ := by
      rw [← hpb, ← mul_assoc (c ^ k₁), ← hxk_p, mul_assoc]
    have hq_dk_q : (1 - p) * d ^ k₂ = (1 - p) * x ^ k₂ * (1 - p) := by
      calc (1 - p) * d ^ k₂ = (1 - p) * ((1 - p) * d ^ k₂) := by rw [← mul_assoc, hq.eq]
        _ = ((1 - p) * d ^ k₂) * (1 - p) := by rw [hq_dk_comm, ← mul_assoc, ← hq_dk_comm]
        _ = (1 - p) * x ^ k₂ * (1 - p) := by rw [← hq_xk]
    calc c ^ k₁ * b₂ * d ^ k₂ * drazinSpectralIdempotent d
        = x ^ k₁ * (b₂ * (1 - p)) * d ^ k₂ * drazinSpectralIdempotent d := by rw [hleft, hbq]
      _ = x ^ k₁ * b₂ * ((1 - p) * d ^ k₂) * drazinSpectralIdempotent d := by simp only [mul_assoc]
      _ = x ^ k₁ * b₂ * ((1 - p) * x ^ k₂ * (1 - p)) * drazinSpectralIdempotent d := by rw [hq_dk_q]
      _ = x ^ k₁ * (b₂ * (1 - p)) * x ^ k₂ * ((1 - p) * drazinSpectralIdempotent d) := by
          simp only [mul_assoc]
      _ = x ^ k₁ * b₂ * x ^ k₂ * ((1 - p) * drazinSpectralIdempotent d) := by rw [hbq]
  · have hlhs : c ^ k₁ * drazinSpectralIdempotent c * p =
        x ^ k₁ * drazinSpectralIdempotent x * p := by
      calc c ^ k₁ * drazinSpectralIdempotent c * p
          = drazinSpectralIdempotent c * (p * c ^ k₁) := by
            rw [((commute_drazinSpectralIdempotent c).pow_left k₁).eq, mul_assoc, ← hp_ck_comm]
        _ = drazinSpectralIdempotent x * (p * c ^ k₁) := by rw [← mul_assoc, hspec_p, mul_assoc]
        _ = x ^ k₁ * drazinSpectralIdempotent x * p := by
            rw [hp_ck_comm, ← hxk_p, ← mul_assoc,
              ((commute_drazinSpectralIdempotent x).pow_left k₁).symm.eq]
    calc c ^ k₁ * drazinSpectralIdempotent c * b₂ * d ^ k₂
        = (c ^ k₁ * drazinSpectralIdempotent c * p) * b₂ * d ^ k₂ := by
          conv_lhs => rw [← hpb]; rw [← mul_assoc (c ^ k₁ * drazinSpectralIdempotent c) p b₂]
      _ = (x ^ k₁ * drazinSpectralIdempotent x * p) * b₂ * d ^ k₂ := by rw [hlhs]
      _ = x ^ k₁ * drazinSpectralIdempotent x * (b₂ * (1 - p)) * d ^ k₂ := by
          rw [mul_assoc (x ^ k₁ * drazinSpectralIdempotent x) p b₂, hpb, hbq]
      _ = x ^ k₁ * drazinSpectralIdempotent x * b₂ * ((1 - p) * d ^ k₂) := by simp only [mul_assoc]
      _ = x ^ k₁ * drazinSpectralIdempotent x * (b₂ * (1 - p)) * x ^ k₂ := by
          rw [← hq_xk]; simp only [mul_assoc]
      _ = x ^ k₁ * drazinSpectralIdempotent x * b₂ * x ^ k₂ := by rw [hbq]

/-- If `drazinSpectralIdempotent a * a * b = 0` and `drazinSpectralIdempotent a * b * a = 0` in a
unital ring `A`, then `drazinSpectralIdempotent a * (a + b) ^ k =
drazinSpectralIdempotent a * (a ^ k + b ^ k)` for every `k ≥ 1`. -/
theorem drazinSpectralIdempotent_mul_add_pow_of_orth {a b : A}
    (h1 : drazinSpectralIdempotent a * a * b = 0)
    (h2 : drazinSpectralIdempotent a * b * a = 0) {k : ℕ} (hk : 1 ≤ k) :
    drazinSpectralIdempotent a * (a + b) ^ k = drazinSpectralIdempotent a * (a ^ k + b ^ k) := by
  set pa := drazinSpectralIdempotent a
  have hpab_pa : pa * b * pa = pa * b := by
    by_cases ha : IsDrazinInvertible a
    · have hc : Commute a (pa * b) := by
        change a * (pa * b) = pa * b * a
        rw [← mul_assoc, (commute_drazinSpectralIdempotent a).eq, h1, h2]
      have hda : pa * b * drazinInverse a = 0 := by
        rw [← (ha.commute_drazinInverse_of_commute hc).eq, ← mul_assoc,
          drazinInverse_mul_drazinSpectralIdempotent, zero_mul]
      have hpa_def : pa = 1 - a * drazinInverse a := drazinSpectralIdempotent_def a
      nth_rw 2 [hpa_def]; rw [mul_sub (pa * b), mul_one,
        show a * drazinInverse a = drazinInverse a * a from (commute_drazinInverse a).eq,
        ← mul_assoc (pa * b), hda, zero_mul, sub_zero]
    · rw [show pa = 1 from drazinSpectralIdempotent_eq_one_of_not_isDrazinInvertible ha, mul_one]
  have hpab_pow_pa : ∀ n : ℕ, pa * b ^ n * pa = pa * b ^ n := fun n ↦ by
    induction n with
    | zero => simp only [pow_zero, mul_one]; exact (isIdempotentElem_drazinSpectralIdempotent a).eq
    | succ n ih =>
      rw [pow_succ b n, ← mul_assoc pa (b ^ n) b, ← ih, mul_assoc (pa * b ^ n) pa b,
        mul_assoc (pa * b ^ n) (pa * b) pa, hpab_pa, ← mul_assoc (pa * b ^ n) pa b, ih,
        mul_assoc, ← pow_succ]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => rw [zero_add, pow_one, pow_one, pow_one]
  | succ m ih =>
    have ha_b : pa * a ^ (m + 1) * b = 0 := by
      rw [pow_succ a m, ← mul_assoc pa (a ^ m) a,
        ((commute_drazinSpectralIdempotent a).pow_left m).symm.eq, mul_assoc (a ^ m) pa a,
        mul_assoc (a ^ m) (pa * a) b, h1, mul_zero]
    have hb_a : pa * b ^ (m + 1) * a = 0 := by
      rw [pow_succ b m, ← mul_assoc pa (b ^ m) b, ← hpab_pow_pa m,
        mul_assoc (pa * b ^ m) pa b, mul_assoc (pa * b ^ m) (pa * b) a, h2, mul_zero]
    rw [pow_succ (a + b) (m + 1), ← mul_assoc pa, ih (Nat.succ_pos m), mul_add pa, add_mul,
      mul_add, mul_add, ha_b, hb_a, add_zero, zero_add, mul_assoc pa (a ^ (m + 1)) a,
      ← pow_succ a (m + 1), mul_assoc pa (b ^ (m + 1)) b, ← pow_succ b (m + 1), ← mul_add]

end PeircePowSumHelpers

section StarRingPerturbations

variable {A : Type*} [Ring A] [StarRing A]

private lemma isEP_pow_of_posDrazinIndex_le {z : A} {m : ℕ} (hz : StarRing.IsStarDMP z)
    (hm : posDrazinIndex z ≤ m) : 1 ≤ m ∧ StarRing.IsEP (z ^ m) := by
  have hz_inv := hz.isDrazinInvertible
  have hm1 : 1 ≤ m := le_trans hz_inv.one_le_posDrazinIndex hm
  have hd := hz_inv.isDrazinInverseOf_posDrazinIndex.mono hm
  have hgrp : IsGroupInvertible (z ^ m) := ⟨drazinInverse z ^ m, hd.1.pow_pow m m,
    (hd.pow m).mul_self, by rw [pow_one, pow_mul_pow_eq_mul_of_commute_of_mul_self hd.1 hd.2.1 hm1,
      hd.1.eq, mul_assoc, ← pow_succ', hd.mul_pow_succ_eq_pow le_rfl]⟩
  exact ⟨hm1, StarRing.isEP_iff_isStarDMP_and_isGroupInvertible.mpr
    ⟨(StarRing.isStarDMP_pow_iff hm1).mpr hz, hgrp⟩⟩

/-- If `(1 - p) * x * p = 0` relative to a star projection `p`, `x` is `⋆`-DMP with at least one
Drazin invertible diagonal Peirce block, and `posDrazinIndex x ≤ m`, then both shifted `m`-th power
off-diagonal sums vanish. -/
theorem peirce_upper_pow_sums_eq_zero_of_isStarDMP {p x : A} (hp : IsStarProjection p)
    (hxp : (1 - p) * x * p = 0) (hx : StarRing.IsStarDMP x)
    (hdiag : IsDrazinInvertible (p * x * p) ∨ IsDrazinInvertible ((1 - p) * x * (1 - p)))
    {m : ℕ} (hm : posDrazinIndex x ≤ m) :
    (∑ i ∈ Finset.Icc 1 m, (p * x * p) ^ (m - i) * (p * x * (1 - p)) *
        ((1 - p) * x * (1 - p)) ^ (i - 1) * drazinSpectralIdempotent ((1 - p) * x * (1 - p))) = 0 ∧
      (∑ i ∈ Finset.Icc 1 m, (p * x * p) ^ (i - 1) * drazinSpectralIdempotent (p * x * p) *
        (p * x * (1 - p)) * ((1 - p) * x * (1 - p)) ^ (m - i)) = 0 := by
  set a := p * x * p; set b := p * x * (1 - p); set d := (1 - p) * x * (1 - p)
  obtain ⟨ha_inv, _⟩ :=
    peirce_upper_diag_isDrazinInvertible_of_or hp.isIdempotentElem hxp hx.isDrazinInvertible hdiag
  obtain ⟨hm1, hxm_ep⟩ := isEP_pow_of_posDrazinIndex_le hx hm
  obtain ⟨hxmp, hp_xm_p, hp_xm_q, hq_xm_q⟩ := peirce_upper_pow_blocks hp.isIdempotentElem hxp hm1
  obtain ⟨_, _, hc1, hc2, hc3⟩ := (isEP_peirce_upper_iff hp hxmp).mp
    ⟨hxm_ep, Or.inl (hp_xm_p.symm ▸ ha_inv.pow m)⟩
  rw [hp_xm_p, hp_xm_q, hq_xm_q] at hc1 hc2 hc3
  have hz2 := eq_zero_of_mul_drazinInverse_and_mul_spectral hc2 hc3
  rw [mul_assoc] at hc1 hc3
  have hz1 := eq_zero_of_drazinInverse_mul_and_spectral_mul hc1 hc3
  rw [drazinSpectralIdempotent_pow hm1] at hz1 hz2
  obtain ⟨hid1, hid2⟩ := peirce_upper_pow_sum_identities a b d m
  exact ⟨hid1.trans hz1, hid2.trans hz2⟩

/-- **Existential power-sum upper-triangular Peirce `⋆`-DMP characterization**: if `p` is a star
projection and `(1 - p) * x * p = 0`, then `x` is `⋆`-DMP with at least one Drazin invertible
diagonal Peirce block iff both `p * x * p` and `(1 - p) * x * (1 - p)` are `⋆`-DMP and both shifted
`m`-th power off-diagonal sums vanish for some `m ≥ max (i(p x p)) (i((1 - p) x (1 - p)))`. -/
theorem isStarDMP_peirce_upper_exists_pow_sum_iff {p x : A} (hp : IsStarProjection p)
    (hxp : (1 - p) * x * p = 0) :
    (StarRing.IsStarDMP x ∧
        (IsDrazinInvertible (p * x * p) ∨ IsDrazinInvertible ((1 - p) * x * (1 - p)))) ↔
      StarRing.IsStarDMP (p * x * p) ∧ StarRing.IsStarDMP ((1 - p) * x * (1 - p)) ∧
        ∃ m : ℕ, max (posDrazinIndex (p * x * p)) (posDrazinIndex ((1 - p) * x * (1 - p))) ≤ m ∧
          (∑ i ∈ Finset.Icc 1 m, (p * x * p) ^ (m - i) * (p * x * (1 - p)) *
            ((1 - p) * x * (1 - p)) ^ (i - 1) *
            drazinSpectralIdempotent ((1 - p) * x * (1 - p)) = 0) ∧
          (∑ i ∈ Finset.Icc 1 m, (p * x * p) ^ (i - 1) * drazinSpectralIdempotent (p * x * p) *
            (p * x * (1 - p)) * ((1 - p) * x * (1 - p)) ^ (m - i) = 0) := by
  set a := p * x * p; set b := p * x * (1 - p); set d := (1 - p) * x * (1 - p)
  refine ⟨fun ⟨hx, hdiag⟩ ↦ ?_, ?_⟩
  · obtain ⟨ha, hd, _, _⟩ := peirce_upper_offDiag_sums_eq_zero_of_isStarDMP hp hxp hx hdiag
    obtain ⟨_, _, _, _, hmax, _⟩ := peirce_upper_drazin_props_of_diag hp.isIdempotentElem hxp
      ha.isDrazinInvertible hd.isDrazinInvertible
    exact ⟨ha, hd, posDrazinIndex x, hmax,
      peirce_upper_pow_sums_eq_zero_of_isStarDMP hp hxp hx hdiag le_rfl⟩
  · rintro ⟨ha, hd, m, hm_max, hsum1, hsum2⟩
    obtain ⟨hm1, ham_ep⟩ := isEP_pow_of_posDrazinIndex_le ha (le_trans (le_max_left _ _) hm_max)
    obtain ⟨_, hdm_ep⟩ := isEP_pow_of_posDrazinIndex_le hd (le_trans (le_max_right _ _) hm_max)
    obtain ⟨hxmp, hp_xm_p, hp_xm_q, hq_xm_q⟩ := peirce_upper_pow_blocks hp.isIdempotentElem hxp hm1
    obtain ⟨hid1, hid2⟩ := peirce_upper_pow_sum_identities a b d m
    rw [hid1] at hsum1; rw [hid2] at hsum2
    have hxm_ep : StarRing.IsEP (x ^ m) :=
      ((isEP_peirce_upper_iff hp hxmp).mpr ⟨hp_xm_p.symm ▸ ham_ep, hq_xm_q.symm ▸ hdm_ep, by
        rw [hp_xm_p, hp_xm_q, hq_xm_q, drazinSpectralIdempotent_pow hm1, mul_assoc, hsum1,
          mul_zero], by
        rw [hp_xm_p, hp_xm_q, hq_xm_q, drazinSpectralIdempotent_pow hm1, hsum2, zero_mul], by
        rw [hp_xm_p, hp_xm_q, hq_xm_q, drazinSpectralIdempotent_pow hm1,
          drazinSpectralIdempotent_pow hm1, hsum2, zero_mul]⟩).1
    exact ⟨(StarRing.isStarDMP_pow_iff hm1).mp hxm_ep.isStarDMP, Or.inl ha.isDrazinInvertible⟩

/-- Corner-ring formulation of `isStarDMP_peirce_upper_exists_pow_sum_iff` inside
`hp.isIdempotentElem.Corner` and `hp.one_sub.isIdempotentElem.Corner`. -/
theorem isStarDMP_peirce_upper_corner_exists_pow_sum_iff {p x : A} (hp : IsStarProjection p)
    (hxp : (1 - p) * x * p = 0) :
    (StarRing.IsStarDMP x ∧ (IsDrazinInvertible (hp.isIdempotentElem.compress x) ∨
        IsDrazinInvertible (hp.one_sub.isIdempotentElem.compress x))) ↔
      StarRing.IsStarDMP (hp.isIdempotentElem.compress x) ∧
        StarRing.IsStarDMP (hp.one_sub.isIdempotentElem.compress x) ∧
        ∃ m : ℕ, max (posDrazinIndex (hp.isIdempotentElem.compress x))
            (posDrazinIndex (hp.one_sub.isIdempotentElem.compress x)) ≤ m ∧
          (∑ i ∈ Finset.Icc 1 m, (hp.isIdempotentElem.compress x).1 ^ (m - i) * (p * x * (1 - p)) *
            (hp.one_sub.isIdempotentElem.compress x).1 ^ (i - 1) *
            (drazinSpectralIdempotent (hp.one_sub.isIdempotentElem.compress x)).1 = 0) ∧
          (∑ i ∈ Finset.Icc 1 m, (hp.isIdempotentElem.compress x).1 ^ (i - 1) *
            (drazinSpectralIdempotent (hp.isIdempotentElem.compress x)).1 * (p * x * (1 - p)) *
            (hp.one_sub.isIdempotentElem.compress x).1 ^ (m - i) = 0) := by
  let _ : StarRing hp.isIdempotentElem.Corner := instStarRingCorner hp
  let _ : StarRing hp.one_sub.isIdempotentElem.Corner := instStarRingCorner hp.one_sub
  set ac := hp.isIdempotentElem.compress x; set dc := hp.one_sub.isIdempotentElem.compress x
  rw [isDrazinInvertible_corner_iff hp ac, isDrazinInvertible_corner_iff hp.one_sub dc,
    isStarDMP_corner_iff hp ac, isStarDMP_corner_iff hp.one_sub dc,
    posDrazinIndex_corner hp ac, posDrazinIndex_corner hp.one_sub dc,
    val_drazinSpectralIdempotent_corner hp ac, val_drazinSpectralIdempotent_corner hp.one_sub dc,
    IsIdempotentElem.val_compress hp.isIdempotentElem x,
    IsIdempotentElem.val_compress hp.one_sub.isIdempotentElem x]
  have hsum1 : ∀ (m : ℕ), ∀ i ∈ Finset.Icc 1 m,
      (p * x * p) ^ (m - i) * (p * x * (1 - p)) * ((1 - p) * x * (1 - p)) ^ (i - 1) *
        ((1 - p) * drazinSpectralIdempotent ((1 - p) * x * (1 - p))) =
      (p * x * p) ^ (m - i) * (p * x * (1 - p)) * ((1 - p) * x * (1 - p)) ^ (i - 1) *
        drazinSpectralIdempotent ((1 - p) * x * (1 - p)) := fun m i _ ↦ by
    rcases eq_or_ne (i - 1) 0 with hi0 | hi0
    · rw [hi0, pow_zero, mul_one, ← mul_assoc _ (1 - p), mul_assoc ((p * x * p) ^ (m - i)),
        mul_assoc (p * x), hp.one_sub.isIdempotentElem.eq]
    · obtain ⟨t, ht⟩ : ∃ t, i - 1 = t + 1 := ⟨i - 2, by omega⟩
      rw [ht, ← mul_assoc _ (1 - p), pow_succ ((1 - p) * x * (1 - p)) t,
        mul_assoc _ (((1 - p) * x * (1 - p)) ^ t * ((1 - p) * x * (1 - p))) (1 - p),
        mul_assoc (((1 - p) * x * (1 - p)) ^ t), mul_assoc ((1 - p) * x),
        hp.one_sub.isIdempotentElem.eq, ← pow_succ]
  have hsum2 : ∀ (m : ℕ), ∀ i ∈ Finset.Icc 1 m,
      (p * x * p) ^ (i - 1) * (p * drazinSpectralIdempotent (p * x * p)) * (p * x * (1 - p)) *
        ((1 - p) * x * (1 - p)) ^ (m - i) =
      (p * x * p) ^ (i - 1) * drazinSpectralIdempotent (p * x * p) * (p * x * (1 - p)) *
        ((1 - p) * x * (1 - p)) ^ (m - i) := fun m i _ ↦ by
    have hp_pa : p * drazinSpectralIdempotent (p * x * p) * p =
        drazinSpectralIdempotent (p * x * p) * p := by
      rw [drazinSpectralIdempotent_def, mul_sub, mul_one, sub_mul, sub_mul, one_mul,
        hp.isIdempotentElem.eq, ← mul_assoc p (p * x * p), ← mul_assoc p (p * x),
        ← mul_assoc p p, hp.isIdempotentElem.eq]
    rw [mul_assoc ((p * x * p) ^ (i - 1)) (p * drazinSpectralIdempotent (p * x * p))
        (p * x * (1 - p)),
      ← mul_assoc (p * drazinSpectralIdempotent (p * x * p)) (p * x) (1 - p),
      ← mul_assoc (p * drazinSpectralIdempotent (p * x * p)) p x, hp_pa,
      mul_assoc (drazinSpectralIdempotent (p * x * p)) p x,
      mul_assoc (drazinSpectralIdempotent (p * x * p)) (p * x) (1 - p),
      ← mul_assoc ((p * x * p) ^ (i - 1))]
  exact (isStarDMP_peirce_upper_exists_pow_sum_iff hp hxp).trans (and_congr_right'
    (and_congr_right' (exists_congr fun m ↦ and_congr_right' (and_congr
      (by rw [Finset.sum_congr rfl (hsum1 m)]) (by rw [Finset.sum_congr rfl (hsum2 m)]))))).symm

private lemma starRingEquiv_drazin_props {R S : Type*} [Ring R] [StarRing R] [Ring S] [StarRing S]
    (e : R ≃⋆+* S) (x : R) :
    (IsDrazinInvertible (e x) ↔ IsDrazinInvertible x) ∧
      posDrazinIndex (e x) = posDrazinIndex x ∧
      drazinSpectralIdempotent (e x) = e (drazinSpectralIdempotent x) := by
  have hinv : IsDrazinInvertible (e x) ↔ IsDrazinInvertible x :=
    isDrazinInvertible_map_iff_of_bijective e.bijective
  refine ⟨hinv, ?_, (map_drazinSpectralIdempotent_of_bijective e.bijective x).symm⟩
  by_cases hx : IsDrazinInvertible x
  · obtain ⟨h1, _, hy⟩ := hx.one_le_and_exists_posDrazinIndex
    obtain ⟨h2, z, hz⟩ := (hinv.mpr hx).one_le_and_exists_posDrazinIndex
    have hz' : IsDrazinInverseOf x (e.symm z) (posDrazinIndex (e x)) := by
      simpa only [StarRingEquiv.symm_apply_apply] using hz.map e.symm
    exact le_antisymm ((hy.map e).posDrazinIndex_le h1) (hz'.posDrazinIndex_le h2)
  · have hex := mt hinv.mp hx
    simp only [posDrazinIndex_def, show ¬ ∃ k, 1 ≤ k ∧ ∃ y, IsDrazinInverseOf (e x) y k from
        fun ⟨_, _, y, hy⟩ ↦ hex ⟨y, _, hy⟩,
      show ¬ ∃ k, 1 ≤ k ∧ ∃ y, IsDrazinInverseOf x y k from fun ⟨_, _, y, hy⟩ ↦ hx ⟨y, _, hy⟩,
      ↓reduceDIte]

private noncomputable def cornerStarRingEquivOfRetr {R S : Type*} [Ring R] [StarRing R]
    [Ring S] [StarRing S] {e : S} (hp : IsStarProjection e) (ι : R → S) (π : S → R)
    (hmem : ∀ r, ι r ∈ Subsemigroup.corner e) (hleft : ∀ r, π (ι r) = r)
    (hright : ∀ y, y ∈ Subsemigroup.corner e → ι (π y) = y)
    (hmul : ∀ x y, ι (x * y) = ι x * ι y) (hadd : ∀ x y, ι (x + y) = ι x + ι y)
    (hstar : ∀ x, ι (star x) = star (ι x)) :
    R ≃⋆+* hp.isIdempotentElem.Corner :=
  let _ : StarRing hp.isIdempotentElem.Corner := instStarRingCorner hp
  let f : R ≃+* hp.isIdempotentElem.Corner :=
    { toFun r := ⟨ι r, hmem r⟩, invFun y := π y.1, left_inv := hleft
      right_inv y := Subtype.ext (hright y.1 y.2)
      map_mul' x y := Subtype.ext (hmul x y), map_add' x y := Subtype.ext (hadd x y) }
  { f with map_star' x := Subtype.ext (by
      change ι (star x) = (star (f x)).1; rw [val_star_corner hp]; exact hstar x) }

/-- **Existential power-sum upper-triangular block matrix `⋆`-DMP characterization**: for finite
index types `m` and `n` and matrices `a : Matrix m m A`, `b : Matrix m n A`, `d : Matrix n n A`
over a unital `StarRing` `A`, `Matrix.fromBlocks a b 0 d` is `⋆`-DMP with at least one Drazin
invertible diagonal block iff both `a` and `d` are `⋆`-DMP and both shifted `k`-th power matrix
sums vanish for some `k ≥ max (posDrazinIndex a) (posDrazinIndex d)`. -/
theorem isStarDMP_fromBlocks_upper_exists_pow_sum_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (a : Matrix m m A) (b : Matrix m n A) (d : Matrix n n A) :
    (StarRing.IsStarDMP (Matrix.fromBlocks a b 0 d) ∧
        (IsDrazinInvertible a ∨ IsDrazinInvertible d)) ↔
      StarRing.IsStarDMP a ∧ StarRing.IsStarDMP d ∧
        ∃ k : ℕ, max (posDrazinIndex a) (posDrazinIndex d) ≤ k ∧
          (∑ i ∈ Finset.Icc 1 k,
            a ^ (k - i) * b * d ^ (i - 1) * drazinSpectralIdempotent d = 0) ∧
          (∑ i ∈ Finset.Icc 1 k,
            a ^ (i - 1) * drazinSpectralIdempotent a * b * d ^ (k - i) = 0) := by
  set p : Matrix (m ⊕ n) (m ⊕ n) A := Matrix.fromBlocks 1 0 0 0
  set X : Matrix (m ⊕ n) (m ⊕ n) A := Matrix.fromBlocks a b 0 d
  have hp : IsStarProjection p := ⟨by change p * p = p; simp [p, Matrix.fromBlocks_multiply],
    isSelfAdjoint_iff.mpr <| by
      change Matrix.conjTranspose p = p; simp [p, Matrix.fromBlocks_conjTranspose]⟩
  have h1p : 1 - p = Matrix.fromBlocks 0 0 0 1 := by
    change (1 : Matrix (m ⊕ n) (m ⊕ n) A) - p = _; rw [← Matrix.fromBlocks_one]
    ext (i | i) (j | j) <;> simp [p, Matrix.fromBlocks]
  let _ : StarRing hp.isIdempotentElem.Corner := instStarRingCorner hp
  let _ : StarRing hp.one_sub.isIdempotentElem.Corner := instStarRingCorner hp.one_sub
  let e₁ := cornerStarRingEquivOfRetr hp (fun M : Matrix m m A ↦ Matrix.fromBlocks M 0 0 0)
    Matrix.toBlocks₁₁ (fun M ↦ (Subsemigroup.mem_corner_iff hp.isIdempotentElem).mpr
      (by simp [p, Matrix.fromBlocks_multiply])) (fun M ↦ Matrix.toBlocks_fromBlocks₁₁ M 0 0 0)
    (fun y hy ↦ by
      obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff hp.isIdempotentElem).mp hy
      rw [← Matrix.fromBlocks_toBlocks y] at h1 h2
      simp only [p, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
        Matrix.mul_one, add_zero, Matrix.fromBlocks_inj] at h1 h2
      conv_rhs => rw [← Matrix.fromBlocks_toBlocks y]; rw [← h2.2.1, ← h1.2.2.1, ← h1.2.2.2])
    (fun M N ↦ by simp [Matrix.fromBlocks_multiply]) (fun M N ↦ by simp [Matrix.fromBlocks_add])
    (fun M ↦ by
      change Matrix.fromBlocks (Matrix.conjTranspose M) 0 0 0 =
        Matrix.conjTranspose (Matrix.fromBlocks M 0 0 0); simp [Matrix.fromBlocks_conjTranspose])
  let e₂ := cornerStarRingEquivOfRetr hp.one_sub
    (fun N : Matrix n n A ↦ Matrix.fromBlocks 0 0 0 N) Matrix.toBlocks₂₂
    (fun N ↦ (Subsemigroup.mem_corner_iff hp.one_sub.isIdempotentElem).mpr
      (by simp [h1p, Matrix.fromBlocks_multiply])) (fun N ↦ Matrix.toBlocks_fromBlocks₂₂ 0 0 0 N)
    (fun y hy ↦ by
      obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff hp.one_sub.isIdempotentElem).mp hy
      rw [← Matrix.fromBlocks_toBlocks y] at h1 h2
      simp only [h1p, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
        Matrix.mul_one, add_zero, zero_add, Matrix.fromBlocks_inj] at h1 h2
      conv_rhs => rw [← Matrix.fromBlocks_toBlocks y]; rw [← h1.1, ← h1.2.1, ← h2.2.2.1])
    (fun M N ↦ by simp [Matrix.fromBlocks_multiply]) (fun M N ↦ by simp [Matrix.fromBlocks_add])
    (fun N ↦ by
      change Matrix.fromBlocks (0 : Matrix m m A) 0 0 (Matrix.conjTranspose N) =
        Matrix.conjTranspose (Matrix.fromBlocks 0 0 0 N); simp [Matrix.fromBlocks_conjTranspose])
  have he₁_val : ∀ M, (e₁ M).1 = Matrix.fromBlocks M 0 0 0 := fun _ ↦ rfl
  have he₂_val : ∀ N, (e₂ N).1 = Matrix.fromBlocks 0 0 0 N := fun _ ↦ rfl
  obtain ⟨ha_inv, ha_ind, ha_sp⟩ := starRingEquiv_drazin_props e₁ a
  obtain ⟨hd_inv, hd_ind, hd_sp⟩ := starRingEquiv_drazin_props e₂ d
  have hiff := isStarDMP_peirce_upper_corner_exists_pow_sum_iff hp
    (show (1 - p) * X * p = 0 by simp [h1p, p, X, Matrix.fromBlocks_multiply])
  rw [show hp.isIdempotentElem.compress X = e₁ a from Subtype.ext <| by
        rw [IsIdempotentElem.val_compress, he₁_val]; simp [p, X, Matrix.fromBlocks_multiply],
    show hp.one_sub.isIdempotentElem.compress X = e₂ d from Subtype.ext <| by
      rw [IsIdempotentElem.val_compress, he₂_val]; simp [h1p, X, Matrix.fromBlocks_multiply],
    ha_inv, hd_inv, e₁.isStarDMP_iff, e₂.isStarDMP_iff, ha_ind, hd_ind, ha_sp, hd_sp,
    show p * X * (1 - p) = Matrix.fromBlocks 0 b 0 0 by
      simp [p, h1p, X, Matrix.fromBlocks_multiply]] at hiff
  have hpow1 : ∀ (M : Matrix m m A) (r : ℕ),
      (e₁ M).1 ^ r = Matrix.fromBlocks (M ^ r) 0 0 (if r = 0 then 1 else 0)
    | _, 0 => by rw [he₁_val]; simp [Matrix.fromBlocks_one]
    | M, r' + 1 => by
      rw [he₁_val]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      simpa using Matrix.fromBlocks_diagonal_pow M (0 : Matrix n n A) (r' + 1)
  have hpow2 : ∀ (N : Matrix n n A) (r : ℕ),
      (e₂ N).1 ^ r = Matrix.fromBlocks (if r = 0 then 1 else 0) 0 0 (N ^ r)
    | _, 0 => by rw [he₂_val]; simp [Matrix.fromBlocks_one]
    | N, r' + 1 => by
      rw [he₂_val]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      simpa using Matrix.fromBlocks_diagonal_pow (0 : Matrix m m A) N (r' + 1)
  have hblock_sum : ∀ (s : Finset ℕ) (f : ℕ → Matrix m n A),
      ((∑ i ∈ s, Matrix.fromBlocks (0 : Matrix m m A) (f i) 0 (0 : Matrix n n A)) = 0) ↔
        (∑ i ∈ s, f i) = 0 := fun s f ↦ by
    have h : (∑ i ∈ s, Matrix.fromBlocks (0 : Matrix m m A) (f i) 0 (0 : Matrix n n A)) =
        Matrix.fromBlocks 0 (∑ i ∈ s, f i) 0 0 := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons i s _ ih => rw [Finset.sum_cons, Finset.sum_cons, ih, Matrix.fromBlocks_add]; simp
    rw [h, ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj]; simp
  refine hiff.trans (and_congr_right' (and_congr_right' (exists_congr fun k ↦
    and_congr_right' (and_congr ?_ ?_)))) <;> rw [← hblock_sum] <;>
    refine eq_iff_eq_cancel_right.mpr (Finset.sum_congr rfl fun i _ ↦ ?_)
  · rw [hpow1 a (k - i), hpow2 d (i - 1), he₂_val]; simp [Matrix.fromBlocks_multiply]
  · rw [hpow1 a (i - 1), he₁_val, hpow2 d (k - i)]; simp [Matrix.fromBlocks_multiply]

/-- **Existential power-sum `2 × 2` upper-triangular matrix `⋆`-DMP characterization**: for
`a, b, d` in a unital `StarRing` `A`, `!![a, b; 0, d]` is `⋆`-DMP with at least one Drazin
invertible diagonal entry iff both `a` and `d` are `⋆`-DMP and both shifted `m`-th power sums
vanish for some `m ≥ max (posDrazinIndex a) (posDrazinIndex d)`. -/
theorem isStarDMP_upperTriangular_fin2_exists_pow_sum_iff (a b d : A) :
    (StarRing.IsStarDMP !![a, b; (0 : A), d] ∧ (IsDrazinInvertible a ∨ IsDrazinInvertible d)) ↔
      StarRing.IsStarDMP a ∧ StarRing.IsStarDMP d ∧
        ∃ m : ℕ, max (posDrazinIndex a) (posDrazinIndex d) ≤ m ∧
          (∑ i ∈ Finset.Icc 1 m, a ^ (m - i) * b * d ^ (i - 1) * drazinSpectralIdempotent d = 0) ∧
          (∑ i ∈ Finset.Icc 1 m,
            a ^ (i - 1) * drazinSpectralIdempotent a * b * d ^ (m - i) = 0) := by
  let σ : Unit ⊕ Unit ≃ Fin 2 :=
    { toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      invFun := Fin.cases (Sum.inl ()) (fun _ ↦ Sum.inr ())
      left_inv x := by rcases x with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl, right_inv i := by fin_cases i <;> rfl }
  let F : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) A ≃⋆+* Matrix (Fin 2) (Fin 2) A :=
    { Matrix.reindexRingEquiv A σ with map_star' _ := by ext i j; rfl }
  let eU : A ≃⋆+* Matrix Unit Unit A :=
    { toFun r := Matrix.of fun _ _ ↦ r, invFun M := M () (), left_inv _ := rfl, map_add' _ _ := rfl
      right_inv M := by ext ⟨⟩ ⟨⟩; rfl, map_star' _ := by ext ⟨⟩ ⟨⟩; rfl
      map_mul' _ _ := by ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply] }
  rw [show !![a, b; (0 : A), d] = F (Matrix.fromBlocks (eU a) (eU b) 0 (eU d)) by
        ext i j; fin_cases i <;> fin_cases j <;> rfl, F.isStarDMP_iff]
  obtain ⟨ha_inv, ha_ind, ha_sp⟩ := starRingEquiv_drazin_props eU a
  obtain ⟨hd_inv, hd_ind, hd_sp⟩ := starRingEquiv_drazin_props eU d
  have hiff := isStarDMP_fromBlocks_upper_exists_pow_sum_iff (eU a) (eU b) (eU d)
  rw [ha_inv, hd_inv, eU.isStarDMP_iff, eU.isStarDMP_iff, ha_ind, hd_ind, ha_sp, hd_sp] at hiff
  have hsum_iff : ∀ (m : ℕ) (g : ℕ → A) (G : ℕ → Matrix Unit Unit A),
      (∀ i ∈ Finset.Icc 1 m, G i = eU (g i)) →
        ((∑ i ∈ Finset.Icc 1 m, G i) = 0 ↔ (∑ i ∈ Finset.Icc 1 m, g i) = 0) := fun m g G hg ↦ by
    rw [Finset.sum_congr rfl hg, ← map_sum, ← map_zero eU]
    exact ⟨fun h ↦ eU.injective h, fun h ↦ congrArg eU h⟩
  exact hiff.trans (and_congr_right' (and_congr_right' (exists_congr fun m ↦
    and_congr_right' (and_congr (hsum_iff m _ _ fun _ _ ↦ by simp only [map_mul, map_pow])
      (hsum_iff m _ _ fun _ _ ↦ by simp only [map_mul, map_pow])))))

/-- If `a` and `b` are commuting `⋆`-DMP elements in a unital `StarRing`, then `a * b` is `⋆`-DMP.
-/
theorem isStarDMP_mul_of_comm {a b : A} (ha : StarRing.IsStarDMP a) (hb : StarRing.IsStarDMP b)
    (hcomm : Commute a b) : StarRing.IsStarDMP (a * b) :=
  ha.mul_of_commute hb hcomm

/-- For commuting `⋆`-DMP elements `a` and `b` in a unital `StarRing`, `a + b` is `⋆`-DMP if and
only if `1 + drazinInverse a * b` is `⋆`-DMP. -/
theorem isStarDMP_add_iff_one_add_drazinInverse_mul {a b : A} (ha : StarRing.IsStarDMP a)
    (hb : StarRing.IsStarDMP b) (hcomm : Commute a b) :
    StarRing.IsStarDMP (a + b) ↔ StarRing.IsStarDMP (1 + drazinInverse a * b) :=
  StarRing.isStarDMP_add_iff_one_add_drazinInverse_mul_of_commute ha hb hcomm

private lemma comm_perturb_peirce_props {a b : A} (ha : StarRing.IsStarDMP a)
    (hb : StarRing.IsStarDMP b) (hab_pi : StarRing.IsStarDMP (drazinSpectralIdempotent a * b))
    (hcomm_pi : drazinSpectralIdempotent a * a * b = drazinSpectralIdempotent a * b * a) :
    let p := a * drazinInverse a
    IsStarProjection p ∧ (1 - p) * b * p = 0 ∧ (1 - p) * (a + b) * p = 0 ∧
      p * (a + b) * p = (a + b) * a * drazinInverse a ∧
      p * (a + b) * (1 - p) = a * drazinInverse a * b - b * (a * drazinInverse a) ∧
      (1 - p) * (a + b) * (1 - p) =
        drazinSpectralIdempotent a * a + drazinSpectralIdempotent a * b ∧
      StarRing.IsStarDMP ((1 - p) * (a + b) * (1 - p)) ∧
      (1 - p) * drazinSpectralIdempotent ((1 - p) * (a + b) * (1 - p)) =
        drazinSpectralIdempotent a * drazinSpectralIdempotent b := by
  set p := a * drazinInverse a; set pa := drazinSpectralIdempotent a
  have hp : IsStarProjection p := ha.isStarProjection_mul_drazinInverse
  have h1p : 1 - p = pa := (drazinSpectralIdempotent_def a).symm
  have hc_ap : Commute a p := (Commute.refl a).mul_right (commute_drazinInverse a)
  have hc_a_pab : Commute a (pa * b) := by
    change a * (pa * b) = pa * b * a
    rw [← mul_assoc, (commute_drazinSpectralIdempotent a).eq, hcomm_pi]
  have hpab_da : pa * b * drazinInverse a = 0 := by
    rw [← (ha.isDrazinInvertible.commute_drazinInverse_of_commute hc_a_pab).eq, ← mul_assoc,
      drazinInverse_mul_drazinSpectralIdempotent, zero_mul]
  have hbp : (1 - p) * b * p = 0 := by
    rw [h1p, show p = drazinInverse a * a from (commute_drazinInverse a).eq,
      ← mul_assoc (pa * b), hpab_da, zero_mul]
  have hap : (1 - p) * a * p = 0 := by
    rw [mul_assoc (1 - p) a p, hc_ap.eq, ← mul_assoc, hp.isIdempotentElem.one_sub_mul_self,
      zero_mul]
  have hxp : (1 - p) * (a + b) * p = 0 := by rw [mul_add, add_mul, hap, hbp, add_zero]
  have hp_bp : p * b * p = b * p := by
    rw [← sub_zero (b * p), ← hbp, sub_mul, one_mul, sub_mul, sub_sub_cancel]
  have hpxp : p * (a + b) * p = (a + b) * a * drazinInverse a := by
    rw [mul_add, add_mul, hc_ap.symm.eq, mul_assoc a p p, hp.isIdempotentElem.eq, hp_bp,
      ← add_mul, ← mul_assoc]
  have hp_aq : p * a * (1 - p) = 0 := by
    rw [hc_ap.symm.eq, mul_assoc, hp.isIdempotentElem.mul_one_sub_self, mul_zero]
  have hpxq : p * (a + b) * (1 - p) = a * drazinInverse a * b - b * (a * drazinInverse a) := by
    rw [mul_add, add_mul, hp_aq, zero_add, mul_sub, mul_one, hp_bp]
  have hqbq : (1 - p) * b * (1 - p) = pa * b := by rw [mul_sub, mul_one, hbp, sub_zero, h1p]
  have hqxq : (1 - p) * (a + b) * (1 - p) = pa * a + pa * b := by
    rw [mul_sub, mul_one, hxp, sub_zero, h1p, mul_add]
  set u := pa * a; set v := pa * b
  have hnil_u : IsNilpotent u := by
    change IsNilpotent (pa * a); rw [(commute_drazinSpectralIdempotent a).symm.eq]
    exact ha.isDrazinInvertible.isNilpotent_mul_drazinSpectralIdempotent
  have hv_pa : v * pa = v := by simpa only [h1p] using hqbq
  have hc_uv : Commute u v := by
    change (pa * a) * (pa * b) = (pa * b) * (pa * a)
    calc (pa * a) * (pa * b) = (pa * pa) * a * b := by
          rw [mul_assoc pa a, ← mul_assoc a pa b, (commute_drazinSpectralIdempotent a).eq]
          simp only [mul_assoc]; rfl
      _ = (pa * b) * (pa * a) := by
          rw [(isIdempotentElem_drazinSpectralIdempotent a).eq, hcomm_pi, ← mul_assoc v pa a, hv_pa]
  have h1_duv : 1 + drazinInverse u * v = 1 := by
    rw [drazinInverse_of_isNilpotent hnil_u, zero_mul, add_zero]
  have hd_dmp : StarRing.IsStarDMP ((1 - p) * (a + b) * (1 - p)) := hqxq ▸
    (isStarDMP_add_iff_one_add_drazinInverse_mul hnil_u.isStarDMP hab_pi hc_uv).mpr
      (h1_duv.symm ▸ StarRing.IsStarDMP.one)
  have hspec_uv : drazinSpectralIdempotent (u + v) = drazinSpectralIdempotent v := by
    rw [drazinSpectralIdempotent_add_of_commute hnil_u.isDrazinInvertible
      hab_pi.isDrazinInvertible (h1_duv.symm ▸ isDrazinInvertible_one) hc_uv,
      drazinInverse_of_isNilpotent hnil_u, mul_zero, zero_mul, zero_add,
      hnil_u.drazinSpectralIdempotent_eq_one, one_mul]
  obtain ⟨hb_p_inv, hb_q_inv⟩ := peirce_upper_diag_isDrazinInvertible_of_or hp.isIdempotentElem hbp
    hb.isDrazinInvertible (Or.inr (hqbq.symm ▸ hab_pi.isDrazinInvertible))
  obtain ⟨_, hb22, hb21, _, _, _⟩ :=
    peirce_upper_drazin_props_of_diag hp.isIdempotentElem hbp hb_p_inv hb_q_inv
  have hpa_db : pa * drazinInverse b = drazinInverse v := by
    calc pa * drazinInverse b = (1 - p) * drazinInverse b * (p + (1 - p)) := by
          rw [add_sub_cancel, mul_one, h1p]
      _ = drazinInverse v := by rw [mul_add, hb21, zero_add, hb22, hqbq]
  have hpa_spec : (1 - p) * drazinSpectralIdempotent ((1 - p) * (a + b) * (1 - p)) =
      pa * drazinSpectralIdempotent b := by
    rw [hqxq, h1p, hspec_uv, drazinSpectralIdempotent_def v, drazinSpectralIdempotent_def b,
      mul_sub, mul_one, mul_sub, mul_one, ← hpa_db, ← mul_assoc pa v,
      show pa * v = v by rw [← mul_assoc, (isIdempotentElem_drazinSpectralIdempotent a).eq],
      ← mul_assoc v pa, hv_pa, mul_assoc pa b]
  exact ⟨hp, hbp, hxp, hpxp, hpxq, hqxq, hd_dmp, hpa_spec⟩

/-- **Repaired commuting-perturbation `⋆`-DMP characterization**: if `a`, `b`, and
`drazinSpectralIdempotent a * b` are `⋆`-DMP in a unital `StarRing` `A` and
`drazinSpectralIdempotent a * a * b = drazinSpectralIdempotent a * b * a`, then `a + b` is `⋆`-DMP
iff `(a + b) * a * drazinInverse a` is `⋆`-DMP and both shifted commutator power sums vanish for
some `m ≥ max (posDrazinIndex a) (posDrazinIndex (a + b))`. -/
theorem isStarDMP_add_iff_of_comm_perturb {a b : A} (ha : StarRing.IsStarDMP a)
    (hb : StarRing.IsStarDMP b) (hab_pi : StarRing.IsStarDMP (drazinSpectralIdempotent a * b))
    (hcomm_pi : drazinSpectralIdempotent a * a * b = drazinSpectralIdempotent a * b * a) :
    StarRing.IsStarDMP (a + b) ↔
      StarRing.IsStarDMP ((a + b) * a * drazinInverse a) ∧
        ∃ m : ℕ, max (posDrazinIndex a) (posDrazinIndex (a + b)) ≤ m ∧
          (∑ i ∈ Finset.Icc 1 m,
            (a + b) ^ (m - i) * (a * drazinInverse a * b - b * (a * drazinInverse a)) *
              (a + b) ^ (i - 1) * drazinSpectralIdempotent a * drazinSpectralIdempotent b = 0) ∧
          (∑ i ∈ Finset.Icc 1 m,
            (a + b) ^ (i - 1) * drazinSpectralIdempotent (a + b) *
              (a * drazinInverse a * b - b * (a * drazinInverse a)) * (a + b) ^ (m - i) = 0) := by
  obtain ⟨hp, _, hxp, hpxp, hpxq, _, hd_dmp, hpa_spec⟩ :=
    comm_perturb_peirce_props ha hb hab_pi hcomm_pi
  set p := a * drazinInverse a
  have hsums_eq (m : ℕ) (hc_i : IsDrazinInvertible (p * (a + b) * p)) :
      (∑ i ∈ Finset.Icc 1 m, (p * (a + b) * p) ^ (m - i) * (p * (a + b) * (1 - p)) *
        ((1 - p) * (a + b) * (1 - p)) ^ (i - 1) *
        drazinSpectralIdempotent ((1 - p) * (a + b) * (1 - p))) =
      (∑ i ∈ Finset.Icc 1 m, (a + b) ^ (m - i) * (p * b - b * p) * (a + b) ^ (i - 1) *
        drazinSpectralIdempotent a * drazinSpectralIdempotent b) ∧
      (∑ i ∈ Finset.Icc 1 m, (p * (a + b) * p) ^ (i - 1) *
        drazinSpectralIdempotent (p * (a + b) * p) * (p * (a + b) * (1 - p)) *
        ((1 - p) * (a + b) * (1 - p)) ^ (m - i)) =
      (∑ i ∈ Finset.Icc 1 m, (a + b) ^ (i - 1) * drazinSpectralIdempotent (a + b) *
        (p * b - b * p) * (a + b) ^ (m - i)) := by
    obtain ⟨_, ht1, ht2⟩ :=
      peirce_upper_pow_sum_terms_eq hp.isIdempotentElem hxp hc_i hd_dmp.isDrazinInvertible
    exact ⟨Finset.sum_congr rfl fun i _ ↦ by rw [ht1, hpa_spec, hpxq]; simp only [mul_assoc],
      Finset.sum_congr rfl fun i _ ↦ by rw [ht2, hpxq]⟩
  refine ⟨fun hab ↦ ?_, ?_⟩
  · have hdiag : IsDrazinInvertible (p * (a + b) * p) ∨
        IsDrazinInvertible ((1 - p) * (a + b) * (1 - p)) := Or.inr hd_dmp.isDrazinInvertible
    obtain ⟨hc_dmp, _, _, _⟩ := peirce_upper_offDiag_sums_eq_zero_of_isStarDMP hp hxp hab hdiag
    set m := max (posDrazinIndex a) (posDrazinIndex (a + b))
    obtain ⟨hs1, hs2⟩ :=
      peirce_upper_pow_sums_eq_zero_of_isStarDMP hp hxp hab hdiag (le_max_right _ _)
    obtain ⟨he1, he2⟩ := hsums_eq m hc_dmp.isDrazinInvertible
    exact ⟨hpxp ▸ hc_dmp, m, le_rfl, he1 ▸ hs1, he2 ▸ hs2⟩
  · rintro ⟨hc_dmp, m, hm_bound, hs1, hs2⟩
    have hc_dmp' : StarRing.IsStarDMP (p * (a + b) * p) := hpxp.symm ▸ hc_dmp
    obtain ⟨_, _, _, _, hmax_le, _⟩ := peirce_upper_drazin_props_of_diag hp.isIdempotentElem hxp
      hc_dmp'.isDrazinInvertible hd_dmp.isDrazinInvertible
    obtain ⟨he1, he2⟩ := hsums_eq m hc_dmp'.isDrazinInvertible
    exact ((isStarDMP_peirce_upper_exists_pow_sum_iff hp hxp).mpr ⟨hc_dmp', hd_dmp, m,
      le_trans hmax_le (le_trans (le_max_right _ _) hm_bound), he1.symm ▸ hs1, he2.symm ▸ hs2⟩).1

/-- If `a` and `b` are commuting `⋆`-DMP elements in a unital `StarRing`, then `a + b` is `⋆`-DMP
if and only if `(a + b) * a * drazinInverse a` is `⋆`-DMP. -/
theorem isStarDMP_add_iff_mul_drazinInverse_of_comm {a b : A} (ha : StarRing.IsStarDMP a)
    (hb : StarRing.IsStarDMP b) (hcomm : Commute a b) :
    StarRing.IsStarDMP (a + b) ↔ StarRing.IsStarDMP ((a + b) * a * drazinInverse a) := by
  have hab_pi : StarRing.IsStarDMP (drazinSpectralIdempotent a * b) :=
    isStarDMP_mul_of_comm ha.isStarProjection_drazinSpectralIdempotent.isStarDMP hb
      (commute_drazinSpectralIdempotent_of_commute hcomm)
  have hcomm_pi : drazinSpectralIdempotent a * a * b = drazinSpectralIdempotent a * b * a := by
    rw [mul_assoc, hcomm.eq, ← mul_assoc]
  have hcomm_ada : a * drazinInverse a * b - b * (a * drazinInverse a) = 0 :=
    sub_eq_zero.mpr (hcomm.mul_left (ha.isDrazinInvertible.commute_drazinInverse_of_commute hcomm))
  rw [isStarDMP_add_iff_of_comm_perturb ha hb hab_pi hcomm_pi]
  refine ⟨fun h ↦ h.1, fun hc ↦ ⟨hc, max (posDrazinIndex a) (posDrazinIndex (a + b)), le_rfl, ?_,
    ?_⟩⟩ <;> simp [hcomm_ada]

/-- **Repaired orthogonal-perturbation `⋆`-DMP characterization**: if `a`, `b`, and
`drazinSpectralIdempotent a * b` are `⋆`-DMP in a unital `StarRing` `A` with
`drazinSpectralIdempotent a * a * b = 0` and `drazinSpectralIdempotent a * b * a = 0`, then
`a + b` is `⋆`-DMP iff `(a + b) * a * drazinInverse a` is `⋆`-DMP and both shifted commutator
power sums vanish for some `m ≥ max (posDrazinIndex a) (posDrazinIndex (a + b))`. -/
theorem isStarDMP_add_iff_of_orth_perturb {a b : A} (ha : StarRing.IsStarDMP a)
    (hb : StarRing.IsStarDMP b) (hab_pi : StarRing.IsStarDMP (drazinSpectralIdempotent a * b))
    (h1 : drazinSpectralIdempotent a * a * b = 0) (h2 : drazinSpectralIdempotent a * b * a = 0) :
    StarRing.IsStarDMP (a + b) ↔ StarRing.IsStarDMP ((a + b) * a * drazinInverse a) ∧
      ∃ m : ℕ, max (posDrazinIndex a) (posDrazinIndex (a + b)) ≤ m ∧
        (∑ i ∈ Finset.Icc 1 m, (a + b) ^ (m - i) *
          (a * drazinInverse a * b - b * (a * drazinInverse a)) * (a + b) ^ (i - 1) *
          drazinSpectralIdempotent a * drazinSpectralIdempotent b = 0) ∧
        (∑ i ∈ Finset.Icc 1 m, (a + b) ^ (i - 1) * drazinSpectralIdempotent (a + b) *
          (a * drazinInverse a * b - b * (a * drazinInverse a)) * (a + b) ^ (m - i) = 0) :=
  isStarDMP_add_iff_of_comm_perturb ha hb hab_pi (h1.trans h2.symm)

private lemma orth_ep_offDiag_mul_spectral_eq_zero {a b : A} (ha : StarRing.IsEP a)
    (hb : StarRing.IsEP b) (hab_pi : StarRing.IsEP (drazinSpectralIdempotent a * b))
    (hba : drazinSpectralIdempotent a * b * a = 0) :
    let p := a * drazinInverse a
    (1 - p) * (a + b) * (1 - p) = drazinSpectralIdempotent a * b ∧
      p * (a + b) * (1 - p) * drazinSpectralIdempotent ((1 - p) * (a + b) * (1 - p)) = 0 := by
  have h1 : drazinSpectralIdempotent a * a * b = 0 := by
    rw [ha.drazinSpectralIdempotent_mul_self.1, zero_mul]
  obtain ⟨hp, hbp, _, _, _, hqxq, _, _⟩ :=
    comm_perturb_peirce_props ha.isStarDMP hb.isStarDMP hab_pi.isStarDMP (h1.trans hba.symm)
  set p := a * drazinInverse a
  have hqxq' : (1 - p) * (a + b) * (1 - p) = drazinSpectralIdempotent a * b := by
    rw [hqxq, ha.drazinSpectralIdempotent_mul_self.1, zero_add]
  have hqbq : (1 - p) * b * (1 - p) = drazinSpectralIdempotent a * b := by
    rw [mul_sub, mul_one, hbp, sub_zero, drazinSpectralIdempotent_def]
  have hpbq_eq : p * (a + b) * (1 - p) = p * b * (1 - p) := by
    rw [mul_add, add_mul, ((Commute.refl a).mul_right (commute_drazinInverse a)).symm.eq,
      mul_assoc, hp.isIdempotentElem.mul_one_sub_self, mul_zero, zero_add]
  obtain ⟨_, _, hcb1, _, hcb3⟩ := (isEP_peirce_upper_iff hp hbp).mp
    ⟨hb, Or.inr (hqbq.symm ▸ hab_pi.isGroupInvertible.isDrazinInvertible)⟩
  refine ⟨hqxq', ?_⟩; rw [hpbq_eq, hqxq']; rw [hqbq] at hcb1 hcb3
  exact eq_zero_of_drazinInverse_mul_and_spectral_mul (by rwa [← mul_assoc]) (by rwa [← mul_assoc])

/-- **Commutator form of the orthogonal-perturbation EP characterization**: if `a`, `b`, and
`drazinSpectralIdempotent a * b` are EP in a unital `StarRing` `A` and
`drazinSpectralIdempotent a * b * a = 0`, then `a + b` is EP iff `(a + b) * a * drazinInverse a`
is EP and `drazinSpectralIdempotent (a + b) * (a * drazinInverse a * b - b * (a * drazinInverse a))
= 0`. -/
theorem isEP_add_iff_of_orth_perturb_commutator {a b : A} (ha : StarRing.IsEP a)
    (hb : StarRing.IsEP b) (hab_pi : StarRing.IsEP (drazinSpectralIdempotent a * b))
    (hba : drazinSpectralIdempotent a * b * a = 0) :
    StarRing.IsEP (a + b) ↔ StarRing.IsEP ((a + b) * a * drazinInverse a) ∧
      drazinSpectralIdempotent (a + b) *
        (a * drazinInverse a * b - b * (a * drazinInverse a)) = 0 := by
  have h1 : drazinSpectralIdempotent a * a * b = 0 := by
    rw [ha.drazinSpectralIdempotent_mul_self.1, zero_mul]
  obtain ⟨hp, _, hxp, hpxp, hpxq, _, _, _⟩ :=
    comm_perturb_peirce_props ha.isStarDMP hb.isStarDMP hab_pi.isStarDMP (h1.trans hba.symm)
  obtain ⟨hqxq', hb2_pd⟩ := orth_ep_offDiag_mul_spectral_eq_zero ha hb hab_pi hba
  set p := a * drazinInverse a
  have hd_i := hqxq'.symm ▸ hab_pi.isGroupInvertible.isDrazinInvertible
  refine ⟨fun hab_ep ↦ ?_, fun ⟨hc_ep, hcomm_z⟩ ↦ ?_⟩
  · obtain ⟨hc_ep, _, _, hc2, hc3⟩ := (isEP_peirce_upper_iff hp hxp).mp ⟨hab_ep, Or.inr hd_i⟩
    obtain ⟨hspec_b, _, _⟩ := peirce_upper_pow_sum_terms_eq hp.isIdempotentElem hxp
      hc_ep.isGroupInvertible.isDrazinInvertible hd_i
    exact ⟨hpxp ▸ hc_ep, hpxq ▸ hspec_b ▸ eq_zero_of_mul_drazinInverse_and_mul_spectral hc2 hc3⟩
  · have hc_ep' : StarRing.IsEP (p * (a + b) * p) := hpxp.symm ▸ hc_ep
    obtain ⟨hspec_b, _, _⟩ := peirce_upper_pow_sum_terms_eq hp.isIdempotentElem hxp
      hc_ep'.isGroupInvertible.isDrazinInvertible hd_i
    have hcb_z : drazinSpectralIdempotent (p * (a + b) * p) * (p * (a + b) * (1 - p)) = 0 := by
      rw [hspec_b, hpxq]; exact hcomm_z
    exact ((isEP_peirce_upper_iff hp hxp).mpr ⟨hc_ep', hqxq'.symm ▸ hab_pi,
      by rw [mul_assoc, hb2_pd, mul_zero], by rw [hcb_z, zero_mul], by rw [hcb_z, zero_mul]⟩).1

/-- **Repaired power-sum orthogonal-perturbation EP characterization**: if `a`, `b`, and
`drazinSpectralIdempotent a * b` are EP in a unital `StarRing` `A` and
`drazinSpectralIdempotent a * b * a = 0`, then `a + b` is EP iff `(a + b) * a * drazinInverse a` is
EP and both shifted commutator power sums vanish for some
`m ≥ max (posDrazinIndex a) (posDrazinIndex (a + b))`. -/
theorem isEP_add_iff_of_orth_perturb {a b : A} (ha : StarRing.IsEP a) (hb : StarRing.IsEP b)
    (hab_pi : StarRing.IsEP (drazinSpectralIdempotent a * b))
    (hba : drazinSpectralIdempotent a * b * a = 0) :
    StarRing.IsEP (a + b) ↔ StarRing.IsEP ((a + b) * a * drazinInverse a) ∧
      ∃ m : ℕ, max (posDrazinIndex a) (posDrazinIndex (a + b)) ≤ m ∧
        (∑ i ∈ Finset.Icc 1 m, (a + b) ^ (m - i) *
          (a * drazinInverse a * b - b * (a * drazinInverse a)) * (a + b) ^ (i - 1) *
          drazinSpectralIdempotent a * drazinSpectralIdempotent b = 0) ∧
        (∑ i ∈ Finset.Icc 1 m, (a + b) ^ (i - 1) * drazinSpectralIdempotent (a + b) *
          (a * drazinInverse a * b - b * (a * drazinInverse a)) * (a + b) ^ (m - i) = 0) := by
  have h1 : drazinSpectralIdempotent a * a * b = 0 := by
    rw [ha.drazinSpectralIdempotent_mul_self.1, zero_mul]
  refine ⟨fun hab_ep ↦ ⟨((isEP_add_iff_of_orth_perturb_commutator ha hb hab_pi hba).mp hab_ep).1,
    ((isStarDMP_add_iff_of_orth_perturb ha.isStarDMP hb.isStarDMP hab_pi.isStarDMP h1 hba).mp
      hab_ep.isStarDMP).2⟩, ?_⟩
  rintro ⟨hc_ep, m, hm_bound, _, hs2⟩
  obtain ⟨hp, _, hxp, hpxp, hpxq, _, _, _⟩ :=
    comm_perturb_peirce_props ha.isStarDMP hb.isStarDMP hab_pi.isStarDMP (h1.trans hba.symm)
  obtain ⟨hqxq', hb2_pd⟩ := orth_ep_offDiag_mul_spectral_eq_zero ha hb hab_pi hba
  set p := a * drazinInverse a
  have hc_ep' : StarRing.IsEP (p * (a + b) * p) := hpxp.symm ▸ hc_ep
  have hd_ep : StarRing.IsEP ((1 - p) * (a + b) * (1 - p)) := hqxq'.symm ▸ hab_pi
  obtain ⟨hspec_b, _, ht2⟩ := peirce_upper_pow_sum_terms_eq hp.isIdempotentElem hxp
    hc_ep'.isGroupInvertible.isDrazinInvertible hd_ep.isGroupInvertible.isDrazinInvertible
  have hs2' : (∑ i ∈ Finset.Icc 1 m,
      (p * (a + b) * p) ^ (i - 1) * drazinSpectralIdempotent (p * (a + b) * p) *
        (p * (a + b) * (1 - p)) * ((1 - p) * (a + b) * (1 - p)) ^ (m - i)) = 0 := by
    rw [← hs2]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [ht2 (i - 1) (m - i), hpxq]
  set c := p * (a + b) * p; set b₂ := p * (a + b) * (1 - p); set d := (1 - p) * (a + b) * (1 - p)
  have hm1 : 1 ≤ m := le_trans ha.isGroupInvertible.isDrazinInvertible.one_le_posDrazinIndex
    (le_trans (le_max_left _ _) hm_bound)
  have hsingle : drazinSpectralIdempotent c * b₂ * d ^ (m - 1) = 0 := by
    have hcoll : (∑ i ∈ Finset.Icc 1 m, c ^ (i - 1) * drazinSpectralIdempotent c * b₂ * d ^ (m - i))
        = drazinSpectralIdempotent c * b₂ * d ^ (m - 1) := by
      rw [Finset.sum_eq_single 1]
      · simp only [Nat.sub_self, pow_zero, one_mul]
      · intro i hi hne
        obtain ⟨t, ht⟩ : ∃ t, i - 1 = t + 1 := ⟨i - 2, by have := (Finset.mem_Icc.mp hi).1; omega⟩
        rw [ht, pow_succ c t, mul_assoc (c ^ t) c, hc_ep'.drazinSpectralIdempotent_mul_self.2,
          mul_zero, zero_mul, zero_mul]
      · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hm1⟩) hnot
    rwa [hcoll] at hs2'
  have hcb_z : drazinSpectralIdempotent c * b₂ = 0 := by
    rcases eq_or_ne (m - 1) 0 with hm0 | hm0
    · simpa only [hm0, pow_zero, mul_one] using hsingle
    · have hd_sq : d * drazinInverse d ^ 2 = drazinInverse d := by
        rw [sq, ← mul_assoc, (commute_drazinInverse d).eq, drazinInverse_mul_self]
      have hmul_dd : drazinSpectralIdempotent c * b₂ * drazinInverse d = 0 := by
        calc drazinSpectralIdempotent c * b₂ * drazinInverse d
            = (drazinSpectralIdempotent c * b₂ * d ^ (m - 1)) * drazinInverse d ^ (m - 1 + 1) := by
              conv_lhs =>
                rw [← pow_mul_pow_succ_eq_of_mul_sq (a := d) (x := drazinInverse d) hd_sq (m - 1)]
              simp only [mul_assoc]
          _ = 0 := by rw [hsingle, zero_mul]
      exact eq_zero_of_mul_drazinInverse_and_mul_spectral hmul_dd
        (by rw [mul_assoc, hb2_pd, mul_zero])
  exact (isEP_add_iff_of_orth_perturb_commutator ha hb hab_pi hba).mpr ⟨hc_ep, by
    rw [← hpxq, ← hspec_b]; exact hcb_z⟩

end StarRingPerturbations

section NonVacuityWitnesses

private lemma isUnit_of_mul_eq_one {R : Type*} [Ring R] {x : R} (y : R)
    (hxy : x * y = 1) (hyx : y * x = 1) : IsUnit x := ⟨⟨x, y, hxy, hyx⟩, rfl⟩

/-- Non-degenerate `3 × 3` complex matrix witness for `isStarDMP_add_iff_of_comm_perturb`:
`a` has positive Drazin index `2` (`⋆`-DMP yet not EP), `drazinSpectralIdempotent a * a * b =
drazinSpectralIdempotent a * b * a ≠ 0`, `[a * drazinInverse a, b] ≠ 0`, and `a + b` is `⋆`-DMP. -/
theorem comm_perturb_nonvacuity_witness :
    let a : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 0, 0]]
    let b : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]]
    StarRing.IsStarDMP a ∧ ¬ StarRing.IsEP a ∧ posDrazinIndex a = 2 ∧
      StarRing.IsStarDMP b ∧ StarRing.IsStarDMP (drazinSpectralIdempotent a * b) ∧
      drazinSpectralIdempotent a * a * b = drazinSpectralIdempotent a * b * a ∧
      drazinSpectralIdempotent a * a * b ≠ 0 ∧
      a * drazinInverse a * b - b * (a * drazinInverse a) ≠ 0 ∧ StarRing.IsStarDMP (a + b) := by
  intro a b; let p₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
  have ⟨ha_sq, hap₀, hp₀a⟩ : a ^ 2 = p₀ ∧ a * p₀ = p₀ ∧ p₀ * a = p₀ := by
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;>
        simp [a, p₀, sq, Matrix.mul_apply, Fin.sum_univ_three], ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [a, p₀, Matrix.mul_apply, Fin.sum_univ_three]
  have hp₀_idem : p₀ * p₀ = p₀ := by
    calc p₀ * p₀ = p₀ * (a * a) := by rw [← ha_sq, sq]
      _ = p₀ := by rw [← mul_assoc, hp₀a, hp₀a]
  have hd_a : IsDrazinInverseOf a p₀ 2 :=
    ⟨hap₀.trans hp₀a.symm, by rw [hp₀a, hp₀_idem], by rw [ha_sq, hp₀_idem, hp₀a]⟩
  have ha_inv : IsDrazinInvertible a := ⟨p₀, 2, hd_a⟩; have hda := hd_a.eq_drazinInverse.symm
  have hp₀_sa : IsSelfAdjoint p₀ :=
    isSelfAdjoint_iff.mpr <| by ext i j; fin_cases i <;> fin_cases j <;> simp [p₀]
  have ha_dmp : StarRing.IsStarDMP a :=
    StarRing.isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint.mpr ⟨ha_inv, by rwa [hda, hap₀]⟩
  have hnot_grp : ¬ IsGroupInvertible a := fun hgrp ↦ by
    have hinner := isInnerInverse_iff.mp hgrp.isInnerInverse_drazinInverse
    rw [hda, hap₀, hp₀a] at hinner; have h12 := congrFun (congrFun hinner 1) 2; simp [a, p₀] at h12
  have hind_a : posDrazinIndex a = 2 := by
    have := hd_a.posDrazinIndex_le (by decide); have := ha_inv.one_le_posDrazinIndex
    have : posDrazinIndex a ≠ 1 := fun h1 ↦ hnot_grp
      (isGroupInvertible_iff_isDrazinInvertible_and_posDrazinIndex_eq_one.mpr ⟨ha_inv, h1⟩)
    omega
  let binv : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, -1, 0], ![0, 1, 0], ![0, 0, 1]]
  have hb_unit : IsUnit b := isUnit_of_mul_eq_one binv
    (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [b, binv, Matrix.mul_apply, Fin.sum_univ_three])
    (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [b, binv, Matrix.mul_apply, Fin.sum_univ_three])
  have hpa_eq := (drazinSpectralIdempotent_def a).trans (by rw [hda, hap₀])
  have hpab_eq : drazinSpectralIdempotent a * b = drazinSpectralIdempotent a := by
    rw [hpa_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [p₀, b, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hcomm_pi : drazinSpectralIdempotent a * a * b = drazinSpectralIdempotent a * b * a := by
    rw [hpab_eq, hpa_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [p₀, a, b, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hne_orth : drazinSpectralIdempotent a * a * b ≠ 0 := fun h0 ↦ by
    rw [hcomm_pi, hpab_eq, hpa_eq] at h0; have h12 := congrFun (congrFun h0 1) 2
    simp [p₀, a, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at h12
  have hne_comm : a * drazinInverse a * b - b * (a * drazinInverse a) ≠ 0 := fun h0 ↦ by
    rw [hda, hap₀] at h0; have h01 := congrFun (congrFun h0 0) 1; simp [p₀, b] at h01
  let abinv : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![(2 : ℂ)⁻¹, -(2 : ℂ)⁻¹, (2 : ℂ)⁻¹], ![0, 1, -1], ![0, 0, 1]]
  have hab_unit : IsUnit (a + b) := isUnit_of_mul_eq_one abinv
    (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [a, b, abinv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [a, b, abinv, Matrix.mul_apply, Fin.sum_univ_three]; norm_num)
  exact ⟨ha_dmp, fun hep ↦ hnot_grp hep.isGroupInvertible, hind_a, hb_unit.isStarDMP,
    hpab_eq.symm ▸ ha_dmp.isStarProjection_drazinSpectralIdempotent.isStarDMP,
    hcomm_pi, hne_orth, hne_comm, hab_unit.isStarDMP⟩

/-- Non-degenerate `2 × 2` complex matrix witness for `isStarDMP_add_iff_of_orth_perturb`,
`isEP_add_iff_of_orth_perturb`, and `isEP_add_iff_of_orth_perturb_commutator` with
`[a * drazinInverse a, b] ≠ 0`. -/
theorem orth_perturb_ep_nonvacuity_witness :
    let a : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 0]]
    let b : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1]]
    StarRing.IsEP a ∧ StarRing.IsEP b ∧ StarRing.IsEP (drazinSpectralIdempotent a * b) ∧
      drazinSpectralIdempotent a * a * b = 0 ∧ drazinSpectralIdempotent a * b * a = 0 ∧
      a * drazinInverse a * b - b * (a * drazinInverse a) ≠ 0 ∧ StarRing.IsEP (a + b) := by
  intro a b
  have ha_idem : IsIdempotentElem a := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, Matrix.mul_apply]
  have ha_proj : IsStarProjection a :=
    ⟨ha_idem, isSelfAdjoint_iff.mpr <| by ext i j; fin_cases i <;> fin_cases j <;> simp [a]⟩
  have hpa_eq := ha_idem.drazinSpectralIdempotent_eq_one_sub
  let binv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, -1], ![0, 1]]
  have hb_unit : IsUnit b := isUnit_of_mul_eq_one binv
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [b, binv, Matrix.mul_apply])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [b, binv, Matrix.mul_apply])
  have hpab_eq : drazinSpectralIdempotent a * b = drazinSpectralIdempotent a := by
    rw [hpa_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [a, b, Matrix.mul_apply, Matrix.one_apply]
  have h1 : drazinSpectralIdempotent a * a * b = 0 := by
    rw [ha_proj.isEP.drazinSpectralIdempotent_mul_self.1, zero_mul]
  have h2 : drazinSpectralIdempotent a * b * a = 0 := by
    rw [hpab_eq, ha_proj.isEP.drazinSpectralIdempotent_mul_self.1]
  have hne_comm : a * drazinInverse a * b - b * (a * drazinInverse a) ≠ 0 := fun h0 ↦ by
    rw [ha_idem.drazinInverse_eq_self, ha_idem.eq] at h0
    have h01 := congrFun (congrFun h0 0) 1; simp [a, b] at h01
  let abinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(2 : ℂ)⁻¹, -(2 : ℂ)⁻¹], ![0, 1]]
  have hab_unit : IsUnit (a + b) := isUnit_of_mul_eq_one abinv
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, abinv, Matrix.mul_apply] <;> norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, abinv, Matrix.mul_apply]; norm_num)
  exact ⟨ha_proj.isEP, hb_unit.isEP, (hpab_eq.trans hpa_eq).symm ▸ ha_proj.one_sub.isEP,
    h1, h2, hne_comm, hab_unit.isEP⟩

end NonVacuityWitnesses

end Papers.arxiv_2307_09849
