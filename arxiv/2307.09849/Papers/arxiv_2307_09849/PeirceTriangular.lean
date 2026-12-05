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

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2307_09849.PeirceCorners
public import Papers.arxiv_2307_09849.PeirceDrazin
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Upper-Triangular Peirce and Block-Matrix `⋆`-DMP and EP Criteria

This module formalizes the Drazin-sum upper-triangular Peirce, star-projection corner, and `2 × 2`
block-matrix `⋆`-DMP and EP characterizations from Lemma 2.2(1)–(2) of Fatemeh Zamiri, Ali
Ghaffari, and Marjan Sheibani, *New additive results on \*-DMP elements in Banach algebras*
(`arXiv:2307.09849v1`), generalized to arbitrary unital `StarRing`s.

## Main declarations

- `Papers.arxiv_2307_09849.peirce_upper_offDiag_sums_eq_zero_of_isStarDMP`,
  `Papers.arxiv_2307_09849.isStarDMP_peirce_upper_iff`,
  `Papers.arxiv_2307_09849.isStarDMP_peirce_upper_corner_iff`,
  `Papers.arxiv_2307_09849.isEP_peirce_upper_iff`,
  `Papers.arxiv_2307_09849.isStarDMP_fromBlocks_upper_iff`,
  `Papers.arxiv_2307_09849.isStarDMP_upperTriangular_fin2_iff`: repaired upper-triangular Peirce,
  corner, and block-matrix `⋆`-DMP and EP criteria.

## Formalization Notes

- **Section 2, upper-triangular matrix and Peirce `⋆`-DMP criteria (`main.tex`, lines 102 and
  108–109)**: (a) the statement prints unshifted exponents `d^i` and `a^i` whereas the proof
  (`main.tex`, lines 135 and 138) derives `d^{i - 1}` and `a^{i - 1}`; (b) in infinite-dimensional
  algebras, Drazin invertibility of `x` requires `IsDrazinInvertible a ∨ IsDrazinInvertible d` to
  force Drazin invertibility of both diagonal blocks (Djordjević–Stanimirović, Theorem 5.1). Both
  are repaired in `isStarDMP_peirce_upper_iff` and its corner/matrix corollaries.
-/

@[expose] public section

namespace Papers.arxiv_2307_09849

section UpperTriangularStarDMPHelpers

variable {A : Type*} [Ring A]

private lemma mem_corner_of_commute_of_mul_self {p : A} (he : IsIdempotentElem p)
    {x y : A} (hpx : p * x = x) (hxp : x * p = x) (hc : Commute x y) (hyxy : y * x * y = y) :
    y ∈ Subsemigroup.corner p := by
  have hy1 : y = x * (y * y) := by rw [← mul_assoc x y y, hc.eq, hyxy]
  have hy2 : y = (y * y) * x := by rw [mul_assoc y y x, ← hc.eq, ← mul_assoc, hyxy]
  exact (Subsemigroup.mem_corner_iff he).mpr
    ⟨by conv_lhs => rw [hy1]; rw [← mul_assoc, hpx, ← hy1],
     by conv_lhs => rw [hy2]; rw [mul_assoc, hxp, ← hy2]⟩

private lemma peirce_upper_decomp {p x : A} (hxp : (1 - p) * x * p = 0) :
    x = p * x * p + p * x * (1 - p) + (1 - p) * x * (1 - p) := by
  have h1 : x = (p + (1 - p)) * x * (p + (1 - p)) := by rw [add_sub_cancel, one_mul, mul_one]
  conv_lhs => rw [h1]; rw [add_mul, mul_add, add_mul, add_mul, hxp]
  abel

private lemma peirce_block_orth {p : A} (hp : IsIdempotentElem p) {u v : A}
    (hup : u * p = u) (hqv : (1 - p) * v = v) : u * v = 0 := by
  rw [← hup, ← hqv, mul_assoc u p, ← mul_assoc p (1 - p) v, hp.mul_one_sub_self, zero_mul, mul_zero]

private lemma peirce_block_orth_swap {p : A} (hp : IsIdempotentElem p) {u v : A}
    (huq : u * (1 - p) = u) (hpv : p * v = v) : u * v = 0 := by
  rw [← huq, ← hpv, mul_assoc u (1 - p), ← mul_assoc (1 - p) p v, hp.one_sub_mul_self, zero_mul,
    mul_zero]

private lemma drazinInverse_peirce_mem {p a : A} (hp : IsIdempotentElem p)
    (hpa : p * a = a) (hap : a * p = a) :
    p * drazinInverse a = drazinInverse a ∧ drazinInverse a * p = drazinInverse a :=
  (Subsemigroup.mem_corner_iff hp).mp (mem_corner_of_commute_of_mul_self hp hpa hap
    (commute_drazinInverse a) (drazinInverse_mul_self a))

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    (∑ n ∈ Finset.Icc 1 k, f n) = ∑ n ∈ Finset.range k, f (n + 1) := by
  refine (Finset.sum_bij (fun n _ ↦ n + 1) (fun n hn ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun m hm ↦ ?_) (fun _ _ ↦ rfl)).symm
  · rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
  · rw [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩

private lemma peirce_upper_offDiag_product {p x : A} (he : IsIdempotentElem p)
    (hxp : (1 - p) * x * p = 0) (ha : IsDrazinInvertible (p * x * p))
    (hd : IsDrazinInvertible ((1 - p) * x * (1 - p))) :
    let a := p * x * p; let b := p * x * (1 - p); let d := (1 - p) * x * (1 - p)
    let s₁ := ∑ n ∈ Finset.Icc 1 (posDrazinIndex d),
      drazinInverse a ^ n * b * d ^ (n - 1) * drazinSpectralIdempotent d
    let s₂ := ∑ n ∈ Finset.Icc 1 (posDrazinIndex a),
      a ^ (n - 1) * drazinSpectralIdempotent a * b * drazinInverse d ^ n
    x * drazinInverse x = a * drazinInverse a + (s₁ + s₂) + d * drazinInverse d ∧
      p * (s₁ + s₂) = s₁ + s₂ ∧ (s₁ + s₂) * (1 - p) = s₁ + s₂ ∧
      a * drazinInverse a * s₁ = s₁ ∧ a * drazinInverse a * s₂ = 0 ∧
      s₁ * (d * drazinInverse d) = 0 ∧ s₂ * (d * drazinInverse d) = s₂ := by
  set a := p * x * p; set b := p * x * (1 - p); set d := (1 - p) * x * (1 - p)
  set z := peirceUpperDrazinOffDiag p x
  set s₁ := ∑ n ∈ Finset.Icc 1 (posDrazinIndex d),
    drazinInverse a ^ n * b * d ^ (n - 1) * drazinSpectralIdempotent d
  set s₂ := ∑ n ∈ Finset.Icc 1 (posDrazinIndex a),
    a ^ (n - 1) * drazinSpectralIdempotent a * b * drazinInverse d ^ n
  have hq := he.one_sub
  have hpa : p * a = a := by rw [← mul_assoc, ← mul_assoc, he.eq]
  have hap : a * p = a := by rw [mul_assoc, he.eq]
  have hpb : p * b = b := by rw [← mul_assoc, ← mul_assoc, he.eq]
  have hbq : b * (1 - p) = b := by rw [mul_assoc, hq.eq]
  have hqd : (1 - p) * d = d := by rw [← mul_assoc, ← mul_assoc, hq.eq]
  have hdq : d * (1 - p) = d := by rw [mul_assoc, hq.eq]
  obtain ⟨hp_da, _⟩ := drazinInverse_peirce_mem he hpa hap
  obtain ⟨hq_dd, hdd_q⟩ := drazinInverse_peirce_mem hq hqd hdq
  obtain ⟨⟨hpz, hzq⟩, hy_draz⟩ := isDrazinInverseOf_peirce_upper_of_diag he hxp ha hd
  have hdx : drazinInverse x = drazinInverse a + z + drazinInverse d :=
    hy_draz.eq_drazinInverse.symm
  have hx_eq : x = a + b + d := peirce_upper_decomp hxp
  have hs₁_range : s₁ = ∑ n ∈ Finset.range (posDrazinIndex d),
      drazinInverse a ^ (n + 1) * b * d ^ n * drazinSpectralIdempotent d := by
    simpa only [s₁, Nat.add_sub_cancel] using sum_Icc_one_eq_sum_range
      (fun n ↦ drazinInverse a ^ n * b * d ^ (n - 1) * drazinSpectralIdempotent d)
      (posDrazinIndex d)
  have hs₂_range : s₂ = ∑ n ∈ Finset.range (posDrazinIndex a),
      a ^ n * drazinSpectralIdempotent a * b * drazinInverse d ^ (n + 1) := by
    simpa only [s₂, Nat.add_sub_cancel] using sum_Icc_one_eq_sum_range
      (fun n ↦ a ^ (n - 1) * drazinSpectralIdempotent a * b * drazinInverse d ^ n)
      (posDrazinIndex a)
  set z₁ := ∑ n ∈ Finset.range (posDrazinIndex d),
    drazinInverse a ^ (n + 2) * b * d ^ n * drazinSpectralIdempotent d
  set z₂ := ∑ n ∈ Finset.range (posDrazinIndex a),
    a ^ n * drazinSpectralIdempotent a * b * drazinInverse d ^ (n + 2)
  have hz_def : z = z₁ + z₂ - drazinInverse a * b * drazinInverse d := rfl
  have haz₁ : a * z₁ = s₁ := by
    rw [hs₁_range]; simp only [z₁, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    have ha_da : a * drazinInverse a ^ (n + 2) = drazinInverse a ^ (n + 1) := by
      rw [show n + 2 = 2 + n by omega, pow_add, ← mul_assoc a, sq (drazinInverse a),
        ← mul_assoc a, (commute_drazinInverse a).eq, drazinInverse_mul_self, ← pow_succ']
    rw [← mul_assoc a, ← mul_assoc a, ← mul_assoc a (drazinInverse a ^ (n + 2)), ha_da]
  have haz₂ : a * z₂ = s₂ - drazinSpectralIdempotent a * b * drazinInverse d := by
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.one_le_iff_ne_zero.mp ha.one_le_posDrazinIndex)
    have ha_nil : a ^ (r' + 1) * drazinSpectralIdempotent a = 0 := by
      have hpow_a := ha.isDrazinInverseOf_posDrazinIndex.2.2; rw [hr'] at hpow_a
      rw [drazinSpectralIdempotent_def, mul_sub, mul_one, (commute_drazinInverse a).eq,
        ← mul_assoc (a ^ (r' + 1)), hpow_a, sub_self]
    have haz₂_sum : a * z₂ = ∑ n ∈ Finset.range r',
        a ^ (n + 1) * drazinSpectralIdempotent a * b * drazinInverse d ^ (n + 2) := by
      simp only [z₂, hr', Finset.sum_range_succ, mul_add]
      rw [show a * (a ^ r' * drazinSpectralIdempotent a * b * drazinInverse d ^ (r' + 2)) = 0 by
          rw [← mul_assoc a, ← mul_assoc a, ← mul_assoc a (a ^ r'), ← pow_succ' a r',
            ha_nil, zero_mul, zero_mul], add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← mul_assoc a, ← mul_assoc a, ← mul_assoc a (a ^ n), ← pow_succ' a n]
    have hs₂_split : s₂ = drazinSpectralIdempotent a * b * drazinInverse d +
        ∑ n ∈ Finset.range r',
          a ^ (n + 1) * drazinSpectralIdempotent a * b * drazinInverse d ^ (n + 2) := by
      rw [hs₂_range, hr', Finset.sum_range_succ']; simp only [pow_zero, one_mul, zero_add, pow_one]
      abel
    rw [haz₂_sum, hs₂_split]; abel
  have hmid_off : a * z + b * drazinInverse d = s₁ + s₂ := by
    rw [hz_def, mul_sub, mul_add, haz₁, haz₂, drazinSpectralIdempotent_def, sub_mul, one_mul,
      sub_mul, ← mul_assoc a (drazinInverse a * b), ← mul_assoc a (drazinInverse a) b]
    abel
  have hx_dx : x * drazinInverse x = a * drazinInverse a + (s₁ + s₂) + d * drazinInverse d := by
    rw [hdx, ← hmid_off]; conv_lhs => rw [hx_eq]
    simp only [add_mul, mul_add]
    rw [peirce_block_orth he hap hq_dd, peirce_block_orth_swap he hbq hp_da,
      peirce_block_orth_swap he hbq hpz, peirce_block_orth_swap he hdq hp_da,
      peirce_block_orth_swap he hdq hpz]; abel
  have hada_s₁ : a * drazinInverse a * s₁ = s₁ := by
    rw [hs₁_range, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← mul_assoc (a * drazinInverse a), ← mul_assoc (a * drazinInverse a),
      ← mul_assoc (a * drazinInverse a) (drazinInverse a ^ (n + 1)), pow_succ' (drazinInverse a) n,
      ← mul_assoc (a * drazinInverse a), (commute_drazinInverse a).eq, drazinInverse_mul_self]
  have hada_s₂ : a * drazinInverse a * s₂ = 0 := by
    rw [hs₂_range, Finset.mul_sum]; refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [← mul_assoc (a * drazinInverse a), ← mul_assoc (a * drazinInverse a),
      (commute_drazinSpectralIdempotent a).pow_left n,
      ← mul_assoc (a * drazinInverse a) (drazinSpectralIdempotent a),
      mul_assoc a (drazinInverse a) (drazinSpectralIdempotent a),
      drazinInverse_mul_drazinSpectralIdempotent, mul_zero, zero_mul, zero_mul, zero_mul]
  have hs₁_ddd : s₁ * (d * drazinInverse d) = 0 := by
    rw [hs₁_range, Finset.sum_mul]; refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [mul_assoc _ (drazinSpectralIdempotent d), ← mul_assoc (drazinSpectralIdempotent d) d,
      (commute_drazinSpectralIdempotent d).symm.eq, mul_assoc d,
      drazinSpectralIdempotent_mul_drazinInverse, mul_zero, mul_zero]
  have hs₂_ddd : s₂ * (d * drazinInverse d) = s₂ := by
    rw [hs₂_range, Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc _ (drazinInverse d ^ (n + 1)), pow_succ (drazinInverse d) n,
      mul_assoc (drazinInverse d ^ n), ← mul_assoc (drazinInverse d) d, drazinInverse_mul_self]
  exact ⟨hx_dx, by rw [← hmid_off, mul_add, ← mul_assoc p a, hpa, ← mul_assoc p b, hpb],
    by rw [← hmid_off, add_mul, mul_assoc a z, hzq, mul_assoc b (drazinInverse d), hdd_q],
    hada_s₁, hada_s₂, hs₁_ddd, hs₂_ddd⟩

end UpperTriangularStarDMPHelpers

section UpperTriangularPeirceStarDMP

variable {A : Type*} [Ring A] [StarRing A]

/-- If `(1 - p) * x * p = 0` relative to a star projection `p`, `x` is `⋆`-DMP, and at least one
diagonal Peirce block is Drazin invertible, then both diagonal Peirce blocks are `⋆`-DMP and the
two repaired off-diagonal sums vanish. -/
theorem peirce_upper_offDiag_sums_eq_zero_of_isStarDMP {p x : A} (hp : IsStarProjection p)
    (hxp : (1 - p) * x * p = 0) (hx : StarRing.IsStarDMP x)
    (hdiag : IsDrazinInvertible (p * x * p) ∨ IsDrazinInvertible ((1 - p) * x * (1 - p))) :
    StarRing.IsStarDMP (p * x * p) ∧
      StarRing.IsStarDMP ((1 - p) * x * (1 - p)) ∧
      (∑ n ∈ Finset.Icc 1 (posDrazinIndex ((1 - p) * x * (1 - p))),
        drazinInverse (p * x * p) ^ n * (p * x * (1 - p)) *
          ((1 - p) * x * (1 - p)) ^ (n - 1) *
          drazinSpectralIdempotent ((1 - p) * x * (1 - p))) = 0 ∧
      (∑ n ∈ Finset.Icc 1 (posDrazinIndex (p * x * p)),
        (p * x * p) ^ (n - 1) * drazinSpectralIdempotent (p * x * p) *
          (p * x * (1 - p)) * drazinInverse ((1 - p) * x * (1 - p)) ^ n) = 0 := by
  set a := p * x * p; set b := p * x * (1 - p); set d := (1 - p) * x * (1 - p)
  have he := hp.isIdempotentElem; have hq := he.one_sub
  have hsp := hp.isSelfAdjoint.star_eq; have hsq := hp.one_sub.isSelfAdjoint.star_eq
  obtain ⟨ha_inv, hd_inv⟩ :=
    peirce_upper_diag_isDrazinInvertible_of_or he hxp hx.isDrazinInvertible hdiag
  obtain ⟨hx_dx, hp_sum, hsum_q, hada_s₁, hada_s₂, hs₁_ddd, hs₂_ddd⟩ :=
    peirce_upper_offDiag_product he hxp ha_inv hd_inv
  set s₁ := ∑ n ∈ Finset.Icc 1 (posDrazinIndex d),
    drazinInverse a ^ n * b * d ^ (n - 1) * drazinSpectralIdempotent d
  set s₂ := ∑ n ∈ Finset.Icc 1 (posDrazinIndex a),
    a ^ (n - 1) * drazinSpectralIdempotent a * b * drazinInverse d ^ n
  have hpa : p * a = a := by rw [← mul_assoc, ← mul_assoc, he.eq]
  have hap : a * p = a := by rw [mul_assoc, he.eq]
  have hqd : (1 - p) * d = d := by rw [← mul_assoc, ← mul_assoc, hq.eq]
  have hdq : d * (1 - p) = d := by rw [mul_assoc, hq.eq]
  obtain ⟨_, hda_p⟩ := drazinInverse_peirce_mem he hpa hap
  obtain ⟨_, hdd_q⟩ := drazinInverse_peirce_mem hq hqd hdq
  have hsa_x := (StarRing.isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint.mp hx).2.star_eq
  have hqa : (1 - p) * (a * drazinInverse a) = 0 := by
    rw [← mul_assoc (1 - p) a, peirce_block_orth_swap he hq.eq hpa, zero_mul]
  have hdp : (d * drazinInverse d) * p = 0 := by
    rw [mul_assoc, peirce_block_orth_swap he hdd_q he.eq, mul_zero]
  have hp_xdx_p : p * (x * drazinInverse x) * p = a * drazinInverse a := by
    rw [hx_dx, mul_add, mul_add, add_mul, add_mul, ← mul_assoc p a, hpa,
      mul_assoc a (drazinInverse a) p, hda_p, mul_assoc p (s₁ + s₂) p,
      peirce_block_orth_swap he hsum_q he.eq, mul_zero, mul_assoc p _ p, hdp, mul_zero,
      add_zero, add_zero]
  have hq_xdx_q : (1 - p) * (x * drazinInverse x) * (1 - p) = d * drazinInverse d := by
    rw [hx_dx, mul_add, mul_add, add_mul, add_mul, hqa, zero_mul,
      peirce_block_orth_swap he hq.eq hp_sum, zero_mul, ← mul_assoc (1 - p) d, hqd,
      mul_assoc d (drazinInverse d) (1 - p), hdd_q, zero_add, zero_add]
  have hp_xdx_q : p * (x * drazinInverse x) * (1 - p) = s₁ + s₂ := by
    rw [hx_dx, mul_add, mul_add, add_mul, add_mul, mul_assoc p (a * drazinInverse a),
      mul_assoc a (drazinInverse a) (1 - p), peirce_block_orth he hda_p hq.eq, mul_zero, mul_zero,
      hp_sum, hsum_q, ← mul_assoc p d, peirce_block_orth he he.eq hqd, zero_mul, zero_mul,
      zero_add, add_zero]
  have hq_xdx_p : (1 - p) * (x * drazinInverse x) * p = 0 := by
    rw [hx_dx, mul_add, mul_add, add_mul, add_mul, hqa, zero_mul,
      peirce_block_orth_swap he hq.eq hp_sum, zero_mul, mul_assoc (1 - p) _ p, hdp, mul_zero,
      add_zero, add_zero]
  have hsum_zero : s₁ + s₂ = 0 := by
    have hst : star (s₁ + s₂) = 0 := by
      rw [← hp_xdx_q, star_mul, star_mul, hsq, hsp, hsa_x, ← mul_assoc, hq_xdx_p]
    simpa only [star_star, star_zero] using congrArg star hst
  have hs₁_z : s₁ = 0 := by
    have h := congrArg (p * x * p * drazinInverse (p * x * p) * ·) hsum_zero
    rwa [mul_add, hada_s₁, hada_s₂, add_zero, mul_zero] at h
  have hs₂_z : s₂ = 0 := by
    have h := congrArg (· * ((1 - p) * x * (1 - p) * drazinInverse ((1 - p) * x * (1 - p))))
      hsum_zero
    rwa [add_mul, hs₁_ddd, hs₂_ddd, zero_add, zero_mul] at h
  exact ⟨StarRing.isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint.mpr ⟨ha_inv,
      isSelfAdjoint_iff.mpr (by rw [← hp_xdx_p, star_mul, star_mul, hsp, hsa_x, ← mul_assoc])⟩,
    StarRing.isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint.mpr ⟨hd_inv,
      isSelfAdjoint_iff.mpr (by rw [← hq_xdx_q, star_mul, star_mul, hsq, hsa_x, ← mul_assoc])⟩,
    hs₁_z, hs₂_z⟩

/-- **Repaired upper-triangular Peirce `⋆`-DMP characterization**: if `p` is a star projection in a
unital `StarRing` `A` and `(1 - p) * x * p = 0`, then `x` is `⋆`-DMP with at least one Drazin
invertible diagonal Peirce block iff both diagonal Peirce blocks `p * x * p` and
`(1 - p) * x * (1 - p)` are `⋆`-DMP and the two shifted off-diagonal sums vanish. -/
theorem isStarDMP_peirce_upper_iff {p x : A} (hp : IsStarProjection p)
    (hxp : (1 - p) * x * p = 0) :
    (StarRing.IsStarDMP x ∧
        (IsDrazinInvertible (p * x * p) ∨ IsDrazinInvertible ((1 - p) * x * (1 - p)))) ↔
      StarRing.IsStarDMP (p * x * p) ∧ StarRing.IsStarDMP ((1 - p) * x * (1 - p)) ∧
        (∑ n ∈ Finset.Icc 1 (posDrazinIndex ((1 - p) * x * (1 - p))),
          drazinInverse (p * x * p) ^ n * (p * x * (1 - p)) *
            ((1 - p) * x * (1 - p)) ^ (n - 1) *
            drazinSpectralIdempotent ((1 - p) * x * (1 - p))) = 0 ∧
        (∑ n ∈ Finset.Icc 1 (posDrazinIndex (p * x * p)),
          (p * x * p) ^ (n - 1) * drazinSpectralIdempotent (p * x * p) *
            (p * x * (1 - p)) * drazinInverse ((1 - p) * x * (1 - p)) ^ n) = 0 := by
  refine ⟨fun ⟨hx, hdiag⟩ ↦ peirce_upper_offDiag_sums_eq_zero_of_isStarDMP hp hxp hx hdiag, ?_⟩
  rintro ⟨ha, hd, hs₁, hs₂⟩; have he := hp.isIdempotentElem
  obtain ⟨hx_dx, _, _, _, _, _, _⟩ :=
    peirce_upper_offDiag_product he hxp ha.isDrazinInvertible hd.isDrazinInvertible
  rw [hs₁, hs₂, add_zero, add_zero] at hx_dx
  exact ⟨StarRing.isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint.mpr
    ⟨isDrazinInvertible_peirce_upper_of_diag he hxp ha.isDrazinInvertible hd.isDrazinInvertible,
      hx_dx ▸ (StarRing.isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint.mp ha).2.add
        (StarRing.isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint.mp hd).2⟩,
    Or.inl ha.isDrazinInvertible⟩

/-- Corner-ring formulation of `isStarDMP_peirce_upper_iff`, expressing the diagonal conditions
intrinsically inside `hp.isIdempotentElem.Corner` and `hp.one_sub.isIdempotentElem.Corner`. -/
theorem isStarDMP_peirce_upper_corner_iff {p x : A} (hp : IsStarProjection p)
    (hxp : (1 - p) * x * p = 0) :
    (StarRing.IsStarDMP x ∧
        (IsDrazinInvertible (hp.isIdempotentElem.compress x) ∨
          IsDrazinInvertible (hp.one_sub.isIdempotentElem.compress x))) ↔
      StarRing.IsStarDMP (hp.isIdempotentElem.compress x) ∧
        StarRing.IsStarDMP (hp.one_sub.isIdempotentElem.compress x) ∧
        (∑ n ∈ Finset.Icc 1 (posDrazinIndex (hp.one_sub.isIdempotentElem.compress x)),
          (drazinInverse (hp.isIdempotentElem.compress x)).1 ^ n * (p * x * (1 - p)) *
            (hp.one_sub.isIdempotentElem.compress x).1 ^ (n - 1) *
            (drazinSpectralIdempotent (hp.one_sub.isIdempotentElem.compress x)).1) = 0 ∧
        (∑ n ∈ Finset.Icc 1 (posDrazinIndex (hp.isIdempotentElem.compress x)),
          (hp.isIdempotentElem.compress x).1 ^ (n - 1) *
            (drazinSpectralIdempotent (hp.isIdempotentElem.compress x)).1 * (p * x * (1 - p)) *
            (drazinInverse (hp.one_sub.isIdempotentElem.compress x)).1 ^ n) = 0 := by
  let _ : StarRing hp.isIdempotentElem.Corner := instStarRingCorner hp
  let _ : StarRing hp.one_sub.isIdempotentElem.Corner := instStarRingCorner hp.one_sub
  set ac := hp.isIdempotentElem.compress x; set dc := hp.one_sub.isIdempotentElem.compress x
  rw [isDrazinInvertible_corner_iff hp ac, isDrazinInvertible_corner_iff hp.one_sub dc,
    isStarDMP_corner_iff hp ac, isStarDMP_corner_iff hp.one_sub dc,
    posDrazinIndex_corner hp ac, posDrazinIndex_corner hp.one_sub dc,
    val_drazinInverse_corner hp ac, val_drazinInverse_corner hp.one_sub dc,
    val_drazinSpectralIdempotent_corner hp ac, val_drazinSpectralIdempotent_corner hp.one_sub dc,
    IsIdempotentElem.val_compress hp.isIdempotentElem x,
    IsIdempotentElem.val_compress hp.one_sub.isIdempotentElem x]
  have hsum1 : ∀ n ∈ Finset.Icc 1 (posDrazinIndex ((1 - p) * x * (1 - p))),
      drazinInverse (p * x * p) ^ n * (p * x * (1 - p)) * ((1 - p) * x * (1 - p)) ^ (n - 1) *
        ((1 - p) * drazinSpectralIdempotent ((1 - p) * x * (1 - p))) =
      drazinInverse (p * x * p) ^ n * (p * x * (1 - p)) * ((1 - p) * x * (1 - p)) ^ (n - 1) *
        drazinSpectralIdempotent ((1 - p) * x * (1 - p)) := fun n _ ↦ by
    rcases n with _ | _ | m'
    · simp only [Nat.zero_sub, pow_zero, mul_one, one_mul]
      rw [← mul_assoc (p * x * (1 - p)) (1 - p), mul_assoc (p * x), hp.one_sub.isIdempotentElem.eq]
    · simp only [Nat.sub_self, pow_zero, mul_one, zero_add, pow_one]
      rw [← mul_assoc _ (1 - p), mul_assoc (drazinInverse (p * x * p)), mul_assoc (p * x),
        hp.one_sub.isIdempotentElem.eq]
    · simp only [Nat.add_sub_cancel]; rw [← mul_assoc _ (1 - p),
        pow_succ ((1 - p) * x * (1 - p)) m',
        mul_assoc _ (((1 - p) * x * (1 - p)) ^ m' * ((1 - p) * x * (1 - p))) (1 - p),
        mul_assoc (((1 - p) * x * (1 - p)) ^ m'), mul_assoc ((1 - p) * x),
        hp.one_sub.isIdempotentElem.eq, ← pow_succ]
  have hsum2 : ∀ n ∈ Finset.Icc 1 (posDrazinIndex (p * x * p)),
      (p * x * p) ^ (n - 1) * (p * drazinSpectralIdempotent (p * x * p)) * (p * x * (1 - p)) *
        drazinInverse ((1 - p) * x * (1 - p)) ^ n =
      (p * x * p) ^ (n - 1) * drazinSpectralIdempotent (p * x * p) * (p * x * (1 - p)) *
        drazinInverse ((1 - p) * x * (1 - p)) ^ n := fun n _ ↦ by
    have hp_pa : p * drazinSpectralIdempotent (p * x * p) * p =
        drazinSpectralIdempotent (p * x * p) * p := by
      rw [drazinSpectralIdempotent_def, mul_sub, mul_one, sub_mul, sub_mul, one_mul,
        hp.isIdempotentElem.eq, ← mul_assoc p (p * x * p), ← mul_assoc p (p * x),
        ← mul_assoc p p, hp.isIdempotentElem.eq]
    rw [mul_assoc ((p * x * p) ^ (n - 1)) (p * drazinSpectralIdempotent (p * x * p))
        (p * x * (1 - p)),
      ← mul_assoc (p * drazinSpectralIdempotent (p * x * p)) (p * x) (1 - p),
      ← mul_assoc (p * drazinSpectralIdempotent (p * x * p)) p x, hp_pa,
      mul_assoc (drazinSpectralIdempotent (p * x * p)) p x,
      mul_assoc (drazinSpectralIdempotent (p * x * p)) (p * x) (1 - p),
      ← mul_assoc ((p * x * p) ^ (n - 1))]
  rw [Finset.sum_congr rfl hsum1, Finset.sum_congr rfl hsum2]
  exact isStarDMP_peirce_upper_iff hp hxp

/-- **Upper-triangular Peirce EP characterization**: if `p` is a star projection in a unital
`StarRing` `A` and `(1 - p) * x * p = 0`, then `x` is EP with at least one Drazin invertible
diagonal Peirce block iff both `p * x * p` and `(1 - p) * x * (1 - p)` are EP and the three
off-diagonal products `a^D b p_d`, `p_a b d^D`, and `p_a b p_d` vanish. -/
theorem isEP_peirce_upper_iff {p x : A} (hp : IsStarProjection p)
    (hxp : (1 - p) * x * p = 0) :
    (StarRing.IsEP x ∧
        (IsDrazinInvertible (p * x * p) ∨ IsDrazinInvertible ((1 - p) * x * (1 - p)))) ↔
      StarRing.IsEP (p * x * p) ∧ StarRing.IsEP ((1 - p) * x * (1 - p)) ∧
        drazinInverse (p * x * p) * (p * x * (1 - p)) *
          drazinSpectralIdempotent ((1 - p) * x * (1 - p)) = 0 ∧
        drazinSpectralIdempotent (p * x * p) * (p * x * (1 - p)) *
          drazinInverse ((1 - p) * x * (1 - p)) = 0 ∧
        drazinSpectralIdempotent (p * x * p) * (p * x * (1 - p)) *
          drazinSpectralIdempotent ((1 - p) * x * (1 - p)) = 0 := by
  set a := p * x * p; set b := p * x * (1 - p); set d := (1 - p) * x * (1 - p)
  have he := hp.isIdempotentElem; have hq := he.one_sub
  have hpa : p * a = a := by rw [← mul_assoc, ← mul_assoc, he.eq]
  have hap : a * p = a := by rw [mul_assoc, he.eq]
  have hpb : p * b = b := by rw [← mul_assoc, ← mul_assoc, he.eq]
  have hqd : (1 - p) * d = d := by rw [← mul_assoc, ← mul_assoc, hq.eq]
  have hdq : d * (1 - p) = d := by rw [mul_assoc, hq.eq]
  obtain ⟨_, hda_p⟩ := drazinInverse_peirce_mem he hpa hap
  obtain ⟨_, hdd_q⟩ := drazinInverse_peirce_mem hq hqd hdq
  refine ⟨fun ⟨hx_ep, hdiag⟩ ↦ ?_, fun ⟨ha_ep, hd_ep, hc1, hc2, hc3⟩ ↦ ?_⟩
  · have hx_ind := (isGroupInvertible_iff_isDrazinInvertible_and_posDrazinIndex_eq_one.mp
      hx_ep.isGroupInvertible).2
    obtain ⟨ha_dmp, hd_dmp, hs₁, hs₂⟩ :=
      peirce_upper_offDiag_sums_eq_zero_of_isStarDMP hp hxp hx_ep.isStarDMP hdiag
    obtain ⟨_, _, _, _, hmax, _⟩ :=
      peirce_upper_drazin_props_of_diag he hxp ha_dmp.isDrazinInvertible hd_dmp.isDrazinInvertible
    have ha_ind : posDrazinIndex a = 1 :=
      le_antisymm (le_trans (le_max_left _ _) (hx_ind ▸ hmax))
        ha_dmp.isDrazinInvertible.one_le_posDrazinIndex
    have hd_ind : posDrazinIndex d = 1 :=
      le_antisymm (le_trans (le_max_right _ _) (hx_ind ▸ hmax))
        hd_dmp.isDrazinInvertible.one_le_posDrazinIndex
    have ha_ep := StarRing.isEP_iff_isStarDMP_and_isGroupInvertible.mpr ⟨ha_dmp,
      isGroupInvertible_iff_isDrazinInvertible_and_posDrazinIndex_eq_one.mpr
        ⟨ha_dmp.isDrazinInvertible, ha_ind⟩⟩
    have hd_ep := StarRing.isEP_iff_isStarDMP_and_isGroupInvertible.mpr ⟨hd_dmp,
      isGroupInvertible_iff_isDrazinInvertible_and_posDrazinIndex_eq_one.mpr
        ⟨hd_dmp.isDrazinInvertible, hd_ind⟩⟩
    have hc1 : drazinInverse a * b * drazinSpectralIdempotent d = 0 := by
      rw [hd_ind, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton] at hs₁
      simpa only [Nat.sub_self, pow_zero, pow_one, mul_one] using hs₁
    have hc2 : drazinSpectralIdempotent a * b * drazinInverse d = 0 := by
      rw [ha_ind, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton] at hs₂
      simpa only [Nat.sub_self, pow_zero, pow_one, one_mul] using hs₂
    have hx_id1 : x = (x * drazinInverse x) * x := by
      have hx_abs := hx_ep.isStarDMP.isDrazinInvertible.isDrazinInverseOf_posDrazinIndex.2.2
      rw [hx_ind, pow_one] at hx_abs; exact hx_abs.symm
    obtain ⟨hx_dx, _, _, _, _, _, _⟩ :=
      peirce_upper_offDiag_product he hxp ha_dmp.isDrazinInvertible hd_dmp.isDrazinInvertible
    have hs₁' : (∑ n ∈ Finset.Icc 1 (posDrazinIndex d),
        drazinInverse a ^ n * b * d ^ (n - 1) * drazinSpectralIdempotent d) = 0 := hs₁
    have hs₂' : (∑ n ∈ Finset.Icc 1 (posDrazinIndex a),
        a ^ (n - 1) * drazinSpectralIdempotent a * b * drazinInverse d ^ n) = 0 := hs₂
    rw [hs₁', hs₂', add_zero, add_zero] at hx_dx
    have hb_left : b = a * drazinInverse a * b := by
      calc b = p * ((x * drazinInverse x) * x) * (1 - p) :=
              congrArg (fun t ↦ p * t * (1 - p)) hx_id1
        _ = a * drazinInverse a * b := by
            rw [hx_dx, add_mul, mul_add p, add_mul, ← mul_assoc p (d * drazinInverse d),
              ← mul_assoc p d, peirce_block_orth he he.eq hqd, zero_mul, zero_mul, zero_mul,
              add_zero, ← mul_assoc p (a * drazinInverse a), ← mul_assoc p a, hpa,
              mul_assoc (a * drazinInverse a) x (1 - p)]
            conv_lhs => rw [← hda_p]
            simp only [b, mul_assoc]
    exact ⟨ha_ep, hd_ep, hc1, hc2, by
      rw [drazinSpectralIdempotent_def a, sub_mul, one_mul, ← hb_left, sub_self, zero_mul]⟩
  · have ha_dmp := ha_ep.isStarDMP; have hd_dmp := hd_ep.isStarDMP
    have ha_ind := (isGroupInvertible_iff_isDrazinInvertible_and_posDrazinIndex_eq_one.mp
      ha_ep.isGroupInvertible).2
    have hd_ind := (isGroupInvertible_iff_isDrazinInvertible_and_posDrazinIndex_eq_one.mp
      hd_ep.isGroupInvertible).2
    have hs₁ : (∑ n ∈ Finset.Icc 1 (posDrazinIndex d),
        drazinInverse a ^ n * b * d ^ (n - 1) * drazinSpectralIdempotent d) = 0 := by
      rw [hd_ind, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton]
      simpa only [Nat.sub_self, pow_zero, pow_one, mul_one] using hc1
    have hs₂ : (∑ n ∈ Finset.Icc 1 (posDrazinIndex a),
        a ^ (n - 1) * drazinSpectralIdempotent a * b * drazinInverse d ^ n) = 0 := by
      rw [ha_ind, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton]
      simpa only [Nat.sub_self, pow_zero, pow_one, one_mul] using hc2
    have hx_dmp := ((isStarDMP_peirce_upper_iff hp hxp).mpr ⟨ha_dmp, hd_dmp, hs₁, hs₂⟩).1
    obtain ⟨hx_dx, _, _, _, _, _, _⟩ :=
      peirce_upper_offDiag_product he hxp ha_dmp.isDrazinInvertible hd_dmp.isDrazinInvertible
    rw [hs₁, hs₂, add_zero, add_zero] at hx_dx
    have hb_ada : a * drazinInverse a * b = b := by
      have hpa_b : drazinSpectralIdempotent a * b = 0 := by
        calc drazinSpectralIdempotent a * b
            = drazinSpectralIdempotent a * b *
                (drazinSpectralIdempotent d + d * drazinInverse d) := by
                rw [drazinSpectralIdempotent_def d, sub_add_cancel, mul_one]
          _ = 0 := by rw [mul_add, hc3, (commute_drazinInverse d).eq, ← mul_assoc, hc2, zero_mul,
              add_zero]
      calc a * drazinInverse a * b = b - (1 - a * drazinInverse a) * b := by
            rw [sub_mul, one_mul, sub_sub_cancel]
        _ = b := by rw [← drazinSpectralIdempotent_def, hpa_b, sub_zero]
    have hx_grp_abs : x ^ 1 * drazinInverse x * x = x ^ 1 := by
      rw [pow_one]; have hx_eq : x = a + b + d := peirce_upper_decomp hxp
      have ha_abs := ha_dmp.isDrazinInvertible.isDrazinInverseOf_posDrazinIndex.2.2
      have hd_abs := hd_dmp.isDrazinInvertible.isDrazinInverseOf_posDrazinIndex.2.2
      rw [ha_ind, pow_one] at ha_abs; rw [hd_ind, pow_one] at hd_abs
      have hx_dx' : x * drazinInverse x = a * drazinInverse a + d * drazinInverse d := hx_dx
      calc x * drazinInverse x * x = (a * drazinInverse a + d * drazinInverse d) * (a + b + d) := by
              rw [hx_dx']; conv_rhs => rw [← hx_eq]
        _ = x := by
              simp only [add_mul, mul_add]
              rw [ha_abs, hb_ada, mul_assoc a (drazinInverse a) d, peirce_block_orth he hda_p hqd,
                mul_zero, mul_assoc d (drazinInverse d) a, peirce_block_orth_swap he hdd_q hpa,
                mul_zero, mul_assoc d (drazinInverse d) b, peirce_block_orth_swap he hdd_q hpb,
                mul_zero, hd_abs, hx_eq]; abel
    exact ⟨StarRing.isEP_iff_isStarDMP_and_isGroupInvertible.mpr ⟨hx_dmp,
      ⟨drazinInverse x, commute_drazinInverse x, drazinInverse_mul_self x, hx_grp_abs⟩⟩,
      Or.inl ha_dmp.isDrazinInvertible⟩

end UpperTriangularPeirceStarDMP

section BlockMatrixStarDMP

variable {A : Type*} [Ring A] [StarRing A]

private lemma ringEquiv_drazin_star {R S : Type*} [Ring R] [StarRing R] [Ring S] [StarRing S]
    (f : R ≃+* S) (hstar : ∀ r : R, star (f r) = f (star r)) (x : R) :
    (IsDrazinInvertible (f x) ↔ IsDrazinInvertible x) ∧
      drazinInverse (f x) = f (drazinInverse x) ∧
      posDrazinIndex (f x) = posDrazinIndex x ∧
      drazinSpectralIdempotent (f x) = f (drazinSpectralIdempotent x) ∧
      (StarRing.IsStarDMP (f x) ↔ StarRing.IsStarDMP x) := by
  have hiff : ∀ {u v : R} {k : ℕ}, IsDrazinInverseOf (f u) (f v) k ↔ IsDrazinInverseOf u v k :=
    ⟨fun ⟨hc, h1, h2⟩ ↦ ⟨f.injective (by simpa only [map_mul] using hc.eq),
        f.injective (by simpa only [map_mul] using h1),
        f.injective (by simpa only [map_mul, map_pow] using h2)⟩,
     fun ⟨hc, h1, h2⟩ ↦ ⟨by simpa only [Commute, SemiconjBy, ← map_mul] using congrArg f hc.eq,
        by simpa only [← map_mul] using congrArg f h1,
        by simpa only [← map_mul, ← map_pow] using congrArg f h2⟩⟩
  have hinv : IsDrazinInvertible (f x) ↔ IsDrazinInvertible x :=
    ⟨fun ⟨y, k, hy⟩ ↦ ⟨f.symm y, k, hiff.mp (by simpa only [RingEquiv.apply_symm_apply] using hy)⟩,
     fun ⟨y, k, hy⟩ ↦ ⟨f y, k, hiff.mpr hy⟩⟩
  have hdraz : drazinInverse (f x) = f (drazinInverse x) := by
    by_cases hx : IsDrazinInvertible x
    · exact ((hiff.mpr hx.isDrazinInverseOf_posDrazinIndex).eq_drazinInverse).symm
    · rw [drazinInverse_eq_zero_of_not_isDrazinInvertible (mt hinv.mp hx),
        drazinInverse_eq_zero_of_not_isDrazinInvertible hx, map_zero]
  have hind : posDrazinIndex (f x) = posDrazinIndex x := by
    by_cases hx : IsDrazinInvertible x
    · have hfx := hinv.mpr hx; have hy := hfx.isDrazinInverseOf_posDrazinIndex
      rw [← f.apply_symm_apply (drazinInverse (f x)), hiff] at hy
      exact le_antisymm
        ((hiff.mpr hx.isDrazinInverseOf_posDrazinIndex).posDrazinIndex_le hx.one_le_posDrazinIndex)
        (hy.posDrazinIndex_le hfx.one_le_posDrazinIndex)
    · have hfx := mt hinv.mp hx
      simp only [posDrazinIndex_def, show ¬ ∃ k, 1 ≤ k ∧ ∃ y, IsDrazinInverseOf (f x) y k from
          fun ⟨_, _, y, hy⟩ ↦ hfx ⟨y, _, hy⟩,
        show ¬ ∃ k, 1 ≤ k ∧ ∃ y, IsDrazinInverseOf x y k from fun ⟨_, _, y, hy⟩ ↦ hx ⟨y, _, hy⟩,
        ↓reduceDIte]
  have hspec : drazinSpectralIdempotent (f x) = f (drazinSpectralIdempotent x) := by
    rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, map_sub, map_one, map_mul,
      hdraz]
  refine ⟨hinv, hdraz, hind, hspec, ?_⟩
  rw [StarRing.isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint,
    StarRing.isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint, hinv]
  refine and_congr_right' ⟨fun hsa ↦ ?_, fun hsa ↦ ?_⟩ <;> rw [isSelfAdjoint_iff] at hsa ⊢
  · exact f.injective (by rw [← hstar, map_mul, ← hdraz]; exact hsa)
  · rw [hdraz, ← map_mul, hstar, hsa]

private noncomputable def cornerEquivOfRetr {R S : Type*} [Ring R] [Ring S] {e : S}
    (he : IsIdempotentElem e) (ι : R → S) (π : S → R)
    (hmem : ∀ r, ι r ∈ Subsemigroup.corner e) (hleft : ∀ r, π (ι r) = r)
    (hright : ∀ y, y ∈ Subsemigroup.corner e → ι (π y) = y)
    (hmul : ∀ x y, ι (x * y) = ι x * ι y) (hadd : ∀ x y, ι (x + y) = ι x + ι y) :
    R ≃+* he.Corner :=
  { toFun r := ⟨ι r, hmem r⟩, invFun y := π y.1, left_inv := hleft,
    right_inv y := Subtype.ext (hright y.1 y.2),
    map_mul' x y := Subtype.ext (hmul x y), map_add' x y := Subtype.ext (hadd x y) }

/-- **Upper-triangular block matrix `⋆`-DMP characterization**: for finite index types `m` and `n`
and matrices `a : Matrix m m A`, `b : Matrix m n A`, `d : Matrix n n A` over a unital `StarRing`
`A`, `Matrix.fromBlocks a b 0 d` is `⋆`-DMP with at least one Drazin invertible diagonal block iff
both `a` and `d` are `⋆`-DMP and the two shifted off-diagonal matrix sums vanish. -/
theorem isStarDMP_fromBlocks_upper_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (a : Matrix m m A) (b : Matrix m n A) (d : Matrix n n A) :
    (StarRing.IsStarDMP (Matrix.fromBlocks a b 0 d) ∧
        (IsDrazinInvertible a ∨ IsDrazinInvertible d)) ↔
      StarRing.IsStarDMP a ∧ StarRing.IsStarDMP d ∧
        (∑ k ∈ Finset.Icc 1 (posDrazinIndex d),
          drazinInverse a ^ k * b * d ^ (k - 1) * drazinSpectralIdempotent d) = 0 ∧
        (∑ k ∈ Finset.Icc 1 (posDrazinIndex a),
          a ^ (k - 1) * drazinSpectralIdempotent a * b * drazinInverse d ^ k) = 0 := by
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
  let e₁ := cornerEquivOfRetr hp.isIdempotentElem (fun M : Matrix m m A ↦ Matrix.fromBlocks M 0 0 0)
    Matrix.toBlocks₁₁ (fun M ↦ (Subsemigroup.mem_corner_iff hp.isIdempotentElem).mpr
      (by simp [p, Matrix.fromBlocks_multiply])) (fun M ↦ Matrix.toBlocks_fromBlocks₁₁ M 0 0 0)
    (fun y hy ↦ by
      obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff hp.isIdempotentElem).mp hy
      rw [← Matrix.fromBlocks_toBlocks y] at h1 h2
      simp only [p, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
        Matrix.mul_one, add_zero, Matrix.fromBlocks_inj] at h1 h2
      conv_rhs => rw [← Matrix.fromBlocks_toBlocks y]; rw [← h2.2.1, ← h1.2.2.1, ← h1.2.2.2])
    (fun M N ↦ by simp [Matrix.fromBlocks_multiply]) (fun M N ↦ by simp [Matrix.fromBlocks_add])
  let e₂ := cornerEquivOfRetr hp.one_sub.isIdempotentElem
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
  have he₁_val : ∀ M, (e₁ M).1 = Matrix.fromBlocks M 0 0 0 := fun _ ↦ rfl
  have he₂_val : ∀ N, (e₂ N).1 = Matrix.fromBlocks 0 0 0 N := fun _ ↦ rfl
  obtain ⟨ha_inv, ha_dr, ha_ind, ha_sp, ha_dmp⟩ := ringEquiv_drazin_star e₁
    (fun M ↦ Subtype.ext <| by
      rw [val_star_corner hp]; change Matrix.conjTranspose (Matrix.fromBlocks M 0 0 0) =
        Matrix.fromBlocks (Matrix.conjTranspose M) 0 0 0; simp [Matrix.fromBlocks_conjTranspose]) a
  obtain ⟨hd_inv, hd_dr, hd_ind, hd_sp, hd_dmp⟩ := ringEquiv_drazin_star e₂
    (fun N ↦ Subtype.ext <| by
      rw [val_star_corner hp.one_sub]
      change Matrix.conjTranspose (Matrix.fromBlocks (0 : Matrix m m A) 0 0 N) =
        Matrix.fromBlocks 0 0 0 (Matrix.conjTranspose N)
      simp [Matrix.fromBlocks_conjTranspose]) d
  have hiff := isStarDMP_peirce_upper_corner_iff hp
    (show (1 - p) * X * p = 0 by simp [h1p, p, X, Matrix.fromBlocks_multiply])
  rw [show hp.isIdempotentElem.compress X = e₁ a from Subtype.ext <| by
        rw [IsIdempotentElem.val_compress, he₁_val]; simp [p, X, Matrix.fromBlocks_multiply],
    show hp.one_sub.isIdempotentElem.compress X = e₂ d from Subtype.ext <| by
      rw [IsIdempotentElem.val_compress, he₂_val]; simp [h1p, X, Matrix.fromBlocks_multiply],
    ha_inv, hd_inv, ha_dmp, hd_dmp, ha_ind, hd_ind, ha_dr, hd_dr, ha_sp, hd_sp,
    show p * X * (1 - p) = Matrix.fromBlocks 0 b 0 0 by
      simp [p, h1p, X, Matrix.fromBlocks_multiply]] at hiff
  have hpow1 : ∀ (M : Matrix m m A) (k : ℕ),
      (e₁ M).1 ^ k = Matrix.fromBlocks (M ^ k) 0 0 (if k = 0 then 1 else 0) := fun M k ↦ by
    rw [he₁_val]; rcases k with _ | k'
    · simp [Matrix.fromBlocks_one]
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      simpa using Matrix.fromBlocks_diagonal_pow M (0 : Matrix n n A) (k' + 1)
  have hpow2 : ∀ (N : Matrix n n A) (k : ℕ),
      (e₂ N).1 ^ k = Matrix.fromBlocks (if k = 0 then 1 else 0) 0 0 (N ^ k) := fun N k ↦ by
    rw [he₂_val]; rcases k with _ | k'
    · simp [Matrix.fromBlocks_one]
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      simpa using Matrix.fromBlocks_diagonal_pow (0 : Matrix m m A) N (k' + 1)
  have hblock_sum : ∀ (s : Finset ℕ) (f : ℕ → Matrix m n A),
      ((∑ k ∈ s, Matrix.fromBlocks (0 : Matrix m m A) (f k) 0 (0 : Matrix n n A)) = 0) ↔
        (∑ k ∈ s, f k) = 0 := fun s f ↦ by
    have h : (∑ k ∈ s, Matrix.fromBlocks (0 : Matrix m m A) (f k) 0 (0 : Matrix n n A)) =
        Matrix.fromBlocks 0 (∑ k ∈ s, f k) 0 0 := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons k s _ ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ih, Matrix.fromBlocks_add]; simp
    rw [h, ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj]; simp
  have hterm1 : ∀ k ∈ Finset.Icc 1 (posDrazinIndex d),
      (e₁ (drazinInverse a)).1 ^ k * Matrix.fromBlocks 0 b 0 0 *
        (e₂ d).1 ^ (k - 1) * (e₂ (drazinSpectralIdempotent d)).1 =
      Matrix.fromBlocks 0
        (drazinInverse a ^ k * b * d ^ (k - 1) * drazinSpectralIdempotent d) 0 0 := fun k hk ↦ by
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    rw [hpow1 _ k, ite_eq_right_iff.mpr fun h ↦ absurd h hk0, hpow2 _ (k - 1), he₂_val]
    simp [Matrix.fromBlocks_multiply]
  have hterm2 : ∀ k ∈ Finset.Icc 1 (posDrazinIndex a),
      (e₁ a).1 ^ (k - 1) * (e₁ (drazinSpectralIdempotent a)).1 *
        Matrix.fromBlocks 0 b 0 0 * (e₂ (drazinInverse d)).1 ^ k =
      Matrix.fromBlocks 0
        (a ^ (k - 1) * drazinSpectralIdempotent a * b * drazinInverse d ^ k) 0 0 := fun k hk ↦ by
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    rw [hpow1 _ (k - 1), he₁_val, hpow2 _ k, ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
    simp [Matrix.fromBlocks_multiply]
  rwa [Finset.sum_congr rfl hterm1, hblock_sum, Finset.sum_congr rfl hterm2, hblock_sum] at hiff

/-- **`2 × 2` upper-triangular matrix `⋆`-DMP characterization**: for `a, b, d`
in a unital `StarRing` `A`, `!![a, b; 0, d]` is `⋆`-DMP with at least one Drazin invertible diagonal
entry iff both `a` and `d` are `⋆`-DMP and the two shifted off-diagonal sums vanish. -/
theorem isStarDMP_upperTriangular_fin2_iff (a b d : A) :
    (StarRing.IsStarDMP !![a, b; (0 : A), d] ∧
        (IsDrazinInvertible a ∨ IsDrazinInvertible d)) ↔
      StarRing.IsStarDMP a ∧ StarRing.IsStarDMP d ∧
        (∑ k ∈ Finset.Icc 1 (posDrazinIndex d),
          drazinInverse a ^ k * b * d ^ (k - 1) * drazinSpectralIdempotent d) = 0 ∧
        (∑ k ∈ Finset.Icc 1 (posDrazinIndex a),
          a ^ (k - 1) * drazinSpectralIdempotent a * b * drazinInverse d ^ k) = 0 := by
  let σ : Unit ⊕ Unit ≃ Fin 2 :=
    { toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      invFun := Fin.cases (Sum.inl ()) (fun _ ↦ Sum.inr ())
      left_inv x := by rcases x with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl, right_inv i := by fin_cases i <;> rfl }
  let F := Matrix.reindexRingEquiv A σ
  let eU : A ≃+* Matrix Unit Unit A :=
    { toFun r := Matrix.of fun _ _ ↦ r, invFun M := M () (), left_inv _ := rfl, map_add' _ _ := rfl
      right_inv M := by ext ⟨⟩ ⟨⟩; rfl
      map_mul' _ _ := by ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply] }
  have heU_star : ∀ r : A, star (eU r) = eU (star r) := fun _ ↦ by ext ⟨⟩ ⟨⟩; rfl
  rw [show !![a, b; (0 : A), d] = F (Matrix.fromBlocks (eU a) (eU b) 0 (eU d)) by
        ext i j; fin_cases i <;> fin_cases j <;> rfl,
    (ringEquiv_drazin_star F (fun _ ↦ by ext i j; rfl) _).2.2.2.2]
  obtain ⟨ha_inv, ha_dr, ha_ind, ha_sp, ha_dmp⟩ := ringEquiv_drazin_star eU heU_star a
  obtain ⟨hd_inv, hd_dr, hd_ind, hd_sp, hd_dmp⟩ := ringEquiv_drazin_star eU heU_star d
  have hiff := isStarDMP_fromBlocks_upper_iff (eU a) (eU b) (eU d)
  rw [ha_inv, hd_inv, ha_dmp, hd_dmp, ha_ind, hd_ind, ha_dr, hd_dr, ha_sp, hd_sp] at hiff
  have hsum_iff : ∀ (s : Finset ℕ) (g : ℕ → A) (G : ℕ → Matrix Unit Unit A),
      (∀ k ∈ s, G k = eU (g k)) → ((∑ k ∈ s, G k) = 0 ↔ (∑ k ∈ s, g k) = 0) := fun s g G hg ↦ by
    rw [Finset.sum_congr rfl hg, ← map_sum, ← map_zero eU, eU.injective.eq_iff]
  rwa [hsum_iff (Finset.Icc 1 (posDrazinIndex d))
      (fun k ↦ drazinInverse a ^ k * b * d ^ (k - 1) * drazinSpectralIdempotent d) _
      (fun _ _ ↦ by simp only [map_mul, map_pow]),
    hsum_iff (Finset.Icc 1 (posDrazinIndex a))
      (fun k ↦ a ^ (k - 1) * drazinSpectralIdempotent a * b * drazinInverse d ^ k) _
      (fun _ _ ↦ by simp only [map_mul, map_pow])] at hiff

end BlockMatrixStarDMP


end Papers.arxiv_2307_09849
