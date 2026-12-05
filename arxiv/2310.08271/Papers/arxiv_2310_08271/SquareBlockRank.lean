module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leilei Yu, Yunghsiang S. Han, Jiasheng
   Yuan, Zhongpei Zhang, "Variant Codes Based on A Special Polynomial Ring and Their Fast
   Computations", arXiv:2310.08271 (v1), https://arxiv.org/abs/2310.08271v1, DOI:
   https://doi.org/10.1109/TCOMM.2024.3383849. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08271.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Square Block Rank Criteria for Truncated Circulant Matrices

This module formalizes Section IV.A of Yu, Han, Yuan, and Zhang (`arXiv:2310.08271v1`,
lines 547–738): the polynomial bridge for row-vector multiplication on truncated circulants
$\mathcal{A}_{\tau,0}$ and $\mathcal{A}_{\tau,\tau}$, the periodicity and vanishing lemmas for
multiples of $x^\tau + 1$, the row-block matrices
$\mathcal{B}(i, j)$ and $\mathcal{B}_\tau(i, j)$ of Table I, the square
block rank theorem for $\mathcal{T}_{\ell,\ell,m}(V)$, and the
$\gcd$-based full row-rank criterion for single and paired truncated circulants.

## Main declarations

* `Papers.arxiv_2310_08271.rowVecToPoly`,
  `Papers.arxiv_2310_08271.vecMul_truncCirculant_zero_eq`,
  `Papers.arxiv_2310_08271.vecMul_truncCirculant_eq_take`:
  identification of row-vector products `q ᵥ* truncCirculant m τ 0 v` with polynomial
  multiplication in `TauCeti.BinaryCyclicRing m` and prefix projection to `truncCirculant m τ τ`.
* `Papers.arxiv_2310_08271.div_X_pow_add_one_auxToPoly_iff`,
  `Papers.arxiv_2310_08271.lemma_three`, `Papers.arxiv_2310_08271.remark_three`:
  divisibility lifting and periodicity / vanishing lemmas for linear combinations whose first
  `m - τ` coordinates vanish.
* `Papers.arxiv_2310_08271.rowBlockFull`, `Papers.arxiv_2310_08271.rowBlockTrunc`:
  the Table I row-block matrices $\mathcal{B}(i, j)$ and $\mathcal{B}_\tau(i, j)$.
* `Papers.arxiv_2310_08271.blockTruncCirculant_injective_of_conds`,
  `Papers.arxiv_2310_08271.isUnit_blockTruncCirculant`,
  `Papers.arxiv_2310_08271.blockTruncCirculant_one_injective`:
  rank criterion for $\mathcal{T}_{\ell,\ell,m}(V)$.
* `Papers.arxiv_2310_08271.truncCirculant_fullRowRank_of_gcd`,
  `Papers.arxiv_2310_08271.truncCirculant_pair_fullRowRank_of_gcd`,
  `Papers.arxiv_2310_08271.gcd_auxToPoly_X_pow_add_one_eq_iff`:
  direct proofs of full row rank for $\mathcal{A}_{\tau,\tau}(a)$ and
  $(\mathcal{A}_{\tau,\tau}(a) \mid \mathcal{A}_{\tau,\tau}(b))$.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2310.08271v1`):
  `\label{lemma:3}`, `\label{le:4}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_08271

open Finset Polynomial
open scoped Matrix

/-! ### Row-vector polynomial bridge (`\mathcal{B}(i, j)` and `\mathcal{A}_{\tau,0}`) -/

/-- Polynomial representation of a row vector `q : Fin (m - τ) → ZMod 2` of degree `< m - τ`. -/
noncomputable def rowVecToPoly (m τ : ℕ) (q : Fin (m - τ) → ZMod 2) : (ZMod 2)[X] :=
  ∑ r : Fin (m - τ), monomial r.1 (q r)

/-- Defining formula for `rowVecToPoly`. -/
theorem rowVecToPoly_def (m τ : ℕ) (q : Fin (m - τ) → ZMod 2) :
    rowVecToPoly m τ q = ∑ r : Fin (m - τ), monomial r.1 (q r) := by rfl

@[simp]
theorem coeff_rowVecToPoly_of_lt {m τ : ℕ} (q : Fin (m - τ) → ZMod 2) {k : ℕ}
    (hk : k < m - τ) :
    (rowVecToPoly m τ q).coeff k = q ⟨k, hk⟩ := by
  rw [rowVecToPoly_def, ← Polynomial.lcoeff_apply (R := ZMod 2), map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_monomial]
  rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (m - τ))]
  · simp
  · intro r _ hr
    have hne : r.1 ≠ k := fun h ↦ hr (Fin.ext h)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin (m - τ))) hmem

@[simp]
theorem coeff_rowVecToPoly_of_ge {m τ : ℕ} (q : Fin (m - τ) → ZMod 2) {k : ℕ}
    (hk : m - τ ≤ k) :
    (rowVecToPoly m τ q).coeff k = 0 := by
  rw [rowVecToPoly_def, ← Polynomial.lcoeff_apply (R := ZMod 2), map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hne : r.1 ≠ k := ne_of_lt (lt_of_lt_of_le r.2 hk)
  simp [Polynomial.lcoeff_apply, coeff_monomial, hne]

/-- Every `rowVecToPoly m τ q` has degree `< m - τ`. -/
theorem degree_rowVecToPoly_lt (m τ : ℕ) (q : Fin (m - τ) → ZMod 2) :
    (rowVecToPoly m τ q).degree < ((m - τ : ℕ) : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  exact coeff_rowVecToPoly_of_ge q hk

/-- `rowVecToPoly m τ` is injective. -/
theorem rowVecToPoly_injective (m τ : ℕ) : Function.Injective (rowVecToPoly m τ) := by
  intro q₁ q₂ h
  ext r
  have hc := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff r.1) h
  simpa [coeff_rowVecToPoly_of_lt _ r.2] using hc

@[simp]
theorem rowVecToPoly_zero (m τ : ℕ) : rowVecToPoly m τ 0 = 0 := by
  simp [rowVecToPoly_def]

@[simp]
theorem rowVecToPoly_eq_zero_iff (m τ : ℕ) {q : Fin (m - τ) → ZMod 2} :
    rowVecToPoly m τ q = 0 ↔ q = 0 := by
  constructor
  · intro h
    exact rowVecToPoly_injective m τ (h.trans (rowVecToPoly_zero m τ).symm)
  · rintro rfl
    exact rowVecToPoly_zero m τ

/-- A nonzero `rowVecToPoly (p * τ) τ q` remains nonzero in `BasePolyRing p τ`. -/
@[simp]
theorem basePolyMk_rowVecToPoly_eq_zero_iff {p τ : ℕ} (hp : 0 < p) (hτ : 0 < τ)
    {q : Fin (p * τ - τ) → ZMod 2} :
    basePolyMk p τ (rowVecToPoly (p * τ) τ q) = 0 ↔ q = 0 := by
  constructor
  · intro h
    rw [basePolyMk_def] at h
    change Ideal.Quotient.mk _ (rowVecToPoly (p * τ) τ q) = 0 at h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    by_cases hq0 : rowVecToPoly (p * τ) τ q = 0
    · exact (rowVecToPoly_eq_zero_iff (p * τ) τ).mp hq0
    · exfalso
      have hle := degree_le_of_dvd h hq0
      have hdeg_f := degree_allOneStepPoly hp hτ
      have hdeg_q := degree_rowVecToPoly_lt (p * τ) τ q
      have hsub : p * τ - τ = (p - 1) * τ := by
        rw [Nat.sub_mul, one_mul]
      rw [hsub] at hdeg_q
      rw [hdeg_f] at hle
      exact not_lt_of_ge hle hdeg_q
  · rintro rfl
    rw [rowVecToPoly_zero, map_zero]

private lemma binaryCyclicGen_pow_mod (m k : ℕ) :
    TauCeti.binaryCyclicGen m ^ k = TauCeti.binaryCyclicGen m ^ (k % m) := by
  conv_lhs => rw [← Nat.div_add_mod k m]
  rw [pow_add, pow_mul, TauCeti.binaryCyclicGen_pow_self, one_pow, one_mul]

/-- Left multiplication of `truncCirculant m τ 0 v` by `q : Fin (m - τ) → ZMod 2` equals the
coefficient vector of `mk (rowVecToPoly m τ q) * v` in `TauCeti.BinaryCyclicRing m`. -/
theorem vecMul_truncCirculant_zero_eq (m τ : ℕ) [NeZero m] (q : Fin (m - τ) → ZMod 2)
    (v : TauCeti.BinaryCyclicRing m) :
    q ᵥ* truncCirculant m τ 0 v =
      TauCeti.binaryCyclicRingEquivFin m
        (Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
          (rowVecToPoly m τ q) * v) := by
  have hq : Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
      (rowVecToPoly m τ q) =
      ∑ r : Fin (m - τ), q r • TauCeti.binaryCyclicGen m ^ r.1 := by
    rw [rowVecToPoly_def, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change Ideal.Quotient.mkₐ (ZMod 2) _ (monomial r.1 (q r)) = _
    rw [← smul_X_eq_monomial, map_smul, map_pow]
    rfl
  ext c
  rw [hq]
  conv_rhs => rw [TauCeti.eq_sum_binaryCyclicRingEquivFin v]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul, ← pow_add]
  rw [map_sum]
  simp_rw [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hrc : r.1 < m := lt_of_lt_of_le r.2 (Nat.sub_le m τ)
  set s₀ : Fin m := ⟨(m + c.1 - r.1) % m, Nat.mod_lt _ (NeZero.pos m)⟩
  rw [Finset.sum_eq_single s₀]
  · rw [binaryCyclicGen_pow_mod m (r.1 + s₀.1)]
    have hmod : (r.1 + s₀.1) % m = c.1 := by
      dsimp only [s₀]
      have hc : c.1 < m := c.2
      rw [Nat.add_mod_mod, show r.1 + (m + c.1 - r.1) = m + c.1 by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt hc]
    have hpow : TauCeti.binaryCyclicGen m ^ ((r.1 + s₀.1) % m) =
        TauCeti.binaryCyclicGen m ^ c.1 := by
      rw [hmod]
    rw [hpow, TauCeti.binaryCyclicRingEquivFin_gen_pow, Pi.single_eq_same, mul_one,
      truncCirculant_apply_coeff m τ 0 v r c]
  · intro s _ hs
    rw [binaryCyclicGen_pow_mod m (r.1 + s.1)]
    set k : Fin m := ⟨(r.1 + s.1) % m, Nat.mod_lt _ (NeZero.pos m)⟩
    have hpow : TauCeti.binaryCyclicGen m ^ ((r.1 + s.1) % m) =
        TauCeti.binaryCyclicGen m ^ k.1 := rfl
    rw [hpow, TauCeti.binaryCyclicRingEquivFin_gen_pow]
    have hne : k ≠ c := by
      intro hk
      apply hs
      ext
      have hmod : (r.1 + s.1) % m = c.1 := congrArg Fin.val hk
      dsimp only [s₀]
      by_cases hlt : r.1 + s.1 < m
      · rw [Nat.mod_eq_of_lt hlt] at hmod
        rw [show m + c.1 - r.1 = m + s.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt s.2]
      · have hsub : r.1 + s.1 - m < m := by omega
        have heq_mod : (r.1 + s.1) % m = r.1 + s.1 - m := by
          conv_lhs => rw [show r.1 + s.1 = m + (r.1 + s.1 - m) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsub]
        rw [heq_mod] at hmod
        rw [show m + c.1 - r.1 = s.1 by omega, Nat.mod_eq_of_lt s.2]
    rw [Pi.single_eq_of_ne (Ne.symm hne), mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ s₀) hmem

/-- Restricting `q ᵥ* truncCirculant m τ 0 v` to its first `m - τ` coordinates agrees with
`q ᵥ* truncCirculant m τ τ v`. -/
theorem vecMul_truncCirculant_eq_take (m τ : ℕ) (q : Fin (m - τ) → ZMod 2)
    (v : TauCeti.BinaryCyclicRing m) (c : Fin (m - τ)) :
    (q ᵥ* truncCirculant m τ τ v) c =
      (q ᵥ* truncCirculant m τ 0 v) ⟨c.1, lt_of_lt_of_le c.2 (Nat.sub_le m τ)⟩ := by
  simp only [Matrix.vecMul, dotProduct, truncCirculant_apply]

/-! ### Divisibility by `x^τ + 1`, Lemma 2, and Remark 3 -/

/-- When `τ ∣ m`, `(X ^ τ + 1) ∣ auxToPoly m a` holds if and only if `(X ^ τ + 1)` divides any
representative polynomial `f` of `a` modulo `X ^ m + 1`. -/
theorem div_X_pow_add_one_auxToPoly_iff {m τ : ℕ} [NeZero m] (hτm : τ ∣ m)
    (a : TauCeti.BinaryCyclicRing m) {f : (ZMod 2)[X]}
    (hf : Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) f = a) :
    (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly m a ↔ (X ^ τ + 1 : (ZMod 2)[X]) ∣ f := by
  obtain ⟨k, hk⟩ := hτm
  have hm : m = k * τ := by rw [hk, mul_comm]
  have hdvd_mod : (X ^ τ + 1 : (ZMod 2)[X]) ∣ X ^ m + 1 := by
    rw [hm, ← mul_allOneStepPoly k τ]
    exact dvd_mul_right _ _
  have hmem : auxToPoly m a - f ∈ Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, mk_auxToPoly, hf, sub_self]
  rw [Ideal.mem_span_singleton] at hmem
  have hdvd_diff : (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly m a - f := hdvd_mod.trans hmem
  constructor
  · intro ha
    have hsub := dvd_sub ha hdvd_diff
    simpa only [sub_sub_cancel] using hsub
  · intro hf_dvd
    have hadd := dvd_add hdvd_diff hf_dvd
    simpa only [sub_add_cancel] using hadd

/-- Multiplying an element divisible by `X ^ τ + 1` on the left preserves divisibility by
`X ^ τ + 1` in `auxToPoly m` whenever `τ ∣ m`. -/
theorem dvd_X_pow_add_one_auxToPoly_mul_left {m τ : ℕ} [NeZero m] (hτm : τ ∣ m)
    (q : TauCeti.BinaryCyclicRing m) {a : TauCeti.BinaryCyclicRing m}
    (ha : (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly m a) :
    (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly m (q * a) := by
  have hmk : Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
      (auxToPoly m q * auxToPoly m a) = q * a := by
    rw [map_mul, mk_auxToPoly, mk_auxToPoly]
  exact (div_X_pow_add_one_auxToPoly_iff hτm (q * a) hmk).mpr (dvd_mul_of_dvd_right ha _)

private lemma isCoprime_X_pow_add_one_X {τ : ℕ} (hτ : 0 < τ) :
    IsCoprime (X ^ τ + 1 : (ZMod 2)[X]) X := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hτ.ne'
  refine ⟨1, X ^ t, ?_⟩
  have h2 : (X ^ (t + 1) + X ^ (t + 1) : (ZMod 2)[X]) = 0 := CharTwo.add_self_eq_zero _
  calc
    1 * (X ^ (t + 1) + 1) + X ^ t * X = (X ^ (t + 1) + X ^ (t + 1)) + 1 := by ring
    _ = 1 := by rw [h2, zero_add]

private lemma degree_X_pow_add_one {τ : ℕ} (hτ : 0 < τ) :
    (X ^ τ + 1 : (ZMod 2)[X]).degree = (τ : WithBot ℕ) := by
  rw [degree_add_eq_left_of_degree_lt]
  · exact degree_X_pow τ
  · rw [degree_one, degree_X_pow]
    exact Nat.cast_pos.mpr hτ

private lemma eq_zero_of_dvd_X_pow_add_one_of_lt {m τ : ℕ} [NeZero m]
    (hτ : 0 < τ) (hm : τ ≤ m) {b : TauCeti.BinaryCyclicRing m}
    (hdvd : (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly m b)
    (hzero : ∀ r : Fin (m - τ),
      TauCeti.binaryCyclicRingEquivFin m b
        ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le m τ)⟩ = 0) :
    b = 0 := by
  let Q : (ZMod 2)[X] :=
    ∑ s : Fin τ, monomial s.1 (TauCeti.binaryCyclicRingEquivFin m b ⟨(m - τ) + s.1, by omega⟩)
  have hP : auxToPoly m b = X ^ (m - τ) * Q := by
    ext k
    rw [mul_comm, coeff_mul_X_pow']
    by_cases hk : m - τ ≤ k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
      by_cases hkm : k < m
      · rw [coeff_auxToPoly_of_lt m b hkm]
        have hks : k - (m - τ) < τ := by omega
        dsimp only [Q]
        rw [← Polynomial.lcoeff_apply (R := ZMod 2), map_sum]
        simp only [Polynomial.lcoeff_apply, coeff_monomial]
        rw [Finset.sum_eq_single (⟨k - (m - τ), hks⟩ : Fin τ)]
        · have heq : (m - τ) + (k - (m - τ)) = k := by omega
          simp [heq]
        · intro s _ hs
          have hne : s.1 ≠ k - (m - τ) := fun h ↦ hs (Fin.ext h)
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ (⟨k - (m - τ), hks⟩ : Fin τ)) hmem
      · have hmle : m ≤ k := Nat.not_lt.mp hkm
        rw [coeff_auxToPoly_of_ge m b hmle]
        dsimp only [Q]
        rw [← Polynomial.lcoeff_apply (R := ZMod 2), map_sum]
        symm
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hne : s.1 ≠ k - (m - τ) := by omega
        simp [Polynomial.lcoeff_apply, coeff_monomial, hne]
    · have hklt : k < m - τ := Nat.not_le.mp hk
      have hkm : k < m := lt_of_lt_of_le hklt (Nat.sub_le m τ)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), coeff_auxToPoly_of_lt m b hkm]
      exact hzero ⟨k, hklt⟩
  have hQ_deg : Q.degree < (τ : WithBot ℕ) := by
    dsimp only [Q]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe τ)).mpr fun s _ ↦ ?_
    exact lt_of_le_of_lt (degree_monomial_le _ _) (Nat.cast_lt.mpr s.2)
  have hdvd_Q : (X ^ τ + 1 : (ZMod 2)[X]) ∣ Q := by
    rw [hP] at hdvd
    exact ((isCoprime_X_pow_add_one_X hτ).pow_right).dvd_of_dvd_mul_left hdvd
  have hQ0 : Q = 0 := by
    by_contra hQne
    have hle := degree_le_of_dvd hdvd_Q hQne
    rw [degree_X_pow_add_one hτ] at hle
    exact not_lt_of_ge hle hQ_deg
  rw [hQ0, mul_zero] at hP
  exact (auxToPoly_eq_zero_iff m).mp hP

/-- **Lemma 2**: if pairwise sums $a_{i,j} + a_{i,k}$ are divisible by
$x^\tau + 1$ and a binary combination $\sum_i c_i \overline{\mathbf{a}}_{i,j}$ vanishes on the
first $m - \tau$ coordinates for every $j$, then the remaining $\tau$ coordinates of
$\sum_i c_i \mathbf{a}_{i,j}$ are independent of $j$. -/
theorem lemma_three {m τ ℓ₀ ℓ₁ : ℕ} [NeZero m]
    (hτ : 0 < τ) (hm : τ ≤ m)
    (a : Fin ℓ₀ → Fin ℓ₁ → TauCeti.BinaryCyclicRing m)
    (hdiv : ∀ i : Fin ℓ₀, ∀ j k : Fin ℓ₁,
      (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly m (a i j + a i k))
    (c : Fin ℓ₀ → ZMod 2)
    (hdep : ∀ j : Fin ℓ₁, ∀ r : Fin (m - τ),
      (∑ i : Fin ℓ₀, c i • TauCeti.binaryCyclicRingEquivFin m (a i j)
        ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le m τ)⟩) = 0) :
    ∃ u : Fin τ → ZMod 2, ∀ j : Fin ℓ₁, ∀ t : Fin m,
      (∑ i : Fin ℓ₀, c i • TauCeti.binaryCyclicRingEquivFin m (a i j) t) =
        if ht : t.1 < m - τ then 0 else u ⟨t.1 - (m - τ), by omega⟩ := by
  by_cases hℓ₁ : ℓ₁ = 0
  · subst hℓ₁
    exact ⟨0, fun j ↦ Fin.elim0 j⟩
  let j₀ : Fin ℓ₁ := ⟨0, Nat.pos_of_ne_zero hℓ₁⟩
  let u : Fin τ → ZMod 2 := fun s ↦
    ∑ i : Fin ℓ₀, c i • TauCeti.binaryCyclicRingEquivFin m (a i j₀) ⟨(m - τ) + s.1, by omega⟩
  refine ⟨u, fun j t ↦ ?_⟩
  let b : TauCeti.BinaryCyclicRing m := ∑ i : Fin ℓ₀, c i • (a i j + a i j₀)
  have hb_dvd : (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly m b := by
    dsimp only [b]
    rw [map_sum]
    refine Finset.dvd_sum fun i _ ↦ ?_
    rw [map_smul, Polynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right (hdiv i j j₀) _
  have hb_zero : ∀ r : Fin (m - τ),
      TauCeti.binaryCyclicRingEquivFin m b ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le m τ)⟩ = 0 := by
    intro r
    dsimp only [b]
    simp only [map_sum, map_smul, map_add, Finset.sum_apply, Pi.smul_apply, Pi.add_apply,
      smul_add, Finset.sum_add_distrib]
    rw [hdep j r, hdep j₀ r, add_zero]
  have hb0 : b = 0 := eq_zero_of_dvd_X_pow_add_one_of_lt hτ hm hb_dvd hb_zero
  have hsum_t :
      (∑ i : Fin ℓ₀, c i • TauCeti.binaryCyclicRingEquivFin m (a i j) t) +
        (∑ i : Fin ℓ₀, c i • TauCeti.binaryCyclicRingEquivFin m (a i j₀) t) = 0 := by
    have hbt := congrFun (congrArg (TauCeti.binaryCyclicRingEquivFin m) hb0) t
    dsimp only [b] at hbt
    simpa only [map_sum, map_smul, map_add, Finset.sum_apply, Pi.smul_apply, Pi.add_apply,
      smul_add, Finset.sum_add_distrib, map_zero, Pi.zero_apply] using hbt
  have heq_t :
      (∑ i : Fin ℓ₀, c i • TauCeti.binaryCyclicRingEquivFin m (a i j) t) =
        ∑ i : Fin ℓ₀, c i • TauCeti.binaryCyclicRingEquivFin m (a i j₀) t := by
    rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at hsum_t
    exact hsum_t
  rw [heq_t]
  split_ifs with ht
  · exact hdep j₀ ⟨t.1, ht⟩
  · dsimp only [u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg (fun idx ↦ c i • TauCeti.binaryCyclicRingEquivFin m (a i j₀) idx)
      (Fin.ext (by dsimp only; omega))

/-- **Remark 3**: if each $a_{i,j}$ itself is divisible by $x^\tau + 1$, then
the shared tail $\mathbf{u}$ in Lemma 2 vanishes identically. -/
theorem remark_three {m τ ℓ₀ ℓ₁ : ℕ} [NeZero m] (hτ : 0 < τ) (hm : τ ≤ m)
    (a : Fin ℓ₀ → Fin ℓ₁ → TauCeti.BinaryCyclicRing m)
    (hdiv : ∀ i : Fin ℓ₀, ∀ j : Fin ℓ₁,
      (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly m (a i j))
    (c : Fin ℓ₀ → ZMod 2)
    (hdep : ∀ j : Fin ℓ₁, ∀ r : Fin (m - τ),
      (∑ i : Fin ℓ₀, c i • TauCeti.binaryCyclicRingEquivFin m (a i j)
        ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le m τ)⟩) = 0) :
    ∀ j : Fin ℓ₁, ∀ t : Fin m,
      (∑ i : Fin ℓ₀, c i • TauCeti.binaryCyclicRingEquivFin m (a i j) t) = 0 := by
  intro j t
  let b : TauCeti.BinaryCyclicRing m := ∑ i : Fin ℓ₀, c i • a i j
  have hb_dvd : (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly m b := by
    dsimp only [b]
    rw [map_sum]
    refine Finset.dvd_sum fun i _ ↦ ?_
    rw [map_smul, Polynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right (hdiv i j) _
  have hb_zero : ∀ r : Fin (m - τ),
      TauCeti.binaryCyclicRingEquivFin m b ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le m τ)⟩ = 0 := by
    intro r
    dsimp only [b]
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply] using hdep j r
  have hb0 : b = 0 := eq_zero_of_dvd_X_pow_add_one_of_lt hτ hm hb_dvd hb_zero
  have hbt := congrFun (congrArg (TauCeti.binaryCyclicRingEquivFin m) hb0) t
  dsimp only [b] at hbt
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, map_zero, Pi.zero_apply]
    using hbt

/-! ### Table I row-block matrices $\mathcal{B}(i, j)$ and $\mathcal{B}_\tau(i, j)$ (`tab:1`) -/

/-- The row-block matrix $\mathcal{B}(i, j) = (\mathcal{A}_{\tau,0}(v_{i,0}), \dots,
\mathcal{A}_{\tau,0}(v_{i,j-1}))$ of Table I for `j ≤ ℓ`. -/
noncomputable def rowBlockFull {m ℓ : ℕ} (τ : ℕ)
    (V : Matrix (Fin ℓ) (Fin ℓ) (TauCeti.BinaryCyclicRing m))
    (i : Fin ℓ) (j : ℕ) (hj : j ≤ ℓ) :
    Matrix (Fin (m - τ)) (Fin j × Fin m) (ZMod 2) :=
  Matrix.of fun r p ↦ truncCirculant m τ 0 (V i ⟨p.1.1, lt_of_lt_of_le p.1.2 hj⟩) r p.2

/-- Defining formula for `rowBlockFull`. -/
theorem rowBlockFull_def {m ℓ : ℕ} (τ : ℕ)
    (V : Matrix (Fin ℓ) (Fin ℓ) (TauCeti.BinaryCyclicRing m))
    (i : Fin ℓ) (j : ℕ) (hj : j ≤ ℓ) :
    rowBlockFull τ V i j hj =
      Matrix.of fun r p ↦ truncCirculant m τ 0 (V i ⟨p.1.1, lt_of_lt_of_le p.1.2 hj⟩) r p.2 := by
  rfl

/-- Entrywise evaluation of `rowBlockFull` via `truncCirculant`. -/
theorem rowBlockFull_apply_truncCirculant {m ℓ : ℕ} (τ : ℕ)
    (V : Matrix (Fin ℓ) (Fin ℓ) (TauCeti.BinaryCyclicRing m))
    (i : Fin ℓ) (j : ℕ) (hj : j ≤ ℓ) (r : Fin (m - τ)) (p : Fin j × Fin m) :
    rowBlockFull τ V i j hj r p =
      truncCirculant m τ 0 (V i ⟨p.1.1, lt_of_lt_of_le p.1.2 hj⟩) r p.2 := by rfl

@[simp, grind =]
theorem rowBlockFull_apply {m ℓ : ℕ} (τ : ℕ)
    (V : Matrix (Fin ℓ) (Fin ℓ) (TauCeti.BinaryCyclicRing m))
    (i : Fin ℓ) (j : ℕ) (hj : j ≤ ℓ) (r : Fin (m - τ)) (p : Fin j × Fin m) :
    rowBlockFull τ V i j hj r p =
      TauCeti.circLift m (V i ⟨p.1.1, lt_of_lt_of_le p.1.2 hj⟩)
        ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le m τ)⟩ p.2 := by
  rw [rowBlockFull_apply_truncCirculant, truncCirculant_apply]

/-- The truncated row-block matrix $\mathcal{B}_\tau(i, j) = (\mathcal{A}_{\tau,\tau}(v_{i,0}),
\dots, \mathcal{A}_{\tau,\tau}(v_{i,j-1}))$ of Table I for `j ≤ ℓ`. -/
noncomputable def rowBlockTrunc {m ℓ : ℕ} (τ : ℕ)
    (V : Matrix (Fin ℓ) (Fin ℓ) (TauCeti.BinaryCyclicRing m))
    (i : Fin ℓ) (j : ℕ) (hj : j ≤ ℓ) :
    Matrix (Fin (m - τ)) (Fin j × Fin (m - τ)) (ZMod 2) :=
  Matrix.of fun r p ↦ truncCirculant m τ τ (V i ⟨p.1.1, lt_of_lt_of_le p.1.2 hj⟩) r p.2

/-- Defining formula for `rowBlockTrunc`. -/
theorem rowBlockTrunc_def {m ℓ : ℕ} (τ : ℕ)
    (V : Matrix (Fin ℓ) (Fin ℓ) (TauCeti.BinaryCyclicRing m))
    (i : Fin ℓ) (j : ℕ) (hj : j ≤ ℓ) :
    rowBlockTrunc τ V i j hj =
      Matrix.of fun r p ↦ truncCirculant m τ τ (V i ⟨p.1.1, lt_of_lt_of_le p.1.2 hj⟩) r p.2 := by
  rfl

/-- Entrywise evaluation of `rowBlockTrunc` via `truncCirculant`. -/
theorem rowBlockTrunc_apply_truncCirculant {m ℓ : ℕ} (τ : ℕ)
    (V : Matrix (Fin ℓ) (Fin ℓ) (TauCeti.BinaryCyclicRing m))
    (i : Fin ℓ) (j : ℕ) (hj : j ≤ ℓ) (r : Fin (m - τ)) (p : Fin j × Fin (m - τ)) :
    rowBlockTrunc τ V i j hj r p =
      truncCirculant m τ τ (V i ⟨p.1.1, lt_of_lt_of_le p.1.2 hj⟩) r p.2 := by rfl

@[simp, grind =]
theorem rowBlockTrunc_apply {m ℓ : ℕ} (τ : ℕ)
    (V : Matrix (Fin ℓ) (Fin ℓ) (TauCeti.BinaryCyclicRing m))
    (i : Fin ℓ) (j : ℕ) (hj : j ≤ ℓ) (r : Fin (m - τ)) (p : Fin j × Fin (m - τ)) :
    rowBlockTrunc τ V i j hj r p =
      TauCeti.circLift m (V i ⟨p.1.1, lt_of_lt_of_le p.1.2 hj⟩)
        ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le m τ)⟩
        ⟨p.2.1, lt_of_lt_of_le p.2.2 (Nat.sub_le m τ)⟩ := by
  rw [rowBlockTrunc_apply_truncCirculant, truncCirculant_apply]

/-- Blockwise evaluation of `q ᵥ* rowBlockFull τ V i j hj`. -/
theorem vecMul_rowBlockFull_apply {m ℓ : ℕ} (τ : ℕ)
    (V : Matrix (Fin ℓ) (Fin ℓ) (TauCeti.BinaryCyclicRing m))
    (i : Fin ℓ) (j : ℕ) (hj : j ≤ ℓ)
    (q : Fin (m - τ) → ZMod 2) (k : Fin j) (c : Fin m) :
    (q ᵥ* rowBlockFull τ V i j hj) (k, c) =
      (q ᵥ* truncCirculant m τ 0 (V i ⟨k.1, lt_of_lt_of_le k.2 hj⟩)) c := by
  simp only [Matrix.vecMul, dotProduct, rowBlockFull_apply_truncCirculant]

/-- Blockwise evaluation of `q ᵥ* rowBlockTrunc τ V i j hj`. -/
theorem vecMul_rowBlockTrunc_apply {m ℓ : ℕ} (τ : ℕ)
    (V : Matrix (Fin ℓ) (Fin ℓ) (TauCeti.BinaryCyclicRing m))
    (i : Fin ℓ) (j : ℕ) (hj : j ≤ ℓ)
    (q : Fin (m - τ) → ZMod 2) (k : Fin j) (c : Fin (m - τ)) :
    (q ᵥ* rowBlockTrunc τ V i j hj) (k, c) =
      (q ᵥ* truncCirculant m τ τ (V i ⟨k.1, lt_of_lt_of_le k.2 hj⟩)) c := by
  simp only [Matrix.vecMul, dotProduct, rowBlockTrunc_apply_truncCirculant]

/-- Row-block decomposition of `q ᵥ* blockTruncCirculant ℓ ℓ m τ V` in terms of
`rowBlockTrunc τ V i ℓ le_rfl`. -/
theorem vecMul_blockTruncCirculant_apply {m ℓ : ℕ} (τ : ℕ)
    (V : Matrix (Fin ℓ) (Fin ℓ) (TauCeti.BinaryCyclicRing m))
    (q : Fin ℓ × Fin (m - τ) → ZMod 2) (k : Fin ℓ) (c : Fin (m - τ)) :
    (q ᵥ* blockTruncCirculant ℓ ℓ m τ V) (k, c) =
      ∑ i : Fin ℓ, ((fun r ↦ q (i, r)) ᵥ* rowBlockTrunc τ V i ℓ le_rfl) (k, c) := by
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, blockTruncCirculant_apply,
    rowBlockTrunc_apply_truncCirculant]

/-- Full row rank of a single block column `k` implies full row rank of
`rowBlockTrunc τ V i j hj`. -/
theorem vecMul_rowBlockTrunc_injective_of_col {m ℓ : ℕ} (τ : ℕ)
    (V : Matrix (Fin ℓ) (Fin ℓ) (TauCeti.BinaryCyclicRing m))
    (i : Fin ℓ) {j : ℕ} (hj : j ≤ ℓ) (k : Fin j)
    (hk : Function.Injective
      (truncCirculant m τ τ (V i ⟨k.1, lt_of_lt_of_le k.2 hj⟩)).vecMulLinear) :
    Function.Injective (rowBlockTrunc τ V i j hj).vecMulLinear := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  apply hk
  rw [Matrix.vecMulLinear_apply, map_zero]
  ext c
  have hkc := congrFun hq (k, c)
  rwa [Matrix.vecMulLinear_apply, vecMul_rowBlockTrunc_apply] at hkc

/-- Full row rank of a pair of block columns `(k₁, k₂)` implies full row rank of
`rowBlockTrunc τ V i j hj`. -/
theorem vecMul_rowBlockTrunc_injective_of_col_pair {m ℓ : ℕ} (τ : ℕ)
    (V : Matrix (Fin ℓ) (Fin ℓ) (TauCeti.BinaryCyclicRing m))
    (i : Fin ℓ) {j : ℕ} (hj : j ≤ ℓ) (k₁ k₂ : Fin j)
    (hk : Function.Injective
      (Matrix.fromCols
        (truncCirculant m τ τ (V i ⟨k₁.1, lt_of_lt_of_le k₁.2 hj⟩))
        (truncCirculant m τ τ (V i ⟨k₂.1, lt_of_lt_of_le k₂.2 hj⟩))).vecMulLinear) :
    Function.Injective (rowBlockTrunc τ V i j hj).vecMulLinear := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  apply hk
  rw [Matrix.vecMulLinear_apply, map_zero]
  ext (c | c)
  · have h1 := congrFun hq (k₁, c)
    rw [Matrix.vecMulLinear_apply, vecMul_rowBlockTrunc_apply, Pi.zero_apply] at h1
    simpa [Matrix.vecMul, dotProduct] using h1
  · have h2 := congrFun hq (k₂, c)
    rw [Matrix.vecMulLinear_apply, vecMul_rowBlockTrunc_apply, Pi.zero_apply] at h2
    simpa [Matrix.vecMul, dotProduct] using h2

/-! ### Lemma 3: Square block rank criterion -/

/-- Invertibility of `(V.map (modBaseRingHom p τ)).det` in `BasePolyRing p τ` is equivalent to
$\gcd(\det(V_{\mathrm{poly}}), f_{p,\tau}(x)) = 1$ in $\mathbb{F}_2[x]$. -/
theorem isUnit_det_map_modBaseRingHom_iff_gcd {p τ ℓ : ℕ} (hp : 0 < p) (hτ : 0 < τ)
    (V : Matrix (Fin ℓ) (Fin ℓ) (TauCeti.BinaryCyclicRing (p * τ))) :
    IsUnit (V.map (modBaseRingHom p τ)).det ↔
      gcd (V.map (@auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩)).det
        (allOneStepPoly p τ) = 1 := by
  let _ : NeZero (p * τ) := ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩
  have hmap : V.map (modBaseRingHom p τ) =
      (V.map (auxToPoly (p * τ))).map (basePolyMk p τ) := by
    ext i j
    simp [modBaseRingHom_eq_mk_auxToPoly]
  have hdet : ((V.map (auxToPoly (p * τ))).map (basePolyMk p τ)).det =
      basePolyMk p τ (V.map (auxToPoly (p * τ))).det :=
    (RingHom.map_det (basePolyMk p τ).toRingHom (V.map (auxToPoly (p * τ)))).symm
  rw [hmap, hdet, isUnit_basePolyMk_iff_gcd_eq_one]

/-- Invertibility of `modBaseRingHom p τ V.det` is equivalent to
$\gcd(\mathrm{auxToPoly}(|V|), f_{p,\tau}(x)) = 1$ in $\mathbb{F}_2[x]$. -/
theorem isUnit_modBaseRingHom_det_iff_gcd {p τ ℓ : ℕ} (hp : 0 < p) (hτ : 0 < τ)
    (V : Matrix (Fin ℓ) (Fin ℓ) (TauCeti.BinaryCyclicRing (p * τ))) :
    IsUnit (V.map (modBaseRingHom p τ)).det ↔
      gcd (@auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩ V.det)
        (allOneStepPoly p τ) = 1 := by
  let _ : NeZero (p * τ) := ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩
  have hdet : (V.map (modBaseRingHom p τ)).det = modBaseRingHom p τ V.det :=
    (RingHom.map_det (modBaseRingHom p τ).toRingHom V).symm
  rw [hdet, modBaseRingHom_eq_mk_auxToPoly, isUnit_basePolyMk_iff_gcd_eq_one]

/-- For `1 × 1` block matrices, full row rank of `rowBlockTrunc τ V 0 1 le_rfl` gives
invertibility and injectivity of `blockTruncCirculant 1 1 m τ V`. -/
theorem blockTruncCirculant_one_injective (m τ : ℕ)
    (V : Matrix (Fin 1) (Fin 1) (TauCeti.BinaryCyclicRing m))
    (hrow : Function.Injective (rowBlockTrunc τ V 0 1 le_rfl).vecMulLinear) :
    Function.Injective (blockTruncCirculant 1 1 m τ V).mulVecLin := by
  have hvec : Function.Injective (blockTruncCirculant 1 1 m τ V).vecMul := by
    intro q₁ q₂ hq
    have hdiff : (q₁ - q₂) ᵥ* blockTruncCirculant 1 1 m τ V = 0 := by
      change (blockTruncCirculant 1 1 m τ V).vecMulLinear (q₁ - q₂) = 0
      rw [map_sub, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply]
      exact sub_eq_zero.mpr hq
    have h0 : (fun r ↦ (q₁ - q₂) (0, r)) = 0 := by
      apply hrow
      rw [Matrix.vecMulLinear_apply, map_zero]
      ext ⟨k, c⟩
      have hkc := congrFun hdiff (k, c)
      rw [vecMul_blockTruncCirculant_apply, Fin.sum_univ_one] at hkc
      exact hkc
    ext ⟨i, r⟩
    fin_cases i
    have hr := congrFun h0 r
    exact sub_eq_zero.mp hr
  exact Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.vecMul_injective_iff_isUnit.mp hvec)

/-- Unit corollary of `blockTruncCirculant_one_injective`. -/
theorem isUnit_blockTruncCirculant_one (m τ : ℕ)
    (V : Matrix (Fin 1) (Fin 1) (TauCeti.BinaryCyclicRing m))
    (hrow : Function.Injective (rowBlockTrunc τ V 0 1 le_rfl).vecMulLinear) :
    IsUnit (blockTruncCirculant 1 1 m τ V) :=
  Matrix.mulVec_injective_iff_isUnit.mp (blockTruncCirculant_one_injective m τ V hrow)

/-- Pairwise sum divisibility for `j < k` extends to all pairs `(j, k)` over `ZMod 2`. -/
theorem forall_dvd_auxToPoly_add_of_lt {m τ ℓ : ℕ} [NeZero m]
    (v : Fin ℓ → TauCeti.BinaryCyclicRing m)
    (hlt : ∀ j k : Fin ℓ, j < k →
      (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly m (v j + v k)) :
    ∀ j k : Fin ℓ, (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly m (v j + v k) := by
  intro j k
  rcases lt_trichotomy j k with h | rfl | h
  · exact hlt j k h
  · rw [TauCeti.binaryCyclicRing_add_self, map_zero]
    exact dvd_zero _
  · rw [add_comm (v j) (v k)]
    exact hlt k j h

/-- **Lemma 3**: the square block truncated circulant
$\mathcal{T}_{\ell,\ell,m}(V)$ ($m = p\tau$, $\ell \ge 2$) is nonsingular if:
1. $V$ has unit determinant over $\mathbb{R}_{p,\tau}$,
2. each row block $\mathcal{B}_\tau(i, \ell)$ has full row rank over $\mathbb{F}_2$, and
3. either every $v_{i,j}$ is divisible by $x^\tau + 1$, or $v_{0,j} = 1$ for all $j$ and every
   difference $v_{i,j} + v_{i,k}$ ($1 \le i < \ell$) is divisible by $x^\tau + 1$. -/
theorem blockTruncCirculant_injective_of_conds {p τ ℓ : ℕ}
    (hp : 0 < p) (hτ : 0 < τ) (hℓ : 2 ≤ ℓ)
    (V : Matrix (Fin ℓ) (Fin ℓ) (TauCeti.BinaryCyclicRing (p * τ)))
    (hV_unit : IsUnit (V.map (modBaseRingHom p τ)).det)
    (hrow : ∀ i : Fin ℓ, Function.Injective (rowBlockTrunc τ V i ℓ le_rfl).vecMulLinear)
    (hdiv :
      (∀ i j : Fin ℓ,
        (X ^ τ + 1 : (ZMod 2)[X]) ∣
          @auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩ (V i j)) ∨
      ((∀ j : Fin ℓ, V ⟨0, by omega⟩ j = 1) ∧
        ∀ i : Fin ℓ, 1 ≤ i.1 → ∀ j k : Fin ℓ,
          (X ^ τ + 1 : (ZMod 2)[X]) ∣
            @auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩ (V i j + V i k))) :
    Function.Injective (blockTruncCirculant ℓ ℓ (p * τ) τ V).mulVecLin := by
  let _ : NeZero (p * τ) := ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩
  have hm_le : τ ≤ p * τ := Nat.le_mul_of_pos_left τ hp
  have hτm : τ ∣ p * τ := dvd_mul_left τ p
  have hvec_lin : Function.Injective (blockTruncCirculant ℓ ℓ (p * τ) τ V).vecMulLinear := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    rw [Matrix.vecMulLinear_apply] at hq
    let qRow : Fin ℓ → Fin (p * τ - τ) → ZMod 2 := fun i r ↦ q (i, r)
    let qPoly : Fin ℓ → TauCeti.BinaryCyclicRing (p * τ) := fun i ↦
      Ideal.Quotient.mk (Ideal.span ({X ^ (p * τ) + 1} : Set (ZMod 2)[X]))
        (rowVecToPoly (p * τ) τ (qRow i))
    let a : Fin ℓ → Fin ℓ → TauCeti.BinaryCyclicRing (p * τ) := fun i j ↦ qPoly i * V i j
    have ha_coeff : ∀ i j : Fin ℓ, ∀ c : Fin (p * τ - τ),
        TauCeti.binaryCyclicRingEquivFin (p * τ) (a i j)
          ⟨c.1, lt_of_lt_of_le c.2 (Nat.sub_le (p * τ) τ)⟩ =
          (qRow i ᵥ* rowBlockTrunc τ V i ℓ le_rfl) (j, c) := by
      intro i j c
      rw [vecMul_rowBlockTrunc_apply, Fin.eta, vecMul_truncCirculant_eq_take]
      have hvec0 := congrFun (vecMul_truncCirculant_zero_eq (p * τ) τ (qRow i) (V i j))
        ⟨c.1, lt_of_lt_of_le c.2 (Nat.sub_le (p * τ) τ)⟩
      exact hvec0.symm
    have hdep : ∀ j : Fin ℓ, ∀ r : Fin (p * τ - τ),
        (∑ i : Fin ℓ, (1 : ZMod 2) • TauCeti.binaryCyclicRingEquivFin (p * τ) (a i j)
          ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le (p * τ) τ)⟩) = 0 := by
      intro j r
      simp only [one_smul, ha_coeff]
      have hjr := congrFun hq (j, r)
      rwa [vecMul_blockTruncCirculant_apply] at hjr
    let W : Matrix (Fin ℓ) (Fin ℓ) (BasePolyRing p τ) := V.map (modBaseRingHom p τ)
    have hWT_unit : IsUnit Wᵀ.det := by
      rw [Matrix.det_transpose]
      exact hV_unit
    let x : Fin ℓ → BasePolyRing p τ := fun i ↦
      basePolyMk p τ (rowVecToPoly (p * τ) τ (qRow i))
    have hx_eq_mod : ∀ i : Fin ℓ, modBaseRingHom p τ (qPoly i) = x i := fun i ↦ by
      dsimp only [qPoly, x]
      exact modBaseRingHom_mk p τ _
    have hq_zero_of_x : ∀ i : Fin ℓ, x i = 0 → qRow i = 0 := fun i hi ↦
      (basePolyMk_rowVecToPoly_eq_zero_iff hp hτ).mp hi
    rcases hdiv with hdiv_single | ⟨hrow0, hdiv_pair⟩
    · have ha_dvd : ∀ i j : Fin ℓ,
          (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly (p * τ) (a i j) := fun i j ↦
        dvd_X_pow_add_one_auxToPoly_mul_left hτm (qPoly i) (hdiv_single i j)
      have ha_all0 := remark_three hτ hm_le a ha_dvd (fun _ ↦ 1) hdep
      have ha_ring0 : ∀ j : Fin ℓ, ∑ i : Fin ℓ, a i j = 0 := by
        intro j
        apply (TauCeti.binaryCyclicRingEquivFin (p * τ)).injective
        ext t
        simpa using ha_all0 j t
      have hWTx : Wᵀ *ᵥ x = 0 := by
        ext j
        have hm0 := congrArg (modBaseRingHom p τ) (ha_ring0 j)
        rw [map_sum, map_zero] at hm0
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, W, Matrix.map_apply,
          Pi.zero_apply]
        rw [← hm0]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [a]
        rw [map_mul, hx_eq_mod i, mul_comm]
      have hx0 : x = 0 := by
        calc
          x = (Wᵀ⁻¹ * Wᵀ) *ᵥ x := by rw [Matrix.nonsing_inv_mul _ hWT_unit, Matrix.one_mulVec]
          _ = Wᵀ⁻¹ *ᵥ (Wᵀ *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hWTx, Matrix.mulVec_zero]
      ext ⟨i, r⟩
      have hqi := hq_zero_of_x i (congrFun hx0 i)
      exact congrFun hqi r
    · let zeroFin : Fin ℓ := ⟨0, by omega⟩
      have hrow0' : ∀ j : Fin ℓ, V zeroFin j = 1 := hrow0
      have ha_dvd_pair : ∀ i j k : Fin ℓ,
          (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly (p * τ) (a i j + a i k) := by
        intro i j k
        by_cases hi : i.1 = 0
        · have hi0 : i = zeroFin := Fin.ext hi
          subst hi0
          dsimp only [a]
          rw [hrow0' j, hrow0' k, mul_one, TauCeti.binaryCyclicRing_add_self, map_zero]
          exact dvd_zero _
        · have hi1 : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.mpr hi
          dsimp only [a]
          rw [← mul_add]
          exact dvd_X_pow_add_one_auxToPoly_mul_left hτm (qPoly i) (hdiv_pair i hi1 j k)
      obtain ⟨u, hu⟩ := lemma_three hτ hm_le a ha_dvd_pair (fun _ ↦ 1) hdep
      have hdiff_zero : ∀ j : Fin ℓ,
          (∑ i : Fin ℓ, if i = zeroFin then 0 else a i j + a i zeroFin) = 0 := by
        intro j
        have hsum_eq :
            (∑ i : Fin ℓ, if i = zeroFin then 0 else a i j + a i zeroFin) =
              ∑ i : Fin ℓ, (a i j + a i zeroFin) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with hi
          · subst hi
            dsimp only [a]
            rw [hrow0' j, hrow0' zeroFin, mul_one, TauCeti.binaryCyclicRing_add_self]
          · rfl
        rw [hsum_eq]
        apply (TauCeti.binaryCyclicRingEquivFin (p * τ)).injective
        ext t
        have h1 := hu j t
        have h2 := hu zeroFin t
        simp only [one_smul] at h1 h2
        simp only [map_sum, map_add, Finset.sum_apply, Pi.add_apply, Finset.sum_add_distrib,
          map_zero, Pi.zero_apply]
        rw [h1, h2]
        split_ifs <;> simp [CharTwo.add_self_eq_zero]
      let U : Matrix (Fin ℓ) (Fin ℓ) (BasePolyRing p τ) := Matrix.of fun k i ↦
        if k = i then 1 else if k = zeroFin then W i zeroFin else 0
      have hUU : U * U = 1 := by
        ext k i
        simp only [Matrix.mul_apply, Matrix.one_apply]
        by_cases hk : k = zeroFin
        · subst hk
          by_cases hi : i = zeroFin
          · subst hi
            rw [Finset.sum_eq_single zeroFin]
            · simp [U]
            · intro r _ hr
              simp [U, hr, Ne.symm hr]
            · intro hmem
              exact absurd (Finset.mem_univ zeroFin) hmem
          · have hsub : (∑ r : Fin ℓ, U zeroFin r * U r i) =
                U zeroFin zeroFin * U zeroFin i + U zeroFin i * U i i := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroFin),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
              have hrest : ∑ r ∈ (Finset.univ.erase zeroFin).erase i,
                  U zeroFin r * U r i = 0 := by
                refine Finset.sum_eq_zero fun r hr ↦ ?_
                have hr0 : r ≠ zeroFin := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
                have hri : r ≠ i := (Finset.mem_erase.mp hr).1
                simp [U, hr0, hri]
              rw [hrest, add_zero]
            rw [hsub]
            simp [U, Ne.symm hi]
        · rw [Finset.sum_eq_single k]
          · simp [U, hk]
          · intro r _ hr
            simp [U, hk, Ne.symm hr]
          · intro hmem
            exact absurd (Finset.mem_univ k) hmem
      have hW0 : ∀ j : Fin ℓ, W zeroFin j = 1 := fun j ↦ by
        simp only [W, Matrix.map_apply, hrow0' j, map_one]
      let x' : Fin ℓ → BasePolyRing p τ := fun i ↦ if i = zeroFin then 0 else x i
      have hWTUx : (Wᵀ * U) *ᵥ x' = 0 := by
        ext j
        have hrow_WTU : ∀ i : Fin ℓ, (Wᵀ * U) j i =
            if i = zeroFin then 1 else W i j + W i zeroFin := by
          intro i
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          by_cases hi : i = zeroFin
          · subst hi
            rw [Finset.sum_eq_single zeroFin]
            · simp [U, hW0 j]
            · intro k _ hk
              simp [U, hk]
            · intro hmem
              exact absurd (Finset.mem_univ zeroFin) hmem
          · have hsub : (∑ k : Fin ℓ, W k j * U k i) =
                W zeroFin j * U zeroFin i + W i j * U i i := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroFin),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
              have hrest : ∑ k ∈ (Finset.univ.erase zeroFin).erase i, W k j * U k i = 0 := by
                refine Finset.sum_eq_zero fun k hk ↦ ?_
                have hk0 : k ≠ zeroFin := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                have hki : k ≠ i := (Finset.mem_erase.mp hk).1
                simp [U, hk0, hki]
              rw [hrest, add_zero]
            rw [hsub, ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
            simp [U, Ne.symm hi, hW0 j]
            ring
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hrow_WTU]
        have hm0 := congrArg (modBaseRingHom p τ) (hdiff_zero j)
        rw [map_sum, map_zero] at hm0
        rw [← hm0]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [x']
        split_ifs with hi
        · simp
        · dsimp only [a]
          rw [map_add, map_mul, map_mul, hx_eq_mod i]
          simp only [W, Matrix.map_apply]
          ring
      have hx'0 : x' = 0 := by
        calc
          x' = ((U * Wᵀ⁻¹) * (Wᵀ * U)) *ᵥ x' := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ⁻¹ Wᵀ U,
              Matrix.nonsing_inv_mul _ hWT_unit, Matrix.one_mul, hUU, Matrix.one_mulVec]
          _ = (U * Wᵀ⁻¹) *ᵥ ((Wᵀ * U) *ᵥ x') := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hWTUx, Matrix.mulVec_zero]
      have hq_nonzero : ∀ i : Fin ℓ, i ≠ zeroFin → qRow i = 0 := fun i hi ↦
        hq_zero_of_x i (by simpa [x', hi] using congrFun hx'0 i)
      have hq0_row : qRow zeroFin = 0 := by
        apply hrow zeroFin
        rw [Matrix.vecMulLinear_apply, map_zero]
        ext ⟨j, c⟩
        have hjc := congrFun hq (j, c)
        rw [Pi.zero_apply, vecMul_blockTruncCirculant_apply, Finset.sum_eq_single zeroFin] at hjc
        · exact hjc
        · intro i _ hi
          have hqi : (fun r ↦ q (i, r)) = 0 := hq_nonzero i hi
          rw [hqi, Matrix.zero_vecMul, Pi.zero_apply]
        · intro hmem
          exact absurd (Finset.mem_univ zeroFin) hmem
      ext ⟨i, r⟩
      by_cases hi : i = zeroFin
      · subst hi
        exact congrFun hq0_row r
      · exact congrFun (hq_nonzero i hi) r
  exact Matrix.mulVec_injective_iff_isUnit.mpr
    (Matrix.vecMul_injective_iff_isUnit.mp hvec_lin)

/-- Unit corollary of `blockTruncCirculant_injective_of_conds`. -/
theorem isUnit_blockTruncCirculant {p τ ℓ : ℕ}
    (hp : 0 < p) (hτ : 0 < τ) (hℓ : 2 ≤ ℓ)
    (V : Matrix (Fin ℓ) (Fin ℓ) (TauCeti.BinaryCyclicRing (p * τ)))
    (hV_unit : IsUnit (V.map (modBaseRingHom p τ)).det)
    (hrow : ∀ i : Fin ℓ, Function.Injective (rowBlockTrunc τ V i ℓ le_rfl).vecMulLinear)
    (hdiv :
      (∀ i j : Fin ℓ,
        (X ^ τ + 1 : (ZMod 2)[X]) ∣
          @auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩ (V i j)) ∨
      ((∀ j : Fin ℓ, V ⟨0, by omega⟩ j = 1) ∧
        ∀ i : Fin ℓ, 1 ≤ i.1 → ∀ j k : Fin ℓ,
          (X ^ τ + 1 : (ZMod 2)[X]) ∣
            @auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩ (V i j + V i k))) :
    IsUnit (blockTruncCirculant ℓ ℓ (p * τ) τ V) :=
  Matrix.mulVec_injective_iff_isUnit.mp
    (blockTruncCirculant_injective_of_conds hp hτ hℓ V hV_unit hrow hdiv)

/-! ### Lemma 4: Full row rank of truncated circulants via $\gcd$ -/

/-- **Lemma 4, part 1**: if $\gcd(a, x^{p\tau} + 1) = x^\tau + 1$, then
$\mathcal{A}_{\tau,\tau}(a)$ has full row rank over $\mathbb{F}_2$. -/
theorem truncCirculant_fullRowRank_of_gcd {p τ : ℕ} (hp : 0 < p) (hτ : 0 < τ)
    (a : TauCeti.BinaryCyclicRing (p * τ))
    (hgcd :
      gcd (@auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩ a) (X ^ (p * τ) + 1) =
        X ^ τ + 1) :
    Function.Injective (truncCirculant (p * τ) τ τ a).vecMulLinear := by
  let _ : NeZero (p * τ) := ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩
  have hm_le : τ ≤ p * τ := Nat.le_mul_of_pos_left τ hp
  have hτm : τ ∣ p * τ := dvd_mul_left τ p
  rw [injective_iff_map_eq_zero]
  intro q hq
  rw [Matrix.vecMulLinear_apply] at hq
  let Q : (ZMod 2)[X] := rowVecToPoly (p * τ) τ q
  let b : TauCeti.BinaryCyclicRing (p * τ) :=
    Ideal.Quotient.mk (Ideal.span ({X ^ (p * τ) + 1} : Set (ZMod 2)[X])) Q * a
  have ha_dvd : (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly (p * τ) a := by
    rw [← hgcd]
    exact GCDMonoid.gcd_dvd_left _ _
  have hb_dvd : (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly (p * τ) b :=
    dvd_X_pow_add_one_auxToPoly_mul_left hτm _ ha_dvd
  have hb_zero : ∀ r : Fin (p * τ - τ),
      TauCeti.binaryCyclicRingEquivFin (p * τ) b
        ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le (p * τ) τ)⟩ = 0 := by
    intro r
    have hvec0 := congrFun (vecMul_truncCirculant_zero_eq (p * τ) τ q a)
      ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le (p * τ) τ)⟩
    rw [← vecMul_truncCirculant_eq_take] at hvec0
    exact hvec0.symm.trans (congrFun hq r)
  have hb0 : b = 0 := eq_zero_of_dvd_X_pow_add_one_of_lt hτ hm_le hb_dvd hb_zero
  have hdvd_full : (X ^ (p * τ) + 1 : (ZMod 2)[X]) ∣ Q * auxToPoly (p * τ) a := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_mul, mk_auxToPoly]
    exact hb0
  have hd_ne : (X ^ τ + 1 : (ZMod 2)[X]) ≠ 0 := by
    intro h0
    have hdeg := degree_X_pow_add_one hτ
    rw [h0, degree_zero] at hdeg
    exact absurd hdeg (by simp)
  set A₀ : (ZMod 2)[X] := auxToPoly (p * τ) a / (X ^ τ + 1)
  have hA_eq : (X ^ τ + 1 : (ZMod 2)[X]) * A₀ = auxToPoly (p * τ) a :=
    EuclideanDomain.mul_div_cancel' hd_ne ha_dvd
  have hdvd_f : allOneStepPoly p τ ∣ Q * A₀ := by
    have hmul_dvd : (X ^ τ + 1 : (ZMod 2)[X]) * allOneStepPoly p τ ∣
        (X ^ τ + 1 : (ZMod 2)[X]) * (Q * A₀) := by
      calc
        (X ^ τ + 1 : (ZMod 2)[X]) * allOneStepPoly p τ
            = X ^ (p * τ) + 1 := mul_allOneStepPoly p τ
        _ ∣ Q * auxToPoly (p * τ) a := hdvd_full
        _ = (X ^ τ + 1 : (ZMod 2)[X]) * (Q * A₀) := by rw [← hA_eq]; ring
    exact (mul_dvd_mul_iff_left hd_ne).mp hmul_dvd
  have hcop : IsCoprime A₀ (allOneStepPoly p τ) := by
    rw [isCoprime_iff_gcd_eq_one_zmod_two, gcd_eq_iff_dvd_zmod_two]
    refine ⟨one_dvd _, one_dvd _, fun e heA heF ↦ ?_⟩
    have hed1 : (X ^ τ + 1 : (ZMod 2)[X]) * e ∣ auxToPoly (p * τ) a := by
      rw [← hA_eq]
      exact mul_dvd_mul_left _ heA
    have hed2 : (X ^ τ + 1 : (ZMod 2)[X]) * e ∣ X ^ (p * τ) + 1 := by
      rw [← mul_allOneStepPoly p τ]
      exact mul_dvd_mul_left _ heF
    have hed : (X ^ τ + 1 : (ZMod 2)[X]) * e ∣ X ^ τ + 1 := by
      calc
        (X ^ τ + 1 : (ZMod 2)[X]) * e
            ∣ gcd (auxToPoly (p * τ) a) (X ^ (p * τ) + 1) := GCDMonoid.dvd_gcd hed1 hed2
        _ = X ^ τ + 1 := hgcd
    conv_rhs at hed => rw [← mul_one (X ^ τ + 1 : (ZMod 2)[X])]
    exact (mul_dvd_mul_iff_left hd_ne).mp hed
  have hdvd_Q : allOneStepPoly p τ ∣ Q := hcop.symm.dvd_of_dvd_mul_right hdvd_f
  have hQ0 : Q = 0 := by
    by_contra hQne
    have hle := degree_le_of_dvd hdvd_Q hQne
    have hdeg_f := degree_allOneStepPoly hp hτ
    have hdeg_Q := degree_rowVecToPoly_lt (p * τ) τ q
    have hsub : p * τ - τ = (p - 1) * τ := by
      rw [Nat.sub_mul, one_mul]
    rw [hsub] at hdeg_Q
    rw [hdeg_f] at hle
    exact not_lt_of_ge hle hdeg_Q
  exact (rowVecToPoly_eq_zero_iff (p * τ) τ).mp hQ0

/-- Square-matrix invertibility corollary of `truncCirculant_fullRowRank_of_gcd`. -/
theorem isUnit_truncCirculant_of_gcd {p τ : ℕ} (hp : 0 < p) (hτ : 0 < τ)
    (a : TauCeti.BinaryCyclicRing (p * τ))
    (hgcd :
      gcd (@auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩ a) (X ^ (p * τ) + 1) =
        X ^ τ + 1) :
    IsUnit (truncCirculant (p * τ) τ τ a) :=
  Matrix.vecMul_injective_iff_isUnit.mp (truncCirculant_fullRowRank_of_gcd hp hτ a hgcd)

/-- **Lemma 4, part 2**: if $\gcd(a + b, x^{p\tau} + 1) = x^\tau + 1$, then
$(\mathcal{A}_{\tau,\tau}(a) \mid \mathcal{A}_{\tau,\tau}(b))$ has full row rank over
$\mathbb{F}_2$. -/
theorem truncCirculant_pair_fullRowRank_of_gcd {p τ : ℕ} (hp : 0 < p) (hτ : 0 < τ)
    (a b : TauCeti.BinaryCyclicRing (p * τ))
    (hgcd :
      gcd (@auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩ (a + b)) (X ^ (p * τ) + 1) =
        X ^ τ + 1) :
    Function.Injective
      (Matrix.fromCols
        (truncCirculant (p * τ) τ τ a) (truncCirculant (p * τ) τ τ b)).vecMulLinear := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  rw [Matrix.vecMulLinear_apply] at hq
  apply truncCirculant_fullRowRank_of_gcd hp hτ (a + b) hgcd
  rw [Matrix.vecMulLinear_apply, map_zero, map_add, Matrix.vecMul_add]
  ext c
  have h1 : (q ᵥ* truncCirculant (p * τ) τ τ a) c = 0 := by
    simpa [Matrix.vecMul, dotProduct] using congrFun hq (Sum.inl c)
  have h2 : (q ᵥ* truncCirculant (p * τ) τ τ b) c = 0 := by
    simpa [Matrix.vecMul, dotProduct] using congrFun hq (Sum.inr c)
  simp [h1, h2]

/-- General `gcd` criterion in $\mathbb{F}_2[x]$ for `X ^ (p * τ) + 1`. -/
theorem gcd_X_pow_add_one_eq_iff {p τ : ℕ} (hτ : 0 < τ) (f : (ZMod 2)[X]) :
    ((X ^ τ + 1 : (ZMod 2)[X]) ∣ f ∧ IsCoprime (f / (X ^ τ + 1)) (allOneStepPoly p τ)) ↔
      gcd f (X ^ (p * τ) + 1) = X ^ τ + 1 := by
  have hd_ne : (X ^ τ + 1 : (ZMod 2)[X]) ≠ 0 := by
    intro h0
    have hdeg := degree_X_pow_add_one hτ
    rw [h0, degree_zero] at hdeg
    exact absurd hdeg (by simp)
  constructor
  · rintro ⟨hdvd, hcop⟩
    have hf_eq : (X ^ τ + 1 : (ZMod 2)[X]) * (f / (X ^ τ + 1)) = f :=
      EuclideanDomain.mul_div_cancel' hd_ne hdvd
    rw [gcd_eq_iff_dvd_zmod_two]
    refine ⟨hdvd, ?_, fun e hef hex ↦ ?_⟩
    · rw [← mul_allOneStepPoly p τ]
      exact dvd_mul_right _ _
    · obtain ⟨u, v, huv⟩ := hcop
      have hbez : u * f + v * (X ^ (p * τ) + 1) = X ^ τ + 1 := by
        calc
          u * f + v * (X ^ (p * τ) + 1)
              = u * ((X ^ τ + 1) * (f / (X ^ τ + 1))) +
                  v * ((X ^ τ + 1) * allOneStepPoly p τ) := by
                rw [hf_eq, mul_allOneStepPoly p τ]
          _ = (X ^ τ + 1) * (u * (f / (X ^ τ + 1)) + v * allOneStepPoly p τ) := by ring
          _ = X ^ τ + 1 := by rw [huv, mul_one]
      rw [← hbez]
      exact dvd_add (dvd_mul_of_dvd_right hef u) (dvd_mul_of_dvd_right hex v)
  · intro hgcd
    have hdvd : (X ^ τ + 1 : (ZMod 2)[X]) ∣ f := by
      rw [← hgcd]
      exact GCDMonoid.gcd_dvd_left _ _
    refine ⟨hdvd, ?_⟩
    have hf_eq : (X ^ τ + 1 : (ZMod 2)[X]) * (f / (X ^ τ + 1)) = f :=
      EuclideanDomain.mul_div_cancel' hd_ne hdvd
    rw [isCoprime_iff_gcd_eq_one_zmod_two, gcd_eq_iff_dvd_zmod_two]
    refine ⟨one_dvd _, one_dvd _, fun e he1 he2 ↦ ?_⟩
    have hed1 : (X ^ τ + 1 : (ZMod 2)[X]) * e ∣ f := by
      rw [← hf_eq]
      exact mul_dvd_mul_left _ he1
    have hed2 : (X ^ τ + 1 : (ZMod 2)[X]) * e ∣ X ^ (p * τ) + 1 := by
      rw [← mul_allOneStepPoly p τ]
      exact mul_dvd_mul_left _ he2
    have hed : (X ^ τ + 1 : (ZMod 2)[X]) * e ∣ X ^ τ + 1 := by
      calc
        (X ^ τ + 1 : (ZMod 2)[X]) * e
            ∣ gcd f (X ^ (p * τ) + 1) := GCDMonoid.dvd_gcd hed1 hed2
        _ = X ^ τ + 1 := hgcd
    conv_rhs at hed => rw [← mul_one (X ^ τ + 1 : (ZMod 2)[X])]
    exact (mul_dvd_mul_iff_left hd_ne).mp hed

/-- Divisibility and coprimality characterization of $\gcd(\mathrm{auxToPoly}(a), x^{p\tau} + 1)
= x^\tau + 1$. -/
theorem gcd_auxToPoly_X_pow_add_one_eq_iff {p τ : ℕ} (hp : Odd p) (hτ : 0 < τ)
    (a : TauCeti.BinaryCyclicRing (p * τ)) :
    ((X ^ τ + 1 : (ZMod 2)[X]) ∣
          @auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.pos.ne' hτ.ne'⟩ a ∧
        IsCoprime
          (@auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.pos.ne' hτ.ne'⟩ a / (X ^ τ + 1))
          (allOneStepPoly p τ)) ↔
      gcd (@auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.pos.ne' hτ.ne'⟩ a) (X ^ (p * τ) + 1) =
        X ^ τ + 1 :=
  gcd_X_pow_add_one_eq_iff hτ _

/-- For odd $p$, $\gcd(\mathrm{auxToPoly}(a), x^{p\tau} + 1) = x^\tau + 1$ holds if and only if
$(x^\tau + 1) \mid \mathrm{auxToPoly}(a)$ and $\pi_{p,\tau}(a)$ is a unit in
$\mathbb{R}_{p,\tau}$. -/
theorem isUnit_modBaseRingHom_and_dvd_iff_gcd {p τ : ℕ} (hp : Odd p) (hτ : 0 < τ)
    (a : TauCeti.BinaryCyclicRing (p * τ)) :
    ((X ^ τ + 1 : (ZMod 2)[X]) ∣
          @auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.pos.ne' hτ.ne'⟩ a ∧
        IsUnit (modBaseRingHom p τ a)) ↔
      gcd (@auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.pos.ne' hτ.ne'⟩ a) (X ^ (p * τ) + 1) =
        X ^ τ + 1 := by
  let _ : NeZero (p * τ) := ⟨Nat.mul_ne_zero hp.pos.ne' hτ.ne'⟩
  have hd_ne : (X ^ τ + 1 : (ZMod 2)[X]) ≠ 0 := by
    intro h0
    have hdeg := degree_X_pow_add_one hτ
    rw [h0, degree_zero] at hdeg
    exact absurd hdeg (by simp)
  rw [← gcd_auxToPoly_X_pow_add_one_eq_iff hp hτ a, modBaseRingHom_eq_mk_auxToPoly,
    isUnit_basePolyMk_iff_isCoprime]
  refine and_congr_right fun hdvd ↦ ?_
  have hdiv_eq : (X ^ τ + 1 : (ZMod 2)[X]) * (auxToPoly (p * τ) a / (X ^ τ + 1)) =
      auxToPoly (p * τ) a := EuclideanDomain.mul_div_cancel' hd_ne hdvd
  have hcop_d := isCoprime_X_pow_add_one_allOneStepPoly hp τ
  conv_lhs => rw [← hdiv_eq, IsCoprime.mul_left_iff]
  simp [hcop_d]

/-- Multiplying a unit in $\mathbb{R}_{p,\tau}$ ($p$ odd) by $x^\tau + 1$ produces an element
$a \in \mathbb{R}$ satisfying $\gcd(\mathrm{auxToPoly}(a), x^{p\tau} + 1) = x^\tau + 1$. -/
theorem gcd_auxToPoly_mul_shift_eq_of_isUnit {p τ : ℕ} (hp : Odd p) (hτ : 0 < τ)
    {q : TauCeti.BinaryCyclicRing (p * τ)} (hq : IsUnit (modBaseRingHom p τ q)) :
    gcd (@auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.pos.ne' hτ.ne'⟩
        (Ideal.Quotient.mk (Ideal.span ({X ^ (p * τ) + 1} : Set (ZMod 2)[X]))
          (X ^ τ + 1) * q))
        (X ^ (p * τ) + 1) =
      X ^ τ + 1 := by
  let _ : NeZero (p * τ) := ⟨Nat.mul_ne_zero hp.pos.ne' hτ.ne'⟩
  let d : TauCeti.BinaryCyclicRing (p * τ) :=
    Ideal.Quotient.mk (Ideal.span ({X ^ (p * τ) + 1} : Set (ZMod 2)[X])) (X ^ τ + 1)
  rw [← isUnit_modBaseRingHom_and_dvd_iff_gcd hp hτ (d * q)]
  refine ⟨?_, ?_⟩
  · have hmk : Ideal.Quotient.mk (Ideal.span ({X ^ (p * τ) + 1} : Set (ZMod 2)[X]))
        ((X ^ τ + 1) * auxToPoly (p * τ) q) = d * q := by
      rw [map_mul, mk_auxToPoly]
    exact (div_X_pow_add_one_auxToPoly_iff (dvd_mul_left τ p) (d * q) hmk).mpr
      (dvd_mul_right _ _)
  · rw [map_mul]
    have hd_unit : IsUnit (modBaseRingHom p τ d) := by
      dsimp only [d]
      rw [modBaseRingHom_mk, isUnit_basePolyMk_iff_isCoprime]
      exact isCoprime_X_pow_add_one_allOneStepPoly hp τ
    exact hd_unit.mul hq

end Papers.arxiv_2310_08271
