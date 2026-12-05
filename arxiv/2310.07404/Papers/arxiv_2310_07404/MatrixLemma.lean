module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minchan Kang, "Integral periodic orbits on
   affine spaces", arXiv:2310.07404 (v1), https://arxiv.org/abs/2310.07404v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable

/-!
# Matrix Order Bound over Prime Fields

This module formalizes the finite-field matrix power order lemma for square matrices over
$\mathbb{F}_p$ (`ZMod p` for prime $p$), characterizing matrices diagonalizable over $\mathbb{F}_p$
with eigenvalues in $\{0, 1\}$ as idempotent matrices and bounding the minimal positive exponent $g$
for which $A^g$ has this property by $p^N - 1$.

## Main declarations

* `Papers.arxiv_2310_07404.IsDiagZeroOne`, `Papers.arxiv_2310_07404.isDiagZeroOne_def`,
  `Papers.arxiv_2310_07404.isDiagZeroOne_iff`: predicate for an $N \times N$ matrix over
  $\mathbb{F}_p$ to be diagonalizable over $\mathbb{F}_p$ with spectrum contained in $\{0, 1\}$.
* `Papers.arxiv_2310_07404.isDiagZeroOne_iff_isIdempotentElem`: equivalence between
  `IsDiagZeroOne B` and `IsIdempotentElem B`.
* `Papers.arxiv_2310_07404.exists_pow_isDiagZeroOne_le`: existence of $1 \le g \le p^N - 1$ such
  that `IsDiagZeroOne (A ^ g)` when $0 < N$.
* `Papers.arxiv_2310_07404.matrixOrderG`, `Papers.arxiv_2310_07404.matrixOrderG_pos`,
  `Papers.arxiv_2310_07404.isDiagZeroOne_pow_matrixOrderG`,
  `Papers.arxiv_2310_07404.isIdempotentElem_pow_matrixOrderG`,
  `Papers.arxiv_2310_07404.matrixOrderG_min`, `Papers.arxiv_2310_07404.matrixOrderG_le`: the
  minimal positive exponent $g(A)$ and its upper bound $g(A) \le p^N - 1$.
* `Papers.arxiv_2310_07404.dvd_matrixOrderG_of_min_pow_mulVec_eq`: any minimal positive $d$ with
  $A^d v = v$ divides $g(A)$.
* `Papers.arxiv_2310_07404.sharpnessMatrixFinTwo`,
  `Papers.arxiv_2310_07404.sharpnessMatrixFinTwo_def`,
  `Papers.arxiv_2310_07404.sharpnessMatrixFinTwo_apply`,
  `Papers.arxiv_2310_07404.matrixOrderG_sharp_fin2_zmod2`: sharpness witness for $N = 2$, $p = 2$
  achieving $g(A) = 3 = 2^2 - 1$.

## Source correspondence

`main.tex` (`arXiv:2310.07404v1`):
* Section 2 (`Reduction Modulo Prime`, , lines 202–220):
  `IsDiagZeroOne`, `isDiagZeroOne_iff_isIdempotentElem`, `exists_pow_isDiagZeroOne_le`,
  `matrixOrderG`, `matrixOrderG_pos`, `isDiagZeroOne_pow_matrixOrderG`,
  `isIdempotentElem_pow_matrixOrderG`, `matrixOrderG_min`, `matrixOrderG_le`.
* Section 2 (period divisibility step in proof of , lines 263–269):
  `dvd_matrixOrderG_of_min_pow_mulVec_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2310_07404

/-! ### 1. Diagonalizability with Eigenvalues in `{0, 1}` and Idempotence -/

section DiagZeroOne

/-- An `N × N` matrix `B` over `ZMod p` satisfies `IsDiagZeroOne` when it is diagonalizable over
`ZMod p` and its spectrum is contained in `{0, 1}`. -/
def IsDiagZeroOne {N p : ℕ} [Fact p.Prime] (B : Matrix (Fin N) (Fin N) (ZMod p)) : Prop :=
  B.IsDiagonalizable ∧ spectrum (ZMod p) B ⊆ ({0, 1} : Set (ZMod p))

/-- Definitional characterization of `IsDiagZeroOne`. -/
lemma isDiagZeroOne_def {N p : ℕ} [Fact p.Prime] (B : Matrix (Fin N) (Fin N) (ZMod p)) :
    IsDiagZeroOne B = (B.IsDiagonalizable ∧ spectrum (ZMod p) B ⊆ ({0, 1} : Set (ZMod p))) :=
  rfl

/-- Unfolding equivalence for `IsDiagZeroOne`. -/
@[simp, grind =]
theorem isDiagZeroOne_iff {N p : ℕ} [Fact p.Prime] {B : Matrix (Fin N) (Fin N) (ZMod p)} :
    IsDiagZeroOne B ↔ B.IsDiagonalizable ∧ spectrum (ZMod p) B ⊆ ({0, 1} : Set (ZMod p)) :=
  Iff.rfl

/-- A square matrix over `ZMod p` is diagonalizable with spectrum in `{0, 1}` if and only if it
is idempotent (`B * B = B`). -/
theorem isDiagZeroOne_iff_isIdempotentElem {N p : ℕ} [Fact p.Prime]
    (B : Matrix (Fin N) (Fin N) (ZMod p)) :
    IsDiagZeroOne B ↔ IsIdempotentElem B := by
  classical
  have hprod :
      Polynomial.aeval B
          (∏ μ ∈ ({0, 1} : Finset (ZMod p)), (Polynomial.X - Polynomial.C μ)) =
        B * B - B := by
    rw [Finset.prod_pair (zero_ne_one : (0 : ZMod p) ≠ 1)]
    have hpoly :
        (Polynomial.X - Polynomial.C (0 : ZMod p)) *
            (Polynomial.X - Polynomial.C (1 : ZMod p)) =
          Polynomial.X ^ 2 - Polynomial.X := by
      simp only [map_zero, map_one]
      ring
    rw [hpoly, map_sub, map_pow, Polynomial.aeval_X, sq]
  have hset : (({0, 1} : Finset (ZMod p)) : Set (ZMod p)) = ({0, 1} : Set (ZMod p)) := by
    simp
  constructor
  · intro h
    rw [isDiagZeroOne_iff, ← hset, ← Matrix.aeval_prod_X_sub_C_eq_zero_iff, hprod,
      sub_eq_zero] at h
    exact h
  · intro h
    refine ⟨Matrix.isDiagonalizable_of_isIdempotentElem h, ?_⟩
    rw [← hset]
    exact (Matrix.aeval_prod_X_sub_C_eq_zero_iff.mp (hprod.trans (sub_eq_zero.mpr h.eq))).2

end DiagZeroOne

/-! ### 2. Cayley-Hamilton Bound and the Minimal Order `matrixOrderG` -/

section OrderBound

private lemma pow_eq_zero_of_isNilpotent {N p : ℕ} [Fact p.Prime]
    {A : Matrix (Fin N) (Fin N) (ZMod p)} (hA : IsNilpotent A) : A ^ N = 0 := by
  have hsub := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA
  have hchar : A.charpoly = Polynomial.X ^ N := by
    rw [← sub_eq_zero]
    ext k
    have hk := (Polynomial.isNilpotent_iff.mp hsub k).eq_zero
    simpa [Fintype.card_fin] using hk
  have hCH := Matrix.aeval_self_charpoly A
  rwa [hchar, map_pow, Polynomial.aeval_X] at hCH

private lemma le_pow_sub_one {N p : ℕ} (hp : Nat.Prime p) : N ≤ p ^ N - 1 := by
  have h2p : 2 ≤ p := hp.two_le
  have hlt : N < p ^ N := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left h2p N)
  omega

private lemma pow_mem_span_range {N p : ℕ} [Fact p.Prime] (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) (ZMod p)) (k : ℕ) :
    A ^ k ∈ Submodule.span (ZMod p) (Set.range fun j : Fin N ↦ A ^ j.1) := by
  rw [Matrix.pow_eq_aeval_mod_charpoly A k]
  set r : Polynomial (ZMod p) := Polynomial.X ^ k %ₘ A.charpoly
  have hdeg : r.natDegree < N := by
    by_cases hr : r = 0
    · simpa [hr] using hN
    · have hlt : r.degree < A.charpoly.degree :=
        Polynomial.degree_modByMonic_lt _ (Matrix.charpoly_monic A)
      rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin] at hlt
      exact (Polynomial.natDegree_lt_iff_degree_lt hr).mpr hlt
  rw [Polynomial.as_sum_range' r N hdeg, map_sum]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  have hjlt : j < N := Finset.mem_range.mp hj
  rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hjlt⟩, rfl⟩)

private lemma exists_pow_eq_pow_of_not_isNilpotent {N p : ℕ} [Fact p.Prime] (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) (ZMod p)} (hnil : ¬ IsNilpotent A) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ p ^ N ∧ A ^ i = A ^ j := by
  classical
  let S : Submodule (ZMod p) (Matrix (Fin N) (Fin N) (ZMod p)) :=
    Submodule.span (ZMod p) (Set.range fun k : Fin N ↦ A ^ k.1)
  let φ : (Fin N → ZMod p) → S := fun c ↦
    ⟨Fintype.linearCombination (ZMod p) (fun k : Fin N ↦ A ^ k.1) c, by
      dsimp only [S]
      rw [← Fintype.range_linearCombination]
      exact LinearMap.mem_range_self _ c⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    dsimp only [S] at hy
    rw [← Fintype.range_linearCombination] at hy
    obtain ⟨c, rfl⟩ := hy
    exact ⟨c, rfl⟩
  have hcardS : Fintype.card S ≤ p ^ N := by
    calc Fintype.card S
        ≤ Fintype.card (Fin N → ZMod p) := Fintype.card_le_of_surjective φ hsurj
      _ = p ^ N := by simp [ZMod.card]
  let t : Finset (Matrix (Fin N) (Fin N) (ZMod p)) :=
    ((Finset.univ : Finset S).erase 0).map ⟨Subtype.val, Subtype.val_injective⟩
  have ht_card : t.card < (Finset.Icc 1 (p ^ N)).card := by
    have hpow : 1 ≤ p ^ N := Nat.one_le_pow N p (Fact.out : Nat.Prime p).pos
    have hcard_t : t.card = Fintype.card S - 1 := by
      rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    rw [hcard_t, Nat.card_Icc, Nat.add_sub_cancel]
    omega
  have hmaps : Set.MapsTo (fun k ↦ A ^ k) (Finset.Icc 1 (p ^ N) : Set ℕ) (t : Set _) := by
    intro k _
    have hmem : A ^ k ∈ S := pow_mem_span_range hN A k
    have hne : A ^ k ≠ 0 := fun h0 ↦ hnil ⟨k, h0⟩
    rw [Finset.mem_coe, Finset.mem_map]
    refine ⟨⟨A ^ k, hmem⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
    intro hzero
    exact hne (congrArg Subtype.val hzero)
  obtain ⟨a, ha, b, hb, hab, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to ht_card hmaps
  rw [Finset.mem_Icc] at ha hb
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact ⟨a, b, ha.1, hlt, hb.2, heq⟩
  · exact ⟨b, a, hb.1, hlt, ha.2, heq.symm⟩

/-- For any `N × N` matrix `A` over `ZMod p` with `0 < N` and `p` prime, there exists a positive
integer `g ≤ p ^ N - 1` such that `A ^ g` is diagonalizable over `ZMod p` with eigenvalues in
`{0, 1}`. -/
theorem exists_pow_isDiagZeroOne_le {N p : ℕ} [Fact p.Prime] (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) (ZMod p)) :
    ∃ g : ℕ, 1 ≤ g ∧ g ≤ p ^ N - 1 ∧ IsDiagZeroOne (A ^ g) := by
  by_cases hnil : IsNilpotent A
  · refine ⟨N, hN, le_pow_sub_one Fact.out, ?_⟩
    rw [pow_eq_zero_of_isNilpotent hnil, isDiagZeroOne_iff_isIdempotentElem]
    exact IsIdempotentElem.zero
  · obtain ⟨i, j, hi1, hij, hjp, heq⟩ := exists_pow_eq_pow_of_not_isNilpotent hN hnil
    set d := j - i
    have hd_pos : 1 ≤ d := Nat.sub_pos_of_lt hij
    have hex_t : ∃ t : ℕ, 1 ≤ t ∧ i ≤ t * d := ⟨i, hi1, Nat.le_mul_of_pos_right i hd_pos⟩
    classical
    set t := Nat.find hex_t
    have ht_spec : 1 ≤ t ∧ i ≤ t * d := Nat.find_spec hex_t
    have ht_prev : (t - 1) * d < i := by
      by_cases ht1 : t = 1
      · rw [ht1, Nat.sub_self, zero_mul]
        exact hi1
      · exact Nat.lt_of_not_ge fun hge ↦
          Nat.find_min hex_t (Nat.sub_lt ht_spec.1 one_pos) ⟨by omega, hge⟩
    have hmul_pos : 1 ≤ t * d := hi1.trans ht_spec.2
    have hmul_lt : t * d < p ^ N := by
      have htd : t * d = (t - 1) * d + d := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega]
        ring
      omega
    have hpow_step : ∀ k : ℕ, A ^ (i + k * d) = A ^ i := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc A ^ (i + (k + 1) * d)
            = A ^ (i + k * d + d) := by ring_nf
          _ = A ^ (i + k * d) * A ^ d := pow_add A (i + k * d) d
          _ = A ^ i * A ^ d := by rw [ih]
          _ = A ^ (i + d) := (pow_add A i d).symm
          _ = A ^ j := by rw [show i + d = j by omega]
          _ = A ^ i := heq.symm
    have hidemp : IsIdempotentElem (A ^ (t * d)) := by
      rw [IsIdempotentElem]
      calc A ^ (t * d) * A ^ (t * d)
          = A ^ (t * d + t * d) := (pow_add A (t * d) (t * d)).symm
        _ = A ^ ((i + t * d) + (t * d - i)) := by congr 1; omega
        _ = A ^ (i + t * d) * A ^ (t * d - i) := pow_add A (i + t * d) (t * d - i)
        _ = A ^ i * A ^ (t * d - i) := by rw [hpow_step t]
        _ = A ^ (i + (t * d - i)) := (pow_add A i (t * d - i)).symm
        _ = A ^ (t * d) := by congr 1; omega
    exact ⟨t * d, hmul_pos, by omega, (isDiagZeroOne_iff_isIdempotentElem _).mpr hidemp⟩

lemma exists_pos_pow_isDiagZeroOne {N p : ℕ} [Fact p.Prime] (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) (ZMod p)) :
    ∃ g : ℕ, 1 ≤ g ∧ IsDiagZeroOne (A ^ g) :=
  let ⟨g, hg1, _, hg⟩ := exists_pow_isDiagZeroOne_le hN A
  ⟨g, hg1, hg⟩

/-- The minimal positive integer `g` such that `A ^ g` is diagonalizable over `ZMod p` with
spectrum contained in `{0, 1}`. -/
noncomputable def matrixOrderG {N p : ℕ} [Fact p.Prime] (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) (ZMod p)) : ℕ := by
  classical
  exact Nat.find (exists_pos_pow_isDiagZeroOne hN A)

/-- `matrixOrderG hN A` is positive (`1 ≤ matrixOrderG hN A`). -/
theorem matrixOrderG_pos {N p : ℕ} [Fact p.Prime] (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) (ZMod p)) : 0 < matrixOrderG hN A := by
  classical
  exact (Nat.find_spec (exists_pos_pow_isDiagZeroOne hN A)).1

/-- The power `A ^ matrixOrderG hN A` is diagonalizable over `ZMod p` with eigenvalues in
`{0, 1}`. -/
theorem isDiagZeroOne_pow_matrixOrderG {N p : ℕ} [Fact p.Prime] (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) (ZMod p)) : IsDiagZeroOne (A ^ matrixOrderG hN A) := by
  classical
  exact (Nat.find_spec (exists_pos_pow_isDiagZeroOne hN A)).2

/-- The power `A ^ matrixOrderG hN A` is an idempotent matrix. -/
theorem isIdempotentElem_pow_matrixOrderG {N p : ℕ} [Fact p.Prime] (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) (ZMod p)) : IsIdempotentElem (A ^ matrixOrderG hN A) :=
  (isDiagZeroOne_iff_isIdempotentElem _).mp (isDiagZeroOne_pow_matrixOrderG hN A)

/-- Minimality of `matrixOrderG hN A`: any positive `k` with `IsDiagZeroOne (A ^ k)` satisfies
`matrixOrderG hN A ≤ k`. -/
theorem matrixOrderG_min {N p : ℕ} [Fact p.Prime] (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) (ZMod p)) {k : ℕ} (hk_pos : 1 ≤ k)
    (hk : IsDiagZeroOne (A ^ k)) : matrixOrderG hN A ≤ k := by
  classical
  exact Nat.find_min' (exists_pos_pow_isDiagZeroOne hN A) ⟨hk_pos, hk⟩

/-- Upper bound on the minimal idempotent power order: `matrixOrderG hN A ≤ p ^ N - 1`. -/
theorem matrixOrderG_le {N p : ℕ} [Fact p.Prime] (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) (ZMod p)) : matrixOrderG hN A ≤ p ^ N - 1 := by
  obtain ⟨g, hg1, hgle, hg⟩ := exists_pow_isDiagZeroOne_le hN A
  exact (matrixOrderG_min hN A hg1 hg).trans hgle

end OrderBound

/-! ### 3. Period Divisibility and Sharpness Witness -/

section DivisibilityAndWitness

/-- If `d ≥ 1` is minimal such that `(A ^ d) *ᵥ v = v`, then `d` divides `matrixOrderG hN A`. -/
theorem dvd_matrixOrderG_of_min_pow_mulVec_eq {N p : ℕ} [Fact p.Prime] (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) (ZMod p)} {v : Fin N → ZMod p} {d : ℕ} (hd : 1 ≤ d)
    (hAd : (A ^ d) *ᵥ v = v) (hmin : ∀ k : ℕ, 1 ≤ k → k < d → (A ^ k) *ᵥ v ≠ v) :
    d ∣ matrixOrderG hN A := by
  set g := matrixOrderG hN A
  have hidemp : IsIdempotentElem (A ^ g) := isIdempotentElem_pow_matrixOrderG hN A
  have hmul_pow : ∀ m : ℕ, (A ^ (m * d)) *ᵥ v = v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, pow_add, ← Matrix.mulVec_mulVec, hAd, ih]
  have hle : g ≤ g * d := Nat.le_mul_of_pos_right g hd
  have hAgw : (A ^ g) *ᵥ (v - (A ^ g) *ᵥ v) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hidemp.eq, sub_self]
  have hAmdw : (A ^ (g * d)) *ᵥ (v - (A ^ g) *ᵥ v) = 0 := by
    calc (A ^ (g * d)) *ᵥ (v - (A ^ g) *ᵥ v)
        = (A ^ ((g * d - g) + g)) *ᵥ (v - (A ^ g) *ᵥ v) := by congr 2; omega
      _ = (A ^ (g * d - g) * A ^ g) *ᵥ (v - (A ^ g) *ᵥ v) := by rw [pow_add]
      _ = (A ^ (g * d - g)) *ᵥ ((A ^ g) *ᵥ (v - (A ^ g) *ᵥ v)) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hAgw, Matrix.mulVec_zero]
  have hcomm : A ^ (g * d) * A ^ g = A ^ g * A ^ (g * d) := by
    rw [← pow_add, ← pow_add, add_comm]
  have hAgv : (A ^ g) *ᵥ v = v := by
    calc (A ^ g) *ᵥ v
        = (A ^ g) *ᵥ ((A ^ (g * d)) *ᵥ v) := by rw [hmul_pow g]
      _ = (A ^ g * A ^ (g * d)) *ᵥ v := Matrix.mulVec_mulVec _ _ _
      _ = (A ^ (g * d) * A ^ g) *ᵥ v := by rw [hcomm]
      _ = (A ^ (g * d)) *ᵥ ((A ^ g) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (A ^ (g * d)) *ᵥ (v - (A ^ g) *ᵥ v) + (A ^ (g * d)) *ᵥ ((A ^ g) *ᵥ v) := by
          rw [hAmdw, zero_add]
      _ = (A ^ (g * d)) *ᵥ ((v - (A ^ g) *ᵥ v) + (A ^ g) *ᵥ v) :=
          (Matrix.mulVec_add _ _ _).symm
      _ = (A ^ (g * d)) *ᵥ v := by rw [sub_add_cancel]
      _ = v := hmul_pow g
  have hmodv : (A ^ (g % d)) *ᵥ v = v := by
    calc (A ^ (g % d)) *ᵥ v
        = (A ^ (g % d)) *ᵥ ((A ^ ((g / d) * d)) *ᵥ v) := by rw [hmul_pow (g / d)]
      _ = (A ^ (g % d) * A ^ ((g / d) * d)) *ᵥ v := Matrix.mulVec_mulVec _ _ _
      _ = (A ^ (g % d + (g / d) * d)) *ᵥ v := by rw [pow_add]
      _ = (A ^ g) *ᵥ v := by rw [add_comm, mul_comm (g / d) d, Nat.div_add_mod]
      _ = v := hAgv
  refine Nat.dvd_of_mod_eq_zero ?_
  by_contra hmod0
  exact hmin (g % d) (Nat.pos_of_ne_zero hmod0) (Nat.mod_lt g hd) hmodv

/-- The `2 × 2` matrix `[[0, 1], [1, 1]]` over `ZMod 2`, witnessing sharpness of the bound
`matrixOrderG ≤ p ^ N - 1` for `N = 2` and `p = 2`. -/
def sharpnessMatrixFinTwo : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else 1

/-- Definitional characterization of `sharpnessMatrixFinTwo`. -/
lemma sharpnessMatrixFinTwo_def :
    sharpnessMatrixFinTwo = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (0 : ZMod 2) else 1 :=
  rfl

/-- Entrywise evaluation of `sharpnessMatrixFinTwo`. -/
@[simp]
theorem sharpnessMatrixFinTwo_apply (i j : Fin 2) :
    sharpnessMatrixFinTwo i j = if i = 0 ∧ j = 0 then 0 else 1 :=
  rfl

/-- Sharpness witness for `N = 2`, `p = 2`: `sharpnessMatrixFinTwo` attains
`matrixOrderG (by decide : 0 < 2) sharpnessMatrixFinTwo = 3` (equal to `2 ^ 2 - 1`). -/
theorem matrixOrderG_sharp_fin2_zmod2 :
    matrixOrderG (by decide : 0 < 2) sharpnessMatrixFinTwo = 3 ∧
      matrixOrderG (by decide : 0 < 2) sharpnessMatrixFinTwo = 2 ^ 2 - 1 := by
  have hle : matrixOrderG (by decide : 0 < 2) sharpnessMatrixFinTwo ≤ 3 := by
    simpa using matrixOrderG_le (by decide : 0 < 2) sharpnessMatrixFinTwo
  have hpos : 0 < matrixOrderG (by decide : 0 < 2) sharpnessMatrixFinTwo :=
    matrixOrderG_pos (by decide : 0 < 2) sharpnessMatrixFinTwo
  have hidemp := isIdempotentElem_pow_matrixOrderG (by decide : 0 < 2) sharpnessMatrixFinTwo
  have hne1 : matrixOrderG (by decide : 0 < 2) sharpnessMatrixFinTwo ≠ 1 := by
    intro h1
    rw [h1, pow_one, IsIdempotentElem] at hidemp
    have h00 := congr_fun₂ hidemp 0 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hne2 : matrixOrderG (by decide : 0 < 2) sharpnessMatrixFinTwo ≠ 2 := by
    intro h2
    rw [h2, IsIdempotentElem] at hidemp
    have h00 := congr_fun₂ hidemp 0 0
    have h00' : (2 : ZMod 2) = 1 := by
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using h00
    exact absurd h00' (by decide)
  have h3 : matrixOrderG (by decide : 0 < 2) sharpnessMatrixFinTwo = 3 := by omega
  exact ⟨h3, h3⟩

end DivisibilityAndWitness

end Papers.arxiv_2310_07404
