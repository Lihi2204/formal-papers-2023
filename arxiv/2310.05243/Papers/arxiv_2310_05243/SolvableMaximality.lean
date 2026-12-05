module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: D. Efimov, M. Sydorov, K. Sysak,
"On maximality of some solvable and locally nilpotent subalgebras of the Lie algebra W_n(K)",
arXiv:2310.05243 (v1), https://arxiv.org/abs/2310.05243v1. Original paper copyright (c) 2023
D. Efimov, M. Sydorov, K. Sysak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2310_05243.TriangularSubalgebras

/-!
# Maximality of the Affine-Triangular Solvable Subalgebra of Polynomial Derivations

Maximality of the affine-triangular subalgebra
$s_n(K) = (P_0 + x_1 P_0)\partial_1 + \dots + (P_{n-1} + x_n P_{n-1})\partial_n$ among all
solvable Lie subalgebras of the Witt Lie algebra
$W_n(K) = \mathrm{Der}_K(K[x_1, \dots, x_n])$ over a characteristic-zero field $K$, following
Section 3 of Efimov–Sydorov–Sysak (`arXiv:2310.05243v1`).

## Main declarations

- **Non-solvability of $\mathfrak{sl}_2$-type triples of derivations (Lemma 4)**:
  `Papers.arxiv_2310_05243.not_isSolvable_lieSpan_of_apply_X_sl2`,
  `Papers.arxiv_2310_05243.not_isSolvable_lieSpan_sl2_sum`.
- **Maximality of $s_n(K)$ among solvable subalgebras of $W_n(K)$ (Theorem 2)**:
  `Papers.arxiv_2310_05243.maximal_isSolvable_affineTriangularSubalgebra`.
- **Intended-domain specialization over $\mathbb{C}$**:
  `Papers.arxiv_2310_05243.affineTriangularSubalgebra_complex_three_witness`.

## Source correspondence

- `\label{sl2}` (Section 3, Lemma 4):
  `Papers.arxiv_2310_05243.not_isSolvable_lieSpan_of_apply_X_sl2`,
  `Papers.arxiv_2310_05243.not_isSolvable_lieSpan_sl2_sum`.
- `\label{th2}` (Section 3, Theorem 2):
  `Papers.arxiv_2310_05243.maximal_isSolvable_affineTriangularSubalgebra`.
- Section 1 & Section 3 (`arXiv:2310.05243v1`) concrete intended-domain witness over $\mathbb{C}$
  ($n = 3$): `Papers.arxiv_2310_05243.affineTriangularSubalgebra_complex_three_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_05243

open MvPolynomial

/-! ### 1. Non-solvability of $\mathfrak{sl}_2$-type triples of derivations (Lemma 4) -/

private theorem smul_pderiv_apply_X {n : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin n) R) (i j : Fin n) :
    ((f • pderiv i : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R))) (X j) =
      if j = i then f else 0 := by
  rw [smul_apply, pderiv_X, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem two_mem_supported {n : ℕ} {R : Type*} [CommSemiring R] (S : Set (Fin n)) :
    (2 : MvPolynomial (Fin n) R) ∈ supported R S := by
  rw [← map_ofNat (algebraMap R (MvPolynomial (Fin n) R)) 2]
  exact Subalgebra.algebraMap_mem _ 2

private theorem derivation_apply_of_mem_supported_singleton {n : ℕ} {R : Type*} [CommRing R]
    (k : Fin n) (D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R))
    {f : MvPolynomial (Fin n) R} (hf : f ∈ supported R ({k} : Set (Fin n))) :
    D f = D (X k) * pderiv k f := by
  have hEqOn :
      Set.EqOn (D ∘ X)
        (((D (X k) • pderiv k :
          Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R))) ∘ X)
        ({k} : Set (Fin n)) := by
    intro i hi
    rcases Set.mem_singleton_iff.mp hi with rfl
    simp
  simpa using derivation_eqOn_supported hEqOn hf

private theorem pderiv_mem_supported_local {n : ℕ} {R : Type*} [CommRing R] (i : Fin n)
    {S : Set (Fin n)} {f : MvPolynomial (Fin n) R} (hf : f ∈ supported R S) :
    pderiv i f ∈ supported R S := by
  simpa using multiIndexDeriv_pderiv_mem_supported hf (Pi.single i 1)

private noncomputable def sl2BlockSubalgebra {n : ℕ} (K : Type*) [CommRing K] (k : Fin n) :
    LieSubalgebra K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) where
  carrier := {D | D (X k) ∈ supported K ({k} : Set (Fin n)) ∧ ∀ m : Fin n, k < m → D (X m) = 0}
  add_mem' {D₁ D₂} h₁ h₂ :=
    ⟨by rw [add_apply]; exact Subalgebra.add_mem _ h₁.1 h₂.1,
      fun m hm ↦ by rw [add_apply, h₁.2 m hm, h₂.2 m hm, add_zero]⟩
  zero_mem' := ⟨Subalgebra.zero_mem _, fun _ _ ↦ rfl⟩
  smul_mem' c {D} hD :=
    ⟨by rw [smul_apply]; exact Subalgebra.smul_mem _ hD.1 c,
      fun m hm ↦ by rw [smul_apply, hD.2 m hm, smul_zero]⟩
  lie_mem' {D₁ D₂} h₁ h₂ := by
    refine ⟨?_, fun m hm ↦ ?_⟩
    · rw [Derivation.commutator_apply,
        derivation_apply_of_mem_supported_singleton k D₁ h₂.1,
        derivation_apply_of_mem_supported_singleton k D₂ h₁.1]
      exact Subalgebra.sub_mem _
        (Subalgebra.mul_mem _ h₁.1 (pderiv_mem_supported_local k h₂.1))
        (Subalgebra.mul_mem _ h₂.1 (pderiv_mem_supported_local k h₁.1))
    · rw [Derivation.commutator_apply, h₂.2 m hm, h₁.2 m hm, map_zero, map_zero, sub_self]

private noncomputable def sl2CoordProj {n : ℕ} (K : Type*) [CommRing K] (k : Fin n) :
    sl2BlockSubalgebra K k →ₗ⁅K⁆
      Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K) where
  toFun D := D.1 (X k) • pderiv k
  map_add' D₁ D₂ := by
    change (D₁.1 + D₂.1) (X k) • pderiv k = D₁.1 (X k) • pderiv k + D₂.1 (X k) • pderiv k
    rw [add_apply, add_smul]
  map_smul' c D := by
    change (c • D.1) (X k) • pderiv k = c • (D.1 (X k) • pderiv k)
    rw [smul_apply, smul_assoc]
  map_lie' {D₁ D₂} := by
    change ⁅D₁.1, D₂.1⁆ (X k) • pderiv k = ⁅D₁.1 (X k) • pderiv k, D₂.1 (X k) • pderiv k⁆
    rw [Derivation.commutator_apply,
      derivation_apply_of_mem_supported_singleton k D₁.1 D₂.2.1,
      derivation_apply_of_mem_supported_singleton k D₂.1 D₁.2.1,
      lie_smul_smul_of_lie_eq_zero _ _ (lie_self (pderiv k))]
    refine derivation_ext fun j ↦ ?_
    simp only [sub_apply, smul_apply, smul_eq_mul]
    ring

/-- Any three polynomial derivations `T₁, T₂, T₃` on `K[X_0, ..., X_{n-1}]` over a
characteristic-zero field `K` that vanish on all `X m` for `m > k` and evaluate at `X k` to `1`,
`-(X k ^ 2)`, and `-(2 * X k)` generate a non-solvable Lie subalgebra of
`Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)`. -/
theorem not_isSolvable_lieSpan_of_apply_X_sl2 {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (k : Fin n)
    {T₁ T₂ T₃ : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)}
    (hT₁ : T₁ (X k) = 1 ∧ ∀ m : Fin n, k < m → T₁ (X m) = 0)
    (hT₂ : T₂ (X k) = -(X k ^ 2) ∧ ∀ m : Fin n, k < m → T₂ (X m) = 0)
    (hT₃ : T₃ (X k) = -(2 * X k) ∧ ∀ m : Fin n, k < m → T₃ (X m) = 0) :
    ¬ LieAlgebra.IsSolvable
      (LieSubalgebra.lieSpan K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
        {T₁, T₂, T₃}) := by
  intro hSolv
  let W := Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)
  let L := LieSubalgebra.lieSpan K W {T₁, T₂, T₃}
  have hXk_mem : (X k : MvPolynomial (Fin n) K) ∈ supported K ({k} : Set (Fin n)) :=
    X_mem_supported.mpr (Set.mem_singleton k)
  have hT₁_mem : T₁ ∈ sl2BlockSubalgebra K k :=
    ⟨hT₁.1 ▸ Subalgebra.one_mem _, hT₁.2⟩
  have hT₂_mem : T₂ ∈ sl2BlockSubalgebra K k :=
    ⟨hT₂.1 ▸ Subalgebra.neg_mem _ (Subalgebra.pow_mem _ hXk_mem 2), hT₂.2⟩
  have hT₃_mem : T₃ ∈ sl2BlockSubalgebra K k :=
    ⟨hT₃.1 ▸ Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (two_mem_supported _) hXk_mem), hT₃.2⟩
  have hLB : L ≤ sl2BlockSubalgebra K k := by
    refine LieSubalgebra.lieSpan_le.mpr ?_
    rintro D (rfl | rfl | rfl)
    · exact hT₁_mem
    · exact hT₂_mem
    · exact hT₃_mem
  let φ : L →ₗ⁅K⁆ W := (sl2CoordProj K k).comp (LieSubalgebra.inclusion hLB)
  have : LieAlgebra.IsSolvable φ.range := inferInstance
  let e₁ : φ.range := φ.rangeRestrict ⟨T₁, LieSubalgebra.subset_lieSpan (by simp)⟩
  let e₂ : φ.range := φ.rangeRestrict ⟨T₂, LieSubalgebra.subset_lieSpan (by simp)⟩
  let e₃ : φ.range := φ.rangeRestrict ⟨T₃, LieSubalgebra.subset_lieSpan (by simp)⟩
  have he₁_coe : (e₁ : W) = (1 : MvPolynomial (Fin n) K) • pderiv k := by
    change T₁ (X k) • pderiv k = _
    rw [hT₁.1]
  have he₂_coe : (e₂ : W) = (-(X k ^ 2) : MvPolynomial (Fin n) K) • pderiv k := by
    change T₂ (X k) • pderiv k = _
    rw [hT₂.1]
  have he₃_coe : (e₃ : W) = (-(2 * X k) : MvPolynomial (Fin n) K) • pderiv k := by
    change T₃ (X k) • pderiv k = _
    rw [hT₃.1]
  have hp_sq : pderiv k ((X k : MvPolynomial (Fin n) K) ^ 2) = 2 * X k := by
    rw [sq, pderiv_mul, pderiv_X_self]
    ring
  have hp_two_X : pderiv k (2 * (X k : MvPolynomial (Fin n) K)) = 2 := by
    have h2 : (2 : MvPolynomial (Fin n) K) = C 2 := (map_ofNat C 2).symm
    rw [h2, pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_X_self, mul_one]
  have hbr₁₂ : ⁅e₁, e₂⁆ = e₃ := by
    apply Subtype.ext
    change ⁅(e₁ : W), (e₂ : W)⁆ = (e₃ : W)
    rw [he₁_coe, he₂_coe, he₃_coe,
      lie_smul_smul_of_lie_eq_zero _ _ (lie_self (pderiv k)),
      map_neg, hp_sq, pderiv_one]
    refine derivation_ext fun j ↦ ?_
    simp only [sub_apply, smul_apply, smul_eq_mul]
    ring
  have hbr₃₁ : ⁅e₃, e₁⁆ = (2 : K) • e₁ := by
    apply Subtype.ext
    change ⁅(e₃ : W), (e₁ : W)⁆ = (2 : K) • (e₁ : W)
    rw [he₃_coe, he₁_coe,
      lie_smul_smul_of_lie_eq_zero _ _ (lie_self (pderiv k)),
      pderiv_one, map_neg, hp_two_X]
    refine derivation_ext fun j ↦ ?_
    simp only [sub_apply, smul_apply, smul_eq_mul,
      Algebra.smul_def, map_ofNat]
    ring
  have hbr₃₂ : ⁅e₃, e₂⁆ = (-2 : K) • e₂ := by
    apply Subtype.ext
    change ⁅(e₃ : W), (e₂ : W)⁆ = (-(2 : K)) • (e₂ : W)
    rw [he₃_coe, he₂_coe,
      lie_smul_smul_of_lie_eq_zero _ _ (lie_self (pderiv k)),
      map_neg, hp_sq, map_neg, hp_two_X]
    refine derivation_ext fun j ↦ ?_
    simp only [sub_apply, smul_apply, smul_eq_mul]
    rw [neg_smul, Algebra.smul_def, map_ofNat]
    ring
  have h2_ne : (2 : K) ≠ 0 := two_ne_zero
  have hm2_ne : (-2 : K) ≠ 0 := neg_ne_zero.mpr h2_ne
  have hmem_derived : ∀ d : ℕ,
      e₁ ∈ LieAlgebra.derivedSeries K φ.range d ∧
        e₂ ∈ LieAlgebra.derivedSeries K φ.range d ∧
        e₃ ∈ LieAlgebra.derivedSeries K φ.range d := by
    intro d
    induction d with
    | zero => exact ⟨trivial, trivial, trivial⟩
    | succ d ih =>
      rcases ih with ⟨h₁, h₂, h₃⟩
      have hsucc :
          LieAlgebra.derivedSeries K φ.range (d + 1) =
            ⁅LieAlgebra.derivedSeries K φ.range d, LieAlgebra.derivedSeries K φ.range d⁆ := by
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
      rw [hsucc]
      refine ⟨?_, ?_, hbr₁₂ ▸ LieSubmodule.lie_mem_lie h₁ h₂⟩
      · have hmem₁ :=
          (⁅LieAlgebra.derivedSeries K φ.range d, LieAlgebra.derivedSeries K φ.range d⁆).smul_mem
            (2 : K)⁻¹ (LieSubmodule.lie_mem_lie h₃ h₁)
        rwa [hbr₃₁, inv_smul_smul₀ h2_ne] at hmem₁
      · have hmem₂ :=
          (⁅LieAlgebra.derivedSeries K φ.range d, LieAlgebra.derivedSeries K φ.range d⁆).smul_mem
            (-2 : K)⁻¹ (LieSubmodule.lie_mem_lie h₃ h₂)
        rwa [hbr₃₂, inv_smul_smul₀ hm2_ne] at hmem₂
  obtain ⟨d, hd⟩ := LieAlgebra.IsSolvable.solvable K φ.range
  have he₁_zero : e₁ = 0 := by
    have hmem := (hmem_derived d).1
    rwa [hd, LieSubmodule.mem_bot] at hmem
  have hval : (e₁ : W) (X k) = 0 := by
    rw [he₁_zero]
    rfl
  rw [he₁_coe, smul_pderiv_apply_X, ite_eq_left rfl] at hval
  exact one_ne_zero hval

private theorem sum_filter_lt_smul_pderiv_apply_X_of_le {n : ℕ} {R : Type*} [CommSemiring R]
    {k m : Fin n} (hkm : k ≤ m) (a : Fin n → MvPolynomial (Fin n) R) :
    (∑ i ∈ Finset.univ.filter (· < k),
      (a i • pderiv i : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R))) (X m) =
      0 := by
  have hsum := LinearMap.congr_fun
    (Derivation.coe_sum_linearMap (Finset.univ.filter (· < k)) fun i ↦
      (a i • pderiv i : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R))) (X m)
  simp only [Derivation.coeFn_coe, LinearMap.sum_apply] at hsum
  rw [hsum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hne : m ≠ i := Fin.ne_of_gt (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hkm)
  rw [smul_pderiv_apply_X, ite_eq_right hne]

/-- For any `k : Fin n` and polynomial families `g, h, f : Fin n → MvPolynomial (Fin n) K` over a
characteristic-zero field `K`, the derivations `(∑_{i < k} g_i ∂_i) + ∂_k`,
`(∑_{i < k} h_i ∂_i) - X_k^2 ∂_k`, and `(∑_{i < k} f_i ∂_i) - 2 X_k ∂_k` generate a non-solvable
Lie subalgebra of `Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)`. -/
theorem not_isSolvable_lieSpan_sl2_sum {n : ℕ} {K : Type*} [Field K] [CharZero K] (k : Fin n)
    (g h f : Fin n → MvPolynomial (Fin n) K) :
    ¬ LieAlgebra.IsSolvable
      (LieSubalgebra.lieSpan K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
        { (∑ i ∈ Finset.univ.filter (· < k), g i • pderiv i) + pderiv k,
          (∑ i ∈ Finset.univ.filter (· < k), h i • pderiv i) -
            (X k ^ 2 : MvPolynomial (Fin n) K) • pderiv k,
          (∑ i ∈ Finset.univ.filter (· < k), f i • pderiv i) -
            (2 * X k : MvPolynomial (Fin n) K) • pderiv k }) := by
  let W := Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)
  let T₁ : W := (∑ i ∈ Finset.univ.filter (· < k), g i • pderiv i) + pderiv k
  let T₂ : W :=
    (∑ i ∈ Finset.univ.filter (· < k), h i • pderiv i) -
      (X k ^ 2 : MvPolynomial (Fin n) K) • pderiv k
  let T₃ : W :=
    (∑ i ∈ Finset.univ.filter (· < k), f i • pderiv i) -
      (2 * X k : MvPolynomial (Fin n) K) • pderiv k
  refine not_isSolvable_lieSpan_of_apply_X_sl2 (T₁ := T₁) (T₂ := T₂) (T₃ := T₃) k
    ⟨?_, fun m hm ↦ ?_⟩ ⟨?_, fun m hm ↦ ?_⟩ ⟨?_, fun m hm ↦ ?_⟩
  · rw [show T₁ = _ from rfl, add_apply,
      sum_filter_lt_smul_pderiv_apply_X_of_le le_rfl g, zero_add, pderiv_X_self]
  · rw [show T₁ = _ from rfl, add_apply,
      sum_filter_lt_smul_pderiv_apply_X_of_le (le_of_lt hm) g,
      zero_add, pderiv_X_of_ne (Fin.ne_of_gt hm)]
  · rw [show T₂ = _ from rfl, sub_apply,
      sum_filter_lt_smul_pderiv_apply_X_of_le le_rfl h,
      zero_sub, smul_pderiv_apply_X, ite_eq_left rfl]
  · rw [show T₂ = _ from rfl, sub_apply,
      sum_filter_lt_smul_pderiv_apply_X_of_le (le_of_lt hm) h,
      smul_pderiv_apply_X, ite_eq_right (Fin.ne_of_gt hm), sub_self]
  · rw [show T₃ = _ from rfl, sub_apply,
      sum_filter_lt_smul_pderiv_apply_X_of_le le_rfl f,
      zero_sub, smul_pderiv_apply_X, ite_eq_left rfl]
  · rw [show T₃ = _ from rfl, sub_apply,
      sum_filter_lt_smul_pderiv_apply_X_of_le (le_of_lt hm) f,
      smul_pderiv_apply_X, ite_eq_right (Fin.ne_of_gt hm), sub_self]

/-! ### 2. Maximality of $s_n(K)$ among solvable subalgebras of $W_n(K)$ (Theorem 2) -/

private theorem mem_supported_lt_of_le_and_ne {n : ℕ} {R : Type*} [CommSemiring R] {s : Fin n}
    {g : MvPolynomial (Fin n) R} (hle : g ∈ supported R {j : Fin n | j ≤ s})
    (hne : g ∈ supported R {j : Fin n | j ≠ s}) :
    g ∈ supported R {j : Fin n | j < s} := by
  rw [mem_supported_iff_forall_degreeOf_eq_zero] at hle hne ⊢
  intro i hi
  rw [Set.mem_ofPred_eq, not_lt] at hi
  rcases eq_or_lt_of_le hi with heq | hgt
  · subst heq
    exact hne s (by simp)
  · exact hle i (by rw [Set.mem_ofPred_eq, not_le]; exact hgt)

private theorem false_of_mem_apply_X_eq_C_mul_X_sq {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {S : LieSubalgebra K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))}
    [LieAlgebra.IsSolvable S] (hle : affineTriangularSubalgebra n K ≤ S) (k : Fin n)
    {E : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)} (hES : E ∈ S)
    {c : K} (hc : c ≠ 0) (hEk : E (X k) = C c * X k ^ 2)
    (hEm : ∀ m : Fin n, k < m → E (X m) = 0) : False := by
  let W := Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)
  let T₁ : W := pderiv k
  let T₂ : W := (-c⁻¹) • E
  let T₃ : W := -((2 : K) • ((X k : MvPolynomial (Fin n) K) • pderiv k : W))
  have hT₁S : T₁ ∈ S := hle (pderiv_mem_affineTriangularSubalgebra K k)
  have hT₂S : T₂ ∈ S := S.smul_mem (-c⁻¹) hES
  have hT₃S : T₃ ∈ S :=
    S.neg_mem (S.smul_mem 2 (hle (X_smul_pderiv_mem_affineTriangularSubalgebra K le_rfl)))
  let L := LieSubalgebra.lieSpan K W {T₁, T₂, T₃}
  have hLS : L ≤ S := by
    refine LieSubalgebra.lieSpan_le.mpr ?_
    rintro D (rfl | rfl | rfl)
    · exact hT₁S
    · exact hT₂S
    · exact hT₃S
  have hSolvL : LieAlgebra.IsSolvable L :=
    (LieSubalgebra.inclusion_injective hLS).lieAlgebra_isSolvable
  refine not_isSolvable_lieSpan_of_apply_X_sl2 (T₁ := T₁) (T₂ := T₂) (T₃ := T₃) k
    ⟨?_, fun m hm ↦ ?_⟩ ⟨?_, fun m hm ↦ ?_⟩ ⟨?_, fun m hm ↦ ?_⟩ hSolvL
  · rw [show T₁ = pderiv k from rfl, pderiv_X_self]
  · rw [show T₁ = pderiv k from rfl, pderiv_X_of_ne (Fin.ne_of_gt hm)]
  · rw [show T₂ = (-c⁻¹) • E from rfl, smul_apply, hEk, C_mul', neg_smul, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  · rw [show T₂ = (-c⁻¹) • E from rfl, smul_apply, hEm m hm, smul_zero]
  · rw [show T₃ = -((2 : K) • ((X k : MvPolynomial (Fin n) K) • pderiv k : W)) from rfl,
      neg_apply, smul_apply, smul_pderiv_apply_X, ite_eq_left rfl,
      Algebra.smul_def, map_ofNat]
  · rw [show T₃ = -((2 : K) • ((X k : MvPolynomial (Fin n) K) • pderiv k : W)) from rfl,
      neg_apply, smul_apply, smul_pderiv_apply_X,
      ite_eq_right (Fin.ne_of_gt hm), smul_zero, neg_zero]

private theorem one_le_degreeOf_pderiv_of_two_le_degreeOf {n : ℕ} {K : Type*} [Field K]
    [CharZero K] {k : Fin n} {f : MvPolynomial (Fin n) K} (hf : 2 ≤ f.degreeOf k) :
    1 ≤ (pderiv k f).degreeOf k := by
  have hf_ne : f ≠ 0 := by
    rintro rfl
    rw [degreeOf_zero] at hf
    omega
  obtain ⟨d, hd, hdk⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf_ne)
    fun m : Fin n →₀ ℕ ↦ m k
  rw [← degreeOf_eq_sup] at hdk
  have hdk_ge : 2 ≤ d k := hdk ▸ hf
  let d' : Fin n →₀ ℕ := d - Finsupp.single k 1
  have hd'_add : d' + Finsupp.single k 1 = d := by
    ext j
    by_cases hj : j = k
    · subst hj
      simp only [d', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]
      omega
    · simp [d', hj]
  have hd'_k : 1 ≤ d' k := by
    simp only [d', Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
    omega
  have hd'_cast : (d' k : K) + 1 = (d k : K) := by
    have hnat : d' k + 1 = d k := by
      simp only [d', Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
    exact_mod_cast hnat
  have hcoeff : (pderiv k f).coeff d' ≠ 0 := by
    rw [coeff_pderiv, hd'_add, hd'_cast]
    exact mul_ne_zero (mem_support_iff.mp hd) (Nat.cast_ne_zero.mpr (by omega))
  exact hd'_k.trans (monomial_le_degreeOf k (mem_support_iff.mpr hcoeff))

private theorem pderiv_multiIndexDeriv_comm {n : ℕ} {R : Type*} [CommRing R] (k : Fin n)
    (β : Fin n → ℕ) (f : MvPolynomial (Fin n) R) :
    pderiv k (TauCeti.multiIndexDeriv pderiv (commute_coe_pderiv R) β f) =
      TauCeti.multiIndexDeriv pderiv (commute_coe_pderiv R) β (pderiv k f) := by
  calc
    pderiv k (TauCeti.multiIndexDeriv pderiv (commute_coe_pderiv R) β f) =
        (TauCeti.multiIndexDeriv pderiv (commute_coe_pderiv R) (Pi.single k 1) *
          TauCeti.multiIndexDeriv pderiv (commute_coe_pderiv R) β) f := by
      rw [TauCeti.multiIndexDeriv_single, pow_one, mul_apply_eq_comp, Derivation.coeFn_coe]
    _ = TauCeti.multiIndexDeriv pderiv (commute_coe_pderiv R) (Pi.single k 1 + β) f := by
      rw [← TauCeti.multiIndexDeriv_add]
    _ = TauCeti.multiIndexDeriv pderiv (commute_coe_pderiv R) (β + Pi.single k 1) f := by
      rw [add_comm]
    _ = TauCeti.multiIndexDeriv pderiv (commute_coe_pderiv R) β (pderiv k f) := by
      rw [TauCeti.multiIndexDeriv_add_single, mul_apply_eq_comp, Derivation.coeFn_coe]

private theorem false_of_maximal_isSolvable_lt {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {S : LieSubalgebra K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))}
    [LieAlgebra.IsSolvable S] (hle : affineTriangularSubalgebra n K ≤ S)
    {k s : Fin n} (hks_lt : k < s)
    {D : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)} (hDS : D ∈ S)
    (hDk : HasDerivIndex D k) (hdeg_s : 1 ≤ (D (X k)).degreeOf s)
    (hsupp_s : D (X k) ∈ supported K {j : Fin n | j ≤ s}) : False := by
  let W := Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)
  have hp_mem : ∀ i : Fin n, (pderiv i : W) ∈ S := fun i ↦
    hle (pderiv_mem_affineTriangularSubalgebra K i)
  obtain ⟨β, c, v₀, hc, hv₀_ne_s, hβ_Dk⟩ :=
    exists_multiIndexDeriv_pderiv_eq_C_mul_X_add_of_one_le_degreeOf hdeg_s
  obtain ⟨D₁, hD₁S, hD₁_X⟩ :=
    exists_mem_forall_apply_X_eq_multiIndexDeriv hp_mem hDS β
  have hD₁_gt : ∀ m : Fin n, k < m → D₁ (X m) = 0 := fun m hm ↦ by
    rw [hD₁_X m, hDk.apply_X_eq_zero_of_lt hm, map_zero]
  have hD₁_k : D₁ (X k) = C c * X s + v₀ := (hD₁_X k).trans hβ_Dk
  have hv₀_lt : v₀ ∈ supported K {j : Fin n | j < s} := by
    have hD₁k_le : D₁ (X k) ∈ supported K {j : Fin n | j ≤ s} := by
      rw [hD₁_X k]
      exact multiIndexDeriv_pderiv_mem_supported hsupp_s β
    have hCcXs : C c * (X s : MvPolynomial (Fin n) K) ∈ supported K {j : Fin n | j ≤ s} :=
      Subalgebra.mul_mem _ (by rw [← algebraMap_eq]; exact Subalgebra.algebraMap_mem _ c)
        (X_mem_supported.mpr (by simp))
    have hv₀_le : v₀ ∈ supported K {j : Fin n | j ≤ s} := by
      have hsub : D₁ (X k) - C c * X s = v₀ := by rw [hD₁_k]; ring
      exact hsub ▸ Subalgebra.sub_mem _ hD₁k_le hCcXs
    exact mem_supported_lt_of_le_and_ne hv₀_le hv₀_ne_s
  let B₁ : W := (X s : MvPolynomial (Fin n) K) • pderiv s
  have hB₁S : B₁ ∈ S := hle (X_smul_pderiv_mem_affineTriangularSubalgebra K le_rfl)
  let D₂ : W := c⁻¹ • ⁅B₁, D₁⁆
  have hD₂S : D₂ ∈ S := S.smul_mem c⁻¹ (S.lie_mem hB₁S hD₁S)
  have hD₂_gt : ∀ m : Fin n, k < m → D₂ (X m) = 0 := fun m hm ↦ by
    rw [show D₂ = c⁻¹ • ⁅B₁, D₁⁆ from rfl, smul_apply, Derivation.commutator_apply,
      hD₁_gt m hm, map_zero, zero_sub, show B₁ = X s • pderiv s from rfl, smul_pderiv_apply_X]
    split_ifs with hms
    · subst hms
      rw [hD₁_gt m hm, neg_zero, smul_zero]
    · rw [map_zero, neg_zero, smul_zero]
  have hD₂_k : D₂ (X k) = X s := by
    have hpv₀ : pderiv s v₀ = 0 :=
      (pderiv_eq_zero_iff_degreeOf_eq_zero s v₀).mpr
        (mem_supported_iff_forall_degreeOf_eq_zero.mp hv₀_lt s (lt_irrefl s))
    rw [show D₂ = c⁻¹ • ⁅B₁, D₁⁆ from rfl, smul_apply, Derivation.commutator_apply,
      hD₁_k, show B₁ = X s • pderiv s from rfl, smul_pderiv_apply_X,
      ite_eq_right (Fin.ne_of_lt hks_lt), map_zero, sub_zero, smul_apply, smul_eq_mul,
      map_add, hpv₀, add_zero, pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_X_self,
      mul_one, mul_comm (X s) (C c), C_mul', smul_smul, inv_mul_cancel₀ hc, one_smul]
  let B₂ : W := (X k ^ 2 : MvPolynomial (Fin n) K) • pderiv s
  have hB₂S : B₂ ∈ S :=
    hle (triangularSubalgebra_le_affineTriangularSubalgebra n K
      (X_pow_smul_pderiv_mem_triangularSubalgebra K hks_lt 2))
  have h2Xk_lt : (2 * X k : MvPolynomial (Fin n) K) ∈ supported K {j : Fin n | j < s} :=
    Subalgebra.mul_mem _ (two_mem_supported _)
      (X_mem_supported.mpr (show k ∈ {j : Fin n | j < s} from hks_lt))
  let B₃ : W := ((X s * (2 * X k)) : MvPolynomial (Fin n) K) • pderiv s
  have hB₃S : B₃ ∈ S := by
    have hmem := add_X_mul_smul_pderiv_mem_affineTriangularSubalgebra (i := s)
      (Subalgebra.zero_mem (supported K {j : Fin n | j < s})) h2Xk_lt
    rw [zero_add] at hmem
    exact hle hmem
  let E : W := ⁅B₂, D₂⁆ + B₃
  have hES : E ∈ S := S.add_mem (S.lie_mem hB₂S hD₂S) hB₃S
  have hEm : ∀ m : Fin n, k < m → E (X m) = 0 := fun m hm ↦ by
    rw [show E = ⁅B₂, D₂⁆ + B₃ from rfl, add_apply, Derivation.commutator_apply,
      hD₂_gt m hm, map_zero, zero_sub,
      show B₂ = X k ^ 2 • pderiv s from rfl, smul_pderiv_apply_X,
      show B₃ = (X s * (2 * X k)) • pderiv s from rfl, smul_pderiv_apply_X]
    split_ifs with hms
    · subst hms
      rw [sq, D₂.leibniz, smul_eq_mul, hD₂_k]
      ring
    · rw [map_zero, neg_zero, add_zero]
  have hEk : E (X k) = C 1 * X k ^ 2 := by
    have hks_ne : k ≠ s := Fin.ne_of_lt hks_lt
    rw [show E = ⁅B₂, D₂⁆ + B₃ from rfl, add_apply, Derivation.commutator_apply,
      hD₂_k, show B₂ = X k ^ 2 • pderiv s from rfl, smul_pderiv_apply_X, smul_pderiv_apply_X,
      show B₃ = (X s * (2 * X k)) • pderiv s from rfl, smul_pderiv_apply_X,
      ite_eq_left rfl, ite_eq_right hks_ne, ite_eq_right hks_ne, map_zero, sub_zero, add_zero,
      map_one, one_mul]
  exact false_of_mem_apply_X_eq_C_mul_X_sq hle k hES one_ne_zero hEk hEm

private theorem false_of_maximal_isSolvable_eq {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {S : LieSubalgebra K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))}
    [LieAlgebra.IsSolvable S] (hle : affineTriangularSubalgebra n K ≤ S) (k : Fin n)
    {D : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)} (hDS : D ∈ S)
    (hDk : HasDerivIndex D k) (hdeg_k_two : 2 ≤ (D (X k)).degreeOf k)
    (hsupp_k : D (X k) ∈ supported K {j : Fin n | j ≤ k}) : False := by
  let W := Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)
  have hp_mem : ∀ i : Fin n, (pderiv i : W) ∈ S := fun i ↦
    hle (pderiv_mem_affineTriangularSubalgebra K i)
  have hdeg_pderiv : 1 ≤ (pderiv k (D (X k))).degreeOf k :=
    one_le_degreeOf_pderiv_of_two_le_degreeOf hdeg_k_two
  obtain ⟨β, c, g, hc, hg_ne_k, hβ_pderiv⟩ :=
    exists_multiIndexDeriv_pderiv_eq_C_mul_X_add_of_one_le_degreeOf hdeg_pderiv
  obtain ⟨D₁, hD₁S, hD₁_X⟩ :=
    exists_mem_forall_apply_X_eq_multiIndexDeriv hp_mem hDS β
  have hD₁_gt : ∀ m : Fin n, k < m → D₁ (X m) = 0 := fun m hm ↦ by
    rw [hD₁_X m, hDk.apply_X_eq_zero_of_lt hm, map_zero]
  have hD₁k_le : D₁ (X k) ∈ supported K {j : Fin n | j ≤ k} := by
    rw [hD₁_X k]
    exact multiIndexDeriv_pderiv_mem_supported hsupp_k β
  have hp_D₁k : pderiv k (D₁ (X k)) = C c * X k + g := by
    rw [hD₁_X k, pderiv_multiIndexDeriv_comm, hβ_pderiv]
  have hXk_le : (X k : MvPolynomial (Fin n) K) ∈ supported K {j : Fin n | j ≤ k} :=
    X_mem_supported.mpr (by simp)
  have hg_lt : g ∈ supported K {j : Fin n | j < k} := by
    have hp_le : pderiv k (D₁ (X k)) ∈ supported K {j : Fin n | j ≤ k} :=
      pderiv_mem_supported_local k hD₁k_le
    have hCcXk : C c * (X k : MvPolynomial (Fin n) K) ∈ supported K {j : Fin n | j ≤ k} :=
      Subalgebra.mul_mem _ (by rw [← algebraMap_eq]; exact Subalgebra.algebraMap_mem _ c) hXk_le
    have hg_le : g ∈ supported K {j : Fin n | j ≤ k} := by
      have hsub : pderiv k (D₁ (X k)) - C c * X k = g := by rw [hp_D₁k]; ring
      exact hsub ▸ Subalgebra.sub_mem _ hp_le hCcXk
    exact mem_supported_lt_of_le_and_ne hg_le hg_ne_k
  let r : MvPolynomial (Fin n) K := D₁ (X k) - (X k * g + C (c / 2) * X k ^ 2)
  have hr_lt : r ∈ supported K {j : Fin n | j < k} := by
    have hg_le : g ∈ supported K {j : Fin n | j ≤ k} := by
      refine supported_mono ?_ hg_lt
      intro j hj
      rw [Set.mem_ofPred_eq] at hj ⊢
      exact le_of_lt hj
    have hr_le : r ∈ supported K {j : Fin n | j ≤ k} :=
      Subalgebra.sub_mem _ hD₁k_le
        (Subalgebra.add_mem _ (Subalgebra.mul_mem _ hXk_le hg_le)
          (Subalgebra.mul_mem _
            (by rw [← algebraMap_eq]; exact Subalgebra.algebraMap_mem _ (c / 2))
            (Subalgebra.pow_mem _ hXk_le 2)))
    have hpg : pderiv k g = 0 :=
      (pderiv_eq_zero_iff_degreeOf_eq_zero k g).mpr
        (mem_supported_iff_forall_degreeOf_eq_zero.mp hg_lt k (lt_irrefl k))
    have hp_sq : pderiv k (C (c / 2) * (X k : MvPolynomial (Fin n) K) ^ 2) = C c * X k := by
      have h2 : (2 : MvPolynomial (Fin n) K) = C 2 := (map_ofNat C 2).symm
      rw [pderiv_mul, pderiv_C, zero_mul, zero_add, sq, pderiv_mul, pderiv_X_self,
        show 1 * (X k : MvPolynomial (Fin n) K) + X k * 1 = 2 * X k by ring,
        h2, ← mul_assoc, ← map_mul, div_mul_cancel₀ c two_ne_zero]
    have hpr : pderiv k r = 0 := by
      change pderiv k (D₁ (X k) - (X k * g + C (c / 2) * X k ^ 2)) = 0
      rw [map_sub, map_add, hp_D₁k, pderiv_mul, pderiv_X_self, one_mul, hpg, mul_zero,
        add_zero, hp_sq]
      ring
    have hr_ne_k : r ∈ supported K {j : Fin n | j ≠ k} := by
      rw [mem_supported_iff_forall_degreeOf_eq_zero]
      intro j hj
      have hjk : j = k := by
        by_contra hne
        exact hj hne
      subst hjk
      exact (pderiv_eq_zero_iff_degreeOf_eq_zero j r).mp hpr
    exact mem_supported_lt_of_le_and_ne hr_le hr_ne_k
  let A : W := (r + X k * g) • pderiv k
  have hAS : A ∈ S :=
    hle (add_X_mul_smul_pderiv_mem_affineTriangularSubalgebra hr_lt hg_lt)
  let D₂ : W := D₁ - A
  have hD₂S : D₂ ∈ S := S.sub_mem hD₁S hAS
  have hD₂_gt : ∀ m : Fin n, k < m → D₂ (X m) = 0 := fun m hm ↦ by
    rw [show D₂ = D₁ - A from rfl, sub_apply, hD₁_gt m hm,
      show A = (r + X k * g) • pderiv k from rfl, smul_pderiv_apply_X,
      ite_eq_right (Fin.ne_of_gt hm), sub_self]
  have hD₂_k : D₂ (X k) = C (c / 2) * X k ^ 2 := by
    rw [show D₂ = D₁ - A from rfl, sub_apply,
      show A = (r + X k * g) • pderiv k from rfl, smul_pderiv_apply_X, ite_eq_left rfl,
      show r = D₁ (X k) - (X k * g + C (c / 2) * X k ^ 2) from rfl]
    ring
  exact false_of_mem_apply_X_eq_C_mul_X_sq hle k hD₂S (div_ne_zero hc two_ne_zero) hD₂_k hD₂_gt

/-- Over any characteristic-zero field `K`, the affine-triangular subalgebra
`affineTriangularSubalgebra n K` is a maximal solvable Lie subalgebra of
`Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)`. -/
theorem maximal_isSolvable_affineTriangularSubalgebra (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    Maximal
      (fun S : LieSubalgebra K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) ↦
        LieAlgebra.IsSolvable S)
      (affineTriangularSubalgebra n K) := by
  let W := Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)
  refine ⟨inferInstance, fun S hSolv hle ↦ ?_⟩
  have : LieAlgebra.IsSolvable S := hSolv
  by_contra hnot_le
  obtain ⟨D_init, hD_init_S, hD_init_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  have hD_init_ne : D_init ≠ 0 := by
    rintro rfl
    exact hD_init_not (affineTriangularSubalgebra n K).zero_mem
  obtain ⟨k_init, hk_init⟩ := exists_hasDerivIndex_of_ne_zero hD_init_ne
  let Pk : Set (Fin n) :=
    {k : Fin n | ∃ D ∈ S, D ∉ affineTriangularSubalgebra n K ∧ HasDerivIndex D k}
  obtain ⟨k, ⟨D, hDS, hD_not, hDk⟩, hk_min⟩ :=
    WellFounded.has_min wellFounded_lt Pk ⟨k_init, D_init, hD_init_S, hD_init_not, hk_init⟩
  have hnot_smul : (D (X k) • pderiv k : W) ∉ affineTriangularSubalgebra n K := by
    intro hmem_aff
    let E : W := D - D (X k) • pderiv k
    have hES : E ∈ S := S.sub_mem hDS (hle hmem_aff)
    have hE_not : E ∉ affineTriangularSubalgebra n K := fun hE_aff ↦
      hD_not (by simpa [E, sub_add_cancel] using
        (affineTriangularSubalgebra n K).add_mem hE_aff hmem_aff)
    have hE_ne : E ≠ 0 := fun hE0 ↦ hE_not (hE0 ▸ (affineTriangularSubalgebra n K).zero_mem)
    obtain ⟨k', hk'⟩ := exists_hasDerivIndex_of_ne_zero hE_ne
    have hk'_lt : k' < k := by
      by_contra hnot_lt
      have hkle : k ≤ k' := le_of_not_gt hnot_lt
      have hzero : E (X k') = 0 := by
        rw [show E = D - D (X k) • pderiv k from rfl, sub_apply, smul_pderiv_apply_X]
        rcases eq_or_lt_of_le hkle with heq | hgt
        · subst heq
          rw [ite_eq_left rfl, sub_self]
        · rw [hDk.apply_X_eq_zero_of_lt hgt, ite_eq_right (Fin.ne_of_gt hgt), sub_self]
      exact hk'.apply_X_ne_zero hzero
    exact hk_min k' ⟨E, hES, hE_not, hk'⟩ hk'_lt
  have htot : 1 ≤ (D (X k)).totalDegree := by
    by_contra hdeg0
    have hsupp_lt : D (X k) ∈ supported K {j : Fin n | j < k} := by
      rw [mem_supported_iff_forall_degreeOf_eq_zero]
      intro j _
      have hle_tot := degreeOf_le_totalDegree (D (X k)) j
      omega
    exact hnot_smul (smul_pderiv_mem_affineTriangularSubalgebra_of_supported hsupp_lt)
  obtain ⟨s, hs_idx⟩ := exists_hasPolyIndex_of_one_le_totalDegree htot
  obtain ⟨hdeg_s, hsupp_s⟩ := hasPolyIndex_iff_degreeOf_and_supported.mp hs_idx
  have hks : k ≤ s := by
    by_contra hlt_sk
    push Not at hlt_sk
    have hsupp_lt : D (X k) ∈ supported K {j : Fin n | j < k} := by
      refine supported_mono ?_ hsupp_s
      intro j hj
      exact lt_of_le_of_lt hj hlt_sk
    exact hnot_smul (smul_pderiv_mem_affineTriangularSubalgebra_of_supported hsupp_lt)
  rcases lt_or_eq_of_le hks with hks_lt | rfl
  · exact false_of_maximal_isSolvable_lt hle hks_lt hDS hDk hdeg_s hsupp_s
  · have hdeg_k_two : 2 ≤ (D (X k)).degreeOf k := by
      by_contra hle_one
      exact hnot_smul
        (smul_pderiv_mem_affineTriangularSubalgebra_of_supported_and_degreeOf hsupp_s (by omega))
    exact false_of_maximal_isSolvable_eq hle k hDS hDk hdeg_k_two hsupp_s

/-! ### 3. Concrete intended-domain non-vacuity witness over $\mathbb{C}$ -/

/-- Concrete intended-domain witness over the algebraically closed characteristic-zero field `ℂ` in
three variables (`n = 3`): `ℂ` is algebraically closed, `triangularSubalgebra 3 ℂ` is strictly
contained in `affineTriangularSubalgebra 3 ℂ`, `affineTriangularSubalgebra 3 ℂ` has exact derived
length `6`, and `affineTriangularSubalgebra 3 ℂ` is a maximal solvable Lie subalgebra of
`Derivation ℂ (MvPolynomial (Fin 3) ℂ) (MvPolynomial (Fin 3) ℂ)`. -/
theorem affineTriangularSubalgebra_complex_three_witness :
    IsAlgClosed ℂ ∧
      triangularSubalgebra 3 ℂ < affineTriangularSubalgebra 3 ℂ ∧
      LieAlgebra.derivedLength ℂ (affineTriangularSubalgebra 3 ℂ) = 6 ∧
      Maximal
        (fun S : LieSubalgebra ℂ (Derivation ℂ (MvPolynomial (Fin 3) ℂ) (MvPolynomial (Fin 3) ℂ)) ↦
          LieAlgebra.IsSolvable S)
        (affineTriangularSubalgebra 3 ℂ) :=
  ⟨Complex.isAlgClosed,
    triangularSubalgebra_lt_affineTriangularSubalgebra (by decide) ℂ,
    derivedLength_affineTriangularSubalgebra 3 ℂ,
    maximal_isSolvable_affineTriangularSubalgebra 3 ℂ⟩

end Papers.arxiv_2310_05243
