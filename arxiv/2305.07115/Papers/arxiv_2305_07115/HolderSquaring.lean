module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabia Hameed, Sidra Nosheen, "Relationship
   between the 2n-points binary and (3n-1)-points quaternary approximating subdivision schemes",
   arXiv:2305.07115 (v1), https://arxiv.org/abs/2305.07115. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07115.HolderJSR
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# Binary-to-Quaternary Symbol Squaring and Joint Spectral Radius Reduction

This module develops the general binary-to-quaternary symbol-squaring theorem: given a binary
residual symbol `ν(c) = ∑_{k=0}^t e_k c^k`, the squared-symbol coefficients `polyMulSq e`
represent `V(c) = ν(c) * ν(c^2)`, the quaternary transition matrices `E_q` (`q < 4`) are block
lower-triangular with top-left `t × t` blocks equal to the binary 2-step products
`E_{q₁} * E_{q₂}`, the quaternary Dyn–Levin joint spectral radius equals
`max (ρ₂ ^ 2) ((e 0) ^ 2)`, the quaternary Hölder regularity equals the binary Hölder regularity
whenever `|e 0| ≤ ρ₂`, and every quaternary shift `q` has `L^∞` operator norm bounded by the
maximum `L^∞` norm of the four binary 2-step products. All results are proved under standard
Lean axioms.

## Main declarations

* `polyMulSq`, `polyMulSq_zero`, `polyMulSq_nonneg`, `laurentOfCoeff`,
  `laurentOfCoeff_polyMulSq`: coefficient vector and Laurent-polynomial identity for
  `V(c) = ν(c) * ν(c^2)`.
* `transitionMatrix_four_topLeft_eq_mul`, `transitionMatrix_four_topRight_eq_zero`,
  `transitionMatrix_four_botRight_eq_zero_of_lt`, `transitionMatrix_four_botRight_diag_eq_zero`,
  `transitionMatrix_four_diag_t`: exact block structure of `transitionMatrix 4 (polyMulSq e) q`.
* `jointSpectralRadius_dynLevin_quaternary_eq`, `holderRegularity_quaternary_eq_binary`:
  general binary-to-quaternary joint-spectral-radius squaring and Hölder regularity invariance.
* `rowSum_transitionMatrix_four_le`, `norm_transitionMatrix_four_le_max_prod2`,
  `max_opNorm_transitionMatrix_four_eq_max_prod2`,
  `jointSpectralRadius_paperTransition_four_le_max_prod2`: 1-step `L^∞` operator-norm bounds
  and exact maximum identity relating quaternary transition matrices to binary 2-step products.

## Source correspondence

Formalizes the general binary-to-quaternary regularity reduction underlying Section 4 of
Rabia Hameed and Sidra Nosheen, *Relationship Between the $2n$-points Binary and
$(3n-1)$-points Quaternary Approximating Subdivision Schemes*, `arXiv:2305.07115v1`.
-/

public section

namespace Papers.arxiv_2305_07115

open scoped Matrix NNReal Matrix.Norms.Operator LaurentPolynomial

/-- Coefficients of the squared-symbol product `V(c) = ν(c) * ν(c^2)` given the coefficients
`e : Fin (t + 1) → ℝ` of `ν(c) = ∑_{k=0}^t e_k c^k`. -/
def polyMulSq {t : ℕ} (e : Fin (t + 1) → ℝ) : Fin (3 * t + 1) → ℝ :=
  fun k ↦ ∑ b : Fin (t + 1),
    if h : 2 * b.1 ≤ k.1 ∧ k.1 - 2 * b.1 ≤ t then
      e ⟨k.1 - 2 * b.1, by omega⟩ * e b
    else 0

theorem polyMulSq_def {t : ℕ} (e : Fin (t + 1) → ℝ) :
    polyMulSq e = fun k ↦ ∑ b : Fin (t + 1),
      if h : 2 * b.1 ≤ k.1 ∧ k.1 - 2 * b.1 ≤ t then
        e ⟨k.1 - 2 * b.1, by omega⟩ * e b
      else 0 := by rfl

/-- Entrywise evaluation of `polyMulSq`. -/
@[simp]
theorem polyMulSq_apply {t : ℕ} (e : Fin (t + 1) → ℝ) (k : Fin (3 * t + 1)) :
    polyMulSq e k = ∑ b : Fin (t + 1),
      if h : 2 * b.1 ≤ k.1 ∧ k.1 - 2 * b.1 ≤ t then
        e ⟨k.1 - 2 * b.1, by omega⟩ * e b
      else 0 := by rfl

/-- Constant term of `polyMulSq e` equals `(e 0) ^ 2`. -/
theorem polyMulSq_zero {t : ℕ} (e : Fin (t + 1) → ℝ) :
    polyMulSq e 0 = (e 0) ^ 2 := by
  simp [sq]

/-- Nonnegativity of `polyMulSq` for nonnegative coefficient vectors. -/
theorem polyMulSq_nonneg {t : ℕ} {e : Fin (t + 1) → ℝ} (he : ∀ k, 0 ≤ e k)
    (k : Fin (3 * t + 1)) :
    0 ≤ polyMulSq e k := by
  rw [polyMulSq_apply]
  refine Finset.sum_nonneg fun b _ ↦ ?_
  split_ifs with h
  · exact mul_nonneg (he _) (he _)
  · exact le_rfl

/-- The Laurent polynomial `∑_{k=0}^t e_k T^k` associated to a coefficient vector
`e : Fin (t + 1) → ℝ`. -/
noncomputable def laurentOfCoeff {t : ℕ} (e : Fin (t + 1) → ℝ) : LaurentPolynomial ℝ :=
  ∑ k : Fin (t + 1), LaurentPolynomial.C (e k) * LaurentPolynomial.T (k.1 : ℤ)

theorem laurentOfCoeff_def {t : ℕ} (e : Fin (t + 1) → ℝ) :
    laurentOfCoeff e =
      ∑ k : Fin (t + 1), LaurentPolynomial.C (e k) * LaurentPolynomial.T (k.1 : ℤ) := by rfl

private lemma mapDomainRingHom_mulLeft_two_C (r : ℝ) :
    AddMonoidAlgebra.mapDomainRingHom ℝ (AddMonoidHom.mulLeft (2 : ℤ))
      (LaurentPolynomial.C r) = LaurentPolynomial.C r := by
  rw [AddMonoidAlgebra.mapDomainRingHom_apply]
  change AddMonoidAlgebra.mapDomain (AddMonoidHom.mulLeft (2 : ℤ))
      (AddMonoidAlgebra.single (0 : ℤ) r) = AddMonoidAlgebra.single (0 : ℤ) r
  rw [AddMonoidAlgebra.mapDomain_single]
  simp

private lemma mapDomainRingHom_mulLeft_two_T (n : ℤ) :
    AddMonoidAlgebra.mapDomainRingHom ℝ (AddMonoidHom.mulLeft (2 : ℤ))
      (LaurentPolynomial.T n) = LaurentPolynomial.T (2 * n) := by
  rw [AddMonoidAlgebra.mapDomainRingHom_apply]
  change AddMonoidAlgebra.mapDomain (AddMonoidHom.mulLeft (2 : ℤ))
      (AddMonoidAlgebra.single n (1 : ℝ)) = AddMonoidAlgebra.single (2 * n) (1 : ℝ)
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

/-- `polyMulSq e` gives the exact coefficients of `ν(c) * ν(c^2)` in `LaurentPolynomial ℝ`. -/
theorem laurentOfCoeff_polyMulSq {t : ℕ} (e : Fin (t + 1) → ℝ) :
    laurentOfCoeff (polyMulSq e) =
      laurentOfCoeff e *
        AddMonoidAlgebra.mapDomainRingHom ℝ (AddMonoidHom.mulLeft (2 : ℤ))
          (laurentOfCoeff e) := by
  have hcomp :
      AddMonoidAlgebra.mapDomainRingHom ℝ (AddMonoidHom.mulLeft (2 : ℤ)) (laurentOfCoeff e) =
      ∑ b : Fin (t + 1), LaurentPolynomial.C (e b) * LaurentPolynomial.T (2 * (b.1 : ℤ)) := by
    rw [laurentOfCoeff_def, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_mul, mapDomainRingHom_mulLeft_two_C, mapDomainRingHom_mulLeft_two_T]
  rw [hcomp, laurentOfCoeff_def, laurentOfCoeff_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm (a b : Fin (t + 1)) :
      (LaurentPolynomial.C (e a) * LaurentPolynomial.T (a.1 : ℤ)) *
        (LaurentPolynomial.C (e b) * LaurentPolynomial.T (2 * (b.1 : ℤ))) =
      LaurentPolynomial.C (e a * e b) * LaurentPolynomial.T ((a.1 + 2 * b.1 : ℕ) : ℤ) := by
    calc (LaurentPolynomial.C (e a) * LaurentPolynomial.T (a.1 : ℤ)) *
            (LaurentPolynomial.C (e b) * LaurentPolynomial.T (2 * (b.1 : ℤ)))
        = (LaurentPolynomial.C (e a) * LaurentPolynomial.C (e b)) *
            (LaurentPolynomial.T (a.1 : ℤ) * LaurentPolynomial.T (2 * (b.1 : ℤ))) := by ring
      _ = LaurentPolynomial.C (e a * e b) * LaurentPolynomial.T ((a.1 + 2 * b.1 : ℕ) : ℤ) := by
          rw [← map_mul, ← LaurentPolynomial.T_add]; push_cast; rfl
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hlhs : ∑ k : Fin (3 * t + 1),
        LaurentPolynomial.C (polyMulSq e k) * LaurentPolynomial.T (k.1 : ℤ) =
      ∑ b : Fin (t + 1), ∑ k : Fin (3 * t + 1),
        if h : 2 * b.1 ≤ k.1 ∧ k.1 - 2 * b.1 ≤ t then
          LaurentPolynomial.C (e ⟨k.1 - 2 * b.1, by omega⟩ * e b) *
            LaurentPolynomial.T (k.1 : ℤ)
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [polyMulSq_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
  rw [hlhs]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  let pK3 : Fin (3 * t + 1) → Prop := fun k ↦ 2 * b.1 ≤ k.1 ∧ k.1 - 2 * b.1 ≤ t
  let term3 : Fin (3 * t + 1) → LaurentPolynomial ℝ := fun k ↦
    if h : pK3 k then
      LaurentPolynomial.C (e ⟨k.1 - 2 * b.1, by omega⟩ * e b) * LaurentPolynomial.T (k.1 : ℤ)
    else 0
  change ∑ k : Fin (3 * t + 1), term3 k = _
  have hfilt : ∑ k : Fin (3 * t + 1), term3 k = ∑ k ∈ Finset.univ.filter pK3, term3 k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : pK3 k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      dsimp only [term3]
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h hk]
  rw [hfilt]
  symm
  let fwd3 : Fin (t + 1) → Fin (3 * t + 1) := fun a ↦ ⟨a.1 + 2 * b.1, by omega⟩
  let inv3 : Fin (3 * t + 1) → Fin (t + 1) := fun k ↦
    if h : pK3 k then ⟨k.1 - 2 * b.1, by omega⟩ else 0
  have hfwd3_p (a : Fin (t + 1)) : pK3 (fwd3 a) := by
    dsimp only [pK3, fwd3]; omega
  refine Finset.sum_nbij' fwd3 inv3
    (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfwd3_p a⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ ↦ by
      have hp := hfwd3_p a
      dsimp only [inv3]; split_ifs
      ext; dsimp only [fwd3]; omega)
    (fun k hk ↦ by
      have hk' : pK3 k := (Finset.mem_filter.mp hk).2
      dsimp only [inv3]; split_ifs
      ext; dsimp only [fwd3]; dsimp only [pK3] at hk'; omega)
    (fun a _ ↦ by
      have hp := hfwd3_p a
      dsimp only [term3]; split_ifs
      have ha : (⟨(fwd3 a).1 - 2 * b.1, by omega⟩ : Fin (t + 1)) = a := by
        ext; dsimp only [fwd3]; omega
      rw [ha])

/-- The top-left `t × t` block of `transitionMatrix 4 (polyMulSq e) (q₁ + 2 * q₂)` equals the
product `transitionMatrix 2 e q₁ * transitionMatrix 2 e q₂` for `q₁, q₂ < 2`. -/
theorem transitionMatrix_four_topLeft_eq_mul {t : ℕ} (e : Fin (t + 1) → ℝ)
    {q₁ q₂ : ℕ} (hq₁ : q₁ < 2) (hq₂ : q₂ < 2) (i j : Fin t) :
    transitionMatrix 4 (polyMulSq e) (q₁ + 2 * q₂) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ =
      (transitionMatrix 2 e q₁ * transitionMatrix 2 e q₂) i j := by
  simp only [transitionMatrix_apply, Matrix.mul_apply]
  let idx4 : ℤ := ((3 * t : ℕ) : ℤ) + (i.1 + 1 : ℤ) - ((4 : ℕ) : ℤ) * (j.1 + 1 : ℤ) +
    ((q₁ + 2 * q₂ : ℕ) : ℤ)
  let idx1 (k : Fin t) : ℤ :=
    (t : ℤ) + (i.1 + 1 : ℤ) - ((2 : ℕ) : ℤ) * (k.1 + 1 : ℤ) + (q₁ : ℤ)
  let idx2 (k : Fin t) : ℤ :=
    (t : ℤ) + (k.1 + 1 : ℤ) - ((2 : ℕ) : ℤ) * (j.1 + 1 : ℤ) + (q₂ : ℤ)
  have hsum_idx (k : Fin t) : idx1 k + 2 * idx2 k = idx4 := by
    dsimp only [idx1, idx2, idx4]; omega
  split_ifs with h4
  · rw [polyMulSq_apply]
    have h4_eq : 0 ≤ idx4 ∧ idx4 ≤ ((3 * t : ℕ) : ℤ) := h4
    set N : ℕ := idx4.toNat with hN_def
    have hN_int : (N : ℤ) = idx4 := Int.toNat_of_nonneg h4_eq.1
    have hN_le : N ≤ 3 * t := by omega
    let pB : Fin (t + 1) → Prop := fun b ↦ 2 * b.1 ≤ N ∧ N - 2 * b.1 ≤ t
    let c1 : Fin t → Prop := fun k ↦ 0 ≤ idx1 k ∧ idx1 k ≤ (t : ℤ)
    let c2 : Fin t → Prop := fun k ↦ 0 ≤ idx2 k ∧ idx2 k ≤ (t : ℤ)
    let pK : Fin t → Prop := fun k ↦ c1 k ∧ c2 k
    let termB : Fin (t + 1) → ℝ := fun b ↦
      if h : pB b then e ⟨N - 2 * b.1, by omega⟩ * e b else 0
    let termK : Fin t → ℝ := fun k ↦
      (if h : c1 k then e ⟨(idx1 k).toNat, by omega⟩ else 0) *
      (if h : c2 k then e ⟨(idx2 k).toNat, by omega⟩ else 0)
    change ∑ b : Fin (t + 1), termB b = ∑ k : Fin t, termK k
    have hlhs : ∑ b : Fin (t + 1), termB b = ∑ b ∈ Finset.univ.filter pB, termB b := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : pB b
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb]
        dsimp only [termB]; split_ifs; rfl
    have hrhs : ∑ k : Fin t, termK k = ∑ k ∈ Finset.univ.filter pK, termK k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h1 : c1 k
      · by_cases h2 : c2 k
        · have hp : pK k := ⟨h1, h2⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
        · have hp : ¬ pK k := fun h ↦ h2 h.2
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
          dsimp only [termK]; split_ifs; simp
      · have hp : ¬ pK k := fun h ↦ h1 h.1
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
        dsimp only [termK]; split_ifs <;> simp
    rw [hlhs, hrhs]
    have hb_bounds (b : Fin (t + 1)) (hb : pB b) :
        q₂ + t ≤ b.1 + 2 * j.1 + 1 ∧ b.1 + 2 * j.1 + 1 - (q₂ + t) < t := by
      have hq₁_le : q₁ ≤ 1 := Nat.lt_succ_iff.mp hq₁
      have hq₂_le : q₂ ≤ 1 := Nat.lt_succ_iff.mp hq₂
      have h1 : 2 * b.1 ≤ N := hb.1
      have h2 : N - 2 * b.1 ≤ t := hb.2
      dsimp only [idx4] at hN_int
      omega
    let fwd : Fin (t + 1) → Fin t := fun b ↦
      if hb : pB b then ⟨b.1 + 2 * j.1 + 1 - (q₂ + t), (hb_bounds b hb).2⟩ else i
    let inv : Fin t → Fin (t + 1) := fun k ↦
      if hk : pK k then ⟨(idx2 k).toNat, by have := hk.2; omega⟩ else 0
    have hfwd_val (b : Fin (t + 1)) (hb' : pB b) :
        (fwd b).1 = b.1 + 2 * j.1 + 1 - (q₂ + t) := by
      dsimp only [fwd]; split_ifs; rfl
    have hinv_val (k : Fin t) (hk' : pK k) : (inv k).1 = (idx2 k).toNat := by
      dsimp only [inv]; split_ifs; rfl
    have hfwd_mem (b : Fin (t + 1)) (hb : b ∈ Finset.univ.filter pB) :
        fwd b ∈ Finset.univ.filter pK := by
      have hb' : pB b := (Finset.mem_filter.mp hb).2
      have hbd := hb_bounds b hb'
      have hidx2_eq : idx2 (fwd b) = (b.1 : ℤ) := by
        dsimp only [idx2]; rw [hfwd_val b hb']; omega
      have hidx1_eq : idx1 (fwd b) = (N : ℤ) - 2 * (b.1 : ℤ) := by
        have hs := hsum_idx (fwd b)
        rw [hidx2_eq, ← hN_int] at hs; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩
      · dsimp only [c1]; rw [hidx1_eq]; have := hb'.1; have := hb'.2; omega
      · dsimp only [c2]; rw [hidx2_eq]; omega
    have hinv_mem (k : Fin t) (hk : k ∈ Finset.univ.filter pK) :
        inv k ∈ Finset.univ.filter pB := by
      have hk' : pK k := (Finset.mem_filter.mp hk).2
      have h1 := hk'.1
      have h2 := hk'.2
      have hidx2_nat : (((idx2 k).toNat : ℕ) : ℤ) = idx2 k := Int.toNat_of_nonneg h2.1
      have hs := hsum_idx k
      rw [← hN_int] at hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [pB]; rw [hinv_val k hk']; dsimp only [c1, c2] at h1 h2; omega
    refine Finset.sum_nbij' fwd inv hfwd_mem hinv_mem ?_ ?_ ?_
    · intro b hb
      have hb' : pB b := (Finset.mem_filter.mp hb).2
      have hfk : pK (fwd b) := (Finset.mem_filter.mp (hfwd_mem b hb)).2
      have hbd := hb_bounds b hb'
      have hidx2_eq : idx2 (fwd b) = (b.1 : ℤ) := by
        dsimp only [idx2]; rw [hfwd_val b hb']; omega
      ext
      rw [hinv_val (fwd b) hfk, hidx2_eq]; omega
    · intro k hk
      have hk' : pK k := (Finset.mem_filter.mp hk).2
      have hib : pB (inv k) := (Finset.mem_filter.mp (hinv_mem k hk)).2
      set m : ℕ := (idx2 k).toNat
      have hm : (m : ℤ) = idx2 k := Int.toNat_of_nonneg hk'.2.1
      have haddZ : ((m + 2 * j.1 + 1 : ℕ) : ℤ) = ((k.1 + (q₂ + t) : ℕ) : ℤ) := by
        push_cast; dsimp only [idx2] at hm; omega
      ext
      rw [hfwd_val (inv k) hib, hinv_val k hk']
      exact Nat.sub_eq_of_eq_add (Int.ofNat.inj haddZ)
    · intro b hb
      have hb' : pB b := (Finset.mem_filter.mp hb).2
      have hfk : pK (fwd b) := (Finset.mem_filter.mp (hfwd_mem b hb)).2
      have hbd := hb_bounds b hb'
      have hidx2_eq : idx2 (fwd b) = (b.1 : ℤ) := by
        dsimp only [idx2]; rw [hfwd_val b hb']; omega
      have hidx1_eq : idx1 (fwd b) = ((N - 2 * b.1 : ℕ) : ℤ) := by
        have hs := hsum_idx (fwd b)
        have := hb'.1
        rw [hidx2_eq, ← hN_int] at hs; omega
      have hB_eq : termB b = e ⟨N - 2 * b.1, by have := hb'.2; omega⟩ * e b := by
        dsimp only [termB]; split_ifs; rfl
      have hK_eq : termK (fwd b) =
          e ⟨(idx1 (fwd b)).toNat, by have := hfk.1; omega⟩ *
          e ⟨(idx2 (fwd b)).toNat, by have := hfk.2; omega⟩ := by
        dsimp only [termK]; have := hfk.1; have := hfk.2
        split_ifs; rfl
      rw [hB_eq, hK_eq]
      congr 1 <;> congr 1 <;> ext <;> dsimp only
      · rw [hidx1_eq]; omega
      · rw [hidx2_eq]; omega
  · symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with h1 h2 h2
    · exfalso; apply h4
      have hs := hsum_idx k
      omega
    · simp
    · simp
    · simp

/-- The top-right `t × 2t` block of `transitionMatrix 4 (polyMulSq e) q` vanishes for `q < 4`. -/
theorem transitionMatrix_four_topRight_eq_zero {t : ℕ} (e : Fin (t + 1) → ℝ)
    {q : ℕ} (hq : q < 4) (i j : Fin (3 * t)) (hi : i.1 < t) (hj : t ≤ j.1) :
    transitionMatrix 4 (polyMulSq e) q i j = 0 := by
  simp only [transitionMatrix_apply]; split_ifs <;> first | omega | rfl

/-- The bottom-right `2t × 2t` block of `transitionMatrix 4 (polyMulSq e) q` is lower-triangular
for `q < 4`. -/
theorem transitionMatrix_four_botRight_eq_zero_of_lt {t : ℕ} (e : Fin (t + 1) → ℝ)
    {q : ℕ} (hq : q < 4) (i j : Fin (3 * t)) (hi : t ≤ i.1) (hij : i.1 < j.1) :
    transitionMatrix 4 (polyMulSq e) q i j = 0 := by
  simp only [transitionMatrix_apply]; split_ifs <;> first | omega | rfl

/-- Every diagonal entry strictly below index `t` in `transitionMatrix 4 (polyMulSq e) q`
vanishes for `q < 4`. -/
theorem transitionMatrix_four_botRight_diag_eq_zero {t : ℕ} (e : Fin (t + 1) → ℝ)
    {q : ℕ} (hq : q < 4) (i : Fin (3 * t)) (hi : t < i.1) :
    transitionMatrix 4 (polyMulSq e) q i i = 0 := by
  simp only [transitionMatrix_apply]; split_ifs <;> first | omega | rfl

/-- The `(t, t)` diagonal entry of `transitionMatrix 4 (polyMulSq e) q` equals `(e 0) ^ 2` for
`q = 3` and `0` for `q < 3`. -/
theorem transitionMatrix_four_diag_t {t : ℕ} (ht : 0 < t) (e : Fin (t + 1) → ℝ)
    {q : ℕ} (hq : q < 4) :
    transitionMatrix 4 (polyMulSq e) q ⟨t, by omega⟩ ⟨t, by omega⟩ =
      if q = 3 then (e 0) ^ 2 else 0 := by
  simp only [transitionMatrix_apply]
  split_ifs with h1 h2 h2
  · convert polyMulSq_zero e using 2; ext; simp only [Fin.val_zero]; omega
  · omega
  · omega
  · rfl

/-- Exact joint spectral radius formula for the quaternary Dyn–Levin transition matrix family
of `V(c) = ν(c) * ν(c^2)`: it equals the maximum of the squared binary joint spectral radius
and `(e 0) ^ 2`. -/
theorem jointSpectralRadius_dynLevin_quaternary_eq {t : ℕ} (ht : 0 < t)
    (e : Fin (t + 1) → ℝ) :
    Matrix.jointSpectralRadius (dynLevinFamily 4 (polyMulSq e)) =
      max ((Matrix.jointSpectralRadius (dynLevinFamily 2 e)) ^ 2) ((e 0) ^ 2) := by
  let eSplit : Fin (3 * t) ≃ Fin (t + 2 * t) := finCongr (by omega)
  let S4 : Set (Matrix (Fin (3 * t)) (Fin (3 * t)) ℝ) := dynLevinFamily 4 (polyMulSq e)
  let S4' : Set (Matrix (Fin (t + 2 * t)) (Fin (t + 2 * t)) ℝ) :=
    Matrix.reindex eSplit eSplit '' S4
  have hS4' : Bornology.IsBounded S4' :=
    ((dynLevinFamily_finite 4 (polyMulSq e)).image _).isBounded
  have h0_split : ∀ M ∈ S4', ∀ (i : Fin t) (j : Fin (2 * t)),
      M (Fin.castAdd (2 * t) i) (Fin.natAdd t j) = 0 := by
    rintro _ ⟨M₀, hM₀, rfl⟩ i j
    obtain ⟨q, rfl⟩ := (mem_dynLevinFamily_iff 4 (polyMulSq e) M₀).mp hM₀
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, eSplit]
    exact transitionMatrix_four_topRight_eq_zero e q.2 _ _ (by simp) (by simp)
  have htopLeft :
      blockTopLeft '' S4' =
        {M : Matrix (Fin t) (Fin t) ℝ |
          ∃ A ∈ dynLevinFamily 2 e, ∃ B ∈ dynLevinFamily 2 e, M = A * B} := by
    ext M
    simp only [S4', S4, Set.mem_image, exists_exists_and_eq_and, Set.mem_ofPred_eq,
      mem_dynLevinFamily_iff]
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      refine ⟨transitionMatrix 2 e (q.1 % 2), ⟨⟨q.1 % 2, Nat.mod_lt _ (by omega)⟩, rfl⟩,
        transitionMatrix 2 e (q.1 / 2), ⟨⟨q.1 / 2, by omega⟩, rfl⟩, ?_⟩
      ext i j
      simp only [blockTopLeft_apply, Matrix.reindex_apply, Matrix.submatrix_apply, eSplit]
      conv_lhs => rw [(Nat.mod_add_div q.1 2).symm]
      exact transitionMatrix_four_topLeft_eq_mul e (Nat.mod_lt _ (by omega)) (by omega) i j
    · rintro ⟨_, ⟨q₁, rfl⟩, _, ⟨q₂, rfl⟩, rfl⟩
      refine ⟨transitionMatrix 4 (polyMulSq e) (q₁.1 + 2 * q₂.1),
        ⟨⟨q₁.1 + 2 * q₂.1, by omega⟩, rfl⟩, ?_⟩
      ext i j
      simp only [blockTopLeft_apply, Matrix.reindex_apply, Matrix.submatrix_apply, eSplit]
      exact transitionMatrix_four_topLeft_eq_mul e q₁.2 q₂.2 i j
  let SB : Set (Matrix (Fin (2 * t)) (Fin (2 * t)) ℝ) := blockBotRight '' S4'
  let eB : Fin (2 * t) ≃ Fin (1 + (2 * t - 1)) := finCongr (by omega)
  let SB' : Set (Matrix (Fin (1 + (2 * t - 1))) (Fin (1 + (2 * t - 1))) ℝ) :=
    Matrix.reindex eB eB '' SB
  have hSB' : Bornology.IsBounded SB' :=
    ((((dynLevinFamily_finite 4 (polyMulSq e)).image _).image _).image _).isBounded
  have h0_B : ∀ M ∈ SB', ∀ (i : Fin 1) (j : Fin (2 * t - 1)),
      M (Fin.castAdd (2 * t - 1) i) (Fin.natAdd 1 j) = 0 := by
    rintro _ ⟨_, ⟨_, ⟨M₀, hM₀, rfl⟩, rfl⟩, rfl⟩ i j
    obtain ⟨q, rfl⟩ := (mem_dynLevinFamily_iff 4 (polyMulSq e) M₀).mp hM₀
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, blockBotRight_apply, eB, eSplit]
    exact transitionMatrix_four_botRight_eq_zero_of_lt e q.2 _ _ (by simp) (by simp)
  have hidx0 : eSplit.symm (Fin.natAdd t (eB.symm (Fin.castAdd (2 * t - 1) 0))) =
      ⟨t, by omega⟩ := by ext; simp [eSplit, eB]
  have htop1 : Matrix.jointSpectralRadius (blockTopLeft '' SB') = (e 0) ^ 2 := by
    have hbdd1 : Bornology.IsBounded (blockTopLeft '' SB') :=
      (((((dynLevinFamily_finite 4 (polyMulSq e)).image _).image _).image _).image _).isBounded
    have hmem3 : ((e 0) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∈ blockTopLeft '' SB' := by
      have h3_in : transitionMatrix 4 (polyMulSq e) 3 ∈ S4 :=
        (mem_dynLevinFamily_iff 4 (polyMulSq e) _).mpr ⟨⟨3, by omega⟩, rfl⟩
      refine ⟨Matrix.reindex eB eB
        (blockBotRight (Matrix.reindex eSplit eSplit (transitionMatrix 4 (polyMulSq e) 3))),
        ⟨_, ⟨_, ⟨_, h3_in, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [blockTopLeft_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        blockBotRight_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [hidx0, transitionMatrix_four_diag_t ht e (q := 3) (by omega)]
      simp
    have hperron3 : (e 0) ^ 2 ≤
        Matrix.perronRoot ((e 0) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      rw [Matrix.perronRoot_smul, Matrix.perronRoot_one, mul_one, abs_of_nonneg (sq_nonneg _)]
    refine jointSpectralRadius_eq_of_perronRoot_eq_norm_bound hbdd1 hmem3 hperron3 ?_
    rintro _ ⟨_, ⟨_, ⟨_, ⟨M₀, hM₀, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨q, rfl⟩ := (mem_dynLevinFamily_iff 4 (polyMulSq e) M₀).mp hM₀
    refine linfty_opNorm_le_of_rowSum_le (sq_nonneg _) fun i ↦ ?_
    rw [Fin.eq_zero i]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, blockTopLeft_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, blockBotRight_apply]
    rw [hidx0, transitionMatrix_four_diag_t ht e q.2]
    split_ifs
    · rw [abs_of_nonneg (sq_nonneg _)]
    · rw [abs_zero]; exact sq_nonneg _
  have hbotRest : Matrix.jointSpectralRadius (blockBotRight '' SB') = 0 := by
    have hbddR : Bornology.IsBounded (blockBotRight '' SB') :=
      (((((dynLevinFamily_finite 4 (polyMulSq e)).image _).image _).image _).image _).isBounded
    refine jointSpectralRadius_strictlyLowerTriangular_eq_zero hbddR ?_
    rintro _ ⟨_, ⟨_, ⟨_, ⟨M₀, hM₀, rfl⟩, rfl⟩, rfl⟩, rfl⟩ i j hij
    obtain ⟨q, rfl⟩ := (mem_dynLevinFamily_iff 4 (polyMulSq e) M₀).mp hM₀
    simp only [blockBotRight_apply, Matrix.reindex_apply, Matrix.submatrix_apply, eB, eSplit]
    rcases lt_or_eq_of_le hij with hlt | heq
    · exact transitionMatrix_four_botRight_eq_zero_of_lt e q.2 _ _ (by simp) (by simp [hlt])
    · have hij' : i = j := Fin.ext heq
      subst hij'
      exact transitionMatrix_four_botRight_diag_eq_zero e q.2 _ (by simp)
  have hSB_jsr : Matrix.jointSpectralRadius SB = (e 0) ^ 2 := by
    rw [← jointSpectralRadius_reindex eB SB,
      jointSpectralRadius_blockLowerTriangular hSB' h0_B, htop1, hbotRest,
      max_eq_left (sq_nonneg _)]
  rw [← jointSpectralRadius_reindex eSplit S4,
    jointSpectralRadius_blockLowerTriangular hS4' h0_split, htopLeft,
    jointSpectralRadius_prod_set_eq_sq (dynLevinFamily_isBounded 2 e), hSB_jsr]

/-- General binary-to-quaternary Hölder regularity invariance: whenever `0 < t`, the binary
Dyn–Levin joint spectral radius `ρ₂` is positive, and `|e 0| ≤ ρ₂`, the quaternary scheme
associated to `V(c) = ν(c) * ν(c^2)` has the exact same Hölder regularity as the binary scheme. -/
theorem holderRegularity_quaternary_eq_binary {p t : ℕ} (ht : 0 < t)
    {e : Fin (t + 1) → ℝ}
    (hpos : 0 < Matrix.jointSpectralRadius (dynLevinFamily 2 e))
    (he0 : |e 0| ≤ Matrix.jointSpectralRadius (dynLevinFamily 2 e)) :
    holderRegularity 4 p (polyMulSq e) = holderRegularity 2 p e := by
  rw [holderRegularity_def, holderRegularity_def,
    jointSpectralRadius_dynLevin_quaternary_eq ht e]
  set ρ₂ := Matrix.jointSpectralRadius (dynLevinFamily 2 e)
  have hsq_le : (e 0) ^ 2 ≤ ρ₂ ^ 2 := by
    rw [← sq_abs (e 0)]
    exact sq_le_sq.mpr (by rw [abs_of_pos hpos, abs_abs]; exact he0)
  rw [max_eq_left hsq_le]
  have hlog : Real.logb (4 : ℕ) (ρ₂ ^ 2) = Real.logb (2 : ℕ) ρ₂ := by
    rw [Real.logb, Real.logb]
    have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow, Real.log_pow]
    push_cast
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp [hlog2]
  rw [hlog]

/-- Every row `i` of `transitionMatrix 4 (polyMulSq e) q` (for any shift `q : ℕ`) has `L^∞` row
sum bounded by `‖transitionMatrix 2 e (r % 2) * transitionMatrix 2 e (r / 2)‖`, where
`r = (3 * t + i + 1 + q) % 4`. -/
theorem rowSum_transitionMatrix_four_le {t : ℕ} (ht : 0 < t) (e : Fin (t + 1) → ℝ)
    (q : ℕ) (i : Fin (3 * t)) :
    let r : ℕ := (3 * t + i.1 + 1 + q) % 4
    ∑ j : Fin (3 * t), |transitionMatrix 4 (polyMulSq e) q i j| ≤
      ‖transitionMatrix 2 e (r % 2) * transitionMatrix 2 e (r / 2)‖ := by
  intro r
  have hr : r < 4 := Nat.mod_lt _ (by omega)
  have hr_split : r % 2 + 2 * (r / 2) = r := Nat.mod_add_div r 2
  let iLast : Fin t := ⟨t - 1, by omega⟩
  have hrow_eq :
      (∑ j' : Fin t,
        |(transitionMatrix 2 e (r % 2) * transitionMatrix 2 e (r / 2)) iLast j'|) =
      ∑ j' : Fin t,
        |transitionMatrix 4 (polyMulSq e) r ⟨t - 1, by omega⟩ ⟨j'.1, by omega⟩| := by
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    have htl := transitionMatrix_four_topLeft_eq_mul e
      (q₁ := r % 2) (q₂ := r / 2) (Nat.mod_lt r (by omega)) (by omega) iLast j'
    rw [hr_split] at htl
    rw [htl]
  refine le_trans ?_ (rowSum_le_linfty_opNorm _ iLast)
  rw [hrow_eq]
  let idxOf (j : Fin (3 * t)) : ℤ :=
    ((3 * t : ℕ) : ℤ) + (i.1 + 1 : ℤ) - ((4 : ℕ) : ℤ) * (j.1 + 1 : ℤ) + (q : ℤ)
  let pJ : Fin (3 * t) → Prop := fun j ↦ 0 ≤ idxOf j ∧ idxOf j ≤ ((3 * t : ℕ) : ℤ)
  have hfilt :
      (∑ j : Fin (3 * t), |transitionMatrix 4 (polyMulSq e) q i j|) =
      ∑ j ∈ Finset.univ.filter pJ, |transitionMatrix 4 (polyMulSq e) q i j| := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : pJ j
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
      simp only [transitionMatrix_apply]
      split_ifs
      · contradiction
      · exact abs_zero
  rw [hfilt]
  have hidx_mod (j : Fin (3 * t)) (hj : pJ j) : (idxOf j).toNat % 4 = r := by
    set m : ℕ := (idxOf j).toNat
    have hnat : (m : ℤ) = idxOf j := Int.toNat_of_nonneg hj.1
    have hcongrZ : ((m + 4 * (j.1 + 1) : ℕ) : ℤ) = ((3 * t + i.1 + 1 + q : ℕ) : ℤ) := by
      push_cast; dsimp only [idxOf] at hnat; omega
    have hcongr : m + 4 * (j.1 + 1) = 3 * t + i.1 + 1 + q := Int.ofNat.inj hcongrZ
    have hmod_eq : (m + 4 * (j.1 + 1)) % 4 = r := by rw [hcongr]
    simpa [Nat.add_mul_mod_self_left] using hmod_eq
  have hdiv_lt (j : Fin (3 * t)) (hj : pJ j) : (idxOf j).toNat / 4 ≤ t - 1 := by
    set m : ℕ := (idxOf j).toNat
    have hnat : (m : ℤ) = idxOf j := Int.toNat_of_nonneg hj.1
    have hle : m ≤ 3 * t := by have := hj.2; omega
    omega
  let φ : Fin (3 * t) → Fin t := fun j ↦
    if hj : pJ j then ⟨t - 1 - (idxOf j).toNat / 4, by have := hdiv_lt j hj; omega⟩ else ⟨0, ht⟩
  have hφ_val (j : Fin (3 * t)) (hj : pJ j) : (φ j).1 = t - 1 - (idxOf j).toNat / 4 := by
    dsimp only [φ]; split_ifs; rfl
  have hinj : Set.InjOn φ (Finset.univ.filter pJ) := by
    intro j₁ hj₁ j₂ hj₂ hEq
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    have hnat1 : ((idxOf j₁).toNat : ℤ) = idxOf j₁ := Int.toNat_of_nonneg h1.1
    have hnat2 : ((idxOf j₂).toNat : ℤ) = idxOf j₂ := Int.toNat_of_nonneg h2.1
    have hmod1 : (idxOf j₁).toNat % 4 = r := hidx_mod j₁ h1
    have hmod2 : (idxOf j₂).toNat % 4 = r := hidx_mod j₂ h2
    have hd1 := hdiv_lt j₁ h1
    have hd2 := hdiv_lt j₂ h2
    have hval := congrArg Fin.val hEq
    rw [hφ_val j₁ h1, hφ_val j₂ h2] at hval
    have hdiv : (idxOf j₁).toNat / 4 = (idxOf j₂).toNat / 4 := by omega
    have htoNat : (idxOf j₁).toNat = (idxOf j₂).toNat := by omega
    have hidx_eq : idxOf j₁ = idxOf j₂ := by omega
    dsimp only [idxOf] at hidx_eq
    exact Fin.ext (by omega)
  have hmatch (j : Fin (3 * t)) (hj : j ∈ Finset.univ.filter pJ) :
      |transitionMatrix 4 (polyMulSq e) q i j| =
        |transitionMatrix 4 (polyMulSq e) r ⟨t - 1, by omega⟩ ⟨(φ j).1, by omega⟩| := by
    have hj' := (Finset.mem_filter.mp hj).2
    have hnat : ((idxOf j).toNat : ℤ) = idxOf j := Int.toNat_of_nonneg hj'.1
    have hmod : (idxOf j).toNat % 4 = r := hidx_mod j hj'
    have hd := hdiv_lt j hj'
    let idxR : ℤ :=
      ((3 * t : ℕ) : ℤ) + ((t - 1 : ℕ) + 1 : ℤ) - ((4 : ℕ) : ℤ) * ((φ j).1 + 1 : ℤ) + (r : ℤ)
    have hidx_eq : idxR = idxOf j := by
      dsimp only [idxR]
      rw [hφ_val j hj']
      have hdiv_mod : 4 * ((idxOf j).toNat / 4) + r = (idxOf j).toNat := by omega
      omega
    have hr_cond : 0 ≤ idxR ∧ idxR ≤ ((3 * t : ℕ) : ℤ) := by
      rw [hidx_eq]; exact hj'
    simp only [transitionMatrix_apply]
    let lhsTerm : ℝ :=
      if h : 0 ≤ idxOf j ∧ idxOf j ≤ ((3 * t : ℕ) : ℤ) then
        polyMulSq e ⟨(idxOf j).toNat, by omega⟩
      else 0
    let rhsTerm : ℝ :=
      if h : 0 ≤ idxR ∧ idxR ≤ ((3 * t : ℕ) : ℤ) then
        polyMulSq e ⟨idxR.toNat, by omega⟩
      else 0
    change |lhsTerm| = |rhsTerm|
    have hl : lhsTerm = polyMulSq e ⟨(idxOf j).toNat, by have := hj'.2; omega⟩ := by
      dsimp only [pJ] at hj'
      dsimp only [lhsTerm]; split_ifs; rfl
    have hr' : rhsTerm = polyMulSq e ⟨idxR.toNat, by have := hr_cond.2; omega⟩ := by
      dsimp only [rhsTerm]; split_ifs; rfl
    rw [hl, hr']
    congr 2; ext; dsimp only; rw [hidx_eq]
  calc ∑ j ∈ Finset.univ.filter pJ, |transitionMatrix 4 (polyMulSq e) q i j|
      = ∑ j ∈ Finset.univ.filter pJ,
          |transitionMatrix 4 (polyMulSq e) r ⟨t - 1, by omega⟩ ⟨(φ j).1, by omega⟩| :=
        Finset.sum_congr rfl hmatch
    _ = ∑ j' ∈ (Finset.univ.filter pJ).image φ,
          |transitionMatrix 4 (polyMulSq e) r ⟨t - 1, by omega⟩ ⟨j'.1, by omega⟩| :=
        (Finset.sum_image (f := fun j' : Fin t ↦
          |transitionMatrix 4 (polyMulSq e) r ⟨t - 1, by omega⟩ ⟨j'.1, by omega⟩|)
          fun j₁ hj₁ j₂ hj₂ hEq ↦ hinj hj₁ hj₂ hEq).symm
    _ ≤ ∑ j' : Fin t,
          |transitionMatrix 4 (polyMulSq e) r ⟨t - 1, by omega⟩ ⟨j'.1, by omega⟩| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _

/-- For every shift `q : ℕ`, the `L^∞` operator norm of `transitionMatrix 4 (polyMulSq e) q` is
bounded above by the maximum `L^∞` operator norm of the four binary 2-step products
`transitionMatrix 2 e q₁ * transitionMatrix 2 e q₂`. -/
theorem norm_transitionMatrix_four_le_max_prod2 {t : ℕ} (ht : 0 < t)
    (e : Fin (t + 1) → ℝ) (q : ℕ) :
    ‖transitionMatrix 4 (polyMulSq e) q‖ ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin 2 × Fin 2 ↦ ‖transitionMatrix 2 e p.1.1 * transitionMatrix 2 e p.2.1‖) := by
  have hM : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin 2 × Fin 2 ↦ ‖transitionMatrix 2 e p.1.1 * transitionMatrix 2 e p.2.1‖) :=
    (norm_nonneg _).trans
      (Finset.le_sup'
        (fun p : Fin 2 × Fin 2 ↦ ‖transitionMatrix 2 e p.1.1 * transitionMatrix 2 e p.2.1‖)
        (Finset.mem_univ (0, 0)))
  refine linfty_opNorm_le_of_rowSum_le hM fun i ↦ ?_
  let r : ℕ := (3 * t + i.1 + 1 + q) % 4
  have hr : r < 4 := Nat.mod_lt _ (by omega)
  let p₀ : Fin 2 × Fin 2 := (⟨r % 2, Nat.mod_lt _ (by omega)⟩, ⟨r / 2, by omega⟩)
  exact (rowSum_transitionMatrix_four_le ht e q i).trans
    (Finset.le_sup'
      (fun p : Fin 2 × Fin 2 ↦ ‖transitionMatrix 2 e p.1.1 * transitionMatrix 2 e p.2.1‖)
      (Finset.mem_univ p₀))

/-- Exact 1-step `L^∞` operator-norm identity: the maximum `L^∞` norm of the four quaternary
Dyn–Levin matrices equals the maximum `L^∞` norm of the four binary 2-step products. -/
theorem max_opNorm_transitionMatrix_four_eq_max_prod2 {t : ℕ} (ht : 0 < t)
    (e : Fin (t + 1) → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun q : Fin 4 ↦ ‖transitionMatrix 4 (polyMulSq e) q.1‖) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin 2 × Fin 2 ↦ ‖transitionMatrix 2 e p.1.1 * transitionMatrix 2 e p.2.1‖) := by
  refine le_antisymm
    (Finset.sup'_le Finset.univ_nonempty _ fun q _ ↦
      norm_transitionMatrix_four_le_max_prod2 ht e q.1)
    (Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_)
  let q : Fin 4 := ⟨p.1.1 + 2 * p.2.1, by omega⟩
  let emb : Fin t → Fin (3 * t) := fun j ↦ ⟨j.1, by omega⟩
  have hle : ‖transitionMatrix 2 e p.1.1 * transitionMatrix 2 e p.2.1‖ ≤
      ‖transitionMatrix 4 (polyMulSq e) q.1‖ := by
    refine linfty_opNorm_le_of_rowSum_le (norm_nonneg _) fun i ↦ ?_
    have himg :
        (∑ j ∈ (Finset.univ : Finset (Fin t)).image emb,
          |transitionMatrix 4 (polyMulSq e) q.1 (emb i) j|) =
        ∑ j : Fin t, |transitionMatrix 4 (polyMulSq e) q.1 (emb i) (emb j)| :=
      Finset.sum_image (g := emb) fun a _ b _ hab ↦
        Fin.ext (by simpa [emb] using congrArg Fin.val hab)
    calc ∑ j : Fin t, |(transitionMatrix 2 e p.1.1 * transitionMatrix 2 e p.2.1) i j|
        = ∑ j : Fin t, |transitionMatrix 4 (polyMulSq e) q.1 (emb i) (emb j)| :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [transitionMatrix_four_topLeft_eq_mul e p.1.2 p.2.2 i j]
      _ = ∑ j ∈ (Finset.univ : Finset (Fin t)).image emb,
            |transitionMatrix 4 (polyMulSq e) q.1 (emb i) j| := himg.symm
      _ ≤ ∑ j : Fin (3 * t), |transitionMatrix 4 (polyMulSq e) q.1 (emb i) j| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
      _ ≤ ‖transitionMatrix 4 (polyMulSq e) q.1‖ := rowSum_le_linfty_opNorm _ (emb i)
  exact hle.trans (Finset.le_sup'
    (fun r : Fin 4 ↦ ‖transitionMatrix 4 (polyMulSq e) r.1‖) (Finset.mem_univ q))

/-- The joint spectral radius of the extended quaternary transition family `paperTransitionFamily`
is bounded above by the maximum `L^∞` operator norm of the four binary 2-step products. -/
theorem jointSpectralRadius_paperTransition_four_le_max_prod2 {t : ℕ} (ht : 0 < t)
    (e : Fin (t + 1) → ℝ) :
    Matrix.jointSpectralRadius (paperTransitionFamily 4 (polyMulSq e)) ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin 2 × Fin 2 ↦ ‖transitionMatrix 2 e p.1.1 * transitionMatrix 2 e p.2.1‖) :=
  jointSpectralRadius_paperTransition_le_of_norm_le
    ((norm_nonneg _).trans (Finset.le_sup'
      (fun p : Fin 2 × Fin 2 ↦ ‖transitionMatrix 2 e p.1.1 * transitionMatrix 2 e p.2.1‖)
      (Finset.mem_univ (0, 0))))
    fun q ↦ norm_transitionMatrix_four_le_max_prod2 ht e q.1

end Papers.arxiv_2305_07115
