module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bharadwaj, Serkan Hoşten, "Complex
   Critical Points of Deep Linear Neural Networks", arXiv:2301.12651 (v1),
   https://arxiv.org/abs/2301.12651v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.NewtonPolytope
public import PaperLib.Geometry.Convex.MixedVolume.Basic
public import Papers.arxiv_2301_12651.AffineBezout
public import Papers.arxiv_2301_12651.NetworkModel

import Mathlib.Tactic

/-!
# Sample-Size Invariance of Gradient Supports, Newton Polytopes, and BKK Bounds

This module formalizes the sample-size invariance of the monomial support, Newton polytope, and
Bernstein–Khovanskii–Kushnirenko (BKK) mixed volume bound for the gradient polynomial system of a
deep linear neural network (`arXiv:2301.12651v1`, Proposition `prop:sameBKK`):

1. **Symbolic Gram-matrix formulation and homogeneous degree decomposition**:
   `gradLossGramPoly Z T e` replaces the empirical Gram matrices `X * Xᵀ` and `Y * Xᵀ` in
   `gradLossBasePoly` with symbolic matrices `Z` and `T`, splitting cleanly into a homogeneous
   component `gradLossGramDegTop Z e` of total degree `2 * H + 1` and a homogeneous component
   `gradLossGramDegMid T e` of total degree `H`, disjoint from one another for `1 ≤ H`.
2. **Linearity in `(Z, T)` and rank-1 spanning**:
   Every monomial coefficient of `gradLossGramDegTop Z e` is linear in `Z` and every monomial
   coefficient of `gradLossGramDegMid T e` is linear in `T`. Since symmetric matrices are spanned
   by rank-1 outer products `x xᵀ` and arbitrary matrices are spanned by rank-1 outer products
   `y xᵀ`, every monomial in `genericGradLossSupport H d e` has a nonzero coefficient polynomial
   over any characteristic-zero field for every dataset size `1 ≤ m`.
3. **Invariance of monomial supports, Newton polytopes, and BKK mixed volumes**:
   For any `1 ≤ H`, `1 ≤ m₁`, `1 ≤ m₂`, and layer widths `d : Fin (H + 2) → ℕ`, there exist
   nonzero polynomials `Q₁` and `Q₂` over `ℂ` (and `QR₁`, `QR₂` over `ℝ`) outside whose zero loci
   the gradient systems for `m₁` and `m₂` share identical monomial supports, identical Newton
   polytopes, identical normalized mixed volume BKK bounds `gradLossBKKBound`
   (`N! * Convex.mixedVolume (...)`), and identical affine pointed-Newton-polytope normalized
   mixed volume BKK bounds `gradLossAffineBKKBound`.
-/

@[expose] public section

namespace Papers.arxiv_2301_12651

open scoped Matrix

section SymbolicGramFormulation

/-- Homogeneous top-degree (`2 * H + 1`) part of the symbolic Gram gradient polynomial:
`(U_iᵀ * (W * Z) * V_iᵀ)_e`. -/
noncomputable def gradLossGramDegTop {R : Type*} [CommRing R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (Z : Matrix (Fin (d 0)) (Fin (d 0)) R)
    (e : WeightIdx d) : MvPolynomial (WeightIdx d) R :=
  ((suffixProd (weightVar R d) e.1)ᵀ *
      (totalWeightMatrix (weightVar R d) * Z.map (MvPolynomial.C (σ := WeightIdx d))) *
      (prefixProd (weightVar R d) e.1)ᵀ)
    e.2.1 e.2.2

/-- Homogeneous middle-degree (`H`) part of the symbolic Gram gradient polynomial:
`(U_iᵀ * T * V_iᵀ)_e`. -/
noncomputable def gradLossGramDegMid {R : Type*} [CommRing R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (T : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) R)
    (e : WeightIdx d) : MvPolynomial (WeightIdx d) R :=
  ((suffixProd (weightVar R d) e.1)ᵀ *
      T.map (MvPolynomial.C (σ := WeightIdx d)) *
      (prefixProd (weightVar R d) e.1)ᵀ)
    e.2.1 e.2.2

/-- Symbolic Gram gradient polynomial obtained by replacing `X * Xᵀ` with `Z` and `Y * Xᵀ` with
`T` in `gradLossBasePoly`. -/
noncomputable def gradLossGramPoly {R : Type*} [CommRing R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (Z : Matrix (Fin (d 0)) (Fin (d 0)) R)
    (T : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) R)
    (e : WeightIdx d) : MvPolynomial (WeightIdx d) R :=
  ((suffixProd (weightVar R d) e.1)ᵀ *
      (totalWeightMatrix (weightVar R d) * Z.map (MvPolynomial.C (σ := WeightIdx d)) -
        T.map (MvPolynomial.C (σ := WeightIdx d))) *
      (prefixProd (weightVar R d) e.1)ᵀ)
    e.2.1 e.2.2

theorem gradLossGramPoly_def {R : Type*} [CommRing R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (Z : Matrix (Fin (d 0)) (Fin (d 0)) R)
    (T : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) R)
    (e : WeightIdx d) :
    gradLossGramPoly Z T e =
      ((suffixProd (weightVar R d) e.1)ᵀ *
          (totalWeightMatrix (weightVar R d) * Z.map (MvPolynomial.C (σ := WeightIdx d)) -
            T.map (MvPolynomial.C (σ := WeightIdx d))) *
          (prefixProd (weightVar R d) e.1)ᵀ)
        e.2.1 e.2.2 := rfl

/-- Decomposition of `gradLossGramPoly Z T e` into its degree-`(2 * H + 1)` and degree-`H`
homogeneous components. -/
theorem gradLossGramPoly_homog_split {R : Type*} [CommRing R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (Z : Matrix (Fin (d 0)) (Fin (d 0)) R)
    (T : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) R)
    (e : WeightIdx d) :
    gradLossGramPoly Z T e = gradLossGramDegTop Z e - gradLossGramDegMid T e := by
  simp only [gradLossGramPoly, gradLossGramDegTop, gradLossGramDegMid,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]

/-- Specializing `(Z, T) = (X * Xᵀ, Y * Xᵀ)` recovers `gradLossBasePoly X Y e`. -/
theorem gradLossGramPoly_mul_transpose_eq_basePoly {R : Type*} [CommRing R] {H m : ℕ}
    {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (e : WeightIdx d) :
    gradLossGramPoly (X * Xᵀ) (Y * Xᵀ) e = gradLossBasePoly X Y e := by
  have hXX : (X * Xᵀ).map (MvPolynomial.C (σ := WeightIdx d)) =
      X.map (MvPolynomial.C (σ := WeightIdx d)) *
        (X.map (MvPolynomial.C (σ := WeightIdx d)))ᵀ := by
    ext a b; simp [Matrix.mul_apply]
  have hYX : (Y * Xᵀ).map (MvPolynomial.C (σ := WeightIdx d)) =
      Y.map (MvPolynomial.C (σ := WeightIdx d)) *
        (X.map (MvPolynomial.C (σ := WeightIdx d)))ᵀ := by
    ext a b; simp [Matrix.mul_apply]
  rw [gradLossGramPoly_def, gradLossBasePoly_def, gradLoss_def, hXX, hYX]
  simp [Matrix.mul_assoc]

private lemma map_weightVar {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {H : ℕ} (d : Fin (H + 2) → ℕ) :
    (fun i ↦ (weightVar R d i).map (MvPolynomial.map φ)) = weightVar S d := by
  ext i j k; simp

private lemma map_matrix_C {R S σ : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {p q : Type*} (M : Matrix p q R) :
    (M.map (MvPolynomial.C (σ := σ))).map (MvPolynomial.map φ) =
      (M.map φ).map (MvPolynomial.C (σ := σ)) := by
  ext i j; simp

theorem map_gradLossGramDegTop {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (Z : Matrix (Fin (d 0)) (Fin (d 0)) R) (e : WeightIdx d) :
    MvPolynomial.map φ (gradLossGramDegTop Z e) = gradLossGramDegTop (Z.map φ) e := by
  simp only [gradLossGramDegTop, ← Matrix.map_apply (f := MvPolynomial.map φ),
    Matrix.map_mul, Matrix.transpose_map,
    map_suffixProd, map_totalWeightMatrix, map_prefixProd, map_weightVar, map_matrix_C]

theorem map_gradLossGramDegMid {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (T : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) R) (e : WeightIdx d) :
    MvPolynomial.map φ (gradLossGramDegMid T e) = gradLossGramDegMid (T.map φ) e := by
  simp only [gradLossGramDegMid, ← Matrix.map_apply (f := MvPolynomial.map φ),
    Matrix.map_mul, Matrix.transpose_map,
    map_suffixProd, map_prefixProd, map_weightVar, map_matrix_C]

theorem map_gradLossGramPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (Z : Matrix (Fin (d 0)) (Fin (d 0)) R)
    (T : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) R) (e : WeightIdx d) :
    MvPolynomial.map φ (gradLossGramPoly Z T e) = gradLossGramPoly (Z.map φ) (T.map φ) e := by
  rw [gradLossGramPoly_homog_split, gradLossGramPoly_homog_split, map_sub,
    map_gradLossGramDegTop, map_gradLossGramDegMid]

private lemma isHomogeneous_matrix_mul {R σ p q r : Type*} [CommSemiring R] [Fintype q]
    (A : Matrix p q (MvPolynomial σ R)) (B : Matrix q r (MvPolynomial σ R))
    {da db : ℕ} (hA : ∀ i j, (A i j).IsHomogeneous da)
    (hB : ∀ i j, (B i j).IsHomogeneous db) (i : p) (k : r) :
    ((A * B) i k).IsHomogeneous (da + db) := by
  rw [Matrix.mul_apply]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ (hA i j).mul (hB j k)

/-- Each entry of `layerProd (weightVar R d) a b` is homogeneous of degree `b - a`. -/
theorem isHomogeneous_layerProd_weightVar {R : Type*} [CommSemiring R] {H : ℕ}
    {d : Fin (H + 2) → ℕ} (a b : ℕ) (ha : a ≤ b) (hb : b ≤ H + 1)
    (j : Fin (d ⟨b, Nat.lt_succ_of_le hb⟩))
    (k : Fin (d ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩)) :
    (layerProd (weightVar R d) a b ha hb j k).IsHomogeneous (b - a) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp ha
    simp only [layerProd_self, Matrix.one_apply, Nat.sub_self]
    split_ifs
    · exact MvPolynomial.isHomogeneous_one (WeightIdx d) R
    · exact MvPolynomial.isHomogeneous_zero (WeightIdx d) R 0
  | succ b' ih =>
    obtain rfl | hab := ha.eq_or_lt
    · simp only [layerProd_self, Matrix.one_apply, Nat.sub_self]
      split_ifs
      · exact MvPolynomial.isHomogeneous_one (WeightIdx d) R
      · exact MvPolynomial.isHomogeneous_zero (WeightIdx d) R 0
    · have hle : a ≤ b' := Nat.le_of_lt_succ hab
      have hb' : b' ≤ H + 1 := Nat.le_of_succ_le hb
      rw [layerProd_succ _ hle hb, show b' + 1 - a = 1 + (b' - a) by omega]
      exact isHomogeneous_matrix_mul _ _
        (fun j' r' ↦ MvPolynomial.isHomogeneous_X R _) (fun r' k' ↦ ih hle hb' r' k') j k

/-- `gradLossGramDegTop Z e` is homogeneous of total degree `2 * H + 1`. -/
theorem isHomogeneous_gradLossGramDegTop {R : Type*} [CommRing R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (Z : Matrix (Fin (d 0)) (Fin (d 0)) R) (e : WeightIdx d) :
    (gradLossGramDegTop Z e).IsHomogeneous (2 * H + 1) := by
  have hi : e.1.1 ≤ H := Nat.le_of_lt_succ e.1.isLt
  have hU : ∀ a b, ((suffixProd (weightVar R d) e.1)ᵀ a b).IsHomogeneous (H - e.1.1) := by
    intro a b
    have h := isHomogeneous_layerProd_weightVar (R := R) (e.1.1 + 1) (H + 1) e.1.2 le_rfl b a
    rwa [show H + 1 - (e.1.1 + 1) = H - e.1.1 by omega] at h
  have hW : ∀ a b, (totalWeightMatrix (weightVar R d) a b).IsHomogeneous (H + 1) := by
    intro a b
    have h := isHomogeneous_layerProd_weightVar (R := R) 0 (H + 1) (Nat.zero_le _) le_rfl a b
    rwa [Nat.sub_zero] at h
  have hZ : ∀ a b, ((Z.map (MvPolynomial.C (σ := WeightIdx d))) a b).IsHomogeneous 0 := by
    intro a b
    simp only [Matrix.map_apply]
    exact MvPolynomial.isHomogeneous_C (WeightIdx d) (Z a b)
  have hP : ∀ a b, ((prefixProd (weightVar R d) e.1)ᵀ a b).IsHomogeneous e.1.1 := by
    intro a b
    have h := isHomogeneous_layerProd_weightVar (R := R) 0 e.1.1 (Nat.zero_le _) e.1.2.le b a
    rwa [Nat.sub_zero] at h
  have htot := isHomogeneous_matrix_mul _ _
    (fun r s ↦ isHomogeneous_matrix_mul _ _ hU
      (fun u v ↦ isHomogeneous_matrix_mul _ _ hW hZ u v) r s) hP e.2.1 e.2.2
  rwa [show H - e.1.1 + (H + 1 + 0) + e.1.1 = 2 * H + 1 by omega] at htot

/-- `gradLossGramDegMid T e` is homogeneous of total degree `H`. -/
theorem isHomogeneous_gradLossGramDegMid {R : Type*} [CommRing R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (T : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) R) (e : WeightIdx d) :
    (gradLossGramDegMid T e).IsHomogeneous H := by
  have hi : e.1.1 ≤ H := Nat.le_of_lt_succ e.1.isLt
  have hU : ∀ a b, ((suffixProd (weightVar R d) e.1)ᵀ a b).IsHomogeneous (H - e.1.1) := by
    intro a b
    have h := isHomogeneous_layerProd_weightVar (R := R) (e.1.1 + 1) (H + 1) e.1.2 le_rfl b a
    rwa [show H + 1 - (e.1.1 + 1) = H - e.1.1 by omega] at h
  have hT : ∀ a b, ((T.map (MvPolynomial.C (σ := WeightIdx d))) a b).IsHomogeneous 0 := by
    intro a b
    simp only [Matrix.map_apply]
    exact MvPolynomial.isHomogeneous_C (WeightIdx d) (T a b)
  have hP : ∀ a b, ((prefixProd (weightVar R d) e.1)ᵀ a b).IsHomogeneous e.1.1 := by
    intro a b
    have h := isHomogeneous_layerProd_weightVar (R := R) 0 e.1.1 (Nat.zero_le _) e.1.2.le b a
    rwa [Nat.sub_zero] at h
  have htot := isHomogeneous_matrix_mul _ _
    (fun r s ↦ isHomogeneous_matrix_mul _ _ hU hT r s) hP e.2.1 e.2.2
  rwa [show H - e.1.1 + 0 + e.1.1 = H by omega] at htot

private lemma degree_eq_weight_one {σ : Type*} (α : σ →₀ ℕ) : α.degree = Finsupp.weight 1 α := by
  simp [Finsupp.weight_apply, Finsupp.degree, Finsupp.sum]
  rfl

/-- The degree-`(2 * H + 1)` and degree-`H` components of `gradLossGramPoly` have disjoint
monomial supports. -/
theorem disjoint_support_gradLossGramDegTop_degMid {R : Type*} [CommRing R] {H : ℕ}
    {d : Fin (H + 2) → ℕ}
    (Z : Matrix (Fin (d 0)) (Fin (d 0)) R)
    (T : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) R)
    (e : WeightIdx d) :
    Disjoint (gradLossGramDegTop Z e).support (gradLossGramDegMid T e).support := by
  rw [Finset.disjoint_left]
  intro α htop hmid
  have h1 := isHomogeneous_gradLossGramDegTop Z e (MvPolynomial.mem_support_iff.mp htop)
  have h2 := isHomogeneous_gradLossGramDegMid T e (MvPolynomial.mem_support_iff.mp hmid)
  omega

/-- The support of `gradLossGramPoly Z T e` is the disjoint union of the supports of
`gradLossGramDegTop Z e` and `gradLossGramDegMid T e`. -/
theorem support_gradLossGramPoly_eq_union {R : Type*} [CommRing R] {H : ℕ}
    {d : Fin (H + 2) → ℕ}
    (Z : Matrix (Fin (d 0)) (Fin (d 0)) R)
    (T : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) R)
    (e : WeightIdx d) :
    (gradLossGramPoly Z T e).support =
      (gradLossGramDegTop Z e).support ∪ (gradLossGramDegMid T e).support := by
  classical
  rw [gradLossGramPoly_homog_split]
  have hdisj := disjoint_support_gradLossGramDegTop_degMid Z T e
  ext α
  simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, Finset.mem_union]
  constructor
  · intro hne
    by_cases h1 : (gradLossGramDegTop Z e).coeff α = 0
    · right; intro h2; exact hne (by simp [h1, h2])
    · exact Or.inl h1
  · rintro (h1 | h2)
    · have h2 : (gradLossGramDegMid T e).coeff α = 0 :=
        MvPolynomial.notMem_support_iff.mp
          (Finset.disjoint_left.mp hdisj (MvPolynomial.mem_support_iff.mpr h1))
      simp [h1, h2]
    · have h1 : (gradLossGramDegTop Z e).coeff α = 0 :=
        MvPolynomial.notMem_support_iff.mp
          (Finset.disjoint_right.mp hdisj (MvPolynomial.mem_support_iff.mpr h2))
      simp [h1, h2]

theorem coeff_gradLossGramPoly_of_degree_eq_top {R : Type*} [CommRing R] {H : ℕ}
    {d : Fin (H + 2) → ℕ}
    (Z : Matrix (Fin (d 0)) (Fin (d 0)) R)
    (T : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) R)
    (e : WeightIdx d) {α : WeightIdx d →₀ ℕ} (hα : α.degree = 2 * H + 1) :
    (gradLossGramPoly Z T e).coeff α = (gradLossGramDegTop Z e).coeff α := by
  rw [gradLossGramPoly_homog_split, MvPolynomial.coeff_sub]
  have h0 : (gradLossGramDegMid T e).coeff α = 0 := by
    by_contra hne
    have hdeg := isHomogeneous_gradLossGramDegMid T e hne
    rw [degree_eq_weight_one] at hα
    omega
  rw [h0, sub_zero]

theorem coeff_gradLossGramPoly_of_degree_eq_mid {R : Type*} [CommRing R] {H : ℕ}
    {d : Fin (H + 2) → ℕ}
    (Z : Matrix (Fin (d 0)) (Fin (d 0)) R)
    (T : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) R)
    (e : WeightIdx d) {α : WeightIdx d →₀ ℕ} (hα : α.degree = H) :
    (gradLossGramPoly Z T e).coeff α = - (gradLossGramDegMid T e).coeff α := by
  rw [gradLossGramPoly_homog_split, MvPolynomial.coeff_sub]
  have h0 : (gradLossGramDegTop Z e).coeff α = 0 := by
    by_contra hne
    have hdeg := isHomogeneous_gradLossGramDegTop Z e hne
    rw [degree_eq_weight_one] at hα
    omega
  rw [h0, zero_sub]

end SymbolicGramFormulation

section LinearityAndRankOneSpanning

theorem gradLossGramDegTop_add {R : Type*} [CommRing R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (Z₁ Z₂ : Matrix (Fin (d 0)) (Fin (d 0)) R) (e : WeightIdx d) :
    gradLossGramDegTop (Z₁ + Z₂) e = gradLossGramDegTop Z₁ e + gradLossGramDegTop Z₂ e := by
  have hmap : (Z₁ + Z₂).map (MvPolynomial.C (σ := WeightIdx d)) =
      Z₁.map (MvPolynomial.C (σ := WeightIdx d)) + Z₂.map (MvPolynomial.C (σ := WeightIdx d)) := by
    ext a b; simp
  simp only [gradLossGramDegTop, hmap, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]

theorem gradLossGramDegTop_smul {R : Type*} [CommRing R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (c : R) (Z : Matrix (Fin (d 0)) (Fin (d 0)) R) (e : WeightIdx d) :
    gradLossGramDegTop (c • Z) e = MvPolynomial.C c * gradLossGramDegTop Z e := by
  have hmap : (c • Z).map (MvPolynomial.C (σ := WeightIdx d)) =
      (MvPolynomial.C (σ := WeightIdx d) c) • Z.map (MvPolynomial.C (σ := WeightIdx d)) := by
    ext a b; simp
  simp only [gradLossGramDegTop, hmap, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul]

theorem gradLossGramDegMid_add {R : Type*} [CommRing R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (T₁ T₂ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) R) (e : WeightIdx d) :
    gradLossGramDegMid (T₁ + T₂) e = gradLossGramDegMid T₁ e + gradLossGramDegMid T₂ e := by
  have hmap : (T₁ + T₂).map (MvPolynomial.C (σ := WeightIdx d)) =
      T₁.map (MvPolynomial.C (σ := WeightIdx d)) + T₂.map (MvPolynomial.C (σ := WeightIdx d)) := by
    ext a b; simp
  simp only [gradLossGramDegMid, hmap, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]

theorem gradLossGramDegMid_smul {R : Type*} [CommRing R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (c : R) (T : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) R) (e : WeightIdx d) :
    gradLossGramDegMid (c • T) e = MvPolynomial.C c * gradLossGramDegMid T e := by
  have hmap : (c • T).map (MvPolynomial.C (σ := WeightIdx d)) =
      (MvPolynomial.C (σ := WeightIdx d) c) • T.map (MvPolynomial.C (σ := WeightIdx d)) := by
    ext a b; simp
  simp only [gradLossGramDegMid, hmap, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul]

/-- The `R`-linear functional `Z ↦ (gradLossGramDegTop Z e).coeff α`. -/
noncomputable def gramTopCoeffLin (R : Type*) [CommRing R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (e : WeightIdx d) (α : WeightIdx d →₀ ℕ) :
    Matrix (Fin (d 0)) (Fin (d 0)) R →ₗ[R] R where
  toFun Z := (gradLossGramDegTop Z e).coeff α
  map_add' Z₁ Z₂ := by
    rw [gradLossGramDegTop_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' c Z := by
    rw [gradLossGramDegTop_smul, MvPolynomial.coeff_C_mul, RingHom.id_apply, smul_eq_mul]

/-- The `R`-linear functional `T ↦ (gradLossGramDegMid T e).coeff α`. -/
noncomputable def gramMidCoeffLin (R : Type*) [CommRing R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (e : WeightIdx d) (α : WeightIdx d →₀ ℕ) :
    Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) R →ₗ[R] R where
  toFun T := (gradLossGramDegMid T e).coeff α
  map_add' T₁ T₂ := by
    rw [gradLossGramDegMid_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' c T := by
    rw [gradLossGramDegMid_smul, MvPolynomial.coeff_C_mul, RingHom.id_apply, smul_eq_mul]

private lemma vecMulVec_single_one {R : Type*} [CommRing R] {p n : ℕ}
    (a : Fin p) (b : Fin n) :
    Matrix.vecMulVec (Pi.single a (1 : R)) (Pi.single b (1 : R)) = Matrix.single a b (1 : R) := by
  ext i j
  by_cases ha : a = i <;> by_cases hb : b = j <;> simp [Matrix.vecMulVec_apply, ha, hb]

/-- Any `K`-linear functional on `n × n` matrices over a field `K` with `(2 : K) ≠ 0` that vanishes
on all symmetric rank-1 matrices `Matrix.vecMulVec x x` vanishes on every symmetric matrix `S`. -/
theorem linearMap_eq_zero_of_vecMulVec_self_eq_zero
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (φ : Matrix (Fin n) (Fin n) K →ₗ[K] K)
    (hvec : ∀ x : Fin n → K, φ (Matrix.vecMulVec x x) = 0)
    {S : Matrix (Fin n) (Fin n) K} (hS : S.IsSymm) :
    φ S = 0 := by
  classical
  have hpol : ∀ x y : Fin n → K,
      φ (Matrix.vecMulVec x y + Matrix.vecMulVec y x) = 0 := by
    intro x y
    have hsplit : Matrix.vecMulVec (x + y) (x + y) =
        Matrix.vecMulVec x x + (Matrix.vecMulVec x y + Matrix.vecMulVec y x) +
          Matrix.vecMulVec y y := by
      ext i j; simp [Matrix.vecMulVec_apply]; ring
    have h0 := hvec (x + y)
    rw [hsplit, map_add, map_add, hvec x, hvec y, zero_add, add_zero] at h0
    exact h0
  have hsingle_pair : ∀ (a b : Fin n),
      φ (Matrix.single a b 1) + φ (Matrix.single b a 1) = 0 := by
    intro a b
    rw [← map_add, ← vecMulVec_single_one, ← vecMulVec_single_one]
    exact hpol (Pi.single a 1) (Pi.single b 1)
  have hS_expand : S = ∑ p : Fin n × Fin n, S p.1 p.2 • Matrix.single p.1 p.2 1 := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
    · simp
    · intro p _ hp
      simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      split_ifs with hij
      · exact absurd (Prod.ext hij.1 hij.2) hp
      · exact mul_zero _
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  have hphiS : φ S = ∑ p : Fin n × Fin n, S p.1 p.2 * φ (Matrix.single p.1 p.2 1) := by
    conv_lhs => rw [hS_expand]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hswap : (∑ p : Fin n × Fin n, S p.1 p.2 * φ (Matrix.single p.1 p.2 1)) =
      ∑ p : Fin n × Fin n, S p.1 p.2 * φ (Matrix.single p.2 p.1 1) := by
    refine Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ fun p ↦ ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [hS.apply p.1 p.2]
  have htwo : 2 * φ S = 0 := by
    calc 2 * φ S = φ S + φ S := two_mul (φ S)
      _ = (∑ p : Fin n × Fin n, S p.1 p.2 * φ (Matrix.single p.1 p.2 1)) +
            (∑ p : Fin n × Fin n, S p.1 p.2 * φ (Matrix.single p.2 p.1 1)) :=
          congrArg₂ (· + ·) hphiS (hphiS.trans hswap)
      _ = ∑ p : Fin n × Fin n,
            S p.1 p.2 * (φ (Matrix.single p.1 p.2 1) + φ (Matrix.single p.2 p.1 1)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ = 0 := by simp [hsingle_pair]
  exact (mul_eq_zero.mp htwo).resolve_left h2

/-- Any `R`-linear functional on `p × n` matrices that vanishes on all rank-1 outer products
`Matrix.vecMulVec y x` vanishes identically. -/
theorem linearMap_eq_zero_of_vecMulVec_eq_zero
    {R : Type*} [CommRing R] {p n : ℕ}
    (ψ : Matrix (Fin p) (Fin n) R →ₗ[R] R)
    (hvec : ∀ (y : Fin p → R) (x : Fin n → R), ψ (Matrix.vecMulVec y x) = 0)
    (T : Matrix (Fin p) (Fin n) R) :
    ψ T = 0 := by
  classical
  have hT_expand : T = ∑ q : Fin p × Fin n, T q.1 q.2 • Matrix.single q.1 q.2 1 := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
    · simp
    · intro q _ hq
      simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      split_ifs with hij
      · exact absurd (Prod.ext hij.1 hij.2) hq
      · exact mul_zero _
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [hT_expand, map_sum]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← vecMulVec_single_one, hvec, mul_zero]

/-- Variable index type for the symbolic symmetric Gram matrix `Z` and matrix `T`. -/
abbrev GramIndetIdx {H : ℕ} (d : Fin (H + 2) → ℕ) : Type :=
  (Fin (d 0) × Fin (d 0)) ⊕ (Fin (d (Fin.last (H + 1))) × Fin (d 0))

/-- Symbolic symmetric Gram matrix `Z_indet` with `(a, b)` entry `X (inl (min a b, max a b))`. -/
noncomputable def symmGramZ (R : Type*) [CommSemiring R] {H : ℕ} (d : Fin (H + 2) → ℕ) :
    Matrix (Fin (d 0)) (Fin (d 0)) (MvPolynomial (GramIndetIdx d) R) :=
  Matrix.of fun a b ↦ MvPolynomial.X (Sum.inl (min a b, max a b))

/-- Symbolic cross-Gram matrix `T_indet` with `(a, b)` entry `X (inr (a, b))`. -/
noncomputable def gramT (R : Type*) [CommSemiring R] {H : ℕ} (d : Fin (H + 2) → ℕ) :
    Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) (MvPolynomial (GramIndetIdx d) R) :=
  Matrix.of fun a b ↦ MvPolynomial.X (Sum.inr (a, b))

theorem symmGramZ_isSymm (R : Type*) [CommSemiring R] {H : ℕ} (d : Fin (H + 2) → ℕ) :
    (symmGramZ R d).IsSymm := by
  ext a b
  simp [symmGramZ, min_comm, max_comm]

/-- Evaluation assignment sending `GramIndetIdx d` to the entries of `(Z, T)`. -/
def gramEvalFn {R : Type*} {H : ℕ} {d : Fin (H + 2) → ℕ}
    (Z : Matrix (Fin (d 0)) (Fin (d 0)) R)
    (T : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) R) :
    GramIndetIdx d → R
  | Sum.inl (a, b) => Z a b
  | Sum.inr (a, b) => T a b

private lemma map_eval₂Hom_symmGramZ_of_isSymm {R : Type*} [CommRing R] {H : ℕ}
    {d : Fin (H + 2) → ℕ}
    {Z : Matrix (Fin (d 0)) (Fin (d 0)) R} (hZ : Z.IsSymm)
    (T : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) R) :
    (symmGramZ ℤ d).map (MvPolynomial.eval₂Hom (Int.castRingHom R) (gramEvalFn Z T)) = Z := by
  ext a b
  simp only [Matrix.map_apply, symmGramZ, Matrix.of_apply, MvPolynomial.eval₂Hom_X', gramEvalFn]
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
  · rw [min_eq_right hba, max_eq_left hba, hZ.apply a b]

private lemma map_eval₂Hom_gramT {R : Type*} [CommRing R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (Z : Matrix (Fin (d 0)) (Fin (d 0)) R)
    (T : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) R) :
    (gramT ℤ d).map (MvPolynomial.eval₂Hom (Int.castRingHom R) (gramEvalFn Z T)) = T := by
  ext a b
  simp [gramT, gramEvalFn]

/-- Generic monomial support of the `e`-th gradient polynomial, independent of sample size `m`. -/
noncomputable def genericGradLossSupport (H : ℕ) (d : Fin (H + 2) → ℕ)
    (e : WeightIdx d) : Finset (WeightIdx d →₀ ℕ) :=
  insert (Finsupp.single e 1) (gradLossGramPoly (symmGramZ ℤ d) (gramT ℤ d) e).support

/-- For all `m` and all parameters `(X, Y, Λ)`, the support of `gradLossPoly X Y Λ e` is contained
in `genericGradLossSupport H d e`. -/
theorem support_gradLossPoly_subset_generic {R : Type*} [CommRing R] {H m : ℕ}
    {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ : WeightTuple R H d) (e : WeightIdx d) :
    (gradLossPoly X Y Λ e).support ⊆ genericGradLossSupport H d e := by
  classical
  have hsymm : (X * Xᵀ).IsSymm := by
    ext a b; simp [Matrix.mul_apply, mul_comm]
  have heval :
      MvPolynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom R) (gramEvalFn (X * Xᵀ) (Y * Xᵀ)))
          (gradLossGramPoly (symmGramZ ℤ d) (gramT ℤ d) e) =
        gradLossBasePoly X Y e := by
    rw [map_gradLossGramPoly, map_eval₂Hom_symmGramZ_of_isSymm hsymm, map_eval₂Hom_gramT,
      gradLossGramPoly_mul_transpose_eq_basePoly]
  have hbase_sub :
      (gradLossBasePoly X Y e).support ⊆
        (gradLossGramPoly (symmGramZ ℤ d) (gramT ℤ d) e).support := by
    rw [← heval]
    exact MvPolynomial.support_map_subset _ _
  have hreg_sub :
      (MvPolynomial.C (Λ e.1 e.2.1 e.2.2) * MvPolynomial.X e).support ⊆
        {Finsupp.single e 1} := by
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial]
    exact MvPolynomial.support_monomial_subset
  rw [gradLossPoly_def, genericGradLossSupport]
  refine (MvPolynomial.support_add).trans ?_
  intro α hα
  rcases Finset.mem_union.mp hα with hb | hr
  · exact Finset.mem_insert_of_mem (hbase_sub hb)
  · rw [Finset.mem_singleton.mp (hreg_sub hr)]
    exact Finset.mem_insert_self _ _

/-- Parameter index type `(X, Y, Λ)` for dataset size `m` and network widths `(H, d)`. -/
abbrev DataParamIdx {H : ℕ} (m : ℕ) (d : Fin (H + 2) → ℕ) : Type :=
  (Fin (d 0) × Fin m) ⊕ (Fin (d (Fin.last (H + 1))) × Fin m) ⊕ WeightIdx d

/-- Packs `(X, Y, Λ)` into a coordinate vector `DataParamIdx m d → R`. -/
def packDataParam {R : Type*} {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ : WeightTuple R H d) : DataParamIdx m d → R
  | Sum.inl (j, k) => X j k
  | Sum.inr (Sum.inl (j, k)) => Y j k
  | Sum.inr (Sum.inr e) => Λ e.1 e.2.1 e.2.2

/-- Universal input matrix `X` of parameter indeterminates. -/
noncomputable def univDataX (R : Type*) [CommSemiring R] {H : ℕ} (m : ℕ) (d : Fin (H + 2) → ℕ) :
    Matrix (Fin (d 0)) (Fin m) (MvPolynomial (DataParamIdx m d) R) :=
  Matrix.of fun j k ↦ MvPolynomial.X (Sum.inl (j, k))

/-- Universal output matrix `Y` of parameter indeterminates. -/
noncomputable def univDataY (R : Type*) [CommSemiring R] {H : ℕ} (m : ℕ) (d : Fin (H + 2) → ℕ) :
    Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) (MvPolynomial (DataParamIdx m d) R) :=
  Matrix.of fun j k ↦ MvPolynomial.X (Sum.inr (Sum.inl (j, k)))

/-- Universal regularization tuple `Λ` of parameter indeterminates. -/
noncomputable def univDataLambda (R : Type*) [CommSemiring R] {H : ℕ} (m : ℕ)
    (d : Fin (H + 2) → ℕ) :
    WeightTuple (MvPolynomial (DataParamIdx m d) R) H d :=
  fun i j k ↦ MvPolynomial.X (Sum.inr (Sum.inr ⟨i, j, k⟩))

/-- The coefficient of monomial `α` in `gradLossPoly X Y Λ e`, viewed as a polynomial in the
parameters `(X, Y, Λ)`. -/
noncomputable def gradLossCoeffPoly (R : Type*) [CommRing R] {H : ℕ} (m : ℕ)
    {d : Fin (H + 2) → ℕ} (e : WeightIdx d) (α : WeightIdx d →₀ ℕ) :
    MvPolynomial (DataParamIdx m d) R :=
  (gradLossPoly (univDataX R m d) (univDataY R m d) (univDataLambda R m d) e).coeff α

/-- Evaluating `gradLossCoeffPoly R m e α` at `packDataParam X Y Λ` yields
`(gradLossPoly X Y Λ e).coeff α`. -/
theorem eval_gradLossCoeffPoly {R : Type*} [CommRing R] {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ : WeightTuple R H d) (e : WeightIdx d) (α : WeightIdx d →₀ ℕ) :
    MvPolynomial.eval (packDataParam X Y Λ) (gradLossCoeffPoly R m e α) =
      (gradLossPoly X Y Λ e).coeff α := by
  have hmap := map_gradLossPoly (MvPolynomial.eval (packDataParam X Y Λ))
    (univDataX R m d) (univDataY R m d) (univDataLambda R m d) e
  have hX : (univDataX R m d).map (MvPolynomial.eval (packDataParam X Y Λ)) = X := by
    ext j k; simp [univDataX, packDataParam]
  have hY : (univDataY R m d).map (MvPolynomial.eval (packDataParam X Y Λ)) = Y := by
    ext j k; simp [univDataY, packDataParam]
  have hL : (fun i ↦ ((univDataLambda R m d) i).map (MvPolynomial.eval (packDataParam X Y Λ))) =
      Λ := by
    ext i j k; simp [univDataLambda, packDataParam]
  rw [hX, hY, hL] at hmap
  rw [gradLossCoeffPoly, ← MvPolynomial.coeff_map, hmap]

private lemma single_col_mul_transpose_eq_vecMulVec {R : Type*} [CommRing R] {p n m : ℕ}
    (hm : 1 ≤ m) (y : Fin p → R) (x : Fin n → R) :
    let k₀ : Fin m := ⟨0, by omega⟩
    (Matrix.of fun a k ↦ if k = k₀ then y a else 0) *
      (Matrix.of fun b k ↦ if k = k₀ then x b else 0)ᵀ = Matrix.vecMulVec y x := by
  intro k₀
  ext a b
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply]
  rw [Finset.sum_eq_single k₀]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hnot
    exact absurd (Finset.mem_univ k₀) hnot

private lemma exists_eval_ne_zero_of_ne_zero_of_infinite {K σ : Type*} [Field K] [Infinite K]
    {p : MvPolynomial σ K} (hp : p ≠ 0) :
    ∃ φ : σ → K, MvPolynomial.eval φ p ≠ 0 := by
  have hnot : p ∉ MvPolynomial.vanishingIdeal K (Set.univ : Set (σ → K)) := by
    rwa [MvPolynomial.vanishingIdeal_univ, Ideal.mem_bot]
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hnot
  push Not at hnot
  obtain ⟨φ, _, hφ⟩ := hnot
  exact ⟨φ, by simpa only [MvPolynomial.aeval_eq_eval] using hφ⟩

/-- Over any characteristic-zero field `K`, for any `1 ≤ H`, `1 ≤ m`, and every
`α ∈ genericGradLossSupport H d e`, the coefficient polynomial `gradLossCoeffPoly K m e α` is
nonzero. -/
theorem gradLossCoeffPoly_ne_zero {K : Type*} [Field K] [CharZero K] {H m : ℕ}
    (hH : 1 ≤ H) (hm : 1 ≤ m) {d : Fin (H + 2) → ℕ}
    (e : WeightIdx d) {α : WeightIdx d →₀ ℕ} (hα : α ∈ genericGradLossSupport H d e) :
    gradLossCoeffPoly K m e α ≠ 0 := by
  classical
  have hK_inf : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  rw [genericGradLossSupport, Finset.mem_insert] at hα
  rcases hα with rfl | hgram
  · intro h0
    let Λ₁ : WeightTuple K H d := fun _ _ _ ↦ 1
    have hev := eval_gradLossCoeffPoly (0 : Matrix (Fin (d 0)) (Fin m) K)
      (0 : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) K) Λ₁ e (Finsupp.single e 1)
    rw [h0, map_zero, gradLossPoly_def, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial] at hev
    have hbase0 : gradLossBasePoly (0 : Matrix (Fin (d 0)) (Fin m) K)
        (0 : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) K) e = 0 := by
      have hX0 : ((0 : Matrix (Fin (d 0)) (Fin m) K).map (MvPolynomial.C (σ := WeightIdx d))) =
          0 := by
        ext a b; simp
      rw [gradLossBasePoly_def, gradLoss_def, hX0]
      simp
    rw [hbase0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, zero_add] at hev
    simp [Λ₁] at hev
  · have htop_ne_one : 2 * H + 1 ≠ 1 := by omega
    rw [support_gradLossGramPoly_eq_union, Finset.mem_union] at hgram
    rcases hgram with htop | hmid
    · have hdeg : α.degree = 2 * H + 1 := by
        rw [degree_eq_weight_one]
        exact isHomogeneous_gradLossGramDegTop _ e (MvPolynomial.mem_support_iff.mp htop)
      have hα_ne_single : α ≠ Finsupp.single e 1 :=
        fun heq ↦ htop_ne_one (by simpa [heq] using hdeg)
      let pZ : MvPolynomial (GramIndetIdx d) ℤ :=
        (gradLossGramDegTop (symmGramZ ℤ d) e).coeff α
      have hpZ : pZ ≠ 0 := MvPolynomial.mem_support_iff.mp htop
      let pZK : MvPolynomial (GramIndetIdx d) K := MvPolynomial.map (Int.castRingHom K) pZ
      have hpZK : pZK ≠ 0 := by
        intro h0
        apply hpZ
        exact MvPolynomial.map_injective (Int.castRingHom K) Int.cast_injective
          (by simpa [pZK] using h0)
      obtain ⟨φ, hφ⟩ := exists_eval_ne_zero_of_ne_zero_of_infinite hpZK
      let Z : Matrix (Fin (d 0)) (Fin (d 0)) K :=
        (symmGramZ K d).map (fun p ↦ MvPolynomial.eval φ p)
      have hZ_symm : Z.IsSymm := by
        ext a b
        simp [Z, symmGramZ, min_comm, max_comm]
      have hZ_ne : gramTopCoeffLin K e α Z ≠ 0 := by
        have hmap : MvPolynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom K) φ)
            (gradLossGramDegTop (symmGramZ ℤ d) e) = gradLossGramDegTop Z e := by
          rw [map_gradLossGramDegTop]
          congr 1
          ext a b
          simp [Z, symmGramZ]
        have hcoeff : (gradLossGramDegTop Z e).coeff α = MvPolynomial.eval φ pZK := by
          rw [← hmap, MvPolynomial.coeff_map, MvPolynomial.eval_map]
          rfl
        change (gradLossGramDegTop Z e).coeff α ≠ 0
        rwa [hcoeff]
      have hex_x : ∃ x₀ : Fin (d 0) → K,
          gramTopCoeffLin K e α (Matrix.vecMulVec x₀ x₀) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hZ_ne (linearMap_eq_zero_of_vecMulVec_self_eq_zero two_ne_zero
          (gramTopCoeffLin K e α) hall hZ_symm)
      obtain ⟨x₀, hx₀⟩ := hex_x
      let k₀ : Fin m := ⟨0, by omega⟩
      let X₀ : Matrix (Fin (d 0)) (Fin m) K := Matrix.of fun a k ↦ if k = k₀ then x₀ a else 0
      let Y₀ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) K := 0
      let Λ₀ : WeightTuple K H d := 0
      have hev := eval_gradLossCoeffPoly X₀ Y₀ Λ₀ e α
      have hreg0 : MvPolynomial.C (Λ₀ e.1 e.2.1 e.2.2) * MvPolynomial.X e = 0 := by
        simp [Λ₀]
      have hY0 : Y₀ * X₀ᵀ = 0 := Matrix.zero_mul _
      have hmid0 : gradLossGramDegMid (0 : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) K) e =
          0 := by
        have hT0 : ((0 : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) K).map
            (MvPolynomial.C (σ := WeightIdx d))) = 0 := by
          ext a b; simp
        simp [gradLossGramDegMid, hT0]
      rw [gradLossPoly_def, hreg0, add_zero, ← gradLossGramPoly_mul_transpose_eq_basePoly,
        gradLossGramPoly_homog_split, hY0, hmid0, sub_zero,
        single_col_mul_transpose_eq_vecMulVec hm x₀ x₀] at hev
      intro h0
      rw [h0, map_zero] at hev
      exact hx₀ hev.symm
    · have hdeg : α.degree = H := by
        rw [degree_eq_weight_one]
        exact isHomogeneous_gradLossGramDegMid _ e (MvPolynomial.mem_support_iff.mp hmid)
      let pT : MvPolynomial (GramIndetIdx d) ℤ :=
        (gradLossGramDegMid (gramT ℤ d) e).coeff α
      have hpT : pT ≠ 0 := MvPolynomial.mem_support_iff.mp hmid
      let pTK : MvPolynomial (GramIndetIdx d) K := MvPolynomial.map (Int.castRingHom K) pT
      have hpTK : pTK ≠ 0 := by
        intro h0
        apply hpT
        exact MvPolynomial.map_injective (Int.castRingHom K) Int.cast_injective
          (by simpa [pTK] using h0)
      obtain ⟨φ, hφ⟩ := exists_eval_ne_zero_of_ne_zero_of_infinite hpTK
      let T : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) K :=
        (gramT K d).map (fun p ↦ MvPolynomial.eval φ p)
      have hT_ne : gramMidCoeffLin K e α T ≠ 0 := by
        have hmap : MvPolynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom K) φ)
            (gradLossGramDegMid (gramT ℤ d) e) = gradLossGramDegMid T e := by
          rw [map_gradLossGramDegMid]
          congr 1
          ext a b
          simp [T, gramT]
        have hcoeff : (gradLossGramDegMid T e).coeff α = MvPolynomial.eval φ pTK := by
          rw [← hmap, MvPolynomial.coeff_map, MvPolynomial.eval_map]
          rfl
        change (gradLossGramDegMid T e).coeff α ≠ 0
        rwa [hcoeff]
      have hex_yx : ∃ (y₀ : Fin (d (Fin.last (H + 1))) → K) (x₀ : Fin (d 0) → K),
          gramMidCoeffLin K e α (Matrix.vecMulVec y₀ x₀) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hT_ne (linearMap_eq_zero_of_vecMulVec_eq_zero
          (gramMidCoeffLin K e α) (fun y x ↦ hall y x) T)
      obtain ⟨y₀, x₀, hyx₀⟩ := hex_yx
      let k₀ : Fin m := ⟨0, by omega⟩
      let X₀ : Matrix (Fin (d 0)) (Fin m) K := Matrix.of fun a k ↦ if k = k₀ then x₀ a else 0
      let Y₀ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) K :=
        Matrix.of fun a k ↦ if k = k₀ then y₀ a else 0
      let Λ₀ : WeightTuple K H d := 0
      have hev := eval_gradLossCoeffPoly X₀ Y₀ Λ₀ e α
      have hreg0 : MvPolynomial.C (Λ₀ e.1 e.2.1 e.2.2) * MvPolynomial.X e = 0 := by
        simp [Λ₀]
      rw [gradLossPoly_def, hreg0, add_zero, ← gradLossGramPoly_mul_transpose_eq_basePoly,
        single_col_mul_transpose_eq_vecMulVec hm x₀ x₀,
        single_col_mul_transpose_eq_vecMulVec hm y₀ x₀,
        coeff_gradLossGramPoly_of_degree_eq_mid _ _ e hdeg] at hev
      intro h0
      rw [h0, map_zero] at hev
      exact hyx₀ (neg_eq_zero.mp hev.symm)

/-- Product of all generic monomial coefficient polynomials for sample size `m`: whenever this
polynomial does not vanish at `(X, Y, Λ)`, every gradient polynomial attains the full generic
monomial support `genericGradLossSupport H d e`. -/
noncomputable def genericGradLossSupportPoly (R : Type*) [CommRing R] {H : ℕ} (m : ℕ)
    (d : Fin (H + 2) → ℕ) : MvPolynomial (DataParamIdx m d) R :=
  ∏ e : WeightIdx d, ∏ α ∈ genericGradLossSupport H d e, gradLossCoeffPoly R m e α

theorem genericGradLossSupportPoly_ne_zero {K : Type*} [Field K] [CharZero K] {H m : ℕ}
    (hH : 1 ≤ H) (hm : 1 ≤ m) (d : Fin (H + 2) → ℕ) :
    genericGradLossSupportPoly K m d ≠ 0 := by
  rw [genericGradLossSupportPoly, Finset.prod_ne_zero_iff]
  intro e _
  rw [Finset.prod_ne_zero_iff]
  intro α hα
  exact gradLossCoeffPoly_ne_zero hH hm e hα

/-- Outside the zero locus of `genericGradLossSupportPoly K m d`, every gradient polynomial has
monomial support equal to `genericGradLossSupport H d e`. -/
theorem support_gradLossPoly_eq_generic_of_eval_ne_zero {K : Type*} [Field K] {H m : ℕ}
    {d : Fin (H + 2) → ℕ}
    {X : Matrix (Fin (d 0)) (Fin m) K}
    {Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) K}
    {Λ : WeightTuple K H d}
    (hne : MvPolynomial.eval (packDataParam X Y Λ) (genericGradLossSupportPoly K m d) ≠ 0)
    (e : WeightIdx d) :
    (gradLossPoly X Y Λ e).support = genericGradLossSupport H d e := by
  refine Finset.Subset.antisymm (support_gradLossPoly_subset_generic X Y Λ e) fun α hα ↦ ?_
  rw [genericGradLossSupportPoly, map_prod, Finset.prod_ne_zero_iff] at hne
  have he := hne e (Finset.mem_univ e)
  rw [map_prod, Finset.prod_ne_zero_iff] at he
  have hα_ne := he α hα
  rw [eval_gradLossCoeffPoly] at hα_ne
  exact MvPolynomial.mem_support_iff.mpr hα_ne

end LinearityAndRankOneSpanning

section NewtonPolytopeAndMixedVolumeInvariance

/-- Canonical coordinate equivalence transporting functions `WeightIdx d → ℝ` into
`EuclideanSpace ℝ (Fin (Fintype.card (WeightIdx d)))`. -/
noncomputable def weightFunToEuclidean {H : ℕ} {d : Fin (H + 2) → ℕ}
    (f : WeightIdx d → ℝ) :
    EuclideanSpace ℝ (Fin (Fintype.card (WeightIdx d))) :=
  (WithLp.equiv 2 (Fin (Fintype.card (WeightIdx d)) → ℝ)).symm
    (fun i ↦ f ((Fintype.equivFin (WeightIdx d)).symm i))

/-- Newton polytope of `gradLossPoly X Y Λ e` embedded in
`EuclideanSpace ℝ (Fin (Fintype.card (WeightIdx d)))`. -/
noncomputable def gradLossNewtonPolytopeInEuclidean {R : Type*} [CommRing R] {H m : ℕ}
    {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ : WeightTuple R H d) (e : WeightIdx d) :
    Set (EuclideanSpace ℝ (Fin (Fintype.card (WeightIdx d)))) :=
  weightFunToEuclidean '' (gradLossPoly X Y Λ e).newtonPolytope

/-- Normalized mixed volume BKK bound `N! * Convex.mixedVolume (...)` of the gradient polynomial
system for `(X, Y, Λ)`, where `N = Fintype.card (WeightIdx d)`. -/
noncomputable def gradLossBKKBound {R : Type*} [CommRing R] {H m : ℕ}
    {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ : WeightTuple R H d) : ℝ :=
  (Nat.factorial (Fintype.card (WeightIdx d)) : ℝ) *
    Convex.mixedVolume (fun k : Fin (Fintype.card (WeightIdx d)) ↦
      gradLossNewtonPolytopeInEuclidean X Y Λ ((Fintype.equivFin (WeightIdx d)).symm k))

/-- Equal monomial supports imply equal Newton polytopes in `EuclideanSpace`. -/
theorem gradLossNewtonPolytopeInEuclidean_eq_of_support_eq {R₁ R₂ : Type*} [CommRing R₁]
    [CommRing R₂] {H m₁ m₂ : ℕ} {d : Fin (H + 2) → ℕ}
    {X₁ : Matrix (Fin (d 0)) (Fin m₁) R₁}
    {Y₁ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m₁) R₁}
    {Λ₁ : WeightTuple R₁ H d}
    {X₂ : Matrix (Fin (d 0)) (Fin m₂) R₂}
    {Y₂ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m₂) R₂}
    {Λ₂ : WeightTuple R₂ H d} {e : WeightIdx d}
    (hsupp : (gradLossPoly X₁ Y₁ Λ₁ e).support = (gradLossPoly X₂ Y₂ Λ₂ e).support) :
    gradLossNewtonPolytopeInEuclidean X₁ Y₁ Λ₁ e =
      gradLossNewtonPolytopeInEuclidean X₂ Y₂ Λ₂ e := by
  rw [gradLossNewtonPolytopeInEuclidean, gradLossNewtonPolytopeInEuclidean,
    MvPolynomial.newtonPolytope_eq_of_support_eq hsupp]

/-- Equal monomial supports across all coordinates imply identical normalized mixed volume BKK
bounds `gradLossBKKBound` (`N! * Convex.mixedVolume (...)`). -/
theorem gradLossBKKBound_eq_of_support_eq {R₁ R₂ : Type*} [CommRing R₁]
    [CommRing R₂] {H m₁ m₂ : ℕ} {d : Fin (H + 2) → ℕ}
    {X₁ : Matrix (Fin (d 0)) (Fin m₁) R₁}
    {Y₁ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m₁) R₁}
    {Λ₁ : WeightTuple R₁ H d}
    {X₂ : Matrix (Fin (d 0)) (Fin m₂) R₂}
    {Y₂ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m₂) R₂}
    {Λ₂ : WeightTuple R₂ H d}
    (hsupp : ∀ e, (gradLossPoly X₁ Y₁ Λ₁ e).support = (gradLossPoly X₂ Y₂ Λ₂ e).support) :
    gradLossBKKBound X₁ Y₁ Λ₁ = gradLossBKKBound X₂ Y₂ Λ₂ := by
  rw [gradLossBKKBound, gradLossBKKBound]
  congr 2
  funext k
  exact gradLossNewtonPolytopeInEuclidean_eq_of_support_eq
    (hsupp ((Fintype.equivFin (WeightIdx d)).symm k))

/-- Pointed Newton polytope `conv({0} ∪ Newt(gradLossPoly X Y Λ e))` embedded in
`EuclideanSpace ℝ (Fin (Fintype.card (WeightIdx d)))`, whose normalized mixed volume gives the
affine (`ℂ^N`) modified BKK bound. -/
noncomputable def gradLossPointedNewtonPolytopeInEuclidean {R : Type*} [CommRing R] {H m : ℕ}
    {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ : WeightTuple R H d) (e : WeightIdx d) :
    Set (EuclideanSpace ℝ (Fin (Fintype.card (WeightIdx d)))) :=
  convexHull ℝ
    (insert (0 : EuclideanSpace ℝ (Fin (Fintype.card (WeightIdx d))))
      (gradLossNewtonPolytopeInEuclidean X Y Λ e))

/-- Affine (`ℂ^N`) modified BKK bound, given by the normalized mixed volume
`N! * Convex.mixedVolume (...)` of the pointed Newton polytopes
`conv({0} ∪ Newt(gradLossPoly X Y Λ e))` for `(X, Y, Λ)` (`N = Fintype.card (WeightIdx d)`). -/
noncomputable def gradLossAffineBKKBound {R : Type*} [CommRing R] {H m : ℕ}
    {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ : WeightTuple R H d) : ℝ :=
  (Nat.factorial (Fintype.card (WeightIdx d)) : ℝ) *
    Convex.mixedVolume (fun k : Fin (Fintype.card (WeightIdx d)) ↦
      gradLossPointedNewtonPolytopeInEuclidean X Y Λ ((Fintype.equivFin (WeightIdx d)).symm k))

/-- Equal monomial supports imply equal pointed Newton polytopes in `EuclideanSpace`. -/
theorem gradLossPointedNewtonPolytopeInEuclidean_eq_of_support_eq {R₁ R₂ : Type*} [CommRing R₁]
    [CommRing R₂] {H m₁ m₂ : ℕ} {d : Fin (H + 2) → ℕ}
    {X₁ : Matrix (Fin (d 0)) (Fin m₁) R₁}
    {Y₁ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m₁) R₁}
    {Λ₁ : WeightTuple R₁ H d}
    {X₂ : Matrix (Fin (d 0)) (Fin m₂) R₂}
    {Y₂ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m₂) R₂}
    {Λ₂ : WeightTuple R₂ H d} {e : WeightIdx d}
    (hsupp : (gradLossPoly X₁ Y₁ Λ₁ e).support = (gradLossPoly X₂ Y₂ Λ₂ e).support) :
    gradLossPointedNewtonPolytopeInEuclidean X₁ Y₁ Λ₁ e =
      gradLossPointedNewtonPolytopeInEuclidean X₂ Y₂ Λ₂ e := by
  rw [gradLossPointedNewtonPolytopeInEuclidean, gradLossPointedNewtonPolytopeInEuclidean,
    gradLossNewtonPolytopeInEuclidean_eq_of_support_eq hsupp]

/-- Equal monomial supports across all coordinates imply identical affine normalized mixed volume
BKK bounds `gradLossAffineBKKBound` (`N! * Convex.mixedVolume (...)`). -/
theorem gradLossAffineBKKBound_eq_of_support_eq {R₁ R₂ : Type*} [CommRing R₁]
    [CommRing R₂] {H m₁ m₂ : ℕ} {d : Fin (H + 2) → ℕ}
    {X₁ : Matrix (Fin (d 0)) (Fin m₁) R₁}
    {Y₁ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m₁) R₁}
    {Λ₁ : WeightTuple R₁ H d}
    {X₂ : Matrix (Fin (d 0)) (Fin m₂) R₂}
    {Y₂ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m₂) R₂}
    {Λ₂ : WeightTuple R₂ H d}
    (hsupp : ∀ e, (gradLossPoly X₁ Y₁ Λ₁ e).support = (gradLossPoly X₂ Y₂ Λ₂ e).support) :
    gradLossAffineBKKBound X₁ Y₁ Λ₁ = gradLossAffineBKKBound X₂ Y₂ Λ₂ := by
  rw [gradLossAffineBKKBound, gradLossAffineBKKBound]
  congr 2
  funext k
  exact gradLossPointedNewtonPolytopeInEuclidean_eq_of_support_eq
    (hsupp ((Fintype.equivFin (WeightIdx d)).symm k))

private lemma exists_field_poly_ne_zero_support_newtonPolytope_affineBKK_eq
    {K : Type*} [Field K] [CharZero K]
    {H m₁ m₂ : ℕ} (hH : 1 ≤ H) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (d : Fin (H + 2) → ℕ) :
    ∃ (Q₁ : MvPolynomial (DataParamIdx m₁ d) K) (Q₂ : MvPolynomial (DataParamIdx m₂ d) K),
      Q₁ ≠ 0 ∧ Q₂ ≠ 0 ∧
      ∀ (X₁ : Matrix (Fin (d 0)) (Fin m₁) K)
        (Y₁ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m₁) K)
        (Λ₁ : WeightTuple K H d)
        (X₂ : Matrix (Fin (d 0)) (Fin m₂) K)
        (Y₂ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m₂) K)
        (Λ₂ : WeightTuple K H d),
        MvPolynomial.eval (packDataParam X₁ Y₁ Λ₁) Q₁ ≠ 0 →
        MvPolynomial.eval (packDataParam X₂ Y₂ Λ₂) Q₂ ≠ 0 →
        (∀ e, (gradLossPoly X₁ Y₁ Λ₁ e).support = (gradLossPoly X₂ Y₂ Λ₂ e).support) ∧
        (∀ e, (gradLossPoly X₁ Y₁ Λ₁ e).newtonPolytope =
          (gradLossPoly X₂ Y₂ Λ₂ e).newtonPolytope) ∧
        gradLossBKKBound X₁ Y₁ Λ₁ = gradLossBKKBound X₂ Y₂ Λ₂ ∧
        gradLossAffineBKKBound X₁ Y₁ Λ₁ = gradLossAffineBKKBound X₂ Y₂ Λ₂ := by
  refine ⟨genericGradLossSupportPoly K m₁ d, genericGradLossSupportPoly K m₂ d,
    genericGradLossSupportPoly_ne_zero hH hm₁ d, genericGradLossSupportPoly_ne_zero hH hm₂ d,
    fun X₁ Y₁ Λ₁ X₂ Y₂ Λ₂ hQ₁ hQ₂ ↦ ?_⟩
  have hsupp : ∀ e, (gradLossPoly X₁ Y₁ Λ₁ e).support = (gradLossPoly X₂ Y₂ Λ₂ e).support :=
    fun e ↦ (support_gradLossPoly_eq_generic_of_eval_ne_zero hQ₁ e).trans
      (support_gradLossPoly_eq_generic_of_eval_ne_zero hQ₂ e).symm
  exact ⟨hsupp, fun e ↦ MvPolynomial.newtonPolytope_eq_of_support_eq (hsupp e),
    gradLossBKKBound_eq_of_support_eq hsupp, gradLossAffineBKKBound_eq_of_support_eq hsupp⟩

/-- **Invariance of monomial supports, Newton polytopes, and normalized BKK bounds across
sample sizes (`prop:sameBKK`)**: for any `1 ≤ H`, `1 ≤ m₁`, `1 ≤ m₂`, and layer widths
`d : Fin (H + 2) → ℕ`, there exist nonzero polynomials `Q₁` and `Q₂` over `ℂ` such that for all
parameters `(X₁, Y₁, Λ₁)` and `(X₂, Y₂, Λ₂)` outside their zero loci, the gradient systems have
identical monomial supports, identical Newton polytopes, and identical normalized mixed volume
BKK bounds `gradLossBKKBound` (`N! * Convex.mixedVolume (...)`). -/
theorem exists_poly_ne_zero_support_newtonPolytope_mixedVolume_eq
    {H m₁ m₂ : ℕ} (hH : 1 ≤ H) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (d : Fin (H + 2) → ℕ) :
    ∃ (Q₁ : MvPolynomial (DataParamIdx m₁ d) ℂ) (Q₂ : MvPolynomial (DataParamIdx m₂ d) ℂ),
      Q₁ ≠ 0 ∧ Q₂ ≠ 0 ∧
      ∀ (X₁ : Matrix (Fin (d 0)) (Fin m₁) ℂ)
        (Y₁ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m₁) ℂ)
        (Λ₁ : WeightTuple ℂ H d)
        (X₂ : Matrix (Fin (d 0)) (Fin m₂) ℂ)
        (Y₂ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m₂) ℂ)
        (Λ₂ : WeightTuple ℂ H d),
        MvPolynomial.eval (packDataParam X₁ Y₁ Λ₁) Q₁ ≠ 0 →
        MvPolynomial.eval (packDataParam X₂ Y₂ Λ₂) Q₂ ≠ 0 →
        (∀ e, (gradLossPoly X₁ Y₁ Λ₁ e).support = (gradLossPoly X₂ Y₂ Λ₂ e).support) ∧
        (∀ e, (gradLossPoly X₁ Y₁ Λ₁ e).newtonPolytope =
          (gradLossPoly X₂ Y₂ Λ₂ e).newtonPolytope) ∧
        gradLossBKKBound X₁ Y₁ Λ₁ = gradLossBKKBound X₂ Y₂ Λ₂ := by
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, h⟩ :=
    exists_field_poly_ne_zero_support_newtonPolytope_affineBKK_eq (K := ℂ) hH hm₁ hm₂ d
  exact ⟨Q₁, Q₂, hQ₁, hQ₂, fun X₁ Y₁ Λ₁ X₂ Y₂ Λ₂ hp₁ hp₂ ↦
    let ⟨hs, hn, hb, _⟩ := h X₁ Y₁ Λ₁ X₂ Y₂ Λ₂ hp₁ hp₂
    ⟨hs, hn, hb⟩⟩

/-- Real-parameter version of `exists_poly_ne_zero_support_newtonPolytope_mixedVolume_eq`:
there exist nonzero real polynomials `QR₁` and `QR₂` outside whose zero loci the real gradient
systems for `m₁` and `m₂` share identical monomial supports, Newton polytopes, and normalized
mixed volume BKK bounds `gradLossBKKBound` (`N! * Convex.mixedVolume (...)`). -/
theorem exists_real_poly_ne_zero_support_newtonPolytope_mixedVolume_eq
    {H m₁ m₂ : ℕ} (hH : 1 ≤ H) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (d : Fin (H + 2) → ℕ) :
    ∃ (QR₁ : MvPolynomial (DataParamIdx m₁ d) ℝ) (QR₂ : MvPolynomial (DataParamIdx m₂ d) ℝ),
      QR₁ ≠ 0 ∧ QR₂ ≠ 0 ∧
      ∀ (X₁ : Matrix (Fin (d 0)) (Fin m₁) ℝ)
        (Y₁ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m₁) ℝ)
        (Λ₁ : WeightTuple ℝ H d)
        (X₂ : Matrix (Fin (d 0)) (Fin m₂) ℝ)
        (Y₂ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m₂) ℝ)
        (Λ₂ : WeightTuple ℝ H d),
        MvPolynomial.eval (packDataParam X₁ Y₁ Λ₁) QR₁ ≠ 0 →
        MvPolynomial.eval (packDataParam X₂ Y₂ Λ₂) QR₂ ≠ 0 →
        (∀ e, (gradLossPoly X₁ Y₁ Λ₁ e).support = (gradLossPoly X₂ Y₂ Λ₂ e).support) ∧
        (∀ e, (gradLossPoly X₁ Y₁ Λ₁ e).newtonPolytope =
          (gradLossPoly X₂ Y₂ Λ₂ e).newtonPolytope) ∧
        gradLossBKKBound X₁ Y₁ Λ₁ = gradLossBKKBound X₂ Y₂ Λ₂ := by
  obtain ⟨QR₁, QR₂, hQ₁, hQ₂, h⟩ :=
    exists_field_poly_ne_zero_support_newtonPolytope_affineBKK_eq (K := ℝ) hH hm₁ hm₂ d
  exact ⟨QR₁, QR₂, hQ₁, hQ₂, fun X₁ Y₁ Λ₁ X₂ Y₂ Λ₂ hp₁ hp₂ ↦
    let ⟨hs, hn, hb, _⟩ := h X₁ Y₁ Λ₁ X₂ Y₂ Λ₂ hp₁ hp₂
    ⟨hs, hn, hb⟩⟩

/-- **Simultaneous sample-size invariance of monomial supports, Newton polytopes, torus BKK
bounds, and affine BKK bounds (`prop:sameBKK`)**: for any `1 ≤ H`, `1 ≤ m₁`, `1 ≤ m₂`, and layer
widths `d : Fin (H + 2) → ℕ`, there exist nonzero polynomials `Q₁` and `Q₂` over `ℂ` outside
whose zero loci the gradient systems for `m₁` and `m₂` share identical monomial supports, Newton
polytopes, `(ℂ^*)^N` normalized mixed volume BKK bounds `gradLossBKKBound`
(`N! * Convex.mixedVolume (...)`), and `ℂ^N` modified normalized mixed volume BKK bounds
`gradLossAffineBKKBound`. -/
theorem exists_poly_ne_zero_support_newtonPolytope_affineBKK_eq
    {H m₁ m₂ : ℕ} (hH : 1 ≤ H) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (d : Fin (H + 2) → ℕ) :
    ∃ (Q₁ : MvPolynomial (DataParamIdx m₁ d) ℂ) (Q₂ : MvPolynomial (DataParamIdx m₂ d) ℂ),
      Q₁ ≠ 0 ∧ Q₂ ≠ 0 ∧
      ∀ (X₁ : Matrix (Fin (d 0)) (Fin m₁) ℂ)
        (Y₁ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m₁) ℂ)
        (Λ₁ : WeightTuple ℂ H d)
        (X₂ : Matrix (Fin (d 0)) (Fin m₂) ℂ)
        (Y₂ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m₂) ℂ)
        (Λ₂ : WeightTuple ℂ H d),
        MvPolynomial.eval (packDataParam X₁ Y₁ Λ₁) Q₁ ≠ 0 →
        MvPolynomial.eval (packDataParam X₂ Y₂ Λ₂) Q₂ ≠ 0 →
        (∀ e, (gradLossPoly X₁ Y₁ Λ₁ e).support = (gradLossPoly X₂ Y₂ Λ₂ e).support) ∧
        (∀ e, (gradLossPoly X₁ Y₁ Λ₁ e).newtonPolytope =
          (gradLossPoly X₂ Y₂ Λ₂ e).newtonPolytope) ∧
        gradLossBKKBound X₁ Y₁ Λ₁ = gradLossBKKBound X₂ Y₂ Λ₂ ∧
        gradLossAffineBKKBound X₁ Y₁ Λ₁ = gradLossAffineBKKBound X₂ Y₂ Λ₂ :=
  exists_field_poly_ne_zero_support_newtonPolytope_affineBKK_eq hH hm₁ hm₂ d

/-- Real-parameter version of `exists_poly_ne_zero_support_newtonPolytope_affineBKK_eq`:
there exist nonzero real polynomials `QR₁` and `QR₂` outside whose zero loci the real gradient
systems for `m₁` and `m₂` share identical monomial supports, Newton polytopes, normalized mixed
volume torus BKK bounds `gradLossBKKBound` (`N! * Convex.mixedVolume (...)`), and affine
normalized mixed volume BKK bounds `gradLossAffineBKKBound`. -/
theorem exists_real_poly_ne_zero_support_newtonPolytope_affineBKK_eq
    {H m₁ m₂ : ℕ} (hH : 1 ≤ H) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (d : Fin (H + 2) → ℕ) :
    ∃ (QR₁ : MvPolynomial (DataParamIdx m₁ d) ℝ) (QR₂ : MvPolynomial (DataParamIdx m₂ d) ℝ),
      QR₁ ≠ 0 ∧ QR₂ ≠ 0 ∧
      ∀ (X₁ : Matrix (Fin (d 0)) (Fin m₁) ℝ)
        (Y₁ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m₁) ℝ)
        (Λ₁ : WeightTuple ℝ H d)
        (X₂ : Matrix (Fin (d 0)) (Fin m₂) ℝ)
        (Y₂ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m₂) ℝ)
        (Λ₂ : WeightTuple ℝ H d),
        MvPolynomial.eval (packDataParam X₁ Y₁ Λ₁) QR₁ ≠ 0 →
        MvPolynomial.eval (packDataParam X₂ Y₂ Λ₂) QR₂ ≠ 0 →
        (∀ e, (gradLossPoly X₁ Y₁ Λ₁ e).support = (gradLossPoly X₂ Y₂ Λ₂ e).support) ∧
        (∀ e, (gradLossPoly X₁ Y₁ Λ₁ e).newtonPolytope =
          (gradLossPoly X₂ Y₂ Λ₂ e).newtonPolytope) ∧
        gradLossBKKBound X₁ Y₁ Λ₁ = gradLossBKKBound X₂ Y₂ Λ₂ ∧
        gradLossAffineBKKBound X₁ Y₁ Λ₁ = gradLossAffineBKKBound X₂ Y₂ Λ₂ :=
  exists_field_poly_ne_zero_support_newtonPolytope_affineBKK_eq hH hm₁ hm₂ d

end NewtonPolytopeAndMixedVolumeInvariance

end Papers.arxiv_2301_12651
