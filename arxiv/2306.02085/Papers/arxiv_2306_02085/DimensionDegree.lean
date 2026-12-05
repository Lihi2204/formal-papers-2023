module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Conner, Mateusz Michalek, Michael
   Schindler, Balazs Szendroi, "Polynomial systems admitting a simultaneous solution",
   arXiv:2306.02085, https://arxiv.org/abs/2306.02085, DOI:
   https://doi.org/10.1016/j.jalgebra.2024.12.015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2306_02085.MultiDegResultant

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-!
# Incidence Correspondence, Chow Ring, and General-Degree Dimension and Degree (`Proposition 1`)

This module formalizes Section 2 (`Proposition 1` and `Corollary 2`, `\label{cor:degdimdn}`) of
Conner, Michałek, Schindler, and Szendrői (`arXiv:2306.02085`), establishing that the projective
locus $X_{d_1,\dots,d_n} \subset \mathbb{P}^{n-1+D}$ (with $D = \sum_{i=1}^n d_i$) is an
irreducible projective variety of projective Hilbert dimension $D$ and degree $D$.

## Main declarations

- Projective bundle fibers and incidence variety $Y_{d_1,\dots,d_n} \subset \mathbb{P}^1 \times
  \mathbb{P}^{n-1+D}$: `evalAtPointLinearMap`, `surjective_evalAtPointLinearMap`,
  `finrank_ker_evalAtPointLinearMap`, `incidenceLocus`, `mem_incidenceLocus_iff`,
  `commonRootLocus`, `snd_image_incidenceLocus_eq_commonRootLocus`,
  `exists_unique_fiber_incidenceLocus`, `exists_two_points_in_fiber_incidenceLocus`.
- Chow ring $R = \mathbb{Z}[H_1, H_2] / \langle H_1^2, H_2^{n+D} \rangle$ and degree formula:
  `chowRingProdProj`, `chowClassH1`, `chowClassH2`, `chowClassH1_sq`, `chowClassH2_pow_add`,
  `chowRing_hyperplane_pow_mul_prod_eq`, `chowClassH1_mul_chowClassH2_pow_ne_zero`,
  `chowRing_equal_deg_corollary`.
- Amplified monomial-order lower bound and asymptotic Hilbert dimension/degree:
  `hilbertFunction_multiDegResultantIdeal_ge`, `hasHilbertDimDeg_multiDegResultantIdeal`.
- Headline `Proposition 1` and `Corollary 2` theorems:
  `mem_commonRootLocus_iff_mem_zeroLocus_multiDegResultantIdeal`, `proposition1_multiDeg_variety`,
  `hasHilbertDimDeg_multiDegResultantIdeal_two_three_witness`, `corollary2_of_proposition1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.02085`, Section 2,
lines 98–136):
- Projective bundle fiber dimension $D - 1$ over $\mathbb{P}^1$ (lines 111–113):
  `evalAtPointLinearMap`, `surjective_evalAtPointLinearMap`, `finrank_ker_evalAtPointLinearMap`.
- Surjectivity, generic singleton fiber (birationality), and non-injectivity of
  $\pi : Y_{d_1,\dots,d_n} \to X_{d_1,\dots,d_n}$ (lines 115–118):
  `incidenceLocus`, `commonRootLocus`, `snd_image_incidenceLocus_eq_commonRootLocus`,
  `exists_unique_fiber_incidenceLocus`, `exists_two_points_in_fiber_incidenceLocus`.
- Chow ring identity $H_2^D \prod_{i=1}^n (d_i H_1 + H_2) = D \cdot H_1 H_2^{n-1+D}$
  (lines 124–133): `chowRingProdProj`, `chowRing_hyperplane_pow_mul_prod_eq`,
  `chowClassH1_mul_chowClassH2_pow_ne_zero`, `chowRing_equal_deg_corollary`.
- Full statement of `Proposition 1` (lines 107–130) and `Corollary 2` (`\label{cor:degdimdn}`,
  lines 132–133): `hasHilbertDimDeg_multiDegResultantIdeal`,
  `mem_commonRootLocus_iff_mem_zeroLocus_multiDegResultantIdeal`, `proposition1_multiDeg_variety`,
  `hasHilbertDimDeg_multiDegResultantIdeal_two_three_witness`, `corollary2_of_proposition1`.
-/

@[expose] public section

namespace Papers.arxiv_2306_02085

open MvPolynomial Projectivization Filter Topology
open scoped Matrix MonomialOrder

/-! ### 1. General-degree bivariate systems and projective bundle fibers -/

section IncidenceBundle

/-- Evaluation of the `n` binary forms `(g_1(x, y), ..., g_n(x, y))` at a fixed `(x, y)` as a
`K`-linear map on the `(n + D)`-dimensional coefficient space. -/
def evalAtPointLinearMap (K : Type*) [CommRing K] {n : ℕ} (d : Fin n → ℕ) (xy : Fin 2 → K) :
    (MultiDegCoeffVar d → K) →ₗ[K] (Fin n → K) where
  toFun a i := multiDegBinaryForm K d i xy a
  map_add' a b := by
    ext i
    simp only [Pi.add_apply, multiDegBinaryForm_def, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    ext i
    exact multiDegBinaryForm_smul_right K d i xy c a

/-- For every nonzero `(x, y) ∈ K^2 \ {0}`, the linear map `a ↦ (g_i(x, y))_{i=1}^n` is
surjective because the `g_i` involve disjoint blocks of variables (`Section 2`). -/
theorem surjective_evalAtPointLinearMap (K : Type*) [Field K] {n : ℕ} (d : Fin n → ℕ)
    {xy : Fin 2 → K} (hxy : xy ≠ 0) :
    Function.Surjective (evalAtPointLinearMap K d xy) := by
  intro b
  have hcoord : xy 0 ≠ 0 ∨ xy 1 ≠ 0 := by
    by_contra! h0
    apply hxy
    ext k
    fin_cases k <;> simp [h0.1, h0.2]
  rcases hcoord with hx0 | hy0
  · refine ⟨fun v ↦ if v.2.1 = 0 then b v.1 * (xy 0 ^ d v.1)⁻¹ else 0, ?_⟩
    ext i
    simp only [evalAtPointLinearMap, LinearMap.coe_mk, AddHom.coe_mk, multiDegBinaryForm_def]
    rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ _⟩ : Fin (d i + 1))]
    · simp only [↓reduceIte, Nat.sub_zero, pow_zero, mul_one]
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx0), mul_one]
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [hj0]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine ⟨fun v ↦ if v.2.1 = d v.1 then b v.1 * (xy 1 ^ d v.1)⁻¹ else 0, ?_⟩
    ext i
    simp only [evalAtPointLinearMap, LinearMap.coe_mk, AddHom.coe_mk, multiDegBinaryForm_def]
    rw [Finset.sum_eq_single (Fin.last (d i))]
    · simp only [Fin.val_last, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hy0), mul_one]
    · intro j _ hj
      have hjd : j.1 ≠ d i := fun h ↦ hj (Fin.ext h)
      simp [hjd]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- The fiber of `Y_{d_1,...,d_n}` over `[x : y] ∈ ℙ^1` is the projectivization of a vector
subspace of dimension `D = ∑_{i=1}^n d_i` (projective bundle rank `D - 1`). -/
theorem finrank_ker_evalAtPointLinearMap (K : Type*) [Field K] {n : ℕ} (d : Fin n → ℕ)
    {xy : Fin 2 → K} (hxy : xy ≠ 0) :
    Module.finrank K (LinearMap.ker (evalAtPointLinearMap K d xy)) = degSum d := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (evalAtPointLinearMap K d xy)
  rw [LinearMap.range_eq_top.2 (surjective_evalAtPointLinearMap K d hxy), finrank_top,
    Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, card_multiDegCoeffVar] at hrk
  omega

/-- The incidence correspondence `Y_{d_1,...,d_n} ⊂ ℙ^1 × ℙ^{n-1+D}` of pairs `([x : y], [a_{i,j}])`
such that `g_i(x, y) = 0` for all `i = 1, ..., n`. -/
def incidenceLocus (K : Type*) [Field K] {n : ℕ} (d : Fin n → ℕ) :
    Set (Projectivization K (Fin 2 → K) × Projectivization K (MultiDegCoeffVar d → K)) :=
  { pq | ∀ i : Fin n, multiDegBinaryForm K d i pq.1.rep pq.2.rep = 0 }

/-- Characterization of `(mk K xy hxy, mk K a ha) ∈ incidenceLocus K d` in homogeneous
coordinates. -/
theorem mem_incidenceLocus_iff (K : Type*) [Field K] {n : ℕ} (d : Fin n → ℕ)
    {xy : Fin 2 → K} (hxy : xy ≠ 0) {a : MultiDegCoeffVar d → K} (ha : a ≠ 0) :
    (Projectivization.mk K xy hxy, Projectivization.mk K a ha) ∈ incidenceLocus K d ↔
      ∀ i : Fin n, multiDegBinaryForm K d i xy a = 0 := by
  have hrep₁ := Projectivization.mk_rep (Projectivization.mk K xy hxy)
  have hrep₂ := Projectivization.mk_rep (Projectivization.mk K a ha)
  rw [Projectivization.mk_eq_mk_iff] at hrep₁ hrep₂
  obtain ⟨c₁, hc₁⟩ := hrep₁
  obtain ⟨c₂, hc₂⟩ := hrep₂
  change (∀ i : Fin n, multiDegBinaryForm K d i
      (Projectivization.mk K xy hxy).rep (Projectivization.mk K a ha).rep = 0) ↔ _
  simp only [← hc₁, ← hc₂, Units.smul_def,
    multiDegBinaryForm_smul_left, multiDegBinaryForm_smul_right,
    mul_eq_zero, pow_eq_zero_iff', c₁.ne_zero, c₂.ne_zero, false_and, false_or]

/-- The projective locus `X_{d_1,...,d_n} ⊂ ℙ^{n-1+D}` of tuples of binary forms `(g_1, ..., g_n)`
admitting a common root in `ℙ^1`. -/
def commonRootLocus (K : Type*) [Field K] {n : ℕ} (d : Fin n → ℕ) :
    Set (Projectivization K (MultiDegCoeffVar d → K)) :=
  { q | ∃ p : Projectivization K (Fin 2 → K), (p, q) ∈ incidenceLocus K d }

/-- The second projection `π : Y_{d_1,...,d_n} → X_{d_1,...,d_n}` is surjective. -/
theorem snd_image_incidenceLocus_eq_commonRootLocus (K : Type*) [Field K] {n : ℕ} (d : Fin n → ℕ) :
    Prod.snd '' incidenceLocus K d = commonRootLocus K d := by
  ext q
  simp [commonRootLocus]

/-- **Generic singleton fiber (`Section 2`, line 115 & footnote 1)**: when `1 ≤ n` and `1 ≤ D`,
there exists a system `[a_{i,j}] ∈ X_{d_1,...,d_n}` whose fiber under
`π : Y_{d_1,...,d_n} → X_{d_1,...,d_n}` is a single point. -/
theorem exists_unique_fiber_incidenceLocus (K : Type*) [Field K] {n : ℕ} (d : Fin n → ℕ)
    (_hn : 1 ≤ n) (hD : 1 ≤ degSum d) :
    ∃ q ∈ commonRootLocus K d,
      ∃! p : Projectivization K (Fin 2 → K), (p, q) ∈ incidenceLocus K d := by
  have hex_i : ∃ i₀ ∈ (Finset.univ : Finset (Fin n)), d i₀ ≠ 0 := by
    by_contra! hall
    have h0 : degSum d = 0 := Finset.sum_eq_zero hall
    omega
  obtain ⟨i₀, _, hi₀⟩ := hex_i
  let a : MultiDegCoeffVar d → K := fun v ↦ if v.1 = i₀ ∧ v.2.1 = d i₀ then 1 else 0
  have ha : a ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨i₀, Fin.last (d i₀)⟩
    simp [a] at hval
  let xy₀ : Fin 2 → K := ![1, 0]
  have hxy₀ : xy₀ ≠ 0 := by
    intro h0
    have hval := congrFun h0 0
    simp [xy₀] at hval
  let p₀ := Projectivization.mk K xy₀ hxy₀
  let q := Projectivization.mk K a ha
  have hp₀_mem : (p₀, q) ∈ incidenceLocus K d := by
    rw [mem_incidenceLocus_iff]
    intro i
    simp only [multiDegBinaryForm_def, a, xy₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · rcases h with ⟨rfl, hjd⟩
      simp [hjd, zero_pow hi₀]
    · simp
  refine ⟨q, ⟨p₀, hp₀_mem⟩, p₀, hp₀_mem, fun p hp ↦ ?_⟩
  rw [← Projectivization.mk_rep p] at hp ⊢
  set xy := p.rep
  have hxy := p.rep_ne_zero
  rw [mem_incidenceLocus_iff] at hp
  have hgi₀ := hp i₀
  simp only [multiDegBinaryForm_def, a] at hgi₀
  rw [Finset.sum_eq_single (Fin.last (d i₀))] at hgi₀
  · simp only [Fin.val_last, true_and, ↓reduceIte, one_mul, Nat.sub_self, pow_zero, mul_one] at hgi₀
    have hy0 : xy 1 = 0 := eq_zero_of_pow_eq_zero hgi₀
    have hx0 : xy 0 ≠ 0 := by
      intro hx
      apply hxy
      ext k
      fin_cases k <;> simp [xy, hx, hy0]
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (xy 0) hx0, ?_⟩
    ext k
    fin_cases k <;> simp [xy, xy₀, hy0]
  · intro j _ hj
    have hjd : j.1 ≠ d i₀ := fun h ↦ hj (Fin.ext h)
    simp [hjd]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Non-injectivity of `π` (`Section 2`, line 117)**: whenever some degree `d_{i_0} ≥ 2` (in
particular, in the equal-degree setting `d ≥ 2`), there exists `[a_{i,j}] ∈ X_{d_1,...,d_n}`
admitting at least two distinct common roots in `ℙ^1`, so `π : Y_{d_1,...,d_n} → X_{d_1,...,d_n}`
is not an isomorphism. -/
theorem exists_two_points_in_fiber_incidenceLocus (K : Type*) [Field K] {n : ℕ} (d : Fin n → ℕ)
    {i₀ : Fin n} (hd₀ : 2 ≤ d i₀) :
    ∃ (q : Projectivization K (MultiDegCoeffVar d → K))
      (p₁ p₂ : Projectivization K (Fin 2 → K)),
      p₁ ≠ p₂ ∧ (p₁, q) ∈ incidenceLocus K d ∧ (p₂, q) ∈ incidenceLocus K d := by
  let a : MultiDegCoeffVar d → K := fun v ↦
    if v.1 = i₀ ∧ v.2.1 = 1 then 1 else 0
  have ha : a ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨i₀, ⟨1, by omega⟩⟩
    simp [a] at hval
  let xy₁ : Fin 2 → K := ![1, 0]
  let xy₂ : Fin 2 → K := ![0, 1]
  have hxy₁ : xy₁ ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [xy₁] at this
  have hxy₂ : xy₂ ≠ 0 := fun h0 ↦ by have := congrFun h0 1; simp [xy₂] at this
  let p₁ := Projectivization.mk K xy₁ hxy₁
  let p₂ := Projectivization.mk K xy₂ hxy₂
  let q := Projectivization.mk K a ha
  refine ⟨q, p₁, p₂, ?_, ?_, ?_⟩
  · intro heq
    rw [Projectivization.mk_eq_mk_iff] at heq
    obtain ⟨c, hc⟩ := heq
    have h0 := congrFun hc 0
    simp [xy₁, xy₂] at h0
  · rw [mem_incidenceLocus_iff]
    intro i
    simp only [multiDegBinaryForm_def, a, xy₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · rcases h with ⟨rfl, hj1⟩
      simp [hj1]
    · simp
  · rw [mem_incidenceLocus_iff]
    intro i
    simp only [multiDegBinaryForm_def, a, xy₂, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · rcases h with ⟨rfl, hj1⟩
      have hpos : d i - 1 ≠ 0 := by omega
      simp [hj1, zero_pow hpos]
    · simp

end IncidenceBundle

/-! ### 2. Chow ring calculation of degree (`Proposition 1` and `Corollary 2`) -/

section ChowRing

/-- The Chow ring `R = ℤ[H_1, H_2] / ⟨H_1^2, H_2^{n + D}⟩` of `ℙ^1 × ℙ^{n - 1 + D}`. -/
noncomputable abbrev chowRingProdProj (n D : ℕ) : Type :=
  MvPolynomial (Fin 2) ℤ ⧸
    Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ (n + D)} : Set (MvPolynomial (Fin 2) ℤ))

/-- The hyperplane class `H_1` pulled back from `ℙ^1`. -/
noncomputable def chowClassH1 (n D : ℕ) : chowRingProdProj n D :=
  Ideal.Quotient.mk _ (MvPolynomial.X 0)

/-- The hyperplane class `H_2` pulled back from `ℙ^{n - 1 + D}`. -/
noncomputable def chowClassH2 (n D : ℕ) : chowRingProdProj n D :=
  Ideal.Quotient.mk _ (MvPolynomial.X 1)

/-- In the Chow ring of `ℙ^1 × ℙ^{n - 1 + D}`, `H_1 ^ 2 = 0`. -/
@[simp]
theorem chowClassH1_sq (n D : ℕ) : chowClassH1 n D ^ 2 = 0 := by
  rw [chowClassH1, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

/-- In the Chow ring of `ℙ^1 × ℙ^{n - 1 + D}`, `H_2 ^ (n + D) = 0`. -/
@[simp]
theorem chowClassH2_pow_add (n D : ℕ) : chowClassH2 n D ^ (n + D) = 0 := by
  rw [chowClassH2, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

private lemma prod_linear_chow_eq {R : Type*} [CommRing R] {H₁ H₂ : R} (hH₁ : H₁ ^ 2 = 0)
    {n : ℕ} (d : Fin n → ℕ) :
    (∏ i : Fin n, ((d i : ℤ) • H₁ + H₂)) =
      H₂ ^ n + (degSum d : ℤ) • (H₁ * H₂ ^ (n - 1)) := by
  have hgen : ∀ (s : Finset (Fin n)),
      (∏ i ∈ s, ((d i : ℤ) • H₁ + H₂)) =
        H₂ ^ s.card + (∑ i ∈ s, (d i : ℤ)) • (H₁ * H₂ ^ (s.card - 1)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
      by_cases hs0 : s.card = 0
      · rw [Finset.card_eq_zero] at hs0
        subst hs0
        simp only [Finset.card_empty, pow_zero, Finset.sum_empty, zero_smul, add_zero,
          zero_tsub, mul_one, zsmul_eq_mul]
        ring
      · have hcard : s.card - 1 + 1 = s.card := Nat.sub_add_cancel (Nat.pos_of_ne_zero hs0)
        calc ((d a : ℤ) • H₁ + H₂) * (H₂ ^ s.card + (∑ i ∈ s, (d i : ℤ)) • (H₁ * H₂ ^ (s.card - 1)))
            = (d a : ℤ) • (H₁ * H₂ ^ s.card) +
                ((d a : ℤ) * ∑ i ∈ s, (d i : ℤ)) • (H₁ ^ 2 * H₂ ^ (s.card - 1)) +
                H₂ ^ (s.card + 1) +
                (∑ i ∈ s, (d i : ℤ)) • (H₁ * (H₂ ^ (s.card - 1) * H₂)) := by
                rw [pow_succ]
                simp only [zsmul_eq_mul]
                push_cast
                ring
          _ = H₂ ^ (s.card + 1) +
                ((d a : ℤ) + ∑ i ∈ s, (d i : ℤ)) • (H₁ * H₂ ^ s.card) := by
                rw [hH₁, zero_mul, smul_zero, add_zero, ← pow_succ, hcard, add_smul]
                ring
  simpa [degSum_def] using hgen Finset.univ

/-- **Chow ring intersection degree (`Proposition 1`, line 128)**: in
`R = ℤ[H_1, H_2] / ⟨H_1^2, H_2^{n+D}⟩`,
`H_2^D * ∏_{i=1}^n (d_i H_1 + H_2) = D • (H_1 * H_2^{n - 1 + D})`. -/
theorem chowRing_hyperplane_pow_mul_prod_eq {n : ℕ} (_hn : 1 ≤ n) (d : Fin n → ℕ) :
    let D := degSum d
    chowClassH2 n D ^ D *
      (∏ i : Fin n, ((d i : ℤ) • chowClassH1 n D + chowClassH2 n D)) =
      (D : ℤ) • (chowClassH1 n D * chowClassH2 n D ^ (n - 1 + D)) := by
  intro D
  rw [prod_linear_chow_eq (chowClassH1_sq n D) d, mul_add, ← pow_add,
    show D + n = n + D by omega, chowClassH2_pow_add, zero_add, mul_smul_comm]
  congr 1
  have hexp : D + (n - 1) = n - 1 + D := by omega
  calc chowClassH2 n D ^ D * (chowClassH1 n D * chowClassH2 n D ^ (n - 1))
      = chowClassH1 n D * (chowClassH2 n D ^ D * chowClassH2 n D ^ (n - 1)) := by ring
    _ = chowClassH1 n D * chowClassH2 n D ^ (n - 1 + D) := by rw [← pow_add, hexp]

/-- The top intersection class `H_1 * H_2^{n - 1 + D}` is nonzero in `chowRingProdProj n D`
whenever `1 ≤ n`. -/
theorem chowClassH1_mul_chowClassH2_pow_ne_zero {n D : ℕ} (_hn : 1 ≤ n) :
    chowClassH1 n D * chowClassH2 n D ^ (n - 1 + D) ≠ 0 := by
  intro h0
  rw [chowClassH1, chowClassH2, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_pair] at h0
  obtain ⟨p, q, hpq⟩ := h0
  let e : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 (n - 1 + D)
  have hcoeff_lhs : (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (n - 1 + D) :
      MvPolynomial (Fin 2) ℤ).coeff e = 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      one_mul, MvPolynomial.coeff_monomial, ite_eq_left rfl]
  have hcoeff_rhs : (p * MvPolynomial.X 0 ^ 2 + q * MvPolynomial.X 1 ^ (n + D)).coeff e = 0 := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_mul_monomial', MvPolynomial.coeff_mul_monomial']
    have hnot1 : ¬ Finsupp.single 0 2 ≤ e := by
      intro hle
      have h0le := hle 0
      simp [e] at h0le
    have hnot2 : ¬ Finsupp.single 1 (n + D) ≤ e := by
      intro hle
      have h1le := hle 1
      simp [e] at h1le
      omega
    rw [ite_eq_right (fun h ↦ absurd h hnot1), ite_eq_right (fun h ↦ absurd h hnot2), add_zero]
  have hcongr := congrArg (fun f : MvPolynomial (Fin 2) ℤ ↦ f.coeff e) hpq
  rw [hcoeff_rhs, hcoeff_lhs] at hcongr
  exact zero_ne_one hcongr

/-- **Equal-degree Chow ring specialization (`Corollary 2`, `\label{cor:degdimdn}`)**: when
`d_1 = ... = d_n = d` (`1 ≤ n`), `H_2^{nd} (d H_1 + H_2)^n = (nd) • (H_1 H_2^{n - 1 + nd})`. -/
theorem chowRing_equal_deg_corollary {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    chowClassH2 n (n * d) ^ (n * d) *
      ((d : ℤ) • chowClassH1 n (n * d) + chowClassH2 n (n * d)) ^ n =
      ((n * d : ℕ) : ℤ) • (chowClassH1 n (n * d) * chowClassH2 n (n * d) ^ (n - 1 + n * d)) := by
  have h := chowRing_hyperplane_pow_mul_prod_eq hn (fun _ : Fin n ↦ d)
  dsimp only at h
  rw [degSum_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

end ChowRing

/-! ### 3. Amplified monomial-order lower bound and Hilbert dimension and degree -/

section HilbertLowerBound

private lemma exists_homog_shift_pair (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) :
    ∃ (e₀ : ℕ) (P₀ P₁ : MultiDegCoeffRing K d),
      1 ≤ e₀ ∧ P₀.IsHomogeneous e₀ ∧ P₁.IsHomogeneous e₀ ∧
      multiDegElimCoeffAlgHom K d P₁ = MvPolynomial.X none * multiDegElimCoeffAlgHom K d P₀ ∧
      multiDegElimCoeffAlgHom K d P₀ ≠ 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h; have hv := congrArg Fin.val h; simp [i0, i1] at hv
  by_cases h0 : d i0 = 1
  · have hd0_pos : 0 < d i0 := hd i0
    refine ⟨1, MvPolynomial.X ⟨i0, ⟨0, Nat.zero_lt_succ _⟩⟩,
      -MvPolynomial.X ⟨i0, Fin.last (d i0)⟩,
      le_rfl, MvPolynomial.isHomogeneous_X K _, (MvPolynomial.isHomogeneous_X K _).neg, ?_, ?_⟩
    · rw [map_neg, multiDegElimCoeffAlgHom_X_last, neg_neg,
        multiDegElimCoeffAlgHom_X_of_lt K d i0 ⟨0, Nat.zero_lt_succ _⟩ hd0_pos]
      have hsum : ∑ r : Fin (d i0),
          (MvPolynomial.X (some ⟨i0, r⟩) :
            MvPolynomial (Option (Σ i : Fin n, Fin (d i))) K) *
            MvPolynomial.X none ^ (d i0 - r.1) =
          MvPolynomial.X (some ⟨i0, ⟨0, hd0_pos⟩⟩) * MvPolynomial.X none := by
        rw [Finset.sum_eq_single ⟨0, hd0_pos⟩]
        · simp [h0]
        · intro r _ hr
          exfalso; apply hr; ext; dsimp only; omega
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum, mul_comm]
    · rw [multiDegElimCoeffAlgHom_X_of_lt K d i0 ⟨0, Nat.zero_lt_succ _⟩ hd0_pos]
      exact MvPolynomial.X_ne_zero _
  · by_cases h1 : d i1 = 1
    · have hd1_pos : 0 < d i1 := hd i1
      refine ⟨1, MvPolynomial.X ⟨i1, ⟨0, Nat.zero_lt_succ _⟩⟩,
        -MvPolynomial.X ⟨i1, Fin.last (d i1)⟩,
        le_rfl, MvPolynomial.isHomogeneous_X K _, (MvPolynomial.isHomogeneous_X K _).neg, ?_, ?_⟩
      · rw [map_neg, multiDegElimCoeffAlgHom_X_last, neg_neg,
          multiDegElimCoeffAlgHom_X_of_lt K d i1 ⟨0, Nat.zero_lt_succ _⟩ hd1_pos]
        have hsum : ∑ r : Fin (d i1),
            (MvPolynomial.X (some ⟨i1, r⟩) :
              MvPolynomial (Option (Σ i : Fin n, Fin (d i))) K) *
              MvPolynomial.X none ^ (d i1 - r.1) =
            MvPolynomial.X (some ⟨i1, ⟨0, hd1_pos⟩⟩) * MvPolynomial.X none := by
          rw [Finset.sum_eq_single ⟨0, hd1_pos⟩]
          · simp [h1]
          · intro r _ hr
            exfalso; apply hr; ext; dsimp only; omega
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsum, mul_comm]
      · rw [multiDegElimCoeffAlgHom_X_of_lt K d i1 ⟨0, Nat.zero_lt_succ _⟩ hd1_pos]
        exact MvPolynomial.X_ne_zero _
    · have hd0 : 2 ≤ d i0 := by have := hd i0; omega
      have hd1 : 2 ≤ d i1 := by have := hd i1; omega
      let e₀ : ℕ := d i0 + d i1 - 2
      have he₀ : 2 ≤ e₀ := by omega
      let M_sub : Matrix (Fin e₀) (Fin (e₀ + 1)) (MultiDegCoeffRing K d) := fun r c ↦
        if hr : r.1 < d i1 - 1 then
          if hrc : r.1 ≤ c.1 ∧ c.1 - r.1 ≤ d i0 then
            MvPolynomial.X ⟨i0, ⟨c.1 - r.1, by omega⟩⟩
          else 0
        else
          let s := r.1 - (d i1 - 1)
          if hsc : s ≤ c.1 ∧ c.1 - s ≤ d i1 then
            MvPolynomial.X ⟨i1, ⟨c.1 - s, by omega⟩⟩
          else 0
      let M_sq : Matrix (Fin e₀) (Fin e₀) (MultiDegCoeffRing K d) := fun r c ↦ M_sub r c.castSucc
      let v_last : Fin e₀ → MultiDegCoeffRing K d := fun r ↦ M_sub r (Fin.last e₀)
      let r_last : Fin e₀ := ⟨e₀ - 1, by omega⟩
      let P₀ : MultiDegCoeffRing K d := M_sq.det
      let P₁ : MultiDegCoeffRing K d := -∑ r : Fin e₀, M_sq.adjugate r_last r * v_last r
      have hM_sub_hom : ∀ r c, (M_sub r c).IsHomogeneous 1 := by
        intro r c; dsimp only [M_sub]
        split_ifs <;> first | exact MvPolynomial.isHomogeneous_X K _ |
          exact MvPolynomial.isHomogeneous_zero _ _ _
      have hP₀_hom : P₀.IsHomogeneous e₀ := by
        rw [show P₀ = M_sq.det from rfl, Matrix.det_apply]
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
        have hprod : (∏ r : Fin e₀, M_sq (σ r) r).IsHomogeneous e₀ := by
          have h1 := MvPolynomial.IsHomogeneous.prod Finset.univ (fun r : Fin e₀ ↦ M_sq (σ r) r)
            (fun _ ↦ 1) (fun r _ ↦ hM_sub_hom (σ r) r.castSucc)
          simpa using h1
        simpa [Units.smul_def, zsmul_eq_mul] using
          (MvPolynomial.isHomogeneous_C _ ((Equiv.Perm.sign σ : ℤ) : K)).mul hprod
      have hP₁_hom : P₁.IsHomogeneous e₀ := by
        refine (MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ ↦ ?_).neg
        have hadj : (M_sq.adjugate r_last r).IsHomogeneous (e₀ - 1) := by
          rw [Matrix.adjugate_apply, Matrix.det_apply]
          refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
          by_cases hσ : σ r_last = r
          · have hprod :
                (∏ c : Fin e₀, (M_sq.updateRow r (Pi.single r_last 1)) (σ c) c).IsHomogeneous
                  (e₀ - 1) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r_last)]
              have hdiag : (M_sq.updateRow r (Pi.single r_last 1)) (σ r_last) r_last = 1 := by
                rw [hσ, Matrix.updateRow_self, Pi.single_eq_same]
              rw [hdiag, one_mul]
              have hrest :
                  (∏ c ∈ Finset.univ.erase r_last,
                    (M_sq.updateRow r (Pi.single r_last 1)) (σ c) c).IsHomogeneous
                    (∑ _c ∈ Finset.univ.erase r_last, 1) := by
                refine MvPolynomial.IsHomogeneous.prod _ _ _ fun c hc ↦ ?_
                have hcne : c ≠ r_last := (Finset.mem_erase.1 hc).1
                have hσne : σ c ≠ r := by rw [← hσ]; exact σ.injective.ne hcne
                rw [Matrix.updateRow_ne hσne]
                exact hM_sub_hom (σ c) c.castSucc
              simpa [Finset.card_erase_of_mem] using hrest
            simpa [Units.smul_def, zsmul_eq_mul] using
              (MvPolynomial.isHomogeneous_C _ ((Equiv.Perm.sign σ : ℤ) : K)).mul hprod
          · have hprod0 : ∏ c : Fin e₀, (M_sq.updateRow r (Pi.single r_last 1)) (σ c) c = 0 := by
              refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm r)) ?_
              have hne : σ.symm r ≠ r_last := fun h ↦ hσ (by rw [← h, σ.apply_symm_apply])
              rw [σ.apply_symm_apply, Matrix.updateRow_self, Pi.single_eq_of_ne hne]
            rw [hprod0, smul_zero]
            exact MvPolynomial.isHomogeneous_zero _ _ _
        have hmul := hadj.mul (hM_sub_hom r (Fin.last e₀))
        have hdeg : e₀ - 1 + 1 = e₀ := by omega
        rwa [hdeg] at hmul
      let φ := (multiDegElimCoeffAlgHom K d).toRingHom
      let t : MvPolynomial (Option (Σ i : Fin n, Fin (d i))) K := MvPolynomial.X none
      have hrel_row : ∀ r : Fin e₀,
          ∑ c : Fin (e₀ + 1), φ (M_sub r c) * t ^ (e₀ - c.1) = 0 := by
        intro r
        dsimp only [M_sub]
        by_cases hr : r.1 < d i1 - 1
        · simp only [hr, ↓reduceDIte]
          have hsum :
              ∑ c : Fin (e₀ + 1),
                φ (if hrc : r.1 ≤ c.1 ∧ c.1 - r.1 ≤ d i0 then
                  MvPolynomial.X ⟨i0, ⟨c.1 - r.1, by omega⟩⟩ else 0) * t ^ (e₀ - c.1) =
              t ^ (d i1 - 2 - r.1) *
                ∑ j : Fin (d i0 + 1), φ (MvPolynomial.X ⟨i0, j⟩) * t ^ (d i0 - j.1) := by
            rw [Finset.mul_sum]
            refine (Finset.sum_of_injOn (fun j : Fin (d i0 + 1) ↦ (⟨r.1 + j.1, by omega⟩ :
                Fin (e₀ + 1))) ?_ ?_ ?_ ?_).symm
            · intro j₁ _ j₂ _ h
              ext; have := congrArg Fin.val h; dsimp only at this; omega
            · intro j _; exact Finset.mem_univ _
            · intro c _ hnot
              have hcond : ¬ (r.1 ≤ c.1 ∧ c.1 - r.1 ≤ d i0) := by
                intro ⟨h1c, h2c⟩
                apply hnot
                exact ⟨⟨c.1 - r.1, by omega⟩, Finset.mem_univ _, by ext; dsimp only; omega⟩
              rw [dite_eq_right_of_eq_false (eq_false hcond), map_zero, zero_mul]
            · intro j _
              have hcond : r.1 ≤ r.1 + j.1 ∧ r.1 + j.1 - r.1 ≤ d i0 := ⟨by omega, by omega⟩
              rw [dite_eq_left_of_eq_true (eq_true hcond)]
              have hj_eq : (⟨r.1 + j.1 - r.1, by omega⟩ : Fin (d i0 + 1)) = j := by
                ext; dsimp only; omega
              rw [hj_eq]
              have hexp : e₀ - (r.1 + j.1) = (d i1 - 2 - r.1) + (d i0 - j.1) := by omega
              rw [hexp, pow_add]; ring
          have h0_eval : ∑ j : Fin (d i0 + 1), φ (MvPolynomial.X ⟨i0, j⟩) * t ^ (d i0 - j.1) = 0 :=
            multiDegElimCoeffAlgHom_eval_poly K d i0
          rw [hsum, h0_eval, mul_zero]
        · simp only [hr, ↓reduceDIte]
          set s := r.1 - (d i1 - 1)
          have hsum :
              ∑ c : Fin (e₀ + 1),
                φ (if hsc : s ≤ c.1 ∧ c.1 - s ≤ d i1 then
                  MvPolynomial.X ⟨i1, ⟨c.1 - s, by omega⟩⟩ else 0) * t ^ (e₀ - c.1) =
              t ^ (d i0 - 2 - s) *
                ∑ j : Fin (d i1 + 1), φ (MvPolynomial.X ⟨i1, j⟩) * t ^ (d i1 - j.1) := by
            rw [Finset.mul_sum]
            refine (Finset.sum_of_injOn (fun j : Fin (d i1 + 1) ↦ (⟨s + j.1, by omega⟩ :
                Fin (e₀ + 1))) ?_ ?_ ?_ ?_).symm
            · intro j₁ _ j₂ _ h
              ext; have := congrArg Fin.val h; dsimp only at this; omega
            · intro j _; exact Finset.mem_univ _
            · intro c _ hnot
              have hcond : ¬ (s ≤ c.1 ∧ c.1 - s ≤ d i1) := by
                intro ⟨h1c, h2c⟩
                apply hnot
                exact ⟨⟨c.1 - s, by omega⟩, Finset.mem_univ _, by ext; dsimp only; omega⟩
              rw [dite_eq_right_of_eq_false (eq_false hcond), map_zero, zero_mul]
            · intro j _
              have hcond : s ≤ s + j.1 ∧ s + j.1 - s ≤ d i1 := ⟨by omega, by omega⟩
              rw [dite_eq_left_of_eq_true (eq_true hcond)]
              have hj_eq : (⟨s + j.1 - s, by omega⟩ : Fin (d i1 + 1)) = j := by
                ext; dsimp only; omega
              rw [hj_eq]
              have hexp : e₀ - (s + j.1) = (d i0 - 2 - s) + (d i1 - j.1) := by omega
              rw [hexp, pow_add]; ring
          have h1_eval : ∑ j : Fin (d i1 + 1), φ (MvPolynomial.X ⟨i1, j⟩) * t ^ (d i1 - j.1) = 0 :=
            multiDegElimCoeffAlgHom_eval_poly K d i1
          rw [hsum, h1_eval, mul_zero]
      have hP₁_rel : multiDegElimCoeffAlgHom K d P₁ =
          MvPolynomial.X none * multiDegElimCoeffAlgHom K d P₀ := by
        let u : Fin e₀ → MvPolynomial (Option (Σ i : Fin n, Fin (d i))) K :=
          fun c ↦ t ^ (e₀ - c.1)
        have hmv : M_sq.map φ *ᵥ u = -(fun r ↦ φ (v_last r)) := by
          funext r
          have h := hrel_row r
          rw [Fin.sum_univ_castSucc] at h
          simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one] at h
          have h' : (M_sq.map φ *ᵥ u) r + φ (v_last r) = 0 := by
            change (∑ x : Fin e₀, φ (M_sub r x.castSucc) * t ^ (e₀ - x.1)) +
              φ (M_sub r (Fin.last e₀)) = 0
            exact h
          exact eq_neg_of_add_eq_zero_left h'
        have hcramer := congr_arg (fun w ↦ (M_sq.map φ).adjugate *ᵥ w) hmv
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
          at hcramer
        have hcoord := congr_fun hcramer r_last
        have hlhs : ((M_sq.map φ).det • u) r_last =
            t * multiDegElimCoeffAlgHom K d P₀ := by
          have hdet : (M_sq.map φ).det = φ P₀ := (RingHom.map_det φ M_sq).symm
          simp only [Pi.smul_apply, smul_eq_mul, u, r_last, show e₀ - (e₀ - 1) = 1 by omega,
            pow_one, hdet]
          change φ P₀ * t = t * φ P₀
          ring
        have hrhs : ((M_sq.map φ).adjugate *ᵥ -(fun r ↦ φ (v_last r))) r_last =
            multiDegElimCoeffAlgHom K d P₁ := by
          have hadj : (M_sq.map φ).adjugate = M_sq.adjugate.map φ :=
            (RingHom.map_adjugate φ M_sq).symm
          change ∑ r : Fin e₀, (M_sq.map φ).adjugate r_last r * (-φ (v_last r)) = φ P₁
          rw [hadj]
          simp only [P₁, map_neg, map_sum, map_mul, mul_neg, Finset.sum_neg_distrib,
            Matrix.map_apply]
        rw [hlhs, hrhs] at hcoord
        exact hcoord.symm
      have hP₀_ne : multiDegElimCoeffAlgHom K d P₀ ≠ 0 := by
        let ev : MvPolynomial (Option (Σ i : Fin n, Fin (d i))) K →+* K :=
          MvPolynomial.eval fun v ↦
            match v with
            | none => 0
            | some ⟨i, j⟩ =>
              if (i = i0 ∧ j.1 = 0) ∨ (i = i1 ∧ j.1 = d i1 - 1) then 1 else 0
        have hev_last : ∀ i : Fin n,
            ev (multiDegElimCoeffAlgHom K d (MvPolynomial.X ⟨i, Fin.last (d i)⟩)) = 0 := by
          intro i
          rw [multiDegElimCoeffAlgHom_X_last, map_neg, map_sum, neg_eq_zero]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [map_mul, map_pow]
          have hkpos : d i - k.1 ≠ 0 := by omega
          simp [ev, zero_pow hkpos]
        have hev_id : M_sq.map (ev.comp φ) = (1 : Matrix (Fin e₀) (Fin e₀) K) := by
          ext r c
          rw [Matrix.map_apply, RingHom.comp_apply, Matrix.one_apply]
          dsimp only [M_sq, M_sub, Fin.val_castSucc]
          by_cases hr : r.1 < d i1 - 1
          · rw [dite_eq_left_of_eq_true (eq_true hr)]
            by_cases hrc : r.1 ≤ c.1 ∧ c.1 - r.1 ≤ d i0
            · rw [dite_eq_left_of_eq_true (eq_true hrc)]
              by_cases hlt : c.1 - r.1 < d i0
              · change ev (multiDegElimCoeffAlgHom K d (MvPolynomial.X ⟨i0, ⟨c.1 - r.1, _⟩⟩)) = _
                rw [multiDegElimCoeffAlgHom_X_of_lt K d i0 ⟨c.1 - r.1, _⟩ hlt]
                simp only [ev, MvPolynomial.eval_X, hi01, false_and, or_false, true_and]
                by_cases heq : r = c
                · subst heq; simp
                · have hne : c.1 - r.1 ≠ 0 := fun hsub ↦ heq (Fin.ext (by omega))
                  simp [hne, heq]
              · have hlast : (⟨c.1 - r.1, by omega⟩ : Fin (d i0 + 1)) = Fin.last (d i0) := by
                  ext; dsimp only [Fin.val_last]; omega
                change ev (multiDegElimCoeffAlgHom K d (MvPolynomial.X ⟨i0, ⟨c.1 - r.1, _⟩⟩)) = _
                rw [hlast, hev_last i0]
                have hne : r ≠ c := by intro h; subst h; omega
                simp [hne]
            · rw [dite_eq_right_of_eq_false (eq_false hrc), map_zero]
              have hne : r ≠ c := by intro h; subst h; omega
              simp [hne]
          · rw [dite_eq_right_of_eq_false (eq_false hr)]
            set s := r.1 - (d i1 - 1)
            by_cases hsc : s ≤ c.1 ∧ c.1 - s ≤ d i1
            · rw [dite_eq_left_of_eq_true (eq_true hsc)]
              by_cases hlt : c.1 - s < d i1
              · change ev (multiDegElimCoeffAlgHom K d (MvPolynomial.X ⟨i1, ⟨c.1 - s, _⟩⟩)) = _
                rw [multiDegElimCoeffAlgHom_X_of_lt K d i1 ⟨c.1 - s, _⟩ hlt]
                simp only [ev, MvPolynomial.eval_X, hi01.symm, false_and, false_or, true_and]
                by_cases heq : r = c
                · subst heq
                  have hval : r.1 - s = d i1 - 1 := by omega
                  simp [hval]
                · have hne : c.1 - s ≠ d i1 - 1 := fun hsub ↦ heq (Fin.ext (by omega))
                  simp [hne, heq]
              · have hlast : (⟨c.1 - s, by omega⟩ : Fin (d i1 + 1)) = Fin.last (d i1) := by
                  ext; dsimp only [Fin.val_last]; omega
                change ev (multiDegElimCoeffAlgHom K d (MvPolynomial.X ⟨i1, ⟨c.1 - s, _⟩⟩)) = _
                rw [hlast, hev_last i1]
                have hne : r ≠ c := by intro h; subst h; omega
                simp [hne]
            · rw [dite_eq_right_of_eq_false (eq_false hsc), map_zero]
              have hne : r ≠ c := by intro h; subst h; omega
              simp [hne]
        intro hzero
        have h1 : ev (φ P₀) = 1 := by
          calc ev (φ P₀) = (ev.comp φ) M_sq.det := rfl
            _ = (M_sq.map (ev.comp φ)).det := RingHom.map_det (ev.comp φ) M_sq
            _ = 1 := by rw [hev_id, Matrix.det_one]
        have h0' : ev (φ P₀) = 0 := by
          change ev (multiDegElimCoeffAlgHom K d P₀) = 0; rw [hzero]; simp
        exact one_ne_zero (h1.symm.trans h0')
      exact ⟨e₀, P₀, P₁, by omega, hP₀_hom, hP₁_hom, hP₁_rel, hP₀_ne⟩

private lemma linearIndependent_of_injective_degree {σ ι K : Type*} [Field K]
    (ord : MonomialOrder σ) {f : ι → MvPolynomial σ K}
    (hf0 : ∀ i, f i ≠ 0) (hinj : Function.Injective (fun i ↦ ord.degree (f i))) :
    LinearIndependent K f := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  by_contra hne
  have hsupp : l.support.Nonempty := Finsupp.support_nonempty_iff.2 hne
  obtain ⟨i₀, hi₀, hmax⟩ :=
    Finset.exists_max_image l.support (fun i ↦ ord.toSyn (ord.degree (f i))) hsupp
  let e₀ := ord.degree (f i₀)
  have h0 : (Finsupp.linearCombination K f l).coeff e₀ = 0 := by simp [hl]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, MvPolynomial.coeff_sum] at h0
  have hsingle :
      ∑ i ∈ l.support, (l i • f i).coeff e₀ = l i₀ * ord.leadingCoeff (f i₀) := by
    rw [Finset.sum_eq_single i₀]
    · rw [MvPolynomial.coeff_smul, smul_eq_mul, MonomialOrder.leadingCoeff]
    · intro i hi hii₀
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      have hle : ord.toSyn (ord.degree (f i)) ≤ ord.toSyn e₀ := hmax i hi
      have hne_deg : ord.toSyn (ord.degree (f i)) ≠ ord.toSyn e₀ :=
        fun h ↦ hii₀ (hinj (ord.toSyn.injective h))
      have hlt : ord.degree (f i) ≺[ord] e₀ := lt_of_le_of_ne hle hne_deg
      have hcoeff0 : (f i).coeff e₀ = 0 := by
        by_contra hc
        exact not_lt_of_ge (ord.le_degree (MvPolynomial.mem_support_iff.2 hc)) hlt
      rw [hcoeff0, mul_zero]
    · intro hnot; exact absurd hi₀ hnot
  rw [hsingle] at h0
  exact mul_ne_zero (Finsupp.mem_support_iff.1 hi₀)
    (ord.leadingCoeff_ne_zero_iff.2 (hf0 i₀)) h0

private lemma sum_antidiag_coord_eq_choose {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 1 ≤ Fintype.card α) (m : ℕ) (p : α) :
    ∑ μ ∈ (Finset.univ : Finset α).finsuppAntidiag m, μ p =
      Nat.choose (m + Fintype.card α - 1) (Fintype.card α) := by
  let A := (Finset.univ : Finset α).finsuppAntidiag m
  have hsymm : ∀ q : α, ∑ μ ∈ A, μ q = ∑ μ ∈ A, μ p := by
    intro q
    let e := Equiv.swap q p
    refine Finset.sum_equiv (Finsupp.equivCongrLeft e) ?_ ?_
    · intro μ
      simp only [A, Finset.mem_finsuppAntidiag]
      constructor <;> rintro ⟨hsum, _⟩ <;> refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
      · rw [← hsum]
        refine Fintype.sum_equiv e.symm _ _ fun x ↦ ?_
        simp [Finsupp.equivCongrLeft_apply]
      · rw [← hsum]
        refine Fintype.sum_equiv e _ _ fun x ↦ ?_
        simp [Finsupp.equivCongrLeft_apply]
    · intro μ _
      simp [e, Finsupp.equivCongrLeft_apply]
  have hmul : Fintype.card α * ∑ μ ∈ A, μ p = A.card * m := by
    calc Fintype.card α * ∑ μ ∈ A, μ p
        = ∑ _q : α, ∑ μ ∈ A, μ p := by simp
      _ = ∑ q : α, ∑ μ ∈ A, μ q := Finset.sum_congr rfl fun q _ ↦ (hsymm q).symm
      _ = ∑ μ ∈ A, ∑ q : α, μ q := Finset.sum_comm
      _ = ∑ μ ∈ A, m := Finset.sum_congr rfl fun μ hμ ↦ (Finset.mem_finsuppAntidiag.1 hμ).1
      _ = A.card * m := by simp
  have hAcard : A.card = Nat.choose (m + Fintype.card α - 1) (Fintype.card α - 1) := by
    rw [Finset.card_finsuppAntidiag_nat_eq_choose]
    simp only [Finset.card_univ]
    have h1 : Fintype.card α + m - 1 = m + Fintype.card α - 1 := by omega
    rw [h1]
    have h2 := Nat.choose_symm (show m ≤ m + Fintype.card α - 1 by omega)
    have h3 : m + Fintype.card α - 1 - m = Fintype.card α - 1 := by omega
    rw [h3] at h2
    exact h2.symm
  have hbinom :
      Fintype.card α * Nat.choose (m + Fintype.card α - 1) (Fintype.card α) =
        Nat.choose (m + Fintype.card α - 1) (Fintype.card α - 1) * m := by
    have h := Nat.choose_succ_right_eq (m + Fintype.card α - 1) (Fintype.card α - 1)
    have hsucc : Fintype.card α - 1 + 1 = Fintype.card α := by omega
    have hsub : m + Fintype.card α - 1 - (Fintype.card α - 1) = m := by omega
    rw [hsucc, hsub, Nat.mul_comm] at h
    exact h
  rw [hAcard, ← hbinom] at hmul
  exact Nat.eq_of_mul_eq_mul_left hcard hmul

private lemma exists_multiDeg_decomp {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i)
    (b : Fin n → ℕ) (T : ℕ) (hT : T ≤ ∑ i : Fin n, d i * b i) :
    ∃ (r : Fin n → ℕ) (q : Fin (Finset.univ.sup d)),
      (∀ i : Fin n, r i ≤ b i) ∧ q.1 + ∑ i : Fin n, r i * d i = T := by
  have hdMax_ge : ∀ i : Fin n, d i ≤ Finset.univ.sup d := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  have hdMax_pos : 1 ≤ Finset.univ.sup d :=
    le_trans (hd ⟨0, by omega⟩) (hdMax_ge ⟨0, by omega⟩)
  by_cases hTeq : T = ∑ i : Fin n, d i * b i
  · refine ⟨b, ⟨0, hdMax_pos⟩, fun _ ↦ le_rfl, ?_⟩
    rw [zero_add, hTeq]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.mul_comm _ _
  · have hTlt : T < ∑ i : Fin n, d i * b i := by omega
    let pref : Fin n → ℕ := fun i ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1), d j * b j
    let S := Finset.univ.filter (fun i : Fin n ↦ T < pref i)
    have hS_ne : S.Nonempty := by
      refine ⟨⟨n - 1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ n - 1) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      change T < ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ n - 1), d j * b j
      rw [hfilt]
      exact hTlt
    let i₀ : Fin n := S.min' hS_ne
    have hi₀_mem : T < pref i₀ := (Finset.mem_filter.1 (Finset.min'_mem S hS_ne)).2
    let strictPref : ℕ :=
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i₀.1), d j * b j
    have hpref_split : pref i₀ = strictPref + d i₀ * b i₀ := by
      have hunion : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i₀.1) =
          insert i₀ (Finset.univ.filter (fun j : Fin n ↦ j.1 < i₀.1)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : i₀ ∉ Finset.univ.filter (fun j : Fin n ↦ j.1 < i₀.1) := by simp
      dsimp only [pref, strictPref]
      rw [hunion, Finset.sum_insert hnot, add_comm]
    have hstrict_le : strictPref ≤ T := by
      by_cases hi₀0 : i₀.1 = 0
      · have hempty : Finset.univ.filter (fun j : Fin n ↦ j.1 < i₀.1) = ∅ := by
          ext j; simp [hi₀0]
        dsimp only [strictPref]
        rw [hempty, Finset.sum_empty]
        exact Nat.zero_le _
      · let iPrev : Fin n := ⟨i₀.1 - 1, by omega⟩
        have hlt_prev : iPrev < i₀ := by change i₀.1 - 1 < i₀.1; omega
        have hnot_mem : ¬ T < pref iPrev := by
          intro hlt
          have hle := Finset.min'_le S iPrev (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
          exact not_lt_of_ge hle hlt_prev
        have hfilt_eq : Finset.univ.filter (fun j : Fin n ↦ j.1 < i₀.1) =
            Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ iPrev.1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iPrev]; omega
        have hstrict_eq : strictPref = pref iPrev := by
          dsimp only [strictPref, pref]; rw [hfilt_eq]
        omega
    let rem := T - strictPref
    have hrem_lt : rem < d i₀ * b i₀ := by omega
    let r₀ := rem / d i₀
    let q₀ := rem % d i₀
    have hq₀_lt : q₀ < Finset.univ.sup d := lt_of_lt_of_le (Nat.mod_lt rem (hd i₀)) (hdMax_ge i₀)
    have hr₀_le : r₀ ≤ b i₀ := by
      have h1 : d i₀ * r₀ ≤ rem := Nat.mul_div_le rem (d i₀)
      have h2 : d i₀ * r₀ < d i₀ * b i₀ := lt_of_le_of_lt h1 hrem_lt
      exact le_of_lt (lt_of_mul_lt_mul_left h2 (Nat.zero_le _))
    let r : Fin n → ℕ := fun i ↦ if i.1 < i₀.1 then b i else if i = i₀ then r₀ else 0
    refine ⟨r, ⟨q₀, hq₀_lt⟩, fun i ↦ ?_, ?_⟩
    · dsimp only [r]; split_ifs
      · exact le_rfl
      · next _ heq => subst heq; exact hr₀_le
      · exact Nat.zero_le _
    · have hsum_r : ∑ i : Fin n, r i * d i = strictPref + r₀ * d i₀ := by
        have hsplit1 : Finset.univ =
            (Finset.univ.filter (fun j : Fin n ↦ j.1 < i₀.1)) ∪
              (Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < i₀.1)) :=
          (Finset.filter_union_filter_not_eq _ _).symm
        rw [hsplit1, Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)]
        congr 1
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjlt : j < i₀ := (Finset.mem_filter.1 hj).2
          simp [r, hjlt, Nat.mul_comm]
        · rw [Finset.sum_eq_single i₀]
          · simp [r]
          · intro j hj hne
            have hjnot : ¬ j < i₀ := (Finset.mem_filter.1 hj).2
            simp [r, hjnot, hne]
          · intro hnot
            exfalso; apply hnot
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_irrefl _⟩
      have hdiv : q₀ + r₀ * d i₀ = rem := by
        have hdm := Nat.div_add_mod rem (d i₀)
        dsimp only [q₀, r₀]
        rw [Nat.mul_comm] at hdm
        omega
      change q₀ + ∑ i : Fin n, r i * d i = T
      rw [hsum_r]
      omega

private noncomputable def multiDegOptEncode {n : ℕ} (d : Fin n → ℕ) :
    Option (Σ i : Fin n, Fin (d i)) → Fin (1 + degSum d)
  | none => ⟨0, by omega⟩
  | some p => ⟨1 + (Fintype.equivFin (Σ i : Fin n, Fin (d i)) p).1, by
      have hlt := (Fintype.equivFin (Σ i : Fin n, Fin (d i)) p).2
      have hcard : Fintype.card (Σ i : Fin n, Fin (d i)) = degSum d := by simp [degSum_def]
      omega⟩

private lemma multiDegOptEncode_injective {n : ℕ} (d : Fin n → ℕ) :
    Function.Injective (multiDegOptEncode d) := by
  rintro (_ | p) (_ | q) h
  · rfl
  · exfalso; have := congrArg Fin.val h; simp [multiDegOptEncode] at this; omega
  · exfalso; have := congrArg Fin.val h; simp [multiDegOptEncode] at this
  · have := congrArg Fin.val h
    simp only [multiDegOptEncode, Nat.add_left_cancel_iff] at this
    exact congrArg some ((Fintype.equivFin _).injective (Fin.ext this))

private lemma degree_prod_of_ne_zero {σ ι K : Type*} [Field K] (ord : MonomialOrder σ)
    (s : Finset ι) (f : ι → MvPolynomial σ K) (hf : ∀ i ∈ s, f i ≠ 0) :
    ord.degree (∏ i ∈ s, f i) = ∑ i ∈ s, ord.degree (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod0 : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.2 hs0
    rw [Finset.prod_insert ha, Finset.sum_insert ha, MonomialOrder.degree_mul ha0 hprod0, ih hs0]

private lemma finsupp_target_sum_eq {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i)
    (δ : Option (Σ i : Fin n, Fin (d i)) →₀ ℕ) (μ : (Σ i : Fin n, Fin (d i)) →₀ ℕ)
    (r : Fin n → ℕ) (q₀ T : ℕ) (hr_le : ∀ i, r i ≤ μ ⟨i, ⟨0, hd i⟩⟩)
    (hrq_eq : q₀ + ∑ i : Fin n, r i * d i = T) :
    let s : (Σ i : Fin n, Fin (d i)) → ℕ := fun p ↦ if p.2.1 = 0 then μ p - r p.1 else μ p
    Finsupp.single none q₀ + δ +
        (∑ i : Fin n, r i • (Finsupp.single none (d i) +
          Finsupp.single (some ⟨i, ⟨0, hd i⟩⟩) 1)) +
        (∑ p : Σ i : Fin n, Fin (d i), s p • Finsupp.single (some p) 1) =
      δ + Finsupp.single none T + μ.mapDomain some := by
  classical
  intro s
  have hsum_apply : ∀ {ι : Type} (S : Finset ι)
      (g : ι → Option (Σ i : Fin n, Fin (d i)) →₀ ℕ) (v : Option (Σ i : Fin n, Fin (d i))),
      (∑ i ∈ S, g i) v = ∑ i ∈ S, g i v := fun S g v ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha _ => simp [Finset.sum_insert ha]
  have hnot_none : (none : Option (Σ i : Fin n, Fin (d i))) ∉ Set.range some := by
    rintro ⟨x, hx⟩; cases hx
  ext v
  rcases v with _ | p
  · simp only [Finsupp.add_apply]
    rw [hsum_apply, hsum_apply, Finsupp.mapDomain_of_notMem_range μ none hnot_none]
    simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq,
      ↓reduceIte, add_zero, smul_eq_mul, mul_zero, Finset.sum_const_zero]
    omega
  · simp only [Finsupp.add_apply]
    rw [hsum_apply, hsum_apply,
      Finsupp.mapDomain_apply_of_injective (Option.some_injective _) μ p]
    simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq,
      ↓reduceIte, zero_add, smul_eq_mul, Option.some.injEq]
    have hsum1 : ∑ i : Fin n, r i * (if ⟨i, ⟨0, hd i⟩⟩ = p then 1 else 0) =
        if p.2.1 = 0 then r p.1 else 0 := by
      split_ifs with hp0
      · rw [Finset.sum_eq_single p.1]
        · have hp_eq : (⟨p.1, ⟨0, hd p.1⟩⟩ : Σ i : Fin n, Fin (d i)) = p := by
            cases p; congr 1; ext; exact hp0.symm
          simp [hp_eq]
        · intro i _ hi
          have hne : (⟨i, ⟨0, hd i⟩⟩ : Σ i : Fin n, Fin (d i)) ≠ p :=
            fun h ↦ hi (congrArg Sigma.fst h)
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : (⟨i, ⟨0, hd i⟩⟩ : Σ i : Fin n, Fin (d i)) ≠ p := by
          intro h
          have hval : (0 : ℕ) = p.2.1 := by cases p; cases h; rfl
          exact hp0 hval.symm
        simp [hne]
    have hsum2 : ∑ x : Σ i : Fin n, Fin (d i), s x * (if x = p then 1 else 0) = s p := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro x _ hx; simp [hx]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsum1, hsum2]
    dsimp only [s]
    split_ifs with hp0
    · have hp_eq : p = ⟨p.1, ⟨0, hd p.1⟩⟩ := by cases p; congr 1; ext; exact hp0
      have hle := hr_le p.1
      rw [← hp_eq] at hle
      omega
    · omega

private lemma multiDegElim_last_degree (K : Type*) [Field K] {n : ℕ} (d : Fin n → ℕ)
    (hd : ∀ i, 1 ≤ d i) (i : Fin n) :
    let _ : LinearOrder (Option (Σ j : Fin n, Fin (d j))) :=
      LinearOrder.lift' (multiDegOptEncode d) (multiDegOptEncode_injective d)
    multiDegElimCoeffAlgHom K d (MvPolynomial.X ⟨i, Fin.last (d i)⟩) ≠ 0 ∧
      (MonomialOrder.lex : MonomialOrder (Option (Σ j : Fin n, Fin (d j)))).degree
        (multiDegElimCoeffAlgHom K d (MvPolynomial.X ⟨i, Fin.last (d i)⟩)) =
        Finsupp.single none (d i) + Finsupp.single (some ⟨i, ⟨0, hd i⟩⟩) 1 := by
  let _ : LinearOrder (Option (Σ j : Fin n, Fin (d j))) :=
    LinearOrder.lift' (multiDegOptEncode d) (multiDegOptEncode_injective d)
  let ord : MonomialOrder (Option (Σ j : Fin n, Fin (d j))) := MonomialOrder.lex
  have hlt_of_none : ∀ e₁ e₂ : Option (Σ j : Fin n, Fin (d j)) →₀ ℕ,
      e₁ none < e₂ none → e₁ ≺[ord] e₂ := by
    intro e₁ e₂ hlt
    rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
    refine ⟨none, fun j hj ↦ ?_, hlt⟩
    change (multiDegOptEncode d j).1 < (multiDegOptEncode d none).1 at hj
    simp [multiDegOptEncode] at hj
  let eLead : Option (Σ j : Fin n, Fin (d j)) →₀ ℕ :=
    Finsupp.single none (d i) + Finsupp.single (some ⟨i, ⟨0, hd i⟩⟩) 1
  let g := multiDegElimCoeffAlgHom K d (MvPolynomial.X ⟨i, Fin.last (d i)⟩)
  have hg_eq : g = -∑ r : Fin (d i),
      MvPolynomial.monomial (Finsupp.single (some ⟨i, r⟩) 1 + Finsupp.single none (d i - r.1))
        (1 : K) := by
    simp only [g, multiDegElimCoeffAlgHom_X_last]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [MvPolynomial.X, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  have hcoeff_lead : g.coeff eLead = -1 := by
    rw [hg_eq, MvPolynomial.coeff_neg, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single ⟨0, hd i⟩]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr]
      intro hne; exfalso; apply hne; simp [eLead, add_comm]
    · intro r _ hr
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro heq
      exfalso
      have hnone := DFunLike.congr_fun heq none
      simp only [Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
        zero_add, eLead, add_zero] at hnone
      exact hr (Fin.ext (by dsimp only; omega))
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hg_ne : g ≠ 0 := by
    intro h0
    have h1 : g.coeff eLead = 0 := by simp [h0]
    rw [hcoeff_lead] at h1
    exact neg_ne_zero.2 one_ne_zero h1
  have hsupp_le : ∀ e ∈ g.support, e ≼[ord] eLead := by
    intro e he
    have hc : g.coeff e ≠ 0 := MvPolynomial.mem_support_iff.1 he
    rw [hg_eq, MvPolynomial.coeff_neg, MvPolynomial.coeff_sum, neg_ne_zero] at hc
    obtain ⟨r, _, hr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    rw [MvPolynomial.coeff_monomial] at hr_ne
    by_cases heq : Finsupp.single (some ⟨i, r⟩) 1 + Finsupp.single none (d i - r.1) = e
    · rw [← heq]
      by_cases hr0 : r.1 = 0
      · have hr_eq : r = ⟨0, hd i⟩ := Fin.ext hr0
        subst hr_eq
        have hsame : Finsupp.single (some ⟨i, ⟨0, hd i⟩⟩) 1 + Finsupp.single none (d i - 0) =
            eLead := by simp [eLead, add_comm]
        rw [hsame]
      · exact le_of_lt (hlt_of_none _ _ (by
          simp only [Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
            zero_add, eLead, add_zero]
          omega))
    · exact absurd (ite_eq_right_iff.mpr (fun h ↦ absurd h heq)) hr_ne
  refine ⟨hg_ne, ord.toSyn.injective (le_antisymm ?_ ?_)⟩
  · exact ord.degree_le_iff.2 fun e he ↦ hsupp_le e he
  · exact ord.le_degree
      (MvPolynomial.mem_support_iff.2 (by rw [hcoeff_lead]; exact neg_ne_zero.2 one_ne_zero))

/-- **Amplified Hilbert function lower bound for `multiDegResultantIdeal K d`**: for any field `K`,
`2 ≤ n`, and `∀ i, 1 ≤ d i`, there exists a constant shift `eShift` such that for all `m ≥ eShift`,
`choose (m - eShift + D - 1) (D - 1) + D * choose (m - eShift + D - 1) D ≤
  hilbertFunction (multiDegResultantIdeal K d) m`. -/
theorem hilbertFunction_multiDegResultantIdeal_ge
    (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) :
    ∃ eShift : ℕ, ∀ m : ℕ, eShift ≤ m →
      Nat.choose (m - eShift + degSum d - 1) (degSum d - 1) +
        degSum d * Nat.choose (m - eShift + degSum d - 1) (degSum d) ≤
        MvPolynomial.hilbertFunction (multiDegResultantIdeal K d) m := by
  classical
  obtain ⟨e₀, P₀, P₁, _, hP₀_hom, hP₁_hom, hP₁_rel, hP₀_ne⟩ :=
    exists_homog_shift_pair K hn d hd
  let dMax : ℕ := Finset.univ.sup d
  have hdMax_ge : ∀ i : Fin n, d i ≤ dMax := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  have hdMax_pos : 1 ≤ dMax := le_trans (hd ⟨0, by omega⟩) (hdMax_ge ⟨0, by omega⟩)
  let eShift : ℕ := (dMax - 1) * e₀
  refine ⟨eShift, fun m hm ↦ ?_⟩
  rw [hilbertFunction_eq_finrank_range_of_ker (multiDegResultantIdeal_eq_ker_coeff K d).symm m]
  set m' := m - eShift
  let h : Fin dMax → MultiDegCoeffRing K d := fun q ↦ P₀ ^ (dMax - 1 - q.1) * P₁ ^ q.1
  have hh_hom : ∀ q : Fin dMax, (h q).IsHomogeneous eShift := by
    intro q
    have h1 := (hP₀_hom.pow (dMax - 1 - q.1)).mul (hP₁_hom.pow q.1)
    have hdeg : e₀ * (dMax - 1 - q.1) + e₀ * q.1 = eShift := by
      have hq : q.1 ≤ dMax - 1 := by omega
      calc e₀ * (dMax - 1 - q.1) + e₀ * q.1
          = e₀ * (dMax - 1 - q.1 + q.1) := by ring
        _ = e₀ * (dMax - 1) := by rw [Nat.sub_add_cancel hq]
        _ = eShift := Nat.mul_comm _ _
    rwa [hdeg] at h1
  have hh_img : ∀ q : Fin dMax,
      multiDegElimCoeffAlgHom K d (h q) =
        MvPolynomial.X none ^ q.1 * (multiDegElimCoeffAlgHom K d P₀) ^ (dMax - 1) := by
    intro q
    have hq : q.1 ≤ dMax - 1 := by omega
    simp only [h, map_mul, map_pow, hP₁_rel, mul_pow]
    calc multiDegElimCoeffAlgHom K d P₀ ^ (dMax - 1 - q.1) *
            (MvPolynomial.X none ^ q.1 * multiDegElimCoeffAlgHom K d P₀ ^ q.1)
        = MvPolynomial.X none ^ q.1 *
            (multiDegElimCoeffAlgHom K d P₀ ^ (dMax - 1 - q.1) *
              multiDegElimCoeffAlgHom K d P₀ ^ q.1) := by ring
      _ = MvPolynomial.X none ^ q.1 * multiDegElimCoeffAlgHom K d P₀ ^ (dMax - 1) := by
            rw [← pow_add, Nat.sub_add_cancel hq]
  let _ : LinearOrder (Option (Σ i : Fin n, Fin (d i))) :=
    LinearOrder.lift' (multiDegOptEncode d) (multiDegOptEncode_injective d)
  let ord : MonomialOrder (Option (Σ i : Fin n, Fin (d i))) := MonomialOrder.lex
  have hdeg_last : ∀ i : Fin n,
      multiDegElimCoeffAlgHom K d (MvPolynomial.X ⟨i, Fin.last (d i)⟩) ≠ 0 ∧
      ord.degree (multiDegElimCoeffAlgHom K d (MvPolynomial.X ⟨i, Fin.last (d i)⟩)) =
        Finsupp.single none (d i) + Finsupp.single (some ⟨i, ⟨0, hd i⟩⟩) 1 :=
    fun i ↦ multiDegElim_last_degree K d hd i
  let A := (Finset.univ : Finset (Σ i : Fin n, Fin (d i))).finsuppAntidiag m'
  let maxT : ((Σ i : Fin n, Fin (d i)) →₀ ℕ) → ℕ := fun μ ↦
    ∑ i : Fin n, d i * μ ⟨i, ⟨0, hd i⟩⟩
  let Idx := Σ μ : {μ // μ ∈ A}, Fin (1 + maxT μ.1)
  have hcard_Idx : Fintype.card Idx =
      Nat.choose (m' + degSum d - 1) (degSum d - 1) +
        degSum d * Nat.choose (m' + degSum d - 1) (degSum d) := by
    have hD_card : Fintype.card (Σ i : Fin n, Fin (d i)) = degSum d := by simp [degSum_def]
    have hD_pos : 1 ≤ Fintype.card (Σ i : Fin n, Fin (d i)) := by
      rw [hD_card]
      exact le_trans (hd ⟨0, by omega⟩) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin n)))
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.univ_eq_attach, Finset.sum_attach A (fun μ ↦ 1 + maxT μ), Finset.sum_add_distrib]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, maxT]
    have hA_card : A.card = Nat.choose (m' + degSum d - 1) (degSum d - 1) := by
      rw [Finset.card_finsuppAntidiag_nat_eq_choose]
      simp only [Finset.card_univ, hD_card]
      have h1 : degSum d + m' - 1 = m' + degSum d - 1 := by omega
      rw [h1]
      have h2 := Nat.choose_symm (show m' ≤ m' + degSum d - 1 by omega)
      have h3 : m' + degSum d - 1 - m' = degSum d - 1 := by omega
      rw [h3] at h2
      exact h2.symm
    have hsum_T : ∑ μ ∈ A, ∑ i : Fin n, d i * μ ⟨i, ⟨0, hd i⟩⟩ =
        degSum d * Nat.choose (m' + degSum d - 1) (degSum d) := by
      rw [Finset.sum_comm]
      calc ∑ i : Fin n, ∑ μ ∈ A, d i * μ ⟨i, ⟨0, hd i⟩⟩
          = ∑ i : Fin n, d i * ∑ μ ∈ A, μ ⟨i, ⟨0, hd i⟩⟩ :=
              Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ i : Fin n, d i * Nat.choose (m' + degSum d - 1) (degSum d) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [sum_antidiag_coord_eq_choose hD_pos m' ⟨i, ⟨0, hd i⟩⟩, hD_card]
        _ = degSum d * Nat.choose (m' + degSum d - 1) (degSum d) := by
              rw [← Finset.sum_mul, degSum_def]
    rw [hA_card, hsum_T]
  have hnot_none : (none : Option (Σ i : Fin n, Fin (d i))) ∉ Set.range some := by
    rintro ⟨x, hx⟩; cases hx
  have hex_elem : ∀ idx : Idx,
      ∃ F : MvPolynomial.homogeneousSubmodule (MultiDegCoeffVar d) K m,
        multiDegElimCoeffAlgHom K d F.1 ≠ 0 ∧
        ord.degree (multiDegElimCoeffAlgHom K d F.1) =
          (dMax - 1) • ord.degree (multiDegElimCoeffAlgHom K d P₀) +
            Finsupp.single none idx.2.1 + idx.1.1.mapDomain some := by
    rintro ⟨⟨μ, hμA⟩, ⟨T, hT⟩⟩
    have hμ_sum : ∑ p : Σ i : Fin n, Fin (d i), μ p = m' := (Finset.mem_finsuppAntidiag.1 hμA).1
    have hTle : T ≤ ∑ i : Fin n, d i * μ ⟨i, ⟨0, hd i⟩⟩ := by
      dsimp only [maxT] at hT; omega
    obtain ⟨r, q, hr_le, hrq_eq⟩ :=
      exists_multiDeg_decomp hn d hd (fun i ↦ μ ⟨i, ⟨0, hd i⟩⟩) T hTle
    let s : (Σ i : Fin n, Fin (d i)) → ℕ := fun p ↦
      if p.2.1 = 0 then μ p - r p.1 else μ p
    let F_poly : MultiDegCoeffRing K d :=
      h q * (∏ i : Fin n, MvPolynomial.X ⟨i, Fin.last (d i)⟩ ^ r i) *
        (∏ p : Σ i : Fin n, Fin (d i), MvPolynomial.X ⟨p.1, p.2.castSucc⟩ ^ s p)
    have hF_hom : F_poly.IsHomogeneous m := by
      have h1 : (∏ i : Fin n,
          (MvPolynomial.X ⟨i, Fin.last (d i)⟩ : MultiDegCoeffRing K d) ^ r i).IsHomogeneous
          (∑ i : Fin n, r i) :=
        MvPolynomial.IsHomogeneous.prod Finset.univ _ r fun i _ ↦ by
          simpa using
            (MvPolynomial.isHomogeneous_X K (⟨i, Fin.last (d i)⟩ : MultiDegCoeffVar d)).pow (r i)
      have h2 : (∏ p : Σ i : Fin n, Fin (d i),
          (MvPolynomial.X ⟨p.1, p.2.castSucc⟩ : MultiDegCoeffRing K d) ^ s p).IsHomogeneous
          (∑ p : Σ i : Fin n, Fin (d i), s p) :=
        MvPolynomial.IsHomogeneous.prod Finset.univ _ s fun p _ ↦ by
          simpa using
            (MvPolynomial.isHomogeneous_X K (⟨p.1, p.2.castSucc⟩ : MultiDegCoeffVar d)).pow (s p)
      have htot := ((hh_hom q).mul h1).mul h2
      have hdeg_eq : eShift + (∑ i : Fin n, r i) + (∑ p : Σ i : Fin n, Fin (d i), s p) = m := by
        have hrs : (∑ i : Fin n, r i) + (∑ p : Σ i : Fin n, Fin (d i), s p) =
            ∑ p : Σ i : Fin n, Fin (d i), μ p := by
          have hr_sigma : ∑ i : Fin n, r i =
              ∑ p : Σ i : Fin n, Fin (d i), if p.2.1 = 0 then r p.1 else 0 := by
            rw [Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single ⟨0, hd i⟩]
            · simp
            · intro j _ hj
              have hj0 : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
              simp [hj0]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rw [hr_sigma, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          dsimp only [s]
          split_ifs with hp0
          · have hp_eq : p = ⟨p.1, ⟨0, hd p.1⟩⟩ := by
              cases p; congr 1; ext; exact hp0
            have hle := hr_le p.1
            rw [← hp_eq] at hle
            omega
          · omega
        omega
      rwa [hdeg_eq] at htot
    have hhq_ne : multiDegElimCoeffAlgHom K d (h q) ≠ 0 := by
      rw [hh_img q]
      exact mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero none)) (pow_ne_zero _ hP₀_ne)
    have hprod1_ne : multiDegElimCoeffAlgHom K d
        (∏ i : Fin n, MvPolynomial.X ⟨i, Fin.last (d i)⟩ ^ r i) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun i _ ↦ by
        rw [map_pow]; exact pow_ne_zero _ (hdeg_last i).1
    have hprod2_ne : multiDegElimCoeffAlgHom K d
        (∏ p : Σ i : Fin n, Fin (d i), MvPolynomial.X ⟨p.1, p.2.castSucc⟩ ^ s p) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun p _ ↦ by
        rw [map_pow, multiDegElimCoeffAlgHom_X_castSucc]
        exact pow_ne_zero _ (MvPolynomial.X_ne_zero _)
    refine ⟨⟨F_poly, hF_hom⟩, ?_, ?_⟩
    · simp only [F_poly, map_mul]
      exact mul_ne_zero (mul_ne_zero hhq_ne hprod1_ne) hprod2_ne
    · have hdeg_hq : ord.degree (multiDegElimCoeffAlgHom K d (h q)) =
          Finsupp.single none q.1 + (dMax - 1) • ord.degree (multiDegElimCoeffAlgHom K d P₀) := by
        rw [hh_img q, MonomialOrder.degree_mul (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
          (pow_ne_zero _ hP₀_ne), MonomialOrder.degree_pow, MonomialOrder.degree_pow,
          MonomialOrder.degree_X]
        simp
      have hdeg_p1 : ord.degree (multiDegElimCoeffAlgHom K d
          (∏ i : Fin n, MvPolynomial.X ⟨i, Fin.last (d i)⟩ ^ r i)) =
          ∑ i : Fin n, r i • (Finsupp.single none (d i) +
            Finsupp.single (some ⟨i, ⟨0, hd i⟩⟩) 1) := by
        rw [map_prod, degree_prod_of_ne_zero ord]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_pow, MonomialOrder.degree_pow, (hdeg_last i).2]
        · intro i _
          rw [map_pow]; exact pow_ne_zero _ (hdeg_last i).1
      have hdeg_p2 : ord.degree (multiDegElimCoeffAlgHom K d
          (∏ p : Σ i : Fin n, Fin (d i), MvPolynomial.X ⟨p.1, p.2.castSucc⟩ ^ s p)) =
          ∑ p : Σ i : Fin n, Fin (d i), s p • Finsupp.single (some p) 1 := by
        rw [map_prod, degree_prod_of_ne_zero ord]
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [map_pow, multiDegElimCoeffAlgHom_X_castSucc, MonomialOrder.degree_pow,
            MonomialOrder.degree_X]
        · intro p _
          rw [map_pow, multiDegElimCoeffAlgHom_X_castSucc]
          exact pow_ne_zero _ (MvPolynomial.X_ne_zero _)
      simp only [F_poly, map_mul]
      rw [MonomialOrder.degree_mul (mul_ne_zero hhq_ne hprod1_ne) hprod2_ne,
        MonomialOrder.degree_mul hhq_ne hprod1_ne, hdeg_hq, hdeg_p1, hdeg_p2]
      exact finsupp_target_sum_eq d hd
        ((dMax - 1) • ord.degree (multiDegElimCoeffAlgHom K d P₀)) μ r q.1 T hr_le hrq_eq
  choose elem helem_ne helem_deg using hex_elem
  let fLin := (multiDegElimCoeffAlgHom K d).toLinearMap.domRestrict
    (MvPolynomial.homogeneousSubmodule (MultiDegCoeffVar d) K m)
  have hdeg_inj : Function.Injective (fun idx : Idx ↦ ord.degree (fLin (elem idx))) := by
    intro idx₁ idx₂ h
    change ord.degree (multiDegElimCoeffAlgHom K d (elem idx₁).1) =
      ord.degree (multiDegElimCoeffAlgHom K d (elem idx₂).1) at h
    rw [helem_deg idx₁, helem_deg idx₂] at h
    have h' : Finsupp.single none idx₁.2.1 + idx₁.1.1.mapDomain some =
        Finsupp.single none idx₂.2.1 + idx₂.1.1.mapDomain some := by
      have h1 : (dMax - 1) • ord.degree (multiDegElimCoeffAlgHom K d P₀) +
          (Finsupp.single none idx₁.2.1 + idx₁.1.1.mapDomain some) =
          (dMax - 1) • ord.degree (multiDegElimCoeffAlgHom K d P₀) +
          (Finsupp.single none idx₂.2.1 + idx₂.1.1.mapDomain some) := by
        simpa [add_assoc] using h
      exact add_left_cancel h1
    have hT_eq : idx₁.2.1 = idx₂.2.1 := by
      have hnone := DFunLike.congr_fun h' none
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hnone
      rw [Finsupp.mapDomain_of_notMem_range _ none hnot_none,
        Finsupp.mapDomain_of_notMem_range _ none hnot_none] at hnone
      omega
    have hμ_eq : idx₁.1.1 = idx₂.1.1 := by
      ext p
      have hsome := DFunLike.congr_fun h' (some p)
      simp only [Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, zero_add]
        at hsome
      rwa [Finsupp.mapDomain_apply_of_injective (Option.some_injective _),
        Finsupp.mapDomain_apply_of_injective (Option.some_injective _)] at hsome
    rcases idx₁ with ⟨⟨μ₁, h₁⟩, ⟨T₁, hT₁⟩⟩
    rcases idx₂ with ⟨⟨μ₂, h₂⟩, ⟨T₂, hT₂⟩⟩
    dsimp only at hμ_eq hT_eq
    subst hμ_eq
    subst hT_eq
    rfl
  have hlin : LinearIndependent K (fun idx : Idx ↦ fLin (elem idx)) :=
    linearIndependent_of_injective_degree ord helem_ne hdeg_inj
  let rangeHom : Idx → LinearMap.range fLin := fun idx ↦ ⟨fLin (elem idx), ⟨elem idx, rfl⟩⟩
  have hlin_range : LinearIndependent K rangeHom :=
    hlin.of_comp (LinearMap.range fLin).subtype
  rw [← hcard_Idx]
  exact hlin_range.fintype_card_le_finrank

private lemma tendsto_choose_sub_add_mul_factorial_div_pow
    {k : ℕ} (_hk : 1 ≤ k) (c : ℕ) :
    Tendsto (fun m : ℕ ↦
        (Nat.choose (m - c + k) k : ℝ) * (k.factorial : ℝ) / (m : ℝ) ^ k)
      atTop (𝓝 1) := by
  have hprod_eq : ∀ᶠ m : ℕ in atTop,
      (Nat.choose (m - c + k) k : ℝ) * (k.factorial : ℝ) / (m : ℝ) ^ k =
        ∏ i ∈ Finset.range k, ((m - c + k - i : ℝ) / (m : ℝ)) := by
    filter_upwards [eventually_ge_atTop (c + 1)] with m hm
    have hdesc : Nat.choose (m - c + k) k * k.factorial = (m - c + k).descFactorial k := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have hcast : ((Nat.choose (m - c + k) k * k.factorial : ℕ) : ℝ) =
        ∏ i ∈ Finset.range k, ((m - c + k - i : ℕ) : ℝ) := by
      rw [hdesc, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hpow : (m : ℝ) ^ k = ∏ _i ∈ Finset.range k, (m : ℝ) := by
      simp [Finset.prod_const, Finset.card_range]
    rw [← Nat.cast_mul, hcast, hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_lt : i < k := Finset.mem_range.1 hi
    have hsub : i ≤ m - c + k := by omega
    rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_sub (by omega : c ≤ m)]
  rw [tendsto_congr' hprod_eq]
  have hfin_tendsto : ∀ (S : Finset ℕ),
      Tendsto (fun m : ℕ ↦ ∏ i ∈ S, ((m - c + k - i : ℝ) / (m : ℝ)))
        atTop (𝓝 (∏ _i ∈ S, (1 : ℝ))) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact tendsto_const_nhds
    | @insert a S ha ih =>
      simp only [Finset.prod_insert ha]
      have hterm : Tendsto (fun m : ℕ ↦ ((m - c + k - a : ℝ) / (m : ℝ))) atTop (𝓝 1) := by
        have hlim : Tendsto (fun m : ℕ ↦ 1 + ((k : ℝ) - (c : ℝ) - (a : ℝ)) * ((m : ℝ))⁻¹)
            atTop (𝓝 (1 + ((k : ℝ) - (c : ℝ) - (a : ℝ)) * 0)) :=
          tendsto_const_nhds.add
            (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
        rw [mul_zero, add_zero] at hlim
        refine hlim.congr' ?_
        filter_upwards [eventually_ge_atTop (c + 1)] with m hm
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp [hm0]
        ring
      exact hterm.mul ih
  have h1 : (∏ _i ∈ Finset.range k, (1 : ℝ)) = 1 := by simp
  rw [← h1]
  exact hfin_tendsto (Finset.range k)

/-- **Dimension and degree of $X_{d_1,\dots,d_n}$ (`Proposition 1`)**: for any field `K`,
`2 ≤ n`, and positive degrees `∀ i, 1 ≤ d i`, the multi-degree resultant ideal
`multiDegResultantIdeal K d` has projective Hilbert dimension `D = ∑ i, d i` and degree `D`. -/
theorem hasHilbertDimDeg_multiDegResultantIdeal
    (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) :
    MvPolynomial.HasHilbertDimDeg (multiDegResultantIdeal K d) (degSum d) (degSum d) := by
  set D := degSum d
  have hD : 1 ≤ D := le_trans (hd ⟨0, by omega⟩)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin n)))
  rw [MvPolynomial.hasHilbertDimDeg_def]
  refine ⟨hD, ?_⟩
  obtain ⟨eShift, hlow⟩ := hilbertFunction_multiDegResultantIdeal_ge K hn d hd
  let L : ℕ → ℝ := fun m ↦
    (D : ℝ) * ((Nat.choose (m - (eShift + 1) + D) D : ℝ) * (D.factorial : ℝ) / (m : ℝ) ^ D)
  let U : ℕ → ℝ := fun m ↦
    (D : ℝ) * ((Nat.choose (m - 0 + D) D : ℝ) * (D.factorial : ℝ) / (m : ℝ) ^ D)
  have hL_tendsto : Tendsto L atTop (𝓝 (D : ℝ)) := by
    simpa [L] using (tendsto_choose_sub_add_mul_factorial_div_pow hD (eShift + 1)).const_mul (D : ℝ)
  have hU_tendsto : Tendsto U atTop (𝓝 (D : ℝ)) := by
    simpa [U] using (tendsto_choose_sub_add_mul_factorial_div_pow hD 0).const_mul (D : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_tendsto hU_tendsto ?_ ?_
  · filter_upwards [eventually_ge_atTop (eShift + 1)] with m hm
    have hnat : D * Nat.choose (m - (eShift + 1) + D) D ≤
        MvPolynomial.hilbertFunction (multiDegResultantIdeal K d) m := by
      have h1 := hlow m (by omega)
      have hsub : m - eShift + D - 1 = m - (eShift + 1) + D := by omega
      rw [hsub] at h1
      exact le_trans (Nat.le_add_left _ _) h1
    have hcast : (D : ℝ) * (Nat.choose (m - (eShift + 1) + D) D : ℝ) ≤
        (MvPolynomial.hilbertFunction (multiDegResultantIdeal K d) m : ℝ) := by
      have hreal : ((D * Nat.choose (m - (eShift + 1) + D) D : ℕ) : ℝ) ≤
          (MvPolynomial.hilbertFunction (multiDegResultantIdeal K d) m : ℝ) := Nat.cast_le.2 hnat
      simpa using hreal
    have hfac_nonneg : 0 ≤ ((D.factorial : ℝ) / (m : ℝ) ^ D) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcast hfac_nonneg
    simp only [← mul_div_assoc] at hmul
    have hL_eq : L m = (D : ℝ) * (Nat.choose (m - (eShift + 1) + D) D : ℝ) *
        (D.factorial : ℝ) / (m : ℝ) ^ D := by
      dsimp only [L]; ring
    linarith
  · filter_upwards [eventually_ge_atTop 1] with m _hm
    have hup_nat : MvPolynomial.hilbertFunction (multiDegResultantIdeal K d) m ≤
        D * Nat.choose (m - 0 + D) D := by
      have h1 := hilbertFunction_multiDegResultantIdeal_le K d hD m
      have h2 : (m + 1) * Nat.choose (m + D - 1) (D - 1) ≤
          (m + D) * Nat.choose (m + D - 1) (D - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : (m + D) * Nat.choose (m + D - 1) (D - 1) = D * Nat.choose (m + D) D := by
        have h := Nat.add_one_mul_choose_eq (m + D - 1) (D - 1)
        have hA : m + D - 1 + 1 = m + D := by omega
        have hB : D - 1 + 1 = D := by omega
        rw [hA, hB, Nat.mul_comm (Nat.choose (m + D) D) D] at h
        exact h
      simpa [Nat.sub_zero] using le_trans h1 (le_trans h2 h3.le)
    have hcast : (MvPolynomial.hilbertFunction (multiDegResultantIdeal K d) m : ℝ) ≤
        (D : ℝ) * (Nat.choose (m - 0 + D) D : ℝ) := by
      have hreal : (MvPolynomial.hilbertFunction (multiDegResultantIdeal K d) m : ℝ) ≤
          ((D * Nat.choose (m - 0 + D) D : ℕ) : ℝ) := Nat.cast_le.2 hup_nat
      simpa using hreal
    have hfac_nonneg : 0 ≤ ((D.factorial : ℝ) / (m : ℝ) ^ D) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcast hfac_nonneg
    simp only [← mul_div_assoc] at hmul
    have hU_eq : U m = (D : ℝ) * (Nat.choose (m - 0 + D) D : ℝ) *
        (D.factorial : ℝ) / (m : ℝ) ^ D := by
      dsimp only [U]; ring
    linarith

end HilbertLowerBound

/-! ### 4. Headline `Proposition 1` and `Corollary 2` theorems -/

section Proposition1

/-- **Projective zero-locus characterization of `X_{d_1,...,d_n}`**: over an algebraically closed
field `K` with `∀ i, 1 ≤ d i`, a projective point `q ∈ ℙ^{n-1+D}` lies in `commonRootLocus K d`
if and only if its homogeneous representative `q.rep` lies in the zero locus of
`multiDegResultantIdeal K d`. -/
theorem mem_commonRootLocus_iff_mem_zeroLocus_multiDegResultantIdeal
    (K : Type*) [Field K] [IsAlgClosed K] {n : ℕ} (d : Fin n → ℕ)
    (hd : ∀ i, 1 ≤ d i) (q : Projectivization K (MultiDegCoeffVar d → K)) :
    q ∈ commonRootLocus K d ↔
      ∀ P ∈ multiDegResultantIdeal K d, MvPolynomial.eval q.rep P = 0 := by
  rw [← exists_commonHomogRoot_iff_mem_zeroLocus_multiDegResultantIdeal K d hd q.rep]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p.rep 0, p.rep 1, ?_, fun i ↦ ?_⟩
    · by_contra! h0
      apply p.rep_ne_zero
      ext k
      fin_cases k <;> simp [h0.1, h0.2]
    · have hvec : ![p.rep 0, p.rep 1] = p.rep := by
        ext k; fin_cases k <;> rfl
      rw [hvec]
      exact hp i
  · rintro ⟨x, y, hxy, hroot⟩
    have hvec_ne : (![x, y] : Fin 2 → K) ≠ 0 := by
      intro h0
      rcases hxy with hx | hy
      · exact hx (by simpa using congrFun h0 0)
      · exact hy (by simpa using congrFun h0 1)
    refine ⟨Projectivization.mk K ![x, y] hvec_ne, ?_⟩
    rw [← Projectivization.mk_rep q, mem_incidenceLocus_iff]
    exact hroot

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **`Proposition 1` (`Section 2`, lines 107–130)**: over an algebraically closed field `K`, for
`2 ≤ n` and positive degrees `d_1, ..., d_n ≥ 1`, the locus `X_{d_1,...,d_n} ⊂ ℙ^{n-1+D}` is the
projective zero locus of the prime, homogeneous resultant ideal `multiDegResultantIdeal K d`, and
has projective Hilbert dimension `D = ∑ i, d i` and degree `D`. -/
theorem proposition1_multiDeg_variety
    (K : Type*) [Field K] [IsAlgClosed K] {n : ℕ} (hn : 2 ≤ n)
    (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) :
    (multiDegResultantIdeal K d).IsPrime ∧
    (multiDegResultantIdeal K d).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (MultiDegCoeffVar d) K) ∧
    commonRootLocus K d =
      { q | ∀ P ∈ multiDegResultantIdeal K d, MvPolynomial.eval q.rep P = 0 } ∧
    MvPolynomial.HasHilbertDimDeg (multiDegResultantIdeal K d) (degSum d) (degSum d) := by
  refine ⟨isPrime_multiDegResultantIdeal K d, isHomogeneous_multiDegResultantIdeal K d, ?_,
    hasHilbertDimDeg_multiDegResultantIdeal K hn d hd⟩
  ext q
  exact mem_commonRootLocus_iff_mem_zeroLocus_multiDegResultantIdeal K d hd q

/-- Concrete non-degenerate distinct-degree witness for `Proposition 1`: for `d = ![2, 3]` over
`ℚ`, `degSum d = 5` and `multiDegResultantIdeal ℚ ![2, 3]` has projective Hilbert dimension `5`
and degree `5`. -/
theorem hasHilbertDimDeg_multiDegResultantIdeal_two_three_witness :
    MvPolynomial.HasHilbertDimDeg (multiDegResultantIdeal ℚ (![2, 3] : Fin 2 → ℕ)) 5 5 := by
  have h := hasHilbertDimDeg_multiDegResultantIdeal ℚ (le_refl 2) (![2, 3] : Fin 2 → ℕ)
    (fun i ↦ by fin_cases i <;> decide)
  have hsum : degSum (![2, 3] : Fin 2 → ℕ) = 5 := by
    simp [degSum_def, Fin.sum_univ_two]
  rwa [hsum] at h

/-- **`Corollary 2` (`\label{cor:degdimdn}`, line 132) from `Proposition 1`**: specializing
`Proposition 1` to equal degrees `d_1 = ... = d_n = d` (`2 ≤ n`, `1 ≤ d`) yields projective
Hilbert dimension `n * d` and degree `n * d`. -/
theorem corollary2_of_proposition1
    (K : Type*) [Field K] {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    MvPolynomial.HasHilbertDimDeg
      (multiDegResultantIdeal K (fun _ : Fin n ↦ d)) (n * d) (n * d) := by
  have h := hasHilbertDimDeg_multiDegResultantIdeal K hn (fun _ : Fin n ↦ d) (fun _ ↦ hd)
  rwa [degSum_const] at h

end Proposition1

end Papers.arxiv_2306_02085
