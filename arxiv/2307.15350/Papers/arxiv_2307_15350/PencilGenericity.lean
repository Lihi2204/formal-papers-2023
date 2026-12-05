module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philip Kennerberg and Ernst C. Wit, "Optimal worst-risk minimization in structural equation models
with random coefficients", arXiv:2307.15350 (v1), https://arxiv.org/abs/2307.15350. Original paper
copyright (c) 2023 Philip Kennerberg and Ernst C. Wit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_15350/README.md. -/

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2307_15350.MatrixPencil

import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Generic Regularity of Affine Matrix Pencils and Quadratic Intersections

This file formalizes Lemmas 5, 6, and 7 and the algebraic-geometry Steps 3 and 4 of the Appendix
proof of Theorem 1 in Kennerberg and Wit (2023), *Optimal worst-risk minimization in structural
equation models with random coefficients* (`arXiv:2307.15350v1`).

## Main declarations

* `secularPairParam`, `diagonalPairParam` — explicit symmetric positive-definite pair witnesses
  establishing non-vanishing of the universal resultants and discriminants.
* `pencilNullSet`, `measurableSet_pencilNullSet`, `volume_pencilNullSet`,
  `generic_pencil_rank_and_row_decomp`, `generic_row_coeff_rational` — generic rank `p - 1` and
  nonzero rational row-combination coefficients at roots of `det M(λ) = 0`.
* `generic_pencil_inconsistent_on_det_zero` — generic inconsistency of `M(λ) β = C(λ)` at all
  roots of `det M(λ) = 0`.
* `generic_lagrangePoly_separable_and_coprime`, `lagrangePoly_natDegree_two_mul_witness` —
  generic degree `2p`, separability, and coprimality with `det M(λ)` for the cleared Lagrange
  polynomial `P̃(λ)`.
* `tendsto_row_decomp_coeffs` — continuity of the unique last-row decomposition coefficients
  under matrix convergence when the limit matrix has rank `p - 1`.

## Source correspondence

* Lemma 5 → `generic_pencil_rank_and_row_decomp`.
* Lemma 6 → `generic_row_coeff_rational`.
* Lemma 7 → `tendsto_row_decomp_coeffs`.
* Theorem 1 proof, Step 3 → `generic_pencil_inconsistent_on_det_zero`.
* Theorem 1 proof, Step 4 → `generic_lagrangePoly_separable_and_coprime`.

## Formalization Notes

* Section 4.2 states that `P̃(λ)` has degree `p - 1` (and uses `p - 1` in Rump's separation bound
  and bisection count), whereas `det(M(λ))^2 g(M(λ)^{-1} C(λ))` generically has degree `2p`,
  proved via `lagrangePoly_natDegree_two_mul_witness` and
  `generic_lagrangePoly_separable_and_coprime`.
-/

public section

namespace Papers.arxiv_2307_15350

open Filter MeasureTheory Polynomial
open scoped Topology Matrix

/-! ### Generic Null-Locus and Root-Alternation Helpers -/

private lemma iv_roots_of_alternating {P : ℝ[X]} {m s : ℕ} (hdeg : P.natDegree ≤ m)
    (pts : Fin (m + 1) → ℝ) (hpts : StrictMono pts)
    (halt : ∀ i : Fin (m + 1), 0 < (-1 : ℝ) ^ (i.val + s) * P.eval (pts i)) :
    P ≠ 0 ∧ P.natDegree = m ∧ P.Splits ∧ P.Separable ∧ P.discr ≠ 0 := by
  have hP0 : P ≠ 0 := fun h ↦ by have h0 := halt ⟨0, Nat.zero_lt_succ m⟩; simp [h] at h0
  have hroot : ∀ i : Fin m, ∃ r ∈ Set.Ioo (pts i.castSucc) (pts i.succ), P.eval r = 0 := by
    intro i
    let sg : ℝ := (-1 : ℝ) ^ (i.val + s + 1)
    let f : ℝ → ℝ := fun x ↦ sg * P.eval x
    have hfa : f (pts i.castSucc) < 0 := by
      have hsg : sg = -((-1 : ℝ) ^ (i.val + s)) := by simp [sg, pow_succ]
      simpa [f, hsg, neg_mul, Left.neg_neg_iff] using halt i.castSucc
    have hfb : 0 < f (pts i.succ) := by simpa [f, sg, add_right_comm] using halt i.succ
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Ioo (hpts i.castSucc_lt_succ).le
      (continuous_const.mul P.continuous).continuousOn ⟨hfa, hfb⟩
    exact ⟨r, hr_mem, (mul_eq_zero.mp hr_eq).resolve_left (pow_ne_zero _ (by norm_num))⟩
  choose r hr_mem hr_eval using hroot
  have hr_mono : StrictMono r := fun i j hij ↦
    (hr_mem i).2.trans_le ((hpts.monotone (show i.val + 1 ≤ j.val from hij)).trans
      (hr_mem j).1.le)
  have hcard_le : m ≤ P.roots.toFinset.card := by
    have hsub : Finset.univ.image r ⊆ P.roots.toFinset := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]; exact hr_eval i
    calc m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
      _ = (Finset.univ.image r).card := (Finset.card_image_of_injective _ hr_mono.injective).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
  have h1 := Multiset.toFinset_card_le P.roots; have h2 := Polynomial.card_roots' P
  have hnat : P.natDegree = m := by omega
  have hsplits : P.Splits := Polynomial.splits_iff_card_roots.mpr (by omega)
  have hsep : P.Separable := (Polynomial.nodup_roots_iff_of_splits hP0 hsplits).mp
    (Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega))
  exact ⟨hP0, hnat, hsplits, hsep, (Polynomial.discr_ne_zero_iff hP0).mpr hsep⟩

private lemma mv_coeff_ne_zero_of_witness {p m : ℕ}
    {P : (MvPolynomial (PairParamIdx p) ℝ)[X]} (hdeg : P.natDegree ≤ m)
    {θ₀ : PairParam p} (hw : (P.map (MvPolynomial.eval θ₀)).natDegree = m)
    (h0 : P.map (MvPolynomial.eval θ₀) ≠ 0) : P.coeff m ≠ 0 ∧ P.natDegree = m := by
  have hcoeff_eval : MvPolynomial.eval θ₀ (P.coeff m) ≠ 0 := by
    rw [← Polynomial.coeff_map, ← hw]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
  have hcoeff : P.coeff m ≠ 0 := fun h ↦ hcoeff_eval (by simp [h])
  exact ⟨hcoeff, le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero hcoeff)⟩

private lemma resultant_ne_zero_of_splits_witness {p : ℕ}
    {P Q : (MvPolynomial (PairParamIdx p) ℝ)[X]} {θ₀ : PairParam p}
    (hPdeg : (P.map (MvPolynomial.eval θ₀)).natDegree = P.natDegree)
    (hQdeg : (Q.map (MvPolynomial.eval θ₀)).natDegree ≤ Q.natDegree)
    (hPsplits : (P.map (MvPolynomial.eval θ₀)).Splits) (hP0 : P.map (MvPolynomial.eval θ₀) ≠ 0)
    (hdisj : ∀ lam : ℝ, (P.map (MvPolynomial.eval θ₀)).eval lam = 0 →
      (Q.map (MvPolynomial.eval θ₀)).eval lam ≠ 0) : P.resultant Q ≠ 0 := by
  intro hres
  have heval : MvPolynomial.eval θ₀ (P.resultant Q P.natDegree Q.natDegree) = 0 := by
    change MvPolynomial.eval θ₀ (P.resultant Q) = 0; simp [hres]
  rw [← Polynomial.resultant_map_map, ← hPdeg,
    Polynomial.resultant_eq_prod_eval _ _ Q.natDegree hQdeg hPsplits] at heval
  rcases mul_eq_zero.mp heval with hlead | hprod
  · exact (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hP0)) hlead
  · rw [Multiset.prod_eq_zero_iff] at hprod
    rcases Multiset.mem_map.mp hprod with ⟨r, hr_mem, hr_eval⟩
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def] at hr_mem; exact hdisj r hr_mem hr_eval

private lemma discr_ne_zero_of_witness {p : ℕ}
    {P : (MvPolynomial (PairParamIdx p) ℝ)[X]} {θ₀ : PairParam p}
    (hPdeg : (P.map (MvPolynomial.eval θ₀)).natDegree = P.natDegree)
    (hPsep : (P.map (MvPolynomial.eval θ₀)).Separable)
    (hP0 : P.map (MvPolynomial.eval θ₀) ≠ 0) : P.discr ≠ 0 := by
  intro hdisc
  have heval : MvPolynomial.eval θ₀ P.discr = 0 := by simp [hdisc]
  rw [← Polynomial.discr_map_of_natDegree_eq (MvPolynomial.eval θ₀) hPdeg] at heval
  exact ((Polynomial.discr_ne_zero_iff hP0).mpr hPsep) heval

private lemma isCoprime_of_resultant_eval_ne_zero {p : ℕ}
    {P Q : (MvPolynomial (PairParamIdx p) ℝ)[X]} {θ : PairParam p}
    (hlc : MvPolynomial.eval θ (P.coeff P.natDegree) ≠ 0)
    (hres : MvPolynomial.eval θ (P.resultant Q) ≠ 0) :
    IsCoprime (P.map (MvPolynomial.eval θ)) (Q.map (MvPolynomial.eval θ)) := by
  let Pθ := P.map (MvPolynomial.eval θ); let Qθ := Q.map (MvPolynomial.eval θ)
  have hPθ_deg : Pθ.natDegree = P.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc
  have hPθ0 : Pθ ≠ 0 := fun h0 ↦ by
    apply hlc; rw [← Polynomial.coeff_map]; change Pθ.coeff P.natDegree = 0; simp [h0]
  have hresθ : Pθ.resultant Qθ Pθ.natDegree Q.natDegree ≠ 0 := by
    rw [hPθ_deg]
    change (P.map (MvPolynomial.eval θ)).resultant (Q.map (MvPolynomial.eval θ))
      P.natDegree Q.natDegree ≠ 0
    rw [Polynomial.resultant_map_map]; exact hres
  have hadd : Pθ.resultant Qθ Pθ.natDegree Q.natDegree =
      Pθ.coeff Pθ.natDegree ^ (Q.natDegree - Qθ.natDegree) * Pθ.resultant Qθ := by
    have hle : Qθ.natDegree ≤ Q.natDegree := Polynomial.natDegree_map_le
    conv_lhs => rw [(Nat.add_sub_cancel' hle).symm]
    exact Polynomial.resultant_add_right_deg Pθ Qθ Pθ.natDegree Qθ.natDegree
      (Q.natDegree - Qθ.natDegree) le_rfl
  rw [hadd] at hresθ
  by_contra hnc
  exact (right_ne_zero_of_mul hresθ) (Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hPθ0, hnc⟩)

private lemma eval_ne_zero_of_isCoprime {P Q : ℝ[X]} (hc : IsCoprime P Q) {lam : ℝ}
    (hP : P.eval lam = 0) : Q.eval lam ≠ 0 := by
  intro hQ; rcases hc with ⟨a, b, hab⟩
  have h1 := congrArg (Polynomial.eval lam) hab; simp [hP, hQ] at h1

/-! ### Secular Witness and Lemmas 5, 6, Step 3 -/

private lemma det_diagonal_add_vecMulVec_one_aux {n : Type*} [Fintype n] [DecidableEq n] :
    (Matrix.diagonal (fun i : n ↦ (MvPolynomial.X i : MvPolynomial n ℤ)) +
      Matrix.vecMulVec 1 1).det =
    (∏ i : n, MvPolynomial.X i) +
      ∑ i : n, ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j := by
  let R := MvPolynomial n ℤ; let K := FractionRing R; let ι : R →+* K := algebraMap R K
  apply IsFractionRing.injective R K; rw [RingHom.map_det, RingHom.mapMatrix_apply]
  let x : n → K := fun i ↦ ι (MvPolynomial.X i)
  have hx : ∀ i, x i ≠ 0 := fun i ↦
    (map_ne_zero_iff ι (IsFractionRing.injective R K)).mpr (MvPolynomial.X_ne_zero i)
  have hmat : ((Matrix.diagonal (fun i ↦ (MvPolynomial.X i : R)) +
      Matrix.vecMulVec 1 1).map ι) =
      Matrix.diagonal x * (1 - Matrix.vecMulVec (fun i ↦ -(x i)⁻¹) 1) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal_mul, x, mul_add, mul_inv_cancel₀ (hx i), add_comm]
    · simp [hij, Matrix.diagonal_mul, x, mul_inv_cancel₀ (hx i)]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, TauCeti.det_one_sub_vecMulVec]
  simp only [dotProduct, Pi.one_apply, one_mul, Finset.sum_neg_distrib, sub_neg_eq_add,
    mul_add, mul_one, Finset.mul_sum, map_add, map_sum, map_prod]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc, mul_inv_cancel₀ (hx i), mul_one]

private lemma det_diagonal_add_vecMulVec_one {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (δ : n → R) :
    (Matrix.diagonal δ + Matrix.vecMulVec 1 1).det =
      (∏ i : n, δ i) + ∑ i : n, ∏ j ∈ Finset.univ.erase i, δ j := by
  let φ : MvPolynomial n ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) δ
  have h := congrArg φ (det_diagonal_add_vecMulVec_one_aux (n := n))
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at h
  have hmat : ((Matrix.diagonal (fun i : n ↦ (MvPolynomial.X i : MvPolynomial n ℤ)) +
      Matrix.vecMulVec 1 1).map φ) = Matrix.diagonal δ + Matrix.vecMulVec 1 1 := by
    ext i j; by_cases hij : i = j <;> simp [φ, hij]
  rw [hmat] at h; simpa [φ] using h

/-- Secular pair parameter witness for `p ≥ 1`: `A_sec = diag(u + 2) + 1 1ᵀ`, `B_sec = A_sec - 1`,
`b₁ = b₂ = e₀`, `c₁ = 1`, `c₂ = 2`. -/
def secularPairParam (p : ℕ) (hp : 0 < p) : PairParam p :=
  let A : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.diagonal (fun u : Fin p ↦ (u : ℝ) + 2) + Matrix.vecMulVec 1 1
  let b : Fin p → ℝ := Pi.single ⟨0, hp⟩ 1
  pairParamOf (envParamOf A b 1) (envParamOf (A - 1) b 2)

/-- Unfolding equation for `secularPairParam`. -/
theorem secularPairParam_def (p : ℕ) (hp : 0 < p) :
    secularPairParam p hp =
      pairParamOf
        (envParamOf (Matrix.diagonal (fun u : Fin p ↦ (u : ℝ) + 2) + Matrix.vecMulVec 1 1)
          (Pi.single ⟨0, hp⟩ 1) 1)
        (envParamOf (Matrix.diagonal (fun u : Fin p ↦ (u : ℝ) + 2) + Matrix.vecMulVec 1 1 - 1)
          (Pi.single ⟨0, hp⟩ 1) 2) := (rfl)

private lemma secular_isSymm (p : ℕ) :
    (Matrix.diagonal (fun u : Fin p ↦ (u : ℝ) + 2) + Matrix.vecMulVec 1 1).IsSymm :=
  (Matrix.isSymm_diagonal _).add (by ext i j; simp [Matrix.vecMulVec_apply])

private lemma affineCovMatrixAt_secularPairParam (p : ℕ) (hp : 0 < p) (lam : ℝ) :
    affineCovMatrixAt (secularPairParam p hp) lam =
      Matrix.diagonal (fun u : Fin p ↦ (u : ℝ) + 2 - lam) + Matrix.vecMulVec 1 1 := by
  have hA := secular_isSymm p
  rw [secularPairParam_def, affineCovMatrixAt_pairParamOf hA (hA.sub Matrix.isSymm_one)]
  ext i j; by_cases hij : i = j
  · simp [hij]; ring
  · simp [hij]

private lemma neg_one_pow_sq (k : ℕ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

private lemma secular_det_roots_and_separable (p : ℕ) (hp : 0 < p) :
    detPencilAt (secularPairParam p hp) ≠ 0 ∧ (detPencilAt (secularPairParam p hp)).natDegree = p ∧
    (detPencilAt (secularPairParam p hp)).Splits ∧ (detPencilAt (secularPairParam p hp)).Separable ∧
    (detPencilAt (secularPairParam p hp)).discr ≠ 0 := by
  let P := detPencilAt (secularPairParam p hp)
  let pts : Fin (p + 1) → ℝ := fun m ↦ if m.val < p then (m.val : ℝ) + 2 else 2 * (p : ℝ) + 3
  have hpts : StrictMono pts := fun i j hij ↦ by
    dsimp [pts]; split_ifs with h₁ h₂ h₂
    · exact_mod_cast (by omega : i.val + 2 < j.val + 2)
    · have hi1 : (i.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h₁
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    · omega
    · omega
  have hformula (lam : ℝ) : P.eval lam = (∏ j : Fin p, ((j : ℝ) + 2 - lam)) +
      ∑ j : Fin p, ∏ k ∈ Finset.univ.erase j, ((k : ℝ) + 2 - lam) := by
    rw [eval_detPencilAt, affineCovMatrixAt_secularPairParam, det_diagonal_add_vecMulVec_one]
  have halt : ∀ m : Fin (p + 1), 0 < (-1 : ℝ) ^ (m.val + 0) * P.eval (pts m) := by
    intro m; rw [add_zero, hformula]
    by_cases hm : m.val < p
    · rw [show pts m = (m.val : ℝ) + 2 by simp [pts, hm]]
      let m' : Fin p := ⟨m.val, hm⟩
      have hprod0 : (∏ j : Fin p, ((j : ℝ) + 2 - ((m.val : ℝ) + 2))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ m') (by simp [m'])
      have hsum : (∑ j : Fin p,
            ∏ k ∈ Finset.univ.erase j, ((k : ℝ) + 2 - ((m.val : ℝ) + 2))) =
          ∏ k ∈ Finset.univ.erase m', ((k : ℝ) - m') := by
        rw [Finset.sum_eq_single m']
        · exact Finset.prod_congr rfl fun k _ ↦ by ring
        · intro j _ hj
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩)
            (by simp [m'])
        · intro hmem; exact absurd (Finset.mem_univ m') hmem
      have hsplit : Finset.univ.erase m' = Finset.Iio m' ∪ Finset.Ioi m' := by
        ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
      have hdisj : Disjoint (Finset.Iio m') (Finset.Ioi m') :=
        Finset.disjoint_left.mpr fun k h1 h2 ↦ (Finset.mem_Iio.mp h1).not_gt (Finset.mem_Ioi.mp h2)
      have hlt : ∏ k ∈ Finset.Iio m', ((k : ℝ) - m') =
          (-1 : ℝ) ^ m.val * ∏ k ∈ Finset.Iio m', ((m' : ℝ) - k) := by
        have hneg (k : Fin p) : ((k : ℝ) - m') = (-1) * ((m' : ℝ) - k) := by ring
        rw [Finset.prod_congr rfl fun k _ ↦ hneg k, Finset.prod_mul_distrib, Finset.prod_const,
          Fin.card_Iio]
      rw [hprod0, zero_add, hsum, hsplit, Finset.prod_union hdisj, hlt]
      have hsq : (-1 : ℝ) ^ m.val * (((-1 : ℝ) ^ m.val * ∏ k ∈ Finset.Iio m', ((m' : ℝ) - k)) *
          ∏ k ∈ Finset.Ioi m', ((k : ℝ) - m')) =
          (∏ k ∈ Finset.Iio m', ((m' : ℝ) - k)) * (∏ k ∈ Finset.Ioi m', ((k : ℝ) - m')) := by
        calc _ = ((-1 : ℝ) ^ m.val) ^ 2 * ((∏ k ∈ Finset.Iio m', ((m' : ℝ) - k)) *
              ∏ k ∈ Finset.Ioi m', ((k : ℝ) - m')) := by ring
          _ = _ := by rw [neg_one_pow_sq, one_mul]
      rw [hsq]; exact mul_pos
        (Finset.prod_pos fun k hk ↦
          sub_pos.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hk))))
        (Finset.prod_pos fun k hk ↦
          sub_pos.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp (Finset.mem_Ioi.mp hk))))
    · have hm_eq : m.val = p := by omega
      rw [show pts m = 2 * (p : ℝ) + 3 by simp [pts, hm], hm_eq]
      let t : Fin p → ℝ := fun k ↦ (2 * (p : ℝ) + 3) - ((k : ℝ) + 2)
      have ht_ge (k : Fin p) : (p : ℝ) + 2 ≤ t k := by
        have hk : (k.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast k.isLt
        dsimp [t]; linarith
      have ht_pos (k : Fin p) : 0 < t k := lt_of_lt_of_le (by positivity) (ht_ge k)
      have hfac1 (k : Fin p) : ((k : ℝ) + 2 - (2 * (p : ℝ) + 3)) = (-1 : ℝ) * t k := by
        dsimp [t]; ring
      have hprod : (∏ k : Fin p, ((k : ℝ) + 2 - (2 * (p : ℝ) + 3))) =
          (-1 : ℝ) ^ p * ∏ k : Fin p, t k := by
        simp_rw [hfac1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      have hsum : (∑ j : Fin p,
            ∏ k ∈ Finset.univ.erase j, ((k : ℝ) + 2 - (2 * (p : ℝ) + 3))) =
          (-1 : ℝ) ^ (p - 1) * (∏ k : Fin p, t k) * ∑ j : Fin p, (t j)⁻¹ := by
        have hterm (j : Fin p) :
            (∏ k ∈ Finset.univ.erase j, ((k : ℝ) + 2 - (2 * (p : ℝ) + 3))) =
              (-1 : ℝ) ^ (p - 1) * (∏ k : Fin p, t k) * (t j)⁻¹ := by
          simp_rw [hfac1, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
          rw [mul_assoc, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
            mul_assoc _ (t j), mul_inv_cancel₀ (ht_pos j).ne', mul_one]
        simp_rw [hterm, ← Finset.mul_sum]
      have hsum_lt : ∑ j : Fin p, (t j)⁻¹ < 1 := by
        calc ∑ j : Fin p, (t j)⁻¹ ≤ ∑ _j : Fin p, ((p : ℝ) + 2)⁻¹ :=
              Finset.sum_le_sum fun j _ ↦ inv_anti₀ (by positivity) (ht_ge j)
          _ = (p : ℝ) / ((p : ℝ) + 2) := by
            simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
          _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have hp_eq : (-1 : ℝ) ^ p = -((-1 : ℝ) ^ (p - 1)) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'; simp [pow_succ]
      have hcross : (-1 : ℝ) ^ p * (-1 : ℝ) ^ (p - 1) = -1 := by
        rw [hp_eq, neg_mul, ← sq, neg_one_pow_sq]
      rw [hprod, hsum]
      have hsq : (-1 : ℝ) ^ p * ((-1 : ℝ) ^ p * (∏ k : Fin p, t k) +
          (-1 : ℝ) ^ (p - 1) * (∏ k : Fin p, t k) * ∑ j : Fin p, (t j)⁻¹) =
          (∏ k : Fin p, t k) * (1 - ∑ j : Fin p, (t j)⁻¹) := by
        calc _ = ((-1 : ℝ) ^ p) ^ 2 * (∏ k : Fin p, t k) +
              ((-1 : ℝ) ^ p * (-1 : ℝ) ^ (p - 1)) * (∏ k : Fin p, t k) *
                ∑ j : Fin p, (t j)⁻¹ := by ring
          _ = _ := by rw [neg_one_pow_sq, hcross]; ring
      rw [hsq]; exact mul_pos (Finset.prod_pos fun k _ ↦ ht_pos k) (sub_pos.mpr hsum_lt)
  exact iv_roots_of_alternating (s := 0) (natDegree_detPencilAt_le _) pts hpts halt

private lemma secular_adjugate_ne_zero_at_root {p : ℕ} (hp : 0 < p) {lam : ℝ}
    (hdet : (detPencilAt (secularPairParam p hp)).eval lam = 0) (u w : Fin p) :
    (affineCovMatrixAt (secularPairParam p hp) lam).adjugate u w ≠ 0 := by
  let δ : Fin p → ℝ := fun k ↦ (k : ℝ) + 2 - lam
  let M : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal δ + Matrix.vecMulVec 1 1
  have hM : affineCovMatrixAt (secularPairParam p hp) lam = M :=
    affineCovMatrixAt_secularPairParam p hp lam
  rw [eval_detPencilAt, hM] at hdet; have hMdet := hdet
  rw [det_diagonal_add_vecMulVec_one] at hdet
  have hδ : ∀ k : Fin p, δ k ≠ 0 := fun k hk ↦ by
    have hprod0 : (∏ j : Fin p, δ j) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hk
    have hsum : (∑ j : Fin p, ∏ l ∈ Finset.univ.erase j, δ l) =
        ∏ l ∈ Finset.univ.erase k, δ l := by
      rw [Finset.sum_eq_single k]
      · intro j _ hj
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩) hk
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
    rw [hprod0, zero_add, hsum, Finset.prod_eq_zero_iff] at hdet
    rcases hdet with ⟨l, hl_mem, hl_zero⟩
    have hne : (l : ℝ) ≠ k := by exact_mod_cast Fin.val_ne_of_ne (Finset.mem_erase.mp hl_mem).1
    dsimp [δ] at hk hl_zero; exact hne (by linarith)
  have hrec : 1 + ∑ k : Fin p, (δ k)⁻¹ = 0 := by
    have hfac : (∏ k : Fin p, δ k) * (1 + ∑ k : Fin p, (δ k)⁻¹) = 0 := by
      rw [mul_add, mul_one, Finset.mul_sum]; convert hdet using 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), mul_assoc, mul_inv_cancel₀ (hδ k),
        mul_one]
    exact (mul_eq_zero.mp hfac).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hδ k)
  have hdiag_ne : M.adjugate w w ≠ 0 := by
    let e := Equiv.sumCompl (· = w)
    let B : Matrix {a // a ≠ w} {a // a ≠ w} ℝ :=
      Matrix.diagonal (fun a ↦ δ a.1) + Matrix.vecMulVec 1 1
    have hblk : (M.updateRow w (Pi.single w 1)).submatrix e e =
        Matrix.fromBlocks 1 0 (M.submatrix (↑) (↑)) B := by
      ext (⟨x, rfl⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩)
      · simp [e, M, B, Matrix.updateRow_apply, hy.symm]
      · simp [e, M, B, Matrix.updateRow_apply, hy]
      · simp [e, M, B, Matrix.updateRow_apply, hx]
      · simp only [e, M, B, Matrix.submatrix_apply, Equiv.sumCompl_apply_inr,
          Matrix.updateRow_ne hx, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
          Matrix.vecMulVec_apply, Pi.one_apply, mul_one]
        congr 1; by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy, Subtype.ext_iff]
    rw [Matrix.adjugate_apply, ← Matrix.det_submatrix_equiv_self e, hblk,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, det_diagonal_add_vecMulVec_one]
    have hsum_sub : (∑ a : {a // a ≠ w}, (δ a.1)⁻¹) = ∑ a ∈ Finset.univ.erase w, (δ a)⁻¹ := by
      rw [← Finset.sum_subtype (Finset.univ.erase w) (fun _ ↦ by simp) (fun a ↦ (δ a)⁻¹)]
    have hrec_sub : 1 + ∑ a : {a // a ≠ w}, (δ a.1)⁻¹ = -(δ w)⁻¹ := by
      rw [hsum_sub, ← Finset.add_sum_erase _ _ (Finset.mem_univ w)] at *; linarith
    have hfac : (∏ a : {a // a ≠ w}, δ a.1) +
          ∑ a : {a // a ≠ w}, ∏ b ∈ Finset.univ.erase a, δ b.1 =
        (∏ a : {a // a ≠ w}, δ a.1) * (1 + ∑ a : {a // a ≠ w}, (δ a.1)⁻¹) := by
      rw [mul_add, mul_one, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a), mul_assoc, mul_inv_cancel₀ (hδ a.1),
        mul_one]
    rw [hfac, hrec_sub]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hδ a.1)
      (neg_ne_zero.mpr (inv_ne_zero (hδ w)))
  have hmul : M * M.adjugate = 0 := by rw [Matrix.mul_adjugate, hMdet, zero_smul]
  have hrow (i : Fin p) : δ i * M.adjugate i w + ∑ j : Fin p, M.adjugate j w = 0 := by
    have hi : (M * M.adjugate) i w = 0 := by rw [hmul]; rfl
    rw [Matrix.mul_apply] at hi
    simpa [M, Matrix.diagonal_apply, Matrix.vecMulVec_apply, add_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq'] using hi
  have hS : ∑ j : Fin p, M.adjugate j w ≠ 0 := fun hS0 ↦
    (mul_eq_zero.mp (by simpa [hS0] using hrow w)).elim (hδ w) hdiag_ne
  rw [hM]; intro huw0; have hu0 := hrow u; rw [huw0, mul_zero, zero_add] at hu0; exact hS hu0

private lemma rank_and_row_decomp_of_adjugate_row {p : ℕ} (hp : 0 < p)
    {M : Matrix (Fin p) (Fin p) ℝ} (hdet : M.det = 0)
    (hden : M.adjugate ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
      ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ ≠ 0)
    (hnum : ∀ u : Fin (p - 1), M.adjugate ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
      ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le p 1)⟩ ≠ 0) :
    M.rank = p - 1 ∧
    (∃! s : Fin (p - 1) → ℝ, M ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ =
      ∑ u : Fin (p - 1), s u • M ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le p 1)⟩) ∧
    (∀ s : Fin (p - 1) → ℝ, M ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ =
      ∑ u : Fin (p - 1), s u • M ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le p 1)⟩ →
      ∀ u, s u = (-M.adjugate ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
        ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le p 1)⟩) /
        M.adjugate ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ ∧
        s u ≠ 0) := by
  let lastIdx : Fin p := ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
  change M.adjugate lastIdx lastIdx ≠ 0 at hden
  let emb : Fin (p - 1) ↪ Fin p :=
    ⟨fun u ↦ ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le p 1)⟩,
      fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let e : Fin (p - 1).succ ≃ Fin p := finCongr (by omega : p - 1 + 1 = p)
  have hsub_det : (M.submatrix emb emb).det = M.adjugate lastIdx lastIdx := by
    let M' := M.reindex e.symm e.symm
    have hadj := Matrix.adjugate_fin_succ_eq_det_submatrix M' (Fin.last (p - 1)) (Fin.last (p - 1))
    have hpow : (-1 : ℝ) ^ ((Fin.last (p - 1) : ℕ) + (Fin.last (p - 1) : ℕ)) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hpow, one_mul] at hadj
    have hM'adj :
        M'.adjugate (Fin.last (p - 1)) (Fin.last (p - 1)) = M.adjugate lastIdx lastIdx := by
      rw [Matrix.adjugate_reindex, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      rfl
    have hsub : M'.submatrix (Fin.last (p - 1)).succAbove (Fin.last (p - 1)).succAbove =
        M.submatrix emb emb := by
      ext i j; simp only [M', Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Fin.succAbove_last]; rfl
    rw [← hM'adj, hadj, hsub]
  have hsub_ne : (M.submatrix emb emb).det ≠ 0 := by rw [hsub_det]; exact hden
  have hrank_ge : p - 1 ≤ M.rank :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨emb, emb, hsub_ne⟩
  have hrank_lt : M.rank < p := lt_of_le_of_ne (Matrix.rank_le_width M) fun hfull ↦ by
    have hinj : Function.Injective M.mulVec := by
      rw [← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_fin]; exact hfull
    exact ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero
      hdet
  have hli_rows : LinearIndependent ℝ (fun u : Fin (p - 1) ↦ M (emb u)) :=
    LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ emb)
      (by convert Matrix.linearIndependent_rows_of_det_ne_zero hsub_ne using 1; ext u j; rfl)
  let s₀ : Fin (p - 1) → ℝ := fun u ↦ (-M.adjugate lastIdx (emb u)) / M.adjugate lastIdx lastIdx
  have hs₀_eq : M lastIdx = ∑ u : Fin (p - 1), s₀ u • M (emb u) := by
    have hadj_mul := Matrix.adjugate_mul M; rw [hdet, zero_smul] at hadj_mul
    ext j
    have hj : (M.adjugate * M) lastIdx j = 0 := by rw [hadj_mul]; rfl
    rw [Matrix.mul_apply] at hj
    have hsum_split : ∑ i : Fin p, M.adjugate lastIdx i * M i j =
        M.adjugate lastIdx lastIdx * M lastIdx j +
          ∑ u : Fin (p - 1), M.adjugate lastIdx (emb u) * M (emb u) j := by
      rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
      rfl
    rw [hsum_split] at hj
    have hj' : M.adjugate lastIdx lastIdx * M lastIdx j =
        ∑ u : Fin (p - 1), (-M.adjugate lastIdx (emb u)) * M (emb u) j := by
      simp_rw [neg_mul, Finset.sum_neg_distrib]; exact eq_neg_of_add_eq_zero_left hj
    rw [show (∑ u : Fin (p - 1), s₀ u • M (emb u)) j =
        ∑ u : Fin (p - 1), s₀ u * M (emb u) j by simp]
    apply mul_left_cancel₀ hden; rw [hj', Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; dsimp [s₀]; field_simp
  have hs_uniq (s : Fin (p - 1) → ℝ)
      (hs : M lastIdx = ∑ u : Fin (p - 1), s u • M (emb u)) : s = s₀ := by
    have hzero : ∑ u : Fin (p - 1), (s u - s₀ u) • M (emb u) = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hs, ← hs₀_eq, sub_self]
    funext u
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli_rows (fun u ↦ s u - s₀ u) hzero u)
  refine ⟨by omega, ⟨s₀, hs₀_eq, hs_uniq⟩, fun s hs u ↦ ?_⟩
  rcases hs_uniq s hs with rfl
  exact ⟨rfl, div_ne_zero (neg_ne_zero.mpr (hnum u)) hden⟩

/-- The Lebesgue-null exceptional set in `PairParam p` (`p ≥ 1`) for Lemmas 5 and 6. -/
noncomputable def pencilNullSet (p : ℕ) (hp : 0 < p) : Set (PairParam p) :=
  {θ | MvPolynomial.eval θ ((detPencilPoly p).coeff p) = 0} ∪
  {θ | MvPolynomial.eval θ (detPencilPoly p).discr = 0} ∪
  {θ | MvPolynomial.eval θ ((detPencilPoly p).resultant (rowCoeffDen p hp)) = 0} ∪
  ⋃ u : Fin (p - 1),
    {θ | MvPolynomial.eval θ ((detPencilPoly p).resultant (rowCoeffNum p hp u)) = 0}

/-- Unfolding equation for `pencilNullSet`. -/
theorem pencilNullSet_def (p : ℕ) (hp : 0 < p) :
    pencilNullSet p hp =
      {θ | MvPolynomial.eval θ ((detPencilPoly p).coeff p) = 0} ∪
      {θ | MvPolynomial.eval θ (detPencilPoly p).discr = 0} ∪
      {θ | MvPolynomial.eval θ ((detPencilPoly p).resultant (rowCoeffDen p hp)) = 0} ∪
      ⋃ u : Fin (p - 1),
        {θ | MvPolynomial.eval θ ((detPencilPoly p).resultant (rowCoeffNum p hp u)) = 0} := (rfl)

/-- `pencilNullSet` is measurable. -/
theorem measurableSet_pencilNullSet (p : ℕ) (hp : 0 < p) : MeasurableSet (pencilNullSet p hp) := by
  rw [pencilNullSet_def]
  exact (((MvPolynomial.measurableSet_setOfPred_eval_eq_zero _).union
    (MvPolynomial.measurableSet_setOfPred_eval_eq_zero _)).union
    (MvPolynomial.measurableSet_setOfPred_eval_eq_zero _)).union
    (MeasurableSet.iUnion fun _ ↦ MvPolynomial.measurableSet_setOfPred_eval_eq_zero _)

/-- `pencilNullSet` has Lebesgue measure zero. -/
theorem volume_pencilNullSet (p : ℕ) (hp : 0 < p) : volume (pencilNullSet p hp) = 0 := by
  let θ₀ := secularPairParam p hp
  obtain ⟨hP0, hPdeg, hPsplits, hPsep, _⟩ := secular_det_roots_and_separable p hp
  rw [detPencilAt_def] at hP0 hPdeg hPsplits hPsep
  have hcw := mv_coeff_ne_zero_of_witness (natDegree_detPencilPoly_le p) hPdeg hP0
  have hPdeg' : ((detPencilPoly p).map (MvPolynomial.eval θ₀)).natDegree =
      (detPencilPoly p).natDegree := hPdeg.trans hcw.2.symm
  have hdiscr_ne : (detPencilPoly p).discr ≠ 0 := discr_ne_zero_of_witness hPdeg' hPsep hP0
  have hden_ne : (detPencilPoly p).resultant (rowCoeffDen p hp) ≠ 0 := by
    refine resultant_ne_zero_of_splits_witness hPdeg' Polynomial.natDegree_map_le hPsplits hP0
      fun lam hlam ↦ ?_
    rw [← detPencilAt_def] at hlam
    rw [← rowCoeffDenAt_def, eval_rowCoeffDenAt]; exact secular_adjugate_ne_zero_at_root hp hlam _ _
  have hnum_ne (u : Fin (p - 1)) : (detPencilPoly p).resultant (rowCoeffNum p hp u) ≠ 0 := by
    refine resultant_ne_zero_of_splits_witness hPdeg' Polynomial.natDegree_map_le hPsplits hP0
      fun lam hlam ↦ ?_
    rw [← detPencilAt_def] at hlam
    rw [← rowCoeffNumAt_def, eval_rowCoeffNumAt]
    exact neg_ne_zero.mpr (secular_adjugate_ne_zero_at_root hp hlam _ _)
  rw [pencilNullSet_def]
  exact measure_union_null (measure_union_null (measure_union_null
    (MvPolynomial.volume_setOfPred_eval_eq_zero _ hcw.1)
    (MvPolynomial.volume_setOfPred_eval_eq_zero _ hdiscr_ne))
    (MvPolynomial.volume_setOfPred_eval_eq_zero _ hden_ne))
    (measure_iUnion_null fun u ↦ MvPolynomial.volume_setOfPred_eval_eq_zero _ (hnum_ne u))

private lemma pencil_adjugate_ne_zero_of_notMem {p : ℕ} (hp : 0 < p) {θ : PairParam p}
    (hθ : θ ∉ pencilNullSet p hp) :
    (detPencilAt θ).natDegree = p ∧ (detPencilAt θ).Separable ∧
    ∀ lam : ℝ, (affineCovMatrixAt θ lam).det = 0 →
      (rowCoeffDenAt θ hp).eval lam ≠ 0 ∧
      (∀ u : Fin (p - 1), (rowCoeffNumAt θ hp u).eval lam ≠ 0) ∧
      (affineCovMatrixAt θ lam).adjugate ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
        ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ ≠ 0 ∧
      (∀ u : Fin (p - 1), (affineCovMatrixAt θ lam).adjugate
        ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
        ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le p 1)⟩ ≠ 0) := by
  obtain ⟨hP0, hPdeg_w, _, _, _⟩ := secular_det_roots_and_separable p hp
  rw [detPencilAt_def] at hP0 hPdeg_w
  have hcw := mv_coeff_ne_zero_of_witness (natDegree_detPencilPoly_le p) hPdeg_w hP0
  rw [pencilNullSet_def] at hθ
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hθ
  rcases hθ with ⟨⟨⟨hcθ, hdθ⟩, hdenθ⟩, hnumθ⟩
  have hdegθ : (detPencilAt θ).natDegree = p := by
    refine le_antisymm (natDegree_detPencilAt_le θ) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [detPencilAt_def, Polynomial.coeff_map]; exact hcθ
  have hlc : MvPolynomial.eval θ ((detPencilPoly p).coeff (detPencilPoly p).natDegree) ≠ 0 := by
    rw [hcw.2]; exact hcθ
  have hsepθ : (detPencilAt θ).Separable := by
    rw [detPencilAt_def, Polynomial.separable_map_iff_map_discr_ne_zero _ _ hlc]; exact hdθ
  refine ⟨hdegθ, hsepθ, fun lam hdet ↦ ?_⟩
  have hlam : ((detPencilPoly p).map (MvPolynomial.eval θ)).eval lam = 0 := by
    rw [← detPencilAt_def, eval_detPencilAt]; exact hdet
  have hden_ne : (rowCoeffDenAt θ hp).eval lam ≠ 0 := by
    rw [rowCoeffDenAt_def]
    exact eval_ne_zero_of_isCoprime (isCoprime_of_resultant_eval_ne_zero hlc hdenθ) hlam
  have hnum_ne (u : Fin (p - 1)) : (rowCoeffNumAt θ hp u).eval lam ≠ 0 := by
    rw [rowCoeffNumAt_def]
    exact eval_ne_zero_of_isCoprime (isCoprime_of_resultant_eval_ne_zero hlc (hnumθ u)) hlam
  have hden_adj : (affineCovMatrixAt θ lam).adjugate
      ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ ≠ 0 := by
    rwa [← eval_rowCoeffDenAt θ hp lam]
  have hnum_adj (u : Fin (p - 1)) : (affineCovMatrixAt θ lam).adjugate
      ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
      ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le p 1)⟩ ≠ 0 := by
    have h := hnum_ne u; rw [eval_rowCoeffNumAt] at h; exact neg_ne_zero.mp h
  exact ⟨hden_ne, hnum_ne, hden_adj, hnum_adj⟩

/-- **Lemma 5**: Outside `pencilNullSet p hp` (measurable, measure zero),
`det M(λ)` has degree `p` and is separable, and at every real root `λ` of `det M(λ) = 0`,
`rank M(λ) = p - 1` and the last row of `M(λ)` admits a unique decomposition in the first `p - 1`
rows, with all coefficients nonzero. -/
theorem generic_pencil_rank_and_row_decomp {p : ℕ} (hp : 0 < p) {θ : PairParam p}
    (hθ : θ ∉ pencilNullSet p hp) :
    (detPencilAt θ).natDegree = p ∧ (detPencilAt θ).Separable ∧
    ∀ lam : ℝ, (affineCovMatrixAt θ lam).det = 0 →
      (affineCovMatrixAt θ lam).rank = p - 1 ∧
      (∃! s : Fin (p - 1) → ℝ, affineCovMatrixAt θ lam ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ =
        ∑ u : Fin (p - 1), s u • affineCovMatrixAt θ lam
          ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le p 1)⟩) ∧
      (∀ s : Fin (p - 1) → ℝ, affineCovMatrixAt θ lam ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ =
        ∑ u : Fin (p - 1), s u • affineCovMatrixAt θ lam
          ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le p 1)⟩ → ∀ u, s u ≠ 0) := by
  obtain ⟨hdegθ, hsepθ, hroot⟩ := pencil_adjugate_ne_zero_of_notMem hp hθ
  refine ⟨hdegθ, hsepθ, fun lam hdet ↦ ?_⟩
  obtain ⟨_, _, hden_adj, hnum_adj⟩ := hroot lam hdet
  have halg := rank_and_row_decomp_of_adjugate_row hp hdet hden_adj hnum_adj
  exact ⟨halg.1, halg.2.1, fun s hs u ↦ (halg.2.2 s hs u).2⟩

/-- **Lemma 6**: Outside `pencilNullSet p hp`, at every real root `λ`
of `det M(λ) = 0`, the denominator and numerators of the rational row coefficients are nonzero and
compute the unique row-decomposition coefficients. -/
theorem generic_row_coeff_rational {p : ℕ} (hp : 0 < p) {θ : PairParam p}
    (hθ : θ ∉ pencilNullSet p hp) :
    ∀ lam : ℝ, (affineCovMatrixAt θ lam).det = 0 →
      (rowCoeffDenAt θ hp).eval lam ≠ 0 ∧
      (∀ u : Fin (p - 1), (rowCoeffNumAt θ hp u).eval lam ≠ 0) ∧
      ∀ s : Fin (p - 1) → ℝ, affineCovMatrixAt θ lam ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ =
        ∑ u : Fin (p - 1), s u • affineCovMatrixAt θ lam
          ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le p 1)⟩ →
        ∀ u : Fin (p - 1),
          s u = (rowCoeffNumAt θ hp u).eval lam / (rowCoeffDenAt θ hp).eval lam := by
  obtain ⟨_, _, hroot⟩ := pencil_adjugate_ne_zero_of_notMem hp hθ
  intro lam hdet
  obtain ⟨hden_ne, hnum_ne, hden_adj, hnum_adj⟩ := hroot lam hdet
  have halg := rank_and_row_decomp_of_adjugate_row hp hdet hden_adj hnum_adj
  refine ⟨hden_ne, hnum_ne, fun s hs u ↦ ?_⟩
  rw [(halg.2.2 s hs u).1, eval_rowCoeffNumAt, eval_rowCoeffDenAt]

/-- **Theorem 1 proof, Step 3**: Outside a measurable Lebesgue-null set `N_3 ⊆ PairParam p`, for
every `λ : ℝ` with `det M(λ) = 0`, the inconsistency polynomial does not vanish and the linear
system `M(λ) β = C(λ)` has no solution. -/
theorem generic_pencil_inconsistent_on_det_zero (p : ℕ) (hp : 0 < p) :
    ∃ N : Set (PairParam p), MeasurableSet N ∧ volume N = 0 ∧
      ∀ θ ∉ N, ∀ lam : ℝ, (affineCovMatrixAt θ lam).det = 0 →
        (inconsistencyAt θ hp).eval lam ≠ 0 ∧
        ¬ ∃ β : Fin p → ℝ, affineCovMatrixAt θ lam *ᵥ β = affineTargetVecAt θ lam := by
  let θ₀ := secularPairParam p hp
  obtain ⟨hP0, hPdeg, hPsplits, _, _⟩ := secular_det_roots_and_separable p hp
  rw [detPencilAt_def] at hP0 hPdeg hPsplits
  have hcw := mv_coeff_ne_zero_of_witness (natDegree_detPencilPoly_le p) hPdeg hP0
  have hPdeg' : ((detPencilPoly p).map (MvPolynomial.eval θ₀)).natDegree =
      (detPencilPoly p).natDegree := hPdeg.trans hcw.2.symm
  have hinc_ne : (detPencilPoly p).resultant (inconsistencyPoly p hp) ≠ 0 := by
    refine resultant_ne_zero_of_splits_witness hPdeg' Polynomial.natDegree_map_le hPsplits hP0
      fun lam hlam ↦ ?_
    rw [← detPencilAt_def] at hlam
    rw [← inconsistencyAt_def, eval_inconsistencyAt]
    have htarget : affineTargetVecAt θ₀ lam = Pi.single ⟨0, hp⟩ 1 := by
      simp [θ₀, secularPairParam_def, affineTargetVecAt_pairParamOf, affineTargetVec_def]
    rw [htarget, Matrix.mulVec_single_one]; exact secular_adjugate_ne_zero_at_root hp hlam _ _
  let N : Set (PairParam p) :=
    {θ | MvPolynomial.eval θ ((detPencilPoly p).coeff p) = 0} ∪
    {θ | MvPolynomial.eval θ ((detPencilPoly p).resultant (inconsistencyPoly p hp)) = 0}
  refine ⟨N, (MvPolynomial.measurableSet_setOfPred_eval_eq_zero _).union
    (MvPolynomial.measurableSet_setOfPred_eval_eq_zero _),
    measure_union_null (MvPolynomial.volume_setOfPred_eval_eq_zero _ hcw.1)
      (MvPolynomial.volume_setOfPred_eval_eq_zero _ hinc_ne), fun θ hθ lam hdet ↦ ?_⟩
  simp only [N, Set.mem_union, Set.mem_ofPred_eq, not_or] at hθ
  have hlc : MvPolynomial.eval θ ((detPencilPoly p).coeff (detPencilPoly p).natDegree) ≠ 0 := by
    rw [hcw.2]; exact hθ.1
  have hcop : IsCoprime (detPencilAt θ) (inconsistencyAt θ hp) := by
    rw [detPencilAt_def, inconsistencyAt_def]; exact isCoprime_of_resultant_eval_ne_zero hlc hθ.2
  have hlam : (detPencilAt θ).eval lam = 0 := by rw [eval_detPencilAt]; exact hdet
  have hinc : (inconsistencyAt θ hp).eval lam ≠ 0 := eval_ne_zero_of_isCoprime hcop hlam
  refine ⟨hinc, ?_⟩; rintro ⟨β, hβ⟩; apply hinc; rw [eval_inconsistencyAt]
  have hmul : (affineCovMatrixAt θ lam).adjugate *ᵥ affineTargetVecAt θ lam = 0 := by
    rw [← hβ, Matrix.mulVec_mulVec, Matrix.adjugate_mul, hdet, zero_smul, Matrix.zero_mulVec]
  rw [hmul, Pi.zero_apply]

/-! ### Diagonal Witness, Step 4, and Degree Witness -/

/-- Diagonal pair parameter witness: `A_diag = diag(4p(u+1))`, `B_diag = A_diag - 1`,
`b₁ = b₂ = 1`, `c₁ = 1`, `c₂ = 2`. -/
def diagonalPairParam (p : ℕ) : PairParam p :=
  let A := Matrix.diagonal fun u : Fin p ↦ 4 * (p : ℝ) * ((u : ℝ) + 1)
  pairParamOf (envParamOf A (fun _ ↦ 1) 1) (envParamOf (A - 1) (fun _ ↦ 1) 2)

/-- Unfolding equation for `diagonalPairParam`. -/
theorem diagonalPairParam_def (p : ℕ) :
    diagonalPairParam p =
      pairParamOf
        (envParamOf (Matrix.diagonal fun u : Fin p ↦ 4 * (p : ℝ) * ((u : ℝ) + 1)) (fun _ ↦ 1) 1)
        (envParamOf (Matrix.diagonal (fun u : Fin p ↦ 4 * (p : ℝ) * ((u : ℝ) + 1)) - 1)
          (fun _ ↦ 1) 2) := (rfl)

private lemma affineCovMatrixAt_diagonalPairParam (p : ℕ) (lam : ℝ) :
    affineCovMatrixAt (diagonalPairParam p) lam =
      Matrix.diagonal fun u : Fin p ↦ 4 * (p : ℝ) * ((u : ℝ) + 1) - lam := by
  have hA := Matrix.isSymm_diagonal (fun u : Fin p ↦ 4 * (p : ℝ) * ((u : ℝ) + 1))
  rw [diagonalPairParam_def, affineCovMatrixAt_pairParamOf hA (hA.sub Matrix.isSymm_one)]
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma detPencilAt_diagonalPairParam (p : ℕ) :
    detPencilAt (diagonalPairParam p) =
      ∏ u : Fin p, (Polynomial.C (4 * (p : ℝ) * ((u : ℝ) + 1)) - Polynomial.X) := by
  refine Polynomial.funext fun lam ↦ ?_
  rw [eval_detPencilAt, affineCovMatrixAt_diagonalPairParam, Matrix.det_diagonal]
  simp [Polynomial.eval_prod]

private lemma eval_lagrangePolyAt_diagonalPairParam (p : ℕ) (lam : ℝ) :
    (lagrangePolyAt (diagonalPairParam p)).eval lam =
      (∑ u : Fin p,
          (∏ v ∈ Finset.univ.erase u, (4 * (p : ℝ) * ((v : ℝ) + 1) - lam)) ^ 2) -
        (∏ u : Fin p, (4 * (p : ℝ) * ((u : ℝ) + 1) - lam)) ^ 2 := by
  rw [eval_lagrangePolyAt]
  have hG : symMatrixOf (pairLeft (diagonalPairParam p)) -
      symMatrixOf (pairRight (diagonalPairParam p)) = 1 := by simp [diagonalPairParam_def]
  have hb : crossVecOf (pairLeft (diagonalPairParam p)) -
      crossVecOf (pairRight (diagonalPairParam p)) = 0 := by simp [diagonalPairParam_def]
  have hc : targetSqOf (pairLeft (diagonalPairParam p)) -
      targetSqOf (pairRight (diagonalPairParam p)) = -1 := by simp [diagonalPairParam_def]; norm_num
  have hC : affineTargetVecAt (diagonalPairParam p) lam = fun _ ↦ 1 := by
    simp [diagonalPairParam_def, affineTargetVecAt_def, affineTargetVec_def]
  have hadj : (affineCovMatrixAt (diagonalPairParam p) lam).adjugate *ᵥ
      affineTargetVecAt (diagonalPairParam p) lam =
      fun u : Fin p ↦ ∏ v ∈ Finset.univ.erase u, (4 * (p : ℝ) * ((v : ℝ) + 1) - lam) := by
    rw [affineCovMatrixAt_diagonalPairParam, Matrix.adjugate_diagonal, hC]
    ext u; simp [Matrix.mulVec_diagonal]
  have hdet : (affineCovMatrixAt (diagonalPairParam p) lam).det =
      ∏ u : Fin p, (4 * (p : ℝ) * ((u : ℝ) + 1) - lam) := by
    rw [affineCovMatrixAt_diagonalPairParam, Matrix.det_diagonal]
  rw [hG, hb, hc, hadj, hdet]; simp [dotProduct, Matrix.one_mulVec, sq, ← sub_eq_add_neg]

private lemma lagrange_diag_pos_at_diagVals {p : ℕ} (u : Fin p) :
    0 < (lagrangePolyAt (diagonalPairParam p)).eval (4 * (p : ℝ) * ((u : ℝ) + 1)) := by
  rw [eval_lagrangePolyAt_diagonalPairParam]
  have hprod0 : (∏ v : Fin p,
      (4 * (p : ℝ) * ((v : ℝ) + 1) - 4 * (p : ℝ) * ((u : ℝ) + 1))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ u) (sub_self _)
  have hsum : (∑ w : Fin p, (∏ v ∈ Finset.univ.erase w,
        (4 * (p : ℝ) * ((v : ℝ) + 1) - 4 * (p : ℝ) * ((u : ℝ) + 1))) ^ 2) =
      (∏ v ∈ Finset.univ.erase u,
        (4 * (p : ℝ) * ((v : ℝ) + 1) - 4 * (p : ℝ) * ((u : ℝ) + 1))) ^ 2 := by
    rw [Finset.sum_eq_single u]
    · intro w _ hw
      have h0 : ∏ v ∈ Finset.univ.erase w,
          (4 * (p : ℝ) * ((v : ℝ) + 1) - 4 * (p : ℝ) * ((u : ℝ) + 1)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hw.symm, Finset.mem_univ _⟩) (sub_self _)
      simp [h0]
    · intro hmem; exact absurd (Finset.mem_univ u) hmem
  rw [hprod0, zero_pow two_ne_zero, sub_zero, hsum]
  refine sq_pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun v hv ↦ ?_)
  have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 u)
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hvu : (v : ℝ) ≠ u := by exact_mod_cast Fin.val_ne_of_ne (Finset.mem_erase.mp hv).1
  intro h; apply hvu
  have : 4 * (p : ℝ) * ((v : ℝ) - u) = 0 := by linarith
  exact (mul_eq_zero.mp this).elim (fun h4p ↦ absurd h4p (mul_ne_zero four_ne_zero hp0))
    (fun hdiff ↦ by linarith)

private lemma lagrange_diag_roots_and_separable {p : ℕ} (hp : 0 < p) :
    lagrangePolyAt (diagonalPairParam p) ≠ 0 ∧
    (lagrangePolyAt (diagonalPairParam p)).natDegree = 2 * p ∧
    (lagrangePolyAt (diagonalPairParam p)).Splits ∧
    (lagrangePolyAt (diagonalPairParam p)).Separable ∧
    (lagrangePolyAt (diagonalPairParam p)).discr ≠ 0 := by
  let P := lagrangePolyAt (diagonalPairParam p)
  let pts : Fin (2 * p + 1) → ℝ := fun j ↦ 2 * (p : ℝ) * ((j : ℝ) + 1)
  have hpts : StrictMono pts := fun i j hij ↦
    mul_lt_mul_of_pos_left (by exact_mod_cast (by omega : i.val + 1 < j.val + 1)) (by positivity)
  have halt : ∀ j : Fin (2 * p + 1), 0 < (-1 : ℝ) ^ (j.val + 1) * P.eval (pts j) := by
    intro j
    rcases Nat.even_or_odd j.val with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk2 : j.val = 2 * k := by omega
      have hpow : (-1 : ℝ) ^ (j.val + 1) = -1 := by
        rw [hk2, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hpow, neg_mul, one_mul, neg_pos]
      have hpt : pts j = 2 * (p : ℝ) * (2 * (k : ℝ) + 1) := by
        dsimp [pts]; rw [hk2]; push_cast; ring
      rw [show P.eval (pts j) = (lagrangePolyAt (diagonalPairParam p)).eval (pts j) from rfl,
        eval_lagrangePolyAt_diagonalPairParam]
      have hge (v : Fin p) : 2 * (p : ℝ) ≤ |4 * (p : ℝ) * ((v : ℝ) + 1) - pts j| := by
        let z : ℤ := 2 * ((v.val : ℤ) + 1 - (k : ℤ)) - 1
        have hz_abs : (1 : ℤ) ≤ |z| := by
          rcases le_or_gt 0 z with hz | hz
          · rw [abs_of_nonneg hz]; dsimp [z] at hz ⊢; omega
          · rw [abs_of_neg hz]; dsimp [z] at hz ⊢; omega
        have hz_real : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast hz_abs
        have hdiff : 4 * (p : ℝ) * ((v : ℝ) + 1) - pts j = 2 * (p : ℝ) * (z : ℝ) := by
          dsimp [z]; rw [hpt]; push_cast; ring
        rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]; nlinarith
      have hne (v : Fin p) : 4 * (p : ℝ) * ((v : ℝ) + 1) - pts j ≠ 0 := fun h0 ↦ by
        have hv := hge v; rw [h0, abs_zero] at hv
        have h2p : (0 : ℝ) < 2 * (p : ℝ) := by positivity
        linarith
      have hfac : (∑ u : Fin p,
            (∏ v ∈ Finset.univ.erase u, (4 * (p : ℝ) * ((v : ℝ) + 1) - pts j)) ^ 2) -
            (∏ u : Fin p, (4 * (p : ℝ) * ((u : ℝ) + 1) - pts j)) ^ 2 =
          (∏ v : Fin p, (4 * (p : ℝ) * ((v : ℝ) + 1) - pts j)) ^ 2 *
            ((∑ u : Fin p, ((4 * (p : ℝ) * ((u : ℝ) + 1) - pts j) ^ 2)⁻¹) - 1) := by
        rw [mul_sub, mul_one, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ u), mul_pow, mul_assoc,
          mul_inv_cancel₀ (sq_pos_of_ne_zero (hne u)).ne', mul_one]
      have hsum_lt : ∑ u : Fin p, ((4 * (p : ℝ) * ((u : ℝ) + 1) - pts j) ^ 2)⁻¹ < 1 := by
        have hsq_ge (u : Fin p) :
            4 * (p : ℝ) ^ 2 ≤ (4 * (p : ℝ) * ((u : ℝ) + 1) - pts j) ^ 2 := by
          have := hge u; rw [← sq_abs (4 * (p : ℝ) * ((u : ℝ) + 1) - pts j)]
          nlinarith [sq_nonneg (|4 * (p : ℝ) * ((u : ℝ) + 1) - pts j| - 2 * (p : ℝ))]
        calc ∑ u : Fin p, ((4 * (p : ℝ) * ((u : ℝ) + 1) - pts j) ^ 2)⁻¹
            ≤ ∑ _u : Fin p, (4 * (p : ℝ) ^ 2)⁻¹ :=
              Finset.sum_le_sum fun u _ ↦ inv_anti₀ (by positivity) (hsq_ge u)
          _ = (p : ℝ) / (4 * (p : ℝ) ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
          _ < 1 := by
              have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
              rw [div_lt_one (by positivity)]; nlinarith
      rw [hfac]; exact mul_neg_of_pos_of_neg
        (sq_pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hne v)) (sub_neg.mpr hsum_lt)
    · have hklt : k < p := by omega
      let u : Fin p := ⟨k, hklt⟩
      have hpt : pts j = 4 * (p : ℝ) * ((u : ℝ) + 1) := by
        dsimp [pts, u]; rw [hk]; push_cast; ring
      have hpow : (-1 : ℝ) ^ (j.val + 1) = 1 := by
        rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, neg_one_sq, one_pow]
      rw [hpow, one_mul, hpt]; exact lagrange_diag_pos_at_diagVals u
  exact iv_roots_of_alternating (s := 1) (natDegree_lagrangePolyAt_le _) pts hpts halt

/-- **Degree Erratum Witness**: For every `p ≥ 1`, `lagrangePolyAt (diagonalPairParam p)` has
`natDegree = 2 * p` (in particular, degree `2` at `p = 1`, refuting the paper's Section 4.2 claim
that `P̃` has degree `p - 1`). -/
theorem lagrangePoly_natDegree_two_mul_witness {p : ℕ} (hp : 0 < p) :
    (lagrangePolyAt (diagonalPairParam p)).natDegree = 2 * p :=
  (lagrange_diag_roots_and_separable hp).2.1

/-- **Theorem 1 proof, Step 4**: Outside a measurable Lebesgue-null set `N_4 ⊆ PairParam p`, the
cleared Lagrange polynomial `P̃(λ)` has degree `2p`, is separable, and has no real root in common
with `det M(λ)`. -/
theorem generic_lagrangePoly_separable_and_coprime (p : ℕ) :
    ∃ N : Set (PairParam p), MeasurableSet N ∧ volume N = 0 ∧
      ∀ θ ∉ N,
        (lagrangePolyAt θ).natDegree = 2 * p ∧ (lagrangePolyAt θ).Separable ∧
        ∀ lam : ℝ, (lagrangePolyAt θ).eval lam = 0 → (detPencilAt θ).eval lam ≠ 0 := by
  let θ₀ := diagonalPairParam p
  have hfac (u : Fin p) : Polynomial.C (4 * (p : ℝ) * ((u : ℝ) + 1)) - Polynomial.X =
      Polynomial.C (-1) * (Polynomial.X - Polynomial.C (4 * (p : ℝ) * ((u : ℝ) + 1))) := by
    rw [map_neg, map_one]; ring
  have hdiag_det_eq : detPencilAt θ₀ =
      ∏ u : Fin p, (Polynomial.C (4 * (p : ℝ) * ((u : ℝ) + 1)) - Polynomial.X) :=
    detPencilAt_diagonalPairParam p
  have hdiag_det_splits : (detPencilAt θ₀).Splits := by
    rw [hdiag_det_eq]; refine Polynomial.Splits.prod fun u _ ↦ ?_
    rw [hfac u]; exact Polynomial.Splits.mul (Polynomial.Splits.C _) (Polynomial.Splits.X_sub_C _)
  have hdiag_det_ne : detPencilAt θ₀ ≠ 0 := by
    rw [hdiag_det_eq, Finset.prod_ne_zero_iff]; intro u _ hc
    have := congrArg (Polynomial.eval (4 * (p : ℝ) * ((u : ℝ) + 1) + 1)) hc; simp at this
  have hdiag_det_deg : (detPencilAt θ₀).natDegree = p := by
    rw [hdiag_det_eq]
    have hprod_eq : (∏ u : Fin p, (Polynomial.C (4 * (p : ℝ) * ((u : ℝ) + 1)) - Polynomial.X)) =
        Polynomial.C ((-1 : ℝ) ^ p) *
          ∏ u : Fin p, (Polynomial.X - Polynomial.C (4 * (p : ℝ) * ((u : ℝ) + 1))) := by
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← map_pow]
    rw [hprod_eq, Polynomial.natDegree_C_mul (pow_ne_zero p (by norm_num)),
      Polynomial.natDegree_prod' _ _ (by
        rw [Finset.prod_eq_one fun u _ ↦ Polynomial.leadingCoeff_X_sub_C _]; exact one_ne_zero)]
    simp_rw [Polynomial.natDegree_X_sub_C]; simp
  have hlag_w : lagrangePolyAt θ₀ ≠ 0 ∧ (lagrangePolyAt θ₀).natDegree = 2 * p ∧
      (lagrangePolyAt θ₀).Separable := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have h0 : lagrangePolyAt (diagonalPairParam 0) = Polynomial.C (-1) := by
        refine Polynomial.funext fun lam ↦ ?_
        rw [eval_lagrangePolyAt_diagonalPairParam]; simp [Finset.univ_eq_empty]
      rw [h0]
      exact ⟨Polynomial.C_ne_zero.mpr (by norm_num), by simp,
        (Polynomial.separable_C _).mpr isUnit_one.neg⟩
    · obtain ⟨h0, hdeg, _, hsep, _⟩ := lagrange_diag_roots_and_separable hp; exact ⟨h0, hdeg, hsep⟩
  rw [detPencilAt_def] at hdiag_det_deg hdiag_det_ne hdiag_det_splits
  rw [lagrangePolyAt_def] at hlag_w
  have hcw_det :=
    mv_coeff_ne_zero_of_witness (natDegree_detPencilPoly_le p) hdiag_det_deg hdiag_det_ne
  have hcw_lag := mv_coeff_ne_zero_of_witness (natDegree_lagrangePoly_le p) hlag_w.2.1 hlag_w.1
  have hdiscr_ne : (lagrangePoly p).discr ≠ 0 :=
    discr_ne_zero_of_witness (hlag_w.2.1.trans hcw_lag.2.symm) hlag_w.2.2 hlag_w.1
  have hres_ne : (detPencilPoly p).resultant (lagrangePoly p) ≠ 0 := by
    refine resultant_ne_zero_of_splits_witness (hdiag_det_deg.trans hcw_det.2.symm)
      Polynomial.natDegree_map_le hdiag_det_splits hdiag_det_ne fun lam hlam ↦ ?_
    rw [← detPencilAt_def, hdiag_det_eq, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hlam
    rcases hlam with ⟨u, _, hu⟩
    have hlu : lam = 4 * (p : ℝ) * ((u : ℝ) + 1) := by
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, sub_eq_zero] at hu
      exact hu.symm
    rw [← lagrangePolyAt_def, hlu]; exact (lagrange_diag_pos_at_diagVals u).ne'
  let N : Set (PairParam p) :=
    {θ | MvPolynomial.eval θ ((lagrangePoly p).coeff (2 * p)) = 0} ∪
    {θ | MvPolynomial.eval θ (lagrangePoly p).discr = 0} ∪
    {θ | MvPolynomial.eval θ ((detPencilPoly p).coeff p) = 0} ∪
    {θ | MvPolynomial.eval θ ((detPencilPoly p).resultant (lagrangePoly p)) = 0}
  refine ⟨N, (((MvPolynomial.measurableSet_setOfPred_eval_eq_zero _).union
      (MvPolynomial.measurableSet_setOfPred_eval_eq_zero _)).union
      (MvPolynomial.measurableSet_setOfPred_eval_eq_zero _)).union
      (MvPolynomial.measurableSet_setOfPred_eval_eq_zero _),
    measure_union_null (measure_union_null (measure_union_null
      (MvPolynomial.volume_setOfPred_eval_eq_zero _ hcw_lag.1)
      (MvPolynomial.volume_setOfPred_eval_eq_zero _ hdiscr_ne))
      (MvPolynomial.volume_setOfPred_eval_eq_zero _ hcw_det.1))
      (MvPolynomial.volume_setOfPred_eval_eq_zero _ hres_ne), fun θ hθ ↦ ?_⟩
  simp only [N, Set.mem_union, Set.mem_ofPred_eq, not_or] at hθ
  rcases hθ with ⟨⟨⟨hlag_c, hlag_d⟩, hdet_c⟩, hres_θ⟩
  have hlag_degθ : (lagrangePolyAt θ).natDegree = 2 * p := by
    refine le_antisymm (natDegree_lagrangePolyAt_le θ) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [lagrangePolyAt_def, Polynomial.coeff_map]; exact hlag_c
  have hlag_lc : MvPolynomial.eval θ ((lagrangePoly p).coeff (lagrangePoly p).natDegree) ≠ 0 := by
    rw [hcw_lag.2]; exact hlag_c
  have hdet_lc : MvPolynomial.eval θ ((detPencilPoly p).coeff (detPencilPoly p).natDegree) ≠ 0 := by
    rw [hcw_det.2]; exact hdet_c
  have hlag_sepθ : (lagrangePolyAt θ).Separable := by
    rw [lagrangePolyAt_def, Polynomial.separable_map_iff_map_discr_ne_zero _ _ hlag_lc]
    exact hlag_d
  have hcop : IsCoprime (detPencilAt θ) (lagrangePolyAt θ) := by
    rw [detPencilAt_def, lagrangePolyAt_def]
    exact isCoprime_of_resultant_eval_ne_zero hdet_lc hres_θ
  exact ⟨hlag_degθ, hlag_sepθ, fun lam hlag_eval hdet_eval ↦
    eval_ne_zero_of_isCoprime hcop hdet_eval hlag_eval⟩

/-! ### Continuity of Row-Decomposition Coefficients (Lemma 7) -/

/-- **Lemma 7**: If `A` has rank `p - 1` and its last row equals a
linear combination `∑ u, c u • A_u` of the first `p - 1` rows (which automatically forces the first
`p - 1` rows to be linearly independent and `c` unique), and `A_n → A` along filter `l` with
`A_n ⟨p - 1⟩ = ∑ u, c_n n u • (A_n)_u`, then `c_n n u → c u` for every `u : Fin (p - 1)`. -/
theorem tendsto_row_decomp_coeffs {ι : Type*} {l : Filter ι} {p : ℕ} (hp : 0 < p)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA_rank : A.rank = p - 1)
    {c : Fin (p - 1) → ℝ}
    (hA_decomp : A ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ =
      ∑ u : Fin (p - 1), c u • A ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le p 1)⟩)
    {A_n : ι → Matrix (Fin p) (Fin p) ℝ} (h_tendsto : Tendsto A_n l (𝓝 A))
    {c_n : ι → Fin (p - 1) → ℝ}
    (hAn_decomp : ∀ n, A_n n ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ =
      ∑ u : Fin (p - 1), c_n n u •
        A_n n ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le p 1)⟩) :
    ∀ u : Fin (p - 1), Tendsto (fun n ↦ c_n n u) l (𝓝 (c u)) := by
  let lastIdx : Fin p := ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
  let emb : Fin (p - 1) → Fin p := fun u ↦ ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le p 1)⟩
  let extractV : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin (p - 1)) ℝ :=
    fun M ↦ Matrix.of fun j u ↦ M (emb u) j
  let V := extractV A; let x := A lastIdx
  let V_n := fun n ↦ extractV (A_n n); let x_n := fun n ↦ A_n n lastIdx
  have hV_eq : V *ᵥ c = x := by
    ext j; have hj := congrFun hA_decomp j
    simpa [V, extractV, x, Matrix.mulVec, dotProduct, mul_comm] using hj.symm
  have hVn_eq (n : ι) : V_n n *ᵥ c_n n = x_n n := by
    ext j; have hj := congrFun (hAn_decomp n) j
    simpa [V_n, extractV, x_n, Matrix.mulVec, dotProduct, mul_comm] using hj.symm
  have hspan : Submodule.span ℝ (Set.range V.col) = Submodule.span ℝ (Set.range A.row) := by
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨u, rfl⟩; exact ⟨emb u, rfl⟩
    · rintro _ ⟨i, rfl⟩; by_cases hi : i.val < p - 1
      · exact Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩
      · rw [show i = lastIdx from Fin.ext (by dsimp [lastIdx]; omega)]
        change A lastIdx ∈ Submodule.span ℝ (Set.range V.col); rw [hA_decomp]
        exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  have hli : LinearIndependent ℝ V.col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan,
      ← Matrix.rank_eq_finrank_span_row, hA_rank, Fintype.card_fin]
  have hV_inj : Function.Injective V.mulVec := Matrix.mulVec_injective_iff.mpr hli
  have hG_inj : Function.Injective (Vᵀ * V).mulVec := by
    change Function.Injective (Vᵀ * V).mulVecLin; rw [injective_iff_map_eq_zero]
    intro z hz
    have hdot : (V *ᵥ z) ⬝ᵥ (V *ᵥ z) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        dotProduct_comm]
      have hz' : (Vᵀ * V) *ᵥ z = 0 := hz
      rw [hz', dotProduct_zero]
    exact hV_inj (by rw [Matrix.mulVec_zero]; exact dotProduct_self_eq_zero.mp hdot)
  have hG_det : (Vᵀ * V).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hG_inj)).ne_zero
  have hcontV : Continuous extractV :=
    continuous_matrix fun j u ↦ (continuous_apply j).comp (continuous_apply (emb u))
  have hV_ten : Tendsto V_n l (𝓝 V) := hcontV.continuousAt.tendsto.comp h_tendsto
  have hx_ten : Tendsto x_n l (𝓝 x) :=
    (continuous_apply lastIdx).continuousAt.tendsto.comp h_tendsto
  let G := fun n ↦ (V_n n)ᵀ * V_n n
  have hG_ten : Tendsto G l (𝓝 (Vᵀ * V)) :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_id).continuousAt.tendsto).comp hV_ten
  have hG_ev : ∀ᶠ n in l, (G n).det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.tendsto.comp hG_ten).eventually_ne hG_det
  have hG_inv_ten : Tendsto (fun n ↦ (G n)⁻¹) l (𝓝 (Vᵀ * V)⁻¹) :=
    (continuousAt_matrix_inv (Vᵀ * V)
      (by simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ hG_det)).tendsto.comp hG_ten
  have hsol_ten : Tendsto (fun n ↦ (G n)⁻¹ *ᵥ ((V_n n)ᵀ *ᵥ x_n n)) l
      (𝓝 ((Vᵀ * V)⁻¹ *ᵥ (Vᵀ *ᵥ x))) := by
    let solMap : Matrix (Fin (p - 1)) (Fin (p - 1)) ℝ ×
        Matrix (Fin p) (Fin (p - 1)) ℝ × (Fin p → ℝ) → Fin (p - 1) → ℝ :=
      fun p ↦ p.1 *ᵥ (p.2.1ᵀ *ᵥ p.2.2)
    have hcont_sol : Continuous solMap := continuous_fst.matrix_mulVec
      ((continuous_fst.comp continuous_snd).matrix_transpose.matrix_mulVec
        (continuous_snd.comp continuous_snd))
    have hpair : Tendsto (fun n ↦ ((G n)⁻¹, V_n n, x_n n)) l (𝓝 ((Vᵀ * V)⁻¹, V, x)) := by
      rw [nhds_prod_eq, nhds_prod_eq]; exact hG_inv_ten.prodMk (hV_ten.prodMk hx_ten)
    exact hcont_sol.continuousAt.tendsto.comp hpair
  have hsol_eq : (Vᵀ * V)⁻¹ *ᵥ (Vᵀ *ᵥ x) = c := by
    rw [← hV_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (Vᵀ * V)⁻¹ Vᵀ V]
    have hunit : IsUnit (Vᵀ * V) := (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hG_det)
    rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have hsol_ev : (fun n ↦ (G n)⁻¹ *ᵥ ((V_n n)ᵀ *ᵥ x_n n)) =ᶠ[l] c_n :=
    hG_ev.mono fun n hn ↦ by
      dsimp only; rw [← hVn_eq n, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc (G n)⁻¹ (V_n n)ᵀ (V_n n)]
      have hunit : IsUnit (G n) := (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hn)
      rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  exact fun u ↦ (tendsto_pi_nhds.mp (hsol_ten.congr' hsol_ev |>.trans (by rw [hsol_eq]))) u

end Papers.arxiv_2307_15350
