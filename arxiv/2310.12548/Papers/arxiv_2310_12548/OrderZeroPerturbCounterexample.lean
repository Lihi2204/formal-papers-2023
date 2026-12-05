module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George A. Elliott, Qingzhai Fan, Xiaochun
   Fang, "Non unital generalized tracially approximated C*-algebras", arXiv:2310.12548,
   https://arxiv.org/abs/2310.12548. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearDimension
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
public import Papers.arxiv_2310_12548.Defs
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

import Papers.arxiv_2310_12548.CuntzCalculus

/-!
# Counterexample to Uniform-$\delta$ and Literal-$\varepsilon$ Order-Zero Perturbation

Constructs an explicit finite-dimensional counterexample
($A = \mathrm{M}_2(\mathrm{M}_n(\mathbb{C}))$,
$B = \mathrm{M}_n(\mathbb{C}) \oplus \mathrm{M}_n(\mathbb{C})$, $x = 1_A$,
$\varphi_0(z) = U \mathrm{diag}(z, 0) U^*$) refuting any uniform $\delta > 0$ independent of
$n \ge 1$ in the order-zero matrix-unit perturbation theorem at $\varepsilon = 1 / 3$, and as a
direct corollary refuting the literal printed statement in
`main.tex` (lines 660–672) where hypotheses
`(2)` and `(3)` print `< \varepsilon` and `\in_\varepsilon B` instead of `< \delta` and
`\in_\delta B`.

## Main declarations

- `Papers.arxiv_2310_12548.not_exists_uniform_delta_orderZero_perturb`
- `Papers.arxiv_2310_12548.not_literal_thm2_15_eps`
- `Papers.arxiv_2310_12548.orderZero_perturb_hypotheses_nonvacuous`

## Source correspondence

- `main.tex` (`arXiv:2310.12548`, lines 660–672): counterexample witnesses for the printed
  quantifier order and `< \varepsilon` / `\in_\varepsilon B` slip in the hypotheses of Theorem 2.15.

## Formalization Notes

- In `main.tex` (lines 660–672), conditions `(2)`
  and `(3)` print `\|\varphi_0(e_{j,k})x - x\varphi_0(e_{j,k})\| < \varepsilon` and
  `\varphi_0(e_{j,k})x \in_\varepsilon B` instead of `< \delta` and `\in_\delta B`, and quantify
  $\delta$ before $n$. `not_exists_uniform_delta_orderZero_perturb` refutes any uniform
  $\delta > 0$ independent of $n$ at $\varepsilon = 1 / 3$, and `not_literal_thm2_15_eps`
  directly refutes the literal printed statement.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix

namespace Papers.arxiv_2310_12548

section Counterexample

private lemma oz_norm_mul_le_right {A : Type*} [NonUnitalSeminormedRing A] {a b : A}
    (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ ‖a‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (mul_one _))

private def ozAllOnesMat (n : ℕ) : CStarMatrix (Fin n) (Fin n) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ 1)

private def ozCEProj (n : ℕ) : CStarMatrix (Fin n) (Fin n) ℂ :=
  ((n : ℂ)⁻¹) • ozAllOnesMat n

private def ozCEUnit (n : ℕ) : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin n) (Fin n) ℂ) :=
  let P := ozCEProj n; let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  CStarMatrix.twoByTwo (1 - P + c • P) (c • P) (c • P) (1 - P - c • P)

private lemma ozCEProj_sa (n : ℕ) : IsSelfAdjoint (ozCEProj n) := by
  ext i j; change star (((n : ℂ)⁻¹) * 1) = ((n : ℂ)⁻¹) * 1; simp

private lemma ozCEProj_idem (n : ℕ) [NeZero n] : ozCEProj n * ozCEProj n = ozCEProj n := by
  ext i j
  rw [ozCEProj, smul_mul_assoc, mul_smul_comm, smul_smul, CStarMatrix.smul_apply]
  have hmul : (ozAllOnesMat n * ozAllOnesMat n) i j = (n : ℂ) := by
    change ∑ _k : Fin n, (1 : ℂ) * 1 = (n : ℂ); simp
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  change ((n : ℂ)⁻¹ * (n : ℂ)⁻¹) • (ozAllOnesMat n * ozAllOnesMat n) i j = (n : ℂ)⁻¹ * (1 : ℂ)
  rw [hmul, smul_eq_mul]; field_simp

private lemma ozCEUnit_sa (n : ℕ) : star (ozCEUnit n) = ozCEUnit n := by
  let P := ozCEProj n; let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hP_sa : star P = P := (ozCEProj_sa n).star_eq
  have hc_st : star c = c := by rw [Complex.star_def, Complex.conj_ofReal]
  change star (CStarMatrix.twoByTwo (1 - P + c • P) (c • P) (c • P) (1 - P - c • P)) =
    CStarMatrix.twoByTwo (1 - P + c • P) (c • P) (c • P) (1 - P - c • P)
  rw [CStarMatrix.star_twoByTwo, star_add, star_sub, star_sub, star_one, star_smul, hP_sa, hc_st,
    star_sub, star_one, hP_sa]

private lemma ozCEUnit_unit (n : ℕ) [NeZero n] :
    ozCEUnit n * star (ozCEUnit n) = 1 ∧ star (ozCEUnit n) * ozCEUnit n = 1 := by
  let P := ozCEProj n; let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hc_sq : c * c = (1 / 2 : ℂ) := by
    dsimp [c]; rw [← Complex.ofReal_mul, one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hP_idem : P * P = P := ozCEProj_idem n
  have hpos : (1 - P + c • P) * (c • P) = (c * c) • P := by
    simp only [add_mul, sub_mul, one_mul, mul_smul_comm, smul_mul_assoc, hP_idem]; module
  have hpos' : (c • P) * (1 - P + c • P) = (c * c) • P := by
    simp only [mul_add, mul_sub, mul_one, mul_smul_comm, smul_mul_assoc, hP_idem]; module
  have hneg : (1 - P - c • P) * (c • P) = -(c * c) • P := by
    simp only [sub_mul, one_mul, mul_smul_comm, smul_mul_assoc, hP_idem]; module
  have hneg' : (c • P) * (1 - P - c • P) = -(c * c) • P := by
    simp only [mul_sub, mul_one, mul_smul_comm, smul_mul_assoc, hP_idem]; module
  have hpp : (1 - P + c • P) * (1 - P + c • P) = 1 - P + (c * c) • P := by
    simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one, mul_smul_comm, smul_mul_assoc,
      hP_idem]; module
  have hmm : (1 - P - c • P) * (1 - P - c • P) = 1 - P + (c * c) • P := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, hP_idem]; module
  have hcc : (c • P) * (c • P) = (c * c) • P := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hP_idem]
  have hsq : ozCEUnit n * ozCEUnit n = 1 := by
    dsimp [ozCEUnit]; rw [CStarMatrix.twoByTwo_mul, ← CStarMatrix.twoByTwo_one]
    have h2 : (1 / 2 : ℂ) • P + (1 / 2 : ℂ) • P = P := by rw [← add_smul]; norm_num
    congr 1
    · change (1 - P + c • P) * (1 - P + c • P) + (c • P) * (c • P) = 1
      rw [hpp, hcc, hc_sq, add_assoc, h2, sub_add_cancel]
    · change (1 - P + c • P) * (c • P) + (c • P) * (1 - P - c • P) = 0
      rw [hpos, hneg', neg_smul, add_neg_cancel]
    · change (c • P) * (1 - P + c • P) + (1 - P - c • P) * (c • P) = 0
      rw [hpos', hneg, neg_smul, add_neg_cancel]
    · change (c • P) * (c • P) + (1 - P - c • P) * (1 - P - c • P) = 1
      rw [hcc, hmm, hc_sq, add_comm ((1 / 2 : ℂ) • P), add_assoc, h2, sub_add_cancel]
  rw [ozCEUnit_sa n]; exact ⟨hsq, hsq⟩

private lemma norm_stdBasis_mul_ozCEProj_le (n : ℕ) [NeZero n] (j k : Fin n) :
    ‖CStarMatrix.stdBasis j k * ozCEProj n‖ ≤ 1 / Real.sqrt n := by
  let P := ozCEProj n
  have hmul : (CStarMatrix.stdBasis j k * P) * star (CStarMatrix.stdBasis j k * P) =
      ((n : ℂ)⁻¹) • CStarMatrix.stdBasis j j := by
    rw [star_mul, (ozCEProj_sa n).star_eq, mul_assoc, ← mul_assoc P P, ozCEProj_idem n]
    ext a b
    rw [CStarMatrix.smul_apply, CStarMatrix.mul_apply]
    have h1 (x : Fin n) :
        (P * star (CStarMatrix.stdBasis j k)) x b = if b = j then P x k else 0 := by
      rw [CStarMatrix.star_stdBasis, CStarMatrix.mul_apply, Finset.sum_eq_single k]
      · simp [CStarMatrix.stdBasis_apply, eq_comm]
      · intro y _ hy; simp [CStarMatrix.stdBasis_apply, Ne.symm hy]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    have h2 : ∑ x : Fin n, CStarMatrix.stdBasis j k a x *
        (P * star (CStarMatrix.stdBasis j k)) x b = if a = j ∧ b = j then P k k else 0 := by
      rw [Finset.sum_eq_single k]
      · rw [h1 k, CStarMatrix.stdBasis_apply]
        by_cases ha : a = j <;> by_cases hb : b = j <;> simp [ha, hb, Ne.symm]
      · intro x _ hx
        rw [CStarMatrix.stdBasis_apply, ite_mul, one_mul, zero_mul, ite_eq_right_iff]
        intro ⟨_, hxk⟩; exact absurd hxk.symm hx
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    change ∑ x : Fin n, CStarMatrix.stdBasis j k a x *
        (P * star (CStarMatrix.stdBasis j k)) x b =
      ((n : ℂ)⁻¹) • CStarMatrix.stdBasis j j a b
    rw [h2, CStarMatrix.stdBasis_apply]
    by_cases ha : a = j <;> by_cases hb : b = j
    · subst ha hb; simp [P, ozCEProj, ozAllOnesMat]
    · simp [ha, hb, Ne.symm hb]
    · simp [ha, hb, Ne.symm ha]
    · simp [ha, hb, Ne.symm ha]
  have hsq : ‖CStarMatrix.stdBasis j k * P‖ ^ 2 ≤ (n : ℝ)⁻¹ := by
    rw [sq, ← CStarRing.norm_self_mul_star, hmul, norm_smul, norm_inv, Complex.norm_natCast,
      CStarMatrix.norm_stdBasis, mul_one]
  simpa only [Real.sqrt_inv, one_div] using Real.le_sqrt_of_sq_le hsq

/-- No uniform tolerance `δ > 0` independent of the matrix size `n ≥ 1` suffices for order-zero
matrix-unit perturbation into a closed $C^*$-subalgebra at approximation tolerance `ε = 1 / 3`. -/
theorem not_exists_uniform_delta_orderZero_perturb :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A]
        [StarOrderedRing A] (B : NonUnitalStarSubalgebra ℂ A) [IsClosed (B : Set A)]
        (φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A) (_ : φ₀.IsContractive)
        (_ : φ₀.IsOrderZero) {x : A} (_ : x ∈ B) (_ : 0 ≤ x) (_ : ‖x‖ ≤ 1),
        (∀ j k : Fin n, ‖φ₀ (CStarMatrix.stdBasis j k) * x -
          x * φ₀ (CStarMatrix.stdBasis j k)‖ < δ) →
        (∀ j k : Fin n, ApproxMemSubalgebra (φ₀ (CStarMatrix.stdBasis j k) * x) δ (B : Set A)) →
        ∃ φ : CStarMatrix (Fin n) (Fin n) ℂ →CP B,
          φ.IsContractive ∧ φ.IsOrderZero ∧
          ∀ z : CStarMatrix (Fin n) (Fin n) ℂ, ‖z‖ ≤ 1 →
            ‖φ₀ z * x - (φ z : A)‖ < 1 / 3 := by
  rintro ⟨δ, hδ, hclaim⟩
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (2 / δ ^ 2)
  have hn_pos : 1 ≤ n := by
    by_contra hlt
    have hn0 : n = 0 := by omega
    rw [hn0, Nat.cast_zero] at hn_gt
    linarith [show 0 < 2 / δ ^ 2 by positivity]
  have hn_ne : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn_pos⟩
  let Mn := CStarMatrix (Fin n) (Fin n) ℂ
  let A := CStarMatrix (Fin 2) (Fin 2) Mn
  let P : Mn := ozCEProj n
  have hP_sa : star P = P := (ozCEProj_sa n).star_eq
  have hP_idem : P * P = P := ozCEProj_idem n
  have hP_norm : ‖P‖ ≤ 1 := by
    have hsq : ‖P‖ * ‖P‖ ≤ ‖P‖ := by rw [← CStarRing.norm_star_mul_self, hP_sa, hP_idem]
    nlinarith [norm_nonneg P]
  have hP_norm_eq : ‖P‖ = 1 := by
    refine le_antisymm hP_norm ?_
    have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by rw [← CStarRing.norm_star_mul_self, hP_sa, hP_idem]
    have hP_ne : P ≠ 0 := fun h0 ↦ by
      have h00 := congrArg (fun M : Mn ↦ M ⟨0, hn_pos⟩ ⟨0, hn_pos⟩) h0
      change ((n : ℂ)⁻¹) * 1 = 0 at h00
      simp [Nat.cast_ne_zero.mpr (NeZero.ne n)] at h00
    nlinarith [norm_pos_iff.mpr hP_ne]
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hc_sq : c * c = (1 / 2 : ℂ) := by
    dsimp [c]; rw [← Complex.ofReal_mul, one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  let U : A := ozCEUnit n
  have hU_sa : star U = U := ozCEUnit_sa n
  have hU_unit : U * star U = 1 ∧ star U * U = 1 := ozCEUnit_unit n
  have hU_norm : ‖U‖ ≤ 1 := by
    have hsq : ‖U‖ * ‖U‖ = ‖(1 : A)‖ := by rw [← CStarRing.norm_self_mul_star, hU_unit.1]
    have h1 : ‖(1 : A)‖ ≤ 1 := by
      have hs : ‖(1 : A)‖ * ‖(1 : A)‖ = ‖(1 : A)‖ := by
        rw [← CStarRing.norm_star_mul_self, star_one, mul_one]
      nlinarith [norm_nonneg (1 : A)]
    nlinarith [norm_nonneg U]
  let B : NonUnitalStarSubalgebra ℂ A :=
    { carrier := { M : A | M 0 1 = 0 ∧ M 1 0 = 0 }
      mul_mem' {X Y} hX hY := by
        obtain ⟨hX1, hX2⟩ := hX; obtain ⟨hY1, hY2⟩ := hY
        refine ⟨?_, ?_⟩
        · change (X * Y) 0 1 = 0
          rw [CStarMatrix.mul_apply, Fin.sum_univ_two, hX1, hY1, mul_zero, zero_mul, add_zero]
        · change (X * Y) 1 0 = 0
          rw [CStarMatrix.mul_apply, Fin.sum_univ_two, hX2, hY2, mul_zero, zero_mul, add_zero]
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' {X Y} hX hY := ⟨by change X 0 1 + Y 0 1 = 0; rw [hX.1, hY.1, add_zero],
        by change X 1 0 + Y 1 0 = 0; rw [hX.2, hY.2, add_zero]⟩
      smul_mem' r {X} hX := ⟨by change r • X 0 1 = 0; rw [hX.1, smul_zero],
        by change r • X 1 0 = 0; rw [hX.2, smul_zero]⟩
      star_mem' {X} hX := ⟨by change star (X 1 0) = 0; rw [hX.2, star_zero],
        by change star (X 0 1) = 0; rw [hX.1, star_zero]⟩ }
  have hB_closed : IsClosed (B : Set A) := by
    have hent (i j : Fin 2) : Continuous fun M : A ↦ M i j := by
      rw [continuous_iff_continuousAt]; intro M; rw [Metric.continuousAt_iff]
      intro r hr
      refine ⟨r, hr, fun {N} hNM ↦ ?_⟩
      rw [dist_eq_norm, ← CStarMatrix.sub_apply]
      exact (CStarMatrix.norm_entry_le_norm (M := N - M) (i := i) (j := j)).trans_lt
        (by simpa [dist_eq_norm] using hNM)
    exact (isClosed_eq (hent 0 1) continuous_const).inter (isClosed_eq (hent 1 0) continuous_const)
  let π : Mn →⋆ₙₐ[ℂ] A :=
    { toFun z := U * CStarMatrix.twoByTwo z 0 0 0 * star U
      map_zero' := by simp [CStarMatrix.twoByTwo_zero]
      map_add' x y := by
        have h2 : CStarMatrix.twoByTwo (x + y) 0 0 0 =
            CStarMatrix.twoByTwo x 0 0 0 + CStarMatrix.twoByTwo y 0 0 0 := by
          rw [CStarMatrix.twoByTwo_add, add_zero]
        rw [h2, mul_add, add_mul]
      map_mul' x y := by
        have h2 : CStarMatrix.twoByTwo (x * y) 0 0 0 =
            CStarMatrix.twoByTwo x 0 0 0 * CStarMatrix.twoByTwo y 0 0 0 := by
          rw [CStarMatrix.twoByTwo_mul]; simp
        calc U * CStarMatrix.twoByTwo (x * y) 0 0 0 * star U
            = U * CStarMatrix.twoByTwo x 0 0 0 * (star U * U) *
                CStarMatrix.twoByTwo y 0 0 0 * star U := by
              rw [h2, hU_unit.2, mul_one]; noncomm_ring
          _ = _ := by noncomm_ring
      map_smul' r x := by
        have h2 : CStarMatrix.twoByTwo (r • x) 0 0 0 = r • CStarMatrix.twoByTwo x 0 0 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [CStarMatrix.twoByTwo_apply]
        change U * CStarMatrix.twoByTwo (r • x) 0 0 0 * star U =
          r • (U * CStarMatrix.twoByTwo x 0 0 0 * star U)
        rw [h2, mul_smul_comm, smul_mul_assoc]
      map_star' x := by
        have h2 : star (CStarMatrix.twoByTwo x 0 0 0) = CStarMatrix.twoByTwo (star x) 0 0 0 := by
          rw [CStarMatrix.star_twoByTwo, star_zero]
        rw [star_mul, star_mul, star_star, h2, mul_assoc] }
  let φ₀ : Mn →CP A := CompletelyPositiveMap.ofNonUnitalStarAlgHom π
  have h1B : (1 : A) ∈ B :=
    ⟨CStarMatrix.one_apply_ne (by decide), CStarMatrix.one_apply_ne (by decide)⟩
  have h1_norm : ‖(1 : A)‖ ≤ 1 := by
    have hsq : ‖(1 : A)‖ * ‖(1 : A)‖ = ‖(1 : A)‖ := by
      rw [← CStarRing.norm_star_mul_self, star_one, mul_one]
    nlinarith [norm_nonneg (1 : A)]
  have hmem_B (j k : Fin n) :
      ApproxMemSubalgebra (φ₀ (CStarMatrix.stdBasis j k) * 1) δ (B : Set A) := by
    let W : A := φ₀ (CStarMatrix.stdBasis j k)
    let D : A := CStarMatrix.twoByTwo (W 0 0) 0 0 (W 1 1)
    refine ⟨D, ⟨rfl, rfl⟩, ?_⟩
    have hdiff_norm : ‖W * 1 - D‖ ≤ ‖W 0 1‖ + ‖W 1 0‖ := by
      have hsplit : W * 1 - D = CStarMatrix.twoByTwo 0 (W 0 1) 0 0 +
          CStarMatrix.twoByTwo 0 0 (W 1 0) 0 := by
        rw [mul_one]
        ext i j'
        rw [CStarMatrix.sub_apply, CStarMatrix.add_apply]
        fin_cases i <;> fin_cases j' <;>
          simp [D, CStarMatrix.twoByTwo_apply]
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (cstarMatrix_norm_le_sum _).trans_eq
          (by simp [Fin.sum_univ_two, CStarMatrix.twoByTwo_apply])
      · exact (cstarMatrix_norm_le_sum _).trans_eq
          (by simp [Fin.sum_univ_two, CStarMatrix.twoByTwo_apply])
    have hU00_norm : ‖U 0 0‖ ≤ 1 :=
      (CStarMatrix.norm_entry_le_norm (M := U) (i := 0) (j := 0)).trans hU_norm
    have hc_norm : ‖c‖ = 1 / Real.sqrt 2 := by
      dsimp [c]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hW_block (z : Mn) :
        (φ₀ z) 0 1 = U 0 0 * z * (c • P) ∧ (φ₀ z) 1 0 = (c • P) * z * U 0 0 := by
      change (U * CStarMatrix.twoByTwo z 0 0 0 * star U) 0 1 = _ ∧
        (U * CStarMatrix.twoByTwo z 0 0 0 * star U) 1 0 = _
      rw [hU_sa]
      have hU_eq : U = CStarMatrix.twoByTwo (1 - P + c • P) (c • P) (c • P) (1 - P - c • P) := rfl
      have hU00 : U 0 0 = 1 - P + c • P := by rw [hU_eq, CStarMatrix.twoByTwo_apply]; rfl
      rw [hU00, hU_eq, CStarMatrix.twoByTwo_mul, CStarMatrix.twoByTwo_mul]
      simp only [CStarMatrix.twoByTwo_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
        mul_zero, add_zero, zero_mul, and_self]
    have h01 : ‖W 0 1‖ ≤ 1 / Real.sqrt (2 * n) := by
      change ‖(φ₀ (CStarMatrix.stdBasis j k)) 0 1‖ ≤ _
      rw [(hW_block (CStarMatrix.stdBasis j k)).1, mul_smul_comm, norm_smul, hc_norm]
      have h3 : ‖U 0 0 * (CStarMatrix.stdBasis j k * P)‖ ≤ 1 / Real.sqrt n :=
        (norm_mul_le _ _).trans ((mul_le_mul hU00_norm (norm_stdBasis_mul_ozCEProj_le n j k)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      rw [mul_assoc]
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / Real.sqrt 2)
      rwa [one_div_mul_one_div, ← Real.sqrt_mul (by positivity)] at h4
    have h10 : ‖W 1 0‖ ≤ 1 / Real.sqrt (2 * n) := by
      change ‖(φ₀ (CStarMatrix.stdBasis j k)) 1 0‖ ≤ _
      rw [(hW_block (CStarMatrix.stdBasis j k)).2, smul_mul_assoc, smul_mul_assoc, norm_smul,
        hc_norm]
      have hP_e : ‖P * CStarMatrix.stdBasis j k‖ ≤ 1 / Real.sqrt n := by
        have hst : P * CStarMatrix.stdBasis j k = star (CStarMatrix.stdBasis k j * P) := by
          rw [star_mul, hP_sa, CStarMatrix.star_stdBasis]
        rw [hst, norm_star]; exact norm_stdBasis_mul_ozCEProj_le n k j
      have h3 : ‖(P * CStarMatrix.stdBasis j k) * U 0 0‖ ≤ 1 / Real.sqrt n :=
        (oz_norm_mul_le_right hU00_norm).trans hP_e
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / Real.sqrt 2)
      rwa [one_div_mul_one_div, ← Real.sqrt_mul (by positivity)] at h4
    have hsum_lt : 2 / Real.sqrt (2 * n) < δ := by
      have h2n_gt : (2 / δ) ^ 2 < 2 * (n : ℝ) := by
        calc (2 / δ) ^ 2 = 2 * (2 / δ ^ 2) := by ring
          _ < 2 * (n : ℝ) := by linarith [hn_gt]
      have hrt : 2 / δ < Real.sqrt (2 * (n : ℝ)) := by
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * (n : ℝ)),
          Real.sqrt_nonneg (2 * (n : ℝ)), show 0 < 2 / δ by positivity]
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      have h2 : 2 < Real.sqrt (2 * (n : ℝ)) * δ := (div_lt_iff₀ hδ).mp hrt
      linarith
    have hle : ‖W 0 1‖ + ‖W 1 0‖ ≤ 2 / Real.sqrt (2 * n) := by
      have : 2 / Real.sqrt (2 * n) = 1 / Real.sqrt (2 * n) + 1 / Real.sqrt (2 * n) := by ring
      linarith
    exact hdiff_norm.trans_lt (hle.trans_lt hsum_lt)
  obtain ⟨φ, _, _, hφ⟩ := hclaim n hn_pos B φ₀
    (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom π)
    (CompletelyPositiveMap.isOrderZero_ofNonUnitalStarAlgHom π) h1B zero_le_one h1_norm
    (fun j k ↦ by simpa using hδ) hmem_B
  have hP_diff := hφ P hP_norm
  have hφP_01 : (φ P : A) 0 1 = 0 := (φ P).2.1
  have hφ0P_01 : (φ₀ P) 0 1 = (1 / 2 : ℂ) • P := by
    change (U * CStarMatrix.twoByTwo P 0 0 0 * star U) 0 1 = (1 / 2 : ℂ) • P
    rw [hU_sa]; dsimp [U, ozCEUnit]
    rw [CStarMatrix.twoByTwo_mul, CStarMatrix.twoByTwo_mul, CStarMatrix.twoByTwo_apply]
    simp only [Fin.isValue, ↓reduceIte, mul_zero, add_zero, zero_mul]
    change ((1 - P + c • P) * P) * (c • P) = (1 / 2 : ℂ) • P
    have h1 : (1 - P + c • P) * P = c • P := by
      simp only [add_mul, sub_mul, one_mul, hP_idem, smul_mul_assoc]; module
    rw [h1, smul_mul_assoc, mul_smul_comm, smul_smul, hP_idem, hc_sq]
  have hlow : (1 / 2 : ℝ) ≤ ‖φ₀ P * 1 - (φ P : A)‖ := by
    have h1 := CStarMatrix.norm_entry_le_norm (M := φ₀ P * 1 - (φ P : A)) (i := 0) (j := 1)
    have he : (φ₀ P * 1 - (φ P : A)) 0 1 = (1 / 2 : ℂ) • P := by
      rw [CStarMatrix.sub_apply, mul_one, hφ0P_01, hφP_01, sub_zero]
    rw [he, norm_smul, hP_norm_eq, mul_one, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at h1
    exact h1
  linarith

/-- Direct refutation of the literal printed order-zero perturbation statement where both
commutator and approximate-membership hypotheses use the target tolerance `ε` instead of a
smaller `n`-dependent tolerance `δ`: specializing to `ε = 1 / 3` contradicts
`not_exists_uniform_delta_orderZero_perturb`. -/
theorem not_literal_thm2_15_eps :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A]
        [StarOrderedRing A] (B : NonUnitalStarSubalgebra ℂ A) [IsClosed (B : Set A)]
        (φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A) (_ : φ₀.IsContractive)
        (_ : φ₀.IsOrderZero) {x : A} (_ : x ∈ B) (_ : 0 ≤ x) (_ : ‖x‖ ≤ 1),
        (∀ j k : Fin n, ‖φ₀ (CStarMatrix.stdBasis j k) * x -
          x * φ₀ (CStarMatrix.stdBasis j k)‖ < ε) →
        (∀ j k : Fin n, ApproxMemSubalgebra (φ₀ (CStarMatrix.stdBasis j k) * x) ε (B : Set A)) →
        ∃ φ : CStarMatrix (Fin n) (Fin n) ℂ →CP B,
          φ.IsContractive ∧ φ.IsOrderZero ∧
          ∀ z : CStarMatrix (Fin n) (Fin n) ℂ, ‖z‖ ≤ 1 →
            ‖φ₀ z * x - (φ z : A)‖ < ε := by
  intro hlit
  obtain ⟨_, _, h⟩ := hlit (1 / 3) (by norm_num)
  exact not_exists_uniform_delta_orderZero_perturb ⟨1 / 3, by norm_num, h⟩

/-- Public non-vacuity witness for the hypotheses of Theorem 2.15: for every $n \ge 1$ and
$\delta > 0$, there exist a non-trivial $C^*$-algebra $A = \mathrm{M}_2(\mathrm{M}_n(\mathbb{C}))$,
a proper closed $C^*$-subalgebra $B \subsetneq A$, a nonzero order-zero completely positive
contraction $\varphi_0 : \mathrm{M}_n(\mathbb{C}) \to A$, and a nonzero positive contraction
$x \in B_+$ jointly satisfying all hypotheses of Theorem 2.15. -/
theorem orderZero_perturb_hypotheses_nonvacuous (n : ℕ) (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : Type) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
      (B : NonUnitalStarSubalgebra ℂ A) (_ : IsClosed (B : Set A))
      (φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A) (x : A),
      B ≠ ⊤ ∧ φ₀ 1 ≠ 0 ∧ x ≠ 0 ∧
      φ₀.IsContractive ∧ φ₀.IsOrderZero ∧ x ∈ B ∧ 0 ≤ x ∧ x ≤ 1 ∧ ‖x‖ ≤ 1 ∧
      (∀ j k : Fin n, ‖φ₀ (CStarMatrix.stdBasis j k) * x -
        x * φ₀ (CStarMatrix.stdBasis j k)‖ < δ) ∧
      (∀ j k : Fin n,
        ApproxMemSubalgebra (φ₀ (CStarMatrix.stdBasis j k) * x) δ (B : Set A)) := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  let Mn := CStarMatrix (Fin n) (Fin n) ℂ
  let A := CStarMatrix (Fin 2) (Fin 2) Mn
  let B : NonUnitalStarSubalgebra ℂ A :=
    { carrier := { M : A | M 0 1 = 0 ∧ M 1 0 = 0 }
      mul_mem' {X Y} hX hY := by
        refine ⟨?_, ?_⟩
        · change (X * Y) 0 1 = 0
          rw [CStarMatrix.mul_apply, Fin.sum_univ_two, hX.1, hY.1, mul_zero, zero_mul, add_zero]
        · change (X * Y) 1 0 = 0
          rw [CStarMatrix.mul_apply, Fin.sum_univ_two, hX.2, hY.2, mul_zero, zero_mul, add_zero]
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' {X Y} hX hY := ⟨by change X 0 1 + Y 0 1 = 0; rw [hX.1, hY.1, add_zero],
        by change X 1 0 + Y 1 0 = 0; rw [hX.2, hY.2, add_zero]⟩
      smul_mem' r {X} hX := ⟨by change r • X 0 1 = 0; rw [hX.1, smul_zero],
        by change r • X 1 0 = 0; rw [hX.2, smul_zero]⟩
      star_mem' {X} hX := ⟨by change star (X 1 0) = 0; rw [hX.2, star_zero],
        by change star (X 0 1) = 0; rw [hX.1, star_zero]⟩ }
  have hB_closed : IsClosed (B : Set A) := by
    have hent (i j : Fin 2) : Continuous fun M : A ↦ M i j := by
      rw [continuous_iff_continuousAt]; intro M; rw [Metric.continuousAt_iff]
      intro r hr
      refine ⟨r, hr, fun {N} hNM ↦ ?_⟩
      rw [dist_eq_norm, ← CStarMatrix.sub_apply]
      exact (CStarMatrix.norm_entry_le_norm (M := N - M) (i := i) (j := j)).trans_lt
        (by simpa [dist_eq_norm] using hNM)
    exact (isClosed_eq (hent 0 1) continuous_const).inter (isClosed_eq (hent 1 0) continuous_const)
  let π : Mn →⋆ₙₐ[ℂ] A :=
    { toFun z := CStarMatrix.twoByTwo z 0 0 0
      map_zero' := CStarMatrix.twoByTwo_zero
      map_add' x y := by rw [CStarMatrix.twoByTwo_add, add_zero]
      map_mul' x y := by rw [CStarMatrix.twoByTwo_mul]; simp
      map_smul' r x := by
        have h2 : CStarMatrix.twoByTwo (r • x) (0 : Mn) 0 0 =
            r • CStarMatrix.twoByTwo x (0 : Mn) 0 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [CStarMatrix.twoByTwo_apply]
        exact h2
      map_star' x := by rw [CStarMatrix.star_twoByTwo, star_zero] }
  let φ₀ : Mn →CP A := CompletelyPositiveMap.ofNonUnitalStarAlgHom π
  have h1_ne_Mn : (1 : Mn) ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Mn ↦ M 0 0) h0
    change (1 : ℂ) = 0 at h00
    exact one_ne_zero h00
  have hB_ne_top : B ≠ ⊤ := fun htop ↦ by
    have hmem : (CStarMatrix.twoByTwo 0 (1 : Mn) 0 0 : A) ∈ B := htop.symm ▸ trivial
    exact h1_ne_Mn hmem.1
  have hφ0_ne : φ₀ 1 ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : A ↦ M 0 0) h0
    exact h1_ne_Mn h00
  have h1A_ne : (1 : A) ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : A ↦ M 0 0) h0
    exact h1_ne_Mn h00
  have h1_norm : ‖(1 : A)‖ ≤ 1 := by
    have hsq : ‖(1 : A)‖ * ‖(1 : A)‖ = ‖(1 : A)‖ := by
      rw [← CStarRing.norm_star_mul_self, star_one, mul_one]
    nlinarith [norm_nonneg (1 : A)]
  have h1B : (1 : A) ∈ B :=
    ⟨CStarMatrix.one_apply_ne (by decide), CStarMatrix.one_apply_ne (by decide)⟩
  refine ⟨A, inferInstance, inferInstance, inferInstance, B, hB_closed, φ₀, 1,
    hB_ne_top, hφ0_ne, h1A_ne,
    CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom π,
    CompletelyPositiveMap.isOrderZero_ofNonUnitalStarAlgHom π,
    h1B, zero_le_one, le_rfl, h1_norm,
    fun j k ↦ by simpa using hδ,
    fun j k ↦ ?_⟩
  rw [mul_one]
  exact ApproxMemSubalgebra.of_mem
    (show φ₀ (CStarMatrix.stdBasis j k) ∈ (B : Set A) from ⟨rfl, rfl⟩) hδ

end Counterexample

end Papers.arxiv_2310_12548
