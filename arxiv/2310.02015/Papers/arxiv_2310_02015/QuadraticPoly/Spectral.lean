module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Goujaud, Aymeric Dieuleveut,
   Adrien Taylor, "On Fundamental Proof Structures in First-Order Optimization",
   arXiv:2310.02015, https://arxiv.org/abs/2310.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2310_02015.QuadraticPoly.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# First-Order Polynomial Representations and Spectral Bounds

Formalization of the second half of Section 2.1 (*Convex quadratic optimization*) of Baptiste
Goujaud, Aymeric Dieuleveut, and Adrien Taylor, *On Fundamental Proof Structures in First-Order
Optimization* (`arXiv:2310.02015`, `arxiv_version.tex`).

We prove the equivalence between first-order span algorithms (`InFirstOrderSpan`) and stepwise
degree-bounded matrix-polynomial iterations, establish the worst-case spectral bound over
symmetric matrices
`μ I ⪯ H ⪯ L I` together with attainment on diagonal Hessians, derive the resulting worst-case
iterate contraction on `Q_{μ,L}`, and construct a concrete `ℝ²` gradient-descent witness.

## Main declarations

* `Papers.arxiv_2310_02015.inFirstOrderSpan_quadGrad_iff_exists_poly_seq`,
  `Papers.arxiv_2310_02015.inFirstOrderSpan_iff_exists_poly_seq_of_hasFDerivAt`:
  equivalence between first-order span iterates and degree-bounded matrix-polynomial iterates
  `P_t(H)(x_0 - x_⋆)` with `P_t(0) = 1`.
* `Papers.arxiv_2310_02015.norm_aeval_mulVec_le_of_isSymm`,
  `Papers.arxiv_2310_02015.norm_sub_le_of_eq_aeval`,
  `Papers.arxiv_2310_02015.diagonal_posSemidef_bounds_and_norm_aeval_eq`:
  worst-case spectral norm bound for `P(H) v` over `μ I ⪯ H ⪯ L I`, worst-case iterate distance
  bound `‖x t - xStar‖ ≤ B * ‖x 0 - xStar‖`, and diagonal attainment.
* `Papers.arxiv_2310_02015.witnessHessian`, `Papers.arxiv_2310_02015.witnessXStar`,
  `Papers.arxiv_2310_02015.witnessX0`, `Papers.arxiv_2310_02015.witnessGD`,
  `Papers.arxiv_2310_02015.witnessPoly`,
  `Papers.arxiv_2310_02015.witnessGD_inFirstOrderSpan`,
  `Papers.arxiv_2310_02015.witnessPoly_hasStepwiseDegBound`,
  `Papers.arxiv_2310_02015.witnessGD_contraction`:
  concrete non-scalar witness on `EuclideanSpace ℝ (Fin 2)` with `H = diag(1, 3)`.

## Source correspondence

From `arxiv_version.tex` (`arXiv:2310.02015`, Section 2.1):

* Proposition 2.1 and Eq. `(3)`:
  `inFirstOrderSpan_quadGrad_iff_exists_poly_seq`,
  `inFirstOrderSpan_iff_exists_poly_seq_of_hasFDerivAt`.
* Section 2.1 (lines 135–138): `norm_aeval_mulVec_le_of_isSymm`,
  `norm_sub_le_of_eq_aeval`, `diagonal_posSemidef_bounds_and_norm_aeval_eq`,
  `witnessGD_contraction`.

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace Polynomial Matrix

namespace Papers.arxiv_2310_02015

/-! ### Link between first-order algorithms and polynomials -/

section LinkAlgoPoly

variable {d : ℕ}

private lemma aeval_mulVec_X_mul (H : Matrix (Fin d) (Fin d) ℝ) (p : ℝ[X]) (v : Fin d → ℝ) :
    (Polynomial.aeval H (Polynomial.X * p)).mulVec v =
      H.mulVec ((Polynomial.aeval H p).mulVec v) := by
  rw [map_mul, Polynomial.aeval_X, Matrix.mulVec_mulVec]

private noncomputable def buildPolySeq (coeff : (t : ℕ) → Fin (t + 1) → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 =>
    1 + ∑ s : Fin (k + 1), Polynomial.C (coeff k s) * (Polynomial.X * buildPolySeq coeff s.1)

private lemma exists_poly_seq_of_inFirstOrderSpan {H : Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hspan : InFirstOrderSpan (quadGrad H xStar) x) :
    ∃ P : ℕ → ℝ[X], HasStepwiseDegBound P ∧
      ∀ t : ℕ, (x t).ofLp - xStar.ofLp =
          (Polynomial.aeval H (P t)).mulVec ((x 0).ofLp - xStar.ofLp) ∧
        (P t).eval 0 = 1 := by
  classical
  have hstep : ∀ t : ℕ, ∃ c : Fin (t + 1) → ℝ,
      ∑ s : Fin (t + 1), c s • quadGrad H xStar (x s) = x (t + 1) - x 0 := by
    intro t
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).1 (inFirstOrderSpan_iff.1 hspan t)
  choose coeff hcoeff using hstep
  let P : ℕ → ℝ[X] := buildPolySeq coeff
  have hP0 : P 0 = 1 := by simp [P, buildPolySeq]
  have hPsucc : ∀ k : ℕ,
      P (k + 1) = 1 + ∑ s : Fin (k + 1), Polynomial.C (coeff k s) * (Polynomial.X * P s.1) :=
    fun k ↦ by simp [P, buildPolySeq]
  have hdeg : HasStepwiseDegBound P := by
    rw [hasStepwiseDegBound_iff]
    refine ⟨by simp [hP0], fun t ↦ ?_⟩
    rw [hPsucc t]
    set D : ℕ := (Finset.range (t + 1)).sup (fun s ↦ (P s).natDegree)
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    refine max_le (by simp) ?_
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s _ ↦ ?_
    have hs_le : (P s.1).natDegree ≤ D :=
      Finset.le_sup (f := fun s ↦ (P s).natDegree) (Finset.mem_range.2 s.2)
    calc (Polynomial.C (coeff t s) * (Polynomial.X * P s.1)).natDegree
        ≤ (Polynomial.C (coeff t s)).natDegree + (Polynomial.X * P s.1).natDegree :=
          Polynomial.natDegree_mul_le
      _ = (Polynomial.X * P s.1).natDegree := by simp
      _ ≤ Polynomial.X.natDegree + (P s.1).natDegree := Polynomial.natDegree_mul_le
      _ = 1 + (P s.1).natDegree := by simp
      _ ≤ 1 + D := Nat.add_le_add_left hs_le 1
  have hval : ∀ t : ℕ, (x t).ofLp - xStar.ofLp =
      (Polynomial.aeval H (P t)).mulVec ((x 0).ofLp - xStar.ofLp) ∧ (P t).eval 0 = 1 := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      cases t with
      | zero =>
        refine ⟨?_, by simp [hP0]⟩
        simp [hP0]
      | succ k =>
        have heval : (P (k + 1)).eval 0 = 1 := by
          rw [hPsucc k, Polynomial.eval_add, Polynomial.eval_one]
          have hzero :
              Polynomial.eval 0
                (∑ s : Fin (k + 1), Polynomial.C (coeff k s) * (Polynomial.X * P s.1)) = 0 := by
            rw [← Polynomial.coe_evalRingHom, map_sum]
            simp
          rw [hzero, add_zero]
        refine ⟨?_, heval⟩
        have hstep_k :
            (x (k + 1)).ofLp - (x 0).ofLp =
              ∑ s : Fin (k + 1), coeff k s • H.mulVec ((x s.1).ofLp - xStar.ofLp) := by
          have h1 := congrArg WithLp.ofLp (hcoeff k).symm
          simpa [quadGrad_def] using h1
        have hdecomp : (x (k + 1)).ofLp - xStar.ofLp =
            ((x 0).ofLp - xStar.ofLp) + ((x (k + 1)).ofLp - (x 0).ofLp) := by
          ext i
          simp
        rw [hdecomp, hstep_k, hPsucc k, map_add, map_one, map_sum, Matrix.add_mulVec,
          Matrix.one_mulVec, Matrix.sum_mulVec]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          Matrix.one_mul, Matrix.smul_mulVec, aeval_mulVec_X_mul, ← (ih s.1 s.2).1]
  exact ⟨P, hdeg, hval⟩

private lemma poly_sub_one_mul_X_divX {p : ℝ[X]} (hp : p.eval 0 = 1) :
    p - 1 = Polynomial.X * p.divX := by
  have h0 : p.coeff 0 = 1 := by
    simpa [Polynomial.coeff_zero_eq_eval_zero] using hp
  have h := Polynomial.X_mul_divX_add p
  rw [h0, map_one] at h
  exact sub_eq_of_eq_add h.symm

private lemma inFirstOrderSpan_of_exists_poly_seq {H : Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {P : ℕ → ℝ[X]} (hdeg : HasStepwiseDegBound P)
    (hP : ∀ t : ℕ, (x t).ofLp - xStar.ofLp =
        (Polynomial.aeval H (P t)).mulVec ((x 0).ofLp - xStar.ofLp) ∧ (P t).eval 0 = 1) :
    InFirstOrderSpan (quadGrad H xStar) x := by
  rw [inFirstOrderSpan_iff]
  have hdeg' := hasStepwiseDegBound_iff.1 hdeg
  let S : ℕ → Submodule ℝ ℝ[X] := fun t ↦
    Submodule.span ℝ (Set.range fun s : Fin (t + 1) ↦ P s.1)
  have hmono : ∀ t : ℕ, ∀ p : ℝ[X],
      p.natDegree ≤ (Finset.range (t + 1)).sup (fun s ↦ (P s).natDegree) → p ∈ S t := by
    intro t
    induction t with
    | zero =>
      intro p hp
      have hP0_deg : (P 0).natDegree = 0 := hdeg'.1
      have hP0_eq : P 0 = 1 := by
        have hC := Polynomial.eq_C_of_natDegree_eq_zero hP0_deg
        have h1 : (P 0).coeff 0 = 1 := by
          simpa [Polynomial.coeff_zero_eq_eval_zero] using (hP 0).2
        simpa [h1] using hC
      have hp_deg : p.natDegree = 0 := by
        simpa [hP0_deg] using hp
      have hp_eq : p = (p.coeff 0) • P 0 := by
        rw [hP0_eq, Algebra.smul_def, mul_one]
        exact Polynomial.eq_C_of_natDegree_eq_zero hp_deg
      rw [hp_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩)
    | succ k ih =>
      set Dk : ℕ := (Finset.range (k + 1)).sup (fun s ↦ (P s).natDegree)
      set Dk1 : ℕ := (Finset.range (k + 2)).sup (fun s ↦ (P s).natDegree)
      have hDk1_eq : Dk1 = max Dk (P (k + 1)).natDegree := by
        simp [Dk, Dk1, Finset.range_add_one, Finset.sup_insert, max_comm]
      have hSk_le : S k ≤ S (k + 1) := by
        refine Submodule.span_mono ?_
        rintro q ⟨s, rfl⟩
        exact ⟨s.castSucc, rfl⟩
      have hPk1_mem : P (k + 1) ∈ S (k + 1) :=
        Submodule.subset_span ⟨Fin.last (k + 1), rfl⟩
      intro p hp
      by_cases hle : (P (k + 1)).natDegree ≤ Dk
      · have hDk1 : Dk1 = Dk := by
          rw [hDk1_eq]
          exact max_eq_left hle
        rw [hDk1] at hp
        exact hSk_le (ih p hp)
      · have hPk1_eq : (P (k + 1)).natDegree = Dk + 1 := by
          have hgt : Dk + 1 ≤ (P (k + 1)).natDegree := Nat.succ_le_of_lt (Nat.lt_of_not_ge hle)
          have hub : (P (k + 1)).natDegree ≤ 1 + Dk := hdeg'.2 k
          omega
        have hDk1 : Dk1 = Dk + 1 := by
          rw [hDk1_eq, hPk1_eq]
          exact max_eq_right (Nat.le_succ Dk)
        rw [hDk1] at hp
        have hlead_ne : (P (k + 1)).leadingCoeff ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.2
            (poly_ne_zero_of_eval_zero_eq_one (hP (k + 1)).2)
        set a : ℝ := p.coeff (Dk + 1) / (P (k + 1)).leadingCoeff
        set r : ℝ[X] := p - a • P (k + 1)
        have hr_deg : r.natDegree ≤ Dk := by
          by_cases hr0 : r = 0
          · simp [hr0]
          · refine Nat.le_of_lt_succ ?_
            have hr_le : r.natDegree ≤ Dk + 1 := by
              refine (Polynomial.natDegree_sub_le _ _).trans (max_le hp ?_)
              exact (Polynomial.natDegree_smul_le _ _).trans hPk1_eq.le
            have hr_ne : r.natDegree ≠ Dk + 1 := by
              intro hEq
              have hcoeff_zero : r.coeff (Dk + 1) = 0 := by
                simp only [r, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply,
                  smul_eq_mul, a]
                have hlc : (P (k + 1)).coeff (Dk + 1) = (P (k + 1)).leadingCoeff := by
                  rw [← hPk1_eq, Polynomial.coeff_natDegree]
                rw [hlc, div_mul_cancel₀ _ hlead_ne, sub_self]
              have hlc_ne : r.coeff (Dk + 1) ≠ 0 := by
                rw [← hEq]
                exact Polynomial.leadingCoeff_ne_zero.2 hr0
              exact hlc_ne hcoeff_zero
            omega
        have hr_mem : r ∈ S (k + 1) := hSk_le (ih r hr_deg)
        have hp_eq : p = r + a • P (k + 1) := by
          simp [r]
        rw [hp_eq]
        exact Submodule.add_mem _ hr_mem (Submodule.smul_mem _ a hPk1_mem)
  intro t
  set Q : ℝ[X] := (P (t + 1)).divX
  have hQ_deg : Q.natDegree ≤ (Finset.range (t + 1)).sup (fun s ↦ (P s).natDegree) := by
    have hdiv : Q.natDegree = (P (t + 1)).natDegree - 1 :=
      Polynomial.natDegree_divX_eq_natDegree_tsub_one (p := P (t + 1))
    have hstep := hdeg'.2 t
    omega
  have hQ_mem : Q ∈ S t := hmono t Q hQ_deg
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hQ_mem
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨c, ?_⟩
  apply WithLp.ofLp_injective 2
  have hsub : (x (t + 1) - x 0).ofLp =
      ((x (t + 1)).ofLp - xStar.ofLp) - ((x 0).ofLp - xStar.ofLp) := by
    ext i
    simp
  have hP0_eq : P 0 = 1 := by
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg'.1
    have h1 : (P 0).coeff 0 = 1 := by
      simpa [Polynomial.coeff_zero_eq_eval_zero] using (hP 0).2
    simpa [h1] using hC
  have hx0_sub : (x (t + 1) - x 0).ofLp =
      (Polynomial.aeval H (P (t + 1) - 1)).mulVec ((x 0).ofLp - xStar.ofLp) := by
    rw [hsub, (hP (t + 1)).1, (hP 0).1, hP0_eq, map_sub, Matrix.sub_mulVec]
    simp
  rw [hx0_sub, poly_sub_one_mul_X_divX (hP (t + 1)).2]
  change (∑ i : Fin (t + 1), c i • quadGrad H xStar (x i.1)).ofLp =
    (Polynomial.aeval H (Polynomial.X * Q)).mulVec ((x 0).ofLp - xStar.ofLp)
  rw [← hc, aeval_mulVec_X_mul, map_sum, Matrix.sum_mulVec, Matrix.mulVec_sum]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, quadGrad_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, (hP s.1).1]

/-- **Equivalence between first-order algorithms and polynomial sequences** (valid for any matrix
`H : Matrix (Fin d) (Fin d) ℝ`, without requiring positive semidefiniteness): an iterate sequence
`x : ℕ → EuclideanSpace ℝ (Fin d)` lies in the first-order span of `quadGrad H xStar` if and only
if there exists a stepwise degree-bounded sequence of real polynomials `P` with `P t (0) = 1`
such that `x t - xStar = P t (H) (x 0 - xStar)` for all `t`. -/
theorem inFirstOrderSpan_quadGrad_iff_exists_poly_seq (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    InFirstOrderSpan (quadGrad H xStar) x ↔
      ∃ P : ℕ → ℝ[X], HasStepwiseDegBound P ∧
        ∀ t : ℕ, (x t).ofLp - xStar.ofLp =
            (Polynomial.aeval H (P t)).mulVec ((x 0).ofLp - xStar.ofLp) ∧
          (P t).eval 0 = 1 :=
  ⟨exists_poly_seq_of_inFirstOrderSpan, fun ⟨_, hdeg, hP⟩ ↦
    inFirstOrderSpan_of_exists_poly_seq hdeg hP⟩

/-- Specialization of the first-order polynomial equivalence to any positive semidefinite quadratic
objective `quadObj H xStar fStar` and any gradient field `g` realizing its Fréchet derivative. -/
theorem inFirstOrderSpan_iff_exists_poly_seq_of_hasFDerivAt {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) (xStar : EuclideanSpace ℝ (Fin d)) (fStar : ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ z, HasFDerivAt (quadObj H xStar fStar) (innerSL ℝ (g z)) z)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    InFirstOrderSpan g x ↔
      ∃ P : ℕ → ℝ[X], HasStepwiseDegBound P ∧
        ∀ t : ℕ, (x t).ofLp - xStar.ofLp =
            (Polynomial.aeval H (P t)).mulVec ((x 0).ofLp - xStar.ofLp) ∧
          (P t).eval 0 = 1 := by
  have hg_eq : g = quadGrad H xStar := by
    funext z
    have hsymm : H.IsSymm := Matrix.isHermitian_iff_isSymm.1 hH.isHermitian
    have huniq := (hg z).unique (hasFDerivAt_quadObj hsymm xStar fStar z)
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective huniq
  rw [hg_eq]
  exact inFirstOrderSpan_quadGrad_iff_exists_poly_seq H xStar x

end LinkAlgoPoly

/-! ### Worst-case quadratic spectral bound and tightness -/

section SpectralBound

variable {d : ℕ}

private lemma spec_dotProduct_mulVec_comm {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (u v : Fin d → ℝ) :
    dotProduct u (H.mulVec v) = dotProduct v (H.mulVec u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH.eq, dotProduct_comm]

private lemma spec_dotProduct_one (v : EuclideanSpace ℝ (Fin d)) :
    dotProduct v.ofLp ((1 : Matrix (Fin d) (Fin d) ℝ).mulVec v.ofLp) = ‖v‖ ^ 2 := by
  rw [Matrix.one_mulVec, EuclideanSpace.real_norm_sq_eq, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma spec_posSemidef_nonneg {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    (v : Fin d → ℝ) : 0 ≤ dotProduct v (A.mulVec v) := by
  simpa using hA.dotProduct_mulVec_nonneg v

private lemma aeval_mulVec_eigenvector {H : Matrix (Fin d) (Fin d) ℝ}
    {v : Fin d → ℝ} {r : ℝ} (hv : H.mulVec v = r • v) (P : ℝ[X]) :
    (Polynomial.aeval H P).mulVec v = P.eval r • v := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec]
    have hpow : ∀ k : ℕ, (H ^ k).mulVec v = r ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ]
    rw [hpow n, smul_smul]

private lemma aeval_isSymm {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) (P : ℝ[X]) :
    (Polynomial.aeval H P).IsSymm := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    have hpow : ∀ k : ℕ, (H ^ k).IsSymm := by
      intro k
      induction k with
      | zero => simp [Matrix.IsSymm]
      | succ k ih =>
        rw [Matrix.IsSymm, pow_succ, Matrix.transpose_mul, ih.eq, hH.eq, ← pow_succ', pow_succ]
    exact (hpow n).smul a

/-- **Worst-case quadratic spectral bound:** if `H` is symmetric with `μ • 1 ⪯ H ⪯ L • 1`, and
`|P(λ)| ≤ B` for every `λ ∈ [μ, L]`, then `‖P(H) v‖ ≤ B * ‖v‖` for every
`v : EuclideanSpace ℝ (Fin d)`. -/
theorem norm_aeval_mulVec_le_of_isSymm {H : Matrix (Fin d) (Fin d) ℝ} {μ L B : ℝ}
    (hH_symm : H.IsSymm)
    (hμ : (H - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hL : (L • (1 : Matrix (Fin d) (Fin d) ℝ) - H).PosSemidef)
    (P : ℝ[X]) (hB : ∀ r ∈ Set.Icc μ L, |P.eval r| ≤ B) (v : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 ((Polynomial.aeval H P).mulVec v.ofLp)‖ ≤ B * ‖v‖ := by
  have hH_herm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.2 hH_symm
  let b := hH_herm.eigenvectorBasis
  have hmem : ∀ i : Fin d, hH_herm.eigenvalues i ∈ Set.Icc μ L := by
    intro i
    have hbv : H.mulVec (b i).ofLp = hH_herm.eigenvalues i • (b i).ofLp :=
      hH_herm.mulVec_eigenvectorBasis i
    have hbb : dotProduct (b i).ofLp (b i).ofLp = 1 := by
      have h1 := spec_dotProduct_one (b i)
      rw [Matrix.one_mulVec, b.orthonormal.1 i, one_pow] at h1
      exact h1
    have hlow : μ ≤ hH_herm.eigenvalues i := by
      have hpsd := spec_posSemidef_nonneg hμ (b i).ofLp
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        hbv, dotProduct_smul, smul_eq_mul, Matrix.one_mulVec, hbb, mul_one, mul_one] at hpsd
      linarith
    have hhigh : hH_herm.eigenvalues i ≤ L := by
      have hpsd := spec_posSemidef_nonneg hL (b i).ofLp
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        hbv, dotProduct_smul, smul_eq_mul, Matrix.one_mulVec, hbb, mul_one, mul_one] at hpsd
      linarith
    exact ⟨hlow, hhigh⟩
  by_cases hd : d = 0
  · subst hd
    have hv0 : v = 0 := Subsingleton.elim v 0
    simp [hv0]
  · have hi0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
    have hB_nonneg : 0 ≤ B := (abs_nonneg _).trans (hB _ (hmem hi0))
    have hP_symm : (Polynomial.aeval H P).IsSymm := aeval_isSymm hH_symm P
    have hinner : ∀ i : Fin d,
        ⟪b i, WithLp.toLp 2 ((Polynomial.aeval H P).mulVec v.ofLp)⟫ =
          P.eval (hH_herm.eigenvalues i) * ⟪b i, v⟫ := by
      intro i
      have hPb : (Polynomial.aeval H P).mulVec (b i).ofLp =
          P.eval (hH_herm.eigenvalues i) • (b i).ofLp :=
        aeval_mulVec_eigenvector (hH_herm.mulVec_eigenvectorBasis i) P
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
      rw [dotProduct_comm ((Polynomial.aeval H P).mulVec v.ofLp),
        spec_dotProduct_mulVec_comm hP_symm (b i).ofLp, hPb, dotProduct_smul, smul_eq_mul,
        dotProduct_comm]
    have hsq : ‖WithLp.toLp 2 ((Polynomial.aeval H P).mulVec v.ofLp)‖ ^ 2 ≤ (B * ‖v‖) ^ 2 := by
      rw [← b.sum_sq_inner_right (WithLp.toLp 2 ((Polynomial.aeval H P).mulVec v.ofLp)), mul_pow,
        ← b.sum_sq_inner_right v, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hinner i, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have habs : |P.eval (hH_herm.eigenvalues i)| ≤ B := hB _ (hmem i)
      have hsq_abs : |P.eval (hH_herm.eigenvalues i)| ^ 2 ≤ B ^ 2 :=
        sq_le_sq.2 (by rwa [abs_of_nonneg hB_nonneg, abs_abs])
      simpa [sq_abs] using hsq_abs
    exact le_of_sq_le_sq hsq (mul_nonneg hB_nonneg (norm_nonneg v))

/-- Worst-case iterate distance bound on `Q_{μ,L}`: if `x t - xStar = P_t(H)(x 0 - xStar)` and
`|P_t(r)| ≤ B` on `[μ, L]`, then `‖x t - xStar‖ ≤ B * ‖x 0 - xStar‖`. -/
theorem norm_sub_le_of_eq_aeval {H : Matrix (Fin d) (Fin d) ℝ} {μ L B : ℝ}
    (hH_symm : H.IsSymm)
    (hμ : (H - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hL : (L • (1 : Matrix (Fin d) (Fin d) ℝ) - H).PosSemidef)
    {xStar : EuclideanSpace ℝ (Fin d)} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {P : ℕ → ℝ[X]} {t : ℕ} (ht : (x t).ofLp - xStar.ofLp =
      (Polynomial.aeval H (P t)).mulVec ((x 0).ofLp - xStar.ofLp))
    (hB : ∀ r ∈ Set.Icc μ L, |(P t).eval r| ≤ B) :
    ‖x t - xStar‖ ≤ B * ‖x 0 - xStar‖ := by
  have hvec : x t - xStar =
      WithLp.toLp 2 ((Polynomial.aeval H (P t)).mulVec (x 0 - xStar).ofLp) := by
    apply WithLp.ofLp_injective 2
    simpa using ht
  rw [hvec]
  exact norm_aeval_mulVec_le_of_isSymm hH_symm hμ hL (P t) hB (x 0 - xStar)

/-- **Tightness of the worst-case spectral bound:** for any `r ∈ [μ, L]`, the scalar diagonal matrix
`H = diag(r, ..., r)` satisfies `μ • 1 ⪯ H ⪯ L • 1` and attains `‖P(H) v‖ = |P(r)| * ‖v‖` for
every `P : ℝ[X]` and `v : EuclideanSpace ℝ (Fin d)`. -/
theorem diagonal_posSemidef_bounds_and_norm_aeval_eq {μ L r : ℝ} (hr : r ∈ Set.Icc μ L)
    (P : ℝ[X]) (v : EuclideanSpace ℝ (Fin d)) :
    let H : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun _ ↦ r
    (H - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
      (L • (1 : Matrix (Fin d) (Fin d) ℝ) - H).PosSemidef ∧
      ‖WithLp.toLp 2 ((Polynomial.aeval H P).mulVec v.ofLp)‖ = |P.eval r| * ‖v‖ := by
  intro H
  have hHμ : H - μ • (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal fun _ ↦ r - μ := by
    ext i j
    simp [H, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  have hLH : L • (1 : Matrix (Fin d) (Fin d) ℝ) - H = Matrix.diagonal fun _ ↦ L - r := by
    ext i j
    simp [H, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  have hHv : H.mulVec v.ofLp = r • v.ofLp := by
    ext i
    simp [H, Matrix.mulVec_diagonal]
  refine ⟨?_, ?_, ?_⟩
  · rw [hHμ]
    exact Matrix.PosSemidef.diagonal fun _ ↦ sub_nonneg.2 hr.1
  · rw [hLH]
    exact Matrix.PosSemidef.diagonal fun _ ↦ sub_nonneg.2 hr.2
  · rw [aeval_mulVec_eigenvector hHv P, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

end SpectralBound

/-! ### Concrete non-scalar intended-domain witness in `ℝ²` -/

section ConcreteWitness

/-- Non-scalar diagonal positive definite Hessian `diag(1, 3)` on `ℝ²` (`μ = 1, L = 3`). -/
@[nolint defsWithUnderscore]
def witnessHessian : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 3]

/-- Minimizer `xStar = (1, -1)` for the `ℝ²` witness quadratic objective. -/
@[nolint defsWithUnderscore]
def witnessXStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, -1]

/-- Initial iterate `x₀ = (2, 1)` for the `ℝ²` fixed-step gradient descent witness. -/
@[nolint defsWithUnderscore]
def witnessX0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2, 1]

/-- Fixed-step gradient descent iterates with step size `1 / 2` on `witnessHessian` starting from
`witnessX0`: `x (t + 1) = x t - (1 / 2) • quadGrad witnessHessian witnessXStar (x t)`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessGD : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => witnessX0
  | t + 1 => witnessGD t - (1 / 2 : ℝ) • quadGrad witnessHessian witnessXStar (witnessGD t)

/-- Associated gradient-descent residual polynomials `P_t(X) = (1 - (1 / 2) X) ^ t`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessPoly (t : ℕ) : ℝ[X] :=
  (1 - Polynomial.C (1 / 2 : ℝ) * Polynomial.X) ^ t

/-- Definitional formula for `witnessHessian`. -/
theorem witnessHessian_def : witnessHessian = Matrix.diagonal ![1, 3] := by
  unfold witnessHessian
  rfl

/-- Definitional formula for `witnessPoly`. -/
theorem witnessPoly_def (t : ℕ) :
    witnessPoly t = (1 - Polynomial.C (1 / 2 : ℝ) * Polynomial.X) ^ t := by
  unfold witnessPoly
  rfl

/-- `witnessHessian` is `1`-strongly convex and `3`-smooth (`1 • I ⪯ H ⪯ 3 • I`). -/
theorem witnessHessian_bounds :
    witnessHessian.IsSymm ∧
      (witnessHessian - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
      ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - witnessHessian).PosSemidef := by
  have hsymm : witnessHessian.IsSymm := by
    rw [witnessHessian]
    exact Matrix.isSymm_diagonal _
  have hsub1 :
      witnessHessian - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessHessian]
    norm_num
  have hsub3 :
      (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - witnessHessian =
        Matrix.diagonal ![2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessHessian]
    norm_num
  refine ⟨hsymm, ?_, ?_⟩
  · rw [hsub1]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  · rw [hsub3]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num

/-- The fixed-step gradient descent witness satisfies `InFirstOrderSpan`. -/
theorem witnessGD_inFirstOrderSpan :
    InFirstOrderSpan (quadGrad witnessHessian witnessXStar) witnessGD := by
  rw [inFirstOrderSpan_iff]
  intro t
  induction t with
  | zero =>
    have hstep : witnessGD 1 - witnessGD 0 =
        (-(1 / 2 : ℝ)) • quadGrad witnessHessian witnessXStar (witnessGD 0) := by
      simp [witnessGD, sub_eq_add_neg]
    rw [hstep]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩)
  | succ k ih =>
    have hmono :
        Submodule.span ℝ
            (Set.range fun s : Fin (k + 1) ↦
              quadGrad witnessHessian witnessXStar (witnessGD s)) ≤
          Submodule.span ℝ
            (Set.range fun s : Fin (k + 2) ↦
              quadGrad witnessHessian witnessXStar (witnessGD s)) := by
      refine Submodule.span_mono ?_
      rintro v ⟨s, rfl⟩
      exact ⟨s.castSucc, rfl⟩
    have hdecomp : witnessGD (k + 2) - witnessGD 0 =
        (witnessGD (k + 1) - witnessGD 0) +
          (-(1 / 2 : ℝ)) • quadGrad witnessHessian witnessXStar (witnessGD (k + 1)) := by
      have hstep : witnessGD (k + 2) =
          witnessGD (k + 1) -
            (1 / 2 : ℝ) • quadGrad witnessHessian witnessXStar (witnessGD (k + 1)) := rfl
      rw [hstep, neg_smul]
      abel
    rw [hdecomp]
    refine Submodule.add_mem _ (hmono ih) ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last (k + 1), rfl⟩)

/-- Each `witnessPoly t` evaluates to `1` at `0`. -/
@[simp, grind =]
theorem witnessPoly_eval_zero (t : ℕ) : (witnessPoly t).eval 0 = 1 := by
  simp [witnessPoly]

/-- The degree of `witnessPoly t` is exactly `t`. -/
@[simp]
theorem witnessPoly_natDegree (t : ℕ) : (witnessPoly t).natDegree = t := by
  rw [witnessPoly, Polynomial.natDegree_pow]
  have h1 : (1 - Polynomial.C (1 / 2 : ℝ) * Polynomial.X).natDegree = 1 := by
    have hrewrite :
        (1 : ℝ[X]) - Polynomial.C (1 / 2 : ℝ) * Polynomial.X =
          Polynomial.C (-(1 / 2 : ℝ)) * Polynomial.X + Polynomial.C (1 : ℝ) := by
      rw [map_neg, map_one]
      ring
    rw [hrewrite, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (by norm_num)]
  rw [h1, mul_one]

/-- The sequence `witnessPoly` satisfies `HasStepwiseDegBound`. -/
theorem witnessPoly_hasStepwiseDegBound : HasStepwiseDegBound witnessPoly := by
  rw [hasStepwiseDegBound_iff]
  refine ⟨by simp, fun t ↦ ?_⟩
  rw [witnessPoly_natDegree (t + 1)]
  have hle : t ≤ (Finset.range (t + 1)).sup (fun s ↦ (witnessPoly s).natDegree) := by
    have := Finset.le_sup (f := fun s ↦ (witnessPoly s).natDegree)
      (Finset.mem_range.2 (Nat.lt_succ_self t))
    simpa using this
  omega

/-- Exact polynomial representation of the `ℝ²` gradient-descent residual:
`witnessGD t - witnessXStar = witnessPoly t (witnessHessian) (witnessX0 - witnessXStar)`. -/
theorem witnessGD_sub_eq_aeval (t : ℕ) :
    (witnessGD t).ofLp - witnessXStar.ofLp =
      (Polynomial.aeval witnessHessian (witnessPoly t)).mulVec
        (witnessX0.ofLp - witnessXStar.ofLp) := by
  induction t with
  | zero =>
    simp [witnessGD, witnessPoly]
  | succ k ih =>
    have hrec : (witnessGD (k + 1)).ofLp - witnessXStar.ofLp =
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • witnessHessian).mulVec
          ((witnessGD k).ofLp - witnessXStar.ofLp) := by
      simp only [witnessGD, quadGrad_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      ext i
      simp
      ring
    rw [hrec, ih, Matrix.mulVec_mulVec]
    have hmat :
        Polynomial.aeval witnessHessian (witnessPoly (k + 1)) =
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • witnessHessian) *
            Polynomial.aeval witnessHessian (witnessPoly k) := by
      rw [witnessPoly, pow_succ', map_mul, map_sub, map_one, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
        witnessPoly]
    rw [hmat]

/-- Exact `(1 / 2) ^ t` linear contraction bound for the `ℝ²` fixed-step gradient descent witness,
derived via `norm_aeval_mulVec_le_of_isSymm`. -/
theorem witnessGD_contraction (t : ℕ) :
    ‖witnessGD t - witnessXStar‖ ≤ (1 / 2 : ℝ) ^ t * ‖witnessX0 - witnessXStar‖ := by
  obtain ⟨hsymm, hμ, hL⟩ := witnessHessian_bounds
  refine norm_sub_le_of_eq_aeval (x := witnessGD) (P := witnessPoly) (t := t) hsymm hμ hL
    (witnessGD_sub_eq_aeval t) fun r hr ↦ ?_
  rw [witnessPoly, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ t
  rw [abs_le]
  constructor <;> linarith [hr.1, hr.2]

end ConcreteWitness

end Papers.arxiv_2310_02015
