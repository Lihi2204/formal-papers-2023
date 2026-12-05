module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Haubold, Sven Beuchler, Joachim
   Schöberl, "High Order Biorthogonal Functions in \({H}\)(curl)", arXiv:2310.06986,
   https://arxiv.org/abs/2310.06986, DOI: https://doi.org/10.1137/23m1606794. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2310_06986.TetrahedronCurlAux

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Polynomial

/-!
# Tetrahedral `H(curl)` Biorthogonal Dual Basis, Projection, Remarks, and Counterexamples

Formalizes the second half of Section 4.3 (`main.tex:769-888`) and the tetrahedral `H(curl)`
Petrov--Galerkin instantiation of Section 5 (`sec:Con`, `main.tex:924-939`) of `arXiv:2310.06986`
under standard Lean axioms:

* Repaired type-IV dual field `tetDualBIV` (`main.tex:877`) and normalized tetrahedral dual basis
  `tetCurlDualI`, `tetCurlDualII`, `tetCurlDualIII`, `tetCurlDualIV` (`main.tex:773-776`).
* All 16 biorthogonality pairings between `tetCurlBasisI`--`tetCurlBasisIV` and
  `tetCurlDualI`--`tetCurlDualIV` (Lemma 4.12).
* Finite index type `TetCurlIdx p`, bundled primal/dual families in `contOnSubmodule refTetrahedron
  Vec3`, tangential boundary trace vanishing, Petrov--Galerkin projection `tetCurlProj` with
  idempotence, variational characterization, uniqueness, and linear independence.
* Remark 4.13 minimal-index threshold and sub-minimal non-polynomiality / discontinuity /
  unboundedness (`remark_minimal_jacobi_index_threshold`,
  `remark_minimal_jacobi_index_singularity`), Remark 4.14 reduced coefficients and reduced
  biorthogonal pairing (`tetRedDivisor`, `remark_414_reduced_coefficients`,
  `remark_414_reduced_biorthogonal`), and compiling genuine-carrier counterexamples to literal
  displays at `main.tex:630, 750, 776, 780, 841, 844, 860, 871, 877, 887`.

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_06986

open Polynomial MeasureTheory Set

private lemma contPoly2 (P : ℝ[X]) : Continuous (fun p : Vec3 ↦ P.eval (p 2)) :=
  P.continuous.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2)

private def toContTet {f : Vec3 → Vec3} (hf : ContinuousOn f refTetrahedron) :
    contOnSubmodule refTetrahedron Vec3 :=
  ⟨f, mem_contOnSubmodule_iff.mpr hf⟩

private lemma half_sub_pow_add2' {a b c : ℕ} (h : c = 2 + a + b) (z : ℝ) :
    ((1 - z) / 2) ^ c = ((1 - z) / 2) ^ 2 * (((1 - z) / 2) ^ a * ((1 - z) / 2) ^ b) := by
  rw [h, pow_add, pow_add]; ring

private lemma l2InnerVec_tet_zero_of_duffy' {u v : Vec3 → Vec3}
    (hu : ContinuousOn u refTetrahedron) (hv : ContinuousOn v refTetrahedron)
    {f g h : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (hh : ContinuousOn h (Icc (-1) 1))
    (hfgh : ∀ η ∈ Ioo (-1 : ℝ) 1, ∀ χ ∈ Ioo (-1 : ℝ) 1, ∀ z ∈ Ioo (-1 : ℝ) 1,
      inner ℝ (u (duffyTet η χ z)) (v (duffyTet η χ z)) = f η * g χ * h z)
    (hη : ∫ η in (-1 : ℝ)..1, f η = 0) : l2InnerVec refTetrahedron u v = 0 := by
  rw [l2InnerVec_def, integral_refTetrahedron_duffy_mul (hu.inner hv) hf hg hh hfgh, hη, zero_mul,
    zero_mul]

private lemma integral_half_one_sub_pow (n : ℕ) :
    ∫ z in (-1 : ℝ)..1, ((1 - z) / 2) ^ n = 2 / ((n : ℝ) + 1) := by
  let F (z : ℝ) : ℝ := -(2 / ((n : ℝ) + 1)) * ((1 - z) / 2) ^ (n + 1)
  have hF : ∀ z ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (((1 - z) / 2) ^ n) z := fun z _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) / 2) (-1 / 2) z := by
      simpa using (((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).div_const 2)
    have hpow := ((hasDerivAt_pow (n + 1) ((1 - z) / 2)).comp z hlin).const_mul
      (-(2 / ((n : ℝ) + 1)))
    refine hpow.congr_deriv ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((((continuous_const.sub continuous_id).div_const 2).pow n).intervalIntegrable (-1) 1)]
  dsimp [F]; norm_num

private lemma integral_half_one_sub_pow_mul_one_add (n : ℕ) :
    ∫ z in (-1 : ℝ)..1, ((1 - z) / 2) ^ n * (1 + z) =
      2 * (2 / ((n : ℝ) + 1)) - 2 * (2 / ((n : ℝ) + 2)) := by
  have heq : (fun z : ℝ ↦ ((1 - z) / 2) ^ n * (1 + z)) =
      fun z ↦ 2 * ((1 - z) / 2) ^ n - 2 * ((1 - z) / 2) ^ (n + 1) := by
    ext z; ring
  have hc (k : ℕ) : IntervalIntegrable (fun z : ℝ ↦ 2 * ((1 - z) / 2) ^ k) volume (-1) 1 :=
    (continuous_const.mul
      (((continuous_const.sub continuous_id).div_const 2).pow k)).intervalIntegrable (-1) 1
  rw [heq, intervalIntegral.integral_sub (hc n) (hc (n + 1)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_half_one_sub_pow n, integral_half_one_sub_pow (n + 1)]
  push_cast; ring

private lemma integral_poly6 (a0 a1 a2 a3 a4 a5 a6 : ℝ) :
    ∫ t in (-1 : ℝ)..1,
        (a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4 + a5 * t ^ 5 + a6 * t ^ 6) =
      2 * (a0 + a2 / 3 + a4 / 5 + a6 / 7) := by
  let F (t : ℝ) : ℝ := a0 * t + a1 / 2 * t ^ 2 + a2 / 3 * t ^ 3 + a3 / 4 * t ^ 4 +
    a4 / 5 * t ^ 5 + a5 / 6 * t ^ 6 + a6 / 7 * t ^ 7
  have hF : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F (a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4 +
        a5 * t ^ 5 + a6 * t ^ 6) t := fun t _ ↦
    (((((((hasDerivAt_id t).const_mul a0).add ((hasDerivAt_pow 2 t).const_mul (a1 / 2))).add
      ((hasDerivAt_pow 3 t).const_mul (a2 / 3))).add
      ((hasDerivAt_pow 4 t).const_mul (a3 / 4))).add
      ((hasDerivAt_pow 5 t).const_mul (a4 / 5))).add
      ((hasDerivAt_pow 6 t).const_mul (a5 / 6))).add
      ((hasDerivAt_pow 7 t).const_mul (a6 / 7)) |>.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((by fun_prop :
    Continuous (fun t : ℝ ↦ a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4 +
      a5 * t ^ 5 + a6 * t ^ 6)).intervalIntegrable (-1) 1)]
  norm_num [F]; ring

/-! ### 1. Repaired Type-IV Auxiliary Dual and Normalized Tetrahedral Dual Basis -/

/-- Repaired unnormalized type-IV tetrahedral dual vector field
`B_{1mn}^{\mathrm{rep}}(x, y, z) = (P_{m-1}^{(2,1)}(2y/(1-z)) ((1-z)/2)^{m-1}
P_{n-1}^{(2m+2,1)}(z), 0, 0)` (repairing `main.tex:877`, which evaluates at `y` instead of
`2y/(1-z)`). -/
noncomputable def tetDualBIV (m n : ℕ) (p : Vec3) : Vec3 :=
  vec3 ((Polynomial.jacobiPoly ℝ 2 1 (m - 1)).eval (2 * p 1 / (1 - p 2)) *
    ((1 - p 2) / 2) ^ (m - 1) *
    (Polynomial.jacobiPoly ℝ (2 * (m : ℝ) + 2) 1 (n - 1)).eval (p 2)) 0 0
/-- Definitional formula for `tetDualBIV`. -/
theorem tetDualBIV_def (m n : ℕ) (p : Vec3) : tetDualBIV m n p =
    vec3 ((Polynomial.jacobiPoly ℝ 2 1 (m - 1)).eval (2 * p 1 / (1 - p 2)) *
      ((1 - p 2) / 2) ^ (m - 1) *
      (Polynomial.jacobiPoly ℝ (2 * (m : ℝ) + 2) 1 (n - 1)).eval (p 2)) 0 0 := by rfl
/-- Continuity of `tetDualBIV m n` on `refTetrahedron`. -/
theorem continuousOn_tetDualBIV (m n : ℕ) : ContinuousOn (tetDualBIV m n) refTetrahedron :=
  ContinuousOn.vec3
    ((continuousOn_refTetrahedron_scale_y (Polynomial.natDegree_jacobiPoly_le ℝ 2 1 (m - 1))).mul
      (contPoly2 _).continuousOn)
    continuousOn_const continuousOn_const
/-- Duffy coordinate evaluation of `tetDualBIV`. -/
theorem tetDualBIV_duffy (m n : ℕ) {η χ z : ℝ} (hz : z ≠ 1) :
    tetDualBIV m n (duffyTet η χ z) =
      vec3 ((Polynomial.jacobiPoly ℝ 2 1 (m - 1)).eval χ * ((1 - z) / 2) ^ (m - 1) *
        (Polynomial.jacobiPoly ℝ (2 * (m : ℝ) + 2) 1 (n - 1)).eval z) 0 0 := by
  rw [tetDualBIV, two_mul_duffyTet_div hz, duffyTet_two]

/-- Normalized type-I tetrahedral `H(\mathrm{curl})` dual function `b_{lmn}^{\blacktriangle, I}`
(`main.tex:773`). -/
noncomputable def tetCurlDualI (l m n : ℕ) : Vec3 → Vec3 :=
  (1 / 2 : ℝ) • (tetAlpha2 l m n • tetDualC l m n + tetAlpha3 l m n • tetDualD l m n)
/-- Definitional formula for `tetCurlDualI`. -/
theorem tetCurlDualI_def (l m n : ℕ) (p : Vec3) : tetCurlDualI l m n p =
    (1 / 2 : ℝ) • (tetAlpha2 l m n • tetDualC l m n p +
      tetAlpha3 l m n • tetDualD l m n p) := by rfl

/-- Normalized type-II tetrahedral `H(\mathrm{curl})` dual function `b_{lmn}^{\blacktriangle, II}`
(`main.tex:774`). -/
noncomputable def tetCurlDualII (l m n : ℕ) : Vec3 → Vec3 :=
  (1 / 2 : ℝ) • (tetAlpha1 l m n • tetDualB l m n - tetAlpha2 l m n • tetDualC l m n)
/-- Definitional formula for `tetCurlDualII`. -/
theorem tetCurlDualII_def (l m n : ℕ) (p : Vec3) : tetCurlDualII l m n p =
    (1 / 2 : ℝ) • (tetAlpha1 l m n • tetDualB l m n p -
      tetAlpha2 l m n • tetDualC l m n p) := by rfl

/-- Normalized type-III tetrahedral `H(\mathrm{curl})` dual function
`b_{lmn}^{\blacktriangle, III}` (`main.tex:775`). -/
noncomputable def tetCurlDualIII (l m n : ℕ) : Vec3 → Vec3 :=
  (1 / 2 : ℝ) • (tetAlpha1 l m n • tetDualB l m n - tetAlpha3 l m n • tetDualD l m n)
/-- Definitional formula for `tetCurlDualIII`. -/
theorem tetCurlDualIII_def (l m n : ℕ) (p : Vec3) : tetCurlDualIII l m n p =
    (1 / 2 : ℝ) • (tetAlpha1 l m n • tetDualB l m n p -
      tetAlpha3 l m n • tetDualD l m n p) := by rfl

/-- Normalized type-IV tetrahedral `H(\mathrm{curl})` dual function `b_{1mn}^{\blacktriangle, IV}`
(repaired from `main.tex:776`). -/
noncomputable def tetCurlDualIV (m n : ℕ) : Vec3 → Vec3 :=
  tetAlpha4 m n • tetDualBIV m n
/-- Definitional formula for `tetCurlDualIV`. -/
theorem tetCurlDualIV_def (m n : ℕ) (p : Vec3) :
    tetCurlDualIV m n p = tetAlpha4 m n • tetDualBIV m n p := by rfl

/-- Continuity of `tetCurlDualI l m n` on `refTetrahedron` for `1 ≤ m`. -/
theorem continuousOn_tetCurlDualI (l : ℕ) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ContinuousOn (tetCurlDualI l m n) refTetrahedron :=
  continuousOn_const.smul ((continuousOn_const.smul (continuousOn_tetDualC l m n)).add
    (continuousOn_const.smul (continuousOn_tetDualD l hm n)))

/-- Continuity of `tetCurlDualII l m n` on `refTetrahedron`. -/
theorem continuousOn_tetCurlDualII (l m n : ℕ) :
    ContinuousOn (tetCurlDualII l m n) refTetrahedron :=
  continuousOn_const.smul ((continuousOn_const.smul (continuousOn_tetDualB l m n)).sub
    (continuousOn_const.smul (continuousOn_tetDualC l m n)))

/-- Continuity of `tetCurlDualIII l m n` on `refTetrahedron` for `1 ≤ m`. -/
theorem continuousOn_tetCurlDualIII (l : ℕ) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ContinuousOn (tetCurlDualIII l m n) refTetrahedron :=
  continuousOn_const.smul ((continuousOn_const.smul (continuousOn_tetDualB l m n)).sub
    (continuousOn_const.smul (continuousOn_tetDualD l hm n)))

/-- Continuity of `tetCurlDualIV m n` on `refTetrahedron`. -/
theorem continuousOn_tetCurlDualIV (m n : ℕ) : ContinuousOn (tetCurlDualIV m n) refTetrahedron :=
  continuousOn_const.smul (continuousOn_tetDualBIV m n)

/-! ### 2. All 16 Tetrahedral `H(curl)` Biorthogonality Pairings (Lemma 4.12) -/

private lemma l2InnerVec_tetCurl_typeI_II_III {i j k l m n : ℕ}
    (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t r : Fin 3) :
    l2InnerVec refTetrahedron
      (match t with
      | 0 => tetCurlBasisI i j k
      | 1 => tetCurlBasisII i j k
      | 2 => tetCurlBasisIII i j k)
      (match r with
      | 0 => tetCurlDualI l m n
      | 1 => tetCurlDualII l m n
      | 2 => tetCurlDualIII l m n) =
      kroneckerDelta i l * kroneckerDelta j m * kroneckerDelta k n * kroneckerDelta r t := by
  let ι := {a : ℕ × ℕ × ℕ // 2 ≤ a.1 ∧ 1 ≤ a.2.1 ∧ 1 ≤ a.2.2}
  let φ0 : ι → Fin 3 → contOnSubmodule refTetrahedron Vec3 := fun a t' ↦ match t' with
    | 0 => toContTet (continuousOn_tetCurlAuxI a.1.1 a.1.2.1 a.1.2.2)
    | 1 => toContTet (continuousOn_tetCurlAuxII a.1.1 a.2.2.1 a.1.2.2)
    | 2 => toContTet (continuousOn_tetCurlAuxIII a.1.1 a.1.2.1 a.1.2.2)
  let ψ0 : ι → Fin 3 → contOnSubmodule refTetrahedron Vec3 := fun b r' ↦ match r' with
    | 0 => tetAlpha1 b.1.1 b.1.2.1 b.1.2.2 •
        toContTet (continuousOn_tetDualB b.1.1 b.1.2.1 b.1.2.2)
    | 1 => tetAlpha2 b.1.1 b.1.2.1 b.1.2.2 •
        toContTet (continuousOn_tetDualC b.1.1 b.1.2.1 b.1.2.2)
    | 2 => tetAlpha3 b.1.1 b.1.2.1 b.1.2.2 •
        toContTet (continuousOn_tetDualD b.1.1 b.2.2.1 b.1.2.2)
  have hkd : ∀ a b : ι,
      kroneckerDelta a.1.1 b.1.1 * kroneckerDelta a.1.2.1 b.1.2.1 *
        kroneckerDelta a.1.2.2 b.1.2.2 = kroneckerDelta a b := by
    rintro ⟨⟨a1, a2, a3⟩, ha1, ha2, ha3⟩ ⟨⟨b1, b2, b3⟩, hb1, hb2, hb3⟩
    by_cases h1 : a1 = b1
    · subst h1; by_cases h2 : a2 = b2
      · subst h2; by_cases h3 : a3 = b3
        · subst h3; simp
        · simp [kroneckerDelta_of_ne, h3,
            show (⟨(a1, a2, a3), ha1, ha2, ha3⟩ : ι) ≠ ⟨(a1, a2, b3), hb1, hb2, hb3⟩ from
              fun h ↦ h3 (congrArg (fun x : ι ↦ x.1.2.2) h)]
      · simp [kroneckerDelta_of_ne, h2,
          show (⟨(a1, a2, a3), ha1, ha2, ha3⟩ : ι) ≠ ⟨(a1, b2, b3), hb1, hb2, hb3⟩ from
            fun h ↦ h2 (congrArg (fun x : ι ↦ x.1.2.1) h)]
    · simp [kroneckerDelta_of_ne, h1,
        show (⟨(a1, a2, a3), ha1, ha2, ha3⟩ : ι) ≠ ⟨(b1, b2, b3), hb1, hb2, hb3⟩ from
          fun h ↦ h1 (congrArg (fun x : ι ↦ x.1.1) h)]
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; 1, -1, 1; 1, 1, -1]
  let C : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1 / 2, 1 / 2; 1 / 2, -(1 / 2), 0; 1 / 2, 0, -(1 / 2)]
  have hbio : ∀ a b : ι, ∀ t' r' : Fin 3,
      l2BilinVec isCompact_refTetrahedron (φ0 a t') (ψ0 b r') =
        (1 : ℝ) * kroneckerDelta a b * kroneckerDelta t' r' := by
    rintro ⟨⟨i', j', k'⟩, hi', hj', hk'⟩ ⟨⟨l', m', n'⟩, hl', hm', hn'⟩ t' r'
    fin_cases t' <;> fin_cases r'
    · have heq := hkd ⟨(i', j', k'), hi', hj', hk'⟩ ⟨(l', m', n'), hl', hm', hn'⟩
      dsimp only at heq
      simp only [Fin.zero_eta, Fin.isValue, l2BilinVec_apply, φ0, ψ0, toContTet,
        Submodule.coe_smul, l2InnerVec_smul_right, one_mul, kroneckerDelta_self, mul_one]
      rw [l2InnerVec_tetCurlAuxI_tetDualB hi' hj' hk' hl' hm' hn', ← heq]
      calc tetAlpha1 l' m' n' *
            ((tetAlpha1 l' m' n')⁻¹ * kroneckerDelta i' l' * kroneckerDelta j' m' *
              kroneckerDelta k' n')
          = (tetAlpha1 l' m' n' * (tetAlpha1 l' m' n')⁻¹) *
              (kroneckerDelta i' l' * kroneckerDelta j' m' * kroneckerDelta k' n') := by ring
        _ = _ := by rw [mul_inv_cancel₀ (tetAlpha1_pos hl' hm' hn').ne', one_mul]
    · simp [φ0, ψ0, toContTet, l2InnerVec_smul_right, kroneckerDelta_of_ne,
        l2InnerVec_tetCurlAuxI_tetDualC hi' hl']
    · simp [φ0, ψ0, toContTet, l2InnerVec_smul_right, kroneckerDelta_of_ne,
        l2InnerVec_tetCurlAuxI_tetDualD hi' hl' hm']
    · simp [φ0, ψ0, toContTet, l2InnerVec_smul_right, kroneckerDelta_of_ne,
        l2InnerVec_tetCurlAuxII_tetDualB]
    · have heq := hkd ⟨(i', j', k'), hi', hj', hk'⟩ ⟨(l', m', n'), hl', hm', hn'⟩
      dsimp only at heq
      simp only [Fin.mk_one, Fin.isValue, l2BilinVec_apply, φ0, ψ0, toContTet,
        Submodule.coe_smul, l2InnerVec_smul_right, one_mul, kroneckerDelta_self, mul_one]
      rw [l2InnerVec_tetCurlAuxII_tetDualC hi' hj' hk' hl' hm' hn', ← heq]
      calc tetAlpha2 l' m' n' *
            ((tetAlpha2 l' m' n')⁻¹ * kroneckerDelta i' l' * kroneckerDelta j' m' *
              kroneckerDelta k' n')
          = (tetAlpha2 l' m' n' * (tetAlpha2 l' m' n')⁻¹) *
              (kroneckerDelta i' l' * kroneckerDelta j' m' * kroneckerDelta k' n') := by ring
        _ = _ := by rw [mul_inv_cancel₀ (tetAlpha2_pos hl' hm' hn').ne', one_mul]
    · simp [φ0, ψ0, toContTet, l2InnerVec_smul_right, kroneckerDelta_of_ne,
        l2InnerVec_tetCurlAuxII_tetDualD hi' hj' hl' hm']
    · simp [φ0, ψ0, toContTet, l2InnerVec_smul_right, kroneckerDelta_of_ne,
        l2InnerVec_tetCurlAuxIII_tetDualB]
    · simp [φ0, ψ0, toContTet, l2InnerVec_smul_right, kroneckerDelta_of_ne,
        l2InnerVec_tetCurlAuxIII_tetDualC]
    · have heq := hkd ⟨(i', j', k'), hi', hj', hk'⟩ ⟨(l', m', n'), hl', hm', hn'⟩
      dsimp only at heq
      simp only [Fin.reduceFinMk, l2BilinVec_apply, φ0, ψ0, toContTet,
        Submodule.coe_smul, l2InnerVec_smul_right, one_mul, kroneckerDelta_self, mul_one]
      rw [l2InnerVec_tetCurlAuxIII_tetDualD hi' hj' hk' hl' hm' hn', ← heq]
      calc tetAlpha3 l' m' n' *
            ((tetAlpha3 l' m' n')⁻¹ * kroneckerDelta i' l' * kroneckerDelta j' m' *
              kroneckerDelta k' n')
          = (tetAlpha3 l' m' n' * (tetAlpha3 l' m' n')⁻¹) *
              (kroneckerDelta i' l' * kroneckerDelta j' m' * kroneckerDelta k' n') := by ring
        _ = _ := by rw [mul_inv_cancel₀ (tetAlpha3_neg hl' hm' hn').ne, one_mul]
  have hcomb := biorthogonal_linear_comb_const (l2BilinVec isCompact_refTetrahedron) φ0 ψ0
    (fun _ _ ↦ (1 : ℝ)) A C hbio
    (fun _ ↦ by ext u v; fin_cases u <;> fin_cases v <;>
      simp [A, C, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num)
    ⟨(i, j, k), hi, hj, hk⟩ ⟨(l, m, n), hl, hm, hn⟩ t r
  rw [← hkd ⟨(i, j, k), hi, hj, hk⟩ ⟨(l, m, n), hl, hm, hn⟩] at hcomb
  convert hcomb using 1; rw [l2BilinVec_apply]; congr 1
  · fin_cases t <;> ext p q <;>
      simp [A, φ0, toContTet, Fin.sum_univ_three, tetCurlBasisI_def, tetCurlBasisII_def,
        tetCurlBasisIII_def, sub_eq_add_neg]
  · fin_cases r
    · ext p q; simp [C, ψ0, toContTet, Fin.sum_univ_three, tetCurlDualI_def]
    · ext p q; simp [C, ψ0, toContTet, Fin.sum_univ_three, tetCurlDualII_def]; ring
    · ext p q; simp [C, ψ0, toContTet, Fin.sum_univ_three, tetCurlDualIII_def]; ring

/-- Biorthogonality of `tetCurlBasisI` and `tetCurlDualI`. -/
theorem l2InnerVec_tetCurlBasisI_tetCurlDualI {i j k l m n : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hk : 1 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    l2InnerVec refTetrahedron (tetCurlBasisI i j k) (tetCurlDualI l m n) =
      kroneckerDelta i l * kroneckerDelta j m * kroneckerDelta k n := by
  simpa using l2InnerVec_tetCurl_typeI_II_III hi hj hk hl hm hn 0 0

/-- Orthogonality of `tetCurlBasisI` and `tetCurlDualII`. -/
theorem l2InnerVec_tetCurlBasisI_tetCurlDualII {i j k l m n : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hk : 1 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    l2InnerVec refTetrahedron (tetCurlBasisI i j k) (tetCurlDualII l m n) = 0 := by
  simpa [kroneckerDelta_of_ne] using l2InnerVec_tetCurl_typeI_II_III hi hj hk hl hm hn 0 1

/-- Orthogonality of `tetCurlBasisI` and `tetCurlDualIII`. -/
theorem l2InnerVec_tetCurlBasisI_tetCurlDualIII {i j k l m n : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hk : 1 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    l2InnerVec refTetrahedron (tetCurlBasisI i j k) (tetCurlDualIII l m n) = 0 := by
  simpa [kroneckerDelta_of_ne] using l2InnerVec_tetCurl_typeI_II_III hi hj hk hl hm hn 0 2

/-- Orthogonality of `tetCurlBasisII` and `tetCurlDualI`. -/
theorem l2InnerVec_tetCurlBasisII_tetCurlDualI {i j k l m n : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hk : 1 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    l2InnerVec refTetrahedron (tetCurlBasisII i j k) (tetCurlDualI l m n) = 0 := by
  simpa [kroneckerDelta_of_ne] using l2InnerVec_tetCurl_typeI_II_III hi hj hk hl hm hn 1 0

/-- Biorthogonality of `tetCurlBasisII` and `tetCurlDualII`. -/
theorem l2InnerVec_tetCurlBasisII_tetCurlDualII {i j k l m n : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hk : 1 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    l2InnerVec refTetrahedron (tetCurlBasisII i j k) (tetCurlDualII l m n) =
      kroneckerDelta i l * kroneckerDelta j m * kroneckerDelta k n := by
  simpa using l2InnerVec_tetCurl_typeI_II_III hi hj hk hl hm hn 1 1

/-- Orthogonality of `tetCurlBasisII` and `tetCurlDualIII`. -/
theorem l2InnerVec_tetCurlBasisII_tetCurlDualIII {i j k l m n : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hk : 1 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    l2InnerVec refTetrahedron (tetCurlBasisII i j k) (tetCurlDualIII l m n) = 0 := by
  simpa [kroneckerDelta_of_ne] using l2InnerVec_tetCurl_typeI_II_III hi hj hk hl hm hn 1 2

/-- Orthogonality of `tetCurlBasisIII` and `tetCurlDualI`. -/
theorem l2InnerVec_tetCurlBasisIII_tetCurlDualI {i j k l m n : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hk : 1 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    l2InnerVec refTetrahedron (tetCurlBasisIII i j k) (tetCurlDualI l m n) = 0 := by
  simpa [kroneckerDelta_of_ne] using l2InnerVec_tetCurl_typeI_II_III hi hj hk hl hm hn 2 0

/-- Orthogonality of `tetCurlBasisIII` and `tetCurlDualII`. -/
theorem l2InnerVec_tetCurlBasisIII_tetCurlDualII {i j k l m n : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hk : 1 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    l2InnerVec refTetrahedron (tetCurlBasisIII i j k) (tetCurlDualII l m n) = 0 := by
  simpa [kroneckerDelta_of_ne] using l2InnerVec_tetCurl_typeI_II_III hi hj hk hl hm hn 2 1

/-- Biorthogonality of `tetCurlBasisIII` and `tetCurlDualIII`. -/
theorem l2InnerVec_tetCurlBasisIII_tetCurlDualIII {i j k l m n : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hk : 1 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    l2InnerVec refTetrahedron (tetCurlBasisIII i j k) (tetCurlDualIII l m n) =
      kroneckerDelta i l * kroneckerDelta j m * kroneckerDelta k n := by
  simpa using l2InnerVec_tetCurl_typeI_II_III hi hj hk hl hm hn 2 2

private lemma l2InnerVec_tetCurlAux_comb_tetCurlDualIV {i j k m n : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (s₂ s₃ : ℝ) :
    l2InnerVec refTetrahedron
      (tetCurlAuxI i j k + s₂ • tetCurlAuxII i j k + s₃ • tetCurlAuxIII i j k)
      (tetCurlDualIV m n) = 0 := by
  let f (η : ℝ) : ℝ := (legendrePoly (i - 1)).eval η
  let g (χ : ℝ) : ℝ := ((1 - χ) / 2) ^ (i - 1) *
    (integratedJacobiPoly (2 * (i : ℝ)) j).eval χ *
    (Polynomial.jacobiPoly ℝ 2 1 (m - 1)).eval χ
  let h (z : ℝ) : ℝ := ((1 - z) / 2) ^ (i - 1 + j) * ((1 - z) / 2) ^ (m - 1) *
    (integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) k).eval z *
    (Polynomial.jacobiPoly ℝ (2 * (m : ℝ) + 2) 1 (n - 1)).eval z
  have h1 : l2InnerVec refTetrahedron (tetCurlAuxI i j k) (tetDualBIV m n) = 0 := by
    refine l2InnerVec_tet_zero_of_duffy' (continuousOn_tetCurlAuxI i j k)
      (continuousOn_tetDualBIV m n) (f := f) (g := g) (h := h) (by fun_prop) (by fun_prop)
      (by fun_prop) (fun η _ χ hχ z hz ↦ ?_) (integral_legendrePoly_eq_zero (by omega))
    rw [tetCurlAuxI_duffy i j k hχ.2.ne hz.2.ne, tetDualBIV_duffy m n hz.2.ne, inner_vec3]
    dsimp [f, g, h]; ring
  have h2 : l2InnerVec refTetrahedron (tetCurlAuxII i j k) (tetDualBIV m n) = 0 := by
    rw [l2InnerVec_def]
    simp [tetCurlAuxII_def, tetDualBIV_def]
  have h3 : l2InnerVec refTetrahedron (tetCurlAuxIII i j k) (tetDualBIV m n) = 0 := by
    rw [l2InnerVec_def]
    simp [tetCurlAuxIII_def, tetDualBIV_def]
  have hA1 := continuousOn_tetCurlAuxI i j k
  have hA2 := (continuousOn_tetCurlAuxII i hj k).const_smul s₂
  have hA3 := (continuousOn_tetCurlAuxIII i j k).const_smul s₃
  have hB := continuousOn_tetDualBIV m n
  rw [show tetCurlDualIV m n = tetAlpha4 m n • tetDualBIV m n by rfl, l2InnerVec_smul_right,
    l2InnerVec_add_left_of_continuousOn isCompact_refTetrahedron (hA1.add hA2) hA3 hB,
    l2InnerVec_add_left_of_continuousOn isCompact_refTetrahedron hA1 hA2 hB,
    l2InnerVec_smul_left, l2InnerVec_smul_left, h1, h2, h3]
  ring

/-- Orthogonality of `tetCurlBasisI` and `tetCurlDualIV`. -/
theorem l2InnerVec_tetCurlBasisI_tetCurlDualIV {i j : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (k m n : ℕ) : l2InnerVec refTetrahedron (tetCurlBasisI i j k) (tetCurlDualIV m n) = 0 := by
  rw [tetCurlBasisI_def]
  simpa using l2InnerVec_tetCurlAux_comb_tetCurlDualIV (k := k) (m := m) (n := n) hi hj 1 1

/-- Orthogonality of `tetCurlBasisII` and `tetCurlDualIV`. -/
theorem l2InnerVec_tetCurlBasisII_tetCurlDualIV {i j : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (k m n : ℕ) : l2InnerVec refTetrahedron (tetCurlBasisII i j k) (tetCurlDualIV m n) = 0 := by
  rw [tetCurlBasisII_def, sub_eq_add_neg, ← neg_one_smul ℝ (tetCurlAuxII i j k)]
  simpa using l2InnerVec_tetCurlAux_comb_tetCurlDualIV (k := k) (m := m) (n := n) hi hj (-1) 1

/-- Orthogonality of `tetCurlBasisIII` and `tetCurlDualIV`. -/
theorem l2InnerVec_tetCurlBasisIII_tetCurlDualIV {i j : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (k m n : ℕ) : l2InnerVec refTetrahedron (tetCurlBasisIII i j k) (tetCurlDualIV m n) = 0 := by
  rw [tetCurlBasisIII_def, sub_eq_add_neg, ← neg_one_smul ℝ (tetCurlAuxIII i j k)]
  simpa using l2InnerVec_tetCurlAux_comb_tetCurlDualIV (k := k) (m := m) (n := n) hi hj 1 (-1)

private lemma l2InnerVec_tetCurlBasisIV_tetDualB (j k : ℕ) {l : ℕ} (hl : 2 ≤ l) (m n : ℕ) :
    l2InnerVec refTetrahedron (tetCurlBasisIV j k) (tetDualB l m n) = 0 := by
  let f (η : ℝ) : ℝ := (legendrePoly (l - 1)).eval η
  let g (χ : ℝ) : ℝ := ((1 - χ) / 2) * ((1 - χ) / 2) ^ (l - 1) *
    (integratedJacobiPoly 3 j).eval χ *
    (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (m - 1)).eval χ
  let h (z : ℝ) : ℝ := ((1 - z) / 2) ^ (j + 1) * ((1 - z) / 2) ^ (l - 1 + (m - 1)) *
    (integratedJacobiPoly (2 * (j : ℝ) + 3) k).eval z *
    (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (m : ℝ) - 1) 1 (n - 1)).eval z
  refine l2InnerVec_tet_zero_of_duffy' (continuousOn_tetCurlBasisIV j k)
    (continuousOn_tetDualB l m n) (f := f) (g := g) (h := h) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun η _ χ hχ z hz ↦ ?_) (integral_legendrePoly_eq_zero (by omega))
  rw [tetCurlBasisIV_duffy j k hz.2.ne, tetDualB_duffy l m n hχ.2.ne hz.2.ne,
    real_inner_smul_left, inner_vec3]
  dsimp [f, g, h]; ring

private lemma l2InnerVec_tetCurlBasisIV_tetDualC (j k : ℕ) {l : ℕ} (hl : 2 ≤ l) (m n : ℕ) :
    l2InnerVec refTetrahedron (tetCurlBasisIV j k) (tetDualC l m n) = 0 := by
  let f (η : ℝ) : ℝ := ((l : ℝ) + 1) * (Polynomial.jacobiPoly ℝ 1 1 (l - 1)).eval η -
    (l : ℝ) * η * (Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval η
  let g (χ : ℝ) : ℝ := ((1 - χ) / 2) * ((1 - χ) / 2) ^ (l - 1) *
    (integratedJacobiPoly 3 j).eval χ *
    (Polynomial.jacobiPoly ℝ (2 * (l : ℝ)) 0 (m - 1)).eval χ
  let h (z : ℝ) : ℝ := ((1 - z) / 2) ^ (j + 1) * ((1 - z) / 2) ^ (l - 1 + (m - 1)) *
    (integratedJacobiPoly (2 * (j : ℝ) + 3) k).eval z *
    (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (m : ℝ) - 1) 1 (n - 1)).eval z
  refine l2InnerVec_tet_zero_of_duffy' (continuousOn_tetCurlBasisIV j k)
    (continuousOn_tetDualC l m n) (f := f) (g := g) (h := h) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun η _ χ hχ z hz ↦ ?_) (integral_nedelec_cancel_jacobi_one_one hl)
  rw [tetCurlBasisIV_duffy j k hz.2.ne, tetDualC_duffy l m n hχ.2.ne hz.2.ne,
    real_inner_smul_left, inner_vec3]
  dsimp [f, g, h]; ring

private lemma l2InnerVec_tetCurlBasisIV_tetDualD (j k : ℕ) {l m : ℕ} (hl : 2 ≤ l) (hm : 1 ≤ m)
    (n : ℕ) : l2InnerVec refTetrahedron (tetCurlBasisIV j k) (tetDualD l m n) = 0 := by
  let f (η : ℝ) : ℝ := (-1 / (2 * (l : ℝ))) *
    (((l : ℝ) + 1) * (Polynomial.jacobiPoly ℝ 1 1 (l - 1)).eval η -
      (l : ℝ) * η * (Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval η)
  let g (χ : ℝ) : ℝ := ((1 - χ) / 2) * ((1 - χ) / 2) ^ (l - 1) *
    (integratedJacobiPoly 3 j).eval χ * (tetQ1 l m).eval χ
  let h (z : ℝ) : ℝ := ((1 - z) / 2) ^ (j + 1) * ((1 - z) / 2) ^ (l + m - 2) *
    (integratedJacobiPoly (2 * (j : ℝ) + 3) k).eval z *
    (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (m : ℝ)) 0 (n - 1)).eval z
  refine l2InnerVec_tet_zero_of_duffy' (continuousOn_tetCurlBasisIV j k)
    (continuousOn_tetDualD l hm n) (f := f) (g := g) (h := h) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun η _ χ hχ z hz ↦ ?_) ?_
  · rw [tetCurlBasisIV_duffy j k hz.2.ne, tetDualD_duffy hl hm n hχ.2.ne hz.2.ne,
      real_inner_smul_left, inner_vec3]
    have hpow : ((1 - χ) / 2) ^ (l - 1) = ((1 - χ) / 2) * ((1 - χ) / 2) ^ (l - 2) := by
      rw [show l - 1 = (l - 2) + 1 by omega, pow_succ']
    have hQ := eval_tetQ2_add_quarter_jacobi l m χ
    have hl0 : (l : ℝ) ≠ 0 := by positivity
    dsimp only [f, g]
    calc
      _ = (-((l : ℝ) + 1) / (2 * (l : ℝ)) * (Polynomial.jacobiPoly ℝ 1 1 (l - 1)).eval η) *
            (((1 - χ) / 2) * ((1 - χ) / 2) ^ (l - 1) *
              (integratedJacobiPoly 3 j).eval χ * (tetQ1 l m).eval χ) * h z +
          (η * (Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval η) *
            (((1 - χ) / 2) * ((1 - χ) / 2) ^ (l - 2) *
              (integratedJacobiPoly 3 j).eval χ *
              ((1 / 2 : ℝ) * (tetQ2 l m).eval χ +
                (1 / 4 : ℝ) * (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (m - 1)).eval χ)) *
            h z := by ring
      _ = _ := by rw [hQ, hpow]; field_simp [hl0]; ring
  · dsimp only [f]
    rw [intervalIntegral.integral_const_mul, integral_nedelec_cancel_jacobi_one_one hl, mul_zero]

/-- Orthogonality of `tetCurlBasisIV` and `tetCurlDualI`. -/
theorem l2InnerVec_tetCurlBasisIV_tetCurlDualI (j k : ℕ) {l m : ℕ} (hl : 2 ≤ l) (hm : 1 ≤ m)
    (n : ℕ) : l2InnerVec refTetrahedron (tetCurlBasisIV j k) (tetCurlDualI l m n) = 0 := by
  have hC := (continuousOn_tetDualC l m n).const_smul (tetAlpha2 l m n)
  have hD := (continuousOn_tetDualD l hm n).const_smul (tetAlpha3 l m n)
  rw [show tetCurlDualI l m n =
      (1 / 2 : ℝ) • (tetAlpha2 l m n • tetDualC l m n + tetAlpha3 l m n • tetDualD l m n) by rfl,
    l2InnerVec_smul_right, l2InnerVec_add_right_of_continuousOn isCompact_refTetrahedron
      (continuousOn_tetCurlBasisIV j k) hC hD, l2InnerVec_smul_right, l2InnerVec_smul_right,
    l2InnerVec_tetCurlBasisIV_tetDualC j k hl m n,
    l2InnerVec_tetCurlBasisIV_tetDualD j k hl hm n]
  ring

/-- Orthogonality of `tetCurlBasisIV` and `tetCurlDualII`. -/
theorem l2InnerVec_tetCurlBasisIV_tetCurlDualII (j k : ℕ) {l : ℕ} (hl : 2 ≤ l) (m n : ℕ) :
    l2InnerVec refTetrahedron (tetCurlBasisIV j k) (tetCurlDualII l m n) = 0 := by
  have hB := (continuousOn_tetDualB l m n).const_smul (tetAlpha1 l m n)
  have hC := (continuousOn_tetDualC l m n).const_smul (tetAlpha2 l m n)
  rw [show tetCurlDualII l m n =
      (1 / 2 : ℝ) • (tetAlpha1 l m n • tetDualB l m n - tetAlpha2 l m n • tetDualC l m n) by rfl,
    l2InnerVec_smul_right, l2InnerVec_sub_right_of_continuousOn isCompact_refTetrahedron
      (continuousOn_tetCurlBasisIV j k) hB hC, l2InnerVec_smul_right, l2InnerVec_smul_right,
    l2InnerVec_tetCurlBasisIV_tetDualB j k hl m n,
    l2InnerVec_tetCurlBasisIV_tetDualC j k hl m n]
  ring

/-- Orthogonality of `tetCurlBasisIV` and `tetCurlDualIII`. -/
theorem l2InnerVec_tetCurlBasisIV_tetCurlDualIII (j k : ℕ) {l m : ℕ} (hl : 2 ≤ l) (hm : 1 ≤ m)
    (n : ℕ) : l2InnerVec refTetrahedron (tetCurlBasisIV j k) (tetCurlDualIII l m n) = 0 := by
  have hB := (continuousOn_tetDualB l m n).const_smul (tetAlpha1 l m n)
  have hD := (continuousOn_tetDualD l hm n).const_smul (tetAlpha3 l m n)
  rw [show tetCurlDualIII l m n =
      (1 / 2 : ℝ) • (tetAlpha1 l m n • tetDualB l m n - tetAlpha3 l m n • tetDualD l m n) by rfl,
    l2InnerVec_smul_right, l2InnerVec_sub_right_of_continuousOn isCompact_refTetrahedron
      (continuousOn_tetCurlBasisIV j k) hB hD, l2InnerVec_smul_right, l2InnerVec_smul_right,
    l2InnerVec_tetCurlBasisIV_tetDualB j k hl m n,
    l2InnerVec_tetCurlBasisIV_tetDualD j k hl hm n]
  ring

/-- Biorthogonality of `tetCurlBasisIV` and `tetCurlDualIV` for `1 ≤ j, k, m, n`. -/
theorem l2InnerVec_tetCurlBasisIV_tetCurlDualIV {j k m n : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    l2InnerVec refTetrahedron (tetCurlBasisIV j k) (tetCurlDualIV m n) =
      kroneckerDelta j m * kroneckerDelta k n := by
  let f (_ : ℝ) : ℝ := 1
  let g (χ : ℝ) : ℝ := tetAlpha4 m n * ((1 - χ) / 2) *
    (integratedJacobiPoly 3 j).eval χ * (Polynomial.jacobiPoly ℝ 2 1 (m - 1)).eval χ
  let h (z : ℝ) : ℝ := ((1 - z) / 2) ^ (j + 1) * ((1 - z) / 2) ^ (m - 1) *
    (integratedJacobiPoly (2 * (j : ℝ) + 3) k).eval z *
    (Polynomial.jacobiPoly ℝ (2 * (m : ℝ) + 2) 1 (n - 1)).eval z
  rw [l2InnerVec_def, integral_refTetrahedron_duffy_mul
    ((continuousOn_tetCurlBasisIV j k).inner (continuousOn_tetCurlDualIV m n))
    (f := f) (g := g) (h := h) continuousOn_const (by fun_prop) (by fun_prop)
    (fun η _ χ _ z hz ↦ by
      rw [tetCurlBasisIV_duffy j k hz.2.ne]
      change inner ℝ _ (tetAlpha4 m n • tetDualBIV m n (duffyTet η χ z)) = _
      rw [tetDualBIV_duffy m n hz.2.ne, real_inner_smul_left, real_inner_smul_right, inner_vec3]
      dsimp [f, g, h]; ring)]
  have hη : ∫ η in (-1 : ℝ)..1, f η = 2 := by simp [f]; norm_num
  have hχ_fun : (fun χ : ℝ ↦ ((1 - χ) / 2) * g χ) = fun χ : ℝ ↦ tetAlpha4 m n *
      (((1 - χ) / 2) ^ (3 - 1) * (integratedJacobiPoly ((3 : ℕ) : ℝ) j).eval χ *
        (Polynomial.jacobiPoly ℝ (((3 : ℕ) : ℝ) - 1) 1 (m - 1)).eval χ) := by
    ext χ; dsimp [g]; norm_num; ring
  have hχ_int : ∫ χ in (-1 : ℝ)..1, ((1 - χ) / 2) * g χ =
      if j = m then tetAlpha4 m n * (4 / ((2 * (m : ℝ) + 2) * ((m : ℝ) + 2))) else 0 := by
    rw [hχ_fun, intervalIntegral.integral_const_mul,
      integral_half_one_sub_pow_mul_integratedJacobi_mul_jacobi (s := 3) (by omega) hj hm]
    split_ifs with hjm
    · subst hjm; congr 1; push_cast; ring
    · simp
  rw [hη, hχ_int]
  by_cases hjm : j = m
  · subst hjm
    simp only [↓reduceIte, kroneckerDelta_self, one_mul]
    have hz_fun : (fun z : ℝ ↦ ((1 - z) / 2) ^ 2 * h z) = fun z : ℝ ↦
        ((1 - z) / 2) ^ (2 * j + 3 - 1) *
          (integratedJacobiPoly ((2 * j + 3 : ℕ) : ℝ) k).eval z *
          (Polynomial.jacobiPoly ℝ (((2 * j + 3 : ℕ) : ℝ) - 1) 1 (n - 1)).eval z := by
      ext z; dsimp [h]
      rw [show (((2 * j + 3 : ℕ) : ℝ) - 1) = 2 * (j : ℝ) + 2 by push_cast; ring,
        show ((2 * j + 3 : ℕ) : ℝ) = 2 * (j : ℝ) + 3 by push_cast; ring,
        half_sub_pow_add2' (by omega : 2 * j + 2 = 2 + (j + 1) + (j - 1))]
      ring
    have hz_int : ∫ z in (-1 : ℝ)..1, ((1 - z) / 2) ^ 2 * h z =
        if k = n then 4 / ((2 * (n : ℝ) + 2 * (j : ℝ) + 2) * ((n : ℝ) + 2 * (j : ℝ) + 2))
        else 0 := by
      rw [hz_fun, integral_half_one_sub_pow_mul_integratedJacobi_mul_jacobi
        (s := 2 * j + 3) (by omega) hk hn]
      split_ifs <;> push_cast <;> ring_nf
    rw [hz_int]
    by_cases hkn : k = n
    · subst hkn
      simp only [↓reduceIte, kroneckerDelta_self]
      have hd1 : 2 * (j : ℝ) + 2 ≠ 0 := by positivity
      have hd2 : (j : ℝ) + 2 ≠ 0 := by positivity
      have hd3 : 2 * (k : ℝ) + 2 * (j : ℝ) + 2 ≠ 0 := by positivity
      have hd4 : (k : ℝ) + 2 * (j : ℝ) + 2 ≠ 0 := by positivity
      rw [tetAlpha4_def]
      field_simp
      ring
    · simp [hkn, kroneckerDelta_of_ne hkn]
  · simp [hjm, kroneckerDelta_of_ne hjm]

/-! ### 3. Section 5 Tetrahedral `H(curl)` Petrov--Galerkin Instantiation -/

/-- Index set for interior tetrahedral `H(\mathrm{curl})` primal and dual basis functions of
order `p`. -/
inductive TetCurlIdx (p : ℕ) : Type
  | typeI (i j k : ℕ) (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hijk : i + j + k ≤ p) :
      TetCurlIdx p
  | typeII (i j k : ℕ) (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hijk : i + j + k ≤ p) :
      TetCurlIdx p
  | typeIII (i j k : ℕ) (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hijk : i + j + k ≤ p) :
      TetCurlIdx p
  | typeIV (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : 1 + j + k ≤ p) : TetCurlIdx p
  deriving DecidableEq

/-- Finiteness of `TetCurlIdx p`. -/
instance instFintypeTetCurlIdx (p : ℕ) : Fintype (TetCurlIdx p) := by
  let S3 := {q : Fin (p + 1) × Fin (p + 1) × Fin (p + 1) //
    2 ≤ (q.1 : ℕ) ∧ 1 ≤ (q.2.1 : ℕ) ∧ 1 ≤ (q.2.2 : ℕ) ∧
      (q.1 : ℕ) + (q.2.1 : ℕ) + (q.2.2 : ℕ) ≤ p}
  let S2 := {q : Fin (p + 1) × Fin (p + 1) //
    1 ≤ (q.1 : ℕ) ∧ 1 ≤ (q.2 : ℕ) ∧ 1 + (q.1 : ℕ) + (q.2 : ℕ) ≤ p}
  let e : TetCurlIdx p ≃ (S3 ⊕ S3) ⊕ (S3 ⊕ S2) :=
    { toFun := fun
        | .typeI i j k hi hj hk hijk =>
            Sum.inl (Sum.inl ⟨(⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩), hi, hj, hk, hijk⟩)
        | .typeII i j k hi hj hk hijk =>
            Sum.inl (Sum.inr ⟨(⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩), hi, hj, hk, hijk⟩)
        | .typeIII i j k hi hj hk hijk =>
            Sum.inr (Sum.inl ⟨(⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩), hi, hj, hk, hijk⟩)
        | .typeIV j k hj hk hjk =>
            Sum.inr (Sum.inr ⟨(⟨j, by omega⟩, ⟨k, by omega⟩), hj, hk, hjk⟩)
      invFun := fun
        | Sum.inl (Sum.inl ⟨(i, j, k), hi, hj, hk, hijk⟩) => .typeI i.1 j.1 k.1 hi hj hk hijk
        | Sum.inl (Sum.inr ⟨(i, j, k), hi, hj, hk, hijk⟩) => .typeII i.1 j.1 k.1 hi hj hk hijk
        | Sum.inr (Sum.inl ⟨(i, j, k), hi, hj, hk, hijk⟩) => .typeIII i.1 j.1 k.1 hi hj hk hijk
        | Sum.inr (Sum.inr ⟨(j, k), hj, hk, hjk⟩) => .typeIV j.1 k.1 hj hk hjk
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by
        rcases x with (⟨⟨_, _, _⟩, _⟩ | ⟨⟨_, _, _⟩, _⟩) | (⟨⟨_, _, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩) <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Nonemptiness of all four tetrahedral basis blocks inside `TetCurlIdx p` for `4 ≤ p`. -/
theorem tetCurlIdx_nonempty_all_types {p : ℕ} (hp : 4 ≤ p) :
    ∃ a b c d : TetCurlIdx p,
      a = .typeI 2 1 1 (by omega) (by omega) (by omega) hp ∧
      b = .typeII 2 1 1 (by omega) (by omega) (by omega) hp ∧
      c = .typeIII 2 1 1 (by omega) (by omega) (by omega) hp ∧
      d = .typeIV 1 1 (by omega) (by omega) (by omega) :=
  ⟨.typeI 2 1 1 (by omega) (by omega) (by omega) hp,
   .typeII 2 1 1 (by omega) (by omega) (by omega) hp,
   .typeIII 2 1 1 (by omega) (by omega) (by omega) hp,
   .typeIV 1 1 (by omega) (by omega) (by omega), rfl, rfl, rfl, rfl⟩

/-- Unified primal tetrahedral `H(\mathrm{curl})` basis family inside `contOnSubmodule`. -/
noncomputable def tetCurlPrimal {p : ℕ} : TetCurlIdx p → contOnSubmodule refTetrahedron Vec3
  | .typeI i _ k _ hj _ _ => toContTet (continuousOn_tetCurlBasisI i hj k)
  | .typeII i _ k _ hj _ _ => toContTet (continuousOn_tetCurlBasisII i hj k)
  | .typeIII i _ k _ hj _ _ => toContTet (continuousOn_tetCurlBasisIII i hj k)
  | .typeIV j k _ _ _ => toContTet (continuousOn_tetCurlBasisIV j k)

/-- Unified normalized dual tetrahedral `H(\mathrm{curl})` basis family inside
`contOnSubmodule`. -/
noncomputable def tetCurlDual {p : ℕ} : TetCurlIdx p → contOnSubmodule refTetrahedron Vec3
  | .typeI l _ n _ hm _ _ => toContTet (continuousOn_tetCurlDualI l hm n)
  | .typeII l m n _ _ _ _ => toContTet (continuousOn_tetCurlDualII l m n)
  | .typeIII l _ n _ hm _ _ => toContTet (continuousOn_tetCurlDualIII l hm n)
  | .typeIV m n _ _ _ => toContTet (continuousOn_tetCurlDualIV m n)

/-- Unified tangential boundary trace vanishing on all four faces of `refTetrahedron` for
`tetCurlPrimal`. -/
theorem tetCurlPrimal_tangential_trace {p : ℕ} (μ : TetCurlIdx p) (q : Vec3) :
    (q 2 = -1 → inner ℝ ((tetCurlPrimal μ : Vec3 → Vec3) q) (vec3 1 0 0) = 0 ∧
        inner ℝ ((tetCurlPrimal μ : Vec3 → Vec3) q) (vec3 0 1 0) = 0) ∧
    (2 * q 1 = -(1 - q 2) → inner ℝ ((tetCurlPrimal μ : Vec3 → Vec3) q) (vec3 1 0 0) = 0 ∧
        inner ℝ ((tetCurlPrimal μ : Vec3 → Vec3) q) (vec3 0 1 2) = 0) ∧
    (4 * q 0 = 1 - 2 * q 1 - q 2 →
        inner ℝ ((tetCurlPrimal μ : Vec3 → Vec3) q) (vec3 1 (-2) 0) = 0 ∧
        inner ℝ ((tetCurlPrimal μ : Vec3 → Vec3) q) (vec3 1 0 (-4)) = 0) ∧
    (4 * q 0 = -(1 - 2 * q 1 - q 2) →
        inner ℝ ((tetCurlPrimal μ : Vec3 → Vec3) q) (vec3 1 2 0) = 0 ∧
        inner ℝ ((tetCurlPrimal μ : Vec3 → Vec3) q) (vec3 1 0 4) = 0) := by
  cases μ with
  | typeI i j k hi hj hk _ => exact tetCurlBasisI_tangential_trace hi hj hk q
  | typeII i j k hi hj hk _ => exact tetCurlBasisII_tangential_trace hi hj hk q
  | typeIII i j k hi hj hk _ => exact tetCurlBasisIII_tangential_trace hi hj hk q
  | typeIV j k hj hk _ => exact tetCurlBasisIV_tangential_trace hj hk q

/-- Unified biorthogonality theorem for `tetCurlPrimal` and `tetCurlDual` under
`l2BilinVec isCompact_refTetrahedron`. -/
theorem l2BilinVec_tetCurlPrimal_tetCurlDual {p : ℕ} (μ ν : TetCurlIdx p) :
    l2BilinVec isCompact_refTetrahedron (tetCurlPrimal μ) (tetCurlDual ν) =
      kroneckerDelta μ ν := by
  classical
  cases μ <;> cases ν <;>
    simp only [l2BilinVec_apply, tetCurlPrimal, tetCurlDual, toContTet]
  · rw [l2InnerVec_tetCurlBasisI_tetCurlDualI ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›, kroneckerDelta_eq_ite]
    simp only [kroneckerDelta_eq_ite]; split_ifs <;> simp_all
  · rw [l2InnerVec_tetCurlBasisI_tetCurlDualII ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›,
      kroneckerDelta_of_ne (fun h ↦ by cases h)]
  · rw [l2InnerVec_tetCurlBasisI_tetCurlDualIII ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›,
      kroneckerDelta_of_ne (fun h ↦ by cases h)]
  · rw [l2InnerVec_tetCurlBasisI_tetCurlDualIV ‹_› ‹_› _ _ _,
      kroneckerDelta_of_ne (fun h ↦ by cases h)]
  · rw [l2InnerVec_tetCurlBasisII_tetCurlDualI ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›,
      kroneckerDelta_of_ne (fun h ↦ by cases h)]
  · rw [l2InnerVec_tetCurlBasisII_tetCurlDualII ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›, kroneckerDelta_eq_ite]
    simp only [kroneckerDelta_eq_ite]; split_ifs <;> simp_all
  · rw [l2InnerVec_tetCurlBasisII_tetCurlDualIII ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›,
      kroneckerDelta_of_ne (fun h ↦ by cases h)]
  · rw [l2InnerVec_tetCurlBasisII_tetCurlDualIV ‹_› ‹_› _ _ _,
      kroneckerDelta_of_ne (fun h ↦ by cases h)]
  · rw [l2InnerVec_tetCurlBasisIII_tetCurlDualI ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›,
      kroneckerDelta_of_ne (fun h ↦ by cases h)]
  · rw [l2InnerVec_tetCurlBasisIII_tetCurlDualII ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›,
      kroneckerDelta_of_ne (fun h ↦ by cases h)]
  · rw [l2InnerVec_tetCurlBasisIII_tetCurlDualIII ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›,
      kroneckerDelta_eq_ite]
    simp only [kroneckerDelta_eq_ite]; split_ifs <;> simp_all
  · rw [l2InnerVec_tetCurlBasisIII_tetCurlDualIV ‹_› ‹_› _ _ _,
      kroneckerDelta_of_ne (fun h ↦ by cases h)]
  · rw [l2InnerVec_tetCurlBasisIV_tetCurlDualI _ _ ‹_› ‹_› _,
      kroneckerDelta_of_ne (fun h ↦ by cases h)]
  · rw [l2InnerVec_tetCurlBasisIV_tetCurlDualII _ _ ‹_› _ _,
      kroneckerDelta_of_ne (fun h ↦ by cases h)]
  · rw [l2InnerVec_tetCurlBasisIV_tetCurlDualIII _ _ ‹_› ‹_› _,
      kroneckerDelta_of_ne (fun h ↦ by cases h)]
  · rw [l2InnerVec_tetCurlBasisIV_tetCurlDualIV ‹_› ‹_› ‹_› ‹_›, kroneckerDelta_eq_ite]
    simp only [kroneckerDelta_eq_ite]; split_ifs <;> simp_all

/-- Raw `l2InnerVec` biorthogonality corollary for `tetCurlPrimal` and `tetCurlDual`. -/
theorem l2InnerVec_tetCurlPrimal_tetCurlDual {p : ℕ} (μ ν : TetCurlIdx p) :
    l2InnerVec refTetrahedron (tetCurlPrimal μ : Vec3 → Vec3) (tetCurlDual ν : Vec3 → Vec3) =
      kroneckerDelta μ ν := by
  simpa [l2BilinVec_apply] using l2BilinVec_tetCurlPrimal_tetCurlDual μ ν

/-- Tetrahedral `H(\mathrm{curl})` Petrov--Galerkin projection operator `𝒫_p`. -/
noncomputable def tetCurlProj (p : ℕ) :
    contOnSubmodule refTetrahedron Vec3 →ₗ[ℝ] contOnSubmodule refTetrahedron Vec3 :=
  biorthogonalProj (l2BilinVec isCompact_refTetrahedron) (@tetCurlPrimal p) (@tetCurlDual p)
/-- Definitional expansion of `tetCurlProj`. -/
theorem tetCurlProj_def (p : ℕ) : ⇑(tetCurlProj p) = fun u ↦ ∑ μ : TetCurlIdx p,
    l2BilinVec isCompact_refTetrahedron u (tetCurlDual μ) • tetCurlPrimal μ :=
  biorthogonalProj_def _ _ _
/-- Pointwise evaluation of `tetCurlProj p`. -/
@[simp] theorem tetCurlProj_apply (p : ℕ) (u : contOnSubmodule refTetrahedron Vec3) :
    tetCurlProj p u = ∑ μ : TetCurlIdx p,
      l2BilinVec isCompact_refTetrahedron u (tetCurlDual μ) • tetCurlPrimal μ :=
  biorthogonalProj_apply _ _ _ u
/-- Values of `tetCurlProj p` lie in the primal span. -/
theorem tetCurlProj_mem_span (p : ℕ) (u : contOnSubmodule refTetrahedron Vec3) :
    tetCurlProj p u ∈ Submodule.span ℝ (Set.range (@tetCurlPrimal p)) :=
  biorthogonalProj_mem_span _ _ _ u
/-- Reproduction of primal basis elements under `tetCurlProj p`. -/
theorem tetCurlProj_apply_primal {p : ℕ} (μ : TetCurlIdx p) :
    tetCurlProj p (tetCurlPrimal μ) = tetCurlPrimal μ :=
  biorthogonalProj_apply_primal _ _ _ l2BilinVec_tetCurlPrimal_tetCurlDual μ
/-- Idempotence of `tetCurlProj p`. -/
theorem tetCurlProj_idem (p : ℕ) (u : contOnSubmodule refTetrahedron Vec3) :
    tetCurlProj p (tetCurlProj p u) = tetCurlProj p u :=
  biorthogonalProj_idem _ _ _ l2BilinVec_tetCurlPrimal_tetCurlDual u
/-- Petrov--Galerkin variational characterization of `tetCurlProj p`. -/
theorem tetCurlProj_petrovGalerkin (p : ℕ) (u : contOnSubmodule refTetrahedron Vec3)
    {v : contOnSubmodule refTetrahedron Vec3}
    (hv : v ∈ Submodule.span ℝ (Set.range (@tetCurlDual p))) :
    l2BilinVec isCompact_refTetrahedron (tetCurlProj p u) v =
      l2BilinVec isCompact_refTetrahedron u v :=
  biorthogonalProj_petrovGalerkin _ _ _ l2BilinVec_tetCurlPrimal_tetCurlDual u hv
/-- Uniqueness of the Petrov--Galerkin projection inside the primal span. -/
theorem eq_tetCurlProj_of_petrovGalerkin (p : ℕ) (u q : contOnSubmodule refTetrahedron Vec3)
    (hq : q ∈ Submodule.span ℝ (Set.range (@tetCurlPrimal p)))
    (hpg : ∀ v ∈ Submodule.span ℝ (Set.range (@tetCurlDual p)),
      l2BilinVec isCompact_refTetrahedron q v = l2BilinVec isCompact_refTetrahedron u v) :
    q = tetCurlProj p u :=
  eq_biorthogonalProj_of_petrovGalerkin _ _ _ l2BilinVec_tetCurlPrimal_tetCurlDual u q hq hpg
/-- Linear independence of both primal and dual tetrahedral `H(\mathrm{curl})` families. -/
theorem tetCurl_linearIndependent (p : ℕ) :
    LinearIndependent ℝ (@tetCurlPrimal p) ∧ LinearIndependent ℝ (@tetCurlDual p) :=
  linearIndependent_of_biorthogonal _ _ _ l2BilinVec_tetCurlPrimal_tetCurlDual

/-! ### 4. Remarks 4.13--4.14 and Section 4.3 Errata Counterexamples -/

private lemma eval_mvPolynomial_aeval_vec3 (f : Fin 3 → ℝ[X]) (p : ℝ → Vec3)
    (hcoord : ∀ t (i : Fin 3), (f i).eval t = p t i) (Q : MvPolynomial (Fin 3) ℝ) (t : ℝ) :
    (MvPolynomial.aeval f Q).eval t = MvPolynomial.eval (p t) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add a b ha hb => rw [map_add, map_add, Polynomial.eval_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, Polynomial.eval_mul, ha,
      hcoord t i]

private lemma not_mvPolynomial_slice {P : ℝ[X]} {d : ℕ} (hd : d < P.natDegree)
    {u w0 c t₀ a b : ℝ} (hu : u ≠ 0) (hab : a < b) (ht₀ : w0 - c * t₀ = 0)
    {Q : MvPolynomial (Fin 3) ℝ} {f : Fin 3 → ℝ[X]} {p : ℝ → Vec3}
    (haeval : ∀ t, (MvPolynomial.aeval f Q).eval t = MvPolynomial.eval (p t) Q)
    (hslice : ∀ t ∈ Ioo a b, w0 - c * t ≠ 0 ∧
      P.eval (u / (w0 - c * t)) * (w0 - c * t) ^ d = MvPolynomial.eval (p t) Q) : False := by
  have hP0 : P ≠ 0 := fun h ↦ by rw [h, Polynomial.natDegree_zero] at hd; omega
  set n : ℕ := P.natDegree
  have hcoeff : P.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  let L : ℝ[X] := ∑ r ∈ Finset.range (n + 1),
    Polynomial.C (P.coeff r * u ^ r) *
      (Polynomial.C w0 - Polynomial.C c * Polynomial.X) ^ (n - r)
  let R : ℝ[X] := MvPolynomial.aeval f Q *
    (Polynomial.C w0 - Polynomial.C c * Polynomial.X) ^ (n - d)
  have hLeval (t : ℝ) : L.eval t = homogPolyEval P n u (w0 - c * t) := by
    dsimp [L]; rw [← Polynomial.coe_evalRingHom, map_sum, homogPolyEval_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, mul_assoc]
  have hInf : Set.Infinite {t : ℝ | L.eval t = R.eval t} := by
    refine (Set.Ioo_infinite hab).mono fun t ht ↦ ?_
    obtain ⟨hwt, hqt⟩ := hslice t ht
    have hpow : (w0 - c * t) ^ n = (w0 - c * t) ^ d * (w0 - c * t) ^ (n - d) := by
      rw [← pow_add, Nat.add_sub_of_le hd.le]
    rw [Set.mem_ofPred_eq, hLeval,
      ← eval_div_mul_pow_eq_homogPolyEval (le_refl n) (Or.inl hwt), hpow, ← mul_assoc, hqt]
    dsimp [R]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, haeval]
  have hev := congrArg (Polynomial.eval t₀) (Polynomial.eq_of_infinite_eval_eq L R hInf)
  have hLt : L.eval t₀ = P.coeff n * u ^ n := by
    rw [hLeval, ht₀, homogPolyEval_def, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have h0 : ∑ r ∈ Finset.range n, P.coeff r * u ^ r * (0 : ℝ) ^ (n - r) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hrn : n - r ≠ 0 := by have := Finset.mem_range.mp hr; omega
        simp [zero_pow hrn]
    rw [h0, zero_add]
  have hRt : R.eval t₀ = 0 := by
    dsimp [R]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, ht₀, zero_pow (by omega : n - d ≠ 0), mul_zero]
  rw [hLt, hRt] at hev
  exact mul_ne_zero hcoeff (pow_ne_zero n hu) hev

private lemma not_mvPolynomial_scale_x {P : ℝ[X]} {d : ℕ} (hd : d < P.natDegree) :
    ¬ ∃ Q : MvPolynomial (Fin 3) ℝ, ∀ p ∈ openRefTetrahedron,
      P.eval (4 * p 0 / (1 - 2 * p 1 - p 2)) * ((1 - 2 * p 1 - p 2) / 4) ^ d =
        MvPolynomial.eval p Q := by
  rintro ⟨Q, hQ⟩
  refine not_mvPolynomial_slice hd (u := 1 / 16) (w0 := 1 / 4) (c := 1 / 2) (t₀ := 1 / 2)
    (a := -1 / 4) (b := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (eval_mvPolynomial_aeval_vec3 ![Polynomial.C (1 / 16 : ℝ), Polynomial.X, 0]
      (fun t ↦ vec3 (1 / 16) t 0) (fun t i ↦ by fin_cases i <;> simp) Q)
    (fun t ht ↦ ?_)
  have hmem : vec3 (1 / 16) t 0 ∈ openRefTetrahedron := by
    rw [mem_openRefTetrahedron_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [vec3_zero, vec3_one, vec3_two] <;>
      linarith [ht.1, ht.2]
  have hq := hQ (vec3 (1 / 16) t 0) hmem
  simp only [vec3_zero, vec3_one, vec3_two, sub_zero] at hq
  refine ⟨by linarith [ht.2], ?_⟩
  have hdiv : (1 / 16 : ℝ) / ((1 - 2 * t) / 4) = 4 * (1 / 16 : ℝ) / (1 - 2 * t) := by
    have : 1 - 2 * t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [show (1 / 4 : ℝ) - (1 / 2 : ℝ) * t = (1 - 2 * t) / 4 by ring, hdiv, hq]

private lemma not_mvPolynomial_scale_y {P : ℝ[X]} {d : ℕ} (hd : d < P.natDegree) :
    ¬ ∃ Q : MvPolynomial (Fin 3) ℝ, ∀ p ∈ openRefTetrahedron,
      P.eval (2 * p 1 / (1 - p 2)) * ((1 - p 2) / 2) ^ d = MvPolynomial.eval p Q := by
  rintro ⟨Q, hQ⟩
  refine not_mvPolynomial_slice hd (u := 1 / 4) (w0 := 1 / 2) (c := 1 / 2) (t₀ := 1)
    (a := -1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (eval_mvPolynomial_aeval_vec3 ![0, Polynomial.C (1 / 4 : ℝ), Polynomial.X]
      (fun t ↦ vec3 0 (1 / 4) t) (fun t i ↦ by fin_cases i <;> simp) Q)
    (fun t ht ↦ ?_)
  have hmem : vec3 0 (1 / 4) t ∈ openRefTetrahedron := by
    rw [mem_openRefTetrahedron_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [vec3_zero, vec3_one, vec3_two] <;>
      linarith [ht.1, ht.2]
  have hq := hQ (vec3 0 (1 / 4) t) hmem
  simp only [vec3_one, vec3_two] at hq
  refine ⟨by linarith [ht.2], ?_⟩
  have hdiv : (1 / 4 : ℝ) / ((1 - t) / 2) = 2 * (1 / 4 : ℝ) / (1 - t) := by
    have : 1 - t ≠ 0 := by linarith [ht.2]
    field_simp
  rw [show (1 / 2 : ℝ) - (1 / 2 : ℝ) * t = (1 - t) / 2 by ring, hdiv, hq]

/-- Remark 4.13 (`main.tex:882-884`), threshold direction: requiring the dual `\eta`- and
`\chi`-factors (cleared by `((1 - 2y - z)/4)^{dx}` and `((1 - z)/2)^{dy}`) to agree with
multivariate polynomials on `openRefTetrahedron` while matching the Duffy orthogonality weight
exponents `α - 1` and `β - 1` forces `2 * i ≤ α` and `2 * i + 2 * j ≤ β`. At the minimal
indices `α = 2 * i`, `β = 2 * i + 2 * j`, polynomial clearing is minimal (`dx = i - 1`,
`dy = j - 1`) and recovers the continuous biorthogonal dual `tetDualB i j k`. -/
theorem remark_minimal_jacobi_index_threshold {i j k α β dx dy : ℕ}
    (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hPx : ∃ P : MvPolynomial (Fin 3) ℝ, ∀ p ∈ openRefTetrahedron,
      (legendrePoly (i - 1)).eval (4 * p 0 / (1 - 2 * p 1 - p 2)) *
        ((1 - 2 * p 1 - p 2) / 4) ^ dx = MvPolynomial.eval p P)
    (hPy : ∃ Q : MvPolynomial (Fin 3) ℝ, ∀ p ∈ openRefTetrahedron,
      (Polynomial.jacobiPoly ℝ ((α : ℝ) - 1) 1 (j - 1)).eval (2 * p 1 / (1 - p 2)) *
        ((1 - p 2) / 2) ^ dy = MvPolynomial.eval p Q)
    (hα_match : (i - 1) + dx + 1 = α - 1)
    (hβ_match : (i - 1 + j) + (dx + dy) + 2 = β - 1) :
    2 * i ≤ α ∧ 2 * i + 2 * j ≤ β ∧
      (α = 2 * i → β = 2 * i + 2 * j → dx = i - 1 ∧ dy = j - 1) ∧
      ContinuousOn (tetDualB i j k) refTetrahedron ∧
      l2InnerVec refTetrahedron (tetCurlAuxI i j k) (tetDualB i j k) = (tetAlpha1 i j k)⁻¹ := by
  have hdx : i - 1 ≤ dx := by
    by_contra hlt
    exact not_mvPolynomial_scale_x (by rw [natDegree_legendrePoly]; omega) hPx
  have hαgt : (-1 : ℝ) < (α : ℝ) - 1 := by
    have : (3 : ℝ) ≤ α := by exact_mod_cast (by omega : 3 ≤ α)
    linarith
  have hdy : j - 1 ≤ dy := by
    by_contra hlt
    have hlt' : dy < (Polynomial.jacobiPoly ℝ ((α : ℝ) - 1) 1 (j - 1)).natDegree := by
      rw [Polynomial.natDegree_jacobiPoly_of_gt_neg_one hαgt (by norm_num)]; omega
    exact not_mvPolynomial_scale_y hlt' hPy
  refine ⟨by omega, by omega, fun _ _ ↦ ⟨by omega, by omega⟩, continuousOn_tetDualB i j k, ?_⟩
  rw [l2InnerVec_tetCurlAuxI_tetDualB hi hj hk hi hj hk]; simp

/-- Remark 4.13 (`main.tex:882-884`), sub-minimal obstruction:
lowering the polynomial clearing exponent below `i - 1` or `j - 1` prevents agreement with any
multivariate polynomial on `openRefTetrahedron`; at `i = 2`, lowering `α` to `3` leaves
`p ↦ L₁(4 p 0 / (1 - 2 p 1 - p 2))` discontinuous on `refTetrahedron`, and lowering `α ≤ 2`
produces an unbounded rational factor `(2 (1 - p 2) / (1 - 2 p 1 - p 2))^(3 - α)`. -/
theorem remark_minimal_jacobi_index_singularity :
    (∀ {i d : ℕ}, 2 ≤ i → d < i - 1 →
      ¬ ∃ P : MvPolynomial (Fin 3) ℝ, ∀ p ∈ openRefTetrahedron,
        (legendrePoly (i - 1)).eval (4 * p 0 / (1 - 2 * p 1 - p 2)) *
          ((1 - 2 * p 1 - p 2) / 4) ^ d = MvPolynomial.eval p P) ∧
    (∀ {α j d : ℕ}, 1 ≤ α → 2 ≤ j → d < j - 1 →
      ¬ ∃ Q : MvPolynomial (Fin 3) ℝ, ∀ p ∈ openRefTetrahedron,
        (Polynomial.jacobiPoly ℝ ((α : ℝ) - 1) 1 (j - 1)).eval (2 * p 1 / (1 - p 2)) *
          ((1 - p 2) / 2) ^ d = MvPolynomial.eval p Q) ∧
    (¬ ContinuousOn
      (fun p : Vec3 ↦ (legendrePoly 1).eval (4 * p 0 / (1 - 2 * p 1 - p 2)))
      refTetrahedron) ∧
    (∀ α : ℕ, α ≤ 2 → ∀ M : ℝ, ∃ p ∈ openRefTetrahedron,
      M < (2 * (1 - p 2) / (1 - 2 * p 1 - p 2)) ^ (3 - α)) := by
  refine ⟨fun {i d} _ hd ↦ not_mvPolynomial_scale_x (by rw [natDegree_legendrePoly]; exact hd),
    fun {α j d} hα _ hd ↦ ?_, ?_, ?_⟩
  · have hαgt : (-1 : ℝ) < (α : ℝ) - 1 := by
      have : (1 : ℝ) ≤ α := by exact_mod_cast hα
      linarith
    exact not_mvPolynomial_scale_y
      (by rw [Polynomial.natDegree_jacobiPoly_of_gt_neg_one hαgt (by norm_num)]; exact hd)
  · intro hc
    let f : Vec3 → ℝ := fun p ↦ (legendrePoly 1).eval (4 * p 0 / (1 - 2 * p 1 - p 2))
    let p₀ : Vec3 := vec3 0 (1 / 2) 0
    have hp₀ : p₀ ∈ refTetrahedron := by
      rw [mem_refTetrahedron_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [p₀, vec3_zero, vec3_one, vec3_two] <;>
        norm_num
    obtain ⟨δ, hδ, hdist⟩ := Metric.continuousOn_iff.mp hc p₀ hp₀ (1 / 2) (by norm_num)
    let r : ℝ := min (1 / 2) (δ / 2)
    have hr0 : 0 < r := lt_min (by norm_num) (half_pos hδ)
    have hr1 : r ≤ 1 / 2 := min_le_left _ _
    have hr2 : r ≤ δ / 2 := min_le_right _ _
    let q₁ : Vec3 := duffyTet (1 / 2) (1 - r) 0
    let q₂ : Vec3 := duffyTet (-1 / 2) (1 - r) 0
    have hq₁ : q₁ ∈ refTetrahedron := duffyTet_mem_refTetrahedron
      (by norm_num) ⟨by linarith, by linarith⟩ (by norm_num)
    have hq₂ : q₂ ∈ refTetrahedron := duffyTet_mem_refTetrahedron
      (by norm_num) ⟨by linarith, by linarith⟩ (by norm_num)
    have hd_lt (s : ℝ) (hs : s = 1 / 2 ∨ s = -1 / 2) :
        dist (duffyTet s (1 - r) 0) p₀ < δ := by
      rw [dist_eq_norm]
      have hdiff : duffyTet s (1 - r) 0 - p₀ = vec3 (s * r / 4) (-r / 2) 0 := by
        refine ext_vec3 ?_ ?_ ?_ <;> simp [p₀] <;> ring
      have hs2 : s ^ 2 = 1 / 4 := by rcases hs with rfl | rfl <;> norm_num
      have hsq : ‖duffyTet s (1 - r) 0 - p₀‖ ^ 2 = (17 / 64 : ℝ) * r ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, hdiff, inner_vec3]
        linear_combination (r ^ 2 / 16) * hs2
      have hlt : ‖duffyTet s (1 - r) 0 - p₀‖ < r := by
        nlinarith [norm_nonneg (duffyTet s (1 - r) 0 - p₀), sq_pos_of_pos hr0]
      linarith
    have he₁ : dist (f q₁) (f p₀) < 1 / 2 := hdist q₁ hq₁ (hd_lt _ (Or.inl rfl))
    have he₂ : dist (f q₂) (f p₀) < 1 / 2 := hdist q₂ hq₂ (hd_lt _ (Or.inr rfl))
    have hfq₁ : f q₁ = 1 / 2 := by
      dsimp [f, q₁]
      rw [legendrePoly_one, Polynomial.eval_X, four_mul_duffyTet_div (by linarith) (by norm_num)]
    have hfq₂ : f q₂ = -(1 / 2) := by
      dsimp [f, q₂]
      rw [legendrePoly_one, Polynomial.eval_X, four_mul_duffyTet_div (by linarith) (by norm_num)]
      ring
    rw [Real.dist_eq, hfq₁, abs_lt] at he₁
    rw [Real.dist_eq, hfq₂, abs_lt] at he₂
    linarith
  · intro α hα M
    let t : ℝ := max M 1 + 1
    have ht1 : 1 < t := by dsimp [t]; linarith [le_max_right M 1]
    have htM : M < t := by dsimp [t]; linarith [le_max_left M 1]
    let χ : ℝ := 1 - 1 / t
    have hχ1 : χ < 1 := by dsimp [χ]; linarith [div_pos one_pos (by linarith : 0 < t)]
    have hχ0 : 0 < χ := by dsimp [χ]; rw [sub_pos, div_lt_one (by linarith)]; exact ht1
    refine ⟨duffyTet 0 χ 0,
      duffyTet_mem_openRefTetrahedron (by norm_num) ⟨by linarith, hχ1⟩ (by norm_num), ?_⟩
    have hden : 1 - 2 * duffyTet 0 χ 0 1 - duffyTet 0 χ 0 2 = 1 / t := by
      simp only [duffyTet_one, duffyTet_two, χ]; ring
    rw [hden, duffyTet_two, show 2 * (1 - (0 : ℝ)) / (1 / t) = 2 * t by norm_num]
    have hpow : 2 * t ≤ (2 * t) ^ (3 - α) := le_self_pow₀ (by linarith) (by omega)
    linarith

/-- Repaired common divisor `(2l + 2m - 1)(2l - 1)(2n + 2l + 2m - 1)` of `tetAlpha1`,
`tetAlpha2`, and `tetAlpha3` (`Remark 4.14`, `main.tex:887`, repairing `-2l - 2m` to
`+2l + 2m`). -/
noncomputable def tetRedDivisor (l m n : ℕ) : ℝ :=
  (2 * (l : ℝ) + 2 * (m : ℝ) - 1) * (2 * (l : ℝ) - 1) *
    (2 * (n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1)

/-- Definitional formula for `tetRedDivisor`. -/
theorem tetRedDivisor_def (l m n : ℕ) : tetRedDivisor l m n =
    (2 * (l : ℝ) + 2 * (m : ℝ) - 1) * (2 * (l : ℝ) - 1) *
      (2 * (n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1) := by rfl

/-- Positivity (hence non-vanishing) of `tetRedDivisor l m n` for `2 ≤ l`, `1 ≤ m`, `1 ≤ n`. -/
theorem tetRedDivisor_pos {l m n : ℕ} (hl : 2 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    0 < tetRedDivisor l m n := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < 2 * (l : ℝ) + 2 * (m : ℝ) - 1 := by linarith
  have h2 : 0 < 2 * (l : ℝ) - 1 := by linarith
  have h3 : 0 < 2 * (n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1 := by linarith
  unfold tetRedDivisor; positivity

/-- Remark 4.14 (`main.tex:886-888`), coefficient reduction: for all `2 ≤ l`, `1 ≤ m`, `1 ≤ n`,
dividing `tetAlpha1 l m n`, `tetAlpha2 l m n`, and `tetAlpha3 l m n` by `D = tetRedDivisor l m n`
cancels the three cubic factors and leaves the reduced polynomial expressions
`(1/32)(m + 2l - 1)(n + 2l + 2m - 1)`, `(1/64)(n + 2l + 2m - 1)`, and
`(-1/32) l (m + 2l - 1)`. -/
theorem remark_414_reduced_coefficients {l m n : ℕ} (hl : 2 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let D := tetRedDivisor l m n
    D ≠ 0 ∧
      tetAlpha1 l m n / D =
        (1 / 32 : ℝ) * ((m : ℝ) + 2 * (l : ℝ) - 1) *
          ((n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1) ∧
      tetAlpha2 l m n / D =
        (1 / 64 : ℝ) * ((n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1) ∧
      tetAlpha3 l m n / D =
        (-1 / 32 : ℝ) * (l : ℝ) * ((m : ℝ) + 2 * (l : ℝ) - 1) := by
  have hD : tetRedDivisor l m n ≠ 0 := (tetRedDivisor_pos hl hm hn).ne'
  refine ⟨hD, ?_, ?_, ?_⟩
  · rw [div_eq_iff hD, tetRedDivisor_def, tetAlpha1_def]; ring
  · rw [div_eq_iff hD, tetRedDivisor_def, tetAlpha2_def]; ring
  · rw [div_eq_iff hD, tetRedDivisor_def, tetAlpha3_def]; ring

/-- Remark 4.14 (`main.tex:886-888`), reduced biorthogonal pairing: using the reduced dual
coefficients from `remark_414_reduced_coefficients` scales `tetCurlDualI`--`III` by
`(tetRedDivisor l m n)⁻¹` and preserves the diagonal `L^2` element matrix against
`tetCurlBasisI`--`III` with positive diagonal entries `(tetRedDivisor l m n)⁻¹`. -/
theorem remark_414_reduced_biorthogonal {i j k l m n : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hk : 1 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) (t r : Fin 3) :
    let D := tetRedDivisor l m n
    let a1 := (1 / 32 : ℝ) * ((m : ℝ) + 2 * (l : ℝ) - 1) *
      ((n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1)
    let a2 := (1 / 64 : ℝ) * ((n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1)
    let a3 := (-1 / 32 : ℝ) * (l : ℝ) * ((m : ℝ) + 2 * (l : ℝ) - 1)
    let redDual : Fin 3 → Vec3 → Vec3 := fun
      | 0 => (1 / 2 : ℝ) • (a2 • tetDualC l m n + a3 • tetDualD l m n)
      | 1 => (1 / 2 : ℝ) • (a1 • tetDualB l m n - a2 • tetDualC l m n)
      | 2 => (1 / 2 : ℝ) • (a1 • tetDualB l m n - a3 • tetDualD l m n)
    0 < D ∧
      redDual r = D⁻¹ • (match r with
        | 0 => tetCurlDualI l m n
        | 1 => tetCurlDualII l m n
        | 2 => tetCurlDualIII l m n) ∧
      l2InnerVec refTetrahedron
        (match t with
        | 0 => tetCurlBasisI i j k
        | 1 => tetCurlBasisII i j k
        | 2 => tetCurlBasisIII i j k)
        (redDual r) =
        D⁻¹ * kroneckerDelta i l * kroneckerDelta j m * kroneckerDelta k n *
          kroneckerDelta r t := by
  have hDpos := tetRedDivisor_pos hl hm hn
  obtain ⟨_, ha1, ha2, ha3⟩ := remark_414_reduced_coefficients hl hm hn
  have h0 : (1 / 2 : ℝ) • (((1 / 64 : ℝ) * ((n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1)) •
        tetDualC l m n + ((-1 / 32 : ℝ) * (l : ℝ) * ((m : ℝ) + 2 * (l : ℝ) - 1)) •
        tetDualD l m n) = (tetRedDivisor l m n)⁻¹ • tetCurlDualI l m n := by
    rw [← ha2, ← ha3]; ext p q
    simp only [Pi.smul_apply, Pi.add_apply, tetCurlDualI_def, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, div_eq_inv_mul]
    ring
  have h1 : (1 / 2 : ℝ) • (((1 / 32 : ℝ) * ((m : ℝ) + 2 * (l : ℝ) - 1) *
        ((n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1)) • tetDualB l m n -
        ((1 / 64 : ℝ) * ((n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1)) • tetDualC l m n) =
      (tetRedDivisor l m n)⁻¹ • tetCurlDualII l m n := by
    rw [← ha1, ← ha2]; ext p q
    simp only [Pi.smul_apply, Pi.sub_apply, tetCurlDualII_def, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, div_eq_inv_mul]
    ring
  have h2 : (1 / 2 : ℝ) • (((1 / 32 : ℝ) * ((m : ℝ) + 2 * (l : ℝ) - 1) *
        ((n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1)) • tetDualB l m n -
        ((-1 / 32 : ℝ) * (l : ℝ) * ((m : ℝ) + 2 * (l : ℝ) - 1)) • tetDualD l m n) =
      (tetRedDivisor l m n)⁻¹ • tetCurlDualIII l m n := by
    rw [← ha1, ← ha3]; ext p q
    simp only [Pi.smul_apply, Pi.sub_apply, tetCurlDualIII_def, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, div_eq_inv_mul]
    ring
  dsimp only
  refine ⟨hDpos, ?_, ?_⟩
  · fin_cases r <;> assumption
  · fin_cases r
    · have hp := l2InnerVec_tetCurl_typeI_II_III hi hj hk hl hm hn t 0
      change _ = (tetRedDivisor l m n)⁻¹ * kroneckerDelta i l * kroneckerDelta j m *
        kroneckerDelta k n * kroneckerDelta 0 t
      rw [h0, l2InnerVec_smul_right]
      exact (congrArg ((tetRedDivisor l m n)⁻¹ * ·) hp).trans (by ring)
    · have hp := l2InnerVec_tetCurl_typeI_II_III hi hj hk hl hm hn t 1
      change _ = (tetRedDivisor l m n)⁻¹ * kroneckerDelta i l * kroneckerDelta j m *
        kroneckerDelta k n * kroneckerDelta 1 t
      rw [h1, l2InnerVec_smul_right]
      exact (congrArg ((tetRedDivisor l m n)⁻¹ * ·) hp).trans (by ring)
    · have hp := l2InnerVec_tetCurl_typeI_II_III hi hj hk hl hm hn t 2
      change _ = (tetRedDivisor l m n)⁻¹ * kroneckerDelta i l * kroneckerDelta j m *
        kroneckerDelta k n * kroneckerDelta 2 t
      rw [h2, l2InnerVec_smul_right]
      exact (congrArg ((tetRedDivisor l m n)⁻¹ * ·) hp).trans (by ring)

/-- Counterexample to the literal Remark 4.14 divisor `(2l+2m-1)(2l-1)(2n-2l-2m-1)`
(`main.tex:887`): at `(l, m, n) = (2, 1, 1)`, `2n - 2l - 2m - 1 = -5 ≠ 7 = 2n + 2l + 2m - 1` and
dividing `tetAlpha1 2 1 1` by `(2l + 2m - 1)(2l - 1)(2n - 2l - 2m - 1) = -75` fails to clear the
common factor `(2l + 2m - 1)(2l - 1)(2n + 2l + 2m - 1) = 105`. -/
theorem remark_414_divisor_counterexample :
    (2 * (1 : ℝ) - 2 * 2 - 2 * 1 - 1) = -5 ∧
      (2 * (1 : ℝ) + 2 * 2 + 2 * 1 - 1) = 7 ∧
      tetAlpha1 2 1 1 / ((2 * 2 + 2 * 1 - 1) * (2 * 2 - 1) * (2 * 1 - 2 * 2 - 2 * 1 - 1)) =
        -(21 / 20 : ℝ) ∧
      tetAlpha1 2 1 1 / ((2 * 2 + 2 * 1 - 1) * (2 * 2 - 1) * (2 * 1 + 2 * 2 + 2 * 1 - 1)) =
        3 / 4 := by
  rw [tetAlpha1_def]; norm_num

/-- Counterexample to literal `main.tex:750`, which writes `\chi = (1 - 2y - z) / 4` instead of
`2y / (1 - z)`: at `p = duffyTet 0 (1 / 2) 0 = vec3 0 (1 / 4) 0 ∈ openRefTetrahedron`,
`(1 - 2 p 1 - p 2) / 4 = 1 / 8 ≠ 1 / 2 = 2 p 1 / (1 - p 2)`. -/
theorem tet_duffy_chi_main750_counterexample :
    let p : Vec3 := duffyTet 0 (1 / 2) 0
    p ∈ openRefTetrahedron ∧ (1 - 2 * p 1 - p 2) / 4 = 1 / 8 ∧
      2 * p 1 / (1 - p 2) = 1 / 2 ∧ (1 - 2 * p 1 - p 2) / 4 ≠ 2 * p 1 / (1 - p 2) := by
  refine ⟨duffyTet_mem_openRefTetrahedron (by norm_num) (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · simp [duffyTet_one, duffyTet_two]; norm_num
  · simp [duffyTet_one, duffyTet_two]
  · simp [duffyTet_one, duffyTet_two]; norm_num

/-- Counterexample to the literal coefficient `1/2^7` in `main.tex:780` and `2^7` in
`main.tex:841`: at `(i, j, k) = (2, 1, 1)`, `\langle \tilde{v}_{211}^{\blacktriangle, I},
B_{211} \rangle = 4 / 315` (`tetAlpha1 2 1 1 = 315 / 4`), whereas `(1 / 2^7) * 3 * 5 * 4 * 7 * 6 =
315 / 16` gives pairing `1 / 4 ≠ 1`. -/
theorem tetAlpha1_power_of_two_counterexample :
    l2InnerVec refTetrahedron (tetCurlAuxI 2 1 1) (tetDualB 2 1 1) = 4 / 315 ∧
      let α_lit : ℝ := (1 / 128 : ℝ) * (2 * 2 - 1) * (2 * 1 + 2 * 2 - 1) * (1 + 2 * 2 - 1) *
        (2 * 1 + 2 * 2 + 2 * 1 - 1) * (1 + 2 * 2 + 2 * 1 - 1)
      α_lit ≠ tetAlpha1 2 1 1 ∧
        l2InnerVec refTetrahedron (tetCurlAuxI 2 1 1) (α_lit • tetDualB 2 1 1) = 1 / 4 ∧
        l2InnerVec refTetrahedron (tetCurlAuxI 2 1 1) (α_lit • tetDualB 2 1 1) ≠ 1 := by
  have hraw : l2InnerVec refTetrahedron (tetCurlAuxI 2 1 1) (tetDualB 2 1 1) = 4 / 315 := by
    rw [l2InnerVec_tetCurlAuxI_tetDualB (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), kroneckerDelta_self, mul_one, tetAlpha1_def]
    norm_num
  refine ⟨hraw, ?_⟩
  dsimp only
  have hsmul : l2InnerVec refTetrahedron (tetCurlAuxI 2 1 1)
      (((1 / 128 : ℝ) * (2 * 2 - 1) * (2 * 1 + 2 * 2 - 1) * (1 + 2 * 2 - 1) *
        (2 * 1 + 2 * 2 + 2 * 1 - 1) * (1 + 2 * 2 + 2 * 1 - 1)) • tetDualB 2 1 1) = 1 / 4 := by
    rw [l2InnerVec_smul_right, hraw]; norm_num
  exact ⟨by rw [tetAlpha1_def]; norm_num, hsmul, by rw [hsmul]; norm_num⟩

/-- Counterexample to the sign and constant `+2^6` in `main.tex:844`: at `(i, j, k) = (2, 1, 1)`,
`\langle \tilde{v}_{211}^{\blacktriangle, III}, D_{211} \rangle = -4 / 105 ≠ 8 / 105`. -/
theorem tetCurlAuxIII_tetDualD_sign_counterexample :
    l2InnerVec refTetrahedron (tetCurlAuxIII 2 1 1) (tetDualD 2 1 1) = -(4 / 105 : ℝ) ∧
      l2InnerVec refTetrahedron (tetCurlAuxIII 2 1 1) (tetDualD 2 1 1) ≠
        (64 : ℝ) / ((2 * 2 - 1) * (2 * (2 * 2 + 2 * 1 - 1) * (1 + 2 * 2 - 1) *
          (2 * 1 + 2 * 2 + 2 * 1 - 1))) := by
  have hraw : l2InnerVec refTetrahedron (tetCurlAuxIII 2 1 1) (tetDualD 2 1 1) =
      -(4 / 105 : ℝ) := by
    rw [l2InnerVec_tetCurlAuxIII_tetDualD (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), kroneckerDelta_self, mul_one, tetAlpha3_def]
    norm_num
  exact ⟨hraw, by rw [hraw]; norm_num⟩

/-- Counterexample to literal `main.tex:776`, which defines `b_{1mn}^{IV} = \alpha_{lmn}^{(4)}
\tilde{b}_{1mn}^I` using `tetDualB 1 m n` (at `l = 1`) and unbound `l`: at `(j, k) = (1, 1)` and
`(m, n) = (2, 1)` with `l = 2`, `\langle v_{111}^{IV}, \alpha^{(4)}_{21} \tilde{b}_{121}^I
\rangle = -16 / 15 ≠ 0`. -/
theorem tetCurlDualIV_main776_counterexample :
    l2InnerVec refTetrahedron (tetCurlBasisIV 1 1) (tetAlpha4 2 1 • tetDualB 1 2 1) =
      -(16 / 15 : ℝ) ∧
    l2InnerVec refTetrahedron (tetCurlBasisIV 1 1) (tetAlpha4 2 1 • tetDualB 1 2 1) ≠ 0 := by
  let g (χ : ℝ) : ℝ := ((1 - χ) / 2) * (integratedJacobiPoly 3 1).eval χ *
    (Polynomial.jacobiPoly ℝ 1 1 1).eval χ
  let h (z : ℝ) : ℝ := ((1 - z) / 2) ^ 2 * ((1 - z) / 2) ^ 1 *
    (integratedJacobiPoly 5 1).eval z * (Polynomial.jacobiPoly ℝ 5 1 0).eval z
  have hval : l2InnerVec refTetrahedron (tetCurlBasisIV 1 1)
      (tetAlpha4 2 1 • tetDualB 1 2 1) = -(16 / 15 : ℝ) := by
    rw [l2InnerVec_smul_right, l2InnerVec_def, integral_refTetrahedron_duffy_mul
      ((continuousOn_tetCurlBasisIV 1 1).inner (continuousOn_tetDualB 1 2 1))
      (f := fun _ ↦ (1 : ℝ)) (g := g) (h := h) continuousOn_const (by fun_prop) (by fun_prop)
      (fun η _ χ hχ z hz ↦ by
        rw [tetCurlBasisIV_duffy 1 1 hz.2.ne, tetDualB_duffy 1 2 1 hχ.2.ne hz.2.ne,
          real_inner_smul_left, inner_vec3]
        simp only [Nat.sub_self, legendrePoly_zero, Polynomial.eval_one, pow_zero, mul_one,
          one_mul, mul_zero, add_zero, show (2 : ℕ) - 1 = 1 by rfl]
        dsimp [g, h]; norm_num; ring)]
    have hη : ∫ _η in (-1 : ℝ)..1, (1 : ℝ) = 2 := by simp; norm_num
    have hχ : ∫ χ in (-1 : ℝ)..1, ((1 - χ) / 2) * g χ = -(2 / 15 : ℝ) := by
      have heq : (fun χ : ℝ ↦ ((1 - χ) / 2) * g χ) =
          fun χ ↦ 0 + (1 / 2) * χ + (-1 / 2) * χ ^ 2 + (-1 / 2) * χ ^ 3 + (1 / 2) * χ ^ 4 +
            0 * χ ^ 5 + 0 * χ ^ 6 := by
        ext χ; dsimp [g]
        rw [eval_integratedJacobiPoly_pos 3 (by omega), Polynomial.jacobiPoly_zero,
          Polynomial.jacobiPoly_one]
        simp only [Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        norm_num; ring
      rw [heq, integral_poly6]; norm_num
    have hz : ∫ z in (-1 : ℝ)..1, ((1 - z) / 2) ^ 2 * h z = 2 / 21 := by
      rw [show (fun z : ℝ ↦ ((1 - z) / 2) ^ 2 * h z) =
          fun z ↦ ((1 - z) / 2) ^ 5 * (1 + z) by
        ext z; dsimp [h]
        rw [eval_integratedJacobiPoly_pos 5 (by omega), Polynomial.jacobiPoly_zero,
          Polynomial.jacobiPoly_zero]
        simp only [Polynomial.eval_one]; ring,
        integral_half_one_sub_pow_mul_one_add 5]
      norm_num
    rw [hη, hχ, hz, tetAlpha4_def]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Counterexample to literal `main.tex:877`, which writes `P_{m-1}^{(2,1)}(y)` instead of
`P_{m-1}^{(2,1)}(2y/(1-z))`: at `(j, k) = (1, 1) ≠ (2, 1) = (m, n)`, the pairing with
`tetCurlBasisIV 1 1` equals `1 / 126 ≠ 0`. -/
theorem tetDualBIV_main877_y_counterexample :
    let B_lit : Vec3 → Vec3 := fun p ↦
      vec3 ((Polynomial.jacobiPoly ℝ 2 1 1).eval (p 1) * ((1 - p 2) / 2) ^ 1 *
        (Polynomial.jacobiPoly ℝ 6 1 0).eval (p 2)) 0 0
    l2InnerVec refTetrahedron (tetCurlBasisIV 1 1) B_lit = 1 / 126 ∧
      l2InnerVec refTetrahedron (tetCurlBasisIV 1 1) B_lit ≠ 0 := by
  let B₁ : Vec3 → Vec3 := fun p ↦ vec3 ((5 / 2 : ℝ) * p 1 * ((1 - p 2) / 2)) 0 0
  let B₂ : Vec3 → Vec3 := fun p ↦ vec3 ((1 / 2 : ℝ) * ((1 - p 2) / 2)) 0 0
  let B_lit : Vec3 → Vec3 := fun p ↦
    vec3 ((Polynomial.jacobiPoly ℝ 2 1 1).eval (p 1) * ((1 - p 2) / 2) ^ 1 *
      (Polynomial.jacobiPoly ℝ 6 1 0).eval (p 2)) 0 0
  have hB₁ : ContinuousOn B₁ refTetrahedron :=
    ContinuousOn.vec3
      (((continuousOn_const.mul (PiLp.continuous_apply 2 _ 1).continuousOn).mul
        ((continuousOn_const.sub (PiLp.continuous_apply 2 _ 2).continuousOn).div_const 2)))
      continuousOn_const continuousOn_const
  have hB₂ : ContinuousOn B₂ refTetrahedron :=
    ContinuousOn.vec3
      (continuousOn_const.mul
        ((continuousOn_const.sub (PiLp.continuous_apply 2 _ 2).continuousOn).div_const 2))
      continuousOn_const continuousOn_const
  have hsplit : B_lit = B₁ + B₂ := by
    ext p i; fin_cases i
    · dsimp [B_lit, B₁, B₂]
      rw [Polynomial.jacobiPoly_one, Polynomial.jacobiPoly_zero]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one]
      norm_num; ring
    · simp [B_lit, B₁, B₂]
    · simp [B_lit, B₁, B₂]
  have h1 : l2InnerVec refTetrahedron (tetCurlBasisIV 1 1) B₁ = -(1 / 42 : ℝ) := by
    let g (χ : ℝ) : ℝ := (5 / 2 : ℝ) * χ * ((1 - χ) / 2) * (integratedJacobiPoly 3 1).eval χ
    let h (z : ℝ) : ℝ := ((1 - z) / 2) ^ 4 * (integratedJacobiPoly 5 1).eval z
    rw [l2InnerVec_def, integral_refTetrahedron_duffy_mul
      ((continuousOn_tetCurlBasisIV 1 1).inner hB₁) (f := fun _ ↦ (1 : ℝ)) (g := g) (h := h)
      continuousOn_const (by fun_prop) (by fun_prop)
      (fun η _ χ _ z hz ↦ by
        rw [tetCurlBasisIV_duffy 1 1 hz.2.ne]
        simp only [B₁, duffyTet_one, duffyTet_two, real_inner_smul_left, inner_vec3]
        dsimp [g, h]; norm_num; ring)]
    have hη : ∫ _η in (-1 : ℝ)..1, (1 : ℝ) = 2 := by simp; norm_num
    have hχ : ∫ χ in (-1 : ℝ)..1, ((1 - χ) / 2) * g χ = -(1 / 6 : ℝ) := by
      have heq : (fun χ : ℝ ↦ ((1 - χ) / 2) * g χ) =
          fun χ ↦ 0 + (5 / 8) * χ + (-5 / 8) * χ ^ 2 + (-5 / 8) * χ ^ 3 + (5 / 8) * χ ^ 4 +
            0 * χ ^ 5 + 0 * χ ^ 6 := by
        ext χ; dsimp [g]
        rw [eval_integratedJacobiPoly_pos 3 (by omega), Polynomial.jacobiPoly_zero]
        simp only [Polynomial.eval_one]; norm_num; ring
      rw [heq, integral_poly6]; norm_num
    have hz : ∫ z in (-1 : ℝ)..1, ((1 - z) / 2) ^ 2 * h z = 1 / 14 := by
      rw [show (fun z : ℝ ↦ ((1 - z) / 2) ^ 2 * h z) =
          fun z ↦ ((1 - z) / 2) ^ 6 * (1 + z) by
        ext z; dsimp [h]
        rw [eval_integratedJacobiPoly_pos 5 (by omega), Polynomial.jacobiPoly_zero]
        simp only [Polynomial.eval_one]; ring,
        integral_half_one_sub_pow_mul_one_add 6]
      norm_num
    rw [hη, hχ, hz]; norm_num
  have h2 : l2InnerVec refTetrahedron (tetCurlBasisIV 1 1) B₂ = 2 / 63 := by
    let g (χ : ℝ) : ℝ := (1 / 2 : ℝ) * ((1 - χ) / 2) * (integratedJacobiPoly 3 1).eval χ
    let h (z : ℝ) : ℝ := ((1 - z) / 2) ^ 3 * (integratedJacobiPoly 5 1).eval z
    rw [l2InnerVec_def, integral_refTetrahedron_duffy_mul
      ((continuousOn_tetCurlBasisIV 1 1).inner hB₂) (f := fun _ ↦ (1 : ℝ)) (g := g) (h := h)
      continuousOn_const (by fun_prop) (by fun_prop)
      (fun η _ χ _ z hz ↦ by
        rw [tetCurlBasisIV_duffy 1 1 hz.2.ne]
        simp only [B₂, duffyTet_two, real_inner_smul_left, inner_vec3]
        dsimp [g, h]; norm_num; ring)]
    have hη : ∫ _η in (-1 : ℝ)..1, (1 : ℝ) = 2 := by simp; norm_num
    have hχ : ∫ χ in (-1 : ℝ)..1, ((1 - χ) / 2) * g χ = 1 / 6 := by
      have heq : (fun χ : ℝ ↦ ((1 - χ) / 2) * g χ) =
          fun χ ↦ (1 / 8) + (-1 / 8) * χ + (-1 / 8) * χ ^ 2 + (1 / 8) * χ ^ 3 +
            0 * χ ^ 4 + 0 * χ ^ 5 + 0 * χ ^ 6 := by
        ext χ; dsimp [g]
        rw [eval_integratedJacobiPoly_pos 3 (by omega), Polynomial.jacobiPoly_zero]
        simp only [Polynomial.eval_one]; norm_num; ring
      rw [heq, integral_poly6]; norm_num
    have hz : ∫ z in (-1 : ℝ)..1, ((1 - z) / 2) ^ 2 * h z = 2 / 21 := by
      rw [show (fun z : ℝ ↦ ((1 - z) / 2) ^ 2 * h z) =
          fun z ↦ ((1 - z) / 2) ^ 5 * (1 + z) by
        ext z; dsimp [h]
        rw [eval_integratedJacobiPoly_pos 5 (by omega), Polynomial.jacobiPoly_zero]
        simp only [Polynomial.eval_one]; ring,
        integral_half_one_sub_pow_mul_one_add 5]
      norm_num
    rw [hη, hχ, hz]; norm_num
  have hsum : l2InnerVec refTetrahedron (tetCurlBasisIV 1 1) B_lit = 1 / 126 := by
    rw [hsplit, l2InnerVec_add_right_of_continuousOn isCompact_refTetrahedron
      (continuousOn_tetCurlBasisIV 1 1) hB₁ hB₂, h1, h2]
    norm_num
  exact ⟨hsum, by rw [hsum]; norm_num⟩

/-- Counterexamples to literal `main.tex:630` (using `g_{ij} h_{ijk}`: e.g. at `i = 1`,
`\hat{P}_j^2` / `\hat{P}_k^{2+2j}`, or at `i = 2`, `\hat{P}_j^4` / `\hat{P}_k^{4+2j}`) and
`main.tex:860` (using `\hat{P}_j^1`): at `(j, k) = (2, 1) ≠ (1, 1) = (m, n)`, all three literal
type-IV expressions fail orthogonality against `tetCurlDualIV 1 1` (`-1/7`, `1/7`, and `-2/7`,
respectively). -/
theorem tetCurlBasisIV_630_860_counterexample :
    let v_630_i1 : Vec3 → Vec3 := fun p ↦
      ((integratedJacobiPoly 2 2).eval (2 * p 1 / (1 - p 2)) * ((1 - p 2) / 2) ^ 2 *
        (integratedJacobiPoly 6 1).eval (p 2)) • tetWhitneyEdge p
    let v_630_i2 : Vec3 → Vec3 := fun p ↦
      ((integratedJacobiPoly 4 2).eval (2 * p 1 / (1 - p 2)) * ((1 - p 2) / 2) ^ 2 *
        (integratedJacobiPoly 8 1).eval (p 2)) • tetWhitneyEdge p
    let v_860 : Vec3 → Vec3 := fun p ↦
      ((integratedJacobiPoly 1 2).eval (2 * p 1 / (1 - p 2)) * ((1 - p 2) / 2) ^ 2 *
        (integratedJacobiPoly 7 1).eval (p 2)) • tetWhitneyEdge p
    l2InnerVec refTetrahedron v_630_i1 (tetCurlDualIV 1 1) = -(1 / 7 : ℝ) ∧
      l2InnerVec refTetrahedron v_630_i1 (tetCurlDualIV 1 1) ≠ 0 ∧
      l2InnerVec refTetrahedron v_630_i2 (tetCurlDualIV 1 1) = 1 / 7 ∧
      l2InnerVec refTetrahedron v_630_i2 (tetCurlDualIV 1 1) ≠ 0 ∧
      l2InnerVec refTetrahedron v_860 (tetCurlDualIV 1 1) = -(2 / 7 : ℝ) ∧
      l2InnerVec refTetrahedron v_860 (tetCurlDualIV 1 1) ≠ 0 := by
  let v_630_i1 : Vec3 → Vec3 := fun p ↦
    ((integratedJacobiPoly 2 2).eval (2 * p 1 / (1 - p 2)) * ((1 - p 2) / 2) ^ 2 *
      (integratedJacobiPoly 6 1).eval (p 2)) • tetWhitneyEdge p
  let v_630_i2 : Vec3 → Vec3 := fun p ↦
    ((integratedJacobiPoly 4 2).eval (2 * p 1 / (1 - p 2)) * ((1 - p 2) / 2) ^ 2 *
      (integratedJacobiPoly 8 1).eval (p 2)) • tetWhitneyEdge p
  let v_860 : Vec3 → Vec3 := fun p ↦
    ((integratedJacobiPoly 1 2).eval (2 * p 1 / (1 - p 2)) * ((1 - p 2) / 2) ^ 2 *
      (integratedJacobiPoly 7 1).eval (p 2)) • tetWhitneyEdge p
  have hv630_1_cont : ContinuousOn v_630_i1 refTetrahedron :=
    ((continuousOn_refTetrahedron_scale_y (natDegree_integratedJacobiPoly_le 2 2)).mul
      (contPoly2 _).continuousOn).smul continuousOn_tetWhitneyEdge
  have hv630_2_cont : ContinuousOn v_630_i2 refTetrahedron :=
    ((continuousOn_refTetrahedron_scale_y (natDegree_integratedJacobiPoly_le 4 2)).mul
      (contPoly2 _).continuousOn).smul continuousOn_tetWhitneyEdge
  have hv860_cont : ContinuousOn v_860 refTetrahedron :=
    ((continuousOn_refTetrahedron_scale_y (natDegree_integratedJacobiPoly_le 1 2)).mul
      (contPoly2 _).continuousOn).smul continuousOn_tetWhitneyEdge
  have hz_int (α : ℝ) :
      ∫ z in (-1 : ℝ)..1,
        ((1 - z) / 2) ^ 2 * (((1 - z) / 2) ^ 3 * (integratedJacobiPoly α 1).eval z) = 2 / 21 := by
    rw [show (fun z : ℝ ↦
          ((1 - z) / 2) ^ 2 * (((1 - z) / 2) ^ 3 * (integratedJacobiPoly α 1).eval z)) =
        fun z ↦ ((1 - z) / 2) ^ 5 * (1 + z) by
      ext z
      rw [eval_integratedJacobiPoly_pos α (by omega), Polynomial.jacobiPoly_zero]
      simp only [Polynomial.eval_one]; ring,
      integral_half_one_sub_pow_mul_one_add 5]
    norm_num
  have h1 : l2InnerVec refTetrahedron v_630_i1 (tetCurlDualIV 1 1) = -(1 / 7 : ℝ) := by
    let g (χ : ℝ) : ℝ := ((1 - χ) / 2) * (integratedJacobiPoly 2 2).eval χ
    let h (z : ℝ) : ℝ := ((1 - z) / 2) ^ 3 * (integratedJacobiPoly 6 1).eval z
    rw [l2InnerVec_def, integral_refTetrahedron_duffy_mul
      (hv630_1_cont.inner (continuousOn_tetCurlDualIV 1 1))
      (f := fun _ ↦ tetAlpha4 1 1) (g := g) (h := h) continuousOn_const (by fun_prop)
      (by fun_prop) (fun η _ χ _ z hz ↦ by
        change inner ℝ (v_630_i1 (duffyTet η χ z))
          (tetAlpha4 1 1 • tetDualBIV 1 1 (duffyTet η χ z)) = _
        dsimp only [v_630_i1]
        rw [two_mul_duffyTet_div hz.2.ne, duffyTet_two, tetWhitneyEdge_duffy,
          tetDualBIV_duffy 1 1 hz.2.ne]
        simp only [Nat.sub_self, Polynomial.jacobiPoly_zero, Polynomial.eval_one, pow_zero,
          mul_one, real_inner_smul_left, real_inner_smul_right, inner_vec3]
        dsimp [g, h]; ring)]
    have hη : ∫ _η in (-1 : ℝ)..1, tetAlpha4 1 1 = 45 / 2 := by
      simp [tetAlpha4_def]; norm_num
    have hχ : ∫ χ in (-1 : ℝ)..1, ((1 - χ) / 2) * g χ = -(1 / 15 : ℝ) := by
      have heq : (fun χ : ℝ ↦ ((1 - χ) / 2) * g χ) =
          fun χ ↦ 0 + (1 / 4) * χ + (-1 / 4) * χ ^ 2 + (-1 / 4) * χ ^ 3 + (1 / 4) * χ ^ 4 +
            0 * χ ^ 5 + 0 * χ ^ 6 := by
        ext χ; dsimp [g]
        rw [eval_integratedJacobiPoly_pos 2 (by omega), Polynomial.jacobiPoly_one]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        norm_num; ring
      rw [heq, integral_poly6]; norm_num
    have hz : ∫ z in (-1 : ℝ)..1, ((1 - z) / 2) ^ 2 * h z = 2 / 21 := hz_int 6
    rw [hη, hχ, hz]; norm_num
  have h2 : l2InnerVec refTetrahedron v_630_i2 (tetCurlDualIV 1 1) = 1 / 7 := by
    let g (χ : ℝ) : ℝ := ((1 - χ) / 2) * (integratedJacobiPoly 4 2).eval χ
    let h (z : ℝ) : ℝ := ((1 - z) / 2) ^ 3 * (integratedJacobiPoly 8 1).eval z
    rw [l2InnerVec_def, integral_refTetrahedron_duffy_mul
      (hv630_2_cont.inner (continuousOn_tetCurlDualIV 1 1))
      (f := fun _ ↦ tetAlpha4 1 1) (g := g) (h := h) continuousOn_const (by fun_prop)
      (by fun_prop) (fun η _ χ _ z hz ↦ by
        change inner ℝ (v_630_i2 (duffyTet η χ z))
          (tetAlpha4 1 1 • tetDualBIV 1 1 (duffyTet η χ z)) = _
        dsimp only [v_630_i2]
        rw [two_mul_duffyTet_div hz.2.ne, duffyTet_two, tetWhitneyEdge_duffy,
          tetDualBIV_duffy 1 1 hz.2.ne]
        simp only [Nat.sub_self, Polynomial.jacobiPoly_zero, Polynomial.eval_one, pow_zero,
          mul_one, real_inner_smul_left, real_inner_smul_right, inner_vec3]
        dsimp [g, h]; ring)]
    have hη : ∫ _η in (-1 : ℝ)..1, tetAlpha4 1 1 = 45 / 2 := by
      simp [tetAlpha4_def]; norm_num
    have hχ : ∫ χ in (-1 : ℝ)..1, ((1 - χ) / 2) * g χ = 1 / 15 := by
      have heq : (fun χ : ℝ ↦ ((1 - χ) / 2) * g χ) =
          fun χ ↦ (1 / 8) + (1 / 4) * χ + (-1 / 2) * χ ^ 2 + (-1 / 4) * χ ^ 3 + (3 / 8) * χ ^ 4 +
            0 * χ ^ 5 + 0 * χ ^ 6 := by
        ext χ; dsimp [g]
        rw [eval_integratedJacobiPoly_pos 4 (by omega), Polynomial.jacobiPoly_one]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        norm_num; ring
      rw [heq, integral_poly6]; norm_num
    have hz : ∫ z in (-1 : ℝ)..1, ((1 - z) / 2) ^ 2 * h z = 2 / 21 := hz_int 8
    rw [hη, hχ, hz]; norm_num
  have h3 : l2InnerVec refTetrahedron v_860 (tetCurlDualIV 1 1) = -(2 / 7 : ℝ) := by
    let g (χ : ℝ) : ℝ := ((1 - χ) / 2) * (integratedJacobiPoly 1 2).eval χ
    let h (z : ℝ) : ℝ := ((1 - z) / 2) ^ 3 * (integratedJacobiPoly 7 1).eval z
    rw [l2InnerVec_def, integral_refTetrahedron_duffy_mul
      (hv860_cont.inner (continuousOn_tetCurlDualIV 1 1))
      (f := fun _ ↦ tetAlpha4 1 1) (g := g) (h := h) continuousOn_const (by fun_prop)
      (by fun_prop) (fun η _ χ _ z hz ↦ by
        change inner ℝ (v_860 (duffyTet η χ z))
          (tetAlpha4 1 1 • tetDualBIV 1 1 (duffyTet η χ z)) = _
        dsimp only [v_860]
        rw [two_mul_duffyTet_div hz.2.ne, duffyTet_two, tetWhitneyEdge_duffy,
          tetDualBIV_duffy 1 1 hz.2.ne]
        simp only [Nat.sub_self, Polynomial.jacobiPoly_zero, Polynomial.eval_one, pow_zero,
          mul_one, real_inner_smul_left, real_inner_smul_right, inner_vec3]
        dsimp [g, h]; ring)]
    have hη : ∫ _η in (-1 : ℝ)..1, tetAlpha4 1 1 = 45 / 2 := by
      simp [tetAlpha4_def]; norm_num
    have hχ : ∫ χ in (-1 : ℝ)..1, ((1 - χ) / 2) * g χ = -(2 / 15 : ℝ) := by
      have heq : (fun χ : ℝ ↦ ((1 - χ) / 2) * g χ) =
          fun χ ↦ (-1 / 16) + (1 / 4) * χ + (-1 / 8) * χ ^ 2 + (-1 / 4) * χ ^ 3 +
            (3 / 16) * χ ^ 4 + 0 * χ ^ 5 + 0 * χ ^ 6 := by
        ext χ; dsimp [g]
        rw [eval_integratedJacobiPoly_pos 1 (by omega), Polynomial.jacobiPoly_one]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        norm_num; ring
      rw [heq, integral_poly6]; norm_num
    have hz : ∫ z in (-1 : ℝ)..1, ((1 - z) / 2) ^ 2 * h z = 2 / 21 := hz_int 7
    rw [hη, hχ, hz]; norm_num
  exact ⟨h1, by rw [h1]; norm_num, h2, by rw [h2]; norm_num, h3, by rw [h3]; norm_num⟩

/-- Counterexample to the literal boundary term `2[x L_i(x)]_{-1}^1` in `main.tex:871`
(which writes `L_i` instead of `L_{i-1}` and `L_{-1}` instead of `2 L_{i-1}`): at `i = 3`,
the integral equals `4` whereas `2(1 * L_3(1) - (-1) * L_3(-1)) = 0`. -/
theorem ibp_nedelec_main871_counterexample :
    (∫ x in (-1 : ℝ)..1, (x / 2) * (2 * 3) * (Polynomial.jacobiPoly ℝ 1 1 1).eval x) = 4 ∧
      2 * (1 * (legendrePoly 3).eval 1 - (-1 : ℝ) * (legendrePoly 3).eval (-1)) = 0 ∧
      2 * (1 * (legendrePoly 3).eval 1 - (-1 : ℝ) * (legendrePoly 3).eval (-1)) ≠
        ∫ x in (-1 : ℝ)..1, (x / 2) * (2 * 3) * (Polynomial.jacobiPoly ℝ 1 1 1).eval x := by
  have hint :
      (∫ x in (-1 : ℝ)..1, (x / 2) * (2 * 3) * (Polynomial.jacobiPoly ℝ 1 1 1).eval x) = 4 := by
    have heq : (fun x : ℝ ↦ (x / 2) * (2 * 3) * (Polynomial.jacobiPoly ℝ 1 1 1).eval x) =
        fun x ↦ 0 + 0 * x + 6 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 := by
      ext x; rw [Polynomial.jacobiPoly_one]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      norm_num; ring
    rw [heq, integral_poly6]; norm_num
  have hbd : 2 * (1 * (legendrePoly 3).eval 1 - (-1 : ℝ) * (legendrePoly 3).eval (-1)) = 0 := by
    simp; norm_num
  exact ⟨hint, hbd, by rw [hint, hbd]; norm_num⟩

end Papers.arxiv_2310_06986
