module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Doron Gepner,
   "Relationship between two Calabi--Yau orbifolds arising as hyper--surfaces in a quotient of
   the same weighted projective space", arXiv:2306.06667 (v1), https://arxiv.org/abs/2306.06667v1,
   DOI: https://doi.org/10.1016/j.nuclphysb.2023.116313. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.SmoothHypersurface
public import Papers.arxiv_2306_06667.BivariateLoop
public import Papers.arxiv_2306_06667.Defs
public import Papers.arxiv_2306_06667.Orbifold

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# Explicit Loop-to-Fermat Solutions and Suspended Calabi--Yau Hypersurfaces

Formalization of Section 2 of Belavin and Gepner (`arXiv:2306.06667v1`, `main.tex:272-329`),
building on `Papers.arxiv_2306_06667.BivariateLoop`:
1. Explicit bivariate loop-to-Fermat witnesses and uniqueness results for $n = 3, 4, 5$, the
   $n = 4$ erratum disproof and sharp repair, and the $n = 6$ counterexample to uniqueness.
2. Suspended Calabi--Yau hypersurfaces $W_3, W_4 \subseteq \mathbb{P}_K^{n-1}$ for all $n \ge 3$:
   graded algebra equivalence, scheme isomorphisms on both `weightedHypersurface` and
   `projectiveHypersurface`, smoothness of relative dimension $n - 2$, true Krull dimension
   $n - 2$, and disproofs of the claimed dimensions $n / 3$ and $n$.

## Main declarations

- `Papers.arxiv_2306_06667.bivariateLoop_n3_witness`,
  `Papers.arxiv_2306_06667.bivariateLoop_n4_mainTex_erratum`,
  `Papers.arxiv_2306_06667.bivariateLoop_n4_repair`,
  `Papers.arxiv_2306_06667.bivariateLoop_n4_unique`,
  `Papers.arxiv_2306_06667.bivariateLoop_n5_exists_pos_and_neg`,
  `Papers.arxiv_2306_06667.bivariateLoop_n5_unique`,
  `Papers.arxiv_2306_06667.bivariateLoop_n6_nonunique`: explicit low-degree bivariate loop
  solutions, uniqueness, and errata (`main.tex:272-306`).
- `Papers.arxiv_2306_06667.suspendedLoopPoly`,
  `Papers.arxiv_2306_06667.suspendedFermatDefPoly`,
  `Papers.arxiv_2306_06667.suspendedResonanceAlgEquiv`,
  `Papers.arxiv_2306_06667.suspendedLoop_to_fermatDef_exists`,
  `Papers.arxiv_2306_06667.projectiveHypersurfaceIsoOfGradedAlgEquiv`,
  `Papers.arxiv_2306_06667.suspendedHypersurface_iso_exists`,
  `Papers.arxiv_2306_06667.suspendedLoop_smooth_and_dim`,
  `Papers.arxiv_2306_06667.suspendedLoop_dim_errata`: suspended hypersurfaces $W_3, W_4$,
  scheme isomorphisms, smoothness, and true dimension $n - 2$ (`main.tex:307-329`).

## Source correspondence

- `main.tex` (`arXiv:2306.06667v1`, Section 2, lines 272--329).

## Formalization Notes

- `main.tex:285`: for $n = 4$, the printed values $a_0 = -(1+i)/2 - \sqrt{2}$,
  $b_0 = (1+i)/2 - \sqrt{2}$ satisfy $C[W, y_1^4] = 17/2 \neq 1$ and $C[W, y_1^3 y_2] = 30 \neq 0$
  (`bivariateLoop_n4_mainTex_erratum`); replacing $\sqrt{2}$ by $1/\sqrt{2}$ solves
  $q_1 = q_2 = 0$ (`bivariateLoop_n4_repair`).
- `main.tex:307, 312`: the hypersurface $W_3 = 0 \subseteq \mathbb{P}_K^{n-1}$ has true dimension
  $n - 2$, not $n / 3$ (`main.tex:307`) or $n$ (`main.tex:312`) (`suspendedLoop_dim_errata`).
-/

public section

namespace Papers.arxiv_2306_06667

open CategoryTheory AlgebraicGeometry MvPolynomial

section BivariateLowDegreeExamples


/-- Explicit $n = 3$ witness (`main.tex:272-281`): $a_0 = -1$, $b_0 = \exp(i\pi / 3)$ solves
$q_1 = q_2 = 0$ with $a_0^2 - b_0^2 \neq 0$ and sends $x_1^2 x_2 + x_2^2 x_1$ to
$y_1^3 + y_2^3$. -/
theorem bivariateLoop_n3_witness :
    let a₀ : ℂ := -1
    let b₀ : ℂ := Complex.exp (Complex.I * Real.pi / 3)
    a₀ ^ 2 - b₀ ^ 2 ≠ 0 ∧
      bivariateLoopKeyPoly₁ 3 a₀ b₀ = 0 ∧
      bivariateLoopKeyPoly₂ 3 a₀ b₀ = 0 ∧
      resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance a₀ b₀)
        (bivariateLoopPoly ℂ 3) = bivariateFermatPoly ℂ 3 := by
  extract_lets a₀ b₀
  have hb3 : b₀ ^ 3 = -1 := by
    change Complex.exp (Complex.I * Real.pi / 3) ^ 3 = -1
    rw [← Complex.exp_nat_mul,
      show ((3 : ℕ) : ℂ) * (Complex.I * Real.pi / 3) = Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have hbre : b₀.re = 1 / 2 := by
    have harg : Complex.I * Real.pi / 3 = ↑(Real.pi / 3) * Complex.I := by push_cast; ring
    change (Complex.exp (Complex.I * Real.pi / 3)).re = 1 / 2
    rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
  have hb_ne : b₀ + 1 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp [hbre] at hre; norm_num at hre
  have hb2 : b₀ ^ 2 - b₀ + 1 = 0 := by
    have hfac : (b₀ + 1) * (b₀ ^ 2 - b₀ + 1) = b₀ ^ 3 + 1 := by ring
    rw [hb3, neg_add_cancel, mul_eq_zero] at hfac
    exact hfac.resolve_left hb_ne
  have hdet : a₀ ^ 2 - b₀ ^ 2 ≠ 0 := fun h0 ↦ by
    have heq : a₀ ^ 2 - b₀ ^ 2 = 2 - b₀ := by
      calc a₀ ^ 2 - b₀ ^ 2 = 2 - b₀ - (b₀ ^ 2 - b₀ + 1) := by simp only [a₀]; ring
        _ = 2 - b₀ := by rw [hb2, sub_zero]
    rw [heq] at h0
    have hre := congrArg Complex.re h0; simp [hbre] at hre; norm_num at hre
  have hq1 : bivariateLoopKeyPoly₁ 3 a₀ b₀ = 0 := by
    rw [bivariateLoopKeyPoly₁_def]
    calc a₀ * b₀ * (a₀ ^ (3 - 2) + b₀ ^ (3 - 2)) - 1 = -(b₀ ^ 2 - b₀ + 1) := by
          simp only [a₀]; ring
      _ = 0 := by rw [hb2, neg_zero]
  have hq2 : bivariateLoopKeyPoly₂ 3 a₀ b₀ = 0 := by
    rw [bivariateLoopKeyPoly₂_def]
    calc a₀ ^ 3 + b₀ ^ 3 + ((3 - 1 : ℕ) : ℂ) * (a₀ ^ (3 - 2) * b₀ ^ 2 + b₀ ^ (3 - 2) * a₀ ^ 2)
        = (b₀ ^ 3 + 1) - 2 * (b₀ ^ 2 - b₀ + 1) := by simp only [a₀]; norm_num; ring
      _ = 0 := by rw [hb3, hb2]; norm_num
  refine ⟨hdet, hq1, hq2, ?_⟩
  simpa using bivariateLoop_eq_fermat_add_chiral_of_keyEqs (K := ℂ) (by omega : 3 ≤ 3) hq1 hq2

/-- **Erratum disproof (`main.tex:285`)**: the printed $n = 4$ values
$a_0 = -(1+i)/2 - \sqrt{2}$, $b_0 = (1+i)/2 - \sqrt{2}$ do NOT solve equations (12)--(13):
$C[W, y_1^4] = 17/2 \neq 1$ and $C[W, y_1^3 y_2] = 30 \neq 0$. -/
theorem bivariateLoop_n4_mainTex_erratum :
    let a₀ : ℂ := -(1 + Complex.I) / 2 - (Real.sqrt 2 : ℂ)
    let b₀ : ℂ := (1 + Complex.I) / 2 - (Real.sqrt 2 : ℂ)
    let W := resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance a₀ b₀)
      (bivariateLoopPoly ℂ 4)
    tupleCoeff W ![4, 0] = 17 / 2 ∧ tupleCoeff W ![4, 0] ≠ 1 ∧
      tupleCoeff W ![3, 1] = 30 ∧ tupleCoeff W ![3, 1] ≠ 0 := by
  extract_lets a₀ b₀ W
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hI : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
    calc (1 + Complex.I) ^ 2 = 1 + 2 * Complex.I + Complex.I ^ 2 := by ring
      _ = 2 * Complex.I := by rw [Complex.I_sq]; ring
  have h1 : tupleCoeff W ![4, 0] = 17 / 2 := by
    have hcoeff : tupleCoeff W ![4, 0] = bivariateLoopKeyPoly₁ 4 a₀ b₀ + 1 :=
      eq_add_of_sub_eq (tupleCoeff_bivariateLoop_n_zero a₀ b₀ (by omega : 3 ≤ 4))
    rw [hcoeff, bivariateLoopKeyPoly₁_def]
    calc a₀ * b₀ * (a₀ ^ (4 - 2) + b₀ ^ (4 - 2)) - 1 + 1
        = ((↑√2 : ℂ) ^ 2 - (1 + Complex.I) ^ 2 / 4) *
            (2 * (↑√2 : ℂ) ^ 2 + (1 + Complex.I) ^ 2 / 2) := by
          simp only [a₀, b₀, show 4 - 2 = 2 by rfl]; ring
      _ = 8 - Complex.I ^ 2 / 2 := by rw [hs2, hI]; ring
      _ = 17 / 2 := by rw [Complex.I_sq]; norm_num
  have h2 : tupleCoeff W ![3, 1] = 30 := by
    rw [show tupleCoeff W ![3, 1] = bivariateLoopKeyPoly₂ 4 a₀ b₀ from
      tupleCoeff_bivariateLoop_n_sub_one_one a₀ b₀ (by omega : 3 ≤ 4), bivariateLoopKeyPoly₂_def]
    calc a₀ ^ 4 + b₀ ^ 4 + ((4 - 1 : ℕ) : ℂ) * (a₀ ^ (4 - 2) * b₀ ^ 2 + b₀ ^ (4 - 2) * a₀ ^ 2)
        = (2 * (↑√2 : ℂ) ^ 2 + (1 + Complex.I) ^ 2 / 2) ^ 2 +
            4 * ((↑√2 : ℂ) ^ 2 - (1 + Complex.I) ^ 2 / 4) ^ 2 := by
          simp only [a₀, b₀, show 4 - 2 = 2 by rfl, show 4 - 1 = 3 by rfl]; norm_num; ring
      _ = 32 + 2 * Complex.I ^ 2 := by rw [hs2, hI]; ring
      _ = 30 := by rw [Complex.I_sq]; norm_num
  exact ⟨h1, by rw [h1]; norm_num, h2, by rw [h2]; norm_num⟩

/-- **Sharp repair (`main.tex:285`)**: replacing $\sqrt{2}$ by $1/\sqrt{2}$ in $a_0, b_0$ solves
the $n = 4$ Key equations and maps $x_1^3 x_2 + x_2^3 x_1$ to $y_1^4 + y_2^4 + 6 y_1^2 y_2^2$. -/
theorem bivariateLoop_n4_repair :
    let a₀ : ℂ := -(1 + Complex.I) / 2 - (Real.sqrt 2 : ℂ)⁻¹
    let b₀ : ℂ := (1 + Complex.I) / 2 - (Real.sqrt 2 : ℂ)⁻¹
    a₀ ^ 2 - b₀ ^ 2 ≠ 0 ∧
      bivariateLoopKeyPoly₁ 4 a₀ b₀ = 0 ∧
      bivariateLoopKeyPoly₂ 4 a₀ b₀ = 0 ∧
      resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance a₀ b₀)
        (bivariateLoopPoly ℂ 4) =
        bivariateFermatPoly ℂ 4 + C 6 * (X 0 ^ 2 * X 1 ^ 2) := by
  extract_lets a₀ b₀
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹ ^ 2) = 1 / 2 := by
    rw [inv_pow, show (Real.sqrt 2 : ℂ) ^ 2 = 2 by norm_cast; exact Real.sq_sqrt (by norm_num)]
    norm_num
  have hI : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
    calc (1 + Complex.I) ^ 2 = 1 + 2 * Complex.I + Complex.I ^ 2 := by ring
      _ = 2 * Complex.I := by rw [Complex.I_sq]; ring
  have hdet : a₀ ^ 2 - b₀ ^ 2 ≠ 0 := by
    rw [show a₀ ^ 2 - b₀ ^ 2 = 2 * (1 + Complex.I) * (Real.sqrt 2 : ℂ)⁻¹ by
      simp only [a₀, b₀]; ring]
    refine mul_ne_zero (mul_ne_zero two_ne_zero fun h0 ↦ ?_) (inv_ne_zero (by norm_num))
    have hre := congrArg Complex.re h0; simp at hre
  have hq1 : bivariateLoopKeyPoly₁ 4 a₀ b₀ = 0 := by
    rw [bivariateLoopKeyPoly₁_def]
    calc a₀ * b₀ * (a₀ ^ (4 - 2) + b₀ ^ (4 - 2)) - 1
        = ((↑√2 : ℂ)⁻¹ ^ 2 - (1 + Complex.I) ^ 2 / 4) *
            (2 * (↑√2 : ℂ)⁻¹ ^ 2 + (1 + Complex.I) ^ 2 / 2) - 1 := by
          simp only [a₀, b₀, show 4 - 2 = 2 by rfl]; ring
      _ = (-Complex.I ^ 2 - 1) / 2 := by rw [hs2, hI]; ring
      _ = 0 := by rw [Complex.I_sq]; norm_num
  have hq2 : bivariateLoopKeyPoly₂ 4 a₀ b₀ = 0 := by
    rw [bivariateLoopKeyPoly₂_def]
    calc a₀ ^ 4 + b₀ ^ 4 + ((4 - 1 : ℕ) : ℂ) * (a₀ ^ (4 - 2) * b₀ ^ 2 + b₀ ^ (4 - 2) * a₀ ^ 2)
        = (2 * (↑√2 : ℂ)⁻¹ ^ 2 + (1 + Complex.I) ^ 2 / 2) ^ 2 +
            4 * ((↑√2 : ℂ)⁻¹ ^ 2 - (1 + Complex.I) ^ 2 / 4) ^ 2 := by
          simp only [a₀, b₀, show 4 - 2 = 2 by rfl, show 4 - 1 = 3 by rfl]; norm_num; ring
      _ = 2 + 2 * Complex.I ^ 2 := by rw [hs2, hI]; ring
      _ = 0 := by rw [Complex.I_sq]; norm_num
  have h22 : tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance a₀ b₀)
      (bivariateLoopPoly ℂ 4)) ![2, 4 - 2] = 6 := by
    rw [tupleCoeff_bivariateLoop_sym a₀ b₀ (by omega : 2 ≤ 4) (by omega : 2 ≤ 4),
      show (6 : ℂ) = 6 * (bivariateLoopKeyPoly₁ 4 a₀ b₀ + 1) by rw [hq1]; ring,
      bivariateLoopKeyPoly₁_def]
    norm_num; ring
  refine ⟨hdet, hq1, hq2, ?_⟩
  have heq := bivariateLoop_eq_fermat_add_chiral_of_keyEqs (K := ℂ) (by omega : 3 ≤ 4) hq1 hq2
  rw [show Finset.Icc 2 (4 - 2) = {2} by decide, Finset.sum_singleton, h22] at heq
  simpa using heq

/-- **Universal uniqueness for $n = 4$ (`main.tex:304`)**: ANY $(\alpha, \beta)$ solving $q_1 =
q_2 = 0$ for $n = 4$ is invertible ($\alpha^2 - \beta^2 \neq 0$) and produces the unique form
$y_1^4 + y_2^4 + 6 y_1^2 y_2^2$. -/
theorem bivariateLoop_n4_unique {K : Type*} [Field K] [CharZero K] (α β : K)
    (hq1 : bivariateLoopKeyPoly₁ 4 α β = 0) (hq2 : bivariateLoopKeyPoly₂ 4 α β = 0) :
    α ^ 2 - β ^ 2 ≠ 0 ∧
      resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
        (bivariateLoopPoly K 4) =
        bivariateFermatPoly K 4 + C 6 * (X 0 ^ 2 * X 1 ^ 2) := by
  refine ⟨fun hdet ↦ ?_, ?_⟩
  · have hsq : α ^ 2 = β ^ 2 := sub_eq_zero.mp hdet
    have hp1 : 2 * α ^ 2 * (α * β) = 1 := by
      rw [bivariateLoopKeyPoly₁_def, sub_eq_zero, show 4 - 2 = 2 by rfl] at hq1
      calc 2 * α ^ 2 * (α * β) = α * β * (α ^ 2 + α ^ 2) := by ring
        _ = α * β * (α ^ 2 + β ^ 2) := by rw [← hsq]
        _ = 1 := hq1
    have hp2 : 8 * α ^ 4 = 0 := by
      rw [bivariateLoopKeyPoly₂_def, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl] at hq2
      calc 8 * α ^ 4 = α ^ 4 + (α ^ 2) ^ 2 + (3 : ℕ) * (α ^ 2 * α ^ 2 + α ^ 2 * α ^ 2) := by
            norm_num; ring
        _ = α ^ 4 + (β ^ 2) ^ 2 + (3 : ℕ) * (α ^ 2 * β ^ 2 + β ^ 2 * α ^ 2) := by rw [← hsq]
        _ = α ^ 4 + β ^ 4 + ((3 : ℕ) : K) * (α ^ 2 * β ^ 2 + β ^ 2 * α ^ 2) := by ring
        _ = 0 := hq2
    have hα0 : α = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hp2).resolve_left (by norm_num))
    rw [hα0] at hp1; norm_num at hp1
  · have h22 : tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
        (bivariateLoopPoly K 4)) ![2, 4 - 2] = 6 := by
      rw [tupleCoeff_bivariateLoop_sym α β (by omega : 2 ≤ 4) (by omega : 2 ≤ 4),
        show (6 : K) = 6 * (bivariateLoopKeyPoly₁ 4 α β + 1) by rw [hq1]; ring,
        bivariateLoopKeyPoly₁_def]
      norm_num; ring
    have heq := bivariateLoop_eq_fermat_add_chiral_of_keyEqs (K := K) (by omega : 3 ≤ 4) hq1 hq2
    rw [show Finset.Icc 2 (4 - 2) = {2} by decide, Finset.sum_singleton, h22] at heq
    simpa using heq

private lemma tupleCoeff_bivariateLoop_n5_eq {K : Type*} [CommRing K] (α β : K) :
    tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
      (bivariateLoopPoly K 5)) ![3, 2] =
      4 * (bivariateLoopKeyPoly₁ 5 α β + 1) + 6 * α ^ 2 * β ^ 2 * (α + β) := by
  have h := tupleCoeff_bivariateLoop_sym α β (by omega : 2 ≤ 5) (by omega : 3 ≤ 5)
  have hc : (5 - 1).choose 2 = 6 := by decide
  rw [show 5 - 3 = 2 by rfl, hc] at h
  rw [h, bivariateLoopKeyPoly₁_def]; norm_num; ring

/-- **Existence for $n = 5$ (`main.tex:294-301`)**: BOTH branches $c = 3 \pm i\sqrt{11}$ are
realized by exact invertible solutions $(\alpha, \beta) \in \mathbb{C}^2$ of $q_1 = q_2 = 0$. -/
theorem bivariateLoop_n5_exists_pos_and_neg (s : ℂ) (hs : s = 1 ∨ s = -1) :
    ∃ α β : ℂ, α ^ 2 - β ^ 2 ≠ 0 ∧
      bivariateLoopKeyPoly₁ 5 α β = 0 ∧
      bivariateLoopKeyPoly₂ 5 α β = 0 ∧
      resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
        (bivariateLoopPoly ℂ 5) =
        bivariateFermatPoly ℂ 5 +
          C (3 + s * Complex.I * Real.sqrt 11) * (X 0 ^ 3 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 3) := by
  let u : ℂ := (1 - s * Complex.I * Real.sqrt 11) / 2
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsqrt : (Real.sqrt 11 : ℂ) ^ 2 = 11 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hu_eq : u ^ 2 - u + 3 = 0 := by
    rw [show u ^ 2 - u + 3 = (11 - s ^ 2 * (-Complex.I ^ 2) * (Real.sqrt 11 : ℂ) ^ 2) / 4 by
      simp only [u]; ring, hs2, Complex.I_sq, hsqrt]; norm_num
  let Q : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C u * Polynomial.X + Polynomial.C 1
  have hQ_deg : Q.degree ≠ 0 := by
    have hnd : Q.natDegree = 2 := by
      have hlt : (-Polynomial.C u * Polynomial.X + Polynomial.C 1 : Polynomial ℂ).natDegree <
          (Polynomial.X ^ 2 : Polynomial ℂ).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ (by simp))
        rw [← map_neg, ← pow_one Polynomial.X]
        exact (Polynomial.natDegree_C_mul_X_pow_le (-u) 1).trans_lt (by norm_num)
      have hq : Q = (-Polynomial.C u * Polynomial.X + Polynomial.C 1) + Polynomial.X ^ 2 := by
        simp only [Q]; ring
      rw [hq, Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hQ0 : Q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hnd; omega
    rw [Polynomial.degree_eq_natDegree hQ0, hnd]; decide
  obtain ⟨t, htQ⟩ := IsAlgClosed.exists_root Q hQ_deg
  have ht_quad : t ^ 2 - u * t + 1 = 0 := by simpa [Q] using htQ
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht_quad
  have htu : t ^ 2 + 1 = u * t := by linear_combination ht_quad
  have ht_sq : t ^ 2 ≠ 1 := fun hsq ↦ by
    rcases sq_eq_one_iff.mp hsq with rfl | rfl
    · rw [show u = 2 by linear_combination -ht_quad] at hu_eq; norm_num at hu_eq
    · rw [show u = -2 by linear_combination ht_quad] at hu_eq; norm_num at hu_eq
  have h1t3 : 1 + t ^ 3 ≠ 0 := fun h0 ↦ by
    have hfac : (1 + t) * (t ^ 2 - t + 1) = 1 + t ^ 3 := by ring
    rw [h0, mul_eq_zero] at hfac
    rcases hfac with h1 | h2
    · exact ht_sq (by rw [show t = -1 by linear_combination h1]; norm_num)
    · have hut : u * t = t := by linear_combination -htu + h2
      rw [mul_right_cancel₀ ht0 (hut.trans (one_mul t).symm)] at hu_eq; norm_num at hu_eq
  have hdenom : t * (1 + t ^ 3) ≠ 0 := mul_ne_zero ht0 h1t3
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (t * (1 + t ^ 3))⁻¹ (by omega : 0 < 5)
  have hα0 : α ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide)] at hα; exact inv_ne_zero hdenom hα.symm
  let β : ℂ := t * α
  have hdet : α ^ 2 - β ^ 2 ≠ 0 := by
    rw [show α ^ 2 - β ^ 2 = α ^ 2 * (1 - t ^ 2) by simp only [β]; ring]
    exact mul_ne_zero (pow_ne_zero 2 hα0) (sub_ne_zero.mpr ht_sq.symm)
  have hq1 : bivariateLoopKeyPoly₁ 5 α β = 0 := by
    rw [bivariateLoopKeyPoly₁_def, show α * β * (α ^ (5 - 2) + β ^ (5 - 2)) =
      α ^ 5 * (t * (1 + t ^ 3)) by simp only [β]; ring, hα, inv_mul_cancel₀ hdenom, sub_self]
  have hq2 : bivariateLoopKeyPoly₂ 5 α β = 0 := by
    rw [bivariateLoopKeyPoly₂_def]
    have hfac : α ^ 5 + β ^ 5 + ((5 - 1 : ℕ) : ℂ) *
          (α ^ (5 - 2) * β ^ 2 + β ^ (5 - 2) * α ^ 2) =
        α ^ 5 * (1 + t) * (t ^ 4 - t ^ 3 + 5 * t ^ 2 - t + 1) := by
      simp only [β]; norm_num; ring
    have hpal : t ^ 4 - t ^ 3 + 5 * t ^ 2 - t + 1 =
        (t ^ 2 - u * t + 1) * (t ^ 2 - t + u * t + 1) + t ^ 2 * (u ^ 2 - u + 3) := by ring
    rw [hfac, hpal, ht_quad, hu_eq]; ring
  have hc32 : tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
      (bivariateLoopPoly ℂ 5)) ![3, 2] = 3 + s * Complex.I * Real.sqrt 11 := by
    rw [tupleCoeff_bivariateLoop_n5_eq, hq1,
      show 4 * (0 + 1) + 6 * α ^ 2 * β ^ 2 * (α + β) =
        4 + 6 * (α ^ 5 * (t ^ 2 * (1 + t))) by simp only [β]; ring, hα]
    have hu1 : u - 1 ≠ 0 := fun h0 ↦ by rw [sub_eq_zero.mp h0] at hu_eq; norm_num at hu_eq
    have h1t : 1 + t ≠ 0 := fun h0 ↦
      ht_sq (by rw [show t = -1 by linear_combination h0]; norm_num)
    have h13 : 1 + t ^ 3 = (1 + t) * (t * (u - 1)) := by linear_combination (1 + t) * htu
    have hdiv : (t * (1 + t ^ 3))⁻¹ * (t ^ 2 * (1 + t)) = (u - 1)⁻¹ := by
      rw [h13]; field_simp [ht0, h1t, hu1]
    have hinv_u : (u - 1)⁻¹ = -u / 3 :=
      inv_eq_of_mul_eq_one_right (by linear_combination -hu_eq / 3)
    rw [hdiv, hinv_u]; simp only [u]; ring
  have hc23 : tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
      (bivariateLoopPoly ℂ 5)) ![2, 3] = 3 + s * Complex.I * Real.sqrt 11 :=
    (tupleCoeff_bivariateLoop_swap α β 5 3 2).trans hc32
  refine ⟨α, β, hdet, hq1, hq2, ?_⟩
  have heq := bivariateLoop_eq_fermat_add_chiral_of_keyEqs (K := ℂ) (by omega : 3 ≤ 5) hq1 hq2
  rw [show Finset.Icc 2 (5 - 2) = {2, 3} by decide,
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at heq
  simp only [show 5 - 2 = 3 by rfl, show 5 - 3 = 2 by rfl, hc23, hc32] at heq
  rw [heq]; ring

/-- **Universal uniqueness for $n = 5$ (`main.tex:303-304`)**: ANY
$(\alpha, \beta) \in \mathbb{C}^2$ solving $q_1 = q_2 = 0$ for $n = 5$ is invertible
($\alpha^2 - \beta^2 \neq 0$) and yields $y_1^5 + y_2^5 + c(y_1^3 y_2^2 + y_1^2 y_2^3)$ with
$(c - 3)^2 = -11$, i.e. $c = 3 + i\sqrt{11}$ or $c = 3 - i\sqrt{11}$. -/
theorem bivariateLoop_n5_unique (α β : ℂ)
    (hq1 : bivariateLoopKeyPoly₁ 5 α β = 0) (hq2 : bivariateLoopKeyPoly₂ 5 α β = 0) :
    α ^ 2 - β ^ 2 ≠ 0 ∧
      ∃ c : ℂ, (c - 3) ^ 2 = -11 ∧
        (c = 3 + Complex.I * Real.sqrt 11 ∨ c = 3 - Complex.I * Real.sqrt 11) ∧
        resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
          (bivariateLoopPoly ℂ 5) =
          bivariateFermatPoly ℂ 5 + C c * (X 0 ^ 3 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 3) := by
  have hdet : α ^ 2 - β ^ 2 ≠ 0 := fun h0 ↦ by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h0) with rfl | hneg
    · have h1 : 2 * α ^ 5 = 1 := by
        rw [bivariateLoopKeyPoly₁_def, sub_eq_zero, show 5 - 2 = 3 by rfl] at hq1
        linear_combination hq1
      have h2 : 10 * α ^ 5 = 0 := by
        rw [bivariateLoopKeyPoly₂_def, show 5 - 1 = 4 by rfl, show 5 - 2 = 3 by rfl] at hq2
        norm_num at hq2; linear_combination hq2
      have : (0 : ℂ) = -5 := by linear_combination h2 - 5 * h1
      norm_num at this
    · rw [bivariateLoopKeyPoly₁_def, hneg, show 5 - 2 = 3 by rfl] at hq1
      rw [show (-β) ^ 3 + β ^ 3 = 0 by ring, mul_zero, zero_sub] at hq1
      exact neg_ne_zero.mpr one_ne_zero hq1
  let c : ℂ := tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
    (bivariateLoopPoly ℂ 5)) ![3, 2]
  have hq1' : α * β * (α + β) * ((α + β) ^ 2 - 3 * (α * β)) = 1 := by
    rw [bivariateLoopKeyPoly₁_def, sub_eq_zero] at hq1; linear_combination hq1
  have hq2' : (α + β) * ((α + β) ^ 4 - 5 * (α * β) * (α + β) ^ 2 + 9 * (α * β) ^ 2) = 0 := by
    rw [bivariateLoopKeyPoly₂_def] at hq2; norm_num at hq2; linear_combination hq2
  have hc_eq : c = 4 + 6 * (α * β) ^ 2 * (α + β) := by
    simp only [c, tupleCoeff_bivariateLoop_n5_eq, hq1, zero_add, mul_one]; ring
  have hc_sq : (c - 3) ^ 2 = -11 := by
    have hid : (c - 3) ^ 2 + 11 =
        (6 * (α * β) ^ 2 * (α + β) + α * β * (α + β) * ((α + β) ^ 2 - 3 * (α * β))) ^ 2 +
          11 * (α * β * (α + β) * ((α + β) ^ 2 - 3 * (α * β))) ^ 2 -
        12 * (α * β) ^ 2 * (α + β) *
          ((α + β) * ((α + β) ^ 4 - 5 * (α * β) * (α + β) ^ 2 + 9 * (α * β) ^ 2)) := by
      rw [hc_eq, hq1', hq2']; ring
    linear_combination hid
  have hsqrt : (Complex.I * Real.sqrt 11) ^ 2 = -11 := by
    rw [mul_pow, Complex.I_sq]
    have : (Real.sqrt 11 : ℂ) ^ 2 = 11 := by norm_cast; exact Real.sq_sqrt (by norm_num)
    rw [this]; ring
  have hc_cases : c = 3 + Complex.I * Real.sqrt 11 ∨ c = 3 - Complex.I * Real.sqrt 11 := by
    have hdiff : (c - 3 - Complex.I * Real.sqrt 11) * (c - 3 + Complex.I * Real.sqrt 11) = 0 := by
      linear_combination hc_sq - hsqrt
    rcases mul_eq_zero.mp hdiff with h | h <;> [left; right] <;> linear_combination h
  have hc23 : tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
      (bivariateLoopPoly ℂ 5)) ![2, 3] = c := tupleCoeff_bivariateLoop_swap α β 5 3 2
  have heq := bivariateLoop_eq_fermat_add_chiral_of_keyEqs (K := ℂ) (by omega : 3 ≤ 5) hq1 hq2
  rw [show Finset.Icc 2 (5 - 2) = {2, 3} by decide,
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at heq
  simp only [show 5 - 2 = 3 by rfl, show 5 - 3 = 2 by rfl] at heq
  refine ⟨hdet, c, hc_sq, hc_cases, ?_⟩
  rw [heq, hc23]; ring

private lemma tupleCoeff_bivariateLoop_n6_42 (α β : ℂ) :
    tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
      (bivariateLoopPoly ℂ 6)) ![4, 2] =
      5 * (bivariateLoopKeyPoly₁ 6 α β + 1) + 20 * α ^ 3 * β ^ 3 := by
  have h := tupleCoeff_bivariateLoop_sym α β (by omega : 2 ≤ 6) (by omega : 4 ≤ 6)
  have hc3 : (6 - 1).choose 3 = 10 := by decide
  have hc2 : (6 - 1).choose 2 = 10 := by decide
  rw [show 6 - 4 = 2 by rfl, hc3, hc2] at h
  rw [h, bivariateLoopKeyPoly₁_def]; norm_num; ring

private lemma tupleCoeff_bivariateLoop_n6_33 (α β : ℂ) :
    tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
      (bivariateLoopPoly ℂ 6)) ![3, 3] =
      20 * α ^ 2 * β ^ 2 * (α ^ 2 + β ^ 2) := by
  have h := tupleCoeff_bivariateLoop_sym α β (by omega : 2 ≤ 6) (by omega : 3 ≤ 6)
  have hc3 : (6 - 1).choose 3 = 10 := by decide
  have hc2 : (6 - 1).choose 2 = 10 := by decide
  rw [show 6 - 3 = 3 by rfl, hc3, hc2] at h
  rw [h]; norm_num; ring

/-- **Counterexample to uniqueness for $n = 6$ (`main.tex:304-305`)**: unlike $n = 3, 4, 5$,
for $n = 6$ there exist two invertible solutions $(\alpha_1, \beta_1)$ and $(\alpha_2, \beta_2)$
producing non-conjugate moduli ($C[W_1, y_1^4 y_2^2] = -5$, $C[W_1, y_1^3 y_2^3] = 0$ versus
$C[W_2, y_1^4 y_2^2] = 0$, $C[W_2, y_1^3 y_2^3]^2 = -50$). -/
theorem bivariateLoop_n6_nonunique :
    ∃ α₁ β₁ α₂ β₂ : ℂ,
      α₁ ^ 2 - β₁ ^ 2 ≠ 0 ∧ bivariateLoopKeyPoly₁ 6 α₁ β₁ = 0 ∧
      bivariateLoopKeyPoly₂ 6 α₁ β₁ = 0 ∧
      α₂ ^ 2 - β₂ ^ 2 ≠ 0 ∧ bivariateLoopKeyPoly₁ 6 α₂ β₂ = 0 ∧
      bivariateLoopKeyPoly₂ 6 α₂ β₂ = 0 ∧
      let W₁ := resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α₁ β₁)
        (bivariateLoopPoly ℂ 6)
      let W₂ := resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α₂ β₂)
        (bivariateLoopPoly ℂ 6)
      tupleCoeff W₁ ![4, 2] = -5 ∧ tupleCoeff W₁ ![3, 3] = 0 ∧
      tupleCoeff W₂ ![4, 2] = 0 ∧ tupleCoeff W₂ ![3, 3] ^ 2 = -50 ∧
      tupleCoeff W₁ ![4, 2] ≠ tupleCoeff W₂ ![4, 2] ∧
      star (tupleCoeff W₁ ![4, 2]) ≠ tupleCoeff W₂ ![4, 2] := by
  obtain ⟨α₁, hα₁⟩ := IsAlgClosed.exists_pow_nat_eq (-Complex.I / 2) (by omega : 0 < 6)
  have hα₁0 : α₁ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide)] at hα₁
    have him := congrArg Complex.im hα₁; simp at him; norm_num at him
  let β₁ : ℂ := Complex.I * α₁
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [hI2]; ring
  have hI4 : Complex.I ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hI2]; norm_num
  have hI6 : Complex.I ^ 6 = -1 := by rw [show 6 = 2 * 3 by rfl, pow_mul, hI2]; norm_num
  have hdet₁ : α₁ ^ 2 - β₁ ^ 2 ≠ 0 := by
    rw [show α₁ ^ 2 - β₁ ^ 2 = 2 * α₁ ^ 2 by simp only [β₁]; rw [mul_pow, hI2]; ring]
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hα₁0)
  have hq1₁ : bivariateLoopKeyPoly₁ 6 α₁ β₁ = 0 := by
    rw [bivariateLoopKeyPoly₁_def, show α₁ * β₁ * (α₁ ^ (6 - 2) + β₁ ^ (6 - 2)) - 1 =
      Complex.I * α₁ ^ 6 * (1 + Complex.I ^ 4) - 1 by simp only [β₁]; ring,
      hI4, hα₁, show Complex.I * (-Complex.I / 2) * (1 + 1) - 1 = -Complex.I ^ 2 - 1 by ring,
      hI2]; norm_num
  have hq2₁ : bivariateLoopKeyPoly₂ 6 α₁ β₁ = 0 := by
    rw [bivariateLoopKeyPoly₂_def]
    have h5 : ((6 - 1 : ℕ) : ℂ) = 5 := by norm_num
    rw [h5, show 6 - 2 = 4 by rfl]
    calc α₁ ^ 6 + β₁ ^ 6 + 5 * (α₁ ^ 4 * β₁ ^ 2 + β₁ ^ 4 * α₁ ^ 2)
        = α₁ ^ 6 * (1 + Complex.I ^ 6 + 5 * (Complex.I ^ 2 + Complex.I ^ 4)) := by
          simp only [β₁]; ring
      _ = 0 := by rw [hI2, hI4, hI6]; norm_num
  have hc1_42 : tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α₁ β₁)
      (bivariateLoopPoly ℂ 6)) ![4, 2] = -5 := by
    rw [tupleCoeff_bivariateLoop_n6_42, hq1₁, zero_add, mul_one,
      show 5 + 20 * α₁ ^ 3 * β₁ ^ 3 = 5 + 20 * Complex.I ^ 3 * α₁ ^ 6 by simp only [β₁]; ring,
      hI3, hα₁, show 5 + 20 * (-Complex.I) * (-Complex.I / 2) = 5 + 10 * Complex.I ^ 2 by ring,
      hI2]; norm_num
  have hc1_33 : tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α₁ β₁)
      (bivariateLoopPoly ℂ 6)) ![3, 3] = 0 := by
    rw [tupleCoeff_bivariateLoop_n6_33, show 20 * α₁ ^ 2 * β₁ ^ 2 * (α₁ ^ 2 + β₁ ^ 2) =
      20 * α₁ ^ 6 * Complex.I ^ 2 * (1 + Complex.I ^ 2) by simp only [β₁]; ring, hI2]; norm_num
  let Q₂ : Polynomial ℂ := Polynomial.X ^ 4 + 4 * Polynomial.X ^ 2 + 1
  have hQ₂_deg : Q₂.degree ≠ 0 := by
    have hnd : Q₂.natDegree = 4 := by
      have hlt : (4 * Polynomial.X ^ 2 + 1 : Polynomial ℂ).natDegree <
          (Polynomial.X ^ 4 : Polynomial ℂ).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ (by simp))
        exact (Polynomial.natDegree_C_mul_X_pow_le 4 2).trans_lt (by norm_num)
      have hq : Q₂ = (4 * Polynomial.X ^ 2 + 1) + Polynomial.X ^ 4 := by simp only [Q₂]; ring
      rw [hq, Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hQ0 : Q₂ ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hnd; omega
    rw [Polynomial.degree_eq_natDegree hQ0, hnd]; decide
  obtain ⟨t, htQ⟩ := IsAlgClosed.exists_root Q₂ hQ₂_deg
  have ht4 : t ^ 4 + 4 * t ^ 2 + 1 = 0 := by simpa [Q₂] using htQ
  have ht0 : t ≠ 0 := by rintro rfl; norm_num at ht4
  have h1t4 : 1 + t ^ 4 = -4 * t ^ 2 := by linear_combination ht4
  have ht_sq : t ^ 2 ≠ 1 := fun h1 ↦ by
    have h6 : t ^ 4 + 4 * t ^ 2 + 1 = 6 := by
      calc t ^ 4 + 4 * t ^ 2 + 1 = (t ^ 2) ^ 2 + 4 * t ^ 2 + 1 := by ring
        _ = 6 := by rw [h1]; norm_num
    rw [h6] at ht4; norm_num at ht4
  have hdenom : t * (1 + t ^ 4) ≠ 0 := by
    rw [h1t4]; exact mul_ne_zero ht0 (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht0))
  obtain ⟨α₂, hα₂⟩ := IsAlgClosed.exists_pow_nat_eq (t * (1 + t ^ 4))⁻¹ (by omega : 0 < 6)
  have hα₂0 : α₂ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide)] at hα₂; exact inv_ne_zero hdenom hα₂.symm
  let β₂ : ℂ := t * α₂
  have hdet₂ : α₂ ^ 2 - β₂ ^ 2 ≠ 0 := by
    rw [show α₂ ^ 2 - β₂ ^ 2 = α₂ ^ 2 * (1 - t ^ 2) by simp only [β₂]; ring]
    exact mul_ne_zero (pow_ne_zero 2 hα₂0) (sub_ne_zero.mpr ht_sq.symm)
  have hq1₂ : bivariateLoopKeyPoly₁ 6 α₂ β₂ = 0 := by
    rw [bivariateLoopKeyPoly₁_def, show α₂ * β₂ * (α₂ ^ (6 - 2) + β₂ ^ (6 - 2)) - 1 =
      α₂ ^ 6 * (t * (1 + t ^ 4)) - 1 by simp only [β₂]; ring,
      hα₂, inv_mul_cancel₀ hdenom, sub_self]
  have hq2₂ : bivariateLoopKeyPoly₂ 6 α₂ β₂ = 0 := by
    rw [bivariateLoopKeyPoly₂_def, show α₂ ^ 6 + β₂ ^ 6 + ((6 - 1 : ℕ) : ℂ) *
      (α₂ ^ (6 - 2) * β₂ ^ 2 + β₂ ^ (6 - 2) * α₂ ^ 2) =
      α₂ ^ 6 * (1 + t ^ 2) * (t ^ 4 + 4 * t ^ 2 + 1) by
      simp only [β₂]; norm_num; ring, ht4, mul_zero]
  have hc2_42 : tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α₂ β₂)
      (bivariateLoopPoly ℂ 6)) ![4, 2] = 0 := by
    rw [tupleCoeff_bivariateLoop_n6_42, hq1₂, zero_add, mul_one,
      show 5 + 20 * α₂ ^ 3 * β₂ ^ 3 = 5 + 20 * (α₂ ^ 6 * t ^ 3) by simp only [β₂]; ring,
      hα₂, h1t4]
    field_simp [ht0]; ring
  have hc2_33 : tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α₂ β₂)
      (bivariateLoopPoly ℂ 6)) ![3, 3] ^ 2 = -50 := by
    rw [tupleCoeff_bivariateLoop_n6_33, show 20 * α₂ ^ 2 * β₂ ^ 2 * (α₂ ^ 2 + β₂ ^ 2) =
      20 * α₂ ^ 6 * t ^ 2 * (1 + t ^ 2) by simp only [β₂]; ring, hα₂, h1t4]
    have hsq1 : (1 + t ^ 2) ^ 2 = -2 * t ^ 2 := by linear_combination ht4
    rw [show (20 * (t * (-4 * t ^ 2))⁻¹ * t ^ 2 * (1 + t ^ 2)) ^ 2 =
      25 * ((1 + t ^ 2) ^ 2 / t ^ 2) by field_simp [ht0]; ring, hsq1]
    field_simp [ht0]; norm_num
  refine ⟨α₁, β₁, α₂, β₂, hdet₁, hq1₁, hq2₁, hdet₂, hq1₂, hq2₂, hc1_42, hc1_33, hc2_42, hc2_33,
    ?_, ?_⟩ <;> simp [hc1_42, hc2_42]

end BivariateLowDegreeExamples

section SuspendedCYHypersurfaces

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Suspended Calabi--Yau loop polynomial
$W_3(x_0, \dots, x_{n-1}) = x_0^{n-1} x_1 + x_1^{n-1} x_0 + \sum_{r=2}^{n-1} x_r^n$
(`main.tex:310`) in $n$ variables ($n \ge 2$). -/
noncomputable def suspendedLoopPoly (K : Type*) [CommSemiring K] (n : ℕ) :
    MvPolynomial (Fin n) K :=
  if h : 2 ≤ n then
    X ⟨0, by omega⟩ ^ (n - 1) * X ⟨1, by omega⟩ +
      X ⟨1, by omega⟩ ^ (n - 1) * X ⟨0, by omega⟩ +
      ∑ r ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ (j : ℕ)),
        (X r : MvPolynomial (Fin n) K) ^ n
  else 0

/-- Suspended deformed Fermat polynomial
$W_4(y_0, \dots, y_{n-1}) = \sum_{r=0}^{n-1} y_r^n + \sum_{m=2}^{n-2} \varphi_m y_0^m y_1^{n-m}$
(`main.tex:320`) in $n$ variables. -/
noncomputable def suspendedFermatDefPoly (K : Type*) [CommSemiring K] (n : ℕ) (φ : ℕ → K) :
    MvPolynomial (Fin n) K :=
  if h : 2 ≤ n then
    brieskornPham (fun _ : Fin n ↦ n) +
      ∑ m ∈ Finset.Icc 2 (n - 2),
        C (φ m) * (X ⟨0, by omega⟩ ^ m * X ⟨1, by omega⟩ ^ (n - m))
  else brieskornPham (fun _ : Fin n ↦ n)

/-- `suspendedLoopPoly K n` is homogeneous of degree `n`. -/
theorem isHomogeneous_suspendedLoopPoly (K : Type*) [CommSemiring K] (n : ℕ) :
    (suspendedLoopPoly K n).IsHomogeneous n := by
  by_cases hn : 2 ≤ n
  · simp only [suspendedLoopPoly, hn, ↓reduceDIte]
    have h1 : (X (⟨0, by omega⟩ : Fin n) ^ (n - 1) * X ⟨1, by omega⟩ :
        MvPolynomial (Fin n) K).IsHomogeneous n := by
      simpa only [one_mul, mul_one, Nat.sub_add_cancel (by omega : 1 ≤ n)] using
        ((isHomogeneous_X K (⟨0, by omega⟩ : Fin n)).pow (n - 1)).mul
          (isHomogeneous_X K ⟨1, by omega⟩)
    have h2 : (X (⟨1, by omega⟩ : Fin n) ^ (n - 1) * X ⟨0, by omega⟩ :
        MvPolynomial (Fin n) K).IsHomogeneous n := by
      simpa only [one_mul, mul_one, Nat.sub_add_cancel (by omega : 1 ≤ n)] using
        ((isHomogeneous_X K (⟨1, by omega⟩ : Fin n)).pow (n - 1)).mul
          (isHomogeneous_X K ⟨0, by omega⟩)
    exact (h1.add h2).add (IsHomogeneous.sum _ _ _ fun r _ ↦ isHomogeneous_X_pow r n)
  · simp [suspendedLoopPoly, hn, isHomogeneous_zero]

/-- `suspendedLoopPoly K n` is weighted homogeneous of degree `n` for weights `fun _ ↦ 1`. -/
theorem isWeightedHomogeneous_suspendedLoopPoly (K : Type*) [CommSemiring K] (n : ℕ) :
    (suspendedLoopPoly K n).IsWeightedHomogeneous (fun _ : Fin n ↦ 1) n :=
  isHomogeneous_suspendedLoopPoly K n

/-- `suspendedFermatDefPoly K n φ` is homogeneous of degree `n`. -/
theorem isHomogeneous_suspendedFermatDefPoly (K : Type*) [CommSemiring K] (n : ℕ) (φ : ℕ → K) :
    (suspendedFermatDefPoly K n φ).IsHomogeneous n := by
  by_cases hn : 2 ≤ n
  · simp only [suspendedFermatDefPoly, hn, ↓reduceDIte]
    refine (isWeightedHomogeneous_brieskornPham (w := fun _ : Fin n ↦ 1)
      (fun _ ↦ mul_one n)).add (IsHomogeneous.sum _ _ _ fun m hm ↦ ?_)
    have hm_le : m ≤ n := le_trans (Finset.mem_Icc.mp hm).2 (Nat.sub_le n 2)
    have hhom := ((isHomogeneous_X_pow (⟨0, by omega⟩ : Fin n) m).mul
      (isHomogeneous_X_pow (⟨1, by omega⟩ : Fin n) (n - m))).C_mul (φ m)
    rwa [Nat.add_sub_of_le hm_le] at hhom
  · simp only [suspendedFermatDefPoly, hn, ↓reduceDIte]
    exact isWeightedHomogeneous_brieskornPham (w := fun _ : Fin n ↦ 1) fun _ ↦ mul_one n

/-- `suspendedFermatDefPoly K n φ` is weighted homogeneous of degree `n` for weights
`fun _ ↦ 1`. -/
theorem isWeightedHomogeneous_suspendedFermatDefPoly (K : Type*) [CommSemiring K] (n : ℕ)
    (φ : ℕ → K) :
    (suspendedFermatDefPoly K n φ).IsWeightedHomogeneous (fun _ : Fin n ↦ 1) n :=
  isHomogeneous_suspendedFermatDefPoly K n φ

/-- Graded $K$-algebra equivalence on $K[X_0, \dots, X_{n-1}]$ transforming $(x_0, x_1)$ via
`symBivariateAlgEquiv` and fixing $x_r$ for $r \ge 2$ (`main.tex:315-317`). -/
noncomputable def suspendedResonanceAlgEquiv {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    {α β : K} (hdet : α ^ 2 - β ^ 2 ≠ 0) :
    MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K :=
  let d := α ^ 2 - β ^ 2
  let x₀ : Fin n := ⟨0, by omega⟩
  let x₁ : Fin n := ⟨1, by omega⟩
  AlgEquiv.ofAlgHom
    (aeval fun j : Fin n ↦
      if (j : ℕ) = 0 then C α * X x₀ + C β * X x₁
      else if (j : ℕ) = 1 then C α * X x₁ + C β * X x₀
      else X j)
    (aeval fun j : Fin n ↦
      if (j : ℕ) = 0 then C (d⁻¹ * α) * X x₀ - C (d⁻¹ * β) * X x₁
      else if (j : ℕ) = 1 then C (d⁻¹ * α) * X x₁ - C (d⁻¹ * β) * X x₀
      else X j)
    (algHom_ext fun j ↦ by
      have hd : C d * C d⁻¹ = (1 : MvPolynomial (Fin n) K) := by
        rw [← map_mul, mul_inv_cancel₀ hdet, map_one]
      by_cases hj0 : (j : ℕ) = 0
      · have hjx : j = x₀ := Fin.ext hj0; subst hjx
        simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_sub, map_mul, aeval_C,
          algebraMap_eq, show (x₀ : ℕ) = 0 by rfl, show (x₁ : ℕ) = 1 by rfl, ↓reduceIte,
          Nat.one_ne_zero]
        calc _ = (C α ^ 2 - C β ^ 2) * C d⁻¹ * X x₀ := by ring
          _ = C d * C d⁻¹ * X x₀ := by simp [d, map_sub, map_pow]
          _ = X x₀ := by rw [hd, one_mul]
      · by_cases hj1 : (j : ℕ) = 1
        · have hjx : j = x₁ := Fin.ext hj1; subst hjx
          simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_sub, map_mul, aeval_C,
            algebraMap_eq, show (x₀ : ℕ) = 0 by rfl, show (x₁ : ℕ) = 1 by rfl, ↓reduceIte,
            Nat.one_ne_zero]
          calc _ = (C α ^ 2 - C β ^ 2) * C d⁻¹ * X x₁ := by ring
            _ = C d * C d⁻¹ * X x₁ := by simp [d, map_sub, map_pow]
            _ = X x₁ := by rw [hd, one_mul]
        · simp [hj0, hj1])
    (algHom_ext fun j ↦ by
      have hd : C d⁻¹ * C d = (1 : MvPolynomial (Fin n) K) := by
        rw [← map_mul, inv_mul_cancel₀ hdet, map_one]
      by_cases hj0 : (j : ℕ) = 0
      · have hjx : j = x₀ := Fin.ext hj0; subst hjx
        simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_add, map_mul, aeval_C,
          algebraMap_eq, show (x₀ : ℕ) = 0 by rfl, show (x₁ : ℕ) = 1 by rfl, ↓reduceIte,
          Nat.one_ne_zero]
        calc _ = C d⁻¹ * (C α ^ 2 - C β ^ 2) * X x₀ := by ring
          _ = C d⁻¹ * C d * X x₀ := by simp [d, map_sub, map_pow]
          _ = X x₀ := by rw [hd, one_mul]
      · by_cases hj1 : (j : ℕ) = 1
        · have hjx : j = x₁ := Fin.ext hj1; subst hjx
          simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_add, map_mul, aeval_C,
            algebraMap_eq, show (x₀ : ℕ) = 0 by rfl, show (x₁ : ℕ) = 1 by rfl, ↓reduceIte,
            Nat.one_ne_zero]
          calc _ = C d⁻¹ * (C α ^ 2 - C β ^ 2) * X x₁ := by ring
            _ = C d⁻¹ * C d * X x₁ := by simp [d, map_sub, map_pow]
            _ = X x₁ := by rw [hd, one_mul]
        · simp [hj0, hj1])

private lemma suspendedResonanceAlgEquiv_X {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    {α β : K} (hdet : α ^ 2 - β ^ 2 ≠ 0) (j : Fin n) :
    suspendedResonanceAlgEquiv hn hdet (X j) =
      if (j : ℕ) = 0 then C α * X ⟨0, by omega⟩ + C β * X ⟨1, by omega⟩
      else if (j : ℕ) = 1 then C α * X ⟨1, by omega⟩ + C β * X ⟨0, by omega⟩
      else X j :=
  aeval_X _ j

/-- `suspendedResonanceAlgEquiv` and its inverse preserve homogeneity of every degree $m$. -/
theorem suspendedResonanceAlgEquiv_isHomogeneous {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    {α β : K} (hdet : α ^ 2 - β ^ 2 ≠ 0) {m : ℕ} {P : MvPolynomial (Fin n) K}
    (hP : P.IsHomogeneous m) :
    (suspendedResonanceAlgEquiv hn hdet P).IsHomogeneous m := by
  have heq : suspendedResonanceAlgEquiv hn hdet P =
      aeval (fun j : Fin n ↦
        if (j : ℕ) = 0 then C α * X ⟨0, by omega⟩ + C β * X ⟨1, by omega⟩
        else if (j : ℕ) = 1 then C α * X ⟨1, by omega⟩ + C β * X ⟨0, by omega⟩
        else X j) P := rfl
  rw [heq]
  refine isWeightedHomogeneous_aeval (fun j ↦ ?_) hP
  split_ifs
  · exact ((isWeightedHomogeneous_X K _ _).C_mul _).add ((isWeightedHomogeneous_X K _ _).C_mul _)
  · exact ((isWeightedHomogeneous_X K _ _).C_mul _).add ((isWeightedHomogeneous_X K _ _).C_mul _)
  · exact isWeightedHomogeneous_X K _ j

theorem suspendedResonanceAlgEquiv_symm_isHomogeneous {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    {α β : K} (hdet : α ^ 2 - β ^ 2 ≠ 0) {m : ℕ} {P : MvPolynomial (Fin n) K}
    (hP : P.IsHomogeneous m) :
    ((suspendedResonanceAlgEquiv hn hdet).symm P).IsHomogeneous m := by
  have heq : (suspendedResonanceAlgEquiv hn hdet).symm P =
      aeval (fun j : Fin n ↦
        if (j : ℕ) = 0 then C ((α ^ 2 - β ^ 2)⁻¹ * α) * X ⟨0, by omega⟩ -
            C ((α ^ 2 - β ^ 2)⁻¹ * β) * X ⟨1, by omega⟩
        else if (j : ℕ) = 1 then C ((α ^ 2 - β ^ 2)⁻¹ * α) * X ⟨1, by omega⟩ -
            C ((α ^ 2 - β ^ 2)⁻¹ * β) * X ⟨0, by omega⟩
        else X j) P := rfl
  rw [heq]
  refine isWeightedHomogeneous_aeval (fun j ↦ ?_) hP
  split_ifs
  · exact ((isWeightedHomogeneous_X K _ _).C_mul _).sub ((isWeightedHomogeneous_X K _ _).C_mul _)
  · exact ((isWeightedHomogeneous_X K _ _).C_mul _).sub ((isWeightedHomogeneous_X K _ _).C_mul _)
  · exact isWeightedHomogeneous_X K _ j

/-- For any $n \ge 3$ over an algebraically closed field $K$ of characteristic $0$, there exists
an invertible homogeneous $K$-algebra equivalence mapping $W_3$ to $W_4$ (`main.tex:315-322`). -/
theorem suspendedLoop_to_fermatDef_exists {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ (e : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K) (φ : ℕ → K),
      (∀ m : ℕ, ∀ P : MvPolynomial (Fin n) K,
        P.IsHomogeneous m → (e P).IsHomogeneous m) ∧
      (∀ m : ℕ, ∀ P : MvPolynomial (Fin n) K,
        P.IsHomogeneous m → (e.symm P).IsHomogeneous m) ∧
      e (suspendedLoopPoly K n) = suspendedFermatDefPoly K n φ := by
  obtain ⟨α, β, hdet, hq1, hq2⟩ := exists_symBivariate_keyEqs_solution (K := K) hn
  have hn2 : 2 ≤ n := by omega
  let e := suspendedResonanceAlgEquiv (K := K) hn2 hdet
  let φ : ℕ → K := fun m ↦ tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1)
    (symBivariateResonance α β) (bivariateLoopPoly K n)) ![m, n - m]
  let ι : Fin 2 → Fin n := Fin.castLE hn2
  have hι0 : ι 0 = ⟨0, by omega⟩ := rfl
  have hι1 : ι 1 = ⟨1, by omega⟩ := rfl
  have he_ren : ∀ P : MvPolynomial (Fin 2) K,
      e (rename ι P) = rename ι (symBivariateAlgEquiv hdet P) := fun P ↦ by
    change e.toAlgHom.comp (rename ι) P = (rename ι).comp (symBivariateAlgEquiv hdet).toAlgHom P
    congr 1; apply algHom_ext; intro i; fin_cases i
    · have hz : (0 : Fin 2) = ⟨0, by decide⟩ := rfl
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, rename_X, e]
      rw [← hz, hι0, suspendedResonanceAlgEquiv_X, symBivariateAlgEquiv_X_zero, map_add,
        map_mul, map_mul, rename_C, rename_C, rename_X, rename_X, hι0, hι1]
      simp only [↓reduceIte]
    · have ho : (1 : Fin 2) = ⟨1, by decide⟩ := rfl
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, rename_X, e]
      rw [← ho, hι1, suspendedResonanceAlgEquiv_X, symBivariateAlgEquiv_X_one, map_add,
        map_mul, map_mul, rename_C, rename_C, rename_X, rename_X, hι0, hι1]
      simp only [Nat.one_ne_zero, ↓reduceIte]
  have he_fix : ∀ r ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ (j : ℕ)),
      e ((X r : MvPolynomial (Fin n) K) ^ n) = (X r : MvPolynomial (Fin n) K) ^ n := by
    intro r hr; have hr2 := (Finset.mem_filter.mp hr).2
    rw [map_pow, suspendedResonanceAlgEquiv_X, ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega)]
  have hloop : suspendedLoopPoly K n = rename ι (bivariateLoopPoly K n) +
      ∑ r ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ (j : ℕ)),
        (X r : MvPolynomial (Fin n) K) ^ n := by
    simp only [suspendedLoopPoly, hn2, ↓reduceDIte, bivariateLoopPoly_def, map_add, map_mul,
      map_pow, rename_X, hι0, hι1]
  have hbries : (brieskornPham (fun _ : Fin n ↦ n) : MvPolynomial (Fin n) K) =
      rename ι (bivariateFermatPoly K n) +
      ∑ r ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ (j : ℕ)),
        (X r : MvPolynomial (Fin n) K) ^ n := by
    rw [brieskornPham_def, bivariateFermatPoly_eq, map_add, map_pow, map_pow, rename_X, rename_X,
      hι0, hι1]
    have hsplit : (Finset.univ : Finset (Fin n)) =
        insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩
          (Finset.univ.filter (fun j : Fin n ↦ 2 ≤ (j : ℕ)))) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      by_cases hj0 : (j : ℕ) = 0
      · left; exact Fin.ext hj0
      · by_cases hj1 : (j : ℕ) = 1
        · right; left; exact Fin.ext hj1
        · right; right; omega
    conv_lhs => rw [hsplit]
    rw [Finset.sum_insert, Finset.sum_insert]
    · ring
    · simp
    · simp
  have hW2 : symBivariateAlgEquiv hdet (bivariateLoopPoly K n) =
      bivariateFermatPoly K n + ∑ m ∈ Finset.Icc 2 (n - 2),
        C (φ m) * (X 0 ^ m * X 1 ^ (n - m)) := by
    rw [symBivariateAlgEquiv_apply]; exact bivariateLoop_eq_fermat_add_chiral_of_keyEqs hn hq1 hq2
  have hsum : rename ι (∑ m ∈ Finset.Icc 2 (n - 2), C (φ m) * (X 0 ^ m * X 1 ^ (n - m))) =
      ∑ m ∈ Finset.Icc 2 (n - 2),
        C (φ m) * (X ⟨0, by omega⟩ ^ m * X ⟨1, by omega⟩ ^ (n - m)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, map_mul, map_pow, map_pow, rename_C, rename_X, rename_X, hι0, hι1]
  refine ⟨e, φ, fun _ _ hP ↦ suspendedResonanceAlgEquiv_isHomogeneous hn2 hdet hP,
    fun _ _ hP ↦ suspendedResonanceAlgEquiv_symm_isHomogeneous hn2 hdet hP, ?_⟩
  calc e (suspendedLoopPoly K n)
      = rename ι (symBivariateAlgEquiv hdet (bivariateLoopPoly K n)) +
          ∑ r ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ (j : ℕ)),
            (X r : MvPolynomial (Fin n) K) ^ n := by
          rw [hloop, map_add, he_ren, map_sum, Finset.sum_congr rfl he_fix]
    _ = rename ι (bivariateFermatPoly K n) +
          ∑ r ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ (j : ℕ)),
            (X r : MvPolynomial (Fin n) K) ^ n +
          ∑ m ∈ Finset.Icc 2 (n - 2),
            C (φ m) * (X (⟨0, by omega⟩ : Fin n) ^ m * X (⟨1, by omega⟩ : Fin n) ^ (n - m)) := by
          rw [hW2, map_add, hsum, add_right_comm]
    _ = suspendedFermatDefPoly K n φ := by
          rw [← hbries]; simp [suspendedFermatDefPoly, hn2]

private noncomputable def projHypersurfaceGradedHom (K : Type*) [Field K] {k d₁ d₂ : ℕ}
    {W₁ W₂ : MvPolynomial (Fin (k + 1)) K} (hW₁ : W₁.IsHomogeneous d₁)
    (hW₂ : W₂.IsHomogeneous d₂)
    (e : MvPolynomial (Fin (k + 1)) K ≃ₐ[K] MvPolynomial (Fin (k + 1)) K)
    (he_grad : ∀ m : ℕ, ∀ P : MvPolynomial (Fin (k + 1)) K,
      P.IsHomogeneous m → (e P).IsHomogeneous m)
    (he_ideal : e W₁ ∈ Ideal.span {W₂}) :
    (TauCeti.AlgebraicGeometry.projectiveHypersurface.ideal hW₁).quotientGrading →+*ᵍ
      (TauCeti.AlgebraicGeometry.projectiveHypersurface.ideal hW₂).quotientGrading where
  toRingHom := Ideal.quotientMap
    (TauCeti.AlgebraicGeometry.projectiveHypersurface.ideal hW₂).toIdeal e.toRingHom (by
      rw [TauCeti.AlgebraicGeometry.projectiveHypersurface.toIdeal_ideal,
        TauCeti.AlgebraicGeometry.projectiveHypersurface.toIdeal_ideal,
        Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
      exact he_ideal)
  map_mem {m x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    change Ideal.Quotient.mk _ (e p) ∈ _
    refine TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ ?_
    rw [mem_homogeneousSubmodule] at hp ⊢
    exact he_grad m p hp

private lemma projHypersurfaceGradedHom_mk (K : Type*) [Field K] {k d₁ d₂ : ℕ}
    {W₁ W₂ : MvPolynomial (Fin (k + 1)) K} (hW₁ : W₁.IsHomogeneous d₁)
    (hW₂ : W₂.IsHomogeneous d₂)
    (e : MvPolynomial (Fin (k + 1)) K ≃ₐ[K] MvPolynomial (Fin (k + 1)) K)
    (he_grad : ∀ m : ℕ, ∀ P : MvPolynomial (Fin (k + 1)) K,
      P.IsHomogeneous m → (e P).IsHomogeneous m)
    (he_ideal : e W₁ ∈ Ideal.span {W₂}) (p : MvPolynomial (Fin (k + 1)) K) :
    projHypersurfaceGradedHom K hW₁ hW₂ e he_grad he_ideal
      (Ideal.Quotient.mk
        (TauCeti.AlgebraicGeometry.projectiveHypersurface.ideal hW₁).toIdeal p) =
      Ideal.Quotient.mk
        (TauCeti.AlgebraicGeometry.projectiveHypersurface.ideal hW₂).toIdeal (e p) :=
  rfl

/-- Any homogeneous $K$-algebra equivalence sending $(W_1)$ to $(W_2)$ induces a scheme
isomorphism `projectiveHypersurface hW₂ ≅ projectiveHypersurface hW₁`. -/
noncomputable def projectiveHypersurfaceIsoOfGradedAlgEquiv {K : Type*} [Field K] {k d₁ d₂ : ℕ}
    {W₁ W₂ : MvPolynomial (Fin (k + 1)) K} (hW₁ : W₁.IsHomogeneous d₁)
    (hW₂ : W₂.IsHomogeneous d₂)
    (e : MvPolynomial (Fin (k + 1)) K ≃ₐ[K] MvPolynomial (Fin (k + 1)) K)
    (he_grad : ∀ m : ℕ, ∀ P : MvPolynomial (Fin (k + 1)) K,
      P.IsHomogeneous m → (e P).IsHomogeneous m)
    (hesymm_grad : ∀ m : ℕ, ∀ P : MvPolynomial (Fin (k + 1)) K,
      P.IsHomogeneous m → (e.symm P).IsHomogeneous m)
    (he_W₁ : e W₁ ∈ Ideal.span {W₂}) (he_W₂ : e.symm W₂ ∈ Ideal.span {W₁}) :
    TauCeti.AlgebraicGeometry.projectiveHypersurface hW₂ ≅
      TauCeti.AlgebraicGeometry.projectiveHypersurface hW₁ :=
  Proj.mapIso
    (projHypersurfaceGradedHom K hW₁ hW₂ e he_grad he_W₁)
    (projHypersurfaceGradedHom K hW₂ hW₁ e.symm hesymm_grad he_W₂)
    (fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [projHypersurfaceGradedHom_mk, projHypersurfaceGradedHom_mk, AlgEquiv.apply_symm_apply])
    (fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [projHypersurfaceGradedHom_mk, projHypersurfaceGradedHom_mk, AlgEquiv.symm_apply_apply])

/-- For all $n \ge 3$ over an algebraically closed field $K$ of characteristic $0$, the suspended
hypersurface $W_3 = 0$ is isomorphic to $W_4 = 0$ both as `weightedHypersurface` schemes in
$\mathbb{P}_K(1, \dots, 1)$ and as `projectiveHypersurface` schemes in $\mathbb{P}_K^{n-1}$
(`main.tex:313-323`). -/
theorem suspendedHypersurface_iso_exists {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (m : ℕ) :
    ∃ φ : ℕ → K,
      Nonempty (weightedHypersurface K (fun _ : Fin (m + 3) ↦ 1)
          (suspendedFermatDefPoly K (m + 3) φ)
          (isWeightedHomogeneous_suspendedFermatDefPoly K (m + 3) φ) ≅
        weightedHypersurface K (fun _ : Fin (m + 3) ↦ 1)
          (suspendedLoopPoly K (m + 3))
          (isWeightedHomogeneous_suspendedLoopPoly K (m + 3))) ∧
      Nonempty (TauCeti.AlgebraicGeometry.projectiveHypersurface
          (isHomogeneous_suspendedFermatDefPoly K (m + 3) φ) ≅
        TauCeti.AlgebraicGeometry.projectiveHypersurface
          (isHomogeneous_suspendedLoopPoly K (m + 3))) := by
  obtain ⟨e, φ, he, he_symm, heq⟩ :=
    suspendedLoop_to_fermatDef_exists (K := K) (by omega : 3 ≤ m + 3)
  have hW₁ : e (suspendedLoopPoly K (m + 3)) ∈
      Ideal.span {suspendedFermatDefPoly K (m + 3) φ} := by
    rw [heq]; exact Ideal.mem_span_singleton_self _
  have hW₂ : e.symm (suspendedFermatDefPoly K (m + 3) φ) ∈
      Ideal.span {suspendedLoopPoly K (m + 3)} := by
    rw [← heq, AlgEquiv.symm_apply_apply]; exact Ideal.mem_span_singleton_self _
  exact ⟨φ,
    ⟨weightedHypersurfaceIsoOfGradedAlgEquiv K
      (isWeightedHomogeneous_suspendedLoopPoly K (m + 3))
      (isWeightedHomogeneous_suspendedFermatDefPoly K (m + 3) φ)
      e he he_symm hW₁ hW₂⟩,
    ⟨projectiveHypersurfaceIsoOfGradedAlgEquiv
      (isHomogeneous_suspendedLoopPoly K (m + 3))
      (isHomogeneous_suspendedFermatDefPoly K (m + 3) φ)
      e he he_symm hW₁ hW₂⟩⟩

/-- For $n \ge 3$ over a field $K$ where $n \neq 0$ and $n - 2 \neq 0$ in $K$, the bivariate loop
polynomial $x_1^{n-1} x_2 + x_2^{n-1} x_1$ cuts out a smooth projective hypersurface form. -/
theorem isSmoothHypersurfaceForm_bivariateLoopPoly {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n)
    (_hn0 : (n : K) ≠ 0) (hn2 : ((n - 2 : ℕ) : K) ≠ 0) :
    IsSmoothHypersurfaceForm n (bivariateLoopPoly K n) := by
  rw [isSmoothHypersurfaceForm_iff]
  refine ⟨isHomogeneous_bivariateLoopPoly K (by omega), fun v hv hv0 ↦ ?_⟩
  by_contra hgrad; push Not at hgrad
  have hp0 : eval v (pderiv 0 (bivariateLoopPoly K n)) = 0 := hgrad 0
  have hp1 : eval v (pderiv 1 (bivariateLoopPoly K n)) = 0 := hgrad 1
  have hder0 : pderiv (0 : Fin 2) (bivariateLoopPoly K n) =
      ((n - 1 : ℕ) : MvPolynomial (Fin 2) K) * X 0 ^ (n - 2) * X 1 + X 1 ^ (n - 1) := by
    rw [bivariateLoopPoly_def, map_add, Derivation.leibniz, Derivation.leibniz, pderiv_pow,
      pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [mul_one, mul_zero, add_zero, zero_add, smul_eq_mul]
    rw [show n - 1 - 1 = n - 2 by omega]; ring
  have hder1 : pderiv (1 : Fin 2) (bivariateLoopPoly K n) =
      X 0 ^ (n - 1) + ((n - 1 : ℕ) : MvPolynomial (Fin 2) K) * X 1 ^ (n - 2) * X 0 := by
    rw [bivariateLoopPoly_def, map_add, Derivation.leibniz, Derivation.leibniz, pderiv_pow,
      pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp only [mul_one, mul_zero, add_zero, zero_add, smul_eq_mul]
    rw [show n - 1 - 1 = n - 2 by omega]; ring
  rw [hder0] at hp0; rw [hder1] at hp1
  simp only [eval_add, eval_mul, eval_pow, map_natCast, eval_X] at hp0 hp1
  simp only [bivariateLoopPoly_def, eval_add, eval_mul, eval_pow, eval_X] at hv0
  have hv0_ne : v 0 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by omega : n - 2 ≠ 0), mul_zero, zero_mul, zero_add] at hp0
    have hv1 : v 1 = 0 := eq_zero_of_pow_eq_zero hp0
    exact hv (funext fun i ↦ by fin_cases i <;> assumption)
  have hv1_ne : v 1 ≠ 0 := fun h1 ↦ by
    rw [h1, zero_pow (by omega : n - 2 ≠ 0), mul_zero, zero_mul, add_zero] at hp1
    have hv0' : v 0 = 0 := eq_zero_of_pow_eq_zero hp1
    exact hv (funext fun i ↦ by fin_cases i <;> assumption)
  have hsplit : n - 1 = (n - 2) + 1 := by omega
  have hcast : ((n - 1 : ℕ) : K) = ((n - 2 : ℕ) : K) + 1 := by
    rw [hsplit, Nat.cast_add, Nat.cast_one]
  have hexp : v 0 * (v 0 ^ (n - 2) * v 1) = v 0 ^ (n - 1) * v 1 := by
    rw [hsplit, pow_add, pow_one]; ring
  have hprod : ((n - 2 : ℕ) : K) * (v 0 ^ (n - 1) * v 1) = 0 := by
    calc ((n - 2 : ℕ) : K) * (v 0 ^ (n - 1) * v 1)
        = v 0 * (((n - 1 : ℕ) : K) * v 0 ^ (n - 2) * v 1 + v 1 ^ (n - 1)) -
          (v 0 ^ (n - 1) * v 1 + v 1 ^ (n - 1) * v 0) := by rw [hcast, ← hexp]; ring
      _ = v 0 * 0 - 0 := by rw [hp0, hv0]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hprod with h | h
  · exact hn2 h
  · rcases mul_eq_zero.mp h with h0 | h1
    · exact hv0_ne (eq_zero_of_pow_eq_zero h0)
    · exact hv1_ne h1

/-- Smoothness of `suspendedLoopPoly K (m + 3)` for all $m : \mathbb{N}$ ($n = m + 3 \ge 3$)
over any characteristic-$0$ field $K$. -/
theorem isSmoothHypersurfaceForm_suspendedLoopPoly {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    IsSmoothHypersurfaceForm (m + 3) (suspendedLoopPoly K (m + 3)) := by
  let σ : Fin (2 + (m + 1)) ≃ Fin (m + 3) := finCongr (by omega)
  have hsplit : suspendedLoopPoly K (m + 3) =
      rename σ (splitHypersurfaceFinPoly (bivariateLoopPoly K (m + 3))
        (fermatPoly (R := K) (m + 3) (m + 1))) := by
    simp only [suspendedLoopPoly, show 2 ≤ m + 3 by omega, ↓reduceDIte,
      splitHypersurfaceFinPoly_def, splitHypersurfacePoly_def, map_add,
      bivariateLoopPoly_def, map_mul, map_pow, rename_X, fermatPoly_def, map_sum]
    congr 1; symm
    refine Finset.sum_bij (fun i _ ↦ σ (finSumFinEquiv (Sum.inr i))) ?_ ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ, finCongr_apply, Fin.val_cast,
        finSumFinEquiv_apply_right, Fin.val_natAdd]
      omega
    · intro i₁ _ i₂ _ h
      exact Sum.inr.inj (finSumFinEquiv.injective (σ.injective h))
    · intro r hr
      have hr2 := (Finset.mem_filter.mp hr).2
      refine ⟨⟨(r : ℕ) - 2, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      simp only [σ, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd]
      omega
    · intro i _; rfl
  rw [hsplit, IsSmoothHypersurfaceForm.rename_iff]
  refine (isSmoothHypersurfaceForm_splitHypersurfaceFinPoly_iff (by omega : 2 ≤ m + 3)
    (Nat.cast_ne_zero.mpr (by omega)) (isHomogeneous_bivariateLoopPoly K (by omega))
    (isHomogeneous_fermatPoly (m + 3) (m + 1))).mpr ⟨?_, ?_⟩
  · exact isSmoothHypersurfaceForm_bivariateLoopPoly (by omega)
      (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  · exact isSmoothHypersurfaceForm_fermatPoly (Nat.cast_ne_zero.mpr (by omega))

private lemma map_suspendedLoopPoly {K L : Type*} [CommSemiring K] [CommSemiring L]
    (f : K →+* L) (n : ℕ) :
    MvPolynomial.map f (suspendedLoopPoly K n) = suspendedLoopPoly L n := by
  by_cases hn : 2 ≤ n <;> simp [suspendedLoopPoly, hn]

/-- Nonsingularity of `suspendedLoopPoly K (m + 3)` over any field extension $L / K$ in
characteristic $0$. -/
theorem suspendedLoopPoly_nonsingular {K L : Type*} [Field K] [Field L] [CharZero L]
    [Algebra K L] (m : ℕ) (b : Fin (m + 3) → L) (hb : b ≠ 0)
    (hbW : aeval b (suspendedLoopPoly K (m + 3)) = 0) :
    ∃ j : Fin (m + 3), aeval b (pderiv j (suspendedLoopPoly K (m + 3))) ≠ 0 := by
  have hsm := isSmoothHypersurfaceForm_suspendedLoopPoly (K := L) m
  have hbW' : eval b (suspendedLoopPoly L (m + 3)) = 0 := by
    rwa [← map_suspendedLoopPoly (algebraMap K L), eval_map, ← aeval_def]
  obtain ⟨j, hj⟩ := hsm.exists_pderiv_ne_zero hb hbW'
  exact ⟨j, by rwa [aeval_def, ← eval_map, ← pderiv_map, map_suspendedLoopPoly]⟩

/-- Smoothness of relative dimension $m + 1 = n - 2$, integrality, nonemptiness, and true
topological Krull dimension $m + 1 = n - 2$ for the suspended projective hypersurface
$W_3 = 0 \subseteq \mathbb{P}_K^{n-1}$ (`main.tex:307-312`). -/
theorem suspendedLoop_smooth_and_dim {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    SmoothOfRelativeDimension (m + 1)
        (TauCeti.AlgebraicGeometry.projectiveHypersurface
          (isHomogeneous_suspendedLoopPoly K (m + 3)) ↘ Spec (.of K)) ∧
      IsIntegral (TauCeti.AlgebraicGeometry.projectiveHypersurface
        (isHomogeneous_suspendedLoopPoly K (m + 3))) ∧
      Nonempty (TauCeti.AlgebraicGeometry.projectiveHypersurface
        (isHomogeneous_suspendedLoopPoly K (m + 3))) ∧
      topologicalKrullDim (TauCeti.AlgebraicGeometry.projectiveHypersurface
        (isHomogeneous_suspendedLoopPoly K (m + 3))) = ((m + 1 : ℕ) : WithBot ℕ∞) := by
  have hsm : ∀ b : Fin ((m + 1) + 2) → AlgebraicClosure K, b ≠ 0 →
      aeval b (suspendedLoopPoly K (m + 3)) = 0 →
      ∃ j, aeval b (pderiv j (suspendedLoopPoly K (m + 3))) ≠ 0 :=
    fun b hb hbW ↦ suspendedLoopPoly_nonsingular m b hb hbW
  have hsmooth := TauCeti.AlgebraicGeometry.projectiveHypersurface.smoothOfRelativeDimension
    (n := m + 1) (K := AlgebraicClosure K) (isHomogeneous_suspendedLoopPoly K (m + 3)) hsm
  have hint := TauCeti.AlgebraicGeometry.projectiveHypersurface.isIntegral
    (n := m + 1) (K := AlgebraicClosure K) (isHomogeneous_suspendedLoopPoly K (m + 3)) hsm
    (by omega) (by omega)
  have hne : Nonempty (TauCeti.AlgebraicGeometry.projectiveHypersurface
      (isHomogeneous_suspendedLoopPoly K (m + 3))) := by
    let v : Fin (m + 3) → K := Pi.single ⟨0, by omega⟩ 1
    have hv : v ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0)
      (by simpa [v] using congrFun h0 ⟨0, by omega⟩)
    have hvW : aeval v (suspendedLoopPoly K (m + 3)) = 0 := by
      have hne10 : (⟨1, by omega⟩ : Fin (m + 3)) ≠ ⟨0, by omega⟩ := by simp
      simp only [suspendedLoopPoly, show 2 ≤ m + 3 by omega, ↓reduceDIte, map_add, map_mul,
        map_pow, map_sum, aeval_X, v, Pi.single_eq_of_ne hne10, mul_zero,
        zero_pow (by omega : m + 3 - 1 ≠ 0), zero_mul, zero_add]
      exact Finset.sum_eq_zero fun r hr ↦ by
        have hr2 := (Finset.mem_filter.mp hr).2
        have hner0 : r ≠ ⟨0, by omega⟩ := fun hr0 ↦ by rw [hr0] at hr2; simp at hr2
        rw [Pi.single_eq_of_ne hner0, zero_pow (by omega : m + 3 ≠ 0)]
    exact TauCeti.AlgebraicGeometry.projectiveHypersurface.nonempty_of_exists_zero
      (isHomogeneous_suspendedLoopPoly K (m + 3)) hv hvW
  have hdim := TauCeti.AlgebraicGeometry.projectiveHypersurface.topologicalKrullDim_eq
    (n := m + 1) (K := AlgebraicClosure K) (isHomogeneous_suspendedLoopPoly K (m + 3)) hsm
  exact ⟨hsmooth, hint, hne, hdim⟩

/-- Nonemptiness of the suspended loop hypersurface via `nonempty_of_isAlgClosed`. -/
theorem suspendedLoop_nonempty_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] (m : ℕ) :
    Nonempty (TauCeti.AlgebraicGeometry.projectiveHypersurface
      (isHomogeneous_suspendedLoopPoly K (m + 3))) :=
  TauCeti.AlgebraicGeometry.projectiveHypersurface.nonempty_of_isAlgClosed
    (n := m + 1) (isHomogeneous_suspendedLoopPoly K (m + 3)) (by omega)

/-- **Erratum disproofs (`main.tex:307, 312`)**: the true topological Krull dimension of $W_3 = 0$
in $\mathbb{P}_K^{n-1}$ ($n = m + 3 \ge 3$) is $n - 2 = m + 1$, refuting BOTH the claimed
dimension $n$ (`main.tex:312`) for every $n \ge 3$ and the claimed dimension $n / 3$
(`main.tex:307`) for every $n \ge 4$. -/
theorem suspendedLoop_dim_errata {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    topologicalKrullDim (TauCeti.AlgebraicGeometry.projectiveHypersurface
        (isHomogeneous_suspendedLoopPoly K (m + 3))) ≠ ((m + 3 : ℕ) : WithBot ℕ∞) ∧
      (1 ≤ m → ((m + 1 : ℕ) : ℚ) ≠ ((m + 3 : ℕ) : ℚ) / 3) := by
  have hdim := (suspendedLoop_smooth_and_dim (K := K) m).2.2.2
  refine ⟨?_, fun hm hq ↦ ?_⟩
  · rw [hdim]; intro heq
    have hnat : m + 1 = m + 3 := by exact_mod_cast heq
    omega
  · have hnat : 3 * (m + 1) = m + 3 := by
      have : ((3 * (m + 1) : ℕ) : ℚ) = ((m + 3 : ℕ) : ℚ) := by
        push_cast at hq ⊢; linarith
      exact_mod_cast this
    omega

end SuspendedCYHypersurfaces

end Papers.arxiv_2306_06667
