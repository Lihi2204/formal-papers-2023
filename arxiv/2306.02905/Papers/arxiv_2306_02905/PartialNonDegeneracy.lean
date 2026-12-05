module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bode, Eder L. Sanchez Quiceno,
   "Inner and Partial non-degeneracy of mixed functions", arXiv:2306.02905,
   https://arxiv.org/abs/2306.02905, DOI: https://doi.org/10.2996/kmj48301. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.02905/README.md.
-/

public import Papers.arxiv_2306_02905.NonDegeneracy

import PaperLib.Geometry.RealAlgebraic.AnalyticCurveSelection
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Partial Non-Degeneracy, Isolated Singularities, and Radially Weighted Equivalence

This module formalizes Section 3 of Bode and Sánchez Quiceno on partial Newton non-degeneracy
(`PND`) and strong partial Newton non-degeneracy (`SPND`) for mixed polynomials
$f : \mathbb{C}^2 \to \mathbb{C}$, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2306.02905».isSPND_of_isSIND`, `Papers.«arxiv-2306.02905».isPND_of_isIND`:
  every (strongly) inner non-degenerate mixed polynomial is (strongly) partially non-degenerate.
- `Papers.«arxiv-2306.02905».s1_s2_s3_face_eq_zero_iff_of_isUSemiholomorphic`,
  `Papers.«arxiv-2306.02905».s1_s2_s3_face_eq_zero_iff_of_face_isUSemiholomorphic`,
  `Papers.«arxiv-2306.02905».errataLemma34Poly`,
  `Papers.«arxiv-2306.02905».counterexample_lemma_3_4_i_unguarded`: semiholomorphic face-system
  simplifications and counterexample to the unguarded statement of part (i).
- `Papers.«arxiv-2306.02905».isPuncturedWeaklyIsolatedSingularity_of_isPND`,
  `Papers.«arxiv-2306.02905».hasWeaklyIsolatedSingularity_of_isPND`,
  `Papers.«arxiv-2306.02905».isPuncturedIsolatedSingularity_of_isSPND`,
  `Papers.«arxiv-2306.02905».hasIsolatedSingularity_of_isSPND`: `(S)PND` implies (weakly) isolated
  singularity via real-analytic curve selection.
- `Papers.«arxiv-2306.02905».IsRadiallyWeightedHomogeneous.tfae_weak_punctured`,
  `Papers.«arxiv-2306.02905».IsRadiallyWeightedHomogeneous.tfae_weak`,
  `Papers.«arxiv-2306.02905».IsRadiallyWeightedHomogeneous.tfae_strong_punctured`,
  `Papers.«arxiv-2306.02905».IsRadiallyWeightedHomogeneous.tfae_strong`,
  `Papers.«arxiv-2306.02905».figure1_weak_implications`,
  `Papers.«arxiv-2306.02905».figure1_strong_implications`: radially weighted homogeneous TFAE and
  all ten forward implications of Figure 1.

## Source correspondence

Corresponds to `NecessaryCond_withoutsemi.tex`
(`arXiv:2306.02905v1`): Theorem 1.1 (`\label{lem:innerpar}`, lines 196–198, proof lines 764–891),
Lemma 3.4 (`\label{lem:uP}`, lines 919–957), Theorem 1.2 (`\label{strong-isolated3}`, lines
200–202, proof lines 1032–1041), Corollary 3.6 (`\label{radialequivweak}`, lines 1042–1053), and
Figure 1 (`\label{fig:diagram}`, lines 210–316).

## Formalization notes

In `arXiv:2306.02905v1`, Lemma 3.4(i) (`\label{lem:uP}`, lines 919–923) omits the assumption
$(f_P)_u \neq 0$, which is used implicitly at line 929; `counterexample_lemma_3_4_i_unguarded`
disproves the unguarded statement via `errataLemma34Poly`, while
`s1_s2_s3_face_eq_zero_iff_of_face_isUSemiholomorphic` proves the sharp statement with
`pderivU (faceFunction P f) ≠ 0`.
-/

public section

open Filter Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2306_02905

/-! ### Face-function degree analysis for `s1`, `s2`, `s3` -/

private theorem withTop_add_lt_add {a b c d : WithTop ℕ} (h1 : a < b) (h2 : c ≤ d)
    (hc : c ≠ ⊤) : a + c < b + d := by
  induction a with
  | top => exact absurd h1 not_top_lt
  | coe a =>
    induction c with
    | top => exact absurd rfl hc
    | coe c =>
      induction b with
      | top => simp
      | coe b =>
        induction d with
        | top => simp
        | coe d =>
          exact_mod_cast (show a + c < b + d by
            have : a < b := by exact_mod_cast h1
            have : c ≤ d := by exact_mod_cast h2
            omega)

private theorem withTop_lt_of_add_lt_add_right {a b c d : WithTop ℕ}
    (hsum : a + c < b + d) (hab : b ≤ a) (hb : b ≠ ⊤) : c < d := by
  induction b with
  | top => exact absurd rfl hb
  | coe b =>
    induction a with
    | top => simp at hsum
    | coe a =>
      induction c with
      | top => simp at hsum
      | coe c =>
        induction d with
        | top => exact WithTop.coe_lt_top c
        | coe d =>
          exact_mod_cast (show c < d by
            have : a + c < b + d := by exact_mod_cast hsum
            have : b ≤ a := by exact_mod_cast hab
            omega)

private theorem faceFunction_normSq_sub_of_lt {P : WeightVec} {a b : MixedPolynomial}
    (h : minRadialDeg P a < minRadialDeg P b) :
    faceFunction P (a * conjMixed a - b * conjMixed b) =
      faceFunction P a * conjMixed (faceFunction P a) := by
  have hlt : minRadialDeg P (a * conjMixed a) < minRadialDeg P (b * conjMixed b) := by
    rw [minRadialDeg_mul, minRadialDeg_conjMixed, minRadialDeg_mul, minRadialDeg_conjMixed]
    exact withTop_add_lt_add h h.le (ne_top_of_lt h)
  rw [faceFunction_sub_of_lt hlt, faceFunction_mul, faceFunction_conjMixed]

private theorem faceFunction_normSq_sub_of_gt {P : WeightVec} {a b : MixedPolynomial}
    (h : minRadialDeg P b < minRadialDeg P a) :
    faceFunction P (a * conjMixed a - b * conjMixed b) =
      -(faceFunction P b * conjMixed (faceFunction P b)) := by
  have hlt : minRadialDeg P (b * conjMixed b) < minRadialDeg P (a * conjMixed a) := by
    rw [minRadialDeg_mul, minRadialDeg_conjMixed, minRadialDeg_mul, minRadialDeg_conjMixed]
    exact withTop_add_lt_add h h.le (ne_top_of_lt h)
  rw [faceFunction_sub_of_gt hlt, faceFunction_mul, faceFunction_conjMixed]

private theorem faceFunction_s1_of_lt {P : WeightVec} {f : MixedPolynomial}
    (h : minRadialDeg P (pderivU f) + minRadialDeg P (pderivVbar f) <
      minRadialDeg P (pderivUbar f) + minRadialDeg P (pderivV f)) :
    faceFunction P (s1 f) =
      faceFunction P (pderivU f) * conjMixed (faceFunction P (pderivVbar f)) := by
  have hlt : minRadialDeg P (pderivU f * conjMixed (pderivVbar f)) <
      minRadialDeg P (conjMixed (pderivUbar f) * pderivV f) := by
    simpa [minRadialDeg_mul, minRadialDeg_conjMixed] using h
  rw [s1_def, faceFunction_sub_of_lt hlt, faceFunction_mul, faceFunction_conjMixed]

private theorem faceFunction_s1_of_gt {P : WeightVec} {f : MixedPolynomial}
    (h : minRadialDeg P (pderivUbar f) + minRadialDeg P (pderivV f) <
      minRadialDeg P (pderivU f) + minRadialDeg P (pderivVbar f)) :
    faceFunction P (s1 f) =
      -(conjMixed (faceFunction P (pderivUbar f)) * faceFunction P (pderivV f)) := by
  have hlt : minRadialDeg P (conjMixed (pderivUbar f) * pderivV f) <
      minRadialDeg P (pderivU f * conjMixed (pderivVbar f)) := by
    simpa [minRadialDeg_mul, minRadialDeg_conjMixed] using h
  rw [s1_def, faceFunction_sub_of_gt hlt, faceFunction_mul, faceFunction_conjMixed]

private theorem pderiv_deg_lt_of_eq_zero_ne_zero {P : WeightVec} {i j : Fin 4}
    {f : MixedPolynomial} (hf : f ≠ 0) (hw : varWeight P i = varWeight P j)
    (hi : MvPolynomial.pderiv i (faceFunction P f) ≠ 0)
    (hj : MvPolynomial.pderiv j (faceFunction P f) = 0) :
    minRadialDeg P (MvPolynomial.pderiv i f) < minRadialDeg P (MvPolynomial.pderiv j f) := by
  have h1 := (pderiv_faceFunction_ne_zero_iff hf).mp hi
  have h2 := minRadialDeg_lt_pderiv_add_of_pderiv_faceFunction_eq_zero hf hj
  rw [← h1, hw] at h2
  have hsum : (varWeight P j : WithTop ℕ) + minRadialDeg P (MvPolynomial.pderiv i f) <
      (varWeight P j : WithTop ℕ) + minRadialDeg P (MvPolynomial.pderiv j f) := by
    simpa [add_comm] using h2
  exact withTop_lt_of_add_lt_add_right hsum le_rfl WithTop.coe_ne_top

private theorem pderiv_deg_eq_of_both_ne_zero {P : WeightVec} {i j : Fin 4}
    {f : MixedPolynomial} (hf : f ≠ 0) (hw : varWeight P i = varWeight P j)
    (hi : MvPolynomial.pderiv i (faceFunction P f) ≠ 0)
    (hj : MvPolynomial.pderiv j (faceFunction P f) ≠ 0) :
    minRadialDeg P (MvPolynomial.pderiv i f) = minRadialDeg P (MvPolynomial.pderiv j f) := by
  have h1 := (pderiv_faceFunction_ne_zero_iff hf).mp hi
  have h2 := (pderiv_faceFunction_ne_zero_iff hf).mp hj
  have heq : minRadialDeg P (MvPolynomial.pderiv i f) + (varWeight P j : WithTop ℕ) =
      minRadialDeg P (MvPolynomial.pderiv j f) + (varWeight P j : WithTop ℕ) := by
    rw [← hw, h1, ← h2, hw]
  cases hdi : minRadialDeg P (MvPolynomial.pderiv i f) with
  | top =>
    rw [hdi, WithTop.top_add, minRadialDeg_of_ne_zero hf] at h1; exact absurd h1 WithTop.top_ne_coe
  | coe a =>
    cases hdj : minRadialDeg P (MvPolynomial.pderiv j f) with
    | top =>
      rw [hdj, WithTop.top_add, minRadialDeg_of_ne_zero hf] at h2
      exact absurd h2 WithTop.top_ne_coe
    | coe b =>
      rw [hdi, hdj] at heq
      have hab : a + varWeight P j = b + varWeight P j :=
        WithTop.coe_injective (by simpa [Nat.cast_add] using heq)
      exact congrArg ((↑) : ℕ → WithTop ℕ) (by omega)

/-- Shared helper for both `s2` (`i = 0, j = 1`) and `s3` (`i = 2, j = 3`) in the interior-face
reduction of Theorem 1.1. -/
private theorem evalMixed_normSq_pderiv_face_eq_zero {P : WeightVec} {f : MixedPolynomial}
    {i j : Fin 4} (hf : f ≠ 0) (hw : varWeight P i = varWeight P j)
    (hne : MvPolynomial.pderiv i (faceFunction P f) ≠ 0 ∨
      MvPolynomial.pderiv j (faceFunction P f) ≠ 0) {z : C2}
    (hs : evalMixed (faceFunction P
      (MvPolynomial.pderiv i f * conjMixed (MvPolynomial.pderiv i f) -
        MvPolynomial.pderiv j f * conjMixed (MvPolynomial.pderiv j f))) z = 0) :
    evalMixed (MvPolynomial.pderiv i (faceFunction P f) *
        conjMixed (MvPolynomial.pderiv i (faceFunction P f)) -
      MvPolynomial.pderiv j (faceFunction P f) *
        conjMixed (MvPolynomial.pderiv j (faceFunction P f))) z = 0 := by
  by_cases hi : MvPolynomial.pderiv i (faceFunction P f) = 0
  · have hj := hne.resolve_left (not_not.mpr hi)
    rw [faceFunction_normSq_sub_of_gt (pderiv_deg_lt_of_eq_zero_ne_zero hf hw.symm hj hi)] at hs
    rw [hi, pderiv_faceFunction_eq_of_ne_zero hj]; simpa using hs
  · by_cases hj : MvPolynomial.pderiv j (faceFunction P f) = 0
    · rw [faceFunction_normSq_sub_of_lt (pderiv_deg_lt_of_eq_zero_ne_zero hf hw hi hj)] at hs
      rw [hj, pderiv_faceFunction_eq_of_ne_zero hi]; simpa using hs
    · by_cases hsp : MvPolynomial.pderiv i (faceFunction P f) *
          conjMixed (MvPolynomial.pderiv i (faceFunction P f)) -
        MvPolynomial.pderiv j (faceFunction P f) *
          conjMixed (MvPolynomial.pderiv j (faceFunction P f)) = 0
      · simp [hsp]
      · have heq := pderiv_deg_eq_of_both_ne_zero hf hw hi hj
        have hci := pderiv_faceFunction_eq_of_ne_zero hi
        have hcj := pderiv_faceFunction_eq_of_ne_zero hj
        have hd_eq : minRadialDeg P (MvPolynomial.pderiv i f *
            conjMixed (MvPolynomial.pderiv i f)) =
            minRadialDeg P (MvPolynomial.pderiv j f * conjMixed (MvPolynomial.pderiv j f)) := by
          simp [minRadialDeg_mul, minRadialDeg_conjMixed, heq]
        have hsub_ne : faceFunction P (MvPolynomial.pderiv i f *
            conjMixed (MvPolynomial.pderiv i f)) -
            faceFunction P (MvPolynomial.pderiv j f * conjMixed (MvPolynomial.pderiv j f)) ≠ 0 := by
          simpa [faceFunction_mul, faceFunction_conjMixed, ← hci, ← hcj] using hsp
        rw [faceFunction_sub_of_eq hd_eq hsub_ne, faceFunction_mul, faceFunction_mul,
          faceFunction_conjMixed, faceFunction_conjMixed] at hs
        simpa [hci, hcj] using hs

/-- Interior-face reduction of Theorem 1.1: whenever `f_P` depends on at least one of `{u, ubar}`
and at least one of `{v, vbar}`, any common zero `z` of `(s1 f)_P, (s2 f)_P, (s3 f)_P` is a
critical point of `f_P`. -/
private theorem mem_singularSet_faceFunction_of_pderiv_ne_zero {P : WeightVec}
    {f : MixedPolynomial} (hu : pderivU (faceFunction P f) ≠ 0 ∨ pderivUbar (faceFunction P f) ≠ 0)
    (hv : pderivV (faceFunction P f) ≠ 0 ∨ pderivVbar (faceFunction P f) ≠ 0) {z : C2}
    (hs1 : evalMixed (faceFunction P (s1 f)) z = 0)
    (hs2 : evalMixed (faceFunction P (s2 f)) z = 0)
    (hs3 : evalMixed (faceFunction P (s3 f)) z = 0) :
    z ∈ singularSet (faceFunction P f) := by
  have hf : f ≠ 0 := by rintro rfl; simp at hu
  have hw01 : varWeight P 0 = varWeight P 1 := by simp
  have hw23 : varWeight P 2 = varWeight P 3 := by simp
  have h1_u : evalMixed (s2 (faceFunction P f)) z = 0 := by
    rw [s2_def, pderivU_def, pderivUbar_def]
    exact evalMixed_normSq_pderiv_face_eq_zero (i := 0) (j := 1) hf hw01
      (by simpa [pderivU_def, pderivUbar_def] using hu)
      (by simpa [s2_def, pderivU_def, pderivUbar_def] using hs2)
  have h1_v : evalMixed (s3 (faceFunction P f)) z = 0 := by
    rw [s3_def, pderivV_def, pderivVbar_def]
    exact evalMixed_normSq_pderiv_face_eq_zero (i := 2) (j := 3) hf hw23
      (by simpa [pderivV_def, pderivVbar_def] using hv)
      (by simpa [s3_def, pderivV_def, pderivVbar_def] using hs3)
  have h1_s1 : evalMixed (s1 (faceFunction P f)) z = 0 := by
    by_cases hU : pderivU (faceFunction P f) = 0
    · rw [evalMixed_s2, hU] at h1_u
      have hUb_z : evalMixed (pderivUbar (faceFunction P f)) z = 0 := by
        simpa [Complex.ofReal_eq_zero] using h1_u
      rw [evalMixed_s1, hU, hUb_z]; simp
    · by_cases hUb : pderivUbar (faceFunction P f) = 0
      · rw [evalMixed_s2, hUb] at h1_u
        have hU_z : evalMixed (pderivU (faceFunction P f)) z = 0 := by
          simpa [Complex.ofReal_eq_zero] using h1_u
        rw [evalMixed_s1, hU_z, hUb]; simp
      · by_cases hV : pderivV (faceFunction P f) = 0
        · rw [evalMixed_s3, hV] at h1_v
          have hVb_z : evalMixed (pderivVbar (faceFunction P f)) z = 0 := by
            simpa [Complex.ofReal_eq_zero] using h1_v
          rw [evalMixed_s1, hV, hVb_z]; simp
        · by_cases hVb : pderivVbar (faceFunction P f) = 0
          · rw [evalMixed_s3, hVb] at h1_v
            have hV_z : evalMixed (pderivV (faceFunction P f)) z = 0 := by
              simpa [Complex.ofReal_eq_zero] using h1_v
            rw [evalMixed_s1, hV_z, hVb]; simp
          · by_cases hs1p : s1 (faceFunction P f) = 0
            · simp [hs1p]
            · have hU' : MvPolynomial.pderiv 0 (faceFunction P f) ≠ 0 := by rwa [← pderivU_def]
              have hUb' : MvPolynomial.pderiv 1 (faceFunction P f) ≠ 0 := by rwa [← pderivUbar_def]
              have hV' : MvPolynomial.pderiv 2 (faceFunction P f) ≠ 0 := by rwa [← pderivV_def]
              have hVb' : MvPolynomial.pderiv 3 (faceFunction P f) ≠ 0 := by rwa [← pderivVbar_def]
              have heqU : minRadialDeg P (pderivU f) = minRadialDeg P (pderivUbar f) := by
                simpa [pderivU_def, pderivUbar_def] using
                  pderiv_deg_eq_of_both_ne_zero (i := 0) (j := 1) hf hw01 hU' hUb'
              have heqV : minRadialDeg P (pderivV f) = minRadialDeg P (pderivVbar f) := by
                simpa [pderivV_def, pderivVbar_def] using
                  pderiv_deg_eq_of_both_ne_zero (i := 2) (j := 3) hf hw23 hV' hVb'
              have hcommU : pderivU (faceFunction P f) = faceFunction P (pderivU f) := by
                simpa [pderivU_def] using pderiv_faceFunction_eq_of_ne_zero (i := 0) hU'
              have hcommUb : pderivUbar (faceFunction P f) = faceFunction P (pderivUbar f) := by
                simpa [pderivUbar_def] using pderiv_faceFunction_eq_of_ne_zero (i := 1) hUb'
              have hcommV : pderivV (faceFunction P f) = faceFunction P (pderivV f) := by
                simpa [pderivV_def] using pderiv_faceFunction_eq_of_ne_zero (i := 2) hV'
              have hcommVb : pderivVbar (faceFunction P f) = faceFunction P (pderivVbar f) := by
                simpa [pderivVbar_def] using pderiv_faceFunction_eq_of_ne_zero (i := 3) hVb'
              have hd_eq : minRadialDeg P (pderivU f * conjMixed (pderivVbar f)) =
                  minRadialDeg P (conjMixed (pderivUbar f) * pderivV f) := by
                simp [minRadialDeg_mul, minRadialDeg_conjMixed, heqU, heqV]
              have hsub_ne : faceFunction P (pderivU f * conjMixed (pderivVbar f)) -
                  faceFunction P (conjMixed (pderivUbar f) * pderivV f) ≠ 0 := by
                simpa [faceFunction_mul, faceFunction_conjMixed, ← hcommU, ← hcommUb, ← hcommV,
                  ← hcommVb, ← s1_def] using hs1p
              rw [s1_def, faceFunction_sub_of_eq hd_eq hsub_ne, faceFunction_mul, faceFunction_mul,
                faceFunction_conjMixed, faceFunction_conjMixed] at hs1
              simpa [s1_def, hcommU, hcommUb, hcommV, hcommVb] using hs1
  exact mem_singularSet_iff.mpr ⟨h1_s1, h1_u, h1_v⟩

/-! ### Extreme-slope and coordinate-axis reductions for Theorem 1.1 -/

private theorem mem_support_sub_or {a b : MixedPolynomial} {m : Fin 4 →₀ ℕ}
    (hm : m ∈ (a - b).support) : m ∈ a.support ∨ m ∈ b.support := by
  rw [sub_eq_add_neg] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa [MvPolynomial.mem_support_iff] using h)

private theorem coeff_sub_eq (a b : MixedPolynomial) (m : Fin 4 →₀ ℕ) :
    (a - b).coeff m = a.coeff m - b.coeff m := by simp

private def swapVar : Fin 4 → Fin 4 := ![2, 3, 0, 1]
private theorem swapVar_swapVar (i : Fin 4) : swapVar (swapVar i) = i := by fin_cases i <;> rfl
private def swapEmb : Fin 4 ↪ Fin 4 := ⟨swapVar, Function.Involutive.injective swapVar_swapVar⟩
private theorem embDomain_swapEmb_apply (m : Fin 4 →₀ ℕ) (i : Fin 4) :
    (m.embDomain swapEmb) i = m (swapVar i) := by
  simpa [swapEmb, swapVar_swapVar] using Finsupp.embDomain_apply_self swapEmb m (swapVar i)
private theorem embDomain_swapEmb_inv (m : Fin 4 →₀ ℕ) :
    (m.embDomain swapEmb).embDomain swapEmb = m := by
  ext i; rw [embDomain_swapEmb_apply, embDomain_swapEmb_apply, swapVar_swapVar]
private noncomputable def swapUV : MixedPolynomial →ₐ[ℂ] MixedPolynomial :=
  MvPolynomial.rename swapVar
private theorem swapUV_swapUV (g : MixedPolynomial) : swapUV (swapUV g) = g := by
  change MvPolynomial.rename swapVar (MvPolynomial.rename swapVar g) = g
  rw [MvPolynomial.rename_rename, show swapVar ∘ swapVar = id from funext swapVar_swapVar,
    MvPolynomial.rename_id_apply]

private theorem faceFunction_eq_restrictUZero_of_homog_le {g g₀ : MixedPolynomial}
    {P₀ P : WeightVec} {d : ℕ}
    (hge : ∀ m ∈ g.support, d ≤ monomialRadialDeg P₀ m)
    (heq_supp : ∀ m ∈ g₀.support, monomialRadialDeg P₀ m = d)
    (hcoeff : ∀ m, monomialRadialDeg P₀ m = d → g.coeff m = g₀.coeff m)
    (hru : restrictUZero g₀ ≠ 0) :
    faceFunction P (restrictUZero g) = restrictUZero g₀ ∧
      (P₀.slope < P.slope → faceFunction P g = restrictUZero g₀) := by
  have hru_deg : ∀ m ∈ (restrictUZero g₀).support,
      m 0 = 0 ∧ m 1 = 0 ∧ P₀.p2 * (m 2 + m 3) = d := by
    intro m hm; rw [MvPolynomial.mem_support_iff, coeff_restrictUZero] at hm
    split_ifs at hm with h0
    · have h1 := heq_supp m (MvPolynomial.mem_support_iff.mpr hm)
      simp only [monomialRadialDeg_def, radialWeight_def, radialExp_fst, radialExp_snd, h0.1, h0.2,
        add_zero, mul_zero, zero_add] at h1
      exact ⟨h0.1, h0.2, h1⟩
    · exact absurd rfl hm
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hru
  obtain ⟨hm₀0, hm₀1, hm₀2⟩ := hru_deg m₀ hm₀
  set b₀ := m₀ 2 + m₀ 3
  have hb₀_d : P₀.p2 * b₀ = d := hm₀2
  have hm₀_g : m₀ ∈ g.support := by
    rw [MvPolynomial.mem_support_iff, coeff_restrictUZero,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm₀0, hm₀1⟩ h] at hm₀
    rw [MvPolynomial.mem_support_iff,
      hcoeff m₀ (heq_supp m₀ (MvPolynomial.mem_support_iff.mpr hm₀))]
    exact hm₀
  have hm₀_ru : m₀ ∈ (restrictUZero g).support := by
    rw [MvPolynomial.mem_support_iff, coeff_restrictUZero,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm₀0, hm₀1⟩ h]
    exact MvPolynomial.mem_support_iff.mp hm₀_g
  have hdeg_iff (m : Fin 4 →₀ ℕ) (h0 : m 0 = 0 ∧ m 1 = 0) :
      monomialRadialDeg P m = P.p2 * b₀ ↔ m 2 + m 3 = b₀ := by
    simp only [monomialRadialDeg_def, radialWeight_def, radialExp_fst, radialExp_snd, h0.1, h0.2,
      add_zero, mul_zero, zero_add]
    exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left P.hp2 h, fun h ↦ by rw [h]⟩
  have hmatch (m : Fin 4 →₀ ℕ) (h0 : m 0 = 0 ∧ m 1 = 0) :
      (if monomialRadialDeg P m = P.p2 * b₀ then g.coeff m else 0) = g₀.coeff m := by
    split_ifs with hd
    · exact hcoeff m (by
        simp [monomialRadialDeg_def, radialWeight_def, h0.1, h0.2, (hdeg_iff m h0).mp hd, hb₀_d])
    · symm; by_contra hc
      have hm2 := (hru_deg m
        (by rw [MvPolynomial.mem_support_iff, coeff_restrictUZero]; simp [h0, hc])).2.2
      exact hd ((hdeg_iff m h0).mpr (Nat.eq_of_mul_eq_mul_left P₀.hp2 (hm2.trans hb₀_d.symm)))
  have hmin_ru : minRadialDegNat P (restrictUZero g) = P.p2 * b₀ := by
    apply le_antisymm
    · simpa [radialWeight_def, hm₀0, hm₀1, b₀] using
        minRadialDegNat_le_of_mem_radialSupport (P := P)
          (mem_radialSupport_iff.mpr ⟨m₀, hm₀_ru, rfl⟩)
    · obtain ⟨w, hw, heq⟩ := exists_mem_radialSupport_eq_minRadialDegNat
        (MvPolynomial.support_nonempty.mp ⟨m₀, hm₀_ru⟩) (P := P)
      obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw
      rw [MvPolynomial.mem_support_iff, coeff_restrictUZero] at hm
      split_ifs at hm with h0
      · have hle0 := hge m (MvPolynomial.mem_support_iff.mpr hm)
        simp only [monomialRadialDeg_def, radialWeight_def, radialExp_fst, radialExp_snd, h0.1,
          h0.2, add_zero, mul_zero, zero_add, ← hb₀_d] at hle0
        rw [← heq, radialWeight_def, radialExp_fst, radialExp_snd, h0.1, h0.2, add_zero, mul_zero,
          zero_add]
        exact Nat.mul_le_mul_left P.p2 (Nat.le_of_mul_le_mul_left hle0 P₀.hp2)
      · exact absurd rfl hm
  have h1 : faceFunction P (restrictUZero g) = restrictUZero g₀ := by
    ext m; rw [coeff_faceFunction, coeff_restrictUZero, coeff_restrictUZero, hmin_ru]
    by_cases h0 : m 0 = 0 ∧ m 1 = 0
    · simp only [h0, and_self, ↓reduceIte]; exact hmatch m h0
    · simp [h0]
  refine ⟨h1, fun hgt ↦ ?_⟩
  have hsl : P₀.p1 * P.p2 < P.p1 * P₀.p2 := WeightVec.slope_lt_iff.mp hgt
  have hmin_g : minRadialDegNat P g = P.p2 * b₀ := by
    apply le_antisymm
    · simpa [radialWeight_def, hm₀0, hm₀1, b₀] using
        minRadialDegNat_le_of_mem_radialSupport (P := P)
          (mem_radialSupport_iff.mpr ⟨m₀, hm₀_g, rfl⟩)
    · obtain ⟨w, hw, heq⟩ := exists_mem_radialSupport_eq_minRadialDegNat
        (MvPolynomial.support_nonempty.mp ⟨m₀, hm₀_g⟩) (P := P)
      obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw
      have hle0 := hge m hm
      rw [← hb₀_d, monomialRadialDeg_def, radialWeight_def, radialExp_fst, radialExp_snd] at hle0
      rw [← heq, radialWeight_def, radialExp_fst, radialExp_snd]
      have hp02 : (0 : ℤ) < P₀.p2 := by exact_mod_cast P₀.hp2
      zify at hle0 hsl ⊢; nlinarith
  ext m; rw [coeff_faceFunction, coeff_restrictUZero, hmin_g]
  by_cases h0 : m 0 = 0 ∧ m 1 = 0
  · simp only [h0, and_self, ↓reduceIte]; exact hmatch m h0
  · simp only [h0, ↓reduceIte]
    by_cases hm : m ∈ g.support
    · have hle0 := hge m hm
      rw [← hb₀_d, monomialRadialDeg_def, radialWeight_def, radialExp_fst, radialExp_snd] at hle0
      have hpos : 0 < m 0 + m 1 := by omega
      have hlt_deg : P.p2 * b₀ < monomialRadialDeg P m := by
        rw [monomialRadialDeg_def, radialWeight_def, radialExp_fst, radialExp_snd]
        have hp02 : (0 : ℤ) < P₀.p2 := by exact_mod_cast P₀.hp2
        zify at hle0 hsl hpos ⊢; nlinarith
      simp [ne_of_gt hlt_deg]
    · simp [MvPolynomial.notMem_support_iff.mp hm]

private theorem faceFunction_eq_restrictVZero_of_homog_le {g g₀ : MixedPolynomial}
    {P₀ P : WeightVec} {d : ℕ}
    (hge : ∀ m ∈ g.support, d ≤ monomialRadialDeg P₀ m)
    (heq_supp : ∀ m ∈ g₀.support, monomialRadialDeg P₀ m = d)
    (hcoeff : ∀ m, monomialRadialDeg P₀ m = d → g.coeff m = g₀.coeff m)
    (hrv : restrictVZero g₀ ≠ 0) :
    faceFunction P (restrictVZero g) = restrictVZero g₀ ∧
      (P.slope < P₀.slope → faceFunction P g = restrictVZero g₀) := by
  have hswap_coeff (h : MixedPolynomial) (m : Fin 4 →₀ ℕ) :
      (swapUV h).coeff m = h.coeff (m.embDomain swapEmb) := by
    induction h using MvPolynomial.induction_on' with
    | monomial e c =>
      change (MvPolynomial.rename swapVar (MvPolynomial.monomial e c)).coeff m = _
      rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hmd : Finsupp.mapDomain swapVar e = e.embDomain swapEmb := by
        simpa [swapEmb] using (Finsupp.embDomain_eq_mapDomain swapEmb e).symm
      rw [hmd]
      have hiff : e.embDomain swapEmb = m ↔ e = m.embDomain swapEmb :=
        ⟨fun h ↦ by rw [← h, embDomain_swapEmb_inv], fun h ↦ by rw [h, embDomain_swapEmb_inv]⟩
      split_ifs with h1 h2 h2 <;> simp_all
    | add p q hp hq => simp [map_add, hp, hq]
  have hswap_deg (Q : WeightVec) (m : Fin 4 →₀ ℕ) :
      monomialRadialDeg (swapWeight Q) m = monomialRadialDeg Q (m.embDomain swapEmb) := by
    simp only [monomialRadialDeg_def, radialWeight_def, radialExp_fst, radialExp_snd,
      swapWeight_p1, swapWeight_p2, embDomain_swapEmb_apply]
    change Q.p2 * (m 0 + m 1) + Q.p1 * (m 2 + m 3) = Q.p1 * (m 2 + m 3) + Q.p2 * (m 0 + m 1); ring
  have hswap_ru (h : MixedPolynomial) : swapUV (restrictVZero h) = restrictUZero (swapUV h) := by
    ext m; rw [hswap_coeff, coeff_restrictUZero, coeff_restrictVZero, hswap_coeff,
      embDomain_swapEmb_apply, embDomain_swapEmb_apply]; rfl
  have hswap_ff (Q : WeightVec) (h : MixedPolynomial) :
      swapUV (faceFunction Q h) = faceFunction (swapWeight Q) (swapUV h) := by
    have hmin : minRadialDegNat (swapWeight Q) (swapUV h) = minRadialDegNat Q h := by
      by_cases hh : h = 0
      · simp [hh]
      · have hsh : swapUV h ≠ 0 := fun h0 ↦ hh (by simpa [swapUV_swapUV] using congrArg swapUV h0)
        apply le_antisymm
        · obtain ⟨w, hw, heq⟩ := exists_mem_radialSupport_eq_minRadialDegNat hh (P := Q)
          obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw
          have hm' : m.embDomain swapEmb ∈ (swapUV h).support := by
            rw [MvPolynomial.mem_support_iff, hswap_coeff, embDomain_swapEmb_inv]
            exact MvPolynomial.mem_support_iff.mp hm
          have hle := minRadialDegNat_le_of_mem_radialSupport (P := swapWeight Q)
            (mem_radialSupport_iff.mpr ⟨_, hm', rfl⟩)
          rwa [← monomialRadialDeg_def, hswap_deg, embDomain_swapEmb_inv, monomialRadialDeg_def,
            heq] at hle
        · obtain ⟨w, hw, heq⟩ := exists_mem_radialSupport_eq_minRadialDegNat hsh (P := swapWeight Q)
          obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw
          rw [MvPolynomial.mem_support_iff, hswap_coeff] at hm
          have hle := minRadialDegNat_le_of_mem_radialSupport (P := Q)
            (mem_radialSupport_iff.mpr ⟨_, MvPolynomial.mem_support_iff.mpr hm, rfl⟩)
          rwa [← monomialRadialDeg_def, ← hswap_deg, monomialRadialDeg_def, heq] at hle
    ext m; rw [hswap_coeff, coeff_faceFunction, coeff_faceFunction, hswap_coeff, hmin, ← hswap_deg]
  have hres := faceFunction_eq_restrictUZero_of_homog_le (g := swapUV g) (g₀ := swapUV g₀)
    (P₀ := swapWeight P₀) (P := swapWeight P) (d := d)
    (fun m hm ↦ by
      rw [MvPolynomial.mem_support_iff, hswap_coeff] at hm
      rw [hswap_deg]; exact hge _ (MvPolynomial.mem_support_iff.mpr hm))
    (fun m hm ↦ by
      rw [MvPolynomial.mem_support_iff, hswap_coeff] at hm
      rw [hswap_deg]; exact heq_supp _ (MvPolynomial.mem_support_iff.mpr hm))
    (fun m hd ↦ by rw [hswap_coeff, hswap_coeff]; exact hcoeff _ (by rwa [← hswap_deg]))
    (fun h0 ↦ hrv (by
      have h1 := congrArg swapUV h0; rw [← hswap_ru, swapUV_swapUV, map_zero] at h1; exact h1))
  refine ⟨?_, fun hlt ↦ ?_⟩
  · have h1 := congrArg swapUV hres.1
    rw [← hswap_ru, ← hswap_ff, swapUV_swapUV, ← hswap_ru, swapUV_swapUV] at h1; exact h1
  · have hgt : (swapWeight P₀).slope < (swapWeight P).slope := by
      rw [WeightVec.slope_lt_iff] at hlt ⊢
      simp only [swapWeight_p1, swapWeight_p2]; linarith
    have h1 := congrArg swapUV (hres.2 hgt)
    rw [← hswap_ff, swapUV_swapUV, ← hswap_ru, swapUV_swapUV] at h1; exact h1

/-- `P₀`-homogeneity lower bounds and leading-coefficient identities for `f`, `s1 f`, `s2 f`, and
`s3 f` relative to `faceFunction P₀ f`. -/
private theorem homog_bounds_of_weight {f : MixedPolynomial} (hf : f ≠ 0) (P₀ : WeightVec) :
    (∀ m ∈ f.support, minRadialDegNat P₀ f ≤ monomialRadialDeg P₀ m) ∧
    (∀ m ∈ (faceFunction P₀ f).support, monomialRadialDeg P₀ m = minRadialDegNat P₀ f) ∧
    (∀ m, monomialRadialDeg P₀ m = minRadialDegNat P₀ f → f.coeff m = (faceFunction P₀ f).coeff m) ∧
    (∀ m ∈ (s2 f).support, 2 * minRadialDegNat P₀ f ≤ monomialRadialDeg P₀ m + 2 * P₀.p1) ∧
    (∀ m ∈ (s3 f).support, 2 * minRadialDegNat P₀ f ≤ monomialRadialDeg P₀ m + 2 * P₀.p2) ∧
    (∀ m ∈ (s1 f).support, 2 * minRadialDegNat P₀ f ≤ monomialRadialDeg P₀ m + P₀.p1 + P₀.p2) ∧
    (∀ m ∈ (s2 (faceFunction P₀ f)).support,
      monomialRadialDeg P₀ m + 2 * P₀.p1 = 2 * minRadialDegNat P₀ f) ∧
    (∀ m ∈ (s3 (faceFunction P₀ f)).support,
      monomialRadialDeg P₀ m + 2 * P₀.p2 = 2 * minRadialDegNat P₀ f) ∧
    (∀ m ∈ (s1 (faceFunction P₀ f)).support,
      monomialRadialDeg P₀ m + P₀.p1 + P₀.p2 = 2 * minRadialDegNat P₀ f) ∧
    (∀ m, monomialRadialDeg P₀ m + 2 * P₀.p1 = 2 * minRadialDegNat P₀ f →
      (s2 f).coeff m = (s2 (faceFunction P₀ f)).coeff m) ∧
    (∀ m, monomialRadialDeg P₀ m + 2 * P₀.p2 = 2 * minRadialDegNat P₀ f →
      (s3 f).coeff m = (s3 (faceFunction P₀ f)).coeff m) ∧
    (∀ m, monomialRadialDeg P₀ m + P₀.p1 + P₀.p2 = 2 * minRadialDegNat P₀ f →
      (s1 f).coeff m = (s1 (faceFunction P₀ f)).coeff m) := by
  let d₀ := minRadialDegNat P₀ f
  have hf_le : ∀ m ∈ f.support, d₀ ≤ monomialRadialDeg P₀ m := fun m hm ↦ by
    simpa [monomialRadialDeg_def] using
      minRadialDegNat_le_of_mem_radialSupport (P := P₀) (mem_radialSupport_iff.mpr ⟨m, hm, rfl⟩)
  have hf₀_eq : ∀ m ∈ (faceFunction P₀ f).support, monomialRadialDeg P₀ m = d₀ := fun m hm ↦ by
    rw [faceFunction_eq_homogPart, mem_support_homogPart_iff] at hm; exact hm.2
  have hf_coeff : ∀ m, monomialRadialDeg P₀ m = d₀ → f.coeff m = (faceFunction P₀ f).coeff m :=
    fun m hd ↦ by rw [coeff_faceFunction, ite_eq_left_iff.mpr fun h ↦ absurd hd h]
  have hle_pderiv (i : Fin 4) (y : Fin 4 →₀ ℕ) (hy : y ∈ (MvPolynomial.pderiv i f).support) :
      d₀ ≤ monomialRadialDeg P₀ y + varWeight P₀ i := by
    have hd1 := le_trans (minRadialDeg_le_pderiv_add P₀ i f)
      (add_le_add_left (minRadialDeg_le_of_mem_support (P := P₀) hy) _)
    rw [minRadialDeg_of_ne_zero hf, ← Nat.cast_add] at hd1; exact_mod_cast hd1
  have hle_pderiv_conj (j : Fin 4) (y : Fin 4 →₀ ℕ)
      (hy : y ∈ (conjMixed (MvPolynomial.pderiv j f)).support) :
      d₀ ≤ monomialRadialDeg P₀ y + varWeight P₀ j := by
    have h2 := minRadialDeg_le_of_mem_support (P := P₀) hy; rw [minRadialDeg_conjMixed] at h2
    have hd2 := le_trans (minRadialDeg_le_pderiv_add P₀ j f) (add_le_add_left h2 _)
    rw [minRadialDeg_of_ne_zero hf, ← Nat.cast_add] at hd2; exact_mod_cast hd2
  have hprod_le (i j : Fin 4) (m : Fin 4 →₀ ℕ)
      (hm : m ∈ (MvPolynomial.pderiv i f * conjMixed (MvPolynomial.pderiv j f)).support) :
      2 * d₀ ≤ monomialRadialDeg P₀ m + varWeight P₀ i + varWeight P₀ j := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have h1' := hle_pderiv i x.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
    have h2' := hle_pderiv_conj j x.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
    have hsum : monomialRadialDeg P₀ x.1 + monomialRadialDeg P₀ x.2 = monomialRadialDeg P₀ m := by
      rw [← monomialRadialDeg_add, Finset.mem_antidiagonal.mp hx]
    omega
  have hprod_eq_f₀ (i j : Fin 4) (m : Fin 4 →₀ ℕ)
      (hm : m ∈ (MvPolynomial.pderiv i (faceFunction P₀ f) *
        conjMixed (MvPolynomial.pderiv j (faceFunction P₀ f))).support) :
      monomialRadialDeg P₀ m + varWeight P₀ i + varWeight P₀ j = 2 * d₀ := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hx1 : x.1 ∈ (MvPolynomial.pderiv i (faceFunction P₀ f)).support :=
      MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have hx2 : x.2 ∈ (conjMixed (MvPolynomial.pderiv j (faceFunction P₀ f))).support :=
      MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
    rw [faceFunction_eq_homogPart, pderiv_homogPart] at hx1 hx2
    split_ifs at hx1 with h1 <;> [rw [mem_support_homogPart_iff] at hx1; simp at hx1]
    split_ifs at hx2 with h2 <;> [rw [← homogPart_conjMixed, mem_support_homogPart_iff] at hx2;
      simp at hx2]
    have hsum : monomialRadialDeg P₀ x.1 + monomialRadialDeg P₀ x.2 = monomialRadialDeg P₀ m := by
      rw [← monomialRadialDeg_add, Finset.mem_antidiagonal.mp hx]
    omega
  have hterm_eq (i : Fin 4) (x : Fin 4 →₀ ℕ) (hwi : varWeight P₀ i ≤ d₀)
      (hd : monomialRadialDeg P₀ x = d₀ - varWeight P₀ i) :
      (MvPolynomial.pderiv i (faceFunction P₀ f)).coeff x = (MvPolynomial.pderiv i f).coeff x ∧
      (conjMixed (MvPolynomial.pderiv i (faceFunction P₀ f))).coeff x =
        (conjMixed (MvPolynomial.pderiv i f)).coeff x := by
    rw [faceFunction_eq_homogPart, pderiv_homogPart, ite_eq_left_iff.mpr fun h ↦ absurd hwi h]
    exact ⟨by rw [coeff_homogPart, ite_eq_left_iff.mpr fun h ↦ absurd hd h],
      by rw [← homogPart_conjMixed, coeff_homogPart, ite_eq_left_iff.mpr fun h ↦ absurd hd h]⟩
  have hprod_coeff (i j : Fin 4) (m : Fin 4 →₀ ℕ)
      (hdeg : monomialRadialDeg P₀ m + varWeight P₀ i + varWeight P₀ j = 2 * d₀) :
      (MvPolynomial.pderiv i f * conjMixed (MvPolynomial.pderiv j f)).coeff m =
        (MvPolynomial.pderiv i (faceFunction P₀ f) *
          conjMixed (MvPolynomial.pderiv j (faceFunction P₀ f))).coeff m := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hsum : monomialRadialDeg P₀ x.1 + monomialRadialDeg P₀ x.2 = monomialRadialDeg P₀ m := by
      rw [← monomialRadialDeg_add, Finset.mem_antidiagonal.mp hx]
    by_cases hc1 : (MvPolynomial.pderiv i f).coeff x.1 = 0
    · have hc1' : (MvPolynomial.pderiv i (faceFunction P₀ f)).coeff x.1 = 0 := by
        rw [faceFunction_eq_homogPart, pderiv_homogPart]; split_ifs <;> simp [hc1]
      simp [hc1, hc1']
    · by_cases hc2 : (conjMixed (MvPolynomial.pderiv j f)).coeff x.2 = 0
      · have hc2' : (conjMixed (MvPolynomial.pderiv j (faceFunction P₀ f))).coeff x.2 = 0 := by
          rw [faceFunction_eq_homogPart, pderiv_homogPart]; split_ifs
          · rw [← homogPart_conjMixed, coeff_homogPart]; split_ifs <;> simp [hc2]
          · simp
        simp [hc2, hc2']
      · have h1 := hle_pderiv i x.1 (MvPolynomial.mem_support_iff.mpr hc1)
        have h2 := hle_pderiv_conj j x.2 (MvPolynomial.mem_support_iff.mpr hc2)
        have hwi : varWeight P₀ i ≤ d₀ := by
          rw [MvPolynomial.coeff_pderiv] at hc1
          have := hf_le _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hc1))
          rw [monomialRadialDeg_add, monomialRadialDeg_single, one_mul] at this; omega
        have hwj : varWeight P₀ j ≤ d₀ := by
          have hne_p : MvPolynomial.pderiv j f ≠ 0 := conjMixed_eq_zero_iff.not.mp
            (MvPolynomial.support_nonempty.mp ⟨x.2, MvPolynomial.mem_support_iff.mpr hc2⟩)
          obtain ⟨y, hy⟩ := MvPolynomial.support_nonempty.mpr hne_p
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hy
          have := hf_le _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hy))
          rw [monomialRadialDeg_add, monomialRadialDeg_single, one_mul] at this; omega
        rw [(hterm_eq i x.1 hwi (by omega)).1, (hterm_eq j x.2 hwj (by omega)).2]
  refine ⟨hf_le, hf₀_eq, hf_coeff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm; rw [s2_def, pderivU_def, pderivUbar_def] at hm
    rcases mem_support_sub_or hm with h | h <;>
      [have := hprod_le 0 0 m h; have := hprod_le 1 1 m h] <;> (simp at this; omega)
  · intro m hm; rw [s3_def, pderivV_def, pderivVbar_def] at hm
    rcases mem_support_sub_or hm with h | h <;>
      [have := hprod_le 2 2 m h; have := hprod_le 3 3 m h] <;> (simp at this; omega)
  · intro m hm; rw [s1_def, pderivU_def, pderivUbar_def, pderivV_def, pderivVbar_def] at hm
    rcases mem_support_sub_or hm with h | h
    · have := hprod_le 0 3 m h; simp at this; omega
    · rw [mul_comm] at h; have := hprod_le 2 1 m h; simp at this; omega
  · intro m hm; rw [s2_def, pderivU_def, pderivUbar_def] at hm
    rcases mem_support_sub_or hm with h | h <;>
      [have := hprod_eq_f₀ 0 0 m h; have := hprod_eq_f₀ 1 1 m h] <;> (simp at this; omega)
  · intro m hm; rw [s3_def, pderivV_def, pderivVbar_def] at hm
    rcases mem_support_sub_or hm with h | h <;>
      [have := hprod_eq_f₀ 2 2 m h; have := hprod_eq_f₀ 3 3 m h] <;> (simp at this; omega)
  · intro m hm; rw [s1_def, pderivU_def, pderivUbar_def, pderivV_def, pderivVbar_def] at hm
    rcases mem_support_sub_or hm with h | h
    · have := hprod_eq_f₀ 0 3 m h; simp at this; omega
    · rw [mul_comm] at h; have := hprod_eq_f₀ 2 1 m h; simp at this; omega
  · intro m hdeg; rw [s2_def, s2_def, coeff_sub_eq, coeff_sub_eq, pderivU_def, pderivUbar_def,
      pderivU_def, pderivUbar_def, hprod_coeff 0 0 m (by simp; omega),
      hprod_coeff 1 1 m (by simp; omega)]
  · intro m hdeg; rw [s3_def, s3_def, coeff_sub_eq, coeff_sub_eq, pderivV_def, pderivVbar_def,
      pderivV_def, pderivVbar_def, hprod_coeff 2 2 m (by simp; omega),
      hprod_coeff 3 3 m (by simp; omega)]
  · intro m hdeg; rw [s1_def, s1_def, coeff_sub_eq, coeff_sub_eq, pderivU_def, pderivUbar_def,
      pderivV_def, pderivVbar_def, pderivU_def, pderivUbar_def, pderivV_def, pderivVbar_def,
      hprod_coeff 0 3 m (by simp; omega), mul_comm (conjMixed _), mul_comm (conjMixed _),
      hprod_coeff 2 1 m (by simp; omega)]

private theorem evalMixed_axis_eq_zero_of_homog {P₀ P : WeightVec} {g g₀ : MixedPolynomial}
    {d : ℕ} {z : C2} (isU : Bool)
    (hge : ∀ m ∈ g.support, d ≤ monomialRadialDeg P₀ m)
    (heq : ∀ m ∈ g₀.support, monomialRadialDeg P₀ m = d)
    (hc : ∀ m, monomialRadialDeg P₀ m = d → g.coeff m = g₀.coeff m)
    (hz : if isU then evalMixed (faceFunction P (restrictUZero g)) z = 0 ∨
        (P₀.slope < P.slope ∧ evalMixed (faceFunction P g) z = 0)
      else evalMixed (faceFunction P (restrictVZero g)) z = 0 ∨
        (P.slope < P₀.slope ∧ evalMixed (faceFunction P g) z = 0)) :
    evalMixed g₀ (if isU then mkC2 0 (z 1) else mkC2 (z 0) 0) = 0 := by
  cases isU <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz ⊢
  · rw [← evalMixed_restrictVZero g₀ z]
    by_cases hrv : restrictVZero g₀ = 0
    · simp [hrv]
    · obtain ⟨h1, h2⟩ := faceFunction_eq_restrictVZero_of_homog_le hge heq hc hrv
      rcases hz with ha | ⟨hlt, hb⟩ <;> [rwa [← h1]; rwa [← h2 hlt]]
  · rw [← evalMixed_restrictUZero g₀ z]
    by_cases hru : restrictUZero g₀ = 0
    · simp [hru]
    · obtain ⟨h1, h2⟩ := faceFunction_eq_restrictUZero_of_homog_le hge heq hc hru
      rcases hz with ha | ⟨hgt, hb⟩ <;> [rwa [← h1]; rwa [← h2 hgt]]

private theorem mem_singularSet_at_axis_of_extreme {f : MixedPolynomial} (hf : f ≠ 0)
    (P₀ P : WeightVec) {z : C2} (isU : Bool)
    (h : if isU then (evalMixed (faceFunction P (restrictUZero (s1 f))) z = 0 ∧
          evalMixed (faceFunction P (restrictUZero (s2 f))) z = 0 ∧
          evalMixed (faceFunction P (restrictUZero (s3 f))) z = 0) ∨
        (P₀.slope < P.slope ∧ evalMixed (faceFunction P (s1 f)) z = 0 ∧
          evalMixed (faceFunction P (s2 f)) z = 0 ∧ evalMixed (faceFunction P (s3 f)) z = 0)
      else (evalMixed (faceFunction P (restrictVZero (s1 f))) z = 0 ∧
          evalMixed (faceFunction P (restrictVZero (s2 f))) z = 0 ∧
          evalMixed (faceFunction P (restrictVZero (s3 f))) z = 0) ∨
        (P.slope < P₀.slope ∧ evalMixed (faceFunction P (s1 f)) z = 0 ∧
          evalMixed (faceFunction P (s2 f)) z = 0 ∧ evalMixed (faceFunction P (s3 f)) z = 0)) :
    (if isU then mkC2 0 (z 1) else mkC2 (z 0) 0) ∈ singularSet (faceFunction P₀ f) := by
  set d₀ := minRadialDegNat P₀ f
  obtain ⟨_, _, _, hs2_ge, hs3_ge, hs1_ge, hs2_eq, hs3_eq, hs1_eq, hs2_c, hs3_c, hs1_c⟩ :=
    homog_bounds_of_weight hf P₀
  have hstep {g g₀ : MixedPolynomial} {c : ℕ}
      (hge : ∀ m ∈ g.support, 2 * d₀ ≤ monomialRadialDeg P₀ m + c)
      (heq : ∀ m ∈ g₀.support, monomialRadialDeg P₀ m + c = 2 * d₀)
      (hc : ∀ m, monomialRadialDeg P₀ m + c = 2 * d₀ → g.coeff m = g₀.coeff m)
      (hz : if isU then evalMixed (faceFunction P (restrictUZero g)) z = 0 ∨
          (P₀.slope < P.slope ∧ evalMixed (faceFunction P g) z = 0)
        else evalMixed (faceFunction P (restrictVZero g)) z = 0 ∨
          (P.slope < P₀.slope ∧ evalMixed (faceFunction P g) z = 0)) :
      evalMixed g₀ (if isU then mkC2 0 (z 1) else mkC2 (z 0) 0) = 0 := by
    by_cases hg₀ : g₀ = 0
    · simp [hg₀]
    · obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hg₀
      have hle_c : c ≤ 2 * d₀ := by have := heq m₀ hm₀; omega
      exact evalMixed_axis_eq_zero_of_homog isU (d := 2 * d₀ - c)
        (fun m hm ↦ by have := hge m hm; omega) (fun m hm ↦ by have := heq m hm; omega)
        (fun m hm ↦ hc m (by omega)) hz
  rw [mem_singularSet_iff]
  refine ⟨hstep (c := P₀.p1 + P₀.p2) (fun m hm ↦ by have := hs1_ge m hm; omega)
      (fun m hm ↦ by have := hs1_eq m hm; omega) (fun m hm ↦ hs1_c m (by omega)) ?_,
    hstep hs2_ge hs2_eq hs2_c ?_, hstep hs3_ge hs3_eq hs3_c ?_⟩ <;>
    (cases isU <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢)
  · exact h.elim (fun x ↦ Or.inl x.1) (fun x ↦ Or.inr ⟨x.1, x.2.1⟩)
  · exact h.elim (fun x ↦ Or.inl x.1) (fun x ↦ Or.inr ⟨x.1, x.2.1⟩)
  · exact h.elim (fun x ↦ Or.inl x.2.1) (fun x ↦ Or.inr ⟨x.1, x.2.2.1⟩)
  · exact h.elim (fun x ↦ Or.inl x.2.1) (fun x ↦ Or.inr ⟨x.1, x.2.2.1⟩)
  · exact h.elim (fun x ↦ Or.inl x.2.2) (fun x ↦ Or.inr ⟨x.1, x.2.2.2⟩)
  · exact h.elim (fun x ↦ Or.inl x.2.2) (fun x ↦ Or.inr ⟨x.1, x.2.2.2⟩)

private theorem mem_zeroSet_at_axis_of_extreme {f : MixedPolynomial} (hf : f ≠ 0)
    (P₀ P : WeightVec) {z : C2} (isU : Bool)
    (h : if isU then evalMixed (faceFunction P (restrictUZero f)) z = 0 ∨
        (P₀.slope < P.slope ∧ evalMixed (faceFunction P f) z = 0)
      else evalMixed (faceFunction P (restrictVZero f)) z = 0 ∨
        (P.slope < P₀.slope ∧ evalMixed (faceFunction P f) z = 0)) :
    (if isU then mkC2 0 (z 1) else mkC2 (z 0) 0) ∈ zeroSet (faceFunction P₀ f) := by
  obtain ⟨hf_ge, hf_eq, hf_c, _⟩ := homog_bounds_of_weight hf P₀
  exact mem_zeroSet_iff.mpr (evalMixed_axis_eq_zero_of_homog isU hf_ge hf_eq hf_c h)

/-! ### Theorem 1.1: `(S)IND` implies `(S)PND` -/

/-- Every strongly inner Newton non-degenerate mixed polynomial is strongly partially Newton
non-degenerate. -/
theorem isSPND_of_isSIND {f : MixedPolynomial} (h : IsSIND f) : IsSPND f := by
  have hf : f ≠ 0 := h.ne_zero
  obtain ⟨h1, h2, hmid⟩ := isSIND_iff_effectiveWeights.mp h
  rw [isSPND_def]; intro P
  refine ⟨⟨Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzT, hs1, hs2, hs3⟩ ↦
        Set.eq_empty_iff_forall_notMem.mp h1 (mkC2 0 (z 1))
          ⟨mem_singularSet_at_axis_of_extreme hf (firstWeight f) P true (Or.inl ⟨hs1, hs2, hs3⟩),
            by simp [(mem_torusC2_iff.mp hzT).2]⟩,
      Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzT, hs1, hs2, hs3⟩ ↦
        Set.eq_empty_iff_forall_notMem.mp h2 (mkC2 (z 0) 0)
          ⟨mem_singularSet_at_axis_of_extreme hf (lastWeight f) P false (Or.inl ⟨hs1, hs2, hs3⟩),
            by simp [(mem_torusC2_iff.mp hzT).1]⟩⟩,
    Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzT, hs1, hs2, hs3⟩ ↦ ?_⟩
  by_cases hnil : oneFaceWeights f = []
  · let Q := mkWeightVec P.p1 (P.p2 + 1) P.hp1 (Nat.succ_pos _)
    have hlt : Q.slope < P.slope := by
      rw [WeightVec.slope_lt_iff]; simp only [Q, mkWeightVec_p1, mkWeightVec_p2]
      have hp1 := P.hp1; nlinarith
    have hsing := mem_singularSet_at_axis_of_extreme hf Q P true (Or.inr ⟨hlt, hs1, hs2, hs3⟩)
    rw [(faceFunction_eq_newtonPrincipalPart_of_oneFaceWeights_eq_nil hnil Q).1,
      ← (faceFunction_eq_newtonPrincipalPart_of_oneFaceWeights_eq_nil hnil (firstWeight f)).1]
      at hsing
    exact Set.eq_empty_iff_forall_notMem.mp h1 (mkC2 0 (z 1))
      ⟨hsing, by simp [(mem_torusC2_iff.mp hzT).2]⟩
  · by_cases hgt : (firstWeight f).slope < P.slope
    · exact Set.eq_empty_iff_forall_notMem.mp h1 (mkC2 0 (z 1))
        ⟨mem_singularSet_at_axis_of_extreme hf (firstWeight f) P true
          (Or.inr ⟨hgt, hs1, hs2, hs3⟩), by simp [(mem_torusC2_iff.mp hzT).2]⟩
    · by_cases hlt : P.slope < (lastWeight f).slope
      · exact Set.eq_empty_iff_forall_notMem.mp h2 (mkC2 (z 0) 0)
          ⟨mem_singularSet_at_axis_of_extreme hf (lastWeight f) P false
            (Or.inr ⟨hlt, hs1, hs2, hs3⟩), by simp [(mem_torusC2_iff.mp hzT).1]⟩
      · have hlo : (lastWeight f).slope ≤ P.slope := le_of_not_gt hlt
        have hhi : P.slope ≤ (firstWeight f).slope := le_of_not_gt hgt
        obtain ⟨hu, hv⟩ := pderiv_faceFunction_ne_zero_of_slope_between hnil hlo hhi
        exact Set.eq_empty_iff_forall_notMem.mp ((isFaceSND_def _).mp (hmid P hlo hhi)) z
          ⟨mem_singularSet_faceFunction_of_pderiv_ne_zero hu hv hs1 hs2 hs3, hzT⟩

/-- Every inner Newton non-degenerate mixed polynomial is partially Newton non-degenerate. -/
theorem isPND_of_isIND {f : MixedPolynomial} (h : IsIND f) : IsPND f := by
  have hf : f ≠ 0 := h.ne_zero
  obtain ⟨h1, h2, hmid⟩ := isIND_iff_effectiveWeights.mp h
  rw [isPND_def]; intro P
  refine ⟨⟨Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzT, hs1, hs2, hs3, hf0⟩ ↦
        Set.eq_empty_iff_forall_notMem.mp h1 (mkC2 0 (z 1))
          ⟨⟨mem_zeroSet_at_axis_of_extreme hf (firstWeight f) P true (Or.inl hf0),
            mem_singularSet_at_axis_of_extreme hf (firstWeight f) P true (Or.inl ⟨hs1, hs2, hs3⟩)⟩,
            by simp [(mem_torusC2_iff.mp hzT).2]⟩,
      Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzT, hs1, hs2, hs3, hf0⟩ ↦
        Set.eq_empty_iff_forall_notMem.mp h2 (mkC2 (z 0) 0)
          ⟨⟨mem_zeroSet_at_axis_of_extreme hf (lastWeight f) P false (Or.inl hf0),
            mem_singularSet_at_axis_of_extreme hf (lastWeight f) P false (Or.inl ⟨hs1, hs2, hs3⟩)⟩,
            by simp [(mem_torusC2_iff.mp hzT).1]⟩⟩,
    Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzT, hs1, hs2, hs3, hf0⟩ ↦ ?_⟩
  by_cases hnil : oneFaceWeights f = []
  · let Q := mkWeightVec P.p1 (P.p2 + 1) P.hp1 (Nat.succ_pos _)
    have hlt : Q.slope < P.slope := by
      rw [WeightVec.slope_lt_iff]; simp only [Q, mkWeightVec_p1, mkWeightVec_p2]
      have hp1 := P.hp1; nlinarith
    have hsing := mem_singularSet_at_axis_of_extreme hf Q P true (Or.inr ⟨hlt, hs1, hs2, hs3⟩)
    have hzero := mem_zeroSet_at_axis_of_extreme hf Q P true (Or.inr ⟨hlt, hf0⟩)
    have hff : faceFunction Q f = faceFunction (firstWeight f) f := by
      rw [(faceFunction_eq_newtonPrincipalPart_of_oneFaceWeights_eq_nil hnil Q).1,
        (faceFunction_eq_newtonPrincipalPart_of_oneFaceWeights_eq_nil hnil (firstWeight f)).1]
    rw [hff] at hsing hzero
    exact Set.eq_empty_iff_forall_notMem.mp h1 (mkC2 0 (z 1))
      ⟨⟨hzero, hsing⟩, by simp [(mem_torusC2_iff.mp hzT).2]⟩
  · by_cases hgt : (firstWeight f).slope < P.slope
    · exact Set.eq_empty_iff_forall_notMem.mp h1 (mkC2 0 (z 1))
        ⟨⟨mem_zeroSet_at_axis_of_extreme hf (firstWeight f) P true (Or.inr ⟨hgt, hf0⟩),
          mem_singularSet_at_axis_of_extreme hf (firstWeight f) P true
            (Or.inr ⟨hgt, hs1, hs2, hs3⟩)⟩, by simp [(mem_torusC2_iff.mp hzT).2]⟩
    · by_cases hlt : P.slope < (lastWeight f).slope
      · exact Set.eq_empty_iff_forall_notMem.mp h2 (mkC2 (z 0) 0)
          ⟨⟨mem_zeroSet_at_axis_of_extreme hf (lastWeight f) P false (Or.inr ⟨hlt, hf0⟩),
            mem_singularSet_at_axis_of_extreme hf (lastWeight f) P false
              (Or.inr ⟨hlt, hs1, hs2, hs3⟩)⟩, by simp [(mem_torusC2_iff.mp hzT).1]⟩
      · have hlo : (lastWeight f).slope ≤ P.slope := le_of_not_gt hlt
        have hhi : P.slope ≤ (firstWeight f).slope := le_of_not_gt hgt
        obtain ⟨hu, hv⟩ := pderiv_faceFunction_ne_zero_of_slope_between hnil hlo hhi
        exact Set.eq_empty_iff_forall_notMem.mp ((isFaceND_def _).mp (hmid P hlo hhi)) z
          ⟨⟨mem_zeroSet_iff.mpr hf0,
            mem_singularSet_faceFunction_of_pderiv_ne_zero hu hv hs1 hs2 hs3⟩, hzT⟩

/-! ### Lemma 3.4: Semiholomorphic face-system simplifications and Erratum 1 counterexample -/

/-- If `f` is $u$-semiholomorphic, then for every weight vector `P` and point `z`, the face system
`(s1 f)_P(z) = (s2 f)_P(z) = (s3 f)_P(z) = 0` is equivalent to `(f_u)_P(z) = (s3 f)_P(z) = 0`. -/
theorem s1_s2_s3_face_eq_zero_iff_of_isUSemiholomorphic {f : MixedPolynomial}
    (hf : IsUSemiholomorphic f) (P : WeightVec) (z : C2) :
    (evalMixed (faceFunction P (s1 f)) z = 0 ∧
        evalMixed (faceFunction P (s2 f)) z = 0 ∧
        evalMixed (faceFunction P (s3 f)) z = 0) ↔
      (evalMixed (faceFunction P (pderivU f)) z = 0 ∧
        evalMixed (faceFunction P (s3 f)) z = 0) := by
  have hubar : pderivUbar f = 0 := (isUSemiholomorphic_def f).mp hf
  have hs1 : faceFunction P (s1 f) =
      faceFunction P (pderivU f) * conjMixed (faceFunction P (pderivVbar f)) := by
    rw [s1_def, hubar, conjMixed_zero, zero_mul, sub_zero, faceFunction_mul, faceFunction_conjMixed]
  have hs2 : faceFunction P (s2 f) =
      faceFunction P (pderivU f) * conjMixed (faceFunction P (pderivU f)) := by
    rw [s2_def, hubar, conjMixed_zero, mul_zero, sub_zero, faceFunction_mul, faceFunction_conjMixed]
  rw [hs1, hs2, evalMixed_mul, evalMixed_mul, evalMixed_conjMixed, evalMixed_conjMixed]
  simp only [mul_eq_zero, map_eq_zero, or_self]
  exact ⟨fun ⟨_, hu, hs3⟩ ↦ ⟨hu, hs3⟩, fun ⟨hu, hs3⟩ ↦ ⟨Or.inl hu, hu, hs3⟩⟩

/-- Repaired Lemma 3.4(i): if `f_P` is $u$-semiholomorphic, depends nontrivially on $u$
(`(f_P)_u ≠ 0`), and satisfies the strict radial-degree inequality
`d(P; (f_u)_P) + d(P; (f_{vbar})_P) ≠ d(P; (f_v)_P) + d(P; (f_{ubar})_P)`, then
`(s1 f)_P(z) = (s2 f)_P(z) = (s3 f)_P(z) = 0` is equivalent to `(f_P)_u(z) = (s3 f)_P(z) = 0`. -/
theorem s1_s2_s3_face_eq_zero_iff_of_face_isUSemiholomorphic {f : MixedPolynomial}
    {P : WeightVec} (hsemi : IsUSemiholomorphic (faceFunction P f))
    (hpu : pderivU (faceFunction P f) ≠ 0)
    (hdeg : minRadialDeg P (faceFunction P (pderivU f)) +
        minRadialDeg P (faceFunction P (pderivVbar f)) ≠
      minRadialDeg P (faceFunction P (pderivV f)) +
        minRadialDeg P (faceFunction P (pderivUbar f)))
    (z : C2) :
    (evalMixed (faceFunction P (s1 f)) z = 0 ∧
        evalMixed (faceFunction P (s2 f)) z = 0 ∧
        evalMixed (faceFunction P (s3 f)) z = 0) ↔
      (evalMixed (pderivU (faceFunction P f)) z = 0 ∧
        evalMixed (faceFunction P (s3 f)) z = 0) := by
  have hf : f ≠ 0 := by rintro rfl; simp at hpu
  have hubar0 : MvPolynomial.pderiv 1 (faceFunction P f) = 0 := by
    simpa [pderivUbar_def] using (isUSemiholomorphic_def _).mp hsemi
  have hpu0 : MvPolynomial.pderiv 0 (faceFunction P f) ≠ 0 := by rwa [← pderivU_def]
  have hlt_u : minRadialDeg P (pderivU f) < minRadialDeg P (pderivUbar f) := by
    simpa [pderivU_def, pderivUbar_def] using
      pderiv_deg_lt_of_eq_zero_ne_zero (i := 0) (j := 1) hf (by simp) hpu0 hubar0
  have hcomm_u : pderivU (faceFunction P f) = faceFunction P (pderivU f) := by
    simpa [pderivU_def] using pderiv_faceFunction_eq_of_ne_zero (i := 0) hpu0
  have hs2 : faceFunction P (s2 f) =
      faceFunction P (pderivU f) * conjMixed (faceFunction P (pderivU f)) := by
    rw [s2_def]; exact faceFunction_normSq_sub_of_lt hlt_u
  have hs2_iff : evalMixed (faceFunction P (s2 f)) z = 0 ↔
      evalMixed (pderivU (faceFunction P f)) z = 0 := by
    rw [hs2, ← hcomm_u, evalMixed_mul, evalMixed_conjMixed, mul_eq_zero, map_eq_zero, or_self]
  simp only [minRadialDeg_faceFunction] at hdeg
  rw [add_comm (minRadialDeg P (pderivV f))] at hdeg
  rcases lt_or_gt_of_ne hdeg with hlt1 | hgt1
  · have hs1 := faceFunction_s1_of_lt hlt1
    rw [hs1, ← hcomm_u, hs2_iff, evalMixed_mul, mul_eq_zero]
    exact ⟨fun ⟨_, hu, hs3⟩ ↦ ⟨hu, hs3⟩, fun ⟨hu, hs3⟩ ↦ ⟨Or.inl hu, hu, hs3⟩⟩
  · have hs1 := faceFunction_s1_of_gt hgt1
    have hlt_v : minRadialDeg P (pderivV f) < minRadialDeg P (pderivVbar f) :=
      withTop_lt_of_add_lt_add_right hgt1 hlt_u.le (ne_top_of_lt hlt_u)
    have hs3 : faceFunction P (s3 f) =
        faceFunction P (pderivV f) * conjMixed (faceFunction P (pderivV f)) := by
      rw [s3_def]; exact faceFunction_normSq_sub_of_lt hlt_v
    rw [hs1, hs2_iff, hs3, evalMixed_neg, neg_eq_zero, evalMixed_mul, evalMixed_mul,
      evalMixed_conjMixed, evalMixed_conjMixed, mul_eq_zero, mul_eq_zero, map_eq_zero, map_eq_zero,
      or_self]
    exact ⟨fun ⟨_, hu, hv⟩ ↦ ⟨hu, hv⟩, fun ⟨hu, hv⟩ ↦ ⟨Or.inr hv, hu, hv⟩⟩

/-- Counterexample polynomial $f(u, \bar{u}, v, \bar{v}) = v^2 + \bar{v}^2 + \bar{u} v^2 + u^2 v$
demonstrating that Lemma 3.4(i) requires the omitted hypothesis $(f_P)_u \neq 0$. -/
noncomputable def errataLemma34Poly : MixedPolynomial :=
  varV ^ 2 + varVbar ^ 2 + varUbar * varV ^ 2 + varU ^ 2 * varV

theorem errataLemma34Poly_def :
    errataLemma34Poly = varV ^ 2 + varVbar ^ 2 + varUbar * varV ^ 2 + varU ^ 2 * varV := by rfl

private theorem faceFunction_eq_of_homog_tail {P : WeightVec} {g g₀ tail : MixedPolynomial} {d : ℕ}
    (heq : g = g₀ + tail) (hne : g₀ ≠ 0)
    (h0 : ∀ m ∈ g₀.support, monomialRadialDeg P m = d)
    (ht : ∀ m ∈ tail.support, d < monomialRadialDeg P m) :
    faceFunction P g = g₀ ∧ minRadialDeg P g = (d : WithTop ℕ) := by
  have hca (a b : MixedPolynomial) (m : Fin 4 →₀ ℕ) : (a + b).coeff m = a.coeff m + b.coeff m := by
    simp
  have hmin : minRadialDegNat P g = d := by
    obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hne
    have hm₀_g : m₀ ∈ g.support := by
      rw [MvPolynomial.mem_support_iff, heq, hca]
      have ht0 : tail.coeff m₀ = 0 := by
        by_contra htc
        have := ht m₀ (MvPolynomial.mem_support_iff.mpr htc); have := h0 m₀ hm₀; omega
      simpa [ht0] using MvPolynomial.mem_support_iff.mp hm₀
    apply le_antisymm
    · have hle := minRadialDegNat_le_of_mem_radialSupport (P := P)
        (mem_radialSupport_iff.mpr ⟨m₀, hm₀_g, rfl⟩)
      rwa [← monomialRadialDeg_def, h0 m₀ hm₀] at hle
    · obtain ⟨w, hw, hweq⟩ := exists_mem_radialSupport_eq_minRadialDegNat
        (MvPolynomial.support_nonempty.mp ⟨m₀, hm₀_g⟩) (P := P)
      obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw
      rw [heq] at hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
      · rw [← hweq, ← monomialRadialDeg_def, h0 m h]
      · have := ht m h; rw [← hweq, ← monomialRadialDeg_def]; omega
  have hg_ne : g ≠ 0 := by
    intro hzero; obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hne
    have hct : tail.coeff m₀ = 0 := by
      by_contra htc; have := ht m₀ (MvPolynomial.mem_support_iff.mpr htc); have := h0 m₀ hm₀; omega
    have := congrArg (fun p : MixedPolynomial ↦ p.coeff m₀) (hzero.symm.trans heq)
    rw [hca, hct, add_zero] at this
    exact MvPolynomial.mem_support_iff.mp hm₀ (by simpa using this.symm)
  refine ⟨?_, by rw [minRadialDeg_of_ne_zero hg_ne, hmin]⟩
  ext m; rw [coeff_faceFunction, hmin, heq, hca]
  by_cases hd : monomialRadialDeg P m = d
  · have ht0 : tail.coeff m = 0 := by
      by_contra htc; have := ht m (MvPolynomial.mem_support_iff.mpr htc); omega
    simp [hd, ht0]
  · have hg0 : g₀.coeff m = 0 := by
      by_contra hgc; exact hd (h0 m (MvPolynomial.mem_support_iff.mpr hgc))
    simp [hd, hg0]

private theorem eval_ne_zero_imp_ne_zero {g : MixedPolynomial} {z : C2}
    (h : evalMixed g z ≠ 0) : g ≠ 0 := fun hg ↦ h (by simp [hg])

/-- Erratum 1 counterexample: for $f = v^2 + \bar{v}^2 + \bar{u} v^2 + u^2 v$, weight
$P = (2, 1)$, and $z = (i, 1) \in (\mathbb{C}^*)^2$, all standing and printed hypotheses of
Lemma 3.4(i) hold (`f(0) = 0`, `0 ∈ Σ_f`, `f_P` is $u$-semiholomorphic, and the radial-degree
inequality holds with $4 \neq 3$), yet `(f_P)_u(z) = (s_{3,f})_P(z) = 0` while
`(s_{1,f})_P(z) \neq 0` and `(s_{2,f})_P(z) \neq 0`. -/
theorem counterexample_lemma_3_4_i_unguarded :
    let f := errataLemma34Poly
    let P := mkWeightVec 2 1
    let z := mkC2 Complex.I 1
    evalMixed f 0 = 0 ∧ (0 : C2) ∈ singularSet f ∧ z ∈ torusC2 ∧
      IsUSemiholomorphic (faceFunction P f) ∧
      minRadialDeg P (faceFunction P (pderivU f)) +
          minRadialDeg P (faceFunction P (pderivVbar f)) ≠
        minRadialDeg P (faceFunction P (pderivV f)) +
          minRadialDeg P (faceFunction P (pderivUbar f)) ∧
      (evalMixed (pderivU (faceFunction P f)) z = 0 ∧
        evalMixed (faceFunction P (s3 f)) z = 0) ∧
      evalMixed (faceFunction P (s1 f)) z ≠ 0 ∧
      evalMixed (faceFunction P (s2 f)) z ≠ 0 := by
  set f := errataLemma34Poly; set P := mkWeightVec 2 1; set z := mkC2 Complex.I 1
  have hvar (i : Fin 4) (m : Fin 4 →₀ ℕ) (hm : m ∈ (MvPolynomial.X i : MixedPolynomial).support) :
      monomialRadialDeg P m = varWeight P i := by
    rw [show (MvPolynomial.X i : MixedPolynomial) = MvPolynomial.monomial (Finsupp.single i 1) 1 by
      rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial],
      MvPolynomial.support_monomial] at hm
    simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hm
    rw [hm, monomialRadialDeg_single, one_mul]
  have hmul {a b : MixedPolynomial} {da db : ℕ}
      (ha : ∀ m ∈ a.support, monomialRadialDeg P m = da)
      (hb : ∀ m ∈ b.support, monomialRadialDeg P m = db) :
      ∀ m ∈ (a * b).support, monomialRadialDeg P m = da + db := fun m hm ↦ by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [← Finset.mem_antidiagonal.mp hx, monomialRadialDeg_add,
      ha x.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)),
      hb x.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))]
  have hC (c : ℂ) {a : MixedPolynomial} {d : ℕ} (ha : ∀ m ∈ a.support, monomialRadialDeg P m = d) :
      ∀ m ∈ (MvPolynomial.C c * a).support, monomialRadialDeg P m = d := fun m hm ↦ by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
    exact ha m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm))
  have hCgt (c : ℂ) {a : MixedPolynomial} {d : ℕ}
      (ha : ∀ m ∈ a.support, d < monomialRadialDeg P m) :
      ∀ m ∈ (MvPolynomial.C c * a).support, d < monomialRadialDeg P m := fun m hm ↦ by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
    exact ha m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm))
  have hadd {a b : MixedPolynomial} {d : ℕ} (ha : ∀ m ∈ a.support, monomialRadialDeg P m = d)
      (hb : ∀ m ∈ b.support, monomialRadialDeg P m = d) :
      ∀ m ∈ (a + b).support, monomialRadialDeg P m = d := fun m hm ↦
    (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (ha m) (hb m)
  have hgt {a b : MixedPolynomial} {d : ℕ} (ha : ∀ m ∈ a.support, d < monomialRadialDeg P m)
      (hb : ∀ m ∈ b.support, d < monomialRadialDeg P m) :
      ∀ m ∈ (a + b).support, d < monomialRadialDeg P m := fun m hm ↦
    (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (ha m) (hb m)
  have hdu : ∀ m ∈ varU.support, monomialRadialDeg P m = 2 := by simpa [varU_def, P] using hvar 0
  have hdub : ∀ m ∈ varUbar.support, monomialRadialDeg P m = 2 := by
    simpa [varUbar_def, P] using hvar 1
  have hdv : ∀ m ∈ varV.support, monomialRadialDeg P m = 1 := by simpa [varV_def, P] using hvar 2
  have hdvb : ∀ m ∈ varVbar.support, monomialRadialDeg P m = 1 := by
    simpa [varVbar_def, P] using hvar 3
  have hdv2 : ∀ m ∈ (varV ^ 2).support, monomialRadialDeg P m = 2 := by
    simpa [sq] using hmul hdv hdv
  have hdvb2 : ∀ m ∈ (varVbar ^ 2).support, monomialRadialDeg P m = 2 := by
    simpa [sq] using hmul hdvb hdvb
  have hdu2 : ∀ m ∈ (varU ^ 2).support, monomialRadialDeg P m = 4 := by
    simpa [sq] using hmul hdu hdu
  have hdub2 : ∀ m ∈ (varUbar ^ 2).support, monomialRadialDeg P m = 4 := by
    simpa [sq] using hmul hdub hdub
  have hpU : pderivU f = MvPolynomial.C 2 * (varU * varV) := by
    apply evalMixed_injective; funext w; simp [f, errataLemma34Poly_def, sq]; ring
  have hpUb : pderivUbar f = varV ^ 2 := by
    apply evalMixed_injective; funext w; simp [f, errataLemma34Poly_def, sq]
  have hpV : pderivV f = MvPolynomial.C 2 * varV +
      (MvPolynomial.C 2 * (varUbar * varV) + varU ^ 2) := by
    apply evalMixed_injective; funext w; simp [f, errataLemma34Poly_def, sq]; ring
  have hpVb : pderivVbar f = MvPolynomial.C 2 * varVbar := by
    apply evalMixed_injective; funext w; simp [f, errataLemma34Poly_def, sq]; ring
  have hff_f : faceFunction P f = varV ^ 2 + varVbar ^ 2 :=
    (faceFunction_eq_of_homog_tail (d := 2)
      (show f = (varV ^ 2 + varVbar ^ 2) + (varUbar * varV ^ 2 + varU ^ 2 * varV) by
        simp [f, errataLemma34Poly_def, add_assoc])
      (eval_ne_zero_imp_ne_zero (z := mkC2 0 1) (by simp)) (hadd hdv2 hdvb2)
      (hgt (fun m hm ↦ by have := hmul hdub hdv2 m hm; omega)
        (fun m hm ↦ by have := hmul hdu2 hdv m hm; omega))).1
  have hdeg_pU : minRadialDeg P (pderivU f) = (3 : WithTop ℕ) :=
    (faceFunction_eq_of_homog_tail (d := 3) (by rw [hpU, add_zero])
      (eval_ne_zero_imp_ne_zero (z := mkC2 1 1) (by simp)) (hC 2 (hmul hdu hdv)) (by simp)).2
  have hff_pUb : faceFunction P (pderivUbar f) = varV ^ 2 ∧
      minRadialDeg P (pderivUbar f) = (2 : WithTop ℕ) :=
    faceFunction_eq_of_homog_tail (d := 2) (by rw [hpUb, add_zero])
      (eval_ne_zero_imp_ne_zero (z := mkC2 0 1) (by simp)) hdv2 (by simp)
  have hff_pV : faceFunction P (pderivV f) = MvPolynomial.C 2 * varV ∧
      minRadialDeg P (pderivV f) = (1 : WithTop ℕ) :=
    faceFunction_eq_of_homog_tail (d := 1) hpV
      (eval_ne_zero_imp_ne_zero (z := mkC2 0 1) (by simp)) (hC 2 hdv)
      (hgt (fun m hm ↦ by have := hC 2 (hmul hdub hdv) m hm; omega)
        (fun m hm ↦ by have := hdu2 m hm; omega))
  have hdeg_pVb : minRadialDeg P (pderivVbar f) = (1 : WithTop ℕ) :=
    (faceFunction_eq_of_homog_tail (d := 1) (by rw [hpVb, add_zero])
      (eval_ne_zero_imp_ne_zero (z := mkC2 0 1) (by simp)) (hC 2 hdvb) (by simp)).2
  have hff_s1 : faceFunction P (s1 f) = -(conjMixed (varV ^ 2) * (MvPolynomial.C 2 * varV)) := by
    rw [faceFunction_s1_of_gt (by rw [hff_pUb.2, hff_pV.2, hdeg_pU, hdeg_pVb]; decide),
      hff_pUb.1, hff_pV.1]
  have hff_s2 : faceFunction P (s2 f) = -(varV ^ 2 * conjMixed (varV ^ 2)) := by
    rw [s2_def, faceFunction_normSq_sub_of_gt (by rw [hff_pUb.2, hdeg_pU]; decide), hff_pUb.1]
  set s3Main : MixedPolynomial :=
    MvPolynomial.C 4 * (varUbar * varV * varVbar + varU * varV * varVbar)
  set s3Tail : MixedPolynomial := MvPolynomial.C 4 * (varU * varUbar * varV * varVbar) +
    MvPolynomial.C 2 * (varU ^ 2 * varVbar + varUbar ^ 2 * varV +
      varU ^ 2 * varU * varVbar + varUbar ^ 2 * varUbar * varV) + varU ^ 2 * varUbar ^ 2
  have hs3_eq : s3 f = s3Main + s3Tail := by
    have hc2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
    apply evalMixed_injective; funext w; rw [s3_def, hpV, hpVb]
    simp [s3Main, s3Tail, evalMixed_def, hc2]; ring
  have hff_s3 : faceFunction P (s3 f) = s3Main :=
    (faceFunction_eq_of_homog_tail (d := 4) hs3_eq
      (eval_ne_zero_imp_ne_zero (z := mkC2 1 1) (by simp [s3Main]))
      (hC 4 (hadd (hmul (hmul hdub hdv) hdvb) (hmul (hmul hdu hdv) hdvb)))
      (hgt (hgt (fun m hm ↦ by have := hC 4 (hmul (hmul (hmul hdu hdub) hdv) hdvb) m hm; omega)
          (hCgt 2 (hgt (hgt (hgt (fun m hm ↦ by have := hmul hdu2 hdvb m hm; omega)
              (fun m hm ↦ by have := hmul hdub2 hdv m hm; omega))
              (fun m hm ↦ by have := hmul (hmul hdu2 hdu) hdvb m hm; omega))
              (fun m hm ↦ by have := hmul (hmul hdub2 hdub) hdv m hm; omega))))
        (fun m hm ↦ by have := hmul hdu2 hdub2 m hm; omega))).1
  refine ⟨by simp [f, errataLemma34Poly_def], ?_,
    mkC2_mem_torusC2_iff.mpr ⟨Complex.I_ne_zero, one_ne_zero⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [mem_singularSet_iff_norm_sq, hpU, hpUb, hpV, hpVb]; simp
  · rw [isUSemiholomorphic_def, hff_f]; simp [sq]
  · simp only [minRadialDeg_faceFunction, hdeg_pU, hdeg_pVb, hff_pV.2, hff_pUb.2]; decide
  · rw [hff_f]; simp [sq]
  · rw [hff_s3]; simp [s3Main, z]
  · rw [hff_s1]; simp [z]
  · rw [hff_s2]; simp [z]

/-! ### Theorem 1.2: `(S)PND` implies `(Weakly) Isolated Singularity` -/

private theorem continuousAt_mkC2 {u v : ℝ → ℂ} (hu : ContinuousAt u 0) (hv : ContinuousAt v 0) :
    ContinuousAt (fun τ : ℝ ↦ mkC2 (u τ) (v τ)) 0 := by
  have hpi : ContinuousAt (fun τ : ℝ ↦ ![u τ, v τ]) 0 := by
    rw [continuousAt_pi]; intro i; fin_cases i <;> simpa
  exact (((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).continuousAt).comp hpi).congr
    (Filter.Eventually.of_forall fun τ ↦ (mkC2_def (u τ) (v τ)).symm)

private theorem tendsto_finset_sum_zero_C {ι : Type*} (s : Finset ι) {l : Filter ℝ}
    (F : ι → ℝ → ℂ) (hF : ∀ i ∈ s, Tendsto (F i) l (𝓝 0)) :
    Tendsto (fun τ ↦ ∑ i ∈ s, F i τ) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hF a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private theorem evalMixed_curve_leading_zero {g : MixedPolynomial} {P : WeightVec}
    {u v : ℝ → ℂ} (hu : ContinuousAt u 0) (hv : ContinuousAt v 0)
    (heq_zero : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      evalMixed g (mkC2 ((τ : ℂ) ^ P.p1 * u τ) ((τ : ℂ) ^ P.p2 * v τ)) = 0) :
    evalMixed (faceFunction P g) (mkC2 (u 0) (v 0)) = 0 := by
  by_cases hg : g = 0
  · simp [hg]
  set d := minRadialDegNat P g; set D := g.support.image (monomialRadialDeg P)
  have hquot : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      evalMixed (faceFunction P g) (mkC2 (u τ) (v τ)) +
        ∑ k ∈ D.erase d,
          (τ : ℂ) ^ (k - d) * evalMixed (homogPart P k g) (mkC2 (u τ) (v τ)) = 0 := by
    filter_upwards [heq_zero, self_mem_nhdsWithin] with τ hτ (hτ_pos : 0 < τ)
    have hτc : (τ : ℂ) ^ d ≠ 0 := pow_ne_zero d (Complex.ofReal_ne_zero.mpr hτ_pos.ne')
    have hsum_eq : evalMixed g (mkC2 ((τ : ℂ) ^ P.p1 * u τ) ((τ : ℂ) ^ P.p2 * v τ)) =
        ∑ k ∈ D, (τ : ℂ) ^ k * evalMixed (homogPart P k g) (mkC2 (u τ) (v τ)) := by
      conv_lhs => rw [← sum_homogPart_eq_self P g]
      rw [evalMixed_sum]
      exact Finset.sum_congr rfl fun k _ ↦ evalMixed_homogPart_scale P k g τ (u τ) (v τ)
    have hd_mem : d ∈ D := by
      obtain ⟨w, hw, heq⟩ := exists_mem_radialSupport_eq_minRadialDegNat hg (P := P)
      obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw
      exact Finset.mem_image.mpr ⟨m, hm, by rw [monomialRadialDeg_def, heq]⟩
    rw [hsum_eq, ← Finset.add_sum_erase _ _ hd_mem, ← faceFunction_eq_homogPart] at hτ
    have hfactor : (τ : ℂ) ^ d * (evalMixed (faceFunction P g) (mkC2 (u τ) (v τ)) +
        ∑ k ∈ D.erase d, (τ : ℂ) ^ (k - d) *
          evalMixed (homogPart P k g) (mkC2 (u τ) (v τ))) = 0 := by
      rw [mul_add, Finset.mul_sum]; convert hτ using 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hk).2
      have hle_k : d ≤ monomialRadialDeg P m := by
        simpa [monomialRadialDeg_def] using minRadialDegNat_le_of_mem_radialSupport (P := P)
          (mem_radialSupport_iff.mpr ⟨m, hm, rfl⟩)
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle_k]
    exact (mul_eq_zero.mp hfactor).resolve_left hτc
  have hmk_cont := continuousAt_mkC2 hu hv
  have hlim_face : Tendsto (fun τ : ℝ ↦ evalMixed (faceFunction P g) (mkC2 (u τ) (v τ)))
      (𝓝[>] 0) (𝓝 (evalMixed (faceFunction P g) (mkC2 (u 0) (v 0)))) :=
    (((continuous_evalMixed _).continuousAt.comp hmk_cont).tendsto).mono_left nhdsWithin_le_nhds
  have hlim_tail : Tendsto (fun τ : ℝ ↦
      ∑ k ∈ D.erase d, (τ : ℂ) ^ (k - d) * evalMixed (homogPart P k g) (mkC2 (u τ) (v τ)))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_finset_sum_zero_C _ _ fun k hk ↦ ?_
    obtain ⟨hne_k, hkD⟩ := Finset.mem_erase.mp hk; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hkD
    have hle_k : d ≤ monomialRadialDeg P m := by
      simpa [monomialRadialDeg_def] using minRadialDegNat_le_of_mem_radialSupport (P := P)
        (mem_radialSupport_iff.mpr ⟨m, hm, rfl⟩)
    have h1 : Tendsto (fun τ : ℝ ↦ (τ : ℂ) ^ (monomialRadialDeg P m - d)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun τ : ℝ ↦ (τ : ℂ) ^ (monomialRadialDeg P m - d)) := by continuity
      simpa [zero_pow (by omega : monomialRadialDeg P m - d ≠ 0)] using
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun τ : ℝ ↦ evalMixed (homogPart P (monomialRadialDeg P m) g)
        (mkC2 (u τ) (v τ))) (𝓝[>] 0)
        (𝓝 (evalMixed (homogPart P (monomialRadialDeg P m) g) (mkC2 (u 0) (v 0)))) :=
      (((continuous_evalMixed _).continuousAt.comp hmk_cont).tendsto).mono_left nhdsWithin_le_nhds
    simpa using h1.mul h2
  have hlim_sum := hlim_face.add hlim_tail; rw [add_zero] at hlim_sum
  exact tendsto_nhds_unique hlim_sum (tendsto_const_nhds.congr' (hquot.mono fun _ h ↦ h.symm))

private theorem analyticAt_factor_pow_pos {u : ℝ → ℂ} (hu_an : AnalyticAt ℝ u 0)
    (hu0 : u 0 = 0) (hne : ¬ ∀ᶠ τ : ℝ in 𝓝 0, u τ = 0) :
    ∃ (p : ℕ) (u₁ : ℝ → ℂ), 0 < p ∧ ContinuousAt u₁ 0 ∧ u₁ 0 ≠ 0 ∧
      ∀ᶠ τ : ℝ in 𝓝 0, u τ = (τ : ℂ) ^ p * u₁ τ := by
  obtain ⟨p, u₁, hu₁_an, hu₁0, hev⟩ :=
    (AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff hu_an).mpr hne
  have hp_pos : 0 < p := by
    by_contra hp0; have hpz : p = 0 := by omega
    have h0 := hev.self_of_nhds; simp [hpz, hu0] at h0; exact hu₁0 h0.symm
  exact ⟨p, u₁, hp_pos, hu₁_an.continuousAt, hu₁0,
    hev.mono fun τ hτ ↦ by simpa [Complex.real_smul] using hτ⟩

private theorem complexToRealPi_image_eq_c2RealCoordEquiv (S : Set C2) :
    (fun z : C2 ↦ TauCeti.complexToRealPi (Fin 2) z) '' S = c2RealCoordEquiv '' S := by
  ext a; constructor <;> rintro ⟨z, hz, rfl⟩ <;> refine ⟨z, hz, ?_⟩ <;>
    (ext k; dsimp only; rw [c2RealCoordEquiv_apply, TauCeti.complexToRealPi_apply])

/-- Shared real-analytic curve-selection extraction for Theorem 1.2: given a semialgebraic subset
`S ⊆ C2` accumulating at `0`, extracts a weight vector `P` and a torus point `z ∈ torusC2` at which
every mixed polynomial vanishing on `S` has vanishing face function (either restricted to an axis
or on the full torus). -/
private theorem exists_weight_torus_zero_of_closure_diff {S : Set C2}
    (hS : TauCeti.IsSemialgebraic (c2RealCoordEquiv '' S))
    (hclo : (0 : C2) ∈ closure (S \ {(0 : C2)})) :
    ∃ (P : WeightVec) (z : C2), z ∈ torusC2 ∧
      ((∀ g : MixedPolynomial, (∀ w ∈ S, evalMixed g w = 0) →
          evalMixed (faceFunction P (restrictUZero g)) z = 0) ∨
        (∀ g : MixedPolynomial, (∀ w ∈ S, evalMixed g w = 0) →
          evalMixed (faceFunction P (restrictVZero g)) z = 0) ∨
        (∀ g : MixedPolynomial, (∀ w ∈ S, evalMixed g w = 0) →
          evalMixed (faceFunction P g) z = 0)) := by
  have hsemi : TauCeti.IsSemialgebraic
      ((fun z : C2 ↦ TauCeti.complexToRealPi (Fin 2) z) '' S) := by
    rwa [complexToRealPi_image_eq_c2RealCoordEquiv]
  obtain ⟨c, _, hc_coord, hc0, hc_mem⟩ :=
    RealAlgebraic.exists_analyticOnNhd_Icc_curve_selection_complexEuclidean_diff hsemi hclo
  have hu_an : AnalyticAt ℝ (fun τ ↦ c τ 0) 0 := hc_coord 0 0 ⟨le_rfl, zero_le_one⟩
  have hv_an : AnalyticAt ℝ (fun τ ↦ c τ 1) 0 := hc_coord 1 0 ⟨le_rfl, zero_le_one⟩
  have hu0 : c 0 0 = 0 := by simp [hc0]
  have hv0 : c 0 1 = 0 := by simp [hc0]
  have hev_mem : ∀ᶠ τ : ℝ in 𝓝[>] 0, c τ ∈ S ∧ c τ ≠ 0 := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with τ hτ; exact hc_mem τ hτ
  by_cases hu_zero : ∀ᶠ τ : ℝ in 𝓝 0, c τ 0 = 0
  · by_cases hv_zero : ∀ᶠ τ : ℝ in 𝓝 0, c τ 1 = 0
    · have hcontra : ∀ᶠ τ : ℝ in 𝓝[>] 0, False := by
        filter_upwards [hev_mem, hu_zero.filter_mono nhdsWithin_le_nhds,
          hv_zero.filter_mono nhdsWithin_le_nhds] with τ ⟨_, hne⟩ h0 h1
        exact hne (ext_C2 (by simpa using h0) (by simpa using h1))
      exact absurd (Filter.eventually_false_iff_eq_bot.mp hcontra)
        (Filter.NeBot.ne (inferInstance : (𝓝[>] (0 : ℝ)).NeBot))
    · obtain ⟨p2, v₁, hp2, hv₁_cont, hv₁0, hv_eq⟩ := analyticAt_factor_pow_pos hv_an hv0 hv_zero
      let P := mkWeightVec 1 p2 Nat.one_pos hp2
      refine ⟨P, mkC2 1 (v₁ 0), mkC2_mem_torusC2_iff.mpr ⟨one_ne_zero, hv₁0⟩, Or.inl fun g hg ↦ ?_⟩
      refine evalMixed_curve_leading_zero (P := P) (u := fun _ ↦ 1) continuousAt_const hv₁_cont ?_
      filter_upwards [hev_mem, hu_zero.filter_mono nhdsWithin_le_nhds,
        hv_eq.filter_mono nhdsWithin_le_nhds] with τ hτ h0 h1
      rw [evalMixed_restrictUZero, mkC2_one, mkWeightVec_p2, ← h1]
      have hcz : mkC2 0 (c τ 1) = c τ := by rw [← h0, mkC2_eta]
      rw [hcz]; exact hg _ hτ.1
  · obtain ⟨p1, u₁, hp1, hu₁_cont, hu₁0, hu_eq⟩ := analyticAt_factor_pow_pos hu_an hu0 hu_zero
    by_cases hv_zero : ∀ᶠ τ : ℝ in 𝓝 0, c τ 1 = 0
    · let P := mkWeightVec p1 1 hp1 Nat.one_pos
      refine ⟨P, mkC2 (u₁ 0) 1, mkC2_mem_torusC2_iff.mpr ⟨hu₁0, one_ne_zero⟩,
        Or.inr (Or.inl fun g hg ↦ ?_)⟩
      refine evalMixed_curve_leading_zero (P := P) (v := fun _ ↦ 1) hu₁_cont continuousAt_const ?_
      filter_upwards [hev_mem, hu_eq.filter_mono nhdsWithin_le_nhds,
        hv_zero.filter_mono nhdsWithin_le_nhds] with τ hτ h0 h1
      rw [evalMixed_restrictVZero, mkC2_zero, mkWeightVec_p1, ← h0]
      have hcz : mkC2 (c τ 0) 0 = c τ := by rw [← h1, mkC2_eta]
      rw [hcz]; exact hg _ hτ.1
    · obtain ⟨p2, v₁, hp2, hv₁_cont, hv₁0, hv_eq⟩ := analyticAt_factor_pow_pos hv_an hv0 hv_zero
      let P := mkWeightVec p1 p2 hp1 hp2
      refine ⟨P, mkC2 (u₁ 0) (v₁ 0), mkC2_mem_torusC2_iff.mpr ⟨hu₁0, hv₁0⟩,
        Or.inr (Or.inr fun g hg ↦ ?_)⟩
      refine evalMixed_curve_leading_zero (P := P) hu₁_cont hv₁_cont ?_
      filter_upwards [hev_mem, hu_eq.filter_mono nhdsWithin_le_nhds,
        hv_eq.filter_mono nhdsWithin_le_nhds] with τ hτ h0 h1
      rw [mkWeightVec_p1, mkWeightVec_p2, ← h0, ← h1, mkC2_eta]; exact hg _ hτ.1

private theorem closure_diff_origin_of_not_punctured {S : Set C2}
    (h : ¬ ∃ U ∈ 𝓝 (0 : C2), U ∩ S ⊆ {(0 : C2)}) : (0 : C2) ∈ closure (S \ {(0 : C2)}) := by
  rw [mem_closure_iff_nhds]; intro U hU; by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp; apply h
  refine ⟨U, hU, fun z ⟨hzU, hzS⟩ ↦ ?_⟩
  rw [Set.mem_singleton_iff]; by_contra hne
  exact Set.eq_empty_iff_forall_notMem.mp hemp z ⟨hzU, hzS, Set.mem_singleton_iff.not.mpr hne⟩

/-- Punctured-neighborhood form of Theorem 1.2 (weak): every partially Newton non-degenerate mixed
polynomial has no zeros of $V_f \cap \Sigma_f$ in a punctured neighborhood of the origin. -/
theorem isPuncturedWeaklyIsolatedSingularity_of_isPND {f : MixedPolynomial} (h : IsPND f) :
    IsPuncturedWeaklyIsolatedSingularity f := by
  have hpnd := (isPND_def f).mp h; by_contra hnot
  have hclo : (0 : C2) ∈ closure ((zeroSet f ∩ singularSet f) \ {(0 : C2)}) :=
    closure_diff_origin_of_not_punctured fun ⟨U, hU, hsub⟩ ↦ hnot
      ((isPuncturedWeaklyIsolatedSingularity_def f).mpr
        ⟨U, hU, fun z ⟨⟨hzU, hzZ⟩, hzS⟩ ↦ hsub ⟨hzU, hzZ, hzS⟩⟩)
  have hsemi : TauCeti.IsSemialgebraic (c2RealCoordEquiv '' (zeroSet f ∩ singularSet f)) := by
    rw [Set.image_inter c2RealCoordEquiv.injective]
    exact (isSemialgebraic_zeroSet f).inter (isSemialgebraic_singularSet f)
  obtain ⟨P, z, hzT, hcases⟩ := exists_weight_torus_zero_of_closure_diff hsemi hclo
  rcases hcases with hu | hv | htor
  · exact Set.eq_empty_iff_forall_notMem.mp (hpnd P).1.1 z
      ⟨hzT, hu _ fun _ hw ↦ (mem_singularSet_iff.mp hw.2).1,
        hu _ fun _ hw ↦ (mem_singularSet_iff.mp hw.2).2.1,
        hu _ fun _ hw ↦ (mem_singularSet_iff.mp hw.2).2.2, hu _ fun _ hw ↦ mem_zeroSet_iff.mp hw.1⟩
  · exact Set.eq_empty_iff_forall_notMem.mp (hpnd P).1.2 z
      ⟨hzT, hv _ fun _ hw ↦ (mem_singularSet_iff.mp hw.2).1,
        hv _ fun _ hw ↦ (mem_singularSet_iff.mp hw.2).2.1,
        hv _ fun _ hw ↦ (mem_singularSet_iff.mp hw.2).2.2, hv _ fun _ hw ↦ mem_zeroSet_iff.mp hw.1⟩
  · exact Set.eq_empty_iff_forall_notMem.mp (hpnd P).2 z
      ⟨hzT, htor _ fun _ hw ↦ (mem_singularSet_iff.mp hw.2).1,
        htor _ fun _ hw ↦ (mem_singularSet_iff.mp hw.2).2.1,
        htor _ fun _ hw ↦ (mem_singularSet_iff.mp hw.2).2.2,
        htor _ fun _ hw ↦ mem_zeroSet_iff.mp hw.1⟩

/-- Every partially Newton non-degenerate mixed polynomial vanishing and singular at the origin
has a weakly isolated singularity at the origin. -/
theorem hasWeaklyIsolatedSingularity_of_isPND {f : MixedPolynomial} (h : IsPND f)
    (hf0 : evalMixed f 0 = 0) (hs0 : (0 : C2) ∈ singularSet f) :
    HasWeaklyIsolatedSingularity f :=
  (hasWeaklyIsolatedSingularity_iff_of_mem_singularSet hf0 hs0).mpr
    (isPuncturedWeaklyIsolatedSingularity_of_isPND h)

/-- Punctured-neighborhood form of Theorem 1.2 (strong): every strongly partially Newton
non-degenerate mixed polynomial has no critical points in a punctured neighborhood of the origin. -/
theorem isPuncturedIsolatedSingularity_of_isSPND {f : MixedPolynomial} (h : IsSPND f) :
    IsPuncturedIsolatedSingularity f := by
  have hspnd := (isSPND_def f).mp h; by_contra hnot
  have hclo : (0 : C2) ∈ closure (singularSet f \ {(0 : C2)}) :=
    closure_diff_origin_of_not_punctured fun h' ↦
      hnot ((isPuncturedIsolatedSingularity_def f).mpr h')
  obtain ⟨P, z, hzT, hcases⟩ :=
    exists_weight_torus_zero_of_closure_diff (isSemialgebraic_singularSet f) hclo
  rcases hcases with hu | hv | htor
  · exact Set.eq_empty_iff_forall_notMem.mp (hspnd P).1.1 z
      ⟨hzT, hu _ fun _ hw ↦ (mem_singularSet_iff.mp hw).1,
        hu _ fun _ hw ↦ (mem_singularSet_iff.mp hw).2.1,
        hu _ fun _ hw ↦ (mem_singularSet_iff.mp hw).2.2⟩
  · exact Set.eq_empty_iff_forall_notMem.mp (hspnd P).1.2 z
      ⟨hzT, hv _ fun _ hw ↦ (mem_singularSet_iff.mp hw).1,
        hv _ fun _ hw ↦ (mem_singularSet_iff.mp hw).2.1,
        hv _ fun _ hw ↦ (mem_singularSet_iff.mp hw).2.2⟩
  · exact Set.eq_empty_iff_forall_notMem.mp (hspnd P).2 z
      ⟨hzT, htor _ fun _ hw ↦ (mem_singularSet_iff.mp hw).1,
        htor _ fun _ hw ↦ (mem_singularSet_iff.mp hw).2.1,
        htor _ fun _ hw ↦ (mem_singularSet_iff.mp hw).2.2⟩

/-- Every strongly partially Newton non-degenerate mixed polynomial that is singular at the origin
has an isolated singularity at the origin. -/
theorem hasIsolatedSingularity_of_isSPND {f : MixedPolynomial} (h : IsSPND f)
    (hs0 : (0 : C2) ∈ singularSet f) : HasIsolatedSingularity f :=
  (hasIsolatedSingularity_iff_of_mem_singularSet hs0).mpr
    (isPuncturedIsolatedSingularity_of_isSPND h)

/-! ### Corollary 3.6: Radially weighted homogeneous equivalence and Figure 1 implications -/

private theorem faceFunction_eq_self_of_isRadiallyWeightedHomogeneous {f : MixedPolynomial}
    {P₀ : WeightVec} (hfP₀ : faceFunction P₀ f = f) :
    faceFunction (firstWeight f) f = f ∧ faceFunction (lastWeight f) f = f ∧
      ∀ P : WeightVec, (lastWeight f).slope ≤ P.slope → P.slope ≤ (firstWeight f).slope →
        faceFunction P f = f := by
  by_cases hnil : oneFaceWeights f = []
  · have hall (P : WeightVec) : faceFunction P f = f := by
      rw [(faceFunction_eq_newtonPrincipalPart_of_oneFaceWeights_eq_nil hnil P).1,
        ← (faceFunction_eq_newtonPrincipalPart_of_oneFaceWeights_eq_nil hnil P₀).1, hfP₀]
    exact ⟨hall _, hall _, fun P _ _ ↦ hall P⟩
  · have huniq : ∀ Q ∈ oneFaceWeights f, Q = P₀.toPrim := by
      intro Q hQ; have hQ' := (isOneFaceWeight_def f Q).mp (mem_oneFaceWeights_iff.mp hQ)
      obtain ⟨w₁, hw₁, w₂, hw₂, h1, h2, hmul⟩ :=
        exists_ordered_pair_of_two_le_card_faceSupport hQ'.2
      have hw₁_P₀ : w₁ ∈ faceSupport P₀ f := by
        rw [← radialSupport_faceFunction, hfP₀]; exact (mem_faceSupport_iff.mp hw₁).1
      have hw₂_P₀ : w₂ ∈ faceSupport P₀ f := by
        rw [← radialSupport_faceFunction, hfP₀]; exact (mem_faceSupport_iff.mp hw₂).1
      have heq_P₀ := (mem_faceSupport_iff.mp hw₁_P₀).2.trans (mem_faceSupport_iff.mp hw₂_P₀).2.symm
      have hmul_P₀ : P₀.p1 * (w₂.1 - w₁.1) = P₀.p2 * (w₁.2 - w₂.2) := by
        simp only [radialWeight_def] at heq_P₀; zify [h1.le, h2.le] at heq_P₀ ⊢; linarith
      have hsl : Q.slope = P₀.toPrim.slope := by
        rw [P₀.slope_toPrim, WeightVec.slope_eq_iff]
        apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < w₂.1 - w₁.1)
        calc Q.p1 * P₀.p2 * (w₂.1 - w₁.1) = (Q.p1 * (w₂.1 - w₁.1)) * P₀.p2 := by ring
          _ = Q.p2 * (P₀.p2 * (w₁.2 - w₂.2)) := by rw [hmul]; ring
          _ = P₀.p1 * Q.p2 * (w₂.1 - w₁.1) := by rw [← hmul_P₀]; ring
      exact WeightVec.eq_of_isPrimitive_of_slope_eq hQ'.1 P₀.isPrimitive_toPrim hsl
    have hfw := huniq _ (firstWeight_mem_of_ne_nil hnil)
    have hlw := huniq _ (lastWeight_mem_of_ne_nil hnil)
    refine ⟨by rw [hfw, faceFunction_toPrim, hfP₀], by rw [hlw, faceFunction_toPrim, hfP₀],
      fun P hlo hhi ↦ ?_⟩
    rw [hfw, P₀.slope_toPrim] at hhi; rw [hlw, P₀.slope_toPrim] at hlo
    rw [faceFunction_eq_of_slope_eq (le_antisymm hhi hlo), hfP₀]

private theorem mem_singularSet_scale_of_faceFunction_eq_self {f : MixedPolynomial}
    {P : WeightVec} (hfP : faceFunction P f = f) {z : C2} (hz : z ∈ singularSet f) (r : ℝ) :
    mkC2 ((r : ℂ) ^ P.p1 * z 0) ((r : ℂ) ^ P.p2 * z 1) ∈ singularSet f := by
  have hp_scale (i : Fin 4) :
      evalMixed (MvPolynomial.pderiv i f)
          (mkC2 ((r : ℂ) ^ P.p1 * z 0) ((r : ℂ) ^ P.p2 * z 1)) =
        (r : ℂ) ^ (minRadialDegNat P f - varWeight P i) *
          evalMixed (MvPolynomial.pderiv i f) z := by
    have heq := pderiv_homogPart P (minRadialDegNat P f) i f
    rw [← faceFunction_eq_homogPart, hfP] at heq
    split_ifs at heq with hle <;> [rw [heq, evalMixed_homogPart_scale, mkC2_eta]; (rw [heq]; simp)]
  obtain ⟨hs1, hs2, hs3⟩ := mem_singularSet_iff_norm_sq.mp hz
  rw [mem_singularSet_iff_norm_sq, pderivU_def, pderivUbar_def, pderivV_def, pderivVbar_def,
    hp_scale 0, hp_scale 1, hp_scale 2, hp_scale 3]
  have h01 : varWeight P 0 = varWeight P 1 := by simp
  have h23 : varWeight P 2 = varWeight P 3 := by simp
  simp only [← pderivU_def, ← pderivUbar_def, ← pderivV_def, ← pderivVbar_def, h01, h23]
  refine ⟨?_, by simp only [norm_mul, mul_pow, hs2], by simp only [norm_mul, mul_pow, hs3]⟩
  simp only [map_mul, map_pow, Complex.conj_ofReal]
  linear_combination ((r : ℂ) ^ (minRadialDegNat P f - varWeight P 1) *
    (r : ℂ) ^ (minRadialDegNat P f - varWeight P 3)) * hs1

private theorem norm_scaled_lt_of_pos {P₀ : WeightVec} {ε : ℝ} (hε : 0 < ε) {z : C2}
    (hzne : z ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ‖mkC2 ((r : ℂ) ^ P₀.p1 * z 0) ((r : ℂ) ^ P₀.p2 * z 1)‖ < ε ∧
      mkC2 ((r : ℂ) ^ P₀.p1 * z 0) ((r : ℂ) ^ P₀.p2 * z 1) ≠ 0 := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  let r : ℝ := min (1 / 2) (ε / (2 * ‖z‖))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_lt1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨r, hr_pos, ?_, fun hw0 ↦ ?_⟩
  · set w := mkC2 ((r : ℂ) ^ P₀.p1 * z 0) ((r : ℂ) ^ P₀.p2 * z 1)
    have hsq : ‖w‖ ^ 2 ≤ (r * ‖z‖) ^ 2 := by
      rw [mul_pow, norm_mkC2_sq, norm_C2_sq, norm_mul, norm_mul, norm_pow, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have h1 := pow_le_of_le_one hr_pos.le hr_lt1.le P₀.hp1.ne'
      have h2 := pow_le_of_le_one hr_pos.le hr_lt1.le P₀.hp2.ne'
      have h1s : (r ^ P₀.p1) ^ 2 ≤ r ^ 2 := by nlinarith [pow_nonneg hr_pos.le P₀.p1]
      have h2s : (r ^ P₀.p2) ^ 2 ≤ r ^ 2 := by nlinarith [pow_nonneg hr_pos.le P₀.p2]
      nlinarith [sq_nonneg ‖z 0‖, sq_nonneg ‖z 1‖]
    have hr_norm : r * ‖z‖ ≤ ε / 2 := by
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (ε / (2 * ‖z‖))) hpos.le
      have hsimp : ε / (2 * ‖z‖) * ‖z‖ = ε / 2 := by field_simp
      linarith
    have hlt_sq : ‖w‖ ^ 2 < ε ^ 2 := by nlinarith [mul_nonneg hr_pos.le hpos.le]
    nlinarith [norm_nonneg w]
  · have ⟨h0, h1⟩ := mkC2_eq_zero_iff.mp hw0
    exact hzne (ext_C2 ((mul_eq_zero.mp h0).resolve_left
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')))
      ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr_pos.ne'))))

/-- Corollary 3.6 (punctured weak form): for a radially weighted homogeneous mixed polynomial,
punctured weak isolatedness, inner non-degeneracy, and partial non-degeneracy are equivalent. -/
theorem IsRadiallyWeightedHomogeneous.tfae_weak_punctured {f : MixedPolynomial}
    (h : IsRadiallyWeightedHomogeneous f) :
    (IsPuncturedWeaklyIsolatedSingularity f ↔ IsIND f) ∧ (IsIND f ↔ IsPND f) := by
  obtain ⟨P₀, hfP₀⟩ := (isRadiallyWeightedHomogeneous_def f).mp h
  have h_imp : IsPuncturedWeaklyIsolatedSingularity f → IsIND f := fun hiso ↦ by
    obtain ⟨ε, hε, hball⟩ := isPuncturedWeaklyIsolatedSingularity_iff_ball.mp hiso
    obtain ⟨hf1, hf2, hfall⟩ := faceFunction_eq_self_of_isRadiallyWeightedHomogeneous hfP₀
    have hno : ∀ z : C2, z ≠ 0 → evalMixed f z = 0 → z ∉ singularSet f := fun z hzne hfz hzS ↦ by
      obtain ⟨r, _, hw_norm, hw_ne⟩ := norm_scaled_lt_of_pos (P₀ := P₀) hε hzne
      exact hball _ hw_norm hw_ne (by
        rw [← hfP₀, evalMixed_faceFunction_scale, mkC2_eta, hfP₀, hfz, mul_zero])
        (mem_singularSet_scale_of_faceFunction_eq_self hfP₀ hzS r)
    refine isIND_iff_effectiveWeights.mpr ⟨?_, ?_, fun P hlo hhi ↦ ?_⟩
    · rw [hf1, Set.eq_empty_iff_forall_notMem]; exact fun z ⟨⟨hzZ, hzS⟩, hz1⟩ ↦
        hno z (fun h0 ↦ hz1 (by simp [h0])) (mem_zeroSet_iff.mp hzZ) hzS
    · rw [hf2, Set.eq_empty_iff_forall_notMem]; exact fun z ⟨⟨hzZ, hzS⟩, hz0⟩ ↦
        hno z (fun h0 ↦ hz0 (by simp [h0])) (mem_zeroSet_iff.mp hzZ) hzS
    · rw [isFaceND_def, hfall P hlo hhi, Set.eq_empty_iff_forall_notMem]
      exact fun z ⟨⟨hzZ, hzS⟩, hzT⟩ ↦ hno z (fun h0 ↦ (mem_torusC2_iff.mp hzT).1 (by simp [h0]))
        (mem_zeroSet_iff.mp hzZ) hzS
  exact ⟨⟨h_imp, fun hind ↦ isPuncturedWeaklyIsolatedSingularity_of_isPND (isPND_of_isIND hind)⟩,
    ⟨isPND_of_isIND, fun hpnd ↦ h_imp (isPuncturedWeaklyIsolatedSingularity_of_isPND hpnd)⟩⟩

/-- Corollary 3.6 (weak form at a singular zero): for a radially weighted homogeneous mixed
polynomial with $f(0) = 0$ and $0 \in \Sigma_f$, weakly isolated singularity, inner
non-degeneracy, and partial non-degeneracy are equivalent. -/
theorem IsRadiallyWeightedHomogeneous.tfae_weak {f : MixedPolynomial}
    (h : IsRadiallyWeightedHomogeneous f) (hf0 : evalMixed f 0 = 0)
    (hs0 : (0 : C2) ∈ singularSet f) :
    (HasWeaklyIsolatedSingularity f ↔ IsIND f) ∧ (IsIND f ↔ IsPND f) :=
  ⟨(hasWeaklyIsolatedSingularity_iff_of_mem_singularSet hf0 hs0).trans h.tfae_weak_punctured.1,
    h.tfae_weak_punctured.2⟩

/-- Corollary 3.6 (punctured strong form): for a radially weighted homogeneous mixed polynomial,
punctured isolatedness, strong inner non-degeneracy, and strong partial non-degeneracy are
equivalent. -/
theorem IsRadiallyWeightedHomogeneous.tfae_strong_punctured {f : MixedPolynomial}
    (h : IsRadiallyWeightedHomogeneous f) :
    (IsPuncturedIsolatedSingularity f ↔ IsSIND f) ∧ (IsSIND f ↔ IsSPND f) := by
  obtain ⟨P₀, hfP₀⟩ := (isRadiallyWeightedHomogeneous_def f).mp h
  have h_imp : IsPuncturedIsolatedSingularity f → IsSIND f := fun hiso ↦ by
    obtain ⟨ε, hε, hball⟩ := isPuncturedIsolatedSingularity_iff_ball.mp hiso
    obtain ⟨hf1, hf2, hfall⟩ := faceFunction_eq_self_of_isRadiallyWeightedHomogeneous hfP₀
    have hno : ∀ z : C2, z ≠ 0 → z ∉ singularSet f := fun z hzne hzS ↦ by
      obtain ⟨r, _, hw_norm, hw_ne⟩ := norm_scaled_lt_of_pos (P₀ := P₀) hε hzne
      exact hball _ hw_norm hw_ne (mem_singularSet_scale_of_faceFunction_eq_self hfP₀ hzS r)
    refine isSIND_iff_effectiveWeights.mpr ⟨?_, ?_, fun P hlo hhi ↦ ?_⟩
    · rw [hf1, Set.eq_empty_iff_forall_notMem]
      exact fun z ⟨hzS, hz1⟩ ↦ hno z (fun h0 ↦ hz1 (by simp [h0])) hzS
    · rw [hf2, Set.eq_empty_iff_forall_notMem]
      exact fun z ⟨hzS, hz0⟩ ↦ hno z (fun h0 ↦ hz0 (by simp [h0])) hzS
    · rw [isFaceSND_def, hfall P hlo hhi, Set.eq_empty_iff_forall_notMem]
      exact fun z ⟨hzS, hzT⟩ ↦ hno z (fun h0 ↦ (mem_torusC2_iff.mp hzT).1 (by simp [h0])) hzS
  exact ⟨⟨h_imp, fun hsind ↦ isPuncturedIsolatedSingularity_of_isSPND (isSPND_of_isSIND hsind)⟩,
    ⟨isSPND_of_isSIND, fun hspnd ↦ h_imp (isPuncturedIsolatedSingularity_of_isSPND hspnd)⟩⟩

/-- Corollary 3.6 (strong form at a singularity): for a radially weighted homogeneous mixed
polynomial with $0 \in \Sigma_f$, isolated singularity, strong inner non-degeneracy, and strong
partial non-degeneracy are equivalent. -/
theorem IsRadiallyWeightedHomogeneous.tfae_strong {f : MixedPolynomial}
    (h : IsRadiallyWeightedHomogeneous f) (hs0 : (0 : C2) ∈ singularSet f) :
    (HasIsolatedSingularity f ↔ IsSIND f) ∧ (IsSIND f ↔ IsSPND f) :=
  ⟨(hasIsolatedSingularity_iff_of_mem_singularSet hs0).trans h.tfae_strong_punctured.1,
    h.tfae_strong_punctured.2⟩

/-- All five forward implications of Figure 1(a) (weak non-degeneracy diagram) for a mixed
polynomial vanishing and singular at the origin. -/
theorem figure1_weak_implications {f : MixedPolynomial}
    (hf0 : evalMixed f 0 = 0) (hs0 : (0 : C2) ∈ singularSet f) :
    (IsConvenient f ∧ IsND f → IsIND f) ∧ (IsIND f → IsPND f) ∧
      (IsPND f → HasWeaklyIsolatedSingularity f) ∧
      (IsConvenient f ∧ IsND f → HasWeaklyIsolatedSingularity f) ∧
      (IsIND f → HasWeaklyIsolatedSingularity f) :=
  ⟨fun ⟨hc, hnd⟩ ↦ hc.isIND_of_isND hnd, isPND_of_isIND,
    fun h ↦ hasWeaklyIsolatedSingularity_of_isPND h hf0 hs0,
    fun ⟨hc, hnd⟩ ↦ hasWeaklyIsolatedSingularity_of_isPND (isPND_of_isIND (hc.isIND_of_isND hnd))
      hf0 hs0,
    fun h ↦ hasWeaklyIsolatedSingularity_of_isPND (isPND_of_isIND h) hf0 hs0⟩

/-- All five forward implications of Figure 1(b) (strong non-degeneracy diagram) for a mixed
polynomial singular at the origin. -/
theorem figure1_strong_implications {f : MixedPolynomial} (hs0 : (0 : C2) ∈ singularSet f) :
    (IsConvenient f ∧ IsSND f → IsSIND f) ∧ (IsSIND f → IsSPND f) ∧
      (IsSPND f → HasIsolatedSingularity f) ∧
      (IsConvenient f ∧ IsSND f → HasIsolatedSingularity f) ∧
      (IsSIND f → HasIsolatedSingularity f) :=
  ⟨fun ⟨hc, hsnd⟩ ↦ hc.isSIND_of_isSND hsnd, isSPND_of_isSIND,
    fun h ↦ hasIsolatedSingularity_of_isSPND h hs0,
    fun ⟨hc, hsnd⟩ ↦ hasIsolatedSingularity_of_isSPND (isSPND_of_isSIND (hc.isSIND_of_isSND hsnd))
      hs0,
    fun h ↦ hasIsolatedSingularity_of_isSPND (isSPND_of_isSIND h) hs0⟩

end Papers.arxiv_2306_02905
