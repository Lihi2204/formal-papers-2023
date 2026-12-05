module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Casals, "A binary invariant of matrix
   mutation", arXiv:2311.03601, https://arxiv.org/abs/2311.03601v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.ClusterAlgebra.Pentagon
public import PaperLib.Algebra.ClusterScattering.FramedMatrix
public import PaperLib.KnotTheory.BraidWord.Homogeneous
public import PaperLib.KnotTheory.BraidWord.SeifertEquivalence
public import PaperLib.KnotTheory.BraidWord.StrandPerm
public import PaperLib.KnotTheory.Braid.CassonInvariant
public import PaperLib.KnotTheory.SeifertMatrix.IntersectionForm
public import PaperLib.KnotTheory.SeifertMatrix.Robertello
public import PaperLib.KnotTheory.TristramLevine.TorusProfile.Diagonalization
public import PaperLib.KnotTheory.JonesPolynomial.TorusLinks
public import Papers.arxiv_2311_03601.OddSizeCounterexamples
public import TauCeti.KnotTheory.Alexander
public import TauCeti.KnotTheory.BraidWord.SeifertMatrix.Basic

import PaperLib.Algebra.ClusterScattering.QuasiCartanCompanion
import PaperLib.KnotTheory.SeifertMatrix.ConwayCoeff
import PaperLib.KnotTheory.Slice.FoxMilnor

/-!
# Plabic Fence Quivers, Knot Alexander/Arf Invariants, and Reddening Sequences

Formalization of Section 3.5 and its concluding remark on
reddening sequences from Roger Casals, *A binary invariant of matrix mutation*
(`arXiv:2311.03601v1`):

1. **Plabic fence exchange matrices (Section 3.5)**:
   For any braid word `w : TauCeti.BraidWord (m + 1)`, `plabicFenceMatrix w` defines the
   skew-symmetric matrix `B_w` of the plabic fence with all vertical bridges oriented black on top
   and white on bottom (`[FPST, Section 12]`), indexed by the bounded faces
   `w.seifertLoopsFinEquiv`. For positive braid words `w.IsPositive`,
   `plabicFenceMatrix_eq_transpose_sub` proves
   `plabicFenceMatrix w = (w.integralSeifertMatrix.2)ᵀ - w.integralSeifertMatrix.2`.
2. **Alexander evaluation, Arf dichotomy, and `(2, 3)` vs `(2, 7)` torus knots**:
   Whenever the closure of a positive braid word `w` is a knot, `w.seifertMatrix` is a knot
   Seifert matrix of even rank `2 * g`, `deltaInvariant (plabicFenceMatrix w)` agrees in `ZMod 4`
   with `Δ_w(-1)` (`eval₂ id (-1) (alexanderMatrix w.seifertMatrix).det`), and the
   Levine–Robertello mod-`8` characterization distinguishes Arf invariants `0` and `1` while
   `δ` fails to: the `(2, 3)` and `(2, 7)` torus knots (`σ₁^3` and `σ₁^7`) yield plabic fence
   matrices (`linearA 2` and `linearA 6`) with equal `δ = 3` and distinct Arf invariants `1` vs
   `0`.
3. **Reddening sequences vs `δ` (Section 3.5 Remark)**:
   `HasReddeningSeq` and `HasMaximalGreenSeq` formalize reddening and maximal green sequences via
   `TauCeti.principalExtendedAtWord`. Every linear-$A_n$ quiver (`linearA n`) admits a maximal
   green sequence (mutating `n - 1, …, 0` through diagram sinks), hence a reddening sequence,
   whereas `deltaInvariant (linearA n)` takes both values `2` (`n ≡ 1 (mod 4)`) and `0`
   (`n ≡ 3 (mod 4)`). Conversely, `TauCeti.markovExchangeMatrix` preserves column sums equal to
   `1` in `framedCMatrix` under every mutation sequence and hence admits no reddening sequence,
   even though `deltaInvariant TauCeti.markovExchangeMatrix = 0 = deltaInvariant (linearA 3)`.

## Main declarations

- `Papers.arxiv_2311_03601.plabicFenceMatrix`,
  `Papers.arxiv_2311_03601.plabicFenceMatrix_def`,
  `Papers.arxiv_2311_03601.plabicFenceMatrix_apply`,
  `Papers.arxiv_2311_03601.plabicFenceMatrix_transpose_eq_neg`,
  `Papers.arxiv_2311_03601.plabicFenceMatrix_eq_transpose_sub`: plabic fence quiver matrix and
  skew-symmetric Seifert bridge for positive braid words.
- `Papers.arxiv_2311_03601.isKnotSeifertMatrix_of_isKnot`,
  `Papers.arxiv_2311_03601.deltaInvariant_plabicFenceMatrix_eq_eval₂_neg_one_alexanderMatrix`,
  `Papers.arxiv_2311_03601.deltaInvariant_plabicFenceMatrix_mul_neg_one_pow`,
  `seifertArfInvariant_eq_zero_iff_knotDeterminant_modEq_eight_of_isKnot`,
  `seifertArfInvariant_eq_one_iff_knotDeterminant_modEq_eight_of_isKnot`:
  modulo-`4` Alexander determinant agreement and Levine–Robertello Arf dichotomy.
- `Papers.arxiv_2311_03601.plabicFenceMatrix_torusBraidWord_submatrix`,
  `Papers.arxiv_2311_03601.deltaInvariant_plabicFenceMatrix_torusBraidWord`,
  `Papers.arxiv_2311_03601.eval₂_neg_one_alexanderMatrix_torusBraidWord`,
  `Papers.arxiv_2311_03601.trefoil_vs_torus_two_seven_plabic_same_delta_diff_arf`: two-strand
  torus knots and the `(2, 3)` vs `(2, 7)` comparison.
- `Papers.arxiv_2311_03601.HasReddeningSeq`, `Papers.arxiv_2311_03601.HasMaximalGreenSeq`,
  `Papers.arxiv_2311_03601.hasMaximalGreenSeq_linearA`,
  `Papers.arxiv_2311_03601.hasReddeningSeq_linearA`,
  `Papers.arxiv_2311_03601.sum_framedCMatrix_markovExchangeMatrix`,
  `Papers.arxiv_2311_03601.not_hasReddeningSeq_markovExchangeMatrix`,
  `Papers.arxiv_2311_03601.reddeningSeq_vs_deltaInvariant`: reddening sequences on `linearA n`,
  non-existence for the Markov quiver, and independence from `δ`.

## Source correspondence

- `arXiv:2311.03601v1`, Section 3.5 (`\label{sssec:compare_Alexander}`, `main.tex:888`):
  `plabicFenceMatrix`, `plabicFenceMatrix_eq_transpose_sub`, `isKnotSeifertMatrix_of_isKnot`,
  `deltaInvariant_plabicFenceMatrix_eq_eval₂_neg_one_alexanderMatrix`,
  `deltaInvariant_plabicFenceMatrix_mul_neg_one_pow`,
  `seifertArfInvariant_eq_zero_iff_knotDeterminant_modEq_eight_of_isKnot`,
  `seifertArfInvariant_eq_one_iff_knotDeterminant_modEq_eight_of_isKnot`,
  `trefoil_vs_torus_two_seven_plabic_same_delta_diff_arf`.
- `arXiv:2311.03601v1`, Section 3.5 Remark (`main.tex:890–892`): `HasReddeningSeq`,
  `HasMaximalGreenSeq`, `hasMaximalGreenSeq_linearA`, `hasReddeningSeq_linearA`,
  `sum_framedCMatrix_markovExchangeMatrix`, `not_hasReddeningSeq_markovExchangeMatrix`,
  `reddeningSeq_vs_deltaInvariant`.

## Formalization Notes

None.
-/

public section

open Matrix TauCeti
open scoped Finset Matrix

namespace Papers.arxiv_2311_03601

/-! ### 1. Plabic Fence Exchange Matrices and Positive Braid Seifert Forms -/

section PlabicFences

/-- The skew-symmetric exchange matrix `B_w` associated to a plabic fence with braid word `w`
whose vertical bridges have black vertex on top and white vertex on bottom (`[FPST, Section 12]`).
The matrix is indexed by the bounded regions (`w.seifertLoopsFinEquiv`) and counts signed shared
bicolored edges (oriented black on the left, white on the right) between regions `p` and `q`:
same-level bridges (`p.2 = q.1` / `q.2 = p.1`) and interleaved bridges on adjacent levels. -/
def plabicFenceMatrix {m : ℕ} (w : BraidWord (m + 1)) :
    Matrix (Fin #w.seifertLoops) (Fin #w.seifertLoops) ℤ :=
  Matrix.of fun a b ↦
    let p := (w.seifertLoopsFinEquiv a).1
    let q := (w.seifertLoopsFinEquiv b).1
    if w.levelAt p.1 = w.levelAt q.1 then
      if p.2 = q.1 then 1 else if q.2 = p.1 then -1 else 0
    else if w.levelAt p.1 = (w.levelAt q.1).map (· + 1) then
      if q.1 < p.1 ∧ p.1 < q.2 ∧ q.2 < p.2 then 1
      else if p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2 then -1 else 0
    else if w.levelAt q.1 = (w.levelAt p.1).map (· + 1) then
      if p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2 then -1
      else if q.1 < p.1 ∧ p.1 < q.2 ∧ q.2 < p.2 then 1 else 0
    else 0

/-- Definitional unfolding of `plabicFenceMatrix`. -/
theorem plabicFenceMatrix_def {m : ℕ} (w : BraidWord (m + 1)) :
    plabicFenceMatrix w =
      Matrix.of fun a b ↦
        let p := (w.seifertLoopsFinEquiv a).1
        let q := (w.seifertLoopsFinEquiv b).1
        if w.levelAt p.1 = w.levelAt q.1 then
          if p.2 = q.1 then 1 else if q.2 = p.1 then -1 else 0
        else if w.levelAt p.1 = (w.levelAt q.1).map (· + 1) then
          if q.1 < p.1 ∧ p.1 < q.2 ∧ q.2 < p.2 then 1
          else if p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2 then -1 else 0
        else if w.levelAt q.1 = (w.levelAt p.1).map (· + 1) then
          if p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2 then -1
          else if q.1 < p.1 ∧ p.1 < q.2 ∧ q.2 < p.2 then 1 else 0
        else 0 := (rfl)

/-- Entrywise evaluation of `plabicFenceMatrix w`. -/
@[simp, grind =]
theorem plabicFenceMatrix_apply {m : ℕ} (w : BraidWord (m + 1))
    (a b : Fin #w.seifertLoops) :
    plabicFenceMatrix w a b =
      let p := (w.seifertLoopsFinEquiv a).1
      let q := (w.seifertLoopsFinEquiv b).1
      if w.levelAt p.1 = w.levelAt q.1 then
        if p.2 = q.1 then 1 else if q.2 = p.1 then -1 else 0
      else if w.levelAt p.1 = (w.levelAt q.1).map (· + 1) then
        if q.1 < p.1 ∧ p.1 < q.2 ∧ q.2 < p.2 then 1
        else if p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2 then -1 else 0
      else if w.levelAt q.1 = (w.levelAt p.1).map (· + 1) then
        if p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2 then -1
        else if q.1 < p.1 ∧ p.1 < q.2 ∧ q.2 < p.2 then 1 else 0
      else 0 := (rfl)

private lemma seifertLoop_fst_lt_snd {n : ℕ} {w : BraidWord n}
    (a : Fin #w.seifertLoops) :
    (w.seifertLoopsFinEquiv a).1.1 < (w.seifertLoopsFinEquiv a).1.2 :=
  ((w.mem_seifertLoops).mp (w.seifertLoopsFinEquiv a).2).fst_lt_snd

private lemma seifertLoop_snd_lt_length {n : ℕ} {w : BraidWord n}
    (a : Fin #w.seifertLoops) :
    (w.seifertLoopsFinEquiv a).1.2 < w.length :=
  ((w.mem_seifertLoops).mp (w.seifertLoopsFinEquiv a).2).snd_lt_length

private lemma seifertLoop_fst_lt_length {n : ℕ} {w : BraidWord n}
    (a : Fin #w.seifertLoops) :
    (w.seifertLoopsFinEquiv a).1.1 < w.length :=
  ((w.mem_seifertLoops).mp (w.seifertLoopsFinEquiv a).2).fst_lt_length

private lemma signAt_eq_one_of_isPositive {n : ℕ} {w : BraidWord n}
    (hw : w.IsPositive) {k : ℕ} (hk : k < w.length) : w.signAt k = 1 := by
  rw [BraidWord.signAt_of_lt w hk]
  have hmem : w[k] ∈ w := List.getElem_mem hk
  rw [(BraidWord.isPositive_iff.mp hw) w[k] hmem]
  rfl

/-- Diagonal entries of `plabicFenceMatrix w` vanish. -/
theorem plabicFenceMatrix_apply_self {m : ℕ} (w : BraidWord (m + 1))
    (a : Fin #w.seifertLoops) : plabicFenceMatrix w a a = 0 := by
  have hlt := seifertLoop_fst_lt_snd a
  rw [plabicFenceMatrix_apply]
  dsimp only
  rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- For every braid word `w`, `plabicFenceMatrix w` is skew-symmetric. -/
theorem plabicFenceMatrix_transpose_eq_neg {m : ℕ} (w : BraidWord (m + 1)) :
    (plabicFenceMatrix w)ᵀ = -plabicFenceMatrix w := by
  ext a b
  rw [Matrix.transpose_apply, Matrix.neg_apply, plabicFenceMatrix_apply, plabicFenceMatrix_apply]
  dsimp only
  have hpa := seifertLoop_fst_lt_snd a
  have hqb := seifertLoop_fst_lt_snd b
  obtain ⟨la, hla⟩ := w.exists_levelAt_eq_some_lt (seifertLoop_fst_lt_length a)
  obtain ⟨lb, hlb⟩ := w.exists_levelAt_eq_some_lt (seifertLoop_fst_lt_length b)
  rw [hla.2, hlb.2]
  simp only [Option.map_some, Option.some.injEq]
  split_ifs <;> first | rfl | omega

/-- For any positive braid word `w`, the plabic fence exchange matrix equals `Vᵀ - V` for the
canonical Seifert matrix `V = w.integralSeifertMatrix.2`. -/
theorem plabicFenceMatrix_eq_transpose_sub {m : ℕ} {w : BraidWord (m + 1)}
    (hw : w.IsPositive) :
    plabicFenceMatrix w = (w.integralSeifertMatrix.2)ᵀ - w.integralSeifertMatrix.2 := by
  ext a b
  have hsub :
      ((w.integralSeifertMatrix.2)ᵀ - w.integralSeifertMatrix.2) a b =
        w.seifertMatrix (w.seifertLoopsFinEquiv b) (w.seifertLoopsFinEquiv a) -
          w.seifertMatrix (w.seifertLoopsFinEquiv a) (w.seifertLoopsFinEquiv b) := rfl
  rw [hsub, plabicFenceMatrix_apply]
  dsimp only
  by_cases hab : a = b
  · subst hab
    simp [seifertLoop_fst_lt_snd a |>.ne']
  · have hloop_ne : w.seifertLoopsFinEquiv a ≠ w.seifertLoopsFinEquiv b :=
      fun h ↦ hab (w.seifertLoopsFinEquiv.injective h)
    have hloop_ne' : w.seifertLoopsFinEquiv b ≠ w.seifertLoopsFinEquiv a := Ne.symm hloop_ne
    have hpa := seifertLoop_fst_lt_snd a
    have hqb := seifertLoop_fst_lt_snd b
    have hs1a := signAt_eq_one_of_isPositive hw (seifertLoop_fst_lt_length a)
    have hs2a := signAt_eq_one_of_isPositive hw (seifertLoop_snd_lt_length a)
    have hs1b := signAt_eq_one_of_isPositive hw (seifertLoop_fst_lt_length b)
    have hs2b := signAt_eq_one_of_isPositive hw (seifertLoop_snd_lt_length b)
    obtain ⟨la, hla⟩ := w.exists_levelAt_eq_some_lt (seifertLoop_fst_lt_length a)
    obtain ⟨lb, hlb⟩ := w.exists_levelAt_eq_some_lt (seifertLoop_fst_lt_length b)
    rw [BraidWord.seifertMatrix_apply, BraidWord.seifertMatrix_apply]
    rw [ite_eq_right hloop_ne', ite_eq_right hloop_ne]
    rw [hla.2, hlb.2]
    simp only [Option.map_some, Option.some.injEq]
    have h1false : ((1 : ℤ) = -1) ↔ False := by decide
    by_cases hll : la = lb
    · subst hll
      simp only [↓reduceIte, hs1a, hs2a, hs1b, hs2b, h1false]
      split_ifs <;> first | rfl | omega
    · have hll' : lb ≠ la := Ne.symm hll
      simp only [hll, hll', ↓reduceIte]
      by_cases h1 : la = lb + 1
      · simp only [h1, ↓reduceIte]
        split_ifs <;> first | rfl | omega
      · by_cases h2 : lb = la + 1
        · simp only [h2, ↓reduceIte]
          split_ifs <;> first | rfl | omega
        · simp only [h1, h2, ↓reduceIte, sub_self]

end PlabicFences

/-! ### 2. Knot Closures, `δ ≡ Δ(-1) (mod 4)`, and Levine–Robertello Arf Dichotomy -/

section KnotAlexanderAndArf

/-- The 0-framed closure of `w` is a knot if and only if the associated strand permutation acts
transitively on `Fin (m + 1)`. -/
theorem isKnot_iff_isPretransitive {m : ℕ} (w : BraidWord (m + 1)) :
    (⟨m, w.toBraid⟩ : MarkovBraid).IsKnot ↔
      MulAction.IsPretransitive (Subgroup.zpowers (BraidGroup.permHom (m + 1) w.toBraid))
        (Fin (m + 1)) :=
  (BraidWord.componentCount_closure_eq_one_iff_isKnot w).symm.trans
    (BraidWord.componentCount_closure_eq_one_iff_isPretransitive w)

/-- If the closure of `w : BraidWord (m + 1)` is a knot, then `w.seifertMatrix` is a knot
Seifert matrix (`(V - Vᵀ).det = 1`). -/
theorem isKnotSeifertMatrix_of_isKnot {m : ℕ} {w : BraidWord (m + 1)}
    (hk : (⟨m, w.toBraid⟩ : MarkovBraid).IsKnot) :
    KnotTheory.IsKnotSeifertMatrix w.seifertMatrix := by
  have hu := PaperLib.BraidWord.UsesAllLevels.of_isKnot hk
  have hc := PaperLib.MarkovBraid.IsKnot.coeff_zero_conwayPolynomial hk
  rw [MarkovBraid.conwayPolynomial_mk, hu.conwayPolynomial_eq,
    Matrix.coeff_zero_conwayPolynomial] at hc
  exact KnotTheory.isKnotSeifertMatrix_iff.mpr hc

/-- If the closure of `w : BraidWord (m + 1)` is a knot, then `w.integralSeifertMatrix.2` is a
knot Seifert matrix. -/
theorem isKnotSeifertMatrix_integralSeifertMatrix_of_isKnot {m : ℕ} {w : BraidWord (m + 1)}
    (hk : (⟨m, w.toBraid⟩ : MarkovBraid).IsKnot) :
    KnotTheory.IsKnotSeifertMatrix w.integralSeifertMatrix.2 := by
  have hsub : w.integralSeifertMatrix.2 =
      w.seifertMatrix.submatrix w.seifertLoopsFinEquiv w.seifertLoopsFinEquiv := by
    ext a b; exact BraidWord.snd_integralSeifertMatrix_apply w a b
  rw [hsub]
  exact (KnotTheory.isKnotSeifertMatrix_submatrix_equiv_iff w.seifertLoopsFinEquiv
    w.seifertMatrix).mpr (isKnotSeifertMatrix_of_isKnot hk)

/-- The canonical Seifert surface of a braid word `w` closing to a knot has an even number
`2 * g` of basis loops. -/
theorem exists_card_seifertLoops_eq_two_mul_of_isKnot {m : ℕ} {w : BraidWord (m + 1)}
    (hk : (⟨m, w.toBraid⟩ : MarkovBraid).IsKnot) :
    ∃ g : ℕ, #w.seifertLoops = 2 * g := by
  obtain ⟨g, hg⟩ := (isKnotSeifertMatrix_of_isKnot hk).exists_card_eq_two_mul
  rw [Fintype.card_coe] at hg
  exact ⟨g, hg⟩

private lemma neg_one_pow_two_mul_int (g : ℕ) : (-1 : ℤ) ^ (2 * g) = 1 := by
  rw [pow_mul, neg_one_sq, one_pow]

private lemma neg_one_pow_two_mul_zmod (g : ℕ) : (-1 : ZMod 4) ^ (2 * g) = 1 := by
  rw [pow_mul, neg_one_sq, one_pow]

private lemma eval₂_neg_one_alexanderMatrix_det_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (KnotTheory.alexanderMatrix V).det =
      (-1 : ℤ) ^ Fintype.card ι * (V + Vᵀ).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, KnotTheory.map_eval₂_alexanderMatrix]
  have hmat : ((-1 : ℤˣ) : ℤ) • V.map (RingHom.id ℤ) - (V.map (RingHom.id ℤ))ᵀ = -(V + Vᵀ) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, RingHom.id_apply,
      Units.val_neg, Units.val_one, smul_eq_mul, Matrix.transpose_apply, Matrix.neg_apply,
      Matrix.add_apply]
    ring
  rw [hmat, Matrix.det_neg]

private lemma eval₂_neg_one_alexander_eq_pow_mul_det {m g : ℕ} {w : BraidWord (m + 1)}
    (hg : #w.seifertLoops = 2 * g) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (KnotTheory.alexander w.seifertMatrix) =
      (-1 : ℤ) ^ g * LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
        (KnotTheory.alexanderMatrix w.seifertMatrix).det := by
  rw [KnotTheory.eval₂_neg_one_alexander_eq_det, eval₂_neg_one_alexanderMatrix_det_eq,
    Fintype.card_coe, hg]
  have hpow1 : (-1 : ℤ) ^ (2 * g / 2 + 2 * g) = (-1 : ℤ) ^ g := by
    have hdiv : 2 * g / 2 + 2 * g = g + 2 * g := by omega
    rw [hdiv, pow_add, neg_one_pow_two_mul_int, mul_one]
  rw [hpow1, neg_one_pow_two_mul_int, one_mul]

/-- For a positive braid word `w` whose closure is a knot, `δ(B_w)` agrees in `ZMod 4` with the
unshifted Alexander determinant `Δ_w(-1) = det(tV - Vᵀ)|_{t = -1}`. -/
theorem deltaInvariant_plabicFenceMatrix_eq_eval₂_neg_one_alexanderMatrix {m : ℕ}
    {w : BraidWord (m + 1)} (hw : w.IsPositive)
    (hk : (⟨m, w.toBraid⟩ : MarkovBraid).IsKnot) :
    deltaInvariant (plabicFenceMatrix w) =
      ((LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
        (KnotTheory.alexanderMatrix w.seifertMatrix).det : ℤ) : ZMod 4) := by
  obtain ⟨g, hg⟩ := exists_card_seifertLoops_eq_two_mul_of_isKnot hk
  let V : Matrix (Fin #w.seifertLoops) (Fin #w.seifertLoops) ℤ :=
    w.seifertMatrix.submatrix w.seifertLoopsFinEquiv w.seifertLoopsFinEquiv
  have hB : plabicFenceMatrix w = Vᵀ - V := by
    ext a b
    rw [plabicFenceMatrix_eq_transpose_sub hw]
    rfl
  have hVdet : (V - Vᵀ).det = 1 :=
    KnotTheory.isKnotSeifertMatrix_iff.mp
      ((KnotTheory.isKnotSeifertMatrix_submatrix_equiv_iff w.seifertLoopsFinEquiv
        w.seifertMatrix).mpr (isKnotSeifertMatrix_of_isKnot hk))
  have hpow : (-1 : ℤ) ^ #w.seifertLoops = 1 := by
    rw [hg, neg_one_pow_two_mul_int]
  have hBdet : (plabicFenceMatrix w).det = 1 := by
    rw [hB, show Vᵀ - V = -(V - Vᵀ) by simp [sub_eq_add_neg], Matrix.det_neg, Fintype.card_fin,
      hpow, one_mul, hVdet]
  have hdelta : deltaInvariant (plabicFenceMatrix w) = (-1 : ZMod 4) ^ g := by
    rw [deltaInvariant_even hg (plabicFenceMatrix_transpose_eq_neg w), hBdet, mul_one,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
  have harf := KnotTheory.eval₂_neg_one_alexander_modEq_eight_arf
    (KnotTheory.isKnotSeifertMatrix_iff.mp (isKnotSeifertMatrix_of_isKnot hk))
  have hdvd8 : (8 : ℤ) ∣
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (KnotTheory.alexander w.seifertMatrix) -
        (1 + 4 * ((KnotTheory.seifertArfInvariant w.seifertMatrix).val : ℤ)) :=
    Int.modEq_iff_dvd.mp harf.symm
  have hdvd4 : (4 : ℤ) ∣
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (KnotTheory.alexander w.seifertMatrix) -
        1 := by
    obtain ⟨q, hq⟩ := hdvd8
    refine ⟨2 * q + ((KnotTheory.seifertArfInvariant w.seifertMatrix).val : ℤ), ?_⟩
    linarith
  have halex4 : ((LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
      (KnotTheory.alexander w.seifertMatrix) : ℤ) : ZMod 4) = 1 := by
    have hz : ((LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
        (KnotTheory.alexander w.seifertMatrix) - 1 : ℤ) : ZMod 4) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hdvd4
    rw [Int.cast_sub, Int.cast_one] at hz
    exact sub_eq_zero.mp hz
  have heval_alex := eval₂_neg_one_alexander_eq_pow_mul_det hg
  rw [heval_alex, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at halex4
  have hmul : ((LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
      (KnotTheory.alexanderMatrix w.seifertMatrix).det : ℤ) : ZMod 4) = (-1 : ZMod 4) ^ g := by
    calc ((LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
            (KnotTheory.alexanderMatrix w.seifertMatrix).det : ℤ) : ZMod 4)
        = ((-1 : ZMod 4) ^ g * (-1 : ZMod 4) ^ g) *
            ((LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
              (KnotTheory.alexanderMatrix w.seifertMatrix).det : ℤ) : ZMod 4) := by
          rw [← pow_add, ← two_mul, neg_one_pow_two_mul_zmod, one_mul]
      _ = (-1 : ZMod 4) ^ g * ((-1 : ZMod 4) ^ g *
            ((LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
              (KnotTheory.alexanderMatrix w.seifertMatrix).det : ℤ) : ZMod 4)) := by
          rw [mul_assoc]
      _ = (-1 : ZMod 4) ^ g := by rw [halex4, mul_one]
  rw [hdelta, hmul]

/-- Conway-normalized form of `deltaInvariant_plabicFenceMatrix_eq_eval₂_neg_one_alexanderMatrix`:
multiplying `δ(B_w)` by `(-1)^g` recovers `TauCeti.KnotTheory.alexander w.seifertMatrix` evaluated
at `T = -1` modulo `4`. -/
theorem deltaInvariant_plabicFenceMatrix_mul_neg_one_pow {m g : ℕ} {w : BraidWord (m + 1)}
    (hw : w.IsPositive) (hk : (⟨m, w.toBraid⟩ : MarkovBraid).IsKnot)
    (hg : #w.seifertLoops = 2 * g) :
    ((-1 : ZMod 4) ^ g) * deltaInvariant (plabicFenceMatrix w) =
      ((LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
        (KnotTheory.alexander w.seifertMatrix) : ℤ) : ZMod 4) := by
  rw [eval₂_neg_one_alexander_eq_pow_mul_det hg, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, deltaInvariant_plabicFenceMatrix_eq_eval₂_neg_one_alexanderMatrix hw hk]

private lemma zmod8_natAbs_iff (d r : ℤ) :
    ((d.natAbs : ℤ) ≡ r [ZMOD 8] ∨ (d.natAbs : ℤ) ≡ -r [ZMOD 8]) ↔
      (d ≡ r [ZMOD 8] ∨ d ≡ -r [ZMOD 8]) := by
  rcases Int.natAbs_eq d with hd | hd
  · rw [← hd]
  · have hneg : (d.natAbs : ℤ) = -d := by omega
    rw [hneg]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by simpa using h1.neg))
        (fun h2 ↦ Or.inl (by simpa using h2.neg)),
      fun h ↦ h.elim (fun h1 ↦ Or.inr h1.neg) (fun h2 ↦ Or.inl (by simpa using h2.neg))⟩

private lemma zmod8_neg_or_self_iff {a b r : ℤ} (h : a = b ∨ a = -b) :
    (a ≡ r [ZMOD 8] ∨ a ≡ -r [ZMOD 8]) ↔ (b ≡ r [ZMOD 8] ∨ b ≡ -r [ZMOD 8]) := by
  rcases h with rfl | rfl
  · exact Iff.rfl
  · constructor <;> rintro (h1 | h2)
    · exact Or.inr (by simpa using h1.neg)
    · exact Or.inl (by simpa using h2.neg)
    · exact Or.inr (by simpa using h1.neg)
    · exact Or.inl (by simpa using h2.neg)

private lemma eval₂_neg_one_alexanderMatrix_det_eq_pm_alexander {m : ℕ}
    {w : BraidWord (m + 1)} (hk : (⟨m, w.toBraid⟩ : MarkovBraid).IsKnot) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
        (KnotTheory.alexanderMatrix w.seifertMatrix).det =
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (KnotTheory.alexander w.seifertMatrix) ∨
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
        (KnotTheory.alexanderMatrix w.seifertMatrix).det =
      -(LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
          (KnotTheory.alexander w.seifertMatrix)) := by
  obtain ⟨g, hg⟩ := exists_card_seifertLoops_eq_two_mul_of_isKnot hk
  have heval := eval₂_neg_one_alexander_eq_pow_mul_det hg
  rcases Nat.even_or_odd g with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk2 : (-1 : ℤ) ^ (k + k) = 1 := by rw [← two_mul, neg_one_pow_two_mul_int]
    rw [hk2, one_mul] at heval
    exact Or.inl heval.symm
  · have hk2 : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_one, neg_one_pow_two_mul_int, one_mul]
    rw [hk2] at heval
    exact Or.inr (by linarith)

/-- Levine–Robertello Arf dichotomy via `knotDeterminant` for any closed braid knot:
`seifertArfInvariant w.seifertMatrix = 0 ↔ knotDeterminant w.seifertMatrix ≡ ±1 (mod 8)`. -/
theorem seifertArfInvariant_eq_zero_iff_knotDeterminant_modEq_eight_of_isKnot {m : ℕ}
    {w : BraidWord (m + 1)} (hk : (⟨m, w.toBraid⟩ : MarkovBraid).IsKnot) :
    KnotTheory.seifertArfInvariant w.seifertMatrix = 0 ↔
      (KnotTheory.knotDeterminant w.seifertMatrix : ℤ) ≡ 1 [ZMOD 8] ∨
        (KnotTheory.knotDeterminant w.seifertMatrix : ℤ) ≡ -1 [ZMOD 8] :=
  KnotTheory.seifertArfInvariant_eq_zero_iff_knotDeterminant_modEq_eight
    (KnotTheory.isKnotSeifertMatrix_iff.mp (isKnotSeifertMatrix_of_isKnot hk))

/-- Levine–Robertello Arf dichotomy via `knotDeterminant` for any closed braid knot:
`seifertArfInvariant w.seifertMatrix = 1 ↔ knotDeterminant w.seifertMatrix ≡ ±3 (mod 8)`. -/
theorem seifertArfInvariant_eq_one_iff_knotDeterminant_modEq_eight_of_isKnot {m : ℕ}
    {w : BraidWord (m + 1)} (hk : (⟨m, w.toBraid⟩ : MarkovBraid).IsKnot) :
    KnotTheory.seifertArfInvariant w.seifertMatrix = 1 ↔
      (KnotTheory.knotDeterminant w.seifertMatrix : ℤ) ≡ 3 [ZMOD 8] ∨
        (KnotTheory.knotDeterminant w.seifertMatrix : ℤ) ≡ -3 [ZMOD 8] :=
  KnotTheory.seifertArfInvariant_eq_one_iff_knotDeterminant_modEq_eight
    (KnotTheory.isKnotSeifertMatrix_iff.mp (isKnotSeifertMatrix_of_isKnot hk))

/-- Direct unshifted Alexander determinant version of the Arf = 0 characterization modulo `8`. -/
theorem seifertArfInvariant_eq_zero_iff_eval₂_neg_one_alexanderMatrix_modEq_eight {m : ℕ}
    {w : BraidWord (m + 1)} (hk : (⟨m, w.toBraid⟩ : MarkovBraid).IsKnot) :
    KnotTheory.seifertArfInvariant w.seifertMatrix = 0 ↔
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
          (KnotTheory.alexanderMatrix w.seifertMatrix).det ≡ 1 [ZMOD 8] ∨
        LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
          (KnotTheory.alexanderMatrix w.seifertMatrix).det ≡ -1 [ZMOD 8] := by
  have hdet : (w.seifertMatrix - w.seifertMatrixᵀ).det = 1 :=
    KnotTheory.isKnotSeifertMatrix_iff.mp (isKnotSeifertMatrix_of_isKnot hk)
  rw [KnotTheory.seifertArfInvariant_eq_zero_iff_knotDeterminant_modEq_eight hdet,
    KnotTheory.knotDeterminant_def, zmod8_natAbs_iff,
    ← zmod8_neg_or_self_iff (eval₂_neg_one_alexanderMatrix_det_eq_pm_alexander hk)]

/-- Direct unshifted Alexander determinant version of the Arf = 1 characterization modulo `8`. -/
theorem seifertArfInvariant_eq_one_iff_eval₂_neg_one_alexanderMatrix_modEq_eight {m : ℕ}
    {w : BraidWord (m + 1)} (hk : (⟨m, w.toBraid⟩ : MarkovBraid).IsKnot) :
    KnotTheory.seifertArfInvariant w.seifertMatrix = 1 ↔
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
          (KnotTheory.alexanderMatrix w.seifertMatrix).det ≡ 3 [ZMOD 8] ∨
        LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
          (KnotTheory.alexanderMatrix w.seifertMatrix).det ≡ -3 [ZMOD 8] := by
  have hdet : (w.seifertMatrix - w.seifertMatrixᵀ).det = 1 :=
    KnotTheory.isKnotSeifertMatrix_iff.mp (isKnotSeifertMatrix_of_isKnot hk)
  rw [KnotTheory.seifertArfInvariant_eq_one_iff_knotDeterminant_modEq_eight hdet,
    KnotTheory.knotDeterminant_def, zmod8_natAbs_iff,
    ← zmod8_neg_or_self_iff (eval₂_neg_one_alexanderMatrix_det_eq_pm_alexander hk)]

end KnotAlexanderAndArf

/-! ### 3. Two-Strand Torus Knots `(2, 3)` and `(2, 7)`: Same `δ`, Different Arf -/

section TorusKnots

/-- Every two-strand torus braid word `torusBraidWord r = [(0, 1), …, (0, 1)]` is positive. -/
theorem torusBraidWord_isPositive (r : ℕ) : (BraidWord.torusBraidWord r).IsPositive := by
  rw [BraidWord.isPositive_iff]
  intro x hx
  rw [BraidWord.torusBraidWord_def, List.mem_replicate] at hx
  exact hx.2 ▸ rfl

/-- The number of canonical Seifert loops of `torusBraidWord (k + 1)` equals `k`. -/
theorem card_seifertLoops_torusBraidWord_succ (k : ℕ) :
    #(BraidWord.torusBraidWord (k + 1)).seifertLoops = k := by
  have h := Fintype.card_congr (BraidWord.seifertLoopsTorusBraidWordEquiv (k + 1))
  simpa using h.symm

/-- `torusTwoSeifertMatrix k` satisfies `(Vᵀ - V) = linearA k`. -/
theorem torusTwoSeifertMatrix_sub_transpose_eq_linearA (k : ℕ) :
    (BraidWord.torusTwoSeifertMatrix k)ᵀ - BraidWord.torusTwoSeifertMatrix k = linearA k := by
  ext i j
  rw [Matrix.sub_apply, Matrix.transpose_apply, BraidWord.torusTwoSeifertMatrix_apply,
    BraidWord.torusTwoSeifertMatrix_apply, linearA_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    rw [ite_eq_right hji, ite_eq_right hij]
    split_ifs <;> first | rfl | omega

private lemma strictMono_eq_of_range_eq {α : Type*} [LinearOrder α] {k : ℕ}
    {f g : Fin k → α} (hf : StrictMono f) (hg : StrictMono g)
    (hrange : Set.range f = Set.range g) : f = g := by
  funext i
  have key : ∀ m : ℕ, ∀ x : Fin k, (x : ℕ) = m → f x = g x := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rintro x rfl
      obtain ⟨y, hy⟩ := hrange ▸ Set.mem_range_self x
      obtain ⟨z, hz⟩ := hrange.symm ▸ Set.mem_range_self x
      by_contra hne
      rcases lt_trichotomy y x with hyx | rfl | hxy
      · have hfy := ih y (Fin.lt_def.mp hyx) y rfl
        rw [hy] at hfy
        exact (hf hyx).ne hfy
      · exact hne hy.symm
      · rcases lt_trichotomy z x with hzx | rfl | hxz
        · have hgz := ih z (Fin.lt_def.mp hzx) z rfl
          rw [hz] at hgz
          exact (hg hzx).ne hgz.symm
        · exact hne hz
        · have h1 : g x < g y := hg hxy
          have h2 : f x < f z := hf hxz
          rw [hy] at h1
          rw [hz] at h2
          exact lt_asymm h1 h2
  exact key i.1 i rfl

private lemma seifertLoopsFinEquiv_cast_torusBraidWord (k : ℕ) :
    ∀ a : Fin k,
      (BraidWord.torusBraidWord (k + 1)).seifertLoopsFinEquiv
          (Fin.cast (card_seifertLoops_torusBraidWord_succ k).symm a) =
        BraidWord.seifertLoopsTorusBraidWordEquiv (k + 1) a := by
  let w := BraidWord.torusBraidWord (k + 1)
  let h := card_seifertLoops_torusBraidWord_succ k
  let f : Fin k → ℕ ×ₗ ℕ := fun a ↦ toLex (w.seifertLoopsFinEquiv (Fin.cast h.symm a)).1
  let g : Fin k → ℕ ×ₗ ℕ := fun a ↦ toLex (BraidWord.seifertLoopsTorusBraidWordEquiv (k + 1) a).1
  have hf : StrictMono f := fun a b hab ↦
    w.strictMono_toLex_seifertLoopsFinEquiv (Fin.lt_def.mpr (Fin.lt_def.mp hab))
  have hg : StrictMono g := fun a b hab ↦ by
    change toLex ((a : ℕ), (a : ℕ) + 1) < toLex ((b : ℕ), (b : ℕ) + 1)
    exact Prod.Lex.left _ _ (Fin.lt_def.mp hab)
  have hrange : Set.range f = Set.range g := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      let y := w.seifertLoopsFinEquiv (Fin.cast h.symm a)
      let b := (BraidWord.seifertLoopsTorusBraidWordEquiv (k + 1)).symm y
      refine ⟨b, ?_⟩
      change toLex (BraidWord.seifertLoopsTorusBraidWordEquiv (k + 1) b).1 = toLex y.1
      rw [Equiv.apply_symm_apply]
    · rintro ⟨b, rfl⟩
      let y := BraidWord.seifertLoopsTorusBraidWordEquiv (k + 1) b
      let c := w.seifertLoopsFinEquiv.symm y
      refine ⟨Fin.cast h c, ?_⟩
      change toLex (w.seifertLoopsFinEquiv (Fin.cast h.symm (Fin.cast h c))).1 = toLex y.1
      rw [Fin.cast_cast, Fin.cast_refl]
      dsimp only [id_eq, c]
      rw [Equiv.apply_symm_apply]
  have heq := strictMono_eq_of_range_eq hf hg hrange
  intro a
  have ha := congrFun heq a
  apply Subtype.ext
  exact Equiv.injective toLex ha

/-- Under the canonical size identification `#(torusBraidWord (k + 1)).seifertLoops = k`, the
plabic fence matrix of `torusBraidWord (k + 1)` equals `linearA k`. -/
theorem plabicFenceMatrix_torusBraidWord_submatrix (k : ℕ) :
    (plabicFenceMatrix (BraidWord.torusBraidWord (k + 1))).submatrix
        (Fin.cast (card_seifertLoops_torusBraidWord_succ k).symm)
        (Fin.cast (card_seifertLoops_torusBraidWord_succ k).symm) =
      linearA k := by
  ext a b
  rw [Matrix.submatrix_apply,
    plabicFenceMatrix_eq_transpose_sub (torusBraidWord_isPositive (k + 1)),
    ← torusTwoSeifertMatrix_sub_transpose_eq_linearA k]
  let w := BraidWord.torusBraidWord (k + 1)
  let h := (card_seifertLoops_torusBraidWord_succ k).symm
  change w.seifertMatrix (w.seifertLoopsFinEquiv (Fin.cast h b))
      (w.seifertLoopsFinEquiv (Fin.cast h a)) -
    w.seifertMatrix (w.seifertLoopsFinEquiv (Fin.cast h a))
      (w.seifertLoopsFinEquiv (Fin.cast h b)) =
    BraidWord.torusTwoSeifertMatrix k b a - BraidWord.torusTwoSeifertMatrix k a b
  rw [seifertLoopsFinEquiv_cast_torusBraidWord, seifertLoopsFinEquiv_cast_torusBraidWord]
  have hsub :=
    congrFun (congrFun (BraidWord.submatrix_seifertMatrix_torusBraidWord (k + 1)) b) a
  have hsub' :=
    congrFun (congrFun (BraidWord.submatrix_seifertMatrix_torusBraidWord (k + 1)) a) b
  rw [Matrix.submatrix_apply] at hsub hsub'
  rw [hsub, hsub']
  rfl

private lemma deltaInvariant_cast {m n : ℕ} (h : m = n) (B : Matrix (Fin n) (Fin n) ℤ) :
    deltaInvariant (B.submatrix (Fin.cast h) (Fin.cast h)) = deltaInvariant B := by
  cases h; rfl

/-- The `δ`-invariant of the plabic fence of `torusBraidWord (k + 1)` equals `(k + 1 : ZMod 4)`.
-/
theorem deltaInvariant_plabicFenceMatrix_torusBraidWord (k : ℕ) :
    deltaInvariant (plabicFenceMatrix (BraidWord.torusBraidWord (k + 1))) =
      ((k : ℤ) + 1 : ZMod 4) := by
  have h := (card_seifertLoops_torusBraidWord_succ k).symm
  rw [← deltaInvariant_cast h (plabicFenceMatrix (BraidWord.torusBraidWord (k + 1))),
    plabicFenceMatrix_torusBraidWord_submatrix k, deltaInvariant_linearA]

private lemma neg_torusTwoSeifertMatrix_add_transpose_eq_tridiagonal (k : ℕ) :
    -(BraidWord.torusTwoSeifertMatrix k + (BraidWord.torusTwoSeifertMatrix k)ᵀ) =
      Matrix.tridiagonalMatrix (fun _ ↦ (-1 : ℤ)) (fun _ ↦ 2) (fun _ ↦ -1) k := by
  ext i j
  rw [Matrix.neg_apply, Matrix.add_apply, Matrix.transpose_apply,
    BraidWord.torusTwoSeifertMatrix_apply, BraidWord.torusTwoSeifertMatrix_apply,
    Matrix.tridiagonalMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    rw [ite_eq_right hij, ite_eq_right hji, ite_eq_right hval]
    split_ifs <;> first | rfl | omega

private lemma det_neg_torusTwoSeifertMatrix_add_transpose (k : ℕ) :
    (-(BraidWord.torusTwoSeifertMatrix k + (BraidWord.torusTwoSeifertMatrix k)ᵀ)).det =
      (k : ℤ) + 1 := by
  rw [neg_torusTwoSeifertMatrix_add_transpose_eq_tridiagonal]
  refine Matrix.det_tridiagonalMatrix_eq_of_threeTerm (u := fun r : ℕ ↦ (r : ℤ) + 1)
    (by simp) (fun _ ↦ by simp) fun r _ ↦ ?_
  push_cast
  ring

/-- Exact determinant of `V + Vᵀ` for `V = torusTwoSeifertMatrix k`. -/
theorem det_add_transpose_torusTwoSeifertMatrix (k : ℕ) :
    (BraidWord.torusTwoSeifertMatrix k + (BraidWord.torusTwoSeifertMatrix k)ᵀ).det =
      (-1 : ℤ) ^ k * ((k : ℤ) + 1) := by
  have h := det_neg_torusTwoSeifertMatrix_add_transpose k
  rw [Matrix.det_neg, Fintype.card_fin] at h
  calc (BraidWord.torusTwoSeifertMatrix k + (BraidWord.torusTwoSeifertMatrix k)ᵀ).det
      = (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k *
          (BraidWord.torusTwoSeifertMatrix k + (BraidWord.torusTwoSeifertMatrix k)ᵀ).det) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, neg_one_pow_two_mul_int, one_mul]
    _ = (-1 : ℤ) ^ k * ((k : ℤ) + 1) := by rw [h]

/-- Exact value of the unshifted Alexander determinant at `-1` for `torusBraidWord (k + 1)`:
`Δ_{σ₁^{k+1}}(-1) = det(-V - Vᵀ) = k + 1`. -/
theorem eval₂_neg_one_alexanderMatrix_torusBraidWord (k : ℕ) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
        (KnotTheory.alexanderMatrix (BraidWord.torusBraidWord (k + 1)).seifertMatrix).det =
      (k : ℤ) + 1 := by
  rw [← Matrix.det_submatrix_equiv_self (BraidWord.seifertLoopsTorusBraidWordEquiv (k + 1)),
    ← Matrix.alexanderMatrix_submatrix, BraidWord.submatrix_seifertMatrix_torusBraidWord (k + 1),
    eval₂_neg_one_alexanderMatrix_det_eq, Fintype.card_fin,
    det_add_transpose_torusTwoSeifertMatrix, ← mul_assoc, ← pow_add, ← two_mul,
    neg_one_pow_two_mul_int, one_mul]
  simp

/-- The `(2, 3)` and `(2, 7)` torus knots presented as the positive 2-braids `σ₁^3` and `σ₁^7`
have the same `δ`-invariant (`3 : ZMod 4`) and distinct Arf invariants (`1` vs `0`). -/
theorem trefoil_vs_torus_two_seven_plabic_same_delta_diff_arf :
    (⟨1, (BraidWord.torusBraidWord 3).toBraid⟩ : MarkovBraid).IsKnot ∧
      (⟨1, (BraidWord.torusBraidWord 7).toBraid⟩ : MarkovBraid).IsKnot ∧
      (BraidWord.torusBraidWord 3).IsPositive ∧
      (BraidWord.torusBraidWord 7).IsPositive ∧
      deltaInvariant (plabicFenceMatrix (BraidWord.torusBraidWord 3)) = 3 ∧
      deltaInvariant (plabicFenceMatrix (BraidWord.torusBraidWord 7)) = 3 ∧
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
        (KnotTheory.alexanderMatrix (BraidWord.torusBraidWord 3).seifertMatrix).det = 3 ∧
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
        (KnotTheory.alexanderMatrix (BraidWord.torusBraidWord 7).seifertMatrix).det = 7 ∧
      KnotTheory.knotDeterminant (BraidWord.torusBraidWord 3).seifertMatrix = 3 ∧
      KnotTheory.knotDeterminant (BraidWord.torusBraidWord 7).seifertMatrix = 7 ∧
      KnotTheory.seifertArfInvariant (BraidWord.torusBraidWord 3).seifertMatrix = 1 ∧
      KnotTheory.seifertArfInvariant (BraidWord.torusBraidWord 7).seifertMatrix = 0 := by
  have hk3 : (⟨1, (BraidWord.torusBraidWord 3).toBraid⟩ : MarkovBraid).IsKnot := by
    have hEq : (⟨1, (BraidWord.torusBraidWord 3).toBraid⟩ : MarkovBraid) =
        MarkovBraid.twoStrand 3 := by
      rw [MarkovBraid.twoStrand_def, BraidWord.toBraid_torusBraidWord]
      rfl
    rw [hEq, MarkovBraid.isKnot_twoStrand_iff]
    decide
  have hk7 : (⟨1, (BraidWord.torusBraidWord 7).toBraid⟩ : MarkovBraid).IsKnot := by
    have hEq : (⟨1, (BraidWord.torusBraidWord 7).toBraid⟩ : MarkovBraid) =
        MarkovBraid.twoStrand 7 := by
      rw [MarkovBraid.twoStrand_def, BraidWord.toBraid_torusBraidWord]
      rfl
    rw [hEq, MarkovBraid.isKnot_twoStrand_iff]
    decide
  have heval3 : LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
      (KnotTheory.alexanderMatrix (BraidWord.torusBraidWord 3).seifertMatrix).det = 3 := by
    simpa using eval₂_neg_one_alexanderMatrix_torusBraidWord 2
  have heval7 : LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
      (KnotTheory.alexanderMatrix (BraidWord.torusBraidWord 7).seifertMatrix).det = 7 := by
    simpa using eval₂_neg_one_alexanderMatrix_torusBraidWord 6
  have hdet3 : KnotTheory.knotDeterminant (BraidWord.torusBraidWord 3).seifertMatrix = 3 := by
    rw [KnotTheory.knotDeterminant_def]
    rcases eval₂_neg_one_alexanderMatrix_det_eq_pm_alexander hk3 with h | h
    · rw [← h, heval3]; rfl
    · have h' : LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
          (KnotTheory.alexander (BraidWord.torusBraidWord 3).seifertMatrix) = -3 := by omega
      rw [h']; rfl
  have hdet7 : KnotTheory.knotDeterminant (BraidWord.torusBraidWord 7).seifertMatrix = 7 := by
    rw [KnotTheory.knotDeterminant_def]
    rcases eval₂_neg_one_alexanderMatrix_det_eq_pm_alexander hk7 with h | h
    · rw [← h, heval7]; rfl
    · have h' : LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
          (KnotTheory.alexander (BraidWord.torusBraidWord 7).seifertMatrix) = -7 := by omega
      rw [h']; rfl
  have harf3 : KnotTheory.seifertArfInvariant (BraidWord.torusBraidWord 3).seifertMatrix = 1 :=
    (seifertArfInvariant_eq_one_iff_eval₂_neg_one_alexanderMatrix_modEq_eight hk3).mpr
      (Or.inl (by rw [heval3]))
  have harf7 : KnotTheory.seifertArfInvariant (BraidWord.torusBraidWord 7).seifertMatrix = 0 :=
    (seifertArfInvariant_eq_zero_iff_eval₂_neg_one_alexanderMatrix_modEq_eight hk7).mpr
      (Or.inr (by rw [heval7]; decide))
  refine ⟨hk3, hk7, torusBraidWord_isPositive 3, torusBraidWord_isPositive 7, ?_, ?_, heval3,
    heval7, hdet3, hdet7, harf3, harf7⟩
  · exact (deltaInvariant_plabicFenceMatrix_torusBraidWord 2).trans (by decide)
  · exact (deltaInvariant_plabicFenceMatrix_torusBraidWord 6).trans (by decide)

end TorusKnots

/-! ### 4. Reddening Sequences, Linear-$A_n$ Quivers, and the Markov Quiver -/

section ReddeningSequences

/-- An exchange matrix `B` admits a *reddening sequence* if there exists a mutation word `w`
such that every direction in `TauCeti.principalExtendedAtWord B w` is red. -/
def HasReddeningSeq {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) : Prop :=
  ∃ w : List I, ∀ k : I, TauCeti.IsRedDirection (TauCeti.principalExtendedAtWord B w) k

/-- Definitional unfolding of `HasReddeningSeq`. -/
theorem hasReddeningSeq_def {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) :
    HasReddeningSeq B =
      (∃ w : List I, ∀ k : I, TauCeti.IsRedDirection (TauCeti.principalExtendedAtWord B w) k) :=
  (rfl)

/-- Unfolding `HasReddeningSeq B` as existence of a word turning all directions red. -/
@[simp, grind =]
theorem hasReddeningSeq_iff {I : Type*} [DecidableEq I] {B : Matrix I I ℤ} :
    HasReddeningSeq B ↔
      ∃ w : List I, ∀ k : I, TauCeti.IsRedDirection (TauCeti.principalExtendedAtWord B w) k :=
  (Iff.rfl)

/-- An exchange matrix `B` admits a *maximal green sequence* if there exists a green step
sequence `w` (`TauCeti.IsGreenStepSeq B w`) turning every direction in
`principalExtendedAtWord B w` red. -/
def HasMaximalGreenSeq {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) : Prop :=
  ∃ w : List I, TauCeti.IsGreenStepSeq B w ∧
    ∀ k : I, TauCeti.IsRedDirection (TauCeti.principalExtendedAtWord B w) k

/-- Definitional unfolding of `HasMaximalGreenSeq`. -/
theorem hasMaximalGreenSeq_def {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) :
    HasMaximalGreenSeq B =
      (∃ w : List I, TauCeti.IsGreenStepSeq B w ∧
        ∀ k : I, TauCeti.IsRedDirection (TauCeti.principalExtendedAtWord B w) k) :=
  (rfl)

/-- Unfolding `HasMaximalGreenSeq B`. -/
@[simp, grind =]
theorem hasMaximalGreenSeq_iff {I : Type*} [DecidableEq I] {B : Matrix I I ℤ} :
    HasMaximalGreenSeq B ↔
      ∃ w : List I, TauCeti.IsGreenStepSeq B w ∧
        ∀ k : I, TauCeti.IsRedDirection (TauCeti.principalExtendedAtWord B w) k :=
  (Iff.rfl)

/-- Every maximal green sequence yields a reddening sequence. -/
theorem HasMaximalGreenSeq.hasReddeningSeq {I : Type*} [DecidableEq I] {B : Matrix I I ℤ}
    (h : HasMaximalGreenSeq B) : HasReddeningSeq B :=
  let ⟨w, _, hw⟩ := h
  ⟨w, hw⟩

private def linearAGreenPrefix (n : ℕ) : ℕ → List (Fin n)
  | 0 => []
  | t + 1 =>
    if h : t < n then linearAGreenPrefix n t ++ [⟨n - 1 - t, by omega⟩]
    else linearAGreenPrefix n t

private lemma linearAGreenPrefix_invariant (n t : ℕ) (ht : t ≤ n) :
    TauCeti.IsGreenStepSeq (linearA n) (linearAGreenPrefix n t) ∧
      ((TauCeti.principalExtendedAtWord (linearA n) (linearAGreenPrefix n t)).submatrix
          Function.Embedding.inl id =
        Matrix.of fun i j : Fin n ↦
          if ((i : ℕ) < n - t ↔ (j : ℕ) < n - t) then linearA n i j else -linearA n i j) ∧
      TauCeti.framedCMatrix (TauCeti.principalExtendedAtWord (linearA n)
        (linearAGreenPrefix n t)) =
        Matrix.diagonal fun i : Fin n ↦ if n - t ≤ (i : ℕ) then (-1 : ℤ) else 1 := by
  induction t with
  | zero =>
    have h0 : linearAGreenPrefix n 0 = [] := rfl
    refine ⟨by rw [h0]; exact TauCeti.isGreenStepSeq_nil _, ?_, ?_⟩
    · ext i j
      rw [h0, TauCeti.principalExtendedAtWord_nil, TauCeti.submatrix_inl_principalExtendedMatrix,
        Matrix.of_apply]
      have hi : (i : ℕ) < n - 0 := by have := i.isLt; omega
      have hj : (j : ℕ) < n - 0 := by have := j.isLt; omega
      rw [ite_eq_left (by simp only [hi, hj])]
    · ext i j
      rw [h0, TauCeti.principalExtendedAtWord_nil, TauCeti.framedCMatrix_principalExtendedMatrix,
        Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        have hnot : ¬ n - 0 ≤ (i : ℕ) := by have := i.isLt; omega
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hnot]
      · rw [ite_eq_right hij, ite_eq_right hij]
  | succ t ih =>
    have ht_lt : t < n := by omega
    obtain ⟨hgreen, hB, hC⟩ := ih (by omega)
    let k : Fin n := ⟨n - 1 - t, by omega⟩
    let w := linearAGreenPrefix n t
    let M := TauCeti.principalExtendedAtWord (linearA n) w
    have hm_eq : n - t = (k : ℕ) + 1 := by dsimp [k]; omega
    have hm'_eq : n - (t + 1) = (k : ℕ) := by dsimp [k]; omega
    have hprefix : linearAGreenPrefix n (t + 1) = w ++ [k] := by
      change (if h : t < n then linearAGreenPrefix n t ++ [⟨n - 1 - t, by omega⟩]
        else linearAGreenPrefix n t) = w ++ [k]
      rw [dite_eq_left ht_lt]
    have hk_green : TauCeti.IsGreenDirection M k := by
      intro j
      have hCj : M (Sum.inr j) k = TauCeti.framedCMatrix M k j := rfl
      rw [hCj, hC, Matrix.diagonal_apply]
      by_cases hkj : k = j
      · have hnot : ¬ n - t ≤ (k : ℕ) := by rw [hm_eq]; omega
        rw [ite_eq_left hkj, ite_eq_right hnot]
        exact zero_le_one
      · rw [ite_eq_right hkj]
    have hB_sink : TauCeti.IsDiagramSink (M.submatrix Function.Embedding.inl id) k := by
      rw [TauCeti.isDiagramSink_iff]
      constructor
      · intro i
        rw [hB, Matrix.of_apply, hm_eq, linearA_apply]
        split_ifs <;> omega
      · intro j
        rw [hB, Matrix.of_apply, hm_eq, linearA_apply]
        split_ifs <;> omega
    rw [hprefix]
    refine ⟨(TauCeti.isGreenStepSeq_append_singleton _ _ _).mpr ⟨hgreen, hk_green⟩, ?_, ?_⟩
    · ext i j
      rw [TauCeti.principalExtendedAtWord_append_singleton,
        ← TauCeti.matrixMutation_refl_submatrix_row Function.Embedding.inl,
        TauCeti.matrixMutation_of_isDiagramSink hB_sink, hB, Matrix.of_apply, Matrix.of_apply,
        hm_eq, hm'_eq]
      by_cases hik : i = k <;> by_cases hjk : j = k
      · rw [hik, hjk, linearA_apply]; simp
      · have hval : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
        have hjlt : ((j : ℕ) < (k : ℕ)) ↔ ((j : ℕ) < (k : ℕ) + 1) := by omega
        rw [hik, ite_eq_left (Or.inl rfl)]
        simp only [hjlt, Nat.lt_succ_self, Nat.lt_irrefl, true_iff, false_iff]
        split_ifs <;> first | rfl | exact neg_neg _
      · have hval : (i : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hik
        have hilt : ((i : ℕ) < (k : ℕ)) ↔ ((i : ℕ) < (k : ℕ) + 1) := by omega
        rw [hjk, ite_eq_left (Or.inr rfl)]
        simp only [hilt, Nat.lt_succ_self, Nat.lt_irrefl, iff_true, iff_false]
        split_ifs <;> first | rfl | exact neg_neg _
      · have hival : (i : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hik
        have hjval : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
        have hilt : ((i : ℕ) < (k : ℕ)) ↔ ((i : ℕ) < (k : ℕ) + 1) := by omega
        have hjlt : ((j : ℕ) < (k : ℕ)) ↔ ((j : ℕ) < (k : ℕ) + 1) := by omega
        rw [ite_eq_right (not_or.mpr ⟨hik, hjk⟩)]
        simp only [hilt, hjlt]
    · ext i j
      rw [TauCeti.principalExtendedAtWord_append_singleton, Matrix.diagonal_apply, hm'_eq]
      by_cases hik : i = k
      · rw [hik, TauCeti.framedCMatrix_matrixMutation_apply_same, Pi.neg_apply, hC,
          Matrix.diagonal_apply]
        by_cases hkj : k = j
        · have hnot : ¬ n - t ≤ (k : ℕ) := by rw [hm_eq]; omega
          rw [ite_eq_left hkj, ite_eq_left hkj, ite_eq_right hnot, ite_eq_left (le_refl _)]
        · rw [ite_eq_right hkj, ite_eq_right hkj, neg_zero]
      · rw [TauCeti.framedCMatrix_matrixMutation_apply_of_ne hik]
        have hrow_le : M (Sum.inl k) i ≤ 0 := by
          have h := (TauCeti.isDiagramSink_iff _ _).mp hB_sink
          exact h.2 i
        have hpos_zero : (M (Sum.inl k) i)⁺ = 0 := posPart_eq_zero.mpr hrow_le
        have hC_nonneg : 0 ≤ TauCeti.framedCMatrix M k j := by
          rw [hC, Matrix.diagonal_apply]
          by_cases hkj : k = j
          · have hnot : ¬ n - t ≤ (k : ℕ) := by rw [hm_eq]; omega
            rw [ite_eq_left hkj, ite_eq_right hnot]
            exact zero_le_one
          · rw [ite_eq_right hkj]
        have hneg_zero : (TauCeti.framedCMatrix M k j)⁻ = 0 := negPart_eq_zero.mpr hC_nonneg
        rw [hpos_zero, hneg_zero, mul_zero, zero_mul, add_zero, sub_zero, hC,
          Matrix.diagonal_apply]
        have hle_iff : (k : ℕ) ≤ (i : ℕ) ↔ n - t ≤ (i : ℕ) := by
          have : (i : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hik
          rw [hm_eq]; omega
        by_cases hij : i = j
        · rw [ite_eq_left hij, ite_eq_left hij]
          simp only [hle_iff]
        · rw [ite_eq_right hij, ite_eq_right hij]

/-- Every linear-$A_n$ exchange matrix (`linearA n`) admits a maximal green sequence. -/
theorem hasMaximalGreenSeq_linearA (n : ℕ) : HasMaximalGreenSeq (linearA n) := by
  obtain ⟨hgreen, -, hC⟩ := linearAGreenPrefix_invariant n n le_rfl
  refine ⟨linearAGreenPrefix n n, hgreen, fun k j ↦ ?_⟩
  have hCj : TauCeti.principalExtendedAtWord (linearA n) (linearAGreenPrefix n n) (Sum.inr j) k =
      TauCeti.framedCMatrix
        (TauCeti.principalExtendedAtWord (linearA n) (linearAGreenPrefix n n)) k j := rfl
  rw [hCj, hC, Matrix.diagonal_apply]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]

/-- Every linear-$A_n$ exchange matrix (`linearA n`) admits a reddening sequence. -/
theorem hasReddeningSeq_linearA (n : ℕ) : HasReddeningSeq (linearA n) :=
  (hasMaximalGreenSeq_linearA n).hasReddeningSeq

private lemma matrixAtWord_markovExchangeMatrix (w : List (Fin 3)) :
    TauCeti.matrixAtWord TauCeti.markovExchangeMatrix w = TauCeti.markovExchangeMatrix ∨
      TauCeti.matrixAtWord TauCeti.markovExchangeMatrix w = -TauCeti.markovExchangeMatrix := by
  induction w using List.reverseRecOn with
  | nil => left; rfl
  | append_singleton u k ih =>
    rw [TauCeti.matrixAtWord_append, TauCeti.matrixAtWord_singleton,
      TauCeti.squareMatrixMutation_def]
    rcases ih with h | h <;> rw [h]
    · exact Or.inr (TauCeti.matrixMutation_markovExchangeMatrix k)
    · exact Or.inl (TauCeti.matrixMutation_neg_markovExchangeMatrix k)

private lemma sum_erase_posPart_markovExchangeMatrix (k : Fin 3) :
    (∑ i ∈ Finset.univ.erase k, (TauCeti.markovExchangeMatrix k i)⁺) = 2 := by
  fin_cases k <;> decide

private lemma sum_erase_negPart_markovExchangeMatrix (k : Fin 3) :
    (∑ i ∈ Finset.univ.erase k, (TauCeti.markovExchangeMatrix k i)⁻) = 2 := by
  fin_cases k <;> decide

private lemma sum_erase_posPart_neg_markovExchangeMatrix (k : Fin 3) :
    (∑ i ∈ Finset.univ.erase k, ((-TauCeti.markovExchangeMatrix) k i)⁺) = 2 := by
  fin_cases k <;> decide

private lemma sum_erase_negPart_neg_markovExchangeMatrix (k : Fin 3) :
    (∑ i ∈ Finset.univ.erase k, ((-TauCeti.markovExchangeMatrix) k i)⁻) = 2 := by
  fin_cases k <;> decide

/-- Column-sum invariant for the Markov quiver: along every mutation word `w`, every column of
`framedCMatrix (principalExtendedAtWord markovExchangeMatrix w)` sums to `1`. -/
theorem sum_framedCMatrix_markovExchangeMatrix (w : List (Fin 3)) (j : Fin 3) :
    (∑ i : Fin 3,
      TauCeti.framedCMatrix
        (TauCeti.principalExtendedAtWord TauCeti.markovExchangeMatrix w) i j) = 1 := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [TauCeti.principalExtendedAtWord_nil, TauCeti.framedCMatrix_principalExtendedMatrix]
    simp [Matrix.one_apply]
  | append_singleton u k ih =>
    let M := TauCeti.principalExtendedAtWord TauCeti.markovExchangeMatrix u
    let C := TauCeti.framedCMatrix M
    have hM_sub : M.submatrix Function.Embedding.inl id =
        TauCeti.matrixAtWord TauCeti.markovExchangeMatrix u :=
      TauCeti.submatrix_inl_principalExtendedAtWord _ _
    have hpos_sum : (∑ i ∈ Finset.univ.erase k, (M (Sum.inl k) i)⁺) = 2 := by
      have heq : ∀ i : Fin 3, M (Sum.inl k) i =
          (TauCeti.matrixAtWord TauCeti.markovExchangeMatrix u) k i := fun i ↦ by
        rw [← hM_sub]; rfl
      simp_rw [heq]
      rcases matrixAtWord_markovExchangeMatrix u with h | h <;> rw [h]
      · exact sum_erase_posPart_markovExchangeMatrix k
      · exact sum_erase_posPart_neg_markovExchangeMatrix k
    have hneg_sum : (∑ i ∈ Finset.univ.erase k, (M (Sum.inl k) i)⁻) = 2 := by
      have heq : ∀ i : Fin 3, M (Sum.inl k) i =
          (TauCeti.matrixAtWord TauCeti.markovExchangeMatrix u) k i := fun i ↦ by
        rw [← hM_sub]; rfl
      simp_rw [heq]
      rcases matrixAtWord_markovExchangeMatrix u with h | h <;> rw [h]
      · exact sum_erase_negPart_markovExchangeMatrix k
      · exact sum_erase_negPart_neg_markovExchangeMatrix k
    rw [TauCeti.principalExtendedAtWord_append_singleton,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      TauCeti.framedCMatrix_matrixMutation_apply_same, Pi.neg_apply]
    have hrest : (∑ i ∈ Finset.univ.erase k,
        TauCeti.framedCMatrix (TauCeti.matrixMutation Function.Embedding.inl M k) i j) =
        ∑ i ∈ Finset.univ.erase k,
          (C i j + (C k j)⁺ * (M (Sum.inl k) i)⁺ - (C k j)⁻ * (M (Sum.inl k) i)⁻) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact TauCeti.framedCMatrix_matrixMutation_apply_of_ne (Finset.mem_erase.mp hi).1 j
    rw [hrest]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hpos_sum, hneg_sum]
    have hpart : (C k j)⁺ - (C k j)⁻ = C k j := by
      rw [posPart_def, negPart_def]; omega
    have hsplit : C k j + ∑ i ∈ Finset.univ.erase k, C i j = 1 :=
      (Finset.add_sum_erase (Finset.univ : Finset (Fin 3)) (fun i ↦ C i j)
        (Finset.mem_univ k)).trans ih
    linarith [hpart, hsplit]

/-- The Markov quiver (`TauCeti.markovExchangeMatrix`) admits no reddening sequence. -/
theorem not_hasReddeningSeq_markovExchangeMatrix :
    ¬ HasReddeningSeq TauCeti.markovExchangeMatrix := by
  rintro ⟨w, hw⟩
  have hsum := sum_framedCMatrix_markovExchangeMatrix w 0
  have hle : (∑ i : Fin 3,
      TauCeti.framedCMatrix
        (TauCeti.principalExtendedAtWord TauCeti.markovExchangeMatrix w) i 0) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ hw i 0
  omega

/-- Consequently, `TauCeti.markovExchangeMatrix` admits no maximal green sequence. -/
theorem not_hasMaximalGreenSeq_markovExchangeMatrix :
    ¬ HasMaximalGreenSeq TauCeti.markovExchangeMatrix :=
  fun h ↦ not_hasReddeningSeq_markovExchangeMatrix h.hasReddeningSeq

/-- `deltaInvariant TauCeti.markovExchangeMatrix = 0`. -/
theorem deltaInvariant_markovExchangeMatrix :
    deltaInvariant TauCeti.markovExchangeMatrix = 0 := by
  rw [deltaInvariant_def]
  have hdet : (quasiCartanCompanion TauCeti.markovExchangeMatrix).det = -32 := by decide
  rw [hdet]
  decide

/-- Section 3.5 Remark: existence of a reddening sequence does not coincide with
`deltaInvariant`: every linear-$A_n$ quiver admits a reddening sequence while `δ(A_n)` alternates
between `2` (`n % 4 = 1`) and `0` (`n % 4 = 3`), and `A_3` admits a reddening sequence whereas
`markovExchangeMatrix` (which also has `δ = 0`) does not. -/
theorem reddeningSeq_vs_deltaInvariant :
    (∀ n : ℕ, HasReddeningSeq (linearA n)) ∧
      (∀ n : ℕ, n % 4 = 1 → deltaInvariant (linearA n) = 2) ∧
      (∀ n : ℕ, n % 4 = 3 → deltaInvariant (linearA n) = 0) ∧
      (HasReddeningSeq (linearA 3) ∧ ¬ HasReddeningSeq TauCeti.markovExchangeMatrix) :=
  ⟨hasReddeningSeq_linearA,
    fun n hn ↦ (deltaInvariant_linearA_of_odd n).2 hn,
    fun n hn ↦ (deltaInvariant_linearA_of_odd n).1 hn,
    ⟨hasReddeningSeq_linearA 3, not_hasReddeningSeq_markovExchangeMatrix⟩⟩

end ReddeningSequences

end Papers.arxiv_2311_03601
