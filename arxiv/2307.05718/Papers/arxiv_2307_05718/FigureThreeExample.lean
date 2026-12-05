module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahul Hameed K, Ramakrishnan K O, Biju K,
   "Distance Matrices for Conjugate Skew Gain Graphs", arXiv:2307.05718,
   https://arxiv.org/abs/2307.05718v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2307_05718.BalanceMatrix

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Figure 3 Balanced Diamond Distance-Matrix Example and Spectrum Erratum

This module formalizes the illustrative example in Section 4 (`Figure 3`, lines
274--299) of Shahul Hameed K, Ramakrishnan K O, and Biju K, *Distance Matrices for Conjugate Skew
Gain Graphs* (`arXiv:2307.05718v1`):

1. **Concrete balanced distance-compatible csg (`Papers.arxiv_2307_05718.witnessFig3`)** on
   `Papers.arxiv_2307_05718.diamondGraph`:
   - `0 → 1 : 1 + i`, `1 → 2 : i`, `2 → 3 : 1 - i`, `3 → 0 : -i`, `0 → 2 : -1 + i` (and complex
     conjugates on reverse darts).
   - Explicitly witnesses balance via unitary switching (`witnessPotFig3`) and full distance
     compatibility (matching gains `1 + i` on both shortest paths `1 → 0 → 3` and `1 → 2 → 3`).
2. **Exact distance matrices and characteristic polynomial**:
   - Proves `csgDistMatrix diamondGraph witnessFig3 = witnessFig3DistMatrix` and
     `csgDistMatrix diamondGraph (conjSkewAbs witnessFig3) = witnessFig3AbsDistMatrix`, matching
     lines 295--296 entrywise.
   - Proves their common characteristic polynomial equals `X ^ 4 - C 16 * X ^ 2 - C 24 * X - C 7`
     (line 298) via orthogonal block diagonalization into two `2 × 2` blocks.
3. **Exact distance spectrum vs line 299 erratum**:
   - Factors the characteristic polynomial as
     `(X^2 + C (3√2) * X + C (1 + 2√2)) * (X^2 - C (3√2) * X + C (1 - 2√2))` and proves the
     exact four real eigenvalues:
     `(-3√2 ± √(14 - 2^{7/2})) / 2` and `(3√2 ± √(14 + 2^{7/2})) / 2`.
   - Proves that line 299's symmetric pairs `λ₂ = -λ₁` and `λ₃` fail to be roots of the
     characteristic polynomial (`48 * λ₁ ≠ 0` and `48 * (-λ₃) ≠ 0`), and that the symmetric product
     cannot equal `X ^ 4 - 16 X ^ 2 - 24 X - 7` (forcing zero linear coefficient instead of `-24`).

## Main declarations

* `Papers.arxiv_2307_05718.witnessFig3`,
  `Papers.arxiv_2307_05718.isConjSkewGain_witnessFig3`,
  `Papers.arxiv_2307_05718.witnessPotFig3`,
  `Papers.arxiv_2307_05718.isConjSkewSwitchingEquiv_witnessFig3_abs`,
  `Papers.arxiv_2307_05718.isConjSkewBalanced_witnessFig3`,
  `Papers.arxiv_2307_05718.isModDistCompat_witnessFig3`,
  `Papers.arxiv_2307_05718.isDistCompat_witnessFig3`
* `Papers.arxiv_2307_05718.witnessFig3DistMatrix`,
  `Papers.arxiv_2307_05718.witnessFig3AbsDistMatrix`,
  `Papers.arxiv_2307_05718.csgDistMatrix_witnessFig3_eq`,
  `Papers.arxiv_2307_05718.csgDistMatrix_abs_witnessFig3_eq`
* `Papers.arxiv_2307_05718.charpoly_witnessFig3AbsDistMatrix_eq`,
  `Papers.arxiv_2307_05718.charpoly_witnessFig3DistMatrix_eq`,
  `Papers.arxiv_2307_05718.charpoly_witnessFig3DistMatrix_eq_prod_quads`
* `Papers.arxiv_2307_05718.fig3Root₁`, `Papers.arxiv_2307_05718.fig3Root₂`,
  `Papers.arxiv_2307_05718.fig3Root₃`, `Papers.arxiv_2307_05718.fig3Root₄`,
  `Papers.arxiv_2307_05718.charpoly_witnessFig3DistMatrix_eq_prod_linear`,
  `Papers.arxiv_2307_05718.roots_charpoly_witnessFig3DistMatrix`
* `Papers.arxiv_2307_05718.fig3PaperLambda₁`,
  `Papers.arxiv_2307_05718.fig3PaperLambda₂`,
  `Papers.arxiv_2307_05718.fig3PaperLambda₃`,
  `Papers.arxiv_2307_05718.fig3PaperLambda₄`,
  `Papers.arxiv_2307_05718.fig3PaperLambda₂_not_root`,
  `Papers.arxiv_2307_05718.fig3PaperLambda₃_not_root`,
  `Papers.arxiv_2307_05718.fig3PaperProd_ne_charpoly`

## Source correspondence

* `arXiv:2307.05718v1`, Section 4, Figure 3 (`\label{fig4}`, lines 274--299):
  `witnessFig3`, `witnessFig3DistMatrix`, `witnessFig3AbsDistMatrix`,
  `charpoly_witnessFig3DistMatrix_eq`, `charpoly_witnessFig3DistMatrix_eq_prod_linear`.

## Formalization Notes

* Line 299 (Figure 3 spectrum): the claimed symmetric eigenvalue pairs
  `λ₁ = -λ₂ = (-√(14 - 2^{7/2}) - 3√2)/2` and `λ₃ = -λ₄ = (-√(14 - 2^{7/2}) + 3√2)/2` omit the
  two positive-trace roots `(3√2 ± √(14 + 2^{7/2}))/2`: `λ₁` and `λ₄` are the two negative-branch
  roots, while `λ₂` and `λ₃` fail to annihilate `λ^4 - 16λ^2 - 24λ - 7`
  (`Papers.arxiv_2307_05718.fig3PaperLambda₂_not_root`,
  `Papers.arxiv_2307_05718.fig3PaperLambda₃_not_root`,
  `Papers.arxiv_2307_05718.fig3PaperProd_ne_charpoly`).
-/

@[expose] public section

open Matrix Polynomial SimpleGraph
open scoped Finset

namespace Papers.arxiv_2307_05718

/-! ### Balanced Diamond Gain and Distance Matrices -/

section Fig3Gain

/-- Conjugate skew gain on `diamondGraph` from Figure 3 (`lines 285--289`):
`0 → 1 : 1 + i`, `1 → 2 : i`, `2 → 3 : 1 - i`, `3 → 0 : -i`, `0 → 2 : -1 + i`, and complex
conjugates on reverse darts. -/
def witnessFig3 : diamondGraph.Dart → ℂ := fun d ↦
  match d.fst, d.snd with
  | 0, 1 => 1 + Complex.I
  | 1, 0 => 1 - Complex.I
  | 1, 2 => Complex.I
  | 2, 1 => -Complex.I
  | 2, 3 => 1 - Complex.I
  | 3, 2 => 1 + Complex.I
  | 3, 0 => -Complex.I
  | 0, 3 => Complex.I
  | 0, 2 => -1 + Complex.I
  | 2, 0 => -1 - Complex.I
  | _, _ => 1

/-- `witnessFig3` is a conjugate skew gain on `diamondGraph`. -/
theorem isConjSkewGain_witnessFig3 : diamondGraph.IsConjSkewGain witnessFig3 := by
  refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
  · rcases d with ⟨⟨u, v⟩, _⟩
    fin_cases u <;> fin_cases v <;> simp [witnessFig3, Complex.ext_iff]
  · rcases d with ⟨⟨u, v⟩, _⟩
    fin_cases u <;> fin_cases v <;> simp [witnessFig3, Complex.ext_iff]

/-- Unitary vertex potential on `Fin 4` switching `conjSkewAbs witnessFig3` to `witnessFig3`. -/
noncomputable def witnessPotFig3 : Fin 4 → Circle
  | 0 => 1
  | 1 => show Submonoid.unitSphere ℂ from
      ⟨(1 + Complex.I) / (Real.sqrt 2 : ℂ), mem_sphere_zero_iff_norm.mpr (by
        have hsq : ‖((1 + Complex.I) / (Real.sqrt 2 : ℂ))‖ ^ 2 = 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow,
            ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Real.sq_sqrt (by norm_num)]
          norm_num
        nlinarith [norm_nonneg ((1 + Complex.I) / (Real.sqrt 2 : ℂ))])⟩
  | 2 => show Submonoid.unitSphere ℂ from
      ⟨(-1 + Complex.I) / (Real.sqrt 2 : ℂ), mem_sphere_zero_iff_norm.mpr (by
        have hsq : ‖((-1 + Complex.I) / (Real.sqrt 2 : ℂ))‖ ^ 2 = 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow,
            ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Real.sq_sqrt (by norm_num)]
          norm_num
        nlinarith [norm_nonneg ((-1 + Complex.I) / (Real.sqrt 2 : ℂ))])⟩
  | 3 => show Submonoid.unitSphere ℂ from
      ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

private lemma coe_witnessPotFig3 (v : Fin 4) :
    (witnessPotFig3 v : ℂ) =
      match v with
      | 0 => 1
      | 1 => (1 + Complex.I) / (Real.sqrt 2 : ℂ)
      | 2 => (-1 + Complex.I) / (Real.sqrt 2 : ℂ)
      | 3 => Complex.I := by
  fin_cases v <;> rfl

private lemma coe_witnessPotFig3_half (v : Fin 4) :
    (witnessPotFig3 v : ℂ) =
      match v with
      | 0 => 1
      | 1 => (1 + Complex.I) * ((Real.sqrt 2 : ℂ) / 2)
      | 2 => (-1 + Complex.I) * ((Real.sqrt 2 : ℂ) / 2)
      | 3 => Complex.I := by
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hs2ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hinv : ((Real.sqrt 2 : ℂ))⁻¹ = (Real.sqrt 2 : ℂ) / 2 := by
    field_simp [hs2ne]; exact hsq2.symm
  rw [coe_witnessPotFig3 v]
  fin_cases v <;> simp only [div_eq_mul_inv, hinv]

private lemma star_coe_witnessPotFig3_half (v : Fin 4) :
    star (witnessPotFig3 v : ℂ) =
      match v with
      | 0 => 1
      | 1 => (1 - Complex.I) * ((Real.sqrt 2 : ℂ) / 2)
      | 2 => (-1 - Complex.I) * ((Real.sqrt 2 : ℂ) / 2)
      | 3 => -Complex.I := by
  rw [coe_witnessPotFig3_half v]
  fin_cases v <;>
    simp only [star_one, star_mul, star_add, star_neg, star_div₀, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal, map_ofNat] <;>
    ring

private lemma norm_witnessFig3_vals :
    ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 ∧
      ‖(1 - Complex.I : ℂ)‖ = Real.sqrt 2 ∧
      ‖(-1 + Complex.I : ℂ)‖ = Real.sqrt 2 ∧
      ‖(-1 - Complex.I : ℂ)‖ = Real.sqrt 2 := by
  have h1 : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  have h2 : ‖(1 - Complex.I : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  have h3 : ‖(-1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  have h4 : ‖(-1 - Complex.I : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  exact ⟨h1, h2, h3, h4⟩

private lemma conjSkewSwitch_abs_witnessFig3_eq :
    conjSkewSwitch (conjSkewAbs witnessFig3) witnessPotFig3 = witnessFig3 := by
  ext d
  rcases d with ⟨⟨u, v⟩, hadj⟩
  have hn := norm_witnessFig3_vals
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  have hs2ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [conjSkewSwitch_apply, conjSkewAbs_apply]
  dsimp only
  rw [coe_witnessPotFig3 u, coe_witnessPotFig3 v]
  fin_cases u <;> fin_cases v
  · exact False.elim (diamondGraph.loopless.irrefl 0 hadj)
  · simp [witnessFig3, hn.1, mul_div_cancel₀ _ hs2ne]
  · simp [witnessFig3, hn.2.2.1, mul_div_cancel₀ _ hs2ne]
  · simp [witnessFig3]
  · simp [witnessFig3, hn.2.1, div_mul_cancel₀ _ hs2ne]; ring
  · exact False.elim (diamondGraph.loopless.irrefl 1 hadj)
  · have hlhs : star ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) *
        (‖witnessFig3 ⟨(1, 2), hadj⟩‖ : ℂ) * ((-1 + Complex.I) / (Real.sqrt 2 : ℂ)) =
        Complex.I := by
      have hval : witnessFig3 ⟨(1, 2), hadj⟩ = Complex.I := rfl
      rw [hval, Complex.norm_I, Complex.ofReal_one, mul_one, star_div₀, Complex.star_def,
        Complex.conj_ofReal, map_add, map_one, Complex.conj_I]
      calc
        (1 + -Complex.I) / (Real.sqrt 2 : ℂ) * ((-1 + Complex.I) / (Real.sqrt 2 : ℂ))
          = ((1 - Complex.I) * (-1 + Complex.I)) / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by
              ring
        _ = (2 * Complex.I) / 2 := by
              rw [hsq2, show (1 - Complex.I) * (-1 + Complex.I) =
                -1 + 2 * Complex.I - Complex.I * Complex.I by ring, Complex.I_mul_I]
              ring
        _ = Complex.I := by ring
    exact hlhs.trans (rfl : Complex.I = witnessFig3 ⟨(1, 2), hadj⟩)
  · exact False.elim (by revert hadj; decide)
  · simp [witnessFig3, hn.2.2.2, div_mul_cancel₀ _ hs2ne]; ring
  · have hlhs : star ((-1 + Complex.I) / (Real.sqrt 2 : ℂ)) *
        (‖witnessFig3 ⟨(2, 1), hadj⟩‖ : ℂ) * ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) =
        -Complex.I := by
      have hval : witnessFig3 ⟨(2, 1), hadj⟩ = -Complex.I := rfl
      rw [hval, norm_neg, Complex.norm_I, Complex.ofReal_one, mul_one, star_div₀,
        Complex.star_def, Complex.conj_ofReal, map_add, map_neg, map_one, Complex.conj_I]
      calc
        (-1 + -Complex.I) / (Real.sqrt 2 : ℂ) * ((1 + Complex.I) / (Real.sqrt 2 : ℂ))
          = ((-1 - Complex.I) * (1 + Complex.I)) / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by
              ring
        _ = (-2 * Complex.I) / 2 := by
              rw [hsq2, show (-1 - Complex.I) * (1 + Complex.I) =
                -1 - 2 * Complex.I - Complex.I * Complex.I by ring, Complex.I_mul_I]
              ring
        _ = -Complex.I := by ring
    exact hlhs.trans (rfl : -Complex.I = witnessFig3 ⟨(2, 1), hadj⟩)
  · exact False.elim (diamondGraph.loopless.irrefl 2 hadj)
  · have h23 : (-1 + -Complex.I) * Complex.I = 1 - Complex.I := by
      calc
        (-1 + -Complex.I) * Complex.I = -Complex.I - Complex.I * Complex.I := by ring
        _ = 1 - Complex.I := by rw [Complex.I_mul_I]; ring
    simpa [witnessFig3, hn.2.1, div_mul_cancel₀ _ hs2ne] using h23
  · simp [witnessFig3]
  · exact False.elim (by revert hadj; decide)
  · have h32 : -(Complex.I * (Real.sqrt 2 : ℂ) * ((-1 + Complex.I) / (Real.sqrt 2 : ℂ))) =
        1 + Complex.I := by
      calc
        -(Complex.I * (Real.sqrt 2 : ℂ) * ((-1 + Complex.I) / (Real.sqrt 2 : ℂ)))
          = -Complex.I * (-1 + Complex.I) * ((Real.sqrt 2 : ℂ) / (Real.sqrt 2 : ℂ)) := by ring
        _ = (Complex.I - Complex.I * Complex.I) * 1 := by rw [div_self hs2ne]; ring
        _ = 1 + Complex.I := by rw [Complex.I_mul_I]; ring
    simpa [witnessFig3, hn.1] using h32
  · exact False.elim (diamondGraph.loopless.irrefl 3 hadj)

/-- `witnessFig3` is switching-equivalent to `conjSkewAbs witnessFig3` via `witnessPotFig3`. -/
theorem isConjSkewSwitchingEquiv_witnessFig3_abs :
    diamondGraph.IsConjSkewSwitchingEquiv (conjSkewAbs witnessFig3) witnessFig3 :=
  ⟨witnessPotFig3, conjSkewSwitch_abs_witnessFig3_eq.symm⟩

/-- `witnessFig3` is balanced on `diamondGraph`. -/
theorem isConjSkewBalanced_witnessFig3 : diamondGraph.IsConjSkewBalanced witnessFig3 := by
  rw [isConjSkewGain_witnessFig3.isConjSkewBalanced_iff_isConjSkewSwitchingEquiv_abs]
  exact isConjSkewSwitchingEquiv_witnessFig3_abs.symm

private lemma dist_diamond_one_three : diamondGraph.dist 1 3 = 2 := by
  have hle : diamondGraph.dist 1 3 ≤ 2 :=
    (dist_le (Walk.cons (by decide : diamondGraph.Adj 1 0)
      (Walk.cons (by decide : diamondGraph.Adj 0 3) Walk.nil))).trans_eq rfl
  have hne0 : diamondGraph.dist 1 3 ≠ 0 :=
    ((connected_diamondGraph 1 3).pos_dist_of_ne (by decide)).ne'
  have hne1 : diamondGraph.dist 1 3 ≠ 1 := by
    intro h1
    have hadj : diamondGraph.Adj 1 3 := dist_eq_one_iff_adj.mp h1
    revert hadj; decide
  omega

/-- `witnessFig3` is distance compatible on `diamondGraph`: both shortest paths `1 → 0 → 3` and
`1 → 2 → 3` have gain `1 + i`. -/
theorem isDistCompat_witnessFig3 : IsDistCompat diamondGraph witnessFig3 := by
  refine (IsConjSkewGain.isDistCompat_iff_walkGain_eq isConjSkewGain_witnessFig3).mpr
    fun u v p q hp hq ↦ ?_
  by_cases huv : u = v
  · subst huv
    have hp0 : p.length = 0 := by simpa using hp.2
    have hq0 : q.length = 0 := by simpa using hq.2
    rw [Walk.eq_of_length_le_one (p := p) (q := q) (by omega) (by omega)]
  · by_cases hadj : diamondGraph.Adj u v
    · have hd1 : diamondGraph.dist u v = 1 := dist_eq_one_iff_adj.mpr hadj
      rw [Walk.eq_of_length_le_one (hp.2.trans hd1).le (hq.2.trans hd1).le]
    · have hpair : (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by
        fin_cases u <;> fin_cases v <;>
          first
          | exact absurd rfl huv
          | exact absurd (by decide : diamondGraph.Adj _ _) hadj
          | exact Or.inl ⟨rfl, rfl⟩
          | exact Or.inr ⟨rfl, rfl⟩
      have hd_uv : diamondGraph.dist u v = 2 := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact dist_diamond_one_three
        · rw [dist_comm, dist_diamond_one_three]
      have hlen2 : ∀ {a b : Fin 4} (ha : (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1))
          (r : diamondGraph.Walk a b), r.length = 2 →
          walkGain witnessFig3 r = if a = 1 then 1 + Complex.I else 1 - Complex.I := by
        intro a b ha r hr
        cases r with
        | nil => simp at hr
        | cons h1 r1 =>
          cases r1 with
          | nil => simp at hr
          | cons h2 r2 =>
            cases r2 with
            | nil =>
              rename_i mid
              rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · fin_cases mid
                · simp only [walkGain_cons, walkGain_nil, witnessFig3, mul_one, ↓reduceIte]
                  calc
                    (1 - Complex.I) * Complex.I = Complex.I - Complex.I * Complex.I := by ring
                    _ = 1 + Complex.I := by rw [Complex.I_mul_I]; ring
                · exact False.elim (diamondGraph.ne_of_adj h1 rfl)
                · simp only [walkGain_cons, walkGain_nil, witnessFig3, mul_one, ↓reduceIte]
                  calc
                    Complex.I * (1 - Complex.I) = Complex.I - Complex.I * Complex.I := by ring
                    _ = 1 + Complex.I := by rw [Complex.I_mul_I]; ring
                · exact False.elim (diamondGraph.ne_of_adj h2 rfl)
              · fin_cases mid
                · simp only [walkGain_cons, walkGain_nil, witnessFig3, mul_one]
                  split_ifs with h
                  · omega
                  · calc
                      -Complex.I * (1 + Complex.I) = -Complex.I - Complex.I * Complex.I := by ring
                      _ = 1 - Complex.I := by rw [Complex.I_mul_I]; ring
                · exact False.elim (diamondGraph.ne_of_adj h2 rfl)
                · simp only [walkGain_cons, walkGain_nil, witnessFig3, mul_one]
                  split_ifs with h
                  · omega
                  · calc
                      (1 + Complex.I) * -Complex.I = -Complex.I - Complex.I * Complex.I := by ring
                      _ = 1 - Complex.I := by rw [Complex.I_mul_I]; ring
                · exact False.elim (diamondGraph.ne_of_adj h1 rfl)
            | cons _ _ => simp at hr
      rw [hlen2 hpair p (hp.2.trans hd_uv), hlen2 hpair q (hq.2.trans hd_uv)]

/-- `witnessFig3` is modulus-wise distance compatible on `diamondGraph`. -/
theorem isModDistCompat_witnessFig3 : IsModDistCompat diamondGraph witnessFig3 :=
  (isDistCompat_iff diamondGraph _).mp isDistCompat_witnessFig3 |>.2

/-- Explicit `4 × 4` distance matrix `D(G^φ)` from Figure 3 (`line 295`). -/
def witnessFig3DistMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1 + Complex.I
    | 0, 2 => -1 + Complex.I
    | 0, 3 => Complex.I
    | 1, 0 => 1 - Complex.I
    | 1, 2 => Complex.I
    | 1, 3 => 2 * (1 + Complex.I)
    | 2, 0 => -(1 + Complex.I)
    | 2, 1 => -Complex.I
    | 2, 3 => 1 - Complex.I
    | 3, 0 => -Complex.I
    | 3, 1 => 2 * (1 - Complex.I)
    | 3, 2 => 1 + Complex.I
    | _, _ => 0

/-- Explicit `4 × 4` modulus distance matrix `D(G^{|φ|})` from Figure 3 (`line 296`). -/
noncomputable def witnessFig3AbsDistMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => (Real.sqrt 2 : ℂ)
    | 0, 2 => (Real.sqrt 2 : ℂ)
    | 0, 3 => 1
    | 1, 0 => (Real.sqrt 2 : ℂ)
    | 1, 2 => 1
    | 1, 3 => 2 * (Real.sqrt 2 : ℂ)
    | 2, 0 => (Real.sqrt 2 : ℂ)
    | 2, 1 => 1
    | 2, 3 => (Real.sqrt 2 : ℂ)
    | 3, 0 => 1
    | 3, 1 => 2 * (Real.sqrt 2 : ℂ)
    | 3, 2 => (Real.sqrt 2 : ℂ)
    | _, _ => 0

private lemma csgDistMatrix_witnessFig3_adj {u v : Fin 4} (hadj : diamondGraph.Adj u v) :
    csgDistMatrix diamondGraph witnessFig3 u v = witnessFig3 ⟨(u, v), hadj⟩ := by
  rw [IsConjSkewGain.csgDistMatrix_apply_of_isShortestPath isConjSkewGain_witnessFig3
    isDistCompat_witnessFig3 (p := hadj.toWalk)
    ⟨by simp [Walk.isPath_def, hadj.ne], by simp [dist_eq_one_iff_adj.mpr hadj]⟩,
    walkGain_toWalk, dist_eq_one_iff_adj.mpr hadj, Nat.cast_one, mul_one]

/-- `csgDistMatrix diamondGraph witnessFig3` equals `witnessFig3DistMatrix` (`line 295`). -/
theorem csgDistMatrix_witnessFig3_eq :
    csgDistMatrix diamondGraph witnessFig3 = witnessFig3DistMatrix := by
  have h13 : walkGain witnessFig3
      (Walk.cons (by decide : diamondGraph.Adj 1 0)
        (Walk.cons (by decide : diamondGraph.Adj 0 3) Walk.nil)) = 1 + Complex.I := by
    simp only [walkGain_cons, walkGain_nil, witnessFig3, mul_one]
    calc
      (1 - Complex.I) * Complex.I = Complex.I - Complex.I * Complex.I := by ring
      _ = 1 + Complex.I := by rw [Complex.I_mul_I]; ring
  have h31 : walkGain witnessFig3
      (Walk.cons (by decide : diamondGraph.Adj 3 0)
        (Walk.cons (by decide : diamondGraph.Adj 0 1) Walk.nil)) = 1 - Complex.I := by
    simp only [walkGain_cons, walkGain_nil, witnessFig3, mul_one]
    calc
      -Complex.I * (1 + Complex.I) = -Complex.I - Complex.I * Complex.I := by ring
      _ = 1 - Complex.I := by rw [Complex.I_mul_I]; ring
  have hp13 : IsShortestPath diamondGraph
      (Walk.cons (by decide : diamondGraph.Adj 1 0)
        (Walk.cons (by decide : diamondGraph.Adj 0 3) Walk.nil)) :=
    ⟨by simp [Walk.isPath_def], by simp [dist_diamond_one_three]⟩
  have hp31 : IsShortestPath diamondGraph
      (Walk.cons (by decide : diamondGraph.Adj 3 0)
        (Walk.cons (by decide : diamondGraph.Adj 0 1) Walk.nil)) :=
    ⟨by simp [Walk.isPath_def], by simp [dist_comm, dist_diamond_one_three]⟩
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp only
  · simp [witnessFig3DistMatrix]
  · rw [csgDistMatrix_witnessFig3_adj (by decide)]; simp [witnessFig3, witnessFig3DistMatrix]
  · rw [csgDistMatrix_witnessFig3_adj (by decide)]; simp [witnessFig3, witnessFig3DistMatrix]
  · rw [csgDistMatrix_witnessFig3_adj (by decide)]; simp [witnessFig3, witnessFig3DistMatrix]
  · rw [csgDistMatrix_witnessFig3_adj (by decide)]; simp [witnessFig3, witnessFig3DistMatrix]
  · simp [witnessFig3DistMatrix]
  · rw [csgDistMatrix_witnessFig3_adj (by decide)]; simp [witnessFig3, witnessFig3DistMatrix]
  · change csgDistMatrix diamondGraph witnessFig3 1 3 = witnessFig3DistMatrix 1 3
    rw [IsConjSkewGain.csgDistMatrix_apply_of_isShortestPath isConjSkewGain_witnessFig3
      isDistCompat_witnessFig3 hp13, h13, dist_diamond_one_three]
    simp [witnessFig3DistMatrix]; ring
  · rw [csgDistMatrix_witnessFig3_adj (by decide)]
    simp [witnessFig3, witnessFig3DistMatrix]; ring
  · rw [csgDistMatrix_witnessFig3_adj (by decide)]; simp [witnessFig3, witnessFig3DistMatrix]
  · simp [witnessFig3DistMatrix]
  · rw [csgDistMatrix_witnessFig3_adj (by decide)]; simp [witnessFig3, witnessFig3DistMatrix]
  · rw [csgDistMatrix_witnessFig3_adj (by decide)]; simp [witnessFig3, witnessFig3DistMatrix]
  · change csgDistMatrix diamondGraph witnessFig3 3 1 = witnessFig3DistMatrix 3 1
    rw [IsConjSkewGain.csgDistMatrix_apply_of_isShortestPath isConjSkewGain_witnessFig3
      isDistCompat_witnessFig3 hp31, h31, dist_comm, dist_diamond_one_three]
    simp [witnessFig3DistMatrix]; ring
  · rw [csgDistMatrix_witnessFig3_adj (by decide)]; simp [witnessFig3, witnessFig3DistMatrix]
  · simp [witnessFig3DistMatrix]

/-- `csgDistMatrix diamondGraph (conjSkewAbs witnessFig3)` equals `witnessFig3AbsDistMatrix`
(`line 296`). -/
theorem csgDistMatrix_abs_witnessFig3_eq :
    csgDistMatrix diamondGraph (conjSkewAbs witnessFig3) = witnessFig3AbsDistMatrix := by
  have hcompat_abs : IsDistCompat diamondGraph (conjSkewAbs witnessFig3) :=
    IsConjSkewGain.isDistCompat_conjSkewAbs_of_isModDistCompat isConjSkewGain_witnessFig3
      isModDistCompat_witnessFig3
  have heq_abs : csgMaxDistMatrix diamondGraph (conjSkewAbs witnessFig3) =
      csgMinDistMatrix diamondGraph (conjSkewAbs witnessFig3) :=
    IsConjSkewGain.csgMaxDistMatrix_eq_csgMinDistMatrix isConjSkewGain_witnessFig3.conjSkewAbs
      connected_diamondGraph hcompat_abs
  have hsw := IsConjSkewGain.csgDistMatrix_conjSkewSwitch
    isConjSkewGain_witnessFig3.conjSkewAbs witnessPotFig3 heq_abs
  rw [conjSkewSwitch_abs_witnessFig3_eq, csgDistMatrix_witnessFig3_eq] at hsw
  let D : Matrix (Fin 4) (Fin 4) ℂ := diagonal fun v ↦ (witnessPotFig3 v : ℂ)
  have hDD : D * Dᴴ = 1 := diagonal_circle_mul_conjTranspose witnessPotFig3
  have hM : csgDistMatrix diamondGraph (conjSkewAbs witnessFig3) =
      D * witnessFig3DistMatrix * Dᴴ := by
    calc
      csgDistMatrix diamondGraph (conjSkewAbs witnessFig3)
        = (D * Dᴴ) * csgDistMatrix diamondGraph (conjSkewAbs witnessFig3) * (D * Dᴴ) := by
            rw [hDD, one_mul, mul_one]
      _ = D * (Dᴴ * csgDistMatrix diamondGraph (conjSkewAbs witnessFig3) * D) * Dᴴ := by
            simp only [Matrix.mul_assoc]
      _ = D * witnessFig3DistMatrix * Dᴴ := by rw [← hsw]
  have hdiag (i j : Fin 4) : (D * witnessFig3DistMatrix * Dᴴ) i j =
      (witnessPotFig3 i : ℂ) * witnessFig3DistMatrix i j * star (witnessPotFig3 j : ℂ) := by
    fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Matrix.diagonal_apply]
  have hsq2' : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ext i j
  rw [hM, hdiag i j, coe_witnessPotFig3_half i, star_coe_witnessPotFig3_half j]
  fin_cases i <;> fin_cases j <;>
    simp only [witnessFig3DistMatrix, witnessFig3AbsDistMatrix, Matrix.of_apply, Fin.isValue,
      Fin.reduceFinMk] <;>
    grind

end Fig3Gain

/-! ### Characteristic Polynomial, Exact Roots, and Line 299 Erratum -/

section Fig3Spectrum

private noncomputable def fig3BlockPos : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (Real.sqrt 2 : ℂ)
    | 0, 1 => (Real.sqrt 2 : ℂ) + 1
    | 1, 0 => (Real.sqrt 2 : ℂ) + 1
    | 1, 1 => 2 * (Real.sqrt 2 : ℂ)

private noncomputable def fig3BlockNeg : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(Real.sqrt 2 : ℂ)
    | 0, 1 => (Real.sqrt 2 : ℂ) - 1
    | 1, 0 => (Real.sqrt 2 : ℂ) - 1
    | 1, 1 => -2 * (Real.sqrt 2 : ℂ)

private noncomputable def fig3OrthoQ : Matrix (Fin 4) (Fin 2 ⊕ Fin 2) ℂ :=
  (1 / (Real.sqrt 2 : ℂ)) • Matrix.of fun i j ↦
    match i, j with
    | 0, .inl 0 => 1 | 2, .inl 0 => 1
    | 1, .inl 1 => 1 | 3, .inl 1 => 1
    | 0, .inr 0 => 1 | 2, .inr 0 => -1
    | 1, .inr 1 => 1 | 3, .inr 1 => -1
    | _, _ => 0

private lemma fig3OrthoQ_mul_conjTranspose :
    fig3OrthoQ * fig3OrthoQᴴ = 1 := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hinv1 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, hsq, one_div]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [fig3OrthoQ, Matrix.conjTranspose_apply] <;>
    ring_nf <;>
    rw [hinv1] <;>
    ring

private lemma fig3OrthoQ_conjTranspose_mul_abs_mul :
    fig3OrthoQᴴ * witnessFig3AbsDistMatrix * fig3OrthoQ =
      Matrix.fromBlocks fig3BlockPos 0 0 fig3BlockNeg := by
  have hs2ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hinv : (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) / 2 := by
    field_simp [hs2ne]
    exact hsq.symm
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
      simp only [fig3OrthoQ, witnessFig3AbsDistMatrix, fig3BlockPos, fig3BlockNeg,
        Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, smul_eq_mul, star_mul, star_one, star_neg, star_zero, map_inv₀,
        Complex.star_def, Complex.conj_ofReal, Fin.isValue, Fin.reduceFinMk, one_div] <;>
      grind

private lemma charpoly_fig3BlockPos :
    fig3BlockPos.charpoly =
      X ^ 2 - C (3 * (Real.sqrt 2 : ℂ)) * X + C (1 - 2 * (Real.sqrt 2 : ℂ)) := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    fig3BlockPos, Matrix.of_apply]
  have hsqC : (C (Real.sqrt 2 : ℂ)) ^ 2 = C (2 : ℂ) := by
    rw [← map_pow, hsq]
  calc
    (X - C (Real.sqrt 2 : ℂ)) * (X - C (2 * (Real.sqrt 2 : ℂ))) -
        -C ((Real.sqrt 2 : ℂ) + 1) * -C ((Real.sqrt 2 : ℂ) + 1)
      = X ^ 2 - C (3 * (Real.sqrt 2 : ℂ)) * X +
          (2 * (C (Real.sqrt 2 : ℂ)) ^ 2 -
            ((C (Real.sqrt 2 : ℂ)) ^ 2 + 2 * C (Real.sqrt 2 : ℂ) + 1)) := by
            simp only [map_mul, map_add, map_one, map_ofNat]; ring
    _ = X ^ 2 - C (3 * (Real.sqrt 2 : ℂ)) * X + C (1 - 2 * (Real.sqrt 2 : ℂ)) := by
          rw [hsqC]
          simp only [map_sub, map_one, map_mul, map_ofNat]
          ring

private lemma charpoly_fig3BlockNeg :
    fig3BlockNeg.charpoly =
      X ^ 2 + C (3 * (Real.sqrt 2 : ℂ)) * X + C (1 + 2 * (Real.sqrt 2 : ℂ)) := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    fig3BlockNeg, Matrix.of_apply]
  have hsqC : (C (Real.sqrt 2 : ℂ)) ^ 2 = C (2 : ℂ) := by
    rw [← map_pow, hsq]
  calc
    (X - C (-(Real.sqrt 2 : ℂ))) * (X - C (-2 * (Real.sqrt 2 : ℂ))) -
        -C ((Real.sqrt 2 : ℂ) - 1) * -C ((Real.sqrt 2 : ℂ) - 1)
      = X ^ 2 + C (3 * (Real.sqrt 2 : ℂ)) * X +
          (2 * (C (Real.sqrt 2 : ℂ)) ^ 2 -
            ((C (Real.sqrt 2 : ℂ)) ^ 2 - 2 * C (Real.sqrt 2 : ℂ) + 1)) := by
            simp only [map_neg, map_mul, map_sub, map_one, map_ofNat]; ring
    _ = X ^ 2 + C (3 * (Real.sqrt 2 : ℂ)) * X + C (1 + 2 * (Real.sqrt 2 : ℂ)) := by
          rw [hsqC]
          simp only [map_add, map_one, map_mul, map_ofNat]
          ring

/-- Characteristic polynomial of `witnessFig3AbsDistMatrix` equals `X^4 - 16 X^2 - 24 X - 7`. -/
theorem charpoly_witnessFig3AbsDistMatrix_eq :
    witnessFig3AbsDistMatrix.charpoly =
      X ^ 4 - C (16 : ℂ) * X ^ 2 - C (24 : ℂ) * X - C (7 : ℂ) := by
  have hcomm := Matrix.charpoly_mul_comm'
    (fig3OrthoQᴴ * witnessFig3AbsDistMatrix) fig3OrthoQ
  have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hcard2 : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by simp
  rw [hcard, hcard2] at hcomm
  have hmul :
      ((fig3OrthoQᴴ * witnessFig3AbsDistMatrix) * fig3OrthoQ).charpoly =
        (fig3OrthoQ * (fig3OrthoQᴴ * witnessFig3AbsDistMatrix)).charpoly :=
    mul_left_cancel₀ (pow_ne_zero 4 Polynomial.X_ne_zero) hcomm
  have hlhs :
      fig3OrthoQ * (fig3OrthoQᴴ * witnessFig3AbsDistMatrix) = witnessFig3AbsDistMatrix := by
    rw [← Matrix.mul_assoc, fig3OrthoQ_mul_conjTranspose, one_mul]
  rw [hlhs, fig3OrthoQ_conjTranspose_mul_abs_mul, Matrix.charpoly_fromBlocks_zero₁₂,
    charpoly_fig3BlockPos, charpoly_fig3BlockNeg] at hmul
  rw [← hmul]
  have hsqC : (C (Real.sqrt 2 : ℂ)) ^ 2 = C (2 : ℂ) := by
    rw [← map_pow, show (Real.sqrt 2 : ℂ) ^ 2 = (2 : ℂ) by
      norm_cast; exact Real.sq_sqrt (by norm_num)]
  calc
    (X ^ 2 - C (3 * (Real.sqrt 2 : ℂ)) * X + C (1 - 2 * (Real.sqrt 2 : ℂ))) *
        (X ^ 2 + C (3 * (Real.sqrt 2 : ℂ)) * X + C (1 + 2 * (Real.sqrt 2 : ℂ)))
      = (X ^ 2 + 1) ^ 2 - (3 * C (Real.sqrt 2 : ℂ) * X + 2 * C (Real.sqrt 2 : ℂ)) ^ 2 := by
          simp only [map_sub, map_add, map_one, map_mul, map_ofNat]
          ring
    _ = X ^ 4 + 2 * X ^ 2 + 1 -
          (9 * (C (Real.sqrt 2 : ℂ)) ^ 2 * X ^ 2 + 12 * (C (Real.sqrt 2 : ℂ)) ^ 2 * X +
            4 * (C (Real.sqrt 2 : ℂ)) ^ 2) := by ring
    _ = X ^ 4 - C (16 : ℂ) * X ^ 2 - C (24 : ℂ) * X - C (7 : ℂ) := by
          rw [hsqC]
          simp only [map_ofNat]
          ring

/-- Characteristic polynomial of `csgDistMatrix diamondGraph witnessFig3` (and of
`csgDistMatrix diamondGraph (conjSkewAbs witnessFig3)`) equals `X ^ 4 - 16 X ^ 2 - 24 X - 7`
(`line 298`). -/
theorem charpoly_witnessFig3DistMatrix_eq :
    (csgDistMatrix diamondGraph witnessFig3).charpoly =
      X ^ 4 - C (16 : ℂ) * X ^ 2 - C (24 : ℂ) * X - C (7 : ℂ) ∧
      (csgDistMatrix diamondGraph (conjSkewAbs witnessFig3)).charpoly =
        X ^ 4 - C (16 : ℂ) * X ^ 2 - C (24 : ℂ) * X - C (7 : ℂ) := by
  have hthm47 := (IsConjSkewGain.isConjSkewBalanced_and_isModDistCompat_iff
    isConjSkewGain_witnessFig3 connected_diamondGraph).mp
    ⟨isConjSkewBalanced_witnessFig3, isModDistCompat_witnessFig3⟩
  have habs : (csgDistMatrix diamondGraph (conjSkewAbs witnessFig3)).charpoly =
      X ^ 4 - C (16 : ℂ) * X ^ 2 - C (24 : ℂ) * X - C (7 : ℂ) := by
    rw [csgDistMatrix_abs_witnessFig3_eq, charpoly_witnessFig3AbsDistMatrix_eq]
  exact ⟨hthm47.2.trans habs, habs⟩

/-- Quadratic factorization of the Figure 3 characteristic polynomial over `ℝ`/`ℂ`. -/
theorem charpoly_witnessFig3DistMatrix_eq_prod_quads :
    (csgDistMatrix diamondGraph witnessFig3).charpoly =
      (X ^ 2 + C ((3 * Real.sqrt 2 : ℝ) : ℂ) * X + C ((1 + 2 * Real.sqrt 2 : ℝ) : ℂ)) *
        (X ^ 2 - C ((3 * Real.sqrt 2 : ℝ) : ℂ) * X + C ((1 - 2 * Real.sqrt 2 : ℝ) : ℂ)) := by
  rw [charpoly_witnessFig3DistMatrix_eq.1]
  have hsqC : (C (Real.sqrt 2 : ℂ)) ^ 2 = C (2 : ℂ) := by
    rw [← map_pow, show (Real.sqrt 2 : ℂ) ^ 2 = (2 : ℂ) by
      norm_cast; exact Real.sq_sqrt (by norm_num)]
  calc
    X ^ 4 - C (16 : ℂ) * X ^ 2 - C (24 : ℂ) * X - C (7 : ℂ)
      = (X ^ 2 + 1) ^ 2 -
          (9 * (C (Real.sqrt 2 : ℂ)) ^ 2 * X ^ 2 + 12 * (C (Real.sqrt 2 : ℂ)) ^ 2 * X +
            4 * (C (Real.sqrt 2 : ℂ)) ^ 2) := by
          rw [hsqC]; simp only [map_ofNat]; ring
    _ = (X ^ 2 + C ((3 * Real.sqrt 2 : ℝ) : ℂ) * X + C ((1 + 2 * Real.sqrt 2 : ℝ) : ℂ)) *
          (X ^ 2 - C ((3 * Real.sqrt 2 : ℝ) : ℂ) * X + C ((1 - 2 * Real.sqrt 2 : ℝ) : ℂ)) := by
          simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
            Complex.ofReal_mul, Complex.ofReal_ofNat, map_add, map_sub, map_one, map_mul,
            map_ofNat]
          ring

/-- True eigenvalue `fig3Root₁ = (-3√2 - √(14 - 2^{7/2})) / 2` of Figure 3. -/
noncomputable def fig3Root₁ : ℝ :=
  (-3 * Real.sqrt 2 - Real.sqrt (14 - (2 : ℝ) ^ ((7 : ℝ) / 2))) / 2

/-- True eigenvalue `fig3Root₂ = (-3√2 + √(14 - 2^{7/2})) / 2` of Figure 3. -/
noncomputable def fig3Root₂ : ℝ :=
  (-3 * Real.sqrt 2 + Real.sqrt (14 - (2 : ℝ) ^ ((7 : ℝ) / 2))) / 2

/-- True eigenvalue `fig3Root₃ = (3√2 - √(14 + 2^{7/2})) / 2` of Figure 3. -/
noncomputable def fig3Root₃ : ℝ :=
  (3 * Real.sqrt 2 - Real.sqrt (14 + (2 : ℝ) ^ ((7 : ℝ) / 2))) / 2

/-- True eigenvalue `fig3Root₄ = (3√2 + √(14 + 2^{7/2})) / 2` of Figure 3. -/
noncomputable def fig3Root₄ : ℝ :=
  (3 * Real.sqrt 2 + Real.sqrt (14 + (2 : ℝ) ^ ((7 : ℝ) / 2))) / 2

private lemma two_rpow_seven_halves : (2 : ℝ) ^ ((7 : ℝ) / 2) = 8 * Real.sqrt 2 := by
  have hsplit : (7 : ℝ) / 2 = (3 : ℝ) + (1 : ℝ) / 2 := by norm_num
  rw [hsplit, Real.rpow_add two_pos, show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num,
    ← Real.sqrt_eq_rpow]

private lemma fourteen_sub_two_rpow_nonneg : 0 ≤ 14 - (2 : ℝ) ^ ((7 : ℝ) / 2) := by
  rw [two_rpow_seven_halves]
  have hsq : (8 * Real.sqrt 2) ^ 2 ≤ 14 ^ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  nlinarith [Real.sqrt_nonneg 2]

private lemma fourteen_add_two_rpow_nonneg : 0 ≤ 14 + (2 : ℝ) ^ ((7 : ℝ) / 2) := by
  positivity

/-- Exact linear splitting of `D(G^φ).charpoly` over the four true eigenvalues
`fig3Root₁`, `fig3Root₂`, `fig3Root₃`, `fig3Root₄`. -/
theorem charpoly_witnessFig3DistMatrix_eq_prod_linear :
    (csgDistMatrix diamondGraph witnessFig3).charpoly =
      (X - C (fig3Root₁ : ℂ)) * (X - C (fig3Root₂ : ℂ)) *
        (X - C (fig3Root₃ : ℂ)) * (X - C (fig3Root₄ : ℂ)) := by
  rw [charpoly_witnessFig3DistMatrix_eq_prod_quads]
  have hsq1 : (Real.sqrt (14 - (2 : ℝ) ^ ((7 : ℝ) / 2))) ^ 2 = 14 - 8 * Real.sqrt 2 := by
    rw [Real.sq_sqrt fourteen_sub_two_rpow_nonneg, two_rpow_seven_halves]
  have hsq2 : (Real.sqrt (14 + (2 : ℝ) ^ ((7 : ℝ) / 2))) ^ 2 = 14 + 8 * Real.sqrt 2 := by
    rw [Real.sq_sqrt fourteen_add_two_rpow_nonneg, two_rpow_seven_halves]
  have hsq2r : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod1 : fig3Root₁ * fig3Root₂ = 1 + 2 * Real.sqrt 2 := by
    dsimp only [fig3Root₁, fig3Root₂]
    calc
      ((-3 * Real.sqrt 2 - Real.sqrt (14 - (2 : ℝ) ^ ((7 : ℝ) / 2))) / 2) *
          ((-3 * Real.sqrt 2 + Real.sqrt (14 - (2 : ℝ) ^ ((7 : ℝ) / 2))) / 2)
        = (9 * (Real.sqrt 2) ^ 2 - (Real.sqrt (14 - (2 : ℝ) ^ ((7 : ℝ) / 2))) ^ 2) / 4 := by
            ring
      _ = (9 * 2 - (14 - 8 * Real.sqrt 2)) / 4 := by rw [hsq2r, hsq1]
      _ = 1 + 2 * Real.sqrt 2 := by ring
  have hsum1 : fig3Root₁ + fig3Root₂ = -(3 * Real.sqrt 2) := by
    dsimp only [fig3Root₁, fig3Root₂]; ring
  have hprod2 : fig3Root₃ * fig3Root₄ = 1 - 2 * Real.sqrt 2 := by
    dsimp only [fig3Root₃, fig3Root₄]
    calc
      ((3 * Real.sqrt 2 - Real.sqrt (14 + (2 : ℝ) ^ ((7 : ℝ) / 2))) / 2) *
          ((3 * Real.sqrt 2 + Real.sqrt (14 + (2 : ℝ) ^ ((7 : ℝ) / 2))) / 2)
        = (9 * (Real.sqrt 2) ^ 2 - (Real.sqrt (14 + (2 : ℝ) ^ ((7 : ℝ) / 2))) ^ 2) / 4 := by
            ring
      _ = (9 * 2 - (14 + 8 * Real.sqrt 2)) / 4 := by rw [hsq2r, hsq2]
      _ = 1 - 2 * Real.sqrt 2 := by ring
  have hsum2 : fig3Root₃ + fig3Root₄ = 3 * Real.sqrt 2 := by
    dsimp only [fig3Root₃, fig3Root₄]; ring
  have hq1 : X ^ 2 + C ((3 * Real.sqrt 2 : ℝ) : ℂ) * X + C ((1 + 2 * Real.sqrt 2 : ℝ) : ℂ) =
      (X - C (fig3Root₁ : ℂ)) * (X - C (fig3Root₂ : ℂ)) := by
    have h1r : -(fig3Root₁ + fig3Root₂) = 3 * Real.sqrt 2 := by rw [hsum1]; ring
    have h1 : -((fig3Root₁ : ℂ) + (fig3Root₂ : ℂ)) = ((3 * Real.sqrt 2 : ℝ) : ℂ) := by
      exact_mod_cast h1r
    have h2 : (fig3Root₁ : ℂ) * (fig3Root₂ : ℂ) = ((1 + 2 * Real.sqrt 2 : ℝ) : ℂ) := by
      exact_mod_cast hprod1
    rw [← h1, ← h2]
    simp only [map_neg, map_add, map_mul]
    ring
  have hq2 : X ^ 2 - C ((3 * Real.sqrt 2 : ℝ) : ℂ) * X + C ((1 - 2 * Real.sqrt 2 : ℝ) : ℂ) =
      (X - C (fig3Root₃ : ℂ)) * (X - C (fig3Root₄ : ℂ)) := by
    have h1 : (fig3Root₃ : ℂ) + (fig3Root₄ : ℂ) = ((3 * Real.sqrt 2 : ℝ) : ℂ) := by
      exact_mod_cast hsum2
    have h2 : (fig3Root₃ : ℂ) * (fig3Root₄ : ℂ) = ((1 - 2 * Real.sqrt 2 : ℝ) : ℂ) := by
      exact_mod_cast hprod2
    rw [← h1, ← h2]
    simp only [map_add, map_mul]
    ring
  rw [hq1, hq2]
  ring

/-- Exact multiset of roots of `(csgDistMatrix diamondGraph witnessFig3).charpoly`. -/
theorem roots_charpoly_witnessFig3DistMatrix :
    (csgDistMatrix diamondGraph witnessFig3).charpoly.roots =
      {(fig3Root₁ : ℂ), (fig3Root₂ : ℂ), (fig3Root₃ : ℂ), (fig3Root₄ : ℂ)} := by
  rw [charpoly_witnessFig3DistMatrix_eq_prod_linear]
  have h1 : X - C (fig3Root₁ : ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h2 : X - C (fig3Root₂ : ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h3 : X - C (fig3Root₃ : ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h4 : X - C (fig3Root₄ : ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C]
  rfl

/-- First eigenvalue `λ₁` stated at line 299 (equals `fig3Root₁`). -/
noncomputable def fig3PaperLambda₁ : ℝ := fig3Root₁

/-- Second eigenvalue `λ₂ = -λ₁` stated at line 299. -/
noncomputable def fig3PaperLambda₂ : ℝ := -fig3PaperLambda₁

/-- Third eigenvalue `λ₃ = (-√(14 - 2^{7/2}) + 3√2)/2` stated at line 299. -/
noncomputable def fig3PaperLambda₃ : ℝ :=
  (-Real.sqrt (14 - (2 : ℝ) ^ ((7 : ℝ) / 2)) + 3 * Real.sqrt 2) / 2

/-- Fourth eigenvalue `λ₄ = -λ₃` stated at line 299 (equals `fig3Root₂`). -/
noncomputable def fig3PaperLambda₄ : ℝ := -fig3PaperLambda₃

private lemma fig3Root₁_neg : fig3Root₁ < 0 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : 0 ≤ Real.sqrt (14 - (2 : ℝ) ^ ((7 : ℝ) / 2)) := Real.sqrt_nonneg _
  dsimp only [fig3Root₁]
  linarith

private lemma fig3Root₂_neg : fig3Root₂ < 0 := by
  have hsq1 : (Real.sqrt (14 - (2 : ℝ) ^ ((7 : ℝ) / 2))) ^ 2 = 14 - 8 * Real.sqrt 2 := by
    rw [Real.sq_sqrt fourteen_sub_two_rpow_nonneg, two_rpow_seven_halves]
  have hlt : Real.sqrt (14 - (2 : ℝ) ^ ((7 : ℝ) / 2)) < 3 * Real.sqrt 2 := by
    have hsq_lt : (Real.sqrt (14 - (2 : ℝ) ^ ((7 : ℝ) / 2))) ^ 2 < (3 * Real.sqrt 2) ^ 2 := by
      rw [hsq1]
      have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    nlinarith [Real.sqrt_nonneg (14 - (2 : ℝ) ^ ((7 : ℝ) / 2)), Real.sqrt_nonneg 2]
  dsimp only [fig3Root₂]
  linarith

/-- Disproof of line 299 (`λ₂`): `fig3PaperLambda₂ = -fig3PaperLambda₁` fails to be a root of
`(csgDistMatrix diamondGraph witnessFig3).charpoly`. -/
theorem fig3PaperLambda₂_not_root :
    Polynomial.eval (fig3PaperLambda₂ : ℂ)
      (csgDistMatrix diamondGraph witnessFig3).charpoly ≠ 0 := by
  have hroot₁ : Polynomial.eval (fig3Root₁ : ℂ)
      (csgDistMatrix diamondGraph witnessFig3).charpoly = 0 := by
    rw [charpoly_witnessFig3DistMatrix_eq_prod_linear]
    simp
  rw [charpoly_witnessFig3DistMatrix_eq.1] at hroot₁ ⊢
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C] at hroot₁ ⊢
  have heq :
      (fig3PaperLambda₂ : ℂ) ^ 4 - 16 * (fig3PaperLambda₂ : ℂ) ^ 2 -
          24 * (fig3PaperLambda₂ : ℂ) - 7 =
        48 * (fig3Root₁ : ℂ) := by
    have hlam : fig3PaperLambda₂ = -fig3Root₁ := rfl
    rw [hlam, Complex.ofReal_neg]
    linear_combination hroot₁
  rw [heq]
  exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr fig3Root₁_neg.ne)

/-- Disproof of line 299 (`λ₃`): `fig3PaperLambda₃ = (-√(14 - 2^{7/2}) + 3√2)/2 = -fig3Root₂`
fails to be a root of `(csgDistMatrix diamondGraph witnessFig3).charpoly`. -/
theorem fig3PaperLambda₃_not_root :
    Polynomial.eval (fig3PaperLambda₃ : ℂ)
      (csgDistMatrix diamondGraph witnessFig3).charpoly ≠ 0 := by
  have hroot₂ : Polynomial.eval (fig3Root₂ : ℂ)
      (csgDistMatrix diamondGraph witnessFig3).charpoly = 0 := by
    rw [charpoly_witnessFig3DistMatrix_eq_prod_linear]
    simp
  rw [charpoly_witnessFig3DistMatrix_eq.1] at hroot₂ ⊢
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C] at hroot₂ ⊢
  have hlam : fig3PaperLambda₃ = -fig3Root₂ := by
    dsimp only [fig3PaperLambda₃, fig3Root₂]
    ring
  have heq :
      (fig3PaperLambda₃ : ℂ) ^ 4 - 16 * (fig3PaperLambda₃ : ℂ) ^ 2 -
          24 * (fig3PaperLambda₃ : ℂ) - 7 =
        48 * (fig3Root₂ : ℂ) := by
    rw [hlam, Complex.ofReal_neg]
    linear_combination hroot₂
  rw [heq]
  exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr fig3Root₂_neg.ne)

/-- Disproof of line 299's symmetric pairing: any symmetric four-tuple `(±λ₁, ±λ₃)` yields a
zero linear coefficient `0 ≠ -24` and cannot reproduce the characteristic polynomial. -/
theorem fig3PaperProd_ne_charpoly :
    (X - C (fig3PaperLambda₁ : ℂ)) * (X - C (fig3PaperLambda₂ : ℂ)) *
        (X - C (fig3PaperLambda₃ : ℂ)) * (X - C (fig3PaperLambda₄ : ℂ)) ≠
      (csgDistMatrix diamondGraph witnessFig3).charpoly := by
  intro heq
  have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff 1) heq
  have hsym :
      (X - C (fig3PaperLambda₁ : ℂ)) * (X - C (fig3PaperLambda₂ : ℂ)) *
          (X - C (fig3PaperLambda₃ : ℂ)) * (X - C (fig3PaperLambda₄ : ℂ)) =
        (X ^ 2 - C ((fig3PaperLambda₁ : ℂ) ^ 2)) *
          (X ^ 2 - C ((fig3PaperLambda₃ : ℂ) ^ 2)) := by
    have h2 : fig3PaperLambda₂ = -fig3PaperLambda₁ := rfl
    have h4 : fig3PaperLambda₄ = -fig3PaperLambda₃ := rfl
    simp only [h2, h4, Complex.ofReal_neg, map_neg, map_pow]
    ring
  rw [hsym, charpoly_witnessFig3DistMatrix_eq.1] at hcoeff
  have hmul :
      ((X ^ 2 - C ((fig3PaperLambda₁ : ℂ) ^ 2)) *
          (X ^ 2 - C ((fig3PaperLambda₃ : ℂ) ^ 2))) =
        X ^ 4 - C ((fig3PaperLambda₁ : ℂ) ^ 2 + (fig3PaperLambda₃ : ℂ) ^ 2) * X ^ 2 +
          C ((fig3PaperLambda₁ : ℂ) ^ 2 * (fig3PaperLambda₃ : ℂ) ^ 2) := by
    simp only [map_add, map_mul]
    ring
  rw [hmul] at hcoeff
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C, coeff_C_mul_X]
    at hcoeff
  norm_num at hcoeff

end Fig3Spectrum

end Papers.arxiv_2307_05718
