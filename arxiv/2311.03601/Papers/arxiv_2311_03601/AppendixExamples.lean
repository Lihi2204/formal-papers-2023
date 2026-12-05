module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Casals, "A binary invariant of matrix
   mutation", arXiv:2311.03601, https://arxiv.org/abs/2311.03601v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03601.FiveByFiveExample

/-!
# Appendix Congruent Non-Mutation-Equivalent Examples ($n = 9$ and $n = 13$)

Formalization of the explicit $9 \times 9$ and $13 \times 13$ congruent pairs `(B, X)` from the
Appendix of Roger Casals, *A binary invariant of matrix mutation*
(`arXiv:2311.03601v1`):

1. **Nine-by-nine example (`exB9`, `exX9`)**: `exB9` is skew-symmetric, `exX9.det = 1`, `exB9` and
   `exX9 * exB9 * exX9ᵀ` are congruent over `ℤ`, and `deltaInvariant exB9 = 0` whereas
   `deltaInvariant (exX9 * exB9 * exX9ᵀ) = 2`, so `¬ MutationEquiv exB9 (exX9 * exB9 * exX9ᵀ)`.
2. **Thirteen-by-thirteen example (`exB13`, `exX13`)**: `exB13` is skew-symmetric, `exX13.det = 1`,
   `exB13` and `exX13 * exB13 * exX13ᵀ` are congruent over `ℤ`, and `deltaInvariant exB13 = 2`
   whereas `deltaInvariant (exX13 * exB13 * exX13ᵀ) = 0`, so
   `¬ MutationEquiv exB13 (exX13 * exB13 * exX13ᵀ)`.

## Main declarations

- `Papers.arxiv_2311_03601.exB9`, `Papers.arxiv_2311_03601.exX9`,
  `Papers.arxiv_2311_03601.exB9_transpose_eq_neg`, `Papers.arxiv_2311_03601.exX9_det_eq_one`,
  `Papers.arxiv_2311_03601.congruentOverZ_exB9`, `Papers.arxiv_2311_03601.deltaInvariant_exB9`,
  `Papers.arxiv_2311_03601.deltaInvariant_exB9_conj`,
  `Papers.arxiv_2311_03601.not_mutationEquiv_exB9`.
- `Papers.arxiv_2311_03601.exB13`, `Papers.arxiv_2311_03601.exX13`,
  `Papers.arxiv_2311_03601.exB13_transpose_eq_neg`, `Papers.arxiv_2311_03601.exX13_det_eq_one`,
  `Papers.arxiv_2311_03601.congruentOverZ_exB13`,
  `Papers.arxiv_2311_03601.deltaInvariant_exB13`,
  `Papers.arxiv_2311_03601.deltaInvariant_exB13_conj`,
  `Papers.arxiv_2311_03601.not_mutationEquiv_exB13`.

## Source correspondence

- `arXiv:2311.03601v1`, `\label{sec:app}` (`main.tex:894–958`): `exB9`, `exX9`,
  `exB9_transpose_eq_neg`, `exX9_det_eq_one`, `congruentOverZ_exB9`, `deltaInvariant_exB9`,
  `deltaInvariant_exB9_conj`, `not_mutationEquiv_exB9`, `exB13`, `exX13`,
  `exB13_transpose_eq_neg`, `exX13_det_eq_one`, `congruentOverZ_exB13`, `deltaInvariant_exB13`,
  `deltaInvariant_exB13_conj`, `not_mutationEquiv_exB13`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2311_03601

private lemma map_mod_four_listMatAt {n : ℕ} (L : List ℤ)
    (L4 : List (ZMod 4))
    (hchk : checkMatBool n
      (fun i j ↦ ((listMatAt n L i j : ℤ) : ZMod 4) == listMatAt n L4 i j) = true)
    (i j : Fin n) : ((matOfList n L i j : ℤ) : ZMod 4) = listMatAt n L4 i.1 j.1 := by
  rw [matOfList_apply]
  exact beq_iff_eq.mp (forall_of_checkMatBool hchk i j)

/-! ### Appendix Example for $n = 9$ -/

section Example9

/-- Row-major integer entry list of `exB9`. -/
def arrB9 : List ℤ := [
  0, 4, 13, -3, -22, 35, -74, 201, 190, -4, 0, 0, 2, -31, -61, 54, -48, 32, -13, 0, 0, -1, -1, 25,
  -37, 77, 55, 3, -2, 1, 0, 12, 93, -123, 230, 124, 22, 31, 1, -12, 0, 109, -129, 211, 71, -35,
  61, -25, -93, -109, 0, -92, 118, 18, 74, -54, 37, 123, 129, 92, 0, -514, -175, -201, 48, -77,
  -230, -211, -118, 514, 0, 97, -190, -32, -55, -124, -71, -18, 175, -97, 0
]

/-- Row-major integer entry list of `exX9`. -/
def arrX9 : List ℤ := [
  4, -14, -38, -20, 73, 76, 204, 807, 2977, 3, -5, -22, -5, 18, 43, 119, 546, 2214, -5, 14, 49,
  14, -47, -102, -296, -1316, -5267, 5, -5, -25, -4, 17, 46, 113, 555, 2307, 2, -3, -16, -6, 21,
  27, 73, 306, 1170, -2, 5, 17, 5, -18, -33, -88, -398, -1590, -1, 4, 10, 6, -22, -20, -53, -201,
  -718, -4, 13, 45, 14, -50, -88, -246, -1084, -4285, -3, 8, 28, 8, -28, -54, -151, -674, -2684
]

private def arrX9inv : List ℤ := [
  -12843, 2393, -903, 212, 80, 13, -38521, 12, -4, -9169, 1719, -642, 147, 56, 3, -27502, 10, -2,
  -11158, 2089, -782, 180, 68, 5, -33468, 12, -3, 1045, -198, 73, -15, -7, 5, 3134, -3, 0, 1714,
  -352, 112, -15, -6, 16, 5145, -9, 4, 1090, -148, 91, -40, -15, -30, 3262, 11, -5, 17303, -3237,
  1213, -280, -106, -9, 51899, -18, 5, -13892, 2606, -972, 222, 84, 4, -41669, 16, -5, 2349, -442,
  164, -37, -14, 0, 7046, -3, 1
]

private def arrLX9 : List (ZMod 4) := [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 2, 1, 3, 1, 0,
  0, 0, 0, 0, 3, 0, 3, 1, 1, 0, 0, 0, 0, 3, 3, 3, 0, 2, 1, 0, 0, 0, 3, 3, 3, 0, 0, 3, 1, 0, 0, 1,
  0, 0, 1, 2, 0, 1, 1, 0, 1, 2, 0, 3, 2, 0, 2, 1, 1
]

private def arrB9mod4 : List (ZMod 4) := [
  0, 0, 1, 1, 2, 3, 2, 1, 2, 0, 0, 0, 2, 1, 3, 2, 0, 0, 3, 0, 0, 3, 3, 1, 3, 1, 3, 3, 2, 1, 0, 0,
  1, 1, 2, 0, 2, 3, 1, 0, 0, 1, 3, 3, 3, 1, 1, 3, 3, 3, 0, 0, 2, 2, 2, 2, 1, 3, 1, 0, 0, 2, 1, 3,
  0, 3, 2, 1, 2, 2, 0, 1, 2, 0, 1, 0, 1, 2, 3, 3, 0
]

private def arrX9mod4 : List (ZMod 4) := [
  0, 2, 2, 0, 1, 0, 0, 3, 1, 3, 3, 2, 3, 2, 3, 3, 2, 2, 3, 2, 1, 2, 1, 2, 0, 0, 1, 1, 3, 3, 0, 1,
  2, 1, 3, 3, 2, 1, 0, 2, 1, 3, 1, 2, 2, 2, 1, 1, 1, 2, 3, 0, 2, 2, 3, 0, 2, 2, 2, 0, 3, 3, 2, 0,
  1, 1, 2, 2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 2, 1, 2, 0
]

private def arrXB9mod4 : List (ZMod 4) := [
  3, 3, 3, 0, 0, 1, 2, 0, 0, 2, 1, 0, 1, 3, 1, 1, 3, 1, 3, 1, 1, 0, 2, 1, 1, 2, 0, 2, 3, 1, 3, 3,
  0, 3, 2, 2, 3, 0, 3, 0, 3, 0, 1, 3, 0, 3, 3, 2, 0, 1, 1, 2, 3, 1, 3, 0, 1, 0, 0, 1, 0, 3, 0, 3,
  2, 1, 3, 1, 2, 2, 0, 3, 2, 0, 2, 2, 3, 3, 2, 3, 1
]

private def arrBp9mod4 : List (ZMod 4) := [
  0, 1, 0, 1, 2, 3, 1, 2, 3, 3, 0, 0, 3, 2, 3, 0, 2, 3, 0, 0, 0, 0, 1, 3, 0, 0, 2, 3, 1, 0, 0, 3,
  1, 3, 0, 1, 2, 2, 3, 1, 0, 1, 1, 3, 2, 1, 1, 1, 3, 3, 0, 0, 2, 1, 3, 0, 0, 1, 3, 0, 0, 1, 3, 2,
  2, 0, 0, 1, 2, 3, 0, 1, 1, 1, 2, 3, 2, 3, 1, 3, 0
]

private def arrLSB9 : List (ZMod 4) := [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0, 0, 3, 3, 1, 1, 0,
  0, 0, 0, 0, 2, 1, 3, 3, 1, 0, 0, 0, 0, 0, 2, 1, 1, 0, 1, 0, 0, 0, 3, 2, 3, 2, 0, 0, 1, 0, 0, 2,
  3, 1, 2, 2, 2, 3, 1, 0, 0, 2, 3, 0, 1, 2, 0, 0, 1
]

private def arrLSBp9 : List (ZMod 4) := [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 1, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 2, 2, 1, 0, 0, 1,
  3, 2, 3, 3, 1, 0, 1, 0, 0, 3, 1, 1, 3, 1, 2, 2, 1
]

/-- The $9 \times 9$ skew-symmetric matrix `B` in the Appendix. -/
def exB9 : Matrix (Fin 9) (Fin 9) ℤ := matOfList 9 arrB9

theorem exB9_def : exB9 = matOfList 9 arrB9 := rfl

/-- The $9 \times 9$ unimodular matrix `X` in the Appendix. -/
def exX9 : Matrix (Fin 9) (Fin 9) ℤ := matOfList 9 arrX9

theorem exX9_def : exX9 = matOfList 9 arrX9 := rfl

/-- `exB9` is skew-symmetric. -/
theorem exB9_transpose_eq_neg : exB9ᵀ = -exB9 :=
  skew_of_bool_check exB9 (listMatAt 9 arrB9) (fun _ _ ↦ rfl) (by decide)

/-- `exX9 * exB9 * exX9ᵀ` is skew-symmetric. -/
theorem exB9_conj_transpose_eq_neg :
    (exX9 * exB9 * exX9ᵀ)ᵀ = -(exX9 * exB9 * exX9ᵀ) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    exB9_transpose_eq_neg]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- `exX9` has determinant `1`. -/
theorem exX9_det_eq_one : exX9.det = 1 :=
  det_eq_one_of_cert exX9 (matOfList 9 arrX9inv) (listMatAt 9 arrX9)
    (listMatAt 9 arrX9inv) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by decide) arrLX9
    [] [(0, 4), (4, 5), (5, 6)]
    (by decide) (by decide) (by decide) (by decide)

/-- `exB9` and `exX9 * exB9 * exX9ᵀ` are congruent over `ℤ`. -/
theorem congruentOverZ_exB9 : CongruentOverZ exB9 (exX9 * exB9 * exX9ᵀ) :=
  (congruentOverZ_iff).mpr ⟨exX9, exX9_det_eq_one.symm ▸ isUnit_one, rfl⟩

/-- `deltaInvariant exB9 = 0`. -/
theorem deltaInvariant_exB9 : deltaInvariant exB9 = 0 :=
  deltaInvariant_of_cert_mod4 exB9 (listMatAt 9 arrB9mod4)
    (map_mod_four_listMatAt arrB9 arrB9mod4 (by decide)) arrLSB9
    [(5, 6), (6, 7), (7, 8)] [(0, 2), (1, 4), (3, 8), (5, 7), (7, 8)] 0
    (by decide) (by decide) (by decide) (by decide)

/-- `deltaInvariant (exX9 * exB9 * exX9ᵀ) = 2`. -/
theorem deltaInvariant_exB9_conj : deltaInvariant (exX9 * exB9 * exX9ᵀ) = 2 :=
  deltaInvariant_of_cert_mod4 (exX9 * exB9 * exX9ᵀ) (listMatAt 9 arrBp9mod4)
    (conj_mod_four_eq_bool exX9 exB9 arrX9mod4 arrB9mod4 arrXB9mod4 arrBp9mod4
      (map_mod_four_listMatAt arrX9 arrX9mod4 (by decide))
      (map_mod_four_listMatAt arrB9 arrB9mod4 (by decide)) (by decide) (by decide))
    arrLSBp9 [(6, 7), (7, 8)] [(0, 1), (2, 4), (3, 8), (5, 7)] 2
    (by decide) (by decide) (by decide) (by decide)

/-- `exB9` and `exX9 * exB9 * exX9ᵀ` are not mutation equivalent. -/
theorem not_mutationEquiv_exB9 : ¬ MutationEquiv exB9 (exX9 * exB9 * exX9ᵀ) := by
  intro hmut
  have h := deltaInvariant_eq_of_mutationEquiv exB9_transpose_eq_neg hmut
  rw [deltaInvariant_exB9, deltaInvariant_exB9_conj] at h
  exact absurd h (by decide)

end Example9

/-! ### Appendix Example for $n = 13$ -/

section Example13

/-- Row-major integer entry list of `exB13`. -/
def arrB13 : List ℤ := [
  0, 2, -2, 11, -31, -35, 128, -408, 86, -316, -1288, -4120, -8869, -2, 0, 1, -12, 42, 65, -255,
  706, 17, -168, 2475, 11745, 26626, 2, -1, 0, 10, -33, -49, 190, -534, 3, 59, -1851, -8455,
  -19089, -11, 12, -10, 0, -6, 6, -45, 53, 121, -541, 368, 4295, 10366, 31, -42, 33, 6, 0, 18,
  -136, 157, 385, -1714, 1116, 13387, 32336, 35, -65, 49, -6, -18, 0, -32, 293, -352, 1512, 502,
  -5255, -13801, -128, 255, -190, 45, 136, 32, 0, -327, 34, -98, -1084, -4297, -9552, 408, -706,
  534, -53, -157, -293, 327, 0, -211, 1041, -3078, -18715, -43439, -86, -17, -3, -121, -385, 352,
  -34, 211, 0, 332, -539, -4019, -9493, 316, 168, -59, 541, 1714, -1512, 98, -1041, -332, 0,
  -1229, -15981, -38721, 1288, -2475, 1851, -368, -1116, -502, 1084, 3078, 539, 1229, 0, 11612,
  28373, 4120, -11745, 8455, -4295, -13387, 5255, 4297, 18715, 4019, 15981, -11612, 0, 23684,
  8869, -26626, 19089, -10366, -32336, 13801, 9552, 43439, 9493, 38721, -28373, -23684, 0
]

/-- Row-major integer entry list of `exX13`. -/
def arrX13 : List ℤ := [
  -5, 9, 10, -64, 112, -539, 1968, 4901, 7622, 10674, 28116, 7513, 25176, 2, 1, 13, -80, 68, -436,
  1745, 4451, 7043, 10350, 26013, 8751, 31233, 3, -3, -2, 10, -28, 126, -446, -1102, -1687, -2315,
  -6263, -1421, -4527, -3, 0, -7, 51, -32, 237, -982, -2530, -4041, -6051, -14906, -5465, -19870,
  2, -5, -12, 73, -86, 486, -1873, -4735, -7425, -10714, -27461, -8411, -29361, 2, -3, -2, 13,
  -31, 137, -483, -1191, -1838, -2519, -6778, -1605, -5161, -1, 2, 11, -60, 64, -380, 1486, 3768,
  5915, 8584, 21895, 6870, 24140, 0, 2, 11, -69, 68, -405, 1597, 4057, 6399, 9331, 23634, 7676,
  27175, -1, 3, 11, -66, 75, -423, 1629, 4110, 6449, 9287, 23828, 7287, 25411, 2, -3, -8, 48, -60,
  332, -1275, -3225, -5053, -7284, -18687, -5691, -19838, -1, -4, -19, 118, -110, 681, -2700,
  -6874, -10846, -15869, -40096, -13149, -46672, 0, 2, 13, -77, 79, -469, 1836, 4653, 7319, 10629,
  27053, 8590, 30254, 3, -4, -5, 28, -52, 250, -907, -2260, -3504, -4901, -12943, -3391, -11301
]

private def arrX13inv : List ℤ := [
  9441625, -2941138, -1092844, 141161, 61463, 28336630, 4466, -1108, -416, 122, -28, -8, 3,
  3982110, -1240435, -460950, 59537, 25940, 11951284, 1877, -471, -182, 54, -14, -2, 2, 16360095,
  -5096269, -1893684, 244592, 106531, 49100644, 7740, -1922, -729, 218, -51, -15, 5, -3739421,
  1164850, 432844, -55906, -24354, -11222916, -1768, 440, 167, -50, 13, 3, -1, -11172540, 3480305,
  1293263, -167020, -72788, -33531506, -5298, 1314, 505, -157, 41, 10, -3, 18012222, -5610929,
  -2084931, 269276, 117312, 54059066, 8540, -2113, -805, 247, -62, -17, 4, -7358318, 2292152,
  851741, -110010, -47925, -22084108, -3479, 867, 330, -98, 25, 6, -3, -1639982, 510877, 189814,
  -24516, -10672, -4921987, -782, 190, 70, -22, 4, 3, 0, 18358411, -5718760, -2125008, 274455,
  119566, 55098066, 8698, -2156, -821, 250, -62, -17, 5, 5998616, -1868613, -694340, 89677, 39065,
  18003309, 2845, -703, -267, 82, -20, -6, 1, -4378283, 1363863, 506792, -65454, -28516,
  -13140294, -2075, 514, 196, -60, 15, 4, -1, -17540052, 5463837, 2030275, -262224, -114229,
  -52641975, -8307, 2060, 783, -237, 58, 16, -5, 3336839, -1039446, -386242, 49886, 21731,
  10014668, 1580, -392, -149, 45, -11, -3, 1
]

private def arrLX13 : List (ZMod 4) := [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 0, 1, 2, 3, 1, 0, 0, 0, 0, 0, 0, 0, 2, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 3,
  2, 3, 1, 0, 0, 0, 0, 0, 3, 2, 3, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0,
  0, 0, 1, 2, 1, 2, 1, 1, 0, 2, 1, 1, 1, 0, 0, 3, 3, 1, 2, 2, 1, 1, 0, 2, 0, 3, 1, 0, 3, 2, 2, 2,
  3, 0, 0, 0, 3, 1, 1, 1, 1
]

private def arrB13mod4 : List (ZMod 4) := [
  0, 2, 2, 3, 1, 1, 0, 0, 2, 0, 0, 0, 3, 2, 0, 1, 0, 2, 1, 1, 2, 1, 0, 3, 1, 2, 2, 3, 0, 2, 3, 3,
  2, 2, 3, 3, 1, 1, 3, 1, 0, 2, 0, 2, 2, 3, 1, 1, 3, 0, 3, 2, 3, 2, 1, 2, 0, 2, 0, 1, 1, 2, 0, 3,
  0, 3, 3, 1, 2, 2, 0, 0, 1, 0, 0, 2, 1, 3, 0, 3, 2, 1, 0, 0, 0, 1, 2, 2, 0, 3, 0, 0, 2, 2, 3, 3,
  3, 3, 0, 1, 1, 2, 1, 1, 2, 3, 1, 3, 3, 0, 2, 3, 0, 0, 1, 1, 3, 0, 0, 1, 1, 2, 0, 2, 3, 0, 0, 3,
  3, 3, 0, 1, 3, 0, 0, 2, 0, 2, 3, 1, 0, 0, 1, 0, 3, 3, 1, 1, 3, 1, 3, 3, 1, 0, 0, 0, 1, 2, 1, 2,
  0, 1, 0, 3, 1, 1, 3, 0, 0
]

private def arrX13mod4 : List (ZMod 4) := [
  3, 1, 2, 0, 0, 1, 0, 1, 2, 2, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 3, 3, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2,
  2, 2, 1, 1, 1, 3, 1, 1, 0, 1, 3, 0, 1, 2, 2, 3, 1, 2, 3, 2, 2, 3, 0, 1, 2, 2, 3, 1, 3, 2, 3, 1,
  3, 2, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 3, 3, 3, 2, 3, 0, 0, 0, 2, 0, 3, 0, 3, 2, 0, 0, 2, 3, 3, 0,
  3, 1, 1, 3, 3, 2, 0, 3, 3, 3, 3, 2, 3, 1, 1, 2, 1, 3, 0, 3, 3, 2, 1, 0, 0, 0, 0, 1, 3, 3, 0, 1,
  1, 2, 3, 0, 1, 2, 2, 1, 0, 2, 2, 3, 0, 3, 0, 0, 2, 1, 3, 3, 3, 0, 1, 3, 1, 1, 2, 2, 3, 0, 3, 0,
  0, 2, 1, 0, 0, 3, 1, 1, 3
]

private def arrXB13mod4 : List (ZMod 4) := [
  1, 2, 1, 3, 3, 0, 1, 2, 1, 0, 1, 1, 1, 3, 1, 3, 2, 0, 3, 1, 2, 2, 1, 2, 1, 2, 1, 3, 0, 2, 1, 0,
  0, 0, 2, 3, 0, 3, 0, 0, 2, 2, 0, 0, 3, 0, 3, 3, 1, 3, 1, 3, 0, 2, 1, 2, 3, 2, 0, 3, 0, 1, 1, 1,
  3, 0, 3, 2, 2, 0, 0, 0, 1, 2, 2, 3, 3, 3, 0, 3, 2, 0, 3, 2, 0, 1, 0, 2, 0, 2, 2, 3, 0, 2, 2, 3,
  3, 0, 0, 2, 2, 2, 1, 1, 3, 1, 3, 1, 2, 3, 0, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 3, 2, 1, 2,
  2, 1, 1, 3, 3, 3, 1, 1, 3, 3, 0, 2, 2, 3, 0, 3, 0, 3, 1, 3, 2, 2, 1, 3, 0, 3, 3, 0, 3, 2, 2, 2,
  3, 0, 1, 0, 2, 0, 1, 1, 2
]

private def arrBp13mod4 : List (ZMod 4) := [
  0, 0, 1, 3, 0, 1, 0, 3, 3, 2, 1, 1, 0, 0, 0, 2, 3, 3, 3, 0, 0, 3, 3, 1, 1, 1, 3, 2, 0, 1, 2, 0,
  1, 3, 3, 2, 3, 2, 3, 1, 1, 3, 0, 1, 1, 2, 1, 3, 2, 3, 3, 0, 0, 1, 2, 3, 0, 1, 0, 0, 1, 3, 1, 3,
  1, 3, 1, 0, 3, 3, 0, 1, 2, 3, 0, 3, 2, 3, 0, 0, 3, 2, 0, 3, 0, 3, 2, 0, 0, 2, 0, 1, 0, 1, 3, 0,
  2, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 3, 1, 2, 3, 0, 3, 1, 1, 2, 2, 1, 2, 2, 1, 0, 0, 3, 1, 0, 2,
  2, 3, 3, 3, 1, 1, 3, 1, 0, 3, 3, 2, 0, 1, 0, 3, 3, 2, 1, 1, 2, 2, 0, 3, 2, 3, 0, 2, 0, 3, 1, 0,
  3, 1, 0, 3, 2, 1, 0, 2, 0
]

private def arrLSB13 : List (ZMod 4) := [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0,
  0, 2, 3, 1, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 2, 2,
  2, 0, 1, 0, 0, 0, 0, 0, 3, 3, 3, 2, 3, 3, 1, 1, 1, 0, 0, 0, 0, 2, 1, 1, 1, 3, 0, 2, 2, 1, 1, 0,
  0, 0, 3, 0, 0, 3, 0, 1, 2, 3, 2, 0, 1, 0, 0, 1, 1, 2, 2, 2, 1, 0, 1, 0, 0, 3, 1, 0, 0, 0, 1, 1,
  2, 1, 2, 2, 2, 3, 3, 0, 1
]

private def arrLSBp13 : List (ZMod 4) := [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0,
  0, 2, 1, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 2, 0,
  0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 2, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 3, 0, 2, 1, 0, 0, 2, 1, 0,
  0, 0, 1, 2, 3, 1, 2, 3, 1, 2, 0, 1, 1, 0, 0, 3, 2, 1, 3, 0, 3, 2, 0, 0, 3, 2, 1, 0, 1, 3, 0, 1,
  1, 2, 3, 2, 1, 2, 3, 1, 1
]

/-- The $13 \times 13$ skew-symmetric matrix `B` in the Appendix. -/
def exB13 : Matrix (Fin 13) (Fin 13) ℤ := matOfList 13 arrB13

theorem exB13_def : exB13 = matOfList 13 arrB13 := rfl

/-- The $13 \times 13$ unimodular matrix `X` in the Appendix. -/
def exX13 : Matrix (Fin 13) (Fin 13) ℤ := matOfList 13 arrX13

theorem exX13_def : exX13 = matOfList 13 arrX13 := rfl

/-- `exB13` is skew-symmetric. -/
theorem exB13_transpose_eq_neg : exB13ᵀ = -exB13 :=
  skew_of_bool_check exB13 (listMatAt 13 arrB13) (fun _ _ ↦ rfl) (by decide)

/-- `exX13 * exB13 * exX13ᵀ` is skew-symmetric. -/
theorem exB13_conj_transpose_eq_neg :
    (exX13 * exB13 * exX13ᵀ)ᵀ = -(exX13 * exB13 * exX13ᵀ) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    exB13_transpose_eq_neg]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- `exX13` has determinant `1`. -/
theorem exX13_det_eq_one : exX13.det = 1 :=
  det_eq_one_of_cert exX13 (matOfList 13 arrX13inv) (listMatAt 13 arrX13)
    (listMatAt 13 arrX13inv) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by decide) arrLX13
    [] [(2, 5), (4, 5)]
    (by decide) (by decide) (by decide) (by decide)

/-- `exB13` and `exX13 * exB13 * exX13ᵀ` are congruent over `ℤ`. -/
theorem congruentOverZ_exB13 : CongruentOverZ exB13 (exX13 * exB13 * exX13ᵀ) :=
  (congruentOverZ_iff).mpr ⟨exX13, exX13_det_eq_one.symm ▸ isUnit_one, rfl⟩

/-- `deltaInvariant exB13 = 2`. -/
theorem deltaInvariant_exB13 : deltaInvariant exB13 = 2 :=
  deltaInvariant_of_cert_mod4 exB13 (listMatAt 13 arrB13mod4)
    (map_mod_four_listMatAt arrB13 arrB13mod4 (by decide)) arrLSB13
    [(11, 12)] [(0, 3), (1, 2), (4, 5), (6, 7), (8, 10), (9, 12)] 2
    (by decide) (by decide) (by decide) (by decide)

/-- `deltaInvariant (exX13 * exB13 * exX13ᵀ) = 0`. -/
theorem deltaInvariant_exB13_conj : deltaInvariant (exX13 * exB13 * exX13ᵀ) = 0 :=
  deltaInvariant_of_cert_mod4 (exX13 * exB13 * exX13ᵀ) (listMatAt 13 arrBp13mod4)
    (conj_mod_four_eq_bool exX13 exB13 arrX13mod4 arrB13mod4 arrXB13mod4 arrBp13mod4
      (map_mod_four_listMatAt arrX13 arrX13mod4 (by decide))
      (map_mod_four_listMatAt arrB13 arrB13mod4 (by decide)) (by decide) (by decide))
    arrLSBp13 [] [(0, 2), (1, 3), (4, 6), (5, 7), (8, 9), (10, 11)] 0
    (by decide) (by decide) (by decide) (by decide)

/-- `exB13` and `exX13 * exB13 * exX13ᵀ` are not mutation equivalent. -/
theorem not_mutationEquiv_exB13 : ¬ MutationEquiv exB13 (exX13 * exB13 * exX13ᵀ) := by
  intro hmut
  have h := deltaInvariant_eq_of_mutationEquiv exB13_transpose_eq_neg hmut
  rw [deltaInvariant_exB13, deltaInvariant_exB13_conj] at h
  exact absurd h (by decide)

end Example13

end Papers.arxiv_2311_03601
