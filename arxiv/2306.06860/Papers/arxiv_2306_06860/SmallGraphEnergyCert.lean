module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soňa Pavlíková, Daniel Ševčovič, Jozef
   Širáň, "Extreme and statistical properties of eigenvalue indices of simple connected graphs",
   arXiv:2306.06860, https://arxiv.org/abs/2306.06860, DOI:
   https://doi.org/10.1016/j.disc.2023.113635. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06860.SmallGraphEnum7
public import Papers.arxiv_2306_06860.EigenvalueBounds

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import PaperLib.Combinatorics.SimpleGraph.Energetic
import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Exact `K_a ∨ (K_2 ⊔ K_2)` Energy and Degree-8 SOS Certificate for 7-Vertex Graphs

Computes the exact characteristic polynomial and graph energy of `joinCliqueDisjointK2 a`
(`K_a ∨ (K_2 ⊔ K_2)`), establishes the isomorphism `(graphOfMask 983040)ᶜ ≃g joinCliqueDisjointK2 3`
(`energy = 12`), and verifies via an integer sum-of-squares polynomial majorant `|x| ≤ P(x)` on
`[-6, 6]` and exact trace moments `tr(A^p)` (`0 ≤ p ≤ 8`) that every other complement graph in
`canonMasks 3..8` has energy strictly less than `12`.

## Main declarations

- `charpoly_adjMatrix_joinCliqueDisjointK2`: exact characteristic polynomial of `K_a ∨ (K_2 ⊔ K_2)`.
- `energy_joinCliqueDisjointK2`: `(joinCliqueDisjointK2 a).energy = a + 2 + √(a^2 + 12a + 4)`.
- `energy_joinCliqueDisjointK2_three`: `(joinCliqueDisjointK2 3).energy = 12`.
- `compl_graphOfMask_special_iso_joinCliqueDisjointK2`:
  `(graphOfMask 983040)ᶜ ≃g K_3 ∨ (K_2 ⊔ K_2)`.
- `energy_compl_graphOfMask_lt_twelve`: `Gᶜ.energy < 12` for all canonical `3 ≤ ec ≤ 8` masks
  other than `complFourEdgesSpecialMask`.

## Source correspondence

- `paper-clean.tex:232-233, 607`: Proposition 2(b) extreme spectral power on `m = 7` vertices and
  the second `Λ^{pow} = 12` graph `K_3 ∨ (K_2 ⊔ K_2)`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Polynomial Finset

namespace Papers.arxiv_2306_06860

/-! ### 1. Exact Spectrum and Energy of `K_a ∨ (K_2 ⊔ K_2)` and Mask `983040` -/

section JoinCliqueDisjointK2Spec

/-- For `1 ≤ a`, the monic adjacency characteristic polynomial of `K_a ∨ (K_2 ⊔ K_2)`
(`joinCliqueDisjointK2 a`) factors as `(X + 1)^(a + 1) * (X - 1) * (X^2 - a*X - (3*a + 1))`. -/
theorem charpoly_adjMatrix_joinCliqueDisjointK2 {a : ℕ} (ha : 1 ≤ a)
    (R : Type*) [CommRing R] :
    ((joinCliqueDisjointK2 a).adjMatrix R).charpoly =
      (Polynomial.X + 1) ^ (a + 1) * (Polynomial.X - 1) *
        (Polynomial.X ^ 2 - (a : R[X]) * Polynomial.X - (3 * (a : R[X]) + 1)) := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  let H : SimpleGraph (Fin 2 ⊕ Fin 2) :=
    (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
  let _instH : DecidableRel H.Adj := fun (u v : Fin 2 ⊕ Fin 2) ↦
    match u, v with
    | .inl x, .inl y => inferInstanceAs (Decidable (x ≠ y))
    | .inr x, .inr y => inferInstanceAs (Decidable (x ≠ y))
    | .inl _, .inr _ => isFalse (by simp [H])
    | .inr _, .inl _ => isFalse (by simp [H])
  have hH_cm : (H.adjMatrix R).charmatrix =
      Matrix.fromBlocks ((⊤ : SimpleGraph (Fin 2)).adjMatrix R).charmatrix 0 0
        ((⊤ : SimpleGraph (Fin 2)).adjMatrix R).charmatrix := by
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j
    · by_cases hij : i = j
      · subst hij; simp [Matrix.charmatrix_apply_eq]
      · simp [Matrix.charmatrix_apply_ne, hij, H, SimpleGraph.adjMatrix_apply]
    · simp [Matrix.charmatrix_apply_ne, H, SimpleGraph.adjMatrix_apply]
    · simp [Matrix.charmatrix_apply_ne, H, SimpleGraph.adjMatrix_apply]
    · by_cases hij : i = j
      · subst hij; simp [Matrix.charmatrix_apply_eq]
      · simp [Matrix.charmatrix_apply_ne, hij, H, SimpleGraph.adjMatrix_apply]
  have hK2 : (((⊤ : SimpleGraph (Fin 2)).adjMatrix R).charpoly) =
      (Polynomial.X - 1) * (Polynomial.X + 1) := by
    rw [SimpleGraph.charpoly_adjMatrix_top (V := Fin 2) R, Fintype.card_fin]
    norm_num
  have hH_cp : (H.adjMatrix R).charpoly = (Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2 := by
    rw [Matrix.charpoly, hH_cm, Matrix.det_fromBlocks_zero₁₂, ← Matrix.charpoly, hK2]
    ring
  have hHc : Hᶜ = (⊥ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 2)) := by
    ext (x | x) (y | y)
    · by_cases h : x = y <;> simp [h, H]
    · simp [H]
    · simp [H]
    · by_cases h : x = y <;> simp [h, H]
  have hHc_mat : Hᶜ.adjMatrix R =
      ((⊥ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 2))).adjMatrix R := by
    ext u v
    by_cases h : Hᶜ.Adj u v
    · have h' : ((⊥ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 2))).Adj u v := by
        rwa [← hHc]
      simp [SimpleGraph.adjMatrix_apply, h, h']
    · have h' : ¬ ((⊥ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 2))).Adj u v := by
        rwa [← hHc]
      simp [SimpleGraph.adjMatrix_apply, h, h']
  have hHc_cp : (Hᶜ.adjMatrix R).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 4) := by
    rw [hHc_mat, SimpleGraph.charpoly_adjMatrix_join_bot_bot]
    simp only [Fintype.card_fin]
    norm_num
  have hHc_comp : ((Hᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) =
      (Polynomial.X + 1) ^ 2 * ((Polynomial.X + 1) ^ 2 - 4) := by
    rw [hHc_cp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
    ring
  have hcp_eq : (joinCliqueDisjointK2 a).adjMatrix R =
      (((⊤ : SimpleGraph (Fin a)).join H).adjMatrix R) := by
    ext u v
    rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    have heq : (joinCliqueDisjointK2 a).Adj u v = ((⊤ : SimpleGraph (Fin a)).join H).Adj u v :=
      rfl
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (heq ▸ h1) h2
    · exact absurd (heq.symm ▸ h2) h1
    · rfl
  rw [hcp_eq,
    SimpleGraph.charpoly_adjMatrix_join_top_left (V := Fin a) (W := Fin 2 ⊕ Fin 2) H R,
    Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, hH_cp, hHc_comp]
  have hm14 : (-1 : R[X]) ^ (2 + 2) = 1 := by norm_num
  have hpow : (Polynomial.X + 1 : R[X]) ^ (a - 1) * (Polynomial.X + 1) ^ 2 =
      (Polynomial.X + 1) ^ (a + 1) := by
    rw [← pow_add, show a - 1 + 2 = a + 1 by omega]
  rw [hm14, mul_one]
  calc (Polynomial.X + 1) ^ (a - 1) *
        ((Polynomial.X + 1) * ((Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2) -
          (a : R[X]) * ((Polynomial.X + 1) ^ 2 * ((Polynomial.X + 1) ^ 2 - 4)))
      = ((Polynomial.X + 1) ^ (a - 1) * (Polynomial.X + 1) ^ 2) *
          (Polynomial.X - 1) *
          (Polynomial.X ^ 2 - (a : R[X]) * Polynomial.X - (3 * (a : R[X]) + 1)) := by ring
    _ = (Polynomial.X + 1) ^ (a + 1) * (Polynomial.X - 1) *
          (Polynomial.X ^ 2 - (a : R[X]) * Polynomial.X - (3 * (a : R[X]) + 1)) := by
        rw [hpow]

/-- Exact energy formula: for every `1 ≤ a`,
`(joinCliqueDisjointK2 a).energy = a + 2 + √(a^2 + 12*a + 4)`. -/
theorem energy_joinCliqueDisjointK2 {a : ℕ} (ha : 1 ≤ a) :
    (joinCliqueDisjointK2 a).energy =
      (a : ℝ) + 2 + Real.sqrt ((a : ℝ) ^ 2 + 12 * a + 4) := by
  let d : ℝ := Real.sqrt ((a : ℝ) ^ 2 + 12 * a + 4)
  let r1 : ℝ := ((a : ℝ) + d) / 2
  let r2 : ℝ := ((a : ℝ) - d) / 2
  have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
  have ha0 : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
  have hd2 : d ^ 2 = (a : ℝ) ^ 2 + 12 * a + 4 := Real.sq_sqrt (by positivity)
  have hd_gt : (a : ℝ) < d := by nlinarith
  have hr1_pos : 0 < r1 := by dsimp [r1]; linarith
  have hr2_neg : r2 < 0 := by dsimp [r2]; linarith
  have hq : Polynomial.X ^ 2 - (a : ℝ[X]) * Polynomial.X - (3 * (a : ℝ[X]) + 1) =
      (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) := by
    have hsum : (a : ℝ[X]) = Polynomial.C r1 + Polynomial.C r2 := by
      rw [← map_add, show r1 + r2 = (a : ℝ) by dsimp [r1, r2]; ring, map_natCast]
    have hprod : -(3 * (a : ℝ[X]) + 1) = Polynomial.C r1 * Polynomial.C r2 := by
      have hm : -(3 * (a : ℝ) + 1) = r1 * r2 := by
        have h1 : r1 * r2 = ((a : ℝ) ^ 2 - d ^ 2) / 4 := by dsimp [r1, r2]; ring
        rw [h1, hd2]; ring
      rw [← map_mul, ← hm, map_neg, map_add, map_mul, map_ofNat, map_natCast, map_one]
    calc Polynomial.X ^ 2 - (a : ℝ[X]) * Polynomial.X - (3 * (a : ℝ[X]) + 1)
        = Polynomial.X ^ 2 - (Polynomial.C r1 + Polynomial.C r2) * Polynomial.X +
            Polynomial.C r1 * Polynomial.C r2 := by rw [← hsum, ← hprod]; ring
      _ = (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) := by ring
  let p1 : ℝ[X] := (Polynomial.X + Polynomial.C (1 : ℝ)) ^ (a + 1)
  let p2 : ℝ[X] := Polynomial.X - Polynomial.C (1 : ℝ)
  let p3 : ℝ[X] := Polynomial.X - Polynomial.C r1
  let p4 : ℝ[X] := Polynomial.X - Polynomial.C r2
  have hp1 : p1 ≠ 0 := ((Polynomial.monic_X_add_C _).pow _).ne_zero
  have hp2 : p2 ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hp3 : p3 ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hp4 : p4 ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hcp : ((joinCliqueDisjointK2 a).adjMatrix ℝ).charpoly = p1 * p2 * (p3 * p4) := by
    simpa only [p1, p2, p3, p4, map_one, ← hq] using
      charpoly_adjMatrix_joinCliqueDisjointK2 ha ℝ
  rw [(joinCliqueDisjointK2 a).energy_eq_charpolyEnergy,
    Matrix.charpolyEnergy_eq_add_of_charpoly_eq_mul (mul_ne_zero hp1 hp2) (mul_ne_zero hp3 hp4) hcp,
    Matrix.sum_abs_roots_mul hp1 hp2, Matrix.sum_abs_roots_mul hp3 hp4]
  simp only [p1, p2, p3, p4, Matrix.sum_map_abs_roots_X_add_C_pow,
    Polynomial.roots_X_sub_C, Multiset.map_singleton, Multiset.sum_singleton,
    abs_one, mul_one, abs_of_pos hr1_pos, abs_of_neg hr2_neg, Nat.cast_add, Nat.cast_one]
  have hdiff : r1 - r2 = d := by dsimp [r1, r2]; ring
  linarith

/-- On `7` vertices (`a = 3`), `joinCliqueDisjointK2 3` has energy `12`. -/
theorem energy_joinCliqueDisjointK2_three :
    (joinCliqueDisjointK2 3).energy = 12 := by
  rw [energy_joinCliqueDisjointK2 (by omega)]
  have h49 : Real.sqrt (((3 : ℕ) : ℝ) ^ 2 + 12 * ((3 : ℕ) : ℝ) + 4) = 7 := by
    rw [show ((3 : ℕ) : ℝ) ^ 2 + 12 * ((3 : ℕ) : ℝ) + 4 = 7 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h49]; norm_num

private def specialIsoTo (x : Fin 7) : Fin 3 ⊕ (Fin 2 ⊕ Fin 2) :=
  match x.1 with
  | 0 => .inl 0
  | 1 => .inl 1
  | 2 => .inl 2
  | 3 => .inr (.inl 0)
  | 4 => .inr (.inl 1)
  | 5 => .inr (.inr 0)
  | _ => .inr (.inr 1)

private def specialIsoInv : Fin 3 ⊕ (Fin 2 ⊕ Fin 2) → Fin 7
  | .inl ⟨0, _⟩ => 0
  | .inl ⟨1, _⟩ => 1
  | .inl _ => 2
  | .inr (.inl ⟨0, _⟩) => 3
  | .inr (.inl _) => 4
  | .inr (.inr ⟨0, _⟩) => 5
  | .inr (.inr _) => 6

/-- The complement of `graphOfMask complFourEdgesSpecialMask` (`983040`, `C_4 ⊔ 3K_1`) is
isomorphic to `joinCliqueDisjointK2 3` (`K_3 ∨ (K_2 ⊔ K_2)`). -/
theorem compl_graphOfMask_special_iso_joinCliqueDisjointK2 :
    Nonempty ((graphOfMask complFourEdgesSpecialMask)ᶜ ≃g joinCliqueDisjointK2 3) := by
  refine ⟨⟨⟨specialIsoTo, specialIsoInv, ?_, ?_⟩, ?_⟩⟩
  · intro x; fin_cases x <;> rfl
  · rintro (x | x | x) <;> fin_cases x <;> rfl
  · intro a b
    have h : ∀ u v : Fin 7,
        ((joinCliqueDisjointK2 3).Adj (specialIsoTo u) (specialIsoTo v) ↔
          (graphOfMask complFourEdgesSpecialMask)ᶜ.Adj u v) := by
      decide
    exact h a b

end JoinCliqueDisjointK2Spec

/-! ### 2. Integer Sum-of-Squares Polynomial Bound on `[-6, 6]` -/

section SosPolynomialCert

private def aIntBump : List ℤ := [
  430187, -221743, 23078495, 8895074, -84897963, -3824723, 171883742, -130173100, 20834031
]

private def sosAm : List (ℤ × List ℤ) := [
  (664152, [1000000, -7574878, 2120471, 18462536, -14009923]),
  (344498, [0, 1000000, -4321845, 5472913, -2130355]),
  (8266686, [0, 0, 1000000, -2139448, 1141513]),
  (307272, [0, 0, 0, 1000000, -1039202]),
  (5342, [0, 0, 0, 0, 1000000]),
  (239322000000, [1, -1]),
  (3195785281866, [0, 1, -1]),
  (2702565063640, [0, 0, 1, 1]),
  (11275328197522, [0, 0, 0, 1, 1]),
  (861124999544, [0, 1]),
  (1943824719518736, [1])
]

private def sosBm : List (ℤ × List ℤ) := [
  (194222, [1000000, -6131501, -7369111, 16975919]),
  (642502, [0, 1000000, -6963109, 7222565]),
  (7654824, [0, 0, 1000000, -1245148]),
  (7238, [0, 0, 0, 1000000]),
  (10142109630222, [1]),
  (10142109630222, [0, 1]),
  (16902745885628, [1]),
  (16902745885628, [0, 1]),
  (16902745885628, [0, 0, 1]),
  (28891102965414, [1]),
  (28891102965414, [0, 1]),
  (28891102965414, [0, 0, 1]),
  (28891102965414, [0, 0, 0, 1])
]

private def sosAp : List (ℤ × List ℤ) := [
  (133748, [1000000, 8095788, 14433137, -9544394, -21257900]),
  (1875780, [0, 1000000, 6428691, 5288922, -15320396]),
  (5885706, [0, 0, 1000000, 1486920, -2820226]),
  (521564, [0, 0, 0, 1000000, 707581]),
  (2048420, [0, 0, 0, 0, 1000000]),
  (1167142000000, [1, -1]),
  (71760280475868, [0, 1, -1]),
  (194033567092404, [0, 0, 1, 1]),
  (166004517287960, [0, 0, 0, 1, -1]),
  (336751183016868, [0, 0, 0, 1]),
  (857837890971248, [1])
]

private def sosBp : List (ℤ × List ℤ) := [
  (724626, [1000000, 6479843, 1238210, -26214398]),
  (158640, [0, 1000000, 2281092, 944358]),
  (1768712, [0, 0, 1000000, 2365923]),
  (166234, [0, 0, 0, 1000000]),
  (105296825640254, [1]),
  (423700835926310, [1]),
  (423700835926310, [0, 1]),
  (611997305462188, [1]),
  (611997305462188, [0, 1]),
  (611997305462188, [0, 0, 1]),
  (611997305462188, [0, 0, 0, 1])
]

private def masksL3 : List ℕ := [
  41984, 409600, 1441792, 1703936, 1835008
]

private def masksL4 : List ℕ := [
  42016, 345088, 410624, 868352, 1090560, 1458176, 1720320, 1837056, 1966080
]

private def masksL5 : List ℕ := [
  304160, 345120, 377856, 410656, 435200, 450560, 789024, 869376, 983104, 999424, 1090592,
  1393664, 1459200, 1614848, 1721344, 1744896, 1835076, 1838080, 1916928, 1982464, 2031616
]

private def masksL6 : List ℕ := [
  111648, 119328, 120320, 376928, 377888, 377920, 435232, 450561, 451584, 696864, 713216, 725536,
  745728, 861216, 869408, 983136, 992256, 1000448, 1007616, 1352736, 1393696, 1426432, 1459232,
  1483776, 1499136, 1512448, 1614880, 1706256, 1721376, 1736784, 1745920, 1761280, 1837600,
  1838112, 1876992, 1917952, 1949696, 1983488, 2031680, 2048000, 2064384
]

private def masksL7a : List ℕ := [
  40496, 44336, 120352, 185872, 377952, 386080, 412944, 415236, 451104, 451616, 452096, 483616,
  713248, 714240, 745760, 893984, 910336, 987680, 992288, 1000480, 1007617, 1007872, 1008640,
  1025024, 1040384, 1160224, 1167904, 1168896, 1171744, 1270024, 1394976, 1395968, 1425504
]

private def masksL7b : List ℕ := [
  1426464, 1426496, 1466504, 1483808, 1499137, 1500160, 1512480, 1722640, 1745440, 1745952,
  1761281, 1761792, 1762304, 1774112, 1794304, 1870368, 1877024, 1879040, 1892480, 1909792,
  1917984, 1933408, 1950720, 1983520, 2008064, 2023424, 2031712, 2040832, 2049024, 2056192,
  2064448, 2080768
]

private def masksL8a : List ℕ := [
  120368, 185904, 347440, 377968, 382496, 412976, 448016, 452128, 504864, 512544, 513536, 521216,
  714256, 714272, 747016, 831008, 845316, 863520, 865440, 871944, 873988, 910368, 975392, 976384,
  989728, 990720, 993568, 994560, 1007904, 1008160, 1008672, 1009152, 1024096
]

private def masksL8b : List ℕ := [
  1025056, 1025088, 1040385, 1041408, 1089072, 1092912, 1125672, 1127592, 1168928, 1234448,
  1238536, 1396000, 1426528, 1434656, 1461520, 1461768, 1463812, 1499680, 1500192, 1500672,
  1532192, 1684512, 1692192, 1693184, 1723664, 1757712, 1761552, 1761824, 1762336, 1762816,
  1794336, 1806880, 1815552
]

private def masksL8c : List ℕ := [
  1823232, 1830912, 1841824, 1842692, 1877060, 1879072, 1886752, 1887744, 1892512, 1942560,
  1949792, 1950752, 1950784, 1958912, 1984784, 1986704, 2008096, 2023425, 2024448, 2036256,
  2040864, 2049056, 2056193, 2056448, 2057216, 2064450, 2064480, 2073600, 2080832, 2081792,
  2088960
]

private def polyAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

private def polyScale (c : ℤ) (xs : List ℤ) : List ℤ := xs.map (c * ·)

private def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => polyAdd (polyScale x ys) (0 :: polyMul xs ys)

private def sosSum (ps : List (ℤ × List ℤ)) : List ℤ :=
  ps.foldl (fun acc (w, p) ↦ polyAdd acc (polyScale w (polyMul p p))) []

private def allZero : List ℤ → Bool
  | [] => true
  | x :: xs => decide (x = 0) && allZero xs

private def polyEq : List ℤ → List ℤ → Bool
  | [], bs => allZero bs
  | as, [] => allZero as
  | a :: as, b :: bs => decide (a = b) && polyEq as bs

private def tgtPolyMinus : List ℤ :=
  polyAdd (polyScale (2 * 1000000000000) aIntBump) [0, -12000000000000000000]

private def tgtPolyPlus : List ℤ :=
  polyAdd (polyScale (2 * 1000000000000) aIntBump) [0, 12000000000000000000]

private lemma chk_sos_weights :
    (sosAm.all (fun p ↦ decide (0 < p.1)) && sosBm.all (fun p ↦ decide (0 < p.1)) &&
     sosAp.all (fun p ↦ decide (0 < p.1)) && sosBp.all (fun p ↦ decide (0 < p.1))) = true := by
  decide

private lemma chk_sos_minus :
    polyEq (polyAdd (sosSum sosAm) (polyMul [1, 0, -1] (sosSum sosBm))) tgtPolyMinus = true := by
  decide

private lemma chk_sos_plus :
    polyEq (polyAdd (sosSum sosAp) (polyMul [1, 0, -1] (sosSum sosBp))) tgtPolyPlus = true := by
  decide

private def evalIntPoly (xs : List ℤ) (u : ℝ) : ℝ :=
  match xs with
  | [] => 0
  | c :: cs => (c : ℝ) + u * evalIntPoly cs u

private lemma evalIntPoly_polyAdd (xs ys : List ℤ) (u : ℝ) :
    evalIntPoly (polyAdd xs ys) u = evalIntPoly xs u + evalIntPoly ys u := by
  induction xs generalizing ys with
  | nil => simp [polyAdd, evalIntPoly]
  | cons x xs ih =>
      cases ys with
      | nil => simp [polyAdd, evalIntPoly]
      | cons y ys =>
          simp only [polyAdd, evalIntPoly, Int.cast_add, ih]
          ring

private lemma evalIntPoly_polyScale (c : ℤ) (xs : List ℤ) (u : ℝ) :
    evalIntPoly (polyScale c xs) u = (c : ℝ) * evalIntPoly xs u := by
  induction xs with
  | nil => simp [polyScale, evalIntPoly]
  | cons x xs ih =>
      simp only [polyScale, List.map_cons, evalIntPoly, Int.cast_mul] at ih ⊢
      rw [ih]; ring

private lemma evalIntPoly_polyMul (xs ys : List ℤ) (u : ℝ) :
    evalIntPoly (polyMul xs ys) u = evalIntPoly xs u * evalIntPoly ys u := by
  induction xs with
  | nil => simp [polyMul, evalIntPoly]
  | cons x xs ih =>
      simp only [polyMul, evalIntPoly_polyAdd, evalIntPoly_polyScale, evalIntPoly, ih]
      simp only [Int.cast_zero, zero_add]
      ring

private lemma evalIntPoly_allZero {xs : List ℤ} (h : allZero xs = true) (u : ℝ) :
    evalIntPoly xs u = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [allZero, Bool.and_eq_true, decide_eq_true_eq] at h
      simp [evalIntPoly, h.1, ih h.2]

private lemma evalIntPoly_eq_of_polyEq {xs ys : List ℤ} (h : polyEq xs ys = true) (u : ℝ) :
    evalIntPoly xs u = evalIntPoly ys u := by
  induction xs generalizing ys with
  | nil => simp only [polyEq] at h; rw [evalIntPoly, evalIntPoly_allZero h]
  | cons x xs ih =>
      cases ys with
      | nil =>
          change allZero (x :: xs) = true at h
          rw [evalIntPoly_allZero h, evalIntPoly]
      | cons y ys =>
          simp only [polyEq, Bool.and_eq_true, decide_eq_true_eq] at h
          simp only [evalIntPoly, h.1, ih h.2]

private lemma evalIntPoly_foldl_nonneg (ps : List (ℤ × List ℤ)) (acc : List ℤ) (u : ℝ)
    (hacc : 0 ≤ evalIntPoly acc u)
    (hps : ps.all (fun p ↦ decide (0 < p.1)) = true) :
    0 ≤ evalIntPoly
      (ps.foldl (fun a (wp : ℤ × List ℤ) ↦ polyAdd a (polyScale wp.1 (polyMul wp.2 wp.2))) acc)
      u := by
  induction ps generalizing acc with
  | nil => simpa using hacc
  | cons wp ps ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hps
      apply ih _ _ hps.2
      rw [evalIntPoly_polyAdd, evalIntPoly_polyScale, evalIntPoly_polyMul, ← sq]
      have hw : (0 : ℝ) ≤ wp.1 := by exact_mod_cast hps.1.le
      have hsq : 0 ≤ evalIntPoly wp.2 u ^ 2 := sq_nonneg _
      nlinarith only [hacc, hw, hsq]

private lemma evalIntPoly_sosSum_nonneg {ps : List (ℤ × List ℤ)}
    (hps : ps.all (fun p ↦ decide (0 < p.1)) = true) (u : ℝ) :
    0 ≤ evalIntPoly (sosSum ps) u :=
  evalIntPoly_foldl_nonneg ps [] u (by simp [evalIntPoly]) hps

private lemma abs_mul_six_pow_eight_le_poly {x : ℝ} (hx : |x| ≤ 6) :
    (1000000 : ℝ) * 6 ^ 8 * |x| ≤
      ∑ p : Fin 9, (aIntBump.getD p.1 0 : ℝ) * 6 ^ (8 - p.1) * x ^ p.1 := by
  let u : ℝ := x / 6
  have hu2 : 0 ≤ 1 - u ^ 2 := by
    have hu_abs : |u| ≤ 1 := by
      dsimp [u]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      linarith
    have hsq : u ^ 2 ≤ 1 := by nlinarith [abs_nonneg u, sq_abs u, hu_abs]
    linarith
  have hw := chk_sos_weights
  simp only [Bool.and_eq_true] at hw
  have hAm := evalIntPoly_sosSum_nonneg hw.1.1.1 u
  have hBm := evalIntPoly_sosSum_nonneg hw.1.1.2 u
  have hAp := evalIntPoly_sosSum_nonneg hw.1.2 u
  have hBp := evalIntPoly_sosSum_nonneg hw.2 u
  have h1m2 : evalIntPoly [1, 0, -1] u = 1 - u ^ 2 := by
    simp only [evalIntPoly, Int.cast_one, Int.cast_zero, Int.cast_neg]
    ring
  have hm_nonneg : 0 ≤ evalIntPoly tgtPolyMinus u := by
    rw [← evalIntPoly_eq_of_polyEq chk_sos_minus u, evalIntPoly_polyAdd,
      evalIntPoly_polyMul, h1m2]
    nlinarith only [hAm, hBm, hu2]
  have hp_nonneg : 0 ≤ evalIntPoly tgtPolyPlus u := by
    rw [← evalIntPoly_eq_of_polyEq chk_sos_plus u, evalIntPoly_polyAdd,
      evalIntPoly_polyMul, h1m2]
    nlinarith only [hAp, hBp, hu2]
  have hlin_m : evalIntPoly tgtPolyMinus u =
      2 * (1000000000000 : ℝ) * (evalIntPoly aIntBump u - 1000000 * x) := by
    simp only [tgtPolyMinus, evalIntPoly_polyAdd, evalIntPoly_polyScale]
    have hl : evalIntPoly [0, -12000000000000000000] u = -2000000000000000000 * x := by
      simp only [evalIntPoly, Int.cast_zero, Int.cast_neg, Int.cast_ofNat, u]
      ring
    rw [hl]; push_cast; ring
  have hlin_p : evalIntPoly tgtPolyPlus u =
      2 * (1000000000000 : ℝ) * (evalIntPoly aIntBump u + 1000000 * x) := by
    simp only [tgtPolyPlus, evalIntPoly_polyAdd, evalIntPoly_polyScale]
    have hl : evalIntPoly [0, 12000000000000000000] u = 2000000000000000000 * x := by
      simp only [evalIntPoly, Int.cast_zero, Int.cast_ofNat, u]
      ring
    rw [hl]; push_cast; ring
  rw [hlin_m] at hm_nonneg
  rw [hlin_p] at hp_nonneg
  have hpos_scale : (0 : ℝ) < 2 * 1000000000000 := by norm_num
  have hm' : 1000000 * x ≤ evalIntPoly aIntBump u := by nlinarith only [hm_nonneg, hpos_scale]
  have hp' : -1000000 * x ≤ evalIntPoly aIntBump u := by nlinarith only [hp_nonneg, hpos_scale]
  have habs : (1000000 : ℝ) * |x| ≤ evalIntPoly aIntBump u := by
    rw [abs_le] at *; cases le_total x 0 with
    | inl hle => rw [abs_of_nonpos hle]; linarith only [hp']
    | inr hge => rw [abs_of_nonneg hge]; linarith only [hm']
  have hmul6 : (1000000 : ℝ) * 6 ^ 8 * |x| ≤ evalIntPoly aIntBump u * 6 ^ 8 := by
    have h6p : (0 : ℝ) ≤ 6 ^ 8 := by positivity
    linarith only [mul_le_mul_of_nonneg_right habs h6p]
  have hexpand : evalIntPoly aIntBump u * 6 ^ 8 =
      ∑ p : Fin 9, (aIntBump.getD p.1 0 : ℝ) * 6 ^ (8 - p.1) * x ^ p.1 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.val_zero, Fin.val_succ,
      aIntBump, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.getD_some, Option.getD_none, evalIntPoly, u]
    norm_num
    ring
  linarith only [hmul6, hexpand]

end SosPolynomialCert

/-! ### 3. Exact Trace-Moment Verification for `canonMasks 3..8 \ {983040}` -/

section TraceCert7

private structure Row7 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ

private structure Mat7 where
  r0 : Row7
  r1 : Row7
  r2 : Row7
  r3 : Row7
  r4 : Row7
  r5 : Row7
  r6 : Row7

private def dot7 (a b : Row7) : ℤ :=
  a.c0 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2 + a.c3 * b.c3 +
  a.c4 * b.c4 + a.c5 * b.c5 + a.c6 * b.c6

private def trMulSym (A B : Mat7) : ℤ :=
  dot7 A.r0 B.r0 + dot7 A.r1 B.r1 + dot7 A.r2 B.r2 + dot7 A.r3 B.r3 +
  dot7 A.r4 B.r4 + dot7 A.r5 B.r5 + dot7 A.r6 B.r6

private def mulSym7 (A B : Mat7) : Mat7 :=
  ⟨⟨dot7 A.r0 B.r0, dot7 A.r0 B.r1, dot7 A.r0 B.r2, dot7 A.r0 B.r3,
      dot7 A.r0 B.r4, dot7 A.r0 B.r5, dot7 A.r0 B.r6⟩,
   ⟨dot7 A.r1 B.r0, dot7 A.r1 B.r1, dot7 A.r1 B.r2, dot7 A.r1 B.r3,
      dot7 A.r1 B.r4, dot7 A.r1 B.r5, dot7 A.r1 B.r6⟩,
   ⟨dot7 A.r2 B.r0, dot7 A.r2 B.r1, dot7 A.r2 B.r2, dot7 A.r2 B.r3,
      dot7 A.r2 B.r4, dot7 A.r2 B.r5, dot7 A.r2 B.r6⟩,
   ⟨dot7 A.r3 B.r0, dot7 A.r3 B.r1, dot7 A.r3 B.r2, dot7 A.r3 B.r3,
      dot7 A.r3 B.r4, dot7 A.r3 B.r5, dot7 A.r3 B.r6⟩,
   ⟨dot7 A.r4 B.r0, dot7 A.r4 B.r1, dot7 A.r4 B.r2, dot7 A.r4 B.r3,
      dot7 A.r4 B.r4, dot7 A.r4 B.r5, dot7 A.r4 B.r6⟩,
   ⟨dot7 A.r5 B.r0, dot7 A.r5 B.r1, dot7 A.r5 B.r2, dot7 A.r5 B.r3,
      dot7 A.r5 B.r4, dot7 A.r5 B.r5, dot7 A.r5 B.r6⟩,
   ⟨dot7 A.r6 B.r0, dot7 A.r6 B.r1, dot7 A.r6 B.r2, dot7 A.r6 B.r3,
      dot7 A.r6 B.r4, dot7 A.r6 B.r5, dot7 A.r6 B.r6⟩⟩

private def bit0 (mask u v : ℕ) : ℤ :=
  if u == v then 0 else if mask.testBit (pairIdx u v) then 0 else 1

private def complMat7 (mask : ℕ) : Mat7 :=
  ⟨⟨0, bit0 mask 0 1, bit0 mask 0 2, bit0 mask 0 3, bit0 mask 0 4, bit0 mask 0 5, bit0 mask 0 6⟩,
   ⟨bit0 mask 1 0, 0, bit0 mask 1 2, bit0 mask 1 3, bit0 mask 1 4, bit0 mask 1 5, bit0 mask 1 6⟩,
   ⟨bit0 mask 2 0, bit0 mask 2 1, 0, bit0 mask 2 3, bit0 mask 2 4, bit0 mask 2 5, bit0 mask 2 6⟩,
   ⟨bit0 mask 3 0, bit0 mask 3 1, bit0 mask 3 2, 0, bit0 mask 3 4, bit0 mask 3 5, bit0 mask 3 6⟩,
   ⟨bit0 mask 4 0, bit0 mask 4 1, bit0 mask 4 2, bit0 mask 4 3, 0, bit0 mask 4 5, bit0 mask 4 6⟩,
   ⟨bit0 mask 5 0, bit0 mask 5 1, bit0 mask 5 2, bit0 mask 5 3, bit0 mask 5 4, 0, bit0 mask 5 6⟩,
   ⟨bit0 mask 6 0, bit0 mask 6 1, bit0 mask 6 2, bit0 mask 6 3, bit0 mask 6 4, bit0 mask 6 5, 0⟩⟩

private def checkMaskVal (mask : ℕ) : ℤ :=
  let A := complMat7 mask
  let A2 := mulSym7 A A
  let A3 := mulSym7 A2 A
  let A4 := mulSym7 A2 A2
  let t0 : ℤ := 7
  let t2 := trMulSym A A
  let t3 := trMulSym A2 A
  let t4 := trMulSym A2 A2
  let t5 := trMulSym A3 A2
  let t6 := trMulSym A3 A3
  let t7 := trMulSym A4 A3
  let t8 := trMulSym A4 A4
  430187 * 1679616 * t0 + 23078495 * 46656 * t2 + 8895074 * 7776 * t3 +
    (-84897963) * 1296 * t4 + (-3824723) * 216 * t5 + 171883742 * 36 * t6 +
    (-130173100) * 6 * t7 + 20834031 * t8

private def intLtBool : ℤ → ℤ → Bool
  | Int.ofNat m, Int.ofNat n => m.blt n
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => true
  | Int.negSucc m, Int.negSucc n => n.blt m

private lemma lt_of_intLtBool {a b : ℤ} (h : intLtBool a b = true) : a < b := by
  cases a <;> cases b <;> simp [intLtBool, Nat.blt_eq] at h ⊢ <;> omega

private def checkMask (mask : ℕ) : Bool :=
  intLtBool (checkMaskVal mask) 20155392000000

private lemma chk_L3 : masksL3.all checkMask = true := by decide
private lemma chk_L4 : masksL4.all checkMask = true := by decide
private lemma chk_L5 : masksL5.all checkMask = true := by decide
private lemma chk_L6 : masksL6.all checkMask = true := by decide
private lemma chk_L7a : masksL7a.all checkMask = true := by decide
private lemma chk_L7b : masksL7b.all checkMask = true := by decide
private lemma chk_L8a : masksL8a.all checkMask = true := by decide
private lemma chk_L8b : masksL8b.all checkMask = true := by decide
private lemma chk_L8c : masksL8c.all checkMask = true := by decide

private lemma checkMask_of_mem_canonMasks {ec mask : ℕ}
    (hec3 : 3 ≤ ec) (hec8 : ec ≤ 8) (hmem : mask ∈ canonMasks ec)
    (hne : mask ≠ complFourEdgesSpecialMask) :
    checkMask mask = true := by
  have hec_mem : ec = 3 ∨ ec = 4 ∨ ec = 5 ∨ ec = 6 ∨ ec = 7 ∨ ec = 8 := by omega
  rcases hec_mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp chk_L3 mask hmem
  · have hm4 : mask ∈ masksL4 := by
      have hsub : ∀ x ∈ canonMasks 4, x = complFourEdgesSpecialMask ∨ x ∈ masksL4 := by decide
      exact (hsub mask hmem).resolve_left hne
    exact List.all_eq_true.mp chk_L4 mask hm4
  · exact List.all_eq_true.mp chk_L5 mask hmem
  · exact List.all_eq_true.mp chk_L6 mask hmem
  · have hm7 : mask ∈ masksL7a ∨ mask ∈ masksL7b := by
      have hsub : canonL7 = masksL7a ++ masksL7b := by decide
      rw [show canonMasks 7 = canonL7 from rfl, hsub, List.mem_append] at hmem
      exact hmem
    rcases hm7 with h | h
    · exact List.all_eq_true.mp chk_L7a mask h
    · exact List.all_eq_true.mp chk_L7b mask h
  · have hm8 : mask ∈ masksL8a ∨ mask ∈ masksL8b ∨ mask ∈ masksL8c := by
      have hsub : canonL8 = masksL8a ++ (masksL8b ++ masksL8c) := by decide
      rw [show canonMasks 8 = canonL8 from rfl, hsub, List.mem_append, List.mem_append] at hmem
      exact hmem
    rcases hm8 with h | h | h
    · exact List.all_eq_true.mp chk_L8a mask h
    · exact List.all_eq_true.mp chk_L8b mask h
    · exact List.all_eq_true.mp chk_L8c mask h

private def rowGet (r : Row7) (j : Fin 7) : ℤ :=
  match j.1 with
  | 0 => r.c0
  | 1 => r.c1
  | 2 => r.c2
  | 3 => r.c3
  | 4 => r.c4
  | 5 => r.c5
  | _ => r.c6

private def matRow (M : Mat7) (i : Fin 7) : Row7 :=
  match i.1 with
  | 0 => M.r0
  | 1 => M.r1
  | 2 => M.r2
  | 3 => M.r3
  | 4 => M.r4
  | 5 => M.r5
  | _ => M.r6

private def matGet (M : Mat7) (i j : Fin 7) : ℤ := rowGet (matRow M i) j

private noncomputable def toMatR (M : Mat7) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j ↦ (matGet M i j : ℝ)

private def matSym (M : Mat7) : Prop := ∀ i j : Fin 7, matGet M i j = matGet M j i

private lemma sum_rowGet_eq_dot7 (a b : Row7) :
    ∑ k : Fin 7, (rowGet a k : ℝ) * (rowGet b k : ℝ) = (dot7 a b : ℝ) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.val_zero, Fin.val_succ,
    rowGet, dot7]
  push_cast; ring

private lemma matGet_mulSym7 (A B : Mat7) (i j : Fin 7) :
    matGet (mulSym7 A B) i j = dot7 (matRow A i) (matRow B j) := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma toMatR_mulSym7 (A B : Mat7) (hB : matSym B) :
    toMatR (mulSym7 A B) = toMatR A * toMatR B := by
  ext i j
  simp only [toMatR, Matrix.of_apply, Matrix.mul_apply, matGet_mulSym7]
  rw [← sum_rowGet_eq_dot7]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (matGet A i k : ℝ) * (matGet B j k : ℝ) = (matGet A i k : ℝ) * (matGet B k j : ℝ)
  rw [hB k j]

private lemma trMulSym_eq (A B : Mat7) (hB : matSym B) :
    (trMulSym A B : ℝ) = (toMatR A * toMatR B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  have hdiag : ∀ i : Fin 7, (toMatR A * toMatR B) i i = (dot7 (matRow A i) (matRow B i) : ℝ) := by
    intro i
    simp only [toMatR, Matrix.of_apply, Matrix.mul_apply, ← sum_rowGet_eq_dot7]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (matGet A i k : ℝ) * (matGet B k i : ℝ) = (matGet A i k : ℝ) * (matGet B i k : ℝ)
    rw [hB k i]
  simp_rw [hdiag]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.val_zero, Fin.val_succ,
    matRow, trMulSym]
  push_cast; ring

private lemma matSym_of_toMatR_symm {M : Mat7} {B : Matrix (Fin 7) (Fin 7) ℝ}
    (hM : toMatR M = B) (hB : Bᵀ = B) : matSym M := by
  intro i j
  have h := congrFun (congrFun hB i) j
  simp only [Matrix.transpose_apply, ← hM, toMatR, Matrix.of_apply] at h
  exact (Int.cast_injective h).symm

private lemma matGet_complMat7 (mask : ℕ) (i j : Fin 7) :
    matGet (complMat7 mask) i j = bit0 mask i.1 j.1 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma bit0_cast (mask : ℕ) (i j : Fin 7) :
    (bit0 mask i.1 j.1 : ℝ) = ((graphOfMask mask)ᶜ.adjMatrix ℝ) i j := by
  rw [SimpleGraph.adjMatrix_apply]
  dsimp [bit0]
  by_cases heq : i = j
  · subst heq
    simp
  · have hij : (i.1 == j.1) = false := beq_false_of_ne (Fin.val_ne_of_ne heq)
    rw [hij]
    simp only [SimpleGraph.compl_adj, heq, ne_eq, not_false_eq_true, graphOfMask_adj, true_and]
    cases mask.testBit (pairIdx i.1 j.1) <;> simp

private lemma toMatR_complMat7 (mask : ℕ) :
    toMatR (complMat7 mask) = (graphOfMask mask)ᶜ.adjMatrix ℝ := by
  ext i j
  simp only [toMatR, Matrix.of_apply, matGet_complMat7]
  exact bit0_cast mask i j

private lemma trace_pow_adjMatrix_fin7 (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj] (p : ℕ) :
    ((G.adjMatrix ℝ) ^ p).trace =
      ∑ i : Fin (Fintype.card (Fin 7)), G.adjEigenvalues i ^ p := by
  have htr : ((G.adjMatrix ℝ) ^ p).trace =
      ∑ v : Fin 7, G.isHermitian_adjMatrix_real.eigenvalues v ^ p := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      G.isHermitian_adjMatrix_real.trace_pow_eq_sum_eigenvalues_pow p
  have hsum :
      ∑ i : Fin (Fintype.card (Fin 7)), G.adjEigenvalues i ^ p =
        ∑ v : Fin 7, G.isHermitian_adjMatrix_real.eigenvalues v ^ p := by
    refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 7))))
      _ _ fun i ↦ ?_
    rw [SimpleGraph.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
  rw [htr, ← hsum]

private lemma checkMaskVal_eq_sum_eigenvalues (mask : ℕ) :
    (checkMaskVal mask : ℝ) =
      ∑ p : Fin 9, (aIntBump.getD p.1 0 : ℝ) * 6 ^ (8 - p.1) *
        ∑ i : Fin (Fintype.card (Fin 7)), ((graphOfMask mask)ᶜ.adjEigenvalues i) ^ p.1 := by
  let G : SimpleGraph (Fin 7) := (graphOfMask mask)ᶜ
  let A_mat : Matrix (Fin 7) (Fin 7) ℝ := G.adjMatrix ℝ
  let A := complMat7 mask
  let A2 := mulSym7 A A
  let A3 := mulSym7 A2 A
  let A4 := mulSym7 A2 A2
  have hsym_mat : ∀ p : ℕ, (A_mat ^ p)ᵀ = A_mat ^ p := fun p ↦ by
    rw [Matrix.transpose_pow, SimpleGraph.transpose_adjMatrix]
  have hA : toMatR A = A_mat := toMatR_complMat7 mask
  have hsymA : matSym A := matSym_of_toMatR_symm hA (by simpa using hsym_mat 1)
  have hA2 : toMatR A2 = A_mat ^ 2 := by
    rw [toMatR_mulSym7 A A hsymA, hA, sq]
  have hsymA2 : matSym A2 := matSym_of_toMatR_symm hA2 (hsym_mat 2)
  have hA3 : toMatR A3 = A_mat ^ 3 := by
    rw [toMatR_mulSym7 A2 A hsymA, hA2, hA, ← pow_succ]
  have hsymA3 : matSym A3 := matSym_of_toMatR_symm hA3 (hsym_mat 3)
  have hA4 : toMatR A4 = A_mat ^ 4 := by
    rw [toMatR_mulSym7 A2 A2 hsymA2, hA2, ← pow_add]
  have hsymA4 : matSym A4 := matSym_of_toMatR_symm hA4 (hsym_mat 4)
  let evSum : ℕ → ℝ := fun p ↦
    ∑ i : Fin (Fintype.card (Fin 7)), (graphOfMask mask)ᶜ.adjEigenvalues i ^ p
  have ht2 : (trMulSym A A : ℝ) = evSum 2 := by
    rw [trMulSym_eq A A hsymA, hA, ← sq, trace_pow_adjMatrix_fin7]
  have ht3 : (trMulSym A2 A : ℝ) = evSum 3 := by
    rw [trMulSym_eq A2 A hsymA, hA2, hA, ← pow_succ, trace_pow_adjMatrix_fin7]
  have ht4 : (trMulSym A2 A2 : ℝ) = evSum 4 := by
    rw [trMulSym_eq A2 A2 hsymA2, hA2, ← pow_add, trace_pow_adjMatrix_fin7]
  have ht5 : (trMulSym A3 A2 : ℝ) = evSum 5 := by
    rw [trMulSym_eq A3 A2 hsymA2, hA3, hA2, ← pow_add, trace_pow_adjMatrix_fin7]
  have ht6 : (trMulSym A3 A3 : ℝ) = evSum 6 := by
    rw [trMulSym_eq A3 A3 hsymA3, hA3, ← pow_add, trace_pow_adjMatrix_fin7]
  have ht7 : (trMulSym A4 A3 : ℝ) = evSum 7 := by
    rw [trMulSym_eq A4 A3 hsymA3, hA4, hA3, ← pow_add, trace_pow_adjMatrix_fin7]
  have ht8 : (trMulSym A4 A4 : ℝ) = evSum 8 := by
    rw [trMulSym_eq A4 A4 hsymA4, hA4, ← pow_add, trace_pow_adjMatrix_fin7]
  have ht0 : (7 : ℝ) = evSum 0 := by simp [evSum]
  have ht1 : (0 : ℝ) = evSum 1 := by
    dsimp [evSum]
    simp_rw [pow_one]
    exact (SimpleGraph.sum_adjEigenvalues_eq_zero (graphOfMask mask)ᶜ).symm
  change (checkMaskVal mask : ℝ) =
    ∑ p : Fin 9, (aIntBump.getD p.1 0 : ℝ) * 6 ^ (8 - p.1) * evSum p.1
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_succ, aIntBump, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, add_zero]
  norm_num only
  rw [← ht0, ← ht1, ← ht2, ← ht3, ← ht4, ← ht5, ← ht6, ← ht7, ← ht8]
  dsimp [checkMaskVal, A, A2, A3, A4]
  push_cast
  ring

private lemma abs_adjEigenvalues_compl_le_six (mask : ℕ) (i : Fin (Fintype.card (Fin 7))) :
    |(graphOfMask mask)ᶜ.adjEigenvalues i| ≤ 6 := by
  have h1 : |(graphOfMask mask)ᶜ.adjEigenvalues i| ≤ (graphOfMask mask)ᶜ.spectralRadius :=
    (graphOfMask mask)ᶜ.abs_adjEigenvalues_le_spectralRadius i
  have h2 : (graphOfMask mask)ᶜ.spectralRadius = (graphOfMask mask)ᶜ.adjSpectralRadius :=
    (graphOfMask mask)ᶜ.spectralRadius_eq_adjSpectralRadius
  have h3 : (graphOfMask mask)ᶜ.adjSpectralRadius ≤ ((Fintype.card (Fin 7) : ℝ) - 1) :=
    adjSpectralRadius_le_card_sub_one (graphOfMask mask)ᶜ
  have hcard : ((Fintype.card (Fin 7) : ℝ) - 1) = 6 := by norm_num
  exact h1.trans (h2 ▸ h3.trans_eq hcard)

private lemma energy_lt_twelve_of_bound (mask : ℕ) (v : ℤ)
    (hv_lt : v < 20155392000000)
    (hv_eq : (v : ℝ) =
      ∑ p : Fin 9, (aIntBump.getD p.1 0 : ℝ) * 6 ^ (8 - p.1) *
        ∑ i : Fin (Fintype.card (Fin 7)), ((graphOfMask mask)ᶜ.adjEigenvalues i) ^ p.1) :
    (graphOfMask mask)ᶜ.energy < 12 := by
  have hchk_r : (v : ℝ) < (1000000 : ℝ) * 6 ^ 8 * 12 := by
    have h1 : (v : ℝ) < ((20155392000000 : ℤ) : ℝ) := Int.cast_lt.mpr hv_lt
    have h2 : ((20155392000000 : ℤ) : ℝ) = (1000000 : ℝ) * 6 ^ 8 * 12 := by norm_num
    exact h1.trans_eq h2
  have hpoly_sum :
      (1000000 : ℝ) * 6 ^ 8 * (graphOfMask mask)ᶜ.energy ≤
        ∑ p : Fin 9, (aIntBump.getD p.1 0 : ℝ) * 6 ^ (8 - p.1) *
          ∑ i : Fin (Fintype.card (Fin 7)), (graphOfMask mask)ᶜ.adjEigenvalues i ^ p.1 := by
    rw [SimpleGraph.energy_def, Finset.mul_sum]
    calc ∑ i : Fin (Fintype.card (Fin 7)),
            (1000000 : ℝ) * 6 ^ 8 * |(graphOfMask mask)ᶜ.adjEigenvalues i|
        ≤ ∑ i : Fin (Fintype.card (Fin 7)), ∑ p : Fin 9,
            (aIntBump.getD p.1 0 : ℝ) * 6 ^ (8 - p.1) *
              (graphOfMask mask)ᶜ.adjEigenvalues i ^ p.1 :=
          Finset.sum_le_sum fun i _ ↦
            abs_mul_six_pow_eight_le_poly (abs_adjEigenvalues_compl_le_six mask i)
      _ = ∑ p : Fin 9, ∑ i : Fin (Fintype.card (Fin 7)),
            (aIntBump.getD p.1 0 : ℝ) * 6 ^ (8 - p.1) *
              (graphOfMask mask)ᶜ.adjEigenvalues i ^ p.1 :=
          Finset.sum_comm
      _ = ∑ p : Fin 9, (aIntBump.getD p.1 0 : ℝ) * 6 ^ (8 - p.1) *
            ∑ i : Fin (Fintype.card (Fin 7)), (graphOfMask mask)ᶜ.adjEigenvalues i ^ p.1 :=
          Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
  have hpoly_le : (1000000 : ℝ) * 6 ^ 8 * (graphOfMask mask)ᶜ.energy ≤ (v : ℝ) :=
    hpoly_sum.trans_eq hv_eq.symm
  have hpos : (0 : ℝ) < 1000000 * 6 ^ 8 := by norm_num
  have hmul : (1000000 : ℝ) * 6 ^ 8 * (graphOfMask mask)ᶜ.energy <
      (1000000 : ℝ) * 6 ^ 8 * 12 := lt_of_le_of_lt hpoly_le hchk_r
  exact lt_of_mul_lt_mul_left hmul hpos.le

/-- Every complement `(graphOfMask mask)ᶜ` of a canonical 7-vertex graph with `3 ≤ ec ≤ 8` edges
other than `complFourEdgesSpecialMask` has graph energy strictly less than `12`. -/
theorem energy_compl_graphOfMask_lt_twelve {ec mask : ℕ}
    (hec3 : 3 ≤ ec) (hec8 : ec ≤ 8) (hmem : mask ∈ canonMasks ec)
    (hne : mask ≠ complFourEdgesSpecialMask) :
    (graphOfMask mask)ᶜ.energy < 12 :=
  energy_lt_twelve_of_bound mask (checkMaskVal mask)
    (lt_of_intLtBool (checkMask_of_mem_canonMasks hec3 hec8 hmem hne))
    (checkMaskVal_eq_sum_eigenvalues mask)

end TraceCert7

end Papers.arxiv_2306_06860
