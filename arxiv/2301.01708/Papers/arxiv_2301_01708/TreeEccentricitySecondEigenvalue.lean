module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iswar Mahato, M. Rajesh Kannan, "Extremal
   problems for the eccentricity matrices of complements of trees", arXiv:2301.01708 (v1),
   https://arxiv.org/abs/2301.01708. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01708.TreeEccentricityEndpoint

import PaperLib.Combinatorics.DistanceSpectrum.Barbell
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Minimum Second Largest $\mathcal{E}$-Eigenvalue of Trees (Theorem 2.7)

This module formalizes Theorem 2.7 (Section 2, `24-12-22.tex`, lines 229–233) of Iswar Mahato and
M. Rajesh Kannan, *Extremal problems for the eccentricity matrices of complements of trees*
(`arXiv:2301.01708v1`), under standard Lean axioms:

- Strict increasing ordering `eccSecondEigenvalue_treeT3_strictMono` for $T_{n,3}^{a,b}$ along
  $0 \le a \le \lfloor (n - 4) / 2 \rfloor$, and strict bound
  `eccSecondEigenvalue_treeT3_zero_lt_sqrt_two` ($\xi_2(T_{n,3}^{0, n - 4}) < \sqrt{2}$).
- Cauchy interlacing on the $4 \times 4$ principal submatrix $\{v_0, v_1, v_{d-1}, v_d\}$ for any
  tree of diameter $d \ge 4$ giving `sqrt_two_lt_eccSecondEigenvalue_of_four_le_diam`
  ($\sqrt{2} < \xi_2(T)$).
- Global sharp bound `eccSecondEigenvalue_ge_of_not_iso_starGraph` and equality characterization
  `eccSecondEigenvalue_eq_iff_iso_treeT3_zero` for every finite tree on $n \ge 4$ vertices not
  isomorphic to $K_{1, n - 1}$.

## Main declarations

- `eccSecondEigenvalue_treeT3_strictMono`
- `eccSecondEigenvalue_treeT3_zero_lt_sqrt_two`
- `sqrt_two_lt_eccSecondEigenvalue_of_four_le_diam`
- `eccSecondEigenvalue_ge_of_not_iso_starGraph`
- `eccSecondEigenvalue_eq_iff_iso_treeT3_zero`
- `eccSecondEigenvalue_ge_treeT3_zero_of_three_le_diam`
- `eccSecondEigenvalue_eq_treeT3_zero_iff_of_three_le_diam`
- Active witnesses: `pathGraph_four_eccSecondEigenvalue_witness`,
  `pathGraph_five_eccSecondEigenvalue_strict_witness`,
  `not_eccSecondEigenvalue_ge_canonicalStarGraph_three`.

## Source correspondence

- Section 2, Theorem 2.7 (`24-12-22.tex`, lines 229–233):
  `eccSecondEigenvalue_ge_of_not_iso_starGraph`, `eccSecondEigenvalue_eq_iff_iso_treeT3_zero`.

## Formalization notes

None in the scope of this module.
-/

public section

open SimpleGraph Polynomial
open scoped Finset Matrix

namespace Papers.arxiv_2301_01708

/-! ### 1. Minimum Second Largest $\mathcal{E}$-Eigenvalue (Theorem 2.7) -/

section MinEccSecondEigenvalue

private lemma treeT3EccPosRoot2_sq_eq (a b : ℕ) :
    let p : ℝ := (a + 1 : ℝ) * (b + 1 : ℝ)
    let m : ℝ := (a + b + 2 : ℝ)
    let D : ℝ := Real.sqrt ((9 * p + 4 * m) ^ 2 - 64 * p)
    treeT3EccPosRoot2 a b ^ 2 = 32 * p / (9 * p + 4 * m + D) := by
  intro p m D
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hp_ge1 : 1 ≤ p := by dsimp [p]; nlinarith
  have hm_ge2 : 2 ≤ m := by dsimp [m]; linarith
  have hdisc : 0 < (9 * p + 4 * m) ^ 2 - 64 * p := by nlinarith
  have hD_sq : D ^ 2 = (9 * p + 4 * m) ^ 2 - 64 * p := Real.sq_sqrt hdisc.le
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hden : 0 < 9 * p + 4 * m + D := by positivity
  have hlt : D < 9 * p + 4 * m := (Real.sqrt_lt' (by positivity)).mpr (by nlinarith)
  have hrad : 0 ≤ ((9 * p + 4 * m) - D) / 2 := by linarith
  rw [treeT3EccPosRoot2_def]
  have hmul9 : (9 * (a + 1 : ℝ) * (b + 1 : ℝ)) = 9 * p := mul_assoc _ _ _
  have hmul64 : (64 * (a + 1 : ℝ) * (b + 1 : ℝ)) = 64 * p := mul_assoc _ _ _
  rw [hmul9, hmul64]
  change Real.sqrt (((9 * p + 4 * m) - D) / 2) ^ 2 = _
  rw [Real.sq_sqrt hrad]
  refine (div_eq_div_iff two_ne_zero hden.ne').mpr ?_
  calc (9 * p + 4 * m - D) * (9 * p + 4 * m + D)
      = (9 * p + 4 * m) ^ 2 - D ^ 2 := by ring
    _ = (9 * p + 4 * m) ^ 2 - ((9 * p + 4 * m) ^ 2 - 64 * p) := by rw [hD_sq]
    _ = 32 * p * 2 := by ring

/-- **Strict increasing ordering of $\xi_2(T_{n,3}^{a,b})$ along $0 \le a \le
\lfloor (n - 4) / 2 \rfloor$**: if `a₁ + b₁ = n - 4`, `a₂ + b₂ = n - 4`, `a₁ ≤ b₁`, `a₂ ≤ b₂`,
and `a₁ < a₂`, then `eccSecondEigenvalue (treeT3 a₁ b₁) < eccSecondEigenvalue (treeT3 a₂ b₂)`. -/
theorem eccSecondEigenvalue_treeT3_strictMono {n a₁ b₁ a₂ b₂ : ℕ}
    (hab₁ : a₁ + b₁ = n - 4) (hab₂ : a₂ + b₂ = n - 4)
    (hle₂ : a₂ ≤ b₂) (hlt : a₁ < a₂) :
    eccSecondEigenvalue (treeT3 a₁ b₁) < eccSecondEigenvalue (treeT3 a₂ b₂) := by
  rw [eccSecondEigenvalue_treeT3, eccSecondEigenvalue_treeT3]
  have hp1_pos : (0 : ℝ) < (a₁ + 1 : ℝ) * (b₁ + 1 : ℝ) := by positivity
  have hp2_pos : (0 : ℝ) < (a₂ + 1 : ℝ) * (b₂ + 1 : ℝ) := by positivity
  have hp_lt : (a₁ + 1 : ℝ) * (b₁ + 1 : ℝ) < (a₂ + 1 : ℝ) * (b₂ + 1 : ℝ) := by
    have hnat : (a₁ + 1) * (b₁ + 1) < (a₂ + 1) * (b₂ + 1) := by
      have hsum : a₁ + b₁ = a₂ + b₂ := hab₁.trans hab₂.symm
      nlinarith
    exact_mod_cast hnat
  have hsum_eq : (a₁ + b₁ + 2 : ℝ) = (a₂ + b₂ + 2 : ℝ) := by
    exact_mod_cast congrArg (· + 2) (hab₁.trans hab₂.symm)
  let p₁ : ℝ := (a₁ + 1 : ℝ) * (b₁ + 1 : ℝ)
  let p₂ : ℝ := (a₂ + 1 : ℝ) * (b₂ + 1 : ℝ)
  let m : ℝ := (a₁ + b₁ + 2 : ℝ)
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have ha₁_nn : (0 : ℝ) ≤ a₁ := Nat.cast_nonneg a₁
  have hb₁_nn : (0 : ℝ) ≤ b₁ := Nat.cast_nonneg b₁
  have ha₂_nn : (0 : ℝ) ≤ a₂ := Nat.cast_nonneg a₂
  have hb₂_nn : (0 : ℝ) ≤ b₂ := Nat.cast_nonneg b₂
  have hm_ge2 : 2 ≤ m := by dsimp [m]; linarith
  have hp1_ge1 : 1 ≤ p₁ := by dsimp [p₁]; nlinarith
  have hp2_ge1 : 1 ≤ p₂ := by dsimp [p₂]; nlinarith
  have hdisc1 : 0 < (9 * p₁ + 4 * m) ^ 2 - 64 * p₁ := by nlinarith
  have hdisc2 : 0 < (9 * p₂ + 4 * m) ^ 2 - 64 * p₂ := by nlinarith
  let D₁ : ℝ := Real.sqrt ((9 * p₁ + 4 * m) ^ 2 - 64 * p₁)
  let D₂ : ℝ := Real.sqrt ((9 * p₂ + 4 * m) ^ 2 - 64 * p₂)
  have hD₁_pos : 0 < D₁ := Real.sqrt_pos.mpr hdisc1
  have hD₂_pos : 0 < D₂ := Real.sqrt_pos.mpr hdisc2
  have hD₁_sq : D₁ ^ 2 = (9 * p₁ + 4 * m) ^ 2 - 64 * p₁ := Real.sq_sqrt hdisc1.le
  have hD₂_sq : D₂ ^ 2 = (9 * p₂ + 4 * m) ^ 2 - 64 * p₂ := Real.sq_sqrt hdisc2.le
  have hinv_lt : (9 + 4 * m / p₂ + D₂ / p₂) < (9 + 4 * m / p₁ + D₁ / p₁) := by
    have h1 : 4 * m / p₂ < 4 * m / p₁ := div_lt_div_of_pos_left (by positivity) hp1_pos hp_lt
    have hsq : (D₂ / p₂) ^ 2 < (D₁ / p₁) ^ 2 := by
      have hsub1 : (D₁ / p₁) ^ 2 = (9 + 4 * m / p₁) ^ 2 - 64 / p₁ := by
        rw [div_pow, hD₁_sq]; field_simp
      have hsub2 : (D₂ / p₂) ^ 2 = (9 + 4 * m / p₂) ^ 2 - 64 / p₂ := by
        rw [div_pow, hD₂_sq]; field_simp
      rw [hsub1, hsub2]
      have hdiff : 0 < 1 / p₁ - 1 / p₂ := by
        rw [sub_pos, one_div_lt_one_div hp2_pos hp1_pos]; exact hp_lt
      have h72 : 0 < (72 * m - 64) * (1 / p₁ - 1 / p₂) := mul_pos (by linarith) hdiff
      have h_sq_diff : 16 * m ^ 2 / p₂ ^ 2 < 16 * m ^ 2 / p₁ ^ 2 := by
        have hlt2 : p₁ ^ 2 < p₂ ^ 2 := by nlinarith
        exact div_lt_div_of_pos_left (by positivity) (sq_pos_of_pos hp1_pos) hlt2
      have hexp1 : (9 + 4 * m / p₁) ^ 2 - 64 / p₁ =
          81 + (72 * m - 64) * (1 / p₁) + 16 * m ^ 2 / p₁ ^ 2 := by
        field_simp; ring
      have hexp2 : (9 + 4 * m / p₂) ^ 2 - 64 / p₂ =
          81 + (72 * m - 64) * (1 / p₂) + 16 * m ^ 2 / p₂ ^ 2 := by
        field_simp; ring
      rw [hexp1, hexp2]
      have hlin : (72 * m - 64) * (1 / p₂) < (72 * m - 64) * (1 / p₁) :=
        mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt hp1_pos hp_lt) (by linarith)
      linarith
    have hD_lt : D₂ / p₂ < D₁ / p₁ := by
      have hdiff_mul : 0 < (D₁ / p₁ - D₂ / p₂) * (D₁ / p₁ + D₂ / p₂) := by
        have : (D₁ / p₁ - D₂ / p₂) * (D₁ / p₁ + D₂ / p₂) = (D₁ / p₁) ^ 2 - (D₂ / p₂) ^ 2 := by
          ring
        rw [this]
        exact sub_pos.mpr hsq
      have hsum_pos : 0 < D₁ / p₁ + D₂ / p₂ :=
        add_pos (div_pos hD₁_pos hp1_pos) (div_pos hD₂_pos hp2_pos)
      exact sub_pos.mp (pos_of_mul_pos_left hdiff_mul hsum_pos.le)
    exact add_lt_add (add_lt_add_right h1 9) hD_lt
  have hr1_eq : treeT3EccPosRoot2 a₁ b₁ ^ 2 = 32 * p₁ / (9 * p₁ + 4 * m + D₁) :=
    treeT3EccPosRoot2_sq_eq a₁ b₁
  have hr2_eq : treeT3EccPosRoot2 a₂ b₂ ^ 2 = 32 * p₂ / (9 * p₂ + 4 * m + D₂) := by
    have h := treeT3EccPosRoot2_sq_eq a₂ b₂
    dsimp only at h
    have hm' : (a₂ + b₂ + 2 : ℝ) = m := hsum_eq.symm
    change treeT3EccPosRoot2 a₂ b₂ ^ 2 =
        32 * p₂ / (9 * p₂ + 4 * (a₂ + b₂ + 2 : ℝ) +
          Real.sqrt ((9 * p₂ + 4 * (a₂ + b₂ + 2 : ℝ)) ^ 2 - 64 * p₂)) at h
    rw [hm'] at h
    exact h
  have hsq_lt : treeT3EccPosRoot2 a₁ b₁ ^ 2 < treeT3EccPosRoot2 a₂ b₂ ^ 2 := by
    rw [hr1_eq, hr2_eq]
    have he1 : 32 * p₁ / (9 * p₁ + 4 * m + D₁) = 32 / (9 + 4 * m / p₁ + D₁ / p₁) := by
      field_simp
    have he2 : 32 * p₂ / (9 * p₂ + 4 * m + D₂) = 32 / (9 + 4 * m / p₂ + D₂ / p₂) := by
      field_simp
    rw [he1, he2]
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) hinv_lt
  have h2_nn := (treeT3EccPosRoot2_pos a₂ b₂).le
  exact lt_of_pow_lt_pow_left₀ 2 h2_nn hsq_lt

/-- For every `4 ≤ n`, `eccSecondEigenvalue (treeT3 0 (n - 4)) < √2` (in fact `< 4 / √13`). -/
theorem eccSecondEigenvalue_treeT3_zero_lt_sqrt_two {n : ℕ} (hn : 4 ≤ n) :
    eccSecondEigenvalue (treeT3 0 (n - 4)) < Real.sqrt 2 := by
  rw [eccSecondEigenvalue_treeT3_zero hn]
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hdisc_nn : 0 ≤ 169 * (n : ℝ) ^ 2 - 974 * (n : ℝ) + 1417 := by
    have hid : 169 * (n : ℝ) ^ 2 - 974 * (n : ℝ) + 1417 =
        (13 * (n : ℝ) - 35) ^ 2 - 64 * ((n : ℝ) - 3) := by ring
    nlinarith
  have hlt_num :
      13 * (n : ℝ) - 35 - Real.sqrt (169 * (n : ℝ) ^ 2 - 974 * (n : ℝ) + 1417) < 4 := by
    have hsq_lt : (13 * (n : ℝ) - 39) ^ 2 < 169 * (n : ℝ) ^ 2 - 974 * (n : ℝ) + 1417 := by
      nlinarith
    have hlt_sqrt :
        13 * (n : ℝ) - 39 < Real.sqrt (169 * (n : ℝ) ^ 2 - 974 * (n : ℝ) + 1417) := by
      rcases lt_or_ge (13 * (n : ℝ) - 39) 0 with hneg | hnn
      · exact hneg.trans_le (Real.sqrt_nonneg _)
      · exact (Real.lt_sqrt hnn).mpr hsq_lt
    linarith
  refine Real.sqrt_lt_sqrt ?_ (by linarith)
  have hsub : Real.sqrt (169 * (n : ℝ) ^ 2 - 974 * (n : ℝ) + 1417) ≤ 13 * (n : ℝ) - 35 := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  linarith

private lemma submatrix_four_eccMatrix_of_four_le_diam {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : 4 ≤ T.diam) :
    ∃ (f : Fin 4 ↪ V),
      (eccMatrix T).submatrix f f =
        !![(0 : ℝ), 0, (T.diam : ℝ) - 1, (T.diam : ℝ);
           0, 0, 0, (T.diam : ℝ) - 1;
           (T.diam : ℝ) - 1, 0, 0, 0;
           (T.diam : ℝ), (T.diam : ℝ) - 1, 0, 0] := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨v₀, vd, hdiam⟩ := T.exists_dist_eq_diam
  let p : T.Walk v₀ vd := hT.uniquePath v₀ vd
  have hp_len : p.length = T.diam := (hT.uniquePath_length_eq_dist v₀ vd).trans hdiam
  have hp_dist : p.length = T.dist v₀ vd := hT.uniquePath_length_eq_dist v₀ vd
  let d : ℕ := T.diam
  let idx : Fin 4 → ℕ := ![0, 1, d - 1, d]
  have hidx_le : ∀ i : Fin 4, idx i ≤ p.length := fun i ↦ by
    fin_cases i <;> simp [idx, hp_len, d]; omega
  have hidx_inj : Function.Injective idx := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [idx] at hij <;> first | rfl | omega
  let g : Fin 4 → V := fun i ↦ p.getVert (idx i)
  have hg_inj : Function.Injective g := by
    intro i j hij
    have hdist0 : T.dist (p.getVert (idx i)) (p.getVert (idx j)) = 0 := by
      change T.dist (g i) (g j) = 0; rw [hij, SimpleGraph.dist_self]
    rw [dist_getVert_eq_natAbs_sub hp_dist (hidx_le i) (hidx_le j)] at hdist0
    have hidx_eq : idx i = idx j := by omega
    exact hidx_inj hidx_eq
  let f : Fin 4 ↪ V := ⟨g, hg_inj⟩
  refine ⟨f, ?_⟩
  have hv0 : g 0 = v₀ := by simp [g, idx, p]
  have hvd : g 3 = vd := by
    have : idx 3 = p.length := by simp [idx, hp_len, d]
    simp [g, this, p]
  have hd_pos : 1 ≤ T.diam := by omega
  have hg_dist : ∀ i j : Fin 4,
      T.dist (g i) (g j) = ((idx i : ℤ) - (idx j : ℤ)).natAbs := fun i j ↦
    dist_getVert_eq_natAbs_sub hp_dist (hidx_le i) (hidx_le j)
  have hecc : ∀ i : Fin 4, T.eccent (g i) = ((if i = 0 ∨ i = 3 then d else d - 1 : ℕ) : ℕ∞) := by
    intro i
    rw [isTree_eccent_eq_max_dist_endpoints hT hdiam (g i), ← hv0, ← hvd,
      hg_dist i 0, hg_dist i 3]
    fin_cases i
    · have h00' : (↑(idx 0) - ↑(idx 0) : ℤ).natAbs = 0 := by simp [idx]
      have h03' : (↑(idx 0) - ↑(idx 3) : ℤ).natAbs = d := by simp [idx]
      change ((max ((↑(idx 0) - ↑(idx 0) : ℤ).natAbs)
        ((↑(idx 0) - ↑(idx 3) : ℤ).natAbs) : ℕ) : ℕ∞) = _
      rw [h00', h03']
      simp
    · have h10' : (↑(idx 1) - ↑(idx 0) : ℤ).natAbs = 1 := by simp [idx]
      have h13' : (↑(idx 1) - ↑(idx 3) : ℤ).natAbs = d - 1 := by simp [idx]; omega
      change ((max ((↑(idx 1) - ↑(idx 0) : ℤ).natAbs)
        ((↑(idx 1) - ↑(idx 3) : ℤ).natAbs) : ℕ) : ℕ∞) = _
      rw [h10', h13', max_eq_right (by omega)]
      simp
    · have h20' : (↑(idx 2) - ↑(idx 0) : ℤ).natAbs = d - 1 := by simp [idx]
      have h23' : (↑(idx 2) - ↑(idx 3) : ℤ).natAbs = 1 := by simp [idx]; omega
      change ((max ((↑(idx 2) - ↑(idx 0) : ℤ).natAbs)
        ((↑(idx 2) - ↑(idx 3) : ℤ).natAbs) : ℕ) : ℕ∞) = _
      rw [h20', h23', max_eq_left (by omega)]
      simp
    · have h30' : (↑(idx 3) - ↑(idx 0) : ℤ).natAbs = d := by simp [idx]
      have h33' : (↑(idx 3) - ↑(idx 3) : ℤ).natAbs = 0 := by simp [idx]
      change ((max ((↑(idx 3) - ↑(idx 0) : ℤ).natAbs)
        ((↑(idx 3) - ↑(idx 3) : ℤ).natAbs) : ℕ) : ℕ∞) = _
      rw [h30', h33']
      simp
  have h00 : eccMatrix T (f 0) (f 0) = 0 := by simp [eccMatrix_apply]
  have h11 : eccMatrix T (f 1) (f 1) = 0 := by simp [eccMatrix_apply]
  have h22 : eccMatrix T (f 2) (f 2) = 0 := by simp [eccMatrix_apply]
  have h33 : eccMatrix T (f 3) (f 3) = 0 := by simp [eccMatrix_apply]
  have h01 : eccMatrix T (f 0) (f 1) = 0 := by
    have h0 : T.eccent (f 0) = (d : ℕ∞) := hecc 0
    have h1 : T.eccent (f 1) = ((d - 1 : ℕ) : ℕ∞) := hecc 1
    have hd01 : T.dist (f 0) (f 1) = 1 := by
      change T.dist (g 0) (g 1) = 1; rw [hg_dist]; simp [idx]
    have hed01 : T.edist (f 0) (f 1) = (1 : ℕ∞) := by
      rw [← (hT.connected (f 0) (f 1)).coe_dist_eq_edist, hd01]; rfl
    rw [eccMatrix_apply_of_connected hT.connected, hed01, h0, h1, ite_eq_right_iff]
    intro heq
    have hmin : (1 : ℕ∞) = ((min d (d - 1) : ℕ) : ℕ∞) := by
      simpa [Nat.cast_min] using heq
    have hmin_nat : 1 = min d (d - 1) := Nat.cast_injective hmin
    omega
  have h23 : eccMatrix T (f 2) (f 3) = 0 := by
    have h2 : T.eccent (f 2) = ((d - 1 : ℕ) : ℕ∞) := hecc 2
    have h3 : T.eccent (f 3) = (d : ℕ∞) := hecc 3
    have hd23 : T.dist (f 2) (f 3) = 1 := by
      change T.dist (g 2) (g 3) = 1; rw [hg_dist]; simp [idx]; omega
    have hed23 : T.edist (f 2) (f 3) = (1 : ℕ∞) := by
      rw [← (hT.connected (f 2) (f 3)).coe_dist_eq_edist, hd23]; rfl
    rw [eccMatrix_apply_of_connected hT.connected, hed23, h2, h3, ite_eq_right_iff]
    intro heq
    have hmin : (1 : ℕ∞) = ((min (d - 1) d : ℕ) : ℕ∞) := by
      simpa [Nat.cast_min] using heq
    have hmin_nat : 1 = min (d - 1) d := Nat.cast_injective hmin
    omega
  have h12 : eccMatrix T (f 1) (f 2) = 0 := by
    have h1 : T.eccent (f 1) = ((d - 1 : ℕ) : ℕ∞) := hecc 1
    have h2 : T.eccent (f 2) = ((d - 1 : ℕ) : ℕ∞) := hecc 2
    have hd12 : T.dist (f 1) (f 2) = d - 2 := by
      change T.dist (g 1) (g 2) = d - 2; rw [hg_dist]; simp [idx]; omega
    have hed12 : T.edist (f 1) (f 2) = ((d - 2 : ℕ) : ℕ∞) := by
      rw [← (hT.connected (f 1) (f 2)).coe_dist_eq_edist, hd12]
    rw [eccMatrix_apply_of_connected hT.connected, hed12, h1, h2, min_self, ite_eq_right_iff]
    intro heq
    have heq_nat : d - 2 = d - 1 := Nat.cast_injective heq
    omega
  have h02 : eccMatrix T (f 0) (f 2) = (T.diam : ℝ) - 1 := by
    change eccMatrix T (g 0) (g 2) = _
    have hle2 : T.dist (g 2) vd ≤ T.dist (g 2) v₀ := by
      rw [← hv0, ← hvd, hg_dist 2 3, hg_dist 2 0]; simp [idx]; omega
    rw [hv0, eccMatrix_diam_endpoint_left hT hdiam hd_pos hle2, ← hv0, hg_dist 2 0]
    have h20 : (((idx 2 : ℤ) - (idx 0 : ℤ)).natAbs) = d - 1 := by simp [idx]
    rw [h20, Nat.cast_sub hd_pos, Nat.cast_one]
  have h03 : eccMatrix T (f 0) (f 3) = (T.diam : ℝ) := by
    change eccMatrix T (g 0) (g 3) = _
    have hle3 : T.dist (g 3) vd ≤ T.dist (g 3) v₀ := by
      rw [← hv0, ← hvd, hg_dist 3 3, hg_dist 3 0]; simp [idx]
    rw [hv0, eccMatrix_diam_endpoint_left hT hdiam hd_pos hle3, ← hv0, hg_dist 3 0]
    have h30 : (((idx 3 : ℤ) - (idx 0 : ℤ)).natAbs) = d := by simp [idx]
    rw [h30]
  have h13 : eccMatrix T (f 1) (f 3) = (T.diam : ℝ) - 1 := by
    change eccMatrix T (g 1) (g 3) = _
    have hle1 : T.dist (g 1) v₀ ≤ T.dist (g 1) vd := by
      rw [← hv0, ← hvd, hg_dist 1 0, hg_dist 1 3]; simp [idx]; omega
    have hsym13 : eccMatrix T (g 1) (g 3) = eccMatrix T (g 3) (g 1) :=
      ((isSymm_eccMatrix T).apply (g 1) (g 3)).symm
    rw [hsym13, hvd, eccMatrix_diam_endpoint_right hT hdiam hd_pos hle1, ← hvd, hg_dist 1 3]
    have h13_nat : (((idx 1 : ℤ) - (idx 3 : ℤ)).natAbs) = d - 1 := by simp [idx]; omega
    rw [h13_nat, Nat.cast_sub hd_pos, Nat.cast_one]
  have h10 : eccMatrix T (f 1) (f 0) = 0 := ((isSymm_eccMatrix T).apply _ _).trans h01
  have h20 : eccMatrix T (f 2) (f 0) = (T.diam : ℝ) - 1 :=
    ((isSymm_eccMatrix T).apply _ _).trans h02
  have h21 : eccMatrix T (f 2) (f 1) = 0 := ((isSymm_eccMatrix T).apply _ _).trans h12
  have h30 : eccMatrix T (f 3) (f 0) = (T.diam : ℝ) := ((isSymm_eccMatrix T).apply _ _).trans h03
  have h31 : eccMatrix T (f 3) (f 1) = (T.diam : ℝ) - 1 :=
    ((isSymm_eccMatrix T).apply _ _).trans h13
  have h32 : eccMatrix T (f 3) (f 2) = 0 := ((isSymm_eccMatrix T).apply _ _).trans h23
  ext i j
  rw [Matrix.submatrix_apply]
  fin_cases i <;> fin_cases j <;> dsimp
  all_goals first
    | exact h00 | exact h01 | exact h02 | exact h03
    | exact h10 | exact h11 | exact h12 | exact h13
    | exact h20 | exact h21 | exact h22 | exact h23
    | exact h30 | exact h31 | exact h32 | exact h33

private lemma fin_four_submatrix_second_eigenvalue_gt_sqrt_two {d : ℕ} (hd : 4 ≤ d) :
    let M : Matrix (Fin 4) (Fin 4) ℝ :=
      !![(0 : ℝ), 0, (d : ℝ) - 1, (d : ℝ);
         0, 0, 0, (d : ℝ) - 1;
         (d : ℝ) - 1, 0, 0, 0;
         (d : ℝ), (d : ℝ) - 1, 0, 0]
    ∃ hM : M.IsHermitian, Real.sqrt 2 < hM.eigenvalues₀ ⟨1, by decide⟩ := by
  intro M
  have hM_symm : M.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hM : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM_symm
  refine ⟨hM, ?_⟩
  let B : ℝ := 3 * (d : ℝ) ^ 2 - 4 * (d : ℝ) + 2
  let Cval : ℝ := ((d : ℝ) - 1) ^ 4
  have hd_real : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hdisc_pos : 0 < B ^ 2 - 4 * Cval := by
    dsimp [B, Cval]
    have hid : (3 * (d : ℝ) ^ 2 - 4 * (d : ℝ) + 2) ^ 2 - 4 * ((d : ℝ) - 1) ^ 4 =
        5 * (d : ℝ) ^ 4 - 8 * (d : ℝ) ^ 3 + 4 * (d : ℝ) ^ 2 := by ring
    rw [hid]
    nlinarith [sq_nonneg ((d : ℝ) - 1)]
  let D : ℝ := Real.sqrt (B ^ 2 - 4 * Cval)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hdisc_pos
  have hD_sq : D ^ 2 = B ^ 2 - 4 * Cval := Real.sq_sqrt hdisc_pos.le
  have hy2_gt : 2 < (B - D) / 2 := by
    have h4C : 4 - 2 * B + Cval > 0 := by
      dsimp [B, Cval]
      have hk : 0 ≤ (d : ℝ) - 4 := by linarith
      have hid : 4 - 2 * (3 * (d : ℝ) ^ 2 - 4 * (d : ℝ) + 2) + ((d : ℝ) - 1) ^ 4 =
          ((d : ℝ) - 4) ^ 4 + 12 * ((d : ℝ) - 4) ^ 3 + 48 * ((d : ℝ) - 4) ^ 2 +
            68 * ((d : ℝ) - 4) + 17 := by ring
      rw [hid]; positivity
    have hB_gt : 4 < B := by dsimp [B]; nlinarith
    have hlt_sq : D ^ 2 < (B - 4) ^ 2 := by rw [hD_sq]; linarith
    have hlt : D < B - 4 := (Real.sqrt_lt' (by linarith)).mpr (by rw [← hD_sq]; exact hlt_sq)
    linarith
  let r₁ : ℝ := Real.sqrt ((B + D) / 2)
  let r₂ : ℝ := Real.sqrt ((B - D) / 2)
  have hr2_gt : Real.sqrt 2 < r₂ := Real.sqrt_lt_sqrt (by norm_num) hy2_gt
  have hr2_pos : 0 < r₂ := (Real.sqrt_pos.mpr (by norm_num)).trans hr2_gt
  have hr2_lt_r1 : r₂ < r₁ := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hchar : M.charpoly = (X - C r₁) * (X + C r₁) * (X - C r₂) * (X + C r₂) := by
    have hdet : M.charpoly = X ^ 4 - C B * X ^ 2 + C Cval := by
      rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Fin.isValue, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one,
        Fin.val_two, Fin.succAbove_zero]
      have h00 : M.charmatrix 0 0 = X := by simp [Matrix.charmatrix_apply_eq, M]
      have h01 : M.charmatrix 0 1 = 0 := by
        rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [M]
      have h02 : M.charmatrix 0 2 = -C ((d : ℝ) - 1) := by
        rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [M]
      have h03 : M.charmatrix 0 3 = -C (d : ℝ) := by
        rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [M]
      rw [h00, h01, h02, h03]
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.isValue,
        Fin.castSucc_lt_iff_succ_le]
      norm_num [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, M]
      have hB_C : C B = 3 * (C (d : ℝ)) ^ 2 - 4 * C (d : ℝ) + 2 := by
        dsimp [B]; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      have hC_C : C Cval = (C (d : ℝ) - 1) ^ 4 := by
        dsimp [Cval]; simp only [map_sub, map_pow, map_one]
      rw [hB_C, hC_C]
      have hid_poly :
          X * (X * X * X - (1 - C (d : ℝ)) * X * (1 - C (d : ℝ))) +
            (1 - C (d : ℝ)) * (-(X * (1 - C (d : ℝ)) * X) +
              (1 - C (d : ℝ)) * (1 - C (d : ℝ)) * (1 - C (d : ℝ))) +
            -(C (d : ℝ) * (X * X * C (d : ℝ))) =
            X ^ 4 - (3 * C (d : ℝ) ^ 2 - 4 * C (d : ℝ) + 2) * X ^ 2 + (C (d : ℝ) - 1) ^ 4 := by
        ring
      have hid_nat : (C (d : ℝ) : ℝ[X]) = ↑(d : ℕ) := rfl
      simpa only [map_natCast, map_ofNat, Nat.cast_ofNat] using hid_poly
    have hr_sum : r₁ ^ 2 + r₂ ^ 2 = B := by
      dsimp [r₁, r₂]
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      ring
    have hr_mul : r₁ ^ 2 * r₂ ^ 2 = Cval := by
      dsimp [r₁, r₂]
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      have hdiff : ((B + D) / 2) * ((B - D) / 2) = (B ^ 2 - D ^ 2) / 4 := by ring
      rw [hdiff, hD_sq]; ring
    have hrhs :
        (X - C r₁) * (X + C r₁) * (X - C r₂) * (X + C r₂) =
          X ^ 4 - C (r₁ ^ 2 + r₂ ^ 2) * X ^ 2 + C (r₁ ^ 2 * r₂ ^ 2) := by
      simp only [map_add, map_mul, map_pow]; ring
    rw [hdet, hrhs, hr_sum, hr_mul]
  have hroots : M.charpoly.roots = {r₁, r₂, -r₂, -r₁} := by
    rw [hchar]
    have h1 : (X - C r₁ : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have h2 : (X + C r₁ : ℝ[X]) ≠ 0 := by
      rw [← sub_neg_eq_add, ← map_neg]; exact Polynomial.X_sub_C_ne_zero _
    have h3 : (X - C r₂ : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have h4 : (X + C r₂ : ℝ[X]) ≠ 0 := by
      rw [← sub_neg_eq_add, ← map_neg]; exact Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
      Polynomial.roots_mul (mul_ne_zero h1 h2),
      Polynomial.roots_X_sub_C,
      show (X + C r₁ : ℝ[X]) = X - C (-r₁) by simp [sub_neg_eq_add],
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      show (X + C r₂ : ℝ[X]) = X - C (-r₂) by simp [sub_neg_eq_add],
      Polynomial.roots_X_sub_C]
    simp only [Multiset.insert_eq_cons]
    ext x
    simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_singleton]
    ring
  classical
  have hcount :
      (Finset.univ.filter fun i : Fin 4 ↦ r₂ ≤ hM.eigenvalues₀ i).card = 2 := by
    have hmap : M.charpoly.roots =
        (Finset.univ : Finset (Fin (Fintype.card (Fin 4)))).val.map hM.eigenvalues₀ := by
      simpa using hM.roots_charpoly_eq_eigenvalues₀
    have hfilt : (M.charpoly.roots.filter (fun x ↦ r₂ ≤ x)).card =
        (Finset.univ.filter fun i : Fin 4 ↦ r₂ ≤ hM.eigenvalues₀ i).card := by
      rw [hmap, Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val]
      congr 1
    rw [← hfilt, hroots]
    have h_r1 : r₂ ≤ r₁ := hr2_lt_r1.le
    have h_nr2 : ¬ (r₂ ≤ -r₂) := by linarith
    have hlt_nr1 : -r₁ < r₂ := by linarith
    simp [Multiset.insert_eq_cons, h_r1, h_nr2, hlt_nr1]
  have h1_mem :
      (⟨1, by decide⟩ : Fin 4) ∈ Finset.univ.filter fun i : Fin 4 ↦ r₂ ≤ hM.eigenvalues₀ i := by
    by_contra hnot
    have hlt_1 : hM.eigenvalues₀ ⟨1, by decide⟩ < r₂ := by
      rw [Finset.mem_filter] at hnot
      push Not at hnot
      exact hnot (Finset.mem_univ _)
    have hsub : (Finset.univ.filter fun i : Fin 4 ↦ r₂ ≤ hM.eigenvalues₀ i) ⊆ {⟨0, by decide⟩} := by
      intro i hi
      by_cases hi0 : i = ⟨0, by decide⟩
      · simp [hi0]
      · have hi_ge1 : 1 ≤ i.1 := by
          have := i.2
          have hne0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          omega
        have hi1 : (⟨1, by decide⟩ : Fin (Fintype.card (Fin 4))) ≤ i := Fin.mk_le_mk.mpr hi_ge1
        have hle : hM.eigenvalues₀ i ≤ hM.eigenvalues₀ ⟨1, by decide⟩ :=
          hM.eigenvalues₀_antitone hi1
        have hi' : r₂ ≤ hM.eigenvalues₀ i := (Finset.mem_filter.mp hi).2
        linarith
    have hcard_le : (Finset.univ.filter fun i : Fin 4 ↦ r₂ ≤ hM.eigenvalues₀ i).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    omega
  have hr2_le : r₂ ≤ hM.eigenvalues₀ ⟨1, by decide⟩ := (Finset.mem_filter.mp h1_mem).2
  exact hr2_gt.trans_le hr2_le

/-- **Strict diameter-$\ge 4$ lower bound for $\xi_2(T)$**: for any finite tree `T` with
`4 ≤ T.diam`, `√2 < eccSecondEigenvalue T`. -/
theorem sqrt_two_lt_eccSecondEigenvalue_of_four_le_diam {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) (hd : 4 ≤ T.diam) :
    Real.sqrt 2 < eccSecondEigenvalue T := by
  obtain ⟨f, hf⟩ := submatrix_four_eccMatrix_of_four_le_diam hT hd
  obtain ⟨hM, hlt⟩ := fin_four_submatrix_second_eigenvalue_gt_sqrt_two hd
  have hH : (eccMatrix T).IsHermitian := isHermitian_eccMatrix T
  have hinter := hH.eigenvalues₀_submatrix_le f ⟨1, by decide⟩
  have hsub_eq :
      (hH.submatrix f).eigenvalues₀ ⟨1, by decide⟩ =
        hM.eigenvalues₀ ⟨1, by decide⟩ := by
    congr 1
  have hfull_eq :
      hH.eigenvalues₀
          (Fin.castLE (Fintype.card_le_of_embedding f) ⟨1, by decide⟩) =
        eccSecondEigenvalue T := by
    have hcard4 : 4 ≤ Fintype.card V := by
      simpa using Fintype.card_le_of_embedding f
    have heq := congrArg hH.eigenvalues₀ (Fin.ext rfl :
      Fin.castLE (Fintype.card_le_of_embedding f) ⟨1, by decide⟩ = ⟨1, by omega⟩)
    rw [heq, eccSecondEigenvalue_def, eccEigenvalues_def]
  rw [hsub_eq, hfull_eq] at hinter
  exact hlt.trans_le hinter

/-- **Minimum second largest $\mathcal{E}$-eigenvalue of non-star trees**: for every finite tree `T`
on `n = Fintype.card V ≥ 4` vertices not isomorphic to `canonicalStarGraph (n - 1)`,
`√((13n - 35 - √(169n^2 - 974n + 1417)) / 2) ≤ eccSecondEigenvalue T`. -/
theorem eccSecondEigenvalue_ge_of_not_iso_starGraph {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V)
    (hnot : ¬ Nonempty (T ≃g canonicalStarGraph (Fintype.card V - 1))) :
    Real.sqrt
        ((13 * (Fintype.card V : ℝ) - 35 -
            Real.sqrt (169 * (Fintype.card V : ℝ) ^ 2 - 974 * (Fintype.card V : ℝ) + 1417)) / 2) ≤
      eccSecondEigenvalue T := by
  rw [← eccSecondEigenvalue_treeT3_zero hV]
  have hd3 : 3 ≤ T.diam :=
    (compl_connected_iff_three_le_diam hT (by omega)).mp
      ((compl_connected_iff_not_iso_starGraph hT (by omega)).mpr hnot)
  rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd_eq | hd_ge
  · obtain ⟨a, b, hle_ab, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd_eq
    rw [eccSecondEigenvalue_iso φ]
    rcases eq_or_ne a 0 with rfl | ha_ne
    · have hb : b = Fintype.card V - 4 := by omega
      subst hb; exact le_rfl
    · exact (eccSecondEigenvalue_treeT3_strictMono (n := Fintype.card V)
        (a₁ := 0) (b₁ := Fintype.card V - 4) (a₂ := a) (b₂ := b)
        (by omega) (by omega) hle_ab (by omega)).le
  · exact ((eccSecondEigenvalue_treeT3_zero_lt_sqrt_two hV).trans
      (sqrt_two_lt_eccSecondEigenvalue_of_four_le_diam hT hd_ge)).le

/-- **Equality characterization for `eccSecondEigenvalue_ge_of_not_iso_starGraph`**:
for every finite tree `T` on `n = Fintype.card V ≥ 4` vertices not isomorphic to
`canonicalStarGraph (n - 1)`, equality holds in `eccSecondEigenvalue_ge_of_not_iso_starGraph` if
and only if `Nonempty (T ≃g treeT3 0 (Fintype.card V - 4))`. -/
theorem eccSecondEigenvalue_eq_iff_iso_treeT3_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V)
    (hnot : ¬ Nonempty (T ≃g canonicalStarGraph (Fintype.card V - 1))) :
    eccSecondEigenvalue T =
        Real.sqrt
          ((13 * (Fintype.card V : ℝ) - 35 -
              Real.sqrt
                (169 * (Fintype.card V : ℝ) ^ 2 - 974 * (Fintype.card V : ℝ) + 1417)) / 2) ↔
      Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)) := by
  rw [← eccSecondEigenvalue_treeT3_zero hV]
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ eccSecondEigenvalue_iso φ⟩
  have hd3 : 3 ≤ T.diam :=
    (compl_connected_iff_three_le_diam hT (by omega)).mp
      ((compl_connected_iff_not_iso_starGraph hT (by omega)).mpr hnot)
  rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd_eq | hd_ge
  · obtain ⟨a, b, hle_ab, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd_eq
    rw [eccSecondEigenvalue_iso φ] at heq
    rcases eq_or_ne a 0 with rfl | ha_ne
    · have hb : b = Fintype.card V - 4 := by omega
      subst hb; exact ⟨φ⟩
    · exfalso
      have hlt := eccSecondEigenvalue_treeT3_strictMono (n := Fintype.card V)
        (a₁ := 0) (b₁ := Fintype.card V - 4) (a₂ := a) (b₂ := b)
        (by omega) (by omega) hle_ab (by omega)
      linarith
  · exfalso
    have hlt := (eccSecondEigenvalue_treeT3_zero_lt_sqrt_two hV).trans
      (sqrt_two_lt_eccSecondEigenvalue_of_four_le_diam hT hd_ge)
    linarith

/-- Diameter-$\ge 3$ formulation of `eccSecondEigenvalue_ge_of_not_iso_starGraph`. -/
theorem eccSecondEigenvalue_ge_treeT3_zero_of_three_le_diam {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V)
    (hd : 3 ≤ T.diam) :
    eccSecondEigenvalue (treeT3 0 (Fintype.card V - 4)) ≤ eccSecondEigenvalue T := by
  rw [eccSecondEigenvalue_treeT3_zero hV]
  exact eccSecondEigenvalue_ge_of_not_iso_starGraph hT hV
    ((compl_connected_iff_not_iso_starGraph hT (by omega)).mp
      ((compl_connected_iff_three_le_diam hT (by omega)).mpr hd))

/-- Diameter-$\ge 3$ equality characterization for
`eccSecondEigenvalue_ge_treeT3_zero_of_three_le_diam`. -/
theorem eccSecondEigenvalue_eq_treeT3_zero_iff_of_three_le_diam {V : Type*} [Fintype V]
    [DecidableEq V] [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V)
    (hd : 3 ≤ T.diam) :
    eccSecondEigenvalue T = eccSecondEigenvalue (treeT3 0 (Fintype.card V - 4)) ↔
      Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)) := by
  rw [eccSecondEigenvalue_treeT3_zero hV]
  exact eccSecondEigenvalue_eq_iff_iso_treeT3_zero hT hV
    ((compl_connected_iff_not_iso_starGraph hT (by omega)).mp
      ((compl_connected_iff_three_le_diam hT (by omega)).mpr hd))

end MinEccSecondEigenvalue

/-! ### 2. Non-Vacuity and Sharpness Witnesses for Minimum Tree $\xi_2(T)$ -/

section SecondEigenvalueWitnesses

private def pathFourIsoTreeT3ZeroZero : pathGraph 4 ≃g treeT3 0 0 where
  toEquiv :=
    { toFun := fun i ↦ .spine i
      invFun
        | .spine i => i
        | .leftLeaf j => Fin.elim0 j
        | .rightLeaf k => Fin.elim0 k
      left_inv := fun _ ↦ rfl
      right_inv
        | .spine _ => rfl
        | .leftLeaf j => Fin.elim0 j
        | .rightLeaf k => Fin.elim0 k }
  map_rel_iff' := by simp

private lemma not_iso_star_of_diam_ge_three {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hV : 4 ≤ Fintype.card V) (hd : 3 ≤ T.diam) :
    ¬ Nonempty (T ≃g canonicalStarGraph (Fintype.card V - 1)) :=
  (compl_connected_iff_not_iso_starGraph hT (by omega)).mp
    ((compl_connected_iff_three_le_diam hT (by omega)).mpr hd)

/-- Active equality witness at `n = 4` (`pathGraph 4 ≃g treeT3 0 0`) for
`eccSecondEigenvalue_ge_of_not_iso_starGraph`: `eccSecondEigenvalue (pathGraph 4) = 1`. -/
theorem pathGraph_four_eccSecondEigenvalue_witness :
    (pathGraph 4).IsTree ∧
      ¬ Nonempty (pathGraph 4 ≃g canonicalStarGraph 3) ∧
      eccSecondEigenvalue (pathGraph 4) =
        Real.sqrt
          ((13 * (Fintype.card (Fin 4) : ℝ) - 35 -
              Real.sqrt
                (169 * (Fintype.card (Fin 4) : ℝ) ^ 2 -
                  974 * (Fintype.card (Fin 4) : ℝ) + 1417)) / 2) ∧
      eccSecondEigenvalue (pathGraph 4) = 1 := by
  have htree : (pathGraph 4).IsTree := isTree_pathGraph_add_one 3
  have hnot := not_iso_star_of_diam_ge_three htree (by decide) (by rw [diam_pathGraph])
  have heq := (eccSecondEigenvalue_eq_iff_iso_treeT3_zero htree (by decide) hnot).mpr
    ⟨pathFourIsoTreeT3ZeroZero⟩
  have h1 : eccSecondEigenvalue (pathGraph 4) = 1 := by
    rw [heq, Fintype.card_fin]
    have h225 : Real.sqrt 225 = 15 := by
      rw [show (225 : ℝ) = 15 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq : Real.sqrt (169 * ((4 : ℕ) : ℝ) ^ 2 - 974 * ((4 : ℕ) : ℝ) + 1417) = 15 := by
      rw [show 169 * ((4 : ℕ) : ℝ) ^ 2 - 974 * ((4 : ℕ) : ℝ) + 1417 = 225 by norm_num, h225]
    rw [hsq]
    norm_num
  exact ⟨htree, hnot, heq, h1⟩

/-- Active strict-inequality witness at `n = 5` (`pathGraph 5`, `diam = 4`) for
`eccSecondEigenvalue_ge_of_not_iso_starGraph`. -/
theorem pathGraph_five_eccSecondEigenvalue_strict_witness :
    (pathGraph 5).IsTree ∧
      ¬ Nonempty (pathGraph 5 ≃g canonicalStarGraph 4) ∧
      Real.sqrt 2 < eccSecondEigenvalue (pathGraph 5) ∧
      eccSecondEigenvalue (treeT3 0 1) < eccSecondEigenvalue (pathGraph 5) := by
  have htree : (pathGraph 5).IsTree := isTree_pathGraph_add_one 4
  have hdiam : (pathGraph 5).diam = 4 := by rw [diam_pathGraph]
  have hnot := not_iso_star_of_diam_ge_three htree (by decide) (by omega)
  have hlt2 := sqrt_two_lt_eccSecondEigenvalue_of_four_le_diam htree (by omega)
  have hlt_t3 := (eccSecondEigenvalue_treeT3_zero_lt_sqrt_two (n := 5) (by decide)).trans hlt2
  exact ⟨htree, hnot, hlt2, hlt_t3⟩

/-- Sharpness witness for `eccSecondEigenvalue_ge_of_not_iso_starGraph`: dropping the non-star
exclusion fails on `canonicalStarGraph 3` (`n = 4`), whose second largest $\mathcal{E}$-eigenvalue
is `2 - √7 < 1`. -/
theorem not_eccSecondEigenvalue_ge_canonicalStarGraph_three :
    (canonicalStarGraph 3).IsTree ∧
      eccSecondEigenvalue (canonicalStarGraph 3) <
        eccSecondEigenvalue (treeT3 0 0) := by
  have htree : (canonicalStarGraph 3).IsTree := by
    rw [canonicalStarGraph_def]
    exact isTree_starGraph none
  refine ⟨htree, ?_⟩
  have h1 :
      eccSecondEigenvalue (treeT3 0 0) = 1 := by
    rw [show (0 : ℕ) = 4 - 4 by decide, eccSecondEigenvalue_treeT3_zero (n := 4) (by decide)]
    have h225 : Real.sqrt 225 = 15 := by
      rw [show (225 : ℝ) = 15 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq : Real.sqrt (169 * ((4 : ℕ) : ℝ) ^ 2 - 974 * ((4 : ℕ) : ℝ) + 1417) = 15 := by
      rw [show 169 * ((4 : ℕ) : ℝ) ^ 2 - 974 * ((4 : ℕ) : ℝ) + 1417 = 225 by norm_num, h225]
    rw [hsq]
    norm_num
  rw [h1]
  have hchar := charpoly_eccMatrix_canonicalStarGraph (k := 3) (by decide)
  have hfac : X ^ 2 - C (2 * (((3 : ℕ) : ℝ) - 1)) * X - C ((3 : ℕ) : ℝ) =
      (X - C (2 + Real.sqrt 7)) * (X - C (2 - Real.sqrt 7)) := by
    have hsq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have hc1 : C (2 * (((3 : ℕ) : ℝ) - 1)) = C (2 + Real.sqrt 7) + C (2 - Real.sqrt 7) := by
      rw [← C_add]; congr 1; ring
    have hc2 : C ((3 : ℕ) : ℝ) = -C ((2 + Real.sqrt 7) * (2 - Real.sqrt 7)) := by
      rw [← C_neg]; congr 1
      calc ((3 : ℕ) : ℝ) = -(4 - 7) := by norm_num
        _ = -(4 - Real.sqrt 7 ^ 2) := by rw [hsq]
        _ = -((2 + Real.sqrt 7) * (2 - Real.sqrt 7)) := by ring
    rw [hc1, hc2, C_mul]; ring
  have hroots :
      (eccMatrix (canonicalStarGraph 3)).charpoly.roots =
        {2 + Real.sqrt 7, 2 - Real.sqrt 7, -2, -2} := by
    rw [hchar, hfac]
    have hp : ((X + C 2 : ℝ[X]) ^ (3 - 1)) ≠ 0 := by
      refine pow_ne_zero _ ?_
      rw [← sub_neg_eq_add, ← map_neg]; exact Polynomial.X_sub_C_ne_zero _
    have ha : (X - C (2 + Real.sqrt 7) : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hb : (X - C (2 - Real.sqrt 7) : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_mul (mul_ne_zero hp (mul_ne_zero ha hb)),
      Polynomial.roots_mul (mul_ne_zero ha hb), Polynomial.roots_pow,
      show (X + C 2 : ℝ[X]) = X - C (-2 : ℝ) by simp [sub_neg_eq_add],
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Multiset.nsmul_singleton]
    have : (3 - 1 : ℕ) = 2 := rfl
    rw [this, show Multiset.replicate 2 (-2 : ℝ) = {-2, -2} from rfl, add_comm]
    rfl
  have hsqrt7 : 2 < Real.sqrt 7 ∧ Real.sqrt 7 < 3 := by
    constructor
    · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  classical
  have hcard :
      ((eccMatrix (canonicalStarGraph 3)).charpoly.roots.filter (fun x ↦ 1 ≤ x)).card ≤ 1 := by
    rw [hroots]
    have h0 : 1 ≤ 2 + Real.sqrt 7 := by linarith
    have h1' : ¬ (1 ≤ 2 - Real.sqrt 7) := by linarith
    have h2 : (-2 : ℝ) < 1 := by norm_num
    simp [Multiset.insert_eq_cons, h0, h1', h2]
  have hmap : (eccMatrix (canonicalStarGraph 3)).charpoly.roots =
      (Finset.univ : Finset (Fin (Fintype.card (Option (Fin 3))))).val.map
        (eccEigenvalues (canonicalStarGraph 3)) := by
    rw [roots_charpoly_eccMatrix]
  have hfilt :
      (Finset.univ.filter fun i : Fin (Fintype.card (Option (Fin 3))) ↦
        1 ≤ eccEigenvalues (canonicalStarGraph 3) i).card ≤ 1 := by
    have h := hcard
    rw [hmap, Multiset.filter_map, Multiset.card_map] at h
    exact h
  by_contra! hge
  rw [eccSecondEigenvalue_def] at hge
  have hmem0 : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Option (Fin 3)))) ∈
      Finset.univ.filter fun i ↦ 1 ≤ eccEigenvalues (canonicalStarGraph 3) i := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hge.trans (eccEigenvalues_antitone _ (Fin.zero_le _))
  have hmem1 : (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card (Option (Fin 3)))) ∈
      Finset.univ.filter fun i ↦ 1 ≤ eccEigenvalues (canonicalStarGraph 3) i := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hge
  have h2 : 2 ≤ (Finset.univ.filter
      fun i : Fin (Fintype.card (Option (Fin 3))) ↦
        1 ≤ eccEigenvalues (canonicalStarGraph 3) i).card := by
    have hsub :
        ({⟨0, Fintype.card_pos⟩, ⟨1, Fintype.one_lt_card⟩} :
            Finset (Fin (Fintype.card (Option (Fin 3))))) ⊆
          Finset.univ.filter fun i ↦ 1 ≤ eccEigenvalues (canonicalStarGraph 3) i := by
      intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hmem0
      · rw [Finset.mem_singleton.mp hi']; exact hmem1
    have hpair :
        ({⟨0, Fintype.card_pos⟩, ⟨1, Fintype.one_lt_card⟩} :
            Finset (Fin (Fintype.card (Option (Fin 3))))).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]
    exact hpair ▸ Finset.card_le_card hsub
  omega

end SecondEigenvalueWitnesses

end Papers.arxiv_2301_01708
