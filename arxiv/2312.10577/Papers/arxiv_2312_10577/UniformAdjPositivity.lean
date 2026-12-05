module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijie Kong, Hongfei Fu, "A fast fractional
   block-centered finite difference method for two-sided space-fractional diffusion equations on
   general nonuniform grids", arXiv:2312.10577, https://arxiv.org/abs/2312.10577. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10577.UniformGridLaplacian

import Papers.arxiv_2312_10577.UniformAnalyticBounds

/-!
# Positivity of Super/Subdiagonal Sums and Exact Small-Index Weights

Evaluates the small-index uniform-grid direct quadrature weights $q^L_{k, j}$ and proves strict
positivity of all adjacent symmetric sums $B^L_{c, c + 1} + B^L_{c + 1, c} > 0$ for all $M \ge 2$
and $1 < \alpha < 2$:

* `Papers.arxiv_2312_10577.qL_uniform_small`: closed-form formulas for the boundary and near-left
  quadrature weights $q^L_{k, j}$ ($j \le 2$, $k \le 3$) on uniform meshes.
* `Papers.arxiv_2312_10577.uniformBL_adj_sum_pos`: strict positivity
  $B^L_{c, c + 1} + B^L_{c + 1, c} > 0$ for all $c + 1 < M$.

## Source correspondence

* Adjacent symmetric-part positivity for Section 2, Remark 3 in
  `Fast_BCFD.Revision.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_10577

private def wCoeff (x : ℝ) (k j : ℕ) : ℝ :=
  if j = 0 then
    if k = 0 then -1
    else ((2 * k : ℕ) : ℝ) ^ (x + 1) - ((2 * k + 1 : ℕ) : ℝ) ^ (x + 1)
  else if j ≤ k then
    (((2 * (k - j) : ℕ) : ℝ) ^ (x + 1) - ((2 * (k - j) + 2 : ℕ) : ℝ) ^ (x + 1)) / 2
  else 0

private lemma omegaL_uniform_eq (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α : ℝ}
    (hα2 : α < 2) (k : Fin M) (j : ℕ) :
    let G := NonuniformGrid.uniform a b hab M hM
    let h := (b - a) / (M : ℝ)
    let Kq := h ^ (2 - α) * (2 : ℝ) ^ (α - 2) / Real.Gamma (4 - α)
    omegaL G α k j = Kq * wCoeff (2 - α) k.1 j := by
  intro G h Kq
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (by omega))
  have hh_ne : h ≠ 0 := hh_pos.ne'
  have hx0 : 0 < 2 - α := sub_pos.mpr hα2
  have h2pow : (h / 2) ^ (2 - α) = (2 : ℝ) ^ (α - 2) * h ^ (2 - α) := by
    rw [div_eq_mul_inv, Real.mul_rpow hh_pos.le (by norm_num), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), show -(2 - α) = α - 2 by ring]
    ring
  have hpow_m : ∀ m : ℕ, ((m : ℝ) * (h / 2)) ^ (2 - α + 1) =
      (m : ℝ) ^ (2 - α + 1) * (h / 2) * ((2 : ℝ) ^ (α - 2) * h ^ (2 - α)) := fun m ↦ by
    have hh2_pow : (h / 2) ^ (2 - α + 1) = (h / 2) * (h / 2) ^ (2 - α) := by
      rw [Real.rpow_add_one (by positivity)]; ring
    rw [Real.mul_rpow (Nat.cast_nonneg m) (by positivity), hh2_pow, h2pow]
    ring
  by_cases hj0 : j = 0
  · subst hj0
    rw [omegaL_zero, G.staggeredStepLeft_eq_half,
      NonuniformGrid.cellSize_uniform_eq a b hab M hM]
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk_eq, sub_self, Real.zero_rpow (by linarith), zero_sub,
        staggeredNode_uniform_eq a b hab M hM ⟨0, by omega⟩]
      simp only [wCoeff, ↓reduceIte, Nat.cast_zero, zero_add]
      rw [show G.a = a from rfl, add_sub_cancel_left, show (3 - α : ℝ) = 2 - α + 1 by ring,
        Real.rpow_add_one (by positivity),
        show (1 / 2 : ℝ) * ((b - a) / ↑M) = h / 2 by dsimp [h]; ring, h2pow]
      dsimp [Kq, h]
      field_simp [sub_ne_zero.mpr hab.ne', show (M : ℝ) ≠ 0 by positivity]
    · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
      rw [staggeredNode_uniform_eq a b hab M hM k,
        staggeredNode_uniform_eq a b hab M hM ⟨0, by omega⟩]
      have h1 : a + ((k.1 : ℝ) + 1 / 2) * h - (a + ((0 : ℕ) + 1 / 2) * h) =
          ((2 * k.1 : ℕ) : ℝ) * (h / 2) := by push_cast; ring
      have h2 : a + ((k.1 : ℝ) + 1 / 2) * h - G.a = ((2 * k.1 + 1 : ℕ) : ℝ) * (h / 2) := by
        change a + ((k.1 : ℝ) + 1 / 2) * h - a = _; push_cast; ring
      rw [h1, h2, show (3 - α : ℝ) = 2 - α + 1 by ring, hpow_m, hpow_m]
      simp only [wCoeff, ↓reduceIte, hk0, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
      dsimp [Kq, h]
      field_simp [sub_ne_zero.mpr hab.ne', show (M : ℝ) ≠ 0 by positivity]
  · by_cases hjk : j ≤ k.1
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      rw [omegaL_succ_of_le G α k hjk, G.staggeredStepInterior_eq_avg,
        NonuniformGrid.cellSize_uniform_eq a b hab M hM,
        NonuniformGrid.cellSize_uniform_eq a b hab M hM,
        staggeredNode_uniform_eq a b hab M hM k,
        staggeredNode_uniform_eq a b hab M hM ⟨m + 1, by omega⟩,
        staggeredNode_uniform_eq a b hab M hM ⟨m, by omega⟩]
      have h1 : a + ((k.1 : ℝ) + 1 / 2) * h - (a + (((m + 1 : ℕ) : ℝ) + 1 / 2) * h) =
          ((2 * (k.1 - (m + 1)) : ℕ) : ℝ) * (h / 2) := by
        rw [Nat.cast_mul, Nat.cast_sub hjk]; push_cast; ring
      have h2 : a + ((k.1 : ℝ) + 1 / 2) * h - (a + ((m : ℝ) + 1 / 2) * h) =
          ((2 * (k.1 - (m + 1)) + 2 : ℕ) : ℝ) * (h / 2) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hjk]; push_cast; ring
      rw [h1, h2, show (3 - α : ℝ) = 2 - α + 1 by ring, hpow_m, hpow_m]
      simp only [wCoeff, hj0, ↓reduceIte, hjk]
      dsimp [Kq, h]
      field_simp [sub_ne_zero.mpr hab.ne', show (M : ℝ) ≠ 0 by positivity]
      ring
    · have hlt : k.1 < j := Nat.lt_of_not_ge hjk
      rw [omegaL_of_gt G α k hlt]
      simp [wCoeff, hj0, hjk]

private lemma rpow_add_one_eq {m x : ℝ} (hm : 0 ≤ m) (hx : 0 < x + 1) :
    m ^ (x + 1) = m * m ^ x := by
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · simp [Real.zero_rpow hx.ne']
  · rw [Real.rpow_add_one hm_pos.ne']; ring

/-- Exact uniform-grid evaluations of `qL` at small column and row indices (`j ≤ 2`, `k ≤ 3`). -/
lemma qL_uniform_small (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α : ℝ}
    (hα2 : α < 2) :
    let G := NonuniformGrid.uniform a b hab M hM
    let h := (b - a) / (M : ℝ)
    let x := 2 - α
    let Kq := h ^ x * (2 : ℝ) ^ (α - 2) / Real.Gamma (x + 2)
    (qL G α ⟨0, by omega⟩ ⟨0, by omega⟩ = Kq * (1 + 3 / 2 * x)) ∧
    (qL G α ⟨1, by omega⟩ ⟨0, by omega⟩ = Kq * (3 / 2 * x * (3 : ℝ) ^ x)) ∧
    (∀ h2 : 2 < M, qL G α ⟨2, h2⟩ ⟨0, by omega⟩ =
      Kq * ((2 : ℝ) ^ x + (3 / 2 * x - 1) * (5 : ℝ) ^ x)) ∧
    (qL G α ⟨0, by omega⟩ ⟨1, by omega⟩ = Kq * (-x / 2)) ∧
    (qL G α ⟨1, by omega⟩ ⟨1, by omega⟩ = Kq * ((1 - x / 2) * (3 : ℝ) ^ x)) ∧
    (∀ h2 : 2 < M, qL G α ⟨2, h2⟩ ⟨1, by omega⟩ =
      Kq * (-2 * (2 : ℝ) ^ x + (2 - x / 2) * (5 : ℝ) ^ x)) ∧
    (∀ h3 : 3 < M, qL G α ⟨3, h3⟩ ⟨1, by omega⟩ =
      Kq * ((2 : ℝ) ^ x - 4 * (4 : ℝ) ^ x + (3 - x / 2) * (7 : ℝ) ^ x)) ∧
    (∀ h2 : 2 < M, qL G α ⟨2, h2⟩ ⟨2, h2⟩ = Kq * (2 : ℝ) ^ x) := by
  intro G h x Kq
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (by omega))
  have hx0 : 0 < x := sub_pos.mpr hα2
  have hG1 : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG2_eq : Real.Gamma (x + 2) = (x + 1) * Real.Gamma (x + 1) := by
    rw [show x + 2 = (x + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hcell : ∀ i : Fin M, G.cellSize i = h :=
    fun i ↦ NonuniformGrid.cellSize_uniform_eq a b hab M hM i
  have hterm0 : ∀ k : Fin M,
      (G.staggeredNode k - G.a) ^ (2 - α) / Real.Gamma (3 - α) =
        Kq * ((x + 1) * ((2 * k.1 + 1 : ℕ) : ℝ) ^ x) := fun k ↦ by
    rw [staggeredNode_uniform_eq a b hab M hM k]
    have hsub : a + ((k.1 : ℝ) + 1 / 2) * h - G.a = ((2 * k.1 + 1 : ℕ) : ℝ) * (h / 2) := by
      change a + ((k.1 : ℝ) + 1 / 2) * h - a = _; push_cast; ring
    have h2pow : (h / 2) ^ x = (2 : ℝ) ^ (α - 2) * h ^ x := by
      rw [div_eq_mul_inv, Real.mul_rpow hh_pos.le (by norm_num), Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num), show -x = α - 2 by dsimp [x]; ring]
      ring
    rw [hsub, show (2 - α : ℝ) = x by rfl, show (3 - α : ℝ) = x + 1 by dsimp [x]; ring,
      Real.mul_rpow (Nat.cast_nonneg _) (by positivity), h2pow]
    dsimp [Kq]; rw [hG2_eq]
    have hx1_ne : x + 1 ≠ 0 := by linarith
    field_simp [hx1_ne, hG1.ne']
  have hw := fun k j ↦ omegaL_uniform_eq a b hab hM hα2 k j
  have hKq_eq : (h ^ (2 - α) * (2 : ℝ) ^ (α - 2) / Real.Gamma (4 - α)) = Kq := by
    dsimp [Kq]; congr 2; dsimp [x]; ring
  have hw' : ∀ (k : Fin M) (j : ℕ), omegaL G α k j = Kq * wCoeff x k.1 j := fun k j ↦ by
    rw [hw k j, hKq_eq]
  have h21 : (2 : ℝ) ^ (x + 1) = 2 * (2 : ℝ) ^ x := rpow_add_one_eq (by norm_num) (by linarith)
  have h31 : (3 : ℝ) ^ (x + 1) = 3 * (3 : ℝ) ^ x := rpow_add_one_eq (by norm_num) (by linarith)
  have h41 : (4 : ℝ) ^ (x + 1) = 4 * (4 : ℝ) ^ x := rpow_add_one_eq (by norm_num) (by linarith)
  have h51 : (5 : ℝ) ^ (x + 1) = 5 * (5 : ℝ) ^ x := rpow_add_one_eq (by norm_num) (by linarith)
  have h61 : (6 : ℝ) ^ (x + 1) = 6 * (6 : ℝ) ^ x := rpow_add_one_eq (by norm_num) (by linarith)
  have h71 : (7 : ℝ) ^ (x + 1) = 7 * (7 : ℝ) ^ x := rpow_add_one_eq (by norm_num) (by linarith)
  have h01' : (0 : ℝ) ^ (x + 1) = 0 := Real.zero_rpow (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [qL_zero, hcell, hcell, hterm0, hw', hw']
    simp only [wCoeff]; norm_num; field_simp [hh_pos.ne']; ring
  · rw [qL_zero, hcell, hcell, hterm0, hw', hw']
    simp only [wCoeff]; norm_num; rw [h01', h21, h31]; field_simp [hh_pos.ne']; ring
  · intro h2
    rw [qL_zero, hcell, hcell, hterm0, hw', hw']
    simp only [wCoeff]; norm_num; rw [h21, h41, h51]; field_simp [hh_pos.ne']; ring
  · rw [qL_one, hcell, hcell, hterm0, hw', hw', hw']
    simp only [wCoeff]; norm_num; field_simp [hh_pos.ne']; ring
  · rw [qL_one, hcell, hcell, hterm0, hw', hw', hw']
    simp only [wCoeff]; norm_num; rw [h01', h21, h31]; field_simp [hh_pos.ne']; ring
  · intro h2
    rw [qL_one, hcell, hcell, hterm0, hw', hw', hw']
    simp only [wCoeff]; norm_num; rw [h01', h21, h41, h51]; field_simp [hh_pos.ne']; ring
  · intro h3
    rw [qL_one, hcell, hcell, hterm0, hw', hw', hw']
    simp only [wCoeff]; norm_num; rw [h21, h41, h61, h71]; field_simp [hh_pos.ne']; ring
  · intro h2
    rw [qL_of_two_le G α ⟨2, h2⟩ ⟨2, h2⟩ (by simp), hw', hw']
    simp only [wCoeff]; norm_num; rw [h01', h21]; ring

/-- Strict positivity of every adjacent symmetric sum $B^L_{c, c + 1} + B^L_{c + 1, c} > 0$ for
all $M \ge 2$ and $1 < \alpha < 2$. -/
lemma uniformBL_adj_sum_pos (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {c : Fin M}
    (hcM : c.1 + 1 < M) :
    let BL := uniformBL a b hab hM hα1 hα2 hγ0 hγ1
    0 < BL c ⟨c.1 + 1, hcM⟩ + BL ⟨c.1 + 1, hcM⟩ c := by
  intro BL
  let G := NonuniformGrid.uniform a b hab M hM
  let h := (b - a) / (M : ℝ)
  let x := 2 - α
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (by omega))
  have hx0 : 0 < x := sub_pos.mpr hα2
  have hx1 : x < 1 := sub_lt_iff_lt_add.mpr (by linarith)
  have hG2 : 0 < Real.Gamma (x + 2) := Real.Gamma_pos_of_pos (by linarith)
  let K := h ^ (-α) * (2 : ℝ) ^ (α - 2) / Real.Gamma (x + 2)
  have hK_pos : 0 < K := by positivity
  have hfac : (h ^ x * (2 : ℝ) ^ (α - 2) / Real.Gamma (x + 2)) / h ^ 2 = K := by
    dsimp [K]
    have hh_fac : h ^ x / h ^ 2 = h ^ (-α) := by
      rw [show x = 2 - α by rfl, ← Real.rpow_natCast h 2, ← Real.rpow_sub hh_pos]
      congr 1; ring
    rw [← hh_fac]; ring
  obtain ⟨hq00, hq10, hq20, hq01, hq11, hq21, hq31, hq22⟩ := qL_uniform_small a b hab hM hα2
  by_cases hc0 : c.1 = 0
  · obtain hc_eq : c = ⟨0, by omega⟩ := Fin.ext hc0
    obtain hc1_eq : (⟨c.1 + 1, hcM⟩ : Fin M) = ⟨1, by omega⟩ := Fin.ext (by simp [hc0])
    dsimp only [BL]
    rw [hc1_eq, hc_eq, uniformBL_apply, uniformBL_apply]
    by_cases hM2 : M = 2
    · have hno1 : ¬ ((⟨1, by omega⟩ : Fin M).1 + 1 < M) := by simp [hM2]
      have h0d : uniformDiffBlockL G α ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
        rw [uniformDiffBlockL_eq]; simp
      dsimp only [G] at h0d
      simp only [Nat.zero_add, show 0 + 1 < M by omega, ↓reduceDIte, hno1, zero_sub]
      rw [h0d, sub_zero, uniformDiffBlockL_eq, uniformDiffBlockL_eq]
      simp only [zero_lt_one, ↓reduceDIte, Nat.sub_self]
      rw [hq00, hq10, hq01, hq11]
      rw [← add_div]
      have hfac_pos : 0 < (3 : ℝ) ^ x * (1 - 2 * x) + 2 * x + 1 := by
        rcases le_or_gt x (1 / 2) with hx12 | hx12
        · nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) x]
        · have h3le : (3 : ℝ) ^ x ≤ 3 := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) hx1.le
          nlinarith
      refine lt_of_lt_of_eq (mul_pos hK_pos hfac_pos) ?_
      rw [← hfac]; dsimp only [h, x]; ring
    · have hM3 : 2 < M := by omega
      have h0d1 : uniformDiffBlockL G α ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
        rw [uniformDiffBlockL_eq]; simp
      dsimp only [G] at h0d1
      simp only [Nat.zero_add, show 0 + 1 < M by omega, show 1 + 1 < M by omega, ↓reduceDIte]
      rw [h0d1, sub_zero, uniformDiffBlockL_eq, uniformDiffBlockL_eq, uniformDiffBlockL_eq]
      simp only [zero_lt_one, show (0 : ℕ) < 2 by decide, ↓reduceDIte, Nat.sub_self,
        show (2 - 1 : ℕ) = 1 by rfl]
      rw [hq00, hq10, hq20 hM3, hq01, hq11]
      rw [← add_div]
      refine lt_of_lt_of_eq (mul_pos hK_pos (f2_pos_on_Ioo hx0 hx1)) ?_
      rw [← hfac]; dsimp only [h, x]; ring
  · by_cases hc1 : c.1 = 1
    · have hM3 : 2 < M := by omega
      obtain hc_eq : c = ⟨1, by omega⟩ := Fin.ext hc1
      obtain hc1_eq : (⟨c.1 + 1, hcM⟩ : Fin M) = ⟨2, hM3⟩ := Fin.ext (by simp [hc1])
      dsimp only [BL]
      rw [hc1_eq, hc_eq, uniformBL_apply, uniformBL_apply]
      have hq02 : qL G α ⟨0, by omega⟩ ⟨2, hM3⟩ = 0 :=
        qL_eq_zero_of_lt G α ⟨0, by omega⟩ ⟨2, hM3⟩ (by simp)
      have hq12 : qL G α ⟨1, by omega⟩ ⟨2, hM3⟩ = 0 :=
        qL_eq_zero_of_lt G α ⟨1, by omega⟩ ⟨2, hM3⟩ (by simp)
      dsimp only [G] at hq02 hq12
      by_cases hM4 : 3 < M
      · simp only [show (1 + 1 : ℕ) < M from hM3, show (2 + 1 : ℕ) < M from hM4, ↓reduceDIte]
        simp only [uniformDiffBlockL_eq, zero_lt_one, show (0 : ℕ) < 2 by decide,
          show (0 : ℕ) < 3 by decide, ↓reduceDIte, Nat.sub_self, show (2 - 1 : ℕ) = 1 by rfl,
          show (3 - 1 : ℕ) = 2 by rfl]
        rw [hq02, hq12, hq22 hM3, hq11, hq21 hM3, hq31 hM4]
        rw [← add_div]
        refine lt_of_lt_of_eq (mul_pos hK_pos (f4_pos_on_Ioo hx0 hx1)) ?_
        rw [← hfac]; dsimp only [h, x]; ring
      · have hno2 : ¬ ((2 : ℕ) + 1 < M) := by omega
        simp only [show (1 + 1 : ℕ) < M from hM3, hno2, ↓reduceDIte, zero_sub]
        simp only [uniformDiffBlockL_eq, zero_lt_one, show (0 : ℕ) < 2 by decide, ↓reduceDIte,
          Nat.sub_self, show (2 - 1 : ℕ) = 1 by rfl]
        rw [hq02, hq12, hq22 hM3, hq11, hq21 hM3]
        rw [← add_div]
        refine lt_of_lt_of_eq (mul_pos hK_pos (f3_pos_on_Ioo hx0 hx1)) ?_
        rw [← hfac]; dsimp only [h, x]; ring
    · have hc2 : 2 ≤ c.1 := by omega
      have hd_toe := uniformDiffBlockL_eq_weightQ a b hab hM (by linarith : α < 3)
      dsimp only [BL]
      rw [uniformBL_apply, uniformBL_apply]
      have hdc : uniformDiffBlockL G α c ⟨c.1 + 1, hcM⟩ = 0 := by
        rw [hd_toe c ⟨c.1 + 1, hcM⟩ hc2 (by dsimp only; omega)]
        split_ifs with hle
        · exact absurd hle (by dsimp only; omega)
        · rfl
      have hdc1 :
          uniformDiffBlockL G α ⟨c.1 + 1, hcM⟩ ⟨c.1 + 1, hcM⟩ = uniformWeightQ h α 0 := by
        rw [hd_toe ⟨c.1 + 1, hcM⟩ ⟨c.1 + 1, hcM⟩ (by dsimp only; omega) (by dsimp only; omega)]
        split_ifs with hle
        · exact congrArg (uniformWeightQ h α) (Nat.sub_self _)
        · exact absurd (le_refl _) hle
      have hdc2 : uniformDiffBlockL G α ⟨c.1 + 1, hcM⟩ c = uniformWeightQ h α 1 := by
        rw [hd_toe ⟨c.1 + 1, hcM⟩ c (by dsimp only; omega) hc2]
        split_ifs with hle
        · exact congrArg (uniformWeightQ h α) (by dsimp only; omega)
        · exact absurd (by dsimp only; omega) hle
      dsimp only [G] at hdc hdc1 hdc2
      have hca : (h ^ (2 - α) / Real.Gamma (4 - α)) / h ^ 2 = K * (2 : ℝ) ^ x := by
        have h2pow : (2 : ℝ) ^ (α - 2) * (2 : ℝ) ^ x = 1 := by
          rw [← Real.rpow_add (by norm_num), show α - 2 + x = 0 by dsimp [x]; ring, Real.rpow_zero]
        have hh_fac : h ^ (2 - α) / h ^ 2 = h ^ (-α) := by
          rw [← Real.rpow_natCast h 2, ← Real.rpow_sub hh_pos]; congr 1; ring
        dsimp [K]
        rw [show 4 - α = x + 2 by dsimp [x]; ring, ← hh_fac]
        calc (h ^ (2 - α) / Real.Gamma (x + 2)) / h ^ 2
            = (h ^ (2 - α) / h ^ 2) / Real.Gamma (x + 2) := by ring
          _ = (h ^ (2 - α) / h ^ 2) * ((2 : ℝ) ^ (α - 2) * (2 : ℝ) ^ x) /
                Real.Gamma (x + 2) := by rw [h2pow, mul_one]
          _ = _ := by ring
      have hq1 : uniformWeightQ h α 0 = (h ^ (2 - α) / Real.Gamma (4 - α)) * 1 := by
        rw [uniformWeightQ_def]; simp only [↓reduceIte]
      have hq2 :
          uniformWeightQ h α 1 = (h ^ (2 - α) / Real.Gamma (4 - α)) * ((2 : ℝ) ^ (3 - α) - 3) := by
        rw [uniformWeightQ_def]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hq3 : uniformWeightQ h α 2 = (h ^ (2 - α) / Real.Gamma (4 - α)) *
          ((3 : ℝ) ^ (3 - α) - 3 * (2 : ℝ) ^ (3 - α) + 3) := by
        rw [uniformWeightQ_def]
        congr 1
        simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        norm_num
        rw [Real.zero_rpow (by linarith)]
      by_cases hc2M : c.1 + 2 < M
      · have hdc3 : uniformDiffBlockL G α ⟨c.1 + 2, hc2M⟩ c = uniformWeightQ h α 2 := by
          rw [hd_toe ⟨c.1 + 2, hc2M⟩ c (by dsimp only; omega) hc2]
          split_ifs with hle
          · exact congrArg (uniformWeightQ h α) (by dsimp only; omega)
          · exact absurd (by dsimp only; omega) hle
        dsimp only [G] at hdc3
        simp only [hcM, hc2M, ↓reduceDIte, ← add_div]
        rw [hdc, hdc1, hdc2, hdc3, sub_zero, hq1, hq2, hq3]
        have heq_f5 : (h ^ (2 - α) / Real.Gamma (4 - α) * 1 +
              (h ^ (2 - α) / Real.Gamma (4 - α) * ((3 : ℝ) ^ (3 - α) - 3 * (2 : ℝ) ^ (3 - α) + 3) -
                h ^ (2 - α) / Real.Gamma (4 - α) * ((2 : ℝ) ^ (3 - α) - 3))) / h ^ 2 =
            K * ((2 : ℝ) ^ x * (7 + (3 : ℝ) ^ (x + 1) - (2 : ℝ) ^ (x + 3))) := by
          have h3_eq : (3 : ℝ) ^ (3 - α) = (3 : ℝ) ^ (x + 1) := by congr 1; dsimp [x]; ring
          have h2_eq : (2 : ℝ) ^ (3 - α) = 2 ^ (-2 : ℝ) * (2 : ℝ) ^ (x + 3) := by
            rw [show 3 - α = -2 + (x + 3) by dsimp [x]; ring, Real.rpow_add (by norm_num)]
          rw [← mul_assoc, ← hca, h3_eq, h2_eq]
          norm_num; ring
        rw [heq_f5]
        exact mul_pos hK_pos (f5_pos_on_Ioo hx0 hx1)
      · have hno : ¬ ((⟨c.1 + 1, hcM⟩ : Fin M).1 + 1 < M) := by simp; omega
        simp only [hcM, hno, ↓reduceDIte, ← add_div]
        rw [hdc, hdc1, hdc2, sub_zero, zero_sub, hq1, hq2]
        have heq_f6 : (h ^ (2 - α) / Real.Gamma (4 - α) * 1 +
              -(h ^ (2 - α) / Real.Gamma (4 - α) * ((2 : ℝ) ^ (3 - α) - 3))) / h ^ 2 =
            K * ((2 : ℝ) ^ x * (4 - (2 : ℝ) ^ (x + 1))) := by
          have h2_eq : (2 : ℝ) ^ (3 - α) = (2 : ℝ) ^ (x + 1) := by congr 1; dsimp [x]; ring
          rw [← mul_assoc, ← hca, h2_eq]; ring
        rw [heq_f6]
        refine mul_pos hK_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) x) ?_)
        have h2lt : (2 : ℝ) ^ (x + 1) < 4 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
          exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        linarith

end Papers.arxiv_2312_10577
