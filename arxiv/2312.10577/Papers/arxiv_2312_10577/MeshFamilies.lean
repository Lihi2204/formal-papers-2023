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

public import Papers.arxiv_2312_10577.GridAndInterpolation

/-!
# Concrete Nonuniform Spatial Mesh Families

Formalizes the concrete uniform, randomly perturbed nonuniform, and boundary-graded nonuniform
spatial partitions from Section 4 (`\eqref{equ:nonuniform-mesh}` and `\eqref{e2:nonuniform-mesh}`)
of Meijie Kong and Hongfei Fu, "A fast fractional block-centered finite difference method for
two-sided space-fractional diffusion equations on general nonuniform grids" (`arXiv:2312.10577`).

## Main declarations

* `Papers.arxiv_2312_10577.NonuniformGrid.uniform`,
  `Papers.arxiv_2312_10577.NonuniformGrid.cellSize_uniform_eq`,
  `Papers.arxiv_2312_10577.NonuniformGrid.maxCellSize_uniform_eq`: uniform spatial partition of
  $[a, b]$ with $M \ge 2$ cells and constant cell size $h = (b - a) / M$.
* `Papers.arxiv_2312_10577.NonuniformGrid.randomPerturbed`,
  `Papers.arxiv_2312_10577.NonuniformGrid.randomPerturbed_zero_eq_uniform`: randomly perturbed
  nonuniform mesh family parameterized by $\xi \in [0, 1]$ and interior draws
  $\lambda_k \in (0, 1)$.
* `Papers.arxiv_2312_10577.NonuniformGrid.graded`,
  `Papers.arxiv_2312_10577.NonuniformGrid.graded_one_half_eq_uniform`,
  `Papers.arxiv_2312_10577.NonuniformGrid.exists_nonuniformGrid_strictly_nonuniform`:
  boundary-graded nonuniform mesh family parameterized by $\gamma \in (0, 1)$ and grading exponent
  $\kappa > 0$, specialization to uniform meshes at $\gamma = 1/2, \kappa = 1$, and non-vacuity
  witness of strictly nonuniform cell sizes.

## Source correspondence

* `Fast_BCFD.Revision.tex`:
  - Section 4, `\eqref{equ:nonuniform-mesh}` (Example 1): `NonuniformGrid.uniform`,
    `NonuniformGrid.randomPerturbed`, `NonuniformGrid.randomPerturbed_zero_eq_uniform`.
  - Section 4, `\eqref{e2:nonuniform-mesh}` (Example 2): `NonuniformGrid.graded`,
    `NonuniformGrid.graded_one_half_eq_uniform`,
    `Papers.arxiv_2312_10577.NonuniformGrid.exists_nonuniformGrid_strictly_nonuniform`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2312_10577

namespace NonuniformGrid

variable {M : ℕ}

/-- Uniform spatial partition of $[a, b]$ with $M \ge 2$ cells of width $h = (b - a) / M$. -/
def uniform (a b : ℝ) (hab : a < b) (M : ℕ) (hM : 2 ≤ M) : NonuniformGrid M where
  a := a; b := b; hab := hab; hM := hM
  xHalf i := a + (i.1 : ℝ) * ((b - a) / (M : ℝ))
  strictMono_xHalf := fun i j hij ↦ by
    linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij)
      (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (by omega : 0 < M)))]
  xHalf_zero := by simp
  xHalf_last := by
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change a + (M : ℝ) * ((b - a) / (M : ℝ)) = b; field [hM_ne]

/-- Interface node formula for `NonuniformGrid.uniform`. -/
@[simp, grind =] theorem uniform_xHalf (a b : ℝ) (hab : a < b) (M : ℕ) (hM : 2 ≤ M)
    (i : Fin (M + 1)) :
    (uniform a b hab M hM).xHalf i = a + (i.1 : ℝ) * ((b - a) / (M : ℝ)) := rfl

/-- Every cell of `NonuniformGrid.uniform` has width $(b - a) / M$. -/
@[grind =] theorem cellSize_uniform_eq (a b : ℝ) (hab : a < b) (M : ℕ) (hM : 2 ≤ M)
    (i : Fin M) :
    (uniform a b hab M hM).cellSize i = (b - a) / (M : ℝ) := by simp [uniform_xHalf]; ring

/-- The maximum cell width of `NonuniformGrid.uniform` equals $(b - a) / M$. -/
@[simp, grind =] theorem maxCellSize_uniform_eq (a b : ℝ) (hab : a < b) (M : ℕ) (hM : 2 ≤ M) :
    (uniform a b hab M hM).maxCellSize = (b - a) / (M : ℝ) :=
  le_antisymm (by rw [maxCellSize_def]; exact Finset.sup'_le _ _ fun i _ ↦
      (cellSize_uniform_eq a b hab M hM i).le)
    (by simpa [cellSize_uniform_eq] using
      (uniform a b hab M hM).cellSize_le_maxCellSize ⟨0, by omega⟩)

/-- Randomly perturbed nonuniform partition of $[a, b]$ with $M \ge 2$ cells, perturbation
parameter $\xi \in [0, 1]$, and interior draws $\lambda_k \in (0, 1)$ for
$k \in \mathrm{Fin}\ (M - 1)$:
$x_{i+1/2} = a + i h + h \xi (\lambda_{i-1} - 1/2)$ for $1 \le i \le M - 1$, where
$h = (b - a) / M$. -/
def randomPerturbed (a b : ℝ) (hab : a < b) (M : ℕ) (hM : 2 ≤ M) (ξ : ℝ)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (lam : Fin (M - 1) → ℝ)
    (hlam0 : ∀ k, 0 < lam k) (hlam1 : ∀ k, lam k < 1) : NonuniformGrid M where
  a := a; b := b; hab := hab; hM := hM
  xHalf i :=
    if h0 : i.1 = 0 then a else if hlast : i.1 = M then b
    else a + (i.1 : ℝ) * ((b - a) / (M : ℝ)) +
      ((b - a) / (M : ℝ)) * ξ * (lam ⟨i.1 - 1, by omega⟩ - 1 / 2)
  strictMono_xHalf := by
    set h : ℝ := (b - a) / (M : ℝ)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hh : 0 < h := div_pos (sub_pos.mpr hab) hM_pos
    have hM0 : M ≠ 0 := by omega
    have hb_eq : b = a + (M : ℝ) * h := by
      change b = a + (M : ℝ) * ((b - a) / (M : ℝ)); field [hM_pos.ne']
    refine Fin.strictMono_iff_lt_succ.mpr fun ⟨k, hk⟩ ↦ ?_
    change (if h0 : k = 0 then a else if hlast : k = M then b
      else a + (k : ℝ) * h + h * ξ * (lam ⟨k - 1, by omega⟩ - 1 / 2)) <
      (if h0 : k + 1 = 0 then a else if hlast : k + 1 = M then b
      else a + ((k + 1 : ℕ) : ℝ) * h + h * ξ * (lam ⟨k + 1 - 1, by omega⟩ - 1 / 2))
    by_cases hk0 : k = 0
    · subst hk0
      have h1M : (1 : ℕ) ≠ M := by omega
      simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, h1M]
      have hterm : 0 < 1 + ξ * (lam ⟨0, by omega⟩ - 1 / 2) := by
        linarith [mul_nonneg hξ0 (hlam0 ⟨0, by omega⟩).le, show (0 : ℝ) ≤ (1 - ξ) / 2 by linarith]
      nlinarith
    · have hkM : k ≠ M := by omega
      have hk1_0 : k + 1 ≠ 0 := by omega
      by_cases hk1 : k + 1 = M
      · simp only [hk0, hkM, ↓reduceDIte, hk1, hM0, hb_eq, show (M : ℝ) = (k : ℝ) + 1 from by
          exact_mod_cast hk1.symm]
        have hterm : 0 < 1 - ξ * (lam ⟨k - 1, by omega⟩ - 1 / 2) := by
          linarith [mul_nonneg hξ0 (sub_nonneg.mpr (hlam1 ⟨k - 1, by omega⟩).le),
            show (0 : ℝ) ≤ (1 - ξ) / 2 by linarith]
        nlinarith
      · simp only [hk0, hkM, ↓reduceDIte, hk1_0, hk1, Nat.cast_add, Nat.cast_one]
        rw [show (⟨k + 1 - 1, by omega⟩ : Fin (M - 1)) = ⟨k, by omega⟩ from by ext; simp]
        have hterm : 0 < 1 + ξ * (lam ⟨k, by omega⟩ - lam ⟨k - 1, by omega⟩) := by
          rcases eq_or_lt_of_le hξ0 with rfl | hξ_pos
          · norm_num
          · linarith [mul_pos hξ_pos (hlam0 ⟨k, by omega⟩),
              mul_nonneg hξ_pos.le (sub_nonneg.mpr (hlam1 ⟨k - 1, by omega⟩).le)]
        nlinarith
  xHalf_zero := by simp
  xHalf_last := by simp [show M ≠ 0 by omega]

/-- Interface node formula for `NonuniformGrid.randomPerturbed`. -/
@[simp, grind =] theorem randomPerturbed_xHalf (a b : ℝ) (hab : a < b) (M : ℕ) (hM : 2 ≤ M)
    (ξ : ℝ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (lam : Fin (M - 1) → ℝ)
    (hlam0 : ∀ k, 0 < lam k) (hlam1 : ∀ k, lam k < 1) (i : Fin (M + 1)) :
    (randomPerturbed a b hab M hM ξ hξ0 hξ1 lam hlam0 hlam1).xHalf i =
      if h0 : i.1 = 0 then a else if hlast : i.1 = M then b
      else a + (i.1 : ℝ) * ((b - a) / (M : ℝ)) +
        ((b - a) / (M : ℝ)) * ξ * (lam ⟨i.1 - 1, by omega⟩ - 1 / 2) := rfl

/-- When the perturbation parameter $\xi = 0$, `NonuniformGrid.randomPerturbed` reduces to
`NonuniformGrid.uniform`. -/
theorem randomPerturbed_zero_eq_uniform (a b : ℝ) (hab : a < b) (M : ℕ) (hM : 2 ≤ M)
    (lam : Fin (M - 1) → ℝ) (hlam0 : ∀ k, 0 < lam k) (hlam1 : ∀ k, lam k < 1) :
    randomPerturbed a b hab M hM 0 le_rfl zero_le_one lam hlam0 hlam1 =
      uniform a b hab M hM := by
  refine NonuniformGrid.ext rfl rfl (funext fun i ↦ ?_)
  rw [randomPerturbed_xHalf, uniform_xHalf]; split_ifs with h0 hlast
  · simp [h0]
  · rw [hlast]; field [Nat.cast_ne_zero.mpr (by omega : M ≠ 0)]
  · ring

/-- Boundary-graded nonuniform partition of $[a, b]$ with $M \ge 2$ cells, transition
weight $\gamma \in (0, 1)$, and grading exponent $\kappa > 0$:
for $m = \lfloor \gamma M \rfloor$ with $1 \le m \le M - 1$,
$x_{i+1/2} = a + \gamma (b - a) (i / m)^\kappa$ for $0 \le i \le m$ and
$x_{i+1/2} = b - (1 - \gamma)(b - a)((M - i)/(M - m))^\kappa$ for $m < i \le M$. -/
def graded (a b : ℝ) (hab : a < b) (M : ℕ) (hM : 2 ≤ M) (γ κ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hm1 : 1 ≤ Nat.floor (γ * M))
    (hm2 : Nat.floor (γ * M) + 1 ≤ M) (hκ : 0 < κ) : NonuniformGrid M where
  a := a; b := b; hab := hab; hM := hM
  xHalf i :=
    let m := Nat.floor (γ * M)
    if i.1 ≤ m then a + γ * (b - a) * Real.rpow ((i.1 : ℝ) / m) κ
    else b - (1 - γ) * (b - a) * Real.rpow (((M - i.1 : ℕ) : ℝ) / ((M - m : ℕ) : ℝ)) κ
  strictMono_xHalf := by
    refine Fin.strictMono_iff_lt_succ.mpr fun ⟨k, hk⟩ ↦ ?_
    generalize hm_def : Nat.floor (γ * M) = m at hm1 hm2 ⊢
    change (if k ≤ m then a + γ * (b - a) * Real.rpow ((k : ℝ) / m) κ
      else b - (1 - γ) * (b - a) * Real.rpow (((M - k : ℕ) : ℝ) / ((M - m : ℕ) : ℝ)) κ) <
      (if k + 1 ≤ m then a + γ * (b - a) * Real.rpow (((k + 1 : ℕ) : ℝ) / m) κ else
        b - (1 - γ) * (b - a) * Real.rpow (((M - (k + 1) : ℕ) : ℝ) / ((M - m : ℕ) : ℝ)) κ)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMm_pos : (0 : ℝ) < ((M - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hba : 0 < b - a := sub_pos.mpr hab
    by_cases hk1 : k + 1 ≤ m
    · simp only [show k ≤ m by omega, hk1, ↓reduceIte]
      have hr : Real.rpow ((k : ℝ) / m) κ < Real.rpow (((k + 1 : ℕ) : ℝ) / m) κ :=
        Real.rpow_lt_rpow (by positivity)
          (div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hm_pos) hκ
      nlinarith [mul_pos hγ0 hba]
    · by_cases hk0 : k ≤ m
      · obtain rfl : k = m := by omega
        simp only [le_rfl, hk1, ↓reduceIte, div_self hm_pos.ne',
          show Real.rpow 1 κ = (1 : ℝ) ^ κ from rfl, Real.one_rpow]
        have hr : Real.rpow (((M - (k + 1) : ℕ) : ℝ) / ((M - k : ℕ) : ℝ)) κ < 1 := by
          simpa using Real.rpow_lt_rpow (by positivity)
            ((div_lt_one hMm_pos).mpr (Nat.cast_lt.mpr (by omega))) hκ
        nlinarith [mul_pos (sub_pos.mpr hγ1) hba]
      · simp only [hk0, hk1, ↓reduceIte]
        have hr : Real.rpow (((M - (k + 1) : ℕ) : ℝ) / ((M - m : ℕ) : ℝ)) κ <
            Real.rpow (((M - k : ℕ) : ℝ) / ((M - m : ℕ) : ℝ)) κ :=
          Real.rpow_lt_rpow (by positivity)
            (div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) hMm_pos) hκ
        nlinarith [mul_pos (sub_pos.mpr hγ1) hba]
  xHalf_zero := by
    simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, Nat.cast_zero, zero_div]
    rw [show Real.rpow 0 κ = (0 : ℝ) ^ κ from rfl, Real.zero_rpow hκ.ne']; ring
  xHalf_last := by
    simp only; split_ifs
    · omega
    · rw [Nat.sub_self, Nat.cast_zero, zero_div, show Real.rpow 0 κ = (0 : ℝ) ^ κ from rfl,
        Real.zero_rpow hκ.ne']; ring

/-- Interface node formula for `NonuniformGrid.graded`. -/
@[simp, grind =] theorem graded_xHalf (a b : ℝ) (hab : a < b) (M : ℕ) (hM : 2 ≤ M) (γ κ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hm1 : 1 ≤ Nat.floor (γ * M))
    (hm2 : Nat.floor (γ * M) + 1 ≤ M) (hκ : 0 < κ) (i : Fin (M + 1)) :
    (graded a b hab M hM γ κ hγ0 hγ1 hm1 hm2 hκ).xHalf i =
      let m := Nat.floor (γ * M)
      if i.1 ≤ m then a + γ * (b - a) * Real.rpow ((i.1 : ℝ) / m) κ else
        b - (1 - γ) * (b - a) * Real.rpow (((M - i.1 : ℕ) : ℝ) / ((M - m : ℕ) : ℝ)) κ := rfl

private lemma floor_half_two_mul (K : ℕ) : Nat.floor ((1 / 2 : ℝ) * ((2 * K : ℕ) : ℝ)) = K := by
  rw [show (1 / 2 : ℝ) * ((2 * K : ℕ) : ℝ) = (K : ℝ) by push_cast; ring, Nat.floor_natCast]

/-- When $\gamma = 1/2$, $\kappa = 1$, and $M = 2 K$ is even ($K \ge 1$), `NonuniformGrid.graded`
reduces to `NonuniformGrid.uniform`. -/
theorem graded_one_half_eq_uniform (a b : ℝ) (hab : a < b) (K : ℕ) (hK : 1 ≤ K) :
    graded a b hab (2 * K) (by omega) (1 / 2) 1 (by norm_num) (by norm_num)
      (by rw [floor_half_two_mul]; omega) (by rw [floor_half_two_mul]; omega)
      zero_lt_one = uniform a b hab (2 * K) (by omega) := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine NonuniformGrid.ext rfl rfl (funext fun i ↦ ?_)
  rw [graded_xHalf, uniform_xHalf]; dsimp only; rw [floor_half_two_mul]; split_ifs with hik
  · rw [show Real.rpow ((i.1 : ℝ) / (K : ℝ)) 1 = ((i.1 : ℝ) / (K : ℝ)) ^ (1 : ℝ) from rfl,
      Real.rpow_one]
    push_cast; field
  · rw [show Real.rpow (((2 * K - i.1 : ℕ) : ℝ) / ((2 * K - K : ℕ) : ℝ)) 1 =
        (((2 * K - i.1 : ℕ) : ℝ) / ((2 * K - K : ℕ) : ℝ)) ^ (1 : ℝ) from rfl,
      Real.rpow_one, Nat.cast_sub (Nat.le_of_lt_succ i.isLt),
      Nat.cast_sub (by omega : K ≤ 2 * K)]; push_cast; field

/-- Non-vacuity witness: `NonuniformGrid` admits genuinely nonuniform partitions with strictly
distinct cell widths, instantiated via `NonuniformGrid.graded` on $[0, 2]$ with $M = 4$,
$\gamma = 1/2$, and $\kappa = 2$. -/
theorem exists_nonuniformGrid_strictly_nonuniform :
    ∃ G : NonuniformGrid 4, G.cellSize ⟨0, by omega⟩ ≠ G.cellSize ⟨1, by omega⟩ := by
  refine ⟨graded 0 2 (by norm_num) 4 (by omega) (1 / 2) 2 (by norm_num) (by norm_num)
    (by rw [floor_half_two_mul 2]; omega) (by rw [floor_half_two_mul 2]; omega) (by norm_num),
    fun h ↦ ?_⟩
  rw [cellSize_apply, cellSize_apply, graded_xHalf, graded_xHalf, graded_xHalf, graded_xHalf] at h
  dsimp only at h; rw [floor_half_two_mul 2] at h
  simp_rw [Real.rpow_eq_pow] at h; norm_num at h

end NonuniformGrid

end Papers.arxiv_2312_10577
