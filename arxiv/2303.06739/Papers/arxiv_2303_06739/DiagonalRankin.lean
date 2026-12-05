/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Wenqiang Xu, Daodao Yang, "Extreme
   values of Dirichlet polynomials with multiplicative coefficients", arXiv:2303.06739 (v1),
   https://arxiv.org/abs/2303.06739. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06739.Defs

/-!
# Hough's Diagonal Parametrization and Rankin Reduction

Hough's coprime-GCD diagonal parametrization and Rankin-trick tail reduction for extreme values
of multiplicative Dirichlet polynomials (`main.tex`, Section 2,
lines 201–223).

## Main declarations

- `Papers.arxiv_2303_06739.sum_diag_eq_mul_ge_coprime_gcd`: injective coprime-GCD quadruple
  embedding into the diagonal sum `∑_{m, n ≤ N, a, b ≤ X, ma = nb} r(a) r(b)` (`\label{eqn: 2.8}`,
  line 205).
- `Papers.arxiv_2303_06739.sum_diag_eq_mul_ge_half_N`: explicit `(1 / 2) * N` diagonal
  parametrization lower bound (`\label{eqn: 2.8}`, line 206).
- `Papers.arxiv_2303_06739.sum_Icc_resonatorCoeff_sq_le_prod`: Euler-product upper bound for the
  truncated `L^2` sum of `Papers.arxiv_2303_06739.resonatorCoeff` (line 215).
- `Papers.arxiv_2303_06739.one_le_sum_Icc_resonatorCoeff_sq`: unit lower bound on the truncated
  `L^2` mass of `Papers.arxiv_2303_06739.resonatorCoeff` for `1 ≤ X`.
- `Papers.arxiv_2303_06739.half_diagonalMainTerm_sub_diagonalErrorTerm_le_ratio`: Rankin-trick
  comparison between `(1 / 2) * (diagonalMainTerm - diagonalErrorTerm)` and the diagonal ratio
  (`\label{eqn: mainterm}`, lines 216–223).
-/

public section

namespace Papers.arxiv_2303_06739

open AnalyticNumberTheory

/-! ### Diagonal Parametrization and Rankin Reduction -/

section DiagonalRankin

private lemma one_half_mul_le_floor_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    (1 / 2 : ℝ) * y ≤ (⌊y⌋₊ : ℝ) := by
  have hfloor1 : (1 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast (Nat.one_le_floor_iff y).mpr hy
  have hlt : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  linarith

private lemma max_rpow_sub_three_le_mul_rpow {x y α : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hα : 0 < α) :
    (max x y) ^ (α - 3) ≤ (x * y) ^ (α - 3 / 2 : ℝ) := by
  set m : ℝ := max x y
  have hm_ge1 : 1 ≤ m := hx.trans (le_max_left x y)
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm_ge1
  have hxy_pos : 0 < x * y := by positivity
  have hm_le_xy : m ≤ x * y := by
    rcases le_total x y with h | h
    · rw [show m = y from max_eq_right h]; exact le_mul_of_one_le_left (by positivity) hx
    · rw [show m = x from max_eq_left h]; exact le_mul_of_one_le_right (by positivity) hy
  have hxy_le_m2 : x * y ≤ m ^ 2 :=
    (mul_le_mul (le_max_left x y) (le_max_right x y) (by positivity) hm_pos.le).trans_eq
      (sq m).symm
  rcases le_total α (3 / 2 : ℝ) with hα_le | hα_ge
  · have hpow1 : (x * y) ^ ((3 / 2 : ℝ) - α) ≤ (m ^ 2) ^ ((3 / 2 : ℝ) - α) :=
      Real.rpow_le_rpow hxy_pos.le hxy_le_m2 (sub_nonneg.mpr hα_le)
    have hpow2 : (m ^ 2) ^ ((3 / 2 : ℝ) - α) = m ^ (3 - 2 * α) := by
      rw [← Real.rpow_natCast m 2, ← Real.rpow_mul hm_pos.le]; congr 1; ring
    have hpow3 : m ^ (3 - 2 * α) ≤ m ^ (3 - α) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos hxy_pos _) ((hpow2 ▸ hpow1).trans hpow3)
    rwa [← Real.rpow_neg hxy_pos.le, ← Real.rpow_neg hm_pos.le, neg_sub, neg_sub] at hinv
  · exact (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)).trans
      (Real.rpow_le_rpow hm_pos.le hm_le_xy (sub_nonneg.mpr hα_ge))

/-- Exact GCD parametrization lower bound (`\label{eqn: 2.8}`, line 205): for any nonnegative
coprime-multiplicative weight `r : ℕ → ℝ`, `N : ℕ`, and `X : ℝ`, the injective map
`(a', b', g, h) ↦ (h * b', h * a', a' * g, b' * g)` embeds the coprime GCD quadruple sum into the
diagonal sum `∑_{m, n ≤ N, a, b ≤ X, ma = nb} r(a) r(b)`. -/
theorem sum_diag_eq_mul_ge_coprime_gcd {r : ℕ → ℝ} (hr_nn : ∀ n : ℕ, 0 ≤ r n)
    (hr_cop : ∀ m n : ℕ, Nat.Coprime m n → r (m * n) = r m * r n) (N : ℕ) (X : ℝ) :
    ∑ a' ∈ Finset.Icc 1 ⌊X⌋₊, ∑ b' ∈ Finset.Icc 1 ⌊X⌋₊,
      (if Nat.Coprime a' b' then
        r a' * r b' *
          (∑ g ∈ (Finset.Icc 1 ⌊X / (max a' b' : ℝ)⌋₊).filter
              (fun g ↦ Nat.Coprime g (a' * b')),
            (r g) ^ 2) *
          (∑ _ ∈ Finset.Icc 1 ⌊(N : ℝ) / (max a' b' : ℝ)⌋₊, (1 : ℝ))
      else 0) ≤
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ∑ a ∈ Finset.Icc 1 ⌊X⌋₊, ∑ b ∈ Finset.Icc 1 ⌊X⌋₊,
          if m * a = n * b then r a * r b else 0 := by
  classical
  let I : Finset ℕ := Finset.Icc 1 ⌊X⌋₊; let J : Finset ℕ := Finset.Icc 1 N
  let P : Finset (ℕ × ℕ) := (I ×ˢ I).filter (fun p ↦ Nat.Coprime p.1 p.2)
  let G : ℕ × ℕ → Finset ℕ := fun p ↦
    (Finset.Icc 1 ⌊X / (max p.1 p.2 : ℝ)⌋₊).filter (fun g ↦ Nat.Coprime g (p.1 * p.2))
  let H : ℕ × ℕ → Finset ℕ := fun p ↦ Finset.Icc 1 ⌊(N : ℝ) / (max p.1 p.2 : ℝ)⌋₊
  let S_dom : Finset (Σ _ : ℕ × ℕ, ℕ × ℕ) := P.sigma (fun p ↦ G p ×ˢ H p)
  let S_cod : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((J ×ˢ J) ×ˢ (I ×ˢ I)).filter (fun z ↦ z.1.1 * z.2.1 = z.1.2 * z.2.2)
  let φ : (Σ _ : ℕ × ℕ, ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) :=
    fun x ↦ ((x.2.2 * x.1.2, x.2.2 * x.1.1), (x.1.1 * x.2.1, x.1.2 * x.2.1))
  let F : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun z ↦ r z.2.1 * r z.2.2
  have hlhs_eq : ∑ a' ∈ I, ∑ b' ∈ I, (if Nat.Coprime a' b' then
        r a' * r b' * (∑ g ∈ G (a', b'), (r g) ^ 2) * (∑ _ ∈ H (a', b'), (1 : ℝ)) else 0) =
      ∑ x ∈ S_dom, r x.1.1 * r x.1.2 * (r x.2.1) ^ 2 := by
    have hP : ∑ p ∈ I ×ˢ I, (if Nat.Coprime p.1 p.2 then
        r p.1 * r p.2 * (∑ g ∈ G p, (r g) ^ 2) * (∑ _ ∈ H p, (1 : ℝ)) else 0) =
      ∑ p ∈ P, r p.1 * r p.2 * (∑ g ∈ G p, (r g) ^ 2) * (∑ _ ∈ H p, (1 : ℝ)) :=
      (Finset.sum_filter (fun p : ℕ × ℕ ↦ Nat.Coprime p.1 p.2)
        (fun p ↦ r p.1 * r p.2 * (∑ g ∈ G p, (r g) ^ 2) * (∑ _ ∈ H p, (1 : ℝ)))).symm
    rw [Finset.sum_sigma, ← Finset.sum_product', hP]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp_rw [Finset.sum_product, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]; ring
  have hrhs_eq : ∑ m ∈ J, ∑ n ∈ J, ∑ a ∈ I, ∑ b ∈ I,
      (if m * a = n * b then r a * r b else 0) = ∑ z ∈ S_cod, F z := by
    simp_rw [S_cod, F, Finset.sum_filter, Finset.sum_product]
  have hmem : ∀ x ∈ S_dom, φ x ∈ S_cod := by
    rintro ⟨⟨a', b'⟩, ⟨g, h⟩⟩ hx
    rw [Finset.mem_sigma, Finset.mem_product] at hx; rcases hx with ⟨hp, hg, hh⟩
    dsimp only [P, G, H] at hp hg hh
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hg; rw [Finset.mem_Icc] at hh
    rcases hp with ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, _⟩; rcases hg with ⟨⟨hg1, hgX⟩, _⟩
    rcases hh with ⟨hh1, hhN⟩
    have hm_pos : (0 : ℝ) < (max a' b' : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by omega : 0 < 1) (le_trans ha1 (le_max_left _ _))
    have hh_le_real : ((h * max a' b' : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast; exact (le_div_iff₀ hm_pos).mp
        ((Nat.le_floor_iff' (Nat.pos_iff_ne_zero.mp hh1)).mp hhN)
    have hg_le : ((max a' b' * g : ℕ) : ℝ) ≤ X := by
      push_cast; rw [mul_comm]; exact (le_div_iff₀ hm_pos).mp
        ((Nat.le_floor_iff' (Nat.pos_iff_ne_zero.mp hg1)).mp hgX)
    have hh_le : h * max a' b' ≤ N := Nat.cast_le.mp hh_le_real
    simp only [S_cod, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, φ, J, I]
    refine ⟨⟨⟨⟨Nat.mul_pos hh1 hb1, (Nat.mul_le_mul_left h (le_max_right a' b')).trans hh_le⟩,
        ⟨Nat.mul_pos hh1 ha1, (Nat.mul_le_mul_left h (le_max_left a' b')).trans hh_le⟩⟩,
      ⟨⟨Nat.mul_pos ha1 hg1, Nat.le_floor ((Nat.cast_le.mpr
          (Nat.mul_le_mul_right g (le_max_left a' b'))).trans hg_le)⟩,
        ⟨Nat.mul_pos hb1 hg1, Nat.le_floor ((Nat.cast_le.mpr
          (Nat.mul_le_mul_right g (le_max_right a' b'))).trans hg_le)⟩⟩⟩, ?_⟩; ring
  have hinj : Set.InjOn φ (S_dom : Set (Σ _ : ℕ × ℕ, ℕ × ℕ)) := by
    rintro ⟨⟨a₁, b₁⟩, ⟨g₁, h₁⟩⟩ hx ⟨⟨a₂, b₂⟩, ⟨g₂, h₂⟩⟩ hy hxy
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter,
      Finset.mem_Icc, S_dom, P, G, H, I] at hx hy
    rcases hx with ⟨⟨⟨⟨ha1x, _⟩, _⟩, hcop_x⟩, ⟨_, ⟨hh1x, _⟩⟩⟩
    rcases hy with ⟨⟨⟨⟨ha1y, _⟩, _⟩, hcop_y⟩, ⟨_, ⟨hh1y, _⟩⟩⟩
    have h1 : h₁ * b₁ = h₂ * b₂ := congrArg (fun z ↦ z.1.1) hxy
    have h2 : h₁ * a₁ = h₂ * a₂ := congrArg (fun z ↦ z.1.2) hxy
    have h3 : a₁ * g₁ = a₂ * g₂ := congrArg (fun z ↦ z.2.1) hxy
    have hgcd : h₁ = h₂ := by
      have gx : Nat.gcd (h₁ * b₁) (h₁ * a₁) = h₁ := by
        rw [Nat.gcd_mul_left, hcop_x.symm.gcd_eq_one, mul_one]
      have gy : Nat.gcd (h₂ * b₂) (h₂ * a₂) = h₂ := by
        rw [Nat.gcd_mul_left, hcop_y.symm.gcd_eq_one, mul_one]
      rw [← gx, h1, h2, gy]
    have ha_eq : a₁ = a₂ := Nat.mul_left_cancel (by omega) (hgcd ▸ h2)
    have hb_eq : b₁ = b₂ := Nat.mul_left_cancel (by omega) (hgcd ▸ h1)
    have hg_eq : g₁ = g₂ := Nat.mul_left_cancel (by omega) (ha_eq ▸ h3)
    subst ha_eq hb_eq hg_eq hgcd; rfl
  have hval : ∀ x ∈ S_dom, r x.1.1 * r x.1.2 * (r x.2.1) ^ 2 = F (φ x) := fun x hx ↦ by
    have hcop_g := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx).2).1).2
    dsimp only [F, φ]; rw [hr_cop _ _ (hcop_g.coprime_dvd_right (dvd_mul_right _ _)).symm,
      hr_cop _ _ (hcop_g.coprime_dvd_right (dvd_mul_left _ _)).symm]; ring
  rw [hlhs_eq, hrhs_eq]
  exact ((Finset.sum_congr rfl hval).trans (Finset.sum_image hinj).symm).trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem) fun _ _ _ ↦
      mul_nonneg (hr_nn _) (hr_nn _))

/-- Explicit `(1 / 2) * N` diagonal parametrization lower bound (`\label{eqn: 2.8}`, line 206):
for any nonnegative coprime-multiplicative weight `r : ℕ → ℝ`, `1 ≤ N`, and `0 ≤ X`,
`(1 / 2 : ℝ) * N * ∑_{a', b' ≤ min(X, N), (a', b') = 1} ... ≤ ∑_{m, n ≤ N, a, b ≤ X, ma = nb} ...`.
-/
theorem sum_diag_eq_mul_ge_half_N {r : ℕ → ℝ} (hr_nn : ∀ n : ℕ, 0 ≤ r n)
    (hr_cop : ∀ m n : ℕ, Nat.Coprime m n → r (m * n) = r m * r n)
    {N : ℕ} (hN : 1 ≤ N) {X : ℝ} (hX : 0 ≤ X) :
    (1 / 2 : ℝ) * (N : ℝ) *
      ∑ a' ∈ Finset.Icc 1 ⌊min X (N : ℝ)⌋₊, ∑ b' ∈ Finset.Icc 1 ⌊min X (N : ℝ)⌋₊,
        (if Nat.Coprime a' b' then
          r a' * r b' * ((a' : ℝ) * (b' : ℝ)) / ((max a' b' : ℝ) ^ 3) *
            ∑ g ∈ (Finset.Icc 1 ⌊X / (max a' b' : ℝ)⌋₊).filter
                (fun g ↦ Nat.Coprime g (a' * b')),
              (r g) ^ 2
        else 0) ≤
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ∑ a ∈ Finset.Icc 1 ⌊X⌋₊, ∑ b ∈ Finset.Icc 1 ⌊X⌋₊,
          if m * a = n * b then r a * r b else 0 := by
  have hgcd := sum_diag_eq_mul_ge_coprime_gcd hr_nn hr_cop N X
  let Iz : Finset ℕ := Finset.Icc 1 ⌊min X (N : ℝ)⌋₊; let IX : Finset ℕ := Finset.Icc 1 ⌊X⌋₊
  have hsub_icc : Iz ⊆ IX := Finset.Icc_subset_Icc_right (Nat.floor_mono (min_le_left X (N : ℝ)))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmin_nn : 0 ≤ min X (N : ℝ) := le_min hX hN_pos.le
  let G := fun a' b' : ℕ ↦
    (Finset.Icc 1 ⌊X / (max a' b' : ℝ)⌋₊).filter (fun g ↦ Nat.Coprime g (a' * b'))
  have hstep1 :
      (1 / 2 : ℝ) * (N : ℝ) * ∑ a' ∈ Iz, ∑ b' ∈ Iz, (if Nat.Coprime a' b' then
          r a' * r b' * ((a' : ℝ) * (b' : ℝ)) / ((max a' b' : ℝ) ^ 3) * ∑ g ∈ G a' b', (r g) ^ 2
        else 0) ≤
      ∑ a' ∈ Iz, ∑ b' ∈ Iz, (if Nat.Coprime a' b' then
          r a' * r b' * (∑ g ∈ G a' b', (r g) ^ 2) *
            ∑ _ ∈ Finset.Icc 1 ⌊(N : ℝ) / (max a' b' : ℝ)⌋₊, (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a' ha' ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b' hb' ↦ ?_
    by_cases hcop : Nat.Coprime a' b'
    · rw [ite_eq_left hcop, ite_eq_left hcop]
      have ha'_icc := Finset.mem_Icc.mp ha'; have hb'_icc := Finset.mem_Icc.mp hb'
      have hm_pos : (0 : ℝ) < (max a' b' : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by omega : 0 < 1) (le_trans ha'_icc.1 (le_max_left _ _))
      have hm_le_N : (max a' b' : ℝ) ≤ (N : ℝ) := max_le
        (((Nat.cast_le.mpr ha'_icc.2).trans (Nat.floor_le hmin_nn)).trans (min_le_right _ _))
        (((Nat.cast_le.mpr hb'_icc.2).trans (Nat.floor_le hmin_nn)).trans (min_le_right _ _))
      have hsum_h : (1 / 2 : ℝ) * ((N : ℝ) / (max a' b' : ℝ)) ≤
          ∑ _ ∈ Finset.Icc 1 ⌊(N : ℝ) / (max a' b' : ℝ)⌋₊, (1 : ℝ) := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_one_sub_one, nsmul_eq_mul, mul_one]
        exact one_half_mul_le_floor_of_one_le ((one_le_div hm_pos).mpr hm_le_N)
      have hab_le : ((a' : ℝ) * (b' : ℝ)) / ((max a' b' : ℝ) ^ 3) ≤ 1 / (max a' b' : ℝ) := by
        have hmul_le : (a' : ℝ) * (b' : ℝ) ≤ (max a' b' : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul (by exact_mod_cast le_max_left a' b')
            (by exact_mod_cast le_max_right a' b') (Nat.cast_nonneg _) hm_pos.le
        exact (div_le_div_of_nonneg_right hmul_le (by positivity)).trans_eq
          (by field_simp [hm_pos.ne'])
      have hcore_le : (1 / 2 : ℝ) * (N : ℝ) * (((a' : ℝ) * (b' : ℝ)) / ((max a' b' : ℝ) ^ 3)) ≤
          ∑ _ ∈ Finset.Icc 1 ⌊(N : ℝ) / (max a' b' : ℝ)⌋₊, (1 : ℝ) :=
        ((mul_le_mul_of_nonneg_left hab_le (mul_pos (by positivity) hN_pos).le).trans_eq
          (by ring)).trans hsum_h
      have hrG_nn : 0 ≤ r a' * r b' * ∑ g ∈ G a' b', (r g) ^ 2 :=
        mul_nonneg (mul_nonneg (hr_nn a') (hr_nn b')) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      calc
        _ = ((1 / 2 : ℝ) * (N : ℝ) * (((a' : ℝ) * (b' : ℝ)) / ((max a' b' : ℝ) ^ 3))) *
              (r a' * r b' * ∑ g ∈ G a' b', (r g) ^ 2) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hcore_le hrG_nn).trans_eq (by ring)
    · rw [ite_eq_right hcop, ite_eq_right hcop, mul_zero]
  have hnn : ∀ a' b' : ℕ, 0 ≤ (if Nat.Coprime a' b' then r a' * r b' * (∑ g ∈ G a' b', (r g) ^ 2) *
      ∑ _ ∈ Finset.Icc 1 ⌊(N : ℝ) / (max a' b' : ℝ)⌋₊, (1 : ℝ) else 0) := fun a' b' ↦ by
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hr_nn a') (hr_nn b'))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ zero_le_one)
    · exact le_rfl
  exact hstep1.trans (((Finset.sum_le_sum fun a' _ ↦
    Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun b' _ _ ↦ hnn a' b').trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun a' _ _ ↦
      Finset.sum_nonneg fun b' _ ↦ hnn a' b')).trans hgcd)

/-- Euler-product upper bound (line 215): for every `X : ℝ`, the truncated `L^2` sum
`∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (Papers.arxiv_2303_06739.resonatorCoeff X n) ^ 2` is at most
`∏ p ∈ Papers.arxiv_2303_06739.resonatorPrimes X,
(1 + (Papers.arxiv_2303_06739.resonatorPrimeCoeff X p) ^ 2)`. -/
theorem sum_Icc_resonatorCoeff_sq_le_prod (X : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (resonatorCoeff X n) ^ 2 ≤
      ∏ p ∈ resonatorPrimes X, (1 + (resonatorPrimeCoeff X p) ^ 2) := by
  rw [← sum_sqfreeNumbersOfPrimes_resonatorCoeff_sq X]
  let I : Finset ℕ := Finset.Icc 1 ⌊X⌋₊
  let S : Finset ℕ := sqfreeNumbersOfPrimes (resonatorPrimes X)
  have heq : ∑ n ∈ I, (resonatorCoeff X n) ^ 2 = ∑ n ∈ I ∩ S, (resonatorCoeff X n) ^ 2 := by
    refine (Finset.sum_subset Finset.inter_subset_left fun n hnI hnot ↦ ?_).symm
    have hnS : n ∉ S := fun h ↦ hnot (Finset.mem_inter.mpr ⟨hnI, h⟩)
    rw [resonatorCoeff_eq_zero_of_notMem_sqfreeNumbersOfPrimes X hnS, zero_pow two_ne_zero]
  rw [heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ sq_nonneg _

/-- Positivity lower bound on the truncated `L^2` mass of
`Papers.arxiv_2303_06739.resonatorCoeff`: for `1 ≤ X`,
`1 ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (Papers.arxiv_2303_06739.resonatorCoeff X n) ^ 2`. -/
theorem one_le_sum_Icc_resonatorCoeff_sq {X : ℝ} (hX : 1 ≤ X) :
    1 ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (resonatorCoeff X n) ^ 2 := by
  have h1_mem : 1 ∈ Finset.Icc 1 ⌊X⌋₊ :=
    Finset.mem_Icc.mpr ⟨le_rfl, (Nat.one_le_floor_iff X).mpr hX⟩
  exact (show (1 : ℝ) = (resonatorCoeff X 1) ^ 2 by rw [resonatorCoeff_one, one_pow]).trans_le
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) h1_mem)

private lemma filter_coprime_resonatorCoeff_sq_sum (X : ℝ) (a' b' : ℕ)
    (ha' : 1 ≤ a') (hb' : 1 ≤ b') :
    (∑ g ∈ (sqfreeNumbersOfPrimes (resonatorPrimes X)).filter (fun g ↦ Nat.Coprime g (a' * b')),
        (resonatorCoeff X g) ^ 2) /
      ∏ p ∈ resonatorPrimes X, (1 + (resonatorPrimeCoeff X p) ^ 2) =
      (∏ p ∈ (a' * b').primeFactors, (1 + (resonatorPrimeCoeff X p) ^ 2))⁻¹ := by
  let P := resonatorPrimes X
  have hP : ∀ p ∈ P, p.Prime := fun _ hp ↦ prime_of_mem_resonatorPrimes hp
  let P' := P.filter (fun p ↦ ¬ p ∣ a' * b')
  have hP' : ∀ p ∈ P', p.Prime := fun p hp ↦ hP p (Finset.mem_filter.mp hp).1
  have hSF_mem : (sqfreeNumbersOfPrimes P).filter (fun g ↦ Nat.Coprime g (a' * b')) =
      sqfreeNumbersOfPrimes P' := by
    ext g
    rw [Finset.mem_filter, mem_sqfreeNumbersOfPrimes_iff hP, mem_sqfreeNumbersOfPrimes_iff hP']
    constructor
    · rintro ⟨⟨hg_sq, hg_P⟩, hg_cop⟩
      refine ⟨hg_sq, fun p hp ↦ Finset.mem_filter.mpr ⟨hg_P p hp, fun hdvd ↦ ?_⟩⟩
      have hp_dvd : p ∣ Nat.gcd g (a' * b') := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hdvd
      rw [hg_cop.gcd_eq_one] at hp_dvd
      exact (Nat.prime_of_mem_primeFactors hp).ne_one (Nat.dvd_one.mp hp_dvd)
    · rintro ⟨hg_sq, hg_P'⟩
      refine ⟨⟨hg_sq, fun p hp ↦ (Finset.mem_filter.mp (hg_P' p hp)).1⟩, ?_⟩
      by_contra hnot; obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hnot
      exact (Finset.mem_filter.mp (hg_P' p (Nat.mem_primeFactors.mpr
        ⟨hp_prime, hp_dvd.trans (Nat.gcd_dvd_left _ _), hg_sq.ne_zero⟩))).2
        (hp_dvd.trans (Nat.gcd_dvd_right _ _))
  have hSF_eq : ∑ g ∈ (sqfreeNumbersOfPrimes P).filter (fun g ↦ Nat.Coprime g (a' * b')),
      (resonatorCoeff X g) ^ 2 = ∏ p ∈ P', (1 + (resonatorPrimeCoeff X p) ^ 2) := by
    rw [hSF_mem]
    have hsq_eq : ∀ g ∈ sqfreeNumbersOfPrimes P', (resonatorCoeff X g) ^ 2 =
        sqfreeMultR (fun p ↦ (resonatorPrimeCoeff X p) ^ 2) g := fun g hg ↦ by
      have hsq := squarefree_of_mem_sqfreeNumbersOfPrimes hP' hg
      rw [resonatorCoeff_def, sqfreeMultR_def, ite_eq_left hsq, sqfreeMultR_def, ite_eq_left hsq,
        Finset.prod_pow]
    rw [Finset.sum_congr rfl hsq_eq, sum_sqfreeNumbersOfPrimes_sqfreeMultR hP']
  have hP_part : (∏ p ∈ P.filter (fun p ↦ p ∣ a' * b'), (1 + (resonatorPrimeCoeff X p) ^ 2)) *
      (∏ p ∈ P', (1 + (resonatorPrimeCoeff X p) ^ 2)) =
      ∏ p ∈ P, (1 + (resonatorPrimeCoeff X p) ^ 2) :=
    Finset.prod_filter_mul_prod_filter_not P (fun p ↦ p ∣ a' * b')
      (fun p ↦ 1 + (resonatorPrimeCoeff X p) ^ 2)
  have hP_dvd_eq : ∏ p ∈ P.filter (fun p ↦ p ∣ a' * b'), (1 + (resonatorPrimeCoeff X p) ^ 2) =
      ∏ p ∈ (a' * b').primeFactors, (1 + (resonatorPrimeCoeff X p) ^ 2) := by
    have hsub : P.filter (fun p ↦ p ∣ a' * b') ⊆ (a' * b').primeFactors := fun p hp ↦ by
      rw [Finset.mem_filter] at hp
      exact Nat.mem_primeFactors.mpr ⟨hP p hp.1, hp.2, (Nat.mul_pos ha' hb').ne'⟩
    refine Finset.prod_subset hsub fun p hp_mem hp_not ↦ ?_
    have hp_not_P : p ∉ P := fun hpP ↦
      hp_not (Finset.mem_filter.mpr ⟨hpP, Nat.dvd_of_mem_primeFactors hp_mem⟩)
    rw [resonatorPrimeCoeff_eq_zero_of_notMem hp_not_P, zero_pow two_ne_zero, add_zero]
  have hprod_ne : ∏ p ∈ P.filter (fun p ↦ p ∣ a' * b'),
      (1 + (resonatorPrimeCoeff X p) ^ 2) ≠ 0 := (Finset.prod_pos fun _ _ ↦ by positivity).ne'
  rw [hSF_eq, ← hP_dvd_eq, ← hP_part]; field_simp [hprod_ne]

private lemma coprime_resonatorCoeff_sq_tail_lb {X α : ℝ} (hX : 0 < X) (hα : 0 < α)
    {a' b' : ℕ} (ha' : 1 ≤ a') (hb' : 1 ≤ b') :
    let P := resonatorPrimes X
    let Eprod := ∏ p ∈ P, (1 + (resonatorPrimeCoeff X p) ^ 2)
    (∏ p ∈ (a' * b').primeFactors, (1 + (resonatorPrimeCoeff X p) ^ 2))⁻¹ -
      Eprod⁻¹ * (X ^ (-α) * (max a' b' : ℝ) ^ α *
        ∑ g ∈ (sqfreeNumbersOfPrimes P).filter (fun g ↦ Nat.Coprime g (a' * b')),
          (resonatorCoeff X g) ^ 2 * (g : ℝ) ^ α) ≤
    (∑ g ∈ (Finset.Icc 1 ⌊X / (max a' b' : ℝ)⌋₊).filter (fun g ↦ Nat.Coprime g (a' * b')),
      (resonatorCoeff X g) ^ 2) / Eprod := by
  dsimp only; let P : Finset ℕ := resonatorPrimes X
  have hP : ∀ p ∈ P, p.Prime := fun _ hp ↦ prime_of_mem_resonatorPrimes hp
  let Eprod : ℝ := ∏ p ∈ P, (1 + (resonatorPrimeCoeff X p) ^ 2)
  have hEprod_pos : 0 < Eprod := Finset.prod_pos fun _ _ ↦ by positivity
  have hm_pos : (0 : ℝ) < (max a' b' : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < 1) (le_trans ha' (le_max_left _ _))
  have hXm_pos : 0 < X / (max a' b' : ℝ) := div_pos hX hm_pos
  let A := (Finset.Icc 1 ⌊X / (max a' b' : ℝ)⌋₊).filter (fun g ↦ Nat.Coprime g (a' * b'))
  let SF := (sqfreeNumbersOfPrimes P).filter (fun g ↦ Nat.Coprime g (a' * b'))
  let SF_le := SF.filter (fun g : ℕ ↦ (g : ℝ) ≤ X / (max a' b' : ℝ))
  let SF_gt := SF.filter (fun g : ℕ ↦ X / (max a' b' : ℝ) < (g : ℝ))
  have hG_eq : ∑ g ∈ A, (resonatorCoeff X g) ^ 2 = ∑ g ∈ SF_le, (resonatorCoeff X g) ^ 2 := by
    have h1 : ∑ g ∈ A, (resonatorCoeff X g) ^ 2 = ∑ g ∈ A ∩ SF_le, (resonatorCoeff X g) ^ 2 := by
      refine (Finset.sum_subset Finset.inter_subset_left fun g hgA hgn ↦ ?_).symm
      have hg_le : (g : ℝ) ≤ X / (max a' b' : ℝ) :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hgA).1).2).trans
          (Nat.floor_le hXm_pos.le)
      have hg_not_sq : g ∉ sqfreeNumbersOfPrimes P := fun hsq ↦ hgn (Finset.mem_inter.mpr
        ⟨hgA, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hsq, (Finset.mem_filter.mp hgA).2⟩, hg_le⟩⟩)
      rw [resonatorCoeff_eq_zero_of_notMem_sqfreeNumbersOfPrimes X hg_not_sq, zero_pow two_ne_zero]
    have h2 : ∑ g ∈ SF_le, (resonatorCoeff X g) ^ 2 =
        ∑ g ∈ A ∩ SF_le, (resonatorCoeff X g) ^ 2 := by
      refine (Finset.sum_subset Finset.inter_subset_right fun g hgS hgn ↦ ?_).symm
      exfalso; apply hgn; refine Finset.mem_inter.mpr ⟨?_, hgS⟩
      have hgSF := (Finset.mem_filter.mp hgS).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨pos_of_mem_sqfreeNumbersOfPrimes hP (Finset.mem_filter.mp hgSF).1,
          Nat.le_floor (Finset.mem_filter.mp hgS).2⟩, (Finset.mem_filter.mp hgSF).2⟩
    rw [h1, h2]
  have hsplit_SF : ∑ g ∈ SF_le, (resonatorCoeff X g) ^ 2 =
      ∑ g ∈ SF, (resonatorCoeff X g) ^ 2 - ∑ g ∈ SF_gt, (resonatorCoeff X g) ^ 2 := by
    have hpart := Finset.sum_filter_add_sum_filter_not SF
      (fun g : ℕ ↦ (g : ℝ) ≤ X / (max a' b' : ℝ)) (fun g ↦ (resonatorCoeff X g) ^ 2)
    rw [show SF.filter (fun g : ℕ ↦ ¬ (g : ℝ) ≤ X / (max a' b' : ℝ)) = SF_gt by
      ext g; simp [SF_gt]] at hpart; linarith
  have htail_le : ∑ g ∈ SF_gt, (resonatorCoeff X g) ^ 2 ≤
      X ^ (-α) * (max a' b' : ℝ) ^ α * ∑ g ∈ SF, (resonatorCoeff X g) ^ 2 * (g : ℝ) ^ α := by
    have hterm : ∀ g ∈ SF_gt, (resonatorCoeff X g) ^ 2 ≤
        (X / (max a' b' : ℝ)) ^ (-α) * ((resonatorCoeff X g) ^ 2 * (g : ℝ) ^ α) := fun g hg ↦ by
      have hone_le : 1 ≤ (X / (max a' b' : ℝ)) ^ (-α) * (g : ℝ) ^ α := by
        rw [Real.rpow_neg hXm_pos.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hXm_pos α)]
        exact Real.rpow_le_rpow hXm_pos.le (Finset.mem_filter.mp hg).2.le hα.le
      exact (le_mul_of_one_le_right (sq_nonneg _) hone_le).trans_eq (by ring)
    have hdiv_rpow : (X / (max a' b' : ℝ)) ^ (-α) = X ^ (-α) * (max a' b' : ℝ) ^ α := by
      rw [Real.div_rpow hX.le hm_pos.le, Real.rpow_neg hX.le, Real.rpow_neg hm_pos.le,
        div_eq_mul_inv, inv_inv]
    exact ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (Real.rpow_nonneg hXm_pos.le _)).trans_eq (by rw [hdiv_rpow]))
  change _ ≤ (∑ g ∈ A, (resonatorCoeff X g) ^ 2) / Eprod
  rw [hG_eq, hsplit_SF, sub_div, filter_coprime_resonatorCoeff_sq_sum X a' b' ha' hb']
  have htail_div := div_le_div_of_nonneg_right htail_le hEprod_pos.le
  dsimp only [P, Eprod] at htail_div ⊢; conv_rhs at htail_div => rw [div_eq_inv_mul]
  linarith

/-- Rankin-trick comparison between
`Papers.arxiv_2303_06739.diagonalMainTerm - Papers.arxiv_2303_06739.diagonalErrorTerm` and the
diagonal ratio: for `1 ≤ X`, `0 < α`, and `1 ≤ N`,
`(1 / 2 : ℝ) * (diagonalMainTerm X (N : ℝ) - diagonalErrorTerm X (N : ℝ) α)` is at most
`((1 / (N : ℝ)) * ∑_{m, n ≤ N, a, b ≤ X, ma = nb} r(a) r(b)) / ∑_{n ≤ X} r(n)^2`. -/
theorem half_diagonalMainTerm_sub_diagonalErrorTerm_le_ratio {X α : ℝ} (hX : 1 ≤ X)
    (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) :
    (1 / 2 : ℝ) * (diagonalMainTerm X (N : ℝ) - diagonalErrorTerm X (N : ℝ) α) ≤
      ((1 / (N : ℝ)) *
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ∑ a ∈ Finset.Icc 1 ⌊X⌋₊, ∑ b ∈ Finset.Icc 1 ⌊X⌋₊,
            if m * a = n * b then resonatorCoeff X a * resonatorCoeff X b else 0) /
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (resonatorCoeff X n) ^ 2 := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let P : Finset ℕ := resonatorPrimes X
  let Eprod : ℝ := ∏ p ∈ P, (1 + (resonatorPrimeCoeff X p) ^ 2)
  have hEprod_pos : 0 < Eprod := Finset.prod_pos fun _ _ ↦ by positivity
  let S : ℝ := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (resonatorCoeff X n) ^ 2
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (one_le_sum_Icc_resonatorCoeff_sq hX)
  have hS_le : S ≤ Eprod := sum_Icc_resonatorCoeff_sq_le_prod X
  let Iz : Finset ℕ := Finset.Icc 1 ⌊min X (N : ℝ)⌋₊
  let G := fun a' b' : ℕ ↦
    (Finset.Icc 1 ⌊X / (max a' b' : ℝ)⌋₊).filter (fun g ↦ Nat.Coprime g (a' * b'))
  let w : ℕ → ℕ → ℝ := fun a' b' ↦
    resonatorCoeff X a' * resonatorCoeff X b' * ((a' : ℝ) * (b' : ℝ)) / ((max a' b' : ℝ) ^ 3)
  let M_g : ℝ := ∑ a' ∈ Iz, ∑ b' ∈ Iz,
    if Nat.Coprime a' b' then w a' b' * ∑ g ∈ G a' b', (resonatorCoeff X g) ^ 2 else 0
  let M_div : ℝ := ∑ a' ∈ Iz, ∑ b' ∈ Iz,
    if Nat.Coprime a' b' then w a' b' * ((∑ g ∈ G a' b', (resonatorCoeff X g) ^ 2) / Eprod) else 0
  have hdivN : (1 / 2 : ℝ) * M_g ≤ (1 / (N : ℝ)) *
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 ⌊X⌋₊,
        ∑ b ∈ Finset.Icc 1 ⌊X⌋₊,
          if m * a = n * b then resonatorCoeff X a * resonatorCoeff X b else 0 := by
    have hmul := mul_le_mul_of_nonneg_left
      (sum_diag_eq_mul_ge_half_N (resonatorCoeff_nonneg X)
        (fun _ _ h ↦ resonatorCoeff_mul_of_coprime X h) hN hX_pos.le)
      (div_nonneg zero_le_one hN_pos.le)
    dsimp only [M_g, w, Iz, G]; refine le_trans (le_of_eq ?_) hmul; field_simp [hN_pos.ne']
  have hdivS : (1 / 2 : ℝ) * M_div ≤ ((1 / (N : ℝ)) *
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 ⌊X⌋₊,
        ∑ b ∈ Finset.Icc 1 ⌊X⌋₊,
          if m * a = n * b then resonatorCoeff X a * resonatorCoeff X b else 0) / S := by
    have hMg_nn : 0 ≤ (1 / 2 : ℝ) * M_g := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ by
        split_ifs
        · exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (resonatorCoeff_nonneg X a')
            (resonatorCoeff_nonneg X b')) (by positivity)) (by positivity))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        · exact le_rfl)
    have hMdiv_eq : (1 / 2 : ℝ) * M_div = ((1 / 2 : ℝ) * M_g) * Eprod⁻¹ := by
      have hterm : ∀ a' b', (if Nat.Coprime a' b' then
          w a' b' * ((∑ g ∈ G a' b', (resonatorCoeff X g) ^ 2) / Eprod) else 0) =
          (if Nat.Coprime a' b' then w a' b' * ∑ g ∈ G a' b', (resonatorCoeff X g) ^ 2 else 0) *
            Eprod⁻¹ := fun a' b' ↦ by split_ifs <;> ring
      dsimp only [M_div, M_g]; simp_rw [hterm, ← Finset.sum_mul, mul_assoc]
    rw [hMdiv_eq, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ hS_pos hS_le) hMg_nn).trans
      (mul_le_mul_of_nonneg_right hdivN (inv_nonneg.mpr hS_pos.le))
  have hmain_comb : diagonalMainTerm X (N : ℝ) - diagonalErrorTerm X (N : ℝ) α ≤ M_div := by
    rw [diagonalMainTerm_def, diagonalErrorTerm_tsum_eq_finset_sum]
    let SFg : ℕ → ℕ → Finset ℕ := fun a' b' ↦
      (sqfreeNumbersOfPrimes P).filter (fun g ↦ Nat.Coprime g (a' * b'))
    let d_wt : ℕ → ℕ → ℝ := fun a' b' ↦ resonatorCoeff X a' * resonatorCoeff X b' *
      ((((a' : ℝ) * (b' : ℝ)) ^ (1 + α)) / (((a' : ℝ) * (b' : ℝ)) ^ (3 / 2 : ℝ)))
    have hE_pull : Eprod⁻¹ * X ^ (-α) * ∑ a' ∈ Iz, ∑ b' ∈ Iz, (if Nat.Coprime a' b' then
          d_wt a' b' * ∑ g ∈ SFg a' b', (resonatorCoeff X g) ^ 2 * (g : ℝ) ^ α else 0) =
        ∑ a' ∈ Iz, ∑ b' ∈ Iz, (if Nat.Coprime a' b' then d_wt a' b' * (Eprod⁻¹ * (X ^ (-α) *
          ∑ g ∈ SFg a' b', (resonatorCoeff X g) ^ 2 * (g : ℝ) ^ α)) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ ↦ ?_; split_ifs <;> ring
    dsimp only [M_div]; rw [hE_pull, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun a' ha' ↦ ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun b' hb' ↦ ?_
    by_cases hcop : Nat.Coprime a' b'
    · rw [ite_eq_left hcop, ite_eq_left hcop, ite_eq_left hcop]
      have ha'_icc := Finset.mem_Icc.mp ha'; have hb'_icc := Finset.mem_Icc.mp hb'
      have ha'_pos : (0 : ℝ) < (a' : ℝ) := by exact_mod_cast ha'_icc.1
      have hb'_pos : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast hb'_icc.1
      have hxy_pos : 0 < (a' : ℝ) * (b' : ℝ) := mul_pos ha'_pos hb'_pos
      have hm_pos : (0 : ℝ) < max (a' : ℝ) (b' : ℝ) := lt_of_lt_of_le ha'_pos (le_max_left _ _)
      have hmax_rpow : ((a' : ℝ) * (b' : ℝ)) / ((max a' b' : ℝ) ^ 3) * (max a' b' : ℝ) ^ α ≤
          (((a' : ℝ) * (b' : ℝ)) ^ (1 + α)) / (((a' : ℝ) * (b' : ℝ)) ^ (3 / 2 : ℝ)) := by
        rw [show ((a' : ℝ) * (b' : ℝ)) / ((max a' b' : ℝ) ^ 3) * (max a' b' : ℝ) ^ α =
              ((a' : ℝ) * (b' : ℝ)) * (max (a' : ℝ) (b' : ℝ)) ^ (α - 3) by
            rw [Real.rpow_sub hm_pos, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            ring,
          show (((a' : ℝ) * (b' : ℝ)) ^ (1 + α)) / (((a' : ℝ) * (b' : ℝ)) ^ (3 / 2 : ℝ)) =
              ((a' : ℝ) * (b' : ℝ)) * ((a' : ℝ) * (b' : ℝ)) ^ (α - 3 / 2 : ℝ) by
            rw [← Real.rpow_sub hxy_pos, show 1 + α - (3 / 2 : ℝ) = 1 + (α - 3 / 2) by ring,
              Real.rpow_add hxy_pos, Real.rpow_one]]
        exact mul_le_mul_of_nonneg_left (max_rpow_sub_three_le_mul_rpow
          (by exact_mod_cast ha'_icc.1) (by exact_mod_cast hb'_icc.1) hα) hxy_pos.le
      have hr_nn : 0 ≤ resonatorCoeff X a' * resonatorCoeff X b' :=
        mul_nonneg (resonatorCoeff_nonneg X a') (resonatorCoeff_nonneg X b')
      have hSF_nn : 0 ≤ Eprod⁻¹ * (X ^ (-α) *
          ∑ g ∈ SFg a' b', (resonatorCoeff X g) ^ 2 * (g : ℝ) ^ α) :=
        mul_nonneg (inv_nonneg.mpr hEprod_pos.le) (mul_nonneg (Real.rpow_nonneg hX_pos.le _)
          (Finset.sum_nonneg fun _ _ ↦ by positivity))
      have hE_mono : w a' b' * (Eprod⁻¹ * (X ^ (-α) * (max a' b' : ℝ) ^ α *
            ∑ g ∈ SFg a' b', (resonatorCoeff X g) ^ 2 * (g : ℝ) ^ α)) ≤
          d_wt a' b' * (Eprod⁻¹ * (X ^ (-α) *
            ∑ g ∈ SFg a' b', (resonatorCoeff X g) ^ 2 * (g : ℝ) ^ α)) := by
        dsimp only [w, d_wt]
        exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_rpow hr_nn)
          hSF_nn).trans_eq (by ring)).trans_eq' (by ring)
      have hw_nn : 0 ≤ w a' b' := by
        dsimp only [w]; exact div_nonneg (mul_nonneg hr_nn hxy_pos.le) (pow_pos hm_pos 3).le
      have hG_scaled := mul_le_mul_of_nonneg_left
        (coprime_resonatorCoeff_sq_tail_lb hX_pos hα ha'_icc.1 hb'_icc.1) hw_nn
      rw [mul_sub, ← div_eq_mul_inv (w a' b')] at hG_scaled
      dsimp only [w, d_wt, SFg] at hG_scaled hE_mono; linarith
    · rw [ite_eq_right hcop, ite_eq_right hcop, ite_eq_right hcop, sub_zero]
  exact (mul_le_mul_of_nonneg_left hmain_comb (by positivity)).trans hdivS

end DiagonalRankin

end Papers.arxiv_2303_06739
