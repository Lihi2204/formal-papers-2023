module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Watanabe, "On the calculation of
   the ramified Siegel series", arXiv:2302.04429, https://arxiv.org/abs/2302.04429, DOI:
   https://doi.org/10.1007/s40993-026-00708-3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04429.DegreeThreeZeroMain

/-!
# Explicit Degree-Three Siegel Series: Theorem 6.3 at $d = 0$ ($e_1 + e_2$ Odd)

This module proves Theorem 6.3 at $n = 3$, $d = 0$ when $e_1 + e_2$ is odd
(`explicitSiegelSeriesChi_three_odd_zero_mul` and `explicitSiegelSeriesChi_three_odd_zero`) for
Masahiro Watanabe, *On the calculation of the ramified Siegel series* (`arXiv:2302.04429`), under
standard Lean axioms, building on `Papers.arxiv_2302_04429.DegreeThreeZeroMain`.

## Main declarations

- `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_three_odd_zero_mul`: cleared-denominator
  evaluation of $(1 - q^{-2s-1})(1 - q^{-2s})(1 - q^{-2s+1}) \mathrm{Wh}_{3, 0}(B, s)^\chi$ for
  $e_1 + e_2$ odd.
- `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_three_odd_zero`: explicit Theorem 6.3
  ($n = 3$, $d = 0$, $e_1 + e_2$ odd) evaluation.

## Source correspondence

- `main.tex` lines 1499–1509 (Theorem 6.3, $d = 0$, $e_1 + e_2$
  odd).
-/

public section

namespace Papers.arxiv_2302_04429

open IsLocalRing IsNonarchimedeanLocalField TauCeti
open scoped ValuativeRel IsNonarchimedeanLocalField

section DegreeThreeZeroOddHelpers

private noncomputable abbrev qC (F : Type*) [Field F] [ValuativeRel F] : ℂ := (Nat.card 𝓀[F] : ℂ)
private noncomputable abbrev Hq (F : Type*) [Field F] [ValuativeRel F] : ℂ := (qC F) ^ (1 / 2 : ℂ)
private noncomputable abbrev Xq (F : Type*) [Field F] [ValuativeRel F] (s : ℂ) : ℂ := (qC F) ^ (-s)

private lemma natCard_ne_zero {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : qC F ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'

private lemma cpow_part_factor {q : ℂ} (hq : q ≠ 0) (nu : ℤ) (tc : ℕ) (rho : ℤ) (s : ℂ) :
    q ^ ((1 / 2 : ℂ) * (nu : ℂ) * (tc : ℂ) * (2 * (s + 2) - 1 - (tc : ℂ)) + (rho : ℂ) / 2) =
      (q ^ (-s)) ^ (-(nu * (tc : ℤ))) *
        (q ^ (1 / 2 : ℂ)) ^ (nu * (tc : ℤ) * (3 - (tc : ℤ)) + rho) := by
  rw [show (1 / 2 : ℂ) * (nu : ℂ) * (tc : ℂ) * (2 * (s + 2) - 1 - (tc : ℂ)) + (rho : ℂ) / 2 =
      ((nu * (tc : ℤ) : ℤ) : ℂ) * s + ((nu * (tc : ℤ) * (3 - (tc : ℤ)) + rho : ℤ) : ℂ) / 2 by
      push_cast; ring, cpow_linear_eq_neg_mul_half hq]

private lemma q_inv_eq_H_neg_two (q : ℂ) : q⁻¹ = (q ^ (1 / 2 : ℂ)) ^ (-2 : ℤ) := by
  nth_rw 1 [← cpow_half_sq_zpow q]; rw [← zpow_neg_one, ← zpow_mul]; norm_num

private lemma q_neg_zpow (q : ℂ) (k : ℤ) : q ^ (-k) = (q ^ (1 / 2 : ℂ)) ^ (-2 * k) := by
  nth_rw 1 [← cpow_half_sq_zpow q]; rw [← zpow_mul]; congr 1; ring

private lemma zpow_sq_eq {x : ℂ} (hx : x ^ 2 = 1) {a b : ℤ} (h : Even (a - b)) : x ^ a = x ^ b := by
  rw [show a = b + (a - b) by ring, zpow_add₀ (ne_zero_of_sq_eq_one hx), zpow_even_eq_one hx h,
    mul_one]

private lemma zpow_sq_mul {x : ℂ} (hx : x ^ 2 = 1) (b : ℤ) {a : ℤ} (h : Even (a + 1 - b)) :
    x ^ a * x = x ^ b := by rw [← zpow_add_one₀ (ne_zero_of_sq_eq_one hx)]; exact zpow_sq_eq hx h

private lemma zpow_sq_mul2 {x : ℂ} (hx : x ^ 2 = 1) (b : ℤ) {a : ℤ} (h : Even (a - b)) :
    x ^ a * x * x = x ^ b := by rw [mul_assoc, ← sq, hx, mul_one]; exact zpow_sq_eq hx h

private lemma sum_Icc_filter_not_dvd_split_all {r : ℂ} (hr0 : r ≠ 0) {a b p : ℤ}
    (hb : (2 : ℤ) ∣ (b - p)) :
    ∑ k ∈ Finset.Icc a b, r ^ k =
      (if a ≤ b then if (2 : ℤ) ∣ (a - p) then r ^ a else 0 else 0) +
        (1 + r) * ∑ k ∈ (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), r ^ k := by
  have hodd (c : ℤ) (hc : ¬ (2 : ℤ) ∣ (c - p)) : ∑ k ∈ Finset.Icc c b, r ^ k =
      (1 + r) * ∑ k ∈ (Finset.Icc c b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), r ^ k := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc c b) (fun k ↦ ¬ (2 : ℤ) ∣ (k - p))]
    simp only [not_not]
    suffices h : ∑ k ∈ (Finset.Icc c b).filter (fun k ↦ (2 : ℤ) ∣ (k - p)), r ^ k =
        r * ∑ k ∈ (Finset.Icc c b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), r ^ k by rw [h]; ring
    rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        have : k ≠ b := fun he ↦ hk.2 (he ▸ hb); exact ⟨⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun m hm ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hm
        have : m ≠ c := fun he ↦ hc (he ▸ hm.2)
        exact ⟨m - 1, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩)
      (fun k _ ↦ by rw [zpow_add_one₀ hr0, mul_comm])).symm
  by_cases hab : a ≤ b
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h]
    by_cases ha : (2 : ℤ) ∣ (a - p)
    · have hIcc : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h,
        show (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)) =
          (Finset.Icc (a + 1) b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)) by
          rw [hIcc, Finset.filter_insert, ite_eq_right_iff.mpr fun h ↦ (h ha).elim],
        hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]), hodd (a + 1) (by omega)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, zero_add, hodd a ha]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab, Finset.Icc_eq_empty hab,
      Finset.filter_empty, Finset.sum_empty, mul_zero, zero_add]

private lemma sum_Icc_eq_neg_e0_sub_one {e0 : ℤ} (_he0 : 0 ≤ e0) (l₀ : ℤ) (f : ℤ → ℂ)
    (hf : ∀ l₁, -e0 ≤ l₁ → f l₁ = 0) :
    ∑ l₁ ∈ Finset.Icc (max (-e0 - 1) (l₀ + 1)) (-1), f l₁ =
      if l₀ ≤ -e0 - 2 then f (-e0 - 1) else 0 := by
  by_cases hl : l₀ ≤ -e0 - 2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]; exact Finset.sum_eq_single (-e0 - 1)
      (fun x hx _ ↦ hf x (by rw [Finset.mem_Icc, max_le_iff] at hx; omega))
      (fun hm ↦ (hm (Finset.mem_Icc.mpr ⟨max_le le_rfl (by omega), by omega⟩)).elim)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl]
    exact Finset.sum_eq_zero fun x hx ↦ hf x (by rw [Finset.mem_Icc, max_le_iff] at hx; omega)

private lemma blockLowerBound_eq_of_le {σ : Equiv.Perm (Fin 3)} {S : Finset (Fin 3)}
    {e : Fin 3 → ℤ} {a : Fin 3} {z : ℤ} (ha : a ∈ S) (h1 : (if a < σ a then e a else e a + 1) ≤ z)
    (h2 : ∀ i ∈ S, z ≤ if i < σ i then e i else e i + 1) : blockLowerBound σ S e = z :=
  (blockLowerBound_of_nonempty _ ⟨a, ha⟩ e).trans <|
    le_antisymm ((Finset.inf'_le _ ha).trans h1) (Finset.le_inf' _ _ h2)

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma xi_prod_01 (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ) :
    (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ) *
        (chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) * chiNegOne h2u ϖ) = 1 - Hq F ^ (-2 : ℤ) := by
  have hc2 := chiNegOne_sq h2u ϖ; have ha02 := chiUnit_sq h2u ϖ (α 0)
  linear_combination (1 - Hq F ^ (-2 : ℤ)) * (chiNegOne h2u ϖ ^ 2 * ha02 + hc2)

private lemma xi12_of_ge (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he12 : e 1 ≤ e 2) {a : Fin 3} (ha : a = 1 ∨ a = 2) {lam : ℤ}
    (hlo : -e 1 ≤ lam) (hhi : lam ≤ -e 0 - 1) :
    xiChi h2u ϖ α e a lam = if ¬ (2 : ℤ) ∣ (e 0 - lam) then
      chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) * chiNegOne h2u ϖ else 0 := by
  have h := xiFactorChi_three_1_2_of_ge h2u ϖ α he12 hlo hhi
  rcases ha with rfl | rfl <;> [exact h.1; exact h.2]

private lemma partTerm_len1_eq (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (s : ℂ) (σ : Equiv.Perm (Fin 3))
    (hcross : sigmaCrossing σ [({0, 1, 2} : Finset (Fin 3))] = 0) :
    partTerm h2u ϖ α e s σ [({0, 1, 2} : Finset (Fin 3))] =
      (1 - Hq F ^ (-2 : ℤ)) ^ twoCycleCount σ * Hq F ^ (-2 * (twoCycleCount σ : ℤ)) *
        ∑ l₀ ∈ Finset.Icc (-blockLowerBound σ {0, 1, 2} e) (-1),
          chiNegOne h2u ϖ ^ l₀ * Xq F s ^ (-3 * l₀) * Hq F ^ rhoTildeTwo σ {0, 1, 2} e l₀ *
            ∏ i ∈ ({0, 1, 2} : Finset (Fin 3)).filter (fun i ↦ σ i = i),
              xiChi h2u ϖ α e i l₀ := by
  have hc2 := chiNegOne_sq h2u ϖ
  rw [partTerm_def, partitionInversion_three_zero_vals.1, hcross, add_zero, add_zero,
    q_inv_eq_H_neg_two, q_neg_zpow (qC F), show ([({0, 1, 2} : Finset (Fin 3))]).length = 1 by rfl,
    sum_nuIndexSet_three_len1]
  congr 1; refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
  rw [Fin.prod_univ_one, Fin.val_zero, List.getD_cons_zero,
    show tailCount [({0, 1, 2} : Finset (Fin 3))] 0 = 3 by simp [tailCount_def],
    show (Finset.univ.filter (· ≤ (0 : Fin 1))) = {0} by decide, Finset.sum_singleton]
  dsimp only; rw [cpow_part_factor natCard_ne_zero,
    zpow_sq_eq hc2 (even_iff_two_dvd.mpr ⟨l₀, by push_cast; ring⟩)]; ring_nf

private lemma partTerm_len2_eq (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (s : ℂ) (σ : Equiv.Perm (Fin 3)) (A B : Finset (Fin 3))
    (hsum : A.card + B.card = 3) (hB : B.card = 1 ∨ B.card = 2) :
    partTerm h2u ϖ α e s σ [A, B] =
      (1 - Hq F ^ (-2 : ℤ)) ^ twoCycleCount σ *
        Hq F ^ (-2 * (twoCycleCount σ + partitionInversion [A, B] + sigmaCrossing σ [A, B] : ℤ)) *
        ∑ l₀ ∈ Finset.Icc (-blockLowerBound σ A e) (-2),
          ∑ l₁ ∈ Finset.Icc (max (-blockLowerBound σ B e) (l₀ + 1)) (-1),
            chiNegOne h2u ϖ ^ (3 * l₀ + (l₁ - l₀) * (B.card : ℤ)) *
              Xq F s ^ (-(3 * l₀ + (l₁ - l₀) * (B.card : ℤ))) *
              Hq F ^ (2 * (l₁ - l₀) + rhoTildeTwo σ A e l₀ + rhoTildeTwo σ B e l₁) *
              (∏ i ∈ A.filter (fun i ↦ σ i = i), xiChi h2u ϖ α e i l₀) *
              (∏ i ∈ B.filter (fun i ↦ σ i = i), xiChi h2u ϖ α e i l₁) := by
  have hc0 := chiNegOne_ne_zero h2u ϖ
  have hX0 : Xq F s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl natCard_ne_zero)
  have hH0 : Hq F ≠ 0 := cpow_half_ne_zero natCard_ne_zero
  have hB2 : (B.card : ℤ) * (3 - (B.card : ℤ)) = 2 := by
    rcases hB with h | h <;> rw [h] <;> norm_num
  rw [partTerm_def, q_inv_eq_H_neg_two, q_neg_zpow (qC F),
    show ([A, B] : List (Finset (Fin 3))).length = 2 by rfl,
    sum_nuIndexSet_three_len2, List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_zero]
  push_cast; congr 1; refine Finset.sum_congr rfl fun l₀ _ ↦ Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, List.getD_cons_zero, List.getD_cons_succ,
    List.getD_cons_zero, show (Finset.univ.filter (· ≤ (0 : Fin 2))) = {0} by decide,
    show (Finset.univ.filter (· ≤ (1 : Fin 2))) = {0, 1} by decide, Finset.sum_singleton,
    Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1),
    show tailCount [A, B] 0 = 3 by simp [tailCount_def, hsum],
    show tailCount [A, B] 1 = B.card by simp [tailCount_def],
    cpow_part_factor natCard_ne_zero, cpow_part_factor natCard_ne_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_sub_cancel,
    show ((3 : ℕ) : ℤ) = 3 by rfl]
  rw [show ∀ a1 x1 h1 p1 a2 x2 h2 p2 : ℂ, (a1 * (x1 * h1) * p1) * (a2 * (x2 * h2) * p2) =
      (a1 * a2) * (x1 * x2) * (h1 * h2) * p1 * p2 by intros; ring,
    show chiNegOne h2u ϖ ^ (l₀ * 3) * chiNegOne h2u ϖ ^ ((l₁ - l₀) * (B.card : ℤ)) =
      chiNegOne h2u ϖ ^ (3 * l₀ + (l₁ - l₀) * (B.card : ℤ)) by rw [← zpow_add₀ hc0]; congr 1; ring,
    show Xq F s ^ (-(l₀ * 3)) * Xq F s ^ (-((l₁ - l₀) * (B.card : ℤ))) =
      Xq F s ^ (-(3 * l₀ + (l₁ - l₀) * (B.card : ℤ))) by rw [← zpow_add₀ hX0]; congr 1; ring,
    show Hq F ^ (l₀ * 3 * (3 - 3) + rhoTildeTwo σ A e l₀) *
        Hq F ^ ((l₁ - l₀) * (B.card : ℤ) * (3 - (B.card : ℤ)) + rhoTildeTwo σ B e l₁) =
      Hq F ^ (2 * (l₁ - l₀) + rhoTildeTwo σ A e l₀ + rhoTildeTwo σ B e l₁) by
      rw [← zpow_add₀ hH0]; congr 1; rw [mul_assoc (l₁ - l₀), hB2]; ring]

private lemma partTerm_len2_id_eq (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ)
    (A B : Finset (Fin 3)) (hsum : A.card + B.card = 3) (hB : B.card = 1 ∨ B.card = 2)
    (h0B : (0 : Fin 3) ∈ B) :
    partTerm h2u ϖ α e s 1 [A, B] =
      Hq F ^ (-2 * (partitionInversion [A, B] : ℤ)) *
        ∑ l₀ ∈ Finset.Icc (-blockLowerBound 1 A e) (-e 0 - 2),
          chiNegOne h2u ϖ ^ (3 * l₀ + (-e 0 - 1 - l₀) * (B.card : ℤ)) *
            Xq F s ^ (-(3 * l₀ + (-e 0 - 1 - l₀) * (B.card : ℤ))) *
            Hq F ^ (2 * (-e 0 - 1 - l₀) + rhoTildeTwo 1 A e l₀ + rhoTildeTwo 1 B e (-e 0 - 1)) *
            (∏ i ∈ A, xiChi h2u ϖ α e i l₀) * (∏ i ∈ B, xiChi h2u ϖ α e i (-e 0 - 1)) := by
  have hblB : blockLowerBound (1 : Equiv.Perm (Fin 3)) B e = e 0 + 1 :=
    blockLowerBound_eq_of_le (a := 0) h0B (by simp) fun i _ ↦ by fin_cases i <;> simp <;> omega
  have hfl (S : Finset (Fin 3)) : S.filter (fun i ↦ (1 : Equiv.Perm (Fin 3)) i = i) = S := by
    ext i; simp
  rw [partTerm_len2_eq h2u ϖ α e s 1 A B hsum hB, twoCycleCount_three_eq.1,
    sigmaCrossing_three_zero_vals.1, pow_zero, one_mul, Nat.cast_zero, zero_add, add_zero, hblB,
    show -(e 0 + 1) = -e 0 - 1 by ring, hfl A, hfl B]
  congr 1; rw [show Finset.Icc (-blockLowerBound 1 A e) (-e 0 - 2) =
      (Finset.Icc (-blockLowerBound 1 A e) (-2)).filter (· ≤ -e 0 - 2) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_filter]; omega, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l₀ _ ↦ sum_Icc_eq_neg_e0_sub_one he0 l₀ _ fun l₁ hl₁ ↦ ?_
  rw [Finset.prod_eq_zero h0B (xiChi_eq_zero_of_le h2u ϖ α he01 he12 hl₁ 0), mul_zero]

private lemma partTerm_len2_swap_tail (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (_he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ)
    (σ : Equiv.Perm (Fin 3)) (a : Fin 3) (B : Finset (Fin 3))
    (hsum : ({a} : Finset (Fin 3)).card + B.card = 3) (hB2 : B.card = 2)
    (h2c : twoCycleCount σ = 1) (hcr : sigmaCrossing σ [{a}, B] = 0)
    (hσa : σ a = a) (hσB : ∀ i ∈ B, σ i ≠ i)
    (hmax : ∀ l₀, -e a - 1 ≤ l₀ → l₀ ≤ -e 0 - 1 → max (-blockLowerBound σ B e) (l₀ + 1) = -e 0)
    (h00 : e 0 = 0 → blockLowerBound σ B e = 0 ∨ a = 0)
    (hρB : ∀ l₁, -e 0 ≤ l₁ → rhoTildeTwo σ B e l₁ = 0) :
    partTerm h2u ϖ α e s σ [{a}, B] =
      (1 - Hq F ^ (-2 : ℤ)) * Hq F ^ (-2 * (1 + (partitionInversion [{a}, B] : ℤ))) *
        (∑ l₀ ∈ Finset.Icc (-e a - 1) (-e 0 - 1),
          chiNegOne h2u ϖ ^ l₀ * Xq F s ^ (-l₀) * Hq F ^ (-2 * l₀ + rhoTildeTwo σ {a} e l₀) *
            xiChi h2u ϖ α e a l₀) * s11 (Xq F s) (Hq F) (e 0) := by
  have hc2 := chiNegOne_sq h2u ϖ
  have hX0 : Xq F s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl natCard_ne_zero)
  have hH0 : Hq F ≠ 0 := cpow_half_ne_zero natCard_ne_zero
  have hblA : blockLowerBound σ {a} e = e a + 1 :=
    blockLowerBound_eq_of_le (a := a) (Finset.mem_singleton_self a) (by simp [hσa])
      fun i hi ↦ by rw [Finset.mem_singleton.mp hi, hσa]; simp
  have hfA : ({a} : Finset (Fin 3)).filter (fun i ↦ σ i = i) = {a} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨(·.1), fun h ↦ ⟨h, h ▸ hσa⟩⟩
  rw [partTerm_len2_eq h2u ϖ α e s σ {a} B hsum (Or.inr hB2), h2c, hcr, hblA, hfA,
    Finset.filter_eq_empty_iff.mpr hσB]
  simp only [pow_one, Nat.cast_one, Finset.prod_singleton, Finset.prod_empty, mul_one,
    hB2, show -(e a + 1) = -e a - 1 by ring, Nat.cast_zero, add_zero]
  by_cases he00 : e 0 = 0
  · rw [he00, s11_def, show Finset.Icc (-0 : ℤ) (-1) = ∅ by simp, Finset.sum_empty, mul_zero]
    rcases h00 he00 with hbl0 | rfl
    · rw [hbl0, Finset.sum_eq_zero fun l₀ hl₀ ↦ by
        rw [Finset.Icc_eq_empty (by rw [Finset.mem_Icc] at hl₀; omega), Finset.sum_empty], mul_zero]
    · rw [he00, show Finset.Icc (-(0 : ℤ) - 1) (-2) = ∅ by simp, Finset.sum_empty, mul_zero]
  · have hsub : Finset.Icc (-e a - 1) (-e 0 - 1) ⊆ Finset.Icc (-e a - 1) (-2) := fun x hx ↦ by
      rw [Finset.mem_Icc] at hx ⊢; omega
    rw [← Finset.sum_subset hsub fun l₀ hl₀ hnm ↦ by
      rw [Finset.mem_Icc] at hl₀; simp only [Finset.mem_Icc, not_and, not_le] at hnm
      exact Finset.sum_eq_zero fun l₁ _ ↦ by
        rw [xiChi_eq_zero_of_le h2u ϖ α he01 he12 (by omega) a, mul_zero]]
    conv_rhs => rw [mul_assoc, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_; rw [Finset.mem_Icc] at hl₀
    rw [hmax l₀ hl₀.1 hl₀.2, s11_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
    rw [hρB l₁ (Finset.mem_Icc.mp hl₁).1, add_zero,
      zpow_sq_eq hc2 (even_iff_two_dvd.mpr ⟨l₁, by push_cast; ring⟩),
      show Xq F s ^ (-(3 * l₀ + (l₁ - l₀) * ((2 : ℕ) : ℤ))) =
          Xq F s ^ (-l₀) * ((Xq F s)⁻¹ ^ (2 * l₁)) by
        rw [inv_zpow, ← zpow_neg, ← zpow_add₀ hX0]; congr 1; push_cast; ring,
      show Hq F ^ (2 * (l₁ - l₀) + rhoTildeTwo σ {a} e l₀) =
          Hq F ^ (-2 * l₀ + rhoTildeTwo σ {a} e l₀) * Hq F ^ (2 * l₁) by
        rw [← zpow_add₀ hH0]; congr 1; ring, mul_zpow]; ring

private lemma partTerm_len3_eq (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ) (a b : Fin 3) :
    partTerm h2u ϖ α e s 1 [{a}, {b}, {0}] =
      Hq F ^ (-2 * (partitionInversion [{a}, {b}, {0}] : ℤ)) *
        ∑ l₀ ∈ Finset.Icc (-e a - 1) (-e 0 - 2),
          ∑ l₁ ∈ Finset.Icc (max (-e b - 1) (l₀ + 1)) (-e 0 - 2),
            chiNegOne h2u ϖ ^ (l₀ + l₁ - e 0 - 1) * Xq F s ^ (e 0 + 1 - l₀ - l₁) *
              Hq F ^ (-2 * e 0 - 2 - 2 * l₀ + rhoTildeTwo 1 {a} e l₀ +
                rhoTildeTwo 1 {b} e l₁ - 1) * xiChi h2u ϖ α e a l₀ * xiChi h2u ϖ α e b l₁ *
              (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ) := by
  have hc0 := chiNegOne_ne_zero h2u ϖ
  have hX0 : Xq F s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl natCard_ne_zero)
  have hH0 : Hq F ≠ 0 := cpow_half_ne_zero natCard_ne_zero
  have htc : tailCount ([{a}, {b}, {0}] : List (Finset (Fin 3))) 0 = 3 ∧
      tailCount ([{a}, {b}, {0}] : List (Finset (Fin 3))) 1 = 2 ∧
      tailCount ([{a}, {b}, {0}] : List (Finset (Fin 3))) 2 = 1 := by simp [tailCount_def]
  rw [partTerm_def, twoCycleCount_three_eq.1, sigmaCrossing_three_zero_vals.1]
  simp only [pow_zero, one_mul, zero_add, add_zero, q_neg_zpow (qC F)]
  rw [show ([{a}, {b}, {0}] : List (Finset (Fin 3))).length = 3 by rfl, sum_nuIndexSet_three_len3]
  simp only [List.getD_cons_zero, List.getD_cons_succ, blockLowerBound_of_nonempty,
    Finset.singleton_nonempty, Finset.inf'_singleton, Equiv.Perm.one_apply, lt_self_iff_false,
    ↓reduceIte, show ∀ z : ℤ, -(z + 1) = -z - 1 from fun z ↦ by ring, Finset.filter_true]
  congr 1
  trans ∑ l₀ ∈ Finset.Icc (-e a - 1) (-3), ∑ l₁ ∈ Finset.Icc (max (-e b - 1) (l₀ + 1)) (-e 0 - 2),
      chiNegOne h2u ϖ ^ (l₀ + l₁ - e 0 - 1) * Xq F s ^ (e 0 + 1 - l₀ - l₁) *
        Hq F ^ (-2 * e 0 - 2 - 2 * l₀ + rhoTildeTwo 1 {a} e l₀ + rhoTildeTwo 1 {b} e l₁ - 1) *
        xiChi h2u ϖ α e a l₀ * xiChi h2u ϖ α e b l₁ * (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ)
  · refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
    rw [show Finset.Icc (max (-e b - 1) (l₀ + 1)) (-e 0 - 2) =
        (Finset.Icc (max (-e b - 1) (l₀ + 1)) (-2)).filter (· ≤ -e 0 - 2) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_filter]; omega, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_; rw [sum_Icc_eq_neg_e0_sub_one he0]
    · split_ifs with hl₁
      · rw [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (Finset.univ.filter (· ≤ (0 : Fin 3))) = {0} by decide,
          show (Finset.univ.filter (· ≤ (1 : Fin 3))) = {0, 1} by decide,
          show (Finset.univ.filter (· ≤ (2 : Fin 3))) = {0, 1, 2} by decide, Finset.sum_singleton,
          Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
          Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
          Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
        simp only [List.getD_cons_zero, List.getD_cons_succ, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [htc.1, htc.2.1, htc.2.2, show l₀ + (l₁ - l₀) = l₁ by ring,
          show l₀ + ((l₁ - l₀) + (-e 0 - 1 - l₁)) = -e 0 - 1 by ring,
          cpow_part_factor natCard_ne_zero, cpow_part_factor natCard_ne_zero,
          cpow_part_factor natCard_ne_zero, (rhoTildeTwo_three_vals he01 he12).1,
          Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton,
          xiFactorChi_three_0 h2u ϖ α he01 he12,
          show ∀ a1 x1 h1 p1 a2 x2 h2 p2 a3 x3 h3 p3 : ℂ,
            (a1 * (x1 * h1) * p1) * (a2 * (x2 * h2) * p2) * (a3 * (x3 * h3) * p3) =
            (a1 * a2 * a3) * (x1 * x2 * x3) * (h1 * h2 * h3) * p1 * p2 * p3 by intros; ring,
          show chiNegOne h2u ϖ ^ (l₀ * (3 : ℕ)) * chiNegOne h2u ϖ ^ ((l₁ - l₀) * (2 : ℕ)) *
              chiNegOne h2u ϖ ^ ((-e 0 - 1 - l₁) * (1 : ℕ)) =
              chiNegOne h2u ϖ ^ (l₀ + l₁ - e 0 - 1) by
            rw [← zpow_add₀ hc0, ← zpow_add₀ hc0]; congr 1; push_cast; ring,
          show Xq F s ^ (-(l₀ * (3 : ℕ))) * Xq F s ^ (-((l₁ - l₀) * (2 : ℕ))) *
              Xq F s ^ (-((-e 0 - 1 - l₁) * (1 : ℕ))) = Xq F s ^ (e 0 + 1 - l₀ - l₁) by
            rw [← zpow_add₀ hX0, ← zpow_add₀ hX0]; congr 1; push_cast; ring,
          show Hq F ^ (l₀ * (3 : ℕ) * (3 - (3 : ℕ)) + rhoTildeTwo 1 {a} e l₀) *
              Hq F ^ ((l₁ - l₀) * (2 : ℕ) * (3 - (2 : ℕ)) + rhoTildeTwo 1 {b} e l₁) *
              Hq F ^ ((-e 0 - 1 - l₁) * (1 : ℕ) * (3 - (1 : ℕ)) + (-1)) =
              Hq F ^ (-2 * e 0 - 2 - 2 * l₀ + rhoTildeTwo 1 {a} e l₀ + rhoTildeTwo 1 {b} e l₁ - 1)
            by rw [← zpow_add₀ hH0, ← zpow_add₀ hH0]; congr 1; push_cast; ring]
      · rfl
    · intro l₂ hl₂; refine Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 3)) ?_
      rw [Fin.val_two, show (Finset.univ.filter (· ≤ (2 : Fin 3))) = {0, 1, 2} by decide,
        Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      simp only [List.getD_cons_succ, List.getD_cons_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [show l₀ + ((l₁ - l₀) + (l₂ - l₁)) = l₂ by ring, Finset.prod_singleton,
        xiChi_eq_zero_of_le h2u ϖ α he01 he12 hl₂ 0, mul_zero]
  · by_cases he3 : -e 0 - 2 ≤ -3
    · refine (Finset.sum_subset (fun x hx ↦ Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hx).1, (Finset.mem_Icc.mp hx).2.trans he3⟩) fun x hx1 hx2 ↦ by
        rw [Finset.mem_Icc] at hx1 hx2; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]).symm
    · rw [show -e 0 - 2 = -2 by omega]
      refine Finset.sum_subset (fun x hx ↦ Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hx).1, by have := (Finset.mem_Icc.mp hx).2; omega⟩) fun x hx1 hx2 ↦ by
        rw [Finset.mem_Icc] at hx1 hx2; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

private lemma sum_xi_geo_S0 (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he12 : e 1 ≤ e 2) (a : Fin 3) (ha : a = 1 ∨ a = 2)
    (b : ℤ) (hb : b ≤ -e 0 - 1) (X : ℂ) {H : ℂ} (hH : H ≠ 0) :
    ∑ l₀ ∈ Finset.Icc (-e 1) b,
      chiNegOne h2u ϖ ^ l₀ * X ^ (-l₀) * H ^ (e 0 - l₀) * xiChi h2u ϖ α e a l₀ =
      chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) * H ^ e 0 *
        ∑ l₀ ∈ (Finset.Icc (-e 1) b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e 0 - k)),
          (X⁻¹ * H⁻¹) ^ l₀ := by
  have hc2 := chiNegOne_sq h2u ϖ
  rw [Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_
  rw [Finset.mem_Icc] at hl₀; rw [xi12_of_ge h2u ϖ α he12 ha hl₀.1 (hl₀.2.trans hb)]
  by_cases hp : ¬ (2 : ℤ) ∣ (e 0 - l₀)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, ite_eq_left_iff.mpr fun h ↦ absurd hp h,
      show H ^ (e 0 - l₀) = H ^ e 0 * H⁻¹ ^ l₀ by
        rw [sub_eq_add_neg, zpow_add₀ hH, zpow_neg, inv_zpow],
      show X ^ (-l₀) = X⁻¹ ^ l₀ by rw [zpow_neg, inv_zpow], mul_zpow,
      show ∀ c0 x1 h0 h1 a0 f : ℂ, c0 ^ l₀ * x1 * (h0 * h1) * (a0 * f * c0) =
        (c0 ^ l₀ * c0) * a0 * f * h0 * (x1 * h1) by intros; ring,
      zpow_sq_mul hc2 (e 0) (even_iff_two_dvd.mpr (by omega))]
  · simp [hp]

private lemma sum_xi_S0_hi (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (_hlt : e 0 < e 1) (he12 : e 1 ≤ e 2) (a : Fin 3) (ha : a = 1 ∨ a = 2)
    (s : ℂ) :
    ∑ l₀ ∈ Finset.Icc (-e 1) (-e 0 - 1),
      chiNegOne h2u ϖ ^ l₀ * Xq F s ^ (-l₀) * Hq F ^ (-2 * l₀ + (e 0 + l₀)) *
        xiChi h2u ϖ α e a l₀ =
      chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) * Hq F ^ e 0 *
        (Xq F s ^ (e 0 + 1) * Hq F ^ (e 0 + 1) +
          sLo (Xq F s ^ (-1 : ℤ) * Hq F ^ (-1 : ℤ)) (e 0) (e 1)) := by
  have hs := sum_xi_geo_S0 h2u ϖ α he12 a ha (-e 0 - 1) le_rfl (Xq F s)
    (cpow_half_ne_zero (natCard_ne_zero (F := F)))
  rw [show (Finset.Icc (-e 1) (-e 0 - 1)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e 0 - k)) =
      insert (-e 0 - 1) ((Finset.Icc (-e 1) (-e 0 - 2)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e 0 - k))) by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp [Finset.mem_filter, Finset.mem_Icc]; omega), ← sLo_def, mul_zpow,
    inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg, show -(-e 0 - 1) = e 0 + 1 by ring,
    ← zpow_neg_one (Xq F s), ← zpow_neg_one (Hq F)] at hs
  simpa only [show ∀ l₀ : ℤ, -2 * l₀ + (e 0 + l₀) = e 0 - l₀ from fun l₀ ↦ by ring] using hs

private lemma sum_xi_S0_lo (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he12 : e 1 ≤ e 2) (a : Fin 3) (ha : a = 1 ∨ a = 2) (s : ℂ) :
    ∑ l₀ ∈ Finset.Icc (-e 1) (-e 0 - 2),
      chiNegOne h2u ϖ ^ (3 * l₀ + (-e 0 - 1 - l₀) * 2) *
        Xq F s ^ (-(3 * l₀ + (-e 0 - 1 - l₀) * 2)) *
        Hq F ^ (2 * (-e 0 - 1 - l₀) + (e 0 + l₀) + (-2)) * xiChi h2u ϖ α e a l₀ =
      chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) *
        Xq F s ^ (2 * e 0 + 2) * Hq F ^ (-e 0 - 4) *
        sLo (Xq F s ^ (-1 : ℤ) * Hq F ^ (-1 : ℤ)) (e 0) (e 1) := by
  have hc2 := chiNegOne_sq h2u ϖ
  have hX0 : Xq F s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl natCard_ne_zero)
  have hH0 : Hq F ≠ 0 := cpow_half_ne_zero natCard_ne_zero
  have hs := sum_xi_geo_S0 h2u ϖ α he12 a ha (-e 0 - 2) (by omega) (Xq F s) hH0
  rw [← sLo_def, ← zpow_neg_one (Xq F s), ← zpow_neg_one (Hq F)] at hs
  rw [show ∑ l₀ ∈ Finset.Icc (-e 1) (-e 0 - 2), _ =
      Xq F s ^ (2 * e 0 + 2) * Hq F ^ (-2 * e 0 - 4) * ∑ l₀ ∈ Finset.Icc (-e 1) (-e 0 - 2),
        chiNegOne h2u ϖ ^ l₀ * Xq F s ^ (-l₀) * Hq F ^ (e 0 - l₀) * xiChi h2u ϖ α e a l₀ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
      rw [zpow_sq_eq hc2 (b := l₀) (even_iff_two_dvd.mpr ⟨-e 0 - 1, by ring⟩),
        show Xq F s ^ (-(3 * l₀ + (-e 0 - 1 - l₀) * 2)) = Xq F s ^ (2 * e 0 + 2) * Xq F s ^ (-l₀)
          by rw [← zpow_add₀ hX0]; congr 1; ring,
        show Hq F ^ (2 * (-e 0 - 1 - l₀) + (e 0 + l₀) + (-2)) =
          Hq F ^ (-2 * e 0 - 4) * Hq F ^ (e 0 - l₀) by rw [← zpow_add₀ hH0]; congr 1; ring]; ring,
    hs, show ∀ f x0 h0 h1 s0 : ℂ, x0 * h0 * (f * h1 * s0) = f * x0 * (h0 * h1) * s0 by intros; ring,
    show Hq F ^ (-2 * e 0 - 4) * Hq F ^ e 0 = Hq F ^ (-e 0 - 4) by
      rw [← zpow_add₀ hH0]; congr 1; ring]

private lemma sum_xi_S1_lo (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he12 : e 1 ≤ e 2) (a : Fin 3) (ha : a = 1 ∨ a = 2) (s : ℂ) :
    ∑ l₁ ∈ Finset.Icc (-e 1) (-e 0 - 2),
      chiNegOne h2u ϖ ^ (l₁ - e 0) * Xq F s ^ (-l₁) * Hq F ^ l₁ * xiChi h2u ϖ α e a l₁ =
      chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) * sLo (Xq F s ^ (-1 : ℤ) * Hq F) (e 0) (e 1) := by
  have hc2 := chiNegOne_sq h2u ϖ
  rw [sLo_def, Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
  rw [Finset.mem_Icc] at hl₁; rw [xi12_of_ge h2u ϖ α he12 ha hl₁.1 (by omega)]
  by_cases hp : ¬ (2 : ℤ) ∣ (e 0 - l₁)
  · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
    rw [show Xq F s ^ (-l₁) = (Xq F s ^ (-1 : ℤ)) ^ l₁ by rw [← zpow_mul]; congr 1; ring,
      mul_zpow, show ∀ c0 x1 h1 a0 f : ℂ, c0 ^ (l₁ - e 0) * x1 * h1 * (a0 * f * c0) =
        (c0 ^ (l₁ - e 0) * c0) * a0 * f * (x1 * h1) by intros; ring,
      zpow_sq_mul hc2 0 (even_iff_two_dvd.mpr (by omega)), zpow_zero, one_mul]
  · simp [hp]

private lemma sum_xi_tri_bulk_rho (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (a b : Fin 3)
    (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) (s : ℂ) :
    ∑ l₀ ∈ Finset.Icc (-e 1) (-e 0 - 2),
      ∑ l₁ ∈ Finset.Icc (max (-e b - 1) (l₀ + 1)) (-e 0 - 2),
        chiNegOne h2u ϖ ^ (l₀ + l₁ - e 0 - 1) * Xq F s ^ (e 0 + 1 - l₀ - l₁) *
          Hq F ^ (-2 * e 0 - 2 - 2 * l₀ + rhoTildeTwo 1 {a} e l₀ + rhoTildeTwo 1 {b} e l₁ - 1) *
          xiChi h2u ϖ α e a l₀ * xiChi h2u ϖ α e b l₁ * (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ) =
      chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) ^ 2 *
        Xq F s ^ (e 0 + 1) * Hq F ^ (-3 : ℤ) * sTri (Xq F s) (Hq F) (e 0) (e 1) := by
  have hc2 := chiNegOne_sq h2u ϖ; have hc0 := ne_zero_of_sq_eq_one hc2
  have ha02 := chiUnit_sq h2u ϖ (α 0)
  have hX0 : Xq F s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl natCard_ne_zero)
  have hH0 : Hq F ≠ 0 := cpow_half_ne_zero natCard_ne_zero
  have hrho {c : Fin 3} (hc : c = 1 ∨ c = 2) {l : ℤ} (hl1 : -e 1 ≤ l) (hl2 : l ≤ -e 0 - 2) :
      rhoTildeTwo 1 {c} e l = e 0 + l := by
    rcases hc with rfl | rfl
    · rw [(rhoTildeTwo_three_vals he01 he12).2.1 l (by omega) (by omega),
        min_eq_right (by omega), add_zero]
    · rw [(rhoTildeTwo_three_vals he01 he12).2.2.1 l (by omega) (by omega),
        min_eq_right (by omega), min_eq_right (by omega), add_zero, add_zero]
  rw [sTri_def, Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_
  rw [Finset.mem_Icc] at hl₀; rw [show max (-e b - 1) (l₀ + 1) = l₀ + 1 by
      rcases hb with rfl | rfl <;> exact max_eq_right (by omega),
    xi12_of_ge h2u ϖ α he12 ha hl₀.1 (by omega)]
  by_cases hp0 : ¬ (2 : ℤ) ∣ (e 0 - l₀)
  · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hp0 h]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_; rw [Finset.mem_Icc] at hl₁
    rw [xi12_of_ge h2u ϖ α he12 hb (by omega) (by omega)]
    by_cases hp1 : ¬ (2 : ℤ) ∣ (e 0 - l₁)
    · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hp1 h]
      rw [hrho ha hl₀.1 hl₀.2, hrho hb (by omega) hl₁.2, mul_zpow, mul_zpow,
        show Xq F s ^ (e 0 + 1 - l₀ - l₁) = Xq F s ^ (e 0 + 1) * (Xq F s)⁻¹ ^ l₀ *
            (Xq F s)⁻¹ ^ l₁ by
          rw [show e 0 + 1 - l₀ - l₁ = e 0 + 1 + -l₀ + -l₁ by ring, zpow_add₀ hX0, zpow_add₀ hX0,
            zpow_neg, zpow_neg, inv_zpow, inv_zpow],
        show Hq F ^ (-2 * e 0 - 2 - 2 * l₀ + (e 0 + l₀) + (e 0 + l₁) - 1) =
            Hq F ^ (-3 : ℤ) * (Hq F)⁻¹ ^ l₀ * Hq F ^ l₁ by
          rw [inv_zpow, ← zpow_neg, ← zpow_add₀ hH0, ← zpow_add₀ hH0]; congr 1; ring,
        show ∀ c0 a0 f x0 h0 : ℂ, c0 ^ (l₀ + l₁ - e 0 - 1) * x0 * h0 * (a0 * f * c0) *
            (a0 * f * c0) * (a0 * c0) = (c0 ^ (l₀ + l₁ - e 0 - 1) * c0 * c0 * c0) *
            (a0 ^ 2 * a0) * f ^ 2 * x0 * h0 by intros; ring,
        show chiNegOne h2u ϖ ^ (l₀ + l₁ - e 0 - 1) * chiNegOne h2u ϖ * chiNegOne h2u ϖ *
            chiNegOne h2u ϖ = chiNegOne h2u ϖ ^ e 0 by
          rw [← zpow_add_one₀ hc0, ← zpow_add_one₀ hc0, ← zpow_add_one₀ hc0]
          exact zpow_sq_eq hc2 (even_iff_two_dvd.mpr (by omega)), ha02]; ring
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hp1, mul_zero, zero_mul]
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hp0, mul_zero, zero_mul, Finset.sum_const_zero]

end DegreeThreeZeroOddHelpers

section DegreeThreeZeroOddTerms

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma cpow_d0_pref_odd {q X H : ℂ} (hq0 : q ≠ 0) (s : ℂ) (hX : X = q ^ (-s))
    (hH : H = q ^ (1 / 2 : ℂ)) (e0 e1 e2 : ℤ) :
    (q ^ (-2 * s - 1) = X ^ (2 : ℤ) * H ^ (-2 : ℤ) ∧ q ^ (-2 * s) = X ^ (2 : ℤ) ∧
      q ^ (-2 * s + 1) = X ^ (2 : ℤ) * H ^ (2 : ℤ) ∧
      q ^ (-2 * s - 2) = X ^ (2 : ℤ) * H ^ (-4 : ℤ) ∧ q⁻¹ = H ^ (-2 : ℤ)) ∧
    (q ^ (-((e0 : ℂ) + 3) * s - (5 / 2 : ℂ)) = X ^ (e0 + 3) * H ^ (-5 : ℤ) ∧
      q ^ ((e0 : ℂ) + 1) = H ^ (2 * e0 + 2) ∧
      q ^ (-((e1 : ℂ) - (e0 : ℂ)) * s + ((e0 : ℂ) + (e1 : ℂ) + 1) / 2) =
        X ^ (e1 - e0) * H ^ (e0 + e1 + 1) ∧
      q ^ (-s * ((e2 : ℂ) - (e1 : ℂ))) = X ^ (e2 - e1) ∧
      q ^ (-((e1 : ℂ) - (e0 : ℂ) + 1) * s + ((e0 : ℂ) + (e1 : ℂ) + 1) / 2) =
        X ^ (e1 - e0 + 1) * H ^ (e0 + e1 + 1) ∧
      q ^ (-((e1 : ℂ) + (e2 : ℂ)) * s) = X ^ (e1 + e2)) := by
  have hE (a b : ℤ) {c : ℂ} (hc : c = (a : ℂ) * s + (b : ℂ) / 2 := by push_cast; ring) :
      q ^ c = X ^ (-a) * H ^ b := by rw [hc, hX, hH, cpow_linear_eq_neg_mul_half hq0]
  have hH2 : H ^ (2 : ℤ) = q := by rw [hH]; exact cpow_half_sq_zpow q
  refine ⟨⟨by simpa using hE (-2) (-2), by simpa using hE (-2) 0, by simpa using hE (-2) 2,
      by simpa using hE (-2) (-4), by rw [zpow_neg, hH2]⟩,
    ⟨by simpa using hE (-(e0 + 3)) (-5), by simpa using hE 0 (2 * e0 + 2),
      by simpa using hE (-(e1 - e0)) (e0 + e1 + 1), by simpa using hE (-(e2 - e1)) 0,
      by simpa using hE (-(e1 - e0 + 1)) (e0 + e1 + 1), by simpa using hE (-(e1 + e2)) 0⟩⟩

private lemma d0_part_swap12 (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ) :
    partTerm h2u ϖ α e s (Equiv.swap 1 2) [({0} : Finset (Fin 3)), {1, 2}] =
      chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) *
        Xq F s ^ (e 0 + 1) * Hq F ^ (2 * e 0 - 5) * s11 (Xq F s) (Hq F) (e 0) := by
  have hc2 := chiNegOne_sq h2u ϖ; have hH0 : Hq F ≠ 0 := cpow_half_ne_zero natCard_ne_zero
  rw [partTerm_len2_swap_tail h2u ϖ α he0 he01 he12 s (Equiv.swap 1 2) 0 {1, 2} rfl rfl
      twoCycleCount_three_eq.2.2.2 sigmaCrossing_three_zero_vals.2.2.1 (by decide)
      (fun i hi ↦ by rcases Finset.mem_insert.mp hi with rfl | hi <;> [decide;
        (rw [Finset.mem_singleton.mp hi]; decide)])
      (fun l₀ _ h2 ↦ by rw [(blockLowerBound_three_vals he01 he12).2.2.2.1,
        show l₀ + 1 = -e 0 by omega]; exact max_eq_right (by omega))
      (fun _ ↦ Or.inr rfl) (rhoTildeTwo_three_vals he01 he12).2.2.2.2.1,
    partitionInversion_three_zero_vals.2.1, Finset.Icc_self, Finset.sum_singleton,
    (rhoTildeTwo_three_vals he01 he12).2.2.2.1, xiFactorChi_three_0 h2u ϖ α he01 he12,
    show -(-e 0 - 1) = e 0 + 1 by ring,
    show ∀ f1 h1 c0 x1 h2 a0 s0 : ℂ, f1 * h1 * (c0 ^ (-e 0 - 1) * x1 * h2 * (a0 * c0)) * s0 =
      (c0 ^ (-e 0 - 1) * c0) * a0 * f1 * x1 * (h1 * h2) * s0 by intros; ring,
    zpow_sq_mul hc2 (e 0) ⟨-e 0, by ring⟩,
    show Hq F ^ (-2 * (1 + ((2 : ℕ) : ℤ))) * Hq F ^ (-2 * (-e 0 - 1) + -1) = Hq F ^ (2 * e 0 - 5)
      by rw [← zpow_add₀ hH0]; congr 1; push_cast; ring]

private lemma d0_part_swap02 (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ) :
    partTerm h2u ϖ α e s (Equiv.swap 0 2) [({1} : Finset (Fin 3)), {0, 2}] =
      (1 - Hq F ^ (-2 : ℤ)) * Hq F ^ (-4 : ℤ) *
        (∑ l₀ ∈ Finset.Icc (-e 1 - 1) (-e 0 - 1), chiNegOne h2u ϖ ^ l₀ * Xq F s ^ (-l₀) *
          Hq F ^ (-2 * l₀ + (e 0 + l₀ + min (e 1 + l₀) 0)) * xiChi h2u ϖ α e 1 l₀) *
        s11 (Xq F s) (Hq F) (e 0) := by
  rw [partTerm_len2_swap_tail h2u ϖ α he0 he01 he12 s (Equiv.swap 0 2) 1 {0, 2} rfl rfl
      twoCycleCount_three_eq.2.2.1 sigmaCrossing_three_zero_vals.2.2.2.2.1 (by decide)
      (fun i hi ↦ by rcases Finset.mem_insert.mp hi with rfl | hi <;> [decide;
        (rw [Finset.mem_singleton.mp hi]; decide)])
      (fun l₀ _ _ ↦ by
        rw [(blockLowerBound_three_vals he01 he12).2.2.2.2.1]; exact max_eq_left (by omega))
      (fun he00 ↦ Or.inl (by rw [(blockLowerBound_three_vals he01 he12).2.2.2.2.1, he00]))
      (rhoTildeTwo_three_vals he01 he12).2.2.2.2.2.2.2.1,
    partitionInversion_three_zero_vals.2.2.2.1]
  simp only [Nat.cast_one, show (-2 * (1 + 1) : ℤ) = -4 by rfl]
  congr 2; refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_
  rw [(rhoTildeTwo_three_vals he01 he12).2.2.2.2.2.2.1 l₀ (Finset.mem_Icc.mp hl₀).1
    (Finset.mem_Icc.mp hl₀).2]

private lemma d0_part_swap01 (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ) :
    partTerm h2u ϖ α e s (Equiv.swap 0 1) [({2} : Finset (Fin 3)), {0, 1}] =
      (1 - Hq F ^ (-2 : ℤ)) * Hq F ^ (-2 : ℤ) *
        (∑ l₀ ∈ Finset.Icc (-e 2 - 1) (-e 0 - 1), chiNegOne h2u ϖ ^ l₀ * Xq F s ^ (-l₀) *
          Hq F ^ (-2 * l₀ + (e 0 + l₀ + min (e 1 + l₀) 0 + min (e 2 + l₀) 0)) *
          xiChi h2u ϖ α e 2 l₀) * s11 (Xq F s) (Hq F) (e 0) := by
  rw [partTerm_len2_swap_tail h2u ϖ α he0 he01 he12 s (Equiv.swap 0 1) 2 {0, 1} rfl rfl
      twoCycleCount_three_eq.2.1 sigmaCrossing_three_zero_vals.2.2.2.2.2 (by decide)
      (fun i hi ↦ by rcases Finset.mem_insert.mp hi with rfl | hi <;> [decide;
        (rw [Finset.mem_singleton.mp hi]; decide)])
      (fun l₀ _ _ ↦ by
        rw [(blockLowerBound_three_vals he01 he12).2.2.2.2.2]; exact max_eq_left (by omega))
      (fun he00 ↦ Or.inl (by rw [(blockLowerBound_three_vals he01 he12).2.2.2.2.2, he00]))
      (rhoTildeTwo_three_vals he01 he12).2.2.2.2.2.2.2.2.2.1,
    partitionInversion_three_zero_vals.2.2.2.2.1]
  simp only [Nat.cast_zero, add_zero, show (-2 * (1 : ℤ)) = -2 by rfl]
  congr 2; refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_
  rw [(rhoTildeTwo_three_vals he01 he12).2.2.2.2.2.2.2.2.1 l₀ (Finset.mem_Icc.mp hl₀).1
    (Finset.mem_Icc.mp hl₀).2]

private lemma d0_sum_odd (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (hodd : Odd (e 0 + e 1)) (s : ℂ) :
    let X := Xq F s; let H := Hq F; let c := chiNegOne h2u ϖ; let c_e0 := c ^ e 0
    let a0 := chiUnit h2u ϖ (α 0); let a1 := chiUnit h2u ϖ (α 1)
    let eta := c * a0 * a1; let ut := uTail h2u ϖ α e X H
    partTerm h2u ϖ α e s 1 [({0, 1, 2} : Finset (Fin 3))] +
        partTerm h2u ϖ α e s (Equiv.swap 1 2) [({0, 1, 2} : Finset (Fin 3))] +
        partTerm h2u ϖ α e s (Equiv.swap 1 2) [({0} : Finset (Fin 3)), {1, 2}] +
        partTerm h2u ϖ α e s 1 [({1, 2} : Finset (Fin 3)), {0}] +
        partTerm h2u ϖ α e s (Equiv.swap 1 2) [({1, 2} : Finset (Fin 3)), {0}] +
        partTerm h2u ϖ α e s 1 [({1} : Finset (Fin 3)), {0, 2}] +
        partTerm h2u ϖ α e s (Equiv.swap 0 2) [({1} : Finset (Fin 3)), {0, 2}] +
        partTerm h2u ϖ α e s 1 [({2} : Finset (Fin 3)), {0, 1}] +
        partTerm h2u ϖ α e s (Equiv.swap 0 1) [({2} : Finset (Fin 3)), {0, 1}] +
        partTerm h2u ϖ α e s 1 [({1} : Finset (Fin 3)), {2}, {0}] +
        partTerm h2u ϖ α e s 1 [({2} : Finset (Fin 3)), {1}, {0}] =
      c_e0 * a0 * X ^ (3 * e 0 + 3) * H ^ (-3 : ℤ) * (1 - H ^ (-2 : ℤ)) +
        c_e0 * a0 * (1 - H ^ (-2 : ℤ)) * X ^ (e 0 + 1) * H ^ (2 * e 0 - 5) * s11 X H (e 0) +
        c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * X ^ (e 0 + 1) * H ^ (-3 : ℤ) *
          sLo (X ^ (-2 : ℤ)) (e 0) (e 1) +
        c_e0 * a0 * (1 - H ^ (-2 : ℤ)) * H ^ (-5 : ℤ) * X ^ (e 0 + 1) *
          ((1 + X ^ (-2 : ℤ)) * sLo (X ^ (-2 : ℤ)) (e 0) (e 1)) +
        ((c * c_e0) * a1 * (1 - H ^ (-2 : ℤ)) * X ^ (2 * e 0 + e 1 + 3) * H ^ (e 1 - e 0 - 6) +
          c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * X ^ (2 * e 0 + 2) * H ^ (-e 0 - 6) *
            sLo (X ^ (-1 : ℤ) * H ^ (-1 : ℤ)) (e 0) (e 1)) +
        ((c * c_e0) * a1 * (1 - H ^ (-2 : ℤ)) * X ^ (e 1 + 1) * H ^ (e 0 + e 1 - 4) +
          c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * H ^ (e 0 - 4) *
            (X ^ (e 0 + 1) * H ^ (e 0 + 1) + sLo (X ^ (-1 : ℤ) * H ^ (-1 : ℤ)) (e 0) (e 1))) *
          s11 X H (e 0) +
        ((1 - H ^ (-2 : ℤ)) * X ^ (2 * e 0 + 2) * H ^ (e 1 - e 0 - 4) * ut +
          c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * X ^ (2 * e 0 + 2) * H ^ (-e 0 - 4) *
            sLo (X ^ (-1 : ℤ) * H ^ (-1 : ℤ)) (e 0) (e 1)) +
        ((1 - H ^ (-2 : ℤ)) * H ^ (e 0 + e 1 - 2) * ut +
          c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * H ^ (e 0 - 2) *
            (X ^ (e 0 + 1) * H ^ (e 0 + 1) + sLo (X ^ (-1 : ℤ) * H ^ (-1 : ℤ)) (e 0) (e 1))) *
          s11 X H (e 0) +
        ((c * c_e0) * a1 * (1 - H ^ (-2 : ℤ)) * X ^ (e 0 + e 1 + 2) * H ^ (e 1 - 5) *
            sLo (X ^ (-1 : ℤ) * H) (e 0) (e 1) +
          c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * X ^ (e 0 + 1) * H ^ (-5 : ℤ) *
            sTri X H (e 0) (e 1)) +
        (eta * X ^ (e 0 + e 1 + 2) * H ^ (-5 : ℤ) * ut +
          (1 - H ^ (-2 : ℤ)) * X ^ (e 0 + 1) * H ^ (e 1 - 3) *
            sLo (X ^ (-1 : ℤ) * H) (e 0) (e 1) * ut +
          c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * X ^ (e 0 + 1) * H ^ (-3 : ℤ) *
            sTri X H (e 0) (e 1)) := by
  dsimp only
  have hc2 := chiNegOne_sq h2u ϖ; have hc0 := ne_zero_of_sq_eq_one hc2
  have ha02 := chiUnit_sq h2u ϖ (α 0)
  have hc4 : chiNegOne h2u ϖ ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hc2, one_pow]
  have ha03 : chiUnit h2u ϖ (α 0) ^ 3 = chiUnit h2u ϖ (α 0) := by rw [pow_succ, ha02, one_mul]
  have hX0 : Xq F s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl natCard_ne_zero)
  have hH0 : Hq F ≠ 0 := cpow_half_ne_zero natCard_ne_zero
  have hbd1 : xiChi h2u ϖ α e 1 (-e 1 - 1) = chiUnit h2u ϖ (α 1) * chiNegOne h2u ϖ :=
    (xiFactorChi_three_1_bd h2u ϖ α he01 he12).2 hodd
  obtain ⟨m, hm⟩ := hodd
  have hlt : e 0 < e 1 := by omega
  have hc_e01 : chiNegOne h2u ϖ ^ (e 0 + 1) = chiNegOne h2u ϖ * chiNegOne h2u ϖ ^ e 0 := by
    rw [zpow_add_one₀ hc0, mul_comm]
  have hxi12 (a : Fin 3) (ha : a = 1 ∨ a = 2) : xiChi h2u ϖ α e a (-e 0 - 1) =
      chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) * chiNegOne h2u ϖ := by
    rw [xi12_of_ge h2u ϖ α he12 ha (by omega) le_rfl,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : ¬ (2 : ℤ) ∣ (e 0 - (-e 0 - 1))) h]
  have hr1 {l : ℤ} (h1 : -e 1 ≤ l) (h2 : l ≤ -e 0 - 2) : rhoTildeTwo 1 {1} e l = e 0 + l := by
    rw [(rhoTildeTwo_three_vals he01 he12).2.1 l (by omega) (by omega), min_eq_right (by omega),
      add_zero]
  have hr2 {l : ℤ} (h1 : -e 1 ≤ l) (h2 : l ≤ -e 0 - 2) : rhoTildeTwo 1 {2} e l = e 0 + l := by
    rw [(rhoTildeTwo_three_vals he01 he12).2.2.1 l (by omega) (by omega),
      min_eq_right (by omega), min_eq_right (by omega), add_zero, add_zero]
  have hp12 : partTerm h2u ϖ α e s 1 [({0, 1, 2} : Finset (Fin 3))] +
      partTerm h2u ϖ α e s (Equiv.swap 1 2) [({0, 1, 2} : Finset (Fin 3))] =
      chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * Xq F s ^ (3 * e 0 + 3) *
        Hq F ^ (-3 : ℤ) * (1 - Hq F ^ (-2 : ℤ)) := by
    rw [partTerm_len1_eq h2u ϖ α e s 1 (sigmaCrossing_three_zero_vals.1 _),
      partTerm_len1_eq h2u ϖ α e s (Equiv.swap 1 2) sigmaCrossing_three_zero_vals.2.1,
      twoCycleCount_three_eq.1, twoCycleCount_three_eq.2.2.2,
      (blockLowerBound_three_vals he01 he12).1, (blockLowerBound_three_vals he01 he12).2.1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne,
      show ({0, 1, 2} : Finset (Fin 3)).filter (fun i ↦ (1 : Equiv.Perm (Fin 3)) i = i) =
        {0, 1, 2} by decide,
      show ({0, 1, 2} : Finset (Fin 3)).filter (fun i ↦ (Equiv.swap (1 : Fin 3) 2) i = i) =
        {0} by decide,
      Finset.sum_eq_single (-e 0 - 1) (fun l₀ hl₀ _ ↦ by
        rw [Finset.mem_Icc] at hl₀
        rw [Finset.prod_eq_zero (by decide : (0 : Fin 3) ∈ ({0, 1, 2} : Finset (Fin 3)))
          (xiChi_eq_zero_of_le h2u ϖ α he01 he12 (by omega) 0), mul_zero])
        (fun hm' ↦ (hm' (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim),
      Finset.sum_eq_single (-e 0 - 1) (fun l₀ hl₀ _ ↦ by
        rw [Finset.mem_Icc] at hl₀
        rw [Finset.prod_singleton, xiChi_eq_zero_of_le h2u ϖ α he01 he12 (by omega) 0, mul_zero])
        (fun hm' ↦ (hm' (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim),
      Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), Finset.prod_singleton,
      (rhoTildeTwo_three_vals he01 he12).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne,
      (rhoTildeTwo_three_vals he01 he12).2.2.2.2.2.2.2.2.2.2.2.2.2.2 hlt,
      xiFactorChi_three_0 h2u ϖ α he01 he12, hxi12 1 (Or.inl rfl), hxi12 2 (Or.inr rfl),
      zpow_sq_eq hc2 (b := e 0 + 1) (even_iff_two_dvd.mpr ⟨-e 0 - 1, by ring⟩),
      zpow_add_one₀ hc0, show -3 * (-e 0 - 1) = 3 * e 0 + 3 by ring]
    simp only [pow_zero, Nat.cast_zero, mul_zero, zpow_zero, one_mul, pow_one, Nat.cast_one,
      show (-2 * (1 : ℤ)) = -2 by norm_num]
    ring_nf; simp only [hc2, hc4, ha03]; ring
  have hp5 : partTerm h2u ϖ α e s (Equiv.swap 1 2) [({1, 2} : Finset (Fin 3)), {0}] =
      chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) * Hq F ^ (-5 : ℤ) *
        Xq F s ^ (e 0 + 1) * ((1 + Xq F s ^ (-2 : ℤ)) * sLo (Xq F s ^ (-2 : ℤ)) (e 0) (e 1)) := by
    rw [partTerm_len2_eq h2u ϖ α e s (Equiv.swap 1 2) {1, 2} {0} rfl (Or.inl rfl),
      twoCycleCount_three_eq.2.2.2, partitionInversion_three_zero_vals.2.2.1,
      sigmaCrossing_three_zero_vals.2.2.2.1, (blockLowerBound_three_vals he01 he12).2.2.2.1,
      blockLowerBound_three_single (Equiv.swap 1 2) 0 (by decide) e,
      show ({1, 2} : Finset (Fin 3)).filter (fun i ↦ Equiv.swap (1 : Fin 3) 2 i = i) = ∅ by decide,
      show ({0} : Finset (Fin 3)).filter (fun i ↦ Equiv.swap (1 : Fin 3) 2 i = i) = {0} by decide]
    simp only [pow_one, Finset.card_singleton, Nat.cast_one, Nat.cast_zero, add_zero,
      Finset.prod_empty, Finset.prod_singleton, show -(e 0 + 1) = -e 0 - 1 by ring,
      show (-2 * (1 : ℤ)) = -2 by norm_num]
    have hsum : ∑ l₀ ∈ Finset.Icc (-e 1) (-2),
        ∑ l₁ ∈ Finset.Icc (max (-e 0 - 1) (l₀ + 1)) (-1),
          chiNegOne h2u ϖ ^ (3 * l₀ + (l₁ - l₀) * (1 : ℤ)) *
            Xq F s ^ (-(3 * l₀ + (l₁ - l₀) * (1 : ℤ))) *
            Hq F ^ (2 * (l₁ - l₀) + rhoTildeTwo (Equiv.swap 1 2) {1, 2} e l₀ +
              rhoTildeTwo (Equiv.swap 1 2) {0} e l₁) * 1 * xiChi h2u ϖ α e 0 l₁ =
        chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * Hq F ^ (-3 : ℤ) * Xq F s ^ (e 0 + 1) *
          ∑ l₀ ∈ Finset.Icc (-e 1) (-e 0 - 2), (Xq F s ^ (-2 : ℤ)) ^ l₀ := by
      rw [show Finset.Icc (-e 1) (-e 0 - 2) = (Finset.Icc (-e 1) (-2)).filter (· ≤ -e 0 - 2) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_filter]; omega,
        Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_; rw [Finset.mem_Icc] at hl₀
      rw [sum_Icc_eq_neg_e0_sub_one he0 _ _ fun l₁ hl₁ ↦ by
        rw [xiChi_eq_zero_of_le h2u ϖ α he01 he12 hl₁ 0, mul_zero]]
      split_ifs with hle
      · rw [(rhoTildeTwo_three_vals he01 he12).2.2.2.2.2.1 l₀ hl₀.1 hle,
          (rhoTildeTwo_three_vals he01 he12).2.2.2.1, xiFactorChi_three_0 h2u ϖ α he01 he12,
          show 2 * (-e 0 - 1 - l₀) + 2 * (e 0 + l₀) + -1 = (-3 : ℤ) by ring,
          show Xq F s ^ (-(3 * l₀ + (-e 0 - 1 - l₀) * (1 : ℤ))) =
              Xq F s ^ (e 0 + 1) * (Xq F s ^ (-2 : ℤ)) ^ l₀ by
            rw [← zpow_mul, ← zpow_add₀ hX0]; congr 1; ring,
          show ∀ c0 x1 x2 h1 a0 : ℂ, c0 ^ (3 * l₀ + (-e 0 - 1 - l₀) * 1) * (x1 * x2) * h1 * 1 *
            (a0 * c0) = (c0 ^ (3 * l₀ + (-e 0 - 1 - l₀) * 1) * c0) * a0 * h1 * x1 * x2 by
            intros; ring,
          zpow_sq_mul hc2 (e 0) ⟨l₀ - e 0, by ring⟩]
      · ring
    have hsplit := sum_Icc_filter_not_dvd_split_all (zpow_ne_zero (-2) hX0)
      (a := -e 1) (b := -e 0 - 2) (p := e 0) ⟨-e 0 - 1, by ring⟩
    have hif : (if -e 1 ≤ -e 0 - 2 then if (2 : ℤ) ∣ (-e 1 - e 0) then
        (Xq F s ^ (-2 : ℤ)) ^ (-e 1) else 0 else 0) = 0 := by
      split_ifs with h1 h2
      · omega
      · rfl
      · rfl
    rw [show (Finset.Icc (-e 1) (-e 0 - 2)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - e 0)) =
        (Finset.Icc (-e 1) (-e 0 - 2)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e 0 - k)) by
          ext k; simp only [Finset.mem_filter]
          exact and_congr_right fun _ ↦ not_congr dvd_sub_comm,
      ← sLo_def, hif, zero_add] at hsplit
    have hH : Hq F ^ (-2 : ℤ) * Hq F ^ (-3 : ℤ) = Hq F ^ (-5 : ℤ) := by
      rw [← zpow_add₀ hH0]; rfl
    rw [hsum, hsplit]
    linear_combination (chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) *
      Xq F s ^ (e 0 + 1) * ((1 + Xq F s ^ (-2 : ℤ)) * sLo (Xq F s ^ (-2 : ℤ)) (e 0) (e 1))) * hH
  have hp6 : partTerm h2u ϖ α e s 1 [({1} : Finset (Fin 3)), {0, 2}] =
      (chiNegOne h2u ϖ * chiNegOne h2u ϖ ^ e 0) * chiUnit h2u ϖ (α 1) *
          (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (2 * e 0 + e 1 + 3) * Hq F ^ (e 1 - e 0 - 6) +
        chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) ^ 2 *
          Xq F s ^ (2 * e 0 + 2) * Hq F ^ (-e 0 - 6) *
          sLo (Xq F s ^ (-1 : ℤ) * Hq F ^ (-1 : ℤ)) (e 0) (e 1) := by
    rw [partTerm_len2_id_eq h2u ϖ α he0 he01 he12 s {1} {0, 2} rfl (Or.inr rfl) (by decide),
      partitionInversion_three_zero_vals.2.2.2.1, blockLowerBound_three_single 1 1 rfl e,
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), xiFactorChi_three_0 h2u ϖ α he01 he12,
      (rhoTildeTwo_three_vals he01 he12).2.2.2.2.2.2.2.2.2.2.2.1 hlt, hxi12 2 (Or.inr rfl),
      xi_prod_01, show -(e 1 + 1) = -e 1 - 1 by ring, show Finset.Icc (-e 1 - 1) (-e 0 - 2) =
        insert (-e 1 - 1) (Finset.Icc (-e 1) (-e 0 - 2)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp [Finset.mem_Icc]), mul_add]
    simp only [Nat.cast_one, Finset.card_pair (by decide : (0 : Fin 3) ≠ 2), Nat.cast_ofNat,
      Finset.prod_singleton, show (-2 * (1 : ℤ)) = -2 by norm_num]; congr 1
    · rw [(rhoTildeTwo_three_vals he01 he12).2.1 (-e 1 - 1) le_rfl (by omega),
        min_eq_left (by omega : e 1 + (-e 1 - 1) ≤ 0), hbd1,
        show -(3 * (-e 1 - 1) + (-e 0 - 1 - (-e 1 - 1)) * 2) = 2 * e 0 + e 1 + 3 by ring,
        show ∀ h1 c0 x1 h2 a1 f1 : ℂ, h1 * (c0 ^ (3 * (-e 1 - 1) + (-e 0 - 1 - (-e 1 - 1)) * 2) *
              x1 * h2 * (a1 * c0) * f1) =
            ((c0 ^ (3 * (-e 1 - 1) + (-e 0 - 1 - (-e 1 - 1)) * 2) * c0) * a1 * f1 * x1 *
              (h1 * h2)) by intros; ring,
        zpow_sq_mul hc2 (e 0 + 1) ⟨-m - e 0 - 2, by omega⟩, hc_e01,
        show Hq F ^ (-2 : ℤ) * Hq F ^ (2 * (-e 0 - 1 - (-e 1 - 1)) +
            (e 0 + (-e 1 - 1) + (e 1 + (-e 1 - 1))) + -2) = Hq F ^ (e 1 - e 0 - 6) by
          simp only [← zpow_add₀ hH0]; congr 1; ring]
    · have hH : Hq F ^ (-2 : ℤ) * Hq F ^ (-e 0 - 4) = Hq F ^ (-e 0 - 6) := by
        rw [← zpow_add₀ hH0]; congr 1; ring
      conv_lhs => rhs; rw [← Finset.sum_mul, mul_comm]
      rw [Finset.sum_congr rfl fun l₀ hl₀ ↦ by
          rw [hr1 (Finset.mem_Icc.mp hl₀).1 (Finset.mem_Icc.mp hl₀).2],
        sum_xi_S0_lo h2u ϖ α he12 1 (Or.inl rfl) s]
      linear_combination (chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) ^ 2 *
        Xq F s ^ (2 * e 0 + 2) * sLo (Xq F s ^ (-1 : ℤ) * Hq F ^ (-1 : ℤ)) (e 0) (e 1)) * hH
  have hp7 : partTerm h2u ϖ α e s (Equiv.swap 0 2) [({1} : Finset (Fin 3)), {0, 2}] =
      ((chiNegOne h2u ϖ * chiNegOne h2u ϖ ^ e 0) * chiUnit h2u ϖ (α 1) *
          (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 1 + 1) * Hq F ^ (e 0 + e 1 - 4) +
        chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) ^ 2 *
          Hq F ^ (e 0 - 4) * (Xq F s ^ (e 0 + 1) * Hq F ^ (e 0 + 1) +
            sLo (Xq F s ^ (-1 : ℤ) * Hq F ^ (-1 : ℤ)) (e 0) (e 1))) *
        s11 (Xq F s) (Hq F) (e 0) := by
    rw [d0_part_swap02 h2u ϖ α he0 he01 he12 s, show Finset.Icc (-e 1 - 1) (-e 0 - 1) =
        insert (-e 1 - 1) (Finset.Icc (-e 1) (-e 0 - 1)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp [Finset.mem_Icc])]
    conv_lhs => rw [mul_add]
    rw [add_mul, add_mul]; congr 1
    · rw [min_eq_left (by omega : e 1 + (-e 1 - 1) ≤ 0), hbd1, show -(-e 1 - 1) = e 1 + 1 by ring,
        show ∀ f1 h1 c0 x1 h2 a1 s0 : ℂ,
          f1 * h1 * (c0 ^ (-e 1 - 1) * x1 * h2 * (a1 * c0)) * s0 =
            ((c0 ^ (-e 1 - 1) * c0) * a1 * f1 * x1 * (h1 * h2)) * s0 by intros; ring,
        zpow_sq_mul hc2 (e 0 + 1) ⟨-m - 1, by omega⟩, hc_e01,
        show Hq F ^ (-4 : ℤ) * Hq F ^ (-2 * (-e 1 - 1) + (e 0 + (-e 1 - 1) + (e 1 + (-e 1 - 1)))) =
          Hq F ^ (e 0 + e 1 - 4) by simp only [← zpow_add₀ hH0]; congr 1; ring]
    · have hH : Hq F ^ (-4 : ℤ) * Hq F ^ e 0 = Hq F ^ (e 0 - 4) := by
        rw [← zpow_add₀ hH0]; congr 1; ring
      rw [Finset.sum_congr rfl fun l₀ hl₀ ↦ by
          rw [min_eq_right (by have := (Finset.mem_Icc.mp hl₀).1; omega), add_zero],
        sum_xi_S0_hi h2u ϖ α hlt he12 1 (Or.inl rfl) s]
      linear_combination (chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) ^ 2 *
        (Xq F s ^ (e 0 + 1) * Hq F ^ (e 0 + 1) +
          sLo (Xq F s ^ (-1 : ℤ) * Hq F ^ (-1 : ℤ)) (e 0) (e 1)) * s11 (Xq F s) (Hq F) (e 0)) * hH
  have hp8 : partTerm h2u ϖ α e s 1 [({2} : Finset (Fin 3)), {0, 1}] =
      (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (2 * e 0 + 2) * Hq F ^ (e 1 - e 0 - 4) *
          uTail h2u ϖ α e (Xq F s) (Hq F) +
        chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) ^ 2 *
          Xq F s ^ (2 * e 0 + 2) * Hq F ^ (-e 0 - 4) *
          sLo (Xq F s ^ (-1 : ℤ) * Hq F ^ (-1 : ℤ)) (e 0) (e 1) := by
    rw [partTerm_len2_id_eq h2u ϖ α he0 he01 he12 s {2} {0, 1} rfl (Or.inr rfl) (by decide),
      partitionInversion_three_zero_vals.2.2.2.2.1, blockLowerBound_three_single 1 2 rfl e,
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      (rhoTildeTwo_three_vals he01 he12).2.2.2.2.2.2.2.2.2.2.2.2.1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne, xiFactorChi_three_0 h2u ϖ α he01 he12,
      hxi12 1 (Or.inl rfl), xi_prod_01, show -(e 2 + 1) = -e 2 - 1 by ring,
      show Finset.Icc (-e 2 - 1) (-e 0 - 2) = Finset.Icc (-e 2 - 1) (-e 1 - 1) ∪
        Finset.Icc (-e 1) (-e 0 - 2) by ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1 h2; omega)]
    simp only [Nat.cast_zero, mul_zero, zpow_zero, one_mul,
      Finset.card_pair (by decide : (0 : Fin 3) ≠ 1), Nat.cast_ofNat, Finset.prod_singleton]
    congr 1
    · rw [uTail_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_
      rw [Finset.mem_Icc] at hl₀
      rw [(rhoTildeTwo_three_vals he01 he12).2.2.1 l₀ hl₀.1 (by omega),
        min_eq_left (by omega : e 1 + l₀ ≤ 0),
        zpow_sq_eq hc2 (b := l₀) (even_iff_two_dvd.mpr ⟨-e 0 - 1, by ring⟩),
        show Xq F s ^ (-(3 * l₀ + (-e 0 - 1 - l₀) * 2)) = Xq F s ^ (2 * e 0 + 2) * Xq F s ^ (-l₀)
          by rw [← zpow_add₀ hX0]; congr 1; ring,
        show Hq F ^ (2 * (-e 0 - 1 - l₀) + (e 0 + l₀ + (e 1 + l₀) + min (e 2 + l₀) 0) + -2) =
          Hq F ^ (e 1 - e 0 - 4) * Hq F ^ min (e 2 + l₀) 0 by rw [← zpow_add₀ hH0]; congr 1; ring]
      ring
    · rw [← Finset.sum_mul, mul_comm _ (1 - Hq F ^ (-2 : ℤ)),
        Finset.sum_congr rfl fun l₀ hl₀ ↦ by
          rw [hr2 (Finset.mem_Icc.mp hl₀).1 (Finset.mem_Icc.mp hl₀).2],
        sum_xi_S0_lo h2u ϖ α he12 2 (Or.inr rfl) s]; ring
  have hp9 : partTerm h2u ϖ α e s (Equiv.swap 0 1) [({2} : Finset (Fin 3)), {0, 1}] =
      ((1 - Hq F ^ (-2 : ℤ)) * Hq F ^ (e 0 + e 1 - 2) * uTail h2u ϖ α e (Xq F s) (Hq F) +
        chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) ^ 2 *
          Hq F ^ (e 0 - 2) * (Xq F s ^ (e 0 + 1) * Hq F ^ (e 0 + 1) +
            sLo (Xq F s ^ (-1 : ℤ) * Hq F ^ (-1 : ℤ)) (e 0) (e 1))) *
        s11 (Xq F s) (Hq F) (e 0) := by
    rw [d0_part_swap01 h2u ϖ α he0 he01 he12 s, show Finset.Icc (-e 2 - 1) (-e 0 - 1) =
        Finset.Icc (-e 2 - 1) (-e 1 - 1) ∪ Finset.Icc (-e 1) (-e 0 - 1) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1 h2; omega)]
    conv_lhs => rw [mul_add]
    rw [add_mul, add_mul]; congr 1
    · congr 1; rw [uTail_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_; rw [Finset.mem_Icc] at hl₀
      rw [min_eq_left (by omega : e 1 + l₀ ≤ 0)]
      have hH : Hq F ^ (-2 : ℤ) * Hq F ^ (-2 * l₀ + (e 0 + l₀ + (e 1 + l₀) + min (e 2 + l₀) 0)) =
          Hq F ^ (e 0 + e 1 - 2) * Hq F ^ min (e 2 + l₀) 0 := by
        simp only [← zpow_add₀ hH0]; congr 1; ring
      linear_combination (1 - Hq F ^ (-2 : ℤ)) *
        (chiNegOne h2u ϖ ^ l₀ * Xq F s ^ (-l₀) * xiChi h2u ϖ α e 2 l₀) * hH
    · have hH : Hq F ^ (-2 : ℤ) * Hq F ^ e 0 = Hq F ^ (e 0 - 2) := by
        rw [← zpow_add₀ hH0]; congr 1; ring
      rw [Finset.sum_congr rfl fun l₀ hl₀ ↦ by
          rw [min_eq_right (by have := (Finset.mem_Icc.mp hl₀).1; omega),
            min_eq_right (by have := (Finset.mem_Icc.mp hl₀).1; omega), add_zero, add_zero],
        sum_xi_S0_hi h2u ϖ α hlt he12 2 (Or.inr rfl) s]
      linear_combination (chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) ^ 2 *
        (Xq F s ^ (e 0 + 1) * Hq F ^ (e 0 + 1) +
          sLo (Xq F s ^ (-1 : ℤ) * Hq F ^ (-1 : ℤ)) (e 0) (e 1)) * s11 (Xq F s) (Hq F) (e 0)) * hH
  have hp4 : partTerm h2u ϖ α e s 1 [({1, 2} : Finset (Fin 3)), {0}] =
      chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1) *
          Xq F s ^ (e 0 + e 1 + 2) * Hq F ^ (-5 : ℤ) *
          (chiNegOne h2u ϖ ^ (-e 1 - 1) * Xq F s ^ (-(-e 1 - 1)) * Hq F ^ min (e 2 + (-e 1 - 1)) 0 *
            xiChi h2u ϖ α e 2 (-e 1 - 1)) +
        chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) ^ 2 *
          Xq F s ^ (e 0 + 1) * Hq F ^ (-3 : ℤ) * sLo (Xq F s ^ (-2 : ℤ)) (e 0) (e 1) := by
    rw [partTerm_len2_id_eq h2u ϖ α he0 he01 he12 s {1, 2} {0} rfl (Or.inl rfl)
        (Finset.mem_singleton_self 0), partitionInversion_three_zero_vals.2.2.1,
      (blockLowerBound_three_vals he01 he12).2.2.1, Finset.prod_singleton,
      (rhoTildeTwo_three_vals he01 he12).1, xiFactorChi_three_0 h2u ϖ α he01 he12,
      show -(e 1 + 1) = -e 1 - 1 by ring, show Finset.Icc (-e 1 - 1) (-e 0 - 2) =
        insert (-e 1 - 1) (Finset.Icc (-e 1) (-e 0 - 2)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp [Finset.mem_Icc])]
    simp only [Nat.cast_zero, mul_zero, zpow_zero, one_mul, Finset.card_singleton, Nat.cast_one,
      mul_one, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]; congr 1
    · rw [(rhoTildeTwo_three_vals he01 he12).2.2.2.2.2.2.2.2.2.2.1 (-e 1 - 1) le_rfl (by omega),
        min_eq_left (by omega : e 1 + (-e 1 - 1) ≤ 0), show e 1 + (-e 1 - 1) = -1 by ring, hbd1,
        show Xq F s ^ (-(3 * (-e 1 - 1) + (-e 0 - 1 - (-e 1 - 1)))) =
          Xq F s ^ (e 0 + e 1 + 2) * Xq F s ^ (-(-e 1 - 1)) by rw [← zpow_add₀ hX0]; congr 1; ring,
        show Hq F ^ (2 * (-e 0 - 1 - (-e 1 - 1)) +
            (2 * (e 0 + (-e 1 - 1)) + 2 * (-1) + min (e 2 + (-e 1 - 1)) 0) + -1) =
          Hq F ^ (-5 : ℤ) * Hq F ^ min (e 2 + (-e 1 - 1)) 0 by
            simp only [← zpow_add₀ hH0]; congr 1; ring,
        show ∀ c0 x1 h1 a1 c1 xi a0 : ℂ, c0 ^ (3 * (-e 1 - 1) + (-e 0 - 1 - (-e 1 - 1))) *
          x1 * h1 * ((a1 * c1) * xi) * (a0 * c1) =
          (c0 ^ (3 * (-e 1 - 1) + (-e 0 - 1 - (-e 1 - 1))) * c1) * (c1 * a0 * a1) * x1 * h1 * xi
          by intros; ring,
        zpow_sq_mul hc2 (-e 1 - 1) ⟨-m - 1, by omega⟩]; ring
    · rw [sLo_def, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_; rw [Finset.mem_Icc] at hl₀
      rw [(rhoTildeTwo_three_vals he01 he12).2.2.2.2.2.2.2.2.2.2.1 l₀ (by omega) (by omega),
        min_eq_right (by omega), min_eq_right (by omega),
        xi12_of_ge h2u ϖ α he12 (Or.inl rfl) hl₀.1 (by omega),
        xi12_of_ge h2u ϖ α he12 (Or.inr rfl) hl₀.1 (by omega)]
      by_cases hp : ¬ (2 : ℤ) ∣ (e 0 - l₀)
      · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
        rw [zpow_sq_eq hc2 (b := e 0 + 1) (even_iff_two_dvd.mpr ⟨l₀ - e 0 - 1, by ring⟩),
          zpow_add_one₀ hc0, show Xq F s ^ (-(3 * l₀ + (-e 0 - 1 - l₀))) =
              Xq F s ^ (e 0 + 1) * (Xq F s ^ (-2 : ℤ)) ^ l₀ by
            rw [← zpow_mul, ← zpow_add₀ hX0]; congr 1; ring,
          show 2 * (-e 0 - 1 - l₀) + (2 * (e 0 + l₀) + 2 * 0 + 0) + -1 = (-3 : ℤ) by ring]
        ring_nf; simp only [hc4, ha03]; ring
      · simp [hp]
  have hp10 : partTerm h2u ϖ α e s 1 [({1} : Finset (Fin 3)), {2}, {0}] =
      (chiNegOne h2u ϖ * chiNegOne h2u ϖ ^ e 0) * chiUnit h2u ϖ (α 1) * (1 - Hq F ^ (-2 : ℤ)) *
          Xq F s ^ (e 0 + e 1 + 2) * Hq F ^ (e 1 - 5) *
          sLo (Xq F s ^ (-1 : ℤ) * Hq F) (e 0) (e 1) +
        chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) ^ 2 *
          Xq F s ^ (e 0 + 1) * Hq F ^ (-5 : ℤ) * sTri (Xq F s) (Hq F) (e 0) (e 1) := by
    rw [partTerm_len3_eq h2u ϖ α he0 he01 he12 s 1 2,
      partitionInversion_three_zero_vals.2.2.2.2.2.1,
      show Finset.Icc (-e 1 - 1) (-e 0 - 2) = insert (-e 1 - 1) (Finset.Icc (-e 1) (-e 0 - 2)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp [Finset.mem_Icc]), mul_add]
    simp only [Nat.cast_one, show (-2 * (1 : ℤ)) = -2 by norm_num]; congr 1
    · rw [show max (-e 2 - 1) (-e 1 - 1 + 1) = -e 1 by omega,
        (rhoTildeTwo_three_vals he01 he12).2.1 (-e 1 - 1) le_rfl (by omega),
        min_eq_left (by omega : e 1 + (-e 1 - 1) ≤ 0), hbd1]
      have hH : Hq F ^ (-2 : ℤ) * Hq F ^ (e 1 - 3) = Hq F ^ (e 1 - 5) := by
        rw [← zpow_add₀ hH0]; congr 1; ring
      have hterm : Hq F ^ (-2 : ℤ) *
          (∑ l₁ ∈ Finset.Icc (-e 1) (-e 0 - 2),
            chiNegOne h2u ϖ ^ (-e 1 - 1 + l₁ - e 0 - 1) *
              Xq F s ^ (e 0 + 1 - (-e 1 - 1) - l₁) *
              Hq F ^ (-2 * e 0 - 2 - 2 * (-e 1 - 1) +
                (e 0 + (-e 1 - 1) + (e 1 + (-e 1 - 1))) + rhoTildeTwo 1 {2} e l₁ - 1) *
              (chiUnit h2u ϖ (α 1) * chiNegOne h2u ϖ) *
              xiChi h2u ϖ α e 2 l₁ * (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ)) =
          Hq F ^ (-2 : ℤ) * ((chiNegOne h2u ϖ * chiNegOne h2u ϖ ^ e 0) * chiUnit h2u ϖ (α 1) *
            chiUnit h2u ϖ (α 0) * Xq F s ^ (e 0 + e 1 + 2) * Hq F ^ (e 1 - 3) *
            ∑ l₁ ∈ Finset.Icc (-e 1) (-e 0 - 2), chiNegOne h2u ϖ ^ (l₁ - e 0) *
              Xq F s ^ (-l₁) * Hq F ^ l₁ * xiChi h2u ϖ α e 2 l₁) := by
        rw [Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
        rw [Finset.mem_Icc] at hl₁; rw [hr2 hl₁.1 hl₁.2]
        have hc : chiNegOne h2u ϖ ^ (-e 1 - 1 + l₁ - e 0 - 1) * chiNegOne h2u ϖ *
            chiNegOne h2u ϖ =
            (chiNegOne h2u ϖ * chiNegOne h2u ϖ ^ e 0) * chiNegOne h2u ϖ ^ (l₁ - e 0) := by
          rw [← zpow_add_one₀ hc0, ← zpow_add_one₀ hc0, ← hc_e01, ← zpow_add₀ hc0]
          exact zpow_sq_eq hc2 (even_iff_two_dvd.mpr ⟨-m - 1, by omega⟩)
        rw [show Xq F s ^ (e 0 + 1 - (-e 1 - 1) - l₁) = Xq F s ^ (e 0 + e 1 + 2) * Xq F s ^ (-l₁)
            by rw [← zpow_add₀ hX0]; congr 1; ring,
          show Hq F ^ (-2 * e 0 - 2 - 2 * (-e 1 - 1) +
                (e 0 + (-e 1 - 1) + (e 1 + (-e 1 - 1))) + (e 0 + l₁) - 1) =
              Hq F ^ (e 1 - 3) * Hq F ^ l₁ by rw [← zpow_add₀ hH0]; congr 1; ring]
        linear_combination (Hq F ^ (-2 : ℤ) * chiUnit h2u ϖ (α 1) * chiUnit h2u ϖ (α 0) *
          Xq F s ^ (e 0 + e 1 + 2) * Xq F s ^ (-l₁) * Hq F ^ (e 1 - 3) * Hq F ^ l₁ *
          xiChi h2u ϖ α e 2 l₁) * hc
      rw [hterm, sum_xi_S1_lo h2u ϖ α he12 2 (Or.inr rfl) s]
      linear_combination (chiNegOne h2u ϖ * chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 1) *
        (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 0 + e 1 + 2) *
        sLo (Xq F s ^ (-1 : ℤ) * Hq F) (e 0) (e 1)) *
        (Hq F ^ (-2 : ℤ) * Hq F ^ (e 1 - 3) * ha02 + hH)
    · have hH : Hq F ^ (-2 : ℤ) * Hq F ^ (-3 : ℤ) = Hq F ^ (-5 : ℤ) := by
        rw [← zpow_add₀ hH0]; rfl
      rw [sum_xi_tri_bulk_rho h2u ϖ α he01 he12 1 2 (Or.inl rfl) (Or.inr rfl) s]
      linear_combination (chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) ^ 2 *
        Xq F s ^ (e 0 + 1) * sTri (Xq F s) (Hq F) (e 0) (e 1)) * hH
  have hp11 : partTerm h2u ϖ α e s 1 [({2} : Finset (Fin 3)), {1}, {0}] =
      chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1) *
          Xq F s ^ (e 0 + e 1 + 2) * Hq F ^ (-5 : ℤ) *
          ∑ l₀ ∈ Finset.Icc (-e 2 - 1) (-e 1 - 2),
            chiNegOne h2u ϖ ^ l₀ * Xq F s ^ (-l₀) * Hq F ^ min (e 2 + l₀) 0 *
              xiChi h2u ϖ α e 2 l₀ +
        (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 0 + 1) * Hq F ^ (e 1 - 3) *
          sLo (Xq F s ^ (-1 : ℤ) * Hq F) (e 0) (e 1) * uTail h2u ϖ α e (Xq F s) (Hq F) +
        chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) ^ 2 *
          Xq F s ^ (e 0 + 1) * Hq F ^ (-3 : ℤ) * sTri (Xq F s) (Hq F) (e 0) (e 1) := by
    let g : ℤ → ℤ → ℂ := fun l₀ l₁ ↦
      chiNegOne h2u ϖ ^ (l₀ + l₁ - e 0 - 1) * Xq F s ^ (e 0 + 1 - l₀ - l₁) *
        Hq F ^ (-2 * e 0 - 2 - 2 * l₀ + rhoTildeTwo 1 {2} e l₀ + rhoTildeTwo 1 {1} e l₁ - 1) *
        xiChi h2u ϖ α e 2 l₀ * xiChi h2u ϖ α e 1 l₁ * (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ)
    rw [partTerm_len3_eq h2u ϖ α he0 he01 he12 s 2 1,
      partitionInversion_three_zero_vals.2.2.2.2.2.2,
      show Finset.Icc (-e 2 - 1) (-e 0 - 2) = Finset.Icc (-e 2 - 1) (-e 1 - 1) ∪
          Finset.Icc (-e 1) (-e 0 - 2) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1 h2; omega)]
    simp only [Nat.cast_zero, mul_zero, zpow_zero, one_mul]; congr 1
    · have hstep : ∑ l₀ ∈ Finset.Icc (-e 2 - 1) (-e 1 - 1),
          ∑ l₁ ∈ Finset.Icc (max (-e 1 - 1) (l₀ + 1)) (-e 0 - 2), g l₀ l₁ =
          ∑ l₀ ∈ Finset.Icc (-e 2 - 1) (-e 1 - 1), ((if l₀ ≤ -e 1 - 2 then g l₀ (-e 1 - 1) else 0) +
            ∑ l₁ ∈ Finset.Icc (-e 1) (-e 0 - 2), g l₀ l₁) := by
        refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_; rw [Finset.mem_Icc] at hl₀
        by_cases hle : l₀ ≤ -e 1 - 2
        · rw [show max (-e 1 - 1) (l₀ + 1) = -e 1 - 1 by omega, show Finset.Icc (-e 1 - 1)
              (-e 0 - 2) = insert (-e 1 - 1) (Finset.Icc (-e 1) (-e 0 - 2)) by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp [Finset.mem_Icc]), ite_eq_left_iff.mpr fun h ↦ absurd hle h]
        · rw [show max (-e 1 - 1) (l₀ + 1) = -e 1 by omega,
            ite_eq_right_iff.mpr fun h ↦ absurd h hle, zero_add]
      change (∑ l₀ ∈ Finset.Icc (-e 2 - 1) (-e 1 - 1),
        ∑ l₁ ∈ Finset.Icc (max (-e 1 - 1) (l₀ + 1)) (-e 0 - 2), g l₀ l₁) = _
      rw [hstep, Finset.sum_add_distrib]; congr 1
      · rw [← Finset.sum_filter, show (Finset.Icc (-e 2 - 1) (-e 1 - 1)).filter (· ≤ -e 1 - 2) =
            Finset.Icc (-e 2 - 1) (-e 1 - 2) by
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_; rw [Finset.mem_Icc] at hl₀; dsimp only [g]
        rw [(rhoTildeTwo_three_vals he01 he12).2.2.1 l₀ hl₀.1 (by omega),
          (rhoTildeTwo_three_vals he01 he12).2.1 (-e 1 - 1) le_rfl (by omega),
          min_eq_left (by omega : e 1 + l₀ ≤ 0), min_eq_left (by omega : e 1 + (-e 1 - 1) ≤ 0),
          hbd1, show ∀ c0 x0 h0 xi a1 c1 a0 : ℂ, c0 ^ (l₀ + (-e 1 - 1) - e 0 - 1) * x0 * h0 *
              xi * (a1 * c1) * (a0 * c1) =
              (c0 ^ (l₀ + (-e 1 - 1) - e 0 - 1) * c1) * (c1 * a0 * a1) * x0 * h0 * xi by
            intros; ring, zpow_sq_mul hc2 l₀ ⟨-m - 1, by omega⟩,
          show Xq F s ^ (e 0 + 1 - l₀ - (-e 1 - 1)) = Xq F s ^ (e 0 + e 1 + 2) * Xq F s ^ (-l₀)
            by rw [← zpow_add₀ hX0]; congr 1; ring,
          show Hq F ^ (-2 * e 0 - 2 - 2 * l₀ + (e 0 + l₀ + (e 1 + l₀) + min (e 2 + l₀) 0) +
              (e 0 + (-e 1 - 1) + (e 1 + (-e 1 - 1))) - 1) =
            Hq F ^ (-5 : ℤ) * Hq F ^ min (e 2 + l₀) 0 by simp only [← zpow_add₀ hH0]; congr 1; ring]
        ring
      · rw [uTail_def, mul_comm _ (∑ l₀ ∈ Finset.Icc (-e 2 - 1) (-e 1 - 1), _), Finset.sum_mul]
        refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_; rw [Finset.mem_Icc] at hl₀; dsimp only [g]
        have hinner : ∑ l₁ ∈ Finset.Icc (-e 1) (-e 0 - 2), g l₀ l₁ =
            chiNegOne h2u ϖ ^ l₀ * Xq F s ^ (-l₀) * Hq F ^ min (e 2 + l₀) 0 *
              xiChi h2u ϖ α e 2 l₀ * (Xq F s ^ (e 0 + 1) * Hq F ^ (e 1 - 3) *
                chiUnit h2u ϖ (α 0) * ∑ l₁ ∈ Finset.Icc (-e 1) (-e 0 - 2),
                  chiNegOne h2u ϖ ^ (l₁ - e 0) * Xq F s ^ (-l₁) * Hq F ^ l₁ *
                    xiChi h2u ϖ α e 1 l₁) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
          rw [Finset.mem_Icc] at hl₁; dsimp only [g]
          rw [(rhoTildeTwo_three_vals he01 he12).2.2.1 l₀ hl₀.1 (by omega), hr1 hl₁.1 hl₁.2,
            min_eq_left (by omega : e 1 + l₀ ≤ 0),
            show Xq F s ^ (e 0 + 1 - l₀ - l₁) = Xq F s ^ (-l₀) * Xq F s ^ (e 0 + 1) *
              Xq F s ^ (-l₁) by rw [← zpow_add₀ hX0, ← zpow_add₀ hX0]; congr 1; ring,
            show Hq F ^ (-2 * e 0 - 2 - 2 * l₀ + (e 0 + l₀ + (e 1 + l₀) + min (e 2 + l₀) 0) +
                (e 0 + l₁) - 1) = Hq F ^ min (e 2 + l₀) 0 * Hq F ^ (e 1 - 3) * Hq F ^ l₁ by
              rw [← zpow_add₀ hH0, ← zpow_add₀ hH0]; congr 1; ring]
          have hc : chiNegOne h2u ϖ ^ (l₀ + l₁ - e 0 - 1) * chiNegOne h2u ϖ =
              chiNegOne h2u ϖ ^ l₀ * chiNegOne h2u ϖ ^ (l₁ - e 0) := by
            rw [← zpow_add_one₀ hc0, ← zpow_add₀ hc0]; congr 1; ring
          linear_combination (Xq F s ^ (-l₀) * Xq F s ^ (e 0 + 1) * Xq F s ^ (-l₁) *
            Hq F ^ min (e 2 + l₀) 0 * Hq F ^ (e 1 - 3) * Hq F ^ l₁ * xiChi h2u ϖ α e 2 l₀ *
            xiChi h2u ϖ α e 1 l₁ * chiUnit h2u ϖ (α 0)) * hc
        change (∑ l₁ ∈ Finset.Icc (-e 1) (-e 0 - 2), g l₀ l₁) = _
        rw [hinner, sum_xi_S1_lo h2u ϖ α he12 1 (Or.inl rfl) s]
        linear_combination (chiNegOne h2u ϖ ^ l₀ * Xq F s ^ (-l₀) * Hq F ^ min (e 2 + l₀) 0 *
          xiChi h2u ϖ α e 2 l₀ * (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 0 + 1) * Hq F ^ (e 1 - 3) *
          sLo (Xq F s ^ (-1 : ℤ) * Hq F) (e 0) (e 1)) * ha02
    · exact sum_xi_tri_bulk_rho h2u ϖ α he01 he12 2 1 (Or.inr rfl) (Or.inl rfl) s
  have hut : (chiNegOne h2u ϖ ^ (-e 1 - 1) * Xq F s ^ (-(-e 1 - 1)) *
        Hq F ^ min (e 2 + (-e 1 - 1)) 0 * xiChi h2u ϖ α e 2 (-e 1 - 1)) +
      ∑ l₀ ∈ Finset.Icc (-e 2 - 1) (-e 1 - 2),
        chiNegOne h2u ϖ ^ l₀ * Xq F s ^ (-l₀) * Hq F ^ min (e 2 + l₀) 0 * xiChi h2u ϖ α e 2 l₀ =
      uTail h2u ϖ α e (Xq F s) (Hq F) := by
    rw [uTail_def, show Finset.Icc (-e 2 - 1) (-e 1 - 1) =
        insert (-e 1 - 1) (Finset.Icc (-e 2 - 1) (-e 1 - 2)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp [Finset.mem_Icc]; omega)]
  linear_combination hp12 + d0_part_swap12 h2u ϖ α he0 he01 he12 s + hp5 + hp6 + hp7 + hp8 +
    hp9 + hp4 + hp10 + hp11 + (chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1) *
      Xq F s ^ (e 0 + e 1 + 2) * Hq F ^ (-5 : ℤ)) * hut

private lemma d0_odd_alg {X H c c_e0 a0 a1 etap Xe0 Xe1 Xe2 He0 He1 S11 SLo2 SLoM SLoP ST U : ℂ}
    (hX : X ≠ 0) (hH : H ≠ 0) (hc : c ^ 2 = 1) (ha0 : a0 ^ 2 = 1) (ha1 : a1 ^ 2 = 1)
    (hXe0 : Xe0 ≠ 0) (hXe1 : Xe1 ≠ 0) (hHe0 : He0 ≠ 0) (hHe1 : He1 ≠ 0)
    (hS11 : (1 - X ^ 2 * H ^ (-2 : ℤ)) * S11 =
      X ^ 2 * H ^ (-2 : ℤ) - Xe0 ^ 2 * X ^ 2 * He0 ^ (-2 : ℤ) * H ^ (-2 : ℤ))
    (hSLo2 : (X ^ (-2 : ℤ) - X ^ 2) * SLo2 = Xe0 ^ 2 * X ^ 4 - Xe1 ^ 2 * X ^ 2)
    (hSLoM : (1 - X ^ 2 * H ^ 2) * SLoM = Xe0 * X ^ 3 * He0 * H ^ 3 - Xe1 * X ^ 2 * He1 * H ^ 2)
    (hSLoP : (1 - X ^ 2 * H ^ (-2 : ℤ)) * SLoP =
      Xe0 * X ^ 3 * He0⁻¹ * H ^ (-3 : ℤ) - Xe1 * X ^ 2 * He1⁻¹ * H ^ (-2 : ℤ))
    (hST : (1 - X ^ 2 * H ^ (-2 : ℤ)) * ST = -SLo2 + Xe0 * X ^ 3 * He0⁻¹ * H ^ (-3 : ℤ) * SLoM)
    (hU : (1 - X ^ 2) * U =
      c_e0 * (1 - H ^ (-2 : ℤ)) * (c * a1 * Xe1 * X + a0 * Xe1 * X ^ 2) *
          (1 - etap * Xe2 * Xe1⁻¹) -
        (c * c_e0) * a1 * etap * Xe2 * X * H ^ (-2 : ℤ) * (1 - X ^ 2)) :
    let dm1 : ℂ := 1 - X ^ 2 * H ^ (-2 : ℤ)
    let dm0 : ℂ := 1 - X ^ 2
    let dm2 : ℂ := 1 - X ^ 2 * H ^ 2
    let eta : ℂ := c * a0 * a1
    dm1 * dm0 * dm2 *
        (c_e0 * a0 * Xe0 ^ 3 * X ^ 3 * H ^ (-3 : ℤ) * (1 - H ^ (-2 : ℤ)) +
          c_e0 * a0 * (1 - H ^ (-2 : ℤ)) * Xe0 * X * He0 ^ 2 * H ^ (-5 : ℤ) * S11 +
          c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * Xe0 * X * H ^ (-3 : ℤ) * SLo2 +
          c_e0 * a0 * (1 - H ^ (-2 : ℤ)) * H ^ (-5 : ℤ) * Xe0 * X * ((1 + X ^ (-2 : ℤ)) * SLo2) +
          ((c * c_e0) * a1 * (1 - H ^ (-2 : ℤ)) * Xe0 ^ 2 * Xe1 * X ^ 3 * He1 * He0⁻¹ *
              H ^ (-6 : ℤ) +
            c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * Xe0 ^ 2 * X ^ 2 * He0⁻¹ * H ^ (-6 : ℤ) * SLoM) +
          ((c * c_e0) * a1 * (1 - H ^ (-2 : ℤ)) * Xe1 * X * He0 * He1 * H ^ (-4 : ℤ) +
            c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * He0 * H ^ (-4 : ℤ) *
              (Xe0 * X * He0 * H + SLoM)) * S11 +
          ((1 - H ^ (-2 : ℤ)) * Xe0 ^ 2 * X ^ 2 * He1 * He0⁻¹ * H ^ (-4 : ℤ) * U +
            c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * Xe0 ^ 2 * X ^ 2 * He0⁻¹ * H ^ (-4 : ℤ) * SLoM) +
          ((1 - H ^ (-2 : ℤ)) * He0 * He1 * H ^ (-2 : ℤ) * U +
            c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * He0 * H ^ (-2 : ℤ) *
              (Xe0 * X * He0 * H + SLoM)) * S11 +
          ((c * c_e0) * a1 * (1 - H ^ (-2 : ℤ)) * Xe0 * Xe1 * X ^ 2 * He1 * H ^ (-5 : ℤ) * SLoP +
            c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * Xe0 * X * H ^ (-5 : ℤ) * ST) +
          (eta * Xe0 * Xe1 * X ^ 2 * H ^ (-5 : ℤ) * U +
            (1 - H ^ (-2 : ℤ)) * Xe0 * X * He1 * H ^ (-3 : ℤ) * SLoP * U +
            c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * Xe0 * X * H ^ (-3 : ℤ) * ST)) =
      c_e0 * Xe0 * X ^ 3 * H ^ (-5 : ℤ) *
        ((c * a1) * (Xe1 * Xe0⁻¹ * He0 * He1 * H) * (1 - H ^ (-2 : ℤ)) * dm1 * dm2 *
            (1 - etap * Xe2 * Xe1⁻¹) -
          a0 * (Xe1 * Xe0⁻¹ * X * He0 * He1 * H) * (1 - H ^ (-2 : ℤ)) ^ 2 *
            (H ^ 2 * dm1 + etap * Xe2 * Xe1⁻¹ * dm2) +
          a0 * He0 ^ 2 * H ^ 2 * (1 - H ^ (-2 : ℤ)) * dm0 * dm1 -
          a0 * etap * Xe1 * Xe2 * dm0 * (1 - X ^ 2 * H ^ (-4 : ℤ)) * dm2) := by
  dsimp only; set dm1 : ℂ := 1 - X ^ 2 * H ^ (-2 : ℤ); set dm0 : ℂ := 1 - X ^ 2
  set dm2 : ℂ := 1 - X ^ 2 * H ^ 2; set eta : ℂ := c * a0 * a1
  set rhsU : ℂ := c_e0 * (1 - H ^ (-2 : ℤ)) * (c * a1 * Xe1 * X + a0 * Xe1 * X ^ 2) *
      (1 - etap * Xe2 * Xe1⁻¹) - (c * c_e0) * a1 * etap * Xe2 * X * H ^ (-2 : ℤ) * dm0
  set rhsS11 : ℂ := X ^ 2 * H ^ (-2 : ℤ) - Xe0 ^ 2 * X ^ 2 * He0 ^ (-2 : ℤ) * H ^ (-2 : ℤ)
  set rhsSLoM : ℂ := Xe0 * X ^ 3 * He0 * H ^ 3 - Xe1 * X ^ 2 * He1 * H ^ 2
  set rhsSLoP : ℂ := Xe0 * X ^ 3 * He0⁻¹ * H ^ (-3 : ℤ) - Xe1 * X ^ 2 * He1⁻¹ * H ^ (-2 : ℤ)
  have hST' := congrArg (dm0 * dm2 * c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * Xe0 * X *
    (H ^ (-5 : ℤ) + H ^ (-3 : ℤ)) * ·) hST
  have hSLo2' := congrArg (dm0 * dm2 * c_e0 * a0 * (1 - H ^ (-2 : ℤ)) * Xe0 * X *
    H ^ (-5 : ℤ) * ·) hSLo2
  have hSLoM' := congrArg (dm0 * c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * Xe0 ^ 2 * X ^ 2 * He0⁻¹ *
    (H ^ (-6 : ℤ) + H ^ (-4 : ℤ)) * ·) hSLoM
  have hSLoP' := congrArg (dm0 * dm2 * (c * c_e0) * a1 * (1 - H ^ (-2 : ℤ)) * Xe0 * Xe1 * X ^ 2 *
    He1 * H ^ (-5 : ℤ) * ·) hSLoP
  have hSLoP_U := congrArg (dm2 * (1 - H ^ (-2 : ℤ)) * Xe0 * X * He1 * H ^ (-3 : ℤ) * ·)
    (show (dm1 * SLoP) * (dm0 * U) = rhsSLoP * rhsU by rw [hSLoP, hU])
  have hS11' := congrArg (dm0 * dm2 * c_e0 * (a0 * (1 - H ^ (-2 : ℤ)) *
      (Xe0 * X * He0 ^ 2 * H ^ (-5 : ℤ) + (1 - H ^ (-2 : ℤ)) * He0 *
        (H ^ (-4 : ℤ) + H ^ (-2 : ℤ)) * (Xe0 * X * He0 * H)) +
      c * a1 * (1 - H ^ (-2 : ℤ)) * Xe1 * X * He0 * He1 * H ^ (-4 : ℤ)) * ·) hS11
  have hS11_M := congrArg (dm0 * c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * He0 *
    (H ^ (-4 : ℤ) + H ^ (-2 : ℤ)) * ·) (show (dm1 * S11) * (dm2 * SLoM) = rhsS11 * rhsSLoM by
      rw [hS11, hSLoM])
  have hS11_U := congrArg (dm2 * (1 - H ^ (-2 : ℤ)) * He0 * He1 * H ^ (-2 : ℤ) * ·)
    (show (dm1 * S11) * (dm0 * U) = rhsS11 * rhsU by rw [hS11, hU])
  have hU' := congrArg (dm1 * dm2 * ((1 - H ^ (-2 : ℤ)) * Xe0 ^ 2 * X ^ 2 * He1 * He0⁻¹ *
    H ^ (-4 : ℤ) + eta * Xe0 * Xe1 * X ^ 2 * H ^ (-5 : ℤ)) * ·) hU
  have hS2c : dm1 * dm0 * dm2 * (c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * Xe0 * X * H ^ (-3 : ℤ) +
        c_e0 * a0 * (1 - H ^ (-2 : ℤ)) * H ^ (-5 : ℤ) * Xe0 * X * (1 + X ^ (-2 : ℤ))) -
      dm0 * dm2 * c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * Xe0 * X * (H ^ (-5 : ℤ) + H ^ (-3 : ℤ)) =
      dm0 * dm2 * c_e0 * a0 * (1 - H ^ (-2 : ℤ)) * Xe0 * X * H ^ (-5 : ℤ) *
        (X ^ (-2 : ℤ) - X ^ 2) := by
    simp only [dm1, dm0, dm2, zpow_neg, zpow_ofNat]; field_simp [hX, hH]; ring
  have hMc : dm1 * (dm0 * c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * Xe0 ^ 2 * X ^ 2 * He0⁻¹ *
        (H ^ (-6 : ℤ) + H ^ (-4 : ℤ))) + dm0 * c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * Xe0 * X *
        (H ^ (-5 : ℤ) + H ^ (-3 : ℤ)) * (Xe0 * X ^ 3 * He0⁻¹ * H ^ (-3 : ℤ)) =
      dm0 * c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * Xe0 ^ 2 * X ^ 2 * He0⁻¹ *
        (H ^ (-6 : ℤ) + H ^ (-4 : ℤ)) := by
    simp only [dm1, zpow_neg, zpow_ofNat]; field_simp [hH, hHe0]; ring
  suffices h : dm1 * dm0 * dm2 * (c_e0 * a0 * Xe0 ^ 3 * X ^ 3 * H ^ (-3 : ℤ) * (1 - H ^ (-2 : ℤ)) +
          (c * c_e0) * a1 * (1 - H ^ (-2 : ℤ)) * Xe0 ^ 2 * Xe1 * X ^ 3 * He1 * He0⁻¹ *
            H ^ (-6 : ℤ)) +
      dm0 * dm2 * c_e0 * a0 * (1 - H ^ (-2 : ℤ)) * Xe0 * X * H ^ (-5 : ℤ) *
        (Xe0 ^ 2 * X ^ 4 - Xe1 ^ 2 * X ^ 2) +
      dm0 * c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * Xe0 ^ 2 * X ^ 2 * He0⁻¹ *
        (H ^ (-6 : ℤ) + H ^ (-4 : ℤ)) * rhsSLoM +
      dm0 * dm2 * (c * c_e0) * a1 * (1 - H ^ (-2 : ℤ)) * Xe0 * Xe1 * X ^ 2 * He1 * H ^ (-5 : ℤ) *
        rhsSLoP +
      dm2 * (1 - H ^ (-2 : ℤ)) * Xe0 * X * He1 * H ^ (-3 : ℤ) * (rhsSLoP * rhsU) +
      dm0 * dm2 * c_e0 * (a0 * (1 - H ^ (-2 : ℤ)) * (Xe0 * X * He0 ^ 2 * H ^ (-5 : ℤ) +
          (1 - H ^ (-2 : ℤ)) * He0 * (H ^ (-4 : ℤ) + H ^ (-2 : ℤ)) * (Xe0 * X * He0 * H)) +
        c * a1 * (1 - H ^ (-2 : ℤ)) * Xe1 * X * He0 * He1 * H ^ (-4 : ℤ)) * rhsS11 +
      dm0 * c_e0 * a0 * (1 - H ^ (-2 : ℤ)) ^ 2 * He0 * (H ^ (-4 : ℤ) + H ^ (-2 : ℤ)) *
        (rhsS11 * rhsSLoM) +
      dm2 * (1 - H ^ (-2 : ℤ)) * He0 * He1 * H ^ (-2 : ℤ) * (rhsS11 * rhsU) +
      dm1 * dm2 * ((1 - H ^ (-2 : ℤ)) * Xe0 ^ 2 * X ^ 2 * He1 * He0⁻¹ * H ^ (-4 : ℤ) +
        eta * Xe0 * Xe1 * X ^ 2 * H ^ (-5 : ℤ)) * rhsU =
      c_e0 * Xe0 * X ^ 3 * H ^ (-5 : ℤ) *
        ((c * a1) * (Xe1 * Xe0⁻¹ * He0 * He1 * H) * (1 - H ^ (-2 : ℤ)) * dm1 * dm2 *
            (1 - etap * Xe2 * Xe1⁻¹) -
          a0 * (Xe1 * Xe0⁻¹ * X * He0 * He1 * H) * (1 - H ^ (-2 : ℤ)) ^ 2 *
            (H ^ 2 * dm1 + etap * Xe2 * Xe1⁻¹ * dm2) +
          a0 * He0 ^ 2 * H ^ 2 * (1 - H ^ (-2 : ℤ)) * dm0 * dm1 -
          a0 * etap * Xe1 * Xe2 * dm0 * (1 - X ^ 2 * H ^ (-4 : ℤ)) * dm2) by
    linear_combination hST' + SLo2 * hS2c + hSLo2' + (dm2 * SLoM) * hMc + hSLoM' + hSLoP' +
      hSLoP_U + hS11' + hS11_M + hS11_U + hU' + h
  simp only [dm1, dm0, dm2, eta, rhsU, rhsS11, rhsSLoM, rhsSLoP, zpow_neg, zpow_ofNat]
  field_simp [hX, hH, hXe0, hXe1, hHe0, hHe1]; ring_nf; simp only [hc, ha0, ha1]; ring

end DegreeThreeZeroOddTerms

section DegreeThreeZeroOddMain

private lemma zpow_mul2_eq {x : ℂ} (k : ℤ) : x ^ (2 * k) = (x ^ k) ^ 2 := by
  rw [mul_comm, zpow_mul]; norm_cast

private lemma zpow_mul3_eq {x : ℂ} (k : ℤ) : x ^ (3 * k) = (x ^ k) ^ 3 := by
  rw [mul_comm, zpow_mul]; norm_cast

private lemma sLo2_mul_odd {X : ℂ} (hX : X ≠ 0) {e0 e1 : ℤ} (hlt : e0 < e1) (hodd : Odd (e0 + e1)) :
    (X ^ (-2 : ℤ) - X ^ 2) * sLo (X ^ (-2 : ℤ)) e0 e1 =
      (X ^ e0) ^ 2 * X ^ 4 - (X ^ e1) ^ 2 * X ^ 2 := by
  have hm := mul_sLo_of_lt (zpow_ne_zero (-2) hX) hlt
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Int.not_even_iff_odd.mpr hodd),
    ← zpow_natCast (X ^ (-2 : ℤ)) 2, ← zpow_mul, ← zpow_mul, ← zpow_mul] at hm
  rw [show X ^ (-2 : ℤ) - X ^ 2 = -X ^ 2 * (1 - X ^ ((-2 : ℤ) * (2 : ℕ))) by
      rw [show ((-2 : ℤ) * (2 : ℕ) : ℤ) = -4 by norm_num]
      simp only [zpow_neg, zpow_ofNat]; field_simp [hX]; ring,
    mul_assoc, hm, show -2 * (-e1) = 2 * e1 by ring, show -2 * (-e0 - 1) = 2 * e0 + 2 by ring,
    zpow_add₀ hX, zpow_mul2_eq, zpow_mul2_eq]
  simp only [zpow_ofNat]; ring

private lemma sLoM_mul_odd {X H : ℂ} (hX : X ≠ 0) (hH : H ≠ 0) {e0 e1 : ℤ} (hlt : e0 < e1)
    (hodd : Odd (e0 + e1)) :
    (1 - X ^ 2 * H ^ 2) * sLo (X ^ (-1 : ℤ) * H ^ (-1 : ℤ)) e0 e1 =
      X ^ e0 * X ^ 3 * H ^ e0 * H ^ 3 - X ^ e1 * X ^ 2 * H ^ e1 * H ^ 2 := by
  have hm := mul_sLo_of_lt (mul_ne_zero (zpow_ne_zero (-1) hX) (zpow_ne_zero (-1) hH)) hlt
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Int.not_even_iff_odd.mpr hodd), mul_pow, mul_zpow,
    mul_zpow, ← zpow_natCast (X ^ (-1 : ℤ)) 2, ← zpow_natCast (H ^ (-1 : ℤ)) 2, ← zpow_mul,
    ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul] at hm
  rw [show 1 - X ^ 2 * H ^ 2 = -(X ^ 2 * H ^ 2) * (1 - X ^ ((-1 : ℤ) * (2 : ℕ)) *
      H ^ ((-1 : ℤ) * (2 : ℕ))) by
      rw [show ((-1 : ℤ) * (2 : ℕ) : ℤ) = -2 by norm_num]
      simp only [zpow_neg, zpow_ofNat]; field_simp [hX, hH]; ring,
    mul_assoc, hm, show -1 * (-e1) = e1 by ring, show -1 * (-e0 - 1) = e0 + 1 by ring,
    zpow_add_one₀ hX, zpow_add_one₀ hH]; field_simp [hX, hH]; ring

private lemma sLoP_mul_odd {X H : ℂ} (hX : X ≠ 0) (hH : H ≠ 0) {e0 e1 : ℤ} (hlt : e0 < e1)
    (hodd : Odd (e0 + e1)) :
    (1 - X ^ 2 * H ^ (-2 : ℤ)) * sLo (X ^ (-1 : ℤ) * H) e0 e1 =
      X ^ e0 * X ^ 3 * (H ^ e0)⁻¹ * H ^ (-3 : ℤ) -
        X ^ e1 * X ^ 2 * (H ^ e1)⁻¹ * H ^ (-2 : ℤ) := by
  have hm := mul_sLo_of_lt (mul_ne_zero (zpow_ne_zero (-1) hX) hH) hlt
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Int.not_even_iff_odd.mpr hodd), mul_pow, mul_zpow,
    mul_zpow, ← zpow_natCast (X ^ (-1 : ℤ)) 2, ← zpow_mul, ← zpow_mul, ← zpow_mul] at hm
  rw [show 1 - X ^ 2 * H ^ (-2 : ℤ) = -(X ^ 2 * H ^ (-2 : ℤ)) * (1 - X ^ ((-1 : ℤ) * (2 : ℕ)) *
      H ^ 2) by
      rw [show ((-1 : ℤ) * (2 : ℕ) : ℤ) = -2 by norm_num]
      simp only [zpow_neg, zpow_ofNat]; field_simp [hX, hH]; ring,
    mul_assoc, hm, show -1 * (-e1) = e1 by ring, show -1 * (-e0 - 1) = e0 + 1 by ring,
    zpow_add_one₀ hX, zpow_sub_one₀ hH, zpow_neg, zpow_neg]
  simp only [zpow_neg, zpow_ofNat]; field_simp [hX, hH]; ring

/-- Cleared-denominator form of Theorem 6.3 ($d = 0$, $e_0 + e_1$ odd):
$(1 - q^{-2s-1})(1 - q^{-2s})(1 - q^{-2s+1}) \mathrm{Wh}_{3, 0}(B, s)^\chi$. -/
theorem explicitSiegelSeriesChi_three_odd_zero_mul {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (hodd : Odd (e 0 + e 1)) (s : ℂ) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s + 1)) *
        explicitSiegelSeriesChi h2u hψ ϖ 0 α e (s + 2) =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ 3 *
        chiNegOne h2u ϖ ^ e 0 * q ^ (-((e 0 : ℂ) + 3) * s - (5 / 2 : ℂ)) *
        (chiUnit h2u ϖ (-(α 1)) *
            q ^ (-((e 1 : ℂ) - (e 0 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) *
            (1 - q⁻¹) * (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s + 1)) *
            (1 - chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
              q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ)))) -
          chiUnit h2u ϖ (α 0) *
            q ^ (-((e 1 : ℂ) - (e 0 : ℂ) + 1) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) *
            (1 - q⁻¹) ^ 2 *
            (q * (1 - q ^ (-2 * s - 1)) +
              chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
                q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ))) * (1 - q ^ (-2 * s + 1))) +
          chiUnit h2u ϖ (α 0) * q ^ ((e 0 : ℂ) + 1) *
            (1 - q⁻¹) * (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s - 1)) -
          chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
            q ^ (-((e 1 : ℂ) + (e 2 : ℂ)) * s) *
            (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s - 2)) * (1 - q ^ (-2 * s + 1))) := by
  dsimp only; set q : ℂ := (Nat.card 𝓀[F] : ℂ); have hq0 : q ≠ 0 := natCard_ne_zero
  obtain ⟨X, hX⟩ : ∃ X : ℂ, X = q ^ (-s) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℂ, H = q ^ (1 / 2 : ℂ) := ⟨_, rfl⟩
  have hX0 : X ≠ 0 := by rw [hX]; exact Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hH0 : H ≠ 0 := by rw [hH]; exact cpow_half_ne_zero hq0
  have hXq : Xq F s = X := hX.symm; have hHq : Hq F = H := hH.symm
  have hlt : e 0 < e 1 := by rcases hodd with ⟨m, hm⟩; omega
  rcases cpow_d0_pref_odd hq0 s hX hH (e 0) (e 1) (e 2) with
    ⟨⟨hqm1, hq0s, hqp1, hqm2, hqinv⟩, ⟨hq_pref, hq_e01, hq_e10, hq_e21, hq_e10p, hq_e12⟩⟩
  set c := chiNegOne h2u ϖ; set c_e0 := c ^ e 0
  set a0 := chiUnit h2u ϖ (α 0); set a1 := chiUnit h2u ϖ (α 1)
  set etap := (c * a0 * a1) ^ (e 1 + e 2)
  have hH2 : H ^ (2 : ℤ) = q := by rw [hH]; exact cpow_half_sq_zpow q
  have hX2 : X ^ (2 : ℤ) = X ^ 2 := zpow_ofNat X 2
  have hH2n : H ^ (2 : ℤ) = H ^ 2 := zpow_ofNat H 2
  have hX3 : X ^ (3 : ℤ) = X ^ 3 := zpow_ofNat X 3
  have hXm1 : X ^ (-1 : ℤ) = X⁻¹ := zpow_neg_one X; have hHm1 : H ^ (-1 : ℤ) = H⁻¹ := zpow_neg_one H
  have hs11 := dm_mul_s11 hX0 hH0 he0
  rw [zpow_add₀ hX0, zpow_mul2_eq, zpow_ofNat,
    show H ^ (-2 * e 0 - 2) = (H ^ e 0) ^ (-2 : ℤ) * H ^ (-2 : ℤ) by
      rw [show -2 * e 0 - 2 = e 0 * (-2 : ℤ) + (-2 : ℤ) by ring, zpow_add₀ hH0, zpow_mul],
    ← mul_assoc] at hs11
  have hST := dm_mul_sTri hX0 hH0 (e 0) (e 1)
  rw [← hXm1, ← hHm1, show X ^ (e 0 + 3) = X ^ e 0 * X ^ 3 by rw [zpow_add₀ hX0, hX3],
    show H ^ (-e 0 - 3) = (H ^ e 0)⁻¹ * H ^ (-3 : ℤ) by
      rw [sub_eq_add_neg, zpow_add₀ hH0, zpow_neg], ← mul_assoc] at hST
  have hU := d0_mul_uTail_odd h2u ϖ α he01 he12 hodd hX0
  dsimp only at hU
  rw [← hH, show chiNegOne h2u ϖ ^ e 1 = c * c_e0 by
      dsimp [c, c_e0]; rcases hodd with ⟨m, hm⟩
      rw [zpow_sq_eq (chiNegOne_sq h2u ϖ) (b := e 0 + 1) ⟨m - e 0, by omega⟩,
        zpow_add_one₀ (chiNegOne_ne_zero h2u ϖ), mul_comm],
    show X ^ (e 1 + 1) = X ^ e 1 * X by rw [zpow_add_one₀ hX0],
    show X ^ (e 1 + 2) = X ^ e 1 * X ^ 2 by rw [zpow_add₀ hX0, hX2],
    show X ^ (e 2 + 1) = X ^ e 2 * X by rw [zpow_add_one₀ hX0],
    show X ^ (e 2 - e 1) = X ^ e 2 * (X ^ e 1)⁻¹ by rw [zpow_sub₀ hX0, div_eq_mul_inv]] at hU
  change (1 - X ^ 2) * uTail h2u ϖ α e X H =
      c_e0 * (1 - H ^ (-2 : ℤ)) * (c * a1 * (X ^ e 1 * X) + a0 * (X ^ e 1 * X ^ 2)) *
          (1 - etap * (X ^ e 2 * (X ^ e 1)⁻¹)) -
        c * c_e0 * a1 * etap * (X ^ e 2 * X) * H ^ (-2 : ℤ) * (1 - X ^ 2) at hU
  have halg := d0_odd_alg (c := c) (c_e0 := c_e0) (a0 := a0) (a1 := a1) (etap := etap)
    (Xe0 := X ^ e 0) (Xe1 := X ^ e 1) (Xe2 := X ^ e 2) (He0 := H ^ e 0) (He1 := H ^ e 1)
    hX0 hH0 (chiNegOne_sq h2u ϖ) (chiUnit_sq h2u ϖ (α 0)) (chiUnit_sq h2u ϖ (α 1))
    (zpow_ne_zero _ hX0) (zpow_ne_zero _ hX0) (zpow_ne_zero _ hH0) (zpow_ne_zero _ hH0)
    hs11 (sLo2_mul_odd hX0 hlt hodd) (sLoM_mul_odd hX0 hH0 hlt hodd)
    (sLoP_mul_odd hX0 hH0 hlt hodd) hST (by convert hU using 1; ring)
  dsimp only at halg
  rw [explicitSiegelSeriesChi_zero, explicitSiegelZeroChi_three_split h2u hψ ϖ α he01 he12 s,
    mul_left_comm ((1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s + 1)))
      (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ 3),
    hqm1, hq0s, hqp1, hqm2, hqinv, hq_pref, hq_e01, hq_e10, hq_e21, hq_e10p, hq_e12, ← hH2,
    chiUnit_neg, chiUnit_neg, chiUnit_mul,
    show chiNegOne h2u ϖ * (chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) = c * a0 * a1 by
      dsimp [c, a0, a1]; ring,
    mul_assoc (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ 3),
    mul_assoc (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ 3)]
  congr 1
  rw [d0_sum_odd h2u ϖ α he0 he01 he12 hodd s, hXq, hHq,
    show X ^ (3 * e 0 + 3) = (X ^ e 0) ^ 3 * X ^ 3 by rw [zpow_add₀ hX0, zpow_mul3_eq, hX3],
    show X ^ (2 * e 0 + 2) = (X ^ e 0) ^ 2 * X ^ 2 by rw [zpow_add₀ hX0, zpow_mul2_eq, hX2],
    show X ^ (2 * e 0 + e 1 + 3) = (X ^ e 0) ^ 2 * X ^ e 1 * X ^ 3 by
      rw [zpow_add₀ hX0, zpow_add₀ hX0, zpow_mul2_eq, hX3],
    show X ^ (e 0 + e 1 + 2) = X ^ e 0 * X ^ e 1 * X ^ 2 by rw [zpow_add₀ hX0, zpow_add₀ hX0, hX2],
    show X ^ (e 0 + 1) = X ^ e 0 * X by rw [zpow_add_one₀ hX0],
    show X ^ (e 1 + 1) = X ^ e 1 * X by rw [zpow_add_one₀ hX0],
    show X ^ (e 1 - e 0) = X ^ e 1 * (X ^ e 0)⁻¹ by rw [zpow_sub₀ hX0, div_eq_mul_inv],
    show X ^ (e 2 - e 1) = X ^ e 2 * (X ^ e 1)⁻¹ by rw [zpow_sub₀ hX0, div_eq_mul_inv],
    show X ^ (e 1 - e 0 + 1) = X ^ e 1 * (X ^ e 0)⁻¹ * X by
      rw [zpow_add_one₀ hX0, zpow_sub₀ hX0, div_eq_mul_inv],
    show X ^ (e 1 + e 2) = X ^ e 1 * X ^ e 2 by rw [zpow_add₀ hX0],
    show X ^ (e 0 + 3) = X ^ e 0 * X ^ 3 by rw [zpow_add₀ hX0, hX3],
    show H ^ (2 * e 0 - 5) = (H ^ e 0) ^ 2 * H ^ (-5 : ℤ) by
      rw [sub_eq_add_neg, zpow_add₀ hH0, zpow_mul2_eq],
    show H ^ (2 * e 0 + 2) = (H ^ e 0) ^ 2 * H ^ 2 by rw [zpow_add₀ hH0, zpow_mul2_eq, hH2n],
    show H ^ (e 1 - e 0 - 6) = H ^ e 1 * (H ^ e 0)⁻¹ * H ^ (-6 : ℤ) by
      rw [sub_eq_add_neg, zpow_add₀ hH0, zpow_sub₀ hH0, div_eq_mul_inv],
    show H ^ (-e 0 - 6) = (H ^ e 0)⁻¹ * H ^ (-6 : ℤ) by
      rw [sub_eq_add_neg, zpow_add₀ hH0, zpow_neg],
    show H ^ (e 0 + e 1 - 4) = H ^ e 0 * H ^ e 1 * H ^ (-4 : ℤ) by
      rw [sub_eq_add_neg, zpow_add₀ hH0, zpow_add₀ hH0],
    show H ^ (e 0 - 4) = H ^ e 0 * H ^ (-4 : ℤ) by rw [sub_eq_add_neg, zpow_add₀ hH0],
    show H ^ (e 0 + 1) = H ^ e 0 * H by rw [zpow_add_one₀ hH0],
    show H ^ (e 1 - e 0 - 4) = H ^ e 1 * (H ^ e 0)⁻¹ * H ^ (-4 : ℤ) by
      rw [sub_eq_add_neg, zpow_add₀ hH0, zpow_sub₀ hH0, div_eq_mul_inv],
    show H ^ (-e 0 - 4) = (H ^ e 0)⁻¹ * H ^ (-4 : ℤ) by
      rw [sub_eq_add_neg, zpow_add₀ hH0, zpow_neg],
    show H ^ (e 0 + e 1 - 2) = H ^ e 0 * H ^ e 1 * H ^ (-2 : ℤ) by
      rw [sub_eq_add_neg, zpow_add₀ hH0, zpow_add₀ hH0],
    show H ^ (e 0 - 2) = H ^ e 0 * H ^ (-2 : ℤ) by rw [sub_eq_add_neg, zpow_add₀ hH0],
    show H ^ (e 1 - 5) = H ^ e 1 * H ^ (-5 : ℤ) by rw [sub_eq_add_neg, zpow_add₀ hH0],
    show H ^ (e 1 - 3) = H ^ e 1 * H ^ (-3 : ℤ) by rw [sub_eq_add_neg, zpow_add₀ hH0],
    show H ^ (e 0 + e 1 + 1) = H ^ e 0 * H ^ e 1 * H by
      rw [zpow_add_one₀ hH0, zpow_add₀ hH0],
    hX2, hH2n]
  linear_combination halg

/-- **Theorem 6.3 ($d = 0$, $e_0 + e_1$ odd):** explicit evaluation of
$\mathrm{Wh}_{3, 0}(B, s)^\chi = S_{3, 0}(B, s + 2)^\chi$. -/
theorem explicitSiegelSeriesChi_three_odd_zero {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (hodd : Odd (e 0 + e 1)) (s : ℂ)
    (hqm : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s - 1) ≠ 0)
    (hq0 : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s) ≠ 0)
    (hqp : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s + 1) ≠ 0) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    explicitSiegelSeriesChi h2u hψ ϖ 0 α e (s + 2) =
      (1 - q ^ (-2 * s - 1))⁻¹ * (1 - q ^ (-2 * s))⁻¹ * (1 - q ^ (-2 * s + 1))⁻¹ *
        (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ 3 *
          chiNegOne h2u ϖ ^ e 0 * q ^ (-((e 0 : ℂ) + 3) * s - (5 / 2 : ℂ)) *
          (chiUnit h2u ϖ (-(α 1)) *
              q ^ (-((e 1 : ℂ) - (e 0 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) *
              (1 - q⁻¹) * (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s + 1)) *
              (1 - chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
                q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ)))) -
            chiUnit h2u ϖ (α 0) *
              q ^ (-((e 1 : ℂ) - (e 0 : ℂ) + 1) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) *
              (1 - q⁻¹) ^ 2 *
              (q * (1 - q ^ (-2 * s - 1)) +
                chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
                  q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ))) * (1 - q ^ (-2 * s + 1))) +
            chiUnit h2u ϖ (α 0) * q ^ ((e 0 : ℂ) + 1) *
              (1 - q⁻¹) * (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s - 1)) -
            chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
              q ^ (-((e 1 : ℂ) + (e 2 : ℂ)) * s) *
              (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s - 2)) * (1 - q ^ (-2 * s + 1)))) := by
  dsimp only
  set d1 := 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s - 1)
  set d0 := 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s)
  set d2 := 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s + 1)
  have hmul := explicitSiegelSeriesChi_three_odd_zero_mul h2u hψ ϖ α e he0 he01 he12 hodd s
  dsimp only at hmul
  calc explicitSiegelSeriesChi h2u hψ ϖ 0 α e (s + 2)
      = (d1 * d0 * d2)⁻¹ * (d1 * d0 * d2 * explicitSiegelSeriesChi h2u hψ ϖ 0 α e (s + 2)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero hqm hq0) hqp), one_mul]
    _ = (d1 * d0 * d2)⁻¹ * _ := by rw [hmul]
    _ = d1⁻¹ * d0⁻¹ * d2⁻¹ * _ := by rw [mul_inv, mul_inv]

end DegreeThreeZeroOddMain

end Papers.arxiv_2302_04429
