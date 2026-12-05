module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritro Pathak, "Open intervals in sums and
   products of Cantor sets", arXiv:2307.08135 (2023-07-16 preprint),
   https://arxiv.org/abs/2307.08135. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2307_08135.Prelims
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Homogeneous Sumsets: Lemma 2, Theorem 3 (Repaired), and Section 8 $C^1$ Sumsets

This module formalizes all homogeneous-Cantor-set sumset results of `arXiv:2307.08135`:

- **Section 8 $C^1$ sumsets** (`c1SumInterval_subset`, `c1SumInterval_subset_anti`,
  `c1SumInterval_subset_of_hasDerivAt`,
  `c1SumInterval_subset_of_hasDerivAt_anti`):
  $I_\phi \subseteq \Gamma_{\alpha, \phi}$ for monotone bi-Lipschitz maps $\phi$ on
  $[\frac{1+\alpha}{2}, 1]$ with $0 < g_2 \le |\phi'(x)| \le g_1$.
- **Lemma 2** (`lemma2_sameSumInterval_subset`): $I \subseteq \Gamma_{\alpha, m}$ for all
  $\alpha \in (0, 1)$ and $m \ge 1$.
- **Theorem 3 (repaired)** (`theorem3_IPrime_connected`, `theorem3_IPrime_disjoint`,
  `theorem3_IDoublePrime_connected`, `theorem3_IDoublePrime_disjoint`,
  `theorem3_disjoint_union_subset`): exact single-interval / disjoint-union dichotomy and exact
  measure/length formulas for $I'$ and $I''$, plus $I' \cup I'' \subseteq \Gamma_{\alpha, m}$ and
  $\sup I'' < \inf I'$.

## Main declarations

- `Papers.arxiv_2307_08135.lemma2_sameSumInterval_subset`
- `Papers.arxiv_2307_08135.c1SumInterval_subset`,
  `Papers.arxiv_2307_08135.c1SumInterval_subset_anti`,
  `Papers.arxiv_2307_08135.c1SumInterval_subset_of_hasDerivAt`,
  `Papers.arxiv_2307_08135.c1SumInterval_subset_of_hasDerivAt_anti`
- `Papers.arxiv_2307_08135.sameSumShiftUpper`, `Papers.arxiv_2307_08135.sameSumShiftLower`,
  `Papers.arxiv_2307_08135.sameSumIUpper`, `Papers.arxiv_2307_08135.sameSumILower`,
  `Papers.arxiv_2307_08135.sameSumIPrime`, `Papers.arxiv_2307_08135.sameSumIDoublePrime`,
  `Papers.arxiv_2307_08135.sameSumIDoublePrimeExpr`,
  `Papers.arxiv_2307_08135.theorem3_IPrime_connected`,
  `Papers.arxiv_2307_08135.theorem3_IPrime_disjoint`,
  `Papers.arxiv_2307_08135.theorem3_IDoublePrime_connected`,
  `Papers.arxiv_2307_08135.theorem3_IDoublePrime_disjoint`,
  `Papers.arxiv_2307_08135.theorem3_disjoint_union_subset`

## Source correspondence

- `main.tex`:
  - Section 2 / Section 3, Lemma 2 `\label{thm:thm2}` (lines 164–167, 268–461):
    `lemma2_sameSumInterval_subset`
  - Section 2 / Section 4, Theorem 3 (lines 182–197, 467–592):
    `theorem3_IPrime_connected`, `theorem3_IPrime_disjoint`, `theorem3_IDoublePrime_connected`,
    `theorem3_IDoublePrime_disjoint`, `theorem3_disjoint_union_subset`
  - Section 8, $C^1$ sumsets (lines 1079–1088): `c1SumInterval_subset`,
    `c1SumInterval_subset_anti`, `c1SumInterval_subset_of_hasDerivAt`,
    `c1SumInterval_subset_of_hasDerivAt_anti`

## Formalization Notes

See `README.md#formalization-notes` for Theorem 3's reversed $\alpha_1(m)$ inequality,
$I'$/$I''$ factor-of-$2$ length discrepancy, and non-interval behavior of $I''$.
-/

@[expose] public section

namespace Papers.arxiv_2307_08135

open PaperLib.MeasureTheory MeasureTheory Set Filter

section UnifiedHomogeneousSumset

private lemma c1_count_thickness_lower {α g₁ g₂ : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hg₂ : 0 < g₂) (hg₁₂ : g₂ ≤ g₁) :
    1 ≤ ((c1SumR α g₁ g₂ : ℝ) - 1) * ((g₂ / g₁) * ((1 - α) / (2 * α))) := by
  have hg₁ : 0 < g₁ := hg₂.trans_le hg₁₂
  have hs_pos : 1 ≤ c1SumS g₁ g₂ := by
    rw [c1SumS_def]
    exact Nat.ceil_pos.mpr (div_pos hg₁ hg₂)
  have hs_le : g₁ / g₂ ≤ (c1SumS g₁ g₂ : ℝ) := by
    rw [c1SumS_def]
    exact Nat.le_ceil _
  have hr_eq : (c1SumR α g₁ g₂ : ℝ) = 2 * (c1SumS g₁ g₂ : ℝ) + 2 * (c1SumK α g₁ g₂ : ℝ) := by
    rw [c1SumR_def]; push_cast; ring
  have h2s_ge : g₁ / g₂ ≤ 2 * (c1SumS g₁ g₂ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (c1SumS g₁ g₂ : ℝ) := Nat.one_le_cast.mpr hs_pos
    linarith
  have hfac_pos : 0 < (g₂ / g₁) * ((1 - α) / (2 * α)) := by
    have : 0 < 1 - α := by linarith
    positivity
  by_cases hgt : 1 / 3 < α
  · have hk_le : ((3 * α - 1) / 2) / ((g₂ / g₁) * ((1 - α ^ 2) / 4)) ≤
        (c1SumK α g₁ g₂ : ℝ) := by
      rw [c1SumK_def]
      simp only [hgt, ↓reduceIte]
      exact Nat.le_ceil _
    have h1a2 : 0 < 1 - α ^ 2 := by nlinarith
    have hprod_ge : (g₁ / g₂) * (1 + 4 * (3 * α - 1) / (1 - α ^ 2)) ≤
        (c1SumR α g₁ g₂ : ℝ) - 1 := by
      have hk_rew : ((3 * α - 1) / 2) / ((g₂ / g₁) * ((1 - α ^ 2) / 4)) =
          (g₁ / g₂) * (2 * (3 * α - 1) / (1 - α ^ 2)) := by
        field_simp [hg₁.ne', hg₂.ne', h1a2.ne']
        ring
      have hrhs_eq : (g₁ / g₂) * (1 + 4 * (3 * α - 1) / (1 - α ^ 2)) =
          (g₁ / g₂) + 2 * ((g₁ / g₂) * (2 * (3 * α - 1) / (1 - α ^ 2))) := by ring
      rw [hk_rew] at hk_le
      linarith
    have halg : (g₁ / g₂) * (1 + 4 * (3 * α - 1) / (1 - α ^ 2)) *
        ((g₂ / g₁) * ((1 - α) / (2 * α))) =
        (1 - α) / (2 * α) + 2 * (3 * α - 1) / (α * (1 + α)) := by
      have h1pa : 1 + α ≠ 0 := by linarith
      have h1ma : 1 - α ≠ 0 := by linarith
      have heq : 1 - α ^ 2 = (1 - α) * (1 + α) := by ring
      field_simp [hg₁.ne', hg₂.ne', h0.ne', h1a2.ne', h1pa, h1ma]
      ring
    have hquad : 1 ≤ (1 - α) / (2 * α) + 2 * (3 * α - 1) / (α * (1 + α)) := by
      rw [← sub_nonneg]
      have h1pa : 0 < 1 + α := by linarith
      have heq : (1 - α) / (2 * α) + 2 * (3 * α - 1) / (α * (1 + α)) - 1 =
          (3 * α - 1) * (3 - α) / (2 * α * (1 + α)) := by
        field_simp [h0.ne', h1pa.ne']
        ring
      rw [heq]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    calc 1 ≤ (1 - α) / (2 * α) + 2 * (3 * α - 1) / (α * (1 + α)) := hquad
      _ = (g₁ / g₂) * (1 + 4 * (3 * α - 1) / (1 - α ^ 2)) *
          ((g₂ / g₁) * ((1 - α) / (2 * α))) := halg.symm
      _ ≤ ((c1SumR α g₁ g₂ : ℝ) - 1) * ((g₂ / g₁) * ((1 - α) / (2 * α))) :=
          mul_le_mul_of_nonneg_right hprod_ge hfac_pos.le
  · have htau_ge : 1 ≤ (1 - α) / (2 * α) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hk0 : (0 : ℝ) ≤ (c1SumK α g₁ g₂ : ℝ) := Nat.cast_nonneg _
    have hprod_ge : g₁ / g₂ ≤ (c1SumR α g₁ g₂ : ℝ) - 1 := by linarith
    calc 1 = (g₁ / g₂) * (g₂ / g₁) * 1 := by field_simp [hg₁.ne', hg₂.ne']
      _ ≤ (g₁ / g₂) * (g₂ / g₁) * ((1 - α) / (2 * α)) :=
          mul_le_mul_of_nonneg_left htau_ge (by positivity)
      _ = (g₁ / g₂) * ((g₂ / g₁) * ((1 - α) / (2 * α))) := by ring
      _ ≤ ((c1SumR α g₁ g₂ : ℝ) - 1) * ((g₂ / g₁) * ((1 - α) / (2 * α))) :=
          mul_le_mul_of_nonneg_right hprod_ge hfac_pos.le

private lemma branch_Icc_eq_rightHalf {α : ℝ} :
    Set.Icc (centralBranchLeft α 1 (fun _ ↦ true))
        (centralBranchLeft α 1 (fun _ ↦ true) + ((1 - α) / 2) ^ 1) =
      Set.Icc ((1 + α) / 2) 1 := by
  simp only [centralBranchLeft_succ, ↓reduceIte, centralBranchLeft_zero, mul_zero,
    add_zero, pow_one]
  congr 1
  ring

private lemma continuousOn_of_lipschitz {S : Set ℝ} {g₁ : ℝ} (hg₁ : 0 < g₁) {φ : ℝ → ℝ}
    (hlip : ∀ x ∈ S, ∀ y ∈ S, |φ y - φ x| ≤ g₁ * |y - x|) : ContinuousOn φ S := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε / g₁, div_pos hε hg₁, fun y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  calc |φ y - φ x| ≤ g₁ * |y - x| := hlip x hx y hy
    _ < g₁ * (ε / g₁) := mul_lt_mul_of_pos_left hxy hg₁
    _ = ε := mul_div_cancel₀ ε hg₁.ne'

private lemma sumset_branch_eq_Icc_of_hasThickness {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {r : ℕ} (hr : 2 ≤ r) {f : ℝ → ℝ} {a b τ : ℝ} (hτ : 0 < τ)
    (hrτ : 1 ≤ ((r : ℝ) - 1) * τ)
    (hK_comp : IsCompact (f '' (centralCantorSet α ∩ Set.Icc ((1 + α) / 2) 1)))
    (ha_mem : a ∈ f '' (centralCantorSet α ∩ Set.Icc ((1 + α) / 2) 1))
    (hb_mem : b ∈ f '' (centralCantorSet α ∩ Set.Icc ((1 + α) / 2) 1))
    (hbd : ∀ y ∈ f '' (centralCantorSet α ∩ Set.Icc ((1 + α) / 2) 1), y ∈ Set.Icc a b)
    (hT : HasThickness (f '' (centralCantorSet α ∩ Set.Icc ((1 + α) / 2) 1)) τ) :
    (fun x : Fin r → ℝ ↦ ∑ j, x j) ''
        (Set.univ.pi fun _ ↦ f '' (centralCantorSet α ∩ Set.Icc ((1 + α) / 2) 1)) =
      Set.Icc ((r : ℝ) * a) ((r : ℝ) * b) := by
  let F0 := f '' (centralCantorSet α ∩ Set.Icc ((1 + α) / 2) 1)
  have hF0_ne : F0.Nonempty := ⟨a, ha_mem⟩
  have hinf : sInf F0 = a :=
    le_antisymm (csInf_le hK_comp.bddBelow ha_mem) (le_csInf hF0_ne fun y hy ↦ (hbd y hy).1)
  have hsup : sSup F0 = b :=
    le_antisymm (csSup_le hF0_ne fun y hy ↦ (hbd y hy).2) (le_csSup hK_comp.bddAbove hb_mem)
  have hgap_cov : ∀ (j₀ : Fin r) (u v : ℝ), IsBoundedGap F0 u v →
      v - u ≤ ∑ _j ∈ Finset.univ.erase j₀,
        min (sSup F0 - sInf F0) ((τ / (1 + τ)) * ((1 + τ) * (v - u))) := by
    intro j₀ u v huv
    rw [isBoundedGap_iff] at huv
    have huv_le : v - u ≤ sSup F0 - sInf F0 :=
      sub_le_sub (le_csSup hK_comp.bddAbove huv.2.2.1) (csInf_le hK_comp.bddBelow huv.2.1)
    have ht_eq : (τ / (1 + τ)) * ((1 + τ) * (v - u)) = τ * (v - u) := by
      have hpos : 0 < 1 + τ := by linarith
      field_simp [hpos.ne']
    rw [ht_eq]
    have hcard : ((Finset.univ.erase j₀ : Finset (Fin r)).card : ℝ) = (r : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    have hcard_ge1 : (1 : ℝ) ≤ (r : ℝ) - 1 := by
      have hle : (1 : ℕ) ≤ r - 1 := by omega
      have hcast : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr hle
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
    rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_min_of_nonneg _ _ (by linarith)]
    refine le_min ?_ ?_
    · exact huv_le.trans (le_mul_of_one_le_left
        (sub_nonneg.mpr (csInf_le_csSup hF0_ne hK_comp.bddBelow hK_comp.bddAbove)) hcard_ge1)
    · rw [← mul_assoc]
      exact le_mul_of_one_le_left (sub_nonneg.mpr huv.1.le) hrτ
  have hres := sumset_eq_Icc_of_hasThickness (k := r) (fun _ ↦ F0) (fun _ ↦ τ)
    (fun _ ↦ hK_comp) (fun _ ↦ hF0_ne) (fun _ ↦ hτ) (fun _ ↦ hT) hgap_cov
  simpa [hinf, hsup, Finset.sum_const, nsmul_eq_mul] using hres

private lemma c1_rightBranch_eq_Icc_of_mono {α g₁ g₂ : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hg₂ : 0 < g₂) (hg₁₂ : g₂ ≤ g₁) {φ : ℝ → ℝ}
    (hmono : StrictMonoOn φ (Set.Icc ((1 + α) / 2) 1))
    (hlip : ∀ x y, x ∈ Set.Icc ((1 + α) / 2) 1 → y ∈ Set.Icc ((1 + α) / 2) 1 →
      x ≤ y → g₂ * (y - x) ≤ φ y - φ x ∧ φ y - φ x ≤ g₁ * (y - x)) :
    (fun x : Fin (c1SumR α g₁ g₂) → ℝ ↦ ∑ j, x j) ''
        (Set.univ.pi fun _ ↦ φ '' (centralCantorSet α ∩ Set.Icc ((1 + α) / 2) 1)) =
      Set.Icc
        ((c1SumR α g₁ g₂ : ℝ) * φ ((1 + α) / 2))
        ((c1SumR α g₁ g₂ : ℝ) * φ 1) := by
  let w₁ : Fin 1 → Bool := fun _ ↦ true
  have hI₀ := branch_Icc_eq_rightHalf (α := α)
  let K : Set ℝ := centralCantorSet α ∩ Set.Icc ((1 + α) / 2) 1
  have hK_comp : IsCompact K := (isCompact_centralCantorSet h0.le h1).inter_right isClosed_Icc
  have hg₁ : 0 < g₁ := hg₂.trans_le hg₁₂
  have hcont : ContinuousOn φ (Set.Icc ((1 + α) / 2) 1) :=
    continuousOn_of_lipschitz hg₁ fun x hx y hy ↦ by
      rcases le_total x y with hxy | hyx
      · have hbd := hlip x y hx hy hxy
        have hpos : 0 ≤ φ y - φ x := (mul_nonneg hg₂.le (sub_nonneg.mpr hxy)).trans hbd.1
        rw [abs_of_nonneg hpos, abs_of_nonneg (sub_nonneg.mpr hxy)]
        exact hbd.2
      · have hbd := hlip y x hy hx hyx
        have hpos : 0 ≤ φ x - φ y := (mul_nonneg hg₂.le (sub_nonneg.mpr hyx)).trans hbd.1
        rw [abs_sub_comm, abs_of_nonneg hpos, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)]
        exact hbd.2
  have hu_le : (1 + α) / 2 ≤ 1 := by linarith
  have ha_mem : (1 + α) / 2 ∈ K :=
    ⟨one_add_div_two_mem_centralCantorSet h0.le h1.le, left_mem_Icc.mpr hu_le⟩
  have hb_mem : (1 : ℝ) ∈ K := ⟨one_mem_centralCantorSet α, right_mem_Icc.mpr hu_le⟩
  let τ₀ := (g₂ / g₁) * ((1 - α) / (2 * α))
  have hτ₀_pos : 0 < τ₀ := by
    have : 0 < 1 - α := by linarith
    positivity
  have hT₀ : HasThickness (φ '' K) τ₀ := by
    have hT := hasThickness_image_of_strictMonoOn h0 h1 w₁ hg₂ hg₁₂ (hI₀ ▸ hmono)
      fun x y hx hy hxy ↦ hlip x y (hI₀ ▸ hx) (hI₀ ▸ hy) hxy
    rwa [hI₀] at hT
  have hs_pos : 1 ≤ c1SumS g₁ g₂ := by
    rw [c1SumS_def]; exact Nat.ceil_pos.mpr (div_pos hg₁ hg₂)
  have hr_ge2 : 2 ≤ c1SumR α g₁ g₂ := by rw [c1SumR_def]; omega
  refine sumset_branch_eq_Icc_of_hasThickness h0 h1 hr_ge2 hτ₀_pos
    (c1_count_thickness_lower h0 h1 hg₂ hg₁₂)
    (hK_comp.image_of_continuousOn (hcont.mono inter_subset_right))
    (mem_image_of_mem φ ha_mem) (mem_image_of_mem φ hb_mem) ?_ hT₀
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hmono.monotoneOn ha_mem.2 hx.2 hx.2.1, hmono.monotoneOn hx.2 hb_mem.2 hx.2.2⟩

private lemma c1_rightBranch_eq_Icc_of_anti {α g₁ g₂ : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hg₂ : 0 < g₂) (hg₁₂ : g₂ ≤ g₁) {φ : ℝ → ℝ}
    (hanti : StrictAntiOn φ (Set.Icc ((1 + α) / 2) 1))
    (hlip : ∀ x y, x ∈ Set.Icc ((1 + α) / 2) 1 → y ∈ Set.Icc ((1 + α) / 2) 1 →
      x ≤ y → g₂ * (y - x) ≤ φ x - φ y ∧ φ x - φ y ≤ g₁ * (y - x)) :
    (fun x : Fin (c1SumR α g₁ g₂) → ℝ ↦ ∑ j, x j) ''
        (Set.univ.pi fun _ ↦ φ '' (centralCantorSet α ∩ Set.Icc ((1 + α) / 2) 1)) =
      Set.Icc
        ((c1SumR α g₁ g₂ : ℝ) * φ 1)
        ((c1SumR α g₁ g₂ : ℝ) * φ ((1 + α) / 2)) := by
  let w₁ : Fin 1 → Bool := fun _ ↦ true
  have hI₀ := branch_Icc_eq_rightHalf (α := α)
  let K : Set ℝ := centralCantorSet α ∩ Set.Icc ((1 + α) / 2) 1
  have hK_comp : IsCompact K := (isCompact_centralCantorSet h0.le h1).inter_right isClosed_Icc
  have hg₁ : 0 < g₁ := hg₂.trans_le hg₁₂
  have hcont : ContinuousOn φ (Set.Icc ((1 + α) / 2) 1) :=
    continuousOn_of_lipschitz hg₁ fun x hx y hy ↦ by
      rcases le_total x y with hxy | hyx
      · have hbd := hlip x y hx hy hxy
        have hpos : 0 ≤ φ x - φ y := (mul_nonneg hg₂.le (sub_nonneg.mpr hxy)).trans hbd.1
        rw [abs_sub_comm, abs_of_nonneg hpos, abs_of_nonneg (sub_nonneg.mpr hxy)]
        exact hbd.2
      · have hbd := hlip y x hy hx hyx
        have hpos : 0 ≤ φ y - φ x := (mul_nonneg hg₂.le (sub_nonneg.mpr hyx)).trans hbd.1
        rw [abs_of_nonneg hpos, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)]
        exact hbd.2
  have hu_le : (1 + α) / 2 ≤ 1 := by linarith
  have ha_mem : (1 + α) / 2 ∈ K :=
    ⟨one_add_div_two_mem_centralCantorSet h0.le h1.le, left_mem_Icc.mpr hu_le⟩
  have hb_mem : (1 : ℝ) ∈ K := ⟨one_mem_centralCantorSet α, right_mem_Icc.mpr hu_le⟩
  let τ₀ := (g₂ / g₁) * ((1 - α) / (2 * α))
  have hτ₀_pos : 0 < τ₀ := by
    have : 0 < 1 - α := by linarith
    positivity
  have hT₀ : HasThickness (φ '' K) τ₀ := by
    have hT := hasThickness_image_of_strictAntiOn h0 h1 w₁ hg₂ hg₁₂ (hI₀ ▸ hanti)
      fun x y hx hy hxy ↦ hlip x y (hI₀ ▸ hx) (hI₀ ▸ hy) hxy
    rwa [hI₀] at hT
  have hs_pos : 1 ≤ c1SumS g₁ g₂ := by
    rw [c1SumS_def]; exact Nat.ceil_pos.mpr (div_pos hg₁ hg₂)
  have hr_ge2 : 2 ≤ c1SumR α g₁ g₂ := by rw [c1SumR_def]; omega
  refine sumset_branch_eq_Icc_of_hasThickness h0 h1 hr_ge2 hτ₀_pos
    (c1_count_thickness_lower h0 h1 hg₂ hg₁₂)
    (hK_comp.image_of_continuousOn (hcont.mono inter_subset_right))
    (mem_image_of_mem φ hb_mem) (mem_image_of_mem φ ha_mem) ?_ hT₀
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hanti.antitoneOn hx.2 hb_mem.2 hx.2.2, hanti.antitoneOn ha_mem.2 hx.2 hx.2.1⟩

end UnifiedHomogeneousSumset

section Lemma2AndC1Sumset

/-- **Section 8 $C^1$ sumsets (increasing branch)**: if $\alpha \in (0, 1)$, $0 < g_2 \le g_1$,
and $\phi$ is strictly increasing and bi-Lipschitz on $[\frac{1+\alpha}{2}, 1]$ with constants
$g_2, g_1$, then $I_\phi \subseteq \Gamma_{\alpha, \phi}$. -/
theorem c1SumInterval_subset {α g₁ g₂ : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hg₂ : 0 < g₂) (hg₁₂ : g₂ ≤ g₁) {φ : ℝ → ℝ}
    (hmono : StrictMonoOn φ (Set.Icc ((1 + α) / 2) 1))
    (hlip : ∀ x y, x ∈ Set.Icc ((1 + α) / 2) 1 → y ∈ Set.Icc ((1 + α) / 2) 1 →
      x ≤ y → g₂ * (y - x) ≤ φ y - φ x ∧ φ y - φ x ≤ g₁ * (y - x)) :
    c1SumInterval α g₁ g₂ φ ⊆ c1SumGamma α g₁ g₂ φ := by
  intro z hz
  rw [c1SumInterval_def] at hz
  have hsum_eq := c1_rightBranch_eq_Icc_of_mono h0 h1 hg₂ hg₁₂ hmono hlip
  have hφ_le : φ ((1 + α) / 2) ≤ φ 1 :=
    hmono.monotoneOn (left_mem_Icc.mpr (by linarith))
      (right_mem_Icc.mpr (by linarith)) (by linarith)
  have hs_pos : 1 ≤ c1SumS g₁ g₂ := by
    rw [c1SumS_def]; exact Nat.ceil_pos.mpr (div_pos (hg₂.trans_le hg₁₂) hg₂)
  have hr_ge2 : (2 : ℝ) ≤ (c1SumR α g₁ g₂ : ℝ) := by
    rw [c1SumR_def]; exact_mod_cast (by omega : 2 ≤ 2 * c1SumS g₁ g₂ + 2 * c1SumK α g₁ g₂)
  have hsub : c1SumInterval α g₁ g₂ φ ⊆
      Set.Icc ((c1SumR α g₁ g₂ : ℝ) * φ ((1 + α) / 2)) ((c1SumR α g₁ g₂ : ℝ) * φ 1) := by
    intro w hw
    rw [c1SumInterval_def] at hw
    have hL : 0 ≤ ((c1SumR α g₁ g₂ : ℝ) / 2 - 1) * (φ 1 - φ ((1 + α) / 2)) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hφ_le)
    have hR : 0 ≤ ((c1SumR α g₁ g₂ : ℝ) / 2 - 1) * (φ 1 - φ ((1 + α) / 2)) := hL
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hz_branch : z ∈ Set.Icc
      ((c1SumR α g₁ g₂ : ℝ) * φ ((1 + α) / 2)) ((c1SumR α g₁ g₂ : ℝ) * φ 1) :=
    hsub (by rwa [c1SumInterval_def])
  rw [← hsum_eq] at hz_branch
  obtain ⟨y, hy, rfl⟩ := hz_branch
  choose c hc_mem hc_eq using fun j ↦ hy j (mem_univ j)
  exact mem_c1SumGamma_iff.mpr ⟨c, fun j ↦ (hc_mem j).1, by simp_rw [hc_eq]⟩

/-- **Section 8 $C^1$ sumsets (decreasing branch)**: if $\alpha \in (0, 1)$, $0 < g_2 \le g_1$,
and $\phi$ is strictly decreasing and bi-Lipschitz on $[\frac{1+\alpha}{2}, 1]$ with constants
$g_2, g_1$, then the decreasing-order interval
$\bigl[(\frac{r}{2}+1)\phi(1) + (\frac{r}{2}-1)\phi(\frac{1+\alpha}{2}),\
  (\frac{r}{2}-1)\phi(1) + (\frac{r}{2}+1)\phi(\frac{1+\alpha}{2})\bigr]$ is contained in
$\Gamma_{\alpha, \phi}$. -/
theorem c1SumInterval_subset_anti {α g₁ g₂ : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hg₂ : 0 < g₂) (hg₁₂ : g₂ ≤ g₁) {φ : ℝ → ℝ}
    (hanti : StrictAntiOn φ (Set.Icc ((1 + α) / 2) 1))
    (hlip : ∀ x y, x ∈ Set.Icc ((1 + α) / 2) 1 → y ∈ Set.Icc ((1 + α) / 2) 1 →
      x ≤ y → g₂ * (y - x) ≤ φ x - φ y ∧ φ x - φ y ≤ g₁ * (y - x)) :
    Set.Icc
        (((c1SumR α g₁ g₂ : ℝ) / 2 + 1) * φ 1 +
          ((c1SumR α g₁ g₂ : ℝ) / 2 - 1) * φ ((1 + α) / 2))
        (((c1SumR α g₁ g₂ : ℝ) / 2 - 1) * φ 1 +
          ((c1SumR α g₁ g₂ : ℝ) / 2 + 1) * φ ((1 + α) / 2)) ⊆
      c1SumGamma α g₁ g₂ φ := by
  intro z hz
  have hsum_eq := c1_rightBranch_eq_Icc_of_anti h0 h1 hg₂ hg₁₂ hanti hlip
  have hφ_le : φ 1 ≤ φ ((1 + α) / 2) :=
    hanti.antitoneOn (left_mem_Icc.mpr (by linarith))
      (right_mem_Icc.mpr (by linarith)) (by linarith)
  have hs_pos : 1 ≤ c1SumS g₁ g₂ := by
    rw [c1SumS_def]; exact Nat.ceil_pos.mpr (div_pos (hg₂.trans_le hg₁₂) hg₂)
  have hr_ge2 : (2 : ℝ) ≤ (c1SumR α g₁ g₂ : ℝ) := by
    rw [c1SumR_def]; exact_mod_cast (by omega : 2 ≤ 2 * c1SumS g₁ g₂ + 2 * c1SumK α g₁ g₂)
  have hdiff_nn : 0 ≤ ((c1SumR α g₁ g₂ : ℝ) / 2 - 1) * (φ ((1 + α) / 2) - φ 1) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hφ_le)
  have hz_branch : z ∈ Set.Icc
      ((c1SumR α g₁ g₂ : ℝ) * φ 1) ((c1SumR α g₁ g₂ : ℝ) * φ ((1 + α) / 2)) :=
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rw [← hsum_eq] at hz_branch
  obtain ⟨y, hy, rfl⟩ := hz_branch
  choose c hc_mem hc_eq using fun j ↦ hy j (mem_univ j)
  exact mem_c1SumGamma_iff.mpr ⟨c, fun j ↦ (hc_mem j).1, by simp_rw [hc_eq]⟩

/-- **Section 8 $C^1$ sumsets (increasing derivative)**: if $\phi$ has derivative $\phi'$ on
$[\frac{1+\alpha}{2}, 1]$ satisfying $0 < g_2 \le \phi'(x) \le g_1$, then
$I_\phi \subseteq \Gamma_{\alpha, \phi}$. -/
theorem c1SumInterval_subset_of_hasDerivAt {α g₁ g₂ : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hg₂ : 0 < g₂) (hg₁₂ : g₂ ≤ g₁) {φ φ' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Icc ((1 + α) / 2) 1,
      HasDerivWithinAt φ (φ' x) (Set.Icc ((1 + α) / 2) 1) x)
    (hbd : ∀ x ∈ Set.Icc ((1 + α) / 2) 1, g₂ ≤ φ' x ∧ φ' x ≤ g₁) :
    c1SumInterval α g₁ g₂ φ ⊆ c1SumGamma α g₁ g₂ φ := by
  have hcont : ContinuousOn φ (Set.Icc ((1 + α) / 2) 1) :=
    fun x hx ↦ (hderiv x hx).continuousWithinAt
  have hlip : ∀ x y, x ∈ Set.Icc ((1 + α) / 2) 1 → y ∈ Set.Icc ((1 + α) / 2) 1 →
      x ≤ y → g₂ * (y - x) ≤ φ y - φ x ∧ φ y - φ x ≤ g₁ * (y - x) := by
    intro x y hx hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hsub : Set.Icc x y ⊆ Set.Icc ((1 + α) / 2) 1 := Icc_subset_Icc hx.1 hy.2
      have hderiv_xy : ∀ t ∈ Set.Ioo x y, HasDerivAt φ (φ' t) t := by
        intro t ht
        have ht' : t ∈ Set.Icc ((1 + α) / 2) 1 := hsub (Ioo_subset_Icc_self ht)
        have hIoo : Set.Ioo x y ∈ nhds t := isOpen_Ioo.mem_nhds ht
        have hIcc : Set.Icc ((1 + α) / 2) 1 ∈ nhds t :=
          mem_of_superset hIoo (fun _ hw ↦ hsub (Ioo_subset_Icc_self hw))
        exact (hderiv t ht').hasDerivAt hIcc
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope φ φ' hlt (hcont.mono hsub) hderiv_xy
      have hc' := hbd c (hsub (Ioo_subset_Icc_self hc))
      have hpos : 0 < y - x := sub_pos.mpr hlt
      rw [eq_div_iff hpos.ne'] at hmv
      constructor <;> nlinarith
  have hmono : StrictMonoOn φ (Set.Icc ((1 + α) / 2) 1) := fun x hx y hy hxy ↦ by
    have := (hlip x y hx hy hxy.le).1
    have : 0 < g₂ * (y - x) := mul_pos hg₂ (sub_pos.mpr hxy)
    linarith
  exact c1SumInterval_subset h0 h1 hg₂ hg₁₂ hmono hlip

/-- **Section 8 $C^1$ sumsets (decreasing derivative)**: if $\phi$ has derivative $\phi'$ on
$[\frac{1+\alpha}{2}, 1]$ satisfying $-g_1 \le \phi'(x) \le -g_2 < 0$, then the decreasing-order
interval belongs to $\Gamma_{\alpha, \phi}$. -/
theorem c1SumInterval_subset_of_hasDerivAt_anti {α g₁ g₂ : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hg₂ : 0 < g₂) (hg₁₂ : g₂ ≤ g₁) {φ φ' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Icc ((1 + α) / 2) 1,
      HasDerivWithinAt φ (φ' x) (Set.Icc ((1 + α) / 2) 1) x)
    (hbd : ∀ x ∈ Set.Icc ((1 + α) / 2) 1, -g₁ ≤ φ' x ∧ φ' x ≤ -g₂) :
    Set.Icc
        (((c1SumR α g₁ g₂ : ℝ) / 2 + 1) * φ 1 +
          ((c1SumR α g₁ g₂ : ℝ) / 2 - 1) * φ ((1 + α) / 2))
        (((c1SumR α g₁ g₂ : ℝ) / 2 - 1) * φ 1 +
          ((c1SumR α g₁ g₂ : ℝ) / 2 + 1) * φ ((1 + α) / 2)) ⊆
      c1SumGamma α g₁ g₂ φ := by
  have hcont : ContinuousOn φ (Set.Icc ((1 + α) / 2) 1) :=
    fun x hx ↦ (hderiv x hx).continuousWithinAt
  have hlip : ∀ x y, x ∈ Set.Icc ((1 + α) / 2) 1 → y ∈ Set.Icc ((1 + α) / 2) 1 →
      x ≤ y → g₂ * (y - x) ≤ φ x - φ y ∧ φ x - φ y ≤ g₁ * (y - x) := by
    intro x y hx hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hsub : Set.Icc x y ⊆ Set.Icc ((1 + α) / 2) 1 := Icc_subset_Icc hx.1 hy.2
      have hderiv_xy : ∀ t ∈ Set.Ioo x y, HasDerivAt φ (φ' t) t := by
        intro t ht
        have ht' : t ∈ Set.Icc ((1 + α) / 2) 1 := hsub (Ioo_subset_Icc_self ht)
        have hIoo : Set.Ioo x y ∈ nhds t := isOpen_Ioo.mem_nhds ht
        have hIcc : Set.Icc ((1 + α) / 2) 1 ∈ nhds t :=
          mem_of_superset hIoo (fun _ hw ↦ hsub (Ioo_subset_Icc_self hw))
        exact (hderiv t ht').hasDerivAt hIcc
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope φ φ' hlt (hcont.mono hsub) hderiv_xy
      have hc' := hbd c (hsub (Ioo_subset_Icc_self hc))
      have hpos : 0 < y - x := sub_pos.mpr hlt
      rw [eq_div_iff hpos.ne'] at hmv
      constructor <;> nlinarith
  have hanti : StrictAntiOn φ (Set.Icc ((1 + α) / 2) 1) := fun x hx y hy hxy ↦ by
    have := (hlip x y hx hy hxy.le).1
    have : 0 < g₂ * (y - x) := mul_pos hg₂ (sub_pos.mpr hxy)
    linarith
  exact c1SumInterval_subset_anti h0 h1 hg₂ hg₁₂ hanti hlip

private lemma pow_biLipschitz_on_Icc {a b : ℝ} (ha : 0 < a) {m : ℕ} (hm : 1 ≤ m) :
    (StrictMonoOn (fun x : ℝ ↦ x ^ m) (Set.Icc a b)) ∧
      (∀ x y, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
        (m : ℝ) * a ^ (m - 1) * (y - x) ≤ y ^ m - x ^ m ∧
          y ^ m - x ^ m ≤ (m : ℝ) * b ^ (m - 1) * (y - x)) := by
  refine ⟨fun x hx y _ hxy ↦ pow_lt_pow_left₀ hxy (ha.le.trans hx.1) (by omega), ?_⟩
  intro x y hx hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ m) (Set.Icc x y) := (continuous_pow m).continuousOn
    have hderiv : ∀ t ∈ Set.Ioo x y, HasDerivAt (fun z : ℝ ↦ z ^ m) ((m : ℝ) * t ^ (m - 1)) t :=
      fun t _ ↦ hasDerivAt_pow m t
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ m)
      (fun t ↦ (m : ℝ) * t ^ (m - 1)) hlt hcont hderiv
    have hpos : 0 < y - x := sub_pos.mpr hlt
    rw [eq_div_iff hpos.ne'] at hmv
    have hca : a ≤ c := hx.1.trans hc.1.le
    have hc_pos : 0 ≤ c := ha.le.trans hca
    have hcb : c ≤ b := hc.2.le.trans hy.2
    have hpow_l : a ^ (m - 1) ≤ c ^ (m - 1) := pow_le_pow_left₀ ha.le hca (m - 1)
    have hpow_u : c ^ (m - 1) ≤ b ^ (m - 1) := pow_le_pow_left₀ hc_pos hcb (m - 1)
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (m : ℝ) * a ^ (m - 1) * (y - x) ≤ (m : ℝ) * c ^ (m - 1) * (y - x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_l hm_nn) hpos.le
    have h2 : (m : ℝ) * c ^ (m - 1) * (y - x) ≤ (m : ℝ) * b ^ (m - 1) * (y - x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_u hm_nn) hpos.le
    rw [← hmv]
    exact ⟨h1, h2⟩

private lemma sameSumR_rightBranch_eq_Icc {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (fun x : Fin (sameSumR α m) → ℝ ↦ ∑ j, x j ^ m) ''
        (Set.univ.pi fun _ ↦ centralCantorSet α ∩ Set.Icc ((1 + α) / 2) 1) =
      Set.Icc
        ((sameSumR α m : ℝ) * ((1 + α) / 2) ^ m)
        ((sameSumR α m : ℝ)) := by
  let u := (1 + α) / 2
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hu_le : u ≤ 1 := by dsimp [u]; linarith
  let g₁ : ℝ := (m : ℝ)
  let g₂ : ℝ := (m : ℝ) * u ^ (m - 1)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hg₂_pos : 0 < g₂ := by dsimp [g₂]; positivity
  have hg₁₂ : g₂ ≤ g₁ := by
    dsimp [g₁, g₂]
    exact mul_le_of_le_one_right hm_pos.le (pow_le_one₀ hu_pos.le hu_le)
  have hg_ratio : g₁ / g₂ = 1 / u ^ (m - 1) := by
    dsimp [g₁, g₂]
    field_simp [hm_pos.ne']
  have hg_inv_ratio : g₂ / g₁ = u ^ (m - 1) := by
    dsimp [g₁, g₂]
    field_simp [hm_pos.ne']
  have hr_eq : sameSumR α m = c1SumR α g₁ g₂ := by
    rw [sameSumR_def, c1SumR_def, sameSumS_def, c1SumS_def, sameSumK_def, c1SumK_def]
    simp only [u] at hg_ratio hg_inv_ratio
    rw [hg_ratio, hg_inv_ratio]
  rw [hr_eq]
  obtain ⟨hmono, hlip⟩ := pow_biLipschitz_on_Icc hu_pos hm
  have hlip' : ∀ x y, x ∈ Set.Icc u 1 → y ∈ Set.Icc u 1 → x ≤ y →
      g₂ * (y - x) ≤ y ^ m - x ^ m ∧ y ^ m - x ^ m ≤ g₁ * (y - x) := by
    intro x y hx hy hxy
    simpa [g₁, g₂, u, one_pow, mul_one] using hlip x y hx hy hxy
  have hsum := c1_rightBranch_eq_Icc_of_mono h0 h1 hg₂_pos hg₁₂ hmono hlip'
  have himg : (fun x : Fin (c1SumR α g₁ g₂) → ℝ ↦ ∑ j, x j) ''
      (Set.univ.pi fun _ ↦ (fun t : ℝ ↦ t ^ m) '' (centralCantorSet α ∩ Set.Icc u 1)) =
      (fun x : Fin (c1SumR α g₁ g₂) → ℝ ↦ ∑ j, x j ^ m) ''
        (Set.univ.pi fun _ ↦ centralCantorSet α ∩ Set.Icc u 1) := by
    ext z
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨y, hy, rfl⟩
      choose c hc_mem hc_eq using hy
      exact ⟨c, hc_mem, by simp_rw [hc_eq]⟩
    · rintro ⟨c, hc_mem, rfl⟩
      exact ⟨fun j ↦ c j ^ m, fun j ↦ ⟨c j, hc_mem j, rfl⟩, rfl⟩
  rw [← himg]
  simpa [one_pow] using hsum

/-- **Lemma 2**: For every $\alpha \in (0, 1)$ and $m \ge 1$, the interval
$I = \bigl[\bigl(\frac{r_{\alpha, m}}{2} - 1\bigr) +
  \bigl(\frac{r_{\alpha, m}}{2} + 1\bigr)\bigl(\frac{1+\alpha}{2}\bigr)^m,\
  \bigl(\frac{r_{\alpha, m}}{2} + 1\bigr) +
  \bigl(\frac{r_{\alpha, m}}{2} - 1\bigr)\bigl(\frac{1+\alpha}{2}\bigr)^m\bigr]$
is contained in $\Gamma_{\alpha, m}$. -/
theorem lemma2_sameSumInterval_subset {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    sameSumInterval α m ⊆ sameSumGamma α m := by
  intro z hz
  rw [sameSumInterval_def] at hz
  have hu_le : (1 + α) / 2 ≤ 1 := by linarith
  have hu_pow : ((1 + α) / 2) ^ m ≤ 1 := pow_le_one₀ (by linarith) hu_le
  have hr_ge2 : (2 : ℝ) ≤ (sameSumR α m : ℝ) := by
    rw [sameSumR_def]
    have := sameSumS_pos h0 h1 m
    exact_mod_cast (by omega : 2 ≤ 2 * sameSumS α m + 2 * sameSumK α m)
  have hdiff_nn : 0 ≤ ((sameSumR α m : ℝ) / 2 - 1) * (1 - ((1 + α) / 2) ^ m) :=
    mul_nonneg (by linarith) (by linarith)
  have hz_full : z ∈ Set.Icc
      ((sameSumR α m : ℝ) * ((1 + α) / 2) ^ m) (sameSumR α m : ℝ) :=
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rw [← sameSumR_rightBranch_eq_Icc h0 h1 hm] at hz_full
  obtain ⟨c, hc, rfl⟩ := hz_full
  exact mem_sameSumGamma_iff.mpr ⟨c, fun j ↦ (hc j (mem_univ j)).1, rfl⟩

end Lemma2AndC1Sumset

section Theorem3Repaired

/-- Shifted branch point $\frac{1+\alpha}{2} \cdot \frac{3-\alpha}{2} =
\frac{1+\alpha}{2} + \frac{1+\alpha}{2}\frac{1-\alpha}{2} \in C_\alpha$. -/
noncomputable def sameSumShiftUpper (α : ℝ) : ℝ :=
  ((1 + α) / 2) * ((3 - α) / 2)

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.sameSumShiftUpper`. -/
lemma sameSumShiftUpper_def (α : ℝ) :
    sameSumShiftUpper α = ((1 + α) / 2) * ((3 - α) / 2) := rfl

/-- Shifted branch point $\frac{3 + \alpha^2}{4} =
\frac{1+\alpha}{2} + \bigl(\frac{1-\alpha}{2}\bigr)^2 \in C_\alpha$. -/
noncomputable def sameSumShiftLower (α : ℝ) : ℝ :=
  (3 + α ^ 2) / 4

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.sameSumShiftLower`. -/
lemma sameSumShiftLower_def (α : ℝ) :
    sameSumShiftLower α = (3 + α ^ 2) / 4 := rfl

/-- Upper sub-interval $I^{(t)}$ of Section 4 ($1 \le t \le r_{\alpha, m} / 2$). -/
noncomputable def sameSumIUpper (α : ℝ) (m t : ℕ) : Set ℝ :=
  let N := (sameSumR α m : ℝ) / 2
  let u := (1 + α) / 2
  let w := sameSumShiftUpper α
  Set.Icc ((N - t) * u ^ m + ((t : ℝ) + 1) * w ^ m + (N - 1))
    ((N - t) * u ^ m + ((t : ℝ) - 1) * w ^ m + (N + 1))

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.sameSumIUpper`. -/
lemma sameSumIUpper_def (α : ℝ) (m t : ℕ) :
    sameSumIUpper α m t =
      Set.Icc
        (((sameSumR α m : ℝ) / 2 - t) * ((1 + α) / 2) ^ m +
          ((t : ℝ) + 1) * sameSumShiftUpper α ^ m + ((sameSumR α m : ℝ) / 2 - 1))
        (((sameSumR α m : ℝ) / 2 - t) * ((1 + α) / 2) ^ m +
          ((t : ℝ) - 1) * sameSumShiftUpper α ^ m + ((sameSumR α m : ℝ) / 2 + 1)) := rfl

/-- Lower sub-interval $I_{(t)}$ of Section 4 ($1 \le t \le r_{\alpha, m} / 2$). -/
noncomputable def sameSumILower (α : ℝ) (m t : ℕ) : Set ℝ :=
  let N := (sameSumR α m : ℝ) / 2
  let u := (1 + α) / 2
  let z := sameSumShiftLower α
  Set.Icc ((N + 1) * u ^ m + ((t : ℝ) - 1) * z ^ m + (N - t))
    ((N - 1) * u ^ m + ((t : ℝ) + 1) * z ^ m + (N - t))

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.sameSumILower`. -/
lemma sameSumILower_def (α : ℝ) (m t : ℕ) :
    sameSumILower α m t =
      Set.Icc
        (((sameSumR α m : ℝ) / 2 + 1) * ((1 + α) / 2) ^ m +
          ((t : ℝ) - 1) * sameSumShiftLower α ^ m + ((sameSumR α m : ℝ) / 2 - t))
        (((sameSumR α m : ℝ) / 2 - 1) * ((1 + α) / 2) ^ m +
          ((t : ℝ) + 1) * sameSumShiftLower α ^ m + ((sameSumR α m : ℝ) / 2 - t)) := rfl

/-- Union $I' = \bigcup_{t=1}^{r_{\alpha, m}/2} I^{(t)}$ of Theorem 3. -/
noncomputable def sameSumIPrime (α : ℝ) (m : ℕ) : Set ℝ :=
  ⋃ t ∈ Finset.Icc 1 (sameSumHalf α m), sameSumIUpper α m t

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.sameSumIPrime`. -/
lemma sameSumIPrime_def (α : ℝ) (m : ℕ) :
    sameSumIPrime α m = ⋃ t ∈ Finset.Icc 1 (sameSumHalf α m), sameSumIUpper α m t := rfl

/-- Union $I'' = \bigcup_{t=1}^{r_{\alpha, m}/2} I_{(t)}$ of Theorem 3. -/
noncomputable def sameSumIDoublePrime (α : ℝ) (m : ℕ) : Set ℝ :=
  ⋃ t ∈ Finset.Icc 1 (sameSumHalf α m), sameSumILower α m t

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.sameSumIDoublePrime`. -/
lemma sameSumIDoublePrime_def (α : ℝ) (m : ℕ) :
    sameSumIDoublePrime α m = ⋃ t ∈ Finset.Icc 1 (sameSumHalf α m), sameSumILower α m t := rfl

/-- Discriminant expression
$3\bigl(\frac{3+\alpha^2}{4}\bigr)^m - 1 - 2\bigl(\frac{1+\alpha}{2}\bigr)^m$
governing when $I''$ is a single interval vs. a disjoint union of $r_{\alpha, m}/2$ intervals. -/
noncomputable def sameSumIDoublePrimeExpr (m : ℕ) (α : ℝ) : ℝ :=
  3 * sameSumShiftLower α ^ m - 1 - 2 * ((1 + α) / 2) ^ m

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.sameSumIDoublePrimeExpr`. -/
lemma sameSumIDoublePrimeExpr_def (m : ℕ) (α : ℝ) :
    sameSumIDoublePrimeExpr m α =
      3 * sameSumShiftLower α ^ m - 1 - 2 * ((1 + α) / 2) ^ m := rfl

private lemma shiftPoints_ordering {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (1 + α) / 2 < sameSumShiftLower α ∧
      sameSumShiftLower α < sameSumShiftUpper α ∧
      sameSumShiftUpper α < 1 := by
  have h1a : 0 < (1 - α) ^ 2 := sq_pos_of_pos (by linarith)
  have h1ma : 0 < α * (1 - α) / 2 := by
    have : 0 < 1 - α := by linarith
    positivity
  have hdiff1 : sameSumShiftLower α - (1 + α) / 2 = (1 - α) ^ 2 / 4 := by
    rw [sameSumShiftLower_def]; ring
  have hdiff2 : sameSumShiftUpper α - sameSumShiftLower α = α * (1 - α) / 2 := by
    rw [sameSumShiftUpper_def, sameSumShiftLower_def]; ring
  have hdiff3 : 1 - sameSumShiftUpper α = (1 - α) ^ 2 / 4 := by
    rw [sameSumShiftUpper_def]; ring
  refine ⟨by linarith, by linarith, by linarith⟩

private lemma sameSumIUpper_nonempty {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    let N := (sameSumR α m : ℝ) / 2
    let u := (1 + α) / 2
    let w := sameSumShiftUpper α
    ((N - t) * u ^ m + ((t : ℝ) + 1) * w ^ m + (N - 1)) ≤
      ((N - t) * u ^ m + ((t : ℝ) - 1) * w ^ m + (N + 1)) := by
  have hw_lt := (shiftPoints_ordering h0 h1).2.2
  have hw_pos : 0 < sameSumShiftUpper α := by
    have := (shiftPoints_ordering h0 h1).1.trans (shiftPoints_ordering h0 h1).2.1
    linarith
  have hw_pow : sameSumShiftUpper α ^ m < 1 := pow_lt_one₀ hw_pos.le hw_lt (by omega)
  linarith

private lemma sameSumILower_nonempty {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    let N := (sameSumR α m : ℝ) / 2
    let u := (1 + α) / 2
    let z := sameSumShiftLower α
    ((N + 1) * u ^ m + ((t : ℝ) - 1) * z ^ m + (N - t)) ≤
      ((N - 1) * u ^ m + ((t : ℝ) + 1) * z ^ m + (N - t)) := by
  have hu_pos : 0 < (1 + α) / 2 := by linarith
  have hu_lt_z := (shiftPoints_ordering h0 h1).1
  have hpow_lt : ((1 + α) / 2) ^ m < sameSumShiftLower α ^ m :=
    pow_lt_pow_left₀ hu_lt_z hu_pos.le (by omega)
  linarith

private lemma biUnion_finset_Icc_succ (k : ℕ) (hk : 1 ≤ k) (f : ℕ → Set ℝ) :
    (⋃ t ∈ Finset.Icc 1 (k + 1), f t) =
      (⋃ t ∈ Finset.Icc 1 k, f t) ∪ f (k + 1) := by
  ext y
  simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_union]
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, hy⟩
    rcases Nat.lt_or_eq_of_le ht2 with hlt | rfl
    · exact Or.inl ⟨t, ⟨ht1, by omega⟩, hy⟩
    · exact Or.inr hy
  · rintro (⟨t, ⟨ht1, ht2⟩, hy⟩ | hy)
    · exact ⟨t, ⟨ht1, by omega⟩, hy⟩
    · exact ⟨k + 1, ⟨by omega, le_rfl⟩, hy⟩

private lemma union_adjacent_Icc {n : ℕ} (hn : 1 ≤ n) (L R : ℕ → ℝ)
    (hL_mono : ∀ t, 1 ≤ t → t < n → L t ≤ L (t + 1))
    (hR_mono : ∀ t, 1 ≤ t → t < n → R t ≤ R (t + 1))
    (hconn : ∀ t, 1 ≤ t → t < n → L (t + 1) ≤ R t) :
    (⋃ t ∈ Finset.Icc 1 n, Set.Icc (L t) (R t)) = Set.Icc (L 1) (R n) := by
  have h_ind : ∀ k, 1 ≤ k → k ≤ n →
      (⋃ t ∈ Finset.Icc 1 k, Set.Icc (L t) (R t)) = Set.Icc (L 1) (R k) := by
    intro k hk hkn
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hk_lt : k < n := hkn
      rw [biUnion_finset_Icc_succ k hk, ih (by omega)]
      have hL1k : L 1 ≤ L (k + 1) := by
        have hstep : ∀ j, 1 ≤ j → j ≤ k + 1 → L 1 ≤ L j := fun j hj1 hjk ↦ by
          induction j, hj1 using Nat.le_induction with
          | base => exact le_rfl
          | succ j hj1' ihj =>
            exact (ihj (by omega)).trans (hL_mono j hj1' (by omega))
        exact hstep (k + 1) (by omega) le_rfl
      have hLk1_le : L (k + 1) ≤ R k := hconn k hk hk_lt
      have hRk_le : R k ≤ R (k + 1) := hR_mono k hk hk_lt
      ext y
      simp only [Set.mem_union, Set.mem_Icc]
      constructor
      · rintro (⟨hy1, hy2⟩ | ⟨hy1, hy2⟩)
        · exact ⟨hy1, hy2.trans hRk_le⟩
        · exact ⟨hL1k.trans hy1, hy2⟩
      · rintro ⟨hy1, hy2⟩
        rcases le_or_gt y (R k) with hyR | hyR
        · exact Or.inl ⟨hy1, hyR⟩
        · exact Or.inr ⟨hLk1_le.trans hyR.le, hy2⟩
  exact h_ind n hn le_rfl

/-- **Theorem 3 ($I'$ connected branch, repaired)**: for $\alpha \in (0, 1)$, $m \ge 1$, and
$\alpha \le \alpha_1(m)$, $I' = \bigcup_{t=1}^{r_{\alpha, m}/2} I^{(t)}$ is a single closed
interval of length $2 + \bigl(\frac{r_{\alpha, m}}{2} - 3\bigr)
  \bigl(\frac{1+\alpha}{2}\bigr)^m\bigl(\frac{3-\alpha}{2}\bigr)^m -
  \bigl(\frac{r_{\alpha, m}}{2} - 1\bigr)\bigl(\frac{1+\alpha}{2}\bigr)^m$. -/
theorem theorem3_IPrime_connected {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {m : ℕ} (hm : 1 ≤ m)
    (hle : α ≤ alphaOne m) :
    sameSumIPrime α m = Set.Icc
      (((sameSumR α m : ℝ) / 2 - 1) * ((1 + α) / 2) ^ m +
        2 * sameSumShiftUpper α ^ m + ((sameSumR α m : ℝ) / 2 - 1))
      (((sameSumR α m : ℝ) / 2 - 1) * sameSumShiftUpper α ^ m +
        ((sameSumR α m : ℝ) / 2 + 1)) ∧
    (((sameSumR α m : ℝ) / 2 - 1) * sameSumShiftUpper α ^ m +
        ((sameSumR α m : ℝ) / 2 + 1)) -
      (((sameSumR α m : ℝ) / 2 - 1) * ((1 + α) / 2) ^ m +
        2 * sameSumShiftUpper α ^ m + ((sameSumR α m : ℝ) / 2 - 1)) =
      2 + ((sameSumR α m : ℝ) / 2 - 3) * ((1 + α) / 2) ^ m * ((3 - α) / 2) ^ m -
        ((sameSumR α m : ℝ) / 2 - 1) * ((1 + α) / 2) ^ m := by
  let N := (sameSumR α m : ℝ) / 2
  let u := (1 + α) / 2
  let w := sameSumShiftUpper α
  let L : ℕ → ℝ := fun t ↦ (N - t) * u ^ m + ((t : ℝ) + 1) * w ^ m + (N - 1)
  let R : ℕ → ℝ := fun t ↦ (N - t) * u ^ m + ((t : ℝ) - 1) * w ^ m + (N + 1)
  have hu_lt_w : u < w := (shiftPoints_ordering h0 h1).1.trans (shiftPoints_ordering h0 h1).2.1
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hw_lt : u ^ m < w ^ m := pow_lt_pow_left₀ hu_lt_w hu_pos.le (by omega)
  have hhalf_pos : 1 ≤ sameSumHalf α m := by
    rw [sameSumHalf_def]
    linarith [sameSumS_pos h0 h1 m]
  have hthresh : 0 ≤ thresholdExpr m α := (alphaOne_ge_iff hm ⟨h0, h1⟩).mpr hle
  have hL_mono : ∀ t, 1 ≤ t → t < sameSumHalf α m → L t ≤ L (t + 1) := by
    intro t _ _
    dsimp [L]
    push_cast
    linarith
  have hR_mono : ∀ t, 1 ≤ t → t < sameSumHalf α m → R t ≤ R (t + 1) := by
    intro t _ _
    dsimp [R]
    push_cast
    linarith
  have hconn : ∀ t, 1 ≤ t → t < sameSumHalf α m → L (t + 1) ≤ R t := by
    intro t _ _
    dsimp [L, R]
    push_cast
    have hexpr : thresholdExpr m α = 2 + u ^ m - 3 * w ^ m := by
      rw [thresholdExpr_def]
      dsimp [w, u, sameSumShiftUpper]
      rw [mul_pow]
    linarith
  have hI_eq : sameSumIPrime α m = Set.Icc (L 1) (R (sameSumHalf α m)) := by
    rw [sameSumIPrime_def]
    exact union_adjacent_Icc hhalf_pos L R hL_mono hR_mono hconn
  have hN_eq : (sameSumHalf α m : ℝ) = N := (sameSumR_div_two α m).symm
  have hL1 : L 1 = (N - 1) * u ^ m + 2 * w ^ m + (N - 1) := by
    dsimp [L]; norm_num
  have hRN : R (sameSumHalf α m) = (N - 1) * w ^ m + (N + 1) := by
    dsimp [R]; rw [hN_eq]; ring
  rw [hI_eq, hL1, hRN]
  refine ⟨rfl, ?_⟩
  have hw_pow : w ^ m = u ^ m * ((3 - α) / 2) ^ m := by
    dsimp [w, u, sameSumShiftUpper]
    rw [mul_pow]
  rw [hw_pow]
  ring

/-- **Theorem 3 ($I'$ disjoint-union branch, repaired)**: for $\alpha \in (0, 1)$, $m \ge 1$,
and $\alpha_1(m) < \alpha$, the intervals $I^{(t)}$ ($1 \le t \le r_{\alpha, m}/2$) are pairwise
disjoint and $I'$ has total Lebesgue measure
$r_{\alpha, m}\bigl(1 - \bigl(\frac{1+\alpha}{2}\bigr)^m\bigl(\frac{3-\alpha}{2}\bigr)^m\bigr)$
(correcting the factor-of-$2$ discrepancy in the source's formula). -/
theorem theorem3_IPrime_disjoint {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {m : ℕ} (hm : 1 ≤ m)
    (hlt : alphaOne m < α) :
    Pairwise (fun t₁ t₂ : {t : ℕ // t ∈ Finset.Icc 1 (sameSumHalf α m)} ↦
      Disjoint (sameSumIUpper α m t₁.1) (sameSumIUpper α m t₂.1)) ∧
    volume (sameSumIPrime α m) =
      ENNReal.ofReal ((sameSumR α m : ℝ) * (1 - ((1 + α) / 2) ^ m * ((3 - α) / 2) ^ m)) := by
  let N := (sameSumR α m : ℝ) / 2
  let u := (1 + α) / 2
  let w := sameSumShiftUpper α
  have hthresh : thresholdExpr m α < 0 := (alphaOne_lt_iff hm ⟨h0, h1⟩).mpr hlt
  have hexpr : thresholdExpr m α = 2 + u ^ m - 3 * w ^ m := by
    rw [thresholdExpr_def]
    dsimp [w, u, sameSumShiftUpper]
    rw [mul_pow]
  have hgap_step : ∀ t : ℕ,
      (N - t) * u ^ m + ((t : ℝ) - 1) * w ^ m + (N + 1) <
        (N - ((t + 1 : ℕ) : ℝ)) * u ^ m + (((t + 1 : ℕ) : ℝ) + 1) * w ^ m + (N - 1) := by
    intro t
    push_cast
    linarith
  have hlt_step : ∀ {t₁ t₂ : ℕ}, t₁ < t₂ →
      (N - t₁) * u ^ m + ((t₁ : ℝ) - 1) * w ^ m + (N + 1) <
        (N - t₂) * u ^ m + ((t₂ : ℝ) + 1) * w ^ m + (N - 1) := by
    intro t₁ t₂ hlt'
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt'
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have hw_gt : u ^ m < w ^ m :=
      pow_lt_pow_left₀ ((shiftPoints_ordering h0 h1).1.trans (shiftPoints_ordering h0 h1).2.1)
        hu_pos.le (by omega)
    have hstep0 := hgap_step t₁
    push_cast at hstep0 ⊢
    nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  have hdisj_nat : Pairwise fun t₁ t₂ : ℕ ↦
      Disjoint (sameSumIUpper α m t₁) (sameSumIUpper α m t₂) := by
    intro t₁ t₂ hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        not_le.mpr (hlt_step hlt') (hx₂.1.trans hx₁.2)
    · exact (Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        not_le.mpr (hlt_step hgt') (hx₁.1.trans hx₂.2))
  refine ⟨fun t₁ t₂ hne ↦ hdisj_nat fun heq ↦ hne (Subtype.ext heq), ?_⟩
  rw [sameSumIPrime_def, MeasureTheory.measure_biUnion_finset
    (fun t₁ _ t₂ _ hne ↦ hdisj_nat hne) (fun _ _ ↦ measurableSet_Icc)]
  have hvol : ∀ t : ℕ,
      volume (sameSumIUpper α m t) =
        ENNReal.ofReal (2 * (1 - u ^ m * ((3 - α) / 2) ^ m)) := by
    intro t
    rw [sameSumIUpper_def, Real.volume_Icc]
    congr 1
    have hw_pow : sameSumShiftUpper α ^ m = u ^ m * ((3 - α) / 2) ^ m := by
      rw [sameSumShiftUpper_def, mul_pow]
    rw [hw_pow]
    ring
  simp_rw [hvol, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  have hhalf_eq : ((sameSumHalf α m : ℝ)) * (2 * (1 - u ^ m * ((3 - α) / 2) ^ m)) =
      (sameSumR α m : ℝ) * (1 - u ^ m * ((3 - α) / 2) ^ m) := by
    rw [sameSumR_eq_two_mul_half]
    push_cast
    ring
  exact hhalf_eq

/-- **Theorem 3 ($I''$ connected branch, repaired)**: for $\alpha \in (0, 1)$, $m \ge 1$, and
$3\bigl(\frac{3+\alpha^2}{4}\bigr)^m - 1 - 2\bigl(\frac{1+\alpha}{2}\bigr)^m \ge 0$,
$I'' = \bigcup_{t=1}^{r_{\alpha, m}/2} I_{(t)}$ is a single closed interval of exact length
$\bigl(\frac{r_{\alpha, m}}{2} - 1\bigr) -
  \bigl(\frac{r_{\alpha, m}}{2} - 3\bigr)\bigl(\frac{3+\alpha^2}{4}\bigr)^m -
  2\bigl(\frac{1+\alpha}{2}\bigr)^m$. -/
theorem theorem3_IDoublePrime_connected {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {m : ℕ} (hm : 1 ≤ m)
    (hge : 0 ≤ sameSumIDoublePrimeExpr m α) :
    sameSumIDoublePrime α m = Set.Icc
      (((sameSumR α m : ℝ) / 2 + 1) * ((1 + α) / 2) ^ m +
        ((sameSumR α m : ℝ) / 2 - 1) * sameSumShiftLower α ^ m)
      (((sameSumR α m : ℝ) / 2 - 1) * ((1 + α) / 2) ^ m +
        2 * sameSumShiftLower α ^ m + ((sameSumR α m : ℝ) / 2 - 1)) ∧
    (((sameSumR α m : ℝ) / 2 - 1) * ((1 + α) / 2) ^ m +
        2 * sameSumShiftLower α ^ m + ((sameSumR α m : ℝ) / 2 - 1)) -
      (((sameSumR α m : ℝ) / 2 + 1) * ((1 + α) / 2) ^ m +
        ((sameSumR α m : ℝ) / 2 - 1) * sameSumShiftLower α ^ m) =
      ((sameSumR α m : ℝ) / 2 - 1) -
        ((sameSumR α m : ℝ) / 2 - 3) * sameSumShiftLower α ^ m -
        2 * ((1 + α) / 2) ^ m := by
  let N := (sameSumR α m : ℝ) / 2
  let u := (1 + α) / 2
  let z := sameSumShiftLower α
  let L : ℕ → ℝ := fun t ↦ (N + 1) * u ^ m + ((t : ℝ) - 1) * z ^ m + (N - t)
  let R : ℕ → ℝ := fun t ↦ (N - 1) * u ^ m + ((t : ℝ) + 1) * z ^ m + (N - t)
  have hz_lt : z < 1 := (shiftPoints_ordering h0 h1).2.1.trans (shiftPoints_ordering h0 h1).2.2
  have hz_pos : 0 < z := by
    have : 0 < u := by dsimp [u]; linarith
    linarith [(shiftPoints_ordering h0 h1).1]
  have hz_pow : z ^ m < 1 := pow_lt_one₀ hz_pos.le hz_lt (by omega)
  have hhalf_pos : 1 ≤ sameSumHalf α m := by
    rw [sameSumHalf_def]; linarith [sameSumS_pos h0 h1 m]
  have hL_anti : ∀ t, 1 ≤ t → t < sameSumHalf α m → L (t + 1) ≤ L t := by
    intro t _ _; dsimp [L]; push_cast; linarith
  have hR_anti : ∀ t, 1 ≤ t → t < sameSumHalf α m → R (t + 1) ≤ R t := by
    intro t _ _; dsimp [R]; push_cast; linarith
  have hconn : ∀ t, 1 ≤ t → t < sameSumHalf α m → L t ≤ R (t + 1) := by
    intro t _ _
    dsimp [L, R]
    push_cast
    rw [sameSumIDoublePrimeExpr_def] at hge
    linarith
  have hrev : (⋃ t ∈ Finset.Icc 1 (sameSumHalf α m), Set.Icc (L t) (R t)) =
      Set.Icc (L (sameSumHalf α m)) (R 1) := by
    have h_ind : ∀ k, 1 ≤ k → k ≤ sameSumHalf α m →
        (⋃ t ∈ Finset.Icc 1 k, Set.Icc (L t) (R t)) = Set.Icc (L k) (R 1) := by
      intro k hk hkn
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hk_lt : k < sameSumHalf α m := hkn
        rw [biUnion_finset_Icc_succ k hk, ih (by omega)]
        have hRk1_R1 : R (k + 1) ≤ R 1 := by
          have hstep : ∀ j, 1 ≤ j → j ≤ k + 1 → R j ≤ R 1 := fun j hj1 hjk ↦ by
            induction j, hj1 using Nat.le_induction with
            | base => exact le_rfl
            | succ j hj1' ihj => exact (hR_anti j hj1' (by omega)).trans (ihj (by omega))
          exact hstep (k + 1) (by omega) le_rfl
        have hLk1_Lk : L (k + 1) ≤ L k := hL_anti k hk hk_lt
        have hLk_Rk1 : L k ≤ R (k + 1) := hconn k hk hk_lt
        ext y
        simp only [Set.mem_union, Set.mem_Icc]
        constructor
        · rintro (⟨hy1, hy2⟩ | ⟨hy1, hy2⟩)
          · exact ⟨hLk1_Lk.trans hy1, hy2⟩
          · exact ⟨hy1, hy2.trans hRk1_R1⟩
        · rintro ⟨hy1, hy2⟩
          rcases le_or_gt (L k) y with hyL | hyL
          · exact Or.inl ⟨hyL, hy2⟩
          · exact Or.inr ⟨hy1, hyL.le.trans hLk_Rk1⟩
    exact h_ind (sameSumHalf α m) hhalf_pos le_rfl
  rw [sameSumIDoublePrime_def]
  have hI_eq : (⋃ t ∈ Finset.Icc 1 (sameSumHalf α m), sameSumILower α m t) =
      Set.Icc (L (sameSumHalf α m)) (R 1) := hrev
  have hN_eq : (sameSumHalf α m : ℝ) = N := (sameSumR_div_two α m).symm
  have hLN : L (sameSumHalf α m) = (N + 1) * u ^ m + (N - 1) * z ^ m := by
    dsimp [L]; rw [hN_eq]; ring
  have hR1 : R 1 = (N - 1) * u ^ m + 2 * z ^ m + (N - 1) := by
    dsimp [R]; norm_num
  rw [hI_eq, hLN, hR1]
  refine ⟨rfl, ?_⟩
  ring

/-- **Theorem 3 ($I''$ disjoint-union branch, repaired)**: for $\alpha \in (0, 1)$, $m \ge 1$,
and $3\bigl(\frac{3+\alpha^2}{4}\bigr)^m - 1 - 2\bigl(\frac{1+\alpha}{2}\bigr)^m < 0$, the
intervals $I_{(t)}$ ($1 \le t \le r_{\alpha, m}/2$) are pairwise disjoint and $I''$ has total
Lebesgue measure $r_{\alpha, m}\bigl(\bigl(\frac{3+\alpha^2}{4}\bigr)^m -
  \bigl(\frac{1+\alpha}{2}\bigr)^m\bigr)$. -/
theorem theorem3_IDoublePrime_disjoint {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {m : ℕ} (hm : 1 ≤ m)
    (hlt : sameSumIDoublePrimeExpr m α < 0) :
    Pairwise (fun t₁ t₂ : {t : ℕ // t ∈ Finset.Icc 1 (sameSumHalf α m)} ↦
      Disjoint (sameSumILower α m t₁.1) (sameSumILower α m t₂.1)) ∧
    volume (sameSumIDoublePrime α m) =
      ENNReal.ofReal ((sameSumR α m : ℝ) * (sameSumShiftLower α ^ m - ((1 + α) / 2) ^ m)) := by
  let N := (sameSumR α m : ℝ) / 2
  let u := (1 + α) / 2
  let z := sameSumShiftLower α
  rw [sameSumIDoublePrimeExpr_def] at hlt
  have hz_lt : z < 1 := (shiftPoints_ordering h0 h1).2.1.trans (shiftPoints_ordering h0 h1).2.2
  have hz_pos : 0 < z := by
    have : 0 < u := by dsimp [u]; linarith
    linarith [(shiftPoints_ordering h0 h1).1]
  have hz_pow : z ^ m < 1 := pow_lt_one₀ hz_pos.le hz_lt (by omega)
  have hlt_step : ∀ {t₁ t₂ : ℕ}, t₁ < t₂ →
      (N - 1) * u ^ m + ((t₂ : ℝ) + 1) * z ^ m + (N - t₂) <
        (N + 1) * u ^ m + ((t₁ : ℝ) - 1) * z ^ m + (N - t₁) := by
    intro t₁ t₂ hlt'
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt'
    push_cast
    nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  have hdisj_nat : Pairwise fun t₁ t₂ : ℕ ↦
      Disjoint (sameSumILower α m t₁) (sameSumILower α m t₂) := by
    intro t₁ t₂ hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        not_le.mpr (hlt_step hlt') (hx₁.1.trans hx₂.2)
    · exact (Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        not_le.mpr (hlt_step hgt') (hx₂.1.trans hx₁.2))
  refine ⟨fun t₁ t₂ hne ↦ hdisj_nat fun heq ↦ hne (Subtype.ext heq), ?_⟩
  rw [sameSumIDoublePrime_def, MeasureTheory.measure_biUnion_finset
    (fun t₁ _ t₂ _ hne ↦ hdisj_nat hne) (fun _ _ ↦ measurableSet_Icc)]
  have hvol : ∀ t : ℕ,
      volume (sameSumILower α m t) = ENNReal.ofReal (2 * (z ^ m - u ^ m)) := by
    intro t
    rw [sameSumILower_def, Real.volume_Icc]
    congr 1
    ring
  simp_rw [hvol, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  rw [sameSumR_eq_two_mul_half]
  push_cast
  ring


/-- **Theorem 3 (inclusion and strict separation of $I'$ and $I''$)**:
$I' \subseteq \Gamma_{\alpha, m}$, $I'' \subseteq \Gamma_{\alpha, m}$, and
$I'$ and $I''$ are disjoint for every $\alpha \in (0, 1)$ and $m \ge 1$. -/
theorem theorem3_disjoint_union_subset {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {m : ℕ} (hm : 1 ≤ m) :
    sameSumIPrime α m ⊆ sameSumGamma α m ∧
      sameSumIDoublePrime α m ⊆ sameSumGamma α m ∧
      Disjoint (sameSumIPrime α m) (sameSumIDoublePrime α m) := by
  let N := sameSumHalf α m
  let u := (1 + α) / 2
  let w := sameSumShiftUpper α
  let z := sameSumShiftLower α
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hord := shiftPoints_ordering h0 h1
  have hu_lt_z : u ^ m < z ^ m := pow_lt_pow_left₀ hord.1 hu_pos.le (by omega)
  have hz_lt_w : z ^ m < w ^ m := pow_lt_pow_left₀ hord.2.1 (by linarith) (by omega)
  have hw_lt_1 : w ^ m < 1 := pow_lt_one₀ (by linarith) hord.2.2 (by omega)
  have hr_half := sameSumR_div_two α m
  have hr_eq : sameSumR α m = 2 * N := sameSumR_eq_two_mul_half α m
  have hIPrime_sub : sameSumIPrime α m ⊆ sameSumGamma α m := by
    intro y hy
    rw [sameSumIPrime_def, mem_iUnion₂] at hy
    obtain ⟨t, ht, hyt⟩ := hy
    rw [Finset.mem_Icc] at ht
    rw [sameSumIUpper_def] at hyt
    have hy_full : y ∈ Set.Icc ((sameSumR α m : ℝ) * u ^ m) (sameSumR α m : ℝ) := by
      have ht_ge : (1 : ℝ) ≤ t := by exact_mod_cast ht.1
      have ht_le : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast ht.2
      rw [hr_half] at hyt
      rw [hr_eq]
      push_cast
      constructor
      · have h11 : 0 ≤ ((N : ℝ) - 1) * (1 - u ^ m) :=
          mul_nonneg (by linarith) (by linarith)
        have h12 : 0 ≤ ((t : ℝ) + 1) * (w ^ m - u ^ m) :=
          mul_nonneg (by linarith) (by linarith)
        linarith [hyt.1]
      · have h21 : 0 ≤ ((N : ℝ) - t) * (1 - u ^ m) :=
          mul_nonneg (by linarith) (by linarith)
        have h22 : 0 ≤ ((t : ℝ) - 1) * (1 - w ^ m) :=
          mul_nonneg (by linarith) (by linarith)
        linarith [hyt.2]
    rw [← sameSumR_rightBranch_eq_Icc h0 h1 hm] at hy_full
    obtain ⟨c, hc, rfl⟩ := hy_full
    exact mem_sameSumGamma_iff.mpr ⟨c, fun j ↦ (hc j (mem_univ j)).1, rfl⟩
  have hIDoublePrime_sub : sameSumIDoublePrime α m ⊆ sameSumGamma α m := by
    intro y hy
    rw [sameSumIDoublePrime_def, mem_iUnion₂] at hy
    obtain ⟨t, ht, hyt⟩ := hy
    rw [Finset.mem_Icc] at ht
    rw [sameSumILower_def] at hyt
    have hy_full : y ∈ Set.Icc ((sameSumR α m : ℝ) * u ^ m) (sameSumR α m : ℝ) := by
      have ht_ge : (1 : ℝ) ≤ t := by exact_mod_cast ht.1
      have ht_le : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast ht.2
      rw [hr_half] at hyt
      rw [hr_eq]
      push_cast
      constructor
      · have h11 : 0 ≤ ((t : ℝ) - 1) * (z ^ m - u ^ m) :=
          mul_nonneg (by linarith) (by linarith)
        have h12 : 0 ≤ ((N : ℝ) - t) * (1 - u ^ m) :=
          mul_nonneg (by linarith) (by linarith)
        linarith [hyt.1]
      · have h21 : 0 ≤ ((N : ℝ) - 1) * (1 - u ^ m) :=
          mul_nonneg (by linarith) (by linarith)
        have h22 : 0 ≤ ((t : ℝ) + 1) * (1 - z ^ m) :=
          mul_nonneg (by linarith) (by linarith)
        linarith [hyt.2]
    rw [← sameSumR_rightBranch_eq_Icc h0 h1 hm] at hy_full
    obtain ⟨c, hc, rfl⟩ := hy_full
    exact mem_sameSumGamma_iff.mpr ⟨c, fun j ↦ (hc j (mem_univ j)).1, rfl⟩
  have hdisj : Disjoint (sameSumIPrime α m) (sameSumIDoublePrime α m) := by
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rw [sameSumIPrime_def, mem_iUnion₂] at hy₁
    rw [sameSumIDoublePrime_def, mem_iUnion₂] at hy₂
    obtain ⟨t₁, ht₁, hyt₁⟩ := hy₁
    obtain ⟨t₂, ht₂, hyt₂⟩ := hy₂
    rw [Finset.mem_Icc] at ht₁ ht₂
    rw [sameSumIUpper_def, hr_half] at hyt₁
    rw [sameSumILower_def, hr_half] at hyt₂
    have ht₁_ge : (1 : ℝ) ≤ t₁ := by exact_mod_cast ht₁.1
    have ht₂_ge : (1 : ℝ) ≤ t₂ := by exact_mod_cast ht₂.1
    have hL_ge : ((N : ℝ) - 1) * u ^ m + 2 * w ^ m + ((N : ℝ) - 1) ≤ y := by
      have : 0 ≤ ((t₁ : ℝ) - 1) * (w ^ m - u ^ m) := mul_nonneg (by linarith) (by linarith)
      linarith [hyt₁.1]
    have hR_le : y ≤ ((N : ℝ) - 1) * u ^ m + 2 * z ^ m + ((N : ℝ) - 1) := by
      have : 0 ≤ ((t₂ : ℝ) - 1) * (1 - z ^ m) := mul_nonneg (by linarith) (by linarith)
      linarith [hyt₂.2]
    linarith
  exact ⟨hIPrime_sub, hIDoublePrime_sub, hdisj⟩

end Theorem3Repaired

end Papers.arxiv_2307_08135
