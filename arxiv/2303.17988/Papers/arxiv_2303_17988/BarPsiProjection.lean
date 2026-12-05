module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piet Groeneboom and Geurt Jongbloed, "Confidence intervals in monotone regression",
arXiv:2303.17988 (v1), https://arxiv.org/abs/2303.17988. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_17988.IsotonicRegression

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Piecewise-Constant Test-Function Projection

This module formalizes the piecewise-constant test-function projection `barPsi` along the
level sets of the isotonic step function `isotonicStepFun`, its empirical orthogonality to
isotonic residuals, measurability, and Lipschitz approximation bounds from the Appendix of
Groeneboom and Jongbloed (`arXiv:2303.17988v1`).

## Main declarations

- `Papers.arxiv_2303_17988.barPsiVal`, `Papers.arxiv_2303_17988.barPsi`:
  piecewise-constant projection constant on level sets of `isotonicStepFun x y`.
- `Papers.arxiv_2303_17988.barPsi_eq_of_isotonicStepFun_eq`:
  constancy on level sets of `isotonicStepFun x y`.
- `Papers.arxiv_2303_17988.sum_barPsi_mul_sub_isotonicStepFun_eq_zero`:
  exact empirical orthogonality to isotonic residuals.
- `Papers.arxiv_2303_17988.measurable_barPsi`: Borel measurability.
- `Papers.arxiv_2303_17988.abs_barPsi_sub_le_of_levelSet_subset`,
  `Papers.arxiv_2303_17988.barPsi_eq_zero_of_not_mem_Icc`,
  `Papers.arxiv_2303_17988.abs_barPsi_sub_le`: uniform and pointwise approximation bounds.

## Source correspondence

From `SLSE.tex` (`arXiv:2303.17988v1`), Section
`\ref{section:appendix}`, proofs of Theorems `\ref{th:limit_SLSE}` and `\ref{th:bootstrap_SLSE}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_17988

/-! ### Piecewise-Constant Test-Function Projection `barPsi` -/

section BarPsi

variable {n : ℕ}

/-- Auxiliary level-value map defining `barPsi` as a function of the level `c = f̂ u`. -/
noncomputable def barPsiVal (x y : Fin n → ℝ) (f₀ ψ : ℝ → ℝ) (c : ℝ) : ℝ := by
  classical
  exact
    let L := {w ∈ Set.Icc (0 : ℝ) 1 | isotonicStepFun x y w = c}
    if L.Nonempty then
      if hex : ∃ s ∈ L, f₀ s = c then ψ (Classical.choose hex)
      else if ∀ w ∈ L, c < f₀ w then ψ (sInf L) else ψ (sSup L)
    else 0

/-- Piecewise-constant approximation of a test function `ψ : ℝ → ℝ` along the level sets of
`isotonicStepFun x y` on `[0, 1]`. On each nonempty level set `L = {w ∈ [0, 1] | f̂ w = c}`,
it selects `ψ s` at a crossing `f₀ s = c` if one exists, `ψ (sInf L)` if `c < f₀` on `L`,
and `ψ (sSup L)` otherwise. -/
noncomputable def barPsi (x y : Fin n → ℝ) (f₀ ψ : ℝ → ℝ) (u : ℝ) : ℝ :=
  barPsiVal x y f₀ ψ (isotonicStepFun x y u)

theorem barPsi_def (x y : Fin n → ℝ) (f₀ ψ : ℝ → ℝ) (u : ℝ) :
    barPsi x y f₀ ψ u = barPsiVal x y f₀ ψ (isotonicStepFun x y u) := rfl

/-- `barPsi x y f₀ ψ` depends on `u` only through `isotonicStepFun x y u`, so it is constant on
every level set of `isotonicStepFun x y`. -/
theorem barPsi_eq_of_isotonicStepFun_eq (x y : Fin n → ℝ) (f₀ ψ : ℝ → ℝ) {u v : ℝ}
    (h : isotonicStepFun x y u = isotonicStepFun x y v) :
    barPsi x y f₀ ψ u = barPsi x y f₀ ψ v := by
  rw [barPsi_def, barPsi_def, h]

/-- Exact empirical orthogonality of `barPsi x y f₀ ψ` to the isotonic regression residuals
when the covariates `x` are distinct. -/
theorem sum_barPsi_mul_sub_isotonicStepFun_eq_zero {x : Fin n → ℝ} (hx : Function.Injective x)
    (y : Fin n → ℝ) (f₀ ψ : ℝ → ℝ) :
    ∑ i : Fin n, barPsi x y f₀ ψ (x i) * (y i - isotonicStepFun x y (x i)) = 0 :=
  sum_mul_sub_isotonicStepFun_eq_zero hx y (barPsi x y f₀ ψ)
    (fun _ _ h ↦ barPsi_eq_of_isotonicStepFun_eq x y f₀ ψ h)

private lemma exists_finset_range_isotonicStepFun (x y : Fin n → ℝ) :
    ∃ R : Finset ℝ, ∀ t : ℝ, isotonicStepFun x y t ∈ R := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨{0}, fun t ↦ by simp⟩
  · refine ⟨Finset.univ.image (isotonicOrdered (y ∘ Tuple.sort x)), fun t ↦ ?_⟩
    rw [isotonicStepFun_def, dite_eq_left hn]
    split_ifs with hS
    · obtain ⟨k, _, hk_eq⟩ := Finset.exists_mem_eq_sup' hS (isotonicOrdered (y ∘ Tuple.sort x))
      rw [hk_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))

/-- Borel measurability of `u ↦ barPsi x y f₀ ψ u` for fixed `(x, y, f₀, ψ)`. -/
theorem measurable_barPsi (x y : Fin n → ℝ) (f₀ ψ : ℝ → ℝ) :
    Measurable (barPsi x y f₀ ψ) := by
  obtain ⟨R, hR⟩ := exists_finset_range_isotonicStepFun x y
  have hfun : barPsi x y f₀ ψ = fun u ↦ ∑ c ∈ R,
      Set.indicator {w : ℝ | isotonicStepFun x y w = c} (fun _ ↦ barPsiVal x y f₀ ψ c) u := by
    funext u
    rw [Finset.sum_eq_single (isotonicStepFun x y u)]
    · rw [Set.indicator_of_mem (by rfl : isotonicStepFun x y u = isotonicStepFun x y u), barPsi_def]
    · intro c _ hne; rw [Set.indicator_of_notMem]; simpa using hne.symm
    · intro hnot; exact absurd (hR u) hnot
  rw [hfun]
  refine Finset.measurable_sum R fun c _ ↦
    measurable_const.indicator
      ((measurableSet_singleton c).preimage (monotone_isotonicStepFun x y).measurable)

private lemma ordConnected_levelSet (x y : Fin n → ℝ) (c : ℝ) :
    Set.OrdConnected {w ∈ Set.Icc (0 : ℝ) 1 | isotonicStepFun x y w = c} := by
  refine ⟨fun w₁ hw₁ w₂ hw₂ z hz ↦ ⟨⟨le_trans hw₁.1.1 hz.1, le_trans hz.2 hw₂.1.2⟩, ?_⟩⟩
  have h1 : c ≤ isotonicStepFun x y z := hw₁.2 ▸ monotone_isotonicStepFun x y hz.1
  have h2 : isotonicStepFun x y z ≤ c := hw₂.2 ▸ monotone_isotonicStepFun x y hz.2
  linarith

/-- Pointwise approximation bound for `barPsi` at any point `u ∈ [a, b] ⊆ [0, 1]` whose level
set lies inside `[a, b]`. -/
theorem abs_barPsi_sub_le_of_levelSet_subset (x y : Fin n → ℝ) {f₀ ψ : ℝ → ℝ}
    {a b m L_ψ u : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hf₀ : ContinuousOn f₀ (Set.Icc a b)) (hm : 0 < m)
    (hf₀_mono : ∀ v₁ v₂, a ≤ v₁ → v₁ ≤ v₂ → v₂ ≤ b → m * (v₂ - v₁) ≤ f₀ v₂ - f₀ v₁)
    (hLψ : 0 ≤ L_ψ)
    (hψ_lip : ∀ v₁ ∈ Set.Icc a b, ∀ v₂ ∈ Set.Icc a b, |ψ v₁ - ψ v₂| ≤ L_ψ * |v₁ - v₂|)
    (hu : u ∈ Set.Icc a b)
    (hL_sub : {w ∈ Set.Icc (0 : ℝ) 1 | isotonicStepFun x y w = isotonicStepFun x y u} ⊆
      Set.Icc a b) :
    |barPsi x y f₀ ψ u - ψ u| ≤ (L_ψ / m) * |isotonicStepFun x y u - f₀ u| := by
  classical
  set c := isotonicStepFun x y u
  set L := {w ∈ Set.Icc (0 : ℝ) 1 | isotonicStepFun x y w = c}
  have huL : u ∈ L := ⟨⟨le_trans ha0 hu.1, le_trans hu.2 hb1⟩, rfl⟩
  have hL_ne : L.Nonempty := ⟨u, huL⟩
  have hL_bddBelow : BddBelow L := ⟨a, fun w hw ↦ (hL_sub hw).1⟩
  have hL_bddAbove : BddAbove L := ⟨b, fun w hw ↦ (hL_sub hw).2⟩
  have hstep : ∀ z ∈ Set.Icc a b, m * |z - u| ≤ |c - f₀ u| →
      |ψ z - ψ u| ≤ (L_ψ / m) * |c - f₀ u| := fun z hz hdist ↦
    calc |ψ z - ψ u| ≤ L_ψ * |z - u| := hψ_lip z hz u hu
      _ = (L_ψ / m) * (m * |z - u|) := by field_simp [hm.ne']
      _ ≤ (L_ψ / m) * |c - f₀ u| := mul_le_mul_of_nonneg_left hdist (div_nonneg hLψ hm.le)
  have hbar : barPsi x y f₀ ψ u =
      if hex : ∃ s ∈ L, f₀ s = c then ψ (Classical.choose hex)
      else if ∀ w ∈ L, c < f₀ w then ψ (sInf L) else ψ (sSup L) := by
    rw [barPsi_def]; unfold barPsiVal; exact ite_eq_left hL_ne
  rw [hbar]
  split_ifs with hex hgt
  · set s := Classical.choose hex
    have hs_Icc : s ∈ Set.Icc a b := hL_sub (Classical.choose_spec hex).1
    have hfs : f₀ s = c := (Classical.choose_spec hex).2
    refine hstep s hs_Icc ?_
    rcases le_total s u with hsu | hus
    · rw [abs_of_nonpos (sub_nonpos.mpr hsu), neg_sub]
      have h1 := hf₀_mono s u hs_Icc.1 hsu hu.2; rw [hfs] at h1
      have h2 : f₀ u - c ≤ |c - f₀ u| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hus)]
      have h1 := hf₀_mono u s hu.1 hus hs_Icc.2; rw [hfs] at h1
      exact le_trans h1 (le_abs_self _)
  · set τ := sInf L
    have hτ_le_u : τ ≤ u := csInf_le hL_bddBelow huL
    have ha_le_τ : a ≤ τ := le_csInf hL_ne (fun w hw ↦ (hL_sub hw).1)
    have hτ_Icc : τ ∈ Set.Icc a b := ⟨ha_le_τ, le_trans hτ_le_u hu.2⟩
    have _ : (nhdsWithin τ L).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (csInf_mem_closure hL_ne hL_bddBelow)
    have hc_le : c ≤ f₀ τ :=
      ge_of_tendsto ((hf₀ τ hτ_Icc).mono_left (nhdsWithin_mono τ hL_sub))
        (eventually_nhdsWithin_of_forall fun w hw ↦ (hgt w hw).le)
    refine hstep τ hτ_Icc ?_
    rw [abs_of_nonpos (sub_nonpos.mpr hτ_le_u), neg_sub]
    have h1 := hf₀_mono τ u ha_le_τ hτ_le_u hu.2
    have h2 : f₀ u - c ≤ |c - f₀ u| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith
  · have hlt_all : ∀ w ∈ L, f₀ w < c := by
      push Not at hgt; obtain ⟨w₀, hw₀L, hw₀_le⟩ := hgt
      have hw₀_lt : f₀ w₀ < c := lt_of_le_of_ne hw₀_le (fun h ↦ hex ⟨w₀, hw₀L, h⟩)
      intro w hwL; by_contra hnot; push Not at hnot
      have hw_gt : c < f₀ w := lt_of_le_of_ne hnot (fun h ↦ hex ⟨w, hwL, h.symm⟩)
      rcases le_total w₀ w with hw0w | hww0
      · have hsub := (ordConnected_levelSet x y c).out hw₀L hwL
        obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hw0w (hf₀.mono (hsub.trans hL_sub))
          ⟨hw₀_lt.le, hw_gt.le⟩
        exact hex ⟨s, hsub hs, hfs⟩
      · have hsub := (ordConnected_levelSet x y c).out hwL hw₀L
        obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' hww0 (hf₀.mono (hsub.trans hL_sub))
          ⟨hw₀_lt.le, hw_gt.le⟩
        exact hex ⟨s, hsub hs, hfs⟩
    set τ' := sSup L
    have hu_le_τ' : u ≤ τ' := le_csSup hL_bddAbove huL
    have hτ'_le_b : τ' ≤ b := csSup_le hL_ne (fun w hw ↦ (hL_sub hw).2)
    have hτ'_Icc : τ' ∈ Set.Icc a b := ⟨le_trans hu.1 hu_le_τ', hτ'_le_b⟩
    have _ : (nhdsWithin τ' L).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (csSup_mem_closure hL_ne hL_bddAbove)
    have hle_c : f₀ τ' ≤ c :=
      le_of_tendsto ((hf₀ τ' hτ'_Icc).mono_left (nhdsWithin_mono τ' hL_sub))
        (eventually_nhdsWithin_of_forall fun w hw ↦ (hlt_all w hw).le)
    refine hstep τ' hτ'_Icc ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hu_le_τ')]
    exact le_trans (by linarith [hf₀_mono u τ' hu.1 hu_le_τ' hτ'_le_b]) (le_abs_self (c - f₀ u))

private lemma eq_zero_of_not_mem_Ioo_of_lipschitz {ψ : ℝ → ℝ} {a t₁ t₂ b L_ψ : ℝ}
    (hat₁ : a < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂b : t₂ < b) (hLψ : 0 ≤ L_ψ)
    (hψ_lip : ∀ v₁ ∈ Set.Icc a b, ∀ v₂ ∈ Set.Icc a b, |ψ v₁ - ψ v₂| ≤ L_ψ * |v₁ - v₂|)
    (hψ_supp : ∀ w, w ∉ Set.Icc t₁ t₂ → ψ w = 0) :
    ∀ w, w ∉ Set.Ioo t₁ t₂ → ψ w = 0 := by
  have hzero_end : ∀ (t : ℝ), t ∈ Set.Icc a b →
      (∀ ε > 0, ∃ w ∈ Set.Icc a b, |t - w| ≤ ε ∧ ψ w = 0) → ψ t = 0 := fun t ht happrox ↦ by
    by_contra hne
    have hpos : 0 < |ψ t| := abs_pos.mpr hne
    obtain ⟨w, hw_Icc, hdist, hw0⟩ := happrox (|ψ t| / (2 * (L_ψ + 1))) (by positivity)
    have hlip := hψ_lip t ht w hw_Icc; rw [hw0, sub_zero] at hlip
    have hbound : L_ψ * (|ψ t| / (2 * (L_ψ + 1))) < |ψ t| := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * (L_ψ + 1))]; nlinarith
    linarith [mul_le_mul_of_nonneg_left hdist hLψ]
  have hzero_t₁ : ψ t₁ = 0 := hzero_end t₁ ⟨hat₁.le, le_trans ht₁₂ ht₂b.le⟩ fun ε hε ↦ by
    set δ := min ((t₁ - a) / 2) ε; have hδ_pos : 0 < δ := lt_min (by linarith) hε
    refine ⟨t₁ - δ, ⟨by linarith [min_le_left ((t₁ - a) / 2) ε], by linarith⟩, ?_,
      hψ_supp _ (fun h ↦ by linarith [h.1])⟩
    rw [show t₁ - (t₁ - δ) = δ by ring, abs_of_pos hδ_pos]; exact min_le_right _ _
  have hzero_t₂ : ψ t₂ = 0 := hzero_end t₂ ⟨le_trans hat₁.le ht₁₂, ht₂b.le⟩ fun ε hε ↦ by
    set δ := min ((b - t₂) / 2) ε; have hδ_pos : 0 < δ := lt_min (by linarith) hε
    refine ⟨t₂ + δ, ⟨by linarith, by linarith [min_le_left ((b - t₂) / 2) ε]⟩, ?_,
      hψ_supp _ (fun h ↦ by linarith [h.2])⟩
    rw [show t₂ - (t₂ + δ) = -δ by ring, abs_neg, abs_of_pos hδ_pos]; exact min_le_right _ _
  intro w hw
  by_cases hw_Icc : w ∈ Set.Icc t₁ t₂
  · rcases hw_Icc.1.eq_or_lt with rfl | h1
    · exact hzero_t₁
    · rcases hw_Icc.2.eq_or_lt with rfl | h2
      · exact hzero_t₂
      · exact absurd ⟨h1, h2⟩ hw
  · exact hψ_supp w hw_Icc

private lemma barPsi_eq_zero_of_levelSet_disjoint (x y : Fin n → ℝ) (f₀ ψ : ℝ → ℝ)
    {t₁ t₂ u : ℝ} (hψ_supp : ∀ w, w ∉ Set.Ioo t₁ t₂ → ψ w = 0)
    (hdisj : (∀ w ∈ {w ∈ Set.Icc (0 : ℝ) 1 | isotonicStepFun x y w = isotonicStepFun x y u},
      w ≤ t₁) ∨
      (∀ w ∈ {w ∈ Set.Icc (0 : ℝ) 1 | isotonicStepFun x y w = isotonicStepFun x y u},
        t₂ ≤ w)) : barPsi x y f₀ ψ u = 0 := by
  classical
  rw [barPsi_def]; unfold barPsiVal
  set c := isotonicStepFun x y u
  set L := {w ∈ Set.Icc (0 : ℝ) 1 | isotonicStepFun x y w = c}
  dsimp only []
  split_ifs with hL hex hgt
  · rcases hdisj with hle | hge
    · exact hψ_supp _ (fun h ↦ by linarith [hle _ (Classical.choose_spec hex).1, h.1])
    · exact hψ_supp _ (fun h ↦ by linarith [hge _ (Classical.choose_spec hex).1, h.2])
  · have hL_bddBelow : BddBelow L := ⟨0, fun w hw ↦ hw.1.1⟩
    rcases hdisj with hle | hge
    · obtain ⟨w₀, hw₀⟩ := hL
      exact hψ_supp _ (fun h ↦ by linarith [le_trans (csInf_le hL_bddBelow hw₀) (hle w₀ hw₀), h.1])
    · exact hψ_supp _ (fun h ↦ by linarith [le_csInf hL hge, h.2])
  · have hL_bddAbove : BddAbove L := ⟨1, fun w hw ↦ hw.1.2⟩
    rcases hdisj with hle | hge
    · exact hψ_supp _ (fun h ↦ by linarith [csSup_le hL hle, h.1])
    · obtain ⟨w₀, hw₀⟩ := hL
      exact hψ_supp _ (fun h ↦ by
        linarith [le_trans (hge w₀ hw₀) (le_csSup hL_bddAbove hw₀), h.2])
  · rfl

/-- Uniform closeness of `isotonicStepFun x y` to a strictly increasing `f₀` on `[a, b]` implies
strict separation `f̂ a < f̂ t₁` and `f̂ t₂ < f̂ b` for `[t₁, t₂] ⊂ (a, b)`. -/
theorem isotonicStepFun_lt_of_close (x y : Fin n → ℝ) {f₀ : ℝ → ℝ} {a t₁ t₂ b m : ℝ}
    (hat₁ : a < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂b : t₂ < b)
    (hf₀_mono : ∀ v₁ v₂, a ≤ v₁ → v₁ ≤ v₂ → v₂ ≤ b → m * (v₂ - v₁) ≤ f₀ v₂ - f₀ v₁)
    (hclose : ∀ w ∈ Set.Icc a b,
      |isotonicStepFun x y w - f₀ w| < (m / 2) * min (t₁ - a) (b - t₂)) :
    isotonicStepFun x y a < isotonicStepFun x y t₁ ∧
      isotonicStepFun x y t₂ < isotonicStepFun x y b := by
  have ha_Icc : a ∈ Set.Icc a b := ⟨le_rfl, le_trans hat₁.le (le_trans ht₁₂ ht₂b.le)⟩
  have ht₁_Icc : t₁ ∈ Set.Icc a b := ⟨hat₁.le, le_trans ht₁₂ ht₂b.le⟩
  have ht₂_Icc : t₂ ∈ Set.Icc a b := ⟨le_trans hat₁.le ht₁₂, ht₂b.le⟩
  have hb_Icc : b ∈ Set.Icc a b := ⟨le_trans hat₁.le (le_trans ht₁₂ ht₂b.le), le_rfl⟩
  have hmin_pos : 0 < min (t₁ - a) (b - t₂) := lt_min (by linarith) (by linarith)
  have hm_pos : 0 < m := by
    have h1 := lt_of_le_of_lt (abs_nonneg (isotonicStepFun x y a - f₀ a)) (hclose a ha_Icc)
    nlinarith
  constructor
  · have hca := abs_lt.mp (hclose a ha_Icc); have hct₁ := abs_lt.mp (hclose t₁ ht₁_Icc)
    have hmono := hf₀_mono a t₁ le_rfl hat₁.le (le_trans ht₁₂ ht₂b.le)
    have hmin1 := min_le_left (t₁ - a) (b - t₂); nlinarith
  · have hct₂ := abs_lt.mp (hclose t₂ ht₂_Icc); have hcb := abs_lt.mp (hclose b hb_Icc)
    have hmono := hf₀_mono t₂ b (le_trans hat₁.le ht₁₂) ht₂b.le le_rfl
    have hmin2 := min_le_right (t₁ - a) (b - t₂); nlinarith

/-- Outside `[a, b]`, `barPsi x y f₀ ψ` vanishes identically whenever `ψ` vanishes outside
`(t₁, t₂)` and `isotonicStepFun x y` strictly separates `a` from `t₁` and `t₂` from `b`. -/
theorem barPsi_eq_zero_of_not_mem_Icc (x y : Fin n → ℝ) (f₀ ψ : ℝ → ℝ)
    {a t₁ t₂ b u : ℝ} (hψ_supp : ∀ w, w ∉ Set.Ioo t₁ t₂ → ψ w = 0)
    (hfa : isotonicStepFun x y a < isotonicStepFun x y t₁)
    (hfb : isotonicStepFun x y t₂ < isotonicStepFun x y b) (hu : u ∉ Set.Icc a b) :
    barPsi x y f₀ ψ u = 0 := by
  have hlt_or_gt : u < a ∨ b < u := by by_contra h; push Not at h; exact hu ⟨h.1, h.2⟩
  apply barPsi_eq_zero_of_levelSet_disjoint x y f₀ ψ hψ_supp
  rcases hlt_or_gt with hua | hbu
  · left; intro w hw; by_contra hnot; push Not at hnot
    linarith [monotone_isotonicStepFun x y hnot.le, monotone_isotonicStepFun x y hua.le, hw.2]
  · right; intro w hw; by_contra hnot; push Not at hnot
    linarith [monotone_isotonicStepFun x y hnot.le, monotone_isotonicStepFun x y hbu.le, hw.2]

/-- Outside `[a, b]`, `barPsi x y f₀ ψ` vanishes under uniform closeness of `isotonicStepFun x y`
to `f₀` on `[a, b]` when `ψ` is Lipschitz on `[a, b]` and supported on `[t₁, t₂] ⊂ (a, b)`. -/
theorem barPsi_eq_zero_of_not_mem_Icc_of_close (x y : Fin n → ℝ) {f₀ ψ : ℝ → ℝ}
    {a t₁ t₂ b m L_ψ u : ℝ} (hat₁ : a < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂b : t₂ < b)
    (hf₀_mono : ∀ v₁ v₂, a ≤ v₁ → v₁ ≤ v₂ → v₂ ≤ b → m * (v₂ - v₁) ≤ f₀ v₂ - f₀ v₁)
    (hLψ : 0 ≤ L_ψ)
    (hψ_lip : ∀ v₁ ∈ Set.Icc a b, ∀ v₂ ∈ Set.Icc a b, |ψ v₁ - ψ v₂| ≤ L_ψ * |v₁ - v₂|)
    (hψ_supp : ∀ w, w ∉ Set.Icc t₁ t₂ → ψ w = 0)
    (hclose : ∀ w ∈ Set.Icc a b,
      |isotonicStepFun x y w - f₀ w| < (m / 2) * min (t₁ - a) (b - t₂))
    (hu : u ∉ Set.Icc a b) : barPsi x y f₀ ψ u = 0 := by
  have hsep := isotonicStepFun_lt_of_close x y hat₁ ht₁₂ ht₂b hf₀_mono hclose
  exact barPsi_eq_zero_of_not_mem_Icc x y f₀ ψ
    (eq_zero_of_not_mem_Ioo_of_lipschitz hat₁ ht₁₂ ht₂b hLψ hψ_lip hψ_supp) hsep.1 hsep.2 hu

/-- Pointwise approximation bound for `barPsi` on `[a, b]` given strict endpoint separation
`f̂ a < f̂ t₁` and `f̂ t₂ < f̂ b`. -/
theorem abs_barPsi_sub_le_of_lt (x y : Fin n → ℝ) {f₀ ψ : ℝ → ℝ}
    {a t₁ t₂ b m L_ψ u : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hf₀ : ContinuousOn f₀ (Set.Icc a b)) (hm : 0 < m)
    (hf₀_mono : ∀ v₁ v₂, a ≤ v₁ → v₁ ≤ v₂ → v₂ ≤ b → m * (v₂ - v₁) ≤ f₀ v₂ - f₀ v₁)
    (hLψ : 0 ≤ L_ψ)
    (hψ_lip : ∀ v₁ ∈ Set.Icc a b, ∀ v₂ ∈ Set.Icc a b, |ψ v₁ - ψ v₂| ≤ L_ψ * |v₁ - v₂|)
    (hψ_supp : ∀ w, w ∉ Set.Ioo t₁ t₂ → ψ w = 0)
    (hfa : isotonicStepFun x y a < isotonicStepFun x y t₁)
    (hfb : isotonicStepFun x y t₂ < isotonicStepFun x y b) (hu : u ∈ Set.Icc a b) :
    |barPsi x y f₀ ψ u - ψ u| ≤ (L_ψ / m) * |isotonicStepFun x y u - f₀ u| := by
  set c := isotonicStepFun x y u
  set L := {w ∈ Set.Icc (0 : ℝ) 1 | isotonicStepFun x y w = c}
  by_cases hhit : ∃ w₀ ∈ L, w₀ ∈ Set.Ioo t₁ t₂
  · obtain ⟨w₀, hw₀L, hw₀_Ioo⟩ := hhit
    have hL_sub : L ⊆ Set.Icc a b := fun w hw ↦ by
      have hfw : isotonicStepFun x y w = isotonicStepFun x y w₀ := hw.2.trans hw₀L.2.symm
      refine ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt
        linarith [monotone_isotonicStepFun x y hlt.le, monotone_isotonicStepFun x y hw₀_Ioo.1.le]
      · by_contra hgt; push Not at hgt
        linarith [monotone_isotonicStepFun x y hgt.le, monotone_isotonicStepFun x y hw₀_Ioo.2.le]
    exact abs_barPsi_sub_le_of_levelSet_subset x y ha0 hb1 hf₀ hm hf₀_mono hLψ hψ_lip hu hL_sub
  · push Not at hhit
    have huL : u ∈ L := ⟨⟨le_trans ha0 hu.1, le_trans hu.2 hb1⟩, rfl⟩
    have hψu : ψ u = 0 := hψ_supp u (hhit u huL)
    have hbar0 : barPsi x y f₀ ψ u = 0 := by
      rcases le_or_gt t₂ t₁ with ht_empty | ht_lt
      · have hψ0 : ∀ w, ψ w = 0 := fun w ↦ hψ_supp w (fun h ↦ by linarith [h.1, h.2])
        classical
        rw [barPsi_def]; unfold barPsiVal; dsimp only []
        split_ifs <;> simp [hψ0]
      · have hord := ordConnected_levelSet x y c
        have hu_side : u ≤ t₁ ∨ t₂ ≤ u := by
          by_contra h; push Not at h; exact hhit u huL ⟨h.1, h.2⟩
        apply barPsi_eq_zero_of_levelSet_disjoint x y f₀ ψ hψ_supp
        rcases hu_side with hut₁ | ht₂u
        · left; intro w hw; by_contra hnot; push Not at hnot
          have hw_ge : t₂ ≤ w := by by_contra hlt2; push Not at hlt2; exact hhit w hw ⟨hnot, hlt2⟩
          exact hhit ((t₁ + t₂) / 2) (hord.out huL hw ⟨by linarith, by linarith⟩)
            ⟨by linarith, by linarith⟩
        · right; intro w hw; by_contra hnot; push Not at hnot
          have hw_le : w ≤ t₁ := by by_contra hgt1; push Not at hgt1; exact hhit w hw ⟨hgt1, hnot⟩
          exact hhit ((t₁ + t₂) / 2) (hord.out hw huL ⟨by linarith, by linarith⟩)
            ⟨by linarith, by linarith⟩
    rw [hbar0, hψu, sub_zero, abs_zero]; positivity

/-- Pointwise approximation error bound for `barPsi`: if `f₀` is continuous and strictly
increasing with slope at least `m > 0` on `[a, b] ⊆ [0, 1]`, `ψ` is `L_ψ`-Lipschitz on `[a, b]`
and supported on `[t₁, t₂] ⊂ (a, b)`, and `isotonicStepFun x y` is uniformly within
`(m / 2) * min (t₁ - a) (b - t₂)` of `f₀` on `[a, b]`, then
`|barPsi x y f₀ ψ u - ψ u| ≤ (L_ψ / m) * |isotonicStepFun x y u - f₀ u|` for every `u ∈ [a, b]`. -/
theorem abs_barPsi_sub_le (x y : Fin n → ℝ) {f₀ ψ : ℝ → ℝ}
    {a t₁ t₂ b m L_ψ u : ℝ} (ha0 : 0 ≤ a) (hat₁ : a < t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂b : t₂ < b) (hb1 : b ≤ 1) (hf₀ : ContinuousOn f₀ (Set.Icc a b)) (hm : 0 < m)
    (hf₀_mono : ∀ v₁ v₂, a ≤ v₁ → v₁ ≤ v₂ → v₂ ≤ b → m * (v₂ - v₁) ≤ f₀ v₂ - f₀ v₁)
    (hLψ : 0 ≤ L_ψ)
    (hψ_lip : ∀ v₁ ∈ Set.Icc a b, ∀ v₂ ∈ Set.Icc a b, |ψ v₁ - ψ v₂| ≤ L_ψ * |v₁ - v₂|)
    (hψ_supp : ∀ w, w ∉ Set.Icc t₁ t₂ → ψ w = 0)
    (hclose : ∀ w ∈ Set.Icc a b,
      |isotonicStepFun x y w - f₀ w| < (m / 2) * min (t₁ - a) (b - t₂))
    (hu : u ∈ Set.Icc a b) :
    |barPsi x y f₀ ψ u - ψ u| ≤ (L_ψ / m) * |isotonicStepFun x y u - f₀ u| := by
  have hsep := isotonicStepFun_lt_of_close x y hat₁ ht₁₂ ht₂b hf₀_mono hclose
  exact abs_barPsi_sub_le_of_lt x y ha0 hb1 hf₀ hm hf₀_mono hLψ hψ_lip
    (eq_zero_of_not_mem_Ioo_of_lipschitz hat₁ ht₁₂ ht₂b hLψ hψ_lip hψ_supp)
    hsep.1 hsep.2 hu

end BarPsi

end Papers.arxiv_2303_17988
