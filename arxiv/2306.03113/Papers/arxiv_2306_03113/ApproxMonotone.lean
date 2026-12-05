module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman R. Goswami, "Generalizing the
   Concept of Bounded Variation", arXiv:2306.03113 (v1), https://arxiv.org/abs/2306.03113.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.03113/README.md.
-/

public import PaperLib.Analysis.Convex.PhiConvexity
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Approximately Monotone Functions and Monotone Majorants

Formalization of Section 2 ("On approximately monotone and Hölder Functions") and the Section 1
power-monotonicity remarks of Angshuman R. Goswami, *Generalizing the Concept of Bounded
Variation* (`arXiv:2306.03113v1`), built on the canonical `Function.IsPhiMonotoneOn`,
`Function.IsPhiHolderOn`, and `Function.IsSuperadditiveOn` predicates together with `Mathlib`
convexity and concavity under standard Lean axioms.

## Main declarations

* Characterization bridges: `isPhiMonotoneOn_iff_le`, `isPhiHolderOn_iff_le`,
  `isSuperadditiveOn_neg_iff`, `zero_le_at_zero_of_subadditiveOn`.
* Section 1 power-monotonicity remarks: `monotoneOn_add_id_of_isPhiMonotoneOn_id`,
  `monotoneOn_add_id_of_rpow_one`, `monotoneOn_of_rpow_monotone`.
* Proposition `88` (`prp_88_sub_ineq`, `prp_88_ineq`, `neg_isPhiMonotoneOn`) and Corollary `903`
  (`rpow_subadditiveOn`, `cor_903_repaired`, `cor_903_printed_counterexample` — noting the missing
  exponent `^p` on `y` in the printed right-hand side of `(980)`).
* Theorem `777` (`thm_777_forward`, `thm_777_converse`, `thm_777_converse_of_subset`,
  `thm_777_converse_Icc`) and Corollary `2233` (`cor_2233_of_isPhiMonotoneOn`, `cor_2233`,
  `cor_2233_unit`).
* Intended-domain non-vacuity witnesses: `nonvacuity_thm_777_witness`,
  `nonvacuity_cor_2233_witness`, and `not_monotoneOn_neg_sqrt_witness`.
-/

public section

namespace Papers.arxiv_2306_03113

open PaperLib

/-! ### Characterization bridges for `Φ`-monotonicity, `Φ`-Hölder, and subadditivity -/

section CharacterizationBridges

/-- When `0 ≤ Φ 0`, `Function.IsPhiMonotoneOn Φ s f` is equivalent to the `x ≤ y` form
`f x ≤ f y + Φ (y - x)` used throughout Section 2. -/
theorem isPhiMonotoneOn_iff_le {Φ : ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ} (hΦ0 : 0 ≤ Φ 0) :
    Function.IsPhiMonotoneOn Φ s f ↔
      ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → x ≤ y → f x ≤ f y + Φ (y - x) := by
  rw [Function.isPhiMonotoneOn_iff]
  refine ⟨fun hf x hx y hy hxy ↦ ?_, fun hf x hx y hy hxy ↦ hf hx hy hxy.le⟩
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rw [sub_self]
    linarith [hΦ0]
  · exact hf hx hy hlt

/-- When `0 ≤ Φ 0`, `Function.IsPhiHolderOn Φ s f` on `ℝ` is equivalent to `f x ≤ f y + Φ (y - x)`
and `-f x ≤ -f y + Φ (y - x)` for all `x, y ∈ s` with `x ≤ y`. -/
theorem isPhiHolderOn_iff_le {Φ : ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ} (hΦ0 : 0 ≤ Φ 0) :
    Function.IsPhiHolderOn Φ s f ↔
      ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → x ≤ y →
        f x ≤ f y + Φ (y - x) ∧ -f x ≤ -f y + Φ (y - x) := by
  rw [Function.isPhiHolderOn_iff_isPhiMonotoneOn_and_neg hΦ0,
    isPhiMonotoneOn_iff_le hΦ0, isPhiMonotoneOn_iff_le hΦ0]
  refine ⟨fun ⟨hf, hnf⟩ x hx y hy hxy ↦ ⟨hf hx hy hxy, ?_⟩,
    fun h ↦ ⟨fun x hx y hy hxy ↦ (h hx hy hxy).1, fun x hx y hy hxy ↦ ?_⟩⟩
  · simpa only [Pi.neg_apply] using hnf hx hy hxy
  · simpa only [Pi.neg_apply] using (h hx hy hxy).2

/-- Subadditivity of `Φ` on `s` coincides with `Function.IsSuperadditiveOn (-Φ) s`. -/
theorem isSuperadditiveOn_neg_iff (Φ : ℝ → ℝ) (s : Set ℝ) :
    Function.IsSuperadditiveOn (-Φ) s ↔
      ∀ ⦃u : ℝ⦄, u ∈ s → ∀ ⦃v : ℝ⦄, v ∈ s → u + v ∈ s → Φ (u + v) ≤ Φ u + Φ v := by
  rw [Function.isSuperadditiveOn_iff]
  refine ⟨fun h u hu v hv huv ↦ ?_, fun h u hu v hv huv ↦ ?_⟩
  · have h' := h hu hv huv
    simp only [Pi.neg_apply] at h'
    linarith
  · simp only [Pi.neg_apply]
    linarith [h hu hv huv]

/-- A subadditive function on a set containing `0` satisfies `0 ≤ Φ 0`. -/
theorem zero_le_at_zero_of_subadditiveOn {s : Set ℝ} {Φ : ℝ → ℝ} (hs0 : (0 : ℝ) ∈ s)
    (hΦ_sub : ∀ ⦃u : ℝ⦄, u ∈ s → ∀ ⦃v : ℝ⦄, v ∈ s → u + v ∈ s → Φ (u + v) ≤ Φ u + Φ v) :
    0 ≤ Φ 0 := by
  have h := hΦ_sub hs0 hs0 (by simpa only [add_zero] using hs0)
  rw [add_zero] at h
  linarith

private lemma sub_mem_of_convex_of_zero_mem {s : Set ℝ}
    (hs_conv : Convex ℝ s) (hs0 : (0 : ℝ) ∈ s) (hs_nn : s ⊆ Set.Ici 0)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) :
    y - x ∈ s :=
  hs_conv.ordConnected.out hs0 hy ⟨sub_nonneg.mpr hxy, sub_le_self y (hs_nn hx)⟩

end CharacterizationBridges

/-! ### Section 1 power-monotonicity remarks -/

section PowerMonotonicityRemarks

/-- Section 1 (`p = 1` remark): if `f x ≤ f y + (y - x)` for all `x < y` in `I`, then
`t ↦ f t + t` is monotone on `I`. -/
theorem monotoneOn_add_id_of_isPhiMonotoneOn_id {I : Set ℝ} {f : ℝ → ℝ}
    (hf : Function.IsPhiMonotoneOn (fun t : ℝ ↦ t) I f) :
    MonotoneOn (fun t ↦ f t + t) I := by
  rw [Function.isPhiMonotoneOn_iff] at hf
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · linarith [hf hx hy hlt]

/-- Explicit `(y - x) ^ (1 : ℝ)` form of the Section 1 `p = 1` remark. -/
theorem monotoneOn_add_id_of_rpow_one {I : Set ℝ} {f : ℝ → ℝ}
    (hf : Function.IsPhiMonotoneOn (fun t : ℝ ↦ t ^ (1 : ℝ)) I f) :
    MonotoneOn (fun t ↦ f t + t) I := by
  rw [Function.isPhiMonotoneOn_iff] at hf
  refine monotoneOn_add_id_of_isPhiMonotoneOn_id ((Function.isPhiMonotoneOn_iff _ _ _).mpr ?_)
  intro x hx y hy hxy
  simpa only [Real.rpow_one] using hf hx hy hxy

private lemma exists_nat_pos_rpow_gt {q : ℝ} (hq : 0 < q) (M : ℝ) :
    ∃ n : ℕ, 0 < n ∧ M < (n : ℝ) ^ q := by
  set δ : ℝ := (2 : ℝ) ^ q - 1
  have h2q : 1 < (2 : ℝ) ^ q := Real.one_lt_rpow (by norm_num) hq
  have hδ : 0 < δ := sub_pos.mpr h2q
  obtain ⟨k, hk⟩ := exists_nat_gt ((M - 1) / δ)
  refine ⟨2 ^ k, pow_pos (by norm_num) k, ?_⟩
  have h1 : 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) k
  have hM : M < 1 + (k : ℝ) * δ := by
    have hlt := (div_lt_iff₀ hδ).mp hk
    linarith
  have hpow : (1 + δ) ^ k = ((2 ^ k : ℕ) : ℝ) ^ q := by
    have h1δ : 1 + δ = (2 : ℝ) ^ q := by ring
    rw [h1δ, ← Real.rpow_natCast ((2 : ℝ) ^ q) k,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm q (k : ℝ),
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    push_cast
    rfl
  linarith

private lemma convex_uniform_grid_mem {I : Set ℝ} (hI : Convex ℝ I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i ≤ n) :
    x + (i : ℝ) * ((y - x) / (n : ℝ)) ∈ I := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h0 : 0 ≤ (i : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg i) hn_pos.le
  have h1 : (i : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    exact_mod_cast hi
  have hmem := hI hx hy (a := 1 - (i : ℝ) / (n : ℝ)) (b := (i : ℝ) / (n : ℝ))
    (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 ((i : ℝ) / (n : ℝ)))
  have heq : (1 - (i : ℝ) / (n : ℝ)) • x + ((i : ℝ) / (n : ℝ)) • y =
      x + (i : ℝ) * ((y - x) / (n : ℝ)) := by
    simp only [smul_eq_mul]
    ring
  rwa [heq] at hmem

private lemma isPhiMonotoneOn_uniform_step {Φ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Convex ℝ I) (hf : Function.IsPhiMonotoneOn Φ I f)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y) {n : ℕ} (hn : 0 < n) :
    f x ≤ f y + (n : ℝ) * Φ ((y - x) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let h : ℝ := (y - x) / (n : ℝ)
  let u : ℕ → ℝ := fun i ↦ x + (i : ℝ) * h
  have hu_mono : ∀ i < n, u i < u (i + 1) := fun i _ ↦ by
    have hh : 0 < h := div_pos (sub_pos.mpr hxy) hn_pos
    dsimp only [u]
    push_cast
    linarith
  have hu_mem : ∀ i ≤ n, u i ∈ I := fun i hi ↦ convex_uniform_grid_mem hI hx hy hn hi
  have hΦ_le : ∀ i < n, Φ (u (i + 1) - u i) ≤ Φ h := fun i _ ↦ by
    have hdiff : u (i + 1) - u i = h := by dsimp only [u]; push_cast; ring
    rw [hdiff]
  have hgrid := hf.grid_apply_le hu_mono hu_mem hΦ_le (Nat.zero_le n) le_rfl
  have hu0 : u 0 = x := by simp [u]
  have hun : u n = y := by
    dsimp only [u, h]
    rw [mul_div_cancel₀ (y - x) hn_pos.ne']
    ring
  simpa only [hu0, hun, Nat.sub_zero] using hgrid

/-- Section 1 (`p > 1` remark): if `I` is convex, `1 < p`, and `f x ≤ f y + (y - x) ^ p` for
all `x < y` in `I`, then `f` is monotone on `I`. -/
theorem monotoneOn_of_rpow_monotone {I : Set ℝ} {f : ℝ → ℝ} {p : ℝ}
    (hI : Convex ℝ I) (hp : 1 < p)
    (hf : Function.IsPhiMonotoneOn (fun t : ℝ ↦ t ^ p) I f) :
    MonotoneOn f I := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · by_contra hnot
    have hε : 0 < f x - f y := sub_pos.mpr (lt_of_not_ge hnot)
    obtain ⟨n, hn, hng⟩ := exists_nat_pos_rpow_gt (sub_pos.mpr hp) ((y - x) ^ p / (f x - f y))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hgrid := isPhiMonotoneOn_uniform_step hI hf hx hy hlt hn
    have hnp_pos : 0 < (n : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hn_pos (p - 1)
    have hpow_split : (n : ℝ) ^ p = (n : ℝ) * (n : ℝ) ^ (p - 1) := by
      have h1 := (Real.rpow_add hn_pos 1 (p - 1)).symm
      rw [Real.rpow_one, show (1 : ℝ) + (p - 1) = p by ring] at h1
      exact h1.symm
    have hterm : (n : ℝ) * ((y - x) / (n : ℝ)) ^ p = (y - x) ^ p / (n : ℝ) ^ (p - 1) := by
      rw [Real.div_rpow (sub_nonneg.mpr hlt.le) hn_pos.le, hpow_split]
      field_simp [hn_pos.ne', hnp_pos.ne']
    have hsmall : (y - x) ^ p / (n : ℝ) ^ (p - 1) < f x - f y := by
      rw [div_lt_iff₀ hnp_pos]
      have hmul := (div_lt_iff₀ hε).mp hng
      linarith
    linarith

end PowerMonotonicityRemarks

/-! ### Proposition `88` and Corollary `903` (with Erratum 1 repair) -/

section SubadditiveConcaveModuli

/-- First inequality of Proposition `88` (`(902)`): subadditivity alone on a convex subset of
`[0, ∞)` containing `0` gives `Φ y - Φ x ≤ Φ (y - x)` for `x ≤ y`. -/
theorem prp_88_sub_ineq {s : Set ℝ} {Φ : ℝ → ℝ}
    (hs_conv : Convex ℝ s) (hs0 : (0 : ℝ) ∈ s) (hs_nn : s ⊆ Set.Ici 0)
    (hΦ_sub : ∀ ⦃u : ℝ⦄, u ∈ s → ∀ ⦃v : ℝ⦄, v ∈ s → u + v ∈ s → Φ (u + v) ≤ Φ u + Φ v) :
    ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → x ≤ y → Φ y - Φ x ≤ Φ (y - x) := by
  intro x hx y hy hxy
  have hyx_mem : y - x ∈ s := sub_mem_of_convex_of_zero_mem hs_conv hs0 hs_nn hx hy hxy
  have hsum : Φ ((y - x) + x) ≤ Φ (y - x) + Φ x :=
    hΦ_sub hyx_mem hx (by simpa only [sub_add_cancel] using hy)
  rw [sub_add_cancel] at hsum
  linarith

/-- Proposition `88` (`(902)`): if `Φ` is subadditive and concave on a convex set `s ⊆ [0, ∞)`
containing `0`, then `Φ y - Φ x ≤ Φ (y - x) ≤ 2 * Φ (y / 2) - Φ x` for all `x, y ∈ s` with
`x ≤ y`. -/
theorem prp_88_ineq {s : Set ℝ} {Φ : ℝ → ℝ}
    (hs_conv : Convex ℝ s) (hs0 : (0 : ℝ) ∈ s) (hs_nn : s ⊆ Set.Ici 0)
    (hΦ_sub : ∀ ⦃u : ℝ⦄, u ∈ s → ∀ ⦃v : ℝ⦄, v ∈ s → u + v ∈ s → Φ (u + v) ≤ Φ u + Φ v)
    (hΦ_conc : ConcaveOn ℝ s Φ) :
    ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → x ≤ y →
      Φ y - Φ x ≤ Φ (y - x) ∧ Φ (y - x) ≤ 2 * Φ (y / 2) - Φ x := by
  intro x hx y hy hxy
  refine ⟨prp_88_sub_ineq hs_conv hs0 hs_nn hΦ_sub hx hy hxy, ?_⟩
  have hyx_mem : y - x ∈ s := sub_mem_of_convex_of_zero_mem hs_conv hs0 hs_nn hx hy hxy
  have hconc_fn := hΦ_conc.2
  have hconc := hconc_fn hyx_mem hx (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hmid : (1 / 2 : ℝ) * (y - x) + (1 / 2 : ℝ) * x = y / 2 := by ring
  rw [hmid] at hconc
  linarith

/-- Second assertion of Proposition `88`: under the subadditivity hypothesis (concavity is not
needed for this part), `-Φ` is `Φ`-monotone on `s`. -/
theorem neg_isPhiMonotoneOn {s : Set ℝ} {Φ : ℝ → ℝ}
    (hs_conv : Convex ℝ s) (hs0 : (0 : ℝ) ∈ s) (hs_nn : s ⊆ Set.Ici 0)
    (hΦ_sub : ∀ ⦃u : ℝ⦄, u ∈ s → ∀ ⦃v : ℝ⦄, v ∈ s → u + v ∈ s → Φ (u + v) ≤ Φ u + Φ v) :
    Function.IsPhiMonotoneOn Φ s (-Φ) := by
  rw [Function.isPhiMonotoneOn_iff]
  intro x hx y hy hxy
  have h := prp_88_sub_ineq hs_conv hs0 hs_nn hΦ_sub hx hy hxy.le
  simp only [Pi.neg_apply]
  linarith

/-- For `p ∈ [0, 1]`, `u ↦ u ^ p` is subadditive on `Set.Ici 0`. -/
theorem rpow_subadditiveOn {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∀ ⦃u : ℝ⦄, u ∈ Set.Ici (0 : ℝ) → ∀ ⦃v : ℝ⦄, v ∈ Set.Ici (0 : ℝ) →
      u + v ∈ Set.Ici (0 : ℝ) → (u + v) ^ p ≤ u ^ p + v ^ p :=
  fun _ hu _ hv _ ↦ Real.rpow_add_le_add_rpow hu hv hp.1 hp.2

/-- Repaired Corollary `903` (`(980)`): for `0 ≤ x ≤ y` and `p ∈ [0, 1]`,
`y ^ p - x ^ p ≤ (y - x) ^ p ≤ 2 ^ (1 - p) * y ^ p - x ^ p`. -/
theorem cor_903_repaired {x y p : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    y ^ p - x ^ p ≤ (y - x) ^ p ∧ (y - x) ^ p ≤ 2 ^ (1 - p) * y ^ p - x ^ p := by
  have hy : 0 ≤ y := hx.trans hxy
  have hineq := prp_88_ineq (convex_Ici (0 : ℝ)) Set.self_mem_Ici Set.Subset.rfl
    (rpow_subadditiveOn hp) (Real.concaveOn_rpow hp.1 hp.2) hx hy hxy
  have hscale : 2 * (y / 2) ^ p = (2 : ℝ) ^ (1 - p) * y ^ p := by
    rw [Real.div_rpow hy (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_sub (by norm_num : (0 : ℝ) < 2) 1 p, Real.rpow_one]
    ring
  rw [hscale] at hineq
  exact hineq

/-- Erratum 1 counterexample: the printed right-hand side `2 ^ (1 - p) * y - x ^ p` of `(980)`
(missing the exponent `^ p` on `y`) fails at `x = 0`, `y = 1 / 100`, `p = 1 / 2`. -/
theorem cor_903_printed_counterexample :
    ∃ x y p : ℝ, 0 ≤ x ∧ x ≤ y ∧ p ∈ Set.Icc (0 : ℝ) 1 ∧
      ¬ ((y - x) ^ p ≤ 2 ^ (1 - p) * y - x ^ p) := by
  refine ⟨0, 1 / 100, 1 / 2, le_rfl, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [sub_zero, Real.zero_rpow (by norm_num), sub_zero]
  have h10 : ((1 / 100 : ℝ)) ^ (1 / 2 : ℝ) = 1 / 10 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have h2 : (2 : ℝ) ^ (1 - (1 / 2 : ℝ)) = Real.sqrt 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hsqrt2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [h10, h2]
  linarith

end SubadditiveConcaveModuli

/-! ### Theorem `777` and Corollary `2233`: monotone majorant approximation -/

section MonotoneApproximation

/-- Theorem `777` (forward direction): if `Φ` is subadditive on a convex set `I ⊆ [0, ∞)` with
`0 ∈ I` and `g` is monotone on `I`, then `g - Φ` is `Φ`-monotone on `I`. -/
theorem thm_777_forward {I : Set ℝ} {Φ g : ℝ → ℝ}
    (hI_conv : Convex ℝ I) (hI0 : (0 : ℝ) ∈ I) (hI_nn : I ⊆ Set.Ici 0)
    (hΦ_sub : ∀ ⦃u : ℝ⦄, u ∈ I → ∀ ⦃v : ℝ⦄, v ∈ I → u + v ∈ I → Φ (u + v) ≤ Φ u + Φ v)
    (hg : MonotoneOn g I) :
    Function.IsPhiMonotoneOn Φ I (g - Φ) := by
  rw [Function.isPhiMonotoneOn_iff]
  intro x hx y hy hxy
  have hΦ := prp_88_sub_ineq hI_conv hI0 hI_nn hΦ_sub hx hy hxy.le
  have hgxy := hg hx hy hxy.le
  simp only [Pi.sub_apply]
  linarith

/-- Theorem `777` (converse direction, `(1122)`): if `I ⊆ [0, ∞)` is convex with `0 ∈ I`, `Φ`
is nonnegative, subadditive, and concave on `I`, and `f` is `Φ`-monotone on `I`, then there
exists a monotone majorant `g` of `f` on `I` satisfying `Φ x ≤ g x - f x ≤ 2 * Φ (x / 2)`. -/
theorem thm_777_converse {I : Set ℝ} {Φ f : ℝ → ℝ}
    (hI_conv : Convex ℝ I) (hI0 : (0 : ℝ) ∈ I) (hI_nn : I ⊆ Set.Ici 0)
    (hΦ_nn : ∀ x ∈ I, 0 ≤ Φ x)
    (hΦ_sub : ∀ ⦃u : ℝ⦄, u ∈ I → ∀ ⦃v : ℝ⦄, v ∈ I → u + v ∈ I → Φ (u + v) ≤ Φ u + Φ v)
    (hΦ_conc : ConcaveOn ℝ I Φ) (hf : Function.IsPhiMonotoneOn Φ I f) :
    ∃ g : ℝ → ℝ, MonotoneOn g I ∧
      ∀ x ∈ I, f x ≤ g x ∧ Φ x ≤ g x - f x ∧ g x - f x ≤ 2 * Φ (x / 2) := by
  have hΦ0 : 0 ≤ Φ 0 := zero_le_at_zero_of_subadditiveOn hI0 hΦ_sub
  have hf_le := (isPhiMonotoneOn_iff_le hΦ0).mp hf
  have h555 : ∀ ⦃x : ℝ⦄, x ∈ I → ∀ ⦃y : ℝ⦄, y ∈ I → x ≤ y →
      f x + Φ x ≤ f y + 2 * Φ (y / 2) := fun x hx y hy hxy ↦ by
    have h1 := hf_le hx hy hxy
    have h2 := (prp_88_ineq hI_conv hI0 hI_nn hΦ_sub hΦ_conc hx hy hxy).2
    linarith
  let S : ℝ → Set ℝ := fun u ↦ (fun z ↦ f z + 2 * Φ (z / 2)) '' (I ∩ Set.Ici u)
  let g : ℝ → ℝ := fun u ↦ sInf (S u)
  have hmem : ∀ ⦃u : ℝ⦄, u ∈ I → f u + 2 * Φ (u / 2) ∈ S u :=
    fun u hu ↦ ⟨u, ⟨hu, le_rfl⟩, rfl⟩
  have hne : ∀ ⦃u : ℝ⦄, u ∈ I → (S u).Nonempty := fun u hu ↦ ⟨_, hmem hu⟩
  have hlb : ∀ ⦃u : ℝ⦄, u ∈ I → ∀ w ∈ S u, f u + Φ u ≤ w := by
    rintro u hu w ⟨z, ⟨hzI, huz⟩, rfl⟩
    exact h555 hu hzI huz
  have hbdd : ∀ ⦃u : ℝ⦄, u ∈ I → BddBelow (S u) := fun u hu ↦ ⟨f u + Φ u, hlb hu⟩
  refine ⟨g, ?_, ?_⟩
  · intro x hx y hy hxy
    refine csInf_le_csInf (hbdd hx) (hne hy) ?_
    rintro w ⟨z, ⟨hzI, hyz⟩, rfl⟩
    exact ⟨z, ⟨hzI, hxy.trans hyz⟩, rfl⟩
  · intro x hx
    have h_lo : f x + Φ x ≤ g x := le_csInf (hne hx) (hlb hx)
    have h_hi : g x ≤ f x + 2 * Φ (x / 2) := csInf_le (hbdd hx) (hmem hx)
    have h_maj : f x ≤ g x := by linarith [hΦ_nn x hx]
    exact ⟨h_maj, by linarith, by linarith⟩

/-- Bridge variant of `thm_777_converse` when `Φ` is nonnegative, subadditive, and concave on a
superset `s ⊇ I` (such as `[0, ℓ(I)]` when `I = [0, ℓ(I))`). -/
theorem thm_777_converse_of_subset {I s : Set ℝ} {Φ f : ℝ → ℝ}
    (hIs : I ⊆ s) (hI_conv : Convex ℝ I) (hI0 : (0 : ℝ) ∈ I) (hI_nn : I ⊆ Set.Ici 0)
    (hΦ_nn : ∀ x ∈ s, 0 ≤ Φ x)
    (hΦ_sub : ∀ ⦃u : ℝ⦄, u ∈ s → ∀ ⦃v : ℝ⦄, v ∈ s → u + v ∈ s → Φ (u + v) ≤ Φ u + Φ v)
    (hΦ_conc : ConcaveOn ℝ s Φ) (hf : Function.IsPhiMonotoneOn Φ I f) :
    ∃ g : ℝ → ℝ, MonotoneOn g I ∧
      ∀ x ∈ I, f x ≤ g x ∧ Φ x ≤ g x - f x ∧ g x - f x ≤ 2 * Φ (x / 2) :=
  thm_777_converse hI_conv hI0 hI_nn (fun x hx ↦ hΦ_nn x (hIs hx))
    (fun _ hu _ hv huv ↦ hΦ_sub (hIs hu) (hIs hv) (hIs huv))
    (hΦ_conc.subset hIs hI_conv) hf

/-- Specialization of `thm_777_converse_of_subset` to a closed interval `I = Set.Icc 0 b` inside
`Set.Icc 0 L`. -/
theorem thm_777_converse_Icc {b L : ℝ} {Φ f : ℝ → ℝ} (hb : 0 ≤ b) (hbL : b ≤ L)
    (hΦ_nn : ∀ x ∈ Set.Icc 0 L, 0 ≤ Φ x)
    (hΦ_sub : ∀ ⦃u : ℝ⦄, u ∈ Set.Icc 0 L → ∀ ⦃v : ℝ⦄, v ∈ Set.Icc 0 L →
      u + v ∈ Set.Icc 0 L → Φ (u + v) ≤ Φ u + Φ v)
    (hΦ_conc : ConcaveOn ℝ (Set.Icc 0 L) Φ)
    (hf : Function.IsPhiMonotoneOn Φ (Set.Icc 0 b) f) :
    ∃ g : ℝ → ℝ, MonotoneOn g (Set.Icc 0 b) ∧
      ∀ x ∈ Set.Icc 0 b, f x ≤ g x ∧ Φ x ≤ g x - f x ∧ g x - f x ≤ 2 * Φ (x / 2) :=
  thm_777_converse_of_subset (Set.Icc_subset_Icc_right hbL) (convex_Icc 0 b)
    (Set.left_mem_Icc.mpr hb) Set.Icc_subset_Ici_self hΦ_nn hΦ_sub hΦ_conc hf

/-- Corollary `2233` (stated using `Function.IsPhiMonotoneOn`): for `p ∈ (0, 1)` and any `c : ℝ`,
if `f` is `(t ↦ c * t ^ p)`-monotone on a convex set `I ⊆ [0, ∞)` with `0 ∈ I`, then `f` admits
a monotone majorant `g` with `c * x ^ p ≤ g x - f x ≤ (2 ^ (1 - p) * c) * x ^ p` on `I`. -/
theorem cor_2233_of_isPhiMonotoneOn {I : Set ℝ} {f : ℝ → ℝ} {p c : ℝ}
    (hI_conv : Convex ℝ I) (hI0 : (0 : ℝ) ∈ I) (hI_nn : I ⊆ Set.Ici 0)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hf : Function.IsPhiMonotoneOn (fun t : ℝ ↦ c * t ^ p) I f) :
    ∃ g : ℝ → ℝ, MonotoneOn g I ∧
      ∀ x ∈ I, f x ≤ g x ∧ c * x ^ p ≤ g x - f x ∧ g x - f x ≤ (2 ^ (1 - p) * c) * x ^ p := by
  rcases le_or_gt 0 c with hc | hc
  · let Φ : ℝ → ℝ := fun u ↦ c * u ^ p
    have hΦ_nn : ∀ x ∈ I, 0 ≤ Φ x :=
      fun x hx ↦ mul_nonneg hc (Real.rpow_nonneg (hI_nn hx) p)
    have hΦ_sub : ∀ ⦃u : ℝ⦄, u ∈ I → ∀ ⦃v : ℝ⦄, v ∈ I → u + v ∈ I →
        Φ (u + v) ≤ Φ u + Φ v := fun u hu v hv _ ↦ by
      dsimp only [Φ]
      have hpow := Real.rpow_add_le_add_rpow (hI_nn hu) (hI_nn hv) hp.1.le hp.2.le
      nlinarith
    have hΦ_conc : ConcaveOn ℝ I Φ :=
      ((Real.concaveOn_rpow hp.1.le hp.2.le).smul hc).subset hI_nn hI_conv
    obtain ⟨g, hg_mono, hg_bound⟩ :=
      thm_777_converse hI_conv hI0 hI_nn hΦ_nn hΦ_sub hΦ_conc hf
    refine ⟨g, hg_mono, fun x hx ↦ ?_⟩
    obtain ⟨hmaj, hlo, hhi⟩ := hg_bound x hx
    have hscale : 2 * Φ (x / 2) = (2 ^ (1 - p) * c) * x ^ p := by
      dsimp only [Φ]
      rw [Real.div_rpow (hI_nn hx) (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_sub (by norm_num : (0 : ℝ) < 2) 1 p, Real.rpow_one]
      ring
    rw [hscale] at hhi
    exact ⟨hmaj, hlo, hhi⟩
  · by_cases hy_pos : ∃ y ∈ I, 0 < y
    · exfalso
      obtain ⟨y, hyI, hy0⟩ := hy_pos
      have hcy : 0 < (-c) * y ^ p := mul_pos (neg_pos.mpr hc) (Real.rpow_pos_of_pos hy0 p)
      obtain ⟨n, hn, hng⟩ :=
        exists_nat_pos_rpow_gt (sub_pos.mpr hp.2) ((f y - f 0) / ((-c) * y ^ p))
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hgrid := isPhiMonotoneOn_uniform_step hI_conv hf hI0 hyI hy0 hn
      rw [sub_zero] at hgrid
      have hnp_pos : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos hn_pos p
      have hpow_split : (n : ℝ) = (n : ℝ) ^ p * (n : ℝ) ^ (1 - p) := by
        have h1 := (Real.rpow_add hn_pos p (1 - p)).symm
        rw [show p + (1 - p) = 1 by ring, Real.rpow_one] at h1
        exact h1.symm
      have hdiv : (n : ℝ) / (n : ℝ) ^ p = (n : ℝ) ^ (1 - p) := by
        rw [div_eq_iff hnp_pos.ne', mul_comm]
        exact hpow_split
      have hterm : (n : ℝ) * (c * (y / (n : ℝ)) ^ p) = c * y ^ p * (n : ℝ) ^ (1 - p) := by
        rw [Real.div_rpow hy0.le hn_pos.le]
        calc
          (n : ℝ) * (c * (y ^ p / (n : ℝ) ^ p)) = c * y ^ p * ((n : ℝ) / (n : ℝ) ^ p) := by ring
          _ = c * y ^ p * (n : ℝ) ^ (1 - p) := by rw [hdiv]
      have hlarge : f y - f 0 < (-c) * y ^ p * (n : ℝ) ^ (1 - p) := by
        have hmul := (div_lt_iff₀ hcy).mp hng
        linarith
      linarith
    · push Not at hy_pos
      refine ⟨f, fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
      · have hx0 : x = 0 := le_antisymm (hy_pos x hx) (hI_nn hx)
        have hy0 : y = 0 := le_antisymm (hy_pos y hy) (hI_nn hy)
        subst hx0 hy0
        exact le_rfl
      · have hx0 : x = 0 := le_antisymm (hy_pos x hx) (hI_nn hx)
        subst hx0
        rw [Real.zero_rpow hp.1.ne', mul_zero, mul_zero, sub_self]
        exact ⟨le_rfl, le_rfl, le_rfl⟩

/-- Corollary `2233` (`(Ebass)`): if `I ⊆ [0, ∞)` is convex with `0 ∈ I`, `p ∈ (0, 1)`, and
`f x ≤ f y + c * (y - x) ^ p` for all `x, y ∈ I` with `x ≤ y`, then there exists a monotone
majorant `g` of `f` on `I` satisfying `c * x ^ p ≤ g x - f x ≤ (2 ^ (1 - p) * c) * x ^ p`. -/
theorem cor_2233 {I : Set ℝ} {f : ℝ → ℝ} {p c : ℝ}
    (hI_conv : Convex ℝ I) (hI0 : (0 : ℝ) ∈ I) (hI_nn : I ⊆ Set.Ici 0)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hf : ∀ ⦃x : ℝ⦄, x ∈ I → ∀ ⦃y : ℝ⦄, y ∈ I → x ≤ y → f x ≤ f y + c * (y - x) ^ p) :
    ∃ g : ℝ → ℝ, MonotoneOn g I ∧
      ∀ x ∈ I, f x ≤ g x ∧ c * x ^ p ≤ g x - f x ∧ g x - f x ≤ (2 ^ (1 - p) * c) * x ^ p :=
  cor_2233_of_isPhiMonotoneOn hI_conv hI0 hI_nn hp
    ((Function.isPhiMonotoneOn_iff _ _ _).mpr fun _ hx _ hy hxy ↦ hf hx hy hxy.le)

/-- Section 1 unit-coefficient specialization of Corollary `2233`: for `p ∈ (0, 1)` and
`f x ≤ f y + (y - x) ^ p` on `I`, there exists a monotone `g` on `I` with
`f x + x ^ p ≤ g x ≤ f x + 2 ^ (1 - p) * x ^ p`. -/
theorem cor_2233_unit {I : Set ℝ} {f : ℝ → ℝ} {p : ℝ}
    (hI_conv : Convex ℝ I) (hI0 : (0 : ℝ) ∈ I) (hI_nn : I ⊆ Set.Ici 0)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hf : Function.IsPhiMonotoneOn (fun t : ℝ ↦ t ^ p) I f) :
    ∃ g : ℝ → ℝ, MonotoneOn g I ∧
      ∀ x ∈ I, f x + x ^ p ≤ g x ∧ g x ≤ f x + 2 ^ (1 - p) * x ^ p := by
  obtain ⟨g, hg_mono, hg_bound⟩ :=
    cor_2233_of_isPhiMonotoneOn hI_conv hI0 hI_nn hp (c := 1)
      ((Function.isPhiMonotoneOn_iff _ _ _).mpr fun x hx y hy hxy ↦ by
        simpa only [one_mul] using (Function.isPhiMonotoneOn_iff _ _ _).mp hf hx hy hxy)
  refine ⟨g, hg_mono, fun x hx ↦ ?_⟩
  obtain ⟨_, hlo, hhi⟩ := hg_bound x hx
  rw [one_mul] at hlo
  rw [mul_one] at hhi
  exact ⟨by linarith, by linarith⟩

end MonotoneApproximation

/-! ### Intended-domain non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness for `thm_777_converse` on `I = Set.Icc 0 1`, `Φ u = u ^ (1 / 2 : ℝ)`,
and `f x = -(x ^ (1 / 2 : ℝ))`. -/
theorem nonvacuity_thm_777_witness :
    let I : Set ℝ := Set.Icc 0 1
    let Φ : ℝ → ℝ := fun u ↦ u ^ (1 / 2 : ℝ)
    let f : ℝ → ℝ := fun x ↦ -(x ^ (1 / 2 : ℝ))
    Convex ℝ I ∧ (0 : ℝ) ∈ I ∧ I ⊆ Set.Ici 0 ∧ (∀ x ∈ I, 0 ≤ Φ x) ∧
      (∀ ⦃u : ℝ⦄, u ∈ I → ∀ ⦃v : ℝ⦄, v ∈ I → u + v ∈ I → Φ (u + v) ≤ Φ u + Φ v) ∧
      ConcaveOn ℝ I Φ ∧ Function.IsPhiMonotoneOn Φ I f := by
  refine ⟨convex_Icc 0 1, ⟨le_rfl, zero_le_one⟩, Set.Icc_subset_Ici_self,
    fun x hx ↦ Real.rpow_nonneg hx.1 _,
    fun u hu v hv _ ↦ Real.rpow_add_le_add_rpow hu.1 hv.1 (by norm_num) (by norm_num),
    (Real.concaveOn_rpow (by norm_num) (by norm_num)).subset Set.Icc_subset_Ici_self
      (convex_Icc 0 1), ?_⟩
  exact neg_isPhiMonotoneOn (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ Set.Icc_subset_Ici_self
    (fun u hu v hv _ ↦ Real.rpow_add_le_add_rpow hu.1 hv.1 (by norm_num) (by norm_num))

/-- Non-vacuity witness for `cor_2233` on `I = Set.Icc 0 1`, `p = 1 / 2`, `c = 1`, and
`f x = -(x ^ (1 / 2 : ℝ))`. -/
theorem nonvacuity_cor_2233_witness :
    let I : Set ℝ := Set.Icc 0 1
    let p : ℝ := 1 / 2
    let c : ℝ := 1
    let f : ℝ → ℝ := fun x ↦ -(x ^ (1 / 2 : ℝ))
    Convex ℝ I ∧ (0 : ℝ) ∈ I ∧ I ⊆ Set.Ici 0 ∧ p ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ ⦃x : ℝ⦄, x ∈ I → ∀ ⦃y : ℝ⦄, y ∈ I → x ≤ y → f x ≤ f y + c * (y - x) ^ p) := by
  refine ⟨convex_Icc 0 1, ⟨le_rfl, zero_le_one⟩, Set.Icc_subset_Ici_self,
    ⟨by norm_num, by norm_num⟩, fun x hx y hy hxy ↦ ?_⟩
  have h := (cor_903_repaired (p := 1 / 2) hx.1 hxy ⟨by norm_num, by norm_num⟩).1
  dsimp only
  linarith

/-- The witness `f x = -(x ^ (1 / 2 : ℝ))` is genuinely non-monotone on `Set.Icc 0 1`. -/
theorem not_monotoneOn_neg_sqrt_witness :
    ¬ MonotoneOn (fun x : ℝ ↦ -(x ^ (1 / 2 : ℝ))) (Set.Icc 0 1) := by
  intro hmono
  have h01 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  dsimp only at h01
  rw [Real.zero_rpow (by norm_num), Real.one_rpow] at h01
  norm_num at h01

end NonVacuityWitnesses

end Papers.arxiv_2306_03113
