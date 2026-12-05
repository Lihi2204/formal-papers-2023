module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denys Slobodianiuk, "The set of limits of
   Riemann integral sums of a multifunction and Banach space geometry", arXiv:2308.03178,
   https://arxiv.org/abs/2308.03178. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03178.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Pairing

/-!
# Kadets--Kadets Counterexample in $\ell^1$ (`ℓ¹ ∉ CONV`, `ℓ¹ ∉ MULTICONV`)

Formalization of the $\ell^1$ counterexample referenced in Section 3 of Slobodianiuk
(`arXiv:2308.03178`): using levels `128 ^ (m + 1)` and disjoint tag points
`lpOneTag m j = (3 ^ (m + 1) * j + 1) / (3 ^ (m + 1) * 128 ^ (m + 1))`, we define a bounded
function `lpOneCounterexample : ℝ → lp (fun _ : ℕ ↦ ℝ) 1` (`‖f t‖ ≤ 3`) whose limit set
contains `lp.single 1 0 1` and `lp.single 1 1 1` but omits their midpoint
`(1 / 2) • lp.single 1 0 1 + (1 / 2) • lp.single 1 1 1` (by at least `475 / 16256 > 1 / 48`).
Hence `ℓ¹ ∉ CONV` and `ℓ¹ ∉ MULTICONV`.

## Main declarations

- `Papers.arxiv_2308_03178.lpOneTag`, `Papers.arxiv_2308_03178.lpOneCoord`,
  `Papers.arxiv_2308_03178.lpOneBase`, `Papers.arxiv_2308_03178.lpOneCounterexample`,
  `Papers.arxiv_2308_03178.norm_lpOneCounterexample_le`.
- `Papers.arxiv_2308_03178.single_zero_mem_limitSet_lpOneCounterexample`,
  `Papers.arxiv_2308_03178.single_one_mem_limitSet_lpOneCounterexample`,
  `Papers.arxiv_2308_03178.midpoint_notMem_limitSet_lpOneCounterexample`.
- `Papers.arxiv_2308_03178.not_convex_limitSet_lpOneCounterexample`,
  `Papers.arxiv_2308_03178.exists_bounded_not_convex_limitSet_lpOne`,
  `Papers.arxiv_2308_03178.exists_bounded_not_minkowskiConvex_multiLimitSet_lpOne`.
-/

public section

noncomputable section

open Filter Finset PaperLib
open scoped BigOperators Pointwise Topology ENNReal

namespace Papers.arxiv_2308_03178

private abbrev LpOne := lp (fun _ : ℕ ↦ ℝ) 1

/-! ### Level tags, coordinates, and the counterexample function -/

section CounterexampleDef

/-- Tag point `t_{m, j} = (3^(m+1) * j + 1) / (3^(m+1) * 128^(m+1))` at level `m` and index
`j : Fin (128 ^ (m + 1))`. -/
def lpOneTag (m : ℕ) (j : Fin (128 ^ (m + 1))) : ℝ :=
  ((3 ^ (m + 1) * j.1 + 1 : ℕ) : ℝ) / ((3 ^ (m + 1) * 128 ^ (m + 1) : ℕ) : ℝ)

/-- Definitional expansion of `lpOneTag`. -/
theorem lpOneTag_def :
    lpOneTag = fun m (j : Fin (128 ^ (m + 1))) ↦
      ((3 ^ (m + 1) * j.1 + 1 : ℕ) : ℝ) / ((3 ^ (m + 1) * 128 ^ (m + 1) : ℕ) : ℝ) := by
  funext m j; rw [lpOneTag]

/-- Evaluation of `lpOneTag`. -/
@[simp]
theorem lpOneTag_apply (m : ℕ) (j : Fin (128 ^ (m + 1))) :
    lpOneTag m j =
      ((3 ^ (m + 1) * j.1 + 1 : ℕ) : ℝ) / ((3 ^ (m + 1) * 128 ^ (m + 1) : ℕ) : ℝ) := by
  rw [lpOneTag]

/-- Strict lower bound `(j / 128^(m+1)) < lpOneTag m j`. -/
theorem div_lt_lpOneTag (m : ℕ) (j : Fin (128 ^ (m + 1))) :
    (j.1 : ℝ) / ((128 ^ (m + 1) : ℕ) : ℝ) < lpOneTag m j := by
  rw [lpOneTag_apply, div_lt_div_iff₀ (by positivity) (by positivity)]; push_cast
  have : (0 : ℝ) < (128 : ℝ) ^ (m + 1) := by positivity
  nlinarith

/-- Strict upper bound `lpOneTag m j < (j + 1) / 128^(m+1)`. -/
theorem lpOneTag_lt_div_succ (m : ℕ) (j : Fin (128 ^ (m + 1))) :
    lpOneTag m j < ((j.1 + 1 : ℕ) : ℝ) / ((128 ^ (m + 1) : ℕ) : ℝ) := by
  rw [lpOneTag_apply, div_lt_div_iff₀ (by positivity) (by positivity)]; push_cast
  have h3 : (3 : ℝ) ^ (m + 1) ≥ 3 := by exact_mod_cast le_self_pow₀ (by decide) (by omega)
  have : (0 : ℝ) < (128 : ℝ) ^ (m + 1) := by positivity
  nlinarith

/-- Every tag point `lpOneTag m j` lies in `(0, 1)`. -/
theorem lpOneTag_mem_Ioo (m : ℕ) (j : Fin (128 ^ (m + 1))) :
    lpOneTag m j ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨lt_of_le_of_lt (by positivity) (div_lt_lpOneTag m j),
    (lpOneTag_lt_div_succ m j).trans_le
      ((div_le_one (by positivity)).2 (by exact_mod_cast j.isLt))⟩

private lemma level_eq_of_tag_eq_aux {m₁ m₂ : ℕ} {j₁ : Fin (128 ^ (m₁ + 1))}
    {j₂ : Fin (128 ^ (m₂ + 1))} (hle : m₁ ≤ m₂)
    (heq : lpOneTag m₁ j₁ = lpOneTag m₂ j₂) : m₁ = m₂ := by
  by_contra hne; have hlt : m₁ < m₂ := lt_of_le_of_ne hle hne
  rw [lpOneTag_apply, lpOneTag_apply, div_eq_div_iff (by positivity) (by positivity)] at heq
  have hnat : (3 ^ (m₁ + 1) * j₁.1 + 1) * (3 ^ (m₂ + 1) * 128 ^ (m₂ + 1)) =
      (3 ^ (m₂ + 1) * j₂.1 + 1) * (3 ^ (m₁ + 1) * 128 ^ (m₁ + 1)) := by exact_mod_cast heq
  rw [show 3 ^ (m₂ + 1) = 3 ^ (m₁ + 1) * 3 ^ (m₂ - m₁) by rw [← pow_add]; congr 1; omega] at hnat
  have hcancel : (3 ^ (m₁ + 1) * j₁.1 + 1) * (3 ^ (m₂ - m₁) * 128 ^ (m₂ + 1)) =
      (3 ^ (m₁ + 1) * 3 ^ (m₂ - m₁) * j₂.1 + 1) * 128 ^ (m₁ + 1) :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ (m₁ + 1)) (by linarith [hnat])
  have hdvd3 : 3 ∣ (3 ^ (m₁ + 1) * 3 ^ (m₂ - m₁) * j₂.1 + 1) * 128 ^ (m₁ + 1) :=
    hcancel ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _) _
  have h1 : 3 ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero m₁)) _) _)).1
    (((by decide : Nat.Coprime 3 128).pow_right (m₁ + 1)).dvd_of_dvd_mul_right hdvd3)
  omega

/-- Equality of tag points forces equality of their levels. -/
theorem lpOneTag_inj_level {m₁ m₂ : ℕ} {j₁ : Fin (128 ^ (m₁ + 1))}
    {j₂ : Fin (128 ^ (m₂ + 1))} (heq : lpOneTag m₁ j₁ = lpOneTag m₂ j₂) : m₁ = m₂ :=
  (le_total m₁ m₂).elim (fun h ↦ level_eq_of_tag_eq_aux h heq)
    fun h ↦ (level_eq_of_tag_eq_aux h heq.symm).symm

/-- Equality of tag points forces equality of their index values. -/
theorem lpOneTag_inj_val {m₁ m₂ : ℕ} {j₁ : Fin (128 ^ (m₁ + 1))}
    {j₂ : Fin (128 ^ (m₂ + 1))} (heq : lpOneTag m₁ j₁ = lpOneTag m₂ j₂) : j₁.1 = j₂.1 := by
  obtain rfl : m₁ = m₂ := lpOneTag_inj_level heq; rw [lpOneTag_apply, lpOneTag_apply] at heq
  have hnat : 3 ^ (m₁ + 1) * j₁.1 + 1 = 3 ^ (m₁ + 1) * j₂.1 + 1 := by
    exact_mod_cast (div_left_inj₀ (by positivity :
      ((3 ^ (m₁ + 1) * 128 ^ (m₁ + 1) : ℕ) : ℝ) ≠ 0)).1 heq
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ (m₁ + 1)) (by omega)

/-- Injectivity of the tag assignment `(m, j) ↦ lpOneTag m j`. -/
theorem lpOneTag_injective :
    Function.Injective (fun p : (m : ℕ) × Fin (128 ^ (m + 1)) ↦ lpOneTag p.1 p.2) := by
  rintro ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ heq; dsimp only at heq
  obtain rfl : m₁ = m₂ := lpOneTag_inj_level heq
  obtain rfl : j₁ = j₂ := Fin.ext (lpOneTag_inj_val heq); rfl

/-- Coordinate index `lpOneCoord m j = Nat.pair m j + 2`, always at least `2` and injective
in `(m, j)`. -/
def lpOneCoord (m : ℕ) (j : Fin (128 ^ (m + 1))) : ℕ := Nat.pair m j.1 + 2

/-- Definitional expansion of `lpOneCoord`. -/
theorem lpOneCoord_def :
    lpOneCoord = fun m (j : Fin (128 ^ (m + 1))) ↦ Nat.pair m j.1 + 2 := by
  funext m j; rw [lpOneCoord]

/-- Evaluation of `lpOneCoord`. -/
@[simp]
theorem lpOneCoord_apply (m : ℕ) (j : Fin (128 ^ (m + 1))) :
    lpOneCoord m j = Nat.pair m j.1 + 2 := by rw [lpOneCoord_def]

/-- Every coordinate `lpOneCoord m j` is at least `2` (disjoint from `0` and `1`). -/
theorem two_le_lpOneCoord (m : ℕ) (j : Fin (128 ^ (m + 1))) : 2 ≤ lpOneCoord m j := by
  rw [lpOneCoord_apply]; omega

private lemma lpOneCoord_inj_pair {m₁ m₂ : ℕ} {j₁ : Fin (128 ^ (m₁ + 1))}
    {j₂ : Fin (128 ^ (m₂ + 1))} (heq : lpOneCoord m₁ j₁ = lpOneCoord m₂ j₂) :
    m₁ = m₂ ∧ j₁.1 = j₂.1 := by
  rw [lpOneCoord_apply, lpOneCoord_apply] at heq
  have hunp := congrArg Nat.unpair (by omega : Nat.pair m₁ j₁.1 = Nat.pair m₂ j₂.1)
  simpa [Nat.unpair_pair, Prod.ext_iff] using hunp

/-- Injectivity of `(m, j) ↦ lpOneCoord m j`. -/
theorem lpOneCoord_injective :
    Function.Injective (fun p : (m : ℕ) × Fin (128 ^ (m + 1)) ↦ lpOneCoord p.1 p.2) := by
  rintro ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ heq; dsimp only at heq
  obtain ⟨rfl, hj⟩ := lpOneCoord_inj_pair heq; obtain rfl : j₁ = j₂ := Fin.ext hj; rfl

/-- Base unit vector at level `m`: `e₀ = lp.single 1 0 1` for even `m` and `e₁ = lp.single 1 1 1`
for odd `m`. -/
def lpOneBase (m : ℕ) : lp (fun _ : ℕ ↦ ℝ) 1 :=
  if Even m then lp.single 1 0 (1 : ℝ) else lp.single 1 1 (1 : ℝ)

/-- Definitional expansion of `lpOneBase`. -/
theorem lpOneBase_def :
    lpOneBase = fun m ↦ if Even m then lp.single 1 0 (1 : ℝ) else lp.single 1 1 (1 : ℝ) := by
  funext m; rw [lpOneBase]

/-- Evaluation of `lpOneBase`. -/
@[simp]
theorem lpOneBase_apply (m : ℕ) :
    lpOneBase m = if Even m then lp.single 1 0 (1 : ℝ) else lp.single 1 1 (1 : ℝ) := by
  rw [lpOneBase_def]

/-- Every base vector `lpOneBase m` has norm `1`. -/
theorem norm_lpOneBase (m : ℕ) : ‖lpOneBase m‖ = 1 := by
  rw [lpOneBase_apply]; split_ifs <;> simp [lp.norm_single]

private def lpOneTerm (m : ℕ) (j : Fin (128 ^ (m + 1))) : LpOne :=
  lpOneBase m + (lp.single 1 (lpOneCoord m j) (1 : ℝ) -
    ((128 ^ (m + 1) : ℕ) : ℝ)⁻¹ •
      ∑ s : Fin (128 ^ (m + 1)), lp.single 1 (lpOneCoord m s) (1 : ℝ))
private lemma lpOneTerm_eq_of_eq {m₁ m₂ : ℕ} {j₁ : Fin (128 ^ (m₁ + 1))}
    {j₂ : Fin (128 ^ (m₂ + 1))} (hm : m₁ = m₂) (hj : j₁.1 = j₂.1) :
    lpOneTerm m₁ j₁ = lpOneTerm m₂ j₂ := by
  subst hm; obtain rfl : j₁ = j₂ := Fin.ext hj; rfl

/-- The Kadets--Kadets counterexample function `lpOneCounterexample : ℝ → ℓ¹`, taking each tag
point `t_{m, j}` to `eBase m + e_{coord(m, j)} - (128^(m+1))⁻¹ ∑_s e_{coord(m, s)}` and `0`
elsewhere. -/
def lpOneCounterexample (t : ℝ) : lp (fun _ : ℕ ↦ ℝ) 1 := by
  classical
  exact if h : ∃ m : ℕ, ∃ j : Fin (128 ^ (m + 1)), t = lpOneTag m j then
    lpOneTerm h.choose h.choose_spec.choose
  else 0

/-- Explicit value of `lpOneCounterexample` at a tag point `lpOneTag m j`. -/
theorem lpOneCounterexample_tag (m : ℕ) (j : Fin (128 ^ (m + 1))) :
    lpOneCounterexample (lpOneTag m j) =
      lpOneBase m + (lp.single 1 (lpOneCoord m j) (1 : ℝ) -
        ((128 ^ (m + 1) : ℕ) : ℝ)⁻¹ •
          ∑ s : Fin (128 ^ (m + 1)), lp.single 1 (lpOneCoord m s) (1 : ℝ)) := by
  classical rw [lpOneCounterexample]; split_ifs with h
  · have heq := h.choose_spec.choose_spec.symm
    exact lpOneTerm_eq_of_eq (lpOneTag_inj_level heq) (lpOneTag_inj_val heq)
  · exact False.elim (h ⟨m, j, rfl⟩)

/-- `lpOneCounterexample` vanishes away from the tag points `lpOneTag m j`. -/
theorem lpOneCounterexample_eq_zero_of_not_mem {t : ℝ}
    (ht : ∀ (m : ℕ) (j : Fin (128 ^ (m + 1))), t ≠ lpOneTag m j) :
    lpOneCounterexample t = 0 := by
  classical rw [lpOneCounterexample]; split_ifs with h
  · obtain ⟨m, j, heq⟩ := h; exact False.elim (ht m j heq)
  · rfl

/-- `lpOneCounterexample` is uniformly bounded by `3` on `ℝ`. -/
theorem norm_lpOneCounterexample_le (t : ℝ) : ‖lpOneCounterexample t‖ ≤ 3 := by
  by_cases h : ∃ m : ℕ, ∃ j : Fin (128 ^ (m + 1)), t = lpOneTag m j
  · obtain ⟨m, j, rfl⟩ := h; rw [lpOneCounterexample_tag]
    let sng : LpOne := lp.single (E := fun _ : ℕ ↦ ℝ) 1 (lpOneCoord m j) (1 : ℝ)
    let avg : LpOne := ((128 ^ (m + 1) : ℕ) : ℝ)⁻¹ •
      ∑ s : Fin (128 ^ (m + 1)), lp.single (E := fun _ : ℕ ↦ ℝ) 1 (lpOneCoord m s) (1 : ℝ)
    have hunit (k : ℕ) : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 k (1 : ℝ)‖ = 1 := by
      rw [lp.norm_single zero_lt_one, norm_one]
    have havg : ‖avg‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ ((128 ^ (m + 1) : ℕ) : ℝ)⁻¹ * ∑ s : Fin (128 ^ (m + 1)),
              ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 (lpOneCoord m s) (1 : ℝ)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = 1 := by simp_rw [hunit]; simp
    linarith [norm_add_le (lpOneBase m) (sng - avg), norm_sub_le sng avg, norm_lpOneBase m,
      hunit (lpOneCoord m j)]
  · push Not at h; rw [lpOneCounterexample_eq_zero_of_not_mem h]; simp

/-- Summing `lpOneCounterexample` over all level-`m` tags yields `128^(m+1) • lpOneBase m`. -/
theorem sum_lpOneCounterexample_tag (m : ℕ) :
    ∑ j : Fin (128 ^ (m + 1)), lpOneCounterexample (lpOneTag m j) =
      ((128 ^ (m + 1) : ℕ) : ℝ) • lpOneBase m := by
  simp_rw [lpOneCounterexample_tag, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul, sub_self, add_zero]

end CounterexampleDef

/-! ### Attaining `e₀` and `e₁` in `RiemannSum.limitSet` -/

section EndpointsInLimitSet

private def levelPartition (m : ℕ) : RiemannSum.TaggedPartition where
  size := 128 ^ (m + 1)
  size_pos := by positivity
  pts k := (k.1 : ℝ) / ((128 ^ (m + 1) : ℕ) : ℝ)
  pts_zero := by simp
  pts_last := by simp only [Fin.val_last]; exact div_self (by positivity)
  strictMono _ _ hk := div_lt_div_of_pos_right (Nat.cast_lt.2 hk) (by positivity)
  tag j := lpOneTag m j
  tag_mem j := ⟨(div_lt_lpOneTag m j).le, (lpOneTag_lt_div_succ m j).le⟩

private lemma levelPartition_sub (m : ℕ) (j : Fin (128 ^ (m + 1))) :
    (levelPartition m).pts j.succ - (levelPartition m).pts j.castSucc =
      ((128 ^ (m + 1) : ℕ) : ℝ)⁻¹ := by
  change ((j.1 + 1 : ℕ) : ℝ) / ((128 ^ (m + 1) : ℕ) : ℝ) -
      (j.1 : ℝ) / ((128 ^ (m + 1) : ℕ) : ℝ) = ((128 ^ (m + 1) : ℕ) : ℝ)⁻¹
  push_cast; rw [← sub_div, add_sub_cancel_left, one_div]

private lemma eval_levelPartition (m : ℕ) :
    RiemannSum.eval lpOneCounterexample (levelPartition m) = lpOneBase m := by
  rw [RiemannSum.eval_def]
  change ∑ j : Fin (128 ^ (m + 1)), ((levelPartition m).pts j.succ -
      (levelPartition m).pts j.castSucc) • lpOneCounterexample (lpOneTag m j) = lpOneBase m
  simp_rw [levelPartition_sub, ← Finset.smul_sum, sum_lpOneCounterexample_tag, smul_smul]
  rw [inv_mul_cancel₀ (by positivity), one_smul]

private lemma tendsto_mesh_subseq (f : ℕ → ℕ) (hf : ∀ k, k ≤ f k) :
    Tendsto (fun k ↦ (levelPartition (f k)).mesh) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (128 : ℝ)⁻¹ < 1))
    (fun k ↦ (levelPartition (f k)).mesh_pos.le) fun k ↦ ?_
  have hmesh : (levelPartition (f k)).mesh ≤ ((128 : ℝ)⁻¹) ^ (f k + 1) := by
    rw [RiemannSum.TaggedPartition.mesh_def]
    exact (Finset.sup'_le_iff _ _).2 fun j _ ↦
      (levelPartition_sub (f k) j).le.trans_eq (by push_cast; rw [inv_pow])
  exact hmesh.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num : (128 : ℝ)⁻¹ ≤ 1)
    ((hf k).trans (Nat.le_succ _)))

/-- The zeroth standard unit vector `lp.single 1 0 1` belongs to
`RiemannSum.limitSet lpOneCounterexample`. -/
theorem single_zero_mem_limitSet_lpOneCounterexample :
    lp.single 1 0 (1 : ℝ) ∈ RiemannSum.limitSet lpOneCounterexample := by
  rw [RiemannSum.mem_limitSet_iff]
  refine ⟨fun k ↦ levelPartition (2 * k), tendsto_mesh_subseq _ (fun k ↦ by omega), ?_⟩
  simp [eval_levelPartition]

/-- The first standard unit vector `lp.single 1 1 1` belongs to
`RiemannSum.limitSet lpOneCounterexample`. -/
theorem single_one_mem_limitSet_lpOneCounterexample :
    lp.single 1 1 (1 : ℝ) ∈ RiemannSum.limitSet lpOneCounterexample := by
  rw [RiemannSum.mem_limitSet_iff]
  refine ⟨fun k ↦ levelPartition (2 * k + 1), tendsto_mesh_subseq _ (fun k ↦ by omega), ?_⟩
  simp [eval_levelPartition]

end EndpointsInLimitSet

/-! ### Quantitative non-membership of the midpoint and `ℓ¹ ∉ CONV` -/

section NonConvexity

private lemma lp_add_apply (f g : LpOne) (n : ℕ) : (f + g) n = f n + g n :=
  congrFun (lp.coeFn_add f g) n
private lemma lp_sub_apply (f g : LpOne) (n : ℕ) : (f - g) n = f n - g n :=
  congrFun (lp.coeFn_sub f g) n
private lemma lp_smul_apply (c : ℝ) (f : LpOne) (n : ℕ) : (c • f) n = c * f n :=
  (congrFun (lp.coeFn_smul c f) n).trans (smul_eq_mul c (f n))
private lemma lp_zero_apply (n : ℕ) : (0 : LpOne) n = 0 := congrFun (lp.coeFn_zero _ _) n
private lemma lp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → LpOne) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by rw [lp.coeFn_sum, Finset.sum_apply]

private def lpOneMid : LpOne :=
  (1 / 2 : ℝ) • lp.single 1 0 (1 : ℝ) + (1 / 2 : ℝ) • lp.single 1 1 (1 : ℝ)
private lemma lpOneMid_apply (n : ℕ) :
    lpOneMid n = (if n = 0 then 1 / 2 else 0) + (if n = 1 then 1 / 2 else 0) := by
  rw [lpOneMid, lp_add_apply, lp_smul_apply, lp_smul_apply, lp.single_apply, lp.single_apply]
  simp [Pi.single_apply]

private lemma sum_abs_le_norm_lpOne (S : Finset ℕ) (u : LpOne) : ∑ n ∈ S, |u n| ≤ ‖u‖ := by
  have h := lp.norm_compl_sum_single (by simp : (0 : ℝ) < (1 : ENNReal).toReal) u S
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at h
  linarith [norm_nonneg (u - ∑ i ∈ S, lp.single 1 i (u i))]

private lemma single_lpOneCoord_apply (m r : ℕ) (j : Fin (128 ^ (m + 1)))
    (s : Fin (128 ^ (r + 1))) :
    lp.single (E := fun _ : ℕ ↦ ℝ) 1 (lpOneCoord m j) (1 : ℝ) (lpOneCoord r s) =
      if m = r ∧ j.1 = s.1 then 1 else 0 := by
  by_cases h : m = r ∧ j.1 = s.1
  · obtain ⟨rfl, hj⟩ := h; obtain rfl : j = s := Fin.ext hj; rw [lp.single_apply_self]; simp
  · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)]
    exact lp.single_apply_ne _ _ _ fun heq ↦ h (lpOneCoord_inj_pair heq.symm)

private lemma lpOneCounterexample_tag_base (m : ℕ) (j : Fin (128 ^ (m + 1)))
    {b : ℕ} (hb : b < 2) : lpOneCounterexample (lpOneTag m j) b = lpOneBase m b := by
  rw [lpOneCounterexample_tag, lp_add_apply, lp_sub_apply, lp_smul_apply, lp_sum_apply,
    lp.single_apply_ne _ _ _ (by have := two_le_lpOneCoord m j; omega)]
  rw [Finset.sum_eq_zero fun s _ ↦
    lp.single_apply_ne _ _ _ (by have := two_le_lpOneCoord m s; omega),
    mul_zero, sub_zero, add_zero]

private lemma lpOneCounterexample_tag_coord (m : ℕ) (j : Fin (128 ^ (m + 1)))
    (r : ℕ) (s : Fin (128 ^ (r + 1))) :
    lpOneCounterexample (lpOneTag m j) (lpOneCoord r s) =
      (if m = r ∧ j.1 = s.1 then 1 else 0) -
        (if m = r then ((128 ^ (r + 1) : ℕ) : ℝ)⁻¹ else 0) := by
  rw [lpOneCounterexample_tag, lp_add_apply, lp_sub_apply, lp_smul_apply, lp_sum_apply]
  have hge := two_le_lpOneCoord r s
  have hbase : lpOneBase m (lpOneCoord r s) = 0 := by
    rw [lpOneBase_apply]; split_ifs <;> exact lp.single_apply_ne _ _ _ (by omega)
  rw [hbase, zero_add]; simp_rw [single_lpOneCoord_apply]
  by_cases hmr : m = r
  · subst hmr; simp [Fin.val_inj]
  · simp [hmr]

private def levelIndices (P : RiemannSum.TaggedPartition) (m : ℕ) : Finset (Fin P.size) := by
  classical exact Finset.univ.filter fun i : Fin P.size ↦
    ∃ j : Fin (128 ^ (m + 1)), P.tag i = lpOneTag m j
private lemma mem_levelIndices {P : RiemannSum.TaggedPartition} {m : ℕ} {i : Fin P.size} :
    i ∈ levelIndices P m ↔ ∃ j : Fin (128 ^ (m + 1)), P.tag i = lpOneTag m j := by
  classical rw [levelIndices, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
private def tagIndices (P : RiemannSum.TaggedPartition) (m : ℕ)
    (j : Fin (128 ^ (m + 1))) : Finset (Fin P.size) := by
  classical exact Finset.univ.filter fun i : Fin P.size ↦ P.tag i = lpOneTag m j
private lemma mem_tagIndices {P : RiemannSum.TaggedPartition} {m : ℕ}
    {j : Fin (128 ^ (m + 1))} {i : Fin P.size} :
    i ∈ tagIndices P m j ↔ P.tag i = lpOneTag m j := by
  classical rw [tagIndices, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
private def alpha (P : RiemannSum.TaggedPartition) (m : ℕ) : ℝ :=
  ∑ i ∈ levelIndices P m, (P.pts i.succ - P.pts i.castSucc)
private def beta (P : RiemannSum.TaggedPartition) (m : ℕ) (j : Fin (128 ^ (m + 1))) : ℝ :=
  ∑ i ∈ tagIndices P m j, (P.pts i.succ - P.pts i.castSucc)
private lemma alpha_nonneg (P : RiemannSum.TaggedPartition) (m : ℕ) : 0 ≤ alpha P m :=
  Finset.sum_nonneg fun i _ ↦ (P.sub_pos i).le
private def levelBound (P : RiemannSum.TaggedPartition) (i : Fin P.size) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, ∃ j : Fin (128 ^ (m + 1)), P.tag i = lpOneTag m j then h.choose else 0
private def maxLevel (P : RiemannSum.TaggedPartition) : ℕ := 1 + Finset.univ.sup (levelBound P)

private lemma lt_maxLevel_of_mem_levelIndices {P : RiemannSum.TaggedPartition} {m : ℕ}
    {i : Fin P.size} (hi : i ∈ levelIndices P m) : m < maxLevel P := by
  classical obtain ⟨j, hj⟩ := mem_levelIndices.1 hi
  have hle : levelBound P i ≤ Finset.univ.sup (levelBound P) := Finset.le_sup (Finset.mem_univ i)
  have heq : levelBound P i = m := by
    rw [levelBound]; split_ifs with h
    · exact lpOneTag_inj_level (h.choose_spec.choose_spec.symm.trans hj)
    · exact False.elim (h ⟨m, j, hj⟩)
  rw [maxLevel]; omega

private lemma levelIndices_disjoint (P : RiemannSum.TaggedPartition) {m₁ m₂ : ℕ}
    (hne : m₁ ≠ m₂) : Disjoint (levelIndices P m₁) (levelIndices P m₂) :=
  Finset.disjoint_left.2 fun _ hi₁ hi₂ ↦ hne (lpOneTag_inj_level
    ((mem_levelIndices.1 hi₁).choose_spec.symm.trans (mem_levelIndices.1 hi₂).choose_spec))

private lemma tagIndices_disjoint (P : RiemannSum.TaggedPartition) (m : ℕ)
    {j₁ j₂ : Fin (128 ^ (m + 1))} (hne : j₁ ≠ j₂) :
    Disjoint (tagIndices P m j₁) (tagIndices P m j₂) :=
  Finset.disjoint_left.2 fun _ hi₁ hi₂ ↦
    hne (Fin.ext (lpOneTag_inj_val ((mem_tagIndices.1 hi₁).symm.trans (mem_tagIndices.1 hi₂))))

private lemma biUnion_tagIndices (P : RiemannSum.TaggedPartition) (m : ℕ) :
    Finset.univ.biUnion (tagIndices P m) = levelIndices P m := by
  ext i; simp [mem_tagIndices, mem_levelIndices]

private lemma sum_beta_eq_alpha (P : RiemannSum.TaggedPartition) (m : ℕ) :
    ∑ j : Fin (128 ^ (m + 1)), beta P m j = alpha P m := by
  dsimp [beta, alpha]; rw [← biUnion_tagIndices P m]
  exact (Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ tagIndices_disjoint P m hne).symm

private lemma eval_lpOne_apply (P : RiemannSum.TaggedPartition) (n : ℕ) :
    RiemannSum.eval lpOneCounterexample P n =
      ∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) * lpOneCounterexample (P.tag i) n := by
  rw [RiemannSum.eval_def, lp_sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ lp_smul_apply _ _ n

private lemma eval_lpOne_base (P : RiemannSum.TaggedPartition) {b : ℕ} (hb : b < 2) :
    RiemannSum.eval lpOneCounterexample P b =
      ∑ m ∈ Finset.range (maxLevel P), lpOneBase m b * alpha P m := by
  rw [eval_lpOne_apply]
  have hsub : ∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) *
        lpOneCounterexample (P.tag i) b =
      ∑ i ∈ (Finset.range (maxLevel P)).biUnion (levelIndices P),
        (P.pts i.succ - P.pts i.castSucc) * lpOneCounterexample (P.tag i) b := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hiU ↦ ?_).symm
    rw [lpOneCounterexample_eq_zero_of_not_mem (fun m j hij ↦ hiU (Finset.mem_biUnion.2 ⟨m,
      Finset.mem_range.2 (lt_maxLevel_of_mem_levelIndices (mem_levelIndices.2 ⟨j, hij⟩)),
      mem_levelIndices.2 ⟨j, hij⟩⟩)), lp_zero_apply, mul_zero]
  rw [hsub, Finset.sum_biUnion fun _ _ _ _ hne ↦ levelIndices_disjoint P hne]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_congr rfl (fun i hi ↦ (by
    obtain ⟨j, hj⟩ := mem_levelIndices.1 hi
    rw [hj, lpOneCounterexample_tag_base m j hb, mul_comm])), ← Finset.mul_sum]; rfl

private lemma eval_lpOne_zero (P : RiemannSum.TaggedPartition) :
    RiemannSum.eval lpOneCounterexample P 0 =
      ∑ m ∈ (Finset.range (maxLevel P)).filter Even, alpha P m := by
  rw [eval_lpOne_base P (by decide), Finset.sum_filter]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [lpOneBase_apply]; split_ifs <;> simp [lp.single_apply]

private lemma eval_lpOne_one (P : RiemannSum.TaggedPartition) :
    RiemannSum.eval lpOneCounterexample P 1 =
      ∑ m ∈ (Finset.range (maxLevel P)).filter (fun m ↦ ¬ Even m), alpha P m := by
  rw [eval_lpOne_base P (by decide), Finset.sum_filter]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [lpOneBase_apply]; split_ifs <;> simp [lp.single_apply]

private lemma eval_lpOne_coord (P : RiemannSum.TaggedPartition) (r : ℕ)
    (s : Fin (128 ^ (r + 1))) :
    RiemannSum.eval lpOneCounterexample P (lpOneCoord r s) =
      beta P r s - alpha P r / ((128 ^ (r + 1) : ℕ) : ℝ) := by
  rw [eval_lpOne_apply]
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin P.size)), i ∉ levelIndices P r →
      (P.pts i.succ - P.pts i.castSucc) *
        lpOneCounterexample (P.tag i) (lpOneCoord r s) = 0 := fun i _ hi ↦ by
    by_cases htag : ∃ m : ℕ, ∃ j : Fin (128 ^ (m + 1)), P.tag i = lpOneTag m j
    · obtain ⟨m, j, hj⟩ := htag
      have hne : m ≠ r := by rintro rfl; exact hi (mem_levelIndices.2 ⟨j, hj⟩)
      rw [hj, lpOneCounterexample_tag_coord]; simp [hne]
    · push Not at htag; rw [lpOneCounterexample_eq_zero_of_not_mem htag, lp_zero_apply, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (levelIndices P r)) hzero, ← biUnion_tagIndices P r,
    Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ tagIndices_disjoint P r hne]
  have hj_term (j : Fin (128 ^ (r + 1))) :
      ∑ i ∈ tagIndices P r j, (P.pts i.succ - P.pts i.castSucc) *
          lpOneCounterexample (P.tag i) (lpOneCoord r s) =
        (if j = s then beta P r s else 0) - beta P r j / ((128 ^ (r + 1) : ℕ) : ℝ) := by
    have hcon : ∀ i ∈ tagIndices P r j, (P.pts i.succ - P.pts i.castSucc) *
          lpOneCounterexample (P.tag i) (lpOneCoord r s) =
        (P.pts i.succ - P.pts i.castSucc) *
          ((if j = s then 1 else 0) - ((128 ^ (r + 1) : ℕ) : ℝ)⁻¹) := fun i hi ↦ by
      rw [mem_tagIndices.1 hi, lpOneCounterexample_tag_coord]; simp [Fin.val_inj]
    rw [Finset.sum_congr rfl hcon, ← Finset.sum_mul]; dsimp [beta]
    by_cases hjs : j = s <;> simp [hjs] <;> ring
  simp_rw [hj_term, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.sum_div, sum_beta_eq_alpha]

private lemma card_filter_tag_le_two (P : RiemannSum.TaggedPartition) (t : ℝ) :
    (Finset.univ.filter fun i : Fin P.size ↦ P.tag i = t).card ≤ 2 := by
  classical
  let S : Finset (Fin P.size) := Finset.univ.filter fun i : Fin P.size ↦ P.tag i = t
  change S.card ≤ 2; by_contra hgt
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  let i₁ := S.min' hne; let i₃ := S.max' hne
  have h2_pos : 0 < ((S.erase i₁).erase i₃).card := by
    have := Finset.pred_card_le_card_erase (s := S) (a := i₁)
    have := Finset.pred_card_le_card_erase (s := S.erase i₁) (a := i₃); omega
  obtain ⟨i₂, hi₂⟩ := Finset.card_pos.1 h2_pos
  have hi₂_er := Finset.mem_of_mem_erase hi₂
  have h12 : i₁.succ ≤ i₂.castSucc := lt_of_le_of_ne
    (Finset.min'_le S i₂ (Finset.mem_of_mem_erase hi₂_er)) (Finset.ne_of_mem_erase hi₂_er).symm
  have h23 : i₂.succ ≤ i₃.castSucc := lt_of_le_of_ne
    (Finset.le_max' S i₂ (Finset.mem_of_mem_erase hi₂_er)) (Finset.ne_of_mem_erase hi₂)
  linarith [P.strictMono.monotone h12, P.strictMono.monotone h23,
    P.strictMono i₂.castSucc_lt_succ,
    (Finset.mem_filter.1 (Finset.min'_mem S hne)).2 ▸ (P.tag_mem i₁).2,
    (Finset.mem_filter.1 (Finset.max'_mem S hne)).2 ▸ (P.tag_mem i₃).1]

private lemma sum_pow_128_bound :
    ∀ k : ℕ, 127 * ∑ m ∈ Finset.range (k + 1), 128 ^ (m + 1) + 128 = 128 ^ (k + 2)
  | 0 => by norm_num
  | k + 1 => by
    rw [Finset.sum_range_succ, mul_add]
    linarith [sum_pow_128_bound k, show 128 ^ (k + 1 + 2) = 128 * 128 ^ (k + 2) by ring]

private def lowIndices (P : RiemannSum.TaggedPartition) (m_star : ℕ) : Finset (Fin P.size) :=
  (Finset.range (m_star + 1)).biUnion (levelIndices P)

private lemma card_lowIndices_le (P : RiemannSum.TaggedPartition) (m_star : ℕ) :
    127 * (lowIndices P m_star).card ≤ 256 * 128 ^ (m_star + 1) := by
  have hcard_lvl (m : ℕ) : (levelIndices P m).card ≤ 2 * 128 ^ (m + 1) := by
    rw [← biUnion_tagIndices P m, Finset.card_biUnion fun _ _ _ _ ↦ tagIndices_disjoint P m]
    calc ∑ j : Fin (128 ^ (m + 1)), (tagIndices P m j).card ≤
          ∑ _ : Fin (128 ^ (m + 1)), 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [tagIndices]; convert card_filter_tag_le_two P (lpOneTag m j)
      _ = 2 * 128 ^ (m + 1) := by simp [mul_comm]
  have hcard : (lowIndices P m_star).card ≤
      2 * ∑ m ∈ Finset.range (m_star + 1), 128 ^ (m + 1) := by
    rw [lowIndices, Finset.mul_sum]
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun m _ ↦ hcard_lvl m)
  nlinarith [sum_pow_128_bound m_star, show 128 ^ (m_star + 2) = 128 * 128 ^ (m_star + 1) by ring]

private def goodCoords (P : RiemannSum.TaggedPartition) (r : ℕ) (i : Fin P.size) :
    Finset (Fin (128 ^ (r + 1))) := by
  classical
  exact Finset.univ.filter fun s : Fin (128 ^ (r + 1)) ↦
    P.pts i.castSucc ≤ (s.1 : ℝ) / ((128 ^ (r + 1) : ℕ) : ℝ) ∧
      ((s.1 + 1 : ℕ) : ℝ) / ((128 ^ (r + 1) : ℕ) : ℝ) ≤ P.pts i.succ
private lemma mem_goodCoords {P : RiemannSum.TaggedPartition} {r : ℕ} {i : Fin P.size}
    {s : Fin (128 ^ (r + 1))} :
    s ∈ goodCoords P r i ↔ P.pts i.castSucc ≤ (s.1 : ℝ) / ((128 ^ (r + 1) : ℕ) : ℝ) ∧
      ((s.1 + 1 : ℕ) : ℝ) / ((128 ^ (r + 1) : ℕ) : ℝ) ≤ P.pts i.succ := by
  classical rw [goodCoords, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

private lemma goodCoords_disjoint (P : RiemannSum.TaggedPartition) (r : ℕ)
    {i₁ i₂ : Fin P.size} (hne : i₁ ≠ i₂) : Disjoint (goodCoords P r i₁) (goodCoords P r i₂) := by
  rw [Finset.disjoint_left]; intro s hs₁ hs₂
  obtain ⟨ha₁, hb₁⟩ := mem_goodCoords.1 hs₁; obtain ⟨ha₂, hb₂⟩ := mem_goodCoords.1 hs₂
  have hs_lt : (s.1 : ℝ) / ((128 ^ (r + 1) : ℕ) : ℝ) <
      ((s.1 + 1 : ℕ) : ℝ) / ((128 ^ (r + 1) : ℕ) : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self s.1) (by positivity)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := P.strictMono.monotone (show i₁.succ ≤ i₂.castSucc from hlt); linarith
  · have := P.strictMono.monotone (show i₂.succ ≤ i₁.castSucc from hlt); linarith

private lemma card_goodCoords_ge (P : RiemannSum.TaggedPartition) (r : ℕ) (i : Fin P.size) :
    ((128 ^ (r + 1) : ℕ) : ℝ) * (P.pts i.succ - P.pts i.castSucc) - 2 ≤
      ((goodCoords P r i).card : ℝ) := by
  let M : ℝ := ((128 ^ (r + 1) : ℕ) : ℝ); have hM : 0 < M := by dsimp [M]; positivity
  let lo : ℕ := ⌈M * P.pts i.castSucc⌉₊; let hi : ℕ := ⌊M * P.pts i.succ⌋₊
  have hIco_sub : Finset.Ico lo hi ⊆ (goodCoords P r i).image Fin.val := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    have hhi_le : hi ≤ 128 ^ (r + 1) := Nat.floor_le_of_le
      ((mul_le_mul_of_nonneg_left (P.pts_mem_Icc i.succ).2 hM.le).trans_eq (mul_one M))
    refine Finset.mem_image.2 ⟨⟨k, hk.2.trans_le hhi_le⟩, mem_goodCoords.2 ⟨?_, ?_⟩, rfl⟩
    · exact (le_div_iff₀ hM).2 ((mul_comm _ _).trans_le (Nat.ceil_le.1 hk.1))
    · exact (div_le_iff₀ hM).2
        (((Nat.le_floor_iff (mul_nonneg hM.le (P.pts_mem_Icc i.succ).1)).1 hk.2).trans_eq
          (mul_comm _ _))
  have hcard_real : (hi : ℝ) - (lo : ℝ) ≤ ((goodCoords P r i).card : ℝ) := by
    by_cases hle : lo ≤ hi
    · rw [← Nat.cast_sub hle]
      exact_mod_cast (Nat.card_Ico lo hi).symm.trans_le ((Finset.card_le_card hIco_sub).trans_eq
        (Finset.card_image_of_injective _ Fin.val_injective))
    · have : (hi : ℝ) < (lo : ℝ) := Nat.cast_lt.2 (lt_of_not_ge hle)
      linarith [show (0 : ℝ) ≤ ((goodCoords P r i).card : ℝ) from Nat.cast_nonneg _]
  linarith [Nat.lt_floor_add_one (M * P.pts i.succ),
    Nat.ceil_lt_add_one (mul_nonneg hM.le (P.pts_mem_Icc i.castSucc).1)]

private lemma beta_eq_zero_of_mem_goodCoords {P : RiemannSum.TaggedPartition} {m_star r : ℕ}
    (hmr : m_star < r) {i : Fin P.size} (hi : i ∈ lowIndices P m_star)
    {s : Fin (128 ^ (r + 1))} (hs : s ∈ goodCoords P r i) : beta P r s = 0 := by
  obtain ⟨ha, hb⟩ := mem_goodCoords.1 hs
  have htag_oo : lpOneTag r s ∈ Set.Ioo (P.pts i.castSucc) (P.pts i.succ) :=
    ⟨lt_of_le_of_lt ha (div_lt_lpOneTag r s), lt_of_lt_of_le (lpOneTag_lt_div_succ r s) hb⟩
  have hemp : tagIndices P r s = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun i' hi' ↦ by
    have htag' : P.tag i' = lpOneTag r s := mem_tagIndices.1 hi'
    rcases lt_trichotomy i' i with hlt | rfl | hgt
    · have hle := P.strictMono.monotone (show i'.succ ≤ i.castSucc from hlt)
      linarith [(P.tag_mem i').2, htag_oo.1]
    · obtain ⟨m, hm, him⟩ := Finset.mem_biUnion.1 hi; obtain ⟨j, hj⟩ := mem_levelIndices.1 him
      have hmr_eq : m = r := lpOneTag_inj_level (hj.symm.trans htag')
      have hm_le : m ≤ m_star := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm); omega
    · have hle := P.strictMono.monotone (show i.succ ≤ i'.castSucc from hgt)
      linarith [(P.tag_mem i').1, htag_oo.2]
  simp [beta, hemp]

private lemma card_zeroBeta_ge (P : RiemannSum.TaggedPartition) {m_star r : ℕ}
    (hmr : m_star < r) (hlow : (1 / 8 : ℝ) ≤ ∑ i ∈ lowIndices P m_star,
      (P.pts i.succ - P.pts i.castSucc)) :
    (95 / 1016 : ℝ) * ((128 ^ (r + 1) : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun s : Fin (128 ^ (r + 1)) ↦ beta P r s = 0).card : ℝ) := by
  classical
  let Z := Finset.univ.filter fun s : Fin (128 ^ (r + 1)) ↦ beta P r s = 0
  let B := (lowIndices P m_star).biUnion (goodCoords P r)
  have hBZ : (B.card : ℝ) ≤ (Z.card : ℝ) := Nat.cast_le.2 (Finset.card_le_card fun s hs ↦ by
    obtain ⟨i, hi, his⟩ := Finset.mem_biUnion.1 hs
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, beta_eq_zero_of_mem_goodCoords hmr hi his⟩)
  have hsum_ge : ((128 ^ (r + 1) : ℕ) : ℝ) * (∑ i ∈ lowIndices P m_star,
        (P.pts i.succ - P.pts i.castSucc)) - 2 * ((lowIndices P m_star).card : ℝ) ≤
      (B.card : ℝ) := by
    rw [show (B.card : ℝ) = ∑ i ∈ lowIndices P m_star, ((goodCoords P r i).card : ℝ) by
      exact_mod_cast Finset.card_biUnion fun _ _ _ _ hne ↦ goodCoords_disjoint P r hne]
    refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦ card_goodCoords_ge P r i)
    simp [Finset.sum_sub_distrib, nsmul_eq_mul, ← Finset.mul_sum, mul_comm _ (2 : ℝ)]
  have hpow_le : 128 * 128 ^ (m_star + 1) ≤ 128 ^ (r + 1) := by
    rw [show 128 ^ (r + 1) = 128 ^ (r - m_star) * 128 ^ (m_star + 1) by
      rw [← pow_add]; congr 1; omega]
    exact Nat.mul_le_mul_right _ (le_self_pow₀ (by decide : 1 ≤ 128) (Nat.sub_ne_zero_of_lt hmr))
  linarith [show 127 * ((lowIndices P m_star).card : ℝ) ≤ 256 * ((128 ^ (m_star + 1) : ℕ) : ℝ) by
      exact_mod_cast card_lowIndices_le P m_star,
    show 128 * ((128 ^ (m_star + 1) : ℕ) : ℝ) ≤ ((128 ^ (r + 1) : ℕ) : ℝ) by
      exact_mod_cast hpow_le,
    (mul_comm (1 / 8 : ℝ) _).le.trans
      (mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ ((128 ^ (r + 1) : ℕ) : ℝ)))]

private lemma norm_eval_sub_lpOneMid_ge (P : RiemannSum.TaggedPartition) :
    (1 / 48 : ℝ) ≤ ‖RiemannSum.eval lpOneCounterexample P - lpOneMid‖ := by
  by_contra hlt; push Not at hlt
  let S := RiemannSum.eval lpOneCounterexample P; let N := maxLevel P; let u := S - lpOneMid
  change ‖u‖ < 1 / 48 at hlt
  have h01 : |S 0 - 1 / 2| + |S 1 - 1 / 2| < 1 / 48 := by
    have hle := (sum_abs_le_norm_lpOne ({0, 1} : Finset ℕ) u).trans_lt hlt
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hle
    simpa [u, lp_sub_apply, lpOneMid_apply] using hle
  have h0_lt : S 0 < 25 / 48 := by linarith [abs_nonneg (S 1 - 1 / 2), le_abs_self (S 0 - 1 / 2)]
  have h1_lt : S 1 < 25 / 48 := by linarith [abs_nonneg (S 0 - 1 / 2), le_abs_self (S 1 - 1 / 2)]
  have htot_gt : (23 / 24 : ℝ) < ∑ m ∈ Finset.range N, alpha P m := by
    rw [← Finset.sum_filter_add_sum_filter_not _ Even, ← eval_lpOne_zero P, ← eval_lpOne_one P]
    linarith [neg_le_abs (S 0 - 1 / 2), neg_le_abs (S 1 - 1 / 2)]
  have halpha_lt {m : ℕ} (hm : m < N) : alpha P m < 25 / 48 := by
    by_cases hev : Even m
    · exact ((eval_lpOne_zero P).symm ▸ Finset.single_le_sum (fun k _ ↦ alpha_nonneg P k)
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 hm, hev⟩)).trans_lt h0_lt
    · exact ((eval_lpOne_one P).symm ▸ Finset.single_le_sum (fun k _ ↦ alpha_nonneg P k)
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 hm, hev⟩)).trans_lt h1_lt
  classical
  let Sm := (Finset.range N).filter fun m ↦ (1 / 8 : ℝ) ≤ ∑ r ∈ Finset.range (m + 1), alpha P r
  have hN_pos : 0 < N := by dsimp [N]; rw [maxLevel]; omega
  have hSm_ne : Sm.Nonempty := ⟨N - 1, Finset.mem_filter.2
    ⟨Finset.mem_range.2 (by omega), by rw [show N - 1 + 1 = N by omega]; linarith⟩⟩
  let m_star := Sm.min' hSm_ne
  have hm_star_lt : m_star < N := Finset.mem_range.1 (Finset.mem_filter.1 (Sm.min'_mem hSm_ne)).1
  have hm_star_ge : (1 / 8 : ℝ) ≤ ∑ r ∈ Finset.range (m_star + 1), alpha P r :=
    (Finset.mem_filter.1 (Sm.min'_mem hSm_ne)).2
  have hm_star_le : ∑ r ∈ Finset.range (m_star + 1), alpha P r < 31 / 48 := by
    rcases Nat.eq_zero_or_pos m_star with hm0 | hmpos
    · rw [hm0, Finset.range_one, Finset.sum_singleton]
      exact (halpha_lt hN_pos).trans (by norm_num)
    · have hprev : ∑ r ∈ Finset.range m_star, alpha P r < 1 / 8 := by
        by_contra hge; push Not at hge
        have := Finset.min'_le Sm (m_star - 1) (Finset.mem_filter.2
          ⟨Finset.mem_range.2 (by omega), by rwa [show m_star - 1 + 1 = m_star by omega]⟩)
        omega
      rw [Finset.sum_range_succ]; linarith [halpha_lt hm_star_lt]
  have htail_gt : (5 / 16 : ℝ) < ∑ r ∈ Finset.Ico (m_star + 1) N, alpha P r := by
    linarith [Finset.sum_range_add_sum_Ico (alpha P) (by omega : m_star + 1 ≤ N)]
  let Z (r : ℕ) := Finset.univ.filter fun s : Fin (128 ^ (r + 1)) ↦ beta P r s = 0
  let T := (Finset.Ico (m_star + 1) N).biUnion fun r ↦ (Z r).image (lpOneCoord r)
  have hdisj : Set.PairwiseDisjoint ↑(Finset.Ico (m_star + 1) N)
      (fun r ↦ (Z r).image (lpOneCoord r)) := fun r₁ _ r₂ _ hne ↦
    Finset.disjoint_left.2 fun _ hn₁ hn₂ ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hn₁; obtain ⟨_, _, hs₂⟩ := Finset.mem_image.1 hn₂
      exact hne (lpOneCoord_inj_pair hs₂).1.symm
  have hcoord_abs (r : ℕ) (s : Fin (128 ^ (r + 1))) (hs : s ∈ Z r) :
      |u (lpOneCoord r s)| = alpha P r / ((128 ^ (r + 1) : ℕ) : ℝ) := by
    have hmid : lpOneMid (lpOneCoord r s) = 0 := by rw [lpOneMid_apply]; simp
    rw [show u (lpOneCoord r s) = -(alpha P r / ((128 ^ (r + 1) : ℕ) : ℝ)) by
      rw [lp_sub_apply, show S (lpOneCoord r s) = _ from eval_lpOne_coord P r s,
        (Finset.mem_filter.1 hs).2, hmid]; ring,
      abs_neg, abs_of_nonneg (div_nonneg (alpha_nonneg P r) (by positivity))]
  have hT_ge : (95 / 1016 : ℝ) * ∑ r ∈ Finset.Ico (m_star + 1) N, alpha P r ≤ ∑ n ∈ T, |u n| := by
    dsimp [T]; rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    rw [Finset.sum_image fun _ _ _ _ heq ↦ Fin.ext (lpOneCoord_inj_pair heq).2,
      Finset.sum_congr rfl fun s hs ↦ hcoord_abs r s hs, Finset.sum_const, nsmul_eq_mul]
    have hM_pos : (0 : ℝ) < ((128 ^ (r + 1) : ℕ) : ℝ) := by positivity
    have hZ_ge := card_zeroBeta_ge P (Finset.mem_Ico.1 hr).1 (by
      rw [lowIndices, Finset.sum_biUnion fun _ _ _ _ hne ↦ levelIndices_disjoint P hne]
      exact hm_star_ge)
    have hle := mul_le_mul_of_nonneg_right hZ_ge (div_nonneg (alpha_nonneg P r) hM_pos.le)
    rwa [mul_assoc, mul_div_cancel₀ _ hM_pos.ne'] at hle
  linarith [sum_abs_le_norm_lpOne T u,
    mul_le_mul_of_nonneg_left htail_gt.le (by norm_num : (0 : ℝ) ≤ 95 / 1016)]

/-- The midpoint `(1 / 2) • e₀ + (1 / 2) • e₁` does not belong to
`RiemannSum.limitSet lpOneCounterexample`. -/
theorem midpoint_notMem_limitSet_lpOneCounterexample :
    (1 / 2 : ℝ) • lp.single 1 0 (1 : ℝ) + (1 / 2 : ℝ) • lp.single 1 1 (1 : ℝ) ∉
      RiemannSum.limitSet lpOneCounterexample := by
  rw [RiemannSum.mem_limitSet_iff_forall_pos]; push Not
  exact ⟨1 / 48, by norm_num, fun P _ ↦ norm_eval_sub_lpOneMid_ge P⟩

/-- `RiemannSum.limitSet lpOneCounterexample` is not convex in `ℓ¹`. -/
theorem not_convex_limitSet_lpOneCounterexample :
    ¬ Convex ℝ (RiemannSum.limitSet lpOneCounterexample) := fun hconv ↦
  midpoint_notMem_limitSet_lpOneCounterexample
    (hconv single_zero_mem_limitSet_lpOneCounterexample
      single_one_mem_limitSet_lpOneCounterexample (by norm_num) (by norm_num) (by norm_num))

/-- **Section 3 (`ℓ¹ ∉ CONV`)**: there exists a bounded function `f : ℝ → lp (fun _ : ℕ ↦ ℝ) 1`
whose Riemann sum limit set `RiemannSum.limitSet f` is not convex. -/
theorem exists_bounded_not_convex_limitSet_lpOne :
    ∃ f : ℝ → lp (fun _ : ℕ ↦ ℝ) 1,
      (∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) ∧ ¬ Convex ℝ (RiemannSum.limitSet f) :=
  ⟨lpOneCounterexample, ⟨3, fun t _ ↦ norm_lpOneCounterexample_le t⟩,
    not_convex_limitSet_lpOneCounterexample⟩

/-- **Section 3 (`ℓ¹ ∉ MULTICONV`)**: there exists a bounded nonempty-valued multifunction
`F : ℝ → Set (lp (fun _ : ℕ ↦ ℝ) 1)` whose multifunction limit set `multiLimitSet F` is not
Minkowski-convex. -/
theorem exists_bounded_not_minkowskiConvex_multiLimitSet_lpOne :
    ∃ F : ℝ → Set (lp (fun _ : ℕ ↦ ℝ) 1),
      IsNonemptyValued F ∧ IsBoundedMultifunction F ∧
        ∃ A ∈ multiLimitSet F, ∃ B ∈ multiLimitSet F,
          ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a • A + b • B ∉ multiLimitSet F := by
  refine ⟨fun t ↦ {lpOneCounterexample t}, isNonemptyValued_singleton lpOneCounterexample,
    isBoundedMultifunction_singleton fun t _ ↦ norm_lpOneCounterexample_le t,
    {lp.single 1 0 (1 : ℝ)}, ?_, {lp.single 1 1 (1 : ℝ)}, ?_, 1 / 2, 1 / 2, by norm_num,
    by norm_num, by norm_num, ?_⟩
  · rw [multiLimitSet_singleton]; exact ⟨_, single_zero_mem_limitSet_lpOneCounterexample, rfl⟩
  · rw [multiLimitSet_singleton]; exact ⟨_, single_one_mem_limitSet_lpOneCounterexample, rfl⟩
  · rw [multiLimitSet_singleton]; rintro ⟨y, hy, hy_eq⟩
    have hmem : y ∈ (1 / 2 : ℝ) • ({lp.single 1 0 (1 : ℝ)} : Set LpOne) +
        (1 / 2 : ℝ) • ({lp.single 1 1 (1 : ℝ)} : Set LpOne) := hy_eq ▸ Set.mem_singleton y
    simp only [Set.mem_add, Set.mem_smul_set, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨_, ⟨_, rfl, rfl⟩, _, ⟨_, rfl, rfl⟩, rfl⟩
    exact midpoint_notMem_limitSet_lpOneCounterexample hy

end NonConvexity

end Papers.arxiv_2308_03178

end
