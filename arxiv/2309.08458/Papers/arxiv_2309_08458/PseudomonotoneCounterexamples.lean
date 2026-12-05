module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengda Zeng, Stanislaw Migorski, Domingo
   A. Tarzia, Lang Zou, Van Thien Nguyen, "A class of elliptic mixed boundary value problems
   with $(p,q)$-Laplacian: existence, comparison and optimal control", arXiv:2309.08458,
   https://arxiv.org/abs/2309.08458, DOI: https://doi.org/10.1007/s00033-022-01789-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08458.Pseudomonotone
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Sharpness Counterexamples for Section 2 Pseudomonotone Operator Statements

Counterexamples on canonical Banach spaces establishing the necessity of the hypotheses added to
three Section 2 statements in `arXiv:2309.08458v1`:

1. **Demicontinuity for $(S)_+ \Rightarrow$ pseudomonotone** (`main.tex`, line 376):
   `jumpSPlusOp` on the reflexive Banach space `ℝ` is bounded and of type $(S)_+$, yet fails
   demicontinuity at `0` and is therefore not pseudomonotone
   (`exists_bounded_typeSPlus_not_pseudomonotone`).
2. **Reflexivity in Brézis–Browder surjectivity** (`main.tex`, `\label{surjecttheorem}`,
   lines 404–408): Kuiper's smooth equivalent gauge duality map `kuiperDualOp` on the non-reflexive
   Banach space `C₀(ℕ, ℝ)` is bounded, norm-continuous, monotone, pseudomonotone, and coercive, yet
   fails to be surjective onto `StrongDual ℝ C₀(ℕ, ℝ)`
   (`exists_banach_pseudomonotone_coercive_not_surjective`).
3. **Reflexivity for weak `Y*` convergence of pseudomonotone operators** (`main.tex`,
   lines 376–382): `weakConvOp` on `C₀(ℕ, ℝ)` is bounded and pseudomonotone, yet along the
   norm-null sequence `y_n = 2⁻ⁿ e₀ → 0` one has `limsup ⟨weakConvOp y_n, y_n - 0⟩ ≤ 0` while
   `weakConvOp y_n` fails to converge weakly in `StrongDual ℝ C₀(ℕ, ℝ)` to `weakConvOp 0`
   (`exists_banach_pseudomonotone_not_tendsto_toWeakSpace_dual`).

## Main declarations

* `jumpSPlusOp`, `isBoundedDualOp_jumpSPlusOp`, `isTypeSPlusOp_jumpSPlusOp`,
  `not_isDemicontinuousOp_jumpSPlusOp`, `not_isPseudomonotoneOp_jumpSPlusOp`,
  `exists_bounded_typeSPlus_not_pseudomonotone`.
* `kuiperGauge`, `kuiperDualOp`, `continuous_kuiperDualOp`, `isBoundedDualOp_kuiperDualOp`,
  `isMonotoneDualOp_kuiperDualOp`, `isHemicontinuousOp_kuiperDualOp`,
  `isPseudomonotoneOp_kuiperDualOp`, `isCoerciveDualOp_kuiperDualOp`,
  `not_surjective_kuiperDualOp`, `exists_banach_pseudomonotone_coercive_not_surjective`,
  `not_surjective_inclusionInDoubleDual_c0`.
* `weakConvOp`, `weakConvOp_zero`, `norm_weakConvOp_le`, `isBoundedDualOp_weakConvOp`,
  `isPseudomonotoneOp_weakConvOp`, `exists_banach_pseudomonotone_not_tendsto_toWeakSpace_dual`.

## Source correspondence

* `main.tex`, Section 2, line 376:
  `exists_bounded_typeSPlus_not_pseudomonotone`.
* `main.tex`, Section 2, `\label{surjecttheorem}` (lines 404–408):
  `exists_banach_pseudomonotone_coercive_not_surjective`.
* `main.tex`, Section 2, lines 376–382:
  `exists_banach_pseudomonotone_not_tendsto_toWeakSpace_dual`.

## Formalization notes

Provides the compiling counterexamples for Section 2 statement discrepancies 1, 2, and 5 of
`arXiv:2309.08458v1` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2309_08458

open Filter Function Metric Set Topology
open scoped ZeroAtInfty

/-! ### Bounded `(S)_+` operator on `ℝ` failing demicontinuity -/

section CounterexampleOne

/-- Scalar jump operator `y ↦ (if y = 0 then 1 else y) • id` on the reflexive Banach space `ℝ`. -/
noncomputable def jumpSPlusOp (y : ℝ) : StrongDual ℝ ℝ :=
  (@ite ℝ (y = 0) (Classical.propDecidable _) 1 y) • ContinuousLinearMap.id ℝ ℝ

/-- Pointwise evaluation formula for `jumpSPlusOp`. -/
theorem jumpSPlusOp_apply (y z : ℝ) :
    jumpSPlusOp y z = (@ite ℝ (y = 0) (Classical.propDecidable _) 1 y) * z := by
  by_cases h : y = 0 <;> simp [jumpSPlusOp, h]

/-- `jumpSPlusOp` is a bounded dual-valued operator on `ℝ`. -/
theorem isBoundedDualOp_jumpSPlusOp : IsBoundedDualOp jumpSPlusOp := by
  classical
  refine isBoundedDualOp_iff_forall_norm_le.mpr fun R hR ↦ ⟨max 1 R, by positivity, fun y hy ↦ ?_⟩
  rw [jumpSPlusOp]
  by_cases h : y = 0
  · simp [h, ContinuousLinearMap.norm_id]
  · simp only [h, ↓reduceIte]
    calc ‖y • ContinuousLinearMap.id ℝ ℝ‖ = ‖y‖ * ‖ContinuousLinearMap.id ℝ ℝ‖ := norm_smul _ _
      _ ≤ ‖y‖ * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
      _ ≤ max 1 R := by linarith [le_max_right 1 R]

/-- `jumpSPlusOp` satisfies the $(S)_+$ property on `ℝ`. -/
theorem isTypeSPlusOp_jumpSPlusOp : IsTypeSPlusOp jumpSPlusOp :=
  isTypeSPlusOp_iff.mpr fun _ _ hweak _ ↦
    by simpa using tendsto_apply_of_tendsto_toWeakSpace hweak (ContinuousLinearMap.id ℝ ℝ)

/-- `jumpSPlusOp` fails demicontinuity at `0`. -/
theorem not_isDemicontinuousOp_jumpSPlusOp : ¬ IsDemicontinuousOp jumpSPlusOp := by
  intro hdemi
  let ySeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hy : Tendsto ySeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim1 := isDemicontinuousOp_iff.mp hdemi ySeq 0 hy 1
  have hval0 : jumpSPlusOp 0 1 = 1 := by simp [jumpSPlusOp_apply]
  have hvaln (n : ℕ) : jumpSPlusOp (ySeq n) 1 = ySeq n := by
    have hne : ySeq n ≠ 0 := by dsimp [ySeq]; positivity
    simp [jumpSPlusOp_apply, hne]
  simp_rw [hval0, hvaln] at hlim1
  exact zero_ne_one (tendsto_nhds_unique hy hlim1)

/-- `jumpSPlusOp` is not pseudomonotone on `ℝ`. -/
theorem not_isPseudomonotoneOp_jumpSPlusOp : ¬ IsPseudomonotoneOp jumpSPlusOp :=
  fun hF ↦ not_isDemicontinuousOp_jumpSPlusOp hF.isDemicontinuousOp

/-- On the reflexive Banach space `ℝ`, there exists a bounded operator of type $(S)_+$ that fails
demicontinuity and is not pseudomonotone. -/
theorem exists_bounded_typeSPlus_not_pseudomonotone :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) ∧
      ∃ F : ℝ → StrongDual ℝ ℝ,
        IsBoundedDualOp F ∧ IsTypeSPlusOp F ∧ ¬ IsDemicontinuousOp F ∧ ¬ IsPseudomonotoneOp F :=
  ⟨TauCeti.surjective_inclusionInDoubleDual_of_isCompact_toWeakSpace_closedBall
      ((isCompact_closedBall (0 : ℝ) 1).image (toWeakSpaceCLM ℝ ℝ).continuous),
    jumpSPlusOp, isBoundedDualOp_jumpSPlusOp, isTypeSPlusOp_jumpSPlusOp,
    not_isDemicontinuousOp_jumpSPlusOp, not_isPseudomonotoneOp_jumpSPlusOp⟩

end CounterexampleOne

/-! ### Kuiper's `C¹` gauge operator on `C₀(ℕ, ℝ)` failing surjectivity -/

section CounterexampleTwo

private def kuiperPsi (s : ℝ) : ℝ := max (|s| - 1) 0 ^ 2

private def kuiperPsiDeriv (s : ℝ) : ℝ := 2 * (max (s - 1) 0 - max (-s - 1) 0)

private lemma kuiperPsi_nonneg (s : ℝ) : 0 ≤ kuiperPsi s := sq_nonneg _

private lemma kuiperPsi_eq_add (s : ℝ) :
    kuiperPsi s = max (s - 1) 0 ^ 2 + max (-s - 1) 0 ^ 2 := by
  dsimp [kuiperPsi]; rcases le_total 1 s with hs | hs
  · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rcases le_total (-1) s with hsm | hsm
    · have habs : |s| ≤ 1 := abs_le.mpr ⟨hsm, hs⟩
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith : s ≤ 0), max_eq_left (by linarith : 0 ≤ -s - 1),
        max_eq_right (by linarith : s - 1 ≤ 0)]; ring

private lemma kuiperPsi_eq_zero_of_abs_le {s : ℝ} (hs : |s| ≤ 1) : kuiperPsi s = 0 := by
  dsimp [kuiperPsi]; rw [max_eq_right (by linarith)]; ring

private lemma kuiperPsiDeriv_eq_zero_of_abs_le {s : ℝ} (hs : |s| ≤ 1) : kuiperPsiDeriv s = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hs
  dsimp [kuiperPsiDeriv]; rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

private lemma mul_kuiperPsiDeriv (s : ℝ) :
    s * kuiperPsiDeriv s = 2 * kuiperPsi s + |kuiperPsiDeriv s| := by
  dsimp [kuiperPsi, kuiperPsiDeriv]; rcases le_total 1 s with hs | hs
  · rw [abs_of_nonneg (by linarith : 0 ≤ s), max_eq_left (by linarith), max_eq_right (by linarith),
      sub_zero, abs_of_nonneg (by linarith)]; ring
  · rcases le_total (-1) s with hsm | hsm
    · have habs : |s| ≤ 1 := abs_le.mpr ⟨hsm, hs⟩
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; simp
    · rw [abs_of_nonpos (by linarith : s ≤ 0), max_eq_left (by linarith : 0 ≤ -s - 1),
        max_eq_right (by linarith : s - 1 ≤ 0), zero_sub, abs_of_nonpos (by linarith)]; ring

private lemma continuous_kuiperPsi : Continuous kuiperPsi := by unfold kuiperPsi; fun_prop

private lemma continuous_kuiperPsiDeriv : Continuous kuiperPsiDeriv := by
  unfold kuiperPsiDeriv; fun_prop

private lemma max_zero_sq_subgrad (a b : ℝ) :
    0 ≤ max b 0 ^ 2 - max a 0 ^ 2 - 2 * max a 0 * (b - a) := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]; linarith
  · rw [max_eq_right ha, max_eq_left hb]; nlinarith
  · rw [max_eq_left ha, max_eq_right hb]; nlinarith
  · rw [max_eq_left ha, max_eq_left hb]; nlinarith [sq_nonneg (b - a)]

private lemma kuiperPsi_subgrad_nonneg (a b : ℝ) :
    0 ≤ kuiperPsi b - kuiperPsi a - kuiperPsiDeriv a * (b - a) := by
  have h1 := max_zero_sq_subgrad (a - 1) (b - 1)
  have h2 := max_zero_sq_subgrad (-a - 1) (-b - 1)
  rw [kuiperPsi_eq_add a, kuiperPsi_eq_add b]; dsimp [kuiperPsiDeriv]; linarith

private lemma kuiperPsi_convex_comb {x y α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    kuiperPsi (α * x + β * y) ≤ α * kuiperPsi x + β * kuiperPsi y := by
  set m : ℝ := α * x + β * y
  have hlin : α * (x - m) + β * (y - m) = 0 := by simp only [m]; linear_combination -m * hαβ
  have hmul₁ := mul_nonneg hα (kuiperPsi_subgrad_nonneg m x)
  have hmul₂ := mul_nonneg hβ (kuiperPsi_subgrad_nonneg m y)
  have hcomb : 0 ≤ α * kuiperPsi x + β * kuiperPsi y - (α + β) * kuiperPsi m -
      kuiperPsiDeriv m * (α * (x - m) + β * (y - m)) := by linarith
  rw [hαβ, one_mul, hlin, mul_zero, sub_zero] at hcomb
  linarith

private lemma exists_nat_kuiper_cutoff (u₀ : C₀(ℕ, ℝ)) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ N : ℕ, ∀ (u : C₀(ℕ, ℝ)) (t : ℝ),
      ‖u - u₀‖ ≤ t₀ / 4 → t₀ / 2 ≤ t → ∀ n ≥ N, |u n / t| ≤ 1 := by
  have hlim : Tendsto u₀ atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using u₀.tendsto_cofinite
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (t₀ / 4) (by positivity)
  refine ⟨N, fun u t hu ht n hn ↦ ?_⟩
  have hu₀n : |u₀ n| < t₀ / 4 := by simpa [Real.dist_eq] using hN n hn
  have hdiff : |u n - u₀ n| ≤ t₀ / 4 := by
    simpa [Real.norm_eq_abs] using
      (ZeroAtInftyContinuousMap.norm_coe_le_norm (u - u₀) n).trans hu
  have htri : |u n| ≤ |u₀ n| + |u n - u₀ n| := by
    simpa only [add_sub_cancel] using abs_add_le (u₀ n) (u n - u₀ n)
  have ht_pos : 0 < t := by linarith
  rw [abs_div, abs_of_pos ht_pos, div_le_one ht_pos]
  linarith

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} {s : Finset ι}
    {f : ι → α → ℝ} {g : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma exists_nat_kuiper_self_cutoff (u : C₀(ℕ, ℝ)) {t : ℝ} (ht : 0 < t) :
    ∃ N : ℕ, ∀ n ≥ N, |u n / t| ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_nat_kuiper_cutoff u ht
  exact ⟨N, hN u t (by rw [sub_self, norm_zero]; positivity) (by linarith)⟩

private lemma summable_kuiperPsi (u : C₀(ℕ, ℝ)) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ ↦ kuiperPsi (u n / t) := by
  obtain ⟨N, hN⟩ := exists_nat_kuiper_self_cutoff u ht
  exact summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦
    kuiperPsi_eq_zero_of_abs_le (hN n (not_lt.mp (Finset.mem_range.not.mp hn)))

private lemma tsum_kuiperPsi_eq_sum_range {u : C₀(ℕ, ℝ)} {t : ℝ} {N : ℕ}
    (hcut : ∀ n ≥ N, |u n / t| ≤ 1) :
    (∑' n : ℕ, kuiperPsi (u n / t)) = ∑ n ∈ Finset.range N, kuiperPsi (u n / t) :=
  tsum_eq_sum fun n hn ↦
    kuiperPsi_eq_zero_of_abs_le (hcut n (not_lt.mp (Finset.mem_range.not.mp hn)))

private lemma kuiperPsi_div_anti {r t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    kuiperPsi (r / t₂) ≤ kuiperPsi (r / t₁) := by
  have habs : |r / t₂| ≤ |r / t₁| := by
    rw [abs_div, abs_div, abs_of_pos ht₁, abs_of_pos (ht₁.trans_le hle)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) ht₁ hle
  dsimp [kuiperPsi]; gcongr

private lemma tsum_kuiperPsi_anti {u : C₀(ℕ, ℝ)} {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    (∑' n : ℕ, kuiperPsi (u n / t₂)) ≤ ∑' n : ℕ, kuiperPsi (u n / t₁) :=
  Summable.tsum_le_tsum (fun _ ↦ kuiperPsi_div_anti ht₁ hle)
    (summable_kuiperPsi u (ht₁.trans_le hle)) (summable_kuiperPsi u ht₁)

private lemma tsum_kuiperPsi_strictAnti {u : C₀(ℕ, ℝ)} {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (hlt : t₁ < t₂) (hpos : 0 < ∑' n : ℕ, kuiperPsi (u n / t₁)) :
    (∑' n : ℕ, kuiperPsi (u n / t₂)) < ∑' n : ℕ, kuiperPsi (u n / t₁) := by
  have ht₂ : 0 < t₂ := ht₁.trans hlt
  have hexists_pos : ∃ n₀ : ℕ, 0 < kuiperPsi (u n₀ / t₁) := by
    by_contra! hall
    have hzero (n : ℕ) : kuiperPsi (u n / t₁) = 0 := le_antisymm (hall n) (kuiperPsi_nonneg _)
    simp_rw [hzero] at hpos; simp at hpos
  obtain ⟨n₀, hn₀⟩ := hexists_pos
  have hgt1 : 1 < |u n₀ / t₁| := by
    by_contra hle; exact hn₀.ne' (kuiperPsi_eq_zero_of_abs_le (not_lt.mp hle))
  have hunz : 0 < |u n₀| := by
    rw [abs_div, abs_of_pos ht₁, one_lt_div ht₁] at hgt1; exact ht₁.trans hgt1
  have habs_lt : |u n₀ / t₂| < |u n₀ / t₁| := by
    rw [abs_div, abs_div, abs_of_pos ht₁, abs_of_pos ht₂]
    exact div_lt_div_of_pos_left hunz ht₁ hlt
  have hmax_lt : max (|u n₀ / t₂| - 1) 0 < max (|u n₀ / t₁| - 1) 0 := by
    rw [max_eq_left (by linarith : 0 ≤ |u n₀ / t₁| - 1)]; exact max_lt (by linarith) (by linarith)
  have hstrict : kuiperPsi (u n₀ / t₂) < kuiperPsi (u n₀ / t₁) := by
    dsimp [kuiperPsi]; nlinarith [le_max_right (|u n₀ / t₂| - 1) 0]
  exact Summable.tsum_lt_tsum (i := n₀) (fun _ ↦ kuiperPsi_div_anti ht₁ hlt.le) hstrict
    (summable_kuiperPsi u ht₂) (summable_kuiperPsi u ht₁)

private lemma exists_kuiper_level (u : C₀(ℕ, ℝ)) (hu : u ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ‖u‖ / 2 ≤ t ∧ t ≤ ‖u‖ ∧ (∑' n : ℕ, kuiperPsi (u n / t)) = 1 := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set a : ℝ := ‖u‖ / 2; set b : ℝ := ‖u‖
  have ha_pos : 0 < a := half_pos hu_pos
  have hab : a ≤ b := by dsimp [a, b]; linarith
  obtain ⟨N, hN⟩ := exists_nat_kuiper_cutoff u (t₀ := b) hu_pos
  let F : ℝ → ℝ := fun t ↦ ∑' n : ℕ, kuiperPsi (u n / t)
  have hF_eq (t : ℝ) (ht : a ≤ t) : F t = ∑ n ∈ Finset.range N, kuiperPsi (u n / t) :=
    tsum_kuiperPsi_eq_sum_range (hN u t (by rw [sub_self, norm_zero]; positivity) ht)
  have hF_cont : ContinuousOn F (Icc a b) := by
    refine ContinuousOn.congr (f := fun t ↦ ∑ n ∈ Finset.range N, kuiperPsi (u n / t))
      (fun t ht ↦ ContinuousAt.continuousWithinAt ?_) fun t ht ↦ hF_eq t ht.1
    exact tendsto_sum_finset fun n _ ↦ continuous_kuiperPsi.continuousAt.comp
      (continuousAt_const.div continuousAt_id (ha_pos.trans_le ht.1).ne')
  have hFb : F b = 0 := by
    have hzero (n : ℕ) : kuiperPsi (u n / b) = 0 := by
      apply kuiperPsi_eq_zero_of_abs_le
      rw [abs_div, abs_of_pos hu_pos, div_le_one hu_pos]
      simpa [Real.norm_eq_abs, b] using ZeroAtInftyContinuousMap.norm_coe_le_norm u n
    dsimp [F]; simp_rw [hzero]; simp
  have hFa : 1 ≤ F a := by
    obtain ⟨n₀, hn₀⟩ := ZeroAtInftyContinuousMap.exists_norm_coe_eq_norm u
    have hdiv : |u n₀ / a| = 2 := by
      rw [abs_div, abs_of_pos ha_pos, ← Real.norm_eq_abs, hn₀]
      dsimp [a]; field_simp [hu_pos.ne']
    have hterm : kuiperPsi (u n₀ / a) = 1 := by dsimp [kuiperPsi]; rw [hdiv]; norm_num
    exact hterm ▸ (summable_kuiperPsi u ha_pos).le_tsum n₀ fun _ _ ↦ kuiperPsi_nonneg _
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' hab hF_cont ⟨by linarith, hFa⟩
  exact ⟨t, ha_pos.trans_le ht_mem.1, ht_mem.1, ht_mem.2, ht_eq⟩

/-- **Kuiper's equivalent smooth gauge** on `C₀(ℕ, ℝ)`, equal to `0` at `0` and, for `u ≠ 0`,
equal to the unique `t > 0` satisfying `∑' n, max (|u n / t| - 1) 0 ^ 2 = 1`. -/
noncomputable def kuiperGauge (u : C₀(ℕ, ℝ)) : ℝ :=
  @dite ℝ (u = 0) (Classical.propDecidable _) (fun _ ↦ 0) fun h ↦ (exists_kuiper_level u h).choose

@[simp]
theorem kuiperGauge_zero : kuiperGauge 0 = 0 := by simp [kuiperGauge]

/-- `kuiperGauge u` is strictly positive for every nonzero `u : C₀(ℕ, ℝ)`. -/
theorem kuiperGauge_pos {u : C₀(ℕ, ℝ)} (hu : u ≠ 0) : 0 < kuiperGauge u := by
  simp only [kuiperGauge, hu, ↓reduceDIte]
  exact (exists_kuiper_level u hu).choose_spec.1

private lemma tsum_kuiperPsi_kuiperGauge {u : C₀(ℕ, ℝ)} (hu : u ≠ 0) :
    (∑' n : ℕ, kuiperPsi (u n / kuiperGauge u)) = 1 := by
  simp only [kuiperGauge, hu, ↓reduceDIte]
  exact (exists_kuiper_level u hu).choose_spec.2.2.2

/-- Lower equivalence bound `‖u‖ / 2 ≤ kuiperGauge u` on `C₀(ℕ, ℝ)`. -/
theorem half_norm_le_kuiperGauge (u : C₀(ℕ, ℝ)) : ‖u‖ / 2 ≤ kuiperGauge u := by
  by_cases hu : u = 0
  · simp [hu]
  · simp only [kuiperGauge, hu, ↓reduceDIte]; exact (exists_kuiper_level u hu).choose_spec.2.1

/-- Upper equivalence bound `kuiperGauge u ≤ ‖u‖` on `C₀(ℕ, ℝ)`. -/
theorem kuiperGauge_le_norm (u : C₀(ℕ, ℝ)) : kuiperGauge u ≤ ‖u‖ := by
  by_cases hu : u = 0
  · simp [hu]
  · simp only [kuiperGauge, hu, ↓reduceDIte]; exact (exists_kuiper_level u hu).choose_spec.2.2.1

private lemma kuiperGauge_nonneg (u : C₀(ℕ, ℝ)) : 0 ≤ kuiperGauge u :=
  (div_nonneg (norm_nonneg u) zero_le_two).trans (half_norm_le_kuiperGauge u)

private lemma kuiperGauge_eq_of_tsum_eq_one {u : C₀(ℕ, ℝ)} (hu : u ≠ 0) {t : ℝ} (ht : 0 < t)
    (htsum : (∑' n : ℕ, kuiperPsi (u n / t)) = 1) : kuiperGauge u = t := by
  have hp_pos : 0 < kuiperGauge u := kuiperGauge_pos hu
  have hp_sum := tsum_kuiperPsi_kuiperGauge hu
  rcases lt_trichotomy (kuiperGauge u) t with hlt | heq | hgt
  · exact absurd (tsum_kuiperPsi_strictAnti hp_pos hlt (hp_sum.symm ▸ zero_lt_one))
      (by rw [hp_sum, htsum]; exact lt_irrefl 1)
  · exact heq
  · exact absurd (tsum_kuiperPsi_strictAnti ht hgt (htsum.symm ▸ zero_lt_one))
      (by rw [hp_sum, htsum]; exact lt_irrefl 1)

/-- Positive homogeneity `kuiperGauge (c • u) = |c| * kuiperGauge u`. -/
theorem kuiperGauge_smul (c : ℝ) (u : C₀(ℕ, ℝ)) :
    kuiperGauge (c • u) = |c| * kuiperGauge u := by
  by_cases hc : c = 0
  · simp [hc]
  by_cases hu : u = 0
  · simp [hu]
  have hcu : c • u ≠ 0 := smul_ne_zero hc hu
  have hp_pos := kuiperGauge_pos hu
  refine kuiperGauge_eq_of_tsum_eq_one hcu (mul_pos (abs_pos.mpr hc) hp_pos) ?_
  have hterm (n : ℕ) : kuiperPsi ((c • u) n / (|c| * kuiperGauge u)) =
      kuiperPsi (u n / kuiperGauge u) := by
    dsimp [kuiperPsi]; congr 3
    change |c * u n / (|c| * kuiperGauge u)| = |u n / kuiperGauge u|
    rw [abs_div, abs_div, abs_mul, abs_mul, abs_abs, abs_of_pos hp_pos,
      mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]
  simp_rw [hterm]
  exact tsum_kuiperPsi_kuiperGauge hu

/-- Triangle inequality `kuiperGauge (u + v) ≤ kuiperGauge u + kuiperGauge v`. -/
theorem kuiperGauge_add_le (u v : C₀(ℕ, ℝ)) :
    kuiperGauge (u + v) ≤ kuiperGauge u + kuiperGauge v := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  by_cases huv : u + v = 0
  · simp [huv, add_nonneg (kuiperGauge_nonneg u) (kuiperGauge_nonneg v)]
  set pu := kuiperGauge u
  set pv := kuiperGauge v
  set T := pu + pv
  have hpu : 0 < pu := kuiperGauge_pos hu
  have hpv : 0 < pv := kuiperGauge_pos hv
  have hT : 0 < T := add_pos hpu hpv
  have hsum_le : (∑' n : ℕ, kuiperPsi ((u + v) n / T)) ≤ 1 := by
    have hterm (n : ℕ) : kuiperPsi ((u + v) n / T) ≤
        (pu / T) * kuiperPsi (u n / pu) + (pv / T) * kuiperPsi (v n / pv) := by
      have hcomb : (u + v) n / T = (pu / T) * (u n / pu) + (pv / T) * (v n / pv) := by
        change (u n + v n) / T = _; field_simp [hpu.ne', hpv.ne', hT.ne']
      rw [hcomb]
      exact kuiperPsi_convex_comb (by positivity) (by positivity)
        (by dsimp [T]; field_simp [hT.ne'])
    have hs₁ := (summable_kuiperPsi u hpu).mul_left (pu / T)
    have hs₂ := (summable_kuiperPsi v hpv).mul_left (pv / T)
    calc (∑' n : ℕ, kuiperPsi ((u + v) n / T))
        ≤ ∑' n : ℕ, ((pu / T) * kuiperPsi (u n / pu) + (pv / T) * kuiperPsi (v n / pv)) :=
          Summable.tsum_le_tsum hterm (summable_kuiperPsi (u + v) hT) (hs₁.add hs₂)
      _ = (pu / T) * 1 + (pv / T) * 1 := by
          rw [Summable.tsum_add hs₁ hs₂, tsum_mul_left, tsum_mul_left,
            tsum_kuiperPsi_kuiperGauge hu, tsum_kuiperPsi_kuiperGauge hv]
      _ = 1 := by dsimp [T]; field_simp [hT.ne']
  by_contra! hlt
  have hge1 : 1 ≤ ∑' n : ℕ, kuiperPsi ((u + v) n / T) :=
    tsum_kuiperPsi_kuiperGauge huv ▸ tsum_kuiperPsi_anti hT hlt.le
  have hstrict := tsum_kuiperPsi_strictAnti hT hlt (zero_lt_one.trans_le hge1)
  rw [tsum_kuiperPsi_kuiperGauge huv] at hstrict
  exact not_lt_of_ge hsum_le hstrict

private lemma abs_kuiperGauge_sub_le (u v : C₀(ℕ, ℝ)) :
    |kuiperGauge u - kuiperGauge v| ≤ ‖u - v‖ := by
  have h1 : kuiperGauge u ≤ kuiperGauge v + ‖u - v‖ := by
    have htri := kuiperGauge_add_le (u - v) v
    rw [sub_add_cancel] at htri
    linarith [kuiperGauge_le_norm (u - v)]
  have h2 : kuiperGauge v ≤ kuiperGauge u + ‖u - v‖ := by
    have htri := kuiperGauge_add_le (v - u) u
    rw [sub_add_cancel] at htri
    have hsymm : ‖v - u‖ = ‖u - v‖ := norm_sub_rev v u
    linarith [kuiperGauge_le_norm (v - u)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma continuous_kuiperGauge : Continuous kuiperGauge := by
  refine continuous_iff_continuousAt.mpr fun u₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds u₀ hε] with u hu
  rw [Real.dist_eq]
  exact (abs_kuiperGauge_sub_le u u₀).trans_lt (by simpa [dist_eq_norm] using hu)

private noncomputable def kuiperDenom (u : C₀(ℕ, ℝ)) : ℝ :=
  ∑' n : ℕ, (u n / kuiperGauge u) * kuiperPsiDeriv (u n / kuiperGauge u)

private lemma summable_abs_kuiperPsiDeriv {u : C₀(ℕ, ℝ)} (hu : u ≠ 0) :
    Summable fun n : ℕ ↦ |kuiperPsiDeriv (u n / kuiperGauge u)| := by
  obtain ⟨N, hN⟩ := exists_nat_kuiper_self_cutoff u (kuiperGauge_pos hu)
  refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
  rw [kuiperPsiDeriv_eq_zero_of_abs_le (hN n (not_lt.mp (Finset.mem_range.not.mp hn))), abs_zero]

private lemma kuiperDenom_eq_two_add_tsum {u : C₀(ℕ, ℝ)} (hu : u ≠ 0) :
    kuiperDenom u = 2 + ∑' n : ℕ, |kuiperPsiDeriv (u n / kuiperGauge u)| := by
  dsimp [kuiperDenom]; simp_rw [mul_kuiperPsiDeriv]
  have hs₁ := (summable_kuiperPsi u (kuiperGauge_pos hu)).mul_left 2
  rw [Summable.tsum_add hs₁ (summable_abs_kuiperPsiDeriv hu), tsum_mul_left,
    tsum_kuiperPsi_kuiperGauge hu, mul_one]

private lemma two_le_kuiperDenom {u : C₀(ℕ, ℝ)} (hu : u ≠ 0) : 2 ≤ kuiperDenom u := by
  rw [kuiperDenom_eq_two_add_tsum hu]
  have hnn : 0 ≤ ∑' n : ℕ, |kuiperPsiDeriv (u n / kuiperGauge u)| :=
    tsum_nonneg fun _ ↦ abs_nonneg _
  linarith

private lemma tsum_abs_kuiperPsiDeriv_le_denom {u : C₀(ℕ, ℝ)} (hu : u ≠ 0) :
    (∑' n : ℕ, |kuiperPsiDeriv (u n / kuiperGauge u)|) ≤ kuiperDenom u := by
  rw [kuiperDenom_eq_two_add_tsum hu]; linarith

private lemma summable_kuiperPsiDeriv_mul {u : C₀(ℕ, ℝ)} (hu : u ≠ 0) (v : C₀(ℕ, ℝ)) :
    Summable fun n : ℕ ↦ kuiperPsiDeriv (u n / kuiperGauge u) * v n := by
  refine Summable.of_norm_bounded ((summable_abs_kuiperPsiDeriv hu).mul_right ‖v‖) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using ZeroAtInftyContinuousMap.norm_coe_le_norm v n)
    (abs_nonneg _)

/-- **Kuiper's smooth gauge duality operator** on `C₀(ℕ, ℝ)`, mapping `0` to `0` and nonzero `u` to
`v ↦ (kuiperGauge u / kuiperDenom u) * ∑' n, kuiperPsiDeriv (u n / kuiperGauge u) * v n`. -/
noncomputable def kuiperDualOp (u : C₀(ℕ, ℝ)) : StrongDual ℝ C₀(ℕ, ℝ) :=
  @dite (StrongDual ℝ C₀(ℕ, ℝ)) (u = 0) (Classical.propDecidable _) (fun _ ↦ 0) fun hu ↦
    LinearMap.mkContinuous
      { toFun := fun v ↦
          (kuiperGauge u / kuiperDenom u) *
            ∑' n : ℕ, kuiperPsiDeriv (u n / kuiperGauge u) * v n
        map_add' := fun v₁ v₂ ↦ by
          change (kuiperGauge u / kuiperDenom u) *
              (∑' n : ℕ, kuiperPsiDeriv (u n / kuiperGauge u) * (v₁ n + v₂ n)) = _
          simp_rw [mul_add]
          rw [Summable.tsum_add (summable_kuiperPsiDeriv_mul hu v₁)
            (summable_kuiperPsiDeriv_mul hu v₂), mul_add]
        map_smul' := fun c v ↦ by
          change (kuiperGauge u / kuiperDenom u) *
              (∑' n : ℕ, kuiperPsiDeriv (u n / kuiperGauge u) * (c * v n)) =
            c * ((kuiperGauge u / kuiperDenom u) *
              ∑' n : ℕ, kuiperPsiDeriv (u n / kuiperGauge u) * v n)
          have heq : (fun n ↦ kuiperPsiDeriv (u n / kuiperGauge u) * (c * v n)) =
              fun n ↦ c * (kuiperPsiDeriv (u n / kuiperGauge u) * v n) :=
            funext fun _ ↦ by ring
          rw [heq, tsum_mul_left]; ring }
      ‖u‖ fun v ↦ by
        have hp_pos : 0 < kuiperGauge u := kuiperGauge_pos hu
        have hD_pos : 0 < kuiperDenom u := by linarith [two_le_kuiperDenom hu]
        change ‖(kuiperGauge u / kuiperDenom u) *
          ∑' n : ℕ, kuiperPsiDeriv (u n / kuiperGauge u) * v n‖ ≤ ‖u‖ * ‖v‖
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hp_pos hD_pos)]
        have hsum_bound : |∑' n : ℕ, kuiperPsiDeriv (u n / kuiperGauge u) * v n| ≤
            kuiperDenom u * ‖v‖ := by
          calc |∑' n : ℕ, kuiperPsiDeriv (u n / kuiperGauge u) * v n|
              ≤ ∑' n : ℕ, ‖kuiperPsiDeriv (u n / kuiperGauge u) * v n‖ := by
                simpa [Real.norm_eq_abs] using
                  norm_tsum_le_tsum_norm (summable_kuiperPsiDeriv_mul hu v).norm
            _ ≤ ∑' n : ℕ, (|kuiperPsiDeriv (u n / kuiperGauge u)| * ‖v‖) :=
                Summable.tsum_le_tsum (fun n ↦ by
                  rw [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using
                    ZeroAtInftyContinuousMap.norm_coe_le_norm v n) (abs_nonneg _))
                  (summable_kuiperPsiDeriv_mul hu v).norm
                  ((summable_abs_kuiperPsiDeriv hu).mul_right ‖v‖)
            _ ≤ kuiperDenom u * ‖v‖ := by
                rw [tsum_mul_right]
                exact mul_le_mul_of_nonneg_right (tsum_abs_kuiperPsiDeriv_le_denom hu)
                  (norm_nonneg v)
        calc (kuiperGauge u / kuiperDenom u) *
              |∑' n : ℕ, kuiperPsiDeriv (u n / kuiperGauge u) * v n|
            ≤ (kuiperGauge u / kuiperDenom u) * (kuiperDenom u * ‖v‖) :=
              mul_le_mul_of_nonneg_left hsum_bound (div_nonneg hp_pos.le hD_pos.le)
          _ = kuiperGauge u * ‖v‖ := by field_simp [hD_pos.ne']
          _ ≤ ‖u‖ * ‖v‖ := mul_le_mul_of_nonneg_right (kuiperGauge_le_norm u) (norm_nonneg v)

@[simp]
theorem kuiperDualOp_zero : kuiperDualOp 0 = 0 := by simp [kuiperDualOp]

private lemma kuiperDualOp_apply_of_ne_zero {u : C₀(ℕ, ℝ)} (hu : u ≠ 0) (v : C₀(ℕ, ℝ)) :
    kuiperDualOp u v = (kuiperGauge u / kuiperDenom u) *
      ∑' n : ℕ, kuiperPsiDeriv (u n / kuiperGauge u) * v n := by
  simp [kuiperDualOp, hu]

/-- Operator-norm bound `‖kuiperDualOp u‖ ≤ ‖u‖` for all `u : C₀(ℕ, ℝ)`. -/
theorem norm_kuiperDualOp_le (u : C₀(ℕ, ℝ)) : ‖kuiperDualOp u‖ ≤ ‖u‖ := by
  by_cases hu : u = 0
  · simp [hu]
  · simp only [kuiperDualOp, hu, ↓reduceDIte]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg u) _

/-- Diagonal identity `kuiperDualOp u u = kuiperGauge u ^ 2`. -/
theorem kuiperDualOp_apply_self (u : C₀(ℕ, ℝ)) :
    kuiperDualOp u u = kuiperGauge u ^ 2 := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [kuiperDualOp_apply_of_ne_zero hu]
    have hp_pos : 0 < kuiperGauge u := kuiperGauge_pos hu
    have hD_pos : 0 < kuiperDenom u := by linarith [two_le_kuiperDenom hu]
    have hterm : (fun n : ℕ ↦ kuiperPsiDeriv (u n / kuiperGauge u) * u n) = fun n : ℕ ↦
        kuiperGauge u * ((u n / kuiperGauge u) * kuiperPsiDeriv (u n / kuiperGauge u)) :=
      funext fun _ ↦ by field_simp [hp_pos.ne']
    rw [hterm, tsum_mul_left, ← kuiperDenom]
    field_simp [hD_pos.ne']

private lemma kuiperDualOp_apply_le_mul (w u : C₀(ℕ, ℝ)) :
    kuiperDualOp w u ≤ kuiperGauge w * kuiperGauge u := by
  by_cases hw : w = 0
  · simp [hw]
  by_cases hu : u = 0
  · simp [hu]
  set pw := kuiperGauge w
  set pu := kuiperGauge u
  have hpw : 0 < pw := kuiperGauge_pos hw
  have hpu : 0 < pu := kuiperGauge_pos hu
  have hD_pos : 0 < kuiperDenom w := by linarith [two_le_kuiperDenom hw]
  have hs_wu : Summable fun n : ℕ ↦ (1 / pu) * (kuiperPsiDeriv (w n / pw) * u n) :=
    (summable_kuiperPsiDeriv_mul hw u).mul_left (1 / pu)
  have hs_ww : Summable fun n : ℕ ↦ (w n / pw) * kuiperPsiDeriv (w n / pw) := by
    have h := (summable_kuiperPsiDeriv_mul hw w).mul_left (1 / pw)
    refine h.congr fun n ↦ ?_
    ring
  have hterm (n : ℕ) : (1 / pu) * (kuiperPsiDeriv (w n / pw) * u n) -
      (w n / pw) * kuiperPsiDeriv (w n / pw) ≤
      kuiperPsi (u n / pu) - kuiperPsi (w n / pw) := by
    have h := kuiperPsi_subgrad_nonneg (w n / pw) (u n / pu)
    have heq : kuiperPsiDeriv (w n / pw) * (u n / pu - w n / pw) =
        (1 / pu) * (kuiperPsiDeriv (w n / pw) * u n) -
          (w n / pw) * kuiperPsiDeriv (w n / pw) := by ring
    linarith
  have hsum_ineq := Summable.tsum_le_tsum hterm (hs_wu.sub hs_ww)
    ((summable_kuiperPsi u hpu).sub (summable_kuiperPsi w hpw))
  rw [Summable.tsum_sub hs_wu hs_ww, tsum_mul_left, ← kuiperDenom,
    Summable.tsum_sub (summable_kuiperPsi u hpu) (summable_kuiperPsi w hpw),
    tsum_kuiperPsi_kuiperGauge hu, tsum_kuiperPsi_kuiperGauge hw, sub_self] at hsum_ineq
  have hle_denom : ∑' n : ℕ, kuiperPsiDeriv (w n / pw) * u n ≤ kuiperDenom w * pu := by
    have h1 : (1 / pu) * ∑' n : ℕ, kuiperPsiDeriv (w n / pw) * u n ≤ kuiperDenom w := by linarith
    rwa [one_div, inv_mul_le_iff₀ hpu, mul_comm] at h1
  rw [kuiperDualOp_apply_of_ne_zero hw, div_mul_eq_mul_div, div_le_iff₀ hD_pos]
  nlinarith

/-- `kuiperDualOp` is monotone on `C₀(ℕ, ℝ)`. -/
theorem isMonotoneDualOp_kuiperDualOp : IsMonotoneDualOp kuiperDualOp :=
  isMonotoneDualOp_iff.mpr fun u w ↦ by
    have h1 := kuiperDualOp_apply_le_mul u w
    have h2 := kuiperDualOp_apply_le_mul w u
    simp only [sub_apply, map_sub, kuiperDualOp_apply_self]
    nlinarith [sq_nonneg (kuiperGauge u - kuiperGauge w)]

/-- `kuiperDualOp` is norm-to-norm continuous on `C₀(ℕ, ℝ)`. -/
theorem continuous_kuiperDualOp : Continuous kuiperDualOp := by
  refine continuous_iff_continuousAt.mpr fun u₀ ↦ ?_
  by_cases hu₀ : u₀ = 0
  · subst hu₀
    rw [ContinuousAt, kuiperDualOp_zero]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : C₀(ℕ, ℝ)) hε] with u hu
    rw [dist_zero_right]
    exact (norm_kuiperDualOp_le u).trans_lt (by simpa [dist_zero_right] using hu)
  · set t₀ : ℝ := kuiperGauge u₀
    have ht₀ : 0 < t₀ := kuiperGauge_pos hu₀
    obtain ⟨N, hN⟩ := exists_nat_kuiper_cutoff u₀ ht₀
    have hcut_u₀ := hN u₀ t₀ (by rw [sub_self, norm_zero]; positivity) (by linarith)
    let Dfin : C₀(ℕ, ℝ) → ℝ := fun u ↦
      ∑ n ∈ Finset.range N, (u n / kuiperGauge u) * kuiperPsiDeriv (u n / kuiperGauge u)
    let cTerm : ℕ → C₀(ℕ, ℝ) → ℝ := fun n u ↦
      (kuiperGauge u / Dfin u) * kuiperPsiDeriv (u n / kuiperGauge u)
    have hDfin_eq {w : C₀(ℕ, ℝ)} (hcw : ∀ n ≥ N, |w n / kuiperGauge w| ≤ 1) :
        Dfin w = kuiperDenom w := (tsum_eq_sum fun n hn ↦ by
      rw [kuiperPsiDeriv_eq_zero_of_abs_le (hcw n (not_lt.mp (Finset.mem_range.not.mp hn))),
        mul_zero]).symm
    have hcoord_cont (n : ℕ) : Continuous fun u : C₀(ℕ, ℝ) ↦ u n := by
      refine Metric.continuous_iff.mpr fun w ε hε ↦ ⟨ε, hε, fun z hz ↦ ?_⟩
      rw [dist_eq_norm] at hz; rw [Real.dist_eq]
      have hpt : |z n - w n| ≤ ‖z - w‖ := by
        simpa [Real.norm_eq_abs] using ZeroAtInftyContinuousMap.norm_coe_le_norm (z - w) n
      exact hpt.trans_lt hz
    have hquot_cont (n : ℕ) : ContinuousAt (fun u : C₀(ℕ, ℝ) ↦ u n / kuiperGauge u) u₀ :=
      (hcoord_cont n).continuousAt.div continuous_kuiperGauge.continuousAt ht₀.ne'
    have hDfin_cont : ContinuousAt Dfin u₀ := tendsto_sum_finset fun n _ ↦
      (hquot_cont n).mul (continuous_kuiperPsiDeriv.continuousAt.comp (hquot_cont n))
    have hDfin_nz : Dfin u₀ ≠ 0 := by rw [hDfin_eq hcut_u₀]; linarith [two_le_kuiperDenom hu₀]
    have hcTerm_cont (n : ℕ) : ContinuousAt (cTerm n) u₀ :=
      (continuous_kuiperGauge.continuousAt.div hDfin_cont hDfin_nz).mul
        (continuous_kuiperPsiDeriv.continuousAt.comp (hquot_cont n))
    have hsum_zero : Tendsto (fun u : C₀(ℕ, ℝ) ↦
        ∑ n ∈ Finset.range N, |cTerm n u - cTerm n u₀|) (𝓝 u₀) (𝓝 0) := by
      simpa using tendsto_sum_finset (s := Finset.range N) (g := fun _ ↦ 0) fun n _ ↦ by
        simpa using (((hcTerm_cont n).sub (continuousAt_const (y := cTerm n u₀))).abs).tendsto
    rw [ContinuousAt]
    refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_ hsum_zero)
    filter_upwards [Metric.ball_mem_nhds u₀ (by positivity : 0 < t₀ / 4)] with u hu_ball
    have hu_dist : ‖u - u₀‖ ≤ t₀ / 4 := by
      rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hu_ball).le
    have hpu_low : t₀ / 2 ≤ kuiperGauge u := by
      have hdiff := (abs_kuiperGauge_sub_le u u₀).trans hu_dist; rw [abs_le] at hdiff; linarith
    have hu_nz : u ≠ 0 := fun h0 ↦ by subst h0; simp only [kuiperGauge_zero] at hpu_low; linarith
    have hcut_u := hN u (kuiperGauge u) hu_dist hpu_low
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      fun v ↦ ?_
    have hv_eq {w : C₀(ℕ, ℝ)} (hw_nz : w ≠ 0) (hcw : ∀ n ≥ N, |w n / kuiperGauge w| ≤ 1) :
        kuiperDualOp w v = ∑ n ∈ Finset.range N, cTerm n w * v n := by
      rw [kuiperDualOp_apply_of_ne_zero hw_nz, ← hDfin_eq hcw]
      have htsum : (∑' n : ℕ, kuiperPsiDeriv (w n / kuiperGauge w) * v n) =
          ∑ n ∈ Finset.range N, kuiperPsiDeriv (w n / kuiperGauge w) * v n :=
        tsum_eq_sum fun n hn ↦ by
          rw [kuiperPsiDeriv_eq_zero_of_abs_le (hcw n (not_lt.mp (Finset.mem_range.not.mp hn))),
            zero_mul]
      rw [htsum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [cTerm]; ring
    rw [sub_apply, hv_eq hu_nz hcut_u, hv_eq hu₀ hcut_u₀, ← Finset.sum_sub_distrib,
      Real.norm_eq_abs]
    calc |∑ n ∈ Finset.range N, (cTerm n u * v n - cTerm n u₀ * v n)|
        ≤ ∑ n ∈ Finset.range N, |cTerm n u * v n - cTerm n u₀ * v n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range N, |cTerm n u - cTerm n u₀| * ‖v‖ := Finset.sum_le_sum fun n _ ↦ by
          rw [← sub_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using ZeroAtInftyContinuousMap.norm_coe_le_norm v n)
            (abs_nonneg _)
      _ = (∑ n ∈ Finset.range N, |cTerm n u - cTerm n u₀|) * ‖v‖ := (Finset.sum_mul _ _ _).symm

/-- `kuiperDualOp` is a bounded dual-valued operator on `C₀(ℕ, ℝ)`. -/
theorem isBoundedDualOp_kuiperDualOp : IsBoundedDualOp kuiperDualOp :=
  isBoundedDualOp_iff_forall_norm_le.mpr fun R hR ↦
    ⟨R, hR, fun u hu ↦ (norm_kuiperDualOp_le u).trans hu⟩

/-- `kuiperDualOp` is hemicontinuous on `C₀(ℕ, ℝ)`. -/
theorem isHemicontinuousOp_kuiperDualOp : IsHemicontinuousOp kuiperDualOp :=
  isHemicontinuousOp_of_continuous continuous_kuiperDualOp

/-- `kuiperDualOp` is pseudomonotone on `C₀(ℕ, ℝ)`. -/
theorem isPseudomonotoneOp_kuiperDualOp : IsPseudomonotoneOp kuiperDualOp :=
  isPseudomonotoneOp_of_bounded_hemicontinuous_monotone
    isBoundedDualOp_kuiperDualOp isHemicontinuousOp_kuiperDualOp isMonotoneDualOp_kuiperDualOp

/-- `kuiperDualOp` is coercive on `C₀(ℕ, ℝ)`. -/
theorem isCoerciveDualOp_kuiperDualOp : IsCoerciveDualOp kuiperDualOp := by
  refine isCoerciveDualOp_iff.mpr fun M ↦ ⟨max 1 (4 * max M 0), by positivity, fun u hu ↦ ?_⟩
  rw [kuiperDualOp_apply_self]
  have hp_low := half_norm_le_kuiperGauge u
  have h4M : 4 * M ≤ ‖u‖ := by
    linarith [(le_max_right 1 (4 * max M 0)).trans hu, le_max_left M 0]
  nlinarith [norm_nonneg u]

/-- `kuiperDualOp` is not surjective onto `StrongDual ℝ C₀(ℕ, ℝ)`. -/
theorem not_surjective_kuiperDualOp : ¬ Function.Surjective kuiperDualOp := by
  intro hsurj
  have hsum : Summable fun n : ℕ ↦ ‖(1 / 2 : ℝ) ^ (n + 1)‖ := by
    have hgeom := summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hgeom.mul_left (1 / 2))
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), pow_succ']
  let a : lp (fun _ : ℕ ↦ ℝ) 1 := ⟨fun n ↦ (1 / 2 : ℝ) ^ (n + 1), memℓp_gen (by simpa using hsum)⟩
  let f₀ : StrongDual ℝ C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ a
  obtain ⟨u, hu_eq⟩ := hsurj f₀
  have hf₀_pos (n : ℕ) : 0 < f₀ (ZeroAtInftyContinuousMap.single n 1) := by
    change 0 < ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ a (ZeroAtInftyContinuousMap.single n 1)
    rw [ZeroAtInftyContinuousMap.dualEquiv_apply_single, mul_one]
    exact pow_pos (by positivity : (0 : ℝ) < 1 / 2) (n + 1)
  by_cases hu : u = 0
  · subst hu; have h0 : kuiperDualOp 0 (ZeroAtInftyContinuousMap.single 0 1) = 0 := by simp
    rw [hu_eq] at h0; exact (hf₀_pos 0).ne' h0
  · obtain ⟨N, hN⟩ := exists_nat_kuiper_self_cutoff u (kuiperGauge_pos hu)
    have hval0 : kuiperDualOp u (ZeroAtInftyContinuousMap.single N 1) = 0 := by
      rw [kuiperDualOp_apply_of_ne_zero hu]
      have hterm (k : ℕ) :
          kuiperPsiDeriv (u k / kuiperGauge u) * ZeroAtInftyContinuousMap.single N (1 : ℝ) k =
            0 := by
        rw [ZeroAtInftyContinuousMap.single_apply]; split_ifs with hk
        · subst hk; rw [kuiperPsiDeriv_eq_zero_of_abs_le (hN k le_rfl), zero_mul]
        · rw [mul_zero]
      simp_rw [hterm]; simp
    rw [hu_eq] at hval0; exact (hf₀_pos N).ne' hval0

/-- On the non-reflexive Banach space `C₀(ℕ, ℝ)`, there exists a pseudomonotone coercive operator
into `StrongDual ℝ C₀(ℕ, ℝ)` that is not surjective. -/
theorem exists_banach_pseudomonotone_coercive_not_surjective :
    ∃ F : C₀(ℕ, ℝ) → StrongDual ℝ C₀(ℕ, ℝ),
      IsPseudomonotoneOp F ∧ IsCoerciveDualOp F ∧ ¬ Function.Surjective F :=
  ⟨kuiperDualOp, isPseudomonotoneOp_kuiperDualOp, isCoerciveDualOp_kuiperDualOp,
    not_surjective_kuiperDualOp⟩

/-- Consequence of Brézis–Browder surjectivity and Kuiper's gauge operator: the Banach space
`C₀(ℕ, ℝ)` is not reflexive. -/
theorem not_surjective_inclusionInDoubleDual_c0 :
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ C₀(ℕ, ℝ)) :=
  fun hrefl ↦ not_surjective_kuiperDualOp
    (surjective_of_isPseudomonotoneOp_of_isCoerciveDualOp hrefl
      isPseudomonotoneOp_kuiperDualOp isCoerciveDualOp_kuiperDualOp)

end CounterexampleTwo

/-! ### Pseudomonotone operator on `C₀(ℕ, ℝ)` failing weak convergence in `Y*` -/

section CounterexampleThree

private noncomputable def dyadicBump (k : ℕ) (t : ℝ) : ℝ :=
  max 0 (1 - (2 : ℝ) ^ (k + 2) * |t - (2 : ℝ)⁻¹ ^ k|)

private lemma continuous_dyadicBump (k : ℕ) : Continuous (dyadicBump k) := by
  unfold dyadicBump; fun_prop

private lemma dyadicBump_nonneg (k : ℕ) (t : ℝ) : 0 ≤ dyadicBump k t := le_max_left _ _

private lemma dyadicBump_le_one (k : ℕ) (t : ℝ) : dyadicBump k t ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

private lemma two_pow_add_two_mul_inv_pow (k : ℕ) :
    (2 : ℝ) ^ (k + 2) * (2 : ℝ)⁻¹ ^ k = 4 := by
  rw [pow_add, mul_assoc, mul_comm ((2 : ℝ) ^ 2), ← mul_assoc, ← mul_pow]
  norm_num

private lemma dyadicBump_zero (k : ℕ) : dyadicBump k 0 = 0 := by
  dsimp [dyadicBump]
  rw [zero_sub, abs_neg, abs_of_nonneg (by positivity), two_pow_add_two_mul_inv_pow]
  norm_num

private lemma dyadicBump_two_inv_pow (k : ℕ) : dyadicBump k ((2 : ℝ)⁻¹ ^ k) = 1 := by
  dsimp [dyadicBump]; simp

private lemma bounds_of_dyadicBump_ne_zero {k : ℕ} {t : ℝ} (hk : dyadicBump k t ≠ 0) :
    (3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ k < t ∧ t < (5 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ k := by
  have hpos : 0 < dyadicBump k t := lt_of_le_of_ne (dyadicBump_nonneg k t) hk.symm
  have hlt1 : (2 : ℝ) ^ (k + 2) * |t - (2 : ℝ)⁻¹ ^ k| < 1 := by
    dsimp [dyadicBump] at hpos
    have hlt := (lt_max_iff.mp hpos).resolve_left (lt_irrefl 0)
    linarith
  have h4 := two_pow_add_two_mul_inv_pow k
  have hlt_pow : (2 : ℝ) ^ (k + 2) * |t - (2 : ℝ)⁻¹ ^ k| <
      (2 : ℝ) ^ (k + 2) * ((2 : ℝ)⁻¹ ^ k / 4) := by
    calc (2 : ℝ) ^ (k + 2) * |t - (2 : ℝ)⁻¹ ^ k| < 1 := hlt1
      _ = (2 : ℝ) ^ (k + 2) * ((2 : ℝ)⁻¹ ^ k / 4) := by linarith
  have habs : |t - (2 : ℝ)⁻¹ ^ k| < (2 : ℝ)⁻¹ ^ k / 4 :=
    lt_of_mul_lt_mul_left hlt_pow (by positivity)
  rw [abs_lt] at habs
  exact ⟨by linarith, by linarith⟩

private lemma dyadicBump_eq_zero_of_ne {j k : ℕ} {t : ℝ} (hjk : j ≠ k)
    (hk : dyadicBump k t ≠ 0) : dyadicBump j t = 0 := by
  by_contra hj
  rcases hjk.lt_or_gt with hlt | hlt
  · have hstep : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ (j + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
    have hk_ub := (bounds_of_dyadicBump_ne_zero hk).2
    have hj_lb := (bounds_of_dyadicBump_ne_zero hj).1
    have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
    rw [pow_succ'] at hstep
    linarith
  · have hstep : (2 : ℝ)⁻¹ ^ j ≤ (2 : ℝ)⁻¹ ^ (k + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
    have hj_ub := (bounds_of_dyadicBump_ne_zero hj).2
    have hk_lb := (bounds_of_dyadicBump_ne_zero hk).1
    have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    rw [pow_succ'] at hstep
    linarith

private noncomputable def weakConvCoeff (u : C₀(ℕ, ℝ)) (k : ℕ) : ℝ :=
  dyadicBump k (u 0) * max 0 (1 - (2 : ℝ) ^ k * |u (k + 1)|)

private lemma weakConvCoeff_nonneg (u : C₀(ℕ, ℝ)) (k : ℕ) : 0 ≤ weakConvCoeff u k :=
  mul_nonneg (dyadicBump_nonneg k (u 0)) (le_max_left _ _)

private lemma weakConvCoeff_le_one (u : C₀(ℕ, ℝ)) (k : ℕ) : weakConvCoeff u k ≤ 1 := by
  have h1 : dyadicBump k (u 0) ≤ 1 := dyadicBump_le_one k (u 0)
  have h2 : max 0 (1 - (2 : ℝ) ^ k * |u (k + 1)|) ≤ 1 :=
    max_le zero_le_one (sub_le_self _ (by positivity))
  exact (mul_le_mul h1 h2 (le_max_left _ _) zero_le_one).trans_eq (one_mul 1)

private lemma weakConvCoeff_eq_zero_of_bump_zero {u : C₀(ℕ, ℝ)} {k : ℕ}
    (hk : dyadicBump k (u 0) = 0) : weakConvCoeff u k = 0 := by
  simp [weakConvCoeff, hk]

private lemma summable_weakConvCoeff_mul (u v : C₀(ℕ, ℝ)) :
    Summable fun k : ℕ ↦ weakConvCoeff u k * v (k + 1) := by
  by_cases h : ∃ k : ℕ, dyadicBump k (u 0) ≠ 0
  · obtain ⟨k, hk⟩ := h
    refine summable_of_ne_finset_zero (s := {k}) fun j hj ↦ ?_
    have hne : j ≠ k := by simpa [Finset.mem_singleton] using hj
    rw [weakConvCoeff_eq_zero_of_bump_zero (dyadicBump_eq_zero_of_ne hne hk), zero_mul]
  · push Not at h
    refine summable_of_ne_finset_zero (s := ∅) fun j _ ↦ ?_
    rw [weakConvCoeff_eq_zero_of_bump_zero (h j), zero_mul]

/-- Bounded pseudomonotone operator `F : C₀(ℕ, ℝ) → StrongDual ℝ C₀(ℕ, ℝ)` built from pairwise
disjoint dyadic bumps on `y 0` and coordinate projections onto `e_{k+1}^*`:
`F(u)(v) = ∑' k, dyadicBump k (u 0) * max 0 (1 - 2^k * |u (k + 1)|) * v (k + 1)`. -/
noncomputable def weakConvOp (u : C₀(ℕ, ℝ)) : StrongDual ℝ C₀(ℕ, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∑' k : ℕ, weakConvCoeff u k * v (k + 1)
      map_add' := fun v₁ v₂ ↦ by
        change (∑' k : ℕ, weakConvCoeff u k * (v₁ (k + 1) + v₂ (k + 1))) = _
        simp_rw [mul_add]
        exact Summable.tsum_add (summable_weakConvCoeff_mul u v₁) (summable_weakConvCoeff_mul u v₂)
      map_smul' := fun c v ↦ by
        change (∑' k : ℕ, weakConvCoeff u k * (c * v (k + 1))) =
          c * ∑' k : ℕ, weakConvCoeff u k * v (k + 1)
        have heq : (fun k : ℕ ↦ weakConvCoeff u k * (c * v (k + 1))) =
            fun k : ℕ ↦ c * (weakConvCoeff u k * v (k + 1)) := funext fun _ ↦ by ring
        rw [heq, tsum_mul_left] }
    1 fun v ↦ by
      rw [one_mul]
      change ‖∑' k : ℕ, weakConvCoeff u k * v (k + 1)‖ ≤ ‖v‖
      by_cases h : ∃ k : ℕ, dyadicBump k (u 0) ≠ 0
      · obtain ⟨k, hk⟩ := h
        have htsum : (∑' j : ℕ, weakConvCoeff u j * v (j + 1)) = weakConvCoeff u k * v (k + 1) :=
          tsum_eq_single k fun j hne ↦ by
            rw [weakConvCoeff_eq_zero_of_bump_zero (dyadicBump_eq_zero_of_ne hne hk), zero_mul]
        rw [htsum, Real.norm_eq_abs, abs_mul, abs_of_nonneg (weakConvCoeff_nonneg u k)]
        have hvn : |v (k + 1)| ≤ ‖v‖ := by
          simpa [Real.norm_eq_abs] using ZeroAtInftyContinuousMap.norm_coe_le_norm v (k + 1)
        exact (mul_le_mul (weakConvCoeff_le_one u k) hvn (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      · push Not at h
        have htsum : (∑' j : ℕ, weakConvCoeff u j * v (j + 1)) = 0 := by
          simp_rw [weakConvCoeff_eq_zero_of_bump_zero (h _), zero_mul, tsum_zero]
        rw [htsum, norm_zero]
        exact norm_nonneg v

private lemma weakConvOp_apply (u v : C₀(ℕ, ℝ)) :
    weakConvOp u v = ∑' k : ℕ, weakConvCoeff u k * v (k + 1) := by
  rfl

private lemma weakConvOp_apply_single_bump (u v : C₀(ℕ, ℝ)) {k : ℕ}
    (hk : dyadicBump k (u 0) ≠ 0) :
    weakConvOp u v = weakConvCoeff u k * v (k + 1) := by
  rw [weakConvOp_apply]
  exact tsum_eq_single k fun j hne ↦ by
    rw [weakConvCoeff_eq_zero_of_bump_zero (dyadicBump_eq_zero_of_ne hne hk), zero_mul]

private lemma weakConvOp_apply_of_all_zero (u v : C₀(ℕ, ℝ)) (h : ∀ k : ℕ, dyadicBump k (u 0) = 0) :
    weakConvOp u v = 0 := by
  rw [weakConvOp_apply]
  simp_rw [weakConvCoeff_eq_zero_of_bump_zero (h _), zero_mul, tsum_zero]

private lemma weakConvOp_eq_zero_of_zero_coord {u : C₀(ℕ, ℝ)} (hu0 : u 0 = 0) :
    weakConvOp u = 0 := by
  ext v; exact weakConvOp_apply_of_all_zero u v fun k ↦ hu0 ▸ dyadicBump_zero k

@[simp]
theorem weakConvOp_zero : weakConvOp 0 = 0 :=
  weakConvOp_eq_zero_of_zero_coord (by simp)

/-- Uniform operator-norm bound `‖weakConvOp u‖ ≤ 1` on `C₀(ℕ, ℝ)`. -/
theorem norm_weakConvOp_le (u : C₀(ℕ, ℝ)) : ‖weakConvOp u‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `weakConvOp` is a bounded dual-valued operator on `C₀(ℕ, ℝ)`. -/
theorem isBoundedDualOp_weakConvOp : IsBoundedDualOp weakConvOp :=
  isBoundedDualOp_iff_forall_norm_le.mpr fun _ _ ↦ ⟨1, zero_le_one, fun u _ ↦ norm_weakConvOp_le u⟩

private lemma dyadicBump_lt_cutoff_zero {t : ℝ} {K k : ℕ}
    (ht : |t| < (3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ K) (hk : k ≤ K) : dyadicBump k t = 0 := by
  by_contra hnz
  have hlb := (bounds_of_dyadicBump_ne_zero hnz).1
  have hpow : (2 : ℝ)⁻¹ ^ K ≤ (2 : ℝ)⁻¹ ^ k := pow_le_pow_of_le_one (by positivity) (by norm_num) hk
  have hle : |t| < (3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ k := lt_of_lt_of_le ht (by gcongr)
  linarith [le_abs_self t]

private lemma dyadicBump_ge_cutoff_zero {t c : ℝ} {K k : ℕ}
    (hK : (5 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ K < c) (ht : c ≤ |t|) (hk : K ≤ k) : dyadicBump k t = 0 := by
  by_contra hnz
  have ⟨hlb, hub⟩ := bounds_of_dyadicBump_ne_zero hnz
  have ht_pos : 0 < t := lt_trans (by positivity) hlb
  have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ K := pow_le_pow_of_le_one (by positivity) (by norm_num) hk
  rw [abs_of_pos ht_pos] at ht
  linarith

/-- `weakConvOp` is pseudomonotone on `C₀(ℕ, ℝ)`. -/
theorem isPseudomonotoneOp_weakConvOp : IsPseudomonotoneOp weakConvOp := by
  refine isPseudomonotoneOp_iff_tendsto_and_eval.mpr
    ⟨isBoundedDualOp_weakConvOp, fun y y₀ hweak _ ↦ ?_⟩
  have hcoord (m : ℕ) : Tendsto (fun n ↦ y n m) atTop (𝓝 (y₀ m)) := by
    simpa [ZeroAtInftyContinuousMap.evalCLM_apply] using
      tendsto_apply_of_tendsto_toWeakSpace hweak (ZeroAtInftyContinuousMap.evalCLM ℝ m)
  have hpow_lim : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  by_cases hy₀ : y₀ 0 = 0
  · have hFy₀ : weakConvOp y₀ = 0 := weakConvOp_eq_zero_of_zero_coord hy₀
    have hy₀_lim : Tendsto y₀ atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using y₀.tendsto_cofinite
    constructor
    · rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hpow_lim (ε / 2) (half_pos hε)
      obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hy₀_lim (ε / 2) (half_pos hε)
      let K : ℕ := max K₁ K₂
      have hK_pow : (2 : ℝ)⁻¹ ^ K < ε / 2 := by
        simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ K)] using
          hK₁ K (le_max_left K₁ K₂)
      have hK_y₀ : ∀ m ≥ K, |y₀ m| < ε / 2 := fun m hm ↦ by
        simpa [Real.dist_eq] using hK₂ m ((le_max_right K₁ K₂).trans hm)
      have h0_lim : Tendsto (fun n ↦ y n 0) atTop (𝓝 0) := hy₀ ▸ hcoord 0
      have h_ev := Metric.tendsto_atTop.mp h0_lim ((3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ K) (by positivity)
      rw [Filter.eventually_atTop]
      obtain ⟨N, hN⟩ := h_ev
      refine ⟨N, fun n hn ↦ ?_⟩
      have hyn0 : |y n 0| < (3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ K := by
        simpa [Real.dist_eq] using hN n hn
      rw [Real.dist_eq, sub_zero]
      by_cases hex : ∃ k : ℕ, dyadicBump k (y n 0) ≠ 0
      · obtain ⟨k, hk⟩ := hex
        have hk_gt : K < k := by
          by_contra! hle
          exact hk (dyadicBump_lt_cutoff_zero hyn0 hle)
        have hpow_k : (2 : ℝ)⁻¹ ^ k < ε / 2 :=
          (pow_le_pow_of_le_one (by positivity) (by norm_num) hk_gt.le).trans_lt hK_pow
        have hy₀_k : |y₀ (k + 1)| < ε / 2 := hK_y₀ (k + 1) (by omega)
        rw [weakConvOp_apply_single_bump (y n) (y n - y₀) hk, abs_mul,
          abs_of_nonneg (weakConvCoeff_nonneg (y n) k)]
        change weakConvCoeff (y n) k * |(y n) (k + 1) - y₀ (k + 1)| < ε
        by_cases hcut : 1 ≤ (2 : ℝ) ^ k * |(y n) (k + 1)|
        · have hcoeff0 : weakConvCoeff (y n) k = 0 := by
            dsimp [weakConvCoeff]; rw [max_eq_left (by linarith), mul_zero]
          rw [hcoeff0, zero_mul]; exact hε
        · push Not at hcut
          have hynk : |(y n) (k + 1)| < (2 : ℝ)⁻¹ ^ k := by
            have h1 : (2 : ℝ) ^ k * |(y n) (k + 1)| < (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k := by
              rwa [← mul_pow, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_pow]
            exact lt_of_mul_lt_mul_left h1 (by positivity)
          have hdiff : |(y n) (k + 1) - y₀ (k + 1)| < ε := by
            have htri := abs_sub ((y n) (k + 1)) (y₀ (k + 1))
            linarith
          calc weakConvCoeff (y n) k * |(y n) (k + 1) - y₀ (k + 1)|
              ≤ 1 * |(y n) (k + 1) - y₀ (k + 1)| :=
                mul_le_mul_of_nonneg_right (weakConvCoeff_le_one (y n) k) (abs_nonneg _)
            _ < ε := by linarith
      · push Not at hex
        rw [weakConvOp_apply_of_all_zero (y n) (y n - y₀) hex, abs_zero]; exact hε
    · intro z
      rw [hFy₀, zero_apply, Metric.tendsto_nhds]
      intro ε hε
      have hz_lim : Tendsto z atTop (𝓝 0) := by
        simpa [Nat.cofinite_eq_atTop] using z.tendsto_cofinite
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hz_lim ε hε
      have h0_lim : Tendsto (fun n ↦ y n 0) atTop (𝓝 0) := hy₀ ▸ hcoord 0
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0_lim ((3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ K) (by positivity)
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      have hyn0 : |y n 0| < (3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ K := by
        simpa [Real.dist_eq] using hN n hn
      rw [Real.dist_eq, sub_zero]
      by_cases hex : ∃ k : ℕ, dyadicBump k (y n 0) ≠ 0
      · obtain ⟨k, hk⟩ := hex
        have hk_gt : K < k := by
          by_contra! hle
          exact hk (dyadicBump_lt_cutoff_zero hyn0 hle)
        have hzk : |z (k + 1)| < ε := by simpa [Real.dist_eq] using hK (k + 1) (by omega)
        rw [weakConvOp_apply_single_bump (y n) z hk, abs_mul,
          abs_of_nonneg (weakConvCoeff_nonneg (y n) k)]
        calc weakConvCoeff (y n) k * |z (k + 1)| ≤ 1 * |z (k + 1)| :=
              mul_le_mul_of_nonneg_right (weakConvCoeff_le_one (y n) k) (abs_nonneg _)
          _ < ε := by linarith
      · push Not at hex
        rw [weakConvOp_apply_of_all_zero (y n) z hex, abs_zero]; exact hε
  · have hc_pos : 0 < |y₀ 0| / 2 := half_pos (abs_pos.mpr hy₀)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hpow_lim (4 / 5 * (|y₀ 0| / 2)) (by positivity)
    have hK_pow : (5 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ K < |y₀ 0| / 2 := by
      have hk := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
      linarith
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hcoord 0) (|y₀ 0| / 2) hc_pos
    have hy_norm_bdd : Tendsto (fun n ↦ ‖weakConvOp (y n) - weakConvOp y₀‖) atTop (𝓝 0) := by
      have hcoeff_cont (k : ℕ) :
          Tendsto (fun n ↦ weakConvCoeff (y n) k) atTop (𝓝 (weakConvCoeff y₀ k)) := by
        have h1 := ((continuous_dyadicBump k).tendsto (y₀ 0)).comp (hcoord 0)
        have h2 : Tendsto (fun n ↦ max (0 : ℝ) (1 - (2 : ℝ) ^ k * |y n (k + 1)|)) atTop
            (𝓝 (max 0 (1 - (2 : ℝ) ^ k * |y₀ (k + 1)|))) :=
          ((continuous_const.max (continuous_const.sub (continuous_const.mul
            continuous_abs))).tendsto (y₀ (k + 1))).comp (hcoord (k + 1))
        exact h1.mul h2
      have hsum_lim : Tendsto (fun n ↦
          ∑ k ∈ Finset.range K, |weakConvCoeff (y n) k - weakConvCoeff y₀ k|) atTop (𝓝 0) := by
        simpa using tendsto_sum_finset (s := Finset.range K) (g := fun _ ↦ 0) fun k _ ↦ by
          simpa using ((hcoeff_cont k).sub_const (weakConvCoeff y₀ k)).abs
      refine squeeze_zero_norm' ?_ hsum_lim
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hyn_low : |y₀ 0| / 2 ≤ |y n 0| := by
        have hdist : |y n 0 - y₀ 0| < |y₀ 0| / 2 := by simpa [Real.dist_eq] using hN n hn
        have htri := abs_sub_abs_le_abs_sub (y₀ 0) (y n 0)
        rw [abs_sub_comm] at htri
        linarith
      have hsum_eq (u : C₀(ℕ, ℝ)) (hu_low : |y₀ 0| / 2 ≤ |u 0|) (v : C₀(ℕ, ℝ)) :
          weakConvOp u v = ∑ k ∈ Finset.range K, weakConvCoeff u k * v (k + 1) := by
        rw [weakConvOp_apply]
        exact tsum_eq_sum fun k hk ↦ by
          have hk' : K ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
          rw [weakConvCoeff_eq_zero_of_bump_zero (dyadicBump_ge_cutoff_zero hK_pow hu_low hk'),
            zero_mul]
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      refine ContinuousLinearMap.opNorm_le_bound _
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun v ↦ ?_
      rw [sub_apply, hsum_eq (y n) hyn_low v, hsum_eq y₀ (by linarith [abs_nonneg (y₀ 0)]) v,
        ← Finset.sum_sub_distrib, Real.norm_eq_abs]
      calc |∑ k ∈ Finset.range K, (weakConvCoeff (y n) k * v (k + 1) -
              weakConvCoeff y₀ k * v (k + 1))|
          ≤ ∑ k ∈ Finset.range K, |weakConvCoeff (y n) k * v (k + 1) -
              weakConvCoeff y₀ k * v (k + 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range K, |weakConvCoeff (y n) k - weakConvCoeff y₀ k| * ‖v‖ :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [← sub_mul, abs_mul]
              exact mul_le_mul_of_nonneg_left
                (by simpa [Real.norm_eq_abs] using
                  ZeroAtInftyContinuousMap.norm_coe_le_norm v (k + 1)) (abs_nonneg _)
        _ = (∑ k ∈ Finset.range K, |weakConvCoeff (y n) k - weakConvCoeff y₀ k|) * ‖v‖ :=
            (Finset.sum_mul _ _ _).symm
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hweak.isBounded_range_of_toWeakSpace
    constructor
    · have h1 : Tendsto (fun n ↦ (weakConvOp (y n) - weakConvOp y₀) (y n - y₀)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n ↦ ?_)
          (by simpa using hy_norm_bdd.mul_const (max R 0 + ‖y₀‖))
        calc ‖(weakConvOp (y n) - weakConvOp y₀) (y n - y₀)‖
            ≤ ‖weakConvOp (y n) - weakConvOp y₀‖ * ‖y n - y₀‖ :=
              (weakConvOp (y n) - weakConvOp y₀).le_opNorm _
          _ ≤ ‖weakConvOp (y n) - weakConvOp y₀‖ * (max R 0 + ‖y₀‖) := by
              gcongr
              calc ‖y n - y₀‖ ≤ ‖y n‖ + ‖y₀‖ := norm_sub_le _ _
                _ ≤ max R 0 + ‖y₀‖ :=
                    add_le_add_left ((hR (y n) (mem_range_self n)).trans (le_max_left R 0)) _
      have h2 : Tendsto (fun n ↦ weakConvOp y₀ (y n - y₀)) atTop (𝓝 0) := by
        simpa using tendsto_apply_sub_of_tendsto_toWeakSpace y₀ hweak (weakConvOp y₀)
      simpa using h1.add h2
    · intro z
      refine tendsto_sub_nhds_zero_iff.mp <|
        squeeze_zero_norm (fun n ↦ ?_) (by simpa using hy_norm_bdd.mul_const ‖z‖)
      simpa only [sub_apply] using (weakConvOp (y n) - weakConvOp y₀).le_opNorm z

private noncomputable def dualSumFunctional : StrongDual ℝ (StrongDual ℝ C₀(ℕ, ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ∑' m : ℕ, φ (ZeroAtInftyContinuousMap.single m 1)
      map_add' := fun φ ψ ↦ by
        have hφ := Summable.of_norm (ZeroAtInftyContinuousMap.summable_norm_apply_single_one φ)
        have hψ := Summable.of_norm (ZeroAtInftyContinuousMap.summable_norm_apply_single_one ψ)
        simpa only [add_apply] using Summable.tsum_add hφ hψ
      map_smul' := fun c φ ↦ by
        change (∑' m : ℕ, c * φ (ZeroAtInftyContinuousMap.single m 1)) =
          c * ∑' m : ℕ, φ (ZeroAtInftyContinuousMap.single m 1)
        rw [tsum_mul_left] }
    1 fun φ ↦ by
      rw [one_mul]
      have hφ := Summable.of_norm (ZeroAtInftyContinuousMap.summable_norm_apply_single_one φ)
      calc ‖∑' m : ℕ, φ (ZeroAtInftyContinuousMap.single m 1)‖
          ≤ ∑' m : ℕ, ‖φ (ZeroAtInftyContinuousMap.single m 1)‖ := norm_tsum_le_tsum_norm hφ.norm
        _ = ‖φ‖ := (ZeroAtInftyContinuousMap.norm_eq_tsum_norm_apply_single_one φ).symm

/-- On the non-reflexive Banach space `C₀(ℕ, ℝ)`, there exist a bounded pseudomonotone operator `F`
and a sequence `y n ⇀ y₀` with `limsup ⟨F (y n), y n - y₀⟩ ≤ 0` such that `F (y n)` fails to
converge weakly in `StrongDual ℝ C₀(ℕ, ℝ)` to `F y₀`. -/
theorem exists_banach_pseudomonotone_not_tendsto_toWeakSpace_dual :
    ∃ (F : C₀(ℕ, ℝ) → StrongDual ℝ C₀(ℕ, ℝ)) (y : ℕ → C₀(ℕ, ℝ)) (y₀ : C₀(ℕ, ℝ)),
      IsPseudomonotoneOp F ∧
        Tendsto (fun n ↦ toWeakSpace ℝ C₀(ℕ, ℝ) (y n)) atTop (𝓝 (toWeakSpace ℝ C₀(ℕ, ℝ) y₀)) ∧
        Filter.limsup (fun n ↦ ((F (y n) (y n - y₀) : ℝ) : EReal)) atTop ≤ 0 ∧
        ¬ Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ C₀(ℕ, ℝ)) (F (y n))) atTop
            (𝓝 (toWeakSpace ℝ (StrongDual ℝ C₀(ℕ, ℝ)) (F y₀))) := by
  let y : ℕ → C₀(ℕ, ℝ) := fun n ↦ ZeroAtInftyContinuousMap.single 0 ((2 : ℝ)⁻¹ ^ n)
  have hy_norm : Tendsto (fun n ↦ ‖y n‖) atTop (𝓝 0) := by
    simp only [y, ZeroAtInftyContinuousMap.norm_single, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ _)]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hy_str : Tendsto y atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hy_norm
  have hy_weak : Tendsto (fun n ↦ toWeakSpace ℝ C₀(ℕ, ℝ) (y n)) atTop
      (𝓝 (toWeakSpace ℝ C₀(ℕ, ℝ) 0)) :=
    ((toWeakSpaceCLM ℝ C₀(ℕ, ℝ)).continuous.tendsto 0).comp hy_str
  have hy0 (n : ℕ) : y n 0 = (2 : ℝ)⁻¹ ^ n := by
    simp [y, ZeroAtInftyContinuousMap.single_eq_same]
  have hy_succ (n : ℕ) : y n (n + 1) = 0 := by
    simp [y, ZeroAtInftyContinuousMap.single_apply]
  have hFn_eval (n : ℕ) (v : C₀(ℕ, ℝ)) : weakConvOp (y n) v = v (n + 1) := by
    have hbnz : dyadicBump n (y n 0) ≠ 0 := by
      rw [hy0 n, dyadicBump_two_inv_pow n]; exact one_ne_zero
    rw [weakConvOp_apply_single_bump (y n) v hbnz]
    have hcoeff : weakConvCoeff (y n) n = 1 := by
      dsimp [weakConvCoeff]; rw [hy0 n, dyadicBump_two_inv_pow n, hy_succ n]; simp
    rw [hcoeff, one_mul]
  have hdiag : Filter.limsup (fun n ↦ ((weakConvOp (y n) (y n - 0) : ℝ) : EReal)) atTop ≤ 0 := by
    have hzero (n : ℕ) : weakConvOp (y n) (y n - 0) = 0 := by
      rw [sub_zero, hFn_eval n (y n), hy_succ n]
    simp_rw [hzero]; simp
  refine ⟨weakConvOp, y, 0, isPseudomonotoneOp_weakConvOp, hy_weak, hdiag, fun hweak_dual ↦ ?_⟩
  have hPhi := tendsto_apply_of_tendsto_toWeakSpace hweak_dual dualSumFunctional
  have h1 (n : ℕ) : dualSumFunctional (weakConvOp (y n)) = 1 := by
    change (∑' m : ℕ, weakConvOp (y n) (ZeroAtInftyContinuousMap.single m 1)) = 1
    simp_rw [hFn_eval n, ZeroAtInftyContinuousMap.single_apply]
    exact (tsum_eq_single (n + 1) fun m hm ↦ by simp [Ne.symm hm]).trans (by simp)
  have h0 : dualSumFunctional (weakConvOp 0) = 0 := by
    change (∑' m : ℕ, weakConvOp 0 (ZeroAtInftyContinuousMap.single m 1)) = 0
    simp
  simp_rw [h1, h0] at hPhi
  exact one_ne_zero (tendsto_const_nhds_iff.mp hPhi)

end CounterexampleThree

end Papers.arxiv_2309_08458
