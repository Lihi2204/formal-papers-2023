module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shannon Starr, Erik Wu, "Online minimum
   search for Brownian motion and the Cauchy process: Multiple approaches", arXiv:2312.17705,
   https://arxiv.org/abs/2312.17705. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17705.SearchMethods

/-!
# Iterative Golden Section Search with Value-Difference Stopping Rule

This module formalizes the `ε`-stopping criterion for Iterative Golden Section Search described in
Section 2.2 of Starr and Wu (2023) (`mainNew.tex:240-242`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* `gssStopCond`: on step `k`, if `f(t₁^(k)) ≤ f(t₂^(k))` then `|f(t₃^(k)) - f(t₃^(k+1))| < ε`,
  and if `f(t₁^(k)) > f(t₂^(k))` then `|f(t₀^(k)) - f(t₀^(k+1))| < ε`;
* `exists_gssStopCond_of_continuousOn`: every continuous function on `[a, b]` satisfies the stopping
  condition after finitely many steps for any `ε > 0`;
* `gssStoppingTime` and `iteratedGssEpsEstimate`: the adaptive `ε`-stopped Iterative GSS
  estimator over `2 ^ m` dyadic subintervals of `[0, 1]`, together with its mesh accuracy bound and
  convergence to the global minimum on `[0, 1]` as `m → ∞`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_17705

open Filter Set
open scoped Topology goldenRatio

/-- Value-difference stopping criterion (`mainNew.tex:242`) for Golden Section Search on `[a, b]`
at step `k` with tolerance `ε`: if `f(t₁^(k)) ≤ f(t₂^(k))`, stop when
`|f(t₃^(k)) - f(t₃^(k+1))| < ε`; otherwise stop when `|f(t₀^(k)) - f(t₀^(k+1))| < ε`. -/
def gssStopCond (f : ℝ → ℝ) (a b ε : ℝ) (k : ℕ) : Prop :=
  (f (gssLeftPoint (gssIter f a b k).1 (gssIter f a b k).2) ≤
      f (gssRightPoint (gssIter f a b k).1 (gssIter f a b k).2) →
    |f (gssIter f a b k).2 - f (gssIter f a b (k + 1)).2| < ε) ∧
  (f (gssRightPoint (gssIter f a b k).1 (gssIter f a b k).2) <
      f (gssLeftPoint (gssIter f a b k).1 (gssIter f a b k).2) →
    |f (gssIter f a b k).1 - f (gssIter f a b (k + 1)).1| < ε)

/-- Definitional unfolding of `gssStopCond`. -/
theorem gssStopCond_def (f : ℝ → ℝ) (a b ε : ℝ) (k : ℕ) :
    gssStopCond f a b ε k ↔
      (f (gssLeftPoint (gssIter f a b k).1 (gssIter f a b k).2) ≤
          f (gssRightPoint (gssIter f a b k).1 (gssIter f a b k).2) →
        |f (gssIter f a b k).2 - f (gssIter f a b (k + 1)).2| < ε) ∧
      (f (gssRightPoint (gssIter f a b k).1 (gssIter f a b k).2) <
          f (gssLeftPoint (gssIter f a b k).1 (gssIter f a b k).2) →
        |f (gssIter f a b k).1 - f (gssIter f a b (k + 1)).1| < ε) := by rfl

/-- Equivalent single-inequality characterization of `gssStopCond`: the non-moving endpoint
contributes `0`, so the condition holds iff the moving endpoint's value changes by `< ε`. -/
theorem gssStopCond_iff_abs_endpoints (f : ℝ → ℝ) (a b ε : ℝ) (k : ℕ) :
    gssStopCond f a b ε k ↔
      |f (gssIter f a b k).1 - f (gssIter f a b (k + 1)).1| < ε ∧
        |f (gssIter f a b k).2 - f (gssIter f a b (k + 1)).2| < ε := by
  rw [gssStopCond_def, gssIter_succ, gssStep_def]
  split_ifs with h
  · constructor
    · intro hcond
      refine ⟨?_, hcond.1 h⟩
      simpa only [sub_self, abs_zero] using (abs_nonneg _).trans_lt (hcond.1 h)
    · intro ⟨_, h2⟩
      exact ⟨fun _ ↦ h2, fun hlt ↦ absurd h hlt.not_ge⟩
  · have hlt : f (gssRightPoint (gssIter f a b k).1 (gssIter f a b k).2) <
        f (gssLeftPoint (gssIter f a b k).1 (gssIter f a b k).2) := lt_of_not_ge h
    constructor
    · intro hcond
      refine ⟨hcond.2 hlt, ?_⟩
      simpa only [sub_self, abs_zero] using (abs_nonneg _).trans_lt (hcond.2 hlt)
    · intro ⟨h1, _⟩
      exact ⟨fun hle ↦ absurd hle hlt.not_ge, fun _ ↦ h1⟩

/-- Every continuous function on `[a, b]` reaches `gssStopCond f a b ε k` in finitely many steps
for any `ε > 0`. -/
theorem exists_gssStopCond_of_continuousOn {f : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hε : 0 < ε) :
    ∃ k : ℕ, gssStopCond f a b ε k := by
  have hunif : UniformContinuousOn f (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  have hphi_lt : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ (by linarith : (0 : ℝ) < b - a + 1))
    hphi_lt
  refine ⟨k, (gssStopCond_iff_abs_endpoints f a b ε k).mpr ?_⟩
  have hsub_k := gssIter_subinterval f hab k
  have hsub_k1 := gssIter_subinterval f hab (k + 1)
  have hlen : (gssIter f a b k).2 - (gssIter f a b k).1 = (b - a) * φ⁻¹ ^ k := by
    rw [gssIter_length, div_eq_mul_inv, inv_pow]
  have hstep_le : (gssIter f a b k).1 ≤ (gssIter f a b (k + 1)).1 ∧
      (gssIter f a b (k + 1)).2 ≤ (gssIter f a b k).2 := by
    rw [gssIter_succ, gssStep_def]
    split_ifs
    · exact ⟨le_rfl, gssRightPoint_le hsub_k.2.1⟩
    · exact ⟨le_gssLeftPoint hsub_k.2.1, le_rfl⟩
  have hbound : (b - a) * φ⁻¹ ^ k < δ := by
    have hk_le : (b - a) * φ⁻¹ ^ k ≤ (b - a + 1) * φ⁻¹ ^ k :=
      mul_le_mul_of_nonneg_right (by linarith)
        (pow_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le) _)
    exact hk_le.trans_lt (by
      rw [mul_comm]
      exact (lt_div_iff₀ (by linarith : 0 < b - a + 1)).mp hk)
  have hdist1 : dist (gssIter f a b k).1 (gssIter f a b (k + 1)).1 < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hsub_k1.2.1, hstep_le.1, hstep_le.2, hlen, hbound]
  have hdist2 : dist (gssIter f a b k).2 (gssIter f a b (k + 1)).2 < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hsub_k1.2.1, hstep_le.1, hstep_le.2, hlen, hbound]
  have h1 : |f (gssIter f a b k).1 - f (gssIter f a b (k + 1)).1| < ε := by
    simpa only [Real.dist_eq] using hδ_unif _ ⟨hsub_k.1, hsub_k.2.1.trans hsub_k.2.2⟩
      _ ⟨hsub_k1.1, hsub_k1.2.1.trans hsub_k1.2.2⟩ hdist1
  have h2 : |f (gssIter f a b k).2 - f (gssIter f a b (k + 1)).2| < ε := by
    simpa only [Real.dist_eq] using hδ_unif _ ⟨hsub_k.1.trans hsub_k.2.1, hsub_k.2.2⟩
      _ ⟨hsub_k1.1.trans hsub_k1.2.1, hsub_k1.2.2⟩ hdist2
  exact ⟨h1, h2⟩

/-- First GSS step index `k` satisfying `gssStopCond f a b ε k` (guarded to `0` if `a > b`,
`f` is discontinuous on `[a, b]`, or `ε ≤ 0`). -/
def gssStoppingTime (f : ℝ → ℝ) (a b ε : ℝ) : ℕ :=
  @dite ℕ (a ≤ b ∧ ContinuousOn f (Set.Icc a b) ∧ 0 < ε) (Classical.propDecidable _)
    (fun h ↦ @Nat.find (gssStopCond f a b ε) (Classical.decPred _)
      (exists_gssStopCond_of_continuousOn h.1 h.2.1 h.2.2))
    (fun _ ↦ 0)

theorem gssStoppingTime_def (f : ℝ → ℝ) (a b ε : ℝ) :
    gssStoppingTime f a b ε =
      @dite ℕ (a ≤ b ∧ ContinuousOn f (Set.Icc a b) ∧ 0 < ε) (Classical.propDecidable _)
        (fun h ↦ @Nat.find (gssStopCond f a b ε) (Classical.decPred _)
          (exists_gssStopCond_of_continuousOn h.1 h.2.1 h.2.2))
        (fun _ ↦ 0) := by rfl

/-- When `a ≤ b`, `f` is continuous on `[a, b]`, and `0 < ε`, `gssStoppingTime f a b ε` satisfies
the stopping condition `gssStopCond`. -/
theorem gssStopCond_gssStoppingTime {f : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hε : 0 < ε) :
    gssStopCond f a b ε (gssStoppingTime f a b ε) := by
  have h : a ≤ b ∧ ContinuousOn f (Set.Icc a b) ∧ 0 < ε := ⟨hab, hf, hε⟩
  rw [gssStoppingTime_def]
  split_ifs
  exact @Nat.find_spec (gssStopCond f a b ε) (Classical.decPred _)
    (exists_gssStopCond_of_continuousOn h.1 h.2.1 h.2.2)

/-- No strictly earlier step satisfies `gssStopCond` before `gssStoppingTime f a b ε`. -/
theorem not_gssStopCond_of_lt_gssStoppingTime {f : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hε : 0 < ε) {j : ℕ}
    (hj : j < gssStoppingTime f a b ε) :
    ¬ gssStopCond f a b ε j := by
  have h : a ≤ b ∧ ContinuousOn f (Set.Icc a b) ∧ 0 < ε := ⟨hab, hf, hε⟩
  rw [gssStoppingTime_def] at hj
  split_ifs at hj
  exact @Nat.find_min (gssStopCond f a b ε) (Classical.decPred _)
    (exists_gssStopCond_of_continuousOn h.1 h.2.1 h.2.2) j hj

/-- Running minimum of `f 0`, `f 1`, and the first `k` `ε`-stopped Golden Section Search
subinterval midpoints at dyadic scale `2 ^ (-m)`. -/
def subintervalGssEpsMin (f : ℝ → ℝ) (m : ℕ) (ε : ℝ) : ℕ → ℝ
  | 0 => min (f 0) (f 1)
  | k + 1 =>
      let a : ℝ := (k : ℝ) / (2 : ℝ) ^ m
      let b : ℝ := ((k : ℝ) + 1) / (2 : ℝ) ^ m
      min (subintervalGssEpsMin f m ε k) (f (gssMidpoint f a b (gssStoppingTime f a b ε)))

@[simp]
theorem subintervalGssEpsMin_zero (f : ℝ → ℝ) (m : ℕ) (ε : ℝ) :
    subintervalGssEpsMin f m ε 0 = min (f 0) (f 1) := by rfl

@[simp]
theorem subintervalGssEpsMin_succ (f : ℝ → ℝ) (m : ℕ) (ε : ℝ) (k : ℕ) :
    subintervalGssEpsMin f m ε (k + 1) =
      min (subintervalGssEpsMin f m ε k)
        (f (gssMidpoint f ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m)
          (gssStoppingTime f ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m) ε))) := by
  rfl

/-- Adaptive `ε`-stopped Iterative Golden Section Search estimate (`mainNew.tex:240-242`) over
`2 ^ m` dyadic subintervals of `[0, 1]`, stopping each sub-search at `gssStoppingTime`. -/
def iteratedGssEpsEstimate (f : ℝ → ℝ) (m : ℕ) (ε : ℝ) : ℝ :=
  subintervalGssEpsMin f m ε (2 ^ m)

theorem iteratedGssEpsEstimate_def (f : ℝ → ℝ) (m : ℕ) (ε : ℝ) :
    iteratedGssEpsEstimate f m ε = subintervalGssEpsMin f m ε (2 ^ m) := by rfl

private lemma subintervalGssEpsMin_le_zero (f : ℝ → ℝ) (m : ℕ) (ε : ℝ) (k : ℕ) :
    subintervalGssEpsMin f m ε k ≤ f 0 := by
  induction k with
  | zero => exact min_le_left _ _
  | succ k ih => exact (min_le_left _ _).trans ih

private lemma subintervalGssEpsMin_le_one (f : ℝ → ℝ) (m : ℕ) (ε : ℝ) (k : ℕ) :
    subintervalGssEpsMin f m ε k ≤ f 1 := by
  induction k with
  | zero => exact min_le_right _ _
  | succ k ih => exact (min_le_left _ _).trans ih

private lemma subintervalGssEpsMin_le_of_lt (f : ℝ → ℝ) (m : ℕ) (ε : ℝ) {j k : ℕ}
    (hjk : j < k) :
    subintervalGssEpsMin f m ε k ≤
      f (gssMidpoint f ((j : ℝ) / (2 : ℝ) ^ m) (((j : ℝ) + 1) / (2 : ℝ) ^ m)
        (gssStoppingTime f ((j : ℝ) / (2 : ℝ) ^ m) (((j : ℝ) + 1) / (2 : ℝ) ^ m) ε)) := by
  induction k with
  | zero => exact absurd hjk (Nat.not_lt_zero j)
  | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
      · exact (min_le_left _ _).trans (ih hlt)
      · exact min_le_right _ _

/-- `iteratedGssEpsEstimate` bounds `f 0` from below. -/
theorem iteratedGssEpsEstimate_le_zero (f : ℝ → ℝ) (m : ℕ) (ε : ℝ) :
    iteratedGssEpsEstimate f m ε ≤ f 0 :=
  subintervalGssEpsMin_le_zero f m ε (2 ^ m)

/-- `iteratedGssEpsEstimate` bounds `f 1` from below. -/
theorem iteratedGssEpsEstimate_le_one (f : ℝ → ℝ) (m : ℕ) (ε : ℝ) :
    iteratedGssEpsEstimate f m ε ≤ f 1 :=
  subintervalGssEpsMin_le_one f m ε (2 ^ m)

/-- `iteratedGssEpsEstimate` bounds every `k`-th `ε`-stopped subinterval GSS midpoint value
(`k < 2 ^ m`). -/
theorem iteratedGssEpsEstimate_le_subinterval (f : ℝ → ℝ) (m : ℕ) (ε : ℝ) {k : ℕ}
    (hk : k < 2 ^ m) :
    iteratedGssEpsEstimate f m ε ≤
      f (gssMidpoint f ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m)
        (gssStoppingTime f ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m) ε)) :=
  subintervalGssEpsMin_le_of_lt f m ε hk

private lemma exists_subintervalGssEpsMin_eq (f : ℝ → ℝ) (m : ℕ) (ε : ℝ) (k : ℕ)
    (hk : k ≤ 2 ^ m) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, subintervalGssEpsMin f m ε k = f x := by
  induction k with
  | zero =>
      rw [subintervalGssEpsMin_zero]
      rcases le_total (f 0) (f 1) with h | h
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, min_eq_left h⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, min_eq_right h⟩
  | succ k ih =>
      rw [subintervalGssEpsMin_succ]
      let a : ℝ := (k : ℝ) / (2 : ℝ) ^ m
      let b : ℝ := ((k : ℝ) + 1) / (2 : ℝ) ^ m
      let steps : ℕ := gssStoppingTime f a b ε
      let y : ℝ := gssMidpoint f a b steps
      rcases le_total (subintervalGssEpsMin f m ε k) (f y) with h | h
      · obtain ⟨x, hx, heq⟩ := ih (Nat.le_of_lt hk)
        exact ⟨x, hx, (min_eq_left h).trans heq⟩
      · have hab : a ≤ b := by dsimp [a, b]; gcongr; linarith
        have hsub := gssIter_subinterval f hab steps
        have hy_a : a ≤ y := by dsimp [y]; rw [gssMidpoint_def]; linarith [hsub.1, hsub.2.1]
        have hy_b : y ≤ b := by dsimp [y]; rw [gssMidpoint_def]; linarith [hsub.2.1, hsub.2.2]
        have ha0 : 0 ≤ a := by dsimp [a]; positivity
        have hb1 : b ≤ 1 := by
          dsimp [b]; rw [div_le_one (by positivity)]; exact_mod_cast hk
        exact ⟨y, ⟨ha0.trans hy_a, hy_b.trans hb1⟩, min_eq_right h⟩

/-- `iteratedGssEpsEstimate f m ε` is attained at some point `x ∈ [0, 1]`. -/
theorem exists_iteratedGssEpsEstimate_eq (f : ℝ → ℝ) (m : ℕ) (ε : ℝ) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, iteratedGssEpsEstimate f m ε = f x :=
  exists_subintervalGssEpsMin_eq f m ε (2 ^ m) le_rfl

private lemma exists_dyadic_subinterval_mem_aux (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k : ℕ, k < 2 ^ m ∧
      x ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · refine ⟨2 ^ m - 1, Nat.sub_lt (by positivity) zero_lt_one, ?_⟩
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hcast : ((2 ^ m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow m 2 zero_lt_two), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    constructor <;> rw [hcast]
    · rw [div_le_one h2pos]; linarith
    · rw [le_div_iff₀ h2pos]; linarith
  · let k : ℕ := Nat.floor (x * (2 : ℝ) ^ m)
    have hk_nonneg : 0 ≤ x * (2 : ℝ) ^ m := mul_nonneg hx.1 h2pos.le
    have hk_lt_real : (k : ℝ) < (2 : ℝ) ^ m :=
      (Nat.floor_le hk_nonneg).trans_lt (by nlinarith)
    have hk_lt : k < 2 ^ m := by exact_mod_cast hk_lt_real
    exact ⟨k, hk_lt, (div_le_iff₀ h2pos).mpr (Nat.floor_le hk_nonneg),
      (le_div_iff₀ h2pos).mpr (Nat.lt_floor_add_one (x * (2 : ℝ) ^ m)).le⟩

/-- Mesh accuracy bound for `iteratedGssEpsEstimate` at scale `2 ^ (-m)` on `[0, 1]`. -/
theorem iteratedGssEpsEstimate_sub_le_of_modulus (f : ℝ → ℝ) (m : ℕ) (ε : ℝ) {δ x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    (hmod : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |x - y| ≤ (2 : ℝ)⁻¹ ^ m → |f x - f y| ≤ δ) :
    iteratedGssEpsEstimate f m ε - f x₀ ≤ δ := by
  obtain ⟨k, hk, hxk⟩ := exists_dyadic_subinterval_mem_aux m hx₀
  let a : ℝ := (k : ℝ) / (2 : ℝ) ^ m
  let b : ℝ := ((k : ℝ) + 1) / (2 : ℝ) ^ m
  let steps : ℕ := gssStoppingTime f a b ε
  let y : ℝ := gssMidpoint f a b steps
  have hab : a ≤ b := by dsimp [a, b]; gcongr; linarith
  have hsub := gssIter_subinterval f hab steps
  have hy_sub : y ∈ Set.Icc a b :=
    ⟨by dsimp [y]; rw [gssMidpoint_def]; linarith [hsub.1, hsub.2.1],
     by dsimp [y]; rw [gssMidpoint_def]; linarith [hsub.2.1, hsub.2.2]⟩
  have hy01 : y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans (by dsimp [a]; positivity) hy_sub.1,
     hy_sub.2.trans (by dsimp [b]; rw [div_le_one (by positivity)]; exact_mod_cast hk)⟩
  have hdist : |y - x₀| ≤ (2 : ℝ)⁻¹ ^ m := by
    have hlen : b - a = (2 : ℝ)⁻¹ ^ m := by dsimp [a, b]; rw [inv_pow]; ring
    rw [abs_le]; constructor <;> linarith [hy_sub.1, hy_sub.2, hxk.1, hxk.2, hlen]
  have hosc := hmod y hy01 x₀ hx₀ hdist
  have hest := iteratedGssEpsEstimate_le_subinterval f m ε hk
  linarith [(abs_le.mp hosc).2]

/-- Convergence of the `ε`-stopped Iterative GSS estimator `iteratedGssEpsEstimate f m (ε m)` as
`m → ∞` to the global minimum `f x₀` for any function `f` continuous on `[0, 1]` and any tolerance
schedule `ε : ℕ → ℝ` (including constant `ε > 0`). -/
theorem tendsto_iteratedGssEpsEstimate_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    (hmin : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x₀ ≤ f x) (ε : ℕ → ℝ) :
    Tendsto (fun m ↦ iteratedGssEpsEstimate f m (ε m)) atTop (𝓝 (f x₀)) := by
  have hunif : UniformContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (η / 2) (half_pos hη)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨M, fun m hm ↦ ?_⟩
  have hpow_le : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ M :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have hupper : iteratedGssEpsEstimate f m (ε m) - f x₀ ≤ η / 2 := by
    refine iteratedGssEpsEstimate_sub_le_of_modulus f m (ε m) hx₀ fun x hx y hy hxy ↦ ?_
    have hdist : dist x y < δ := by rw [Real.dist_eq]; exact hxy.trans_lt (hpow_le.trans_lt hM)
    have hdf := hδ_unif x hx y hy hdist
    rw [Real.dist_eq] at hdf; exact hdf.le
  obtain ⟨y, hy, hest⟩ := exists_iteratedGssEpsEstimate_eq f m (ε m)
  have hlower : f x₀ ≤ iteratedGssEpsEstimate f m (ε m) := by rw [hest]; exact hmin y hy
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlower)]
  linarith

end Papers.arxiv_2312_17705
