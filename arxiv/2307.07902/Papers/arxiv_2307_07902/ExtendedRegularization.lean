module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On the regularization of
   sequences and associated weight functions", arXiv:2307.07902 (v1),
   https://arxiv.org/abs/2307.07902, DOI: https://doi.org/10.36045/j.bbms.230808. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07902.RegularizedSequence
public import Papers.arxiv_2307_07902.RegularizingTrace
public import Papers.arxiv_2307_07902.ConvexMinorant

/-!
# Extended Regularization, Line Functions, and Asymptotic Completion

Completes the extended `EReal`-valued theory and geometric line-projection APIs of
`arXiv:2307.07902v1` (Sections 4.2 Example 4.4, 5.5, 5.7, 5.8, and 5.9) under standard Lean axioms:

* **Regularizing line projection (`regularizedLineFun`)**: agreement with `regularizedSeq` at
  natural indices, equivalence with `regularizedLineSet`, last-principal-index linear tails
  `(a.2)` and `(b.3)`, continuity across non-discontinuity principal indices, and jump
  discontinuities on the left at discontinuity indices.
* **Extended counting and trace functions (`extendedRegularizingCount`, `extendedRegularizingTrace`,
  `extendedTraceOfSeq`)**: boundary identity at `⊥` (`-∞`), global monotonicity on `EReal`,
  degenerate empty-domain behavior (`slopeLiminf a = ⊥`, Case `(iii.3)`), and unconditional
  trace stability on `EReal`.
* **Extended regularized sequence (`extendedRegularizedSeq`) & Theorem 5.2 `(i)`, `(v)`**:
  degenerate `⊥` collapse `(b.2)`, property `(α)` on `EReal`, extended supremum formulas over
  `ℝ` and `{-∞} ∪ ℝ`, and full-index principality for `example44Seq`.

## Source correspondence

* `arXiv:2307.07902v1`, Example 4.4, Section 5.5
  (`\label{defregsect}`, `(a.2)`, `(b.2)`, `(b.3)`), Section 5.7 (`(a)`, `(xxx)`), Section 5.8
  (`\label{Regulariz2new}`, `(iii.3)`), and Section 5.9
  (`Theorem 5.2`, items `(i)` and `(v)`).
-/

namespace Papers.arxiv_2307_07902

open Filter Topology
open scoped ENNReal

public section

/-! ### Example 4.4: Convergence to `c` and full principality -/

private lemma example44Slope_gap_sq_bound {c : ℝ} (hc : 1 < c) (n : ℕ) :
    (c - example44Slope c (n + 1)) ^ 2 ≤ 3 * (c - 1) ^ 2 / (2 * (n : ℝ) + 3) := by
  induction n with
  | zero =>
    simp only [zero_add, example44Slope_one, Nat.cast_zero, mul_zero, zero_add]
    have hnn : 0 ≤ (c - 1) ^ 2 := sq_nonneg _
    linarith
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    have hrec : c - example44Slope c (k + 2) =
        (2 * ((k + 1 : ℕ) : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ) + 2) *
          (c - example44Slope c (k + 1)) := by
      rw [show k + 2 = (k + 1) + 1 by omega, example44Slope_succ_of_one_le c hk1]
      have hne : 2 * (((k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    have hsq_le :
        ((2 * ((k + 1 : ℕ) : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ) + 2)) ^ 2 ≤
          (2 * (k : ℝ) + 3) / (2 * ((k + 1 : ℕ) : ℝ) + 3) := by
      have hden1 : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) + 2 := by positivity
      have hden2 : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) + 3 := by positivity
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hden1) hden2]
      push_cast
      nlinarith
    rw [show k + 1 + 1 = k + 2 by omega, hrec, mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) ?_
    refine le_trans (mul_le_mul_of_nonneg_right hsq_le (by positivity)) ?_
    have h3 : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
    rw [div_mul_div_comm, mul_comm (2 * (k : ℝ) + 3) _, mul_div_mul_right _ _ h3.ne']

/-- For `c > 1`, `example44Slope c` converges to `c` and `slopeLiminf (example44Seq c) = c`. -/
theorem slopeLiminf_example44Seq {c : ℝ} (hc : 1 < c) :
    Tendsto (example44Slope c) atTop (𝓝 c) ∧ slopeLiminf (example44Seq c) = (c : EReal) := by
  have hsq : Tendsto (fun n : ℕ ↦ 3 * (c - 1) ^ 2 / (2 * (n : ℝ) + 3)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds
  have hgap : Tendsto (fun n : ℕ ↦ (c - example44Slope c (n + 1)) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq (fun _ ↦ sq_nonneg _)
      (example44Slope_gap_sq_bound hc)
  have habs : Tendsto (fun n : ℕ ↦ c - example44Slope c (n + 1)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hgap ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hgap (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hdist
    rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr (example44Slope_lt hc (by omega)))]
    exact (sq_lt_sq₀ (sub_nonneg.mpr (example44Slope_lt hc (by omega)).le) hε.le).mp hdist
  have hlim_succ : Tendsto (fun n : ℕ ↦ example44Slope c (n + 1)) atTop (𝓝 c) := by
    have h := (tendsto_const_nhds (x := c)).sub habs
    simpa [sub_sub_cancel] using h
  have hlim : Tendsto (example44Slope c) atTop (𝓝 c) :=
    (tendsto_add_atTop_iff_nat 1).mp hlim_succ
  have hdiv : Tendsto (fun p : ℕ ↦ example44Seq c p / (p : ℝ)) atTop (𝓝 c) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with p hp
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [example44Seq_apply, mul_div_cancel_left₀ _ hp_ne]
  rw [slopeLiminf_def]
  exact ⟨hlim, ((continuous_coe_real_ereal.tendsto c).comp hdiv).liminf_eq⟩

private lemma convexSeq_supporting_diff_le {a : ℕ → ℝ} (ha : IsConvexSeq a) (p q : ℕ) :
    a p - (p : ℝ) * (a (p + 1) - a p) ≤ a q - (q : ℝ) * (a (p + 1) - a p) := by
  have hmon := isConvexSeq_iff_monotone_diff.mp ha
  rcases le_total p q with hpq | hqp
  · induction q, hpq using Nat.le_induction with
    | base => exact le_rfl
    | succ k hpk ih =>
      have hk : a (p + 1) - a p ≤ a (k + 1) - a k := hmon hpk
      push_cast at ih ⊢
      linarith
  · have hstep : ∀ k : ℕ, k ≤ p →
        a p - (p : ℝ) * (a (p + 1) - a p) ≤
          a (p - k) - ((p - k : ℕ) : ℝ) * (a (p + 1) - a p) := by
      intro k hk
      induction k with
      | zero => simp
      | succ m ih =>
        have hpm : p - (m + 1) + 1 = p - m := by omega
        have hm : a (p - m) - a (p - (m + 1)) ≤ a (p + 1) - a p := by
          simpa [hpm] using hmon (show p - (m + 1) ≤ p by omega)
        have ih' := ih (by omega)
        have hcast : ((p - m : ℕ) : ℝ) = ((p - (m + 1) : ℕ) : ℝ) + 1 := by
          exact_mod_cast hpm.symm
        rw [hcast] at ih'
        linarith
    simpa [Nat.sub_sub_self hqp] using hstep (p - q) (Nat.sub_le p q)

/-- For `c > 1`, every index `p : ℕ` is a principal index of `example44Seq c` for `φ = ⊤`. -/
theorem isPrincipalIndex_example44Seq_top {c : ℝ} (hc : 1 < c) (p : ℕ) :
    IsPrincipalIndex (example44Seq c) ⊤ p := by
  have hsl : slopeLiminf (example44Seq c) = (c : EReal) := (slopeLiminf_example44Seq hc).2
  set t : ℝ := example44Seq c (p + 1) - example44Seq c p
  have ht_lt : t < c := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simpa [t, example44Seq_apply] using hc
    · simpa [t, example44Seq_apply, Nat.cast_add, Nat.cast_one] using example44Slope_chord_lt hc hp
  have ht_dom : t ∈ regularizingDomain (example44Seq c) ⊤ := by
    rw [regularizingDomain_top, hsl]
    exact EReal.coe_lt_coe_iff.mpr ht_lt
  have hdiff : ∀ q : ℕ, example44Seq c p - (p : ℝ) * t ≤ example44Seq c q - (q : ℝ) * t :=
    convexSeq_supporting_diff_le (isConvexSeq_example44Seq hc) p
  have hint : supportingIntercept (example44Seq c) ⊤ t = example44Seq c p - (p : ℝ) * t := by
    rw [supportingIntercept_apply]
    have : Nonempty {q : ℕ // (q : ℝ≥0∞) ≤ (⊤ : ℝ → ℝ≥0∞) t} := nonempty_stripeIndex ⊤ t
    exact le_antisymm (ciInf_le (bddBelow_supportingIntercept_range ht_dom) ⟨p, le_top⟩)
      (le_ciInf fun ⟨q, _⟩ ↦ hdiff q)
  exact isPrincipalIndex_iff.mpr
    (Or.inr ⟨t, ht_dom, point_mem_supportingSegment_iff.mpr ⟨le_top, hint.symm⟩⟩)

/-! ### Section 5.5: Regularizing line projection `regularizedLineFun` and extended cases -/

/-- At every natural index `p`, `regularizedLineFun a φ p = regularizedSeq a φ p`. -/
theorem regularizedLineFun_natCast (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (p : ℕ) :
    regularizedLineFun a φ (p : ℝ) = regularizedSeq a φ p := by
  rw [regularizedLineFun_apply, regularizedSeq_apply, Nat.floor_natCast]

private lemma floorPrincipalIndex_floor_eq {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {q : ℕ} {x : ℝ}
    (hq : IsPrincipalIndex a φ q) (hqx : (q : ℝ) ≤ x)
    (hnext : ∀ r : ℕ, q < r → IsPrincipalIndex a φ r → x < (r : ℝ)) :
    floorPrincipalIndex a φ ⌊x⌋₊ = q := by
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg q) hqx
  have hq_le : q ≤ ⌊x⌋₊ := Nat.le_floor hqx
  refine le_antisymm ?_ (le_floorPrincipalIndex hq_le hq)
  by_contra hlt
  have hfl_prin := isPrincipalIndex_floorPrincipalIndex a φ ⌊x⌋₊
  have hfl_lt := hnext (floorPrincipalIndex a φ ⌊x⌋₊) (not_le.mp hlt) hfl_prin
  have hfl_le : (floorPrincipalIndex a φ ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) :=
    Nat.cast_le.mpr (floorPrincipalIndex_le a φ ⌊x⌋₊)
  linarith [Nat.floor_le hx0]

/-- On each half-open segment `[q, r)` between consecutive principal indices (or `[q, +∞)` if `q`
is the last principal index), `regularizedLineFun a φ` equals the affine line of slope
`principalSlope a φ q` through `(q, a q)`. -/
theorem regularizedLineFun_eq_of_isPrincipalIndex {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {q : ℕ}
    (hq : IsPrincipalIndex a φ q) {x : ℝ} (hqx : (q : ℝ) ≤ x)
    (hnext : ∀ r : ℕ, q < r → IsPrincipalIndex a φ r → x < (r : ℝ)) :
    regularizedLineFun a φ x = principalSlope a φ q * (x - (q : ℝ)) + a q := by
  rw [regularizedLineFun_apply, floorPrincipalIndex_floor_eq hq hqx hnext]

/-- Equivalence between `regularizedLineSet a φ` and the graph of `regularizedLineFun a φ` on
`Set.Ici 0`. -/
theorem mem_regularizedLineSet_iff_eq_regularizedLineFun (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞)
    (z : ℝ × ℝ) :
    z ∈ regularizedLineSet a φ ↔ 0 ≤ z.1 ∧ z.2 = regularizedLineFun a φ z.1 := by
  rw [mem_regularizedLineSet_iff]
  constructor
  · rintro ⟨hz0, q, hq, hqz, hnext, hy⟩
    exact ⟨hz0, hy.trans (regularizedLineFun_eq_of_isPrincipalIndex hq hqz hnext).symm⟩
  · rintro ⟨hz0, hy⟩
    let q := floorPrincipalIndex a φ ⌊z.1⌋₊
    have hq_prin : IsPrincipalIndex a φ q := isPrincipalIndex_floorPrincipalIndex a φ ⌊z.1⌋₊
    have hq_le : q ≤ ⌊z.1⌋₊ := floorPrincipalIndex_le a φ ⌊z.1⌋₊
    have hqz : (q : ℝ) ≤ z.1 := le_trans (Nat.cast_le.mpr hq_le) (Nat.floor_le hz0)
    refine ⟨hz0, q, hq_prin, hqz, fun r hqr hr ↦ ?_, hy.trans (regularizedLineFun_apply a φ z.1)⟩
    have hfl_lt_r : ⌊z.1⌋₊ < r := by
      by_contra hr_le
      have := le_floorPrincipalIndex (not_lt.mp hr_le) hr
      omega
    have h1 : (⌊z.1⌋₊ : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hfl_lt_r
    exact lt_of_lt_of_le (Nat.lt_floor_add_one z.1) h1

/-- Continuity of `regularizedLineFun a φ` on `[q, r)` when `prevPrincipalIndex a φ r = q` (in
particular, between consecutive principal indices `q < r`). -/
theorem continuousOn_regularizedLineFun_Ico {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {q r : ℕ}
    (hq : IsPrincipalIndex a φ q) (hprev : prevPrincipalIndex a φ r = q) :
    ContinuousOn (regularizedLineFun a φ) (Set.Ico (q : ℝ) (r : ℝ)) := by
  have hnext : ∀ x ∈ Set.Ico (q : ℝ) (r : ℝ),
      ∀ s : ℕ, q < s → IsPrincipalIndex a φ s → x < (s : ℝ) := by
    intro x hx s hqs hs
    have hrs : r ≤ s := by
      by_contra hsr
      have hsq : s ≤ prevPrincipalIndex a φ r := le_prevPrincipalIndex (not_le.mp hsr) hs
      omega
    exact lt_of_lt_of_le hx.2 (Nat.cast_le.mpr hrs)
  have haff : ContinuousOn (fun x : ℝ ↦ principalSlope a φ q * (x - (q : ℝ)) + a q)
      (Set.Ico (q : ℝ) (r : ℝ)) := by fun_prop
  exact haff.congr fun x hx ↦ regularizedLineFun_eq_of_isPrincipalIndex hq hx.1 (hnext x hx)

/-- Left-hand limit and continuity/jump behavior of `regularizedLineFun` at a principal index
`r > 0` with predecessor `q = prevPrincipalIndex a φ r`: the left limit equals
`sInf I(r) * (r - q) + a q`, which equals `a r` iff `¬ IsDiscontinuityIndex a φ r`, and strictly
exceeds `a r` iff `IsDiscontinuityIndex a φ r`. -/
theorem tendsto_regularizedLineFun_nhdsLT {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {r : ℕ} (hr0 : 0 < r) (hr : IsPrincipalIndex a φ r) :
    let q := prevPrincipalIndex a φ r
    let τ := sInf (slopeInterval a φ r)
    Tendsto (regularizedLineFun a φ) (𝓝[<] (r : ℝ)) (𝓝 (τ * ((r : ℝ) - (q : ℝ)) + a q)) ∧
      regularizedLineFun a φ (r : ℝ) = a r ∧
      (¬ IsDiscontinuityIndex a φ r → ContinuousAt (regularizedLineFun a φ) (r : ℝ)) ∧
      (IsDiscontinuityIndex a φ r →
        regularizedLineFun a φ (r : ℝ) < τ * ((r : ℝ) - (q : ℝ)) + a q) := by
  intro q τ
  have hq_lt : q < r := prevPrincipalIndex_lt a φ hr0
  have hq_prin : IsPrincipalIndex a φ q := isPrincipalIndex_prevPrincipalIndex a φ hr0
  have hslope : principalSlope a φ q = τ := principalSlope_prevPrincipalIndex_eq_sInf hφ hr0 hr
  have hnext_Ico : ∀ x ∈ Set.Ico (q : ℝ) (r : ℝ),
      ∀ s : ℕ, q < s → IsPrincipalIndex a φ s → x < (s : ℝ) := by
    intro x hx s hqs hs
    have hrs : r ≤ s := by
      by_contra hsr
      have hsq : s ≤ q := le_prevPrincipalIndex (not_le.mp hsr) hs
      omega
    exact lt_of_lt_of_le hx.2 (Nat.cast_le.mpr hrs)
  have hcont_left : Tendsto (fun x : ℝ ↦ principalSlope a φ q * (x - (q : ℝ)) + a q)
      (𝓝[<] (r : ℝ)) (𝓝 (τ * ((r : ℝ) - (q : ℝ)) + a q)) := by
    rw [← hslope]
    exact ((continuous_const.mul (continuous_id.sub continuous_const)).add
      continuous_const).continuousAt.mono_left nhdsWithin_le_nhds
  have hleft : Tendsto (regularizedLineFun a φ) (𝓝[<] (r : ℝ))
      (𝓝 (τ * ((r : ℝ) - (q : ℝ)) + a q)) := by
    refine hcont_left.congr' ?_
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    have hqr_real : (q : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hq_lt
    filter_upwards [eventually_gt_nhds hqr_real] with x hx_gt hx_lt
    exact (regularizedLineFun_eq_of_isPrincipalIndex hq_prin hx_gt.le
      (hnext_Ico x ⟨hx_gt.le, hx_lt⟩)).symm
  have hval : regularizedLineFun a φ (r : ℝ) = a r := by
    rw [regularizedLineFun_natCast, regularizedSeq_eq_self_of_isPrincipalIndex hr]
  have hright : ContinuousWithinAt (regularizedLineFun a φ) (Set.Ici (r : ℝ)) (r : ℝ) := by
    have haff : ContinuousWithinAt (fun x : ℝ ↦ principalSlope a φ r * (x - (r : ℝ)) + a r)
        (Set.Ici (r : ℝ)) (r : ℝ) := by fun_prop
    refine haff.congr_of_eventuallyEq ?_ (by simpa using hval)
    have hr_lt_succ : (r : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self r
    filter_upwards [Ico_mem_nhdsGE hr_lt_succ] with x hx
    have hfloor : ⌊x⌋₊ = r := Nat.floor_eq_iff (le_trans (Nat.cast_nonneg r) hx.1) |>.mpr
      ⟨hx.1, by simpa [Nat.cast_add, Nat.cast_one] using hx.2⟩
    rw [regularizedLineFun_apply, hfloor, floorPrincipalIndex_eq_self hr]
  refine ⟨hleft, hval, ?_, ?_⟩
  · intro hnd
    have heq_end : τ * ((r : ℝ) - (q : ℝ)) + a q = a r := by
      have hτ_r := sInf_mem_slopeInterval hφ hr0 hr
      have hτ_q : τ ∈ slopeInterval a φ q := by
        by_contra hnot; exact hnd (isDiscontinuityIndex_iff.mpr ⟨hr, hr0, hnot⟩)
      have hr_seg := (point_mem_supportingSegment_iff.mp (mem_slopeInterval_iff.mp hτ_r).2).2
      have hq_seg := (point_mem_supportingSegment_iff.mp (mem_slopeInterval_iff.mp hτ_q).2).2
      linarith
    have hleft_wi : ContinuousWithinAt (regularizedLineFun a φ) (Set.Iic (r : ℝ)) (r : ℝ) := by
      have hpure : Tendsto (regularizedLineFun a φ) (pure (r : ℝ))
          (𝓝 (τ * ((r : ℝ) - (q : ℝ)) + a q)) := by
        rw [heq_end, ← hval]
        exact tendsto_pure_nhds (regularizedLineFun a φ) (r : ℝ)
      rw [ContinuousWithinAt, hval, ← heq_end, ← Set.insert_Iio, nhdsWithin_insert]
      exact tendsto_sup.mpr ⟨hpure, hleft⟩
    exact continuousAt_iff_continuous_left_right.mpr ⟨hleft_wi, hright⟩
  · intro hd
    have hstrict := supportingSegment_lt_regularizedLineSet_of_isDiscontinuityIndex hφ hd (r : ℝ)
    have hτ_r := sInf_mem_slopeInterval hφ hr0 hr
    have hr_seg := (point_mem_supportingSegment_iff.mp (mem_slopeInterval_iff.mp hτ_r).2).2
    have heq_lhs : τ * (r : ℝ) + supportingIntercept a φ τ = a r := by linarith
    dsimp only at hstrict
    rw [heq_lhs, hslope] at hstrict
    linarith [hval]

/-- Continuity of `regularizedLineFun a φ` on `Set.Ici q` when `q` is the last principal index. -/
theorem continuousOn_regularizedLineFun_Ici_of_no_principal_gt {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    {q : ℕ} (hq : IsPrincipalIndex a φ q) (hno : ¬ ∃ r > q, IsPrincipalIndex a φ r) :
    ContinuousOn (regularizedLineFun a φ) (Set.Ici (q : ℝ)) := by
  have hnext : ∀ r : ℕ, q < r → IsPrincipalIndex a φ r → ∀ x : ℝ, x < (r : ℝ) :=
    fun r hqr hr _ ↦ absurd ⟨r, hqr, hr⟩ hno
  have haff : ContinuousOn (fun x : ℝ ↦ principalSlope a φ q * (x - (q : ℝ)) + a q)
      (Set.Ici (q : ℝ)) := by fun_prop
  exact haff.congr fun x hx ↦ regularizedLineFun_eq_of_isPrincipalIndex hq hx (fun r hqr hr ↦
    hnext r hqr hr x)

/-- Last-line tail `(a.2)` / `(b.3)`: when `regularizingDomain a φ = Set.Iio L` and `q` is the
largest principal index, `a^φ_p = L * (p - q) + a_q` for all `p ≥ q`. -/
theorem regularizedSeq_eq_line_of_no_principal_gt {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {L : ℝ} (hdom : regularizingDomain a φ = Set.Iio L)
    {q : ℕ} (hq : IsPrincipalIndex a φ q) (hno : ¬ ∃ r > q, IsPrincipalIndex a φ r)
    {p : ℕ} (hqp : q ≤ p) :
    regularizedSeq a φ p = L * ((p : ℝ) - (q : ℝ)) + a q := by
  have hfin : {k : ℕ | IsPrincipalIndex a φ k}.Finite := (Set.finite_Iic q).subset fun k hk ↦ by
    change IsPrincipalIndex a φ k at hk
    by_contra hgt; exact hno ⟨k, not_le.mp hgt, hk⟩
  have hsup : sSup {k : ℕ | IsPrincipalIndex a φ k} = q :=
    le_antisymm (csSup_le ⟨0, isPrincipalIndex_zero a φ⟩ fun k hk ↦
      by_contra fun hgt ↦ hno ⟨k, not_le.mp hgt, hk⟩) (le_csSup hfin.bddAbove hq)
  have hfloor : floorPrincipalIndex a φ p = q := by
    refine le_antisymm ?_ (le_floorPrincipalIndex hqp hq)
    rw [floorPrincipalIndex_def]
    exact csSup_le ⟨0, Nat.zero_le p, isPrincipalIndex_zero a φ⟩ fun k hk ↦
      by_contra fun hgt ↦ hno ⟨k, not_le.mp hgt, hk.2⟩
  have hslope : principalSlope a φ q = L := by
    rw [← hsup]
    rcases hφ with hreg | rfl
    · rcases hreg.blowupPoint_cases with ⟨hT, -⟩ | ⟨T₀, hT, -⟩
      · have heq := hreg.regularizingDomain_eq_univ hT a
        have hmem : L + 1 ∈ Set.Iio L := (heq.symm.trans hdom) ▸ Set.mem_univ (L + 1)
        exact absurd hmem (not_lt.mpr (by linarith))
      · have heq := hreg.regularizingDomain_eq_Iio hT a
        rw [hdom] at heq
        have hLT : L = T₀ := by
          by_contra hne
          rcases lt_trichotomy L T₀ with h | rfl | h
          · exact absurd (heq.symm ▸ h : L ∈ Set.Iio L) (lt_irrefl L)
          · exact hne rfl
          · exact absurd (heq ▸ h : T₀ ∈ Set.Iio T₀) (lt_irrefl T₀)
        rw [hLT]; exact hreg.principalSlope_max_eq_of_finite hT hfin
    · induction hlim : slopeLiminf a with
      | bot =>
        have heq := regularizingDomain_top_eq_empty a hlim
        have hmem : L - 1 ∈ (∅ : Set ℝ) :=
          (hdom.symm.trans heq) ▸ Set.mem_Iio.mpr (by linarith)
        exact absurd hmem (Set.notMem_empty _)
      | coe a_ι =>
        have heq := regularizingDomain_top_eq_Iio a hlim
        rw [hdom] at heq
        have hLa : L = a_ι := by
          by_contra hne
          rcases lt_trichotomy L a_ι with h | rfl | h
          · exact absurd (heq.symm ▸ h : L ∈ Set.Iio L) (lt_irrefl L)
          · exact hne rfl
          · exact absurd (heq ▸ h : a_ι ∈ Set.Iio a_ι) (lt_irrefl a_ι)
        rw [hLa]; exact principalSlope_top_max_eq_of_finite hlim hfin
      | top =>
        have heq := regularizingDomain_top_eq_univ a hlim
        have hmem : L + 1 ∈ Set.Iio L := (heq.symm.trans hdom) ▸ Set.mem_univ (L + 1)
        exact absurd hmem (not_lt.mpr (by linarith))
  rw [regularizedSeq_apply, hfloor, hslope]

/-- Degenerate collapse `(b.2)`: when `φ = ⊤` and `slopeLiminf a = ⊥`, `extendedRegularizedSeq`
equals `a 0` at `0` and `⊥` at every positive index `p ≥ 1`. -/
theorem extendedRegularizedSeq_top_of_slopeLiminf_eq_bot {a : ℕ → ℝ} (ha : slopeLiminf a = ⊥) :
    extendedRegularizedSeq a ⊤ 0 = (a 0 : EReal) ∧
      ∀ p : ℕ, 0 < p → extendedRegularizedSeq a ⊤ p = ⊥ := by
  have hemp : ¬ (regularizingDomain a ⊤).Nonempty := by
    rw [regularizingDomain_top_eq_empty a ha]; exact Set.not_nonempty_empty
  exact ⟨extendedRegularizedSeq_zero_of_not_nonempty hemp,
    fun p hp ↦ extendedRegularizedSeq_of_not_nonempty_of_pos hemp hp⟩

/-- Extended property `(α)`: `extendedRegularizedSeq a φ p ≤ (a p : EReal)` for all `p : ℕ`
whenever `IsRegularizingFun φ ∨ φ = ⊤`. -/
theorem extendedRegularizedSeq_le {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (p : ℕ) :
    extendedRegularizedSeq a φ p ≤ (a p : EReal) := by
  by_cases hne : (regularizingDomain a φ).Nonempty
  · rw [extendedRegularizedSeq_of_nonempty hne p, EReal.coe_le_coe_iff]
    exact regularizedSeq_le hφ hne p
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [extendedRegularizedSeq_zero_of_not_nonempty hne]
    · rw [extendedRegularizedSeq_of_not_nonempty_of_pos hne hp]; exact bot_le

/-! ### Sections 5.7–5.8: Extended counting/trace functions and unconditional trace stability -/

/-- At `⊥` (`-∞`), `extendedRegularizingCount a φ ⊥ = 0`. -/
theorem extendedRegularizingCount_bot (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) :
    extendedRegularizingCount a φ ⊥ = 0 := by simp

/-- On real slopes `t : ℝ`, `extendedRegularizingCount a φ (t : EReal) = regularizingCount a φ t`.
-/
theorem extendedRegularizingCount_coe (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (t : ℝ) :
    extendedRegularizingCount a φ (t : EReal) = regularizingCount a φ t := by
  simp [EReal.coe_ne_bot, EReal.coe_ne_top]

/-- Extended formula `\label{Regulariz2new}`: for `k = ⊥` and for all finite
`k = (t : EReal)` with `t ∈ regularizingDomain a φ`,
`extendedRegularizingTrace a φ k = m^φ(k) * k - a_{m^φ(k)}`. -/
theorem extendedRegularizingTrace_eq_count_mul_sub {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {k : EReal}
    (hk : k = ⊥ ∨ (k ≠ ⊤ ∧ k.toReal ∈ regularizingDomain a φ)) :
    extendedRegularizingTrace a φ k =
      (extendedRegularizingCount a φ k : EReal) * k -
        (a (extendedRegularizingCount a φ k) : EReal) := by
  rcases hk with rfl | ⟨htop, hdom⟩
  · simp
  · induction k with
    | bot => simp
    | top => exact absurd rfl htop
    | coe t =>
      simp only [EReal.toReal_coe] at hdom
      rw [extendedRegularizingTrace_coe_of_mem hdom, extendedRegularizingCount_coe,
        regularizingTrace_eq_count_mul_sub hdom, ← EReal.coe_natCast, ← EReal.coe_mul,
        ← EReal.coe_sub]

/-- For monotone `φ`, `extendedRegularizingTrace a φ` is monotone non-decreasing on all of `EReal`.
-/
theorem monotone_extendedRegularizingTrace {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} (hφ : Monotone φ) :
    Monotone (extendedRegularizingTrace a φ) := by
  intro x y hxy
  induction x with
  | bot =>
    rw [extendedRegularizingTrace_bot]
    induction y with
    | bot => rw [extendedRegularizingTrace_bot]
    | top => rw [extendedRegularizingTrace_top]; exact le_top
    | coe t =>
      by_cases ht : t ∈ regularizingDomain a φ
      · rw [extendedRegularizingTrace_coe_of_mem ht, ← EReal.coe_neg, EReal.coe_le_coe_iff,
          regularizingTrace_apply]
        have h0 : supportingIntercept a φ t ≤ a 0 := by
          simpa using supportingIntercept_le ht (p := 0) (by simp)
        linarith
      · rw [extendedRegularizingTrace_coe_of_not_mem ht]; exact le_top
  | top =>
    have hy : y = ⊤ := top_le_iff.mp hxy
    rw [hy]
  | coe t₁ =>
    induction y with
    | bot => exact absurd hxy (not_le_of_gt (EReal.bot_lt_coe t₁))
    | top => rw [extendedRegularizingTrace_top]; exact le_top
    | coe t₂ =>
      have hle : t₁ ≤ t₂ := EReal.coe_le_coe_iff.mp hxy
      by_cases ht₂ : t₂ ∈ regularizingDomain a φ
      · have ht₁ : t₁ ∈ regularizingDomain a φ := mem_regularizingDomain_of_le hφ ht₂ hle
        rw [extendedRegularizingTrace_coe_of_mem ht₁, extendedRegularizingTrace_coe_of_mem ht₂,
          EReal.coe_le_coe_iff]
        exact monotoneOn_regularizingTrace hφ ht₁ ht₂ hle
      · rw [extendedRegularizingTrace_coe_of_not_mem ht₂]; exact le_top

/-- When `φ = ⊤` and `slopeLiminf a = ⊥` (Case `(iii.3)`), `extendedRegularizingTrace a ⊤` takes
`-a 0` at `⊥` and `⊤` on `ℝ` and at `⊤`. -/
theorem extendedRegularizingTrace_top_of_slopeLiminf_eq_bot {a : ℕ → ℝ} (ha : slopeLiminf a = ⊥) :
    extendedRegularizingTrace a ⊤ ⊥ = (-a 0 : EReal) ∧
      (∀ t : ℝ, extendedRegularizingTrace a ⊤ (t : EReal) = ⊤) ∧
      extendedRegularizingTrace a ⊤ ⊤ = ⊤ := by
  refine ⟨extendedRegularizingTrace_bot a ⊤, fun t ↦ ?_, extendedRegularizingTrace_top a ⊤⟩
  apply extendedRegularizingTrace_coe_of_not_mem
  rw [regularizingDomain_top_eq_empty a ha]
  exact Set.notMem_empty t

/-- Global trace stability on `EReal` when `(regularizingDomain a φ).Nonempty`:
`extendedRegularizingTrace (regularizedSeq a φ) φ = extendedRegularizingTrace a φ`. -/
theorem extendedRegularizingTrace_regularizedSeq_eq {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) :
    extendedRegularizingTrace (regularizedSeq a φ) φ = extendedRegularizingTrace a φ := by
  ext k
  have hdom_eq := regularizingDomain_regularizedSeq_eq hφ hne
  induction k with
  | bot =>
    rw [extendedRegularizingTrace_bot, extendedRegularizingTrace_bot, regularizedSeq_zero]
  | top =>
    rw [extendedRegularizingTrace_top, extendedRegularizingTrace_top]
  | coe t =>
    by_cases ht : t ∈ regularizingDomain a φ
    · have ht' : t ∈ regularizingDomain (regularizedSeq a φ) φ := hdom_eq.symm ▸ ht
      rw [extendedRegularizingTrace_coe_of_mem ht', extendedRegularizingTrace_coe_of_mem ht,
        eqOn_regularizingTrace_regularizedSeq hφ ht]
    · have ht' : t ∉ regularizingDomain (regularizedSeq a φ) φ := by rwa [hdom_eq]
      rw [extendedRegularizingTrace_coe_of_not_mem ht', extendedRegularizingTrace_coe_of_not_mem ht]

/-- Unconditional trace stability `(5.11)` in Case `(iii.3)` (`φ = ⊤`, `slopeLiminf a = ⊥`):
`extendedTraceOfSeq (extendedRegularizedSeq a ⊤) ⊤ = extendedRegularizingTrace a ⊤` on all of
`EReal`. -/
theorem extendedTraceOfSeq_extendedRegularizedSeq_eq_of_slopeLiminf_eq_bot {a : ℕ → ℝ}
    (ha : slopeLiminf a = ⊥) :
    extendedTraceOfSeq (extendedRegularizedSeq a ⊤) ⊤ = extendedRegularizingTrace a ⊤ := by
  ext k
  have hemp : ¬ (regularizingDomain a ⊤).Nonempty := by
    rw [regularizingDomain_top_eq_empty a ha]; exact Set.not_nonempty_empty
  induction k with
  | bot =>
    simp only [extendedTraceOfSeq_apply, ↓reduceIte, extendedRegularizingTrace_bot,
      extendedRegularizedSeq_zero_of_not_nonempty hemp, ← EReal.coe_neg]
  | top =>
    simp only [extendedTraceOfSeq_apply, top_ne_bot, ↓reduceIte, extendedRegularizingTrace_top]
  | coe t =>
    simp only [extendedTraceOfSeq_apply, EReal.coe_ne_bot, EReal.coe_ne_top, ↓reduceIte,
      (extendedRegularizingTrace_top_of_slopeLiminf_eq_bot ha).2.1 t]
    refine le_antisymm le_top ?_
    have hbot : extendedRegularizedSeq a ⊤ 1 = ⊥ :=
      extendedRegularizedSeq_of_not_nonempty_of_pos hemp Nat.one_pos
    have hterm : ((1 : ℕ) : EReal) * (t : EReal) - extendedRegularizedSeq a ⊤ 1 = ⊤ := by
      rw [hbot, Nat.cast_one, one_mul, EReal.sub_bot (EReal.coe_ne_bot t)]
    rw [← hterm]
    exact le_iSup (fun p : {q : ℕ // (q : ℝ≥0∞) ≤ (⊤ : ℝ → ℝ≥0∞) (t : EReal).toReal} ↦
      (p : EReal) * (t : EReal) - extendedRegularizedSeq a ⊤ p) ⟨1, le_top⟩

/-- Unified trace stability `(5.11)`: on `{k : EReal // k = ⊥ ∨ (k ≠ ⊤ ∧ k.toReal ∈ J^φ)}`
(and globally on `EReal` when `J^φ = ∅`), `extendedTraceOfSeq (extendedRegularizedSeq a φ) φ`
coincides with `extendedRegularizingTrace a φ`. -/
theorem extendedTraceOfSeq_extendedRegularizedSeq_eq_on {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) {k : EReal}
    (hk : k = ⊥ ∨ (k ≠ ⊤ ∧ k.toReal ∈ regularizingDomain a φ)) :
    extendedTraceOfSeq (extendedRegularizedSeq a φ) φ k = extendedRegularizingTrace a φ k := by
  have h_bot :
      extendedTraceOfSeq (extendedRegularizedSeq a φ) φ ⊥ = extendedRegularizingTrace a φ ⊥ := by
    simp only [extendedTraceOfSeq_apply, ↓reduceIte, extendedRegularizingTrace_bot]
    by_cases hne : (regularizingDomain a φ).Nonempty
    · rw [extendedRegularizedSeq_of_nonempty hne 0, regularizedSeq_zero, ← EReal.coe_neg]
    · rw [extendedRegularizedSeq_zero_of_not_nonempty hne, ← EReal.coe_neg]
  induction k with
  | bot => exact h_bot
  | top =>
    rcases hk with hbot | ⟨htop, -⟩
    · exact absurd hbot top_ne_bot
    · exact absurd rfl htop
  | coe t =>
    rcases hk with hbot | ⟨-, hdom⟩
    · exact absurd hbot (EReal.coe_ne_bot t)
    · simp only [EReal.toReal_coe] at hdom
      have hne : (regularizingDomain a φ).Nonempty := ⟨t, hdom⟩
      simp only [extendedTraceOfSeq_apply, EReal.coe_ne_bot, EReal.coe_ne_top, ↓reduceIte,
        extendedRegularizingTrace_coe_of_mem hdom, EReal.toReal_coe]
      have htr : regularizingTrace a φ t = regularizingTrace (regularizedSeq a φ) φ t :=
        (eqOn_regularizingTrace_regularizedSeq hφ hdom).symm
      have hdom' : t ∈ regularizingDomain (regularizedSeq a φ) φ :=
        (regularizingDomain_regularizedSeq_eq hφ hne).symm ▸ hdom
      rw [htr, regularizingTrace_eq_ciSup hdom']
      have : Nonempty {q : ℕ // (q : ℝ≥0∞) ≤ φ t} := nonempty_stripeIndex φ t
      refine le_antisymm (iSup_le fun ⟨p, hp⟩ ↦ ?_) ?_
      · rw [extendedRegularizedSeq_of_nonempty hne p, ← EReal.coe_natCast, ← EReal.coe_mul,
          ← EReal.coe_sub]
        have hle := mul_sub_le_regularizingTrace hdom' hp
        rw [regularizingTrace_eq_ciSup hdom'] at hle
        exact EReal.coe_le_coe_iff.mpr hle
      · by_contra hlt
        obtain ⟨r, hr_sup, hr_top⟩ := EReal.exists_between_coe_real (lt_of_not_ge hlt)
        have hlt_ci : r < ⨆ p : {q : ℕ // (q : ℝ≥0∞) ≤ φ t},
            ((p : ℝ) * t - regularizedSeq a φ p) := EReal.coe_lt_coe_iff.mp hr_top
        obtain ⟨⟨p, hp⟩, hp_gt⟩ := exists_lt_of_lt_ciSup hlt_ci
        have hterm : ((p : ℝ) * t - regularizedSeq a φ p : EReal) =
            (p : EReal) * (t : EReal) - extendedRegularizedSeq a φ p := by
          rw [extendedRegularizedSeq_of_nonempty hne p, ← EReal.coe_natCast, ← EReal.coe_mul,
            ← EReal.coe_sub]
        have hle_sup : ((p : ℝ) * t - regularizedSeq a φ p : EReal) ≤
            ⨆ q : {q : ℕ // (q : ℝ≥0∞) ≤ φ t},
              (q : EReal) * (t : EReal) - extendedRegularizedSeq a φ q := by
          rw [hterm]
          exact le_iSup (fun q : {q : ℕ // (q : ℝ≥0∞) ≤ φ t} ↦
            (q : EReal) * (t : EReal) - extendedRegularizedSeq a φ q) ⟨p, hp⟩
        exact (not_le_of_gt hr_sup) (le_trans (EReal.coe_le_coe_iff.mpr hp_gt.le) hle_sup)

/-! ### Section 5.9: Extended trace reconstruction (Theorem 5.2 `(i)` and `(v)`) -/

/-- Theorem 5.2 item `(i)`: when `φ = ⊤` and `slopeLiminf a = ⊥` (so `J^⊤ = ∅`),
`extendedRegularizedSeq a ⊤ p` is reconstructed from `extendedRegularizingTrace a ⊤` over
`{⊥} ∪ J^⊤` (and equally over `{⊥} ∪ ℝ`) as `a 0` at `p = 0` and `⊥` for `p ≥ 1`. -/
theorem extendedRegularizedSeq_eq_iSup_of_slopeLiminf_eq_bot {a : ℕ → ℝ} (ha : slopeLiminf a = ⊥)
    (p : ℕ) :
    extendedRegularizedSeq a ⊤ p =
      ⨆ k : {x : EReal // x = ⊥ ∨ x ≠ ⊤},
        (p : EReal) * k.1 - extendedRegularizingTrace a ⊤ k.1 := by
  have ⟨h0, hpos⟩ := extendedRegularizedSeq_top_of_slopeLiminf_eq_bot ha
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [h0]
    refine le_antisymm ?_ (iSup_le fun ⟨x, hx⟩ ↦ ?_)
    · refine le_trans ?_ (le_iSup (fun k : {x : EReal // x = ⊥ ∨ x ≠ ⊤} ↦
        ((0 : ℕ) : EReal) * k.1 - extendedRegularizingTrace a ⊤ k.1) ⟨⊥, Or.inl rfl⟩)
      simp
    · rcases hx with rfl | htop
      · simp
      · induction x with
        | bot => simp
        | top => exact absurd rfl htop
        | coe t =>
          rw [(extendedRegularizingTrace_top_of_slopeLiminf_eq_bot ha).2.1 t, EReal.sub_top]
          exact bot_le
  · rw [hpos p hp, eq_comm, eq_bot_iff]
    refine iSup_le fun ⟨x, hx⟩ ↦ ?_
    rcases hx with rfl | htop
    · rw [extendedRegularizingTrace_bot,
        EReal.mul_bot_of_pos (by exact_mod_cast hp : (0 : EReal) < (p : EReal)), EReal.bot_sub]
    · induction x with
      | bot =>
        rw [extendedRegularizingTrace_bot,
          EReal.mul_bot_of_pos (by exact_mod_cast hp : (0 : EReal) < (p : EReal)), EReal.bot_sub]
      | top => exact absurd rfl htop
      | coe t =>
        rw [(extendedRegularizingTrace_top_of_slopeLiminf_eq_bot ha).2.1 t, EReal.sub_top]

/-- Theorem 5.2 item `(v)` over `ℝ`: when `IsRegularizingFun φ ∨ φ = ⊤` and
`(regularizingDomain a φ).Nonempty`, extending `A^φ(t) = ⊤` off `J^φ` allows replacing
`sup_{t ∈ J^φ : φ(t) ≥ p}` by `sup_{t ∈ ℝ : φ(t) ≥ p}` (and `sup_{t ∈ ℝ}` when `φ = ⊤`). -/
theorem regularizedSeq_eq_iSup_extendedTrace_real {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (hne : (regularizingDomain a φ).Nonempty) (p : ℕ) :
    ((regularizedSeq a φ p : ℝ) : EReal) =
      ⨆ t : {t : ℝ // (p : ℝ≥0∞) ≤ φ t},
        (p : EReal) * (t.1 : EReal) - extendedRegularizingTrace a φ (t.1 : EReal) := by
  refine le_antisymm ?_ (iSup_le fun ⟨t, hp⟩ ↦ ?_)
  · by_contra hlt
    obtain ⟨r, hr_sup, hr_cm⟩ := EReal.exists_between_coe_real (lt_of_not_ge hlt)
    have hr_lt : r < regularizedSeq a φ p := EReal.coe_lt_coe_iff.mp hr_cm
    rw [regularizedSeq_eq_ciSup_regularizingTrace hφ hne p] at hr_lt
    have : Nonempty {t : ℝ // t ∈ regularizingDomain a φ ∧ (p : ℝ≥0∞) ≤ φ t} := by
      rcases hφ with hreg | rfl
      · obtain ⟨t₀, ht₀, hp₀⟩ := hreg.exists_mem_regularizingDomain_natCast_le a p
        exact ⟨⟨t₀, ht₀, hp₀⟩⟩
      · obtain ⟨t₀, ht₀⟩ := hne
        exact ⟨⟨t₀, ht₀, le_top⟩⟩
    obtain ⟨⟨t, ht_dom, hp_t⟩, ht_gt⟩ := exists_lt_of_lt_ciSup hr_lt
    have hterm : (((p : ℝ) * t - regularizingTrace a φ t : ℝ) : EReal) =
        (p : EReal) * (t : EReal) - extendedRegularizingTrace a φ (t : EReal) := by
      rw [extendedRegularizingTrace_coe_of_mem ht_dom, ← EReal.coe_natCast, ← EReal.coe_mul,
        ← EReal.coe_sub]
    have hle_sup : (((p : ℝ) * t - regularizingTrace a φ t : ℝ) : EReal) ≤
        ⨆ s : {s : ℝ // (p : ℝ≥0∞) ≤ φ s},
          (p : EReal) * (s.1 : EReal) - extendedRegularizingTrace a φ (s.1 : EReal) := by
      rw [hterm]
      exact le_iSup (fun s : {s : ℝ // (p : ℝ≥0∞) ≤ φ s} ↦
        (p : EReal) * (s.1 : EReal) - extendedRegularizingTrace a φ (s.1 : EReal)) ⟨t, hp_t⟩
    exact (not_le_of_gt hr_sup) (le_trans (EReal.coe_le_coe_iff.mpr ht_gt.le) hle_sup)
  · by_cases ht_dom : t ∈ regularizingDomain a φ
    · rw [extendedRegularizingTrace_coe_of_mem ht_dom, ← EReal.coe_natCast, ← EReal.coe_mul,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact mul_sub_regularizingTrace_le_regularizedSeq hφ ht_dom hp
    · rw [extendedRegularizingTrace_coe_of_not_mem ht_dom, EReal.sub_top]
      exact bot_le

/-- Unified extended Theorem 5.2 covering all kernels `IsRegularizingFun φ ∨ φ = ⊤` and all
sequences `a : ℕ → ℝ` (including `J^φ = ∅`) over `{-∞} ∪ ℝ` with stripe guard
`k = ⊥ ∨ (k ≠ ⊤ ∧ (p : ℝ≥0∞) ≤ φ k.toReal)`. -/
theorem extendedRegularizedSeq_eq_iSup_extendedTrace {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hφ : IsRegularizingFun φ ∨ φ = ⊤) (p : ℕ) :
    extendedRegularizedSeq a φ p =
      ⨆ k : {x : EReal // x = ⊥ ∨ (x ≠ ⊤ ∧ (p : ℝ≥0∞) ≤ φ x.toReal)},
        (p : EReal) * k.1 - extendedRegularizingTrace a φ k.1 := by
  by_cases hne : (regularizingDomain a φ).Nonempty
  · rw [extendedRegularizedSeq_of_nonempty hne p]
    refine le_antisymm ?_ (iSup_le fun ⟨x, hx⟩ ↦ ?_)
    · rw [regularizedSeq_eq_iSup_extendedTrace_real hφ hne p]
      refine iSup_le fun ⟨t, hp⟩ ↦ ?_
      exact le_iSup (fun k : {x : EReal // x = ⊥ ∨ (x ≠ ⊤ ∧ (p : ℝ≥0∞) ≤ φ x.toReal)} ↦
        (p : EReal) * k.1 - extendedRegularizingTrace a φ k.1)
        ⟨(t : EReal), Or.inr ⟨EReal.coe_ne_top t, by simpa using hp⟩⟩
    · induction x with
      | bot =>
        rcases Nat.eq_zero_or_pos p with rfl | hp0
        · simp
        · rw [extendedRegularizingTrace_bot,
            EReal.mul_bot_of_pos (by exact_mod_cast hp0 : (0 : EReal) < (p : EReal)), EReal.bot_sub]
          exact bot_le
      | top =>
        rcases hx with hbot | ⟨htop, -⟩
        · exact absurd hbot top_ne_bot
        · exact absurd rfl htop
      | coe t =>
        rcases hx with hbot | ⟨-, hp⟩
        · exact absurd hbot (EReal.coe_ne_bot t)
        · simp only [EReal.toReal_coe] at hp
          by_cases ht_dom : t ∈ regularizingDomain a φ
          · rw [extendedRegularizingTrace_coe_of_mem ht_dom, ← EReal.coe_natCast, ← EReal.coe_mul,
              ← EReal.coe_sub, EReal.coe_le_coe_iff]
            exact mul_sub_regularizingTrace_le_regularizedSeq hφ ht_dom hp
          · rw [extendedRegularizingTrace_coe_of_not_mem ht_dom, EReal.sub_top]
            exact bot_le
  · have htop : φ = ⊤ := by
      rcases hφ with hreg | rfl
      · exact absurd (hreg.regularizingDomain_nonempty a) hne
      · rfl
    subst htop
    have ha : slopeLiminf a = ⊥ := by
      by_contra hnb
      exact hne (regularizingDomain_top_nonempty_iff.mpr hnb)
    rw [extendedRegularizedSeq_eq_iSup_of_slopeLiminf_eq_bot ha p]
    refine le_antisymm (iSup_le fun ⟨x, hx⟩ ↦ ?_) (iSup_le fun ⟨x, hx⟩ ↦ ?_)
    · rcases hx with rfl | hnt
      · exact le_iSup (fun k : {x : EReal // x = ⊥ ∨ (x ≠ ⊤ ∧ (p : ℝ≥0∞) ≤ (⊤ : ℝ≥0∞))} ↦
          (p : EReal) * k.1 - extendedRegularizingTrace a ⊤ k.1) ⟨⊥, Or.inl rfl⟩
      · exact le_iSup (fun k : {x : EReal // x = ⊥ ∨ (x ≠ ⊤ ∧ (p : ℝ≥0∞) ≤ (⊤ : ℝ≥0∞))} ↦
          (p : EReal) * k.1 - extendedRegularizingTrace a ⊤ k.1) ⟨x, Or.inr ⟨hnt, le_top⟩⟩
    · rcases hx with rfl | ⟨hnt, _⟩
      · exact le_iSup (fun k : {x : EReal // x = ⊥ ∨ x ≠ ⊤} ↦
          (p : EReal) * k.1 - extendedRegularizingTrace a ⊤ k.1) ⟨⊥, Or.inl rfl⟩
      · exact le_iSup (fun k : {x : EReal // x = ⊥ ∨ x ≠ ⊤} ↦
          (p : EReal) * k.1 - extendedRegularizingTrace a ⊤ k.1) ⟨x, Or.inr hnt⟩

end

end Papers.arxiv_2307_07902
