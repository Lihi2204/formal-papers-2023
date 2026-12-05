module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Bixuan Li, Nikita Shulga,
   "Metrical properties of the product of partial quotients with geometric mean in continued
   fractions", arXiv:2309.00353, https://arxiv.org/abs/2309.00353. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00353.LowerBoundCantor
public import PaperLib.Algebra.ContinuedFractions.Cylinders

/-!
# Fundamental Intervals, Exact Length Bounds, and Repaired Sibling Gap

Formalization of `§4.1` of `arXiv:2309.00353` under standard Lean axioms:

1. **Fundamental intervals (`fundInterval`)**: closed-cylinder unions `J_n(a_1, …, a_n)` (`J_0 =
   [0, 1]`), exact image and `Icc` characterizations (`fundInterval_eq_Icc`), compactness,
   measurability, nesting, and inclusion `lowerCantorSet ⊆ ⋃ J_n`.
2. **Exact diameters and `\eqref{J1}`, `\eqref{J3}`, `\eqref{J4}`**: exact length
   `diam_fundInterval_eq`, large-digit bounds (`diam_fundInterval_largeDigit_bounds`), `2`-pad
   bounds (`diam_fundInterval_pad2_bounds`, `diam_fundInterval_pad2_rel_bounds`), `𝒰`-block bounds
   (`diam_fundInterval_uBlock_bounds`), and `tendsto_diam_fundInterval_zero` convergence.
3. **Repaired sibling gap (`\eqref{gap}` repaired)**: explicit lower separation
   `(1 / (6 * M)) * diam J_n ≤ dist x y` (`dist_fundInterval_ge_of_ne`) and prefix-agreement
   consequence (`cfDigit_eq_of_mem_lowerCantorSet_of_dist_lt`).
-/

public section

namespace Papers.arxiv_2309_00353

open Filter Function GenContFract MeasureTheory Set
open scoped ENNReal Topology

/-! ### Fundamental Intervals `fundInterval` -/

/-- Fundamental interval `J_len(a_1, …, a_len)` of order `len`, with `J_0 = [0, 1]` and
`J_len = ⋃_{b : stepConstraint (len + 1) b} closedCylinder (update a (len + 1) b) (len + 1)`. -/
noncomputable def fundInterval (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ)
    (len : ℕ) (a : ℕ → ℕ) : Set ℝ :=
  if len = 0 then Icc (0 : ℝ) 1
  else ⋃ (b : ℕ) (_ : stepConstraint d t B s M N n (len + 1) b),
    closedCylinder (Function.update a (len + 1) b) (len + 1)

section FundIntervals

variable {d t : ℕ} {B s : ℝ} {M N : ℕ} {n : ℕ → ℕ}

private lemma exists_least_diff {a b : ℕ → ℕ} {len : ℕ}
    (hne : ∃ j, 1 ≤ j ∧ j ≤ len ∧ a j ≠ b j) :
    ∃ k, 1 ≤ k ∧ k ≤ len ∧ a k ≠ b k ∧ ∀ j, 1 ≤ j → j < k → a j = b j := by
  classical
  have hk := Nat.find_spec hne
  exact ⟨Nat.find hne, hk.1, hk.2.1, hk.2.2, fun j hj1 hjk ↦ by
    by_contra hjb; exact Nat.find_min hne hjk ⟨hj1, hjk.le.trans hk.2.1, hjb⟩⟩

private lemma update_pos_of_pos {a : ℕ → ℕ} {len b : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j) (hb : 1 ≤ b) :
    ∀ j, 1 ≤ j → j ≤ len + 1 → 1 ≤ Function.update a (len + 1) b j := fun j h1 h2 ↦
  if hj : j = len + 1 then by subst hj; simpa using hb
  else by simpa [hj] using ha j h1 (by omega)

theorem admissiblePrefix_one_le (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1)
    (h : IsValidSchedule d t n) {len : ℕ} {a : ℕ → ℕ}
    (ha : admissiblePrefix d t B s M N n len a) :
    ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j :=
  fun j h1 h2 ↦ one_le_of_stepConstraint hd hB hs0 hs1 h h1
    ((admissiblePrefix_iff d t B s M N n len a).mp ha j h1 h2)

theorem admissiblePrefix_mono {m len : ℕ} (hml : m ≤ len) {a : ℕ → ℕ}
    (ha : admissiblePrefix d t B s M N n len a) :
    admissiblePrefix d t B s M N n m a :=
  (admissiblePrefix_iff d t B s M N n m a).mpr fun idx h1 h2 ↦
    (admissiblePrefix_iff d t B s M N n len a).mp ha idx h1 (h2.trans hml)

theorem fundInterval_def (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ)
    (len : ℕ) (a : ℕ → ℕ) :
    fundInterval d t B s M N n len a = if len = 0 then Icc (0 : ℝ) 1
      else ⋃ (b : ℕ) (_ : stepConstraint d t B s M N n (len + 1) b),
        closedCylinder (Function.update a (len + 1) b) (len + 1) := by rfl

@[simp] theorem fundInterval_zero (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ) (a : ℕ → ℕ) :
    fundInterval d t B s M N n 0 a = Icc (0 : ℝ) 1 := by simp [fundInterval_def]

theorem fundInterval_of_pos {len : ℕ} (hlen : 1 ≤ len) (a : ℕ → ℕ) :
    fundInterval d t B s M N n len a =
      ⋃ (b : ℕ) (_ : stepConstraint d t B s M N n (len + 1) b),
        closedCylinder (Function.update a (len + 1) b) (len + 1) := by
  rw [fundInterval_def, ite_eq_right_iff.mpr (by omega)]

theorem fundInterval_succ (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ)
    (len : ℕ) (a : ℕ → ℕ) :
    fundInterval d t B s M N n (len + 1) a =
      ⋃ (b : ℕ) (_ : stepConstraint d t B s M N n (len + 2) b),
        closedCylinder (Function.update a (len + 2) b) (len + 2) :=
  fundInterval_of_pos (Nat.succ_pos len) a

theorem fundInterval_congr {len : ℕ} {a b : ℕ → ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ len → a j = b j) :
    fundInterval d t B s M N n len a = fundInterval d t B s M N n len b := by
  rcases Nat.eq_zero_or_pos len with rfl | hpos
  · simp [fundInterval_zero]
  · rw [fundInterval_of_pos hpos, fundInterval_of_pos hpos]
    refine iUnion₂_congr fun c _ ↦ closedCylinder_congr fun j h1 h2 ↦ ?_
    by_cases hj : j = len + 1
    · subst hj; simp
    · simp [Function.update_of_ne hj, h j h1 (by omega)]

theorem fundInterval_subset_closedCylinder (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (M N : ℕ) (h : IsValidSchedule d t n) {len : ℕ} (hlen : 1 ≤ len)
    {a : ℕ → ℕ} (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j) :
    fundInterval d t B s M N n len a ⊆ closedCylinder a len := by
  rw [fundInterval_of_pos hlen]; refine iUnion₂_subset fun b hb ↦ ?_
  have hsub := closedCylinder_succ_subset
    (update_pos_of_pos ha (one_le_of_stepConstraint hd hB hs0 hs1 h (by omega) hb))
  rwa [closedCylinder_congr fun j _ (h2 : j ≤ len) ↦
    Function.update_of_ne (by omega : j ≠ len + 1) b a] at hsub

theorem closedCylinder_succ_subset_fundInterval {len : ℕ} (hlen : 1 ≤ len) {a : ℕ → ℕ}
    (ha : stepConstraint d t B s M N n (len + 1) (a (len + 1))) :
    closedCylinder a (len + 1) ⊆ fundInterval d t B s M N n len a := by
  rw [fundInterval_of_pos hlen]
  exact subset_iUnion₂_of_subset (a (len + 1)) ha (by rw [Function.update_eq_self])

theorem fundInterval_succ_subset (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1)
    (h : IsValidSchedule d t n) {len : ℕ} {a : ℕ → ℕ}
    (ha : admissiblePrefix d t B s M N n (len + 1) a) :
    fundInterval d t B s M N n (len + 1) a ⊆ fundInterval d t B s M N n len a := by
  have hpos := admissiblePrefix_one_le hd hB hs0 hs1 h ha
  have hsub := fundInterval_subset_closedCylinder hd hB hs0 hs1 M N h
    (Nat.succ_pos len) hpos
  rcases Nat.eq_zero_or_pos len with rfl | hlen
  · rw [fundInterval_zero]
    exact hsub.trans (closedCylinder_subset_Icc_zero_one fun j h1 _ ↦ hpos j h1 (by omega))
  · exact hsub.trans (closedCylinder_succ_subset_fundInterval hlen
      ((admissiblePrefix_iff d t B s M N n (len + 1) a).mp ha (len + 1) (by omega) le_rfl))

theorem fundInterval_mono_subset (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1)
    (h : IsValidSchedule d t n) {k len : ℕ} (hkl : k ≤ len) {a : ℕ → ℕ}
    (ha : admissiblePrefix d t B s M N n len a) :
    fundInterval d t B s M N n len a ⊆ fundInterval d t B s M N n k a := by
  induction len, hkl using Nat.le_induction with
  | base => exact Subset.rfl
  | succ m _ ih =>
    exact Subset.trans (fundInterval_succ_subset hd hB hs0 hs1 h ha)
      (ih (admissiblePrefix_mono (Nat.le_succ m) ha))

theorem cfDigit_admissiblePrefix_of_mem_lowerCantorSet {x : ℝ}
    (hx : x ∈ lowerCantorSet d t B s M N n) (len : ℕ) :
    admissiblePrefix d t B s M N n len (cfDigit x) :=
  (admissiblePrefix_iff d t B s M N n len (cfDigit x)).mpr fun idx h1 _ ↦
    (mem_lowerCantorSet_iff.mp hx).2 idx h1

theorem mem_fundInterval_of_mem_lowerCantorSet (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (h : IsValidSchedule d t n) {x : ℝ}
    (hx : x ∈ lowerCantorSet d t B s M N n) (len : ℕ) (hlen : 1 ≤ len) :
    x ∈ fundInterval d t B s M N n len (cfDigit x) := by
  have hx' := mem_lowerCantorSet_iff.mp hx
  exact closedCylinder_succ_subset_fundInterval hlen (hx'.2 (len + 1) (by omega))
    (cylinder_subset_closedCylinder _ _ (mem_cylinder_of_cfDigit_eq hx'.1
      (fun j hj _ ↦ one_le_of_stepConstraint hd hB hs0 hs1 h hj (hx'.2 j hj))
      fun _ _ _ ↦ rfl))

private lemma iUnion_Icc_inv_eq {L U : ℕ} (hL : 1 ≤ L) (hLU : L ≤ U) :
    (⋃ (b : ℕ) (_ : L ≤ b ∧ b ≤ U), Icc (1 / ((b : ℝ) + 1)) (1 / (b : ℝ))) =
      Icc (1 / ((U : ℝ) + 1)) (1 / (L : ℝ)) := by
  ext u; simp only [mem_iUnion, mem_Icc, exists_prop]; constructor
  · rintro ⟨b, ⟨hb1, hb2⟩, hlo, hhi⟩
    exact ⟨(one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hb2)).trans hlo,
      hhi.trans (one_div_le_one_div_of_le (Nat.cast_pos.mpr hL) (by exact_mod_cast hb1))⟩
  · rintro ⟨hu1, hu2⟩; have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu1
    rcases eq_or_lt_of_le hu1 with rfl | hu_gt
    · exact ⟨U, ⟨hLU, le_rfl⟩, le_rfl, one_div_le_one_div_of_le
        (Nat.cast_pos.mpr (hL.trans hLU)) (by exact_mod_cast Nat.le_succ U)⟩
    · have hinv_lo : (L : ℝ) ≤ u⁻¹ := by
        rwa [le_inv_comm₀ (Nat.cast_pos.mpr hL) hu_pos, ← one_div]
      have hinv_hi : u⁻¹ < (U : ℝ) + 1 := by
        rwa [inv_lt_comm₀ hu_pos (by positivity), ← one_div]
      refine ⟨Nat.floor u⁻¹, ⟨Nat.le_floor hinv_lo, Nat.lt_succ_iff.mp
        ((Nat.floor_lt (inv_nonneg.mpr hu_pos.le)).mpr (by exact_mod_cast hinv_hi))⟩,
        ?_, ?_⟩
      · rw [one_div, inv_le_comm₀ (by positivity) hu_pos]
        exact (Nat.lt_floor_add_one u⁻¹).le
      · rw [one_div, le_inv_comm₀ hu_pos
          (Nat.cast_pos.mpr (hL.trans (Nat.le_floor hinv_lo)))]
        exact Nat.floor_le (inv_nonneg.mpr hu_pos.le)

theorem fundInterval_eq_image_Icc (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1)
    (hM : 1 ≤ M) (h : IsValidSchedule d t n) {len : ℕ} (hlen : 1 ≤ len) {a : ℕ → ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j) :
    fundInterval d t B s M N n len a = cylinderParamEval a len ''
      Icc (1 / ((stepHi d t B s M N n (len + 1) : ℝ) + 1))
        (1 / (stepLo d t B s N n (len + 1) : ℝ)) := by
  have hL := one_le_stepLo (N := N) hd hB hs0 hs1 h (by omega : 1 ≤ len + 1)
  rw [fundInterval_of_pos hlen, ← iUnion_Icc_inv_eq hL
    (stepLo_le_stepHi (N := N) hd hB hs0 hs1 hM h (by omega)), image_iUnion₂]
  simp only [stepConstraint_iff_mem_Icc]; refine iUnion₂_congr fun b ⟨hb1, _⟩ ↦ ?_
  rw [closedCylinder_eq_image (update_pos_of_pos ha (hL.trans hb1))]
  have hb_real : (1 : ℝ) ≤ b := by exact_mod_cast hL.trans hb1
  have hcon := fun w : ℝ ↦ cylinderParamEval_congr
    (fun j (_ : 1 ≤ j) (h2 : j ≤ len) ↦ Function.update_of_ne (by omega : j ≠ len + 1) b a) w
  ext x; constructor
  · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩; have hpos : 0 < (b : ℝ) + w := by linarith
    refine ⟨1 / ((b : ℝ) + w), ⟨one_div_le_one_div_of_le hpos (by linarith),
      one_div_le_one_div_of_le (by positivity) (by linarith)⟩, ?_⟩
    rw [cylinderParamEval_succ _ len (by simpa using hpos), Function.update_self,
      gaussBranch_eq_inv, one_div, hcon]
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩; have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu1
    have hge : (b : ℝ) ≤ u⁻¹ := by rwa [le_inv_comm₀ (by positivity) hu_pos, ← one_div]
    have hle : u⁻¹ ≤ (b : ℝ) + 1 := by
      rwa [inv_le_comm₀ hu_pos (by positivity), ← one_div]
    refine ⟨u⁻¹ - (b : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
    have hpos_u : 0 < (b : ℝ) + (u⁻¹ - (b : ℝ)) := by linarith
    rw [cylinderParamEval_succ _ len (by simpa using hpos_u),
      Function.update_self, gaussBranch_eq_inv,
      show ((b : ℝ) + (u⁻¹ - (b : ℝ)))⁻¹ = u by ring_nf; exact inv_inv u, hcon]

theorem fundInterval_eq_Icc (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1)
    (hM : 1 ≤ M) (h : IsValidSchedule d t n) {len : ℕ} (hlen : 1 ≤ len) {a : ℕ → ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j) :
    let u := 1 / ((stepHi d t B s M N n (len + 1) : ℝ) + 1)
    let v := 1 / (stepLo d t B s N n (len + 1) : ℝ)
    fundInterval d t B s M N n len a =
      if Even len then Icc (cylinderParamEval a len u) (cylinderParamEval a len v)
      else Icc (cylinderParamEval a len v) (cylinderParamEval a len u) := by
  dsimp only
  let u : ℝ := 1 / ((stepHi d t B s M N n (len + 1) : ℝ) + 1)
  let v : ℝ := 1 / (stepLo d t B s N n (len + 1) : ℝ)
  have hL := one_le_stepLo (N := N) hd hB hs0 hs1 h (by omega : 1 ≤ len + 1)
  have hLU := stepLo_le_stepHi (N := N) hd hB hs0 hs1 hM h (by omega : 1 ≤ len + 1)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have huv : u ≤ v := one_div_le_one_div_of_le (Nat.cast_pos.mpr hL)
    (by exact_mod_cast
      (by omega : stepLo d t B s N n (len + 1) ≤ stepHi d t B s M N n (len + 1) + 1))
  have hcont :=
    (continuousOn_cylinderParamEval ha).mono fun _ (hz : _ ∈ Icc u v) ↦ hu0.trans hz.1
  rw [fundInterval_eq_image_Icc hd hB hs0 hs1 hM h hlen ha]
  rcases Nat.even_or_odd len with he | ho
  · rw [ite_eq_left he]; refine Subset.antisymm ?_ (intermediate_value_Icc huv hcont)
    rintro _ ⟨w, hw, rfl⟩; have hm := (strictMonoOn_cylinderParamEval_of_even ha he).monotoneOn
    exact ⟨hm hu0 (hu0.trans hw.1) hw.1, hm (hu0.trans hw.1) (hu0.trans huv) hw.2⟩
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
    refine Subset.antisymm ?_ (intermediate_value_Icc' huv hcont)
    rintro _ ⟨w, hw, rfl⟩; have hm := (strictAntiOn_cylinderParamEval_of_odd ha ho).antitoneOn
    exact ⟨hm (hu0.trans hw.1) (hu0.trans huv) hw.2, hm hu0 (hu0.trans hw.1) hw.1⟩

theorem isCompact_fundInterval (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1)
    (hM : 1 ≤ M) (h : IsValidSchedule d t n) (len : ℕ) {a : ℕ → ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j) :
    IsCompact (fundInterval d t B s M N n len a) := by
  rcases Nat.eq_zero_or_pos len with rfl | hlen
  · rw [fundInterval_zero]; exact isCompact_Icc
  · rw [fundInterval_eq_Icc hd hB hs0 hs1 hM h hlen ha]; split_ifs <;> exact isCompact_Icc

theorem isClosed_fundInterval (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1)
    (hM : 1 ≤ M) (h : IsValidSchedule d t n) (len : ℕ) {a : ℕ → ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j) :
    IsClosed (fundInterval d t B s M N n len a) :=
  (isCompact_fundInterval hd hB hs0 hs1 hM h len ha).isClosed

theorem measurableSet_fundInterval (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ)
    (len : ℕ) (a : ℕ → ℕ) : MeasurableSet (fundInterval d t B s M N n len a) := by
  rcases Nat.eq_zero_or_pos len with rfl | hlen
  · rw [fundInterval_zero]; exact measurableSet_Icc
  · rw [fundInterval_of_pos hlen]
    exact MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ measurableSet_closedCylinder _ _

theorem nonempty_fundInterval (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1)
    (hM : 1 ≤ M) (h : IsValidSchedule d t n) (len : ℕ) {a : ℕ → ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j) :
    (fundInterval d t B s M N n len a).Nonempty := by
  rcases Nat.eq_zero_or_pos len with rfl | hlen
  · rw [fundInterval_zero]; exact nonempty_Icc.mpr zero_le_one
  · rw [fundInterval_eq_image_Icc hd hB hs0 hs1 hM h hlen ha]
    have hL := one_le_stepLo (N := N) hd hB hs0 hs1 h (by omega : 1 ≤ len + 1)
    have hLU := stepLo_le_stepHi (N := N) hd hB hs0 hs1 hM h (by omega : 1 ≤ len + 1)
    exact (nonempty_Icc.mpr (one_div_le_one_div_of_le (Nat.cast_pos.mpr hL)
      (by exact_mod_cast (by omega :
        stepLo d t B s N n (len + 1) ≤ stepHi d t B s M N n (len + 1) + 1)))).image _

theorem fundInterval_subset_Ico_zero_one (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (h : IsValidSchedule d t n) {len : ℕ} (hlen : 1 ≤ len) {a : ℕ → ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j) :
    fundInterval d t B s M N n len a ⊆ Ico (0 : ℝ) 1 := by
  rw [fundInterval_of_pos hlen]
  exact iUnion₂_subset fun b hb ↦ (closedCylinder_subset_Ioo_zero_one_of_two_le (by omega)
    (update_pos_of_pos ha (one_le_of_stepConstraint hd hB hs0 hs1 h (by omega) hb))).trans
    Ioo_subset_Ico_self

/-! ### Exact Diameter and `\eqref{J1}`, `\eqref{J3}`, `\eqref{J4}` -/

private lemma cfDenSeq_prev_le_self {a : ℕ → ℕ} {len : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j) :
    (0 : ℝ) < cfDenSeq a len ∧ (0 : ℝ) ≤ cfDenSeq a (len - 1) ∧
      (cfDenSeq a (len - 1) : ℝ) ≤ cfDenSeq a len :=
  ⟨Nat.cast_pos.mpr (cfDenSeq_pos ha), Nat.cast_nonneg _,
    by exact_mod_cast cfDenSeq_mono ha (Nat.sub_le len 1)⟩

theorem diam_fundInterval_eq (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1)
    (hM : 1 ≤ M) (h : IsValidSchedule d t n) {len : ℕ} (hlen : 1 ≤ len) {a : ℕ → ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j) :
    Metric.diam (fundInterval d t B s M N n len a) =
      ((stepHi d t B s M N n (len + 1) + 1 - stepLo d t B s N n (len + 1) : ℕ) : ℝ) /
        ((((stepHi d t B s M N n (len + 1) : ℝ) + 1) * (cfDenSeq a len : ℝ) +
            (cfDenSeq a (len - 1) : ℝ)) *
          ((stepLo d t B s N n (len + 1) : ℝ) * (cfDenSeq a len : ℝ) +
            (cfDenSeq a (len - 1) : ℝ))) := by
  let L := stepLo d t B s N n (len + 1); let U := stepHi d t B s M N n (len + 1)
  let u : ℝ := 1 / ((U : ℝ) + 1); let v : ℝ := 1 / (L : ℝ)
  have hL := one_le_stepLo (N := N) hd hB hs0 hs1 h (by omega : 1 ≤ len + 1)
  have hLU := stepLo_le_stepHi (N := N) hd hB hs0 hs1 hM h (by omega : 1 ≤ len + 1)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have huv : u < v :=
    one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hL) (by exact_mod_cast (by omega : L < U + 1))
  obtain ⟨hq, hqp, _⟩ := cfDenSeq_prev_le_self ha
  have hsub := cylinderParamEval_sub ha hu0 hv0; rw [cfDenPrev_eq_sub_one a hlen] at hsub
  have hdiam : Metric.diam (fundInterval d t B s M N n len a) =
      (v - u) / (((cfDenSeq a len : ℝ) + v * (cfDenSeq a (len - 1) : ℝ)) *
        ((cfDenSeq a len : ℝ) + u * (cfDenSeq a (len - 1) : ℝ))) := by
    rw [fundInterval_eq_Icc hd hB hs0 hs1 hM h hlen ha]
    rcases Nat.even_or_odd len with he | ho
    · rw [ite_eq_left he,
        Real.diam_Icc (strictMonoOn_cylinderParamEval_of_even ha he hu0 hv0 huv).le,
        hsub, he.neg_one_pow, one_mul]
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho),
        Real.diam_Icc (strictAntiOn_cylinderParamEval_of_odd ha ho hu0 hv0 huv).le,
        ← neg_sub (cylinderParamEval a len v), hsub, ho.neg_one_pow, neg_one_mul, neg_div,
        neg_neg, mul_comm]
  rw [hdiam, Nat.cast_sub (by omega : L ≤ U + 1), Nat.cast_add, Nat.cast_one]
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hUr : (0 : ℝ) < (U : ℝ) + 1 := by positivity
  dsimp [u, v, L, U]
  field_simp [hLr.ne', hUr.ne', hq.ne',
    (by positivity : (L : ℝ) * cfDenSeq a len + cfDenSeq a (len - 1) ≠ 0),
    (by positivity : ((U : ℝ) + 1) * cfDenSeq a len + cfDenSeq a (len - 1) ≠ 0)]

theorem diam_fundInterval_largeDigit_bounds (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (hM : 1 ≤ M) (h : IsValidSchedule d t n) {len k i : ℕ} (hlen : 1 ≤ len)
    {a : ℕ → ℕ} (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j)
    (hcls : classifyIndex d t N n (len + 1) = .largeDigit k i) :
    1 / (2 ^ 5 * optA B d (n k) s i ^ (n k) * (cfDenSeq a len : ℝ) ^ 2) ≤
        Metric.diam (fundInterval d t B s M N n len a) ∧
      Metric.diam (fundInterval d t B s M N n len a) ≤
        1 / (optA B d (n k) s i ^ (n k) * (cfDenSeq a len : ℝ) ^ 2) := by
  obtain ⟨hk, -, -, -, -⟩ := classifyIndex_eq_largeDigit_imp hd h (by omega) hcls
  have hnk := h.one_le hk; let L := digitLo B d s n k i; let U := digitHi B d s n k i
  let X : ℝ := optA B d (n k) s i ^ (n k)
  have hX1 : 1 ≤ X := one_le_pow₀ (one_le_optA hB d hnk hs0 hs1 i)
  have hLU := digitLo_le_digitHi hB d hs0 hs1 hnk i
  obtain ⟨hq, hqp0, hqp_le⟩ := cfDenSeq_prev_le_self ha
  have hdiam := diam_fundInterval_eq (N := N) hd hB hs0 hs1 hM h hlen ha
  rw [show stepLo d t B s N n (len + 1) = L by rw [stepLo_def, hcls],
    show stepHi d t B s M N n (len + 1) = U by rw [stepHi_def, hcls]] at hdiam
  have hsub_nat : ((U + 1 - L : ℕ) : ℝ) = (U : ℝ) + 1 - (L : ℝ) := by
    rw [Nat.cast_sub (by omega : L ≤ U + 1), Nat.cast_add, Nat.cast_one]
  have hnum_ge := hsub_nat ▸ digitHi_add_one_sub_digitLo_ge hB d hs0 hs1 hnk i
  have hnum_le := hsub_nat ▸ digitHi_add_one_sub_digitLo_le hB d hs0 hs1 hnk i
  have hXL : X ≤ L := by dsimp [L]; rw [digitLo_def]; exact Nat.le_ceil X
  have hLX : (L : ℝ) < X + 1 := by
    dsimp [L]; rw [digitLo_def]; exact Nat.ceil_lt_add_one (by linarith)
  have hUX : (U : ℝ) ≤ 2 * X := by
    dsimp [U]; rw [digitHi_def]; exact Nat.floor_le (by linarith)
  have hXU : 2 * X < (U : ℝ) + 1 := by
    dsimp [U]; rw [digitHi_def]; exact Nat.lt_floor_add_one (2 * X)
  have hLpos : (0 : ℝ) < L := by linarith
  have hden_pos : 0 < ((U + 1 : ℝ) * cfDenSeq a len + cfDenSeq a (len - 1)) *
      ((L : ℝ) * cfDenSeq a len + cfDenSeq a (len - 1)) := by positivity
  rw [hdiam]; refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) hden_pos, one_mul]
    have hmul := mul_le_mul
      (by nlinarith : (U + 1 : ℝ) * cfDenSeq a len + cfDenSeq a (len - 1) ≤
        4 * X * cfDenSeq a len)
      (by nlinarith : (L : ℝ) * cfDenSeq a len + cfDenSeq a (len - 1) ≤
        4 * X * cfDenSeq a len) (by positivity) (by positivity)
    have hrhs := mul_le_mul_of_nonneg_right hnum_ge
      (by positivity : 0 ≤ 2 ^ 5 * X * (cfDenSeq a len : ℝ) ^ 2)
    linarith [show (4 * X * (cfDenSeq a len : ℝ)) * (4 * X * cfDenSeq a len) =
      (X / 2) * (2 ^ 5 * X * (cfDenSeq a len : ℝ) ^ 2) by ring]
  · rw [div_le_div_iff₀ hden_pos (by positivity), one_mul]
    have hmul := mul_le_mul
      (by nlinarith : 2 * X * cfDenSeq a len ≤
        (U + 1 : ℝ) * cfDenSeq a len + cfDenSeq a (len - 1))
      (by nlinarith : X * cfDenSeq a len ≤
        (L : ℝ) * cfDenSeq a len + cfDenSeq a (len - 1)) (by positivity) (by positivity)
    have hlhs := mul_le_mul_of_nonneg_right hnum_le
      (by positivity : 0 ≤ X * (cfDenSeq a len : ℝ) ^ 2)
    linarith [show (2 * X) * (X * (cfDenSeq a len : ℝ) ^ 2) =
      (2 * X * (cfDenSeq a len : ℝ)) * (X * cfDenSeq a len) by ring]

theorem diam_fundInterval_pad2_bounds (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1)
    (hM : 1 ≤ M) (h : IsValidSchedule d t n) {len : ℕ} (hlen : 1 ≤ len) {a : ℕ → ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j)
    (hcls : classifyIndex d t N n (len + 1) = .pad2) :
    1 / (2 ^ 5 * (cfDenSeq a len : ℝ) ^ 2) ≤
        Metric.diam (fundInterval d t B s M N n len a) ∧
      Metric.diam (fundInterval d t B s M N n len a) ≤
        1 / (2 ^ 2 * (cfDenSeq a len : ℝ) ^ 2) := by
  have hdiam := diam_fundInterval_eq (N := N) hd hB hs0 hs1 hM h hlen ha
  rw [show stepLo d t B s N n (len + 1) = 2 by rw [stepLo_def, hcls],
    show stepHi d t B s M N n (len + 1) = 2 by rw [stepHi_def, hcls]] at hdiam
  simp only [Nat.cast_ofNat] at hdiam; obtain ⟨hq, hqp0, hqp_le⟩ := cfDenSeq_prev_le_self ha
  rw [hdiam]; norm_num only
  exact ⟨one_div_le_one_div_of_le (by positivity) (by nlinarith),
    one_div_le_one_div_of_le (by positivity) (by nlinarith)⟩

theorem cfDenSeq_sq_pad2_bounds {a : ℕ → ℕ} {r len : ℕ} (hr : r ≤ len)
    (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j) (h2 : ∀ m, r < m → m ≤ len → a m = 2) :
    2 ^ (2 * (len - r)) * (cfDenSeq a r : ℝ) ^ 2 ≤ (cfDenSeq a len : ℝ) ^ 2 ∧
      (cfDenSeq a len : ℝ) ^ 2 ≤ 2 ^ (4 * (len - r)) * (cfDenSeq a r : ℝ) ^ 2 := by
  induction len, hr using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    obtain ⟨ih1, ih2⟩ :=
      ih (fun j h1 hj2 ↦ ha j h1 (by omega)) (fun k h1 hk2 ↦ h2 k h1 (by omega))
    have hrec : (cfDenSeq a (m + 1) : ℝ) = 2 * (cfDenSeq a m : ℝ) + (cfDenPrev a m : ℝ) := by
      have hs := cfDenSeq_succ_eq_mul_add_prev a m; rw [h2 (m + 1) (by omega) le_rfl] at hs
      exact_mod_cast hs
    have hqp0 : (0 : ℝ) ≤ cfDenPrev a m := Nat.cast_nonneg _
    have hq_nn : (0 : ℝ) ≤ cfDenSeq a m := Nat.cast_nonneg _
    have hqp_le : (cfDenPrev a m : ℝ) ≤ cfDenSeq a m := by
      exact_mod_cast cfDenPrev_le_cfDenSeq fun j h1 hj2 ↦ ha j h1 (by omega)
    have hpow2 : (2 : ℝ) ^ (2 * (m + 1 - r)) = 4 * 2 ^ (2 * (m - r)) := by
      rw [show 2 * (m + 1 - r) = 2 + 2 * (m - r) by omega, pow_add]; norm_num
    have hpow4 : (2 : ℝ) ^ (4 * (m + 1 - r)) = 16 * 2 ^ (4 * (m - r)) := by
      rw [show 4 * (m + 1 - r) = 4 + 4 * (m - r) by omega, pow_add]; norm_num
    rw [hpow2, hpow4, hrec]
    exact ⟨by nlinarith, by nlinarith⟩

theorem diam_fundInterval_pad2_rel_bounds (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (hM : 1 ≤ M) (h : IsValidSchedule d t n) {r len : ℕ} (hlen : 1 ≤ len)
    (hr : r ≤ len) {a : ℕ → ℕ} (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j)
    (h2 : ∀ m, r < m → m ≤ len → a m = 2)
    (hcls : classifyIndex d t N n (len + 1) = .pad2) :
    1 / (2 ^ (4 * (len - r) + 5) * (cfDenSeq a r : ℝ) ^ 2) ≤
        Metric.diam (fundInterval d t B s M N n len a) ∧
      Metric.diam (fundInterval d t B s M N n len a) ≤
        1 / (2 ^ (2 * (len - r) + 2) * (cfDenSeq a r : ℝ) ^ 2) := by
  obtain ⟨hlo, hhi⟩ := diam_fundInterval_pad2_bounds hd hB hs0 hs1 hM h hlen ha hcls
  obtain ⟨hq_lo, hq_hi⟩ := cfDenSeq_sq_pad2_bounds hr ha h2
  have hqr : (0 : ℝ) < cfDenSeq a r :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j h1 h2 ↦ ha j h1 (h2.trans hr))
  have hql : (0 : ℝ) < cfDenSeq a len := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  exact ⟨le_trans (one_div_le_one_div_of_le (by positivity) (by rw [pow_add]; nlinarith)) hlo,
    hhi.trans (one_div_le_one_div_of_le (by positivity) (by rw [pow_add]; nlinarith))⟩

theorem diam_fundInterval_uBlock_bounds (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (hM : 1 ≤ M) (h : IsValidSchedule d t n) {len step pos : ℕ}
    (hlen : 1 ≤ len) {a : ℕ → ℕ} (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j)
    (hcls : classifyIndex d t N n (len + 1) = .uBlock step pos) :
    1 / (6 * (cfDenSeq a len : ℝ) ^ 2) ≤ Metric.diam (fundInterval d t B s M N n len a) ∧
      Metric.diam (fundInterval d t B s M N n len a) ≤ 1 / (cfDenSeq a len : ℝ) ^ 2 := by
  have hdiam := diam_fundInterval_eq (N := N) hd hB hs0 hs1 hM h hlen ha
  rw [show stepLo d t B s N n (len + 1) = 1 by rw [stepLo_def, hcls],
    show stepHi d t B s M N n (len + 1) = M by rw [stepHi_def, hcls],
    Nat.add_sub_cancel, Nat.cast_one] at hdiam
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨hq, hqp0, hqp_le⟩ := cfDenSeq_prev_le_self ha
  have hden_pos : 0 < (((M : ℝ) + 1) * cfDenSeq a len + cfDenSeq a (len - 1)) *
      ((1 : ℝ) * cfDenSeq a len + cfDenSeq a (len - 1)) := by positivity
  rw [hdiam]; refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) hden_pos, one_mul]
    have hmul := mul_le_mul
      (by nlinarith : ((M : ℝ) + 1) * cfDenSeq a len + cfDenSeq a (len - 1) ≤
        3 * (M : ℝ) * cfDenSeq a len)
      (by linarith : (1 : ℝ) * cfDenSeq a len + cfDenSeq a (len - 1) ≤
        2 * cfDenSeq a len) (by positivity) (by positivity)
    linarith [show (3 * (M : ℝ) * cfDenSeq a len) * (2 * cfDenSeq a len) =
      (M : ℝ) * (6 * (cfDenSeq a len : ℝ) ^ 2) by ring]
  · rw [div_le_div_iff₀ hden_pos (by positivity), one_mul]
    have hmul := mul_le_mul
      (by nlinarith : (M : ℝ) * cfDenSeq a len ≤
        ((M : ℝ) + 1) * cfDenSeq a len + cfDenSeq a (len - 1))
      (by linarith : (cfDenSeq a len : ℝ) ≤
        (1 : ℝ) * cfDenSeq a len + cfDenSeq a (len - 1)) (by positivity) (by positivity)
    linarith [show ((M : ℝ) * cfDenSeq a len) * cfDenSeq a len =
      (M : ℝ) * (cfDenSeq a len : ℝ) ^ 2 by ring]

theorem diam_fundInterval_le (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1)
    (M N : ℕ) (h : IsValidSchedule d t n) {len : ℕ} (hlen : 1 ≤ len) {a : ℕ → ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j) :
    Metric.diam (fundInterval d t B s M N n len a) ≤ 1 / (cfDenSeq a len : ℝ) ^ 2 :=
  (Metric.diam_mono (fundInterval_subset_closedCylinder hd hB hs0 hs1 M N h hlen ha)
      (isCompact_closedCylinder a len).isBounded).trans (diam_closedCylinder_le_one_div_sq ha)

theorem diam_fundInterval_mono (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1)
    (hM : 1 ≤ M) (h : IsValidSchedule d t n) {k len : ℕ} (hkl : k ≤ len) {a : ℕ → ℕ}
    (ha : admissiblePrefix d t B s M N n len a) :
    Metric.diam (fundInterval d t B s M N n len a) ≤
      Metric.diam (fundInterval d t B s M N n k a) :=
  Metric.diam_mono (fundInterval_mono_subset hd hB hs0 hs1 h hkl ha)
    (isCompact_fundInterval hd hB hs0 hs1 hM h k
      (admissiblePrefix_one_le hd hB hs0 hs1 h (admissiblePrefix_mono hkl ha))).isBounded

theorem tendsto_diam_fundInterval_zero (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (M N : ℕ) (h : IsValidSchedule d t n) {a : ℕ → ℕ}
    (ha : ∀ j, 1 ≤ j → 1 ≤ a j) :
    Tendsto (fun len ↦ Metric.diam (fundInterval d t B s M N n len a)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.diam_nonneg) ?_
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [eventually_ge_atTop 1] with len hlen
  have hle := diam_fundInterval_le hd hB hs0 hs1 M N h hlen fun j hj _ ↦ ha j hj
  have hqn : (len : ℝ) ≤ cfDenSeq a len :=
    by exact_mod_cast le_cfDenSeq fun j hj _ ↦ ha j hj
  have hq1 : (1 : ℝ) ≤ cfDenSeq a len :=
    by exact_mod_cast one_le_cfDenSeq fun j hj _ ↦ ha j hj
  exact hle.trans (one_div_le_one_div_of_le (Nat.cast_pos.mpr hlen) (by nlinarith))

/-! ### Repaired Sibling Gap (`\eqref{gap}` Repaired) -/

private lemma abs_param_sub_le_of_nested {a : ℕ → ℕ} {m : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ a j) {x y z w : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hbet : (x ≤ y ∧ y ≤ z ∧ z ≤ w) ∨ (w ≤ z ∧ z ≤ y ∧ y ≤ x)) :
    |cylinderParamEval a m y - cylinderParamEval a m z| ≤
      dist (cylinderParamEval a m x) (cylinderParamEval a m w) := by
  rw [Real.dist_eq]; rcases Nat.even_or_odd m with he | ho
  · have hm := (strictMonoOn_cylinderParamEval_of_even ha he).monotoneOn
    rcases hbet with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr (hm hy hz h2)),
        abs_of_nonpos (sub_nonpos.mpr (hm hx hw (h1.trans (h2.trans h3))))]
      linarith [hm hx hy h1, hm hz hw h3]
    · rw [abs_of_nonneg (sub_nonneg.mpr (hm hz hy h2)),
        abs_of_nonneg (sub_nonneg.mpr (hm hw hx (h1.trans (h2.trans h3))))]
      linarith [hm hw hz h1, hm hy hx h3]
  · have hm := (strictAntiOn_cylinderParamEval_of_odd ha ho).antitoneOn
    rcases hbet with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr (hm hy hz h2)),
        abs_of_nonneg (sub_nonneg.mpr (hm hx hw (h1.trans (h2.trans h3))))]
      linarith [hm hx hy h1, hm hz hw h3]
    · rw [abs_of_nonpos (sub_nonpos.mpr (hm hz hy h2)),
        abs_of_nonpos (sub_nonpos.mpr (hm hw hx (h1.trans (h2.trans h3))))]
      linarith [hm hw hz h1, hm hy hx h3]

private lemma stepHi_sub_stepLo_mul_le (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (hM : 1 ≤ M) (h : IsValidSchedule d t n) {idx : ℕ} (hidx : 1 ≤ idx)
    {q qp : ℝ} (hq : 0 ≤ q) (hqp0 : 0 ≤ qp) (hqp_le : qp ≤ q) :
    ((stepHi d t B s M N n idx + 1 - stepLo d t B s N n idx : ℕ) : ℝ) * (q + qp) ≤
      2 * (M : ℝ) * ((stepLo d t B s N n idx : ℝ) * q + qp) := by
  have hLU := stepLo_le_stepHi (N := N) hd hB hs0 hs1 hM h hidx
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, stepLo_def, stepHi_def]
  cases hcls : classifyIndex d t N n idx with
  | largeDigit k i =>
    obtain ⟨hk, -, -, -, -⟩ := classifyIndex_eq_largeDigit_imp hd h hidx hcls
    set X : ℝ := optA B d (n k) s i ^ (n k)
    have hX1 : 1 ≤ X := one_le_pow₀ (one_le_optA hB d (h.one_le hk) hs0 hs1 i)
    have hXL : X ≤ digitLo B d s n k i := by rw [digitLo_def]; exact Nat.le_ceil X
    have hUX : (digitHi B d s n k i : ℝ) ≤ 2 * X := by
      rw [digitHi_def]; exact Nat.floor_le (by linarith)
    nlinarith [show (0 : ℝ) ≤ (digitLo B d s n k i : ℝ) * q + qp by positivity]
  | pad2 => norm_num; nlinarith
  | uBlock _ _ => simp only [Nat.cast_one]; nlinarith

private lemma abs_param_zero_gap_ge (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1)
    (hM : 1 ≤ M) (h : IsValidSchedule d t n) {len : ℕ} (hlen : 1 ≤ len) {a : ℕ → ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j) {t_x : ℝ}
    (htx : 1 / ((stepHi d t B s M N n (len + 1) : ℝ) + 1) ≤ t_x) :
    (1 / (6 * (M : ℝ))) * Metric.diam (fundInterval d t B s M N n len a) ≤
      |cylinderParamEval a len t_x - cylinderParamEval a len 0| := by
  let L := stepLo d t B s N n (len + 1); let U := stepHi d t B s M N n (len + 1)
  let u : ℝ := 1 / ((U : ℝ) + 1); have hu0 : 0 ≤ u := by dsimp [u]; positivity
  refine le_trans (b := |cylinderParamEval a len u - cylinderParamEval a len 0|) ?_ (by
    rw [abs_sub_comm (cylinderParamEval a len u),
      abs_sub_comm (cylinderParamEval a len t_x), ← Real.dist_eq]
    exact abs_param_sub_le_of_nested ha le_rfl le_rfl hu0 (hu0.trans htx)
      (Or.inl ⟨le_rfl, hu0, htx⟩))
  have hsub := cylinderParamEval_sub ha le_rfl hu0
  rw [sub_zero, zero_mul, add_zero, cfDenPrev_eq_sub_one a hlen] at hsub
  obtain ⟨hq, hqp0, hqp_le⟩ := cfDenSeq_prev_le_self ha
  have hUr : (0 : ℝ) < (U : ℝ) + 1 := by positivity
  have hgap : |cylinderParamEval a len u - cylinderParamEval a len 0| =
      1 / (((U + 1 : ℝ) * cfDenSeq a len + cfDenSeq a (len - 1)) * cfDenSeq a len) := by
    rw [hsub, abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg hu0,
      abs_of_pos (by positivity)]; dsimp [u]
    field_simp [hUr.ne', hq.ne',
      (by positivity : (U + 1 : ℝ) * cfDenSeq a len + cfDenSeq a (len - 1) ≠ 0)]
  have hdiam := diam_fundInterval_eq (N := N) hd hB hs0 hs1 hM h hlen ha
  have hL := one_le_stepLo (N := N) hd hB hs0 hs1 h (by omega : 1 ≤ len + 1)
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hmul_le := stepHi_sub_stepLo_mul_le (N := N) hd hB hs0 hs1 hM h
    (by omega : 1 ≤ len + 1) hq.le hqp0 hqp_le
  have hkey : ((U + 1 - L : ℕ) : ℝ) * cfDenSeq a len ≤
      6 * (M : ℝ) * ((L : ℝ) * cfDenSeq a len + cfDenSeq a (len - 1)) := by
    have := mul_le_mul_of_nonneg_left
      (by linarith : (cfDenSeq a len : ℝ) ≤ cfDenSeq a len + cfDenSeq a (len - 1))
      (Nat.cast_nonneg (U + 1 - L))
    nlinarith [show (0 : ℝ) ≤ (L : ℝ) * cfDenSeq a len + cfDenSeq a (len - 1) by positivity]
  change Metric.diam (fundInterval d t B s M N n len a) =
    ((U + 1 - L : ℕ) : ℝ) /
      (((U + 1 : ℝ) * cfDenSeq a len + cfDenSeq a (len - 1)) *
        ((L : ℝ) * cfDenSeq a len + cfDenSeq a (len - 1))) at hdiam
  rw [hgap, hdiam, div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right hkey
    (by positivity : 0 ≤ (U + 1 : ℝ) * cfDenSeq a len + cfDenSeq a (len - 1))
  nlinarith

private lemma abs_param_one_gap_ge (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1)
    (hM : 1 ≤ M) (h : IsValidSchedule d t n) {len : ℕ} (hlen : 1 ≤ len) {a : ℕ → ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j) :
    let U := stepHi d t B s M N n (len + 1)
    (1 / (6 * (M : ℝ))) * Metric.diam (fundInterval d t B s M N n len a) ≤
      |cylinderParamEval a len (1 + 1 / ((U : ℝ) + 1)) - cylinderParamEval a len 1| := by
  dsimp only
  let L := stepLo d t B s N n (len + 1); let U := stepHi d t B s M N n (len + 1)
  have hsub := cylinderParamEval_sub ha (zero_le_one (α := ℝ))
    (by positivity : (0 : ℝ) ≤ 1 + 1 / ((U : ℝ) + 1))
  rw [one_mul, cfDenPrev_eq_sub_one a hlen, add_sub_cancel_left] at hsub
  obtain ⟨hq, hqp0, hqp_le⟩ := cfDenSeq_prev_le_self ha
  have hUr : (0 : ℝ) < (U : ℝ) + 1 := by positivity
  have hgap :
      |cylinderParamEval a len (1 + 1 / ((U : ℝ) + 1)) - cylinderParamEval a len 1| =
        1 / (((U + 1 : ℝ) * cfDenSeq a len + (U + 2 : ℝ) * cfDenSeq a (len - 1)) *
          (cfDenSeq a len + cfDenSeq a (len - 1))) := by
    rw [hsub, abs_div, abs_mul, abs_neg_one_pow, one_mul,
      abs_of_pos (by positivity : 0 < 1 / ((U : ℝ) + 1)), abs_of_pos (by positivity)]
    field_simp [hUr.ne',
      (by positivity : (U + 1 : ℝ) * cfDenSeq a len + (U + 2 : ℝ) * cfDenSeq a (len - 1) ≠ 0),
      (by positivity : (cfDenSeq a len : ℝ) + cfDenSeq a (len - 1) ≠ 0)]; ring
  have hdiam := diam_fundInterval_eq (N := N) hd hB hs0 hs1 hM h hlen ha
  change Metric.diam (fundInterval d t B s M N n len a) =
    ((U + 1 - L : ℕ) : ℝ) /
      (((U + 1 : ℝ) * cfDenSeq a len + cfDenSeq a (len - 1)) *
        ((L : ℝ) * cfDenSeq a len + cfDenSeq a (len - 1))) at hdiam
  have hL := one_le_stepLo (N := N) hd hB hs0 hs1 h (by omega : 1 ≤ len + 1)
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hU_le : (U + 1 : ℝ) * cfDenSeq a len + (U + 2 : ℝ) * cfDenSeq a (len - 1) ≤
      3 * ((U + 1 : ℝ) * cfDenSeq a len + cfDenSeq a (len - 1)) := by
    have : (0 : ℝ) ≤ (U : ℝ) := Nat.cast_nonneg U; nlinarith
  have hL_ge := stepHi_sub_stepLo_mul_le (N := N) hd hB hs0 hs1 hM h
    (by omega : 1 ≤ len + 1) hq.le hqp0 hqp_le
  rw [hgap, hdiam, div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul := mul_le_mul hL_ge hU_le (by positivity) (by positivity)
  nlinarith

private lemma diam_closedCylinder_le_dist_zero {a : ℕ → ℕ} {r : ℕ} (hr1 : 1 ≤ r)
    (ha : ∀ j, 1 ≤ j → j ≤ r + 1 → 1 ≤ a j) {t_x : ℝ}
    (htx_lo : 1 / ((a (r + 1) : ℝ) + 1) ≤ t_x) :
    Metric.diam (closedCylinder a (r + 1)) ≤
      |cylinderParamEval a r t_x - cylinderParamEval a r 0| := by
  have ha_r : ∀ j, 1 ≤ j → j ≤ r → 1 ≤ a j := fun j h1 h2 ↦ ha j h1 (by omega)
  let u : ℝ := 1 / ((a (r + 1) : ℝ) + 1); have hu0 : 0 ≤ u := by dsimp [u]; positivity
  refine le_trans (b := |cylinderParamEval a r u - cylinderParamEval a r 0|) ?_ (by
    rw [abs_sub_comm (cylinderParamEval a r u),
      abs_sub_comm (cylinderParamEval a r t_x), ← Real.dist_eq]
    exact abs_param_sub_le_of_nested ha_r le_rfl le_rfl hu0 (hu0.trans htx_lo)
      (Or.inl ⟨le_rfl, hu0, htx_lo⟩))
  have hsub := cylinderParamEval_sub ha_r le_rfl hu0
  rw [sub_zero, zero_mul, add_zero, cfDenPrev_eq_sub_one a hr1] at hsub
  have hqr : (0 : ℝ) < cfDenSeq a r := Nat.cast_pos.mpr (cfDenSeq_pos ha_r)
  have hqr1 : (0 : ℝ) < cfDenSeq a (r + 1) := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hq_rec : (cfDenSeq a (r + 1) : ℝ) =
      (a (r + 1) : ℝ) * cfDenSeq a r + cfDenSeq a (r - 1) := by
    have hs := cfDenSeq_succ_eq_mul_add_prev a r
    rw [cfDenPrev_eq_sub_one a hr1] at hs; exact_mod_cast hs
  have har : (0 : ℝ) < (a (r + 1) : ℝ) + 1 := by positivity
  rw [hsub, abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg hu0,
    abs_of_pos (by positivity), diam_closedCylinder ha, cfDenPrev_succ]
  have hgap : u / (((cfDenSeq a r : ℝ) + u * cfDenSeq a (r - 1)) * cfDenSeq a r) =
      1 / (((cfDenSeq a (r + 1) : ℝ) + cfDenSeq a r) * cfDenSeq a r) := by
    dsimp [u]
    field_simp [har.ne', hqr.ne',
      (by positivity : (cfDenSeq a (r + 1) : ℝ) + cfDenSeq a r ≠ 0)]
    nlinarith
  have hmono : (cfDenSeq a r : ℝ) ≤ cfDenSeq a (r + 1) :=
    by exact_mod_cast cfDenSeq_mono ha (Nat.le_succ r)
  rw [hgap]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

private lemma closedCylinder_succ_param_eq {a : ℕ → ℕ} {r : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ r + 1 → 1 ≤ a j) {z : ℝ} (hz : z ∈ closedCylinder a (r + 1)) :
    ∃ t ∈ Icc (0 : ℝ) 1, z = cylinderParamEval a r (1 / ((a (r + 1) : ℝ) + t)) := by
  rw [closedCylinder_eq_image ha] at hz; obtain ⟨w, ⟨hw0, hw1⟩, rfl⟩ := hz
  have h1 : (1 : ℝ) ≤ a (r + 1) := by exact_mod_cast ha (r + 1) (by omega) le_rfl
  exact ⟨w, ⟨hw0, hw1⟩,
    by rw [cylinderParamEval_succ a r (by linarith), gaussBranch_eq_inv, one_div]⟩

private lemma cylinderParamEval_succ_of_eq (a : ℕ → ℕ) {k m : ℕ} (hkm : k = m + 1) {t : ℝ}
    (ht : 0 < (a k : ℝ) + t) :
    cylinderParamEval a k t = cylinderParamEval a m (1 / ((a k : ℝ) + t)) := by
  subst hkm; rw [cylinderParamEval_succ a m ht, gaussBranch_eq_inv, one_div]

theorem dist_fundInterval_ge_of_ne (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1)
    (hM : 2 ≤ M) (h : IsValidSchedule d t n) {len : ℕ} (hlen : 1 ≤ len) {a b : ℕ → ℕ}
    (ha : admissiblePrefix d t B s M N n len a) (hb : admissiblePrefix d t B s M N n len b)
    (hne : ∃ j, 1 ≤ j ∧ j ≤ len ∧ a j ≠ b j) {x y : ℝ}
    (hx : x ∈ fundInterval d t B s M N n len a)
    (hy : y ∈ fundInterval d t B s M N n len b) :
    (1 / (6 * (M : ℝ))) * Metric.diam (fundInterval d t B s M N n len a) ≤ dist x y := by
  have hM1 : 1 ≤ M := by omega
  have ha1 := admissiblePrefix_one_le hd hB hs0 hs1 h ha
  have hb1 := admissiblePrefix_one_le hd hB hs0 hs1 h hb
  obtain ⟨k, hk1, hkn, hab, hpre⟩ := exists_least_diff hne
  obtain ⟨m, hkm⟩ := Nat.exists_eq_add_of_le' hk1
  have ham : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ a j := fun j h1 h2 ↦ ha1 j h1 (by omega)
  have hL := one_le_stepLo (N := N) hd hB hs0 hs1 h (by omega : 1 ≤ len + 1)
  have hy_sub := fundInterval_subset_closedCylinder hd hB hs0 hs1 M N h hlen hb1 hy
  obtain ⟨t_y, ⟨hty0, _⟩, hy_eq⟩ := closedCylinder_succ_param_eq
    (fun j h1 h2 ↦ hb1 j h1 (h2.trans (by omega)))
    (hkm.symm ▸ closedCylinder_mono_subset hkn hb1 hy_sub)
  have hy_m : y = cylinderParamEval a m (1 / ((b k : ℝ) + t_y)) := by
    rw [hy_eq, ← hkm]
    exact cylinderParamEval_congr (fun j h1 h2 ↦ (hpre j h1 (by omega)).symm) _
  set u_y : ℝ := 1 / ((b k : ℝ) + t_y)
  have hbk1 : (1 : ℝ) ≤ b k := by exact_mod_cast hb1 k hk1 hkn
  have hak1 : (1 : ℝ) ≤ a k := by exact_mod_cast ha1 k hk1 hkn
  have huy0 : 0 ≤ u_y := by positivity
  have huy_lo : 1 / ((b k : ℝ) + 1) ≤ u_y :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have huy_hi : u_y ≤ 1 / (b k : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hsep_param : ∀ {u_x u_p : ℝ}, 0 ≤ u_x → 0 ≤ u_p →
      ((u_x ≤ u_p ∧ u_p ≤ u_y) ∨ (u_y ≤ u_p ∧ u_p ≤ u_x)) →
      x = cylinderParamEval a m u_x →
      |cylinderParamEval a m u_x - cylinderParamEval a m u_p| ≤ dist x y :=
    fun hux0 hup0 hbet hx_eq ↦ by
      rw [hx_eq, hy_m]; rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact abs_param_sub_le_of_nested ham hux0 hux0 hup0 huy0 (Or.inl ⟨le_rfl, h1, h2⟩)
      · exact abs_param_sub_le_of_nested ham hux0 hux0 hup0 huy0 (Or.inr ⟨h1, h2, le_rfl⟩)
  rcases eq_or_lt_of_le hkn with rfl | hk_lt
  · rw [fundInterval_eq_image_Icc hd hB hs0 hs1 hM1 h hlen ha1] at hx
    obtain ⟨t_x, ⟨htx_lo, htx_hi⟩, rfl⟩ := hx
    have htx0 : 0 ≤ t_x := le_trans (by positivity) htx_lo
    have htx1 : t_x ≤ 1 :=
      htx_hi.trans ((div_le_one (Nat.cast_pos.mpr hL)).mpr (by exact_mod_cast hL))
    have hpos_x : 0 < (a k : ℝ) + t_x := by linarith
    have hx_m := cylinderParamEval_succ_of_eq a hkm hpos_x
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · rw [fundInterval_eq_image_Icc hd hB hs0 hs1 hM1 h hlen hb1] at hy
      obtain ⟨s_y, ⟨hsy_lo, _⟩, hy_eq'⟩ := hy
      have hpos_y : 0 < (b k : ℝ) + s_y := by linarith [le_trans (by positivity) hsy_lo]
      have hy_m' : y = cylinderParamEval a m (1 / ((b k : ℝ) + s_y)) := by
        rw [← hy_eq', cylinderParamEval_succ_of_eq b hkm hpos_y]
        exact cylinderParamEval_congr (fun j h1 h2 ↦ (hpre j h1 (by omega)).symm) _
      let U := stepHi d t B s M N n (k + 1)
      have hlen_ext := cylinderParamEval_succ_of_eq a hkm
        (by positivity : 0 < (a k : ℝ) + (1 + 1 / ((U : ℝ) + 1)))
      have hlen_one := cylinderParamEval_succ_of_eq a hkm (by positivity : 0 < (a k : ℝ) + 1)
      have hbk_ge : (a k : ℝ) + 1 ≤ (b k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hsep := abs_param_sub_le_of_nested ham
        (x := 1 / ((a k : ℝ) + t_x))
        (y := 1 / ((a k : ℝ) + 1))
        (z := 1 / ((a k : ℝ) + (1 + 1 / ((U : ℝ) + 1))))
        (w := 1 / ((b k : ℝ) + s_y))
        (by positivity) (by positivity) (by positivity) (by positivity)
        (Or.inr ⟨one_div_le_one_div_of_le (by positivity) (by linarith),
          one_div_le_one_div_of_le (by positivity)
            (by linarith [show (0 : ℝ) ≤ 1 / ((U : ℝ) + 1) by positivity]),
          one_div_le_one_div_of_le hpos_x (by linarith)⟩)
      rw [← hlen_ext, ← hlen_one, ← hx_m, ← hy_m', abs_sub_comm] at hsep
      exact (abs_param_one_gap_ge hd hB hs0 hs1 hM1 h hlen ha1).trans hsep
    · have hlen_zero : cylinderParamEval a k 0 = cylinderParamEval a m (1 / (a k : ℝ)) := by
        simpa using cylinderParamEval_succ_of_eq a hkm (by positivity : 0 < (a k : ℝ) + 0)
      have h2 : 1 / (a k : ℝ) ≤ u_y :=
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_of_lt hgt)).trans huy_lo
      have hsep := hsep_param (by positivity) (by positivity)
        (Or.inl ⟨one_div_le_one_div_of_le (by positivity) (by linarith), h2⟩) hx_m
      rw [← hx_m, ← hlen_zero] at hsep
      exact (abs_param_zero_gap_ge hd hB hs0 hs1 hM1 h hlen ha1 htx_lo).trans hsep
  · have hx_k1 : x ∈ closedCylinder a (k + 1) := closedCylinder_mono_subset hk_lt ha1
      (fundInterval_subset_closedCylinder hd hB hs0 hs1 M N h hlen ha1 hx)
    have ha_k : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j := fun j h1 h2 ↦ ha1 j h1 (by omega)
    have ha_k1 : ∀ j, 1 ≤ j → j ≤ k + 1 → 1 ≤ a j := fun j h1 h2 ↦ ha1 j h1 (by omega)
    have hMr : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM1
    have h6M : 1 ≤ 6 * (M : ℝ) := by linarith
    have hscale : ∀ {r : ℕ}, r ≤ len → (1 / (6 * (M : ℝ))) *
        Metric.diam (fundInterval d t B s M N n len a) ≤
        Metric.diam (closedCylinder a r) := fun hr ↦
      (mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr h6M)
        Metric.diam_nonneg).trans (by
          simpa using Metric.diam_mono
            ((fundInterval_subset_closedCylinder hd hB hs0 hs1 M N h hlen ha1).trans
              (closedCylinder_mono_subset hr ha1))
            (isCompact_closedCylinder a _).isBounded)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · have hy_u_le : u_y ≤ 1 / ((a k : ℝ) + 1) := huy_hi.trans
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_of_lt hlt))
      have hk1_m := cylinderParamEval_succ_of_eq a hkm (by positivity : 0 < (a k : ℝ) + 1)
      by_cases ha2 : 2 ≤ a (k + 1)
      · obtain ⟨t', ⟨ht'0, _⟩, hx_eq⟩ := closedCylinder_succ_param_eq ha_k1 hx_k1
        let t_x := 1 / ((a (k + 1) : ℝ) + t')
        have htx0 : 0 ≤ t_x := by dsimp [t_x]; positivity
        have ha2r : (2 : ℝ) ≤ a (k + 1) := by exact_mod_cast ha2
        have htx_le : t_x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        have hpos_m : 0 < (a k : ℝ) + t_x := by linarith
        have hx_m := hx_eq.trans (cylinderParamEval_succ_of_eq a hkm hpos_m)
        have hsep := hsep_param (by positivity) (by positivity)
          (Or.inr ⟨hy_u_le, one_div_le_one_div_of_le hpos_m (by linarith)⟩) hx_m
        rw [← hx_m, ← hk1_m, hx_eq] at hsep
        have hhalf : |cylinderParamEval a k (1 / 2) - cylinderParamEval a k 1| ≤
            |cylinderParamEval a k t_x - cylinderParamEval a k 1| := by
          rw [← Real.dist_eq (cylinderParamEval a k t_x)]
          exact abs_param_sub_le_of_nested ha_k htx0 (by norm_num) zero_le_one zero_le_one
            (Or.inl ⟨htx_le, by norm_num, le_rfl⟩)
        have hsub := cylinderParamEval_sub ha_k (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_le_one
        rw [one_mul, cfDenPrev_eq_sub_one a hk1] at hsub
        have hqk : (0 : ℝ) < cfDenSeq a k := Nat.cast_pos.mpr (cfDenSeq_pos ha_k)
        have hqk1 : (0 : ℝ) < cfDenSeq a (k + 1) := Nat.cast_pos.mpr (cfDenSeq_pos ha_k1)
        have hqkp : (0 : ℝ) ≤ cfDenSeq a (k - 1) := Nat.cast_nonneg _
        have hq_rec : 2 * (cfDenSeq a k : ℝ) + cfDenSeq a (k - 1) ≤ cfDenSeq a (k + 1) := by
          have hs := cfDenSeq_succ_eq_mul_add_prev a k; rw [cfDenPrev_eq_sub_one a hk1] at hs
          have hs' : (cfDenSeq a (k + 1) : ℝ) =
              (a (k + 1) : ℝ) * cfDenSeq a k + cfDenSeq a (k - 1) := by exact_mod_cast hs
          nlinarith
        have hdiam_le : Metric.diam (closedCylinder a (k + 1)) ≤
            |cylinderParamEval a k (1 / 2) - cylinderParamEval a k 1| := by
          rw [abs_sub_comm, hsub, abs_div, abs_mul, abs_neg_one_pow, one_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2), abs_of_pos (by positivity),
            diam_closedCylinder ha_k1, cfDenPrev_succ,
            show (1 - (1 / 2 : ℝ)) /
                (((cfDenSeq a k : ℝ) + cfDenSeq a (k - 1)) *
                  ((cfDenSeq a k : ℝ) + 1 / 2 * cfDenSeq a (k - 1))) =
                1 / (((cfDenSeq a k : ℝ) + cfDenSeq a (k - 1)) *
                  (2 * cfDenSeq a k + cfDenSeq a (k - 1))) by
              field_simp; ring]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        exact (hscale hk_lt).trans (hdiam_le.trans
          (hhalf.trans (by simpa [hx_eq, t_x] using hsep)))
      · have ha_eq1 : a (k + 1) = 1 := by have := ha_k1 (k + 1) (by omega) le_rfl; omega
        have hk_one : cylinderParamEval a k 1 = cylinderParamEval a (k + 1) 0 := by
          rw [cylinderParamEval_succ a k (by rw [ha_eq1, Nat.cast_one]; norm_num),
            ha_eq1, gaussBranch_eq_inv]; norm_num
        have hstep1 : ∀ {t_x : ℝ}, 0 ≤ t_x → x = cylinderParamEval a (k + 1) t_x →
            |cylinderParamEval a (k + 1) t_x - cylinderParamEval a (k + 1) 0| ≤
              dist x y := fun {t_x} htx0 hx_eq ↦ by
          have hpos1 : 0 < (a (k + 1) : ℝ) + t_x := by rw [ha_eq1, Nat.cast_one]; linarith
          have hx_m : x = cylinderParamEval a m
              (1 / ((a k : ℝ) + 1 / ((a (k + 1) : ℝ) + t_x))) := by
            rw [hx_eq, cylinderParamEval_succ a k (by positivity), gaussBranch_eq_inv,
              ← one_div, cylinderParamEval_succ_of_eq a hkm (by positivity)]
          have h1 : 1 / ((a k : ℝ) + 1) ≤ 1 / ((a k : ℝ) + 1 / ((a (k + 1) : ℝ) + t_x)) :=
            one_div_le_one_div_of_le (by positivity) (by
              have hdiv1 : 1 / ((a (k + 1) : ℝ) + t_x) ≤ 1 := by
                rw [ha_eq1, Nat.cast_one, div_le_one (by linarith)]
                linarith
              linarith)
          have hsep := hsep_param (by positivity) (by positivity) (Or.inr ⟨hy_u_le, h1⟩) hx_m
          rw [← hx_m, ← hk1_m, hk_one] at hsep
          simpa [← hx_eq] using hsep
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_lt) with hkl1 | hk2
        · subst hkl1; rw [fundInterval_eq_image_Icc hd hB hs0 hs1 hM1 h hlen ha1] at hx
          obtain ⟨t_x, ⟨htx_lo, _⟩, rfl⟩ := hx
          exact (abs_param_zero_gap_ge hd hB hs0 hs1 hM1 h hlen ha1 htx_lo).trans
            (hstep1 (le_trans (by positivity) htx_lo) rfl)
        · have ha_k2 : ∀ j, 1 ≤ j → j ≤ k + 2 → 1 ≤ a j := fun j h1 h2 ↦ ha1 j h1 (by omega)
          obtain ⟨t', ⟨ht'0, _⟩, hx_eq⟩ := closedCylinder_succ_param_eq ha_k2
            (closedCylinder_mono_subset hk2 ha1
              (fundInterval_subset_closedCylinder hd hB hs0 hs1 M N h hlen ha1 hx))
          have : (1 : ℝ) ≤ a (k + 2) := by exact_mod_cast ha_k2 (k + 2) (by omega) le_rfl
          let t_x := 1 / ((a (k + 2) : ℝ) + t')
          have htx_lo : 1 / ((a (k + 2) : ℝ) + 1) ≤ t_x :=
            one_div_le_one_div_of_le (by linarith) (by linarith)
          exact (hscale hk2).trans ((diam_closedCylinder_le_dist_zero (by omega) ha_k2
            htx_lo).trans (hstep1 (le_trans (by positivity) htx_lo)
              (by simpa [t_x, one_div] using hx_eq)))
    · have huy_ge : 1 / (a k : ℝ) ≤ u_y :=
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_of_lt hgt)).trans huy_lo
      obtain ⟨t_x, ⟨htx0, _⟩, hx_eq⟩ := closedCylinder_succ_param_eq ha_k1 hx_k1
      have hak1r : (1 : ℝ) ≤ a (k + 1) := by exact_mod_cast ha_k1 (k + 1) (by omega) le_rfl
      set u_x : ℝ := 1 / ((a (k + 1) : ℝ) + t_x)
      have hux_lo : 1 / ((a (k + 1) : ℝ) + 1) ≤ u_x :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have hux0 : 0 ≤ u_x := by positivity
      have hx_m := hx_eq.trans
        (cylinderParamEval_succ_of_eq a hkm (by positivity : 0 < (a k : ℝ) + u_x))
      have hk_zero : cylinderParamEval a k 0 = cylinderParamEval a m (1 / (a k : ℝ)) := by
        simpa using cylinderParamEval_succ_of_eq a hkm (by positivity : 0 < (a k : ℝ) + 0)
      have hsep := hsep_param (by positivity) (by positivity)
        (Or.inl ⟨one_div_le_one_div_of_le (by positivity) (by linarith), huy_ge⟩) hx_m
      rw [← hx_m, ← hk_zero] at hsep
      exact (hscale hk_lt).trans ((diam_closedCylinder_le_dist_zero hk1 ha_k1 hux_lo).trans
        (by simpa [hx_eq, u_x] using hsep))

theorem cfDigit_eq_of_mem_lowerCantorSet_of_dist_lt (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (hM : 2 ≤ M) (h : IsValidSchedule d t n) {len : ℕ} (hlen : 1 ≤ len)
    {x y : ℝ} (hx : x ∈ lowerCantorSet d t B s M N n)
    (hy : y ∈ lowerCantorSet d t B s M N n)
    (hdist : dist x y <
      (1 / (6 * (M : ℝ))) * Metric.diam (fundInterval d t B s M N n len (cfDigit x))) :
    (∀ j, 1 ≤ j → j ≤ len → cfDigit y j = cfDigit x j) ∧
      y ∈ fundInterval d t B s M N n len (cfDigit x) := by
  have hagree : ∀ j, 1 ≤ j → j ≤ len → cfDigit y j = cfDigit x j := by
    by_contra hne; push Not at hne; obtain ⟨j, hj1, hjl, hne_j⟩ := hne
    linarith [dist_fundInterval_ge_of_ne hd hB hs0 hs1 hM h hlen
      (cfDigit_admissiblePrefix_of_mem_lowerCantorSet hx len)
      (cfDigit_admissiblePrefix_of_mem_lowerCantorSet hy len)
      ⟨j, hj1, hjl, fun e ↦ hne_j e.symm⟩
      (mem_fundInterval_of_mem_lowerCantorSet hd hB hs0 hs1 h hx len hlen)
      (mem_fundInterval_of_mem_lowerCantorSet hd hB hs0 hs1 h hy len hlen)]
  exact ⟨hagree, (fundInterval_congr hagree) ▸
    mem_fundInterval_of_mem_lowerCantorSet hd hB hs0 hs1 h hy len hlen⟩

end FundIntervals

end Papers.arxiv_2309_00353
