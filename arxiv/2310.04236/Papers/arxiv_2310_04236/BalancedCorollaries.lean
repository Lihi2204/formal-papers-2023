module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, László Kozma,
   Michal Opler, "Optimization with pattern-avoiding input", arXiv:2310.04236 (v1),
   https://arxiv.org/abs/2310.04236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04236.CanonicalGrid
public import PaperLib.Combinatorics.Grid.FoxFurediHajnal
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic.Linarith

/-!
# Distance-Balanced Corollaries for Low Twin-Width Point Sets

Formalization of Corollary 1 and Corollary `p:bal-rect-size` of Berendsohn, Kozma, and Opler:
- **Corollary 1**: every nonempty planar point set `P ⊆ [0, 1]^2` in general position with
  twin-width at most `d` (`1 ≤ d`) avoids the `(d + 1) × (d + 1)` canonical grid permutation and
  therefore admits a distance-balanced merge sequence of width `2 * ⌈5 * c_{σ_{d+1}}⌉`,
  bounded unconditionally by `2 ^ (29 * d ^ 2 * (Nat.log 2 d + 2))` (`2^{O(d^2 log d)}`) via
  Marcus–Tardos (`exists_distanceBalanced_of_twinWidth`) and by `2 ^ (C * d ^ 2)` (`2^{O(d^2)}`)
  under Fox's single-exponential Füredi–Hajnal bound hypothesis
  (`exists_distanceBalanced_of_twinWidth_of_fox`). (Note: `arxiv.tex:1561-1565` writes
  `2^{O(d)}` by applying Fox's `2^{O(|π|)}` bound to the `(d + 1)^2`-permutation `σ_{d+1}`.)
- **Corollary `p:bal-rect-size`**: in a `d`-wide distance-balanced merge sequence (`1 ≤ d`), the
  sum of widths and heights of all `n - 1` created rectangles is at most `20 * d * H_{n - 1}`.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

private theorem canonicalGridPerm_avoids_of_twinWidth {d : ℕ}
    {P : Finset Point2} (hP : InGeneralPosition P) (htww : pointSetTwinWidth P ≤ d) :
    PointSetAvoidsPattern P (canonicalGridPerm (d + 1) (d + 1)) := by
  rintro ⟨f, hfP, hfx, hfy⟩
  let Q : Finset Point2 := Finset.univ.image f
  have hQP : Q ⊆ P := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
    exact hfP i
  have hk_pos : 0 < (d + 1) * (d + 1) := by positivity
  have hQne : Q.Nonempty := ⟨f ⟨0, hk_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · linarith [hfx i j hlt, congrArg xCoord hij]
    · rfl
    · linarith [hfx j i hgt, congrArg xCoord hij]
  let g : Point2 → Point2 := fun q ↦
    if h : ∃ i, f i = q then
      mkPoint2 ((h.choose : ℝ) + 1) ((canonicalGridPerm (d + 1) (d + 1) h.choose : ℝ) + 1)
    else q
  have hg_apply : ∀ i, g (f i) =
      mkPoint2 ((i : ℝ) + 1) ((canonicalGridPerm (d + 1) (d + 1) i : ℝ) + 1) := by
    intro i
    have hex : ∃ j, f j = f i := ⟨i, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    rw [hfinj hex.choose_spec]
  have hImg : Q.image g = permPointSet (canonicalGridPerm (d + 1) (d + 1)) := by
    ext pt
    simp only [Q, permPointSet_def, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (hg_apply i).symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨f i, ⟨i, rfl⟩, hg_apply i⟩
  have hle : permTwinWidth (canonicalGridPerm (d + 1) (d + 1)) ≤ pointSetTwinWidth P := by
    rw [permTwinWidth_def, ← hImg]
    refine le_trans (pointSetTwinWidth_le_of_coordMono hQne ?_ ?_)
      (pointSetTwinWidth_le_of_subset hP hQP hQne)
    · intro p hp q hq
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
      rw [hg_apply i, hg_apply j]
      simp only [xCoord_mkPoint2, add_lt_add_iff_right, Nat.cast_lt]
      exact ⟨fun h ↦ by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact hlt
        · linarith
        · linarith [hfx j i hgt], fun h ↦ hfx i j h⟩
    · intro p hp q hq
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
      rw [hg_apply i, hg_apply j]
      simp only [yCoord_mkPoint2, add_lt_add_iff_right, Nat.cast_lt]
      exact hfy i j
  have hgt : d + 1 ≤ permTwinWidth (canonicalGridPerm (d + 1) (d + 1)) := by
    simpa using
      min_le_permTwinWidth_canonicalGridPerm (by omega : 1 ≤ d + 1) (by omega : 1 ≤ d + 1)
  omega

/-- **Corollary 1 (unconditional `2^{O(d^2 log d)}` bound)**: Every nonempty planar point set
`P ⊆ [0, 1]^2` in general position with twin-width at most `d` (`1 ≤ d`) admits a
distance-balanced `w`-wide merge sequence with
`w = 2 * ⌈5 * c_{σ_{d+1}}⌉ ≤ 2 ^ (29 * d ^ 2 * (Nat.log 2 d + 2))`. -/
theorem exists_distanceBalanced_of_twinWidth {d : ℕ} (hd : 1 ≤ d)
    {P : Finset Point2} (hP : InGeneralPosition P)
    (hP01 : ∀ p ∈ P, p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1)
    (hPne : P.Nonempty) (htww : pointSetTwinWidth P ≤ d) :
    ∃ (w : ℕ) (db : DistanceBalancedMergeSeq P w),
      db.ms.IsWide w ∧ w ≤ 2 ^ (29 * d ^ 2 * (Nat.log 2 d + 2)) := by
  have hav := canonicalGridPerm_avoids_of_twinWidth hP htww
  rcases exists_distanceBalanced_mergeSequence_unitSquare (by nlinarith : 2 ≤ (d + 1) * (d + 1))
      (canonicalGridPerm (d + 1) (d + 1)) hP hP01 hPne hav with ⟨db, hwide⟩
  refine ⟨_, db, hwide, ?_⟩
  set k := (d + 1) * (d + 1)
  have hk1 : 1 ≤ k := by dsimp [k]; nlinarith
  have hfh := Equiv.Perm.furediHajnalLimit_le_two_pow_mul_log hk1
    (canonicalGridPerm (d + 1) (d + 1))
  have hceil : Nat.ceil (5 * (canonicalGridPerm (d + 1) (d + 1)).furediHajnalLimit) ≤
      2 ^ ((2 * k + 4) * (Nat.log 2 k + 1) + 4) := by
    refine Nat.ceil_le.mpr ?_
    have h5 : (5 : ℝ) * (canonicalGridPerm (d + 1) (d + 1)).furediHajnalLimit ≤
        (2 : ℝ) ^ 3 * (2 : ℝ) ^ ((2 * k + 4) * (Nat.log 2 k + 1) + 1) := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ ((2 * k + 4) * (Nat.log 2 k + 1) + 1) := by positivity
      linarith
    have hpow : (2 : ℝ) ^ 3 * (2 : ℝ) ^ ((2 * k + 4) * (Nat.log 2 k + 1) + 1) =
        ((2 ^ ((2 * k + 4) * (Nat.log 2 k + 1) + 4) : ℕ) : ℝ) := by
      push_cast
      rw [← pow_add]
      ring_nf
    exact hpow ▸ h5
  have hmul : 2 * Nat.ceil (5 * (canonicalGridPerm (d + 1) (d + 1)).furediHajnalLimit) ≤
      2 ^ ((2 * k + 4) * (Nat.log 2 k + 1) + 5) := by
    calc 2 * Nat.ceil (5 * (canonicalGridPerm (d + 1) (d + 1)).furediHajnalLimit)
        ≤ 2 * 2 ^ ((2 * k + 4) * (Nat.log 2 k + 1) + 4) := Nat.mul_le_mul_left 2 hceil
      _ = 2 ^ ((2 * k + 4) * (Nat.log 2 k + 1) + 5) := by
          rw [pow_succ ((2 : ℕ)) ((2 * k + 4) * (Nat.log 2 k + 1) + 4), mul_comm]
  have hd_lt : d + 1 < 2 ^ (Nat.log 2 (d + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by omega : 1 < 2) (d + 1)
  have hk_lt : k < 2 ^ (2 * (Nat.log 2 (d + 1) + 1)) := by
    dsimp [k]
    calc (d + 1) * (d + 1)
        < 2 ^ (Nat.log 2 (d + 1) + 1) * 2 ^ (Nat.log 2 (d + 1) + 1) :=
          Nat.mul_lt_mul'' hd_lt hd_lt
      _ = 2 ^ (2 * (Nat.log 2 (d + 1) + 1)) := by rw [← pow_add]; ring_nf
  have hlog_k : Nat.log 2 k + 1 ≤ 2 * (Nat.log 2 (d + 1) + 1) := by
    have hlt : Nat.log 2 k < 2 * (Nat.log 2 (d + 1) + 1) :=
      (Nat.log_lt_iff_lt_pow (by omega : 1 < 2) (by positivity)).mpr hk_lt
    omega
  have hlog_d1 : Nat.log 2 (d + 1) ≤ Nat.log 2 d + 1 := by
    have h2d : d + 1 ≤ 2 * d := by omega
    have hlog2 : Nat.log 2 (2 * d) = Nat.log 2 d + 1 := by
      rw [Nat.mul_comm 2 d, Nat.log_mul_base (by omega : 1 < 2) (by omega : d ≠ 0)]
    exact le_trans (Nat.log_mono_right h2d) hlog2.le
  have hlog_bd : Nat.log 2 k + 1 ≤ 2 * (Nat.log 2 d + 2) := by omega
  have hk_bd : k ≤ 4 * d ^ 2 := by
    dsimp [k]
    nlinarith
  have hexp : (2 * k + 4) * (Nat.log 2 k + 1) + 5 ≤ 29 * d ^ 2 * (Nat.log 2 d + 2) := by
    have h1 : 2 * k + 4 ≤ 12 * d ^ 2 := by nlinarith
    have h2 : (2 * k + 4) * (Nat.log 2 k + 1) ≤ 12 * d ^ 2 * (2 * (Nat.log 2 d + 2)) :=
      Nat.mul_le_mul h1 hlog_bd
    have h3 : 5 ≤ 5 * d ^ 2 * (Nat.log 2 d + 2) := by nlinarith
    nlinarith
  exact le_trans hmul (Nat.pow_le_pow_right (by omega) hexp)

/-- **Corollary 1 (conditional `2^{O(d^2)}` bound under Fox's single-exponential hypothesis)**:
Assuming `Equiv.Perm.FurediHajnalExponentialBoundHypothesis` (`arXiv:1310.8378`), there exists a
universal constant `C : ℕ` such that every nonempty planar point set `P ⊆ [0, 1]^2` in general
position with twin-width at most `d` (`1 ≤ d`) admits a distance-balanced `w`-wide merge
sequence with `w ≤ 2 ^ (C * d ^ 2)`. -/
theorem exists_distanceBalanced_of_twinWidth_of_fox
    (hFox : Equiv.Perm.FurediHajnalExponentialBoundHypothesis) :
    ∃ C : ℕ, ∀ {d : ℕ}, 1 ≤ d → ∀ {P : Finset Point2}, InGeneralPosition P →
      (∀ p ∈ P, p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1) →
      P.Nonempty → pointSetTwinWidth P ≤ d →
      ∃ (w : ℕ) (db : DistanceBalancedMergeSeq P w),
        db.ms.IsWide w ∧ w ≤ 2 ^ (C * d ^ 2) := by
  rcases hFox with ⟨C₀, hC₀⟩
  refine ⟨4 * C₀ + 4, fun {d} hd {P} hP hP01 hPne htww ↦ ?_⟩
  have hav := canonicalGridPerm_avoids_of_twinWidth hP htww
  rcases exists_distanceBalanced_mergeSequence_unitSquare (by nlinarith : 2 ≤ (d + 1) * (d + 1))
      (canonicalGridPerm (d + 1) (d + 1)) hP hP01 hPne hav with ⟨db, hwide⟩
  refine ⟨_, db, hwide, ?_⟩
  set k := (d + 1) * (d + 1)
  have hk1 : 1 ≤ k := by dsimp [k]; nlinarith
  have hfh := hC₀ k hk1 (canonicalGridPerm (d + 1) (d + 1))
  have hceil : Nat.ceil (5 * (canonicalGridPerm (d + 1) (d + 1)).furediHajnalLimit) ≤
      2 ^ (C₀ * k + 3) := by
    refine Nat.ceil_le.mpr ?_
    have h5 : (5 : ℝ) * (canonicalGridPerm (d + 1) (d + 1)).furediHajnalLimit ≤
        (2 : ℝ) ^ 3 * (2 : ℝ) ^ (C₀ * k) := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (C₀ * k) := by positivity
      linarith
    have hpow : (2 : ℝ) ^ 3 * (2 : ℝ) ^ (C₀ * k) = ((2 ^ (C₀ * k + 3) : ℕ) : ℝ) := by
      push_cast
      rw [← pow_add]
      ring_nf
    exact hpow ▸ h5
  have hmul : 2 * Nat.ceil (5 * (canonicalGridPerm (d + 1) (d + 1)).furediHajnalLimit) ≤
      2 ^ (C₀ * k + 4) := by
    calc 2 * Nat.ceil (5 * (canonicalGridPerm (d + 1) (d + 1)).furediHajnalLimit)
        ≤ 2 * 2 ^ (C₀ * k + 3) := Nat.mul_le_mul_left 2 hceil
      _ = 2 ^ (C₀ * k + 4) := by rw [pow_succ 2 (C₀ * k + 3), mul_comm]
  have hexp : C₀ * k + 4 ≤ (4 * C₀ + 4) * d ^ 2 := by
    have hk_bd : k ≤ 4 * d ^ 2 := by dsimp [k]; nlinarith
    have h1 : C₀ * k ≤ C₀ * (4 * d ^ 2) := Nat.mul_le_mul_left C₀ hk_bd
    have h2 : 4 ≤ 4 * d ^ 2 := by nlinarith
    nlinarith
  exact le_trans hmul (Nat.pow_le_pow_right (by omega) hexp)


/-- **Corollary `p:bal-rect-size`**: In a `d`-wide distance-balanced merge sequence (`1 ≤ d`),
the sum of `Q_i.width + Q_i.height` over all `n - 1` created rectangles `Q_i` is bounded by
`20 * d * H_{n - 1} = O(d log n)`. -/
theorem sum_merged_width_height_le {P : Finset Point2} {d : ℕ} (hd : 1 ≤ d)
    (db : DistanceBalancedMergeSeq P d)
    (Q : (i : ℕ) → i + 1 < P.card → AxisRect)
    (hQ : ∀ (i : ℕ) (hi : i + 1 < P.card), Q i hi ∈ db.ms.families ⟨i + 1, hi⟩) :
    (∑ i ∈ Finset.range (P.card - 1),
      if hi : i + 1 < P.card then (Q i hi).width + (Q i hi).height else 0) ≤
      20 * (d : ℝ) * ((harmonic (P.card - 1) : ℚ) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hterm : ∀ i ∈ Finset.range (P.card - 1),
      (if hi : i + 1 < P.card then (Q i hi).width + (Q i hi).height else 0) ≤
      20 * (d : ℝ) * (((P.card - (i + 1) : ℕ) : ℝ)⁻¹) := by
    intro i hiR
    have hi : i + 1 < P.card := by
      have := Finset.mem_range.mp hiR; omega
    simp only [hi, ↓reduceDIte]
    set idx : Fin P.card := ⟨i + 1, hi⟩
    have hcell := db.rect_in_cell idx (Q i hi) (hQ i hi)
    have hgrid := (db.grid_size idx).2
    have hm_pos_nat : 1 ≤ P.card - (i + 1) := by omega
    have hm_pos : (0 : ℝ) < ((P.card - (i + 1) : ℕ) : ℝ) := by exact_mod_cast hm_pos_nat
    have hm_cast : (P.card - (idx.val : ℝ)) = ((P.card - (i + 1) : ℕ) : ℝ) := by
      dsimp only [idx]
      rw [Nat.cast_sub (le_of_lt hi)]
    rw [hm_cast] at hgrid
    have hp_pos : (0 : ℝ) < (db.numCols idx : ℝ) := by
      by_contra hle; push Not at hle
      have : (1 : ℝ) / 2 * (d : ℝ) * (min (db.numCols idx : ℝ) (db.numRows idx : ℝ)) ≤ 0 := by
        have := min_le_left (db.numCols idx : ℝ) (db.numRows idx : ℝ)
        nlinarith
      linarith
    have hq_pos : (0 : ℝ) < (db.numRows idx : ℝ) := by
      by_contra hle; push Not at hle
      have : (1 : ℝ) / 2 * (d : ℝ) * (min (db.numCols idx : ℝ) (db.numRows idx : ℝ)) ≤ 0 := by
        have := min_le_right (db.numCols idx : ℝ) (db.numRows idx : ℝ)
        nlinarith
      linarith
    have hw_bound : (Q i hi).width ≤ 10 * (d : ℝ) * (((P.card - (i + 1) : ℕ) : ℝ)⁻¹) := by
      have hp_le : 2 * ((P.card - (i + 1) : ℕ) : ℝ) ≤ (d : ℝ) * (db.numCols idx : ℝ) := by
        have := min_le_left (db.numCols idx : ℝ) (db.numRows idx : ℝ)
        nlinarith
      have hdiv1 : (20 : ℝ) / (db.numCols idx : ℝ) ≤
          10 * (d : ℝ) / ((P.card - (i + 1) : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hp_pos hm_pos]
        nlinarith
      rw [div_eq_mul_inv] at hdiv1
      exact le_trans hcell.2.1 hdiv1
    have hh_bound : (Q i hi).height ≤ 10 * (d : ℝ) * (((P.card - (i + 1) : ℕ) : ℝ)⁻¹) := by
      have hq_le : 2 * ((P.card - (i + 1) : ℕ) : ℝ) ≤ (d : ℝ) * (db.numRows idx : ℝ) := by
        have := min_le_right (db.numCols idx : ℝ) (db.numRows idx : ℝ)
        nlinarith
      have hdiv1 : (20 : ℝ) / (db.numRows idx : ℝ) ≤
          10 * (d : ℝ) / ((P.card - (i + 1) : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hq_pos hm_pos]
        nlinarith
      rw [div_eq_mul_inv] at hdiv1
      exact le_trans hcell.2.2 hdiv1
    linarith
  calc (∑ i ∈ Finset.range (P.card - 1),
        if hi : i + 1 < P.card then (Q i hi).width + (Q i hi).height else 0)
    _ ≤ ∑ i ∈ Finset.range (P.card - 1),
          20 * (d : ℝ) * (((P.card - (i + 1) : ℕ) : ℝ)⁻¹) :=
        Finset.sum_le_sum hterm
    _ = 20 * (d : ℝ) *
          ∑ i ∈ Finset.range (P.card - 1), (((P.card - (i + 1) : ℕ) : ℝ)⁻¹) := by
        rw [← Finset.mul_sum]
    _ = 20 * (d : ℝ) * ((harmonic (P.card - 1) : ℚ) : ℝ) := by
        congr 1
        simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        rw [← Finset.sum_range_reflect (fun i ↦ (((i + 1 : ℕ) : ℝ)⁻¹)) (P.card - 1)]
        refine Finset.sum_congr rfl fun i hiR ↦ ?_
        have hi : i < P.card - 1 := Finset.mem_range.mp hiR
        congr 2
        omega

end Papers.arxiv_2310_04236
