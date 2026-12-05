module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panna Gehér, "Note on the chromatic number
   of Minkowski planes: the regular polygon case", arXiv:2301.13695,
   https://arxiv.org/abs/2301.13695v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13695.SzlamTheory

/-!
# Szlam Bounds, Minkowski/Euclidean Specializations, and Counterexamples

Finite-dimensional Minkowski and Euclidean specializations of Section 4
together with explicit counterexamples resolving the two discrepancies in the source text:

* **Boundedness and finite-dimensional specializations**:
  `bddAbove_ramseyTranslateProperty_minkowski`, `bddAbove_ramseyTranslateProperty_euclidean`,
  `isGreatest_szlamNumber_euclidean`, `isGreatest_szlamNumber_minkowski`,
  `chromaticNumber_euclidean_le_szlamNumber_add_one`,
  `chromaticNumber_minkowski_le_szlamNumber_add_one`, `theorem_two_euclidean`,
  `theorem_two_minkowski`, `szlamNumber_add_one_eq_min_subregular_euclidean`,
  `szlamNumber_add_one_eq_min_subregular_minkowski`, and
  `not_szlamNumber_eq_min_subregular_minkowski`.
* **1D counterexample to literal line 483**: `szlamNumber_real_one_eq_one`,
  `min_subregular_real_one_eq_two`, `not_szlamNumber_eq_min_subregular_real_one`.
* **Planar counterexample to distinctness of shifts in `\label{theorem2}`**:
  `exists_subregular_noninjective_shifts_plane` (a proper `17`-coloring of the Euclidean plane
  whose `17` color classes are all nonempty and subregular by `(C₁, v)` with strictly fewer than
  `17` distinct negated shifts).

## Main declarations

* `bddAbove_ramseyTranslateProperty_minkowski`, `bddAbove_ramseyTranslateProperty_euclidean`.
* `isGreatest_szlamNumber_euclidean`, `isGreatest_szlamNumber_minkowski`,
  `chromaticNumber_euclidean_le_szlamNumber_add_one`,
  `chromaticNumber_minkowski_le_szlamNumber_add_one`, `theorem_two_euclidean`,
  `theorem_two_minkowski`, `szlamNumber_add_one_eq_min_subregular_euclidean`,
  `szlamNumber_add_one_eq_min_subregular_minkowski`,
  `not_szlamNumber_eq_min_subregular_minkowski`.
* `szlamNumber_real_one_eq_one`, `min_subregular_real_one_eq_two`,
  `not_szlamNumber_eq_min_subregular_real_one`.
* `exists_subregular_noninjective_shifts_plane`.

## Source correspondence

* `szines.tex`, Section 4 (`\label{Szlam}`, lines 434--486,
  `arXiv:2301.13695v1`): specializations to $(\mathbb{R}^n, C)$ and $\mathbb{R}^n$, and line 483.

## Formalization Notes

* Line 483 omits `+ 1`: `not_szlamNumber_eq_min_subregular_minkowski` proves that `szlamNumber`
  differs from the minimum subregular coloring size on every finite-dimensional Minkowski space,
  with explicit 1D witness `not_szlamNumber_eq_min_subregular_real_one` (`szlamNumber = 1` vs
  minimum subregular `= 2`).
* Lines 474--482: `exists_subregular_noninjective_shifts_plane` proves that
  `{-v_1, ..., -v_k}` can have cardinality `< k` even when all `k` color classes are nonempty.
-/

public section

namespace Papers.arxiv_2301_13695

open Metric Set Convex SimpleGraph
open scoped Pointwise

/-! ### Boundedness of the Ramsey Translate Property -/

section Boundedness

private lemma floor_eq_of_abs_sub_add_one_lt {s t : ℝ} {M : ℕ} (hM : 0 < M)
    (hst : |s - t| + 1 < M) (hmod : ⌊s⌋ % (M : ℤ) = ⌊t⌋ % (M : ℤ)) : ⌊s⌋ = ⌊t⌋ := by
  have hdiv : (M : ℤ) ∣ (⌊s⌋ - ⌊t⌋) := Int.dvd_of_emod_eq_zero (by
    rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
  rcases hdiv with ⟨q, hq⟩
  have hs1 : (⌊s⌋ : ℝ) ≤ s := Int.floor_le s
  have hs2 : s < ⌊s⌋ + 1 := Int.lt_floor_add_one s
  have ht1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have ht2 : t < ⌊t⌋ + 1 := Int.lt_floor_add_one t
  have hlt1 : (⌊s⌋ : ℝ) - ⌊t⌋ < M := by
    have hst' : s - t ≤ |s - t| := le_abs_self (s - t)
    linarith
  have hlt2 : -M < (⌊s⌋ : ℝ) - ⌊t⌋ := by
    have hts' : t - s ≤ |s - t| := by rw [← abs_neg, neg_sub]; exact le_abs_self (t - s)
    linarith
  have hq_real : ((⌊s⌋ : ℝ) - ⌊t⌋) = (M : ℝ) * (q : ℝ) := by exact_mod_cast hq
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hq_lt : (q : ℝ) < 1 := by nlinarith
  have hq_gt : (-1 : ℝ) < q := by nlinarith
  have hq0 : q = 0 := by
    have h1 : q < 1 := by exact_mod_cast hq_lt
    have h2 : (-1 : ℤ) < q := by exact_mod_cast hq_gt
    omega
  subst hq0
  have hsub0 : ⌊s⌋ - ⌊t⌋ = 0 := by simpa using hq
  exact sub_eq_zero.mp hsub0

/-- The Ramsey translate property is bounded above on every finite-dimensional Minkowski space
`MinkowskiNormedSpace K hK`. -/
theorem bddAbove_ramseyTranslateProperty_minkowski {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : IsCenteredSymmetricConvexBody K) :
    BddAbove {k : ℕ | RamseyTranslateProperty (MinkowskiNormedSpace K hK) k} := by
  let X := MinkowskiNormedSpace K hK
  obtain ⟨c, C, hc_pos, hC_pos, hbound⟩ := hK.exists_gauge_equiv_norm
  let δ : ℝ := 1 / (2 * C * ((n : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  let M : ℕ := Nat.floor (1 / (c * δ)) + 2
  have hM_pos : 0 < M := by dsimp [M]; omega
  have hM_gt : 1 / (c * δ) + 1 < (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one (1 / (c * δ))
    have hM_cast : (M : ℝ) = (Nat.floor (1 / (c * δ)) : ℝ) + 2 := by
      dsimp [M]; push_cast; ring
    linarith
  let e : (Fin n → Fin M) ≃ Fin (M ^ n) := Fintype.equivFinOfCardEq (by simp)
  let gridCoord : X → Fin n → Fin M := fun x i ↦
    ⟨(⌊x.ofMinkowski i / δ⌋ % (M : ℤ)).toNat, by
      have h0 : 0 ≤ ⌊x.ofMinkowski i / δ⌋ % (M : ℤ) :=
        Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hM_pos.ne')
      have hM : ⌊x.ofMinkowski i / δ⌋ % (M : ℤ) < (M : ℤ) :=
        Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hM_pos)
      omega⟩
  let cFn : X → Fin (M ^ n) := fun x ↦ e (gridCoord x)
  have hc_valid : ∀ {x y : X}, (unitDistGraph X).Adj x y → cFn x ≠ cFn y := by
    intro x y hxy hcol
    rw [unitDistGraph_adj, dist_eq_norm, MinkowskiNormedSpace.norm_eq_gauge,
      MinkowskiNormedSpace.ofMinkowski_sub] at hxy
    set z : EuclideanSpace ℝ (Fin n) := x.ofMinkowski - y.ofMinkowski
    have hz_gauge : gauge K z = 1 := hxy
    obtain ⟨hlow, hhi⟩ := hbound z
    rw [hz_gauge] at hlow hhi
    have hnorm_le : ‖z‖ ≤ 1 / c := (le_div_iff₀' hc_pos).mpr hlow
    have hgrid : gridCoord x = gridCoord y := e.injective hcol
    have hz_coord_lt : ∀ i : Fin n, |z i| < δ := by
      intro i
      have hzi_le : |z i| ≤ 1 / c := by
        have h1 : ‖z i‖ ≤ ‖z‖ := PiLp.norm_apply_le z i
        rw [Real.norm_eq_abs] at h1
        exact h1.trans hnorm_le
      have hsub : x.ofMinkowski i / δ - y.ofMinkowski i / δ = z i / δ := by
        have hzi : z i = x.ofMinkowski i - y.ofMinkowski i := rfl
        rw [hzi, sub_div]
      have hdiv_le : |x.ofMinkowski i / δ - y.ofMinkowski i / δ| ≤ 1 / (c * δ) := by
        rw [hsub, abs_div, abs_of_pos hδ_pos, div_le_iff₀ hδ_pos]
        calc |z i| ≤ 1 / c := hzi_le
          _ = 1 / (c * δ) * δ := by field_simp [hc_pos.ne', hδ_pos.ne']
      have hgi := congrArg Fin.val (congrFun hgrid i)
      dsimp [gridCoord] at hgi
      have hx0 : 0 ≤ ⌊x.ofMinkowski i / δ⌋ % (M : ℤ) :=
        Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hM_pos.ne')
      have hy0 : 0 ≤ ⌊y.ofMinkowski i / δ⌋ % (M : ℤ) :=
        Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hM_pos.ne')
      have hmod : ⌊x.ofMinkowski i / δ⌋ % (M : ℤ) = ⌊y.ofMinkowski i / δ⌋ % (M : ℤ) := by
        omega
      have hfloor := floor_eq_of_abs_sub_add_one_lt hM_pos (by linarith) hmod
      have hs1 : (⌊x.ofMinkowski i / δ⌋ : ℝ) ≤ x.ofMinkowski i / δ := Int.floor_le _
      have hs2 : x.ofMinkowski i / δ < ⌊x.ofMinkowski i / δ⌋ + 1 := Int.lt_floor_add_one _
      have ht1 : (⌊y.ofMinkowski i / δ⌋ : ℝ) ≤ y.ofMinkowski i / δ := Int.floor_le _
      have ht2 : y.ofMinkowski i / δ < ⌊y.ofMinkowski i / δ⌋ + 1 := Int.lt_floor_add_one _
      rw [hfloor] at hs1 hs2
      have hlt1 : |x.ofMinkowski i / δ - y.ofMinkowski i / δ| < 1 :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [hsub, abs_div, abs_of_pos hδ_pos, div_lt_one hδ_pos] at hlt1
      exact hlt1
    have hnorm_sq : ‖z‖ ^ 2 ≤ (n : ℝ) * δ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin n, ‖z i‖ ^ 2
          ≤ ∑ _ : Fin n, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]
            exact sq_le_sq' (by linarith [(hz_coord_lt i).le, abs_nonneg (z i)])
              (hz_coord_lt i).le
        _ = (n : ℝ) * δ ^ 2 := by simp
    have hn_sq : (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hmul_lt : (n : ℝ) * δ ^ 2 < (1 / (2 * C)) ^ 2 := by
      have h1 : ((n : ℝ) + 1) ^ 2 * δ ^ 2 = (1 / (2 * C)) ^ 2 := by
        dsimp [δ]
        field_simp [hC_pos.ne']
      calc (n : ℝ) * δ ^ 2 < ((n : ℝ) + 1) ^ 2 * δ ^ 2 :=
            mul_lt_mul_of_pos_right hn_sq (sq_pos_of_pos hδ_pos)
        _ = (1 / (2 * C)) ^ 2 := h1
    have hC_sq_lt : (C * ‖z‖) ^ 2 < 1 := by
      have h2 : (1 / (2 * C)) ^ 2 = (1 / 4 : ℝ) * (1 / C ^ 2) := by
        field_simp [hC_pos.ne']; ring
      have h3 : ‖z‖ ^ 2 < (1 / (2 * C)) ^ 2 := hnorm_sq.trans_lt hmul_lt
      calc (C * ‖z‖) ^ 2 = C ^ 2 * ‖z‖ ^ 2 := by ring
        _ < C ^ 2 * (1 / (2 * C)) ^ 2 := mul_lt_mul_of_pos_left h3 (sq_pos_of_pos hC_pos)
        _ = 1 / 4 := by rw [h2]; field_simp [hC_pos.ne']
        _ < 1 := by norm_num
    nlinarith [mul_nonneg hC_pos.le (norm_nonneg z)]
  let col : (unitDistGraph X).Coloring (Fin (M ^ n)) := Coloring.mk cFn hc_valid
  have hsub : IsSubregularColoring (col : X → Fin (M ^ n)) := by
    rw [isSubregularColoring_iff]
    intro i
    let fi : Fin n → Fin M := e.symm i
    let f0 : Fin n → Fin M := e.symm ⟨0, i.pos⟩
    let v : X := MinkowskiNormedSpace.toMinkowski K hK
      (WithLp.toLp 2 (fun j : Fin n ↦ δ * (((fi j : ℕ) : ℤ) - ((f0 j : ℕ) : ℤ))))
    refine ⟨v, fun y hy ↦ ?_⟩
    change cFn y = i at hy
    have hgy : gridCoord y = fi := e.eq_symm_apply.mpr hy
    refine ⟨y - v, ?_, sub_add_cancel y v⟩
    change cFn (y - v) = ⟨0, i.pos⟩
    have hg_sub : gridCoord (y - v) = f0 := by
      ext j
      dsimp [gridCoord]
      have hdiv : (y - v).ofMinkowski j / δ =
          y.ofMinkowski j / δ + (((f0 j : ℕ) : ℤ) - ((fi j : ℕ) : ℤ)) := by
        rw [MinkowskiNormedSpace.ofMinkowski_sub, PiLp.sub_apply]
        change (y.ofMinkowski j - δ * (((fi j : ℕ) : ℤ) - ((f0 j : ℕ) : ℤ))) / δ = _
        field_simp [hδ_pos.ne']
        ring
      have hfl : ⌊(y - v).ofMinkowski j / δ⌋ =
          ⌊y.ofMinkowski j / δ⌋ + (((f0 j : ℕ) : ℤ) - ((fi j : ℕ) : ℤ)) := by
        rw [hdiv]
        exact_mod_cast Int.floor_add_intCast (y.ofMinkowski j / δ)
          (((f0 j : ℕ) : ℤ) - ((fi j : ℕ) : ℤ))
      have hyj_val := congrArg Fin.val (congrFun hgy j)
      dsimp [gridCoord] at hyj_val
      have hy0 : 0 ≤ ⌊y.ofMinkowski j / δ⌋ % (M : ℤ) :=
        Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hM_pos.ne')
      have hyM : ⌊y.ofMinkowski j / δ⌋ % (M : ℤ) = ((fi j : ℕ) : ℤ) := by omega
      have hmod_eq : ⌊(y - v).ofMinkowski j / δ⌋ % (M : ℤ) = ((f0 j : ℕ) : ℤ) := by
        have hf0_lt : ((f0 j : ℕ) : ℤ) < M := by exact_mod_cast (f0 j).isLt
        have hf0_nn : 0 ≤ ((f0 j : ℕ) : ℤ) := Int.natCast_nonneg _
        have hsum_eq : ((fi j : ℕ) : ℤ) + (((f0 j : ℕ) : ℤ) - ((fi j : ℕ) : ℤ)) =
            ((f0 j : ℕ) : ℤ) := by ring
        have hmod_add :
            (⌊y.ofMinkowski j / δ⌋ + (((f0 j : ℕ) : ℤ) - ((fi j : ℕ) : ℤ))) % (M : ℤ) =
              (⌊y.ofMinkowski j / δ⌋ % (M : ℤ) +
                (((f0 j : ℕ) : ℤ) - ((fi j : ℕ) : ℤ))) % (M : ℤ) := by
          simp only [Int.add_emod, Int.emod_emod]
        rw [hfl, hmod_add, hyM, hsum_eq, Int.emod_eq_of_lt hf0_nn hf0_lt]
      rw [hmod_eq]
      exact Int.toNat_natCast _
    change e (gridCoord (y - v)) = ⟨0, i.pos⟩
    rw [hg_sub]
    exact e.apply_symm_apply _
  obtain ⟨C₁, v, hsubBy⟩ := hsub.exists_isSubregularBy
  exact bddAbove_ramseyTranslateProperty_of_isSubregularBy hsubBy

/-- The Ramsey translate property is bounded above on `EuclideanSpace ℝ (Fin n)` for every
`n : ℕ`. -/
theorem bddAbove_ramseyTranslateProperty_euclidean (n : ℕ) :
    BddAbove {k : ℕ | RamseyTranslateProperty (EuclideanSpace ℝ (Fin n)) k} :=
  (bddAbove_ramseyTranslateProperty_iff_of_addIsometryEquiv minkowskiClosedBallOneIsometryEquiv
    minkowskiClosedBallOneIsometryEquiv_add).mp
    (bddAbove_ramseyTranslateProperty_minkowski
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      (isCenteredSymmetricConvexBody_closedBall one_pos))

end Boundedness

/-! ### Euclidean and Minkowski Specializations -/

section Specializations

private lemma infinite_euclideanSpace_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Infinite (EuclideanSpace ℝ (Fin n)) := by
  let f : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    WithLp.toLp 2 (fun i : Fin n ↦ if (i : ℕ) = 0 then t else 0)
  refine Infinite.of_injective f fun t₁ t₂ ht ↦ ?_
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, hn⟩) ht
  simpa [f] using h0

private lemma infinite_minkowski_of_pos {n : ℕ} (hn : 1 ≤ n)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCenteredSymmetricConvexBody K) :
    Infinite (MinkowskiNormedSpace K hK) := by
  have : Infinite (EuclideanSpace ℝ (Fin n)) := infinite_euclideanSpace_of_pos hn
  exact (MinkowskiNormedSpace.linearEquiv K hK).toEquiv.infinite_iff.mpr inferInstance

/-- `szlamNumber (EuclideanSpace ℝ (Fin n))` is the greatest `k` satisfying
`RamseyTranslateProperty (EuclideanSpace ℝ (Fin n)) k`. -/
theorem isGreatest_szlamNumber_euclidean (n : ℕ) :
    IsGreatest {k : ℕ | RamseyTranslateProperty (EuclideanSpace ℝ (Fin n)) k}
      (szlamNumber (EuclideanSpace ℝ (Fin n))) :=
  isGreatest_szlamNumber (bddAbove_ramseyTranslateProperty_euclidean n)

/-- `szlamNumber (MinkowskiNormedSpace K hK)` is the greatest `k` satisfying
`RamseyTranslateProperty (MinkowskiNormedSpace K hK) k`. -/
theorem isGreatest_szlamNumber_minkowski {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : IsCenteredSymmetricConvexBody K) :
    IsGreatest {k : ℕ | RamseyTranslateProperty (MinkowskiNormedSpace K hK) k}
      (szlamNumber (MinkowskiNormedSpace K hK)) :=
  isGreatest_szlamNumber (bddAbove_ramseyTranslateProperty_minkowski K hK)

/-- Chromatic-number upper bound on `EuclideanSpace ℝ (Fin n)` via `szlamNumber`. -/
theorem chromaticNumber_euclidean_le_szlamNumber_add_one (n : ℕ) :
    (unitDistGraph (EuclideanSpace ℝ (Fin n))).chromaticNumber ≤
      szlamNumber (EuclideanSpace ℝ (Fin n)) + 1 :=
  chromaticNumber_le_szlamNumber_add_one (bddAbove_ramseyTranslateProperty_euclidean n)

/-- Chromatic-number upper bound on `MinkowskiNormedSpace K hK` via `szlamNumber`. -/
theorem chromaticNumber_minkowski_le_szlamNumber_add_one {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCenteredSymmetricConvexBody K) :
    (unitDistGraph (MinkowskiNormedSpace K hK)).chromaticNumber ≤
      szlamNumber (MinkowskiNormedSpace K hK) + 1 :=
  chromaticNumber_le_szlamNumber_add_one (bddAbove_ramseyTranslateProperty_minkowski K hK)

/-- Subregular converse on `EuclideanSpace ℝ (Fin n)` for `1 ≤ n`. -/
theorem theorem_two_euclidean {n : ℕ} (hn : 1 ≤ n) {k : ℕ}
    {c : (unitDistGraph (EuclideanSpace ℝ (Fin n))).Coloring (Fin k)}
    {C₁ : Set (EuclideanSpace ℝ (Fin n))} {v : Fin k → EuclideanSpace ℝ (Fin n)}
    (hsub : IsSubregularBy c C₁ v) :
    ∃ K : Finset (EuclideanSpace ℝ (Fin n)), K.card = k ∧ (∀ i : Fin k, -v i ∈ K) ∧
      AvoidsUnitDist C₁ ∧ AvoidsAllTranslates C₁ᶜ (K : Set (EuclideanSpace ℝ (Fin n))) :=
  have := infinite_euclideanSpace_of_pos hn
  theorem_two hsub

/-- Subregular converse on `MinkowskiNormedSpace K hK` for `1 ≤ n`. -/
theorem theorem_two_minkowski {n : ℕ} (hn : 1 ≤ n)
    {C : Set (EuclideanSpace ℝ (Fin n))} {hC : IsCenteredSymmetricConvexBody C}
    {k : ℕ} {c : (unitDistGraph (MinkowskiNormedSpace C hC)).Coloring (Fin k)}
    {C₁ : Set (MinkowskiNormedSpace C hC)}
    {v : Fin k → MinkowskiNormedSpace C hC} (hsub : IsSubregularBy c C₁ v) :
    ∃ K : Finset (MinkowskiNormedSpace C hC), K.card = k ∧ (∀ i : Fin k, -v i ∈ K) ∧
      AvoidsUnitDist C₁ ∧ AvoidsAllTranslates C₁ᶜ (K : Set (MinkowskiNormedSpace C hC)) :=
  have := infinite_minkowski_of_pos hn C hC
  theorem_two hsub

/-- Exact minimum-subregular characterization on `EuclideanSpace ℝ (Fin n)` for all `n : ℕ`. -/
theorem szlamNumber_add_one_eq_min_subregular_euclidean (n : ℕ) :
    szlamNumber (EuclideanSpace ℝ (Fin n)) + 1 =
      sInf {k : ℕ | 0 < k ∧
        ∃ c : (unitDistGraph (EuclideanSpace ℝ (Fin n))).Coloring (Fin k),
          IsSubregularColoring (c : EuclideanSpace ℝ (Fin n) → Fin k)} :=
  szlamNumber_add_one_eq_min_subregular (bddAbove_ramseyTranslateProperty_euclidean n)

/-- Exact minimum-subregular characterization on `MinkowskiNormedSpace K hK` for all `n : ℕ`. -/
theorem szlamNumber_add_one_eq_min_subregular_minkowski {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCenteredSymmetricConvexBody K) :
    szlamNumber (MinkowskiNormedSpace K hK) + 1 =
      sInf {k : ℕ | 0 < k ∧
        ∃ c : (unitDistGraph (MinkowskiNormedSpace K hK)).Coloring (Fin k),
          IsSubregularColoring (c : MinkowskiNormedSpace K hK → Fin k)} :=
  szlamNumber_add_one_eq_min_subregular (bddAbove_ramseyTranslateProperty_minkowski K hK)

/-- For every `n : ℕ` and centered symmetric convex body `K` in `EuclideanSpace ℝ (Fin n)`,
`szlamNumber` differs from the minimum positive `k` admitting a subregular proper `k`-coloring. -/
theorem not_szlamNumber_eq_min_subregular_minkowski {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCenteredSymmetricConvexBody K) :
    szlamNumber (MinkowskiNormedSpace K hK) ≠
      sInf {k : ℕ | 0 < k ∧
        ∃ c : (unitDistGraph (MinkowskiNormedSpace K hK)).Coloring (Fin k),
          IsSubregularColoring (c : MinkowskiNormedSpace K hK → Fin k)} := by
  rw [← szlamNumber_add_one_eq_min_subregular_minkowski K hK]
  omega

end Specializations

/-! ### Counterexample to Literal Line 483 on the One-Dimensional Minkowski Space -/

section OneDimensionalCounterexample

private noncomputable def euclideanOneToReal : EuclideanSpace ℝ (Fin 1) ≃ᵢ ℝ where
  toFun x := x 0
  invFun r := WithLp.toLp 2 (fun _ ↦ r)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  isometry_toFun x y := by
    simp only [edist_dist, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma szlamNumber_real_eq_one : szlamNumber ℝ = 1 := by
  have h1 : RamseyTranslateProperty ℝ 1 := by
    rw [ramseyTranslateProperty_iff]
    intro K hK R
    rcases Finset.eq_empty_or_nonempty K with rfl | ⟨a, ha⟩
    · right
      rw [avoidsAllTranslates_iff]
      intro hAv
      exact hAv 0 (by simp)
    · have hK_eq : K = {a} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb ↦ ?_⟩
        by_contra hba
        have h2 : 2 ≤ K.card := Finset.one_lt_card.mpr ⟨b, hb, a, ha, hba⟩
        omega
      subst hK_eq
      by_cases hAv : AvoidsAllTranslates Rᶜ ({a} : Set ℝ)
      · left
        rw [avoidsUnitDist_iff]
        intro hR
        have hall : ∀ x : ℝ, x ∈ R := by
          intro x
          have hnot := (avoidsAllTranslates_iff _ _).mp hAv (x - a)
          rw [Set.subset_def] at hnot
          push Not at hnot
          obtain ⟨_, ⟨y, hy, rfl⟩, hyR⟩ := hnot
          rw [Set.mem_singleton_iff] at hy
          subst hy
          simpa using hyR
        have hd : Dist.dist (0 : ℝ) 1 = 1 := by simp [Real.dist_eq]
        exact hR 0 (hall 0) 1 (hall 1) hd
      · exact Or.inr (by simpa using hAv)
  have hnot2 : ¬ RamseyTranslateProperty ℝ 2 := by
    intro hram
    let K : Finset ℝ := {0, 1}
    let R : Set ℝ := {x : ℝ | ⌊x⌋ % 2 = 0}
    have hK_le : K.card ≤ 2 := Finset.card_le_two
    have hR : AvoidsUnitDist R := by
      rw [avoidsUnitDist_iff]
      intro x hx y hy hd
      rw [Real.dist_eq, abs_eq zero_le_one] at hd
      change ⌊x⌋ % 2 = 0 at hx
      change ⌊y⌋ % 2 = 0 at hy
      rcases hd with hxy | hxy
      · have hx' : x = y + 1 := by linarith
        rw [hx', Int.floor_add_one] at hx
        omega
      · have hy' : y = x + 1 := by linarith
        rw [hy', Int.floor_add_one] at hy
        omega
    have hB : AvoidsAllTranslates Rᶜ (K : Set ℝ) := by
      rw [avoidsAllTranslates_iff]
      intro m hm
      have h0 : 0 + m ∈ Rᶜ :=
        hm ⟨0, Finset.mem_coe.mpr (by simp [K]), rfl⟩
      have h1' : 1 + m ∈ Rᶜ :=
        hm ⟨1, Finset.mem_coe.mpr (by simp [K]), rfl⟩
      have hm0 : ⌊m⌋ % 2 ≠ 0 := by simpa [R] using h0
      have hm1 : ⌊m + 1⌋ % 2 ≠ 0 := by simpa [R, add_comm] using h1'
      rw [Int.floor_add_one] at hm1
      omega
    rw [ramseyTranslateProperty_iff] at hram
    rcases hram K hK_le R with hnotR | hnotB
    · exact hnotR hR
    · exact hnotB hB
  have hbdd := bddAbove_ramseyTranslateProperty_of_not hnot2
  have hle : 1 ≤ szlamNumber ℝ := (isGreatest_szlamNumber hbdd).2 h1
  have hlt : szlamNumber ℝ < 2 := szlamNumber_lt_of_not_ramseyTranslateProperty hnot2
  omega

/-- On the `1`-dimensional Minkowski space with closed unit ball `closedBall 0 1`,
`szlamNumber` equals `1`. -/
theorem szlamNumber_real_one_eq_one :
    szlamNumber (MinkowskiNormedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (isCenteredSymmetricConvexBody_closedBall one_pos)) = 1 := by
  let e := minkowskiClosedBallOneIsometryEquiv.trans euclideanOneToReal
  have he_add : ∀ x y, e (x + y) = e x + e y := fun x y ↦ by
    simp only [e, IsometryEquiv.trans_apply, minkowskiClosedBallOneIsometryEquiv_add]
    rfl
  rw [szlamNumber_eq_of_addIsometryEquiv e he_add, szlamNumber_real_eq_one]

/-- On the `1`-dimensional Minkowski space with closed unit ball `closedBall 0 1`, the minimum
number of colors in a subregular proper coloring equals `2`. -/
theorem min_subregular_real_one_eq_two :
    sInf {k : ℕ | 0 < k ∧
      ∃ c : (unitDistGraph (MinkowskiNormedSpace
          (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
          (isCenteredSymmetricConvexBody_closedBall one_pos))).Coloring (Fin k),
        IsSubregularColoring (c : MinkowskiNormedSpace
          (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
          (isCenteredSymmetricConvexBody_closedBall one_pos) → Fin k)} = 2 := by
  rw [← szlamNumber_add_one_eq_min_subregular_minkowski, szlamNumber_real_one_eq_one]

/-- On the `1`-dimensional Minkowski space with closed unit ball `closedBall 0 1`, `szlamNumber`
equals `1` while the smallest positive `k` admitting a subregular proper `k`-coloring equals `2`,
so `szlamNumber` does not equal that minimum. -/
theorem not_szlamNumber_eq_min_subregular_real_one :
    szlamNumber (MinkowskiNormedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (isCenteredSymmetricConvexBody_closedBall one_pos)) ≠
      sInf {k : ℕ | 0 < k ∧
        ∃ c : (unitDistGraph (MinkowskiNormedSpace
            (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
            (isCenteredSymmetricConvexBody_closedBall one_pos))).Coloring (Fin k),
          IsSubregularColoring (c : MinkowskiNormedSpace
            (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
            (isCenteredSymmetricConvexBody_closedBall one_pos) → Fin k)} := by
  rw [szlamNumber_real_one_eq_one, min_subregular_real_one_eq_two]
  decide

end OneDimensionalCounterexample

/-! ### Non-Injective Subregular Shift Counterexample on the Minkowski Plane -/

section PlanarShiftCounterexample

private noncomputable def grid16
    (x : MinkowskiNormedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (isCenteredSymmetricConvexBody_closedBall one_pos)) : Fin 16 :=
  let a : ℤ := ⌊2 * x.ofMinkowski 0⌋ % 4
  let b : ℤ := ⌊2 * x.ofMinkowski 1⌋ % 4
  ⟨(a + 4 * b).toNat, by
    have ha0 : 0 ≤ a := Int.emod_nonneg _ (by norm_num)
    have ha4 : a < 4 := Int.emod_lt_of_pos _ (by norm_num)
    have hb0 : 0 ≤ b := Int.emod_nonneg _ (by norm_num)
    have hb4 : b < 4 := Int.emod_lt_of_pos _ (by norm_num)
    omega⟩

private lemma grid16_ne_of_adj
    {x y : MinkowskiNormedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (isCenteredSymmetricConvexBody_closedBall one_pos)}
    (hxy : (unitDistGraph _).Adj x y) : grid16 x ≠ grid16 y := by
  intro hcol
  rw [unitDistGraph_adj, dist_eq_norm, MinkowskiNormedSpace.norm_eq_gauge,
    MinkowskiNormedSpace.ofMinkowski_sub, gauge_closedBall zero_le_one, div_one] at hxy
  set z : EuclideanSpace ℝ (Fin 2) := x.ofMinkowski - y.ofMinkowski
  have hval := congrArg Fin.val hcol
  dsimp [grid16] at hval
  have hcoord : ∀ i : Fin 2, |z i| < 1 / 2 := by
    intro i
    have hzi_le : |z i| ≤ 1 := by
      have h1 : ‖z i‖ ≤ ‖z‖ := PiLp.norm_apply_le z i
      rw [Real.norm_eq_abs] at h1
      exact h1.trans hxy.le
    have hsub : 2 * x.ofMinkowski i - 2 * y.ofMinkowski i = 2 * z i := by
      have hzi : z i = x.ofMinkowski i - y.ofMinkowski i := rfl
      rw [hzi]
      ring
    have hdiv_le : |2 * x.ofMinkowski i - 2 * y.ofMinkowski i| + 1 < (4 : ℕ) := by
      rw [hsub, abs_mul, abs_of_pos two_pos]
      norm_num
      linarith
    have hmod : ⌊2 * x.ofMinkowski i⌋ % (4 : ℤ) = ⌊2 * y.ofMinkowski i⌋ % (4 : ℤ) := by
      have hx00 : 0 ≤ ⌊2 * x.ofMinkowski 0⌋ % 4 := Int.emod_nonneg _ (by norm_num)
      have hx04 : ⌊2 * x.ofMinkowski 0⌋ % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
      have hy00 : 0 ≤ ⌊2 * y.ofMinkowski 0⌋ % 4 := Int.emod_nonneg _ (by norm_num)
      have hy04 : ⌊2 * y.ofMinkowski 0⌋ % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
      have hx10 : 0 ≤ ⌊2 * x.ofMinkowski 1⌋ % 4 := Int.emod_nonneg _ (by norm_num)
      have hx14 : ⌊2 * x.ofMinkowski 1⌋ % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
      have hy10 : 0 ≤ ⌊2 * y.ofMinkowski 1⌋ % 4 := Int.emod_nonneg _ (by norm_num)
      have hy14 : ⌊2 * y.ofMinkowski 1⌋ % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
      rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> omega
    have hfloor := floor_eq_of_abs_sub_add_one_lt (M := 4) (by norm_num) hdiv_le hmod
    have hs1 : (⌊2 * x.ofMinkowski i⌋ : ℝ) ≤ 2 * x.ofMinkowski i := Int.floor_le _
    have hs2 : 2 * x.ofMinkowski i < ⌊2 * x.ofMinkowski i⌋ + 1 := Int.lt_floor_add_one _
    have ht1 : (⌊2 * y.ofMinkowski i⌋ : ℝ) ≤ 2 * y.ofMinkowski i := Int.floor_le _
    have ht2 : 2 * y.ofMinkowski i < ⌊2 * y.ofMinkowski i⌋ + 1 := Int.lt_floor_add_one _
    rw [hfloor] at hs1 hs2
    have hlt1 : |2 * x.ofMinkowski i - 2 * y.ofMinkowski i| < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [hsub, abs_mul, abs_of_pos two_pos] at hlt1
    linarith
  have hnorm_sq : ‖z‖ ^ 2 < 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have h0 := abs_lt.mp (hcoord 0)
    have h1 := abs_lt.mp (hcoord 1)
    nlinarith
  rw [hxy] at hnorm_sq
  norm_num at hnorm_sq

private noncomputable def splitGrid17
    (x : MinkowskiNormedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (isCenteredSymmetricConvexBody_closedBall one_pos)) : Fin 17 :=
  if grid16 x = 1 then (if x.ofMinkowski 0 < 0 then 1 else 16)
  else ⟨(grid16 x : ℕ), by have := (grid16 x).isLt; omega⟩

private lemma splitGrid17_ne_of_adj
    {x y : MinkowskiNormedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (isCenteredSymmetricConvexBody_closedBall one_pos)}
    (hxy : (unitDistGraph _).Adj x y) : splitGrid17 x ≠ splitGrid17 y := by
  intro hcol
  apply grid16_ne_of_adj hxy
  have hval := congrArg Fin.val hcol
  dsimp [splitGrid17] at hval
  by_cases hx : grid16 x = 1 <;> by_cases hy : grid16 y = 1
  · exact hx.trans hy.symm
  · simp only [hx, hy, ↓reduceIte] at hval
    have hy_lt : (grid16 y : ℕ) < 16 := (grid16 y).isLt
    split_ifs at hval with hx0
    · exact absurd (Fin.ext (by omega) : grid16 y = 1) hy
    · omega
  · simp only [hx, hy, ↓reduceIte] at hval
    have hx_lt : (grid16 x : ℕ) < 16 := (grid16 x).isLt
    split_ifs at hval with hy0
    · exact absurd (Fin.ext (by omega) : grid16 x = 1) hx
    · omega
  · simp only [hx, hy, ↓reduceIte] at hval
    exact Fin.ext hval

private lemma grid16_pt (j : Fin 16) (m : ℤ) :
    let hK := isCenteredSymmetricConvexBody_closedBall (E := EuclideanSpace ℝ (Fin 2)) one_pos
    let a : ℤ := ((j : ℕ) % 4 : ℕ)
    let b : ℤ := ((j : ℕ) / 4 : ℕ)
    let p : MinkowskiNormedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) hK :=
      MinkowskiNormedSpace.toMinkowski _ hK !₂[((a : ℝ) + 4 * (m : ℝ)) / 2, (b : ℝ) / 2]
    grid16 p = j := by
  intro hK a b p
  have ha0 : 0 ≤ a ∧ a < 4 :=
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.mod_lt _ (by norm_num))⟩
  have hb0 : 0 ≤ b ∧ b < 4 :=
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.div_lt_of_lt_mul (by have := j.isLt; omega))⟩
  have h0 : 2 * p.ofMinkowski 0 = ((a + 4 * m : ℤ) : ℝ) := by
    simp only [p, MinkowskiNormedSpace.ofMinkowski_toMinkowski, Matrix.cons_val_zero]
    push_cast
    ring
  have h1 : 2 * p.ofMinkowski 1 = (b : ℝ) := by
    simp only [p, MinkowskiNormedSpace.ofMinkowski_toMinkowski, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hfl0 : ⌊2 * p.ofMinkowski 0⌋ = a + 4 * m := by
    rw [h0, Int.floor_intCast]
  have hfl1 : ⌊2 * p.ofMinkowski 1⌋ = b := by
    rw [h1, Int.floor_intCast]
  have hm0 : ⌊2 * p.ofMinkowski 0⌋ % 4 = a := by
    rw [hfl0, mul_comm 4 m, Int.add_mul_emod_self_right, Int.emod_eq_of_lt ha0.1 ha0.2]
  have hm1 : ⌊2 * p.ofMinkowski 1⌋ % 4 = b := by
    rw [hfl1, Int.emod_eq_of_lt hb0.1 hb0.2]
  apply Fin.ext
  dsimp [grid16]
  rw [hm0, hm1]
  have hj_eq : (a + 4 * b).toNat = (j : ℕ) := by dsimp [a, b]; zify; omega
  exact hj_eq

/-- On the `2`-dimensional Minkowski plane with closed Euclidean unit ball `closedBall 0 1`, there
exists a proper `17`-coloring `c` whose `17` color classes are all nonempty and which is subregular
by `(C₁, v)` whose negated shift set `Set.range (fun i ↦ -v i)` is a finite configuration `K` of
cardinality strictly less than `17`. -/
theorem exists_subregular_noninjective_shifts_plane :
    ∃ (c : (unitDistGraph (MinkowskiNormedSpace
          (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
          (isCenteredSymmetricConvexBody_closedBall one_pos))).Coloring (Fin 17))
      (C₁ : Set (MinkowskiNormedSpace
          (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
          (isCenteredSymmetricConvexBody_closedBall one_pos)))
      (v : Fin 17 → MinkowskiNormedSpace
          (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
          (isCenteredSymmetricConvexBody_closedBall one_pos))
      (K : Finset (MinkowskiNormedSpace
          (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
          (isCenteredSymmetricConvexBody_closedBall one_pos))),
      (∀ i : Fin 17, {x | c x = i}.Nonempty) ∧
        IsSubregularBy c C₁ v ∧
        (K : Set _) = Set.range (fun i ↦ -v i) ∧
        K.card < 17 := by
  classical
  let hK := isCenteredSymmetricConvexBody_closedBall
    (E := EuclideanSpace ℝ (Fin 2)) one_pos
  let M := MinkowskiNormedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) hK
  let c : (unitDistGraph M).Coloring (Fin 17) := Coloring.mk splitGrid17 splitGrid17_ne_of_adj
  let C₁ : Set M := {x | c x = 0}
  let v : Fin 17 → M := fun i ↦
    let j : Fin 16 := if i = 16 then 1 else ⟨(i : ℕ) % 16, Nat.mod_lt _ (by norm_num)⟩
    let a : ℤ := ((j : ℕ) % 4 : ℕ)
    let b : ℤ := ((j : ℕ) / 4 : ℕ)
    MinkowskiNormedSpace.toMinkowski _ hK !₂[(a : ℝ) / 2, (b : ℝ) / 2]
  refine ⟨c, C₁, v, Finset.univ.image (fun i : Fin 17 ↦ -v i), ?_, ?_, by simp, ?_⟩
  · intro i
    by_cases hi16 : i = 16
    · subst hi16
      let p : M := MinkowskiNormedSpace.toMinkowski _ hK !₂[(1 : ℝ) / 2, 0]
      refine ⟨p, ?_⟩
      change splitGrid17 p = 16
      have hp : grid16 p = 1 := by
        simpa [p] using grid16_pt 1 0
      have hp0 : ¬ p.ofMinkowski 0 < 0 := by
        simp only [p, MinkowskiNormedSpace.ofMinkowski_toMinkowski, Matrix.cons_val_zero]
        norm_num
      simp [splitGrid17, hp, hp0]
    · by_cases hi1 : i = 1
      · subst hi1
        let p : M := MinkowskiNormedSpace.toMinkowski _ hK
          !₂[((1 : ℝ) + 4 * (-1 : ℝ)) / 2, 0]
        refine ⟨p, ?_⟩
        change splitGrid17 p = 1
        have hp : grid16 p = 1 := by
          simpa [p] using grid16_pt 1 (-1)
        have hp0 : p.ofMinkowski 0 < 0 := by
          simp only [p, MinkowskiNormedSpace.ofMinkowski_toMinkowski, Matrix.cons_val_zero]
          norm_num
        simp [splitGrid17, hp, hp0]
      · let j : Fin 16 := ⟨(i : ℕ), by have := i.isLt; omega⟩
        let a : ℤ := ((j : ℕ) % 4 : ℕ)
        let b : ℤ := ((j : ℕ) / 4 : ℕ)
        let p : M := MinkowskiNormedSpace.toMinkowski _ hK !₂[(a : ℝ) / 2, (b : ℝ) / 2]
        refine ⟨p, ?_⟩
        change splitGrid17 p = i
        have hp : grid16 p = j := by
          simpa [p, a, b] using grid16_pt j 0
        have hp1 : grid16 p ≠ 1 := by
          rw [hp]
          intro h1
          apply hi1
          exact Fin.ext (by simpa [j] using congrArg Fin.val h1)
        dsimp [splitGrid17]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp1)]
        apply Fin.ext
        change (grid16 p : ℕ) = (i : ℕ)
        rw [hp]
  · rw [isSubregularBy_iff]
    refine ⟨fun x hx y hy hd ↦ c.valid (unitDistGraph_adj.mpr hd) (hx.trans hy.symm), ?_⟩
    intro i x hx
    change splitGrid17 x = i at hx
    let j : Fin 16 := if i = 16 then 1 else ⟨(i : ℕ) % 16, Nat.mod_lt _ (by norm_num)⟩
    have hgx : grid16 x = j := by
      dsimp [splitGrid17] at hx
      split_ifs at hx with h1 hx0
      · subst hx
        simp [j, h1]
      · subst hx
        simp [j, h1]
      · have hval := congrArg Fin.val hx
        have hi16 : i ≠ 16 := by
          intro h
          rw [h] at hval
          have := (grid16 x).isLt
          change (grid16 x : ℕ) = 16 at hval
          omega
        have hi_lt : (i : ℕ) < 16 := by
          have := i.isLt
          have hne : (i : ℕ) ≠ 16 := fun h ↦ hi16 (Fin.ext h)
          omega
        apply Fin.ext
        dsimp [j]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi16)]
        change (grid16 x : ℕ) = (i : ℕ) % 16
        rw [Nat.mod_eq_of_lt hi_lt]
        exact hval
    let a : ℤ := ((j : ℕ) % 4 : ℕ)
    let b : ℤ := ((j : ℕ) / 4 : ℕ)
    have hgx_val := congrArg Fin.val hgx
    dsimp [grid16] at hgx_val
    have hx00 : 0 ≤ ⌊2 * x.ofMinkowski 0⌋ % 4 := Int.emod_nonneg _ (by norm_num)
    have hx04 : ⌊2 * x.ofMinkowski 0⌋ % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
    have hx10 : 0 ≤ ⌊2 * x.ofMinkowski 1⌋ % 4 := Int.emod_nonneg _ (by norm_num)
    have hx14 : ⌊2 * x.ofMinkowski 1⌋ % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
    have ha0 : 0 ≤ a ∧ a < 4 :=
      ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.mod_lt _ (by norm_num))⟩
    have hb0 : 0 ≤ b ∧ b < 4 :=
      ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.div_lt_of_lt_mul (by have := j.isLt; omega))⟩
    have hmod_x0 : ⌊2 * x.ofMinkowski 0⌋ % 4 = a := by dsimp [a]; omega
    have hmod_x1 : ⌊2 * x.ofMinkowski 1⌋ % 4 = b := by dsimp [b]; omega
    refine ⟨x - v i, ?_, sub_add_cancel x (v i)⟩
    change splitGrid17 (x - v i) = 0
    have h0_sub : 2 * (x - v i).ofMinkowski 0 = 2 * x.ofMinkowski 0 + ((-a : ℤ) : ℝ) := by
      rw [MinkowskiNormedSpace.ofMinkowski_sub, PiLp.sub_apply]
      dsimp [v, j, a]
      push_cast
      ring
    have h1_sub : 2 * (x - v i).ofMinkowski 1 = 2 * x.ofMinkowski 1 + ((-b : ℤ) : ℝ) := by
      rw [MinkowskiNormedSpace.ofMinkowski_sub, PiLp.sub_apply]
      dsimp [v, j, b]
      push_cast
      ring
    have hfl0 : ⌊2 * (x - v i).ofMinkowski 0⌋ = ⌊2 * x.ofMinkowski 0⌋ + (-a) := by
      rw [h0_sub, Int.floor_add_intCast]
    have hfl1 : ⌊2 * (x - v i).ofMinkowski 1⌋ = ⌊2 * x.ofMinkowski 1⌋ + (-b) := by
      rw [h1_sub, Int.floor_add_intCast]
    have hm0 : ⌊2 * (x - v i).ofMinkowski 0⌋ % 4 = 0 := by
      rw [hfl0, Int.add_emod, hmod_x0]
      omega
    have hm1 : ⌊2 * (x - v i).ofMinkowski 1⌋ % 4 = 0 := by
      rw [hfl1, Int.add_emod, hmod_x1]
      omega
    have hg0 : grid16 (x - v i) = 0 := by
      apply Fin.ext
      dsimp [grid16]
      rw [hm0, hm1]
      norm_num
    simp [splitGrid17, hg0]
  · have hv16 : -v 16 = -v 1 := rfl
    have hsub : Finset.univ.image (fun i : Fin 17 ↦ -v i) ⊆
        (Finset.univ.erase (16 : Fin 17)).image (fun i : Fin 17 ↦ -v i) := by
      intro w hw
      rw [Finset.mem_image] at hw ⊢
      obtain ⟨i, _, rfl⟩ := hw
      by_cases hi : i = 16
      · exact ⟨1, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, by rw [hi, hv16]⟩
      · exact ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩
    calc (Finset.univ.image (fun i : Fin 17 ↦ -v i)).card
        ≤ ((Finset.univ.erase (16 : Fin 17)).image (fun i : Fin 17 ↦ -v i)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.erase (16 : Fin 17)).card := Finset.card_image_le
      _ = 16 := by decide
      _ < 17 := by decide

end PlanarShiftCounterexample

end Papers.arxiv_2301_13695
