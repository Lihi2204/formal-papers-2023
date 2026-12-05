module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad Crowley, Marco Vitturi,
   "A conditional bound on sphere tangencies in all dimensions", arXiv:2301.06414,
   https://arxiv.org/abs/2301.06414v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06414.IncidenceBounds
public import Papers.arxiv_2301_06414.Recursion

/-!
# Conditional Bound on Sphere Tangencies in All Dimensions (Sections 1 & 3.3)

Combines the Sections 3.1–3.2 incidence bounds (`IncidenceBounds`) with the Section 3.3 recursive
exponent accounting (`Recursion`) to establish the one-step recurrence for `Theta`, the general
tangency bound for `n ≥ 2` (`sphere_tangencies_bound_ge_two`), **Theorem 1** (`main_theorem`,
`n ≥ 3`), **Remark 1** (`circle_tangencies_bound`, the `O(N ^ (3 / 2))` planar circle-tangency
bound under `NoThreeMutuallyTangent`), and explicit joint-satisfiability witnesses in `ℝ³`
(`threeSpheresWitnessFin3`, `nonvacuity_main_theorem_three_spheres_fin3`) and `ℝ²`
(`threeCirclesWitnessFin2`, `nonvacuity_circle_tangencies_fin2`). All declarations in this module
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2301_06414.theta_recurrence_step`: one-step multiplicative-additive recurrence
  for `Theta n D B M` at any even degree `D ≥ 2`.
* `Papers.arxiv_2301_06414.sphere_tangencies_bound_ge_two`: conditional tangency bound
  `|(tangentPairs 𝒞).card| ≤ C * B ^ (1 / n - ε) * 𝒞.card ^ (2 - 1 / n + ε)` for all `n ≥ 2`.
* `Papers.arxiv_2301_06414.main_theorem`: Theorem 1 of Crowley–Vitturi
  for `n ≥ 3`.
* `Papers.arxiv_2301_06414.circle_tangencies_bound`: Remark 1 planar circle-tangency bound
  `|(tangentPairs 𝒞).card| ≤ C * 𝒞.card ^ (3 / 2)` for `n = 2` under `NoThreeMutuallyTangent`.
* `Papers.arxiv_2301_06414.witnessSphere0`, `Papers.arxiv_2301_06414.witnessSphere0_def`,
  `Papers.arxiv_2301_06414.witnessSphereX2`, `Papers.arxiv_2301_06414.witnessSphereX2_def`,
  `Papers.arxiv_2301_06414.witnessSphereY2`, `Papers.arxiv_2301_06414.witnessSphereY2_def`,
  `Papers.arxiv_2301_06414.threeSpheresWitnessFin3`,
  `Papers.arxiv_2301_06414.threeSpheresWitnessFin3_def`,
  `Papers.arxiv_2301_06414.nonvacuity_main_theorem_three_spheres_fin3`: explicit collection of
  three unit spheres in `ℝ³` with `4` ordered tangent pairs satisfying `(2, D)`-non-degeneracy for
  all `D`, witnessing joint satisfiability of `main_theorem`.
* `Papers.arxiv_2301_06414.witnessCircle0`, `Papers.arxiv_2301_06414.witnessCircle0_def`,
  `Papers.arxiv_2301_06414.witnessCircleX2`, `Papers.arxiv_2301_06414.witnessCircleX2_def`,
  `Papers.arxiv_2301_06414.witnessCircleY2`, `Papers.arxiv_2301_06414.witnessCircleY2_def`,
  `Papers.arxiv_2301_06414.threeCirclesWitnessFin2`,
  `Papers.arxiv_2301_06414.threeCirclesWitnessFin2_def`,
  `Papers.arxiv_2301_06414.nonvacuity_circle_tangencies_fin2`: explicit collection of three
  unit circles in `ℝ²` with `4` ordered tangent pairs and no three mutually tangent circles,
  witnessing joint satisfiability of `circle_tangencies_bound`.

## Source correspondence

Formalizes Sections 1 and 3.3 of `sphere_tangencies.tex`:
- Section 1 (`Theorem 1`, , lines 96–99): `main_theorem`.
- Section 1 (`Remark 1`, lines 104–106): `circle_tangencies_bound` (and `n = 2` case of
  `sphere_tangencies_bound_ge_two`).
- Section 3.3 (lines 252–278): `theta_recurrence_step`, combined with
  `exists_even_degree_and_const_of_recurrence` (for `1 ≤ B`) and
  `tangentPairs_eq_empty_of_isNonDegenerate_lt_one` + `zero_le_asymptotic_rhs` (for `0 < B < 1`).

## Formalization Notes

See `Papers/arxiv_2301_06414/IncidenceBounds.lean` and
`Papers/arxiv_2301_06414/RecursionErrata.lean` for the source-errata witnesses covering Sections
3.1–3.3.
-/

public section

namespace Papers.arxiv_2301_06414

open EuclideanGeometry EuclideanGeometry.Sphere

/-! ### One-step recurrence for `Theta`, Theorem 1, and Remark 1 -/

section MainTheoremProof

private lemma exists_rotated_liftedIncidencePairs {n : ℕ} (hn : 2 ≤ n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) (hpos : ∀ σ ∈ 𝒞, 0 < σ.radius) :
    ∃ 𝒞' : Finset (Sphere (EuclideanSpace ℝ (Fin n))),
      (∀ τ ∈ 𝒞', 0 < τ.radius) ∧
      𝒞'.card = 𝒞.card ∧
      ((tangentPairs 𝒞).card : ℝ) = ((liftedIncidencePairs (by omega) 𝒞').card : ℝ) ∧
      (∀ {B D : ℝ}, IsNonDegenerate 𝒞 B D → IsNonDegenerate 𝒞' B D) ∧
      (∀ τ₁ ∈ 𝒞', ∀ τ₂ ∈ 𝒞', τ₁ ≠ τ₂ → ∀ z, AreTangentAt τ₁ τ₂ z →
        z ⟨n - 1, by omega⟩ ≠ τ₁.center ⟨n - 1, by omega⟩ ∧
          z ⟨n - 1, by omega⟩ ≠ τ₂.center ⟨n - 1, by omega⟩) := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_avoiding_equator hn 𝒞 hpos
  let 𝒞' := mapSphereFinset U 𝒞
  have hpos' : ∀ τ ∈ 𝒞', 0 < τ.radius := pos_radius_mapSphereFinset U hpos
  have heq' : ∀ τ₁ ∈ 𝒞', ∀ τ₂ ∈ 𝒞', τ₁ ≠ τ₂ → ∀ z, AreTangentAt τ₁ τ₂ z →
      z ⟨n - 1, by omega⟩ ≠ τ₁.center ⟨n - 1, by omega⟩ ∧
        z ⟨n - 1, by omega⟩ ≠ τ₂.center ⟨n - 1, by omega⟩ := by
    intro τ₁ hτ₁ τ₂ hτ₂ hne z htan
    obtain ⟨σ₁, hσ₁, rfl⟩ := mem_mapSphereFinset_iff.mp hτ₁
    obtain ⟨σ₂, hσ₂, rfl⟩ := mem_mapSphereFinset_iff.mp hτ₂
    have hz' : AreTangentAt σ₁ σ₂ (U.symm z) := by
      rw [← areTangentAt_mapSphere_iff U, LinearIsometryEquiv.apply_symm_apply]; exact htan
    simpa [mapSphere_center] using
      hU σ₁ hσ₁ σ₂ hσ₂ (fun h ↦ hne (congrArg (mapSphere U) h)) (U.symm z) hz'
  refine ⟨𝒞', hpos', card_mapSphereFinset U 𝒞, ?_, fun hnd ↦ hnd.mapSphereFinset U, heq'⟩
  exact_mod_cast (card_tangentPairs_mapSphereFinset U 𝒞).symm.trans
    (card_tangentPairs_eq_card_liftedIncidencePairs hn hpos' heq')

private lemma card_liftedIncidencePairs_le_I1_add {n D : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D)
    {B : ℝ} (hB : 0 ≤ B) {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))}
    (hpos : ∀ σ ∈ 𝒞, 0 < σ.radius) (hnd : IsNonDegenerate 𝒞 B (D : ℝ))
    {P : MvPolynomial (Fin (2 * n - 1)) ℝ} (hP_ne : P ≠ 0) (h2P_deg : 2 * P.totalDegree ≤ D) :
    ((liftedIncidencePairs (by omega) 𝒞).card : ℝ) ≤
      ((liftedIncidencePairs (by omega) 𝒞 \
          liftedIncidencePairsOnZeroLocus (by omega) 𝒞 P).card : ℝ) +
        2 * B * (𝒞.card : ℝ) + (D : ℝ) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hI₃ := card_I3_le hn hD hpos hnd h2P_deg
  have hI₄ := card_liftedIncidencePairs_spheresOnZeroLocus_le hn hD hB hpos hnd hP_ne h2P_deg
  have hsplit1 : ((liftedIncidencePairs hn1 𝒞).card : ℝ) =
      ((liftedIncidencePairs hn1 𝒞 \ liftedIncidencePairsOnZeroLocus hn1 𝒞 P).card : ℝ) +
        ((liftedIncidencePairsOnZeroLocus hn1 𝒞 P).card : ℝ) := by
    exact_mod_cast card_liftedIncidencePairs_eq_sdiff_add hn1 𝒞 P
  have hsplit2 : ((liftedIncidencePairsOnZeroLocus hn1 𝒞 P).card : ℝ) =
      ((liftedIncidencePairsOnZeroLocus hn1 𝒞 P \
          liftedIncidencePairs hn1 (spheresOnZeroLocus hn1 𝒞 P)).card : ℝ) +
        ((liftedIncidencePairs hn1 (spheresOnZeroLocus hn1 𝒞 P)).card : ℝ) := by
    exact_mod_cast card_liftedIncidencePairsOnZeroLocus_eq_sdiff_add hn1 𝒞 P
  have hcard_sum : ((spheresNotOnZeroLocus hn1 𝒞 P).card : ℝ) +
      ((spheresOnZeroLocus hn1 𝒞 P).card : ℝ) = (𝒞.card : ℝ) := by
    exact_mod_cast card_spheresNotOnZeroLocus_add_card_spheresOnZeroLocus hn1 𝒞 P
  have hI₃₄ :
      ((liftedIncidencePairsOnZeroLocus hn1 𝒞 P \
          liftedIncidencePairs hn1 (spheresOnZeroLocus hn1 𝒞 P)).card : ℝ) +
        ((liftedIncidencePairs hn1 (spheresOnZeroLocus hn1 𝒞 P)).card : ℝ) ≤
      2 * B * (𝒞.card : ℝ) + (D : ℝ) ^ 2 := by
    calc ((liftedIncidencePairsOnZeroLocus hn1 𝒞 P \
            liftedIncidencePairs hn1 (spheresOnZeroLocus hn1 𝒞 P)).card : ℝ) +
          ((liftedIncidencePairs hn1 (spheresOnZeroLocus hn1 𝒞 P)).card : ℝ)
        ≤ 2 * B * ((spheresNotOnZeroLocus hn1 𝒞 P).card : ℝ) +
            (2 * B * ((spheresOnZeroLocus hn1 𝒞 P).card : ℝ) + (D : ℝ) ^ 2) :=
          add_le_add hI₃ hI₄
      _ = 2 * B * (𝒞.card : ℝ) + (D : ℝ) ^ 2 := by linear_combination 2 * B * hcard_sum
  linarith [hsplit1, hsplit2, hI₃₄]

/-- One-step recurrence for `Theta`: for `n ≥ 2`, even `D ≥ 2`, `B ≥ 0`, and `M ≥ 0`,
`Theta n D B M ≤ C₄ * D ^ (2n - 1) * Theta n D B (C₃ * D ^ (-n) * M) + 2BM + D^2` with
`C₃ = 2 ^ n * guthConst n ≥ 1` and `C₄ = 2 * (3 / 2) ^ (2 * n - 1) ≥ 1`. -/
theorem theta_recurrence_step {n D : ℕ} (hn : 2 ≤ n) (hD : 2 ≤ D) (hDeven : Even D)
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) :
    let C₃ : ℝ := (2 : ℝ) ^ n * guthConst n
    let C₄ : ℝ := 2 * ((3 : ℝ) / 2) ^ (2 * n - 1)
    Theta n (D : ℝ) B M ≤
      (C₄ * (D : ℝ) ^ (2 * n - 1)) * Theta n (D : ℝ) B (C₃ * (D : ℝ) ^ (-(n : ℤ)) * M) +
        2 * B * M + (D : ℝ) ^ 2 := by
  intro C₃ C₄
  rw [theta_eq_sSup n (D : ℝ) B hM]
  refine csSup_le (nonempty_theta_set n (D : ℝ) B hM) ?_
  rintro _ ⟨𝒞, ⟨hpos, hnd, hcard⟩, rfl⟩
  obtain ⟨𝒞', hpos', hcard_eq, htan_eq, hnd_map, heq'⟩ :=
    exists_rotated_liftedIncidencePairs hn 𝒞 hpos
  have hnd' : IsNonDegenerate 𝒞' B (D : ℝ) := hnd_map hnd
  have hcard' : (𝒞'.card : ℝ) ≤ M := by simpa [hcard_eq] using hcard
  obtain ⟨P, hP_ne, hP_deg, hI₁⟩ :=
    exists_partitioning_poly_I1_bound hn hD hDeven hM hpos' hnd' heq' hcard'
  have h2P_deg : 2 * P.totalDegree ≤ D := by obtain ⟨m, hm⟩ := hDeven; omega
  have hinc_le :=
    card_liftedIncidencePairs_le_I1_add hn (by omega : 1 ≤ D) hB hpos' hnd' hP_ne h2P_deg
  have hC₃_eq : guthConst n * 2 ^ n * M / (D : ℝ) ^ n = C₃ * (D : ℝ) ^ (-(n : ℤ)) * M := by
    rw [zpow_neg, zpow_natCast]; dsimp only [C₃]; ring
  have hC₄_eq : (2 * 3 ^ (2 * n - 1) : ℝ) * ((D / 2 : ℕ) : ℝ) ^ (2 * n - 1) =
      C₄ * (D : ℝ) ^ (2 * n - 1) := by
    obtain ⟨m, hm⟩ := hDeven
    rw [show D / 2 = m by omega, show (D : ℝ) = 2 * (m : ℝ) by rw [hm]; push_cast; ring]
    dsimp only [C₄]; rw [mul_pow, div_pow]; field_simp
  rw [hC₃_eq, hC₄_eq] at hI₁
  dsimp only
  have hBM : 2 * B * (𝒞'.card : ℝ) ≤ 2 * B * M := by gcongr
  linarith [htan_eq, hinc_le, hI₁, hBM]

/-- Conditional bound on sphere tangencies in all dimensions `n ≥ 2`: for every `ε > 0`, there
exist `D ≥ 1` and `C > 0` such that any finite collection `𝒞` of positive-radius
`(B, D)`-non-degenerate spheres in `ℝⁿ` with `0 < B ≤ 𝒞.card` has at most
`C * B ^ (1 / n - ε) * 𝒞.card ^ (2 - 1 / n + ε)` ordered tangent pairs. -/
theorem sphere_tangencies_bound_ge_two {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 ≤ D ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) (B : ℝ),
        (∀ σ ∈ 𝒞, 0 < σ.radius) →
        0 < B → B ≤ (𝒞.card : ℝ) →
        IsNonDegenerate 𝒞 B (D : ℝ) →
        ((tangentPairs 𝒞).card : ℝ) ≤
          C * B ^ ((1 : ℝ) / (n : ℝ) - ε) *
            (𝒞.card : ℝ) ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) := by
  let C₃ : ℝ := (2 : ℝ) ^ n * guthConst n
  let C₄ : ℝ := 2 * ((3 : ℝ) / 2) ^ (2 * n - 1)
  have hC₃ : 1 ≤ C₃ := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.one_le_pow n 2 (by omega)
    exact one_le_mul_of_one_le_of_one_le h2 (one_le_guthConst n)
  have hC₄ : 1 ≤ C₄ := by
    have hpow : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ (2 * n - 1) := one_le_pow₀ (by norm_num)
    dsimp only [C₄]; linarith
  obtain ⟨D, hD2, hDeven, K, hK_pos, -, -, -, -, hbound⟩ :=
    exists_even_degree_and_const_of_recurrence hn hε hC₃ hC₄
  refine ⟨D, by omega, K, hK_pos, fun 𝒞 B hpos hB_pos hBN hnd ↦ ?_⟩
  by_cases hB1 : 1 ≤ B
  · have htriv : ∀ M : ℝ, 0 ≤ M → 0 ≤ Theta n (D : ℝ) B M ∧ Theta n (D : ℝ) B M ≤ M ^ 2 :=
      fun M hM ↦ theta_nonneg_and_le_sq n (D : ℝ) B hM
    have hrec : ∀ M : ℝ, 0 ≤ M →
        Theta n (D : ℝ) B M ≤
          (C₄ * (D : ℝ) ^ (2 * n - 1)) *
            Theta n (D : ℝ) B (C₃ * (D : ℝ) ^ (-(n : ℤ)) * M) + 2 * B * M + (D : ℝ) ^ 2 :=
      fun M hM ↦ theta_recurrence_step hn hD2 hDeven (by linarith) hM
    exact (card_tangentPairs_le_theta hpos hnd le_rfl).trans
      (hbound B (𝒞.card : ℝ) hB1 hBN (Theta n (D : ℝ) B) htriv hrec)
  · push Not at hB1
    have hem := tangentPairs_eq_empty_of_isNonDegenerate_lt_one hn
      (by exact_mod_cast (by omega : 1 ≤ D)) hB_pos hB1 hpos hnd
    rw [hem, Finset.card_empty, Nat.cast_zero]
    exact zero_le_asymptotic_rhs n ε hB_pos hBN hK_pos

/-- Conditional bound on sphere tangencies in dimensions `n ≥ 3` (`Theorem 1`): for every `ε > 0`,
there exist `D ≥ 1` and `C > 0` such that any finite collection `𝒞` of `N` positive-radius
`(B, D)`-non-degenerate spheres in `ℝⁿ` with `0 < B ≤ N` has at most
`C * B ^ (1 / n - ε) * N ^ (2 - 1 / n + ε)` ordered tangent pairs. -/
theorem main_theorem {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 ≤ D ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) (B : ℝ),
        (∀ σ ∈ 𝒞, 0 < σ.radius) →
        0 < B → B ≤ (𝒞.card : ℝ) →
        IsNonDegenerate 𝒞 B (D : ℝ) →
        ((tangentPairs 𝒞).card : ℝ) ≤
          C * B ^ ((1 : ℝ) / (n : ℝ) - ε) *
            (𝒞.card : ℝ) ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) :=
  sphere_tangencies_bound_ge_two (by omega) hε

/-- **Planar circle-tangency bound (`Remark 1`)**: there exists a universal constant `C > 0`
such that any finite collection `𝒞` of positive-radius circles in `ℝ²` with no three mutually
tangent at a common point has at most `C * 𝒞.card ^ (3 / 2)` ordered tangent pairs. -/
theorem circle_tangencies_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin 2)))),
        (∀ σ ∈ 𝒞, 0 < σ.radius) →
        NoThreeMutuallyTangent 𝒞 →
        ((tangentPairs 𝒞).card : ℝ) ≤ C * (𝒞.card : ℝ) ^ ((3 : ℝ) / 2) := by
  have hg_nn : 0 ≤ guthConst 2 := (zero_lt_one.trans_le (one_le_guthConst 2)).le
  refine ⟨432 * (guthConst 2) ^ 2 + 80, by positivity, fun 𝒞 hpos hnt ↦ ?_⟩
  by_cases hcard0 : 𝒞.card = 0
  · have hem : tangentPairs 𝒞 = ∅ := by
      rw [Finset.card_eq_zero.mp hcard0]; ext p; simp [mem_tangentPairs_iff]
    rw [hem, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · obtain ⟨𝒞', hpos', hcard', htan_eq, hnd_map, heq'⟩ :=
      exists_rotated_liftedIncidencePairs (by omega : 2 ≤ 2) 𝒞 hpos
    have hnt' : NoThreeMutuallyTangent 𝒞' :=
      (isNonDegenerate_iff.mp
        (hnd_map (isNonDegenerate_of_noThreeMutuallyTangent_fin2 hpos hnt le_rfl))).1
    let N : ℝ := (𝒞'.card : ℝ)
    have hcard1 : 1 ≤ 𝒞'.card := hcard' ▸ Nat.pos_of_ne_zero hcard0
    have hN1 : (1 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hcard1
    have hN_pos : 0 < N := zero_lt_one.trans_le hN1
    let m : ℕ := max 1 (Nat.ceil (Real.sqrt N))
    let D : ℕ := 2 * m
    have hm1 : 1 ≤ m := le_max_left 1 _
    have hD : 2 ≤ D := by omega
    have hDeven : Even D := even_two_mul m
    have hD_eq : (D : ℝ) = 2 * (m : ℝ) := by dsimp [D]; push_cast; ring
    obtain ⟨P, hP_ne, hP_deg, hI₁⟩ :=
      exists_partitioning_poly_I1_trivial_bound (n := 2) (by omega) hD hDeven hpos' heq'
    have h2P_deg : 2 * P.totalDegree ≤ D := by omega
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hN1
    have hN_le_msq : N ≤ (m : ℝ) ^ 2 := by
      have hsm : Real.sqrt N ≤ (m : ℝ) :=
        (Nat.le_ceil (Real.sqrt N)).trans (Nat.cast_le.mpr (le_max_right 1 _))
      exact (Real.sq_sqrt hN_pos.le).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg N) hsm 2)
    have hI₁_le :
        ((liftedIncidencePairs (by omega) 𝒞' \
            liftedIncidencePairsOnZeroLocus (by omega) 𝒞' P).card : ℝ) ≤
          54 * (guthConst 2) ^ 2 * (m : ℝ) ^ 3 := by
      have hfrac_le : guthConst 2 * 2 ^ 2 * N / (D : ℝ) ^ 2 ≤ guthConst 2 := by
        rw [hD_eq, div_le_iff₀ (by positivity)]
        calc guthConst 2 * 2 ^ 2 * N = guthConst 2 * (4 * N) := by ring
          _ ≤ guthConst 2 * (4 * (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith [hN_le_msq]) hg_nn
          _ = guthConst 2 * (2 * (m : ℝ)) ^ 2 := by ring
      have hsq_le : (guthConst 2 * 2 ^ 2 * N / (D : ℝ) ^ 2) ^ 2 ≤ (guthConst 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hfrac_le 2
      have hpre : (2 * 3 ^ (2 * 2 - 1) : ℝ) * ((D / 2 : ℕ) : ℝ) ^ (2 * 2 - 1) =
          54 * (m : ℝ) ^ 3 := by rw [show D / 2 = m by omega]; norm_num
      calc ((liftedIncidencePairs (by omega) 𝒞' \
              liftedIncidencePairsOnZeroLocus (by omega) 𝒞' P).card : ℝ)
          ≤ (2 * 3 ^ (2 * 2 - 1) : ℝ) * ((D / 2 : ℕ) : ℝ) ^ (2 * 2 - 1) *
              (guthConst 2 * 2 ^ 2 * N / (D : ℝ) ^ 2) ^ 2 := hI₁
        _ ≤ (54 * (m : ℝ) ^ 3) * (guthConst 2) ^ 2 := by rw [hpre]; gcongr
        _ = 54 * (guthConst 2) ^ 2 * (m : ℝ) ^ 3 := by ring
    have hnd' : IsNonDegenerate 𝒞' (4 * (D : ℝ)) (D : ℝ) :=
      isNonDegenerate_of_noThreeMutuallyTangent_fin2 hpos' hnt' (by positivity : 0 ≤ (D : ℝ))
    have hinc_le := card_liftedIncidencePairs_le_I1_add (by omega : 2 ≤ 2) (by omega : 1 ≤ D)
      (by positivity : (0 : ℝ) ≤ 4 * (D : ℝ)) hpos' hnd' hP_ne h2P_deg
    have hceil1 : 1 ≤ Nat.ceil (Real.sqrt N) := by
      exact_mod_cast hsqrt1.trans (Nat.le_ceil (Real.sqrt N))
    have hm_lt : (m : ℝ) < Real.sqrt N + 1 := by
      dsimp only [m]; rw [max_eq_right hceil1]; exact Nat.ceil_lt_add_one (Real.sqrt_nonneg N)
    have hm_le : (m : ℝ) ≤ 2 * Real.sqrt N := by linarith
    have hsqrt_mul_N : Real.sqrt N * N = Real.sqrt N ^ 3 := by
      calc Real.sqrt N * N = Real.sqrt N * Real.sqrt N ^ 2 := by rw [Real.sq_sqrt hN_pos.le]
        _ = Real.sqrt N ^ 3 := by ring
    have hm3 : (m : ℝ) ^ 3 ≤ 8 * Real.sqrt N ^ 3 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 3).trans_eq (by ring)
    have hmN : (m : ℝ) * N ≤ 2 * Real.sqrt N ^ 3 :=
      (mul_le_mul_of_nonneg_right hm_le hN_pos.le).trans_eq (by rw [mul_assoc, hsqrt_mul_N])
    have hm2 : (m : ℝ) ^ 2 ≤ 4 * Real.sqrt N ^ 3 := by
      have hN_le_cube : N ≤ Real.sqrt N ^ 3 :=
        (one_mul N).symm.trans_le
          ((mul_le_mul_of_nonneg_right hsqrt1 hN_pos.le).trans_eq hsqrt_mul_N)
      calc (m : ℝ) ^ 2 ≤ (2 * Real.sqrt N) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 2
        _ = 4 * N := by rw [mul_pow, Real.sq_sqrt hN_pos.le]; norm_num
        _ ≤ 4 * Real.sqrt N ^ 3 := by gcongr
    have hsqrt3_eq : Real.sqrt N ^ 3 = (𝒞.card : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (N ^ ((1 : ℝ) / 2)) 3,
        ← Real.rpow_mul hN_pos.le, show N = (𝒞.card : ℝ) by simp [N, hcard']]
      norm_num
    have hterm1 : 54 * (guthConst 2) ^ 2 * (m : ℝ) ^ 3 ≤
        432 * (guthConst 2) ^ 2 * Real.sqrt N ^ 3 :=
      (mul_le_mul_of_nonneg_left hm3 (by positivity)).trans_eq (by ring)
    have hI₃₄_m : 2 * (4 * (D : ℝ)) * N + (D : ℝ) ^ 2 = 16 * (m : ℝ) * N + 4 * (m : ℝ) ^ 2 := by
      rw [hD_eq]; ring
    have hsqrt3_nn : 0 ≤ Real.sqrt N ^ 3 := pow_nonneg (Real.sqrt_nonneg N) 3
    rw [htan_eq, ← hsqrt3_eq]
    linarith [hinc_le, hI₁_le, hI₃₄_m, hterm1, hmN, hm2, hsqrt3_nn]

end MainTheoremProof

/-! ### Non-degenerate intended-domain witnesses in `ℝ³` and `ℝ²` -/

section NonVacuityWitness

private lemma mem_unit_sphere_toLp {n : ℕ} {x c : Fin n → ℝ}
    (h : ∑ i : Fin n, (x i - c i) ^ 2 = 1) :
    WithLp.toLp 2 x ∈ (⟨WithLp.toLp 2 c, 1⟩ : Sphere (EuclideanSpace ℝ (Fin n))) := by
  rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg zero_le_one, EuclideanSpace.dist_sq_eq]
  simpa [Real.dist_eq, sq_abs, one_pow] using h

private lemma unitSphereAt_ne_of_coord {n : ℕ} {c₁ c₂ : Fin n → ℝ} (i : Fin n)
    (hne : c₁ i ≠ c₂ i) :
    (⟨WithLp.toLp 2 c₁, 1⟩ : Sphere (EuclideanSpace ℝ (Fin n))) ≠ ⟨WithLp.toLp 2 c₂, 1⟩ :=
  fun h ↦ hne (congrArg (fun σ : Sphere (EuclideanSpace ℝ (Fin n)) ↦ σ.center i) h)

private lemma not_areTangent_unitSphereAt_dist8 {n : ℕ} {c₁ c₂ : Fin n → ℝ}
    (hne : (⟨WithLp.toLp 2 c₁, 1⟩ : Sphere (EuclideanSpace ℝ (Fin n))) ≠ ⟨WithLp.toLp 2 c₂, 1⟩)
    (hdist : dist (WithLp.toLp 2 c₁) (WithLp.toLp 2 c₂) ^ 2 = 8) :
    ¬ AreTangent (⟨WithLp.toLp 2 c₁, 1⟩ : Sphere (EuclideanSpace ℝ (Fin n)))
      ⟨WithLp.toLp 2 c₂, 1⟩ := by
  rw [areTangent_iff_dist_center hne one_pos one_pos]
  rintro (hd | hd) <;> (have hsq := congrArg (· ^ 2) hd; rw [hdist] at hsq; norm_num at hsq)

private lemma areTangentAt_unitSphere_origin {n : ℕ} {c x : Fin n → ℝ}
    (hx₀ : ∑ i : Fin n, x i ^ 2 = 1) (hxc : ∑ i : Fin n, (x i - c i) ^ 2 = 1)
    (hdir : ∀ i : Fin n, x i - c i = -x i) :
    AreTangentAt ⟨WithLp.toLp 2 0, 1⟩ ⟨WithLp.toLp 2 c, 1⟩ (WithLp.toLp 2 x) := by
  rw [areTangentAt_iff]
  refine ⟨mem_unit_sphere_toLp (by simpa using hx₀), mem_unit_sphere_toLp hxc, -1, by norm_num, ?_⟩
  ext i; simp [hdir i]

private lemma three_spheres_properties {n : ℕ}
    [DecidableEq (Sphere (EuclideanSpace ℝ (Fin n)))]
    {σ₀ σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))}
    (hr₀ : 0 < σ₀.radius) (hr₁ : 0 < σ₁.radius) (hr₂ : 0 < σ₂.radius)
    (h01 : σ₀ ≠ σ₁) (h02 : σ₀ ≠ σ₂) (h12 : σ₁ ≠ σ₂)
    {p₁ p₂ : EuclideanSpace ℝ (Fin n)}
    (ht01 : AreTangentAt σ₀ σ₁ p₁) (ht02 : AreTangentAt σ₀ σ₂ p₂)
    (hnot12 : ¬ AreTangent σ₁ σ₂) :
    ({σ₀, σ₁, σ₂} : Finset (Sphere (EuclideanSpace ℝ (Fin n)))).card = 3 ∧
      (∀ σ ∈ ({σ₀, σ₁, σ₂} : Finset (Sphere (EuclideanSpace ℝ (Fin n)))), 0 < σ.radius) ∧
      (tangentPairs ({σ₀, σ₁, σ₂} : Finset (Sphere (EuclideanSpace ℝ (Fin n))))).card = 4 ∧
      NoThreeMutuallyTangent ({σ₀, σ₁, σ₂} : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) ∧
      ∀ σ ∈ ({σ₀, σ₁, σ₂} : Finset (Sphere (EuclideanSpace ℝ (Fin n)))),
        ∀ x, (∃ σ' ∈ ({σ₀, σ₁, σ₂} : Finset (Sphere (EuclideanSpace ℝ (Fin n)))),
          σ' ≠ σ ∧ AreTangentAt σ σ' x) → x = p₁ ∨ x = p₂ := by
  let 𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))) := {σ₀, σ₁, σ₂}
  have hmem : ∀ σ, σ ∈ 𝒞 ↔ σ = σ₀ ∨ σ = σ₁ ∨ σ = σ₂ := fun σ ↦ by simp [𝒞]
  have hcard : 𝒞.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr h12
    · simp [h01, h02]
  have hpos : ∀ σ ∈ 𝒞, 0 < σ.radius := fun σ hσ ↦ by
    rcases (hmem σ).mp hσ with rfl | rfl | rfl <;> assumption
  have htan_eq : tangentPairs 𝒞 = {(σ₀, σ₁), (σ₁, σ₀), (σ₀, σ₂), (σ₂, σ₀)} := by
    ext ⟨τ₁, τ₂⟩
    rw [mem_tangentPairs_iff]
    simp only [hmem, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h₁, h₂, htan⟩
      rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
      · exact ((areTangent_iff.mp htan).1 rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact ((areTangent_iff.mp htan).1 rfl).elim
      · exact (hnot12 htan).elim
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact (hnot12 htan.symm).elim
      · exact ((areTangent_iff.mp htan).1 rfl).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl), areTangent_iff.mpr ⟨h01, _, ht01⟩⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl, areTangent_iff.mpr ⟨h01.symm, _, ht01.symm⟩⟩
      · exact ⟨Or.inl rfl, Or.inr (Or.inr rfl), areTangent_iff.mpr ⟨h02, _, ht02⟩⟩
      · exact ⟨Or.inr (Or.inr rfl), Or.inl rfl, areTangent_iff.mpr ⟨h02.symm, _, ht02.symm⟩⟩
  have htan_card : (tangentPairs 𝒞).card = 4 := by
    rw [htan_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Prod.ext_iff, h02]
    · simp [Prod.ext_iff, h02, h12]
    · simp [Prod.ext_iff, h01, h02, h12]
  have hnt : NoThreeMutuallyTangent 𝒞 := by
    rw [noThreeMutuallyTangent_iff]
    intro τ₁ h₁ τ₂ h₂ τ₃ h₃ x h₁₂ h₁₃ h₂₃ ⟨ht₁₂, ht₁₃, ht₂₃⟩
    rw [hmem] at h₁ h₂ h₃
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
      rcases h₃ with rfl | rfl | rfl
    all_goals first
      | exact h₁₂ rfl | exact h₁₃ rfl | exact h₂₃ rfl
      | exact hnot12 (areTangent_iff.mpr ⟨h12, x, ht₂₃⟩)
      | exact hnot12 (areTangent_iff.mpr ⟨h12, x, ht₂₃.symm⟩)
      | exact hnot12 (areTangent_iff.mpr ⟨h12, x, ht₁₃⟩)
      | exact hnot12 (areTangent_iff.mpr ⟨h12, x, ht₁₃.symm⟩)
      | exact hnot12 (areTangent_iff.mpr ⟨h12, x, ht₁₂⟩)
      | exact hnot12 (areTangent_iff.mpr ⟨h12, x, ht₁₂.symm⟩)
  have hpts : ∀ σ ∈ 𝒞, ∀ x, (∃ σ' ∈ 𝒞, σ' ≠ σ ∧ AreTangentAt σ σ' x) → x = p₁ ∨ x = p₂ := by
    intro σ hσ x ⟨σ', hσ', hne, htan⟩
    rcases (hmem σ).mp hσ with rfl | rfl | rfl <;> rcases (hmem σ').mp hσ' with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact Or.inl (ht01.eq_of_mem_inter h01 hr₀ hr₁
        (areTangentAt_iff.mp htan).1 (areTangentAt_iff.mp htan).2.1)
    · exact Or.inr (ht02.eq_of_mem_inter h02 hr₀ hr₂
        (areTangentAt_iff.mp htan).1 (areTangentAt_iff.mp htan).2.1)
    · exact Or.inl (ht01.symm.eq_of_mem_inter h01.symm hr₁ hr₀
        (areTangentAt_iff.mp htan).1 (areTangentAt_iff.mp htan).2.1)
    · exact (hne rfl).elim
    · exact (hnot12 (areTangent_iff.mpr ⟨hne.symm, x, htan⟩)).elim
    · exact Or.inr (ht02.symm.eq_of_mem_inter h02.symm hr₂ hr₀
        (areTangentAt_iff.mp htan).1 (areTangentAt_iff.mp htan).2.1)
    · exact (hnot12 (areTangent_iff.mpr ⟨hne, x, htan.symm⟩)).elim
    · exact (hne rfl).elim
  exact ⟨hcard, hpos, htan_card, hnt, hpts⟩

/-- Unit sphere in `ℝ³` centered at `(0, 0, 0)`. -/
def witnessSphere0 : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![0, 0, 0], 1⟩

/-- Definitional formula for `Papers.arxiv_2301_06414.witnessSphere0`. -/
theorem witnessSphere0_def : witnessSphere0 = ⟨WithLp.toLp 2 ![0, 0, 0], 1⟩ := by
  unfold witnessSphere0; rfl

/-- Unit sphere in `ℝ³` centered at `(2, 0, 0)`. -/
def witnessSphereX2 : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![2, 0, 0], 1⟩

/-- Definitional formula for `Papers.arxiv_2301_06414.witnessSphereX2`. -/
theorem witnessSphereX2_def : witnessSphereX2 = ⟨WithLp.toLp 2 ![2, 0, 0], 1⟩ := by
  unfold witnessSphereX2; rfl

/-- Unit sphere in `ℝ³` centered at `(0, 2, 0)`. -/
def witnessSphereY2 : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![0, 2, 0], 1⟩

/-- Definitional formula for `Papers.arxiv_2301_06414.witnessSphereY2`. -/
theorem witnessSphereY2_def : witnessSphereY2 = ⟨WithLp.toLp 2 ![0, 2, 0], 1⟩ := by
  unfold witnessSphereY2; rfl

private lemma witnessSphere0_ne_X2 : witnessSphere0 ≠ witnessSphereX2 := by
  rw [witnessSphere0_def, witnessSphereX2_def]; exact unitSphereAt_ne_of_coord 0 (by norm_num)

private lemma witnessSphere0_ne_Y2 : witnessSphere0 ≠ witnessSphereY2 := by
  rw [witnessSphere0_def, witnessSphereY2_def]; exact unitSphereAt_ne_of_coord 1 (by norm_num)

private lemma witnessSphereX2_ne_Y2 : witnessSphereX2 ≠ witnessSphereY2 := by
  rw [witnessSphereX2_def, witnessSphereY2_def]; exact unitSphereAt_ne_of_coord 0 (by norm_num)

private lemma areTangentAt_witness_0_X2 :
    AreTangentAt witnessSphere0 witnessSphereX2 (WithLp.toLp 2 ![1, 0, 0]) := by
  rw [witnessSphere0_def, witnessSphereX2_def, show (WithLp.toLp 2 (![0, 0, 0] : Fin 3 → ℝ)) =
    WithLp.toLp 2 0 from congrArg (WithLp.toLp 2) (by ext i; fin_cases i <;> rfl)]
  exact areTangentAt_unitSphere_origin (by rw [Fin.sum_univ_three]; norm_num)
    (by rw [Fin.sum_univ_three]; norm_num) (fun i ↦ by fin_cases i <;> norm_num)

private lemma areTangentAt_witness_0_Y2 :
    AreTangentAt witnessSphere0 witnessSphereY2 (WithLp.toLp 2 ![0, 1, 0]) := by
  rw [witnessSphere0_def, witnessSphereY2_def, show (WithLp.toLp 2 (![0, 0, 0] : Fin 3 → ℝ)) =
    WithLp.toLp 2 0 from congrArg (WithLp.toLp 2) (by ext i; fin_cases i <;> rfl)]
  exact areTangentAt_unitSphere_origin (by rw [Fin.sum_univ_three]; norm_num)
    (by rw [Fin.sum_univ_three]; norm_num) (fun i ↦ by fin_cases i <;> norm_num)

private lemma not_areTangent_witness_X2_Y2 : ¬ AreTangent witnessSphereX2 witnessSphereY2 := by
  have hne := witnessSphereX2_ne_Y2
  rw [witnessSphereX2_def, witnessSphereY2_def] at hne ⊢
  exact not_areTangent_unitSphereAt_dist8 hne
    (by rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]; norm_num)

/-- Explicit non-degenerate witness collection of three distinct unit spheres in `ℝ³`:
`σ₀ = ⟨(0, 0, 0), 1⟩`, `σ₁ = ⟨(2, 0, 0), 1⟩`, and `σ₂ = ⟨(0, 2, 0), 1⟩`. -/
noncomputable def threeSpheresWitnessFin3 : Finset (Sphere (EuclideanSpace ℝ (Fin 3))) :=
  let _ := Classical.propDecidable; {witnessSphere0, witnessSphereX2, witnessSphereY2}

/-- Definitional formula for `Papers.arxiv_2301_06414.threeSpheresWitnessFin3`. -/
theorem threeSpheresWitnessFin3_def :
    threeSpheresWitnessFin3 =
      let _ := Classical.propDecidable; {witnessSphere0, witnessSphereX2, witnessSphereY2} := by
  unfold threeSpheresWitnessFin3; rfl

/-- **Joint satisfiability witness for `main_theorem`**: `threeSpheresWitnessFin3` has `3`
positive-radius spheres, `4` ordered tangent pairs, and is `(2, D)`-non-degenerate for every `D`,
so `main_theorem` applies directly at `n = 3` and `B = 2 ≤ 3` for every `ε > 0`. -/
theorem nonvacuity_main_theorem_three_spheres_fin3 {ε : ℝ} (hε : 0 < ε) :
    threeSpheresWitnessFin3.card = 3 ∧
      (∀ σ ∈ threeSpheresWitnessFin3, 0 < σ.radius) ∧
      (tangentPairs threeSpheresWitnessFin3).card = 4 ∧
      (∀ D : ℝ, IsNonDegenerate threeSpheresWitnessFin3 2 D) ∧
      ∃ D : ℕ, 1 ≤ D ∧ ∃ C : ℝ, 0 < C ∧
        ((tangentPairs threeSpheresWitnessFin3).card : ℝ) ≤
          C * (2 : ℝ) ^ ((1 : ℝ) / 3 - ε) *
            (threeSpheresWitnessFin3.card : ℝ) ^ ((2 : ℝ) - (1 : ℝ) / 3 + ε) := by
  let _ := Classical.propDecidable
  have hprops := three_spheres_properties
    one_pos one_pos one_pos witnessSphere0_ne_X2 witnessSphere0_ne_Y2 witnessSphereX2_ne_Y2
    areTangentAt_witness_0_X2 areTangentAt_witness_0_Y2 not_areTangent_witness_X2_Y2
  dsimp only at hprops
  rw [← threeSpheresWitnessFin3_def] at hprops
  rcases hprops with ⟨hcard, hpos, htan_card, hnt, hpts⟩
  have hnd : ∀ D : ℝ, IsNonDegenerate threeSpheresWitnessFin3 2 D := fun D ↦ by
    rw [isNonDegenerate_iff]
    refine ⟨hnt, fun σ hσ Γ _ ↦ ?_⟩
    have hsub : {x ∈ Γ | ∃ σ' ∈ threeSpheresWitnessFin3, σ' ≠ σ ∧ AreTangentAt σ σ' x} ⊆
        ({WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0]} :
          Set (EuclideanSpace ℝ (Fin 3))) := fun x ⟨_, hx⟩ ↦ hpts σ hσ x hx
    exact_mod_cast (Set.ncard_le_ncard hsub ((Set.finite_singleton _).insert _)).trans
      ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
  obtain ⟨D, hD, C, hC, hbound⟩ := main_theorem (n := 3) (le_rfl : 3 ≤ 3) hε
  refine ⟨hcard, hpos, htan_card, hnd, D, hD, C, hC, ?_⟩
  have h := hbound threeSpheresWitnessFin3 2 hpos (by norm_num) (by rw [hcard]; norm_num) (hnd D)
  simpa using h

/-- Unit circle in `ℝ²` centered at `(0, 0)`. -/
def witnessCircle0 : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![0, 0], 1⟩

/-- Definitional formula for `Papers.arxiv_2301_06414.witnessCircle0`. -/
theorem witnessCircle0_def : witnessCircle0 = ⟨WithLp.toLp 2 ![0, 0], 1⟩ := by
  unfold witnessCircle0; rfl

/-- Unit circle in `ℝ²` centered at `(2, 0)`. -/
def witnessCircleX2 : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![2, 0], 1⟩

/-- Definitional formula for `Papers.arxiv_2301_06414.witnessCircleX2`. -/
theorem witnessCircleX2_def : witnessCircleX2 = ⟨WithLp.toLp 2 ![2, 0], 1⟩ := by
  unfold witnessCircleX2; rfl

/-- Unit circle in `ℝ²` centered at `(0, 2)`. -/
def witnessCircleY2 : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![0, 2], 1⟩

/-- Definitional formula for `Papers.arxiv_2301_06414.witnessCircleY2`. -/
theorem witnessCircleY2_def : witnessCircleY2 = ⟨WithLp.toLp 2 ![0, 2], 1⟩ := by
  unfold witnessCircleY2; rfl

private lemma witnessCircle0_ne_X2 : witnessCircle0 ≠ witnessCircleX2 := by
  rw [witnessCircle0_def, witnessCircleX2_def]; exact unitSphereAt_ne_of_coord 0 (by norm_num)

private lemma witnessCircle0_ne_Y2 : witnessCircle0 ≠ witnessCircleY2 := by
  rw [witnessCircle0_def, witnessCircleY2_def]; exact unitSphereAt_ne_of_coord 1 (by norm_num)

private lemma witnessCircleX2_ne_Y2 : witnessCircleX2 ≠ witnessCircleY2 := by
  rw [witnessCircleX2_def, witnessCircleY2_def]; exact unitSphereAt_ne_of_coord 0 (by norm_num)

private lemma areTangentAt_witnessCircle_0_X2 :
    AreTangentAt witnessCircle0 witnessCircleX2 (WithLp.toLp 2 ![1, 0]) := by
  rw [witnessCircle0_def, witnessCircleX2_def, show (WithLp.toLp 2 (![0, 0] : Fin 2 → ℝ)) =
    WithLp.toLp 2 0 from congrArg (WithLp.toLp 2) (by ext i; fin_cases i <;> rfl)]
  exact areTangentAt_unitSphere_origin (by rw [Fin.sum_univ_two]; norm_num)
    (by rw [Fin.sum_univ_two]; norm_num) (fun i ↦ by fin_cases i <;> norm_num)

private lemma areTangentAt_witnessCircle_0_Y2 :
    AreTangentAt witnessCircle0 witnessCircleY2 (WithLp.toLp 2 ![0, 1]) := by
  rw [witnessCircle0_def, witnessCircleY2_def, show (WithLp.toLp 2 (![0, 0] : Fin 2 → ℝ)) =
    WithLp.toLp 2 0 from congrArg (WithLp.toLp 2) (by ext i; fin_cases i <;> rfl)]
  exact areTangentAt_unitSphere_origin (by rw [Fin.sum_univ_two]; norm_num)
    (by rw [Fin.sum_univ_two]; norm_num) (fun i ↦ by fin_cases i <;> norm_num)

private lemma not_areTangent_witnessCircle_X2_Y2 :
    ¬ AreTangent witnessCircleX2 witnessCircleY2 := by
  have hne := witnessCircleX2_ne_Y2
  rw [witnessCircleX2_def, witnessCircleY2_def] at hne ⊢
  exact not_areTangent_unitSphereAt_dist8 hne
    (by rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; norm_num)

/-- Explicit non-degenerate witness collection of three distinct unit circles in `ℝ²`:
`σ₀ = ⟨(0, 0), 1⟩`, `σ₁ = ⟨(2, 0), 1⟩`, and `σ₂ = ⟨(0, 2), 1⟩`. -/
noncomputable def threeCirclesWitnessFin2 : Finset (Sphere (EuclideanSpace ℝ (Fin 2))) :=
  let _ := Classical.propDecidable; {witnessCircle0, witnessCircleX2, witnessCircleY2}

/-- Definitional formula for `Papers.arxiv_2301_06414.threeCirclesWitnessFin2`. -/
theorem threeCirclesWitnessFin2_def :
    threeCirclesWitnessFin2 =
      let _ := Classical.propDecidable; {witnessCircle0, witnessCircleX2, witnessCircleY2} := by
  unfold threeCirclesWitnessFin2; rfl

/-- **Joint satisfiability witness for `circle_tangencies_bound`**: `threeCirclesWitnessFin2` has
`3` positive-radius circles, `4` ordered tangent pairs, and no three mutually tangent circles at
a common point, so `circle_tangencies_bound` applies directly at `n = 2`. -/
theorem nonvacuity_circle_tangencies_fin2 :
    threeCirclesWitnessFin2.card = 3 ∧
      (∀ σ ∈ threeCirclesWitnessFin2, 0 < σ.radius) ∧
      (tangentPairs threeCirclesWitnessFin2).card = 4 ∧
      NoThreeMutuallyTangent threeCirclesWitnessFin2 ∧
      ∃ C : ℝ, 0 < C ∧
        ((tangentPairs threeCirclesWitnessFin2).card : ℝ) ≤
          C * (threeCirclesWitnessFin2.card : ℝ) ^ ((3 : ℝ) / 2) := by
  let _ := Classical.propDecidable
  have hprops := three_spheres_properties
    one_pos one_pos one_pos witnessCircle0_ne_X2 witnessCircle0_ne_Y2 witnessCircleX2_ne_Y2
    areTangentAt_witnessCircle_0_X2 areTangentAt_witnessCircle_0_Y2
    not_areTangent_witnessCircle_X2_Y2
  dsimp only at hprops
  rw [← threeCirclesWitnessFin2_def] at hprops
  rcases hprops with ⟨hcard, hpos, htan_card, hnt, -⟩
  obtain ⟨C, hC, hbound⟩ := circle_tangencies_bound
  exact ⟨hcard, hpos, htan_card, hnt, C, hC, hbound threeCirclesWitnessFin2 hpos hnt⟩

end NonVacuityWitness

end Papers.arxiv_2301_06414
