module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Numair Sani, Atalanti A. Mastakouri,
   "Tightening Bounds on Probabilities of Causation By Merging Datasets", arXiv:2310.08406 (v1),
   https://arxiv.org/abs/2310.08406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08406.MaxOperatorDelta
public import Papers.arxiv_2310_08406.MaxOperatorGamma
public import Papers.arxiv_2310_08406.ScmRealization

/-!
# Theorems 1--3, Minimax Envelope, Sharpness, and Upper-Bound Tightening

This module combines the constructive minimax solutions for $\Delta$ and $\Gamma$ with the SCM
realization theorem to prove Equations (4)--(5) (`eq:max-baby-form`, `eq:max-adult-form`), Equation
(6) (`eq:minimax-dawid-bound`), Theorems 1, 2, and 3 (`thm:binary-case`, `thm:y-multivalued`,
`thm:multivalued-Y-delta`) including exact SCM attainment witnesses, and the Section 4.1
Tian--Pearl containment and exact tightening iff characterization for `arXiv:2310.08406v1`.

## Main declarations

- `minimax_collider_envelope` (`eq:max-baby-form`, `eq:max-adult-form`, `eq:minimax-dawid-bound`)
- `thm3_multivalued_Y_delta_bounds`, `thm3_multivalued_Y_delta_sharp` (`thm:multivalued-Y-delta`)
- `thm2_y_multivalued_bounds`, `thm2_y_multivalued_sharp` (`thm:y-multivalued`)
- `thm1_binary_case_bounds`, `thm1_binary_case_bounds_expanded`, `thm1_binary_case_sharp`
  (`thm:binary-case`)
- `multivalued_upper_le_tianPearl`, `multivalued_upper_lt_tianPearl_iff`,
  `mergedCollider_upper_lt_tianPearl_iff`, `exists_extreme_and_not_all_of_upper_lt_tianPearl`

## Source correspondence

- `sections/probabilities-of-causation.tex`: Equations (4)--(5) (`eq:max-baby-form`,
  `eq:max-adult-form`).
- `sections/borrowing-information.tex`: Equation (6) (`eq:minimax-dawid-bound`), Theorems 1--3
  (`thm:binary-case`, `thm:y-multivalued`, `thm:multivalued-Y-delta`), and Section 4.1 tightening
  comparison against Tian--Pearl bounds (`eq:pearls-bounds`).

## Formalization Notes

- In `sections/borrowing-information.tex` (L130, Theorem 3), the display for $\Theta_i$ writes
  $p^\prime_{1i}$ as a typographical slip for $p^E_{1i}$.
- In `sections/borrowing-information.tex` (L84), the prose states strict tightening holds whenever
  either $p^E_{10}$ or $p^E_{11}$ lies outside $[\min(1 - p_x, p_x), \max(1 - p_x, p_x)]$; as
  formalized in `mergedCollider_upper_lt_tianPearl_iff` and
  `exists_extreme_and_not_all_of_upper_lt_tianPearl`, strict tightening actually requires at least
  one extreme stratum, not all on the same side, and the active penalized branch to fall strictly
  below the other Tian--Pearl endpoint.
-/

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2310_08406

public section

section MinimaxAndTheorems

private lemma pT_nonneg_le_one {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {𝒰 : Fin 3 → Type*} [∀ v, MeasurableSpace (𝒰 v)]
    (S : ColliderSCM N Ω 𝒰) (b : Bool) : 0 ≤ S.pT b ∧ S.pT b ≤ 1 := by
  rcases S.standing_bounds with ⟨_, hpy, hsum_py, hz⟩
  rw [S.pT_eq_sum b]
  refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hpy i).le (hz b i).1, ?_⟩
  calc ∑ i : Fin (N + 1), S.pY i * S.zCond b i
      ≤ ∑ i : Fin (N + 1), S.pY i * 1 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hz b i).2 (hpy i).le
    _ = 1 := by simp [hsum_py]

private lemma sub_max_eq_min_sub (a b c : ℝ) : a - max b c = min (a - b) (a - c) := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
  · rw [max_eq_left h, min_eq_left (by linarith)]

private lemma exists_mergedCollider_of_isCompatibleCond {N : ℕ} {ΩT ΩE : Type*}
    [MeasurableSpace ΩT] [MeasurableSpace ΩE]
    {𝒰T 𝒰E : Fin 3 → Type*} [∀ v, MeasurableSpace (𝒰T v)] [∀ v, MeasurableSpace (𝒰E v)]
    {T : ColliderSCM N ΩT 𝒰T} {E : ColliderSCM N ΩE 𝒰E} {δX : ℝ}
    (hm : IsMergedCollider T E δX) {z : Bool → Fin (N + 1) → ℝ}
    (hz : IsCompatibleCond N (T.pX + δX) T.pY (T.pT false) (T.pT true) E.pE z)
    (isLower : Bool) :
    ∃ (ΩT' ΩE' : Type) (_ : MeasurableSpace ΩT') (_ : MeasurableSpace ΩE')
      (𝒰T' 𝒰E' : Fin 3 → Type)
      (_ : ∀ v, MeasurableSpace (𝒰T' v)) (_ : ∀ v, MeasurableSpace (𝒰E' v))
      (T' : ColliderSCM N ΩT' 𝒰T') (E' : ColliderSCM N ΩE' 𝒰E'),
      IsMergedCollider T' E' δX ∧
        T'.pX = T.pX ∧ (∀ i, T'.pY i = T.pY i) ∧ (∀ b, T'.pT b = T.pT b) ∧
        E'.pX = E.pX ∧ (∀ i, E'.pE i = E.pE i) ∧
        T'.pns =
          if isLower then deltaOfCond N T.pY z else T.pT true - gammaOfCond N T.pY z := by
  have hm_eq := (isMergedCollider_iff T E δX).mp hm
  rcases T.standing_bounds with ⟨⟨hpxT0, hpxT1⟩, hpy0, hpy1, _⟩
  rcases E.standing_bounds with ⟨⟨hpxE0, hpxE1⟩, _, _, _⟩
  have hz' := hz
  rw [isCompatibleCond_iff] at hz'
  rcases hz' with ⟨hz01, hzF, hzT, hzE⟩
  rcases exists_colliderSCM_realization hpxT0 hpxT1 hpy0 hpy1 hz01 isLower with
    ⟨ΩT', mΩT', 𝒰T', m𝒰T', T', hTpX, hTpY, hTz, hTpns⟩
  rcases exists_colliderSCM_realization hpxE0 hpxE1 hpy0 hpy1 hz01 true with
    ⟨ΩE', mΩE', 𝒰E', m𝒰E', E', hEpX, hEpY, hEz, _⟩
  have hTpT : ∀ b, T'.pT b = T.pT b := fun b ↦ by
    rw [T'.pT_eq_sum b]
    simp_rw [hTpY, hTz]
    cases b
    · exact hzF
    · exact hzT
  have hmerged : IsMergedCollider T' E' δX := by
    rw [isMergedCollider_iff]
    refine ⟨fun i ↦ (hEpY i).trans (hTpY i).symm, ?_, fun b i ↦ ?_⟩
    · rw [hEpX, hTpX]; exact hm_eq.2.1
    · rw [← E'.zCond_eq_Z_joint b i, ← T'.zCond_eq_Z_joint b i, hEz b i, hTz b i]
  have hEpE : ∀ i, E'.pE i = E.pE i := fun i ↦ by
    rw [E'.pE_eq_weighted i, hEpX, hm_eq.2.1, hEz true i, hEz false i]
    exact hzE i
  have hpns : T'.pns =
      if isLower then deltaOfCond N T.pY z else T.pT true - gammaOfCond N T.pY z := by
    cases isLower <;> simp only [Bool.false_eq_true, ↓reduceIte] at hTpns ⊢
    · rw [hTpns, hTpT true]
    · exact hTpns
  exact ⟨ΩT', ΩE', mΩT', mΩE', 𝒰T', 𝒰E', m𝒰T', m𝒰E', T', E', hmerged, hTpX, hTpY, hTpT,
    hEpX, hEpE, hpns⟩

/-- **Equations (4)--(5) and (6) (`eq:max-baby-form`, `eq:max-adult-form`,
`eq:minimax-dawid-bound`)**: minimax envelope equivalence for a merged collider SCM pair over
`IsCompatibleCond`. -/
theorem minimax_collider_envelope {N : ℕ} {ΩT ΩE : Type*}
    [MeasurableSpace ΩT] [MeasurableSpace ΩE]
    {𝒰T 𝒰E : Fin 3 → Type*} [∀ v, MeasurableSpace (𝒰T v)] [∀ v, MeasurableSpace (𝒰E v)]
    {T : ColliderSCM N ΩT 𝒰T} {E : ColliderSCM N ΩE 𝒰E} {δX : ℝ}
    (hm : IsMergedCollider T E δX) :
    let S : Set (Bool → Fin (N + 1) → ℝ) :=
      {z | IsCompatibleCond N (T.pX + δX) T.pY (T.pT false) (T.pT true) E.pE z}
    sInf ((deltaOfCond N T.pY) '' S) ≤ T.pns ∧
      T.pns ≤ sSup ((fun z ↦ T.pT true - gammaOfCond N T.pY z) '' S) ∧
      sSup ((fun z ↦ T.pT true - gammaOfCond N T.pY z) '' S) =
        T.pT true - sInf ((gammaOfCond N T.pY) '' S) ∧
      sInf ((deltaOfCond N T.pY) '' S) = max 0 (T.pT true - T.pT false) ∧
      T.pT true - sInf ((gammaOfCond N T.pY) '' S) =
        min (T.pT true - ∑ i : Fin (N + 1), phiTerm (T.pX + δX) (T.pY i) (E.pE i))
          ((1 - T.pT false) - ∑ i : Fin (N + 1), thetaTerm (T.pX + δX) (T.pY i) (E.pE i)) := by
  intro S
  have hm_eq := (isMergedCollider_iff T E δX).mp hm
  rcases T.standing_bounds with ⟨_, hpy, hsum_py, _⟩
  rcases E.standing_bounds with ⟨⟨hq0, hq1⟩, _, _, _⟩
  rw [hm_eq.2.1] at hq0 hq1
  have hpy_nn : ∀ i, 0 ≤ T.pY i := fun i ↦ (hpy i).le
  have hz₀ : T.zCond ∈ S := isCompatibleCond_of_isMergedCollider hm
  have hΔbdd : BddBelow ((deltaOfCond N T.pY) '' S) :=
    ⟨0, by rintro _ ⟨z, _, rfl⟩; exact deltaOfCond_nonneg hpy_nn z⟩
  have hΓbdd : BddBelow ((gammaOfCond N T.pY) '' S) :=
    ⟨0, by rintro _ ⟨z, _, rfl⟩; exact gammaOfCond_nonneg hpy_nn z⟩
  have hUbdd : BddAbove ((fun z ↦ T.pT true - gammaOfCond N T.pY z) '' S) :=
    ⟨T.pT true, by rintro _ ⟨z, _, rfl⟩; linarith [gammaOfCond_nonneg hpy_nn z]⟩
  have hdb := T.dawid_bounds
  have hle1 : sInf ((deltaOfCond N T.pY) '' S) ≤ T.pns :=
    (csInf_le hΔbdd ⟨T.zCond, hz₀, rfl⟩).trans hdb.1
  have hle2 : T.pns ≤ sSup ((fun z ↦ T.pT true - gammaOfCond N T.pY z) '' S) :=
    hdb.2.trans (le_csSup hUbdd ⟨T.zCond, hz₀, rfl⟩)
  have hsup_eq : sSup ((fun z ↦ T.pT true - gammaOfCond N T.pY z) '' S) =
      T.pT true - sInf ((gammaOfCond N T.pY) '' S) := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.Nonempty.image _ ⟨T.zCond, hz₀⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      linarith [csInf_le hΓbdd ⟨z, hz, rfl⟩]
    · have hge : T.pT true - sSup ((fun z ↦ T.pT true - gammaOfCond N T.pY z) '' S) ≤
          sInf ((gammaOfCond N T.pY) '' S) := by
        refine le_csInf (Set.Nonempty.image _ ⟨T.zCond, hz₀⟩) ?_
        rintro _ ⟨z, hz, rfl⟩
        linarith [le_csSup hUbdd ⟨z, hz, rfl⟩]
      linarith
  have hΔeq : sInf ((deltaOfCond N T.pY) '' S) = max 0 (T.pT true - T.pT false) := by
    refine le_antisymm ?_ ?_
    · rcases exists_isCompatibleCond_deltaOfCond_eq hq0 hq1 hpy hz₀ with ⟨z_lo, hz_lo, hdel⟩
      exact (csInf_le hΔbdd ⟨z_lo, hz_lo, rfl⟩).trans hdel.le
    · refine le_csInf (Set.Nonempty.image _ ⟨T.zCond, hz₀⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact max_sub_le_deltaOfCond hpy_nn hz
  have hΓeq : sInf ((gammaOfCond N T.pY) '' S) =
      max (∑ i : Fin (N + 1), phiTerm (T.pX + δX) (T.pY i) (E.pE i))
        (T.pT true + T.pT false - 1 +
          ∑ i : Fin (N + 1), thetaTerm (T.pX + δX) (T.pY i) (E.pE i)) := by
    refine le_antisymm ?_ ?_
    · rcases exists_isCompatibleCond_gammaOfCond_eq hq0 hq1 hpy hsum_py hz₀ with
        ⟨z_hi, hz_hi, hgam⟩
      exact (csInf_le hΓbdd ⟨z_hi, hz_hi, rfl⟩).trans hgam.le
    · refine le_csInf (Set.Nonempty.image _ ⟨T.zCond, hz₀⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact max_phi_theta_le_gammaOfCond hq0 hq1 hpy_nn hsum_py hz
  have hUeq : T.pT true - sInf ((gammaOfCond N T.pY) '' S) =
      min (T.pT true - ∑ i : Fin (N + 1), phiTerm (T.pX + δX) (T.pY i) (E.pE i))
        ((1 - T.pT false) - ∑ i : Fin (N + 1), thetaTerm (T.pX + δX) (T.pY i) (E.pE i)) := by
    rw [hΓeq, sub_max_eq_min_sub]
    congr 1
    ring
  exact ⟨hle1, hle2, hsup_eq, hΔeq, hUeq⟩

/-- **Theorem 3 (`thm:multivalued-Y-delta`, bounds)**: tight bounds on `T.pns` for multivalued
$Y : \mathrm{Fin}(N + 1)$ and treatment-assignment shift `δX`. -/
theorem thm3_multivalued_Y_delta_bounds {N : ℕ} {ΩT ΩE : Type*}
    [MeasurableSpace ΩT] [MeasurableSpace ΩE]
    {𝒰T 𝒰E : Fin 3 → Type*} [∀ v, MeasurableSpace (𝒰T v)] [∀ v, MeasurableSpace (𝒰E v)]
    {T : ColliderSCM N ΩT 𝒰T} {E : ColliderSCM N ΩE 𝒰E} {δX : ℝ}
    (hm : IsMergedCollider T E δX) :
    max 0 (T.pT true - T.pT false) ≤ T.pns ∧
      T.pns ≤
        min (T.pT true - ∑ i : Fin (N + 1), phiTerm (T.pX + δX) (T.pY i) (E.pE i))
          ((1 - T.pT false) - ∑ i : Fin (N + 1), thetaTerm (T.pX + δX) (T.pY i) (E.pE i)) := by
  rcases minimax_collider_envelope hm with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h4 ▸ h1, by linarith⟩

/-- **Theorem 3 (`thm:multivalued-Y-delta`, sharpness)**: both the lower and upper bounds of
Theorem 3 are exactly attained by merged `ColliderSCM` pairs matching all observable marginals. -/
theorem thm3_multivalued_Y_delta_sharp {N : ℕ} {ΩT ΩE : Type*}
    [MeasurableSpace ΩT] [MeasurableSpace ΩE]
    {𝒰T 𝒰E : Fin 3 → Type*} [∀ v, MeasurableSpace (𝒰T v)] [∀ v, MeasurableSpace (𝒰E v)]
    {T : ColliderSCM N ΩT 𝒰T} {E : ColliderSCM N ΩE 𝒰E} {δX : ℝ}
    (hm : IsMergedCollider T E δX) :
    (∃ (ΩL ΩEL : Type) (_ : MeasurableSpace ΩL) (_ : MeasurableSpace ΩEL)
        (𝒰L 𝒰EL : Fin 3 → Type)
        (_ : ∀ v, MeasurableSpace (𝒰L v)) (_ : ∀ v, MeasurableSpace (𝒰EL v))
        (T_lo : ColliderSCM N ΩL 𝒰L) (E_lo : ColliderSCM N ΩEL 𝒰EL),
        IsMergedCollider T_lo E_lo δX ∧
          T_lo.pX = T.pX ∧ (∀ i, T_lo.pY i = T.pY i) ∧ (∀ b, T_lo.pT b = T.pT b) ∧
          E_lo.pX = E.pX ∧ (∀ i, E_lo.pE i = E.pE i) ∧
          T_lo.pns = max 0 (T.pT true - T.pT false)) ∧
      (∃ (ΩH ΩEH : Type) (_ : MeasurableSpace ΩH) (_ : MeasurableSpace ΩEH)
        (𝒰H 𝒰EH : Fin 3 → Type)
        (_ : ∀ v, MeasurableSpace (𝒰H v)) (_ : ∀ v, MeasurableSpace (𝒰EH v))
        (T_hi : ColliderSCM N ΩH 𝒰H) (E_hi : ColliderSCM N ΩEH 𝒰EH),
        IsMergedCollider T_hi E_hi δX ∧
          T_hi.pX = T.pX ∧ (∀ i, T_hi.pY i = T.pY i) ∧ (∀ b, T_hi.pT b = T.pT b) ∧
          E_hi.pX = E.pX ∧ (∀ i, E_hi.pE i = E.pE i) ∧
          T_hi.pns =
            min (T.pT true - ∑ i : Fin (N + 1), phiTerm (T.pX + δX) (T.pY i) (E.pE i))
              ((1 - T.pT false) -
                ∑ i : Fin (N + 1), thetaTerm (T.pX + δX) (T.pY i) (E.pE i))) := by
  have hm_eq := (isMergedCollider_iff T E δX).mp hm
  rcases T.standing_bounds with ⟨_, hpy, hsum_py, _⟩
  rcases E.standing_bounds with ⟨⟨hq0, hq1⟩, _, _, _⟩
  rw [hm_eq.2.1] at hq0 hq1
  have hz₀ := isCompatibleCond_of_isMergedCollider hm
  constructor
  · rcases exists_isCompatibleCond_deltaOfCond_eq hq0 hq1 hpy hz₀ with ⟨z_lo, hz_lo, hdel⟩
    rcases exists_mergedCollider_of_isCompatibleCond hm hz_lo true with
      ⟨ΩL, ΩEL, mΩL, mΩEL, 𝒰L, 𝒰EL, m𝒰L, m𝒰EL, T_lo, E_lo, hmL, hpX, hpY, hpT, hEx, hEe, hpns⟩
    exact ⟨ΩL, ΩEL, mΩL, mΩEL, 𝒰L, 𝒰EL, m𝒰L, m𝒰EL, T_lo, E_lo,
      hmL, hpX, hpY, hpT, hEx, hEe, by simpa [hdel] using hpns⟩
  · rcases exists_isCompatibleCond_gammaOfCond_eq hq0 hq1 hpy hsum_py hz₀ with
      ⟨z_hi, hz_hi, hgam⟩
    rcases exists_mergedCollider_of_isCompatibleCond hm hz_hi false with
      ⟨ΩH, ΩEH, mΩH, mΩEH, 𝒰H, 𝒰EH, m𝒰H, m𝒰EH, T_hi, E_hi, hmH, hpX, hpY, hpT, hEx, hEe, hpns⟩
    refine ⟨ΩH, ΩEH, mΩH, mΩEH, 𝒰H, 𝒰EH, m𝒰H, m𝒰EH, T_hi, E_hi,
      hmH, hpX, hpY, hpT, hEx, hEe, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, hgam, sub_max_eq_min_sub] at hpns
    rw [hpns]
    congr 1
    ring

/-- **Theorem 2 (`thm:y-multivalued`, bounds)**: specialization of Theorem 3 to `δX = 0`
($P^E(X) = P^T(X)$). -/
theorem thm2_y_multivalued_bounds {N : ℕ} {ΩT ΩE : Type*}
    [MeasurableSpace ΩT] [MeasurableSpace ΩE]
    {𝒰T 𝒰E : Fin 3 → Type*} [∀ v, MeasurableSpace (𝒰T v)] [∀ v, MeasurableSpace (𝒰E v)]
    {T : ColliderSCM N ΩT 𝒰T} {E : ColliderSCM N ΩE 𝒰E}
    (hm : IsMergedCollider T E 0) :
    max 0 (T.pT true - T.pT false) ≤ T.pns ∧
      T.pns ≤
        min (T.pT true - ∑ i : Fin (N + 1), phiTerm T.pX (T.pY i) (E.pE i))
          ((1 - T.pT false) - ∑ i : Fin (N + 1), thetaTerm T.pX (T.pY i) (E.pE i)) := by
  simpa only [add_zero] using thm3_multivalued_Y_delta_bounds hm

/-- **Theorem 2 (`thm:y-multivalued`, sharpness)**: exact SCM attainment for Theorem 2 with
`δX = 0` and $P^{E'}(X = 1) = P^T(X = 1)$. -/
theorem thm2_y_multivalued_sharp {N : ℕ} {ΩT ΩE : Type*}
    [MeasurableSpace ΩT] [MeasurableSpace ΩE]
    {𝒰T 𝒰E : Fin 3 → Type*} [∀ v, MeasurableSpace (𝒰T v)] [∀ v, MeasurableSpace (𝒰E v)]
    {T : ColliderSCM N ΩT 𝒰T} {E : ColliderSCM N ΩE 𝒰E}
    (hm : IsMergedCollider T E 0) :
    (∃ (ΩL ΩEL : Type) (_ : MeasurableSpace ΩL) (_ : MeasurableSpace ΩEL)
        (𝒰L 𝒰EL : Fin 3 → Type)
        (_ : ∀ v, MeasurableSpace (𝒰L v)) (_ : ∀ v, MeasurableSpace (𝒰EL v))
        (T_lo : ColliderSCM N ΩL 𝒰L) (E_lo : ColliderSCM N ΩEL 𝒰EL),
        IsMergedCollider T_lo E_lo 0 ∧
          T_lo.pX = T.pX ∧ (∀ i, T_lo.pY i = T.pY i) ∧ (∀ b, T_lo.pT b = T.pT b) ∧
          E_lo.pX = T.pX ∧ (∀ i, E_lo.pE i = E.pE i) ∧
          T_lo.pns = max 0 (T.pT true - T.pT false)) ∧
      (∃ (ΩH ΩEH : Type) (_ : MeasurableSpace ΩH) (_ : MeasurableSpace ΩEH)
        (𝒰H 𝒰EH : Fin 3 → Type)
        (_ : ∀ v, MeasurableSpace (𝒰H v)) (_ : ∀ v, MeasurableSpace (𝒰EH v))
        (T_hi : ColliderSCM N ΩH 𝒰H) (E_hi : ColliderSCM N ΩEH 𝒰EH),
        IsMergedCollider T_hi E_hi 0 ∧
          T_hi.pX = T.pX ∧ (∀ i, T_hi.pY i = T.pY i) ∧ (∀ b, T_hi.pT b = T.pT b) ∧
          E_hi.pX = T.pX ∧ (∀ i, E_hi.pE i = E.pE i) ∧
          T_hi.pns =
            min (T.pT true - ∑ i : Fin (N + 1), phiTerm T.pX (T.pY i) (E.pE i))
              ((1 - T.pT false) - ∑ i : Fin (N + 1), thetaTerm T.pX (T.pY i) (E.pE i))) := by
  have hm_eq := (isMergedCollider_iff T E 0).mp hm
  have hEx_eq : E.pX = T.pX := by simpa only [add_zero] using hm_eq.2.1
  rcases thm3_multivalued_Y_delta_sharp hm with ⟨⟨ΩL, ΩEL, m1, m2, 𝒰L, 𝒰EL, m3, m4, T_lo, E_lo,
      hmL, hpX, hpY, hpT, hEx, hEe, hpns⟩, ⟨ΩH, ΩEH, n1, n2, 𝒰H, 𝒰EH, n3, n4, T_hi, E_hi,
      hmH, hpX', hpY', hpT', hEx', hEe', hpns'⟩⟩
  refine ⟨⟨ΩL, ΩEL, m1, m2, 𝒰L, 𝒰EL, m3, m4, T_lo, E_lo,
      hmL, hpX, hpY, hpT, hEx.trans hEx_eq, hEe, hpns⟩,
    ⟨ΩH, ΩEH, n1, n2, 𝒰H, 𝒰EH, n3, n4, T_hi, E_hi,
      hmH, hpX', hpY', hpT', hEx'.trans hEx_eq, hEe', ?_⟩⟩
  simpa only [add_zero] using hpns'

/-- **Theorem 1 (`thm:binary-case`, bounds)**: binary $Y : \mathrm{Fin}\,2$ specialization (`N = 1`,
`δX = 0`) of Theorem 2. -/
theorem thm1_binary_case_bounds {ΩT ΩE : Type*} [MeasurableSpace ΩT] [MeasurableSpace ΩE]
    {𝒰T 𝒰E : Fin 3 → Type*} [∀ v, MeasurableSpace (𝒰T v)] [∀ v, MeasurableSpace (𝒰E v)]
    {T : ColliderSCM 1 ΩT 𝒰T} {E : ColliderSCM 1 ΩE 𝒰E}
    (hm : IsMergedCollider T E 0) :
    max 0 (T.pT true - T.pT false) ≤ T.pns ∧
      T.pns ≤
        min (T.pT true - ∑ i : Fin 2, phiTerm T.pX (T.pY i) (E.pE i))
          ((1 - T.pT false) - ∑ i : Fin 2, thetaTerm T.pX (T.pY i) (E.pE i)) :=
  thm2_y_multivalued_bounds hm

/-- **Theorem 1 (`thm:binary-case`, expanded two-term form)**: corollary expanding the binary
sums over `Fin 2` into $\Phi_0 + \Phi_1$ and $\Theta_0 + \Theta_1$. -/
theorem thm1_binary_case_bounds_expanded {ΩT ΩE : Type*}
    [MeasurableSpace ΩT] [MeasurableSpace ΩE]
    {𝒰T 𝒰E : Fin 3 → Type*} [∀ v, MeasurableSpace (𝒰T v)] [∀ v, MeasurableSpace (𝒰E v)]
    {T : ColliderSCM 1 ΩT 𝒰T} {E : ColliderSCM 1 ΩE 𝒰E}
    (hm : IsMergedCollider T E 0) :
    max 0 (T.pT true - T.pT false) ≤ T.pns ∧
      T.pns ≤
        min (T.pT true - (phiTerm T.pX (T.pY 0) (E.pE 0) + phiTerm T.pX (T.pY 1) (E.pE 1)))
          ((1 - T.pT false) -
            (thetaTerm T.pX (T.pY 0) (E.pE 0) + thetaTerm T.pX (T.pY 1) (E.pE 1))) := by
  simpa only [Fin.sum_univ_two] using thm1_binary_case_bounds hm

/-- **Theorem 1 (`thm:binary-case`, sharpness)**: exact SCM attainment for binary $Y$ (`N = 1`,
`δX = 0`). -/
theorem thm1_binary_case_sharp {ΩT ΩE : Type*} [MeasurableSpace ΩT] [MeasurableSpace ΩE]
    {𝒰T 𝒰E : Fin 3 → Type*} [∀ v, MeasurableSpace (𝒰T v)] [∀ v, MeasurableSpace (𝒰E v)]
    {T : ColliderSCM 1 ΩT 𝒰T} {E : ColliderSCM 1 ΩE 𝒰E}
    (hm : IsMergedCollider T E 0) :
    (∃ (ΩL ΩEL : Type) (_ : MeasurableSpace ΩL) (_ : MeasurableSpace ΩEL)
        (𝒰L 𝒰EL : Fin 3 → Type)
        (_ : ∀ v, MeasurableSpace (𝒰L v)) (_ : ∀ v, MeasurableSpace (𝒰EL v))
        (T_lo : ColliderSCM 1 ΩL 𝒰L) (E_lo : ColliderSCM 1 ΩEL 𝒰EL),
        IsMergedCollider T_lo E_lo 0 ∧
          T_lo.pX = T.pX ∧ (∀ i, T_lo.pY i = T.pY i) ∧ (∀ b, T_lo.pT b = T.pT b) ∧
          E_lo.pX = T.pX ∧ (∀ i, E_lo.pE i = E.pE i) ∧
          T_lo.pns = max 0 (T.pT true - T.pT false)) ∧
      (∃ (ΩH ΩEH : Type) (_ : MeasurableSpace ΩH) (_ : MeasurableSpace ΩEH)
        (𝒰H 𝒰EH : Fin 3 → Type)
        (_ : ∀ v, MeasurableSpace (𝒰H v)) (_ : ∀ v, MeasurableSpace (𝒰EH v))
        (T_hi : ColliderSCM 1 ΩH 𝒰H) (E_hi : ColliderSCM 1 ΩEH 𝒰EH),
        IsMergedCollider T_hi E_hi 0 ∧
          T_hi.pX = T.pX ∧ (∀ i, T_hi.pY i = T.pY i) ∧ (∀ b, T_hi.pT b = T.pT b) ∧
          E_hi.pX = T.pX ∧ (∀ i, E_hi.pE i = E.pE i) ∧
          T_hi.pns =
            min (T.pT true - ∑ i : Fin 2, phiTerm T.pX (T.pY i) (E.pE i))
              ((1 - T.pT false) - ∑ i : Fin 2, thetaTerm T.pX (T.pY i) (E.pE i))) :=
  thm2_y_multivalued_sharp hm

end MinimaxAndTheorems

section Section41Tightening

private lemma phiTerm_pos_iff {qx pyi pEi : ℝ} (hq0 : 0 < qx) (hq1 : qx < 1) (hpy : 0 < pyi) :
    0 < phiTerm qx pyi pEi ↔ max (1 - qx) qx < pEi := by
  have hm : 0 < min (1 - qx) qx := lt_min (sub_pos.mpr hq1) hq0
  rw [phiTerm_eq_max, div_pos_iff_of_pos_right hm, mul_pos_iff_of_pos_left hpy, lt_max_iff]
  simp only [lt_irrefl, false_or, sub_pos]

private lemma thetaTerm_pos_iff {qx pyi pEi : ℝ} (hq0 : 0 < qx) (hq1 : qx < 1) (hpy : 0 < pyi) :
    0 < thetaTerm qx pyi pEi ↔ pEi < min (1 - qx) qx := by
  have hm : 0 < min (1 - qx) qx := lt_min (sub_pos.mpr hq1) hq0
  rw [thetaTerm_eq_max, div_pos_iff_of_pos_right hm, mul_pos_iff_of_pos_left hpy, lt_max_iff]
  simp only [lt_irrefl, false_or, sub_pos]

private lemma fin_sum_pos_iff_of_nonneg {N : ℕ} {f : Fin (N + 1) → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 < ∑ i : Fin (N + 1), f i ↔ ∃ i : Fin (N + 1), 0 < f i := by
  constructor
  · intro hpos
    by_contra hall
    push Not at hall
    have hle : ∑ i : Fin (N + 1), f i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
    linarith
  · rintro ⟨i, hi⟩
    exact Finset.sum_pos' (fun j _ ↦ hf j) ⟨i, Finset.mem_univ i, hi⟩

/-- Section 4.1 upper-bound containment: the merged upper bound of Theorems 1--3 never exceeds
the Tian--Pearl upper bound $\min(p^T_{11}, 1 - p^T_{10})$. -/
theorem multivalued_upper_le_tianPearl {N : ℕ} {qx : ℝ} {py pE : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} (hq0 : 0 < qx) (hq1 : qx < 1) (hpy : ∀ i, 0 ≤ py i) :
    min (pT11 - ∑ i : Fin (N + 1), phiTerm qx (py i) (pE i))
        ((1 - pT10) - ∑ i : Fin (N + 1), thetaTerm qx (py i) (pE i)) ≤
      min pT11 (1 - pT10) := by
  have hphi_nn : 0 ≤ ∑ i : Fin (N + 1), phiTerm qx (py i) (pE i) :=
    Finset.sum_nonneg fun i _ ↦ phiTerm_nonneg hq0 hq1 (hpy i)
  have htheta_nn : 0 ≤ ∑ i : Fin (N + 1), thetaTerm qx (py i) (pE i) :=
    Finset.sum_nonneg fun i _ ↦ thetaTerm_nonneg hq0 hq1 (hpy i)
  exact min_le_min (sub_le_self pT11 hphi_nn) (sub_le_self (1 - pT10) htheta_nn)

/-- Exact characterization of strict upper-bound tightening over Tian--Pearl bounds (Section 4.1)
for general $q_x \in (0, 1)$ and positive $p_{y_i} > 0$. -/
theorem multivalued_upper_lt_tianPearl_iff {N : ℕ} {qx : ℝ} {py pE : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} (hq0 : 0 < qx) (hq1 : qx < 1) (hpy : ∀ i, 0 < py i) :
    min (pT11 - ∑ i : Fin (N + 1), phiTerm qx (py i) (pE i))
        ((1 - pT10) - ∑ i : Fin (N + 1), thetaTerm qx (py i) (pE i)) <
      min pT11 (1 - pT10) ↔
      ((∃ i, max (1 - qx) qx < pE i) ∧
          pT11 - ∑ i : Fin (N + 1), phiTerm qx (py i) (pE i) < 1 - pT10) ∨
        ((∃ i, pE i < min (1 - qx) qx) ∧
          (1 - pT10) - ∑ i : Fin (N + 1), thetaTerm qx (py i) (pE i) < pT11) := by
  have hphi_iff : pT11 - ∑ i : Fin (N + 1), phiTerm qx (py i) (pE i) < pT11 ↔
      ∃ i, max (1 - qx) qx < pE i := by
    rw [sub_lt_self_iff,
      fin_sum_pos_iff_of_nonneg (fun i ↦ phiTerm_nonneg hq0 hq1 (hpy i).le)]
    exact exists_congr fun i ↦ phiTerm_pos_iff hq0 hq1 (hpy i)
  have htheta_iff : (1 - pT10) - ∑ i : Fin (N + 1), thetaTerm qx (py i) (pE i) < 1 - pT10 ↔
      ∃ i, pE i < min (1 - qx) qx := by
    rw [sub_lt_self_iff,
      fin_sum_pos_iff_of_nonneg (fun i ↦ thetaTerm_nonneg hq0 hq1 (hpy i).le)]
    exact exists_congr fun i ↦ thetaTerm_pos_iff hq0 hq1 (hpy i)
  rw [min_lt_iff, lt_min_iff, lt_min_iff, hphi_iff, htheta_iff]
  exact or_congr_right and_comm

/-- Specialization of `multivalued_upper_lt_tianPearl_iff` to a merged `ColliderSCM` pair. -/
theorem mergedCollider_upper_lt_tianPearl_iff {N : ℕ} {ΩT ΩE : Type*}
    [MeasurableSpace ΩT] [MeasurableSpace ΩE]
    {𝒰T 𝒰E : Fin 3 → Type*} [∀ v, MeasurableSpace (𝒰T v)] [∀ v, MeasurableSpace (𝒰E v)]
    {T : ColliderSCM N ΩT 𝒰T} {E : ColliderSCM N ΩE 𝒰E} {δX : ℝ}
    (hm : IsMergedCollider T E δX) :
    min (T.pT true - ∑ i : Fin (N + 1), phiTerm (T.pX + δX) (T.pY i) (E.pE i))
        ((1 - T.pT false) - ∑ i : Fin (N + 1), thetaTerm (T.pX + δX) (T.pY i) (E.pE i)) <
      min (T.pT true) (1 - T.pT false) ↔
      ((∃ i, max (1 - (T.pX + δX)) (T.pX + δX) < E.pE i) ∧
          T.pT true - ∑ i : Fin (N + 1), phiTerm (T.pX + δX) (T.pY i) (E.pE i) <
            1 - T.pT false) ∨
        ((∃ i, E.pE i < min (1 - (T.pX + δX)) (T.pX + δX)) ∧
          (1 - T.pT false) - ∑ i : Fin (N + 1), thetaTerm (T.pX + δX) (T.pY i) (E.pE i) <
            T.pT true) := by
  have hm_eq := (isMergedCollider_iff T E δX).mp hm
  rcases E.standing_bounds with ⟨⟨hq0, hq1⟩, _, _, _⟩
  rw [hm_eq.2.1] at hq0 hq1
  exact multivalued_upper_lt_tianPearl_iff hq0 hq1 T.standing_bounds.2.1

/-- Necessity of the Section 4.1 "at least one, not all" condition: strict upper-bound tightening
implies that at least one stratum `i` lies strictly outside
$[\min(1 - q_x, q_x), \max(1 - q_x, q_x)]$, while not all strata satisfy $\max(1 - q_x, q_x) \le
p^E_{1i}$ and not all strata satisfy $p^E_{1i} \le \min(1 - q_x, q_x)$. -/
theorem exists_extreme_and_not_all_of_upper_lt_tianPearl {N : ℕ} {ΩT ΩE : Type*}
    [MeasurableSpace ΩT] [MeasurableSpace ΩE]
    {𝒰T 𝒰E : Fin 3 → Type*} [∀ v, MeasurableSpace (𝒰T v)] [∀ v, MeasurableSpace (𝒰E v)]
    {T : ColliderSCM N ΩT 𝒰T} {E : ColliderSCM N ΩE 𝒰E} {δX : ℝ}
    (hm : IsMergedCollider T E δX)
    (hlt :
      min (T.pT true - ∑ i : Fin (N + 1), phiTerm (T.pX + δX) (T.pY i) (E.pE i))
          ((1 - T.pT false) - ∑ i : Fin (N + 1), thetaTerm (T.pX + δX) (T.pY i) (E.pE i)) <
        min (T.pT true) (1 - T.pT false)) :
    (∃ i, max (1 - (T.pX + δX)) (T.pX + δX) < E.pE i ∨
        E.pE i < min (1 - (T.pX + δX)) (T.pX + δX)) ∧
      ¬ (∀ i, max (1 - (T.pX + δX)) (T.pX + δX) ≤ E.pE i) ∧
      ¬ (∀ i, E.pE i ≤ min (1 - (T.pX + δX)) (T.pX + δX)) := by
  have hm_eq := (isMergedCollider_iff T E δX).mp hm
  rcases E.standing_bounds with ⟨⟨hq0, hq1⟩, _, _, _⟩
  rw [hm_eq.2.1] at hq0 hq1
  have hsum_py := T.standing_bounds.2.2.1
  have hcompat : T.pT true * (T.pX + δX) + T.pT false * (1 - (T.pX + δX)) =
      ∑ i : Fin (N + 1), T.pY i * E.pE i := by
    linarith [compatibility_identity_of_isMergedCollider hm]
  have hpT10 := pT_nonneg_le_one T false
  have hpT11 := pT_nonneg_le_one T true
  refine ⟨?_, ?_, ?_⟩
  · rcases (mergedCollider_upper_lt_tianPearl_iff hm).mp hlt with ⟨⟨i, hi⟩, _⟩ | ⟨⟨i, hi⟩, _⟩
    · exact ⟨i, Or.inl hi⟩
    · exact ⟨i, Or.inr hi⟩
  · intro hall
    have heq := min_phi_theta_eq_pT00_of_all_ge hq0 hq1 hsum_py hcompat hpT10.2 hpT11.2 hall
    rw [heq] at hlt
    exact not_lt_of_ge (min_le_right (T.pT true) (1 - T.pT false)) hlt
  · intro hall
    have heq := min_phi_theta_eq_pT11_of_all_le hq0 hq1 hsum_py hcompat hpT10.1 hpT11.1 hall
    rw [heq] at hlt
    exact not_lt_of_ge (min_le_left (T.pT true) (1 - T.pT false)) hlt

end Section41Tightening

end

end Papers.arxiv_2310_08406
