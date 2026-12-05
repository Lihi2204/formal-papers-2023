module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Makonzi, "Deformations and
   Simultaneous Resolution of Determinantal Surfaces", arXiv:2309.02982,
   https://arxiv.org/abs/2309.02982, DOI: https://doi.org/10.1093/qmath/haaf044. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2309_02982.DeformedCharts

import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Universal Relative Charts Over `Δ` and Complex Non-Vacuity Witness

Establishes the universal relative chart isomorphism over the deformation parameter ring
`DeltaCoordRing k p`: on each standard chart `c : ChartIndex p`, the undeformed chart coordinate
ring `reconChartAway k p hp c` equipped with `deltaToReconChartAway` is isomorphic as a
`DeltaCoordRing k p`-algebra to the universal 4-variable 2-relator model
`deformedChartModelRing (DeltaCoordRing k p) p (deltaUniversalParams k p) c`, yielding relative
smoothness of dimension 2 over `Spec (DeltaCoordRing k p)` (`Theorem 4.5` / `Theorem 1.1` chart
level). Also constructs an explicit nonzero complex parameter witness on `p = ![2, 2, 2]`
verifying joint non-vacuity of all hypotheses (`arXiv:2309.02982`, §3–§4) under standard Lean
axioms.

## Main declarations

* `deltaToReconChartAway`, `universalReconChart_algEquiv`,
  `universalReconChart_algEquiv_deltaToReconChartAway`,
  `smoothOfRelativeDimension_deltaToReconChartAway`: universal relative chart isomorphism and
  smoothness of relative dimension 2 over `Spec (DeltaCoordRing k p)`.
* `deformedWitnessParams`, `deformedWitnessParams_mem_deltaSubspace`,
  `deformedWitnessParams_ne_zero`, `deformedModuli_witness_two_two_two`: intended-domain complex
  non-vacuity witness for `p = ![2, 2, 2]`.

## Source correspondence

Compiled `main.tex` (`arXiv:2309.02982`):
* `\label{thm: main}` / `\label{thm: main intro}` (Theorem 4.5 / Theorem 1.1, chart-level
  relative smoothness over `Δ`): `universalReconChart_algEquiv`,
  `smoothOfRelativeDimension_deltaToReconChartAway`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2309_02982

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

universe u

public section UniversalCharts

/-- Canonical `k`-algebra map `DeltaCoordRing k p →ₐ[k] reconChartAway k p hp c` induced by
`piComorphism : DeltaCoordRing k p →ₐ[k] mathscrRWeightZero k p hp`. -/
@[expose] noncomputable def deltaToReconChartAway (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    DeltaCoordRing k p →ₐ[k] reconChartAway k p hp c :=
  let _ := gradedAlgebraMathscrR k p hp
  let fromZero : ↥(reconSemiInvGrading k p hp 0) →ₐ[k] reconChartAway k p hp c :=
    { HomogeneousLocalization.fromZeroRingHom (reconSemiInvGrading k p hp)
        (Submonoid.powers (chartSectionRecon k p hp c)) with
      commutes' _ := rfl }
  fromZero.comp
    ((reconSemiInvGradingZeroEquiv k p hp).symm.toAlgHom.comp (piComorphism k p hp))

private noncomputable def reconChartTwoCycleElem (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (s : Fin 3) (j : Fin (p s)) :
    reconChartAway k p hp c :=
  HomogeneousLocalization.fromZeroRingHom (reconSemiInvGrading k p hp)
    (Submonoid.powers (chartSectionRecon k p hp c))
    ⟨reconSemiInvMk k hp (n := 0) (f := twoCycle k s j)
        (by simpa only [zero_smul] using twoCycle_isWeightedHomogeneous k s j),
      reconSemiInvMk_mem k hp _⟩

private theorem reconNormArrow_twoCycle_eq (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (s : Fin 3) (j : Fin (p s)) :
    reconNormArrow k p hp c (.inl ⟨s, j⟩) * reconNormArrow k p hp c (.inr ⟨s, j⟩) =
      reconChartTwoCycleElem k p hp c s j :=
  reconNormArrow_twoCycle k p hp c s j

private theorem deltaToReconChartAway_sub_twoCycle (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (s₁ : Fin 3) (j₁ : Fin (p s₁)) (s₂ : Fin 3)
    (j₂ : Fin (p s₂)) (g : DeltaCoordRing k p)
    (hg : piToMathscrR k p hp g = mathscrRMk k p (twoCycle k s₁ j₁ - twoCycle k s₂ j₂)) :
    deltaToReconChartAway k p hp c g =
      reconChartTwoCycleElem k p hp c s₁ j₁ - reconChartTwoCycleElem k p hp c s₂ j₂ := by
  let _ := gradedAlgebraMathscrR k p hp
  let z0 := HomogeneousLocalization.fromZeroRingHom (reconSemiInvGrading k p hp)
    (Submonoid.powers (chartSectionRecon k p hp c))
  let x1 : ↥(reconSemiInvGrading k p hp 0) :=
    ⟨reconSemiInvMk k hp (n := 0) (f := twoCycle k s₁ j₁)
        (by simpa only [zero_smul] using twoCycle_isWeightedHomogeneous k s₁ j₁),
      reconSemiInvMk_mem k hp _⟩
  let x2 : ↥(reconSemiInvGrading k p hp 0) :=
    ⟨reconSemiInvMk k hp (n := 0) (f := twoCycle k s₂ j₂)
        (by simpa only [zero_smul] using twoCycle_isWeightedHomogeneous k s₂ j₂),
      reconSemiInvMk_mem k hp _⟩
  have hsub : (reconSemiInvGradingZeroEquiv k p hp).symm (piComorphism k p hp g) = x1 - x2 := by
    apply Subtype.ext; apply Subtype.ext
    change piToMathscrR k p hp g =
      mathscrRMk k p (twoCycle k s₁ j₁) - mathscrRMk k p (twoCycle k s₂ j₂)
    rw [hg, map_sub]
  exact (congrArg z0 hsub).trans (z0.map_sub x1 x2)

private theorem deltaToReconChartAway_X_arm (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (s : Fin 3) (i : Fin (p s - 1)) :
    deltaToReconChartAway k p hp c (MvPolynomial.X (.arm s i)) =
      reconChartTwoCycleElem k p hp c s ⟨i.1, by omega⟩ -
        reconChartTwoCycleElem k p hp c s ⟨i.1 + 1, by omega⟩ :=
  deltaToReconChartAway_sub_twoCycle k p hp c s ⟨i.1, by omega⟩ s ⟨i.1 + 1, by omega⟩ _
    (piToMathscrR_X_arm k p hp s i)

private theorem deltaToReconChartAway_X_a (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    deltaToReconChartAway k p hp c (MvPolynomial.X .a) =
      reconChartTwoCycleElem k p hp c 1 ⟨0, hp 1⟩ -
        reconChartTwoCycleElem k p hp c 0 ⟨0, hp 0⟩ :=
  deltaToReconChartAway_sub_twoCycle k p hp c 1 ⟨0, hp 1⟩ 0 ⟨0, hp 0⟩ _
    (piToMathscrR_X_a k p hp)

private theorem deltaToReconChartAway_X_b (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    deltaToReconChartAway k p hp c (MvPolynomial.X .b) =
      reconChartTwoCycleElem k p hp c 1 ⟨0, hp 1⟩ -
        reconChartTwoCycleElem k p hp c 2 ⟨0, hp 2⟩ :=
  deltaToReconChartAway_sub_twoCycle k p hp c 1 ⟨0, hp 1⟩ 2 ⟨0, hp 2⟩ _
    (piToMathscrR_X_b k p hp)

private theorem reconChartTwoCycleElem_eq_zero_sub_prefix (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (s : Fin 3) (j : Fin (p s)) :
    reconChartTwoCycleElem k p hp c s j =
      reconChartTwoCycleElem k p hp c s ⟨0, hp s⟩ -
        deltaToReconChartAway k p hp c
          (deformedArmPrefixSum (DeltaCoordRing k p) (deltaUniversalParams k p) s j.1) := by
  let δ := (deltaToReconChartAway k p hp c).toRingHom
  rcases j with ⟨n, hn⟩
  induction n with
  | zero =>
    change reconChartTwoCycleElem k p hp c s ⟨0, hn⟩ =
      reconChartTwoCycleElem k p hp c s ⟨0, hp s⟩ -
        δ (deformedArmPrefixSum (DeltaCoordRing k p) (deltaUniversalParams k p) s 0)
    rw [deformedArmPrefixSum_zero, δ.map_zero, sub_zero]
  | succ n ih =>
    have ih' := ih (Nat.lt_of_succ_lt hn)
    have hstep :
        reconChartTwoCycleElem k p hp c s ⟨n, Nat.lt_of_succ_lt hn⟩ -
            reconChartTwoCycleElem k p hp c s ⟨n + 1, hn⟩ =
          δ (MvPolynomial.X (.arm s ⟨n, by omega⟩)) :=
      (deltaToReconChartAway_X_arm k p hp c s ⟨n, by omega⟩).symm
    have hpref :
        δ (deformedArmPrefixSum (DeltaCoordRing k p) (deltaUniversalParams k p) s (n + 1)) =
          δ (deformedArmPrefixSum (DeltaCoordRing k p) (deltaUniversalParams k p) s n) +
            δ (MvPolynomial.X (.arm s ⟨n, by omega⟩)) := by
      rw [deformedArmPrefixSum_succ_of_lt (DeltaCoordRing k p) (deltaUniversalParams k p) s
        (by omega), δ.map_add]
      rfl
    change reconChartTwoCycleElem k p hp c s ⟨n + 1, hn⟩ =
      reconChartTwoCycleElem k p hp c s ⟨0, hp s⟩ -
        δ (deformedArmPrefixSum (DeltaCoordRing k p) (deltaUniversalParams k p) s (n + 1))
    rw [hpref, ← hstep]
    have hsub : ∀ {R : Type u} [CommRing R] (a b d e : R), b = a - d → a - (d + (b - e)) = e :=
      fun a b d e h ↦ by subst h; ring
    exact (hsub _ _ _ _ ih').symm

/-- Universal normalized arrow generator `Y_i` (`i : Fin 4`) inside `reconChartAway k p hp c`. -/
noncomputable def universalChartNormGen (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (i : Fin 4) : reconChartAway k p hp c :=
  reconNormArrow k p hp c (deformedChartGenArrow c i)

private theorem reconChartTwoCycleElem_cut1 (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    reconChartTwoCycleElem k p hp c (deformedChartArm1 c) (deformedChartCut1 c) =
      universalChartNormGen k p hp c 0 * universalChartNormGen k p hp c 1 :=
  (reconNormArrow_twoCycle_eq k p hp c (deformedChartArm1 c) (deformedChartCut1 c)).symm

private theorem reconChartTwoCycleElem_cut2 (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    reconChartTwoCycleElem k p hp c (deformedChartArm2 c) (deformedChartCut2 c) =
      universalChartNormGen k p hp c 2 * universalChartNormGen k p hp c 3 :=
  (reconNormArrow_twoCycle_eq k p hp c (deformedChartArm2 c) (deformedChartCut2 c)).symm

private theorem universalChartNormGen_rel1 (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    universalChartNormGen k p hp c 0 * universalChartNormGen k p hp c 1 -
      universalChartNormGen k p hp c 2 * universalChartNormGen k p hp c 3 +
      deltaToReconChartAway k p hp c (deformedChartAlpha0 (deltaUniversalParams k p) c) = 0 := by
  let δ := (deltaToReconChartAway k p hp c).toRingHom
  have ha :
      reconChartTwoCycleElem k p hp c 1 ⟨0, hp 1⟩ -
          reconChartTwoCycleElem k p hp c 0 ⟨0, hp 0⟩ = δ (MvPolynomial.X .a) :=
    (deltaToReconChartAway_X_a k p hp c).symm
  have hb :
      reconChartTwoCycleElem k p hp c 1 ⟨0, hp 1⟩ -
          reconChartTwoCycleElem k p hp c 2 ⟨0, hp 2⟩ = δ (MvPolynomial.X .b) :=
    (deltaToReconChartAway_X_b k p hp c).symm
  have hc1 := (reconChartTwoCycleElem_cut1 k p hp c).symm.trans
    (reconChartTwoCycleElem_eq_zero_sub_prefix k p hp c (deformedChartArm1 c) (deformedChartCut1 c))
  have hc2 := (reconChartTwoCycleElem_cut2 k p hp c).symm.trans
    (reconChartTwoCycleElem_eq_zero_sub_prefix k p hp c (deformedChartArm2 c) (deformedChartCut2 c))
  have hrel : ∀ {R : Type u} [CommRing R] (u₁ u₂ p₁ p₂ d : R),
      u₁ - u₂ = d → (u₁ - p₁) - (u₂ - p₂) + (p₁ - p₂ - d) = 0 :=
    fun u₁ u₂ p₁ p₂ d h ↦ by subst h; ring
  have hsub_diff : ∀ {R : Type u} [CommRing R] (x y z a b : R),
      y - x = a → y - z = b → x - z = b - a :=
    fun x y z a b h1 h2 ↦ by subst h1; subst h2; ring
  change universalChartNormGen k p hp c 0 * universalChartNormGen k p hp c 1 -
      universalChartNormGen k p hp c 2 * universalChartNormGen k p hp c 3 +
      δ (deformedChartAlpha0 (deltaUniversalParams k p) c) = 0
  rw [hc1, hc2, deformedChartAlpha0_def, δ.map_sub, δ.map_sub]
  cases c with
  | chart1 i j => exact hrel _ _ _ _ _ hb
  | chart2 i j =>
    rw [δ.map_sub]
    exact hrel _ _ _ _ _ (hsub_diff _ _ _ _ _ ha hb)
  | chart3 i j => exact hrel _ _ _ _ _ ha

private theorem universalNormArrow_downProd_arm1 (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    ∏ r : Fin (p (deformedChartArm1 c)),
        reconNormArrow k p hp c (.inl ⟨deformedChartArm1 c, r⟩) =
      universalChartNormGen k p hp c 0 *
        ∏ t : Fin (deformedChartDegN p c),
          (universalChartNormGen k p hp c 0 * universalChartNormGen k p hp c 1 -
            deltaToReconChartAway k p hp c
              (deformedChartAlpha (deltaUniversalParams k p) c t)) := by
  let δ := (deltaToReconChartAway k p hp c).toRingHom
  have hsplit := prod_fin_split_cut (deformedChartCut1 c)
    (fun r ↦ reconNormArrow k p hp c (.inl ⟨deformedChartArm1 c, r⟩)) fun r hr ↦
      reconNormArrow_of_mem_chartTreeArrows k p hp c
        (by rw [mem_chartTreeArrows_inl, deformedChartCut1_val]; exact hr)
  refine hsplit.trans (congrArg (universalChartNormGen k p hp c 0 * ·)
    (Finset.prod_congr rfl fun t _ ↦ ?_))
  have ht : t.1 < p (deformedChartArm1 c) - 1 - (deformedChartCut1 c).1 := t.isLt
  let r : Fin (p (deformedChartArm1 c)) := ⟨(deformedChartCut1 c).1 + t.1 + 1, by omega⟩
  have hup : reconNormArrow k p hp c (.inr ⟨deformedChartArm1 c, r⟩) = 1 :=
    reconNormArrow_of_mem_chartTreeArrows k p hp c
      (by rw [mem_chartTreeArrows_inr, deformedChartCut1_val]; dsimp only [r]; omega)
  have hmul :
      reconNormArrow k p hp c (.inl ⟨deformedChartArm1 c, r⟩) =
        reconChartTwoCycleElem k p hp c (deformedChartArm1 c) r :=
    (mul_one _).symm.trans ((congrArg (_ * ·) hup.symm).trans
      (reconNormArrow_twoCycle_eq k p hp c (deformedChartArm1 c) r))
  have hc1 := (reconChartTwoCycleElem_cut1 k p hp c).symm.trans
    (reconChartTwoCycleElem_eq_zero_sub_prefix k p hp c (deformedChartArm1 c) (deformedChartCut1 c))
  have hpref :
      δ (deformedArmPrefixSum (DeltaCoordRing k p) (deltaUniversalParams k p)
          (deformedChartArm1 c) r.1) =
        δ (deformedArmPrefixSum (DeltaCoordRing k p) (deltaUniversalParams k p)
            (deformedChartArm1 c) (deformedChartCut1 c).1) +
          δ (deformedChartAlpha (deltaUniversalParams k p) c t) := by
    have hsum :
        deformedArmPrefixSum (DeltaCoordRing k p) (deltaUniversalParams k p)
            (deformedChartArm1 c) r.1 =
          deformedArmPrefixSum (DeltaCoordRing k p) (deltaUniversalParams k p)
              (deformedChartArm1 c) (deformedChartCut1 c).1 +
            deformedChartAlpha (deltaUniversalParams k p) c t :=
      deformedArmPrefixSum_add_cut1_succ (DeltaCoordRing k p) (deltaUniversalParams k p) c t
    exact (congrArg δ hsum).trans (δ.map_add _ _)
  have hr_eq := reconChartTwoCycleElem_eq_zero_sub_prefix k p hp c (deformedChartArm1 c) r
  have hstep : ∀ {R : Type u} [CommRing R] (u p₁ p₂ a x : R),
      x = u - p₁ → p₂ = p₁ + a → u - p₂ = x - a := by
    intro R _ u p₁ p₂ a x hx hp2; rw [hx, hp2, sub_add_eq_sub_sub]
  exact hmul.trans (hr_eq.trans (hstep _ _ _ _ _ hc1 hpref))

private theorem universalNormArrow_downProd_arm2 (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    ∏ r : Fin (p (deformedChartArm2 c)),
        reconNormArrow k p hp c (.inl ⟨deformedChartArm2 c, r⟩) =
      universalChartNormGen k p hp c 2 *
        ∏ t : Fin (deformedChartDegM p c),
          (universalChartNormGen k p hp c 2 * universalChartNormGen k p hp c 3 -
            deltaToReconChartAway k p hp c (deformedChartBeta (deltaUniversalParams k p) c t)) := by
  let δ := (deltaToReconChartAway k p hp c).toRingHom
  have hsplit := prod_fin_split_cut (deformedChartCut2 c)
    (fun r ↦ reconNormArrow k p hp c (.inl ⟨deformedChartArm2 c, r⟩)) fun r hr ↦
      reconNormArrow_of_mem_chartTreeArrows k p hp c
        (by rw [mem_chartTreeArrows_inl, deformedChartCut2_val]; exact hr)
  refine hsplit.trans (congrArg (universalChartNormGen k p hp c 2 * ·)
    (Finset.prod_congr rfl fun t _ ↦ ?_))
  have ht : t.1 < p (deformedChartArm2 c) - 1 - (deformedChartCut2 c).1 := t.isLt
  let r : Fin (p (deformedChartArm2 c)) := ⟨(deformedChartCut2 c).1 + t.1 + 1, by omega⟩
  have hup : reconNormArrow k p hp c (.inr ⟨deformedChartArm2 c, r⟩) = 1 :=
    reconNormArrow_of_mem_chartTreeArrows k p hp c
      (by rw [mem_chartTreeArrows_inr, deformedChartCut2_val]; dsimp only [r]; omega)
  have hmul :
      reconNormArrow k p hp c (.inl ⟨deformedChartArm2 c, r⟩) =
        reconChartTwoCycleElem k p hp c (deformedChartArm2 c) r :=
    (mul_one _).symm.trans ((congrArg (_ * ·) hup.symm).trans
      (reconNormArrow_twoCycle_eq k p hp c (deformedChartArm2 c) r))
  have hc2 := (reconChartTwoCycleElem_cut2 k p hp c).symm.trans
    (reconChartTwoCycleElem_eq_zero_sub_prefix k p hp c (deformedChartArm2 c) (deformedChartCut2 c))
  have hpref :
      δ (deformedArmPrefixSum (DeltaCoordRing k p) (deltaUniversalParams k p)
          (deformedChartArm2 c) r.1) =
        δ (deformedArmPrefixSum (DeltaCoordRing k p) (deltaUniversalParams k p)
            (deformedChartArm2 c) (deformedChartCut2 c).1) +
          δ (deformedChartBeta (deltaUniversalParams k p) c t) := by
    have hsum :
        deformedArmPrefixSum (DeltaCoordRing k p) (deltaUniversalParams k p)
            (deformedChartArm2 c) r.1 =
          deformedArmPrefixSum (DeltaCoordRing k p) (deltaUniversalParams k p)
              (deformedChartArm2 c) (deformedChartCut2 c).1 +
            deformedChartBeta (deltaUniversalParams k p) c t :=
      deformedArmPrefixSum_add_cut2_succ (DeltaCoordRing k p) (deltaUniversalParams k p) c t
    exact (congrArg δ hsum).trans (δ.map_add _ _)
  have hr_eq := reconChartTwoCycleElem_eq_zero_sub_prefix k p hp c (deformedChartArm2 c) r
  have hstep : ∀ {R : Type u} [CommRing R] (u p₁ p₂ a x : R),
      x = u - p₁ → p₂ = p₁ + a → u - p₂ = x - a := by
    intro R _ u p₁ p₂ a x hx hp2; rw [hx, hp2, sub_add_eq_sub_sub]
  exact hmul.trans (hr_eq.trans (hstep _ _ _ _ _ hc2 hpref))

private theorem universalChartNormGen_rel2_aux {k R : Type u} [CommRing k] [CommRing R]
    {p : Fin 3 → ℕ} (c : ChartIndex p) (alg : k →+* R) (q₀ q₁ q₂ a₁ a₂ : R)
    (hq : q₀ - q₁ + q₂ = 0)
    (hm : match c with | .chart1 _ _ => q₀ = 1 | .chart2 _ _ => q₁ = 1 | .chart3 _ _ => q₂ = 1)
    (ha1 : match c with | .chart1 _ _ => q₁ = a₁ | .chart2 _ _ => q₀ = a₁ | .chart3 _ _ => q₁ = a₁)
    (ha2 : match c with
      | .chart1 _ _ => q₂ = a₂ | .chart2 _ _ => q₂ = a₂ | .chart3 _ _ => q₀ = a₂) :
    alg (deformedChartC0 k c) + alg (deformedChartC1 k c) * a₁ + alg (deformedChartC2 k c) * a₂ =
      0 := by
  cases c with
  | chart1 i j =>
    subst hm; subst ha1; subst ha2
    simp only [deformedChartC0_chart1, deformedChartC1_chart1, deformedChartC2_eq_one,
      alg.map_one, alg.map_neg]
    linear_combination hq
  | chart2 i j =>
    subst hm; subst ha1; subst ha2
    simp only [deformedChartC0_chart2, deformedChartC1_chart2, deformedChartC2_eq_one,
      alg.map_one, alg.map_neg]
    linear_combination hq
  | chart3 i j =>
    subst hm; subst ha1; subst ha2
    simp only [deformedChartC0_chart3, deformedChartC1_chart3, deformedChartC2_eq_one,
      alg.map_one, alg.map_neg]
    linear_combination hq

private theorem universalChartNormGen_rel2 (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    deltaToReconChartAway k p hp c (deformedChartC0 (DeltaCoordRing k p) c) +
      deltaToReconChartAway k p hp c (deformedChartC1 (DeltaCoordRing k p) c) *
        (universalChartNormGen k p hp c 0 *
          ∏ t : Fin (deformedChartDegN p c),
            (universalChartNormGen k p hp c 0 * universalChartNormGen k p hp c 1 -
              deltaToReconChartAway k p hp c
                (deformedChartAlpha (deltaUniversalParams k p) c t))) +
      deltaToReconChartAway k p hp c (deformedChartC2 (DeltaCoordRing k p) c) *
        (universalChartNormGen k p hp c 2 *
          ∏ t : Fin (deformedChartDegM p c),
            (universalChartNormGen k p hp c 2 * universalChartNormGen k p hp c 3 -
              deltaToReconChartAway k p hp c
                (deformedChartBeta (deltaUniversalParams k p) c t))) = 0 := by
  let Q : Fin 3 → reconChartAway k p hp c :=
    fun s ↦ ∏ j : Fin (p s), reconNormArrow k p hp c (.inl ⟨s, j⟩)
  have hcan : Q 0 - Q 1 + Q 2 = 0 := reconNormArrow_canonicalRel k p hp c
  have hm : Q c.mainArm = 1 := reconNormArrow_downProd_mainArm k p hp c
  have ha1 := universalNormArrow_downProd_arm1 k p hp c
  have ha2 := universalNormArrow_downProd_arm2 k p hp c
  refine universalChartNormGen_rel2_aux c (deltaToReconChartAway k p hp c).toRingHom
    (Q 0) (Q 1) (Q 2) _ _ hcan ?_ ?_ ?_
  · cases c <;> exact hm
  · cases c <;> exact ha1
  · cases c <;> exact ha2

private noncomputable def universalReconFwdSemiInv (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    reconSemiInvRing k p hp →ₐ[k]
      deformedChartModelRing (DeltaCoordRing k p) p (deltaUniversalParams k p) c :=
  (deformedChartEvalMathscrR k (DeltaCoordRing k p) (deltaUniversalParams k p) c).comp
    (reconSemiInvRing k p hp).val

private theorem universalReconFwdSemiInv_chartSection (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    universalReconFwdSemiInv k p hp c (chartSectionRecon k p hp c) = 1 :=
  deformedChartEvalRep_chartSectionPoly k (DeltaCoordRing k p) hp (deltaUniversalParams k p) c

private theorem unit_pow_inv_val_eq_one_univ {R : Type*} [CommRing R] {x : R} (hx : x = 1)
    {h : IsUnit x} (n : ℕ) : (((h.unit ^ n)⁻¹ : Rˣ) : R) = 1 := by
  rw [Units.val_eq_one, inv_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
    h.unit_spec, hx, one_pow]

private noncomputable def universalReconFwdHom (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    reconChartAway k p hp c →ₐ[k]
      deformedChartModelRing (DeltaCoordRing k p) p (deltaUniversalParams k p) c :=
  let ev := universalReconFwdSemiInv k p hp c
  have hev : IsUnit (ev (chartSectionRecon k p hp c)) := by
    rw [universalReconFwdSemiInv_chartSection]
    exact isUnit_one
  { HomogeneousLocalization.Away.lift (reconSemiInvGrading k p hp) ev.toRingHom hev with
    commutes' r := by
      change HomogeneousLocalization.Away.lift (reconSemiInvGrading k p hp) ev.toRingHom hev
          (algebraMap ↥(reconSemiInvGrading k p hp 0) (reconChartAway k p hp c)
            (algebraMap k ↥(reconSemiInvGrading k p hp 0) r)) =
        algebraMap k _ r
      rw [HomogeneousLocalization.Away.lift_algebraMap]
      exact ev.commutes r }

private theorem universalReconFwdHom_delta (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (g : DeltaCoordRing k p) :
    universalReconFwdHom k p hp c (deltaToReconChartAway k p hp c g) =
      algebraMap (DeltaCoordRing k p)
        (deformedChartModelRing (DeltaCoordRing k p) p (deltaUniversalParams k p) c) g := by
  let _ := gradedAlgebraMathscrR k p hp
  have hev : IsUnit (universalReconFwdSemiInv k p hp c (chartSectionRecon k p hp c)) := by
    rw [universalReconFwdSemiInv_chartSection]; exact isUnit_one
  change HomogeneousLocalization.Away.lift (reconSemiInvGrading k p hp)
      (universalReconFwdSemiInv k p hp c).toRingHom hev
      (algebraMap ↥(reconSemiInvGrading k p hp 0) (reconChartAway k p hp c)
        ((reconSemiInvGradingZeroEquiv k p hp).symm (piComorphism k p hp g))) = _
  rw [HomogeneousLocalization.Away.lift_algebraMap]
  exact deformedChartEvalMathscrR_universal_piToMathscrR k hp c g

private theorem universalReconFwdHom_reconNormArrow (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (e : DoubledArrow p) :
    universalReconFwdHom k p hp c (reconNormArrow k p hp c e) =
      deformedChartArrowVal (DeltaCoordRing k p) (deltaUniversalParams k p) c e := by
  have hev_eq := universalReconFwdSemiInv_chartSection k p hp c
  have hev : IsUnit (universalReconFwdSemiInv k p hp c (chartSectionRecon k p hp c)) := by
    rw [hev_eq]; exact isUnit_one
  change HomogeneousLocalization.Away.lift (reconSemiInvGrading k p hp)
      (universalReconFwdSemiInv k p hp c).toRingHom hev (reconNormArrow k p hp c e) = _
  rw [reconNormArrow_def, HomogeneousLocalization.Away.lift_mk]
  have hcof :
      deformedChartEvalRep k (DeltaCoordRing k p) (deltaUniversalParams k p) c
        (undeformedChartCofactor k p hp c (doubledArrowHead p e)) = 1 := by
    rw [undeformedChartCofactor_def, map_prod]
    exact Finset.prod_eq_one fun w _ ↦
      deformedChartEvalRep_chartTreeVertexPoly k (DeltaCoordRing k p) hp (deltaUniversalParams k p)
        c w
  change deformedChartEvalRep k (DeltaCoordRing k p) (deltaUniversalParams k p) c
      (chartTreeVertexPoly k p hp c (doubledArrowTail p e) * MvPolynomial.X e *
        undeformedChartCofactor k p hp c (doubledArrowHead p e)) * _ = _
  rw [unit_pow_inv_val_eq_one_univ hev_eq 1, mul_one, map_mul, map_mul,
    deformedChartEvalRep_chartTreeVertexPoly, hcof, one_mul, mul_one,
    deformedChartEvalRep_X]

private noncomputable def universalReconBwdPolyHom (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    MvPolynomial (Fin 4) (DeltaCoordRing k p) →ₐ[k] reconChartAway k p hp c :=
  MvPolynomial.aevalTower (deltaToReconChartAway k p hp c) (universalChartNormGen k p hp c)

private theorem universalReconBwdPolyHom_X (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (i : Fin 4) :
    (universalReconBwdPolyHom k p hp c).toRingHom (MvPolynomial.X i) =
      universalChartNormGen k p hp c i :=
  MvPolynomial.aevalTower_X _ _ i

private theorem universalReconBwdPolyHom_C (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (g : DeltaCoordRing k p) :
    (universalReconBwdPolyHom k p hp c).toRingHom (MvPolynomial.C g) =
      deltaToReconChartAway k p hp c g :=
  MvPolynomial.aevalTower_C _ _ g

private theorem universalReconBwdPolyHom_rel1 (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    (universalReconBwdPolyHom k p hp c).toRingHom
        (deformedRel1 (DeltaCoordRing k p) (deformedChartAlpha0 (deltaUniversalParams k p) c)) =
      0 := by
  let bwd := (universalReconBwdPolyHom k p hp c).toRingHom
  change bwd (deformedRel1 (DeltaCoordRing k p) _) = 0
  rw [deformedRel1_def, bwd.map_add, bwd.map_sub, bwd.map_mul, bwd.map_mul,
    universalReconBwdPolyHom_X, universalReconBwdPolyHom_X, universalReconBwdPolyHom_X,
    universalReconBwdPolyHom_X, universalReconBwdPolyHom_C]
  exact universalChartNormGen_rel1 k p hp c

private theorem universalReconBwdPolyHom_add (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (x y : MvPolynomial (Fin 4) (DeltaCoordRing k p)) :
    (universalReconBwdPolyHom k p hp c).toRingHom (x + y) =
      (universalReconBwdPolyHom k p hp c).toRingHom x +
        (universalReconBwdPolyHom k p hp c).toRingHom y :=
  (universalReconBwdPolyHom k p hp c).toRingHom.map_add x y

private theorem universalReconBwdPolyHom_sub (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (x y : MvPolynomial (Fin 4) (DeltaCoordRing k p)) :
    (universalReconBwdPolyHom k p hp c).toRingHom (x - y) =
      (universalReconBwdPolyHom k p hp c).toRingHom x -
        (universalReconBwdPolyHom k p hp c).toRingHom y :=
  (universalReconBwdPolyHom k p hp c).toRingHom.map_sub x y

private theorem universalReconBwdPolyHom_mul (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (x y : MvPolynomial (Fin 4) (DeltaCoordRing k p)) :
    (universalReconBwdPolyHom k p hp c).toRingHom (x * y) =
      (universalReconBwdPolyHom k p hp c).toRingHom x *
        (universalReconBwdPolyHom k p hp c).toRingHom y :=
  (universalReconBwdPolyHom k p hp c).toRingHom.map_mul x y

private theorem universalReconBwdPolyHom_prod (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) {ι : Type} (s : Finset ι)
    (g : ι → MvPolynomial (Fin 4) (DeltaCoordRing k p)) :
    (universalReconBwdPolyHom k p hp c).toRingHom (∏ i ∈ s, g i) =
      ∏ i ∈ s, (universalReconBwdPolyHom k p hp c).toRingHom (g i) :=
  map_prod (universalReconBwdPolyHom k p hp c).toRingHom g s

private theorem universalReconBwdPolyHom_rel2 (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    (universalReconBwdPolyHom k p hp c).toRingHom
        (deformedChartRel2 (DeltaCoordRing k p) (deformedChartC0 (DeltaCoordRing k p) c)
          (deformedChartC1 (DeltaCoordRing k p) c) (deformedChartC2 (DeltaCoordRing k p) c)
          (deformedChartDegN p c) (deformedChartDegM p c)
          (deformedChartAlpha (deltaUniversalParams k p) c)
          (deformedChartBeta (deltaUniversalParams k p) c)) = 0 := by
  let bwd := (universalReconBwdPolyHom k p hp c).toRingHom
  have hprod1 :
      bwd (∏ i : Fin (deformedChartDegN p c),
            (MvPolynomial.X 0 * MvPolynomial.X 1 -
              MvPolynomial.C (deformedChartAlpha (deltaUniversalParams k p) c i))) =
        ∏ i : Fin (deformedChartDegN p c),
          (universalChartNormGen k p hp c 0 * universalChartNormGen k p hp c 1 -
            deltaToReconChartAway k p hp c
              (deformedChartAlpha (deltaUniversalParams k p) c i)) :=
    (map_prod bwd _ Finset.univ).trans (Finset.prod_congr rfl fun i _ ↦
      (bwd.map_sub _ _).trans (congrArg₂ (· - ·)
        ((bwd.map_mul _ _).trans (congrArg₂ (· * ·)
          (universalReconBwdPolyHom_X k p hp c 0) (universalReconBwdPolyHom_X k p hp c 1)))
        (universalReconBwdPolyHom_C k p hp c _)))
  have hprod2 :
      bwd (∏ j : Fin (deformedChartDegM p c),
            (MvPolynomial.X 2 * MvPolynomial.X 3 -
              MvPolynomial.C (deformedChartBeta (deltaUniversalParams k p) c j))) =
        ∏ j : Fin (deformedChartDegM p c),
          (universalChartNormGen k p hp c 2 * universalChartNormGen k p hp c 3 -
            deltaToReconChartAway k p hp c
              (deformedChartBeta (deltaUniversalParams k p) c j)) :=
    (map_prod bwd _ Finset.univ).trans (Finset.prod_congr rfl fun j _ ↦
      (bwd.map_sub _ _).trans (congrArg₂ (· - ·)
        ((bwd.map_mul _ _).trans (congrArg₂ (· * ·)
          (universalReconBwdPolyHom_X k p hp c 2) (universalReconBwdPolyHom_X k p hp c 3)))
        (universalReconBwdPolyHom_C k p hp c _)))
  change bwd (deformedChartRel2 (DeltaCoordRing k p) _ _ _ _ _ _ _) = 0
  rw [deformedChartRel2_def, bwd.map_add, bwd.map_add, bwd.map_mul, bwd.map_mul, bwd.map_mul,
    bwd.map_mul, hprod1, hprod2, universalReconBwdPolyHom_C, universalReconBwdPolyHom_C,
    universalReconBwdPolyHom_C, universalReconBwdPolyHom_X, universalReconBwdPolyHom_X]
  exact universalChartNormGen_rel2 k p hp c

private noncomputable def universalReconBwdHom (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    deformedChartModelRing (DeltaCoordRing k p) p (deltaUniversalParams k p) c →ₐ[k]
      reconChartAway k p hp c :=
  Ideal.Quotient.liftₐ (deformedChartIdeal (DeltaCoordRing k p) p (deltaUniversalParams k p) c)
    (universalReconBwdPolyHom k p hp c) fun f hf ↦ by
      change f ∈ RingHom.ker (universalReconBwdPolyHom k p hp c).toRingHom
      refine (Ideal.span_le.mpr ?_) hf
      rintro g (rfl | rfl)
      · exact universalReconBwdPolyHom_rel1 k p hp c
      · exact universalReconBwdPolyHom_rel2 k p hp c

private theorem universalReconBwdHom_algebraMap (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (g : DeltaCoordRing k p) :
    universalReconBwdHom k p hp c
        (Ideal.Quotient.mk
          (deformedChartIdeal (DeltaCoordRing k p) p (deltaUniversalParams k p) c)
          (MvPolynomial.C g)) =
      deltaToReconChartAway k p hp c g :=
  MvPolynomial.aevalTower_C (deltaToReconChartAway k p hp c) (universalChartNormGen k p hp c) g

private theorem universalReconBwdHom_deltaAlgebraMap (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (g : DeltaCoordRing k p) :
    (universalReconBwdHom k p hp c).toRingHom
        (algebraMap (DeltaCoordRing k p)
          (deformedChartModelRing (DeltaCoordRing k p) p (deltaUniversalParams k p) c) g) =
      deltaToReconChartAway k p hp c g :=
  universalReconBwdHom_algebraMap k p hp c g

private theorem universalReconBwdHom_X (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (i : Fin 4) :
    universalReconBwdHom k p hp c
        (Ideal.Quotient.mk
          (deformedChartIdeal (DeltaCoordRing k p) p (deltaUniversalParams k p) c)
          (MvPolynomial.X i)) =
      universalChartNormGen k p hp c i :=
  MvPolynomial.aevalTower_X (deltaToReconChartAway k p hp c) (universalChartNormGen k p hp c) i

private theorem universalReconFwdHom_add (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (x y : reconChartAway k p hp c) :
    universalReconFwdHom k p hp c (x + y) =
      universalReconFwdHom k p hp c x + universalReconFwdHom k p hp c y :=
  (universalReconFwdHom k p hp c).toRingHom.map_add x y

private theorem universalReconFwdHom_mul (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (x y : reconChartAway k p hp c) :
    universalReconFwdHom k p hp c (x * y) =
      universalReconFwdHom k p hp c x * universalReconFwdHom k p hp c y :=
  (universalReconFwdHom k p hp c).toRingHom.map_mul x y

private theorem universalReconFwdHom_algebraMap (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (r : k) :
    universalReconFwdHom k p hp c (algebraMap k (reconChartAway k p hp c) r) =
      algebraMap k
        (deformedChartModelRing (DeltaCoordRing k p) p (deltaUniversalParams k p) c) r :=
  (universalReconFwdHom k p hp c).commutes r

private theorem universalReconBwdHom_add (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p)
    (x y : deformedChartModelRing (DeltaCoordRing k p) p (deltaUniversalParams k p) c) :
    universalReconBwdHom k p hp c (x + y) =
      universalReconBwdHom k p hp c x + universalReconBwdHom k p hp c y :=
  (universalReconBwdHom k p hp c).toRingHom.map_add x y

private theorem universalReconBwdHom_mul (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p)
    (x y : deformedChartModelRing (DeltaCoordRing k p) p (deltaUniversalParams k p) c) :
    universalReconBwdHom k p hp c (x * y) =
      universalReconBwdHom k p hp c x * universalReconBwdHom k p hp c y :=
  (universalReconBwdHom k p hp c).toRingHom.map_mul x y

private theorem universalReconBwdHom_kAlgebraMap (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (r : k) :
    universalReconBwdHom k p hp c
        (algebraMap k
          (deformedChartModelRing (DeltaCoordRing k p) p (deltaUniversalParams k p) c) r) =
      algebraMap k (reconChartAway k p hp c) r :=
  (universalReconBwdHom k p hp c).commutes r

private theorem universalRecon_rightInv (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    (universalReconFwdHom k p hp c).comp (universalReconBwdHom k p hp c) =
      AlgHom.id k (deformedChartModelRing (DeltaCoordRing k p) p (deltaUniversalParams k p) c) := by
  apply Ideal.Quotient.algHom_ext
  apply AlgHom.ext
  intro P
  change universalReconFwdHom k p hp c
      (universalReconBwdHom k p hp c (Ideal.Quotient.mk _ P)) = Ideal.Quotient.mk _ P
  induction P using MvPolynomial.induction_on with
  | C g =>
    exact (congrArg (universalReconFwdHom k p hp c)
      (universalReconBwdHom_algebraMap k p hp c g)).trans
      (universalReconFwdHom_delta k p hp c g)
  | add f g ihf ihg =>
    have hadd1 :
        Ideal.Quotient.mk
            (deformedChartIdeal (DeltaCoordRing k p) p (deltaUniversalParams k p) c)
            (f + g) =
          Ideal.Quotient.mk _ f + Ideal.Quotient.mk _ g :=
      map_add (Ideal.Quotient.mk _) f g
    refine (congrArg (fun u ↦
        universalReconFwdHom k p hp c (universalReconBwdHom k p hp c u)) hadd1).trans ?_
    refine (congrArg (universalReconFwdHom k p hp c)
      (universalReconBwdHom_add k p hp c _ _)).trans ?_
    exact (universalReconFwdHom_add k p hp c _ _).trans
      ((congrArg₂ (· + ·) ihf ihg).trans hadd1.symm)
  | mul_X f i ihf =>
    have hmul1 :
        Ideal.Quotient.mk
            (deformedChartIdeal (DeltaCoordRing k p) p (deltaUniversalParams k p) c)
            (f * MvPolynomial.X i) =
          Ideal.Quotient.mk _ f * Ideal.Quotient.mk _ (MvPolynomial.X i) :=
      map_mul (Ideal.Quotient.mk _) f (MvPolynomial.X i)
    have hX :
        universalReconFwdHom k p hp c
            (universalReconBwdHom k p hp c (Ideal.Quotient.mk _ (MvPolynomial.X i))) =
          Ideal.Quotient.mk _ (MvPolynomial.X i) :=
      (congrArg (universalReconFwdHom k p hp c)
        (universalReconBwdHom_X k p hp c i)).trans
        ((universalReconFwdHom_reconNormArrow k p hp c (deformedChartGenArrow c i)).trans
          (deformedChartArrowVal_genArrow (DeltaCoordRing k p) (deltaUniversalParams k p) c i))
    refine (congrArg (fun u ↦
        universalReconFwdHom k p hp c (universalReconBwdHom k p hp c u)) hmul1).trans ?_
    refine (congrArg (universalReconFwdHom k p hp c)
      (universalReconBwdHom_mul k p hp c _ _)).trans ?_
    exact (universalReconFwdHom_mul k p hp c _ _).trans
      ((congrArg₂ (· * ·) ihf hX).trans hmul1.symm)

private theorem universalReconBwd_twoCycleZero (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (s : Fin 3) :
    (universalReconBwdHom k p hp c).toRingHom
        (deformedChartTwoCycleZeroVal (DeltaCoordRing k p) (deltaUniversalParams k p) c s) =
      reconChartTwoCycleElem k p hp c s ⟨0, hp s⟩ := by
  let bwd := (universalReconBwdHom k p hp c).toRingHom
  let δ := (deltaToReconChartAway k p hp c).toRingHom
  have hbx : ∀ i : Fin 4,
      bwd (deformedChartX (DeltaCoordRing k p) (deltaUniversalParams k p) c i) =
        universalChartNormGen k p hp c i :=
    fun i ↦ MvPolynomial.aevalTower_X _ _ i
  have hbalg : ∀ g : DeltaCoordRing k p,
      bwd (algebraMap (DeltaCoordRing k p) _ g) = δ g :=
    universalReconBwdHom_deltaAlgebraMap k p hp c
  have hc1 := (reconChartTwoCycleElem_cut1 k p hp c).symm.trans
    (reconChartTwoCycleElem_eq_zero_sub_prefix k p hp c (deformedChartArm1 c) (deformedChartCut1 c))
  have hc2 := (reconChartTwoCycleElem_cut2 k p hp c).symm.trans
    (reconChartTwoCycleElem_eq_zero_sub_prefix k p hp c (deformedChartArm2 c) (deformedChartCut2 c))
  have ha :
      reconChartTwoCycleElem k p hp c 1 ⟨0, hp 1⟩ -
          reconChartTwoCycleElem k p hp c 0 ⟨0, hp 0⟩ = δ (MvPolynomial.X .a) :=
    (deltaToReconChartAway_X_a k p hp c).symm
  have hb :
      reconChartTwoCycleElem k p hp c 1 ⟨0, hp 1⟩ -
          reconChartTwoCycleElem k p hp c 2 ⟨0, hp 2⟩ = δ (MvPolynomial.X .b) :=
    (deltaToReconChartAway_X_b k p hp c).symm
  have hadd_sub : ∀ {R : Type u} [CommRing R] (u p₀ x : R), x = u - p₀ → x + p₀ = u := by
    intro R _ u p₀ x hx; rw [hx, sub_add_cancel]
  have hshift_neg : ∀ {R : Type u} [CommRing R] (u v p₀ d x : R),
      x = u - p₀ → u - v = d → x + (p₀ + -d) = v := by
    intro R _ u v p₀ d x hx hd; rw [hx, ← hd]; ring
  have hshift_pos : ∀ {R : Type u} [CommRing R] (u v p₀ d x : R),
      x = u - p₀ → v - u = d → x + (p₀ + d) = v := by
    intro R _ u v p₀ d x hx hd; rw [hx, ← hd]; ring
  change bwd (deformedChartTwoCycleZeroVal (DeltaCoordRing k p) (deltaUniversalParams k p) c s) = _
  rcases deformedChartArm_trichotomy c s with rfl | rfl | rfl
  · refine (congrArg bwd (deformedChartTwoCycleZeroVal_mainArm (DeltaCoordRing k p)
      (deltaUniversalParams k p) c)).trans ?_
    cases c with
    | chart1 i j =>
      dsimp only
      rw [bwd.map_add, bwd.map_mul, hbx 0, hbx 1, hbalg, δ.map_add, deltaUniversalParams_a,
        δ.map_neg]
      exact hshift_neg _ _ _ _ _ hc1 ha
    | chart2 i j =>
      dsimp only
      rw [bwd.map_add, bwd.map_mul, hbx 0, hbx 1, hbalg, δ.map_add, deltaUniversalParams_a]
      exact hshift_pos _ _ _ _ _ hc1 ha
    | chart3 i j =>
      dsimp only
      rw [bwd.map_add, bwd.map_mul, hbx 0, hbx 1, hbalg, δ.map_add, deltaUniversalParams_b,
        δ.map_neg]
      exact hshift_neg _ _ _ _ _ hc1 hb
  · refine (congrArg bwd (deformedChartTwoCycleZeroVal_arm1 (DeltaCoordRing k p)
      (deltaUniversalParams k p) c)).trans ?_
    rw [bwd.map_add, bwd.map_mul, hbx 0, hbx 1, hbalg]
    exact hadd_sub _ _ _ hc1
  · refine (congrArg bwd (deformedChartTwoCycleZeroVal_arm2 (DeltaCoordRing k p)
      (deltaUniversalParams k p) c)).trans ?_
    rw [bwd.map_add, bwd.map_mul, hbx 2, hbx 3, hbalg]
    exact hadd_sub _ _ _ hc2

private theorem universalReconBwd_twoCycle (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (s : Fin 3) (r : Fin (p s)) :
    (universalReconBwdHom k p hp c).toRingHom
        (deformedChartTwoCycleVal (DeltaCoordRing k p) (deltaUniversalParams k p) c s r.1) =
      reconChartTwoCycleElem k p hp c s r := by
  let bwd := (universalReconBwdHom k p hp c).toRingHom
  change bwd (deformedChartTwoCycleZeroVal _ _ c s -
    algebraMap (DeltaCoordRing k p) _
      (deformedArmPrefixSum (DeltaCoordRing k p) (deltaUniversalParams k p) s r.1)) = _
  have hz := universalReconBwd_twoCycleZero k p hp c s
  have ha := universalReconBwdHom_deltaAlgebraMap k p hp c
    (deformedArmPrefixSum (DeltaCoordRing k p) (deltaUniversalParams k p) s r.1)
  exact (bwd.map_sub _ _).trans ((congrArg₂ (· - ·) hz ha).trans
    (reconChartTwoCycleElem_eq_zero_sub_prefix k p hp c s r).symm)

private theorem universalReconBwd_arrowVal_inl (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (s : Fin 3) (r : Fin (p s)) :
    (universalReconBwdHom k p hp c).toRingHom
        (deformedChartArrowVal (DeltaCoordRing k p) (deltaUniversalParams k p) c (.inl ⟨s, r⟩)) =
      reconNormArrow k p hp c (.inl ⟨s, r⟩) := by
  let bwd := (universalReconBwdHom k p hp c).toRingHom
  have hbx : ∀ i : Fin 4,
      bwd (deformedChartX (DeltaCoordRing k p) (deltaUniversalParams k p) c i) =
        universalChartNormGen k p hp c i :=
    fun i ↦ MvPolynomial.aevalTower_X _ _ i
  rcases lt_trichotomy r.1 (c.cutIdx s) with hlt | heq | hgt
  · have htr : (.inl ⟨s, r⟩ : DoubledArrow p) ∈ chartTreeArrows p c := by
      rw [mem_chartTreeArrows_inl]; exact hlt
    exact ((congrArg bwd (deformedChartArrowVal_tree _ _ c htr)).trans bwd.map_one).trans
      (reconNormArrow_of_mem_chartTreeArrows k p hp c htr).symm
  · have hsne : s ≠ c.mainArm := by
      rintro rfl; rw [ChartIndex.cutIdx_mainArm] at heq; exact absurd heq (Nat.ne_of_lt r.isLt)
    rcases deformedChartArm_trichotomy c s with rfl | rfl | rfl
    · exact (hsne rfl).elim
    · have hr : r = deformedChartCut1 c := Fin.ext (heq.trans (deformedChartCut1_val c))
      subst hr
      exact (congrArg bwd (deformedChartArrowVal_genArrow _ _ c 0)).trans (hbx 0)
    · have hr : r = deformedChartCut2 c := Fin.ext (heq.trans (deformedChartCut2_val c))
      subst hr
      exact (congrArg bwd (deformedChartArrowVal_genArrow _ _ c 2)).trans (hbx 2)
  · have hav := deformedChartArrowVal_inl_of_gt (DeltaCoordRing k p) (deltaUniversalParams k p) c
      s r hgt
    have hup : reconNormArrow k p hp c (.inr ⟨s, r⟩) = 1 :=
      reconNormArrow_of_mem_chartTreeArrows k p hp c (by rw [mem_chartTreeArrows_inr]; exact hgt)
    have htc : reconNormArrow k p hp c (.inl ⟨s, r⟩) = reconChartTwoCycleElem k p hp c s r :=
      (mul_one _).symm.trans ((congrArg (_ * ·) hup.symm).trans
        (reconNormArrow_twoCycle_eq k p hp c s r))
    exact (congrArg bwd hav).trans ((universalReconBwd_twoCycle k p hp c s r).trans htc.symm)

private theorem universalReconBwd_arrowVal_inr (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (s : Fin 3) (r : Fin (p s)) :
    (universalReconBwdHom k p hp c).toRingHom
        (deformedChartArrowVal (DeltaCoordRing k p) (deltaUniversalParams k p) c (.inr ⟨s, r⟩)) =
      reconNormArrow k p hp c (.inr ⟨s, r⟩) := by
  let bwd := (universalReconBwdHom k p hp c).toRingHom
  have hbx : ∀ i : Fin 4,
      bwd (deformedChartX (DeltaCoordRing k p) (deltaUniversalParams k p) c i) =
        universalChartNormGen k p hp c i :=
    fun i ↦ MvPolynomial.aevalTower_X _ _ i
  rcases lt_trichotomy r.1 (c.cutIdx s) with hlt | heq | hgt
  · have hav := deformedChartArrowVal_inr_of_lt (DeltaCoordRing k p) (deltaUniversalParams k p) c
      s r hlt
    have hdn : reconNormArrow k p hp c (.inl ⟨s, r⟩) = 1 :=
      reconNormArrow_of_mem_chartTreeArrows k p hp c (by rw [mem_chartTreeArrows_inl]; exact hlt)
    have htc : reconNormArrow k p hp c (.inr ⟨s, r⟩) = reconChartTwoCycleElem k p hp c s r :=
      (one_mul _).symm.trans ((congrArg (· * _) hdn.symm).trans
        (reconNormArrow_twoCycle_eq k p hp c s r))
    exact (congrArg bwd hav).trans ((universalReconBwd_twoCycle k p hp c s r).trans htc.symm)
  · have hsne : s ≠ c.mainArm := by
      rintro rfl; rw [ChartIndex.cutIdx_mainArm] at heq; exact absurd heq (Nat.ne_of_lt r.isLt)
    rcases deformedChartArm_trichotomy c s with rfl | rfl | rfl
    · exact (hsne rfl).elim
    · have hr : r = deformedChartCut1 c := Fin.ext (heq.trans (deformedChartCut1_val c))
      subst hr
      exact (congrArg bwd (deformedChartArrowVal_genArrow _ _ c 1)).trans (hbx 1)
    · have hr : r = deformedChartCut2 c := Fin.ext (heq.trans (deformedChartCut2_val c))
      subst hr
      exact (congrArg bwd (deformedChartArrowVal_genArrow _ _ c 3)).trans (hbx 3)
  · have htr : (.inr ⟨s, r⟩ : DoubledArrow p) ∈ chartTreeArrows p c := by
      rw [mem_chartTreeArrows_inr]; exact hgt
    exact ((congrArg bwd (deformedChartArrowVal_tree _ _ c htr)).trans bwd.map_one).trans
      (reconNormArrow_of_mem_chartTreeArrows k p hp c htr).symm

private theorem universalReconBwd_fwd_reconNormArrow (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (e : DoubledArrow p) :
    universalReconBwdHom k p hp c
        (universalReconFwdHom k p hp c (reconNormArrow k p hp c e)) =
      reconNormArrow k p hp c e := by
  refine (congrArg (universalReconBwdHom k p hp c)
    (universalReconFwdHom_reconNormArrow k p hp c e)).trans ?_
  rcases e with ⟨s, r⟩ | ⟨s, r⟩
  · exact universalReconBwd_arrowVal_inl k p hp c s r
  · exact universalReconBwd_arrowVal_inr k p hp c s r

private theorem universalRecon_bwd_fwd_zero (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    universalReconBwdHom k p hp c (universalReconFwdHom k p hp c 0) = 0 :=
  (congrArg (universalReconBwdHom k p hp c)
    (universalReconFwdHom k p hp c).toRingHom.map_zero).trans
    (universalReconBwdHom k p hp c).toRingHom.map_zero

private theorem universalRecon_bwd_fwd_one (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    universalReconBwdHom k p hp c (universalReconFwdHom k p hp c 1) = 1 :=
  (congrArg (universalReconBwdHom k p hp c)
    (universalReconFwdHom k p hp c).toRingHom.map_one).trans
    (universalReconBwdHom k p hp c).toRingHom.map_one

private theorem universalRecon_bwd_fwd_add (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) {x₁ x₂ : reconChartAway k p hp c}
    (h₁ : universalReconBwdHom k p hp c (universalReconFwdHom k p hp c x₁) = x₁)
    (h₂ : universalReconBwdHom k p hp c (universalReconFwdHom k p hp c x₂) = x₂) :
    universalReconBwdHom k p hp c (universalReconFwdHom k p hp c (x₁ + x₂)) = x₁ + x₂ :=
  (congrArg (universalReconBwdHom k p hp c)
    (universalReconFwdHom_add k p hp c x₁ x₂)).trans
    ((universalReconBwdHom_add k p hp c _ _).trans (congrArg₂ (· + ·) h₁ h₂))

private theorem universalRecon_bwd_fwd_mul (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) {x₁ x₂ : reconChartAway k p hp c}
    (h₁ : universalReconBwdHom k p hp c (universalReconFwdHom k p hp c x₁) = x₁)
    (h₂ : universalReconBwdHom k p hp c (universalReconFwdHom k p hp c x₂) = x₂) :
    universalReconBwdHom k p hp c (universalReconFwdHom k p hp c (x₁ * x₂)) = x₁ * x₂ :=
  (congrArg (universalReconBwdHom k p hp c)
    (universalReconFwdHom_mul k p hp c x₁ x₂)).trans
    ((universalReconBwdHom_mul k p hp c _ _).trans (congrArg₂ (· * ·) h₁ h₂))

private theorem universalRecon_bwd_fwd_pow (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (x : reconChartAway k p hp c)
    (hx : universalReconBwdHom k p hp c (universalReconFwdHom k p hp c x) = x) (m : ℕ) :
    universalReconBwdHom k p hp c (universalReconFwdHom k p hp c (x ^ m)) = x ^ m :=
  (congrArg (universalReconBwdHom k p hp c)
    ((universalReconFwdHom k p hp c).toRingHom.map_pow x m)).trans
    (((universalReconBwdHom k p hp c).toRingHom.map_pow _ m).trans (congrArg (· ^ m) hx))

private theorem universalRecon_bwd_fwd_prod (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) {ι : Type} (s : Finset ι)
    (g : ι → reconChartAway k p hp c)
    (hg : ∀ i ∈ s, universalReconBwdHom k p hp c (universalReconFwdHom k p hp c (g i)) = g i) :
    universalReconBwdHom k p hp c (universalReconFwdHom k p hp c (∏ i ∈ s, g i)) =
      ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h1 : (∏ i ∈ ∅, g i) = 1 := Finset.prod_empty
    refine (congrArg (fun u ↦ universalReconBwdHom k p hp c
      (universalReconFwdHom k p hp c u)) h1).trans ?_
    exact (universalRecon_bwd_fwd_one k p hp c).trans h1.symm
  | insert a s ha ih =>
    have hins : (∏ i ∈ insert a s, g i) = g a * ∏ i ∈ s, g i := Finset.prod_insert ha
    have ha_mem := hg a (Finset.mem_insert_self a s)
    have hs_mem := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    refine (congrArg (fun u ↦ universalReconBwdHom k p hp c
      (universalReconFwdHom k p hp c u)) hins).trans ?_
    exact (universalRecon_bwd_fwd_mul k p hp c ha_mem hs_mem).trans hins.symm

private noncomputable def reconAwayMkUniv (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (n : ℕ) (P : repCoordRing k p)
    (hP : P.IsWeightedHomogeneous (arrowWeight p) (n • kingWeight p)) :
    reconChartAway k p hp c :=
  HomogeneousLocalization.Away.mk (reconSemiInvGrading k p hp)
    (chartSectionRecon_mem_one k p hp c) n (reconSemiInvMk k hp hP)
    (by rw [smul_eq_mul, mul_one]; exact reconSemiInvMk_mem k hp hP)

private theorem reconAwayUniv_smul_mk_monomial (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (n : ℕ) (d : DoubledArrow p →₀ ℕ) (r : k)
    (hmon1 : (MvPolynomial.monomial d (1 : k) : repCoordRing k p).IsWeightedHomogeneous
      (arrowWeight p) (n • kingWeight p))
    (hmonR : (MvPolynomial.monomial d r : repCoordRing k p).IsWeightedHomogeneous
      (arrowWeight p) (n • kingWeight p)) :
    algebraMap k (reconChartAway k p hp c) r *
        HomogeneousLocalization.Away.mk (reconSemiInvGrading k p hp)
          (chartSectionRecon_mem_one k p hp c) n
          (reconSemiInvMk k hp hmon1)
          (by rw [smul_eq_mul, mul_one]; exact reconSemiInvMk_mem k hp hmon1) =
      reconAwayMkUniv k p hp c n (MvPolynomial.monomial d r : repCoordRing k p) hmonR := by
  apply HomogeneousLocalization.val_injective
  rw [reconAwayMkUniv]
  refine (HomogeneousLocalization.val_mul _ _).trans ?_
  refine (congrArg₂ (· * ·) (HomogeneousLocalization.val_algebraMap _ _ r)
    (HomogeneousLocalization.Away.val_mk _ _ _ _ _)).trans ?_
  refine ((HomogeneousLocalization.Away.val_mk _ _ _ _ _).trans ?_).symm
  rw [IsScalarTower.algebraMap_apply k (reconSemiInvRing k p hp)
      (Localization (Submonoid.powers (chartSectionRecon k p hp c))),
    ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
  congr 1; apply Subtype.ext
  rw [Subalgebra.coe_mul, reconSemiInvMk_val, reconSemiInvMk_val,
    show (algebraMap k (reconSemiInvRing k p hp) r : mathscrR k p) =
      mathscrRMk k p (MvPolynomial.C r) from ((mathscrRMk k p).commutes r).symm,
    ← map_mul (mathscrRMk k p), MvPolynomial.C_mul_monomial, mul_one]

private theorem universalRecon_leftInv_mk (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (n : ℕ) (P : repCoordRing k p)
    (hP : P.IsWeightedHomogeneous (arrowWeight p) (n • kingWeight p)) :
    universalReconBwdHom k p hp c
        (universalReconFwdHom k p hp c (reconAwayMkUniv k p hp c n P hP)) =
      reconAwayMkUniv k p hp c n P hP := by
  induction hP using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
    have hzero :
        reconAwayMkUniv k p hp c n 0
          (MvPolynomial.isWeightedHomogeneous_zero k (arrowWeight p)
            (n • kingWeight p)) = 0 := by
      apply HomogeneousLocalization.val_injective
      rw [reconAwayMkUniv, HomogeneousLocalization.Away.val_mk,
        HomogeneousLocalization.val_zero]
      have h0 :
          reconSemiInvMk k hp (MvPolynomial.isWeightedHomogeneous_zero k (arrowWeight p)
            (n • kingWeight p)) = 0 := by apply Subtype.ext; simp
      rw [h0, Localization.mk_zero]
    refine (congrArg (fun u ↦ universalReconBwdHom k p hp c
      (universalReconFwdHom k p hp c u)) hzero).trans ?_
    exact (universalRecon_bwd_fwd_zero k p hp c).trans hzero.symm
  | add f g hf hg ihf ihg =>
    have hadd :
        reconAwayMkUniv k p hp c n (f + g) (hf.add hg) =
          reconAwayMkUniv k p hp c n f hf + reconAwayMkUniv k p hp c n g hg := by
      have hnum :
          reconSemiInvMk k hp (hf.add hg) = reconSemiInvMk k hp hf + reconSemiInvMk k hp hg := by
        apply Subtype.ext
        simp only [Subalgebra.coe_add, reconSemiInvMk_val, map_add (mathscrRMk k p)]
      apply HomogeneousLocalization.val_injective
      rw [reconAwayMkUniv, reconAwayMkUniv, reconAwayMkUniv,
        HomogeneousLocalization.val_add, HomogeneousLocalization.Away.val_mk,
        HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
        Localization.add_mk_self, hnum]
    refine (congrArg (fun u ↦ universalReconBwdHom k p hp c
      (universalReconFwdHom k p hp c u)) hadd).trans ?_
    exact (universalRecon_bwd_fwd_add k p hp c ihf ihg).trans hadd.symm
  | monomial d r hd =>
    have halg :
        universalReconBwdHom k p hp c
            (universalReconFwdHom k p hp c (algebraMap k (reconChartAway k p hp c) r)) =
          algebraMap k (reconChartAway k p hp c) r :=
      (congrArg (universalReconBwdHom k p hp c)
        (universalReconFwdHom_algebraMap k p hp c r)).trans
        (universalReconBwdHom_kAlgebraMap k p hp c r)
    have hprod :
        universalReconBwdHom k p hp c
            (universalReconFwdHom k p hp c (d.prod fun e m ↦ reconNormArrow k p hp c e ^ m)) =
          d.prod fun e m ↦ reconNormArrow k p hp c e ^ m :=
      universalRecon_bwd_fwd_prod k p hp c d.support
        (fun e ↦ reconNormArrow k p hp c e ^ d e) fun e _ ↦
        universalRecon_bwd_fwd_pow k p hp c (reconNormArrow k p hp c e)
          (universalReconBwd_fwd_reconNormArrow k p hp c e) (d e)
    have hmon1 := MvPolynomial.isWeightedHomogeneous_monomial (arrowWeight p) d (1 : k)
      (by simpa only [smul_eq_mul, mul_one] using hd)
    have hmonR := MvPolynomial.isWeightedHomogeneous_monomial (arrowWeight p) d r hd
    have hprod_eq := reconNormArrow_prod_monomial k p hp c d n hd
    have hmon_eq :
        reconAwayMkUniv k p hp c n (MvPolynomial.monomial d r : repCoordRing k p) hmonR =
          algebraMap k (reconChartAway k p hp c) r *
            (d.prod fun e m ↦ reconNormArrow k p hp c e ^ m) :=
      (reconAwayUniv_smul_mk_monomial k p hp c n d r hmon1 hmonR).symm.trans
        (congrArg (algebraMap k (reconChartAway k p hp c) r * ·) hprod_eq.symm)
    refine (congrArg (fun u ↦ universalReconBwdHom k p hp c
      (universalReconFwdHom k p hp c u)) hmon_eq).trans ?_
    exact (universalRecon_bwd_fwd_mul k p hp c halg hprod).trans hmon_eq.symm

private theorem reconAwayMkUniv_eq_awayMk (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (n : ℕ) (P : repCoordRing k p)
    (hP : P.IsWeightedHomogeneous (arrowWeight p) (n • kingWeight p))
    (a : reconSemiInvRing k p hp) (ha : a ∈ reconSemiInvGrading k p hp (n • 1))
    (hPeq : mathscrRMk k p P = (a : mathscrR k p)) :
    reconAwayMkUniv k p hp c n P hP =
      HomogeneousLocalization.Away.mk (reconSemiInvGrading k p hp)
        (chartSectionRecon_mem_one k p hp c) n a ha := by
  apply HomogeneousLocalization.val_injective
  rw [reconAwayMkUniv, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk]
  congr 1
  exact Subtype.ext hPeq

private theorem universalRecon_leftInv_of_eq (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) {x x' : reconChartAway k p hp c} (hx : x' = x)
    (hx' : universalReconBwdHom k p hp c (universalReconFwdHom k p hp c x') = x') :
    universalReconBwdHom k p hp c (universalReconFwdHom k p hp c x) = x := by
  subst hx
  exact hx'

private theorem exists_reconAwayMkUniv (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (x : reconChartAway k p hp c) :
    ∃ (n : ℕ) (P : repCoordRing k p)
      (hP : P.IsWeightedHomogeneous (arrowWeight p) (n • kingWeight p)),
      reconAwayMkUniv k p hp c n P hP = x := by
  obtain ⟨n, a, ha, hx⟩ :=
    HomogeneousLocalization.Away.mk_surjective (reconSemiInvGrading k p hp)
      (chartSectionRecon_mem_one k p hp c) x
  have ha' : (a : mathscrR k p) ∈ mathscrRGrading k p (n • kingWeight p) :=
    (mem_reconSemiInvGrading_iff k).mp (by rwa [smul_eq_mul, mul_one] at ha)
  obtain ⟨P, hP, hPeq⟩ := (mem_mathscrRGrading_iff k).mp ha'
  exact ⟨n, P, hP, (reconAwayMkUniv_eq_awayMk k p hp c n P hP a ha hPeq).trans hx⟩

private theorem universalRecon_leftInv_pt (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (x : reconChartAway k p hp c) :
    universalReconBwdHom k p hp c (universalReconFwdHom k p hp c x) = x := by
  obtain ⟨n, P, hP, hmk⟩ := exists_reconAwayMkUniv k p hp c x
  exact universalRecon_leftInv_of_eq k p hp c hmk (universalRecon_leftInv_mk k p hp c n P hP)

private theorem universalRecon_leftInv (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    (universalReconBwdHom k p hp c).comp (universalReconFwdHom k p hp c) =
      AlgHom.id k (reconChartAway k p hp c) :=
  AlgHom.ext (universalRecon_leftInv_pt k p hp c)

/-- Universal relative chart isomorphism: each standard chart ring `reconChartAway k p hp c` is
`k`-algebra isomorphic to the universal deformed chart model over `DeltaCoordRing k p`. -/
noncomputable def universalReconChart_algEquiv (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    reconChartAway k p hp c ≃ₐ[k]
      deformedChartModelRing (DeltaCoordRing k p) p (deltaUniversalParams k p) c :=
  AlgEquiv.ofAlgHom (universalReconFwdHom k p hp c) (universalReconBwdHom k p hp c)
    (universalRecon_rightInv k p hp c) (universalRecon_leftInv k p hp c)

/-- `universalReconChart_algEquiv` intertwines `deltaToReconChartAway` with the canonical
`DeltaCoordRing k p`-algebra structure on `deformedChartModelRing`. -/
theorem universalReconChart_algEquiv_deltaToReconChartAway (k : Type u) [CommRing k]
    (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (c : ChartIndex p) (g : DeltaCoordRing k p) :
    universalReconChart_algEquiv k p hp c (deltaToReconChartAway k p hp c g) =
      algebraMap (DeltaCoordRing k p)
        (deformedChartModelRing (DeltaCoordRing k p) p (deltaUniversalParams k p) c) g :=
  universalReconFwdHom_delta k p hp c g

/-- Each standard chart morphism
`Spec (reconChartAway k p hp c) ⟶ Spec (DeltaCoordRing k p)` is smooth of relative dimension `2`. -/
theorem smoothOfRelativeDimension_deltaToReconChartAway (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) :
    SmoothOfRelativeDimension 2
      (Spec.map (CommRingCat.ofHom (deltaToReconChartAway k p hp c).toRingHom)) := by
  have hsmooth := deformedChart_smoothOfRelativeDimension (DeltaCoordRing k p)
    (deformedChartC0 (DeltaCoordRing k p) c) (deformedChartC1 (DeltaCoordRing k p) c)
    (deformedChartC2 (DeltaCoordRing k p) c) (deformedChartC0_isUnit (DeltaCoordRing k p) c)
    (deformedChartDegN p c) (deformedChartDegM p c)
    (deformedChartAlpha0 (deltaUniversalParams k p) c)
    (deformedChartAlpha (deltaUniversalParams k p) c)
    (deformedChartBeta (deltaUniversalParams k p) c)
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{u} 2)] at hsmooth ⊢
  let e := (universalReconChart_algEquiv k p hp c).symm
  have hcomp :
      e.toRingHom.comp (algebraMap (DeltaCoordRing k p)
        (deformedChartModelRing (DeltaCoordRing k p) p (deltaUniversalParams k p) c)) =
      (deltaToReconChartAway k p hp c).toRingHom := RingHom.ext fun g ↦ by
    change e (algebraMap (DeltaCoordRing k p) _ g) = deltaToReconChartAway k p hp c g
    rw [← universalReconChart_algEquiv_deltaToReconChartAway k p hp c g,
      AlgEquiv.symm_apply_apply]
  rw [← hcomp]
  exact (HasRingHomProperty.isLocal_ringHomProperty
    (@SmoothOfRelativeDimension.{u} 2)).respectsIso.1 _ e.toRingEquiv hsmooth

end UniversalCharts

/-! ### Intended-Domain Complex Non-Vacuity Witness (`p = ![2, 2, 2]`) -/

public section WitnessTwoTwoTwo

/-- Explicit nonzero complex deformation parameters in `deltaSubspace ℂ ![2, 2, 2]`:
`arm s 0 = 1`, `a = 2`, `b = 3`, `A = -2`, `B = -3`. -/
def deformedWitnessParams : DeformParams ℂ (![2, 2, 2] : Fin 3 → ℕ) where
  arm _ _ := 1
  a := 2
  b := 3
  A := -2
  B := -3

/-- `deformedWitnessParams` belongs to `deltaSubspace ℂ ![2, 2, 2]`. -/
theorem deformedWitnessParams_mem_deltaSubspace :
    deformedWitnessParams ∈ deltaSubspace ℂ (![2, 2, 2] : Fin 3 → ℕ) := by
  rw [mem_deltaSubspace_iff, deltaEqOne_apply, deltaEqTwo_apply]
  dsimp only [deformedWitnessParams]
  have hs : ∀ s : Fin 3, (∑ _i : Fin ((![2, 2, 2] : Fin 3 → ℕ) s - 1), (1 : ℂ)) = 1 := by
    intro s
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    fin_cases s <;> norm_num
  rw [hs 0, hs 1, hs 2]
  norm_num

/-- `deformedWitnessParams` is nonzero. -/
theorem deformedWitnessParams_ne_zero :
    deformedWitnessParams ≠ (0 : DeformParams ℂ (![2, 2, 2] : Fin 3 → ℕ)) := by
  intro h
  have ha := congrArg DeformParams.a h
  change (2 : ℂ) = 0 at ha
  norm_num at ha

/-- Intended-domain witness: for `k = ℂ`, `p = ![2, 2, 2]`, and the nonzero complex parameter
`deformedWitnessParams ∈ deltaSubspace ℂ ![2, 2, 2]`, the deformed GIT moduli scheme
`moduliDeformed ℂ ![2, 2, 2] _ deformedWitnessParams` is smooth of relative dimension `2`,
has topological Krull dimension `2`, and is nonempty. -/
theorem deformedModuli_witness_two_two_two :
    let hp : ∀ i : Fin 3, 0 < (![2, 2, 2] : Fin 3 → ℕ) i := by intro i; fin_cases i <;> decide
    SmoothOfRelativeDimension 2
        (Proj.toSpecCoeff (deformedSemiInvGrading ℂ ![2, 2, 2] hp deformedWitnessParams)) ∧
      topologicalKrullDim (moduliDeformed ℂ ![2, 2, 2] hp deformedWitnessParams) = 2 ∧
      Nonempty (moduliDeformed ℂ ![2, 2, 2] hp deformedWitnessParams) := by
  intro hp
  exact ⟨cor_moduliDeformed_smoothOfRelativeDimension ℂ ![2, 2, 2] hp
      deformedWitnessParams_mem_deltaSubspace,
    cor_moduliDeformed_topologicalKrullDim_eq_two ℂ ![2, 2, 2] hp
      deformedWitnessParams_mem_deltaSubspace,
    cor_moduliDeformed_nonempty ℂ ![2, 2, 2] hp deformedWitnessParams_mem_deltaSubspace⟩

end WitnessTwoTwoTwo

end Papers.arxiv_2309_02982
