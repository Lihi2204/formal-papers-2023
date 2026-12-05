module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Saif R. Kazi, Anatoly
   Zlotnik, "Transitions from Monotonicity to Chaos in Gas Mixture Dynamics in Pipeline
   Networks", arXiv:2303.17692, https://arxiv.org/abs/2303.17692. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17692.EquivalentSystems
public import PaperLib.Analysis.ODE.KamkeMuller

/-!
# Monotonic Interface and Zero-Amplitude Comparison Theorem (Section 7)

Formalization of Section 7 (`arXiv:2303.17692`, ): the 50 km single-pipeline
network, sinusoidal concentration forcing `\eqref{eq:sine_concentration}`, crossing and monotone
ordering predicates, the Monotonic Interface (MI) and Monotone Response Region (MRR), and exact
monotonicity at $\kappa = 0$ proved via `ODE.le_on_Icc_of_posPart_ineq`.

## Main declarations

- `miGasPipe`, `miGasNetwork`, `miControls`, `miSlackPressure`, `miMeanConc`, `miOutflowRates`,
  `miGasNetwork_noIncomingToSlack`, `sineConcentration`, `sineConcentration_mem_Icc`,
  `sineConcentration_zero_kappa`, `miBaseline_wellPosed`.
- `PairsCross`, `IsOrderedOn`, `not_pairsCross_of_isOrderedOn`, `IsPairwiseMonotone`,
  `monotonicThreshold`, `MonotonicInterface`, `MonotoneResponseRegion`,
  `monotonicThreshold_mem_Icc`, `isPairwiseMonotone_of_mem_monotoneResponseRegion`,
  `monotoneResponseRegion_subset_of_imp`, `miGasNetwork_kappa_zero_monotone`.

## Source correspondence

- `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open Set PaperLib PaperLib.PipeFlow
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2303_17692

/-! ### 2. Monotonic Interface (Section 7) -/

section MonotonicInterface

/-- Single $50\ \mathrm{km}$ pipeline ($D = 0.5\ \mathrm{m}$, $\lambda = 0.11$) for Sections 7–9. -/
def miGasPipe : GasPipe :=
  { length := 50000, diameter := 0.5, friction := 0.11,
    length_pos := by norm_num, diameter_pos := by norm_num, friction_pos := by norm_num }

@[simp] theorem miGasPipe_length : miGasPipe.length = 50000 := rfl
@[simp] theorem miGasPipe_diameter : miGasPipe.diameter = 0.5 := rfl
@[simp] theorem miGasPipe_friction : miGasPipe.friction = 0.11 := rfl

/-- Two-node, single-edge pipeline network (`slack 0 ↦ withdrawal 1`) for Sections 7–9. -/
def miGasNetwork : GasNetwork :=
  { edgeCount := 1, nodeCount := 2, src := fun _ ↦ 0, tgt := fun _ ↦ 1,
    noSelfLoop := by intro k; decide, slackCount := 1, injCount := 0, withdrawCount := 1,
    nodeCount_eq := rfl, pipe := fun _ ↦ miGasPipe, waves := hydrogenMethaneWaveSpeeds }

/-- Identity controls ($\underline{\mu}_0 = 1$, $\overline{\mu}_0 = 1$) on `miGasNetwork`. -/
def miControls : NetworkControls miGasNetwork.edgeCount :=
  { muUnder := fun _ ↦ 1, muOver := fun _ ↦ 1,
    one_le_muUnder := fun _ ↦ le_rfl, one_le_muOver := fun _ ↦ le_rfl }

/-- Constant slack pressure ($7\ \mathrm{MPa}$) in Section 7. -/
def miSlackPressure : ℝ := 7e6
/-- Baseline hydrogen mass fraction $\alpha_1 = 0.02$ in Section 7. -/
def miMeanConc : ℝ := 0.02
/-- Three ordered constant mass outflows $\overline{\varphi} \pi (D / 2)^2$ for
$\overline{\varphi} \in \{120, 140, 160\}\ (\mathrm{kg/(m^2 s)})$ in Section 7. -/
noncomputable def miOutflowRates : Fin 3 → ℝ :=
  fun i ↦ (![120, 140, 160] i) * miGasPipe.crossSectionArea

/-- No edge of `miGasNetwork` enters its slack node. -/
theorem miGasNetwork_noIncomingToSlack : miGasNetwork.NoIncomingToSlack := by
  intro i; ext k; fin_cases i; fin_cases k
  simp only [GasNetwork.mem_inEdges, Finset.notMem_empty, iff_false]
  intro h; have hv := congrArg Fin.val h; rw [GasNetwork.slackNode_val] at hv; revert hv; decide

/-- Sinusoidal hydrogen concentration profile
$\alpha_1 (1 + \kappa \sin(2\pi \omega_* t))$ (`\eqref{eq:sine_concentration}`). -/
noncomputable def sineConcentration (α₁ κ ω t : ℝ) : ℝ :=
  α₁ * (1 + κ * Real.sin (2 * Real.pi * ω * t))
/-- Unfolding formula for `sineConcentration`. -/
theorem sineConcentration_def (α₁ κ ω t : ℝ) :
    sineConcentration α₁ κ ω t = α₁ * (1 + κ * Real.sin (2 * Real.pi * ω * t)) := rfl
/-- At zero amplitude ($\kappa = 0$), `sineConcentration` reduces to `α₁`. -/
@[simp, grind =] theorem sineConcentration_zero_kappa (α₁ ω t : ℝ) :
    sineConcentration α₁ 0 ω t = α₁ := by rw [sineConcentration_def]; ring

/-- Bounds `0 ≤ sineConcentration α₁ κ ω t ≤ 2 * α₁ ≤ 1` for `0 ≤ α₁ ≤ 1 / 2` and `0 ≤ κ ≤ 1`. -/
theorem sineConcentration_mem_Icc {α₁ κ : ℝ} (hα0 : 0 ≤ α₁) (hα1 : α₁ ≤ 1 / 2)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (ω t : ℝ) :
    sineConcentration α₁ κ ω t ∈ Icc 0 (2 * α₁) ∧ sineConcentration α₁ κ ω t ∈ Icc 0 1 := by
  rw [sineConcentration_def]
  have hs0 := Real.neg_one_le_sin (2 * Real.pi * ω * t)
  have hs1 := Real.sin_le_one (2 * Real.pi * ω * t)
  have hk0 : 0 ≤ 1 + κ * Real.sin (2 * Real.pi * ω * t) := by nlinarith
  have hk2 : 1 + κ * Real.sin (2 * Real.pi * ω * t) ≤ 2 := by nlinarith
  have hlo : 0 ≤ α₁ * (1 + κ * Real.sin (2 * Real.pi * ω * t)) := mul_nonneg hα0 hk0
  have hhi : α₁ * (1 + κ * Real.sin (2 * Real.pi * ω * t)) ≤ 2 * α₁ := by nlinarith
  exact ⟨⟨hlo, hhi⟩, ⟨hlo, by linarith⟩⟩

/-- Baseline Section 7 verification: `miSlackPressure > 0`, `miMeanConc ∈ [0, 1/2]`, and
`miOutflowRates` is strictly increasing. -/
theorem miBaseline_wellPosed (κ ω t : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    0 < miSlackPressure ∧ sineConcentration miMeanConc κ ω t ∈ Icc 0 1 ∧
      StrictMono miOutflowRates := by
  refine ⟨by norm_num [miSlackPressure], (sineConcentration_mem_Icc (by norm_num [miMeanConc])
    (by norm_num [miMeanConc]) hκ0 hκ1 ω t).2, fun i j hij ↦ ?_⟩
  have hχ := miGasPipe.crossSectionArea_pos
  fin_cases i <;> fin_cases j <;> simp_all [miOutflowRates] <;> nlinarith

/-- Two trajectories `x₁, x₂` cross on `[0, T]` when their strict order reverses in `[0, T]`. -/
def PairsCross (T : ℝ) (x₁ x₂ : ℝ → ℝ) : Prop :=
  ∃ t₁ ∈ Icc 0 T, ∃ t₂ ∈ Icc 0 T, x₁ t₁ < x₂ t₁ ∧ x₂ t₂ < x₁ t₂
/-- Definitional iff for `PairsCross`. -/
@[simp, grind =] theorem pairsCross_iff (T : ℝ) (x₁ x₂ : ℝ → ℝ) :
    PairsCross T x₁ x₂ ↔ ∃ t₁ ∈ Icc 0 T, ∃ t₂ ∈ Icc 0 T, x₁ t₁ < x₂ t₁ ∧ x₂ t₂ < x₁ t₂ :=
  Iff.rfl
/-- Trajectory `x₁` is pointwise ordered below `x₂` on `[0, T]`. -/
def IsOrderedOn (T : ℝ) (x₁ x₂ : ℝ → ℝ) : Prop := ∀ t ∈ Icc 0 T, x₁ t ≤ x₂ t
/-- Definitional iff for `IsOrderedOn`. -/
@[simp, grind =] theorem isOrderedOn_iff (T : ℝ) (x₁ x₂ : ℝ → ℝ) :
    IsOrderedOn T x₁ x₂ ↔ ∀ t ∈ Icc 0 T, x₁ t ≤ x₂ t := Iff.rfl
/-- Monotone ordering `x₁ ≤ x₂` on `[0, T]` precludes `PairsCross`. -/
theorem not_pairsCross_of_isOrderedOn {T : ℝ} {x₁ x₂ : ℝ → ℝ}
    (h : IsOrderedOn T x₁ x₂) : ¬ PairsCross T x₁ x₂ := by
  rintro ⟨_, _, t₂, ht₂, _, hlt⟩; exact not_lt.mpr (h t₂ ht₂) hlt
/-- A finite ordered tuple of trajectories is pairwise monotone on `[0, T]`. -/
def IsPairwiseMonotone (T : ℝ) {m : ℕ} (x : Fin m → ℝ → ℝ) : Prop :=
  ∀ i j : Fin m, i ≤ j → IsOrderedOn T (x i) (x j)
/-- Definitional iff for `IsPairwiseMonotone`. -/
@[simp, grind =] theorem isPairwiseMonotone_iff (T : ℝ) {m : ℕ} (x : Fin m → ℝ → ℝ) :
    IsPairwiseMonotone T x ↔ ∀ i j : Fin m, i ≤ j → IsOrderedOn T (x i) (x j) := Iff.rfl

/-- Lower-bound threshold $\kappa_*(\omega_*)$ above which pairwise monotonicity fails (`1` if
monotonicity holds on `[0, 1]`). -/
noncomputable def monotonicThreshold (T : ℝ) {m : ℕ} (x : ℝ → ℝ → Fin m → ℝ → ℝ) (ω : ℝ) : ℝ :=
  sInf (insert 1 {κ ∈ Icc (0 : ℝ) 1 | ¬ IsPairwiseMonotone T (x ω κ)})
/-- Unfolding formula for `monotonicThreshold`. -/
theorem monotonicThreshold_def (T : ℝ) {m : ℕ} (x : ℝ → ℝ → Fin m → ℝ → ℝ) (ω : ℝ) :
    monotonicThreshold T x ω =
      sInf (insert 1 {κ ∈ Icc (0 : ℝ) 1 | ¬ IsPairwiseMonotone T (x ω κ)}) := rfl
/-- The **Monotonic Interface (MI)** $\{(\omega_*, \kappa_*(\omega_*)) \mid \omega_* \in [0, 2]\}$.
-/
def MonotonicInterface (T : ℝ) {m : ℕ} (x : ℝ → ℝ → Fin m → ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Icc 0 2 ∧ p.2 = monotonicThreshold T x p.1}
/-- The **Monotone Response Region (MRR)** $\{(\omega_*, \kappa) \mid \omega_* \in [0, 2],\,
0 \le \kappa < \kappa_*(\omega_*)\}$. -/
def MonotoneResponseRegion (T : ℝ) {m : ℕ} (x : ℝ → ℝ → Fin m → ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Icc 0 2 ∧ 0 ≤ p.2 ∧ p.2 < monotonicThreshold T x p.1}
/-- Membership characterization of `MonotonicInterface`. -/
@[simp, grind =] theorem mem_monotonicInterface_iff (T : ℝ) {m : ℕ}
    (x : ℝ → ℝ → Fin m → ℝ → ℝ) (p : ℝ × ℝ) :
    p ∈ MonotonicInterface T x ↔ p.1 ∈ Icc 0 2 ∧ p.2 = monotonicThreshold T x p.1 := Iff.rfl
/-- Membership characterization of `MonotoneResponseRegion`. -/
@[simp, grind =] theorem mem_monotoneResponseRegion_iff (T : ℝ) {m : ℕ}
    (x : ℝ → ℝ → Fin m → ℝ → ℝ) (p : ℝ × ℝ) :
    p ∈ MonotoneResponseRegion T x ↔
      p.1 ∈ Icc 0 2 ∧ 0 ≤ p.2 ∧ p.2 < monotonicThreshold T x p.1 := Iff.rfl

private lemma csInf_insert_one_Icc_mem {S : Set ℝ} (hS : ∀ k ∈ S, k ∈ Icc (0 : ℝ) 1) :
    sInf (insert 1 S) ∈ Icc 0 1 := by
  refine ⟨le_csInf ⟨1, Set.mem_insert 1 _⟩ fun k hk ↦ ?_,
    csInf_le ⟨0, fun k hk ↦ ?_⟩ (Set.mem_insert 1 _)⟩
  · rcases hk with rfl | hkS; exacts [zero_le_one, (hS k hkS).1]
  · rcases hk with rfl | hkS; exacts [zero_le_one, (hS k hkS).1]

private lemma bddBelow_insert_one_Icc (S : Set ℝ) :
    BddBelow (insert 1 {κ ∈ Icc (0 : ℝ) 1 | κ ∈ S}) :=
  ⟨0, fun k hk ↦ by rcases hk with rfl | ⟨hkIcc, _⟩ <;> [exact zero_le_one; exact hkIcc.1]⟩

/-- `monotonicThreshold T x ω` always lies in `[0, 1]`. -/
theorem monotonicThreshold_mem_Icc (T : ℝ) {m : ℕ} (x : ℝ → ℝ → Fin m → ℝ → ℝ) (ω : ℝ) :
    monotonicThreshold T x ω ∈ Icc 0 1 := csInf_insert_one_Icc_mem fun _ hk ↦ hk.1

/-- Every `(ω, κ)` in `MonotoneResponseRegion T x` exhibits pairwise monotonicity and no crossings.
-/
theorem isPairwiseMonotone_of_mem_monotoneResponseRegion {T : ℝ} {m : ℕ}
    {x : ℝ → ℝ → Fin m → ℝ → ℝ} {ω κ : ℝ} (hmem : (ω, κ) ∈ MonotoneResponseRegion T x) :
    IsPairwiseMonotone T (x ω κ) ∧
      ∀ i j : Fin m, i ≤ j → ¬ PairsCross T (x ω κ i) (x ω κ j) := by
  rw [mem_monotoneResponseRegion_iff] at hmem
  have hκ_le : κ ≤ 1 := hmem.2.2.le.trans (monotonicThreshold_mem_Icc T x ω).2
  have hmono : IsPairwiseMonotone T (x ω κ) := by
    by_contra hnot
    exact not_le.mpr hmem.2.2 (csInf_le (bddBelow_insert_one_Icc
      {κ' | ¬ IsPairwiseMonotone T (x ω κ')}) (Set.mem_insert_of_mem 1 ⟨⟨hmem.2.1, hκ_le⟩, hnot⟩))
  exact ⟨hmono, fun i j hij ↦ not_pairsCross_of_isOrderedOn (hmono i j hij)⟩

/-- Ordering of `MonotoneResponseRegion`s under pointwise implication of pairwise monotonicity. -/
theorem monotoneResponseRegion_subset_of_imp {T : ℝ} {m₁ m₂ : ℕ}
    {x : ℝ → ℝ → Fin m₁ → ℝ → ℝ} {y : ℝ → ℝ → Fin m₂ → ℝ → ℝ}
    (himp : ∀ ω ∈ Icc 0 2, ∀ κ ∈ Icc 0 1,
      IsPairwiseMonotone T (x ω κ) → IsPairwiseMonotone T (y ω κ)) :
    MonotoneResponseRegion T x ⊆ MonotoneResponseRegion T y := by
  intro ⟨ω, κ⟩ hmem; rw [mem_monotoneResponseRegion_iff] at hmem ⊢
  refine ⟨hmem.1, hmem.2.1, lt_of_lt_of_le hmem.2.2 ?_⟩
  refine le_csInf ⟨1, Set.mem_insert 1 _⟩ fun k hk ↦ ?_
  rcases hk with rfl | ⟨hkIcc, hkNot⟩
  · exact (monotonicThreshold_mem_Icc T x ω).2
  · exact csInf_le (bddBelow_insert_one_Icc {κ' | ¬ IsPairwiseMonotone T (x ω κ')})
      (Set.mem_insert_of_mem 1 ⟨hkIcc, fun hx ↦ hkNot (himp ω hmem.1 k hkIcc hx)⟩)

private lemma miGasNetwork_flux_eval (c₀ p_s p : ℝ) :
    let e0 : Fin miGasNetwork.edgeCount := ⟨0, by decide⟩
    fluxVec miGasNetwork (weightedNonSlackPos miGasNetwork miControls *ᵥ (fun _ ↦ p / c₀))
      (weightedSlackIncidence miGasNetwork miControls *ᵥ (fun _ ↦ p_s) +
        weightedNonSlackIncidence miGasNetwork miControls *ᵥ (fun _ ↦ p)) e0 =
      -Real.sign (p - p_s) * miGasPipe.hydraulicFactor * Real.sqrt |(p / c₀) * (p - p_s)| := by
  intro e0; let s0 : Fin miGasNetwork.slackCount := ⟨0, by decide⟩
  let v0 : Fin miGasNetwork.nonSlackCount := ⟨0, by decide⟩
  have ht0 : miGasNetwork.tgt e0 = miGasNetwork.nonSlackNode v0 := rfl
  have hs0 : miGasNetwork.src e0 = miGasNetwork.slackNode s0 := rfl
  have hnt0 : miGasNetwork.tgt e0 ≠ miGasNetwork.slackNode s0 := by decide
  have hus : (Finset.univ : Finset (Fin miGasNetwork.slackCount)) = {s0} := by
    ext i; fin_cases i; simp [s0]
  have hun : (Finset.univ : Finset (Fin miGasNetwork.nonSlackCount)) = {v0} := by
    ext j; fin_cases j; simp [v0]
  have hy : (weightedNonSlackPos miGasNetwork miControls *ᵥ (fun _ ↦ p / c₀)) e0 = p / c₀ := by
    rw [Matrix.mulVec_apply_eq_sum, hun, Finset.sum_singleton, weightedNonSlackPos_apply]
    simp only [ht0, ↓reduceIte]; exact one_mul _
  have hz1 : (weightedSlackIncidence miGasNetwork miControls *ᵥ (fun _ ↦ p_s)) e0 = -p_s := by
    rw [Matrix.mulVec_apply_eq_sum, hus, Finset.sum_singleton, weightedSlackIncidence_apply]
    simp only [hnt0, hs0, ↓reduceIte]; change -(1 : ℝ) * p_s = -p_s; ring
  have hz2 : (weightedNonSlackIncidence miGasNetwork miControls *ᵥ (fun _ ↦ p)) e0 = p := by
    rw [Matrix.mulVec_apply_eq_sum, hun, Finset.sum_singleton, weightedNonSlackIncidence_apply]
    simp only [ht0, ↓reduceIte]; exact one_mul _
  rw [fluxVec_apply, fluxElim_def, hy, Pi.add_apply, hz1, hz2, show -p_s + p = p - p_s by ring]
  rfl

private lemma miGasNetwork_deriv_rhs {T p_s c : ℝ}
    {aSq : ℝ → Fin miGasNetwork.slackCount → ℝ} {bSq : ℝ → Fin miGasNetwork.injCount → ℝ}
    {w : ℝ → Fin miGasNetwork.withdrawCount → ℝ} {p : ℝ → Fin miGasNetwork.nonSlackCount → ℝ}
    (ha : ∀ t, aSq t ⟨0, by decide⟩ = c)
    (hode : IsIsolatedPressureODE miGasNetwork T (fun _ ↦ miControls) (fun _ _ ↦ p_s) aSq bSq
      (fun _ ↦ c) (fun t ↦ netDemandVec miGasNetwork (fun i ↦ Fin.elim0 (finCongr rfl i)) (w t)) p)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let v0 : Fin miGasNetwork.nonSlackCount := ⟨0, by decide⟩
    let w0 : Fin miGasNetwork.withdrawCount := ⟨0, by decide⟩
    ∃ pDeriv : ℝ, HasDerivAt (fun τ ↦ p τ v0) pDeriv t ∧
      (miGasPipe.crossSectionArea * miGasPipe.length) * pDeriv =
        miGasPipe.crossSectionArea * c * (-Real.sign (p t v0 - p_s) * miGasPipe.hydraulicFactor *
          Real.sqrt |(p t v0 / c) * (p t v0 - p_s)|) - c * w t w0 := by
  intro v0 w0; let e0 : Fin miGasNetwork.edgeCount := ⟨0, by decide⟩
  let s0 : Fin miGasNetwork.slackCount := ⟨0, by decide⟩
  obtain ⟨_, _, hsys⟩ := hode; obtain ⟨pD, hdp, heq⟩ := hsys t ht; refine ⟨pD v0, hdp v0, ?_⟩
  have hrow := congrFun heq v0
  have hin0 : miGasNetwork.inEdges (miGasNetwork.nonSlackNode v0) = {e0} := by
    ext k; fin_cases k; simp only [GasNetwork.mem_inEdges, Finset.mem_singleton]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hout0 : miGasNetwork.outEdges (miGasNetwork.nonSlackNode v0) = ∅ := by
    ext k; fin_cases k; simp only [GasNetwork.mem_outEdges, Finset.notMem_empty, iff_false]
    intro h; have hv := congrArg Fin.val h; rw [GasNetwork.nonSlackNode_val] at hv
    revert hv; decide
  have hr0 : massMatrix miGasNetwork miControls v0 v0 =
      miGasPipe.crossSectionArea * miGasPipe.length := by
    rw [massMatrix_diag_eq, hin0, Finset.sum_singleton]
    change miGasPipe.crossSectionArea * miGasPipe.length * (1 : ℝ) = _; ring
  change (massMatrix miGasNetwork miControls *ᵥ pD) v0 = _ at hrow
  rw [massMatrix_mulVec_apply, hr0, Pi.sub_apply, signedNonSlackIncidence_transpose_area_mulVec,
    hin0, hout0, Finset.sum_singleton, Finset.sum_empty, sub_zero] at hrow
  have hinl := inletVec_apply_slack miGasNetwork (aSq t) (fun _ ↦ c) (k := e0) (i := s0) rfl
  have hdem := demandCoeff_apply_withdraw miGasNetwork (bSq t) (fun _ ↦ c) w0
  have hnw := netDemandVec_withdraw miGasNetwork (fun i ↦ Fin.elim0 (finCongr rfl i)) (w t) w0
  have hw0 : miGasNetwork.withdrawNonSlackNode w0 = v0 := rfl
  rw [hw0] at hdem hnw
  have hp_eq : (fun j ↦ p t j / c) = fun _ ↦ p t v0 / c := by ext j; fin_cases j; rfl
  have hp_eq2 : p t = fun _ ↦ p t v0 := by ext j; fin_cases j; rfl
  change _ = miGasPipe.crossSectionArea * ((absMat (signedSlackNeg miGasNetwork) *ᵥ aSq t +
      absMat (signedNonSlackNeg miGasNetwork) *ᵥ (fun _ ↦ c)) e0 *
      fluxVec miGasNetwork (weightedNonSlackPos miGasNetwork miControls *ᵥ fun j ↦ p t j / c)
        (weightedSlackIncidence miGasNetwork miControls *ᵥ (fun _ ↦ p_s) +
          weightedNonSlackIncidence miGasNetwork miControls *ᵥ p t) e0) -
      (injProjMat miGasNetwork *ᵥ bSq t + withdrawProjMat miGasNetwork *ᵥ (fun _ ↦ c)) v0 *
        netDemandVec miGasNetwork (fun i ↦ Fin.elim0 (finCongr rfl i)) (w t) v0 at hrow
  rw [hp_eq, hp_eq2, hinl, ha t, hdem, hnw, miGasNetwork_flux_eval c p_s (p t v0)] at hrow
  nlinarith only [hrow]

private lemma miGasNetwork_flux_pos_eq {p p_s c : ℝ} (hc : 0 < c) (hp : 0 < p) (hlt : p < p_s) :
    -Real.sign (p - p_s) * miGasPipe.hydraulicFactor * Real.sqrt |(p / c) * (p - p_s)| =
      miGasPipe.hydraulicFactor * Real.sqrt (p * (p_s - p) / c) := by
  rw [Real.sign_of_neg (sub_neg.mpr hlt), neg_neg, one_mul]; congr 2
  rw [abs_of_neg (mul_neg_of_pos_of_neg (div_pos hp hc) (sub_neg.mpr hlt))]; ring

/-- **Exact monotonicity at $\kappa = 0$**: on `miGasNetwork` with constant
concentration ($\kappa = 0$), positive slack/outlet pressures satisfying $\varepsilon \le 1$
(`IsPressureRefined ε p_s (p₂ t j)`), and ordered withdrawals $w_1 \ge w_2$, any two solutions of
`IsIsolatedPressureODE` satisfy $p_1(t) \le p_2(t)$ on $[0, T]$. -/
theorem miGasNetwork_kappa_zero_monotone {T p_s α₁ ω ε : ℝ}
    (hα0 : 0 ≤ α₁) (hα1 : α₁ ≤ 1) (hε : ε ≤ 1)
    {bSq : ℝ → Fin miGasNetwork.injCount → ℝ}
    {w₁ w₂ : ℝ → Fin miGasNetwork.withdrawCount → ℝ}
    {p₁ p₂ : ℝ → Fin miGasNetwork.nonSlackCount → ℝ}
    (hp₁_ode : IsIsolatedPressureODE miGasNetwork T (fun _ ↦ miControls) (fun _ _ ↦ p_s)
      (fun t _ ↦ mixtureWaveSpeedSq miGasNetwork.waves.sigma1 miGasNetwork.waves.sigma2
        (1 - sineConcentration α₁ 0 ω t) (sineConcentration α₁ 0 ω t))
      bSq (fun _ ↦ mixtureWaveSpeedSq miGasNetwork.waves.sigma1 miGasNetwork.waves.sigma2
        (1 - α₁) α₁)
      (fun t ↦ netDemandVec miGasNetwork (fun i ↦ Fin.elim0 (finCongr rfl i)) (w₁ t)) p₁)
    (hp₂_ode : IsIsolatedPressureODE miGasNetwork T (fun _ ↦ miControls) (fun _ _ ↦ p_s)
      (fun t _ ↦ mixtureWaveSpeedSq miGasNetwork.waves.sigma1 miGasNetwork.waves.sigma2
        (1 - sineConcentration α₁ 0 ω t) (sineConcentration α₁ 0 ω t))
      bSq (fun _ ↦ mixtureWaveSpeedSq miGasNetwork.waves.sigma1 miGasNetwork.waves.sigma2
        (1 - α₁) α₁)
      (fun t ↦ netDemandVec miGasNetwork (fun i ↦ Fin.elim0 (finCongr rfl i)) (w₂ t)) p₂)
    (hp₂_flow : ∀ t ∈ Ioo 0 T, ∀ j, p₂ t j < p_s)
    (hp₂_ref : ∀ t ∈ Ioo 0 T, ∀ j, IsPressureRefined ε p_s (p₂ t j))
    (hinit : ∀ j, p₁ 0 j ≤ p₂ 0 j) (hw_le : ∀ t ∈ Ioo 0 T, ∀ j, w₂ t j ≤ w₁ t j) :
    ∀ t ∈ Icc 0 T, ∀ j, p₁ t j ≤ p₂ t j := by
  classical
  let v0 : Fin miGasNetwork.nonSlackCount := ⟨0, by decide⟩
  let w0 : Fin miGasNetwork.withdrawCount := ⟨0, by decide⟩
  set c := mixtureWaveSpeedSq miGasNetwork.waves.sigma1 miGasNetwork.waves.sigma2 (1 - α₁) α₁
  have hc_pos : 0 < c :=
    mixtureWaveSpeedSq_pos miGasNetwork.waves.sigma1_pos miGasNetwork.waves.sigma2_pos hα0 hα1
  have ha_eq : ∀ t : ℝ, mixtureWaveSpeedSq miGasNetwork.waves.sigma1 miGasNetwork.waves.sigma2
      (1 - sineConcentration α₁ 0 ω t) (sineConcentration α₁ 0 ω t) = c := fun t ↦ by
    rw [sineConcentration_zero_kappa]
  have hstep₁ := fun t (ht : t ∈ Icc 0 T) ↦ miGasNetwork_deriv_rhs ha_eq hp₁_ode ht
  have hstep₂ := fun t (ht : t ∈ Icc 0 T) ↦ miGasNetwork_deriv_rhs ha_eq hp₂_ode ht
  choose v₁ hv₁_d hv₁_eq using fun t (ht : t ∈ Ioo 0 T) ↦ hstep₁ t (Ioo_subset_Icc_self ht)
  choose v₂ hv₂_d hv₂_eq using fun t (ht : t ∈ Ioo 0 T) ↦ hstep₂ t (Ioo_subset_Icc_self ht)
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := LinearMap.toContinuousLinearMap
    { toFun := fun r ↦ WithLp.toLp 2 (fun _ ↦ r)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let V₁ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ if ht : t ∈ Ioo 0 T then e (v₁ t ht) else 0
  let V₂ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ if ht : t ∈ Ioo 0 T then e (v₂ t ht) else 0
  have hle_eucl := ODE.le_on_Icc_of_posPart_ineq (a := 0) (b := T) 0 (v₁ := V₁) (v₂ := V₂)
    (e.continuous.comp_continuousOn fun t ht ↦
      (hstep₁ t ht).choose_spec.1.continuousAt.continuousWithinAt)
    (e.continuous.comp_continuousOn fun t ht ↦
      (hstep₂ t ht).choose_spec.1.continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [show V₁ t = e (v₁ t ht) by dsimp only [V₁]; split_ifs; rfl]
      exact e.hasFDerivAt.comp_hasDerivAt t (hv₁_d t ht))
    (fun t ht ↦ by
      rw [show V₂ t = e (v₂ t ht) by dsimp only [V₂]; split_ifs; rfl]
      exact e.hasFDerivAt.comp_hasDerivAt t (hv₂_d t ht))
    (fun t ht ↦ ?_) (fun i ↦ by fin_cases i; exact hinit v0)
  · intro t ht j; have hj : j = v0 := by fin_cases j; rfl
    rw [hj]; exact hle_eucl t ht 0
  · simp only [zero_mul, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    change max (e (p₁ t v0) 0 - e (p₂ t v0) 0) 0 * (V₁ t 0 - V₂ t 0) ≤ 0
    have he0 : ∀ r : ℝ, e r 0 = r := fun _ ↦ rfl
    simp only [V₁, V₂, ht, he0]
    change max (p₁ t v0 - p₂ t v0) 0 * (e (v₁ t ht) 0 - e (v₂ t ht) 0) ≤ 0
    rw [he0, he0]
    rcases le_or_gt (p₁ t v0) (p₂ t v0) with hle | hgt
    · rw [max_eq_right (sub_nonpos.mpr hle), zero_mul]
    · rw [max_eq_left (sub_pos.mpr hgt).le]
      have hpos_m := mul_pos miGasPipe.crossSectionArea_pos miGasPipe.length_pos
      have hpos_Λ := miGasPipe.hydraulicFactor_pos
      have hp₂_lt : p₂ t v0 < p_s := hp₂_flow t ht v0
      have hp₂_pos : 0 < p₂ t v0 := (hp₂_ref t ht v0).2.1
      have hp₂_two := isPressureRefined_two_mul_sub_pos (hp₂_ref t ht v0) hp₂_lt hε
      have hF_le : -Real.sign (p₁ t v0 - p_s) * miGasPipe.hydraulicFactor *
          Real.sqrt |(p₁ t v0 / c) * (p₁ t v0 - p_s)| ≤
          -Real.sign (p₂ t v0 - p_s) * miGasPipe.hydraulicFactor *
            Real.sqrt |(p₂ t v0 / c) * (p₂ t v0 - p_s)| := by
        rw [miGasNetwork_flux_pos_eq hc_pos hp₂_pos hp₂_lt]
        rcases lt_or_ge (p₁ t v0) p_s with hp₁_lt | hp₁_ge
        · rw [miGasNetwork_flux_pos_eq hc_pos (hp₂_pos.trans hgt) hp₁_lt]
          refine mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hc_pos.le)) hpos_Λ.le
          nlinarith [sub_pos.mpr hgt, hp₂_two]
        · have hsgn : 0 ≤ Real.sign (p₁ t v0 - p_s) := by
            rcases eq_or_lt_of_le hp₁_ge with rfl | hlt
            · simp
            · rw [Real.sign_of_pos (sub_pos.mpr hlt)]; exact zero_le_one
          have h1 : -Real.sign (p₁ t v0 - p_s) * miGasPipe.hydraulicFactor *
              Real.sqrt |(p₁ t v0 / c) * (p₁ t v0 - p_s)| ≤ 0 := by
            have := mul_nonneg (mul_nonneg hsgn hpos_Λ.le)
              (Real.sqrt_nonneg |(p₁ t v0 / c) * (p₁ t v0 - p_s)|)
            linarith
          exact h1.trans (mul_nonneg hpos_Λ.le (Real.sqrt_nonneg _))
      have hmul_v : (miGasPipe.crossSectionArea * miGasPipe.length) * (v₁ t ht - v₂ t ht) ≤ 0 := by
        rw [mul_sub, hv₁_eq t ht, hv₂_eq t ht]
        have ht1 := mul_le_mul_of_nonneg_left hF_le
          (mul_pos miGasPipe.crossSectionArea_pos hc_pos).le
        have ht2 := mul_le_mul_of_nonneg_left (hw_le t ht w0) hc_pos.le
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hgt).le
        (nonpos_of_mul_nonpos_right hmul_v hpos_m)

end MonotonicInterface

end Papers.arxiv_2303_17692
