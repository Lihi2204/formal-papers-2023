module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lotte van Hezewijk, Nico Dellaert, Willem
   van Jaarsveld, "On non-negative auto-correlated integer demand processes", arXiv:2312.11273
   (v1), https://arxiv.org/abs/2312.11273. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Papers.arxiv_2312_11273.Feasibility
public import Papers.arxiv_2312_11273.Inventory

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Constructive Non-Negative Integer SES Demand Generating Process

Constructs the canonical Ionescu–Tulcea trajectory measure `adanSESMeasure` on `ℕ → ℕ` for the
discrete non-negative autoregressive demand generating process (DGP) of van Hezewijk, Dellaert, and
van Jaarsveld (2023), *On non-negative auto-correlated integer demand processes*
(`arXiv:2312.11273v1`), proves its SES consistency and long-term moment and autocorrelation
identities, characterizes the exact smoothing-parameter region admitting SES-consistent `ℕ`-valued
DGPs across all feasible initial forecasts, and establishes upward MSE revision and Adan dispersion
regime switching under standard Lean axioms.

## Main declarations

- **History-indexed SES forecasts and Ionescu–Tulcea trajectory law**:
  `Papers.arxiv_2312_11273.sesHistoryMean`,
  `Papers.arxiv_2312_11273.sesHistoryMean_frestrictLe`,
  `Papers.arxiv_2312_11273.sesHistoryVar`,
  `Papers.arxiv_2312_11273.sesHistoryVar_frestrictLe`,
  `Papers.arxiv_2312_11273.adanSESTrajKernel`,
  `Papers.arxiv_2312_11273.adanSESMeasure`,
  `Papers.arxiv_2312_11273.isProbabilityMeasure_adanSESMeasure`,
  `Papers.arxiv_2312_11273.map_eval_zero_adanSESMeasure`,
  `Papers.arxiv_2312_11273.condDistrib_adanSESMeasure`.
- **SES consistency and universal DGP existence characterization**:
  `Papers.arxiv_2312_11273.isSESConsistent_adanSESMeasure_of_bounds`,
  `Papers.arxiv_2312_11273.isSESConsistent_adanSESMeasure`,
  `Papers.arxiv_2312_11273.exists_not_sesConsistent_of_outside_bounds`,
  `Papers.arxiv_2312_11273.forall_exists_sesConsistent_iff`.
- **Moments, autocorrelation, and lead-time error variance of `adanSESMeasure`**:
  `Papers.arxiv_2312_11273.integral_demand_adanSESMeasure`,
  `Papers.arxiv_2312_11273.integral_sesMean_adanSESMeasure`,
  `Papers.arxiv_2312_11273.integral_sesVar_adanSESMeasure`,
  `Papers.arxiv_2312_11273.variance_demand_adanSESMeasure`,
  `Papers.arxiv_2312_11273.cov_demand_adanSESMeasure_of_lt`,
  `Papers.arxiv_2312_11273.cov_demand_adanSESMeasure_pos`,
  `Papers.arxiv_2312_11273.variance_leadTimeDemand_sub_sesMean_adanSESMeasure`,
  `Papers.arxiv_2312_11273.integral_empiricalCdf_leadTimeDemand_adanSESMeasure`,
  `Papers.arxiv_2312_11273.variance_empiricalCdf_leadTimeDemand_adanSESMeasure`.
- **MSE revision, Adan dispersion evolution, and spare-parts benchmark**:
  `Papers.arxiv_2312_11273.sesVar_lt_succ_iff`,
  `Papers.arxiv_2312_11273.sesDispersion`,
  `Papers.arxiv_2312_11273.sesDispersion_regime_switch_example`,
  `Papers.arxiv_2312_11273.spareParts_benchmark_dgp`.

## Source correspondence

- `input/3-DemandModel.tex`:
  - Section 3.2: Adan–van Eenige–Resing DGP construction via
    initial fit `(f₁, MSE₁)` and recursive SES moment updates, upward MSE revision upon large
    forecast errors, and dispersion evolution `a_t = σ_t^2 / μ_t^2 - 1 / μ_t`.
  - Section 3.3: existence of a non-negative integer SES-consistent DGP
    for `β = α ∈ [0, 1)` and process-level non-existence outside the
    feasibility-preserving smoothing region.
  - Section 3.4: `\eqref{eq:mean-expectation}` and
    `\eqref{eq:var-expectation-rewritten}` instantiated on `adanSESMeasure`.
- `input/4-ProblemDescriptionInventory.tex` and
  `input/Table-ExperimentalSettings.tex`:
  - Section 4.1 (`\eqref{eq:basestock-level-graves}` and `\eqref{eq:basestock-level-empirical}`)
    and Section 4.2 (`\label{table:experimental-settings}`, Table 2 spare-parts benchmark)
    instantiated on `adanSESMeasure`.

## Formalization Notes

See `Papers/arxiv_2312_11273/Feasibility.lean` (`α = 1` boundary exclusion and sharp
`α * (1 - α) ≤ β ≤ α` smoothing parameter region).
-/

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Preorder Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2312_11273

public section

/-! ### History-indexed SES forecasts and Ionescu–Tulcea trajectory kernel -/

/-- One-step-ahead SES mean forecast `f_{t+1}` computed from a finite demand history
`x : Finset.Iic t → ℕ` on `{0, ..., t}`. -/
def sesHistoryMean (α f₁ : ℝ) (t : ℕ) (x : Finset.Iic t → ℕ) : ℝ :=
  sesMean α f₁ (fun s ↦ if hs : s ≤ t then (x ⟨s, Finset.mem_Iic.mpr hs⟩ : ℝ) else 0) (t + 1)

/-- Definitional unfolding of `sesHistoryMean`. -/
theorem sesHistoryMean_def (α f₁ : ℝ) (t : ℕ) :
    sesHistoryMean α f₁ t = fun x ↦
      sesMean α f₁ (fun s ↦ if hs : s ≤ t then (x ⟨s, Finset.mem_Iic.mpr hs⟩ : ℝ) else 0)
        (t + 1) := by
  rfl

/-- Evaluation formula for `sesHistoryMean`. -/
@[simp, grind =]
theorem sesHistoryMean_apply (α f₁ : ℝ) (t : ℕ) (x : Finset.Iic t → ℕ) :
    sesHistoryMean α f₁ t x =
      sesMean α f₁ (fun s ↦ if hs : s ≤ t then (x ⟨s, Finset.mem_Iic.mpr hs⟩ : ℝ) else 0)
        (t + 1) := by
  rfl

/-- Restricting a full demand trajectory `ω : ℕ → ℕ` to `Finset.Iic t` recovers
`sesMean α f₁ ω (t + 1)`. -/
theorem sesHistoryMean_frestrictLe (α f₁ : ℝ) (t : ℕ) (ω : ℕ → ℕ) :
    sesHistoryMean α f₁ t (frestrictLe t ω) = sesMean α f₁ (fun s ↦ (ω s : ℝ)) (t + 1) := by
  rw [sesHistoryMean_apply]
  refine sesMean_eq_of_prefix α f₁ fun s hs ↦ ?_
  have hle : s ≤ t := Nat.lt_succ_iff.mp hs
  simp [hle, frestrictLe_apply]

/-- One-step-ahead SES MSE forecast `MSE_{t+1}` computed from a finite demand history
`x : Finset.Iic t → ℕ` on `{0, ..., t}`. -/
def sesHistoryVar (α β f₁ mse₁ : ℝ) (t : ℕ) (x : Finset.Iic t → ℕ) : ℝ :=
  sesVar α β f₁ mse₁ (fun s ↦ if hs : s ≤ t then (x ⟨s, Finset.mem_Iic.mpr hs⟩ : ℝ) else 0) (t + 1)

/-- Definitional unfolding of `sesHistoryVar`. -/
theorem sesHistoryVar_def (α β f₁ mse₁ : ℝ) (t : ℕ) :
    sesHistoryVar α β f₁ mse₁ t = fun x ↦
      sesVar α β f₁ mse₁ (fun s ↦ if hs : s ≤ t then (x ⟨s, Finset.mem_Iic.mpr hs⟩ : ℝ) else 0)
        (t + 1) := by
  rfl

/-- Evaluation formula for `sesHistoryVar`. -/
@[simp, grind =]
theorem sesHistoryVar_apply (α β f₁ mse₁ : ℝ) (t : ℕ) (x : Finset.Iic t → ℕ) :
    sesHistoryVar α β f₁ mse₁ t x =
      sesVar α β f₁ mse₁ (fun s ↦ if hs : s ≤ t then (x ⟨s, Finset.mem_Iic.mpr hs⟩ : ℝ) else 0)
        (t + 1) := by
  rfl

/-- Restricting a full demand trajectory `ω : ℕ → ℕ` to `Finset.Iic t` recovers
`sesVar α β f₁ mse₁ ω (t + 1)`. -/
theorem sesHistoryVar_frestrictLe (α β f₁ mse₁ : ℝ) (t : ℕ) (ω : ℕ → ℕ) :
    sesHistoryVar α β f₁ mse₁ t (frestrictLe t ω) =
      sesVar α β f₁ mse₁ (fun s ↦ (ω s : ℝ)) (t + 1) := by
  rw [sesHistoryVar_apply]
  refine sesVar_eq_of_prefix α β f₁ mse₁ fun s hs ↦ ?_
  have hle : s ≤ t := Nat.lt_succ_iff.mp hs
  simp [hle, frestrictLe_apply]

private lemma isNatMomentFeasible_sesHistory {α β f₁ mse₁ : ℝ}
    (hf : IsNatMomentFeasible f₁ mse₁) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ_lo : α * (1 - α) ≤ β) (hβ_hi : β ≤ α) (t : ℕ) (x : Finset.Iic t → ℕ) :
    IsNatMomentFeasible (sesHistoryMean α f₁ t x) (sesHistoryVar α β f₁ mse₁ t x) := by
  let d : ℕ → ℕ := fun s ↦ if hs : s ≤ t then x ⟨s, Finset.mem_Iic.mpr hs⟩ else 0
  have hd_cast : (fun s ↦ (d s : ℝ)) =
      fun s ↦ if hs : s ≤ t then (x ⟨s, Finset.mem_Iic.mpr hs⟩ : ℝ) else 0 := by
    ext s
    by_cases hs : s ≤ t <;> simp [d, hs]
  rw [sesHistoryMean_apply, sesHistoryVar_apply, ← hd_cast]
  exact ses_isNatMomentFeasible_of_bounds hf hα0 hα1 hβ_lo hβ_hi d (t + 1)

/-- History-dependent Markov transition kernel mapping `x : Finset.Iic t → ℕ` to the
Adan–van Eenige–Resing discrete distribution `adanTwoMomentMeasure` fitted to
`(sesHistoryMean α f₁ t x, sesHistoryVar α β f₁ mse₁ t x)`. -/
def adanSESTrajKernel (α β f₁ mse₁ : ℝ) (t : ℕ) : Kernel (Finset.Iic t → ℕ) ℕ where
  toFun x := adanTwoMomentMeasure (sesHistoryMean α f₁ t x) (sesHistoryVar α β f₁ mse₁ t x)
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `adanSESTrajKernel` on finite histories. -/
theorem adanSESTrajKernel_def (α β f₁ mse₁ : ℝ) (t : ℕ) (x : Finset.Iic t → ℕ) :
    adanSESTrajKernel α β f₁ mse₁ t x =
      adanTwoMomentMeasure (sesHistoryMean α f₁ t x) (sesHistoryVar α β f₁ mse₁ t x) := by
  rfl

/-- Pointwise evaluation of `adanSESTrajKernel`. -/
@[simp, grind =]
theorem adanSESTrajKernel_apply (α β f₁ mse₁ : ℝ) (t : ℕ) (x : Finset.Iic t → ℕ) :
    adanSESTrajKernel α β f₁ mse₁ t x =
      adanTwoMomentMeasure (sesHistoryMean α f₁ t x) (sesHistoryVar α β f₁ mse₁ t x) := by
  rfl

/-- `adanSESTrajKernel` is a Markov kernel at every step `t : ℕ`. -/
instance instIsMarkovKernelAdanSESTrajKernel (α β f₁ mse₁ : ℝ) (t : ℕ) :
    IsMarkovKernel (adanSESTrajKernel α β f₁ mse₁ t) :=
  ⟨fun x ↦ by rw [adanSESTrajKernel_apply]; exact isProbabilityMeasure_adanTwoMomentMeasure _ _⟩

/-- Canonical Ionescu–Tulcea trajectory measure on `ℕ → ℕ` for the Adan–SES non-negative integer
demand generating process initialized at `(f₁, mse₁)` with smoothing constants `(α, β)`. -/
def adanSESMeasure (α β f₁ mse₁ : ℝ) : Measure (ℕ → ℕ) :=
  Kernel.trajMeasure (adanTwoMomentMeasure f₁ mse₁) (adanSESTrajKernel α β f₁ mse₁)

/-- Definitional unfolding of `adanSESMeasure`. -/
theorem adanSESMeasure_def (α β f₁ mse₁ : ℝ) :
    adanSESMeasure α β f₁ mse₁ =
      Kernel.trajMeasure (adanTwoMomentMeasure f₁ mse₁) (adanSESTrajKernel α β f₁ mse₁) := by
  rfl

/-- `adanSESMeasure α β f₁ mse₁` is a probability measure on `ℕ → ℕ` for all parameters. -/
instance instIsProbabilityMeasureAdanSESMeasure (α β f₁ mse₁ : ℝ) :
    IsProbabilityMeasure (adanSESMeasure α β f₁ mse₁) := by
  let _ : IsProbabilityMeasure (adanTwoMomentMeasure f₁ mse₁) :=
    isProbabilityMeasure_adanTwoMomentMeasure f₁ mse₁
  rw [adanSESMeasure_def]
  infer_instance

/-- Explicit theorem form of `instIsProbabilityMeasureAdanSESMeasure`. -/
theorem isProbabilityMeasure_adanSESMeasure (α β f₁ mse₁ : ℝ) :
    IsProbabilityMeasure (adanSESMeasure α β f₁ mse₁) :=
  inferInstance

/-- The initial demand coordinate `ω ↦ ω 0` under `adanSESMeasure α β f₁ mse₁` has law
`adanTwoMomentMeasure f₁ mse₁`. -/
@[simp]
theorem map_eval_zero_adanSESMeasure (α β f₁ mse₁ : ℝ) :
    (adanSESMeasure α β f₁ mse₁).map (fun ω : ℕ → ℕ ↦ ω 0) = adanTwoMomentMeasure f₁ mse₁ := by
  let _ : IsProbabilityMeasure (adanTwoMomentMeasure f₁ mse₁) :=
    isProbabilityMeasure_adanTwoMomentMeasure f₁ mse₁
  let e : (Finset.Iic (0 : ℕ) → ℕ) ≃ᵐ ℕ := MeasurableEquiv.piUnique _
  have hpref : (adanSESMeasure α β f₁ mse₁).map (frestrictLe 0) =
      (adanTwoMomentMeasure f₁ mse₁).map e.symm := by
    rw [adanSESMeasure_def, Kernel.trajMeasure,
      Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  rw [show (fun ω : ℕ → ℕ ↦ ω 0) = e ∘ frestrictLe 0 from funext fun _ ↦ rfl,
    ← Measure.map_map e.measurable (measurable_frestrictLe 0), hpref,
    Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]

/-- Regular conditional distribution of `ω (t + 1)` given the finite prefix `frestrictLe t ω`
under `adanSESMeasure` agrees almost surely with `adanSESTrajKernel α β f₁ mse₁ t`. -/
theorem condDistrib_adanSESMeasure (α β f₁ mse₁ : ℝ) (t : ℕ) :
    condDistrib (fun ω : ℕ → ℕ ↦ ω (t + 1)) (frestrictLe t) (adanSESMeasure α β f₁ mse₁)
      =ᵐ[(adanSESMeasure α β f₁ mse₁).map (frestrictLe t)]
        adanSESTrajKernel α β f₁ mse₁ t := by
  let _ : IsProbabilityMeasure (adanTwoMomentMeasure f₁ mse₁) :=
    isProbabilityMeasure_adanTwoMomentMeasure f₁ mse₁
  dsimp only [adanSESMeasure]
  exact Kernel.condDistrib_trajMeasure

/-! ### Square-integrability and conditional expectation lemmas for `adanSESMeasure` -/

private lemma memLp_sesMean_of_le {P : Measure (ℕ → ℕ)} [IsProbabilityMeasure P]
    (α f₁ : ℝ) {t : ℕ} (hD : ∀ s ≤ t, MemLp (fun ω : ℕ → ℕ ↦ (ω s : ℝ)) 2 P) :
    ∀ k ≤ t + 1, MemLp (fun ω : ℕ → ℕ ↦ sesMean α f₁ (fun s ↦ (ω s : ℝ)) k) 2 P := by
  intro k hk
  induction k with
  | zero =>
    simpa using memLp_const f₁
  | succ r ih =>
    have hrt : r ≤ t := Nat.lt_succ_iff.mp hk
    simpa only [sesMean_succ, Pi.add_def] using
      ((hD r hrt).const_mul α).add ((ih (Nat.le_succ_of_le hrt)).const_mul (1 - α))

private lemma integrable_sesVar_of_le {P : Measure (ℕ → ℕ)} [IsProbabilityMeasure P]
    (α β f₁ mse₁ : ℝ) {t : ℕ} (hD : ∀ s ≤ t, MemLp (fun ω : ℕ → ℕ ↦ (ω s : ℝ)) 2 P) :
    ∀ k ≤ t + 1, Integrable (fun ω : ℕ → ℕ ↦ sesVar α β f₁ mse₁ (fun s ↦ (ω s : ℝ)) k) P := by
  have hM := memLp_sesMean_of_le (P := P) α f₁ hD
  intro k hk
  induction k with
  | zero => simp
  | succ r ih =>
    have hrt : r ≤ t := Nat.lt_succ_iff.mp hk
    simp only [sesVar_succ]
    have hsq : Integrable (fun ω : ℕ → ℕ ↦
        ((ω r : ℝ) - sesMean α f₁ (fun s ↦ (ω s : ℝ)) r) ^ 2) P :=
      ((hD r hrt).sub (hM r (Nat.le_succ_of_le hrt))).integrable_sq
    exact (hsq.const_mul β).add ((ih (Nat.le_succ_of_le hrt)).const_mul (1 - β))

private lemma memLp_eval_adanSESMeasure {α β f₁ mse₁ : ℝ}
    (hf : IsNatMomentFeasible f₁ mse₁) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ_lo : α * (1 - α) ≤ β) (hβ_hi : β ≤ α) (t : ℕ) :
    MemLp (fun ω : ℕ → ℕ ↦ (ω t : ℝ)) 2 (adanSESMeasure α β f₁ mse₁) := by
  let P := adanSESMeasure α β f₁ mse₁
  let _ : IsProbabilityMeasure (adanTwoMomentMeasure f₁ mse₁) :=
    isProbabilityMeasure_adanTwoMomentMeasure f₁ mse₁
  suffices hall : ∀ k ≤ t, MemLp (fun ω : ℕ → ℕ ↦ (ω k : ℝ)) 2 P from hall t le_rfl
  induction t with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    have hmap : P.map (fun ω : ℕ → ℕ ↦ ω 0) = adanTwoMomentMeasure f₁ mse₁ :=
      map_eval_zero_adanSESMeasure α β f₁ mse₁
    exact (memLp_map_measure_iff (by fun_prop) (measurable_pi_apply 0).aemeasurable).mp
      (hmap.symm ▸ memLp_natCast_adanTwoMomentMeasure f₁ mse₁)
  | succ t ih =>
    intro k hk
    rcases lt_or_eq_of_le hk with hlt | rfl
    · exact ih k (Nat.lt_succ_iff.mp hlt)
    · let φ : (ℕ → ℕ) → (Finset.Iic t → ℕ) × ℕ := fun ω ↦ (frestrictLe t ω, ω (t + 1))
      have hφ : Measurable φ := (measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1))
      have hcomp : P.map (frestrictLe t) ⊗ₘ adanSESTrajKernel α β f₁ mse₁ t = P.map φ := by
        dsimp [P, φ]
        rw [adanSESMeasure_def]
        exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      let g : (Finset.Iic t → ℕ) × ℕ → ℝ := fun z ↦ (z.2 : ℝ) ^ 2
      have hg_meas : Measurable g := Measurable.of_discrete
      have hg_int : Integrable g (P.map (frestrictLe t) ⊗ₘ adanSESTrajKernel α β f₁ mse₁ t) := by
        rw [Measure.integrable_compProd_iff hg_meas.aestronglyMeasurable]
        refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
        · simpa [g, adanSESTrajKernel_apply] using
            (memLp_natCast_adanTwoMomentMeasure
              (sesHistoryMean α f₁ t x) (sesHistoryVar α β f₁ mse₁ t x)).integrable_sq
        · have hinner : (fun x : Finset.Iic t → ℕ ↦
              ∫ n : ℕ, ‖(n : ℝ) ^ 2‖ ∂(adanSESTrajKernel α β f₁ mse₁ t x)) =
              fun x ↦ sesHistoryVar α β f₁ mse₁ t x + (sesHistoryMean α f₁ t x) ^ 2 := by
            ext x
            have hfeas := isNatMomentFeasible_sesHistory hf hα0 hα1 hβ_lo hβ_hi t x
            let ν := adanTwoMomentMeasure (sesHistoryMean α f₁ t x) (sesHistoryVar α β f₁ mse₁ t x)
            let _ : IsProbabilityMeasure ν := isProbabilityMeasure_adanTwoMomentMeasure _ _
            have hL2 := memLp_natCast_adanTwoMomentMeasure
              (sesHistoryMean α f₁ t x) (sesHistoryVar α β f₁ mse₁ t x)
            have hv := variance_eq_sub hL2
            simp only [Pi.pow_apply, integral_natCast_adanTwoMomentMeasure hfeas,
              variance_natCast_adanTwoMomentMeasure hfeas] at hv
            have hnorm : (fun n : ℕ ↦ ‖(n : ℝ) ^ 2‖) = fun n : ℕ ↦ (n : ℝ) ^ 2 := by
              ext n; exact Real.norm_of_nonneg (sq_nonneg _)
            rw [adanSESTrajKernel_apply, hnorm]
            linarith
          simp only [g]
          rw [hinner]
          have hpull : Integrable
              ((fun x ↦ sesHistoryVar α β f₁ mse₁ t x + (sesHistoryMean α f₁ t x) ^ 2) ∘
                frestrictLe t) P := by
            have heq : ((fun x ↦ sesHistoryVar α β f₁ mse₁ t x + (sesHistoryMean α f₁ t x) ^ 2) ∘
                frestrictLe t) =
                fun ω : ℕ → ℕ ↦ sesVar α β f₁ mse₁ (fun s ↦ (ω s : ℝ)) (t + 1) +
                  (sesMean α f₁ (fun s ↦ (ω s : ℝ)) (t + 1)) ^ 2 := by
              ext ω
              simp only [Function.comp_apply, sesHistoryVar_frestrictLe, sesHistoryMean_frestrictLe]
            rw [heq]
            exact (integrable_sesVar_of_le α β f₁ mse₁ ih (t + 1) le_rfl).add
              (memLp_sesMean_of_le α f₁ ih (t + 1) le_rfl).integrable_sq
          exact (integrable_map_measure
            (Measurable.of_discrete : Measurable fun x : Finset.Iic t → ℕ ↦
              sesHistoryVar α β f₁ mse₁ t x + (sesHistoryMean α f₁ t x) ^ 2).aestronglyMeasurable
            (measurable_frestrictLe t).aemeasurable).mpr hpull
      rw [hcomp] at hg_int
      have hsq_P : Integrable (fun ω : ℕ → ℕ ↦ (ω (t + 1) : ℝ) ^ 2) P :=
        (integrable_map_measure hg_meas.aestronglyMeasurable hφ.aemeasurable).mp hg_int
      exact (memLp_two_iff_integrable_sq
        (measurable_from_top.comp (measurable_pi_apply (t + 1))).aestronglyMeasurable).mpr hsq_P

private lemma condExp_piLE_adanSESMeasure (α β f₁ mse₁ : ℝ) (t : ℕ)
    (g : (Finset.Iic t → ℕ) × ℕ → ℝ)
    (hg : Integrable (fun ω : ℕ → ℕ ↦ g (frestrictLe t ω, ω (t + 1)))
      (adanSESMeasure α β f₁ mse₁)) :
    (adanSESMeasure α β f₁ mse₁)[fun ω ↦ g (frestrictLe t ω, ω (t + 1)) | Filtration.piLE t]
      =ᵐ[adanSESMeasure α β f₁ mse₁]
        fun ω ↦ ∫ n : ℕ, g (frestrictLe t ω, n) ∂(adanSESTrajKernel α β f₁ mse₁ t
          (frestrictLe t ω)) := by
  let P := adanSESMeasure α β f₁ mse₁
  let κ := adanSESTrajKernel α β f₁ mse₁ t
  let _ : IsProbabilityMeasure (adanTwoMomentMeasure f₁ mse₁) :=
    isProbabilityMeasure_adanTwoMomentMeasure f₁ mse₁
  let φ : (ℕ → ℕ) → (Finset.Iic t → ℕ) × ℕ := fun ω ↦ (frestrictLe t ω, ω (t + 1))
  have hφ : Measurable φ := (measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1))
  have hg_meas : Measurable g := Measurable.of_discrete
  have hcomp : P.map (frestrictLe t) ⊗ₘ κ = P.map φ := by
    dsimp [P, κ, φ]
    rw [adanSESMeasure_def]
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  have hg_comp : Integrable g (P.map (frestrictLe t) ⊗ₘ κ) := by
    rw [hcomp]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable hφ.aemeasurable).mpr hg
  let h : (Finset.Iic t → ℕ) → ℝ := fun x ↦ ∫ n : ℕ, g (x, n) ∂(κ x)
  have hh_meas : Measurable h := Measurable.of_discrete
  have hh_int_map : Integrable h (P.map (frestrictLe t)) := by
    have hnorm := (Measure.integrable_compProd_iff hg_meas.aestronglyMeasurable).mp hg_comp
    refine hnorm.2.mono hh_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    exact (norm_integral_le_integral_norm _).trans (le_abs_self _)
  have hh_int : Integrable (fun ω : ℕ → ℕ ↦ h (frestrictLe t ω)) P :=
    (integrable_map_measure hh_meas.aestronglyMeasurable
      (measurable_frestrictLe t).aemeasurable).mp hh_int_map
  have hh_sm : StronglyMeasurable[Filtration.piLE t] (fun ω : ℕ → ℕ ↦ h (frestrictLe t ω)) := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    exact (hh_meas.comp
      (comap_measurable (frestrictLe t : (ℕ → ℕ) → Finset.Iic t → ℕ))).stronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq (Filtration.piLE.le t) hg
    (fun s _ _ ↦ hh_int.integrableOn) ?_ hh_sm.aestronglyMeasurable).symm
  intro S hS _
  rw [Filtration.piLE_eq_comap_frestrictLe] at hS
  rcases hS with ⟨A, hA, rfl⟩
  have hpre : frestrictLe t ⁻¹' A = φ ⁻¹' (A ×ˢ Set.univ) := by
    ext ω
    simp [φ]
  calc
    ∫ ω in frestrictLe t ⁻¹' A, h (frestrictLe t ω) ∂P
      = ∫ x in A, h x ∂(P.map (frestrictLe t)) :=
        (setIntegral_map hA hh_meas.aestronglyMeasurable
          (measurable_frestrictLe t).aemeasurable).symm
    _ = ∫ x in A, ∫ n : ℕ, g (x, n) ∂(κ x) ∂(P.map (frestrictLe t)) := rfl
    _ = ∫ x in A, ∫ n in Set.univ, g (x, n) ∂(κ x) ∂(P.map (frestrictLe t)) := by
        simp only [Measure.restrict_univ]
    _ = ∫ z in A ×ˢ Set.univ, g z ∂(P.map (frestrictLe t) ⊗ₘ κ) :=
        (Measure.setIntegral_compProd hA MeasurableSet.univ hg_comp.integrableOn).symm
    _ = ∫ z in A ×ˢ Set.univ, g z ∂(P.map φ) := by rw [hcomp]
    _ = ∫ ω in φ ⁻¹' (A ×ˢ Set.univ), g (φ ω) ∂P :=
        setIntegral_map (hA.prod MeasurableSet.univ) hg_meas.aestronglyMeasurable hφ.aemeasurable
    _ = ∫ ω in frestrictLe t ⁻¹' A, g (frestrictLe t ω, ω (t + 1)) ∂P := by
        rw [← hpre]

/-! ### SES consistency and universal DGP existence characterization -/

/-- Constructive existence and SES consistency of the Adan–SES discrete non-negative integer
demand generating process across the full feasibility-preserving smoothing region
`0 ≤ α < 1` and `α * (1 - α) ≤ β ≤ α`. -/
theorem isSESConsistent_adanSESMeasure_of_bounds {α β f₁ mse₁ : ℝ}
    (hf : IsNatMomentFeasible f₁ mse₁) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ_lo : α * (1 - α) ≤ β) (hβ_hi : β ≤ α) :
    IsSESConsistent (adanSESMeasure α β f₁ mse₁) (fun t ω ↦ ω t) α β f₁ mse₁ := by
  let P := adanSESMeasure α β f₁ mse₁
  let _ : IsProbabilityMeasure (adanTwoMomentMeasure f₁ mse₁) :=
    isProbabilityMeasure_adanTwoMomentMeasure f₁ mse₁
  have hD : ∀ t, Measurable (fun ω : ℕ → ℕ ↦ ω t) := fun t ↦ measurable_pi_apply t
  have hL2 : ∀ t, MemLp (fun ω : ℕ → ℕ ↦ (ω t : ℝ)) 2 P :=
    memLp_eval_adanSESMeasure hf hα0 hα1 hβ_lo hβ_hi
  have hmap0 : P.map (fun ω : ℕ → ℕ ↦ ω 0) = adanTwoMomentMeasure f₁ mse₁ :=
    map_eval_zero_adanSESMeasure α β f₁ mse₁
  have hmean0 : ∫ ω : ℕ → ℕ, (ω 0 : ℝ) ∂P = f₁ := by
    rw [← integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop), hmap0]
    exact integral_natCast_adanTwoMomentMeasure hf
  have hmse0 : ∫ ω : ℕ → ℕ, ((ω 0 : ℝ) - f₁) ^ 2 ∂P = mse₁ := by
    have hfun : Measurable (fun n : ℕ ↦ ((n : ℝ) - f₁) ^ 2) := Measurable.of_discrete
    have hmap_int := integral_map (μ := P) (φ := fun ω : ℕ → ℕ ↦ ω 0)
      (f := fun n : ℕ ↦ ((n : ℝ) - f₁) ^ 2) (measurable_pi_apply 0).aemeasurable
      hfun.aestronglyMeasurable
    rw [hmap0] at hmap_int
    rw [← hmap_int]
    have hv := variance_eq_integral
      (memLp_natCast_adanTwoMomentMeasure f₁ mse₁).aemeasurable
    rw [integral_natCast_adanTwoMomentMeasure hf, variance_natCast_adanTwoMomentMeasure hf] at hv
    exact hv.symm
  rw [isSESConsistent_iff]
  refine ⟨inferInstance, hD, hL2, hmean0, hmse0, fun t ↦ ⟨?_, ?_⟩⟩
  · rw [demandFiltration_eval_eq_piLE hD t]
    have hce := condExp_piLE_adanSESMeasure α β f₁ mse₁ t (fun z ↦ (z.2 : ℝ))
      ((hL2 (t + 1)).integrable one_le_two)
    filter_upwards [hce] with ω hω
    rw [hω, adanSESTrajKernel_apply,
      integral_natCast_adanTwoMomentMeasure
        (isNatMomentFeasible_sesHistory hf hα0 hα1 hβ_lo hβ_hi t (frestrictLe t ω)),
      sesHistoryMean_frestrictLe]
  · rw [demandFiltration_eval_eq_piLE hD t]
    have hM_L2 : MemLp (fun ω : ℕ → ℕ ↦ sesMean α f₁ (fun s ↦ (ω s : ℝ)) (t + 1)) 2 P :=
      memLp_sesMean_of_le α f₁ (fun s _ ↦ hL2 s) (t + 1) le_rfl
    have hg_int : Integrable (fun ω : ℕ → ℕ ↦
        ((ω (t + 1) : ℝ) - sesHistoryMean α f₁ t (frestrictLe t ω)) ^ 2) P := by
      simp_rw [sesHistoryMean_frestrictLe]
      exact ((hL2 (t + 1)).sub hM_L2).integrable_sq
    have hce := condExp_piLE_adanSESMeasure α β f₁ mse₁ t
      (fun z ↦ ((z.2 : ℝ) - sesHistoryMean α f₁ t z.1) ^ 2) hg_int
    have hfun_eq : (fun ω : ℕ → ℕ ↦
        ((ω (t + 1) : ℝ) - sesMean α f₁ (fun s ↦ (ω s : ℝ)) (t + 1)) ^ 2) =
        fun ω : ℕ → ℕ ↦ ((ω (t + 1) : ℝ) - sesHistoryMean α f₁ t (frestrictLe t ω)) ^ 2 := by
      ext ω
      rw [sesHistoryMean_frestrictLe]
    rw [hfun_eq]
    filter_upwards [hce] with ω hω
    have hfeas := isNatMomentFeasible_sesHistory hf hα0 hα1 hβ_lo hβ_hi t (frestrictLe t ω)
    let ν := adanTwoMomentMeasure
      (sesHistoryMean α f₁ t (frestrictLe t ω))
      (sesHistoryVar α β f₁ mse₁ t (frestrictLe t ω))
    let _ : IsProbabilityMeasure ν := isProbabilityMeasure_adanTwoMomentMeasure _ _
    have hv := variance_eq_integral
      (memLp_natCast_adanTwoMomentMeasure
        (sesHistoryMean α f₁ t (frestrictLe t ω))
        (sesHistoryVar α β f₁ mse₁ t (frestrictLe t ω))).aemeasurable
    rw [integral_natCast_adanTwoMomentMeasure hfeas,
      variance_natCast_adanTwoMomentMeasure hfeas] at hv
    rw [hω, adanSESTrajKernel_apply, ← hv, sesHistoryVar_frestrictLe]

/-- Constructive existence of an SES-consistent `ℕ`-valued demand generating process for identical
smoothing parameters `β = α ∈ [0, 1)` and any feasible initial forecast `(f₁, mse₁)`. -/
theorem isSESConsistent_adanSESMeasure {α f₁ mse₁ : ℝ}
    (hf : IsNatMomentFeasible f₁ mse₁) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsSESConsistent (adanSESMeasure α α f₁ mse₁) (fun t ω ↦ ω t) α α f₁ mse₁ :=
  isSESConsistent_adanSESMeasure_of_bounds hf hα0 hα1 (by nlinarith : α * (1 - α) ≤ α) le_rfl

/-- Process-level non-existence outside the feasibility-preserving smoothing region: whenever
`α, β ∈ [0, 1]` satisfy `β < α * (1 - α) ∨ α < β ∨ α = 1`, there exists a feasible initial
forecast `(f₁, mse₁)` for which no probability space `(Ω, P)` and `ℕ`-valued process `D` can be
SES-consistent. -/
theorem exists_not_sesConsistent_of_outside_bounds.{u} {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (h : β < α * (1 - α) ∨ α < β ∨ α = 1) :
    ∃ f₁ mse₁ : ℝ, IsNatMomentFeasible f₁ mse₁ ∧
      ¬ ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (D : ℕ → Ω → ℕ),
          IsSESConsistent P D α β f₁ mse₁ := by
  have hbin : ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      ¬ IsNatMomentFeasible (sesMean α p (fun _ ↦ ((0 : ℕ) : ℝ)) 1)
          (sesVar α β p (p * (1 - p)) (fun _ ↦ ((0 : ℕ) : ℝ)) 1) := by
    rcases h with hlo | hhi | rfl
    · set δ : ℝ := α * (1 - α) - β
      have hδ_pos : 0 < δ := sub_pos.mpr hlo
      have hδ_le : δ ≤ 1 / 4 := by nlinarith [sq_nonneg (α - 1 / 2), hβ.1]
      set p : ℝ := 1 - δ / 4
      have hp0 : 0 < p := by dsimp [p]; linarith
      have hp1 : p < 1 := by dsimp [p]; linarith
      refine ⟨p, hp0, hp1, fun hfeas ↦ ?_⟩
      have hμ_lt : (1 - α) * p < 1 := by nlinarith [hα.1]
      have hm1 : sesMean α p (fun _ ↦ ((0 : ℕ) : ℝ)) 1 = (1 - α) * p := by
        rw [sesMean_succ, sesMean_zero]; simp
      have hv1 : sesVar α β p (p * (1 - p)) (fun _ ↦ ((0 : ℕ) : ℝ)) 1 =
          (1 - β) * (p * (1 - p)) + β * p ^ 2 := by
        rw [sesVar_succ, sesMean_zero, sesVar_zero, Nat.cast_zero]; ring
      have hle := hfeas.2.2
      rw [hm1, hv1, natMomentLowerBound_def, Nat.floor_eq_zero.mpr hμ_lt] at hle
      simp only [Nat.cast_zero, sub_zero, add_zero] at hle
      have hgap := binomial_zero_draw_moment_gap α β p
      have hfac : (α * p) ^ 2 + (α - β) * (p - 2 * p ^ 2) =
          p * (-δ + (2 * α - 2 * β - α ^ 2) * (δ / 4)) := by
        dsimp [p, δ]; ring
      have hcoef : 2 * α - 2 * β - α ^ 2 ≤ 2 := by nlinarith [hα.2, hβ.1, sq_nonneg α]
      have hneg : (α * p) ^ 2 + (α - β) * (p - 2 * p ^ 2) < 0 := by
        rw [hfac]
        exact mul_neg_of_pos_of_neg hp0 (by nlinarith)
      linarith
    · set p : ℝ := min (1 / 4) ((β - α) / 4)
      have hp_le1 : p ≤ 1 / 4 := min_le_left _ _
      have hp_le2 : p ≤ (β - α) / 4 := min_le_right _ _
      have hp0 : 0 < p := lt_min (by norm_num) (by linarith)
      have hp1 : p < 1 := by linarith
      refine ⟨p, hp0, hp1, fun hfeas ↦ ?_⟩
      have hμ_lt : (1 - α) * p < 1 := by nlinarith [hα.1]
      have hm1 : sesMean α p (fun _ ↦ ((0 : ℕ) : ℝ)) 1 = (1 - α) * p := by
        rw [sesMean_succ, sesMean_zero]; simp
      have hv1 : sesVar α β p (p * (1 - p)) (fun _ ↦ ((0 : ℕ) : ℝ)) 1 =
          (1 - β) * (p * (1 - p)) + β * p ^ 2 := by
        rw [sesVar_succ, sesMean_zero, sesVar_zero, Nat.cast_zero]; ring
      have hle := hfeas.2.2
      rw [hm1, hv1, natMomentLowerBound_def, Nat.floor_eq_zero.mpr hμ_lt] at hle
      simp only [Nat.cast_zero, sub_zero, add_zero] at hle
      have hgap := binomial_zero_draw_moment_gap α β p
      have hfac : (α * p) ^ 2 + (α - β) * (p - 2 * p ^ 2) =
          p * (α ^ 2 * p - (β - α) * (1 - 2 * p)) := by ring
      have hα_sq : α ^ 2 ≤ 1 := by nlinarith [hα.1, hα.2]
      have hneg : (α * p) ^ 2 + (α - β) * (p - 2 * p ^ 2) < 0 := by
        rw [hfac]
        exact mul_neg_of_pos_of_neg hp0 (by nlinarith)
      linarith
    · refine ⟨1 / 2, by norm_num, by norm_num, fun hfeas ↦ ?_⟩
      have hm0 : sesMean 1 (1 / 2) (fun _ ↦ ((0 : ℕ) : ℝ)) 1 = 0 := by
        rw [sesMean_succ, sesMean_zero]; norm_num
      have hv14 : sesVar 1 β (1 / 2) (1 / 2 * (1 - 1 / 2)) (fun _ ↦ ((0 : ℕ) : ℝ)) 1 =
          1 / 4 := by
        rw [sesVar_succ, sesMean_zero, sesVar_zero, Nat.cast_zero]; ring
      have h0 := hfeas.2.1 hm0
      linarith
  obtain ⟨p, hp0, hp1, hnot_feas⟩ := hbin
  have hp_feas : IsNatMomentFeasible p (p * (1 - p)) := by
    refine IsNatMomentFeasible.of_pos hp0 ?_
    rw [natMomentLowerBound_def, Nat.floor_eq_zero.mpr hp1]
    simp
  refine ⟨p, p * (1 - p), hp_feas, ?_⟩
  rintro ⟨Ω, _, P, D, hcons⟩
  let _ := hcons.isProbabilityMeasure
  set S : Set Ω := {ω | ∀ s ≤ 0, D s ω = 0}
  have hS_ne : P S ≠ 0 := by
    intro hS0
    have h0 : P {ω | D 0 ω = 0} = 0 := by
      have heq : {ω | D 0 ω = 0} = S := by ext ω; simp [S]
      rwa [heq]
    have hae1 : ∀ᵐ ω ∂P, (1 : ℝ) ≤ (D 0 ω : ℝ) := by
      rw [ae_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) h0
      have hlt : (D 0 ω : ℝ) < 1 := not_le.mp hω
      have hltN : D 0 ω < 1 := by exact_mod_cast hlt
      exact Nat.lt_one_iff.mp hltN
    have hint1 : (1 : ℝ) ≤ ∫ ω, (D 0 ω : ℝ) ∂P := by
      have hc : ∫ _ : Ω, (1 : ℝ) ∂P = 1 := by simp
      rw [← hc]
      exact integral_mono_ae (integrable_const 1)
        ((hcons.memLp_demand 0).integrable one_le_two) hae1
    linarith [hcons.integral_demand_zero]
  let _ : IsProbabilityMeasure P[|S] := ProbabilityTheory.cond_isProbabilityMeasure hS_ne
  have hD1_L2 : MemLp (fun ω ↦ (D 1 ω : ℝ)) 2 P[|S] := by
    rw [ProbabilityTheory.cond]
    exact ((hcons.memLp_demand 1).restrict S).smul_measure (ENNReal.inv_ne_top.mpr hS_ne)
  have hm1 := hcons.cond_integral_eq 0 (fun _ ↦ 0) hS_ne
  have hv1 := hcons.cond_sq_sub_integral_eq 0 (fun _ ↦ 0) hS_ne
  have hvar_eq : Var[fun ω ↦ (D 1 ω : ℝ); P[|S]] =
      sesVar α β p (p * (1 - p)) (fun _ ↦ ((0 : ℕ) : ℝ)) 1 := by
    rw [variance_eq_integral hD1_L2.aemeasurable, hm1]
    exact hv1
  have hrv_feas := isNatMomentFeasible_of_rv P[|S] (hcons.measurable 1) hD1_L2
  rw [hm1, hvar_eq] at hrv_feas
  exact hnot_feas hrv_feas

/-- Exact necessary and sufficient condition on `(α, β) ∈ [0, 1] × [0, 1]` for every feasible
initial forecast `(f₁, mse₁)` to admit an SES-consistent `ℕ`-valued demand generating process:
`α < 1 ∧ α * (1 - α) ≤ β ∧ β ≤ α`. -/
theorem forall_exists_sesConsistent_iff.{u} {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (∀ f₁ mse₁ : ℝ, IsNatMomentFeasible f₁ mse₁ →
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (D : ℕ → Ω → ℕ),
        IsSESConsistent P D α β f₁ mse₁) ↔
      α < 1 ∧ α * (1 - α) ≤ β ∧ β ≤ α := by
  constructor
  · intro hall
    by_contra hnot
    have hor : β < α * (1 - α) ∨ α < β ∨ α = 1 := by
      rcases lt_or_ge β (α * (1 - α)) with h1 | h1
      · exact Or.inl h1
      · rcases lt_or_ge α β with h2 | h2
        · exact Or.inr (Or.inl h2)
        · rcases lt_or_eq_of_le hα.2 with h3 | h3
          · exact absurd ⟨h3, h1, h2⟩ hnot
          · exact Or.inr (Or.inr h3)
    obtain ⟨f₁, mse₁, hf, hno⟩ := exists_not_sesConsistent_of_outside_bounds.{u} hα hβ hor
    exact hno (hall f₁ mse₁ hf)
  · rintro ⟨hα1, hlo, hhi⟩ f₁ mse₁ hf
    let P₀ : Measure (ℕ → ℕ) := adanSESMeasure α β f₁ mse₁
    have hcons₀ : IsSESConsistent P₀ (fun t ω ↦ ω t) α β f₁ mse₁ :=
      isSESConsistent_adanSESMeasure_of_bounds hf hα.1 hα1 hlo hhi
    let mΩ : MeasurableSpace (ULift.{u} (ℕ → ℕ)) :=
      MeasurableSpace.comap (ULift.down : ULift.{u} (ℕ → ℕ) → (ℕ → ℕ)) inferInstance
    let _ : MeasurableSpace (ULift.{u} (ℕ → ℕ)) := mΩ
    have hdown : Measurable (ULift.down : ULift.{u} (ℕ → ℕ) → (ℕ → ℕ)) :=
      comap_measurable ULift.down
    have hup : Measurable (ULift.up : (ℕ → ℕ) → ULift.{u} (ℕ → ℕ)) := by
      intro s hs
      rcases hs with ⟨t, ht, rfl⟩
      exact ht
    let P : Measure (ULift.{u} (ℕ → ℕ)) := P₀.map ULift.up
    let _ : IsProbabilityMeasure P :=
      ⟨by rw [Measure.map_apply hup MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hmap : P.map ULift.down = P₀ := by
      dsimp [P]
      rw [Measure.map_map hdown hup]
      exact Measure.map_id
    let D : ℕ → ULift.{u} (ℕ → ℕ) → ℕ := fun t ω ↦ ω.down t
    have hD : ∀ t, Measurable (D t) := fun t ↦ (measurable_pi_apply t).comp hdown
    have hfil : ∀ t, demandFiltration D hD t =
        MeasurableSpace.comap ULift.down (Filtration.piLE t) := by
      intro t
      rw [demandFiltration_def, Filtration.natural_eq_comap]
      dsimp [Filtration.piLE]
      rw [MeasurableSpace.comap_comp]
      rfl
    refine ⟨ULift.{u} (ℕ → ℕ), mΩ, P, D, ?_⟩
    rw [isSESConsistent_iff]
    refine ⟨inferInstance, hD, fun t ↦ ?_, ?_, ?_, fun t ↦ ⟨?_, ?_⟩⟩
    · exact (memLp_map_measure_iff
        (measurable_from_top.comp (measurable_pi_apply t)).aestronglyMeasurable
        hdown.aemeasurable).mp (hmap.symm ▸ hcons₀.memLp_demand t)
    · have hm := integral_map (μ := P) (φ := ULift.down) (f := fun x : ℕ → ℕ ↦ (x 0 : ℝ))
        hdown.aemeasurable (measurable_from_top.comp (measurable_pi_apply 0)).aestronglyMeasurable
      rw [hmap] at hm
      exact hm.symm.trans hcons₀.integral_demand_zero
    · have hfn : Measurable (fun x : ℕ → ℕ ↦ ((x 0 : ℝ) - f₁) ^ 2) :=
        ((measurable_from_top.comp (measurable_pi_apply 0)).sub measurable_const).pow_const 2
      have hm := integral_map (μ := P) (φ := ULift.down)
        (f := fun x : ℕ → ℕ ↦ ((x 0 : ℝ) - f₁) ^ 2) hdown.aemeasurable hfn.aestronglyMeasurable
      rw [hmap] at hm
      exact hm.symm.trans hcons₀.integral_sq_sub_zero
    · have hF_sm : StronglyMeasurable[Filtration.piLE t]
          (fun x : ℕ → ℕ ↦ sesMean α f₁ (fun s ↦ (x s : ℝ)) (t + 1)) := by
        refine (@measurable_sesMean (ℕ → ℕ) (Filtration.piLE t)
          α f₁ (fun s x ↦ (x s : ℝ)) (t + 1) fun s hs ↦ ?_).stronglyMeasurable
        exact measurable_from_top.comp
          ((measurable_pi_apply (⟨s, Nat.lt_succ_iff.mp hs⟩ : Set.Iic t)).comp
            (comap_measurable (restrictLe t : (ℕ → ℕ) → Set.Iic t → ℕ)))
      have hF_sm_u : StronglyMeasurable[demandFiltration D hD t]
          (fun ω ↦ sesMean α f₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) := by
        rw [hfil t]
        exact hF_sm.comp_measurable
          (@comap_measurable (ULift.{u} (ℕ → ℕ)) (ℕ → ℕ) (Filtration.piLE t) ULift.down)
      have hf_int0 : Integrable (fun x : ℕ → ℕ ↦ (x (t + 1) : ℝ)) P₀ :=
        (hcons₀.memLp_demand (t + 1)).integrable one_le_two
      have hf_int : Integrable (fun ω ↦ (D (t + 1) ω : ℝ)) P :=
        (integrable_map_measure
          (measurable_from_top.comp (measurable_pi_apply (t + 1))).aestronglyMeasurable
          hdown.aemeasurable).mp (hmap.symm ▸ hf_int0)
      have hF_int0 : Integrable (fun x : ℕ → ℕ ↦ sesMean α f₁ (fun s ↦ (x s : ℝ)) (t + 1)) P₀ :=
        (hcons₀.memLp_sesMean (t + 1)).integrable one_le_two
      have hF_int : Integrable (fun ω ↦ sesMean α f₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) P :=
        (integrable_map_measure
          (hF_sm.mono (Filtration.piLE.le t)).aestronglyMeasurable
          hdown.aemeasurable).mp (hmap.symm ▸ hF_int0)
      refine (ae_eq_condExp_of_forall_setIntegral_eq
        ((demandFiltration D hD).le t) hf_int
        (fun s _ _ ↦ hF_int.integrableOn) ?_ hF_sm_u.aestronglyMeasurable).symm
      intro S hS _
      rw [hfil t] at hS
      rcases hS with ⟨A, hA, rfl⟩
      have hA_top : MeasurableSet A := Filtration.piLE.le t A hA
      have hce0 := hcons₀.condExp_demand_ae t
      rw [demandFiltration_eval_eq_piLE] at hce0
      calc
        ∫ ω in ULift.down ⁻¹' A, sesMean α f₁ (fun s ↦ (D s ω : ℝ)) (t + 1) ∂P
          = ∫ x in A, sesMean α f₁ (fun s ↦ (x s : ℝ)) (t + 1) ∂P₀ := by
            rw [← hmap]
            exact (setIntegral_map hA_top (hF_sm.mono (Filtration.piLE.le t)).aestronglyMeasurable
              hdown.aemeasurable).symm
        _ = ∫ x in A, (P₀[fun x : ℕ → ℕ ↦ (x (t + 1) : ℝ) | Filtration.piLE t]) x ∂P₀ :=
            (setIntegral_congr_ae hA_top (hce0.mono fun x hx _ ↦ hx.symm))
        _ = ∫ x in A, (x (t + 1) : ℝ) ∂P₀ :=
            setIntegral_condExp (Filtration.piLE.le t) hf_int0 hA
        _ = ∫ ω in ULift.down ⁻¹' A, (D (t + 1) ω : ℝ) ∂P := by
            rw [← hmap]
            exact setIntegral_map hA_top
              (measurable_from_top.comp (measurable_pi_apply (t + 1))).aestronglyMeasurable
              hdown.aemeasurable
    · have hV_sm : StronglyMeasurable[Filtration.piLE t]
          (fun x : ℕ → ℕ ↦ sesVar α β f₁ mse₁ (fun s ↦ (x s : ℝ)) (t + 1)) := by
        refine (@measurable_sesVar (ℕ → ℕ) (Filtration.piLE t)
          α β f₁ mse₁ (fun s x ↦ (x s : ℝ)) (t + 1) fun s hs ↦ ?_).stronglyMeasurable
        exact measurable_from_top.comp
          ((measurable_pi_apply (⟨s, Nat.lt_succ_iff.mp hs⟩ : Set.Iic t)).comp
            (comap_measurable (restrictLe t : (ℕ → ℕ) → Set.Iic t → ℕ)))
      have hV_sm_u : StronglyMeasurable[demandFiltration D hD t]
          (fun ω ↦ sesVar α β f₁ mse₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) := by
        rw [hfil t]
        exact hV_sm.comp_measurable
          (@comap_measurable (ULift.{u} (ℕ → ℕ)) (ℕ → ℕ) (Filtration.piLE t) ULift.down)
      have hg_meas0 : Measurable
          (fun x : ℕ → ℕ ↦ ((x (t + 1) : ℝ) - sesMean α f₁ (fun s ↦ (x s : ℝ)) (t + 1)) ^ 2) :=
        (((measurable_from_top.comp (measurable_pi_apply (t + 1))).sub
          (measurable_sesMean α f₁ fun s _ ↦
            measurable_from_top.comp (measurable_pi_apply s))).pow_const 2)
      have hg_int0 : Integrable
          (fun x : ℕ → ℕ ↦ ((x (t + 1) : ℝ) - sesMean α f₁ (fun s ↦ (x s : ℝ)) (t + 1)) ^ 2) P₀ :=
        ((hcons₀.memLp_demand (t + 1)).sub (hcons₀.memLp_sesMean (t + 1))).integrable_sq
      have hg_int : Integrable
          (fun ω ↦ ((D (t + 1) ω : ℝ) - sesMean α f₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) ^ 2) P :=
        (integrable_map_measure hg_meas0.aestronglyMeasurable hdown.aemeasurable).mp
          (hmap.symm ▸ hg_int0)
      have hV_int0 : Integrable
          (fun x : ℕ → ℕ ↦ sesVar α β f₁ mse₁ (fun s ↦ (x s : ℝ)) (t + 1)) P₀ :=
        hcons₀.integrable_sesVar (t + 1)
      have hV_int : Integrable
          (fun ω ↦ sesVar α β f₁ mse₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) P :=
        (integrable_map_measure (hV_sm.mono (Filtration.piLE.le t)).aestronglyMeasurable
          hdown.aemeasurable).mp (hmap.symm ▸ hV_int0)
      refine (ae_eq_condExp_of_forall_setIntegral_eq
        ((demandFiltration D hD).le t) hg_int
        (fun s _ _ ↦ hV_int.integrableOn) ?_ hV_sm_u.aestronglyMeasurable).symm
      intro S hS _
      rw [hfil t] at hS
      rcases hS with ⟨A, hA, rfl⟩
      have hA_top : MeasurableSet A := Filtration.piLE.le t A hA
      have hce0 := hcons₀.condExp_sq_sub_ae t
      rw [demandFiltration_eval_eq_piLE] at hce0
      calc
        ∫ ω in ULift.down ⁻¹' A, sesVar α β f₁ mse₁ (fun s ↦ (D s ω : ℝ)) (t + 1) ∂P
          = ∫ x in A, sesVar α β f₁ mse₁ (fun s ↦ (x s : ℝ)) (t + 1) ∂P₀ := by
            rw [← hmap]
            exact (setIntegral_map hA_top (hV_sm.mono (Filtration.piLE.le t)).aestronglyMeasurable
              hdown.aemeasurable).symm
        _ = ∫ x in A, (P₀[fun x : ℕ → ℕ ↦
              ((x (t + 1) : ℝ) - sesMean α f₁ (fun s ↦ (x s : ℝ)) (t + 1)) ^ 2 |
                Filtration.piLE t]) x ∂P₀ :=
            (setIntegral_congr_ae hA_top (hce0.mono fun x hx _ ↦ hx.symm))
        _ = ∫ x in A, ((x (t + 1) : ℝ) - sesMean α f₁ (fun s ↦ (x s : ℝ)) (t + 1)) ^ 2 ∂P₀ :=
            setIntegral_condExp (Filtration.piLE.le t) hg_int0 hA
        _ = ∫ ω in ULift.down ⁻¹' A,
              ((D (t + 1) ω : ℝ) - sesMean α f₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) ^ 2 ∂P := by
            rw [← hmap]
            exact setIntegral_map hA_top hg_meas0.aestronglyMeasurable hdown.aemeasurable

/-! ### Moments, autocorrelation, and lead-time error variance of `adanSESMeasure` -/

/-- Long-term unbiasedness of realized demand under `adanSESMeasure α α f₁ mse₁`:
`𝔼[ω t] = f₁` at every period `t : ℕ`. -/
theorem integral_demand_adanSESMeasure {α f₁ mse₁ : ℝ}
    (hf : IsNatMomentFeasible f₁ mse₁) (hα0 : 0 ≤ α) (hα1 : α < 1) (t : ℕ) :
    ∫ ω : ℕ → ℕ, (ω t : ℝ) ∂(adanSESMeasure α α f₁ mse₁) = f₁ :=
  (isSESConsistent_adanSESMeasure hf hα0 hα1).integral_demand_eq t

/-- Long-term unbiasedness of the SES mean forecast under `adanSESMeasure α α f₁ mse₁`:
`𝔼[sesMean α f₁ ω t] = f₁` at every period `t : ℕ`. -/
theorem integral_sesMean_adanSESMeasure {α f₁ mse₁ : ℝ}
    (hf : IsNatMomentFeasible f₁ mse₁) (hα0 : 0 ≤ α) (hα1 : α < 1) (t : ℕ) :
    ∫ ω : ℕ → ℕ, sesMean α f₁ (fun s ↦ (ω s : ℝ)) t ∂(adanSESMeasure α α f₁ mse₁) = f₁ :=
  (isSESConsistent_adanSESMeasure hf hα0 hα1).integral_sesMean_eq t

/-- Long-term unbiasedness of the SES MSE forecast under `adanSESMeasure α α f₁ mse₁`:
`𝔼[sesVar α α f₁ mse₁ ω t] = mse₁` at every period `t : ℕ`. -/
theorem integral_sesVar_adanSESMeasure {α f₁ mse₁ : ℝ}
    (hf : IsNatMomentFeasible f₁ mse₁) (hα0 : 0 ≤ α) (hα1 : α < 1) (t : ℕ) :
    ∫ ω : ℕ → ℕ, sesVar α α f₁ mse₁ (fun s ↦ (ω s : ℝ)) t ∂(adanSESMeasure α α f₁ mse₁) = mse₁ :=
  (isSESConsistent_adanSESMeasure hf hα0 hα1).integral_sesVar_eq t

/-- Unconditional demand variance growth `(1 + t * α ^ 2) * mse₁` under
`adanSESMeasure α α f₁ mse₁`. -/
theorem variance_demand_adanSESMeasure {α f₁ mse₁ : ℝ}
    (hf : IsNatMomentFeasible f₁ mse₁) (hα0 : 0 ≤ α) (hα1 : α < 1) (t : ℕ) :
    Var[fun ω : ℕ → ℕ ↦ (ω t : ℝ); adanSESMeasure α α f₁ mse₁] = (1 + t * α ^ 2) * mse₁ :=
  (isSESConsistent_adanSESMeasure hf hα0 hα1).variance_demand_eq t

/-- Autocorrelation covariance `Cov(ω s, ω t) = α * (1 + s * α) * mse₁` for `s < t` under
`adanSESMeasure α α f₁ mse₁`. -/
theorem cov_demand_adanSESMeasure_of_lt {α f₁ mse₁ : ℝ}
    (hf : IsNatMomentFeasible f₁ mse₁) (hα0 : 0 ≤ α) (hα1 : α < 1) {s t : ℕ} (hst : s < t) :
    cov[fun ω : ℕ → ℕ ↦ (ω s : ℝ), fun ω : ℕ → ℕ ↦ (ω t : ℝ); adanSESMeasure α α f₁ mse₁] =
      α * (1 + s * α) * mse₁ :=
  (isSESConsistent_adanSESMeasure hf hα0 hα1).cov_demand_eq_of_lt hst

/-- Strict positive autocorrelation `0 < Cov(ω s, ω t)` for `s < t` under `adanSESMeasure`
whenever `0 < α < 1` and `0 < mse₁`. -/
theorem cov_demand_adanSESMeasure_pos {α f₁ mse₁ : ℝ}
    (hf : IsNatMomentFeasible f₁ mse₁) (hα0 : 0 < α) (hα1 : α < 1) (hmse : 0 < mse₁)
    {s t : ℕ} (hst : s < t) :
    0 < cov[fun ω : ℕ → ℕ ↦ (ω s : ℝ), fun ω : ℕ → ℕ ↦ (ω t : ℝ); adanSESMeasure α α f₁ mse₁] := by
  rw [cov_demand_adanSESMeasure_of_lt hf hα0.le hα1 hst]
  have hs : 0 < 1 + (s : ℝ) * α := by positivity
  exact mul_pos (mul_pos hα0 hs) hmse

/-- Graves' lead-time forecast-error variance identity instantiated on `adanSESMeasure`. -/
theorem variance_leadTimeDemand_sub_sesMean_adanSESMeasure {α f₁ mse₁ : ℝ}
    (hf : IsNatMomentFeasible f₁ mse₁) (hα0 : 0 ≤ α) (hα1 : α < 1) (t L : ℕ) :
    Var[fun ω : ℕ → ℕ ↦ leadTimeDemand (fun s ↦ (ω s : ℝ)) t L -
        (L : ℝ) * sesMean α f₁ (fun s ↦ (ω s : ℝ)) t; adanSESMeasure α α f₁ mse₁] =
      mse₁ * ((L : ℝ) * gravesInflationFactor α L) :=
  (isSESConsistent_adanSESMeasure hf hα0 hα1).variance_leadTimeDemand_sub_sesMean t L

private lemma measurable_leadTimeDemand_zero (L : ℕ) :
    Measurable (fun d : ℕ → ℕ ↦ leadTimeDemand (fun s ↦ (d s : ℝ)) 0 L) := by
  simp_rw [leadTimeDemand_apply, zero_add]
  exact Finset.measurable_sum (Finset.range L) fun k _ ↦
    measurable_from_top.comp (measurable_pi_apply k)

/-- Under i.i.d. Monte Carlo sampling `Measure.pi (fun _ : κ ↦ adanSESMeasure α β f₁ mse₁)`, the
empirical CDF of `L`-period lead-time demand scenarios is an unbiased estimator of the exact
`L`-period lead-time demand CDF of `adanSESMeasure`. -/
theorem integral_empiricalCdf_leadTimeDemand_adanSESMeasure {κ : Type*} [Fintype κ] [Nonempty κ]
    (α β f₁ mse₁ : ℝ) (L : ℕ) (y : ℝ) :
    ∫ ω : κ → ℕ → ℕ,
      empiricalCdfOfFintype
        (fun i : κ ↦ leadTimeDemand (fun s ↦ (ω i s : ℝ)) 0 L) y
      ∂(Measure.pi fun _ : κ ↦ adanSESMeasure α β f₁ mse₁) =
        cdf ((adanSESMeasure α β f₁ mse₁).map
          (fun d : ℕ → ℕ ↦ leadTimeDemand (fun s ↦ (d s : ℝ)) 0 L)) y := by
  let P₀ : Measure (ℕ → ℕ) := adanSESMeasure α β f₁ mse₁
  let g : (ℕ → ℕ) → ℝ := fun d ↦ leadTimeDemand (fun s ↦ (d s : ℝ)) 0 L
  have hg : Measurable g := measurable_leadTimeDemand_zero L
  let Q : Measure ℝ := P₀.map g
  let _ : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let X : κ → (κ → ℕ → ℕ) → ℝ := fun i ω ↦ g (ω i)
  have hX : ∀ i : κ, Measurable (X i) := fun i ↦ hg.comp (measurable_pi_apply i)
  have hmap : ∀ i : κ, (Measure.pi fun _ : κ ↦ P₀).map (X i) = Q := by
    intro i
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : κ ↦ P₀) i
    change ((Measure.pi fun _ : κ ↦ P₀).map (g ∘ Function.eval i)) = P₀.map g
    rw [← Measure.map_map hg (measurable_pi_apply i), hmp.map_eq]
  exact ProbabilityTheory.integral_empiricalCdfOfFintype (Q := Q) hX hmap y

/-- Exact `O(1 / |κ|)` Bernoulli variance of the empirical CDF of `L`-period lead-time demand
scenarios drawn i.i.d. from `adanSESMeasure α β f₁ mse₁`. -/
theorem variance_empiricalCdf_leadTimeDemand_adanSESMeasure {κ : Type*} [Fintype κ] [Nonempty κ]
    (α β f₁ mse₁ : ℝ) (L : ℕ) (y : ℝ) :
    Var[fun ω : κ → ℕ → ℕ ↦
      empiricalCdfOfFintype
        (fun i : κ ↦ leadTimeDemand (fun s ↦ (ω i s : ℝ)) 0 L) y;
      Measure.pi fun _ : κ ↦ adanSESMeasure α β f₁ mse₁] =
        (let F := cdf ((adanSESMeasure α β f₁ mse₁).map
          (fun d : ℕ → ℕ ↦ leadTimeDemand (fun s ↦ (d s : ℝ)) 0 L)) y
        F * (1 - F) / (Fintype.card κ : ℝ)) := by
  let P₀ : Measure (ℕ → ℕ) := adanSESMeasure α β f₁ mse₁
  let g : (ℕ → ℕ) → ℝ := fun d ↦ leadTimeDemand (fun s ↦ (d s : ℝ)) 0 L
  have hg : Measurable g := measurable_leadTimeDemand_zero L
  let Q : Measure ℝ := P₀.map g
  let _ : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let X : κ → (κ → ℕ → ℕ) → ℝ := fun i ω ↦ g (ω i)
  have hX : ∀ i : κ, Measurable (X i) := fun i ↦ hg.comp (measurable_pi_apply i)
  have hmap : ∀ i : κ, (Measure.pi fun _ : κ ↦ P₀).map (X i) = Q := by
    intro i
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : κ ↦ P₀) i
    change ((Measure.pi fun _ : κ ↦ P₀).map (g ∘ Function.eval i)) = P₀.map g
    rw [← Measure.map_map hg (measurable_pi_apply i), hmp.map_eq]
  have hind : iIndepFun X (Measure.pi fun _ : κ ↦ P₀) :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ hg.aemeasurable
  have hcov := ProbabilityTheory.covariance_empiricalCdfOfFintype (Q := Q) hX hmap
    (fun i j hij ↦ hind.indepFun hij) y y
  have hm_emp : Measurable (fun ω : κ → ℕ → ℕ ↦
      empiricalCdfOfFintype (fun i : κ ↦ X i ω) y) :=
    (ProbabilityTheory.measurable_empiricalCdfOfFintype_apply y).comp
      (measurable_pi_iff.mpr hX)
  rw [← ProbabilityTheory.covariance_self hm_emp.aemeasurable]
  change cov[fun ω ↦ empiricalCdfOfFintype (fun i ↦ X i ω) y,
      fun ω ↦ empiricalCdfOfFintype (fun i ↦ X i ω) y; Measure.pi fun _ : κ ↦ P₀] =
    cdf Q y * (1 - cdf Q y) / (Fintype.card κ : ℝ)
  rw [hcov, min_self]
  ring

/-! ### MSE upward revision, Adan dispersion evolution, and spare-parts benchmark -/

/-- For `0 < β`, the SES MSE forecast `sesVar α β f₁ mse₁ d` increases strictly from period `t` to
`t + 1` if and only if the squared forecast error `(d t - sesMean α f₁ d t) ^ 2` exceeds the
current MSE estimate `sesVar α β f₁ mse₁ d t`. -/
theorem sesVar_lt_succ_iff {α β f₁ mse₁ : ℝ} (hβ : 0 < β) (d : ℕ → ℝ) (t : ℕ) :
    sesVar α β f₁ mse₁ d t < sesVar α β f₁ mse₁ d (t + 1) ↔
      sesVar α β f₁ mse₁ d t < (d t - sesMean α f₁ d t) ^ 2 := by
  rw [sesVar_succ]
  constructor <;> intro h
  · have hmul : 0 < β * ((d t - sesMean α f₁ d t) ^ 2 - sesVar α β f₁ mse₁ d t) := by linarith
    have hpos : 0 < (d t - sesMean α f₁ d t) ^ 2 - sesVar α β f₁ mse₁ d t :=
      (mul_pos_iff_of_pos_left hβ).mp hmul
    linarith
  · have hmul : 0 < β * ((d t - sesMean α f₁ d t) ^ 2 - sesVar α β f₁ mse₁ d t) :=
      mul_pos hβ (sub_pos.mpr h)
    linarith

/-- Time-`t` Adan–van Eenige–Resing dispersion parameter
`a_t = σ_t ^ 2 / μ_t ^ 2 - 1 / μ_t` along an SES forecast trajectory. -/
def sesDispersion (α β f₁ mse₁ : ℝ) (d : ℕ → ℝ) (t : ℕ) : ℝ :=
  adanDispersion (sesMean α f₁ d t) (sesVar α β f₁ mse₁ d t)

/-- Definitional unfolding of `sesDispersion`. -/
theorem sesDispersion_def (α β f₁ mse₁ : ℝ) (d : ℕ → ℝ) :
    sesDispersion α β f₁ mse₁ d =
      fun t ↦ adanDispersion (sesMean α f₁ d t) (sesVar α β f₁ mse₁ d t) := by
  rfl

/-- Evaluation formula for `sesDispersion`. -/
@[simp, grind =]
theorem sesDispersion_apply (α β f₁ mse₁ : ℝ) (d : ℕ → ℝ) (t : ℕ) :
    sesDispersion α β f₁ mse₁ d t =
      adanDispersion (sesMean α f₁ d t) (sesVar α β f₁ mse₁ d t) := by
  rfl

/-- Uniform lower bound `-1 ≤ sesDispersion α α f₁ mse₁ d t` along any non-negative integer demand
trajectory when `(f₁, mse₁)` is feasible with `0 < f₁` and `α ∈ [0, 1)`. -/
theorem neg_one_le_sesDispersion {α f₁ mse₁ : ℝ} (hf₁ : 0 < f₁)
    (hmse₁ : natMomentLowerBound f₁ ≤ mse₁) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (d : ℕ → ℕ) (t : ℕ) :
    -1 ≤ sesDispersion α α f₁ mse₁ (fun s ↦ (d s : ℝ)) t := by
  rw [sesDispersion_apply]
  have hμ_pos : 0 < sesMean α f₁ (fun s ↦ (d s : ℝ)) t :=
    sesMean_pos hα0 hα1 hf₁ fun s _ ↦ Nat.cast_nonneg (d s)
  have hfeas := ses_isNatMomentFeasible (IsNatMomentFeasible.of_pos hf₁ hmse₁) hα0 hα1 d t
  exact neg_one_le_adanDispersion hμ_pos hfeas.2.2

/-- Concrete witness of Adan distribution-class switching from identical initial parameters
`(f₁, mse₁, α) = (10, 60, 1 / 20)`: initially `sesDispersion = 1 / 2 ∈ (0, 1)` (negative-binomial
mixture regime), after eight zero-demand periods `1 ≤ sesDispersion` (switching to the geometric
mixture regime), whereas under sustained demand `d ≡ 12` the dispersion remains strictly inside
`(0, 1)`. -/
theorem sesDispersion_regime_switch_example :
    IsNatMomentFeasible 10 60 ∧
      sesDispersion (1 / 20) (1 / 20) 10 60 (fun _ ↦ 0) 0 = 1 / 2 ∧
      1 ≤ sesDispersion (1 / 20) (1 / 20) 10 60 (fun _ ↦ 0) 8 ∧
      0 < sesDispersion (1 / 20) (1 / 20) 10 60 (fun _ ↦ 12) 8 ∧
      sesDispersion (1 / 20) (1 / 20) 10 60 (fun _ ↦ 12) 8 < 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isNatMomentFeasible_iff, natMomentLowerBound_def]
    have hfl : ⌊(10 : ℝ)⌋₊ = 10 := by norm_num
    rw [hfl]
    norm_num
  · simp [sesDispersion_apply, adanDispersion_def]
    norm_num
  · simp [sesDispersion_apply, adanDispersion_def, sesMean_succ, sesMean_zero,
      sesVar_succ, sesVar_zero]
    norm_num
  · simp [sesDispersion_apply, adanDispersion_def, sesMean_succ, sesMean_zero,
      sesVar_succ, sesVar_zero]
    norm_num
  · simp [sesDispersion_apply, adanDispersion_def, sesMean_succ, sesMean_zero,
      sesVar_succ, sesVar_zero]
    norm_num

/-- End-to-end joint verification on a low-volume intermittent spare-parts parameter configuration
(`f₁ = 1 / 5`, `mse₁ = 16`, `α = 1 / 10`, lead time `l = 5`, review-plus-lead window `L = 6`,
holding cost `h = 1`, penalty cost `p = 9`): `(f₁, mse₁)` is feasible on `ℕ` in the
geometric-mixture regime (`1 ≤ adanDispersion`), `adanSESMeasure` is SES-consistent with strictly
positive autocorrelation, target fractile `newsvendorCriticalFractile 1 9 = 9 / 10`, strict Graves
base-stock inflation `stationaryBaseStock < gravesBaseStock`, and unbiased `10,000`-scenario
empirical lead-time demand CDF estimation. -/
theorem spareParts_benchmark_dgp :
    IsNatMomentFeasible (1 / 5) 16 ∧
      1 ≤ adanDispersion (1 / 5) 16 ∧
      IsSESConsistent (adanSESMeasure (1 / 10) (1 / 10) (1 / 5) 16) (fun t ω ↦ ω t)
        (1 / 10) (1 / 10) (1 / 5) 16 ∧
      0 < cov[fun ω : ℕ → ℕ ↦ (ω 0 : ℝ), fun ω : ℕ → ℕ ↦ (ω 1 : ℝ);
        adanSESMeasure (1 / 10) (1 / 10) (1 / 5) 16] ∧
      newsvendorCriticalFractile 1 9 = 9 / 10 ∧
      stationaryBaseStock (1 / 5) 4 (newsvendorCriticalFractile 1 9) 6 <
        gravesBaseStock (1 / 5) 4 (1 / 10) (newsvendorCriticalFractile 1 9) 6 ∧
      ∀ y : ℝ,
        ∫ ω : Fin 10000 → ℕ → ℕ,
          empiricalCdfOfFintype
            (fun i : Fin 10000 ↦ leadTimeDemand (fun s ↦ (ω i s : ℝ)) 0 6) y
          ∂(Measure.pi fun _ : Fin 10000 ↦ adanSESMeasure (1 / 10) (1 / 10) (1 / 5) 16) =
            cdf ((adanSESMeasure (1 / 10) (1 / 10) (1 / 5) 16).map
              (fun d : ℕ → ℕ ↦ leadTimeDemand (fun s ↦ (d s : ℝ)) 0 6)) y := by
  have hfeas : IsNatMomentFeasible (1 / 5) 16 := by
    rw [isNatMomentFeasible_iff, natMomentLowerBound_def, Nat.floor_eq_zero.mpr (by norm_num)]
    norm_num
  refine ⟨hfeas, ?_, isSESConsistent_adanSESMeasure hfeas (by norm_num) (by norm_num),
    cov_demand_adanSESMeasure_pos hfeas (by norm_num) (by norm_num) (by norm_num) Nat.zero_lt_one,
    by rw [newsvendorCriticalFractile_apply]; norm_num,
    stationaryBaseStock_lt_gravesBaseStock_criticalFractile (1 / 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    fun y ↦ integral_empiricalCdf_leadTimeDemand_adanSESMeasure (1 / 10) (1 / 10) (1 / 5) 16 6 y⟩
  rw [adanDispersion_def]
  norm_num

end

end Papers.arxiv_2312_11273

end
