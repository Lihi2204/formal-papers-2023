module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Eamaz, Farhang Yeganegi, Mojtaba
   Soltanalian, "Matrix Completion from One-Bit Dither Samples", arXiv:2310.03224 (v1),
   https://arxiv.org/abs/2310.03224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.GaussianLinearForm
public import PaperLib.Probability.GenericChaining.FerniqueTalagrand
public import Papers.arxiv_2310_03224.Convergence

import PaperLib.Probability.GenericChaining.HalfSpaceCover

/-!
# Randomized Sketched OB-SVT and Noisy Convergence Guarantees

Formalization of Section IV.B Theorem 5, Section IV.C Proposition 1, and Appendices E and G of
Arian Eamaz, Farhang Yeganegi, and Mojtaba Soltanalian, *"Matrix Completion from One-Bit Dither
Samples"* (`arXiv:2310.03224v1`), under standard Lean axioms.

## Main declarations

- **Gaussian positive-part maximum bounds**:
  `Papers.arxiv_2310_03224.integral_sup'_posPart_pi_gaussian_ge`,
  `Papers.arxiv_2310_03224.gaussian_posPart_sup_expectation_ge`,
  `Papers.arxiv_2310_03224.gaussian_posPart_sup_expectation_posPart_ge`,
  `Papers.arxiv_2310_03224.sq_integral_sup'_posPart_le_integral_sum_sq`.
- **Theorem 5 (`\label{ST_theo3}`, Appendix E `\label{Stephania_4}`)**:
  `Papers.arxiv_2310_03224.randomizedObSvt_residual_descent`,
  `Papers.arxiv_2310_03224.randomizedObSvt_linfty_descent`,
  `Papers.arxiv_2310_03224.theorem5_randomizedObSvt_convergence_maskProj`,
  `Papers.arxiv_2310_03224.theorem5_randomizedObSvt_convergence`,
  `Papers.arxiv_2310_03224.theorem5_randomizedObSvt_convergence_const_ys_of_eq`,
  `Papers.arxiv_2310_03224.exists_feasible_ne_violating_theorem5`,
  `Papers.arxiv_2310_03224.exists_nonzero_residual_no_deterministic_ys_upper_bound`.
- **Proposition 1 (`\label{prop_1}`, Appendix G `\label{ghadboland_1}`)**:
  `Papers.arxiv_2310_03224.half_sq_frobeniusNorm_sub_sub_le`,
  `Papers.arxiv_2310_03224.proposition1_noisy_obSvtI_descent`,
  `Papers.arxiv_2310_03224.proposition1_noisy_obSvtI_nonincreasing`,
  `Papers.arxiv_2310_03224.proposition1_noisy_obSvtII_descent_maskProj`,
  `Papers.arxiv_2310_03224.proposition1_noisy_obSvtII_descent`,
  `Papers.arxiv_2310_03224.proposition1_noisy_obSvtII_nonincreasing_maskProj`,
  `Papers.arxiv_2310_03224.proposition1_noisy_obSvtII_nonincreasing`,
  `Papers.arxiv_2310_03224.proposition1_noisy_randomizedObSvt_descent_maskProj`,
  `Papers.arxiv_2310_03224.proposition1_noisy_randomizedObSvt_descent`,
  `Papers.arxiv_2310_03224.proposition1_noisy_randomizedObSvt_nonincreasing`.
- **Joint `2 × 2` intended-domain witness**:
  `Papers.arxiv_2310_03224.randomizedAndNoisy_twoByTwo_nonvacuity`.

## Source correspondence

- `OB-MC-ver02.tex`: Section IV.B, Section IV.C, Appendix E
  (`\label{Stephania_4}`, `\label{MySt_100}`–`\label{MySt_200}`), and Appendix G
  (`\label{ghadboland_1}`, `\label{MySteph_1}`–`\label{kvm_25}`).

## Formalization Notes

- Theorem 5 (`\label{ST_theo3}`, Appendix E `\label{Stephania_4}`): (1) Hoffman's inequality
  requires active violation `A_{ℓ₀}(X^{(k)}) ≤ A_{ℓ₀}(X) ≤ t_{ℓ₀}` on block `ℓ₀`; when
  `t < A(X)` and `A(X^{(k)}) = t` with `X^{(k)} ≠ X`, strict descent fails
  (`exists_feasible_ne_violating_theorem5`). (2) When the block residual `t_{ℓ₀} - A_{ℓ₀}(X^{(k)})`
  is nonzero and `0 < δ_k`, no constant deterministic `y_s ∈ ℝ^s` satisfies `y_s^{(k)} ≤ y_s` a.e.
  under the Gaussian sketch (`exists_nonzero_residual_no_deterministic_ys_upper_bound`), so `y_s(θ)`
  is sketch-dependent.
-/

public section

namespace Papers.arxiv_2310_03224

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### Private Helpers -/

section PrivateHelpers

private lemma integrable_finset_sup' {Θ ι : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Θ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun θ ↦ s.sup' hs (fun i ↦ f i θ)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s _ ih =>
    by_cases hse : s.Nonempty
    · have hfun : (fun θ ↦ (insert a s).sup' hs (fun i ↦ f i θ)) =
          fun θ ↦ f a θ ⊔ s.sup' hse (fun i ↦ f i θ) := by
        ext θ; rw [Finset.sup'_insert (H := hse)]
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).sup
        (ih hse fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at hse
      subst hse
      simpa using hf a (Finset.mem_insert_self a ∅)

private lemma sq_integral_le_integral_sq {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsProbabilityMeasure μ] {f : Θ → ℝ}
    (hf1 : Integrable f μ) (hf2 : Integrable (fun θ ↦ (f θ) ^ 2) μ) :
    (∫ θ, f θ ∂μ) ^ 2 ≤ ∫ θ, (f θ) ^ 2 ∂μ := by
  let c : ℝ := ∫ θ, f θ ∂μ
  have hnn : 0 ≤ ∫ θ, (f θ - c) ^ 2 ∂μ := integral_nonneg fun θ ↦ sq_nonneg _
  have hid : (fun θ ↦ (f θ - c) ^ 2) = fun θ ↦ (f θ) ^ 2 - 2 * c * f θ + c ^ 2 := by
    ext θ; ring
  have h1 : Integrable (fun θ ↦ (f θ) ^ 2 - 2 * c * f θ) μ :=
    hf2.sub (hf1.const_mul (2 * c))
  rw [hid, integral_add h1 (integrable_const _),
    integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hnn
  dsimp only [c] at hnn
  linarith

private lemma hasLaw_mulVec_of_iIndepFun_gaussianReal {I J Θ : Type*}
    [MeasurableSpace Θ] {μ : Measure Θ} {s : ℕ}
    (Ω : Finset (I × J)) {G : Θ → Matrix (Fin s) Ω ℝ}
    (hindep : iIndepFun (fun (p : Fin s × Ω) (θ : Θ) ↦ G θ p.1 p.2) μ)
    (hG : ∀ p : Fin s × Ω, HasLaw (fun θ ↦ G θ p.1 p.2) (gaussianReal 0 1) μ)
    (u : Ω → ℝ) :
    HasLaw (fun θ ↦ G θ *ᵥ u)
      ((Measure.pi fun _ : Fin s ↦ gaussianReal 0 1).map
        (fun η row ↦ Real.sqrt (∑ ω : Ω, (u ω) ^ 2) * η row)) μ := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let πMat : Measure (Fin s × Ω → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let γRow : Measure (Ω → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let γGrid : Measure (Fin s → (Ω → ℝ)) := Measure.pi fun _ ↦ γRow
  let νs : Measure (Fin s → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let r : ℝ := Real.sqrt (∑ ω : Ω, (u ω) ^ 2)
  let L : (Fin s × Ω → ℝ) → (Fin s → ℝ) := fun M row ↦ ∑ ω : Ω, M (row, ω) * u ω
  have hL_meas : Measurable L := measurable_pi_iff.mpr fun row ↦
    Finset.measurable_sum Finset.univ fun ω _ ↦ (measurable_pi_apply (row, ω)).mul measurable_const
  have hLawL : HasLaw (fun θ ↦ G θ *ᵥ u) (πMat.map L) μ := by
    have hcomp := (hasLaw_map (P := πMat) hL_meas.aemeasurable).comp (hindep.hasLaw_pi hG)
    have hfn : L ∘ (fun θ (p : Fin s × Ω) ↦ G θ p.1 p.2) = fun θ ↦ G θ *ᵥ u := by
      ext θ row; simp [L, Matrix.mulVec, dotProduct]
    rwa [hfn] at hcomp
  let curryInv : (Fin s → (Ω → ℝ)) → (Fin s × Ω → ℝ) := fun g p ↦ g p.1 p.2
  have hcurry_meas : Measurable curryInv := measurable_pi_iff.mpr fun p ↦
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hcurry_map : γGrid.map curryInv = πMat := by
    refine (Measure.pi_eq fun S hS ↦ ?_).symm
    have hpre : curryInv ⁻¹' (Set.univ.pi S) =
        Set.univ.pi (fun row : Fin s ↦ Set.univ.pi (fun ω : Ω ↦ S (row, ω))) := by
      ext g; simp [curryInv, Set.mem_pi]
    dsimp only [γGrid, γRow, πMat]
    rw [Measure.map_apply hcurry_meas (.univ_pi hS), hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi, Fintype.prod_prod_type]
  let rowDot : (Ω → ℝ) → ℝ := fun v ↦ ∑ ω : Ω, v ω * u ω
  have hrowDot_meas : Measurable rowDot :=
    Finset.measurable_sum Finset.univ fun ω _ ↦ (measurable_pi_apply ω).mul measurable_const
  have hrowDot_law : γRow.map rowDot = (gaussianReal 0 1).map (fun x : ℝ ↦ r * x) := by
    let e : Fin (Fintype.card Ω) ≃ Ω := (Fintype.equivFin Ω).symm
    let Φ : (Fin (Fintype.card Ω) → ℝ) ≃ᵐ (Ω → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e
    have hmap := (measurePreserving_piCongrLeft (fun _ : Ω ↦ gaussianReal 0 1) e).map_eq
    have hsum_comp : rowDot ∘ Φ = fun x ↦ ∑ k, u (e k) * x k := by
      ext x
      simp only [Function.comp_apply, rowDot, Φ]
      rw [← e.sum_comp]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [MeasurableEquiv.piCongrLeft_apply_apply]; ring
    have hlaw_fin := hasLaw_sum_mul_pi_gaussianReal (fun k ↦ u (e k))
    rw [e.sum_comp fun ω ↦ (u ω) ^ 2] at hlaw_fin
    have h1 : γRow.map rowDot = gaussianReal 0 (Real.toNNReal (∑ ω : Ω, (u ω) ^ 2)) := by
      dsimp only [γRow]
      rw [← hmap, Measure.map_map hrowDot_meas Φ.measurable, hsum_comp, hlaw_fin.map_eq]
    have hmul := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) r
    have hr_nn : NNReal.mk (r ^ 2) (sq_nonneg r) * 1 = Real.toNNReal (∑ ω : Ω, (u ω) ^ 2) := by
      ext
      simp [r, Real.sq_sqrt (Finset.sum_nonneg fun ω _ ↦ sq_nonneg (u ω)),
        Real.coe_toNNReal _ (Finset.sum_nonneg fun ω _ ↦ sq_nonneg (u ω))]
    rw [mul_zero, hr_nn] at hmul
    exact h1.trans hmul.map_eq.symm
  have hpi_eq : πMat.map L = νs.map (fun η row ↦ r * η row) := by
    rw [← hcurry_map, Measure.map_map hL_meas hcurry_meas,
      show L ∘ curryInv = fun g row ↦ rowDot (g row) from rfl,
      Measure.pi_map_pi (fun _ ↦ hrowDot_meas.aemeasurable)]
    simp_rw [hrowDot_law]
    rw [← Measure.pi_map_pi (fun _ : Fin s ↦ (measurable_const_mul r).aemeasurable)]
  rwa [hpi_eq] at hLawL

private lemma hasLaw_row_mulVec_of_iIndepFun {I J Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    {s : ℕ} (Ω : Finset (I × J)) {G : Θ → Matrix (Fin s) Ω ℝ}
    (hindep : iIndepFun (fun (p : Fin s × Ω) (θ : Θ) ↦ G θ p.1 p.2) μ)
    (hG : ∀ p : Fin s × Ω, HasLaw (fun θ ↦ G θ p.1 p.2) (gaussianReal 0 1) μ)
    (u : Ω → ℝ) (row : Fin s) :
    HasLaw (fun θ ↦ (G θ *ᵥ u) row)
      (gaussianReal 0 (Real.toNNReal (∑ ω : Ω, (u ω) ^ 2))) μ := by
  have hmat := hasLaw_mulVec_of_iIndepFun_gaussianReal Ω hindep hG u
  have heval : HasLaw (fun v : Fin s → ℝ ↦ v row)
      (gaussianReal 0 (Real.toNNReal (∑ ω : Ω, (u ω) ^ 2)))
      ((Measure.pi fun _ : Fin s ↦ gaussianReal 0 1).map
        (fun η r₀ ↦ Real.sqrt (∑ ω : Ω, (u ω) ^ 2) * η r₀)) := by
    refine ⟨(measurable_pi_apply row).aemeasurable, ?_⟩
    rw [Measure.map_map (measurable_pi_apply row)
      (measurable_pi_iff.mpr fun r₀ ↦ (measurable_pi_apply r₀).const_mul _)]
    have hcomp : ((fun v : Fin s → ℝ ↦ v row) ∘
        (fun (η : Fin s → ℝ) r₀ ↦ Real.sqrt (∑ ω : Ω, (u ω) ^ 2) * η r₀)) =
        (fun x : ℝ ↦ Real.sqrt (∑ ω : Ω, (u ω) ^ 2) * x) ∘ (fun η : Fin s → ℝ ↦ η row) := rfl
    have hmap1 : Measure.map ((fun x : ℝ ↦ Real.sqrt (∑ ω : Ω, (u ω) ^ 2) * x) ∘
        (fun η : Fin s → ℝ ↦ η row)) (Measure.pi fun _ : Fin s ↦ gaussianReal 0 1) =
        Measure.map (fun x : ℝ ↦ Real.sqrt (∑ ω : Ω, (u ω) ^ 2) * x)
          (Measure.map (fun η : Fin s → ℝ ↦ η row)
            (Measure.pi fun _ : Fin s ↦ gaussianReal 0 1)) :=
      (Measure.map_map (measurable_const_mul (Real.sqrt (∑ ω : Ω, (u ω) ^ 2)))
        (measurable_pi_apply row)).symm
    rw [hcomp, hmap1,
      show (Measure.pi fun _ : Fin s ↦ gaussianReal 0 1).map (fun η : Fin s → ℝ ↦ η row) =
          gaussianReal 0 1 from
        (measurePreserving_eval (fun _ : Fin s ↦ gaussianReal 0 1) row).map_eq]
    have hmul := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1))
      (Real.sqrt (∑ ω : Ω, (u ω) ^ 2))
    have hv : NNReal.mk (Real.sqrt (∑ ω : Ω, (u ω) ^ 2) ^ 2) (sq_nonneg _) * 1 =
        Real.toNNReal (∑ ω : Ω, (u ω) ^ 2) := by
      ext
      simp [Real.sq_sqrt (Finset.sum_nonneg fun ω _ ↦ sq_nonneg (u ω)),
        Real.coe_toNNReal _ (Finset.sum_nonneg fun ω _ ↦ sq_nonneg (u ω))]
    rw [mul_zero, hv] at hmul
    exact hmul.map_eq
  exact heval.comp hmat

private lemma integrable_sup'_posPart_mulVec {I J Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    {s : ℕ} (hs : 0 < s) (Ω : Finset (I × J)) {G : Θ → Matrix (Fin s) Ω ℝ}
    (hindep : iIndepFun (fun (p : Fin s × Ω) (θ : Θ) ↦ G θ p.1 p.2) μ)
    (hG : ∀ p : Fin s × Ω, HasLaw (fun θ ↦ G θ p.1 p.2) (gaussianReal 0 1) μ)
    (u : Ω → ℝ) :
    Integrable (fun θ ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hs⟩⟩)
      (fun row ↦ posPart ((G θ *ᵥ u) row))) μ := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  refine integrable_finset_sup' _ fun row _ ↦ ?_
  have hint := (hasLaw_row_mulVec_of_iIndepFun Ω hindep hG u row).integrable
    ((memLp_id_gaussianReal 1).integrable le_rfl)
  rw [show (fun θ ↦ posPart ((G θ *ᵥ u) row)) = fun θ ↦ ((G θ *ᵥ u) row) ⊔ 0 from
    funext fun θ ↦ posPart_def _]
  exact hint.sup (integrable_const 0)

private lemma integrable_sum_sq_posPart_mulVec {I J Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    {s : ℕ} (Ω : Finset (I × J)) {G : Θ → Matrix (Fin s) Ω ℝ}
    (hindep : iIndepFun (fun (p : Fin s × Ω) (θ : Θ) ↦ G θ p.1 p.2) μ)
    (hG : ∀ p : Fin s × Ω, HasLaw (fun θ ↦ G θ p.1 p.2) (gaussianReal 0 1) μ)
    (u : Ω → ℝ) :
    Integrable (fun θ ↦ ∑ row : Fin s, (posPart ((G θ *ᵥ u) row)) ^ 2) μ := by
  refine integrable_finsetSum Finset.univ fun row _ ↦ ?_
  have hlaw := hasLaw_row_mulVec_of_iIndepFun Ω hindep hG u row
  have hsq : Integrable (fun θ ↦ ((G θ *ᵥ u) row) ^ 2) μ :=
    (hlaw.memLp (memLp_id_gaussianReal 2)).integrable_sq
  have hmeas : AEStronglyMeasurable (fun θ ↦ (posPart ((G θ *ᵥ u) row)) ^ 2) μ := by
    have hcont : Continuous (fun x : ℝ ↦ (posPart x) ^ 2) := by
      rw [show (fun x : ℝ ↦ (posPart x) ^ 2) = fun x ↦ (max x 0) ^ 2 from
        funext fun x ↦ by rw [posPart_def]]
      exact (continuous_id.max continuous_const).pow 2
    exact hcont.comp_aestronglyMeasurable hlaw.aemeasurable.aestronglyMeasurable
  exact hsq.mono' hmeas (Filter.Eventually.of_forall fun θ ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_posPart_le_sq _)

private lemma integrable_sq_sup'_posPart_mulVec {I J Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} {s : ℕ} (hs : 0 < s) (Ω : Finset (I × J)) {G : Θ → Matrix (Fin s) Ω ℝ}
    (hindep : iIndepFun (fun (p : Fin s × Ω) (θ : Θ) ↦ G θ p.1 p.2) μ)
    (hG : ∀ p : Fin s × Ω, HasLaw (fun θ ↦ G θ p.1 p.2) (gaussianReal 0 1) μ)
    (u : Ω → ℝ) :
    Integrable (fun θ ↦ (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hs⟩⟩)
      (fun row ↦ posPart ((G θ *ᵥ u) row))) ^ 2) μ := by
  have hint1 := integrable_sup'_posPart_mulVec hs Ω hindep hG u
  refine (integrable_sum_sq_posPart_mulVec Ω hindep hG u).mono'
    ((continuous_pow 2).comp_aestronglyMeasurable hint1.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  obtain ⟨row₀, _, hrow₀⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hs⟩⟩) (fun row ↦ posPart ((G θ *ᵥ u) row))
  rw [hrow₀]
  exact Finset.single_le_sum (f := fun row : Fin s ↦ (posPart ((G θ *ᵥ u) row)) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ row₀)

open scoped Matrix.Norms.Frobenius in
private lemma sq_frobeniusNorm_diagonal_fin2 (a b : ℝ) :
    ‖Matrix.diagonal ![a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply]
  simp only [Fin.sum_univ_two, Matrix.diagonal_apply]
  norm_num; ring

private lemma obSvtIPrimal_eq_diagonal_fin2 {m : ℕ}
    (Ω : Finset (Fin 2 × Fin 2)) (R : Fin m → Matrix (Fin 2) (Fin 2) ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) (y : Fin m × Ω → ℝ) {a b : ℝ}
    (hadj : oneBitMCAdjoint Ω R y = Matrix.diagonal ![a, b]) :
    obSvtIPrimal Ω R τ y = Matrix.diagonal ![Real.softThreshold τ a, Real.softThreshold τ b] := by
  rw [obSvtIPrimal_def, hadj, Matrix.singularValueThreshold_diagonal _ hτ]
  congr 1; funext i; fin_cases i <;> rfl

end PrivateHelpers

/-! ### 1. Gaussian Linear-Form and Positive-Part Maximum Lower Bounds -/

section GaussianLinearFormBounds

/-- Expected maximum of positive parts of `s ≥ 2` i.i.d. standard Gaussians (`gaussianReal 0 1`):
`(1 / 256) * √(log s) ≤ ∫ η, sup_row (η_row)⁺ ∂(Measure.pi fun _ ↦ gaussianReal 0 1)`. -/
theorem integral_sup'_posPart_pi_gaussian_ge {s : ℕ} (hs : 2 ≤ s) :
    (1 / 256 : ℝ) * Real.sqrt (Real.log s) ≤
      ∫ η : Fin s → ℝ,
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun row ↦ posPart (η row))
        ∂(Measure.pi fun _ : Fin s ↦ gaussianReal 0 1) := by
  let hs_ne : (Finset.univ : Finset (Fin s)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let ν : Measure (Fin s → ℝ) := Measure.pi fun _ : Fin s ↦ gaussianReal 0 1
  have hbase := ProbabilityTheory.const_mul_sqrt_log_le_integral_sup'_pi_gaussian hs
  have hstd : stdGaussian (EuclideanSpace ℝ (Fin s)) = ν.map (WithLp.toLp 2) :=
    (ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin s)).symm
  have hcont : Continuous (fun g : EuclideanSpace ℝ (Fin s) ↦
      Finset.univ.sup' hs_ne (fun i ↦ g i)) :=
    Continuous.finset_sup'_apply hs_ne (f := fun i (g : EuclideanSpace ℝ (Fin s)) ↦ g.ofLp i)
      fun i _ ↦ (EuclideanSpace.proj i).continuous
  rw [hstd, integral_map (WithLp.measurable_toLp 2 _).aemeasurable
    (hstd ▸ hcont.aestronglyMeasurable)] at hbase
  have hcoord : ∀ row ∈ (Finset.univ : Finset (Fin s)), Integrable (fun η : Fin s → ℝ ↦ η row) ν :=
    fun row _ ↦ (measurePreserving_eval (fun _ : Fin s ↦ gaussianReal 0 1) row).hasLaw.integrable
      ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hint_raw : Integrable (fun η : Fin s → ℝ ↦ Finset.univ.sup' hs_ne (fun row ↦ η row)) ν :=
    integrable_finset_sup' hs_ne hcoord
  have hint_pos : Integrable
      (fun η : Fin s → ℝ ↦ Finset.univ.sup' hs_ne (fun row ↦ posPart (η row))) ν :=
    integrable_finset_sup' hs_ne fun row hrow ↦ by
      rw [show (fun η : Fin s → ℝ ↦ posPart (η row)) = fun η ↦ (η row) ⊔ 0 from
        funext fun η ↦ posPart_def _]
      exact (hcoord row hrow).sup (integrable_const 0)
  have hmono : ∫ η : Fin s → ℝ, Finset.univ.sup' hs_ne (fun row ↦ η row) ∂ν ≤
      ∫ η : Fin s → ℝ, Finset.univ.sup' hs_ne (fun row ↦ posPart (η row)) ∂ν := by
    refine integral_mono hint_raw hint_pos fun η ↦ Finset.sup'_le hs_ne _ fun row _ ↦ ?_
    exact (le_posPart (η row)).trans (Finset.le_sup' (fun r ↦ posPart (η r)) (Finset.mem_univ row))
  exact hbase.trans hmono

/-- Expected positive-part maximum lower bound (`\label{St_1400}` in Appendix E):
`(1 / 256) * √(log s) * ‖u‖₂ ≤ E[sup_row ((G u)_row)⁺]`. -/
theorem gaussian_posPart_sup_expectation_ge {I J Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    {s : ℕ} (hs : 2 ≤ s) (Ω : Finset (I × J)) {G : Θ → Matrix (Fin s) Ω ℝ}
    (hindep : iIndepFun (fun (p : Fin s × Ω) (θ : Θ) ↦ G θ p.1 p.2) μ)
    (hG : ∀ p : Fin s × Ω, HasLaw (fun θ ↦ G θ p.1 p.2) (gaussianReal 0 1) μ) (u : Ω → ℝ) :
    (1 / 256 : ℝ) * Real.sqrt (Real.log s) * Real.sqrt (∑ ω : Ω, (u ω) ^ 2) ≤
      ∫ θ, Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun row ↦ posPart ((G θ *ᵥ u) row)) ∂μ := by
  let hs_ne : (Finset.univ : Finset (Fin s)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let νs : Measure (Fin s → ℝ) := Measure.pi fun _ : Fin s ↦ gaussianReal 0 1
  let r : ℝ := Real.sqrt (∑ ω : Ω, (u ω) ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hlaw := hasLaw_mulVec_of_iIndepFun_gaussianReal Ω hindep hG u
  let Φ : (Fin s → ℝ) → ℝ := fun v ↦ Finset.univ.sup' hs_ne (fun row ↦ posPart (v row))
  have hΦ_cont : Continuous Φ := by
    rw [show Φ = fun v ↦ Finset.univ.sup' hs_ne (fun row ↦ max (v row) 0) from
      funext fun v ↦ by simp only [Φ, posPart_def]]
    exact Continuous.finset_sup'_apply hs_ne (f := fun row (v : Fin s → ℝ) ↦ max (v row) 0)
      fun row _ ↦ (continuous_apply row).max continuous_const
  have heq1 : (∫ θ, Φ (G θ *ᵥ u) ∂μ) = ∫ v, Φ v ∂(νs.map fun η row ↦ r * η row) := by
    change (∫ θ, (Φ ∘ fun θ ↦ G θ *ᵥ u) θ ∂μ) = _
    rw [hlaw.integral_comp (hlaw.map_eq ▸ hΦ_cont.aestronglyMeasurable)]
  have heq2 : (∫ v, Φ v ∂(νs.map fun η row ↦ r * η row)) =
      ∫ η : Fin s → ℝ, Φ (fun row ↦ r * η row) ∂νs :=
    integral_map (measurable_pi_iff.mpr fun row ↦
      measurable_const.mul (measurable_pi_apply row)).aemeasurable hΦ_cont.aestronglyMeasurable
  have heq3 : (fun η : Fin s → ℝ ↦ Φ (fun row ↦ r * η row)) = fun η ↦ r * Φ η := by
    ext η
    simp only [Φ, funext fun row ↦ posPart_mul_of_nonneg hr_nn (η row)]
    refine le_antisymm (Finset.sup'_le hs_ne _ fun row hrow ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i ↦ posPart (η i)) hrow) hr_nn) ?_
    obtain ⟨row₀, hrow₀, hmax⟩ := Finset.exists_mem_eq_sup' hs_ne (fun i ↦ posPart (η i))
    rw [hmax]
    exact Finset.le_sup' (fun i ↦ r * posPart (η i)) hrow₀
  rw [show (fun θ ↦ Finset.univ.sup' hs_ne (fun row ↦ posPart ((G θ *ᵥ u) row))) =
      fun θ ↦ Φ (G θ *ᵥ u) from rfl, heq1, heq2, heq3, integral_const_mul]
  calc (1 / 256 : ℝ) * Real.sqrt (Real.log s) * r
      = r * ((1 / 256 : ℝ) * Real.sqrt (Real.log s)) := by ring
    _ ≤ r * ∫ η : Fin s → ℝ, Φ η ∂νs :=
        mul_le_mul_of_nonneg_left (integral_sup'_posPart_pi_gaussian_ge hs) hr_nn

/-- Positive-part vector consequence of `gaussian_posPart_sup_expectation_ge` (`\eqref{St_1400}`):
`(1 / 256) * √(log s) * ‖(u)⁺‖₂ ≤ E[sup_row ((G u)_row)⁺]`. -/
theorem gaussian_posPart_sup_expectation_posPart_ge {I J Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} {s : ℕ} (hs : 2 ≤ s) (Ω : Finset (I × J)) {G : Θ → Matrix (Fin s) Ω ℝ}
    (hindep : iIndepFun (fun (p : Fin s × Ω) (θ : Θ) ↦ G θ p.1 p.2) μ)
    (hG : ∀ p : Fin s × Ω, HasLaw (fun θ ↦ G θ p.1 p.2) (gaussianReal 0 1) μ) (u : Ω → ℝ) :
    (1 / 256 : ℝ) * Real.sqrt (Real.log s) * Real.sqrt (∑ ω : Ω, (posPart (u ω)) ^ 2) ≤
      ∫ θ, Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun row ↦ posPart ((G θ *ᵥ u) row)) ∂μ := by
  have hle : Real.sqrt (∑ ω : Ω, (posPart (u ω)) ^ 2) ≤ Real.sqrt (∑ ω : Ω, (u ω) ^ 2) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun ω _ ↦ sq_posPart_le_sq (u ω))
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans
    (gaussian_posPart_sup_expectation_ge hs Ω hindep hG u)

/-- Jensen and `ℓ_∞ ≤ ℓ₂` bound (`\eqref{kvm_18}` and `\eqref{MySt_200000}`):
`(E[sup_row ((G u)_row)⁺])² ≤ E[∑_row ((G u)_row)⁺²]`. -/
theorem sq_integral_sup'_posPart_le_integral_sum_sq {I J Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} {s : ℕ} (hs : 0 < s) (Ω : Finset (I × J)) {G : Θ → Matrix (Fin s) Ω ℝ}
    (hindep : iIndepFun (fun (p : Fin s × Ω) (θ : Θ) ↦ G θ p.1 p.2) μ)
    (hG : ∀ p : Fin s × Ω, HasLaw (fun θ ↦ G θ p.1 p.2) (gaussianReal 0 1) μ) (u : Ω → ℝ) :
    (∫ θ, Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hs⟩⟩)
      (fun row ↦ posPart ((G θ *ᵥ u) row)) ∂μ) ^ 2 ≤
      ∫ θ, ∑ row : Fin s, (posPart ((G θ *ᵥ u) row)) ^ 2 ∂μ := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let hs_ne : (Finset.univ : Finset (Fin s)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hs⟩⟩
  have hint1 := integrable_sup'_posPart_mulVec hs Ω hindep hG u
  have hint2 := integrable_sq_sup'_posPart_mulVec hs Ω hindep hG u
  refine (sq_integral_le_integral_sq hint1 hint2).trans
    (integral_mono hint2 (integrable_sum_sq_posPart_mulVec Ω hindep hG u) fun θ ↦ ?_)
  obtain ⟨row₀, _, hrow₀⟩ := Finset.exists_mem_eq_sup' hs_ne (fun row ↦ posPart ((G θ *ᵥ u) row))
  rw [hrow₀]
  exact Finset.single_le_sum (f := fun row : Fin s ↦ (posPart ((G θ *ᵥ u) row)) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ row₀)

end GaussianLinearFormBounds

/-! ### 2. Theorem 5: Convergence Analysis of Randomized OB-SVT -/

section Theorem5RandomizedObSvt

variable {I J : Type*} {m s : ℕ}

private lemma randomizedObSvt_cross_term_le (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (S : Matrix (Fin s) (Fin m × Ω) ℝ) (t : Fin m × Ω → ℝ) {δk : ℝ} (hδk : 0 ≤ δk)
    (ysk1 ys : Fin s → ℝ) (Xk : Matrix I J ℝ)
    (hle : randomizedObSvtDual Ω R S t δk ysk1 Xk ≤ ys) :
    δk * (∑ row : Fin s,
        (ysk1 row - ys row) * vecPosPart (S *ᵥ t - sketchedMCOp Ω R S Xk) row) ≤
      -δk ^ 2 * ∑ row : Fin s, (vecPosPart (S *ᵥ t - sketchedMCOp Ω R S Xk) row) ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun row _ ↦ ?_
  have hrow := hle row
  rw [randomizedObSvtDual_apply] at hrow
  rw [vecPosPart_apply, Pi.sub_apply]
  have hdiff : ysk1 row - ys row ≤
      -δk * posPart ((S *ᵥ t) row - sketchedMCOp Ω R S Xk row) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hdiff
    (mul_nonneg hδk (posPart_nonneg ((S *ᵥ t) row - sketchedMCOp Ω R S Xk row)))
  linarith

/-- Pointwise Euclidean residual descent bound for Randomized OB-SVT:
`‖y_s^{(k)} - y_s‖₂² ≤ ‖y_s^{(k-1)} - y_s‖₂² - δ_k² ‖(S t - M(X^{(k)}))⁺‖₂²`. -/
theorem randomizedObSvt_residual_descent (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (S : Matrix (Fin s) (Fin m × Ω) ℝ) (t : Fin m × Ω → ℝ) {δk : ℝ} (hδk : 0 ≤ δk)
    (ysk1 ys : Fin s → ℝ) (Xk : Matrix I J ℝ)
    (hle : randomizedObSvtDual Ω R S t δk ysk1 Xk ≤ ys) :
    let yk := randomizedObSvtDual Ω R S t δk ysk1 Xk
    ∑ row : Fin s, (yk row - ys row) ^ 2 ≤
      (∑ row : Fin s, (ysk1 row - ys row) ^ 2) -
        δk ^ 2 * ∑ row : Fin s, (vecPosPart (S *ᵥ t - sketchedMCOp Ω R S Xk) row) ^ 2 := by
  intro yk
  have hexpand :
      (∑ row : Fin s, (yk row - ys row) ^ 2) =
        (∑ row : Fin s, (ysk1 row - ys row) ^ 2) +
          2 * (δk * ∑ row : Fin s,
            (ysk1 row - ys row) * vecPosPart (S *ᵥ t - sketchedMCOp Ω R S Xk) row) +
          δk ^ 2 * ∑ row : Fin s, (vecPosPart (S *ᵥ t - sketchedMCOp Ω R S Xk) row) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun row _ ↦ ?_
    dsimp only [yk]; rw [randomizedObSvtDual_apply, vecPosPart_apply, Pi.sub_apply]; ring
  have hcross := randomizedObSvt_cross_term_le Ω R S t hδk ysk1 ys Xk hle
  linarith

/-- Pointwise `ℓ_∞` descent bound for Randomized OB-SVT:
`‖y_s^{(k)} - y_s‖₂² ≤ ‖y_s^{(k-1)} - y_s‖₂² - δ_k² ‖(S t - M(X^{(k)}))⁺‖_∞²`. -/
theorem randomizedObSvt_linfty_descent (hs : 0 < s) (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (S : Matrix (Fin s) (Fin m × Ω) ℝ) (t : Fin m × Ω → ℝ)
    {δk : ℝ} (hδk : 0 ≤ δk) (ysk1 ys : Fin s → ℝ) (Xk : Matrix I J ℝ)
    (hle : randomizedObSvtDual Ω R S t δk ysk1 Xk ≤ ys) :
    let hs_ne : (Finset.univ : Finset (Fin s)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hs⟩⟩
    let yk := randomizedObSvtDual Ω R S t δk ysk1 Xk
    ∑ row : Fin s, (yk row - ys row) ^ 2 ≤
      (∑ row : Fin s, (ysk1 row - ys row) ^ 2) -
        δk ^ 2 * (Finset.univ.sup' hs_ne
          (fun row ↦ vecPosPart (S *ᵥ t - sketchedMCOp Ω R S Xk) row)) ^ 2 := by
  intro hs_ne yk
  have hres := randomizedObSvt_residual_descent Ω R S t hδk ysk1 ys Xk hle
  obtain ⟨row₀, _, hrow₀⟩ := Finset.exists_mem_eq_sup' hs_ne
    (fun row ↦ vecPosPart (S *ᵥ t - sketchedMCOp Ω R S Xk) row)
  have hsup_le : (Finset.univ.sup' hs_ne
      (fun row ↦ vecPosPart (S *ᵥ t - sketchedMCOp Ω R S Xk) row)) ^ 2 ≤
      ∑ row : Fin s, (vecPosPart (S *ᵥ t - sketchedMCOp Ω R S Xk) row) ^ 2 := by
    rw [hrow₀]
    exact Finset.single_le_sum
      (f := fun row : Fin s ↦ (vecPosPart (S *ᵥ t - sketchedMCOp Ω R S Xk) row) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ row₀)
  have hscaled := mul_le_mul_of_nonneg_left hsup_le (sq_nonneg δk)
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Theorem 5** on masked projections (`\label{ST_theo3}`, Appendix E
`\label{Stephania_4}`): for a block-sparse sketch `S θ = blockSparseSketch Ω ℓ₀ (G θ)` with i.i.d.
`N(0, 1)` block entries `G`, sketch length `2 ≤ s`, step size `0 ≤ δk`, sketch-dependent
dual benchmark `ys : Θ → Fin s → ℝ` satisfying `y_s^{(k)}(θ) ≤ y_s(θ)` a.e., and active
violation `A_{ℓ₀}(X^{(k)}) ≤ A_{ℓ₀}(X) ≤ t_{ℓ₀}`,
`E[‖y_s^{(k)} - y_s‖₂²] ≤ E[‖y_s^{(k-1)} - y_s‖₂²] - (1/256)² log(s) δ_k² ‖P_Ω(X^{(k)} - X)‖_F²`. -/
theorem theorem5_randomizedObSvt_convergence_maskProj {I J Θ : Type*}
    [Fintype I] [Fintype J] [MeasurableSpace Θ] {μ : Measure Θ}
    {m s : ℕ} (hs : 2 ≤ s) (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1)
    (ℓ₀ : Fin m) {G : Θ → Matrix (Fin s) Ω ℝ}
    (hindep : iIndepFun (fun (p : Fin s × Ω) (θ : Θ) ↦ G θ p.1 p.2) μ)
    (hG : ∀ p : Fin s × Ω, HasLaw (fun θ ↦ G θ p.1 p.2) (gaussianReal 0 1) μ)
    (t : Fin m × Ω → ℝ) {δk : ℝ} (hδk : 0 ≤ δk)
    (ysk1 : Fin s → ℝ) (ys : Θ → Fin s → ℝ) (Xk X : Matrix I J ℝ)
    (hle : ∀ᵐ θ ∂μ,
      randomizedObSvtDual Ω R (blockSparseSketch Ω ℓ₀ (G θ)) t δk ysk1 Xk ≤ ys θ)
    (hint_prev : Integrable (fun θ ↦ ∑ row : Fin s, (ysk1 row - ys θ row) ^ 2) μ)
    (hint_curr : Integrable (fun θ ↦ ∑ row : Fin s,
      (randomizedObSvtDual Ω R (blockSparseSketch Ω ℓ₀ (G θ)) t δk ysk1 Xk row - ys θ row) ^ 2) μ)
    (hviol : ∀ ω : Ω, oneBitMCOp Ω R Xk (ℓ₀, ω) ≤ oneBitMCOp Ω R X (ℓ₀, ω))
    (htight : ∀ ω : Ω, oneBitMCOp Ω R X (ℓ₀, ω) ≤ t (ℓ₀, ω)) :
    let S : Θ → Matrix (Fin s) (Fin m × Ω) ℝ := fun θ ↦ blockSparseSketch Ω ℓ₀ (G θ)
    let yk : Θ → Fin s → ℝ := fun θ ↦ randomizedObSvtDual Ω R (S θ) t δk ysk1 Xk
    ∫ θ, (∑ row : Fin s, (yk θ row - ys θ row) ^ 2) ∂μ ≤
      (∫ θ, (∑ row : Fin s, (ysk1 row - ys θ row) ^ 2) ∂μ) -
        ((1 / 256 : ℝ) ^ 2 * Real.log s) * δk ^ 2 *
          ‖maskProj (Ω : Set (I × J)) (Xk - X)‖ ^ 2 := by
  intro S yk
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hs_pos : 0 < s := by omega
  let hs_ne : (Finset.univ : Finset (Fin s)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hs_pos⟩⟩
  let u : Ω → ℝ := fun ω ↦ t (ℓ₀, ω) - oneBitMCOp Ω R Xk (ℓ₀, ω)
  have hres_eq : ∀ θ, (fun row ↦ vecPosPart (S θ *ᵥ t - sketchedMCOp Ω R (S θ) Xk) row) =
      fun row ↦ posPart ((G θ *ᵥ u) row) := fun θ ↦ by
    ext row; rw [vecPosPart_apply, sketchedMCOp_def, ← Matrix.mulVec_sub]
    dsimp only [S]; rw [blockSparseSketch_mulVec]; rfl
  have hpt : ∀ᵐ θ ∂μ, (∑ row : Fin s, (yk θ row - ys θ row) ^ 2) ≤
      (∑ row : Fin s, (ysk1 row - ys θ row) ^ 2) -
        δk ^ 2 * (Finset.univ.sup' hs_ne (fun row ↦ posPart ((G θ *ᵥ u) row))) ^ 2 := by
    filter_upwards [hle] with θ hθ
    simpa only [hres_eq θ] using randomizedObSvt_linfty_descent hs_pos Ω R (S θ) t hδk ysk1
      (ys θ) Xk hθ
  have hint_sup := integrable_sup'_posPart_mulVec hs_pos Ω hindep hG u
  have hint_sup2 := integrable_sq_sup'_posPart_mulVec hs_pos Ω hindep hG u
  have hint_mono : ∫ θ, (∑ row : Fin s, (yk θ row - ys θ row) ^ 2) ∂μ ≤
      (∫ θ, (∑ row : Fin s, (ysk1 row - ys θ row) ^ 2) ∂μ) -
        δk ^ 2 * ∫ θ, (Finset.univ.sup' hs_ne (fun row ↦ posPart ((G θ *ᵥ u) row))) ^ 2 ∂μ := by
    calc ∫ θ, (∑ row : Fin s, (yk θ row - ys θ row) ^ 2) ∂μ
        ≤ ∫ θ, ((∑ row : Fin s, (ysk1 row - ys θ row) ^ 2) -
            δk ^ 2 * (Finset.univ.sup' hs_ne (fun row ↦ posPart ((G θ *ᵥ u) row))) ^ 2) ∂μ :=
          integral_mono_ae hint_curr (hint_prev.sub (hint_sup2.const_mul (δk ^ 2))) hpt
      _ = _ := by rw [integral_sub hint_prev (hint_sup2.const_mul (δk ^ 2)), integral_const_mul]
  have hjensen := sq_integral_le_integral_sq hint_sup hint_sup2
  have hgauss := gaussian_posPart_sup_expectation_ge hs Ω hindep hG u
  have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ s))
  have hsum_nn : 0 ≤ ∑ ω : Ω, (u ω) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hgauss_sq : ((1 / 256 : ℝ) ^ 2 * Real.log s) * (∑ ω : Ω, (u ω) ^ 2) ≤
      (∫ θ, Finset.univ.sup' hs_ne (fun row ↦ posPart ((G θ *ᵥ u) row)) ∂μ) ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity) hgauss 2
    have hlhs : ((1 / 256 : ℝ) * Real.sqrt (Real.log s) *
        Real.sqrt (∑ ω : Ω, (u ω) ^ 2)) ^ 2 =
        ((1 / 256 : ℝ) ^ 2 * Real.log s) * (∑ ω : Ω, (u ω) ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hlog_nn, Real.sq_sqrt hsum_nn]
    linarith
  have hhoff : ‖maskProj (Ω : Set (I × J)) (Xk - X)‖ ^ 2 ≤ ∑ ω : Ω, (u ω) ^ 2 := by
    rw [sq_frobeniusNorm_maskProj_eq_sum, ← Finset.sum_coe_sort (s := Ω)]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have hsq_op : ((Xk - X) ω.1.1 ω.1.2) ^ 2 =
        (oneBitMCOp Ω R X (ℓ₀, ω) - oneBitMCOp Ω R Xk (ℓ₀, ω)) ^ 2 := by
      rw [oneBitMCOp_apply, oneBitMCOp_apply, Matrix.sub_apply]
      calc (Xk ω.1.1 ω.1.2 - X ω.1.1 ω.1.2) ^ 2
          = (R ℓ₀ ω.1.1 ω.1.2) ^ 2 * (Xk ω.1.1 ω.1.2 - X ω.1.1 ω.1.2) ^ 2 := by
            rw [hR ℓ₀ ω.1 ω.2, one_mul]
        _ = (R ℓ₀ ω.1.1 ω.1.2 * X ω.1.1 ω.1.2 - R ℓ₀ ω.1.1 ω.1.2 * Xk ω.1.1 ω.1.2) ^ 2 := by ring
    rw [hsq_op]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (hviol ω)) (sub_le_sub_right (htight ω) _) 2
  have hlower :
      ((1 / 256 : ℝ) ^ 2 * Real.log s) * ‖maskProj (Ω : Set (I × J)) (Xk - X)‖ ^ 2 ≤
        ∫ θ, (Finset.univ.sup' hs_ne (fun row ↦ posPart ((G θ *ᵥ u) row))) ^ 2 ∂μ := by
    have hmul := mul_le_mul_of_nonneg_left hhoff (by positivity :
      0 ≤ (1 / 256 : ℝ) ^ 2 * Real.log s)
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hlower (sq_nonneg δk)
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Theorem 5** under full observation `Ω = Finset.univ` (`\label{ST_theo3}`, Appendix E
`\label{Stephania_4}`). -/
theorem theorem5_randomizedObSvt_convergence {I J Θ : Type*}
    [Fintype I] [Fintype J] [MeasurableSpace Θ] {μ : Measure Θ}
    {m s : ℕ} (hs : 2 ≤ s) (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ (Finset.univ : Finset (I × J)), (R ℓ ω.1 ω.2) ^ 2 = 1)
    (ℓ₀ : Fin m) {G : Θ → Matrix (Fin s) (Finset.univ : Finset (I × J)) ℝ}
    (hindep : iIndepFun (fun (p : Fin s × (Finset.univ : Finset (I × J))) (θ : Θ) ↦
      G θ p.1 p.2) μ)
    (hG : ∀ p : Fin s × (Finset.univ : Finset (I × J)),
      HasLaw (fun θ ↦ G θ p.1 p.2) (gaussianReal 0 1) μ)
    (t : Fin m × (Finset.univ : Finset (I × J)) → ℝ) {δk : ℝ} (hδk : 0 ≤ δk)
    (ysk1 : Fin s → ℝ) (ys : Θ → Fin s → ℝ) (Xk X : Matrix I J ℝ)
    (hle : ∀ᵐ θ ∂μ, randomizedObSvtDual Finset.univ R
      (blockSparseSketch Finset.univ ℓ₀ (G θ)) t δk ysk1 Xk ≤ ys θ)
    (hint_prev : Integrable (fun θ ↦ ∑ row : Fin s, (ysk1 row - ys θ row) ^ 2) μ)
    (hint_curr : Integrable (fun θ ↦ ∑ row : Fin s, (randomizedObSvtDual Finset.univ R
      (blockSparseSketch Finset.univ ℓ₀ (G θ)) t δk ysk1 Xk row - ys θ row) ^ 2) μ)
    (hviol : ∀ ω, oneBitMCOp Finset.univ R Xk (ℓ₀, ω) ≤ oneBitMCOp Finset.univ R X (ℓ₀, ω))
    (htight : ∀ ω, oneBitMCOp Finset.univ R X (ℓ₀, ω) ≤ t (ℓ₀, ω)) :
    let S : Θ → Matrix (Fin s) (Fin m × (Finset.univ : Finset (I × J))) ℝ :=
      fun θ ↦ blockSparseSketch Finset.univ ℓ₀ (G θ)
    let yk : Θ → Fin s → ℝ := fun θ ↦ randomizedObSvtDual Finset.univ R (S θ) t δk ysk1 Xk
    ∫ θ, (∑ row : Fin s, (yk θ row - ys θ row) ^ 2) ∂μ ≤
      (∫ θ, (∑ row : Fin s, (ysk1 row - ys θ row) ^ 2) ∂μ) -
        ((1 / 256 : ℝ) ^ 2 * Real.log s) * δk ^ 2 * ‖Xk - X‖ ^ 2 := by
  simpa [Finset.coe_univ, maskProj_univ] using
    theorem5_randomizedObSvt_convergence_maskProj hs Finset.univ R hR ℓ₀ hindep hG
      t hδk ysk1 ys Xk X hle hint_prev hint_curr hviol htight

open scoped Matrix.Norms.Frobenius in
/-- Specialized deterministic-`y_s` corollary of Theorem 5 when `y_s` is constant with
`y_s^{(k-1)} ≤ y_s` and `t_{ℓ₀} = A_{ℓ₀}(X^{(k)})`. -/
theorem theorem5_randomizedObSvt_convergence_const_ys_of_eq {I J Θ : Type*}
    [Fintype I] [Fintype J] [MeasurableSpace Θ] {μ : Measure Θ}
    {m s : ℕ} (hs : 2 ≤ s) (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1)
    (ℓ₀ : Fin m) {G : Θ → Matrix (Fin s) Ω ℝ}
    (hindep : iIndepFun (fun (p : Fin s × Ω) (θ : Θ) ↦ G θ p.1 p.2) μ)
    (hG : ∀ p : Fin s × Ω, HasLaw (fun θ ↦ G θ p.1 p.2) (gaussianReal 0 1) μ)
    (t : Fin m × Ω → ℝ) {δk : ℝ} (hδk : 0 ≤ δk)
    (ysk1 ys : Fin s → ℝ) (Xk X : Matrix I J ℝ) (hys : ysk1 ≤ ys)
    (hviol : ∀ ω : Ω, oneBitMCOp Ω R Xk (ℓ₀, ω) ≤ oneBitMCOp Ω R X (ℓ₀, ω))
    (htight : ∀ ω : Ω, oneBitMCOp Ω R X (ℓ₀, ω) ≤ t (ℓ₀, ω))
    (heq : ∀ ω : Ω, t (ℓ₀, ω) = oneBitMCOp Ω R Xk (ℓ₀, ω)) :
    let S : Θ → Matrix (Fin s) (Fin m × Ω) ℝ := fun θ ↦ blockSparseSketch Ω ℓ₀ (G θ)
    let yk : Θ → Fin s → ℝ := fun θ ↦ randomizedObSvtDual Ω R (S θ) t δk ysk1 Xk
    (∫ θ, (∑ row : Fin s, (yk θ row - ys row) ^ 2) ∂μ) =
      (∑ row : Fin s, (ysk1 row - ys row) ^ 2) -
        ((1 / 256 : ℝ) ^ 2 * Real.log s) * δk ^ 2 *
          ‖maskProj (Ω : Set (I × J)) (Xk - X)‖ ^ 2 ∧
    ∫ θ, (∑ row : Fin s, (yk θ row - ys row) ^ 2) ∂μ ≤
      (∑ row : Fin s, (ysk1 row - ys row) ^ 2) -
        ((1 / 256 : ℝ) ^ 2 * Real.log s) * δk ^ 2 *
          ‖maskProj (Ω : Set (I × J)) (Xk - X)‖ ^ 2 := by
  intro S yk
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hyk_eq : ∀ θ, yk θ = ysk1 := fun θ ↦ by
    ext row
    have hzero : S θ *ᵥ t - sketchedMCOp Ω R (S θ) Xk = 0 := by
      rw [sketchedMCOp_def, ← Matrix.mulVec_sub]
      dsimp only [S]; rw [blockSparseSketch_mulVec]
      rw [show (fun ω : Ω ↦ (t - oneBitMCOp Ω R Xk) (ℓ₀, ω)) = 0 from
        funext fun ω ↦ by simp [heq ω], Matrix.mulVec_zero]
    simp [yk, randomizedObSvtDual_def, hzero]
  have hnorm_zero : ‖maskProj (Ω : Set (I × J)) (Xk - X)‖ ^ 2 = 0 := by
    rw [sq_frobeniusNorm_maskProj_eq_sum]
    refine Finset.sum_eq_zero fun ω hω ↦ ?_
    have hmc : oneBitMCOp Ω R Xk (ℓ₀, ⟨ω, hω⟩) = oneBitMCOp Ω R X (ℓ₀, ⟨ω, hω⟩) := by
      linarith [hviol ⟨ω, hω⟩, htight ⟨ω, hω⟩, heq ⟨ω, hω⟩]
    simp only [oneBitMCOp_apply] at hmc
    rw [Matrix.sub_apply]
    calc (Xk ω.1 ω.2 - X ω.1 ω.2) ^ 2
        = (R ℓ₀ ω.1 ω.2) ^ 2 * (Xk ω.1 ω.2 - X ω.1 ω.2) ^ 2 := by rw [hR ℓ₀ ω hω, one_mul]
      _ = (R ℓ₀ ω.1 ω.2 * Xk ω.1 ω.2 - R ℓ₀ ω.1 ω.2 * X ω.1 ω.2) ^ 2 := by ring
      _ = 0 := by rw [hmc, sub_self, zero_pow two_ne_zero]
  have hle_ae : ∀ᵐ θ ∂μ, yk θ ≤ ys :=
    Filter.Eventually.of_forall fun θ ↦ by rw [hyk_eq θ]; exact hys
  have hint_curr : Integrable (fun θ ↦ ∑ row : Fin s, (yk θ row - ys row) ^ 2) μ := by
    simp_rw [hyk_eq]; exact integrable_const _
  have hthm := theorem5_randomizedObSvt_convergence_maskProj hs Ω R hR ℓ₀ hindep hG t hδk ysk1
    (fun _ ↦ ys) Xk X hle_ae (integrable_const _) hint_curr hviol htight
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hthm
  have hlhs : (∫ θ, ∑ row : Fin s, (yk θ row - ys row) ^ 2 ∂μ) =
      ∑ row : Fin s, (ysk1 row - ys row) ^ 2 := by
    simp_rw [hyk_eq]; simp
  exact ⟨by rw [hlhs, hnorm_zero, mul_zero, sub_zero], hthm⟩

open scoped Matrix.Norms.Frobenius in
/-- `2 × 2` Gaussian counterexample for Theorem 5 (Appendix E `\label{Stephania_4}`): with `s = 2`,
`X` strictly feasible (`t < A(X)`), `X^{(k)} ≠ X` on `A(X^{(k)}) = t`, and `y_s^{(k)} = y_s = 0`,
strict contraction fails without active violation `A_{ℓ₀}(X^{(k)}) ≤ A_{ℓ₀}(X) ≤ t_{ℓ₀}`. -/
theorem exists_feasible_ne_violating_theorem5 :
    ∃ (Xtrue X Xk : Matrix (Fin 2) (Fin 2) ℝ) (Γ : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (δk : ℝ) (ysk1 ys : Fin 2 → ℝ),
      let Ω : Finset (Fin 2 × Fin 2) := Finset.univ
      let R : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
        fun ℓ ↦ oneBitDataMatrix (Set.univ : Set (Fin 2 × Fin 2)) Xtrue (Γ ℓ)
      let t : Fin 1 × Ω → ℝ := oneBitThresholdVec Ω R Γ
      let Θ := Fin 2 × Ω → ℝ
      let μ : Measure Θ := Measure.pi fun _ : Fin 2 × Ω ↦ gaussianReal 0 1
      let G : Θ → Matrix (Fin 2) Ω ℝ := fun θ row ω ↦ θ (row, ω)
      let S : Θ → Matrix (Fin 2) (Fin 1 × Ω) ℝ := fun θ ↦ blockSparseSketch Ω 0 (G θ)
      let yk : Θ → Fin 2 → ℝ := fun θ ↦ randomizedObSvtDual Ω R (S θ) t δk ysk1 Xk
      0 < δk ∧
      (∀ ℓ : Fin 1, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1) ∧
      iIndepFun (fun (p : Fin 2 × Ω) (θ : Θ) ↦ G θ p.1 p.2) μ ∧
      (∀ p : Fin 2 × Ω, HasLaw (fun θ ↦ G θ p.1 p.2) (gaussianReal 0 1) μ) ∧
      (∀ p : Fin 1 × Ω, t p < oneBitMCOp Ω R X p) ∧
      oneBitMCOp Ω R Xk = t ∧ (∀ θ, yk θ = ysk1) ∧ ysk1 = ys ∧ Xk ≠ X ∧
      ¬ (∫ θ, (∑ row : Fin 2, (yk θ row - ys row) ^ 2) ∂μ ≤
          (∫ _θ, (∑ row : Fin 2, (ysk1 row - ys row) ^ 2) ∂μ) -
            ((1 / 256 : ℝ) ^ 2 * Real.log (2 : ℕ)) * δk ^ 2 * ‖Xk - X‖ ^ 2) := by
  let X₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
  have hR_one : ∀ ℓ : Fin 1, ∀ i j : Fin 2,
      oneBitDataMatrix Set.univ X₁ (0 : Matrix (Fin 2) (Fin 2) ℝ) i j = 1 := fun _ i j ↦ by
    rw [oneBitDataMatrix_apply_of_mem _ _ (Set.mem_univ _)]
    refine oneBitSign_of_nonneg ?_
    fin_cases i <;> fin_cases j <;> norm_num [X₁]
  have ht_zero : oneBitThresholdVec (Finset.univ : Finset (Fin 2 × Fin 2))
      (fun _ : Fin 1 ↦ oneBitDataMatrix Set.univ X₁ 0) (fun _ ↦ 0) = 0 := by
    ext p; simp
  refine ⟨X₁, X₁, 0, fun _ ↦ 0, 1, 0, 0, zero_lt_one,
    fun ℓ ω _ ↦ by dsimp only; rw [hR_one ℓ ω.1 ω.2, one_pow],
    iIndepFun_pi (μ := fun _ ↦ gaussianReal 0 1) fun _ ↦ aemeasurable_id,
    fun p ↦ (measurePreserving_eval (fun _ ↦ gaussianReal 0 1) p).hasLaw, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · rintro ⟨ℓ, ⟨⟨i, j⟩, _⟩⟩
    rw [oneBitThresholdVec_apply, oneBitMCOp_apply, hR_one ℓ i j, one_mul]
    fin_cases i <;> fin_cases j <;> norm_num [X₁]
  · ext ⟨ℓ, ⟨⟨i, j⟩, _⟩⟩
    simp [oneBitMCOp_apply, oneBitThresholdVec_apply]
  · intro θ; ext row; dsimp only
    rw [randomizedObSvtDual_apply, ht_zero]
    simp [sketchedMCOp_apply]
  · intro heq; have h00 := congrFun (congrFun heq 0) 0; norm_num [X₁] at h00
  · have hnorm_pos : 0 < ‖(0 : Matrix (Fin 2) (Fin 2) ℝ) - X₁‖ ^ 2 := by
      rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply]
      simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.zero_apply, X₁]
      norm_num
    have hlog_pos : 0 < Real.log (2 : ℕ) := by simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hsub_pos : 0 < ((1 / 256 : ℝ) ^ 2 * Real.log (2 : ℕ)) * (1 : ℝ) ^ 2 *
        ‖(0 : Matrix (Fin 2) (Fin 2) ℝ) - X₁‖ ^ 2 := by positivity
    simp only [randomizedObSvtDual_apply, ht_zero, Matrix.mulVec_zero, Pi.zero_apply,
      sketchedMCOp_apply, oneBitMCOp_zero, sub_self, posPart_zero, mul_zero, add_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, integral_zero]
    linarith

/-- `2 × 2` Gaussian counterexample for Theorem 5 showing necessity of sketch-dependent `y_s(θ)`:
when `u = t_{ℓ₀} - A_{ℓ₀}(X^{(k)}) ≠ 0` and `0 < δk`, no constant deterministic `y_s : Fin 2 → ℝ`
satisfies `y_s^{(k)}(θ) ≤ y_s` a.e. under `G ~ N(0, 1)^{2 × 4}`. -/
theorem exists_nonzero_residual_no_deterministic_ys_upper_bound :
    ∃ (Xtrue X Xk : Matrix (Fin 2) (Fin 2) ℝ) (Γ : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (δk : ℝ) (ysk1 : Fin 2 → ℝ),
      let Ω : Finset (Fin 2 × Fin 2) := Finset.univ
      let R : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
        fun ℓ ↦ oneBitDataMatrix (Set.univ : Set (Fin 2 × Fin 2)) Xtrue (Γ ℓ)
      let t : Fin 1 × Ω → ℝ := oneBitThresholdVec Ω R Γ
      let Θ := Fin 2 × Ω → ℝ
      let μ : Measure Θ := Measure.pi fun _ : Fin 2 × Ω ↦ gaussianReal 0 1
      let G : Θ → Matrix (Fin 2) Ω ℝ := fun θ row ω ↦ θ (row, ω)
      let S : Θ → Matrix (Fin 2) (Fin 1 × Ω) ℝ := fun θ ↦ blockSparseSketch Ω 0 (G θ)
      0 < δk ∧
      (∀ ℓ : Fin 1, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1) ∧
      iIndepFun (fun (p : Fin 2 × Ω) (θ : Θ) ↦ G θ p.1 p.2) μ ∧
      (∀ p : Fin 2 × Ω, HasLaw (fun θ ↦ G θ p.1 p.2) (gaussianReal 0 1) μ) ∧
      (∀ ω : Ω, oneBitMCOp Ω R Xk (0, ω) ≤ oneBitMCOp Ω R X (0, ω)) ∧
      (∀ ω : Ω, oneBitMCOp Ω R X (0, ω) ≤ t (0, ω)) ∧
      (fun ω : Ω ↦ t (0, ω) - oneBitMCOp Ω R Xk (0, ω)) ≠ 0 ∧
      ∀ ys : Fin 2 → ℝ, ¬ (∀ᵐ θ ∂μ, randomizedObSvtDual Ω R (S θ) t δk ysk1 Xk ≤ ys) := by
  let X₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 0]
  have hR_one : ∀ i j : Fin 2, oneBitDataMatrix Set.univ X₁ X₁ i j = 1 := fun i j ↦ by
    rw [oneBitDataMatrix_apply_of_mem _ _ (Set.mem_univ _)]
    refine oneBitSign_of_nonneg ?_
    fin_cases i <;> fin_cases j <;> norm_num [X₁]
  have ht_eq : ∀ i j : Fin 2, ∀ h : (i, j) ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
      oneBitThresholdVec Finset.univ (fun _ : Fin 1 ↦ oneBitDataMatrix Set.univ X₁ X₁)
        (fun _ ↦ X₁) (0, ⟨(i, j), h⟩) = if i = 0 ∧ j = 0 then (1 : ℝ) else 0 := fun i j _ ↦ by
    rw [oneBitThresholdVec_apply, hR_one i j, one_mul]
    fin_cases i <;> fin_cases j <;> norm_num [X₁]
  refine ⟨X₁, X₁, 0, fun _ ↦ X₁, 1, 0, zero_lt_one,
    fun _ ω _ ↦ by dsimp only; rw [hR_one ω.1 ω.2, one_pow],
    iIndepFun_pi (μ := fun _ ↦ gaussianReal 0 1) fun _ ↦ aemeasurable_id,
    fun p ↦ (measurePreserving_eval (fun _ ↦ gaussianReal 0 1) p).hasLaw, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨i, j⟩, _⟩
    rw [oneBitMCOp_apply, oneBitMCOp_apply, hR_one i j, one_mul, one_mul]
    fin_cases i <;> fin_cases j <;> norm_num [X₁]
  · rintro ⟨⟨i, j⟩, h⟩
    rw [ht_eq i j h, oneBitMCOp_apply, hR_one i j, one_mul]
    fin_cases i <;> fin_cases j <;> norm_num [X₁]
  · intro h0
    have hv := congrFun h0 ⟨(0, 0), Finset.mem_univ _⟩
    simp only [Pi.zero_apply, oneBitMCOp_apply, Matrix.zero_apply, mul_zero, sub_zero] at hv
    rw [ht_eq 0 0 (Finset.mem_univ _)] at hv
    norm_num at hv
  · intro ys hle
    let Ω : Finset (Fin 2 × Fin 2) := Finset.univ
    let ω₀ : Ω := ⟨(0, 0), Finset.mem_univ _⟩
    let p₀ : Fin 2 × Ω := (0, ω₀)
    let b : ℝ := max 0 (ys 0) + 1
    let G : (Fin 2 × Ω → ℝ) → Matrix (Fin 2) Ω ℝ := fun θ r ω ↦ θ (r, ω)
    have hdot_eq : ∀ θ : Fin 2 × Ω → ℝ,
        (blockSparseSketch Ω 0 (G θ) *ᵥ
          oneBitThresholdVec Ω (fun _ : Fin 1 ↦ oneBitDataMatrix Set.univ X₁ X₁) (fun _ ↦ X₁) -
          sketchedMCOp Ω (fun _ : Fin 1 ↦ oneBitDataMatrix Set.univ X₁ X₁)
            (blockSparseSketch Ω 0 (G θ)) 0) 0 = θ p₀ := fun θ ↦ by
      rw [Pi.sub_apply, sketchedMCOp_apply, ← Pi.sub_apply, ← Matrix.mulVec_sub,
        blockSparseSketch_mulVec]
      simp only [Matrix.mulVec, dotProduct, G, Pi.sub_apply]
      have hterm : ∀ ω : Ω, θ (0, ω) * (oneBitThresholdVec Ω
          (fun _ : Fin 1 ↦ oneBitDataMatrix Set.univ X₁ X₁) (fun _ ↦ X₁) (0, ω) -
          oneBitMCOp Ω (fun _ : Fin 1 ↦ oneBitDataMatrix Set.univ X₁ X₁) 0 (0, ω)) =
          if ω = ω₀ then θ p₀ else 0 := fun ⟨⟨i, j⟩, hω⟩ ↦ by
        rw [oneBitMCOp_apply, Matrix.zero_apply, mul_zero, sub_zero, ht_eq i j hω]
        fin_cases i <;> fin_cases j <;> simp [ω₀, p₀]
      simp_rw [hterm]; simp
    let E : Set (Fin 2 × Ω → ℝ) := {θ | b ≤ θ p₀}
    have hE_null : (Measure.pi fun _ : Fin 2 × Ω ↦ gaussianReal 0 1) E = 0 := by
      refine measure_mono_null (fun θ (hθE : b ≤ θ p₀) ↦ ?_) (ae_iff.mp hle)
      intro hle_θ
      have h0 := hle_θ 0
      rw [randomizedObSvtDual_apply, Pi.zero_apply, zero_add, one_mul,
        ← Pi.sub_apply _ _ 0, hdot_eq θ,
        posPart_eq_self_of_nonneg ((by positivity : (0 : ℝ) < b).le.trans hθE)] at h0
      linarith [le_max_right 0 (ys 0)]
    have hE_pos : 0 < (Measure.pi fun _ : Fin 2 × Ω ↦ gaussianReal 0 1).real E := by
      have hmp := measurePreserving_eval (fun _ : Fin 2 × Ω ↦ gaussianReal 0 1) p₀
      rw [Measure.real, show E = Function.eval p₀ ⁻¹' Set.Ici b from rfl,
        hmp.measure_preimage measurableSet_Ici.nullMeasurableSet]
      exact ProbabilityTheory.measureReal_Ici_gaussianReal_pos b
    rw [Measure.real, hE_null, ENNReal.toReal_zero] at hE_pos
    exact lt_irrefl 0 hE_pos

end Theorem5RandomizedObSvt

/-! ### 3. Proposition 1: Robustness in the Presence of Pre-Quantization Noise -/

section Proposition1NoisyRobustness

variable {I J : Type*} {m : ℕ}

open scoped Matrix.Norms.Frobenius in
/-- Quadratic Frobenius inequality `(1 / 2) ‖A‖_F² - ‖Z‖_F² ≤ ‖A - Z‖_F²` (Appendix G). -/
theorem half_sq_frobeniusNorm_sub_sub_le [Fintype I] [Fintype J] (A Z : Matrix I J ℝ) :
    (1 / 2 : ℝ) * ‖A‖ ^ 2 - ‖Z‖ ^ 2 ≤ ‖A - Z‖ ^ 2 := by
  have hnn : 0 ≤ ‖A - (2 : ℝ) • Z‖ ^ 2 := sq_nonneg _
  rw [← Matrix.frobeniusBilin_self_eq_norm_sq] at hnn
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Matrix.frobeniusBilin_symm Z A, Matrix.frobeniusBilin_self_eq_norm_sq] at hnn
  have hsub : ‖A - Z‖ ^ 2 = ‖A‖ ^ 2 - 2 * Matrix.frobeniusBilin I J A Z + ‖Z‖ ^ 2 := by
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq]
    simp only [map_sub, LinearMap.sub_apply, Matrix.frobeniusBilin_symm Z A,
      Matrix.frobeniusBilin_self_eq_norm_sq]
    ring
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Proposition 1** for OB-SVT-I (Appendix G `\label{MySteph_3}`): under `0 ≤ δk`,
`0 ≤ 2 δ_k - δ_k² m`, and Theorem 3's KKT fixed-point conditions at `X + Z = obSvtIPrimal Ω R τ y`,
`‖y^{(k)} - y‖₂² ≤ ‖y^{(k-1)} - y‖₂² - (2 δ_k - δ_k² m) ((1/2) ‖X^{(k)} - X‖_F² - ‖Z‖_F²)`. -/
theorem proposition1_noisy_obSvtI_descent [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1)
    (t : Fin m × Ω → ℝ) (τ : ℝ) {δk : ℝ} (hδk : 0 ≤ δk)
    (hstep : 0 ≤ 2 * δk - δk ^ 2 * (m : ℝ)) (yk1 y : Fin m × Ω → ℝ) (X Z : Matrix I J ℝ)
    (hnoisy : obSvtIPrimal Ω R τ y = X + Z)
    (hfixed : obSvtIDual Ω R t δk y (obSvtIPrimal Ω R τ y) = y) :
    let Xk := obSvtIPrimal Ω R τ yk1
    let yk := obSvtIDual Ω R t δk yk1 Xk
    ∑ p : Fin m × Ω, (yk p - y p) ^ 2 ≤
      (∑ p : Fin m × Ω, (yk1 p - y p) ^ 2) -
        (2 * δk - δk ^ 2 * (m : ℝ)) * ((1 / 2 : ℝ) * ‖Xk - X‖ ^ 2 - ‖Z‖ ^ 2) := by
  intro Xk yk
  have hthm3 := theorem3_obSvtI_convergence Ω R hR t τ hδk yk1 y hfixed
  have hhalf := half_sq_frobeniusNorm_sub_sub_le (Xk - X) Z
  rw [show (Xk - X) - Z = Xk - obSvtIPrimal Ω R τ y from by rw [hnoisy]; abel] at hhalf
  have hmul := mul_le_mul_of_nonneg_left hhalf hstep
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Proposition 1** non-increasing dual error for noisy OB-SVT-I: when `‖Z‖_F² ≤ (1 / 2)
‖X^{(k)} - X‖_F²`,
`‖y^{(k)} - y‖₂² ≤ ‖y^{(k-1)} - y‖₂²`. -/
theorem proposition1_noisy_obSvtI_nonincreasing [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1)
    (t : Fin m × Ω → ℝ) (τ : ℝ) {δk : ℝ} (hδk : 0 ≤ δk)
    (hstep : 0 ≤ 2 * δk - δk ^ 2 * (m : ℝ)) (yk1 y : Fin m × Ω → ℝ) (X Z : Matrix I J ℝ)
    (hnoisy : obSvtIPrimal Ω R τ y = X + Z)
    (hfixed : obSvtIDual Ω R t δk y (obSvtIPrimal Ω R τ y) = y)
    (hZ : ‖Z‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖obSvtIPrimal Ω R τ yk1 - X‖ ^ 2) :
    let Xk := obSvtIPrimal Ω R τ yk1
    let yk := obSvtIDual Ω R t δk yk1 Xk
    ∑ p : Fin m × Ω, (yk p - y p) ^ 2 ≤ ∑ p : Fin m × Ω, (yk1 p - y p) ^ 2 := by
  have hdesc := proposition1_noisy_obSvtI_descent Ω R hR t τ hδk hstep yk1 y X Z hnoisy hfixed
  have hnonneg : 0 ≤ (2 * δk - δk ^ 2 * (m : ℝ)) *
      ((1 / 2 : ℝ) * ‖obSvtIPrimal Ω R τ yk1 - X‖ ^ 2 - ‖Z‖ ^ 2) :=
    mul_nonneg hstep (sub_nonneg.mpr hZ)
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Proposition 1** for OB-SVT-II on masked projections (`\label{kvm_25}` in Appendix G):
`‖y^{(k)} - y‖₂² ≤ ‖y^{(k-1)} - y‖₂² - m δ_k² ((1/2) ‖P_Ω(X^{(k)} - X)‖_F² - ‖Z‖_F²)`. -/
theorem proposition1_noisy_obSvtII_descent_maskProj [Fintype I] [Fintype J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1)
    (t : Fin m × Ω → ℝ) {δk : ℝ} (hδk : 0 ≤ δk)
    (yk1 y : Fin m × Ω → ℝ) (Xk X Z : Matrix I J ℝ)
    (hle : obSvtIIDual Ω R t δk yk1 Xk ≤ y)
    (hviol : oneBitMCOp Ω R Xk ≤ oneBitMCOp Ω R (X + Z))
    (htight : oneBitMCOp Ω R (X + Z) ≤ t) :
    let yk := obSvtIIDual Ω R t δk yk1 Xk
    ∑ p : Fin m × Ω, (yk p - y p) ^ 2 ≤
      (∑ p : Fin m × Ω, (yk1 p - y p) ^ 2) -
        (m : ℝ) * δk ^ 2 * ((1 / 2 : ℝ) * ‖maskProj (Ω : Set (I × J)) (Xk - X)‖ ^ 2 - ‖Z‖ ^ 2) := by
  intro yk
  have hthm4 := theorem4_obSvtII_convergence_maskProj Ω R hR t hδk yk1 y Xk (X + Z) hle hviol htight
  have hhalf := half_sq_frobeniusNorm_sub_sub_le
    (maskProj (Ω : Set (I × J)) (Xk - X)) (maskProj (Ω : Set (I × J)) Z)
  rw [show maskProj (Ω : Set (I × J)) (Xk - X) - maskProj (Ω : Set (I × J)) Z =
      maskProj (Ω : Set (I × J)) (Xk - (X + Z)) from by rw [← maskProj_sub]; congr 1; abel] at hhalf
  have hZ := sq_frobeniusNorm_maskProj_le (Ω : Set (I × J)) Z
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
    (1 / 2 : ℝ) * ‖maskProj (Ω : Set (I × J)) (Xk - X)‖ ^ 2 - ‖Z‖ ^ 2 ≤
      ‖maskProj (Ω : Set (I × J)) (Xk - (X + Z))‖ ^ 2) (by positivity : 0 ≤ (m : ℝ) * δk ^ 2)
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Proposition 1** for OB-SVT-II under full observation `Ω = Finset.univ`. -/
theorem proposition1_noisy_obSvtII_descent [Fintype I] [Fintype J]
    (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ (Finset.univ : Finset (I × J)), (R ℓ ω.1 ω.2) ^ 2 = 1)
    (t : Fin m × (Finset.univ : Finset (I × J)) → ℝ) {δk : ℝ} (hδk : 0 ≤ δk)
    (yk1 y : Fin m × (Finset.univ : Finset (I × J)) → ℝ) (Xk X Z : Matrix I J ℝ)
    (hle : obSvtIIDual Finset.univ R t δk yk1 Xk ≤ y)
    (hviol : oneBitMCOp Finset.univ R Xk ≤ oneBitMCOp Finset.univ R (X + Z))
    (htight : oneBitMCOp Finset.univ R (X + Z) ≤ t) :
    let yk := obSvtIIDual Finset.univ R t δk yk1 Xk
    ∑ p : Fin m × (Finset.univ : Finset (I × J)), (yk p - y p) ^ 2 ≤
      (∑ p : Fin m × (Finset.univ : Finset (I × J)), (yk1 p - y p) ^ 2) -
        (m : ℝ) * δk ^ 2 * ((1 / 2 : ℝ) * ‖Xk - X‖ ^ 2 - ‖Z‖ ^ 2) := by
  simpa [Finset.coe_univ, maskProj_univ] using
    proposition1_noisy_obSvtII_descent_maskProj Finset.univ R hR t hδk yk1 y Xk X Z
      hle hviol htight

open scoped Matrix.Norms.Frobenius in
/-- **Proposition 1** non-increasing dual error for noisy OB-SVT-II on masked projections. -/
theorem proposition1_noisy_obSvtII_nonincreasing_maskProj [Fintype I] [Fintype J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1)
    (t : Fin m × Ω → ℝ) {δk : ℝ} (hδk : 0 ≤ δk)
    (yk1 y : Fin m × Ω → ℝ) (Xk X Z : Matrix I J ℝ)
    (hle : obSvtIIDual Ω R t δk yk1 Xk ≤ y)
    (hviol : oneBitMCOp Ω R Xk ≤ oneBitMCOp Ω R (X + Z))
    (htight : oneBitMCOp Ω R (X + Z) ≤ t)
    (hZ : ‖Z‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖maskProj (Ω : Set (I × J)) (Xk - X)‖ ^ 2) :
    let yk := obSvtIIDual Ω R t δk yk1 Xk
    ∑ p : Fin m × Ω, (yk p - y p) ^ 2 ≤ ∑ p : Fin m × Ω, (yk1 p - y p) ^ 2 := by
  have hdesc := proposition1_noisy_obSvtII_descent_maskProj Ω R hR t hδk yk1 y Xk X Z
    hle hviol htight
  have hnonneg : 0 ≤ (m : ℝ) * δk ^ 2 *
      ((1 / 2 : ℝ) * ‖maskProj (Ω : Set (I × J)) (Xk - X)‖ ^ 2 - ‖Z‖ ^ 2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hZ)
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Proposition 1** non-increasing dual error for noisy OB-SVT-II (`Ω = Finset.univ`). -/
theorem proposition1_noisy_obSvtII_nonincreasing [Fintype I] [Fintype J]
    (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ (Finset.univ : Finset (I × J)), (R ℓ ω.1 ω.2) ^ 2 = 1)
    (t : Fin m × (Finset.univ : Finset (I × J)) → ℝ) {δk : ℝ} (hδk : 0 ≤ δk)
    (yk1 y : Fin m × (Finset.univ : Finset (I × J)) → ℝ) (Xk X Z : Matrix I J ℝ)
    (hle : obSvtIIDual Finset.univ R t δk yk1 Xk ≤ y)
    (hviol : oneBitMCOp Finset.univ R Xk ≤ oneBitMCOp Finset.univ R (X + Z))
    (htight : oneBitMCOp Finset.univ R (X + Z) ≤ t)
    (hZ : ‖Z‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖Xk - X‖ ^ 2) :
    let yk := obSvtIIDual Finset.univ R t δk yk1 Xk
    ∑ p : Fin m × (Finset.univ : Finset (I × J)), (yk p - y p) ^ 2 ≤
      ∑ p : Fin m × (Finset.univ : Finset (I × J)), (yk1 p - y p) ^ 2 :=
  proposition1_noisy_obSvtII_nonincreasing_maskProj Finset.univ R hR t hδk yk1 y Xk X Z
    hle hviol htight (by simpa [Finset.coe_univ, maskProj_univ] using hZ)

open scoped Matrix.Norms.Frobenius in
/-- **Proposition 1** for Randomized OB-SVT on masked projections (Appendix G, line 1812):
`E[‖y_s^{(k)} - y_s‖₂²] ≤ E[‖y_s^{(k-1)} - y_s‖₂²] -`
`(1/256)² log(s) δ_k² ((1/2) ‖P_Ω(X^{(k)} - X)‖_F² - ‖Z‖_F²)`. -/
theorem proposition1_noisy_randomizedObSvt_descent_maskProj {Θ : Type*}
    [Fintype I] [Fintype J] [MeasurableSpace Θ] {μ : Measure Θ}
    {s : ℕ} (hs : 2 ≤ s) (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1)
    (ℓ₀ : Fin m) {G : Θ → Matrix (Fin s) Ω ℝ}
    (hindep : iIndepFun (fun (p : Fin s × Ω) (θ : Θ) ↦ G θ p.1 p.2) μ)
    (hG : ∀ p : Fin s × Ω, HasLaw (fun θ ↦ G θ p.1 p.2) (gaussianReal 0 1) μ)
    (t : Fin m × Ω → ℝ) {δk : ℝ} (hδk : 0 ≤ δk)
    (ysk1 : Fin s → ℝ) (ys : Θ → Fin s → ℝ) (Xk X Z : Matrix I J ℝ)
    (hle : ∀ᵐ θ ∂μ,
      randomizedObSvtDual Ω R (blockSparseSketch Ω ℓ₀ (G θ)) t δk ysk1 Xk ≤ ys θ)
    (hint_prev : Integrable (fun θ ↦ ∑ row : Fin s, (ysk1 row - ys θ row) ^ 2) μ)
    (hint_curr : Integrable (fun θ ↦ ∑ row : Fin s,
      (randomizedObSvtDual Ω R (blockSparseSketch Ω ℓ₀ (G θ)) t δk ysk1 Xk row - ys θ row) ^ 2) μ)
    (hviol : ∀ ω : Ω, oneBitMCOp Ω R Xk (ℓ₀, ω) ≤ oneBitMCOp Ω R (X + Z) (ℓ₀, ω))
    (htight : ∀ ω : Ω, oneBitMCOp Ω R (X + Z) (ℓ₀, ω) ≤ t (ℓ₀, ω)) :
    let S : Θ → Matrix (Fin s) (Fin m × Ω) ℝ := fun θ ↦ blockSparseSketch Ω ℓ₀ (G θ)
    let yk : Θ → Fin s → ℝ := fun θ ↦ randomizedObSvtDual Ω R (S θ) t δk ysk1 Xk
    ∫ θ, (∑ row : Fin s, (yk θ row - ys θ row) ^ 2) ∂μ ≤
      (∫ θ, (∑ row : Fin s, (ysk1 row - ys θ row) ^ 2) ∂μ) -
        ((1 / 256 : ℝ) ^ 2 * Real.log s) * δk ^ 2 *
          ((1 / 2 : ℝ) * ‖maskProj (Ω : Set (I × J)) (Xk - X)‖ ^ 2 - ‖Z‖ ^ 2) := by
  intro S yk
  have hthm5 := theorem5_randomizedObSvt_convergence_maskProj hs Ω R hR ℓ₀ hindep hG
    t hδk ysk1 ys Xk (X + Z) hle hint_prev hint_curr hviol htight
  have hhalf := half_sq_frobeniusNorm_sub_sub_le
    (maskProj (Ω : Set (I × J)) (Xk - X)) (maskProj (Ω : Set (I × J)) Z)
  rw [show maskProj (Ω : Set (I × J)) (Xk - X) - maskProj (Ω : Set (I × J)) Z =
      maskProj (Ω : Set (I × J)) (Xk - (X + Z)) from by rw [← maskProj_sub]; congr 1; abel] at hhalf
  have hZ := sq_frobeniusNorm_maskProj_le (Ω : Set (I × J)) Z
  have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ s))
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
    (1 / 2 : ℝ) * ‖maskProj (Ω : Set (I × J)) (Xk - X)‖ ^ 2 - ‖Z‖ ^ 2 ≤
      ‖maskProj (Ω : Set (I × J)) (Xk - (X + Z))‖ ^ 2)
    (by positivity : 0 ≤ ((1 / 256 : ℝ) ^ 2 * Real.log s) * δk ^ 2)
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Proposition 1** for Randomized OB-SVT under full observation `Ω = Finset.univ`. -/
theorem proposition1_noisy_randomizedObSvt_descent {Θ : Type*}
    [Fintype I] [Fintype J] [MeasurableSpace Θ] {μ : Measure Θ}
    {s : ℕ} (hs : 2 ≤ s) (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ (Finset.univ : Finset (I × J)), (R ℓ ω.1 ω.2) ^ 2 = 1)
    (ℓ₀ : Fin m) {G : Θ → Matrix (Fin s) (Finset.univ : Finset (I × J)) ℝ}
    (hindep : iIndepFun (fun (p : Fin s × (Finset.univ : Finset (I × J))) (θ : Θ) ↦
      G θ p.1 p.2) μ)
    (hG : ∀ p : Fin s × (Finset.univ : Finset (I × J)),
      HasLaw (fun θ ↦ G θ p.1 p.2) (gaussianReal 0 1) μ)
    (t : Fin m × (Finset.univ : Finset (I × J)) → ℝ) {δk : ℝ} (hδk : 0 ≤ δk)
    (ysk1 : Fin s → ℝ) (ys : Θ → Fin s → ℝ) (Xk X Z : Matrix I J ℝ)
    (hle : ∀ᵐ θ ∂μ, randomizedObSvtDual Finset.univ R
      (blockSparseSketch Finset.univ ℓ₀ (G θ)) t δk ysk1 Xk ≤ ys θ)
    (hint_prev : Integrable (fun θ ↦ ∑ row : Fin s, (ysk1 row - ys θ row) ^ 2) μ)
    (hint_curr : Integrable (fun θ ↦ ∑ row : Fin s, (randomizedObSvtDual Finset.univ R
      (blockSparseSketch Finset.univ ℓ₀ (G θ)) t δk ysk1 Xk row - ys θ row) ^ 2) μ)
    (hviol : ∀ ω, oneBitMCOp Finset.univ R Xk (ℓ₀, ω) ≤ oneBitMCOp Finset.univ R (X + Z) (ℓ₀, ω))
    (htight : ∀ ω, oneBitMCOp Finset.univ R (X + Z) (ℓ₀, ω) ≤ t (ℓ₀, ω)) :
    let S : Θ → Matrix (Fin s) (Fin m × (Finset.univ : Finset (I × J))) ℝ :=
      fun θ ↦ blockSparseSketch Finset.univ ℓ₀ (G θ)
    let yk : Θ → Fin s → ℝ := fun θ ↦ randomizedObSvtDual Finset.univ R (S θ) t δk ysk1 Xk
    ∫ θ, (∑ row : Fin s, (yk θ row - ys θ row) ^ 2) ∂μ ≤
      (∫ θ, (∑ row : Fin s, (ysk1 row - ys θ row) ^ 2) ∂μ) -
        ((1 / 256 : ℝ) ^ 2 * Real.log s) * δk ^ 2 *
          ((1 / 2 : ℝ) * ‖Xk - X‖ ^ 2 - ‖Z‖ ^ 2) := by
  simpa [Finset.coe_univ, maskProj_univ] using
    proposition1_noisy_randomizedObSvt_descent_maskProj hs Finset.univ R hR ℓ₀ hindep hG
      t hδk ysk1 ys Xk X Z hle hint_prev hint_curr hviol htight

open scoped Matrix.Norms.Frobenius in
/-- **Proposition 1** non-increasing expected dual error for noisy Randomized OB-SVT
(`Ω = Finset.univ`, Appendix G line 1812). -/
theorem proposition1_noisy_randomizedObSvt_nonincreasing {Θ : Type*}
    [Fintype I] [Fintype J] [MeasurableSpace Θ] {μ : Measure Θ}
    {s : ℕ} (hs : 2 ≤ s) (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ (Finset.univ : Finset (I × J)), (R ℓ ω.1 ω.2) ^ 2 = 1)
    (ℓ₀ : Fin m) {G : Θ → Matrix (Fin s) (Finset.univ : Finset (I × J)) ℝ}
    (hindep : iIndepFun (fun (p : Fin s × (Finset.univ : Finset (I × J))) (θ : Θ) ↦
      G θ p.1 p.2) μ)
    (hG : ∀ p : Fin s × (Finset.univ : Finset (I × J)),
      HasLaw (fun θ ↦ G θ p.1 p.2) (gaussianReal 0 1) μ)
    (t : Fin m × (Finset.univ : Finset (I × J)) → ℝ) {δk : ℝ} (hδk : 0 ≤ δk)
    (ysk1 : Fin s → ℝ) (ys : Θ → Fin s → ℝ) (Xk X Z : Matrix I J ℝ)
    (hle : ∀ᵐ θ ∂μ, randomizedObSvtDual Finset.univ R
      (blockSparseSketch Finset.univ ℓ₀ (G θ)) t δk ysk1 Xk ≤ ys θ)
    (hint_prev : Integrable (fun θ ↦ ∑ row : Fin s, (ysk1 row - ys θ row) ^ 2) μ)
    (hint_curr : Integrable (fun θ ↦ ∑ row : Fin s, (randomizedObSvtDual Finset.univ R
      (blockSparseSketch Finset.univ ℓ₀ (G θ)) t δk ysk1 Xk row - ys θ row) ^ 2) μ)
    (hviol : ∀ ω, oneBitMCOp Finset.univ R Xk (ℓ₀, ω) ≤ oneBitMCOp Finset.univ R (X + Z) (ℓ₀, ω))
    (htight : ∀ ω, oneBitMCOp Finset.univ R (X + Z) (ℓ₀, ω) ≤ t (ℓ₀, ω))
    (hZ : ‖Z‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖Xk - X‖ ^ 2) :
    let S : Θ → Matrix (Fin s) (Fin m × (Finset.univ : Finset (I × J))) ℝ :=
      fun θ ↦ blockSparseSketch Finset.univ ℓ₀ (G θ)
    let yk : Θ → Fin s → ℝ := fun θ ↦ randomizedObSvtDual Finset.univ R (S θ) t δk ysk1 Xk
    ∫ θ, (∑ row : Fin s, (yk θ row - ys θ row) ^ 2) ∂μ ≤
      ∫ θ, (∑ row : Fin s, (ysk1 row - ys θ row) ^ 2) ∂μ := by
  have hdesc := proposition1_noisy_randomizedObSvt_descent hs R hR ℓ₀ hindep hG t hδk
    ysk1 ys Xk X Z hle hint_prev hint_curr hviol htight
  have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ s))
  have hnonneg : 0 ≤ ((1 / 256 : ℝ) ^ 2 * Real.log s) * δk ^ 2 *
      ((1 / 2 : ℝ) * ‖Xk - X‖ ^ 2 - ‖Z‖ ^ 2) := mul_nonneg (by positivity) (sub_nonneg.mpr hZ)
  linarith

end Proposition1NoisyRobustness

/-! ### 4. Joint `2 × 2` Intended-Domain Non-Vacuity Witness -/

section NonVacuity

open scoped Matrix.Norms.Frobenius in
/-- Joint `2 × 2` intended-domain non-vacuity witness for Theorem 5 and all three algorithms of
Proposition 1: `m = 2`, `s = 2`, `G ~ N(0, 1)^{2 × 4}`, `X = diag(1, 0)`, `X^{(k)} = diag(1/2, 0)`,
`Z = diag(1/4, 0)` satisfying `0 < ‖Z‖_F² ≤ (1/2) ‖X^{(k)} - X‖_F²`, and explicit measurable
`y_s(θ)` with strict contraction (`<`). -/
theorem randomizedAndNoisy_twoByTwo_nonvacuity :
    ∃ (X Z : Matrix (Fin 2) (Fin 2) ℝ) (Γ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (τ δk : ℝ)
      (yk1 y : Fin 2 × (Finset.univ : Finset (Fin 2 × Fin 2)) → ℝ) (ysk1 : Fin 2 → ℝ)
      (ys : (Fin 2 × (Finset.univ : Finset (Fin 2 × Fin 2)) → ℝ) → Fin 2 → ℝ),
      let Ω : Finset (Fin 2 × Fin 2) := Finset.univ
      let R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
        fun ℓ ↦ noisyOneBitDataMatrix (Set.univ : Set (Fin 2 × Fin 2)) X Z (Γ ℓ)
      let t : Fin 2 × Ω → ℝ := oneBitThresholdVec Ω R Γ
      let Xk : Matrix (Fin 2) (Fin 2) ℝ := obSvtIPrimal Ω R τ yk1
      let Xnoisy : Matrix (Fin 2) (Fin 2) ℝ := obSvtIPrimal Ω R τ y
      let ykI : Fin 2 × Ω → ℝ := obSvtIDual Ω R t δk yk1 Xk
      let ykII : Fin 2 × Ω → ℝ := obSvtIIDual Ω R t δk yk1 Xk
      let Θ := Fin 2 × Ω → ℝ
      let μ : Measure Θ := Measure.pi fun _ : Fin 2 × Ω ↦ gaussianReal 0 1
      let G : Θ → Matrix (Fin 2) Ω ℝ := fun θ row ω ↦ θ (row, ω)
      let S : Θ → Matrix (Fin 2) (Fin 2 × Ω) ℝ := fun θ ↦ blockSparseSketch Ω 0 (G θ)
      let ykR : Θ → Fin 2 → ℝ := fun θ ↦ randomizedObSvtDual Ω R (S θ) t δk ysk1 Xk
      X.rank = 1 ∧ Xk ≠ 0 ∧ Xk ≠ X ∧ Xnoisy = X + Z ∧
      0 < ‖Z‖ ^ 2 ∧ ‖Z‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖Xk - X‖ ^ 2 ∧
      0 < τ ∧ 0 < δk ∧ 0 < 2 * δk - δk ^ 2 * (2 : ℝ) ∧
      (∀ ℓ : Fin 2, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1) ∧
      obSvtIDual Ω R t δk y Xnoisy = y ∧ obSvtIIDual Ω R t δk yk1 Xk ≤ y ∧
      (∀ ω : Ω, oneBitMCOp Ω R Xk (0, ω) ≤ oneBitMCOp Ω R X (0, ω)) ∧
      (∀ ω : Ω, oneBitMCOp Ω R X (0, ω) ≤ t (0, ω)) ∧
      (∀ ω : Ω, oneBitMCOp Ω R Xk (0, ω) ≤ oneBitMCOp Ω R (X + Z) (0, ω)) ∧
      (∀ ω : Ω, oneBitMCOp Ω R (X + Z) (0, ω) ≤ t (0, ω)) ∧
      (fun ω : Ω ↦ t (0, ω) - oneBitMCOp Ω R Xk (0, ω)) ≠ 0 ∧
      Measurable ys ∧ (∀ᵐ θ ∂μ, ykR θ ≤ ys θ) ∧
      Integrable (fun θ ↦ ∑ row : Fin 2, (ysk1 row - ys θ row) ^ 2) μ ∧
      Integrable (fun θ ↦ ∑ row : Fin 2, (ykR θ row - ys θ row) ^ 2) μ ∧
      (∫ θ, (∑ row : Fin 2, (ykR θ row - ys θ row) ^ 2) ∂μ <
        ∫ θ, (∑ row : Fin 2, (ysk1 row - ys θ row) ^ 2) ∂μ) ∧
      (∑ p : Fin 2 × Ω, (ykI p - y p) ^ 2 < ∑ p : Fin 2 × Ω, (yk1 p - y p) ^ 2) ∧
      (∑ p : Fin 2 × Ω, (ykII p - y p) ^ 2 < ∑ p : Fin 2 × Ω, (yk1 p - y p) ^ 2) := by
  let Ω : Finset (Fin 2 × Fin 2) := Finset.univ
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 0]
  let Z₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 / 4 : ℝ), 0]
  let Γ₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![(5 / 4 : ℝ), 0]
  let R₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun ℓ ↦ noisyOneBitDataMatrix (Set.univ : Set (Fin 2 × Fin 2)) X₀ Z₀ (Γ₀ ℓ)
  let t₀ : Fin 2 × Ω → ℝ := oneBitThresholdVec Ω R₀ Γ₀
  let yk1₀ : Fin 2 × Ω → ℝ := fun p ↦ if p.2.1 = (0, 0) then (3 / 4 : ℝ) else 0
  let y₀ : Fin 2 × Ω → ℝ := fun p ↦ if p.2.1 = (0, 0) then (9 / 8 : ℝ) else 0
  let Θ := Fin 2 × Ω → ℝ
  let μ : Measure Θ := Measure.pi fun _ : Fin 2 × Ω ↦ gaussianReal 0 1
  let G : Θ → Matrix (Fin 2) Ω ℝ := fun θ row ω ↦ θ (row, ω)
  let S : Θ → Matrix (Fin 2) (Fin 2 × Ω) ℝ := fun θ ↦ blockSparseSketch Ω 0 (G θ)
  let ys₀ : Θ → Fin 2 → ℝ :=
    fun θ ↦ randomizedObSvtDual Ω R₀ (S θ) t₀ (1 / 2) 0 (obSvtIPrimal Ω R₀ 1 yk1₀)
  have hR_one : ∀ ℓ : Fin 2, ∀ i j : Fin 2, R₀ ℓ i j = 1 := fun ℓ i j ↦ by
    change noisyOneBitDataMatrix Set.univ X₀ Z₀ (Γ₀ ℓ) i j = 1
    rw [noisyOneBitDataMatrix_def, oneBitDataMatrix_apply_of_mem _ _ (Set.mem_univ _)]
    refine oneBitSign_of_nonneg ?_
    fin_cases i <;> fin_cases j <;> norm_num [X₀, Z₀, Γ₀]
  have hR_sq : ∀ ℓ : Fin 2, ∀ ω ∈ Ω, (R₀ ℓ ω.1 ω.2) ^ 2 = 1 := fun ℓ ω _ ↦ by
    rw [hR_one ℓ ω.1 ω.2, one_pow]
  have hadj_yk1 : oneBitMCAdjoint Ω R₀ yk1₀ = Matrix.diagonal ![(3 / 2 : ℝ), 0] := by
    ext i j; rw [oneBitMCAdjoint_apply]
    simp only [Ω, Finset.mem_univ, ↓reduceDIte, Fin.sum_univ_two, hR_one, one_mul, yk1₀]
    fin_cases i <;> fin_cases j <;> norm_num
  have hadj_y : oneBitMCAdjoint Ω R₀ y₀ = Matrix.diagonal ![(9 / 4 : ℝ), 0] := by
    ext i j; rw [oneBitMCAdjoint_apply]
    simp only [Ω, Finset.mem_univ, ↓reduceDIte, Fin.sum_univ_two, hR_one, one_mul, y₀]
    fin_cases i <;> fin_cases j <;> norm_num
  have hXk : obSvtIPrimal Ω R₀ 1 yk1₀ = Matrix.diagonal ![(1 / 2 : ℝ), 0] := by
    rw [obSvtIPrimal_eq_diagonal_fin2 Ω R₀ zero_le_one yk1₀ hadj_yk1]
    congr 1; funext i; fin_cases i <;> norm_num [Real.softThreshold_def]
  have hXnoisy : obSvtIPrimal Ω R₀ 1 y₀ = X₀ + Z₀ := by
    rw [obSvtIPrimal_eq_diagonal_fin2 Ω R₀ zero_le_one y₀ hadj_y]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Real.softThreshold_def, X₀, Z₀]
  have hZ_sq : ‖Z₀‖ ^ 2 = 1 / 16 := by
    dsimp only [Z₀]; rw [sq_frobeniusNorm_diagonal_fin2]; norm_num
  have hdiff_sq : ‖obSvtIPrimal Ω R₀ 1 yk1₀ - X₀‖ ^ 2 = 1 / 4 := by
    have hdiff : obSvtIPrimal Ω R₀ 1 yk1₀ - X₀ = Matrix.diagonal ![(-1 / 2 : ℝ), 0] := by
      rw [hXk]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [X₀]
    rw [hdiff, sq_frobeniusNorm_diagonal_fin2]; norm_num
  have ht_eq : oneBitMCOp Ω R₀ (X₀ + Z₀) = t₀ := by
    ext ⟨ℓ, ⟨⟨i, j⟩, _⟩⟩
    dsimp only [t₀]; rw [oneBitThresholdVec_apply, oneBitMCOp_apply, hR_one ℓ i j, one_mul, one_mul]
    fin_cases i <;> fin_cases j <;> norm_num [X₀, Z₀, Γ₀]
  have hy_nn : ∀ p : Fin 2 × Ω, 0 ≤ y₀ p := fun ⟨_, ⟨⟨i, j⟩, _⟩⟩ ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [y₀]
  have hfixed : obSvtIDual Ω R₀ t₀ (1 / 2) y₀ (obSvtIPrimal Ω R₀ 1 y₀) = y₀ :=
    obSvtIDual_eq_self_of_kkt Ω R₀ t₀ (by norm_num) _ y₀ hy_nn (by rw [hXnoisy, ht_eq])
      fun p ↦ by rw [hXnoisy, ht_eq, sub_self, mul_zero]
  have hle_II : obSvtIIDual Ω R₀ t₀ (1 / 2) yk1₀ (obSvtIPrimal Ω R₀ 1 yk1₀) ≤ y₀ := by
    rintro ⟨ℓ, ⟨⟨i, j⟩, _⟩⟩
    dsimp only [t₀]
    rw [obSvtIIDual_apply, hXk, oneBitThresholdVec_apply, oneBitMCOp_apply, hR_one ℓ i j]
    fin_cases i <;> fin_cases j <;> norm_num [yk1₀, y₀, Γ₀, posPart_def]
  have hviolX : ∀ ω : Ω, oneBitMCOp Ω R₀ (obSvtIPrimal Ω R₀ 1 yk1₀) (0, ω) ≤
      oneBitMCOp Ω R₀ X₀ (0, ω) := fun ⟨⟨i, j⟩, _⟩ ↦ by
    rw [hXk, oneBitMCOp_apply, oneBitMCOp_apply, hR_one 0 i j, one_mul, one_mul]
    fin_cases i <;> fin_cases j <;> norm_num [X₀]
  have htightX : ∀ ω : Ω, oneBitMCOp Ω R₀ X₀ (0, ω) ≤ t₀ (0, ω) := fun ⟨⟨i, j⟩, _⟩ ↦ by
    dsimp only [t₀]; rw [oneBitThresholdVec_apply, oneBitMCOp_apply, hR_one 0 i j, one_mul, one_mul]
    fin_cases i <;> fin_cases j <;> norm_num [X₀, Γ₀]
  have hviolXZ : ∀ ω : Ω, oneBitMCOp Ω R₀ (obSvtIPrimal Ω R₀ 1 yk1₀) (0, ω) ≤
      oneBitMCOp Ω R₀ (X₀ + Z₀) (0, ω) := fun ω ↦ by rw [ht_eq]; exact (hviolX ω).trans (htightX ω)
  have htightXZ : ∀ ω : Ω, oneBitMCOp Ω R₀ (X₀ + Z₀) (0, ω) ≤ t₀ (0, ω) := fun ω ↦ by rw [ht_eq]
  have hstep_pos : 0 < 2 * (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2 * (2 : ℝ) :=
    two_mul_sub_sq_mul_pos (by decide : 0 < 2) (by norm_num) (by norm_num)
  have hindep : iIndepFun (fun (p : Fin 2 × Ω) (θ : Θ) ↦ G θ p.1 p.2) μ :=
    iIndepFun_pi (μ := fun _ : Fin 2 × Ω ↦ gaussianReal 0 1) fun _ ↦ aemeasurable_id
  have hG : ∀ p : Fin 2 × Ω, HasLaw (fun θ ↦ G θ p.1 p.2) (gaussianReal 0 1) μ := fun p ↦
    (measurePreserving_eval (fun _ : Fin 2 × Ω ↦ gaussianReal 0 1) p).hasLaw
  have hys_meas : Measurable ys₀ := by
    refine measurable_pi_iff.mpr fun row ↦ ?_
    simp only [ys₀, randomizedObSvtDual_apply, Pi.zero_apply, zero_add]
    refine measurable_const.mul ?_
    have hdot : Measurable (fun θ : Θ ↦
        (S θ *ᵥ t₀) row - sketchedMCOp Ω R₀ (S θ) (obSvtIPrimal Ω R₀ 1 yk1₀) row) := by
      rw [show (fun θ : Θ ↦ (S θ *ᵥ t₀) row - sketchedMCOp Ω R₀ (S θ)
          (obSvtIPrimal Ω R₀ 1 yk1₀) row) = fun θ : Θ ↦ ∑ ω : Ω, G θ row ω *
          (t₀ (0, ω) - oneBitMCOp Ω R₀ (obSvtIPrimal Ω R₀ 1 yk1₀) (0, ω)) from funext fun θ ↦ by
        rw [sketchedMCOp_apply, ← Pi.sub_apply, ← Matrix.mulVec_sub]
        dsimp only [S]; rw [blockSparseSketch_mulVec]; rfl]
      exact Finset.measurable_sum Finset.univ fun ω _ ↦
        (measurable_pi_apply (row, ω)).mul measurable_const
    rw [show (fun θ : Θ ↦ posPart ((S θ *ᵥ t₀) row -
        sketchedMCOp Ω R₀ (S θ) (obSvtIPrimal Ω R₀ 1 yk1₀) row)) = fun θ ↦
        max ((S θ *ᵥ t₀) row - sketchedMCOp Ω R₀ (S θ) (obSvtIPrimal Ω R₀ 1 yk1₀) row) 0 from
      funext fun θ ↦ posPart_def _]
    exact hdot.max measurable_const
  let u : Ω → ℝ := fun ω ↦ t₀ (0, ω) - oneBitMCOp Ω R₀ (obSvtIPrimal Ω R₀ 1 yk1₀) (0, ω)
  have hsum_prev : (fun θ : Θ ↦ ∑ row : Fin 2, ((0 : Fin 2 → ℝ) row - ys₀ θ row) ^ 2) =
      fun θ ↦ (1 / 2 : ℝ) ^ 2 * ∑ row : Fin 2, (posPart ((G θ *ᵥ u) row)) ^ 2 := by
    ext θ; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun row _ ↦ ?_
    simp only [ys₀, Pi.zero_apply, zero_sub, neg_sq, randomizedObSvtDual_apply, zero_add]
    have hres : (S θ *ᵥ t₀) row - sketchedMCOp Ω R₀ (S θ) (obSvtIPrimal Ω R₀ 1 yk1₀) row =
        (G θ *ᵥ u) row := by
      rw [← Pi.sub_apply, sketchedMCOp_def, ← Matrix.mulVec_sub]
      dsimp only [S]; rw [blockSparseSketch_mulVec]; rfl
    rw [hres, mul_pow]
  have hint_prev : Integrable (fun θ ↦ ∑ row : Fin 2, ((0 : Fin 2 → ℝ) row - ys₀ θ row) ^ 2) μ :=
    by rw [hsum_prev]; exact (integrable_sum_sq_posPart_mulVec Ω hindep hG u).const_mul _
  have hint_curr : Integrable (fun θ ↦ ∑ row : Fin 2,
      (randomizedObSvtDual Ω R₀ (S θ) t₀ (1 / 2) 0 (obSvtIPrimal Ω R₀ 1 yk1₀) row -
        ys₀ θ row) ^ 2) μ := by simp [ys₀]
  refine ⟨X₀, Z₀, Γ₀, 1, (1 / 2 : ℝ), yk1₀, y₀, 0, ys₀, ?_, ?_, ?_, hXnoisy, ?_, ?_,
    zero_lt_one, by norm_num, hstep_pos, hR_sq, hfixed, hle_II, hviolX, htightX,
    hviolXZ, htightXZ, ?_, hys_meas, Filter.Eventually.of_forall (fun _ ↦ le_rfl),
    hint_prev, hint_curr, ?_, ?_, ?_⟩
  · dsimp only [X₀]; rw [Matrix.rank_diagonal, Fintype.card_subtype]
    rw [show (Finset.univ.filter fun i : Fin 2 ↦ (![(1 : ℝ), 0] : Fin 2 → ℝ) i ≠ 0) =
      {(0 : Fin 2)} from by ext i; fin_cases i <;> norm_num]; rfl
  · intro h0; rw [hXk] at h0; have h00 := congrFun (congrFun h0 0) 0; norm_num at h00
  · intro heq; rw [hXk] at heq; have h00 := congrFun (congrFun heq 0) 0; norm_num [X₀] at h00
  · rw [hZ_sq]; norm_num
  · rw [hZ_sq, hdiff_sq]; norm_num
  · intro hu0
    have h0 := congrFun hu0 ⟨(0, 0), Finset.mem_univ _⟩
    change t₀ (0, ⟨(0, 0), Finset.mem_univ _⟩) -
      oneBitMCOp Ω R₀ (obSvtIPrimal Ω R₀ 1 yk1₀) (0, ⟨(0, 0), Finset.mem_univ _⟩) = 0 at h0
    dsimp only [t₀] at h0
    rw [oneBitThresholdVec_apply, hXk, oneBitMCOp_apply, hR_one 0 0 0] at h0
    norm_num [Γ₀] at h0
  · have hthm5 := theorem5_randomizedObSvt_convergence_maskProj (by decide : 2 ≤ 2) Ω R₀ hR_sq
      0 hindep hG t₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) 0 ys₀ (obSvtIPrimal Ω R₀ 1 yk1₀) X₀
      (Filter.Eventually.of_forall fun _ ↦ le_rfl) hint_prev hint_curr hviolX htightX
    have hlog_pos : 0 < Real.log (2 : ℕ) := by simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hmask_pos : 0 < ‖maskProj (Ω : Set (Fin 2 × Fin 2))
        (obSvtIPrimal Ω R₀ 1 yk1₀ - X₀)‖ ^ 2 := by
      rw [show (Ω : Set (Fin 2 × Fin 2)) = Set.univ by ext p; simp [Ω], maskProj_univ, hdiff_sq]
      norm_num
    have hdrop_pos : 0 < ((1 / 256 : ℝ) ^ 2 * Real.log (2 : ℕ)) * (1 / 2 : ℝ) ^ 2 *
        ‖maskProj (Ω : Set (Fin 2 × Fin 2)) (obSvtIPrimal Ω R₀ 1 yk1₀ - X₀)‖ ^ 2 := by
      positivity
    linarith
  · have hprop1 := proposition1_noisy_obSvtI_descent Ω R₀ hR_sq t₀ 1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hstep_pos.le yk1₀ y₀ X₀ Z₀ hXnoisy hfixed
    have hrem_pos : 0 < (2 * (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2 * (2 : ℝ)) *
        ((1 / 2 : ℝ) * ‖obSvtIPrimal Ω R₀ 1 yk1₀ - X₀‖ ^ 2 - ‖Z₀‖ ^ 2) := by
      rw [hdiff_sq, hZ_sq]; nlinarith [hstep_pos]
    linarith
  · have hprop2 := proposition1_noisy_obSvtII_descent R₀ hR_sq t₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      yk1₀ y₀ (obSvtIPrimal Ω R₀ 1 yk1₀) X₀ Z₀ hle_II
      (fun ⟨ℓ, ⟨⟨i, j⟩, _⟩⟩ ↦ by
        rw [hXk, oneBitMCOp_apply, oneBitMCOp_apply, hR_one ℓ i j, one_mul, one_mul]
        fin_cases i <;> fin_cases j <;> norm_num [X₀, Z₀])
      (fun ⟨ℓ, ⟨⟨i, j⟩, _⟩⟩ ↦ by rw [ht_eq])
    have hrem_pos : 0 < (2 : ℝ) * (1 / 2 : ℝ) ^ 2 *
        ((1 / 2 : ℝ) * ‖obSvtIPrimal Ω R₀ 1 yk1₀ - X₀‖ ^ 2 - ‖Z₀‖ ^ 2) := by
      rw [hdiff_sq, hZ_sq]; norm_num
    linarith

end NonVacuity

end Papers.arxiv_2310_03224
