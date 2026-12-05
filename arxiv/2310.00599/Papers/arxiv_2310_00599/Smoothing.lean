module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Kon Kam King, Andrea Pandolfi,
   Marco Piretto, Matteo Ruggiero, "Approximate filtering via discrete dual processes",
   arXiv:2310.00599, https://arxiv.org/abs/2310.00599, DOI:
   https://doi.org/10.1016/j.spa.2023.104268. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2310_00599.CostToGo

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Trajectory Marginalization and Discrete-Dual Smoothing

Genuine hidden Markov model trajectory-space Fubini marginalizations on `Measure.pi` connecting
`hmmTrajectoryDensity` to `hmmFilterDensity` and `hmmSmoothDensity`, together with the countable
product-mixture representation of marginal smoothing densities under Assumptions 1–4, from
Guillaume Kon Kam King, Andrea Pandolfi, Marco Piretto, and Matteo Ruggiero, *Approximate filtering
via discrete dual processes* (`arXiv:2310.00599`, Section 3), proved under standard Lean axioms.

## Main declarations

* `integral_hmmTrajectoryDensity_prefix`, `integral_hmmTrajectoryDensity_eq_prod`,
  `hmmFilterDensity_eq_trajectoryMarginal`, `integral_hmmTrajectoryDensity_otherCoords`,
  `hmmSmoothDensity_eq_trajectoryMarginal`: exact trajectory-space Fubini identities relating
  `hmmTrajectoryDensity` on `Measure.pi` to `hmmFilterDensity` and `hmmSmoothDensity`.
* `prop_smoothing_of_integrable`, `prop_smoothing`: joint countable-mixture representation of
  marginal smoothing densities $p(x_i \mid y_{0:n})$ over $\mathcal{M} \times \mathcal{M}$.

## Source correspondence

- `23.11.25_proofs.tex` (`arXiv:2310.00599`, Section 3,
  L385–399 and L524–584):
  - `\eqref{filtering distr general}` (L387): `integral_hmmTrajectoryDensity_prefix`,
    `hmmFilterDensity_eq_trajectoryMarginal`.
  - `\eqref{smoothing distr general}` (L397) and `\eqref{smoothing_expression}` (L571–573):
    `integral_hmmTrajectoryDensity_otherCoords`, `hmmSmoothDensity_eq_trajectoryMarginal`.
  - Proposition `\ref{prop: smoothing}` (L548–581): `prop_smoothing_of_integrable`,
    `prop_smoothing`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Papers.arxiv_2310_00599

/-! ### Trajectory-space Fubini marginalizations on `Measure.pi` -/

section TrajectoryMarginalization

variable {X Y M Θ : Type*} [MeasurableSpace X]
  {μX : Measure X} {dom : Set X} {π : X → ℝ} {P : ℝ → X → X → ℝ}
  {f : X → Y → ℝ} {h : X → M → Θ → ℝ} {origin : M} {tMap : Y → M → M} {TMap : Y → Θ → Θ}
  {ΘFlow : ℝ → Θ → Θ} {pDual : ℝ → Θ → M → M → ℝ}

omit [MeasurableSpace X] in
private lemma snoc_last_const {i : ℕ} (p : Fin i → X) (x : X) :
    Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) p x (Fin.last i) = x :=
  Fin.snoc_last (n := i) (α := fun _ ↦ X) x p

omit [MeasurableSpace X] in
private lemma snoc_castSucc_const {i : ℕ} (p : Fin i → X) (x : X) (k : Fin i) :
    Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) p x k.castSucc = p k :=
  Fin.snoc_castSucc (n := i) (α := fun _ ↦ X) x p k

omit [MeasurableSpace X] in
private lemma snoc_zero_last_const (p : Fin 0 → X) (x : X) :
    Fin.snoc (α := fun _ : Fin 1 ↦ X) p x 0 = x := by simpa using snoc_last_const p x

private lemma ofReal_int_nn {α : Type*} [MeasurableSpace α] {ν : Measure α} {g : α → ℝ}
    (hi : Integrable g ν) (hn : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal (∫ x, g x ∂ν) = ∫⁻ x, ENNReal.ofReal (g x) ∂ν :=
  ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)

private lemma mem_dom_pos (h1 : IsReversibleSignalDensity μX dom π P) {x : X}
    (hx : 0 < π x) : x ∈ dom := by_contra fun hn ↦ hx.ne' (h1.pi_eq_zero_of_notMem x hn)

private lemma pi_zero_npos (h1 : IsReversibleSignalDensity μX dom π P) {x : X}
    (hx : x ∉ {z | 0 < π z}) : π x = 0 := le_antisymm (not_lt.mp hx) (h1.nonneg_pi x)

private lemma summable_tsum_ofReal {α : Type*} {g : α → ℝ} (hn : ∀ a, 0 ≤ g a)
    (hne : ∑' a, ENNReal.ofReal (g a) ≠ ⊤) : Summable g :=
  (funext fun a ↦ ENNReal.toReal_ofReal (hn a) : (fun a ↦ (ENNReal.ofReal (g a)).toReal) = g) ▸
    ENNReal.summable_toReal hne

private lemma tsum_eq_toReal_ofReal {α : Type*} {g : α → ℝ} (hn : ∀ a, 0 ≤ g a) :
    ∑' a, g a = (∑' a, ENNReal.ofReal (g a)).toReal := by
  by_cases hg : Summable g
  · rw [← ENNReal.ofReal_tsum_of_nonneg hn hg, ENNReal.toReal_ofReal (tsum_nonneg hn)]
  · rw [tsum_eq_zero_of_not_summable hg,
      not_ne_iff.mp fun hne ↦ hg (summable_tsum_ofReal hn hne), ENNReal.toReal_top]

private lemma integrable_nn_ne_top {α : Type*} [MeasurableSpace α] {ν : Measure α} {g : α → ℝ}
    (hm : AEMeasurable g ν) (hn : ∀ x, 0 ≤ g x) (hf : ∫⁻ x, ENNReal.ofReal (g x) ∂ν ≠ ⊤) :
    Integrable g ν :=
  (integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal hf).congr
    (Filter.Eventually.of_forall fun x ↦ ENNReal.toReal_ofReal (hn x))

private lemma integral_eq_toReal_ofReal {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g : α → ℝ} (hm : AEMeasurable g ν) (hn : ∀ x, 0 ≤ g x) :
    ∫ x, g x ∂ν = (∫⁻ x, ENNReal.ofReal (g x) ∂ν).toReal := by
  by_cases hf : ∫⁻ x, ENNReal.ofReal (g x) ∂ν = ⊤
  · rw [hf, ENNReal.toReal_top]
    exact integral_undef fun hi ↦ ENNReal.ofReal_ne_top (hf ▸ ofReal_int_nn hi hn)
  · rw [← ofReal_int_nn (integrable_nn_ne_top hm hn hf) hn,
      ENNReal.toReal_ofReal (integral_nonneg hn)]

private lemma measurable_ofReal_mixture [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {w : M → ℝ} (hw_nn : ∀ m, 0 ≤ w m) (θ : Θ) :
    Measurable (fun x ↦ ENNReal.ofReal (dualityMixture h π w θ x)) := by
  rw [show (fun x ↦ ENNReal.ofReal (dualityMixture h π w θ x)) = fun x ↦ ENNReal.ofReal
      (∑' m, ENNReal.ofReal (w m * dualityFamilyDensity h π x m θ)).toReal from funext fun x ↦ by
    rw [dualityMixture_apply, tsum_eq_toReal_ofReal fun m ↦
      mul_nonneg (hw_nn m) (dualityFamilyDensity_nonneg_of_integrable h1 h2 x m θ)]]
  refine (Measurable.tsum fun m ↦ ?_).ennreal_toReal.ennreal_ofReal
  simp_rw [dualityFamilyDensity_apply]
  exact (((h2.measurable_h m θ).mul h1.measurable_pi).const_mul (w m)).ennreal_ofReal

private lemma trans_zero_pos_npos (h1 : IsReversibleSignalDensity μX dom π P) {Δ : ℝ} (hΔ : 0 < Δ)
    {x x' : X} (hx : x ∈ {z | 0 < π z}) (hx' : x' ∉ {z | 0 < π z}) : P Δ x x' = 0 := by
  have hrev := h1.reversible_everywhere hΔ x x'; rw [pi_zero_npos h1 hx', zero_mul] at hrev
  exact (mul_eq_zero.mp hrev).resolve_left (show 0 < π x from hx).ne'

private lemma eLast_symm_eq_snoc {i : ℕ} (x : X) (p : Fin i → X) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (i + 1) ↦ X) (Fin.last i)).symm (x, p) =
      Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) p x := by
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact Fin.insertNth_last (α := fun _ : Fin (i + 1) ↦ X) x p

private lemma measurable_hmmTrajectoryDensity (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → Y) (n : ℕ) : Measurable (hmmTrajectoryDensity P f Δ π y n) := by
  rw [hmmTrajectoryDensity_def]
  exact ((h1.measurable_pi.comp (measurable_pi_apply 0)).mul ((h2.measurable_f (y 0)).comp
      (measurable_pi_apply 0))).mul (Finset.measurable_prod Finset.univ fun k _ ↦
    ((h1.measurable_trans Δ hΔ).comp ((measurable_pi_apply k.castSucc).prodMk
        (measurable_pi_apply (X := fun _ : Fin (n + 1) ↦ X) k.succ))).mul
      ((h2.measurable_f (y ((k : ℕ) + 1))).comp
        (measurable_pi_apply (X := fun _ : Fin (n + 1) ↦ X) k.succ)))

private lemma measurable_snoc_const {i : ℕ} (x : X) :
    Measurable (fun past : Fin i → X ↦ Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) past x) :=
  measurable_pi_iff.mpr fun m ↦ Fin.lastCases (by simp)
    (fun k ↦ by simpa [snoc_castSucc_const] using measurable_pi_apply k) m

private lemma hmmTrajectoryDensity_nonneg (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → Y) (n : ℕ) (xVec : Fin (n + 1) → X) :
    0 ≤ hmmTrajectoryDensity P f Δ π y n xVec := by
  classical
  rw [hmmTrajectoryDensity_apply]
  exact mul_nonneg (if hx0 : xVec 0 ∈ dom then mul_nonneg (h1.nonneg_pi _) (h2.nonneg_f _ hx0 _)
      else by rw [h1.pi_eq_zero_of_notMem _ hx0, zero_mul])
    (Finset.prod_nonneg fun k _ ↦ if hxk : xVec k.succ ∈ dom then
      mul_nonneg (h1.nonneg_trans Δ hΔ _ _) (h2.nonneg_f _ hxk _)
      else by rw [h1.trans_eq_zero_of_notMem Δ hΔ _ _ hxk, zero_mul])

private lemma hmmTrajectoryDensity_snoc_eq_zero_of_notMem
    (h1 : IsReversibleSignalDensity μX dom π P) {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → Y) :
    ∀ (i : ℕ) (past : Fin i → X) {x : X}, x ∉ {z | 0 < π z} →
      hmmTrajectoryDensity P f Δ π y i (Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) past x) = 0
  | 0, past, x, hx => by
    rw [hmmTrajectoryDensity_zero, snoc_zero_last_const, pi_zero_npos h1 hx, zero_mul]
  | i + 1, past, x, hx => by
    rw [hmmTrajectoryDensity_snoc]
    if hlast : past (Fin.last i) ∈ {z | 0 < π z} then
      rw [trans_zero_pos_npos h1 hΔ hlast hx, zero_mul, mul_zero]
    else rw [← Fin.snoc_init_self past,
      hmmTrajectoryDensity_snoc_eq_zero_of_notMem h1 hΔ y i (Fin.init past) hlast, zero_mul]

private lemma lintegral_and_integral_hmmTrajectoryDensity_prefix [SigmaFinite μX] [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1) (y : ℕ → Y) :
    ∀ i : ℕ, (∀ k ≤ i, 0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) →
    let Zi := ∏ k ∈ Finset.range (i + 1),
      marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)
    (∀ᵐ x_i ∂μX, ∫⁻ past : Fin i → X, ENNReal.ofReal
      (hmmTrajectoryDensity P f Δ π y i (Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) past x_i))
        ∂Measure.pi (fun _ ↦ μX) = ENNReal.ofReal (Zi * hmmFilterDensity μX P f Δ π y i x_i)) ∧
    ∀ x_i : X, ∫ past : Fin i → X,
      hmmTrajectoryDensity P f Δ π y i (Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) past x_i)
        ∂Measure.pi (fun _ ↦ μX) = Zi * hmmFilterDensity μX P f Δ π y i x_i
  | 0, hmarg => by
    dsimp only; rw [Finset.range_one, Finset.prod_singleton]
    have hZ0 : marginalLikelihood μX f π (y 0) ≠ 0 := by
      simpa [hmmPredDensity_zero] using (hmarg 0 le_rfl).ne'
    have hval : ∀ x₀ (past : Fin 0 → X),
        hmmTrajectoryDensity P f Δ π y 0 (Fin.snoc (α := fun _ : Fin 1 ↦ X) past x₀) =
          marginalLikelihood μX f (hmmPredDensity μX P f Δ π y 0) (y 0) *
            hmmFilterDensity μX P f Δ π y 0 x₀ := fun x₀ past ↦ by
      rw [hmmTrajectoryDensity_zero, snoc_zero_last_const, hmmFilterDensity_eq_updateOp,
        hmmPredDensity_zero, updateOp_apply, mul_comm (π x₀), mul_div_cancel₀ _ hZ0]
    exact ⟨Filter.Eventually.of_forall fun x₀ ↦ by
        simp_rw [hval x₀]; rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ μX), lintegral_dirac],
      fun x₀ ↦ by simp_rw [hval x₀]; rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ μX), integral_dirac]⟩
  | i + 1, hmarg => by
    obtain ⟨hL_ih, _⟩ := lintegral_and_integral_hmmTrajectoryDensity_prefix h1 h2 h3 hΔ hθ₀ y i
      fun k hk ↦ hmarg k (Nat.le_succ_of_le hk)
    let Z := fun k ↦ marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)
    let Zi := ∏ k ∈ Finset.range (i + 1), Z k
    let F := hmmFilterDensity μX P f Δ π y
    have hZi_pos : 0 < Zi := Finset.prod_pos fun k hk ↦ hmarg k (Finset.mem_range.mp hk).le
    have hZn_pos : 0 < Z (i + 1) := hmarg (i + 1) le_rfl
    obtain ⟨_, _, _, _, hwFi_nn, hwFi_sum, _, hFi⟩ :=
      hmmFilterDensity_eq_dualityMixture_of_integrable h1 h2 h3 hΔ hθ₀ y i fun k hk ↦
        hmarg k (Nat.le_succ_of_le hk)
    obtain ⟨_, _, _, _, _, _, _, hFi1⟩ :=
      hmmFilterDensity_eq_dualityMixture_of_integrable h1 h2 h3 hΔ hθ₀ y (i + 1) hmarg
    have hFi_nn : ∀ z, 0 ≤ F i z := fun z ↦ by
      rw [show F i z = hmmFilterDensity μX P f Δ π y i z from rfl, hFi z]
      exact dualityMixture_nonneg_of_integrable h1 h2 hwFi_nn _ z
    have hFi_meas : Measurable (fun z ↦ ENNReal.ofReal (F i z)) := by
      simp_rw [show ∀ z, F i z = hmmFilterDensity μX P f Δ π y i z from fun _ ↦ rfl, hFi]
      exact measurable_ofReal_mixture h1 h2 hwFi_nn _
    have hL_step : ∀ x' ∈ dom, (∫⁻ past : Fin (i + 1) → X,
        ENNReal.ofReal (hmmTrajectoryDensity P f Δ π y (i + 1)
          (Fin.snoc (α := fun _ : Fin (i + 2) ↦ X) past x')) ∂Measure.pi (fun _ ↦ μX)) =
        ENNReal.ofReal (Zi * f x' (y (i + 1))) *
          ∫⁻ x_i, ENNReal.ofReal (F i x_i * P Δ x_i x') ∂μX :=
      fun x' hx' ↦ by
        let eLast := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (i + 1) ↦ X) (Fin.last i)
        rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (i + 1) ↦ μX) (Fin.last i)).symm
          eLast).lintegral_comp_emb eLast.symm.measurableEmbedding]
        change ∫⁻ p : X × (Fin i → X), ENNReal.ofReal (hmmTrajectoryDensity P f Δ π y (i + 1)
          (Fin.snoc (α := fun _ : Fin (i + 2) ↦ X) (eLast.symm p) x'))
          ∂μX.prod (Measure.pi fun _ ↦ μX) = _
        have hmp_m : AEMeasurable (fun p : X × (Fin i → X) ↦
            ENNReal.ofReal (hmmTrajectoryDensity P f Δ π y (i + 1)
              (Fin.snoc (α := fun _ : Fin (i + 2) ↦ X) (eLast.symm p) x')))
            (μX.prod (Measure.pi fun _ ↦ μX)) :=
          (((measurable_hmmTrajectoryDensity h1 h2 hΔ y (i + 1)).comp
            ((measurable_snoc_const x').comp eLast.symm.measurable)).ennreal_ofReal).aemeasurable
        rw [lintegral_prod _ hmp_m]
        have hinner : ∀ᵐ x_i ∂μX, (∫⁻ init : Fin i → X, ENNReal.ofReal (hmmTrajectoryDensity P f Δ π
              y (i + 1) (Fin.snoc (α := fun _ : Fin (i + 2) ↦ X) (eLast.symm (x_i, init)) x'))
              ∂Measure.pi (fun _ ↦ μX)) =
            ENNReal.ofReal (Zi * f x' (y (i + 1))) * ENNReal.ofReal (F i x_i * P Δ x_i x') := by
          filter_upwards [hL_ih] with x_i hLi
          have hfac : (fun init : Fin i → X ↦ ENNReal.ofReal (hmmTrajectoryDensity P f Δ π y (i + 1)
              (Fin.snoc (α := fun _ : Fin (i + 2) ↦ X) (eLast.symm (x_i, init)) x'))) =
              fun init : Fin i → X ↦ ENNReal.ofReal (hmmTrajectoryDensity P f Δ π y i
                (Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) init x_i)) *
                ENNReal.ofReal (P Δ x_i x' * f x' (y (i + 1))) := funext fun init ↦ by
            rw [eLast_symm_eq_snoc x_i init, hmmTrajectoryDensity_snoc, snoc_last_const init x_i,
              ENNReal.ofReal_mul (hmmTrajectoryDensity_nonneg h1 h2 hΔ y i _)]
          rw [hfac, lintegral_mul_const _ (show Measurable fun init : Fin i → X ↦
              ENNReal.ofReal (hmmTrajectoryDensity P f Δ π y i
                (Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) init x_i)) from
              ((measurable_hmmTrajectoryDensity h1 h2 hΔ y i).comp
                (measurable_snoc_const x_i)).ennreal_ofReal), hLi,
            ← ENNReal.ofReal_mul (mul_nonneg hZi_pos.le (hFi_nn x_i)),
            ← ENNReal.ofReal_mul (mul_nonneg hZi_pos.le (h2.nonneg_f x' hx' (y (i + 1))))]
          congr 1; change (Zi * F i x_i) * _ = _; ring
        rw [lintegral_congr_ae hinner]
        exact lintegral_const_mul _ ((funext fun x_i ↦ ENNReal.ofReal_mul (hFi_nn x_i)) ▸
          hFi_meas.mul (((h1.measurable_trans Δ hΔ).comp
            (measurable_id.prodMk measurable_const)).ennreal_ofReal))
    have hnotMem0 : ∀ {x' : X}, x' ∉ dom → ∀ past : Fin (i + 1) → X,
        hmmTrajectoryDensity P f Δ π y (i + 1)
          (Fin.snoc (α := fun _ : Fin (i + 2) ↦ X) past x') = 0 := fun hx' past ↦
      hmmTrajectoryDensity_snoc_eq_zero_of_notMem h1 hΔ y (i + 1) past fun hpos ↦
        (show 0 < π _ from hpos).ne' (h1.pi_eq_zero_of_notMem _ hx')
    have hupd : ∀ x', (Zi * f x' (y (i + 1))) * hmmPredDensity μX P f Δ π y (i + 1) x' =
        (Zi * Z (i + 1)) * F (i + 1) x' := fun x' ↦ by
      have hz : Z (i + 1) * F (i + 1) x' =
          f x' (y (i + 1)) * hmmPredDensity μX P f Δ π y (i + 1) x' := by
        rw [show F (i + 1) x' = hmmFilterDensity μX P f Δ π y (i + 1) x' from rfl,
          hmmFilterDensity_apply, updateOp_apply]; exact mul_div_cancel₀ _ hZn_pos.ne'
      rw [mul_assoc Zi (Z (i + 1)), hz, mul_assoc]
    refine ⟨?_, fun x' ↦ ?_⟩
    · filter_upwards [ae_summable_and_integrable_propOp_dualityMixture_of_integrable
        h1 h2 h3 hΔ hwFi_nn hwFi_sum (forwardParam TMap ΘFlow Δ θ₀ y i)] with x' ⟨_, hint_x⟩
      if hx' : x' ∈ dom then
        rw [← (funext hFi : F i = _)] at hint_x
        rw [hL_step x' hx', ← ofReal_int_nn hint_x
            (fun x_i ↦ mul_nonneg (hFi_nn x_i) (h1.nonneg_trans Δ hΔ x_i x')),
          ← propOp_apply, ← hmmPredDensity_succ,
          ← ENNReal.ofReal_mul (mul_nonneg hZi_pos.le (h2.nonneg_f x' hx' (y (i + 1)))),
          Finset.prod_range_succ, hupd x']
      else simp_rw [hnotMem0 hx', hFi1 x', dualityMixture_eq_zero_of_notMem h1 h _ _ hx',
        mul_zero, ENNReal.ofReal_zero, lintegral_zero]
    · if hx' : x' ∈ dom then
        have hm_p : Measurable fun past : Fin (i + 1) → X ↦ hmmTrajectoryDensity P f Δ π y (i + 1)
            (Fin.snoc (α := fun _ : Fin (i + 2) ↦ X) past x') :=
          (measurable_hmmTrajectoryDensity h1 h2 hΔ y (i + 1)).comp (measurable_snoc_const x')
        have hae_m : AEMeasurable (fun x_i ↦ F i x_i * P Δ x_i x') μX := by
          simp_rw [show ∀ z, F i z = hmmFilterDensity μX P f Δ π y i z from fun _ ↦ rfl, hFi]
          exact (integrable_dualityMixture_of_integrable h1 h2 hwFi_nn hwFi_sum _).aemeasurable.mul
            ((h1.measurable_trans Δ hΔ).comp (measurable_id.prodMk measurable_const)).aemeasurable
        rw [integral_eq_toReal_ofReal hm_p.aemeasurable
            (fun past ↦ hmmTrajectoryDensity_nonneg h1 h2 hΔ y (i + 1) _),
          hL_step x' hx', ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (mul_nonneg hZi_pos.le (h2.nonneg_f x' hx' (y (i + 1)))),
          ← integral_eq_toReal_ofReal hae_m fun x_i ↦
            mul_nonneg (hFi_nn x_i) (h1.nonneg_trans Δ hΔ x_i x'),
          ← propOp_apply, ← hmmPredDensity_succ, Finset.prod_range_succ, hupd x']
      else simp_rw [hnotMem0 hx', hFi1 x', dualityMixture_eq_zero_of_notMem h1 h _ _ hx',
        mul_zero, integral_zero]

/-- Prefix trajectory marginalization: integrating `hmmTrajectoryDensity P f Δ π y i` over past
coordinates `past : Fin i → X` wrt `Measure.pi` yields the unnormalized filtering density
$(\prod_{k=0}^i \mu_{\nu_{k|0:k-1}}(y_k)) \nu_{i|0:i}(x_i)$ under
`IsIntegrableConjugateDualityFamily`. -/
theorem integral_hmmTrajectoryDensity_prefix_of_integrable [SigmaFinite μX] [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) (i : ℕ)
    (hmarg : ∀ k ≤ i, 0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k))
    (x_i : X) :
    ∫ past : Fin i → X,
      hmmTrajectoryDensity P f Δ π y i (Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) past x_i)
        ∂Measure.pi (fun _ ↦ μX) =
      (∏ k ∈ Finset.range (i + 1),
        marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) *
        hmmFilterDensity μX P f Δ π y i x_i :=
  (lintegral_and_integral_hmmTrajectoryDensity_prefix h1 h2 h3 hΔ hθ₀ y i hmarg).2 x_i

/-- Prefix trajectory marginalization under `IsConjugateDualityFamily`. -/
theorem integral_hmmTrajectoryDensity_prefix [SigmaFinite μX] [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) (i : ℕ)
    (hmarg : ∀ k ≤ i, 0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k))
    (x_i : X) :
    ∫ past : Fin i → X,
      hmmTrajectoryDensity P f Δ π y i (Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) past x_i)
        ∂Measure.pi (fun _ ↦ μX) =
      (∏ k ∈ Finset.range (i + 1),
        marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) *
        hmmFilterDensity μX P f Δ π y i x_i :=
  integral_hmmTrajectoryDensity_prefix_of_integrable
    h1 (h2.toIntegrable h1) h3 hΔ hθ₀ y i hmarg x_i

/-- Total trajectory joint likelihood integral over `Fin (i + 1) → X` equals the product of
predictive marginal likelihoods $\prod_{k=0}^i \mu_{\nu_{k|0:k-1}}(y_k) > 0$ under
`IsIntegrableConjugateDualityFamily`. -/
theorem integral_hmmTrajectoryDensity_eq_prod_of_integrable [SigmaFinite μX] [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) (i : ℕ)
    (hmarg : ∀ k ≤ i, 0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) :
    Integrable (hmmTrajectoryDensity P f Δ π y i) (Measure.pi (fun _ ↦ μX)) ∧
    (∫ xVec : Fin (i + 1) → X, hmmTrajectoryDensity P f Δ π y i xVec ∂Measure.pi (fun _ ↦ μX) =
      ∏ k ∈ Finset.range (i + 1),
        marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) ∧
    0 < ∫ xVec : Fin (i + 1) → X,
      hmmTrajectoryDensity P f Δ π y i xVec ∂Measure.pi (fun _ ↦ μX) := by
  let Zi := ∏ k ∈ Finset.range (i + 1),
    marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)
  have hZi_pos : 0 < Zi :=
    Finset.prod_pos fun k hk ↦ hmarg k (by rw [Finset.mem_range] at hk; omega)
  obtain ⟨hL_pre, _⟩ := lintegral_and_integral_hmmTrajectoryDensity_prefix h1 h2 h3 hΔ hθ₀ y i hmarg
  obtain ⟨_, _, _, _, hwFi_nn, hwFi_sum, hwFi_one, hFi_eq⟩ :=
    hmmFilterDensity_eq_dualityMixture_of_integrable h1 h2 h3 hΔ hθ₀ y i hmarg
  let eLast := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (i + 1) ↦ X) (Fin.last i)
  have hL : ∫⁻ xVec : Fin (i + 1) → X,
      ENNReal.ofReal (hmmTrajectoryDensity P f Δ π y i xVec) ∂Measure.pi (fun _ ↦ μX) =
      ENNReal.ofReal Zi := by
    rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (i + 1) ↦ μX) (Fin.last i)).symm
      eLast).lintegral_comp_emb eLast.symm.measurableEmbedding]
    change ∫⁻ p : X × (Fin i → X), ENNReal.ofReal
      (hmmTrajectoryDensity P f Δ π y i (eLast.symm p)) ∂μX.prod (Measure.pi fun _ ↦ μX) =
      ENNReal.ofReal Zi
    have hmp_m : AEMeasurable (fun p : X × (Fin i → X) ↦
        ENNReal.ofReal (hmmTrajectoryDensity P f Δ π y i (eLast.symm p)))
        (μX.prod (Measure.pi fun _ ↦ μX)) :=
      (((measurable_hmmTrajectoryDensity h1 h2 hΔ y i).comp
        eLast.symm.measurable).ennreal_ofReal).aemeasurable
    rw [lintegral_prod _ hmp_m]
    have hcongr : ∀ᵐ x_i ∂μX, (∫⁻ past : Fin i → X, ENNReal.ofReal
          (hmmTrajectoryDensity P f Δ π y i (eLast.symm (x_i, past))) ∂Measure.pi (fun _ ↦ μX)) =
        ENNReal.ofReal (Zi * dualityMixture h π
          (forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i)
          (forwardParam TMap ΘFlow Δ θ₀ y i) x_i) := by
      filter_upwards [hL_pre] with x_i hLi
      simp_rw [show ∀ past : Fin i → X,
        eLast.symm (x_i, past) = Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) past x_i from
        eLast_symm_eq_snoc x_i]; rw [hLi, hFi_eq x_i]
    rw [lintegral_congr_ae hcongr, ← ofReal_int_nn
        ((integrable_dualityMixture_of_integrable h1 h2 hwFi_nn hwFi_sum _).const_mul Zi)
        (fun x_i ↦ mul_nonneg hZi_pos.le (dualityMixture_nonneg_of_integrable h1 h2 hwFi_nn _ x_i)),
      integral_const_mul, integral_dualityMixture_of_integrable h1 h2 hwFi_nn hwFi_sum hwFi_one,
      mul_one]
  have hint_eq : ∫ xVec : Fin (i + 1) → X,
      hmmTrajectoryDensity P f Δ π y i xVec ∂Measure.pi (fun _ ↦ μX) = Zi := by
    rw [integral_eq_toReal_ofReal (measurable_hmmTrajectoryDensity h1 h2 hΔ y i).aemeasurable
      (hmmTrajectoryDensity_nonneg h1 h2 hΔ y i), hL, ENNReal.toReal_ofReal hZi_pos.le]
  exact ⟨integrable_nn_ne_top (measurable_hmmTrajectoryDensity h1 h2 hΔ y i).aemeasurable
    (hmmTrajectoryDensity_nonneg h1 h2 hΔ y i) (hL ▸ ENNReal.ofReal_ne_top), hint_eq,
    hint_eq ▸ hZi_pos⟩

/-- Total trajectory joint likelihood integral over `Fin (i + 1) → X` under
`IsConjugateDualityFamily`. -/
theorem integral_hmmTrajectoryDensity_eq_prod [SigmaFinite μX] [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) (i : ℕ)
    (hmarg : ∀ k ≤ i, 0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) :
    Integrable (hmmTrajectoryDensity P f Δ π y i) (Measure.pi (fun _ ↦ μX)) ∧
    (∫ xVec : Fin (i + 1) → X, hmmTrajectoryDensity P f Δ π y i xVec ∂Measure.pi (fun _ ↦ μX) =
      ∏ k ∈ Finset.range (i + 1),
        marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) ∧
    0 < ∫ xVec : Fin (i + 1) → X,
      hmmTrajectoryDensity P f Δ π y i xVec ∂Measure.pi (fun _ ↦ μX) :=
  integral_hmmTrajectoryDensity_eq_prod_of_integrable h1 (h2.toIntegrable h1) h3 hΔ hθ₀ y i hmarg

/-- Bayes trajectory-marginal representation of the filtering density `hmmFilterDensity` under
`IsIntegrableConjugateDualityFamily`. -/
theorem hmmFilterDensity_eq_trajectoryMarginal_of_integrable [SigmaFinite μX] [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) (i : ℕ)
    (hmarg : ∀ k ≤ i, 0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k))
    (x_i : X) :
    hmmFilterDensity μX P f Δ π y i x_i =
      (∫ past : Fin i → X,
        hmmTrajectoryDensity P f Δ π y i (Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) past x_i)
          ∂Measure.pi (fun _ ↦ μX)) /
      ∫ xVec : Fin (i + 1) → X,
        hmmTrajectoryDensity P f Δ π y i xVec ∂Measure.pi (fun _ ↦ μX) := by
  obtain ⟨_, htot_eq, htot_pos⟩ :=
    integral_hmmTrajectoryDensity_eq_prod_of_integrable h1 h2 h3 hΔ hθ₀ y i hmarg
  rw [integral_hmmTrajectoryDensity_prefix_of_integrable h1 h2 h3 hΔ hθ₀ y i hmarg x_i,
    ← htot_eq, mul_div_cancel_left₀ _ htot_pos.ne']

/-- Bayes trajectory-marginal representation of `hmmFilterDensity`. -/
theorem hmmFilterDensity_eq_trajectoryMarginal [SigmaFinite μX] [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) (i : ℕ)
    (hmarg : ∀ k ≤ i, 0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k))
    (x_i : X) :
    hmmFilterDensity μX P f Δ π y i x_i =
      (∫ past : Fin i → X,
        hmmTrajectoryDensity P f Δ π y i (Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) past x_i)
          ∂Measure.pi (fun _ ↦ μX)) /
      ∫ xVec : Fin (i + 1) → X,
        hmmTrajectoryDensity P f Δ π y i xVec ∂Measure.pi (fun _ ↦ μX) :=
  hmmFilterDensity_eq_trajectoryMarginal_of_integrable
    h1 (h2.toIntegrable h1) h3 hΔ hθ₀ y i hmarg x_i

private def futureLikelihood (P : ℝ → X → X → ℝ) (f : X → Y → ℝ) (Δ : ℝ) (y : ℕ → Y)
    (i : ℕ) : (k : ℕ) → X → (Fin k → X) → ℝ
  | 0, _, _ => 1
  | k + 1, x, fut => (P Δ x (fut 0) * f (fut 0) (y (i + 1))) *
      futureLikelihood P f Δ y (i + 1) k (fut 0) (Fin.tail fut)

omit [MeasurableSpace X] in
private lemma futureLikelihood_eq_prod (P : ℝ → X → X → ℝ) (f : X → Y → ℝ) (Δ : ℝ)
    (y : ℕ → Y) : ∀ (i k : ℕ) (x : X) (fut : Fin k → X),
    futureLikelihood P f Δ y i k x fut =
      ∏ b : Fin k, (P Δ (Fin.cons (α := fun _ ↦ X) x fut b.castSucc) (fut b) *
        f (fut b) (y (i + ((b : ℕ) + 1))))
  | _, 0, _, _ => by simp [futureLikelihood]
  | i, k + 1, x, fut => by
    rw [futureLikelihood, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_zero, Fin.val_zero,
      zero_add, futureLikelihood_eq_prod P f Δ y (i + 1) k (fut 0) (Fin.tail fut)]
    congr 1; refine Finset.prod_congr rfl fun b _ ↦ ?_
    have hcons : Fin.cons (α := fun _ ↦ X) x fut b.succ.castSucc =
        Fin.cons (α := fun _ ↦ X) (fut 0) (Fin.tail fut) b.castSucc := by
      rw [← Fin.succ_castSucc, Fin.cons_succ]
      rcases b with ⟨_ | j, hj⟩
      · rfl
      · change fut ⟨j + 1, Nat.succ_lt_succ (by omega)⟩ =
          Fin.cons (α := fun _ ↦ X) (fut 0) (Fin.tail fut) (⟨j, by omega⟩ : Fin k).succ
        rw [Fin.cons_succ]; rfl
    rw [hcons, Fin.tail_def, show i + ((b.succ : ℕ) + 1) = (i + 1) + ((b : ℕ) + 1) by
      simp [Fin.val_succ]; omega]

private lemma measurable_futureLikelihood (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → Y) :
    ∀ (i k : ℕ), Measurable (Function.uncurry (futureLikelihood P f Δ y i k))
  | _, 0 => measurable_const
  | i, k + 1 =>
    let hm0 : Measurable (fun p : X × (Fin (k + 1) → X) ↦ p.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    (((h1.measurable_trans Δ hΔ).comp (measurable_fst.prodMk hm0)).mul
      ((h2.measurable_f (y (i + 1))).comp hm0)).mul
      ((measurable_futureLikelihood h1 h2 hΔ y (i + 1) k).comp (hm0.prodMk
        (measurable_pi_iff.mpr fun b ↦ (measurable_pi_apply b.succ).comp measurable_snd)))

private lemma futureLikelihood_nonneg (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → Y) :
    ∀ (i k : ℕ) (x : X) (fut : Fin k → X), 0 ≤ futureLikelihood P f Δ y i k x fut
  | _, 0, _, _ => zero_le_one
  | i, k + 1, x, fut => by
    classical
    exact mul_nonneg (if h0 : fut 0 ∈ dom then
        mul_nonneg (h1.nonneg_trans Δ hΔ x (fut 0)) (h2.nonneg_f (fut 0) h0 (y (i + 1))) else by
        rw [h1.trans_eq_zero_of_notMem Δ hΔ x (fut 0) h0, zero_mul])
      (futureLikelihood_nonneg h1 h2 hΔ y (i + 1) k (fut 0) (Fin.tail fut))

private lemma lintegral_futureLikelihood_eq_costToGoLI [SigmaFinite μX]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → Y) :
    let μS := μX.restrict {z | 0 < π z}
    ∀ (k i : ℕ) {x : X}, x ∈ {z | 0 < π z} →
      ∫⁻ fut : Fin k → X, ENNReal.ofReal (futureLikelihood P f Δ y i k x fut)
        ∂Measure.pi (fun _ ↦ μX) = costToGoLI μS P f Δ y k i x
  | 0, i, x, _ => by simp [futureLikelihood]
  | k + 1, i, x, hx => by
    set μS := μX.restrict {z | 0 < π z}
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ X) 0
    rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μX) 0).symm
      e0).lintegral_comp_emb e0.symm.measurableEmbedding]
    change ∫⁻ p : X × (Fin k → X), ENNReal.ofReal
      (futureLikelihood P f Δ y i (k + 1) x (e0.symm p)) ∂μX.prod (Measure.pi fun _ ↦ μX) = _
    have hmp_m : AEMeasurable (fun p : X × (Fin k → X) ↦
        ENNReal.ofReal (futureLikelihood P f Δ y i (k + 1) x (e0.symm p)))
        (μX.prod (Measure.pi fun _ ↦ μX)) :=
      (((measurable_futureLikelihood h1 h2 hΔ y i (k + 1)).comp
        (measurable_const.prodMk e0.symm.measurable)).ennreal_ofReal).aemeasurable
    rw [lintegral_prod _ hmp_m, costToGoLI_succ, ← lintegral_indicator
        (measurableSet_lt measurable_const h1.measurable_pi)]
    have heq_ind : (fun x' ↦ ENNReal.ofReal (P Δ x x' * f x' (y (i + 1))) *
          costToGoLI μS P f Δ y k (i + 1) x') =
        {z | 0 < π z}.indicator (fun x' ↦ ENNReal.ofReal (P Δ x x' * f x' (y (i + 1))) *
          costToGoLI μS P f Δ y k (i + 1) x') := by
      ext x'; by_cases hx' : x' ∈ {z | 0 < π z}
      · rw [Set.indicator_of_mem hx']
      · rw [Set.indicator_of_notMem hx', trans_zero_pos_npos h1 hΔ hx hx', zero_mul,
          ENNReal.ofReal_zero, zero_mul]
    rw [← lintegral_congr (fun x' ↦ congrFun heq_ind x')]
    refine lintegral_congr fun x' ↦ ?_
    have hsymm : ∀ tail : Fin k → X, e0.symm (x', tail) = Fin.cons x' tail := fun tail ↦ by
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
      exact Fin.insertNth_zero (α := fun _ : Fin (k + 1) ↦ X) x' tail
    if hx' : x' ∈ {z | 0 < π z} then
      have hfut_m : Measurable fun tail : Fin k → X ↦
          ENNReal.ofReal (futureLikelihood P f Δ y (i + 1) k x' tail) :=
        ((measurable_futureLikelihood h1 h2 hΔ y (i + 1) k).comp
          (measurable_const.prodMk measurable_id)).ennreal_ofReal
      rw [lintegral_congr fun tail ↦ by rw [hsymm tail, futureLikelihood, Fin.cons_zero,
            Fin.tail_cons, ENNReal.ofReal_mul (mul_nonneg (h1.nonneg_trans Δ hΔ x x')
              (h2.nonneg_f x' (mem_dom_pos h1 hx') (y (i + 1))))],
        lintegral_const_mul _ hfut_m,
        lintegral_futureLikelihood_eq_costToGoLI h1 h2 hΔ y k (i + 1) hx']
    else rw [lintegral_congr fun tail ↦ by
        rw [hsymm tail, futureLikelihood, Fin.cons_zero, trans_zero_pos_npos h1 hΔ hx hx', zero_mul,
          zero_mul, ENNReal.ofReal_zero],
      lintegral_zero, trans_zero_pos_npos h1 hΔ hx hx', zero_mul, ENNReal.ofReal_zero, zero_mul]

private lemma hmmTrajectoryDensity_insertNth_split (P : ℝ → X → X → ℝ) (f : X → Y → ℝ)
    (Δ : ℝ) (ν₀ : X → ℝ) (y : ℕ → Y) (i k : ℕ) (x_i : X) (past : Fin i → X) (fut : Fin k → X) :
    let eSplit := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin i ⊕ Fin k ↦ X)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (i + k) ↦ X) finSumFinEquiv)
    let idx : Fin (i + k + 1) := ⟨i, Nat.lt_succ_of_le (Nat.le_add_right i k)⟩
    hmmTrajectoryDensity P f Δ ν₀ y (i + k)
      (idx.insertNth (α := fun _ : Fin (i + k + 1) ↦ X) x_i (eSplit (past, fut))) =
      hmmTrajectoryDensity P f Δ ν₀ y i (Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) past x_i) *
        futureLikelihood P f Δ y i k x_i fut := by
  intro eSplit idx
  let r : Fin (i + k) → X := eSplit (past, fut)
  let xVec : Fin (i + k + 1) → X := idx.insertNth (α := fun _ : Fin (i + k + 1) ↦ X) x_i r
  have hr_left : ∀ a : Fin i, r (Fin.castAdd k a) = past a := fun a ↦ by
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin (i + k) ↦ X) finSumFinEquiv)
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin i ⊕ Fin k ↦ X)).symm (past, fut))
      (Fin.castAdd k a) = past a
    rw [← finSumFinEquiv_apply_left a, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
      Equiv.sumPiEquivProdPi_symm_apply]
  have hr_right : ∀ b : Fin k, r (Fin.natAdd i b) = fut b := fun b ↦ by
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin (i + k) ↦ X) finSumFinEquiv)
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin i ⊕ Fin k ↦ X)).symm (past, fut))
      (Fin.natAdd i b) = fut b
    rw [← finSumFinEquiv_apply_right b, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
      Equiv.sumPiEquivProdPi_symm_apply]
  have hx_pre : ∀ m : Fin (i + 1), xVec ⟨m, by omega⟩ =
      Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) past x_i m := Fin.lastCases (by
        have hm : (⟨(Fin.last i : Fin (i + 1)), by omega⟩ : Fin (i + k + 1)) = idx := by
          ext; simp [idx]
        rw [hm, snoc_last_const past x_i]
        exact Fin.insertNth_apply_same (α := fun _ : Fin (i + k + 1) ↦ X) idx x_i r)
      (fun a ↦ by
        have hm : (⟨(a.castSucc : Fin (i + 1)), by omega⟩ : Fin (i + k + 1)) =
            idx.succAbove (Fin.castAdd k a) := by
          rw [Fin.succAbove_of_castSucc_lt idx (Fin.castAdd k a) (by simp [Fin.lt_def, idx])]
          ext; simp
        rw [hm, snoc_castSucc_const past x_i a]
        exact (Fin.insertNth_apply_succAbove (α := fun _ : Fin (i + k + 1) ↦ X)
          idx x_i r (Fin.castAdd k a)).trans (hr_left a))
  have hx_fut : ∀ b : Fin k, xVec (Fin.natAdd i b).succ = fut b := fun b ↦ by
    rw [← Fin.succAbove_of_le_castSucc idx (Fin.natAdd i b) (by simp [Fin.le_def, idx])]
    exact (Fin.insertNth_apply_succAbove (α := fun _ : Fin (i + k + 1) ↦ X)
      idx x_i r (Fin.natAdd i b)).trans (hr_right b)
  change hmmTrajectoryDensity P f Δ ν₀ y (i + k) xVec = _
  rw [hmmTrajectoryDensity_apply, hmmTrajectoryDensity_apply, futureLikelihood_eq_prod,
    Fin.prod_univ_add]
  have h1prod : (∏ a : Fin i, P Δ (xVec (Fin.castAdd k a).castSucc) (xVec (Fin.castAdd k a).succ)
        * f (xVec (Fin.castAdd k a).succ) (y (↑(Fin.castAdd k a) + 1))) =
      ∏ a : Fin i, P Δ (Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) past x_i a.castSucc)
          (Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) past x_i a.succ) *
        f (Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) past x_i a.succ) (y ((a : ℕ) + 1)) :=
    Finset.prod_congr rfl fun a _ ↦ by
      rw [show (Fin.castAdd k a).castSucc = (⟨a.castSucc, by omega⟩ : Fin (i + k + 1)) by
          ext; simp,
        show (Fin.castAdd k a).succ = (⟨a.succ, by omega⟩ : Fin (i + k + 1)) by ext; simp,
        hx_pre a.castSucc, hx_pre a.succ, Fin.val_castAdd]
  have h2prod : (∏ b : Fin k, P Δ (xVec (Fin.natAdd i b).castSucc) (xVec (Fin.natAdd i b).succ) *
        f (xVec (Fin.natAdd i b).succ) (y (↑(Fin.natAdd i b) + 1))) =
      ∏ b : Fin k, P Δ (Fin.cons (α := fun _ ↦ X) x_i fut b.castSucc) (fut b) *
        f (fut b) (y (i + ((b : ℕ) + 1))) :=
    Finset.prod_congr rfl fun b _ ↦ by
      have hprev :
          xVec (Fin.natAdd i b).castSucc = Fin.cons (α := fun _ ↦ X) x_i fut b.castSucc := by
        rcases b with ⟨_ | j, hj⟩
        · rw [show (Fin.natAdd i ⟨0, hj⟩).castSucc = idx by ext; simp [idx], Fin.castSucc]
          change xVec idx = Fin.cons (α := fun _ ↦ X) x_i fut 0
          rw [Fin.cons_zero]
          exact Fin.insertNth_apply_same (α := fun _ : Fin (i + k + 1) ↦ X) idx x_i r
        · have hj' : j < k := Nat.lt_of_succ_lt hj
          rw [show (Fin.natAdd i ⟨j + 1, hj⟩).castSucc =
              (Fin.natAdd i ⟨j, hj'⟩).succ by ext; simp; omega,
            hx_fut ⟨j, hj'⟩,
            show (⟨j + 1, hj⟩ : Fin k).castSucc = (⟨j, hj'⟩ : Fin k).succ by ext; rfl,
            Fin.cons_succ]
      rw [hprev, hx_fut b, show (Fin.natAdd i b : ℕ) + 1 = i + ((b : ℕ) + 1) by simp; omega]
  rw [show xVec 0 = Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) past x_i 0 by simpa using hx_pre 0,
    h1prod, h2prod]; ring

/-- Intermediate-time trajectory marginalization: for `i ≤ n`, integrating `hmmTrajectoryDensity`
over all `n` coordinates other than time `i` wrt `Measure.pi` yields
$(\prod_{k=0}^i \mu_{\nu_{k|0:k-1}}(y_k)) \nu_{i|0:i}(x_i) p(y_{i+1:n} \mid x_i)$ under
`IsIntegrableConjugateDualityFamily`. -/
theorem integral_hmmTrajectoryDensity_otherCoords_of_integrable [SigmaFinite μX] [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) {n i : ℕ} (hi : i ≤ n)
    (hmarg : ∀ k ≤ n, 0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k))
    (x_i : X) :
    ∫ rest : Fin n → X,
      hmmTrajectoryDensity P f Δ π y n
        ((⟨i, Nat.lt_succ_of_le hi⟩ : Fin (n + 1)).insertNth
          (α := fun _ : Fin (n + 1) ↦ X) x_i rest) ∂Measure.pi (fun _ ↦ μX) =
      (∏ k ∈ Finset.range (i + 1),
        marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) *
        hmmFilterDensity μX P f Δ π y i x_i * costToGo μX P f Δ y n i x_i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  let eSplit := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin i ⊕ Fin k ↦ X)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (i + k) ↦ X) finSumFinEquiv)
  have hmp : MeasurePreserving eSplit
      ((Measure.pi fun _ : Fin i ↦ μX).prod (Measure.pi fun _ : Fin k ↦ μX))
      (Measure.pi fun _ : Fin (i + k) ↦ μX) :=
    (measurePreserving_piCongrLeft (fun _ : Fin (i + k) ↦ μX) finSumFinEquiv).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin i ⊕ Fin k ↦ μX))
  rw [← hmp.integral_comp', show (fun x ↦ hmmTrajectoryDensity P f Δ π y (i + k)
      ((⟨i, Nat.lt_succ_of_le (Nat.le_add_right i k)⟩ : Fin (i + k + 1)).insertNth
        (α := fun _ : Fin (i + k + 1) ↦ X) x_i (eSplit x))) =
      fun p : (Fin i → X) × (Fin k → X) ↦
        hmmTrajectoryDensity P f Δ π y i (Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) p.1 x_i) *
          futureLikelihood P f Δ y i k x_i p.2 from
      funext fun p ↦ hmmTrajectoryDensity_insertNth_split P f Δ π y i k x_i p.1 p.2,
    integral_prod_mul (fun past : Fin i → X ↦
        hmmTrajectoryDensity P f Δ π y i (Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) past x_i))
      (fun fut : Fin k → X ↦ futureLikelihood P f Δ y i k x_i fut),
    integral_hmmTrajectoryDensity_prefix_of_integrable h1 h2 h3 hΔ hθ₀ y i
      (fun m hm ↦ hmarg m (hm.trans (Nat.le_add_right i k))) x_i]
  obtain ⟨_, _, _, _, _, _, _, hFi_eq⟩ := hmmFilterDensity_eq_dualityMixture_of_integrable
    h1 h2 h3 hΔ hθ₀ y i fun m hm ↦ hmarg m (hm.trans (Nat.le_add_right i k))
  if hx_i : x_i ∈ {z | 0 < π z} then
    congr 1; obtain ⟨_, heq_L⟩ := costToGoAux_eq_toReal_LI h1 h2 hΔ hθ₀ y k i
    rw [costToGo_def, Nat.add_sub_cancel_left i k, heq_L x_i hx_i,
      ← lintegral_futureLikelihood_eq_costToGoLI h1 h2 hΔ y k i hx_i,
      ← integral_eq_toReal_ofReal (g := fun fut : Fin k → X ↦ futureLikelihood P f Δ y i k x_i fut)
        (((measurable_futureLikelihood h1 h2 hΔ y i k).comp
          (measurable_const.prodMk measurable_id)).aemeasurable)
        (futureLikelihood_nonneg h1 h2 hΔ y i k x_i)]
  else rw [hFi_eq x_i, dualityMixture_eq_zero_of_pi_eq_zero h _ _ (pi_zero_npos h1 hx_i),
    mul_zero, zero_mul, zero_mul]

/-- Intermediate-time trajectory marginalization under `IsConjugateDualityFamily`. -/
theorem integral_hmmTrajectoryDensity_otherCoords [SigmaFinite μX] [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) {n i : ℕ} (hi : i ≤ n)
    (hmarg : ∀ k ≤ n, 0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k))
    (x_i : X) :
    ∫ rest : Fin n → X,
      hmmTrajectoryDensity P f Δ π y n
        ((⟨i, Nat.lt_succ_of_le hi⟩ : Fin (n + 1)).insertNth
          (α := fun _ : Fin (n + 1) ↦ X) x_i rest) ∂Measure.pi (fun _ ↦ μX) =
      (∏ k ∈ Finset.range (i + 1),
        marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) *
        hmmFilterDensity μX P f Δ π y i x_i * costToGo μX P f Δ y n i x_i :=
  integral_hmmTrajectoryDensity_otherCoords_of_integrable h1 (h2.toIntegrable h1) h3 hΔ hθ₀ y hi
    hmarg x_i

/-- Bayes trajectory-marginal representation of the marginal smoothing density `hmmSmoothDensity`
under `IsIntegrableConjugateDualityFamily`. -/
theorem hmmSmoothDensity_eq_trajectoryMarginal_of_integrable [SigmaFinite μX] [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) {n i : ℕ} (hi : i ≤ n)
    (hmarg : ∀ k ≤ n, 0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k))
    (x_i : X) :
    hmmSmoothDensity μX P f Δ π y n i x_i =
      (∫ rest : Fin n → X,
        hmmTrajectoryDensity P f Δ π y n
          ((⟨i, Nat.lt_succ_of_le hi⟩ : Fin (n + 1)).insertNth
            (α := fun _ : Fin (n + 1) ↦ X) x_i rest) ∂Measure.pi (fun _ ↦ μX)) /
      ∫ xVec : Fin (n + 1) → X,
        hmmTrajectoryDensity P f Δ π y n xVec ∂Measure.pi (fun _ ↦ μX) := by
  obtain ⟨_, htot_eq, _⟩ :=
    integral_hmmTrajectoryDensity_eq_prod_of_integrable h1 h2 h3 hΔ hθ₀ y n hmarg
  obtain ⟨_, hden_eq, _⟩ :=
    integral_costToGo_mul_hmmFilterDensity_of_integrable h1 h2 h3 hΔ hθ₀ y hi hmarg
  have hZi_pos : 0 < ∏ k ∈ Finset.range (i + 1),
      marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k) :=
    Finset.prod_pos fun k hk ↦ hmarg k (by rw [Finset.mem_range] at hk; omega)
  have hsplit_prod : (∏ k ∈ Finset.range (n + 1),
      marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) =
      (∏ k ∈ Finset.range (i + 1),
        marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) *
      (∏ k ∈ Finset.Ico (i + 1) (n + 1),
        marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.prod_Ico_consecutive _ (Nat.zero_le (i + 1)) (Nat.succ_le_succ hi)).symm
  rw [hmmSmoothDensity_apply, hden_eq,
    integral_hmmTrajectoryDensity_otherCoords_of_integrable h1 h2 h3 hΔ hθ₀ y hi hmarg x_i,
    htot_eq, hsplit_prod, mul_right_comm, mul_assoc _ (costToGo μX P f Δ y n i x_i),
    mul_div_mul_left _ _ hZi_pos.ne']

/-- Bayes trajectory-marginal representation of `hmmSmoothDensity`. -/
theorem hmmSmoothDensity_eq_trajectoryMarginal [SigmaFinite μX] [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) {n i : ℕ} (hi : i ≤ n)
    (hmarg : ∀ k ≤ n, 0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k))
    (x_i : X) :
    hmmSmoothDensity μX P f Δ π y n i x_i =
      (∫ rest : Fin n → X,
        hmmTrajectoryDensity P f Δ π y n
          ((⟨i, Nat.lt_succ_of_le hi⟩ : Fin (n + 1)).insertNth
            (α := fun _ : Fin (n + 1) ↦ X) x_i rest) ∂Measure.pi (fun _ ↦ μX)) /
      ∫ xVec : Fin (n + 1) → X,
        hmmTrajectoryDensity P f Δ π y n xVec ∂Measure.pi (fun _ ↦ μX) :=
  hmmSmoothDensity_eq_trajectoryMarginal_of_integrable
    h1 (h2.toIntegrable h1) h3 hΔ hθ₀ y hi hmarg x_i

end TrajectoryMarginalization

/-! ### Joint countable-mixture smoothing representation -/

section DiscreteDualSmoothing

variable {X Y M Θ : Type*} [MeasurableSpace X]
  {μX : Measure X} {dom : Set X} {π : X → ℝ} {P : ℝ → X → X → ℝ}
  {f : X → Y → ℝ} {h : X → M → Θ → ℝ} {origin : M} {tMap : Y → M → M} {TMap : Y → Θ → Θ}
  {ΘFlow : ℝ → Θ → Θ} {pDual : ℝ → Θ → M → M → ℝ}
  {d : M → M → M} {e : Θ → Θ → Θ} {C : M → M → Θ → Θ → ℝ}

/-- Joint countable-mixture representation of the marginal smoothing density `hmmSmoothDensity`
over `M × M` for `i < n` under `IsIntegrableConjugateDualityFamily`. -/
theorem prop_smoothing_of_integrable [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    (h4 : IsDualityProductStable dom h d e C)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) {n i : ℕ} (hi : i < n)
    (hmarg : ∀ k ≤ n, 0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) :
    let wSmooth := smoothingWeights μX f h π origin tMap TMap ΘFlow pDual C Δ θ₀ y n i
    (∀ p : M × M, 0 ≤ wSmooth p) ∧ Summable wSmooth ∧ (∑' p : M × M, wSmooth p = 1) ∧
    ∀ x : X, hmmSmoothDensity μX P f Δ π y n i x =
      ∑' p : M × M, wSmooth p * dualityFamilyDensity h π x (d p.1 p.2)
        (e (backwardPredParam TMap ΘFlow Δ θ₀ y n i) (forwardParam TMap ΘFlow Δ θ₀ y i)) := by
  dsimp only
  let wB := backwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y n (i + 1)
  let wF := forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i
  let θB := backwardPredParam TMap ΘFlow Δ θ₀ y n i
  let θF := forwardParam TMap ΘFlow Δ θ₀ y i
  let raw := smoothingRawWeights μX f h π origin tMap TMap ΘFlow pDual C Δ θ₀ y n i
  let G := fun z ↦ costToGo μX P f Δ y n i z * hmmFilterDensity μX P f Δ π y i z
  obtain ⟨hwB_nn, hwB_sum, hB_mix⟩ :=
    costToGo_mul_pi_eq_dualityMixture_of_integrable h1 h2 h3 hΔ hθ₀ y hi.le
  obtain ⟨_, _, _, _, hwF_nn, hwF_sum, _, hF_mix⟩ :=
    hmmFilterDensity_eq_dualityMixture_of_integrable h1 h2 h3 hΔ hθ₀ y i fun k hk ↦
      hmarg k (hk.trans hi.le)
  obtain ⟨hint_den, _, hden_pos⟩ :=
    integral_costToGo_mul_hmmFilterDensity_of_integrable h1 h2 h3 hΔ hθ₀ y hi.le hmarg
  have hraw_nn : ∀ p : M × M, 0 ≤ raw p := fun p ↦ by
    dsimp only [raw]; rw [smoothingRawWeights_apply]
    exact mul_nonneg (mul_nonneg (hwB_nn p.1) (hwF_nn p.2)) (h4.nonneg_C p.1 p.2 θB θF)
  have hd_nn : ∀ m θ x, 0 ≤ dualityFamilyDensity h π x m θ :=
    fun m θ x ↦ dualityFamilyDensity_nonneg_of_integrable h1 h2 x m θ
  have hENN_prod : ∀ x : X, 0 < π x →
      (∑' p : M × M, ENNReal.ofReal (raw p * dualityFamilyDensity h π x (d p.1 p.2) (e θB θF))) =
        (∑' m, ENNReal.ofReal (wB m * dualityFamilyDensity h π x m θB)) *
          (∑' m', ENNReal.ofReal (wF m' * dualityFamilyDensity h π x m' θF)) *
          ENNReal.ofReal (π x)⁻¹ := fun x hx_pos ↦ by
    rw [tsum_prod' (f := fun p : M × M ↦
        ENNReal.ofReal (raw p * dualityFamilyDensity h π x (d p.1 p.2) (e θB θF)))]
    simp_rw [show ∀ m m' : M,
        ENNReal.ofReal (raw (m, m') * dualityFamilyDensity h π x (d m m') (e θB θF)) =
        (ENNReal.ofReal (wB m * dualityFamilyDensity h π x m θB) *
          ENNReal.ofReal (wF m' * dualityFamilyDensity h π x m' θF)) *
          ENNReal.ofReal (π x)⁻¹ from fun m m' ↦ by
      rw [← ENNReal.ofReal_mul (mul_nonneg (hwB_nn m) (hd_nn m θB x)),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hwB_nn m) (hd_nn m θB x))
          (mul_nonneg (hwF_nn m') (hd_nn m' θF x)))]
      congr 1; have hprod := h4.prod_eq x (mem_dom_pos h1 hx_pos) m m' θB θF
      simp only [raw, smoothingRawWeights_apply, dualityFamilyDensity_apply]
      calc wB m * wF m' * C m m' θB θF * (h x (d m m') (e θB θF) * π x)
          = wB m * wF m' * (C m m' θB θF * h x (d m m') (e θB θF)) *
            (π x * (π x * (π x)⁻¹)) := by rw [mul_inv_cancel₀ hx_pos.ne', mul_one]; ring
        _ = _ := by rw [← hprod]; ring]
    simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  have hG_nn : ∀ z, 0 ≤ G z := fun z ↦ by
    dsimp only [G]; rw [hF_mix z]
    exact mul_nonneg (costToGo_nonneg_of_integrable h1 h2 hΔ y n i z)
      (dualityMixture_nonneg_of_integrable h1 h2 hwF_nn θF z)
  have hL_congr : (∫⁻ z, ENNReal.ofReal (G z) ∂μX) = ∫⁻ z, ∑' p : M × M,
      ENNReal.ofReal (raw p * dualityFamilyDensity h π z (d p.1 p.2) (e θB θF)) ∂μX := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_summable_dualityMixture_of_integrable h1 h2 hwB_nn hwB_sum θB,
      ae_summable_dualityMixture_of_integrable h1 h2 hwF_nn hwF_sum θF] with z hzB hzF
    if hz_pos : 0 < π z then
      rw [hENN_prod z hz_pos,
        ← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (hwB_nn m) (hd_nn m θB z)) hzB,
        ← ENNReal.ofReal_tsum_of_nonneg (fun m' ↦ mul_nonneg (hwF_nn m') (hd_nn m' θF z)) hzF,
        ← ENNReal.ofReal_mul (tsum_nonneg fun m ↦ mul_nonneg (hwB_nn m) (hd_nn m θB z)),
        ← ENNReal.ofReal_mul (mul_nonneg
          (tsum_nonneg fun m ↦ mul_nonneg (hwB_nn m) (hd_nn m θB z))
          (tsum_nonneg fun m' ↦ mul_nonneg (hwF_nn m') (hd_nn m' θF z)))]
      congr 1; dsimp only [G]; rw [← dualityMixture_apply, ← dualityMixture_apply, ← hB_mix z,
        ← hF_mix z, mul_right_comm _ (π z), mul_inv_cancel_right₀ hz_pos.ne']
    else
      have hpi0 := pi_zero_npos h1 hz_pos
      dsimp only [G]; rw [hF_mix z, dualityMixture_eq_zero_of_pi_eq_zero h wF θF hpi0, mul_zero]
      simp [dualityFamilyDensity_apply, hpi0]
  have htsum_raw_L : (∑' p : M × M, ENNReal.ofReal (raw p)) = ENNReal.ofReal (∫ z, G z ∂μX) := by
    rw [ofReal_int_nn hint_den hG_nn, hL_congr, lintegral_tsum fun p ↦ by
      simp_rw [dualityFamilyDensity_apply]
      exact (((h2.measurable_h (d p.1 p.2) (e θB θF)).mul h1.measurable_pi).const_mul
        (raw p)).ennreal_ofReal.aemeasurable]
    refine (tsum_congr fun p ↦ ?_).symm
    have hint_p : Integrable (fun z ↦ raw p * dualityFamilyDensity h π z (d p.1 p.2) (e θB θF))
        μX := by simp_rw [dualityFamilyDensity_apply]; exact (h2.integrable_g _ _).const_mul _
    rw [← ofReal_int_nn hint_p (fun z ↦ mul_nonneg (hraw_nn p) (hd_nn (d p.1 p.2) (e θB θF) z)),
      integral_const_mul]
    simp_rw [dualityFamilyDensity_apply]; rw [h2.integral_g (d p.1 p.2) (e θB θF), mul_one]
  have hraw_tot : ∑' p : M × M, raw p = ∫ z, G z ∂μX := by
    rw [tsum_eq_toReal_ofReal hraw_nn, htsum_raw_L, ENNReal.toReal_ofReal hden_pos.le]
  have hpoint_unnorm : ∀ x : X, G x =
      ∑' p : M × M, raw p * dualityFamilyDensity h π x (d p.1 p.2) (e θB θF) := fun x ↦ by
    if hx_pos : 0 < π x then
      rw [tsum_eq_toReal_ofReal (fun p ↦ mul_nonneg (hraw_nn p)
          (hd_nn (d p.1 p.2) (e θB θF) x)), hENN_prod x hx_pos,
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ← tsum_eq_toReal_ofReal (fun m ↦ mul_nonneg (hwB_nn m) (hd_nn m θB x)),
        ← tsum_eq_toReal_ofReal (fun m' ↦ mul_nonneg (hwF_nn m') (hd_nn m' θF x)),
        ENNReal.toReal_ofReal (inv_nonneg.mpr hx_pos.le)]
      dsimp only [G]; rw [← dualityMixture_apply, ← dualityMixture_apply, ← hB_mix x, ← hF_mix x,
        mul_right_comm _ (π x), mul_inv_cancel_right₀ hx_pos.ne']
    else
      have hpi0 := pi_zero_npos h1 hx_pos
      dsimp only [G]; rw [hF_mix x, dualityMixture_eq_zero_of_pi_eq_zero h wF θF hpi0, mul_zero]
      simp [dualityFamilyDensity_apply, hpi0]
  refine ⟨fun p ↦ by
      rw [smoothingWeights_apply]; exact div_nonneg (hraw_nn p) (tsum_nonneg hraw_nn),
    by
      rw [smoothingWeights_def]
      exact (summable_tsum_ofReal hraw_nn (htsum_raw_L ▸ ENNReal.ofReal_ne_top)).div_const _,
    by simp_rw [smoothingWeights_apply, tsum_div_const]; rw [hraw_tot, div_self hden_pos.ne'],
    fun x ↦ ?_⟩
  rw [hmmSmoothDensity_apply]; change G x / ∫ z, G z ∂μX = _
  rw [hpoint_unnorm x, ← hraw_tot, ← tsum_div_const]
  exact tsum_congr fun p ↦ by rw [smoothingWeights_apply, div_mul_eq_mul_div]

/-- Joint countable-mixture representation of the marginal smoothing density `hmmSmoothDensity`
over `M × M` for `i < n` under reversibility, conjugacy, discrete duality, and product
stability. -/
theorem prop_smoothing [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    (h4 : IsDualityProductStable dom h d e C)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) {n i : ℕ} (hi : i < n)
    (hmarg : ∀ k ≤ n, 0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) :
    let wSmooth := smoothingWeights μX f h π origin tMap TMap ΘFlow pDual C Δ θ₀ y n i
    (∀ p : M × M, 0 ≤ wSmooth p) ∧ Summable wSmooth ∧ (∑' p : M × M, wSmooth p = 1) ∧
    ∀ x : X, hmmSmoothDensity μX P f Δ π y n i x =
      ∑' p : M × M, wSmooth p * dualityFamilyDensity h π x (d p.1 p.2)
        (e (backwardPredParam TMap ΘFlow Δ θ₀ y n i) (forwardParam TMap ΘFlow Δ θ₀ y i)) :=
  prop_smoothing_of_integrable h1 (h2.toIntegrable h1) h3 h4 hΔ hθ₀ y hi hmarg

end DiscreteDualSmoothing

end Papers.arxiv_2310_00599

end
