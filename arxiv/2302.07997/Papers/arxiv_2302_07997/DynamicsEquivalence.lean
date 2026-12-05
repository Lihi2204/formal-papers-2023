module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, Victor Alberto
   Zavala-Perez, "Analysis of linearized Weyl gravity via the Hamilton-Jacobi method",
   arXiv:2302.07997 (v1), https://arxiv.org/abs/2302.07997. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_07997/README.md.
-/

public import Papers.arxiv_2302_07997.HamiltonJacobiEquations
public import Papers.arxiv_2302_07997.GaugeInvariance
public import Papers.arxiv_2302_07997.TimeSlice

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import all Papers.arxiv_2302_07997.FrobeniusInvolution

/-!
# 3+1 Hamilton-Jacobi Dynamics and 4D Linearized Bach Equations

Equivalence between the 3+1 Hamilton-Jacobi evolution and constraint system (`eq41`–`eq56`,
`eq36`) on constant-time spatial slices (`timeSlice`) and the 4D linearized Bach equations
(`eq61`).

## Main declarations

- `l2Inner4_self_eq_zero_iff`, `sum_l2Inner4_eulerLagrange_eq_bach`,
  `hasDerivAt_linearizedWeylAction_iff_bach`: stationarity of `linearizedWeylAction` (`eq03`)
  iff `linearizedBachTensor = 0` (`eq61`).
- `hasDerivAt_l2Inner3_timeSlice`: differentiation under `l2Inner3 φ (timeSlice s f)`.
- `piKRaw4`, `piK4`, `piH4`, `divDiv_piK4_eq_bach_zero_zero`, `div_piH4_eq_half_bach_zero_succ`,
  `partial0_piH4_add_ricciAdj_eq_neg_half_bach`: 4D momenta and Bach identities.
- `phaseSpaceSlice`, `firstOrderHJ_iff_linearizedBach`, `firstOrderHJ_iff_firstVariation`,
  `pureTimeHJ_iff_linearizedBach_of_traceGauge`, `exists_nontrivial_traceGauge`.

## Source correspondence

`main.tex` (`arXiv:2302.07997v1`), Section 2:
`\label{eq07}`, `\label{eq41}`–`\label{eq56}`, `\label{eq61}`.

## Formalization Notes

None beyond the conventions documented in `Papers.arxiv_2302_07997.HamiltonJacobiEquations`
and `Papers.arxiv_2302_07997.GaugeSymmetry`.
-/

noncomputable section

namespace Papers.arxiv_2302_07997

open MeasureTheory SchwartzMap
open scoped LineDeriv SchwartzMap

public section

/-! ### 1. First Variation and the Linearized Bach Equation (`eq61`) -/

/-- The spacetime `L²` norm vanishes iff the Schwartz function vanishes identically. -/
theorem l2Inner4_self_eq_zero_iff (f : 𝓢(Spacetime, ℝ)) : l2Inner4 f f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [l2Inner4_def] at h
    have hint : Integrable (fun x : Spacetime ↦ f x * f x) (μ := volume) :=
      (schwartzMul f f).integrable.congr (Filter.Eventually.of_forall (schwartzMul_apply f f))
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ mul_self_nonneg (f x)) hint).mp h
    have hpt := ((f.continuous.mul f.continuous).ae_eq_iff_eq volume continuous_zero).mp hae
    ext x; exact mul_self_eq_zero.mp (congrFun hpt x)
  · rintro rfl; simp

/-- Pairing symmetric `dh` with `eulerLagrangeWeylTensor` equals pairing with
`linearizedBachTensor` (`eq61`). -/
theorem sum_l2Inner4_eulerLagrange_eq_bach (h dh : MetricPerturbation) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, l2Inner4 (dh.entry μ ν) (eulerLagrangeWeylTensor h μ ν)) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, l2Inner4 (dh.entry μ ν) (linearizedBachTensor h μ ν) := by
  have hswap :
      (∑ μ : Fin 4, ∑ ν : Fin 4, l2Inner4 (dh.entry μ ν) (eulerLagrangeWeylTensor h ν μ)) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, l2Inner4 (dh.entry μ ν) (eulerLagrangeWeylTensor h μ ν) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ by rw [dh.symm μ ν]
  simp only [linearizedBachTensor_def, l2Inner4_smul_right, l2Inner4_add_right, mul_add,
    Finset.sum_add_distrib, ← Finset.mul_sum, hswap]
  ring

private lemma sum4_kron (μ ν : Fin 4) (F : Fin 4 → Fin 4 → ℝ) :
    (∑ α : Fin 4, ∑ β : Fin 4, (if α = μ ∧ β = ν then (1 : ℝ) else 0) * F α β) = F μ ν := by
  rw [Finset.sum_eq_single μ]
  · rw [Finset.sum_eq_single ν] <;> simp +contextual
  · intro α _ hα; exact Finset.sum_eq_zero fun β _ ↦ by simp [hα]
  · intro hm; simp at hm

/-- **Euler-Lagrange = Linearized Bach (`eq61`)**: `h` is stationary for `linearizedWeylAction`
(`eq03`) under all symmetric variations `dh` iff `linearizedBachTensor h` vanishes. -/
theorem hasDerivAt_linearizedWeylAction_iff_bach (h : MetricPerturbation) :
    (∀ dh : MetricPerturbation,
        HasDerivAt (fun ε : ℝ ↦ linearizedWeylAction (h + ε • dh)) 0 0) ↔
      ∀ μ ν : Fin 4, linearizedBachTensor h μ ν = 0 := by
  constructor
  · intro hstat μ ν
    let dh : MetricPerturbation :=
      { entry := fun α β ↦
          ((if α = μ ∧ β = ν then (1 : ℝ) else 0) +
            (if α = ν ∧ β = μ then 1 else 0)) • linearizedBachTensor h μ ν
        symm := fun α β ↦ by congr 1; simp only [and_comm]; rw [add_comm] }
    have h0 := (hasDerivAt_linearizedWeylAction h dh).unique (hstat dh)
    rw [sum_l2Inner4_eulerLagrange_eq_bach] at h0
    have ha := sum4_kron μ ν
      (fun α β ↦ l2Inner4 (linearizedBachTensor h μ ν) (linearizedBachTensor h α β))
    have hb := sum4_kron ν μ
      (fun α β ↦ l2Inner4 (linearizedBachTensor h μ ν) (linearizedBachTensor h α β))
    rw [linearizedBachTensor_symm h ν μ] at hb
    have hsum : (∑ α : Fin 4, ∑ β : Fin 4,
        l2Inner4 (dh.entry α β) (linearizedBachTensor h α β)) =
        2 * l2Inner4 (linearizedBachTensor h μ ν) (linearizedBachTensor h μ ν) := by
      simp only [dh, add_smul, l2Inner4_add_left, l2Inner4_smul_left, Finset.sum_add_distrib,
        ha, hb]; ring
    rw [hsum] at h0; exact (l2Inner4_self_eq_zero_iff _).mp (by linarith)
  · intro hbach dh
    have hder := hasDerivAt_linearizedWeylAction h dh
    rw [sum_l2Inner4_eulerLagrange_eq_bach] at hder
    simpa [hbach] using hder

/-! ### 2. Differentiation Under the 3D Spatial `L²` Pairing Along `timeSlice` -/

/-- Differentiating `s ↦ l2Inner3 φ (timeSlice s f)` at `t` brings `∂_0` inside `timeSlice`. -/
theorem hasDerivAt_l2Inner3_timeSlice (φ : 𝓢(Space3, ℝ)) (f : 𝓢(Spacetime, ℝ)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ l2Inner3 φ (timeSlice s f))
      (l2Inner3 φ (timeSlice t (partial4 0 f))) t := by
  obtain ⟨C, _, hC⟩ := (partial4 0 f).decay 0 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hC
  have hint (g : 𝓢(Spacetime, ℝ)) (s : ℝ) :
      Integrable (fun x : Space3 ↦ φ x * timeSlice s g x) (μ := volume) :=
    (schwartzMul3 φ (timeSlice s g)).integrable.congr
      (Filter.Eventually.of_forall (schwartzMul3_apply φ (timeSlice s g)))
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s x ↦ φ x * timeSlice s f x) (F' := fun s x ↦ φ x * timeSlice s (partial4 0 f) x)
    (bound := fun x ↦ ‖φ x‖ * C) (x₀ := t) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun s ↦ (hint f s).1) (hint f t) (hint (partial4 0 f) t).1
    (Filter.Eventually.of_forall fun x s _ ↦ by
      rw [norm_mul, timeSlice_apply]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
    (φ.integrable.norm.mul_const C)
    (Filter.Eventually.of_forall fun x s _ ↦ (hasDerivAt_timeSlice f s x).const_mul (φ x))
  simpa [l2Inner3_def] using hmain.2

/-! ### 3. 4D Off-Shell Canonical Momenta (`eq07`, `eq55`–`eq56`) and Bach Identities -/

/-- Un-traceless 4D canonical momentum conjugate to `K_{ij}` (`eq45`):
`∂_0 K_{ij} + (1/2) ∂_i ∂_j h_{00} - \tilde{R}_{ij}(h)`. -/
def piKRaw4 (h : MetricPerturbation) (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ))
    (i j : Fin 3) : 𝓢(Spacetime, ℝ) :=
  partial4 0 (K i j) + (1 / 2 : ℝ) • partial4 i.succ (partial4 j.succ (h.entry 0 0)) -
    spatialRicci h i j

lemma piKRaw4_def (h : MetricPerturbation) (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ)) (i j : Fin 3) :
    piKRaw4 h K i j = partial4 0 (K i j) +
      (1 / 2 : ℝ) • partial4 i.succ (partial4 j.succ (h.entry 0 0)) - spatialRicci h i j := by rfl

@[simp] theorem piKRaw4_apply (h : MetricPerturbation) (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ))
    (i j : Fin 3) (x : Spacetime) :
    piKRaw4 h K i j x = partial4 0 (K i j) x +
      (1 / 2 : ℝ) * partial4 i.succ (partial4 j.succ (h.entry 0 0)) x - spatialRicci h i j x := by
  simp [piKRaw4_def, smul_eq_mul]

/-- Traceless 4D canonical momentum `Π^{ij}` conjugate to `K_{ij}` (`eq07`, `eq19`, `eq45`). -/
def piK4 (h : MetricPerturbation) (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ))
    (i j : Fin 3) : 𝓢(Spacetime, ℝ) :=
  piKRaw4 h K i j - if i = j then (1 / 3 : ℝ) • ∑ m : Fin 3, piKRaw4 h K m m else 0

lemma piK4_def (h : MetricPerturbation) (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ)) (i j : Fin 3) :
    piK4 h K i j =
      piKRaw4 h K i j - if i = j then (1 / 3 : ℝ) • ∑ m : Fin 3, piKRaw4 h K m m else 0 := by rfl

@[simp] theorem piK4_apply (h : MetricPerturbation) (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ))
    (i j : Fin 3) (x : Spacetime) :
    piK4 h K i j x = piKRaw4 h K i j x -
      (if i = j then (1 / 3 : ℝ) * ∑ m : Fin 3, piKRaw4 h K m m x else 0) := by
  by_cases hij : i = j <;> simp [piK4_def, hij, smul_eq_mul]

theorem piK4_symm (h : MetricPerturbation) (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ))
    (hsym : ∀ i j : Fin 3, K i j = K j i) (i j : Fin 3) : piK4 h K i j = piK4 h K j i := by
  simp only [piK4_def, piKRaw4_def, hsym i j, partial4_comm i.succ j.succ,
    spatialRicci_symm h i j, eq_comm (a := i) (b := j)]

theorem trace_piK4_eq_zero (h : MetricPerturbation) (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ)) :
    (∑ i : Fin 3, piK4 h K i i) = 0 := by
  ext x; simp only [sum_apply, piK4_apply, reduceIte, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat, zero_apply]; ring

/-- 4D canonical momentum `π^{ij}` conjugate to `h_{ij}` (`eq07`, `eq55`–`eq56`). -/
def piH4 (h : MetricPerturbation) (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ))
    (i j : Fin 3) : 𝓢(Spacetime, ℝ) :=
  -(1 / 2 : ℝ) • partial4 0 (piK4 h K i j) + (1 / 2 : ℝ) •
    ((4 : ℝ) • laplacianSpace4 (K i j) -
      (3 : ℝ) • partial4 i.succ (∑ m : Fin 3, partial4 m.succ (K m j)) -
      (3 : ℝ) • partial4 j.succ (∑ m : Fin 3, partial4 m.succ (K m i)) +
      (2 : ℝ) • partial4 i.succ (partial4 j.succ (∑ m : Fin 3, K m m)) +
      (2 : ℝ) • (if i = j then
        (∑ m : Fin 3, ∑ n : Fin 3, partial4 m.succ (partial4 n.succ (K m n))) -
          laplacianSpace4 (∑ m : Fin 3, K m m) else 0))

lemma piH4_def (h : MetricPerturbation) (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ)) (i j : Fin 3) :
    piH4 h K i j = -(1 / 2 : ℝ) • partial4 0 (piK4 h K i j) + (1 / 2 : ℝ) •
      ((4 : ℝ) • laplacianSpace4 (K i j) -
        (3 : ℝ) • partial4 i.succ (∑ m : Fin 3, partial4 m.succ (K m j)) -
        (3 : ℝ) • partial4 j.succ (∑ m : Fin 3, partial4 m.succ (K m i)) +
        (2 : ℝ) • partial4 i.succ (partial4 j.succ (∑ m : Fin 3, K m m)) +
        (2 : ℝ) • (if i = j then
          (∑ m : Fin 3, ∑ n : Fin 3, partial4 m.succ (partial4 n.succ (K m n))) -
            laplacianSpace4 (∑ m : Fin 3, K m m) else 0)) := by rfl

@[simp] theorem piH4_apply (h : MetricPerturbation) (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ))
    (i j : Fin 3) (x : Spacetime) :
    piH4 h K i j x = -(1 / 2 : ℝ) * partial4 0 (piK4 h K i j) x + (1 / 2 : ℝ) *
      ((4 : ℝ) * laplacianSpace4 (K i j) x -
        (3 : ℝ) * partial4 i.succ (∑ m : Fin 3, partial4 m.succ (K m j)) x -
        (3 : ℝ) * partial4 j.succ (∑ m : Fin 3, partial4 m.succ (K m i)) x +
        (2 : ℝ) * partial4 i.succ (partial4 j.succ (∑ m : Fin 3, K m m)) x +
        (2 : ℝ) * (if i = j then
          (∑ m : Fin 3, ∑ n : Fin 3, partial4 m.succ (partial4 n.succ (K m n)) x) -
            laplacianSpace4 (∑ m : Fin 3, K m m) x else 0)) := by
  by_cases hij : i = j <;> simp [piH4_def, hij, smul_eq_mul] <;> ring

theorem piH4_symm (h : MetricPerturbation) (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ))
    (hsym : ∀ i j : Fin 3, K i j = K j i) (i j : Fin 3) : piH4 h K i j = piH4 h K j i := by
  ext x; simp only [piH4_apply, piK4_symm h K hsym i j, hsym i j, eq_comm (a := i) (b := j)]
  rw [partial4_comm i.succ j.succ]; ring

theorem trace_piH4_eq_zero (h : MetricPerturbation) (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ)) :
    (∑ i : Fin 3, piH4 h K i i) = 0 := by
  have hpiK : (∑ i : Fin 3, partial4 0 (piK4 h K i i)) = 0 := by
    rw [← partial4_sum, trace_piK4_eq_zero, partial4_zero]
  have hdiv : (∑ i : Fin 3, partial4 i.succ (∑ m : Fin 3, partial4 m.succ (K m i))) =
      ∑ m : Fin 3, ∑ n : Fin 3, partial4 m.succ (partial4 n.succ (K m n)) := by
    simp_rw [partial4_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦
      partial4_comm i.succ m.succ _
  have hlap : (∑ i : Fin 3, laplacianSpace4 (K i i)) = laplacianSpace4 (∑ i : Fin 3, K i i) :=
    (laplacianSpace4_sum Finset.univ fun i ↦ K i i).symm
  have hhess : (∑ i : Fin 3, partial4 i.succ (partial4 i.succ (∑ m : Fin 3, K m m))) =
      laplacianSpace4 (∑ m : Fin 3, K m m) := (laplacianSpace4_def _).symm
  ext x
  have h1 := congrArg (· x) hpiK; have h2 := congrArg (· x) hdiv
  have h3 := congrArg (· x) hlap; have h4 := congrArg (· x) hhess
  simp only [sum_apply, zero_apply] at h1 h2 h3 h4 ⊢
  simp only [piH4_apply, reduceIte, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [h1, h3, h2, h4]; ring

/-- `spatialLaplacian` and `laplacianSpace4` are identical operators on `𝓢(Spacetime, ℝ)`. -/
theorem spatialLaplacian_eq_laplacianSpace4 (f : 𝓢(Spacetime, ℝ)) :
    spatialLaplacian f = laplacianSpace4 f := by rw [spatialLaplacian_def, laplacianSpace4_def]

private def div0 (h : MetricPerturbation) : 𝓢(Spacetime, ℝ) :=
  ∑ m : Fin 3, partial4 m.succ (h.entry 0 m.succ)
private def divS (h : MetricPerturbation) (i : Fin 3) : 𝓢(Spacetime, ℝ) :=
  ∑ m : Fin 3, partial4 m.succ (h.entry i.succ m.succ)
private def divDivS (h : MetricPerturbation) : 𝓢(Spacetime, ℝ) :=
  ∑ m : Fin 3, ∑ n : Fin 3, partial4 m.succ (partial4 n.succ (h.entry m.succ n.succ))
private lemma partial4_succ_zero (i : Fin 3) (f : 𝓢(Spacetime, ℝ)) :
    partial4 i.succ (partial4 0 f) = partial4 0 (partial4 i.succ f) := partial4_comm i.succ 0 f
private lemma lap_p0 (f : 𝓢(Spacetime, ℝ)) :
    laplacianSpace4 (partial4 0 f) = partial4 0 (laplacianSpace4 f) :=
  (partial4_laplacianSpace4 0 f).symm
private lemma p_succ_lap (i : Fin 3) (f : 𝓢(Spacetime, ℝ)) :
    partial4 i.succ (laplacianSpace4 f) = laplacianSpace4 (partial4 i.succ f) :=
  partial4_laplacianSpace4 i.succ f
private lemma sum_p_succ_const (μ : Fin 4) (F : Fin 3 → 𝓢(Spacetime, ℝ)) :
    (∑ j : Fin 3, partial4 j.succ (partial4 μ (F j))) =
      partial4 μ (∑ j : Fin 3, partial4 j.succ (F j)) := by
  rw [partial4_sum]; exact Finset.sum_congr rfl fun j _ ↦ partial4_comm j.succ μ _
private lemma sum_p_succ_lap (F : Fin 3 → 𝓢(Spacetime, ℝ)) :
    (∑ j : Fin 3, partial4 j.succ (laplacianSpace4 (F j))) =
      laplacianSpace4 (∑ j : Fin 3, partial4 j.succ (F j)) := by
  simp_rw [p_succ_lap, ← laplacianSpace4_sum]
private lemma sum_ite_p_left (i : Fin 3) (f : 𝓢(Spacetime, ℝ)) :
    (∑ j : Fin 3, partial4 j.succ (if i = j then f else 0)) = partial4 i.succ f := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro hm; simp at hm
private lemma sum_ite_p_right (j : Fin 3) (f : 𝓢(Spacetime, ℝ)) :
    (∑ m : Fin 3, partial4 m.succ (if m = j then f else 0)) = partial4 j.succ f := by
  simpa only [eq_comm] using sum_ite_p_left j f
private lemma sum_div0 (h : MetricPerturbation) :
    (∑ m : Fin 3, partial4 m.succ (h.entry 0 m.succ)) = div0 h := by rfl
private lemma sum_divS_left (h : MetricPerturbation) (j : Fin 3) :
    (∑ k : Fin 3, partial4 k.succ (h.entry k.succ j.succ)) = divS h j := by
  rw [divS]; exact Finset.sum_congr rfl fun k _ ↦ by rw [h.symm k.succ j.succ]
private lemma sum_divDivS (h : MetricPerturbation) :
    (∑ n : Fin 3, partial4 n.succ (divS h n)) = divDivS h := by
  rw [divDivS]; exact Finset.sum_congr rfl fun n _ ↦ by rw [divS, partial4_sum]
private lemma sum_entryUp_zero_succ (h : MetricPerturbation) :
    (∑ i : Fin 3, partial4 i.succ (h.entryUp 0 i.succ)) = -div0 h := by
  simp [MetricPerturbation.entryUp_def, div0, Finset.sum_neg_distrib]
private lemma sum_entryUp_succ_zero (h : MetricPerturbation) :
    (∑ i : Fin 3, partial4 i.succ (h.entryUp i.succ 0)) = -div0 h := by
  simp [MetricPerturbation.entryUp_def, div0, Finset.sum_neg_distrib, h.symm]
private lemma sum_entryUp_succ_succ (h : MetricPerturbation) :
    (∑ i : Fin 3, ∑ j : Fin 3, partial4 i.succ (partial4 j.succ (h.entryUp i.succ j.succ))) =
      divDivS h := by simp [MetricPerturbation.entryUp_def, divDivS]

private lemma div_extrinsicVar (h : MetricPerturbation) (j : Fin 3) :
    (∑ m : Fin 3, partial4 m.succ (extrinsicVar h m j)) = (1 / 2 : ℝ) •
      (partial4 0 (divS h j) - partial4 j.succ (div0 h) -
        laplacianSpace4 (h.entry 0 j.succ)) := by
  simp only [extrinsicVar_def, partial4_smul, partial4_sub, Finset.sum_sub_distrib,
    ← Finset.smul_sum, sum_p_succ_const, sum_divS_left, sum_div0, ← laplacianSpace4_def]
  ext x; simp only [smul_apply, sub_apply, smul_eq_mul]; ring

private lemma divDiv_extrinsicVar (h : MetricPerturbation) :
    (∑ m : Fin 3, ∑ n : Fin 3, partial4 m.succ (partial4 n.succ (extrinsicVar h m n))) =
      (1 / 2 : ℝ) • partial4 0 (divDivS h) - laplacianSpace4 (div0 h) := by
  rw [Finset.sum_comm]
  simp_rw [sum_p_succ_const, div_extrinsicVar, partial4_smul, partial4_sub]
  simp only [← Finset.smul_sum, Finset.sum_sub_distrib, sum_p_succ_const, sum_divDivS,
    sum_p_succ_lap, sum_div0, ← laplacianSpace4_def]
  ext x; simp only [smul_apply, sub_apply, smul_eq_mul]; ring

private lemma div_spatialRicci (h : MetricPerturbation) (j : Fin 3) :
    (∑ m : Fin 3, partial4 m.succ (spatialRicci h m j)) = (1 / 2 : ℝ) •
      (partial4 j.succ (divDivS h) - partial4 j.succ (laplacianSpace4 h.spatialTrace)) := by
  simp only [spatialRicci_def, partial4_smul, partial4_sub, partial4_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.smul_sum, ← partial4_sum, sum_divS_left]
  simp only [sum_p_succ_const, sum_divDivS, sum_p_succ_lap, sum_divS_left, ← laplacianSpace4_def]
  rw [← p_succ_lap]
  ext x; simp only [smul_apply, add_apply, sub_apply, smul_eq_mul]; ring

private lemma tr_piKRaw4_extrinsicVar (h : MetricPerturbation) :
    (∑ m : Fin 3, piKRaw4 h (extrinsicVar h) m m) =
      (1 / 2 : ℝ) • partial4 0 (partial4 0 h.spatialTrace) - partial4 0 (div0 h) +
        (1 / 2 : ℝ) • laplacianSpace4 (h.entry 0 0) - divDivS h +
        laplacianSpace4 h.spatialTrace := by
  simp only [piKRaw4_def, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum,
    ← laplacianSpace4_def, ← spatialRicciScalar_def, spatialRicciScalar_eq, ← partial4_sum,
    ← extrinsicVarTrace_def, extrinsicVarTrace_eq, sum_divS_left, sum_divDivS, sum_div0,
    partial4_sub, partial4_smul]
  ext x; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring

private lemma div_piK4_extrinsicVar (h : MetricPerturbation) (j : Fin 3) :
    (∑ m : Fin 3, partial4 m.succ (piK4 h (extrinsicVar h) m j)) =
      (1 / 2 : ℝ) • partial4 0 (partial4 0 (divS h j)) -
        (1 / 6 : ℝ) • partial4 0 (partial4 j.succ (div0 h)) -
        (1 / 2 : ℝ) • partial4 0 (laplacianSpace4 (h.entry 0 j.succ)) +
        (1 / 3 : ℝ) • partial4 j.succ (laplacianSpace4 (h.entry 0 0)) -
        (1 / 6 : ℝ) • partial4 0 (partial4 0 (partial4 j.succ h.spatialTrace)) -
        (1 / 6 : ℝ) • partial4 j.succ (divDivS h) +
        (1 / 6 : ℝ) • partial4 j.succ (laplacianSpace4 h.spatialTrace) := by
  simp only [piK4_def, partial4_sub, Finset.sum_sub_distrib, sum_ite_p_right, partial4_smul,
    tr_piKRaw4_extrinsicVar]
  simp only [piKRaw4_def, partial4_sub, partial4_add, partial4_smul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.smul_sum, sum_p_succ_const, div_extrinsicVar,
    ← laplacianSpace4_def, p_succ_lap, div_spatialRicci]
  simp only [partial4_succ_zero]
  ext x; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring

private lemma bach_zero_zero_nf (h : MetricPerturbation) :
    linearizedBachTensor h 0 0 =
      -(2 / 3 : ℝ) • partial4 0 (laplacianSpace4 (div0 h)) +
        (1 / 2 : ℝ) • partial4 0 (partial4 0 (divDivS h)) +
        (1 / 3 : ℝ) • laplacianSpace4 (laplacianSpace4 (h.entry 0 0)) -
        (1 / 6 : ℝ) • partial4 0 (partial4 0 (laplacianSpace4 h.spatialTrace)) +
        (1 / 6 : ℝ) • laplacianSpace4 (laplacianSpace4 h.spatialTrace) -
        (1 / 6 : ℝ) • laplacianSpace4 (divDivS h) := by
  have hbach : linearizedBachTensor h 0 0 = xi1Expr h := by
    rw [linearizedBachTensor_def, xi1Expr_eq_eulerLagrange]
    ext x; simp only [smul_apply, add_apply, smul_eq_mul]; ring
  have h00 : h.entryUp 0 0 = h.entry 0 0 := by simp [MetricPerturbation.entryUp_def]
  rw [hbach, xi1Expr_def, sum_entryUp_zero_succ, sum_entryUp_succ_succ, h00]
  simp_rw [spatialLaplacian_eq_laplacianSpace4, partial4Up_zero_eq, partial4_neg,
    laplacianSpace4_neg, lap_p0]
  ext x; simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]; ring

/-- **Double divergence of `Π^{ij}` equals `B^{00}`**: `∑ i j, ∂_i ∂_j Π^{ij} = B^{00}`. -/
theorem divDiv_piK4_eq_bach_zero_zero (h : MetricPerturbation) :
    (∑ i : Fin 3, ∑ j : Fin 3,
        partial4 i.succ (partial4 j.succ (piK4 h (extrinsicVar h) i j))) =
      linearizedBachTensor h 0 0 := by
  rw [Finset.sum_comm]; simp_rw [sum_p_succ_const, div_piK4_extrinsicVar]; rw [bach_zero_zero_nf]
  simp only [partial4_add, partial4_sub, partial4_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.smul_sum, partial4_succ_zero, ← partial4_sum, sum_divDivS,
    sum_p_succ_lap, sum_div0, ← laplacianSpace4_def]
  ext x; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring

private lemma sum_p_succ_piK4 (h : MetricPerturbation) (i : Fin 3) :
    (∑ j : Fin 3, partial4 j.succ (piK4 h (extrinsicVar h) i j)) =
      ∑ j : Fin 3, partial4 j.succ (piK4 h (extrinsicVar h) j i) :=
  Finset.sum_congr rfl fun j _ ↦ by rw [piK4_symm h _ (extrinsicVar_symm h) i j]
private lemma sum_p_succ_extrinsicVar (h : MetricPerturbation) (i : Fin 3) :
    (∑ j : Fin 3, partial4 j.succ (extrinsicVar h i j)) =
      ∑ j : Fin 3, partial4 j.succ (extrinsicVar h j i) :=
  Finset.sum_congr rfl fun j _ ↦ by rw [extrinsicVar_symm]
private lemma sum_p_div_extrinsicVar (h : MetricPerturbation) :
    (∑ j : Fin 3, partial4 j.succ (∑ m : Fin 3, partial4 m.succ (extrinsicVar h m j))) =
      ∑ m : Fin 3, ∑ n : Fin 3, partial4 m.succ (partial4 n.succ (extrinsicVar h m n)) := by
  simp_rw [partial4_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦
    partial4_comm j.succ m.succ _

/-- **Divergence of `π^{ij}` equals `(1/2) B^{0i}`**: `∑ j, ∂_j π^{ij} = (1/2) B^{0i}`. -/
theorem div_piH4_eq_half_bach_zero_succ (h : MetricPerturbation) (i : Fin 3) :
    (∑ j : Fin 3, partial4 j.succ (piH4 h (extrinsicVar h) i j)) =
      (1 / 2 : ℝ) • linearizedBachTensor h 0 i.succ := by
  simp only [piH4_def, partial4_add, partial4_sub, partial4_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.smul_sum, sum_p_succ_const, sum_p_succ_lap, sum_ite_p_left,
    sum_p_succ_piK4, sum_p_succ_extrinsicVar, sum_p_div_extrinsicVar, ← laplacianSpace4_def]
  rw [div_piK4_extrinsicVar, div_extrinsicVar, divDiv_extrinsicVar]
  have hbach : (1 / 2 : ℝ) • linearizedBachTensor h 0 i.succ = (1 / 2 : ℝ) • xi2Expr h i := by
    rw [linearizedBachTensor_def, xi2Expr_eq_eulerLagrange]
  have hs1 : (∑ j : Fin 3, partial4 j.succ (h.entryUp j.succ i.succ)) = divS h i := by
    simp only [MetricPerturbation.entryUp_def, minkowskiSign_succ, mul_one, one_smul]
    exact sum_divS_left h i
  have hs5 : h.entryUp 0 i.succ = -h.entry 0 i.succ := by simp [MetricPerturbation.entryUp_def]
  have hs6 : h.entryUp 0 0 = h.entry 0 0 := by simp [MetricPerturbation.entryUp_def]
  rw [hbach, xi2Expr_def, hs1, sum_entryUp_zero_succ, sum_entryUp_succ_zero,
    sum_entryUp_succ_succ, hs5, hs6]
  simp_rw [spatialLaplacian_eq_laplacianSpace4, partial4Up_zero_eq, partial4Up_succ_eq]
  simp only [partial4_add, partial4_sub, partial4_neg, partial4_smul, laplacianSpace4_neg,
    laplacianSpace4_smul, laplacianSpace4_sub, partial4_succ_zero, lap_p0, p_succ_lap]
  ext x; simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]; ring

private lemma sum4_entryUp_succ (h : MetricPerturbation) (j : Fin 3) :
    (∑ s : Fin 4, partial4 s (h.entryUp s j.succ)) =
      -partial4 0 (h.entry 0 j.succ) + divS h j := by
  rw [Fin.sum_univ_succ]
  simp only [MetricPerturbation.entryUp_def, minkowskiSign_zero, minkowskiSign_succ, mul_one,
    neg_one_smul, one_smul, partial4_neg]
  rw [sum_divS_left]

private lemma sum4_sum4_entryUp (h : MetricPerturbation) :
    (∑ s : Fin 4, ∑ d : Fin 4, partial4 s (partial4 d (h.entryUp s d))) =
      partial4 0 (partial4 0 (h.entry 0 0)) - (2 : ℝ) • partial4 0 (div0 h) + divDivS h := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hs (s : Fin 3) : (∑ d : Fin 4, partial4 s.succ (partial4 d (h.entryUp s.succ d))) =
      -partial4 0 (partial4 s.succ (h.entry 0 s.succ)) +
        ∑ d : Fin 3, partial4 s.succ (partial4 d.succ (h.entry s.succ d.succ)) := by
    rw [Fin.sum_univ_succ]
    simp [MetricPerturbation.entryUp_def, partial4_succ_zero, h.symm s.succ 0]
  have ha : (∑ d : Fin 3, partial4 0 (partial4 d.succ (h.entryUp 0 d.succ))) =
      -partial4 0 (div0 h) := by rw [← partial4_sum, sum_entryUp_zero_succ, partial4_neg]
  have hb : (∑ s : Fin 3, partial4 0 (partial4 s.succ (h.entry 0 s.succ))) =
      partial4 0 (div0 h) := by rw [div0, partial4_sum]
  simp only [hs, Finset.sum_add_distrib, Finset.sum_neg_distrib, ha, hb]
  simp only [MetricPerturbation.entryUp_def, minkowskiSign_zero, mul_neg_one, neg_neg, one_smul,
    divDivS]
  ext x; simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]; ring

/-- **Time derivative of `π^{ij}` plus spatial Ricci adjoint equals `-(1/2) B^{ij}`**:
`∂_0 π^{ij} + \tilde{R}^*_{ij}(Π) = -(1/2) B^{ij}`. -/
theorem partial0_piH4_add_ricciAdj_eq_neg_half_bach (h : MetricPerturbation) (i j : Fin 3) :
    partial4 0 (piH4 h (extrinsicVar h) i j) +
      (1 / 2 : ℝ) •
        (partial4 i.succ (∑ m : Fin 3, partial4 m.succ (piK4 h (extrinsicVar h) m j)) +
          partial4 j.succ (∑ m : Fin 3, partial4 m.succ (piK4 h (extrinsicVar h) m i)) -
          laplacianSpace4 (piK4 h (extrinsicVar h) i j) -
          if i = j then
            ∑ m : Fin 3, ∑ n : Fin 3,
              partial4 m.succ (partial4 n.succ (piK4 h (extrinsicVar h) m n))
          else 0) =
      -(1 / 2 : ℝ) • linearizedBachTensor h i.succ j.succ := by
  rw [divDiv_piK4_eq_bach_zero_zero, bach_zero_zero_nf, piH4_def, div_piK4_extrinsicVar,
    div_piK4_extrinsicVar, piK4_def, piKRaw4_def, tr_piKRaw4_extrinsicVar, extrinsicVar_def,
    spatialRicci_def, div_extrinsicVar, div_extrinsicVar, divDiv_extrinsicVar,
    ← extrinsicVarTrace_def, extrinsicVarTrace_eq]
  simp only [← partial4_sum, sum_divS_left]
  rw [linearizedBachTensor_def, eulerLagrangeWeylTensor_def, eulerLagrangeWeylTensor_def]
  simp_rw [← divdiv4_eq_sum_entryUp, ← divdiv4_def, ← waveBox_sum, ← partial4Up_sum]
  rw [divdiv4_eq_sum_entryUp, sum4_entryUp_succ h j, sum4_entryUp_succ h i, sum4_sum4_entryUp,
    MetricPerturbation.trace_eq_neg_zero_add_spatialTrace]
  simp_rw [waveBox_eq_neg_time_add_laplacianSpace4, partial4Up_succ_eq]
  have hup (a b : Fin 3) : h.entryUp a.succ b.succ = h.entry a.succ b.succ := by
    simp [MetricPerturbation.entryUp_def]
  rw [hup i j, hup j i, h.symm j.succ i.succ, minkowskiEta_comm j.succ i.succ, ← div0]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, minkowskiEta_succ_succ, mul_one, partial4_add, partial4_sub,
      partial4_neg, partial4_smul, laplacianSpace4_add, laplacianSpace4_sub, laplacianSpace4_neg,
      laplacianSpace4_smul, partial4_succ_zero, lap_p0, p_succ_lap]
    ext x; simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]; ring
  · simp only [hij, ite_false, minkowskiEta_succ_succ, mul_zero, zero_smul, sub_zero, add_zero,
      partial4_zero, partial4_add, partial4_sub, partial4_neg, partial4_smul,
      laplacianSpace4_add, laplacianSpace4_sub, laplacianSpace4_neg, laplacianSpace4_smul,
      partial4_succ_zero, lap_p0, p_succ_lap]
    rw [partial4_comm j.succ i.succ (h.entry 0 0), partial4_comm j.succ i.succ (div0 h),
      partial4_comm j.succ i.succ (divDivS h), partial4_comm j.succ i.succ h.spatialTrace]
    ext x; simp only [add_apply, sub_apply, neg_apply, smul_apply, zero_apply, smul_eq_mul]; ring

/-! ### 4. 3+1 Phase-Space Slice and Equivalence of HJ and Linearized Bach Equations -/

/-- Constant-time 3+1 canonical phase-space slice `(𝒬(t), 𝒫(t))` induced by a 4D metric
perturbation `h` and symmetric extrinsic field `K` at time `t : ℝ`. -/
def phaseSpaceSlice (h : MetricPerturbation) (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ))
    (hsym : ∀ i j : Fin 3, K i j = K j i) (t : ℝ) : PhaseSpace :=
  (⟨symSlice K hsym t, hSlice h t, fun i ↦ timeSlice t (h.entry 0 i.succ),
      timeSlice t (h.entry 0 0), (2 : ℝ) • symSlice (piH4 h K) (piH4_symm h K hsym) t⟩,
   ⟨symSlice (piK4 h K) (piK4_symm h K hsym) t,
      symSlice (piH4 h K) (piH4_symm h K hsym) t, 0, 0, 0⟩)

section
variable (h : MetricPerturbation) (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ))
  (hsym : ∀ i j : Fin 3, K i j = K j i) (t : ℝ)

lemma phaseSpaceSlice_def : phaseSpaceSlice h K hsym t =
    (⟨symSlice K hsym t, hSlice h t, fun i ↦ timeSlice t (h.entry 0 i.succ),
        timeSlice t (h.entry 0 0), (2 : ℝ) • symSlice (piH4 h K) (piH4_symm h K hsym) t⟩,
     ⟨symSlice (piK4 h K) (piK4_symm h K hsym) t,
        symSlice (piH4 h K) (piH4_symm h K hsym) t, 0, 0, 0⟩) := by rfl
@[simp] theorem phaseSpaceSlice_fst_k :
    (phaseSpaceSlice h K hsym t).1.k = symSlice K hsym t := by rfl
@[simp] theorem phaseSpaceSlice_fst_h :
    (phaseSpaceSlice h K hsym t).1.h = hSlice h t := by rfl
@[simp] theorem phaseSpaceSlice_fst_h0 (i : Fin 3) :
    (phaseSpaceSlice h K hsym t).1.h0 i = timeSlice t (h.entry 0 i.succ) := by rfl
@[simp] theorem phaseSpaceSlice_fst_h00 :
    (phaseSpaceSlice h K hsym t).1.h00 = timeSlice t (h.entry 0 0) := by rfl
@[simp] theorem phaseSpaceSlice_fst_lam : (phaseSpaceSlice h K hsym t).1.lam =
    (2 : ℝ) • symSlice (piH4 h K) (piH4_symm h K hsym) t := by rfl
@[simp] theorem phaseSpaceSlice_snd_k :
    (phaseSpaceSlice h K hsym t).2.k = symSlice (piK4 h K) (piK4_symm h K hsym) t := by rfl
@[simp] theorem phaseSpaceSlice_snd_h :
    (phaseSpaceSlice h K hsym t).2.h = symSlice (piH4 h K) (piH4_symm h K hsym) t := by rfl
@[simp] theorem phaseSpaceSlice_snd_h0 : (phaseSpaceSlice h K hsym t).2.h0 = 0 := by rfl
@[simp] theorem phaseSpaceSlice_snd_h00 : (phaseSpaceSlice h K hsym t).2.h00 = 0 := by rfl
@[simp] theorem phaseSpaceSlice_snd_lam : (phaseSpaceSlice h K hsym t).2.lam = 0 := by rfl

theorem omega0Field_phaseSpaceSlice : omega0Field (phaseSpaceSlice h K hsym t) = 0 := by
  simp only [omega0Field_apply, SymTensor3Field.trace_def, phaseSpaceSlice_snd_k, symSlice_entry,
    ← timeSlice_sum, trace_piK4_eq_zero, timeSlice_zero]
theorem omega1Field_phaseSpaceSlice : omega1Field (phaseSpaceSlice h K hsym t) = 0 := by simp
theorem omega2Field_phaseSpaceSlice (i : Fin 3) :
    omega2Field (phaseSpaceSlice h K hsym t) i = 0 := by simp
@[simp] theorem omega3Field_phaseSpaceSlice : omega3Field (phaseSpaceSlice h K hsym t) = 0 := by
  ext i j x; simp [omega3Field_entry]
@[simp] theorem omega4Field_phaseSpaceSlice : omega4Field (phaseSpaceSlice h K hsym t) = 0 := by
  ext i j x; simp [omega4Field_def]
theorem omega6Field_phaseSpaceSlice : omega6Field (phaseSpaceSlice h K hsym t) = 0 := by
  simp only [omega6Field_apply, SymTensor3Field.trace_def, phaseSpaceSlice_snd_h, symSlice_entry,
    ← timeSlice_sum, trace_piH4_eq_zero, timeSlice_zero]
end

/-- On `K = extrinsicVar h`, `Ω_{(7)}` on the slice equals the time-slice of `B^{00}`. -/
theorem omega7Field_phaseSpaceSlice_onShell (h : MetricPerturbation) (t : ℝ) :
    omega7Field (phaseSpaceSlice h (extrinsicVar h) (extrinsicVar_symm h) t) =
      timeSlice t (linearizedBachTensor h 0 0) := by
  simp only [omega7Field_apply, divDivField3_def, phaseSpaceSlice_snd_k, symSlice_entry,
    ← timeSlice_partial4_succ, ← timeSlice_sum, divDiv_piK4_eq_bach_zero_zero]

/-- On `K = extrinsicVar h`, `Ω_{(8)}^{0i}` on the slice equals `timeSlice t ((1/2) B^{0i})`. -/
theorem omega8Field_phaseSpaceSlice_onShell (h : MetricPerturbation) (t : ℝ) (i : Fin 3) :
    omega8Field (phaseSpaceSlice h (extrinsicVar h) (extrinsicVar_symm h) t) i =
      (1 / 2 : ℝ) • timeSlice t (linearizedBachTensor h 0 i.succ) := by
  simp only [omega8Field_apply, divField3_def, phaseSpaceSlice_snd_h, symSlice_entry,
    ← timeSlice_partial4_succ]
  have hswap : (∑ j : Fin 3, timeSlice t (partial4 j.succ (piH4 h (extrinsicVar h) j i))) =
      timeSlice t (∑ j : Fin 3, partial4 j.succ (piH4 h (extrinsicVar h) i j)) := by
    rw [timeSlice_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [piH4_symm h (extrinsicVar h) (extrinsicVar_symm h) j i]
  rw [hswap, div_piH4_eq_half_bach_zero_succ, timeSlice_smul]

private lemma isFirstClassSurface_iff_components (z : PhaseSpace) :
    isFirstClassSurface z ↔
      omega0Field z = 0 ∧ omega1Field z = 0 ∧ (∀ i : Fin 3, omega2Field z i = 0) ∧
        omega6Field z = 0 ∧ omega7Field z = 0 ∧ (∀ i : Fin 3, omega8Field z i = 0) := Iff.rfl

/-- `phaseSpaceSlice h (extrinsicVar h) _ t` lies on `isFirstClassSurface` for all `t` iff
`B^{00} = 0` and `B^{0i} = 0`. -/
theorem isFirstClassSurface_phaseSpaceSlice_iff (h : MetricPerturbation) :
    (∀ t : ℝ,
        isFirstClassSurface (phaseSpaceSlice h (extrinsicVar h) (extrinsicVar_symm h) t)) ↔
      (linearizedBachTensor h 0 0 = 0 ∧ ∀ i : Fin 3, linearizedBachTensor h 0 i.succ = 0) := by
  simp only [isFirstClassSurface_iff_components, omega0Field_phaseSpaceSlice,
    omega1Field_phaseSpaceSlice, omega2Field_phaseSpaceSlice, omega6Field_phaseSpaceSlice,
    omega7Field_phaseSpaceSlice_onShell, omega8Field_phaseSpaceSlice_onShell,
    true_and, forall_const, smul_eq_zero]
  constructor
  · intro hfc
    refine ⟨(timeSlice_eq_zero_iff _).mp fun t ↦ (hfc t).1, fun i ↦
      (timeSlice_eq_zero_iff _).mp fun t ↦ ?_⟩
    rcases (hfc t).2 i with hnum | hts
    · norm_num at hnum
    · exact hts
  · rintro ⟨h00, h0i⟩ t
    exact ⟨by rw [h00, timeSlice_zero], fun i ↦ Or.inr (by rw [h0i i, timeSlice_zero])⟩

/-- Along `K = extrinsicVar h`, the `h_{ij}` pure-time HJ equation (`eq52`) holds at all `t`. -/
theorem hasDerivAt_phaseSpaceSlice_h (h : MetricPerturbation) (t : ℝ) (i j : Fin 3)
    (φ : 𝓢(Space3, ℝ)) :
    HasDerivAt (fun s : ℝ ↦
        l2Inner3 φ ((phaseSpaceSlice h (extrinsicVar h) (extrinsicVar_symm h) s).1.h.entry i j))
      (fundamentalDiff (gradH i j φ)
        (phaseSpaceSlice h (extrinsicVar h) (extrinsicVar_symm h) t) 1 0 0 0 0 0 0) t := by
  have hder := hasDerivAt_l2Inner3_timeSlice φ (h.entry i.succ j.succ) t
  have hrhs : fundamentalDiff (gradH i j φ)
        (phaseSpaceSlice h (extrinsicVar h) (extrinsicVar_symm h) t) 1 0 0 0 0 0 0 =
      l2Inner3 φ (timeSlice t (partial4 0 (h.entry i.succ j.succ))) := by
    rw [fundamentalDiff_pureTime_h, one_mul]; congr 1
    simp only [phaseSpaceSlice_fst_k, phaseSpaceSlice_fst_h0, symSlice_entry,
      ← timeSlice_partial4_succ, two_smul ℕ]
    ext x; simp only [add_apply, timeSlice_apply, extrinsicVar_apply]; ring
  simpa [phaseSpaceSlice_fst_h, hSlice_entry, hrhs] using hder

/-- Converse and equivalence for `eq52`: the `h_{ij}` pure-time HJ equation holds on
`phaseSpaceSlice h K hsym` for all `(t, i, j, φ)` iff `K = extrinsicVar h`. -/
theorem hasDerivAt_phaseSpaceSlice_h_iff (h : MetricPerturbation)
    (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ)) (hsym : ∀ i j : Fin 3, K i j = K j i) :
    (∀ (t : ℝ) (i j : Fin 3) (φ : 𝓢(Space3, ℝ)),
        HasDerivAt (fun s : ℝ ↦ l2Inner3 φ ((phaseSpaceSlice h K hsym s).1.h.entry i j))
          (fundamentalDiff (gradH i j φ) (phaseSpaceSlice h K hsym t) 1 0 0 0 0 0 0) t) ↔
      K = extrinsicVar h := by
  constructor
  · intro hderiv; funext i j
    have hts : ∀ t : ℝ, timeSlice t (partial4 0 (h.entry i.succ j.succ) -
        (partial4 i.succ (h.entry 0 j.succ) + partial4 j.succ (h.entry 0 i.succ) +
          (2 : ℝ) • K i j)) = 0 := by
      intro t
      set δ : 𝓢(Spacetime, ℝ) := partial4 0 (h.entry i.succ j.succ) -
        (partial4 i.succ (h.entry 0 j.succ) + partial4 j.succ (h.entry 0 i.succ) +
          (2 : ℝ) • K i j)
      have hd' := hderiv t i j (timeSlice t δ)
      simp only [phaseSpaceSlice_fst_h, hSlice_entry] at hd'
      have heq := (hasDerivAt_l2Inner3_timeSlice (timeSlice t δ) (h.entry i.succ j.succ) t).unique
        hd'
      rw [fundamentalDiff_pureTime_h, one_mul] at heq
      have hr : (2 : ℕ) • (phaseSpaceSlice h K hsym t).1.k.entry i j +
          partial3 i ((phaseSpaceSlice h K hsym t).1.h0 j) +
          partial3 j ((phaseSpaceSlice h K hsym t).1.h0 i) =
          timeSlice t (partial4 i.succ (h.entry 0 j.succ) +
            partial4 j.succ (h.entry 0 i.succ) + (2 : ℝ) • K i j) := by
        simp only [phaseSpaceSlice_fst_k, phaseSpaceSlice_fst_h0, symSlice_entry,
          ← timeSlice_partial4_succ, two_smul ℕ]
        ext x; simp only [timeSlice_apply, add_apply, smul_apply, smul_eq_mul]; ring
      rw [hr] at heq
      have hself : l2Inner3 (timeSlice t δ) (timeSlice t δ) = 0 := by
        simp only [δ, timeSlice_sub, l2Inner3_sub_right] at heq ⊢; linarith
      exact (l2Inner3_self_eq_zero_iff _).mp hself
    have h0 := (timeSlice_eq_zero_iff _).mp hts
    ext x; have hx := congrArg (· x) h0
    simp only [sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul, extrinsicVar_apply]
      at hx ⊢; linarith
  · rintro rfl; exact fun t i j φ ↦ hasDerivAt_phaseSpaceSlice_h h t i j φ

/-- Unconditional `K_{ij}` evolution on `phaseSpaceSlice h K hsym` with trace gauge parameter
`dξ0 := (1/3) • timeSlice t (∑ m, piKRaw4 h K m m)`. -/
theorem hasDerivAt_phaseSpaceSlice_K (h : MetricPerturbation)
    (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ)) (hsym : ∀ i j : Fin 3, K i j = K j i)
    (t : ℝ) (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    HasDerivAt (fun s : ℝ ↦ l2Inner3 φ ((phaseSpaceSlice h K hsym s).1.k.entry i j))
      (fundamentalDiff (gradK i j φ) (phaseSpaceSlice h K hsym t) 1
        ((1 / 3 : ℝ) • timeSlice t (∑ m : Fin 3, piKRaw4 h K m m)) 0 0 0 0 0) t := by
  have hder := hasDerivAt_l2Inner3_timeSlice φ (K i j) t
  have hrhs : fundamentalDiff (gradK i j φ) (phaseSpaceSlice h K hsym t) 1
        ((1 / 3 : ℝ) • timeSlice t (∑ m : Fin 3, piKRaw4 h K m m)) 0 0 0 0 0 =
      l2Inner3 φ (timeSlice t (partial4 0 (K i j))) := by
    rw [fundamentalDiff_K, one_mul, partial3_zero, partial3_zero, l2Inner3_zero_right, add_zero,
      ← l2Inner3_add_right]
    congr 1
    simp only [phaseSpaceSlice_snd_k, phaseSpaceSlice_fst_h00, phaseSpaceSlice_fst_h,
      symSlice_entry, ← timeSlice_spatialRicci, ← timeSlice_partial4_succ]
    ext x
    by_cases hij : i = j
    · simp [hij, add_apply, sub_apply, smul_apply, timeSlice_apply, piK4_apply, piKRaw4_apply,
        sum_apply, smul_eq_mul]; ring
    · simp [hij, add_apply, sub_apply, smul_apply, timeSlice_apply, piK4_apply, piKRaw4_apply,
        smul_eq_mul]; ring
  rw [hrhs]; simpa only [phaseSpaceSlice_fst_k, symSlice_entry] using hder

/-- In trace gauge `∑ m, piKRaw4 h K m m = 0`, the pure-time HJ equation for `K_{ij}` (`eq53`)
holds along `phaseSpaceSlice h K hsym`. -/
theorem hasDerivAt_phaseSpaceSlice_K_traceGauge (h : MetricPerturbation)
    (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ)) (hsym : ∀ i j : Fin 3, K i j = K j i)
    (htr : (∑ m : Fin 3, piKRaw4 h K m m) = 0) (t : ℝ) (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    HasDerivAt (fun s : ℝ ↦ l2Inner3 φ ((phaseSpaceSlice h K hsym s).1.k.entry i j))
      (fundamentalDiff (gradK i j φ) (phaseSpaceSlice h K hsym t) 1 0 0 0 0 0 0) t := by
  simpa [htr] using hasDerivAt_phaseSpaceSlice_K h K hsym t i j φ

/-- Unconditional pure-time HJ evolution of `Π^{ij}` (`eq55`–`eq56`) along `phaseSpaceSlice`. -/
theorem hasDerivAt_phaseSpaceSlice_piK (h : MetricPerturbation)
    (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ)) (hsym : ∀ i j : Fin 3, K i j = K j i)
    (t : ℝ) (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    HasDerivAt (fun s : ℝ ↦ l2Inner3 φ ((phaseSpaceSlice h K hsym s).2.k.entry i j))
      (fundamentalDiff (gradPiK i j φ) (phaseSpaceSlice h K hsym t) 1 0 0 0 0 0 0) t := by
  have hder := hasDerivAt_l2Inner3_timeSlice φ (piK4 h K i j) t
  have hrhs : fundamentalDiff (gradPiK i j φ) (phaseSpaceSlice h K hsym t) 1 0 0 0 0 0 0 =
      l2Inner3 φ (timeSlice t (partial4 0 (piK4 h K i j))) := by
    rw [fundamentalDiff_pureTime_piK, one_mul]; congr 1
    simp only [phaseSpaceSlice_fst_k, phaseSpaceSlice_snd_h, symSlice_entry, divField3_def,
      divDivField3_def, SymTensor3Field.trace_def, ← timeSlice_partial4_succ,
      ← timeSlice_laplacianSpace4, ← timeSlice_sum, piH4_def]
    ext x
    by_cases hij : i = j
    · simp [hij, add_apply, sub_apply, smul_apply, timeSlice_apply, smul_eq_mul]; ring
    · simp [hij, timeSlice_apply]
  rw [hrhs]; simpa only [phaseSpaceSlice_snd_k, symSlice_entry] using hder

/-- On `K = extrinsicVar h`, the time derivative of `(phaseSpaceSlice ...).2.h.entry i j` equals
`fundamentalDiff (gradPiH i j φ)` minus `(1/2) l2Inner3 φ (timeSlice t (B^{ij}))`. -/
theorem hasDerivAt_phaseSpaceSlice_piH_onShell (h : MetricPerturbation) (t : ℝ) (i j : Fin 3)
    (φ : 𝓢(Space3, ℝ)) :
    HasDerivAt (fun s : ℝ ↦
        l2Inner3 φ ((phaseSpaceSlice h (extrinsicVar h) (extrinsicVar_symm h) s).2.h.entry i j))
      (fundamentalDiff (gradPiH i j φ)
          (phaseSpaceSlice h (extrinsicVar h) (extrinsicVar_symm h) t) 1 0 0 0 0 0 0 -
        (1 / 2 : ℝ) * l2Inner3 φ (timeSlice t (linearizedBachTensor h i.succ j.succ))) t := by
  have hder := hasDerivAt_l2Inner3_timeSlice φ (piH4 h (extrinsicVar h) i j) t
  have hid := congrArg (timeSlice t) (partial0_piH4_add_ricciAdj_eq_neg_half_bach h i j)
  have hrhs : fundamentalDiff (gradPiH i j φ)
          (phaseSpaceSlice h (extrinsicVar h) (extrinsicVar_symm h) t) 1 0 0 0 0 0 0 -
        (1 / 2 : ℝ) * l2Inner3 φ (timeSlice t (linearizedBachTensor h i.succ j.succ)) =
      l2Inner3 φ (timeSlice t (partial4 0 (piH4 h (extrinsicVar h) i j))) := by
    rw [fundamentalDiff_pureTime_piH, neg_one_mul, spatialRicciAdjoint3_entry,
      ← l2Inner3_smul_right, ← l2Inner3_neg_right, ← l2Inner3_sub_right]
    congr 1
    simp only [phaseSpaceSlice_snd_k, symSlice_entry, divField3_def, divDivField3_def,
      ← timeSlice_partial4_succ, ← timeSlice_laplacianSpace4, ← timeSlice_sum,
      timeSlice_add, timeSlice_sub, timeSlice_smul] at hid ⊢
    have hite : timeSlice t (if i = j then ∑ m : Fin 3, ∑ n : Fin 3,
          partial4 m.succ (partial4 n.succ (piK4 h (extrinsicVar h) m n)) else 0) =
        if i = j then timeSlice t (∑ m : Fin 3, ∑ n : Fin 3,
          partial4 m.succ (partial4 n.succ (piK4 h (extrinsicVar h) m n))) else 0 := by
      split_ifs <;> simp
    rw [hite] at hid; ext x; have hidx := congrArg (· x) hid
    simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul] at hidx ⊢; linarith
  rw [hrhs]; simpa only [phaseSpaceSlice_snd_h, symSlice_entry] using hder

/-- **Main Dynamical Equivalence Theorem**: `h` and `K` satisfy `isFirstClassSurface` (`eq36`)
and the pure-time HJ equations for `h_{ij}` (`eq52`) and `π^{ij}` (`eq54`) on
`phaseSpaceSlice h K hsym` iff `K = extrinsicVar h` and `linearizedBachTensor h = 0` (`eq61`). -/
theorem firstOrderHJ_iff_linearizedBach (h : MetricPerturbation)
    (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ)) (hsym : ∀ i j : Fin 3, K i j = K j i) :
    ((∀ t : ℝ, isFirstClassSurface (phaseSpaceSlice h K hsym t)) ∧
      (∀ (t : ℝ) (i j : Fin 3) (φ : 𝓢(Space3, ℝ)),
        HasDerivAt (fun s : ℝ ↦ l2Inner3 φ ((phaseSpaceSlice h K hsym s).1.h.entry i j))
          (fundamentalDiff (gradH i j φ) (phaseSpaceSlice h K hsym t) 1 0 0 0 0 0 0) t) ∧
      (∀ (t : ℝ) (i j : Fin 3) (φ : 𝓢(Space3, ℝ)),
        HasDerivAt (fun s : ℝ ↦ l2Inner3 φ ((phaseSpaceSlice h K hsym s).2.h.entry i j))
          (fundamentalDiff (gradPiH i j φ) (phaseSpaceSlice h K hsym t) 1 0 0 0 0 0 0) t)) ↔
      (K = extrinsicVar h ∧ ∀ μ ν : Fin 4, linearizedBachTensor h μ ν = 0) := by
  constructor
  · rintro ⟨hfc, hH, hPiH⟩
    have hK : K = extrinsicVar h := (hasDerivAt_phaseSpaceSlice_h_iff h K hsym).mp hH
    subst hK; rcases (isFirstClassSurface_phaseSpaceSlice_iff h).mp hfc with ⟨h00, h0i⟩
    have hij (i j : Fin 3) : linearizedBachTensor h i.succ j.succ = 0 := by
      refine (timeSlice_eq_zero_iff _).mp fun t ↦ ?_
      set φ := timeSlice t (linearizedBachTensor h i.succ j.succ)
      have heq := (hasDerivAt_phaseSpaceSlice_piH_onShell h t i j φ).unique (hPiH t i j φ)
      exact (l2Inner3_self_eq_zero_iff φ).mp (by linarith)
    refine ⟨rfl, fun μ ν ↦ ?_⟩
    refine Fin.cases ?_ (fun i ↦ ?_) μ <;> refine Fin.cases ?_ (fun j ↦ ?_) ν
    · exact h00
    · exact h0i j
    · rw [linearizedBachTensor_symm]; exact h0i i
    · exact hij i j
  · rintro ⟨rfl, hBach⟩
    refine ⟨(isFirstClassSurface_phaseSpaceSlice_iff h).mpr ⟨hBach 0 0, fun i ↦ hBach 0 i.succ⟩,
      fun t i j φ ↦ hasDerivAt_phaseSpaceSlice_h h t i j φ, fun t i j φ ↦ ?_⟩
    simpa [hBach i.succ j.succ] using hasDerivAt_phaseSpaceSlice_piH_onShell h t i j φ

/-- **Variational-HJ Equivalence**: the 3+1 HJ constraint and characteristic equations hold iff
`K = extrinsicVar h` and `h` is a stationary point of `linearizedWeylAction` (`eq03`, `eq61`). -/
theorem firstOrderHJ_iff_firstVariation (h : MetricPerturbation)
    (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ)) (hsym : ∀ i j : Fin 3, K i j = K j i) :
    ((∀ t : ℝ, isFirstClassSurface (phaseSpaceSlice h K hsym t)) ∧
      (∀ (t : ℝ) (i j : Fin 3) (φ : 𝓢(Space3, ℝ)),
        HasDerivAt (fun s : ℝ ↦ l2Inner3 φ ((phaseSpaceSlice h K hsym s).1.h.entry i j))
          (fundamentalDiff (gradH i j φ) (phaseSpaceSlice h K hsym t) 1 0 0 0 0 0 0) t) ∧
      (∀ (t : ℝ) (i j : Fin 3) (φ : 𝓢(Space3, ℝ)),
        HasDerivAt (fun s : ℝ ↦ l2Inner3 φ ((phaseSpaceSlice h K hsym s).2.h.entry i j))
          (fundamentalDiff (gradPiH i j φ) (phaseSpaceSlice h K hsym t) 1 0 0 0 0 0 0) t)) ↔
      (K = extrinsicVar h ∧
        ∀ dh : MetricPerturbation,
          HasDerivAt (fun ε : ℝ ↦ linearizedWeylAction (h + ε • dh)) 0 0) :=
  (firstOrderHJ_iff_linearizedBach h K hsym).trans
    (and_congr_right fun _ ↦ (hasDerivAt_linearizedWeylAction_iff_bach h).symm)

/-- **Complete Pure-Time HJ Equivalence in Trace Gauge (`eq52`–`eq56`, `eq61`)**: when
`∑ m, piKRaw4 h K m m = 0`, all four pure-time HJ equations and `isFirstClassSurface` hold iff
`K = extrinsicVar h` and `linearizedBachTensor h = 0`. -/
theorem pureTimeHJ_iff_linearizedBach_of_traceGauge (h : MetricPerturbation)
    (K : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ)) (hsym : ∀ i j : Fin 3, K i j = K j i)
    (htr : (∑ m : Fin 3, piKRaw4 h K m m) = 0) :
    ((∀ t : ℝ, isFirstClassSurface (phaseSpaceSlice h K hsym t)) ∧
      (∀ (t : ℝ) (i j : Fin 3) (φ : 𝓢(Space3, ℝ)),
        HasDerivAt (fun s : ℝ ↦ l2Inner3 φ ((phaseSpaceSlice h K hsym s).1.h.entry i j))
          (fundamentalDiff (gradH i j φ) (phaseSpaceSlice h K hsym t) 1 0 0 0 0 0 0) t) ∧
      (∀ (t : ℝ) (i j : Fin 3) (φ : 𝓢(Space3, ℝ)),
        HasDerivAt (fun s : ℝ ↦ l2Inner3 φ ((phaseSpaceSlice h K hsym s).1.k.entry i j))
          (fundamentalDiff (gradK i j φ) (phaseSpaceSlice h K hsym t) 1 0 0 0 0 0 0) t) ∧
      (∀ (t : ℝ) (i j : Fin 3) (φ : 𝓢(Space3, ℝ)),
        HasDerivAt (fun s : ℝ ↦ l2Inner3 φ ((phaseSpaceSlice h K hsym s).2.k.entry i j))
          (fundamentalDiff (gradPiK i j φ) (phaseSpaceSlice h K hsym t) 1 0 0 0 0 0 0) t) ∧
      (∀ (t : ℝ) (i j : Fin 3) (φ : 𝓢(Space3, ℝ)),
        HasDerivAt (fun s : ℝ ↦ l2Inner3 φ ((phaseSpaceSlice h K hsym s).2.h.entry i j))
          (fundamentalDiff (gradPiH i j φ) (phaseSpaceSlice h K hsym t) 1 0 0 0 0 0 0) t)) ↔
      (K = extrinsicVar h ∧ ∀ μ ν : Fin 4, linearizedBachTensor h μ ν = 0) := by
  constructor
  · rintro ⟨hfc, hH, _, _, hPiH⟩
    exact (firstOrderHJ_iff_linearizedBach h K hsym).mp ⟨hfc, hH, hPiH⟩
  · intro hb
    rcases (firstOrderHJ_iff_linearizedBach h K hsym).mpr hb with ⟨hfc, hH, hPiH⟩
    exact ⟨hfc, hH, hasDerivAt_phaseSpaceSlice_K_traceGauge h K hsym htr,
      hasDerivAt_phaseSpaceSlice_piK h K hsym, hPiH⟩

private def gaussian4 : 𝓢(Spacetime, ℝ) :=
  (SchwartzMap.gaussian (V := Spacetime) (b := (1 : ℂ)) (by norm_num)).postcompCLM
    Complex.reCLM

private lemma gaussian4_apply (x : Spacetime) : gaussian4 x = Real.exp (-‖x‖ ^ 2) := by
  simp only [gaussian4, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply,
    neg_mul, one_mul, Complex.reCLM_apply]
  have hof : -(‖x‖ ^ 2 : ℂ) = ((-‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hof, ← Complex.ofReal_exp, Complex.ofReal_re]

private lemma partial4_hasDerivAt_line (f : 𝓢(Spacetime, ℝ)) (μ : Fin 4) (x : Spacetime) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • spacetimeBasis μ)) (partial4 μ f x) 0 := by
  rw [partial4_def, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hf : HasFDerivAt (⇑f) (fderiv ℝ (⇑f) x) (x + (0 : ℝ) • spacetimeBasis μ) := by
    rw [zero_smul, add_zero]; exact (f.differentiableAt (x := x)).hasFDerivAt
  have hg : HasDerivAt (fun t : ℝ ↦ x + t • spacetimeBasis μ) ((1 : ℝ) • spacetimeBasis μ) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const (spacetimeBasis μ)).const_add x
  rw [one_smul] at hg
  simpa [Function.comp_def] using hf.comp_hasDerivAt 0 hg

private lemma partial4_gaussian4 (μ : Fin 4) (x : Spacetime) :
    partial4 μ gaussian4 x = -2 * x μ * Real.exp (-‖x‖ ^ 2) := by
  have hd1 := partial4_hasDerivAt_line gaussian4 μ x
  have hnorm (t : ℝ) : ‖x + t • spacetimeBasis μ‖ ^ 2 = ‖x‖ ^ 2 + 2 * x μ * t + t ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    fin_cases μ <;> simp [Fin.sum_univ_four, spacetimeBasis_apply] <;> ring
  have hfun : (fun t : ℝ ↦ gaussian4 (x + t • spacetimeBasis μ)) =
      fun t : ℝ ↦ Real.exp (-(‖x‖ ^ 2 + 2 * x μ * t + t ^ 2)) := by
    ext t; rw [gaussian4_apply, hnorm]
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(‖x‖ ^ 2 + 2 * x μ * t + t ^ 2)))
      (-2 * x μ * Real.exp (-‖x‖ ^ 2)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * x μ * t) (2 * x μ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * x μ)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
      hasDerivAt_pow 2 (0 : ℝ)
    have harg : HasDerivAt (fun t : ℝ ↦ -(‖x‖ ^ 2 + 2 * x μ * t + t ^ 2)) (-2 * x μ) 0 := by
      convert (((hasDerivAt_const (0 : ℝ) (‖x‖ ^ 2)).add h1).add h2).neg using 1; norm_num
    convert harg.exp using 1; simp; ring
  rw [hfun] at hd1; exact hd1.unique hd2

private lemma second_partial4_1_2_gaussian4 :
    partial4 1 (partial4 2 gaussian4) (spacetimeBasis 1 + spacetimeBasis 2) =
      4 * Real.exp (-2) := by
  have hd1 := partial4_hasDerivAt_line (partial4 2 gaussian4) 1
    (spacetimeBasis 1 + spacetimeBasis 2)
  have hnorm2 (u : ℝ) : ‖spacetimeBasis 1 + spacetimeBasis 2 + u • spacetimeBasis 1‖ ^ 2 =
      (1 + u) ^ 2 + 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_four, spacetimeBasis_apply]
  have hfun : (fun u : ℝ ↦ partial4 2 gaussian4
      (spacetimeBasis 1 + spacetimeBasis 2 + u • spacetimeBasis 1)) =
      fun u : ℝ ↦ -2 * Real.exp (-(1 + u) ^ 2 - 1) := by
    ext u; rw [partial4_gaussian4, hnorm2]
    simp [spacetimeBasis_apply, show -((1 + u) ^ 2 + 1) = -(1 + u) ^ 2 - 1 by ring]
  have hd2 : HasDerivAt (fun u : ℝ ↦ -2 * Real.exp (-(1 + u) ^ 2 - 1))
      (4 * Real.exp (-2)) 0 := by
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    have harg : HasDerivAt (fun u : ℝ ↦ -(1 + u) ^ 2 - 1) (-2) 0 := by
      convert ((hlin.pow 2).neg).sub_const (1 : ℝ) using 1; norm_num
    convert (harg.exp).const_mul (-2) using 1; norm_num; ring
  rw [hfun] at hd1; exact hd1.unique hd2

/-- **Non-vacuity of the trace-gauge sector**: there exists a nonzero `h ≠ 0` with nonzero
`extrinsicVar h ≠ 0` satisfying `∑ m, piKRaw4 h (extrinsicVar h) m m = 0`. -/
theorem exists_nontrivial_traceGauge :
    ∃ h : MetricPerturbation,
      h ≠ 0 ∧ extrinsicVar h ≠ 0 ∧ (∑ m : Fin 3, piKRaw4 h (extrinsicVar h) m m) = 0 := by
  let h : MetricPerturbation :=
    { entry := fun μ ν ↦
        if (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0) then partial4 2 gaussian4
        else if (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0) then -partial4 1 gaussian4
        else 0
      symm := fun μ ν ↦ by fin_cases μ <;> fin_cases ν <;> simp }
  have hh0 : h.entry 0 0 = 0 := by simp [h]
  have hhs (i j : Fin 3) : h.entry i.succ j.succ = 0 := by
    fin_cases i <;> fin_cases j <;> simp [h]
  have htr : h.spatialTrace = 0 := by simp [MetricPerturbation.spatialTrace_def, hhs]
  have hric (i j : Fin 3) : spatialRicci h i j = 0 := by simp [spatialRicci_def, hhs, htr]
  have he01 : h.entry 0 1 = partial4 2 gaussian4 := by simp [h]
  have he02 : h.entry 0 2 = -partial4 1 gaussian4 := by simp [h]
  have hne : h ≠ 0 := by
    intro h0
    have hval : h.entry 0 1 (spacetimeBasis 2) = -2 * Real.exp (-1) := by
      rw [he01, partial4_gaussian4, EuclideanSpace.norm_sq_eq]
      simp [spacetimeBasis_apply]
    have hz : h.entry 0 1 (spacetimeBasis 2) = 0 := by rw [h0]; rfl
    linarith [Real.exp_pos (-1)]
  have hKne : extrinsicVar h ≠ 0 := by
    intro h0
    have he1 : h.entry 1 1 = 0 := hhs 0 0
    have hval : extrinsicVar h 0 0 (spacetimeBasis 1 + spacetimeBasis 2) =
        -4 * Real.exp (-2) := by
      rw [extrinsicVar_apply, Fin.succ_zero_eq_one, he1, he01, partial4_zero, zero_apply,
        second_partial4_1_2_gaussian4]; ring
    have hz : extrinsicVar h 0 0 (spacetimeBasis 1 + spacetimeBasis 2) = 0 := by rw [h0]; rfl
    linarith [Real.exp_pos (-2)]
  have hpi : (∑ m : Fin 3, piKRaw4 h (extrinsicVar h) m m) = 0 := by
    simp only [piKRaw4_def, hh0, partial4_zero, smul_zero, add_zero, hric, sub_zero,
      ← partial4_sum]
    have hKtr : (∑ m : Fin 3, extrinsicVar h m m) = 0 := by
      rw [← extrinsicVarTrace_def, extrinsicVarTrace_eq, htr, partial4_zero, smul_zero, zero_sub,
        Fin.sum_univ_three]
      have he03 : h.entry 0 (Fin.succ 2) = 0 := by simp [h]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, he01, he02, he03,
        partial4_neg, partial4_zero, add_zero, neg_eq_zero]
      change partial4 1 (partial4 2 gaussian4) + -partial4 2 (partial4 1 gaussian4) = 0
      rw [partial4_comm 1 2]; exact add_neg_cancel _
    rw [hKtr, partial4_zero]
  exact ⟨h, hne, hKne, hpi⟩

end

end Papers.arxiv_2302_07997

end
