module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Humberto C. F. Lemos, Emmanuel Pereira,
   "Heat Current Properties of a Rotor Chain Type Model with Next-Nearest-Neighbor
   Interactions", arXiv:2309.03328 (v1), https://arxiv.org/abs/2309.03328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03328.Model
public import Papers.arxiv_2309_03328.OrnsteinUhlenbeck
public import Papers.arxiv_2309_03328.OrnsteinUhlenbeckCovariance
public import Papers.arxiv_2309_03328.FluxComputation
public import Papers.arxiv_2309_03328.FluxTimeBrackets
public import Papers.arxiv_2309_03328.FluxW3Brackets
import Papers.arxiv_2309_03328.FluxStationaryLimit
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Time `W₃` Girsanov Covariance Formula

Exact finite-`t` covariance `-⟨Ω_α(φ(t)); ∫₀ᵗ W₃(φ(s)) ds⟩₀ = w3FluxFinite` and the
stationary expression `w3FluxStationary` for `arXiv:2309.03328v1` Section 2.
-/

namespace Papers.arxiv_2309_03328

open MeasureTheory ProbabilityTheory Filter Finset TauCeti TauCeti.Probability
open scoped NNReal Topology Matrix

public section

noncomputable section

section W3Finite

/-- Exact finite-`t` negated covariance `-⟨Ω_α(φ(t)); ∫₀ᵗ W₃(φ(s)) ds⟩₀` expressed via
`w3PairCovBracket`. -/
def w3FluxFinite {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) (t : ℝ≥0) : ℝ :=
  ∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
    (lam α β * lam j l * κ ^ 3 / (4 * ζ j * m j * T j)) *
      ∫ s in (0 : ℝ)..(t : ℝ),
        w3PairCovBracket m κ (ouSameTimeCov m M ζ T t)
          (ouSameTimeCov m M ζ T s.toNNReal) (ouTwoTimeCov m M ζ T t s.toNNReal) α β j l

theorem w3FluxFinite_def {N : ℕ} : (@w3FluxFinite N) = fun m M ζ T lam κ α t ↦
    ∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      (lam α β * lam j l * κ ^ 3 / (4 * ζ j * m j * T j)) *
        ∫ s in (0 : ℝ)..(t : ℝ),
          w3PairCovBracket m κ (ouSameTimeCov m M ζ T t)
            (ouSameTimeCov m M ζ T s.toNNReal) (ouTwoTimeCov m M ζ T t s.toNNReal) α β j l := by
  rfl

@[simp] theorem w3FluxFinite_apply {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) (t : ℝ≥0) : w3FluxFinite m M ζ T lam κ α t =
    ∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      (lam α β * lam j l * κ ^ 3 / (4 * ζ j * m j * T j)) *
        ∫ s in (0 : ℝ)..(t : ℝ),
          w3PairCovBracket m κ (ouSameTimeCov m M ζ T t)
            (ouSameTimeCov m M ζ T s.toNNReal) (ouTwoTimeCov m M ζ T t s.toNNReal) α β j l := by
  rfl

private lemma continuous_girsanovW3_only {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) : Continuous (girsanovW3 m ζ T lam κ) := by
  simp_rw [girsanovW3_def]
  have hq (j : Fin N) : Continuous fun v : PhaseSpace N ↦ posCoord v j := by
    rw [posCoord_def]; exact (continuous_apply (Sum.inl j)).comp (PiLp.continuous_ofLp 2 _)
  have hp (j : Fin N) : Continuous fun v : PhaseSpace N ↦ momCoord v j := by
    rw [momCoord_def]; exact (continuous_apply (Sum.inr j)).comp (PiLp.continuous_ofLp 2 _)
  exact (continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun l _ ↦
    (((continuous_const.mul (hp j)).div_const _).mul
      (Real.continuous_cos.comp (continuous_const.mul ((hq j).sub (hq l))))).mul
      (((hp j).div_const _).sub ((hp l).div_const _))).neg

private lemma abs_girsanovW3_le_quad {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PhaseSpace N,
      |girsanovW3 m ζ T lam κ v| ≤ C * (1 + ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2) := by
  let C : ℝ := ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
    |lam j l * κ ^ 2 / (2 * ζ j * m j * T j)| * (|(m j)⁻¹| + |(m l)⁻¹|)
  refine ⟨C, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity, fun v ↦ ?_⟩
  rw [girsanovW3_apply, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have h1 : |v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)| ≤
      1 + ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2 := by
    have hs : |v.ofLp (Sum.inr j)| ^ 2 ≤ ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2 :=
      Finset.single_le_sum (fun x _ ↦ sq_nonneg |v.ofLp x|) (Finset.mem_univ (Sum.inr j))
    rw [abs_mul]; nlinarith [sq_nonneg |v.ofLp (Sum.inr j)|]
  have h2 : |v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l)| ≤
      1 + ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2 := by
    have hsj : |v.ofLp (Sum.inr j)| ^ 2 ≤ ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2 :=
      Finset.single_le_sum (fun x _ ↦ sq_nonneg |v.ofLp x|) (Finset.mem_univ (Sum.inr j))
    have hsl : |v.ofLp (Sum.inr l)| ^ 2 ≤ ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2 :=
      Finset.single_le_sum (fun x _ ↦ sq_nonneg |v.ofLp x|) (Finset.mem_univ (Sum.inr l))
    rw [abs_mul]; nlinarith [sq_nonneg (|v.ofLp (Sum.inr j)| - |v.ofLp (Sum.inr l)|)]
  have hterm : (lam j l * κ ^ 2 * momCoord v j / (2 * ζ j * m j * T j)) *
      Real.cos (κ * (posCoord v j - posCoord v l)) *
      (momCoord v j / m j - momCoord v l / m l) =
      (lam j l * κ ^ 2 / (2 * ζ j * m j * T j)) *
        Real.cos (κ * (posCoord v j - posCoord v l)) *
        ((m j)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)) -
          (m l)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l))) := by
    simp only [momCoord_apply, div_eq_mul_inv]; ring
  rw [hterm, abs_mul, abs_mul]
  calc |lam j l * κ ^ 2 / (2 * ζ j * m j * T j)| *
        |Real.cos (κ * (posCoord v j - posCoord v l))| *
        |(m j)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)) -
          (m l)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l))|
      ≤ |lam j l * κ ^ 2 / (2 * ζ j * m j * T j)| * 1 *
        (|(m j)⁻¹| * |v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)| +
          |(m l)⁻¹| * |v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l)|) := by
          gcongr
          · exact Real.abs_cos_le_one _
          · simpa only [sub_eq_add_neg, abs_mul, abs_neg] using abs_add_le
              ((m j)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)))
              (-((m l)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l))))
    _ ≤ |lam j l * κ ^ 2 / (2 * ζ j * m j * T j)| *
        (|(m j)⁻¹| * (1 + ∑ x, |v.ofLp x| ^ 2) + |(m l)⁻¹| * (1 + ∑ x, |v.ofLp x| ^ 2)) := by
          rw [mul_one]; gcongr
    _ = _ := by ring

private lemma memLp_w3_term {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsBrownianReal (W j) P)
    (hind : iIndepFun (fun j ω t ↦ W j t ω) P) (c : ℝ) (s : ℝ≥0) (j l : Fin N) (κ : ℝ) :
    MemLp (fun ω ↦ c * ((ouDuhamelProcess m M ζ T W 0 s ω).ofLp (Sum.inr j) *
      ((ouDuhamelProcess m M ζ T W 0 s ω).ofLp (Sum.inr j) / m j -
        (ouDuhamelProcess m M ζ T W 0 s ω).ofLp (Sum.inr l) / m l) *
      Real.cos (κ * ((ouDuhamelProcess m M ζ T W 0 s ω).ofLp (Sum.inl j) -
        (ouDuhamelProcess m M ζ T W 0 s ω).ofLp (Sum.inl l))))) 2 P := by
  have hc : Continuous fun v : PhaseSpace N ↦ c * (v.ofLp (Sum.inr j) *
      (v.ofLp (Sum.inr j) / m j - v.ofLp (Sum.inr l) / m l) *
      Real.cos (κ * (v.ofLp (Sum.inl j) - v.ofLp (Sum.inl l)))) := by
    have hpr (x : Fin N ⊕ Fin N) : Continuous fun v : PhaseSpace N ↦ v.ofLp x :=
      (continuous_apply x).comp (PiLp.continuous_ofLp 2 _)
    exact continuous_const.mul ((((hpr (Sum.inr j)).mul (((hpr (Sum.inr j)).div_const _).sub
      ((hpr (Sum.inr l)).div_const _))).mul (Real.continuous_cos.comp
      (continuous_const.mul ((hpr (Sum.inl j)).sub (hpr (Sum.inl l)))))))
  refine memLp_two_ou_of_bound m M ζ T hW hind hc
    ⟨|c| * (|(m j)⁻¹| + |(m l)⁻¹|), fun v ↦ ?_⟩ s
  have h1 : |v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)| ≤
      1 + ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2 := by
    have hs : |v.ofLp (Sum.inr j)| ^ 2 ≤ ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2 :=
      Finset.single_le_sum (fun x _ ↦ sq_nonneg |v.ofLp x|) (Finset.mem_univ (Sum.inr j))
    rw [abs_mul]; nlinarith [sq_nonneg |v.ofLp (Sum.inr j)|]
  have h2 : |v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l)| ≤
      1 + ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2 := by
    have hsj : |v.ofLp (Sum.inr j)| ^ 2 ≤ ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2 :=
      Finset.single_le_sum (fun x _ ↦ sq_nonneg |v.ofLp x|) (Finset.mem_univ (Sum.inr j))
    have hsl : |v.ofLp (Sum.inr l)| ^ 2 ≤ ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2 :=
      Finset.single_le_sum (fun x _ ↦ sq_nonneg |v.ofLp x|) (Finset.mem_univ (Sum.inr l))
    rw [abs_mul]; nlinarith [sq_nonneg (|v.ofLp (Sum.inr j)| - |v.ofLp (Sum.inr l)|)]
  have heq : c * (v.ofLp (Sum.inr j) * (v.ofLp (Sum.inr j) / m j - v.ofLp (Sum.inr l) / m l) *
      Real.cos (κ * (v.ofLp (Sum.inl j) - v.ofLp (Sum.inl l)))) =
      c * Real.cos (κ * (v.ofLp (Sum.inl j) - v.ofLp (Sum.inl l))) *
      ((m j)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)) -
        (m l)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l))) := by
    simp only [div_eq_mul_inv]; ring
  rw [heq, abs_mul, abs_mul]
  calc |c| * |Real.cos (κ * (v.ofLp (Sum.inl j) - v.ofLp (Sum.inl l)))| *
        |(m j)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)) -
          (m l)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l))|
      ≤ |c| * 1 * (|(m j)⁻¹| * |v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)| +
          |(m l)⁻¹| * |v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l)|) := by
          gcongr
          · exact Real.abs_cos_le_one _
          · simpa only [sub_eq_add_neg, abs_mul, abs_neg] using abs_add_le
              ((m j)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)))
              (-((m l)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l))))
    _ ≤ |c| * (|(m j)⁻¹| * (1 + ∑ x, |v.ofLp x| ^ 2) +
          |(m l)⁻¹| * (1 + ∑ x, |v.ofLp x| ^ 2)) := by
          rw [mul_one]; gcongr
    _ = _ := by ring

/-- Interval integrability of `s ↦ w3PairCovBracket ... (t, s)` on `0..t`. -/
theorem intervalIntegrable_w3PairCovBracket {N : ℕ} (m M ζ T : Fin N → ℝ) (κ : ℝ)
    (α β j l : Fin N) (t : ℝ≥0) :
    IntervalIntegrable (fun s : ℝ ↦
      w3PairCovBracket m κ (ouSameTimeCov m M ζ T t) (ouSameTimeCov m M ζ T s.toNNReal)
        (ouTwoTimeCov m M ζ T t s.toNNReal) α β j l) volume 0 (t : ℝ) := by
  let Fker : ℝ → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := fun s ↦
    NormedSpace.exp (-((t : ℝ) - (s.toNNReal : ℝ)) • driftMatrix m M ζ) *
      ouSameTimeCov m M ζ T s.toNNReal
  have hcont : Continuous fun s : ℝ ↦
      w3PairCovBracket m κ (ouSameTimeCov m M ζ T t) (ouSameTimeCov m M ζ T s.toNNReal)
        (Fker s) α β j l :=
    continuous_w3PairCovBracket_of_cts m κ (Ftt := fun _ ↦ ouSameTimeCov m M ζ T t)
      (fun _ _ ↦ continuous_const) (continuous_ouSameTimeCov_entry_any m M ζ T)
      (continuous_ouKernel_entry m M ζ T t) α β j l
  exact (hcont.intervalIntegrable 0 (t : ℝ)).congr fun s hs ↦ by
    rw [Set.uIoc_of_le t.coe_nonneg] at hs
    have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
    rw [ouTwoTimeCov_apply, ite_eq_left_iff.mpr fun h ↦ absurd hst h]

/-- **Exact finite-`t` `W₃` covariance**:
`-cov[Ω_α(φ(t)), ∫₀ᵗ W₃(φ(s)) ds; P] = w3FluxFinite m M ζ T lam κ α t`. -/
theorem neg_cov_bulkObservableOmega_integral_girsanovW3_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) (hind : iIndepFun (fun j ω t ↦ W j t ω) P)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) (t : ℝ≥0) :
    let φ := ouDuhamelProcess m M ζ T W 0;
    -cov[fun ω ↦ bulkObservableOmega m lam κ α (φ t ω),
        fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), girsanovW3 m ζ T lam κ (φ s.toNNReal ω); P] =
      w3FluxFinite m M ζ T lam κ α t := by
  have := hind.isProbabilityMeasure
  intro φ
  obtain ⟨AΩ, hAΩ0, hAΩ⟩ := abs_bulkObservableOmega_le m lam κ α
  obtain ⟨AW, hAW0, hAW⟩ := abs_girsanovW3_le_quad m ζ T lam κ
  have hOm_mem : MemLp (fun ω ↦ bulkObservableOmega m lam κ α (φ t ω)) 2 P :=
    memLp_two_ou_of_bound m M ζ T hW hind (continuous_bulkObservableOmega m lam κ α) ⟨AΩ, hAΩ⟩ t
  have hY_mem (r : ℝ≥0) : MemLp (fun ω ↦ girsanovW3 m ζ T lam κ (φ r ω)) 2 P :=
    memLp_two_ou_of_bound m M ζ T hW hind (continuous_girsanovW3_only m ζ T lam κ) ⟨AW, hAW⟩ r
  have hY_cont : ∀ᵐ ω ∂P, Continuous fun r : ℝ≥0 ↦ girsanovW3 m ζ T lam κ (φ r ω) := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hW j).cont] with ω hWc
    exact (continuous_girsanovW3_only m ζ T lam κ).comp (continuous_ouDuhamelProcess m M ζ T 0 hWc)
  have hY_sq : Integrable (fun q : ℝ × Ω ↦ (girsanovW3 m ζ T lam κ (φ q.1.toNNReal q.2)) ^ 2)
      ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod P) :=
    integrable_ou_sq_of_quad_bound m M ζ T hW hind t (continuous_girsanovW3_only m ζ T lam κ)
      ⟨AW, hAW0, hAW⟩
  have hXY_int : Integrable (fun q : ℝ × Ω ↦
      bulkObservableOmega m lam κ α (φ t q.2) * girsanovW3 m ζ T lam κ (φ q.1.toNNReal q.2))
      ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod P) :=
    integrable_ou_quad_prod m M ζ T hW hind t (continuous_bulkObservableOmega m lam κ α)
      (continuous_girsanovW3_only m ζ T lam κ) ⟨AΩ, hAΩ0, hAΩ⟩ ⟨AW, hAW0, hAW⟩
  rw [cov_intervalIntegral_right hOm_mem hY_mem hY_cont hY_sq hXY_int]
  have hOm_eq : (fun ω ↦ bulkObservableOmega m lam κ α (φ t ω)) = fun ω ↦
      ∑ β ∈ Finset.univ.filter (α < ·), (lam α β * κ / 2) *
        (((φ t ω).ofLp (Sum.inr α) / m α + (φ t ω).ofLp (Sum.inr β) / m β) *
          Real.sin (κ * ((φ t ω).ofLp (Sum.inl α) - (φ t ω).ofLp (Sum.inl β)))) := by
    ext ω
    simp only [bulkObservableOmega_apply, rightHeatFlux_apply, pairForce_apply, posCoord_apply,
      momCoord_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  have hW3_eq (s : ℝ) : (fun ω ↦ girsanovW3 m ζ T lam κ (φ s.toNNReal ω)) = fun ω ↦
      ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j, -(lam j l * κ ^ 2 / (2 * ζ j * m j * T j)) *
        ((φ s.toNNReal ω).ofLp (Sum.inr j) *
          ((φ s.toNNReal ω).ofLp (Sum.inr j) / m j - (φ s.toNNReal ω).ofLp (Sum.inr l) / m l) *
          Real.cos (κ * ((φ s.toNNReal ω).ofLp (Sum.inl j) -
            (φ s.toNNReal ω).ofLp (Sum.inl l)))) := by
    ext ω
    simp only [girsanovW3_apply, posCoord_apply, momCoord_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hM_Om (β : Fin N) := (memLp_ou_lin2_mul_bounded m M ζ T hW hind (m α)⁻¹ (m β)⁻¹ t t
    (Sum.inr α) (Sum.inr β) (Sum.inl α) (Sum.inl β) κ Real.continuous_sin
    Real.abs_sin_le_one).const_mul (lam α β * κ / 2)
  have hM_W3 (s : ℝ) (j l : Fin N) :
      MemLp (fun ω ↦ -(lam j l * κ ^ 2 / (2 * ζ j * m j * T j)) *
        ((φ s.toNNReal ω).ofLp (Sum.inr j) *
          ((φ s.toNNReal ω).ofLp (Sum.inr j) / m j - (φ s.toNNReal ω).ofLp (Sum.inr l) / m l) *
          Real.cos (κ * ((φ s.toNNReal ω).ofLp (Sum.inl j) -
            (φ s.toNNReal ω).ofLp (Sum.inl l))))) 2 P :=
    memLp_w3_term m M ζ T hW hind (-(lam j l * κ ^ 2 / (2 * ζ j * m j * T j))) s.toNNReal j l κ
  have hcov_s (s : ℝ) : cov[fun ω ↦ bulkObservableOmega m lam κ α (φ t ω),
      fun ω ↦ girsanovW3 m ζ T lam κ (φ s.toNNReal ω); P] =
      -∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
        (lam α β * lam j l * κ ^ 3 / (4 * ζ j * m j * T j)) *
          w3PairCovBracket m κ (ouSameTimeCov m M ζ T t) (ouSameTimeCov m M ζ T s.toNNReal)
            (ouTwoTimeCov m M ζ T t s.toNNReal) α β j l := by
    have hOm_eq' : (fun ω ↦ bulkObservableOmega m lam κ α (φ t ω)) = fun ω ↦
        ∑ β ∈ Finset.univ.filter (α < ·), (lam α β * κ / 2) *
          (((m α)⁻¹ * (φ t ω).ofLp (Sum.inr α) + (m β)⁻¹ * (φ t ω).ofLp (Sum.inr β)) *
            Real.sin (κ * ((φ t ω).ofLp (Sum.inl α) - (φ t ω).ofLp (Sum.inl β)))) := by
      rw [hOm_eq]; ext ω; refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [div_eq_mul_inv]; ring
    rw [hOm_eq', hW3_eq, covariance_fun_sum_fun_sum' (fun β _ ↦ hM_Om β)
      (fun j _ ↦ memLp_finset_sum_fn _ _ fun l _ ↦ hM_W3 s j l), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_fun_sum_right' (fun l _ ↦ hM_W3 s j l) (hM_Om β), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    have h1 : (fun ω ↦ ((m α)⁻¹ * (φ t ω).ofLp (Sum.inr α) +
          (m β)⁻¹ * (φ t ω).ofLp (Sum.inr β)) *
        Real.sin (κ * ((φ t ω).ofLp (Sum.inl α) - (φ t ω).ofLp (Sum.inl β)))) =
        fun ω ↦ ((φ t ω).ofLp (Sum.inr α) / m α + (φ t ω).ofLp (Sum.inr β) / m β) *
          Real.sin (κ * ((φ t ω).ofLp (Sum.inl α) - (φ t ω).ofLp (Sum.inl β))) := by
      ext ω; simp only [div_eq_mul_inv]; ring
    rw [h1, cov_sin_cos_cube_twoTime m M ζ T hW hind κ t s.toNNReal α β j l]; ring
  simp_rw [hcov_s]
  have hint_t (β j l : Fin N) : IntervalIntegrable (fun s : ℝ ↦
      (lam α β * lam j l * κ ^ 3 / (4 * ζ j * m j * T j)) *
        w3PairCovBracket m κ (ouSameTimeCov m M ζ T t) (ouSameTimeCov m M ζ T s.toNNReal)
          (ouTwoTimeCov m M ζ T t s.toNNReal) α β j l) volume 0 (t : ℝ) :=
    (intervalIntegrable_w3PairCovBracket m M ζ T κ α β j l t).const_mul _
  rw [intervalIntegral.integral_neg, neg_neg, intervalIntegral.integral_finsetSum fun β _ ↦
    intervalIntegrable_sum_fn _ fun j _ ↦ intervalIntegrable_sum_fn _ fun l _ ↦ hint_t β j l,
    w3FluxFinite_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    intervalIntegrable_sum_fn _ fun l _ ↦ hint_t β j l]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun l _ ↦ hint_t β j l]
  refine Finset.sum_congr rfl fun l _ ↦ intervalIntegral.integral_const_mul _ _

/-- `nnvolume`-integral form of `neg_cov_bulkObservableOmega_integral_girsanovW3_eq` matching
`GirsanovExpansion`. -/
theorem neg_cov_bulkObservableOmega_setIntegral_girsanovW3_eq {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) (hind : iIndepFun (fun j ω t ↦ W j t ω) P)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) (t : ℝ≥0) :
    let φ := ouDuhamelProcess m M ζ T W 0;
    -cov[fun ω ↦ bulkObservableOmega m lam κ α (φ t ω),
        fun ω ↦ ∫ s in Set.Ioc 0 t, girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume; P] =
      w3FluxFinite m M ζ T lam κ α t := by
  have := hind.isProbabilityMeasure
  intro φ
  have h_ae : (fun ω ↦ ∫ s in Set.Ioc 0 t, girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume) =ᵐ[P]
      fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), girsanovW3 m ζ T lam κ (φ s.toNNReal ω) := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hW j).cont] with ω hWc
    have hcont : Continuous fun s : ℝ≥0 ↦ girsanovW3 m ζ T lam κ (φ s ω) :=
      (continuous_girsanovW3_only m ζ T lam κ).comp (continuous_ouDuhamelProcess m M ζ T 0 hWc)
    exact setIntegral_Ioc_coe_nnvolume_eq hcont t
  rw [covariance_congr_right_ae h_ae]
  exact neg_cov_bulkObservableOmega_integral_girsanovW3_eq m M ζ T hW hind lam κ α t

/-- Stationary `t → ∞` limit of `-⟨Ω_α(φ(t)); ∫₀ᵗ W₃(φ(s)) ds⟩₀`. -/
def w3FluxStationary {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) : ℝ :=
  ∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
    (lam α β * lam j l * κ ^ 3 / (4 * ζ j * m j * T j)) *
      ∫ u in Set.Ioi (0 : ℝ),
        w3PairCovBracket m κ (stationaryCov m M T) (stationaryCov m M T)
          (stationaryLagCov m M ζ T u) α β j l

theorem w3FluxStationary_def {N : ℕ} : (@w3FluxStationary N) = fun m M ζ T lam κ α ↦
    ∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      (lam α β * lam j l * κ ^ 3 / (4 * ζ j * m j * T j)) *
        ∫ u in Set.Ioi (0 : ℝ),
          w3PairCovBracket m κ (stationaryCov m M T) (stationaryCov m M T)
            (stationaryLagCov m M ζ T u) α β j l := by rfl

@[simp] theorem w3FluxStationary_apply {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) : w3FluxStationary m M ζ T lam κ α =
    ∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      (lam α β * lam j l * κ ^ 3 / (4 * ζ j * m j * T j)) *
        ∫ u in Set.Ioi (0 : ℝ),
          w3PairCovBracket m κ (stationaryCov m M T) (stationaryCov m M T)
            (stationaryLagCov m M ζ T u) α β j l := by rfl

end W3Finite

end

end

end Papers.arxiv_2309_03328
