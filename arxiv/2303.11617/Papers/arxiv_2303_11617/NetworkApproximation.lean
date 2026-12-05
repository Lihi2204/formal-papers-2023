module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Magueresse and Santiago Badia, "Adaptive quadratures for nonlinear approximation of
low-dimensional PDEs using smooth neural networks", arXiv:2303.11617,
https://arxiv.org/abs/2303.11617. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2303_11617.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Distance Between Neural Networks with Different Activations

Formalization of the one- and multi-dimensional Stampacchia lemmas, the almost-everywhere
Lipschitz chain rule on `EuclideanSpace ℝ (Fin d)`, and the repaired distance bounds between two
feedforward neural networks `u_ρ = nnRealize Φ hin hout ρ` and `u_σ = nnRealize Φ hin hout σ`
sharing architecture and parameters `Φ : NeuralNetwork.ANN` (`arXiv:2303.11617v1`, Section 5.3
and Section 9.6).

## Main declarations

- **Stampacchia & Lipschitz chain rule**: `stampacchia_1d_null`,
  `ae_deriv_eq_zero_of_preimage_null`, `ae_fderiv_eq_zero_of_preimage_null`,
  `lipschitz_ae_chain_rule`, `ae_abs_mul_fderiv_le_eLpNorm_top`.
- **Matrix `(∞, 1)`-norm & recursive constants**: `matrixInfOneNorm`, `matrixInfOneNorm_nonneg`,
  `row_sum_abs_le_matrixInfOneNorm`, `prop2CTheta`, `prop2C1`, `prop2C2`, `prop2C3`,
  `prop2C1_mono`, `prop2C2_mono`, `prop2C3_mono`.
- **Network perturbation bounds**: `eLpNorm_deriv_le_of_lipschitz`,
  `eLpNorm_deriv_sub_ne_top_of_lipschitz`, `lipschitz_nnRealize`, `prop_nns_pointwise`,
  `prop_nns_coord`, `eLpNorm_gradient_nnRealize_le`, `prop_nns`, `lipschitzWith_tanh`,
  `lipschitzWith_deriv_tanh`, `exists_prop_nns_witness`.

## Source correspondence

- Section 5.3 (`5.decomposition.tex`):
  `prop_nns_pointwise`, `prop_nns_coord`, `prop_nns`.
- Section 9.6 (`9.proofs.tex`): `matrixInfOneNorm`, `prop2CTheta`,
  `prop2C1`, `prop2C2`, `prop2C3`, `nnForward_prop2_layerwise`.

## Formalization Notes

In `arXiv:2303.11617v1` (`5.decomposition.tex` L98–106), `\label{prop:nns}` assumes `σ` is
continuous and almost everywhere differentiable with bounded `σ'`, without assuming `σ` is
Lipschitz continuous (equivalently locally absolutely continuous). Without Lipschitz continuity of
`σ`, multi-layer compositions `σ ∘ u_σ` need not satisfy the almost-everywhere chain rule used in
step *(iii)* of `9.proofs.tex` L157–168, and `‖∇u_σ‖_{L^∞(Ω)}` can be infinite (`= ⊤`); see
`Prop2Counterexample.lean`. Adding `LipschitzWith K_σ σ` (which holds automatically for every
continuous piecewise polynomial interpolant `π_{n, p}[ρ]` used in Section 5) restores the chain
rule and the exact recursive bounds of `9.proofs.tex` L129–168.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_11617

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1D & Multi-Dimensional Stampacchia Lemmas and Lipschitz Chain Rule -/

section StampacchiaAndChainRule

private def stampacchiaPiece (g : ℝ → ℝ) (N : Set ℝ) (m q : ℕ) (k : ℤ) : Set ℝ :=
  {x : ℝ | DifferentiableAt ℝ g x ∧ 2 / ((m : ℝ) + 1) ≤ |deriv g x| ∧
    (∀ y : ℝ, |y - x| ≤ 1 / ((q : ℝ) + 1) →
      |g y - g x - deriv g x * (y - x)| ≤ (1 / ((m : ℝ) + 1)) * |y - x|) ∧
    x ∈ Set.Icc ((k : ℝ) / ((q : ℝ) + 1)) (((k : ℝ) + 1) / ((q : ℝ) + 1)) ∧ g x ∈ N}

private lemma stampacchia_subset_iUnion (g : ℝ → ℝ) (N : Set ℝ) :
    {x : ℝ | DifferentiableAt ℝ g x ∧ deriv g x ≠ 0 ∧ g x ∈ N} ⊆
      ⋃ p : ℕ × ℕ × ℤ, stampacchiaPiece g N p.1 p.2.1 p.2.2 := by
  rintro x ⟨hdiff, hne, hxN⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos (abs_pos.mpr hne) (by norm_num : (0 : ℝ) < 2))
  have hm' : 2 / ((m : ℝ) + 1) ≤ |deriv g x| := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), one_div_mul_eq_div] at hm; linarith
  have hlin : ∀ᶠ y in 𝓝 x,
      |g y - g x - deriv g x * (y - x)| ≤ (1 / ((m : ℝ) + 1)) * |y - x| := by
    filter_upwards [(hdiff.hasDerivAt.isLittleO).bound (by positivity :
      (0 : ℝ) < 1 / ((m : ℝ) + 1))] with y hy
    simpa only [Real.norm_eq_abs, smul_eq_mul, mul_comm (deriv g x)] using hy
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hlin
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hδ
  have hq_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  refine Set.mem_iUnion.mpr ⟨(m, q, ⌊x * ((q : ℝ) + 1)⌋), ?_⟩
  dsimp only
  refine ⟨hdiff, hm', fun y hy ↦ hball y ?_,
    ⟨(div_le_iff₀ hq_pos).mpr (Int.floor_le _),
      (le_div_iff₀ hq_pos).mpr (Int.lt_floor_add_one _).le⟩, hxN⟩
  rw [Metric.mem_ball, Real.dist_eq]; exact hy.trans_lt hq

private lemma stampacchiaPiece_lip {g : ℝ → ℝ} {N : Set ℝ} {m q : ℕ} {k : ℤ}
    {x y : ℝ} (hx : x ∈ stampacchiaPiece g N m q k) (hy : y ∈ stampacchiaPiece g N m q k) :
    |x - y| ≤ ((m : ℝ) + 1) * |g x - g y| := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hxy : |y - x| ≤ 1 / ((q : ℝ) + 1) := by
    have h1 := hx.2.2.2.1; have h2 := hy.2.2.2.1
    have hlen : ((k : ℝ) + 1) / ((q : ℝ) + 1) - (k : ℝ) / ((q : ℝ) + 1) =
        1 / ((q : ℝ) + 1) := by ring
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hlen]
  have herr := hx.2.2.1 y hxy
  have hderiv : 2 / ((m : ℝ) + 1) * |y - x| ≤ |deriv g x * (y - x)| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx.2.1 (abs_nonneg _)
  have htri : |deriv g x * (y - x)| ≤ |g y - g x| + |g y - g x - deriv g x * (y - x)| := by
    simpa [abs_sub_comm] using abs_add_le (g y - g x) (deriv g x * (y - x) - (g y - g x))
  have hlow : (1 / ((m : ℝ) + 1)) * |y - x| ≤ |g y - g x| := by
    have : 2 / ((m : ℝ) + 1) * |y - x| - (1 / ((m : ℝ) + 1)) * |y - x| =
        (1 / ((m : ℝ) + 1)) * |y - x| := by ring
    linarith
  rw [abs_sub_comm x y, abs_sub_comm (g x) (g y)]
  calc |y - x| = ((m : ℝ) + 1) * ((1 / ((m : ℝ) + 1)) * |y - x|) := by field_simp [hm_pos.ne']
    _ ≤ ((m : ℝ) + 1) * |g y - g x| := mul_le_mul_of_nonneg_left hlow hm_pos.le

private lemma volume_stampacchiaPiece {g : ℝ → ℝ} {N : Set ℝ} (hN : volume N = 0)
    (m q : ℕ) (k : ℤ) : volume (stampacchiaPiece g N m q k) = 0 := by
  let A := stampacchiaPiece g N m q k
  refine le_zero_iff.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  rw [zero_add]
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let δ : ℝ := (ε : ℝ) / (2 * ((m : ℝ) + 1))
  have hδ_lt : volume N < ENNReal.ofReal δ := by
    rw [hN]; exact ENNReal.ofReal_pos.mpr (by positivity : 0 < δ)
  obtain ⟨U, hNU, hUopen, hUvol⟩ := Set.exists_isOpen_lt_of_lt N (ENNReal.ofReal δ) hδ_lt
  let 𝒞 : Set (Set ℝ) := {C | ∃ y ∈ U, C = connectedComponentIn U y}
  have hC_open : ∀ C ∈ 𝒞, IsOpen C := by rintro C ⟨y, _, rfl⟩; exact hUopen.connectedComponentIn
  have hC_ne : ∀ C ∈ 𝒞, C.Nonempty := by
    rintro C ⟨y, hy, rfl⟩; exact ⟨y, mem_connectedComponentIn hy⟩
  have hC_disj : 𝒞.PairwiseDisjoint id := by
    rintro C₁ ⟨y₁, _, rfl⟩ C₂ ⟨y₂, _, rfl⟩ hne
    rw [Function.onFun, Set.disjoint_left]; intro z hz₁ hz₂
    exact hne ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm)
  have _ : Countable 𝒞 := (hC_disj.countable_of_isOpen hC_open hC_ne).to_subtype
  have hU_eq : (⋃ C : 𝒞, C.1) = U := by
    ext z; simp only [Set.mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨_, ⟨y, _, rfl⟩, hz⟩ ↦ connectedComponentIn_subset U y hz,
      fun hz ↦ ⟨_, ⟨z, hz, rfl⟩, mem_connectedComponentIn hz⟩⟩
  have hsumU : (∑' C : 𝒞, volume C.1) = volume U := by
    rw [← hU_eq, measure_iUnion (f := fun C : 𝒞 ↦ C.1)
      (fun C₁ C₂ hne ↦ hC_disj C₁.2 C₂.2 (Subtype.coe_ne_coe.mpr hne))
      fun C ↦ (hC_open C.1 C.2).measurableSet]
  have hA_cov : A ⊆ ⋃ C : 𝒞, A ∩ g ⁻¹' C.1 := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨connectedComponentIn U (g x), g x, hNU hx.2.2.2.2, rfl⟩,
      hx, mem_connectedComponentIn (hNU hx.2.2.2.2)⟩
  have hC_bound : ∀ C : 𝒞, volume (A ∩ g ⁻¹' C.1) ≤ 2 * ((m : ℝ≥0∞) + 1) * volume C.1 :=
    fun C ↦ by
      by_cases hne : (A ∩ g ⁻¹' C.1).Nonempty
      · obtain ⟨x₀, hx₀A, hx₀C⟩ := hne
        have hC_ord : C.1.OrdConnected := by
          obtain ⟨y, _, hy⟩ := C.2; exact hy ▸ isPreconnected_connectedComponentIn.ordConnected
        have hvolC_lt : volume C.1 < ⊤ :=
          (measure_mono (by obtain ⟨y, _, hy⟩ := C.2; exact hy ▸ connectedComponentIn_subset U y))
            |>.trans_lt (hUvol.trans_le le_top)
        have hsub : A ∩ g ⁻¹' C.1 ⊆
            Metric.closedBall x₀ (((m : ℝ) + 1) * (volume C.1).toReal) := by
          intro x ⟨hxA, hxC⟩
          rw [Metric.mem_closedBall, Real.dist_eq]
          have hlen : ENNReal.ofReal |g x - g x₀| ≤ volume C.1 := by
            have := measure_mono (μ := volume) (hC_ord.uIcc_subset hxC hx₀C)
            rwa [Real.volume_interval, abs_sub_comm] at this
          have hreal : |g x - g x₀| ≤ (volume C.1).toReal := by
            simpa [abs_nonneg] using ENNReal.toReal_mono hvolC_lt.ne hlen
          exact (stampacchiaPiece_lip hxA hx₀A).trans (mul_le_mul_of_nonneg_left hreal hm_pos.le)
        refine (measure_mono hsub).trans ?_
        rw [Real.volume_closedBall, mul_assoc, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul hm_pos.le, ENNReal.ofReal_ofNat, ENNReal.ofReal_add
            (Nat.cast_nonneg m) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one,
          ENNReal.ofReal_toReal hvolC_lt.ne, ← mul_assoc]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le
  calc volume A ≤ volume (⋃ C : 𝒞, A ∩ g ⁻¹' C.1) := measure_mono hA_cov
    _ ≤ ∑' C : 𝒞, volume (A ∩ g ⁻¹' C.1) := measure_iUnion_le _
    _ ≤ ∑' C : 𝒞, 2 * ((m : ℝ≥0∞) + 1) * volume C.1 :=
        CompleteLattice.summable.tsum_le_tsum hC_bound CompleteLattice.summable
    _ = 2 * ((m : ℝ≥0∞) + 1) * volume U := by rw [ENNReal.tsum_mul_left, hsumU]
    _ ≤ 2 * ((m : ℝ≥0∞) + 1) * ENNReal.ofReal δ :=
        mul_le_mul_of_nonneg_left hUvol.le (by positivity)
    _ = (ε : ℝ≥0∞) := by
        have hcoe : (2 : ℝ≥0∞) * ((m : ℝ≥0∞) + 1) = ENNReal.ofReal (2 * ((m : ℝ) + 1)) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_add
            (Nat.cast_nonneg m) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
        rw [hcoe, ← ENNReal.ofReal_mul (by positivity)]
        dsimp only [δ]; rw [mul_div_cancel₀ (ε : ℝ) (by positivity), ENNReal.ofReal_coe_nnreal]

/-- **One-dimensional Stampacchia lemma**: the set of points where `g : ℝ → ℝ` is differentiable
with nonzero derivative and maps into a Lebesgue-null set `N` has Lebesgue measure zero. -/
theorem stampacchia_1d_null {g : ℝ → ℝ} {N : Set ℝ} (hN : volume N = 0) :
    volume {x : ℝ | DifferentiableAt ℝ g x ∧ deriv g x ≠ 0 ∧ g x ∈ N} = 0 :=
  measure_mono_null (stampacchia_subset_iUnion g N)
    (measure_iUnion_null fun p ↦ volume_stampacchiaPiece hN p.1 p.2.1 p.2.2)

/-- Almost-everywhere consequence of the one-dimensional Stampacchia lemma: if `volume N = 0`,
then at almost every `x` where `g` is differentiable and `g x ∈ N`, `deriv g x = 0`. -/
theorem ae_deriv_eq_zero_of_preimage_null {g : ℝ → ℝ} {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ g x → g x ∈ N → deriv g x = 0 := by
  have h0 := stampacchia_1d_null (g := g) hN
  rw [measure_eq_zero_iff_ae_notMem] at h0
  filter_upwards [h0] with x hx hd hxN; by_contra hne; exact hx ⟨hd, hne, hxN⟩

private def euclidSliceEquiv {m : ℕ} (k : Fin (m + 1)) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ (Fin m → ℝ) × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k).trans MeasurableEquiv.prodComm)

private lemma measurePreserving_euclidSliceEquiv {m : ℕ} (k : Fin (m + 1)) :
    MeasurePreserving (euclidSliceEquiv k) volume (volume.prod volume) := by
  have h1 : MeasurePreserving ((MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k))
      volume (volume.prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).trans
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k)
  have h2 : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) × ℝ)
      (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
  exact h1.trans h2

private lemma euclidSliceEquiv_symm_eq {m : ℕ} (k : Fin (m + 1)) (y : Fin m → ℝ) (t s : ℝ) :
    (euclidSliceEquiv k).symm (y, s) =
      (euclidSliceEquiv k).symm (y, t) + (s - t) • EuclideanSpace.single k (1 : ℝ) := by
  ext j; revert j
  refine k.forall_iff_succAbove.mpr ⟨?_, fun r ↦ ?_⟩
  · change Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) k s y k =
      Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) k t y k +
        (s - t) * Pi.single (M := fun _ : Fin (m + 1) ↦ ℝ) k (1 : ℝ) k
    simp [Fin.insertNth_apply_same]
  · change Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) k s y (k.succAbove r) =
      Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) k t y (k.succAbove r) +
        (s - t) * Pi.single (M := fun _ : Fin (m + 1) ↦ ℝ) k (1 : ℝ) (k.succAbove r)
    simp [Fin.insertNth_apply_succAbove]

private lemma hasDerivAt_euclidSliceEquiv_symm {m : ℕ} (k : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (euclidSliceEquiv k).symm (y, s))
      (EuclideanSpace.single k (1 : ℝ)) t := by
  have heq : (fun s : ℝ ↦ (euclidSliceEquiv k).symm (y, s)) = fun s : ℝ ↦
      (euclidSliceEquiv k).symm (y, t) + (s - t) • EuclideanSpace.single k (1 : ℝ) :=
    funext fun s ↦ euclidSliceEquiv_symm_eq k y t s
  rw [heq]
  simpa using (((hasDerivAt_id t).sub_const t).smul_const
    (EuclideanSpace.single k (1 : ℝ))).const_add ((euclidSliceEquiv k).symm (y, t))

private lemma volume_fderiv_single_ne_zero_preimage_null {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) {M : Set ℝ}
    (hM_meas : MeasurableSet M) (hM_vol : volume M = 0) (k : Fin d) :
    volume {x : EuclideanSpace ℝ (Fin d) |
      DifferentiableAt ℝ g x ∧ fderiv ℝ g x (EuclideanSpace.single k 1) ≠ 0 ∧ g x ∈ M} = 0 := by
  cases d with
  | zero => exact Fin.elim0 k
  | succ m =>
    let B : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
      {x | DifferentiableAt ℝ g x ∧ fderiv ℝ g x (EuclideanSpace.single k 1) ≠ 0 ∧ g x ∈ M}
    have hB_eq : B = ({x | DifferentiableAt ℝ g x} ∩
        (fun x ↦ fderiv ℝ g x (EuclideanSpace.single k 1)) ⁻¹' {(0 : ℝ)}ᶜ) ∩ g ⁻¹' M := by
      ext x; simp [B]; tauto
    have hB_meas : MeasurableSet B := hB_eq ▸
      ((measurableSet_of_differentiableAt ℝ g).inter (isClosed_singleton.isOpen_compl.measurableSet
        |>.preimage (measurable_fderiv_apply_const ℝ g (EuclideanSpace.single k 1)))).inter
        (hM_meas.preimage hg)
    let e := euclidSliceEquiv k
    have hmeas_im : MeasurableSet (e.symm ⁻¹' B) := hB_meas.preimage e.symm.measurable
    have heq_set : e ⁻¹' (e.symm ⁻¹' B) = B := by ext x; simp
    change volume B = 0
    rw [← heq_set, (measurePreserving_euclidSliceEquiv k).measure_preimage
      hmeas_im.nullMeasurableSet]
    refine Measure.measure_prod_null_of_ae_null hmeas_im (ae_of_all volume fun y ↦ ?_)
    let γ : ℝ → ℝ := fun t ↦ g (e.symm (y, t))
    have hsub : Prod.mk y ⁻¹' (e.symm ⁻¹' B) ⊆
        {t : ℝ | DifferentiableAt ℝ γ t ∧ deriv γ t ≠ 0 ∧ γ t ∈ M} := by
      rintro t ⟨hdiff, hne, htM⟩
      have hd : HasDerivAt γ (fderiv ℝ g (e.symm (y, t)) (EuclideanSpace.single k 1)) t :=
        hdiff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_euclidSliceEquiv_symm k y t)
      exact ⟨hd.differentiableAt, hd.deriv.symm ▸ hne, htM⟩
    exact measure_mono_null hsub (stampacchia_1d_null hM_vol)

private lemma euclid_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ k : Fin d, v k • EuclideanSpace.single k (1 : ℝ) := by ext j; simp [Pi.single_apply]

private lemma clm_eq_zero_of_forall_single {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (h : ∀ k : Fin d, L (EuclideanSpace.single k 1) = 0) : L = 0 := by
  ext v; rw [euclid_eq_sum_single v, map_sum]; simp [map_smul, h]

/-- **Multi-dimensional Stampacchia lemma on `EuclideanSpace ℝ (Fin d)`**: for any measurable
`g : EuclideanSpace ℝ (Fin d) → ℝ` and any Lebesgue-null set `N ⊆ ℝ`, at almost every `x` where
`g` is differentiable and `g x ∈ N`, `fderiv ℝ g x = 0`. -/
theorem ae_fderiv_eq_zero_of_preimage_null {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Measurable g) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ g x → g x ∈ N → fderiv ℝ g x = 0 := by
  obtain ⟨M, hNM, hM_meas, hM_vol⟩ := exists_measurable_superset_of_null hN
  have hall : ∀ᵐ x ∂volume, ∀ k : Fin d,
      DifferentiableAt ℝ g x → g x ∈ M → fderiv ℝ g x (EuclideanSpace.single k 1) = 0 := by
    rw [ae_all_iff]; intro k
    have hk := volume_fderiv_single_ne_zero_preimage_null hg hM_meas hM_vol k
    rw [measure_eq_zero_iff_ae_notMem] at hk
    filter_upwards [hk] with x hx hd hxM; by_contra hne; exact hx ⟨hd, hne, hxM⟩
  filter_upwards [hall] with x hx hd hxN
  exact clm_eq_zero_of_forall_single (fderiv ℝ g x) fun k ↦ hx k hd (hNM hxN)

private lemma hasFDerivAt_zero_comp_of_lipschitz {d : ℕ} {σ : ℝ → ℝ} {K_σ : ℝ≥0}
    (hσ : LipschitzWith K_σ σ) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hg : HasFDerivAt g (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x) :
    HasFDerivAt (fun y ↦ σ (g y)) (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hg ⊢
  refine Asymptotics.IsBigO.trans_isLittleO ?_ hg
  rw [Asymptotics.isBigO_iff]
  refine ⟨(K_σ : ℝ), .of_forall fun h ↦ ?_⟩
  simpa [Real.norm_eq_abs, ← dist_eq_norm] using hσ.dist_le_mul (g (x + h)) (g x)

/-- **Almost-everywhere Lipschitz chain rule on `EuclideanSpace ℝ (Fin d)`**: if `σ : ℝ → ℝ` is
`K_σ`-Lipschitz and `g : EuclideanSpace ℝ (Fin d) → ℝ` is `K_g`-Lipschitz, then `σ ∘ g` is
`(K_σ * K_g)`-Lipschitz, differentiable almost everywhere, and satisfies
`fderiv ℝ (fun x ↦ σ (g x)) x = deriv σ (g x) • fderiv ℝ g x` almost everywhere. -/
theorem lipschitz_ae_chain_rule {d : ℕ} {σ : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {K_σ K_g : ℝ≥0} (hσ : LipschitzWith K_σ σ) (hg : LipschitzWith K_g g) :
    LipschitzWith (K_σ * K_g) (fun x ↦ σ (g x)) ∧
      (∀ᵐ x ∂volume, DifferentiableAt ℝ (fun x ↦ σ (g x)) x) ∧
      (∀ᵐ x ∂volume, fderiv ℝ (fun x ↦ σ (g x)) x = deriv σ (g x) • fderiv ℝ g x) := by
  have hE : volume {t : ℝ | ¬ DifferentiableAt ℝ σ t} = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (hσ.ae_differentiableAt.mono fun _ ht hnot ↦ hnot ht)
  have hae : ∀ᵐ x ∂volume,
      HasFDerivAt (fun y ↦ σ (g y)) (deriv σ (g x) • fderiv ℝ g x) x := by
    filter_upwards [hg.ae_differentiableAt,
      ae_fderiv_eq_zero_of_preimage_null hg.continuous.measurable hE] with x hgd hst
    by_cases hσd : DifferentiableAt ℝ σ (g x)
    · exact hσd.hasDerivAt.comp_hasFDerivAt x hgd.hasFDerivAt
    · have hf0 : fderiv ℝ g x = 0 := hst hgd hσd
      simpa [hf0] using hasFDerivAt_zero_comp_of_lipschitz hσ (hf0 ▸ hgd.hasFDerivAt)
  exact ⟨hσ.comp hg, hae.mono fun _ hx ↦ hx.differentiableAt, hae.mono fun _ hx ↦ hx.fderiv⟩

/-- Almost-everywhere product bound via multi-dimensional Stampacchia: if `g` is measurable and
`h : ℝ → ℝ` has finite `L^∞(ℝ)` norm, then at almost every `x` where `g` is differentiable,
`|h (g x) * fderiv ℝ g x v| ≤ (eLpNorm h ⊤ volume).toReal * |fderiv ℝ g x v|` for all `v`. -/
theorem ae_abs_mul_fderiv_le_eLpNorm_top {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Measurable g) {h : ℝ → ℝ} (hh : AEStronglyMeasurable h volume)
    (hfin : eLpNorm h ⊤ volume ≠ ⊤) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ g x → ∀ v : EuclideanSpace ℝ (Fin d),
      |h (g x) * fderiv ℝ g x v| ≤ (eLpNorm h ⊤ volume).toReal * |fderiv ℝ g x v| := by
  let M : ℝ := (eLpNorm h ⊤ volume).toReal
  have hae_le : ∀ᵐ t ∂volume, |h t| ≤ M := by
    have htop : eLpNormEssSup h volume = eLpNorm h ⊤ volume := (eLpNorm_exponent_top hh).symm
    filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := volume)] with t ht
    rw [htop, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal hfin] at ht
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ht
  have hN : volume {t : ℝ | M < |h t|} = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (hae_le.mono fun _ ht hgt ↦ ht.not_gt hgt)
  filter_upwards [ae_fderiv_eq_zero_of_preimage_null hg hN] with x hx hd v
  by_cases hgt : M < |h (g x)|
  · simp [hx hd hgt]
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (not_lt.mp hgt) (abs_nonneg _)

end StampacchiaAndChainRule

/-! ### Matrix `(∞, 1)`-Norm and Recursive Constants -/

section RecursiveConstants

open NeuralNetwork (ANN)

/-- Maximum row `ℓ¹` sum `‖W‖_{∞, 1} = max_i ∑_j |W_{i, j}|` (`0` when `m = 0`). -/
def matrixInfOneNorm {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if hm : 0 < m then
    Finset.univ.sup' (@Finset.univ_nonempty (Fin m) _ ⟨⟨0, hm⟩⟩) fun i ↦ ∑ j : Fin n, |W i j|
  else 0

theorem matrixInfOneNorm_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    matrixInfOneNorm W = if hm : 0 < m then
      Finset.univ.sup' (@Finset.univ_nonempty (Fin m) _ ⟨⟨0, hm⟩⟩) fun i ↦ ∑ j : Fin n, |W i j|
    else 0 := rfl

/-- Every row `ℓ¹` sum of `W` is bounded above by `matrixInfOneNorm W`. -/
theorem row_sum_abs_le_matrixInfOneNorm {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (∑ j : Fin n, |W i j|) ≤ matrixInfOneNorm W := by
  simp only [matrixInfOneNorm_def, i.pos, ↓reduceDIte]
  exact Finset.le_sup' (fun r : Fin m ↦ ∑ j : Fin n, |W r j|) (Finset.mem_univ i)

/-- Nonnegativity of `matrixInfOneNorm`. -/
theorem matrixInfOneNorm_nonneg {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixInfOneNorm W := by
  by_cases hm : 0 < m
  · exact (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
      (row_sum_abs_le_matrixInfOneNorm W ⟨0, hm⟩)
  · simp [matrixInfOneNorm_def, hm]

/-- Layerwise architecture product `C_ϑ^{(k)} = ∏_{r < k} ‖W_r‖_{∞, 1}` along `Φ`. -/
def prop2CTheta (Φ : ANN) : ℕ → ℝ
  | 0 => 1
  | k + 1 => matrixInfOneNorm (Φ.layerAt k).weight * prop2CTheta Φ k

theorem prop2CTheta_zero (Φ : ANN) : prop2CTheta Φ 0 = 1 := rfl
theorem prop2CTheta_succ (Φ : ANN) (k : ℕ) :
    prop2CTheta Φ (k + 1) = matrixInfOneNorm (Φ.layerAt k).weight * prop2CTheta Φ k := rfl

/-- Nonnegativity of `prop2CTheta`. -/
theorem prop2CTheta_nonneg (Φ : ANN) : ∀ k : ℕ, 0 ≤ prop2CTheta Φ k
  | 0 => zero_le_one
  | k + 1 => mul_nonneg (matrixInfOneNorm_nonneg (Φ.layerAt k).weight) (prop2CTheta_nonneg Φ k)

/-- Recursive constant `C_1^{(k)}` bounding `‖u_ρ^{(k)} - u_σ^{(k)}‖_{L^∞}` in terms of
`‖ρ - σ‖_{L^∞(ℝ)}`. -/
def prop2C1 (Φ : ANN) (K_ρ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => if k + 1 < Φ.length then
      matrixInfOneNorm (Φ.layerAt k).weight * prop2C1 Φ K_ρ k * K_ρ + 1
    else matrixInfOneNorm (Φ.layerAt k).weight * prop2C1 Φ K_ρ k

theorem prop2C1_zero (Φ : ANN) (K_ρ : ℝ) : prop2C1 Φ K_ρ 0 = 0 := rfl
theorem prop2C1_succ (Φ : ANN) (K_ρ : ℝ) (k : ℕ) :
    prop2C1 Φ K_ρ (k + 1) = if k + 1 < Φ.length then
      matrixInfOneNorm (Φ.layerAt k).weight * prop2C1 Φ K_ρ k * K_ρ + 1
    else matrixInfOneNorm (Φ.layerAt k).weight * prop2C1 Φ K_ρ k := rfl

/-- Nonnegativity of `prop2C1` for `0 ≤ K_ρ`. -/
theorem prop2C1_nonneg (Φ : ANN) {K_ρ : ℝ} (hK : 0 ≤ K_ρ) : ∀ k : ℕ, 0 ≤ prop2C1 Φ K_ρ k
  | 0 => le_rfl
  | k + 1 => by
    have hc1 := mul_nonneg (matrixInfOneNorm_nonneg (Φ.layerAt k).weight) (prop2C1_nonneg Φ hK k)
    rw [prop2C1_succ]; split_ifs
    · exact add_nonneg (mul_nonneg hc1 hK) zero_le_one
    · exact hc1

/-- Monotonicity of `prop2C1` in the Lipschitz constant `K_ρ ≥ 0`. -/
theorem prop2C1_mono (Φ : ANN) {K₁ K₂ : ℝ} (h0 : 0 ≤ K₁) (hK : K₁ ≤ K₂) :
    ∀ k : ℕ, prop2C1 Φ K₁ k ≤ prop2C1 Φ K₂ k
  | 0 => le_rfl
  | k + 1 => by
    have hc1 := mul_le_mul_of_nonneg_left (prop2C1_mono Φ h0 hK k)
      (matrixInfOneNorm_nonneg (Φ.layerAt k).weight)
    have hc1_0 := mul_nonneg (matrixInfOneNorm_nonneg (Φ.layerAt k).weight) (prop2C1_nonneg Φ h0 k)
    rw [prop2C1_succ, prop2C1_succ]; split_ifs
    · linarith [mul_le_mul hc1 hK h0 (hc1_0.trans hc1)]
    · exact hc1

/-- Recursive constant `C_2^{(k)}` multiplying `‖ρ - σ‖_{L^∞(ℝ)}` in the partial-derivative
perturbation bound. -/
def prop2C2 (Φ : ANN) (K_ρ K_ρ' M_ρ' M_σ' : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => if k + 1 < Φ.length then
      matrixInfOneNorm (Φ.layerAt k).weight * prop2C2 Φ K_ρ K_ρ' M_ρ' M_σ' k * M_ρ' +
        matrixInfOneNorm (Φ.layerAt k).weight * prop2C1 Φ K_ρ k *
          (matrixInfOneNorm (Φ.layerAt k).weight * prop2CTheta Φ k) * K_ρ' * M_σ' ^ k
    else matrixInfOneNorm (Φ.layerAt k).weight * prop2C2 Φ K_ρ K_ρ' M_ρ' M_σ' k

theorem prop2C2_zero (Φ : ANN) (K_ρ K_ρ' M_ρ' M_σ' : ℝ) :
    prop2C2 Φ K_ρ K_ρ' M_ρ' M_σ' 0 = 0 := by simp [prop2C2]

theorem prop2C2_succ (Φ : ANN) (K_ρ K_ρ' M_ρ' M_σ' : ℝ) (k : ℕ) :
    prop2C2 Φ K_ρ K_ρ' M_ρ' M_σ' (k + 1) = if k + 1 < Φ.length then
      matrixInfOneNorm (Φ.layerAt k).weight * prop2C2 Φ K_ρ K_ρ' M_ρ' M_σ' k * M_ρ' +
        matrixInfOneNorm (Φ.layerAt k).weight * prop2C1 Φ K_ρ k *
          (matrixInfOneNorm (Φ.layerAt k).weight * prop2CTheta Φ k) * K_ρ' * M_σ' ^ k
    else matrixInfOneNorm (Φ.layerAt k).weight * prop2C2 Φ K_ρ K_ρ' M_ρ' M_σ' k := by
  simp [prop2C2]

/-- Nonnegativity of `prop2C2` for nonnegative parameters. -/
theorem prop2C2_nonneg (Φ : ANN) {K_ρ K_ρ' M_ρ' M_σ' : ℝ} (hK : 0 ≤ K_ρ) (hK' : 0 ≤ K_ρ')
    (hMρ : 0 ≤ M_ρ') (hMσ : 0 ≤ M_σ') : ∀ k : ℕ, 0 ≤ prop2C2 Φ K_ρ K_ρ' M_ρ' M_σ' k
  | 0 => by rw [prop2C2_zero]
  | k + 1 => by
    have hW := matrixInfOneNorm_nonneg (Φ.layerAt k).weight
    have hc1 := mul_nonneg hW (prop2C1_nonneg Φ hK k)
    have hc2 := mul_nonneg hW (prop2C2_nonneg Φ hK hK' hMρ hMσ k)
    rw [prop2C2_succ]; split_ifs
    · exact add_nonneg (mul_nonneg hc2 hMρ) (mul_nonneg
        (mul_nonneg (mul_nonneg hc1 (mul_nonneg hW (prop2CTheta_nonneg Φ k))) hK')
        (pow_nonneg hMσ k))
    · exact hc2

/-- Monotonicity of `prop2C2` in `(K_ρ, K_ρ', M_ρ', M_σ')` on `[0, ∞)^4`. -/
theorem prop2C2_mono (Φ : ANN) {K₁ K₂ K₁' K₂' Mρ₁ Mρ₂ Mσ₁ Mσ₂ : ℝ}
    (hK0 : 0 ≤ K₁) (hK : K₁ ≤ K₂) (hK'0 : 0 ≤ K₁') (hK' : K₁' ≤ K₂')
    (hMρ0 : 0 ≤ Mρ₁) (hMρ : Mρ₁ ≤ Mρ₂) (hMσ0 : 0 ≤ Mσ₁) (hMσ : Mσ₁ ≤ Mσ₂) :
    ∀ k : ℕ, prop2C2 Φ K₁ K₁' Mρ₁ Mσ₁ k ≤ prop2C2 Φ K₂ K₂' Mρ₂ Mσ₂ k
  | 0 => by rw [prop2C2_zero, prop2C2_zero]
  | k + 1 => by
    have hW := matrixInfOneNorm_nonneg (Φ.layerAt k).weight
    have hc1 := mul_le_mul_of_nonneg_left (prop2C1_mono Φ hK0 hK k) hW
    have hc2 := mul_le_mul_of_nonneg_left (prop2C2_mono Φ hK0 hK hK'0 hK' hMρ0 hMρ hMσ0 hMσ k) hW
    have hc1_0 := mul_nonneg hW (prop2C1_nonneg Φ hK0 k)
    have hc2_0 := mul_nonneg hW (prop2C2_nonneg Φ hK0 hK'0 hMρ0 hMσ0 k)
    have hcθ_0 := mul_nonneg hW (prop2CTheta_nonneg Φ k)
    rw [prop2C2_succ, prop2C2_succ]; split_ifs
    · have h1θ := mul_le_mul_of_nonneg_right hc1 hcθ_0
      have h1θK := mul_le_mul h1θ hK' hK'0 ((mul_nonneg hc1_0 hcθ_0).trans h1θ)
      exact add_le_add (mul_le_mul hc2 hMρ hMρ0 (hc2_0.trans hc2))
        (mul_le_mul h1θK (pow_le_pow_left₀ hMσ0 hMσ k) (pow_nonneg hMσ0 k)
          ((mul_nonneg (mul_nonneg hc1_0 hcθ_0) hK'0).trans h1θK))
    · exact hc2

/-- Recursive constant `C_3^{(k)}` multiplying `‖ρ' - σ'‖_{L^∞(ℝ)}` in the partial-derivative
perturbation bound. -/
def prop2C3 (Φ : ANN) (M_ρ' M_σ' : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => if k + 1 < Φ.length then
      matrixInfOneNorm (Φ.layerAt k).weight * prop2C3 Φ M_ρ' M_σ' k * M_ρ' +
        matrixInfOneNorm (Φ.layerAt k).weight * prop2CTheta Φ k * M_σ' ^ k
    else matrixInfOneNorm (Φ.layerAt k).weight * prop2C3 Φ M_ρ' M_σ' k

theorem prop2C3_zero (Φ : ANN) (M_ρ' M_σ' : ℝ) : prop2C3 Φ M_ρ' M_σ' 0 = 0 := by simp [prop2C3]
theorem prop2C3_succ (Φ : ANN) (M_ρ' M_σ' : ℝ) (k : ℕ) :
    prop2C3 Φ M_ρ' M_σ' (k + 1) = if k + 1 < Φ.length then
      matrixInfOneNorm (Φ.layerAt k).weight * prop2C3 Φ M_ρ' M_σ' k * M_ρ' +
        matrixInfOneNorm (Φ.layerAt k).weight * prop2CTheta Φ k * M_σ' ^ k
    else matrixInfOneNorm (Φ.layerAt k).weight * prop2C3 Φ M_ρ' M_σ' k := by simp [prop2C3]

/-- Nonnegativity of `prop2C3` for nonnegative derivative bounds. -/
theorem prop2C3_nonneg (Φ : ANN) {M_ρ' M_σ' : ℝ} (hMρ : 0 ≤ M_ρ') (hMσ : 0 ≤ M_σ') :
    ∀ k : ℕ, 0 ≤ prop2C3 Φ M_ρ' M_σ' k
  | 0 => by rw [prop2C3_zero]
  | k + 1 => by
    have hW := matrixInfOneNorm_nonneg (Φ.layerAt k).weight
    have hc3 := mul_nonneg hW (prop2C3_nonneg Φ hMρ hMσ k)
    rw [prop2C3_succ]; split_ifs
    · exact add_nonneg (mul_nonneg hc3 hMρ)
        (mul_nonneg (mul_nonneg hW (prop2CTheta_nonneg Φ k)) (pow_nonneg hMσ k))
    · exact hc3

/-- Monotonicity of `prop2C3` in `(M_ρ', M_σ')` on `[0, ∞)^2`. -/
theorem prop2C3_mono (Φ : ANN) {Mρ₁ Mρ₂ Mσ₁ Mσ₂ : ℝ}
    (hMρ0 : 0 ≤ Mρ₁) (hMρ : Mρ₁ ≤ Mρ₂) (hMσ0 : 0 ≤ Mσ₁) (hMσ : Mσ₁ ≤ Mσ₂) :
    ∀ k : ℕ, prop2C3 Φ Mρ₁ Mσ₁ k ≤ prop2C3 Φ Mρ₂ Mσ₂ k
  | 0 => by rw [prop2C3_zero, prop2C3_zero]
  | k + 1 => by
    have hW := matrixInfOneNorm_nonneg (Φ.layerAt k).weight
    have hc3 := mul_le_mul_of_nonneg_left (prop2C3_mono Φ hMρ0 hMρ hMσ0 hMσ k) hW
    have hc3_0 := mul_nonneg hW (prop2C3_nonneg Φ hMρ0 hMσ0 k)
    rw [prop2C3_succ, prop2C3_succ]; split_ifs
    · exact add_le_add (mul_le_mul hc3 hMρ hMρ0 (hc3_0.trans hc3))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hMσ0 hMσ k)
          (mul_nonneg hW (prop2CTheta_nonneg Φ k)))
    · exact hc3

end RecursiveConstants

/-! ### Layerwise Induction and Neural Network Perturbation Bounds -/

section NetworkBounds

open NeuralNetwork (ANN ANNChain AffineLayer castVec)

/-- A `K`-Lipschitz function `f : ℝ → ℝ` has `eLpNorm (deriv f) ⊤ volume ≤ K`. -/
theorem eLpNorm_deriv_le_of_lipschitz {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    eLpNorm (deriv f) ⊤ volume ≤ K := by
  rw [eLpNorm_exponent_top (aestronglyMeasurable_deriv f volume)]
  exact (eLpNormEssSup_le_of_ae_bound (ae_of_all volume fun t ↦ norm_deriv_le_of_lipschitz hf))
    |>.trans_eq ENNReal.ofReal_coe_nnreal

/-- A `K`-Lipschitz function `f : ℝ → ℝ` has finite `L^∞(ℝ)` derivative norm. -/
theorem eLpNorm_deriv_ne_top_of_lipschitz {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    eLpNorm (deriv f) ⊤ volume ≠ ⊤ :=
  ((eLpNorm_deriv_le_of_lipschitz hf).trans_lt ENNReal.coe_lt_top).ne

/-- For Lipschitz `ρ` and `σ`, `deriv ρ - deriv σ` has finite `L^∞(ℝ)` norm. -/
theorem eLpNorm_deriv_sub_ne_top_of_lipschitz {ρ σ : ℝ → ℝ} {K_ρ K_σ : ℝ≥0}
    (hρ : LipschitzWith K_ρ ρ) (hσ : LipschitzWith K_σ σ) :
    eLpNorm (fun t ↦ deriv ρ t - deriv σ t) ⊤ volume ≠ ⊤ := by
  have hm : AEStronglyMeasurable (fun t ↦ deriv ρ t - deriv σ t) volume :=
    (aestronglyMeasurable_deriv ρ volume).sub (aestronglyMeasurable_deriv σ volume)
  rw [eLpNorm_exponent_top hm]
  exact (eLpNormEssSup_lt_top_of_ae_bound (C := (K_ρ : ℝ) + (K_σ : ℝ)) (ae_of_all volume fun t ↦
    (norm_sub_le _ _).trans (add_le_add (norm_deriv_le_of_lipschitz hρ)
      (norm_deriv_le_of_lipschitz hσ)))).ne

private lemma abs_le_toReal_eLpNorm_top_of_continuous {f : ℝ → ℝ} (hf : Continuous f)
    (hfin : eLpNorm f ⊤ volume ≠ ⊤) (t : ℝ) : |f t| ≤ (eLpNorm f ⊤ volume).toReal := by
  by_contra hgt
  let U : Set ℝ := {s : ℝ | (eLpNorm f ⊤ volume).toReal < |f s|}
  have hU_pos : 0 < volume U :=
    (isOpen_lt continuous_const hf.abs).measure_pos volume ⟨t, not_le.mp hgt⟩
  have hae : ∀ᵐ s ∂volume, s ∉ U := by
    have htop := (eLpNorm_exponent_top (μ := volume) hf.aestronglyMeasurable).symm
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with s hs hmem
    rw [htop, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal hfin] at hs
    exact ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hs).not_gt hmem
  exact hU_pos.ne' (measure_eq_zero_iff_ae_notMem.mpr hae)

private lemma lipschitz_affine_coord {d m n : ℕ} (L : AffineLayer m n)
    {u : EuclideanSpace ℝ (Fin d) → Fin m → ℝ} {K : ℝ≥0}
    (hu : ∀ j : Fin m, LipschitzWith K (fun x ↦ u x j)) (i : Fin n) :
    LipschitzWith (Real.toNNReal (matrixInfOneNorm L.weight) * K)
      (fun x ↦ (L.weight.mulVec (u x)) i + L.bias i) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  rw [Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal _ (matrixInfOneNorm_nonneg L.weight),
    add_sub_add_right_eq_sub, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    ← Finset.sum_sub_distrib]
  calc |∑ j : Fin m, (L.weight i j * u x j - L.weight i j * u y j)|
      ≤ ∑ j : Fin m, |L.weight i j * (u x j - u y j)| := by
        simpa [mul_sub] using Finset.abs_sum_le_sum_abs
          (fun j : Fin m ↦ L.weight i j * (u x j - u y j)) Finset.univ
    _ ≤ ∑ j : Fin m, |L.weight i j| * ((K : ℝ) * dist x y) := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left
          (by simpa [Real.dist_eq] using (hu j).dist_le_mul x y) (abs_nonneg _)
    _ = (∑ j : Fin m, |L.weight i j|) * ((K : ℝ) * dist x y) := (Finset.sum_mul ..).symm
    _ ≤ matrixInfOneNorm L.weight * (K : ℝ) * dist x y := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right
          (row_sum_abs_le_matrixInfOneNorm L.weight i) (mul_nonneg K.coe_nonneg dist_nonneg)

private lemma hasFDerivAt_affine_coord {d m n : ℕ} (L : AffineLayer m n)
    {u : EuclideanSpace ℝ (Fin d) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ j : Fin m, DifferentiableAt ℝ (fun z ↦ u z j) x) (i : Fin n) :
    HasFDerivAt (fun z ↦ (L.weight.mulVec (u z)) i + L.bias i)
      (∑ j : Fin m, L.weight i j • fderiv ℝ (fun z ↦ u z j) x) x :=
  ((HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
    (hu j).hasFDerivAt.const_mul (L.weight i j)).add_const (L.bias i)).congr_of_eventuallyEq
    (.of_forall fun z ↦ by simp [Matrix.mulVec, dotProduct, Finset.sum_apply])

private lemma fderiv_affine_coord_apply {d m n : ℕ} (L : AffineLayer m n)
    {u : EuclideanSpace ℝ (Fin d) → Fin m → ℝ} {x v : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ j : Fin m, DifferentiableAt ℝ (fun z ↦ u z j) x) (i : Fin n) :
    fderiv ℝ (fun z ↦ (L.weight.mulVec (u z)) i + L.bias i) x v =
      ∑ j : Fin m, L.weight i j * fderiv ℝ (fun z ↦ u z j) x v := by
  rw [(hasFDerivAt_affine_coord L hu i).fderiv, sum_apply]; simp [smul_apply, smul_eq_mul]

private lemma sum_weight_mul_le {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (i : Fin n)
    {f : Fin m → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ j : Fin m, |f j| ≤ B) :
    |∑ j : Fin m, W i j * f j| ≤ matrixInfOneNorm W * B := by
  calc |∑ j : Fin m, W i j * f j| ≤ ∑ j : Fin m, |W i j * f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin m, |W i j| * B := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf j) (abs_nonneg _)
    _ = (∑ j : Fin m, |W i j|) * B := (Finset.sum_mul ..).symm
    _ ≤ matrixInfOneNorm W * B :=
        mul_le_mul_of_nonneg_right (row_sum_abs_le_matrixInfOneNorm W i) hB

private abbrev euclidForward {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (ρ : ℝ → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin (Φ.dimAt k) → ℝ :=
  nnForward Φ ρ k (castVec hin x.ofLp)

private lemma euclidForward_zero_apply {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (ρ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin (Φ.dimAt 0)) :
    euclidForward Φ hin ρ 0 x i = x ((i.cast Φ.dimAt_zero).cast hin) := by
  simp [euclidForward, nnForward_zero, NeuralNetwork.castVec_apply]

private lemma lipschitz_euclidForward_coord {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    {σ : ℝ → ℝ} {K_σ : ℝ≥0} (hσ : LipschitzWith K_σ σ) :
    ∀ k : ℕ, ∃ L_k : ℝ≥0, ∀ i : Fin (Φ.dimAt k),
      LipschitzWith L_k (fun x ↦ euclidForward Φ hin σ k x i)
  | 0 => ⟨1, fun i ↦ by
      let j : Fin d := (i.cast Φ.dimAt_zero).cast hin
      have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ euclidForward Φ hin σ 0 x i) =
          fun x ↦ x j := funext fun x ↦ euclidForward_zero_apply Φ hin σ x i
      rw [heq]; refine lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ ?_
      have hsq : ‖x j - y j‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖(x - y) r‖) (Finset.mem_univ j)
      have hle : ‖x j - y j‖ ≤ ‖x - y‖ := by
        nlinarith [norm_nonneg (x j - y j), norm_nonneg (x - y)]
      simpa [one_mul] using hle⟩
  | k + 1 => by
    obtain ⟨L_k, hL_k⟩ := lipschitz_euclidForward_coord Φ hin hσ k
    let L_aff := Real.toNNReal (matrixInfOneNorm (Φ.layerAt k).weight) * L_k
    have haff := fun i ↦ lipschitz_affine_coord (Φ.layerAt k) hL_k i
    by_cases hk : k + 1 < Φ.length
    · refine ⟨K_σ * L_aff, fun i ↦ ?_⟩
      have heq : (fun x ↦ euclidForward Φ hin σ (k + 1) x i) = fun x ↦
          σ (((Φ.layerAt k).weight.mulVec (euclidForward Φ hin σ k x)) i + (Φ.layerAt k).bias i) :=
        funext fun x ↦ by simp [euclidForward, nnForward_succ_eq, hk]
      rw [heq]; exact hσ.comp (haff i)
    · refine ⟨L_aff, fun i ↦ ?_⟩
      have heq : (fun x ↦ euclidForward Φ hin σ (k + 1) x i) = fun x ↦
          ((Φ.layerAt k).weight.mulVec (euclidForward Φ hin σ k x)) i + (Φ.layerAt k).bias i :=
        funext fun x ↦ by simp [euclidForward, nnForward_succ_eq, hk]
      rw [heq]; exact haff i

/-- If `σ : ℝ → ℝ` is Lipschitz, then `nnRealize Φ hin hout σ` is globally Lipschitz and
almost everywhere differentiable on `EuclideanSpace ℝ (Fin d)`. -/
theorem lipschitz_nnRealize {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    {σ : ℝ → ℝ} {K_σ : ℝ≥0} (hσ : LipschitzWith K_σ σ) :
    (∃ L : ℝ≥0, LipschitzWith L (nnRealize Φ hin hout σ)) ∧
      (∀ᵐ x ∂volume, DifferentiableAt ℝ (nnRealize Φ hin hout σ) x) := by
  obtain ⟨L, hL⟩ := lipschitz_euclidForward_coord Φ hin hσ Φ.length
  let i₀ : Fin (Φ.dimAt Φ.length) := (0 : Fin 1).cast (hout.symm.trans Φ.dimAt_length.symm)
  have heq : nnRealize Φ hin hout σ = fun x ↦ euclidForward Φ hin σ Φ.length x i₀ :=
    funext fun x ↦ nnRealize_eq_nnForward Φ hin hout σ x
  rw [heq]; exact ⟨⟨L, hL i₀⟩, (hL i₀).ae_differentiableAt⟩

private lemma nnForward_prop2_val_layerwise {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    {ρ σ : ℝ → ℝ} {K_ρ : ℝ≥0} (hρ : LipschitzWith K_ρ ρ) (hσ : Continuous σ)
    (hρσ : eLpNorm (fun t ↦ ρ t - σ t) ⊤ volume ≠ ⊤) :
    ∀ k : ℕ, ∀ x : EuclideanSpace ℝ (Fin d), ∀ i : Fin (Φ.dimAt k),
      |nnForward Φ ρ k (castVec hin x.ofLp) i - nnForward Φ σ k (castVec hin x.ofLp) i| ≤
        prop2C1 Φ K_ρ k * (eLpNorm (fun t ↦ ρ t - σ t) ⊤ volume).toReal := by
  let D₀ := (eLpNorm (fun t ↦ ρ t - σ t) ⊤ volume).toReal
  have hD₀_pt := abs_le_toReal_eLpNorm_top_of_continuous (hρ.continuous.sub hσ) hρσ
  intro k
  induction k with
  | zero =>
    intro x i
    change |euclidForward Φ hin ρ 0 x i - euclidForward Φ hin σ 0 x i| ≤ _
    simp [euclidForward_zero_apply, prop2C1_zero]
  | succ k ih =>
    intro x i
    let vρ : ℝ := ((Φ.layerAt k).weight.mulVec (nnForward Φ ρ k (castVec hin x.ofLp))) i +
      (Φ.layerAt k).bias i
    let vσ : ℝ := ((Φ.layerAt k).weight.mulVec (nnForward Φ σ k (castVec hin x.ofLp))) i +
      (Φ.layerAt k).bias i
    have hv : |vρ - vσ| ≤ (matrixInfOneNorm (Φ.layerAt k).weight * prop2C1 Φ K_ρ k) * D₀ := by
      have hsub : vρ - vσ = ∑ j : Fin (Φ.dimAt k),
          (Φ.layerAt k).weight i j * (nnForward Φ ρ k (castVec hin x.ofLp) j -
            nnForward Φ σ k (castVec hin x.ofLp) j) := by
        simp [vρ, vσ, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, mul_sub]
      rw [hsub]
      exact (sum_weight_mul_le (Φ.layerAt k).weight i
        (mul_nonneg (prop2C1_nonneg Φ K_ρ.coe_nonneg k) ENNReal.toReal_nonneg)
        fun j ↦ ih x j).trans_eq (mul_assoc ..).symm
    rw [nnForward_succ_eq, nnForward_succ_eq, prop2C1_succ]
    split_ifs with hk_lt
    · calc |ρ vρ - σ vσ| ≤ |ρ vρ - ρ vσ| + |ρ vσ - σ vσ| := abs_sub_le (ρ vρ) (ρ vσ) (σ vσ)
        _ ≤ (K_ρ : ℝ) * |vρ - vσ| + D₀ :=
            add_le_add (by simpa [Real.dist_eq] using hρ.dist_le_mul vρ vσ) (hD₀_pt vσ)
        _ ≤ (K_ρ : ℝ) * ((matrixInfOneNorm (Φ.layerAt k).weight * prop2C1 Φ K_ρ k) * D₀) + D₀ :=
            add_le_add (mul_le_mul_of_nonneg_left hv K_ρ.coe_nonneg) le_rfl
        _ = (matrixInfOneNorm (Φ.layerAt k).weight * prop2C1 Φ K_ρ k * (K_ρ : ℝ) + 1) * D₀ := by
            ring
    · exact hv

private lemma nnForward_prop2_grad_layerwise {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    {σ : ℝ → ℝ} {K_σ : ℝ≥0} (hσ : LipschitzWith K_σ σ) :
    let M_σ' := (eLpNorm (deriv σ) ⊤ volume).toReal
    ∀ k ≤ Φ.length, ∀ᵐ x ∂volume, ∀ i : Fin (Φ.dimAt k), ∀ r : Fin d,
      |fderiv ℝ (fun z ↦ nnForward Φ σ k (castVec hin z.ofLp) i) x
          (EuclideanSpace.single r 1)| ≤
        prop2CTheta Φ k * M_σ' ^ min k (Φ.length - 1) := by
  intro M_σ' k hk_le
  have hMσ_fin : eLpNorm (deriv σ) ⊤ volume ≠ ⊤ := eLpNorm_deriv_ne_top_of_lipschitz hσ
  have hMσ_0 : 0 ≤ M_σ' := ENNReal.toReal_nonneg
  induction k with
  | zero =>
    refine ae_of_all volume fun x i r ↦ ?_
    have heqσ : (fun z ↦ nnForward Φ σ 0 (castVec hin z.ofLp) i) =
        EuclideanSpace.proj (𝕜 := ℝ) ((i.cast Φ.dimAt_zero).cast hin) :=
      funext fun z ↦ euclidForward_zero_apply Φ hin σ z i
    rw [heqσ, (EuclideanSpace.proj (𝕜 := ℝ) ((i.cast Φ.dimAt_zero).cast hin)).fderiv]
    simp only [PiLp.proj_apply, PiLp.single_apply, prop2CTheta_zero,
      Nat.zero_min, pow_zero, mul_one]
    split_ifs <;> norm_num
  | succ k ih =>
    have ih_grad := ih (Nat.le_of_succ_le hk_le)
    obtain ⟨Lσ_k, hLσ_k⟩ := lipschitz_euclidForward_coord Φ hin hσ k
    have hae_diff_σ : ∀ᵐ x ∂volume, ∀ j : Fin (Φ.dimAt k),
        DifferentiableAt ℝ (fun z ↦ euclidForward Φ hin σ k z j) x :=
      ae_all_iff.mpr fun j ↦ (hLσ_k j).ae_differentiableAt
    let W := matrixInfOneNorm (Φ.layerAt k).weight
    let cθ := W * prop2CTheta Φ k
    let vσ (i : Fin (Φ.dimAt (k + 1))) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
      ((Φ.layerAt k).weight.mulVec (euclidForward Φ hin σ k z)) i + (Φ.layerAt k).bias i
    have hv_lip_σ : ∀ i, LipschitzWith (Real.toNNReal W * Lσ_k) (vσ i) :=
      fun i ↦ lipschitz_affine_coord (Φ.layerAt k) hLσ_k i
    have hv_grad : ∀ᵐ x ∂volume, ∀ i : Fin (Φ.dimAt (k + 1)), ∀ r : Fin d,
        |fderiv ℝ (vσ i) x (EuclideanSpace.single r 1)| ≤ cθ * M_σ' ^ min k (Φ.length - 1) := by
      filter_upwards [hae_diff_σ, ih_grad] with x hdσ hgrad i r
      rw [fderiv_affine_coord_apply (Φ.layerAt k) hdσ i]
      dsimp only [cθ, W]; rw [mul_assoc]
      exact sum_weight_mul_le (Φ.layerAt k).weight i
        (mul_nonneg (prop2CTheta_nonneg Φ k) (pow_nonneg hMσ_0 _)) fun j ↦ hgrad j r
    by_cases hk_lt : k + 1 < Φ.length
    · have hmin_k : min k (Φ.length - 1) = k := Nat.min_eq_left (by omega)
      have hmin_k1 : min (k + 1) (Φ.length - 1) = k + 1 := Nat.min_eq_left (by omega)
      have heq_σ : ∀ i, (fun z ↦ nnForward Φ σ (k + 1) (castVec hin z.ofLp) i) =
          fun z ↦ σ (vσ i z) := fun i ↦ funext fun z ↦ by
            simp [nnForward_succ_eq, hk_lt, vσ, euclidForward]
      have hchain_σ : ∀ᵐ x ∂volume, ∀ i : Fin (Φ.dimAt (k + 1)),
          fderiv ℝ (fun z ↦ σ (vσ i z)) x = deriv σ (vσ i x) • fderiv ℝ (vσ i) x :=
        ae_all_iff.mpr fun i ↦ (lipschitz_ae_chain_rule hσ (hv_lip_σ i)).2.2
      have hvσ_diff : ∀ᵐ x ∂volume, ∀ i : Fin (Φ.dimAt (k + 1)), DifferentiableAt ℝ (vσ i) x :=
        ae_all_iff.mpr fun i ↦ (hv_lip_σ i).ae_differentiableAt
      have hst_σ : ∀ᵐ x ∂volume, ∀ i : Fin (Φ.dimAt (k + 1)),
          DifferentiableAt ℝ (vσ i) x → ∀ w,
            |deriv σ (vσ i x) * fderiv ℝ (vσ i) x w| ≤ M_σ' * |fderiv ℝ (vσ i) x w| :=
        ae_all_iff.mpr fun i ↦ ae_abs_mul_fderiv_le_eLpNorm_top
          (hv_lip_σ i).continuous.measurable (aestronglyMeasurable_deriv σ volume) hMσ_fin
      filter_upwards [hv_grad, hchain_σ, hvσ_diff, hst_σ] with x hvg hcσ hdσ hst i r
      rw [heq_σ i, hcσ i, smul_apply, smul_eq_mul, prop2CTheta_succ, hmin_k1, pow_succ]
      calc |deriv σ (vσ i x) * fderiv ℝ (vσ i) x (EuclideanSpace.single r 1)|
          ≤ M_σ' * |fderiv ℝ (vσ i) x (EuclideanSpace.single r 1)| := hst i (hdσ i) _
        _ ≤ M_σ' * (cθ * M_σ' ^ k) := mul_le_mul_of_nonneg_left (hmin_k ▸ hvg i r) hMσ_0
        _ = cθ * (M_σ' ^ k * M_σ') := by ring
    · have hmin_eq : min (k + 1) (Φ.length - 1) = min k (Φ.length - 1) := by omega
      have heq_σ : ∀ i, (fun z ↦ nnForward Φ σ (k + 1) (castVec hin z.ofLp) i) = vσ i :=
        fun i ↦ funext fun z ↦ by simp [nnForward_succ_eq, hk_lt, vσ, euclidForward]
      filter_upwards [hv_grad] with x hvg i r
      rw [heq_σ i, prop2CTheta_succ, hmin_eq]; exact hvg i r

/-- Layerwise inductive bounds: for every `k ≤ Φ.length`, the level-`k` forward states of `Φ`
satisfy the coordinatewise value, partial-derivative difference, and `σ`-gradient bounds with
constants `prop2C1`, `prop2C2`, `prop2C3`, and `prop2CTheta`. -/
theorem nnForward_prop2_layerwise {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    {ρ σ : ℝ → ℝ} {K_ρ K_ρ' K_σ : ℝ≥0}
    (hρ : LipschitzWith K_ρ ρ) (hρ' : LipschitzWith K_ρ' (deriv ρ)) (hσ : LipschitzWith K_σ σ)
    (hρσ : eLpNorm (fun t ↦ ρ t - σ t) ⊤ volume ≠ ⊤) :
    let D₀ := (eLpNorm (fun t ↦ ρ t - σ t) ⊤ volume).toReal
    let D₁ := (eLpNorm (fun t ↦ deriv ρ t - deriv σ t) ⊤ volume).toReal
    let M_ρ' := (eLpNorm (deriv ρ) ⊤ volume).toReal
    let M_σ' := (eLpNorm (deriv σ) ⊤ volume).toReal
    ∀ k ≤ Φ.length,
      (∀ x : EuclideanSpace ℝ (Fin d), ∀ i : Fin (Φ.dimAt k),
        |nnForward Φ ρ k (castVec hin x.ofLp) i - nnForward Φ σ k (castVec hin x.ofLp) i| ≤
          prop2C1 Φ K_ρ k * D₀) ∧
      (∀ᵐ x ∂volume, ∀ i : Fin (Φ.dimAt k), ∀ r : Fin d,
        |fderiv ℝ (fun z ↦ nnForward Φ ρ k (castVec hin z.ofLp) i) x (EuclideanSpace.single r 1) -
            fderiv ℝ (fun z ↦ nnForward Φ σ k (castVec hin z.ofLp) i) x
              (EuclideanSpace.single r 1)| ≤
          prop2C2 Φ K_ρ K_ρ' M_ρ' M_σ' k * D₀ + prop2C3 Φ M_ρ' M_σ' k * D₁) ∧
      (∀ᵐ x ∂volume, ∀ i : Fin (Φ.dimAt k), ∀ r : Fin d,
        |fderiv ℝ (fun z ↦ nnForward Φ σ k (castVec hin z.ofLp) i) x
            (EuclideanSpace.single r 1)| ≤
          prop2CTheta Φ k * M_σ' ^ min k (Φ.length - 1)) := by
  intro D₀ D₁ M_ρ' M_σ'
  have hval := nnForward_prop2_val_layerwise Φ hin hρ hσ.continuous hρσ
  have hgrad_all := nnForward_prop2_grad_layerwise Φ hin hσ
  have hMρ_pt := abs_le_toReal_eLpNorm_top_of_continuous hρ'.continuous
    (eLpNorm_deriv_ne_top_of_lipschitz hρ)
  have hD₁_fin := eLpNorm_deriv_sub_ne_top_of_lipschitz hρ hσ
  have hD₀_0 : 0 ≤ D₀ := ENNReal.toReal_nonneg
  have hD₁_0 : 0 ≤ D₁ := ENNReal.toReal_nonneg
  have hMρ_0 : 0 ≤ M_ρ' := ENNReal.toReal_nonneg
  have hMσ_0 : 0 ≤ M_σ' := ENNReal.toReal_nonneg
  intro k hk_le
  refine ⟨hval k, ?_, hgrad_all k hk_le⟩
  induction k with
  | zero =>
    refine ae_of_all volume fun x i r ↦ ?_
    have heqρ : (fun z ↦ nnForward Φ ρ 0 (castVec hin z.ofLp) i) =
        EuclideanSpace.proj (𝕜 := ℝ) ((i.cast Φ.dimAt_zero).cast hin) :=
      funext fun z ↦ euclidForward_zero_apply Φ hin ρ z i
    have heqσ : (fun z ↦ nnForward Φ σ 0 (castVec hin z.ofLp) i) =
        EuclideanSpace.proj (𝕜 := ℝ) ((i.cast Φ.dimAt_zero).cast hin) :=
      funext fun z ↦ euclidForward_zero_apply Φ hin σ z i
    rw [heqρ, heqσ, sub_self, abs_zero]; simp [prop2C2_zero, prop2C3_zero]
  | succ k ih =>
    have ih_diff := ih (Nat.le_of_succ_le hk_le)
    have ih_grad := hgrad_all k (Nat.le_of_succ_le hk_le)
    obtain ⟨Lρ_k, hLρ_k⟩ := lipschitz_euclidForward_coord Φ hin hρ k
    obtain ⟨Lσ_k, hLσ_k⟩ := lipschitz_euclidForward_coord Φ hin hσ k
    have hae_diff_ρ : ∀ᵐ x ∂volume, ∀ j : Fin (Φ.dimAt k),
        DifferentiableAt ℝ (fun z ↦ euclidForward Φ hin ρ k z j) x :=
      ae_all_iff.mpr fun j ↦ (hLρ_k j).ae_differentiableAt
    have hae_diff_σ : ∀ᵐ x ∂volume, ∀ j : Fin (Φ.dimAt k),
        DifferentiableAt ℝ (fun z ↦ euclidForward Φ hin σ k z j) x :=
      ae_all_iff.mpr fun j ↦ (hLσ_k j).ae_differentiableAt
    let W := matrixInfOneNorm (Φ.layerAt k).weight
    let c1 := W * prop2C1 Φ K_ρ k
    let c2 := W * prop2C2 Φ K_ρ K_ρ' M_ρ' M_σ' k
    let c3 := W * prop2C3 Φ M_ρ' M_σ' k
    let cθ := W * prop2CTheta Φ k
    have hc1_0 : 0 ≤ c1 := mul_nonneg (matrixInfOneNorm_nonneg _)
      (prop2C1_nonneg Φ K_ρ.coe_nonneg k)
    let vρ (i : Fin (Φ.dimAt (k + 1))) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
      ((Φ.layerAt k).weight.mulVec (euclidForward Φ hin ρ k z)) i + (Φ.layerAt k).bias i
    let vσ (i : Fin (Φ.dimAt (k + 1))) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
      ((Φ.layerAt k).weight.mulVec (euclidForward Φ hin σ k z)) i + (Φ.layerAt k).bias i
    have hv_lip_ρ := fun i ↦ lipschitz_affine_coord (Φ.layerAt k) hLρ_k i
    have hv_lip_σ := fun i ↦ lipschitz_affine_coord (Φ.layerAt k) hLσ_k i
    have hv_val : ∀ x i, |vρ i x - vσ i x| ≤ c1 * D₀ := fun x i ↦ by
      have hsub : vρ i x - vσ i x = ∑ j : Fin (Φ.dimAt k),
          (Φ.layerAt k).weight i j * (euclidForward Φ hin ρ k x j -
            euclidForward Φ hin σ k x j) := by
        simp [vρ, vσ, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, mul_sub]
      rw [hsub]
      exact (sum_weight_mul_le (Φ.layerAt k).weight i
        (mul_nonneg (prop2C1_nonneg Φ K_ρ.coe_nonneg k) hD₀_0) fun j ↦ hval k x j).trans_eq
        (mul_assoc ..).symm
    have hv_fderiv : ∀ᵐ x ∂volume, ∀ i : Fin (Φ.dimAt (k + 1)), ∀ r : Fin d,
        |fderiv ℝ (vρ i) x (EuclideanSpace.single r 1) -
            fderiv ℝ (vσ i) x (EuclideanSpace.single r 1)| ≤ c2 * D₀ + c3 * D₁ ∧
          |fderiv ℝ (vσ i) x (EuclideanSpace.single r 1)| ≤
            cθ * M_σ' ^ min k (Φ.length - 1) := by
      filter_upwards [hae_diff_ρ, hae_diff_σ, ih_diff, ih_grad] with x hdρ hdσ hdiff hgrad i r
      rw [fderiv_affine_coord_apply (Φ.layerAt k) hdρ i,
        fderiv_affine_coord_apply (Φ.layerAt k) hdσ i, ← Finset.sum_sub_distrib]
      refine ⟨?_, ?_⟩
      · have hbd := sum_weight_mul_le (Φ.layerAt k).weight i
          (add_nonneg (mul_nonneg (prop2C2_nonneg Φ K_ρ.coe_nonneg K_ρ'.coe_nonneg hMρ_0 hMσ_0 k)
            hD₀_0) (mul_nonneg (prop2C3_nonneg Φ hMρ_0 hMσ_0 k) hD₁_0))
          fun j ↦ hdiff j r
        simp only [← mul_sub]
        exact hbd.trans_eq (by dsimp only [c2, c3, W]; ring)
      · have hbd := sum_weight_mul_le (Φ.layerAt k).weight i
          (mul_nonneg (prop2CTheta_nonneg Φ k) (pow_nonneg hMσ_0 _)) fun j ↦ hgrad j r
        exact hbd.trans_eq (by dsimp only [cθ, W]; ring)
    by_cases hk_lt : k + 1 < Φ.length
    · have hmin_k : min k (Φ.length - 1) = k := Nat.min_eq_left (by omega)
      have heq_ρ : ∀ i, (fun z ↦ nnForward Φ ρ (k + 1) (castVec hin z.ofLp) i) =
          fun z ↦ ρ (vρ i z) := fun i ↦ funext fun z ↦ by
            simp [nnForward_succ_eq, hk_lt, vρ, euclidForward]
      have heq_σ : ∀ i, (fun z ↦ nnForward Φ σ (k + 1) (castVec hin z.ofLp) i) =
          fun z ↦ σ (vσ i z) := fun i ↦ funext fun z ↦ by
            simp [nnForward_succ_eq, hk_lt, vσ, euclidForward]
      have hchain_ρ : ∀ᵐ x ∂volume, ∀ i : Fin (Φ.dimAt (k + 1)),
          fderiv ℝ (fun z ↦ ρ (vρ i z)) x = deriv ρ (vρ i x) • fderiv ℝ (vρ i) x :=
        ae_all_iff.mpr fun i ↦ (lipschitz_ae_chain_rule hρ (hv_lip_ρ i)).2.2
      have hchain_σ : ∀ᵐ x ∂volume, ∀ i : Fin (Φ.dimAt (k + 1)),
          fderiv ℝ (fun z ↦ σ (vσ i z)) x = deriv σ (vσ i x) • fderiv ℝ (vσ i) x :=
        ae_all_iff.mpr fun i ↦ (lipschitz_ae_chain_rule hσ (hv_lip_σ i)).2.2
      have hvσ_diff : ∀ᵐ x ∂volume, ∀ i : Fin (Φ.dimAt (k + 1)), DifferentiableAt ℝ (vσ i) x :=
        ae_all_iff.mpr fun i ↦ (hv_lip_σ i).ae_differentiableAt
      have hst_sub := ae_all_iff.mpr fun i ↦ ae_abs_mul_fderiv_le_eLpNorm_top
        (hv_lip_σ i).continuous.measurable
        ((aestronglyMeasurable_deriv ρ volume).sub (aestronglyMeasurable_deriv σ volume)) hD₁_fin
      filter_upwards [hv_fderiv, hchain_ρ, hchain_σ, hvσ_diff, hst_sub]
        with x hvf hcρ hcσ hdσ hsub i r
      rw [heq_ρ i, heq_σ i, hcρ i, hcσ i, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        prop2C2_succ, prop2C3_succ]
      simp only [hk_lt, ↓reduceIte]
      let dρ := fderiv ℝ (vρ i) x (EuclideanSpace.single r 1)
      let dσ := fderiv ℝ (vσ i) x (EuclideanSpace.single r 1)
      have hv2 : |dσ| ≤ cθ * M_σ' ^ k := hmin_k ▸ (hvf i r).2
      have hdecomp : deriv ρ (vρ i x) * dρ - deriv σ (vσ i x) * dσ =
          deriv ρ (vρ i x) * (dρ - dσ) + ((deriv ρ (vρ i x) - deriv ρ (vσ i x)) * dσ +
            (deriv ρ (vσ i x) - deriv σ (vσ i x)) * dσ) := by ring
      have ht1 : |deriv ρ (vρ i x) * (dρ - dσ)| ≤ M_ρ' * (c2 * D₀ + c3 * D₁) := by
        rw [abs_mul]; exact mul_le_mul (hMρ_pt (vρ i x)) (hvf i r).1 (abs_nonneg _) hMρ_0
      have ht2 : |(deriv ρ (vρ i x) - deriv ρ (vσ i x)) * dσ| ≤
          (c1 * cθ * (K_ρ' : ℝ) * M_σ' ^ k) * D₀ := by
        rw [abs_mul]
        have hlip1 : |deriv ρ (vρ i x) - deriv ρ (vσ i x)| ≤ (K_ρ' : ℝ) * |vρ i x - vσ i x| := by
          simpa [Real.dist_eq] using hρ'.dist_le_mul (vρ i x) (vσ i x)
        have hlip' : |deriv ρ (vρ i x) - deriv ρ (vσ i x)| ≤ (K_ρ' : ℝ) * (c1 * D₀) :=
          hlip1.trans (mul_le_mul_of_nonneg_left (hv_val x i) K_ρ'.coe_nonneg)
        calc |deriv ρ (vρ i x) - deriv ρ (vσ i x)| * |dσ|
            ≤ ((K_ρ' : ℝ) * (c1 * D₀)) * (cθ * M_σ' ^ k) := mul_le_mul hlip' hv2 (abs_nonneg _)
                (mul_nonneg K_ρ'.coe_nonneg (mul_nonneg hc1_0 hD₀_0))
          _ = (c1 * cθ * (K_ρ' : ℝ) * M_σ' ^ k) * D₀ := by ring
      have ht3 : |(deriv ρ (vσ i x) - deriv σ (vσ i x)) * dσ| ≤ (cθ * M_σ' ^ k) * D₁ :=
        (hsub i (hdσ i) _).trans ((mul_le_mul_of_nonneg_left hv2 hD₁_0).trans_eq (mul_comm ..))
      rw [hdecomp]
      calc |deriv ρ (vρ i x) * (dρ - dσ) + ((deriv ρ (vρ i x) - deriv ρ (vσ i x)) * dσ +
            (deriv ρ (vσ i x) - deriv σ (vσ i x)) * dσ)|
          ≤ |deriv ρ (vρ i x) * (dρ - dσ)| + (|(deriv ρ (vρ i x) - deriv ρ (vσ i x)) * dσ| +
              |(deriv ρ (vσ i x) - deriv σ (vσ i x)) * dσ|) :=
            (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
        _ ≤ M_ρ' * (c2 * D₀ + c3 * D₁) +
              ((c1 * cθ * (K_ρ' : ℝ) * M_σ' ^ k) * D₀ + (cθ * M_σ' ^ k) * D₁) :=
            add_le_add ht1 (add_le_add ht2 ht3)
        _ = (c2 * M_ρ' + c1 * cθ * (K_ρ' : ℝ) * M_σ' ^ k) * D₀ +
              (c3 * M_ρ' + cθ * M_σ' ^ k) * D₁ := by ring
    · have heq_ρ : ∀ i, (fun z ↦ nnForward Φ ρ (k + 1) (castVec hin z.ofLp) i) = vρ i :=
        fun i ↦ funext fun z ↦ by simp [nnForward_succ_eq, hk_lt, vρ, euclidForward]
      have heq_σ : ∀ i, (fun z ↦ nnForward Φ σ (k + 1) (castVec hin z.ofLp) i) = vσ i :=
        fun i ↦ funext fun z ↦ by simp [nnForward_succ_eq, hk_lt, vσ, euclidForward]
      filter_upwards [hv_fderiv] with x hvf i r
      rw [heq_ρ i, heq_σ i, prop2C2_succ, prop2C3_succ]
      simp only [hk_lt, ↓reduceIte]
      exact (hvf i r).1

private lemma opNorm_le_sqrt_mul_of_single {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hcoord : ∀ j : Fin d, |L (EuclideanSpace.single j 1)| ≤ B) :
    ‖L‖ ≤ Real.sqrt d * B := by
  refine L.opNorm_le_bound (mul_nonneg (Real.sqrt_nonneg _) hB) fun v ↦ ?_
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d ↦ L (EuclideanSpace.single j 1)
  have hLv : L v = ⟪w, v⟫_ℝ := by
    conv_lhs => rw [euclid_eq_sum_single v]
    rw [map_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [w, map_smul, smul_eq_mul]
  have hw_sq : ‖w‖ ^ 2 ≤ (Real.sqrt d * B) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc (∑ j : Fin d, ‖w j‖ ^ 2)
        ≤ ∑ _ : Fin d, B ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          simpa [w, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
      _ = (d : ℝ) * B ^ 2 := by simp
      _ = (Real.sqrt d * B) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hw_le : ‖w‖ ≤ Real.sqrt d * B := by
    nlinarith [norm_nonneg w, mul_nonneg (Real.sqrt_nonneg d) hB]
  rw [Real.norm_eq_abs, hLv]
  exact (abs_real_inner_le_norm w v).trans (mul_le_mul_of_nonneg_right hw_le (norm_nonneg v))

private lemma norm_gradient_sub_eq_norm_fderiv_sub {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient u x - gradient v x‖ = ‖fderiv ℝ u x - fderiv ℝ v x‖ := by
  change ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ u x) -
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ v x)‖ = _
  rw [← map_sub, LinearIsometryEquiv.norm_map]

private lemma norm_gradient_eq_norm_fderiv {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient u x‖ = ‖fderiv ℝ u x‖ := LinearIsometryEquiv.norm_map _ _

/-- **Pointwise neural network perturbation bound**: for `K_ρ`-Lipschitz `ρ` and continuous `σ`
with finite `‖ρ - σ‖_{L^∞(ℝ)}`, `|nnRealize Φ hin hout ρ x - nnRealize Φ hin hout σ x|` is
bounded everywhere on `EuclideanSpace ℝ (Fin d)` by `prop2C1 Φ K_ρ Φ.length * ‖ρ - σ‖_{L^∞(ℝ)}`. -/
theorem prop_nns_pointwise {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    {ρ σ : ℝ → ℝ} {K_ρ : ℝ≥0} (hρ : LipschitzWith K_ρ ρ) (hσ : Continuous σ)
    (hρσ : eLpNorm (fun t ↦ ρ t - σ t) ⊤ volume ≠ ⊤) (x : EuclideanSpace ℝ (Fin d)) :
    |nnRealize Φ hin hout ρ x - nnRealize Φ hin hout σ x| ≤
      prop2C1 Φ K_ρ Φ.length * (eLpNorm (fun t ↦ ρ t - σ t) ⊤ volume).toReal := by
  rw [nnRealize_eq_nnForward, nnRealize_eq_nnForward]
  exact nnForward_prop2_val_layerwise Φ hin hρ hσ hρσ Φ.length x _

/-- **Coordinatewise neural network perturbation bounds**: `L^∞(Ω)` distance bounds on network
values and each partial derivative `∂_j u_ρ - ∂_j u_σ` over any subset `Ω ⊆ ℝ^d`. -/
theorem prop_nns_coord {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {ρ σ : ℝ → ℝ} {K_ρ K_ρ' K_σ : ℝ≥0}
    (hρ : LipschitzWith K_ρ ρ) (hρ' : LipschitzWith K_ρ' (deriv ρ)) (hσ : LipschitzWith K_σ σ)
    (hρσ : eLpNorm (fun t ↦ ρ t - σ t) ⊤ volume ≠ ⊤) :
    let u_ρ := nnRealize Φ hin hout ρ; let u_σ := nnRealize Φ hin hout σ
    let M_ρ' := (eLpNorm (deriv ρ) ⊤ volume).toReal; let M_σ' := (eLpNorm (deriv σ) ⊤ volume).toReal
    let C₁ := prop2C1 Φ K_ρ Φ.length; let C₂ := prop2C2 Φ K_ρ K_ρ' M_ρ' M_σ' Φ.length
    let C₃ := prop2C3 Φ M_ρ' M_σ' Φ.length
    eLpNorm (fun x ↦ u_ρ x - u_σ x) ⊤ (volume.restrict Ω) ≤
        ENNReal.ofReal C₁ * eLpNorm (fun t ↦ ρ t - σ t) ⊤ volume ∧
      ∀ j : Fin d,
        eLpNorm (fun x ↦ fderiv ℝ u_ρ x (EuclideanSpace.single j 1) -
            fderiv ℝ u_σ x (EuclideanSpace.single j 1)) ⊤ (volume.restrict Ω) ≤
          ENNReal.ofReal C₂ * eLpNorm (fun t ↦ ρ t - σ t) ⊤ volume +
            ENNReal.ofReal C₃ * eLpNorm (fun t ↦ deriv ρ t - deriv σ t) ⊤ volume := by
  intro u_ρ u_σ M_ρ' M_σ' C₁ C₂ C₃
  let D₀ := (eLpNorm (fun t ↦ ρ t - σ t) ⊤ volume).toReal
  let D₁ := (eLpNorm (fun t ↦ deriv ρ t - deriv σ t) ⊤ volume).toReal
  have hD₁_fin := eLpNorm_deriv_sub_ne_top_of_lipschitz hρ hσ
  have hC₁_0 : 0 ≤ C₁ := prop2C1_nonneg Φ K_ρ.coe_nonneg Φ.length
  have hC₂_0 : 0 ≤ C₂ := prop2C2_nonneg Φ K_ρ.coe_nonneg K_ρ'.coe_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg Φ.length
  have hC₃_0 : 0 ≤ C₃ := prop2C3_nonneg Φ ENNReal.toReal_nonneg ENNReal.toReal_nonneg Φ.length
  have hlay := nnForward_prop2_layerwise Φ hin hρ hρ' hσ hρσ Φ.length le_rfl
  let i₀ : Fin (Φ.dimAt Φ.length) := (0 : Fin 1).cast (hout.symm.trans Φ.dimAt_length.symm)
  have huρ_eq : u_ρ = fun z ↦ nnForward Φ ρ Φ.length (castVec hin z.ofLp) i₀ :=
    funext fun z ↦ nnRealize_eq_nnForward Φ hin hout ρ z
  have huσ_eq : u_σ = fun z ↦ nnForward Φ σ Φ.length (castVec hin z.ofLp) i₀ :=
    funext fun z ↦ nnRealize_eq_nnForward Φ hin hout σ z
  refine ⟨?_, fun j ↦ ?_⟩
  · have hm : AEStronglyMeasurable (fun x ↦ u_ρ x - u_σ x) (volume.restrict Ω) :=
      ((continuous_nnRealize Φ hin hout hρ.continuous).sub
        (continuous_nnRealize Φ hin hout hσ.continuous)).aestronglyMeasurable
    rw [eLpNorm_exponent_top hm]
    refine (eLpNormEssSup_le_of_ae_bound (C := C₁ * D₀) (ae_of_all _ fun x ↦ ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs]; exact prop_nns_pointwise Φ hin hout hρ hσ.continuous hρσ x
    · rw [ENNReal.ofReal_mul hC₁_0, ENNReal.ofReal_toReal hρσ]
  · have hm : AEStronglyMeasurable
        (fun x ↦ fderiv ℝ u_ρ x (EuclideanSpace.single j 1) -
          fderiv ℝ u_σ x (EuclideanSpace.single j 1)) (volume.restrict Ω) :=
      ((measurable_fderiv_apply_const ℝ u_ρ (EuclideanSpace.single j 1)).sub
        (measurable_fderiv_apply_const ℝ u_σ (EuclideanSpace.single j 1))).aestronglyMeasurable
    rw [eLpNorm_exponent_top hm]
    have hae : ∀ᵐ x ∂(volume.restrict Ω),
        ‖fderiv ℝ u_ρ x (EuclideanSpace.single j 1) -
          fderiv ℝ u_σ x (EuclideanSpace.single j 1)‖ ≤ C₂ * D₀ + C₃ * D₁ := by
      refine ae_restrict_of_ae (hlay.2.1.mono fun x hx ↦ ?_)
      rw [Real.norm_eq_abs, huρ_eq, huσ_eq]; exact hx i₀ j
    refine (eLpNormEssSup_le_of_ae_bound hae).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg hC₂_0 ENNReal.toReal_nonneg)
        (mul_nonneg hC₃_0 ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul hC₂_0, ENNReal.ofReal_mul hC₃_0,
      ENNReal.ofReal_toReal hρσ, ENNReal.ofReal_toReal hD₁_fin]

/-- Explicit `L^∞(Ω)` bound on `‖gradient (nnRealize Φ hin hout σ)‖` for a Lipschitz activation
`σ`, witnessing finiteness in the inductive gradient estimate. -/
theorem eLpNorm_gradient_nnRealize_le {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {σ : ℝ → ℝ} {K_σ : ℝ≥0} (hσ : LipschitzWith K_σ σ) :
    let u_σ := nnRealize Φ hin hout σ
    let M_σ' := (eLpNorm (deriv σ) ⊤ volume).toReal
    eLpNorm (fun x ↦ ‖gradient u_σ x‖) ⊤ (volume.restrict Ω) ≤
      ENNReal.ofReal (Real.sqrt d * (prop2CTheta Φ Φ.length * M_σ' ^ Φ.hiddenLength)) := by
  intro u_σ M_σ'
  have hgrad := nnForward_prop2_grad_layerwise Φ hin hσ Φ.length le_rfl
  let i₀ : Fin (Φ.dimAt Φ.length) := (0 : Fin 1).cast (hout.symm.trans Φ.dimAt_length.symm)
  have huσ_eq : u_σ = fun z ↦ nnForward Φ σ Φ.length (castVec hin z.ofLp) i₀ :=
    funext fun z ↦ nnRealize_eq_nnForward Φ hin hout σ z
  have hmin : min Φ.length (Φ.length - 1) = Φ.hiddenLength := by
    have := Φ.one_le_length; rw [ANN.hiddenLength_def]; omega
  let B := prop2CTheta Φ Φ.length * M_σ' ^ Φ.hiddenLength
  have hB_0 : 0 ≤ B := mul_nonneg (prop2CTheta_nonneg Φ Φ.length)
    (pow_nonneg ENNReal.toReal_nonneg _)
  have hm : AEStronglyMeasurable (fun x ↦ ‖gradient u_σ x‖) (volume.restrict Ω) := by
    simp_rw [norm_gradient_eq_norm_fderiv]
    exact (continuous_norm.measurable.comp (measurable_fderiv ℝ u_σ)).aestronglyMeasurable
  rw [eLpNorm_exponent_top hm]
  refine eLpNormEssSup_le_of_ae_bound (ae_restrict_of_ae (hgrad.mono fun x hx ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_gradient_eq_norm_fderiv]
  refine opNorm_le_sqrt_mul_of_single (fderiv ℝ u_σ x) hB_0 fun j ↦ ?_
  rw [huσ_eq]; dsimp only [B, M_σ']; rw [← hmin]; exact hx i₀ j

/-- **Neural network activation-perturbation theorem**: for `K_ρ`-Lipschitz `ρ` with
`K_ρ'`-Lipschitz derivative `deriv ρ` and `K_σ`-Lipschitz `σ` satisfying
`eLpNorm (ρ - σ) ⊤ volume ≠ ⊤`, `u_ρ = nnRealize Φ hin hout ρ` and
`u_σ = nnRealize Φ hin hout σ` are almost everywhere differentiable, `‖∇u_σ‖_{L^∞(Ω)} < ⊤`, and
both `‖u_ρ - u_σ‖_{L^∞(Ω)}` and `‖∇u_ρ - ∇u_σ‖_{L^∞(Ω)}` (and `‖fderiv ℝ u_ρ - fderiv ℝ u_σ‖`)
satisfy the explicit recursive bounds in terms of `‖ρ - σ‖_{L^∞(ℝ)}` and `‖ρ' - σ'‖_{L^∞(ℝ)}`. -/
theorem prop_nns {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {ρ σ : ℝ → ℝ} {K_ρ K_ρ' K_σ : ℝ≥0}
    (hρ : LipschitzWith K_ρ ρ) (hρ' : LipschitzWith K_ρ' (deriv ρ)) (hσ : LipschitzWith K_σ σ)
    (hρσ : eLpNorm (fun t ↦ ρ t - σ t) ⊤ volume ≠ ⊤) :
    let u_ρ := nnRealize Φ hin hout ρ; let u_σ := nnRealize Φ hin hout σ
    let M_ρ' := (eLpNorm (deriv ρ) ⊤ volume).toReal; let M_σ' := (eLpNorm (deriv σ) ⊤ volume).toReal
    let C₁ := prop2C1 Φ K_ρ Φ.length; let C₂ := prop2C2 Φ K_ρ K_ρ' M_ρ' M_σ' Φ.length
    let C₃ := prop2C3 Φ M_ρ' M_σ' Φ.length
    (∀ᵐ x ∂volume, DifferentiableAt ℝ u_ρ x ∧ DifferentiableAt ℝ u_σ x) ∧
      eLpNorm (fun x ↦ u_ρ x - u_σ x) ⊤ (volume.restrict Ω) ≤
        ENNReal.ofReal C₁ * eLpNorm (fun t ↦ ρ t - σ t) ⊤ volume ∧
      eLpNorm (fun x ↦ ‖fderiv ℝ u_ρ x - fderiv ℝ u_σ x‖) ⊤ (volume.restrict Ω) ≤
        ENNReal.ofReal (Real.sqrt d * C₂) * eLpNorm (fun t ↦ ρ t - σ t) ⊤ volume +
          ENNReal.ofReal (Real.sqrt d * C₃) * eLpNorm (fun t ↦ deriv ρ t - deriv σ t) ⊤ volume ∧
      eLpNorm (fun x ↦ ‖gradient u_ρ x - gradient u_σ x‖) ⊤ (volume.restrict Ω) ≤
        ENNReal.ofReal (Real.sqrt d * C₂) * eLpNorm (fun t ↦ ρ t - σ t) ⊤ volume +
          ENNReal.ofReal (Real.sqrt d * C₃) * eLpNorm (fun t ↦ deriv ρ t - deriv σ t) ⊤ volume ∧
      eLpNorm (fun x ↦ ‖gradient u_σ x‖) ⊤ (volume.restrict Ω) < ⊤ := by
  intro u_ρ u_σ M_ρ' M_σ' C₁ C₂ C₃
  have hdiff : ∀ᵐ x ∂volume, DifferentiableAt ℝ u_ρ x ∧ DifferentiableAt ℝ u_σ x :=
    (lipschitz_nnRealize Φ hin hout hρ).2.and (lipschitz_nnRealize Φ hin hout hσ).2
  have hval := (prop_nns_coord Φ hin hout Ω hρ hρ' hσ hρσ).1
  let D₀ := (eLpNorm (fun t ↦ ρ t - σ t) ⊤ volume).toReal
  let D₁ := (eLpNorm (fun t ↦ deriv ρ t - deriv σ t) ⊤ volume).toReal
  have hD₁_fin := eLpNorm_deriv_sub_ne_top_of_lipschitz hρ hσ
  have hC₂_0 : 0 ≤ C₂ := prop2C2_nonneg Φ K_ρ.coe_nonneg K_ρ'.coe_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg Φ.length
  have hC₃_0 : 0 ≤ C₃ := prop2C3_nonneg Φ ENNReal.toReal_nonneg ENNReal.toReal_nonneg Φ.length
  have hB_0 : 0 ≤ C₂ * D₀ + C₃ * D₁ := add_nonneg (mul_nonneg hC₂_0 ENNReal.toReal_nonneg)
    (mul_nonneg hC₃_0 ENNReal.toReal_nonneg)
  have hlay := nnForward_prop2_layerwise Φ hin hρ hρ' hσ hρσ Φ.length le_rfl
  let i₀ : Fin (Φ.dimAt Φ.length) := (0 : Fin 1).cast (hout.symm.trans Φ.dimAt_length.symm)
  have huρ_eq : u_ρ = fun z ↦ nnForward Φ ρ Φ.length (castVec hin z.ofLp) i₀ :=
    funext fun z ↦ nnRealize_eq_nnForward Φ hin hout ρ z
  have huσ_eq : u_σ = fun z ↦ nnForward Φ σ Φ.length (castVec hin z.ofLp) i₀ :=
    funext fun z ↦ nnRealize_eq_nnForward Φ hin hout σ z
  have hm_fd : AEStronglyMeasurable (fun x ↦ ‖fderiv ℝ u_ρ x - fderiv ℝ u_σ x‖)
      (volume.restrict Ω) :=
    (continuous_norm.measurable.comp
      ((measurable_fderiv ℝ u_ρ).sub (measurable_fderiv ℝ u_σ))).aestronglyMeasurable
  have hfderiv_bd : eLpNorm (fun x ↦ ‖fderiv ℝ u_ρ x - fderiv ℝ u_σ x‖) ⊤ (volume.restrict Ω) ≤
      ENNReal.ofReal (Real.sqrt d * C₂) * eLpNorm (fun t ↦ ρ t - σ t) ⊤ volume +
        ENNReal.ofReal (Real.sqrt d * C₃) * eLpNorm (fun t ↦ deriv ρ t - deriv σ t) ⊤ volume := by
    rw [eLpNorm_exponent_top hm_fd]
    have hae : ∀ᵐ x ∂(volume.restrict Ω),
        ‖‖fderiv ℝ u_ρ x - fderiv ℝ u_σ x‖‖ ≤ Real.sqrt d * (C₂ * D₀ + C₃ * D₁) := by
      refine ae_restrict_of_ae (hlay.2.1.mono fun x hx ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      refine opNorm_le_sqrt_mul_of_single (fderiv ℝ u_ρ x - fderiv ℝ u_σ x) hB_0 fun j ↦ ?_
      rw [sub_apply, huρ_eq, huσ_eq]; exact hx i₀ j
    refine (eLpNormEssSup_le_of_ae_bound hae).trans_eq ?_
    have hrw : Real.sqrt d * (C₂ * D₀ + C₃ * D₁) =
        (Real.sqrt d * C₂) * D₀ + (Real.sqrt d * C₃) * D₁ := by ring
    rw [hrw, ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC₂_0) ENNReal.toReal_nonneg)
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC₃_0) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) hC₂_0),
      ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) hC₃_0),
      ENNReal.ofReal_toReal hρσ, ENNReal.ofReal_toReal hD₁_fin]
  have hgrad_bd : eLpNorm (fun x ↦ ‖gradient u_ρ x - gradient u_σ x‖) ⊤ (volume.restrict Ω) ≤
      ENNReal.ofReal (Real.sqrt d * C₂) * eLpNorm (fun t ↦ ρ t - σ t) ⊤ volume +
        ENNReal.ofReal (Real.sqrt d * C₃) * eLpNorm (fun t ↦ deriv ρ t - deriv σ t) ⊤ volume := by
    simpa only [norm_gradient_sub_eq_norm_fderiv_sub] using hfderiv_bd
  have hgrad_lt : eLpNorm (fun x ↦ ‖gradient u_σ x‖) ⊤ (volume.restrict Ω) < ⊤ :=
    (eLpNorm_gradient_nnRealize_le Φ hin hout Ω hσ).trans_lt ENNReal.ofReal_lt_top
  exact ⟨hdiff, hval, hfderiv_bd, hgrad_bd, hgrad_lt⟩

private lemma hasDerivAt_tanh (t : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hd := ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc).congr_of_eventuallyEq
    (.of_forall Real.tanh_eq_sinh_div_cosh : Real.tanh =ᶠ[𝓝 t] _)
  refine (?_ : (Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2 =
    1 - Real.tanh t ^ 2) ▸ hd
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]; field_simp [hc]

/-- `Real.tanh` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_tanh : LipschitzWith 1 Real.tanh := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hasDerivAt_tanh t).differentiableAt) fun t ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hasDerivAt_tanh t).deriv]
  have h1 := abs_le.mp (Real.abs_tanh_lt_one t).le
  have hsq : 0 ≤ Real.tanh t ^ 2 ∧ Real.tanh t ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith⟩
  rw [abs_of_nonneg (by linarith), NNReal.coe_one]; linarith

/-- `deriv Real.tanh` is `2`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_deriv_tanh : LipschitzWith 2 (deriv Real.tanh) := by
  have hd_eq : deriv Real.tanh = fun t ↦ 1 - Real.tanh t ^ 2 :=
    funext fun t ↦ (hasDerivAt_tanh t).deriv
  rw [hd_eq]
  have hd2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 1 - Real.tanh s ^ 2)
      (-(2 * Real.tanh t * (1 - Real.tanh t ^ 2))) t := fun t ↦ by
    have hpow := ((hasDerivAt_tanh t).pow 2).congr_of_eventuallyEq
      (.of_forall fun s ↦ rfl : (fun s ↦ Real.tanh s ^ 2) =ᶠ[𝓝 t] Real.tanh ^ 2)
    have hsub := ((hasDerivAt_const t (1 : ℝ)).sub hpow).congr_of_eventuallyEq
      (.of_forall fun s ↦ rfl : (fun s ↦ 1 - Real.tanh s ^ 2) =ᶠ[𝓝 t] _)
    exact (by ring : 0 - ↑2 * Real.tanh t ^ (2 - 1) * (1 - Real.tanh t ^ 2) =
      -(2 * Real.tanh t * (1 - Real.tanh t ^ 2))) ▸ hsub
  refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hd2 t).differentiableAt) fun t ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hd2 t).deriv, NNReal.coe_ofNat]
  have h1 := abs_le.mp (Real.abs_tanh_lt_one t).le
  have hsq : 0 ≤ 1 - Real.tanh t ^ 2 ∧ 1 - Real.tanh t ^ 2 ≤ 1 :=
    ⟨by nlinarith, by nlinarith [sq_nonneg (Real.tanh t)]⟩
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg hsq.1]
  nlinarith [abs_nonneg (Real.tanh t), Real.abs_tanh_lt_one t]

/-- Intended-domain non-vacuity witness for `prop_nns`: a depth-2 `[1, 2, 1]` network evaluated
with smooth activation `ρ = Real.tanh` and clamped piecewise-linear activation
`σ(t) = max (-1) (min 1 t)` on `[-1, 1]` satisfies all hypotheses of `prop_nns` with strictly
positive `‖ρ - σ‖_{L^∞(ℝ)}` and finite gradient perturbation bound. -/
theorem exists_prop_nns_witness :
    ∃ (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (ρ σ : ℝ → ℝ) (K_ρ K_ρ' K_σ : ℝ≥0),
      Φ.hiddenLength = 1 ∧ Φ.HasPosDims ∧ ρ = Real.tanh ∧
      LipschitzWith K_ρ ρ ∧ LipschitzWith K_ρ' (deriv ρ) ∧ LipschitzWith K_σ σ ∧
      0 < eLpNorm (fun t ↦ ρ t - σ t) ⊤ volume ∧ eLpNorm (fun t ↦ ρ t - σ t) ⊤ volume ≠ ⊤ ∧
      eLpNorm (fun x ↦ ‖gradient (nnRealize Φ hin hout ρ) x -
        gradient (nnRealize Φ hin hout σ) x‖) ⊤ (volume.restrict unitIntervalEuclid1D) < ⊤ := by
  let L₁ : AffineLayer 1 2 := ⟨Matrix.of fun i _ ↦ if i = 0 then 1 else -1, ![0, 0]⟩
  let L₂ : AffineLayer 2 1 := ⟨Matrix.of fun _ _ ↦ 1, ![0]⟩
  let Φ : ANN := ⟨1, 1, ANNChain.cons L₁ (ANNChain.single L₂)⟩
  let σ : ℝ → ℝ := fun t ↦ max (-1) (min 1 t)
  have hσ : LipschitzWith 1 σ := lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
    dsimp only [σ]; simp only [max_def, min_def]
    split_ifs <;> constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  have hm : AEStronglyMeasurable (fun t ↦ Real.tanh t - σ t) volume :=
    (lipschitzWith_tanh.continuous.sub hσ.continuous).aestronglyMeasurable
  have hfin : eLpNorm (fun t ↦ Real.tanh t - σ t) ⊤ volume ≠ ⊤ := by
    rw [eLpNorm_exponent_top hm]
    refine (eLpNormEssSup_lt_top_of_ae_bound (C := 2) (ae_of_all volume fun t ↦ ?_)).ne
    have h1 := abs_le.mp (Real.abs_tanh_lt_one t).le
    have h2 : -1 ≤ σ t ∧ σ t ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hpos : 0 < eLpNorm (fun t ↦ Real.tanh t - σ t) ⊤ volume := by
    by_contra hle
    have h0 : eLpNorm (fun t ↦ Real.tanh t - σ t) ⊤ volume = 0 := le_zero_iff.mp (not_lt.mp hle)
    have hpt := abs_le_toReal_eLpNorm_top_of_continuous (f := fun t ↦ Real.tanh t - σ t)
      (lipschitzWith_tanh.continuous.sub hσ.continuous) hfin 1
    rw [h0, ENNReal.toReal_zero] at hpt
    have hσ1 : σ 1 = 1 := by simp [σ]
    have ht1 : Real.tanh 1 < 1 := (abs_lt.mp (Real.abs_tanh_lt_one 1)).2
    linarith [abs_sub_comm (Real.tanh 1) (σ 1), le_abs_self (σ 1 - Real.tanh 1)]
  have hmain := prop_nns Φ rfl rfl unitIntervalEuclid1D lipschitzWith_tanh lipschitzWith_deriv_tanh
    hσ hfin
  refine ⟨Φ, rfl, rfl, Real.tanh, σ, 1, 2, 1, rfl, by simp [Φ], rfl, lipschitzWith_tanh,
    lipschitzWith_deriv_tanh, hσ, hpos, hfin, hmain.2.2.2.1.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (eLpNorm_deriv_sub_ne_top_of_lipschitz lipschitzWith_tanh hσ).lt_top⟩)⟩

end NetworkBounds

end Papers.arxiv_2303_11617
