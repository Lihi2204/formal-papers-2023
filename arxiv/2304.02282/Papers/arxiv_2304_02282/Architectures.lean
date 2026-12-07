module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliy A. Es'kin, Danil V. Davydov,
   Ekaterina D. Egorova, Alexey O. Malkhanov, Mikhail A. Akhukov, and Mikhail E. Smorkalov,
   "About optimal loss function for training physics-informed neural networks under respecting
   causality", arXiv:2304.02282, https://arxiv.org/abs/2304.02282. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Physics-Informed Neural Network Architectures and Learning-Rate Schedulers

This module formalizes the neural network architectures, exact spatial-periodicity embeddings,
heterogeneous physical-activation-function (PAF) multilayer perceptrons, and learning-rate
schedules from Vasiliy A. Es'kin, Danil V. Davydov, Ekaterina D. Egorova, Alexey O. Malkhanov,
Mikhail A. Akhukov, and Mikhail E. Smorkalov, *About optimal loss function for training
physics-informed neural networks under respecting causality* (`arXiv:2304.02282v1`):

1. **Fourier feature embedding**: the $(2m+1)$-dimensional trigonometric input
   feature map `fourierFeatureEmbedding`, its smoothness (`ContDiff ℝ k`), exact
   periodicity of arbitrary network compositions and all spatial iterated derivatives
   `iteratedDeriv j`, specialization to spatial period $L = 2$ on $[-1, 1]$, and exact minimal
   period characterization `fourierFeatureEmbedding_eq_iff` for $L > 0$ and $m \ge 1$.
2. **Homogeneous PINN MLP architectures**: dimension-profile predicate
   `IsHomogeneousPINNMLP` built over `NeuralNetwork.ANN`, structural invariants, exact
   parameter count formula, specializations (`IsAllenCahnMLP`, `IsKdVMLP`,
   and `IsPetrovKudrinMLP`) with exact parameter counts (`55169`, `33537`, `21122`),
   smoothness via `NeuralNetwork.ANN.contDiff_realize_tanh`, and non-vacuity inhabitation.
3. **Heterogeneous-activation networks and the 7-layer KdV PAF-MLP**: per-neuron activation
   layers `HeteroLayer`, chains `HeteroANNChain`, embedding of
   homogeneous chains `HeteroANNChain.ofHomogeneous`, analytic properties of
   `sechSq`, the exact 7-layer architecture `KdVPAFMLP` (`[2, 120, 128,
   128, 128, 128, 1]` with `65513` parameters), and exact representability of single solitons and
   sums of up to `10` solitons.
4. **Learning-rate schedulers**: `exponentialLRDecay`, `exponentialLR`,
   and `stepLR`, together with boundary values, monotonicity (`Antitone`), and
   period-stepping laws.

## Main declarations

- **Fourier features**: `fourierFeatureDim`, `fourierFeatureEmbedding`,
  `fourierFeatureEmbedding_zero`, `fourierFeatureEmbedding_cos`,
  `fourierFeatureEmbedding_sin`, `fourierFeatureEmbedding_periodic`,
  `contDiff_fourierFeatureEmbedding`, `periodic_comp_fourierFeatureEmbedding`,
  `periodic_iteratedDeriv_comp_fourierFeatureEmbedding`,
  `fourierFeatureEmbedding_eq_iff`, `minimal_period_fourierFeatureEmbedding`.
- **Homogeneous PINN MLPs**: `IsHomogeneousPINNMLP`, `IsAllenCahnMLP`,
  `IsKdVMLP`, `IsPetrovKudrinMLP`,
  `IsHomogeneousPINNMLP.inDim_eq`, `IsHomogeneousPINNMLP.outDim_eq`,
  `IsHomogeneousPINNMLP.length_eq`, `IsHomogeneousPINNMLP.hiddenLength_eq`,
  `IsHomogeneousPINNMLP.paramCount_eq`, `exists_isHomogeneousPINNMLP`.
- **Heterogeneous networks & KdV PAF-MLP**: `HeteroLayer`, `HeteroANNChain`,
  `HeteroANNChain.ofHomogeneous`, `sechSq`, `KdVPAFMLP`,
  `KdVPAFMLP.toHeteroANNChain`, `KdVPAFMLP.realize`,
  `KdVPAFMLP.dims_eq`, `KdVPAFMLP.paramCount_eq`,
  `KdVPAFMLP.contDiff_realize`, `exists_kdvPAFMLP_realize_soliton`,
  `exists_kdvPAFMLP_realize_sum_solitons`.
- **Learning-rate schedulers**: `exponentialLRDecay`, `exponentialLR`,
  `stepLR`, `exponentialLR_zero`, `exponentialLR_end`,
  `exponentialLR_antitone`, `stepLR_zero`, `stepLR_antitone`,
  `stepLR_add_period`.

## Source correspondence

From `Eskin_PINN_2023.tex`:

- Section 3.6, Eq. (60): `fourierFeatureDim`, `fourierFeatureEmbedding`,
  `fourierFeatureEmbedding_periodic`, `contDiff_fourierFeatureEmbedding`,
  `periodic_comp_fourierFeatureEmbedding`, `periodic_iteratedDeriv_comp_fourierFeatureEmbedding`,
  `fourierFeatureEmbedding_eq_iff`, `minimal_period_fourierFeatureEmbedding`.
- Section 4.1, Section 4.2, Section 4.3, Table 6:
  `IsHomogeneousPINNMLP`, `IsAllenCahnMLP`, `IsKdVMLP`, `IsPetrovKudrinMLP`,
  `IsHomogeneousPINNMLP.paramCount_eq`, `IsAllenCahnMLP.paramCount_eq_twenty`,
  `IsHomogeneousPINNMLP.kdvRaw_paramCount_eq`, `IsPetrovKudrinMLP.paramCount_eq`,
  `exists_isHomogeneousPINNMLP`.
- Section 4.2.2 (Eq. (74), items 1–7), Table 6: `HeteroLayer`, `HeteroANNChain`, `sechSq`,
  `KdVPAFMLP`, `KdVPAFMLP.dims_eq`, `KdVPAFMLP.paramCount_eq`, `KdVPAFMLP.contDiff_realize`,
  `exists_kdvPAFMLP_realize_soliton`, `exists_kdvPAFMLP_realize_sum_solitons`.
- Appendix B Table 5: `exponentialLRDecay`, `exponentialLR`, `stepLR`, `exponentialLR_zero`,
  `exponentialLR_end`, `exponentialLR_antitone`, `stepLR_zero`, `stepLR_antitone`,
  `stepLR_add_period`.

## Formalization Notes

None. (For $m = 0$, Eq. (60) is constant `1`, so minimal-period characterization requires
$m \ge 1$ and $L > 0$; see `fourierFeatureEmbedding_eq_iff`.)
-/

public section

namespace Papers.arxiv_2304_02282

/-! ### 1. Fourier Feature Embedding -/

section FourierFeatureEmbedding

/-- Dimension `2 * m + 1` of the Fourier feature embedding with `m` harmonics. -/
def fourierFeatureDim (m : ℕ) : ℕ := 2 * m + 1

lemma fourierFeatureDim_def (m : ℕ) : fourierFeatureDim m = 2 * m + 1 := by rfl

/-- Fourier feature embedding `v(x) ∈ ℝ^(2 * m + 1)` with period parameter `L` and `m`
harmonics, mapping `0 ↦ 1`, `2 * j + 1 ↦ cos ((j + 1) * (2 * π / L) * x)`, and
`2 * j + 2 ↦ sin ((j + 1) * (2 * π / L) * x)`. -/
noncomputable def fourierFeatureEmbedding (L : ℝ) (m : ℕ) (x : ℝ) : Fin (2 * m + 1) → ℝ :=
  fun i ↦ match i.1 with
  | 0 => 1
  | n + 1 =>
    let k : ℝ := ((n / 2 : ℕ) + 1 : ℝ) * (2 * Real.pi / L)
    if n % 2 = 0 then Real.cos (k * x) else Real.sin (k * x)

lemma fourierFeatureEmbedding_def (L : ℝ) (m : ℕ) (x : ℝ) (i : Fin (2 * m + 1)) :
    fourierFeatureEmbedding L m x i =
      match i.1 with
      | 0 => 1
      | n + 1 =>
        let k : ℝ := ((n / 2 : ℕ) + 1 : ℝ) * (2 * Real.pi / L)
        if n % 2 = 0 then Real.cos (k * x) else Real.sin (k * x) := by rfl

/-- The zeroth coordinate of `fourierFeatureEmbedding L m x` is `1`. -/
@[simp, grind =] theorem fourierFeatureEmbedding_zero (L : ℝ) (m : ℕ) (x : ℝ) :
    fourierFeatureEmbedding L m x 0 = 1 := by simp [fourierFeatureEmbedding_def]

/-- Odd coordinates `2 * j + 1` (`j < m`) of `fourierFeatureEmbedding L m x` evaluate to
`Real.cos (((j : ℝ) + 1) * (2 * Real.pi / L) * x)`. -/
@[simp, grind =] theorem fourierFeatureEmbedding_cos (L : ℝ) (m : ℕ) (x : ℝ) (j : ℕ) (hj : j < m) :
    fourierFeatureEmbedding L m x ⟨2 * j + 1, by omega⟩ =
      Real.cos (((j : ℝ) + 1) * (2 * Real.pi / L) * x) := by
  have hmod : (2 * j) % 2 = 0 := by omega
  have hdiv : (2 * j) / 2 = j := by omega
  simp [fourierFeatureEmbedding_def, hmod, hdiv]

/-- Even positive coordinates `2 * j + 2` (`j < m`) of `fourierFeatureEmbedding L m x` evaluate
to `Real.sin (((j : ℝ) + 1) * (2 * Real.pi / L) * x)`. -/
@[simp, grind =] theorem fourierFeatureEmbedding_sin (L : ℝ) (m : ℕ) (x : ℝ) (j : ℕ) (hj : j < m) :
    fourierFeatureEmbedding L m x ⟨2 * j + 2, by omega⟩ =
      Real.sin (((j : ℝ) + 1) * (2 * Real.pi / L) * x) := by
  have hdiv : (2 * j + 1) / 2 = j := by omega
  simp [fourierFeatureEmbedding_def, hdiv]

/-- For `L ≠ 0`, `fourierFeatureEmbedding L m` is `L`-periodic. -/
theorem fourierFeatureEmbedding_periodic {L : ℝ} (hL : L ≠ 0) (m : ℕ) :
    Function.Periodic (fourierFeatureEmbedding L m) L := by
  intro x
  ext i
  cases h : i.1 with
  | zero => simp [fourierFeatureEmbedding_def, h]
  | succ n =>
    simp only [fourierFeatureEmbedding_def, h]
    have hmul : (((n / 2 : ℕ) + 1 : ℝ) * (2 * Real.pi / L)) * (x + L) =
        (((n / 2 : ℕ) + 1 : ℝ) * (2 * Real.pi / L)) * x +
          ((n / 2 + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast; field_simp
    split_ifs
    · rw [hmul]; exact Real.cos_periodic.nat_mul (n / 2 + 1) _
    · rw [hmul]; exact Real.sin_periodic.nat_mul (n / 2 + 1) _

/-- `fourierFeatureEmbedding L m` is `ContDiff ℝ k` for every regularity order
`k : WithTop ℕ∞`. -/
theorem contDiff_fourierFeatureEmbedding (L : ℝ) (m : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fourierFeatureEmbedding L m) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  cases h : i.1 with
  | zero =>
    have hfun : (fun x ↦ fourierFeatureEmbedding L m x i) = fun _ ↦ 1 := by
      funext x; simp [fourierFeatureEmbedding_def, h]
    rw [hfun]; exact contDiff_const
  | succ n =>
    by_cases hmod : n % 2 = 0
    · have hfun : (fun x ↦ fourierFeatureEmbedding L m x i) =
          fun x ↦ Real.cos ((((n / 2 : ℕ) + 1 : ℝ) * (2 * Real.pi / L)) * x) := by
        funext x; simp [fourierFeatureEmbedding_def, h, hmod]
      rw [hfun]; exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    · have hfun : (fun x ↦ fourierFeatureEmbedding L m x i) =
          fun x ↦ Real.sin ((((n / 2 : ℕ) + 1 : ℝ) * (2 * Real.pi / L)) * x) := by
        funext x; simp [fourierFeatureEmbedding_def, h, hmod]
      rw [hfun]; exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- Any map `F` composed with `fourierFeatureEmbedding L m` is `L`-periodic whenever `L ≠ 0`. -/
theorem periodic_comp_fourierFeatureEmbedding {L : ℝ} (hL : L ≠ 0) {m : ℕ} {Y : Type*}
    (F : (Fin (2 * m + 1) → ℝ) → Y) :
    Function.Periodic (fun x ↦ F (fourierFeatureEmbedding L m x)) L :=
  (fourierFeatureEmbedding_periodic hL m).comp F

/-- Every spatial iterated derivative `iteratedDeriv j` of any composition
`x ↦ F (fourierFeatureEmbedding L m x)` is `L`-periodic whenever `L ≠ 0` (requiring no
smoothness assumptions on `F`). -/
theorem periodic_iteratedDeriv_comp_fourierFeatureEmbedding {L : ℝ} (hL : L ≠ 0) {m : ℕ}
    (F : (Fin (2 * m + 1) → ℝ) → ℝ) (j : ℕ) :
    Function.Periodic (iteratedDeriv j (fun x ↦ F (fourierFeatureEmbedding L m x))) L := by
  induction j with
  | zero => simpa using periodic_comp_fourierFeatureEmbedding hL F
  | succ j ih => simpa only [iteratedDeriv_succ] using ih.deriv

/-- The first spatial derivative `deriv` of any composition `x ↦ F (fourierFeatureEmbedding L m x)`
is `L`-periodic whenever `L ≠ 0`. -/
theorem periodic_deriv_comp_fourierFeatureEmbedding {L : ℝ} (hL : L ≠ 0) {m : ℕ}
    (F : (Fin (2 * m + 1) → ℝ) → ℝ) :
    Function.Periodic (deriv (fun x ↦ F (fourierFeatureEmbedding L m x))) L :=
  (periodic_comp_fourierFeatureEmbedding hL F).deriv

/-- Exact boundary equality `u(-1) = u(1)` for any map composed with the `L = 2` Fourier
feature embedding (Allen--Cahn and KdV domain `[-1, 1]`). -/
theorem comp_fourierFeatureEmbedding_neg_one_eq_one {m : ℕ} {Y : Type*}
    (F : (Fin (2 * m + 1) → ℝ) → Y) :
    F (fourierFeatureEmbedding 2 m (-1)) = F (fourierFeatureEmbedding 2 m 1) := by
  have h := periodic_comp_fourierFeatureEmbedding (by norm_num : (2 : ℝ) ≠ 0) F (-1)
  norm_num at h; exact h.symm

/-- Exact derivative boundary equality `deriv u (-1) = deriv u 1` for any scalar map composed
with the `L = 2` Fourier feature embedding. -/
theorem deriv_comp_fourierFeatureEmbedding_neg_one_eq_one {m : ℕ}
    (F : (Fin (2 * m + 1) → ℝ) → ℝ) :
    deriv (fun x ↦ F (fourierFeatureEmbedding 2 m x)) (-1) =
      deriv (fun x ↦ F (fourierFeatureEmbedding 2 m x)) 1 := by
  have h := periodic_deriv_comp_fourierFeatureEmbedding (by norm_num : (2 : ℝ) ≠ 0) F (-1)
  norm_num at h; exact h.symm

/-- Exact higher-order derivative boundary equality `iteratedDeriv j u (-1) = iteratedDeriv j u 1`
for any scalar map composed with the `L = 2` Fourier feature embedding. -/
theorem iteratedDeriv_comp_fourierFeatureEmbedding_neg_one_eq_one {m : ℕ}
    (F : (Fin (2 * m + 1) → ℝ) → ℝ) (j : ℕ) :
    iteratedDeriv j (fun x ↦ F (fourierFeatureEmbedding 2 m x)) (-1) =
      iteratedDeriv j (fun x ↦ F (fourierFeatureEmbedding 2 m x)) 1 := by
  have h :=
    periodic_iteratedDeriv_comp_fourierFeatureEmbedding (by norm_num : (2 : ℝ) ≠ 0) F j (-1)
  norm_num at h; exact h.symm

/-- Minimal-period characterization: for `0 < L` and `1 ≤ m`, two points `x, y : ℝ` have equal
Fourier feature embeddings if and only if `y - x` is an integer multiple of `L`. -/
theorem fourierFeatureEmbedding_eq_iff {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m) (x y : ℝ) :
    fourierFeatureEmbedding L m x = fourierFeatureEmbedding L m y ↔
      ∃ k : ℤ, y - x = (k : ℝ) * L := by
  constructor
  · intro h
    have hcos := congrFun h ⟨2 * 0 + 1, by omega⟩
    have hsin := congrFun h ⟨2 * 0 + 2, by omega⟩
    rw [fourierFeatureEmbedding_cos L m x 0 hm, fourierFeatureEmbedding_cos L m y 0 hm] at hcos
    rw [fourierFeatureEmbedding_sin L m x 0 hm, fourierFeatureEmbedding_sin L m y 0 hm] at hsin
    simp only [Nat.cast_zero, zero_add, one_mul] at hcos hsin
    have hdiff : Real.cos (2 * Real.pi / L * (y - x)) = 1 := by
      have hmul : 2 * Real.pi / L * (y - x) = 2 * Real.pi / L * y - 2 * Real.pi / L * x := by
        ring
      rw [hmul, Real.cos_sub, ← hcos, ← hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    rcases (Real.cos_eq_one_iff _).mp hdiff with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2pi : (2 : ℝ) * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    have hL0 : L ≠ 0 := hL.ne'
    field_simp at hk ⊢; linarith
  · rintro ⟨k, hk⟩
    have hy : y = x + (k : ℝ) * L := by linarith
    rw [hy]; exact ((fourierFeatureEmbedding_periodic hL.ne' m).int_mul k x).symm

/-- Every strictly positive period `p` of `fourierFeatureEmbedding L m` (for `0 < L` and
`1 ≤ m`) satisfies `L ≤ p`, confirming `L` as the minimal positive period. -/
theorem minimal_period_fourierFeatureEmbedding {L p : ℝ} (hL : 0 < L) (hp : 0 < p) {m : ℕ}
    (hm : 1 ≤ m) (hper : Function.Periodic (fourierFeatureEmbedding L m) p) : L ≤ p := by
  have heq : fourierFeatureEmbedding L m 0 = fourierFeatureEmbedding L m p := by
    simpa [zero_add] using (hper 0).symm
  obtain ⟨k, hk⟩ := (fourierFeatureEmbedding_eq_iff hL hm 0 p).mp heq
  rw [sub_zero] at hk
  have hk_pos : (0 : ℤ) < k := Int.cast_pos.mp (pos_of_mul_pos_left (hk ▸ hp) hL.le)
  have hk_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hk_pos)
  calc
    L = 1 * L := (one_mul L).symm
    _ ≤ (k : ℝ) * L := mul_le_mul_of_nonneg_right hk_one hL.le
    _ = p := hk.symm

/-- When `m = 0`, `fourierFeatureEmbedding L 0` is constant `1`, so any positive real (such as `1`
and `1 / 2`) is a period; this witnesses sharpness of `1 ≤ m` in
`fourierFeatureEmbedding_eq_iff`. -/
theorem exists_subperiod_fourierFeatureEmbedding_zero (L : ℝ) :
    Function.Periodic (fourierFeatureEmbedding L 0) 1 ∧
      Function.Periodic (fourierFeatureEmbedding L 0) (1 / 2) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩ <;> · ext i; fin_cases i; simp

end FourierFeatureEmbedding

/-! ### 2. Homogeneous PINN MLP Architectures -/

section HomogeneousMLP

/-- Predicate asserting that an `ANN` is a homogeneous multilayer perceptron with input dimension
`inDim`, `hiddenDepth` hidden layers each of width `width`, and output dimension `outDim`. -/
def IsHomogeneousPINNMLP (inDim hiddenDepth width outDim : ℕ) (Φ : NeuralNetwork.ANN) : Prop :=
  Φ.dims = [inDim] ++ List.replicate hiddenDepth width ++ [outDim]

lemma isHomogeneousPINNMLP_def (inDim hiddenDepth width outDim : ℕ) (Φ : NeuralNetwork.ANN) :
    IsHomogeneousPINNMLP inDim hiddenDepth width outDim Φ ↔
      Φ.dims = [inDim] ++ List.replicate hiddenDepth width ++ [outDim] := Iff.rfl

@[simp, grind =] lemma isHomogeneousPINNMLP_iff (inDim hiddenDepth width outDim : ℕ)
    (Φ : NeuralNetwork.ANN) : IsHomogeneousPINNMLP inDim hiddenDepth width outDim Φ ↔
      Φ.dims = [inDim] ++ List.replicate hiddenDepth width ++ [outDim] := Iff.rfl

/-- Allen--Cahn PINN MLP architecture: `inDim = 2 * m + 2`, `4` hidden layers of width `128`,
and scalar output (`outDim = 1`). -/
def IsAllenCahnMLP (m : ℕ) (Φ : NeuralNetwork.ANN) : Prop :=
  IsHomogeneousPINNMLP (2 * m + 2) 4 128 1 Φ

lemma isAllenCahnMLP_def (m : ℕ) (Φ : NeuralNetwork.ANN) :
    IsAllenCahnMLP m Φ ↔ IsHomogeneousPINNMLP (2 * m + 2) 4 128 1 Φ := Iff.rfl

@[simp, grind =] lemma isAllenCahnMLP_iff (m : ℕ) (Φ : NeuralNetwork.ANN) :
    IsAllenCahnMLP m Φ ↔ IsHomogeneousPINNMLP (2 * m + 2) 4 128 1 Φ := Iff.rfl

/-- Korteweg--de Vries PINN MLP architecture: `inDim = 2 * m + 2`, `3` hidden layers of width
`128`, and scalar output (`outDim = 1`). -/
def IsKdVMLP (m : ℕ) (Φ : NeuralNetwork.ANN) : Prop :=
  IsHomogeneousPINNMLP (2 * m + 2) 3 128 1 Φ

lemma isKdVMLP_def (m : ℕ) (Φ : NeuralNetwork.ANN) :
    IsKdVMLP m Φ ↔ IsHomogeneousPINNMLP (2 * m + 2) 3 128 1 Φ := Iff.rfl

@[simp, grind =] lemma isKdVMLP_iff (m : ℕ) (Φ : NeuralNetwork.ANN) :
    IsKdVMLP m Φ ↔ IsHomogeneousPINNMLP (2 * m + 2) 3 128 1 Φ := Iff.rfl

/-- Petrov--Kudrin PINN MLP architecture: `inDim = 2` (`(τ, ρ)`), `6` hidden layers of width `64`,
and `2`-component output (`(E, H)`). -/
def IsPetrovKudrinMLP (Φ : NeuralNetwork.ANN) : Prop := IsHomogeneousPINNMLP 2 6 64 2 Φ

lemma isPetrovKudrinMLP_def (Φ : NeuralNetwork.ANN) :
    IsPetrovKudrinMLP Φ ↔ IsHomogeneousPINNMLP 2 6 64 2 Φ := Iff.rfl

@[simp, grind =] lemma isPetrovKudrinMLP_iff (Φ : NeuralNetwork.ANN) :
    IsPetrovKudrinMLP Φ ↔ IsHomogeneousPINNMLP 2 6 64 2 Φ := Iff.rfl

namespace IsHomogeneousPINNMLP

/-- A homogeneous PINN MLP has input dimension `inDim`. -/
theorem inDim_eq {inDim hiddenDepth width outDim : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsHomogeneousPINNMLP inDim hiddenDepth width outDim Φ) : Φ.inDim = inDim := by
  rw [← Φ.dimAt_zero, Φ.dimAt_def, (isHomogeneousPINNMLP_iff inDim hiddenDepth width outDim Φ).mp h]
  rfl

/-- A homogeneous PINN MLP has affine depth `hiddenDepth + 1`. -/
theorem length_eq {inDim hiddenDepth width outDim : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsHomogeneousPINNMLP inDim hiddenDepth width outDim Φ) : Φ.length = hiddenDepth + 1 := by
  have hlen :=
    congrArg List.length ((isHomogeneousPINNMLP_iff inDim hiddenDepth width outDim Φ).mp h)
  rw [Φ.length_dims] at hlen
  simp only [List.length_append, List.length_singleton, List.length_replicate] at hlen
  omega

/-- A homogeneous PINN MLP has `hiddenDepth` hidden layers. -/
theorem hiddenLength_eq {inDim hiddenDepth width outDim : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsHomogeneousPINNMLP inDim hiddenDepth width outDim Φ) :
    Φ.hiddenLength = hiddenDepth := by rw [Φ.hiddenLength_def, h.length_eq]; omega

/-- A homogeneous PINN MLP has output dimension `outDim`. -/
theorem outDim_eq {inDim hiddenDepth width outDim : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsHomogeneousPINNMLP inDim hiddenDepth width outDim Φ) : Φ.outDim = outDim := by
  rw [← Φ.dimAt_length, h.length_eq, Φ.dimAt_def,
    (isHomogeneousPINNMLP_iff inDim hiddenDepth width outDim Φ).mp h]
  have hlen : ([inDim] ++ List.replicate hiddenDepth width).length = hiddenDepth + 1 := by simp
  rw [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right (le_refl _)]; simp

private lemma dimAt_hidden {inDim hiddenDepth width outDim : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsHomogeneousPINNMLP inDim hiddenDepth width outDim Φ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ hiddenDepth) : Φ.dimAt k = width := by
  rw [Φ.dimAt_def, (isHomogeneousPINNMLP_iff inDim hiddenDepth width outDim Φ).mp h,
    List.getD_eq_getElem?_getD]
  have hlt1 : k < ([inDim] ++ List.replicate hiddenDepth width).length := by
    simp only [List.length_append, List.length_singleton, List.length_replicate]; omega
  rw [List.getElem?_append_left hlt1]
  have hk_gt : ([inDim] : List ℕ).length ≤ k := by simpa using hk1
  rw [List.getElem?_append_right hk_gt]
  simp only [List.length_singleton]
  have hsub : k - 1 < hiddenDepth := by omega
  simp [hsub]

/-- Exact parameter count formula for a homogeneous PINN MLP with `1 ≤ hiddenDepth`. -/
theorem paramCount_eq {inDim hiddenDepth width outDim : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsHomogeneousPINNMLP inDim hiddenDepth width outDim Φ) (hd : 1 ≤ hiddenDepth) :
    Φ.paramCount =
      (inDim + 1) * width + (hiddenDepth - 1) * (width + 1) * width + (width + 1) * outDim := by
  obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le' hd
  subst hd_eq
  rw [Φ.paramCount_eq_sum_dimAt, h.length_eq, Finset.sum_range_succ, Finset.sum_range_succ']
  have h0 : Φ.dimAt 0 = inDim := by rw [Φ.dimAt_zero, h.inDim_eq]
  have h1 : Φ.dimAt 1 = width := h.dimAt_hidden le_rfl (by omega)
  have hd_last : Φ.dimAt (d + 1) = width := h.dimAt_hidden (by omega) le_rfl
  have hd_out : Φ.dimAt (d + 1 + 1) = outDim := by rw [← h.length_eq, Φ.dimAt_length, h.outDim_eq]
  have hmid :
      (∑ k ∈ Finset.range d, Φ.dimAt (k + 1 + 1) * (Φ.dimAt (k + 1) + 1)) =
        d * ((width + 1) * width) := by
    have hterm : ∀ k ∈ Finset.range d,
        Φ.dimAt (k + 1 + 1) * (Φ.dimAt (k + 1) + 1) = (width + 1) * width := by
      intro k hk; rw [Finset.mem_range] at hk
      rw [h.dimAt_hidden (by omega) (by omega), h.dimAt_hidden (by omega) (by omega)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hmid, h0, h1, hd_last, hd_out]; simp only [Nat.add_sub_cancel]; ring

/-- Smoothness (`ContDiff ℝ ⊤`) of the dimension-transported `Real.tanh`-activated realization
of a homogeneous PINN MLP. -/
theorem contDiff_realizeAt_tanh {inDim hiddenDepth width outDim : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsHomogeneousPINNMLP inDim hiddenDepth width outDim Φ) :
    ContDiff ℝ ⊤ (Φ.realizeAt Real.tanh h.inDim_eq h.outDim_eq) :=
  Φ.contDiff_realizeAt NeuralNetwork.contDiff_tanh h.inDim_eq h.outDim_eq

/-- Smoothness (`ContDiff ℝ ⊤`) and exact `L`-periodicity in space of any `Real.tanh`-activated
homogeneous PINN MLP fed with time `t` and Fourier feature embedding `fourierFeatureEmbedding L m x`
(for `inDim = 2 * m + 2`, `outDim = 1`). -/
theorem contDiff_and_periodic_realize_fourier_tanh {hiddenDepth width m : ℕ}
    {Φ : NeuralNetwork.ANN} (h : IsHomogeneousPINNMLP (2 * m + 2) hiddenDepth width 1 Φ)
    {L : ℝ} (hL : L ≠ 0) :
    ContDiff ℝ ⊤ (fun tx : ℝ × ℝ ↦
      Φ.realizeAt Real.tanh h.inDim_eq h.outDim_eq
        (Fin.cons tx.1 (fourierFeatureEmbedding L m tx.2)) 0) ∧
      ∀ t : ℝ, Function.Periodic (fun x : ℝ ↦
        Φ.realizeAt Real.tanh h.inDim_eq h.outDim_eq
          (Fin.cons t (fourierFeatureEmbedding L m x)) 0) L := by
  refine ⟨?_, fun t ↦ periodic_comp_fourierFeatureEmbedding hL
    (fun v ↦ Φ.realizeAt Real.tanh h.inDim_eq h.outDim_eq (Fin.cons t v) 0)⟩
  have hcons : ContDiff ℝ ⊤ (fun tx : ℝ × ℝ ↦
      Fin.cons (α := fun _ : Fin (2 * m + 2) ↦ ℝ) tx.1 (fourierFeatureEmbedding L m tx.2)) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    cases i using Fin.cases with
    | zero => simpa using (contDiff_fst : ContDiff ℝ ⊤ (fun tx : ℝ × ℝ ↦ tx.1))
    | succ j =>
      have hcoord : (fun tx : ℝ × ℝ ↦
          Fin.cons (α := fun _ : Fin (2 * m + 2) ↦ ℝ) tx.1
            (fourierFeatureEmbedding L m tx.2) j.succ) =
          fun tx : ℝ × ℝ ↦ fourierFeatureEmbedding L m tx.2 j := by funext tx; simp
      rw [hcoord]
      exact (contDiff_apply ℝ (fun _ : Fin (2 * m + 1) ↦ ℝ) j).comp
        ((contDiff_fourierFeatureEmbedding L m).comp contDiff_snd)
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp (h.contDiff_realizeAt_tanh.comp hcons)

/-- Exact parameter count `33537` for the raw KdV MLP (`inDim = 2`, `3` hidden layers of width
`128`, `outDim = 1`). -/
theorem kdvRaw_paramCount_eq {Φ : NeuralNetwork.ANN}
    (h : IsHomogeneousPINNMLP 2 3 128 1 Φ) : Φ.paramCount = 33537 := by
  rw [h.paramCount_eq (by omega)]

end IsHomogeneousPINNMLP

/-- Exact parameter count `256 * m + 50049` for an Allen--Cahn MLP with `m` spatial Fourier
harmonics. -/
theorem IsAllenCahnMLP.paramCount_eq {m : ℕ} {Φ : NeuralNetwork.ANN} (h : IsAllenCahnMLP m Φ) :
    Φ.paramCount = 256 * m + 50049 := by
  rw [isAllenCahnMLP_iff] at h; rw [h.paramCount_eq (by omega)]; ring

/-- Exact parameter count `55169` for the Allen--Cahn MLP with `m = 20` spatial Fourier
harmonics (`inDim = 42`). -/
theorem IsAllenCahnMLP.paramCount_eq_twenty {Φ : NeuralNetwork.ANN} (h : IsAllenCahnMLP 20 Φ) :
    Φ.paramCount = 55169 := by rw [h.paramCount_eq]

/-- Exact parameter count `256 * m + 33537` for a KdV MLP with `m` spatial Fourier harmonics. -/
theorem IsKdVMLP.paramCount_eq {m : ℕ} {Φ : NeuralNetwork.ANN} (h : IsKdVMLP m Φ) :
    Φ.paramCount = 256 * m + 33537 := by
  rw [isKdVMLP_iff] at h; rw [h.paramCount_eq (by omega)]; ring

/-- Exact parameter count `21122` for the Petrov--Kudrin MLP (`2` inputs, `6` hidden layers of
width `64`, `2` outputs). -/
theorem IsPetrovKudrinMLP.paramCount_eq {Φ : NeuralNetwork.ANN} (h : IsPetrovKudrinMLP Φ) :
    Φ.paramCount = 21122 := by
  rw [isPetrovKudrinMLP_iff] at h; rw [h.paramCount_eq (by omega)]

private def zeroHomogeneousChain (width outDim : ℕ) :
    (hiddenDepth inDim : ℕ) → NeuralNetwork.ANNChain inDim outDim
  | 0, _ => .single ⟨0, 0⟩
  | d + 1, _ => .cons ⟨0, 0⟩ (zeroHomogeneousChain width outDim d width)

private lemma dims_zeroHomogeneousChain (width outDim : ℕ) :
    ∀ hiddenDepth inDim : ℕ,
      (zeroHomogeneousChain width outDim hiddenDepth inDim).dims =
        [inDim] ++ List.replicate hiddenDepth width ++ [outDim]
  | 0, _ => rfl
  | d + 1, _ => by
    simp only [zeroHomogeneousChain, NeuralNetwork.ANNChain.dims_cons,
      dims_zeroHomogeneousChain width outDim d width, List.replicate_succ]; rfl

/-- Non-vacuity inhabitation: for every tuple of dimensions `(inDim, hiddenDepth, width, outDim)`,
there exists a `NeuralNetwork.ANN` satisfying `IsHomogeneousPINNMLP inDim hiddenDepth width outDim`.
-/
theorem exists_isHomogeneousPINNMLP (inDim hiddenDepth width outDim : ℕ) :
    ∃ Φ : NeuralNetwork.ANN, IsHomogeneousPINNMLP inDim hiddenDepth width outDim Φ :=
  ⟨⟨inDim, outDim, zeroHomogeneousChain width outDim hiddenDepth inDim⟩,
    by simp [IsHomogeneousPINNMLP, dims_zeroHomogeneousChain]⟩

/-- Non-vacuity inhabitation for `IsAllenCahnMLP m`. -/
theorem exists_isAllenCahnMLP (m : ℕ) : ∃ Φ : NeuralNetwork.ANN, IsAllenCahnMLP m Φ :=
  exists_isHomogeneousPINNMLP (2 * m + 2) 4 128 1

/-- Non-vacuity inhabitation for `IsKdVMLP m`. -/
theorem exists_isKdVMLP (m : ℕ) : ∃ Φ : NeuralNetwork.ANN, IsKdVMLP m Φ :=
  exists_isHomogeneousPINNMLP (2 * m + 2) 3 128 1

/-- Non-vacuity inhabitation for `IsPetrovKudrinMLP`. -/
theorem exists_isPetrovKudrinMLP : ∃ Φ : NeuralNetwork.ANN, IsPetrovKudrinMLP Φ :=
  exists_isHomogeneousPINNMLP 2 6 64 2

end HomogeneousMLP

/-! ### 3. Heterogeneous-Activation Networks and the 7-Layer KdV PAF-MLP -/

section HeterogeneousNetwork

/-- A neural network layer with affine map `affine : AffineLayer m n` followed by a
per-neuron activation vector `act : Fin n → (ℝ → ℝ)`. -/
@[ext]
structure HeteroLayer (m n : ℕ) where
  /-- Affine transformation `ℝ^m → ℝ^n`. -/
  affine : NeuralNetwork.AffineLayer m n
  /-- Coordinatewise activation functions applied to the `n` output neurons. -/
  act : Fin n → (ℝ → ℝ)

namespace HeteroLayer

/-- Parameter count `n * (m + 1)` of a heterogeneous layer. -/
def paramCount {m n : ℕ} (L : HeteroLayer m n) : ℕ := L.affine.paramCount

@[simp, grind =] lemma paramCount_eq {m n : ℕ} (L : HeteroLayer m n) :
    L.paramCount = n * (m + 1) := by rfl

/-- Evaluation map `x ↦ (act i (affine.eval x i))_i` of a `HeteroLayer`. -/
def eval {m n : ℕ} (L : HeteroLayer m n) (x : Fin m → ℝ) : Fin n → ℝ :=
  fun i ↦ L.act i (L.affine.eval x i)

lemma eval_def {m n : ℕ} (L : HeteroLayer m n) (x : Fin m → ℝ) :
    L.eval x = fun i ↦ L.act i (L.affine.eval x i) := by rfl

@[simp, grind =] lemma eval_apply {m n : ℕ} (L : HeteroLayer m n) (x : Fin m → ℝ) (i : Fin n) :
    L.eval x i = L.act i (L.affine.eval x i) := by rfl

/-- If every per-neuron activation `L.act i` is `ContDiff ℝ k`, then `L.eval` is `ContDiff ℝ k`. -/
theorem contDiff_eval {m n : ℕ} (L : HeteroLayer m n) {k : WithTop ℕ∞}
    (hact : ∀ i, ContDiff ℝ k (L.act i)) : ContDiff ℝ k L.eval :=
  contDiff_pi.mpr fun i ↦
    (hact i).comp ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp L.affine.contDiff_eval)

end HeteroLayer

/-- A nonempty chain of dimension-compatible heterogeneous-activation layers mapping `ℝ^m` to
`ℝ^n`, terminating in a linear (unactivated) output `AffineLayer`. -/
inductive HeteroANNChain : ℕ → ℕ → Type
  /-- A single final linear output layer. -/
  | single {m n : ℕ} (layer : NeuralNetwork.AffineLayer m n) : HeteroANNChain m n
  /-- Prepending a heterogeneous-activation layer `head` before `tail`. -/
  | cons {m k n : ℕ} (head : HeteroLayer m k) (tail : HeteroANNChain k n) : HeteroANNChain m n

namespace HeteroANNChain

/-- Realization `ℝ^m → ℝ^n` of a `HeteroANNChain`. -/
def realize {m n : ℕ} : HeteroANNChain m n → (Fin m → ℝ) → (Fin n → ℝ)
  | single L, x => L.eval x
  | cons head tail, x => tail.realize (head.eval x)

@[simp, grind =] lemma realize_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (x : Fin m → ℝ) : (single L).realize x = L.eval x := by rfl

@[simp, grind =] lemma realize_cons {m k n : ℕ} (head : HeteroLayer m k)
    (tail : HeteroANNChain k n) (x : Fin m → ℝ) :
    (cons head tail).realize x = tail.realize (head.eval x) := by rfl

/-- Layer dimension tuple `[l₀, l₁, ..., l_L]` of a `HeteroANNChain`. -/
def dims : {m n : ℕ} → HeteroANNChain m n → List ℕ
  | m, n, single _ => [m, n]
  | m, _, cons _ tail => m :: tail.dims

@[simp, grind =] lemma dims_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    (single L).dims = [m, n] := by rfl

@[simp, grind =] lemma dims_cons {m k n : ℕ} (head : HeteroLayer m k)
    (tail : HeteroANNChain k n) : (cons head tail).dims = m :: tail.dims := by rfl

/-- Total scalar parameter count `∑_{j} l_j * (l_{j-1} + 1)` of a `HeteroANNChain`. -/
def paramCount : {m n : ℕ} → HeteroANNChain m n → ℕ
  | _, _, single L => L.paramCount
  | _, _, cons head tail => head.paramCount + tail.paramCount

@[simp, grind =] lemma paramCount_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    (single L).paramCount = n * (m + 1) := by rfl

@[simp, grind =] lemma paramCount_cons {m k n : ℕ} (head : HeteroLayer m k)
    (tail : HeteroANNChain k n) :
    (cons head tail).paramCount = k * (m + 1) + tail.paramCount := by rfl

/-- Predicate stating that every hidden-layer activation function in a `HeteroANNChain` is
`ContDiff ℝ k`. -/
def AllActContDiff (k : WithTop ℕ∞) : {m n : ℕ} → HeteroANNChain m n → Prop
  | _, _, single _ => True
  | _, _, cons head tail => (∀ i, ContDiff ℝ k (head.act i)) ∧ tail.AllActContDiff k

@[simp, grind =] lemma allActContDiff_single (k : WithTop ℕ∞) {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n) : (single L).AllActContDiff k ↔ True := Iff.rfl

@[simp, grind =] lemma allActContDiff_cons (k : WithTop ℕ∞) {m r n : ℕ} (head : HeteroLayer m r)
    (tail : HeteroANNChain r n) :
    (cons head tail).AllActContDiff k ↔
      (∀ i, ContDiff ℝ k (head.act i)) ∧ tail.AllActContDiff k := Iff.rfl

/-- Smoothness (`ContDiff ℝ k`) of a `HeteroANNChain` realization whenever all neuron activation
functions are `ContDiff ℝ k`. -/
theorem contDiff_realize {m n : ℕ} (c : HeteroANNChain m n) {k : WithTop ℕ∞}
    (hact : c.AllActContDiff k) : ContDiff ℝ k c.realize := by
  induction c with
  | single L => exact L.contDiff_eval
  | cons head tail ih =>
    rw [allActContDiff_cons] at hact; exact (ih hact.2).comp (head.contDiff_eval hact.1)

/-- Embed a homogeneous `NeuralNetwork.ANNChain` with scalar activation `a` into
`HeteroANNChain`. -/
def ofHomogeneous (a : ℝ → ℝ) : {m n : ℕ} → NeuralNetwork.ANNChain m n → HeteroANNChain m n
  | _, _, .single L => .single L
  | _, _, .cons head tail => .cons ⟨head, fun _ ↦ a⟩ (ofHomogeneous a tail)

/-- `ofHomogeneous` preserves layer dimension tuples. -/
@[simp, grind =] theorem dims_ofHomogeneous (a : ℝ → ℝ) {m n : ℕ}
    (c : NeuralNetwork.ANNChain m n) : (ofHomogeneous a c).dims = c.dims := by
  induction c with | single _ => rfl | cons _ _ ih => simp [ofHomogeneous, ih]

/-- `ofHomogeneous` preserves parameter counts. -/
@[simp, grind =] theorem paramCount_ofHomogeneous (a : ℝ → ℝ) {m n : ℕ}
    (c : NeuralNetwork.ANNChain m n) : (ofHomogeneous a c).paramCount = c.paramCount := by
  induction c with | single _ => rfl | cons _ _ ih => simp [ofHomogeneous, ih]

/-- Realization of `ofHomogeneous a c` agrees pointwise with `c.realize a`. -/
@[simp, grind =] theorem realize_ofHomogeneous (a : ℝ → ℝ) {m n : ℕ}
    (c : NeuralNetwork.ANNChain m n) (x : Fin m → ℝ) :
    (ofHomogeneous a c).realize x = c.realize a x := by
  induction c with
  | single _ => rfl
  | cons head tail ih =>
    simp only [ofHomogeneous, realize_cons, NeuralNetwork.ANNChain.realize_cons]; rw [ih]; rfl

/-- If `a` is `ContDiff ℝ k`, then `ofHomogeneous a c` satisfies `AllActContDiff k`. -/
theorem allActContDiff_ofHomogeneous {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a)
    {m n : ℕ} (c : NeuralNetwork.ANNChain m n) : (ofHomogeneous a c).AllActContDiff k := by
  induction c with | single _ => simp [ofHomogeneous] | cons _ _ ih => simp [ofHomogeneous, ha, ih]

end HeteroANNChain

/-! #### Squared Hyperbolic Secant `sech²` Activation -/

/-- Squared hyperbolic secant activation function `sech²(z) = (cosh z)⁻¹ ^ 2`. -/
noncomputable def sechSq (z : ℝ) : ℝ := (Real.cosh z)⁻¹ ^ 2

lemma sechSq_def (z : ℝ) : sechSq z = (Real.cosh z)⁻¹ ^ 2 := by rfl

/-- `sechSq z` is strictly positive for all `z : ℝ`. -/
theorem sechSq_pos (z : ℝ) : 0 < sechSq z := by rw [sechSq_def]; positivity [Real.cosh_pos z]

/-- `sechSq z` is nonnegative for all `z : ℝ`. -/
theorem sechSq_nonneg (z : ℝ) : 0 ≤ sechSq z := (sechSq_pos z).le

/-- `sechSq z ≤ 1` for all `z : ℝ`. -/
theorem sechSq_le_one (z : ℝ) : sechSq z ≤ 1 := by
  rw [sechSq_def]
  have hinv : (Real.cosh z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh z)
  have hinv_nonneg : 0 ≤ (Real.cosh z)⁻¹ := (inv_pos.mpr (Real.cosh_pos z)).le
  nlinarith

/-- `sechSq 0 = 1`. -/
@[simp, grind =] theorem sechSq_zero : sechSq 0 = 1 := by simp [sechSq_def]

/-- `sechSq` is an even function: `sechSq (-z) = sechSq z`. -/
@[simp, grind =] theorem sechSq_even (z : ℝ) : sechSq (-z) = sechSq z := by
  simp [sechSq_def, Real.cosh_neg]

/-- `sechSq` is `ContDiff ℝ k` for every regularity order `k : WithTop ℕ∞`. -/
theorem contDiff_sechSq {k : WithTop ℕ∞} : ContDiff ℝ k sechSq := by
  have hfun : sechSq = fun z ↦ (Real.cosh z)⁻¹ ^ 2 := rfl
  rw [hfun]; exact (Real.contDiff_cosh.inv fun z ↦ (Real.cosh_pos z).ne').pow 2

/-- Derivative of `sechSq` at `z`: `HasDerivAt sechSq (-2 * Real.tanh z * sechSq z) z`. -/
theorem hasDerivAt_sechSq (z : ℝ) :
    HasDerivAt sechSq (-2 * Real.tanh z * sechSq z) z := by
  have hsq := ((Real.hasDerivAt_inv_cosh z).pow 2)
  have hfun : sechSq = fun y ↦ (Real.cosh y)⁻¹ ^ 2 := rfl
  rw [hfun]; convert hsq using 1; ring

/-- Derivative formula `deriv sechSq z = -2 * Real.tanh z * sechSq z`. -/
@[simp] theorem deriv_sechSq (z : ℝ) : deriv sechSq z = -2 * Real.tanh z * sechSq z :=
  (hasDerivAt_sechSq z).deriv

/-- `sechSq z → 0` as `z → +∞`. -/
theorem tendsto_sechSq_atTop : Filter.Tendsto sechSq Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun z ↦ (Real.cosh z)⁻¹ ^ 2) Filter.atTop (nhds ((0 : ℝ) ^ 2)) :=
    (tendsto_inv_atTop_zero.comp Real.tendsto_cosh_atTop).pow 2
  have hfun : sechSq = fun y ↦ (Real.cosh y)⁻¹ ^ 2 := rfl
  rw [hfun]; simpa using hsq

/-- `sechSq z → 0` as `z → -∞`. -/
theorem tendsto_sechSq_atBot : Filter.Tendsto sechSq Filter.atBot (nhds 0) := by
  have hsq : Filter.Tendsto (fun z ↦ (Real.cosh z)⁻¹ ^ 2) Filter.atBot (nhds ((0 : ℝ) ^ 2)) :=
    (tendsto_inv_atTop_zero.comp Real.tendsto_cosh_atBot).pow 2
  have hfun : sechSq = fun y ↦ (Real.cosh y)⁻¹ ^ 2 := rfl
  rw [hfun]; simpa using hsq

/-! #### Exact 7-Layer KdV PAF-MLP Architecture -/

/-- Heterogeneous activation profile of Layers 3, 4, and 6 in the KdV PAF-MLP: `10` linear
neurons (`id`) followed by `118` hyperbolic tangent neurons (`Real.tanh`). -/
noncomputable def pafTanhAct : Fin 128 → (ℝ → ℝ) := fun i ↦ if i.1 < 10 then id else Real.tanh

/-- Heterogeneous activation profile of Layer 5 in the KdV PAF-MLP: `10` linear neurons (`id`)
followed by `118` squared-hyperbolic-secant neurons (`sechSq`). -/
noncomputable def pafSechSqAct : Fin 128 → (ℝ → ℝ) := fun i ↦ if i.1 < 10 then id else sechSq

@[simp] private lemma pafTanhAct_lt {i : Fin 128} (hi : i.1 < 10) : pafTanhAct i = id := by
  simp [pafTanhAct, hi]

@[simp] private lemma pafSechSqAct_ge {i : Fin 128} (hi : 10 ≤ i.1) : pafSechSqAct i = sechSq := by
  have hnot : ¬ i.1 < 10 := by omega
  simp [pafSechSqAct, hnot]

/-- Exact 7-layer Korteweg--de Vries physical-activation-function MLP (`[2, 120, 128, 128, 128,
128, 1]`): Layer 2 has `120` linear neurons; Layers 3, 4, and 6 each have `10` linear + `118`
`tanh` neurons; Layer 5 has `10` linear + `118` `sech²` neurons; Layer 7 is a single linear
output neuron. -/
@[ext]
structure KdVPAFMLP where
  /-- Layer 1 → Layer 2 (`2 → 120`, linear). -/
  layer12 : NeuralNetwork.AffineLayer 2 120
  /-- Layer 2 → Layer 3 (`120 → 128`, `10` linear + `118` `tanh`). -/
  layer23 : NeuralNetwork.AffineLayer 120 128
  /-- Layer 3 → Layer 4 (`128 → 128`, `10` linear + `118` `tanh`). -/
  layer34 : NeuralNetwork.AffineLayer 128 128
  /-- Layer 4 → Layer 5 (`128 → 128`, `10` linear + `118` `sech²`). -/
  layer45 : NeuralNetwork.AffineLayer 128 128
  /-- Layer 5 → Layer 6 (`128 → 128`, `10` linear + `118` `tanh`). -/
  layer56 : NeuralNetwork.AffineLayer 128 128
  /-- Layer 6 → Layer 7 (`128 → 1`, linear output). -/
  layer67 : NeuralNetwork.AffineLayer 128 1

namespace KdVPAFMLP

/-- Convert a `KdVPAFMLP` to its underlying `HeteroANNChain 2 1`. -/
noncomputable def toHeteroANNChain (net : KdVPAFMLP) : HeteroANNChain 2 1 :=
  .cons ⟨net.layer12, fun _ ↦ id⟩
    (.cons ⟨net.layer23, pafTanhAct⟩
      (.cons ⟨net.layer34, pafTanhAct⟩
        (.cons ⟨net.layer45, pafSechSqAct⟩
          (.cons ⟨net.layer56, pafTanhAct⟩ (.single net.layer67)))))

/-- Scalar realization `(Fin 2 → ℝ) → ℝ` of a `KdVPAFMLP`. -/
noncomputable def realize (net : KdVPAFMLP) (x : Fin 2 → ℝ) : ℝ :=
  net.toHeteroANNChain.realize x 0

lemma realize_def (net : KdVPAFMLP) (x : Fin 2 → ℝ) :
    net.realize x = net.toHeteroANNChain.realize x 0 := by rfl

/-- Exact layer dimension tuple `[2, 120, 128, 128, 128, 128, 1]` of a `KdVPAFMLP`. -/
theorem dims_eq (net : KdVPAFMLP) :
    net.toHeteroANNChain.dims = [2, 120, 128, 128, 128, 128, 1] := by rfl

/-- Exact total parameter count `65513` of a `KdVPAFMLP`. -/
theorem paramCount_eq (net : KdVPAFMLP) : net.toHeteroANNChain.paramCount = 65513 := by
  rcases net with ⟨l12, l23, l34, l45, l56, l67⟩
  simp only [toHeteroANNChain, HeteroANNChain.paramCount_cons, HeteroANNChain.paramCount_single]

private lemma allActContDiff (net : KdVPAFMLP) (k : WithTop ℕ∞) :
    net.toHeteroANNChain.AllActContDiff k := by
  have htanh : ∀ i : Fin 128, ContDiff ℝ k (pafTanhAct i) := fun i ↦ by
    by_cases hi : i.1 < 10 <;> simp [pafTanhAct, hi, contDiff_id, NeuralNetwork.contDiff_tanh]
  have hsech : ∀ i : Fin 128, ContDiff ℝ k (pafSechSqAct i) := fun i ↦ by
    by_cases hi : i.1 < 10 <;> simp [pafSechSqAct, hi, contDiff_id, contDiff_sechSq]
  simp [toHeteroANNChain, contDiff_id, htanh, hsech]

/-- Every `KdVPAFMLP` realization is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_realize (net : KdVPAFMLP) : ContDiff ℝ ⊤ net.realize :=
  (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp
    (net.toHeteroANNChain.contDiff_realize (net.allActContDiff ⊤))

/-- Non-vacuity inhabitation instance for `KdVPAFMLP`. -/
instance : Inhabited KdVPAFMLP := ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩

private noncomputable def passTwoMatrix (m n : ℕ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i k ↦ if i.1 = 0 ∧ k.1 = 0 then 1 else if i.1 = 1 ∧ k.1 = 1 then 1 else 0

private noncomputable def sumSolitonsNet (a b c d : Fin 10 → ℝ) : KdVPAFMLP where
  layer12 := ⟨passTwoMatrix 2 120, 0⟩
  layer23 := ⟨passTwoMatrix 120 128, 0⟩
  layer34 := ⟨passTwoMatrix 128 128, 0⟩
  layer45 :=
    ⟨Matrix.of fun i k ↦
      if h : 10 ≤ i.1 ∧ i.1 < 20 then
        let j : Fin 10 := ⟨i.1 - 10, by omega⟩
        if k.1 = 0 then a j else if k.1 = 1 then -b j else 0
      else 0,
     fun i ↦ if h : 10 ≤ i.1 ∧ i.1 < 20 then -d ⟨i.1 - 10, by omega⟩ else 0⟩
  layer56 :=
    ⟨Matrix.of fun i k ↦
      if i.1 = 0 then
        if h : 10 ≤ k.1 ∧ k.1 < 20 then c ⟨k.1 - 10, by omega⟩ else 0
      else 0, 0⟩
  layer67 := ⟨Matrix.of fun _ k ↦ if k.1 = 0 then 1 else 0, 0⟩

private lemma sum_eq_single_zero {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ)
    (hf : ∀ k : Fin n, k.1 ≠ 0 → f k = 0) : (∑ k : Fin n, f k) = f ⟨0, hn⟩ := by
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · intro k _ hk; exact hf k (fun h ↦ hk (Fin.ext h))
  · simp

private lemma passTwo_eval {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (v : Fin m → ℝ) :
    (NeuralNetwork.AffineLayer.mk (passTwoMatrix m n) 0).eval v ⟨0, by omega⟩ = v ⟨0, by omega⟩ ∧
      (NeuralNetwork.AffineLayer.mk (passTwoMatrix m n) 0).eval v ⟨1, by omega⟩ =
        v ⟨1, by omega⟩ := by
  constructor
  · simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, passTwoMatrix,
      Matrix.of_apply, Pi.zero_apply, add_zero]
    rw [sum_eq_single_zero (by omega) _ (fun k hk0 ↦ by simp [hk0])]; simp
  · simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, passTwoMatrix,
      Matrix.of_apply, Pi.zero_apply, add_zero]
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp
    · intro k _ hk; have hk1 : k.1 ≠ 1 := fun h ↦ hk (Fin.ext h); simp [hk1]
    · simp

private lemma passTwo_layer {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (act : Fin n → (ℝ → ℝ))
    (h0 : act ⟨0, by omega⟩ = id) (h1 : act ⟨1, by omega⟩ = id) (v : Fin m → ℝ) (x t : ℝ)
    (hx : v ⟨0, by omega⟩ = x) (ht : v ⟨1, by omega⟩ = t) :
    (HeteroLayer.mk ⟨passTwoMatrix m n, 0⟩ act).eval v ⟨0, by omega⟩ = x ∧
      (HeteroLayer.mk ⟨passTwoMatrix m n, 0⟩ act).eval v ⟨1, by omega⟩ = t := by
  have hev := passTwo_eval hm hn v
  refine ⟨?_, ?_⟩
  · change act ⟨0, by omega⟩ _ = x; rw [h0]; exact hev.1.trans hx
  · change act ⟨1, by omega⟩ _ = t; rw [h1]; exact hev.2.trans ht

/-- Exact multi-soliton expressivity: the 7-layer `KdVPAFMLP` architecture can represent any
linear superposition `∑ j : Fin 10, c j * sechSq (a j * x - b j * t - d j)` of `10` solitons.
-/
theorem exists_kdvPAFMLP_realize_sum_solitons (a b c d : Fin 10 → ℝ) :
    ∃ net : KdVPAFMLP, ∀ x t : ℝ,
      net.realize ![x, t] = ∑ j : Fin 10, c j * sechSq (a j * x - b j * t - d j) := by
  refine ⟨sumSolitonsNet a b c d, fun x t ↦ ?_⟩
  change (sumSolitonsNet a b c d).toHeteroANNChain.realize ![x, t] 0 = _
  simp only [toHeteroANNChain, HeteroANNChain.realize_cons, HeteroANNChain.realize_single]
  have hv2 := passTwo_layer (m := 2) (n := 120) (by decide) (by decide) (fun _ ↦ id) rfl rfl
    ![x, t] x t rfl rfl
  have hv3 := passTwo_layer (m := 120) (n := 128) (by decide) (by decide) pafTanhAct
    (pafTanhAct_lt (by decide)) (pafTanhAct_lt (by decide)) _ x t hv2.1 hv2.2
  have hv4 := passTwo_layer (m := 128) (n := 128) (by decide) (by decide) pafTanhAct
    (pafTanhAct_lt (by decide)) (pafTanhAct_lt (by decide)) _ x t hv3.1 hv3.2
  set v4 := (HeteroLayer.mk (sumSolitonsNet a b c d).layer34 pafTanhAct).eval
    ((HeteroLayer.mk (sumSolitonsNet a b c d).layer23 pafTanhAct).eval
      ((HeteroLayer.mk (sumSolitonsNet a b c d).layer12 (fun _ ↦ id)).eval ![x, t]))
  set v5 := (HeteroLayer.mk (sumSolitonsNet a b c d).layer45 pafSechSqAct).eval v4
  have hv5 : ∀ j : Fin 10,
      v5 ⟨10 + j.1, by omega⟩ = sechSq (a j * x - b j * t - d j) := fun j ↦ by
    have hj_b : 10 ≤ (⟨10 + j.1, by omega⟩ : Fin 128).1 ∧
        (⟨10 + j.1, by omega⟩ : Fin 128).1 < 20 := by simp only; omega
    have hj_sub : (⟨(⟨10 + j.1, by omega⟩ : Fin 128).1 - 10, by omega⟩ : Fin 10) = j := by
      ext; simp
    have hev : (sumSolitonsNet a b c d).layer45.eval v4 ⟨10 + j.1, by omega⟩ =
        a j * x - b j * t - d j := by
      simp only [NeuralNetwork.AffineLayer.eval_apply, sumSolitonsNet, Matrix.mulVec, dotProduct,
        Matrix.of_apply, hj_b, and_self, ↓reduceDIte, hj_sub]
      have hne : (⟨1, by decide⟩ : Fin 128) ∈ Finset.univ.erase (⟨0, by decide⟩ : Fin 128) :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by decide⟩ : Fin 128)),
        ← Finset.add_sum_erase (Finset.univ.erase (⟨0, by decide⟩ : Fin 128)) _ hne]
      have hzero : (∑ k ∈ (Finset.univ.erase (⟨0, by decide⟩ : Fin 128)).erase
          (⟨1, by decide⟩ : Fin 128),
          (if k.1 = 0 then a j else if k.1 = 1 then -b j else 0) * v4 k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hk
        have hk1 : k.1 ≠ 1 := fun h ↦ hk.1 (Fin.ext h)
        have hk0 : k.1 ≠ 0 := fun h ↦ hk.2.1 (Fin.ext h)
        simp [hk0, hk1]
      rw [hzero]; simp only [↓reduceIte, one_ne_zero, add_zero]
      change a j * v4 ⟨0, by decide⟩ + (-b j) * v4 ⟨1, by decide⟩ + -d j = _
      have hv4_0 : v4 ⟨0, by decide⟩ = x := hv4.1
      have hv4_1 : v4 ⟨1, by decide⟩ = t := hv4.2
      rw [hv4_0, hv4_1]; ring
    have hact : pafSechSqAct ⟨10 + j.1, by omega⟩ = sechSq :=
      pafSechSqAct_ge (i := ⟨10 + j.1, by omega⟩) (by simp)
    simp only [v5, HeteroLayer.eval_apply, hact, hev]
  set v6 := (HeteroLayer.mk (sumSolitonsNet a b c d).layer56 pafTanhAct).eval v5
  have hv6_0 : v6 0 = ∑ j : Fin 10, c j * sechSq (a j * x - b j * t - d j) := by
    simp only [v6, HeteroLayer.eval_apply, pafTanhAct_lt (by decide : (0 : Fin 128).1 < 10),
      id_eq, NeuralNetwork.AffineLayer.eval_apply, sumSolitonsNet, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fin.val_zero, ↓reduceIte, Pi.zero_apply, add_zero]
    let e : Fin 10 ↪ Fin 128 := ⟨fun j ↦ ⟨10 + j.1, by omega⟩, fun j₁ j₂ h ↦ by
      ext; have := congrArg Fin.val h; simp at this; omega⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj1 : 10 ≤ (e j).1 ∧ (e j).1 < 20 := by
        change 10 ≤ 10 + j.1 ∧ 10 + j.1 < 20; omega
      have hj2 : (⟨(e j).1 - 10, by omega⟩ : Fin 10) = j := by
        ext; change 10 + j.1 - 10 = j.1; omega
      simp only [hj1, and_self, ↓reduceDIte, hj2]
      change c j * v5 ⟨10 + j.1, by omega⟩ = _
      rw [hv5 j]
    · intro k _ hk_not
      by_cases hk : 10 ≤ k.1 ∧ k.1 < 20
      · exfalso; apply hk_not; rw [Finset.mem_map]
        refine ⟨⟨k.1 - 10, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; change 10 + (k.1 - 10) = k.1; omega
      · simp [hk]
  change (sumSolitonsNet a b c d).layer67.eval v6 0 = _
  simp only [NeuralNetwork.AffineLayer.eval_apply, sumSolitonsNet, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Pi.zero_apply, add_zero]
  rw [sum_eq_single_zero (by omega) _ (fun k hk0 ↦ by simp [hk0])]; simp [hv6_0]

/-- Exact single-soliton expressivity: the 7-layer `KdVPAFMLP` architecture can represent any
soliton profile `c * sechSq (a * x - b * t - d)`. -/
theorem exists_kdvPAFMLP_realize_soliton (a b c d : ℝ) :
    ∃ net : KdVPAFMLP, ∀ x t : ℝ, net.realize ![x, t] = c * sechSq (a * x - b * t - d) := by
  let a' : Fin 10 → ℝ := fun j ↦ if j = 0 then a else 0
  let b' : Fin 10 → ℝ := fun j ↦ if j = 0 then b else 0
  let c' : Fin 10 → ℝ := fun j ↦ if j = 0 then c else 0
  let d' : Fin 10 → ℝ := fun j ↦ if j = 0 then d else 0
  obtain ⟨net, hnet⟩ := exists_kdvPAFMLP_realize_sum_solitons a' b' c' d'
  refine ⟨net, fun x t ↦ ?_⟩
  rw [hnet x t, sum_eq_single_zero (by omega) _ (fun j hj0 ↦ by
    have hj : j ≠ 0 := fun h ↦ hj0 (congrArg Fin.val h); simp [c', hj])]
  simp [a', b', c', d']

end KdVPAFMLP

export KdVPAFMLP (exists_kdvPAFMLP_realize_soliton exists_kdvPAFMLP_realize_sum_solitons)

end HeterogeneousNetwork

/-! ### 4. Learning-Rate Schedulers -/

section LearningRateSchedulers

/-- Exponential learning-rate decay factor `γ = (η_min / η_s) ^ (1 / N)` for `N` epochs. -/
noncomputable def exponentialLRDecay (η_s η_min : ℝ) (N : ℕ) : ℝ :=
  (η_min / η_s) ^ ((N : ℝ)⁻¹)

lemma exponentialLRDecay_def (η_s η_min : ℝ) (N : ℕ) :
    exponentialLRDecay η_s η_min N = (η_min / η_s) ^ ((N : ℝ)⁻¹) := by rfl

/-- `ExponentialLR` learning rate `η_s * γ ^ k` at epoch `k` with initial learning rate `η_s`,
target minimum `η_min`, and total epoch count `N`. -/
noncomputable def exponentialLR (η_s η_min : ℝ) (N k : ℕ) : ℝ :=
  η_s * (exponentialLRDecay η_s η_min N) ^ k

lemma exponentialLR_def (η_s η_min : ℝ) (N k : ℕ) :
    exponentialLR η_s η_min N k = η_s * (exponentialLRDecay η_s η_min N) ^ k := by rfl

/-- `StepLR^γ_E` learning rate `η_s * γ ^ (k / E)` at epoch `k`. -/
def stepLR (η_s γ : ℝ) (E k : ℕ) : ℝ := η_s * γ ^ (k / E)

lemma stepLR_def (η_s γ : ℝ) (E k : ℕ) : stepLR η_s γ E k = η_s * γ ^ (k / E) := by rfl

/-- At epoch `0`, `exponentialLR` equals the initial learning rate `η_s`. -/
@[simp, grind =] theorem exponentialLR_zero (η_s η_min : ℝ) (N : ℕ) :
    exponentialLR η_s η_min N 0 = η_s := by simp [exponentialLR_def]

/-- For `0 < η_s`, `0 < η_min`, and `0 < N`, `exponentialLR` reaches `η_min` at epoch `N`. -/
theorem exponentialLR_end {η_s η_min : ℝ} (hηs : 0 < η_s) (hηmin : 0 < η_min)
    {N : ℕ} (hN : 0 < N) : exponentialLR η_s η_min N N = η_min := by
  rw [exponentialLR_def, exponentialLRDecay_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (div_nonneg hηmin.le hηs.le)]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [inv_mul_cancel₀ hN_ne, Real.rpow_one, mul_div_cancel₀ _ hηs.ne']

/-- If `0 < η_s` and `0 ≤ η_min ≤ η_s`, then `exponentialLR η_s η_min N` is antitone in the
epoch index `k`. -/
theorem exponentialLR_antitone {η_s η_min : ℝ} (hηs : 0 < η_s) (hηmin : 0 ≤ η_min)
    (hle : η_min ≤ η_s) (N : ℕ) : Antitone (exponentialLR η_s η_min N) := by
  intro k₁ k₂ hk; rw [exponentialLR_def, exponentialLR_def]
  have hdiv_nonneg : 0 ≤ η_min / η_s := div_nonneg hηmin hηs.le
  have hdiv_le_one : η_min / η_s ≤ 1 := (div_le_one hηs).mpr hle
  have hγ_nonneg : 0 ≤ exponentialLRDecay η_s η_min N := Real.rpow_nonneg hdiv_nonneg _
  have hγ_le_one : exponentialLRDecay η_s η_min N ≤ 1 :=
    Real.rpow_le_one hdiv_nonneg hdiv_le_one (inv_nonneg.mpr (Nat.cast_nonneg N))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hγ_nonneg hγ_le_one hk) hηs.le

/-- At epoch `0`, `stepLR` equals the initial learning rate `η_s`. -/
@[simp, grind =] theorem stepLR_zero (η_s γ : ℝ) (E : ℕ) :
    stepLR η_s γ E 0 = η_s := by simp [stepLR_def]

/-- If `0 ≤ η_s` and `0 ≤ γ ≤ 1`, then `stepLR η_s γ E` is antitone in the epoch index `k`. -/
theorem stepLR_antitone {η_s γ : ℝ} (hηs : 0 ≤ η_s) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (E : ℕ) :
    Antitone (stepLR η_s γ E) := by
  intro k₁ k₂ hk; rw [stepLR_def, stepLR_def]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hγ₀ hγ₁ (Nat.div_le_div_right hk)) hηs

/-- Stepping `stepLR` by one period `E > 0` multiplies the learning rate by `γ`. -/
theorem stepLR_add_period (η_s γ : ℝ) {E : ℕ} (hE : 0 < E) (k : ℕ) :
    stepLR η_s γ E (k + E) = γ * stepLR η_s γ E k := by
  rw [stepLR_def, stepLR_def, Nat.add_div_right k hE, pow_succ]; ring

end LearningRateSchedulers

end Papers.arxiv_2304_02282

end
