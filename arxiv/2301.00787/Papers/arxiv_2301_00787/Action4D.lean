module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, J. Aldair
   Pantoja-Gonzalez, "The Hamilton-Jacobi analysis for higher-order modified gravity",
   arXiv:2301.00787 (v1), https://arxiv.org/abs/2301.00787. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00787/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2301_00787.TensorCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Linearized 4D Einstein-Chern-Simons Action, Variation, Bianchi Identities, and Gauge Invariance

Formalizes the covariant linearized Einstein-Chern-Simons action `S[h]` on Minkowski spacetime
with `θ = t / Ω`, `g_{μν} = η_{μν} + h_{μν}`, linearized 4D Ricci, Einstein, and Cotton
tensors, Gateaux variation (`eomTensor4D`), 4D contracted Bianchi identities, and linearized
diffeomorphism invariance under standard Lean axioms.

## Main declarations

- `ip4`, `integral_pairing4_eq_ip4`: spacetime `L²` pairing and integration-by-parts helpers.
- `thetaField`, `perturbedMetric`, `muOf`, `trace4S`, `div4S`: `θ`, `η + h`, `μ = 2 Ω`, trace,
  and 4-divergence.
- `linRicci4`, `linEinstein4`, `cottonHalf`, `linCotton4`, `action4D`: 4D tensors and action.
- `einsteinBilin`, `linEinstein4_bilinear_symm`, `linCotton4_bilinear_symm`: `L²` symmetry.
- `eomCottonHalf`, `eomTensor4D`, `hasDerivAt_action4D`, `hasDerivAt_action4D_eom`: variation.
- `div4S_linEinstein4`, `div4S_linCotton4`, `div4S_eomTensor4D`: 4D contracted Bianchi.
- `gaugeShift4`, `*_gaugeShift4`, `action4D_add_gaugeShift4`: linearized gauge invariance.

## Source correspondence & errata

`arXiv:2301.00787v1`, Section II: `θ = t/Ω`, `g_{μν} = η_{μν} + h_{μν}`, `S[h]`, variation, and
gauge transformations `δ h_{μν} = ∂_μ ξ_ν + ∂_ν ξ_μ`. Note that the source variation formula
omits `(μ ↔ ν)` symmetrization of the `1/μ` Cotton term (a factor of `2` relative to
`2 • (G^{lin} + C^{lin})`) and writes `ε^{0μλγ}` for `ε_0{}^{μλγ}` (`eps04`).
-/

public section

namespace Papers.arxiv_2301_00787

noncomputable section

open scoped BigOperators ContDiff Laplacian LineDeriv Matrix RealInnerProductSpace SchwartzMap

section SchwartzL2Pairing
/-- Spacetime `L²` inner product of two real Schwartz fields on `Spacetime4`. -/
def ip4 (f g : 𝓢(Spacetime4, ℝ)) : ℝ := ∫ x : Spacetime4, f x * g x
theorem ip4_def (f g : 𝓢(Spacetime4, ℝ)) : ip4 f g = ∫ x : Spacetime4, f x * g x := by rw [ip4]
theorem ip4_comm (f g : 𝓢(Spacetime4, ℝ)) : ip4 f g = ip4 g f := by simp only [ip4, mul_comm]
theorem ip4_zero_left (g : 𝓢(Spacetime4, ℝ)) : ip4 0 g = 0 := by simp [ip4]
theorem ip4_zero_right (f : 𝓢(Spacetime4, ℝ)) : ip4 f 0 = 0 := by simp [ip4]
theorem ip4_add_left (f₁ f₂ g : 𝓢(Spacetime4, ℝ)) : ip4 (f₁ + f₂) g = ip4 f₁ g + ip4 f₂ g := by
  simp only [ip4, add_apply, add_mul]
  exact MeasureTheory.integral_add (integrable_schwartz4_mul f₁ g) (integrable_schwartz4_mul f₂ g)
theorem ip4_add_right (f g₁ g₂ : 𝓢(Spacetime4, ℝ)) : ip4 f (g₁ + g₂) = ip4 f g₁ + ip4 f g₂ := by
  rw [ip4_comm, ip4_add_left, ip4_comm g₁ f, ip4_comm g₂ f]
theorem ip4_neg_left (f g : 𝓢(Spacetime4, ℝ)) : ip4 (-f) g = -ip4 f g := by
  simp only [ip4, neg_apply, neg_mul, MeasureTheory.integral_neg]
theorem ip4_neg_right (f g : 𝓢(Spacetime4, ℝ)) : ip4 f (-g) = -ip4 f g := by
  rw [ip4_comm, ip4_neg_left, ip4_comm g f]
theorem ip4_sub_left (f₁ f₂ g : 𝓢(Spacetime4, ℝ)) : ip4 (f₁ - f₂) g = ip4 f₁ g - ip4 f₂ g := by
  rw [sub_eq_add_neg, ip4_add_left, ip4_neg_left, ← sub_eq_add_neg]
theorem ip4_sub_right (f g₁ g₂ : 𝓢(Spacetime4, ℝ)) : ip4 f (g₁ - g₂) = ip4 f g₁ - ip4 f g₂ := by
  rw [ip4_comm, ip4_sub_left, ip4_comm g₁ f, ip4_comm g₂ f]
theorem ip4_smul_left (c : ℝ) (f g : 𝓢(Spacetime4, ℝ)) : ip4 (c • f) g = c * ip4 f g := by
  simp only [ip4, smul_apply, smul_eq_mul, mul_assoc, MeasureTheory.integral_const_mul]
theorem ip4_smul_right (c : ℝ) (f g : 𝓢(Spacetime4, ℝ)) : ip4 f (c • g) = c * ip4 f g := by
  rw [ip4_comm, ip4_smul_left, ip4_comm g f]
theorem ip4_sum_left {ι : Type*} (s : Finset ι) (f : ι → 𝓢(Spacetime4, ℝ))
    (g : 𝓢(Spacetime4, ℝ)) : ip4 (∑ i ∈ s, f i) g = ∑ i ∈ s, ip4 (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip4_zero_left]
  | @insert a s ha ih => rw [Finset.sum_insert ha, ip4_add_left, ih, Finset.sum_insert ha]
theorem ip4_sum_right {ι : Type*} (s : Finset ι) (f : 𝓢(Spacetime4, ℝ))
    (g : ι → 𝓢(Spacetime4, ℝ)) : ip4 f (∑ i ∈ s, g i) = ∑ i ∈ s, ip4 f (g i) := by
  rw [ip4_comm, ip4_sum_left]; exact Finset.sum_congr rfl fun i _ ↦ ip4_comm (g i) f
/-- Integration by parts shifting `sd4 μ` from the right factor to the left factor. -/
theorem ip4_sd4_right (μ : Fin 4) (f g : 𝓢(Spacetime4, ℝ)) :
    ip4 f (sd4 μ g) = -ip4 (sd4 μ f) g := integral_mul_sd4_eq_neg f g μ
/-- Integration by parts shifting `sd4 μ` from the left factor to the right factor. -/
theorem ip4_sd4_left (μ : Fin 4) (f g : 𝓢(Spacetime4, ℝ)) :
    ip4 (sd4 μ f) g = -ip4 f (sd4 μ g) := by rw [ip4_sd4_right, neg_neg]
/-- Swapping `sd4 μ` and `sd4 ν` across the two arguments of `ip4`. -/
theorem ip4_sd4_sd4_swap (μ ν : Fin 4) (f g : 𝓢(Spacetime4, ℝ)) :
    ip4 (sd4 μ f) (sd4 ν g) = ip4 (sd4 ν f) (sd4 μ g) := by
  rw [ip4_sd4_left, sd4_comm μ ν, ip4_sd4_right, neg_neg]
/-- Self-adjointness of `slap4Spatial` under `ip4`. -/
theorem ip4_slap4Spatial_right (f g : 𝓢(Spacetime4, ℝ)) :
    ip4 f (slap4Spatial g) = ip4 (slap4Spatial f) g := integral_mul_slap4Spatial_eq_left f g
/-- Integration by parts expanding `ip4 f (slap4Spatial g)` into spatial first derivatives. -/
theorem ip4_slap4Spatial_eq_neg_sum (f g : 𝓢(Spacetime4, ℝ)) :
    ip4 f (slap4Spatial g) = -∑ k : Fin 3, ip4 (sd4 k.succ f) (sd4 k.succ g) := by
  rw [show slap4Spatial g = ∑ k : Fin 3, sd4 k.succ (sd4 k.succ g) by
    ext x; simp [coe_slap4Spatial_apply], ip4_sum_right, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ ip4_sd4_right k.succ f (sd4 k.succ g)
/-- Self-adjointness of `sbox4` under `ip4`. -/
theorem ip4_sbox4_right (f g : 𝓢(Spacetime4, ℝ)) :
    ip4 f (sbox4 g) = ip4 (sbox4 f) g := integral_mul_sbox4_eq_left f g
/-- Integration by parts expanding `ip4 f (sbox4 g)` into Lorentzian first derivatives. -/
theorem ip4_sbox4_eq_neg_sum (f g : 𝓢(Spacetime4, ℝ)) :
    ip4 f (sbox4 g) = -∑ α : Fin 4, etaSign α * ip4 (sd4 α f) (sd4 α g) := by
  rw [sbox4_eq_neg_sd4_add_slap4Spatial, ip4_add_right, ip4_neg_right, ip4_sd4_right, neg_neg,
    ip4_slap4Spatial_eq_neg_sum, Fin.sum_univ_succ (n := 3), etaSign_zero]
  simp only [etaSign_succ, one_mul, neg_mul]; ring
/-- Integrability of a single finite sum of products of real Schwartz fields. -/
theorem integrable_ip4_sum₁ {ι : Type*} [Fintype ι] (A B : ι → 𝓢(Spacetime4, ℝ)) :
    MeasureTheory.Integrable (fun x : Spacetime4 ↦ ∑ i, A i x * B i x) :=
  MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ integrable_schwartz4_mul (A i) (B i)
/-- Integrability of a double finite sum of products of real Schwartz fields. -/
theorem integrable_ip4_sum₂ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A B : ι₁ → ι₂ → 𝓢(Spacetime4, ℝ)) :
    MeasureTheory.Integrable (fun x : Spacetime4 ↦ ∑ i, ∑ j, A i j x * B i j x) :=
  MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ integrable_ip4_sum₁ (A i) (B i)
/-- Integrability of a triple finite sum of products of real Schwartz fields. -/
theorem integrable_ip4_sum₃ {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (A B : ι₁ → ι₂ → ι₃ → 𝓢(Spacetime4, ℝ)) :
    MeasureTheory.Integrable (fun x : Spacetime4 ↦ ∑ i, ∑ j, ∑ k, A i j k x * B i j k x) :=
  MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ integrable_ip4_sum₂ (A i) (B i)
/-- Integral of a single finite sum of products of real Schwartz fields in terms of `ip4`. -/
theorem integral_ip4_sum₁ {ι : Type*} [Fintype ι] (A B : ι → 𝓢(Spacetime4, ℝ)) :
    (∫ x : Spacetime4, ∑ i, A i x * B i x) = ∑ i, ip4 (A i) (B i) :=
  MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ integrable_schwartz4_mul (A i) (B i)
/-- Integral of a double finite sum of products of real Schwartz fields in terms of `ip4`. -/
theorem integral_ip4_sum₂ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A B : ι₁ → ι₂ → 𝓢(Spacetime4, ℝ)) :
    (∫ x : Spacetime4, ∑ i, ∑ j, A i j x * B i j x) = ∑ i, ∑ j, ip4 (A i j) (B i j) := by
  rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ integrable_ip4_sum₁ (A i) (B i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_ip4_sum₁ (A i) (B i)
/-- Integral of a triple finite sum of products of real Schwartz fields in terms of `ip4`. -/
theorem integral_ip4_sum₃ {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (A B : ι₁ → ι₂ → ι₃ → 𝓢(Spacetime4, ℝ)) :
    (∫ x : Spacetime4, ∑ i, ∑ j, ∑ k, A i j k x * B i j k x) =
      ∑ i, ∑ j, ∑ k, ip4 (A i j k) (B i j k) := by
  rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ integrable_ip4_sum₂ (A i) (B i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_ip4_sum₂ (A i) (B i)
/-- Pointwise sum of two integrable spacetime functions is integrable. -/
theorem int_add_pt {f g : Spacetime4 → ℝ} (hf : MeasureTheory.Integrable f)
    (hg : MeasureTheory.Integrable g) : MeasureTheory.Integrable (fun x ↦ f x + g x) := hf.add hg
/-- Pointwise difference of two integrable spacetime functions is integrable. -/
theorem int_sub_pt {f g : Spacetime4 → ℝ} (hf : MeasureTheory.Integrable f)
    (hg : MeasureTheory.Integrable g) : MeasureTheory.Integrable (fun x ↦ f x - g x) := hf.sub hg
/-- Linearity of the spacetime integral over pointwise addition. -/
theorem integral_add_fun {f g : Spacetime4 → ℝ} (hf : MeasureTheory.Integrable f)
    (hg : MeasureTheory.Integrable g) :
    ∫ x : Spacetime4, f x + g x = (∫ x : Spacetime4, f x) + ∫ x : Spacetime4, g x :=
  MeasureTheory.integral_add hf hg
/-- Linearity of the spacetime integral over pointwise subtraction. -/
theorem integral_sub_fun {f g : Spacetime4 → ℝ} (hf : MeasureTheory.Integrable f)
    (hg : MeasureTheory.Integrable g) :
    ∫ x : Spacetime4, f x - g x = (∫ x : Spacetime4, f x) - ∫ x : Spacetime4, g x :=
  MeasureTheory.integral_sub hf hg
/-- Integrability of a triple finite sum of integrable spacetime functions. -/
theorem integrable_sum3 {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {f : ι₁ → ι₂ → ι₃ → Spacetime4 → ℝ} (hf : ∀ i j k, MeasureTheory.Integrable (f i j k)) :
    MeasureTheory.Integrable (fun x : Spacetime4 ↦ ∑ i, ∑ j, ∑ k, f i j k x) :=
  MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ MeasureTheory.integrable_finsetSum
    Finset.univ fun j _ ↦ MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ hf i j k
/-- Linearity of the spacetime integral over a triple finite sum of integrable functions. -/
theorem integral_sum3 {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {f : ι₁ → ι₂ → ι₃ → Spacetime4 → ℝ} (hf : ∀ i j k, MeasureTheory.Integrable (f i j k)) :
    (∫ x : Spacetime4, ∑ i, ∑ j, ∑ k, f i j k x) = ∑ i, ∑ j, ∑ k, ∫ x, f i j k x := by
  have hk (i j) := MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ hf i j k
  have hj (i) := MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hk i j
  rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hj i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hk i j]
  exact Finset.sum_congr rfl fun j _ ↦
    MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hf i j k
/-- Splitting a 4-dimensional `etaSign`-weighted sum over `Fin 4` into `0` and spatial indices. -/
theorem sum_etaSign_mul (f : Fin 4 → ℝ) :
    ∑ μ : Fin 4, etaSign μ * f μ = -f 0 + ∑ i : Fin 3, f i.succ := by
  rw [Fin.sum_univ_succ, etaSign_zero, neg_one_mul]; simp only [etaSign_succ, one_mul]
/-- Splitting a 4-dimensional `etaSign`-weighted module sum into `0` and spatial indices. -/
theorem sum_etaSign_smul (f : Fin 4 → 𝓢(Spacetime4, ℝ)) :
    ∑ μ : Fin 4, etaSign μ • f μ = -f 0 + ∑ i : Fin 3, f i.succ := by
  rw [Fin.sum_univ_succ, etaSign_zero, neg_one_smul]; simp only [etaSign_succ, one_smul]
/-- Contraction of `eps3 i j k` against a tensor symmetric in its first two indices vanishes. -/
theorem sum_eps3_symm_fst_snd (k : Fin 3) (S : Fin 3 → Fin 3 → ℝ)
    (hS : ∀ i j, S i j = S j i) : ∑ i : Fin 3, ∑ j : Fin 3, eps3 i j k * S i j = 0 := by
  fin_cases k <;> simp [Fin.sum_univ_three, eps3_def, crossProduct, hS 0 1, hS 0 2, hS 1 2]
/-- Contraction of `eps3 i j k` against a tensor symmetric in its last two indices vanishes. -/
theorem sum_eps3_symm_snd_trd (i : Fin 3) (S : Fin 3 → Fin 3 → ℝ)
    (hS : ∀ j k, S j k = S k j) : ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k * S j k = 0 := by
  fin_cases i <;> simp [Fin.sum_univ_three, eps3_def, crossProduct, hS 0 1, hS 0 2, hS 1 2]
/-- Relabeling `i ↔ k` in a triple `eps3` contraction flips the overall sign. -/
theorem sum_eps3_swap_fst_trd (F : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k * F i j k =
      -∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k * F k j i := by
  rw [Finset.sum_comm]; nth_rw 2 [Finset.sum_comm]; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [eps3_swap_fst_trd i j k, neg_mul]
/-- Triple `eps3` contraction against a tensor symmetric in its first two indices vanishes. -/
theorem sum_ijk_eps3_symm_fst_snd (f : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hf : ∀ i j k, f i j k = f j i k) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k * f i j k = 0 := by
  have h1 (i : Fin 3) : ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k * f i j k =
      ∑ k : Fin 3, ∑ j : Fin 3, eps3 i j k * f i j k := Finset.sum_comm
  simp_rw [h1]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun k _ ↦ sum_eps3_symm_fst_snd k (f · · k) (fun i j ↦ hf i j k)
/-- Triple `eps3` contraction against a tensor symmetric in its last two indices vanishes. -/
theorem sum_ijk_eps3_symm_snd_trd (f : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hf : ∀ i j k, f i j k = f i k j) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k * f i j k = 0 :=
  Finset.sum_eq_zero fun i _ ↦ sum_eps3_symm_snd_trd i (f i · ·) (fun j k ↦ hf i j k)
/-- Pull the innermost sum out across three spatial index sums over `Fin 3`. -/
theorem sum3_pull_last {ι : Type*} [Fintype ι] (F : Fin 3 → Fin 3 → Fin 3 → ι → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : ι, F i j k l) =
      ∑ l : ι, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, F i j k l := by
  have hk (i j : Fin 3) : (∑ k : Fin 3, ∑ l : ι, F i j k l) =
      ∑ l : ι, ∑ k : Fin 3, F i j k l := Finset.sum_comm
  have hjk (i : Fin 3) : (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : ι, F i j k l) =
      ∑ l : ι, ∑ j : Fin 3, ∑ k : Fin 3, F i j k l := by simp_rw [hk]; exact Finset.sum_comm
  simp_rw [hjk]; exact Finset.sum_comm
/-- Distributivity of triple `eps3` contraction over addition. -/
theorem sum3_eps3_add (F G : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k * (F i j k + G i j k)) =
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k * F i j k) +
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k * G i j k) := by
  simp only [mul_add, Finset.sum_add_distrib]
/-- Distributivity of triple `eps3` contraction over subtraction. -/
theorem sum3_eps3_sub (F G : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k * (F i j k - G i j k)) =
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k * F i j k) -
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k * G i j k) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
end SchwartzL2Pairing

section ActionAndTensors4D
private theorem etaMat_symm (μ ν : Fin 4) : etaMat μ ν = etaMat ν μ := by
  simp only [etaMat_apply]; split_ifs <;> simp_all

/-- Background Chern-Simons coupling field `θ(x) = t / Ω = x₀ / Ω`. -/
def thetaField (Ω : ℝ) (x : Spacetime4) : ℝ := x 0 / Ω
theorem thetaField_def (Ω : ℝ) : thetaField Ω = fun x : Spacetime4 ↦ x 0 / Ω := by
  ext x; rw [thetaField]
@[simp] theorem thetaField_apply (Ω : ℝ) (x : Spacetime4) : thetaField Ω x = x 0 / Ω := by
  rw [thetaField]

/-- Linearly perturbed spacetime metric `g_{μν}(x) = η_{μν} + h_{μν}(x)`. -/
def perturbedMetric (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (x : Spacetime4) :
    Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν ↦ etaMat μ ν + h μ ν x
theorem perturbedMetric_def (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (x : Spacetime4) :
    perturbedMetric h x = Matrix.of fun μ ν ↦ etaMat μ ν + h μ ν x := by rw [perturbedMetric]
@[simp] theorem perturbedMetric_apply (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (x : Spacetime4)
    (μ ν : Fin 4) : perturbedMetric h x μ ν = etaMat μ ν + h μ ν x := by
  rw [perturbedMetric_def, Matrix.of_apply]
theorem perturbedMetric_symm {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ μ ν, h μ ν = h ν μ) (x : Spacetime4) (μ ν : Fin 4) :
    perturbedMetric h x μ ν = perturbedMetric h x ν μ := by
  simp only [perturbedMetric_apply, etaMat_symm μ ν, hsymm μ ν]

/-- Coupling parameter `μ = 2 Ω`. -/
def muOf (Ω : ℝ) : ℝ := 2 * Ω
theorem muOf_def : muOf = fun Ω ↦ 2 * Ω := by ext Ω; rw [muOf]
@[simp] theorem muOf_apply (Ω : ℝ) : muOf Ω = 2 * Ω := by rw [muOf]

/-- Minkowski trace `h^μ{}_μ = ∑ μ, η^{μμ} h_{μμ}` of a 4D Schwartz tensor field. -/
def trace4S (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) : 𝓢(Spacetime4, ℝ) :=
  ∑ μ : Fin 4, etaSign μ • h μ μ
theorem trace4S_def (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) :
    trace4S h = ∑ μ : Fin 4, etaSign μ • h μ μ := by rw [trace4S]
@[simp] theorem trace4S_apply (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (x : Spacetime4) :
    trace4S h x = ∑ μ : Fin 4, etaSign μ * h μ μ x := by rw [trace4S_def]; simp
theorem trace4S_add (u v : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) :
    trace4S (fun μ ν ↦ u μ ν + v μ ν) = trace4S u + trace4S v := by
  simp only [trace4S_def, smul_add, Finset.sum_add_distrib]
theorem trace4S_smul (c : ℝ) (u : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) :
    trace4S (fun μ ν ↦ c • u μ ν) = c • trace4S u := by
  simp only [trace4S_def, smul_comm _ c, Finset.smul_sum]

/-- Covariant 4-divergence `∂^μ h_{μν}` on `Spacetime4`. -/
def div4S (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (ν : Fin 4) : 𝓢(Spacetime4, ℝ) :=
  ∑ μ : Fin 4, etaSign μ • sd4 μ (h μ ν)
theorem div4S_def (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (ν : Fin 4) :
    div4S h ν = ∑ μ : Fin 4, etaSign μ • sd4 μ (h μ ν) := by rw [div4S]
@[simp] theorem div4S_apply (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (ν : Fin 4)
    (x : Spacetime4) : div4S h ν x = ∑ μ : Fin 4, etaSign μ * sd4 μ (h μ ν) x := by
  rw [div4S_def]; simp only [sum_apply, smul_apply, smul_eq_mul]
/-- Temporal component of `div4S h` for symmetric `h`. -/
theorem div4S_zero {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)} (hsymm : ∀ μ ν, h μ ν = h ν μ) :
    div4S h 0 = -sd4 0 (h 0 0) + ∑ i : Fin 3, sd4 i.succ (h 0 i.succ) := by
  rw [div4S_def, Fin.sum_univ_succ (n := 3), etaSign_zero, neg_one_smul]
  simp only [etaSign_succ, one_smul, hsymm _ 0]
/-- Spatial components of `div4S h` for symmetric `h`. -/
theorem div4S_succ {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ μ ν, h μ ν = h ν μ) (i : Fin 3) :
    div4S h i.succ = -sd4 0 (h 0 i.succ) + ∑ j : Fin 3, sd4 j.succ (h i.succ j.succ) := by
  rw [div4S_def, Fin.sum_univ_succ (n := 3), etaSign_zero, neg_one_smul]
  simp only [etaSign_succ, one_smul]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hsymm j.succ i.succ]
theorem div4S_add (u v : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (ν : Fin 4) :
    div4S (fun α β ↦ u α β + v α β) ν = div4S u ν + div4S v ν := by
  simp only [div4S_def, map_add, smul_add, Finset.sum_add_distrib]
theorem div4S_smul (c : ℝ) (u : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (ν : Fin 4) :
    div4S (fun α β ↦ c • u α β) ν = c • div4S u ν := by
  simp only [div4S_def, map_smul, smul_comm _ c, Finset.smul_sum]

private theorem sum_etaSign_sd4_sd4 (f : 𝓢(Spacetime4, ℝ)) :
    ∑ α : Fin 4, etaSign α • sd4 α (sd4 α f) = sbox4 f := by
  ext x
  have hfun (α : Fin 4) : (fun y ↦ d4 α (f : Spacetime4 → ℝ) y) = ⇑(sd4 α f) :=
    funext fun y ↦ (coe_sd4_apply α f y).symm
  simp only [sum_apply, smul_apply, smul_eq_mul, coe_sbox4_apply, box4_eq_sum,
    coe_sd4_apply, hfun]

/-- Linearized 4D Ricci tensor
`R^{lin}_{μν} = (1/2)(∂_μ ∂^λ h_{λν} + ∂_ν ∂^λ h_{λμ} - ∂_μ ∂_ν h^λ{}_λ - □ h_{μν})`. -/
def linRicci4 (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4) : 𝓢(Spacetime4, ℝ) :=
  (1 / 2 : ℝ) • ((∑ l : Fin 4, etaSign l • (sd4 μ (sd4 l (h l ν)) + sd4 ν (sd4 l (h l μ)))) -
    sd4 μ (sd4 ν (trace4S h)) - sbox4 (h μ ν))
theorem linRicci4_def (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4) :
    linRicci4 h μ ν = (1 / 2 : ℝ) •
      ((∑ l : Fin 4, etaSign l • (sd4 μ (sd4 l (h l ν)) + sd4 ν (sd4 l (h l μ)))) -
        sd4 μ (sd4 ν (trace4S h)) - sbox4 (h μ ν)) := by rw [linRicci4]
@[simp] theorem linRicci4_apply (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4)
    (x : Spacetime4) :
    linRicci4 h μ ν x = (1 / 2 : ℝ) *
      ((∑ l : Fin 4, etaSign l * (sd4 μ (sd4 l (h l ν)) x + sd4 ν (sd4 l (h l μ)) x)) -
        sd4 μ (sd4 ν (trace4S h)) x - sbox4 (h μ ν) x) := by
  rw [linRicci4_def]; simp only [smul_apply, smul_eq_mul, sub_apply, sum_apply, add_apply]
theorem linRicci4_symm {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ α β, h α β = h β α) (μ ν : Fin 4) : linRicci4 h μ ν = linRicci4 h ν μ := by
  have hs := Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ) ↦
    congrArg (etaSign l • ·) (add_comm (sd4 μ (sd4 l (h l ν))) (sd4 ν (sd4 l (h l μ))))
  simp only [linRicci4_def, hsymm μ ν, sd4_comm μ ν (trace4S h), hs]
theorem linRicci4_add (u v : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4) :
    linRicci4 (fun α β ↦ u α β + v α β) μ ν = linRicci4 u μ ν + linRicci4 v μ ν := by
  ext x; simp only [linRicci4_apply, add_apply, map_add, trace4S_add, mul_add,
    Finset.sum_add_distrib]; ring
theorem linRicci4_smul (c : ℝ) (u : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4) :
    linRicci4 (fun α β ↦ c • u α β) μ ν = c • linRicci4 u μ ν := by
  simp only [linRicci4_def, map_smul, trace4S_smul, ← smul_add, smul_comm _ c,
    ← Finset.smul_sum, ← smul_sub]
/-- Minkowski trace `R^{lin} = ∂^α (∂^β h_{βα}) - □ h^α{}_α` of `linRicci4`. -/
theorem trace_linRicci4 (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) :
    ∑ α : Fin 4, etaSign α • linRicci4 h α α =
      (∑ α : Fin 4, etaSign α • sd4 α (div4S h α)) - sbox4 (trace4S h) := by
  have h1 (α : Fin 4) : etaSign α • (1 / 2 : ℝ) • ∑ l : Fin 4, etaSign l •
      (sd4 α (sd4 l (h l α)) + sd4 α (sd4 l (h l α))) = etaSign α • sd4 α (div4S h α) := by
    simp only [div4S_def, map_sum, map_smul, Finset.smul_sum, smul_add, smul_smul]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [← add_smul]; congr 1; ring
  have h2 : ∑ α : Fin 4, etaSign α • (1 / 2 : ℝ) • sd4 α (sd4 α (trace4S h)) =
      (1 / 2 : ℝ) • sbox4 (trace4S h) := by
    simp_rw [smul_comm (etaSign _) (1 / 2 : ℝ), ← Finset.smul_sum, sum_etaSign_sd4_sd4]
  have h3 : ∑ α : Fin 4, etaSign α • (1 / 2 : ℝ) • sbox4 (h α α) =
      (1 / 2 : ℝ) • sbox4 (trace4S h) := by
    simp only [trace4S_def, map_sum, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
  simp only [linRicci4_def, smul_sub, Finset.sum_sub_distrib, h1, h2, h3]
  ext x; simp only [sub_apply, smul_apply, smul_eq_mul]; ring

/-- Linearized 4D Einstein tensor `G^{lin}_{μν} = R^{lin}_{μν} - (1/2) η_{μν} R^{lin}`. -/
def linEinstein4 (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4) : 𝓢(Spacetime4, ℝ) :=
  linRicci4 h μ ν - (1 / 2 : ℝ) • etaMat μ ν • (∑ α : Fin 4, etaSign α • linRicci4 h α α)
theorem linEinstein4_def (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4) :
    linEinstein4 h μ ν = linRicci4 h μ ν -
      (1 / 2 : ℝ) • etaMat μ ν • (∑ α : Fin 4, etaSign α • linRicci4 h α α) := by
  rw [linEinstein4]
@[simp] theorem linEinstein4_apply (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4)
    (x : Spacetime4) :
    linEinstein4 h μ ν x = linRicci4 h μ ν x -
      (1 / 2 : ℝ) * etaMat μ ν * ∑ α : Fin 4, etaSign α * linRicci4 h α α x := by
  rw [linEinstein4_def]; simp only [sub_apply, smul_apply, smul_eq_mul, sum_apply, mul_assoc]
theorem linEinstein4_symm {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ α β, h α β = h β α) (μ ν : Fin 4) :
    linEinstein4 h μ ν = linEinstein4 h ν μ := by
  simp only [linEinstein4_def, linRicci4_symm hsymm μ ν, etaMat_symm μ ν]
theorem linEinstein4_add (u v : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4) :
    linEinstein4 (fun α β ↦ u α β + v α β) μ ν = linEinstein4 u μ ν + linEinstein4 v μ ν := by
  simp only [linEinstein4_def, linRicci4_add, smul_add, Finset.sum_add_distrib]; abel
theorem linEinstein4_smul (c : ℝ) (u : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4) :
    linEinstein4 (fun α β ↦ c • u α β) μ ν = c • linEinstein4 u μ ν := by
  simp only [linEinstein4_def, linRicci4_smul, smul_comm _ c, ← Finset.smul_sum, smul_sub]

/-- Unsymmetrized Cotton contraction `ε_{0μλγ} ∂^λ (□ h^γ{}_ν - ∂_ν ∂_α h^{αγ})`. -/
def cottonHalf (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4) : 𝓢(Spacetime4, ℝ) :=
  ∑ l : Fin 4, ∑ g : Fin 4, (etaSign l * etaSign g * eps04 μ l g) •
    sd4 l (sbox4 (h g ν) - sd4 ν (∑ α : Fin 4, etaSign α • sd4 α (h α g)))
theorem cottonHalf_def (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4) :
    cottonHalf h μ ν = ∑ l : Fin 4, ∑ g : Fin 4, (etaSign l * etaSign g * eps04 μ l g) •
      sd4 l (sbox4 (h g ν) - sd4 ν (∑ α : Fin 4, etaSign α • sd4 α (h α g))) := by rw [cottonHalf]
@[simp] theorem cottonHalf_apply (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4)
    (x : Spacetime4) :
    cottonHalf h μ ν x = ∑ l : Fin 4, ∑ g : Fin 4, (etaSign l * etaSign g * eps04 μ l g) *
      sd4 l (sbox4 (h g ν) - sd4 ν (∑ α : Fin 4, etaSign α • sd4 α (h α g))) x := by
  rw [cottonHalf_def]; simp only [sum_apply, smul_apply, smul_eq_mul]
@[simp] theorem cottonHalf_zero_left (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (ν : Fin 4) :
    cottonHalf h 0 ν = 0 := by simp [cottonHalf_def]
/-- Spatial first-index expansion of `cottonHalf` in terms of `eps3` and `div4S`. -/
theorem cottonHalf_succ_left (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (i : Fin 3) (ν : Fin 4) :
    cottonHalf h i.succ ν = ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k •
      sd4 j.succ (sbox4 (h k.succ ν) - sd4 ν (div4S h k.succ)) := by
  rw [cottonHalf_def, Fin.sum_univ_succ]
  simp only [eps04_zero_mid, mul_zero, zero_smul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Fin.sum_univ_succ]
  simp only [eps04_zero_right, mul_zero, zero_smul, zero_add, etaSign_succ, one_mul, eps04_succ,
    div4S_def]
theorem cottonHalf_add (u v : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4) :
    cottonHalf (fun α β ↦ u α β + v α β) μ ν = cottonHalf u μ ν + cottonHalf v μ ν := by
  ext x; simp only [cottonHalf_apply, add_apply, map_add, map_sub, sub_apply, map_sum, sum_apply,
    map_smul, smul_apply, smul_eq_mul, Finset.mul_sum, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]; ring
theorem cottonHalf_smul (c : ℝ) (u : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4) :
    cottonHalf (fun α β ↦ c • u α β) μ ν = c • cottonHalf u μ ν := by
  simp only [cottonHalf_def, map_smul, map_sub, smul_comm _ c, ← Finset.smul_sum, ← smul_sub]

/-- Linearized 4D Cotton tensor `C^{lin}_{μν}`. -/
def linCotton4 (Ω : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4) :
    𝓢(Spacetime4, ℝ) := -(1 / (4 * Ω)) • (cottonHalf h μ ν + cottonHalf h ν μ)
theorem linCotton4_def (Ω : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4) :
    linCotton4 Ω h μ ν = -(1 / (4 * Ω)) • (cottonHalf h μ ν + cottonHalf h ν μ) := by
  rw [linCotton4]
@[simp] theorem linCotton4_apply (Ω : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4)
    (x : Spacetime4) :
    linCotton4 Ω h μ ν x = -(1 / (4 * Ω)) * (cottonHalf h μ ν x + cottonHalf h ν μ x) := by
  rw [linCotton4_def]; simp only [smul_apply, smul_eq_mul, add_apply]
theorem linCotton4_symm (Ω : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4) :
    linCotton4 Ω h μ ν = linCotton4 Ω h ν μ := by rw [linCotton4_def, linCotton4_def, add_comm]
theorem linCotton4_add (Ω : ℝ) (u v : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4) :
    linCotton4 Ω (fun α β ↦ u α β + v α β) μ ν = linCotton4 Ω u μ ν + linCotton4 Ω v μ ν := by
  simp only [linCotton4_def, cottonHalf_add, smul_add]; abel
theorem linCotton4_smul (Ω c : ℝ) (u : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4) :
    linCotton4 Ω (fun α β ↦ c • u α β) μ ν = c • linCotton4 Ω u μ ν := by
  simp only [linCotton4_def, cottonHalf_smul, ← smul_add, smul_comm _ c]

/-- Covariant 4D linearized Einstein-Chern-Simons action `S[h]`. -/
def action4D (Ω : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) : ℝ :=
  -(1 / 2 : ℝ) * ∫ x : Spacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4,
    etaSign μ * etaSign ν * h μ ν x * (linEinstein4 h μ ν x + linCotton4 Ω h μ ν x)
theorem action4D_def (Ω : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) :
    action4D Ω h = -(1 / 2 : ℝ) * ∫ x : Spacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      etaSign μ * etaSign ν * h μ ν x * (linEinstein4 h μ ν x + linCotton4 Ω h μ ν x) := by
  rw [action4D]
/-- Expressing the spacetime integral of a contracted tensor pair via `ip4`. -/
theorem integral_pairing4_eq_ip4 (u v : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) :
    (∫ x : Spacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4, etaSign μ * etaSign ν * u μ ν x * v μ ν x) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, etaSign μ * etaSign ν * ip4 (u μ ν) (v μ ν) := by
  rw [show (fun x : Spacetime4 ↦ ∑ μ : Fin 4, ∑ ν : Fin 4,
    etaSign μ * etaSign ν * u μ ν x * v μ ν x) = fun x ↦ ∑ μ : Fin 4, ∑ ν : Fin 4,
      ((etaSign μ * etaSign ν) • u μ ν) x * v μ ν x by
    ext x; simp only [smul_apply, smul_eq_mul, mul_assoc], integral_ip4_sum₂]
  exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ip4_smul_left _ _ _
/-- Covariant action `action4D` expressed as a finite `ip4` pairing sum. -/
theorem action4D_eq_ip4 (Ω : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) :
    action4D Ω h = -(1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, etaSign μ * etaSign ν *
      (ip4 (h μ ν) (linEinstein4 h μ ν) + ip4 (h μ ν) (linCotton4 Ω h μ ν)) := by
  rw [action4D_def, show (fun x : Spacetime4 ↦ ∑ μ : Fin 4, ∑ ν : Fin 4,
      etaSign μ * etaSign ν * h μ ν x * (linEinstein4 h μ ν x + linCotton4 Ω h μ ν x)) =
    fun x ↦ ∑ μ : Fin 4, ∑ ν : Fin 4,
      etaSign μ * etaSign ν * h μ ν x * (linEinstein4 h μ ν + linCotton4 Ω h μ ν) x from rfl,
    integral_pairing4_eq_ip4]; simp only [ip4_add_right]
end ActionAndTensors4D

section BilinearSymmetry4D
/-- Symmetric bilinear form associated with the Einstein pairing `u^{μν} G^{lin}_{μν}(v)`. -/
def einsteinBilin (u v : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
      etaSign μ * etaSign ν * etaSign α * ip4 (sd4 α (u μ ν)) (sd4 α (v μ ν)) -
    (1 / 2 : ℝ) * ∑ α : Fin 4, etaSign α * ip4 (sd4 α (trace4S u)) (sd4 α (trace4S v)) -
    ∑ ν : Fin 4, etaSign ν * ip4 (div4S u ν) (div4S v ν) +
    (1 / 2 : ℝ) * ∑ α : Fin 4, etaSign α *
      (ip4 (div4S u α) (sd4 α (trace4S v)) + ip4 (sd4 α (trace4S u)) (div4S v α))
theorem einsteinBilin_def (u v : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) :
    einsteinBilin u v =
      (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
          etaSign μ * etaSign ν * etaSign α * ip4 (sd4 α (u μ ν)) (sd4 α (v μ ν)) -
        (1 / 2 : ℝ) * ∑ α : Fin 4, etaSign α * ip4 (sd4 α (trace4S u)) (sd4 α (trace4S v)) -
        ∑ ν : Fin 4, etaSign ν * ip4 (div4S u ν) (div4S v ν) +
        (1 / 2 : ℝ) * ∑ α : Fin 4, etaSign α *
          (ip4 (div4S u α) (sd4 α (trace4S v)) + ip4 (sd4 α (trace4S u)) (div4S v α)) := by
  rw [einsteinBilin]
theorem einsteinBilin_symm (u v : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) :
    einsteinBilin u v = einsteinBilin v u := by
  simp only [einsteinBilin_def]
  simp_rw [ip4_comm (sd4 _ (u _ _)), ip4_comm (sd4 _ (trace4S u)), ip4_comm (div4S u _)]
  congr 2; exact Finset.sum_congr rfl fun α _ ↦ by rw [add_comm]

/-- Integration by parts reduction of `∑ μ ν, η^{μμ} η^{νν} ⟨u_{μν}, G^{lin}_{μν}(v)⟩`. -/
theorem sum_ip4_linEinstein4_eq_einsteinBilin
    (u v : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (hu : ∀ μ ν, u μ ν = u ν μ) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, etaSign μ * etaSign ν * ip4 (u μ ν) (linEinstein4 v μ ν) =
      einsteinBilin u v := by
  have heta (μ : Fin 4) : ∑ ν : Fin 4, etaSign μ * etaSign ν *
      ip4 (u μ ν) ((1 / 2 : ℝ) • etaMat μ ν • ∑ α : Fin 4, etaSign α • linRicci4 v α α) =
      (1 / 2 : ℝ) * etaSign μ * ip4 (u μ μ) (∑ α : Fin 4, etaSign α • linRicci4 v α α) := by
    rw [Finset.sum_eq_single μ (fun ν _ hne ↦ by simp [etaMat_apply, hne.symm, ip4_zero_right])
      (fun hmem ↦ (hmem (Finset.mem_univ μ)).elim)]
    simp only [etaMat_apply, ↓reduceIte, ip4_smul_right]; rw [etaSign_mul_self, one_mul]; ring
  have htrace_part : ∑ μ : Fin 4, ∑ ν : Fin 4, etaSign μ * etaSign ν *
      ip4 (u μ ν) ((1 / 2 : ℝ) • etaMat μ ν • ∑ α : Fin 4, etaSign α • linRicci4 v α α) =
      (1 / 2 : ℝ) * ip4 (trace4S u)
        ((∑ α : Fin 4, etaSign α • sd4 α (div4S v α)) - sbox4 (trace4S v)) := by
    simp_rw [heta]; rw [trace4S_def, ip4_sum_left, Finset.mul_sum]
    simp_rw [ip4_smul_left, trace_linRicci4]; exact Finset.sum_congr rfl fun μ _ ↦ by ring
  have hA : ∑ μ : Fin 4, ∑ ν : Fin 4, etaSign μ * etaSign ν *
      ∑ l : Fin 4, etaSign l * ip4 (u μ ν) (sd4 μ (sd4 l (v l ν))) =
      -∑ ν : Fin 4, etaSign ν * ip4 (div4S u ν) (div4S v ν) := by
    simp_rw [fun μ ν l ↦ ip4_sd4_right μ (u μ ν) (sd4 l (v l ν)), Finset.mul_sum, mul_neg,
      Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun ν _ ↦ ?_)
    simp only [div4S_def, ip4_sum_right, ip4_sum_left, ip4_smul_right, ip4_smul_left,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
  have hB : ∑ μ : Fin 4, ∑ ν : Fin 4, etaSign μ * etaSign ν *
      ∑ l : Fin 4, etaSign l * ip4 (u μ ν) (sd4 ν (sd4 l (v l μ))) =
      -∑ ν : Fin 4, etaSign ν * ip4 (div4S u ν) (div4S v ν) := by
    rw [Finset.sum_comm, show ∑ ν : Fin 4, ∑ μ : Fin 4, etaSign μ * etaSign ν *
      ∑ l : Fin 4, etaSign l * ip4 (u μ ν) (sd4 ν (sd4 l (v l μ))) =
      ∑ ν : Fin 4, ∑ μ : Fin 4, etaSign ν * etaSign μ *
        ∑ l : Fin 4, etaSign l * ip4 (u ν μ) (sd4 ν (sd4 l (v l μ))) from
      Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ by rw [hu μ ν]; ring]
    exact hA
  have hC : ∑ μ : Fin 4, ∑ ν : Fin 4, etaSign μ * etaSign ν *
      ip4 (u μ ν) (sd4 μ (sd4 ν (trace4S v))) =
      -∑ ν : Fin 4, etaSign ν * ip4 (div4S u ν) (sd4 ν (trace4S v)) := by
    simp_rw [fun μ ν ↦ ip4_sd4_right μ (u μ ν) (sd4 ν (trace4S v)), mul_neg,
      Finset.sum_neg_distrib]
    rw [Finset.sum_comm]; refine congrArg Neg.neg (Finset.sum_congr rfl fun ν _ ↦ ?_)
    simp only [div4S_def, ip4_sum_left, ip4_smul_left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  have hD : ∑ μ : Fin 4, ∑ ν : Fin 4, etaSign μ * etaSign ν * ip4 (u μ ν) (sbox4 (v μ ν)) =
      -∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
        etaSign μ * etaSign ν * etaSign α * ip4 (sd4 α (u μ ν)) (sd4 α (v μ ν)) := by
    simp_rw [ip4_sbox4_eq_neg_sum, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
      Finset.sum_congr rfl fun α _ ↦ by ring)
  have hsplit (μ ν : Fin 4) : etaSign μ * etaSign ν * ip4 (u μ ν) (linRicci4 v μ ν) =
      (1 / 2 : ℝ) * (etaSign μ * etaSign ν *
        (∑ l : Fin 4, etaSign l * ip4 (u μ ν) (sd4 μ (sd4 l (v l ν)))) +
        etaSign μ * etaSign ν *
        (∑ l : Fin 4, etaSign l * ip4 (u μ ν) (sd4 ν (sd4 l (v l μ)))) -
        etaSign μ * etaSign ν * ip4 (u μ ν) (sd4 μ (sd4 ν (trace4S v))) -
        etaSign μ * etaSign ν * ip4 (u μ ν) (sbox4 (v μ ν))) := by
    simp only [linRicci4_def, ip4_smul_right, ip4_sub_right, ip4_sum_right, ip4_add_right,
      mul_add, Finset.sum_add_distrib]; ring
  have htr_id : ip4 (trace4S u)
      ((∑ α : Fin 4, etaSign α • sd4 α (div4S v α)) - sbox4 (trace4S v)) =
      (-∑ α : Fin 4, etaSign α * ip4 (sd4 α (trace4S u)) (div4S v α)) +
      ∑ α : Fin 4, etaSign α * ip4 (sd4 α (trace4S u)) (sd4 α (trace4S v)) := by
    rw [ip4_sub_right, ip4_sum_right, ip4_sbox4_eq_neg_sum]
    simp only [ip4_smul_right, ip4_sd4_right, mul_neg, Finset.sum_neg_distrib]; ring
  simp only [linEinstein4_def, ip4_sub_right, mul_sub, Finset.sum_sub_distrib,
    htrace_part, htr_id]
  simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hA, hB, hC, hD, einsteinBilin_def, mul_add, Finset.sum_add_distrib]; ring

/-- Symmetry (self-adjointness) of `linEinstein4` under the spacetime `L²` pairing. -/
theorem linEinstein4_bilinear_symm (u v : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (hu : ∀ μ ν, u μ ν = u ν μ) (hv : ∀ μ ν, v μ ν = v ν μ) :
    ∫ x : Spacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      etaSign μ * etaSign ν * u μ ν x * linEinstein4 v μ ν x =
    ∫ x : Spacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      etaSign μ * etaSign ν * v μ ν x * linEinstein4 u μ ν x := by
  rw [integral_pairing4_eq_ip4 u (linEinstein4 v), integral_pairing4_eq_ip4 v (linEinstein4 u),
    sum_ip4_linEinstein4_eq_einsteinBilin u v hu, sum_ip4_linEinstein4_eq_einsteinBilin v u hv,
    einsteinBilin_symm]

/-- Spatial Levi-Civita reduction of `∑ μ ν, η^{μμ} η^{νν} ⟨u_{μν}, C^{lin}_{μν}(v)⟩`. -/
theorem sum_ip4_linCotton4_eq (Ω : ℝ) (u v : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (hu : ∀ μ ν, u μ ν = u ν μ) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, etaSign μ * etaSign ν * ip4 (u μ ν) (linCotton4 Ω v μ ν) =
      -(1 / (2 * Ω)) * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
        ∑ ν : Fin 4, etaSign ν *
          ip4 (u i.succ ν) (sd4 j.succ (sbox4 (v k.succ ν) - sd4 ν (div4S v k.succ))) := by
  have h1 : ∑ μ : Fin 4, ∑ ν : Fin 4,
      etaSign μ * etaSign ν * (-(1 / (4 * Ω)) * ip4 (u μ ν) (cottonHalf v ν μ)) =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        etaSign μ * etaSign ν * (-(1 / (4 * Ω)) * ip4 (u μ ν) (cottonHalf v μ ν)) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun ν _ ↦
      Finset.sum_congr rfl fun μ _ ↦ by rw [hu ν μ]; ring)
  simp only [linCotton4_def, ip4_smul_right, ip4_add_right, mul_add, Finset.sum_add_distrib, h1,
    ← two_mul]
  rw [Fin.sum_univ_succ]
  simp only [cottonHalf_zero_left, ip4_zero_right, mul_zero, Finset.sum_const_zero, zero_add]
  have hinner (i : Fin 3) : ∑ ν : Fin 4, etaSign i.succ * etaSign ν *
      (-(1 / (4 * Ω)) * ip4 (u i.succ ν) (cottonHalf v i.succ ν)) =
      -(1 / (4 * Ω)) * ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k * ∑ ν : Fin 4, etaSign ν *
        ip4 (u i.succ ν) (sd4 j.succ (sbox4 (v k.succ ν) - sd4 ν (div4S v k.succ))) := by
    simp_rw [cottonHalf_succ_left, ip4_sum_right, ip4_smul_right, etaSign_succ, one_mul,
      Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun ν _ ↦ by ring
  simp_rw [hinner, ← Finset.mul_sum]; ring

/-- Symmetry (self-adjointness) of `linCotton4` under the spacetime `L²` pairing. -/
theorem linCotton4_bilinear_symm (Ω : ℝ) (u v : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (hu : ∀ μ ν, u μ ν = u ν μ) (hv : ∀ μ ν, v μ ν = v ν μ) :
    ∫ x : Spacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      etaSign μ * etaSign ν * u μ ν x * linCotton4 Ω v μ ν x =
    ∫ x : Spacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      etaSign μ * etaSign ν * v μ ν x * linCotton4 Ω u μ ν x := by
  rw [integral_pairing4_eq_ip4 u (linCotton4 Ω v), integral_pairing4_eq_ip4 v (linCotton4 Ω u),
    sum_ip4_linCotton4_eq Ω u v hu, sum_ip4_linCotton4_eq Ω v u hv]
  congr 1; simp_rw [map_sub, ip4_sub_right, mul_sub, Finset.sum_sub_distrib, sum3_eps3_sub]
  congr 1
  · have hstep (i j k : Fin 3) : ∑ ν : Fin 4, etaSign ν *
        ip4 (u i.succ ν) (sd4 j.succ (sbox4 (v k.succ ν))) =
        -∑ ν : Fin 4, etaSign ν * ip4 (v k.succ ν) (sd4 j.succ (sbox4 (u i.succ ν))) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun ν _ ↦ by
        rw [ip4_sd4_right, ip4_sbox4_right, ← sd4_sbox4, ip4_comm]; ring
    simp_rw [hstep, mul_neg, Finset.sum_neg_distrib]; rw [sum_eps3_swap_fst_trd, neg_neg]
  · have hdiv_red (a b : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (ha : ∀ μ ν, a μ ν = a ν μ)
        (i j k : Fin 3) : ∑ ν : Fin 4, etaSign ν *
          ip4 (a i.succ ν) (sd4 j.succ (sd4 ν (div4S b k.succ))) =
        ip4 (sd4 j.succ (div4S a i.succ)) (div4S b k.succ) := by
      calc ∑ ν : Fin 4, etaSign ν * ip4 (a i.succ ν) (sd4 j.succ (sd4 ν (div4S b k.succ)))
          = ∑ ν : Fin 4, ip4 (etaSign ν • sd4 ν (sd4 j.succ (a ν i.succ))) (div4S b k.succ) :=
              Finset.sum_congr rfl fun ν _ ↦ by
                rw [ha i.succ ν, sd4_comm j.succ ν, ip4_sd4_right, ip4_sd4_right, neg_neg,
                  sd4_comm j.succ ν, ip4_smul_left]
        _ = ip4 (sd4 j.succ (div4S a i.succ)) (div4S b k.succ) := by
              rw [← ip4_sum_left]; congr 1; rw [div4S_def, map_sum]
              exact Finset.sum_congr rfl fun ν _ ↦ by rw [map_smul, sd4_comm ν j.succ]
    have hflip (i j k : Fin 3) : ip4 (sd4 j.succ (div4S u i.succ)) (div4S v k.succ) =
        -ip4 (sd4 j.succ (div4S v k.succ)) (div4S u i.succ) := by rw [ip4_sd4_left, ip4_comm]
    simp_rw [hdiv_red u v hu, hdiv_red v u hv, hflip, mul_neg, Finset.sum_neg_distrib]
    rw [sum_eps3_swap_fst_trd (fun i j k ↦ ip4 (sd4 j.succ (div4S v k.succ)) (div4S u i.succ)),
      neg_neg]
end BilinearSymmetry4D

section EulerLagrangeVariation4D
/-- Unsymmetrized Cotton Euler-Lagrange bracket
`ε_{0αμγ} (∂^β ∂_ρ ∂_μ h^{ργ} - ∂_μ □ h^β{}_γ)`. -/
def eomCottonHalf (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (α β : Fin 4) :
    𝓢(Spacetime4, ℝ) :=
  ∑ l : Fin 4, ∑ g : Fin 4, (etaSign l * etaSign g * eps04 α l g) •
    (sd4 l (sd4 β (∑ ρ : Fin 4, etaSign ρ • sd4 ρ (h ρ g))) - sd4 l (sbox4 (h g β)))
theorem eomCottonHalf_def (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (α β : Fin 4) :
    eomCottonHalf h α β =
      ∑ l : Fin 4, ∑ g : Fin 4, (etaSign l * etaSign g * eps04 α l g) •
        (sd4 l (sd4 β (∑ ρ : Fin 4, etaSign ρ • sd4 ρ (h ρ g))) - sd4 l (sbox4 (h g β))) := by
  rw [eomCottonHalf]
/-- `eomCottonHalf` equals the negation of `cottonHalf`. -/
theorem eomCottonHalf_eq_neg_cottonHalf (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (α β : Fin 4) :
    eomCottonHalf h α β = -cottonHalf h α β := by
  simp only [eomCottonHalf_def, cottonHalf_def, map_sub, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun g _ ↦ by rw [← smul_neg, neg_sub]
theorem eomCottonHalf_add (u v : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (α β : Fin 4) :
    eomCottonHalf (fun μ ν ↦ u μ ν + v μ ν) α β = eomCottonHalf u α β + eomCottonHalf v α β := by
  simp only [eomCottonHalf_eq_neg_cottonHalf, cottonHalf_add, neg_add]
theorem eomCottonHalf_smul (c : ℝ) (u : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (α β : Fin 4) :
    eomCottonHalf (fun μ ν ↦ c • u μ ν) α β = c • eomCottonHalf u α β := by
  simp only [eomCottonHalf_eq_neg_cottonHalf, cottonHalf_smul, smul_neg]

/-- Symmetrized 4D Euler-Lagrange tensor matching `2 (G^{lin}_{αβ} + C^{lin}_{αβ})`. -/
def eomTensor4D (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (α β : Fin 4) :
    𝓢(Spacetime4, ℝ) :=
  -sbox4 (h α β) + etaMat α β • sbox4 (trace4S h) -
    etaMat α β • (∑ ρ : Fin 4, ∑ σ : Fin 4, (etaSign ρ * etaSign σ) • sd4 ρ (sd4 σ (h ρ σ))) -
    sd4 α (sd4 β (trace4S h)) +
    ∑ σ : Fin 4, etaSign σ • (sd4 α (sd4 σ (h β σ)) + sd4 β (sd4 σ (h α σ))) +
    (1 / μ) • (eomCottonHalf h α β + eomCottonHalf h β α)
theorem eomTensor4D_def (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (α β : Fin 4) :
    eomTensor4D μ h α β =
      -sbox4 (h α β) + etaMat α β • sbox4 (trace4S h) -
        etaMat α β • (∑ ρ : Fin 4, ∑ σ : Fin 4,
          (etaSign ρ * etaSign σ) • sd4 ρ (sd4 σ (h ρ σ))) -
        sd4 α (sd4 β (trace4S h)) +
        ∑ σ : Fin 4, etaSign σ • (sd4 α (sd4 σ (h β σ)) + sd4 β (sd4 σ (h α σ))) +
        (1 / μ) • (eomCottonHalf h α β + eomCottonHalf h β α) := by rw [eomTensor4D]
@[simp] theorem eomTensor4D_apply (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (α β : Fin 4)
    (x : Spacetime4) :
    eomTensor4D μ h α β x =
      -sbox4 (h α β) x + etaMat α β * sbox4 (trace4S h) x -
        etaMat α β * (∑ ρ : Fin 4, ∑ σ : Fin 4,
          (etaSign ρ * etaSign σ) * sd4 ρ (sd4 σ (h ρ σ)) x) -
        sd4 α (sd4 β (trace4S h)) x +
        ∑ σ : Fin 4, etaSign σ * (sd4 α (sd4 σ (h β σ)) x + sd4 β (sd4 σ (h α σ)) x) +
        (1 / μ) * (eomCottonHalf h α β x + eomCottonHalf h β α x) := by
  rw [eomTensor4D_def]
  simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, sum_apply,
    Finset.mul_sum, mul_add, mul_assoc]
theorem eomTensor4D_symm (μ : ℝ) {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ α β, h α β = h β α) (α β : Fin 4) :
    eomTensor4D μ h α β = eomTensor4D μ h β α := by
  have hsum : ∑ σ : Fin 4, etaSign σ • (sd4 α (sd4 σ (h β σ)) + sd4 β (sd4 σ (h α σ))) =
      ∑ σ : Fin 4, etaSign σ • (sd4 β (sd4 σ (h α σ)) + sd4 α (sd4 σ (h β σ))) :=
    Finset.sum_congr rfl fun σ _ ↦ by rw [add_comm]
  simp only [eomTensor4D_def, hsymm α β, etaMat_symm α β, sd4_comm α β (trace4S h), hsum,
    add_comm (eomCottonHalf h α β)]
theorem eomTensor4D_add (μ : ℝ) (u v : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (α β : Fin 4) :
    eomTensor4D μ (fun ρ σ ↦ u ρ σ + v ρ σ) α β = eomTensor4D μ u α β + eomTensor4D μ v α β := by
  ext x; simp only [eomTensor4D_apply, add_apply, map_add, trace4S_add, eomCottonHalf_add,
    mul_add, Finset.sum_add_distrib]; ring
theorem eomTensor4D_smul (μ c : ℝ) (u : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (α β : Fin 4) :
    eomTensor4D μ (fun ρ σ ↦ c • u ρ σ) α β = c • eomTensor4D μ u α β := by
  simp only [eomTensor4D_def, map_smul, trace4S_smul, eomCottonHalf_smul, smul_add, smul_sub,
    smul_neg, Finset.smul_sum]
  simp_rw [smul_comm c (etaMat α β), smul_comm c (etaSign _ * etaSign _), smul_comm c (etaSign _),
    smul_comm c (1 / μ)]

/-- `eomTensor4D μ h` equals `2 • (linEinstein4 h + linCotton4 (μ / 2) h)` for symmetric `h`. -/
theorem eomTensor4D_eq_two_smul (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (hsymm : ∀ α β, h α β = h β α) (α β : Fin 4) :
    eomTensor4D μ h α β = (2 : ℝ) • (linEinstein4 h α β + linCotton4 (μ / 2) h α β) := by
  have hE : (2 : ℝ) • linEinstein4 h α β =
      -sbox4 (h α β) + etaMat α β • sbox4 (trace4S h) -
        etaMat α β • (∑ ρ : Fin 4, ∑ σ : Fin 4,
          (etaSign ρ * etaSign σ) • sd4 ρ (sd4 σ (h ρ σ))) -
        sd4 α (sd4 β (trace4S h)) +
        ∑ σ : Fin 4, etaSign σ • (sd4 α (sd4 σ (h β σ)) + sd4 β (sd4 σ (h α σ))) := by
    rw [linEinstein4_def, smul_sub, linRicci4_def, smul_smul, trace_linRicci4,
      smul_comm (2 : ℝ) (1 / 2 : ℝ), smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 from by norm_num,
      show (1 / 2 : ℝ) * 2 = 1 from by norm_num, one_smul, one_smul]
    have hsig : ∑ σ : Fin 4, etaSign σ • (sd4 α (sd4 σ (h σ β)) + sd4 β (sd4 σ (h σ α))) =
        ∑ σ : Fin 4, etaSign σ • (sd4 α (sd4 σ (h β σ)) + sd4 β (sd4 σ (h α σ))) :=
      Finset.sum_congr rfl fun σ _ ↦ by rw [hsymm σ β, hsymm σ α]
    have hdiv : ∑ ρ : Fin 4, etaSign ρ • sd4 ρ (div4S h ρ) =
        ∑ ρ : Fin 4, ∑ σ : Fin 4, (etaSign ρ * etaSign σ) • sd4 ρ (sd4 σ (h ρ σ)) :=
      Finset.sum_congr rfl fun ρ _ ↦ by
        simp only [div4S_def, map_sum, map_smul, Finset.smul_sum, smul_smul]
        exact Finset.sum_congr rfl fun σ _ ↦ by rw [hsymm σ ρ]
    rw [hsig, hdiv, smul_sub]; abel
  have hC : (2 : ℝ) • linCotton4 (μ / 2) h α β =
      (1 / μ) • (eomCottonHalf h α β + eomCottonHalf h β α) := by
    ext x; simp only [linCotton4_apply, eomCottonHalf_eq_neg_cottonHalf, smul_apply, smul_eq_mul,
      neg_apply, add_apply]; ring
  rw [smul_add, hE, hC, eomTensor4D_def]

private def actionBilin (Ω : ℝ) (u v : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) : ℝ :=
  -(1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, etaSign α * etaSign β *
    (ip4 (u α β) (linEinstein4 v α β) + ip4 (u α β) (linCotton4 Ω v α β))

private theorem actionBilin_symm (Ω : ℝ) (u v : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (hu : ∀ α β, u α β = u β α) (hv : ∀ α β, v α β = v β α) :
    actionBilin Ω u v = actionBilin Ω v u := by
  simp only [actionBilin, mul_add, Finset.sum_add_distrib]; congr 2
  · rw [← integral_pairing4_eq_ip4 u (linEinstein4 v),
      ← integral_pairing4_eq_ip4 v (linEinstein4 u)]
    exact linEinstein4_bilinear_symm u v hu hv
  · rw [← integral_pairing4_eq_ip4 u (linCotton4 Ω v),
      ← integral_pairing4_eq_ip4 v (linCotton4 Ω u)]
    exact linCotton4_bilinear_symm Ω u v hu hv

private theorem actionBilin_add_smul (Ω ε : ℝ) (u v : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (hu : ∀ α β, u α β = u β α) (hv : ∀ α β, v α β = v β α) :
    actionBilin Ω (fun α β ↦ u α β + ε • v α β) (fun α β ↦ u α β + ε • v α β) =
      actionBilin Ω u u + ε * (2 * actionBilin Ω v u) + ε ^ 2 * actionBilin Ω v v := by
  have hadd_l (a b c) : actionBilin Ω (fun α β ↦ a α β + b α β) c =
      actionBilin Ω a c + actionBilin Ω b c := by
    simp only [actionBilin, ip4_add_left, mul_add, Finset.sum_add_distrib]; ring
  have hadd_r (a b c) : actionBilin Ω a (fun α β ↦ b α β + c α β) =
      actionBilin Ω a b + actionBilin Ω a c := by
    simp only [actionBilin, linEinstein4_add, linCotton4_add, ip4_add_right, mul_add,
      Finset.sum_add_distrib]; ring
  have hsmul_l (c a b) : actionBilin Ω (fun α β ↦ c • a α β) b = c * actionBilin Ω a b := by
    simp only [actionBilin, ip4_smul_left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  have hsmul_r (c a b) : actionBilin Ω a (fun α β ↦ c • b α β) = c * actionBilin Ω a b := by
    simp only [actionBilin, linEinstein4_smul, linCotton4_smul, ip4_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hadd_l, hadd_r, hadd_r, hsmul_l, hsmul_r, hsmul_l, hsmul_r,
    actionBilin_symm Ω u v hu hv]; ring

private theorem hasDerivAt_quadratic_zero (a b c : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ a + ε * b + ε ^ 2 * c) b 0 := by
  have hd := ((hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id (0 : ℝ)).mul_const b)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c)
  convert hd using 1; · ext ε; simp only [Pi.add_apply, id_eq]
  · norm_num

/-- Gateaux variation of `action4D Ω` at symmetric `h` in symmetric direction `δh`. -/
theorem hasDerivAt_action4D (Ω : ℝ) (h δh : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (hsymm : ∀ α β, h α β = h β α) (hδsymm : ∀ α β, δh α β = δh β α) :
    HasDerivAt (fun ε : ℝ ↦ action4D Ω (fun α β ↦ h α β + ε • δh α β))
      (-∫ x : Spacetime4, ∑ α : Fin 4, ∑ β : Fin 4,
        etaSign α * etaSign β * (linEinstein4 h α β x + linCotton4 Ω h α β x) * δh α β x) 0 := by
  have hquad : (fun ε : ℝ ↦ action4D Ω (fun α β ↦ h α β + ε • δh α β)) =
      fun ε : ℝ ↦ actionBilin Ω h h +
        ε * (2 * actionBilin Ω δh h) + ε ^ 2 * actionBilin Ω δh δh := by
    ext ε; rw [action4D_eq_ip4]; exact actionBilin_add_smul Ω ε h δh hsymm hδsymm
  have hlin : 2 * actionBilin Ω δh h =
      -∫ x : Spacetime4, ∑ α : Fin 4, ∑ β : Fin 4,
        etaSign α * etaSign β * (linEinstein4 h α β x + linCotton4 Ω h α β x) * δh α β x := by
    rw [show (fun x : Spacetime4 ↦ ∑ α : Fin 4, ∑ β : Fin 4,
        etaSign α * etaSign β * (linEinstein4 h α β x + linCotton4 Ω h α β x) * δh α β x) =
        fun x ↦ ∑ α : Fin 4, ∑ β : Fin 4,
          etaSign α * etaSign β * δh α β x * (linEinstein4 h α β + linCotton4 Ω h α β) x by
      ext x; exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
        simp only [add_apply]; ring, integral_pairing4_eq_ip4]
    simp only [actionBilin, ip4_add_right]; ring
  rw [hquad, ← hlin]; exact hasDerivAt_quadratic_zero _ _ _

/-- Gateaux variation of `action4D Ω` expressed in terms of `eomTensor4D (muOf Ω)`. -/
theorem hasDerivAt_action4D_eom (Ω : ℝ) (_hΩ : Ω ≠ 0)
    (h δh : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (hsymm : ∀ α β, h α β = h β α) (hδsymm : ∀ α β, δh α β = δh β α) :
    HasDerivAt (fun ε : ℝ ↦ action4D Ω (fun α β ↦ h α β + ε • δh α β))
      (-(1 / 2 : ℝ) * ∫ x : Spacetime4, ∑ α : Fin 4, ∑ β : Fin 4,
        etaSign α * etaSign β * eomTensor4D (muOf Ω) h α β x * δh α β x) 0 := by
  convert hasDerivAt_action4D Ω h δh hsymm hδsymm using 1
  have heom : (fun x : Spacetime4 ↦ ∑ α : Fin 4, ∑ β : Fin 4,
      etaSign α * etaSign β * eomTensor4D (muOf Ω) h α β x * δh α β x) =
      fun x ↦ 2 * ∑ α : Fin 4, ∑ β : Fin 4,
        etaSign α * etaSign β * (linEinstein4 h α β x + linCotton4 Ω h α β x) * δh α β x := by
    ext x; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦
      Finset.sum_congr rfl fun β _ ↦ ?_
    rw [eomTensor4D_eq_two_smul (muOf Ω) h hsymm α β,
      show muOf Ω / 2 = Ω by rw [muOf_apply]; ring]
    simp only [smul_apply, smul_eq_mul, add_apply]; ring
  rw [heom, MeasureTheory.integral_const_mul]; ring
end EulerLagrangeVariation4D

section BianchiAndGauge4D
/-- 4D contracted Bianchi identity for the linearized Einstein tensor: `∂^μ G^{lin}_{μν} = 0`. -/
theorem div4S_linEinstein4 {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ α β, h α β = h β α) (ν : Fin 4) : div4S (linEinstein4 h) ν = 0 := by
  rw [div4S_def]; simp only [linEinstein4_def, map_sub, smul_sub, Finset.sum_sub_distrib]
  have hpart2 : ∑ μ : Fin 4, etaSign μ • sd4 μ
      ((1 / 2 : ℝ) • etaMat μ ν • ∑ α : Fin 4, etaSign α • linRicci4 h α α) =
      (1 / 2 : ℝ) • (∑ α : Fin 4, etaSign α • sd4 ν (sd4 α (div4S h α)) -
        sd4 ν (sbox4 (trace4S h))) := by
    rw [Finset.sum_eq_single ν (fun μ _ hne ↦ by simp [etaMat_apply, hne])
      (fun hmem ↦ (hmem (Finset.mem_univ ν)).elim)]
    simp only [etaMat_apply, ↓reduceIte, map_smul, smul_smul]
    rw [mul_left_comm, etaSign_mul_self, mul_one, trace_linRicci4, map_sub, map_sum]
    congr 2; exact Finset.sum_congr rfl fun α _ ↦ map_smul (sd4 ν) (etaSign α) (sd4 α (div4S h α))
  have hA : ∑ μ : Fin 4, etaSign μ • sd4 μ (∑ l : Fin 4, etaSign l • sd4 μ (sd4 l (h l ν))) =
      ∑ l : Fin 4, etaSign l • sbox4 (sd4 l (h l ν)) := by
    simp only [map_sum, map_smul, Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [smul_comm _ (etaSign l), ← Finset.smul_sum, sum_etaSign_sd4_sd4]
  have hB : ∑ μ : Fin 4, etaSign μ • sd4 μ (∑ l : Fin 4, etaSign l • sd4 ν (sd4 l (h l μ))) =
      ∑ l : Fin 4, etaSign l • sd4 ν (sd4 l (div4S h l)) := by
    simp only [map_sum, map_smul, Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsw (μ : Fin 4) : etaSign μ • etaSign l • sd4 μ (sd4 ν (sd4 l (h l μ))) =
        etaSign l • sd4 ν (sd4 l (etaSign μ • sd4 μ (h μ l))) := by
      rw [smul_comm, hsymm l μ, sd4_comm μ ν, sd4_comm μ l, map_smul, map_smul]
    simp_rw [hsw, ← Finset.smul_sum]; rw [← map_sum, ← map_sum, ← div4S_def]
  have hC : ∑ μ : Fin 4, etaSign μ • sd4 μ (sd4 μ (sd4 ν (trace4S h))) =
      sd4 ν (sbox4 (trace4S h)) := by rw [sum_etaSign_sd4_sd4, ← sd4_sbox4]
  have hD : ∑ μ : Fin 4, etaSign μ • sd4 μ (sbox4 (h μ ν)) =
      ∑ l : Fin 4, etaSign l • sbox4 (sd4 l (h l ν)) :=
    Finset.sum_congr rfl fun l _ ↦ by rw [sd4_sbox4]
  have hterm (μ : Fin 4) : etaSign μ • sd4 μ (linRicci4 h μ ν) =
      (1 / 2 : ℝ) • ((etaSign μ • sd4 μ (∑ l : Fin 4, etaSign l • sd4 μ (sd4 l (h l ν))) +
        etaSign μ • sd4 μ (∑ l : Fin 4, etaSign l • sd4 ν (sd4 l (h l μ)))) -
        etaSign μ • sd4 μ (sd4 μ (sd4 ν (trace4S h))) -
        etaSign μ • sd4 μ (sbox4 (h μ ν))) := by
    simp only [linRicci4_def, map_smul, map_sub, smul_sub, smul_add, Finset.sum_add_distrib,
      map_add]
    simp_rw [smul_comm (etaSign μ) (1 / 2 : ℝ)]
  simp_rw [hterm, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hA, hB, hC, hD, hpart2, ← smul_sub]
  trans (1 / 2 : ℝ) • (0 : 𝓢(Spacetime4, ℝ))
  · congr 1; abel
  · exact smul_zero _

private theorem div4S_cottonHalf_left (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (ν : Fin 4) :
    ∑ μ : Fin 4, etaSign μ • sd4 μ (cottonHalf h μ ν) = 0 := by
  rw [Fin.sum_univ_succ]
  simp only [cottonHalf_zero_left, map_zero, smul_zero, zero_add, etaSign_succ, one_smul]
  ext x; simp only [cottonHalf_succ_left, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    zero_apply]
  exact sum_ijk_eps3_symm_fst_snd _ fun i j _ ↦ by rw [sd4_comm i.succ j.succ]

private theorem div4S_cottonHalf_right {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ α β, h α β = h β α) (ν : Fin 4) :
    ∑ μ : Fin 4, etaSign μ • sd4 μ (cottonHalf h ν μ) = 0 := by
  induction ν using Fin.cases with
  | zero => simp only [cottonHalf_zero_left, map_zero, smul_zero, Finset.sum_const_zero]
  | succ i =>
    simp only [cottonHalf_succ_left, map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hterm (μ : Fin 4) : etaSign μ • (eps3 i j k • sd4 μ (sd4 j.succ
        (sbox4 (h k.succ μ) - sd4 μ (div4S h k.succ)))) =
        eps3 i j k • sd4 j.succ (etaSign μ • sd4 μ (sbox4 (h k.succ μ)) -
          etaSign μ • sd4 μ (sd4 μ (div4S h k.succ))) := by
      rw [smul_comm (etaSign μ), sd4_comm μ j.succ, ← map_smul, map_sub, smul_sub]
    simp_rw [hterm]; rw [← Finset.smul_sum, ← map_sum, Finset.sum_sub_distrib]
    have h1 : ∑ μ : Fin 4, etaSign μ • sd4 μ (sbox4 (h k.succ μ)) = sbox4 (div4S h k.succ) := by
      rw [div4S_def, map_sum]
      exact Finset.sum_congr rfl fun μ _ ↦ by rw [map_smul, sd4_sbox4, hsymm k.succ μ]
    rw [h1, sum_etaSign_sd4_sd4, sub_self, map_zero, smul_zero]

/-- 4D contracted Bianchi identity for the linearized Cotton tensor: `∂^μ C^{lin}_{μν} = 0`. -/
theorem div4S_linCotton4 (Ω : ℝ) {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ α β, h α β = h β α) (ν : Fin 4) : div4S (linCotton4 Ω h) ν = 0 := by
  rw [div4S_def]; simp only [linCotton4_def, map_smul, map_add, smul_add, Finset.sum_add_distrib]
  simp_rw [smul_comm (etaSign _) (-(1 / (4 * Ω))), ← Finset.smul_sum]
  rw [div4S_cottonHalf_left, div4S_cottonHalf_right hsymm, smul_zero, add_zero]

/-- 4D contracted Bianchi identity for the full Euler-Lagrange tensor `eomTensor4D`. -/
theorem div4S_eomTensor4D (μ : ℝ) {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ α β, h α β = h β α) (ν : Fin 4) : div4S (eomTensor4D μ h) ν = 0 := by
  rw [show eomTensor4D μ h = fun α β ↦ (2 : ℝ) • (linEinstein4 h α β + linCotton4 (μ / 2) h α β)
    by ext α β x; rw [eomTensor4D_eq_two_smul μ h hsymm α β], div4S_smul, div4S_add,
    div4S_linEinstein4 hsymm, div4S_linCotton4 _ hsymm, add_zero, smul_zero]

/-- Pure gauge metric perturbation `δh_{αβ} = ∂_α ξ_β + ∂_β ξ_α`. -/
def gaugeShift4 (ξ : Fin 4 → 𝓢(Spacetime4, ℝ)) (α β : Fin 4) : 𝓢(Spacetime4, ℝ) :=
  sd4 α (ξ β) + sd4 β (ξ α)
theorem gaugeShift4_def (ξ : Fin 4 → 𝓢(Spacetime4, ℝ)) (α β : Fin 4) :
    gaugeShift4 ξ α β = sd4 α (ξ β) + sd4 β (ξ α) := by rw [gaugeShift4]
@[simp] theorem gaugeShift4_apply (ξ : Fin 4 → 𝓢(Spacetime4, ℝ)) (α β : Fin 4) (x : Spacetime4) :
    gaugeShift4 ξ α β x = sd4 α (ξ β) x + sd4 β (ξ α) x := by
  rw [gaugeShift4_def, add_apply]
theorem gaugeShift4_symm (ξ : Fin 4 → 𝓢(Spacetime4, ℝ)) (α β : Fin 4) :
    gaugeShift4 ξ α β = gaugeShift4 ξ β α := by rw [gaugeShift4_def, gaugeShift4_def, add_comm]

private theorem div4S_gaugeShift4 (ξ : Fin 4 → 𝓢(Spacetime4, ℝ)) (α : Fin 4) :
    div4S (gaugeShift4 ξ) α = sbox4 (ξ α) + sd4 α (∑ β : Fin 4, etaSign β • sd4 β (ξ β)) := by
  simp only [div4S_def, gaugeShift4_def, map_add, smul_add, Finset.sum_add_distrib,
    sum_etaSign_sd4_sd4, map_sum, map_smul]
  congr 1; exact Finset.sum_congr rfl fun l _ ↦ by rw [sd4_comm l α]

/-- Linearized Ricci tensor vanishes on pure gauge shifts `∂_α ξ_β + ∂_β ξ_α`. -/
theorem linRicci4_gaugeShift4 (ξ : Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4) :
    linRicci4 (gaugeShift4 ξ) μ ν = 0 := by
  let dξ : 𝓢(Spacetime4, ℝ) := ∑ α : Fin 4, etaSign α • sd4 α (ξ α)
  have htr : trace4S (gaugeShift4 ξ) = (2 : ℝ) • dξ := by
    simp only [trace4S_def, gaugeShift4_def, two_smul, smul_add, Finset.sum_add_distrib, dξ]
  have h1 (α β : Fin 4) : ∑ l : Fin 4, etaSign l • sd4 α (sd4 l (gaugeShift4 ξ l β)) =
      sd4 α (sbox4 (ξ β)) + sd4 α (sd4 β dξ) := by
    rw [show ∑ l : Fin 4, etaSign l • sd4 α (sd4 l (gaugeShift4 ξ l β)) =
      sd4 α (div4S (gaugeShift4 ξ) β) by simp only [div4S_def, map_sum, map_smul],
      div4S_gaugeShift4, map_add]
  have hsum : ∑ l : Fin 4, etaSign l •
      (sd4 μ (sd4 l (gaugeShift4 ξ l ν)) + sd4 ν (sd4 l (gaugeShift4 ξ l μ))) =
      sd4 μ (sbox4 (ξ ν)) + sd4 ν (sbox4 (ξ μ)) + (2 : ℝ) • sd4 μ (sd4 ν dξ) := by
    simp only [smul_add, Finset.sum_add_distrib, h1, sd4_comm ν μ dξ, two_smul]; abel
  have hbox : sbox4 (gaugeShift4 ξ μ ν) = sd4 μ (sbox4 (ξ ν)) + sd4 ν (sbox4 (ξ μ)) := by
    rw [gaugeShift4_def, map_add, sd4_sbox4, sd4_sbox4]
  rw [linRicci4_def, hsum, htr, map_smul, map_smul, hbox]
  ext x; simp only [smul_apply, smul_eq_mul, sub_apply, add_apply, zero_apply]; ring

/-- Linearized Einstein tensor vanishes on pure gauge shifts. -/
theorem linEinstein4_gaugeShift4 (ξ : Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4) :
    linEinstein4 (gaugeShift4 ξ) μ ν = 0 := by
  simp only [linEinstein4_def, linRicci4_gaugeShift4, smul_zero, Finset.sum_const_zero, sub_self]

/-- Unsymmetrized Cotton contraction vanishes on pure gauge shifts. -/
theorem cottonHalf_gaugeShift4 (ξ : Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4) :
    cottonHalf (gaugeShift4 ξ) μ ν = 0 := by
  induction μ using Fin.cases with
  | zero => exact cottonHalf_zero_left (gaugeShift4 ξ) ν
  | succ i =>
    let dξ : 𝓢(Spacetime4, ℝ) := ∑ α : Fin 4, etaSign α • sd4 α (ξ α)
    have hdiff (k : Fin 3) :
        sbox4 (gaugeShift4 ξ k.succ ν) - sd4 ν (div4S (gaugeShift4 ξ) k.succ) =
          sd4 k.succ (sbox4 (ξ ν) - sd4 ν dξ) := by
      rw [gaugeShift4_def, map_add, ← sd4_sbox4, ← sd4_sbox4, div4S_gaugeShift4, map_add,
        map_sub, sd4_comm ν k.succ dξ]; abel
    rw [cottonHalf_succ_left]; simp_rw [hdiff]; ext x
    simp only [sum_apply, smul_apply, smul_eq_mul, zero_apply]
    exact sum_eps3_symm_snd_trd i _ fun j k ↦ by rw [sd4_comm j.succ k.succ]

/-- Linearized 4D Cotton tensor vanishes on pure gauge shifts. -/
theorem linCotton4_gaugeShift4 (Ω : ℝ) (ξ : Fin 4 → 𝓢(Spacetime4, ℝ)) (μ ν : Fin 4) :
    linCotton4 Ω (gaugeShift4 ξ) μ ν = 0 := by
  simp only [linCotton4_def, cottonHalf_gaugeShift4, add_zero, smul_zero]

/-- 4D Euler-Lagrange tensor vanishes on pure gauge shifts. -/
theorem eomTensor4D_gaugeShift4 (μ : ℝ) (ξ : Fin 4 → 𝓢(Spacetime4, ℝ)) (α β : Fin 4) :
    eomTensor4D μ (gaugeShift4 ξ) α β = 0 := by
  rw [eomTensor4D_eq_two_smul μ (gaugeShift4 ξ) (gaugeShift4_symm ξ) α β,
    linEinstein4_gaugeShift4, linCotton4_gaugeShift4, add_zero, smul_zero]

/-- Linearized diffeomorphism invariance of the 4D action `action4D` for symmetric `h`. -/
theorem action4D_add_gaugeShift4 (Ω : ℝ) {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ α β, h α β = h β α) (ξ : Fin 4 → 𝓢(Spacetime4, ℝ)) :
    action4D Ω (fun α β ↦ h α β + gaugeShift4 ξ α β) = action4D Ω h := by
  have hzero (u : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) : actionBilin Ω u (gaugeShift4 ξ) = 0 := by
    simp only [actionBilin, linEinstein4_gaugeShift4, linCotton4_gaugeShift4, ip4_zero_right,
      add_zero, mul_zero, Finset.sum_const_zero]
  rw [action4D_eq_ip4, action4D_eq_ip4 Ω h]
  change actionBilin Ω (fun α β ↦ h α β + gaugeShift4 ξ α β)
    (fun α β ↦ h α β + gaugeShift4 ξ α β) = actionBilin Ω h h
  have heq := actionBilin_add_smul Ω 1 h (gaugeShift4 ξ) hsymm (gaugeShift4_symm ξ)
  simpa only [one_smul, actionBilin_symm Ω (gaugeShift4 ξ) h (gaugeShift4_symm ξ) hsymm,
    hzero h, hzero (gaugeShift4 ξ), mul_zero, add_zero, zero_add] using heq
end BianchiAndGauge4D

end

end Papers.arxiv_2301_00787

end
