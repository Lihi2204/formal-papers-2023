module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swarnalipa Datta, Arijit Ghosh, Chandrima
   Kayal, Manaswi Paraashar, Manmatha Roy, "Spectral Norm, Economical Sieve, and Linear
   Invariance Testing of Boolean Functions", arXiv:2308.02662, https://arxiv.org/abs/2308.02662.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Hamming
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Linear Isomorphism Testing with Approximate Spectral Norm

This module formalizes Section 2 (`section: prelims`), the affine distance definition from the
Remark at the end of Section 3, and the Hamming ball indicator from Section 5 of `arXiv:2308.02662`
(`main.tex`).

## Main definitions

- `Papers.arxiv_2308_02662.spectralNorm`: the Fourier $\ell_1$ (spectral) norm `‖f‖₁`.
- `Papers.arxiv_2308_02662.IsApprox`: uniform `α`-approximation `|f x - p x| ≤ α`.
- `Papers.arxiv_2308_02662.approxSpectralNorm`: the `α`-approximate spectral norm `‖f‖_{1,α}`.
- `Papers.arxiv_2308_02662.fracHammingDist`: fractional Hamming distance `δ(f, g)`.
- `Papers.arxiv_2308_02662.linearAct`, `Papers.arxiv_2308_02662.linearTransform`,
  `Papers.arxiv_2308_02662.AreLinearlyIsomorphic`: action of `GL_n(𝔽₂)` on `BitString n`.
- `Papers.arxiv_2308_02662.linearDist`: linear isomorphism distance `δ_L(f, g)`.
- `Papers.arxiv_2308_02662.affineTransform`, `Papers.arxiv_2308_02662.affineDist`: affine
  action and affine isomorphism distance `δ_affine(f, g)`.
- `Papers.arxiv_2308_02662.hammingBallIndicator`: indicator `𝕀_{1, a}` of the radius-1 Hamming
  ball centered at `a`.

## Main results

- `Papers.arxiv_2308_02662.parseval_identity`, `parseval_identity_bool`: Parseval's identity
  (`theo: Parseval's Identity`).
- `Papers.arxiv_2308_02662.exists_isApprox_spectralNorm_eq`: compactness attainment of
  `approxSpectralNorm`.
- `Papers.arxiv_2308_02662.distance_le_iff_fourier_corr`: Observation
  `obs: distance vs. Fourier coefficient`.
- `Papers.arxiv_2308_02662.fourierCoeff_linearTransform`,
  `spectralNorm_linearTransform`, `approxSpectralNorm_linearTransform`: spectral invariance under
  `GL_n(𝔽₂)`.
- `Papers.arxiv_2308_02662.linearDist_triangle`: Lemma `lemma: triangle inequality`.
-/

public section

namespace Papers.arxiv_2308_02662

open Cslib Cslib.BitString Finset Matrix
open scoped BigOperators

/-! ### Spectral norm and approximate spectral norm -/

/-- The spectral norm (Fourier `ℓ₁` norm) `‖f‖₁ = ∑_S |f̂(S)|` of a real function on the Boolean
cube `BitString n`. -/
noncomputable def spectralNorm {n : ℕ} (f : BitString n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), |fourierCoeff f S|

/-- Expansion of `spectralNorm` as the sum of absolute Fourier coefficients. -/
theorem spectralNorm_eq_sum {n : ℕ} (f : BitString n → ℝ) :
    spectralNorm f = ∑ S : Finset (Fin n), |fourierCoeff f S| := by rfl

/-- The spectral norm is always nonnegative. -/
theorem spectralNorm_nonneg {n : ℕ} (f : BitString n → ℝ) : 0 ≤ spectralNorm f :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Every pointwise value is bounded in magnitude by the spectral norm. -/
theorem abs_le_spectralNorm {n : ℕ} (f : BitString n → ℝ) (x : BitString n) :
    |f x| ≤ spectralNorm f :=
  abs_le_sum_abs_fourierCoeff f x

/-- Every `±1`-valued Boolean function has spectral norm at least `1`. -/
theorem one_le_spectralNorm_bool {n : ℕ} (f : BooleanFunction n) :
    1 ≤ spectralNorm (fun x ↦ signVal (f x)) :=
  one_le_sum_abs_fourierCoeff_signVal f

/-- The zero function has spectral norm `0`. -/
@[simp] theorem spectralNorm_zero (n : ℕ) : spectralNorm (0 : BitString n → ℝ) = 0 := by
  simp [spectralNorm, fourierCoeff]

/-- Spectral norm of a constant function is its absolute value. -/
theorem spectralNorm_const {n : ℕ} (c : ℝ) : spectralNorm (fun _ : BitString n ↦ c) = |c| := by
  simp [spectralNorm, fourierCoeff_const, apply_ite abs]

/-- Spectral norm of a single parity character is `1`. -/
theorem spectralNorm_chi {n : ℕ} (S : Finset (Fin n)) : spectralNorm (chi ℝ S) = 1 := by
  simp [spectralNorm, fourierCoeff_chi, apply_ite abs]

/-- Triangle inequality for the spectral norm. -/
theorem spectralNorm_add_le {n : ℕ} (f g : BitString n → ℝ) :
    spectralNorm (fun x ↦ f x + g x) ≤ spectralNorm f + spectralNorm g := by
  rw [spectralNorm, spectralNorm, spectralNorm, ← sum_add_distrib]
  refine sum_le_sum fun S _ ↦ ?_
  rw [fourierCoeff_add]
  exact abs_add_le _ _

/-- Scaling law for the spectral norm. -/
theorem spectralNorm_const_mul {n : ℕ} (c : ℝ) (f : BitString n → ℝ) :
    spectralNorm (fun x ↦ c * f x) = |c| * spectralNorm f := by
  rw [spectralNorm, spectralNorm, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeff_const_mul, abs_mul]

/-- Spectral norm of a finite linear combination. -/
theorem spectralNorm_sum_mul_le {n : ℕ} {α : Type*} [Fintype α]
    (c : α → ℝ) (f : α → BitString n → ℝ) :
    spectralNorm (fun x ↦ ∑ i, c i * f i x) ≤ ∑ i, |c i| * spectralNorm (f i) := by
  simp only [spectralNorm, fourierCoeff_sum_mul]
  calc ∑ S : Finset (Fin n), |∑ i, c i * fourierCoeff (f i) S|
      ≤ ∑ S : Finset (Fin n), ∑ i, |c i| * |fourierCoeff (f i) S| :=
        sum_le_sum fun S _ ↦ (abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
    _ = ∑ i, |c i| * ∑ S : Finset (Fin n), |fourierCoeff (f i) S| := by
        rw [sum_comm]
        simp only [mul_sum]

/-- Helper: a finite sum of continuous real-valued functions is continuous. -/
private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have h1 : Continuous (g i) := hg i (mem_insert_self i s)
    have h2 : Continuous (fun a ↦ ∑ j ∈ s, g j a) :=
      ih fun j hj ↦ hg j (mem_insert_of_mem hj)
    have heq : (fun a ↦ ∑ j ∈ insert i s, g j a) = fun a ↦ g i a + ∑ j ∈ s, g j a :=
      funext fun a ↦ sum_insert hi
    rw [heq]
    exact h1.add h2

/-- Continuity of `spectralNorm` on the finite-dimensional space `BitString n → ℝ`. -/
@[fun_prop]
theorem continuous_spectralNorm (n : ℕ) : Continuous (spectralNorm (n := n)) := by
  unfold spectralNorm
  refine continuous_finset_sum_real _ _ fun S _ ↦ Continuous.abs ?_
  have h : (fun f : BitString n → ℝ ↦ fourierCoeff f S) =
      fun f ↦ (∑ x : BitString n, f x * chi ℝ S x) / (2 : ℝ) ^ n := by
    funext f
    simpa [Fintype.card_fin] using fourierCoeff_eq_sum f S
  rw [h]
  refine Continuous.div_const ?_ _
  exact continuous_finset_sum_real _ _ fun x _ ↦ (continuous_apply x).mul continuous_const

/-- Definition `defi: linf approx poly`: `p` `α`-approximates `f` when `|f x - p x| ≤ α` for all
`x ∈ 𝔽₂ⁿ`. -/
def IsApprox {n : ℕ} (α : ℝ) (f p : BitString n → ℝ) : Prop :=
  ∀ x : BitString n, |f x - p x| ≤ α

/-- Characterization of `IsApprox`. -/
theorem isApprox_iff {n : ℕ} {α : ℝ} {f p : BitString n → ℝ} :
    IsApprox α f p ↔ ∀ x : BitString n, |f x - p x| ≤ α := by rfl

/-- Pointwise bound from `IsApprox`. -/
theorem IsApprox.apply {n : ℕ} {α : ℝ} {f p : BitString n → ℝ} (h : IsApprox α f p)
    (x : BitString n) : |f x - p x| ≤ α := h x

/-- Every function `α`-approximates itself for `0 ≤ α`. -/
theorem isApprox_self {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (f : BitString n → ℝ) : IsApprox α f f := by
  intro x
  simpa using hα

/-- Monotonicity of `IsApprox` in the error parameter `α`. -/
theorem IsApprox.mono {n : ℕ} {α β : ℝ} {f p : BitString n → ℝ}
    (h : IsApprox α f p) (hαβ : α ≤ β) : IsApprox β f p :=
  fun x ↦ (h x).trans hαβ

/-- Symmetry of `IsApprox`. -/
theorem IsApprox.symm {n : ℕ} {α : ℝ} {f p : BitString n → ℝ} (h : IsApprox α f p) :
    IsApprox α p f :=
  fun x ↦ by simpa [abs_sub_comm] using h x

/-- The `α`-approximate spectral norm `‖f‖_{1,α} = inf {‖p‖₁ : p α-approximates f}` (Section 2). -/
noncomputable def approxSpectralNorm {n : ℕ} (α : ℝ) (f : BitString n → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ p : BitString n → ℝ, IsApprox α f p ∧ spectralNorm p = r}

/-- The infimum defining `approxSpectralNorm α f` is attained by a compact-set minimizer whenever
`0 ≤ α`. -/
theorem exists_isApprox_spectralNorm_eq {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (f : BitString n → ℝ) :
    ∃ p : BitString n → ℝ, IsApprox α f p ∧ spectralNorm p = approxSpectralNorm α f := by
  let K : Set (BitString n → ℝ) := Set.pi Set.univ fun x ↦ Set.Icc (f x - α) (f x + α)
  have hK_eq : K = {p : BitString n → ℝ | IsApprox α f p} := by
    ext p
    simp only [K, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, Set.mem_ofPred_eq, IsApprox,
      abs_sub_le_iff]
    refine forall_congr' fun x ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_nonempty : K.Nonempty := ⟨f, by rw [hK_eq]; exact isApprox_self hα f⟩
  obtain ⟨p, hpK, hpmin⟩ :=
    hK_compact.exists_isMinOn hK_nonempty (continuous_spectralNorm n).continuousOn
  have hp : IsApprox α f p := by simpa [hK_eq] using hpK
  refine ⟨p, hp, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨spectralNorm p, p, hp, rfl⟩ ?_
    rintro r ⟨q, hq, rfl⟩
    exact hpmin (by simpa [hK_eq] using hq)
  · exact csInf_le ⟨0, by rintro r ⟨q, -, rfl⟩; exact spectralNorm_nonneg q⟩ ⟨p, hp, rfl⟩

/-- Any `α`-approximating function gives an upper bound on `approxSpectralNorm α f`. -/
theorem approxSpectralNorm_le {n : ℕ} {α : ℝ} {f p : BitString n → ℝ} (hp : IsApprox α f p) :
    approxSpectralNorm α f ≤ spectralNorm p :=
  csInf_le ⟨0, by rintro r ⟨q, -, rfl⟩; exact spectralNorm_nonneg q⟩ ⟨p, hp, rfl⟩

/-- For `0 ≤ α`, `approxSpectralNorm α f ≤ spectralNorm f`. -/
theorem approxSpectralNorm_le_spectralNorm {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (f : BitString n → ℝ) :
    approxSpectralNorm α f ≤ spectralNorm f :=
  approxSpectralNorm_le (isApprox_self hα f)

/-- For `0 ≤ α`, `approxSpectralNorm α f` is nonnegative. -/
theorem approxSpectralNorm_nonneg {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (f : BitString n → ℝ) :
    0 ≤ approxSpectralNorm α f := by
  obtain ⟨p, -, hp⟩ := exists_isApprox_spectralNorm_eq hα f
  exact hp ▸ spectralNorm_nonneg p

/-- Increasing the error tolerance `α` cannot increase `approxSpectralNorm`. -/
theorem approxSpectralNorm_anti {n : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (f : BitString n → ℝ) : approxSpectralNorm β f ≤ approxSpectralNorm α f := by
  obtain ⟨p, hp, hpeq⟩ := exists_isApprox_spectralNorm_eq hα f
  exact (approxSpectralNorm_le (hp.mono hαβ)).trans_eq hpeq

/-- Every `±1`-valued Boolean function satisfies `1 - α ≤ ‖f‖_{1,α}` for `0 ≤ α`. -/
theorem one_sub_le_approxSpectralNorm_bool {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (f : BooleanFunction n) :
    1 - α ≤ approxSpectralNorm α (fun x ↦ signVal (f x)) := by
  obtain ⟨p, hp, hpeq⟩ := exists_isApprox_spectralNorm_eq hα (fun x ↦ signVal (f x))
  rw [← hpeq]
  have x0 : BitString n := fun _ ↦ false
  have h1 : |signVal (f x0) - p x0| ≤ α := hp x0
  have h2 : |signVal (f x0)| - |p x0| ≤ |signVal (f x0) - p x0| := abs_sub_abs_le_abs_sub _ _
  have h3 : |signVal (f x0)| = 1 := abs_signVal (f x0)
  have h4 : |p x0| ≤ spectralNorm p := abs_le_spectralNorm p x0
  linarith

/-! ### Parseval's identity and fractional Hamming distance -/

/-- Theorem `theo: Parseval's Identity`: for any `f : 𝔽₂ⁿ → ℝ`,
`𝔼_x [f(x)²] = ∑_S f̂(S)²`. -/
theorem parseval_identity {n : ℕ} (f : BitString n → ℝ) :
    𝔼 x : BitString n, f x ^ 2 = ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 :=
  expect_sq_eq_sum_fourierCoeff_sq f

/-- Boolean specialization of Parseval's identity (`theo: Parseval's Identity`): for
`f : 𝔽₂ⁿ → {-1, 1}`, `𝔼_x [f(x)²] = ∑_S f̂(S)² = 1`. -/
theorem parseval_identity_bool {n : ℕ} (f : BooleanFunction n) :
    ∑ S : Finset (Fin n), fourierCoeff (fun x ↦ signVal (f x)) S ^ 2 = 1 :=
  sum_fourierCoeff_sq_signVal f

/-- Definition `defi: L2 distance`: the fractional Hamming distance
`δ(f, g) = |{x ∈ 𝔽₂ⁿ : f(x) ≠ g(x)}| / 2ⁿ`. -/
noncomputable def fracHammingDist {n : ℕ} (f g : BooleanFunction n) : ℝ :=
  (hammingDist f g : ℝ) / (2 : ℝ) ^ n

/-- Expansion of `fracHammingDist` in terms of `hammingDist`. -/
theorem fracHammingDist_eq {n : ℕ} (f g : BooleanFunction n) :
    fracHammingDist f g = (hammingDist f g : ℝ) / (2 : ℝ) ^ n := by rfl

/-- Fractional Hamming distance is nonnegative. -/
theorem fracHammingDist_nonneg {n : ℕ} (f g : BooleanFunction n) : 0 ≤ fracHammingDist f g := by
  unfold fracHammingDist
  positivity

/-- Fractional Hamming distance is at most `1`. -/
theorem fracHammingDist_le_one {n : ℕ} (f g : BooleanFunction n) : fracHammingDist f g ≤ 1 := by
  unfold fracHammingDist
  rw [div_le_one (by positivity)]
  have hle : hammingDist f g ≤ Fintype.card (BitString n) := card_filter_le _ _
  simpa [BitString.card] using (Nat.cast_le (α := ℝ)).mpr hle

/-- Fractional Hamming distance of a function to itself is `0`. -/
@[simp] theorem fracHammingDist_self {n : ℕ} (f : BooleanFunction n) :
    fracHammingDist f f = 0 := by
  simp [fracHammingDist]

/-- Fractional Hamming distance is symmetric. -/
theorem fracHammingDist_comm {n : ℕ} (f g : BooleanFunction n) :
    fracHammingDist f g = fracHammingDist g f := by
  simp [fracHammingDist, hammingDist_comm]

/-- Triangle inequality for fractional Hamming distance. -/
theorem fracHammingDist_triangle {n : ℕ} (f g h : BooleanFunction n) :
    fracHammingDist f h ≤ fracHammingDist f g + fracHammingDist g h := by
  unfold fracHammingDist
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast hammingDist_triangle f g h

/-- Correlation equals `1 - 2 δ(f, g)`. -/
theorem expect_signVal_mul_eq_one_sub_two_mul_fracHammingDist {n : ℕ}
    (f g : BooleanFunction n) :
    𝔼 x : BitString n, signVal (f x) * signVal (g x) = 1 - 2 * fracHammingDist f g := by
  rw [expect_signVal_mul_signVal, fracHammingDist, Fintype.card_fin, mul_div_assoc]

/-- Plancherel correlation equals `1 - 2 δ(f, g)`. -/
theorem sum_fourierCoeff_mul_eq_one_sub_two_mul_fracHammingDist {n : ℕ}
    (f g : BooleanFunction n) :
    ∑ S : Finset (Fin n),
        fourierCoeff (fun x ↦ signVal (f x)) S * fourierCoeff (fun x ↦ signVal (g x)) S =
      1 - 2 * fracHammingDist f g := by
  rw [← expect_mul_eq_sum_fourierCoeff_mul, expect_signVal_mul_eq_one_sub_two_mul_fracHammingDist]

/-- Observation `obs: distance vs. Fourier coefficient`: for Boolean functions `f, g`,
`δ(f, g) ≤ ε ↔ ∑_S f̂(S) ĝ(S) ≥ 1 - 2ε`. -/
theorem distance_le_iff_fourier_corr {n : ℕ} (f g : BooleanFunction n) (ε : ℝ) :
    fracHammingDist f g ≤ ε ↔
      1 - 2 * ε ≤ ∑ S : Finset (Fin n),
        fourierCoeff (fun x ↦ signVal (f x)) S * fourierCoeff (fun x ↦ signVal (g x)) S := by
  rw [sum_fourierCoeff_mul_eq_one_sub_two_mul_fracHammingDist]
  constructor <;> intro h <;> linarith

/-! ### Action of `GL_n(𝔽₂)` on `BitString n` and Fourier spectrum permutation -/

/-- Bijection between subsets `Finset (Fin n)` and binary vectors `Fin n → ZMod 2`. -/
def setToVec (n : ℕ) : Finset (Fin n) ≃ (Fin n → ZMod 2) where
  toFun S i := if i ∈ S then 1 else 0
  invFun v := Finset.univ.filter fun i ↦ v i = 1
  left_inv S := by
    ext i
    simp
  right_inv v := by
    funext i
    have hv : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hv (v i) with h | h <;> simp [h]

/-- Coordinate evaluation of `setToVec`. -/
@[simp] theorem setToVec_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    setToVec n S i = if i ∈ S then 1 else 0 := by rfl

/-- Membership in `(setToVec n).symm v`. -/
@[simp] theorem mem_setToVec_symm {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    i ∈ (setToVec n).symm v ↔ v i = 1 := by
  simp [setToVec]

/-- `setToVec` sends symmetric difference to addition in `𝔽₂ⁿ`. -/
theorem setToVec_symmDiff {n : ℕ} (S T : Finset (Fin n)) :
    setToVec n (symmDiff S T) = setToVec n S + setToVec n T := by
  funext i
  simp only [setToVec_apply, Pi.add_apply, mem_symmDiff]
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp only [hS, hT, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_true, and_false,
      or_self, or_false, or_true, add_zero, zero_add]
  decide

/-- `setToVec` sends the empty set to `0`. -/
@[simp] theorem setToVec_empty (n : ℕ) : setToVec n ∅ = 0 := by
  funext i
  simp

/-- Helper: `(-1 : ℝ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val` in `ZMod 2`. -/
private theorem neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hv2 : (1 + 1 : ZMod 2).val = 0 := rfl
  have hdec : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hdec a with rfl | rfl <;> rcases hdec b with rfl | rfl <;>
    simp [hv0, hv1, hv2]

/-- Helper: `(-1 : ℝ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1) ^ (f i).val` in `ZMod 2`. -/
private theorem neg_one_pow_zmod2_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℝ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℝ) ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, neg_one_pow_zmod2_add, ih]

/-- Parity character expressed via the `𝔽₂`-dot product: `χ_S(x) = (-1)^{⟨S, x⟩}`. -/
theorem chi_eq_neg_one_pow_dotProduct {n : ℕ} (S : Finset (Fin n)) (x : BitString n) :
    chi ℝ S x = (-1 : ℝ) ^ (setToVec n S ⬝ᵥ toZModSpace (Fin n) x).val := by
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  rw [chi_eq_prod_univ, dotProduct, neg_one_pow_zmod2_sum]
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · simp only [hi, ite_true, setToVec_apply, one_mul, toZModSpace_apply]
    cases x i <;> simp [hv0, hv1]
  · simp [hi, hv0]

/-- Action of an invertible matrix `M ∈ GL_n(𝔽₂)` on `BitString n`. -/
def linearAct {n : ℕ} (M : GL (Fin n) (ZMod 2)) (x : BitString n) : BitString n :=
  (toZModSpace (Fin n)).symm (M.val.mulVec (toZModSpace (Fin n) x))

/-- Compatibility of `linearAct` with `toZModSpace`. -/
theorem toZModSpace_linearAct {n : ℕ} (M : GL (Fin n) (ZMod 2)) (x : BitString n) :
    toZModSpace (Fin n) (linearAct M x) = M.val.mulVec (toZModSpace (Fin n) x) :=
  (toZModSpace (Fin n)).apply_symm_apply _

/-- The identity matrix acts trivially. -/
@[simp] theorem linearAct_one {n : ℕ} (x : BitString n) :
    linearAct (1 : GL (Fin n) (ZMod 2)) x = x := by
  simp only [linearAct, Units.val_one, one_mulVec]
  exact (toZModSpace (Fin n)).symm_apply_apply x

/-- `linearAct` is a left group action. -/
theorem linearAct_mul {n : ℕ} (M N : GL (Fin n) (ZMod 2)) (x : BitString n) :
    linearAct (M * N) x = linearAct M (linearAct N x) := by
  simp only [linearAct, Units.val_mul, (toZModSpace (Fin n)).apply_symm_apply, mulVec_mulVec]

/-- `linearAct` preserves addition (XOR). -/
theorem linearAct_add {n : ℕ} (M : GL (Fin n) (ZMod 2)) (x y : BitString n) :
    linearAct M (x + y) = linearAct M x + linearAct M y := by
  simp only [linearAct, map_add, mulVec_add]

/-- `linearAct` fixes `0`. -/
@[simp] theorem linearAct_zero {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    linearAct M 0 = 0 := by
  simp only [linearAct, map_zero, mulVec_zero]

/-- `linearAct M` as a permutation of `BitString n`. -/
def linearActEquiv {n : ℕ} (M : GL (Fin n) (ZMod 2)) : Equiv.Perm (BitString n) where
  toFun := linearAct M
  invFun := linearAct M⁻¹
  left_inv x := by rw [← linearAct_mul, inv_mul_cancel, linearAct_one]
  right_inv x := by rw [← linearAct_mul, mul_inv_cancel, linearAct_one]

/-- Coercion of `linearActEquiv`. -/
@[simp] theorem coe_linearActEquiv {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    ⇑(linearActEquiv M) = linearAct M := by rfl

/-- Inverse of `linearActEquiv`. -/
@[simp] theorem linearActEquiv_symm {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    (linearActEquiv M).symm = linearActEquiv M⁻¹ := by rfl

/-- Dual action of `M ∈ GL_n(𝔽₂)` on character sets `S ↦ Mᵀ S`. -/
def dualAct {n : ℕ} (M : GL (Fin n) (ZMod 2)) (S : Finset (Fin n)) : Finset (Fin n) :=
  (setToVec n).symm (M.val.transpose.mulVec (setToVec n S))

/-- Compatibility of `dualAct` with `setToVec`. -/
theorem setToVec_dualAct {n : ℕ} (M : GL (Fin n) (ZMod 2)) (S : Finset (Fin n)) :
    setToVec n (dualAct M S) = M.val.transpose.mulVec (setToVec n S) :=
  (setToVec n).apply_symm_apply _

/-- The identity matrix acts trivially on character sets. -/
@[simp] theorem dualAct_one {n : ℕ} (S : Finset (Fin n)) :
    dualAct (1 : GL (Fin n) (ZMod 2)) S = S := by
  simp [dualAct]

/-- `dualAct` is contravariant: `dualAct (M * N) S = dualAct N (dualAct M S)`. -/
theorem dualAct_mul {n : ℕ} (M N : GL (Fin n) (ZMod 2)) (S : Finset (Fin n)) :
    dualAct (M * N) S = dualAct N (dualAct M S) := by
  simp only [dualAct, Units.val_mul, transpose_mul, (setToVec n).apply_symm_apply, mulVec_mulVec]

/-- `dualAct M` as a permutation of `Finset (Fin n)`. -/
def dualActEquiv {n : ℕ} (M : GL (Fin n) (ZMod 2)) : Equiv.Perm (Finset (Fin n)) where
  toFun := dualAct M
  invFun := dualAct M⁻¹
  left_inv S := by rw [← dualAct_mul, mul_inv_cancel, dualAct_one]
  right_inv S := by rw [← dualAct_mul, inv_mul_cancel, dualAct_one]

/-- Coercion of `dualActEquiv`. -/
@[simp] theorem coe_dualActEquiv {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    ⇑(dualActEquiv M) = dualAct M := by rfl

/-- Character transformation under `GL_n(𝔽₂)`: `χ_S(Mx) = χ_{Mᵀ S}(x)`. -/
theorem chi_linearAct {n : ℕ} (M : GL (Fin n) (ZMod 2)) (S : Finset (Fin n)) (x : BitString n) :
    chi ℝ S (linearAct M x) = chi ℝ (dualAct M S) x := by
  rw [chi_eq_neg_one_pow_dotProduct, chi_eq_neg_one_pow_dotProduct, toZModSpace_linearAct,
    setToVec_dualAct, mulVec_transpose, dotProduct_mulVec]

/-- Definition `defi: equivalent`: the linear transformation `f ∘ M` of a function on `𝔽₂ⁿ` by
`M ∈ GL_n(𝔽₂)`. -/
def linearTransform {n : ℕ} {α : Type*} (f : BitString n → α) (M : GL (Fin n) (ZMod 2)) :
    BitString n → α :=
  fun x ↦ f (linearAct M x)

/-- Pointwise evaluation of `linearTransform`. -/
@[simp] theorem linearTransform_apply {n : ℕ} {α : Type*} (f : BitString n → α)
    (M : GL (Fin n) (ZMod 2)) (x : BitString n) :
    linearTransform f M x = f (linearAct M x) := by rfl

/-- Identity transformation leaves `f` unchanged. -/
@[simp] theorem linearTransform_one {n : ℕ} {α : Type*} (f : BitString n → α) :
    linearTransform f 1 = f := by
  funext x
  simp

/-- Composition of linear transformations: `(f ∘ M) ∘ N = f ∘ (MN)`. -/
theorem linearTransform_linearTransform {n : ℕ} {α : Type*} (f : BitString n → α)
    (M N : GL (Fin n) (ZMod 2)) :
    linearTransform (linearTransform f M) N = linearTransform f (M * N) := by
  funext x
  simp [linearAct_mul]

/-- Fourier expansion form of Definition `defi: equivalent`:
`(f ∘ M)(x) = ∑_S f̂(S) χ_S(Mx)`. -/
theorem linearTransform_eq_fourier_sum {n : ℕ} (f : BitString n → ℝ)
    (M : GL (Fin n) (ZMod 2)) (x : BitString n) :
    linearTransform f M x = ∑ S : Finset (Fin n), fourierCoeff f S * chi ℝ S (linearAct M x) :=
  (sum_fourierCoeff_mul_chi f (linearAct M x)).symm

/-- Fourier coefficients of `f ∘ M` are a permutation of the Fourier coefficients of `f`:
`(f ∘ M)^∧(T) = f̂((M⁻¹)ᵀ T)`. -/
theorem fourierCoeff_linearTransform {n : ℕ} (f : BitString n → ℝ)
    (M : GL (Fin n) (ZMod 2)) (T : Finset (Fin n)) :
    fourierCoeff (linearTransform f M) T = fourierCoeff f (dualAct M⁻¹ T) := by
  unfold fourierCoeff
  refine Fintype.expect_equiv (linearActEquiv M) _ _ fun x ↦ ?_
  simp only [coe_linearActEquiv, linearTransform_apply]
  congr 1
  rw [chi_linearAct, ← dualAct_mul, inv_mul_cancel, dualAct_one]

/-- Spectral norm is invariant under `GL_n(𝔽₂)`. -/
theorem spectralNorm_linearTransform {n : ℕ} (f : BitString n → ℝ) (M : GL (Fin n) (ZMod 2)) :
    spectralNorm (linearTransform f M) = spectralNorm f := by
  unfold spectralNorm
  simp only [fourierCoeff_linearTransform]
  exact Fintype.sum_equiv (dualActEquiv M⁻¹) _ _ fun _ ↦ rfl

/-- `IsApprox` is preserved by `GL_n(𝔽₂)`. -/
theorem isApprox_linearTransform_iff {n : ℕ} {α : ℝ} (f p : BitString n → ℝ)
    (M : GL (Fin n) (ZMod 2)) :
    IsApprox α (linearTransform f M) (linearTransform p M) ↔ IsApprox α f p := by
  constructor
  · intro h x
    simpa [linearTransform_apply, ← linearAct_mul] using h (linearAct M⁻¹ x)
  · intro h x
    exact h (linearAct M x)

/-- Approximate spectral norm is invariant under `GL_n(𝔽₂)` (Section 5 proof). -/
theorem approxSpectralNorm_linearTransform {n : ℕ} (α : ℝ) (f : BitString n → ℝ)
    (M : GL (Fin n) (ZMod 2)) :
    approxSpectralNorm α (linearTransform f M) = approxSpectralNorm α f := by
  unfold approxSpectralNorm
  congr 1
  ext r
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨linearTransform p M⁻¹, ?_, spectralNorm_linearTransform p M⁻¹⟩
    intro x
    simpa [linearTransform_apply, ← linearAct_mul] using hp (linearAct M⁻¹ x)
  · rintro ⟨p, hp, rfl⟩
    refine ⟨linearTransform p M, ?_, spectralNorm_linearTransform p M⟩
    exact (isApprox_linearTransform_iff f p M).mpr hp

/-- Definition `defi: equivalent`: two Boolean functions are linearly isomorphic if `f = g ∘ M`
for some `M ∈ GL_n(𝔽₂)`. -/
def AreLinearlyIsomorphic {n : ℕ} (f g : BooleanFunction n) : Prop :=
  ∃ M : GL (Fin n) (ZMod 2), f = linearTransform g M

/-- Fractional Hamming distance is invariant under simultaneous `GL_n(𝔽₂)` transformation. -/
theorem fracHammingDist_linearTransform_both {n : ℕ} (f g : BooleanFunction n)
    (M : GL (Fin n) (ZMod 2)) :
    fracHammingDist (linearTransform f M) (linearTransform g M) = fracHammingDist f g := by
  unfold fracHammingDist
  congr 1
  norm_cast
  unfold hammingDist
  refine Finset.card_bij (fun x _ ↦ linearAct M x) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and, linearTransform_apply] at hx ⊢
    exact hx
  · intro x₁ _ x₂ _ h
    exact (linearActEquiv M).injective h
  · intro y hy
    refine ⟨linearAct M⁻¹ y, ?_, by simp [← linearAct_mul]⟩
    simp only [mem_filter, mem_univ, true_and, linearTransform_apply, ← linearAct_mul,
      mul_inv_cancel, linearAct_one] at hy ⊢
    exact hy

/-! ### Linear isomorphism distance and triangle inequality -/

/-- Definition `defi: affine distance`: the linear isomorphism distance
`δ_L(f, g) = min_{M ∈ GL_n(𝔽₂)} δ(f ∘ M, g)`. -/
noncomputable def linearDist {n : ℕ} (f g : BooleanFunction n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun M : GL (Fin n) (ZMod 2) ↦
    fracHammingDist (linearTransform f M) g

/-- Linear distance is at most `δ(f ∘ M, g)` for every `M ∈ GL_n(𝔽₂)`. -/
theorem linearDist_le {n : ℕ} (f g : BooleanFunction n) (M : GL (Fin n) (ZMod 2)) :
    linearDist f g ≤ fracHammingDist (linearTransform f M) g :=
  Finset.inf'_le _ (mem_univ M)

/-- The minimum defining `linearDist` is attained by some `M ∈ GL_n(𝔽₂)`. -/
theorem exists_linearDist_eq {n : ℕ} (f g : BooleanFunction n) :
    ∃ M : GL (Fin n) (ZMod 2), linearDist f g = fracHammingDist (linearTransform f M) g := by
  obtain ⟨M, -, hM⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun M : GL (Fin n) (ZMod 2) ↦ fracHammingDist (linearTransform f M) g)
  exact ⟨M, hM⟩

/-- `δ_L(f, g) ≤ δ` iff there exists `M ∈ GL_n(𝔽₂)` with `δ(f ∘ M, g) ≤ δ`. -/
theorem linearDist_le_iff {n : ℕ} (f g : BooleanFunction n) (δ : ℝ) :
    linearDist f g ≤ δ ↔
      ∃ M : GL (Fin n) (ZMod 2), fracHammingDist (linearTransform f M) g ≤ δ := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := exists_linearDist_eq f g
    exact ⟨M, hM ▸ h⟩
  · rintro ⟨M, hM⟩
    exact (linearDist_le f g M).trans hM

/-- `δ ≤ δ_L(f, g)` iff for all `M ∈ GL_n(𝔽₂)`, `δ ≤ δ(f ∘ M, g)`. -/
theorem le_linearDist_iff {n : ℕ} (f g : BooleanFunction n) (δ : ℝ) :
    δ ≤ linearDist f g ↔
      ∀ M : GL (Fin n) (ZMod 2), δ ≤ fracHammingDist (linearTransform f M) g := by
  simp [linearDist, Finset.le_inf'_iff]

/-- Linear distance is nonnegative. -/
theorem linearDist_nonneg {n : ℕ} (f g : BooleanFunction n) : 0 ≤ linearDist f g :=
  (le_linearDist_iff f g 0).mpr fun _ ↦ fracHammingDist_nonneg _ _

/-- Linear distance is at most `1`. -/
theorem linearDist_le_one {n : ℕ} (f g : BooleanFunction n) : linearDist f g ≤ 1 :=
  (linearDist_le f g 1).trans (fracHammingDist_le_one _ _)

/-- Linear distance is at most fractional Hamming distance. -/
theorem linearDist_le_fracHammingDist {n : ℕ} (f g : BooleanFunction n) :
    linearDist f g ≤ fracHammingDist f g := by
  simpa using linearDist_le f g 1

/-- Linear distance from a function to itself is `0`. -/
@[simp] theorem linearDist_self {n : ℕ} (f : BooleanFunction n) : linearDist f f = 0 :=
  le_antisymm (by simpa using linearDist_le_fracHammingDist f f) (linearDist_nonneg f f)

/-- Linear distance is symmetric: `δ_L(f, g) = δ_L(g, f)`. -/
theorem linearDist_comm {n : ℕ} (f g : BooleanFunction n) : linearDist f g = linearDist g f := by
  have hle (u v : BooleanFunction n) : linearDist u v ≤ linearDist v u := by
    obtain ⟨M, hM⟩ := exists_linearDist_eq v u
    rw [hM]
    calc linearDist u v ≤ fracHammingDist (linearTransform u M⁻¹) v := linearDist_le u v M⁻¹
      _ = fracHammingDist (linearTransform (linearTransform u M⁻¹) M) (linearTransform v M) :=
          (fracHammingDist_linearTransform_both _ _ M).symm
      _ = fracHammingDist u (linearTransform v M) := by
          rw [linearTransform_linearTransform, inv_mul_cancel, linearTransform_one]
      _ = fracHammingDist (linearTransform v M) u := fracHammingDist_comm _ _
  exact le_antisymm (hle f g) (hle g f)

/-- Linear distance is invariant under transforming the first argument by `GL_n(𝔽₂)`. -/
theorem linearDist_linearTransform_left {n : ℕ} (f g : BooleanFunction n)
    (M : GL (Fin n) (ZMod 2)) : linearDist (linearTransform f M) g = linearDist f g := by
  refine le_antisymm ?_ ?_
  · obtain ⟨N, hN⟩ := exists_linearDist_eq f g
    rw [hN]
    calc linearDist (linearTransform f M) g
        ≤ fracHammingDist (linearTransform (linearTransform f M) (M⁻¹ * N)) g :=
          linearDist_le _ _ (M⁻¹ * N)
      _ = fracHammingDist (linearTransform f N) g := by
          rw [linearTransform_linearTransform, ← mul_assoc, mul_inv_cancel, one_mul]
  · obtain ⟨N, hN⟩ := exists_linearDist_eq (linearTransform f M) g
    rw [hN, linearTransform_linearTransform]
    exact linearDist_le f g (M * N)

/-- Linear distance is invariant under transforming the second argument by `GL_n(𝔽₂)`. -/
theorem linearDist_linearTransform_right {n : ℕ} (f g : BooleanFunction n)
    (M : GL (Fin n) (ZMod 2)) : linearDist f (linearTransform g M) = linearDist f g := by
  rw [linearDist_comm, linearDist_linearTransform_left, linearDist_comm]

/-- Lemma `lemma: triangle inequality`: triangle inequality for linear isomorphism distance,
`δ_L(f, h) ≤ δ_L(f, g) + δ_L(g, h)`. -/
theorem linearDist_triangle {n : ℕ} (f g h : BooleanFunction n) :
    linearDist f h ≤ linearDist f g + linearDist g h := by
  obtain ⟨M₁, hM₁⟩ := exists_linearDist_eq f g
  obtain ⟨M₂, hM₂⟩ := exists_linearDist_eq h g
  rw [hM₁, linearDist_comm g h, hM₂]
  have h1 : fracHammingDist (linearTransform f (M₁ * M₂⁻¹)) h =
      fracHammingDist (linearTransform f M₁) (linearTransform h M₂) := by
    rw [← fracHammingDist_linearTransform_both (linearTransform f (M₁ * M₂⁻¹)) h M₂,
      linearTransform_linearTransform, mul_assoc, inv_mul_cancel, mul_one]
  calc linearDist f h
      ≤ fracHammingDist (linearTransform f (M₁ * M₂⁻¹)) h := linearDist_le f h (M₁ * M₂⁻¹)
    _ = fracHammingDist (linearTransform f M₁) (linearTransform h M₂) := h1
    _ ≤ fracHammingDist (linearTransform f M₁) g + fracHammingDist g (linearTransform h M₂) :=
        fracHammingDist_triangle _ _ _
    _ = fracHammingDist (linearTransform f M₁) g + fracHammingDist (linearTransform h M₂) g := by
        rw [fracHammingDist_comm g]

/-! ### Affine transformation and affine isomorphism distance (Section 3 Remark) -/

/-- Affine transformation `f ∘ (M, a)` given by `x ↦ f (Mx + a)` for `M ∈ GL_n(𝔽₂)` and
`a ∈ 𝔽₂ⁿ` (Section 3 Remark). -/
def affineTransform {n : ℕ} {α : Type*} (f : BitString n → α) (M : GL (Fin n) (ZMod 2))
    (a : BitString n) : BitString n → α :=
  fun x ↦ f (linearAct M x + a)

/-- Pointwise evaluation of `affineTransform`. -/
@[simp] theorem affineTransform_apply {n : ℕ} {α : Type*} (f : BitString n → α)
    (M : GL (Fin n) (ZMod 2)) (a x : BitString n) :
    affineTransform f M a x = f (linearAct M x + a) := by rfl

/-- Composition of affine transformations. -/
theorem affineTransform_affineTransform {n : ℕ} {α : Type*} (f : BitString n → α)
    (M₁ M₂ : GL (Fin n) (ZMod 2)) (a₁ a₂ : BitString n) :
    affineTransform (affineTransform f M₁ a₁) M₂ a₂ =
      affineTransform f (M₁ * M₂) (linearAct M₁ a₂ + a₁) := by
  funext x
  simp [affineTransform_apply, linearAct_mul, linearAct_add, add_assoc]

/-- Fractional Hamming distance is invariant under simultaneous affine transformation. -/
theorem fracHammingDist_affineTransform_both {n : ℕ} (f g : BooleanFunction n)
    (M : GL (Fin n) (ZMod 2)) (a : BitString n) :
    fracHammingDist (affineTransform f M a) (affineTransform g M a) = fracHammingDist f g := by
  have heq : affineTransform f M a = linearTransform (fun x ↦ f (x + a)) M := rfl
  have heq' : affineTransform g M a = linearTransform (fun x ↦ g (x + a)) M := rfl
  rw [heq, heq', fracHammingDist_linearTransform_both]
  unfold fracHammingDist
  congr 1
  norm_cast
  unfold hammingDist
  refine Finset.card_bij (fun x _ ↦ x + a) ?_ ?_ ?_
  · intro x hx
    simpa only [mem_filter, mem_univ, true_and] using hx
  · intro x₁ _ x₂ _ h
    exact add_right_cancel h
  · intro y hy
    refine ⟨y + a, ?_, by simp⟩
    simpa only [mem_filter, mem_univ, true_and, BitString.add_cancel_right] using hy

/-- Affine isomorphism distance `δ_affine(f, g) = min_{M ∈ GL_n(𝔽₂), a ∈ 𝔽₂ⁿ} δ(f ∘ (M, a), g)`
(Section 3 Remark). -/
noncomputable def affineDist {n : ℕ} (f g : BooleanFunction n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p : GL (Fin n) (ZMod 2) × BitString n ↦
    fracHammingDist (affineTransform f p.1 p.2) g

/-- Affine distance is at most `δ(f ∘ (M, a), g)` for every `M, a`. -/
theorem affineDist_le {n : ℕ} (f g : BooleanFunction n)
    (M : GL (Fin n) (ZMod 2)) (a : BitString n) :
    affineDist f g ≤ fracHammingDist (affineTransform f M a) g :=
  Finset.inf'_le _ (mem_univ (M, a))

/-- The minimum defining `affineDist` is attained. -/
theorem exists_affineDist_eq {n : ℕ} (f g : BooleanFunction n) :
    ∃ (M : GL (Fin n) (ZMod 2)) (a : BitString n),
      affineDist f g = fracHammingDist (affineTransform f M a) g := by
  obtain ⟨⟨M, a⟩, -, h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun p : GL (Fin n) (ZMod 2) × BitString n ↦ fracHammingDist (affineTransform f p.1 p.2) g)
  exact ⟨M, a, h⟩

/-- Affine distance is at most fractional Hamming distance. -/
theorem affineDist_le_fracHammingDist {n : ℕ} (f g : BooleanFunction n) :
    affineDist f g ≤ fracHammingDist f g := by
  have h := affineDist_le f g 1 0
  have h1 : affineTransform f 1 0 = f := by funext x; simp
  rwa [h1] at h

/-- Affine distance is symmetric. -/
theorem affineDist_comm {n : ℕ} (f g : BooleanFunction n) : affineDist f g = affineDist g f := by
  have hle (u v : BooleanFunction n) : affineDist u v ≤ affineDist v u := by
    obtain ⟨M, a, h⟩ := exists_affineDist_eq v u
    rw [h]
    have h1 : affineTransform (affineTransform u M⁻¹ (linearAct M⁻¹ a)) M a = u := by
      funext x
      simp [affineTransform_apply, linearAct_add, ← linearAct_mul]
    calc affineDist u v
        ≤ fracHammingDist (affineTransform u M⁻¹ (linearAct M⁻¹ a)) v :=
          affineDist_le u v M⁻¹ (linearAct M⁻¹ a)
      _ = fracHammingDist (affineTransform (affineTransform u M⁻¹ (linearAct M⁻¹ a)) M a)
            (affineTransform v M a) :=
          (fracHammingDist_affineTransform_both _ _ M a).symm
      _ = fracHammingDist u (affineTransform v M a) := by rw [h1]
      _ = fracHammingDist (affineTransform v M a) u := fracHammingDist_comm _ _
  exact le_antisymm (hle f g) (hle g f)

/-- Affine distance is invariant under linear transformation of the first argument. -/
theorem affineDist_linearTransform_left {n : ℕ} (f g : BooleanFunction n)
    (M : GL (Fin n) (ZMod 2)) : affineDist (linearTransform f M) g = affineDist f g := by
  have hlt (u : BooleanFunction n) (N : GL (Fin n) (ZMod 2)) (a : BitString n) :
      affineTransform (linearTransform u M) N a = affineTransform u (M * N) (linearAct M a) := by
    funext x
    simp [affineTransform_apply, linearTransform_apply, linearAct_add, linearAct_mul]
  refine le_antisymm ?_ ?_
  · obtain ⟨N, a, h⟩ := exists_affineDist_eq f g
    rw [h]
    calc affineDist (linearTransform f M) g
        ≤ fracHammingDist (affineTransform (linearTransform f M) (M⁻¹ * N) (linearAct M⁻¹ a)) g :=
          affineDist_le _ _ _ _
      _ = fracHammingDist (affineTransform f N a) g := by
          rw [hlt, ← mul_assoc, mul_inv_cancel, one_mul, ← linearAct_mul, mul_inv_cancel,
            linearAct_one]
  · obtain ⟨N, a, h⟩ := exists_affineDist_eq (linearTransform f M) g
    rw [h, hlt]
    exact affineDist_le f g (M * N) (linearAct M a)

/-- Affine distance is invariant under linear transformation of the second argument. -/
theorem affineDist_linearTransform_right {n : ℕ} (f g : BooleanFunction n)
    (M : GL (Fin n) (ZMod 2)) : affineDist f (linearTransform g M) = affineDist f g := by
  rw [affineDist_comm, affineDist_linearTransform_left, affineDist_comm]

/-- Triangle inequality for affine isomorphism distance. -/
theorem affineDist_triangle {n : ℕ} (f g h : BooleanFunction n) :
    affineDist f h ≤ affineDist f g + affineDist g h := by
  obtain ⟨M₁, a₁, h₁⟩ := exists_affineDist_eq f g
  obtain ⟨M₂, a₂, h₂⟩ := exists_affineDist_eq h g
  rw [h₁, affineDist_comm g h, h₂]
  set M := M₁ * M₂⁻¹
  set a := linearAct M a₂ + a₁
  have hcomp : affineTransform (affineTransform f M a) M₂ a₂ = affineTransform f M₁ a₁ := by
    rw [affineTransform_affineTransform]
    have hM : M * M₂ = M₁ := by simp [M, mul_assoc]
    have ha : linearAct M a₂ + a = a₁ := by
      simp only [a, ← add_assoc, BitString.add_self, zero_add]
    rw [hM, ha]
  calc affineDist f h
      ≤ fracHammingDist (affineTransform f M a) h := affineDist_le f h M a
    _ = fracHammingDist (affineTransform (affineTransform f M a) M₂ a₂)
          (affineTransform h M₂ a₂) :=
        (fracHammingDist_affineTransform_both _ _ M₂ a₂).symm
    _ = fracHammingDist (affineTransform f M₁ a₁) (affineTransform h M₂ a₂) := by rw [hcomp]
    _ ≤ fracHammingDist (affineTransform f M₁ a₁) g +
          fracHammingDist g (affineTransform h M₂ a₂) := fracHammingDist_triangle _ _ _
    _ = fracHammingDist (affineTransform f M₁ a₁) g +
          fracHammingDist (affineTransform h M₂ a₂) g := by rw [fracHammingDist_comm g]

/-! ### Hamming ball indicator (Section 5) -/

/-- Indicator function `𝕀_{1, a}` of the radius-`1` Hamming ball centered at `a ∈ 𝔽₂ⁿ`, taking
`true` (sign `-1`) when `|x + a| ≤ 1` and `false` (sign `+1`) otherwise (Section 5). -/
def hammingBallIndicator (n : ℕ) (a : BitString n) : BooleanFunction n :=
  fun x ↦ decide (weight (x + a) ≤ 1)

/-- Sign evaluation of `hammingBallIndicator`: `-1` on the ball of radius `1`, `+1` outside. -/
theorem signVal_hammingBallIndicator (n : ℕ) (a x : BitString n) :
    signVal (hammingBallIndicator n a x) = if weight (x + a) ≤ 1 then -1 else 1 := by
  simp only [hammingBallIndicator]
  by_cases h : weight (x + a) ≤ 1 <;> simp [h]

end Papers.arxiv_2308_02662
